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

public import Superlinear.CompressionBridge.RAMMemStmtCompiler

/-!
# `MemStmt` Serialized `SymbolicTermProg` Job Emitters
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear.ComputationBridge

/-!
## Part 4C: `MemStmt` Serialization, Contraction-History Replay & `Q_k` Emission
-/

/-- Sequential composition of a list of `MemStmt` programs. -/
def mSeqList : List MemStmt → MemStmt
  | [] => .nop
  | [s] => s
  | s :: ss => .seq s (mSeqList ss)

private lemma evalMemStmt_seq_of_eq {w R A u : ℕ} {Dc : ℕ → ℕ} {s₁ s₂ : MemStmt}
    {wm om : ℕ → ℕ} {rem : ℕ} {wm1 om1 : ℕ → ℕ} {rem1 : ℕ}
    (h1 : evalMemStmt w R A u Dc s₁ wm om rem = some (wm1, om1, rem1)) (hle : rem1 ≤ rem) :
    evalMemStmt w R A u Dc (.seq s₁ s₂) wm om rem = evalMemStmt w R A u Dc s₂ wm1 om1 rem1 := by
  rw [evalMemStmt, h1]
  dsimp only
  exact dif_pos hle

private lemma evalMemStmt_mSeqList_singleton (s : MemStmt) : mSeqList [s] = s := rfl

private lemma evalMemStmt_mSeqList_cons {w R A u : ℕ} {Dc : ℕ → ℕ}
    {s : MemStmt} {ss : List MemStmt} (hne : ss ≠ [])
    {wm om wm1 om1 : ℕ → ℕ} {rem rem1 : ℕ}
    (hs : evalMemStmt w R A u Dc s wm om rem = some (wm1, om1, rem1))
    (hrem : rem1 ≤ rem) :
    evalMemStmt w R A u Dc (mSeqList (s :: ss)) wm om rem =
      evalMemStmt w R A u Dc (mSeqList ss) wm1 om1 rem1 := by
  cases ss with
  | nil => exact absurd rfl hne
  | cons s2 ss' => exact evalMemStmt_seq_of_eq hs hrem

private lemma evalMemStmt_whileLt_step {w R A u : ℕ} {Dc : ℕ → ℕ}
    (idxSlot boundSlot rem : ℕ) {sBody : MemStmt} {wm om : ℕ → ℕ}
    {wm1 om1 : ℕ → ℕ} {rem1 : ℕ}
    (hbody : evalMemStmt w R A u Dc sBody wm om (rem - 36) = some (wm1, om1, rem1))
    (hrem : ¬ rem < 36) (hlt : wm idxSlot < wm boundSlot)
    (hstep : ¬ (rem1 < 30 ∨ rem ≤ rem1)) :
    evalMemStmt w R A u Dc (.whileLt idxSlot boundSlot sBody) wm om rem =
      evalMemStmt w R A u Dc (.whileLt idxSlot boundSlot sBody) wm1 om1 (rem1 - 30) := by
  rw [evalMemStmt, dif_neg hrem, if_pos hlt, hbody]
  dsimp only
  rw [dif_neg hstep]

private lemma evalMemStmt_whileLt_exit {w R A u : ℕ} {Dc : ℕ → ℕ}
    {idxSlot boundSlot : ℕ} {sBody : MemStmt} {wm om : ℕ → ℕ} {rem : ℕ}
    (hrem : ¬ rem < 36) (hnlt : ¬ wm idxSlot < wm boundSlot) :
    evalMemStmt w R A u Dc (.whileLt idxSlot boundSlot sBody) wm om rem =
      some (wm, om, rem - 36) := by
  rw [evalMemStmt, dif_neg hrem, if_neg hnlt]

private lemma evalMemStmt_rem_le {w R A u : ℕ} {Dc : ℕ → ℕ} :
    ∀ (rem : ℕ) (ms : MemStmt) (wm om wm' om' : ℕ → ℕ) (rem' : ℕ),
      evalMemStmt w R A u Dc ms wm om rem = some (wm', om', rem') → rem' ≤ rem := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ihRem =>
    intro ms
    induction ms with
    | nop =>
      intro wm om wm' om' rem' hev
      simp only [evalMemStmt, Option.some.injEq, Prod.mk.injEq] at hev
      omega
    | setConst _ _ | copy _ _ | loadInd _ _ | storeInd _ _
    | loadDescr _ _ | storeOut _ _ | assertNZ _ =>
      intro wm om wm' om' rem' hev
      simp only [evalMemStmt] at hev
      split_ifs at hev
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      omega
    | binOp op _ a b =>
      intro wm om wm' om' rem' hev
      cases op <;> simp only [evalMemStmt] at hev <;> split_ifs at hev <;>
        (cases hv : evalMemBinOp w _ (wm a) (wm b) with
          | none => rw [hv] at hev; cases hev
          | some v =>
            rw [hv] at hev
            simp only [Option.some.injEq, Prod.mk.injEq] at hev
            omega)
    | ifZero _ sT sE =>
      intro wm om wm' om' rem' hev
      rw [evalMemStmt] at hev
      split_ifs at hev with h24 hc
      · exact le_trans (ihRem (rem - 18) (by omega) sT wm om wm' om' rem' hev) (Nat.sub_le _ _)
      · cases hE : evalMemStmt w R A u Dc sE wm om (rem - 24) with
        | none => rw [hE] at hev; cases hev
        | some res =>
          obtain ⟨rwm, rom, rrem⟩ := res
          rw [hE] at hev
          simp only [Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl, rfl⟩
          exact le_trans (ihRem (rem - 24) (by omega) sE wm om rwm rom rrem hE)
            (Nat.sub_le _ _)
    | whileLt idxSlot boundSlot sB =>
      intro wm om wm' om' rem' hev
      rw [evalMemStmt] at hev
      split_ifs at hev with h36 hlt
      · cases hB : evalMemStmt w R A u Dc sB wm om (rem - 36) with
        | none => rw [hB] at hev; cases hev
        | some res =>
          obtain ⟨rwm, rom, rrem⟩ := res
          rw [hB] at hev
          dsimp only at hev
          split_ifs at hev with hstep
          have h1 := ihRem (rem - 36) (by omega) sB wm om rwm rom rrem hB
          have h2 := ihRem (rrem - 30) (by omega) (.whileLt idxSlot boundSlot sB)
            rwm rom wm' om' rem' hev
          omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at hev
        omega
    | seq s₁ s₂ ih1 ih2 =>
      intro wm om wm' om' rem' hev
      rw [evalMemStmt] at hev
      cases h1 : evalMemStmt w R A u Dc s₁ wm om rem with
      | none => rw [h1] at hev; cases hev
      | some res =>
        obtain ⟨rwm, rom, rrem⟩ := res
        rw [h1] at hev
        dsimp only at hev
        split_ifs at hev with hle
        have h1_le := ih1 wm om rwm rom rrem h1
        rcases Nat.eq_or_lt_of_le h1_le with rfl | hlt
        · exact ih2 rwm rom wm' om' rem' hev
        · exact le_trans (ihRem rrem hlt s₂ rwm rom wm' om' rem' hev) h1_le

lemma mSeqList_allSlotsLt {bd : ℕ} :
    ∀ ss : List MemStmt, (∀ s ∈ ss, s.AllSlotsLt bd) → (mSeqList ss).AllSlotsLt bd
  | [], _ => trivial
  | [s], h => h s (by simp)
  | s :: s2 :: rest, h =>
    ⟨h s (by simp), mSeqList_allSlotsLt (s2 :: rest) (fun t ht => h t (by simp [ht]))⟩

private lemma evalRStmt_rReadWorkConst' (w R A u : ℕ) (Dc : ℕ → ℕ)
    (dst rAddr : Fin 16) (addr : ℕ)
    (_hdst : dst ≠ rZeroReg ∧ dst ≠ rTmpReg) (_hrA : rAddr ≠ rZeroReg ∧ rAddr ≠ rTmpReg)
    (_hne : dst ≠ rAddr) (haddr : addr < 2 ^ w) (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (_hz : m.regs rZeroReg = 0)
    (hwm : m.workMem addr < 2 ^ w) (hrem : 12 ≤ rem) (hpc : m.pc + 10 < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (rReadWorkConst dst addr rAddr) m r rem =
      some (.exited
        { regs := Function.update (Function.update m.regs rAddr addr) dst (m.workMem addr),
          pc := m.pc + 10, padded := false, halted := none,
          workMem := m.workMem, outMem := m.outMem } (r + 12) (rem - 12)) := by
  dsimp only [rReadWorkConst, rSeqList, rImm, rLoadWork]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rAddr 0 0 addr m r rem hp hh (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, hp, hh, Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte,
    ramWordMask, Nat.mod_eq_of_lt haddr, show m.pc + 5 < 2 ^ w by omega]
  rw [evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    dst rAddr 0 0 _ (r + 6) (rem - 6) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    Function.update_apply, ramWordMask, Nat.mod_eq_of_lt haddr, Nat.mod_eq_of_lt hwm,
    show m.pc + 5 + 5 < 2 ^ w by omega, show m.pc + 5 + 5 = m.pc + 10 by omega,
    show r + 6 + 6 = r + 12 by omega, show rem - 6 - 6 = rem - 12 by omega]

lemma evalRStmt_compileMemStmt_assertNZ_zero (w R A u : ℕ) (Dc : ℕ → ℕ)
    (condSlot : ℕ) (hc_bd : condSlot < 2 ^ w)
    (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hz : m.regs rZeroReg = 0)
    (hwm : m.workMem condSlot = 0) (hrem : 24 ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (.assertNZ condSlot)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (.assertNZ condSlot)) m r rem =
      none := by
  dsimp only [compileMemStmt, rSeqList]
  have hpc_rd : m.pc + 10 < 2 ^ w := by
    simp only [compileMemStmt, rSeqList, rReadWorkConst, rAssertNonZero, rImm, rLoadWork,
      rReject, RStmt.instrCount] at hpc
    omega
  rw [evalRStmt_seq, evalRStmt_rReadWorkConst' w R A u Dc 0 8 condSlot ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by decide) hc_bd m r rem hp hh hz (by rw [hwm]; exact Nat.two_pow_pos w)
    (by omega) hpc_rd]
  dsimp only
  rw [hwm]
  have hpc_az : m.pc + 10 + 5 * (rAssertNonZero 0).instrCount < 2 ^ w := by
    simp only [compileMemStmt, rSeqList, rReadWorkConst, rAssertNonZero, rImm, rLoadWork,
      rReject, RStmt.instrCount] at hpc ⊢
    omega
  rw [evalRStmt_rAssertNonZero w R A u Dc _ 0 _ (r + 12) (rem - 12) rfl rfl
    (by simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz])
    (by omega) hpc_az (fun _ _ => rfl)]
  simp

/-- Assert `wm a < wm b` using scratch slot `tmp`. -/
def mAssertLt (a b tmp : ℕ) : MemStmt :=
  mSeqList [.binOp .ult tmp a b, .assertNZ tmp]

lemma evalMemStmt_mAssertLt {w R A u : ℕ} {Dc : ℕ → ℕ} {a b tmp : ℕ}
    (hw : 2 ≤ w) (_hne1 : tmp ≠ a) (_hne2 : tmp ≠ b)
    {wm om : ℕ → ℕ} {rem : ℕ} (hrem : 66 ≤ rem)
    (hwm : ∀ k, wm k < 2 ^ w) :
    (wm a < wm b →
      ∃ wm', evalMemStmt w R A u Dc (mAssertLt a b tmp) wm om rem = some (wm', om, rem - 66) ∧
        (∀ k, k ≠ tmp → wm' k = wm k)) ∧
    (¬ wm a < wm b →
      ∀ (m : SeqMachine) (r : ℕ),
        m.workMem = wm → m.outMem = om → m.padded = false → m.halted = none →
        m.regs rZeroReg = 0 →
        m.pc + 5 * (compileMemStmt w (mAssertLt a b tmp)).instrCount < 2 ^ w →
        a < 2 ^ w → b < 2 ^ w → tmp < 2 ^ w →
        evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (mAssertLt a b tmp)) m r rem =
          none) := by
  constructor
  · intro hlt
    refine ⟨Function.update wm tmp 1, ?_, fun k hk => by rw [Function.update_of_ne hk]⟩
    have hev1 : evalMemStmt w R A u Dc (.binOp .ult tmp a b) wm om rem =
        some (Function.update wm tmp 1, om, rem - 42) := by
      simp [evalMemStmt, evalMemBinOp, hlt, show ¬ rem < 42 by omega]
    have hev2 : evalMemStmt w R A u Dc (.assertNZ tmp) (Function.update wm tmp 1) om
        (rem - 42) = some (Function.update wm tmp 1, om, rem - 66) := by
      simp only [evalMemStmt, Function.update_self,
        if_neg (show ¬ (rem - 42 < 24 ∨ (1 : ℕ) = 0) by omega)]
      exact congrArg (fun r => some (Function.update wm tmp 1, om, r)) (by omega)
    have hseq : mSeqList [.binOp .ult tmp a b, .assertNZ tmp] =
        .seq (.binOp .ult tmp a b) (.assertNZ tmp) := rfl
    rw [mAssertLt, hseq, evalMemStmt_seq_of_eq hev1 (by omega), hev2]
  · intro hnlt m r hm_wm hm_om hp hh hz hpc ha hb htmp
    have hbin : evalMemStmt w R A u Dc (.binOp .ult tmp a b) wm om rem =
        some (Function.update wm tmp 0, om, rem - 42) := by
      simp [evalMemStmt, evalMemBinOp, hnlt, show ¬ rem < 42 by omega]
    have hm1 := evalRStmt_compileMemStmt w R A u Dc hw rem (.binOp .ult tmp a b) m r
      (Function.update wm tmp 0) om (rem - 42) ⟨htmp, ha, hb⟩ (hm_wm ▸ hwm) hp hh hz
      (by simp [compileMemStmt, mAssertLt, mSeqList, RStmt.instrCount] at hpc ⊢; omega)
      (by rw [hm_wm, hm_om]; exact hbin)
    obtain ⟨m1, r1, rem1, hev1, hp1, hh1, hz1, hpc1, hwm1, _, hle1, _, _⟩ := hm1
    have hpc2 : m1.pc + 5 * (compileMemStmt w (.assertNZ tmp)).instrCount < 2 ^ w := by
      rw [hpc1]; simp [compileMemStmt, mAssertLt, mSeqList, RStmt.instrCount] at hpc ⊢; omega
    have hev2 :=
      evalRStmt_compileMemStmt_assertNZ_zero w R A u Dc tmp htmp m1 r1 rem1 hp1 hh1 hz1
        (by rw [hwm1]; simp) (by omega) hpc2
    dsimp only [mAssertLt, mSeqList]
    rw [compileMemStmt, evalRStmt_seq, hev1]
    exact hev2

/-- Pack one serialized job stored in `wm[jbStart .. jbStart + jbLen - 1]` into `outMem` using
`(sProc, sPos, sOutAddr)` identically to `packJobsStep w u16`.
Scratch slots `(sIdx, sTmp1, sTmp2, sTmp3)` must be pairwise distinct and disjoint from
state/const/job slots. -/
def mEmitSerializedJob (sProc sPos sOutAddr sJbStart sJbLen sConstW sConstU16 sConstR sConst1
    sIdx sTmp1 sTmp2 sTmp3 : ℕ) : MemStmt :=
  mSeqList
    [ .binOp .add sTmp1 sPos sConst1,
      .binOp .add sTmp1 sTmp1 sConstW,
      .binOp .add sTmp1 sTmp1 sJbLen,
      .binOp .ult sTmp2 sConstU16 sTmp1,
      .ifZero sTmp2 .nop
        (mSeqList
          [ .binOp .add sProc sProc sConst1,
            mAssertLt sProc sConstR sTmp3,
            .setConst sPos 0,
            .copy sOutAddr sProc ]),
      .storeOut sOutAddr sConst1,
      .binOp .add sPos sPos sConst1,
      .binOp .add sOutAddr sOutAddr sConstR,
      .setConst sIdx 0,
      .whileLt sIdx sConstW
        (mSeqList
          [ .binOp .sub sTmp1 sConstW sConst1,
            .binOp .sub sTmp1 sTmp1 sIdx,
            .binOp .shr sTmp2 sJbLen sTmp1,
            .binOp .band sTmp2 sTmp2 sConst1,
            .storeOut sOutAddr sTmp2,
            .binOp .add sPos sPos sConst1,
            .binOp .add sOutAddr sOutAddr sConstR,
            .binOp .add sIdx sIdx sConst1 ]),
      .setConst sIdx 0,
      .whileLt sIdx sJbLen
        (mSeqList
          [ .binOp .add sTmp1 sJbStart sIdx,
            .loadInd sTmp2 sTmp1,
            .storeOut sOutAddr sTmp2,
            .binOp .add sPos sPos sConst1,
            .binOp .add sOutAddr sOutAddr sConstR,
            .binOp .add sIdx sIdx sConst1 ]) ]

private lemma evalMemBinOp_add_eq {w a b : ℕ} (hab : a + b < 2 ^ w) :
    evalMemBinOp w .add a b = some (a + b) := by
  simp [evalMemBinOp, ramWordMask, Nat.mod_eq_of_lt hab]

private lemma evalMemBinOp_sub_eq {w a b : ℕ} (hba : b ≤ a) (ha : a < 2 ^ w) :
    evalMemBinOp w .sub a b = some (a - b) := by
  have hb : b < 2 ^ w := lt_of_le_of_lt hba ha
  simp only [evalMemBinOp, ramWordMask, Nat.mod_eq_of_lt hb, Option.some.injEq]
  rw [show a + (2 ^ w - b) = (a - b) + 2 ^ w by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private lemma evalMemBinOp_shr_band_one {w v s : ℕ} (_ : s < w) (hv : v < 2 ^ w) :
    (ramWordMask w (v >>> s)) &&& 1 = if v.testBit s then 1 else 0 := by
  have hlt : v >>> s < 2 ^ w := lt_of_le_of_lt (Nat.shiftRight_le v s) hv
  rw [ramWordMask, Nat.mod_eq_of_lt hlt, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ s) with h | h <;> simp [h]

private lemma nodup_get_fin {α : Type*} {L : List α} (hDisj : L.Nodup) (n : ℕ)
    (hLen : L.length = n) (idxs : List (Fin n)) (hIdx : idxs.Nodup) :
    (idxs.map fun i => L.get (Fin.cast hLen.symm i)).Nodup := by
  subst hLen
  exact (List.nodup_map_iff (List.nodup_iff_injective_get.mp hDisj)).mpr hIdx

open Classical in
private lemma evalMemStmt_mEmitSerializedJob_lenLoop {w R A u : ℕ} {Dc : ℕ → ℕ}
    (sPos sOutAddr sJbLen sConstW sConstR sConst1 sIdx sTmp1 sTmp2 : ℕ)
    (hDisj9 : [sPos, sOutAddr, sJbLen, sConstW, sConstR, sConst1, sIdx, sTmp1, sTmp2].Nodup)
    (hw : 2 ≤ w) (hw_lt : w < 2 ^ w) (hR_pos : 0 < R) (jbLen pos1 oa1 : ℕ)
    (hjb_w : jbLen < 2 ^ w) (hpos_w : pos1 + 1 + w < 2 ^ w)
    (hoa_bound : ∀ t, t < 1 + w + jbLen → oa1 + R * t < R * u / 16)
    (hoa_le_bound : ∀ t, t ≤ 1 + w + jbLen → oa1 + R * t < 2 ^ w) :
    ∀ (nRem i0 : ℕ) (wmL omL : ℕ → ℕ) (remL : ℕ),
      i0 ≤ w → nRem = w - i0 →
      wmL sIdx = i0 → wmL sConstW = w → wmL sJbLen = jbLen → wmL sConstR = R →
      wmL sConst1 = 1 → wmL sPos = pos1 + 1 + i0 → wmL sOutAddr = oa1 + R * (1 + i0) →
      36 + 390 * nRem ≤ remL →
      ∃ wmL' omL' remL',
        evalMemStmt w R A u Dc
          (.whileLt sIdx sConstW
            (mSeqList
              [ .binOp .sub sTmp1 sConstW sConst1,
                .binOp .sub sTmp1 sTmp1 sIdx,
                .binOp .shr sTmp2 sJbLen sTmp1,
                .binOp .band sTmp2 sTmp2 sConst1,
                .storeOut sOutAddr sTmp2,
                .binOp .add sPos sPos sConst1,
                .binOp .add sOutAddr sOutAddr sConstR,
                .binOp .add sIdx sIdx sConst1 ]))
          wmL omL remL = some (wmL', omL', remL') ∧
        remL - (36 + 390 * nRem) ≤ remL' ∧
        wmL' sPos = pos1 + 1 + w ∧ wmL' sOutAddr = oa1 + R * (1 + w) ∧
        (∀ k, k ∉ [sPos, sOutAddr, sIdx, sTmp1, sTmp2] → wmL' k = wmL k) ∧
        (∀ a, omL' a =
          if ∃ k, i0 ≤ k ∧ k < w ∧ a = oa1 + R * (1 + k) then
            let k := (a - oa1) / R - 1
            if jbLen.testBit (w - 1 - k) then 1 else 0
          else omL a) := by
  classical
  have hInj := List.nodup_iff_injective_get.mp hDisj9
  have hne_s : ∀ (i j : Fin 9), i ≠ j →
      ([sPos, sOutAddr, sJbLen, sConstW, sConstR, sConst1, sIdx, sTmp1, sTmp2].get i) ≠
      ([sPos, sOutAddr, sJbLen, sConstW, sConstR, sConst1, sIdx, sTmp1, sTmp2].get j) :=
    fun i j hij => hInj.ne hij
  have hne_1_2 : sPos ≠ sOutAddr := hne_s ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_1_9 : sPos ≠ sIdx := hne_s ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_1_10 : sPos ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_1_11 : sPos ≠ sTmp2 := hne_s ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_2_1 : sOutAddr ≠ sPos := hne_s ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_2_9 : sOutAddr ≠ sIdx := hne_s ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_2_10 : sOutAddr ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_2_11 : sOutAddr ≠ sTmp2 := hne_s ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_4_1 : sJbLen ≠ sPos := hne_s ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_2 : sJbLen ≠ sOutAddr := hne_s ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_4_9 : sJbLen ≠ sIdx := hne_s ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_4_10 : sJbLen ≠ sTmp1 := hne_s ⟨2, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_4_11 : sJbLen ≠ sTmp2 := hne_s ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_5_1 : sConstW ≠ sPos := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_2 : sConstW ≠ sOutAddr := hne_s ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_5_9 : sConstW ≠ sIdx := hne_s ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_5_10 : sConstW ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_5_11 : sConstW ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_7_1 : sConstR ≠ sPos := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_7_2 : sConstR ≠ sOutAddr := hne_s ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_7_9 : sConstR ≠ sIdx := hne_s ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_7_10 : sConstR ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_7_11 : sConstR ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_8_1 : sConst1 ≠ sPos := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_8_2 : sConst1 ≠ sOutAddr := hne_s ⟨5, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_8_9 : sConst1 ≠ sIdx := hne_s ⟨5, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_8_10 : sConst1 ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_8_11 : sConst1 ≠ sTmp2 := hne_s ⟨5, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_9_1 : sIdx ≠ sPos := hne_s ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_9_2 : sIdx ≠ sOutAddr := hne_s ⟨6, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_9_10 : sIdx ≠ sTmp1 := hne_s ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_9_11 : sIdx ≠ sTmp2 := hne_s ⟨6, by decide⟩ ⟨8, by decide⟩ (by decide)
  intro nRem
  induction nRem with
  | zero =>
    intro i0 wmL omL remL hi0 hn wm_i wm_w wm_jl wm_R wm_1 wm_pos wm_oa hrl
    have hiw : i0 = w := by omega
    subst hiw
    rw [evalMemStmt, dif_neg (by omega), if_neg (by rw [wm_i, wm_w]; omega)]
    refine ⟨wmL, omL, remL - 36, rfl, by omega, by omega, by omega, fun _ _ => rfl, fun a => ?_⟩
    rw [if_neg (by rintro ⟨k, hk1, hk2, _⟩; omega)]
  | succ d ih =>
    intro i0 wmL omL remL hi0 hn wm_i wm_w wm_jl wm_R wm_1 wm_pos wm_oa hrl
    have hiw : i0 < w := by omega
    have h_oa_cur : oa1 + R * (1 + i0) < R * u / 16 := hoa_bound (1 + i0) (by omega)
    have h_oa_next_lt : oa1 + R * (1 + i0) + R < 2 ^ w := by
      rw [show oa1 + R * (1 + i0) + R = oa1 + R * (1 + (i0 + 1)) by ring]
      exact hoa_le_bound _ (by omega)
    have h_pos_next_lt : pos1 + 1 + i0 + 1 < 2 ^ w := by omega
    have h_i_next_lt : i0 + 1 < 2 ^ w := by omega
    let bitVal := if jbLen.testBit (w - 1 - i0) then 1 else 0
    have hbit_lt2 : bitVal < 2 := by dsimp only [bitVal]; split_ifs <;> decide
    have hev1 : evalMemStmt w R A u Dc (.binOp .sub sTmp1 sConstW sConst1) wmL omL (remL - 36) =
        some (Function.update wmL sTmp1 (w - 1), omL, remL - 36 - 42) := by
      simp [evalMemStmt, show ¬ remL - 36 < 42 by omega, wm_w, wm_1,
        evalMemBinOp_sub_eq (by omega : 1 ≤ w) hw_lt]
    set wm1 := Function.update wmL sTmp1 (w - 1)
    have hev2 : evalMemStmt w R A u Dc (.binOp .sub sTmp1 sTmp1 sIdx) wm1 omL (remL - 36 - 42) =
        some (Function.update wm1 sTmp1 (w - 1 - i0), omL, remL - 36 - 42 - 42) := by
      simp only [evalMemStmt, if_neg (show ¬ remL - 36 - 42 < 42 by omega)]
      rw [show wm1 sTmp1 = w - 1 by simp [wm1],
        show wm1 sIdx = i0 by simp [wm1, Function.update_of_ne (hne_9_10), wm_i],
        evalMemBinOp_sub_eq (by omega : i0 ≤ w - 1) (by omega)]
    set wm2 := Function.update wm1 sTmp1 (w - 1 - i0)
    have hwm2_t1 : wm2 sTmp1 = w - 1 - i0 := by simp [wm2]
    have hwm2_jl : wm2 sJbLen = jbLen := by
      simp [wm2, wm1, Function.update_of_ne (hne_4_10), wm_jl]
    have hev3 : evalMemStmt w R A u Dc (.binOp .shr sTmp2 sJbLen sTmp1) wm2 omL
        (remL - 36 - 42 - 42) =
        some (Function.update wm2 sTmp2 (ramWordMask w (jbLen >>> (w - 1 - i0))),
          omL, remL - 36 - 42 - 42 - 42) := by
      simp only [evalMemStmt, if_neg (show ¬ remL - 36 - 42 - 42 < 42 by omega),
        hwm2_jl, hwm2_t1, evalMemBinOp, if_pos (by omega : w - 1 - i0 < w)]
    set wm3 := Function.update wm2 sTmp2 (ramWordMask w (jbLen >>> (w - 1 - i0)))
    have hwm3_t2 : wm3 sTmp2 = ramWordMask w (jbLen >>> (w - 1 - i0)) := by simp [wm3]
    have hwm3_1 : wm3 sConst1 = 1 := by
      simp [wm3, wm2, wm1, Function.update_of_ne (hne_8_11),
        Function.update_of_ne (hne_8_10), wm_1]
    have hev4 : evalMemStmt w R A u Dc (.binOp .band sTmp2 sTmp2 sConst1) wm3 omL
        (remL - 36 - 42 - 42 - 42) =
        some (Function.update wm3 sTmp2 bitVal, omL, remL - 36 - 42 - 42 - 42 - 42) := by
      simp only [evalMemStmt, if_neg (show ¬ remL - 36 - 42 - 42 - 42 < 42 by omega),
        hwm3_t2, hwm3_1, evalMemBinOp]
      rw [evalMemBinOp_shr_band_one (by omega) hjb_w]
    set wm4 := Function.update wm3 sTmp2 bitVal
    have hwm4_oa : wm4 sOutAddr = oa1 + R * (1 + i0) := by
      simp [wm4, wm3, wm2, wm1, Function.update_of_ne (hne_2_11),
        Function.update_of_ne (hne_2_10), wm_oa]
    have hwm4_t2 : wm4 sTmp2 = bitVal := by simp [wm4]
    have hev5 : evalMemStmt w R A u Dc (.storeOut sOutAddr sTmp2) wm4 omL
        (remL - 36 - 42 - 42 - 42 - 42) =
        some (wm4, Function.update omL (oa1 + R * (1 + i0)) bitVal,
          remL - 36 - 42 - 42 - 42 - 42 - 30) := by
      simp only [evalMemStmt, hwm4_oa, hwm4_t2,
        if_neg (show ¬ (remL - 36 - 42 - 42 - 42 - 42 < 30 ∨ ¬ (oa1 + R * (1 + i0) < R * u / 16)
          ∨ ¬ bitVal < 2) by omega)]
    set om5 := Function.update omL (oa1 + R * (1 + i0)) bitVal
    have hwm4_pos : wm4 sPos = pos1 + 1 + i0 := by
      simp [wm4, wm3, wm2, wm1, Function.update_of_ne (hne_1_11),
        Function.update_of_ne (hne_1_10), wm_pos]
    have hwm4_1 : wm4 sConst1 = 1 := by
      simp [wm4, hwm3_1, Function.update_of_ne (hne_8_11)]
    have hev6 : evalMemStmt w R A u Dc (.binOp .add sPos sPos sConst1) wm4 om5
        (remL - 36 - 42 - 42 - 42 - 42 - 30) =
        some (Function.update wm4 sPos (pos1 + 1 + i0 + 1), om5,
          remL - 36 - 42 - 42 - 42 - 42 - 30 - 42) := by
      simp only [evalMemStmt, if_neg (show ¬ remL - 36 - 42 - 42 - 42 - 42 - 30 < 42 by omega),
        hwm4_pos, hwm4_1, evalMemBinOp_add_eq h_pos_next_lt]
    set wm6 := Function.update wm4 sPos (pos1 + 1 + i0 + 1)
    have hwm6_oa : wm6 sOutAddr = oa1 + R * (1 + i0) := by
      simp [wm6, hwm4_oa, Function.update_of_ne (hne_2_1)]
    have hwm6_R : wm6 sConstR = R := by
      simp [wm6, wm4, wm3, wm2, wm1, Function.update_of_ne (hne_7_1),
        Function.update_of_ne (hne_7_11),
        Function.update_of_ne (hne_7_10), wm_R]
    have hev7 : evalMemStmt w R A u Dc (.binOp .add sOutAddr sOutAddr sConstR) wm6 om5
        (remL - 36 - 42 - 42 - 42 - 42 - 30 - 42) =
        some (Function.update wm6 sOutAddr (oa1 + R * (1 + i0) + R), om5,
          remL - 36 - 42 - 42 - 42 - 42 - 30 - 42 - 42) := by
      simp only [evalMemStmt,
        if_neg (show ¬ remL - 36 - 42 - 42 - 42 - 42 - 30 - 42 < 42 by omega),
        hwm6_oa, hwm6_R, evalMemBinOp_add_eq h_oa_next_lt]
    set wm7 := Function.update wm6 sOutAddr (oa1 + R * (1 + i0) + R)
    have hwm7_i : wm7 sIdx = i0 := by
      simp [wm7, wm6, wm4, wm3, wm2, wm1, Function.update_of_ne (hne_9_2),
        Function.update_of_ne (hne_9_1),
        Function.update_of_ne (hne_9_11),
        Function.update_of_ne (hne_9_10), wm_i]
    have hwm7_1 : wm7 sConst1 = 1 := by
      simp [wm7, wm6, hwm4_1, Function.update_of_ne (hne_8_2),
        Function.update_of_ne (hne_8_1)]
    have hev8 : evalMemStmt w R A u Dc (.binOp .add sIdx sIdx sConst1) wm7 om5
        (remL - 36 - 42 - 42 - 42 - 42 - 30 - 42 - 42) =
        some (Function.update wm7 sIdx (i0 + 1), om5,
          remL - 36 - 42 - 42 - 42 - 42 - 30 - 42 - 42 - 42) := by
      simp only [evalMemStmt,
        if_neg (show ¬ remL - 36 - 42 - 42 - 42 - 42 - 30 - 42 - 42 < 42 by omega),
        hwm7_i, hwm7_1, evalMemBinOp_add_eq h_i_next_lt]
    set wm8 := Function.update wm7 sIdx (i0 + 1)
    have hbody : evalMemStmt w R A u Dc (mSeqList
        [ .binOp .sub sTmp1 sConstW sConst1, .binOp .sub sTmp1 sTmp1 sIdx,
          .binOp .shr sTmp2 sJbLen sTmp1, .binOp .band sTmp2 sTmp2 sConst1,
          .storeOut sOutAddr sTmp2, .binOp .add sPos sPos sConst1,
          .binOp .add sOutAddr sOutAddr sConstR, .binOp .add sIdx sIdx sConst1 ])
        wmL omL (remL - 36) =
        some (wm8, om5, remL - 36 - 42 - 42 - 42 - 42 - 30 - 42 - 42 - 42) := by
      dsimp only [mSeqList]
      rw [evalMemStmt_seq_of_eq hev1 (by omega), evalMemStmt_seq_of_eq hev2 (by omega),
        evalMemStmt_seq_of_eq hev3 (by omega), evalMemStmt_seq_of_eq hev4 (by omega),
        evalMemStmt_seq_of_eq hev5 (by omega), evalMemStmt_seq_of_eq hev6 (by omega),
        evalMemStmt_seq_of_eq hev7 (by omega), hev8]
    have hnot36 : ¬ remL < 36 := by
      have : 36 + 390 * (d + 1) ≤ remL := hrl
      omega
    have hnotstep : ¬ (remL - 36 - 42 - 42 - 42 - 42 - 30 - 42 - 42 - 42 < 30 ∨
        remL ≤ remL - 36 - 42 - 42 - 42 - 42 - 30 - 42 - 42 - 42) := by
      have : 36 + 390 * (d + 1) ≤ remL := hrl
      omega
    have hlt_w : wmL sIdx < wmL sConstW := by rw [wm_i, wm_w]; exact hiw
    rw [evalMemStmt, dif_neg hnot36, if_pos hlt_w, hbody]
    dsimp only
    rw [dif_neg hnotstep]
    obtain ⟨wmL', omL', remL', hevRec, hremRec, hposRec, hoaRec, hothRec, homRec⟩ :=
      ih (i0 + 1) wm8 om5 (remL - 36 - 42 - 42 - 42 - 42 - 30 - 42 - 42 - 42 - 30)
        (by omega) (by omega)
        (by simp [wm8])
        (by simp [wm8, wm7, wm6, wm4, wm3, wm2, wm1,
              Function.update_of_ne (hne_5_9),
              Function.update_of_ne (hne_5_2),
              Function.update_of_ne (hne_5_1),
              Function.update_of_ne (hne_5_11),
              Function.update_of_ne (hne_5_10), wm_w])
        (by simp [wm8, wm7, wm6, wm4, wm3, hwm2_jl,
              Function.update_of_ne (hne_4_9),
              Function.update_of_ne (hne_4_2),
              Function.update_of_ne (hne_4_1),
              Function.update_of_ne (hne_4_11)])
        (by simp [wm8, wm7, hwm6_R, Function.update_of_ne (hne_7_9),
              Function.update_of_ne (hne_7_2)])
        (by simp [wm8, hwm7_1, Function.update_of_ne (hne_8_9)])
        (by simp [wm8, wm7, wm6, Function.update_of_ne (hne_1_9),
              Function.update_of_ne (hne_1_2)]; omega)
        (by simp [wm8, wm7, Function.update_of_ne (hne_2_9)]; ring)
        (by omega)
    refine ⟨wmL', omL', remL', hevRec, by omega, hposRec, hoaRec,
      fun k hk => ?_, fun a => ?_⟩
    · rw [hothRec k hk]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      simp [wm8, wm7, wm6, wm4, wm3, wm2, wm1,
        Function.update_of_ne hk.2.2.1, Function.update_of_ne hk.2.1,
        Function.update_of_ne hk.1, Function.update_of_ne hk.2.2.2.2,
        Function.update_of_ne hk.2.2.2.1]
    · rw [homRec a]
      by_cases h1 : ∃ k, i0 + 1 ≤ k ∧ k < w ∧ a = oa1 + R * (1 + k)
      · have h2 : ∃ k, i0 ≤ k ∧ k < w ∧ a = oa1 + R * (1 + k) := by
          rcases h1 with ⟨k, hk1, hk2, rfl⟩
          exact ⟨k, by omega, hk2, rfl⟩
        rw [if_pos h1, if_pos h2]
      · rw [if_neg h1]
        by_cases h0 : a = oa1 + R * (1 + i0)
        · have hex : ∃ k, i0 ≤ k ∧ k < w ∧ a = oa1 + R * (1 + k) := ⟨i0, le_rfl, hiw, h0⟩
          rw [if_pos hex]
          have hdiv : (a - oa1) / R = 1 + i0 := by
            rw [h0, Nat.add_sub_cancel_left, Nat.mul_comm R, Nat.mul_div_cancel _ hR_pos]
          rw [hdiv, show 1 + i0 - 1 = i0 by omega]
          dsimp only [om5]
          rw [h0, Function.update_self]
        · rw [if_neg (by
            rintro ⟨k, hk1, hk2, rfl⟩
            rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
            · exact h0 rfl
            · exact h1 ⟨k, hlt, hk2, rfl⟩)]
          dsimp only [om5]
          exact Function.update_of_ne h0 _ _

open Classical in
private lemma evalMemStmt_mEmitSerializedJob_bodyLoop {w R A u : ℕ} {Dc : ℕ → ℕ}
    (sProc sPos sOutAddr sJbStart sJbLen sConstR sConst1 sIdx sTmp1 sTmp2 sTmp3 : ℕ)
    (hDisj11 : [sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstR, sConst1,
      sIdx, sTmp1, sTmp2, sTmp3].Nodup)
    (hR_pos : 0 < R) (jb : List Bool) (jbStart pos1 oa1 : ℕ)
    (hjb_w : jb.length < 2 ^ w) (hjb_end_lt : jbStart + jb.length < 2 ^ w)
    (hpos_w : pos1 + 1 + w + jb.length < 2 ^ w)
    (hoa_bound : ∀ t, t < 1 + w + jb.length → oa1 + R * t < R * u / 16)
    (hoa_le_bound : ∀ t, t ≤ 1 + w + jb.length → oa1 + R * t < 2 ^ w)
    (wm : ℕ → ℕ)
    (hjb_disj7 : ∀ k, k < jb.length →
      jbStart + k ∉ [sProc, sPos, sOutAddr, sIdx, sTmp1, sTmp2, sTmp3])
    (hjb_mem : ∀ k, (hk : k < jb.length) → wm (jbStart + k) = if jb[k]'hk then 1 else 0) :
    ∀ (nRem i0 : ℕ) (wmL omL : ℕ → ℕ) (remL : ℕ),
      i0 ≤ jb.length → nRem = jb.length - i0 →
      wmL sIdx = i0 → wmL sJbStart = jbStart → wmL sJbLen = jb.length → wmL sConstR = R →
      wmL sConst1 = 1 → wmL sPos = pos1 + 1 + w + i0 → wmL sOutAddr = oa1 + R * (1 + w + i0) →
      (∀ k, k ∉ [sProc, sPos, sOutAddr, sIdx, sTmp1, sTmp2, sTmp3] → wmL k = wm k) →
      36 + 300 * nRem ≤ remL →
      ∃ wmL' omL' remL',
        evalMemStmt w R A u Dc
          (.whileLt sIdx sJbLen
            (mSeqList
              [ .binOp .add sTmp1 sJbStart sIdx,
                .loadInd sTmp2 sTmp1,
                .storeOut sOutAddr sTmp2,
                .binOp .add sPos sPos sConst1,
                .binOp .add sOutAddr sOutAddr sConstR,
                .binOp .add sIdx sIdx sConst1 ]))
          wmL omL remL = some (wmL', omL', remL') ∧
        remL - (36 + 300 * nRem) ≤ remL' ∧
        wmL' sPos = pos1 + 1 + w + jb.length ∧ wmL' sOutAddr = oa1 + R * (1 + w + jb.length) ∧
        (∀ k, k ∉ [sPos, sOutAddr, sIdx, sTmp1, sTmp2] → wmL' k = wmL k) ∧
        (∀ a, omL' a =
          if ∃ k, i0 ≤ k ∧ k < jb.length ∧ a = oa1 + R * (1 + w + k) then
            let k := (a - oa1) / R - (1 + w)
            if hk : k < jb.length then (if jb[k]'hk then 1 else 0) else 0
          else omL a) := by
  classical
  have hInj := List.nodup_iff_injective_get.mp hDisj11
  have hne_s : ∀ (i j : Fin 11), i ≠ j →
      ([sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstR, sConst1, sIdx, sTmp1, sTmp2,
        sTmp3].get i) ≠
      ([sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstR, sConst1, sIdx, sTmp1, sTmp2,
        sTmp3].get j) := fun i j hij => hInj.ne hij
  have hne_1_2 : sPos ≠ sOutAddr := hne_s ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_1_9 : sPos ≠ sIdx := hne_s ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_1_10 : sPos ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_1_11 : sPos ≠ sTmp2 := hne_s ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_2_1 : sOutAddr ≠ sPos := hne_s ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_2_9 : sOutAddr ≠ sIdx := hne_s ⟨2, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_2_10 : sOutAddr ≠ sTmp1 := hne_s ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_2_11 : sOutAddr ≠ sTmp2 := hne_s ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_3_1 : sJbStart ≠ sPos := hne_s ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_3_2 : sJbStart ≠ sOutAddr := hne_s ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_3_9 : sJbStart ≠ sIdx := hne_s ⟨3, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_3_10 : sJbStart ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_3_11 : sJbStart ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_4_1 : sJbLen ≠ sPos := hne_s ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_4_2 : sJbLen ≠ sOutAddr := hne_s ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_4_9 : sJbLen ≠ sIdx := hne_s ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_4_10 : sJbLen ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_4_11 : sJbLen ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_7_1 : sConstR ≠ sPos := hne_s ⟨5, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_7_2 : sConstR ≠ sOutAddr := hne_s ⟨5, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_7_9 : sConstR ≠ sIdx := hne_s ⟨5, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_7_10 : sConstR ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_7_11 : sConstR ≠ sTmp2 := hne_s ⟨5, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_8_1 : sConst1 ≠ sPos := hne_s ⟨6, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_8_2 : sConst1 ≠ sOutAddr := hne_s ⟨6, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_8_9 : sConst1 ≠ sIdx := hne_s ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_8_10 : sConst1 ≠ sTmp1 := hne_s ⟨6, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_8_11 : sConst1 ≠ sTmp2 := hne_s ⟨6, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_9_1 : sIdx ≠ sPos := hne_s ⟨7, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_9_2 : sIdx ≠ sOutAddr := hne_s ⟨7, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_9_10 : sIdx ≠ sTmp1 := hne_s ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_9_11 : sIdx ≠ sTmp2 := hne_s ⟨7, by decide⟩ ⟨9, by decide⟩ (by decide)
  intro nRem
  induction nRem with
  | zero =>
    intro i0 wmL omL remL hi0 hn wm_i wm_js wm_jl wm_R wm_1 wm_pos wm_oa wm_oth hrl
    have hij : i0 = jb.length := by omega
    subst hij
    rw [evalMemStmt, dif_neg (by omega), if_neg (by rw [wm_i, wm_jl]; omega)]
    refine ⟨wmL, omL, remL - 36, rfl, by omega, by omega, by omega, fun _ _ => rfl, fun a => ?_⟩
    rw [if_neg (by rintro ⟨k, hk1, hk2, _⟩; omega)]
  | succ d ih =>
    intro i0 wmL omL remL hi0 hn wm_i wm_js wm_jl wm_R wm_1 wm_pos wm_oa wm_oth hrl
    have hij : i0 < jb.length := by omega
    have h_oa_cur : oa1 + R * (1 + w + i0) < R * u / 16 := hoa_bound (1 + w + i0) (by omega)
    have h_oa_next_lt : oa1 + R * (1 + w + i0) + R < 2 ^ w := by
      rw [show oa1 + R * (1 + w + i0) + R = oa1 + R * (1 + w + (i0 + 1)) by ring]
      exact hoa_le_bound _ (by omega)
    have h_jb_cur_lt : jbStart + i0 < 2 ^ w := by omega
    have h_pos_next_lt : pos1 + 1 + w + i0 + 1 < 2 ^ w := by omega
    have h_i_next_lt : i0 + 1 < 2 ^ w := by omega
    have hev1 : evalMemStmt w R A u Dc (.binOp .add sTmp1 sJbStart sIdx) wmL omL (remL - 36) =
        some (Function.update wmL sTmp1 (jbStart + i0), omL, remL - 36 - 42) := by
      simp [evalMemStmt, show ¬ remL - 36 < 42 by omega, wm_js, wm_i,
        evalMemBinOp_add_eq h_jb_cur_lt]
    set wm1 := Function.update wmL sTmp1 (jbStart + i0)
    have hwm1_t1 : wm1 sTmp1 = jbStart + i0 := by simp [wm1]
    have hjb_disj_i0 : wm1 (jbStart + i0) = if jb[i0]'hij then 1 else 0 := by
      have hnot : jbStart + i0 ∉ [sProc, sPos, sOutAddr, sIdx, sTmp1, sTmp2, sTmp3] :=
        hjb_disj7 i0 hij
      have heq_wm : wm1 (jbStart + i0) = wm (jbStart + i0) := by
        rw [← wm_oth (jbStart + i0) hnot]
        dsimp only [wm1]
        exact Function.update_of_ne (fun h => hnot (by simp [h])) _ _
      rw [heq_wm, hjb_mem i0 hij]
    have hev2 : evalMemStmt w R A u Dc (.loadInd sTmp2 sTmp1) wm1 omL (remL - 36 - 42) =
        some (Function.update wm1 sTmp2 (if jb[i0]'hij then 1 else 0), omL,
          remL - 36 - 42 - 30) := by
      simp [evalMemStmt, show ¬ remL - 36 - 42 < 30 by omega, hwm1_t1, hjb_disj_i0]
    set wm2 := Function.update wm1 sTmp2 (if jb[i0]'hij then 1 else 0)
    have hwm2_oa : wm2 sOutAddr = oa1 + R * (1 + w + i0) := by
      simp [wm2, wm1, Function.update_of_ne (hne_2_11),
        Function.update_of_ne (hne_2_10), wm_oa]
    have hwm2_t2 : wm2 sTmp2 = if jb[i0]'hij then 1 else 0 := by simp [wm2]
    have hbit_lt2 : (if jb[i0]'hij then 1 else 0) < 2 := by split_ifs <;> decide
    have hev3 : evalMemStmt w R A u Dc (.storeOut sOutAddr sTmp2) wm2 omL
        (remL - 36 - 42 - 30) =
        some (wm2, Function.update omL (oa1 + R * (1 + w + i0)) (if jb[i0]'hij then 1 else 0),
          remL - 36 - 42 - 30 - 30) := by
      simp only [evalMemStmt, hwm2_oa, hwm2_t2,
        if_neg (show ¬ (remL - 36 - 42 - 30 < 30 ∨ ¬ (oa1 + R * (1 + w + i0) < R * u / 16)
          ∨ ¬ (if jb[i0]'hij then 1 else 0) < 2) by omega)]
    set om3 := Function.update omL (oa1 + R * (1 + w + i0)) (if jb[i0]'hij then 1 else 0)
    have hwm2_pos : wm2 sPos = pos1 + 1 + w + i0 := by
      simp [wm2, wm1, Function.update_of_ne (hne_1_11),
        Function.update_of_ne (hne_1_10), wm_pos]
    have hwm2_1 : wm2 sConst1 = 1 := by
      simp [wm2, wm1, Function.update_of_ne (hne_8_11),
        Function.update_of_ne (hne_8_10), wm_1]
    have hev4 : evalMemStmt w R A u Dc (.binOp .add sPos sPos sConst1) wm2 om3
        (remL - 36 - 42 - 30 - 30) =
        some (Function.update wm2 sPos (pos1 + 1 + w + i0 + 1), om3,
          remL - 36 - 42 - 30 - 30 - 42) := by
      simp only [evalMemStmt, if_neg (show ¬ remL - 36 - 42 - 30 - 30 < 42 by omega),
        hwm2_pos, hwm2_1, evalMemBinOp_add_eq h_pos_next_lt]
    set wm4 := Function.update wm2 sPos (pos1 + 1 + w + i0 + 1)
    have hwm4_oa : wm4 sOutAddr = oa1 + R * (1 + w + i0) := by
      simp [wm4, hwm2_oa, Function.update_of_ne (hne_2_1)]
    have hwm4_R : wm4 sConstR = R := by
      simp [wm4, wm2, wm1, Function.update_of_ne (hne_7_1),
        Function.update_of_ne (hne_7_11),
        Function.update_of_ne (hne_7_10), wm_R]
    have hev5 : evalMemStmt w R A u Dc (.binOp .add sOutAddr sOutAddr sConstR) wm4 om3
        (remL - 36 - 42 - 30 - 30 - 42) =
        some (Function.update wm4 sOutAddr (oa1 + R * (1 + w + i0) + R), om3,
          remL - 36 - 42 - 30 - 30 - 42 - 42) := by
      simp only [evalMemStmt, if_neg (show ¬ remL - 36 - 42 - 30 - 30 - 42 < 42 by omega),
        hwm4_oa, hwm4_R, evalMemBinOp_add_eq h_oa_next_lt]
    set wm5 := Function.update wm4 sOutAddr (oa1 + R * (1 + w + i0) + R)
    have hwm5_i : wm5 sIdx = i0 := by
      simp [wm5, wm4, wm2, wm1, Function.update_of_ne (hne_9_2),
        Function.update_of_ne (hne_9_1),
        Function.update_of_ne (hne_9_11),
        Function.update_of_ne (hne_9_10), wm_i]
    have hwm5_1 : wm5 sConst1 = 1 := by
      simp [wm5, wm4, hwm2_1, Function.update_of_ne (hne_8_2),
        Function.update_of_ne (hne_8_1)]
    have hev6 : evalMemStmt w R A u Dc (.binOp .add sIdx sIdx sConst1) wm5 om3
        (remL - 36 - 42 - 30 - 30 - 42 - 42) =
        some (Function.update wm5 sIdx (i0 + 1), om3,
          remL - 36 - 42 - 30 - 30 - 42 - 42 - 42) := by
      simp only [evalMemStmt, if_neg (show ¬ remL - 36 - 42 - 30 - 30 - 42 - 42 < 42 by omega),
        hwm5_i, hwm5_1, evalMemBinOp_add_eq h_i_next_lt]
    set wm6 := Function.update wm5 sIdx (i0 + 1)
    have hbody : evalMemStmt w R A u Dc (mSeqList
        [ .binOp .add sTmp1 sJbStart sIdx, .loadInd sTmp2 sTmp1, .storeOut sOutAddr sTmp2,
          .binOp .add sPos sPos sConst1, .binOp .add sOutAddr sOutAddr sConstR,
          .binOp .add sIdx sIdx sConst1 ]) wmL omL (remL - 36) =
        some (wm6, om3, remL - 36 - 42 - 30 - 30 - 42 - 42 - 42) := by
      dsimp only [mSeqList]
      rw [evalMemStmt_seq_of_eq hev1 (by omega), evalMemStmt_seq_of_eq hev2 (by omega),
        evalMemStmt_seq_of_eq hev3 (by omega), evalMemStmt_seq_of_eq hev4 (by omega),
        evalMemStmt_seq_of_eq hev5 (by omega), hev6]
    have hnot36 : ¬ remL < 36 := by
      have : 36 + 300 * (d + 1) ≤ remL := hrl
      omega
    have hnotstep : ¬ (remL - 36 - 42 - 30 - 30 - 42 - 42 - 42 < 30 ∨
        remL ≤ remL - 36 - 42 - 30 - 30 - 42 - 42 - 42) := by
      have : 36 + 300 * (d + 1) ≤ remL := hrl
      omega
    have hlt_jb : wmL sIdx < wmL sJbLen := by rw [wm_i, wm_jl]; exact hij
    rw [evalMemStmt, dif_neg hnot36, if_pos hlt_jb, hbody]
    dsimp only
    rw [dif_neg hnotstep]
    obtain ⟨wmL', omL', remL', hevRec, hremRec, hposRec, hoaRec, hothRec, homRec⟩ :=
      ih (i0 + 1) wm6 om3 (remL - 36 - 42 - 30 - 30 - 42 - 42 - 42 - 30)
        (by omega) (by omega)
        (by simp [wm6])
        (by simp [wm6, wm5, wm4, wm2, wm1, Function.update_of_ne (hne_3_9),
              Function.update_of_ne (hne_3_2),
              Function.update_of_ne (hne_3_1),
              Function.update_of_ne (hne_3_11),
              Function.update_of_ne (hne_3_10), wm_js])
        (by simp [wm6, wm5, wm4, wm2, wm1, Function.update_of_ne (hne_4_9),
              Function.update_of_ne (hne_4_2),
              Function.update_of_ne (hne_4_1),
              Function.update_of_ne (hne_4_11),
              Function.update_of_ne (hne_4_10), wm_jl])
        (by simp [wm6, wm5, hwm4_R, Function.update_of_ne (hne_7_9),
              Function.update_of_ne (hne_7_2)])
        (by simp [wm6, hwm5_1, Function.update_of_ne (hne_8_9)])
        (by simp [wm6, wm5, wm4, Function.update_of_ne (hne_1_9),
              Function.update_of_ne (hne_1_2)]; omega)
        (by simp [wm6, wm5, Function.update_of_ne (hne_2_9)]; ring)
        (fun k hk => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
          rw [← wm_oth k (by simp [hk])]
          simp [wm6, wm5, wm4, wm2, wm1, Function.update_of_ne hk.2.2.2.1,
            Function.update_of_ne hk.2.2.1, Function.update_of_ne hk.2.1,
            Function.update_of_ne hk.2.2.2.2.2.1, Function.update_of_ne hk.2.2.2.2.1])
        (by omega)
    refine ⟨wmL', omL', remL', hevRec, by omega, hposRec, hoaRec,
      fun k hk => ?_, fun a => ?_⟩
    · rw [hothRec k hk]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      simp [wm6, wm5, wm4, wm2, wm1, Function.update_of_ne hk.2.2.1,
        Function.update_of_ne hk.2.1, Function.update_of_ne hk.1,
        Function.update_of_ne hk.2.2.2.2, Function.update_of_ne hk.2.2.2.1]
    · rw [homRec a]
      by_cases h1 : ∃ k, i0 + 1 ≤ k ∧ k < jb.length ∧ a = oa1 + R * (1 + w + k)
      · have h2 : ∃ k, i0 ≤ k ∧ k < jb.length ∧ a = oa1 + R * (1 + w + k) := by
          rcases h1 with ⟨k, hk1, hk2, rfl⟩
          exact ⟨k, by omega, hk2, rfl⟩
        rw [if_pos h1, if_pos h2]
      · rw [if_neg h1]
        by_cases h0 : a = oa1 + R * (1 + w + i0)
        · have hex : ∃ k, i0 ≤ k ∧ k < jb.length ∧ a = oa1 + R * (1 + w + k) :=
            ⟨i0, le_rfl, hij, h0⟩
          rw [if_pos hex]
          have hdiv : (a - oa1) / R = 1 + w + i0 := by
            rw [h0, Nat.add_sub_cancel_left, Nat.mul_comm R, Nat.mul_div_cancel _ hR_pos]
          rw [hdiv, show 1 + w + i0 - (1 + w) = i0 by omega, dif_pos hij]
          dsimp only [om3]
          rw [h0, Function.update_self]
        · rw [if_neg (by
            rintro ⟨k, hk1, hk2, rfl⟩
            rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
            · exact h0 rfl
            · exact h1 ⟨k, hlt, hk2, rfl⟩)]
          dsimp only [om3]
          exact Function.update_of_ne h0 _ _

private lemma evalMemStmt_mEmitSerializedJob_wrap
    (sProc sPos sOutAddr sJbStart sJbLen sConstW sConstU16 sConstR sConst1
      sIdx sTmp1 sTmp2 sTmp3 : ℕ)
    (hDisj : [sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstW, sConstU16, sConstR, sConst1,
      sIdx, sTmp1, sTmp2, sTmp3].Nodup)
    {w R u16 stProc stPos jbLen rem : ℕ} {A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hR_lt : R < 2 ^ w)
    (hsum1 : stPos + 1 < 2 ^ w) (hsum2 : stPos + 1 + w < 2 ^ w)
    (hsum3 : stPos + 1 + w + jbLen < 2 ^ w)
    (hS_proc : wm sProc = stProc) (hS_pos : wm sPos = stPos)
    (hS_oa : wm sOutAddr = stProc + R * stPos)
    (hS_jl : wm sJbLen = jbLen) (hS_w : wm sConstW = w) (hS_u16 : wm sConstU16 = u16)
    (hS_R : wm sConstR = R) (hS_1 : wm sConst1 = 1)
    (hproc1_lt : (if stPos + 1 + w + jbLen ≤ u16 then stProc else stProc + 1) < R)
    (hrem_w : 360 ≤ rem) :
    ∃ wmW remW,
      (∀ rest : MemStmt,
        evalMemStmt w R A u Dc
          ((MemStmt.binOp .add sTmp1 sPos sConst1).seq
            ((MemStmt.binOp .add sTmp1 sTmp1 sConstW).seq
              ((MemStmt.binOp .add sTmp1 sTmp1 sJbLen).seq
                ((MemStmt.binOp .ult sTmp2 sConstU16 sTmp1).seq
                  ((MemStmt.ifZero sTmp2 .nop
                    (mSeqList
                      [ .binOp .add sProc sProc sConst1,
                        mAssertLt sProc sConstR sTmp3,
                        .setConst sPos 0,
                        .copy sOutAddr sProc ])).seq rest)))))
          wm om rem = evalMemStmt w R A u Dc rest wmW om remW) ∧
      rem - 360 ≤ remW ∧
      wmW sProc = (if stPos + 1 + w + jbLen ≤ u16 then stProc else stProc + 1) ∧
      wmW sPos = (if stPos + 1 + w + jbLen ≤ u16 then stPos else 0) ∧
      wmW sOutAddr = (if stPos + 1 + w + jbLen ≤ u16 then stProc + R * stPos else stProc + 1) ∧
      (∀ k, k ∉ [sProc, sPos, sOutAddr, sIdx, sTmp1, sTmp2, sTmp3] → wmW k = wm k) := by
  have hInj : Function.Injective [sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstW, sConstU16,
      sConstR, sConst1, sIdx, sTmp1, sTmp2, sTmp3].get :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 13, i ≠ j →
      [sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstW, sConstU16, sConstR, sConst1, sIdx,
        sTmp1, sTmp2, sTmp3].get i ≠
      [sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstW, sConstU16, sConstR, sConst1, sIdx,
        sTmp1, sTmp2, sTmp3].get j :=
    fun _ _ hij => hInj.ne hij
  have hne_0_1 : sProc ≠ sPos := hne_s ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_0_2 : sProc ≠ sOutAddr := hne_s ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_0_10 : sProc ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_0_11 : sProc ≠ sTmp2 := hne_s ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_0_12 : sProc ≠ sTmp3 := hne_s ⟨0, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_1_2 : sPos ≠ sOutAddr := hne_s ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_1_10 : sPos ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_1_11 : sPos ≠ sTmp2 := hne_s ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_2_10 : sOutAddr ≠ sTmp1 := hne_s ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_2_11 : sOutAddr ≠ sTmp2 := hne_s ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_4_10 : sJbLen ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_5_10 : sConstW ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_6_10 : sConstU16 ≠ sTmp1 := hne_s ⟨6, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_7_0 : sConstR ≠ sProc := hne_s ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_7_10 : sConstR ≠ sTmp1 := hne_s ⟨7, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_7_11 : sConstR ≠ sTmp2 := hne_s ⟨7, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_8_10 : sConst1 ≠ sTmp1 := hne_s ⟨8, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_8_11 : sConst1 ≠ sTmp2 := hne_s ⟨8, by decide⟩ ⟨11, by decide⟩ (by decide)
  let fitSame : Prop := stPos + 1 + w + jbLen ≤ u16
  let proc1 := if fitSame then stProc else stProc + 1
  let pos1 := if fitSame then stPos else 0
  let oa1 := if fitSame then stProc + R * stPos else stProc + 1
  have hp1 : evalMemStmt w R A u Dc (.binOp .add sTmp1 sPos sConst1) wm om rem =
      some (Function.update wm sTmp1 (stPos + 1), om, rem - 42) := by
    simp [evalMemStmt, show ¬ rem < 42 by omega, hS_pos, hS_1, evalMemBinOp_add_eq hsum1]
  set wmP1 := Function.update wm sTmp1 (stPos + 1)
  have hp2 : evalMemStmt w R A u Dc (.binOp .add sTmp1 sTmp1 sConstW) wmP1 om (rem - 42) =
      some (Function.update wmP1 sTmp1 (stPos + 1 + w), om, rem - 42 - 42) := by
    simp [evalMemStmt, show ¬ rem - 42 < 42 by omega, wmP1,
      Function.update_of_ne (hne_5_10), hS_w, evalMemBinOp_add_eq hsum2]
  set wmP2 := Function.update wmP1 sTmp1 (stPos + 1 + w)
  have hp3 : evalMemStmt w R A u Dc (.binOp .add sTmp1 sTmp1 sJbLen) wmP2 om (rem - 42 - 42) =
      some (Function.update wmP2 sTmp1 (stPos + 1 + w + jbLen), om, rem - 42 - 42 - 42) := by
    simp [evalMemStmt, show ¬ rem - 42 - 42 < 42 by omega, wmP2, wmP1,
      Function.update_of_ne (hne_4_10), hS_jl, evalMemBinOp_add_eq hsum3]
  set wmP3 := Function.update wmP2 sTmp1 (stPos + 1 + w + jbLen)
  have hp4 : evalMemStmt w R A u Dc (.binOp .ult sTmp2 sConstU16 sTmp1) wmP3 om
      (rem - 42 - 42 - 42) =
      some (Function.update wmP3 sTmp2 (if fitSame then 0 else 1), om,
        rem - 42 - 42 - 42 - 42) := by
    have hP3_u16 : wmP3 sConstU16 = u16 := by
      dsimp only [wmP3, wmP2, wmP1]
      rw [Function.update_of_ne (hne_6_10), Function.update_of_ne (hne_6_10),
        Function.update_of_ne (hne_6_10), hS_u16]
    simp only [evalMemStmt, if_neg (show ¬ rem - 42 - 42 - 42 < 42 by omega)]
    rw [hP3_u16, show wmP3 sTmp1 = stPos + 1 + w + jbLen by simp [wmP3], evalMemBinOp]
    by_cases hlt : u16 < stPos + 1 + w + jbLen
    · have hf : ¬ fitSame := by dsimp only [fitSame]; omega
      simp [hlt, hf]
    · have hf : fitSame := by dsimp only [fitSame]; omega
      simp [hlt, hf]
  set wmP4 := Function.update wmP3 sTmp2 (if fitSame then 0 else 1)
  have hwrap : ∃ wmW remW,
      evalMemStmt w R A u Dc
        (.ifZero sTmp2 .nop
          (mSeqList
            [ .binOp .add sProc sProc sConst1,
              mAssertLt sProc sConstR sTmp3,
              .setConst sPos 0,
              .copy sOutAddr sProc ]))
        wmP4 om (rem - 42 - 42 - 42 - 42) = some (wmW, om, remW) ∧
      rem - 360 ≤ remW ∧
      wmW sProc = proc1 ∧ wmW sPos = pos1 ∧ wmW sOutAddr = oa1 ∧
      (∀ k, k ∉ [sProc, sPos, sOutAddr, sIdx, sTmp1, sTmp2, sTmp3] → wmW k = wm k) := by
    by_cases hf : fitSame
    · rw [evalMemStmt, if_neg (by omega), if_pos (by simp [wmP4, hf]), evalMemStmt]
      refine ⟨wmP4, rem - 42 - 42 - 42 - 42 - 18, rfl, by omega, ?_, ?_, ?_, fun k hk => ?_⟩
      · simp [wmP4, wmP3, wmP2, wmP1, Function.update_of_ne (hne_0_11),
          Function.update_of_ne (hne_0_10), hS_proc, proc1, hf]
      · simp [wmP4, wmP3, wmP2, wmP1, Function.update_of_ne (hne_1_11),
          Function.update_of_ne (hne_1_10), hS_pos, pos1, hf]
      · simp [wmP4, wmP3, wmP2, wmP1, Function.update_of_ne (hne_2_11),
          Function.update_of_ne (hne_2_10), hS_oa, oa1, hf]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
        simp [wmP4, wmP3, wmP2, wmP1, Function.update_of_ne hk.2.2.2.2.2.1,
          Function.update_of_ne hk.2.2.2.2.1]
    · have hproc1_R : proc1 < R := by simpa [proc1, fitSame] using hproc1_lt
      have hproc1_eq : proc1 = stProc + 1 := by simp [proc1, hf]
      have hwrap_1 : evalMemStmt w R A u Dc (.binOp .add sProc sProc sConst1) wmP4 om
          (rem - 42 - 42 - 42 - 42 - 24) =
          some (Function.update wmP4 sProc (stProc + 1), om,
            rem - 42 - 42 - 42 - 42 - 24 - 42) := by
        simp [evalMemStmt, show ¬ rem - 42 - 42 - 42 - 42 - 24 < 42 by omega, wmP4, wmP3, wmP2,
          wmP1, Function.update_of_ne (hne_0_11),
          Function.update_of_ne (hne_0_10),
          Function.update_of_ne (hne_8_11),
          Function.update_of_ne (hne_8_10), hS_proc, hS_1,
          evalMemBinOp_add_eq (lt_trans (hproc1_eq ▸ hproc1_R) hR_lt)]
      set wmW1 := Function.update wmP4 sProc (stProc + 1)
      have hwmW1_lt : wmW1 sProc < wmW1 sConstR := by
        simp [wmW1, wmP4, wmP3, wmP2, wmP1, Function.update_of_ne (hne_7_0),
          Function.update_of_ne (hne_7_11),
          Function.update_of_ne (hne_7_10), hS_R, ← hproc1_eq, hproc1_R]
      have hw2_ev : evalMemStmt w R A u Dc (mAssertLt sProc sConstR sTmp3) wmW1 om
          (rem - 42 - 42 - 42 - 42 - 24 - 42) =
          some (Function.update wmW1 sTmp3 1, om, rem - 42 - 42 - 42 - 42 - 24 - 42 - 66) := by
        have hw2a : evalMemStmt w R A u Dc (.binOp .ult sTmp3 sProc sConstR) wmW1 om
            (rem - 42 - 42 - 42 - 42 - 24 - 42) =
            some (Function.update wmW1 sTmp3 1, om,
              rem - 42 - 42 - 42 - 42 - 24 - 42 - 42) := by
          simp only [evalMemStmt,
            if_neg (show ¬ rem - 42 - 42 - 42 - 42 - 24 - 42 < 42 by omega),
            evalMemBinOp, if_pos hwmW1_lt]
        have hw2b : evalMemStmt w R A u Dc (.assertNZ sTmp3) (Function.update wmW1 sTmp3 1) om
            (rem - 42 - 42 - 42 - 42 - 24 - 42 - 42) =
            some (Function.update wmW1 sTmp3 1, om,
              rem - 42 - 42 - 42 - 42 - 24 - 42 - 66) := by
          rw [evalMemStmt, if_neg (by simp; omega)]
          exact congrArg (fun r => some (Function.update wmW1 sTmp3 1, om, r)) (by omega)
        dsimp only [mAssertLt, mSeqList]
        rw [evalMemStmt_seq_of_eq hw2a (by omega), hw2b]
      set wmW2 := Function.update wmW1 sTmp3 1
      have hw3_ev : evalMemStmt w R A u Dc (.setConst sPos 0) wmW2 om
          (rem - 42 - 42 - 42 - 42 - 24 - 42 - 66) =
          some (Function.update wmW2 sPos 0, om,
            rem - 42 - 42 - 42 - 42 - 24 - 42 - 66 - 18) := by
        simp [evalMemStmt, show ¬ rem - 42 - 42 - 42 - 42 - 24 - 42 - 66 < 18 by omega,
          ramWordMask, Nat.zero_mod]
      set wmW3 := Function.update wmW2 sPos 0
      have hw4_ev : evalMemStmt w R A u Dc (.copy sOutAddr sProc) wmW3 om
          (rem - 42 - 42 - 42 - 42 - 24 - 42 - 66 - 18) =
          some (Function.update wmW3 sOutAddr proc1, om,
            rem - 42 - 42 - 42 - 42 - 24 - 42 - 66 - 18 - 24) := by
        simp only [evalMemStmt,
          if_neg (show ¬ rem - 42 - 42 - 42 - 42 - 24 - 42 - 66 - 18 < 24 by omega)]
        rw [show wmW3 sProc = proc1 by
          simp [wmW3, wmW2, wmW1, Function.update_of_ne (hne_0_1),
            Function.update_of_ne (hne_0_12), hproc1_eq]]
      set wmW4 := Function.update wmW3 sOutAddr proc1
      have hev_br : evalMemStmt w R A u Dc
          (.ifZero sTmp2 .nop (mSeqList [.binOp .add sProc sProc sConst1,
            mAssertLt sProc sConstR sTmp3, .setConst sPos 0, .copy sOutAddr sProc]))
          wmP4 om (rem - 42 - 42 - 42 - 42) =
          some (wmW4, om, rem - 42 - 42 - 42 - 42 - 24 - 42 - 66 - 18 - 24) := by
        rw [evalMemStmt, if_neg (by omega), if_neg (by simp [wmP4, hf])]
        dsimp only [mSeqList]
        rw [evalMemStmt_seq_of_eq hwrap_1 (by omega), evalMemStmt_seq_of_eq hw2_ev (by omega),
          evalMemStmt_seq_of_eq hw3_ev (by omega), hw4_ev]
      refine ⟨wmW4, rem - 42 - 42 - 42 - 42 - 24 - 42 - 66 - 18 - 24, hev_br, by omega,
        ?_, ?_, ?_, fun k hk => ?_⟩
      · simp [wmW4, wmW3, wmW2, wmW1, Function.update_of_ne (hne_0_2),
          Function.update_of_ne (hne_0_1),
          Function.update_of_ne (hne_0_12), hproc1_eq]
      · simp [wmW4, wmW3, Function.update_of_ne (hne_1_2), pos1, hf]
      · simp [wmW4, oa1, proc1, hf]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
        simp [wmW4, wmW3, wmW2, wmW1, wmP4, wmP3, wmP2, wmP1,
          Function.update_of_ne hk.2.2.1, Function.update_of_ne hk.2.1,
          Function.update_of_ne hk.2.2.2.2.2.2, Function.update_of_ne hk.1,
          Function.update_of_ne hk.2.2.2.2.2.1, Function.update_of_ne hk.2.2.2.2.1]
  rcases hwrap with ⟨wmW, remW, hw_ev, hw_rem, hw_proc, hw_pos, hw_oa, hw_oth⟩
  have hw_le : remW ≤ rem - 42 - 42 - 42 - 42 := evalMemStmt_rem_le _ _ _ _ _ _ _ hw_ev
  refine ⟨wmW, remW, fun rest => ?_, hw_rem, hw_proc, hw_pos, hw_oa, hw_oth⟩
  rw [evalMemStmt_seq_of_eq hp1 (by omega), evalMemStmt_seq_of_eq hp2 (by omega),
    evalMemStmt_seq_of_eq hp3 (by omega), evalMemStmt_seq_of_eq hp4 (by omega),
    evalMemStmt_seq_of_eq hw_ev (by omega)]

open Classical in
private lemma evalMemStmt_mEmitSerializedJob_mid
    (sProc sPos sOutAddr sJbStart sJbLen sConstW sConstU16 sConstR sConst1
      sIdx sTmp1 sTmp2 sTmp3 : ℕ)
    (hDisj : [sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstW, sConstU16, sConstR, sConst1,
      sIdx, sTmp1, sTmp2, sTmp3].Nodup)
    {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 2 ≤ w) (hw_lt : w < 2 ^ w) (hR_lt : R < 2 ^ w) (hR_pos : 0 < R)
    (u16 : ℕ) (hu16 : u16 = u / 16) (h2u16 : 2 * u16 < 2 ^ w) (hRu16 : R * (u16 + 1) < 2 ^ w)
    (st : ℕ × ℕ × (ℕ → ℕ → Bool)) (jb : List Bool)
    (hst_p : st.1 < R) (hst_pos : st.2.1 ≤ u16)
    (hfit_step : (packJobsStep w u16 st jb).1 < R)
    (hjb_len_u : 1 + w + jb.length ≤ u16) (hjb_w : jb.length < 2 ^ w)
    (wm om : ℕ → ℕ) (jbStart : ℕ)
    (hS_proc : wm sProc = st.1) (hS_pos : wm sPos = st.2.1)
    (hS_oa : wm sOutAddr = st.1 + R * st.2.1) (hS_js : wm sJbStart = jbStart)
    (hS_jl : wm sJbLen = jb.length) (hS_w : wm sConstW = w) (hS_u16 : wm sConstU16 = u16)
    (hS_R : wm sConstR = R) (hS_1 : wm sConst1 = 1)
    (rem : ℕ) (hrem : 900 + 400 * (w + jb.length) ≤ rem) :
    let fitSame := st.2.1 + 1 + w + jb.length ≤ u16
    let proc1 := if fitSame then st.1 else st.1 + 1
    let pos1 := if fitSame then st.2.1 else 0
    let oa1 := if fitSame then st.1 + R * st.2.1 else st.1 + 1
    ∃ wmB0 omL remB0,
      (∀ rest : MemStmt,
        evalMemStmt w R A u Dc
          ((MemStmt.binOp .add sTmp1 sPos sConst1).seq
            ((MemStmt.binOp .add sTmp1 sTmp1 sConstW).seq
              ((MemStmt.binOp .add sTmp1 sTmp1 sJbLen).seq
                ((MemStmt.binOp .ult sTmp2 sConstU16 sTmp1).seq
                  ((MemStmt.ifZero sTmp2 .nop
                    (mSeqList
                      [ .binOp .add sProc sProc sConst1,
                        mAssertLt sProc sConstR sTmp3,
                        .setConst sPos 0,
                        .copy sOutAddr sProc ])).seq
                    ((MemStmt.storeOut sOutAddr sConst1).seq
                      ((MemStmt.binOp .add sPos sPos sConst1).seq
                        ((MemStmt.binOp .add sOutAddr sOutAddr sConstR).seq
                          ((MemStmt.setConst sIdx 0).seq
                            ((MemStmt.whileLt sIdx sConstW
                              (mSeqList
                                [ .binOp .sub sTmp1 sConstW sConst1,
                                  .binOp .sub sTmp1 sTmp1 sIdx,
                                  .binOp .shr sTmp2 sJbLen sTmp1,
                                  .binOp .band sTmp2 sTmp2 sConst1,
                                  .storeOut sOutAddr sTmp2,
                                  .binOp .add sPos sPos sConst1,
                                  .binOp .add sOutAddr sOutAddr sConstR,
                                  .binOp .add sIdx sIdx sConst1 ])).seq
                              ((MemStmt.setConst sIdx 0).seq rest)))))))))))
          wm om rem = evalMemStmt w R A u Dc rest wmB0 omL remB0) ∧
      rem - (590 + 390 * w) ≤ remB0 ∧
      wmB0 sProc = proc1 ∧ wmB0 sIdx = 0 ∧ wmB0 sJbStart = jbStart ∧
      wmB0 sJbLen = jb.length ∧ wmB0 sConstR = R ∧ wmB0 sConst1 = 1 ∧
      wmB0 sPos = pos1 + 1 + w ∧ wmB0 sOutAddr = oa1 + R * (1 + w) ∧
      (∀ k, k ∉ [sProc, sPos, sOutAddr, sIdx, sTmp1, sTmp2, sTmp3] → wmB0 k = wm k) ∧
      (∀ a, omL a =
        if ∃ k, 0 ≤ k ∧ k < w ∧ a = oa1 + R * (1 + k) then
          if jb.length.testBit (w - 1 - ((a - oa1) / R - 1)) then 1 else 0
        else if a = oa1 then 1 else om a) := by
  classical
  have hInj : Function.Injective ([sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstW, sConstU16,
      sConstR, sConst1, sIdx, sTmp1, sTmp2, sTmp3].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ (i j : Fin 13), i ≠ j →
      ([sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstW, sConstU16, sConstR, sConst1,
        sIdx, sTmp1, sTmp2, sTmp3].get i) ≠
      ([sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstW, sConstU16, sConstR, sConst1,
        sIdx, sTmp1, sTmp2, sTmp3].get j) := fun i j hij => hInj.ne hij
  have hne_0_1 : sProc ≠ sPos := hne_s ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_0_2 : sProc ≠ sOutAddr := hne_s ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_0_9 : sProc ≠ sIdx := hne_s ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_0_10 : sProc ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_0_11 : sProc ≠ sTmp2 := hne_s ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_1_2 : sPos ≠ sOutAddr := hne_s ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_1_9 : sPos ≠ sIdx := hne_s ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_2_1 : sOutAddr ≠ sPos := hne_s ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_2_9 : sOutAddr ≠ sIdx := hne_s ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_3_0 : sJbStart ≠ sProc := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_1 : sJbStart ≠ sPos := hne_s ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_3_2 : sJbStart ≠ sOutAddr := hne_s ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_3_9 : sJbStart ≠ sIdx := hne_s ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_3_10 : sJbStart ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_3_11 : sJbStart ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_3_12 : sJbStart ≠ sTmp3 := hne_s ⟨3, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_4_0 : sJbLen ≠ sProc := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_1 : sJbLen ≠ sPos := hne_s ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_4_2 : sJbLen ≠ sOutAddr := hne_s ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_4_9 : sJbLen ≠ sIdx := hne_s ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_4_10 : sJbLen ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_4_11 : sJbLen ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_4_12 : sJbLen ≠ sTmp3 := hne_s ⟨4, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_5_0 : sConstW ≠ sProc := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_1 : sConstW ≠ sPos := hne_s ⟨5, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_5_2 : sConstW ≠ sOutAddr := hne_s ⟨5, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_5_9 : sConstW ≠ sIdx := hne_s ⟨5, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_5_10 : sConstW ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_5_11 : sConstW ≠ sTmp2 := hne_s ⟨5, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_5_12 : sConstW ≠ sTmp3 := hne_s ⟨5, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_7_0 : sConstR ≠ sProc := hne_s ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_7_1 : sConstR ≠ sPos := hne_s ⟨7, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_7_2 : sConstR ≠ sOutAddr := hne_s ⟨7, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_7_9 : sConstR ≠ sIdx := hne_s ⟨7, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_7_10 : sConstR ≠ sTmp1 := hne_s ⟨7, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_7_11 : sConstR ≠ sTmp2 := hne_s ⟨7, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_7_12 : sConstR ≠ sTmp3 := hne_s ⟨7, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_8_0 : sConst1 ≠ sProc := hne_s ⟨8, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_8_1 : sConst1 ≠ sPos := hne_s ⟨8, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_8_2 : sConst1 ≠ sOutAddr := hne_s ⟨8, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_8_9 : sConst1 ≠ sIdx := hne_s ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_8_10 : sConst1 ≠ sTmp1 := hne_s ⟨8, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_8_11 : sConst1 ≠ sTmp2 := hne_s ⟨8, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_8_12 : sConst1 ≠ sTmp3 := hne_s ⟨8, by decide⟩ ⟨12, by decide⟩ (by decide)
  let fitSame := st.2.1 + 1 + w + jb.length ≤ u16
  let proc1 := if fitSame then st.1 else st.1 + 1
  let pos1 := if fitSame then st.2.1 else 0
  let oa1 := if fitSame then st.1 + R * st.2.1 else st.1 + 1
  have hproc1_lt : proc1 < R := by
    dsimp only [proc1, fitSame]
    split_ifs with hf
    · exact hst_p
    · have hfit' := hfit_step
      rcases st with ⟨proc, curPos, mem⟩
      dsimp only [packJobsStep] at hfit'
      rw [serializeJob_length, if_neg (by dsimp only at hf; omega)] at hfit'
      exact hfit'
  have hpos1_le : pos1 + (1 + w + jb.length) ≤ u16 := by
    dsimp only [pos1, fitSame]
    split_ifs with hf <;> omega
  have hoa1_eq : oa1 = proc1 + R * pos1 := by
    dsimp only [oa1, proc1, pos1, fitSame]
    split_ifs <;> simp
  have hoa_bound : ∀ t, t < 1 + w + jb.length → oa1 + R * t < R * u / 16 := by
    intro t ht
    rw [hoa1_eq, Nat.add_assoc, ← Nat.mul_add]
    have hpt : pos1 + t + 1 ≤ u16 := by omega
    have h1 : proc1 + R * (pos1 + t) < R * (pos1 + t + 1) := by
      rw [Nat.mul_add R (pos1 + t) 1, Nat.mul_one, Nat.mul_add]
      omega
    have hRu16_le : R * u16 ≤ R * u / 16 := by
      rw [hu16]
      refine (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr ?_
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left R (Nat.div_mul_le_self u 16)
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 (Nat.mul_le_mul_left R hpt)) hRu16_le
  have hoa_le_bound : ∀ t, t ≤ 1 + w + jb.length → oa1 + R * t < 2 ^ w := by
    intro t ht
    rw [hoa1_eq, Nat.add_assoc, ← Nat.mul_add]
    have hpt : pos1 + t + 1 ≤ u16 + 1 := by omega
    have h1 : proc1 + R * (pos1 + t) < R * (pos1 + t + 1) := by
      rw [Nat.mul_add R (pos1 + t) 1, Nat.mul_one, Nat.mul_add]
      omega
    exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_left R hpt) hRu16.le)
  have hsum1 : st.2.1 + 1 < 2 ^ w := by omega
  have hsum2 : st.2.1 + 1 + w < 2 ^ w := by omega
  have hsum3 : st.2.1 + 1 + w + jb.length < 2 ^ w := by omega
  have hDisj9 : [sPos, sOutAddr, sJbLen, sConstW, sConstR, sConst1, sIdx, sTmp1, sTmp2].Nodup :=
    nodup_get_fin hDisj 13 rfl [1, 2, 4, 5, 7, 8, 9, 10, 11] (by decide)
  have hLenLoop := evalMemStmt_mEmitSerializedJob_lenLoop (w := w) (R := R) (A := A)
    (u := u) (Dc := Dc) sPos sOutAddr sJbLen sConstW sConstR sConst1 sIdx sTmp1 sTmp2
    hDisj9 hw hw_lt hR_pos jb.length pos1 oa1 hjb_w (by omega) hoa_bound hoa_le_bound
  obtain ⟨wmW, remW, hw_ev, hw_rem, hw_proc, hw_pos, hw_oa, hw_oth⟩ :=
    evalMemStmt_mEmitSerializedJob_wrap sProc sPos sOutAddr sJbStart sJbLen sConstW sConstU16
      sConstR sConst1 sIdx sTmp1 sTmp2 sTmp3 hDisj (rem := rem) hR_lt hsum1 hsum2 hsum3 hS_proc
      hS_pos hS_oa hS_jl hS_w hS_u16 hS_R hS_1 hproc1_lt (by omega)
  have hW_w : wmW sConstW = w := hw_oth sConstW (by
    simp [hne_5_0, hne_5_1, hne_5_2, hne_5_9, hne_5_10, hne_5_11, hne_5_12]) ▸ hS_w
  have hW_jl : wmW sJbLen = jb.length := hw_oth sJbLen (by
    simp [hne_4_0, hne_4_1, hne_4_2, hne_4_9, hne_4_10, hne_4_11, hne_4_12]) ▸ hS_jl
  have hW_R : wmW sConstR = R := hw_oth sConstR (by
    simp [hne_7_0, hne_7_1, hne_7_2, hne_7_9, hne_7_10, hne_7_11, hne_7_12]) ▸ hS_R
  have hW_1 : wmW sConst1 = 1 := hw_oth sConst1 (by
    simp [hne_8_0, hne_8_1, hne_8_2, hne_8_9, hne_8_10, hne_8_11, hne_8_12]) ▸ hS_1
  have h_oa_cur0 : oa1 < R * u / 16 := by simpa using hoa_bound 0 (by omega)
  have hst1 : evalMemStmt w R A u Dc (.storeOut sOutAddr sConst1) wmW om remW =
      some (wmW, Function.update om oa1 1, remW - 30) := by
    dsimp only [oa1, fitSame] at h_oa_cur0 ⊢
    have hcond : ¬ (remW < 30 ∨
        ¬ ((if st.2.1 + 1 + w + jb.length ≤ u16 then st.1 + R * st.2.1 else st.1 + 1) <
          R * u / 16) ∨ ¬ (1 < 2)) := by
      push Not; exact ⟨by omega, h_oa_cur0, by decide⟩
    rw [evalMemStmt, hw_oa, hW_1, if_neg hcond]
  set omS := Function.update om oa1 1
  have hst2 : evalMemStmt w R A u Dc (.binOp .add sPos sPos sConst1) wmW omS (remW - 30) =
      some (Function.update wmW sPos (pos1 + 1), omS, remW - 30 - 42) := by
    dsimp only [pos1, fitSame]
    have hpos_add : (if st.2.1 + 1 + w + jb.length ≤ u16 then st.2.1 else 0) + 1 < 2 ^ w := by
      dsimp only [pos1, fitSame] at hpos1_le; omega
    simp [evalMemStmt, show ¬ remW - 30 < 42 by omega, hw_pos, hW_1,
      evalMemBinOp_add_eq hpos_add]
  set wmS2 := Function.update wmW sPos (pos1 + 1)
  have h_oa_1_lt : oa1 + R < 2 ^ w := by
    simpa [Nat.mul_one] using hoa_le_bound 1 (by omega)
  have hst3 : evalMemStmt w R A u Dc (.binOp .add sOutAddr sOutAddr sConstR) wmS2 omS
      (remW - 30 - 42) =
      some (Function.update wmS2 sOutAddr (oa1 + R), omS, remW - 30 - 42 - 42) := by
    dsimp only [oa1, fitSame] at h_oa_1_lt ⊢
    simp [evalMemStmt, show ¬ remW - 30 - 42 < 42 by omega, wmS2,
      Function.update_of_ne (hne_2_1), hw_oa,
      Function.update_of_ne (hne_7_1), hW_R, evalMemBinOp_add_eq h_oa_1_lt]
  set wmS3 := Function.update wmS2 sOutAddr (oa1 + R)
  have hst4 : evalMemStmt w R A u Dc (.setConst sIdx 0) wmS3 omS (remW - 30 - 42 - 42) =
      some (Function.update wmS3 sIdx 0, omS, remW - 30 - 42 - 42 - 18) := by
    simp [evalMemStmt, show ¬ remW - 30 - 42 - 42 < 18 by omega, ramWordMask, Nat.zero_mod]
  set wmS4 := Function.update wmS3 sIdx 0
  obtain ⟨wmL, omL, remL, hevL, hremL, hposL, hoaL, hothL, homL⟩ :=
    hLenLoop w 0 wmS4 omS (remW - 30 - 42 - 42 - 18) (Nat.zero_le _) (Nat.sub_zero w).symm
      (by simp [wmS4])
      (by simp [wmS4, wmS3, wmS2, Function.update_of_ne (hne_5_9),
        Function.update_of_ne (hne_5_2), Function.update_of_ne (hne_5_1), hW_w])
      (by simp [wmS4, wmS3, wmS2, Function.update_of_ne (hne_4_9),
        Function.update_of_ne (hne_4_2), Function.update_of_ne (hne_4_1), hW_jl])
      (by simp [wmS4, wmS3, wmS2, Function.update_of_ne (hne_7_9),
        Function.update_of_ne (hne_7_2), Function.update_of_ne (hne_7_1), hW_R])
      (by simp [wmS4, wmS3, wmS2, Function.update_of_ne (hne_8_9),
        Function.update_of_ne (hne_8_2), Function.update_of_ne (hne_8_1), hW_1])
      (by simp [wmS4, wmS3, Function.update_of_ne (hne_1_9),
        Function.update_of_ne (hne_1_2), wmS2])
      (by simp [wmS4, Function.update_of_ne (hne_2_9), wmS3])
      (by omega)
  have hL_le : remL ≤ remW - 30 - 42 - 42 - 18 :=
    evalMemStmt_rem_le _ _ _ _ _ _ _ hevL
  have h400 : 400 * w ≤ 400 * (w + jb.length) :=
    Nat.mul_le_mul_left 400 (Nat.le_add_right w jb.length)
  have hsetIdx0 : evalMemStmt w R A u Dc (.setConst sIdx 0) wmL omL remL =
      some (Function.update wmL sIdx 0, omL, remL - 18) := by
    simp [evalMemStmt, show ¬ remL < 18 by omega, ramWordMask, Nat.zero_mod]
  set wmB0 := Function.update wmL sIdx 0
  have hL_oth_wm : ∀ k, k ∉ [sProc, sPos, sOutAddr, sIdx, sTmp1, sTmp2, sTmp3] →
      wmB0 k = wm k := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    have hk_l : k ∉ [sPos, sOutAddr, sIdx, sTmp1, sTmp2] := by simp [hk]
    rw [show wmB0 k = wmL k from Function.update_of_ne hk.2.2.2.1 _ _, hothL k hk_l]
    simp only [wmS4, wmS3, wmS2, Function.update_of_ne hk.2.2.2.1, Function.update_of_ne hk.2.2.1,
      Function.update_of_ne hk.2.1]
    exact hw_oth k (by simp [hk])
  refine ⟨wmB0, omL, remL - 18, fun rest => ?_, by omega, ?_, by simp [wmB0], ?_, ?_, ?_, ?_,
      ?_, ?_, hL_oth_wm, fun a => by
        have h' := homL a
        dsimp only [omS] at h'
        rw [Function.update_apply] at h'
        exact h'⟩
  · rw [hw_ev, evalMemStmt_seq_of_eq hst1 (by omega), evalMemStmt_seq_of_eq hst2 (by omega),
      evalMemStmt_seq_of_eq hst3 (by omega), evalMemStmt_seq_of_eq hst4 (by omega),
      evalMemStmt_seq_of_eq hevL hL_le, evalMemStmt_seq_of_eq hsetIdx0 (by omega)]
  · have h2 : wmB0 sProc = wmL sProc := Function.update_of_ne hne_0_9 _ _
    have h3 : wmL sProc = wmS4 sProc := hothL sProc (by
      simp [hne_0_1, hne_0_2, hne_0_9, hne_0_10, hne_0_11])
    have h4 : wmS4 sProc = wmW sProc := by
      simp [wmS4, wmS3, wmS2, Function.update_of_ne (hne_0_9),
        Function.update_of_ne (hne_0_2), Function.update_of_ne (hne_0_1)]
    rw [h2, h3, h4, hw_proc]
  · rw [hL_oth_wm sJbStart (by
      simp [hne_3_0, hne_3_1, hne_3_2, hne_3_9, hne_3_10, hne_3_11, hne_3_12])]; exact hS_js
  · rw [hL_oth_wm sJbLen (by
      simp [hne_4_0, hne_4_1, hne_4_2, hne_4_9, hne_4_10, hne_4_11, hne_4_12])]; exact hS_jl
  · rw [hL_oth_wm sConstR (by
      simp [hne_7_0, hne_7_1, hne_7_2, hne_7_9, hne_7_10, hne_7_11, hne_7_12])]; exact hS_R
  · rw [hL_oth_wm sConst1 (by
      simp [hne_8_0, hne_8_1, hne_8_2, hne_8_9, hne_8_10, hne_8_11, hne_8_12])]; exact hS_1
  · simp [wmB0, Function.update_of_ne (hne_1_9), hposL]; rfl
  · simp [wmB0, Function.update_of_ne (hne_2_9), hoaL]; rfl

private lemma mem_proc_mul_add_inj {R p₁ p₂ b₁ b₂ : ℕ} (hp₁ : p₁ < R) (hp₂ : p₂ < R)
    (h : p₁ + R * b₁ = p₂ + R * b₂) : p₁ = p₂ ∧ b₁ = b₂ := by
  have h1 : p₁ = (p₁ + R * b₁) % R := by
    rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp₁]
  have h2 : p₂ = (p₂ + R * b₂) % R := by
    rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp₂]
  have hp : p₁ = p₂ := by rw [h1, h, ← h2]
  refine ⟨hp, ?_⟩
  subst hp
  have hR : 0 < R := Nat.lt_of_le_of_lt (Nat.zero_le p₁) hp₁
  exact Nat.eq_of_mul_eq_mul_left hR (Nat.add_left_cancel h)

lemma evalMemStmt_mEmitSerializedJob {w R A u : ℕ} {Dc : ℕ → ℕ}
    (sProc sPos sOutAddr sJbStart sJbLen sConstW sConstU16 sConstR sConst1
      sIdx sTmp1 sTmp2 sTmp3 : ℕ)
    (hDisj : [sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstW, sConstU16, sConstR, sConst1,
      sIdx, sTmp1, sTmp2, sTmp3].Nodup)
    (hw : 2 ≤ w) (u16 : ℕ) (hu16 : u16 = u / 16) (h2u16 : 2 * u16 < 2 ^ w)
    (hRu16 : R * (u16 + 1) < 2 ^ w) (hR_pos : 0 < R)
    (st : ℕ × ℕ × (ℕ → ℕ → Bool)) (jb : List Bool)
    (hst_p : st.1 < R) (hst_pos : st.2.1 ≤ u16)
    (hfit_step : (packJobsStep w u16 st jb).1 < R)
    (hjb_len_u : 1 + w + jb.length ≤ u16) (hjb_w : jb.length < 2 ^ w)
    (wm om : ℕ → ℕ) (jbStart : ℕ)
    (hjb_disj : ∀ k, k < jb.length → jbStart + k ∉
      [sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstW, sConstU16, sConstR, sConst1,
        sIdx, sTmp1, sTmp2, sTmp3])
    (hjb_mem : ∀ k, (hk : k < jb.length) → wm (jbStart + k) = if jb[k]'hk then 1 else 0)
    (hjb_end_lt : jbStart + jb.length < 2 ^ w)
    (hS_proc : wm sProc = st.1) (hS_pos : wm sPos = st.2.1)
    (hS_oa : wm sOutAddr = st.1 + R * st.2.1) (hS_js : wm sJbStart = jbStart)
    (hS_jl : wm sJbLen = jb.length) (hS_w : wm sConstW = w) (hS_u16 : wm sConstU16 = u16)
    (hS_R : wm sConstR = R) (hS_1 : wm sConst1 = 1)
    (hom : ∀ p < R, ∀ b < u16, om (p + R * b) = if st.2.2 p b then 1 else 0)
    (rem : ℕ) (hrem : 900 + 400 * (w + jb.length) ≤ rem) :
    ∃ wm' om' rem',
      evalMemStmt w R A u Dc
        (mEmitSerializedJob sProc sPos sOutAddr sJbStart sJbLen sConstW sConstU16 sConstR sConst1
          sIdx sTmp1 sTmp2 sTmp3) wm om rem = some (wm', om', rem') ∧
      rem - (900 + 400 * (w + jb.length)) ≤ rem' ∧
      let st' := packJobsStep w u16 st jb
      wm' sProc = st'.1 ∧ wm' sPos = st'.2.1 ∧ wm' sOutAddr = st'.1 + R * st'.2.1 ∧
      (∀ k, k ∉ [sProc, sPos, sOutAddr, sIdx, sTmp1, sTmp2, sTmp3] → wm' k = wm k) ∧
      (∀ p < R, ∀ b < u16, om' (p + R * b) = if st'.2.2 p b then 1 else 0) := by
  have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  have hR_lt : R < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right R (Nat.succ_pos u16)) hRu16
  -- Slot distinctness extraction from hDisj:
  classical
  have hInj : Function.Injective ([sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstW, sConstU16,
      sConstR, sConst1, sIdx, sTmp1, sTmp2, sTmp3].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ (i j : Fin 13), i ≠ j →
      ([sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstW, sConstU16, sConstR, sConst1,
        sIdx, sTmp1, sTmp2, sTmp3].get i) ≠
      ([sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstW, sConstU16, sConstR, sConst1,
        sIdx, sTmp1, sTmp2, sTmp3].get j) := fun i j hij => hInj.ne hij
  have hne_0_1 : sProc ≠ sPos := hne_s ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_0_2 : sProc ≠ sOutAddr := hne_s ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_0_9 : sProc ≠ sIdx := hne_s ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_0_10 : sProc ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_0_11 : sProc ≠ sTmp2 := hne_s ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_0_12 : sProc ≠ sTmp3 := hne_s ⟨0, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_1_2 : sPos ≠ sOutAddr := hne_s ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_1_9 : sPos ≠ sIdx := hne_s ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_1_10 : sPos ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_1_11 : sPos ≠ sTmp2 := hne_s ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_2_1 : sOutAddr ≠ sPos := hne_s ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_2_9 : sOutAddr ≠ sIdx := hne_s ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_2_10 : sOutAddr ≠ sTmp1 := hne_s ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_2_11 : sOutAddr ≠ sTmp2 := hne_s ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_3_0 : sJbStart ≠ sProc := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_1 : sJbStart ≠ sPos := hne_s ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_3_2 : sJbStart ≠ sOutAddr := hne_s ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_3_9 : sJbStart ≠ sIdx := hne_s ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_3_10 : sJbStart ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_3_11 : sJbStart ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_3_12 : sJbStart ≠ sTmp3 := hne_s ⟨3, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_4_0 : sJbLen ≠ sProc := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_1 : sJbLen ≠ sPos := hne_s ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_4_2 : sJbLen ≠ sOutAddr := hne_s ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_4_9 : sJbLen ≠ sIdx := hne_s ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_4_10 : sJbLen ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_4_11 : sJbLen ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_4_12 : sJbLen ≠ sTmp3 := hne_s ⟨4, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_5_0 : sConstW ≠ sProc := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_1 : sConstW ≠ sPos := hne_s ⟨5, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_5_2 : sConstW ≠ sOutAddr := hne_s ⟨5, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_5_9 : sConstW ≠ sIdx := hne_s ⟨5, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_5_10 : sConstW ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_5_11 : sConstW ≠ sTmp2 := hne_s ⟨5, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_5_12 : sConstW ≠ sTmp3 := hne_s ⟨5, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_6_10 : sConstU16 ≠ sTmp1 := hne_s ⟨6, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_7_0 : sConstR ≠ sProc := hne_s ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_7_1 : sConstR ≠ sPos := hne_s ⟨7, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_7_2 : sConstR ≠ sOutAddr := hne_s ⟨7, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_7_9 : sConstR ≠ sIdx := hne_s ⟨7, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_7_10 : sConstR ≠ sTmp1 := hne_s ⟨7, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_7_11 : sConstR ≠ sTmp2 := hne_s ⟨7, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_7_12 : sConstR ≠ sTmp3 := hne_s ⟨7, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_8_0 : sConst1 ≠ sProc := hne_s ⟨8, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_8_1 : sConst1 ≠ sPos := hne_s ⟨8, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_8_2 : sConst1 ≠ sOutAddr := hne_s ⟨8, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_8_9 : sConst1 ≠ sIdx := hne_s ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_8_10 : sConst1 ≠ sTmp1 := hne_s ⟨8, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_8_11 : sConst1 ≠ sTmp2 := hne_s ⟨8, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_8_12 : sConst1 ≠ sTmp3 := hne_s ⟨8, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_9_1 : sIdx ≠ sPos := hne_s ⟨9, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne_9_2 : sIdx ≠ sOutAddr := hne_s ⟨9, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_9_10 : sIdx ≠ sTmp1 := hne_s ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_9_11 : sIdx ≠ sTmp2 := hne_s ⟨9, by decide⟩ ⟨11, by decide⟩ (by decide)
  let fitSame := st.2.1 + 1 + w + jb.length ≤ u16
  let proc1 := if fitSame then st.1 else st.1 + 1
  let pos1 := if fitSame then st.2.1 else 0
  let oa1 := if fitSame then st.1 + R * st.2.1 else st.1 + 1
  have hproc1_lt : proc1 < R := by
    dsimp only [proc1, fitSame]
    split_ifs with hf
    · exact hst_p
    · have hfit' := hfit_step
      rcases st with ⟨proc, curPos, mem⟩
      dsimp only [packJobsStep] at hfit'
      rw [serializeJob_length, if_neg (by dsimp only at hf; omega)] at hfit'
      exact hfit'
  have hpos1_le : pos1 + (1 + w + jb.length) ≤ u16 := by
    dsimp only [pos1, fitSame]
    split_ifs with hf <;> omega
  have hoa1_eq : oa1 = proc1 + R * pos1 := by
    dsimp only [oa1, proc1, pos1, fitSame]
    split_ifs <;> simp
  have h_oa_lt : st.1 + R * st.2.1 < 2 ^ w := by
    have h1 : st.1 + R * st.2.1 < R * (st.2.1 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have h2 : R * (st.2.1 + 1) ≤ R * (u16 + 1) := Nat.mul_le_mul_left R (by omega)
    omega
  have hoa_bound : ∀ t, t < 1 + w + jb.length → oa1 + R * t < R * u / 16 := by
    intro t ht
    rw [hoa1_eq, Nat.add_assoc, ← Nat.mul_add]
    have hpt : pos1 + t + 1 ≤ u16 := by omega
    have h1 : proc1 + R * (pos1 + t) < R * (pos1 + t + 1) := by
      rw [Nat.mul_add R (pos1 + t) 1, Nat.mul_one, Nat.mul_add]
      omega
    have hRu16_le : R * u16 ≤ R * u / 16 := by
      rw [hu16]
      refine (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr ?_
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left R (Nat.div_mul_le_self u 16)
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 (Nat.mul_le_mul_left R hpt)) hRu16_le
  have hoa_le_bound : ∀ t, t ≤ 1 + w + jb.length → oa1 + R * t < 2 ^ w := by
    intro t ht
    rw [hoa1_eq, Nat.add_assoc, ← Nat.mul_add]
    have hpt : pos1 + t + 1 ≤ u16 + 1 := by omega
    have h1 : proc1 + R * (pos1 + t) < R * (pos1 + t + 1) := by
      rw [Nat.mul_add R (pos1 + t) 1, Nat.mul_one, Nat.mul_add]
      omega
    exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_left R hpt) hRu16.le)
  have hsum1 : st.2.1 + 1 < 2 ^ w := by omega
  have hsum2 : st.2.1 + 1 + w < 2 ^ w := by omega
  have hsum3 : st.2.1 + 1 + w + jb.length < 2 ^ w := by omega
  have hDisj11 : [sProc, sPos, sOutAddr, sJbStart, sJbLen, sConstR, sConst1,
      sIdx, sTmp1, sTmp2, sTmp3].Nodup :=
    nodup_get_fin hDisj 13 rfl [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12] (by decide)
  have hBodyLoop := evalMemStmt_mEmitSerializedJob_bodyLoop (w := w) (R := R) (A := A)
    (u := u) (Dc := Dc) sProc sPos sOutAddr sJbStart sJbLen sConstR sConst1 sIdx sTmp1 sTmp2 sTmp3
    hDisj11 hR_pos jb jbStart pos1 oa1 hjb_w hjb_end_lt (by omega) hoa_bound hoa_le_bound wm
    (fun k hk h => hjb_disj k hk (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp)) hjb_mem
  obtain ⟨wmB0, omL, remB0, hmid_ev, hmid_rem, hB0_proc, hB0_idx, hB0_js, hB0_jl,
      hB0_R, hB0_1, hB0_pos, hB0_oa, hL_oth_wm, homL⟩ :=
    evalMemStmt_mEmitSerializedJob_mid sProc sPos sOutAddr sJbStart sJbLen sConstW sConstU16
      sConstR sConst1 sIdx sTmp1 sTmp2 sTmp3 hDisj hw hw_lt hR_lt hR_pos u16 hu16 h2u16 hRu16 st
      jb hst_p hst_pos hfit_step hjb_len_u hjb_w wm om jbStart hS_proc hS_pos hS_oa hS_js hS_jl
      hS_w hS_u16 hS_R hS_1 rem hrem
  obtain ⟨wmF, omF, remF, hevB, hremB, hposF, hoaF, hothF, homF⟩ :=
    hBodyLoop jb.length 0 wmB0 omL remB0 (Nat.zero_le _) (Nat.sub_zero jb.length).symm
      hB0_idx hB0_js hB0_jl hB0_R hB0_1 hB0_pos hB0_oa hL_oth_wm (by omega)
  have hev_all : evalMemStmt w R A u Dc
      (mEmitSerializedJob sProc sPos sOutAddr sJbStart sJbLen sConstW sConstU16 sConstR sConst1
        sIdx sTmp1 sTmp2 sTmp3) wm om rem = some (wmF, omF, remF) := by
    dsimp only [mEmitSerializedJob, mSeqList]
    exact (hmid_ev _).trans hevB
  have hst'_eq : packJobsStep w u16 st jb =
      (proc1, pos1 + (1 + w + jb.length),
        fun p b =>
          if p = proc1 ∧ pos1 ≤ b ∧ b < pos1 + (1 + w + jb.length) then
            (serializeJob w jb).getD (b - pos1) false
          else st.2.2 p b) := by
    rcases st with ⟨p₀, pos₀, mem₀⟩
    unfold packJobsStep
    dsimp only
    rw [serializeJob_length]
    dsimp only [proc1, pos1, fitSame]
    by_cases hf : pos₀ + 1 + w + jb.length ≤ u16
    · have hf' : pos₀ + (1 + w + jb.length) ≤ u16 := by omega
      simp only [hf', hf, ↓reduceIte]
    · have hf' : ¬ pos₀ + (1 + w + jb.length) ≤ u16 := by omega
      simp only [hf', hf, ↓reduceIte]
  refine ⟨wmF, omF, remF, hev_all, by omega, ?_, ?_, ?_, fun k hk => ?_, fun p hp b hb => ?_⟩
  · rw [hst'_eq]
    have h1 : wmF sProc = wmB0 sProc := hothF sProc (by
      simp [hne_0_1, hne_0_2, hne_0_9,
        hne_0_10, hne_0_11])
    rw [h1, hB0_proc]
  · rw [hst'_eq]; dsimp only; omega
  · rw [hst'_eq]; dsimp only
    rw [hoaF, hoa1_eq]; ring
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [hothF k (by simp [hk])]
    exact hL_oth_wm k (by simp [hk])
  · rw [hst'_eq]; dsimp only
    rw [homF (p + R * b)]
    by_cases hB : ∃ k, 0 ≤ k ∧ k < jb.length ∧ p + R * b = oa1 + R * (1 + w + k)
    · rcases hB with ⟨k, _, hk, hEq⟩
      have hEq' : p + R * b = proc1 + R * (pos1 + 1 + w + k) := by
        rw [hoa1_eq] at hEq; rw [hEq]; ring
      obtain ⟨hp_eq, hb_eq⟩ := mem_proc_mul_add_inj hp hproc1_lt hEq'
      rw [if_pos ⟨k, Nat.zero_le k, hk, hEq⟩]
      have hid1 : (if p = proc1 ∧ pos1 ≤ b ∧ b < pos1 + (1 + w + jb.length) then
          (serializeJob w jb).getD (b - pos1) false else st.2.2 p b) =
          (serializeJob w jb).getD (b - pos1) false :=
        if_pos ⟨hp_eq, by omega, by omega⟩
      simp only [hid1]
      have hdiv : (p + R * b - oa1) / R = 1 + w + k := by
        rw [hEq, Nat.add_sub_cancel_left, Nat.mul_comm R, Nat.mul_div_cancel _ hR_pos]
      rw [hdiv, show 1 + w + k - (1 + w) = k by omega, dif_pos hk]
      have hsj : (serializeJob w jb).getD (b - pos1) false = jb[k]'hk := by
        rw [hb_eq, show pos1 + 1 + w + k - pos1 = 1 + w + k by omega]
        simp only [serializeJob, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp [bigEndianBits_length]; omega),
          show ([true] ++ bigEndianBits w jb.length).length = w + 1 by
            simp [bigEndianBits_length],
          show 1 + w + k - (w + 1) = k by omega, List.getElem?_eq_getElem hk, Option.getD_some]
      simp only [hsj]
    · rw [if_neg hB, homL (p + R * b)]
      have hoa1_def : (if st.2.1 + 1 + w + jb.length ≤ u16 then st.1 + R * st.2.1
          else st.1 + 1) = oa1 := rfl
      simp_rw [hoa1_def]
      by_cases hL : ∃ k, 0 ≤ k ∧ k < w ∧ p + R * b = oa1 + R * (1 + k)
      · rcases hL with ⟨k, _, hk, hEq⟩
        have hEq' : p + R * b = proc1 + R * (pos1 + 1 + k) := by
          rw [hoa1_eq] at hEq; rw [hEq]; ring
        obtain ⟨hp_eq, hb_eq⟩ := mem_proc_mul_add_inj hp hproc1_lt hEq'
        rw [if_pos ⟨k, Nat.zero_le k, hk, hEq⟩]
        have hid2 : (if p = proc1 ∧ pos1 ≤ b ∧ b < pos1 + (1 + w + jb.length) then
            (serializeJob w jb).getD (b - pos1) false else st.2.2 p b) =
            (serializeJob w jb).getD (b - pos1) false :=
          if_pos ⟨hp_eq, by omega, by omega⟩
        simp only [hid2]
        have hdiv : (p + R * b - oa1) / R = 1 + k := by
          rw [hEq, Nat.add_sub_cancel_left, Nat.mul_comm R, Nat.mul_div_cancel _ hR_pos]
        rw [hdiv, show 1 + k - 1 = k by omega]
        have hsj : (serializeJob w jb).getD (b - pos1) false = jb.length.testBit (w - 1 - k) := by
          rw [hb_eq, show pos1 + 1 + k - pos1 = 1 + k by omega]
          simp only [serializeJob, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by simp [bigEndianBits_length]; omega),
            List.getElem?_append_right (by simp),
            show 1 + k - ([true] : List Bool).length = k by simp,
            bigEndianBits, List.getElem?_map, List.getElem?_range hk,
            Option.map_some, Option.getD_some]
        simp only [hsj]
      · rw [if_neg hL]
        by_cases h0 : p + R * b = oa1
        · have h0' : p + R * b = proc1 + R * pos1 := by rw [h0, hoa1_eq]
          obtain ⟨hp_eq, hb_eq⟩ := mem_proc_mul_add_inj hp hproc1_lt h0'
          rw [if_pos h0]
          have hid3 : (if p = proc1 ∧ pos1 ≤ b ∧ b < pos1 + (1 + w + jb.length) then
              (serializeJob w jb).getD (b - pos1) false else st.2.2 p b) =
              (serializeJob w jb).getD (b - pos1) false :=
            if_pos ⟨hp_eq, by omega, by omega⟩
          simp only [hid3]
          simp only [hb_eq, Nat.sub_self]
          simp [serializeJob]
        · rw [if_neg h0]
          by_cases h_hit : p = proc1 ∧ pos1 ≤ b ∧ b < pos1 + (1 + w + jb.length)
          · exfalso
            rcases h_hit with ⟨rfl, hb1, hb2⟩
            rcases eq_or_lt_of_le hb1 with rfl | hgt
            · exact h0 hoa1_eq.symm
            · rcases Nat.lt_or_ge (b - pos1) (1 + w) with hbw | hbj
              · apply hL; refine ⟨b - pos1 - 1, Nat.zero_le _, by omega, ?_⟩
                rw [hoa1_eq, Nat.add_assoc, ← Nat.mul_add]
                exact congrArg (proc1 + R * ·) (by omega)
              · apply hB; refine ⟨b - pos1 - (1 + w), Nat.zero_le _, by omega, ?_⟩
                rw [hoa1_eq, Nat.add_assoc, ← Nat.mul_add]
                exact congrArg (proc1 + R * ·) (by omega)
          · simp only [if_neg h_hit]
            exact hom p hp b hb

/-- Append one bit `wm valSlot` (0/1) to the work-memory buffer at `wm ptrSlot`, incrementing
`wm ptrSlot`. -/
def mEmitBit (ptrSlot valSlot : ℕ) (sConst1 : ℕ) : MemStmt :=
  mSeqList [.storeInd ptrSlot valSlot, .binOp .add ptrSlot ptrSlot sConst1]

/-- Append `wm lenSlot` big-endian bits of `wm valSlot` to `wm[wm ptrSlot ..]`, incrementing
`wm ptrSlot`. -/
def mEmitBitsBE (ptrSlot valSlot lenSlot sConst1 sIdx sTmp1 sTmp2 : ℕ) : MemStmt :=
  mSeqList
    [ .setConst sIdx 0,
      .whileLt sIdx lenSlot
        (mSeqList
          [ .binOp .sub sTmp1 lenSlot sConst1,
            .binOp .sub sTmp1 sTmp1 sIdx,
            .binOp .shr sTmp2 valSlot sTmp1,
            .binOp .band sTmp2 sTmp2 sConst1,
            .storeInd ptrSlot sTmp2,
            .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sIdx sIdx sConst1 ]) ]

/-- Copy `wm lenSlot` words from `Dc[wm srcSlot .. wm srcSlot + wm lenSlot - 1]` into
`wm[wm ptrSlot ..]`, advancing `wm ptrSlot`. -/
def mCopyDescrSlice (ptrSlot srcSlot lenSlot sConst1 sIdx sTmp1 sTmp2 : ℕ) : MemStmt :=
  mSeqList
    [ .setConst sIdx 0,
      .whileLt sIdx lenSlot
        (mSeqList
          [ .binOp .add sTmp1 srcSlot sIdx,
            .loadDescr sTmp2 sTmp1,
            .storeInd ptrSlot sTmp2,
            .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sIdx sIdx sConst1 ]) ]

/-- Emit `encodeXIn numIn xIn` (`[true, xIn 0, ..., true, xIn (numIn - 1), false]`) reading `xIn`
from `wm[wm xInStart .. wm xInStart + wm numIn - 1]` into `wm[wm ptrSlot ..]`. -/
def mEmitXIn (ptrSlot xInStart numInSlot sConst1 sIdx sTmp1 sTmp2 : ℕ) : MemStmt :=
  mSeqList
    [ .setConst sIdx 0,
      .whileLt sIdx numInSlot
        (mSeqList
          [ .storeInd ptrSlot sConst1,
            .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sTmp1 xInStart sIdx,
            .loadInd sTmp2 sTmp1,
            .storeInd ptrSlot sTmp2,
            .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sIdx sIdx sConst1 ]),
      .setConst sTmp1 0,
      .storeInd ptrSlot sTmp1,
      .binOp .add ptrSlot ptrSlot sConst1 ]

private lemma memXIn_flatMap_len (m : ℕ) (x : Fin m → Bool) :
    ((List.finRange m).flatMap (fun i => [true, x i])).length = 2 * m := by
  simp [List.length_flatMap]; ring

private lemma memXIn_flatMap_getElem (m : ℕ) (x : Fin m → Bool) (j : ℕ) (hj : j < 2 * m)
    {h_lt : j < ((List.finRange m).flatMap (fun i => [true, x i])).length} :
    ((List.finRange m).flatMap (fun i => [true, x i]))[j]'h_lt =
      if j % 2 = 0 then true else x ⟨j / 2, by omega⟩ := by
  revert x j hj
  induction m with
  | zero => intro x j hj _; omega
  | succ m ih =>
    intro x j hj h_lt
    rcases j with _ | _ | j'
    · simp [List.finRange_succ]
    · simp [List.finRange_succ]
    · simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map,
        List.cons_append, List.nil_append, List.getElem_cons_succ]
      have hmod : (j' + 1 + 1) % 2 = j' % 2 := by omega
      have hdiv : (j' + 1 + 1) / 2 = j' / 2 + 1 := by omega
      have hstep := @ih (fun t => x t.succ) j' (by omega)
        (by rw [memXIn_flatMap_len]; omega)
      change ((List.finRange m).flatMap (fun i => [true, (fun t => x t.succ) i]))[j']'(by
        rw [memXIn_flatMap_len]; omega) = _
      rw [hstep, hmod]
      split_ifs
      · rfl
      · exact congrArg x (Fin.ext (by simp [hdiv]))

private lemma memXIn_flatMap_getD (m : ℕ) (x : Fin m → Bool) (j : ℕ) (hj : j < 2 * m) :
    ((List.finRange m).flatMap (fun i => [true, x i])).getD j false =
      if j % 2 = 0 then true else x ⟨j / 2, by omega⟩ := by
  revert x j hj
  induction m with
  | zero => intro x j hj; omega
  | succ m ih =>
    intro x j hj
    rcases j with _ | _ | j'
    · simp [List.finRange_succ]
    · simp [List.finRange_succ]
    · simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map,
        List.cons_append, List.nil_append]
      rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_succ,
        ← List.getD_eq_getElem?_getD]
      have hmod : (j' + 1 + 1) % 2 = j' % 2 := by omega
      have hdiv : (j' + 1 + 1) / 2 = j' / 2 + 1 := by omega
      have hstep := @ih (fun t => x t.succ) j' (by omega)
      change ((List.finRange m).flatMap (fun i => [true, (fun t => x t.succ) i])).getD j' false = _
        at hstep
      rw [hstep, hmod]
      split_ifs
      · rfl
      · exact congrArg x (Fin.ext (by simp [hdiv]))

private lemma memXIn_flatMap_getElem_at (m : ℕ) (x : Fin m → Bool) (j : ℕ) (hj : j < 2 * m)
    (h_lt : j < ((List.finRange m).flatMap (fun i => [true, x i])).length) :
    ((List.finRange m).flatMap (fun i => [true, x i]))[j]'h_lt =
      if j % 2 = 0 then true else x ⟨j / 2, by omega⟩ := by
  have h1 := memXIn_flatMap_getD m x j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h_lt, Option.getD_some] at h1
  exact h1

/-- Work-memory buffer-extension invariant: `ms` appends `bs` at
`wm ptrSlot .. wm ptrSlot + bs.length - 1` and advances `wm ptrSlot` by `bs.length`, modifying
only `ptrSlot`, `scratch`, and the written range. -/
def MemBufExt (ptrSlot : ℕ) (scratch : List ℕ) (bs : List Bool) (wm wm' : ℕ → ℕ) : Prop :=
  wm' ptrSlot = wm ptrSlot + bs.length ∧
  (∀ (k : ℕ) (hk : k < bs.length), wm' (wm ptrSlot + k) = if bs[k]'hk then 1 else 0) ∧
  (∀ a, a ≠ ptrSlot → a ∉ scratch →
    ¬ (wm ptrSlot ≤ a ∧ a < wm ptrSlot + bs.length) → wm' a = wm a)

lemma memBufExt_trans {ptrSlot : ℕ} {sc1 sc2 sc : List ℕ} {bs1 bs2 : List Bool}
    {wm0 wm1 wm2 : ℕ → ℕ}
    (h1 : MemBufExt ptrSlot sc1 bs1 wm0 wm1) (h2 : MemBufExt ptrSlot sc2 bs2 wm1 wm2)
    (hsc1 : ∀ x ∈ sc1, x ∈ sc) (hsc2 : ∀ x ∈ sc2, x ∈ sc)
    (hdisj : ∀ x ∈ sc2, x < wm0 ptrSlot)
    (hptr_lt : ptrSlot < wm0 ptrSlot) :
    MemBufExt ptrSlot sc (bs1 ++ bs2) wm0 wm2 := by
  refine ⟨by rw [h2.1, h1.1, List.length_append, Nat.add_assoc], ?_, ?_⟩
  · intro k hk
    rw [List.length_append] at hk
    by_cases hk1 : k < bs1.length
    · have hnot : ¬ (wm1 ptrSlot ≤ wm0 ptrSlot + k ∧
          wm0 ptrSlot + k < wm1 ptrSlot + bs2.length) := by
        rw [h1.1]; omega
      have hne_p : wm0 ptrSlot + k ≠ ptrSlot := by omega
      have hnot_sc : wm0 ptrSlot + k ∉ sc2 := fun h => by have := hdisj _ h; omega
      rw [h2.2.2 _ hne_p hnot_sc hnot, h1.2.1 k hk1]
      simp [List.getElem_append_left hk1]
    · have hk2 : k - bs1.length < bs2.length := by omega
      have haddr : wm0 ptrSlot + k = wm1 ptrSlot + (k - bs1.length) := by rw [h1.1]; omega
      rw [haddr, h2.2.1 (k - bs1.length) hk2]
      simp [List.getElem_append_right (by omega : bs1.length ≤ k)]
  · intro a ha hsc ha_rng
    have h1_a : wm1 a = wm0 a :=
      h1.2.2 a ha (fun h => hsc (hsc1 a h)) (fun ⟨h1_, h2_⟩ => ha_rng ⟨h1_, by
        rw [List.length_append]; omega⟩)
    have h2_a : wm2 a = wm1 a :=
      h2.2.2 a ha (fun h => hsc (hsc2 a h)) (fun ⟨h1_, h2_⟩ => ha_rng ⟨by
        rw [h1.1] at h1_; omega, by rw [h1.1] at h2_; rw [List.length_append]; omega⟩)
    exact h2_a.trans h1_a

lemma evalMemStmt_mEmitBit {w R A u : ℕ} {Dc : ℕ → ℕ}
    {ptrSlot valSlot sConst1 : ℕ}
    (_hne_p1 : ptrSlot ≠ sConst1)
    {wm om : ℕ → ℕ} (b : Bool)
    (hv : wm valSlot = if b then 1 else 0) (h1 : wm sConst1 = 1)
    (hp_lt_buf : ptrSlot < wm ptrSlot) (h1_lt_buf : sConst1 < wm ptrSlot)
    (hp_w : wm ptrSlot + 1 < 2 ^ w)
    (rem : ℕ) (hrem : 72 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mEmitBit ptrSlot valSlot sConst1) wm om rem =
        some (wm', om, rem') ∧
      rem - 72 ≤ rem' ∧
      MemBufExt ptrSlot [] [b] wm wm' := by
  have hev1 : evalMemStmt w R A u Dc (.storeInd ptrSlot valSlot) wm om rem =
      some (Function.update wm (wm ptrSlot) (if b then 1 else 0), om, rem - 30) := by
    simp [evalMemStmt, show ¬ rem < 30 by omega, hv]
  set wm1 := Function.update wm (wm ptrSlot) (if b then 1 else 0)
  have hwm1_p : wm1 ptrSlot = wm ptrSlot := Function.update_of_ne (by omega) _ _
  have hwm1_1 : wm1 sConst1 = 1 := by
    dsimp only [wm1]
    rw [Function.update_of_ne (by omega), h1]
  have hev2 : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wm1 om (rem - 30) =
      some (Function.update wm1 ptrSlot (wm ptrSlot + 1), om, rem - 30 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem - 30 < 42 by omega), hwm1_p, hwm1_1,
      evalMemBinOp_add_eq hp_w]
  set wm2 := Function.update wm1 ptrSlot (wm ptrSlot + 1)
  refine ⟨wm2, rem - 30 - 42, ?_, by omega, ?_, ?_, ?_⟩
  · dsimp only [mEmitBit, mSeqList]; rw [evalMemStmt_seq_of_eq hev1 (by omega), hev2]
  · simp [wm2]
  · intro k hk
    have hk0 : k = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at hk; exact hk
    subst hk0
    simp [wm2, wm1, hp_lt_buf.ne']
  · intro a ha _ ha_rng
    have hne_buf : a ≠ wm ptrSlot := fun h => by
      apply ha_rng; rw [h]; exact ⟨le_rfl, by simp⟩
    simp [wm2, wm1, Function.update_of_ne ha, Function.update_of_ne hne_buf]

lemma evalMemStmt_mEmitBitsBE {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot valSlot lenSlot sConst1 sIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, valSlot, lenSlot, sConst1, sIdx, sTmp1, sTmp2].Nodup)
    (hw : 2 ≤ w)
    (wm om : ℕ → ℕ) (val len : ℕ)
    (hlen_w : len < w) (hval_w : val < 2 ^ w)
    (hS_val : wm valSlot = val) (hS_len : wm lenSlot = len) (hS_1 : wm sConst1 = 1)
    (hbuf : ∀ x ∈ [ptrSlot, valSlot, lenSlot, sConst1, sIdx, sTmp1, sTmp2], x < wm ptrSlot)
    (hp_w : wm ptrSlot + len < 2 ^ w)
    (rem : ℕ) (hrem : 60 + 350 * len ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mEmitBitsBE ptrSlot valSlot lenSlot sConst1 sIdx sTmp1 sTmp2) wm om rem =
        some (wm', om, rem') ∧
      rem - (60 + 350 * len) ≤ rem' ∧
      MemBufExt ptrSlot [sIdx, sTmp1, sTmp2]
        (List.ofFn fun i : Fin len => val.testBit (len - 1 - i.val)) wm wm' := by
  have hInj : Function.Injective ([ptrSlot, valSlot, lenSlot, sConst1, sIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 7, i ≠ j →
      ([ptrSlot, valSlot, lenSlot, sConst1, sIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, valSlot, lenSlot, sConst1, sIdx, sTmp1, sTmp2].get j) := fun i j hij =>
    hInj.ne hij
  have hne_0_4 : ptrSlot ≠ sIdx := hne_s ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_0_5 : ptrSlot ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_0_6 : ptrSlot ≠ sTmp2 := hne_s ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_1_0 : valSlot ≠ ptrSlot := hne_s ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_1_4 : valSlot ≠ sIdx := hne_s ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_1_5 : valSlot ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_1_6 : valSlot ≠ sTmp2 := hne_s ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_2_0 : lenSlot ≠ ptrSlot := hne_s ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_2_4 : lenSlot ≠ sIdx := hne_s ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_2_5 : lenSlot ≠ sTmp1 := hne_s ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_2_6 : lenSlot ≠ sTmp2 := hne_s ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_3_0 : sConst1 ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_4 : sConst1 ≠ sIdx := hne_s ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_3_5 : sConst1 ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_3_6 : sConst1 ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_4_0 : sIdx ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_5 : sIdx ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_4_6 : sIdx ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hlen_lt_w2 : len < 2 ^ w := lt_trans hlen_w Nat.lt_two_pow_self
  have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  let ptr0 := wm ptrSlot
  have hLoop : ∀ (nRem i0 : ℕ) (wmL : ℕ → ℕ) (remL : ℕ),
      i0 ≤ len → nRem = len - i0 →
      wmL sIdx = i0 → wmL ptrSlot = ptr0 + i0 → wmL valSlot = val →
      wmL lenSlot = len → wmL sConst1 = 1 →
      36 + 350 * nRem ≤ remL →
      ∃ wmL' remL',
        evalMemStmt w R A u Dc
          (.whileLt sIdx lenSlot
            (mSeqList
              [ .binOp .sub sTmp1 lenSlot sConst1,
                .binOp .sub sTmp1 sTmp1 sIdx,
                .binOp .shr sTmp2 valSlot sTmp1,
                .binOp .band sTmp2 sTmp2 sConst1,
                .storeInd ptrSlot sTmp2,
                .binOp .add ptrSlot ptrSlot sConst1,
                .binOp .add sIdx sIdx sConst1 ]))
          wmL om remL = some (wmL', om, remL') ∧
        remL - (36 + 350 * nRem) ≤ remL' ∧
        wmL' ptrSlot = ptr0 + len ∧
        (∀ k, i0 ≤ k → k < len → wmL' (ptr0 + k) = if val.testBit (len - 1 - k) then 1 else 0) ∧
        (∀ a, a ≠ ptrSlot → a ∉ [sIdx, sTmp1, sTmp2] →
          ¬ (ptr0 + i0 ≤ a ∧ a < ptr0 + len) → wmL' a = wmL a) := by
    intro nRem
    induction nRem with
    | zero =>
      intro i0 wmL remL hi0 hn wmi wmp wmv wml wm1 hrl
      have hi_eq : i0 = len := by omega
      subst hi_eq
      rw [evalMemStmt, dif_neg (by omega), if_neg (by rw [wmi, wml]; omega)]
      refine ⟨wmL, remL - 36, rfl, by omega, wmp, fun k hk1 hk2 => by omega,
        fun a _ _ _ => rfl⟩
    | succ d ih =>
      intro i0 wmL remL hi0 hn wmi wmp wmv wml wm1 hrl
      have hil : i0 < len := by omega
      have hptr0_lt : ∀ x ∈ [ptrSlot, valSlot, lenSlot, sConst1, sIdx, sTmp1, sTmp2],
          x < ptr0 := hbuf
      have hne_addr : ∀ x ∈ [ptrSlot, valSlot, lenSlot, sConst1, sIdx, sTmp1, sTmp2],
          ptr0 + i0 ≠ x := fun x hx => by have := hptr0_lt x hx; omega
      let bv := if val.testBit (len - 1 - i0) then 1 else 0
      have hev1 : evalMemStmt w R A u Dc (.binOp .sub sTmp1 lenSlot sConst1) wmL om (remL - 36) =
          some (Function.update wmL sTmp1 (len - 1), om, remL - 36 - 42) := by
        simp [evalMemStmt, show ¬ remL - 36 < 42 by omega, wml, wm1,
          evalMemBinOp_sub_eq (by omega : 1 ≤ len) hlen_lt_w2]
      set wm1' := Function.update wmL sTmp1 (len - 1)
      have hev2 : evalMemStmt w R A u Dc (.binOp .sub sTmp1 sTmp1 sIdx) wm1' om
          (remL - 36 - 42) =
          some (Function.update wm1' sTmp1 (len - 1 - i0), om, remL - 36 - 42 - 42) := by
        simp only [evalMemStmt, if_neg (show ¬ remL - 36 - 42 < 42 by omega)]
        rw [show wm1' sTmp1 = len - 1 by simp [wm1'],
          show wm1' sIdx = i0 by simp [wm1', Function.update_of_ne (hne_4_5), wmi],
          evalMemBinOp_sub_eq (by omega : i0 ≤ len - 1) (by omega)]
      set wm2 := Function.update wm1' sTmp1 (len - 1 - i0)
      have hev3 : evalMemStmt w R A u Dc (.binOp .shr sTmp2 valSlot sTmp1) wm2 om
          (remL - 36 - 42 - 42) =
          some (Function.update wm2 sTmp2 (ramWordMask w (val >>> (len - 1 - i0))), om,
            remL - 36 - 42 - 42 - 42) := by
        simp only [evalMemStmt, if_neg (show ¬ remL - 36 - 42 - 42 < 42 by omega)]
        rw [show wm2 valSlot = val by
            simp [wm2, wm1', Function.update_of_ne (hne_1_5), wmv],
          show wm2 sTmp1 = len - 1 - i0 by simp [wm2],
          evalMemBinOp, if_pos (by omega : len - 1 - i0 < w)]
      set wm3 := Function.update wm2 sTmp2 (ramWordMask w (val >>> (len - 1 - i0)))
      have hwm3_1 : wm3 sConst1 = 1 := by
        simp [wm3, wm2, wm1', Function.update_of_ne (hne_3_6),
          Function.update_of_ne (hne_3_5), wm1]
      have hev4 : evalMemStmt w R A u Dc (.binOp .band sTmp2 sTmp2 sConst1) wm3 om
          (remL - 36 - 42 - 42 - 42) =
          some (Function.update wm3 sTmp2 bv, om, remL - 36 - 42 - 42 - 42 - 42) := by
        simp only [evalMemStmt, if_neg (show ¬ remL - 36 - 42 - 42 - 42 < 42 by omega)]
        rw [show wm3 sTmp2 = ramWordMask w (val >>> (len - 1 - i0)) by simp [wm3], hwm3_1,
          evalMemBinOp, evalMemBinOp_shr_band_one (by omega) hval_w]
      set wm4 := Function.update wm3 sTmp2 bv
      have hwm4_p : wm4 ptrSlot = ptr0 + i0 := by
        simp [wm4, wm3, wm2, wm1', Function.update_of_ne (hne_0_6),
          Function.update_of_ne (hne_0_5), wmp]
      have hev5 : evalMemStmt w R A u Dc (.storeInd ptrSlot sTmp2) wm4 om
          (remL - 36 - 42 - 42 - 42 - 42) =
          some (Function.update wm4 (ptr0 + i0) bv, om, remL - 36 - 42 - 42 - 42 - 42 - 30) := by
        simp [evalMemStmt, show ¬ remL - 36 - 42 - 42 - 42 - 42 < 30 by omega, hwm4_p,
          show wm4 sTmp2 = bv by simp [wm4]]
      set wm5 := Function.update wm4 (ptr0 + i0) bv
      have hwm5_p : wm5 ptrSlot = ptr0 + i0 := by
        dsimp only [wm5]
        rw [Function.update_of_ne (hne_addr ptrSlot (by simp)).symm, hwm4_p]
      have hwm5_1 : wm5 sConst1 = 1 := by
        dsimp only [wm5, wm4]
        rw [Function.update_of_ne (hne_addr sConst1 (by simp)).symm,
          Function.update_of_ne (hne_3_6), hwm3_1]
      have hev6 : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wm5 om
          (remL - 36 - 42 - 42 - 42 - 42 - 30) =
          some (Function.update wm5 ptrSlot (ptr0 + i0 + 1), om,
            remL - 36 - 42 - 42 - 42 - 42 - 30 - 42) := by
        simp [evalMemStmt, show ¬ remL - 36 - 42 - 42 - 42 - 42 - 30 < 42 by omega, hwm5_p,
          hwm5_1, evalMemBinOp_add_eq (by omega : ptr0 + i0 + 1 < 2 ^ w)]
      set wm6 := Function.update wm5 ptrSlot (ptr0 + i0 + 1)
      have hwm6_i : wm6 sIdx = i0 := by
        simp [wm6, wm5, wm4, wm3, wm2, wm1',
          Function.update_of_ne (hne_4_0),
          Function.update_of_ne (hne_addr sIdx (by simp)).symm,
          Function.update_of_ne (hne_4_6),
          Function.update_of_ne (hne_4_5), wmi]
      have hwm6_1 : wm6 sConst1 = 1 := by
        dsimp only [wm6]
        rw [Function.update_of_ne (hne_3_0), hwm5_1]
      have hev7 : evalMemStmt w R A u Dc (.binOp .add sIdx sIdx sConst1) wm6 om
          (remL - 36 - 42 - 42 - 42 - 42 - 30 - 42) =
          some (Function.update wm6 sIdx (i0 + 1), om,
            remL - 36 - 42 - 42 - 42 - 42 - 30 - 42 - 42) := by
        simp [evalMemStmt, show ¬ remL - 36 - 42 - 42 - 42 - 42 - 30 - 42 < 42 by omega, hwm6_i,
          hwm6_1, evalMemBinOp_add_eq (by omega : i0 + 1 < 2 ^ w)]
      set wm7 := Function.update wm6 sIdx (i0 + 1)
      have hbody : evalMemStmt w R A u Dc (mSeqList
          [ .binOp .sub sTmp1 lenSlot sConst1, .binOp .sub sTmp1 sTmp1 sIdx,
            .binOp .shr sTmp2 valSlot sTmp1, .binOp .band sTmp2 sTmp2 sConst1,
            .storeInd ptrSlot sTmp2, .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sIdx sIdx sConst1 ]) wmL om (remL - 36) =
          some (wm7, om, remL - 36 - 42 - 42 - 42 - 42 - 30 - 42 - 42) := by
        dsimp only [mSeqList]
        rw [evalMemStmt_seq_of_eq hev1 (by omega), evalMemStmt_seq_of_eq hev2 (by omega),
          evalMemStmt_seq_of_eq hev3 (by omega), evalMemStmt_seq_of_eq hev4 (by omega),
          evalMemStmt_seq_of_eq hev5 (by omega), evalMemStmt_seq_of_eq hev6 (by omega), hev7]
      rw [evalMemStmt, dif_neg (by omega), if_pos (by rw [wmi, wml]; exact hil), hbody]
      dsimp only
      rw [dif_neg (by omega)]
      obtain ⟨wmL', remL', hevRec, hremRec, hptrRec, hmemRec, hothRec⟩ :=
        ih (i0 + 1) wm7 (remL - 36 - 42 - 42 - 42 - 42 - 30 - 42 - 42 - 30)
          (by omega) (by omega)
          (by simp [wm7])
          (by simp [wm7, Function.update_of_ne (hne_0_4), wm6]; omega)
          (by simp [wm7, wm6, wm5, wm4, wm3, wm2, wm1',
            Function.update_of_ne (hne_1_4),
            Function.update_of_ne (hne_1_0),
            Function.update_of_ne (hne_addr valSlot (by simp)).symm,
            Function.update_of_ne (hne_1_6),
            Function.update_of_ne (hne_1_5), wmv])
          (by simp [wm7, wm6, wm5, wm4, wm3, wm2, wm1',
            Function.update_of_ne (hne_2_4),
            Function.update_of_ne (hne_2_0),
            Function.update_of_ne (hne_addr lenSlot (by simp)).symm,
            Function.update_of_ne (hne_2_6),
            Function.update_of_ne (hne_2_5), wml])
          (by simp [wm7, Function.update_of_ne (hne_3_4), hwm6_1])
          (by omega)
      refine ⟨wmL', remL', hevRec, by omega, hptrRec, fun k hk1 hk2 => ?_, fun a hap hasc har => ?_⟩
      · rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
        · have hne_p : ptr0 + i0 ≠ ptrSlot := hne_addr ptrSlot (by simp)
          have hne_sc : ptr0 + i0 ∉ [sIdx, sTmp1, sTmp2] := by
            intro h; exact hne_addr (ptr0 + i0) (by simp at h ⊢; tauto) rfl
          rw [hothRec (ptr0 + i0) hne_p hne_sc (by omega)]
          simp [bv, wm7, wm6, wm5,
            Function.update_of_ne (hne_addr sIdx (by simp)),
            Function.update_of_ne (hne_addr ptrSlot (by simp))]
        · exact hmemRec k hlt hk2
      · rw [hothRec a hap hasc (fun ⟨h1_, h2_⟩ => har ⟨by omega, h2_⟩)]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hasc
        have hne_buf : a ≠ ptr0 + i0 := fun h => by
          apply har; rw [h]; exact ⟨le_rfl, by omega⟩
        simp [wm7, wm6, wm5, wm4, wm3, wm2, wm1', Function.update_of_ne hasc.1,
          Function.update_of_ne hap, Function.update_of_ne hne_buf,
          Function.update_of_ne hasc.2.2, Function.update_of_ne hasc.2.1]
  have hset0 : evalMemStmt w R A u Dc (.setConst sIdx 0) wm om rem =
      some (Function.update wm sIdx 0, om, rem - 18) := by
    simp [evalMemStmt, show ¬ rem < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm0 := Function.update wm sIdx 0
  obtain ⟨wm', rem', hevL, hremL, hptrL, hmemL, hothL⟩ :=
    hLoop len 0 wm0 (rem - 18) (Nat.zero_le _) (Nat.sub_zero len).symm
      (by simp [wm0]) (by simp [wm0, Function.update_of_ne (hne_0_4), ptr0])
      (by simp [wm0, Function.update_of_ne (hne_1_4), hS_val])
      (by simp [wm0, Function.update_of_ne (hne_2_4), hS_len])
      (by simp [wm0, Function.update_of_ne (hne_3_4), hS_1]) (by omega)
  refine ⟨wm', rem', ?_, by omega, ?_, ?_, ?_⟩
  · dsimp only [mEmitBitsBE]
    rw [evalMemStmt_mSeqList_cons (by simp) hset0 (by omega), evalMemStmt_mSeqList_singleton]
    exact hevL
  · simp [hptrL, ptr0]
  · intro k hk
    simp only [List.length_ofFn] at hk
    rw [hmemL k (Nat.zero_le _) hk]
    simp
  · intro a hap hasc har
    rw [hothL a hap hasc (fun ⟨h1_, h2_⟩ => har ⟨h1_, by simp only [List.length_ofFn]; exact h2_⟩)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hasc
    exact Function.update_of_ne hasc.1 _ _

lemma evalMemStmt_mCopyDescrSlice {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot srcSlot lenSlot sConst1 sIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, srcSlot, lenSlot, sConst1, sIdx, sTmp1, sTmp2].Nodup)
    (hw : 1 ≤ w)
    (wm om : ℕ → ℕ) (src0 : ℕ) (bs : List Bool)
    (hS_src : wm srcSlot = src0) (hS_len : wm lenSlot = bs.length) (hS_1 : wm sConst1 = 1)
    (hDc_fit : src0 + bs.length ≤ R * A) (hDc_w : src0 + bs.length < 2 ^ w)
    (hDc_bits : ∀ k, (hk : k < bs.length) → Dc (src0 + k) = if bs[k]'hk then 1 else 0)
    (hbuf : ∀ x ∈ [ptrSlot, srcSlot, lenSlot, sConst1, sIdx, sTmp1, sTmp2], x < wm ptrSlot)
    (hp_w : wm ptrSlot + bs.length < 2 ^ w)
    (rem : ℕ) (hrem : 60 + 260 * bs.length ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mCopyDescrSlice ptrSlot srcSlot lenSlot sConst1 sIdx sTmp1 sTmp2) wm om rem =
        some (wm', om, rem') ∧
      rem - (60 + 260 * bs.length) ≤ rem' ∧
      MemBufExt ptrSlot [sIdx, sTmp1, sTmp2] bs wm wm' := by
  have hInj : Function.Injective ([ptrSlot, srcSlot, lenSlot, sConst1, sIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 7, i ≠ j →
      ([ptrSlot, srcSlot, lenSlot, sConst1, sIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, srcSlot, lenSlot, sConst1, sIdx, sTmp1, sTmp2].get j) := fun i j hij =>
    hInj.ne hij
  have hne_0_4 : ptrSlot ≠ sIdx := hne_s ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_0_5 : ptrSlot ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_0_6 : ptrSlot ≠ sTmp2 := hne_s ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_1_0 : srcSlot ≠ ptrSlot := hne_s ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_1_4 : srcSlot ≠ sIdx := hne_s ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_1_5 : srcSlot ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_1_6 : srcSlot ≠ sTmp2 := hne_s ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_2_0 : lenSlot ≠ ptrSlot := hne_s ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_2_4 : lenSlot ≠ sIdx := hne_s ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_2_5 : lenSlot ≠ sTmp1 := hne_s ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_2_6 : lenSlot ≠ sTmp2 := hne_s ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_3_0 : sConst1 ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_4 : sConst1 ≠ sIdx := hne_s ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_3_5 : sConst1 ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_3_6 : sConst1 ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_4_0 : sIdx ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_5 : sIdx ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_4_6 : sIdx ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide)
  have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  let ptr0 := wm ptrSlot
  have hLoop : ∀ (nRem i0 : ℕ) (wmL : ℕ → ℕ) (remL : ℕ),
      i0 ≤ bs.length → nRem = bs.length - i0 →
      wmL sIdx = i0 → wmL ptrSlot = ptr0 + i0 → wmL srcSlot = src0 →
      wmL lenSlot = bs.length → wmL sConst1 = 1 →
      36 + 260 * nRem ≤ remL →
      ∃ wmL' remL',
        evalMemStmt w R A u Dc
          (.whileLt sIdx lenSlot
            (mSeqList
              [ .binOp .add sTmp1 srcSlot sIdx,
                .loadDescr sTmp2 sTmp1,
                .storeInd ptrSlot sTmp2,
                .binOp .add ptrSlot ptrSlot sConst1,
                .binOp .add sIdx sIdx sConst1 ]))
          wmL om remL = some (wmL', om, remL') ∧
        remL - (36 + 260 * nRem) ≤ remL' ∧
        wmL' ptrSlot = ptr0 + bs.length ∧
        (∀ k, i0 ≤ k → (hk : k < bs.length) →
          wmL' (ptr0 + k) = if bs[k]'hk then 1 else 0) ∧
        (∀ a, a ≠ ptrSlot → a ∉ [sIdx, sTmp1, sTmp2] →
          ¬ (ptr0 + i0 ≤ a ∧ a < ptr0 + bs.length) → wmL' a = wmL a) := by
    intro nRem
    induction nRem with
    | zero =>
      intro i0 wmL remL hi0 hn wmi wmp wms wml wm1 hrl
      have hi_eq : i0 = bs.length := by omega
      subst hi_eq
      rw [evalMemStmt, dif_neg (by omega), if_neg (by rw [wmi, wml]; omega)]
      refine ⟨wmL, remL - 36, rfl, by omega, wmp, fun k hk1 hk2 => by omega,
        fun a _ _ _ => rfl⟩
    | succ d ih =>
      intro i0 wmL remL hi0 hn wmi wmp wms wml wm1 hrl
      have hil : i0 < bs.length := by omega
      have hne_addr : ∀ x ∈ [ptrSlot, srcSlot, lenSlot, sConst1, sIdx, sTmp1, sTmp2],
          ptr0 + i0 ≠ x := fun x hx => by have := hbuf x hx; omega
      let bv := if bs[i0]'hil then 1 else 0
      have hev1 : evalMemStmt w R A u Dc (.binOp .add sTmp1 srcSlot sIdx) wmL om (remL - 36) =
          some (Function.update wmL sTmp1 (src0 + i0), om, remL - 36 - 42) := by
        simp [evalMemStmt, show ¬ remL - 36 < 42 by omega, wms, wmi,
          evalMemBinOp_add_eq (by omega : src0 + i0 < 2 ^ w)]
      set wm1' := Function.update wmL sTmp1 (src0 + i0)
      have hDc_i : ramWordMask w (Dc (src0 + i0)) = bv := by
        rw [hDc_bits i0 hil]
        dsimp only [bv]
        split_ifs <;> simp [ramWordMask, Nat.mod_eq_of_lt, h1_lt]
      have hev2 : evalMemStmt w R A u Dc (.loadDescr sTmp2 sTmp1) wm1' om (remL - 36 - 42) =
          some (Function.update wm1' sTmp2 bv, om, remL - 36 - 42 - 30) := by
        rw [evalMemStmt, show wm1' sTmp1 = src0 + i0 by simp [wm1'], if_neg (by omega), hDc_i]
      set wm2 := Function.update wm1' sTmp2 bv
      have hwm2_p : wm2 ptrSlot = ptr0 + i0 := by
        simp [wm2, wm1', Function.update_of_ne (hne_0_6),
          Function.update_of_ne (hne_0_5), wmp]
      have hev3 : evalMemStmt w R A u Dc (.storeInd ptrSlot sTmp2) wm2 om
          (remL - 36 - 42 - 30) =
          some (Function.update wm2 (ptr0 + i0) bv, om, remL - 36 - 42 - 30 - 30) := by
        simp [evalMemStmt, show ¬ remL - 36 - 42 - 30 < 30 by omega, hwm2_p,
          show wm2 sTmp2 = bv by simp [wm2]]
      set wm3 := Function.update wm2 (ptr0 + i0) bv
      have hwm3_p : wm3 ptrSlot = ptr0 + i0 := by
        dsimp only [wm3]
        rw [Function.update_of_ne (hne_addr ptrSlot (by simp)).symm, hwm2_p]
      have hwm3_1 : wm3 sConst1 = 1 := by
        dsimp only [wm3, wm2, wm1']
        rw [Function.update_of_ne (hne_addr sConst1 (by simp)).symm,
          Function.update_of_ne (hne_3_6),
          Function.update_of_ne (hne_3_5), wm1]
      have hev4 : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wm3 om
          (remL - 36 - 42 - 30 - 30) =
          some (Function.update wm3 ptrSlot (ptr0 + i0 + 1), om,
            remL - 36 - 42 - 30 - 30 - 42) := by
        simp [evalMemStmt, show ¬ remL - 36 - 42 - 30 - 30 < 42 by omega, hwm3_p,
          hwm3_1, evalMemBinOp_add_eq (by omega : ptr0 + i0 + 1 < 2 ^ w)]
      set wm4 := Function.update wm3 ptrSlot (ptr0 + i0 + 1)
      have hwm4_i : wm4 sIdx = i0 := by
        simp [wm4, wm3, wm2, wm1',
          Function.update_of_ne (hne_4_0),
          Function.update_of_ne (hne_addr sIdx (by simp)).symm,
          Function.update_of_ne (hne_4_6),
          Function.update_of_ne (hne_4_5), wmi]
      have hwm4_1 : wm4 sConst1 = 1 := by
        dsimp only [wm4]
        rw [Function.update_of_ne (hne_3_0), hwm3_1]
      have hev5 : evalMemStmt w R A u Dc (.binOp .add sIdx sIdx sConst1) wm4 om
          (remL - 36 - 42 - 30 - 30 - 42) =
          some (Function.update wm4 sIdx (i0 + 1), om,
            remL - 36 - 42 - 30 - 30 - 42 - 42) := by
        simp [evalMemStmt, show ¬ remL - 36 - 42 - 30 - 30 - 42 < 42 by omega, hwm4_i,
          hwm4_1, evalMemBinOp_add_eq (by omega : i0 + 1 < 2 ^ w)]
      set wm5 := Function.update wm4 sIdx (i0 + 1)
      have hbody : evalMemStmt w R A u Dc (mSeqList
          [ .binOp .add sTmp1 srcSlot sIdx, .loadDescr sTmp2 sTmp1,
            .storeInd ptrSlot sTmp2, .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sIdx sIdx sConst1 ]) wmL om (remL - 36) =
          some (wm5, om, remL - 36 - 42 - 30 - 30 - 42 - 42) := by
        dsimp only [mSeqList]
        rw [evalMemStmt_seq_of_eq hev1 (by omega), evalMemStmt_seq_of_eq hev2 (by omega),
          evalMemStmt_seq_of_eq hev3 (by omega), evalMemStmt_seq_of_eq hev4 (by omega), hev5]
      rw [evalMemStmt, dif_neg (by omega), if_pos (by rw [wmi, wml]; exact hil), hbody]
      dsimp only
      rw [dif_neg (by omega)]
      obtain ⟨wmL', remL', hevRec, hremRec, hptrRec, hmemRec, hothRec⟩ :=
        ih (i0 + 1) wm5 (remL - 36 - 42 - 30 - 30 - 42 - 42 - 30)
          (by omega) (by omega)
          (by simp [wm5])
          (by simp [wm5, Function.update_of_ne (hne_0_4), wm4]; omega)
          (by simp [wm5, wm4, wm3, wm2, wm1',
            Function.update_of_ne (hne_1_4),
            Function.update_of_ne (hne_1_0),
            Function.update_of_ne (hne_addr srcSlot (by simp)).symm,
            Function.update_of_ne (hne_1_6),
            Function.update_of_ne (hne_1_5), wms])
          (by simp [wm5, wm4, wm3, wm2, wm1',
            Function.update_of_ne (hne_2_4),
            Function.update_of_ne (hne_2_0),
            Function.update_of_ne (hne_addr lenSlot (by simp)).symm,
            Function.update_of_ne (hne_2_6),
            Function.update_of_ne (hne_2_5), wml])
          (by simp [wm5, Function.update_of_ne (hne_3_4), hwm4_1])
          (by omega)
      refine ⟨wmL', remL', hevRec, by omega, hptrRec, fun k hk1 hk2 => ?_, fun a hap hasc har => ?_⟩
      · rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
        · have hne_p : ptr0 + i0 ≠ ptrSlot := hne_addr ptrSlot (by simp)
          have hne_sc : ptr0 + i0 ∉ [sIdx, sTmp1, sTmp2] := by
            intro h; exact hne_addr (ptr0 + i0) (by simp at h ⊢; tauto) rfl
          rw [hothRec (ptr0 + i0) hne_p hne_sc (by omega)]
          simp [bv, wm5, wm4, wm3,
            Function.update_of_ne (hne_addr sIdx (by simp)),
            Function.update_of_ne (hne_addr ptrSlot (by simp))]
        · exact hmemRec k hlt hk2
      · rw [hothRec a hap hasc (fun ⟨h1_, h2_⟩ => har ⟨by omega, h2_⟩)]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hasc
        have hne_buf : a ≠ ptr0 + i0 := fun h => by
          apply har; rw [h]; exact ⟨le_rfl, by omega⟩
        simp [wm5, wm4, wm3, wm2, wm1', Function.update_of_ne hasc.1,
          Function.update_of_ne hap, Function.update_of_ne hne_buf,
          Function.update_of_ne hasc.2.2, Function.update_of_ne hasc.2.1]
  have hset0 : evalMemStmt w R A u Dc (.setConst sIdx 0) wm om rem =
      some (Function.update wm sIdx 0, om, rem - 18) := by
    simp [evalMemStmt, show ¬ rem < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm0 := Function.update wm sIdx 0
  obtain ⟨wm', rem', hevL, hremL, hptrL, hmemL, hothL⟩ :=
    hLoop bs.length 0 wm0 (rem - 18) (Nat.zero_le _) (Nat.sub_zero bs.length).symm
      (by simp [wm0]) (by simp [wm0, Function.update_of_ne (hne_0_4), ptr0])
      (by simp [wm0, Function.update_of_ne (hne_1_4), hS_src])
      (by simp [wm0, Function.update_of_ne (hne_2_4), hS_len])
      (by simp [wm0, Function.update_of_ne (hne_3_4), hS_1]) (by omega)
  refine ⟨wm', rem', ?_, by omega, ?_, ?_, ?_⟩
  · dsimp only [mCopyDescrSlice]
    rw [evalMemStmt_mSeqList_cons (by simp) hset0 (by omega), evalMemStmt_mSeqList_singleton]
    exact hevL
  · simp [hptrL, ptr0]
  · intro k hk
    exact hmemL k (Nat.zero_le _) hk
  · intro a hap hasc har
    rw [hothL a hap hasc har]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hasc
    exact Function.update_of_ne hasc.1 _ _

private lemma evalMemStmt_mEmitXIn_loop {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot xInStart numInSlot sConst1 sIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, xInStart, numInSlot, sConst1, sIdx, sTmp1, sTmp2].Nodup)
    (_hw : 1 ≤ w) (om : ℕ → ℕ) (ptr0 x0 numIn : ℕ) (xIn : Fin numIn → Bool)
    (hx_disj : ∀ k < numIn, x0 + k ∉
      [ptrSlot, xInStart, numInSlot, sConst1, sIdx, sTmp1, sTmp2] ∧
      ¬ (ptr0 ≤ x0 + k ∧ x0 + k < ptr0 + (2 * numIn + 1)))
    (hx_w : x0 + numIn < 2 ^ w)
    (hbuf : ∀ x ∈ [ptrSlot, xInStart, numInSlot, sConst1, sIdx, sTmp1, sTmp2], x < ptr0)
    (hp_w : ptr0 + (2 * numIn + 1) < 2 ^ w) :
    ∀ (nRem i0 : ℕ) (wmL : ℕ → ℕ) (remL : ℕ),
      i0 ≤ numIn → nRem = numIn - i0 →
      wmL sIdx = i0 → wmL ptrSlot = ptr0 + 2 * i0 → wmL xInStart = x0 →
      wmL numInSlot = numIn → wmL sConst1 = 1 →
      (∀ k, (hk : k < numIn) → wmL (x0 + k) = if xIn ⟨k, hk⟩ then 1 else 0) →
      36 + 370 * nRem ≤ remL →
      ∃ wmL' remL',
        evalMemStmt w R A u Dc
          (.whileLt sIdx numInSlot
            (mSeqList
              [ .storeInd ptrSlot sConst1,
                .binOp .add ptrSlot ptrSlot sConst1,
                .binOp .add sTmp1 xInStart sIdx,
                .loadInd sTmp2 sTmp1,
                .storeInd ptrSlot sTmp2,
                .binOp .add ptrSlot ptrSlot sConst1,
                .binOp .add sIdx sIdx sConst1 ]))
          wmL om remL = some (wmL', om, remL') ∧
        remL - (36 + 370 * nRem) ≤ remL' ∧
        wmL' ptrSlot = ptr0 + 2 * numIn ∧
        (∀ k, i0 ≤ k → (hk : k < numIn) →
          wmL' (ptr0 + 2 * k) = 1 ∧ wmL' (ptr0 + 2 * k + 1) = if xIn ⟨k, hk⟩ then 1 else 0) ∧
        (∀ a, a ≠ ptrSlot → a ∉ [sIdx, sTmp1, sTmp2] →
          ¬ (ptr0 + 2 * i0 ≤ a ∧ a < ptr0 + 2 * numIn) → wmL' a = wmL a) := by
  have hInj : Function.Injective
      ([ptrSlot, xInStart, numInSlot, sConst1, sIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 7, i ≠ j →
      ([ptrSlot, xInStart, numInSlot, sConst1, sIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, xInStart, numInSlot, sConst1, sIdx, sTmp1, sTmp2].get j) := fun i j hij =>
    hInj.ne hij
  have hne_0_5 : ptrSlot ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_0_6 : ptrSlot ≠ sTmp2 := hne_s ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_0_4 : ptrSlot ≠ sIdx := hne_s ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_1_0 : xInStart ≠ ptrSlot := hne_s ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_1_4 : xInStart ≠ sIdx := hne_s ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_1_5 : xInStart ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_1_6 : xInStart ≠ sTmp2 := hne_s ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_2_0 : numInSlot ≠ ptrSlot := hne_s ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_2_4 : numInSlot ≠ sIdx := hne_s ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_2_5 : numInSlot ≠ sTmp1 := hne_s ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_2_6 : numInSlot ≠ sTmp2 := hne_s ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_3_0 : sConst1 ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_4 : sConst1 ≠ sIdx := hne_s ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_3_5 : sConst1 ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_3_6 : sConst1 ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_4_0 : sIdx ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_5 : sIdx ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_4_6 : sIdx ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide)
  intro nRem
  induction nRem with
  | zero =>
    intro i0 wmL remL hi0 hn wmi wmp wmx wmn wm1 wmxm hrl
    have hin : i0 = numIn := by omega
    rw [evalMemStmt, dif_neg (by omega), if_neg (by rw [wmi, wmn, hin]; omega)]
    refine ⟨wmL, remL - 36, rfl, by omega, by rw [wmp, hin], fun k hk1 hk2 => by omega,
      fun a _ _ _ => rfl⟩
  | succ d ih =>
    intro i0 wmL remL hi0 hn wmi wmp wmx wmn wm1 wmxm hrl
    have hin : i0 < numIn := by omega
    have hne_addr : ∀ (x : ℕ) (hx : x ∈ [ptrSlot, xInStart, numInSlot, sConst1, sIdx, sTmp1,
        sTmp2]) (a : ℕ), ptr0 ≤ a → a ≠ x := fun x hx a _ => by have := hbuf x hx; omega
    let bv := if xIn ⟨i0, hin⟩ then 1 else 0
    have hev1 : evalMemStmt w R A u Dc (.storeInd ptrSlot sConst1) wmL om (remL - 36) =
        some (Function.update wmL (ptr0 + 2 * i0) 1, om, remL - 36 - 30) := by
      simp [evalMemStmt, show ¬ remL - 36 < 30 by omega, wmp, wm1]
    set wm1' := Function.update wmL (ptr0 + 2 * i0) 1
    have hwm1'_p : wm1' ptrSlot = ptr0 + 2 * i0 := by
      dsimp only [wm1']
      rw [Function.update_of_ne (hne_addr ptrSlot (by simp) _ (by omega)).symm, wmp]
    have hwm1'_1 : wm1' sConst1 = 1 := by
      dsimp only [wm1']
      rw [Function.update_of_ne (hne_addr sConst1 (by simp) _ (by omega)).symm, wm1]
    have hev2 : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wm1' om
        (remL - 36 - 30) =
        some (Function.update wm1' ptrSlot (ptr0 + 2 * i0 + 1), om, remL - 36 - 30 - 42) := by
      simp [evalMemStmt, show ¬ remL - 36 - 30 < 42 by omega, hwm1'_p, hwm1'_1,
        evalMemBinOp_add_eq (by omega : ptr0 + 2 * i0 + 1 < 2 ^ w)]
    set wm2 := Function.update wm1' ptrSlot (ptr0 + 2 * i0 + 1)
    have hwm2_x0 : wm2 xInStart = x0 := by
      dsimp only [wm2, wm1']
      rw [Function.update_of_ne (hne_1_0),
        Function.update_of_ne (hne_addr xInStart (by simp) (ptr0 + 2 * i0) (by omega)).symm, wmx]
    have hwm2_i : wm2 sIdx = i0 := by
      dsimp only [wm2, wm1']
      rw [Function.update_of_ne (hne_4_0),
        Function.update_of_ne (hne_addr sIdx (by simp) (ptr0 + 2 * i0) (by omega)).symm, wmi]
    have hev3 : evalMemStmt w R A u Dc (.binOp .add sTmp1 xInStart sIdx) wm2 om
        (remL - 36 - 30 - 42) =
        some (Function.update wm2 sTmp1 (x0 + i0), om, remL - 36 - 30 - 42 - 42) := by
      simp [evalMemStmt, show ¬ remL - 36 - 30 - 42 < 42 by omega, hwm2_x0, hwm2_i,
        evalMemBinOp_add_eq (by omega : x0 + i0 < 2 ^ w)]
    set wm3 := Function.update wm2 sTmp1 (x0 + i0)
    have hx0_eq : wm3 (x0 + i0) = bv := by
      have hx := hx_disj i0 hin
      have hne_t1 : x0 + i0 ≠ sTmp1 := fun h => hx.1 (by simp [h])
      have hne_p : x0 + i0 ≠ ptrSlot := fun h => hx.1 (by simp [h])
      have hne_b : x0 + i0 ≠ ptr0 + 2 * i0 := fun h => hx.2 ⟨by omega, by omega⟩
      simp [bv, wm3, wm2, wm1', Function.update_of_ne hne_t1, Function.update_of_ne hne_p,
        Function.update_of_ne hne_b, wmxm i0 hin]
    have hev4 : evalMemStmt w R A u Dc (.loadInd sTmp2 sTmp1) wm3 om
        (remL - 36 - 30 - 42 - 42) =
        some (Function.update wm3 sTmp2 bv, om, remL - 36 - 30 - 42 - 42 - 30) := by
      simp [evalMemStmt, show ¬ remL - 36 - 30 - 42 - 42 < 30 by omega,
        show wm3 sTmp1 = x0 + i0 by simp [wm3], hx0_eq]
    set wm4 := Function.update wm3 sTmp2 bv
    have hwm4_p : wm4 ptrSlot = ptr0 + 2 * i0 + 1 := by
      simp [wm4, wm3, wm2, Function.update_of_ne (hne_0_6),
        Function.update_of_ne (hne_0_5)]
    have hev5 : evalMemStmt w R A u Dc (.storeInd ptrSlot sTmp2) wm4 om
        (remL - 36 - 30 - 42 - 42 - 30) =
        some (Function.update wm4 (ptr0 + 2 * i0 + 1) bv, om,
          remL - 36 - 30 - 42 - 42 - 30 - 30) := by
      simp [evalMemStmt, show ¬ remL - 36 - 30 - 42 - 42 - 30 < 30 by omega, hwm4_p,
        show wm4 sTmp2 = bv by simp [wm4]]
    set wm5 := Function.update wm4 (ptr0 + 2 * i0 + 1) bv
    have hwm5_p : wm5 ptrSlot = ptr0 + 2 * i0 + 1 := by
      dsimp only [wm5]
      rw [Function.update_of_ne (hne_addr ptrSlot (by simp) (ptr0 + 2 * i0 + 1) (by omega)).symm,
        hwm4_p]
    have hwm5_1 : wm5 sConst1 = 1 := by
      dsimp only [wm5, wm4, wm3, wm2]
      rw [Function.update_of_ne (hne_addr sConst1 (by simp) (ptr0 + 2 * i0 + 1) (by omega)).symm,
        Function.update_of_ne (hne_3_6),
        Function.update_of_ne (hne_3_5),
        Function.update_of_ne (hne_3_0), hwm1'_1]
    have hev6 : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wm5 om
        (remL - 36 - 30 - 42 - 42 - 30 - 30) =
        some (Function.update wm5 ptrSlot (ptr0 + 2 * (i0 + 1)), om,
          remL - 36 - 30 - 42 - 42 - 30 - 30 - 42) := by
      simp [evalMemStmt, show ¬ remL - 36 - 30 - 42 - 42 - 30 - 30 < 42 by omega, hwm5_p,
        hwm5_1, evalMemBinOp_add_eq (by omega : ptr0 + 2 * i0 + 1 + 1 < 2 ^ w),
        show ptr0 + 2 * i0 + 1 + 1 = ptr0 + 2 * (i0 + 1) by ring]
    set wm6 := Function.update wm5 ptrSlot (ptr0 + 2 * (i0 + 1))
    have hwm6_i : wm6 sIdx = i0 := by
      dsimp only [wm6, wm5, wm4, wm3]
      rw [Function.update_of_ne (hne_4_0),
        Function.update_of_ne (hne_addr sIdx (by simp) (ptr0 + 2 * i0 + 1) (by omega)).symm,
        Function.update_of_ne (hne_4_6),
        Function.update_of_ne (hne_4_5), hwm2_i]
    have hwm6_1 : wm6 sConst1 = 1 := by
      dsimp only [wm6]
      rw [Function.update_of_ne (hne_3_0), hwm5_1]
    have hev7 : evalMemStmt w R A u Dc (.binOp .add sIdx sIdx sConst1) wm6 om
        (remL - 36 - 30 - 42 - 42 - 30 - 30 - 42) =
        some (Function.update wm6 sIdx (i0 + 1), om,
          remL - 36 - 30 - 42 - 42 - 30 - 30 - 42 - 42) := by
      simp [evalMemStmt, show ¬ remL - 36 - 30 - 42 - 42 - 30 - 30 - 42 < 42 by omega,
        hwm6_i, hwm6_1, evalMemBinOp_add_eq (by omega : i0 + 1 < 2 ^ w)]
    set wm7 := Function.update wm6 sIdx (i0 + 1)
    have hbody : evalMemStmt w R A u Dc (mSeqList
        [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
          .binOp .add sTmp1 xInStart sIdx, .loadInd sTmp2 sTmp1,
          .storeInd ptrSlot sTmp2, .binOp .add ptrSlot ptrSlot sConst1,
          .binOp .add sIdx sIdx sConst1 ]) wmL om (remL - 36) =
        some (wm7, om, remL - 36 - 30 - 42 - 42 - 30 - 30 - 42 - 42) := by
      dsimp only [mSeqList]
      rw [evalMemStmt_seq_of_eq hev1 (by omega), evalMemStmt_seq_of_eq hev2 (by omega),
        evalMemStmt_seq_of_eq hev3 (by omega), evalMemStmt_seq_of_eq hev4 (by omega),
        evalMemStmt_seq_of_eq hev5 (by omega), evalMemStmt_seq_of_eq hev6 (by omega), hev7]
    rw [evalMemStmt, dif_neg (by omega), if_pos (by rw [wmi, wmn]; exact hin), hbody]
    dsimp only
    rw [dif_neg (by omega)]
    obtain ⟨wmL', remL', hevRec, hremRec, hptrRec, hmemRec, hothRec⟩ :=
      ih (i0 + 1) wm7 (remL - 36 - 30 - 42 - 42 - 30 - 30 - 42 - 42 - 30)
        (by omega) (by omega)
        (by simp [wm7])
        (by dsimp only [wm7]; rw [Function.update_of_ne hne_0_4]; simp [wm6])
        (by
          dsimp only [wm7, wm6, wm5, wm4, wm3]
          rw [Function.update_of_ne (hne_1_4), Function.update_of_ne (hne_1_0),
            Function.update_of_ne
              (hne_addr xInStart (by simp) (ptr0 + 2 * i0 + 1) (by omega)).symm,
            Function.update_of_ne (hne_1_6), Function.update_of_ne (hne_1_5), hwm2_x0])
        (by
          dsimp only [wm7, wm6, wm5, wm4, wm3, wm2, wm1']
          rw [Function.update_of_ne (hne_2_4), Function.update_of_ne (hne_2_0),
            Function.update_of_ne
              (hne_addr numInSlot (by simp) (ptr0 + 2 * i0 + 1) (by omega)).symm,
            Function.update_of_ne (hne_2_6), Function.update_of_ne (hne_2_5),
            Function.update_of_ne (hne_2_0),
            Function.update_of_ne (hne_addr numInSlot (by simp) (ptr0 + 2 * i0) (by omega)).symm,
            wmn])
        (by dsimp only [wm7]; rw [Function.update_of_ne hne_3_4, hwm6_1])
        (fun k hk => by
          have hx := hx_disj k hk
          have hne_i : x0 + k ≠ sIdx := fun h => hx.1 (by simp [h])
          have hne_p : x0 + k ≠ ptrSlot := fun h => hx.1 (by simp [h])
          have hne_t2 : x0 + k ≠ sTmp2 := fun h => hx.1 (by simp [h])
          have hne_t1 : x0 + k ≠ sTmp1 := fun h => hx.1 (by simp [h])
          have hne_b1 : x0 + k ≠ ptr0 + 2 * i0 + 1 := fun h => hx.2 ⟨by omega, by omega⟩
          have hne_b0 : x0 + k ≠ ptr0 + 2 * i0 := fun h => hx.2 ⟨by omega, by omega⟩
          simp [wm7, wm6, wm5, wm4, wm3, wm2, wm1', Function.update_of_ne hne_i,
            Function.update_of_ne hne_p, Function.update_of_ne hne_b1,
            Function.update_of_ne hne_t2,
            Function.update_of_ne hne_t1, Function.update_of_ne hne_b0, wmxm k hk])
        (by omega)
    refine ⟨wmL', remL', hevRec, by omega, hptrRec, fun k hk1 hk2 => ?_, fun a hap hasc har => ?_⟩
    · rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
      · have h1_eq : wmL' (ptr0 + 2 * i0) = wm7 (ptr0 + 2 * i0) :=
          hothRec _ (hne_addr ptrSlot (by simp) (ptr0 + 2 * i0) (by omega))
            (fun h => hne_addr (ptr0 + 2 * i0) (by simp at h ⊢; tauto)
              (ptr0 + 2 * i0) (by omega) rfl) (by omega)
        have h2_eq : wmL' (ptr0 + 2 * i0 + 1) = wm7 (ptr0 + 2 * i0 + 1) :=
          hothRec _ (hne_addr ptrSlot (by simp) (ptr0 + 2 * i0 + 1) (by omega))
            (fun h => hne_addr (ptr0 + 2 * i0 + 1) (by simp at h ⊢; tauto)
              (ptr0 + 2 * i0 + 1) (by omega) rfl) (by omega)
        rw [h1_eq, h2_eq]
        constructor
        · dsimp only [wm7, wm6, wm5, wm4, wm3, wm2, wm1']
          rw [Function.update_of_ne (hne_addr sIdx (by simp) (ptr0 + 2 * i0) (by omega)),
            Function.update_of_ne (hne_addr ptrSlot (by simp) (ptr0 + 2 * i0) (by omega)),
            Function.update_of_ne (show ptr0 + 2 * i0 ≠ ptr0 + 2 * i0 + 1 by omega),
            Function.update_of_ne (hne_addr sTmp2 (by simp) (ptr0 + 2 * i0) (by omega)),
            Function.update_of_ne (hne_addr sTmp1 (by simp) (ptr0 + 2 * i0) (by omega)),
            Function.update_of_ne (hne_addr ptrSlot (by simp) (ptr0 + 2 * i0) (by omega)),
            Function.update_self]
        · dsimp only [wm7, wm6, wm5, wm4, wm3, wm2, wm1']
          rw [Function.update_of_ne (hne_addr sIdx (by simp) (ptr0 + 2 * i0 + 1) (by omega)),
            Function.update_of_ne (hne_addr ptrSlot (by simp) (ptr0 + 2 * i0 + 1) (by omega)),
            Function.update_self]
      · exact hmemRec k hlt hk2
    · rw [hothRec a hap hasc (fun ⟨h1_, h2_⟩ => har ⟨by omega, h2_⟩)]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hasc
      have hne_b0 : a ≠ ptr0 + 2 * i0 := fun h => by apply har; rw [h]; exact ⟨le_rfl, by omega⟩
      have hne_b1 : a ≠ ptr0 + 2 * i0 + 1 := fun h => by
        apply har; rw [h]; exact ⟨by omega, by omega⟩
      simp [wm7, wm6, wm5, wm4, wm3, wm2, wm1', Function.update_of_ne hasc.1,
        Function.update_of_ne hap, Function.update_of_ne hne_b1,
        Function.update_of_ne hasc.2.2, Function.update_of_ne hasc.2.1,
        Function.update_of_ne hne_b0]
lemma evalMemStmt_mEmitXIn {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot xInStart numInSlot sConst1 sIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, xInStart, numInSlot, sConst1, sIdx, sTmp1, sTmp2].Nodup)
    (hw : 1 ≤ w)
    (wm om : ℕ → ℕ) (x0 numIn : ℕ) (xIn : Fin numIn → Bool)
    (hS_x0 : wm xInStart = x0) (hS_n : wm numInSlot = numIn) (hS_1 : wm sConst1 = 1)
    (hx_disj : ∀ k < numIn, x0 + k ∉
      [ptrSlot, xInStart, numInSlot, sConst1, sIdx, sTmp1, sTmp2] ∧
      ¬ (wm ptrSlot ≤ x0 + k ∧ x0 + k < wm ptrSlot + (2 * numIn + 1)))
    (hx_bits : ∀ k, (hk : k < numIn) → wm (x0 + k) = if xIn ⟨k, hk⟩ then 1 else 0)
    (hx_w : x0 + numIn < 2 ^ w)
    (hbuf : ∀ x ∈ [ptrSlot, xInStart, numInSlot, sConst1, sIdx, sTmp1, sTmp2], x < wm ptrSlot)
    (hp_w : wm ptrSlot + (2 * numIn + 1) < 2 ^ w)
    (rem : ℕ) (hrem : 160 + 370 * numIn ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mEmitXIn ptrSlot xInStart numInSlot sConst1 sIdx sTmp1 sTmp2) wm om rem =
        some (wm', om, rem') ∧
      rem - (160 + 370 * numIn) ≤ rem' ∧
      MemBufExt ptrSlot [sIdx, sTmp1, sTmp2]
        ((List.finRange numIn).flatMap (fun i => [true, xIn i]) ++ [false]) wm wm' := by
  have hInj : Function.Injective
      ([ptrSlot, xInStart, numInSlot, sConst1, sIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 7, i ≠ j →
      ([ptrSlot, xInStart, numInSlot, sConst1, sIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, xInStart, numInSlot, sConst1, sIdx, sTmp1, sTmp2].get j) := fun i j hij =>
    hInj.ne hij
  have hne_0_4 : ptrSlot ≠ sIdx := hne_s ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_0_5 : ptrSlot ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_1_4 : xInStart ≠ sIdx := hne_s ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_2_4 : numInSlot ≠ sIdx := hne_s ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_3_0 : sConst1 ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_4 : sConst1 ≠ sIdx := hne_s ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_3_5 : sConst1 ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_3_6 : sConst1 ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide)
  let ptr0 := wm ptrSlot
  have hLoop := evalMemStmt_mEmitXIn_loop (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot xInStart numInSlot sConst1 sIdx sTmp1 sTmp2
    hDisj hw om ptr0 x0 numIn xIn hx_disj hx_w hbuf hp_w
  have hset0 : evalMemStmt w R A u Dc (.setConst sIdx 0) wm om rem =
      some (Function.update wm sIdx 0, om, rem - 18) := by
    simp [evalMemStmt, show ¬ rem < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm0 := Function.update wm sIdx 0
  obtain ⟨wmL, remL, hevL, hremL, hptrL, hmemL, hothL⟩ :=
    hLoop numIn 0 wm0 (rem - 18) (Nat.zero_le _) (Nat.sub_zero numIn).symm
      (by simp [wm0]) (by simp [wm0, Function.update_of_ne (hne_0_4), ptr0])
      (by simp [wm0, Function.update_of_ne (hne_1_4), hS_x0])
      (by simp [wm0, Function.update_of_ne (hne_2_4), hS_n])
      (by simp [wm0, Function.update_of_ne (hne_3_4), hS_1])
      (fun k hk => by
        dsimp only [wm0]
        rw [Function.update_of_ne (fun h => (hx_disj k hk).1 (by simp [h])), hx_bits k hk])
      (by omega)
  have hset_t : evalMemStmt w R A u Dc (.setConst sTmp1 0) wmL om remL =
      some (Function.update wmL sTmp1 0, om, remL - 18) := by
    simp [evalMemStmt, show ¬ remL < 18 by omega, ramWordMask, Nat.zero_mod]
  set wmT1 := Function.update wmL sTmp1 0
  have hst_t : evalMemStmt w R A u Dc (.storeInd ptrSlot sTmp1) wmT1 om (remL - 18) =
      some (Function.update wmT1 (ptr0 + 2 * numIn) 0, om, remL - 18 - 30) := by
    simp [evalMemStmt, show ¬ remL - 18 < 30 by omega,
      show wmT1 ptrSlot = ptr0 + 2 * numIn by
        simp [wmT1, Function.update_of_ne (hne_0_5), hptrL],
      show wmT1 sTmp1 = 0 by simp [wmT1]]
  set wmT2 := Function.update wmT1 (ptr0 + 2 * numIn) 0
  have hwmT2_p : wmT2 ptrSlot = ptr0 + 2 * numIn := by
    dsimp only [wmT2, wmT1]
    rw [Function.update_of_ne (by have := hbuf ptrSlot (by simp); omega),
      Function.update_of_ne (hne_0_5), hptrL]
  have hwmT2_1 : wmT2 sConst1 = 1 := by
    dsimp only [wmT2, wmT1]
    rw [Function.update_of_ne (by have := hbuf sConst1 (by simp); omega),
      Function.update_of_ne (hne_3_5),
      hothL sConst1 (hne_3_0)
        (by simp [hne_3_4, hne_3_5, hne_3_6])
        (by have := hbuf sConst1 (by simp); omega)]
    dsimp only [wm0]
    rw [Function.update_of_ne (hne_3_4), hS_1]
  have hinc_t : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wmT2 om
      (remL - 18 - 30) =
      some (Function.update wmT2 ptrSlot (ptr0 + 2 * numIn + 1), om, remL - 18 - 30 - 42) := by
    simp [evalMemStmt, show ¬ remL - 18 - 30 < 42 by omega, hwmT2_p, hwmT2_1,
      evalMemBinOp_add_eq (by omega : ptr0 + 2 * numIn + 1 < 2 ^ w)]
  set wm' := Function.update wmT2 ptrSlot (ptr0 + 2 * numIn + 1)
  have hfl2 : ((List.finRange numIn).flatMap (fun i => [true, xIn i])).length = 2 * numIn := by
    simp [List.length_flatMap]
    ring
  have hflat_len : ((List.finRange numIn).flatMap (fun i => [true, xIn i]) ++ [false]).length =
      2 * numIn + 1 := by
    rw [List.length_append, List.length_singleton, hfl2]
  have hremL_le : remL ≤ rem - 18 := evalMemStmt_rem_le _ _ _ _ _ _ _ hevL
  refine ⟨wm', remL - 18 - 30 - 42, ?_, by omega, ?_, ?_, ?_⟩
  · dsimp only [mEmitXIn]
    rw [evalMemStmt_mSeqList_cons (by simp) hset0 (by omega),
      evalMemStmt_mSeqList_cons (by simp) hevL (by omega),
      evalMemStmt_mSeqList_cons (by simp) hset_t (by omega),
      evalMemStmt_mSeqList_cons (by simp) hst_t (by omega),
      evalMemStmt_mSeqList_singleton, hinc_t]
  · simp [wm', hflat_len, ptr0]; omega
  · intro k hk
    rw [hflat_len] at hk
    by_cases hlast : k = 2 * numIn
    · subst hlast
      rw [List.getElem_append_right hfl2.le]
      dsimp only [wm', wmT2]
      rw [Function.update_of_ne (by have := hbuf ptrSlot (by simp); omega), Function.update_self]
      simp [hfl2]
    · have hk2 : k < 2 * numIn := by omega
      rw [List.getElem_append_left (by rw [hfl2]; omega)]
      have hdiv_lt : k / 2 < numIn := by omega
      have hm := hmemL (k / 2) (Nat.zero_le _) hdiv_lt
      have hptr_ne_p : ptr0 + k ≠ ptrSlot := by
        have := hbuf ptrSlot (by simp); omega
      have hptr_ne_e : ptr0 + k ≠ ptr0 + 2 * numIn := by omega
      have hptr_ne_t1 : ptr0 + k ≠ sTmp1 := by
        have := hbuf sTmp1 (by simp); omega
      have hwm'_eq : wm' (ptr0 + k) = wmL (ptr0 + k) := by
        dsimp only [wm', wmT2, wmT1]
        rw [Function.update_of_ne hptr_ne_p, Function.update_of_ne hptr_ne_e,
          Function.update_of_ne hptr_ne_t1]
      have hk_fl : k < ((List.finRange numIn).flatMap (fun i => [true, xIn i])).length := by
        rw [hfl2]; exact hk2
      have hfl_val := memXIn_flatMap_getElem_at numIn xIn k hk2 hk_fl
      rw [hwm'_eq, hfl_val]
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · rw [show ptr0 + k = ptr0 + 2 * (k / 2) by omega, hm.1, if_pos h0]; rfl
      · rw [show ptr0 + k = ptr0 + 2 * (k / 2) + 1 by omega, hm.2,
          if_neg (show k % 2 ≠ 0 by omega)]
  · intro a hap hasc har
    rw [hflat_len] at har
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hasc
    dsimp only [wm', wmT2, wmT1]
    rw [Function.update_of_ne hap,
      Function.update_of_ne (fun h => by apply har; rw [h]; exact ⟨by omega, by omega⟩),
      Function.update_of_ne hasc.2.1,
      hothL a hap (by simp [hasc]) (fun ⟨h1_, h2_⟩ => har ⟨h1_, by omega⟩)]
    dsimp only [wm0]
    exact Function.update_of_ne hasc.1 _ _

/-- Append `wm cntSlot` copies of bit `valBit` (`0` or `1`) to `wm[wm ptrSlot ..]`. -/
def mEmitRepBit (ptrSlot cntSlot sConst1 sIdx sTmp : ℕ) (valBit : ℕ) : MemStmt :=
  mSeqList
    [ .setConst sIdx 0,
      .setConst sTmp valBit,
      .whileLt sIdx cntSlot
        (mSeqList
          [ .storeInd ptrSlot sTmp,
            .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sIdx sIdx sConst1 ]) ]

private lemma evalMemStmt_seq_assoc {w R A u : ℕ} {Dc : ℕ → ℕ} {s₁ s₂ s₃ : MemStmt}
    {wm om wm1 om1 wm' om' : ℕ → ℕ} {rem rem1 rem' : ℕ}
    (h1 : evalMemStmt w R A u Dc (.seq s₁ s₂) wm om rem = some (wm1, om1, rem1))
    (h2 : evalMemStmt w R A u Dc s₃ wm1 om1 rem1 = some (wm', om', rem')) :
    evalMemStmt w R A u Dc (.seq s₁ (.seq s₂ s₃)) wm om rem = some (wm', om', rem') := by
  rw [evalMemStmt] at h1 ⊢
  cases hs1 : evalMemStmt w R A u Dc s₁ wm om rem with
  | none => simp [hs1] at h1
  | some v =>
    rcases v with ⟨wa, oa, ra⟩
    simp only [hs1] at h1 ⊢
    have hle : ra ≤ rem := evalMemStmt_rem_le _ _ _ _ _ _ _ hs1
    rw [dif_pos hle] at h1 ⊢
    rw [evalMemStmt_seq_of_eq h1 (evalMemStmt_rem_le _ _ _ _ _ _ _ h1)]
    exact h2

private lemma evalMemStmt_seq4_assoc {w R A u : ℕ} {Dc : ℕ → ℕ}
    {s₁ s₂ s₃ s₄ s₅ : MemStmt} {wm om wm1 om1 wm' om' : ℕ → ℕ} {rem rem1 rem' : ℕ}
    (h1 : evalMemStmt w R A u Dc (.seq s₁ (.seq s₂ (.seq s₃ s₄))) wm om rem =
      some (wm1, om1, rem1))
    (h2 : evalMemStmt w R A u Dc s₅ wm1 om1 rem1 = some (wm', om', rem')) :
    evalMemStmt w R A u Dc (.seq s₁ (.seq s₂ (.seq s₃ (.seq s₄ s₅)))) wm om rem =
      some (wm', om', rem') := by
  rw [evalMemStmt] at h1 ⊢
  cases hs1 : evalMemStmt w R A u Dc s₁ wm om rem with
  | none => simp [hs1] at h1
  | some v =>
    rcases v with ⟨wa, oa, ra⟩; simp only [hs1] at h1 ⊢
    have hle : ra ≤ rem := evalMemStmt_rem_le _ _ _ _ _ _ _ hs1
    rw [dif_pos hle] at h1 ⊢
    rw [evalMemStmt] at h1 ⊢
    cases hs2 : evalMemStmt w R A u Dc s₂ wa oa ra with
    | none => simp [hs2] at h1
    | some v2 =>
      rcases v2 with ⟨wb, ob, rb⟩; simp only [hs2] at h1 ⊢
      have hle2 : rb ≤ ra := evalMemStmt_rem_le _ _ _ _ _ _ _ hs2
      rw [dif_pos hle2] at h1 ⊢
      exact evalMemStmt_seq_assoc h1 h2

private lemma evalMemStmt_seq5_assoc {w R A u : ℕ} {Dc : ℕ → ℕ}
    {s₁ s₂ s₃ s₄ s₅ s₆ : MemStmt} {wm om wm1 om1 wm' om' : ℕ → ℕ} {rem rem1 rem' : ℕ}
    (h1 : evalMemStmt w R A u Dc (.seq s₁ (.seq s₂ (.seq s₃ (.seq s₄ s₅)))) wm om rem =
      some (wm1, om1, rem1))
    (h2 : evalMemStmt w R A u Dc s₆ wm1 om1 rem1 = some (wm', om', rem')) :
    evalMemStmt w R A u Dc (.seq s₁ (.seq s₂ (.seq s₃ (.seq s₄ (.seq s₅ s₆))))) wm om rem =
      some (wm', om', rem') := by
  rw [evalMemStmt] at h1 ⊢
  cases hs1 : evalMemStmt w R A u Dc s₁ wm om rem with
  | none => simp [hs1] at h1
  | some v =>
    rcases v with ⟨wa, oa, ra⟩; simp only [hs1] at h1 ⊢
    have hle : ra ≤ rem := evalMemStmt_rem_le _ _ _ _ _ _ _ hs1
    rw [dif_pos hle] at h1 ⊢
    exact evalMemStmt_seq4_assoc h1 h2

private lemma evalMemStmt_mSeqList_append {w R A u : ℕ} {Dc : ℕ → ℕ}
    (xs ys : List MemStmt) {wm om wm1 om1 wm' om' : ℕ → ℕ} {rem rem1 rem' : ℕ}
    (hxs : xs ≠ []) (hys : ys ≠ [])
    (h1 : evalMemStmt w R A u Dc (mSeqList xs) wm om rem = some (wm1, om1, rem1))
    (h2 : evalMemStmt w R A u Dc (mSeqList ys) wm1 om1 rem1 = some (wm', om', rem')) :
    evalMemStmt w R A u Dc (mSeqList (xs ++ ys)) wm om rem = some (wm', om', rem') := by
  induction xs generalizing wm om rem with
  | nil => exact absurd rfl hxs
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact absurd rfl hys
      | cons y ys' =>
        dsimp only [mSeqList] at h1
        change evalMemStmt w R A u Dc (.seq x (mSeqList (y :: ys'))) wm om rem =
          some (wm', om', rem')
        rw [evalMemStmt_seq_of_eq h1 (evalMemStmt_rem_le _ _ _ _ _ _ _ h1)]
        exact h2
    | cons x2 xs2 =>
      change evalMemStmt w R A u Dc (.seq x (mSeqList ((x2 :: xs2) ++ ys))) wm om rem =
        some (wm', om', rem')
      change evalMemStmt w R A u Dc (.seq x (mSeqList (x2 :: xs2))) wm om rem =
        some (wm1, om1, rem1) at h1
      rw [evalMemStmt] at h1 ⊢
      cases hx : evalMemStmt w R A u Dc x wm om rem with
      | none => simp [hx] at h1
      | some v =>
        rcases v with ⟨wa, oa, ra⟩
        simp only [hx] at h1 ⊢
        rw [dif_pos (evalMemStmt_rem_le _ _ _ _ _ _ _ hx)] at h1 ⊢
        exact ih (by simp) h1

private lemma trie_rem_branch1 {r0 rb rc rd l : ℕ}
    (hb : r0 - 18 - 18 - 72 ≤ rb) (hc : rb - (60 + 350 * l) ≤ rc)
    (hd : rc - (90 + 180 * l) ≤ rd) : r0 - (260 + 700 * l) ≤ rd := by omega

private lemma trie_rem_branch2 {r0 rb rc rd l : ℕ}
    (hb : r0 - 24 - 72 ≤ rb) (hc : rb - (60 + 350 * l) ≤ rc)
    (hd : rc - (60 + 350 * l) ≤ rd) : r0 - (260 + 700 * l) ≤ rd := by omega

private lemma trie_avail_b1 {r0 rb l : ℕ}
    (h0 : 260 + 700 * l ≤ r0) (hb : r0 - 18 - 18 - 72 ≤ rb) : 150 + 530 * l ≤ rb := by omega

private lemma trie_avail_c1 {rb rc l : ℕ}
    (hb : 150 + 530 * l ≤ rb) (hc : rb - (60 + 350 * l) ≤ rc) : 90 + 180 * l ≤ rc := by omega

private lemma trie_avail_b2 {r0 rb l : ℕ}
    (h0 : 260 + 700 * l ≤ r0) (hb : r0 - 24 - 72 ≤ rb) : 120 + 700 * l ≤ rb := by omega

private lemma trie_avail_c2 {rb rc l : ℕ}
    (hb : 120 + 700 * l ≤ rb) (hc : rb - (60 + 350 * l) ≤ rc) : 60 + 350 * l ≤ rc := by omega

/-- Emit `trieCount` `PrefixTrieNode` records (`3` words/node at `wm[trieStart ..]`:
`(tag, a, b)` with `tag = 0` for `.leaf a` and `tag = 1` for `.branch a b`) plus trailing `0`. -/
def mEmitTrie (ptrSlot trieStart trieCountSlot lenSlot sConst1 sConst3 sIdx sRec sTag sA sB
    sInnerIdx sTmp1 sTmp2 : ℕ) : MemStmt :=
  mSeqList
    [ .setConst sIdx 0,
      .whileLt sIdx trieCountSlot
        (mSeqList
          [ .binOp .mul sTmp1 sIdx sConst3,
            .binOp .add sRec trieStart sTmp1,
            .loadInd sTag sRec,
            .binOp .add sTmp1 sRec sConst1,
            .loadInd sA sTmp1,
            .binOp .add sTmp1 sTmp1 sConst1,
            .loadInd sB sTmp1,
            .storeInd ptrSlot sConst1,
            .binOp .add ptrSlot ptrSlot sConst1,
            .ifZero sTag
              (mSeqList
                [ .setConst sTmp1 0,
                  .storeInd ptrSlot sTmp1,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  mEmitBitsBE ptrSlot sA lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  mEmitRepBit ptrSlot lenSlot sConst1 sInnerIdx sTmp1 0 ])
              (mSeqList
                [ .storeInd ptrSlot sConst1,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  mEmitBitsBE ptrSlot sA lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  mEmitBitsBE ptrSlot sB lenSlot sConst1 sInnerIdx sTmp1 sTmp2 ]),
            .binOp .add sIdx sIdx sConst1 ]),
      .setConst sTmp1 0,
      .storeInd ptrSlot sTmp1,
      .binOp .add ptrSlot ptrSlot sConst1 ]

/-- Emit `libCount` library circuits (`2` words/ckt at `wm[libStart ..]`: `(numGates, gateStart)`,
`6` words/gate: `(in1, in2, tt00, tt01, tt10, tt11)`) plus trailing `0`. -/
def mEmitLib (ptrSlot libStart libCountSlot lenSlot sConst1 sConst2 sConst6
    sIdx sGIdx sRec sNumG sGStart sGRec sIn1 sIn2 sTT sInnerIdx sTmp1 sTmp2 : ℕ) : MemStmt :=
  mSeqList
    [ .setConst sIdx 0,
      .whileLt sIdx libCountSlot
        (mSeqList
          [ .storeInd ptrSlot sConst1,
            .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .mul sTmp1 sIdx sConst2,
            .binOp .add sRec libStart sTmp1,
            .loadInd sNumG sRec,
            .binOp .add sTmp1 sRec sConst1,
            .loadInd sGStart sTmp1,
            .setConst sGIdx 0,
            .whileLt sGIdx sNumG
              (mSeqList
                [ .storeInd ptrSlot sConst1,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  .binOp .mul sTmp1 sGIdx sConst6,
                  .binOp .add sGRec sGStart sTmp1,
                  .loadInd sIn1 sGRec,
                  .binOp .add sTmp1 sGRec sConst1,
                  .loadInd sIn2 sTmp1,
                  mEmitBitsBE ptrSlot sIn1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  mEmitBitsBE ptrSlot sIn2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  .binOp .add sGRec sGRec sConst2,
                  .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  .binOp .add sGRec sGRec sConst1,
                  .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  .binOp .add sGRec sGRec sConst1,
                  .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  .binOp .add sGRec sGRec sConst1,
                  .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  .binOp .add sGIdx sGIdx sConst1 ]),
            .setConst sTmp1 0,
            .storeInd ptrSlot sTmp1,
            .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sIdx sIdx sConst1 ]),
      .setConst sTmp1 0,
      .storeInd ptrSlot sTmp1,
      .binOp .add ptrSlot ptrSlot sConst1 ]

/-- Emit `numArgs` `(off, stride)` pairs (`2` words/arg at `wm[argsStart ..]`) plus `0`. -/
def mEmitArgs (ptrSlot argsStart numArgsSlot lenSlot sConst1 sConst2
    sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 : ℕ) : MemStmt :=
  mSeqList
    [ .setConst sAIdx 0,
      .whileLt sAIdx numArgsSlot
        (mSeqList
          [ .storeInd ptrSlot sConst1,
            .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .mul sTmp1 sAIdx sConst2,
            .binOp .add sARec argsStart sTmp1,
            .loadInd sOff sARec,
            .binOp .add sTmp1 sARec sConst1,
            .loadInd sStr sTmp1,
            mEmitBitsBE ptrSlot sOff lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
            mEmitBitsBE ptrSlot sStr lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
            .binOp .add sAIdx sAIdx sConst1 ]),
      .setConst sTmp1 0,
      .storeInd ptrSlot sTmp1,
      .binOp .add ptrSlot ptrSlot sConst1 ]

/-- Emit `opsCount` `SymOp` records (`7` words/op at `wm[opsStart ..]`:
`(tag, f1, f2, f3, f4, numArgs, argsStart)`) plus trailing `0`. -/
def mEmitSymOps (ptrSlot opsStart opsCountSlot lenSlot sConst1 sConst2 sConst7
    sIdx sRec sTag sF1 sF2 sF3 sF4 sNumA sAStart sAIdx sARec sOff sStr
    sInnerIdx sTmp1 sTmp2 : ℕ) : MemStmt :=
  mSeqList
    [ .setConst sIdx 0,
      .whileLt sIdx opsCountSlot
        (mSeqList
          [ .binOp .mul sTmp1 sIdx sConst7,
            .binOp .add sRec opsStart sTmp1,
            .loadInd sTag sRec,
            .binOp .add sRec sRec sConst1, .loadInd sF1 sRec,
            .binOp .add sRec sRec sConst1, .loadInd sF2 sRec,
            .binOp .add sRec sRec sConst1, .loadInd sF3 sRec,
            .binOp .add sRec sRec sConst1, .loadInd sF4 sRec,
            .binOp .add sRec sRec sConst1, .loadInd sNumA sRec,
            .binOp .add sRec sRec sConst1, .loadInd sAStart sRec,
            .storeInd ptrSlot sConst1,
            .binOp .add ptrSlot ptrSlot sConst1,
            .ifZero sTag
              (mSeqList
                [ .setConst sTmp1 0,
                  .storeInd ptrSlot sTmp1,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  .storeInd ptrSlot sF2,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  mEmitArgs ptrSlot sAStart sNumA lenSlot sConst1 sConst2
                    sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 ])
              (mSeqList
                [ .storeInd ptrSlot sConst1,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  mEmitBitsBE ptrSlot sF2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  mEmitBitsBE ptrSlot sF4 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  mEmitArgs ptrSlot sAStart sNumA lenSlot sConst1 sConst2
                    sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 ]),
            .binOp .add sIdx sIdx sConst1 ]),
      .setConst sTmp1 0,
      .storeInd ptrSlot sTmp1,
      .binOp .add ptrSlot ptrSlot sConst1 ]

/-- Local copy of big-endian bit-vector encoding (`= SymbolicQkEvaluatorTM.encodeBitsBE`). -/
def memBitsBE (l n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin l => n.testBit (l - 1 - i.val))

lemma evalMemStmt_mEmitRepBit {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot cntSlot sConst1 sIdx sTmp : ℕ)
    (hDisj : [ptrSlot, cntSlot, sConst1, sIdx, sTmp].Nodup)
    (wm om : ℕ → ℕ) (cnt valBit : ℕ)
    (hval_lt2 : valBit < 2) (hS_cnt : wm cntSlot = cnt) (hS_1 : wm sConst1 = 1)
    (hbuf : ∀ x ∈ [ptrSlot, cntSlot, sConst1, sIdx, sTmp], x < wm ptrSlot)
    (hp_w : wm ptrSlot + cnt < 2 ^ w) (hw : 1 ≤ w)
    (rem : ℕ) (hrem : 90 + 180 * cnt ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mEmitRepBit ptrSlot cntSlot sConst1 sIdx sTmp valBit) wm om rem =
        some (wm', om, rem') ∧
      rem - (90 + 180 * cnt) ≤ rem' ∧
      MemBufExt ptrSlot [sIdx, sTmp] (List.replicate cnt (valBit == 1)) wm wm' := by
  have hInj : Function.Injective ([ptrSlot, cntSlot, sConst1, sIdx, sTmp].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 5, i ≠ j →
      ([ptrSlot, cntSlot, sConst1, sIdx, sTmp].get i) ≠
      ([ptrSlot, cntSlot, sConst1, sIdx, sTmp].get j) := fun i j hij => hInj.ne hij
  have hne_0_3 : ptrSlot ≠ sIdx := hne_s ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
  have hne_0_4 : ptrSlot ≠ sTmp := hne_s ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_1_0 : cntSlot ≠ ptrSlot := hne_s ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_1_3 : cntSlot ≠ sIdx := hne_s ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  have hne_1_4 : cntSlot ≠ sTmp := hne_s ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_2_0 : sConst1 ≠ ptrSlot := hne_s ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_2_3 : sConst1 ≠ sIdx := hne_s ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
  have hne_2_4 : sConst1 ≠ sTmp := hne_s ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_3_0 : sIdx ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_4 : sIdx ≠ sTmp := hne_s ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_4_0 : sTmp ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_3 : sTmp ≠ sIdx := hne_s ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  let ptr0 := wm ptrSlot
  let bVal : Bool := (valBit == 1)
  have hvb_eq : ramWordMask w valBit = if bVal then 1 else 0 := by
    have hlt : valBit < 2 ^ w := by
      have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
      omega
    rcases (by omega : valBit = 0 ∨ valBit = 1) with rfl | rfl <;>
      simp [ramWordMask, Nat.mod_eq_of_lt hlt, bVal]
  have hLoop : ∀ (nRem i0 : ℕ) (wmL : ℕ → ℕ) (remL : ℕ),
      i0 ≤ cnt → nRem = cnt - i0 →
      wmL sIdx = i0 → wmL ptrSlot = ptr0 + i0 → wmL cntSlot = cnt →
      wmL sConst1 = 1 → wmL sTmp = (if bVal then 1 else 0) →
      36 + 180 * nRem ≤ remL →
      ∃ wmL' remL',
        evalMemStmt w R A u Dc
          (.whileLt sIdx cntSlot
            (mSeqList
              [ .storeInd ptrSlot sTmp,
                .binOp .add ptrSlot ptrSlot sConst1,
                .binOp .add sIdx sIdx sConst1 ]))
          wmL om remL = some (wmL', om, remL') ∧
        remL - (36 + 180 * nRem) ≤ remL' ∧
        wmL' ptrSlot = ptr0 + cnt ∧
        (∀ k, i0 ≤ k → k < cnt → wmL' (ptr0 + k) = if bVal then 1 else 0) ∧
        (∀ a, a ≠ ptrSlot → a ∉ [sIdx, sTmp] →
          ¬ (ptr0 + i0 ≤ a ∧ a < ptr0 + cnt) → wmL' a = wmL a) := by
    intro nRem
    induction nRem with
    | zero =>
      intro i0 wmL remL hi0 hn wmi wmp wmc wm1 wmt hrl
      have hic : i0 = cnt := by omega
      rw [evalMemStmt, dif_neg (by omega), if_neg (by rw [wmi, wmc, hic]; omega)]
      refine ⟨wmL, remL - 36, rfl, by omega, by rw [wmp, hic], fun k hk1 hk2 => by omega,
        fun a _ _ _ => rfl⟩
    | succ d ih =>
      intro i0 wmL remL hi0 hn wmi wmp wmc wm1 wmt hrl
      have hic : i0 < cnt := by omega
      have hne_addr : ∀ x ∈ [ptrSlot, cntSlot, sConst1, sIdx, sTmp], ptr0 + i0 ≠ x :=
        fun x hx => by have := hbuf x hx; omega
      have hev1 : evalMemStmt w R A u Dc (.storeInd ptrSlot sTmp) wmL om (remL - 36) =
          some (Function.update wmL (ptr0 + i0) (if bVal then 1 else 0), om, remL - 36 - 30) := by
        simp [evalMemStmt, show ¬ remL - 36 < 30 by omega, wmp, wmt]
      set wm1' := Function.update wmL (ptr0 + i0) (if bVal then 1 else 0)
      have hwm1'_p : wm1' ptrSlot = ptr0 + i0 := by
        dsimp only [wm1']
        rw [Function.update_of_ne (hne_addr ptrSlot (by simp)).symm, wmp]
      have hwm1'_1 : wm1' sConst1 = 1 := by
        dsimp only [wm1']
        rw [Function.update_of_ne (hne_addr sConst1 (by simp)).symm, wm1]
      have hev2 : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wm1' om
          (remL - 36 - 30) =
          some (Function.update wm1' ptrSlot (ptr0 + i0 + 1), om, remL - 36 - 30 - 42) := by
        simp [evalMemStmt, show ¬ remL - 36 - 30 < 42 by omega, hwm1'_p, hwm1'_1,
          evalMemBinOp_add_eq (by omega : ptr0 + i0 + 1 < 2 ^ w)]
      set wm2 := Function.update wm1' ptrSlot (ptr0 + i0 + 1)
      have hwm2_i : wm2 sIdx = i0 := by
        dsimp only [wm2, wm1']
        rw [Function.update_of_ne (hne_3_0),
          Function.update_of_ne (hne_addr sIdx (by simp)).symm, wmi]
      have hwm2_1 : wm2 sConst1 = 1 := by
        dsimp only [wm2]
        rw [Function.update_of_ne (hne_2_0), hwm1'_1]
      have hev3 : evalMemStmt w R A u Dc (.binOp .add sIdx sIdx sConst1) wm2 om
          (remL - 36 - 30 - 42) =
          some (Function.update wm2 sIdx (i0 + 1), om, remL - 36 - 30 - 42 - 42) := by
        simp [evalMemStmt, show ¬ remL - 36 - 30 - 42 < 42 by omega, hwm2_i, hwm2_1,
          evalMemBinOp_add_eq (by omega : i0 + 1 < 2 ^ w)]
      set wm3 := Function.update wm2 sIdx (i0 + 1)
      have hbody : evalMemStmt w R A u Dc (mSeqList
          [.storeInd ptrSlot sTmp, .binOp .add ptrSlot ptrSlot sConst1,
           .binOp .add sIdx sIdx sConst1]) wmL om (remL - 36) =
          some (wm3, om, remL - 36 - 30 - 42 - 42) := by
        dsimp only [mSeqList]
        rw [evalMemStmt_seq_of_eq hev1 (by omega), evalMemStmt_seq_of_eq hev2 (by omega), hev3]
      rw [evalMemStmt, dif_neg (by omega), if_pos (by rw [wmi, wmc]; exact hic), hbody]
      dsimp only
      rw [dif_neg (by omega)]
      obtain ⟨wmL', remL', hevRec, hremRec, hptrRec, hmemRec, hothRec⟩ :=
        ih (i0 + 1) wm3 (remL - 36 - 30 - 42 - 42 - 30) (by omega) (by omega)
          (by simp [wm3])
          (by simp [wm3, Function.update_of_ne (hne_0_3), wm2]; omega)
          (by simp [wm3, wm2, wm1', Function.update_of_ne (hne_1_3),
            Function.update_of_ne (hne_1_0),
            Function.update_of_ne (hne_addr cntSlot (by simp)).symm, wmc])
          (by simp [wm3, Function.update_of_ne (hne_2_3), hwm2_1])
          (by simp [wm3, wm2, wm1', Function.update_of_ne (hne_4_3),
            Function.update_of_ne (hne_4_0),
            Function.update_of_ne (hne_addr sTmp (by simp)).symm, wmt])
          (by omega)
      refine ⟨wmL', remL', hevRec, by omega, hptrRec, fun k hk1 hk2 => ?_, fun a hap hasc har => ?_⟩
      · rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
        · rw [hothRec (ptr0 + i0) (hne_addr ptrSlot (by simp))
            (fun h => hne_addr (ptr0 + i0) (by simp at h ⊢; tauto) rfl) (by omega)]
          simp [wm3, wm2, wm1', Function.update_of_ne (hne_addr sIdx (by simp)),
            Function.update_of_ne (hne_addr ptrSlot (by simp))]
        · exact hmemRec k hlt hk2
      · rw [hothRec a hap hasc (fun ⟨h1_, h2_⟩ => har ⟨by omega, h2_⟩)]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hasc
        have hne_b : a ≠ ptr0 + i0 := fun h => by apply har; rw [h]; exact ⟨le_rfl, by omega⟩
        simp [wm3, wm2, wm1', Function.update_of_ne hasc.1, Function.update_of_ne hap,
          Function.update_of_ne hne_b]
  have hev_i : evalMemStmt w R A u Dc (.setConst sIdx 0) wm om rem =
      some (Function.update wm sIdx 0, om, rem - 18) := by
    simp [evalMemStmt, show ¬ rem < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm0 := Function.update wm sIdx 0
  have hev_t : evalMemStmt w R A u Dc (.setConst sTmp valBit) wm0 om (rem - 18) =
      some (Function.update wm0 sTmp (if bVal then 1 else 0), om, rem - 18 - 18) := by
    simp [evalMemStmt, show ¬ rem - 18 < 18 by omega, hvb_eq]
  set wm0' := Function.update wm0 sTmp (if bVal then 1 else 0)
  obtain ⟨wm', rem', hevL, hremL, hptrL, hmemL, hothL⟩ :=
    hLoop cnt 0 wm0' (rem - 18 - 18) (Nat.zero_le _) (Nat.sub_zero cnt).symm
      (by simp [wm0', Function.update_of_ne (hne_3_4), wm0])
      (by simp [wm0', wm0, Function.update_of_ne (hne_0_4),
        Function.update_of_ne (hne_0_3), ptr0])
      (by simp [wm0', wm0, Function.update_of_ne (hne_1_4),
        Function.update_of_ne (hne_1_3), hS_cnt])
      (by simp [wm0', wm0, Function.update_of_ne (hne_2_4),
        Function.update_of_ne (hne_2_3), hS_1])
      (by simp [wm0']) (by omega)
  refine ⟨wm', rem', ?_, by omega, ?_, ?_, ?_⟩
  · dsimp only [mEmitRepBit, mSeqList]
    dsimp only [mSeqList] at hevL
    rw [evalMemStmt_seq_of_eq hev_i (by omega), evalMemStmt_seq_of_eq hev_t (by omega), hevL]
  · simp [hptrL, ptr0]
  · intro k hk
    rw [List.length_replicate] at hk
    rw [hmemL k (Nat.zero_le _) hk]
    simp [bVal]
  · intro a hap hasc har
    rw [List.length_replicate] at har
    rw [hothL a hap hasc har]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hasc
    dsimp only [wm0', wm0]
    rw [Function.update_of_ne hasc.2, Function.update_of_ne hasc.1]

/-- Bitstring of one serialized trie node `(tag, a, b)` matching `encodeTrieNode`. -/
def memTrieNodeBits (l tag a b : ℕ) : List Bool :=
  if tag = 0 then [true, false] ++ memBitsBE l a ++ List.replicate l false
  else [true, true] ++ memBitsBE l a ++ memBitsBE l b

lemma memTrieNodeBits_length (l tag a b : ℕ) :
    (memTrieNodeBits l tag a b).length = 2 * l + 2 := by
  unfold memTrieNodeBits memBitsBE
  split_ifs <;> simp <;> omega

private lemma evalMemStmt_mEmitTrie_if {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot lenSlot sConst1 sTag sA sB sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, lenSlot, sConst1, sTag, sA, sB, sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 3 ≤ w) (wm9 om : ℕ → ℕ) (pCur tag aVal bVal l : ℕ)
    (hl_w : l < w) (ha_w : aVal < 2 ^ w) (hb_w : bVal < 2 ^ w)
    (hwm9_p : wm9 ptrSlot = pCur + 1) (hwm9_tag : wm9 sTag = tag)
    (hwm9_a : wm9 sA = aVal) (hwm9_b : wm9 sB = bVal)
    (hwm9_l : wm9 lenSlot = l) (hwm9_1 : wm9 sConst1 = 1)
    (hslots_lt : ∀ x ∈ [ptrSlot, lenSlot, sConst1, sTag, sA, sB, sInnerIdx, sTmp1, sTmp2],
      x < pCur)
    (hpCur_bd : pCur + (2 * l + 2) < 2 ^ w) (rem9 : ℕ) (hrem9_avail : 260 + 700 * l ≤ rem9) :
    ∃ wm10 rem10,
      evalMemStmt w R A u Dc
        (.ifZero sTag
          (mSeqList
            [ .setConst sTmp1 0, .storeInd ptrSlot sTmp1,
              .binOp .add ptrSlot ptrSlot sConst1,
              mEmitBitsBE ptrSlot sA lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitRepBit ptrSlot lenSlot sConst1 sInnerIdx sTmp1 0 ])
          (mSeqList
            [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
              mEmitBitsBE ptrSlot sA lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitBitsBE ptrSlot sB lenSlot sConst1 sInnerIdx sTmp1 sTmp2 ]))
        wm9 om rem9 = some (wm10, om, rem10) ∧
      rem9 - (260 + 700 * l) ≤ rem10 ∧
      MemBufExt ptrSlot [sInnerIdx, sTmp1, sTmp2]
        ((memTrieNodeBits l tag aVal bVal).drop 1) wm9 wm10 := by
  have hInj : Function.Injective
      ([ptrSlot, lenSlot, sConst1, sTag, sA, sB, sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 9, i ≠ j →
      ([ptrSlot, lenSlot, sConst1, sTag, sA, sB, sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, lenSlot, sConst1, sTag, sA, sB, sInnerIdx, sTmp1, sTmp2].get j) :=
    fun i j hij => hInj.ne hij
  have hne_0_2 : ptrSlot ≠ sConst1 := hne_s ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_0_7 : ptrSlot ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_1_0 : lenSlot ≠ ptrSlot := hne_s ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_1_6 : lenSlot ≠ sInnerIdx := hne_s ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_1_7 : lenSlot ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_1_8 : lenSlot ≠ sTmp2 := hne_s ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_2_0 : sConst1 ≠ ptrSlot := hne_s ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_2_6 : sConst1 ≠ sInnerIdx := hne_s ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_2_7 : sConst1 ≠ sTmp1 := hne_s ⟨2, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_2_8 : sConst1 ≠ sTmp2 := hne_s ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_4_0 : sA ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_7 : sA ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_5_0 : sB ≠ ptrSlot := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_6 : sB ≠ sInnerIdx := hne_s ⟨5, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_5_7 : sB ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_5_8 : sB ≠ sTmp2 := hne_s ⟨5, by decide⟩ ⟨8, by decide⟩ (by decide)
  by_cases htag0 : tag = 0
  · have hev_set : evalMemStmt w R A u Dc (.setConst sTmp1 0) wm9 om (rem9 - 18) =
        some (Function.update wm9 sTmp1 0, om, rem9 - 18 - 18) := by
      simp [evalMemStmt, show ¬ rem9 - 18 < 18 by omega, ramWordMask, Nat.zero_mod]
    set wm9a := Function.update wm9 sTmp1 0
    have h9a_p : wm9a ptrSlot = pCur + 1 := by
      dsimp only [wm9a]; rw [Function.update_of_ne (hne_0_7), hwm9_p]
    have hbe1 := evalMemStmt_mEmitBit (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
      (valSlot := sTmp1) (hne_0_2) (wm := wm9a) (om := om) false (by simp [wm9a])
      (by dsimp only [wm9a]; rw [Function.update_of_ne (hne_2_7), hwm9_1])
      (by rw [h9a_p]; have := hslots_lt ptrSlot (by simp); omega)
      (by rw [h9a_p]; have := hslots_lt sConst1 (by simp); omega)
      (by rw [h9a_p]; omega) (rem9 - 18 - 18) (by omega)
    rcases hbe1 with ⟨wm9b, rem9b, hev_9b, hrem_9b, hExt_9b⟩
    have h9b_p : wm9b ptrSlot = pCur + 2 := by rw [hExt_9b.1, h9a_p]; simp
    have hrem9b_avail : 150 + 530 * l ≤ rem9b := trie_avail_b1 hrem9_avail hrem_9b
    have hDisjA : [ptrSlot, sA, lenSlot, sConst1, sInnerIdx, sTmp1, sTmp2].Nodup :=
      nodup_get_fin hDisj 9 rfl [0, 4, 1, 2, 6, 7, 8] (by decide)
    have hbeA := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
      ptrSlot sA lenSlot sConst1 sInnerIdx sTmp1 sTmp2 hDisjA (by omega)
      wm9b om aVal l hl_w ha_w
      (by
        rw [hExt_9b.2.2 _ (hne_4_0) (by simp)
          (by rw [h9a_p]; intro h; have := hslots_lt sA (by simp); omega)]
        dsimp only [wm9a]; rw [Function.update_of_ne (hne_4_7), hwm9_a])
      (by
        rw [hExt_9b.2.2 _ (hne_1_0) (by simp)
          (by rw [h9a_p]; intro h; have := hslots_lt lenSlot (by simp); omega)]
        dsimp only [wm9a]; rw [Function.update_of_ne (hne_1_7), hwm9_l])
      (by
        rw [hExt_9b.2.2 _ (hne_2_0) (by simp)
          (by rw [h9a_p]; intro h; have := hslots_lt sConst1 (by simp); omega)]
        dsimp only [wm9a]; rw [Function.update_of_ne (hne_2_7), hwm9_1])
      (fun y hy => by
        rw [h9b_p]
        have := hslots_lt y (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        omega)
      (by rw [h9b_p]; omega) rem9b (by omega)
    rcases hbeA with ⟨wm9c, rem9c, hev_9c, hrem_9c, hExt_9c⟩
    have h9c_p : wm9c ptrSlot = pCur + 2 + l := by rw [hExt_9c.1, h9b_p]; simp
    have hrem9c_avail : 90 + 180 * l ≤ rem9c := trie_avail_c1 hrem9b_avail hrem_9c
    have hDisjR : [ptrSlot, lenSlot, sConst1, sInnerIdx, sTmp1].Nodup :=
      nodup_get_fin hDisj 9 rfl [0, 1, 2, 6, 7] (by decide)
    have hbeR := evalMemStmt_mEmitRepBit (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
      ptrSlot lenSlot sConst1 sInnerIdx sTmp1 hDisjR wm9c om l 0 (by decide)
      (by
        rw [hExt_9c.2.2 _ (hne_1_0) (by simp [hne_1_6, hne_1_7, hne_1_8])
          (by rw [h9b_p]; intro h; have := hslots_lt lenSlot (by simp); omega)]
        rw [hExt_9b.2.2 _ (hne_1_0) (by simp)
          (by rw [h9a_p]; intro h; have := hslots_lt lenSlot (by simp); omega)]
        dsimp only [wm9a]; rw [Function.update_of_ne (hne_1_7), hwm9_l])
      (by
        rw [hExt_9c.2.2 _ (hne_2_0) (by simp [hne_2_6, hne_2_7, hne_2_8])
          (by rw [h9b_p]; intro h; have := hslots_lt sConst1 (by simp); omega)]
        rw [hExt_9b.2.2 _ (hne_2_0) (by simp)
          (by rw [h9a_p]; intro h; have := hslots_lt sConst1 (by simp); omega)]
        dsimp only [wm9a]; rw [Function.update_of_ne (hne_2_7), hwm9_1])
      (fun y hy => by
        rw [h9c_p]
        have := hslots_lt y (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp)
        omega)
      (by rw [h9c_p]; omega) (by omega) rem9c hrem9c_avail
    rcases hbeR with ⟨wm9d, rem9d, hev_9d, hrem_9d, hExt_9d⟩
    have hev_if : evalMemStmt w R A u Dc
        (.ifZero sTag
          (mSeqList
            [ .setConst sTmp1 0, .storeInd ptrSlot sTmp1,
              .binOp .add ptrSlot ptrSlot sConst1,
              mEmitBitsBE ptrSlot sA lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitRepBit ptrSlot lenSlot sConst1 sInnerIdx sTmp1 0 ])
          (mSeqList
            [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
              mEmitBitsBE ptrSlot sA lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitBitsBE ptrSlot sB lenSlot sConst1 sInnerIdx sTmp1 sTmp2 ]))
        wm9 om rem9 = some (wm9d, om, rem9d) := by
      rw [evalMemStmt, if_neg (by omega), if_pos (by rw [hwm9_tag, htag0])]
      dsimp only [mSeqList]
      rw [evalMemStmt_seq_of_eq hev_set (Nat.sub_le _ _)]
      dsimp only [mEmitBit, mSeqList] at hev_9b
      exact evalMemStmt_seq_assoc hev_9b
        (by rw [evalMemStmt_seq_of_eq hev_9c (evalMemStmt_rem_le _ _ _ _ _ _ _ hev_9c)]
            exact hev_9d)
    have hExt9a : MemBufExt ptrSlot [sInnerIdx, sTmp1, sTmp2] [] wm9 wm9a :=
      ⟨by simp [wm9a, Function.update_of_ne (hne_0_7)],
        fun k hk => by simp at hk,
        fun a _ hsc _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hsc
          dsimp only [wm9a]; exact Function.update_of_ne hsc.2.1 _ _⟩
    have hm1 := memBufExt_trans (sc := [sInnerIdx, sTmp1, sTmp2]) hExt9a hExt_9b
      (fun x hx => hx) (fun x hx => by simp at hx)
      (fun x hx => by simp at hx)
      (by rw [hwm9_p]; have := hslots_lt ptrSlot (by simp); omega)
    have hm2 := memBufExt_trans (sc := [sInnerIdx, sTmp1, sTmp2]) hm1 hExt_9c
      (fun x hx => hx)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp)
      (fun y hy => by
        rw [hwm9_p]
        have := hslots_lt y (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl <;> simp)
        omega)
      (by rw [hwm9_p]; have := hslots_lt ptrSlot (by simp); omega)
    have hm3 := memBufExt_trans hm2 hExt_9d (fun x hx => hx)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp)
      (fun y hy => by
        rw [hwm9_p]
        have := hslots_lt y (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> simp)
        omega)
      (by rw [hwm9_p]; have := hslots_lt ptrSlot (by simp); omega)
    refine ⟨wm9d, rem9d, hev_if, trie_rem_branch1 hrem_9b hrem_9c hrem_9d, ?_⟩
    rw [memTrieNodeBits, if_pos htag0]
    simpa [memBitsBE, List.drop_succ_cons] using hm3
  · have hev_set := evalMemStmt_mEmitBit (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
      (valSlot := sConst1) (hne_0_2) (wm := wm9) (om := om) true (by simp [hwm9_1]) hwm9_1
      (by rw [hwm9_p]; have := hslots_lt ptrSlot (by simp); omega)
      (by rw [hwm9_p]; have := hslots_lt sConst1 (by simp); omega)
      (by rw [hwm9_p]; omega) (rem9 - 24) (by omega)
    rcases hev_set with ⟨wm9b, rem9b, hev_9b, hrem_9b, hExt_9b⟩
    have h9b_p : wm9b ptrSlot = pCur + 2 := by rw [hExt_9b.1, hwm9_p]; simp
    have hrem9b_avail : 120 + 700 * l ≤ rem9b := trie_avail_b2 hrem9_avail hrem_9b
    have hDisjA : [ptrSlot, sA, lenSlot, sConst1, sInnerIdx, sTmp1, sTmp2].Nodup :=
      nodup_get_fin hDisj 9 rfl [0, 4, 1, 2, 6, 7, 8] (by decide)
    have hbeA := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
      ptrSlot sA lenSlot sConst1 sInnerIdx sTmp1 sTmp2 hDisjA (by omega)
      wm9b om aVal l hl_w ha_w
      (by rw [hExt_9b.2.2 _ (hne_4_0) (by simp)
        (by rw [hwm9_p]; intro h; have := hslots_lt sA (by simp); omega)]; exact hwm9_a)
      (by rw [hExt_9b.2.2 _ (hne_1_0) (by simp)
        (by rw [hwm9_p]; intro h; have := hslots_lt lenSlot (by simp); omega)]; exact hwm9_l)
      (by rw [hExt_9b.2.2 _ (hne_2_0) (by simp)
        (by rw [hwm9_p]; intro h; have := hslots_lt sConst1 (by simp); omega)]; exact hwm9_1)
      (fun y hy => by
        rw [h9b_p]
        have := hslots_lt y (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        omega)
      (by rw [h9b_p]; omega) rem9b (by omega)
    rcases hbeA with ⟨wm9c, rem9c, hev_9c, hrem_9c, hExt_9c⟩
    have h9c_p : wm9c ptrSlot = pCur + 2 + l := by rw [hExt_9c.1, h9b_p]; simp
    have hrem9c_avail : 60 + 350 * l ≤ rem9c := trie_avail_c2 hrem9b_avail hrem_9c
    have hDisjB : [ptrSlot, sB, lenSlot, sConst1, sInnerIdx, sTmp1, sTmp2].Nodup :=
      nodup_get_fin hDisj 9 rfl [0, 5, 1, 2, 6, 7, 8] (by decide)
    have hbeB := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
      ptrSlot sB lenSlot sConst1 sInnerIdx sTmp1 sTmp2 hDisjB (by omega)
      wm9c om bVal l hl_w hb_w
      (by
        rw [hExt_9c.2.2 _ (hne_5_0) (by simp [hne_5_6, hne_5_7, hne_5_8])
          (by rw [h9b_p]; intro h; have := hslots_lt sB (by simp); omega)]
        rw [hExt_9b.2.2 _ (hne_5_0) (by simp)
          (by rw [hwm9_p]; intro h; have := hslots_lt sB (by simp); omega)]
        exact hwm9_b)
      (by
        rw [hExt_9c.2.2 _ (hne_1_0) (by simp [hne_1_6, hne_1_7, hne_1_8])
          (by rw [h9b_p]; intro h; have := hslots_lt lenSlot (by simp); omega)]
        rw [hExt_9b.2.2 _ (hne_1_0) (by simp)
          (by rw [hwm9_p]; intro h; have := hslots_lt lenSlot (by simp); omega)]
        exact hwm9_l)
      (by
        rw [hExt_9c.2.2 _ (hne_2_0) (by simp [hne_2_6, hne_2_7, hne_2_8])
          (by rw [h9b_p]; intro h; have := hslots_lt sConst1 (by simp); omega)]
        rw [hExt_9b.2.2 _ (hne_2_0) (by simp)
          (by rw [hwm9_p]; intro h; have := hslots_lt sConst1 (by simp); omega)]
        exact hwm9_1)
      (fun y hy => by
        rw [h9c_p]
        have := hslots_lt y (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        omega)
      (by rw [h9c_p]; omega) rem9c (by omega)
    rcases hbeB with ⟨wm9d, rem9d, hev_9d, hrem_9d, hExt_9d⟩
    have hev_if : evalMemStmt w R A u Dc
        (.ifZero sTag
          (mSeqList
            [ .setConst sTmp1 0, .storeInd ptrSlot sTmp1,
              .binOp .add ptrSlot ptrSlot sConst1,
              mEmitBitsBE ptrSlot sA lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitRepBit ptrSlot lenSlot sConst1 sInnerIdx sTmp1 0 ])
          (mSeqList
            [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
              mEmitBitsBE ptrSlot sA lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitBitsBE ptrSlot sB lenSlot sConst1 sInnerIdx sTmp1 sTmp2 ]))
        wm9 om rem9 = some (wm9d, om, rem9d) := by
      rw [evalMemStmt, if_neg (by omega), if_neg (by rw [hwm9_tag]; exact htag0)]
      dsimp only [mSeqList]
      dsimp only [mEmitBit, mSeqList] at hev_9b
      have hev_if2 : evalMemStmt w R A u Dc
          ((MemStmt.storeInd ptrSlot sConst1).seq
            ((MemStmt.binOp MemBinOp.add ptrSlot ptrSlot sConst1).seq
              ((mEmitBitsBE ptrSlot sA lenSlot sConst1 sInnerIdx sTmp1 sTmp2).seq
                (mEmitBitsBE ptrSlot sB lenSlot sConst1 sInnerIdx sTmp1 sTmp2))))
          wm9 om (rem9 - 24) = some (wm9d, om, rem9d) :=
        evalMemStmt_seq_assoc hev_9b
          (by rw [evalMemStmt_seq_of_eq hev_9c (evalMemStmt_rem_le _ _ _ _ _ _ _ hev_9c)]
              exact hev_9d)
      rw [hev_if2]
    have hm1 := memBufExt_trans (sc := [sInnerIdx, sTmp1, sTmp2]) hExt_9b hExt_9c
      (fun x hx => by simp at hx)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp)
      (fun y hy => by
        rw [hwm9_p]
        have := hslots_lt y (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl <;> simp)
        omega)
      (by rw [hwm9_p]; have := hslots_lt ptrSlot (by simp); omega)
    have hm2 := memBufExt_trans hm1 hExt_9d (fun x hx => hx)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp)
      (fun y hy => by
        rw [hwm9_p]
        have := hslots_lt y (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl <;> simp)
        omega)
      (by rw [hwm9_p]; have := hslots_lt ptrSlot (by simp); omega)
    refine ⟨wm9d, rem9d, hev_if, trie_rem_branch2 hrem_9b hrem_9c hrem_9d, ?_⟩
    rw [memTrieNodeBits, if_neg htag0]
    simpa only [memBitsBE, List.cons_append, List.nil_append, List.drop_succ_cons,
      List.drop_zero, List.append_assoc] using hm2

private lemma trie_step_rem_le (w l remL rem11 : ℕ)
    (h : remL - (410 + 66 * w + (260 + 700 * l) + 42) ≤ rem11) :
    remL - (100 * w + 700 * l + 800) ≤ rem11 - 30 := by
  have h1 := Nat.sub_le_sub_right h 30
  rw [Nat.sub_sub] at h1
  have h2 : 410 + 66 * w + (260 + 700 * l) + 42 + 30 ≤ 100 * w + 700 * l + 800 := by omega
  exact le_trans (Nat.sub_le_sub_left h2 remL) h1

lemma evalMemStmt_mEmitTrie {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot trieStart trieCountSlot lenSlot sConst1 sConst3 sIdx sRec sTag sA sB
      sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, trieStart, trieCountSlot, lenSlot, sConst1, sConst3, sIdx, sRec,
      sTag, sA, sB, sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 3 ≤ w) (wm om : ℕ → ℕ) (ts0 nNodes l : ℕ)
    (nodes : Fin nNodes → ℕ × ℕ × ℕ)
    (hl_w : l < w)
    (hS_ts : wm trieStart = ts0) (hS_nc : wm trieCountSlot = nNodes) (hS_l : wm lenSlot = l)
    (hS_1 : wm sConst1 = 1) (hS_3 : wm sConst3 = 3)
    (hts_w : ts0 + 3 * nNodes < 2 ^ w)
    (hnodes_w : ∀ i : Fin nNodes, (nodes i).2.1 < 2 ^ w ∧ (nodes i).2.2 < 2 ^ w)
    (hnodes_mem : ∀ (i : Fin nNodes),
      wm (ts0 + 3 * i.val) = (nodes i).1 ∧
      wm (ts0 + 3 * i.val + 1) = (nodes i).2.1 ∧
      wm (ts0 + 3 * i.val + 2) = (nodes i).2.2)
    (hslots_lt : ∀ x ∈ [ptrSlot, trieStart, trieCountSlot, lenSlot, sConst1, sConst3, sIdx, sRec,
      sTag, sA, sB, sInnerIdx, sTmp1, sTmp2], x < wm ptrSlot)
    (hts_lt_slots : ∀ k < 3 * nNodes,
      ts0 + k ∉ [ptrSlot, trieStart, trieCountSlot, lenSlot, sConst1, sConst3, sIdx, sRec,
        sTag, sA, sB, sInnerIdx, sTmp1, sTmp2] ∧
      ¬ (wm ptrSlot ≤ ts0 + k ∧ ts0 + k < wm ptrSlot + (nNodes * (2 * l + 2) + 1)))
    (hp_w : wm ptrSlot + (nNodes * (2 * l + 2) + 1) < 2 ^ w)
    (rem : ℕ) (hrem : 160 + (100 * w + 700 * l + 800) * nNodes ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mEmitTrie ptrSlot trieStart trieCountSlot lenSlot sConst1 sConst3 sIdx sRec sTag sA sB
          sInnerIdx sTmp1 sTmp2) wm om rem = some (wm', om, rem') ∧
      rem - (160 + (100 * w + 700 * l + 800) * nNodes) ≤ rem' ∧
      MemBufExt ptrSlot [sIdx, sRec, sTag, sA, sB, sInnerIdx, sTmp1, sTmp2]
        ((List.finRange nNodes).flatMap (fun i =>
            memTrieNodeBits l (nodes i).1 (nodes i).2.1 (nodes i).2.2) ++ [false])
        wm wm' := by
  have hInj : Function.Injective ([ptrSlot, trieStart, trieCountSlot, lenSlot, sConst1, sConst3,
      sIdx, sRec, sTag, sA, sB, sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 14, i ≠ j →
      ([ptrSlot, trieStart, trieCountSlot, lenSlot, sConst1, sConst3, sIdx, sRec,
        sTag, sA, sB, sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, trieStart, trieCountSlot, lenSlot, sConst1, sConst3, sIdx, sRec,
        sTag, sA, sB, sInnerIdx, sTmp1, sTmp2].get j) := fun i j hij => hInj.ne hij
  have hne_0_3 : ptrSlot ≠ lenSlot := hne_s ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
  have hne_0_4 : ptrSlot ≠ sConst1 := hne_s ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_0_6 : ptrSlot ≠ sIdx := hne_s ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_0_7 : ptrSlot ≠ sRec := hne_s ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_0_8 : ptrSlot ≠ sTag := hne_s ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_0_9 : ptrSlot ≠ sA := hne_s ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_0_10 : ptrSlot ≠ sB := hne_s ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_0_12 : ptrSlot ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_1_0 : trieStart ≠ ptrSlot := hne_s ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_1_6 : trieStart ≠ sIdx := hne_s ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_1_7 : trieStart ≠ sRec := hne_s ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_1_8 : trieStart ≠ sTag := hne_s ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_1_9 : trieStart ≠ sA := hne_s ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_1_10 : trieStart ≠ sB := hne_s ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_1_11 : trieStart ≠ sInnerIdx := hne_s ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_1_12 : trieStart ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_1_13 : trieStart ≠ sTmp2 := hne_s ⟨1, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_2_0 : trieCountSlot ≠ ptrSlot := hne_s ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_2_6 : trieCountSlot ≠ sIdx := hne_s ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_2_7 : trieCountSlot ≠ sRec := hne_s ⟨2, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_2_8 : trieCountSlot ≠ sTag := hne_s ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_2_9 : trieCountSlot ≠ sA := hne_s ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_2_10 : trieCountSlot ≠ sB := hne_s ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_2_11 : trieCountSlot ≠ sInnerIdx := hne_s ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_2_12 : trieCountSlot ≠ sTmp1 := hne_s ⟨2, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_2_13 : trieCountSlot ≠ sTmp2 := hne_s ⟨2, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_3_0 : lenSlot ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_6 : lenSlot ≠ sIdx := hne_s ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_3_7 : lenSlot ≠ sRec := hne_s ⟨3, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_3_8 : lenSlot ≠ sTag := hne_s ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_3_9 : lenSlot ≠ sA := hne_s ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_3_10 : lenSlot ≠ sB := hne_s ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_3_11 : lenSlot ≠ sInnerIdx := hne_s ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_3_12 : lenSlot ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_3_13 : lenSlot ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_4_0 : sConst1 ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_6 : sConst1 ≠ sIdx := hne_s ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_4_7 : sConst1 ≠ sRec := hne_s ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_4_8 : sConst1 ≠ sTag := hne_s ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_4_9 : sConst1 ≠ sA := hne_s ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_4_10 : sConst1 ≠ sB := hne_s ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_4_11 : sConst1 ≠ sInnerIdx := hne_s ⟨4, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_4_12 : sConst1 ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_4_13 : sConst1 ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_5_0 : sConst3 ≠ ptrSlot := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_6 : sConst3 ≠ sIdx := hne_s ⟨5, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_5_7 : sConst3 ≠ sRec := hne_s ⟨5, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_5_8 : sConst3 ≠ sTag := hne_s ⟨5, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_5_9 : sConst3 ≠ sA := hne_s ⟨5, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_5_10 : sConst3 ≠ sB := hne_s ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_5_11 : sConst3 ≠ sInnerIdx := hne_s ⟨5, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_5_12 : sConst3 ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_5_13 : sConst3 ≠ sTmp2 := hne_s ⟨5, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_6_0 : sIdx ≠ ptrSlot := hne_s ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_6_7 : sIdx ≠ sRec := hne_s ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_6_8 : sIdx ≠ sTag := hne_s ⟨6, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_6_9 : sIdx ≠ sA := hne_s ⟨6, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_6_10 : sIdx ≠ sB := hne_s ⟨6, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_6_11 : sIdx ≠ sInnerIdx := hne_s ⟨6, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_6_12 : sIdx ≠ sTmp1 := hne_s ⟨6, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_6_13 : sIdx ≠ sTmp2 := hne_s ⟨6, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_7_8 : sRec ≠ sTag := hne_s ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_8_9 : sTag ≠ sA := hne_s ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_8_10 : sTag ≠ sB := hne_s ⟨8, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_8_12 : sTag ≠ sTmp1 := hne_s ⟨8, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_9_0 : sA ≠ ptrSlot := hne_s ⟨9, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_9_10 : sA ≠ sB := hne_s ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_9_12 : sA ≠ sTmp1 := hne_s ⟨9, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_10_0 : sB ≠ ptrSlot := hne_s ⟨10, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_10_11 : sB ≠ sInnerIdx := hne_s ⟨10, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_10_12 : sB ≠ sTmp1 := hne_s ⟨10, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_10_13 : sB ≠ sTmp2 := hne_s ⟨10, by decide⟩ ⟨13, by decide⟩ (by decide)
  have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h3_lt : 3 < 2 ^ w := by
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let ptr0 := wm ptrSlot
  have hLoop : ∀ (nRem i0 : ℕ) (wmL : ℕ → ℕ) (remL : ℕ),
      i0 ≤ nNodes → nRem = nNodes - i0 →
      wmL sIdx = i0 → wmL ptrSlot = ptr0 + i0 * (2 * l + 2) →
      wmL trieStart = ts0 → wmL trieCountSlot = nNodes → wmL lenSlot = l →
      wmL sConst1 = 1 → wmL sConst3 = 3 →
      (∀ (i : Fin nNodes), wmL (ts0 + 3 * i.val) = (nodes i).1 ∧
        wmL (ts0 + 3 * i.val + 1) = (nodes i).2.1 ∧
        wmL (ts0 + 3 * i.val + 2) = (nodes i).2.2) →
      40 + (100 * w + 700 * l + 800) * nRem ≤ remL →
      ∃ wmL' remL',
        evalMemStmt w R A u Dc
          (.whileLt sIdx trieCountSlot
            (mSeqList
              [ .binOp .mul sTmp1 sIdx sConst3, .binOp .add sRec trieStart sTmp1,
                .loadInd sTag sRec, .binOp .add sTmp1 sRec sConst1, .loadInd sA sTmp1,
                .binOp .add sTmp1 sTmp1 sConst1, .loadInd sB sTmp1,
                .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
                .ifZero sTag
                  (mSeqList
                    [ .setConst sTmp1 0, .storeInd ptrSlot sTmp1,
                      .binOp .add ptrSlot ptrSlot sConst1,
                      mEmitBitsBE ptrSlot sA lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                      mEmitRepBit ptrSlot lenSlot sConst1 sInnerIdx sTmp1 0 ])
                  (mSeqList
                    [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
                      mEmitBitsBE ptrSlot sA lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                      mEmitBitsBE ptrSlot sB lenSlot sConst1 sInnerIdx sTmp1 sTmp2 ]),
                .binOp .add sIdx sIdx sConst1 ]))
          wmL om remL = some (wmL', om, remL') ∧
        remL - (40 + (100 * w + 700 * l + 800) * nRem) ≤ remL' ∧
        MemBufExt ptrSlot [sIdx, sRec, sTag, sA, sB, sInnerIdx, sTmp1, sTmp2]
          (((List.finRange nNodes).drop i0).flatMap (fun i =>
            memTrieNodeBits l (nodes i).1 (nodes i).2.1 (nodes i).2.2)) wmL wmL' := by
    intro nRem
    induction nRem with
    | zero =>
      intro i0 wmL remL hi0 hn wmi wmp _ wmc _ _ _ _ hrl
      have hin : i0 = nNodes := by omega
      rw [evalMemStmt, dif_neg (by omega), if_neg (by rw [wmi, wmc, hin]; omega)]
      have hdrop : (List.finRange nNodes).drop i0 = [] :=
        List.drop_of_length_le (by simp [hin])
      refine ⟨wmL, remL - 36, rfl, by omega, ?_, ?_, ?_⟩
      · simp [hdrop]
      · intro k hk; simp [hdrop] at hk
      · intro a _ _ _; rfl
    | succ d ih =>
      intro i0 wmL remL hi0 hn wmi wmp wmts wmc wml wm1 wm3_init hmemL hrl
      have hin : i0 < nNodes := by omega
      let cur := nodes ⟨i0, hin⟩
      have hmem_cur := hmemL ⟨i0, hin⟩
      have hne_addr : ∀ x ∈ [ptrSlot, trieStart, trieCountSlot, lenSlot, sConst1, sConst3, sIdx,
          sRec, sTag, sA, sB, sInnerIdx, sTmp1, sTmp2], ∀ a, ptr0 ≤ a → a ≠ x :=
        fun x hx a _ => by have := hslots_lt x hx; omega
      have hptr_ge : ptr0 ≤ wmL ptrSlot := by rw [wmp]; omega
      have hstep_cost : (100 * w + 700 * l + 800) * (d + 1) =
          (100 * w + 700 * l + 800) + (100 * w + 700 * l + 800) * d := by ring
      rw [hstep_cost] at hrl
      have hi0_lt : i0 < 2 ^ w := by
        have : i0 < 3 * nNodes + 1 := by omega
        omega
      have h3i_lt : 3 * i0 < 2 ^ w := by omega
      have hmCost : 66 * w + 72 ≤ remL - 36 := by omega
      have hev1 : evalMemStmt w R A u Dc (.binOp .mul sTmp1 sIdx sConst3) wmL om (remL - 36) =
          some (Function.update wmL sTmp1 (i0 * 3), om, remL - 36 - (66 * w + 72)) := by
        simp only [evalMemStmt, if_neg (show ¬ remL - 36 < 66 * w + 72 by omega),
          wmi, wm3_init, evalMemBinOp,
          if_pos (⟨by omega, by
            have : 2 ^ 2 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega⟩ : i0 * 3 < 2 ^ w ∧ 3 < 2 ^ (w - 1))]
      set wm1' := Function.update wmL sTmp1 (i0 * 3)
      set rem1 := remL - 36 - (66 * w + 72)
      have hev2 : evalMemStmt w R A u Dc (.binOp .add sRec trieStart sTmp1) wm1' om rem1 =
          some (Function.update wm1' sRec (ts0 + 3 * i0), om, rem1 - 42) := by
        have hts : wm1' trieStart = ts0 := by
          dsimp only [wm1']
          rw [Function.update_of_ne (hne_1_12), wmts]
        have ht1 : wm1' sTmp1 = i0 * 3 := by simp [wm1']
        simp only [evalMemStmt, if_neg (show ¬ rem1 < 42 by omega), hts, ht1,
          evalMemBinOp_add_eq (by omega : ts0 + i0 * 3 < 2 ^ w),
          show ts0 + i0 * 3 = ts0 + 3 * i0 by ring]
      set wm2 := Function.update wm1' sRec (ts0 + 3 * i0)
      set rem2 := rem1 - 42
      have hwm2_ts0 : wm2 (ts0 + 3 * i0) = cur.1 := by
        have hne1 : ts0 + 3 * i0 ≠ sRec := fun h =>
          (hts_lt_slots (3 * i0) (by omega)).1 (by simp [h])
        have hne2 : ts0 + 3 * i0 ≠ sTmp1 := fun h =>
          (hts_lt_slots (3 * i0) (by omega)).1 (by simp [h])
        dsimp only [wm2, wm1']
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2, hmem_cur.1]
      have hwm2_rec : wm2 sRec = ts0 + 3 * i0 := by simp [wm2]
      have hev3 : evalMemStmt w R A u Dc (.loadInd sTag sRec) wm2 om rem2 =
          some (Function.update wm2 sTag cur.1, om, rem2 - 30) := by
        simp [evalMemStmt, show ¬ rem2 < 30 by omega, hwm2_rec, hwm2_ts0]
      set wm3 := Function.update wm2 sTag cur.1
      set rem3 := rem2 - 30
      have hwm3_rec : wm3 sRec = ts0 + 3 * i0 := by
        dsimp only [wm3]
        rw [Function.update_of_ne hne_7_8, hwm2_rec]
      have hwm3_1 : wm3 sConst1 = 1 := by
        dsimp only [wm3, wm2, wm1']
        rw [Function.update_of_ne (hne_4_8),
          Function.update_of_ne (hne_4_7),
          Function.update_of_ne (hne_4_12), wm1]
      have hev4 : evalMemStmt w R A u Dc (.binOp .add sTmp1 sRec sConst1) wm3 om rem3 =
          some (Function.update wm3 sTmp1 (ts0 + 3 * i0 + 1), om, rem3 - 42) := by
        simp only [evalMemStmt, if_neg (show ¬ rem3 < 42 by omega), hwm3_rec, hwm3_1,
          evalMemBinOp_add_eq (by omega : ts0 + 3 * i0 + 1 < 2 ^ w)]
      set wm4 := Function.update wm3 sTmp1 (ts0 + 3 * i0 + 1)
      set rem4 := rem3 - 42
      have hwm4_ts1 : wm4 (ts0 + 3 * i0 + 1) = cur.2.1 := by
        have h1 : ts0 + 3 * i0 + 1 ≠ sTmp1 := fun h =>
          (hts_lt_slots (3 * i0 + 1) (by omega)).1 (by rw [← Nat.add_assoc, h]; simp)
        have h2 : ts0 + 3 * i0 + 1 ≠ sTag := fun h =>
          (hts_lt_slots (3 * i0 + 1) (by omega)).1 (by rw [← Nat.add_assoc, h]; simp)
        have h3 : ts0 + 3 * i0 + 1 ≠ sRec := fun h =>
          (hts_lt_slots (3 * i0 + 1) (by omega)).1 (by rw [← Nat.add_assoc, h]; simp)
        dsimp only [wm4, wm3, wm2, wm1']
        rw [Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3, Function.update_of_ne h1, hmem_cur.2.1]
      have hev5 : evalMemStmt w R A u Dc (.loadInd sA sTmp1) wm4 om rem4 =
          some (Function.update wm4 sA cur.2.1, om, rem4 - 30) := by
        simp [evalMemStmt, show ¬ rem4 < 30 by omega,
          show wm4 sTmp1 = ts0 + 3 * i0 + 1 by simp [wm4], hwm4_ts1]
      set wm5 := Function.update wm4 sA cur.2.1
      set rem5 := rem4 - 30
      have hwm5_t1 : wm5 sTmp1 = ts0 + 3 * i0 + 1 := by
        dsimp only [wm5]
        rw [Function.update_of_ne (hne_9_12).symm]; simp [wm4]
      have hwm5_1 : wm5 sConst1 = 1 := by
        dsimp only [wm5, wm4]
        rw [Function.update_of_ne (hne_4_9),
          Function.update_of_ne (hne_4_12), hwm3_1]
      have hev6 : evalMemStmt w R A u Dc (.binOp .add sTmp1 sTmp1 sConst1) wm5 om rem5 =
          some (Function.update wm5 sTmp1 (ts0 + 3 * i0 + 2), om, rem5 - 42) := by
        simp only [evalMemStmt, if_neg (show ¬ rem5 < 42 by omega), hwm5_t1, hwm5_1,
          evalMemBinOp_add_eq (by omega : ts0 + 3 * i0 + 1 + 1 < 2 ^ w),
          show ts0 + 3 * i0 + 1 + 1 = ts0 + 3 * i0 + 2 by ring]
      set wm6 := Function.update wm5 sTmp1 (ts0 + 3 * i0 + 2)
      set rem6 := rem5 - 42
      have hwm6_ts2 : wm6 (ts0 + 3 * i0 + 2) = cur.2.2 := by
        have h1 : ts0 + 3 * i0 + 2 ≠ sTmp1 := fun h =>
          (hts_lt_slots (3 * i0 + 2) (by omega)).1 (by rw [← Nat.add_assoc, h]; simp)
        have h2 : ts0 + 3 * i0 + 2 ≠ sA := fun h =>
          (hts_lt_slots (3 * i0 + 2) (by omega)).1 (by rw [← Nat.add_assoc, h]; simp)
        have h3 : ts0 + 3 * i0 + 2 ≠ sTag := fun h =>
          (hts_lt_slots (3 * i0 + 2) (by omega)).1 (by rw [← Nat.add_assoc, h]; simp)
        have h4 : ts0 + 3 * i0 + 2 ≠ sRec := fun h =>
          (hts_lt_slots (3 * i0 + 2) (by omega)).1 (by rw [← Nat.add_assoc, h]; simp)
        dsimp only [wm6, wm5, wm4, wm3, wm2, wm1']
        rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h1,
          Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h1,
          hmem_cur.2.2]
      have hev7 : evalMemStmt w R A u Dc (.loadInd sB sTmp1) wm6 om rem6 =
          some (Function.update wm6 sB cur.2.2, om, rem6 - 30) := by
        simp [evalMemStmt, show ¬ rem6 < 30 by omega,
          show wm6 sTmp1 = ts0 + 3 * i0 + 2 by simp [wm6], hwm6_ts2]
      set wm7 := Function.update wm6 sB cur.2.2
      set rem7 := rem6 - 30
      let pCur := ptr0 + i0 * (2 * l + 2)
      have hpCur_bd : pCur + (2 * l + 2) < 2 ^ w := by
        dsimp only [pCur]
        have : (i0 + 1) * (2 * l + 2) ≤ nNodes * (2 * l + 2) := Nat.mul_le_mul_right _ hin
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have hwm7_p : wm7 ptrSlot = pCur := by
        dsimp only [pCur]
        simp [wm7, wm6, wm5, wm4, wm3, wm2, wm1',
          Function.update_of_ne (hne_0_10),
          Function.update_of_ne (hne_0_12),
          Function.update_of_ne (hne_0_9),
          Function.update_of_ne (hne_0_8),
          Function.update_of_ne (hne_0_7), wmp]
      have hwm7_1 : wm7 sConst1 = 1 := by
        dsimp only [wm7, wm6]
        rw [Function.update_of_ne (hne_4_10),
          Function.update_of_ne (hne_4_12), hwm5_1]
      have hev8 : evalMemStmt w R A u Dc (.storeInd ptrSlot sConst1) wm7 om rem7 =
          some (Function.update wm7 pCur 1, om, rem7 - 30) := by
        simp [evalMemStmt, show ¬ rem7 < 30 by omega, hwm7_p, hwm7_1]
      set wm8 := Function.update wm7 pCur 1
      set rem8 := rem7 - 30
      have hwm8_p : wm8 ptrSlot = pCur := by
        dsimp only [wm8]
        rw [Function.update_of_ne
          (hne_addr ptrSlot (by simp) pCur (by dsimp only [pCur]; omega)).symm, hwm7_p]
      have hwm8_1 : wm8 sConst1 = 1 := by
        dsimp only [wm8]
        rw [Function.update_of_ne
          (hne_addr sConst1 (by simp) pCur (by dsimp only [pCur]; omega)).symm, hwm7_1]
      have hev9 : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wm8 om rem8 =
          some (Function.update wm8 ptrSlot (pCur + 1), om, rem8 - 42) := by
        simp only [evalMemStmt, if_neg (show ¬ rem8 < 42 by omega), hwm8_p, hwm8_1,
          evalMemBinOp_add_eq (by omega : pCur + 1 < 2 ^ w)]
      set wm9 := Function.update wm8 ptrSlot (pCur + 1)
      set rem9 := rem8 - 42
      have hwm9_p : wm9 ptrSlot = pCur + 1 := by simp [wm9]
      have hwm9_tag : wm9 sTag = cur.1 := by
        simp [wm9, wm8, wm7, wm6, wm5, wm4, wm3,
          Function.update_of_ne (hne_0_8).symm,
          Function.update_of_ne
            (hne_addr sTag (by simp) pCur (by dsimp only [pCur]; omega)).symm,
          Function.update_of_ne (hne_8_10),
          Function.update_of_ne (hne_8_12),
          Function.update_of_ne (hne_8_9)]
      have hwm9_a : wm9 sA = cur.2.1 := by
        simp [wm9, wm8, wm7, wm6, wm5,
          Function.update_of_ne (hne_0_9).symm,
          Function.update_of_ne
            (hne_addr sA (by simp) pCur (by dsimp only [pCur]; omega)).symm,
          Function.update_of_ne (hne_9_10),
          Function.update_of_ne (hne_9_12)]
      have hwm9_b : wm9 sB = cur.2.2 := by
        simp [wm9, wm8, wm7,
          Function.update_of_ne (hne_0_10).symm,
          Function.update_of_ne
            (hne_addr sB (by simp) pCur (by dsimp only [pCur]; omega)).symm]
      have hwm9_l : wm9 lenSlot = l := by
        simp [wm9, wm8, wm7, wm6, wm5, wm4, wm3, wm2, wm1',
          Function.update_of_ne (hne_0_3).symm,
          Function.update_of_ne
            (hne_addr lenSlot (by simp) pCur (by dsimp only [pCur]; omega)).symm,
          Function.update_of_ne (hne_3_10),
          Function.update_of_ne (hne_3_12),
          Function.update_of_ne (hne_3_9),
          Function.update_of_ne (hne_3_8),
          Function.update_of_ne (hne_3_7), wml]
      have hwm9_1 : wm9 sConst1 = 1 := by
        dsimp only [wm9]
        rw [Function.update_of_ne (hne_0_4).symm, hwm8_1]
      have hExt9 : MemBufExt ptrSlot [sRec, sTag, sA, sB, sTmp1] [true] wmL wm9 := by
        refine ⟨by simp [wm9, wmp, pCur], fun k hk => ?_, fun a ha hsc har => ?_⟩
        · have hk0 : k = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at hk; exact hk
          subst hk0; rw [wmp]
          simp [pCur, wm9, wm8, Function.update_of_ne
            (hne_addr ptrSlot (by simp) pCur (by dsimp only [pCur]; omega))]
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hsc
          have hne_pc : a ≠ pCur := fun h => by
            apply har; rw [h, wmp]; simp only [List.length_singleton]; omega
          simp [wm9, wm8, wm7, wm6, wm5, wm4, wm3, wm2, wm1', Function.update_of_ne ha,
            Function.update_of_ne hne_pc, Function.update_of_ne hsc.2.2.2.1,
            Function.update_of_ne hsc.2.2.2.2, Function.update_of_ne hsc.2.2.1,
            Function.update_of_ne hsc.2.1, Function.update_of_ne hsc.1]
      have hrem9_ge : remL - (410 + 66 * w) ≤ rem9 := by
        dsimp only [rem9, rem8, rem7, rem6, rem5, rem4, rem3, rem2, rem1]
        omega
      have hDisjIf :
          [ptrSlot, lenSlot, sConst1, sTag, sA, sB, sInnerIdx, sTmp1, sTmp2].Nodup :=
        nodup_get_fin hDisj 14 rfl [0, 3, 4, 8, 9, 10, 11, 12, 13] (by decide)
      have hif := evalMemStmt_mEmitTrie_if (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
        ptrSlot lenSlot sConst1 sTag sA sB sInnerIdx sTmp1 sTmp2 hDisjIf hw wm9 om pCur
        cur.1 cur.2.1 cur.2.2 l hl_w (hnodes_w ⟨i0, hin⟩).1 (hnodes_w ⟨i0, hin⟩).2
        hwm9_p hwm9_tag hwm9_a hwm9_b hwm9_l hwm9_1
        (fun x hx => by
          have := hslots_lt x (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          dsimp only [pCur]; omega)
        hpCur_bd rem9 (by omega)
      rcases hif with ⟨wm10, rem10, hev10, hrem10, hExt10⟩
      have hExt_node := memBufExt_trans (sc := [sRec, sTag, sA, sB, sInnerIdx, sTmp1, sTmp2])
        hExt9 hExt10
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp)
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> simp)
        (fun y hy => by
          rw [wmp]
          have := hslots_lt y (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl <;> simp)
          omega)
        (by rw [wmp]; have := hslots_lt ptrSlot (by simp); omega)
      have hbits_len : ([true] ++ (memTrieNodeBits l cur.1 cur.2.1 cur.2.2).drop 1).length =
          2 * l + 2 := by
        rw [List.length_append, List.length_singleton, List.length_drop, memTrieNodeBits_length]
        omega
      have hwm10_i : wm10 sIdx = i0 := by
        rw [hExt_node.2.2 _ (hne_6_0) (by simp [hne_6_7,
          hne_6_8, hne_6_9, hne_6_10,
          hne_6_11, hne_6_12, hne_6_13])
          (by rw [wmp]; intro h; have := hslots_lt sIdx (by simp); omega), wmi]
      have hwm10_1 : wm10 sConst1 = 1 := by
        rw [hExt_node.2.2 _ (hne_4_0) (by simp [hne_4_7,
          hne_4_8, hne_4_9, hne_4_10,
          hne_4_11, hne_4_12, hne_4_13])
          (by rw [wmp]; intro h; have := hslots_lt sConst1 (by simp); omega), wm1]
      have hev11 : evalMemStmt w R A u Dc (.binOp .add sIdx sIdx sConst1) wm10 om rem10 =
          some (Function.update wm10 sIdx (i0 + 1), om, rem10 - 42) := by
        simp only [evalMemStmt, if_neg (show ¬ rem10 < 42 by omega), hwm10_i, hwm10_1,
          evalMemBinOp_add_eq (by omega : i0 + 1 < 2 ^ w)]
      set wm11 := Function.update wm10 sIdx (i0 + 1)
      set rem11 := rem10 - 42
      have hExt11 : MemBufExt ptrSlot [sRec, sTag, sA, sB, sIdx, sInnerIdx, sTmp1, sTmp2]
          (memTrieNodeBits l cur.1 cur.2.1 cur.2.2) wmL wm11 := by
        have hnode_eq : [true] ++ (memTrieNodeBits l cur.1 cur.2.1 cur.2.2).drop 1 =
            memTrieNodeBits l cur.1 cur.2.1 cur.2.2 := by
          unfold memTrieNodeBits; split_ifs <;> rfl
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [wm11]
          rw [Function.update_of_ne (hne_0_6), hExt_node.1, hbits_len, wmp,
            memTrieNodeBits_length]
        · intro k hk
          have hne_pk : wmL ptrSlot + k ≠ sIdx := by
            rw [wmp]; intro h; have := hslots_lt sIdx (by simp); omega
          dsimp only [wm11]
          rw [Function.update_of_ne hne_pk,
            hExt_node.2.1 k (by rw [hbits_len]; rw [memTrieNodeBits_length] at hk; exact hk)]
          simp only [hnode_eq]
        · intro a ha hsc har
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hsc
          dsimp only [wm11]
          rw [Function.update_of_ne hsc.2.2.2.2.1]
          apply hExt_node.2.2 a ha (by simp [hsc])
          intro ⟨h1_, h2_⟩; apply har
          rw [hbits_len] at h2_
          exact ⟨h1_, by rw [memTrieNodeBits_length]; omega⟩
      have hbody : evalMemStmt w R A u Dc
          (mSeqList
            [ .binOp .mul sTmp1 sIdx sConst3, .binOp .add sRec trieStart sTmp1,
              .loadInd sTag sRec, .binOp .add sTmp1 sRec sConst1, .loadInd sA sTmp1,
              .binOp .add sTmp1 sTmp1 sConst1, .loadInd sB sTmp1,
              .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
              .ifZero sTag
                (mSeqList
                  [ .setConst sTmp1 0, .storeInd ptrSlot sTmp1,
                    .binOp .add ptrSlot ptrSlot sConst1,
                    mEmitBitsBE ptrSlot sA lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                    mEmitRepBit ptrSlot lenSlot sConst1 sInnerIdx sTmp1 0 ])
                (mSeqList
                  [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
                    mEmitBitsBE ptrSlot sA lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                    mEmitBitsBE ptrSlot sB lenSlot sConst1 sInnerIdx sTmp1 sTmp2 ]),
              .binOp .add sIdx sIdx sConst1 ])
          wmL om (remL - 36) = some (wm11, om, rem11) := by
        dsimp only [mSeqList] at hev10 ⊢
        rw [evalMemStmt_seq_of_eq hev1 (Nat.sub_le _ _),
          evalMemStmt_seq_of_eq hev2 (Nat.sub_le _ _),
          evalMemStmt_seq_of_eq hev3 (Nat.sub_le _ _),
          evalMemStmt_seq_of_eq hev4 (Nat.sub_le _ _),
          evalMemStmt_seq_of_eq hev5 (Nat.sub_le _ _),
          evalMemStmt_seq_of_eq hev6 (Nat.sub_le _ _),
          evalMemStmt_seq_of_eq hev7 (Nat.sub_le _ _),
          evalMemStmt_seq_of_eq hev8 (Nat.sub_le _ _),
          evalMemStmt_seq_of_eq hev9 (Nat.sub_le _ _),
          evalMemStmt_seq_of_eq hev10 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev10), hev11]
      have hrem11_lb : remL - (410 + 66 * w + (260 + 700 * l) + 42) ≤ rem11 := by
        dsimp only [rem11]; omega
      have hremL_36 : 36 ≤ remL := by
        clear hbody hExt11 hExt_node hExt10 hExt9 hev10 hev11 hev9 hev8 hev7 hev6 hev5
          hev4 hev3 hev2 hev1 hrem9_ge hrem10 hrem11_lb hwm9_p hwm9_tag hwm9_a hwm9_b hwm9_l
          hwm9_1 hwm10_i hwm10_1
        omega
      have hrem11_le : rem11 ≤ remL - 36 := evalMemStmt_rem_le _ _ _ _ _ _ _ hbody
      have hrem11_30 : 30 ≤ rem11 ∧ rem11 < remL := by
        clear hbody hExt11 hExt_node hExt10 hExt9 hev10 hev11 hev9 hev8 hev7 hev6 hev5
          hev4 hev3 hev2 hev1 hrem9_ge hrem10 hwm9_p hwm9_tag hwm9_a hwm9_b hwm9_l hwm9_1
          hwm10_i hwm10_1
        omega
      rw [evalMemStmt, dif_neg (Nat.not_lt.mpr hremL_36),
        if_pos (by rw [wmi, wmc]; exact hin), hbody]
      dsimp only
      rw [dif_neg (by clear hbody hExt11 hExt_node hExt10 hExt9; omega)]
      have hpres : ∀ s ∈ [trieStart, trieCountSlot, lenSlot, sConst1, sConst3], wm11 s = wmL s :=
        fun s hs => hExt11.2.2 s
          (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl <;> [
              exact hne_1_0; exact hne_2_0; exact hne_3_0; exact hne_4_0; exact hne_5_0])
          (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl <;> [
              simp [hne_1_7, hne_1_8, hne_1_9,
                hne_1_10, hne_1_6, hne_1_11,
                hne_1_12, hne_1_13];
              simp [hne_2_7, hne_2_8, hne_2_9,
                hne_2_10, hne_2_6, hne_2_11,
                hne_2_12, hne_2_13];
              simp [hne_3_7, hne_3_8, hne_3_9,
                hne_3_10, hne_3_6, hne_3_11,
                hne_3_12, hne_3_13];
              simp [hne_4_7, hne_4_8, hne_4_9,
                hne_4_10, hne_4_6, hne_4_11,
                hne_4_12, hne_4_13];
              simp [hne_5_7, hne_5_8, hne_5_9,
                hne_5_10, hne_5_6, hne_5_11,
                hne_5_12, hne_5_13]])
          (by rw [wmp]; intro h; have := hslots_lt s (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp); omega)
      have hptr11 : wm11 ptrSlot = ptr0 + (i0 + 1) * (2 * l + 2) := by
        rw [hExt11.1, wmp, memTrieNodeBits_length, Nat.add_assoc, ← Nat.succ_mul]
      obtain ⟨wmL', remL', hevRec, hremRec, hExtRec⟩ :=
        ih (i0 + 1) wm11 (rem11 - 30) (by omega) (by omega)
          (by simp [wm11]) hptr11
          (by rw [hpres trieStart (by simp), wmts])
          (by rw [hpres trieCountSlot (by simp), wmc])
          (by rw [hpres lenSlot (by simp), wml])
          (by rw [hpres sConst1 (by simp), wm1])
          (by rw [hpres sConst3 (by simp), wm3_init])
          (fun j => by
            have hmemj := hmemL j
            have hi0_mul : i0 * (2 * l + 2) + (2 * l + 2) ≤ nNodes * (2 * l + 2) := by
              rw [← Nat.succ_mul]
              exact Nat.mul_le_mul_right (2 * l + 2) hin
            have hj0s := hts_lt_slots (3 * j.val) (by omega)
            have hj1s := hts_lt_slots (3 * j.val + 1) (by omega)
            rw [← Nat.add_assoc] at hj1s
            have hj2s := hts_lt_slots (3 * j.val + 2) (by omega)
            rw [← Nat.add_assoc] at hj2s
            have hj0 : ts0 + 3 * j.val ≠ ptrSlot := fun h => hj0s.1 (h ▸ by simp)
            have hj1 : ts0 + 3 * j.val + 1 ≠ ptrSlot := fun h => hj1s.1 (h ▸ by simp)
            have hj2 : ts0 + 3 * j.val + 2 ≠ ptrSlot := fun h => hj2s.1 (h ▸ by simp)
            have hslot_bd : ∀ a, wmL ptrSlot ≤ a ∧ a < wmL ptrSlot + (2 * l + 2) →
                ptr0 ≤ a ∧ a < ptr0 + (nNodes * (2 * l + 2) + 1) := fun a ha =>
              ⟨le_trans (Nat.le_add_right _ _) (wmp ▸ ha.1),
                Nat.lt_of_lt_of_le (wmp ▸ ha.2)
                  (by rw [Nat.add_assoc]
                      exact Nat.le_succ_of_le (Nat.add_le_add_left hi0_mul ptr0))⟩
            refine ⟨?_, ?_, ?_⟩
            · rw [hExt11.2.2 _ hj0 (by
                intro h; apply hj0s.1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
                (by rw [wmp, memTrieNodeBits_length]
                    exact fun h => hj0s.2 (hslot_bd _ ⟨wmp ▸ h.1, wmp ▸ h.2⟩)), hmemj.1]
            · rw [hExt11.2.2 _ hj1 (by
                intro h; apply hj1s.1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
                (by rw [wmp, memTrieNodeBits_length]
                    exact fun h => hj1s.2 (hslot_bd _ ⟨wmp ▸ h.1, wmp ▸ h.2⟩)), hmemj.2.1]
            · rw [hExt11.2.2 _ hj2 (by
                intro h; apply hj2s.1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
                (by rw [wmp, memTrieNodeBits_length]
                    exact fun h => hj2s.2 (hslot_bd _ ⟨wmp ▸ h.1, wmp ▸ h.2⟩)), hmemj.2.2])
          (by
            clear hbody hExt11 hExt_node hExt10 hExt9 hev10 hev11 hpres
              hrem9_ge hrem10 hrem11_le hrem11_30 hptr11; omega)
      have hrem_trie : remL - (40 + (100 * w + 700 * l + 800) * (d + 1)) ≤ remL' := by
        rw [hstep_cost,
          show 40 + (100 * w + 700 * l + 800 + (100 * w + 700 * l + 800) * d) =
            (100 * w + 700 * l + 800) + (40 + (100 * w + 700 * l + 800) * d) by omega,
          ← Nat.sub_sub]
        have hstep11 := trie_step_rem_le w l remL rem11 hrem11_lb
        exact le_trans (Nat.sub_le_sub_right hstep11 _) hremRec
      refine ⟨wmL', remL', hevRec, hrem_trie, ?_⟩
      have hExtComb := memBufExt_trans
        (sc := [sIdx, sRec, sTag, sA, sB, sInnerIdx, sTmp1, sTmp2]) hExt11 hExtRec
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (fun _ hx => hx)
        (fun y hy => by
          rw [wmp]
          have := hslots_lt y (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          omega)
        (by rw [wmp]; have := hslots_lt ptrSlot (by simp); omega)
      have hdrop_eq : (List.finRange nNodes).drop i0 =
          ⟨i0, hin⟩ :: (List.finRange nNodes).drop (i0 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hin])]
        simp
      rw [hdrop_eq]
      simpa only [List.flatMap_cons, cur] using hExtComb
  have hev_i : evalMemStmt w R A u Dc (.setConst sIdx 0) wm om rem =
      some (Function.update wm sIdx 0, om, rem - 18) := by
    simp [evalMemStmt, show ¬ rem < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm0 := Function.update wm sIdx 0
  have hExt0 : MemBufExt ptrSlot [sIdx] [] wm wm0 :=
    ⟨by simp [wm0, Function.update_of_ne (hne_0_6)],
      fun k hk => by simp at hk,
      fun a _ hsc _ => by
        simp only [List.mem_singleton] at hsc; dsimp only [wm0]
        exact Function.update_of_ne hsc _ _⟩
  obtain ⟨wm1, rem1, hevL, hremL, hExtL⟩ :=
    hLoop nNodes 0 wm0 (rem - 18) (Nat.zero_le _) (Nat.sub_zero nNodes).symm
      (by simp [wm0])
      (by simp [wm0, Function.update_of_ne (hne_0_6), ptr0])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_1_6), hS_ts])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_2_6), hS_nc])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_3_6), hS_l])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_4_6), hS_1])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_5_6), hS_3])
      (fun j => by
        have h0 := hnodes_mem j
        have j0 : ts0 + 3 * j.val ≠ sIdx := fun h =>
          (hts_lt_slots (3 * j.val) (by omega)).1 (by rw [h]; simp)
        have j1 : ts0 + 3 * j.val + 1 ≠ sIdx := fun h => by
          have hs := (hts_lt_slots (3 * j.val + 1) (by omega)).1
          rw [show ts0 + (3 * j.val + 1) = ts0 + 3 * j.val + 1 by omega, h] at hs
          exact hs (by simp)
        have j2 : ts0 + 3 * j.val + 2 ≠ sIdx := fun h => by
          have hs := (hts_lt_slots (3 * j.val + 2) (by omega)).1
          rw [show ts0 + (3 * j.val + 2) = ts0 + 3 * j.val + 2 by omega, h] at hs
          exact hs (by simp)
        exact ⟨by dsimp only [wm0]; rw [Function.update_of_ne j0, h0.1],
          by dsimp only [wm0]; rw [Function.update_of_ne j1, h0.2.1],
          by dsimp only [wm0]; rw [Function.update_of_ne j2, h0.2.2]⟩)
      (by omega)
  have h1p : wm1 ptrSlot = ptr0 + nNodes * (2 * l + 2) := by
    rw [hExtL.1, hExt0.1, List.length_flatMap]
    simp [ptr0, memTrieNodeBits_length]
  have hflat_len : ((List.finRange nNodes).flatMap (fun i =>
      memTrieNodeBits l (nodes i).1 (nodes i).2.1 (nodes i).2.2)).length =
      nNodes * (2 * l + 2) := by
    simp [memTrieNodeBits_length]
  have hev_z : evalMemStmt w R A u Dc (.setConst sTmp1 0) wm1 om rem1 =
      some (Function.update wm1 sTmp1 0, om, rem1 - 18) := by
    simp [evalMemStmt, show ¬ rem1 < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm2 := Function.update wm1 sTmp1 0
  have hev_sz : evalMemStmt w R A u Dc (.storeInd ptrSlot sTmp1) wm2 om (rem1 - 18) =
      some (Function.update wm2 (ptr0 + nNodes * (2 * l + 2)) 0, om, rem1 - 18 - 30) := by
    have h2p : wm2 ptrSlot = ptr0 + nNodes * (2 * l + 2) := by
      dsimp only [wm2]
      rw [Function.update_of_ne (hne_0_12), h1p]
    simp [evalMemStmt, show ¬ rem1 - 18 < 30 by omega, h2p, wm2]
  set wm3 := Function.update wm2 (ptr0 + nNodes * (2 * l + 2)) 0
  have h3p : wm3 ptrSlot = ptr0 + nNodes * (2 * l + 2) := by
    dsimp only [wm3, wm2]
    rw [Function.update_of_ne (by have := hslots_lt ptrSlot (by simp); omega),
      Function.update_of_ne (hne_0_12), h1p]
  have hExt0L := memBufExt_trans hExt0 hExtL
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp) (fun x hx => hx)
    (fun y hy => by
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by exact hslots_lt ptrSlot (by simp))
  have h3_1 : wm3 sConst1 = 1 := by
    dsimp only [wm3, wm2]
    rw [Function.update_of_ne (by have := hslots_lt sConst1 (by simp); omega),
      Function.update_of_ne (hne_4_12),
      hExt0L.2.2 _ (hne_4_0) (by simp [hne_4_6,
        hne_4_7, hne_4_8, hne_4_9,
        hne_4_10, hne_4_11, hne_4_12,
        hne_4_13])
        (by intro h; have := hslots_lt sConst1 (by simp); omega), hS_1]
  have hev_inc : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wm3 om
      (rem1 - 18 - 30) =
      some (Function.update wm3 ptrSlot (ptr0 + nNodes * (2 * l + 2) + 1), om,
        rem1 - 18 - 30 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem1 - 18 - 30 < 42 by omega), h3p, h3_1,
      evalMemBinOp_add_eq (by omega : ptr0 + nNodes * (2 * l + 2) + 1 < 2 ^ w)]
  set wm4 := Function.update wm3 ptrSlot (ptr0 + nNodes * (2 * l + 2) + 1)
  have hExtEnd : MemBufExt ptrSlot [sTmp1] [false] wm1 wm4 := by
    refine ⟨by simp [wm4, h1p, Nat.add_assoc], fun k hk => ?_, fun a ha hsc har => ?_⟩
    · have hk0 : k = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at hk; exact hk
      subst hk0; rw [h1p, Nat.add_zero]
      dsimp only [wm4, wm3]
      rw [Function.update_of_ne (by have := hslots_lt ptrSlot (by simp); omega),
        Function.update_self]
      rfl
    · simp only [List.mem_singleton] at hsc
      have hne_end : a ≠ ptr0 + nNodes * (2 * l + 2) := fun h => by
        apply har; rw [h, h1p]; exact ⟨le_rfl, by simp⟩
      simp [wm4, wm3, wm2, Function.update_of_ne ha, Function.update_of_ne hne_end,
        Function.update_of_ne hsc]
  have hExtAll := memBufExt_trans hExt0L hExtEnd
    (fun x hx => hx) (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp)
    (fun x hx => by
      simp only [List.mem_singleton] at hx; rw [hx]
      exact hslots_lt sTmp1 (by simp))
    (by exact hslots_lt ptrSlot (by simp))
  refine ⟨wm4, rem1 - 18 - 30 - 42, ?_, by omega, ?_⟩
  · dsimp only [mEmitTrie, mSeqList] at hevL ⊢
    rw [evalMemStmt_seq_of_eq hev_i (Nat.sub_le _ _),
      evalMemStmt_seq_of_eq hevL (evalMemStmt_rem_le _ _ _ _ _ _ _ hevL),
      evalMemStmt_seq_of_eq hev_z (Nat.sub_le _ _),
      evalMemStmt_seq_of_eq hev_sz (Nat.sub_le _ _), hev_inc]
  · simpa [List.nil_append, List.drop_zero] using hExtAll

/-- Bitstring of one serialized `(off, stride)` arg matching `encodeArg`. -/
def memArgBits (l off str : ℕ) : List Bool :=
  [true] ++ memBitsBE l off ++ memBitsBE l str

private lemma args_rem_le {rem rem1 aCost : ℕ} (h : rem - 18 - (40 + aCost) ≤ rem1) :
    rem - (160 + aCost) ≤ rem1 - 18 - 30 - 42 := by omega

lemma memArgBits_length (l off str : ℕ) :
    (memArgBits l off str).length = 2 * l + 1 := by
  unfold memArgBits memBitsBE; simp; omega

private lemma evalMemStmt_mEmitArgs_step {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot argsStart numArgsSlot lenSlot sConst1 sConst2
      sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, argsStart, numArgsSlot, lenSlot, sConst1, sConst2,
      sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 3 ≤ w) (wmL om : ℕ → ℕ) (as0 nArgs l pCur i0 : ℕ)
    (cur : ℕ × ℕ) (hl_w : l < w) (hin : i0 < nArgs)
    (has_w : as0 + 2 * nArgs < 2 ^ w) (hcur_w : cur.1 < 2 ^ w ∧ cur.2 < 2 ^ w)
    (wmi : wmL sAIdx = i0) (wmp : wmL ptrSlot = pCur)
    (wmas : wmL argsStart = as0) (wml : wmL lenSlot = l)
    (wm1 : wmL sConst1 = 1) (wm2 : wmL sConst2 = 2)
    (hmem_cur : wmL (as0 + 2 * i0) = cur.1 ∧ wmL (as0 + 2 * i0 + 1) = cur.2)
    (hslots_lt : ∀ x ∈ [ptrSlot, argsStart, numArgsSlot, lenSlot, sConst1, sConst2,
      sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2], x < pCur)
    (has_lt_slots : ∀ k < 2 * nArgs,
      as0 + k ∉ [ptrSlot, argsStart, numArgsSlot, lenSlot, sConst1, sConst2,
        sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2] ∧
      ¬ (pCur ≤ as0 + k ∧ as0 + k < pCur + (2 * l + 1)))
    (hpCur_bd : pCur + (2 * l + 1) < 2 ^ w)
    (remL : ℕ) (hrem_step : 36 + (66 * w + 700 * l + 600) ≤ remL) :
    ∃ wm10 rem10,
      evalMemStmt w R A u Dc
        (mSeqList
          [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .mul sTmp1 sAIdx sConst2, .binOp .add sARec argsStart sTmp1,
            .loadInd sOff sARec, .binOp .add sTmp1 sARec sConst1, .loadInd sStr sTmp1,
            mEmitBitsBE ptrSlot sOff lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
            mEmitBitsBE ptrSlot sStr lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
            .binOp .add sAIdx sAIdx sConst1 ])
        wmL om (remL - 36) = some (wm10, om, rem10) ∧
      remL - (100 * w + 700 * l + 660) ≤ rem10 ∧
      wm10 sAIdx = i0 + 1 ∧
      MemBufExt ptrSlot [sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2]
        (memArgBits l cur.1 cur.2) wmL wm10 := by
  have hInj : Function.Injective ([ptrSlot, argsStart, numArgsSlot, lenSlot, sConst1, sConst2,
      sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 13, i ≠ j →
      ([ptrSlot, argsStart, numArgsSlot, lenSlot, sConst1, sConst2,
        sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, argsStart, numArgsSlot, lenSlot, sConst1, sConst2,
        sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2].get j) := fun i j hij => hInj.ne hij
  have hne_0_5 : ptrSlot ≠ sConst2 := hne_s ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_0_6 : ptrSlot ≠ sAIdx := hne_s ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_0_7 : ptrSlot ≠ sARec := hne_s ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_0_8 : ptrSlot ≠ sOff := hne_s ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_0_9 : ptrSlot ≠ sStr := hne_s ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_0_11 : ptrSlot ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_1_0 : argsStart ≠ ptrSlot := hne_s ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_1_11 : argsStart ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_3_0 : lenSlot ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_7 : lenSlot ≠ sARec := hne_s ⟨3, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_3_8 : lenSlot ≠ sOff := hne_s ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_3_9 : lenSlot ≠ sStr := hne_s ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_3_10 : lenSlot ≠ sInnerIdx := hne_s ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_3_11 : lenSlot ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_3_12 : lenSlot ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_4_0 : sConst1 ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_7 : sConst1 ≠ sARec := hne_s ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_4_8 : sConst1 ≠ sOff := hne_s ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_4_9 : sConst1 ≠ sStr := hne_s ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_4_10 : sConst1 ≠ sInnerIdx := hne_s ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_4_11 : sConst1 ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_4_12 : sConst1 ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_6_0 : sAIdx ≠ ptrSlot := hne_s ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_6_7 : sAIdx ≠ sARec := hne_s ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_6_8 : sAIdx ≠ sOff := hne_s ⟨6, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_6_9 : sAIdx ≠ sStr := hne_s ⟨6, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_6_10 : sAIdx ≠ sInnerIdx := hne_s ⟨6, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_6_11 : sAIdx ≠ sTmp1 := hne_s ⟨6, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_6_12 : sAIdx ≠ sTmp2 := hne_s ⟨6, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_7_8 : sARec ≠ sOff := hne_s ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_8_9 : sOff ≠ sStr := hne_s ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_8_11 : sOff ≠ sTmp1 := hne_s ⟨8, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_9_0 : sStr ≠ ptrSlot := hne_s ⟨9, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_9_10 : sStr ≠ sInnerIdx := hne_s ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_9_11 : sStr ≠ sTmp1 := hne_s ⟨9, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_9_12 : sStr ≠ sTmp2 := hne_s ⟨9, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hev1 : evalMemStmt w R A u Dc (.storeInd ptrSlot sConst1) wmL om (remL - 36) =
      some (Function.update wmL pCur 1, om, remL - 36 - 30) := by
    simp [evalMemStmt, show ¬ remL - 36 < 30 by omega, wmp, wm1]
  set wm1' := Function.update wmL pCur 1
  set rem1 := remL - 36 - 30
  have hne_pc : ∀ x ∈ [ptrSlot, argsStart, numArgsSlot, lenSlot, sConst1, sConst2,
      sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2], pCur ≠ x :=
    fun x hx => by have := hslots_lt x hx; omega
  have h1p : wm1' ptrSlot = pCur := by
    dsimp only [wm1']; rw [Function.update_of_ne (hne_pc ptrSlot (by simp)).symm, wmp]
  have h1_1 : wm1' sConst1 = 1 := by
    dsimp only [wm1']; rw [Function.update_of_ne (hne_pc sConst1 (by simp)).symm, wm1]
  have hev2 : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wm1' om rem1 =
      some (Function.update wm1' ptrSlot (pCur + 1), om, rem1 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem1 < 42 by omega), h1p, h1_1,
      evalMemBinOp_add_eq (by omega : pCur + 1 < 2 ^ w)]
  set wm2' := Function.update wm1' ptrSlot (pCur + 1)
  set rem2 := rem1 - 42
  have h2_ai : wm2' sAIdx = i0 := by
    dsimp only [wm2', wm1']
    rw [Function.update_of_ne (hne_0_6).symm,
      Function.update_of_ne (hne_pc sAIdx (by simp)).symm, wmi]
  have h2_2 : wm2' sConst2 = 2 := by
    dsimp only [wm2', wm1']
    rw [Function.update_of_ne (hne_0_5).symm,
      Function.update_of_ne (hne_pc sConst2 (by simp)).symm, wm2]
  have h2i_lt : i0 * 2 < 2 ^ w := by omega
  have hev3 : evalMemStmt w R A u Dc (.binOp .mul sTmp1 sAIdx sConst2) wm2' om rem2 =
      some (Function.update wm2' sTmp1 (i0 * 2), om, rem2 - (66 * w + 72)) := by
    simp only [evalMemStmt, if_neg (show ¬ rem2 < 66 * w + 72 by omega), h2_ai, h2_2,
      evalMemBinOp, if_pos (⟨h2i_lt, by
        have : 2 ^ 2 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega⟩ : i0 * 2 < 2 ^ w ∧ 2 < 2 ^ (w - 1))]
  set wm3 := Function.update wm2' sTmp1 (i0 * 2)
  set rem3 := rem2 - (66 * w + 72)
  have h3_as : wm3 argsStart = as0 := by
    dsimp only [wm3, wm2', wm1']
    rw [Function.update_of_ne (hne_1_11), Function.update_of_ne (hne_1_0),
      Function.update_of_ne (hne_pc argsStart (by simp)).symm, wmas]
  have hev4 : evalMemStmt w R A u Dc (.binOp .add sARec argsStart sTmp1) wm3 om rem3 =
      some (Function.update wm3 sARec (as0 + 2 * i0), om, rem3 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem3 < 42 by omega), h3_as,
      show wm3 sTmp1 = i0 * 2 by simp [wm3],
      evalMemBinOp_add_eq (by omega : as0 + i0 * 2 < 2 ^ w),
      show as0 + i0 * 2 = as0 + 2 * i0 by ring]
  set wm4 := Function.update wm3 sARec (as0 + 2 * i0)
  set rem4 := rem3 - 42
  have h4_as0 : wm4 (as0 + 2 * i0) = cur.1 := by
    have hs := (has_lt_slots (2 * i0) (by omega)).1
    have hr := (has_lt_slots (2 * i0) (by omega)).2
    have hne_pc0 : as0 + 2 * i0 ≠ pCur := fun h => by
      apply hr; rw [h]; exact ⟨le_rfl, by omega⟩
    simp only [wm4, wm3, wm2', wm1']
    rw [Function.update_of_ne (fun h => hs (by simp [h])),
      Function.update_of_ne (fun h => hs (by simp [h])),
      Function.update_of_ne (fun h => hs (by simp [h])),
      Function.update_of_ne hne_pc0, hmem_cur.1]
  have hev5 : evalMemStmt w R A u Dc (.loadInd sOff sARec) wm4 om rem4 =
      some (Function.update wm4 sOff cur.1, om, rem4 - 30) := by
    simp [evalMemStmt, show ¬ rem4 < 30 by omega,
      show wm4 sARec = as0 + 2 * i0 by simp [wm4], h4_as0]
  set wm5 := Function.update wm4 sOff cur.1
  set rem5 := rem4 - 30
  have h5_rec : wm5 sARec = as0 + 2 * i0 := by
    dsimp only [wm5]; rw [Function.update_of_ne hne_7_8]; simp [wm4]
  have h5_1 : wm5 sConst1 = 1 := by
    dsimp only [wm5, wm4, wm3, wm2']
    rw [Function.update_of_ne (hne_4_8), Function.update_of_ne (hne_4_7),
      Function.update_of_ne (hne_4_11), Function.update_of_ne (hne_4_0), h1_1]
  have hev6 : evalMemStmt w R A u Dc (.binOp .add sTmp1 sARec sConst1) wm5 om rem5 =
      some (Function.update wm5 sTmp1 (as0 + 2 * i0 + 1), om, rem5 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem5 < 42 by omega), h5_rec, h5_1,
      evalMemBinOp_add_eq (by omega : as0 + 2 * i0 + 1 < 2 ^ w)]
  set wm6 := Function.update wm5 sTmp1 (as0 + 2 * i0 + 1)
  set rem6 := rem5 - 42
  have h6_as1 : wm6 (as0 + 2 * i0 + 1) = cur.2 := by
    have hs := (has_lt_slots (2 * i0 + 1) (by omega)).1
    have hr := (has_lt_slots (2 * i0 + 1) (by omega)).2
    have hne_pc1 : as0 + 2 * i0 + 1 ≠ pCur := fun h => by
      apply hr; rw [show as0 + (2 * i0 + 1) = as0 + 2 * i0 + 1 by omega, h]
      exact ⟨le_rfl, by omega⟩
    simp only [wm6, wm5, wm4, wm3, wm2', wm1']
    rw [Function.update_of_ne (fun h => hs (by
        rw [show as0 + (2 * i0 + 1) = as0 + 2 * i0 + 1 by omega, h]; simp)),
      Function.update_of_ne (fun h => hs (by
        rw [show as0 + (2 * i0 + 1) = as0 + 2 * i0 + 1 by omega, h]; simp)),
      Function.update_of_ne (fun h => hs (by
        rw [show as0 + (2 * i0 + 1) = as0 + 2 * i0 + 1 by omega, h]; simp)),
      Function.update_of_ne (fun h => hs (by
        rw [show as0 + (2 * i0 + 1) = as0 + 2 * i0 + 1 by omega, h]; simp)),
      Function.update_of_ne (fun h => hs (by
        rw [show as0 + (2 * i0 + 1) = as0 + 2 * i0 + 1 by omega, h]; simp)),
      Function.update_of_ne hne_pc1, hmem_cur.2]
  have hev7 : evalMemStmt w R A u Dc (.loadInd sStr sTmp1) wm6 om rem6 =
      some (Function.update wm6 sStr cur.2, om, rem6 - 30) := by
    simp [evalMemStmt, show ¬ rem6 < 30 by omega,
      show wm6 sTmp1 = as0 + 2 * i0 + 1 by simp [wm6], h6_as1]
  set wm7 := Function.update wm6 sStr cur.2
  set rem7 := rem6 - 30
  have h7_p : wm7 ptrSlot = pCur + 1 := by
    simp [wm7, wm6, wm5, wm4, wm3, Function.update_of_ne (hne_0_9),
      Function.update_of_ne (hne_0_11), Function.update_of_ne (hne_0_8),
      Function.update_of_ne (hne_0_7), wm2']
  have h7_off : wm7 sOff = cur.1 := by
    dsimp only [wm7, wm6]
    rw [Function.update_of_ne (hne_8_9), Function.update_of_ne (hne_8_11)]; simp [wm5]
  have h7_str : wm7 sStr = cur.2 := by simp [wm7]
  have h7_l : wm7 lenSlot = l := by
    simp [wm7, wm6, wm5, wm4, wm3, wm2', wm1', Function.update_of_ne (hne_3_9),
      Function.update_of_ne (hne_3_11), Function.update_of_ne (hne_3_8),
      Function.update_of_ne (hne_3_7), Function.update_of_ne (hne_3_0),
      Function.update_of_ne (hne_pc lenSlot (by simp)).symm, wml]
  have h7_1 : wm7 sConst1 = 1 := by
    dsimp only [wm7, wm6]
    rw [Function.update_of_ne (hne_4_9), Function.update_of_ne (hne_4_11), h5_1]
  have hExt7 : MemBufExt ptrSlot [sARec, sOff, sStr, sTmp1] [true] wmL wm7 := by
    refine ⟨by rw [h7_p, wmp, List.length_singleton], fun k hk => ?_, fun a ha hsc har => ?_⟩
    · have hk0 : k = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at hk; exact hk
      subst hk0; rw [wmp, Nat.add_zero]
      change wm7 pCur = 1
      dsimp only [wm7, wm6, wm5, wm4, wm3, wm2', wm1']
      rw [Function.update_of_ne (hne_pc sStr (by simp)),
        Function.update_of_ne (hne_pc sTmp1 (by simp)),
        Function.update_of_ne (hne_pc sOff (by simp)),
        Function.update_of_ne (hne_pc sARec (by simp)),
        Function.update_of_ne (hne_pc sTmp1 (by simp)),
        Function.update_of_ne (hne_pc ptrSlot (by simp)), Function.update_self]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hsc
      have hne_c : a ≠ pCur := fun h => by apply har; rw [h, wmp]; exact ⟨le_rfl, by simp⟩
      simp [wm7, wm6, wm5, wm4, wm3, wm2', wm1', Function.update_of_ne ha,
        Function.update_of_ne hne_c, Function.update_of_ne hsc.1, Function.update_of_ne hsc.2.1,
        Function.update_of_ne hsc.2.2.1, Function.update_of_ne hsc.2.2.2]
  have hDisjOff : [ptrSlot, sOff, lenSlot, sConst1, sInnerIdx, sTmp1, sTmp2].Nodup :=
    nodup_get_fin hDisj 13 rfl [0, 8, 3, 4, 10, 11, 12] (by decide)
  have hbeOff := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot sOff lenSlot sConst1 sInnerIdx sTmp1 sTmp2 hDisjOff (by omega)
    wm7 om cur.1 l hl_w hcur_w.1 h7_off h7_l h7_1
    (fun y hy => by
      rw [h7_p]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by rw [h7_p]; omega) rem7 (by omega)
  rcases hbeOff with ⟨wm8, rem8, hev8, hrem8, hExt8⟩
  have h8_p : wm8 ptrSlot = pCur + 1 + l := by rw [hExt8.1, h7_p]; simp
  have hDisjStr : [ptrSlot, sStr, lenSlot, sConst1, sInnerIdx, sTmp1, sTmp2].Nodup :=
    nodup_get_fin hDisj 13 rfl [0, 9, 3, 4, 10, 11, 12] (by decide)
  have hbeStr := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot sStr lenSlot sConst1 sInnerIdx sTmp1 sTmp2 hDisjStr (by omega)
    wm8 om cur.2 l hl_w hcur_w.2
    (by rw [hExt8.2.2 _ (hne_9_0) (by simp [hne_9_10, hne_9_11, hne_9_12])
      (by rw [h7_p]; intro h; have := hslots_lt sStr (by simp); omega)]; exact h7_str)
    (by rw [hExt8.2.2 _ (hne_3_0) (by simp [hne_3_10, hne_3_11, hne_3_12])
      (by rw [h7_p]; intro h; have := hslots_lt lenSlot (by simp); omega)]; exact h7_l)
    (by rw [hExt8.2.2 _ (hne_4_0) (by simp [hne_4_10, hne_4_11, hne_4_12])
      (by rw [h7_p]; intro h; have := hslots_lt sConst1 (by simp); omega)]; exact h7_1)
    (fun y hy => by
      rw [h8_p]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by rw [h8_p]; omega) rem8 (by omega)
  rcases hbeStr with ⟨wm9, rem9, hev9, hrem9, hExt9⟩
  have hm1 := memBufExt_trans (sc := [sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2]) hExt7 hExt8
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    (fun y hy => by
      rw [wmp]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp)
      omega)
    (by rw [wmp]; have := hslots_lt ptrSlot (by simp); omega)
  have hm2 := memBufExt_trans (sc := [sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2])
    hm1 hExt9 (fun x hx => hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    (fun y hy => by
      rw [wmp]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp)
      omega)
    (by rw [wmp]; have := hslots_lt ptrSlot (by simp); omega)
  have h9_ai : wm9 sAIdx = i0 := by
    rw [hm2.2.2 _ (hne_6_0) (by simp [hne_6_7, hne_6_8, hne_6_9, hne_6_10, hne_6_11, hne_6_12])
      (by rw [wmp]; intro h; have := hslots_lt sAIdx (by simp); omega), wmi]
  have h9_1 : wm9 sConst1 = 1 := by
    rw [hm2.2.2 _ (hne_4_0) (by simp [hne_4_7, hne_4_8, hne_4_9, hne_4_10, hne_4_11, hne_4_12])
      (by rw [wmp]; intro h; have := hslots_lt sConst1 (by simp); omega), wm1]
  have hev10 : evalMemStmt w R A u Dc (.binOp .add sAIdx sAIdx sConst1) wm9 om rem9 =
      some (Function.update wm9 sAIdx (i0 + 1), om, rem9 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem9 < 42 by omega), h9_ai, h9_1,
      evalMemBinOp_add_eq (by omega : i0 + 1 < 2 ^ w)]
  set wm10 := Function.update wm9 sAIdx (i0 + 1)
  set rem10 := rem9 - 42
  have hExtArg : MemBufExt ptrSlot [sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2]
      (memArgBits l cur.1 cur.2) wmL wm10 := by
    have hlist : ([true] ++ (List.ofFn fun i : Fin l => cur.1.testBit (l - 1 - i.val)) ++
        (List.ofFn fun i : Fin l => cur.2.testBit (l - 1 - i.val))) =
        memArgBits l cur.1 cur.2 := by
      simp [memArgBits, memBitsBE]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [wm10]; rw [Function.update_of_ne (hne_0_6), hm2.1, hlist, wmp]
    · intro k hk
      have hne_pk : wmL ptrSlot + k ≠ sAIdx := fun h => by
        rw [wmp] at h; have := hslots_lt sAIdx (by simp); omega
      have hk' : k < ([true] ++ (List.ofFn fun i : Fin l => cur.1.testBit (l - 1 - i.val)) ++
          (List.ofFn fun i : Fin l => cur.2.testBit (l - 1 - i.val))).length := by
        rw [hlist]; exact hk
      dsimp only [wm10]; rw [Function.update_of_ne hne_pk, hm2.2.1 k hk']; simp only [hlist]
    · intro a ha hsc har
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hsc
      dsimp only [wm10]; rw [Function.update_of_ne hsc.1]
      apply hm2.2.2 a ha (by simp [hsc])
      intro ⟨h1_, h2_⟩; apply har; exact ⟨h1_, by rw [hlist] at h2_; exact h2_⟩
  have hbody : evalMemStmt w R A u Dc
      (mSeqList
        [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
          .binOp .mul sTmp1 sAIdx sConst2, .binOp .add sARec argsStart sTmp1,
          .loadInd sOff sARec, .binOp .add sTmp1 sARec sConst1, .loadInd sStr sTmp1,
          mEmitBitsBE ptrSlot sOff lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
          mEmitBitsBE ptrSlot sStr lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
          .binOp .add sAIdx sAIdx sConst1 ])
      wmL om (remL - 36) = some (wm10, om, rem10) := by
    dsimp only [mSeqList]
    rw [evalMemStmt_seq_of_eq hev1 (by omega), evalMemStmt_seq_of_eq hev2 (by omega),
      evalMemStmt_seq_of_eq hev3 (by omega), evalMemStmt_seq_of_eq hev4 (by omega),
      evalMemStmt_seq_of_eq hev5 (by omega), evalMemStmt_seq_of_eq hev6 (by omega),
      evalMemStmt_seq_of_eq hev7 (by omega),
      evalMemStmt_seq_of_eq hev8 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev8),
      evalMemStmt_seq_of_eq hev9 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev9), hev10]
  exact ⟨wm10, rem10, hbody, by omega, by simp [wm10], hExtArg⟩

private lemma args_step_rem_le (w l rem rem10 : ℕ)
    (h : rem - (100 * w + 700 * l + 660) ≤ rem10) :
    rem - (100 * w + 700 * l + 700) ≤ rem10 - 30 := by
  have h1 := Nat.sub_le_sub_right h 30
  rw [Nat.sub_sub, Nat.add_assoc] at h1
  exact le_trans (Nat.sub_le_sub_left (Nat.add_le_add_left (by decide) _) rem) h1

lemma evalMemStmt_mEmitArgs {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot argsStart numArgsSlot lenSlot sConst1 sConst2
      sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, argsStart, numArgsSlot, lenSlot, sConst1, sConst2,
      sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 3 ≤ w) (wm om : ℕ → ℕ) (as0 nArgs l : ℕ)
    (args : Fin nArgs → ℕ × ℕ) (hl_w : l < w)
    (hS_as : wm argsStart = as0) (hS_na : wm numArgsSlot = nArgs) (hS_l : wm lenSlot = l)
    (hS_1 : wm sConst1 = 1) (hS_2 : wm sConst2 = 2)
    (has_w : as0 + 2 * nArgs < 2 ^ w)
    (hargs_w : ∀ i : Fin nArgs, (args i).1 < 2 ^ w ∧ (args i).2 < 2 ^ w)
    (hargs_mem : ∀ i : Fin nArgs,
      wm (as0 + 2 * i.val) = (args i).1 ∧ wm (as0 + 2 * i.val + 1) = (args i).2)
    (hslots_lt : ∀ x ∈ [ptrSlot, argsStart, numArgsSlot, lenSlot, sConst1, sConst2,
      sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2], x < wm ptrSlot)
    (has_lt_slots : ∀ k < 2 * nArgs,
      as0 + k ∉ [ptrSlot, argsStart, numArgsSlot, lenSlot, sConst1, sConst2,
        sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2] ∧
      ¬ (wm ptrSlot ≤ as0 + k ∧ as0 + k < wm ptrSlot + (nArgs * (2 * l + 1) + 1)))
    (hp_w : wm ptrSlot + (nArgs * (2 * l + 1) + 1) < 2 ^ w)
    (rem : ℕ) (hrem : 160 + (100 * w + 700 * l + 700) * nArgs ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mEmitArgs ptrSlot argsStart numArgsSlot lenSlot sConst1 sConst2
          sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2) wm om rem = some (wm', om, rem') ∧
      rem - (160 + (100 * w + 700 * l + 700) * nArgs) ≤ rem' ∧
      MemBufExt ptrSlot [sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2]
        ((List.finRange nArgs).flatMap (fun i =>
            memArgBits l (args i).1 (args i).2) ++ [false])
        wm wm' := by
  have hInj : Function.Injective ([ptrSlot, argsStart, numArgsSlot, lenSlot, sConst1, sConst2,
      sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 13, i ≠ j →
      ([ptrSlot, argsStart, numArgsSlot, lenSlot, sConst1, sConst2,
        sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, argsStart, numArgsSlot, lenSlot, sConst1, sConst2,
        sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2].get j) := fun i j hij => hInj.ne hij
  have hne_0_5 : ptrSlot ≠ sConst2 := hne_s ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_0_6 : ptrSlot ≠ sAIdx := hne_s ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_0_7 : ptrSlot ≠ sARec := hne_s ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_0_8 : ptrSlot ≠ sOff := hne_s ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_0_9 : ptrSlot ≠ sStr := hne_s ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_0_11 : ptrSlot ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_1_0 : argsStart ≠ ptrSlot := hne_s ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_1_6 : argsStart ≠ sAIdx := hne_s ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_1_7 : argsStart ≠ sARec := hne_s ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_1_8 : argsStart ≠ sOff := hne_s ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_1_9 : argsStart ≠ sStr := hne_s ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_1_10 : argsStart ≠ sInnerIdx := hne_s ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_1_11 : argsStart ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_1_12 : argsStart ≠ sTmp2 := hne_s ⟨1, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_2_0 : numArgsSlot ≠ ptrSlot := hne_s ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_2_6 : numArgsSlot ≠ sAIdx := hne_s ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_2_7 : numArgsSlot ≠ sARec := hne_s ⟨2, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_2_8 : numArgsSlot ≠ sOff := hne_s ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_2_9 : numArgsSlot ≠ sStr := hne_s ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_2_10 : numArgsSlot ≠ sInnerIdx := hne_s ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_2_11 : numArgsSlot ≠ sTmp1 := hne_s ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_2_12 : numArgsSlot ≠ sTmp2 := hne_s ⟨2, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_3_0 : lenSlot ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_6 : lenSlot ≠ sAIdx := hne_s ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_3_7 : lenSlot ≠ sARec := hne_s ⟨3, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_3_8 : lenSlot ≠ sOff := hne_s ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_3_9 : lenSlot ≠ sStr := hne_s ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_3_10 : lenSlot ≠ sInnerIdx := hne_s ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_3_11 : lenSlot ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_3_12 : lenSlot ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_4_0 : sConst1 ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_6 : sConst1 ≠ sAIdx := hne_s ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_4_7 : sConst1 ≠ sARec := hne_s ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_4_8 : sConst1 ≠ sOff := hne_s ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_4_9 : sConst1 ≠ sStr := hne_s ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_4_10 : sConst1 ≠ sInnerIdx := hne_s ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_4_11 : sConst1 ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_4_12 : sConst1 ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_5_0 : sConst2 ≠ ptrSlot := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_6 : sConst2 ≠ sAIdx := hne_s ⟨5, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_5_7 : sConst2 ≠ sARec := hne_s ⟨5, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_5_8 : sConst2 ≠ sOff := hne_s ⟨5, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_5_9 : sConst2 ≠ sStr := hne_s ⟨5, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_5_10 : sConst2 ≠ sInnerIdx := hne_s ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_5_11 : sConst2 ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_5_12 : sConst2 ≠ sTmp2 := hne_s ⟨5, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_6_0 : sAIdx ≠ ptrSlot := hne_s ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_6_10 : sAIdx ≠ sInnerIdx := hne_s ⟨6, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_6_11 : sAIdx ≠ sTmp1 := hne_s ⟨6, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_6_12 : sAIdx ≠ sTmp2 := hne_s ⟨6, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_7_8 : sARec ≠ sOff := hne_s ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_8_9 : sOff ≠ sStr := hne_s ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_8_11 : sOff ≠ sTmp1 := hne_s ⟨8, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_9_0 : sStr ≠ ptrSlot := hne_s ⟨9, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_9_10 : sStr ≠ sInnerIdx := hne_s ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_9_11 : sStr ≠ sTmp1 := hne_s ⟨9, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_9_12 : sStr ≠ sTmp2 := hne_s ⟨9, by decide⟩ ⟨12, by decide⟩ (by decide)
  have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_lt : 2 < 2 ^ w := by
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let ptr0 := wm ptrSlot
  have hLoop : ∀ (nRem i0 : ℕ) (wmL : ℕ → ℕ) (remL : ℕ),
      i0 ≤ nArgs → nRem = nArgs - i0 →
      wmL sAIdx = i0 → wmL ptrSlot = ptr0 + i0 * (2 * l + 1) →
      wmL argsStart = as0 → wmL numArgsSlot = nArgs → wmL lenSlot = l →
      wmL sConst1 = 1 → wmL sConst2 = 2 →
      (∀ i : Fin nArgs, wmL (as0 + 2 * i.val) = (args i).1 ∧
        wmL (as0 + 2 * i.val + 1) = (args i).2) →
      40 + (100 * w + 700 * l + 700) * nRem ≤ remL →
      ∃ wmL' remL',
        evalMemStmt w R A u Dc
          (.whileLt sAIdx numArgsSlot
            (mSeqList
              [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
                .binOp .mul sTmp1 sAIdx sConst2, .binOp .add sARec argsStart sTmp1,
                .loadInd sOff sARec, .binOp .add sTmp1 sARec sConst1, .loadInd sStr sTmp1,
                mEmitBitsBE ptrSlot sOff lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                mEmitBitsBE ptrSlot sStr lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                .binOp .add sAIdx sAIdx sConst1 ]))
          wmL om remL = some (wmL', om, remL') ∧
        remL - (40 + (100 * w + 700 * l + 700) * nRem) ≤ remL' ∧
        MemBufExt ptrSlot [sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2]
          (((List.finRange nArgs).drop i0).flatMap (fun i =>
            memArgBits l (args i).1 (args i).2)) wmL wmL' := by
    intro nRem
    induction nRem with
    | zero =>
      intro i0 wmL remL hi0 hn wmi wmp _ wmc _ _ _ _ hrl
      have hin : i0 = nArgs := by omega
      rw [evalMemStmt, dif_neg (by omega), if_neg (by rw [wmi, wmc, hin]; omega)]
      have hdrop : (List.finRange nArgs).drop i0 = [] :=
        List.drop_of_length_le (by simp [hin])
      refine ⟨wmL, remL - 36, rfl, by omega, ?_, ?_, ?_⟩
      · simp [hdrop]
      · intro k hk; simp [hdrop] at hk
      · intro a _ _ _; rfl
    | succ d ih =>
      intro i0 wmL remL hi0 hn wmi wmp wmas wmc wml wm1 wm2 hmemL hrl
      have hin : i0 < nArgs := by omega
      let cur := args ⟨i0, hin⟩
      have hmem_cur := hmemL ⟨i0, hin⟩
      have hstep_cost : (100 * w + 700 * l + 700) * (d + 1) =
          (100 * w + 700 * l + 700) + (100 * w + 700 * l + 700) * d := by ring
      rw [hstep_cost] at hrl
      let pCur := ptr0 + i0 * (2 * l + 1)
      have hpc_le : pCur + (2 * l + 1) ≤ ptr0 + nArgs * (2 * l + 1) := by
        dsimp only [pCur]
        have hmul : (i0 + 1) * (2 * l + 1) ≤ nArgs * (2 * l + 1) := Nat.mul_le_mul_right _ hin
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      have hpCur_bd : pCur + (2 * l + 1) < 2 ^ w := by omega
      have hslots_pc : ∀ x ∈ [ptrSlot, argsStart, numArgsSlot, lenSlot, sConst1, sConst2,
          sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2], x < pCur := fun x hx => by
        have := hslots_lt x hx; dsimp only [pCur]; omega
      obtain ⟨wm10, rem10, hbody, hrem10_ge, hwmi10, hExtArg⟩ :=
        evalMemStmt_mEmitArgs_step ptrSlot argsStart numArgsSlot lenSlot sConst1 sConst2
          sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 hDisj hw wmL om as0 nArgs l pCur i0 cur
          hl_w hin has_w (hargs_w ⟨i0, hin⟩) wmi wmp wmas wml wm1 wm2 hmem_cur hslots_pc
          (fun k hk => by
            have hd := has_lt_slots k hk
            refine ⟨hd.1, fun ⟨h1_, h2_⟩ => hd.2 ⟨by dsimp only [pCur] at h1_; omega, by omega⟩⟩)
          hpCur_bd remL (by omega)
      have h10_le := evalMemStmt_rem_le _ _ _ _ _ _ _ hbody
      rw [evalMemStmt, dif_neg (by omega), if_pos (by rw [wmi, wmc]; exact hin), hbody]
      dsimp only
      rw [dif_neg (by omega)]
      have hpres : ∀ s ∈ [argsStart, numArgsSlot, lenSlot, sConst1, sConst2], wm10 s = wmL s := by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl
        · exact hExtArg.2.2 _ hne_1_0
            (by simp [hne_1_6, hne_1_7, hne_1_8, hne_1_9, hne_1_10, hne_1_11, hne_1_12])
            (by rw [wmp]; intro h; have := hslots_lt s (by simp); omega)
        · exact hExtArg.2.2 _ hne_2_0
            (by simp [hne_2_6, hne_2_7, hne_2_8, hne_2_9, hne_2_10, hne_2_11, hne_2_12])
            (by rw [wmp]; intro h; have := hslots_lt s (by simp); omega)
        · exact hExtArg.2.2 _ hne_3_0
            (by simp [hne_3_6, hne_3_7, hne_3_8, hne_3_9, hne_3_10, hne_3_11, hne_3_12])
            (by rw [wmp]; intro h; have := hslots_lt s (by simp); omega)
        · exact hExtArg.2.2 _ hne_4_0
            (by simp [hne_4_6, hne_4_7, hne_4_8, hne_4_9, hne_4_10, hne_4_11, hne_4_12])
            (by rw [wmp]; intro h; have := hslots_lt s (by simp); omega)
        · exact hExtArg.2.2 _ hne_5_0
            (by simp [hne_5_6, hne_5_7, hne_5_8, hne_5_9, hne_5_10, hne_5_11, hne_5_12])
            (by rw [wmp]; intro h; have := hslots_lt s (by simp); omega)
      obtain ⟨wmL', remL', hevRec, hremRec, hExtRec⟩ :=
        ih (i0 + 1) wm10 (rem10 - 30) (by omega) (by omega)
          hwmi10 (by rw [hExtArg.1, memArgBits_length, wmp]; ring)
          (hpres argsStart (by simp) |>.trans wmas)
          (hpres numArgsSlot (by simp) |>.trans wmc)
          (hpres lenSlot (by simp) |>.trans wml)
          (hpres sConst1 (by simp) |>.trans wm1)
          (hpres sConst2 (by simp) |>.trans wm2)
          (fun j => by
            have hj := hmemL j
            have h0s := has_lt_slots (2 * j.val) (by omega)
            have h1s := has_lt_slots (2 * j.val + 1) (by omega)
            have hpc := hpc_le; dsimp only [pCur] at hpc
            refine ⟨?_, ?_⟩
            · rw [hExtArg.2.2 _ (fun h => h0s.1 (by simp [h]))
                (fun h => h0s.1 (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with h | h | h | h | h | h | h <;> simp [h]))
                (by rw [wmp]; intro h; rw [memArgBits_length] at h
                    apply h0s.2; exact ⟨by omega, by omega⟩), hj.1]
            · have ha_eq : as0 + 2 * j.val + 1 = as0 + (2 * j.val + 1) := by omega
              rw [ha_eq, hExtArg.2.2 _ (fun h => h1s.1 (by simp [h]))
                (fun h => h1s.1 (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with h | h | h | h | h | h | h <;> simp [h]))
                (by rw [wmp]; intro h; rw [memArgBits_length] at h
                    apply h1s.2; exact ⟨by omega, by omega⟩), ← ha_eq, hj.2])
          (by omega)
      have hrem_out : remL - (40 + (100 * w + 700 * l + 700) * (d + 1)) ≤ remL' := by
        rw [hstep_cost,
          show 40 + (100 * w + 700 * l + 700 + (100 * w + 700 * l + 700) * d) =
            (100 * w + 700 * l + 700) + (40 + (100 * w + 700 * l + 700) * d) by omega,
          ← Nat.sub_sub]
        have h10' := args_step_rem_le w l remL rem10 hrem10_ge
        exact le_trans (Nat.sub_le_sub_right h10' _) hremRec
      refine ⟨wmL', remL', hevRec, hrem_out, ?_⟩
      have hExtComb := memBufExt_trans hExtArg hExtRec
        (fun x hx => hx) (fun x hx => hx)
        (fun y hy => by
          rw [wmp]
          have := hslots_lt y (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          omega)
        (by rw [wmp]; have := hslots_lt ptrSlot (by simp); omega)
      have hdrop_eq : (List.finRange nArgs).drop i0 =
          ⟨i0, hin⟩ :: (List.finRange nArgs).drop (i0 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hin])]; simp
      rw [hdrop_eq]
      simpa only [List.flatMap_cons, cur] using hExtComb
  have hev_i : evalMemStmt w R A u Dc (.setConst sAIdx 0) wm om rem =
      some (Function.update wm sAIdx 0, om, rem - 18) := by
    simp [evalMemStmt, show ¬ rem < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm0 := Function.update wm sAIdx 0
  have hExt0 : MemBufExt ptrSlot [sAIdx] [] wm wm0 :=
    ⟨by simp [wm0, Function.update_of_ne (hne_0_6)],
      fun k hk => by simp at hk,
      fun a _ hsc _ => by
        simp only [List.mem_singleton] at hsc; dsimp only [wm0]
        exact Function.update_of_ne hsc _ _⟩
  obtain ⟨wm1, rem1, hevL, hremL, hExtL⟩ :=
    hLoop nArgs 0 wm0 (rem - 18) (Nat.zero_le _) (Nat.sub_zero nArgs).symm
      (by simp [wm0]) (by simp [wm0, Function.update_of_ne (hne_0_6), ptr0])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_1_6), hS_as])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_2_6), hS_na])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_3_6), hS_l])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_4_6), hS_1])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_5_6), hS_2])
      (fun j => by
        have hj := hargs_mem j
        have h0 : as0 + 2 * j.val ≠ sAIdx := fun h =>
          (has_lt_slots (2 * j.val) (by omega)).1 (by rw [h]; simp)
        have h1 : as0 + 2 * j.val + 1 ≠ sAIdx := fun h =>
          (has_lt_slots (2 * j.val + 1) (by omega)).1 (by rw [← Nat.add_assoc, h]; simp)
        exact ⟨by dsimp only [wm0]; rw [Function.update_of_ne h0, hj.1],
          by dsimp only [wm0]; rw [Function.update_of_ne h1, hj.2]⟩)
      (by omega)
  have h1p : wm1 ptrSlot = ptr0 + nArgs * (2 * l + 1) := by
    rw [hExtL.1, hExt0.1, List.length_flatMap]; simp [ptr0, memArgBits_length]
  have hev_z : evalMemStmt w R A u Dc (.setConst sTmp1 0) wm1 om rem1 =
      some (Function.update wm1 sTmp1 0, om, rem1 - 18) := by
    simp [evalMemStmt, show ¬ rem1 < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm2 := Function.update wm1 sTmp1 0
  have hev_sz : evalMemStmt w R A u Dc (.storeInd ptrSlot sTmp1) wm2 om (rem1 - 18) =
      some (Function.update wm2 (ptr0 + nArgs * (2 * l + 1)) 0, om, rem1 - 18 - 30) := by
    have h2p : wm2 ptrSlot = ptr0 + nArgs * (2 * l + 1) := by
      dsimp only [wm2]
      rw [Function.update_of_ne (hne_0_11), h1p]
    simp [evalMemStmt, show ¬ rem1 - 18 < 30 by omega, h2p, wm2]
  set wm3 := Function.update wm2 (ptr0 + nArgs * (2 * l + 1)) 0
  have hExt0L := memBufExt_trans hExt0 hExtL
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp) (fun x hx => hx)
    (fun y hy => by
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by exact hslots_lt ptrSlot (by simp))
  have h3_1 : wm3 sConst1 = 1 := by
    dsimp only [wm3, wm2]
    rw [Function.update_of_ne (by have := hslots_lt sConst1 (by simp); omega),
      Function.update_of_ne (hne_4_11),
      hExt0L.2.2 _ (hne_4_0) (by simp [hne_4_6,
        hne_4_7, hne_4_8, hne_4_9,
        hne_4_10, hne_4_11, hne_4_12])
        (by intro h; have := hslots_lt sConst1 (by simp); omega), hS_1]
  have h3p : wm3 ptrSlot = ptr0 + nArgs * (2 * l + 1) := by
    dsimp only [wm3, wm2]
    rw [Function.update_of_ne (by have := hslots_lt ptrSlot (by simp); omega),
      Function.update_of_ne (hne_0_11), h1p]
  have hev_inc : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wm3 om
      (rem1 - 18 - 30) =
      some (Function.update wm3 ptrSlot (ptr0 + nArgs * (2 * l + 1) + 1), om,
        rem1 - 18 - 30 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem1 - 18 - 30 < 42 by omega), h3p, h3_1,
      evalMemBinOp_add_eq (by omega : ptr0 + nArgs * (2 * l + 1) + 1 < 2 ^ w)]
  set wm4 := Function.update wm3 ptrSlot (ptr0 + nArgs * (2 * l + 1) + 1)
  have hExtEnd : MemBufExt ptrSlot [sTmp1] [false] wm1 wm4 := by
    refine ⟨by simp [wm4, h1p, Nat.add_assoc], fun k hk => ?_, fun a ha hsc har => ?_⟩
    · have hk0 : k = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at hk; exact hk
      subst hk0; rw [h1p, Nat.add_zero]
      dsimp only [wm4, wm3]
      rw [Function.update_of_ne (by have := hslots_lt ptrSlot (by simp); omega),
        Function.update_self]
      rfl
    · simp only [List.mem_singleton] at hsc
      have hne_end : a ≠ ptr0 + nArgs * (2 * l + 1) := fun h => by
        apply har; rw [h, h1p]; exact ⟨le_rfl, by simp⟩
      simp [wm4, wm3, wm2, Function.update_of_ne ha, Function.update_of_ne hne_end,
        Function.update_of_ne hsc]
  have hExtAll := memBufExt_trans hExt0L hExtEnd
    (fun x hx => hx)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp)
    (fun x hx => by
      simp only [List.mem_singleton] at hx; rw [hx]
      exact hslots_lt sTmp1 (by simp))
    (by exact hslots_lt ptrSlot (by simp))
  refine ⟨wm4, rem1 - 18 - 30 - 42, ?_, args_rem_le hremL, ?_⟩
  · dsimp only [mEmitArgs]
    rw [evalMemStmt_mSeqList_cons (by simp) hev_i (Nat.sub_le _ _),
      evalMemStmt_mSeqList_cons (by simp) hevL (evalMemStmt_rem_le _ _ _ _ _ _ _ hevL),
      evalMemStmt_mSeqList_cons (by simp) hev_z (Nat.sub_le _ _),
      evalMemStmt_mSeqList_cons (by simp) hev_sz (Nat.sub_le _ _),
      evalMemStmt_mSeqList_singleton, hev_inc]
  · simpa [List.nil_append, List.drop_zero] using hExtAll

/-- Bitstring of one serialized library gate matching `encodeLibGate`. -/
def memLibGateBits (l : ℕ) (g : ℕ × ℕ × Bool × Bool × Bool × Bool) : List Bool :=
  [true] ++ memBitsBE l g.1 ++ memBitsBE l g.2.1 ++
    [g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2]

lemma memLibGateBits_length (l : ℕ) (g : ℕ × ℕ × Bool × Bool × Bool × Bool) :
    (memLibGateBits l g).length = 2 * l + 5 := by
  unfold memLibGateBits memBitsBE; simp; omega

/-- Bitstring of one serialized library circuit matching `encodeLibCkt`. -/
def memLibCktBits (l nG : ℕ) (gs : Fin nG → ℕ × ℕ × Bool × Bool × Bool × Bool) : List Bool :=
  [true] ++ (List.finRange nG).flatMap (fun j => memLibGateBits l (gs j)) ++ [false]

lemma memLibCktBits_length (l nG : ℕ) (gs : Fin nG → ℕ × ℕ × Bool × Bool × Bool × Bool) :
    (memLibCktBits l nG gs).length = 2 + nG * (2 * l + 5) := by
  unfold memLibCktBits
  simp [List.length_flatMap, memLibGateBits_length]
  omega

private lemma mEmitLibCktBody_ttStep {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot sConst1 sConst2 sGRec sTT : ℕ)
    (hne_0_11 : ptrSlot ≠ sTT) (hne_2_11 : sConst1 ≠ sTT) (hne_2_8 : sConst1 ≠ sGRec)
    (_hne_3_8 : sConst2 ≠ sGRec) (_hne_3_11 : sConst2 ≠ sTT)
    (hne_8_0 : sGRec ≠ ptrSlot) (hne_8_11 : sGRec ≠ sTT)
    (pBase gsBase : ℕ) (hptr_lt : ptrSlot < pBase) (hc1_lt : sConst1 < pBase)
    (_hc2_lt : sConst2 < pBase) (hrec_lt : sGRec < pBase)
    (hgs_not_rec : ∀ d ≤ 5, gsBase + d ≠ sGRec)
    (wmS : ℕ → ℕ) {om : ℕ → ℕ} (remS gOff pOff : ℕ) (bVal : Bool)
    (hg1 : 2 ≤ gOff) (hg2 : gOff ≤ 5)
    (hSp : wmS ptrSlot = pBase + pOff)
    (hSr : wmS sGRec = gsBase + (if gOff = 2 then 0 else gOff - 1))
    (hS1 : wmS sConst1 = 1) (hS2 : wmS sConst2 = 2)
    (hSg : wmS (gsBase + gOff) = if bVal then 1 else 0)
    (hg_w : gsBase + gOff < 2 ^ w) (hpw : pBase + pOff + 1 < 2 ^ w) (hrs : 144 ≤ remS) :
    ∃ wmS' remS',
      evalMemStmt w R A u Dc
        (mSeqList
          [ .binOp .add sGRec sGRec (if gOff = 2 then sConst2 else sConst1),
            .loadInd sTT sGRec, .storeInd ptrSlot sTT, .binOp .add ptrSlot ptrSlot sConst1 ])
        wmS om remS = some (wmS', om, remS') ∧
      remS - 144 ≤ remS' ∧
      wmS' ptrSlot = pBase + (pOff + 1) ∧
      wmS' sGRec = gsBase + gOff ∧
      wmS' (pBase + pOff) = (if bVal then 1 else 0) ∧
      (∀ a, a ≠ ptrSlot → a ≠ sGRec → a ≠ sTT → a ≠ pBase + pOff → wmS' a = wmS a) := by
  have hev_r : evalMemStmt w R A u Dc
      (.binOp .add sGRec sGRec (if gOff = 2 then sConst2 else sConst1)) wmS om remS =
      some (Function.update wmS sGRec (gsBase + gOff), om, remS - 42) := by
    by_cases hg : gOff = 2
    · have hg_lt2 : gsBase + 2 < 2 ^ w := by omega
      have hSr_2 : wmS sGRec = gsBase := by rw [hSr, if_pos hg, Nat.add_zero]
      rw [if_pos hg]
      simp only [evalMemStmt, if_neg (show ¬ remS < 42 by omega), hSr_2, hS2,
        evalMemBinOp_add_eq hg_lt2]; rw [hg]
    · rw [if_neg hg]
      simp only [evalMemStmt, if_neg (show ¬ remS < 42 by omega), hSr, hS1, if_neg hg,
        evalMemBinOp_add_eq (by omega : gsBase + (gOff - 1) + 1 < 2 ^ w),
        show gsBase + (gOff - 1) + 1 = gsBase + gOff by omega]
  set wmSa := Function.update wmS sGRec (gsBase + gOff)
  have hSa_rec : wmSa sGRec = gsBase + gOff := by simp [wmSa]
  have hSa_g : wmSa (gsBase + gOff) = if bVal then 1 else 0 := by
    dsimp only [wmSa]; rw [Function.update_of_ne (hgs_not_rec gOff (by omega)), hSg]
  have hev_l : evalMemStmt w R A u Dc (.loadInd sTT sGRec) wmSa om (remS - 42) =
      some (Function.update wmSa sTT (if bVal then 1 else 0), om, remS - 42 - 30) := by
    rw [evalMemStmt, if_neg (show ¬ remS - 42 < 30 by omega), hSa_rec, hSa_g]
  set wmSb := Function.update wmSa sTT (if bVal then 1 else 0)
  have hSb_p : wmSb ptrSlot = pBase + pOff := by
    dsimp only [wmSb, wmSa]
    rw [Function.update_of_ne hne_0_11, Function.update_of_ne hne_8_0.symm, hSp]
  have hSb_tt : wmSb sTT = if bVal then 1 else 0 := by simp [wmSb]
  have hev_st : evalMemStmt w R A u Dc (.storeInd ptrSlot sTT) wmSb om (remS - 42 - 30) =
      some (Function.update wmSb (pBase + pOff) (if bVal then 1 else 0), om,
        remS - 42 - 30 - 30) := by
    rw [evalMemStmt, if_neg (show ¬ remS - 42 - 30 < 30 by omega), hSb_p, hSb_tt]
  set wmSc := Function.update wmSb (pBase + pOff) (if bVal then 1 else 0)
  have hSc_p : wmSc ptrSlot = pBase + pOff := by
    dsimp only [wmSc]; rw [Function.update_of_ne (by omega), hSb_p]
  have hSc_1 : wmSc sConst1 = 1 := by
    dsimp only [wmSc, wmSb, wmSa]
    rw [Function.update_of_ne (by omega), Function.update_of_ne hne_2_11,
      Function.update_of_ne hne_2_8, hS1]
  have hev_ip : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wmSc om
      (remS - 42 - 30 - 30) =
      some (Function.update wmSc ptrSlot (pBase + (pOff + 1)), om,
        remS - 42 - 30 - 30 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ remS - 42 - 30 - 30 < 42 by omega), hSc_p, hSc_1,
      evalMemBinOp_add_eq hpw, show pBase + pOff + 1 = pBase + (pOff + 1) by omega]
  set wmSd := Function.update wmSc ptrSlot (pBase + (pOff + 1))
  refine ⟨wmSd, remS - 42 - 30 - 30 - 42, ?_, by omega, by simp [wmSd], ?_, ?_, ?_⟩
  · dsimp only [mSeqList]
    rw [evalMemStmt_seq_of_eq hev_r (by omega), evalMemStmt_seq_of_eq hev_l (by omega),
      evalMemStmt_seq_of_eq hev_st (by omega), hev_ip]
  · dsimp only [wmSd, wmSc, wmSb]
    rw [Function.update_of_ne hne_8_0, Function.update_of_ne (by omega),
      Function.update_of_ne hne_8_11]; simp [wmSa]
  · dsimp only [wmSd]; rw [Function.update_of_ne (by omega)]; simp [wmSc]
  · intro a hap har hatt hab
    simp [wmSd, wmSc, wmSb, wmSa, Function.update_of_ne hap, Function.update_of_ne hab,
      Function.update_of_ne hatt, Function.update_of_ne har]

private lemma evalMemStmt_mEmitLibCktBody_tt4 {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot sConst1 sConst2 sGRec sTT : ℕ)
    (hne_0_11 : ptrSlot ≠ sTT) (hne_2_0 : sConst1 ≠ ptrSlot) (hne_2_8 : sConst1 ≠ sGRec)
    (hne_2_11 : sConst1 ≠ sTT) (hne_3_0 : sConst2 ≠ ptrSlot) (hne_3_8 : sConst2 ≠ sGRec)
    (hne_3_11 : sConst2 ≠ sTT) (hne_8_0 : sGRec ≠ ptrSlot) (hne_8_11 : sGRec ≠ sTT)
    (pBase gsBase : ℕ)
    (hptr_lt : ptrSlot < pBase) (hc1_lt : sConst1 < pBase) (hc2_lt : sConst2 < pBase)
    (hrec_lt : sGRec < pBase) (hstt_lt : sTT < pBase)
    (hgs_not_rec : ∀ d ≤ 5, gsBase + d ≠ sGRec)
    (hgs_not_11 : ∀ d ≤ 5, gsBase + d ≠ sTT)
    (hgs_not_0 : ∀ d ≤ 5, gsBase + d ≠ ptrSlot)
    (hgs_not_buf : ∀ d ≤ 5, ¬ (pBase ≤ gsBase + d ∧ gsBase + d < pBase + 4))
    (wm8 om : ℕ → ℕ) (rem8 : ℕ) (b0 b1 b2 b3 : Bool)
    (h8_p : wm8 ptrSlot = pBase) (h8_rec : wm8 sGRec = gsBase)
    (h8_1 : wm8 sConst1 = 1) (h8_2 : wm8 sConst2 = 2)
    (h8_g2 : wm8 (gsBase + 2) = if b0 then 1 else 0)
    (h8_g3 : wm8 (gsBase + 3) = if b1 then 1 else 0)
    (h8_g4 : wm8 (gsBase + 4) = if b2 then 1 else 0)
    (h8_g5 : wm8 (gsBase + 5) = if b3 then 1 else 0)
    (hgs_w : gsBase + 5 < 2 ^ w) (hpw : pBase + 4 < 2 ^ w) (hrs : 600 ≤ rem8) :
    ∃ wmT3 remT3,
      evalMemStmt w R A u Dc
        (mSeqList
          [ .binOp .add sGRec sGRec sConst2, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
            .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
            .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
            .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
            .binOp .add ptrSlot ptrSlot sConst1 ])
        wm8 om rem8 = some (wmT3, om, remT3) ∧
      rem8 - 576 ≤ remT3 ∧
      wmT3 ptrSlot = pBase + 4 ∧
      wmT3 (pBase + 0) = (if b0 then 1 else 0) ∧
      wmT3 (pBase + 1) = (if b1 then 1 else 0) ∧
      wmT3 (pBase + 2) = (if b2 then 1 else 0) ∧
      wmT3 (pBase + 3) = (if b3 then 1 else 0) ∧
      (∀ a, a ≠ ptrSlot → a ≠ sGRec → a ≠ sTT →
        ¬ (pBase ≤ a ∧ a < pBase + 4) → wmT3 a = wm8 a) := by
  have hTTstep := mEmitLibCktBody_ttStep (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot sConst1 sConst2 sGRec sTT hne_0_11 hne_2_11 hne_2_8 hne_3_8 hne_3_11
    hne_8_0 hne_8_11 pBase gsBase hptr_lt hc1_lt hc2_lt hrec_lt hgs_not_rec
  have hsTT0 := hTTstep wm8 (om := om) rem8 2 0 b0 (by decide) (by decide)
    h8_p (by rw [h8_rec]; rfl) h8_1 h8_2 h8_g2 (by omega) (by omega) (by omega)
  rcases hsTT0 with ⟨wmT0, remT0, hevT0, hremT0, hT0p, hT0r, hT0v, hT0o⟩
  have hnb3 := hgs_not_buf 3 (by decide)
  have hsTT1 := hTTstep wmT0 (om := om) remT0 3 1 b1 (by decide) (by decide) hT0p hT0r
    (by rw [hT0o _ hne_2_0 hne_2_8 hne_2_11 (by omega), h8_1])
    (by rw [hT0o _ hne_3_0 hne_3_8 hne_3_11 (by omega), h8_2])
    (by rw [hT0o _ (hgs_not_0 3 (by decide)) (hgs_not_rec 3 (by decide))
      (hgs_not_11 3 (by decide)) (by omega), h8_g3])
    (by omega) (by omega) (by omega)
  rcases hsTT1 with ⟨wmT1, remT1, hevT1, hremT1, hT1p, hT1r, hT1v, hT1o⟩
  have hnb4 := hgs_not_buf 4 (by decide)
  have hsTT2 := hTTstep wmT1 (om := om) remT1 4 2 b2 (by decide) (by decide) hT1p hT1r
    (by rw [hT1o _ hne_2_0 hne_2_8 hne_2_11 (by omega),
      hT0o _ hne_2_0 hne_2_8 hne_2_11 (by omega), h8_1])
    (by rw [hT1o _ hne_3_0 hne_3_8 hne_3_11 (by omega),
      hT0o _ hne_3_0 hne_3_8 hne_3_11 (by omega), h8_2])
    (by rw [hT1o _ (hgs_not_0 4 (by decide)) (hgs_not_rec 4 (by decide))
        (hgs_not_11 4 (by decide)) (by omega),
      hT0o _ (hgs_not_0 4 (by decide)) (hgs_not_rec 4 (by decide))
        (hgs_not_11 4 (by decide)) (by omega), h8_g4])
    (by omega) (by omega) (by omega)
  rcases hsTT2 with ⟨wmT2, remT2, hevT2, hremT2, hT2p, hT2r, hT2v, hT2o⟩
  have hnb5 := hgs_not_buf 5 (by decide)
  have hsTT3 := hTTstep wmT2 (om := om) remT2 5 3 b3 (by decide) (by decide) hT2p hT2r
    (by rw [hT2o _ hne_2_0 hne_2_8 hne_2_11 (by omega),
      hT1o _ hne_2_0 hne_2_8 hne_2_11 (by omega),
      hT0o _ hne_2_0 hne_2_8 hne_2_11 (by omega), h8_1])
    (by rw [hT2o _ hne_3_0 hne_3_8 hne_3_11 (by omega),
      hT1o _ hne_3_0 hne_3_8 hne_3_11 (by omega),
      hT0o _ hne_3_0 hne_3_8 hne_3_11 (by omega), h8_2])
    (by rw [hT2o _ (hgs_not_0 5 (by decide)) (hgs_not_rec 5 (by decide))
        (hgs_not_11 5 (by decide)) (by omega),
      hT1o _ (hgs_not_0 5 (by decide)) (hgs_not_rec 5 (by decide))
        (hgs_not_11 5 (by decide)) (by omega),
      hT0o _ (hgs_not_0 5 (by decide)) (hgs_not_rec 5 (by decide))
        (hgs_not_11 5 (by decide)) (by omega), h8_g5])
    (by omega) (by omega) (by omega)
  rcases hsTT3 with ⟨wmT3, remT3, hevT3, hremT3, hT3p, _, hT3v, hT3o⟩
  refine ⟨wmT3, remT3, ?_, by omega, hT3p, ?_, ?_, ?_, hT3v, fun a hap har hatt harng => ?_⟩
  · dsimp only [mSeqList] at hevT0 hevT1 hevT2 hevT3 ⊢
    rw [if_pos rfl] at hevT0
    rw [if_neg (by decide : ¬ (3 = 2))] at hevT1
    rw [if_neg (by decide : ¬ (4 = 2))] at hevT2
    rw [if_neg (by decide : ¬ (5 = 2))] at hevT3
    exact evalMemStmt_seq4_assoc hevT0 <| evalMemStmt_seq4_assoc hevT1 <|
      evalMemStmt_seq4_assoc hevT2 hevT3
  · rw [hT3o _ (by omega) (by omega) (by omega) (by omega),
      hT2o _ (by omega) (by omega) (by omega) (by omega),
      hT1o _ (by omega) (by omega) (by omega) (by omega), hT0v]
  · rw [hT3o _ (by omega) (by omega) (by omega) (by omega),
      hT2o _ (by omega) (by omega) (by omega) (by omega), hT1v]
  · rw [hT3o _ (by omega) (by omega) (by omega) (by omega), hT2v]
  · rw [hT3o a hap har hatt (by omega), hT2o a hap har hatt (by omega),
      hT1o a hap har hatt (by omega), hT0o a hap har hatt (by omega)]

private lemma evalMemStmt_mEmitLibCktBody_step_in {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot lenSlot sConst1 sConst2 sConst6 sGIdx sNumG sGStart sGRec
      sIn1 sIn2 sTT sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart, sGRec,
      sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 4 ≤ w) (wmL om : ℕ → ℕ) (gs0 nG l pCur j0 remL : ℕ)
    (cur : ℕ × ℕ × Bool × Bool × Bool × Bool)
    (hj : j0 < nG) (hl_w : l < w) (hgs_w : gs0 + 6 * nG < 2 ^ w)
    (hcur_in_w : cur.1 < 2 ^ w ∧ cur.2.1 < 2 ^ w)
    (wmi : wmL sGIdx = j0) (wmp : wmL ptrSlot = pCur)
    (wmgs : wmL sGStart = gs0) (wml : wmL lenSlot = l)
    (wm1 : wmL sConst1 = 1) (wm2 : wmL sConst2 = 2) (wm6 : wmL sConst6 = 6)
    (hcur_0 : wmL (gs0 + 6 * j0) = cur.1) (hcur_1 : wmL (gs0 + 6 * j0 + 1) = cur.2.1)
    (hslots_lt : ∀ x ∈ [ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart,
      sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2], x < pCur)
    (hgs_lt_slots : ∀ k < 6 * nG,
      gs0 + k ∉ [ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart,
        sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2] ∧
      ¬ (pCur ≤ gs0 + k ∧ gs0 + k < pCur + (2 * l + 5)))
    (hpCur_bd : pCur + (2 * l + 5) < 2 ^ w)
    (hrl : 36 + (66 * w + 700 * l + 408) ≤ remL) :
    ∃ wm8 rem8,
      evalMemStmt w R A u Dc
        (mSeqList
          [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .mul sTmp1 sGIdx sConst6, .binOp .add sGRec sGStart sTmp1,
            .loadInd sIn1 sGRec, .binOp .add sTmp1 sGRec sConst1, .loadInd sIn2 sTmp1,
            mEmitBitsBE ptrSlot sIn1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
            mEmitBitsBE ptrSlot sIn2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2 ])
        wmL om (remL - 36) = some (wm8, om, rem8) ∧
      remL - (66 * w + 700 * l + 444) ≤ rem8 ∧
      wm8 ptrSlot = pCur + (2 * l + 1) ∧
      wm8 sGRec = gs0 + 6 * j0 ∧ wm8 sConst1 = 1 ∧ wm8 sConst2 = 2 ∧
      (∀ k < 6 * nG, wm8 (gs0 + k) = wmL (gs0 + k)) ∧
      MemBufExt ptrSlot [sGRec, sIn1, sIn2, sInnerIdx, sTmp1, sTmp2]
        ([true] ++ (List.ofFn fun i : Fin l => cur.1.testBit (l - 1 - i.val)) ++
          (List.ofFn fun i : Fin l => cur.2.1.testBit (l - 1 - i.val))) wmL wm8 := by
  have hInj : Function.Injective ([ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG,
      sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 15, i ≠ j →
      ([ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart,
        sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart,
        sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].get j) := fun i j hij => hInj.ne hij
  have hne_0_2 : ptrSlot ≠ sConst1 := hne_s ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_0_8 : ptrSlot ≠ sGRec := hne_s ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_0_9 : ptrSlot ≠ sIn1 := hne_s ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_0_10 : ptrSlot ≠ sIn2 := hne_s ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_0_13 : ptrSlot ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_1_0 : lenSlot ≠ ptrSlot := hne_s ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_1_8 : lenSlot ≠ sGRec := hne_s ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_1_9 : lenSlot ≠ sIn1 := hne_s ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_1_10 : lenSlot ≠ sIn2 := hne_s ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_1_12 : lenSlot ≠ sInnerIdx := hne_s ⟨1, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_1_13 : lenSlot ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_1_14 : lenSlot ≠ sTmp2 := hne_s ⟨1, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_2_0 : sConst1 ≠ ptrSlot := hne_s ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_2_8 : sConst1 ≠ sGRec := hne_s ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_2_9 : sConst1 ≠ sIn1 := hne_s ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_2_10 : sConst1 ≠ sIn2 := hne_s ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_2_12 : sConst1 ≠ sInnerIdx := hne_s ⟨2, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_2_13 : sConst1 ≠ sTmp1 := hne_s ⟨2, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_2_14 : sConst1 ≠ sTmp2 := hne_s ⟨2, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_3_0 : sConst2 ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_8 : sConst2 ≠ sGRec := hne_s ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_3_9 : sConst2 ≠ sIn1 := hne_s ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_3_10 : sConst2 ≠ sIn2 := hne_s ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_3_12 : sConst2 ≠ sInnerIdx := hne_s ⟨3, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_3_13 : sConst2 ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_3_14 : sConst2 ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_4_0 : sConst6 ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_0 : sGIdx ≠ ptrSlot := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_7_0 : sGStart ≠ ptrSlot := hne_s ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_7_13 : sGStart ≠ sTmp1 := hne_s ⟨7, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_8_0 : sGRec ≠ ptrSlot := hne_s ⟨8, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_8_9 : sGRec ≠ sIn1 := hne_s ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_8_10 : sGRec ≠ sIn2 := hne_s ⟨8, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_8_12 : sGRec ≠ sInnerIdx := hne_s ⟨8, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_8_13 : sGRec ≠ sTmp1 := hne_s ⟨8, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_8_14 : sGRec ≠ sTmp2 := hne_s ⟨8, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_9_10 : sIn1 ≠ sIn2 := hne_s ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_9_13 : sIn1 ≠ sTmp1 := hne_s ⟨9, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_10_0 : sIn2 ≠ ptrSlot := hne_s ⟨10, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_10_12 : sIn2 ≠ sInnerIdx := hne_s ⟨10, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_10_13 : sIn2 ≠ sTmp1 := hne_s ⟨10, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_10_14 : sIn2 ≠ sTmp2 := hne_s ⟨10, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_pc : ∀ x ∈ [ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG,
      sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2], pCur ≠ x :=
    fun x hx => by have := hslots_lt x hx; omega
  have h1a := evalMemStmt_mEmitBit (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    (valSlot := sConst1) (hne_0_2) (wm := wmL) (om := om) true (by simp [wm1]) wm1
    (by rw [wmp]; exact hslots_lt ptrSlot (by simp))
    (by rw [wmp]; exact hslots_lt sConst1 (by simp))
    (by rw [wmp]; omega) (remL - 36) (by omega)
  rcases h1a with ⟨wm1a, rem1a, hev1a, hrem1a, hExt1a⟩
  have h1a_p : wm1a ptrSlot = pCur + 1 := by rw [hExt1a.1, wmp]; simp
  have h1a_i : wm1a sGIdx = j0 := by
    rw [hExt1a.2.2 _ hne_5_0 (by simp)
      (by rw [wmp]; intro h; have := hslots_lt sGIdx (by simp); omega), wmi]
  have h1a_6 : wm1a sConst6 = 6 := by
    rw [hExt1a.2.2 _ hne_4_0 (by simp)
      (by rw [wmp]; intro h; have := hslots_lt sConst6 (by simp); omega), wm6]
  have h1a_gs : wm1a sGStart = gs0 := by
    rw [hExt1a.2.2 _ hne_7_0 (by simp)
      (by rw [wmp]; intro h; have := hslots_lt sGStart (by simp); omega), wmgs]
  have h1a_1 : wm1a sConst1 = 1 := by
    rw [hExt1a.2.2 _ hne_2_0 (by simp)
      (by rw [wmp]; intro h; have := hslots_lt sConst1 (by simp); omega), wm1]
  have h1a_2 : wm1a sConst2 = 2 := by
    rw [hExt1a.2.2 _ hne_3_0 (by simp)
      (by rw [wmp]; intro h; have := hslots_lt sConst2 (by simp); omega), wm2]
  have h1a_l : wm1a lenSlot = l := by
    rw [hExt1a.2.2 _ hne_1_0 (by simp)
      (by rw [wmp]; intro h; have := hslots_lt lenSlot (by simp); omega), wml]
  have h1a_gs_mem : ∀ k < 6 * nG, wm1a (gs0 + k) = wmL (gs0 + k) := fun k hk => by
    have hks := hgs_lt_slots k hk
    exact hExt1a.2.2 _ (fun h => hks.1 (by simp [h])) (by simp)
      (by rw [wmp]; simp only [List.length_singleton]; intro ⟨h1_, h2_⟩
          exact hks.2 ⟨h1_, by omega⟩)
  have hev2 : evalMemStmt w R A u Dc (.binOp .mul sTmp1 sGIdx sConst6) wm1a om rem1a =
      some (Function.update wm1a sTmp1 (j0 * 6), om, rem1a - (66 * w + 72)) := by
    simp only [evalMemStmt, if_neg (show ¬ rem1a < 66 * w + 72 by omega), h1a_i, h1a_6,
      evalMemBinOp, if_pos (⟨by omega, by
        have : 2 ^ 3 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega⟩ : j0 * 6 < 2 ^ w ∧ 6 < 2 ^ (w - 1))]
  set wm2_v := Function.update wm1a sTmp1 (j0 * 6)
  set rem2 := rem1a - (66 * w + 72)
  have hev3 : evalMemStmt w R A u Dc (.binOp .add sGRec sGStart sTmp1) wm2_v om rem2 =
      some (Function.update wm2_v sGRec (gs0 + 6 * j0), om, rem2 - 42) := by
    have h2gs : wm2_v sGStart = gs0 := by
      dsimp only [wm2_v]; rw [Function.update_of_ne hne_7_13, h1a_gs]
    simp only [evalMemStmt, if_neg (show ¬ rem2 < 42 by omega), h2gs,
      show wm2_v sTmp1 = j0 * 6 by simp [wm2_v],
      evalMemBinOp_add_eq (by omega : gs0 + j0 * 6 < 2 ^ w),
      show gs0 + j0 * 6 = gs0 + 6 * j0 by ring]
  set wm3 := Function.update wm2_v sGRec (gs0 + 6 * j0)
  set rem3 := rem2 - 42
  have h3_rec : wm3 sGRec = gs0 + 6 * j0 := by simp [wm3]
  have h3_gs : ∀ k < 6 * nG, wm3 (gs0 + k) = wmL (gs0 + k) := fun k hk => by
    have hks := (hgs_lt_slots k hk).1
    simp only [wm3, wm2_v]
    rw [Function.update_of_ne (fun h => hks (by simp [h])),
      Function.update_of_ne (fun h => hks (by simp [h])), h1a_gs_mem k hk]
  have hev4 : evalMemStmt w R A u Dc (.loadInd sIn1 sGRec) wm3 om rem3 =
      some (Function.update wm3 sIn1 cur.1, om, rem3 - 30) := by
    simp [evalMemStmt, show ¬ rem3 < 30 by omega, h3_rec, h3_gs (6 * j0) (by omega), hcur_0]
  set wm4 := Function.update wm3 sIn1 cur.1
  set rem4 := rem3 - 30
  have h4_rec : wm4 sGRec = gs0 + 6 * j0 := by
    dsimp only [wm4]; rw [Function.update_of_ne hne_8_9, h3_rec]
  have h4_1 : wm4 sConst1 = 1 := by
    dsimp only [wm4, wm3, wm2_v]
    rw [Function.update_of_ne hne_2_9, Function.update_of_ne hne_2_8,
      Function.update_of_ne hne_2_13, h1a_1]
  have hev5 : evalMemStmt w R A u Dc (.binOp .add sTmp1 sGRec sConst1) wm4 om rem4 =
      some (Function.update wm4 sTmp1 (gs0 + 6 * j0 + 1), om, rem4 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem4 < 42 by omega), h4_rec, h4_1,
      evalMemBinOp_add_eq (by omega : gs0 + 6 * j0 + 1 < 2 ^ w)]
  set wm5 := Function.update wm4 sTmp1 (gs0 + 6 * j0 + 1)
  set rem5 := rem4 - 42
  have h5_gs1 : wm5 (gs0 + 6 * j0 + 1) = cur.2.1 := by
    have h1 := (hgs_lt_slots (6 * j0 + 1) (by omega)).1
    have h1' : gs0 + 6 * j0 + 1 ∉ [ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx,
        sNumG, sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2] := by
      simpa [Nat.add_assoc] using h1
    dsimp only [wm5, wm4]
    rw [Function.update_of_ne (fun h => h1' (by simp [h])),
      Function.update_of_ne (fun h => h1' (by simp [h])),
      show gs0 + 6 * j0 + 1 = gs0 + (6 * j0 + 1) by omega,
      h3_gs (6 * j0 + 1) (by omega), ← Nat.add_assoc, hcur_1]
  have hev6 : evalMemStmt w R A u Dc (.loadInd sIn2 sTmp1) wm5 om rem5 =
      some (Function.update wm5 sIn2 cur.2.1, om, rem5 - 30) := by
    simp [evalMemStmt, show ¬ rem5 < 30 by omega,
      show wm5 sTmp1 = gs0 + 6 * j0 + 1 by simp [wm5], h5_gs1]
  set wm6_v := Function.update wm5 sIn2 cur.2.1
  set rem6 := rem5 - 30
  have h6_p : wm6_v ptrSlot = pCur + 1 := by
    simp [wm6_v, wm5, wm4, wm3, wm2_v,
      Function.update_of_ne hne_0_10, Function.update_of_ne hne_0_13,
      Function.update_of_ne hne_0_9, Function.update_of_ne hne_0_8, h1a_p]
  have h6_in1 : wm6_v sIn1 = cur.1 := by
    dsimp only [wm6_v, wm5]
    rw [Function.update_of_ne hne_9_10, Function.update_of_ne hne_9_13]; simp [wm4]
  have h6_in2 : wm6_v sIn2 = cur.2.1 := by simp [wm6_v]
  have h6_l : wm6_v lenSlot = l := by
    simp [wm6_v, wm5, wm4, wm3, wm2_v,
      Function.update_of_ne hne_1_10, Function.update_of_ne hne_1_13,
      Function.update_of_ne hne_1_9, Function.update_of_ne hne_1_8, h1a_l]
  have h6_1 : wm6_v sConst1 = 1 := by
    dsimp only [wm6_v, wm5]
    rw [Function.update_of_ne hne_2_10, Function.update_of_ne hne_2_13, h4_1]
  have h6_2 : wm6_v sConst2 = 2 := by
    simp [wm6_v, wm5, wm4, wm3, wm2_v,
      Function.update_of_ne hne_3_10, Function.update_of_ne hne_3_13,
      Function.update_of_ne hne_3_9, Function.update_of_ne hne_3_8, h1a_2]
  have h6_rec : wm6_v sGRec = gs0 + 6 * j0 := by
    dsimp only [wm6_v, wm5]
    rw [Function.update_of_ne hne_8_10, Function.update_of_ne hne_8_13, h4_rec]
  have hExt6 : MemBufExt ptrSlot [sGRec, sIn1, sIn2, sTmp1] [true] wmL wm6_v := by
    refine ⟨by rw [h6_p, wmp]; simp, fun k hk => ?_, fun a ha hsc har => ?_⟩
    · have hk0 : k = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at hk; exact hk
      subst hk0; rw [wmp, Nat.add_zero]
      change wm6_v pCur = 1
      have hpc_in : pCur ∉ [sGRec, sIn1, sIn2, sTmp1] := fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h <;> exact hne_pc _ (by simp) h
      simp only [wm6_v, wm5, wm4, wm3, wm2_v]
      rw [Function.update_of_ne (fun h => hpc_in (by simp [h])),
        Function.update_of_ne (fun h => hpc_in (by simp [h])),
        Function.update_of_ne (fun h => hpc_in (by simp [h])),
        Function.update_of_ne (fun h => hpc_in (by simp [h])),
        Function.update_of_ne (fun h => hpc_in (by simp [h]))]
      rw [← wmp]; simpa using hExt1a.2.1 0 (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hsc
      have hne_c : a ≠ pCur := fun h => by apply har; rw [h, wmp]; exact ⟨le_rfl, by simp⟩
      simp only [wm6_v, wm5, wm4, wm3, wm2_v]
      rw [Function.update_of_ne hsc.2.2.1, Function.update_of_ne hsc.2.2.2,
        Function.update_of_ne hsc.2.1, Function.update_of_ne hsc.1,
        Function.update_of_ne hsc.2.2.2]
      exact hExt1a.2.2 a ha (by simp) har
  have hDisjI1 : [ptrSlot, sIn1, lenSlot, sConst1, sInnerIdx, sTmp1, sTmp2].Nodup :=
    nodup_get_fin hDisj 15 rfl [0, 9, 1, 2, 12, 13, 14] (by decide)
  have hbe1 := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot sIn1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2 hDisjI1 (by omega)
    wm6_v om cur.1 l hl_w hcur_in_w.1 h6_in1 h6_l h6_1
    (fun y hy => by
      rw [h6_p]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by rw [h6_p]; omega) rem6 (by omega)
  rcases hbe1 with ⟨wm7, rem7, hev7, hrem7, hExt7⟩
  have h7_p : wm7 ptrSlot = pCur + 1 + l := by rw [hExt7.1, h6_p]; simp
  have hDisjI2 : [ptrSlot, sIn2, lenSlot, sConst1, sInnerIdx, sTmp1, sTmp2].Nodup :=
    nodup_get_fin hDisj 15 rfl [0, 10, 1, 2, 12, 13, 14] (by decide)
  have hbe2 := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot sIn2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2 hDisjI2 (by omega)
    wm7 om cur.2.1 l hl_w hcur_in_w.2
    (by rw [hExt7.2.2 _ hne_10_0 (by simp [hne_10_12, hne_10_13, hne_10_14])
      (by rw [h6_p]; intro h; have := hslots_lt sIn2 (by simp); omega)]; exact h6_in2)
    (by rw [hExt7.2.2 _ hne_1_0 (by simp [hne_1_12, hne_1_13, hne_1_14])
      (by rw [h6_p]; intro h; have := hslots_lt lenSlot (by simp); omega)]; exact h6_l)
    (by rw [hExt7.2.2 _ hne_2_0 (by simp [hne_2_12, hne_2_13, hne_2_14])
      (by rw [h6_p]; intro h; have := hslots_lt sConst1 (by simp); omega)]; exact h6_1)
    (fun y hy => by
      rw [h7_p]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by rw [h7_p]; omega) rem7 (by omega)
  rcases hbe2 with ⟨wm8, rem8, hev8, hrem8, hExt8⟩
  have hm1 := memBufExt_trans (sc := [sGRec, sIn1, sIn2, sInnerIdx, sTmp1, sTmp2])
    hExt6 hExt7
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    (fun y hy => by
      rw [wmp]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp)
      omega)
    (by rw [wmp]; exact hslots_lt ptrSlot (by simp))
  have hm2 := memBufExt_trans (sc := [sGRec, sIn1, sIn2, sInnerIdx, sTmp1, sTmp2])
    hm1 hExt8 (fun x hx => hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    (fun y hy => by
      rw [wmp]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp)
      omega)
    (by rw [wmp]; exact hslots_lt ptrSlot (by simp))
  have hm2_len : ([true] ++ (List.ofFn fun i : Fin l => cur.1.testBit (l - 1 - i.val)) ++
      (List.ofFn fun i : Fin l => cur.2.1.testBit (l - 1 - i.val))).length = 2 * l + 1 := by
    simp; omega
  have h8_p : wm8 ptrSlot = pCur + (2 * l + 1) := by rw [hm2.1, hm2_len, wmp]
  have h8_pres : ∀ x, x ≠ ptrSlot → x ∉ [sGRec, sIn1, sIn2, sInnerIdx, sTmp1, sTmp2] →
      ¬ (pCur ≤ x ∧ x < pCur + (2 * l + 1)) → wm8 x = wmL x := fun x hx hsc har =>
    hm2.2.2 x hx (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hsc ⊢
      exact ⟨hsc.1, hsc.2.1, hsc.2.2.1, hsc.2.2.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2⟩)
      (by rw [wmp, hm2_len]; exact har)
  have h8_rec : wm8 sGRec = gs0 + 6 * j0 := by
    rw [hExt8.2.2 _ hne_8_0 (by simp [hne_8_12, hne_8_13, hne_8_14])
      (by rw [h7_p]; intro h; have := hslots_lt sGRec (by simp); omega),
      hExt7.2.2 _ hne_8_0 (by simp [hne_8_12, hne_8_13, hne_8_14])
      (by rw [h6_p]; intro h; have := hslots_lt sGRec (by simp); omega), h6_rec]
  have h8_1 : wm8 sConst1 = 1 := by
    rw [h8_pres _ hne_2_0 (by simp [hne_2_8, hne_2_9, hne_2_10, hne_2_12, hne_2_13, hne_2_14])
      (by intro h; have := hslots_lt sConst1 (by simp); omega), wm1]
  have h8_2 : wm8 sConst2 = 2 := by
    rw [h8_pres _ hne_3_0 (by simp [hne_3_8, hne_3_9, hne_3_10, hne_3_12, hne_3_13, hne_3_14])
      (by intro h; have := hslots_lt sConst2 (by simp); omega), wm2]
  have h8_gs : ∀ k < 6 * nG, wm8 (gs0 + k) = wmL (gs0 + k) := fun k hk => by
    have hks := hgs_lt_slots k hk
    exact h8_pres _ (fun h => hks.1 (by simp [h]))
      (fun h => hks.1 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h <;> simp [h]))
      (fun ⟨h1_, h2_⟩ => hks.2 ⟨h1_, by omega⟩)
  refine ⟨wm8, rem8, ?_, by omega, h8_p, h8_rec, h8_1, h8_2, h8_gs, ?_⟩
  · have h2_8 : evalMemStmt w R A u Dc
        (mSeqList
          [ .binOp .mul sTmp1 sGIdx sConst6, .binOp .add sGRec sGStart sTmp1,
            .loadInd sIn1 sGRec, .binOp .add sTmp1 sGRec sConst1, .loadInd sIn2 sTmp1,
            mEmitBitsBE ptrSlot sIn1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
            mEmitBitsBE ptrSlot sIn2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2 ])
        wm1a om rem1a = some (wm8, om, rem8) := by
      dsimp only [mSeqList]
      rw [evalMemStmt_seq_of_eq hev2 (Nat.sub_le _ _),
        evalMemStmt_seq_of_eq hev3 (Nat.sub_le _ _),
        evalMemStmt_seq_of_eq hev4 (Nat.sub_le _ _),
        evalMemStmt_seq_of_eq hev5 (Nat.sub_le _ _),
        evalMemStmt_seq_of_eq hev6 (Nat.sub_le _ _),
        evalMemStmt_seq_of_eq hev7 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev7),
        hev8]
    dsimp only [mEmitBit, mSeqList] at hev1a ⊢
    exact evalMemStmt_seq_assoc hev1a h2_8
  · simpa only [List.append_assoc] using hm2

private lemma memLibGateBits_tail_eq (l : ℕ) (cur : ℕ × ℕ × Bool × Bool × Bool × Bool) :
    (memLibGateBits l cur)[2 * l + 1]'(by rw [memLibGateBits_length]; omega) = cur.2.2.1 ∧
    (memLibGateBits l cur)[2 * l + 2]'(by rw [memLibGateBits_length]; omega) = cur.2.2.2.1 ∧
    (memLibGateBits l cur)[2 * l + 3]'(by rw [memLibGateBits_length]; omega) =
      cur.2.2.2.2.1 ∧
    (memLibGateBits l cur)[2 * l + 4]'(by rw [memLibGateBits_length]; omega) =
      cur.2.2.2.2.2 := by
  unfold memLibGateBits memBitsBE
  have hlen : ([true] ++ (List.ofFn fun i : Fin l => cur.1.testBit (l - 1 - i.val)) ++
      (List.ofFn fun i : Fin l => cur.2.1.testBit (l - 1 - i.val))).length = 2 * l + 1 := by
    simp; omega
  have hidx : ∀ (xs : List Bool) {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length),
      i = j → xs[i]'hi = xs[j]'hj := by
    intro xs i j hi hj hij; subst hij; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.getElem_append_right (by omega)]
    exact hidx [cur.2.2.1, cur.2.2.2.1, cur.2.2.2.2.1, cur.2.2.2.2.2]
      (by simp only [List.length_cons, List.length_nil, hlen]; omega)
      (by decide : 0 < 4) (by rw [hlen]; omega)
  · rw [List.getElem_append_right (by omega)]
    exact hidx [cur.2.2.1, cur.2.2.2.1, cur.2.2.2.2.1, cur.2.2.2.2.2]
      (by simp only [List.length_cons, List.length_nil, hlen]; omega)
      (by decide : 1 < 4) (by rw [hlen]; omega)
  · rw [List.getElem_append_right (by omega)]
    exact hidx [cur.2.2.1, cur.2.2.2.1, cur.2.2.2.2.1, cur.2.2.2.2.2]
      (by simp only [List.length_cons, List.length_nil, hlen]; omega)
      (by decide : 2 < 4) (by rw [hlen]; omega)
  · rw [List.getElem_append_right (by omega)]
    exact hidx [cur.2.2.1, cur.2.2.2.1, cur.2.2.2.2.1, cur.2.2.2.2.2]
      (by simp only [List.length_cons, List.length_nil, hlen]; omega)
      (by decide : 3 < 4) (by rw [hlen]; omega)

private lemma evalMemStmt_mEmitLibCktBody_step {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot lenSlot sConst1 sConst2 sConst6 sGIdx sNumG sGStart sGRec
      sIn1 sIn2 sTT sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart, sGRec,
      sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 4 ≤ w) (wmL om : ℕ → ℕ) (gs0 nG l pCur j0 d remL : ℕ)
    (cur : ℕ × ℕ × Bool × Bool × Bool × Bool)
    (hj : j0 < nG) (hl_w : l < w) (hgs_w : gs0 + 6 * nG < 2 ^ w)
    (hcur_in_w : cur.1 < 2 ^ w ∧ cur.2.1 < 2 ^ w)
    (wmi : wmL sGIdx = j0) (wmp : wmL ptrSlot = pCur)
    (wmgs : wmL sGStart = gs0) (_wmng : wmL sNumG = nG)
    (wml : wmL lenSlot = l) (wm1 : wmL sConst1 = 1) (wm2 : wmL sConst2 = 2)
    (wm6 : wmL sConst6 = 6)
    (hcur_m : wmL (gs0 + 6 * j0) = cur.1 ∧ wmL (gs0 + 6 * j0 + 1) = cur.2.1 ∧
      wmL (gs0 + 6 * j0 + 2) = (if cur.2.2.1 then 1 else 0) ∧
      wmL (gs0 + 6 * j0 + 3) = (if cur.2.2.2.1 then 1 else 0) ∧
      wmL (gs0 + 6 * j0 + 4) = (if cur.2.2.2.2.1 then 1 else 0) ∧
      wmL (gs0 + 6 * j0 + 5) = (if cur.2.2.2.2.2 then 1 else 0))
    (hslots_lt : ∀ x ∈ [ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart,
      sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2], x < pCur)
    (hgs_lt_slots : ∀ k < 6 * nG,
      gs0 + k ∉ [ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart,
        sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2] ∧
      ¬ (pCur ≤ gs0 + k ∧ gs0 + k < pCur + (2 * l + 5)))
    (hpCur_bd : pCur + (2 * l + 5) < 2 ^ w)
    (hrl : 40 + (100 * w + 700 * l + 1200) + (100 * w + 700 * l + 1200) * d ≤ remL) :
    ∃ wm9 rem9,
      evalMemStmt w R A u Dc
        (mSeqList
          [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .mul sTmp1 sGIdx sConst6, .binOp .add sGRec sGStart sTmp1,
            .loadInd sIn1 sGRec, .binOp .add sTmp1 sGRec sConst1, .loadInd sIn2 sTmp1,
            mEmitBitsBE ptrSlot sIn1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
            mEmitBitsBE ptrSlot sIn2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
            .binOp .add sGRec sGRec sConst2, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
            .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
            .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
            .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
            .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sGIdx sGIdx sConst1 ])
        wmL om (remL - 36) = some (wm9, om, rem9) ∧
      remL - (100 * w + 700 * l + 1200) + 30 ≤ rem9 ∧
      40 + (100 * w + 700 * l + 1200) * d ≤ rem9 - 30 ∧
      wm9 sGIdx = j0 + 1 ∧
      MemBufExt ptrSlot [sGIdx, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2]
        (memLibGateBits l cur) wmL wm9 := by
  have hInj : Function.Injective ([ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG,
      sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 15, i ≠ j →
      ([ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart,
        sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart,
        sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].get j) := fun i j hij => hInj.ne hij
  have hne_0_5 : ptrSlot ≠ sGIdx := hne_s ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_0_11 : ptrSlot ≠ sTT := hne_s ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_2_0 : sConst1 ≠ ptrSlot := hne_s ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_2_8 : sConst1 ≠ sGRec := hne_s ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_2_11 : sConst1 ≠ sTT := hne_s ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_3_0 : sConst2 ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_8 : sConst2 ≠ sGRec := hne_s ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_3_11 : sConst2 ≠ sTT := hne_s ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_5_0 : sGIdx ≠ ptrSlot := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_8 : sGIdx ≠ sGRec := hne_s ⟨5, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_5_9 : sGIdx ≠ sIn1 := hne_s ⟨5, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_5_10 : sGIdx ≠ sIn2 := hne_s ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_5_11 : sGIdx ≠ sTT := hne_s ⟨5, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_5_12 : sGIdx ≠ sInnerIdx := hne_s ⟨5, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_5_13 : sGIdx ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_5_14 : sGIdx ≠ sTmp2 := hne_s ⟨5, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_8_0 : sGRec ≠ ptrSlot := hne_s ⟨8, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_8_11 : sGRec ≠ sTT := hne_s ⟨8, by decide⟩ ⟨11, by decide⟩ (by decide)
  have h_in := evalMemStmt_mEmitLibCktBody_step_in (w := w) (R := R) (A := A) (u := u)
    (Dc := Dc) ptrSlot lenSlot sConst1 sConst2 sConst6
    sGIdx sNumG sGStart sGRec sIn1 sIn2 sTT sInnerIdx sTmp1 sTmp2 hDisj hw wmL om gs0 nG l
    pCur j0 remL cur hj hl_w hgs_w hcur_in_w wmi wmp wmgs wml wm1 wm2 wm6 hcur_m.1
    hcur_m.2.1 hslots_lt hgs_lt_slots hpCur_bd (by omega)
  rcases h_in with ⟨wm8, rem8, hev1_8, hrem8, h8_p, h8_rec, h8_1, h8_2, h8_gs, hm2⟩
  have hm2_len : ([true] ++ (List.ofFn fun i : Fin l => cur.1.testBit (l - 1 - i.val)) ++
      (List.ofFn fun i : Fin l => cur.2.1.testBit (l - 1 - i.val))).length = 2 * l + 1 := by
    simp; omega
  have h8_pres : ∀ x, x ≠ ptrSlot → x ∉ [sGRec, sIn1, sIn2, sInnerIdx, sTmp1, sTmp2] →
      ¬ (pCur ≤ x ∧ x < pCur + (2 * l + 1)) → wm8 x = wmL x := fun x hx hsc har =>
    hm2.2.2 x hx (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hsc ⊢
      exact ⟨hsc.1, hsc.2.1, hsc.2.2.1, hsc.2.2.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2⟩)
      (by rw [wmp, hm2_len]; exact har)
  have hp_lt_pc : ptrSlot < pCur := hslots_lt ptrSlot (by simp)
  have hc1_lt_pc : sConst1 < pCur := hslots_lt sConst1 (by simp)
  have hc2_lt_pc : sConst2 < pCur := hslots_lt sConst2 (by simp)
  have hrec_lt_pc : sGRec < pCur := hslots_lt sGRec (by simp)
  have htt_lt_pc : sTT < pCur := hslots_lt sTT (by simp)
  have hi_lt_pc : sGIdx < pCur := hslots_lt sGIdx (by simp)
  have hTT4 := evalMemStmt_mEmitLibCktBody_tt4 (w := w) (R := R) (A := A) (u := u)
    (Dc := Dc) ptrSlot sConst1 sConst2 sGRec sTT hne_0_11 hne_2_0 hne_2_8 hne_2_11 hne_3_0
    hne_3_8 hne_3_11 hne_8_0 hne_8_11 (pCur + (2 * l + 1)) (gs0 + 6 * j0)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun d hd => by
      have := (hgs_lt_slots (6 * j0 + d) (by omega)).1
      rw [Nat.add_assoc]; exact fun h => this (by simp [h]))
    (fun d hd => by
      have := (hgs_lt_slots (6 * j0 + d) (by omega)).1
      rw [Nat.add_assoc]; exact fun h => this (by simp [h]))
    (fun d hd => by
      have := (hgs_lt_slots (6 * j0 + d) (by omega)).1
      rw [Nat.add_assoc]; exact fun h => this (by simp [h]))
    (fun d hd ⟨h1_, h2_⟩ => (hgs_lt_slots (6 * j0 + d) (by omega)).2 ⟨by omega, by omega⟩)
    wm8 om rem8 cur.2.2.1 cur.2.2.2.1 cur.2.2.2.2.1 cur.2.2.2.2.2
    h8_p h8_rec h8_1 h8_2
    (by rw [Nat.add_assoc, h8_gs (6 * j0 + 2) (by omega), ← Nat.add_assoc]; exact hcur_m.2.2.1)
    (by rw [Nat.add_assoc, h8_gs (6 * j0 + 3) (by omega), ← Nat.add_assoc]
        exact hcur_m.2.2.2.1)
    (by rw [Nat.add_assoc, h8_gs (6 * j0 + 4) (by omega), ← Nat.add_assoc]
        exact hcur_m.2.2.2.2.1)
    (by rw [Nat.add_assoc, h8_gs (6 * j0 + 5) (by omega), ← Nat.add_assoc]
        exact hcur_m.2.2.2.2.2)
    (by omega) (by omega) (by omega)
  rcases hTT4 with ⟨wmT3, remT3, hevTT4, hremTT4, hT3p, hT0v, hT1v, hT2v, hT3v, hT3o_all⟩
  have hT3_i : wmT3 sGIdx = j0 := by
    rw [hT3o_all _ hne_5_0 hne_5_8 hne_5_11 (by omega),
      h8_pres _ hne_5_0 (by simp [hne_5_8, hne_5_9, hne_5_10, hne_5_12, hne_5_13, hne_5_14])
        (by omega), wmi]
  have hT3_1 : wmT3 sConst1 = 1 := by
    rw [hT3o_all _ hne_2_0 hne_2_8 hne_2_11 (by omega), h8_1]
  have hev_inc : evalMemStmt w R A u Dc (.binOp .add sGIdx sGIdx sConst1) wmT3 om remT3 =
      some (Function.update wmT3 sGIdx (j0 + 1), om, remT3 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ remT3 < 42 by omega), hT3_i, hT3_1,
      evalMemBinOp_add_eq (by omega : j0 + 1 < 2 ^ w)]
  set wm9 := Function.update wmT3 sGIdx (j0 + 1)
  set rem9 := remT3 - 42
  have hExtGate : MemBufExt ptrSlot [sGIdx, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2]
      (memLibGateBits l cur) wmL wm9 := by
    refine ⟨by
        dsimp only [wm9]
        rw [Function.update_of_ne hne_0_5, hT3p, memLibGateBits_length, wmp]; ring,
      fun k hk => ?_, fun a ha hsc har => ?_⟩
    · rw [memLibGateBits_length] at hk
      have hne_i : wmL ptrSlot + k ≠ sGIdx := by rw [wmp]; omega
      dsimp only [wm9]
      rw [Function.update_of_ne hne_i, wmp]
      by_cases hk1 : k < 2 * l + 1
      · have hk_eq := hm2.2.1 k (by rw [hm2_len]; exact hk1)
        rw [wmp] at hk_eq
        rw [hT3o_all _ (by omega) (by omega) (by omega) (by omega), hk_eq]
        have hm2_eq : ([true] ++ (List.ofFn fun i : Fin l => cur.1.testBit (l - 1 - i.val)) ++
            (List.ofFn fun i : Fin l => cur.2.1.testBit (l - 1 - i.val)))[k]'(by
              simpa only [hm2_len] using hk1) = (memLibGateBits l cur)[k]'(by
                rw [memLibGateBits_length]; omega) := by
          unfold memLibGateBits memBitsBE
          exact (List.getElem_append_left (by simpa only [hm2_len] using hk1)).symm
        rw [hm2_eq]
      · have hk_off : k = 2 * l + 1 ∨ k = 2 * l + 2 ∨ k = 2 * l + 3 ∨ k = 2 * l + 4 := by omega
        have h_tail := memLibGateBits_tail_eq l cur
        rcases hk_off with rfl | rfl | rfl | rfl
        · rw [show pCur + (2 * l + 1) = (pCur + (2 * l + 1)) + 0 by omega, hT0v, h_tail.1]
        · rw [show pCur + (2 * l + 2) = (pCur + (2 * l + 1)) + 1 by omega, hT1v, h_tail.2.1]
        · rw [show pCur + (2 * l + 3) = (pCur + (2 * l + 1)) + 2 by omega, hT2v, h_tail.2.2.1]
        · rw [show pCur + (2 * l + 4) = (pCur + (2 * l + 1)) + 3 by omega, hT3v, h_tail.2.2.2]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hsc
      rw [memLibGateBits_length] at har
      dsimp only [wm9]
      rw [Function.update_of_ne hsc.1,
        hT3o_all a ha hsc.2.1 hsc.2.2.2.2.1 (by rw [wmp] at har; omega),
        h8_pres a ha (by simp [hsc]) (by rw [wmp] at har; omega)]
  have htail : evalMemStmt w R A u Dc
      (mSeqList
        [ .binOp .add sGRec sGRec sConst2, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
          .binOp .add ptrSlot ptrSlot sConst1,
          .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
          .binOp .add ptrSlot ptrSlot sConst1,
          .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
          .binOp .add ptrSlot ptrSlot sConst1,
          .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
          .binOp .add ptrSlot ptrSlot sConst1,
          .binOp .add sGIdx sGIdx sConst1 ])
      wm8 om rem8 = some (wm9, om, rem9) :=
    evalMemStmt_mSeqList_append _ _ (by simp) (by simp) hevTT4 hev_inc
  have hbody : evalMemStmt w R A u Dc
      (mSeqList
        [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
          .binOp .mul sTmp1 sGIdx sConst6, .binOp .add sGRec sGStart sTmp1,
          .loadInd sIn1 sGRec, .binOp .add sTmp1 sGRec sConst1, .loadInd sIn2 sTmp1,
          mEmitBitsBE ptrSlot sIn1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
          mEmitBitsBE ptrSlot sIn2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
          .binOp .add sGRec sGRec sConst2, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
          .binOp .add ptrSlot ptrSlot sConst1,
          .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
          .binOp .add ptrSlot ptrSlot sConst1,
          .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
          .binOp .add ptrSlot ptrSlot sConst1,
          .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
          .binOp .add ptrSlot ptrSlot sConst1,
          .binOp .add sGIdx sGIdx sConst1 ])
      wmL om (remL - 36) = some (wm9, om, rem9) :=
    evalMemStmt_mSeqList_append _ _ (by simp) (by simp) hev1_8 htail
  exact ⟨wm9, rem9, hbody, by omega, by omega, by simp [wm9], hExtGate⟩

private lemma evalMemStmt_mEmitLibCktBody {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot lenSlot sConst1 sConst2 sConst6 sGIdx sNumG sGStart sGRec
      sIn1 sIn2 sTT sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart, sGRec,
      sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 4 ≤ w) (wm om : ℕ → ℕ) (gs0 nG l : ℕ)
    (gs : Fin nG → ℕ × ℕ × Bool × Bool × Bool × Bool) (hl_w : l < w)
    (hS_ng : wm sNumG = nG) (hS_gs : wm sGStart = gs0) (hS_l : wm lenSlot = l)
    (hS_1 : wm sConst1 = 1) (hS_2 : wm sConst2 = 2) (hS_6 : wm sConst6 = 6)
    (hgs_w : gs0 + 6 * nG < 2 ^ w)
    (hgs_in_w : ∀ j : Fin nG, (gs j).1 < 2 ^ w ∧ (gs j).2.1 < 2 ^ w)
    (hgs_mem : ∀ j : Fin nG,
      wm (gs0 + 6 * j.val) = (gs j).1 ∧
      wm (gs0 + 6 * j.val + 1) = (gs j).2.1 ∧
      wm (gs0 + 6 * j.val + 2) = (if (gs j).2.2.1 then 1 else 0) ∧
      wm (gs0 + 6 * j.val + 3) = (if (gs j).2.2.2.1 then 1 else 0) ∧
      wm (gs0 + 6 * j.val + 4) = (if (gs j).2.2.2.2.1 then 1 else 0) ∧
      wm (gs0 + 6 * j.val + 5) = (if (gs j).2.2.2.2.2 then 1 else 0))
    (hslots_lt : ∀ x ∈ [ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart,
      sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2], x < wm ptrSlot)
    (hgs_lt_slots : ∀ k < 6 * nG,
      gs0 + k ∉ [ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart,
        sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2] ∧
      ¬ (wm ptrSlot ≤ gs0 + k ∧ gs0 + k < wm ptrSlot + (nG * (2 * l + 5) + 1)))
    (hp_w : wm ptrSlot + (nG * (2 * l + 5) + 1) < 2 ^ w)
    (rem : ℕ) (hrem : 180 + (100 * w + 700 * l + 1200) * nG ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mSeqList
          [ .setConst sGIdx 0,
            .whileLt sGIdx sNumG
              (mSeqList
                [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
                  .binOp .mul sTmp1 sGIdx sConst6, .binOp .add sGRec sGStart sTmp1,
                  .loadInd sIn1 sGRec, .binOp .add sTmp1 sGRec sConst1, .loadInd sIn2 sTmp1,
                  mEmitBitsBE ptrSlot sIn1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  mEmitBitsBE ptrSlot sIn2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  .binOp .add sGRec sGRec sConst2, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  .binOp .add sGIdx sGIdx sConst1 ]),
            .setConst sTmp1 0, .storeInd ptrSlot sTmp1,
            .binOp .add ptrSlot ptrSlot sConst1 ])
        wm om rem = some (wm', om, rem') ∧
      rem - (180 + (100 * w + 700 * l + 1200) * nG) ≤ rem' ∧
      MemBufExt ptrSlot [sGIdx, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2]
        ((List.finRange nG).flatMap (fun j => memLibGateBits l (gs j)) ++ [false]) wm wm' := by
  have hInj : Function.Injective ([ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG,
      sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 15, i ≠ j →
      ([ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart,
        sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart,
        sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].get j) := fun i j hij => hInj.ne hij
  have hne_0_2 : ptrSlot ≠ sConst1 := hne_s ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne_0_5 : ptrSlot ≠ sGIdx := hne_s ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_0_8 : ptrSlot ≠ sGRec := hne_s ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_0_9 : ptrSlot ≠ sIn1 := hne_s ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_0_10 : ptrSlot ≠ sIn2 := hne_s ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_0_11 : ptrSlot ≠ sTT := hne_s ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_0_13 : ptrSlot ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_1_0 : lenSlot ≠ ptrSlot := hne_s ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_1_5 : lenSlot ≠ sGIdx := hne_s ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_1_8 : lenSlot ≠ sGRec := hne_s ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_1_9 : lenSlot ≠ sIn1 := hne_s ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_1_10 : lenSlot ≠ sIn2 := hne_s ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_1_11 : lenSlot ≠ sTT := hne_s ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_1_12 : lenSlot ≠ sInnerIdx := hne_s ⟨1, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_1_13 : lenSlot ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_1_14 : lenSlot ≠ sTmp2 := hne_s ⟨1, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_2_0 : sConst1 ≠ ptrSlot := hne_s ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_2_5 : sConst1 ≠ sGIdx := hne_s ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_2_8 : sConst1 ≠ sGRec := hne_s ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_2_9 : sConst1 ≠ sIn1 := hne_s ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_2_10 : sConst1 ≠ sIn2 := hne_s ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_2_11 : sConst1 ≠ sTT := hne_s ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_2_12 : sConst1 ≠ sInnerIdx := hne_s ⟨2, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_2_13 : sConst1 ≠ sTmp1 := hne_s ⟨2, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_2_14 : sConst1 ≠ sTmp2 := hne_s ⟨2, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_3_0 : sConst2 ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_5 : sConst2 ≠ sGIdx := hne_s ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_3_8 : sConst2 ≠ sGRec := hne_s ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_3_9 : sConst2 ≠ sIn1 := hne_s ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_3_10 : sConst2 ≠ sIn2 := hne_s ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_3_11 : sConst2 ≠ sTT := hne_s ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_3_12 : sConst2 ≠ sInnerIdx := hne_s ⟨3, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_3_13 : sConst2 ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_3_14 : sConst2 ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_4_0 : sConst6 ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_5 : sConst6 ≠ sGIdx := hne_s ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_4_8 : sConst6 ≠ sGRec := hne_s ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_4_9 : sConst6 ≠ sIn1 := hne_s ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_4_10 : sConst6 ≠ sIn2 := hne_s ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_4_11 : sConst6 ≠ sTT := hne_s ⟨4, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_4_12 : sConst6 ≠ sInnerIdx := hne_s ⟨4, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_4_13 : sConst6 ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_4_14 : sConst6 ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_5_0 : sGIdx ≠ ptrSlot := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_8 : sGIdx ≠ sGRec := hne_s ⟨5, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_5_9 : sGIdx ≠ sIn1 := hne_s ⟨5, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_5_10 : sGIdx ≠ sIn2 := hne_s ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_5_11 : sGIdx ≠ sTT := hne_s ⟨5, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_5_12 : sGIdx ≠ sInnerIdx := hne_s ⟨5, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_5_13 : sGIdx ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_5_14 : sGIdx ≠ sTmp2 := hne_s ⟨5, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_6_0 : sNumG ≠ ptrSlot := hne_s ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_6_5 : sNumG ≠ sGIdx := hne_s ⟨6, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_6_8 : sNumG ≠ sGRec := hne_s ⟨6, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_6_9 : sNumG ≠ sIn1 := hne_s ⟨6, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_6_10 : sNumG ≠ sIn2 := hne_s ⟨6, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_6_11 : sNumG ≠ sTT := hne_s ⟨6, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_6_12 : sNumG ≠ sInnerIdx := hne_s ⟨6, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_6_13 : sNumG ≠ sTmp1 := hne_s ⟨6, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_6_14 : sNumG ≠ sTmp2 := hne_s ⟨6, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_7_0 : sGStart ≠ ptrSlot := hne_s ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_7_5 : sGStart ≠ sGIdx := hne_s ⟨7, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_7_8 : sGStart ≠ sGRec := hne_s ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_7_9 : sGStart ≠ sIn1 := hne_s ⟨7, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_7_10 : sGStart ≠ sIn2 := hne_s ⟨7, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_7_11 : sGStart ≠ sTT := hne_s ⟨7, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_7_12 : sGStart ≠ sInnerIdx := hne_s ⟨7, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_7_13 : sGStart ≠ sTmp1 := hne_s ⟨7, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_7_14 : sGStart ≠ sTmp2 := hne_s ⟨7, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_8_0 : sGRec ≠ ptrSlot := hne_s ⟨8, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_8_9 : sGRec ≠ sIn1 := hne_s ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_8_10 : sGRec ≠ sIn2 := hne_s ⟨8, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_8_11 : sGRec ≠ sTT := hne_s ⟨8, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_8_12 : sGRec ≠ sInnerIdx := hne_s ⟨8, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_8_13 : sGRec ≠ sTmp1 := hne_s ⟨8, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_8_14 : sGRec ≠ sTmp2 := hne_s ⟨8, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_9_10 : sIn1 ≠ sIn2 := hne_s ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_9_13 : sIn1 ≠ sTmp1 := hne_s ⟨9, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_10_0 : sIn2 ≠ ptrSlot := hne_s ⟨10, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_10_12 : sIn2 ≠ sInnerIdx := hne_s ⟨10, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_10_13 : sIn2 ≠ sTmp1 := hne_s ⟨10, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_10_14 : sIn2 ≠ sTmp2 := hne_s ⟨10, by decide⟩ ⟨14, by decide⟩ (by decide)
  have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_lt : 2 < 2 ^ w := by
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h6_lt : 6 < 2 ^ w := by
    have : 2 ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let ptr0 := wm ptrSlot
  have hev0 : evalMemStmt w R A u Dc (.setConst sGIdx 0) wm om rem =
      some (Function.update wm sGIdx 0, om, rem - 18) := by
    simp [evalMemStmt, show ¬ rem < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm0 := Function.update wm sGIdx 0
  set rem0 := rem - 18
  have hExt0 : MemBufExt ptrSlot [sGIdx] [] wm wm0 :=
    ⟨by simp [wm0, Function.update_of_ne (hne_0_5)],
      fun k hk => by simp at hk,
      fun a _ hsc _ => by
        simp only [List.mem_singleton] at hsc; dsimp only [wm0]
        exact Function.update_of_ne hsc _ _⟩
  have hLoop : ∀ (nRem j0 : ℕ) (wmL : ℕ → ℕ) (remL : ℕ),
      j0 ≤ nG → nRem = nG - j0 →
      wmL sGIdx = j0 → wmL ptrSlot = ptr0 + j0 * (2 * l + 5) →
      wmL sNumG = nG → wmL sGStart = gs0 → wmL lenSlot = l →
      wmL sConst1 = 1 → wmL sConst2 = 2 → wmL sConst6 = 6 →
      (∀ j : Fin nG,
        wmL (gs0 + 6 * j.val) = (gs j).1 ∧
        wmL (gs0 + 6 * j.val + 1) = (gs j).2.1 ∧
        wmL (gs0 + 6 * j.val + 2) = (if (gs j).2.2.1 then 1 else 0) ∧
        wmL (gs0 + 6 * j.val + 3) = (if (gs j).2.2.2.1 then 1 else 0) ∧
        wmL (gs0 + 6 * j.val + 4) = (if (gs j).2.2.2.2.1 then 1 else 0) ∧
        wmL (gs0 + 6 * j.val + 5) = (if (gs j).2.2.2.2.2 then 1 else 0)) →
      40 + (100 * w + 700 * l + 1200) * nRem ≤ remL →
      ∃ wmL' remL',
        evalMemStmt w R A u Dc
          (.whileLt sGIdx sNumG
            (mSeqList
              [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
                .binOp .mul sTmp1 sGIdx sConst6, .binOp .add sGRec sGStart sTmp1,
                .loadInd sIn1 sGRec, .binOp .add sTmp1 sGRec sConst1, .loadInd sIn2 sTmp1,
                mEmitBitsBE ptrSlot sIn1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                mEmitBitsBE ptrSlot sIn2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                .binOp .add sGRec sGRec sConst2, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                .binOp .add ptrSlot ptrSlot sConst1,
                .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                .binOp .add ptrSlot ptrSlot sConst1,
                .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                .binOp .add ptrSlot ptrSlot sConst1,
                .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                .binOp .add ptrSlot ptrSlot sConst1,
                .binOp .add sGIdx sGIdx sConst1 ]))
          wmL om remL = some (wmL', om, remL') ∧
        remL - (40 + (100 * w + 700 * l + 1200) * nRem) ≤ remL' ∧
        MemBufExt ptrSlot [sGIdx, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2]
          (((List.finRange nG).drop j0).flatMap (fun j => memLibGateBits l (gs j)))
          wmL wmL' := by
    intro nRem
    induction nRem with
    | zero =>
      intro j0 wmL remL hj0 hn wmi wmp wmng _ _ _ _ _ _ hrl
      have hj : j0 = nG := by omega
      rw [evalMemStmt, dif_neg (by omega), if_neg (by rw [wmi, wmng, hj]; omega)]
      have hdrop : (List.finRange nG).drop j0 = [] := List.drop_of_length_le (by simp [hj])
      refine ⟨wmL, remL - 36, rfl, by omega, ?_, ?_, ?_⟩
      · simp [hdrop]
      · intro k hk; simp [hdrop] at hk
      · intro a _ _ _; rfl
    | succ d ih =>
      intro j0 wmL remL hj0 hn wmi wmp wmng wmgs wml wm1 wm2 wm6 hmemL hrl
      have hj : j0 < nG := by omega
      let cur := gs ⟨j0, hj⟩
      have hcur := hmemL ⟨j0, hj⟩
      have hstep_cost : (100 * w + 700 * l + 1200) * (d + 1) =
          (100 * w + 700 * l + 1200) + (100 * w + 700 * l + 1200) * d := by ring
      let pCur := ptr0 + j0 * (2 * l + 5)
      have hpCur_lt : pCur < ptr0 + nG * (2 * l + 5) := by
        dsimp only [pCur]
        have : j0 * (2 * l + 5) < nG * (2 * l + 5) :=
          Nat.mul_lt_mul_of_pos_right hj (by omega)
        omega
      have hpCur_bd : pCur + (2 * l + 5) < 2 ^ w := by
        dsimp only [pCur]
        have : (j0 + 1) * (2 * l + 5) ≤ nG * (2 * l + 5) := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have hne_pc : ∀ x ∈ [ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG,
          sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2], pCur ≠ x :=
        fun x hx => by have := hslots_lt x hx; omega
      have hpc_ub : pCur + (2 * l + 5) ≤ ptr0 + nG * (2 * l + 5) := by
        dsimp only [pCur]
        have h1 : (j0 + 1) * (2 * l + 5) ≤ nG * (2 * l + 5) := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      rw [hstep_cost] at hrl
      obtain ⟨wm9, rem9, hbody, _, hrem9_ge, hwmi9, hExtGate⟩ :=
        evalMemStmt_mEmitLibCktBody_step ptrSlot lenSlot sConst1 sConst2 sConst6 sGIdx sNumG
          sGStart sGRec sIn1 sIn2 sTT sInnerIdx sTmp1 sTmp2 hDisj hw wmL om gs0 nG l pCur j0
          d remL cur hj hl_w hgs_w (hgs_in_w ⟨j0, hj⟩) wmi wmp wmgs wmng wml wm1 wm2 wm6 hcur
          (fun x hx => by have := hslots_lt x hx; dsimp only [pCur]; omega)
          (fun k hk => by
            have hks := hgs_lt_slots k hk
            refine ⟨hks.1, fun ⟨h1_, h2_⟩ => hks.2 ⟨by dsimp only [pCur] at h1_; omega, by omega⟩⟩)
          hpCur_bd (by omega)
      have h9_le := evalMemStmt_rem_le _ _ _ _ _ _ _ hbody
      rw [evalMemStmt, dif_neg (by omega), if_pos (by rw [wmi, wmng]; exact hj), hbody]
      dsimp only
      rw [dif_neg (by omega)]
      have hpres : ∀ s ∈ [sNumG, sGStart, lenSlot, sConst1, sConst2, sConst6], wm9 s = wmL s := by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hExtGate.2.2 _ hne_6_0
            (by simp [hne_6_5, hne_6_8, hne_6_9, hne_6_10, hne_6_11, hne_6_12,
              hne_6_13, hne_6_14])
            (by rw [wmp]; intro h; rw [memLibGateBits_length] at h
                have := hslots_lt s (by simp); omega)
        · exact hExtGate.2.2 _ hne_7_0
            (by simp [hne_7_5, hne_7_8, hne_7_9, hne_7_10, hne_7_11, hne_7_12,
              hne_7_13, hne_7_14])
            (by rw [wmp]; intro h; rw [memLibGateBits_length] at h
                have := hslots_lt s (by simp); omega)
        · exact hExtGate.2.2 _ hne_1_0
            (by simp [hne_1_5, hne_1_8, hne_1_9, hne_1_10, hne_1_11, hne_1_12,
              hne_1_13, hne_1_14])
            (by rw [wmp]; intro h; rw [memLibGateBits_length] at h
                have := hslots_lt s (by simp); omega)
        · exact hExtGate.2.2 _ hne_2_0
            (by simp [hne_2_5, hne_2_8, hne_2_9, hne_2_10, hne_2_11, hne_2_12,
              hne_2_13, hne_2_14])
            (by rw [wmp]; intro h; rw [memLibGateBits_length] at h
                have := hslots_lt s (by simp); omega)
        · exact hExtGate.2.2 _ hne_3_0
            (by simp [hne_3_5, hne_3_8, hne_3_9, hne_3_10, hne_3_11, hne_3_12,
              hne_3_13, hne_3_14])
            (by rw [wmp]; intro h; rw [memLibGateBits_length] at h
                have := hslots_lt s (by simp); omega)
        · exact hExtGate.2.2 _ hne_4_0
            (by simp [hne_4_5, hne_4_8, hne_4_9, hne_4_10, hne_4_11, hne_4_12,
              hne_4_13, hne_4_14])
            (by rw [wmp]; intro h; rw [memLibGateBits_length] at h
                have := hslots_lt s (by simp); omega)
      obtain ⟨wmL', remL', hevRec, hremRec, hExtRec⟩ :=
        ih (j0 + 1) wm9 (rem9 - 30) (by omega) (by omega)
          hwmi9 (by rw [hExtGate.1, memLibGateBits_length, wmp]; ring)
          (hpres sNumG (by simp) |>.trans wmng)
          (hpres sGStart (by simp) |>.trans wmgs)
          (hpres lenSlot (by simp) |>.trans wml)
          (hpres sConst1 (by simp) |>.trans wm1)
          (hpres sConst2 (by simp) |>.trans wm2)
          (hpres sConst6 (by simp) |>.trans wm6)
          (fun j => by
            have hj_m := hmemL j
            have h6k : ∀ d, d < 6 → wm9 (gs0 + 6 * j.val + d) = wmL (gs0 + 6 * j.val + d) :=
              fun d hd => by
                have hks := hgs_lt_slots (6 * j.val + d) (by omega)
                rw [show gs0 + 6 * j.val + d = gs0 + (6 * j.val + d) by omega]
                exact hExtGate.2.2 _ (fun h => hks.1 (by simp [h]))
                  (fun h => hks.1 (by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with h | h | h | h | h | h | h | h <;> simp [h]))
                  (by rw [wmp]; intro h; rw [memLibGateBits_length] at h
                      apply hks.2; dsimp only [pCur] at hpc_ub; exact ⟨by omega, by omega⟩)
            exact ⟨by have h0 := h6k 0 (by decide); rw [Nat.add_zero] at h0; exact h0.trans hj_m.1,
              by rw [h6k 1 (by decide), hj_m.2.1],
              by rw [h6k 2 (by decide), hj_m.2.2.1], by rw [h6k 3 (by decide), hj_m.2.2.2.1],
              by rw [h6k 4 (by decide), hj_m.2.2.2.2.1],
              by rw [h6k 5 (by decide), hj_m.2.2.2.2.2]⟩)
          (by omega)
      refine ⟨wmL', remL', hevRec, by omega, ?_⟩
      have hExtComb := memBufExt_trans hExtGate hExtRec
        (fun x hx => hx) (fun x hx => hx)
        (fun y hy => by
          rw [wmp]
          have := hslots_lt y (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          omega)
        (by rw [wmp]; have := hslots_lt ptrSlot (by simp); omega)
      have hdrop_eq : (List.finRange nG).drop j0 =
          ⟨j0, hj⟩ :: (List.finRange nG).drop (j0 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hj])]; simp
      simpa [hdrop_eq, cur] using hExtComb
  obtain ⟨wm1, rem1, hevL, hremL, hExtL⟩ :=
    hLoop nG 0 wm0 rem0 (Nat.zero_le _) (Nat.sub_zero nG).symm
      (by simp [wm0]) (by simp [wm0, Function.update_of_ne (hne_0_5), ptr0])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_6_5), hS_ng])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_7_5), hS_gs])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_1_5), hS_l])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_2_5), hS_1])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_3_5), hS_2])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_4_5), hS_6])
      (fun j => by
        have hj_m := hgs_mem j
        have h6k : ∀ d, d < 6 → wm0 (gs0 + 6 * j.val + d) = wm (gs0 + 6 * j.val + d) :=
          fun d hd => by
            have hks := hgs_lt_slots (6 * j.val + d) (by omega)
            rw [show gs0 + 6 * j.val + d = gs0 + (6 * j.val + d) by omega]
            dsimp only [wm0]
            rw [Function.update_of_ne (fun h => hks.1 (by simp [h]))]
        exact ⟨by have h0 := h6k 0 (by decide); rw [Nat.add_zero] at h0; exact h0.trans hj_m.1,
          by rw [h6k 1 (by decide), hj_m.2.1],
          by rw [h6k 2 (by decide), hj_m.2.2.1], by rw [h6k 3 (by decide), hj_m.2.2.2.1],
          by rw [h6k 4 (by decide), hj_m.2.2.2.2.1],
          by rw [h6k 5 (by decide), hj_m.2.2.2.2.2]⟩)
      (by omega)
  have h1p : wm1 ptrSlot = ptr0 + nG * (2 * l + 5) := by
    rw [hExtL.1, hExt0.1, List.length_flatMap]; simp [ptr0, memLibGateBits_length]
  have hev_z : evalMemStmt w R A u Dc (.setConst sTmp1 0) wm1 om rem1 =
      some (Function.update wm1 sTmp1 0, om, rem1 - 18) := by
    simp [evalMemStmt, show ¬ rem1 < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm2 := Function.update wm1 sTmp1 0
  have hev_sz : evalMemStmt w R A u Dc (.storeInd ptrSlot sTmp1) wm2 om (rem1 - 18) =
      some (Function.update wm2 (ptr0 + nG * (2 * l + 5)) 0, om, rem1 - 18 - 30) := by
    have h2p : wm2 ptrSlot = ptr0 + nG * (2 * l + 5) := by
      dsimp only [wm2]
      rw [Function.update_of_ne (hne_0_13), h1p]
    simp [evalMemStmt, show ¬ rem1 - 18 < 30 by omega, h2p, wm2]
  set wm3 := Function.update wm2 (ptr0 + nG * (2 * l + 5)) 0
  have hExt0L := memBufExt_trans hExt0 hExtL
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp) (fun x hx => hx)
    (fun y hy => by
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by exact hslots_lt ptrSlot (by simp))
  have h3_1 : wm3 sConst1 = 1 := by
    dsimp only [wm3, wm2]
    rw [Function.update_of_ne (by have := hslots_lt sConst1 (by simp); omega),
      Function.update_of_ne (hne_2_13),
      hExt0L.2.2 _ (hne_2_0) (by simp [hne_2_5,
        hne_2_8, hne_2_9, hne_2_10,
        hne_2_11, hne_2_12, hne_2_13,
        hne_2_14])
        (by intro h; have := hslots_lt sConst1 (by simp); omega), hS_1]
  have h3p : wm3 ptrSlot = ptr0 + nG * (2 * l + 5) := by
    dsimp only [wm3, wm2]
    rw [Function.update_of_ne (by have := hslots_lt ptrSlot (by simp); omega),
      Function.update_of_ne (hne_0_13), h1p]
  have hev_inc : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wm3 om
      (rem1 - 18 - 30) =
      some (Function.update wm3 ptrSlot (ptr0 + nG * (2 * l + 5) + 1), om,
        rem1 - 18 - 30 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem1 - 18 - 30 < 42 by omega), h3p, h3_1,
      evalMemBinOp_add_eq (by omega : ptr0 + nG * (2 * l + 5) + 1 < 2 ^ w)]
  set wm4 := Function.update wm3 ptrSlot (ptr0 + nG * (2 * l + 5) + 1)
  have hExtEnd : MemBufExt ptrSlot [sTmp1] [false] wm1 wm4 := by
    refine ⟨by simp [wm4, h1p, Nat.add_assoc], fun k hk => ?_, fun a ha hsc har => ?_⟩
    · have hk0 : k = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at hk; exact hk
      subst hk0; rw [h1p, Nat.add_zero]
      dsimp only [wm4, wm3]
      rw [Function.update_of_ne (by have := hslots_lt ptrSlot (by simp); omega),
        Function.update_self]
      rfl
    · simp only [List.mem_singleton] at hsc
      have hne_end : a ≠ ptr0 + nG * (2 * l + 5) := fun h => by
        apply har; rw [h, h1p]; exact ⟨le_rfl, by simp⟩
      simp [wm4, wm3, wm2, Function.update_of_ne ha, Function.update_of_ne hne_end,
        Function.update_of_ne hsc]
  have hExtAll := memBufExt_trans hExt0L hExtEnd
    (fun x hx => hx) (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp)
    (fun x hx => by
      simp only [List.mem_singleton] at hx; rw [hx]
      exact hslots_lt sTmp1 (by simp))
    (by exact hslots_lt ptrSlot (by simp))
  have hrem_out : rem - (180 + (100 * w + 700 * l + 1200) * nG) ≤ rem1 - 18 - 30 - 42 := by
    have h1 : 40 + (100 * w + 700 * l + 1200) * nG ≤ rem - 18 := by omega
    have h2 : rem - 18 - (40 + (100 * w + 700 * l + 1200) * nG) ≤ rem1 := by
      simpa only [rem0] using hremL
    omega
  refine ⟨wm4, rem1 - 18 - 30 - 42, ?_, hrem_out, ?_⟩
  · rw [evalMemStmt_mSeqList_cons (by simp) hev0 (by omega),
      evalMemStmt_mSeqList_cons (by simp) hevL (evalMemStmt_rem_le _ _ _ _ _ _ _ hevL),
      evalMemStmt_mSeqList_cons (by simp) hev_z (by omega),
      evalMemStmt_mSeqList_cons (by simp) hev_sz (by omega),
      evalMemStmt_mSeqList_singleton, hev_inc]
  · simpa [List.nil_append, List.drop_zero] using hExtAll

private lemma evalMemStmt_mEmitLib_step {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot libStart libCountSlot lenSlot sConst1 sConst2 sConst6
      sIdx sGIdx sRec sNumG sGStart sGRec sIn1 sIn2 sTT sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, libStart, libCountSlot, lenSlot, sConst1, sConst2, sConst6,
      sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 4 ≤ w) (wmL om : ℕ → ℕ) (lib0 nLib l pCur i0 d remL tailG : ℕ)
    (nG gs0 : Fin nLib → ℕ)
    (gs : (i : Fin nLib) → Fin (nG i) → ℕ × ℕ × Bool × Bool × Bool × Bool)
    (cur : Fin nLib) (hcur_val : cur.val = i0) (_hi0 : i0 < nLib) (hl_w : l < w)
    (hlib_w : lib0 + 2 * nLib < 2 ^ w)
    (hgs_w : ∀ i : Fin nLib, gs0 i + 6 * nG i < 2 ^ w)
    (hgs_in_w : ∀ (i : Fin nLib) (j : Fin (nG i)), (gs i j).1 < 2 ^ w ∧ (gs i j).2.1 < 2 ^ w)
    (wmi : wmL sIdx = i0) (wmp : wmL ptrSlot = pCur) (wmlib : wmL libStart = lib0)
    (wml : wmL lenSlot = l) (wm1 : wmL sConst1 = 1) (wm_c2 : wmL sConst2 = 2)
    (wm6 : wmL sConst6 = 6)
    (hlibL : ∀ i : Fin nLib, wmL (lib0 + 2 * i.val) = nG i ∧ wmL (lib0 + 2 * i.val + 1) = gs0 i)
    (hgsL : ∀ (i : Fin nLib) (j : Fin (nG i)),
      wmL (gs0 i + 6 * j.val) = (gs i j).1 ∧ wmL (gs0 i + 6 * j.val + 1) = (gs i j).2.1 ∧
      wmL (gs0 i + 6 * j.val + 2) = (if (gs i j).2.2.1 then 1 else 0) ∧
      wmL (gs0 i + 6 * j.val + 3) = (if (gs i j).2.2.2.1 then 1 else 0) ∧
      wmL (gs0 i + 6 * j.val + 4) = (if (gs i j).2.2.2.2.1 then 1 else 0) ∧
      wmL (gs0 i + 6 * j.val + 5) = (if (gs i j).2.2.2.2.2 then 1 else 0))
    (hslots_lt : ∀ x ∈ [ptrSlot, libStart, libCountSlot, lenSlot, sConst1, sConst2, sConst6,
      sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2],
      x < pCur)
    (hlib_lt_slots : ∀ k < 2 * nLib,
      lib0 + k ∉ [ptrSlot, libStart, libCountSlot, lenSlot, sConst1, sConst2, sConst6,
        sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2] ∧
      ¬ (pCur ≤ lib0 + k ∧ lib0 + k < pCur + (2 + nG cur * (2 * l + 5))))
    (hgs_lt_slots : ∀ (i : Fin nLib) (k : ℕ), k < 6 * nG i →
      gs0 i + k ∉ [ptrSlot, libStart, libCountSlot, lenSlot, sConst1, sConst2, sConst6,
        sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2] ∧
      ¬ (pCur ≤ gs0 i + k ∧ gs0 i + k < pCur + (2 + nG cur * (2 * l + 5))))
    (hpCur_bd : pCur + (2 + nG cur * (2 * l + 5)) < 2 ^ w)
    (hrem_need : 36 + (66 * w + 500) + (260 + (100 * w + 700 * l + 1200) * nG cur) +
      (40 + (100 * w + 700) * d + (100 * w + 700 * l + 1200) * tailG) ≤ remL) :
    ∃ wm9 rem9,
      evalMemStmt w R A u Dc
        (mSeqList
          [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .mul sTmp1 sIdx sConst2, .binOp .add sRec libStart sTmp1,
            .loadInd sNumG sRec, .binOp .add sTmp1 sRec sConst1, .loadInd sGStart sTmp1,
            .setConst sGIdx 0,
            .whileLt sGIdx sNumG
              (mSeqList
                [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
                  .binOp .mul sTmp1 sGIdx sConst6, .binOp .add sGRec sGStart sTmp1,
                  .loadInd sIn1 sGRec, .binOp .add sTmp1 sGRec sConst1, .loadInd sIn2 sTmp1,
                  mEmitBitsBE ptrSlot sIn1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  mEmitBitsBE ptrSlot sIn2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  .binOp .add sGRec sGRec sConst2, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  .binOp .add sGIdx sGIdx sConst1 ]),
            .setConst sTmp1 0, .storeInd ptrSlot sTmp1, .binOp .add ptrSlot ptrSlot sConst1,
            .binOp .add sIdx sIdx sConst1 ])
        wmL om (remL - 36) = some (wm9, om, rem9) ∧
      remL - (100 * w + 700 + (100 * w + 700 * l + 1200) * nG cur) ≤ rem9 - 30 ∧
      wm9 sIdx = i0 + 1 ∧
      MemBufExt ptrSlot [sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT,
        sInnerIdx, sTmp1, sTmp2] (memLibCktBits l (nG cur) (gs cur)) wmL wm9 := by
  have hInj : Function.Injective ([ptrSlot, libStart, libCountSlot, lenSlot, sConst1, sConst2,
      sConst6, sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT,
      sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 19, i ≠ j →
      ([ptrSlot, libStart, libCountSlot, lenSlot, sConst1, sConst2, sConst6,
        sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, libStart, libCountSlot, lenSlot, sConst1, sConst2, sConst6,
        sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT,
        sInnerIdx, sTmp1, sTmp2].get j) := fun i j hij => hInj.ne hij
  have hne_0_5 : ptrSlot ≠ sConst2 := hne_s ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_0_7 : ptrSlot ≠ sIdx := hne_s ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_0_9 : ptrSlot ≠ sRec := hne_s ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_0_10 : ptrSlot ≠ sNumG := hne_s ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_0_11 : ptrSlot ≠ sGStart := hne_s ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_0_17 : ptrSlot ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_1_0 : libStart ≠ ptrSlot := hne_s ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_1_17 : libStart ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_3_0 : lenSlot ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_9 : lenSlot ≠ sRec := hne_s ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_3_10 : lenSlot ≠ sNumG := hne_s ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_3_11 : lenSlot ≠ sGStart := hne_s ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_3_17 : lenSlot ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_4_0 : sConst1 ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_8 : sConst1 ≠ sGIdx := hne_s ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_4_9 : sConst1 ≠ sRec := hne_s ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_4_10 : sConst1 ≠ sNumG := hne_s ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_4_11 : sConst1 ≠ sGStart := hne_s ⟨4, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_4_12 : sConst1 ≠ sGRec := hne_s ⟨4, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_4_13 : sConst1 ≠ sIn1 := hne_s ⟨4, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_4_14 : sConst1 ≠ sIn2 := hne_s ⟨4, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_4_15 : sConst1 ≠ sTT := hne_s ⟨4, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_4_16 : sConst1 ≠ sInnerIdx := hne_s ⟨4, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_4_17 : sConst1 ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_4_18 : sConst1 ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_5_0 : sConst2 ≠ ptrSlot := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_9 : sConst2 ≠ sRec := hne_s ⟨5, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_5_10 : sConst2 ≠ sNumG := hne_s ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_5_11 : sConst2 ≠ sGStart := hne_s ⟨5, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_5_17 : sConst2 ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_6_0 : sConst6 ≠ ptrSlot := hne_s ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_6_9 : sConst6 ≠ sRec := hne_s ⟨6, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_6_10 : sConst6 ≠ sNumG := hne_s ⟨6, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_6_11 : sConst6 ≠ sGStart := hne_s ⟨6, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_6_17 : sConst6 ≠ sTmp1 := hne_s ⟨6, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_7_0 : sIdx ≠ ptrSlot := hne_s ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_7_8 : sIdx ≠ sGIdx := hne_s ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_7_9 : sIdx ≠ sRec := hne_s ⟨7, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_7_10 : sIdx ≠ sNumG := hne_s ⟨7, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_7_11 : sIdx ≠ sGStart := hne_s ⟨7, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_7_12 : sIdx ≠ sGRec := hne_s ⟨7, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_7_13 : sIdx ≠ sIn1 := hne_s ⟨7, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_7_14 : sIdx ≠ sIn2 := hne_s ⟨7, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_7_15 : sIdx ≠ sTT := hne_s ⟨7, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_7_16 : sIdx ≠ sInnerIdx := hne_s ⟨7, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_7_17 : sIdx ≠ sTmp1 := hne_s ⟨7, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_7_18 : sIdx ≠ sTmp2 := hne_s ⟨7, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_9_10 : sRec ≠ sNumG := hne_s ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_10_11 : sNumG ≠ sGStart := hne_s ⟨10, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_10_17 : sNumG ≠ sTmp1 := hne_s ⟨10, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hev1 : evalMemStmt w R A u Dc (.storeInd ptrSlot sConst1) wmL om (remL - 36) =
      some (Function.update wmL pCur 1, om, remL - 36 - 30) := by
    simp [evalMemStmt, show ¬ remL - 36 < 30 by omega, wmp, wm1]
  set wm1' := Function.update wmL pCur 1
  set rem1 := remL - 36 - 30
  have hne_pc : ∀ x ∈ [ptrSlot, libStart, libCountSlot, lenSlot, sConst1, sConst2, sConst6,
      sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2],
      pCur ≠ x := fun x hx => by have := hslots_lt x hx; omega
  have h1p : wm1' ptrSlot = pCur := by
    dsimp only [wm1']; rw [Function.update_of_ne (hne_pc ptrSlot (by simp)).symm, wmp]
  have h1_1 : wm1' sConst1 = 1 := by
    dsimp only [wm1']; rw [Function.update_of_ne (hne_pc sConst1 (by simp)).symm, wm1]
  have hev2 : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wm1' om rem1 =
      some (Function.update wm1' ptrSlot (pCur + 1), om, rem1 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem1 < 42 by omega), h1p, h1_1,
      evalMemBinOp_add_eq (by omega : pCur + 1 < 2 ^ w)]
  set wm2 := Function.update wm1' ptrSlot (pCur + 1)
  set rem2 := rem1 - 42
  have h2_i : wm2 sIdx = i0 := by
    dsimp only [wm2, wm1']
    rw [Function.update_of_ne (hne_0_7).symm,
      Function.update_of_ne (hne_pc sIdx (by simp)).symm, wmi]
  have h2_2 : wm2 sConst2 = 2 := by
    dsimp only [wm2, wm1']
    rw [Function.update_of_ne (hne_0_5).symm,
      Function.update_of_ne (hne_pc sConst2 (by simp)).symm, wm_c2]
  have hev3 : evalMemStmt w R A u Dc (.binOp .mul sTmp1 sIdx sConst2) wm2 om rem2 =
      some (Function.update wm2 sTmp1 (i0 * 2), om, rem2 - (66 * w + 72)) := by
    simp only [evalMemStmt, if_neg (show ¬ rem2 < 66 * w + 72 by omega), h2_i, h2_2,
      evalMemBinOp, if_pos (⟨by omega, by
        have : 2 ^ 2 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega⟩ : i0 * 2 < 2 ^ w ∧ 2 < 2 ^ (w - 1))]
  set wm3 := Function.update wm2 sTmp1 (i0 * 2)
  set rem3 := rem2 - (66 * w + 72)
  have h3_lib : wm3 libStart = lib0 := by
    dsimp only [wm3, wm2, wm1']
    rw [Function.update_of_ne (hne_1_17), Function.update_of_ne (hne_1_0),
      Function.update_of_ne (hne_pc libStart (by simp)).symm, wmlib]
  have hev4 : evalMemStmt w R A u Dc (.binOp .add sRec libStart sTmp1) wm3 om rem3 =
      some (Function.update wm3 sRec (lib0 + 2 * i0), om, rem3 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem3 < 42 by omega), h3_lib,
      show wm3 sTmp1 = i0 * 2 by simp [wm3],
      evalMemBinOp_add_eq (by omega : lib0 + i0 * 2 < 2 ^ w),
      show lib0 + i0 * 2 = lib0 + 2 * i0 by ring]
  set wm4 := Function.update wm3 sRec (lib0 + 2 * i0)
  set rem4 := rem3 - 42
  have h4_lib0 : wm4 (lib0 + 2 * i0) = nG cur := by
    have hks := hlib_lt_slots (2 * i0) (by omega)
    have hne_c : lib0 + 2 * i0 ≠ pCur := fun h => by
      apply hks.2; rw [h]; exact ⟨le_rfl, by omega⟩
    have hcur0 : wmL (lib0 + 2 * i0) = nG cur := by
      have h_ := (hlibL cur).1; rw [hcur_val] at h_; exact h_
    simp only [wm4, wm3, wm2, wm1']
    rw [Function.update_of_ne (fun h => hks.1 (by simp [h])),
      Function.update_of_ne (fun h => hks.1 (by simp [h])),
      Function.update_of_ne (fun h => hks.1 (by simp [h])),
      Function.update_of_ne hne_c, hcur0]
  have hev5 : evalMemStmt w R A u Dc (.loadInd sNumG sRec) wm4 om rem4 =
      some (Function.update wm4 sNumG (nG cur), om, rem4 - 30) := by
    simp [evalMemStmt, show ¬ rem4 < 30 by omega,
      show wm4 sRec = lib0 + 2 * i0 by simp [wm4], h4_lib0]
  set wm5 := Function.update wm4 sNumG (nG cur)
  set rem5 := rem4 - 30
  have h5_rec : wm5 sRec = lib0 + 2 * i0 := by
    dsimp only [wm5]; rw [Function.update_of_ne hne_9_10]; simp [wm4]
  have h5_1 : wm5 sConst1 = 1 := by
    simp [wm5, wm4, wm3, wm2, Function.update_of_ne (hne_4_10),
      Function.update_of_ne (hne_4_9), Function.update_of_ne (hne_4_17),
      Function.update_of_ne (hne_4_0), h1_1]
  have hev6 : evalMemStmt w R A u Dc (.binOp .add sTmp1 sRec sConst1) wm5 om rem5 =
      some (Function.update wm5 sTmp1 (lib0 + 2 * i0 + 1), om, rem5 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem5 < 42 by omega), h5_rec, h5_1,
      evalMemBinOp_add_eq (by omega : lib0 + 2 * i0 + 1 < 2 ^ w)]
  set wm6_a := Function.update wm5 sTmp1 (lib0 + 2 * i0 + 1)
  set rem6 := rem5 - 42
  have h6_lib1 : wm6_a (lib0 + 2 * i0 + 1) = gs0 cur := by
    have hks := hlib_lt_slots (2 * i0 + 1) (by omega)
    have hks1 : lib0 + 2 * i0 + 1 ∉ [ptrSlot, libStart, libCountSlot, lenSlot, sConst1,
        sConst2, sConst6, sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT,
        sInnerIdx, sTmp1, sTmp2] := by
      simpa [Nat.add_assoc] using hks.1
    have hne_c : lib0 + 2 * i0 + 1 ≠ pCur := fun h => by
      apply hks.2; rw [show lib0 + (2 * i0 + 1) = lib0 + 2 * i0 + 1 by omega, h]
      exact ⟨le_rfl, by omega⟩
    have hcur1 : wmL (lib0 + 2 * i0 + 1) = gs0 cur := by
      have h_ := (hlibL cur).2; rw [hcur_val] at h_; exact h_
    simp only [wm6_a, wm5, wm4, wm3, wm2, wm1']
    rw [Function.update_of_ne (fun h => hks1 (by simp [h])),
      Function.update_of_ne (fun h => hks1 (by simp [h])),
      Function.update_of_ne (fun h => hks1 (by simp [h])),
      Function.update_of_ne (fun h => hks1 (by simp [h])),
      Function.update_of_ne (fun h => hks1 (by simp [h])),
      Function.update_of_ne hne_c, hcur1]
  have hev7 : evalMemStmt w R A u Dc (.loadInd sGStart sTmp1) wm6_a om rem6 =
      some (Function.update wm6_a sGStart (gs0 cur), om, rem6 - 30) := by
    simp [evalMemStmt, show ¬ rem6 < 30 by omega,
      show wm6_a sTmp1 = lib0 + 2 * i0 + 1 by simp [wm6_a], h6_lib1]
  set wm7 := Function.update wm6_a sGStart (gs0 cur)
  set rem7 := rem6 - 30
  have h7_p : wm7 ptrSlot = pCur + 1 := by
    simp [wm7, wm6_a, wm5, wm4, wm3, wm2, Function.update_of_ne (hne_0_11),
      Function.update_of_ne (hne_0_17), Function.update_of_ne (hne_0_10),
      Function.update_of_ne (hne_0_9)]
  have hExt7 : MemBufExt ptrSlot [sRec, sNumG, sGStart, sTmp1] [true] wmL wm7 := by
    refine ⟨by rw [h7_p, wmp, List.length_singleton], fun k hk => ?_, fun a ha hsc har => ?_⟩
    · have hk0 : k = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at hk; exact hk
      subst hk0; rw [wmp, Nat.add_zero]
      change wm7 pCur = 1
      dsimp only [wm7, wm6_a, wm5, wm4, wm3, wm2, wm1']
      rw [Function.update_of_ne (hne_pc sGStart (by simp)),
        Function.update_of_ne (hne_pc sTmp1 (by simp)),
        Function.update_of_ne (hne_pc sNumG (by simp)),
        Function.update_of_ne (hne_pc sRec (by simp)),
        Function.update_of_ne (hne_pc sTmp1 (by simp)),
        Function.update_of_ne (hne_pc ptrSlot (by simp)), Function.update_self]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hsc
      have hne_c : a ≠ pCur := fun h => by apply har; rw [h, wmp]; exact ⟨le_rfl, by simp⟩
      simp [wm7, wm6_a, wm5, wm4, wm3, wm2, wm1', Function.update_of_ne ha,
        Function.update_of_ne hne_c, Function.update_of_ne hsc.1, Function.update_of_ne hsc.2.1,
        Function.update_of_ne hsc.2.2.1, Function.update_of_ne hsc.2.2.2]
  have hDisjBody : [ptrSlot, lenSlot, sConst1, sConst2, sConst6, sGIdx, sNumG, sGStart,
      sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].Nodup :=
    nodup_get_fin hDisj 19 rfl [0, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18] (by decide)
  have h7_ng : wm7 sNumG = nG cur := by
    dsimp only [wm7, wm6_a]
    rw [Function.update_of_ne (hne_10_11), Function.update_of_ne (hne_10_17)]
    simp [wm5]
  have h7_gs : wm7 sGStart = gs0 cur := by simp [wm7]
  have h7_l : wm7 lenSlot = l := by
    rw [hExt7.2.2 _ (hne_3_0) (by simp [hne_3_9, hne_3_10, hne_3_11, hne_3_17])
      (by rw [wmp]; intro h; have := hslots_lt lenSlot (by simp); omega), wml]
  have h7_1 : wm7 sConst1 = 1 := by
    rw [hExt7.2.2 _ (hne_4_0) (by simp [hne_4_9, hne_4_10, hne_4_11, hne_4_17])
      (by rw [wmp]; intro h; have := hslots_lt sConst1 (by simp); omega), wm1]
  have h7_2 : wm7 sConst2 = 2 := by
    rw [hExt7.2.2 _ (hne_5_0) (by simp [hne_5_9, hne_5_10, hne_5_11, hne_5_17])
      (by rw [wmp]; intro h; have := hslots_lt sConst2 (by simp); omega), wm_c2]
  have h7_6 : wm7 sConst6 = 6 := by
    rw [hExt7.2.2 _ (hne_6_0) (by simp [hne_6_9, hne_6_10, hne_6_11, hne_6_17])
      (by rw [wmp]; intro h; have := hslots_lt sConst6 (by simp); omega), wm6]
  have h7_gs_mem : ∀ j : Fin (nG cur),
      wm7 (gs0 cur + 6 * j.val) = (gs cur j).1 ∧ wm7 (gs0 cur + 6 * j.val + 1) = (gs cur j).2.1 ∧
      wm7 (gs0 cur + 6 * j.val + 2) = (if (gs cur j).2.2.1 then 1 else 0) ∧
      wm7 (gs0 cur + 6 * j.val + 3) = (if (gs cur j).2.2.2.1 then 1 else 0) ∧
      wm7 (gs0 cur + 6 * j.val + 4) = (if (gs cur j).2.2.2.2.1 then 1 else 0) ∧
      wm7 (gs0 cur + 6 * j.val + 5) = (if (gs cur j).2.2.2.2.2 then 1 else 0) := fun j => by
    have hm := hgsL cur j
    have hd : ∀ d, d < 6 → wm7 (gs0 cur + 6 * j.val + d) = wmL (gs0 cur + 6 * j.val + d) :=
      fun d hd => by
        have hks := hgs_lt_slots cur (6 * j.val + d) (by omega)
        rw [show gs0 cur + 6 * j.val + d = gs0 cur + (6 * j.val + d) by omega]
        exact hExt7.2.2 _ (fun h => hks.1 (by simp [h]))
          (fun h => hks.1 (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h | h | h <;> simp [h]))
          (by simp only [List.length_singleton]; rw [wmp]; intro ⟨h1_, h2_⟩
              apply hks.2; exact ⟨by omega, by omega⟩)
    have h0 := hd 0 (by decide); rw [Nat.add_zero] at h0
    exact ⟨by rw [h0, hm.1], by rw [hd 1 (by decide), hm.2.1],
      by rw [hd 2 (by decide), hm.2.2.1], by rw [hd 3 (by decide), hm.2.2.2.1],
      by rw [hd 4 (by decide), hm.2.2.2.2.1], by rw [hd 5 (by decide), hm.2.2.2.2.2]⟩
  have hcBody := evalMemStmt_mEmitLibCktBody (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot lenSlot sConst1 sConst2 sConst6 sGIdx sNumG sGStart sGRec sIn1 sIn2 sTT
    sInnerIdx sTmp1 sTmp2 hDisjBody hw wm7 om (gs0 cur) (nG cur) l (gs cur) hl_w
    h7_ng h7_gs h7_l h7_1 h7_2 h7_6 (hgs_w cur) (hgs_in_w cur) h7_gs_mem
    (fun y hy => by
      rw [h7_p]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> simp)
      omega)
    (fun k hk => by
      have hks := hgs_lt_slots cur k hk
      refine ⟨fun h => hks.1 (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h | h | h | h | h <;> simp [h]),
        fun ⟨h1_, h2_⟩ => hks.2 ⟨by omega, by rw [h7_p] at h2_; omega⟩⟩)
    (by rw [h7_p]; omega) rem7 (by omega)
  rcases hcBody with ⟨wm8, rem8, hev8, hrem8, hExt8⟩
  have hExtCkt := memBufExt_trans
    (sc := [sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2])
    hExt7 hExt8
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (fun y hy => by
      rw [wmp]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by rw [wmp]; have := hslots_lt ptrSlot (by simp); omega)
  have h8_i : wm8 sIdx = i0 := by
    rw [hExtCkt.2.2 _ (hne_7_0) (by simp [hne_7_8, hne_7_9, hne_7_10, hne_7_11, hne_7_12,
      hne_7_13, hne_7_14, hne_7_15, hne_7_16, hne_7_17, hne_7_18])
      (by rw [wmp]; intro h; have := hslots_lt sIdx (by simp); omega), wmi]
  have h8_1 : wm8 sConst1 = 1 := by
    rw [hExtCkt.2.2 _ (hne_4_0) (by simp [hne_4_8, hne_4_9, hne_4_10, hne_4_11, hne_4_12,
      hne_4_13, hne_4_14, hne_4_15, hne_4_16, hne_4_17, hne_4_18])
      (by rw [wmp]; intro h; have := hslots_lt sConst1 (by simp); omega), wm1]
  have hev9 : evalMemStmt w R A u Dc (.binOp .add sIdx sIdx sConst1) wm8 om rem8 =
      some (Function.update wm8 sIdx (i0 + 1), om, rem8 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem8 < 42 by omega), h8_i, h8_1,
      evalMemBinOp_add_eq (by omega : i0 + 1 < 2 ^ w)]
  set wm9 := Function.update wm8 sIdx (i0 + 1)
  set rem9 := rem8 - 42
  have hExt9 : MemBufExt ptrSlot [sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT,
      sInnerIdx, sTmp1, sTmp2] (memLibCktBits l (nG cur) (gs cur)) wmL wm9 := by
    have hlist : ([true] ++ ((List.finRange (nG cur)).flatMap (fun j =>
        memLibGateBits l (gs cur j)) ++ [false])) = memLibCktBits l (nG cur) (gs cur) := by
      simp only [memLibCktBits, List.append_assoc]
    have hlen_c : ([true] ++ ((List.finRange (nG cur)).flatMap (fun j =>
        memLibGateBits l (gs cur j)) ++ [false])).length =
        2 + nG cur * (2 * l + 5) := by
      simp [List.length_flatMap, memLibGateBits_length]; omega
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [wm9]
      rw [Function.update_of_ne (hne_0_7), hExtCkt.1, hlen_c, wmp, memLibCktBits_length]
    · intro k hk
      have hne_i : wmL ptrSlot + k ≠ sIdx := fun h => by
        have := hslots_lt sIdx (by simp); rw [wmp] at h; omega
      have hk' : k < ([true] ++ ((List.finRange (nG cur)).flatMap (fun j =>
          memLibGateBits l (gs cur j)) ++ [false])).length := by
        rw [hlist]; exact hk
      dsimp only [wm9]; rw [Function.update_of_ne hne_i, hExtCkt.2.1 k hk']; simp only [hlist]
    · intro a ha hsc har
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hsc
      dsimp only [wm9]; rw [Function.update_of_ne hsc.1]
      apply hExtCkt.2.2 a ha (by simp [hsc])
      intro ⟨h1_, h2_⟩; apply har; exact ⟨h1_, by rwa [← hlist]⟩
  refine ⟨wm9, rem9, ?_, by omega, by simp [wm9], hExt9⟩
  dsimp only [mSeqList] at hev8 ⊢
  rw [evalMemStmt_seq_of_eq hev1 (by omega), evalMemStmt_seq_of_eq hev2 (by omega),
    evalMemStmt_seq_of_eq hev3 (by omega), evalMemStmt_seq_of_eq hev4 (by omega),
    evalMemStmt_seq_of_eq hev5 (by omega), evalMemStmt_seq_of_eq hev6 (by omega),
    evalMemStmt_seq_of_eq hev7 (by omega),
    evalMemStmt_seq5_assoc hev8 hev9]

lemma evalMemStmt_mEmitLib {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot libStart libCountSlot lenSlot sConst1 sConst2 sConst6
      sIdx sGIdx sRec sNumG sGStart sGRec sIn1 sIn2 sTT sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, libStart, libCountSlot, lenSlot, sConst1, sConst2, sConst6,
      sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 4 ≤ w) (wm om : ℕ → ℕ) (lib0 nLib l : ℕ)
    (nG : Fin nLib → ℕ) (gs0 : Fin nLib → ℕ)
    (gs : (i : Fin nLib) → Fin (nG i) → ℕ × ℕ × Bool × Bool × Bool × Bool)
    (hl_w : l < w)
    (hS_lib : wm libStart = lib0) (hS_lc : wm libCountSlot = nLib) (hS_l : wm lenSlot = l)
    (hS_1 : wm sConst1 = 1) (hS_2 : wm sConst2 = 2) (hS_6 : wm sConst6 = 6)
    (hlib_w : lib0 + 2 * nLib < 2 ^ w)
    (hgs_w : ∀ i : Fin nLib, gs0 i + 6 * nG i < 2 ^ w)
    (hgs_in_w : ∀ (i : Fin nLib) (j : Fin (nG i)),
      (gs i j).1 < 2 ^ w ∧ (gs i j).2.1 < 2 ^ w)
    (hlib_mem : ∀ i : Fin nLib,
      wm (lib0 + 2 * i.val) = nG i ∧ wm (lib0 + 2 * i.val + 1) = gs0 i)
    (hgs_mem : ∀ (i : Fin nLib) (j : Fin (nG i)),
      wm (gs0 i + 6 * j.val) = (gs i j).1 ∧
      wm (gs0 i + 6 * j.val + 1) = (gs i j).2.1 ∧
      wm (gs0 i + 6 * j.val + 2) = (if (gs i j).2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 3) = (if (gs i j).2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 4) = (if (gs i j).2.2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 5) = (if (gs i j).2.2.2.2.2 then 1 else 0))
    (hslots_lt : ∀ x ∈ [ptrSlot, libStart, libCountSlot, lenSlot, sConst1, sConst2, sConst6,
      sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2],
      x < wm ptrSlot)
    (hlib_lt_slots : ∀ k < 2 * nLib,
      lib0 + k ∉ [ptrSlot, libStart, libCountSlot, lenSlot, sConst1, sConst2, sConst6,
        sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2] ∧
      ¬ (wm ptrSlot ≤ lib0 + k ∧ lib0 + k < wm ptrSlot +
        (2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5) + 1)))
    (hgs_lt_slots : ∀ (i : Fin nLib) (k : ℕ), k < 6 * nG i →
      gs0 i + k ∉ [ptrSlot, libStart, libCountSlot, lenSlot, sConst1, sConst2, sConst6,
        sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2] ∧
      ¬ (wm ptrSlot ≤ gs0 i + k ∧ gs0 i + k < wm ptrSlot +
        (2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5) + 1)))
    (hp_w : wm ptrSlot + (2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5) + 1) < 2 ^ w)
    (rem : ℕ)
    (hrem : 160 + (100 * w + 700) * nLib +
      (100 * w + 700 * l + 1200) * (∑ i : Fin nLib, nG i) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mEmitLib ptrSlot libStart libCountSlot lenSlot sConst1 sConst2 sConst6
          sIdx sGIdx sRec sNumG sGStart sGRec sIn1 sIn2 sTT sInnerIdx sTmp1 sTmp2)
        wm om rem = some (wm', om, rem') ∧
      rem - (160 + (100 * w + 700) * nLib +
        (100 * w + 700 * l + 1200) * (∑ i : Fin nLib, nG i)) ≤ rem' ∧
      MemBufExt ptrSlot [sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT,
        sInnerIdx, sTmp1, sTmp2]
        ((List.finRange nLib).flatMap (fun i => memLibCktBits l (nG i) (gs i)) ++ [false])
        wm wm' := by
  have hInj : Function.Injective ([ptrSlot, libStart, libCountSlot, lenSlot, sConst1, sConst2,
      sConst6, sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT,
      sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 19, i ≠ j →
      ([ptrSlot, libStart, libCountSlot, lenSlot, sConst1, sConst2, sConst6,
        sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT, sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, libStart, libCountSlot, lenSlot, sConst1, sConst2, sConst6,
        sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT,
        sInnerIdx, sTmp1, sTmp2].get j) := fun i j hij => hInj.ne hij
  have hne_0_5 : ptrSlot ≠ sConst2 := hne_s ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_0_7 : ptrSlot ≠ sIdx := hne_s ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_0_9 : ptrSlot ≠ sRec := hne_s ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_0_10 : ptrSlot ≠ sNumG := hne_s ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_0_11 : ptrSlot ≠ sGStart := hne_s ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_0_17 : ptrSlot ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_1_0 : libStart ≠ ptrSlot := hne_s ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_1_7 : libStart ≠ sIdx := hne_s ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_1_8 : libStart ≠ sGIdx := hne_s ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_1_9 : libStart ≠ sRec := hne_s ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_1_10 : libStart ≠ sNumG := hne_s ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_1_11 : libStart ≠ sGStart := hne_s ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_1_12 : libStart ≠ sGRec := hne_s ⟨1, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_1_13 : libStart ≠ sIn1 := hne_s ⟨1, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_1_14 : libStart ≠ sIn2 := hne_s ⟨1, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_1_15 : libStart ≠ sTT := hne_s ⟨1, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_1_16 : libStart ≠ sInnerIdx := hne_s ⟨1, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_1_17 : libStart ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_1_18 : libStart ≠ sTmp2 := hne_s ⟨1, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_2_0 : libCountSlot ≠ ptrSlot := hne_s ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_2_7 : libCountSlot ≠ sIdx := hne_s ⟨2, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_2_8 : libCountSlot ≠ sGIdx := hne_s ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_2_9 : libCountSlot ≠ sRec := hne_s ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_2_10 : libCountSlot ≠ sNumG := hne_s ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_2_11 : libCountSlot ≠ sGStart := hne_s ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_2_12 : libCountSlot ≠ sGRec := hne_s ⟨2, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_2_13 : libCountSlot ≠ sIn1 := hne_s ⟨2, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_2_14 : libCountSlot ≠ sIn2 := hne_s ⟨2, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_2_15 : libCountSlot ≠ sTT := hne_s ⟨2, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_2_16 : libCountSlot ≠ sInnerIdx := hne_s ⟨2, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_2_17 : libCountSlot ≠ sTmp1 := hne_s ⟨2, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_2_18 : libCountSlot ≠ sTmp2 := hne_s ⟨2, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_3_0 : lenSlot ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_7 : lenSlot ≠ sIdx := hne_s ⟨3, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_3_8 : lenSlot ≠ sGIdx := hne_s ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_3_9 : lenSlot ≠ sRec := hne_s ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_3_10 : lenSlot ≠ sNumG := hne_s ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_3_11 : lenSlot ≠ sGStart := hne_s ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_3_12 : lenSlot ≠ sGRec := hne_s ⟨3, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_3_13 : lenSlot ≠ sIn1 := hne_s ⟨3, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_3_14 : lenSlot ≠ sIn2 := hne_s ⟨3, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_3_15 : lenSlot ≠ sTT := hne_s ⟨3, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_3_16 : lenSlot ≠ sInnerIdx := hne_s ⟨3, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_3_17 : lenSlot ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_3_18 : lenSlot ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_4_0 : sConst1 ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_7 : sConst1 ≠ sIdx := hne_s ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_4_8 : sConst1 ≠ sGIdx := hne_s ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_4_9 : sConst1 ≠ sRec := hne_s ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_4_10 : sConst1 ≠ sNumG := hne_s ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_4_11 : sConst1 ≠ sGStart := hne_s ⟨4, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_4_12 : sConst1 ≠ sGRec := hne_s ⟨4, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_4_13 : sConst1 ≠ sIn1 := hne_s ⟨4, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_4_14 : sConst1 ≠ sIn2 := hne_s ⟨4, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_4_15 : sConst1 ≠ sTT := hne_s ⟨4, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_4_16 : sConst1 ≠ sInnerIdx := hne_s ⟨4, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_4_17 : sConst1 ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_4_18 : sConst1 ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_5_0 : sConst2 ≠ ptrSlot := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_7 : sConst2 ≠ sIdx := hne_s ⟨5, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_5_8 : sConst2 ≠ sGIdx := hne_s ⟨5, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_5_9 : sConst2 ≠ sRec := hne_s ⟨5, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_5_10 : sConst2 ≠ sNumG := hne_s ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_5_11 : sConst2 ≠ sGStart := hne_s ⟨5, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_5_12 : sConst2 ≠ sGRec := hne_s ⟨5, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_5_13 : sConst2 ≠ sIn1 := hne_s ⟨5, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_5_14 : sConst2 ≠ sIn2 := hne_s ⟨5, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_5_15 : sConst2 ≠ sTT := hne_s ⟨5, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_5_16 : sConst2 ≠ sInnerIdx := hne_s ⟨5, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_5_17 : sConst2 ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_5_18 : sConst2 ≠ sTmp2 := hne_s ⟨5, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_6_0 : sConst6 ≠ ptrSlot := hne_s ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_6_7 : sConst6 ≠ sIdx := hne_s ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_6_8 : sConst6 ≠ sGIdx := hne_s ⟨6, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_6_9 : sConst6 ≠ sRec := hne_s ⟨6, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_6_10 : sConst6 ≠ sNumG := hne_s ⟨6, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_6_11 : sConst6 ≠ sGStart := hne_s ⟨6, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_6_12 : sConst6 ≠ sGRec := hne_s ⟨6, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_6_13 : sConst6 ≠ sIn1 := hne_s ⟨6, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_6_14 : sConst6 ≠ sIn2 := hne_s ⟨6, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_6_15 : sConst6 ≠ sTT := hne_s ⟨6, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_6_16 : sConst6 ≠ sInnerIdx := hne_s ⟨6, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_6_17 : sConst6 ≠ sTmp1 := hne_s ⟨6, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_6_18 : sConst6 ≠ sTmp2 := hne_s ⟨6, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_7_0 : sIdx ≠ ptrSlot := hne_s ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_7_10 : sIdx ≠ sNumG := hne_s ⟨7, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_7_11 : sIdx ≠ sGStart := hne_s ⟨7, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_7_12 : sIdx ≠ sGRec := hne_s ⟨7, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_7_13 : sIdx ≠ sIn1 := hne_s ⟨7, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_7_14 : sIdx ≠ sIn2 := hne_s ⟨7, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_7_15 : sIdx ≠ sTT := hne_s ⟨7, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_7_16 : sIdx ≠ sInnerIdx := hne_s ⟨7, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_7_17 : sIdx ≠ sTmp1 := hne_s ⟨7, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_7_18 : sIdx ≠ sTmp2 := hne_s ⟨7, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_9_10 : sRec ≠ sNumG := hne_s ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_10_11 : sNumG ≠ sGStart := hne_s ⟨10, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_10_17 : sNumG ≠ sTmp1 := hne_s ⟨10, by decide⟩ ⟨17, by decide⟩ (by decide)
  have h2_lt : 2 < 2 ^ w := by
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let ptr0 := wm ptrSlot
  let cktLen : Fin nLib → ℕ := fun i => 2 + nG i * (2 * l + 5)
  have hpref_len : ∀ k ≤ nLib,
      (((List.finRange nLib).take k).flatMap (fun i => memLibCktBits l (nG i) (gs i))).length =
        ∑ i : Fin nLib, if i.val < k then cktLen i else 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ d ih =>
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.flatMap_append,
        List.length_append, ih (by omega)]
      simp only [List.getElem_finRange]
      have hite : ∀ i : Fin nLib,
          (if i.val < d + 1 then cktLen i else 0) =
            (if i.val < d then cktLen i else 0) + (if i.val = d then cktLen i else 0) := by
        intro i
        by_cases hi : i.val < d
        · simp [hi, show i.val < d + 1 by omega, show i.val ≠ d by omega]
        · by_cases hid : i.val = d
          · subst hid; simp
          · simp [hi, hid, show ¬ i.val < d + 1 by omega]
      simp_rw [hite, Finset.sum_add_distrib]
      have hid : (∑ i : Fin nLib, if i.val = d then cktLen i else 0) = cktLen ⟨d, hk⟩ := by
        have : ∀ i : Fin nLib,
            (if i.val = d then cktLen i else 0) = if i = ⟨d, hk⟩ then cktLen ⟨d, hk⟩ else 0 := by
          intro i
          by_cases h1 : i = ⟨d, hk⟩
          · subst h1; simp
          · have h2 : i.val ≠ d := fun h => h1 (Fin.ext h)
            simp [h1, h2]
        simp [this]
      rw [hid]; simp [memLibCktBits_length, cktLen]
  have hsuf_len : ∀ k ≤ nLib,
      (((List.finRange nLib).drop k).flatMap (fun i => memLibCktBits l (nG i) (gs i))).length =
        ∑ i : Fin nLib, if k ≤ i.val then cktLen i else 0 := by
    intro k hk
    have hsplit := List.take_append_drop k (List.finRange nLib)
    have htot := congrArg (fun xs : List (Fin nLib) =>
      (xs.flatMap (fun i => memLibCktBits l (nG i) (gs i))).length) hsplit
    rw [List.flatMap_append, List.length_append, hpref_len k hk] at htot
    have hsum_tot :
        ((List.finRange nLib).flatMap (fun i => memLibCktBits l (nG i) (gs i))).length =
          ∑ i : Fin nLib, cktLen i := by
      have := hpref_len nLib le_rfl
      rw [List.take_of_length_le (by simp)] at this
      rw [this]; apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
    rw [hsum_tot] at htot
    have hsplit_sum : (∑ i : Fin nLib, cktLen i) =
        (∑ i : Fin nLib, if i.val < k then cktLen i else 0) +
        (∑ i : Fin nLib, if k ≤ i.val then cktLen i else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i.val < k <;> simp [hi, show k ≤ i.val ↔ ¬ i.val < k by omega]
    omega
  have hLoop : ∀ (nRem i0 : ℕ) (wmL : ℕ → ℕ) (remL : ℕ),
      i0 ≤ nLib → nRem = nLib - i0 →
      wmL sIdx = i0 →
      wmL ptrSlot = ptr0 + (∑ i : Fin nLib, if i.val < i0 then cktLen i else 0) →
      wmL libStart = lib0 → wmL libCountSlot = nLib → wmL lenSlot = l →
      wmL sConst1 = 1 → wmL sConst2 = 2 → wmL sConst6 = 6 →
      (∀ i : Fin nLib, wmL (lib0 + 2 * i.val) = nG i ∧ wmL (lib0 + 2 * i.val + 1) = gs0 i) →
      (∀ (i : Fin nLib) (j : Fin (nG i)),
        wmL (gs0 i + 6 * j.val) = (gs i j).1 ∧
        wmL (gs0 i + 6 * j.val + 1) = (gs i j).2.1 ∧
        wmL (gs0 i + 6 * j.val + 2) = (if (gs i j).2.2.1 then 1 else 0) ∧
        wmL (gs0 i + 6 * j.val + 3) = (if (gs i j).2.2.2.1 then 1 else 0) ∧
        wmL (gs0 i + 6 * j.val + 4) = (if (gs i j).2.2.2.2.1 then 1 else 0) ∧
        wmL (gs0 i + 6 * j.val + 5) = (if (gs i j).2.2.2.2.2 then 1 else 0)) →
      40 + (100 * w + 700) * nRem +
        (100 * w + 700 * l + 1200) * (∑ i : Fin nLib, if i0 ≤ i.val then nG i else 0) ≤ remL →
      ∃ wmL' remL',
        evalMemStmt w R A u Dc
          (.whileLt sIdx libCountSlot
            (mSeqList
              [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
                .binOp .mul sTmp1 sIdx sConst2, .binOp .add sRec libStart sTmp1,
                .loadInd sNumG sRec, .binOp .add sTmp1 sRec sConst1, .loadInd sGStart sTmp1,
                .setConst sGIdx 0,
                .whileLt sGIdx sNumG
                  (mSeqList
                    [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
                      .binOp .mul sTmp1 sGIdx sConst6, .binOp .add sGRec sGStart sTmp1,
                      .loadInd sIn1 sGRec, .binOp .add sTmp1 sGRec sConst1, .loadInd sIn2 sTmp1,
                      mEmitBitsBE ptrSlot sIn1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                      mEmitBitsBE ptrSlot sIn2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                      .binOp .add sGRec sGRec sConst2, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                      .binOp .add ptrSlot ptrSlot sConst1,
                      .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                      .binOp .add ptrSlot ptrSlot sConst1,
                      .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                      .binOp .add ptrSlot ptrSlot sConst1,
                      .binOp .add sGRec sGRec sConst1, .loadInd sTT sGRec, .storeInd ptrSlot sTT,
                      .binOp .add ptrSlot ptrSlot sConst1,
                      .binOp .add sGIdx sGIdx sConst1 ]),
                .setConst sTmp1 0, .storeInd ptrSlot sTmp1, .binOp .add ptrSlot ptrSlot sConst1,
                .binOp .add sIdx sIdx sConst1 ]))
          wmL om remL = some (wmL', om, remL') ∧
        remL - (40 + (100 * w + 700) * nRem +
          (100 * w + 700 * l + 1200) * (∑ i : Fin nLib, if i0 ≤ i.val then nG i else 0)) ≤ remL' ∧
        MemBufExt ptrSlot [sIdx, sGIdx, sRec, sNumG, sGStart, sGRec, sIn1, sIn2, sTT,
          sInnerIdx, sTmp1, sTmp2]
          (((List.finRange nLib).drop i0).flatMap (fun i => memLibCktBits l (nG i) (gs i)))
          wmL wmL' := by
    intro nRem
    induction nRem with
    | zero =>
      intro i0 wmL remL hi0 hn wmi wmp _ wmlc _ _ _ _ _ _ hrl
      have hin : i0 = nLib := by omega
      rw [evalMemStmt, dif_neg (by omega), if_neg (by rw [wmi, wmlc, hin]; omega)]
      have hdrop : (List.finRange nLib).drop i0 = [] := List.drop_of_length_le (by simp [hin])
      refine ⟨wmL, remL - 36, rfl, by omega, ?_, ?_, ?_⟩
      · simp [hdrop]
      · intro k hk; simp [hdrop] at hk
      · intro a _ _ _; rfl
    | succ d ih =>
      intro i0 wmL remL hi0 hn wmi wmp wmlib wmlc wml wm1 wm_c2 wm6 hlibL hgsL hrl
      have hin : i0 < nLib := by omega
      let cur : Fin nLib := ⟨i0, hin⟩
      set prefL := ∑ i : Fin nLib, if i.val < i0 then cktLen i else 0
      set pCur := ptr0 + prefL
      have hpref_next : (∑ i : Fin nLib, if i.val < i0 + 1 then cktLen i else 0) =
          prefL + cktLen cur := by
        have : ∀ i : Fin nLib, (if i.val < i0 + 1 then cktLen i else 0) =
            (if i.val < i0 then cktLen i else 0) + (if i = cur then cktLen cur else 0) := by
          intro i; by_cases hi : i.val < i0
          · simp [hi, show i.val < i0 + 1 by omega, show i ≠ cur by intro h; simp [cur, h] at hi]
          · by_cases heq : i = cur
            · subst heq; simp [cur]
            · simp [hi, show ¬ i.val < i0 + 1 by
                intro h; apply heq; apply Fin.ext; dsimp only [cur]; omega, heq]
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp only [↓reduceIte]; rfl
      have hpref_tot : prefL + cktLen cur ≤
          2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5) := by
        have hle : (∑ i : Fin nLib, if i.val < i0 + 1 then cktLen i else 0) ≤
            ∑ i : Fin nLib, cktLen i := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
        have htot_eq : ∑ i : Fin nLib, cktLen i =
            2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5) := by
          simp_rw [cktLen, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
            ← Finset.sum_mul]
          ring
        omega
      have hrem_split_g : (∑ i : Fin nLib, if i0 ≤ i.val then nG i else 0) =
          nG cur + (∑ i : Fin nLib, if i0 + 1 ≤ i.val then nG i else 0) := by
        have : ∀ i : Fin nLib, (if i0 ≤ i.val then nG i else 0) =
            (if i = cur then nG cur else 0) + (if i0 + 1 ≤ i.val then nG i else 0) := by
          intro i; by_cases heq : i = cur
          · subst heq; simp [cur]
          · by_cases hge : i0 + 1 ≤ i.val
            · simp [heq, hge, (by omega : i0 ≤ i.val)]
            · simp [heq, hge, show ¬ i0 ≤ i.val by
                intro h; apply heq; apply Fin.ext; dsimp only [cur]; omega]
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp only [↓reduceIte]
      have hrem_split_1 : (100 * w + 700) * (d + 1) =
          (100 * w + 700) + (100 * w + 700) * d := by ring
      have hrem_split_2 : (100 * w + 700 * l + 1200) *
          (∑ i : Fin nLib, if i0 ≤ i.val then nG i else 0) =
          (100 * w + 700 * l + 1200) * nG cur +
          (100 * w + 700 * l + 1200) *
            (∑ i : Fin nLib, if i0 + 1 ≤ i.val then nG i else 0) := by
        rw [hrem_split_g]; ring
      rw [hrem_split_1, hrem_split_2] at hrl
      have hrem_need : 36 + (66 * w + 500) + (260 + (100 * w + 700 * l + 1200) * nG cur) +
          (40 + (100 * w + 700) * d +
            (100 * w + 700 * l + 1200) * (∑ i : Fin nLib, if i0 + 1 ≤ i.val then nG i else 0)) ≤
          remL := by omega
      have hc_bd : pCur + (2 + nG cur * (2 * l + 5)) < 2 ^ w := by
        have hpt := hpref_tot; simp only [cktLen] at hpt; dsimp only [pCur]; omega
      obtain ⟨wm9, rem9, hbody, hrem9_ge, hwmi9, hExt9⟩ :=
        evalMemStmt_mEmitLib_step ptrSlot libStart libCountSlot lenSlot sConst1 sConst2 sConst6
          sIdx sGIdx sRec sNumG sGStart sGRec sIn1 sIn2 sTT sInnerIdx sTmp1 sTmp2 hDisj hw
          wmL om lib0 nLib l pCur i0 d remL
          (∑ i : Fin nLib, if i0 + 1 ≤ i.val then nG i else 0) nG gs0 gs cur rfl hin hl_w
          hlib_w hgs_w hgs_in_w wmi wmp wmlib wml wm1 wm_c2 wm6 hlibL hgsL
          (fun x hx => by have := hslots_lt x hx; dsimp only [pCur]; omega)
          (fun k hk => by
            have hd := hlib_lt_slots k hk
            refine ⟨hd.1, fun ⟨h1_, h2_⟩ => hd.2 ⟨by dsimp only [pCur] at h1_; omega, ?_⟩⟩
            have hpt := hpref_tot; simp only [cktLen] at hpt; dsimp only [pCur] at h2_; omega)
          (fun i k hk => by
            have hd := hgs_lt_slots i k hk
            refine ⟨hd.1, fun ⟨h1_, h2_⟩ => hd.2 ⟨by dsimp only [pCur] at h1_; omega, ?_⟩⟩
            have hpt := hpref_tot; simp only [cktLen] at hpt; dsimp only [pCur] at h2_; omega)
          hc_bd hrem_need
      have h9_le := evalMemStmt_rem_le _ _ _ _ _ _ _ hbody
      rw [evalMemStmt, dif_neg (by omega), if_pos (by rw [wmi, wmlc]; exact hin), hbody]
      dsimp only
      rw [dif_neg (by omega)]
      have hpres : ∀ s ∈ [libStart, libCountSlot, lenSlot, sConst1, sConst2, sConst6],
          wm9 s = wmL s := by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hExt9.2.2 _ hne_1_0
            (by simp [hne_1_7, hne_1_8, hne_1_9, hne_1_10, hne_1_11, hne_1_12,
              hne_1_13, hne_1_14, hne_1_15, hne_1_16, hne_1_17, hne_1_18])
            (by rw [wmp]; intro h; rw [memLibCktBits_length] at h
                have := hslots_lt s (by simp); omega)
        · exact hExt9.2.2 _ hne_2_0
            (by simp [hne_2_7, hne_2_8, hne_2_9, hne_2_10, hne_2_11, hne_2_12,
              hne_2_13, hne_2_14, hne_2_15, hne_2_16, hne_2_17, hne_2_18])
            (by rw [wmp]; intro h; rw [memLibCktBits_length] at h
                have := hslots_lt s (by simp); omega)
        · exact hExt9.2.2 _ hne_3_0
            (by simp [hne_3_7, hne_3_8, hne_3_9, hne_3_10, hne_3_11, hne_3_12,
              hne_3_13, hne_3_14, hne_3_15, hne_3_16, hne_3_17, hne_3_18])
            (by rw [wmp]; intro h; rw [memLibCktBits_length] at h
                have := hslots_lt s (by simp); omega)
        · exact hExt9.2.2 _ hne_4_0
            (by simp [hne_4_7, hne_4_8, hne_4_9, hne_4_10, hne_4_11, hne_4_12,
              hne_4_13, hne_4_14, hne_4_15, hne_4_16, hne_4_17, hne_4_18])
            (by rw [wmp]; intro h; rw [memLibCktBits_length] at h
                have := hslots_lt s (by simp); omega)
        · exact hExt9.2.2 _ hne_5_0
            (by simp [hne_5_7, hne_5_8, hne_5_9, hne_5_10, hne_5_11, hne_5_12,
              hne_5_13, hne_5_14, hne_5_15, hne_5_16, hne_5_17, hne_5_18])
            (by rw [wmp]; intro h; rw [memLibCktBits_length] at h
                have := hslots_lt s (by simp); omega)
        · exact hExt9.2.2 _ hne_6_0
            (by simp [hne_6_7, hne_6_8, hne_6_9, hne_6_10, hne_6_11, hne_6_12,
              hne_6_13, hne_6_14, hne_6_15, hne_6_16, hne_6_17, hne_6_18])
            (by rw [wmp]; intro h; rw [memLibCktBits_length] at h
                have := hslots_lt s (by simp); omega)
      obtain ⟨wmL', remL', hevRec, hremRec, hExtRec⟩ :=
        ih (i0 + 1) wm9 (rem9 - 30) (by omega) (by omega)
          hwmi9 (by
            rw [hExt9.1, wmp, memLibCktBits_length,
              show 2 + nG cur * (2 * l + 5) = cktLen cur from rfl]
            dsimp only [pCur]; rw [Nat.add_assoc, ← hpref_next])
          (hpres libStart (by simp) |>.trans wmlib)
          (hpres libCountSlot (by simp) |>.trans wmlc)
          (hpres lenSlot (by simp) |>.trans wml)
          (hpres sConst1 (by simp) |>.trans wm1)
          (hpres sConst2 (by simp) |>.trans wm_c2)
          (hpres sConst6 (by simp) |>.trans wm6)
          (fun i => by
            have hi := hlibL i
            have h0s := hlib_lt_slots (2 * i.val) (by omega)
            have h1s := hlib_lt_slots (2 * i.val + 1) (by omega)
            have hpt := hpref_tot; simp only [cktLen] at hpt; dsimp only [pCur] at *
            refine ⟨?_, ?_⟩
            · rw [hExt9.2.2 _ (fun h => h0s.1 (by simp [h]))
                (fun h => h0s.1 (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]))
                (by rw [wmp]; intro h; rw [memLibCktBits_length] at h
                    apply h0s.2; exact ⟨by omega, by omega⟩), hi.1]
            · have ha_eq : lib0 + 2 * i.val + 1 = lib0 + (2 * i.val + 1) := by omega
              rw [ha_eq, hExt9.2.2 _ (fun h => h1s.1 (by simp [h]))
                (fun h => h1s.1 (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]))
                (by rw [wmp]; intro h; rw [memLibCktBits_length] at h
                    apply h1s.2; exact ⟨by omega, by omega⟩), ← ha_eq, hi.2])
          (fun i j => by
            have hij := hgsL i j
            have hpt := hpref_tot; simp only [cktLen] at hpt; dsimp only [pCur] at *
            have hd : ∀ d, d < 6 → wm9 (gs0 i + 6 * j.val + d) = wmL (gs0 i + 6 * j.val + d) :=
              fun d hd => by
                have hks := hgs_lt_slots i (6 * j.val + d) (by omega)
                rw [show gs0 i + 6 * j.val + d = gs0 i + (6 * j.val + d) by omega]
                exact hExt9.2.2 _ (fun h => hks.1 (by simp [h]))
                  (fun h => hks.1 (by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]))
                  (by rw [wmp]; intro h; rw [memLibCktBits_length] at h
                      apply hks.2; exact ⟨by omega, by omega⟩)
            have h0 := hd 0 (by decide)
            rw [Nat.add_zero] at h0
            exact ⟨by rw [h0, hij.1], by rw [hd 1 (by decide), hij.2.1],
              by rw [hd 2 (by decide), hij.2.2.1], by rw [hd 3 (by decide), hij.2.2.2.1],
              by rw [hd 4 (by decide), hij.2.2.2.2.1], by rw [hd 5 (by decide), hij.2.2.2.2.2]⟩)
          (by omega)
      refine ⟨wmL', remL', hevRec, by rw [hrem_split_1, hrem_split_2]; omega, ?_⟩
      have hExtComb := memBufExt_trans hExt9 hExtRec
        (fun x hx => hx) (fun x hx => hx)
        (fun y hy => by
          rw [wmp]
          have := hslots_lt y (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl <;> simp)
          omega)
        (by rw [wmp]; have := hslots_lt ptrSlot (by simp); omega)
      have hdrop_eq : (List.finRange nLib).drop i0 =
          ⟨i0, hin⟩ :: (List.finRange nLib).drop (i0 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hin])]; simp
      simpa [hdrop_eq, cur] using hExtComb
  have hev_i : evalMemStmt w R A u Dc (.setConst sIdx 0) wm om rem =
      some (Function.update wm sIdx 0, om, rem - 18) := by
    simp [evalMemStmt, show ¬ rem < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm0 := Function.update wm sIdx 0
  have hExt0 : MemBufExt ptrSlot [sIdx] [] wm wm0 :=
    ⟨by simp [wm0, Function.update_of_ne (hne_0_7)],
      fun k hk => by simp at hk,
      fun a _ hsc _ => by
        simp only [List.mem_singleton] at hsc; dsimp only [wm0]
        exact Function.update_of_ne hsc _ _⟩
  obtain ⟨wm1, rem1, hevL, hremL, hExtL⟩ :=
    hLoop nLib 0 wm0 (rem - 18) (Nat.zero_le _) (Nat.sub_zero nLib).symm
      (by simp [wm0]) (by simp [wm0, Function.update_of_ne (hne_0_7), ptr0])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_1_7), hS_lib])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_2_7), hS_lc])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_3_7), hS_l])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_4_7), hS_1])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_5_7), hS_2])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_6_7), hS_6])
      (fun i => by
        have hi := hlib_mem i
        have h0 : lib0 + 2 * i.val ≠ sIdx := fun h =>
          (hlib_lt_slots (2 * i.val) (by omega)).1 (by rw [h]; simp)
        have h1 : lib0 + 2 * i.val + 1 ≠ sIdx := fun h =>
          (hlib_lt_slots (2 * i.val + 1) (by omega)).1 (by rw [← Nat.add_assoc, h]; simp)
        exact ⟨by dsimp only [wm0]; rw [Function.update_of_ne h0, hi.1],
          by dsimp only [wm0]; rw [Function.update_of_ne h1, hi.2]⟩)
      (fun i j => by
        have hij := hgs_mem i j
        have hd : ∀ d, d < 6 → wm0 (gs0 i + 6 * j.val + d) = wm (gs0 i + 6 * j.val + d) :=
          fun d hd => by
            have hks := hgs_lt_slots i (6 * j.val + d) (by omega)
            rw [show gs0 i + 6 * j.val + d = gs0 i + (6 * j.val + d) by omega]
            exact Function.update_of_ne (fun h => hks.1 (by simp [h])) _ _
        have h0 := hd 0 (by decide)
        rw [Nat.add_zero] at h0
        exact ⟨by rw [h0, hij.1], by rw [hd 1 (by decide), hij.2.1],
          by rw [hd 2 (by decide), hij.2.2.1], by rw [hd 3 (by decide), hij.2.2.2.1],
          by rw [hd 4 (by decide), hij.2.2.2.2.1], by rw [hd 5 (by decide), hij.2.2.2.2.2]⟩)
      (by simpa using (by omega : 40 + (100 * w + 700) * nLib +
        (100 * w + 700 * l + 1200) * (∑ i : Fin nLib, nG i) ≤ rem - 18))
  simp only [Nat.zero_le, ↓reduceIte] at hremL
  have hlen_all : ((List.finRange nLib).flatMap (fun i => memLibCktBits l (nG i) (gs i))).length =
      2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5) := by
    rw [List.length_flatMap]
    simp_rw [memLibCktBits_length]
    rw [← Fin.sum_univ_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, ← Finset.sum_mul]
    ring
  have h1p : wm1 ptrSlot = ptr0 + (2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5)) := by
    rw [hExtL.1, hExt0.1, List.drop_zero, hlen_all]; simp [ptr0]
  have hev_z : evalMemStmt w R A u Dc (.setConst sTmp1 0) wm1 om rem1 =
      some (Function.update wm1 sTmp1 0, om, rem1 - 18) := by
    simp [evalMemStmt, show ¬ rem1 < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm2 := Function.update wm1 sTmp1 0
  have hev_sz : evalMemStmt w R A u Dc (.storeInd ptrSlot sTmp1) wm2 om (rem1 - 18) =
      some (Function.update wm2 (ptr0 + (2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5))) 0, om,
        rem1 - 18 - 30) := by
    have h2p : wm2 ptrSlot = ptr0 + (2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5)) := by
      dsimp only [wm2]
      rw [Function.update_of_ne (hne_0_17), h1p]
    simp [evalMemStmt, show ¬ rem1 - 18 < 30 by omega, h2p, wm2]
  set wm3 := Function.update wm2 (ptr0 + (2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5))) 0
  have hExt0L := memBufExt_trans hExt0 hExtL
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp) (fun x hx => hx)
    (fun y hy => by
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp)
      omega)
    (by exact hslots_lt ptrSlot (by simp))
  have h3_1 : wm3 sConst1 = 1 := by
    dsimp only [wm3, wm2]
    rw [Function.update_of_ne (by have := hslots_lt sConst1 (by simp); omega),
      Function.update_of_ne (hne_4_17),
      hExt0L.2.2 _ (hne_4_0) (by simp [hne_4_7,
        hne_4_8, hne_4_9, hne_4_10,
        hne_4_11, hne_4_12, hne_4_13,
        hne_4_14, hne_4_15, hne_4_16,
        hne_4_17, hne_4_18])
        (by intro h; have := hslots_lt sConst1 (by simp); omega), hS_1]
  have h3p : wm3 ptrSlot = ptr0 + (2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5)) := by
    dsimp only [wm3, wm2]
    rw [Function.update_of_ne (by have := hslots_lt ptrSlot (by simp); omega),
      Function.update_of_ne (hne_0_17), h1p]
  have hev_inc : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wm3 om
      (rem1 - 18 - 30) =
      some (Function.update wm3 ptrSlot
        (ptr0 + (2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5)) + 1), om,
        rem1 - 18 - 30 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem1 - 18 - 30 < 42 by omega), h3p, h3_1,
      evalMemBinOp_add_eq (by
        omega : ptr0 + (2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5)) + 1 < 2 ^ w)]
  set wm4 := Function.update wm3 ptrSlot
    (ptr0 + (2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5)) + 1)
  have hExtEnd : MemBufExt ptrSlot [sTmp1] [false] wm1 wm4 := by
    refine ⟨by simp [wm4, h1p, Nat.add_assoc], fun k hk => ?_, fun a ha hsc har => ?_⟩
    · have hk0 : k = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at hk; exact hk
      subst hk0; rw [h1p, Nat.add_zero]
      dsimp only [wm4, wm3]
      rw [Function.update_of_ne (by have := hslots_lt ptrSlot (by simp); omega),
        Function.update_self]
      rfl
    · simp only [List.mem_singleton] at hsc
      have hne_end : a ≠ ptr0 + (2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5)) :=
          fun h => by
        apply har; rw [h, h1p]; exact ⟨le_rfl, by simp⟩
      simp [wm4, wm3, wm2, Function.update_of_ne ha, Function.update_of_ne hne_end,
        Function.update_of_ne hsc]
  have hExtAll := memBufExt_trans hExt0L hExtEnd
    (fun x hx => hx) (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp)
    (fun x hx => by
      simp only [List.mem_singleton] at hx; rw [hx]
      exact hslots_lt sTmp1 (by simp))
    (by exact hslots_lt ptrSlot (by simp))
  refine ⟨wm4, rem1 - 18 - 30 - 42, ?_, ?_, ?_⟩
  · dsimp only [mEmitLib]
    rw [evalMemStmt_mSeqList_cons (by simp) hev_i (Nat.sub_le _ _),
      evalMemStmt_mSeqList_cons (by simp) hevL (evalMemStmt_rem_le _ _ _ _ _ _ _ hevL),
      evalMemStmt_mSeqList_cons (by simp) hev_z (Nat.sub_le _ _),
      evalMemStmt_mSeqList_cons (by simp) hev_sz (Nat.sub_le _ _),
      evalMemStmt_mSeqList_singleton, hev_inc]
  · simp at hremL; omega
  · simpa [List.nil_append, List.drop_zero] using hExtAll

/-- Bitstring of one serialized `SymOp` record matching `encodeSymOp`. -/
def memSymOpBits (l tag f1 f2 f3 f4 nArgs : ℕ) (args : Fin nArgs → ℕ × ℕ) : List Bool :=
  if tag = 0 then
    [true, false] ++ memBitsBE l f1 ++ [f2 == 1] ++ memBitsBE l f3 ++
      ((List.finRange nArgs).flatMap (fun j => memArgBits l (args j).1 (args j).2) ++ [false])
  else
    [true, true] ++ memBitsBE l f1 ++ memBitsBE l f2 ++ memBitsBE l f3 ++ memBitsBE l f4 ++
      ((List.finRange nArgs).flatMap (fun j => memArgBits l (args j).1 (args j).2) ++ [false])

lemma memSymOpBits_length (l tag f1 f2 f3 f4 nArgs : ℕ) (args : Fin nArgs → ℕ × ℕ) :
    (memSymOpBits l tag f1 f2 f3 f4 nArgs args).length =
      (if tag = 0 then 2 * l + 4 else 4 * l + 3) + nArgs * (2 * l + 1) := by
  unfold memSymOpBits memBitsBE
  split_ifs <;> simp [List.length_flatMap, memArgBits_length] <;> omega

private lemma sub_le_chain {a b c d : ℕ} (h1 : a - b ≤ c) (h2 : c - 72 ≤ d) :
    a - (b + 72) ≤ d := by omega

private lemma ops_b_le_4 (w : ℕ) :
    66 * w + 144 + 72 + 72 + 72 + 72 + 72 ≤ 66 * w + 700 := by omega

private lemma ops_b_le_5 (w : ℕ) :
    66 * w + 144 + 72 + 72 + 72 + 72 + 72 + 72 ≤ 66 * w + 700 := by omega

private lemma ops_b_le_6 (w : ℕ) :
    66 * w + 144 + 72 + 72 + 72 + 72 + 72 + 72 + 72 ≤ 66 * w + 700 := by omega

private lemma ops_rem_avail {remL remC x1 x2 x3 x4 x5 b0 b : ℕ}
    (h1 : 36 + b0 + x1 + x2 + x3 + x4 + x5 ≤ remL)
    (h2 : remL - 36 - b ≤ remC) (hb : b + 72 ≤ b0) :
    72 + (x1 + x2 + x3) + (x4 + x5) ≤ remC := by omega

private lemma evalMemStmt_mEmitSymOps_hdr {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot opsStart opsCountSlot lenSlot sConst1 sConst2 sConst7
      sIdx sRec sTag sF1 sF2 sF3 sF4 sNumA sAStart sAIdx sARec sOff sStr
      sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
      sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 4 ≤ w) (wmL om : ℕ → ℕ) (ops0 nOps l pCur i0 d remL tailSum : ℕ)
    (ops : Fin nOps → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (args : (i : Fin nOps) → Fin (ops i).2.2.2.2.2.1 → ℕ × ℕ)
    (cur : Fin nOps) (hcur_val : cur.val = i0) (hi0 : i0 < nOps)
    (wmi : wmL sIdx = i0) (wmp : wmL ptrSlot = pCur) (wmops : wmL opsStart = ops0)
    (wml : wmL lenSlot = l) (wm1 : wmL sConst1 = 1) (wm2 : wmL sConst2 = 2)
    (wm7 : wmL sConst7 = 7) (hops_w : ops0 + 7 * nOps < 2 ^ w) (hp_1_w : pCur + 1 < 2 ^ w)
    (hopsL : ∀ i : Fin nOps,
      wmL (ops0 + 7 * i.val) = (ops i).1 ∧ wmL (ops0 + 7 * i.val + 1) = (ops i).2.1 ∧
      wmL (ops0 + 7 * i.val + 2) = (ops i).2.2.1 ∧ wmL (ops0 + 7 * i.val + 3) = (ops i).2.2.2.1 ∧
      wmL (ops0 + 7 * i.val + 4) = (ops i).2.2.2.2.1 ∧
      wmL (ops0 + 7 * i.val + 5) = (ops i).2.2.2.2.2.1 ∧
      wmL (ops0 + 7 * i.val + 6) = (ops i).2.2.2.2.2.2)
    (hargsL : ∀ (i : Fin nOps) (j : Fin (ops i).2.2.2.2.2.1),
      wmL ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
      wmL ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2)
    (hslots_lt : ∀ x ∈ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
      sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2], x < pCur)
    (hops_lt_slots : ∀ k < 7 * nOps,
      ops0 + k ∉ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2])
    (hargs_lt_slots : ∀ (i : Fin nOps) (k : ℕ), k < 2 * (ops i).2.2.2.2.2.1 →
      (ops i).2.2.2.2.2.2 + k ∉ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2,
        sConst7, sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff,
        sStr, sInnerIdx, sTmp1, sTmp2] ∧
      (ops i).2.2.2.2.2.2 + k ≠ pCur)
    (hrem_need : 36 + (66 * w + 700) + 24 + (500 + 1500 * l) +
        (160 + (100 * w + 700 * l + 700) * (ops cur).2.2.2.2.2.1) + 72 +
        (40 + (100 * w + 1500 * l + 1500) * d + (100 * w + 700 * l + 700) * tailSum) ≤ remL) :
    ∃ wmL7 remL7,
      evalMemStmt w R A u Dc
        (mSeqList
          [ .binOp .mul sTmp1 sIdx sConst7, .binOp .add sRec opsStart sTmp1, .loadInd sTag sRec,
            .binOp .add sRec sRec sConst1, .loadInd sF1 sRec,
            .binOp .add sRec sRec sConst1, .loadInd sF2 sRec,
            .binOp .add sRec sRec sConst1, .loadInd sF3 sRec,
            .binOp .add sRec sRec sConst1, .loadInd sF4 sRec,
            .binOp .add sRec sRec sConst1, .loadInd sNumA sRec,
            .binOp .add sRec sRec sConst1, .loadInd sAStart sRec,
            .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1 ])
        wmL om (remL - 36) = some (wmL7, om, remL7) ∧
      remL - 36 - (66 * w + 700) ≤ remL7 ∧
      24 + (500 + 1500 * l) + (160 + (100 * w + 700 * l + 700) * (ops cur).2.2.2.2.2.1) +
        (72 + (40 + (100 * w + 1500 * l + 1500) * d + (100 * w + 700 * l + 700) * tailSum)) ≤
        remL7 ∧
      wmL7 ptrSlot = pCur + 1 ∧ wmL7 sTag = (ops cur).1 ∧ wmL7 sF1 = (ops cur).2.1 ∧
      wmL7 sF2 = (ops cur).2.2.1 ∧ wmL7 sF3 = (ops cur).2.2.2.1 ∧
      wmL7 sF4 = (ops cur).2.2.2.2.1 ∧ wmL7 sNumA = (ops cur).2.2.2.2.2.1 ∧
      wmL7 sAStart = (ops cur).2.2.2.2.2.2 ∧ wmL7 lenSlot = l ∧
      wmL7 sConst1 = 1 ∧ wmL7 sConst2 = 2 ∧
      (∀ j : Fin (ops cur).2.2.2.2.2.1,
        wmL7 ((ops cur).2.2.2.2.2.2 + 2 * j.val) = (args cur j).1 ∧
        wmL7 ((ops cur).2.2.2.2.2.2 + 2 * j.val + 1) = (args cur j).2) ∧
      MemBufExt ptrSlot [sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sTmp1]
        [true] wmL wmL7 := by
  have hInj : Function.Injective ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2,
      sConst7, sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 23, i ≠ j →
      ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2].get j) := fun i j hij => hInj.ne hij
  have hne_0_4 : ptrSlot ≠ sConst1 := hne_s ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_0_8 : ptrSlot ≠ sRec := hne_s ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_0_9 : ptrSlot ≠ sTag := hne_s ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_0_10 : ptrSlot ≠ sF1 := hne_s ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_0_11 : ptrSlot ≠ sF2 := hne_s ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_0_12 : ptrSlot ≠ sF3 := hne_s ⟨0, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_0_13 : ptrSlot ≠ sF4 := hne_s ⟨0, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_0_14 : ptrSlot ≠ sNumA := hne_s ⟨0, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_0_15 : ptrSlot ≠ sAStart := hne_s ⟨0, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_0_21 : ptrSlot ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_1_21 : opsStart ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_3_0 : lenSlot ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_8 : lenSlot ≠ sRec := hne_s ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_3_9 : lenSlot ≠ sTag := hne_s ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_3_10 : lenSlot ≠ sF1 := hne_s ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_3_11 : lenSlot ≠ sF2 := hne_s ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_3_12 : lenSlot ≠ sF3 := hne_s ⟨3, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_3_13 : lenSlot ≠ sF4 := hne_s ⟨3, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_3_14 : lenSlot ≠ sNumA := hne_s ⟨3, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_3_15 : lenSlot ≠ sAStart := hne_s ⟨3, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_3_21 : lenSlot ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_4_0 : sConst1 ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_8 : sConst1 ≠ sRec := hne_s ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_4_9 : sConst1 ≠ sTag := hne_s ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_4_10 : sConst1 ≠ sF1 := hne_s ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_4_11 : sConst1 ≠ sF2 := hne_s ⟨4, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_4_12 : sConst1 ≠ sF3 := hne_s ⟨4, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_4_13 : sConst1 ≠ sF4 := hne_s ⟨4, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_4_14 : sConst1 ≠ sNumA := hne_s ⟨4, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_4_15 : sConst1 ≠ sAStart := hne_s ⟨4, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_4_21 : sConst1 ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_5_0 : sConst2 ≠ ptrSlot := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_8 : sConst2 ≠ sRec := hne_s ⟨5, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_5_9 : sConst2 ≠ sTag := hne_s ⟨5, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_5_10 : sConst2 ≠ sF1 := hne_s ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_5_11 : sConst2 ≠ sF2 := hne_s ⟨5, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_5_12 : sConst2 ≠ sF3 := hne_s ⟨5, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_5_13 : sConst2 ≠ sF4 := hne_s ⟨5, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_5_14 : sConst2 ≠ sNumA := hne_s ⟨5, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_5_15 : sConst2 ≠ sAStart := hne_s ⟨5, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_5_21 : sConst2 ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_8_9 : sRec ≠ sTag := hne_s ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_8_10 : sRec ≠ sF1 := hne_s ⟨8, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_8_11 : sRec ≠ sF2 := hne_s ⟨8, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_8_12 : sRec ≠ sF3 := hne_s ⟨8, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_8_13 : sRec ≠ sF4 := hne_s ⟨8, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_8_14 : sRec ≠ sNumA := hne_s ⟨8, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_8_15 : sRec ≠ sAStart := hne_s ⟨8, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_9_0 : sTag ≠ ptrSlot := hne_s ⟨9, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_9_8 : sTag ≠ sRec := hne_s ⟨9, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_9_10 : sTag ≠ sF1 := hne_s ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_9_11 : sTag ≠ sF2 := hne_s ⟨9, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_9_12 : sTag ≠ sF3 := hne_s ⟨9, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_9_13 : sTag ≠ sF4 := hne_s ⟨9, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_9_14 : sTag ≠ sNumA := hne_s ⟨9, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_9_15 : sTag ≠ sAStart := hne_s ⟨9, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_10_0 : sF1 ≠ ptrSlot := hne_s ⟨10, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_10_8 : sF1 ≠ sRec := hne_s ⟨10, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_10_11 : sF1 ≠ sF2 := hne_s ⟨10, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_10_12 : sF1 ≠ sF3 := hne_s ⟨10, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_10_13 : sF1 ≠ sF4 := hne_s ⟨10, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_10_14 : sF1 ≠ sNumA := hne_s ⟨10, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_10_15 : sF1 ≠ sAStart := hne_s ⟨10, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_11_0 : sF2 ≠ ptrSlot := hne_s ⟨11, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_11_8 : sF2 ≠ sRec := hne_s ⟨11, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_11_12 : sF2 ≠ sF3 := hne_s ⟨11, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_11_13 : sF2 ≠ sF4 := hne_s ⟨11, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_11_14 : sF2 ≠ sNumA := hne_s ⟨11, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_11_15 : sF2 ≠ sAStart := hne_s ⟨11, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_12_0 : sF3 ≠ ptrSlot := hne_s ⟨12, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_12_8 : sF3 ≠ sRec := hne_s ⟨12, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_12_13 : sF3 ≠ sF4 := hne_s ⟨12, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_12_14 : sF3 ≠ sNumA := hne_s ⟨12, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_12_15 : sF3 ≠ sAStart := hne_s ⟨12, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_13_0 : sF4 ≠ ptrSlot := hne_s ⟨13, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_13_8 : sF4 ≠ sRec := hne_s ⟨13, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_13_14 : sF4 ≠ sNumA := hne_s ⟨13, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_13_15 : sF4 ≠ sAStart := hne_s ⟨13, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_14_0 : sNumA ≠ ptrSlot := hne_s ⟨14, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_14_8 : sNumA ≠ sRec := hne_s ⟨14, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_14_15 : sNumA ≠ sAStart := hne_s ⟨14, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_15_0 : sAStart ≠ ptrSlot := hne_s ⟨15, by decide⟩ ⟨0, by decide⟩ (by decide)
  set opCur := ops cur
  have hcur_mem := hopsL cur
  rw [hcur_val] at hcur_mem
  have h7i_lt : 7 * i0 < 7 * nOps := Nat.mul_lt_mul_of_pos_left hi0 (by omega)
  have hev1 : evalMemStmt w R A u Dc (.binOp .mul sTmp1 sIdx sConst7) wmL om (remL - 36) =
      some (Function.update wmL sTmp1 (i0 * 7), om, remL - 36 - (66 * w + 72)) := by
    simp only [evalMemStmt, if_neg (show ¬ remL - 36 < 66 * w + 72 by omega), wmi, wm7,
      evalMemBinOp, if_pos (⟨by omega, by
        have : 2 ^ 3 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega⟩ : i0 * 7 < 2 ^ w ∧ 7 < 2 ^ (w - 1))]
  set wm1' := Function.update wmL sTmp1 (i0 * 7)
  set rem1 := remL - 36 - (66 * w + 72)
  have hev2 : evalMemStmt w R A u Dc (.binOp .add sRec opsStart sTmp1) wm1' om rem1 =
      some (Function.update wm1' sRec (ops0 + 7 * i0), om, rem1 - 42) := by
    have h1_ops : wm1' opsStart = ops0 := by
      dsimp only [wm1']; rw [Function.update_of_ne (hne_1_21), wmops]
    simp only [evalMemStmt, if_neg (show ¬ rem1 < 42 by omega), h1_ops,
      show wm1' sTmp1 = i0 * 7 by simp [wm1'],
      evalMemBinOp_add_eq (by omega : ops0 + i0 * 7 < 2 ^ w),
      show ops0 + i0 * 7 = ops0 + 7 * i0 by ring]
  set wm2_s := Function.update wm1' sRec (ops0 + 7 * i0)
  set rem2 := rem1 - 42
  have h2_ops : ∀ k < 7 * nOps, wm2_s (ops0 + k) = wmL (ops0 + k) := fun k hk => by
    have hks := hops_lt_slots k hk
    dsimp only [wm2_s, wm1']
    rw [Function.update_of_ne (fun h => hks (by simp [h])),
      Function.update_of_ne (fun h => hks (by simp [h]))]
  have h2_tag : wm2_s (ops0 + 7 * i0) = opCur.1 := by
    rw [h2_ops (7 * i0) (by omega), hcur_mem.1]
  have hev3 : evalMemStmt w R A u Dc (.loadInd sTag sRec) wm2_s om rem2 =
      some (Function.update wm2_s sTag opCur.1, om, rem2 - 30) := by
    simp [evalMemStmt, show ¬ rem2 < 30 by omega,
      show wm2_s sRec = ops0 + 7 * i0 by simp [wm2_s], h2_tag]
  set wm3 := Function.update wm2_s sTag opCur.1
  set rem3 := rem2 - 30
  have h3_pres : ∀ a, a ≠ sTmp1 → a ≠ sRec → a ≠ sTag → wm3 a = wmL a := fun a h1 h2 h3 => by
    simp [wm3, wm2_s, wm1', Function.update_of_ne h3, Function.update_of_ne h2,
      Function.update_of_ne h1]
  have hLdStep : ∀ (dst : ℕ) (fOff val : ℕ) (wmS : ℕ → ℕ) (remS : ℕ),
      dst ∈ [sF1, sF2, sF3, sF4, sNumA, sAStart] →
      1 ≤ fOff → fOff ≤ 6 →
      wmS sRec = ops0 + 7 * i0 + (fOff - 1) → wmS sConst1 = 1 →
      wmS (ops0 + 7 * i0 + fOff) = val → 72 ≤ remS →
      ∃ wmS' remS',
        evalMemStmt w R A u Dc
          (mSeqList [.binOp .add sRec sRec sConst1, .loadInd dst sRec]) wmS om remS =
          some (wmS', om, remS') ∧
        remS - 72 ≤ remS' ∧ wmS' dst = val ∧ wmS' sRec = ops0 + 7 * i0 + fOff ∧
        (∀ a, a ≠ sRec → a ≠ dst → wmS' a = wmS a) := by
    intro dst fOff val wmS remS hdst hf1 hf2 hSr hS1 hSv hrs
    have heva : evalMemStmt w R A u Dc (.binOp .add sRec sRec sConst1) wmS om remS =
        some (Function.update wmS sRec (ops0 + 7 * i0 + fOff), om, remS - 42) := by
      simp only [evalMemStmt, if_neg (show ¬ remS < 42 by omega), hSr, hS1,
        evalMemBinOp_add_eq (by omega : ops0 + 7 * i0 + (fOff - 1) + 1 < 2 ^ w),
        show ops0 + 7 * i0 + (fOff - 1) + 1 = ops0 + 7 * i0 + fOff by omega]
    set wmSa := Function.update wmS sRec (ops0 + 7 * i0 + fOff)
    have hSa_v : wmSa (ops0 + 7 * i0 + fOff) = val := by
      have hne : ops0 + 7 * i0 + fOff ≠ sRec := fun h => by
        rw [Nat.add_assoc] at h
        exact hops_lt_slots (7 * i0 + fOff) (by omega) (by simp [h])
      dsimp only [wmSa]; rw [Function.update_of_ne hne, hSv]
    have hevb : evalMemStmt w R A u Dc (.loadInd dst sRec) wmSa om (remS - 42) =
        some (Function.update wmSa dst val, om, remS - 42 - 30) := by
      simp [evalMemStmt, show ¬ remS - 42 < 30 by omega,
        show wmSa sRec = ops0 + 7 * i0 + fOff by simp [wmSa], hSa_v]
    set wmSb := Function.update wmSa dst val
    have hne_rd : sRec ≠ dst := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdst
      rcases hdst with rfl | rfl | rfl | rfl | rfl | rfl <;> [
        exact hne_8_10; exact hne_8_11; exact hne_8_12;
        exact hne_8_13; exact hne_8_14; exact hne_8_15]
    refine ⟨wmSb, remS - 42 - 30, ?_, by omega, by simp [wmSb],
      by dsimp only [wmSb]; rw [Function.update_of_ne hne_rd]; simp [wmSa],
      fun a har had => by simp [wmSb, wmSa, Function.update_of_ne had, Function.update_of_ne har]⟩
    dsimp only [mSeqList]; rw [evalMemStmt_seq_of_eq heva (by omega), hevb]
  have h3_rec : wm3 sRec = ops0 + 7 * i0 := by
    dsimp only [wm3]; rw [Function.update_of_ne (hne_8_9)]; simp [wm2_s]
  have h3_1 : wm3 sConst1 = 1 := by
    simp [wm3, wm2_s, wm1', Function.update_of_ne (hne_4_9),
      Function.update_of_ne (hne_4_8), Function.update_of_ne (hne_4_21), wm1]
  have h3_ops : ∀ k < 7 * nOps, wm3 (ops0 + k) = wmL (ops0 + k) := fun k hk => by
    dsimp only [wm3]
    rw [Function.update_of_ne (fun h => hops_lt_slots k hk (by simp [h])), h2_ops k hk]
  have hsF1 := hLdStep sF1 1 opCur.2.1 wm3 rem3 (by simp) (by decide) (by decide)
    (by rw [h3_rec]; simp) h3_1
    (by rw [Nat.add_assoc, h3_ops (7 * i0 + 1) (by omega), ← Nat.add_assoc]; exact hcur_mem.2.1)
    (by omega)
  rcases hsF1 with ⟨wmL1, remL1, hevL1, hremL1, hL1v, hL1r, hL1o⟩
  have hL1_1 : wmL1 sConst1 = 1 := by rw [hL1o _ (hne_4_8) (hne_4_10), h3_1]
  have hL1_ops : ∀ k < 7 * nOps, wmL1 (ops0 + k) = wmL (ops0 + k) := fun k hk => by
    have hks := hops_lt_slots k hk
    rw [hL1o _ (fun h => hks (by simp [h])) (fun h => hks (by simp [h])), h3_ops k hk]
  have hsF2 := hLdStep sF2 2 opCur.2.2.1 wmL1 remL1 (by simp) (by decide) (by decide)
    (by rw [hL1r]) hL1_1
    (by rw [Nat.add_assoc, hL1_ops (7 * i0 + 2) (by omega), ← Nat.add_assoc]
        exact hcur_mem.2.2.1) (by omega)
  rcases hsF2 with ⟨wmL2, remL2, hevL2, hremL2, hL2v, hL2r, hL2o⟩
  have hL2_1 : wmL2 sConst1 = 1 := by rw [hL2o _ (hne_4_8) (hne_4_11), hL1_1]
  have hL2_ops : ∀ k < 7 * nOps, wmL2 (ops0 + k) = wmL (ops0 + k) := fun k hk => by
    have hks := hops_lt_slots k hk
    rw [hL2o _ (fun h => hks (by simp [h])) (fun h => hks (by simp [h])), hL1_ops k hk]
  have hsF3 := hLdStep sF3 3 opCur.2.2.2.1 wmL2 remL2 (by simp) (by decide) (by decide)
    (by rw [hL2r]) hL2_1
    (by rw [Nat.add_assoc, hL2_ops (7 * i0 + 3) (by omega), ← Nat.add_assoc]
        exact hcur_mem.2.2.2.1) (by omega)
  rcases hsF3 with ⟨wmL3, remL3, hevL3, hremL3, hL3v, hL3r, hL3o⟩
  have hL3_1 : wmL3 sConst1 = 1 := by rw [hL3o _ (hne_4_8) (hne_4_12), hL2_1]
  have hL3_ops : ∀ k < 7 * nOps, wmL3 (ops0 + k) = wmL (ops0 + k) := fun k hk => by
    have hks := hops_lt_slots k hk
    rw [hL3o _ (fun h => hks (by simp [h])) (fun h => hks (by simp [h])), hL2_ops k hk]
  have hsF4 := hLdStep sF4 4 opCur.2.2.2.2.1 wmL3 remL3 (by simp) (by decide) (by decide)
    (by rw [hL3r]) hL3_1
    (by rw [Nat.add_assoc, hL3_ops (7 * i0 + 4) (by omega), ← Nat.add_assoc]
        exact hcur_mem.2.2.2.2.1) (by omega)
  rcases hsF4 with ⟨wmL4, remL4, hevL4, hremL4, hL4v, hL4r, hL4o⟩
  have hL4_1 : wmL4 sConst1 = 1 := by rw [hL4o _ (hne_4_8) (hne_4_13), hL3_1]
  have hL4_ops : ∀ k < 7 * nOps, wmL4 (ops0 + k) = wmL (ops0 + k) := fun k hk => by
    have hks := hops_lt_slots k hk
    rw [hL4o _ (fun h => hks (by simp [h])) (fun h => hks (by simp [h])), hL3_ops k hk]
  have h3_ge : remL - 36 - (66 * w + 144) ≤ rem3 := by dsimp only [rem3, rem2, rem1]; omega
  have hremL1_ge := sub_le_chain h3_ge hremL1
  have hremL2_ge := sub_le_chain hremL1_ge hremL2
  have hremL3_ge := sub_le_chain hremL2_ge hremL3
  have hremL4_ge := sub_le_chain hremL3_ge hremL4
  have hsNA := hLdStep sNumA 5 opCur.2.2.2.2.2.1 wmL4 remL4 (by simp) (by decide) (by decide)
    (by rw [hL4r]) hL4_1
    (by rw [Nat.add_assoc, hL4_ops (7 * i0 + 5) (by omega), ← Nat.add_assoc]
        exact hcur_mem.2.2.2.2.2.1)
    (by have := ops_rem_avail hrem_need hremL4_ge (ops_b_le_4 w); omega)
  rcases hsNA with ⟨wmL5, remL5, hevL5, hremL5, hL5v, hL5r, hL5o⟩
  have hremL5_ge := sub_le_chain hremL4_ge hremL5
  have hL5_1 : wmL5 sConst1 = 1 := by rw [hL5o _ (hne_4_8) (hne_4_14), hL4_1]
  have hL5_ops : ∀ k < 7 * nOps, wmL5 (ops0 + k) = wmL (ops0 + k) := fun k hk => by
    have hks := hops_lt_slots k hk
    rw [hL5o _ (fun h => hks (by simp [h])) (fun h => hks (by simp [h])), hL4_ops k hk]
  have hsAS := hLdStep sAStart 6 opCur.2.2.2.2.2.2 wmL5 remL5 (by simp) (by decide) (by decide)
    (by rw [hL5r]) hL5_1
    (by rw [Nat.add_assoc, hL5_ops (7 * i0 + 6) (by omega), ← Nat.add_assoc]
        exact hcur_mem.2.2.2.2.2.2)
    (by have := ops_rem_avail hrem_need hremL5_ge (ops_b_le_5 w); omega)
  rcases hsAS with ⟨wmL6, remL6, hevL6, hremL6, hL6v, _, hL6o⟩
  have hremL6_ge := sub_le_chain hremL5_ge hremL6
  have hL6_pres : ∀ a, a ∉ [sTmp1, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart] →
      wmL6 a = wmL a := fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    rw [hL6o a ha.2.1 ha.2.2.2.2.2.2.2.2, hL5o a ha.2.1 ha.2.2.2.2.2.2.2.1,
      hL4o a ha.2.1 ha.2.2.2.2.2.2.1, hL3o a ha.2.1 ha.2.2.2.2.2.1,
      hL2o a ha.2.1 ha.2.2.2.2.1, hL1o a ha.2.1 ha.2.2.2.1, h3_pres a ha.1 ha.2.1 ha.2.2.1]
  have hL6_tag : wmL6 sTag = opCur.1 := by
    rw [hL6o _ (hne_9_8) (hne_9_15), hL5o _ (hne_9_8) (hne_9_14), hL4o _ (hne_9_8) (hne_9_13),
      hL3o _ (hne_9_8) (hne_9_12), hL2o _ (hne_9_8) (hne_9_11),
      hL1o _ (hne_9_8) (hne_9_10)]; simp [wm3]
  have hL6_f1 : wmL6 sF1 = opCur.2.1 := by
    rw [hL6o _ (hne_10_8) (hne_10_15), hL5o _ (hne_10_8) (hne_10_14),
      hL4o _ (hne_10_8) (hne_10_13), hL3o _ (hne_10_8) (hne_10_12),
      hL2o _ (hne_10_8) (hne_10_11), hL1v]
  have hL6_f2 : wmL6 sF2 = opCur.2.2.1 := by
    rw [hL6o _ (hne_11_8) (hne_11_15), hL5o _ (hne_11_8) (hne_11_14),
      hL4o _ (hne_11_8) (hne_11_13), hL3o _ (hne_11_8) (hne_11_12), hL2v]
  have hL6_f3 : wmL6 sF3 = opCur.2.2.2.1 := by
    rw [hL6o _ (hne_12_8) (hne_12_15), hL5o _ (hne_12_8) (hne_12_14),
      hL4o _ (hne_12_8) (hne_12_13), hL3v]
  have hL6_f4 : wmL6 sF4 = opCur.2.2.2.2.1 := by
    rw [hL6o _ (hne_13_8) (hne_13_15), hL5o _ (hne_13_8) (hne_13_14), hL4v]
  have hL6_na : wmL6 sNumA = opCur.2.2.2.2.2.1 := by
    rw [hL6o _ (hne_14_8) (hne_14_15), hL5v]
  have hL6_p : wmL6 ptrSlot = pCur := by
    rw [hL6_pres ptrSlot (by simp [hne_0_21, hne_0_8, hne_0_9, hne_0_10, hne_0_11, hne_0_12,
      hne_0_13, hne_0_14, hne_0_15]), wmp]
  have hL6_1 : wmL6 sConst1 = 1 := by
    rw [hL6_pres sConst1 (by simp [hne_4_21, hne_4_8, hne_4_9, hne_4_10, hne_4_11, hne_4_12,
      hne_4_13, hne_4_14, hne_4_15]), wm1]
  have hL6_2 : wmL6 sConst2 = 2 := by
    rw [hL6_pres sConst2 (by simp [hne_5_21, hne_5_8, hne_5_9, hne_5_10, hne_5_11, hne_5_12,
      hne_5_13, hne_5_14, hne_5_15]), wm2]
  have hL6_l : wmL6 lenSlot = l := by
    rw [hL6_pres lenSlot (by simp [hne_3_21, hne_3_8, hne_3_9, hne_3_10, hne_3_11, hne_3_12,
      hne_3_13, hne_3_14, hne_3_15]), wml]
  have hremL6_avail :
      72 + (24 + (500 + 1500 * l) + (160 + (100 * w + 700 * l + 700) * (ops cur).2.2.2.2.2.1)) +
        (72 + (40 + (100 * w + 1500 * l + 1500) * d + (100 * w + 700 * l + 700) * tailSum)) ≤
        remL6 :=
    ops_rem_avail hrem_need hremL6_ge (ops_b_le_6 w)
  have hsb := evalMemStmt_mEmitBit (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    (valSlot := sConst1) (hne_0_4) (wm := wmL6) (om := om) true (by simp [hL6_1]) hL6_1
    (by rw [hL6_p]; have := hslots_lt ptrSlot (by simp); omega)
    (by rw [hL6_p]; have := hslots_lt sConst1 (by simp); omega)
    (by rw [hL6_p]; exact hp_1_w) remL6 (by omega)
  rcases hsb with ⟨wmL7, remL7, hevL7, hremL7, hExtL7⟩
  have hremL7_ge := sub_le_chain hremL6_ge hremL7
  have hExtPre : MemBufExt ptrSlot [sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sTmp1]
      [true] wmL wmL7 := by
    refine ⟨by rw [hExtL7.1, hL6_p, wmp, List.length_singleton], fun k hk => ?_,
      fun a ha hsc har => ?_⟩
    · have hk0 : k = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at hk; exact hk
      subst hk0; rw [wmp, ← hL6_p, hExtL7.2.1 0 (by simp)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hsc
      rw [wmp] at har
      rw [hExtL7.2.2 a ha (by simp) (by rw [hL6_p]; exact fun ⟨h1_, h2_⟩ => har ⟨h1_, by omega⟩),
        hL6_pres a (by simp [hsc])]
  refine ⟨wmL7, remL7, ?_,
    le_trans (Nat.sub_le_sub_left (ops_b_le_6 w) _) hremL7_ge, (by omega),
    by rw [hExtL7.1, hL6_p]; simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hExtPre⟩
  · dsimp only [mSeqList] at hevL1 hevL2 hevL3 hevL4 hevL5 hevL6 ⊢
    rw [evalMemStmt_seq_of_eq hev1 (by omega), evalMemStmt_seq_of_eq hev2 (by omega),
      evalMemStmt_seq_of_eq hev3 (by omega)]
    exact evalMemStmt_seq_assoc hevL1 <| evalMemStmt_seq_assoc hevL2 <|
      evalMemStmt_seq_assoc hevL3 <| evalMemStmt_seq_assoc hevL4 <|
      evalMemStmt_seq_assoc hevL5 <| evalMemStmt_seq_assoc hevL6 hevL7
  · rw [hExtL7.2.2 _ (hne_9_0) (by simp)
      (by rw [hL6_p]; intro h; have := hslots_lt sTag (by simp); omega), hL6_tag]
  · rw [hExtL7.2.2 _ (hne_10_0) (by simp)
      (by rw [hL6_p]; intro h; have := hslots_lt sF1 (by simp); omega), hL6_f1]
  · rw [hExtL7.2.2 _ (hne_11_0) (by simp)
      (by rw [hL6_p]; intro h; have := hslots_lt sF2 (by simp); omega), hL6_f2]
  · rw [hExtL7.2.2 _ (hne_12_0) (by simp)
      (by rw [hL6_p]; intro h; have := hslots_lt sF3 (by simp); omega), hL6_f3]
  · rw [hExtL7.2.2 _ (hne_13_0) (by simp)
      (by rw [hL6_p]; intro h; have := hslots_lt sF4 (by simp); omega), hL6_f4]
  · rw [hExtL7.2.2 _ (hne_14_0) (by simp)
      (by rw [hL6_p]; intro h; have := hslots_lt sNumA (by simp); omega), hL6_na]
  · rw [hExtL7.2.2 _ (hne_15_0) (by simp)
      (by rw [hL6_p]; intro h; have := hslots_lt sAStart (by simp); omega), hL6v]
  · rw [hExtL7.2.2 _ (hne_3_0) (by simp)
      (by rw [hL6_p]; intro h; have := hslots_lt lenSlot (by simp); omega), hL6_l]
  · rw [hExtL7.2.2 _ (hne_4_0) (by simp)
      (by rw [hL6_p]; intro h; have := hslots_lt sConst1 (by simp); omega), hL6_1]
  · rw [hExtL7.2.2 _ (hne_5_0) (by simp)
      (by rw [hL6_p]; intro h; have := hslots_lt sConst2 (by simp); omega), hL6_2]
  · intro j
    have hm := hargsL cur j
    have h0s := hargs_lt_slots cur (2 * j.val) (by omega)
    have h1s := hargs_lt_slots cur (2 * j.val + 1) (by omega)
    refine ⟨?_, ?_⟩
    · rw [hExtPre.2.2 _ (fun h => h0s.1 (by simp [h]))
        (fun h => h0s.1 (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h | h | h | h | h | h <;> simp [h]))
        (by rw [wmp]; intro ⟨h1_, h2_⟩
            simp only [List.length_singleton] at h2_; apply h0s.2; omega), hm.1]
    · have ha_eq : (ops cur).2.2.2.2.2.2 + 2 * j.val + 1 =
          (ops cur).2.2.2.2.2.2 + (2 * j.val + 1) := by omega
      rw [ha_eq, hExtPre.2.2 _ (fun h => h1s.1 (by simp [h]))
        (fun h => h1s.1 (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h | h | h | h | h | h <;> simp [h]))
        (by rw [wmp]; intro ⟨h1_, h2_⟩
            simp only [List.length_singleton] at h2_; apply h1s.2; omega), ← ha_eq, hm.2]

private lemma evalMemStmt_mEmitSymOps_if0 {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot opsStart opsCountSlot lenSlot sConst1 sConst2 sConst7
      sIdx sRec sTag sF1 sF2 sF3 sF4 sNumA sAStart sAIdx sARec sOff sStr
      sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
      sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 4 ≤ w) (wmL7 om : ℕ → ℕ) (pCur l : ℕ)
    (opCur : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (argsCur : Fin opCur.2.2.2.2.2.1 → ℕ × ℕ)
    (hl_w : l < w) (htag0 : opCur.1 = 0)
    (hcur_fw : opCur.2.1 < 2 ^ w ∧ opCur.2.2.2.1 < 2 ^ w ∧ opCur.2.2.1 < 2 ∧
      ∀ j : Fin opCur.2.2.2.2.2.1, (argsCur j).1 < 2 ^ w ∧ (argsCur j).2 < 2 ^ w)
    (hL7_p : wmL7 ptrSlot = pCur + 1) (hL7_tag : wmL7 sTag = opCur.1)
    (hL7_f1 : wmL7 sF1 = opCur.2.1) (hL7_f2 : wmL7 sF2 = opCur.2.2.1)
    (hL7_f3 : wmL7 sF3 = opCur.2.2.2.1)
    (hL7_na : wmL7 sNumA = opCur.2.2.2.2.2.1) (hL7_as : wmL7 sAStart = opCur.2.2.2.2.2.2)
    (hL7_l : wmL7 lenSlot = l) (hL7_1 : wmL7 sConst1 = 1) (hL7_2 : wmL7 sConst2 = 2)
    (hargs_w : opCur.2.2.2.2.2.2 + 2 * opCur.2.2.2.2.2.1 < 2 ^ w)
    (hL7_args : ∀ j : Fin opCur.2.2.2.2.2.1,
      wmL7 (opCur.2.2.2.2.2.2 + 2 * j.val) = (argsCur j).1 ∧
      wmL7 (opCur.2.2.2.2.2.2 + 2 * j.val + 1) = (argsCur j).2)
    (hslots_lt : ∀ x ∈ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
      sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2], x < pCur)
    (hargs_lt_cur : ∀ k < 2 * opCur.2.2.2.2.2.1,
      opCur.2.2.2.2.2.2 + k ∉ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2] ∧
      ¬ (pCur ≤ opCur.2.2.2.2.2.2 + k ∧
        opCur.2.2.2.2.2.2 + k < pCur + (2 * l + 4 + opCur.2.2.2.2.2.1 * (2 * l + 1))))
    (hp_op_w : pCur + (2 * l + 4 + opCur.2.2.2.2.2.1 * (2 * l + 1)) < 2 ^ w)
    (remL7 : ℕ)
    (hremL7_avail : 24 + (500 + 1500 * l) + (160 + (100 * w + 700 * l + 700) * opCur.2.2.2.2.2.1) ≤
      remL7) :
    ∃ wm8 rem8,
      evalMemStmt w R A u Dc
        (.ifZero sTag
          (mSeqList
            [ .setConst sTmp1 0, .storeInd ptrSlot sTmp1, .binOp .add ptrSlot ptrSlot sConst1,
              mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              .storeInd ptrSlot sF2, .binOp .add ptrSlot ptrSlot sConst1,
              mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitArgs ptrSlot sAStart sNumA lenSlot sConst1 sConst2
                sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 ])
          (mSeqList
            [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
              mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitBitsBE ptrSlot sF2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitBitsBE ptrSlot sF4 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitArgs ptrSlot sAStart sNumA lenSlot sConst1 sConst2
                sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 ]))
        wmL7 om remL7 = some (wm8, om, rem8) ∧
      remL7 - (24 + (500 + 1500 * l) + (160 + (100 * w + 700 * l + 700) * opCur.2.2.2.2.2.1)) ≤
        rem8 ∧
      MemBufExt ptrSlot [sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2]
        ((memSymOpBits l opCur.1 opCur.2.1 opCur.2.2.1 opCur.2.2.2.1
          opCur.2.2.2.2.1 opCur.2.2.2.2.2.1 argsCur).drop 1) wmL7 wm8 := by
  have hInj : Function.Injective ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2,
      sConst7, sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 23, i ≠ j →
      ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2].get j) := fun i j hij => hInj.ne hij
  have hne_0_4 : ptrSlot ≠ sConst1 := hne_s ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_0_21 : ptrSlot ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_3_0 : lenSlot ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_20 : lenSlot ≠ sInnerIdx := hne_s ⟨3, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_3_21 : lenSlot ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_3_22 : lenSlot ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_4_0 : sConst1 ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_20 : sConst1 ≠ sInnerIdx := hne_s ⟨4, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_4_21 : sConst1 ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_4_22 : sConst1 ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_5_0 : sConst2 ≠ ptrSlot := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_20 : sConst2 ≠ sInnerIdx := hne_s ⟨5, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_5_21 : sConst2 ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_5_22 : sConst2 ≠ sTmp2 := hne_s ⟨5, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_10_0 : sF1 ≠ ptrSlot := hne_s ⟨10, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_10_21 : sF1 ≠ sTmp1 := hne_s ⟨10, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_11_0 : sF2 ≠ ptrSlot := hne_s ⟨11, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_11_20 : sF2 ≠ sInnerIdx := hne_s ⟨11, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_11_21 : sF2 ≠ sTmp1 := hne_s ⟨11, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_11_22 : sF2 ≠ sTmp2 := hne_s ⟨11, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_12_0 : sF3 ≠ ptrSlot := hne_s ⟨12, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_12_20 : sF3 ≠ sInnerIdx := hne_s ⟨12, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_12_21 : sF3 ≠ sTmp1 := hne_s ⟨12, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_12_22 : sF3 ≠ sTmp2 := hne_s ⟨12, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_14_0 : sNumA ≠ ptrSlot := hne_s ⟨14, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_14_20 : sNumA ≠ sInnerIdx := hne_s ⟨14, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_14_21 : sNumA ≠ sTmp1 := hne_s ⟨14, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_14_22 : sNumA ≠ sTmp2 := hne_s ⟨14, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_15_0 : sAStart ≠ ptrSlot := hne_s ⟨15, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_15_20 : sAStart ≠ sInnerIdx := hne_s ⟨15, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_15_21 : sAStart ≠ sTmp1 := hne_s ⟨15, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_15_22 : sAStart ≠ sTmp2 := hne_s ⟨15, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hDisjArgs : [ptrSlot, sAStart, sNumA, lenSlot, sConst1, sConst2,
      sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2].Nodup :=
    nodup_get_fin hDisj 23 rfl [0, 15, 14, 3, 4, 5, 16, 17, 18, 19, 20, 21, 22] (by decide)
  have hDisjF1 : [ptrSlot, sF1, lenSlot, sConst1, sInnerIdx, sTmp1, sTmp2].Nodup :=
    nodup_get_fin hDisj 23 rfl [0, 10, 3, 4, 20, 21, 22] (by decide)
  have hDisjF3 : [ptrSlot, sF3, lenSlot, sConst1, sInnerIdx, sTmp1, sTmp2].Nodup :=
    nodup_get_fin hDisj 23 rfl [0, 12, 3, 4, 20, 21, 22] (by decide)
  have hev_z : evalMemStmt w R A u Dc (.setConst sTmp1 0) wmL7 om (remL7 - 18) =
      some (Function.update wmL7 sTmp1 0, om, remL7 - 18 - 18) := by
    simp [evalMemStmt, show ¬ remL7 - 18 < 18 by omega, ramWordMask, Nat.zero_mod]
  set wmA0 := Function.update wmL7 sTmp1 0
  have hA0_ext : MemBufExt ptrSlot [sTmp1] [] wmL7 wmA0 :=
    ⟨by simp [wmA0, Function.update_of_ne (hne_0_21)],
      fun k hk => by simp at hk,
      fun a _ hsc _ => by
      simp only [List.mem_singleton] at hsc; dsimp only [wmA0]
      exact Function.update_of_ne hsc _ _⟩
  have hb0 := evalMemStmt_mEmitBit (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    (valSlot := sTmp1) (hne_0_4) (wm := wmA0) (om := om) false (by simp [wmA0])
    (by dsimp only [wmA0]; rw [Function.update_of_ne (hne_4_21), hL7_1])
    (by dsimp only [wmA0]; rw [Function.update_of_ne (hne_0_21), hL7_p]
        have := hslots_lt ptrSlot (by simp); omega)
    (by dsimp only [wmA0]; rw [Function.update_of_ne (hne_0_21), hL7_p]
        have := hslots_lt sConst1 (by simp); omega)
    (by dsimp only [wmA0]; rw [Function.update_of_ne (hne_0_21), hL7_p]; omega)
    (remL7 - 18 - 18) (by omega)
  rcases hb0 with ⟨wmA1, remA1, hevA1, hremA1, hExtA1⟩
  have hA01 := memBufExt_trans hA0_ext hExtA1 (fun x hx => hx) (fun x hx => by simp at hx)
    (fun x hx => by simp at hx) (by rw [hL7_p]; have := hslots_lt ptrSlot (by simp); omega)
  have hA1_p : wmA1 ptrSlot = pCur + 2 := by rw [hA01.1, hL7_p]; simp
  have hA1_pres : ∀ x, x ≠ ptrSlot → x ≠ sTmp1 → x < pCur + 1 → wmA1 x = wmL7 x :=
    fun x hx hx2 hlt => hA01.2.2 x hx (by simp [hx2]) (by rw [hL7_p]; intro h; omega)
  have hbeF1 := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2 hDisjF1 (by omega)
    wmA1 om opCur.2.1 l hl_w hcur_fw.1
    (by rw [hA1_pres _ (hne_10_0) (hne_10_21) (by have := hslots_lt sF1 (by simp); omega), hL7_f1])
    (by rw [hA1_pres _ (hne_3_0) (hne_3_21) (by have := hslots_lt lenSlot (by simp); omega), hL7_l])
    (by rw [hA1_pres _ (hne_4_0) (hne_4_21) (by have := hslots_lt sConst1 (by simp); omega), hL7_1])
    (fun x hx => by
      rw [hA1_p]
      have := hslots_lt x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by rw [hA1_p]; omega) remA1 (by omega)
  rcases hbeF1 with ⟨wmA2, remA2, hevA2, hremA2, hExtA2⟩
  have hA02 := memBufExt_trans (sc := [sInnerIdx, sTmp1, sTmp2]) hA01 hExtA2
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    (fun y hy => by
      rw [hL7_p]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp)
      omega)
    (by rw [hL7_p]; have := hslots_lt ptrSlot (by simp); omega)
  have hA2_p : wmA2 ptrSlot = pCur + 2 + l := by rw [hExtA2.1, hA1_p]; simp
  have hA2_f2 : wmA2 sF2 = opCur.2.2.1 := by
    rw [hA02.2.2 _ (hne_11_0) (by simp [hne_11_20, hne_11_21, hne_11_22])
      (by rw [hL7_p]; intro h; have := hslots_lt sF2 (by simp); omega), hL7_f2]
  have hA2_1 : wmA2 sConst1 = 1 := by
    rw [hA02.2.2 _ (hne_4_0) (by simp [hne_4_20, hne_4_21, hne_4_22])
      (by rw [hL7_p]; intro h; have := hslots_lt sConst1 (by simp); omega), hL7_1]
  have hbf2 := evalMemStmt_mEmitBit (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    (valSlot := sF2) (hne_0_4) (wm := wmA2) (om := om) (opCur.2.2.1 == 1)
    (by rw [hA2_f2]
        rcases (by omega : opCur.2.2.1 = 0 ∨ opCur.2.2.1 = 1) with h | h <;> simp [h]) hA2_1
    (by rw [hA2_p]; have := hslots_lt ptrSlot (by simp); omega)
    (by rw [hA2_p]; have := hslots_lt sConst1 (by simp); omega)
    (by rw [hA2_p]; omega) remA2 (by omega)
  rcases hbf2 with ⟨wmA3, remA3, hevA3, hremA3, hExtA3⟩
  have hA03 := memBufExt_trans hA02 hExtA3 (fun x hx => hx) (fun x hx => by simp at hx)
    (fun x hx => by simp at hx) (by rw [hL7_p]; have := hslots_lt ptrSlot (by simp); omega)
  have hA3_p : wmA3 ptrSlot = pCur + 3 + l := by rw [hExtA3.1, hA2_p]; simp; ring
  have hbeF3 := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2 hDisjF3 (by omega)
    wmA3 om opCur.2.2.2.1 l hl_w hcur_fw.2.1
    (by rw [hA03.2.2 _ (hne_12_0) (by simp [hne_12_20, hne_12_21, hne_12_22])
      (by rw [hL7_p]; intro h; have := hslots_lt sF3 (by simp); omega), hL7_f3])
    (by rw [hA03.2.2 _ (hne_3_0) (by simp [hne_3_20, hne_3_21, hne_3_22])
      (by rw [hL7_p]; intro h; have := hslots_lt lenSlot (by simp); omega), hL7_l])
    (by rw [hA03.2.2 _ (hne_4_0) (by simp [hne_4_20, hne_4_21, hne_4_22])
      (by rw [hL7_p]; intro h; have := hslots_lt sConst1 (by simp); omega), hL7_1])
    (fun x hx => by
      rw [hA3_p]
      have := hslots_lt x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by rw [hA3_p]; omega) remA3 (by omega)
  rcases hbeF3 with ⟨wmA4, remA4, hevA4, hremA4, hExtA4⟩
  have hA04 := memBufExt_trans hA03 hExtA4 (fun x hx => hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp)
    (fun y hy => by
      rw [hL7_p]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp)
      omega)
    (by rw [hL7_p]; have := hslots_lt ptrSlot (by simp); omega)
  have hA4_p : wmA4 ptrSlot = pCur + (2 * l + 3) := by rw [hExtA4.1, hA3_p]; simp; ring
  have hA4_pres : ∀ s ∈ [sAStart, sNumA, lenSlot, sConst1, sConst2], wmA4 s = wmL7 s := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hA04.2.2 _ hne_15_0 (by simp [hne_15_20, hne_15_21, hne_15_22])
        (by rw [hL7_p]; intro h; have := hslots_lt s (by simp); omega)
    · exact hA04.2.2 _ hne_14_0 (by simp [hne_14_20, hne_14_21, hne_14_22])
        (by rw [hL7_p]; intro h; have := hslots_lt s (by simp); omega)
    · exact hA04.2.2 _ hne_3_0 (by simp [hne_3_20, hne_3_21, hne_3_22])
        (by rw [hL7_p]; intro h; have := hslots_lt s (by simp); omega)
    · exact hA04.2.2 _ hne_4_0 (by simp [hne_4_20, hne_4_21, hne_4_22])
        (by rw [hL7_p]; intro h; have := hslots_lt s (by simp); omega)
    · exact hA04.2.2 _ hne_5_0 (by simp [hne_5_20, hne_5_21, hne_5_22])
        (by rw [hL7_p]; intro h; have := hslots_lt s (by simp); omega)
  have hargs := evalMemStmt_mEmitArgs (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot sAStart sNumA lenSlot sConst1 sConst2 sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2
    hDisjArgs (by omega) wmA4 om opCur.2.2.2.2.2.2 opCur.2.2.2.2.2.1 l argsCur hl_w
    (hA4_pres sAStart (by simp) |>.trans hL7_as)
    (hA4_pres sNumA (by simp) |>.trans hL7_na)
    (hA4_pres lenSlot (by simp) |>.trans hL7_l)
    (hA4_pres sConst1 (by simp) |>.trans hL7_1)
    (hA4_pres sConst2 (by simp) |>.trans hL7_2)
    hargs_w hcur_fw.2.2.2
    (fun j => by
      have h0s := hargs_lt_cur (2 * j.val) (by omega)
      have h1s := hargs_lt_cur (2 * j.val + 1) (by omega)
      refine ⟨?_, ?_⟩
      · rw [hA04.2.2 _ (fun h => h0s.1 (by simp [h]))
          (fun h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h | h <;> exact h0s.1 (by simp [h]))
          (by rw [hL7_p]; intro h
              simp only [List.length_append, List.length_singleton, List.length_nil,
                List.length_ofFn] at h
              apply h0s.2; exact ⟨by omega, by omega⟩), (hL7_args j).1]
      · have ha_eq : opCur.2.2.2.2.2.2 + 2 * j.val + 1 =
            opCur.2.2.2.2.2.2 + (2 * j.val + 1) := by omega
        rw [ha_eq, hA04.2.2 _ (fun h => h1s.1 (by simp [h]))
          (fun h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h | h <;> exact h1s.1 (by simp [h]))
          (by rw [hL7_p]; intro h
              simp only [List.length_append, List.length_singleton, List.length_nil,
                List.length_ofFn] at h
              apply h1s.2; exact ⟨by omega, by omega⟩), ← ha_eq, (hL7_args j).2])
    (fun x hx => by
      rw [hA4_p]
      have := hslots_lt x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> simp)
      omega)
    (fun k hk => by
      have hks := hargs_lt_cur k hk
      refine ⟨fun h => hks.1 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]),
        fun ⟨h1_, h2_⟩ => hks.2 ⟨by omega, by rw [hA4_p] at h2_; omega⟩⟩)
    (by rw [hA4_p]; omega) remA4 (by omega)
  rcases hargs with ⟨wmA5, remA5, hevA5, hremA5, hExtA5⟩
  have hA05 := memBufExt_trans (sc := [sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2])
    hA04 hExtA5
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (fun y hy => by
      rw [hL7_p]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by rw [hL7_p]; have := hslots_lt ptrSlot (by simp); omega)
  refine ⟨wmA5, remA5, ?_, by omega, ?_⟩
  · rw [evalMemStmt, if_neg (by omega), if_pos (by rw [hL7_tag, htag0])]
    dsimp only [mSeqList]
    rw [evalMemStmt_seq_of_eq hev_z (Nat.sub_le _ _)]
    dsimp only [mEmitBit, mSeqList] at hevA1 hevA3
    exact evalMemStmt_seq_assoc hevA1 (by
      rw [evalMemStmt_seq_of_eq hevA2 (evalMemStmt_rem_le _ _ _ _ _ _ _ hevA2)]
      exact evalMemStmt_seq_assoc hevA3 (by
        rw [evalMemStmt_seq_of_eq hevA4 (evalMemStmt_rem_le _ _ _ _ _ _ _ hevA4)]
        exact hevA5))
  · rw [memSymOpBits, if_pos htag0]
    simpa [memBitsBE, List.drop_succ_cons, List.append_assoc] using hA05

private lemma evalMemStmt_mEmitSymOps_if1_hdr12 {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot opsStart opsCountSlot lenSlot sConst1 sConst2 sConst7
      sIdx sRec sTag sF1 sF2 sF3 sF4 sNumA sAStart sAIdx sARec sOff sStr
      sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
      sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 4 ≤ w) (wmL7 om : ℕ → ℕ) (pCur l : ℕ)
    (opCur : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hl_w : l < w)
    (hcur_fw : opCur.2.1 < 2 ^ w ∧ opCur.2.2.2.1 < 2 ^ w ∧
      (opCur.2.2.1 < 2 ^ w ∧ opCur.2.2.2.2.1 < 2 ^ w))
    (hL7_p : wmL7 ptrSlot = pCur + 1) (hL7_f1 : wmL7 sF1 = opCur.2.1)
    (hL7_f2 : wmL7 sF2 = opCur.2.2.1) (hL7_l : wmL7 lenSlot = l) (hL7_1 : wmL7 sConst1 = 1)
    (hslots_lt : ∀ x ∈ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
      sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2], x < pCur)
    (hp_w : pCur + (4 * l + 3 + opCur.2.2.2.2.2.1 * (2 * l + 1)) < 2 ^ w)
    (remL7 : ℕ) (hrem_12 : 24 + (200 + 700 * l) ≤ remL7) :
    ∃ wmB3 remB3,
      evalMemStmt w R A u Dc
        (mSeqList
          [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
            mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
            mEmitBitsBE ptrSlot sF2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2 ])
        wmL7 om (remL7 - 24) = some (wmB3, om, remB3) ∧
      remL7 - 24 - (200 + 700 * l) ≤ remB3 ∧
      wmB3 ptrSlot = pCur + 2 + 2 * l ∧
      MemBufExt ptrSlot [sInnerIdx, sTmp1, sTmp2]
        ([true] ++ memBitsBE l opCur.2.1 ++ memBitsBE l opCur.2.2.1) wmL7 wmB3 := by
  have hInj : Function.Injective ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2,
      sConst7, sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 23, i ≠ j →
      ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2].get j) := fun i j hij => hInj.ne hij
  have hne_0_4 : ptrSlot ≠ sConst1 := hne_s ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_3_0 : lenSlot ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_20 : lenSlot ≠ sInnerIdx := hne_s ⟨3, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_3_21 : lenSlot ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_3_22 : lenSlot ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_4_0 : sConst1 ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_20 : sConst1 ≠ sInnerIdx := hne_s ⟨4, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_4_21 : sConst1 ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_4_22 : sConst1 ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_10_0 : sF1 ≠ ptrSlot := hne_s ⟨10, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_11_0 : sF2 ≠ ptrSlot := hne_s ⟨11, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_11_20 : sF2 ≠ sInnerIdx := hne_s ⟨11, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_11_21 : sF2 ≠ sTmp1 := hne_s ⟨11, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_11_22 : sF2 ≠ sTmp2 := hne_s ⟨11, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hDisjF1 : [ptrSlot, sF1, lenSlot, sConst1, sInnerIdx, sTmp1, sTmp2].Nodup :=
    nodup_get_fin hDisj 23 rfl [0, 10, 3, 4, 20, 21, 22] (by decide)
  have hDisjF2 : [ptrSlot, sF2, lenSlot, sConst1, sInnerIdx, sTmp1, sTmp2].Nodup :=
    nodup_get_fin hDisj 23 rfl [0, 11, 3, 4, 20, 21, 22] (by decide)
  have hb0 := evalMemStmt_mEmitBit (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    (valSlot := sConst1) hne_0_4 (wm := wmL7) (om := om) true (by simp [hL7_1]) hL7_1
    (by rw [hL7_p]; have := hslots_lt ptrSlot (by simp); omega)
    (by rw [hL7_p]; have := hslots_lt sConst1 (by simp); omega)
    (by rw [hL7_p]; omega) (remL7 - 24) (by omega)
  rcases hb0 with ⟨wmB1, remB1, hevB1, hremB1, hExtB1⟩
  have hB1_p : wmB1 ptrSlot = pCur + 2 := by rw [hExtB1.1, hL7_p]; simp
  have hbeF1 := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2 hDisjF1 (by omega)
    wmB1 om opCur.2.1 l hl_w hcur_fw.1
    (by rw [hExtB1.2.2 _ hne_10_0 (by simp)
      (by rw [hL7_p]; intro h; have := hslots_lt sF1 (by simp); omega), hL7_f1])
    (by rw [hExtB1.2.2 _ hne_3_0 (by simp)
      (by rw [hL7_p]; intro h; have := hslots_lt lenSlot (by simp); omega), hL7_l])
    (by rw [hExtB1.2.2 _ hne_4_0 (by simp)
      (by rw [hL7_p]; intro h; have := hslots_lt sConst1 (by simp); omega), hL7_1])
    (fun x hx => by
      rw [hB1_p]
      have := hslots_lt x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by rw [hB1_p]; omega) remB1 (by omega)
  rcases hbeF1 with ⟨wmB2, remB2, hevB2, hremB2, hExtB2⟩
  have hB12 := memBufExt_trans (sc := [sInnerIdx, sTmp1, sTmp2]) hExtB1 hExtB2
    (fun x hx => by simp at hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    (fun y hy => by
      rw [hL7_p]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp)
      omega)
    (by rw [hL7_p]; have := hslots_lt ptrSlot (by simp); omega)
  have hB2_p : wmB2 ptrSlot = pCur + 2 + l := by rw [hExtB2.1, hB1_p]; simp
  have hbeF2 := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot sF2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2 hDisjF2 (by omega)
    wmB2 om opCur.2.2.1 l hl_w hcur_fw.2.2.1
    (by rw [hB12.2.2 _ hne_11_0 (by simp [hne_11_20, hne_11_21, hne_11_22])
      (by rw [hL7_p]; intro h; have := hslots_lt sF2 (by simp); omega), hL7_f2])
    (by rw [hB12.2.2 _ hne_3_0 (by simp [hne_3_20, hne_3_21, hne_3_22])
      (by rw [hL7_p]; intro h; have := hslots_lt lenSlot (by simp); omega), hL7_l])
    (by rw [hB12.2.2 _ hne_4_0 (by simp [hne_4_20, hne_4_21, hne_4_22])
      (by rw [hL7_p]; intro h; have := hslots_lt sConst1 (by simp); omega), hL7_1])
    (fun x hx => by
      rw [hB2_p]
      have := hslots_lt x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by rw [hB2_p]; omega) remB2 (by omega)
  rcases hbeF2 with ⟨wmB3, remB3, hevB3, hremB3, hExtB3⟩
  have hB13 := memBufExt_trans hB12 hExtB3 (fun x hx => hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp)
    (fun y hy => by
      rw [hL7_p]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp)
      omega)
    (by rw [hL7_p]; have := hslots_lt ptrSlot (by simp); omega)
  have hB3_p : wmB3 ptrSlot = pCur + 2 + 2 * l := by rw [hExtB3.1, hB2_p]; simp; ring
  refine ⟨wmB3, remB3, ?_, by omega, hB3_p, ?_⟩
  · dsimp only [mEmitBit, mSeqList] at hevB1 ⊢
    have hB23 : evalMemStmt w R A u Dc
        ((mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2).seq
          (mEmitBitsBE ptrSlot sF2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2))
        wmB1 om remB1 = some (wmB3, om, remB3) :=
      (evalMemStmt_seq_of_eq hevB2 (evalMemStmt_rem_le _ _ _ _ _ _ _ hevB2)).trans hevB3
    exact evalMemStmt_seq_assoc hevB1 hB23
  · simpa only [memBitsBE, List.append_assoc] using hB13

private lemma evalMemStmt_mEmitSymOps_if1_hdr {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot opsStart opsCountSlot lenSlot sConst1 sConst2 sConst7
      sIdx sRec sTag sF1 sF2 sF3 sF4 sNumA sAStart sAIdx sARec sOff sStr
      sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
      sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 4 ≤ w) (wmL7 om : ℕ → ℕ) (pCur l : ℕ)
    (opCur : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hl_w : l < w)
    (hcur_fw : opCur.2.1 < 2 ^ w ∧ opCur.2.2.2.1 < 2 ^ w ∧
      (opCur.2.2.1 < 2 ^ w ∧ opCur.2.2.2.2.1 < 2 ^ w))
    (hL7_p : wmL7 ptrSlot = pCur + 1) (hL7_f1 : wmL7 sF1 = opCur.2.1)
    (hL7_f2 : wmL7 sF2 = opCur.2.2.1) (hL7_f3 : wmL7 sF3 = opCur.2.2.2.1)
    (hL7_f4 : wmL7 sF4 = opCur.2.2.2.2.1) (hL7_na : wmL7 sNumA = opCur.2.2.2.2.2.1)
    (hL7_as : wmL7 sAStart = opCur.2.2.2.2.2.2)
    (hL7_l : wmL7 lenSlot = l) (hL7_1 : wmL7 sConst1 = 1) (hL7_2 : wmL7 sConst2 = 2)
    (hslots_lt : ∀ x ∈ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
      sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2], x < pCur)
    (hp_w : pCur + (4 * l + 3 + opCur.2.2.2.2.2.1 * (2 * l + 1)) < 2 ^ w)
    (remL7 : ℕ)
    (hremL7_avail : 24 + (500 + 1500 * l) + (160 + (100 * w + 700 * l + 700) * opCur.2.2.2.2.2.1) ≤
      remL7) :
    ∃ wmB5 remB5,
      evalMemStmt w R A u Dc
        (mSeqList
          [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
            mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
            mEmitBitsBE ptrSlot sF2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
            mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
            mEmitBitsBE ptrSlot sF4 lenSlot sConst1 sInnerIdx sTmp1 sTmp2 ])
        wmL7 om (remL7 - 24) = some (wmB5, om, remB5) ∧
      remL7 - 24 - (500 + 1500 * l) ≤ remB5 ∧
      160 + (100 * w + 700 * l + 700) * opCur.2.2.2.2.2.1 ≤ remB5 ∧
      wmB5 ptrSlot = pCur + (4 * l + 2) ∧
      wmB5 sAStart = opCur.2.2.2.2.2.2 ∧ wmB5 sNumA = opCur.2.2.2.2.2.1 ∧
      wmB5 lenSlot = l ∧ wmB5 sConst1 = 1 ∧ wmB5 sConst2 = 2 ∧
      MemBufExt ptrSlot [sInnerIdx, sTmp1, sTmp2]
        ([true] ++ memBitsBE l opCur.2.1 ++ memBitsBE l opCur.2.2.1 ++
          memBitsBE l opCur.2.2.2.1 ++ memBitsBE l opCur.2.2.2.2.1) wmL7 wmB5 := by
  have hInj : Function.Injective ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2,
      sConst7, sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 23, i ≠ j →
      ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2].get j) := fun i j hij => hInj.ne hij
  have hne_3_0 : lenSlot ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_20 : lenSlot ≠ sInnerIdx := hne_s ⟨3, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_3_21 : lenSlot ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_3_22 : lenSlot ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_4_0 : sConst1 ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_20 : sConst1 ≠ sInnerIdx := hne_s ⟨4, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_4_21 : sConst1 ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_4_22 : sConst1 ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_5_0 : sConst2 ≠ ptrSlot := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_20 : sConst2 ≠ sInnerIdx := hne_s ⟨5, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_5_21 : sConst2 ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_5_22 : sConst2 ≠ sTmp2 := hne_s ⟨5, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_12_0 : sF3 ≠ ptrSlot := hne_s ⟨12, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_12_20 : sF3 ≠ sInnerIdx := hne_s ⟨12, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_12_21 : sF3 ≠ sTmp1 := hne_s ⟨12, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_12_22 : sF3 ≠ sTmp2 := hne_s ⟨12, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_13_0 : sF4 ≠ ptrSlot := hne_s ⟨13, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_13_20 : sF4 ≠ sInnerIdx := hne_s ⟨13, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_13_21 : sF4 ≠ sTmp1 := hne_s ⟨13, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_13_22 : sF4 ≠ sTmp2 := hne_s ⟨13, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_14_0 : sNumA ≠ ptrSlot := hne_s ⟨14, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_14_20 : sNumA ≠ sInnerIdx := hne_s ⟨14, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_14_21 : sNumA ≠ sTmp1 := hne_s ⟨14, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_14_22 : sNumA ≠ sTmp2 := hne_s ⟨14, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_15_0 : sAStart ≠ ptrSlot := hne_s ⟨15, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_15_20 : sAStart ≠ sInnerIdx := hne_s ⟨15, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_15_21 : sAStart ≠ sTmp1 := hne_s ⟨15, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_15_22 : sAStart ≠ sTmp2 := hne_s ⟨15, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hDisjF3 : [ptrSlot, sF3, lenSlot, sConst1, sInnerIdx, sTmp1, sTmp2].Nodup :=
    nodup_get_fin hDisj 23 rfl [0, 12, 3, 4, 20, 21, 22] (by decide)
  have hDisjF4 : [ptrSlot, sF4, lenSlot, sConst1, sInnerIdx, sTmp1, sTmp2].Nodup :=
    nodup_get_fin hDisj 23 rfl [0, 13, 3, 4, 20, 21, 22] (by decide)
  have h12 := evalMemStmt_mEmitSymOps_if1_hdr12 (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot opsStart opsCountSlot lenSlot sConst1
    sConst2 sConst7 sIdx sRec sTag sF1 sF2 sF3 sF4 sNumA sAStart sAIdx sARec sOff sStr
    sInnerIdx sTmp1 sTmp2 hDisj hw wmL7 om pCur l opCur hl_w hcur_fw hL7_p hL7_f1 hL7_f2
    hL7_l hL7_1 hslots_lt hp_w remL7 (by omega)
  rcases h12 with ⟨wmB3, remB3, hevB13, hremB3, hB3_p, hB13⟩
  have hbeF3 := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2 hDisjF3 (by omega)
    wmB3 om opCur.2.2.2.1 l hl_w hcur_fw.2.1
    (by rw [hB13.2.2 _ hne_12_0 (by simp [hne_12_20, hne_12_21, hne_12_22])
      (by rw [hL7_p]; intro h; have := hslots_lt sF3 (by simp); omega), hL7_f3])
    (by rw [hB13.2.2 _ hne_3_0 (by simp [hne_3_20, hne_3_21, hne_3_22])
      (by rw [hL7_p]; intro h; have := hslots_lt lenSlot (by simp); omega), hL7_l])
    (by rw [hB13.2.2 _ hne_4_0 (by simp [hne_4_20, hne_4_21, hne_4_22])
      (by rw [hL7_p]; intro h; have := hslots_lt sConst1 (by simp); omega), hL7_1])
    (fun x hx => by
      rw [hB3_p]
      have := hslots_lt x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by rw [hB3_p]; omega) remB3 (by omega)
  rcases hbeF3 with ⟨wmB4, remB4, hevB4, hremB4, hExtB4⟩
  have hB14 := memBufExt_trans hB13 hExtB4 (fun x hx => hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp)
    (fun y hy => by
      rw [hL7_p]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp)
      omega)
    (by rw [hL7_p]; have := hslots_lt ptrSlot (by simp); omega)
  have hB4_p : wmB4 ptrSlot = pCur + 2 + 3 * l := by rw [hExtB4.1, hB3_p]; simp; ring
  have hbeF4 := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot sF4 lenSlot sConst1 sInnerIdx sTmp1 sTmp2 hDisjF4 (by omega)
    wmB4 om opCur.2.2.2.2.1 l hl_w hcur_fw.2.2.2
    (by rw [hB14.2.2 _ hne_13_0 (by simp [hne_13_20, hne_13_21, hne_13_22])
      (by rw [hL7_p]; intro h; have := hslots_lt sF4 (by simp); omega), hL7_f4])
    (by rw [hB14.2.2 _ hne_3_0 (by simp [hne_3_20, hne_3_21, hne_3_22])
      (by rw [hL7_p]; intro h; have := hslots_lt lenSlot (by simp); omega), hL7_l])
    (by rw [hB14.2.2 _ hne_4_0 (by simp [hne_4_20, hne_4_21, hne_4_22])
      (by rw [hL7_p]; intro h; have := hslots_lt sConst1 (by simp); omega), hL7_1])
    (fun x hx => by
      rw [hB4_p]
      have := hslots_lt x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by rw [hB4_p]; omega) remB4 (by omega)
  rcases hbeF4 with ⟨wmB5, remB5, hevB5, hremB5, hExtB5⟩
  have hB15 := memBufExt_trans hB14 hExtB5 (fun x hx => hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp)
    (fun y hy => by
      rw [hL7_p]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp)
      omega)
    (by rw [hL7_p]; have := hslots_lt ptrSlot (by simp); omega)
  have hB5_p : wmB5 ptrSlot = pCur + (4 * l + 2) := by rw [hExtB5.1, hB4_p]; simp; ring
  have hB5_pres : ∀ s ∈ [sAStart, sNumA, lenSlot, sConst1, sConst2], wmB5 s = wmL7 s := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hB15.2.2 _ hne_15_0 (by simp [hne_15_20, hne_15_21, hne_15_22])
        (by rw [hL7_p]; intro h; have := hslots_lt s (by simp); omega)
    · exact hB15.2.2 _ hne_14_0 (by simp [hne_14_20, hne_14_21, hne_14_22])
        (by rw [hL7_p]; intro h; have := hslots_lt s (by simp); omega)
    · exact hB15.2.2 _ hne_3_0 (by simp [hne_3_20, hne_3_21, hne_3_22])
        (by rw [hL7_p]; intro h; have := hslots_lt s (by simp); omega)
    · exact hB15.2.2 _ hne_4_0 (by simp [hne_4_20, hne_4_21, hne_4_22])
        (by rw [hL7_p]; intro h; have := hslots_lt s (by simp); omega)
    · exact hB15.2.2 _ hne_5_0 (by simp [hne_5_20, hne_5_21, hne_5_22])
        (by rw [hL7_p]; intro h; have := hslots_lt s (by simp); omega)
  refine ⟨wmB5, remB5, ?_, by omega, by omega, hB5_p,
    hB5_pres sAStart (by simp) |>.trans hL7_as, hB5_pres sNumA (by simp) |>.trans hL7_na,
    hB5_pres lenSlot (by simp) |>.trans hL7_l, hB5_pres sConst1 (by simp) |>.trans hL7_1,
    hB5_pres sConst2 (by simp) |>.trans hL7_2, ?_⟩
  · have hB34 : evalMemStmt w R A u Dc
        (mSeqList
          [ mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
            mEmitBitsBE ptrSlot sF4 lenSlot sConst1 sInnerIdx sTmp1 sTmp2 ])
        wmB3 om remB3 = some (wmB5, om, remB5) := by
      dsimp only [mSeqList]
      exact (evalMemStmt_seq_of_eq hevB4 (evalMemStmt_rem_le _ _ _ _ _ _ _ hevB4)).trans hevB5
    exact evalMemStmt_mSeqList_append _ _ (by simp) (by simp) hevB13 hB34
  · simpa only [memBitsBE, List.append_assoc] using hB15

private lemma evalMemStmt_mEmitSymOps_if1 {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot opsStart opsCountSlot lenSlot sConst1 sConst2 sConst7
      sIdx sRec sTag sF1 sF2 sF3 sF4 sNumA sAStart sAIdx sARec sOff sStr
      sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
      sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 4 ≤ w) (wmL7 om : ℕ → ℕ) (pCur l : ℕ)
    (opCur : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (argsCur : Fin opCur.2.2.2.2.2.1 → ℕ × ℕ)
    (hl_w : l < w) (htag0 : opCur.1 ≠ 0)
    (hcur_fw : opCur.2.1 < 2 ^ w ∧ opCur.2.2.2.1 < 2 ^ w ∧
      (opCur.2.2.1 < 2 ^ w ∧ opCur.2.2.2.2.1 < 2 ^ w) ∧
      ∀ j : Fin opCur.2.2.2.2.2.1, (argsCur j).1 < 2 ^ w ∧ (argsCur j).2 < 2 ^ w)
    (hL7_p : wmL7 ptrSlot = pCur + 1) (hL7_tag : wmL7 sTag = opCur.1)
    (hL7_f1 : wmL7 sF1 = opCur.2.1) (hL7_f2 : wmL7 sF2 = opCur.2.2.1)
    (hL7_f3 : wmL7 sF3 = opCur.2.2.2.1) (hL7_f4 : wmL7 sF4 = opCur.2.2.2.2.1)
    (hL7_na : wmL7 sNumA = opCur.2.2.2.2.2.1) (hL7_as : wmL7 sAStart = opCur.2.2.2.2.2.2)
    (hL7_l : wmL7 lenSlot = l) (hL7_1 : wmL7 sConst1 = 1) (hL7_2 : wmL7 sConst2 = 2)
    (hargs_w : opCur.2.2.2.2.2.2 + 2 * opCur.2.2.2.2.2.1 < 2 ^ w)
    (hL7_args : ∀ j : Fin opCur.2.2.2.2.2.1,
      wmL7 (opCur.2.2.2.2.2.2 + 2 * j.val) = (argsCur j).1 ∧
      wmL7 (opCur.2.2.2.2.2.2 + 2 * j.val + 1) = (argsCur j).2)
    (hslots_lt : ∀ x ∈ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
      sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2], x < pCur)
    (hargs_lt_cur : ∀ k < 2 * opCur.2.2.2.2.2.1,
      opCur.2.2.2.2.2.2 + k ∉ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2] ∧
      ¬ (pCur ≤ opCur.2.2.2.2.2.2 + k ∧
        opCur.2.2.2.2.2.2 + k < pCur + (4 * l + 3 + opCur.2.2.2.2.2.1 * (2 * l + 1))))
    (hp_op_w : pCur + (4 * l + 3 + opCur.2.2.2.2.2.1 * (2 * l + 1)) < 2 ^ w)
    (remL7 : ℕ)
    (hremL7_avail : 24 + (500 + 1500 * l) + (160 + (100 * w + 700 * l + 700) * opCur.2.2.2.2.2.1) ≤
      remL7) :
    ∃ wm8 rem8,
      evalMemStmt w R A u Dc
        (.ifZero sTag
          (mSeqList
            [ .setConst sTmp1 0, .storeInd ptrSlot sTmp1, .binOp .add ptrSlot ptrSlot sConst1,
              mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              .storeInd ptrSlot sF2, .binOp .add ptrSlot ptrSlot sConst1,
              mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitArgs ptrSlot sAStart sNumA lenSlot sConst1 sConst2
                sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 ])
          (mSeqList
            [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
              mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitBitsBE ptrSlot sF2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitBitsBE ptrSlot sF4 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitArgs ptrSlot sAStart sNumA lenSlot sConst1 sConst2
                sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 ]))
        wmL7 om remL7 = some (wm8, om, rem8) ∧
      remL7 - (24 + (500 + 1500 * l) + (160 + (100 * w + 700 * l + 700) * opCur.2.2.2.2.2.1)) ≤
        rem8 ∧
      MemBufExt ptrSlot [sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2]
        ((memSymOpBits l opCur.1 opCur.2.1 opCur.2.2.1 opCur.2.2.2.1
          opCur.2.2.2.2.1 opCur.2.2.2.2.2.1 argsCur).drop 1) wmL7 wm8 := by
  have hInj : Function.Injective ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2,
      sConst7, sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 23, i ≠ j →
      ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2].get j) := fun i j hij => hInj.ne hij
  have hne_0_4 : ptrSlot ≠ sConst1 := hne_s ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_3_0 : lenSlot ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_20 : lenSlot ≠ sInnerIdx := hne_s ⟨3, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_3_21 : lenSlot ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_3_22 : lenSlot ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_4_0 : sConst1 ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_20 : sConst1 ≠ sInnerIdx := hne_s ⟨4, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_4_21 : sConst1 ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_4_22 : sConst1 ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_5_0 : sConst2 ≠ ptrSlot := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_20 : sConst2 ≠ sInnerIdx := hne_s ⟨5, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_5_21 : sConst2 ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_5_22 : sConst2 ≠ sTmp2 := hne_s ⟨5, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hDisjArgs : [ptrSlot, sAStart, sNumA, lenSlot, sConst1, sConst2,
      sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2].Nodup :=
    nodup_get_fin hDisj 23 rfl [0, 15, 14, 3, 4, 5, 16, 17, 18, 19, 20, 21, 22] (by decide)
  have hHdrB := evalMemStmt_mEmitSymOps_if1_hdr (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot opsStart opsCountSlot lenSlot sConst1 sConst2 sConst7 sIdx sRec sTag sF1 sF2 sF3 sF4
    sNumA sAStart sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 hDisj hw wmL7 om pCur l opCur hl_w
    ⟨hcur_fw.1, hcur_fw.2.1, hcur_fw.2.2.1⟩ hL7_p hL7_f1 hL7_f2 hL7_f3 hL7_f4 hL7_na hL7_as
    hL7_l hL7_1 hL7_2 hslots_lt hp_op_w remL7 hremL7_avail
  rcases hHdrB with ⟨wmB5, remB5, hevB_hdr, hremB5_ge, hremB5_av, hB5_p, hB5_as, hB5_na,
    hB5_l, hB5_1, hB5_2, hB15⟩
  have hargs := evalMemStmt_mEmitArgs (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot sAStart sNumA lenSlot sConst1 sConst2 sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2
    hDisjArgs (by omega) wmB5 om opCur.2.2.2.2.2.2 opCur.2.2.2.2.2.1 l argsCur hl_w
    hB5_as hB5_na hB5_l hB5_1 hB5_2
    hargs_w hcur_fw.2.2.2
    (fun j => by
      have h0s := hargs_lt_cur (2 * j.val) (by omega)
      have h1s := hargs_lt_cur (2 * j.val + 1) (by omega)
      refine ⟨?_, ?_⟩
      · rw [hB15.2.2 _ (fun h => h0s.1 (by simp [h]))
          (fun h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h | h <;> exact h0s.1 (by simp [h]))
          (by rw [hL7_p]; intro h
              simp only [List.length_append, List.length_singleton, memBitsBE,
                List.length_ofFn] at h
              apply h0s.2; exact ⟨by omega, by omega⟩), (hL7_args j).1]
      · have ha_eq : opCur.2.2.2.2.2.2 + 2 * j.val + 1 =
            opCur.2.2.2.2.2.2 + (2 * j.val + 1) := by omega
        rw [ha_eq, hB15.2.2 _ (fun h => h1s.1 (by simp [h]))
          (fun h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h | h <;> exact h1s.1 (by simp [h]))
          (by rw [hL7_p]; intro h
              simp only [List.length_append, List.length_singleton, memBitsBE,
                List.length_ofFn] at h
              apply h1s.2; exact ⟨by omega, by omega⟩), ← ha_eq, (hL7_args j).2])
    (fun x hx => by
      rw [hB5_p]
      have := hslots_lt x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> simp)
      omega)
    (fun k hk => by
      have hks := hargs_lt_cur k hk
      refine ⟨fun h => hks.1 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]),
        fun ⟨h1_, h2_⟩ => hks.2 ⟨by omega, by rw [hB5_p] at h2_; omega⟩⟩)
    (by rw [hB5_p]; omega) remB5 (by omega)
  rcases hargs with ⟨wmB6, remB6, hevB6, hremB6, hExtB6⟩
  have hB16 := memBufExt_trans (sc := [sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2])
    hB15 hExtB6
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (fun y hy => by
      rw [hL7_p]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by rw [hL7_p]; have := hslots_lt ptrSlot (by simp); omega)
  refine ⟨wmB6, remB6, ?_, by omega, ?_⟩
  · rw [evalMemStmt, if_neg (by omega), if_neg (by rw [hL7_tag]; exact htag0)]
    dsimp only [mSeqList] at hevB_hdr ⊢
    rw [evalMemStmt] at hevB_hdr ⊢
    cases hs_st : evalMemStmt w R A u Dc (.storeInd ptrSlot sConst1) wmL7 om (remL7 - 24) with
    | none => simp [hs_st] at hevB_hdr
    | some v =>
      rcases v with ⟨wa, oa, ra⟩; simp only [hs_st] at hevB_hdr ⊢
      rw [dif_pos (evalMemStmt_rem_le _ _ _ _ _ _ _ hs_st)] at hevB_hdr ⊢
      have hev_if1 := evalMemStmt_seq5_assoc hevB_hdr hevB6
      rw [hev_if1]
  · rw [memSymOpBits, if_neg htag0]
    simpa [memBitsBE, List.drop_succ_cons, List.append_assoc] using hB16

private lemma evalMemStmt_mEmitSymOps_step {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot opsStart opsCountSlot lenSlot sConst1 sConst2 sConst7
      sIdx sRec sTag sF1 sF2 sF3 sF4 sNumA sAStart sAIdx sARec sOff sStr
      sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
      sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 4 ≤ w) (wmL om : ℕ → ℕ) (ops0 nOps l pCur i0 d remL tailSum : ℕ)
    (ops : Fin nOps → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (args : (i : Fin nOps) → Fin (ops i).2.2.2.2.2.1 → ℕ × ℕ)
    (cur : Fin nOps) (hcur_val : cur.val = i0) (hi0 : i0 < nOps) (hl_w : l < w)
    (hops_w : ops0 + 7 * nOps < 2 ^ w)
    (hargs_w : ∀ i : Fin nOps, (ops i).2.2.2.2.2.2 + 2 * (ops i).2.2.2.2.2.1 < 2 ^ w)
    (hfields_w : ∀ i : Fin nOps,
      (ops i).2.1 < 2 ^ w ∧ (ops i).2.2.2.1 < 2 ^ w ∧
      (if (ops i).1 = 0 then (ops i).2.2.1 < 2
        else (ops i).2.2.1 < 2 ^ w ∧ (ops i).2.2.2.2.1 < 2 ^ w) ∧
      ∀ j : Fin (ops i).2.2.2.2.2.1, (args i j).1 < 2 ^ w ∧ (args i j).2 < 2 ^ w)
    (wmi : wmL sIdx = i0) (wmp : wmL ptrSlot = pCur) (wmops : wmL opsStart = ops0)
    (wml : wmL lenSlot = l) (wm1 : wmL sConst1 = 1) (wm2 : wmL sConst2 = 2)
    (wm7 : wmL sConst7 = 7)
    (hopsL : ∀ i : Fin nOps,
      wmL (ops0 + 7 * i.val) = (ops i).1 ∧ wmL (ops0 + 7 * i.val + 1) = (ops i).2.1 ∧
      wmL (ops0 + 7 * i.val + 2) = (ops i).2.2.1 ∧ wmL (ops0 + 7 * i.val + 3) = (ops i).2.2.2.1 ∧
      wmL (ops0 + 7 * i.val + 4) = (ops i).2.2.2.2.1 ∧
      wmL (ops0 + 7 * i.val + 5) = (ops i).2.2.2.2.2.1 ∧
      wmL (ops0 + 7 * i.val + 6) = (ops i).2.2.2.2.2.2)
    (hargsL : ∀ (i : Fin nOps) (j : Fin (ops i).2.2.2.2.2.1),
      wmL ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
      wmL ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2)
    (hslots_lt : ∀ x ∈ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
      sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2], x < pCur)
    (hops_lt_slots : ∀ k < 7 * nOps,
      ops0 + k ∉ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2])
    (hargs_lt_slots : ∀ (i : Fin nOps) (k : ℕ), k < 2 * (ops i).2.2.2.2.2.1 →
      (ops i).2.2.2.2.2.2 + k ∉ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2,
        sConst7, sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff,
        sStr, sInnerIdx, sTmp1, sTmp2] ∧
      ¬ (pCur ≤ (ops i).2.2.2.2.2.2 + k ∧ (ops i).2.2.2.2.2.2 + k < pCur +
        ((if (ops cur).1 = 0 then 2 * l + 4 else 4 * l + 3) +
          (ops cur).2.2.2.2.2.1 * (2 * l + 1))))
    (hp_op_w : pCur + ((if (ops cur).1 = 0 then 2 * l + 4 else 4 * l + 3) +
      (ops cur).2.2.2.2.2.1 * (2 * l + 1)) < 2 ^ w)
    (hrem_need : 36 + (66 * w + 700) + 24 + (500 + 1500 * l) +
        (160 + (100 * w + 700 * l + 700) * (ops cur).2.2.2.2.2.1) + 72 +
        (40 + (100 * w + 1500 * l + 1500) * d + (100 * w + 700 * l + 700) * tailSum) ≤
        remL) :
    ∃ wm9 rem9,
      evalMemStmt w R A u Dc
        (mSeqList
          [ .binOp .mul sTmp1 sIdx sConst7, .binOp .add sRec opsStart sTmp1,
            .loadInd sTag sRec,
            .binOp .add sRec sRec sConst1, .loadInd sF1 sRec,
            .binOp .add sRec sRec sConst1, .loadInd sF2 sRec,
            .binOp .add sRec sRec sConst1, .loadInd sF3 sRec,
            .binOp .add sRec sRec sConst1, .loadInd sF4 sRec,
            .binOp .add sRec sRec sConst1, .loadInd sNumA sRec,
            .binOp .add sRec sRec sConst1, .loadInd sAStart sRec,
            .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
            .ifZero sTag
              (mSeqList
                [ .setConst sTmp1 0, .storeInd ptrSlot sTmp1,
                  .binOp .add ptrSlot ptrSlot sConst1,
                  mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  .storeInd ptrSlot sF2, .binOp .add ptrSlot ptrSlot sConst1,
                  mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  mEmitArgs ptrSlot sAStart sNumA lenSlot sConst1 sConst2
                    sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 ])
              (mSeqList
                [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
                  mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  mEmitBitsBE ptrSlot sF2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  mEmitBitsBE ptrSlot sF4 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                  mEmitArgs ptrSlot sAStart sNumA lenSlot sConst1 sConst2
                    sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 ]),
            .binOp .add sIdx sIdx sConst1 ])
        wmL om (remL - 36) = some (wm9, om, rem9) ∧
      remL - (100 * w + 1500 * l + 1500 +
        (100 * w + 700 * l + 700) * (ops cur).2.2.2.2.2.1) ≤ rem9 - 30 ∧
      wm9 sIdx = i0 + 1 ∧
      MemBufExt ptrSlot [sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart,
        sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2]
        (memSymOpBits l (ops cur).1 (ops cur).2.1 (ops cur).2.2.1 (ops cur).2.2.2.1
          (ops cur).2.2.2.2.1 (ops cur).2.2.2.2.2.1 (args cur)) wmL wm9 := by
  have hInj : Function.Injective ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2,
      sConst7, sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 23, i ≠ j →
      ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2].get j) := fun i j hij => hInj.ne hij
  have hne_0_7 : ptrSlot ≠ sIdx := hne_s ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_4_0 : sConst1 ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_8 : sConst1 ≠ sRec := hne_s ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_4_9 : sConst1 ≠ sTag := hne_s ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_4_10 : sConst1 ≠ sF1 := hne_s ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_4_11 : sConst1 ≠ sF2 := hne_s ⟨4, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_4_12 : sConst1 ≠ sF3 := hne_s ⟨4, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_4_13 : sConst1 ≠ sF4 := hne_s ⟨4, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_4_14 : sConst1 ≠ sNumA := hne_s ⟨4, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_4_15 : sConst1 ≠ sAStart := hne_s ⟨4, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_4_16 : sConst1 ≠ sAIdx := hne_s ⟨4, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_4_17 : sConst1 ≠ sARec := hne_s ⟨4, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_4_18 : sConst1 ≠ sOff := hne_s ⟨4, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_4_19 : sConst1 ≠ sStr := hne_s ⟨4, by decide⟩ ⟨19, by decide⟩ (by decide)
  have hne_4_20 : sConst1 ≠ sInnerIdx := hne_s ⟨4, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_4_21 : sConst1 ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_4_22 : sConst1 ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_7_0 : sIdx ≠ ptrSlot := hne_s ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_7_8 : sIdx ≠ sRec := hne_s ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_7_9 : sIdx ≠ sTag := hne_s ⟨7, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_7_10 : sIdx ≠ sF1 := hne_s ⟨7, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_7_11 : sIdx ≠ sF2 := hne_s ⟨7, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_7_12 : sIdx ≠ sF3 := hne_s ⟨7, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_7_13 : sIdx ≠ sF4 := hne_s ⟨7, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_7_14 : sIdx ≠ sNumA := hne_s ⟨7, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_7_15 : sIdx ≠ sAStart := hne_s ⟨7, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_7_16 : sIdx ≠ sAIdx := hne_s ⟨7, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_7_17 : sIdx ≠ sARec := hne_s ⟨7, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_7_18 : sIdx ≠ sOff := hne_s ⟨7, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_7_19 : sIdx ≠ sStr := hne_s ⟨7, by decide⟩ ⟨19, by decide⟩ (by decide)
  have hne_7_20 : sIdx ≠ sInnerIdx := hne_s ⟨7, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_7_21 : sIdx ≠ sTmp1 := hne_s ⟨7, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_7_22 : sIdx ≠ sTmp2 := hne_s ⟨7, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hp_1_w : pCur + 1 < 2 ^ w := by split_ifs at hp_op_w <;> omega
  have hargs_pc : ∀ (i : Fin nOps) (k : ℕ), k < 2 * (ops i).2.2.2.2.2.1 →
      (ops i).2.2.2.2.2.2 + k ∉ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2,
        sConst7, sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff,
        sStr, sInnerIdx, sTmp1, sTmp2] ∧
      (ops i).2.2.2.2.2.2 + k ≠ pCur := fun i k hk =>
    ⟨(hargs_lt_slots i k hk).1, fun h => (hargs_lt_slots i k hk).2
      ⟨by rw [h], by rw [h]; split_ifs <;> omega⟩⟩
  have hHdr := evalMemStmt_mEmitSymOps_hdr (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    ptrSlot opsStart opsCountSlot lenSlot sConst1 sConst2 sConst7 sIdx sRec sTag sF1 sF2
    sF3 sF4 sNumA sAStart sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 hDisj hw wmL om ops0
    nOps l pCur i0 d remL tailSum ops args cur hcur_val hi0 wmi wmp wmops wml wm1 wm2 wm7
    hops_w hp_1_w hopsL hargsL hslots_lt hops_lt_slots hargs_pc hrem_need
  rcases hHdr with ⟨wmL7, remL7, hevHdr, hremL7_ge, hremL7_avail, hL7_p, hL7_tag, hL7_f1,
    hL7_f2, hL7_f3, hL7_f4, hL7_na, hL7_as, hL7_l, hL7_1, hL7_2, hL7_args, hExtPre⟩
  have hcur_fw := hfields_w cur
  have hif : ∃ wm8 rem8,
      evalMemStmt w R A u Dc
        (.ifZero sTag
          (mSeqList
            [ .setConst sTmp1 0, .storeInd ptrSlot sTmp1, .binOp .add ptrSlot ptrSlot sConst1,
              mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              .storeInd ptrSlot sF2, .binOp .add ptrSlot ptrSlot sConst1,
              mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitArgs ptrSlot sAStart sNumA lenSlot sConst1 sConst2
                sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 ])
          (mSeqList
            [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
              mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitBitsBE ptrSlot sF2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitBitsBE ptrSlot sF4 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
              mEmitArgs ptrSlot sAStart sNumA lenSlot sConst1 sConst2
                sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 ]))
        wmL7 om remL7 = some (wm8, om, rem8) ∧
      remL7 - (24 + (500 + 1500 * l) +
        (160 + (100 * w + 700 * l + 700) * (ops cur).2.2.2.2.2.1)) ≤ rem8 ∧
      MemBufExt ptrSlot [sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2]
        ((memSymOpBits l (ops cur).1 (ops cur).2.1 (ops cur).2.2.1 (ops cur).2.2.2.1
          (ops cur).2.2.2.2.1 (ops cur).2.2.2.2.2.1 (args cur)).drop 1) wmL7 wm8 := by
    by_cases htag0 : (ops cur).1 = 0
    · simp only [htag0, ↓reduceIte] at hcur_fw
      have hp0 : pCur + (2 * l + 4 + (ops cur).2.2.2.2.2.1 * (2 * l + 1)) < 2 ^ w := by
        simpa [htag0] using hp_op_w
      exact evalMemStmt_mEmitSymOps_if0 ptrSlot opsStart opsCountSlot lenSlot sConst1 sConst2
        sConst7 sIdx sRec sTag sF1 sF2 sF3 sF4 sNumA sAStart sAIdx sARec sOff sStr sInnerIdx
        sTmp1 sTmp2 hDisj hw wmL7 om pCur l (ops cur) (args cur) hl_w htag0 hcur_fw
        hL7_p hL7_tag hL7_f1 hL7_f2 hL7_f3 hL7_na hL7_as hL7_l hL7_1 hL7_2 (hargs_w cur)
        hL7_args hslots_lt
        (fun k hk => ⟨(hargs_lt_slots cur k hk).1, fun ⟨h1_, h2_⟩ =>
          (hargs_lt_slots cur k hk).2 ⟨h1_, by rw [if_pos htag0]; exact h2_⟩⟩)
        hp0 remL7 (by omega)
    · simp only [htag0, ↓reduceIte] at hcur_fw
      have hp1 : pCur + (4 * l + 3 + (ops cur).2.2.2.2.2.1 * (2 * l + 1)) < 2 ^ w := by
        simpa [htag0] using hp_op_w
      exact evalMemStmt_mEmitSymOps_if1 (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
        ptrSlot opsStart opsCountSlot lenSlot sConst1 sConst2 sConst7 sIdx sRec sTag sF1 sF2
        sF3 sF4 sNumA sAStart sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 hDisj hw wmL7 om pCur
        l (ops cur) (args cur) hl_w htag0 hcur_fw
        hL7_p hL7_tag hL7_f1 hL7_f2 hL7_f3 hL7_f4 hL7_na hL7_as hL7_l hL7_1 hL7_2
        (hargs_w cur) hL7_args hslots_lt
        (fun k hk => ⟨(hargs_lt_slots cur k hk).1, fun ⟨h1_, h2_⟩ =>
          (hargs_lt_slots cur k hk).2 ⟨h1_, by rw [if_neg htag0]; exact h2_⟩⟩)
        hp1 remL7 (by omega)
  rcases hif with ⟨wm8, rem8, hev8, hrem8, hExt8⟩
  have hExtOp := memBufExt_trans (sc := [sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart,
      sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2]) hExtPre hExt8
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (fun y hy => by
      rw [wmp]
      exact hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    (by rw [wmp]; exact hslots_lt ptrSlot (by simp))
  have h8_i : wm8 sIdx = i0 := by
    rw [hExtOp.2.2 _ hne_7_0 (by simp [hne_7_8, hne_7_9, hne_7_10, hne_7_11, hne_7_12,
      hne_7_13, hne_7_14, hne_7_15, hne_7_16, hne_7_17, hne_7_18, hne_7_19, hne_7_20, hne_7_21,
      hne_7_22])
      (by rw [wmp]; intro h; have := hslots_lt sIdx (by simp); omega), wmi]
  have h8_1 : wm8 sConst1 = 1 := by
    rw [hExtOp.2.2 _ hne_4_0 (by simp [hne_4_8, hne_4_9, hne_4_10, hne_4_11, hne_4_12,
      hne_4_13, hne_4_14, hne_4_15, hne_4_16, hne_4_17, hne_4_18, hne_4_19, hne_4_20, hne_4_21,
      hne_4_22])
      (by rw [wmp]; intro h; have := hslots_lt sConst1 (by simp); omega), wm1]
  have hev9 : evalMemStmt w R A u Dc (.binOp .add sIdx sIdx sConst1) wm8 om rem8 =
      some (Function.update wm8 sIdx (i0 + 1), om, rem8 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem8 < 42 by omega), h8_i, h8_1,
      evalMemBinOp_add_eq (by omega : i0 + 1 < 2 ^ w)]
  set wm9 := Function.update wm8 sIdx (i0 + 1)
  set rem9 := rem8 - 42
  have hmem_drop : [true] ++ (memSymOpBits l (ops cur).1 (ops cur).2.1 (ops cur).2.2.1
      (ops cur).2.2.2.1 (ops cur).2.2.2.2.1 (ops cur).2.2.2.2.2.1 (args cur)).drop 1 =
      memSymOpBits l (ops cur).1 (ops cur).2.1 (ops cur).2.2.1 (ops cur).2.2.2.1
        (ops cur).2.2.2.2.1 (ops cur).2.2.2.2.2.1 (args cur) := by
    unfold memSymOpBits; split_ifs <;> rfl
  have hbool_get : ∀ (xs ys : List Bool), xs = ys → ∀ (k : ℕ) (hx : k < xs.length)
      (hy : k < ys.length), xs[k]'hx = ys[k]'hy := by rintro _ _ rfl _ _ _; rfl
  have hExt9 : MemBufExt ptrSlot [sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart,
      sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2]
      (memSymOpBits l (ops cur).1 (ops cur).2.1 (ops cur).2.2.1 (ops cur).2.2.2.1
        (ops cur).2.2.2.2.1 (ops cur).2.2.2.2.2.1 (args cur)) wmL wm9 := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [wm9]; rw [Function.update_of_ne hne_0_7, hExtOp.1, hmem_drop]
    · intro k hk
      have hk' : k < ([true] ++ (memSymOpBits l (ops cur).1 (ops cur).2.1 (ops cur).2.2.1
          (ops cur).2.2.2.1 (ops cur).2.2.2.2.1 (ops cur).2.2.2.2.2.1 (args cur)).drop 1).length :=
        by rwa [hmem_drop]
      have hne_i : wmL ptrSlot + k ≠ sIdx := fun h => by
        have := hslots_lt sIdx (by simp); rw [wmp] at h; omega
      dsimp only [wm9]
      rw [Function.update_of_ne hne_i, hExtOp.2.1 k hk', hbool_get _ _ hmem_drop k hk' hk]
    · intro a ha hsc har
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hsc
      dsimp only [wm9]
      rw [Function.update_of_ne hsc.1]
      apply hExtOp.2.2 a ha (by simp [hsc])
      intro ⟨h1_, h2_⟩; apply har; exact ⟨h1_, by rwa [← hmem_drop]⟩
  have hev89 : evalMemStmt w R A u Dc
      (mSeqList
        [ .ifZero sTag
            (mSeqList
              [ .setConst sTmp1 0, .storeInd ptrSlot sTmp1, .binOp .add ptrSlot ptrSlot sConst1,
                mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                .storeInd ptrSlot sF2, .binOp .add ptrSlot ptrSlot sConst1,
                mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                mEmitArgs ptrSlot sAStart sNumA lenSlot sConst1 sConst2
                  sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 ])
            (mSeqList
              [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
                mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                mEmitBitsBE ptrSlot sF2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                mEmitBitsBE ptrSlot sF4 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                mEmitArgs ptrSlot sAStart sNumA lenSlot sConst1 sConst2
                  sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 ]),
          .binOp .add sIdx sIdx sConst1 ])
      wmL7 om remL7 = some (wm9, om, rem9) := by
    dsimp only [mSeqList] at hev8 ⊢
    rw [evalMemStmt_seq_of_eq hev8 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev8)]
    exact hev9
  have hbody := evalMemStmt_mSeqList_append _ _ (by simp) (by simp) hevHdr hev89
  exact ⟨wm9, rem9, hbody, by omega, by simp [wm9], hExt9⟩

lemma evalMemStmt_mEmitSymOps {w R A u : ℕ} {Dc : ℕ → ℕ}
    (ptrSlot opsStart opsCountSlot lenSlot sConst1 sConst2 sConst7
      sIdx sRec sTag sF1 sF2 sF3 sF4 sNumA sAStart sAIdx sARec sOff sStr
      sInnerIdx sTmp1 sTmp2 : ℕ)
    (hDisj : [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
      sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2].Nodup)
    (hw : 4 ≤ w) (wm om : ℕ → ℕ) (ops0 nOps l : ℕ)
    (ops : Fin nOps → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (args : (i : Fin nOps) → Fin (ops i).2.2.2.2.2.1 → ℕ × ℕ)
    (hl_w : l < w)
    (hS_ops : wm opsStart = ops0) (hS_oc : wm opsCountSlot = nOps) (hS_l : wm lenSlot = l)
    (hS_1 : wm sConst1 = 1) (hS_2 : wm sConst2 = 2) (hS_7 : wm sConst7 = 7)
    (hops_w : ops0 + 7 * nOps < 2 ^ w)
    (hargs_w : ∀ i : Fin nOps, (ops i).2.2.2.2.2.2 + 2 * (ops i).2.2.2.2.2.1 < 2 ^ w)
    (hfields_w : ∀ i : Fin nOps,
      (ops i).2.1 < 2 ^ w ∧ (ops i).2.2.2.1 < 2 ^ w ∧
      (if (ops i).1 = 0 then (ops i).2.2.1 < 2
        else (ops i).2.2.1 < 2 ^ w ∧ (ops i).2.2.2.2.1 < 2 ^ w) ∧
      ∀ j : Fin (ops i).2.2.2.2.2.1, (args i j).1 < 2 ^ w ∧ (args i j).2 < 2 ^ w)
    (hops_mem : ∀ i : Fin nOps,
      wm (ops0 + 7 * i.val) = (ops i).1 ∧
      wm (ops0 + 7 * i.val + 1) = (ops i).2.1 ∧
      wm (ops0 + 7 * i.val + 2) = (ops i).2.2.1 ∧
      wm (ops0 + 7 * i.val + 3) = (ops i).2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 4) = (ops i).2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 5) = (ops i).2.2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 6) = (ops i).2.2.2.2.2.2)
    (hargs_mem : ∀ (i : Fin nOps) (j : Fin (ops i).2.2.2.2.2.1),
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2)
    (hslots_lt : ∀ x ∈ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
      sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2], x < wm ptrSlot)
    (hops_lt_slots : ∀ k < 7 * nOps,
      ops0 + k ∉ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2] ∧
      ¬ (wm ptrSlot ≤ ops0 + k ∧ ops0 + k < wm ptrSlot +
        ((∑ i : Fin nOps, ((if (ops i).1 = 0 then 2 * l + 4 else 4 * l + 3) +
          (ops i).2.2.2.2.2.1 * (2 * l + 1))) + 1)))
    (hargs_lt_slots : ∀ (i : Fin nOps) (k : ℕ), k < 2 * (ops i).2.2.2.2.2.1 →
      (ops i).2.2.2.2.2.2 + k ∉ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2,
        sConst7, sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2] ∧
      ¬ (wm ptrSlot ≤ (ops i).2.2.2.2.2.2 + k ∧ (ops i).2.2.2.2.2.2 + k < wm ptrSlot +
        ((∑ i : Fin nOps, ((if (ops i).1 = 0 then 2 * l + 4 else 4 * l + 3) +
          (ops i).2.2.2.2.2.1 * (2 * l + 1))) + 1)))
    (hp_w : wm ptrSlot + ((∑ i : Fin nOps, ((if (ops i).1 = 0 then 2 * l + 4 else 4 * l + 3) +
      (ops i).2.2.2.2.2.1 * (2 * l + 1))) + 1) < 2 ^ w)
    (rem : ℕ)
    (hrem : 160 + (100 * w + 1500 * l + 1500) * nOps +
      (100 * w + 700 * l + 700) * (∑ i : Fin nOps, (ops i).2.2.2.2.2.1) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mEmitSymOps ptrSlot opsStart opsCountSlot lenSlot sConst1 sConst2 sConst7
          sIdx sRec sTag sF1 sF2 sF3 sF4 sNumA sAStart sAIdx sARec sOff sStr
          sInnerIdx sTmp1 sTmp2)
        wm om rem = some (wm', om, rem') ∧
      rem - (160 + (100 * w + 1500 * l + 1500) * nOps +
        (100 * w + 700 * l + 700) * (∑ i : Fin nOps, (ops i).2.2.2.2.2.1)) ≤ rem' ∧
      MemBufExt ptrSlot [sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart,
        sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2]
        ((List.finRange nOps).flatMap (fun i =>
            memSymOpBits l (ops i).1 (ops i).2.1 (ops i).2.2.1 (ops i).2.2.2.1
              (ops i).2.2.2.2.1 (ops i).2.2.2.2.2.1 (args i)) ++ [false])
        wm wm' := by
  have hInj : Function.Injective ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2,
      sConst7, sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
      sInnerIdx, sTmp1, sTmp2].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 23, i ≠ j →
      ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2].get i) ≠
      ([ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
        sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
        sInnerIdx, sTmp1, sTmp2].get j) := fun i j hij => hInj.ne hij
  have hne_0_4 : ptrSlot ≠ sConst1 := hne_s ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_0_7 : ptrSlot ≠ sIdx := hne_s ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_0_8 : ptrSlot ≠ sRec := hne_s ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_0_9 : ptrSlot ≠ sTag := hne_s ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_0_10 : ptrSlot ≠ sF1 := hne_s ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_0_11 : ptrSlot ≠ sF2 := hne_s ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_0_12 : ptrSlot ≠ sF3 := hne_s ⟨0, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_0_13 : ptrSlot ≠ sF4 := hne_s ⟨0, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_0_14 : ptrSlot ≠ sNumA := hne_s ⟨0, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_0_15 : ptrSlot ≠ sAStart := hne_s ⟨0, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_0_21 : ptrSlot ≠ sTmp1 := hne_s ⟨0, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_1_0 : opsStart ≠ ptrSlot := hne_s ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_1_7 : opsStart ≠ sIdx := hne_s ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_1_8 : opsStart ≠ sRec := hne_s ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_1_9 : opsStart ≠ sTag := hne_s ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_1_10 : opsStart ≠ sF1 := hne_s ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_1_11 : opsStart ≠ sF2 := hne_s ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_1_12 : opsStart ≠ sF3 := hne_s ⟨1, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_1_13 : opsStart ≠ sF4 := hne_s ⟨1, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_1_14 : opsStart ≠ sNumA := hne_s ⟨1, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_1_15 : opsStart ≠ sAStart := hne_s ⟨1, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_1_16 : opsStart ≠ sAIdx := hne_s ⟨1, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_1_17 : opsStart ≠ sARec := hne_s ⟨1, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_1_18 : opsStart ≠ sOff := hne_s ⟨1, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_1_19 : opsStart ≠ sStr := hne_s ⟨1, by decide⟩ ⟨19, by decide⟩ (by decide)
  have hne_1_20 : opsStart ≠ sInnerIdx := hne_s ⟨1, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_1_21 : opsStart ≠ sTmp1 := hne_s ⟨1, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_1_22 : opsStart ≠ sTmp2 := hne_s ⟨1, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_2_0 : opsCountSlot ≠ ptrSlot := hne_s ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_2_7 : opsCountSlot ≠ sIdx := hne_s ⟨2, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_2_8 : opsCountSlot ≠ sRec := hne_s ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_2_9 : opsCountSlot ≠ sTag := hne_s ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_2_10 : opsCountSlot ≠ sF1 := hne_s ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_2_11 : opsCountSlot ≠ sF2 := hne_s ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_2_12 : opsCountSlot ≠ sF3 := hne_s ⟨2, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_2_13 : opsCountSlot ≠ sF4 := hne_s ⟨2, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_2_14 : opsCountSlot ≠ sNumA := hne_s ⟨2, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_2_15 : opsCountSlot ≠ sAStart := hne_s ⟨2, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_2_16 : opsCountSlot ≠ sAIdx := hne_s ⟨2, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_2_17 : opsCountSlot ≠ sARec := hne_s ⟨2, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_2_18 : opsCountSlot ≠ sOff := hne_s ⟨2, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_2_19 : opsCountSlot ≠ sStr := hne_s ⟨2, by decide⟩ ⟨19, by decide⟩ (by decide)
  have hne_2_20 : opsCountSlot ≠ sInnerIdx := hne_s ⟨2, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_2_21 : opsCountSlot ≠ sTmp1 := hne_s ⟨2, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_2_22 : opsCountSlot ≠ sTmp2 := hne_s ⟨2, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_3_0 : lenSlot ≠ ptrSlot := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_7 : lenSlot ≠ sIdx := hne_s ⟨3, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_3_8 : lenSlot ≠ sRec := hne_s ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_3_9 : lenSlot ≠ sTag := hne_s ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_3_10 : lenSlot ≠ sF1 := hne_s ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_3_11 : lenSlot ≠ sF2 := hne_s ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_3_12 : lenSlot ≠ sF3 := hne_s ⟨3, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_3_13 : lenSlot ≠ sF4 := hne_s ⟨3, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_3_14 : lenSlot ≠ sNumA := hne_s ⟨3, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_3_15 : lenSlot ≠ sAStart := hne_s ⟨3, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_3_16 : lenSlot ≠ sAIdx := hne_s ⟨3, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_3_17 : lenSlot ≠ sARec := hne_s ⟨3, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_3_18 : lenSlot ≠ sOff := hne_s ⟨3, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_3_19 : lenSlot ≠ sStr := hne_s ⟨3, by decide⟩ ⟨19, by decide⟩ (by decide)
  have hne_3_20 : lenSlot ≠ sInnerIdx := hne_s ⟨3, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_3_21 : lenSlot ≠ sTmp1 := hne_s ⟨3, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_3_22 : lenSlot ≠ sTmp2 := hne_s ⟨3, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_4_0 : sConst1 ≠ ptrSlot := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_7 : sConst1 ≠ sIdx := hne_s ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_4_8 : sConst1 ≠ sRec := hne_s ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_4_9 : sConst1 ≠ sTag := hne_s ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_4_10 : sConst1 ≠ sF1 := hne_s ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_4_11 : sConst1 ≠ sF2 := hne_s ⟨4, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_4_12 : sConst1 ≠ sF3 := hne_s ⟨4, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_4_13 : sConst1 ≠ sF4 := hne_s ⟨4, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_4_14 : sConst1 ≠ sNumA := hne_s ⟨4, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_4_15 : sConst1 ≠ sAStart := hne_s ⟨4, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_4_16 : sConst1 ≠ sAIdx := hne_s ⟨4, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_4_17 : sConst1 ≠ sARec := hne_s ⟨4, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_4_18 : sConst1 ≠ sOff := hne_s ⟨4, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_4_19 : sConst1 ≠ sStr := hne_s ⟨4, by decide⟩ ⟨19, by decide⟩ (by decide)
  have hne_4_20 : sConst1 ≠ sInnerIdx := hne_s ⟨4, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_4_21 : sConst1 ≠ sTmp1 := hne_s ⟨4, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_4_22 : sConst1 ≠ sTmp2 := hne_s ⟨4, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_5_0 : sConst2 ≠ ptrSlot := hne_s ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_5_7 : sConst2 ≠ sIdx := hne_s ⟨5, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_5_8 : sConst2 ≠ sRec := hne_s ⟨5, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_5_9 : sConst2 ≠ sTag := hne_s ⟨5, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_5_10 : sConst2 ≠ sF1 := hne_s ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_5_11 : sConst2 ≠ sF2 := hne_s ⟨5, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_5_12 : sConst2 ≠ sF3 := hne_s ⟨5, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_5_13 : sConst2 ≠ sF4 := hne_s ⟨5, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_5_14 : sConst2 ≠ sNumA := hne_s ⟨5, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_5_15 : sConst2 ≠ sAStart := hne_s ⟨5, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_5_16 : sConst2 ≠ sAIdx := hne_s ⟨5, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_5_17 : sConst2 ≠ sARec := hne_s ⟨5, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_5_18 : sConst2 ≠ sOff := hne_s ⟨5, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_5_19 : sConst2 ≠ sStr := hne_s ⟨5, by decide⟩ ⟨19, by decide⟩ (by decide)
  have hne_5_20 : sConst2 ≠ sInnerIdx := hne_s ⟨5, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_5_21 : sConst2 ≠ sTmp1 := hne_s ⟨5, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_5_22 : sConst2 ≠ sTmp2 := hne_s ⟨5, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_6_0 : sConst7 ≠ ptrSlot := hne_s ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_6_7 : sConst7 ≠ sIdx := hne_s ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hne_6_8 : sConst7 ≠ sRec := hne_s ⟨6, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_6_9 : sConst7 ≠ sTag := hne_s ⟨6, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_6_10 : sConst7 ≠ sF1 := hne_s ⟨6, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_6_11 : sConst7 ≠ sF2 := hne_s ⟨6, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_6_12 : sConst7 ≠ sF3 := hne_s ⟨6, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_6_13 : sConst7 ≠ sF4 := hne_s ⟨6, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_6_14 : sConst7 ≠ sNumA := hne_s ⟨6, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_6_15 : sConst7 ≠ sAStart := hne_s ⟨6, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_6_16 : sConst7 ≠ sAIdx := hne_s ⟨6, by decide⟩ ⟨16, by decide⟩ (by decide)
  have hne_6_17 : sConst7 ≠ sARec := hne_s ⟨6, by decide⟩ ⟨17, by decide⟩ (by decide)
  have hne_6_18 : sConst7 ≠ sOff := hne_s ⟨6, by decide⟩ ⟨18, by decide⟩ (by decide)
  have hne_6_19 : sConst7 ≠ sStr := hne_s ⟨6, by decide⟩ ⟨19, by decide⟩ (by decide)
  have hne_6_20 : sConst7 ≠ sInnerIdx := hne_s ⟨6, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_6_21 : sConst7 ≠ sTmp1 := hne_s ⟨6, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_6_22 : sConst7 ≠ sTmp2 := hne_s ⟨6, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_7_0 : sIdx ≠ ptrSlot := hne_s ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_7_8 : sIdx ≠ sRec := hne_s ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_7_9 : sIdx ≠ sTag := hne_s ⟨7, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_7_10 : sIdx ≠ sF1 := hne_s ⟨7, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_7_11 : sIdx ≠ sF2 := hne_s ⟨7, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_7_12 : sIdx ≠ sF3 := hne_s ⟨7, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_7_13 : sIdx ≠ sF4 := hne_s ⟨7, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_7_14 : sIdx ≠ sNumA := hne_s ⟨7, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_7_15 : sIdx ≠ sAStart := hne_s ⟨7, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_7_20 : sIdx ≠ sInnerIdx := hne_s ⟨7, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_7_21 : sIdx ≠ sTmp1 := hne_s ⟨7, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_7_22 : sIdx ≠ sTmp2 := hne_s ⟨7, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_8_9 : sRec ≠ sTag := hne_s ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hne_8_10 : sRec ≠ sF1 := hne_s ⟨8, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_8_11 : sRec ≠ sF2 := hne_s ⟨8, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_8_12 : sRec ≠ sF3 := hne_s ⟨8, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_8_13 : sRec ≠ sF4 := hne_s ⟨8, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_8_14 : sRec ≠ sNumA := hne_s ⟨8, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_8_15 : sRec ≠ sAStart := hne_s ⟨8, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_9_0 : sTag ≠ ptrSlot := hne_s ⟨9, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_9_8 : sTag ≠ sRec := hne_s ⟨9, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_9_10 : sTag ≠ sF1 := hne_s ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne_9_11 : sTag ≠ sF2 := hne_s ⟨9, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_9_12 : sTag ≠ sF3 := hne_s ⟨9, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_9_13 : sTag ≠ sF4 := hne_s ⟨9, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_9_14 : sTag ≠ sNumA := hne_s ⟨9, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_9_15 : sTag ≠ sAStart := hne_s ⟨9, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_10_0 : sF1 ≠ ptrSlot := hne_s ⟨10, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_10_8 : sF1 ≠ sRec := hne_s ⟨10, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_10_11 : sF1 ≠ sF2 := hne_s ⟨10, by decide⟩ ⟨11, by decide⟩ (by decide)
  have hne_10_12 : sF1 ≠ sF3 := hne_s ⟨10, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_10_13 : sF1 ≠ sF4 := hne_s ⟨10, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_10_14 : sF1 ≠ sNumA := hne_s ⟨10, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_10_15 : sF1 ≠ sAStart := hne_s ⟨10, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_10_21 : sF1 ≠ sTmp1 := hne_s ⟨10, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_11_0 : sF2 ≠ ptrSlot := hne_s ⟨11, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_11_8 : sF2 ≠ sRec := hne_s ⟨11, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_11_12 : sF2 ≠ sF3 := hne_s ⟨11, by decide⟩ ⟨12, by decide⟩ (by decide)
  have hne_11_13 : sF2 ≠ sF4 := hne_s ⟨11, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_11_14 : sF2 ≠ sNumA := hne_s ⟨11, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_11_15 : sF2 ≠ sAStart := hne_s ⟨11, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_11_20 : sF2 ≠ sInnerIdx := hne_s ⟨11, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_11_21 : sF2 ≠ sTmp1 := hne_s ⟨11, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_11_22 : sF2 ≠ sTmp2 := hne_s ⟨11, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_12_0 : sF3 ≠ ptrSlot := hne_s ⟨12, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_12_8 : sF3 ≠ sRec := hne_s ⟨12, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_12_13 : sF3 ≠ sF4 := hne_s ⟨12, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne_12_14 : sF3 ≠ sNumA := hne_s ⟨12, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_12_15 : sF3 ≠ sAStart := hne_s ⟨12, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_12_20 : sF3 ≠ sInnerIdx := hne_s ⟨12, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_12_21 : sF3 ≠ sTmp1 := hne_s ⟨12, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_12_22 : sF3 ≠ sTmp2 := hne_s ⟨12, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_13_0 : sF4 ≠ ptrSlot := hne_s ⟨13, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_13_8 : sF4 ≠ sRec := hne_s ⟨13, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_13_14 : sF4 ≠ sNumA := hne_s ⟨13, by decide⟩ ⟨14, by decide⟩ (by decide)
  have hne_13_15 : sF4 ≠ sAStart := hne_s ⟨13, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_13_20 : sF4 ≠ sInnerIdx := hne_s ⟨13, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_13_21 : sF4 ≠ sTmp1 := hne_s ⟨13, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_13_22 : sF4 ≠ sTmp2 := hne_s ⟨13, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_14_0 : sNumA ≠ ptrSlot := hne_s ⟨14, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_14_8 : sNumA ≠ sRec := hne_s ⟨14, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hne_14_15 : sNumA ≠ sAStart := hne_s ⟨14, by decide⟩ ⟨15, by decide⟩ (by decide)
  have hne_14_20 : sNumA ≠ sInnerIdx := hne_s ⟨14, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_14_21 : sNumA ≠ sTmp1 := hne_s ⟨14, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_14_22 : sNumA ≠ sTmp2 := hne_s ⟨14, by decide⟩ ⟨22, by decide⟩ (by decide)
  have hne_15_0 : sAStart ≠ ptrSlot := hne_s ⟨15, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_15_20 : sAStart ≠ sInnerIdx := hne_s ⟨15, by decide⟩ ⟨20, by decide⟩ (by decide)
  have hne_15_21 : sAStart ≠ sTmp1 := hne_s ⟨15, by decide⟩ ⟨21, by decide⟩ (by decide)
  have hne_15_22 : sAStart ≠ sTmp2 := hne_s ⟨15, by decide⟩ ⟨22, by decide⟩ (by decide)
  have h2_lt : 2 < 2 ^ w := by
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h7_lt : 7 < 2 ^ w := by
    have : 2 ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let ptr0 := wm ptrSlot
  let opLen : Fin nOps → ℕ := fun i =>
    (if (ops i).1 = 0 then 2 * l + 4 else 4 * l + 3) + (ops i).2.2.2.2.2.1 * (2 * l + 1)
  have hpref_len : ∀ k ≤ nOps,
      (((List.finRange nOps).take k).flatMap (fun i =>
        memSymOpBits l (ops i).1 (ops i).2.1 (ops i).2.2.1 (ops i).2.2.2.1
          (ops i).2.2.2.2.1 (ops i).2.2.2.2.2.1 (args i))).length =
        ∑ i : Fin nOps, if i.val < k then opLen i else 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ d ih =>
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.flatMap_append,
        List.length_append, ih (by omega)]
      simp only [List.getElem_finRange, Fin.cast_mk]
      have hite : ∀ i : Fin nOps,
          (if i.val < d + 1 then opLen i else 0) =
            (if i.val < d then opLen i else 0) + (if i.val = d then opLen i else 0) := by
        intro i
        by_cases hi : i.val < d
        · simp [hi, show i.val < d + 1 by omega, show i.val ≠ d by omega]
        · by_cases hid : i.val = d
          · subst hid; simp
          · simp [hi, hid, show ¬ i.val < d + 1 by omega]
      simp_rw [hite, Finset.sum_add_distrib]
      have hid : (∑ i : Fin nOps, if i.val = d then opLen i else 0) = opLen ⟨d, hk⟩ := by
        have : ∀ i : Fin nOps,
            (if i.val = d then opLen i else 0) = if i = ⟨d, hk⟩ then opLen ⟨d, hk⟩ else 0 := by
          intro i
          by_cases h1 : i = ⟨d, hk⟩
          · subst h1; simp
          · have h2 : i.val ≠ d := fun h => h1 (Fin.ext h)
            simp [h1, h2]
        simp [this]
      rw [hid]; simp [memSymOpBits_length, opLen]
  have hLoop : ∀ (nRem i0 : ℕ) (wmL : ℕ → ℕ) (remL : ℕ),
      i0 ≤ nOps → nRem = nOps - i0 →
      wmL sIdx = i0 →
      wmL ptrSlot = ptr0 + (∑ i : Fin nOps, if i.val < i0 then opLen i else 0) →
      wmL opsStart = ops0 → wmL opsCountSlot = nOps → wmL lenSlot = l →
      wmL sConst1 = 1 → wmL sConst2 = 2 → wmL sConst7 = 7 →
      (∀ i : Fin nOps,
        wmL (ops0 + 7 * i.val) = (ops i).1 ∧
        wmL (ops0 + 7 * i.val + 1) = (ops i).2.1 ∧
        wmL (ops0 + 7 * i.val + 2) = (ops i).2.2.1 ∧
        wmL (ops0 + 7 * i.val + 3) = (ops i).2.2.2.1 ∧
        wmL (ops0 + 7 * i.val + 4) = (ops i).2.2.2.2.1 ∧
        wmL (ops0 + 7 * i.val + 5) = (ops i).2.2.2.2.2.1 ∧
        wmL (ops0 + 7 * i.val + 6) = (ops i).2.2.2.2.2.2) →
      (∀ (i : Fin nOps) (j : Fin (ops i).2.2.2.2.2.1),
        wmL ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
        wmL ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2) →
      40 + (100 * w + 1500 * l + 1500) * nRem +
        (100 * w + 700 * l + 700) *
          (∑ i : Fin nOps, if i0 ≤ i.val then (ops i).2.2.2.2.2.1 else 0) ≤ remL →
      ∃ wmL' remL',
        evalMemStmt w R A u Dc
          (.whileLt sIdx opsCountSlot
            (mSeqList
              [ .binOp .mul sTmp1 sIdx sConst7, .binOp .add sRec opsStart sTmp1,
                .loadInd sTag sRec,
                .binOp .add sRec sRec sConst1, .loadInd sF1 sRec,
                .binOp .add sRec sRec sConst1, .loadInd sF2 sRec,
                .binOp .add sRec sRec sConst1, .loadInd sF3 sRec,
                .binOp .add sRec sRec sConst1, .loadInd sF4 sRec,
                .binOp .add sRec sRec sConst1, .loadInd sNumA sRec,
                .binOp .add sRec sRec sConst1, .loadInd sAStart sRec,
                .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
                .ifZero sTag
                  (mSeqList
                    [ .setConst sTmp1 0, .storeInd ptrSlot sTmp1,
                      .binOp .add ptrSlot ptrSlot sConst1,
                      mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                      .storeInd ptrSlot sF2, .binOp .add ptrSlot ptrSlot sConst1,
                      mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                      mEmitArgs ptrSlot sAStart sNumA lenSlot sConst1 sConst2
                        sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 ])
                  (mSeqList
                    [ .storeInd ptrSlot sConst1, .binOp .add ptrSlot ptrSlot sConst1,
                      mEmitBitsBE ptrSlot sF1 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                      mEmitBitsBE ptrSlot sF2 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                      mEmitBitsBE ptrSlot sF3 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                      mEmitBitsBE ptrSlot sF4 lenSlot sConst1 sInnerIdx sTmp1 sTmp2,
                      mEmitArgs ptrSlot sAStart sNumA lenSlot sConst1 sConst2
                        sAIdx sARec sOff sStr sInnerIdx sTmp1 sTmp2 ]),
                .binOp .add sIdx sIdx sConst1 ]))
          wmL om remL = some (wmL', om, remL') ∧
        remL - (40 + (100 * w + 1500 * l + 1500) * nRem +
          (100 * w + 700 * l + 700) *
            (∑ i : Fin nOps, if i0 ≤ i.val then (ops i).2.2.2.2.2.1 else 0)) ≤ remL' ∧
        MemBufExt ptrSlot [sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart,
          sAIdx, sARec, sOff, sStr, sInnerIdx, sTmp1, sTmp2]
          (((List.finRange nOps).drop i0).flatMap (fun i =>
            memSymOpBits l (ops i).1 (ops i).2.1 (ops i).2.2.1 (ops i).2.2.2.1
              (ops i).2.2.2.2.1 (ops i).2.2.2.2.2.1 (args i)))
          wmL wmL' := by
    intro nRem
    induction nRem with
    | zero =>
      intro i0 wmL remL hi0 hn wmi wmp _ wmoc _ _ _ _ _ _ hrl
      have hin : i0 = nOps := by omega
      rw [evalMemStmt, dif_neg (by omega), if_neg (by rw [wmi, wmoc, hin]; omega)]
      have hdrop : (List.finRange nOps).drop i0 = [] := List.drop_of_length_le (by simp [hin])
      refine ⟨wmL, remL - 36, rfl, by omega, ?_, ?_, ?_⟩
      · simp [hdrop]
      · intro k hk; simp [hdrop] at hk
      · intro a _ _ _; rfl
    | succ d ih =>
      intro i0 wmL remL hi0 hn wmi wmp wmops wmoc wml wm1 wm2 wm7 hopsL hargsL hrl
      have hin : i0 < nOps := by omega
      let cur : Fin nOps := ⟨i0, hin⟩
      set opCur := ops cur
      set prefL := ∑ i : Fin nOps, if i.val < i0 then opLen i else 0
      set pCur := ptr0 + prefL
      have hpref_next : (∑ i : Fin nOps, if i.val < i0 + 1 then opLen i else 0) =
          prefL + opLen cur := by
        have : ∀ i : Fin nOps, (if i.val < i0 + 1 then opLen i else 0) =
            (if i.val < i0 then opLen i else 0) + (if i = cur then opLen cur else 0) := by
          intro i; by_cases hi : i.val < i0
          · simp [hi, show i.val < i0 + 1 by omega, show i ≠ cur by intro h; simp [cur, h] at hi]
          · by_cases heq : i = cur
            · subst heq; simp [cur]
            · simp [hi, show ¬ i.val < i0 + 1 by
                intro h; apply heq; apply Fin.ext; dsimp only [cur]; omega, heq]
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp only [↓reduceIte]; rfl
      have hpref_tot : prefL + opLen cur ≤ ∑ i : Fin nOps, opLen i := by
        rw [← hpref_next]
        exact Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
      have hrem_split : (∑ i : Fin nOps, if i0 ≤ i.val then (ops i).2.2.2.2.2.1 else 0) =
          opCur.2.2.2.2.2.1 +
          (∑ i : Fin nOps, if i0 + 1 ≤ i.val then (ops i).2.2.2.2.2.1 else 0) := by
        have : ∀ i : Fin nOps, (if i0 ≤ i.val then (ops i).2.2.2.2.2.1 else 0) =
            (if i = cur then opCur.2.2.2.2.2.1 else 0) +
            (if i0 + 1 ≤ i.val then (ops i).2.2.2.2.2.1 else 0) := by
          intro i; by_cases heq : i = cur
          · subst heq; simp [cur, opCur]
          · by_cases hge : i0 + 1 ≤ i.val
            · simp [heq, hge, (by omega : i0 ≤ i.val)]
            · simp [heq, hge, show ¬ i0 ≤ i.val by
                intro h; apply heq; apply Fin.ext; dsimp only [cur]; omega]
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp only [↓reduceIte]
      have hrem_mul : (100 * w + 1500 * l + 1500) * (d + 1) =
          (100 * w + 1500 * l + 1500) + (100 * w + 1500 * l + 1500) * d := by ring
      have hrem_mul2 : (100 * w + 700 * l + 700) *
          (∑ i : Fin nOps, if i0 ≤ i.val then (ops i).2.2.2.2.2.1 else 0) =
          (100 * w + 700 * l + 700) * opCur.2.2.2.2.2.1 +
          (100 * w + 700 * l + 700) *
            (∑ i : Fin nOps, if i0 + 1 ≤ i.val then (ops i).2.2.2.2.2.1 else 0) := by
        rw [hrem_split]; ring
      rw [hrem_mul, hrem_mul2] at hrl
      have h_cur_val : opCur.2.2.2.2.2.1 = (ops cur).2.2.2.2.2.1 := rfl
      have hrem_need : 36 + (66 * w + 700) + 24 + (500 + 1500 * l) +
          (160 + (100 * w + 700 * l + 700) * (ops cur).2.2.2.2.2.1) + 72 +
          (40 + (100 * w + 1500 * l + 1500) * d + (100 * w + 700 * l + 700) *
            (∑ i : Fin nOps, if i0 + 1 ≤ i.val then (ops i).2.2.2.2.2.1 else 0)) ≤ remL := by
        rw [h_cur_val] at hrl
        have h_c1 : 36 + (66 * w + 700) + 24 + (500 + 1500 * l) + 160 + 72 ≤
            100 * w + 1500 * l + 1500 := by omega
        have h_sum_le : 36 + (66 * w + 700) + 24 + (500 + 1500 * l) +
            (160 + (100 * w + 700 * l + 700) * (ops cur).2.2.2.2.2.1) + 72 +
            (40 + (100 * w + 1500 * l + 1500) * d + (100 * w + 700 * l + 700) *
              (∑ i : Fin nOps, if i0 + 1 ≤ i.val then (ops i).2.2.2.2.2.1 else 0)) ≤
            40 + ((100 * w + 1500 * l + 1500) + (100 * w + 1500 * l + 1500) * d) +
            ((100 * w + 700 * l + 700) * (ops cur).2.2.2.2.2.1 +
              (100 * w + 700 * l + 700) *
                (∑ i : Fin nOps, if i0 + 1 ≤ i.val then (ops i).2.2.2.2.2.1 else 0)) := by
          omega
        exact le_trans h_sum_le hrl
      have hsum_op : (∑ i : Fin nOps, opLen i) =
          ∑ i : Fin nOps, ((if (ops i).1 = 0 then 2 * l + 4 else 4 * l + 3) +
            (ops i).2.2.2.2.2.1 * (2 * l + 1)) := rfl
      have hp_op_w : pCur + opLen cur < 2 ^ w := by
        have := hpref_tot; rw [hsum_op] at this; dsimp only [pCur, prefL] at *; omega
      have hslots_pc : ∀ x ∈ [ptrSlot, opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7,
          sIdx, sRec, sTag, sF1, sF2, sF3, sF4, sNumA, sAStart, sAIdx, sARec, sOff, sStr,
          sInnerIdx, sTmp1, sTmp2], x < pCur := fun x hx => by
        have := hslots_lt x hx; dsimp only [pCur]; omega
      obtain ⟨wm9, rem9, hbody, hrem9_ge, hwmi9, hExt9⟩ :=
        evalMemStmt_mEmitSymOps_step ptrSlot opsStart opsCountSlot lenSlot sConst1 sConst2 sConst7
          sIdx sRec sTag sF1 sF2 sF3 sF4 sNumA sAStart sAIdx sARec sOff sStr sInnerIdx sTmp1
          sTmp2 hDisj hw wmL om ops0 nOps l pCur i0 d remL
          (∑ i : Fin nOps, if i0 + 1 ≤ i.val then (ops i).2.2.2.2.2.1 else 0)
          ops args cur rfl hin hl_w hops_w hargs_w hfields_w
          wmi wmp wmops wml wm1 wm2 wm7 hopsL hargsL hslots_pc
          (fun k hk => (hops_lt_slots k hk).1)
          (fun i k hk =>
            ⟨(hargs_lt_slots i k hk).1, fun ⟨h1_, h2_⟩ =>
              (hargs_lt_slots i k hk).2 ⟨by dsimp only [pCur] at h1_; omega, by
                have hpt := hpref_tot
                have h_op : (if (ops cur).1 = 0 then 2 * l + 4 else 4 * l + 3) +
                    (ops cur).2.2.2.2.2.1 * (2 * l + 1) = opLen cur := rfl
                dsimp only [pCur] at h2_ ⊢
                rw [Nat.add_assoc, h_op] at h2_
                exact Nat.lt_of_lt_of_le h2_
                  (Nat.le_trans (Nat.add_le_add_left hpt ptr0)
                    (Nat.add_le_add_left (Nat.le_add_right _ 1) ptr0))⟩⟩)
          hp_op_w hrem_need
      have h9_le := evalMemStmt_rem_le _ _ _ _ _ _ _ hbody
      have hrem_tail : 40 + (100 * w + 1500 * l + 1500) * d + (100 * w + 700 * l + 700) *
          (∑ i : Fin nOps, if i0 + 1 ≤ i.val then (ops i).2.2.2.2.2.1 else 0) ≤
          remL - (100 * w + 1500 * l + 1500 +
            (100 * w + 700 * l + 700) * (ops cur).2.2.2.2.2.1) := by
        apply Nat.le_sub_of_add_le'
        rw [h_cur_val] at hrl
        exact le_trans (by omega) hrl
      have hrem9_ih_ge : 40 + (100 * w + 1500 * l + 1500) * d + (100 * w + 700 * l + 700) *
          (∑ i : Fin nOps, if i0 + 1 ≤ i.val then (ops i).2.2.2.2.2.1 else 0) ≤ rem9 - 30 :=
        le_trans hrem_tail hrem9_ge
      have hrem9_40 : 40 ≤ rem9 - 30 :=
        le_trans (Nat.le_add_right 40 _) (le_trans (Nat.le_add_right _ _) hrem9_ih_ge)
      have hremL_36 : 36 ≤ remL := by
        have h_c36 : 36 ≤ 40 + ((100 * w + 1500 * l + 1500) + (100 * w + 1500 * l + 1500) * d) +
            ((100 * w + 700 * l + 700) * opCur.2.2.2.2.2.1 +
              (100 * w + 700 * l + 700) *
                (∑ i : Fin nOps, if i0 + 1 ≤ i.val then (ops i).2.2.2.2.2.1 else 0)) := by
          omega
        exact le_trans h_c36 hrl
      rw [evalMemStmt, dif_neg (Nat.not_lt.mpr hremL_36),
        if_pos (by rw [wmi, wmoc]; exact hin), hbody]
      dsimp only
      rw [dif_neg (by clear hExt9 hbody hrem_need hrem_tail hrem9_ih_ge hrem9_ge; omega)]
      have hpres : ∀ s ∈ [opsStart, opsCountSlot, lenSlot, sConst1, sConst2, sConst7],
          wm9 s = wmL s := by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hExt9.2.2 _ hne_1_0
            (by simp [hne_1_7, hne_1_8, hne_1_9, hne_1_10, hne_1_11, hne_1_12, hne_1_13, hne_1_14,
              hne_1_15, hne_1_16, hne_1_17, hne_1_18, hne_1_19, hne_1_20, hne_1_21, hne_1_22])
            (by rw [wmp]; intro h; rw [memSymOpBits_length] at h
                have := hslots_lt s (by simp); omega)
        · exact hExt9.2.2 _ hne_2_0
            (by simp [hne_2_7, hne_2_8, hne_2_9, hne_2_10, hne_2_11, hne_2_12, hne_2_13, hne_2_14,
              hne_2_15, hne_2_16, hne_2_17, hne_2_18, hne_2_19, hne_2_20, hne_2_21, hne_2_22])
            (by rw [wmp]; intro h; rw [memSymOpBits_length] at h
                have := hslots_lt s (by simp); omega)
        · exact hExt9.2.2 _ hne_3_0
            (by simp [hne_3_7, hne_3_8, hne_3_9, hne_3_10, hne_3_11, hne_3_12, hne_3_13, hne_3_14,
              hne_3_15, hne_3_16, hne_3_17, hne_3_18, hne_3_19, hne_3_20, hne_3_21, hne_3_22])
            (by rw [wmp]; intro h; rw [memSymOpBits_length] at h
                have := hslots_lt s (by simp); omega)
        · exact hExt9.2.2 _ hne_4_0
            (by simp [hne_4_7, hne_4_8, hne_4_9, hne_4_10, hne_4_11, hne_4_12, hne_4_13, hne_4_14,
              hne_4_15, hne_4_16, hne_4_17, hne_4_18, hne_4_19, hne_4_20, hne_4_21, hne_4_22])
            (by rw [wmp]; intro h; rw [memSymOpBits_length] at h
                have := hslots_lt s (by simp); omega)
        · exact hExt9.2.2 _ hne_5_0
            (by simp [hne_5_7, hne_5_8, hne_5_9, hne_5_10, hne_5_11, hne_5_12, hne_5_13, hne_5_14,
              hne_5_15, hne_5_16, hne_5_17, hne_5_18, hne_5_19, hne_5_20, hne_5_21, hne_5_22])
            (by rw [wmp]; intro h; rw [memSymOpBits_length] at h
                have := hslots_lt s (by simp); omega)
        · exact hExt9.2.2 _ hne_6_0
            (by simp [hne_6_7, hne_6_8, hne_6_9, hne_6_10, hne_6_11, hne_6_12, hne_6_13, hne_6_14,
              hne_6_15, hne_6_16, hne_6_17, hne_6_18, hne_6_19, hne_6_20, hne_6_21, hne_6_22])
            (by rw [wmp]; intro h; rw [memSymOpBits_length] at h
                have := hslots_lt s (by simp); omega)
      have hp9 : wm9 ptrSlot = ptr0 + ∑ i : Fin nOps, if i.val < i0 + 1 then opLen i else 0 := by
        rw [hExt9.1, wmp, memSymOpBits_length]
        have h_op : (if (ops cur).1 = 0 then 2 * l + 4 else 4 * l + 3) +
            (ops cur).2.2.2.2.2.1 * (2 * l + 1) = opLen cur := rfl
        dsimp only [pCur]; rw [Nat.add_assoc, h_op, ← hpref_next]
      have h_op_le : wmL ptrSlot +
          (memSymOpBits l (ops cur).1 (ops cur).2.1 (ops cur).2.2.1 (ops cur).2.2.2.1
            (ops cur).2.2.2.2.1 (ops cur).2.2.2.2.2.1 (args cur)).length ≤
          ptr0 + (∑ i : Fin nOps, opLen i + 1) := by
        rw [wmp, memSymOpBits_length]
        have h_op : (if (ops cur).1 = 0 then 2 * l + 4 else 4 * l + 3) +
            (ops cur).2.2.2.2.2.1 * (2 * l + 1) = opLen cur := rfl
        dsimp only [pCur]; rw [Nat.add_assoc, h_op]
        exact Nat.le_trans (Nat.add_le_add_left hpref_tot ptr0)
          (Nat.add_le_add_left (Nat.le_add_right _ 1) ptr0)
      have hrem_ih : 40 + (100 * w + 1500 * l + 1500) * d + (100 * w + 700 * l + 700) *
          (∑ i : Fin nOps, if i0 + 1 ≤ i.val then (ops i).2.2.2.2.2.1 else 0) ≤ rem9 - 30 :=
        hrem9_ih_ge
      obtain ⟨wmL', remL', hevRec, hremRec, hExtRec⟩ :=
        ih (i0 + 1) wm9 (rem9 - 30) (by omega) (by omega) hwmi9 hp9
          (hpres opsStart (by simp) |>.trans wmops)
          (hpres opsCountSlot (by simp) |>.trans wmoc)
          (hpres lenSlot (by simp) |>.trans wml)
          (hpres sConst1 (by simp) |>.trans wm1)
          (hpres sConst2 (by simp) |>.trans wm2)
          (hpres sConst7 (by simp) |>.trans wm7)
          (fun i => by
            have hi := hopsL i
            have hd : ∀ d, d < 7 → wm9 (ops0 + 7 * i.val + d) = wmL (ops0 + 7 * i.val + d) :=
              fun d hd => by
                have hks := hops_lt_slots (7 * i.val + d) (by omega)
                rw [show ops0 + 7 * i.val + d = ops0 + (7 * i.val + d) by omega]
                exact hExt9.2.2 _ (fun h => hks.1 (by simp [h]))
                  (fun h => hks.1 (by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
                      simp [h]))
                  (fun ⟨h1_, h2_⟩ => hks.2 ⟨by rw [wmp] at h1_; dsimp only [pCur] at h1_; omega,
                    Nat.lt_of_lt_of_le h2_ h_op_le⟩)
            have h0 := hd 0 (by decide)
            rw [Nat.add_zero] at h0
            exact ⟨by rw [h0, hi.1], by rw [hd 1 (by decide), hi.2.1],
              by rw [hd 2 (by decide), hi.2.2.1], by rw [hd 3 (by decide), hi.2.2.2.1],
              by rw [hd 4 (by decide), hi.2.2.2.2.1], by rw [hd 5 (by decide), hi.2.2.2.2.2.1],
              by rw [hd 6 (by decide), hi.2.2.2.2.2.2]⟩)
          (fun i j => by
            have hij := hargsL i j
            have h0s := hargs_lt_slots i (2 * j.val) (by omega)
            have h1s := hargs_lt_slots i (2 * j.val + 1) (by omega)
            refine ⟨?_, ?_⟩
            · rw [hExt9.2.2 _ (fun h => h0s.1 (by simp [h]))
                (fun h => h0s.1 (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
                    simp [h]))
                (fun ⟨h1_, h2_⟩ => h0s.2 ⟨by rw [wmp] at h1_; dsimp only [pCur] at h1_; omega,
                  Nat.lt_of_lt_of_le h2_ h_op_le⟩), hij.1]
            · have ha_eq : (ops i).2.2.2.2.2.2 + 2 * j.val + 1 =
                  (ops i).2.2.2.2.2.2 + (2 * j.val + 1) := by omega
              rw [ha_eq, hExt9.2.2 _ (fun h => h1s.1 (by simp [h]))
                (fun h => h1s.1 (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
                    simp [h]))
                (fun ⟨h1_, h2_⟩ => h1s.2 ⟨by rw [wmp] at h1_; dsimp only [pCur] at h1_; omega,
                  Nat.lt_of_lt_of_le h2_ h_op_le⟩), ← ha_eq, hij.2])
          hrem_ih
      have hrem_final : remL - (40 + (100 * w + 1500 * l + 1500) * (d + 1) +
          (100 * w + 700 * l + 700) *
            (∑ i : Fin nOps, if i0 ≤ i.val then (ops i).2.2.2.2.2.1 else 0)) ≤ remL' := by
        rw [hrem_mul, hrem_mul2, h_cur_val,
          show 40 + (100 * w + 1500 * l + 1500 + (100 * w + 1500 * l + 1500) * d) +
            ((100 * w + 700 * l + 700) * (ops cur).2.2.2.2.2.1 +
              (100 * w + 700 * l + 700) *
                (∑ i : Fin nOps, if i0 + 1 ≤ i.val then (ops i).2.2.2.2.2.1 else 0)) =
            (100 * w + 1500 * l + 1500 + (100 * w + 700 * l + 700) * (ops cur).2.2.2.2.2.1) +
            (40 + (100 * w + 1500 * l + 1500) * d + (100 * w + 700 * l + 700) *
              (∑ i : Fin nOps, if i0 + 1 ≤ i.val then (ops i).2.2.2.2.2.1 else 0)) by omega,
          ← Nat.sub_sub]
        exact le_trans (Nat.sub_le_sub_right hrem9_ge _) hremRec
      refine ⟨wmL', remL', hevRec, hrem_final, ?_⟩
      have hExtComb := memBufExt_trans hExt9 hExtRec
        (fun x hx => hx) (fun x hx => hx)
        (fun y hy => by
          rw [wmp]
          have := hslots_lt y (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl <;> simp)
          omega)
        (by rw [wmp]; have := hslots_lt ptrSlot (by simp); omega)
      have hdrop_eq : (List.finRange nOps).drop i0 =
          ⟨i0, hin⟩ :: (List.finRange nOps).drop (i0 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hin])]; simp
      rw [hdrop_eq]
      simpa only [List.flatMap_cons, cur, opCur] using hExtComb
  have hev_i : evalMemStmt w R A u Dc (.setConst sIdx 0) wm om rem =
      some (Function.update wm sIdx 0, om, rem - 18) := by
    simp [evalMemStmt, show ¬ rem < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm0 := Function.update wm sIdx 0
  have hExt0 : MemBufExt ptrSlot [sIdx] [] wm wm0 :=
    ⟨by simp [wm0, Function.update_of_ne (hne_0_7)],
      fun k hk => by simp at hk,
      fun a _ hsc _ => by
        simp only [List.mem_singleton] at hsc; dsimp only [wm0]
        exact Function.update_of_ne hsc _ _⟩
  obtain ⟨wm1, rem1, hevL, hremL, hExtL⟩ :=
    hLoop nOps 0 wm0 (rem - 18) (Nat.zero_le _) (Nat.sub_zero nOps).symm
      (by simp [wm0]) (by simp [wm0, Function.update_of_ne (hne_0_7), ptr0])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_1_7), hS_ops])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_2_7), hS_oc])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_3_7), hS_l])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_4_7), hS_1])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_5_7), hS_2])
      (by dsimp only [wm0]; rw [Function.update_of_ne (hne_6_7), hS_7])
      (fun i => by
        have hi := hops_mem i
        have hd : ∀ d, d < 7 → wm0 (ops0 + 7 * i.val + d) = wm (ops0 + 7 * i.val + d) :=
          fun d hd => by
            have hks := hops_lt_slots (7 * i.val + d) (by omega)
            rw [show ops0 + 7 * i.val + d = ops0 + (7 * i.val + d) by omega]
            exact Function.update_of_ne (fun h => hks.1 (by simp [h])) _ _
        have h0 := hd 0 (by decide)
        rw [Nat.add_zero] at h0
        exact ⟨by rw [h0, hi.1], by rw [hd 1 (by decide), hi.2.1],
          by rw [hd 2 (by decide), hi.2.2.1], by rw [hd 3 (by decide), hi.2.2.2.1],
          by rw [hd 4 (by decide), hi.2.2.2.2.1], by rw [hd 5 (by decide), hi.2.2.2.2.2.1],
          by rw [hd 6 (by decide), hi.2.2.2.2.2.2]⟩)
      (fun i j => by
        have hij := hargs_mem i j
        have h0s := hargs_lt_slots i (2 * j.val) (by omega)
        have h1s := hargs_lt_slots i (2 * j.val + 1) (by omega)
        exact ⟨by dsimp only [wm0]; rw [Function.update_of_ne (fun h => h0s.1 (by simp [h])),
            hij.1],
          by dsimp only [wm0]
             rw [show (ops i).2.2.2.2.2.2 + 2 * j.val + 1 =
                 (ops i).2.2.2.2.2.2 + (2 * j.val + 1) by omega,
               Function.update_of_ne (fun h => h1s.1 (by simp [h])), ← Nat.add_assoc, hij.2]⟩)
      (by simpa using (by omega : 40 + (100 * w + 1500 * l + 1500) * nOps +
        (100 * w + 700 * l + 700) * (∑ i : Fin nOps, (ops i).2.2.2.2.2.1) ≤ rem - 18))
  simp only [Nat.zero_le, ↓reduceIte] at hremL
  have hlen_all : ((List.finRange nOps).flatMap (fun i =>
      memSymOpBits l (ops i).1 (ops i).2.1 (ops i).2.2.1 (ops i).2.2.2.1
        (ops i).2.2.2.2.1 (ops i).2.2.2.2.2.1 (args i))).length =
      ∑ i : Fin nOps, opLen i := by
    rw [List.length_flatMap]
    simp_rw [memSymOpBits_length]
    rw [← Fin.sum_univ_def]
  have h1p : wm1 ptrSlot = ptr0 + ∑ i : Fin nOps, opLen i := by
    rw [hExtL.1, hExt0.1, List.drop_zero, hlen_all]; simp [ptr0]
  have hev_z : evalMemStmt w R A u Dc (.setConst sTmp1 0) wm1 om rem1 =
      some (Function.update wm1 sTmp1 0, om, rem1 - 18) := by
    simp [evalMemStmt, show ¬ rem1 < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm2 := Function.update wm1 sTmp1 0
  have hev_sz : evalMemStmt w R A u Dc (.storeInd ptrSlot sTmp1) wm2 om (rem1 - 18) =
      some (Function.update wm2 (ptr0 + ∑ i : Fin nOps, opLen i) 0, om, rem1 - 18 - 30) := by
    have h2p : wm2 ptrSlot = ptr0 + ∑ i : Fin nOps, opLen i := by
      dsimp only [wm2]
      rw [Function.update_of_ne (hne_0_21), h1p]
    simp [evalMemStmt, show ¬ rem1 - 18 < 30 by omega, h2p, wm2]
  set wm3 := Function.update wm2 (ptr0 + ∑ i : Fin nOps, opLen i) 0
  have hExt0L := memBufExt_trans hExt0 hExtL
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp) (fun x hx => hx)
    (fun y hy => by
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> simp)
      omega)
    (by exact hslots_lt ptrSlot (by simp))
  have h3_1 : wm3 sConst1 = 1 := by
    dsimp only [wm3, wm2]
    rw [Function.update_of_ne (by have := hslots_lt sConst1 (by simp); omega),
      Function.update_of_ne (hne_4_21),
      hExt0L.2.2 _ (hne_4_0) (by simp [hne_4_7, hne_4_8, hne_4_9, hne_4_10, hne_4_11, hne_4_12,
        hne_4_13, hne_4_14, hne_4_15, hne_4_16, hne_4_17, hne_4_18, hne_4_19, hne_4_20, hne_4_21,
        hne_4_22])
        (by intro h; have := hslots_lt sConst1 (by simp); omega), hS_1]
  have h3p : wm3 ptrSlot = ptr0 + ∑ i : Fin nOps, opLen i := by
    dsimp only [wm3, wm2]
    rw [Function.update_of_ne (by have := hslots_lt ptrSlot (by simp); omega),
      Function.update_of_ne (hne_0_21), h1p]
  have hev_inc : evalMemStmt w R A u Dc (.binOp .add ptrSlot ptrSlot sConst1) wm3 om
      (rem1 - 18 - 30) =
      some (Function.update wm3 ptrSlot (ptr0 + (∑ i : Fin nOps, opLen i) + 1), om,
        rem1 - 18 - 30 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem1 - 18 - 30 < 42 by omega), h3p, h3_1,
      evalMemBinOp_add_eq (by omega : ptr0 + (∑ i : Fin nOps, opLen i) + 1 < 2 ^ w)]
  set wm4 := Function.update wm3 ptrSlot (ptr0 + (∑ i : Fin nOps, opLen i) + 1)
  have hExtEnd : MemBufExt ptrSlot [sTmp1] [false] wm1 wm4 := by
    refine ⟨by simp [wm4, h1p, Nat.add_assoc], fun k hk => ?_, fun a ha hsc har => ?_⟩
    · have hk0 : k = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at hk; exact hk
      subst hk0; rw [h1p, Nat.add_zero]
      dsimp only [wm4, wm3]
      rw [Function.update_of_ne (by have := hslots_lt ptrSlot (by simp); omega),
        Function.update_self]
      rfl
    · simp only [List.mem_singleton] at hsc
      have hne_end : a ≠ ptr0 + ∑ i : Fin nOps, opLen i := fun h => by
        apply har; rw [h, h1p]; exact ⟨le_rfl, by simp⟩
      simp [wm4, wm3, wm2, Function.update_of_ne ha, Function.update_of_ne hne_end,
        Function.update_of_ne hsc]
  have hExtAll := memBufExt_trans hExt0L hExtEnd
    (fun x hx => hx) (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp)
    (fun x hx => by
      simp only [List.mem_singleton] at hx; rw [hx]
      exact hslots_lt sTmp1 (by simp))
    (by exact hslots_lt ptrSlot (by simp))
  refine ⟨wm4, rem1 - 18 - 30 - 42, ?_, ?_, ?_⟩
  · dsimp only [mEmitSymOps]
    rw [evalMemStmt_mSeqList_cons (by simp) hev_i (Nat.sub_le _ _),
      evalMemStmt_mSeqList_cons (by simp) hevL (evalMemStmt_rem_le _ _ _ _ _ _ _ hevL),
      evalMemStmt_mSeqList_cons (by simp) hev_z (Nat.sub_le _ _),
      evalMemStmt_mSeqList_cons (by simp) hev_sz (Nat.sub_le _ _),
      evalMemStmt_mSeqList_singleton, hev_inc]
  · simp at hremL; omega
  · simpa [List.nil_append, List.drop_zero] using hExtAll

/-- Fixed 50-register allocation for emitting a `SymbolicTermProg` `Q_k` job into `outMem`. -/
structure SymEmitRegs where
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c6 : ℕ
  c7 : ℕ
  cw : ℕ
  cu16 : ℕ
  cr : ℕ
  cvSymTM : ℕ
  ck : ℕ
  clen : ℕ
  chdrLen : ℕ
  ctblDc : ℕ
  ctblLen : ℕ
  cjbStart : ℕ
  sProc : ℕ
  sPos : ℕ
  sOutAddr : ℕ
  sNumHid : ℕ
  sxInStart : ℕ
  snumIn : ℕ
  strieStart : ℕ
  strieCount : ℕ
  slibStart : ℕ
  slibCount : ℕ
  sopsStart : ℕ
  sopsCount : ℕ
  sPtr : ℕ
  sDataStart : ℕ
  sDLen : ℕ
  sTotLen : ℕ
  sPadLen : ℕ
  sIdx : ℕ
  sGIdx : ℕ
  sRec : ℕ
  sTag : ℕ
  sF1 : ℕ
  sF2 : ℕ
  sF3 : ℕ
  sF4 : ℕ
  sNumA : ℕ
  sAStart : ℕ
  sAIdx : ℕ
  sARec : ℕ
  sOff : ℕ
  sStr : ℕ
  sInnerIdx : ℕ
  sTmp1 : ℕ
  sTmp2 : ℕ
  sTmp3 : ℕ

/-- Canonical list of all 50 registers in `SymEmitRegs`. -/
def SymEmitRegs.allSlots (r : SymEmitRegs) : List ℕ :=
  [ r.c1, r.c2, r.c3, r.c6, r.c7, r.cw, r.cu16, r.cr, r.cvSymTM, r.ck, r.clen, r.chdrLen,
    r.ctblDc, r.ctblLen, r.cjbStart, r.sProc, r.sPos, r.sOutAddr, r.sNumHid, r.sxInStart,
    r.snumIn, r.strieStart, r.strieCount, r.slibStart, r.slibCount, r.sopsStart, r.sopsCount,
    r.sPtr, r.sDataStart, r.sDLen, r.sTotLen, r.sPadLen, r.sIdx, r.sGIdx, r.sRec, r.sTag,
    r.sF1, r.sF2, r.sF3, r.sF4, r.sNumA, r.sAStart, r.sAIdx, r.sARec, r.sOff, r.sStr,
    r.sInnerIdx, r.sTmp1, r.sTmp2, r.sTmp3 ]

private instance (r : SymEmitRegs) : NeZero r.allSlots.length :=
  ⟨by simp [SymEmitRegs.allSlots]⟩

/-- Scratch registers modified inside `mEmitSymData`. -/
def SymEmitRegs.dataScratch (r : SymEmitRegs) : List ℕ :=
  [ r.sIdx, r.sGIdx, r.sRec, r.sTag, r.sF1, r.sF2, r.sF3, r.sF4, r.sNumA, r.sAStart,
    r.sAIdx, r.sARec, r.sOff, r.sStr, r.sInnerIdx, r.sTmp1, r.sTmp2 ]

/-- Bitstring of serialized `SymbolicTermProg` payload matching `encodeSymData`. -/
def memSymData (l numHid numIn : ℕ) (xIn : Fin numIn → Bool)
    (nNodes : ℕ) (nodes : Fin nNodes → ℕ × ℕ × ℕ)
    (nLib : ℕ) (nG : Fin nLib → ℕ)
    (gs : (i : Fin nLib) → Fin (nG i) → ℕ × ℕ × Bool × Bool × Bool × Bool)
    (nOps : ℕ) (ops : Fin nOps → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (args : (i : Fin nOps) → Fin (ops i).2.2.2.2.2.1 → ℕ × ℕ) : List Bool :=
  List.replicate l true ++ [false] ++ memBitsBE l numHid ++
    ((List.finRange numIn).flatMap (fun i => [true, xIn i]) ++ [false]) ++
    ((List.finRange nNodes).flatMap (fun i =>
      memTrieNodeBits l (nodes i).1 (nodes i).2.1 (nodes i).2.2) ++ [false]) ++
    ((List.finRange nLib).flatMap (fun i => memLibCktBits l (nG i) (gs i)) ++ [false]) ++
    ((List.finRange nOps).flatMap (fun i =>
      memSymOpBits l (ops i).1 (ops i).2.1 (ops i).2.2.1 (ops i).2.2.2.1
        (ops i).2.2.2.2.1 (ops i).2.2.2.2.2.1 (args i)) ++ [false])

/-- `MemStmt` emitting `memSymData` at `wm[wm r.sPtr ..]` and advancing `wm r.sPtr`. -/
def mEmitSymData (r : SymEmitRegs) : MemStmt :=
  mSeqList
    [ mEmitRepBit r.sPtr r.clen r.c1 r.sIdx r.sTmp1 1,
      .setConst r.sTmp1 0,
      .storeInd r.sPtr r.sTmp1,
      .binOp .add r.sPtr r.sPtr r.c1,
      mEmitBitsBE r.sPtr r.sNumHid r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
      mEmitXIn r.sPtr r.sxInStart r.snumIn r.c1 r.sIdx r.sTmp1 r.sTmp2,
      mEmitTrie r.sPtr r.strieStart r.strieCount r.clen r.c1 r.c3 r.sIdx r.sRec r.sTag
        r.sF1 r.sF2 r.sInnerIdx r.sTmp1 r.sTmp2,
      mEmitLib r.sPtr r.slibStart r.slibCount r.clen r.c1 r.c2 r.c6 r.sIdx r.sGIdx r.sRec
        r.sF1 r.sF2 r.sF3 r.sF4 r.sNumA r.sAStart r.sInnerIdx r.sTmp1 r.sTmp2,
      mEmitSymOps r.sPtr r.sopsStart r.sopsCount r.clen r.c1 r.c2 r.c7 r.sIdx r.sRec r.sTag
        r.sF1 r.sF2 r.sF3 r.sF4 r.sNumA r.sAStart r.sAIdx r.sARec r.sOff r.sStr
        r.sInnerIdx r.sTmp1 r.sTmp2 ]

/-- Scratch registers modified inside `mWriteSymProgBuf` (prior to `mEmitSerializedJob`). -/
def SymEmitRegs.progScratch (r : SymEmitRegs) : List ℕ :=
  [r.sPtr, r.sDataStart, r.sDLen, r.sTotLen, r.sPadLen] ++ r.dataScratch

/-- All scratch & job-stream registers modified inside `mEmitSymProgJob`. -/
def SymEmitRegs.jobScratch (r : SymEmitRegs) : List ℕ :=
  [r.sProc, r.sPos, r.sOutAddr, r.sTmp3] ++ r.progScratch

private lemma allSlots_get_not_mem_dataScratch (r : SymEmitRegs)
    (hDisj : r.allSlots.Nodup) (i : Fin 50) (hi : i.val < 32 ∨ i.val = 49) :
    r.allSlots.get i ∉ r.dataScratch := by
  have hInj := List.nodup_iff_injective_get.mp hDisj
  intro hmem
  have hds : r.dataScratch = (List.finRange 17).map fun j =>
      r.allSlots.get ⟨32 + j.val, by simp [SymEmitRegs.allSlots]; omega⟩ := by
    simp [SymEmitRegs.dataScratch, SymEmitRegs.allSlots, List.finRange]
  rw [hds, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  exact hInj.ne (fun h => by
    have hv := congrArg Fin.val h; change i.val = 32 + j.val at hv; omega) hj.symm

private lemma mem_allSlots_of_mem_dataScratch (r : SymEmitRegs) {x : ℕ}
    (hx : x ∈ r.dataScratch) : x ∈ r.allSlots := by
  simp only [SymEmitRegs.dataScratch, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> simp [SymEmitRegs.allSlots]

private lemma mem_allSlots_of_mem_map (r : SymEmitRegs) (idxs : List (Fin r.allSlots.length))
    {a : ℕ} (h : a ∈ idxs.map r.allSlots.get) : a ∈ r.allSlots := by
  rw [List.mem_map] at h
  rcases h with ⟨i, _, rfl⟩
  exact List.get_mem _ _

private lemma allSlots_get_mem (r : SymEmitRegs) (i : Fin 50) :
    r.allSlots.get i ∈ r.allSlots :=
  List.get_mem _ _

private lemma allSlots_get_not_mem_progScratch (r : SymEmitRegs)
    (hDisj : r.allSlots.Nodup) (i : Fin 50) (hi : i.val < 27 ∨ i.val = 49) :
    r.allSlots.get i ∉ r.progScratch := by
  have hInj := List.nodup_iff_injective_get.mp hDisj
  intro hmem
  simp only [SymEmitRegs.progScratch, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false] at hmem
  rcases hmem with (h27 | h28 | h29 | h30 | h31) | hds
  · exact hInj.ne (fun h => by have hv := congrArg Fin.val h; change i.val = 27 at hv; omega)
      (show r.allSlots.get i = r.allSlots.get ⟨27, by simp [SymEmitRegs.allSlots]⟩ from h27)
  · exact hInj.ne (fun h => by have hv := congrArg Fin.val h; change i.val = 28 at hv; omega)
      (show r.allSlots.get i = r.allSlots.get ⟨28, by simp [SymEmitRegs.allSlots]⟩ from h28)
  · exact hInj.ne (fun h => by have hv := congrArg Fin.val h; change i.val = 29 at hv; omega)
      (show r.allSlots.get i = r.allSlots.get ⟨29, by simp [SymEmitRegs.allSlots]⟩ from h29)
  · exact hInj.ne (fun h => by have hv := congrArg Fin.val h; change i.val = 30 at hv; omega)
      (show r.allSlots.get i = r.allSlots.get ⟨30, by simp [SymEmitRegs.allSlots]⟩ from h30)
  · exact hInj.ne (fun h => by have hv := congrArg Fin.val h; change i.val = 31 at hv; omega)
      (show r.allSlots.get i = r.allSlots.get ⟨31, by simp [SymEmitRegs.allSlots]⟩ from h31)
  · exact allSlots_get_not_mem_dataScratch r hDisj i (by omega) hds

/-- `MemStmt` writing `memSymProgBits` into `wm[jbStart .. jbStart + k - 1]`. -/
def mWriteSymProgBuf (r : SymEmitRegs) : MemStmt :=
  mSeqList
    [ .binOp .add r.sPtr r.cjbStart r.chdrLen,
      .copy r.sDataStart r.sPtr,
      mEmitSymData r,
      .binOp .sub r.sDLen r.sPtr r.sDataStart,
      .binOp .sub r.sTotLen r.sPtr r.cjbStart,
      .binOp .sub r.sPadLen r.ck r.sTotLen,
      mEmitRepBit r.sPtr r.sPadLen r.c1 r.sIdx r.sTmp1 0,
      .copy r.sPtr r.cjbStart,
      mEmitBitsBE r.sPtr r.cvSymTM r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
      mEmitBitsBE r.sPtr r.sDLen r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
      mEmitBitsBE r.sPtr r.sNumHid r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
      mCopyDescrSlice r.sPtr r.ctblDc r.ctblLen r.c1 r.sIdx r.sTmp1 r.sTmp2 ]

/-- `MemStmt` writing tight unpadded `memSymProgBitsTight` into
`wm[jbStart .. jbStart + totLen - 1]` and leaving the exact job length in `wm' r.sTotLen`. -/
def mWriteSymProgBufTight (r : SymEmitRegs) : MemStmt :=
  mSeqList
    [ .binOp .add r.sPtr r.cjbStart r.chdrLen,
      .copy r.sDataStart r.sPtr,
      mEmitSymData r,
      .binOp .sub r.sDLen r.sPtr r.sDataStart,
      .binOp .sub r.sTotLen r.sPtr r.cjbStart,
      .copy r.sPtr r.cjbStart,
      mEmitBitsBE r.sPtr r.cvSymTM r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
      mEmitBitsBE r.sPtr r.sDLen r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
      mEmitBitsBE r.sPtr r.sNumHid r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
      mCopyDescrSlice r.sPtr r.ctblDc r.ctblLen r.c1 r.sIdx r.sTmp1 r.sTmp2 ]

/-- `MemStmt` emitting the full `SymbolicTermProg` `Q_k` job and packing it into `outMem`. -/
def mEmitSymProgJob (r : SymEmitRegs) : MemStmt :=
  mSeqList
    [ mWriteSymProgBuf r,
      mEmitSerializedJob r.sProc r.sPos r.sOutAddr r.cjbStart r.ck r.cw r.cu16 r.cr r.c1
        r.sIdx r.sTmp1 r.sTmp2 r.sTmp3 ]

/-- `MemStmt` emitting the tight unpadded `SymbolicTermProg` `Q_k` job and packing it into
`outMem`. -/
def mEmitSymProgJobTight (r : SymEmitRegs) : MemStmt :=
  mSeqList
    [ mWriteSymProgBufTight r,
      mEmitSerializedJob r.sProc r.sPos r.sOutAddr r.cjbStart r.sTotLen r.cw r.cu16 r.cr r.c1
        r.sIdx r.sTmp1 r.sTmp2 r.sTmp3 ]

lemma memSymData_length (l numHid numIn : ℕ) (xIn : Fin numIn → Bool)
    (nNodes : ℕ) (nodes : Fin nNodes → ℕ × ℕ × ℕ)
    (nLib : ℕ) (nG : Fin nLib → ℕ)
    (gs : (i : Fin nLib) → Fin (nG i) → ℕ × ℕ × Bool × Bool × Bool × Bool)
    (nOps : ℕ) (ops : Fin nOps → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (args : (i : Fin nOps) → Fin (ops i).2.2.2.2.2.1 → ℕ × ℕ) :
    (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length =
      (l + 1) + l + (2 * numIn + 1) + (nNodes * (2 * l + 2) + 1) +
        (2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5) + 1) +
        ((∑ i : Fin nOps, ((if (ops i).1 = 0 then 2 * l + 4 else 4 * l + 3) +
          (ops i).2.2.2.2.2.1 * (2 * l + 1))) + 1) := by
  unfold memSymData memBitsBE
  simp only [List.length_append, List.length_replicate, List.length_singleton, List.length_ofFn,
    List.length_flatMap]
  have h1 : (List.map (fun i : Fin numIn => ([true, xIn i] : List Bool).length)
      (List.finRange numIn)).sum = 2 * numIn := by simp; ring
  have h2 : (List.map (fun i : Fin nNodes =>
      (memTrieNodeBits l (nodes i).1 (nodes i).2.1 (nodes i).2.2).length)
      (List.finRange nNodes)).sum = nNodes * (2 * l + 2) := by
    simp [memTrieNodeBits_length]
  have h3 : (List.map (fun i : Fin nLib => (memLibCktBits l (nG i) (gs i)).length)
      (List.finRange nLib)).sum = 2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5) := by
    simp only [memLibCktBits_length]
    rw [← Fin.sum_univ_def]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      ← Finset.sum_mul]
    ring
  have h4 : (List.map (fun i : Fin nOps =>
      (memSymOpBits l (ops i).1 (ops i).2.1 (ops i).2.2.1 (ops i).2.2.2.1
        (ops i).2.2.2.2.1 (ops i).2.2.2.2.2.1 (args i)).length)
      (List.finRange nOps)).sum =
      ∑ i : Fin nOps, ((if (ops i).1 = 0 then 2 * l + 4 else 4 * l + 3) +
        (ops i).2.2.2.2.2.1 * (2 * l + 1)) := by
    simp only [memSymOpBits_length]
    rw [← Fin.sum_univ_def]
  rw [h1, h2, h3, h4]

private lemma symData_sub_le {a b c d e : ℕ} (h1 : a - b ≤ c) (h2 : c - d ≤ e) :
    a - (b + d) ≤ e := by omega

private lemma symData_rem_sum_le (w l n1 n2 n3 gsum n4 asum : ℕ) :
    (90 + 180 * l) + 18 + 72 + (60 + 350 * l) + (160 + 370 * n1) +
      (160 + (100 * w + 700 * l + 800) * n2) +
      (160 + (100 * w + 700) * n3 + (100 * w + 700 * l + 1200) * gsum) +
      (160 + (100 * w + 1500 * l + 1500) * n4 + (100 * w + 700 * l + 700) * asum) ≤
    900 + (100 * w + 1500 * l + 1500) * (1 + n1 + n2 + n3 + gsum + n4 + asum) := by
  set A := 100 * w + 1500 * l + 1500
  have hn1 : 370 * n1 ≤ A * n1 := Nat.mul_le_mul_right n1 (by dsimp [A]; omega)
  have hn2 : (100 * w + 700 * l + 800) * n2 ≤ A * n2 :=
    Nat.mul_le_mul_right n2 (by dsimp [A]; omega)
  have hn3 : (100 * w + 700) * n3 ≤ A * n3 :=
    Nat.mul_le_mul_right n3 (by dsimp [A]; omega)
  have hgs : (100 * w + 700 * l + 1200) * gsum ≤ A * gsum :=
    Nat.mul_le_mul_right gsum (by dsimp [A]; omega)
  have hn4 : (100 * w + 1500 * l + 1500) * n4 ≤ A * n4 := le_rfl
  have has : (100 * w + 700 * l + 700) * asum ≤ A * asum :=
    Nat.mul_le_mul_right asum (by dsimp [A]; omega)
  have h1 : 90 + 180 * l + 18 + 72 + (60 + 350 * l) + 160 + 160 + 160 + 160 ≤
      900 + A * 1 := by dsimp [A]; omega
  rw [show 900 + A * (1 + n1 + n2 + n3 + gsum + n4 + asum) =
      900 + A * 1 + A * n1 + A * n2 + A * n3 + A * gsum + A * n4 + A * asum by ring]
  omega

private lemma evalMemStmt_mEmitSymData_tail {w R A u : ℕ} {Dc : ℕ → ℕ}
    (r : SymEmitRegs) (hDisj : r.allSlots.Nodup) (hw : 4 ≤ w)
    (wm5 om : ℕ → ℕ)
    (l nLib lib0 : ℕ) (nG gs0 : Fin nLib → ℕ)
    (gs : (i : Fin nLib) → Fin (nG i) → ℕ × ℕ × Bool × Bool × Bool × Bool)
    (nOps ops0 : ℕ) (ops : Fin nOps → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (args : (i : Fin nOps) → Fin (ops i).2.2.2.2.2.1 → ℕ × ℕ)
    (ptr0 pref5 lenTail : ℕ)
    (hl_w : l < w)
    (h5_lib : wm5 r.slibStart = lib0) (h5_lc : wm5 r.slibCount = nLib)
    (h5_ops : wm5 r.sopsStart = ops0) (h5_oc : wm5 r.sopsCount = nOps)
    (h5_l : wm5 r.clen = l) (h5_1 : wm5 r.c1 = 1) (h5_2 : wm5 r.c2 = 2)
    (h5_6 : wm5 r.c6 = 6) (h5_7 : wm5 r.c7 = 7)
    (hp5 : wm5 r.sPtr = ptr0 + pref5)
    (hlib_w : lib0 + 2 * nLib < 2 ^ w) (hgs_w : ∀ i : Fin nLib, gs0 i + 6 * nG i < 2 ^ w)
    (hgs_in_w : ∀ (i : Fin nLib) (j : Fin (nG i)), (gs i j).1 < 2 ^ w ∧ (gs i j).2.1 < 2 ^ w)
    (hops_w : ops0 + 7 * nOps < 2 ^ w)
    (hargs_w : ∀ i : Fin nOps, (ops i).2.2.2.2.2.2 + 2 * (ops i).2.2.2.2.2.1 < 2 ^ w)
    (hfields_w : ∀ i : Fin nOps,
      (ops i).2.1 < 2 ^ w ∧ (ops i).2.2.2.1 < 2 ^ w ∧
      (if (ops i).1 = 0 then (ops i).2.2.1 < 2
        else (ops i).2.2.1 < 2 ^ w ∧ (ops i).2.2.2.2.1 < 2 ^ w) ∧
      ∀ j : Fin (ops i).2.2.2.2.2.1, (args i j).1 < 2 ^ w ∧ (args i j).2 < 2 ^ w)
    (h5_lib_m : ∀ i : Fin nLib, wm5 (lib0 + 2 * i.val) = nG i ∧ wm5 (lib0 + 2 * i.val + 1) = gs0 i)
    (h5_gs_m : ∀ (i : Fin nLib) (j : Fin (nG i)),
      wm5 (gs0 i + 6 * j.val) = (gs i j).1 ∧ wm5 (gs0 i + 6 * j.val + 1) = (gs i j).2.1 ∧
      wm5 (gs0 i + 6 * j.val + 2) = (if (gs i j).2.2.1 then 1 else 0) ∧
      wm5 (gs0 i + 6 * j.val + 3) = (if (gs i j).2.2.2.1 then 1 else 0) ∧
      wm5 (gs0 i + 6 * j.val + 4) = (if (gs i j).2.2.2.2.1 then 1 else 0) ∧
      wm5 (gs0 i + 6 * j.val + 5) = (if (gs i j).2.2.2.2.2 then 1 else 0))
    (h5_ops_m : ∀ i : Fin nOps,
      wm5 (ops0 + 7 * i.val) = (ops i).1 ∧ wm5 (ops0 + 7 * i.val + 1) = (ops i).2.1 ∧
      wm5 (ops0 + 7 * i.val + 2) = (ops i).2.2.1 ∧ wm5 (ops0 + 7 * i.val + 3) = (ops i).2.2.2.1 ∧
      wm5 (ops0 + 7 * i.val + 4) = (ops i).2.2.2.2.1 ∧
      wm5 (ops0 + 7 * i.val + 5) = (ops i).2.2.2.2.2.1 ∧
      wm5 (ops0 + 7 * i.val + 6) = (ops i).2.2.2.2.2.2)
    (h5_args_m : ∀ (i : Fin nOps) (j : Fin (ops i).2.2.2.2.2.1),
      wm5 ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
      wm5 ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2)
    (hslots_lt : ∀ x ∈ r.allSlots, x < ptr0)
    (hlib_disj : ∀ k < 2 * nLib, lib0 + k ∉ r.allSlots ∧
      ¬ (ptr0 ≤ lib0 + k ∧ lib0 + k < ptr0 + (pref5 + lenTail)))
    (hgs_disj : ∀ (i : Fin nLib) (k : ℕ), k < 6 * nG i → gs0 i + k ∉ r.allSlots ∧
      ¬ (ptr0 ≤ gs0 i + k ∧ gs0 i + k < ptr0 + (pref5 + lenTail)))
    (hops_disj : ∀ k < 7 * nOps, ops0 + k ∉ r.allSlots ∧
      ¬ (ptr0 ≤ ops0 + k ∧ ops0 + k < ptr0 + (pref5 + lenTail)))
    (hargs_disj : ∀ (i : Fin nOps) (k : ℕ), k < 2 * (ops i).2.2.2.2.2.1 →
      (ops i).2.2.2.2.2.2 + k ∉ r.allSlots ∧
      ¬ (ptr0 ≤ (ops i).2.2.2.2.2.2 + k ∧ (ops i).2.2.2.2.2.2 + k < ptr0 + (pref5 + lenTail)))
    (hlenTail_eq : lenTail = (2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5) + 1) +
      ((∑ i : Fin nOps, ((if (ops i).1 = 0 then 2 * l + 4 else 4 * l + 3) +
        (ops i).2.2.2.2.2.1 * (2 * l + 1))) + 1))
    (hp_w : ptr0 + (pref5 + lenTail) < 2 ^ w)
    (rem5 : ℕ)
    (hrem5 : (160 + (100 * w + 700) * nLib + (100 * w + 700 * l + 1200) * ∑ i : Fin nLib, nG i) +
      (160 + (100 * w + 1500 * l + 1500) * nOps +
        (100 * w + 700 * l + 700) * ∑ i : Fin nOps, (ops i).2.2.2.2.2.1) ≤ rem5) :
    ∃ wm7 rem7,
      evalMemStmt w R A u Dc
        (mSeqList
          [ mEmitLib r.sPtr r.slibStart r.slibCount r.clen r.c1 r.c2 r.c6 r.sIdx r.sGIdx r.sRec
              r.sF1 r.sF2 r.sF3 r.sF4 r.sNumA r.sAStart r.sInnerIdx r.sTmp1 r.sTmp2,
            mEmitSymOps r.sPtr r.sopsStart r.sopsCount r.clen r.c1 r.c2 r.c7 r.sIdx r.sRec r.sTag
              r.sF1 r.sF2 r.sF3 r.sF4 r.sNumA r.sAStart r.sAIdx r.sARec r.sOff r.sStr
              r.sInnerIdx r.sTmp1 r.sTmp2 ])
        wm5 om rem5 = some (wm7, om, rem7) ∧
      rem5 - ((160 + (100 * w + 700) * nLib +
          (100 * w + 700 * l + 1200) * ∑ i : Fin nLib, nG i) +
        (160 + (100 * w + 1500 * l + 1500) * nOps +
          (100 * w + 700 * l + 700) * ∑ i : Fin nOps, (ops i).2.2.2.2.2.1)) ≤ rem7 ∧
      MemBufExt r.sPtr r.dataScratch
        (((List.finRange nLib).flatMap (fun i => memLibCktBits l (nG i) (gs i)) ++ [false]) ++
         ((List.finRange nOps).flatMap (fun i =>
            memSymOpBits l (ops i).1 (ops i).2.1 (ops i).2.2.1 (ops i).2.2.2.1
              (ops i).2.2.2.2.1 (ops i).2.2.2.2.2.1 (args i)) ++ [false]))
        wm5 wm7 := by
  have hInj : Function.Injective r.allSlots.get := List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 50, i ≠ j → r.allSlots.get i ≠ r.allSlots.get j :=
    fun i j hij => hInj.ne hij
  have hne_0_27 : r.c1 ≠ r.sPtr := hne_s ⟨0, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_1_27 : r.c2 ≠ r.sPtr := hne_s ⟨1, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_4_27 : r.c7 ≠ r.sPtr := hne_s ⟨4, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_10_27 : r.clen ≠ r.sPtr := hne_s ⟨10, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_25_27 : r.sopsStart ≠ r.sPtr := hne_s ⟨25, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_26_27 : r.sopsCount ≠ r.sPtr := hne_s ⟨26, by decide⟩ ⟨27, by decide⟩ (by decide)
  let libLen := 2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5) + 1
  have hD_lib : [r.sPtr, r.slibStart, r.slibCount, r.clen, r.c1, r.c2, r.c6, r.sIdx, r.sGIdx,
      r.sRec, r.sF1, r.sF2, r.sF3, r.sF4, r.sNumA, r.sAStart, r.sInnerIdx, r.sTmp1,
      r.sTmp2].Nodup :=
    nodup_get_fin hDisj 50 rfl
      [27, 23, 24, 10, 0, 1, 3, 32, 33, 34, 36, 37, 38, 39, 40, 41, 46, 47, 48] (by decide)
  have hstep6 := evalMemStmt_mEmitLib (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r.sPtr r.slibStart r.slibCount r.clen r.c1 r.c2 r.c6 r.sIdx r.sGIdx r.sRec
    r.sF1 r.sF2 r.sF3 r.sF4 r.sNumA r.sAStart r.sInnerIdx r.sTmp1 r.sTmp2 hD_lib hw wm5 om
    lib0 nLib l nG gs0 gs hl_w h5_lib h5_lc h5_l h5_1 h5_2 h5_6 hlib_w hgs_w hgs_in_w
    h5_lib_m h5_gs_m
    (fun y hy => by
      rw [hp5]
      have := hslots_lt y (mem_allSlots_of_mem_map r
        [27, 23, 24, 10, 0, 1, 3, 32, 33, 34, 36, 37, 38, 39, 40, 41, 46, 47, 48] hy)
      omega)
    (fun k hk => by
      have hd := hlib_disj k hk
      refine ⟨fun h => hd.1 (mem_allSlots_of_mem_map r
        [27, 23, 24, 10, 0, 1, 3, 32, 33, 34, 36, 37, 38, 39, 40, 41, 46, 47, 48] h),
        fun ⟨h1_, h2_⟩ => hd.2 ⟨by omega, ?_⟩⟩
      rw [hp5] at h2_; rw [hlenTail_eq]; omega)
    (fun i k hk => by
      have hd := hgs_disj i k hk
      refine ⟨fun h => hd.1 (mem_allSlots_of_mem_map r
        [27, 23, 24, 10, 0, 1, 3, 32, 33, 34, 36, 37, 38, 39, 40, 41, 46, 47, 48] h),
        fun ⟨h1_, h2_⟩ => hd.2 ⟨by omega, ?_⟩⟩
      rw [hp5] at h2_; rw [hlenTail_eq]; omega)
    (by rw [hp5]; rw [hlenTail_eq] at hp_w; omega) rem5 (by omega)
  rcases hstep6 with ⟨wm6, rem6, hev6, hrem6, hExt6⟩
  have h6_len : ((List.finRange nLib).flatMap (fun i => memLibCktBits l (nG i) (gs i)) ++
      [false]).length = libLen := by
    dsimp only [libLen]
    rw [List.length_append, List.length_singleton, List.length_flatMap]
    simp_rw [memLibCktBits_length]
    rw [← Fin.sum_univ_def]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      ← Finset.sum_mul]
    ring
  have hp6 : wm6 r.sPtr = ptr0 + (pref5 + libLen) := by rw [hExt6.1, hp5, h6_len]; ring
  have h6_pres : ∀ s ∈ r.allSlots, s ≠ r.sPtr → s ∉ r.dataScratch → wm6 s = wm5 s :=
    fun s hs hnp hnsc => hExt6.2.2 s hnp
      (fun h => hnsc (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [SymEmitRegs.dataScratch]))
      (by rw [hp5]; have := hslots_lt s hs; omega)
  have h6_ops : ∀ i : Fin nOps,
      wm6 (ops0 + 7 * i.val) = (ops i).1 ∧ wm6 (ops0 + 7 * i.val + 1) = (ops i).2.1 ∧
      wm6 (ops0 + 7 * i.val + 2) = (ops i).2.2.1 ∧ wm6 (ops0 + 7 * i.val + 3) = (ops i).2.2.2.1 ∧
      wm6 (ops0 + 7 * i.val + 4) = (ops i).2.2.2.2.1 ∧
      wm6 (ops0 + 7 * i.val + 5) = (ops i).2.2.2.2.2.1 ∧
      wm6 (ops0 + 7 * i.val + 6) = (ops i).2.2.2.2.2.2 := fun i => by
    have hm := h5_ops_m i
    have hd : ∀ d, d < 7 → wm6 (ops0 + 7 * i.val + d) = wm5 (ops0 + 7 * i.val + d) :=
      fun d hdt => by
        have hd0 := hops_disj (7 * i.val + d) (by omega)
        rw [show ops0 + 7 * i.val + d = ops0 + (7 * i.val + d) by omega]
        exact hExt6.2.2 _ (fun h => hd0.1 (by simp [h, SymEmitRegs.allSlots]))
          (fun h => hd0.1 (mem_allSlots_of_mem_map r
            [32, 33, 34, 36, 37, 38, 39, 40, 41, 46, 47, 48] h))
          (fun ⟨h1_, h2_⟩ => hd0.2 ⟨by rw [hp5] at h1_; omega,
            by rw [hp5, h6_len] at h2_; rw [hlenTail_eq]; dsimp only [libLen] at h2_; omega⟩)
    have h0 := hd 0 (by decide); rw [Nat.add_zero] at h0
    exact ⟨by rw [h0, hm.1], by rw [hd 1 (by decide), hm.2.1],
      by rw [hd 2 (by decide), hm.2.2.1], by rw [hd 3 (by decide), hm.2.2.2.1],
      by rw [hd 4 (by decide), hm.2.2.2.2.1], by rw [hd 5 (by decide), hm.2.2.2.2.2.1],
      by rw [hd 6 (by decide), hm.2.2.2.2.2.2]⟩
  have h6_args : ∀ (i : Fin nOps) (j : Fin (ops i).2.2.2.2.2.1),
      wm6 ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
      wm6 ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2 := fun i j => by
    have hm := h5_args_m i j
    have hd0 := hargs_disj i (2 * j.val) (by omega)
    have hd1 := hargs_disj i (2 * j.val + 1) (by omega)
    refine ⟨?_, ?_⟩
    · rw [hExt6.2.2 _ (fun h => hd0.1 (by simp [h, SymEmitRegs.allSlots]))
        (fun h => hd0.1 (mem_allSlots_of_mem_map r
          [32, 33, 34, 36, 37, 38, 39, 40, 41, 46, 47, 48] h))
        (fun ⟨h1_, h2_⟩ => hd0.2 ⟨by rw [hp5] at h1_; omega,
          by rw [hp5, h6_len] at h2_; rw [hlenTail_eq]; dsimp only [libLen] at h2_; omega⟩), hm.1]
    · have hp1 : wm6 ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) =
          wm5 ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) := by
        rw [show (ops i).2.2.2.2.2.2 + 2 * j.val + 1 = (ops i).2.2.2.2.2.2 + (2 * j.val + 1) by
          omega]
        exact hExt6.2.2 _ (fun h => hd1.1 (by simp [h, SymEmitRegs.allSlots]))
          (fun h => hd1.1 (mem_allSlots_of_mem_map r
            [32, 33, 34, 36, 37, 38, 39, 40, 41, 46, 47, 48] h))
          (fun ⟨h1_, h2_⟩ => hd1.2 ⟨by rw [hp5] at h1_; omega,
            by rw [hp5, h6_len] at h2_; rw [hlenTail_eq]; dsimp only [libLen] at h2_; omega⟩)
      rw [hp1, hm.2]
  have hD_ops : [r.sPtr, r.sopsStart, r.sopsCount, r.clen, r.c1, r.c2, r.c7, r.sIdx, r.sRec,
      r.sTag, r.sF1, r.sF2, r.sF3, r.sF4, r.sNumA, r.sAStart, r.sAIdx, r.sARec, r.sOff, r.sStr,
      r.sInnerIdx, r.sTmp1, r.sTmp2].Nodup :=
    nodup_get_fin hDisj 50 rfl
      [27, 25, 26, 10, 0, 1, 4, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]
      (by decide)
  have hstep7 := evalMemStmt_mEmitSymOps (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r.sPtr r.sopsStart r.sopsCount r.clen r.c1 r.c2 r.c7 r.sIdx r.sRec r.sTag r.sF1 r.sF2 r.sF3
    r.sF4 r.sNumA r.sAStart r.sAIdx r.sARec r.sOff r.sStr r.sInnerIdx r.sTmp1 r.sTmp2 hD_ops hw
    wm6 om ops0 nOps l ops args hl_w
    (by rw [h6_pres r.sopsStart (by simp [SymEmitRegs.allSlots]) hne_25_27
      (allSlots_get_not_mem_dataScratch r hDisj 25 (by decide)), h5_ops])
    (by rw [h6_pres r.sopsCount (by simp [SymEmitRegs.allSlots]) hne_26_27
      (allSlots_get_not_mem_dataScratch r hDisj 26 (by decide)), h5_oc])
    (by rw [h6_pres r.clen (by simp [SymEmitRegs.allSlots]) hne_10_27
      (allSlots_get_not_mem_dataScratch r hDisj 10 (by decide)), h5_l])
    (by rw [h6_pres r.c1 (by simp [SymEmitRegs.allSlots]) hne_0_27
      (allSlots_get_not_mem_dataScratch r hDisj 0 (by decide)), h5_1])
    (by rw [h6_pres r.c2 (by simp [SymEmitRegs.allSlots]) hne_1_27
      (allSlots_get_not_mem_dataScratch r hDisj 1 (by decide)), h5_2])
    (by rw [h6_pres r.c7 (by simp [SymEmitRegs.allSlots]) hne_4_27
      (allSlots_get_not_mem_dataScratch r hDisj 4 (by decide)), h5_7])
    hops_w hargs_w hfields_w h6_ops h6_args
    (fun y hy => by
      rw [hp6]
      have := hslots_lt y (mem_allSlots_of_mem_map r
        [27, 25, 26, 10, 0, 1, 4, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]
        hy)
      omega)
    (fun k hk => by
      have hd := hops_disj k hk
      refine ⟨fun h => hd.1 (mem_allSlots_of_mem_map r
        [27, 25, 26, 10, 0, 1, 4, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]
        h),
        fun ⟨h1_, h2_⟩ => hd.2 ⟨by omega, ?_⟩⟩
      rw [hp6] at h2_; rw [hlenTail_eq]; dsimp only [libLen] at h2_; omega)
    (fun i k hk => by
      have hd := hargs_disj i k hk
      refine ⟨fun h => hd.1 (mem_allSlots_of_mem_map r
        [27, 25, 26, 10, 0, 1, 4, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]
        h),
        fun ⟨h1_, h2_⟩ => hd.2 ⟨by omega, ?_⟩⟩
      rw [hp6] at h2_; rw [hlenTail_eq]; dsimp only [libLen] at h2_; omega)
    (by rw [hp6]; rw [hlenTail_eq] at hp_w; dsimp only [libLen]; omega)
    rem6 (by omega)
  rcases hstep7 with ⟨wm7, rem7, hev7, hrem7, hExt7⟩
  have hExt67 := memBufExt_trans (sc := r.dataScratch) hExt6 hExt7
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [SymEmitRegs.dataScratch])
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> simp [SymEmitRegs.dataScratch])
    (fun y hy => by
      rw [hp5]
      have := hslots_lt y (mem_allSlots_of_mem_dataScratch r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> simp [SymEmitRegs.dataScratch]))
      omega)
    (by rw [hp5]; have := hslots_lt r.sPtr (by simp [SymEmitRegs.allSlots]); omega)
  refine ⟨wm7, rem7, ?_, by omega, hExt67⟩
  dsimp only [mSeqList]; rw [evalMemStmt_seq_of_eq hev6 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev6)]
  exact hev7

lemma evalMemStmt_mEmitSymData {w R A u : ℕ} {Dc : ℕ → ℕ}
    (r : SymEmitRegs) (hDisj : r.allSlots.Nodup) (hw : 4 ≤ w)
    (wm om : ℕ → ℕ)
    (l numHid numIn x0 nNodes ts0 nLib lib0 : ℕ) (nG gs0 : Fin nLib → ℕ)
    (gs : (i : Fin nLib) → Fin (nG i) → ℕ × ℕ × Bool × Bool × Bool × Bool)
    (nOps ops0 : ℕ) (ops : Fin nOps → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (args : (i : Fin nOps) → Fin (ops i).2.2.2.2.2.1 → ℕ × ℕ)
    (xIn : Fin numIn → Bool) (nodes : Fin nNodes → ℕ × ℕ × ℕ)
    (hl_w : l < w) (hnh_w : numHid < 2 ^ w)
    (hS_c1 : wm r.c1 = 1) (hS_c2 : wm r.c2 = 2) (hS_c3 : wm r.c3 = 3)
    (hS_c6 : wm r.c6 = 6) (hS_c7 : wm r.c7 = 7) (hS_clen : wm r.clen = l)
    (hS_nh : wm r.sNumHid = numHid) (hS_x0 : wm r.sxInStart = x0) (hS_ni : wm r.snumIn = numIn)
    (hS_ts : wm r.strieStart = ts0) (hS_nc : wm r.strieCount = nNodes)
    (hS_lib : wm r.slibStart = lib0) (hS_lc : wm r.slibCount = nLib)
    (hS_ops : wm r.sopsStart = ops0) (hS_oc : wm r.sopsCount = nOps)
    (hx_w : x0 + numIn < 2 ^ w) (hts_w : ts0 + 3 * nNodes < 2 ^ w)
    (hnodes_w : ∀ i : Fin nNodes, (nodes i).2.1 < 2 ^ w ∧ (nodes i).2.2 < 2 ^ w)
    (hlib_w : lib0 + 2 * nLib < 2 ^ w) (hgs_w : ∀ i : Fin nLib, gs0 i + 6 * nG i < 2 ^ w)
    (hgs_in_w : ∀ (i : Fin nLib) (j : Fin (nG i)), (gs i j).1 < 2 ^ w ∧ (gs i j).2.1 < 2 ^ w)
    (hops_w : ops0 + 7 * nOps < 2 ^ w)
    (hargs_w : ∀ i : Fin nOps, (ops i).2.2.2.2.2.2 + 2 * (ops i).2.2.2.2.2.1 < 2 ^ w)
    (hfields_w : ∀ i : Fin nOps,
      (ops i).2.1 < 2 ^ w ∧ (ops i).2.2.2.1 < 2 ^ w ∧
      (if (ops i).1 = 0 then (ops i).2.2.1 < 2
        else (ops i).2.2.1 < 2 ^ w ∧ (ops i).2.2.2.2.1 < 2 ^ w) ∧
      ∀ j : Fin (ops i).2.2.2.2.2.1, (args i j).1 < 2 ^ w ∧ (args i j).2 < 2 ^ w)
    (hx_bits : ∀ k, (hk : k < numIn) → wm (x0 + k) = if xIn ⟨k, hk⟩ then 1 else 0)
    (hnodes_mem : ∀ i : Fin nNodes,
      wm (ts0 + 3 * i.val) = (nodes i).1 ∧ wm (ts0 + 3 * i.val + 1) = (nodes i).2.1 ∧
      wm (ts0 + 3 * i.val + 2) = (nodes i).2.2)
    (hlib_mem : ∀ i : Fin nLib,
      wm (lib0 + 2 * i.val) = nG i ∧ wm (lib0 + 2 * i.val + 1) = gs0 i)
    (hgs_mem : ∀ (i : Fin nLib) (j : Fin (nG i)),
      wm (gs0 i + 6 * j.val) = (gs i j).1 ∧ wm (gs0 i + 6 * j.val + 1) = (gs i j).2.1 ∧
      wm (gs0 i + 6 * j.val + 2) = (if (gs i j).2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 3) = (if (gs i j).2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 4) = (if (gs i j).2.2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 5) = (if (gs i j).2.2.2.2.2 then 1 else 0))
    (hops_mem : ∀ i : Fin nOps,
      wm (ops0 + 7 * i.val) = (ops i).1 ∧ wm (ops0 + 7 * i.val + 1) = (ops i).2.1 ∧
      wm (ops0 + 7 * i.val + 2) = (ops i).2.2.1 ∧ wm (ops0 + 7 * i.val + 3) = (ops i).2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 4) = (ops i).2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 5) = (ops i).2.2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 6) = (ops i).2.2.2.2.2.2)
    (hargs_mem : ∀ (i : Fin nOps) (j : Fin (ops i).2.2.2.2.2.1),
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2)
    (hslots_lt : ∀ x ∈ r.allSlots, x < wm r.sPtr)
    (hx_disj : ∀ k < numIn, x0 + k ∉ r.allSlots ∧
      ¬ (wm r.sPtr ≤ x0 + k ∧ x0 + k < wm r.sPtr +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length))
    (hts_disj : ∀ k < 3 * nNodes, ts0 + k ∉ r.allSlots ∧
      ¬ (wm r.sPtr ≤ ts0 + k ∧ ts0 + k < wm r.sPtr +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length))
    (hlib_disj : ∀ k < 2 * nLib, lib0 + k ∉ r.allSlots ∧
      ¬ (wm r.sPtr ≤ lib0 + k ∧ lib0 + k < wm r.sPtr +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length))
    (hgs_disj : ∀ (i : Fin nLib) (k : ℕ), k < 6 * nG i → gs0 i + k ∉ r.allSlots ∧
      ¬ (wm r.sPtr ≤ gs0 i + k ∧ gs0 i + k < wm r.sPtr +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length))
    (hops_disj : ∀ k < 7 * nOps, ops0 + k ∉ r.allSlots ∧
      ¬ (wm r.sPtr ≤ ops0 + k ∧ ops0 + k < wm r.sPtr +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length))
    (hargs_disj : ∀ (i : Fin nOps) (k : ℕ), k < 2 * (ops i).2.2.2.2.2.1 →
      (ops i).2.2.2.2.2.2 + k ∉ r.allSlots ∧
      ¬ (wm r.sPtr ≤ (ops i).2.2.2.2.2.2 + k ∧ (ops i).2.2.2.2.2.2 + k < wm r.sPtr +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length))
    (hp_w : wm r.sPtr +
      (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length < 2 ^ w)
    (rem : ℕ)
    (hrem : 900 + (100 * w + 1500 * l + 1500) * (1 + numIn + nNodes + nLib +
      (∑ i : Fin nLib, nG i) + nOps + (∑ i : Fin nOps, (ops i).2.2.2.2.2.1)) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mEmitSymData r) wm om rem = some (wm', om, rem') ∧
      rem - (900 + (100 * w + 1500 * l + 1500) * (1 + numIn + nNodes + nLib +
        (∑ i : Fin nLib, nG i) + nOps + (∑ i : Fin nOps, (ops i).2.2.2.2.2.1))) ≤ rem' ∧
      MemBufExt r.sPtr r.dataScratch
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args) wm wm' := by
  have hInj : Function.Injective r.allSlots.get := List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 50, i ≠ j → r.allSlots.get i ≠ r.allSlots.get j :=
    fun i j hij => hInj.ne hij
  have hne_0_27 : r.c1 ≠ r.sPtr := hne_s ⟨0, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_0_47 : r.c1 ≠ r.sTmp1 := hne_s ⟨0, by decide⟩ ⟨47, by decide⟩ (by decide)
  have hne_1_27 : r.c2 ≠ r.sPtr := hne_s ⟨1, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_2_27 : r.c3 ≠ r.sPtr := hne_s ⟨2, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_3_27 : r.c6 ≠ r.sPtr := hne_s ⟨3, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_4_27 : r.c7 ≠ r.sPtr := hne_s ⟨4, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_10_27 : r.clen ≠ r.sPtr := hne_s ⟨10, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_18_27 : r.sNumHid ≠ r.sPtr := hne_s ⟨18, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_19_27 : r.sxInStart ≠ r.sPtr := hne_s ⟨19, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_20_27 : r.snumIn ≠ r.sPtr := hne_s ⟨20, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_21_27 : r.strieStart ≠ r.sPtr := hne_s ⟨21, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_22_27 : r.strieCount ≠ r.sPtr := hne_s ⟨22, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_23_27 : r.slibStart ≠ r.sPtr := hne_s ⟨23, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_24_27 : r.slibCount ≠ r.sPtr := hne_s ⟨24, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_25_27 : r.sopsStart ≠ r.sPtr := hne_s ⟨25, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_26_27 : r.sopsCount ≠ r.sPtr := hne_s ⟨26, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_27_0 : r.sPtr ≠ r.c1 := hne_s ⟨27, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_27_47 : r.sPtr ≠ r.sTmp1 := hne_s ⟨27, by decide⟩ ⟨47, by decide⟩ (by decide)
  have hlen_full := memSymData_length l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args
  set dataLen :=
    (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length
  have hdataLen_eq : dataLen =
      (l + 1) + l + (2 * numIn + 1) + (nNodes * (2 * l + 2) + 1) +
        (2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5) + 1) +
        ((∑ i : Fin nOps, ((if (ops i).1 = 0 then 2 * l + 4 else 4 * l + 3) +
          (ops i).2.2.2.2.2.1 * (2 * l + 1))) + 1) := hlen_full
  have hl_le_d : l ≤ dataLen := by omega
  have hl1_le_d : l + 1 ≤ dataLen := by omega
  have hl1l_le_d : l + 1 + l ≤ dataLen := by omega
  have hrem_split_all :
      (90 + 180 * l) + 18 + 72 + (60 + 350 * l) + (160 + 370 * numIn) +
        (160 + (100 * w + 700 * l + 800) * nNodes) +
        (160 + (100 * w + 700) * nLib + (100 * w + 700 * l + 1200) * ∑ i : Fin nLib, nG i) +
        (160 + (100 * w + 1500 * l + 1500) * nOps +
          (100 * w + 700 * l + 700) * ∑ i : Fin nOps, (ops i).2.2.2.2.2.1) ≤ rem :=
    le_trans (symData_rem_sum_le w l numIn nNodes nLib _ nOps _) hrem
  let ptr0 := wm r.sPtr
  have hptr_lt : r.sPtr < ptr0 := hslots_lt r.sPtr (by simp [SymEmitRegs.allSlots])
  have hsc_lt : ∀ x ∈ r.dataScratch, x < ptr0 := fun x hx =>
    hslots_lt x (mem_allSlots_of_mem_dataScratch r hx)
  have hPres : ∀ {wmX : ℕ → ℕ} {bs : List Bool},
      MemBufExt r.sPtr r.dataScratch bs wm wmX → bs.length ≤ dataLen →
      (∀ s ∈ r.allSlots, s ≠ r.sPtr → s ∉ r.dataScratch → wmX s = wm s) ∧
      (∀ k, (hk : k < numIn) → wmX (x0 + k) = if xIn ⟨k, hk⟩ then 1 else 0) ∧
      (∀ i : Fin nNodes, wmX (ts0 + 3 * i.val) = (nodes i).1 ∧
        wmX (ts0 + 3 * i.val + 1) = (nodes i).2.1 ∧
        wmX (ts0 + 3 * i.val + 2) = (nodes i).2.2) ∧
      (∀ i : Fin nLib, wmX (lib0 + 2 * i.val) = nG i ∧ wmX (lib0 + 2 * i.val + 1) = gs0 i) ∧
      (∀ (i : Fin nLib) (j : Fin (nG i)),
        wmX (gs0 i + 6 * j.val) = (gs i j).1 ∧
        wmX (gs0 i + 6 * j.val + 1) = (gs i j).2.1 ∧
        wmX (gs0 i + 6 * j.val + 2) = (if (gs i j).2.2.1 then 1 else 0) ∧
        wmX (gs0 i + 6 * j.val + 3) = (if (gs i j).2.2.2.1 then 1 else 0) ∧
        wmX (gs0 i + 6 * j.val + 4) = (if (gs i j).2.2.2.2.1 then 1 else 0) ∧
        wmX (gs0 i + 6 * j.val + 5) = (if (gs i j).2.2.2.2.2 then 1 else 0)) ∧
      (∀ i : Fin nOps,
        wmX (ops0 + 7 * i.val) = (ops i).1 ∧ wmX (ops0 + 7 * i.val + 1) = (ops i).2.1 ∧
        wmX (ops0 + 7 * i.val + 2) = (ops i).2.2.1 ∧ wmX (ops0 + 7 * i.val + 3) = (ops i).2.2.2.1 ∧
        wmX (ops0 + 7 * i.val + 4) = (ops i).2.2.2.2.1 ∧
        wmX (ops0 + 7 * i.val + 5) = (ops i).2.2.2.2.2.1 ∧
        wmX (ops0 + 7 * i.val + 6) = (ops i).2.2.2.2.2.2) ∧
      (∀ (i : Fin nOps) (j : Fin (ops i).2.2.2.2.2.1),
        wmX ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
        wmX ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2) := by
    intro wmX bs hExt hbs
    refine ⟨fun s hs hnp hnsc => hExt.2.2 s hnp hnsc (by have := hslots_lt s hs; omega), ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · intro k hk
      have hkd := hx_disj k hk
      rw [hExt.2.2 _ (fun h => hkd.1 (by simp [h, SymEmitRegs.allSlots]))
        (fun h => hkd.1 (mem_allSlots_of_mem_dataScratch r h))
        (fun ⟨h1_, h2_⟩ => hkd.2 ⟨h1_, by omega⟩), hx_bits k hk]
    · intro i
      have hd0 := hts_disj (3 * i.val) (by omega)
      have hd1 := hts_disj (3 * i.val + 1) (by omega)
      have hd2 := hts_disj (3 * i.val + 2) (by omega)
      have hm := hnodes_mem i
      refine ⟨?_, ?_, ?_⟩
      · rw [hExt.2.2 _ (fun h => hd0.1 (by simp [h, SymEmitRegs.allSlots]))
          (fun h => hd0.1 (mem_allSlots_of_mem_dataScratch r h))
          (fun ⟨h1_, h2_⟩ => hd0.2 ⟨h1_, by omega⟩), hm.1]
      · have hp1 : wmX (ts0 + 3 * i.val + 1) = wm (ts0 + 3 * i.val + 1) := by
          rw [show ts0 + 3 * i.val + 1 = ts0 + (3 * i.val + 1) by omega]
          exact hExt.2.2 _ (fun h => hd1.1 (by simp [h, SymEmitRegs.allSlots]))
            (fun h => hd1.1 (mem_allSlots_of_mem_dataScratch r h))
            (fun ⟨h1_, h2_⟩ => hd1.2 ⟨h1_, by omega⟩)
        rw [hp1, hm.2.1]
      · have hp2 : wmX (ts0 + 3 * i.val + 2) = wm (ts0 + 3 * i.val + 2) := by
          rw [show ts0 + 3 * i.val + 2 = ts0 + (3 * i.val + 2) by omega]
          exact hExt.2.2 _ (fun h => hd2.1 (by simp [h, SymEmitRegs.allSlots]))
            (fun h => hd2.1 (mem_allSlots_of_mem_dataScratch r h))
            (fun ⟨h1_, h2_⟩ => hd2.2 ⟨h1_, by omega⟩)
        rw [hp2, hm.2.2]
    · intro i
      have hd0 := hlib_disj (2 * i.val) (by omega)
      have hd1 := hlib_disj (2 * i.val + 1) (by omega)
      have hm := hlib_mem i
      refine ⟨?_, ?_⟩
      · rw [hExt.2.2 _ (fun h => hd0.1 (by simp [h, SymEmitRegs.allSlots]))
          (fun h => hd0.1 (mem_allSlots_of_mem_dataScratch r h))
          (fun ⟨h1_, h2_⟩ => hd0.2 ⟨h1_, by omega⟩), hm.1]
      · have hp1 : wmX (lib0 + 2 * i.val + 1) = wm (lib0 + 2 * i.val + 1) := by
          rw [show lib0 + 2 * i.val + 1 = lib0 + (2 * i.val + 1) by omega]
          exact hExt.2.2 _ (fun h => hd1.1 (by simp [h, SymEmitRegs.allSlots]))
            (fun h => hd1.1 (mem_allSlots_of_mem_dataScratch r h))
            (fun ⟨h1_, h2_⟩ => hd1.2 ⟨h1_, by omega⟩)
        rw [hp1, hm.2]
    · intro i j
      have hm := hgs_mem i j
      have hd : ∀ d, d < 6 → wmX (gs0 i + 6 * j.val + d) = wm (gs0 i + 6 * j.val + d) :=
        fun d hd_lt => by
          have hd0 := hgs_disj i (6 * j.val + d) (by omega)
          rw [show gs0 i + 6 * j.val + d = gs0 i + (6 * j.val + d) by omega]
          exact hExt.2.2 _ (fun h => hd0.1 (by simp [h, SymEmitRegs.allSlots]))
            (fun h => hd0.1 (mem_allSlots_of_mem_dataScratch r h))
            (fun ⟨h1_, h2_⟩ => hd0.2 ⟨h1_, by omega⟩)
      have h0 := hd 0 (by decide); rw [Nat.add_zero] at h0
      exact ⟨by rw [h0, hm.1], by rw [hd 1 (by decide), hm.2.1],
        by rw [hd 2 (by decide), hm.2.2.1], by rw [hd 3 (by decide), hm.2.2.2.1],
        by rw [hd 4 (by decide), hm.2.2.2.2.1], by rw [hd 5 (by decide), hm.2.2.2.2.2]⟩
    · intro i
      have hm := hops_mem i
      have hd : ∀ d, d < 7 → wmX (ops0 + 7 * i.val + d) = wm (ops0 + 7 * i.val + d) :=
        fun d hd_lt => by
          have hd0 := hops_disj (7 * i.val + d) (by omega)
          rw [show ops0 + 7 * i.val + d = ops0 + (7 * i.val + d) by omega]
          exact hExt.2.2 _ (fun h => hd0.1 (by simp [h, SymEmitRegs.allSlots]))
            (fun h => hd0.1 (mem_allSlots_of_mem_dataScratch r h))
            (fun ⟨h1_, h2_⟩ => hd0.2 ⟨h1_, by omega⟩)
      have h0 := hd 0 (by decide); rw [Nat.add_zero] at h0
      exact ⟨by rw [h0, hm.1], by rw [hd 1 (by decide), hm.2.1],
        by rw [hd 2 (by decide), hm.2.2.1], by rw [hd 3 (by decide), hm.2.2.2.1],
        by rw [hd 4 (by decide), hm.2.2.2.2.1], by rw [hd 5 (by decide), hm.2.2.2.2.2.1],
        by rw [hd 6 (by decide), hm.2.2.2.2.2.2]⟩
    · intro i j
      have hd0 := hargs_disj i (2 * j.val) (by omega)
      have hd1 := hargs_disj i (2 * j.val + 1) (by omega)
      have hm := hargs_mem i j
      refine ⟨?_, ?_⟩
      · rw [hExt.2.2 _ (fun h => hd0.1 (by simp [h, SymEmitRegs.allSlots]))
          (fun h => hd0.1 (mem_allSlots_of_mem_dataScratch r h))
          (fun ⟨h1_, h2_⟩ => hd0.2 ⟨h1_, by omega⟩), hm.1]
      · have hp1 : wmX ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) =
            wm ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) := by
          rw [show (ops i).2.2.2.2.2.2 + 2 * j.val + 1 =
            (ops i).2.2.2.2.2.2 + (2 * j.val + 1) by omega]
          exact hExt.2.2 _ (fun h => hd1.1 (by simp [h, SymEmitRegs.allSlots]))
            (fun h => hd1.1 (mem_allSlots_of_mem_dataScratch r h))
            (fun ⟨h1_, h2_⟩ => hd1.2 ⟨h1_, by omega⟩)
        rw [hp1, hm.2]
  have hExt_step : ∀ {wmA wmB : ℕ → ℕ} {scA scB : List ℕ} {bA bB : List Bool},
      MemBufExt r.sPtr scA bA wm wmA → MemBufExt r.sPtr scB bB wmA wmB →
      (∀ x ∈ scA, x ∈ r.dataScratch) → (∀ x ∈ scB, x ∈ r.dataScratch) →
      MemBufExt r.sPtr r.dataScratch (bA ++ bB) wm wmB := fun h1 h2 hs1 hs2 =>
    memBufExt_trans h1 h2 hs1 hs2 (fun x hx => hsc_lt x (hs2 x hx)) hptr_lt
  have hD_rep : [r.sPtr, r.clen, r.c1, r.sIdx, r.sTmp1].Nodup :=
    nodup_get_fin hDisj 50 rfl [27, 10, 0, 32, 47] (by decide)
  have hstep1 := evalMemStmt_mEmitRepBit (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r.sPtr r.clen r.c1 r.sIdx r.sTmp1 hD_rep wm om l 1 (by decide) hS_clen hS_c1
    (fun x hx => hslots_lt x (mem_allSlots_of_mem_map r [27, 10, 0, 32, 47] hx))
    (by omega) (by omega) rem (by omega)
  rcases hstep1 with ⟨wm1, rem1, hev1, hrem1, hExt1⟩
  have hExt1' : MemBufExt r.sPtr r.dataScratch (List.replicate l true) wm wm1 := by
    refine ⟨hExt1.1, fun k hk => ?_, fun a ha hsc har => hExt1.2.2 a ha
      (fun h => hsc (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp [SymEmitRegs.dataScratch]))
      har⟩
    simpa using hExt1.2.1 k hk
  have hp1 : wm1 r.sPtr = ptr0 + l := by rw [hExt1'.1]; simp [ptr0]
  have hP1 := hPres hExt1' (by rw [List.length_replicate]; exact hl_le_d)
  have hev_z : evalMemStmt w R A u Dc (.setConst r.sTmp1 0) wm1 om rem1 =
      some (Function.update wm1 r.sTmp1 0, om, rem1 - 18) := by
    simp [evalMemStmt, show ¬ rem1 < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm1a := Function.update wm1 r.sTmp1 0
  have hExt1a : MemBufExt r.sPtr [r.sTmp1] [] wm1 wm1a :=
    ⟨by simp [wm1a, Function.update_of_ne (hne_27_47)],
      fun k hk => by simp at hk,
      fun a _ hsc _ => by
        simp only [List.mem_singleton] at hsc; dsimp only [wm1a]
        exact Function.update_of_ne hsc _ _⟩
  have h1a_1 : wm1a r.c1 = 1 := by
    dsimp only [wm1a]
    rw [Function.update_of_ne (hne_0_47),
      hP1.1 r.c1 (by simp [SymEmitRegs.allSlots]) (hne_0_27)
        (allSlots_get_not_mem_dataScratch r hDisj 0 (by decide)), hS_c1]
  have hstep2 := evalMemStmt_mEmitBit (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    (valSlot := r.sTmp1) (hne_27_0) (wm := wm1a) (om := om) false (by simp [wm1a]) h1a_1
    (by rw [hExt1a.1, hp1]; dsimp only [ptr0]; exact lt_of_lt_of_le hptr_lt (Nat.le_add_right _ _))
    (by have hc1_lt := hslots_lt r.c1 (by simp [SymEmitRegs.allSlots])
        rw [hExt1a.1, hp1]; dsimp only [ptr0]; simp only [List.length_nil, Nat.add_zero]; omega)
    (by have := hp_w; have := hl1_le_d
        rw [hExt1a.1, hp1]; dsimp only [ptr0] at *; simp only [List.length_nil, Nat.add_zero]
        omega)
    (rem1 - 18) (by omega)
  rcases hstep2 with ⟨wm2, rem2, hev2, hrem2, hExt2⟩
  have hrem2_ge : rem - (90 + 180 * l + 18 + 72) ≤ rem2 :=
    symData_sub_le (show rem - (90 + 180 * l + 18) ≤ rem1 - 18 by omega) hrem2
  have hExt12_raw := hExt_step (hExt_step hExt1' hExt1a (fun x hx => hx)
    (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; simp [SymEmitRegs.dataScratch]))
    hExt2 (fun x hx => hx) (fun x hx => by simp at hx)
  have hExt12 : MemBufExt r.sPtr r.dataScratch (List.replicate l true ++ [false]) wm wm2 := by
    simpa [List.append_assoc] using hExt12_raw
  have hP2 := hPres hExt12 (by
    rw [List.length_append, List.length_replicate, List.length_singleton]; exact hl1_le_d)
  have hp2 : wm2 r.sPtr = ptr0 + (l + 1) := by rw [hExt12.1]; simp [ptr0]
  have hD_be : [r.sPtr, r.sNumHid, r.clen, r.c1, r.sIdx, r.sTmp1, r.sTmp2].Nodup :=
    nodup_get_fin hDisj 50 rfl [27, 18, 10, 0, 32, 47, 48] (by decide)
  have hstep3 := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r.sPtr r.sNumHid r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2 hD_be (by omega) wm2 om numHid l
    hl_w hnh_w
    (by rw [hP2.1 r.sNumHid (by simp [SymEmitRegs.allSlots]) (hne_18_27)
      (allSlots_get_not_mem_dataScratch r hDisj 18 (by decide)), hS_nh])
    (by rw [hP2.1 r.clen (by simp [SymEmitRegs.allSlots]) (hne_10_27)
      (allSlots_get_not_mem_dataScratch r hDisj 10 (by decide)), hS_clen])
    (by rw [hP2.1 r.c1 (by simp [SymEmitRegs.allSlots]) (hne_0_27)
      (allSlots_get_not_mem_dataScratch r hDisj 0 (by decide)), hS_c1])
    (fun y hy => by
      rw [hp2]
      have := hslots_lt y (mem_allSlots_of_mem_map r [27, 18, 10, 0, 32, 47, 48] hy); omega)
    (by rw [hp2]; omega) rem2 (by omega)
  rcases hstep3 with ⟨wm3, rem3, hev3, hrem3, hExt3⟩
  have hrem3_ge := symData_sub_le hrem2_ge hrem3
  have hExt13 := hExt_step hExt12 hExt3 (fun x hx => hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [SymEmitRegs.dataScratch])
  have hP3 := hPres hExt13 (by
    simp only [List.length_append, List.length_replicate, List.length_singleton, List.length_ofFn]
    exact hl1l_le_d)
  have hp3 : wm3 r.sPtr = ptr0 + (l + 1 + l) := by rw [hExt13.1]; simp [ptr0]; ring
  have hD_xin : [r.sPtr, r.sxInStart, r.snumIn, r.c1, r.sIdx, r.sTmp1, r.sTmp2].Nodup :=
    nodup_get_fin hDisj 50 rfl [27, 19, 20, 0, 32, 47, 48] (by decide)
  have hstep4 := evalMemStmt_mEmitXIn (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r.sPtr r.sxInStart r.snumIn r.c1 r.sIdx r.sTmp1 r.sTmp2 hD_xin (by omega) wm3 om x0 numIn xIn
    (by rw [hP3.1 r.sxInStart (by simp [SymEmitRegs.allSlots]) (hne_19_27)
      (allSlots_get_not_mem_dataScratch r hDisj 19 (by decide)), hS_x0])
    (by rw [hP3.1 r.snumIn (by simp [SymEmitRegs.allSlots]) (hne_20_27)
      (allSlots_get_not_mem_dataScratch r hDisj 20 (by decide)), hS_ni])
    (by rw [hP3.1 r.c1 (by simp [SymEmitRegs.allSlots]) (hne_0_27)
      (allSlots_get_not_mem_dataScratch r hDisj 0 (by decide)), hS_c1])
    (fun k hk => by
      have hd := hx_disj k hk
      refine ⟨fun h => hd.1 (mem_allSlots_of_mem_map r [27, 19, 20, 0, 32, 47, 48] h),
        fun ⟨h1_, h2_⟩ => hd.2 ⟨by omega, ?_⟩⟩
      rw [hp3] at h2_; omega)
    hP3.2.1 hx_w
    (fun y hy => by
      rw [hp3]
      have := hslots_lt y (mem_allSlots_of_mem_map r [27, 19, 20, 0, 32, 47, 48] hy); omega)
    (by rw [hp3]; omega) rem3 (by omega)
  rcases hstep4 with ⟨wm4, rem4, hev4, hrem4, hExt4⟩
  have hrem4_ge := symData_sub_le hrem3_ge hrem4
  have hExt14 := hExt_step hExt13 hExt4 (fun x hx => hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [SymEmitRegs.dataScratch])
  have h14_len : (List.replicate l true ++ [false] ++
      (List.ofFn fun i : Fin l => numHid.testBit (l - 1 - i.val)) ++
      ((List.finRange numIn).flatMap (fun i => [true, xIn i]) ++ [false])).length =
      (l + 1) + l + (2 * numIn + 1) := by
    simp only [List.length_append, List.length_replicate, List.length_singleton, List.length_ofFn,
      List.length_flatMap]
    have hx_l : (List.map (fun i : Fin numIn => ([true, xIn i] : List Bool).length)
        (List.finRange numIn)).sum = 2 * numIn := by simp; ring
    omega
  have hP4 := hPres hExt14 (by rw [h14_len]; omega)
  have hp4 : wm4 r.sPtr = ptr0 + ((l + 1) + l + (2 * numIn + 1)) := by rw [hExt14.1, h14_len]
  have hD_tr : [r.sPtr, r.strieStart, r.strieCount, r.clen, r.c1, r.c3, r.sIdx, r.sRec,
      r.sTag, r.sF1, r.sF2, r.sInnerIdx, r.sTmp1, r.sTmp2].Nodup :=
    nodup_get_fin hDisj 50 rfl [27, 21, 22, 10, 0, 2, 32, 34, 35, 36, 37, 46, 47, 48] (by decide)
  have hstep5 := evalMemStmt_mEmitTrie (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r.sPtr r.strieStart r.strieCount r.clen r.c1 r.c3 r.sIdx r.sRec r.sTag r.sF1 r.sF2
    r.sInnerIdx r.sTmp1 r.sTmp2 hD_tr (by omega) wm4 om ts0 nNodes l nodes hl_w
    (by rw [hP4.1 r.strieStart (by simp [SymEmitRegs.allSlots]) (hne_21_27)
      (allSlots_get_not_mem_dataScratch r hDisj 21 (by decide)), hS_ts])
    (by rw [hP4.1 r.strieCount (by simp [SymEmitRegs.allSlots]) (hne_22_27)
      (allSlots_get_not_mem_dataScratch r hDisj 22 (by decide)), hS_nc])
    (by rw [hP4.1 r.clen (by simp [SymEmitRegs.allSlots]) (hne_10_27)
      (allSlots_get_not_mem_dataScratch r hDisj 10 (by decide)), hS_clen])
    (by rw [hP4.1 r.c1 (by simp [SymEmitRegs.allSlots]) (hne_0_27)
      (allSlots_get_not_mem_dataScratch r hDisj 0 (by decide)), hS_c1])
    (by rw [hP4.1 r.c3 (by simp [SymEmitRegs.allSlots]) (hne_2_27)
      (allSlots_get_not_mem_dataScratch r hDisj 2 (by decide)), hS_c3])
    hts_w hnodes_w hP4.2.2.1
    (fun y hy => by
      rw [hp4]
      have := hslots_lt y (mem_allSlots_of_mem_map r
        [27, 21, 22, 10, 0, 2, 32, 34, 35, 36, 37, 46, 47, 48] hy)
      omega)
    (fun k hk => by
      have hd := hts_disj k hk
      refine ⟨fun h => hd.1 (mem_allSlots_of_mem_map r
        [27, 21, 22, 10, 0, 2, 32, 34, 35, 36, 37, 46, 47, 48] h),
        fun ⟨h1_, h2_⟩ => hd.2 ⟨by omega, ?_⟩⟩
      rw [hp4] at h2_; omega)
    (by rw [hp4]; omega) rem4 (by omega)
  rcases hstep5 with ⟨wm5, rem5, hev5, hrem5, hExt5⟩
  have hrem5_ge := symData_sub_le hrem4_ge hrem5
  have hExt15 := hExt_step hExt14 hExt5 (fun x hx => hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [SymEmitRegs.dataScratch])
  have h15_len : ((List.replicate l true ++ [false] ++
      (List.ofFn fun i : Fin l => numHid.testBit (l - 1 - i.val)) ++
      ((List.finRange numIn).flatMap (fun i => [true, xIn i]) ++ [false])) ++
      ((List.finRange nNodes).flatMap (fun i =>
        memTrieNodeBits l (nodes i).1 (nodes i).2.1 (nodes i).2.2) ++ [false])).length =
      (l + 1) + l + (2 * numIn + 1) + (nNodes * (2 * l + 2) + 1) := by
    rw [List.length_append, h14_len]
    simp [List.length_flatMap, memTrieNodeBits_length]
  have hP5 := hPres hExt15 (by omega)
  have hp5 : wm5 r.sPtr = ptr0 + ((l + 1) + l + (2 * numIn + 1) + (nNodes * (2 * l + 2) + 1)) := by
    rw [hExt15.1, h15_len]
  have hTail := evalMemStmt_mEmitSymData_tail (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r hDisj hw wm5 om l nLib lib0 nG gs0 gs nOps ops0 ops args ptr0
    ((l + 1) + l + (2 * numIn + 1) + (nNodes * (2 * l + 2) + 1))
    ((2 * nLib + (∑ i : Fin nLib, nG i) * (2 * l + 5) + 1) +
      ((∑ i : Fin nOps, ((if (ops i).1 = 0 then 2 * l + 4 else 4 * l + 3) +
        (ops i).2.2.2.2.2.1 * (2 * l + 1))) + 1))
    hl_w
    (by rw [hP5.1 r.slibStart (by simp [SymEmitRegs.allSlots]) hne_23_27
      (allSlots_get_not_mem_dataScratch r hDisj 23 (by decide)), hS_lib])
    (by rw [hP5.1 r.slibCount (by simp [SymEmitRegs.allSlots]) hne_24_27
      (allSlots_get_not_mem_dataScratch r hDisj 24 (by decide)), hS_lc])
    (by rw [hP5.1 r.sopsStart (by simp [SymEmitRegs.allSlots]) hne_25_27
      (allSlots_get_not_mem_dataScratch r hDisj 25 (by decide)), hS_ops])
    (by rw [hP5.1 r.sopsCount (by simp [SymEmitRegs.allSlots]) hne_26_27
      (allSlots_get_not_mem_dataScratch r hDisj 26 (by decide)), hS_oc])
    (by rw [hP5.1 r.clen (by simp [SymEmitRegs.allSlots]) hne_10_27
      (allSlots_get_not_mem_dataScratch r hDisj 10 (by decide)), hS_clen])
    (by rw [hP5.1 r.c1 (by simp [SymEmitRegs.allSlots]) hne_0_27
      (allSlots_get_not_mem_dataScratch r hDisj 0 (by decide)), hS_c1])
    (by rw [hP5.1 r.c2 (by simp [SymEmitRegs.allSlots]) hne_1_27
      (allSlots_get_not_mem_dataScratch r hDisj 1 (by decide)), hS_c2])
    (by rw [hP5.1 r.c6 (by simp [SymEmitRegs.allSlots]) hne_3_27
      (allSlots_get_not_mem_dataScratch r hDisj 3 (by decide)), hS_c6])
    (by rw [hP5.1 r.c7 (by simp [SymEmitRegs.allSlots]) hne_4_27
      (allSlots_get_not_mem_dataScratch r hDisj 4 (by decide)), hS_c7])
    hp5 hlib_w hgs_w hgs_in_w hops_w hargs_w hfields_w
    hP5.2.2.2.1 hP5.2.2.2.2.1 hP5.2.2.2.2.2.1 hP5.2.2.2.2.2.2
    hslots_lt
    (fun k hk => by
      have hd := hlib_disj k hk
      refine ⟨hd.1, fun ⟨h1_, h2_⟩ => hd.2 ⟨h1_, ?_⟩⟩; rw [hlen_full]; omega)
    (fun i k hk => by
      have hd := hgs_disj i k hk
      refine ⟨hd.1, fun ⟨h1_, h2_⟩ => hd.2 ⟨h1_, ?_⟩⟩; rw [hlen_full]; omega)
    (fun k hk => by
      have hd := hops_disj k hk
      refine ⟨hd.1, fun ⟨h1_, h2_⟩ => hd.2 ⟨h1_, ?_⟩⟩; rw [hlen_full]; omega)
    (fun i k hk => by
      have hd := hargs_disj i k hk
      refine ⟨hd.1, fun ⟨h1_, h2_⟩ => hd.2 ⟨h1_, ?_⟩⟩; rw [hlen_full]; omega)
    rfl (by have := hp_w; rw [hlen_full] at this; dsimp only [ptr0]; omega) rem5 (by omega)
  rcases hTail with ⟨wm7, rem7, hev67, hrem67, hExt67⟩
  have hExt17 := hExt_step hExt15 hExt67 (fun x hx => hx) (fun x hx => hx)
  refine ⟨wm7, rem7, ?_, ?_, ?_⟩
  · dsimp only [mEmitSymData, mSeqList] at hev67 ⊢
    rw [evalMemStmt_seq_of_eq hev1 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev1),
      evalMemStmt_seq_of_eq hev_z (Nat.sub_le _ _)]
    dsimp only [mEmitBit, mSeqList] at hev2
    exact evalMemStmt_seq_assoc hev2 <| by
      rw [evalMemStmt_seq_of_eq hev3 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev3),
        evalMemStmt_seq_of_eq hev4 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev4),
        evalMemStmt_seq_of_eq hev5 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev5)]
      exact hev67
  · have h_step_sum := symData_rem_sum_le w l numIn nNodes nLib (∑ i : Fin nLib, nG i) nOps
      (∑ i : Fin nOps, (ops i).2.2.2.2.2.1)
    omega
  · simpa [memSymData, memBitsBE, List.append_assoc] using hExt17

/-- Full serialized `Q_k` job bitstring matching `List.ofFn (encodeSymTermProgForQk k p xIn)`. -/
def memSymProgBits (k l vSymTM numHid : ℕ) (tmTbl : List Bool) (data : List Bool) : List Bool :=
  memBitsBE l vSymTM ++ memBitsBE l data.length ++ memBitsBE l numHid ++
    tmTbl ++ data ++ List.replicate (k - (3 * l + tmTbl.length + data.length)) false

lemma memSymProgBits_length {k l vSymTM numHid : ℕ} {tmTbl data : List Bool}
    (htot : 3 * l + tmTbl.length + data.length ≤ k) :
    (memSymProgBits k l vSymTM numHid tmTbl data).length = k := by
  unfold memSymProgBits memBitsBE
  simp only [List.length_append, List.length_ofFn, List.length_replicate]
  omega

/-- Tight unpadded `SymbolicTermProg` `Q_k` job bitstring (without trailing zero padding). -/
def memSymProgBitsTight (l vSymTM numHid : ℕ) (tmTbl data : List Bool) : List Bool :=
  memBitsBE l vSymTM ++ memBitsBE l data.length ++ memBitsBE l numHid ++ tmTbl ++ data

lemma memSymProgBitsTight_length (l vSymTM numHid : ℕ) (tmTbl data : List Bool) :
    (memSymProgBitsTight l vSymTM numHid tmTbl data).length =
      3 * l + tmTbl.length + data.length := by
  unfold memSymProgBitsTight memBitsBE
  simp only [List.length_append, List.length_ofFn]
  omega

private lemma evalMemStmt_mWriteSymProgHdr {w R A u : ℕ} {Dc : ℕ → ℕ}
    (r : SymEmitRegs) (hDisj : r.allSlots.Nodup) (hw : 4 ≤ w)
    (wm8 om : ℕ → ℕ)
    (jb0 l vSymTM dataLen numHid tblDc0 : ℕ) (tmTbl : List Bool)
    (hl_w : l < w) (hv_w : vSymTM < 2 ^ w) (hdl_w : dataLen < 2 ^ w) (hnh_w : numHid < 2 ^ w)
    (h8_p : wm8 r.sPtr = jb0)
    (h8_v : wm8 r.cvSymTM = vSymTM) (h8_dl : wm8 r.sDLen = dataLen)
    (h8_nh : wm8 r.sNumHid = numHid) (h8_l : wm8 r.clen = l) (h8_1 : wm8 r.c1 = 1)
    (h8_tdc : wm8 r.ctblDc = tblDc0) (h8_tl : wm8 r.ctblLen = tmTbl.length)
    (hDc_fit : tblDc0 + tmTbl.length ≤ R * A) (hDc_w : tblDc0 + tmTbl.length < 2 ^ w)
    (hDc_bits : ∀ m, (hm : m < tmTbl.length) → Dc (tblDc0 + m) = if tmTbl[m]'hm then 1 else 0)
    (hslots_lt : ∀ x ∈ r.allSlots, x < jb0)
    (hhdr_w : jb0 + (3 * l + tmTbl.length) < 2 ^ w)
    (rem8 : ℕ) (hrem8 : 4 * (60 + 350 * l) + 260 * tmTbl.length ≤ rem8) :
    let hdr := memBitsBE l vSymTM ++ memBitsBE l dataLen ++ memBitsBE l numHid ++ tmTbl
    ∃ wm12 rem12,
      evalMemStmt w R A u Dc
        (mSeqList
          [ mEmitBitsBE r.sPtr r.cvSymTM r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
            mEmitBitsBE r.sPtr r.sDLen r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
            mEmitBitsBE r.sPtr r.sNumHid r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
            mCopyDescrSlice r.sPtr r.ctblDc r.ctblLen r.c1 r.sIdx r.sTmp1 r.sTmp2 ])
        wm8 om rem8 = some (wm12, om, rem12) ∧
      rem8 - ((60 + 350 * l) + (60 + 350 * l) + (60 + 350 * l) + (60 + 260 * tmTbl.length)) ≤
        rem12 ∧
      MemBufExt r.sPtr [r.sIdx, r.sTmp1, r.sTmp2] hdr wm8 wm12 := by
  intro hdr
  have hInj : Function.Injective r.allSlots.get := List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 50, i ≠ j → r.allSlots.get i ≠ r.allSlots.get j :=
    fun i j hij => hInj.ne hij
  have hne_0_27 : r.c1 ≠ r.sPtr := hne_s ⟨0, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_0_32 : r.c1 ≠ r.sIdx := hne_s ⟨0, by decide⟩ ⟨32, by decide⟩ (by decide)
  have hne_0_47 : r.c1 ≠ r.sTmp1 := hne_s ⟨0, by decide⟩ ⟨47, by decide⟩ (by decide)
  have hne_0_48 : r.c1 ≠ r.sTmp2 := hne_s ⟨0, by decide⟩ ⟨48, by decide⟩ (by decide)
  have hne_10_27 : r.clen ≠ r.sPtr := hne_s ⟨10, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_10_32 : r.clen ≠ r.sIdx := hne_s ⟨10, by decide⟩ ⟨32, by decide⟩ (by decide)
  have hne_10_47 : r.clen ≠ r.sTmp1 := hne_s ⟨10, by decide⟩ ⟨47, by decide⟩ (by decide)
  have hne_10_48 : r.clen ≠ r.sTmp2 := hne_s ⟨10, by decide⟩ ⟨48, by decide⟩ (by decide)
  have hne_12_27 : r.ctblDc ≠ r.sPtr := hne_s ⟨12, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_12_32 : r.ctblDc ≠ r.sIdx := hne_s ⟨12, by decide⟩ ⟨32, by decide⟩ (by decide)
  have hne_12_47 : r.ctblDc ≠ r.sTmp1 := hne_s ⟨12, by decide⟩ ⟨47, by decide⟩ (by decide)
  have hne_12_48 : r.ctblDc ≠ r.sTmp2 := hne_s ⟨12, by decide⟩ ⟨48, by decide⟩ (by decide)
  have hne_13_27 : r.ctblLen ≠ r.sPtr := hne_s ⟨13, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_13_32 : r.ctblLen ≠ r.sIdx := hne_s ⟨13, by decide⟩ ⟨32, by decide⟩ (by decide)
  have hne_13_47 : r.ctblLen ≠ r.sTmp1 := hne_s ⟨13, by decide⟩ ⟨47, by decide⟩ (by decide)
  have hne_13_48 : r.ctblLen ≠ r.sTmp2 := hne_s ⟨13, by decide⟩ ⟨48, by decide⟩ (by decide)
  have hne_18_27 : r.sNumHid ≠ r.sPtr := hne_s ⟨18, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_18_32 : r.sNumHid ≠ r.sIdx := hne_s ⟨18, by decide⟩ ⟨32, by decide⟩ (by decide)
  have hne_18_47 : r.sNumHid ≠ r.sTmp1 := hne_s ⟨18, by decide⟩ ⟨47, by decide⟩ (by decide)
  have hne_18_48 : r.sNumHid ≠ r.sTmp2 := hne_s ⟨18, by decide⟩ ⟨48, by decide⟩ (by decide)
  have hne_29_27 : r.sDLen ≠ r.sPtr := hne_s ⟨29, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_29_32 : r.sDLen ≠ r.sIdx := hne_s ⟨29, by decide⟩ ⟨32, by decide⟩ (by decide)
  have hne_29_47 : r.sDLen ≠ r.sTmp1 := hne_s ⟨29, by decide⟩ ⟨47, by decide⟩ (by decide)
  have hne_29_48 : r.sDLen ≠ r.sTmp2 := hne_s ⟨29, by decide⟩ ⟨48, by decide⟩ (by decide)
  have hD_v : [r.sPtr, r.cvSymTM, r.clen, r.c1, r.sIdx, r.sTmp1, r.sTmp2].Nodup :=
    nodup_get_fin hDisj 50 rfl [27, 8, 10, 0, 32, 47, 48] (by decide)
  have hD_dl : [r.sPtr, r.sDLen, r.clen, r.c1, r.sIdx, r.sTmp1, r.sTmp2].Nodup :=
    nodup_get_fin hDisj 50 rfl [27, 29, 10, 0, 32, 47, 48] (by decide)
  have hD_nh : [r.sPtr, r.sNumHid, r.clen, r.c1, r.sIdx, r.sTmp1, r.sTmp2].Nodup :=
    nodup_get_fin hDisj 50 rfl [27, 18, 10, 0, 32, 47, 48] (by decide)
  have hD_cp : [r.sPtr, r.ctblDc, r.ctblLen, r.c1, r.sIdx, r.sTmp1, r.sTmp2].Nodup :=
    nodup_get_fin hDisj 50 rfl [27, 12, 13, 0, 32, 47, 48] (by decide)
  have hh1 := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r.sPtr r.cvSymTM r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2 hD_v (by omega) wm8 om vSymTM l
    hl_w hv_w h8_v h8_l h8_1
    (fun y hy => by
      rw [h8_p]
      exact hslots_lt y (mem_allSlots_of_mem_map r [27, 8, 10, 0, 32, 47, 48] hy))
    (by rw [h8_p]; omega) rem8 (by omega)
  rcases hh1 with ⟨wm9, rem9, hev9, hrem9, hExt9⟩
  have h9_p : wm9 r.sPtr = jb0 + l := by rw [hExt9.1, h8_p]; simp
  have h9_pres : ∀ a, a ≠ r.sPtr → a ∉ [r.sIdx, r.sTmp1, r.sTmp2] → a < jb0 → wm9 a = wm8 a :=
    fun a ha hsc hlt => hExt9.2.2 a ha hsc (by rw [h8_p]; omega)
  have hh2 := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r.sPtr r.sDLen r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2 hD_dl (by omega) wm9 om dataLen l
    hl_w hdl_w
    (by rw [h9_pres _ hne_29_27 (by simp [hne_29_32, hne_29_47, hne_29_48])
      (hslots_lt _ (by simp [SymEmitRegs.allSlots])), h8_dl])
    (by rw [h9_pres _ hne_10_27 (by simp [hne_10_32, hne_10_47, hne_10_48])
      (hslots_lt _ (by simp [SymEmitRegs.allSlots])), h8_l])
    (by rw [h9_pres _ hne_0_27 (by simp [hne_0_32, hne_0_47, hne_0_48])
      (hslots_lt _ (by simp [SymEmitRegs.allSlots])), h8_1])
    (fun y hy => by
      rw [h9_p]
      have := hslots_lt y (mem_allSlots_of_mem_map r [27, 29, 10, 0, 32, 47, 48] hy); omega)
    (by rw [h9_p]; omega) rem9 (by omega)
  rcases hh2 with ⟨wm10, rem10, hev10, hrem10, hExt10⟩
  have h9_10 := memBufExt_trans hExt9 hExt10 (fun x hx => hx) (fun x hx => hx)
    (fun y hy => by
      rw [h8_p]
      exact hslots_lt y (mem_allSlots_of_mem_map r [32, 47, 48] hy))
    (by rw [h8_p]; exact hslots_lt r.sPtr (by simp [SymEmitRegs.allSlots]))
  have h10_p : wm10 r.sPtr = jb0 + 2 * l := by rw [hExt10.1, h9_p]; simp; ring
  have h10_pres : ∀ a, a ≠ r.sPtr → a ∉ [r.sIdx, r.sTmp1, r.sTmp2] → a < jb0 → wm10 a = wm8 a :=
    fun a ha hsc hlt => h9_10.2.2 a ha hsc (by rw [h8_p]; omega)
  have hh3 := evalMemStmt_mEmitBitsBE (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r.sPtr r.sNumHid r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2 hD_nh (by omega) wm10 om numHid l
    hl_w hnh_w
    (by rw [h10_pres _ hne_18_27 (by simp [hne_18_32, hne_18_47, hne_18_48])
      (hslots_lt _ (by simp [SymEmitRegs.allSlots])), h8_nh])
    (by rw [h10_pres _ hne_10_27 (by simp [hne_10_32, hne_10_47, hne_10_48])
      (hslots_lt _ (by simp [SymEmitRegs.allSlots])), h8_l])
    (by rw [h10_pres _ hne_0_27 (by simp [hne_0_32, hne_0_47, hne_0_48])
      (hslots_lt _ (by simp [SymEmitRegs.allSlots])), h8_1])
    (fun y hy => by
      rw [h10_p]
      have := hslots_lt y (mem_allSlots_of_mem_map r [27, 18, 10, 0, 32, 47, 48] hy); omega)
    (by rw [h10_p]; omega) rem10 (by omega)
  rcases hh3 with ⟨wm11, rem11, hev11, hrem11, hExt11⟩
  have h9_11 := memBufExt_trans h9_10 hExt11 (fun x hx => hx) (fun x hx => hx)
    (fun y hy => by
      rw [h8_p]
      exact hslots_lt y (mem_allSlots_of_mem_map r [32, 47, 48] hy))
    (by rw [h8_p]; exact hslots_lt r.sPtr (by simp [SymEmitRegs.allSlots]))
  have h11_p : wm11 r.sPtr = jb0 + 3 * l := by rw [hExt11.1, h10_p]; simp; ring
  have h11_pres : ∀ a, a ≠ r.sPtr → a ∉ [r.sIdx, r.sTmp1, r.sTmp2] → a < jb0 → wm11 a = wm8 a :=
    fun a ha hsc hlt => h9_11.2.2 a ha hsc (by rw [h8_p]; omega)
  have hh4 := evalMemStmt_mCopyDescrSlice (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r.sPtr r.ctblDc r.ctblLen r.c1 r.sIdx r.sTmp1 r.sTmp2 hD_cp (by omega) wm11 om tblDc0 tmTbl
    (by rw [h11_pres _ hne_12_27 (by simp [hne_12_32, hne_12_47, hne_12_48])
      (hslots_lt _ (by simp [SymEmitRegs.allSlots])), h8_tdc])
    (by rw [h11_pres _ hne_13_27 (by simp [hne_13_32, hne_13_47, hne_13_48])
      (hslots_lt _ (by simp [SymEmitRegs.allSlots])), h8_tl])
    (by rw [h11_pres _ hne_0_27 (by simp [hne_0_32, hne_0_47, hne_0_48])
      (hslots_lt _ (by simp [SymEmitRegs.allSlots])), h8_1])
    hDc_fit hDc_w hDc_bits
    (fun y hy => by
      rw [h11_p]
      have := hslots_lt y (mem_allSlots_of_mem_map r [27, 12, 13, 0, 32, 47, 48] hy); omega)
    (by rw [h11_p]; omega) rem11 (by omega)
  rcases hh4 with ⟨wm12, rem12, hev12, hrem12, hExt12⟩
  have hHdr := memBufExt_trans h9_11 hExt12 (fun x hx => hx) (fun x hx => hx)
    (fun y hy => by
      rw [h8_p]
      exact hslots_lt y (mem_allSlots_of_mem_map r [32, 47, 48] hy))
    (by rw [h8_p]; exact hslots_lt r.sPtr (by simp [SymEmitRegs.allSlots]))
  refine ⟨wm12, rem12, ?_, ?_, ?_⟩
  · dsimp only [mSeqList]
    rw [evalMemStmt_seq_of_eq hev9 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev9),
      evalMemStmt_seq_of_eq hev10 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev10),
      evalMemStmt_seq_of_eq hev11 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev11), hev12]
  · omega
  · simpa [hdr, memBitsBE, List.append_assoc] using hHdr

private lemma symProg_pres_regs (r : SymEmitRegs) (hDisj : r.allSlots.Nodup)
    {wm' wm : ℕ → ℕ} {a0 b0 : ℕ}
    (hpres : ∀ a, a ∉ r.progScratch → ¬ (a0 ≤ a ∧ a < b0) → wm' a = wm a)
    (hnot : ∀ x ∈ r.allSlots, ¬ (a0 ≤ x ∧ x < b0)) :
    wm' r.c1 = wm r.c1 ∧ wm' r.cw = wm r.cw ∧ wm' r.cu16 = wm r.cu16 ∧ wm' r.cr = wm r.cr ∧
    wm' r.cvSymTM = wm r.cvSymTM ∧ wm' r.ck = wm r.ck ∧ wm' r.clen = wm r.clen ∧
    wm' r.ctblDc = wm r.ctblDc ∧ wm' r.ctblLen = wm r.ctblLen ∧ wm' r.cjbStart = wm r.cjbStart ∧
    wm' r.sProc = wm r.sProc ∧ wm' r.sPos = wm r.sPos ∧ wm' r.sOutAddr = wm r.sOutAddr ∧
    wm' r.sNumHid = wm r.sNumHid := by
  have hr : ∀ i : Fin 50, i.val < 27 →
      wm' (r.allSlots.get ⟨i.val, by simp [SymEmitRegs.allSlots]⟩) =
        wm (r.allSlots.get ⟨i.val, by simp [SymEmitRegs.allSlots]⟩) :=
    fun i hi => hpres _ (allSlots_get_not_mem_progScratch r hDisj i (Or.inl hi))
      (hnot _ (List.get_mem _ _))
  exact ⟨hr ⟨0, by decide⟩ (by decide), hr ⟨5, by decide⟩ (by decide),
    hr ⟨6, by decide⟩ (by decide), hr ⟨7, by decide⟩ (by decide),
    hr ⟨8, by decide⟩ (by decide), hr ⟨9, by decide⟩ (by decide),
    hr ⟨10, by decide⟩ (by decide), hr ⟨12, by decide⟩ (by decide),
    hr ⟨13, by decide⟩ (by decide), hr ⟨14, by decide⟩ (by decide),
    hr ⟨15, by decide⟩ (by decide), hr ⟨16, by decide⟩ (by decide),
    hr ⟨17, by decide⟩ (by decide), hr ⟨18, by decide⟩ (by decide)⟩

private lemma evalMemStmt_mWriteSymProgBuf_emitData {w R A u : ℕ} {Dc : ℕ → ℕ}
    (r : SymEmitRegs) (hDisj : r.allSlots.Nodup) (hw : 4 ≤ w)
    (wm om : ℕ → ℕ)
    (l numHid numIn x0 nNodes ts0 nLib lib0 : ℕ)
    (nG gs0 : Fin nLib → ℕ)
    (gs : (i : Fin nLib) → Fin (nG i) → ℕ × ℕ × Bool × Bool × Bool × Bool)
    (nOps ops0 : ℕ) (ops : Fin nOps → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (args : (i : Fin nOps) → Fin (ops i).2.2.2.2.2.1 → ℕ × ℕ)
    (xIn : Fin numIn → Bool) (nodes : Fin nNodes → ℕ × ℕ × ℕ)
    (tmTbl : List Bool) (jb0 bound : ℕ)
    (hl_w : l < w) (hnh_w : numHid < 2 ^ w)
    (htot_bd : 3 * l + tmTbl.length +
      (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length ≤ bound)
    (hS_c1 : wm r.c1 = 1) (hS_c2 : wm r.c2 = 2) (hS_c3 : wm r.c3 = 3)
    (hS_c6 : wm r.c6 = 6) (hS_c7 : wm r.c7 = 7)
    (hS_clen : wm r.clen = l)
    (hS_hdr : wm r.chdrLen = 3 * l + tmTbl.length)
    (hS_jb : wm r.cjbStart = jb0)
    (hS_nh : wm r.sNumHid = numHid)
    (hS_x0 : wm r.sxInStart = x0) (hS_ni : wm r.snumIn = numIn)
    (hS_ts : wm r.strieStart = ts0) (hS_nc : wm r.strieCount = nNodes)
    (hS_lib : wm r.slibStart = lib0) (hS_lc : wm r.slibCount = nLib)
    (hS_ops : wm r.sopsStart = ops0) (hS_oc : wm r.sopsCount = nOps)
    (hx_w : x0 + numIn < 2 ^ w)
    (hts_w : ts0 + 3 * nNodes < 2 ^ w)
    (hnodes_w : ∀ i : Fin nNodes, (nodes i).2.1 < 2 ^ w ∧ (nodes i).2.2 < 2 ^ w)
    (hlib_w : lib0 + 2 * nLib < 2 ^ w)
    (hgs_w : ∀ i : Fin nLib, gs0 i + 6 * nG i < 2 ^ w)
    (hgs_in_w : ∀ (i : Fin nLib) (j : Fin (nG i)),
      (gs i j).1 < 2 ^ w ∧ (gs i j).2.1 < 2 ^ w)
    (hops_w : ops0 + 7 * nOps < 2 ^ w)
    (hargs_w : ∀ i : Fin nOps, (ops i).2.2.2.2.2.2 + 2 * (ops i).2.2.2.2.2.1 < 2 ^ w)
    (hfields_w : ∀ i : Fin nOps,
      (ops i).2.1 < 2 ^ w ∧ (ops i).2.2.2.1 < 2 ^ w ∧
      (if (ops i).1 = 0 then (ops i).2.2.1 < 2
        else (ops i).2.2.1 < 2 ^ w ∧ (ops i).2.2.2.2.1 < 2 ^ w) ∧
      ∀ j : Fin (ops i).2.2.2.2.2.1, (args i j).1 < 2 ^ w ∧ (args i j).2 < 2 ^ w)
    (hx_bits : ∀ m, (hm : m < numIn) → wm (x0 + m) = if xIn ⟨m, hm⟩ then 1 else 0)
    (hnodes_mem : ∀ i : Fin nNodes,
      wm (ts0 + 3 * i.val) = (nodes i).1 ∧
      wm (ts0 + 3 * i.val + 1) = (nodes i).2.1 ∧
      wm (ts0 + 3 * i.val + 2) = (nodes i).2.2)
    (hlib_mem : ∀ i : Fin nLib,
      wm (lib0 + 2 * i.val) = nG i ∧ wm (lib0 + 2 * i.val + 1) = gs0 i)
    (hgs_mem : ∀ (i : Fin nLib) (j : Fin (nG i)),
      wm (gs0 i + 6 * j.val) = (gs i j).1 ∧
      wm (gs0 i + 6 * j.val + 1) = (gs i j).2.1 ∧
      wm (gs0 i + 6 * j.val + 2) = (if (gs i j).2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 3) = (if (gs i j).2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 4) = (if (gs i j).2.2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 5) = (if (gs i j).2.2.2.2.2 then 1 else 0))
    (hops_mem : ∀ i : Fin nOps,
      wm (ops0 + 7 * i.val) = (ops i).1 ∧
      wm (ops0 + 7 * i.val + 1) = (ops i).2.1 ∧
      wm (ops0 + 7 * i.val + 2) = (ops i).2.2.1 ∧
      wm (ops0 + 7 * i.val + 3) = (ops i).2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 4) = (ops i).2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 5) = (ops i).2.2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 6) = (ops i).2.2.2.2.2.2)
    (hargs_mem : ∀ (i : Fin nOps) (j : Fin (ops i).2.2.2.2.2.1),
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2)
    (hslots_lt : ∀ x ∈ r.allSlots, x < jb0)
    (hx_disj : ∀ m < numIn, x0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ x0 + m ∧ x0 + m < jb0 + bound))
    (hts_disj : ∀ m < 3 * nNodes,
      ts0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ ts0 + m ∧ ts0 + m < jb0 + bound))
    (hlib_disj : ∀ m < 2 * nLib,
      lib0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ lib0 + m ∧ lib0 + m < jb0 + bound))
    (hgs_disj : ∀ (i : Fin nLib) (m : ℕ), m < 6 * nG i →
      gs0 i + m ∉ r.allSlots ∧ ¬ (jb0 ≤ gs0 i + m ∧ gs0 i + m < jb0 + bound))
    (hops_disj : ∀ m < 7 * nOps,
      ops0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ ops0 + m ∧ ops0 + m < jb0 + bound))
    (hargs_disj : ∀ (i : Fin nOps) (m : ℕ), m < 2 * (ops i).2.2.2.2.2.1 →
      (ops i).2.2.2.2.2.2 + m ∉ r.allSlots ∧
      ¬ (jb0 ≤ (ops i).2.2.2.2.2.2 + m ∧ (ops i).2.2.2.2.2.2 + m < jb0 + bound))
    (hjb_w : jb0 + bound < 2 ^ w)
    (rem : ℕ)
    (hrem : 966 + (100 * w + 1500 * l + 1500) *
      (1 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) + nOps +
        (∑ i : Fin nOps, (ops i).2.2.2.2.2.1)) ≤ rem) :
    let data := memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args
    ∃ wm3 rem3,
      evalMemStmt w R A u Dc
        (mSeqList
          [ .binOp .add r.sPtr r.cjbStart r.chdrLen,
            .copy r.sDataStart r.sPtr,
            mEmitSymData r ])
        wm om rem = some (wm3, om, rem3) ∧
      rem - (966 + (100 * w + 1500 * l + 1500) *
        (1 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) + nOps +
          (∑ i : Fin nOps, (ops i).2.2.2.2.2.1))) ≤ rem3 ∧
      wm3 r.sPtr = jb0 + (3 * l + tmTbl.length) + data.length ∧
      wm3 r.sDataStart = jb0 + (3 * l + tmTbl.length) ∧
      (∀ m, (hm : m < data.length) →
        wm3 (jb0 + (3 * l + tmTbl.length) + m) = if data[m]'hm then 1 else 0) ∧
      (∀ a, a ≠ r.sPtr → a ≠ r.sDataStart → a ∉ r.dataScratch →
        ¬ (jb0 + (3 * l + tmTbl.length) ≤ a ∧
            a < jb0 + (3 * l + tmTbl.length) + data.length) → wm3 a = wm a) := by
  intro data
  have hInj : Function.Injective r.allSlots.get := List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 50, i ≠ j → r.allSlots.get i ≠ r.allSlots.get j :=
    fun i j hij => hInj.ne hij
  have hne_27_28 : r.sPtr ≠ r.sDataStart := hne_s ⟨27, by decide⟩ ⟨28, by decide⟩ (by decide)
  have hne_28_27 : r.sDataStart ≠ r.sPtr := hne_s ⟨28, by decide⟩ ⟨27, by decide⟩ (by decide)
  set hdrLen := 3 * l + tmTbl.length
  set data0 := jb0 + hdrLen
  have hev1 : evalMemStmt w R A u Dc (.binOp .add r.sPtr r.cjbStart r.chdrLen) wm om rem =
      some (Function.update wm r.sPtr data0, om, rem - 42) := by
    have hS_hdr' : wm r.chdrLen = 3 * l + tmTbl.length := hS_hdr
    simp only [evalMemStmt, if_neg (show ¬ rem < 42 by omega), hS_jb, hS_hdr']
    rw [evalMemBinOp_add_eq (by omega : jb0 + (3 * l + tmTbl.length) < 2 ^ w)]
  set wm1 := Function.update wm r.sPtr data0
  have hev2 : evalMemStmt w R A u Dc (.copy r.sDataStart r.sPtr) wm1 om (rem - 42) =
      some (Function.update wm1 r.sDataStart data0, om, rem - 42 - 24) := by
    simp [evalMemStmt, show ¬ rem - 42 < 24 by omega, wm1]
  set wm2 := Function.update wm1 r.sDataStart data0
  have hwm2_p : wm2 r.sPtr = data0 := by
    dsimp only [wm2]; rw [Function.update_of_ne hne_27_28]; simp [wm1]
  have h2_pres : ∀ a, a ≠ r.sPtr → a ≠ r.sDataStart → wm2 a = wm a := fun a h1 h2 => by
    simp [wm2, wm1, Function.update_of_ne h2, Function.update_of_ne h1]
  have h2_all : ∀ a ∉ r.allSlots, wm2 a = wm a := fun a ha =>
    h2_pres a (fun h => ha (by rw [h]; simp [SymEmitRegs.allSlots]))
      (fun h => ha (by rw [h]; simp [SymEmitRegs.allSlots]))
  have h2_reg : ∀ i : Fin 50, i.val < 27 →
      wm2 (r.allSlots.get i) = wm (r.allSlots.get i) := fun i hi =>
    h2_pres _ (hne_s i ⟨27, by decide⟩ (by intro h; subst h; exact absurd hi (by decide)))
      (hne_s i ⟨28, by decide⟩ (by intro h; subst h; exact absurd hi (by decide)))
  have h2_slots : ∀ x ∈ r.allSlots, x < wm2 r.sPtr := fun x hx => by
    rw [hwm2_p]; have := hslots_lt x hx; dsimp only [data0]; omega
  have hsData := evalMemStmt_mEmitSymData (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r hDisj hw wm2 om l numHid numIn x0 nNodes ts0 nLib lib0 nG gs0 gs nOps ops0 ops args
    xIn nodes hl_w hnh_w
    (by exact (h2_reg ⟨0, by decide⟩ (by decide)).trans hS_c1)
    (by exact (h2_reg ⟨1, by decide⟩ (by decide)).trans hS_c2)
    (by exact (h2_reg ⟨2, by decide⟩ (by decide)).trans hS_c3)
    (by exact (h2_reg ⟨3, by decide⟩ (by decide)).trans hS_c6)
    (by exact (h2_reg ⟨4, by decide⟩ (by decide)).trans hS_c7)
    (by exact (h2_reg ⟨10, by decide⟩ (by decide)).trans hS_clen)
    (by exact (h2_reg ⟨18, by decide⟩ (by decide)).trans hS_nh)
    (by exact (h2_reg ⟨19, by decide⟩ (by decide)).trans hS_x0)
    (by exact (h2_reg ⟨20, by decide⟩ (by decide)).trans hS_ni)
    (by exact (h2_reg ⟨21, by decide⟩ (by decide)).trans hS_ts)
    (by exact (h2_reg ⟨22, by decide⟩ (by decide)).trans hS_nc)
    (by exact (h2_reg ⟨23, by decide⟩ (by decide)).trans hS_lib)
    (by exact (h2_reg ⟨24, by decide⟩ (by decide)).trans hS_lc)
    (by exact (h2_reg ⟨25, by decide⟩ (by decide)).trans hS_ops)
    (by exact (h2_reg ⟨26, by decide⟩ (by decide)).trans hS_oc)
    hx_w hts_w hnodes_w hlib_w hgs_w hgs_in_w hops_w hargs_w hfields_w
    (fun m hm => by rw [h2_all _ (hx_disj m hm).1, hx_bits m hm])
    (fun i => by
      have hm := hnodes_mem i
      have hd : ∀ d, d < 3 → wm2 (ts0 + 3 * i.val + d) = wm (ts0 + 3 * i.val + d) :=
        fun d hdt => by
          rw [Nat.add_assoc]; exact h2_all _ (hts_disj (3 * i.val + d) (by omega)).1
      have h0 := hd 0 (by decide); rw [Nat.add_zero] at h0
      exact ⟨by rw [h0, hm.1], by rw [hd 1 (by decide), hm.2.1],
        by rw [hd 2 (by decide), hm.2.2]⟩)
    (fun i => by
      have hm := hlib_mem i
      have hd : ∀ d, d < 2 → wm2 (lib0 + 2 * i.val + d) = wm (lib0 + 2 * i.val + d) :=
        fun d hdt => by
          rw [Nat.add_assoc]; exact h2_all _ (hlib_disj (2 * i.val + d) (by omega)).1
      have h0 := hd 0 (by decide); rw [Nat.add_zero] at h0
      exact ⟨by rw [h0, hm.1], by rw [hd 1 (by decide), hm.2]⟩)
    (fun i j => by
      have hm := hgs_mem i j
      have hd : ∀ d, d < 6 → wm2 (gs0 i + 6 * j.val + d) = wm (gs0 i + 6 * j.val + d) :=
        fun d hdt => by
          rw [Nat.add_assoc]; exact h2_all _ (hgs_disj i (6 * j.val + d) (by omega)).1
      have h0 := hd 0 (by decide); rw [Nat.add_zero] at h0
      exact ⟨by rw [h0, hm.1], by rw [hd 1 (by decide), hm.2.1],
        by rw [hd 2 (by decide), hm.2.2.1], by rw [hd 3 (by decide), hm.2.2.2.1],
        by rw [hd 4 (by decide), hm.2.2.2.2.1], by rw [hd 5 (by decide), hm.2.2.2.2.2]⟩)
    (fun i => by
      have hm := hops_mem i
      have hd : ∀ d, d < 7 → wm2 (ops0 + 7 * i.val + d) = wm (ops0 + 7 * i.val + d) :=
        fun d hdt => by
          rw [Nat.add_assoc]; exact h2_all _ (hops_disj (7 * i.val + d) (by omega)).1
      have h0 := hd 0 (by decide); rw [Nat.add_zero] at h0
      exact ⟨by rw [h0, hm.1], by rw [hd 1 (by decide), hm.2.1],
        by rw [hd 2 (by decide), hm.2.2.1], by rw [hd 3 (by decide), hm.2.2.2.1],
        by rw [hd 4 (by decide), hm.2.2.2.2.1], by rw [hd 5 (by decide), hm.2.2.2.2.2.1],
        by rw [hd 6 (by decide), hm.2.2.2.2.2.2]⟩)
    (fun i j => by
      have hm := hargs_mem i j
      have hd : ∀ d, d < 2 → wm2 ((ops i).2.2.2.2.2.2 + 2 * j.val + d) =
          wm ((ops i).2.2.2.2.2.2 + 2 * j.val + d) :=
        fun d hdt => by
          rw [Nat.add_assoc]; exact h2_all _ (hargs_disj i (2 * j.val + d) (by omega)).1
      have h0 := hd 0 (by decide); rw [Nat.add_zero] at h0
      exact ⟨by rw [h0, hm.1], by rw [hd 1 (by decide), hm.2]⟩)
    h2_slots
    (fun m hm => ⟨(hx_disj m hm).1, by
      rw [hwm2_p]; exact fun ⟨h1_, h2_⟩ => (hx_disj m hm).2 ⟨by omega, by omega⟩⟩)
    (fun m hm => ⟨(hts_disj m hm).1, by
      rw [hwm2_p]; exact fun ⟨h1_, h2_⟩ => (hts_disj m hm).2 ⟨by omega, by omega⟩⟩)
    (fun m hm => ⟨(hlib_disj m hm).1, by
      rw [hwm2_p]; exact fun ⟨h1_, h2_⟩ => (hlib_disj m hm).2 ⟨by omega, by omega⟩⟩)
    (fun i m hm => ⟨(hgs_disj i m hm).1, by
      rw [hwm2_p]; exact fun ⟨h1_, h2_⟩ => (hgs_disj i m hm).2 ⟨by omega, by omega⟩⟩)
    (fun m hm => ⟨(hops_disj m hm).1, by
      rw [hwm2_p]; exact fun ⟨h1_, h2_⟩ => (hops_disj m hm).2 ⟨by omega, by omega⟩⟩)
    (fun i m hm => ⟨(hargs_disj i m hm).1, by
      rw [hwm2_p]; exact fun ⟨h1_, h2_⟩ => (hargs_disj i m hm).2 ⟨by omega, by omega⟩⟩)
    (by rw [hwm2_p]; dsimp only [data0]; omega)
    (rem - 42 - 24) (by omega)
  rcases hsData with ⟨wm3, rem3, hev3, hrem3, hExt3⟩
  have hds_lt_d : r.sDataStart < data0 := by
    have := hslots_lt r.sDataStart (by simp [SymEmitRegs.allSlots])
    dsimp only [data0]; omega
  refine ⟨wm3, rem3, ?_, by omega, by rw [hExt3.1, hwm2_p, Nat.add_assoc], ?_,
    fun m hm => ?_, fun a ha1 ha2 ha3 har => ?_⟩
  · dsimp only [mSeqList]
    rw [evalMemStmt_seq_of_eq hev1 (Nat.sub_le _ _),
      evalMemStmt_seq_of_eq hev2 (Nat.sub_le _ _), hev3]
  · rw [hExt3.2.2 _ hne_28_27 (allSlots_get_not_mem_dataScratch r hDisj 28 (by decide))
      (by rw [hwm2_p]; intro h; omega)]
    simp [wm2]
  · rw [← hwm2_p, hExt3.2.1 m hm]
  · rw [hExt3.2.2 a ha1 ha3 (by rw [hwm2_p]; exact har), h2_pres a ha1 ha2]

private lemma evalMemStmt_mWriteSymProgBuf_prefix {w R A u : ℕ} {Dc : ℕ → ℕ}
    (r : SymEmitRegs) (hDisj : r.allSlots.Nodup) (hw : 4 ≤ w)
    (wm om : ℕ → ℕ)
    (l numHid numIn x0 nNodes ts0 nLib lib0 : ℕ)
    (nG gs0 : Fin nLib → ℕ)
    (gs : (i : Fin nLib) → Fin (nG i) → ℕ × ℕ × Bool × Bool × Bool × Bool)
    (nOps ops0 : ℕ) (ops : Fin nOps → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (args : (i : Fin nOps) → Fin (ops i).2.2.2.2.2.1 → ℕ × ℕ)
    (xIn : Fin numIn → Bool) (nodes : Fin nNodes → ℕ × ℕ × ℕ)
    (tmTbl : List Bool) (jb0 bound : ℕ)
    (hl_w : l < w) (hnh_w : numHid < 2 ^ w)
    (htot_bd : 3 * l + tmTbl.length +
      (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length ≤ bound)
    (hS_c1 : wm r.c1 = 1) (hS_c2 : wm r.c2 = 2) (hS_c3 : wm r.c3 = 3)
    (hS_c6 : wm r.c6 = 6) (hS_c7 : wm r.c7 = 7)
    (hS_clen : wm r.clen = l)
    (hS_hdr : wm r.chdrLen = 3 * l + tmTbl.length)
    (hS_jb : wm r.cjbStart = jb0)
    (hS_nh : wm r.sNumHid = numHid)
    (hS_x0 : wm r.sxInStart = x0) (hS_ni : wm r.snumIn = numIn)
    (hS_ts : wm r.strieStart = ts0) (hS_nc : wm r.strieCount = nNodes)
    (hS_lib : wm r.slibStart = lib0) (hS_lc : wm r.slibCount = nLib)
    (hS_ops : wm r.sopsStart = ops0) (hS_oc : wm r.sopsCount = nOps)
    (hx_w : x0 + numIn < 2 ^ w)
    (hts_w : ts0 + 3 * nNodes < 2 ^ w)
    (hnodes_w : ∀ i : Fin nNodes, (nodes i).2.1 < 2 ^ w ∧ (nodes i).2.2 < 2 ^ w)
    (hlib_w : lib0 + 2 * nLib < 2 ^ w)
    (hgs_w : ∀ i : Fin nLib, gs0 i + 6 * nG i < 2 ^ w)
    (hgs_in_w : ∀ (i : Fin nLib) (j : Fin (nG i)),
      (gs i j).1 < 2 ^ w ∧ (gs i j).2.1 < 2 ^ w)
    (hops_w : ops0 + 7 * nOps < 2 ^ w)
    (hargs_w : ∀ i : Fin nOps, (ops i).2.2.2.2.2.2 + 2 * (ops i).2.2.2.2.2.1 < 2 ^ w)
    (hfields_w : ∀ i : Fin nOps,
      (ops i).2.1 < 2 ^ w ∧ (ops i).2.2.2.1 < 2 ^ w ∧
      (if (ops i).1 = 0 then (ops i).2.2.1 < 2
        else (ops i).2.2.1 < 2 ^ w ∧ (ops i).2.2.2.2.1 < 2 ^ w) ∧
      ∀ j : Fin (ops i).2.2.2.2.2.1, (args i j).1 < 2 ^ w ∧ (args i j).2 < 2 ^ w)
    (hx_bits : ∀ m, (hm : m < numIn) → wm (x0 + m) = if xIn ⟨m, hm⟩ then 1 else 0)
    (hnodes_mem : ∀ i : Fin nNodes,
      wm (ts0 + 3 * i.val) = (nodes i).1 ∧
      wm (ts0 + 3 * i.val + 1) = (nodes i).2.1 ∧
      wm (ts0 + 3 * i.val + 2) = (nodes i).2.2)
    (hlib_mem : ∀ i : Fin nLib,
      wm (lib0 + 2 * i.val) = nG i ∧ wm (lib0 + 2 * i.val + 1) = gs0 i)
    (hgs_mem : ∀ (i : Fin nLib) (j : Fin (nG i)),
      wm (gs0 i + 6 * j.val) = (gs i j).1 ∧
      wm (gs0 i + 6 * j.val + 1) = (gs i j).2.1 ∧
      wm (gs0 i + 6 * j.val + 2) = (if (gs i j).2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 3) = (if (gs i j).2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 4) = (if (gs i j).2.2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 5) = (if (gs i j).2.2.2.2.2 then 1 else 0))
    (hops_mem : ∀ i : Fin nOps,
      wm (ops0 + 7 * i.val) = (ops i).1 ∧
      wm (ops0 + 7 * i.val + 1) = (ops i).2.1 ∧
      wm (ops0 + 7 * i.val + 2) = (ops i).2.2.1 ∧
      wm (ops0 + 7 * i.val + 3) = (ops i).2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 4) = (ops i).2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 5) = (ops i).2.2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 6) = (ops i).2.2.2.2.2.2)
    (hargs_mem : ∀ (i : Fin nOps) (j : Fin (ops i).2.2.2.2.2.1),
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2)
    (hslots_lt : ∀ x ∈ r.allSlots, x < jb0)
    (hx_disj : ∀ m < numIn, x0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ x0 + m ∧ x0 + m < jb0 + bound))
    (hts_disj : ∀ m < 3 * nNodes,
      ts0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ ts0 + m ∧ ts0 + m < jb0 + bound))
    (hlib_disj : ∀ m < 2 * nLib,
      lib0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ lib0 + m ∧ lib0 + m < jb0 + bound))
    (hgs_disj : ∀ (i : Fin nLib) (m : ℕ), m < 6 * nG i →
      gs0 i + m ∉ r.allSlots ∧ ¬ (jb0 ≤ gs0 i + m ∧ gs0 i + m < jb0 + bound))
    (hops_disj : ∀ m < 7 * nOps,
      ops0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ ops0 + m ∧ ops0 + m < jb0 + bound))
    (hargs_disj : ∀ (i : Fin nOps) (m : ℕ), m < 2 * (ops i).2.2.2.2.2.1 →
      (ops i).2.2.2.2.2.2 + m ∉ r.allSlots ∧
      ¬ (jb0 ≤ (ops i).2.2.2.2.2.2 + m ∧ (ops i).2.2.2.2.2.2 + m < jb0 + bound))
    (hjb_w : jb0 + bound < 2 ^ w)
    (rem : ℕ)
    (hrem : 1100 + (100 * w + 1500 * l + 1500) *
      (1 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) + nOps +
        (∑ i : Fin nOps, (ops i).2.2.2.2.2.1)) ≤ rem) :
    let data := memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args
    ∃ wm5 rem5,
      evalMemStmt w R A u Dc
        (mSeqList
          [ .binOp .add r.sPtr r.cjbStart r.chdrLen,
            .copy r.sDataStart r.sPtr,
            mEmitSymData r,
            .binOp .sub r.sDLen r.sPtr r.sDataStart,
            .binOp .sub r.sTotLen r.sPtr r.cjbStart ])
        wm om rem = some (wm5, om, rem5) ∧
      rem - (1050 + (100 * w + 1500 * l + 1500) *
        (1 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) + nOps +
          (∑ i : Fin nOps, (ops i).2.2.2.2.2.1))) ≤ rem5 ∧
      wm5 r.sPtr = jb0 + (3 * l + tmTbl.length) + data.length ∧
      wm5 r.sDLen = data.length ∧
      wm5 r.sTotLen = 3 * l + tmTbl.length + data.length ∧
      wm5 r.cjbStart = jb0 ∧
      (∀ m, (hm : m < data.length) →
        wm5 (jb0 + (3 * l + tmTbl.length) + m) = if data[m]'hm then 1 else 0) ∧
      (∀ a, a ≠ r.sPtr → a ≠ r.sDataStart → a ≠ r.sDLen → a ≠ r.sTotLen →
        a ∉ r.dataScratch → ¬ (jb0 + (3 * l + tmTbl.length) ≤ a ∧
            a < jb0 + (3 * l + tmTbl.length) + data.length) →
        wm5 a = wm a) := by
  intro data
  set hdrLen := 3 * l + tmTbl.length
  have hInj : Function.Injective r.allSlots.get := List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 50, i ≠ j → r.allSlots.get i ≠ r.allSlots.get j :=
    fun i j hij => hInj.ne hij
  have hne_14_27 : r.cjbStart ≠ r.sPtr := hne_s ⟨14, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_14_28 : r.cjbStart ≠ r.sDataStart := hne_s ⟨14, by decide⟩ ⟨28, by decide⟩ (by decide)
  have hne_14_29 : r.cjbStart ≠ r.sDLen := hne_s ⟨14, by decide⟩ ⟨29, by decide⟩ (by decide)
  have hne_14_30 : r.cjbStart ≠ r.sTotLen := hne_s ⟨14, by decide⟩ ⟨30, by decide⟩ (by decide)
  have hne_27_29 : r.sPtr ≠ r.sDLen := hne_s ⟨27, by decide⟩ ⟨29, by decide⟩ (by decide)
  have hne_27_30 : r.sPtr ≠ r.sTotLen := hne_s ⟨27, by decide⟩ ⟨30, by decide⟩ (by decide)
  have hne_29_30 : r.sDLen ≠ r.sTotLen := hne_s ⟨29, by decide⟩ ⟨30, by decide⟩ (by decide)
  set data0 := jb0 + hdrLen
  have he3 := evalMemStmt_mWriteSymProgBuf_emitData (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r hDisj hw wm om l numHid numIn x0 nNodes ts0 nLib lib0 nG gs0 gs nOps ops0 ops args xIn
    nodes tmTbl jb0 bound hl_w hnh_w htot_bd hS_c1 hS_c2 hS_c3 hS_c6 hS_c7 hS_clen hS_hdr hS_jb
    hS_nh hS_x0 hS_ni hS_ts hS_nc hS_lib hS_lc hS_ops hS_oc hx_w hts_w hnodes_w hlib_w hgs_w
    hgs_in_w hops_w hargs_w hfields_w hx_bits hnodes_mem hlib_mem hgs_mem hops_mem hargs_mem
    hslots_lt hx_disj hts_disj hlib_disj hgs_disj hops_disj hargs_disj hjb_w rem (by omega)
  rcases he3 with ⟨wm3, rem3, hev3, hrem3, hp3, h3_ds, h3_data, h3_pres⟩
  have h3_jb : wm3 r.cjbStart = jb0 := by
    rw [h3_pres _ hne_14_27 hne_14_28
      (allSlots_get_not_mem_dataScratch r hDisj 14 (by decide))
      (by have := hslots_lt r.cjbStart (by simp [SymEmitRegs.allSlots]); omega), hS_jb]
  have hdata0_end : data0 + data.length < 2 ^ w := by
    dsimp only [data0, hdrLen]
    rw [Nat.add_assoc]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left htot_bd jb0) hjb_w
  have hp3' : wm3 r.sPtr = data0 + data.length := hp3
  have h3_ds' : wm3 r.sDataStart = data0 := h3_ds
  have hev4 : evalMemStmt w R A u Dc (.binOp .sub r.sDLen r.sPtr r.sDataStart) wm3 om rem3 =
      some (Function.update wm3 r.sDLen data.length, om, rem3 - 42) := by
    simp only [evalMemStmt, if_neg (show ¬ rem3 < 42 by omega), hp3', h3_ds',
      evalMemBinOp_sub_eq (Nat.le_add_right data0 data.length) hdata0_end,
      Nat.add_sub_cancel_left]
  set wm4 := Function.update wm3 r.sDLen data.length
  have hev5 : evalMemStmt w R A u Dc (.binOp .sub r.sTotLen r.sPtr r.cjbStart) wm4 om (rem3 - 42) =
      some (Function.update wm4 r.sTotLen (hdrLen + data.length), om, rem3 - 42 - 42) := by
    have h4p : wm4 r.sPtr = data0 + data.length := by
      dsimp only [wm4]; rw [Function.update_of_ne hne_27_29, hp3']
    have h4jb : wm4 r.cjbStart = jb0 := by
      dsimp only [wm4]; rw [Function.update_of_ne hne_14_29, h3_jb]
    have hle : jb0 ≤ data0 + data.length := by dsimp only [data0]; omega
    have hsub : data0 + data.length - jb0 = hdrLen + data.length := by dsimp only [data0]; omega
    simp only [evalMemStmt, if_neg (show ¬ rem3 - 42 < 42 by omega), h4p, h4jb,
      evalMemBinOp_sub_eq hle hdata0_end, hsub]
  set wm5 := Function.update wm4 r.sTotLen (hdrLen + data.length)
  refine ⟨wm5, rem3 - 42 - 42, ?_, by omega, ?_, ?_, by simp [wm5], ?_, fun m hm => ?_,
    fun a ha1 ha2 ha3 ha4 ha5 har => ?_⟩
  · have hev45 : evalMemStmt w R A u Dc
        (mSeqList [.binOp .sub r.sDLen r.sPtr r.sDataStart,
          .binOp .sub r.sTotLen r.sPtr r.cjbStart]) wm3 om rem3 =
        some (wm5, om, rem3 - 42 - 42) := by
      dsimp only [mSeqList]; rw [evalMemStmt_seq_of_eq hev4 (Nat.sub_le _ _)]; exact hev5
    exact evalMemStmt_mSeqList_append _ _ (by simp) (by simp) hev3 hev45
  · dsimp only [wm5, wm4]
    rw [Function.update_of_ne hne_27_30, Function.update_of_ne hne_27_29, hp3]
  · dsimp only [wm5]; rw [Function.update_of_ne hne_29_30]; simp [wm4]
  · dsimp only [wm5, wm4]
    rw [Function.update_of_ne hne_14_30, Function.update_of_ne hne_14_29, h3_jb]
  · have h_n30 : data0 + m ≠ r.sTotLen := by
      have := hslots_lt r.sTotLen (by simp [SymEmitRegs.allSlots]); omega
    have h_n29 : data0 + m ≠ r.sDLen := by
      have := hslots_lt r.sDLen (by simp [SymEmitRegs.allSlots]); omega
    change wm5 (data0 + m) = if data[m]'hm then 1 else 0
    dsimp only [wm5, wm4]
    rw [Function.update_of_ne h_n30, Function.update_of_ne h_n29, h3_data m hm]
  · simp only [wm5, wm4, Function.update_of_ne ha4, Function.update_of_ne ha3]
    exact h3_pres a ha1 ha2 ha5 har

private lemma memSymProgBits_getElem_hdr (k l v nh : ℕ) (tmTbl data : List Bool)
    (hk : 3 * l + tmTbl.length + data.length ≤ k) (m : ℕ)
    (hm : m < 3 * l + tmTbl.length) :
    (memSymProgBits k l v nh tmTbl data)[m]'(by rw [memSymProgBits_length hk]; omega) =
      (memBitsBE l v ++ memBitsBE l data.length ++ memBitsBE l nh ++ tmTbl)[m]'(by
        simp [memBitsBE]; omega) := by
  simp only [memSymProgBits]
  rw [List.getElem_append_left (by simp [memBitsBE]; omega)]
  exact List.getElem_append_left (by simp [memBitsBE]; omega)

private lemma memSymProgBits_getElem_data (k l v nh : ℕ) (tmTbl data : List Bool)
    (hk : 3 * l + tmTbl.length + data.length ≤ k) (m : ℕ)
    (hm1 : 3 * l + tmTbl.length ≤ m) (hm2 : m < 3 * l + tmTbl.length + data.length) :
    (memSymProgBits k l v nh tmTbl data)[m]'(by rw [memSymProgBits_length hk]; omega) =
      data[m - (3 * l + tmTbl.length)]'(by omega) := by
  simp only [memSymProgBits, memBitsBE, List.append_assoc]
  rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega),
    List.getElem_append_right (by simp only [List.length_ofFn]; omega),
    List.getElem_append_right (by simp only [List.length_ofFn]; omega),
    List.getElem_append_right (by simp only [List.length_ofFn]; omega),
    List.getElem_append_left (by simp only [List.length_ofFn]; omega)]
  simp only [List.length_ofFn]
  congr 1; omega

private lemma memSymProgBits_getElem_pad (k l v nh : ℕ) (tmTbl data : List Bool)
    (hk : 3 * l + tmTbl.length + data.length ≤ k) (m : ℕ)
    (hm1 : 3 * l + tmTbl.length + data.length ≤ m) (hm2 : m < k) :
    (memSymProgBits k l v nh tmTbl data)[m]'(by rw [memSymProgBits_length hk]; omega) =
      false := by
  simp only [memSymProgBits, memBitsBE, List.append_assoc]
  rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega),
    List.getElem_append_right (by simp only [List.length_ofFn]; omega),
    List.getElem_append_right (by simp only [List.length_ofFn]; omega),
    List.getElem_append_right (by simp only [List.length_ofFn]; omega),
    List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
  simp only [List.getElem_replicate]

private lemma memSymProgBitsTight_getElem_hdr (l v nh : ℕ) (tmTbl data : List Bool)
    (m : ℕ) (hm : m < 3 * l + tmTbl.length) :
    (memSymProgBitsTight l v nh tmTbl data)[m]'(by
      rw [memSymProgBitsTight_length]; omega) =
      (memBitsBE l v ++ memBitsBE l data.length ++ memBitsBE l nh ++ tmTbl)[m]'(by
        simp [memBitsBE]; omega) := by
  simp only [memSymProgBitsTight]
  exact List.getElem_append_left (by simp [memBitsBE]; omega)

private lemma memSymProgBitsTight_getElem_data (l v nh : ℕ) (tmTbl data : List Bool)
    (m : ℕ) (hm1 : 3 * l + tmTbl.length ≤ m)
    (hm2 : m < 3 * l + tmTbl.length + data.length) :
    (memSymProgBitsTight l v nh tmTbl data)[m]'(by
      rw [memSymProgBitsTight_length]; omega) =
      data[m - (3 * l + tmTbl.length)]'(by omega) := by
  simp only [memSymProgBitsTight, memBitsBE, List.append_assoc]
  rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega),
    List.getElem_append_right (by simp only [List.length_ofFn]; omega),
    List.getElem_append_right (by simp only [List.length_ofFn]; omega),
    List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
  simp only [List.length_ofFn]
  congr 1; omega

private lemma evalMemStmt_mWriteSymProgBuf_pad {w R A u : ℕ} {Dc : ℕ → ℕ}
    (r : SymEmitRegs) (hDisj : r.allSlots.Nodup) (hw : 4 ≤ w)
    (wm wm5 om : ℕ → ℕ) (k l vSymTM tblDc0 numHid : ℕ) (tmTbl data : List Bool) (jb0 : ℕ)
    (hk_w : k < 2 ^ w) (htot_k : 3 * l + tmTbl.length + data.length ≤ k)
    (hS_c1 : wm r.c1 = 1) (hS_v : wm r.cvSymTM = vSymTM) (hS_k : wm r.ck = k)
    (hS_clen : wm r.clen = l) (hS_tdc : wm r.ctblDc = tblDc0)
    (hS_tlen : wm r.ctblLen = tmTbl.length) (hS_nh : wm r.sNumHid = numHid)
    (hslots_lt : ∀ x ∈ r.allSlots, x < jb0) (hjb_w : jb0 + k < 2 ^ w)
    (h5_p : wm5 r.sPtr = jb0 + (3 * l + tmTbl.length) + data.length)
    (h5_dl : wm5 r.sDLen = data.length)
    (h5_tot : wm5 r.sTotLen = 3 * l + tmTbl.length + data.length)
    (h5_jb : wm5 r.cjbStart = jb0)
    (h5_pres : ∀ a, a ≠ r.sPtr → a ≠ r.sDataStart → a ≠ r.sDLen → a ≠ r.sTotLen →
      a ∉ r.dataScratch → ¬ (jb0 + (3 * l + tmTbl.length) ≤ a ∧
          a < jb0 + (3 * l + tmTbl.length) + data.length) → wm5 a = wm a)
    (rem5 : ℕ) (hrem5 : 160 + 180 * k ≤ rem5) :
    ∃ wm8 rem8,
      evalMemStmt w R A u Dc
        (mSeqList
          [ .binOp .sub r.sPadLen r.ck r.sTotLen,
            mEmitRepBit r.sPtr r.sPadLen r.c1 r.sIdx r.sTmp1 0,
            .copy r.sPtr r.cjbStart ])
        wm5 om rem5 = some (wm8, om, rem8) ∧
      rem5 - (160 + 180 * k) ≤ rem8 ∧
      wm8 r.sPtr = jb0 ∧ wm8 r.cvSymTM = vSymTM ∧ wm8 r.sDLen = data.length ∧
      wm8 r.sNumHid = numHid ∧ wm8 r.clen = l ∧ wm8 r.c1 = 1 ∧
      wm8 r.ctblDc = tblDc0 ∧ wm8 r.ctblLen = tmTbl.length ∧
      (∀ m, (hm : m < k - (3 * l + tmTbl.length + data.length)) →
        wm8 (jb0 + (3 * l + tmTbl.length) + data.length + m) = 0) ∧
      (∀ a, a ∉ [r.sPtr, r.sPadLen, r.sIdx, r.sTmp1] →
        ¬ (jb0 + (3 * l + tmTbl.length) + data.length ≤ a ∧ a < jb0 + k) → wm8 a = wm5 a) ∧
      (∀ a, a ∉ r.progScratch → ¬ (jb0 + (3 * l + tmTbl.length) ≤ a ∧ a < jb0 + k) →
        wm8 a = wm a) := by
  have hInj : Function.Injective r.allSlots.get := List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 50, i ≠ j → r.allSlots.get i ≠ r.allSlots.get j :=
    fun i j hij => hInj.ne hij
  have hne_0_31 : r.c1 ≠ r.sPadLen := hne_s ⟨0, by decide⟩ ⟨31, by decide⟩ (by decide)
  have hne_14_27 : r.cjbStart ≠ r.sPtr := hne_s ⟨14, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_14_31 : r.cjbStart ≠ r.sPadLen := hne_s ⟨14, by decide⟩ ⟨31, by decide⟩ (by decide)
  have hne_14_32 : r.cjbStart ≠ r.sIdx := hne_s ⟨14, by decide⟩ ⟨32, by decide⟩ (by decide)
  have hne_14_47 : r.cjbStart ≠ r.sTmp1 := hne_s ⟨14, by decide⟩ ⟨47, by decide⟩ (by decide)
  have hne_27_31 : r.sPtr ≠ r.sPadLen := hne_s ⟨27, by decide⟩ ⟨31, by decide⟩ (by decide)
  have hne_29_27 : r.sDLen ≠ r.sPtr := hne_s ⟨29, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_29_31 : r.sDLen ≠ r.sPadLen := hne_s ⟨29, by decide⟩ ⟨31, by decide⟩ (by decide)
  have hne_29_32 : r.sDLen ≠ r.sIdx := hne_s ⟨29, by decide⟩ ⟨32, by decide⟩ (by decide)
  have hne_29_47 : r.sDLen ≠ r.sTmp1 := hne_s ⟨29, by decide⟩ ⟨47, by decide⟩ (by decide)
  set hdrLen := 3 * l + tmTbl.length
  set data0 := jb0 + hdrLen
  have h5_not_d : ∀ x ∈ r.allSlots, ¬ (data0 ≤ x ∧ x < data0 + data.length) := fun x hx h => by
    have := hslots_lt x hx; dsimp only [data0] at h; omega
  have h5_all_pres : ∀ a, a ∉ r.progScratch → ¬ (data0 ≤ a ∧ a < data0 + data.length) →
      wm5 a = wm a := by
    intro a ha hd
    simp only [SymEmitRegs.progScratch, List.mem_append, List.mem_cons, List.mem_nil_iff,
      or_false, not_or] at ha
    exact h5_pres a ha.1.1 ha.1.2.1 ha.1.2.2.1 ha.1.2.2.2.1 ha.2 hd
  have h5_reg := symProg_pres_regs r hDisj h5_all_pres h5_not_d
  have h5_k : wm5 r.ck = k := h5_reg.2.2.2.2.2.1.trans hS_k
  have h5_1 : wm5 r.c1 = 1 := h5_reg.1.trans hS_c1
  have hev6 : evalMemStmt w R A u Dc (.binOp .sub r.sPadLen r.ck r.sTotLen) wm5 om rem5 =
      some (Function.update wm5 r.sPadLen (k - (hdrLen + data.length)), om, rem5 - 42) := by
    have hsub : evalMemBinOp w MemBinOp.sub (wm5 r.ck) (wm5 r.sTotLen) =
        some (k - (hdrLen + data.length)) := by
      rw [h5_k, h5_tot]; exact evalMemBinOp_sub_eq htot_k hk_w
    simp only [evalMemStmt, if_neg (show ¬ rem5 < 42 by omega), hsub]
  set wm6 := Function.update wm5 r.sPadLen (k - (hdrLen + data.length))
  set rem6 := rem5 - 42
  have h6_p : wm6 r.sPtr = data0 + data.length := by
    dsimp only [wm6]; rw [Function.update_of_ne hne_27_31, h5_p]
  have h6_1 : wm6 r.c1 = 1 := by
    dsimp only [wm6]; rw [Function.update_of_ne hne_0_31, h5_1]
  have hD_pad : [r.sPtr, r.sPadLen, r.c1, r.sIdx, r.sTmp1].Nodup :=
    nodup_get_fin hDisj 50 rfl [27, 31, 0, 32, 47] (by decide)
  have hpad_end : data0 + data.length + (k - (hdrLen + data.length)) = jb0 + k := by
    dsimp only [data0, hdrLen]; omega
  have hpad_end_w : wm6 r.sPtr + (k - (hdrLen + data.length)) < 2 ^ w := by
    rw [h6_p, hpad_end]; exact hjb_w
  have h1_pad : 180 * (k - (hdrLen + data.length)) ≤ 180 * k :=
    Nat.mul_le_mul_left 180 (Nat.sub_le _ _)
  have hstep_pad := evalMemStmt_mEmitRepBit (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r.sPtr r.sPadLen r.c1 r.sIdx r.sTmp1 hD_pad wm6 om (k - (hdrLen + data.length)) 0 (by decide)
    (by simp [wm6]) h6_1
    (fun y hy => by
      rw [h6_p]
      have := hslots_lt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp [SymEmitRegs.allSlots])
      dsimp only [data0]; omega)
    hpad_end_w (by omega) rem6 (by dsimp only [rem6]; omega)
  rcases hstep_pad with ⟨wm7, rem7, hev7, hrem7, hExt7⟩
  have hrem7_k : rem6 - (90 + 180 * k) ≤ rem7 :=
    le_trans (Nat.sub_le_sub_left (Nat.add_le_add_left h1_pad 90) rem6) hrem7
  have h7_pres : ∀ a, a ≠ r.sPtr → a ≠ r.sIdx → a ≠ r.sTmp1 →
      ¬ (data0 + data.length ≤ a ∧ a < jb0 + k) → wm7 a = wm6 a := fun a hp hi ht har =>
    hExt7.2.2 a hp (by simp [hi, ht])
      (by
        rw [h6_p]
        exact fun ⟨h1_, h2_⟩ => har ⟨h1_, by
          simp only [List.length_replicate] at h2_; rw [hpad_end] at h2_; exact h2_⟩)
  have h7_jb : wm7 r.cjbStart = jb0 := by
    have hjb_lt : r.cjbStart < data0 + data.length := by
      have hs := hslots_lt r.cjbStart (by simp [SymEmitRegs.allSlots])
      dsimp only [data0]
      exact lt_of_lt_of_le hs (le_trans (Nat.le_add_right jb0 hdrLen) (Nat.le_add_right _ _))
    rw [h7_pres _ hne_14_27 hne_14_32 hne_14_47
        (fun ⟨h1_, _⟩ => absurd (lt_of_lt_of_le hjb_lt h1_) (lt_irrefl _))]
    dsimp only [wm6]; rw [Function.update_of_ne hne_14_31, h5_jb]
  have hev8 : evalMemStmt w R A u Dc (.copy r.sPtr r.cjbStart) wm7 om rem7 =
      some (Function.update wm7 r.sPtr jb0, om, rem7 - 24) := by
    simp [evalMemStmt, show ¬ rem7 < 24 by dsimp only [rem6] at hrem7_k; omega, h7_jb]
  set wm8 := Function.update wm7 r.sPtr jb0
  set rem8 := rem7 - 24
  have h8_pres_pad : ∀ a, a ∉ [r.sPtr, r.sPadLen, r.sIdx, r.sTmp1] →
      ¬ (data0 + data.length ≤ a ∧ a < jb0 + k) → wm8 a = wm5 a := by
    intro a ha har
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    dsimp only [wm8]
    rw [Function.update_of_ne ha.1, h7_pres a ha.1 ha.2.2.1 ha.2.2.2 har]
    dsimp only [wm6]
    exact Function.update_of_ne ha.2.1 _ _
  have h8_pres : ∀ a, a ∉ r.progScratch → ¬ (data0 ≤ a ∧ a < jb0 + k) → wm8 a = wm a := by
    intro a hna har
    simp only [SymEmitRegs.progScratch, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hna
    have hn_sc : a ∉ r.dataScratch := hna.2
    rw [h8_pres_pad a (by
      intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact hna.1.1 rfl
      · exact hna.1.2.2.2.2 rfl
      · exact hn_sc (by simp [SymEmitRegs.dataScratch])
      · exact hn_sc (by simp [SymEmitRegs.dataScratch]))
      (fun ⟨h1_, h2_⟩ => har ⟨by omega, h2_⟩)]
    exact h5_pres a hna.1.1 hna.1.2.1 hna.1.2.2.1 hna.1.2.2.2.1 hn_sc
      (fun ⟨h1_, h2_⟩ => har ⟨h1_, by omega⟩)
  have h8_not_d0 : ∀ x ∈ r.allSlots, ¬ (data0 ≤ x ∧ x < jb0 + k) := fun x hx ⟨h1_, _⟩ => by
    have := hslots_lt x hx; dsimp only [data0] at h1_; omega
  have h8_reg := symProg_pres_regs r hDisj h8_pres h8_not_d0
  have h8_dl : wm8 r.sDLen = data.length := by
    have hnot_dd : ¬ (data0 + data.length ≤ r.sDLen ∧ r.sDLen < jb0 + k) := fun ⟨h1_, h2_⟩ =>
      h8_not_d0 _ (allSlots_get_mem r 29) ⟨le_trans (Nat.le_add_right _ _) h1_, h2_⟩
    dsimp only [wm8]
    rw [Function.update_of_ne hne_29_27, h7_pres _ hne_29_27 hne_29_32 hne_29_47 hnot_dd]
    dsimp only [wm6]; rw [Function.update_of_ne hne_29_31, h5_dl]
  refine ⟨wm8, rem8, ?_, by dsimp only [rem8, rem6] at hrem7_k ⊢; omega, by simp [wm8],
    h8_reg.2.2.2.2.1.trans hS_v, h8_dl, h8_reg.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hS_nh,
    h8_reg.2.2.2.2.2.2.1.trans hS_clen, h8_reg.1.trans hS_c1,
    h8_reg.2.2.2.2.2.2.2.1.trans hS_tdc, h8_reg.2.2.2.2.2.2.2.2.1.trans hS_tlen,
    fun m hm_p => ?_, h8_pres_pad, h8_pres⟩
  · dsimp only [mSeqList]
    rw [evalMemStmt_seq_of_eq hev6 (Nat.sub_le _ _),
      evalMemStmt_seq_of_eq hev7 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev7), hev8]
  · have hne_p : data0 + data.length + m ≠ r.sPtr := by
      have := hslots_lt r.sPtr (by simp [SymEmitRegs.allSlots]); dsimp only [data0]; omega
    have hrep : m < (List.replicate (k - (hdrLen + data.length)) false).length := by simp [hm_p]
    have haddr : data0 + data.length + m = wm6 r.sPtr + m := by rw [h6_p]
    dsimp only [wm8]
    rw [Function.update_of_ne hne_p, haddr, hExt7.2.1 m hrep, List.getElem_replicate]
    rfl

private lemma evalMemStmt_mWriteSymProgBuf_post {w R A u : ℕ} {Dc : ℕ → ℕ}
    (r : SymEmitRegs) (hDisj : r.allSlots.Nodup) (hw : 4 ≤ w)
    (wm wm5 om : ℕ → ℕ) (k l vSymTM tblDc0 numHid : ℕ) (tmTbl data : List Bool) (jb0 : ℕ)
    (hl_w : l < w) (hk_w : k < 2 ^ w) (hv_w : vSymTM < 2 ^ w) (hnh_w : numHid < 2 ^ w)
    (htot_k : 3 * l + tmTbl.length + data.length ≤ k)
    (hS_c1 : wm r.c1 = 1) (hS_v : wm r.cvSymTM = vSymTM) (hS_k : wm r.ck = k)
    (hS_clen : wm r.clen = l) (hS_tdc : wm r.ctblDc = tblDc0)
    (hS_tlen : wm r.ctblLen = tmTbl.length) (hS_nh : wm r.sNumHid = numHid)
    (hDc_fit : tblDc0 + tmTbl.length ≤ R * A) (hDc_w : tblDc0 + tmTbl.length < 2 ^ w)
    (hDc_bits : ∀ m, (hm : m < tmTbl.length) → Dc (tblDc0 + m) = if tmTbl[m]'hm then 1 else 0)
    (hslots_lt : ∀ x ∈ r.allSlots, x < jb0) (hjb_w : jb0 + k < 2 ^ w)
    (h5_p : wm5 r.sPtr = jb0 + (3 * l + tmTbl.length) + data.length)
    (h5_dl : wm5 r.sDLen = data.length)
    (h5_tot : wm5 r.sTotLen = 3 * l + tmTbl.length + data.length)
    (h5_jb : wm5 r.cjbStart = jb0)
    (h5_data : ∀ m, (hm : m < data.length) →
      wm5 (jb0 + (3 * l + tmTbl.length) + m) = if data[m]'hm then 1 else 0)
    (h5_pres : ∀ a, a ≠ r.sPtr → a ≠ r.sDataStart → a ≠ r.sDLen → a ≠ r.sTotLen →
      a ∉ r.dataScratch → ¬ (jb0 + (3 * l + tmTbl.length) ≤ a ∧
          a < jb0 + (3 * l + tmTbl.length) + data.length) → wm5 a = wm a)
    (rem5 : ℕ) (hrem5 : 450 + 180 * k + 1400 * l + 260 * tmTbl.length ≤ rem5) :
    let jb := memSymProgBits k l vSymTM numHid tmTbl data
    ∃ wm12 rem12,
      evalMemStmt w R A u Dc
        (mSeqList
          [ .binOp .sub r.sPadLen r.ck r.sTotLen,
            mEmitRepBit r.sPtr r.sPadLen r.c1 r.sIdx r.sTmp1 0,
            .copy r.sPtr r.cjbStart,
            mEmitBitsBE r.sPtr r.cvSymTM r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
            mEmitBitsBE r.sPtr r.sDLen r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
            mEmitBitsBE r.sPtr r.sNumHid r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
            mCopyDescrSlice r.sPtr r.ctblDc r.ctblLen r.c1 r.sIdx r.sTmp1 r.sTmp2 ])
        wm5 om rem5 = some (wm12, om, rem12) ∧
      rem5 - (450 + 180 * k + 1400 * l + 260 * tmTbl.length) ≤ rem12 ∧
      (∀ m, (hm : m < k) → wm12 (jb0 + m) =
        if jb[m]'(by rw [memSymProgBits_length htot_k]; exact hm) then 1 else 0) ∧
      (∀ a, a ∉ r.progScratch → ¬ (jb0 ≤ a ∧ a < jb0 + k) → wm12 a = wm a) := by
  intro jb
  set hdrLen := 3 * l + tmTbl.length
  have hpad := evalMemStmt_mWriteSymProgBuf_pad (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r hDisj hw wm wm5 om k l vSymTM tblDc0 numHid tmTbl data jb0 hk_w htot_k hS_c1 hS_v
    hS_k hS_clen hS_tdc hS_tlen hS_nh hslots_lt hjb_w h5_p h5_dl h5_tot h5_jb h5_pres
    rem5 (by omega)
  rcases hpad with ⟨wm8, rem8, hevPad, hrem8, h8_p, h8_v, h8_dl, h8_nh, h8_l, h8_1,
    h8_tdc, h8_tl, h8_zero, h8_pres_pad, h8_pres⟩
  have hHdrRes := evalMemStmt_mWriteSymProgHdr (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r hDisj hw wm8 om jb0 l vSymTM data.length numHid tblDc0 tmTbl
    hl_w hv_w (by omega) hnh_w h8_p h8_v h8_dl h8_nh h8_l h8_1 h8_tdc h8_tl
    hDc_fit hDc_w hDc_bits hslots_lt (by omega) rem8 (by omega)
  rcases hHdrRes with ⟨wm12, rem12, hevHdr, hrem12, hHdr⟩
  have hHdr_len : ((memBitsBE l vSymTM ++ memBitsBE l data.length ++ memBitsBE l numHid ++
      tmTbl)).length = hdrLen := by
    simp [hdrLen, memBitsBE]; omega
  refine ⟨wm12, rem12, ?_, ?_, fun m hm => ?_, fun a ha har => ?_⟩
  · exact evalMemStmt_mSeqList_append _ _ (by simp) (by simp) hevPad hevHdr
  · omega
  · by_cases hm_hdr : m < hdrLen
    · have hm_e := hHdr.2.1 m (by rwa [hHdr_len])
      rw [h8_p] at hm_e
      rw [hm_e]
      exact congrArg (fun b => if b then 1 else 0)
        (memSymProgBits_getElem_hdr k l vSymTM numHid tmTbl data htot_k m hm_hdr).symm
    · have hnot_hdr : ¬ (jb0 + 0 ≤ jb0 + m ∧ jb0 + m < jb0 + hdrLen) := by omega
      have hne_p : jb0 + m ≠ r.sPtr := by
        have := hslots_lt r.sPtr (by simp [SymEmitRegs.allSlots]); omega
      have hne_sc : jb0 + m ∉ [r.sIdx, r.sTmp1, r.sTmp2] := by
        intro h
        have := hslots_lt (jb0 + m) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h <;> rw [h] <;> simp [SymEmitRegs.allSlots])
        omega
      rw [hHdr.2.2 (jb0 + m) hne_p hne_sc (by rw [h8_p, hHdr_len]; exact hnot_hdr)]
      by_cases hm_data : m < hdrLen + data.length
      · have hk_d : m - hdrLen < data.length := by omega
        have hne_pad4 : jb0 + m ∉ [r.sPtr, r.sPadLen, r.sIdx, r.sTmp1] := by
          intro h
          have := hslots_lt (jb0 + m) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h | h | h <;> rw [h] <;> simp [SymEmitRegs.allSlots])
          omega
        have hnot_tail : ¬ (jb0 + (3 * l + tmTbl.length) + data.length ≤ jb0 + m ∧
            jb0 + m < jb0 + k) := by
          clear hHdr h8_pres h8_pres_pad h8_zero hevPad hevHdr; dsimp only [hdrLen] at *; omega
        have hbit := memSymProgBits_getElem_data k l vSymTM numHid tmTbl data htot_k m
          (by dsimp only [hdrLen] at hm_hdr; omega) (by dsimp only [hdrLen] at hm_data; omega)
        have haddr : jb0 + m = jb0 + (3 * l + tmTbl.length) + (m - hdrLen) := by
          dsimp only [hdrLen]; omega
        rw [h8_pres_pad _ hne_pad4 hnot_tail, haddr, h5_data (m - hdrLen) hk_d]
        exact congrArg (fun b => if b then 1 else 0) hbit.symm
      · have hk_p : m - (hdrLen + data.length) < k - (3 * l + tmTbl.length + data.length) := by
          dsimp only [hdrLen] at *; omega
        have haddr : jb0 + m = jb0 + (3 * l + tmTbl.length) + data.length +
            (m - (hdrLen + data.length)) := by dsimp only [hdrLen]; omega
        have hbit := memSymProgBits_getElem_pad k l vSymTM numHid tmTbl data htot_k m
          (by dsimp only [hdrLen] at hm_data; omega) hm
        rw [haddr, h8_zero _ hk_p]
        exact congrArg (fun b => if b then 1 else 0) hbit.symm
  · have hne_p : a ≠ r.sPtr := fun h => ha (by simp [h, SymEmitRegs.progScratch])
    have hne_sc : a ∉ [r.sIdx, r.sTmp1, r.sTmp2] := fun h => ha (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp [SymEmitRegs.progScratch, SymEmitRegs.dataScratch])
    rw [hHdr.2.2 a hne_p hne_sc
      (by rw [h8_p, hHdr_len]; exact fun ⟨h1_, h2_⟩ =>
        har ⟨h1_, by dsimp only [hdrLen] at h2_; omega⟩)]
    exact h8_pres a ha (fun ⟨h1_, h2_⟩ => har ⟨le_trans (Nat.le_add_right jb0 _) h1_, h2_⟩)

private lemma buf_rem5_need {l k tLen cA prod rem rem5 : ℕ}
    (hcA : 1400 * l ≤ cA)
    (hrem : 1500 + 180 * k + 260 * tLen + (cA + prod) ≤ rem)
    (hrem5 : rem - (1050 + prod) ≤ rem5) :
    450 + 180 * k + 1400 * l + 260 * tLen ≤ rem5 := by omega

private lemma buf_rem12_le {l k tLen cA prod rem rem5 rem12 : ℕ}
    (hcA : 1400 * l ≤ cA)
    (hrem : 1500 + 180 * k + 260 * tLen + (cA + prod) ≤ rem)
    (hrem5 : rem - (1050 + prod) ≤ rem5)
    (hrem12 : rem5 - (450 + 180 * k + 1400 * l + 260 * tLen) ≤ rem12) :
    rem - (1500 + 180 * k + 260 * tLen + (cA + prod)) ≤ rem12 := by omega

lemma evalMemStmt_mWriteSymProgBuf {w R A u : ℕ} {Dc : ℕ → ℕ}
    (r : SymEmitRegs) (hDisj : r.allSlots.Nodup) (hw : 4 ≤ w)
    (wm om : ℕ → ℕ)
    (k l vSymTM tblDc0 numHid numIn x0 nNodes ts0 nLib lib0 : ℕ)
    (nG gs0 : Fin nLib → ℕ)
    (gs : (i : Fin nLib) → Fin (nG i) → ℕ × ℕ × Bool × Bool × Bool × Bool)
    (nOps ops0 : ℕ) (ops : Fin nOps → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (args : (i : Fin nOps) → Fin (ops i).2.2.2.2.2.1 → ℕ × ℕ)
    (xIn : Fin numIn → Bool) (nodes : Fin nNodes → ℕ × ℕ × ℕ)
    (tmTbl : List Bool) (jb0 : ℕ)
    (hl_w : l < w) (hk_w : k < 2 ^ w) (hv_w : vSymTM < 2 ^ w) (hnh_w : numHid < 2 ^ w)
    (htot_k : 3 * l + tmTbl.length +
      (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length ≤ k)
    (hS_c1 : wm r.c1 = 1) (hS_c2 : wm r.c2 = 2) (hS_c3 : wm r.c3 = 3)
    (hS_c6 : wm r.c6 = 6) (hS_c7 : wm r.c7 = 7)
    (hS_v : wm r.cvSymTM = vSymTM) (hS_k : wm r.ck = k) (hS_clen : wm r.clen = l)
    (hS_hdr : wm r.chdrLen = 3 * l + tmTbl.length)
    (hS_tdc : wm r.ctblDc = tblDc0) (hS_tlen : wm r.ctblLen = tmTbl.length)
    (hS_jb : wm r.cjbStart = jb0)
    (hS_nh : wm r.sNumHid = numHid)
    (hS_x0 : wm r.sxInStart = x0) (hS_ni : wm r.snumIn = numIn)
    (hS_ts : wm r.strieStart = ts0) (hS_nc : wm r.strieCount = nNodes)
    (hS_lib : wm r.slibStart = lib0) (hS_lc : wm r.slibCount = nLib)
    (hS_ops : wm r.sopsStart = ops0) (hS_oc : wm r.sopsCount = nOps)
    (hDc_fit : tblDc0 + tmTbl.length ≤ R * A) (hDc_w : tblDc0 + tmTbl.length < 2 ^ w)
    (hDc_bits : ∀ m, (hm : m < tmTbl.length) → Dc (tblDc0 + m) = if tmTbl[m]'hm then 1 else 0)
    (hx_w : x0 + numIn < 2 ^ w)
    (hts_w : ts0 + 3 * nNodes < 2 ^ w)
    (hnodes_w : ∀ i : Fin nNodes, (nodes i).2.1 < 2 ^ w ∧ (nodes i).2.2 < 2 ^ w)
    (hlib_w : lib0 + 2 * nLib < 2 ^ w)
    (hgs_w : ∀ i : Fin nLib, gs0 i + 6 * nG i < 2 ^ w)
    (hgs_in_w : ∀ (i : Fin nLib) (j : Fin (nG i)),
      (gs i j).1 < 2 ^ w ∧ (gs i j).2.1 < 2 ^ w)
    (hops_w : ops0 + 7 * nOps < 2 ^ w)
    (hargs_w : ∀ i : Fin nOps, (ops i).2.2.2.2.2.2 + 2 * (ops i).2.2.2.2.2.1 < 2 ^ w)
    (hfields_w : ∀ i : Fin nOps,
      (ops i).2.1 < 2 ^ w ∧ (ops i).2.2.2.1 < 2 ^ w ∧
      (if (ops i).1 = 0 then (ops i).2.2.1 < 2
        else (ops i).2.2.1 < 2 ^ w ∧ (ops i).2.2.2.2.1 < 2 ^ w) ∧
      ∀ j : Fin (ops i).2.2.2.2.2.1, (args i j).1 < 2 ^ w ∧ (args i j).2 < 2 ^ w)
    (hx_bits : ∀ m, (hm : m < numIn) → wm (x0 + m) = if xIn ⟨m, hm⟩ then 1 else 0)
    (hnodes_mem : ∀ i : Fin nNodes,
      wm (ts0 + 3 * i.val) = (nodes i).1 ∧
      wm (ts0 + 3 * i.val + 1) = (nodes i).2.1 ∧
      wm (ts0 + 3 * i.val + 2) = (nodes i).2.2)
    (hlib_mem : ∀ i : Fin nLib,
      wm (lib0 + 2 * i.val) = nG i ∧ wm (lib0 + 2 * i.val + 1) = gs0 i)
    (hgs_mem : ∀ (i : Fin nLib) (j : Fin (nG i)),
      wm (gs0 i + 6 * j.val) = (gs i j).1 ∧
      wm (gs0 i + 6 * j.val + 1) = (gs i j).2.1 ∧
      wm (gs0 i + 6 * j.val + 2) = (if (gs i j).2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 3) = (if (gs i j).2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 4) = (if (gs i j).2.2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 5) = (if (gs i j).2.2.2.2.2 then 1 else 0))
    (hops_mem : ∀ i : Fin nOps,
      wm (ops0 + 7 * i.val) = (ops i).1 ∧
      wm (ops0 + 7 * i.val + 1) = (ops i).2.1 ∧
      wm (ops0 + 7 * i.val + 2) = (ops i).2.2.1 ∧
      wm (ops0 + 7 * i.val + 3) = (ops i).2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 4) = (ops i).2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 5) = (ops i).2.2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 6) = (ops i).2.2.2.2.2.2)
    (hargs_mem : ∀ (i : Fin nOps) (j : Fin (ops i).2.2.2.2.2.1),
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2)
    (hslots_lt : ∀ x ∈ r.allSlots, x < jb0)
    (hx_disj : ∀ m < numIn, x0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ x0 + m ∧ x0 + m < jb0 + k))
    (hts_disj : ∀ m < 3 * nNodes, ts0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ ts0 + m ∧ ts0 + m < jb0 + k))
    (hlib_disj : ∀ m < 2 * nLib, lib0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ lib0 + m ∧ lib0 + m < jb0 + k))
    (hgs_disj : ∀ (i : Fin nLib) (m : ℕ), m < 6 * nG i →
      gs0 i + m ∉ r.allSlots ∧ ¬ (jb0 ≤ gs0 i + m ∧ gs0 i + m < jb0 + k))
    (hops_disj : ∀ m < 7 * nOps, ops0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ ops0 + m ∧ ops0 + m < jb0 + k))
    (hargs_disj : ∀ (i : Fin nOps) (m : ℕ), m < 2 * (ops i).2.2.2.2.2.1 →
      (ops i).2.2.2.2.2.2 + m ∉ r.allSlots ∧
      ¬ (jb0 ≤ (ops i).2.2.2.2.2.2 + m ∧ (ops i).2.2.2.2.2.2 + m < jb0 + k))
    (hjb_w : jb0 + k < 2 ^ w)
    (rem : ℕ)
    (hrem : 1500 + 180 * k + 260 * tmTbl.length + (100 * w + 1500 * l + 1500) *
      (2 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) + nOps +
        (∑ i : Fin nOps, (ops i).2.2.2.2.2.1)) ≤ rem) :
    let data := memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args
    let jb := memSymProgBits k l vSymTM numHid tmTbl data
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mWriteSymProgBuf r) wm om rem = some (wm', om, rem') ∧
      rem - (1500 + 180 * k + 260 * tmTbl.length + (100 * w + 1500 * l + 1500) *
        (2 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) + nOps +
          (∑ i : Fin nOps, (ops i).2.2.2.2.2.1))) ≤ rem' ∧
      (∀ m, (hm : m < k) → wm' (jb0 + m) =
        if jb[m]'(by rw [memSymProgBits_length htot_k]; exact hm) then 1 else 0) ∧
      (∀ a, a ∉ r.progScratch → ¬ (jb0 ≤ a ∧ a < jb0 + k) → wm' a = wm a) := by
  intro data jb
  set cntS := 1 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) + nOps +
    (∑ i : Fin nOps, (ops i).2.2.2.2.2.1)
  set cA := 100 * w + 1500 * l + 1500
  have hmulA : cA * (2 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) + nOps +
      (∑ i : Fin nOps, (ops i).2.2.2.2.2.1)) = cA + cA * cntS := by
    rw [show 2 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) + nOps +
        (∑ i : Fin nOps, (ops i).2.2.2.2.2.1) = 1 + cntS by dsimp only [cntS]; omega,
      Nat.mul_add, Nat.mul_one]
  have hpre := evalMemStmt_mWriteSymProgBuf_prefix (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r hDisj hw wm om l numHid numIn x0 nNodes ts0 nLib lib0 nG gs0 gs nOps ops0
    ops args xIn nodes tmTbl jb0 k hl_w hnh_w htot_k hS_c1 hS_c2 hS_c3 hS_c6 hS_c7 hS_clen
    hS_hdr hS_jb hS_nh hS_x0 hS_ni hS_ts hS_nc hS_lib hS_lc hS_ops hS_oc hx_w hts_w hnodes_w
    hlib_w hgs_w hgs_in_w hops_w hargs_w hfields_w hx_bits hnodes_mem hlib_mem hgs_mem hops_mem
    hargs_mem hslots_lt hx_disj hts_disj hlib_disj hgs_disj hops_disj hargs_disj hjb_w rem
    (by rw [hmulA] at hrem; change 1100 + cA * cntS ≤ rem; omega)
  rcases hpre with ⟨wm5, rem5, hev5, hrem5, h5_p, h5_dl, h5_tot, h5_jb, h5_data, h5_pres⟩
  have hrem_exp : 1500 + 180 * k + 260 * tmTbl.length + (cA + cA * cntS) ≤ rem := by
    rw [hmulA] at hrem; exact hrem
  have hrem5' : rem - (1050 + cA * cntS) ≤ rem5 := hrem5
  have h2 : 1400 * l ≤ cA := by dsimp only [cA]; omega
  have hrem5_need : 450 + 180 * k + 1400 * l + 260 * tmTbl.length ≤ rem5 :=
    buf_rem5_need h2 hrem_exp hrem5'
  have hpost := evalMemStmt_mWriteSymProgBuf_post (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r hDisj hw wm wm5 om k l vSymTM tblDc0 numHid tmTbl data jb0 hl_w hk_w hv_w hnh_w
    htot_k hS_c1 hS_v hS_k hS_clen hS_tdc hS_tlen hS_nh hDc_fit hDc_w hDc_bits hslots_lt
    hjb_w h5_p h5_dl h5_tot h5_jb h5_data h5_pres rem5 hrem5_need
  rcases hpost with ⟨wm12, rem12, hevPost, hrem12, hm_bits, h_oth⟩
  refine ⟨wm12, rem12, ?_, ?_, hm_bits, h_oth⟩
  · dsimp only [mWriteSymProgBuf]
    exact evalMemStmt_mSeqList_append _ _ (by simp) (by simp) hev5 hevPost
  · rw [hmulA]
    exact buf_rem12_le h2 hrem_exp hrem5' hrem12

lemma evalMemStmt_mEmitSymProgJob {w R A u : ℕ} {Dc : ℕ → ℕ}
    (r : SymEmitRegs) (hDisj : r.allSlots.Nodup) (hw : 4 ≤ w)
    (u16 : ℕ) (hu16 : u16 = u / 16) (h2u16 : 2 * u16 < 2 ^ w)
    (hRu16 : R * (u16 + 1) < 2 ^ w) (hR_pos : 0 < R)
    (st : ℕ × ℕ × (ℕ → ℕ → Bool))
    (wm om : ℕ → ℕ)
    (k l vSymTM tblDc0 numHid numIn x0 nNodes ts0 nLib lib0 : ℕ)
    (nG gs0 : Fin nLib → ℕ)
    (gs : (i : Fin nLib) → Fin (nG i) → ℕ × ℕ × Bool × Bool × Bool × Bool)
    (nOps ops0 : ℕ) (ops : Fin nOps → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (args : (i : Fin nOps) → Fin (ops i).2.2.2.2.2.1 → ℕ × ℕ)
    (xIn : Fin numIn → Bool) (nodes : Fin nNodes → ℕ × ℕ × ℕ)
    (tmTbl : List Bool) (jb0 : ℕ)
    (hl_w : l < w) (hk_w : k < 2 ^ w) (hv_w : vSymTM < 2 ^ w) (hnh_w : numHid < 2 ^ w)
    (htot_k : 3 * l + tmTbl.length +
      (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length ≤ k)
    (hst_p : st.1 < R) (hst_pos : st.2.1 ≤ u16) (hk_u : 1 + w + k ≤ u16)
    (hfit_step : (packJobsStep w u16 st (memSymProgBits k l vSymTM numHid tmTbl
      (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args))).1 < R)
    (hS_c1 : wm r.c1 = 1) (hS_c2 : wm r.c2 = 2) (hS_c3 : wm r.c3 = 3)
    (hS_c6 : wm r.c6 = 6) (hS_c7 : wm r.c7 = 7)
    (hS_w : wm r.cw = w) (hS_u16 : wm r.cu16 = u16) (hS_R : wm r.cr = R)
    (hS_v : wm r.cvSymTM = vSymTM) (hS_k : wm r.ck = k) (hS_clen : wm r.clen = l)
    (hS_hdr : wm r.chdrLen = 3 * l + tmTbl.length)
    (hS_tdc : wm r.ctblDc = tblDc0) (hS_tlen : wm r.ctblLen = tmTbl.length)
    (hS_jb : wm r.cjbStart = jb0)
    (hS_proc : wm r.sProc = st.1) (hS_pos : wm r.sPos = st.2.1)
    (hS_oa : wm r.sOutAddr = st.1 + R * st.2.1)
    (hS_nh : wm r.sNumHid = numHid)
    (hS_x0 : wm r.sxInStart = x0) (hS_ni : wm r.snumIn = numIn)
    (hS_ts : wm r.strieStart = ts0) (hS_nc : wm r.strieCount = nNodes)
    (hS_lib : wm r.slibStart = lib0) (hS_lc : wm r.slibCount = nLib)
    (hS_ops : wm r.sopsStart = ops0) (hS_oc : wm r.sopsCount = nOps)
    (hom : ∀ p < R, ∀ b < u16, om (p + R * b) = if st.2.2 p b then 1 else 0)
    (hDc_fit : tblDc0 + tmTbl.length ≤ R * A) (hDc_w : tblDc0 + tmTbl.length < 2 ^ w)
    (hDc_bits : ∀ m, (hm : m < tmTbl.length) → Dc (tblDc0 + m) = if tmTbl[m]'hm then 1 else 0)
    (hx_w : x0 + numIn < 2 ^ w)
    (hts_w : ts0 + 3 * nNodes < 2 ^ w)
    (hnodes_w : ∀ i : Fin nNodes, (nodes i).2.1 < 2 ^ w ∧ (nodes i).2.2 < 2 ^ w)
    (hlib_w : lib0 + 2 * nLib < 2 ^ w)
    (hgs_w : ∀ i : Fin nLib, gs0 i + 6 * nG i < 2 ^ w)
    (hgs_in_w : ∀ (i : Fin nLib) (j : Fin (nG i)),
      (gs i j).1 < 2 ^ w ∧ (gs i j).2.1 < 2 ^ w)
    (hops_w : ops0 + 7 * nOps < 2 ^ w)
    (hargs_w : ∀ i : Fin nOps, (ops i).2.2.2.2.2.2 + 2 * (ops i).2.2.2.2.2.1 < 2 ^ w)
    (hfields_w : ∀ i : Fin nOps,
      (ops i).2.1 < 2 ^ w ∧ (ops i).2.2.2.1 < 2 ^ w ∧
      (if (ops i).1 = 0 then (ops i).2.2.1 < 2
        else (ops i).2.2.1 < 2 ^ w ∧ (ops i).2.2.2.2.1 < 2 ^ w) ∧
      ∀ j : Fin (ops i).2.2.2.2.2.1, (args i j).1 < 2 ^ w ∧ (args i j).2 < 2 ^ w)
    (hx_bits : ∀ m, (hm : m < numIn) → wm (x0 + m) = if xIn ⟨m, hm⟩ then 1 else 0)
    (hnodes_mem : ∀ i : Fin nNodes,
      wm (ts0 + 3 * i.val) = (nodes i).1 ∧
      wm (ts0 + 3 * i.val + 1) = (nodes i).2.1 ∧
      wm (ts0 + 3 * i.val + 2) = (nodes i).2.2)
    (hlib_mem : ∀ i : Fin nLib,
      wm (lib0 + 2 * i.val) = nG i ∧ wm (lib0 + 2 * i.val + 1) = gs0 i)
    (hgs_mem : ∀ (i : Fin nLib) (j : Fin (nG i)),
      wm (gs0 i + 6 * j.val) = (gs i j).1 ∧
      wm (gs0 i + 6 * j.val + 1) = (gs i j).2.1 ∧
      wm (gs0 i + 6 * j.val + 2) = (if (gs i j).2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 3) = (if (gs i j).2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 4) = (if (gs i j).2.2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 5) = (if (gs i j).2.2.2.2.2 then 1 else 0))
    (hops_mem : ∀ i : Fin nOps,
      wm (ops0 + 7 * i.val) = (ops i).1 ∧
      wm (ops0 + 7 * i.val + 1) = (ops i).2.1 ∧
      wm (ops0 + 7 * i.val + 2) = (ops i).2.2.1 ∧
      wm (ops0 + 7 * i.val + 3) = (ops i).2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 4) = (ops i).2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 5) = (ops i).2.2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 6) = (ops i).2.2.2.2.2.2)
    (hargs_mem : ∀ (i : Fin nOps) (j : Fin (ops i).2.2.2.2.2.1),
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2)
    (hslots_lt : ∀ x ∈ r.allSlots, x < jb0)
    (hx_disj : ∀ m < numIn, x0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ x0 + m ∧ x0 + m < jb0 + k))
    (hts_disj : ∀ m < 3 * nNodes, ts0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ ts0 + m ∧ ts0 + m < jb0 + k))
    (hlib_disj : ∀ m < 2 * nLib, lib0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ lib0 + m ∧ lib0 + m < jb0 + k))
    (hgs_disj : ∀ (i : Fin nLib) (m : ℕ), m < 6 * nG i →
      gs0 i + m ∉ r.allSlots ∧ ¬ (jb0 ≤ gs0 i + m ∧ gs0 i + m < jb0 + k))
    (hops_disj : ∀ m < 7 * nOps, ops0 + m ∉ r.allSlots ∧ ¬ (jb0 ≤ ops0 + m ∧ ops0 + m < jb0 + k))
    (hargs_disj : ∀ (i : Fin nOps) (m : ℕ), m < 2 * (ops i).2.2.2.2.2.1 →
      (ops i).2.2.2.2.2.2 + m ∉ r.allSlots ∧
      ¬ (jb0 ≤ (ops i).2.2.2.2.2.2 + m ∧ (ops i).2.2.2.2.2.2 + m < jb0 + k))
    (hjb_w : jb0 + k < 2 ^ w)
    (rem : ℕ)
    (hrem : 2400 + 400 * w + 580 * k + 260 * tmTbl.length + (100 * w + 1500 * l + 1500) *
      (2 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) + nOps +
        (∑ i : Fin nOps, (ops i).2.2.2.2.2.1)) ≤ rem) :
    let data := memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args
    let jb := memSymProgBits k l vSymTM numHid tmTbl data
    let st' := packJobsStep w u16 st jb
    ∃ wm' om' rem',
      evalMemStmt w R A u Dc (mEmitSymProgJob r) wm om rem = some (wm', om', rem') ∧
      rem - (2400 + 400 * w + 580 * k + 260 * tmTbl.length + (100 * w + 1500 * l + 1500) *
        (2 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) + nOps +
          (∑ i : Fin nOps, (ops i).2.2.2.2.2.1))) ≤ rem' ∧
      wm' r.sProc = st'.1 ∧ wm' r.sPos = st'.2.1 ∧ wm' r.sOutAddr = st'.1 + R * st'.2.1 ∧
      (∀ a, a ∉ r.jobScratch → ¬ (jb0 ≤ a ∧ a < jb0 + k) → wm' a = wm a) ∧
      (∀ p < R, ∀ b < u16, om' (p + R * b) = if st'.2.2 p b then 1 else 0) := by
  intro data jb st'
  have hInj : Function.Injective r.allSlots.get := List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 50, i ≠ j → r.allSlots.get i ≠ r.allSlots.get j :=
    fun i j hij => hInj.ne hij
  have hw_buf := evalMemStmt_mWriteSymProgBuf (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r hDisj hw wm om k l vSymTM tblDc0 numHid numIn x0 nNodes ts0 nLib lib0 nG gs0 gs nOps ops0
    ops args xIn nodes tmTbl jb0 hl_w hk_w hv_w hnh_w htot_k hS_c1 hS_c2 hS_c3 hS_c6 hS_c7 hS_v
    hS_k hS_clen hS_hdr hS_tdc hS_tlen hS_jb hS_nh hS_x0 hS_ni hS_ts hS_nc hS_lib hS_lc hS_ops
    hS_oc hDc_fit hDc_w hDc_bits hx_w hts_w hnodes_w hlib_w hgs_w hgs_in_w hops_w hargs_w
    hfields_w hx_bits hnodes_mem hlib_mem hgs_mem hops_mem hargs_mem hslots_lt hx_disj hts_disj
    hlib_disj hgs_disj hops_disj hargs_disj hjb_w rem (by omega)
  rcases hw_buf with ⟨wm1, rem1, hev1, hrem1, hjb_mem, h1_pres⟩
  have hjb_len : jb.length = k := memSymProgBits_length htot_k
  have hD_job : [r.sProc, r.sPos, r.sOutAddr, r.cjbStart, r.ck, r.cw, r.cu16, r.cr, r.c1,
      r.sIdx, r.sTmp1, r.sTmp2, r.sTmp3].Nodup :=
    nodup_get_fin hDisj 50 rfl [15, 16, 17, 14, 9, 5, 6, 7, 0, 32, 47, 48, 49] (by decide)
  have h_not_sc : ∀ x ∈ [r.sProc, r.sPos, r.sOutAddr, r.cjbStart, r.ck, r.cw, r.cu16, r.cr, r.c1],
      x ∉ r.progScratch := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact allSlots_get_not_mem_progScratch r hDisj 15 (by decide)
    · exact allSlots_get_not_mem_progScratch r hDisj 16 (by decide)
    · exact allSlots_get_not_mem_progScratch r hDisj 17 (by decide)
    · exact allSlots_get_not_mem_progScratch r hDisj 14 (by decide)
    · exact allSlots_get_not_mem_progScratch r hDisj 9 (by decide)
    · exact allSlots_get_not_mem_progScratch r hDisj 5 (by decide)
    · exact allSlots_get_not_mem_progScratch r hDisj 6 (by decide)
    · exact allSlots_get_not_mem_progScratch r hDisj 7 (by decide)
    · exact allSlots_get_not_mem_progScratch r hDisj 0 (by decide)
  have hj_lt : ∀ x ∈ [r.sProc, r.sPos, r.sOutAddr, r.cjbStart, r.ck, r.cw, r.cu16, r.cr, r.c1],
      wm1 x = wm x := fun x hx =>
    h1_pres x (h_not_sc x hx) (by
      have hlt : x < jb0 := hslots_lt x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [SymEmitRegs.allSlots])
      omega)
  have hj_job := evalMemStmt_mEmitSerializedJob (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r.sProc r.sPos r.sOutAddr r.cjbStart r.ck r.cw r.cu16 r.cr r.c1
    r.sIdx r.sTmp1 r.sTmp2 r.sTmp3 hD_job (by omega) u16 hu16 h2u16 hRu16 hR_pos st jb hst_p
    hst_pos hfit_step (by rw [hjb_len]; exact hk_u) (by rw [hjb_len]; exact hk_w) wm1 om jb0
    (fun m hm => by
      rw [hjb_len] at hm
      intro hmem
      have hlt := hslots_lt (jb0 + m) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp [h, SymEmitRegs.allSlots])
      omega)
    (fun m hm => hjb_mem m (by rwa [← hjb_len]))
    (by rw [hjb_len]; exact hjb_w)
    (by rw [hj_lt _ (by simp), hS_proc]) (by rw [hj_lt _ (by simp), hS_pos])
    (by rw [hj_lt _ (by simp), hS_oa]) (by rw [hj_lt _ (by simp), hS_jb])
    (by rw [hj_lt _ (by simp), hjb_len, hS_k]) (by rw [hj_lt _ (by simp), hS_w])
    (by rw [hj_lt _ (by simp), hS_u16]) (by rw [hj_lt _ (by simp), hS_R])
    (by rw [hj_lt _ (by simp), hS_c1]) hom rem1 (by rw [hjb_len]; omega)
  rcases hj_job with ⟨wm2, om2, rem2, hev2, hrem2, h2_p, h2_pos, h2_oa, h2_oth, h2_om⟩
  refine ⟨wm2, om2, rem2, ?_, ?_, h2_p, h2_pos, h2_oa, fun a ha har => ?_, h2_om⟩
  · dsimp only [mEmitSymProgJob]
    rw [evalMemStmt_mSeqList_cons (by simp) hev1 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev1),
      evalMemStmt_mSeqList_singleton, hev2]
  · rw [hjb_len] at hrem2; omega
  · simp only [SymEmitRegs.jobScratch, List.mem_append, List.mem_cons, not_or] at ha
    have ha_not : a ∉ [r.sProc, r.sPos, r.sOutAddr, r.sIdx, r.sTmp1, r.sTmp2, r.sTmp3] := by
      intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ha.1.1 rfl
      · exact ha.1.2.1 rfl
      · exact ha.1.2.2.1 rfl
      · exact ha.2 (by simp [SymEmitRegs.progScratch, SymEmitRegs.dataScratch])
      · exact ha.2 (by simp [SymEmitRegs.progScratch, SymEmitRegs.dataScratch])
      · exact ha.2 (by simp [SymEmitRegs.progScratch, SymEmitRegs.dataScratch])
      · exact ha.1.2.2.2.1 rfl
    rw [h2_oth a ha_not, h1_pres a ha.2 har]

lemma evalMemStmt_mWriteSymProgBufTight {w R A u : ℕ} {Dc : ℕ → ℕ}
    (r : SymEmitRegs) (hDisj : r.allSlots.Nodup) (hw : 4 ≤ w)
    (wm om : ℕ → ℕ)
    (l vSymTM tblDc0 numHid numIn x0 nNodes ts0 nLib lib0 : ℕ)
    (nG gs0 : Fin nLib → ℕ)
    (gs : (i : Fin nLib) → Fin (nG i) → ℕ × ℕ × Bool × Bool × Bool × Bool)
    (nOps ops0 : ℕ) (ops : Fin nOps → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (args : (i : Fin nOps) → Fin (ops i).2.2.2.2.2.1 → ℕ × ℕ)
    (xIn : Fin numIn → Bool) (nodes : Fin nNodes → ℕ × ℕ × ℕ)
    (tmTbl : List Bool) (jb0 : ℕ)
    (hl_w : l < w) (hv_w : vSymTM < 2 ^ w) (hnh_w : numHid < 2 ^ w)
    (htot_w : 3 * l + tmTbl.length +
      (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length < 2 ^ w)
    (hS_c1 : wm r.c1 = 1) (hS_c2 : wm r.c2 = 2) (hS_c3 : wm r.c3 = 3)
    (hS_c6 : wm r.c6 = 6) (hS_c7 : wm r.c7 = 7)
    (hS_v : wm r.cvSymTM = vSymTM) (hS_clen : wm r.clen = l)
    (hS_hdr : wm r.chdrLen = 3 * l + tmTbl.length)
    (hS_tdc : wm r.ctblDc = tblDc0) (hS_tlen : wm r.ctblLen = tmTbl.length)
    (hS_jb : wm r.cjbStart = jb0)
    (hS_nh : wm r.sNumHid = numHid)
    (hS_x0 : wm r.sxInStart = x0) (hS_ni : wm r.snumIn = numIn)
    (hS_ts : wm r.strieStart = ts0) (hS_nc : wm r.strieCount = nNodes)
    (hS_lib : wm r.slibStart = lib0) (hS_lc : wm r.slibCount = nLib)
    (hS_ops : wm r.sopsStart = ops0) (hS_oc : wm r.sopsCount = nOps)
    (hDc_fit : tblDc0 + tmTbl.length ≤ R * A) (hDc_w : tblDc0 + tmTbl.length < 2 ^ w)
    (hDc_bits : ∀ m, (hm : m < tmTbl.length) → Dc (tblDc0 + m) = if tmTbl[m]'hm then 1 else 0)
    (hx_w : x0 + numIn < 2 ^ w)
    (hts_w : ts0 + 3 * nNodes < 2 ^ w)
    (hnodes_w : ∀ i : Fin nNodes, (nodes i).2.1 < 2 ^ w ∧ (nodes i).2.2 < 2 ^ w)
    (hlib_w : lib0 + 2 * nLib < 2 ^ w)
    (hgs_w : ∀ i : Fin nLib, gs0 i + 6 * nG i < 2 ^ w)
    (hgs_in_w : ∀ (i : Fin nLib) (j : Fin (nG i)),
      (gs i j).1 < 2 ^ w ∧ (gs i j).2.1 < 2 ^ w)
    (hops_w : ops0 + 7 * nOps < 2 ^ w)
    (hargs_w : ∀ i : Fin nOps, (ops i).2.2.2.2.2.2 + 2 * (ops i).2.2.2.2.2.1 < 2 ^ w)
    (hfields_w : ∀ i : Fin nOps,
      (ops i).2.1 < 2 ^ w ∧ (ops i).2.2.2.1 < 2 ^ w ∧
      (if (ops i).1 = 0 then (ops i).2.2.1 < 2
        else (ops i).2.2.1 < 2 ^ w ∧ (ops i).2.2.2.2.1 < 2 ^ w) ∧
      ∀ j : Fin (ops i).2.2.2.2.2.1, (args i j).1 < 2 ^ w ∧ (args i j).2 < 2 ^ w)
    (hx_bits : ∀ m, (hm : m < numIn) → wm (x0 + m) = if xIn ⟨m, hm⟩ then 1 else 0)
    (hnodes_mem : ∀ i : Fin nNodes,
      wm (ts0 + 3 * i.val) = (nodes i).1 ∧
      wm (ts0 + 3 * i.val + 1) = (nodes i).2.1 ∧
      wm (ts0 + 3 * i.val + 2) = (nodes i).2.2)
    (hlib_mem : ∀ i : Fin nLib,
      wm (lib0 + 2 * i.val) = nG i ∧ wm (lib0 + 2 * i.val + 1) = gs0 i)
    (hgs_mem : ∀ (i : Fin nLib) (j : Fin (nG i)),
      wm (gs0 i + 6 * j.val) = (gs i j).1 ∧
      wm (gs0 i + 6 * j.val + 1) = (gs i j).2.1 ∧
      wm (gs0 i + 6 * j.val + 2) = (if (gs i j).2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 3) = (if (gs i j).2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 4) = (if (gs i j).2.2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 5) = (if (gs i j).2.2.2.2.2 then 1 else 0))
    (hops_mem : ∀ i : Fin nOps,
      wm (ops0 + 7 * i.val) = (ops i).1 ∧
      wm (ops0 + 7 * i.val + 1) = (ops i).2.1 ∧
      wm (ops0 + 7 * i.val + 2) = (ops i).2.2.1 ∧
      wm (ops0 + 7 * i.val + 3) = (ops i).2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 4) = (ops i).2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 5) = (ops i).2.2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 6) = (ops i).2.2.2.2.2.2)
    (hargs_mem : ∀ (i : Fin nOps) (j : Fin (ops i).2.2.2.2.2.1),
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2)
    (hslots_lt : ∀ x ∈ r.allSlots, x < jb0)
    (hx_disj : ∀ m < numIn, x0 + m ∉ r.allSlots ∧
      ¬ (jb0 ≤ x0 + m ∧ x0 + m < jb0 + (3 * l + tmTbl.length +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length)))
    (hts_disj : ∀ m < 3 * nNodes, ts0 + m ∉ r.allSlots ∧
      ¬ (jb0 ≤ ts0 + m ∧ ts0 + m < jb0 + (3 * l + tmTbl.length +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length)))
    (hlib_disj : ∀ m < 2 * nLib, lib0 + m ∉ r.allSlots ∧
      ¬ (jb0 ≤ lib0 + m ∧ lib0 + m < jb0 + (3 * l + tmTbl.length +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length)))
    (hgs_disj : ∀ (i : Fin nLib) (m : ℕ), m < 6 * nG i →
      gs0 i + m ∉ r.allSlots ∧ ¬ (jb0 ≤ gs0 i + m ∧ gs0 i + m < jb0 + (3 * l + tmTbl.length +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length)))
    (hops_disj : ∀ m < 7 * nOps, ops0 + m ∉ r.allSlots ∧
      ¬ (jb0 ≤ ops0 + m ∧ ops0 + m < jb0 + (3 * l + tmTbl.length +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length)))
    (hargs_disj : ∀ (i : Fin nOps) (m : ℕ), m < 2 * (ops i).2.2.2.2.2.1 →
      (ops i).2.2.2.2.2.2 + m ∉ r.allSlots ∧
      ¬ (jb0 ≤ (ops i).2.2.2.2.2.2 + m ∧ (ops i).2.2.2.2.2.2 + m < jb0 + (3 * l + tmTbl.length +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length)))
    (hjb_w : jb0 + (3 * l + tmTbl.length +
      (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length) < 2 ^ w)
    (rem : ℕ)
    (hrem : 1500 + 180 * (3 * l + tmTbl.length +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length) +
      260 * tmTbl.length + (100 * w + 1500 * l + 1500) * (2 + numIn + nNodes + nLib +
        (∑ i : Fin nLib, nG i) + nOps + (∑ i : Fin nOps, (ops i).2.2.2.2.2.1)) ≤ rem) :
    let data := memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args
    let jb := memSymProgBitsTight l vSymTM numHid tmTbl data
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mWriteSymProgBufTight r) wm om rem = some (wm', om, rem') ∧
      rem - (1500 + 180 * jb.length + 260 * tmTbl.length + (100 * w + 1500 * l + 1500) *
        (2 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) + nOps +
          (∑ i : Fin nOps, (ops i).2.2.2.2.2.1))) ≤ rem' ∧
      wm' r.sTotLen = jb.length ∧
      (∀ m, (hm : m < jb.length) → wm' (jb0 + m) = if jb[m]'hm then 1 else 0) ∧
      (∀ a, a ∉ r.progScratch → ¬ (jb0 ≤ a ∧ a < jb0 + jb.length) → wm' a = wm a) := by
  intro data jb
  have hInj : Function.Injective r.allSlots.get := List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 50, i ≠ j → r.allSlots.get i ≠ r.allSlots.get j :=
    fun i j hij => hInj.ne hij
  have hne_29_27 : r.sDLen ≠ r.sPtr := hne_s ⟨29, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_30_27 : r.sTotLen ≠ r.sPtr := hne_s ⟨30, by decide⟩ ⟨27, by decide⟩ (by decide)
  have hne_30_32 : r.sTotLen ≠ r.sIdx := hne_s ⟨30, by decide⟩ ⟨32, by decide⟩ (by decide)
  have hne_30_47 : r.sTotLen ≠ r.sTmp1 := hne_s ⟨30, by decide⟩ ⟨47, by decide⟩ (by decide)
  have hne_30_48 : r.sTotLen ≠ r.sTmp2 := hne_s ⟨30, by decide⟩ ⟨48, by decide⟩ (by decide)
  set hdrLen := 3 * l + tmTbl.length
  set data0 := jb0 + hdrLen
  set jbLen := hdrLen + data.length
  have hjb_len : jb.length = jbLen := memSymProgBitsTight_length l vSymTM numHid tmTbl data
  set cntS := 1 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) + nOps +
    (∑ i : Fin nOps, (ops i).2.2.2.2.2.1)
  set cA := 100 * w + 1500 * l + 1500
  have hmulA : cA * (2 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) + nOps +
      (∑ i : Fin nOps, (ops i).2.2.2.2.2.1)) = cA + cA * cntS := by
    rw [show 2 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) + nOps +
        (∑ i : Fin nOps, (ops i).2.2.2.2.2.1) = 1 + cntS by dsimp only [cntS]; omega,
      Nat.mul_add, Nat.mul_one]
  have hrem_exp : 1500 + 180 * jbLen + 260 * tmTbl.length + (cA + cA * cntS) ≤ rem := by
    rw [hmulA] at hrem; exact hrem
  have hpre := evalMemStmt_mWriteSymProgBuf_prefix (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r hDisj hw wm om l numHid numIn x0 nNodes ts0 nLib lib0 nG gs0 gs nOps ops0
    ops args xIn nodes tmTbl jb0 jbLen hl_w hnh_w le_rfl hS_c1 hS_c2 hS_c3 hS_c6 hS_c7 hS_clen
    hS_hdr hS_jb hS_nh hS_x0 hS_ni hS_ts hS_nc hS_lib hS_lc hS_ops hS_oc hx_w hts_w hnodes_w
    hlib_w hgs_w hgs_in_w hops_w hargs_w hfields_w hx_bits hnodes_mem hlib_mem hgs_mem hops_mem
    hargs_mem hslots_lt hx_disj hts_disj hlib_disj hgs_disj hops_disj hargs_disj hjb_w rem
    (by change 1100 + cA * cntS ≤ rem; omega)
  rcases hpre with ⟨wm5, rem5, hev5, hrem5, _, h5_dl, h5_tot, h5_jb, h5_data, h5_pres⟩
  have hrem5' : rem - (1050 + cA * cntS) ≤ rem5 := hrem5
  have hrem5_val : 450 + cA + 180 * jbLen + 260 * tmTbl.length ≤ rem5 := by omega
  have hev8 : evalMemStmt w R A u Dc (.copy r.sPtr r.cjbStart) wm5 om rem5 =
      some (Function.update wm5 r.sPtr jb0, om, rem5 - 24) := by
    simp [evalMemStmt, show ¬ rem5 < 24 by omega, h5_jb]
  set wm8 := Function.update wm5 r.sPtr jb0
  set rem8 := rem5 - 24
  have h8_pres : ∀ a, a ∉ r.progScratch → ¬ (data0 ≤ a ∧ a < jb0 + jbLen) → wm8 a = wm a := by
    intro a hna har
    simp only [SymEmitRegs.progScratch, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hna
    dsimp only [wm8]
    rw [Function.update_of_ne hna.1.1]
    exact h5_pres a hna.1.1 hna.1.2.1 hna.1.2.2.1 hna.1.2.2.2.1 hna.2
      (fun ⟨h1_, h2_⟩ => har ⟨h1_, by
        dsimp only [jbLen, hdrLen]
        exact Nat.lt_of_lt_of_eq h2_ (Nat.add_assoc jb0 _ _)⟩)
  have h8_not_d0 : ∀ x ∈ r.allSlots, ¬ (data0 ≤ x ∧ x < jb0 + jbLen) := fun x hx ⟨h1_, _⟩ => by
    have := hslots_lt x hx; dsimp only [data0] at h1_; omega
  have h8_reg := symProg_pres_regs r hDisj h8_pres h8_not_d0
  have h8_p : wm8 r.sPtr = jb0 := by simp [wm8]
  have h8_v : wm8 r.cvSymTM = vSymTM := h8_reg.2.2.2.2.1.trans hS_v
  have h8_dl : wm8 r.sDLen = data.length := by
    dsimp only [wm8]; rw [Function.update_of_ne hne_29_27, h5_dl]
  have h8_tot : wm8 r.sTotLen = jbLen := by
    dsimp only [wm8]; rw [Function.update_of_ne hne_30_27, h5_tot]
  have h8_nh : wm8 r.sNumHid = numHid := h8_reg.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hS_nh
  have h8_l : wm8 r.clen = l := h8_reg.2.2.2.2.2.2.1.trans hS_clen
  have h8_1 : wm8 r.c1 = 1 := h8_reg.1.trans hS_c1
  have h8_tdc : wm8 r.ctblDc = tblDc0 := h8_reg.2.2.2.2.2.2.2.1.trans hS_tdc
  have h8_tl : wm8 r.ctblLen = tmTbl.length := h8_reg.2.2.2.2.2.2.2.2.1.trans hS_tlen
  have hHdrRes := evalMemStmt_mWriteSymProgHdr (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r hDisj hw wm8 om jb0 l vSymTM data.length numHid tblDc0 tmTbl
    hl_w hv_w (by omega) hnh_w h8_p h8_v h8_dl h8_nh h8_l h8_1 h8_tdc h8_tl
    hDc_fit hDc_w hDc_bits hslots_lt (by omega) rem8 (by dsimp only [rem8, cA] at *; omega)
  rcases hHdrRes with ⟨wm12, rem12, hevHdr, hrem12, hHdr⟩
  have hHdr_len : ((memBitsBE l vSymTM ++ memBitsBE l data.length ++ memBitsBE l numHid ++
      tmTbl)).length = hdrLen := by
    simp [hdrLen, memBitsBE]; omega
  refine ⟨wm12, rem12, ?_, ?_, ?_, fun m hm => ?_, fun a ha har => ?_⟩
  · have hevPost : evalMemStmt w R A u Dc
        (mSeqList
          [ .copy r.sPtr r.cjbStart,
            mEmitBitsBE r.sPtr r.cvSymTM r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
            mEmitBitsBE r.sPtr r.sDLen r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
            mEmitBitsBE r.sPtr r.sNumHid r.clen r.c1 r.sIdx r.sTmp1 r.sTmp2,
            mCopyDescrSlice r.sPtr r.ctblDc r.ctblLen r.c1 r.sIdx r.sTmp1 r.sTmp2 ])
        wm5 om rem5 = some (wm12, om, rem12) := by
      dsimp only [mSeqList] at hevHdr ⊢
      rw [evalMemStmt_seq_of_eq hev8 (Nat.sub_le _ _)]
      exact hevHdr
    dsimp only [mWriteSymProgBufTight]
    exact evalMemStmt_mSeqList_append _ _ (by simp) (by simp) hev5 hevPost
  · have h2 : 1400 * l ≤ cA := by dsimp only [cA]; omega
    rw [hjb_len, hmulA]
    dsimp only [rem8] at hrem12
    omega
  · have hnot_hdr_tot : ¬ (jb0 ≤ r.sTotLen ∧ r.sTotLen < jb0 + hdrLen) := fun ⟨h1_, _⟩ => by
      have := hslots_lt r.sTotLen (by simp [SymEmitRegs.allSlots]); omega
    rw [hHdr.2.2 r.sTotLen hne_30_27 (by simp [hne_30_32, hne_30_47, hne_30_48])
      (by rw [h8_p, hHdr_len]; exact hnot_hdr_tot), h8_tot, hjb_len]
  · rw [hjb_len] at hm
    by_cases hm_hdr : m < hdrLen
    · have hm_e := hHdr.2.1 m (by rwa [hHdr_len])
      rw [h8_p] at hm_e
      rw [hm_e]
      rw [memSymProgBitsTight_getElem_hdr l vSymTM numHid tmTbl data m hm_hdr]
    · have hm_lt : m < hdrLen + data.length := hm
      have hnot_hdr : ¬ (jb0 + 0 ≤ jb0 + m ∧ jb0 + m < jb0 + hdrLen) := by omega
      have hne_p : jb0 + m ≠ r.sPtr := by
        have := hslots_lt r.sPtr (by simp [SymEmitRegs.allSlots]); omega
      have hne_sc : jb0 + m ∉ [r.sIdx, r.sTmp1, r.sTmp2] := by
        intro h
        have := hslots_lt (jb0 + m) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h <;> rw [h] <;> simp [SymEmitRegs.allSlots])
        omega
      rw [hHdr.2.2 (jb0 + m) hne_p hne_sc (by rw [h8_p, hHdr_len]; exact hnot_hdr)]
      dsimp only [wm8]
      rw [Function.update_of_ne hne_p]
      have hk_d : m - hdrLen < data.length := by omega
      rw [show jb0 + m = jb0 + hdrLen + (m - hdrLen) by omega, h5_data (m - hdrLen) hk_d,
        memSymProgBitsTight_getElem_data l vSymTM numHid tmTbl data m
          (by dsimp only [hdrLen] at hm_hdr; omega) hm_lt]
  · rw [hjb_len] at har
    have hne_p : a ≠ r.sPtr := fun h => ha (by simp [h, SymEmitRegs.progScratch])
    have hne_sc : a ∉ [r.sIdx, r.sTmp1, r.sTmp2] := fun h => ha (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp [SymEmitRegs.progScratch, SymEmitRegs.dataScratch])
    rw [hHdr.2.2 a hne_p hne_sc
      (by rw [h8_p, hHdr_len]; exact fun ⟨h1_, h2_⟩ =>
        har ⟨h1_, by dsimp only [jbLen, hdrLen] at *; omega⟩)]
    exact h8_pres a ha
      (fun ⟨h1_, h2_⟩ => har ⟨le_trans (Nat.le_add_right jb0 hdrLen) h1_, h2_⟩)

lemma evalMemStmt_mEmitSymProgJobTight {w R A u : ℕ} {Dc : ℕ → ℕ}
    (r : SymEmitRegs) (hDisj : r.allSlots.Nodup) (hw : 4 ≤ w)
    (u16 : ℕ) (hu16 : u16 = u / 16) (h2u16 : 2 * u16 < 2 ^ w)
    (hRu16 : R * (u16 + 1) < 2 ^ w) (hR_pos : 0 < R)
    (st : ℕ × ℕ × (ℕ → ℕ → Bool))
    (wm om : ℕ → ℕ)
    (l vSymTM tblDc0 numHid numIn x0 nNodes ts0 nLib lib0 : ℕ)
    (nG gs0 : Fin nLib → ℕ)
    (gs : (i : Fin nLib) → Fin (nG i) → ℕ × ℕ × Bool × Bool × Bool × Bool)
    (nOps ops0 : ℕ) (ops : Fin nOps → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (args : (i : Fin nOps) → Fin (ops i).2.2.2.2.2.1 → ℕ × ℕ)
    (xIn : Fin numIn → Bool) (nodes : Fin nNodes → ℕ × ℕ × ℕ)
    (tmTbl : List Bool) (jb0 : ℕ)
    (hl_w : l < w) (hv_w : vSymTM < 2 ^ w) (hnh_w : numHid < 2 ^ w)
    (htot_w : 3 * l + tmTbl.length +
      (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length < 2 ^ w)
    (hst_p : st.1 < R) (hst_pos : st.2.1 ≤ u16)
    (hjb_len_u : 1 + w + (3 * l + tmTbl.length +
      (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length) ≤ u16)
    (hfit_step : (packJobsStep w u16 st (memSymProgBitsTight l vSymTM numHid tmTbl
      (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args))).1 < R)
    (hS_c1 : wm r.c1 = 1) (hS_c2 : wm r.c2 = 2) (hS_c3 : wm r.c3 = 3)
    (hS_c6 : wm r.c6 = 6) (hS_c7 : wm r.c7 = 7)
    (hS_w : wm r.cw = w) (hS_u16 : wm r.cu16 = u16) (hS_R : wm r.cr = R)
    (hS_v : wm r.cvSymTM = vSymTM) (hS_clen : wm r.clen = l)
    (hS_hdr : wm r.chdrLen = 3 * l + tmTbl.length)
    (hS_tdc : wm r.ctblDc = tblDc0) (hS_tlen : wm r.ctblLen = tmTbl.length)
    (hS_jb : wm r.cjbStart = jb0)
    (hS_proc : wm r.sProc = st.1) (hS_pos : wm r.sPos = st.2.1)
    (hS_oa : wm r.sOutAddr = st.1 + R * st.2.1)
    (hS_nh : wm r.sNumHid = numHid)
    (hS_x0 : wm r.sxInStart = x0) (hS_ni : wm r.snumIn = numIn)
    (hS_ts : wm r.strieStart = ts0) (hS_nc : wm r.strieCount = nNodes)
    (hS_lib : wm r.slibStart = lib0) (hS_lc : wm r.slibCount = nLib)
    (hS_ops : wm r.sopsStart = ops0) (hS_oc : wm r.sopsCount = nOps)
    (hom : ∀ p < R, ∀ b < u16, om (p + R * b) = if st.2.2 p b then 1 else 0)
    (hDc_fit : tblDc0 + tmTbl.length ≤ R * A) (hDc_w : tblDc0 + tmTbl.length < 2 ^ w)
    (hDc_bits : ∀ m, (hm : m < tmTbl.length) → Dc (tblDc0 + m) = if tmTbl[m]'hm then 1 else 0)
    (hx_w : x0 + numIn < 2 ^ w)
    (hts_w : ts0 + 3 * nNodes < 2 ^ w)
    (hnodes_w : ∀ i : Fin nNodes, (nodes i).2.1 < 2 ^ w ∧ (nodes i).2.2 < 2 ^ w)
    (hlib_w : lib0 + 2 * nLib < 2 ^ w)
    (hgs_w : ∀ i : Fin nLib, gs0 i + 6 * nG i < 2 ^ w)
    (hgs_in_w : ∀ (i : Fin nLib) (j : Fin (nG i)),
      (gs i j).1 < 2 ^ w ∧ (gs i j).2.1 < 2 ^ w)
    (hops_w : ops0 + 7 * nOps < 2 ^ w)
    (hargs_w : ∀ i : Fin nOps, (ops i).2.2.2.2.2.2 + 2 * (ops i).2.2.2.2.2.1 < 2 ^ w)
    (hfields_w : ∀ i : Fin nOps,
      (ops i).2.1 < 2 ^ w ∧ (ops i).2.2.2.1 < 2 ^ w ∧
      (if (ops i).1 = 0 then (ops i).2.2.1 < 2
        else (ops i).2.2.1 < 2 ^ w ∧ (ops i).2.2.2.2.1 < 2 ^ w) ∧
      ∀ j : Fin (ops i).2.2.2.2.2.1, (args i j).1 < 2 ^ w ∧ (args i j).2 < 2 ^ w)
    (hx_bits : ∀ m, (hm : m < numIn) → wm (x0 + m) = if xIn ⟨m, hm⟩ then 1 else 0)
    (hnodes_mem : ∀ i : Fin nNodes,
      wm (ts0 + 3 * i.val) = (nodes i).1 ∧
      wm (ts0 + 3 * i.val + 1) = (nodes i).2.1 ∧
      wm (ts0 + 3 * i.val + 2) = (nodes i).2.2)
    (hlib_mem : ∀ i : Fin nLib,
      wm (lib0 + 2 * i.val) = nG i ∧ wm (lib0 + 2 * i.val + 1) = gs0 i)
    (hgs_mem : ∀ (i : Fin nLib) (j : Fin (nG i)),
      wm (gs0 i + 6 * j.val) = (gs i j).1 ∧
      wm (gs0 i + 6 * j.val + 1) = (gs i j).2.1 ∧
      wm (gs0 i + 6 * j.val + 2) = (if (gs i j).2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 3) = (if (gs i j).2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 4) = (if (gs i j).2.2.2.2.1 then 1 else 0) ∧
      wm (gs0 i + 6 * j.val + 5) = (if (gs i j).2.2.2.2.2 then 1 else 0))
    (hops_mem : ∀ i : Fin nOps,
      wm (ops0 + 7 * i.val) = (ops i).1 ∧
      wm (ops0 + 7 * i.val + 1) = (ops i).2.1 ∧
      wm (ops0 + 7 * i.val + 2) = (ops i).2.2.1 ∧
      wm (ops0 + 7 * i.val + 3) = (ops i).2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 4) = (ops i).2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 5) = (ops i).2.2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 6) = (ops i).2.2.2.2.2.2)
    (hargs_mem : ∀ (i : Fin nOps) (j : Fin (ops i).2.2.2.2.2.1),
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2)
    (hslots_lt : ∀ x ∈ r.allSlots, x < jb0)
    (hx_disj : ∀ m < numIn, x0 + m ∉ r.allSlots ∧
      ¬ (jb0 ≤ x0 + m ∧ x0 + m < jb0 + (3 * l + tmTbl.length +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length)))
    (hts_disj : ∀ m < 3 * nNodes, ts0 + m ∉ r.allSlots ∧
      ¬ (jb0 ≤ ts0 + m ∧ ts0 + m < jb0 + (3 * l + tmTbl.length +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length)))
    (hlib_disj : ∀ m < 2 * nLib, lib0 + m ∉ r.allSlots ∧
      ¬ (jb0 ≤ lib0 + m ∧ lib0 + m < jb0 + (3 * l + tmTbl.length +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length)))
    (hgs_disj : ∀ (i : Fin nLib) (m : ℕ), m < 6 * nG i →
      gs0 i + m ∉ r.allSlots ∧ ¬ (jb0 ≤ gs0 i + m ∧ gs0 i + m < jb0 + (3 * l + tmTbl.length +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length)))
    (hops_disj : ∀ m < 7 * nOps, ops0 + m ∉ r.allSlots ∧
      ¬ (jb0 ≤ ops0 + m ∧ ops0 + m < jb0 + (3 * l + tmTbl.length +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length)))
    (hargs_disj : ∀ (i : Fin nOps) (m : ℕ), m < 2 * (ops i).2.2.2.2.2.1 →
      (ops i).2.2.2.2.2.2 + m ∉ r.allSlots ∧
      ¬ (jb0 ≤ (ops i).2.2.2.2.2.2 + m ∧ (ops i).2.2.2.2.2.2 + m < jb0 + (3 * l + tmTbl.length +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length)))
    (hjb_w : jb0 + (3 * l + tmTbl.length +
      (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length) < 2 ^ w)
    (rem : ℕ)
    (hrem : 2400 + 400 * w + 580 * (3 * l + tmTbl.length +
        (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length) +
      260 * tmTbl.length + (100 * w + 1500 * l + 1500) * (2 + numIn + nNodes + nLib +
        (∑ i : Fin nLib, nG i) + nOps + (∑ i : Fin nOps, (ops i).2.2.2.2.2.1)) ≤ rem) :
    let data := memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args
    let jb := memSymProgBitsTight l vSymTM numHid tmTbl data
    let st' := packJobsStep w u16 st jb
    ∃ wm' om' rem',
      evalMemStmt w R A u Dc (mEmitSymProgJobTight r) wm om rem = some (wm', om', rem') ∧
      rem - (2400 + 400 * w + 580 * jb.length + 260 * tmTbl.length +
        (100 * w + 1500 * l + 1500) * (2 + numIn + nNodes + nLib + (∑ i : Fin nLib, nG i) +
          nOps + (∑ i : Fin nOps, (ops i).2.2.2.2.2.1))) ≤ rem' ∧
      wm' r.sProc = st'.1 ∧ wm' r.sPos = st'.2.1 ∧ wm' r.sOutAddr = st'.1 + R * st'.2.1 ∧
      (∀ a, a ∉ r.jobScratch → ¬ (jb0 ≤ a ∧ a < jb0 + jb.length) → wm' a = wm a) ∧
      (∀ p < R, ∀ b < u16, om' (p + R * b) = if st'.2.2 p b then 1 else 0) := by
  intro data jb st'
  set jbLen := 3 * l + tmTbl.length + data.length
  have h_len_eq : 3 * l + tmTbl.length +
      (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length = jbLen :=
    rfl
  have hjb_len : jb.length = jbLen := memSymProgBitsTight_length l vSymTM numHid tmTbl data
  have hrem_buf : 1500 + 180 * (3 * l + tmTbl.length +
      (memSymData l numHid numIn xIn nNodes nodes nLib nG gs nOps ops args).length) +
      260 * tmTbl.length + (100 * w + 1500 * l + 1500) * (2 + numIn + nNodes + nLib +
        (∑ i : Fin nLib, nG i) + nOps + (∑ i : Fin nOps, (ops i).2.2.2.2.2.1)) ≤ rem := by
    rw [h_len_eq]; omega
  have hw_buf := evalMemStmt_mWriteSymProgBufTight (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r hDisj hw wm om l vSymTM tblDc0 numHid numIn x0 nNodes ts0 nLib lib0 nG gs0 gs nOps ops0
    ops args xIn nodes tmTbl jb0 hl_w hv_w hnh_w htot_w hS_c1 hS_c2 hS_c3 hS_c6 hS_c7 hS_v
    hS_clen hS_hdr hS_tdc hS_tlen hS_jb hS_nh hS_x0 hS_ni hS_ts hS_nc hS_lib hS_lc hS_ops hS_oc
    hDc_fit hDc_w hDc_bits hx_w hts_w hnodes_w hlib_w hgs_w hgs_in_w hops_w hargs_w hfields_w
    hx_bits hnodes_mem hlib_mem hgs_mem hops_mem hargs_mem hslots_lt hx_disj hts_disj hlib_disj
    hgs_disj hops_disj hargs_disj hjb_w rem hrem_buf
  rcases hw_buf with ⟨wm1, rem1, hev1, hrem1, h1_tot, hjb_mem, h1_pres⟩
  have hD_job : [r.sProc, r.sPos, r.sOutAddr, r.cjbStart, r.sTotLen, r.cw, r.cu16, r.cr, r.c1,
      r.sIdx, r.sTmp1, r.sTmp2, r.sTmp3].Nodup :=
    nodup_get_fin hDisj 50 rfl [15, 16, 17, 14, 30, 5, 6, 7, 0, 32, 47, 48, 49] (by decide)
  have hj_not : ∀ x ∈ r.allSlots, ¬ (jb0 ≤ x ∧ x < jb0 + jb.length) := fun x hx ⟨h1_, _⟩ =>
    absurd (lt_of_lt_of_le (hslots_lt x hx) h1_) (lt_irrefl _)
  have hj_reg := symProg_pres_regs r hDisj h1_pres hj_not
  have hj_proc : wm1 r.sProc = st.1 := hj_reg.2.2.2.2.2.2.2.2.2.2.1.trans hS_proc
  have hj_pos : wm1 r.sPos = st.2.1 := hj_reg.2.2.2.2.2.2.2.2.2.2.2.1.trans hS_pos
  have hj_oa : wm1 r.sOutAddr = st.1 + R * st.2.1 := hj_reg.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hS_oa
  have hj_jb : wm1 r.cjbStart = jb0 := hj_reg.2.2.2.2.2.2.2.2.2.1.trans hS_jb
  have hj_w : wm1 r.cw = w := hj_reg.2.1.trans hS_w
  have hj_u16 : wm1 r.cu16 = u16 := hj_reg.2.2.1.trans hS_u16
  have hj_R : wm1 r.cr = R := hj_reg.2.2.2.1.trans hS_R
  have hj_c1 : wm1 r.c1 = 1 := hj_reg.1.trans hS_c1
  have hj_job := evalMemStmt_mEmitSerializedJob (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
    r.sProc r.sPos r.sOutAddr r.cjbStart r.sTotLen r.cw r.cu16 r.cr r.c1
    r.sIdx r.sTmp1 r.sTmp2 r.sTmp3 hD_job (by omega) u16 hu16 h2u16 hRu16 hR_pos st jb hst_p
    hst_pos hfit_step (by rw [hjb_len]; exact hjb_len_u) (by rw [hjb_len]; exact htot_w) wm1 om jb0
    (fun m hm => by
      intro hmem
      have hlt := hslots_lt (jb0 + m) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp [h, SymEmitRegs.allSlots])
      omega)
    hjb_mem (by rw [hjb_len]; exact hjb_w)
    hj_proc hj_pos hj_oa hj_jb h1_tot hj_w hj_u16 hj_R hj_c1 hom rem1
    (by rw [hjb_len] at hrem1 ⊢; omega)
  rcases hj_job with ⟨wm2, om2, rem2, hev2, hrem2, h2_p, h2_pos, h2_oa, h2_oth, h2_om⟩
  refine ⟨wm2, om2, rem2, ?_, ?_, h2_p, h2_pos, h2_oa, fun a ha har => ?_, h2_om⟩
  · dsimp only [mEmitSymProgJobTight]
    rw [evalMemStmt_mSeqList_cons (by simp) hev1 (evalMemStmt_rem_le _ _ _ _ _ _ _ hev1),
      evalMemStmt_mSeqList_singleton, hev2]
  · rw [hjb_len] at hrem1 hrem2 ⊢; omega
  · simp only [SymEmitRegs.jobScratch, List.mem_append, List.mem_cons, not_or] at ha
    have ha_not : a ∉ [r.sProc, r.sPos, r.sOutAddr, r.sIdx, r.sTmp1, r.sTmp2, r.sTmp3] := by
      intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ha.1.1 rfl
      · exact ha.1.2.1 rfl
      · exact ha.1.2.2.1 rfl
      · exact ha.2 (by simp [SymEmitRegs.progScratch, SymEmitRegs.dataScratch])
      · exact ha.2 (by simp [SymEmitRegs.progScratch, SymEmitRegs.dataScratch])
      · exact ha.2 (by simp [SymEmitRegs.progScratch, SymEmitRegs.dataScratch])
      · exact ha.1.2.2.2.1 rfl
    rw [h2_oth a ha_not, h1_pres a ha.2 har]
end Superlinear.CompressionBridge
