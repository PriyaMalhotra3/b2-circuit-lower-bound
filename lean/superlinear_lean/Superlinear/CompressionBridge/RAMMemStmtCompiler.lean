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

public import Superlinear.CompressionBridge.RAMCompilerCore

/-!
# RAM `MemStmt` Structured Compiler (`compileMemStmt`, `evalMemStmt`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear.ComputationBridge

/-! ### Part 3E: Exact `evalRStmt` Proofs for Binary Multiplication and Division/Modulo -/

lemma rMulConstBits_safe {dst a b rI rBit rShiftA rOne : Fin 16} {bitBound : ℕ}
    (hdst : dst ≠ rZeroReg ∧ dst ≠ rTmpReg) (hrI : rI ≠ rZeroReg ∧ rI ≠ rTmpReg)
    (hrBit : rBit ≠ rZeroReg ∧ rBit ≠ rTmpReg)
    (hrShift : rShiftA ≠ rZeroReg ∧ rShiftA ≠ rTmpReg)
    (hrOne : rOne ≠ rZeroReg ∧ rOne ≠ rTmpReg) :
    (rMulConstBits dst a b rI rBit rShiftA rOne bitBound).SafeRegs := by
  apply rSeqList_safe
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact rImm_safe _ hdst _
  · exact rImm_safe _ hrI _
  · exact rImm_safe _ hrOne _
  · exact rImm_safe _ hrBit _
  · apply rSeqList_safe
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact rShr_safe _ _ _ hrShift
    · exact rBand_safe _ _ _ hrShift
    · exact ⟨trivial, rSeqList_safe _ (fun u hu => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact rShl_safe _ _ _ hrShift
        · exact rAdd_safe _ _ _ hdst)⟩
    · exact rAdd_safe _ _ _ hrI

lemma rMulConstBits_choiceFree {dst a b rI rBit rShiftA rOne : Fin 16} {bitBound : ℕ} :
    (rMulConstBits dst a b rI rBit rShiftA rOne bitBound).ChoiceFree := by
  simp [rMulConstBits, rSeqList, RStmt.ChoiceFree, rImm, rShr, rBand, rShl, rAdd]

private lemma mul_low_bits_sum_step (va vb i : ℕ) :
    (∑ j ∈ Finset.range (i + 1), if vb.testBit j then va * 2 ^ j else 0) =
      (∑ j ∈ Finset.range i, if vb.testBit j then va * 2 ^ j else 0) +
        (if (vb >>> i &&& 1) = 1 then va * 2 ^ i else 0) := by
  rw [Finset.sum_range_succ]
  congr 1
  have hbit : (vb >>> i &&& 1) = if vb.testBit i then 1 else 0 := by
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (vb / 2 ^ i) with h | h <;> simp [h]
  by_cases ht : vb.testBit i <;> simp [ht, hbit]

private lemma mul_low_bits_sum_eq (va vb bitBound : ℕ) (hvb : vb < 2 ^ bitBound) :
    (∑ j ∈ Finset.range bitBound, if vb.testBit j then va * 2 ^ j else 0) = va * vb := by
  have hsum : ∀ n x, x < 2 ^ n → (∑ j ∈ Finset.range n, if x.testBit j then 2 ^ j else 0) = x := by
    intro n
    induction n with
    | zero => intro x hx; simp at hx; simp [hx]
    | succ n ih =>
      intro x hx
      rw [Finset.sum_range_succ']
      have hx2 : x / 2 < 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm] at hx; omega
      have hsub : (∑ j ∈ Finset.range n, if x.testBit (j + 1) then 2 ^ (j + 1) else 0) =
          2 * ∑ j ∈ Finset.range n, if (x / 2).testBit j then 2 ^ j else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.testBit_succ, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2]
        split_ifs <;> ring
      rw [hsub, ih (x / 2) hx2]
      have h0 : (if x.testBit 0 then (2 : ℕ) ^ 0 else 0) = x % 2 := by
        rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
      rw [h0]; omega
  calc (∑ j ∈ Finset.range bitBound, if vb.testBit j then va * 2 ^ j else 0)
    _ = ∑ j ∈ Finset.range bitBound, va * (if vb.testBit j then 2 ^ j else 0) := by
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    _ = va * ∑ j ∈ Finset.range bitBound, (if vb.testBit j then 2 ^ j else 0) := by
      rw [← Finset.mul_sum]
    _ = va * vb := by rw [hsum bitBound vb hvb]

/-- Exact correctness of `rMulConstBits` under `ch = fun _ => false`: sets `dst := va * vb`
(assuming `bitBound < w`, `va * vb < 2 ^ w`, `vb < 2 ^ bitBound`) while preserving `workMem` and
`outMem` and all unrelated registers. -/
lemma evalRStmt_rMulConstBits (w R A u : ℕ) (Dc : ℕ → ℕ)
    (dst a b rI rBit rShiftA rOne : Fin 16) (bitBound : ℕ)
    (hdst : dst ≠ rZeroReg ∧ dst ≠ rTmpReg) (hrI : rI ≠ rZeroReg ∧ rI ≠ rTmpReg)
    (hrBit : rBit ≠ rZeroReg ∧ rBit ≠ rTmpReg)
    (hrShift : rShiftA ≠ rZeroReg ∧ rShiftA ≠ rTmpReg)
    (hrOne : rOne ≠ rZeroReg ∧ rOne ≠ rTmpReg)
    (hd_da : dst ≠ a) (hd_db : dst ≠ b) (hd_di : dst ≠ rI) (hd_dB : dst ≠ rBit)
    (hd_ds : dst ≠ rShiftA) (hd_d1 : dst ≠ rOne)
    (hd_ia : rI ≠ a) (hd_ib : rI ≠ b) (hd_iB : rI ≠ rBit) (hd_is : rI ≠ rShiftA)
    (hd_i1 : rI ≠ rOne) (hd_Ba : rBit ≠ a) (hd_Bb : rBit ≠ b) (hd_Bs : rBit ≠ rShiftA)
    (hd_B1 : rBit ≠ rOne) (hd_sa : rShiftA ≠ a) (hd_sb : rShiftA ≠ b) (hd_s1 : rShiftA ≠ rOne)
    (hd_1a : rOne ≠ a) (hd_1b : rOne ≠ b)
    (ha_tmp : a ≠ rTmpReg) (hb_tmp : b ≠ rTmpReg)
    (hbw : bitBound < w) (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hz : m.regs rZeroReg = 0)
    (hvb_lt : m.regs b < 2 ^ bitBound) (hprod_lt : m.regs a * m.regs b < 2 ^ w)
    (hrem : 66 * bitBound + 36 ≤ rem)
    (hpc : m.pc + 5 * (rMulConstBits dst a b rI rBit rShiftA rOne bitBound).instrCount < 2 ^ w) :
    ∃ m' r' rem',
      evalRStmt w R A u Dc (fun _ => false)
        (rMulConstBits dst a b rI rBit rShiftA rOne bitBound) m r rem =
        some (.exited m' r' rem') ∧
      m'.padded = false ∧ m'.halted = none ∧ m'.regs rZeroReg = 0 ∧
      m'.pc = m.pc + 5 * (rMulConstBits dst a b rI rBit rShiftA rOne bitBound).instrCount ∧
      m'.regs dst = m.regs a * m.regs b ∧
      m'.regs a = m.regs a ∧ m'.regs b = m.regs b ∧
      m'.workMem = m.workMem ∧ m'.outMem = m.outMem ∧
      rem ≤ rem' + (66 * bitBound + 36) ∧ r' = r + (rem - rem') ∧
      (∀ reg, reg ≠ dst → reg ≠ rI → reg ≠ rBit → reg ≠ rShiftA → reg ≠ rOne →
        reg ≠ rTmpReg → m'.regs reg = m.regs reg) := by
  classical
  let va := m.regs a
  let vb := m.regs b
  let body := rSeqList
    [ rShr rShiftA b rI,
      rBand rShiftA rShiftA rOne,
      .ifZero rShiftA .nop (rSeqList [rShl rShiftA a rI, rAdd dst dst rShiftA]),
      rAdd rI rI rOne ]
  let loop := RStmt.whileLt rI rBit body
  have hpc_ic : (rMulConstBits dst a b rI rBit rShiftA rOne bitBound).instrCount =
      4 + loop.instrCount := by
    simp [rMulConstBits, rSeqList, rImm, loop, body, RStmt.instrCount]; omega
  have h2w1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hmaskB : ramWordMask w bitBound = bitBound :=
    Nat.mod_eq_of_lt (Nat.lt_trans hbw Nat.lt_two_pow_self)
  dsimp only [rMulConstBits, rSeqList, rImm]
  rw [evalRStmt_seq,
    evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      dst 0 0 0 m r rem hp hh (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, hp, hh, Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte,
    show m.pc + 5 < 2 ^ w by omega]
  rw [evalRStmt_seq,
    evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rI 0 0 0 _ (r + 6) (rem - 6) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    show m.pc + 5 + 5 < 2 ^ w by omega,
    show r + 6 + 6 = r + 12 by omega, show rem - 6 - 6 = rem - 12 by omega]
  rw [evalRStmt_seq,
    evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rOne 0 0 1 _ (r + 12) (rem - 12) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    show m.pc + 5 + 5 + 5 < 2 ^ w by omega,
    show ramWordMask w 1 = 1 from Nat.mod_eq_of_lt h2w1,
    show r + 12 + 6 = r + 18 by omega, show rem - 12 - 6 = rem - 18 by omega]
  rw [evalRStmt_seq,
    evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rBit 0 0 bitBound _ (r + 18) (rem - 18) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    show ramWordMask w bitBound = bitBound from hmaskB,
    show m.pc + 5 + 5 + 5 + 5 < 2 ^ w by omega]
  let m4 : SeqMachine :=
    { regs := Function.update (Function.update (Function.update (Function.update m.regs
        dst (ramWordMask w 0)) rI (ramWordMask w 0)) rOne 1) rBit bitBound,
      pc := m.pc + 5 + 5 + 5 + 5, padded := false, halted := none,
      workMem := m.workMem, outMem := m.outMem }
  let pc0 := m.pc + 20
  let Inv : ℕ → SeqMachine → Prop := fun k mx =>
    mx.padded = false ∧ mx.halted = none ∧ mx.regs rZeroReg = 0 ∧ mx.pc = pc0 ∧
    k ≤ bitBound ∧ mx.regs rI = bitBound - k ∧ mx.regs rBit = bitBound ∧
    mx.regs rOne = 1 ∧ mx.regs a = va ∧ mx.regs b = vb ∧
    mx.regs dst = (∑ j ∈ Finset.range (bitBound - k), if vb.testBit j then va * 2 ^ j else 0) ∧
    mx.workMem = m.workMem ∧ mx.outMem = m.outMem ∧
    (∀ reg, reg ≠ dst → reg ≠ rI → reg ≠ rBit → reg ≠ rShiftA → reg ≠ rOne →
      reg ≠ rTmpReg → mx.regs reg = m.regs reg)
  have hInv4 : Inv bitBound m4 := by
    refine ⟨rfl, rfl, ?_, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
    · simp [m4, hdst.1.symm, hrI.1.symm, hrBit.1.symm, hrOne.1.symm, hz]
    · simp [m4, pc0]
    · simp [m4, hd_iB, hd_i1, ramWordMask]
    · simp [m4]
    · simp [m4, hd_B1.symm]
    · simp [m4, hd_da.symm, hd_ia.symm, hd_1a.symm, hd_Ba.symm, va]
    · simp [m4, hd_db.symm, hd_ib.symm, hd_1b.symm, hd_Bb.symm, vb]
    · simp [m4, hd_di, hd_d1, hd_dB, ramWordMask]
    · intro reg h1 h2 h3 _ h5 _
      simp [m4, h1, h2, h3, h5]
  have hInv_props : ∀ k mx, Inv k mx →
      mx.padded = false ∧ mx.halted = none ∧ mx.regs rZeroReg = 0 ∧ mx.pc = pc0 ∧
      (k = 0 ↔ mx.regs rBit ≤ mx.regs rI) := by
    intro k mx hI
    rcases hI with ⟨hp', hh', hz', hpc', hkB, hi', hB', _⟩
    refine ⟨hp', hh', hz', hpc', ?_⟩
    rw [hi', hB']; omega
  have hStep : ∀ k mx rx remx, 0 < k → Inv k mx → k * 66 + 12 ≤ remx →
      ∃ m1 r1 rem1,
        evalRStmt w R A u Dc (fun _ => false) body
          { mx with regs := Function.update mx.regs rTmpReg 1, pc := pc0 + 10 }
          (rx + 12) (remx - 12) = some (.exited m1 r1 rem1) ∧
        m1.padded = false ∧ m1.halted = none ∧ m1.regs rZeroReg = 0 ∧
        remx ≤ rem1 + 66 - 6 ∧ rem1 + 12 ≤ remx ∧ 6 ≤ rem1 ∧
        Inv (k - 1) { m1 with pc := pc0 } := by
    intro k mx rx remx hkpos hI hremx
    rcases hI with ⟨hp', hh', hz', hpc', hkB, hi', hB', h1', ha', hb', hdst', hwm', hom', hoth'⟩
    let i := bitBound - k
    have hi_lt : i < w := by dsimp only [i]; omega
    have hpc_loop : pc0 + 5 * loop.instrCount < 2 ^ w := by
      rw [hpc_ic] at hpc; dsimp only [pc0]; omega
    have hbody_ic : body.instrCount = 7 := by
      simp [body, rSeqList, rShr, rBand, rShl, rAdd, RStmt.instrCount]
    have hloop_ic : loop.instrCount = 10 := by
      simp [loop, RStmt.instrCount, hbody_ic]
    have hb_reg : Function.update mx.regs rTmpReg 1 b = vb := by
      rw [Function.update_of_ne hb_tmp, hb']
    have ha_reg : Function.update mx.regs rTmpReg 1 a = va := by
      rw [Function.update_of_ne ha_tmp, ha']
    have hi_reg : Function.update mx.regs rTmpReg 1 rI = i := by
      rw [Function.update_of_ne hrI.2, hi']
    have h1_reg : Function.update mx.regs rTmpReg 1 rOne = 1 := by
      rw [Function.update_of_ne hrOne.2, h1']
    dsimp only [body, rSeqList, rShr, rBand, rShl, rAdd]
    rw [evalRStmt_seq,
      evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
        rShiftA b rI 0 _ (rx + 12) (remx - 12) (by exact hp') (by exact hh') (by omega)
        (fun _ _ => rfl)]
    simp only [execSingleOp, hp', hh', Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte,
      hb_reg, hi_reg, hi_lt, show pc0 + 10 + 5 < 2 ^ w by omega,
      show rx + 12 + 6 = rx + 18 by omega, show remx - 12 - 6 = remx - 18 by omega]
    rw [evalRStmt_seq,
      evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
        rShiftA rShiftA rOne 0 _ (rx + 18) (remx - 18) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_self, Function.update_of_ne hd_s1.symm, h1_reg,
      show pc0 + 10 + 5 + 5 < 2 ^ w by omega,
      show rx + 18 + 6 = rx + 24 by omega, show remx - 18 - 6 = remx - 24 by omega]
    set bitVal := ramWordMask w (vb >>> i) &&& 1
    have hbit_eq : bitVal = if vb.testBit i then 1 else 0 := by
      dsimp only [bitVal]
      have hmask_and : ramWordMask w (vb >>> i) &&& 1 = (vb >>> i) &&& 1 := by
        unfold ramWordMask
        rw [Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.mod_mod_of_dvd]
        exact pow_dvd_pow 2 (by omega : 1 ≤ w)
      rw [hmask_and, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
        Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (vb / 2 ^ i) with hm | hm <;> simp [hm]
    have hzero_b : Function.update (Function.update (Function.update mx.regs rTmpReg 1)
        rShiftA (ramWordMask w (vb >>> i))) rShiftA bitVal rZeroReg = 0 := by
      rw [Function.update_of_ne hrShift.1.symm, Function.update_of_ne hrShift.1.symm,
        Function.update_of_ne (by decide), hz']
    have h_i_lt_2w : i + 1 < 2 ^ w := by
      have : bitBound + 1 ≤ 2 ^ bitBound := Nat.lt_two_pow_self
      have : 2 ^ bitBound < 2 ^ w := Nat.pow_lt_pow_right (by decide) hbw
      omega
    have hmask_ip1 : ramWordMask w (i + 1) = i + 1 := Nat.mod_eq_of_lt h_i_lt_2w
    have hif_pc : pc0 + 20 + 5 * (RStmt.ifZero rShiftA .nop
        (rSeqList [rShl rShiftA a rI, rAdd dst dst rShiftA])).instrCount < 2 ^ w := by
      simp [RStmt.instrCount, rSeqList, rShl, rAdd]; omega
    by_cases htest : vb.testBit i = true
    · have hbit1 : bitVal = 1 := by simp [hbit_eq, htest]
      have hnz : Function.update (Function.update (Function.update mx.regs rTmpReg 1)
          rShiftA (ramWordMask w (vb >>> i))) rShiftA bitVal rShiftA ≠ 0 := by
        simp [hbit1]
      have ha_reg2 : Function.update (Function.update (Function.update mx.regs rTmpReg 1)
          rShiftA (ramWordMask w (vb >>> i))) rShiftA bitVal a = va := by
        rw [Function.update_of_ne hd_sa.symm, Function.update_of_ne hd_sa.symm, ha_reg]
      have hi_reg2 : Function.update (Function.update (Function.update mx.regs rTmpReg 1)
          rShiftA (ramWordMask w (vb >>> i))) rShiftA bitVal rI = i := by
        rw [Function.update_of_ne hd_is, Function.update_of_ne hd_is, hi_reg]
      have hpow_le : 2 ^ i ≤ vb := by
        rw [Nat.testBit_eq_decide_div_mod_eq] at htest
        have h1 : (vb / 2 ^ i) % 2 = 1 := by simpa using htest
        have hpos_div : 0 < vb / 2 ^ i := Nat.pos_of_ne_zero (by intro h0; simp [h0] at h1)
        calc 2 ^ i = 2 ^ i * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ i * (vb / 2 ^ i) := Nat.mul_le_mul_left _ hpos_div
          _ ≤ vb := Nat.mul_div_le vb (2 ^ i)
      have hva_sh_lt : va * 2 ^ i < 2 ^ w := by
        calc va * 2 ^ i ≤ va * vb := Nat.mul_le_mul_left _ hpow_le
          _ < 2 ^ w := hprod_lt
      have hmask_shl : ramWordMask w (va <<< i) = va * 2 ^ i := by
        rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt hva_sh_lt
      have hsum_le : (∑ j ∈ Finset.range (i + 1), if vb.testBit j then va * 2 ^ j else 0) ≤
          va * vb := by
        rw [← mul_low_bits_sum_eq va vb bitBound hvb_lt]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have hsum_lt : (∑ j ∈ Finset.range i, if vb.testBit j then va * 2 ^ j else 0) +
          va * 2 ^ i < 2 ^ w := by
        have hstep := mul_low_bits_sum_step va vb i
        have hmod1 : (vb / 2 ^ i) % 2 = 1 := by
          rw [Nat.testBit_eq_decide_div_mod_eq] at htest; simpa using htest
        have heq_s : (∑ j ∈ Finset.range (i + 1), if vb.testBit j then va * 2 ^ j else 0) =
            (∑ j ∈ Finset.range i, if vb.testBit j then va * 2 ^ j else 0) + va * 2 ^ i := by
          rw [hstep, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, hmod1]; simp
        calc (∑ j ∈ Finset.range i, if vb.testBit j then va * 2 ^ j else 0) + va * 2 ^ i
            = ∑ j ∈ Finset.range (i + 1), if vb.testBit j then va * 2 ^ j else 0 := heq_s.symm
          _ ≤ va * vb := hsum_le
          _ < 2 ^ w := hprod_lt
      have hmask_dst : ramWordMask w (mx.regs dst + va * 2 ^ i) =
          (∑ j ∈ Finset.range (i + 1), if vb.testBit j then va * 2 ^ j else 0) := by
        rw [hdst']
        have heq_sum := mul_low_bits_sum_step va vb i
        have hmod1 : (vb >>> i &&& 1) = 1 := by
          rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
          rw [Nat.testBit_eq_decide_div_mod_eq] at htest
          simpa using htest
        have heq2 : (∑ j ∈ Finset.range (i + 1), if vb.testBit j then va * 2 ^ j else 0) =
            (∑ j ∈ Finset.range i, if vb.testBit j then va * 2 ^ j else 0) + va * 2 ^ i := by
          rw [heq_sum, hmod1]; simp
        rw [← heq2]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt hsum_le hprod_lt)
      have hE : evalRStmt w R A u Dc (fun _ => false)
          ((RStmt.single RAMOpcode.shl rShiftA a rI 0).seq
            (RStmt.single RAMOpcode.add dst dst rShiftA 0))
          { regs := Function.update (Function.update (Function.update mx.regs rTmpReg 1)
              rShiftA (ramWordMask w (vb >>> i))) rShiftA bitVal,
            pc := pc0 + 20 + 5, padded := false, halted := none,
            workMem := mx.workMem, outMem := mx.outMem }
          (rx + 30) (remx - 30) =
          some (.exited
            { regs := Function.update (Function.update (Function.update (Function.update
                (Function.update mx.regs rTmpReg 1) rShiftA (ramWordMask w (vb >>> i)))
                rShiftA bitVal) rShiftA (va * 2 ^ i)) dst
                (∑ j ∈ Finset.range (i + 1), if vb.testBit j then va * 2 ^ j else 0),
              pc := pc0 + 35, padded := false, halted := none,
              workMem := mx.workMem, outMem := mx.outMem }
            (rx + 42) (remx - 42)) := by
        rw [evalRStmt_seq,
          evalRStmt_nonctrl w R A u Dc (fun _ => false)
            ⟨by decide, by decide, by decide, by decide⟩
            rShiftA a rI 0 _ (rx + 30) (remx - 30) rfl rfl (by omega) (fun _ _ => rfl)]
        simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
          ha_reg2, hi_reg2, hi_lt, hmask_shl, show pc0 + 20 + 5 + 5 < 2 ^ w by omega,
          show rx + 30 + 6 = rx + 36 by omega, show remx - 30 - 6 = remx - 36 by omega]
        rw [evalRStmt_nonctrl w R A u Dc (fun _ => false)
          ⟨by decide, by decide, by decide, by decide⟩
          dst dst rShiftA 0 _ (rx + 36) (remx - 36) rfl rfl (by omega) (fun _ _ => rfl)]
        simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
          Function.update_self, Function.update_of_ne hd_ds, Function.update_of_ne hdst.2,
          hmask_dst, show pc0 + 20 + 5 + 5 + 5 < 2 ^ w by omega,
          show pc0 + 20 + 5 + 5 + 5 = pc0 + 35 by omega,
          show rx + 36 + 6 = rx + 42 by omega, show remx - 36 - 6 = remx - 42 by omega]
      have hz_m1 : Function.update (Function.update (Function.update (Function.update
          (Function.update mx.regs rTmpReg 1) rShiftA (ramWordMask w (vb >>> i))) rShiftA bitVal)
          rShiftA (va * 2 ^ i)) dst
          (∑ j ∈ Finset.range (i + 1), if vb.testBit j then va * 2 ^ j else 0) rZeroReg = 0 := by
        simp [hdst.1.symm, hrShift.1.symm, show rZeroReg ≠ rTmpReg by decide, hz']
      rw [evalRStmt_seq, show pc0 + 10 + 5 + 5 = pc0 + 20 by omega]
      have hif_pc' : pc0 + 20 + 5 * (RStmt.ifZero rShiftA .nop
          ((RStmt.single RAMOpcode.shl rShiftA a rI 0).seq
            (RStmt.single RAMOpcode.add dst dst rShiftA 0))).instrCount < 2 ^ w := hif_pc
      rw [evalRStmt_ifZero_false_allFalse w R A u Dc rShiftA .nop
        ((RStmt.single RAMOpcode.shl rShiftA a rI 0).seq
          (RStmt.single RAMOpcode.add dst dst rShiftA 0))
        { regs := Function.update (Function.update (Function.update mx.regs rTmpReg 1)
            rShiftA (ramWordMask w (vb >>> i))) rShiftA bitVal,
          pc := pc0 + 20, padded := false, halted := none,
          workMem := mx.workMem, outMem := mx.outMem }
        { regs := Function.update (Function.update (Function.update (Function.update
            (Function.update mx.regs rTmpReg 1) rShiftA (ramWordMask w (vb >>> i)))
            rShiftA bitVal) rShiftA (va * 2 ^ i)) dst
            (∑ j ∈ Finset.range (i + 1), if vb.testBit j then va * 2 ^ j else 0),
          pc := pc0 + 35, padded := false, halted := none,
          workMem := mx.workMem, outMem := mx.outMem }
        (rx + 24) (rx + 42) (remx - 24) (remx - 42) rfl rfl (by omega) hif_pc' hnz hE
        rfl rfl hz_m1 (by omega)]
      dsimp only
      rw [show rx + 42 + 6 = rx + 48 by omega, show remx - 42 - 6 = remx - 48 by omega]
      rw [evalRStmt_nonctrl w R A u Dc (fun _ => false)
        ⟨by decide, by decide, by decide, by decide⟩
        rI rI rOne 0 _ (rx + 48) (remx - 48) rfl rfl (by omega) (fun _ _ => rfl)]
      simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
        Function.update_of_ne hd_di.symm, Function.update_of_ne hd_is,
        Function.update_of_ne hd_d1.symm, Function.update_of_ne hd_s1.symm, hi_reg, h1_reg,
        hmask_ip1, show pc0 + 20 + 5 * (RStmt.ifZero rShiftA .nop
          ((RStmt.single RAMOpcode.shl rShiftA a rI 0).seq
            (RStmt.single RAMOpcode.add dst dst rShiftA 0))).instrCount + 5 < 2 ^ w by
          simp [RStmt.instrCount]; omega]
      refine ⟨_, rx + 54, remx - 54, rfl, rfl, rfl, ?_, by omega, by omega, by omega, ?_⟩
      · simp [hdst.1.symm, hrI.1.symm, hrShift.1.symm, show rZeroReg ≠ rTmpReg by decide, hz']
      · refine ⟨rfl, rfl, ?_, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, hwm', hom', ?_⟩
        · simp [hdst.1.symm, hrI.1.symm, hrShift.1.symm, show rZeroReg ≠ rTmpReg by decide, hz']
        · simp [show bitBound - (k - 1) = i + 1 by dsimp [i]; omega]
        · simp [hd_iB.symm, hd_dB.symm, hd_Bs, hrBit.2, hB']
        · simp [hd_i1.symm, hd_d1.symm, hd_s1.symm, hrOne.2, h1']
        · simp [hd_ia.symm, hd_da.symm, hd_sa.symm, ha_tmp, ha']
        · simp [hd_ib.symm, hd_db.symm, hd_sb.symm, hb_tmp, hb']
        · simp [hd_di, show bitBound - (k - 1) = i + 1 by dsimp [i]; omega]
        · intro reg h1 h2 h3 h4 h5 h6
          simp [h1, h2, h4, h6, hoth' reg h1 h2 h3 h4 h5 h6]
    · have htestF : vb.testBit i = false := Bool.eq_false_iff.mpr htest
      have hbit0 : bitVal = 0 := by simp [hbit_eq, htestF]
      have hz_s : Function.update (Function.update (Function.update mx.regs rTmpReg 1)
          rShiftA (ramWordMask w (vb >>> i))) rShiftA bitVal rShiftA = 0 := by
        simp [hbit0]
      have hif_pc' : pc0 + 20 + 5 * (RStmt.ifZero rShiftA .nop
          ((RStmt.single RAMOpcode.shl rShiftA a rI 0).seq
            (RStmt.single RAMOpcode.add dst dst rShiftA 0))).instrCount < 2 ^ w := hif_pc
      have hnop_ev : ∀ pc, evalRStmt w R A u Dc (fun _ => false) .nop
          { regs := Function.update (Function.update (Function.update mx.regs rTmpReg 1)
              rShiftA (ramWordMask w (vb >>> i))) rShiftA bitVal,
            pc := pc, padded := false, halted := none,
            workMem := mx.workMem, outMem := mx.outMem }
          (rx + 30) (remx - 30) =
          some (.exited
            { regs := Function.update (Function.update (Function.update mx.regs rTmpReg 1)
                rShiftA (ramWordMask w (vb >>> i))) rShiftA bitVal,
              pc := pc, padded := false, halted := none,
              workMem := mx.workMem, outMem := mx.outMem }
            (rx + 30) (remx - 30)) := fun _ => by rw [evalRStmt]
      rw [evalRStmt_seq, show pc0 + 10 + 5 + 5 = pc0 + 20 by omega,
        evalRStmt_ifZero_true_allFalse w R A u Dc rShiftA .nop
          ((RStmt.single RAMOpcode.shl rShiftA a rI 0).seq
            (RStmt.single RAMOpcode.add dst dst rShiftA 0))
          { regs := Function.update (Function.update (Function.update mx.regs rTmpReg 1)
              rShiftA (ramWordMask w (vb >>> i))) rShiftA bitVal,
            pc := pc0 + 20, padded := false, halted := none,
            workMem := mx.workMem, outMem := mx.outMem }
          (rx + 24) (remx - 24) rfl rfl (by omega) hif_pc' hz_s]
      dsimp only
      rw [show rx + 24 + 6 = rx + 30 by omega, show remx - 24 - 6 = remx - 30 by omega, hnop_ev _]
      dsimp only
      rw [evalRStmt_nonctrl w R A u Dc (fun _ => false) ⟨by decide, by decide, by decide, by decide⟩
        rI rI rOne 0 _ (rx + 30) (remx - 30) rfl rfl (by omega) (fun _ _ => rfl)]
      simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
        Function.update_of_ne hd_is, Function.update_of_ne hd_s1.symm, hi_reg, h1_reg, hmask_ip1,
        show pc0 + 20 + 5 + 5 * ((RStmt.single RAMOpcode.shl rShiftA a rI 0).seq
          (RStmt.single RAMOpcode.add dst dst rShiftA 0)).instrCount + 5 + 5 < 2 ^ w by
          simp [RStmt.instrCount]; omega]
      refine ⟨_, rx + 36, remx - 36, rfl, rfl, rfl, ?_, by omega, by omega, by omega, ?_⟩
      · simp [hrI.1.symm, hrShift.1.symm, show rZeroReg ≠ rTmpReg by decide, hz']
      · refine ⟨rfl, rfl, ?_, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, hwm', hom', ?_⟩
        · simp [hrI.1.symm, hrShift.1.symm, show rZeroReg ≠ rTmpReg by decide, hz']
        · simp [show bitBound - (k - 1) = i + 1 by dsimp [i]; omega]
        · simp [hd_iB.symm, hd_Bs, hrBit.2, hB']
        · simp [hd_i1.symm, hd_s1.symm, hrOne.2, h1']
        · simp [hd_ia.symm, hd_sa.symm, ha_tmp, ha']
        · simp [hd_ib.symm, hd_sb.symm, hb_tmp, hb']
        · simp [hd_di, hd_ds, hdst.2, show bitBound - (k - 1) = i + 1 by dsimp [i]; omega,
            Finset.sum_range_succ, htestF, hdst', i]
        · intro reg h1 h2 h3 h4 h5 h6
          simp [h2, h4, h6, hoth' reg h1 h2 h3 h4 h5 h6]
  have hpc_loop : pc0 + 5 * loop.instrCount < 2 ^ w := by
    rw [hpc_ic] at hpc; dsimp only [pc0]; omega
  obtain ⟨m', r', rem', hevW, hpcW, _, hremW, hrW, m0, hI0, hm0⟩ :=
    evalRStmt_whileLt_allFalse_inv w R A u Dc rI rBit body pc0 Inv 66 hInv_props hStep hpc_loop
      bitBound m4 (r + 24) (rem - 24) hInv4 (by omega)
  rcases hI0 with ⟨hp0, hh0, hz0, _, _, _, _, _, ha0, hb0, hdst0, hwm0, hom0, hoth0⟩
  dsimp only [body, rSeqList] at hevW
  have hrem_leW := (evalRStmt_progress w R A u Dc (fun _ => false) (rem - 24) _
    m4 m' (r + 24) r' rem' hevW).1
  rw [show r + 18 + 6 = r + 24 by omega, show rem - 18 - 6 = rem - 24 by omega, hevW]
  refine ⟨m', r', rem', rfl, by simp [hm0, hp0], by simp [hm0, hh0], ?_, ?_, ?_, ?_, ?_,
    by simp [hm0, hwm0], by simp [hm0, hom0], by omega, by omega, ?_⟩
  · simp [hm0, show rZeroReg ≠ rTmpReg by decide, hz0]
  · rw [hm0]; dsimp only [pc0]
    change m.pc + 20 + 5 * loop.instrCount =
      m.pc + 5 * (rMulConstBits dst a b rI rBit rShiftA rOne bitBound).instrCount
    rw [hpc_ic]; omega
  · rw [hm0]; dsimp only
    rw [Function.update_of_ne hdst.2, hdst0, Nat.sub_zero,
      mul_low_bits_sum_eq va vb bitBound hvb_lt]
  · rw [hm0]; dsimp only; rw [Function.update_of_ne ha_tmp, ha0]
  · rw [hm0]; dsimp only; rw [Function.update_of_ne hb_tmp, hb0]
  · intro reg h1 h2 h3 h4 h5 h6
    simp [hm0, h6, hoth0 reg h1 h2 h3 h4 h5 h6]

/-- Binary restoring long division `(rQ, rRem) := (rA / rB, rA % rB)` for `rA < 2 ^ bitBound`
and `0 < rB` with `2 * rB ≤ 2 ^ w` and `bitBound ≤ w`. -/
def rDivModConstBits (rQ rRem rA rB rI rBit rOne rSh rCond : Fin 16)
    (bitBound : ℕ) : RStmt :=
  rSeqList
    [ rImm rQ 0,
      rImm rRem 0,
      rImm rI 0,
      rImm rOne 1,
      rImm rBit bitBound,
      .whileLt rI rBit
        (rSeqList
          [ rSub rSh rBit rOne,
            rSub rSh rSh rI,
            rShr rCond rA rSh,
            rBand rCond rCond rOne,
            rShl rRem rRem rOne,
            rAdd rRem rRem rCond,
            rShl rQ rQ rOne,
            rUlt rCond rRem rB,
            .ifZero rCond
              (rSeqList [rSub rRem rRem rB, rAdd rQ rQ rOne])
              .nop,
            rAdd rI rI rOne ]) ]

lemma rDivModConstBits_safe {rQ rRem rA rB rI rBit rOne rSh rCond : Fin 16} {bitBound : ℕ}
    (hq : rQ ≠ rZeroReg ∧ rQ ≠ rTmpReg) (hr : rRem ≠ rZeroReg ∧ rRem ≠ rTmpReg)
    (hi : rI ≠ rZeroReg ∧ rI ≠ rTmpReg) (hb : rBit ≠ rZeroReg ∧ rBit ≠ rTmpReg)
    (h1 : rOne ≠ rZeroReg ∧ rOne ≠ rTmpReg) (hs : rSh ≠ rZeroReg ∧ rSh ≠ rTmpReg)
    (hc : rCond ≠ rZeroReg ∧ rCond ≠ rTmpReg) :
    (rDivModConstBits rQ rRem rA rB rI rBit rOne rSh rCond bitBound).SafeRegs := by
  apply rSeqList_safe
  intro s hs0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
  rcases hs0 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rImm_safe _ hq _
  · exact rImm_safe _ hr _
  · exact rImm_safe _ hi _
  · exact rImm_safe _ h1 _
  · exact rImm_safe _ hb _
  · apply rSeqList_safe
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rSub_safe _ _ _ hs
    · exact rSub_safe _ _ _ hs
    · exact rShr_safe _ _ _ hc
    · exact rBand_safe _ _ _ hc
    · exact rShl_safe _ _ _ hr
    · exact rAdd_safe _ _ _ hr
    · exact rShl_safe _ _ _ hq
    · exact rUlt_safe _ _ _ hc
    · exact ⟨rSeqList_safe _ (fun u hu => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact rSub_safe _ _ _ hr
        · exact rAdd_safe _ _ _ hq), trivial⟩
    · exact rAdd_safe _ _ _ hi

lemma rDivModConstBits_choiceFree {rQ rRem rA rB rI rBit rOne rSh rCond : Fin 16} {bitBound : ℕ} :
    (rDivModConstBits rQ rRem rA rB rI rBit rOne rSh rCond bitBound).ChoiceFree := by
  simp [rDivModConstBits, rSeqList, RStmt.ChoiceFree, rImm, rSub, rShr, rBand, rShl, rAdd, rUlt]

private lemma divMod_prefix_step (va bitBound i vb : ℕ) (hi : i < bitBound) (hvb : 0 < vb) :
    let pref := va / 2 ^ (bitBound - i)
    let pref' := va / 2 ^ (bitBound - (i + 1))
    let bit := (va >>> (bitBound - 1 - i)) &&& 1
    let rem1 := 2 * (pref % vb) + bit
    pref' = 2 * pref + bit ∧
      (rem1 < vb → pref' / vb = 2 * (pref / vb) ∧ pref' % vb = rem1) ∧
      (vb ≤ rem1 → pref' / vb = 2 * (pref / vb) + 1 ∧ pref' % vb = rem1 - vb) := by
  intro pref pref' bit rem1
  have hsh_eq : bitBound - i = (bitBound - (i + 1)) + 1 := by omega
  have hsh_eq2 : bitBound - 1 - i = bitBound - (i + 1) := by omega
  have hbit_mod : bit = pref' % 2 := by
    dsimp only [bit, pref']
    rw [hsh_eq2, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have hpref_div : pref = pref' / 2 := by
    dsimp only [pref, pref']
    rw [hsh_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  have hpref' : pref' = 2 * pref + bit := by omega
  refine ⟨hpref', ?_, ?_⟩
  · intro hlt
    have hdm := Nat.div_add_mod pref vb
    have h1 : pref' = (2 * (pref / vb)) * vb + rem1 := by
      dsimp only [rem1]; linarith
    refine ⟨?_, ?_⟩
    · calc pref' / vb = ((2 * (pref / vb)) * vb + rem1) / vb := by rw [h1]
        _ = 2 * (pref / vb) + rem1 / vb := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hvb, Nat.add_comm]
        _ = 2 * (pref / vb) := by rw [Nat.div_eq_of_lt hlt, Nat.add_zero]
    · calc pref' % vb = ((2 * (pref / vb)) * vb + rem1) % vb := by rw [h1]
        _ = rem1 % vb := by rw [Nat.mul_comm, Nat.mul_add_mod_self_left]
        _ = rem1 := Nat.mod_eq_of_lt hlt
  · intro hge
    have hrem_lt : rem1 < 2 * vb := by
      have hm := Nat.mod_lt pref hvb
      have hb2 : bit ≤ 1 := by rw [hbit_mod]; omega
      dsimp only [rem1]; omega
    have hdm := Nat.div_add_mod pref vb
    have hlt_sub : rem1 - vb < vb := by dsimp only [rem1] at *; omega
    have hrem_eq : 2 * (pref % vb) + bit = vb + (rem1 - vb) := by dsimp only [rem1]; omega
    have h1 : pref' = (2 * (pref / vb) + 1) * vb + (rem1 - vb) := by
      calc pref' = 2 * (vb * (pref / vb) + pref % vb) + bit := by rw [hpref', hdm]
        _ = 2 * (vb * (pref / vb)) + (vb + (rem1 - vb)) := by
          rw [Nat.mul_add, Nat.add_assoc, hrem_eq]
        _ = (2 * (pref / vb) + 1) * vb + (rem1 - vb) := by ring
    refine ⟨?_, ?_⟩
    · calc pref' / vb = ((2 * (pref / vb) + 1) * vb + (rem1 - vb)) / vb := by rw [h1]
        _ = 2 * (pref / vb) + 1 + (rem1 - vb) / vb := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hvb, Nat.add_comm]
        _ = 2 * (pref / vb) + 1 := by rw [Nat.div_eq_of_lt hlt_sub, Nat.add_zero]
    · calc pref' % vb = ((2 * (pref / vb) + 1) * vb + (rem1 - vb)) % vb := by rw [h1]
        _ = (rem1 - vb) % vb := by rw [Nat.mul_comm, Nat.mul_add_mod_self_left]
        _ = rem1 - vb := Nat.mod_eq_of_lt hlt_sub

lemma evalRStmt_rDivModConstBits (w R A u : ℕ) (Dc : ℕ → ℕ)
    (rQ rRem rA rB rI rBit rOne rSh rCond : Fin 16) (bitBound : ℕ)
    (hq : rQ ≠ rZeroReg ∧ rQ ≠ rTmpReg) (hr : rRem ≠ rZeroReg ∧ rRem ≠ rTmpReg)
    (hi : rI ≠ rZeroReg ∧ rI ≠ rTmpReg) (hb : rBit ≠ rZeroReg ∧ rBit ≠ rTmpReg)
    (h1 : rOne ≠ rZeroReg ∧ rOne ≠ rTmpReg) (hs : rSh ≠ rZeroReg ∧ rSh ≠ rTmpReg)
    (hc : rCond ≠ rZeroReg ∧ rCond ≠ rTmpReg)
    (ha_tmp : rA ≠ rTmpReg) (hb_tmp : rB ≠ rTmpReg)
    (hd_qa : rQ ≠ rA) (hd_qb : rQ ≠ rB) (hd_qr : rQ ≠ rRem) (hd_qi : rQ ≠ rI)
    (hd_qB : rQ ≠ rBit) (hd_q1 : rQ ≠ rOne) (hd_qs : rQ ≠ rSh) (hd_qc : rQ ≠ rCond)
    (hd_ra : rRem ≠ rA) (hd_rb : rRem ≠ rB) (hd_ri : rRem ≠ rI) (hd_rB : rRem ≠ rBit)
    (hd_r1 : rRem ≠ rOne) (hd_rs : rRem ≠ rSh) (hd_rc : rRem ≠ rCond)
    (hd_ia : rI ≠ rA) (hd_ib : rI ≠ rB) (hd_iB : rI ≠ rBit) (hd_i1 : rI ≠ rOne)
    (hd_is : rI ≠ rSh) (hd_ic : rI ≠ rCond)
    (hd_Ba : rBit ≠ rA) (hd_Bb : rBit ≠ rB) (hd_B1 : rBit ≠ rOne) (hd_Bs : rBit ≠ rSh)
    (hd_Bc : rBit ≠ rCond)
    (hd_1a : rOne ≠ rA) (hd_1b : rOne ≠ rB) (hd_1s : rOne ≠ rSh) (hd_1c : rOne ≠ rCond)
    (hd_sa : rSh ≠ rA) (hd_sb : rSh ≠ rB) (_hd_sc : rSh ≠ rCond)
    (hd_ca : rCond ≠ rA) (hd_cb : rCond ≠ rB)
    (hbw : bitBound < w) (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hz : m.regs rZeroReg = 0)
    (hva : m.regs rA < 2 ^ bitBound) (hvb_pos : 0 < m.regs rB)
    (hvb_2 : 2 * m.regs rB ≤ 2 ^ w)
    (hrem : 96 * bitBound + 42 ≤ rem)
    (hpc : m.pc + 5 * (rDivModConstBits rQ rRem rA rB rI rBit rOne rSh rCond bitBound).instrCount
      < 2 ^ w) :
    ∃ m' r' rem',
      evalRStmt w R A u Dc (fun _ => false)
        (rDivModConstBits rQ rRem rA rB rI rBit rOne rSh rCond bitBound) m r rem =
        some (.exited m' r' rem') ∧
      m'.padded = false ∧ m'.halted = none ∧ m'.regs rZeroReg = 0 ∧
      m'.pc = m.pc + 5 * (rDivModConstBits rQ rRem rA rB rI rBit rOne rSh rCond
        bitBound).instrCount ∧
      m'.regs rQ = m.regs rA / m.regs rB ∧ m'.regs rRem = m.regs rA % m.regs rB ∧
      m'.regs rA = m.regs rA ∧ m'.regs rB = m.regs rB ∧
      m'.workMem = m.workMem ∧ m'.outMem = m.outMem ∧
      rem ≤ rem' + (96 * bitBound + 42) ∧ r' = r + (rem - rem') ∧
      (∀ reg, reg ≠ rQ → reg ≠ rRem → reg ≠ rI → reg ≠ rBit → reg ≠ rOne → reg ≠ rSh →
        reg ≠ rCond → reg ≠ rTmpReg → m'.regs reg = m.regs reg) := by
  classical
  let va := m.regs rA
  let vb := m.regs rB
  let body := rSeqList
    [ rSub rSh rBit rOne, rSub rSh rSh rI, rShr rCond rA rSh, rBand rCond rCond rOne,
      rShl rRem rRem rOne, rAdd rRem rRem rCond, rShl rQ rQ rOne, rUlt rCond rRem rB,
      .ifZero rCond (rSeqList [rSub rRem rRem rB, rAdd rQ rQ rOne]) .nop, rAdd rI rI rOne ]
  let loop := RStmt.whileLt rI rBit body
  have hpc_ic : (rDivModConstBits rQ rRem rA rB rI rBit rOne rSh rCond bitBound).instrCount =
      5 + loop.instrCount := by
    simp [rDivModConstBits, rSeqList, rImm, loop, body, RStmt.instrCount]; omega
  have h2w1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2wb : 2 ^ bitBound < 2 ^ w := Nat.pow_lt_pow_right (by decide) hbw
  have hmaskB : ramWordMask w bitBound = bitBound :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.lt_two_pow_self) h2wb.le)
  have hmask1 : ramWordMask w 1 = 1 := Nat.mod_eq_of_lt h2w1
  dsimp only [rDivModConstBits, rSeqList, rImm]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rQ 0 0 0 m r rem hp hh (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, hp, hh, Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte,
    show m.pc + 5 < 2 ^ w by omega]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rRem 0 0 0 _ (r + 6) (rem - 6) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    show m.pc + 5 + 5 < 2 ^ w by omega,
    show r + 6 + 6 = r + 12 by omega, show rem - 6 - 6 = rem - 12 by omega]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rI 0 0 0 _ (r + 12) (rem - 12) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    show m.pc + 5 + 5 + 5 < 2 ^ w by omega,
    show r + 12 + 6 = r + 18 by omega, show rem - 12 - 6 = rem - 18 by omega]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rOne 0 0 1 _ (r + 18) (rem - 18) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    hmask1, show m.pc + 5 + 5 + 5 + 5 < 2 ^ w by omega,
    show r + 18 + 6 = r + 24 by omega, show rem - 18 - 6 = rem - 24 by omega]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rBit 0 0 bitBound _ (r + 24) (rem - 24) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    hmaskB, show m.pc + 5 + 5 + 5 + 5 + 5 < 2 ^ w by omega]
  let m5 : SeqMachine :=
    { regs := Function.update (Function.update (Function.update (Function.update
        (Function.update m.regs rQ (ramWordMask w 0)) rRem (ramWordMask w 0))
        rI (ramWordMask w 0)) rOne 1) rBit bitBound,
      pc := m.pc + 5 + 5 + 5 + 5 + 5, padded := false, halted := none,
      workMem := m.workMem, outMem := m.outMem }
  let pc0 := m.pc + 25
  let Inv : ℕ → SeqMachine → Prop := fun k mx =>
    mx.padded = false ∧ mx.halted = none ∧ mx.regs rZeroReg = 0 ∧ mx.pc = pc0 ∧
    k ≤ bitBound ∧ mx.regs rI = bitBound - k ∧ mx.regs rBit = bitBound ∧
    mx.regs rOne = 1 ∧ mx.regs rA = va ∧ mx.regs rB = vb ∧
    mx.regs rQ = (va / 2 ^ k) / vb ∧ mx.regs rRem = (va / 2 ^ k) % vb ∧
    mx.workMem = m.workMem ∧ mx.outMem = m.outMem ∧
    (∀ reg, reg ≠ rQ → reg ≠ rRem → reg ≠ rI → reg ≠ rBit → reg ≠ rOne → reg ≠ rSh →
      reg ≠ rCond → reg ≠ rTmpReg → mx.regs reg = m.regs reg)
  have hInv5 : Inv bitBound m5 := by
    have hva_div : va / 2 ^ bitBound = 0 := Nat.div_eq_of_lt hva
    refine ⟨rfl, rfl, ?_, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
    · simp [m5, hq.1.symm, hr.1.symm, hi.1.symm, h1.1.symm, hb.1.symm, hz]
    · simp [m5, pc0]
    · simp [m5, hd_iB, hd_i1, ramWordMask]
    · simp [m5]
    · simp [m5, hd_B1.symm]
    · simp [m5, hd_qa.symm, hd_ra.symm, hd_ia.symm, hd_1a.symm, hd_Ba.symm, va]
    · simp [m5, hd_qb.symm, hd_rb.symm, hd_ib.symm, hd_1b.symm, hd_Bb.symm, vb]
    · simp [m5, hd_qr, hd_qi, hd_q1, hd_qB, ramWordMask, hva_div]
    · simp [m5, hd_ri, hd_r1, hd_rB, ramWordMask, hva_div]
    · intro reg hq' hr' hi' hB' h1' _ _ _
      simp [m5, hq', hr', hi', hB', h1']
  have hInv_props : ∀ k mx, Inv k mx →
      mx.padded = false ∧ mx.halted = none ∧ mx.regs rZeroReg = 0 ∧ mx.pc = pc0 ∧
      (k = 0 ↔ mx.regs rBit ≤ mx.regs rI) := by
    intro k mx hI
    rcases hI with ⟨hp', hh', hz', hpc', hkB, hi', hB', _⟩
    refine ⟨hp', hh', hz', hpc', ?_⟩
    rw [hi', hB']; omega
  have hStep : ∀ k mx rx remx, 0 < k → Inv k mx → k * 96 + 12 ≤ remx →
      ∃ m1 r1 rem1,
        evalRStmt w R A u Dc (fun _ => false) body
          { mx with regs := Function.update mx.regs rTmpReg 1, pc := pc0 + 10 }
          (rx + 12) (remx - 12) = some (.exited m1 r1 rem1) ∧
        m1.padded = false ∧ m1.halted = none ∧ m1.regs rZeroReg = 0 ∧
        remx ≤ rem1 + 96 - 6 ∧ rem1 + 12 ≤ remx ∧ 6 ≤ rem1 ∧
        Inv (k - 1) { m1 with pc := pc0 } := by
    intro k mx rx remx hkpos hI hremx
    rcases hI with ⟨hp', hh', hz', hpc', hkB, hi', hB', h1', ha', hb', hq', hrem', hwm', hom',
      hoth'⟩
    let i := bitBound - k
    have hki : bitBound - i = k := by dsimp only [i]; omega
    have hk_sub : bitBound - (i + 1) = k - 1 := by dsimp only [i]; omega
    have hsh_lt_w : k - 1 < w := by omega
    have hsh_val : k - 1 < 2 ^ w := lt_of_lt_of_le hsh_lt_w (Nat.lt_two_pow_self).le
    have hi1_lt_2w : i + 1 < 2 ^ w := by
      have : bitBound < 2 ^ bitBound := Nat.lt_two_pow_self
      omega
    have hpc_loop : pc0 + 5 * loop.instrCount < 2 ^ w := by
      rw [hpc_ic] at hpc; dsimp only [pc0]; omega
    have hpc_body : body.instrCount = 13 := by
      simp [body, rSeqList, rSub, rShr, rBand, rShl, rAdd, rUlt, RStmt.instrCount]
    have hloop_ic : loop.instrCount = 16 := by simp [loop, RStmt.instrCount, hpc_body]
    have hpc_80 : pc0 + 80 < 2 ^ w := by rw [hloop_ic] at hpc_loop; omega
    have hB_lt2w : bitBound < 2 ^ w := lt_of_lt_of_le hbw (Nat.lt_two_pow_self).le
    have hsub1 : ramWordMask w (bitBound + (2 ^ w - 1)) = bitBound - 1 := by
      unfold ramWordMask
      rw [show bitBound + (2 ^ w - 1) = 2 ^ w + (bitBound - 1) by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hsub2 : ramWordMask w ((bitBound - 1) + (2 ^ w - ramWordMask w i)) = k - 1 := by
      unfold ramWordMask
      have hi_lt2w : i < 2 ^ w := by omega
      rw [Nat.mod_eq_of_lt hi_lt2w,
        show (bitBound - 1) + (2 ^ w - i) = 2 ^ w + (k - 1) by dsimp only [i]; omega,
        Nat.add_mod_left]
      exact Nat.mod_eq_of_lt hsh_val
    have hbit_eq : ramWordMask w (va >>> (k - 1)) &&& 1 = (va >>> (k - 1)) &&& 1 := by
      unfold ramWordMask
      rw [Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.mod_mod_of_dvd]
      exact pow_dvd_pow 2 (by omega : 1 ≤ w)
    set bitV := (va >>> (k - 1)) &&& 1
    set rem1 := 2 * ((va / 2 ^ k) % vb) + bitV
    have hbit_le1 : bitV ≤ 1 := by dsimp only [bitV]; rw [Nat.and_one_is_mod]; omega
    have hrem_lt_vb : (va / 2 ^ k) % vb < vb := Nat.mod_lt _ hvb_pos
    have hrem1_lt : rem1 < 2 ^ w := by dsimp only [rem1]; omega
    have hshl_rem : ramWordMask w (((va / 2 ^ k) % vb) <<< 1) = 2 * ((va / 2 ^ k) % vb) := by
      rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
      exact Nat.mod_eq_of_lt (by omega)
    have hadd_rem : ramWordMask w (2 * ((va / 2 ^ k) % vb) + bitV) = rem1 :=
      Nat.mod_eq_of_lt hrem1_lt
    have hq_le : (va / 2 ^ k) / vb ≤ va / 2 ^ k := Nat.div_le_self _ _
    have hq_lt_pow : va / 2 ^ k < 2 ^ i := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr
      (by rw [← Nat.pow_add, show i + k = bitBound by dsimp only [i]; omega]; exact hva)
    have hq2_lt : 2 * ((va / 2 ^ k) / vb) + 1 < 2 ^ w := by
      have h2 : 2 ^ (i + 1) ≤ 2 ^ bitBound := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ bitBound < 2 ^ w := h2wb
      rw [Nat.pow_succ, Nat.mul_comm] at h2
      omega
    have hshl_q : ramWordMask w (((va / 2 ^ k) / vb) <<< 1) = 2 * ((va / 2 ^ k) / vb) := by
      rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
      exact Nat.mod_eq_of_lt (by omega)
    have hr1_reg : Function.update mx.regs rTmpReg 1 rOne = 1 := by
      rw [Function.update_of_ne h1.2, h1']
    have hrB_reg : Function.update mx.regs rTmpReg 1 rBit = bitBound := by
      rw [Function.update_of_ne hb.2, hB']
    have hri_reg : Function.update mx.regs rTmpReg 1 rI = i := by
      rw [Function.update_of_ne hi.2, hi']
    have hra_reg : Function.update mx.regs rTmpReg 1 rA = va := by
      rw [Function.update_of_ne ha_tmp, ha']
    have hrb_reg : Function.update mx.regs rTmpReg 1 rB = vb := by
      rw [Function.update_of_ne hb_tmp, hb']
    have hrr_reg : Function.update mx.regs rTmpReg 1 rRem = (va / 2 ^ k) % vb := by
      rw [Function.update_of_ne hr.2, hrem']
    have hrq_reg : Function.update mx.regs rTmpReg 1 rQ = (va / 2 ^ k) / vb := by
      rw [Function.update_of_ne hq.2, hq']
    dsimp only [body, rSeqList, rSub, rShr, rBand, rShl, rAdd, rUlt]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rSh rBit rOne 0 _ (rx + 12) (remx - 12) (by exact hp') (by exact hh') (by omega)
      (fun _ _ => rfl)]
    simp only [execSingleOp, hp', hh', Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte,
      hrB_reg, hr1_reg, hmask1, hsub1, show pc0 + 10 + 5 < 2 ^ w by omega,
      show rx + 12 + 6 = rx + 18 by omega, show remx - 12 - 6 = remx - 18 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rSh rSh rI 0 _ (rx + 18) (remx - 18) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_self, Function.update_of_ne hd_is, hri_reg, hsub2,
      show pc0 + 10 + 5 + 5 < 2 ^ w by omega,
      show rx + 18 + 6 = rx + 24 by omega, show remx - 18 - 6 = remx - 24 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rCond rA rSh 0 _ (rx + 24) (remx - 24) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_self, Function.update_of_ne hd_sa.symm, hra_reg, hsh_lt_w,
      show pc0 + 10 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 24 + 6 = rx + 30 by omega, show remx - 24 - 6 = remx - 30 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rCond rCond rOne 0 _ (rx + 30) (remx - 30) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_self, Function.update_of_ne hd_1c, Function.update_of_ne hd_1s,
      hr1_reg, hbit_eq, show pc0 + 10 + 5 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 30 + 6 = rx + 36 by omega, show remx - 30 - 6 = remx - 36 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rRem rRem rOne 0 _ (rx + 36) (remx - 36) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_of_ne hd_rc, Function.update_of_ne hd_rs, hrr_reg,
      Function.update_of_ne hd_1c, Function.update_of_ne hd_1s, hr1_reg,
      show 1 < w by omega, hshl_rem, show pc0 + 10 + 5 + 5 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 36 + 6 = rx + 42 by omega, show remx - 36 - 6 = remx - 42 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rRem rRem rCond 0 _ (rx + 42) (remx - 42) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_self, Function.update_of_ne hd_rc.symm, hadd_rem,
      show pc0 + 10 + 5 + 5 + 5 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 42 + 6 = rx + 48 by omega, show remx - 42 - 6 = remx - 48 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rQ rQ rOne 0 _ (rx + 48) (remx - 48) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_of_ne hd_qr, Function.update_of_ne hd_qc, Function.update_of_ne hd_qs,
      hrq_reg, Function.update_of_ne hd_r1.symm, Function.update_of_ne hd_1c,
      Function.update_of_ne hd_1s, hr1_reg, show 1 < w by omega, hshl_q,
      show pc0 + 10 + 5 + 5 + 5 + 5 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 48 + 6 = rx + 54 by omega, show remx - 48 - 6 = remx - 54 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rCond rRem rB 0 _ (rx + 54) (remx - 54) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_of_ne hd_qr.symm, Function.update_self, Function.update_of_ne hd_qb.symm,
      Function.update_of_ne hd_rb.symm, Function.update_of_ne hd_cb.symm,
      Function.update_of_ne hd_sb.symm, hrb_reg,
      show pc0 + 10 + 5 + 5 + 5 + 5 + 5 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 54 + 6 = rx + 60 by omega, show remx - 54 - 6 = remx - 60 by omega]
    have hstep_math := divMod_prefix_step va bitBound i vb (by dsimp only [i]; omega) hvb_pos
    rw [hki, hk_sub] at hstep_math
    have hbit_math : (va >>> (bitBound - 1 - i)) &&& 1 = bitV := by
      congr 1; congr 1; dsimp only [i]; omega
    rw [hbit_math] at hstep_math
    rcases hstep_math with ⟨_, hlt_m, hge_m⟩
    have hif_pc : pc0 + 50 + 5 * (RStmt.ifZero rCond
        ((RStmt.single RAMOpcode.sub rRem rRem rB 0).seq
          (RStmt.single RAMOpcode.add rQ rQ rOne 0)) .nop).instrCount < 2 ^ w := by
      simp [RStmt.instrCount]; omega
    let mIf : SeqMachine :=
      { regs := Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update
          (Function.update mx.regs rTmpReg 1) rSh (bitBound - 1)) rSh (k - 1))
          rCond (ramWordMask w (va >>> (k - 1)))) rCond bitV)
          rRem (2 * (va / 2 ^ k % vb))) rRem rem1) rQ (2 * (va / 2 ^ k / vb)))
          rCond (if rem1 < vb then 1 else 0),
        pc := pc0 + 50, padded := false, halted := none,
        workMem := mx.workMem, outMem := mx.outMem }
    rw [evalRStmt_seq, show pc0 + 10 + 5 + 5 + 5 + 5 + 5 + 5 + 5 + 5 = pc0 + 50 by omega]
    by_cases hcmp : rem1 < vb
    · have hlt_res := hlt_m hcmp
      have hnop_ev : evalRStmt w R A u Dc (fun _ => false) .nop
          { mIf with pc := mIf.pc + 5 } (rx + 66) (remx - 66) =
          some (.exited { mIf with pc := mIf.pc + 5 } (rx + 66) (remx - 66)) := by
        rw [evalRStmt]
      have hz_nop : mIf.regs rZeroReg = 0 := by
        simp [mIf, hc.1.symm, hq.1.symm, hr.1.symm, hs.1.symm,
          show rZeroReg ≠ rTmpReg by decide, hz']
      have hnz_cond : mIf.regs rCond ≠ 0 := by simp [mIf, hcmp]
      rw [evalRStmt_ifZero_false_allFalse w R A u Dc rCond
        ((RStmt.single RAMOpcode.sub rRem rRem rB 0).seq
          (RStmt.single RAMOpcode.add rQ rQ rOne 0)) .nop
        mIf { mIf with pc := mIf.pc + 5 } (rx + 60) (rx + 66) (remx - 60) (remx - 66)
        rfl rfl (by omega) hif_pc hnz_cond
        (by simpa [show rx + 60 + 6 = rx + 66 by omega,
          show remx - 60 - 6 = remx - 66 by omega] using hnop_ev)
        rfl rfl hz_nop (by omega)]
      dsimp only [mIf]
      rw [show rx + 66 + 6 = rx + 72 by omega, show remx - 66 - 6 = remx - 72 by omega]
      rw [evalRStmt_nonctrl w R A u Dc (fun _ => false)
        ⟨by decide, by decide, by decide, by decide⟩
        rI rI rOne 0 _ (rx + 72) (remx - 72) rfl rfl (by omega) (fun _ _ => rfl)]
      have hmask_ip1 : ramWordMask w (i + 1) = i + 1 := Nat.mod_eq_of_lt hi1_lt_2w
      simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
        Function.update_of_ne hd_ic, Function.update_of_ne hd_qi.symm,
        Function.update_of_ne hd_ri.symm, Function.update_of_ne hd_is, hri_reg,
        Function.update_of_ne hd_1c, Function.update_of_ne hd_q1.symm,
        Function.update_of_ne hd_r1.symm, Function.update_of_ne hd_1s, hr1_reg, hmask_ip1,
        show pc0 + 50 + 5 * (RStmt.ifZero rCond
          ((RStmt.single RAMOpcode.sub rRem rRem rB 0).seq
            (RStmt.single RAMOpcode.add rQ rQ rOne 0)) .nop).instrCount + 5 < 2 ^ w by
          simp [RStmt.instrCount]; omega]
      refine ⟨_, rx + 78, remx - 78, rfl, rfl, rfl, ?_, by omega, by omega, by omega, ?_⟩
      · simp [hi.1.symm, hc.1.symm, hq.1.symm, hr.1.symm, hs.1.symm,
          show rZeroReg ≠ rTmpReg by decide, hz']
      · refine ⟨rfl, rfl, ?_, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwm', hom', ?_⟩
        · simp [hi.1.symm, hc.1.symm, hq.1.symm, hr.1.symm, hs.1.symm,
            show rZeroReg ≠ rTmpReg by decide, hz']
        · simp [show bitBound - (k - 1) = i + 1 by dsimp only [i]; omega]
        · simp [hd_iB.symm, hd_Bc, hd_qB.symm, hd_rB.symm, hd_Bs, hb.2, hB']
        · simp [hd_i1.symm, hd_1c, hd_q1.symm, hd_r1.symm, hd_1s, h1.2, h1']
        · simp [hd_ia.symm, hd_ca.symm, hd_qa.symm, hd_ra.symm, hd_sa.symm, ha_tmp, ha']
        · simp [hd_ib.symm, hd_cb.symm, hd_qb.symm, hd_rb.symm, hd_sb.symm, hb_tmp, hb']
        · simp [hd_qi, hd_qc, hlt_res.1]
        · simp [hd_ri, hd_rc, hd_qr.symm, hlt_res.2, rem1]
        · intro reg h1r h2r h3r h4r h5r h6r h7r h8r
          simp [h1r, h2r, h3r, h6r, h7r, h8r, hoth' reg h1r h2r h3r h4r h5r h6r h7r h8r]
    · have hge : vb ≤ rem1 := by omega
      have hge_res := hge_m hge
      have hsub_rem : ramWordMask w (rem1 + (2 ^ w - vb)) = rem1 - vb := by
        unfold ramWordMask
        rw [show rem1 + (2 ^ w - vb) = 2 ^ w + (rem1 - vb) by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      have hmask_vb : ramWordMask w vb = vb := Nat.mod_eq_of_lt (by omega)
      have hadd_q : ramWordMask w (2 * ((va / 2 ^ k) / vb) + 1) = 2 * ((va / 2 ^ k) / vb) + 1 :=
        Nat.mod_eq_of_lt hq2_lt
      rw [evalRStmt_ifZero_true_allFalse w R A u Dc rCond
        ((RStmt.single RAMOpcode.sub rRem rRem rB 0).seq
          (RStmt.single RAMOpcode.add rQ rQ rOne 0)) .nop
        mIf (rx + 60) (remx - 60) rfl rfl (by omega) hif_pc (by simp [mIf, hcmp])]
      dsimp only [mIf]
      rw [show rx + 60 + 6 = rx + 66 by omega, show remx - 60 - 6 = remx - 66 by omega]
      rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc (fun _ => false)
        ⟨by decide, by decide, by decide, by decide⟩
        rRem rRem rB 0 _ (rx + 66) (remx - 66) rfl rfl (by omega) (fun _ _ => rfl)]
      simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
        Function.update_of_ne hd_rc, Function.update_of_ne hd_qr.symm, Function.update_self,
        Function.update_of_ne hd_cb.symm, Function.update_of_ne hd_qb.symm,
        Function.update_of_ne hd_rb.symm, Function.update_of_ne hd_sb.symm, hrb_reg,
        hmask_vb, hsub_rem, show rx + 66 + 6 = rx + 72 by omega,
        show remx - 66 - 6 = remx - 72 by omega,
        show pc0 + 50 + 5 + 5 * RStmt.nop.instrCount + 5 + 5 < 2 ^ w by
          simp [RStmt.instrCount]; omega]
      rw [evalRStmt_nonctrl w R A u Dc (fun _ => false)
        ⟨by decide, by decide, by decide, by decide⟩
        rQ rQ rOne 0 _ (rx + 72) (remx - 72) rfl rfl (by omega) (fun _ _ => rfl)]
      simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
        Function.update_of_ne hd_qr, Function.update_of_ne hd_qc, Function.update_self,
        Function.update_of_ne hd_r1.symm, Function.update_of_ne hd_1c,
        Function.update_of_ne hd_q1.symm, Function.update_of_ne hd_1s, hr1_reg, hadd_q,
        show rx + 72 + 6 = rx + 78 by omega, show remx - 72 - 6 = remx - 78 by omega,
        show pc0 + 50 + 5 + 5 * RStmt.nop.instrCount + 5 + 5 + 5 < 2 ^ w by
          simp [RStmt.instrCount]; omega]
      rw [evalRStmt_nonctrl w R A u Dc (fun _ => false)
        ⟨by decide, by decide, by decide, by decide⟩
        rI rI rOne 0 _ (rx + 78) (remx - 78) rfl rfl (by omega) (fun _ _ => rfl)]
      have hmask_ip1 : ramWordMask w (i + 1) = i + 1 := Nat.mod_eq_of_lt hi1_lt_2w
      simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
        Function.update_of_ne hd_qi.symm, Function.update_of_ne hd_ri.symm,
        Function.update_of_ne hd_ic, Function.update_of_ne hd_is, hri_reg,
        Function.update_of_ne hd_q1.symm, Function.update_of_ne hd_r1.symm,
        Function.update_of_ne hd_1c, Function.update_of_ne hd_1s, hr1_reg, hmask_ip1,
        show pc0 + 50 + 5 + 5 * RStmt.nop.instrCount + 5 + 5 + 5 + 5 < 2 ^ w by
          simp [RStmt.instrCount]; omega]
      refine ⟨_, rx + 84, remx - 84, rfl, rfl, rfl, ?_, by omega, by omega, by omega, ?_⟩
      · simp [hi.1.symm, hc.1.symm, hq.1.symm, hr.1.symm, hs.1.symm,
          show rZeroReg ≠ rTmpReg by decide, hz']
      · refine ⟨rfl, rfl, ?_, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwm', hom', ?_⟩
        · simp [hi.1.symm, hc.1.symm, hq.1.symm, hr.1.symm, hs.1.symm,
            show rZeroReg ≠ rTmpReg by decide, hz']
        · simp [show bitBound - (k - 1) = i + 1 by dsimp only [i]; omega]
        · simp [hd_iB.symm, hd_Bc, hd_qB.symm, hd_rB.symm, hd_Bs, hb.2, hB']
        · simp [hd_i1.symm, hd_1c, hd_q1.symm, hd_r1.symm, hd_1s, h1.2, h1']
        · simp [hd_ia.symm, hd_ca.symm, hd_qa.symm, hd_ra.symm, hd_sa.symm, ha_tmp, ha']
        · simp [hd_ib.symm, hd_cb.symm, hd_qb.symm, hd_rb.symm, hd_sb.symm, hb_tmp, hb']
        · simp [hd_qi, hge_res.1]
        · simp [hd_ri, hd_qr.symm, hge_res.2, rem1]
        · intro reg h1r h2r h3r h4r h5r h6r h7r h8r
          simp [h1r, h2r, h3r, h6r, h7r, h8r, hoth' reg h1r h2r h3r h4r h5r h6r h7r h8r]
  have hpc_loop : pc0 + 5 * loop.instrCount < 2 ^ w := by
    rw [hpc_ic] at hpc; dsimp only [pc0]; omega
  obtain ⟨m', r', rem', hevW, hpcW, _, hremW, hrW, m0, hI0, hm0⟩ :=
    evalRStmt_whileLt_allFalse_inv w R A u Dc rI rBit body pc0 Inv 96 hInv_props hStep hpc_loop
      bitBound m5 (r + 30) (rem - 30) hInv5 (by omega)
  rcases hI0 with ⟨hp0, hh0, hz0, _, _, _, _, _, ha0, hb0, hq0, hrem0, hwm0, hom0, hoth0⟩
  dsimp only [body, rSeqList] at hevW
  have hrem_leW := (evalRStmt_progress w R A u Dc (fun _ => false) (rem - 30) _
    m5 m' (r + 30) r' rem' hevW).1
  rw [show r + 24 + 6 = r + 30 by omega, show rem - 24 - 6 = rem - 30 by omega, hevW]
  refine ⟨m', r', rem', rfl, by simp [hm0, hp0], by simp [hm0, hh0], ?_, ?_, ?_, ?_, ?_, ?_,
    by simp [hm0, hwm0], by simp [hm0, hom0], by omega, by omega, ?_⟩
  · simp [hm0, show rZeroReg ≠ rTmpReg by decide, hz0]
  · rw [hm0]; dsimp only [pc0]
    change m.pc + 25 + 5 * loop.instrCount =
      m.pc + 5 * (rDivModConstBits rQ rRem rA rB rI rBit rOne rSh rCond bitBound).instrCount
    rw [hpc_ic]; omega
  · rw [hm0]; dsimp only; rw [Function.update_of_ne hq.2, hq0, pow_zero, Nat.div_one]
  · rw [hm0]; dsimp only; rw [Function.update_of_ne hr.2, hrem0, pow_zero, Nat.div_one]
  · rw [hm0]; dsimp only; rw [Function.update_of_ne ha_tmp, ha0]
  · rw [hm0]; dsimp only; rw [Function.update_of_ne hb_tmp, hb0]
  · intro reg h1r h2r h3r h4r h5r h6r h7r h8r
    simp [hm0, h8r, hoth0 reg h1r h2r h3r h4r h5r h6r h7r h8r]

/-! ### Part 3F: `RStmt` Serialized Job Emitter Matching `packJobsStep` -/

/-- Emit a single job of length `rJbLen` stored in `workMem[rJbStart .. rJbStart + rJbLen - 1]`
into `outMem` using running block cursor `(rProc, rPos, rOutAddr = rProc + R * rPos)`, matching
`packJobsStep w u16` verbatim. -/
def rEmitSerializedJob (w R u16 : ℕ)
    (rProc rPos rOutAddr rJbStart rJbLen rI rBit rOne rTmp1 rTmp2 rTmp3 : Fin 16) : RStmt :=
  rSeqList
    [ rImm rTmp1 (1 + w),
      rAdd rTmp1 rTmp1 rJbLen,
      rAdd rTmp2 rPos rTmp1,
      rImm rTmp3 (u16 + 1),
      rUlt rTmp1 rTmp2 rTmp3,
      .ifZero rTmp1
        (rSeqList [rImm rOne 1, rAdd rProc rProc rOne, rImm rPos 0, rCopy rOutAddr rProc])
        .nop,
      rImm rTmp3 R,
      rAssertLt rProc rTmp3 rTmp1,
      rImm rOne 1,
      rStoreOut rOne rOutAddr,
      rAdd rPos rPos rOne,
      rAdd rOutAddr rOutAddr rTmp3,
      rImm rI 0,
      rImm rTmp2 w,
      .whileLt rI rTmp2
        (rSeqList
          [ rSub rTmp1 rTmp2 rOne,
            rSub rTmp1 rTmp1 rI,
            rShr rBit rJbLen rTmp1,
            rBand rBit rBit rOne,
            rStoreOut rBit rOutAddr,
            rAdd rPos rPos rOne,
            rAdd rOutAddr rOutAddr rTmp3,
            rAdd rI rI rOne ]),
      rImm rI 0,
      .whileLt rI rJbLen
        (rSeqList
          [ rAdd rTmp1 rJbStart rI,
            rLoadWork rBit rTmp1,
            rStoreOut rBit rOutAddr,
            rAdd rPos rPos rOne,
            rAdd rOutAddr rOutAddr rTmp3,
            rAdd rI rI rOne ]) ]

lemma rEmitSerializedJob_safe (w R u16 : ℕ)
    {rProc rPos rOutAddr rJbStart rJbLen rI rBit rOne rTmp1 rTmp2 rTmp3 : Fin 16}
    (hp : rProc ≠ rZeroReg ∧ rProc ≠ rTmpReg)
    (hpos : rPos ≠ rZeroReg ∧ rPos ≠ rTmpReg)
    (hoa : rOutAddr ≠ rZeroReg ∧ rOutAddr ≠ rTmpReg)
    (hi : rI ≠ rZeroReg ∧ rI ≠ rTmpReg)
    (hb : rBit ≠ rZeroReg ∧ rBit ≠ rTmpReg)
    (h1 : rOne ≠ rZeroReg ∧ rOne ≠ rTmpReg)
    (ht1 : rTmp1 ≠ rZeroReg ∧ rTmp1 ≠ rTmpReg)
    (ht2 : rTmp2 ≠ rZeroReg ∧ rTmp2 ≠ rTmpReg)
    (ht3 : rTmp3 ≠ rZeroReg ∧ rTmp3 ≠ rTmpReg) :
    (rEmitSerializedJob w R u16 rProc rPos rOutAddr rJbStart rJbLen rI rBit rOne
      rTmp1 rTmp2 rTmp3).SafeRegs := by
  apply rSeqList_safe
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  · exact rImm_safe _ ht1 _
  · exact rAdd_safe _ _ _ ht1
  · exact rAdd_safe _ _ _ ht2
  · exact rImm_safe _ ht3 _
  · exact rUlt_safe _ _ _ ht1
  · exact ⟨rSeqList_safe _ (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact rImm_safe _ h1 _
      · exact rAdd_safe _ _ _ hp
      · exact rImm_safe _ hpos _
      · exact rCopy_safe _ _ hoa), trivial⟩
  · exact rImm_safe _ ht3 _
  · exact rSeqList_safe _ (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact rUlt_safe _ _ _ ht1
      · exact ⟨rReject_safe, trivial⟩)
  · exact rImm_safe _ h1 _
  · exact rStoreOut_safe _ _ h1
  · exact rAdd_safe _ _ _ hpos
  · exact rAdd_safe _ _ _ hoa
  · exact rImm_safe _ hi _
  · exact rImm_safe _ ht2 _
  · apply rSeqList_safe
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rSub_safe _ _ _ ht1
    · exact rSub_safe _ _ _ ht1
    · exact rShr_safe _ _ _ hb
    · exact rBand_safe _ _ _ hb
    · exact rStoreOut_safe _ _ hb
    · exact rAdd_safe _ _ _ hpos
    · exact rAdd_safe _ _ _ hoa
    · exact rAdd_safe _ _ _ hi
  · exact rImm_safe _ hi _
  · apply rSeqList_safe
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rAdd_safe _ _ _ ht1
    · exact rLoadWork_safe _ _ hb
    · exact rStoreOut_safe _ _ hb
    · exact rAdd_safe _ _ _ hpos
    · exact rAdd_safe _ _ _ hoa
    · exact rAdd_safe _ _ _ hi

lemma rEmitSerializedJob_choiceFree (w R u16 : ℕ)
    (rProc rPos rOutAddr rJbStart rJbLen rI rBit rOne rTmp1 rTmp2 rTmp3 : Fin 16) :
    (rEmitSerializedJob w R u16 rProc rPos rOutAddr rJbStart rJbLen rI rBit rOne
      rTmp1 rTmp2 rTmp3).ChoiceFree := by
  simp [rEmitSerializedJob, rSeqList, RStmt.ChoiceFree, rAssertLt, rAssertNonZero, rReject,
    rImm, rAdd, rCopy, rUlt, rStoreOut, rSub, rShr, rBand, rLoadWork]

private lemma proc_mul_add_inj {R p₁ p₂ b₁ b₂ : ℕ} (hp₁ : p₁ < R) (hp₂ : p₂ < R)
    (heq : p₁ + R * b₁ = p₂ + R * b₂) : p₁ = p₂ ∧ b₁ = b₂ := by
  have h1 : (p₁ + R * b₁) % R = p₁ := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.mul_add_mod_self_right]; exact Nat.mod_eq_of_lt hp₁
  have h2 : (p₂ + R * b₂) % R = p₂ := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.mul_add_mod_self_right]; exact Nat.mod_eq_of_lt hp₂
  have hp : p₁ = p₂ := by rw [← h1, heq, h2]
  have hR : 0 < R := Nat.lt_of_le_of_lt (Nat.zero_le _) hp₁
  refine ⟨hp, ?_⟩
  subst hp
  exact Nat.eq_of_mul_eq_mul_left hR (by omega)

private lemma evalRStmt_rEmitLenLoop (w R A u : ℕ) (Dc : ℕ → ℕ)
    (rPos rOutAddr rJbLen rI rBit rOne rTmp1 rTmp2 rTmp3 : Fin 16)
    (hp : rPos ≠ rZeroReg ∧ rPos ≠ rTmpReg) (hoa : rOutAddr ≠ rZeroReg ∧ rOutAddr ≠ rTmpReg)
    (hi : rI ≠ rZeroReg ∧ rI ≠ rTmpReg) (hb : rBit ≠ rZeroReg ∧ rBit ≠ rTmpReg)
    (h1 : rOne ≠ rZeroReg ∧ rOne ≠ rTmpReg) (ht1 : rTmp1 ≠ rZeroReg ∧ rTmp1 ≠ rTmpReg)
    (ht2 : rTmp2 ≠ rZeroReg ∧ rTmp2 ≠ rTmpReg) (ht3 : rTmp3 ≠ rZeroReg ∧ rTmp3 ≠ rTmpReg)
    (hjbL_tmp : rJbLen ≠ rTmpReg)
    (hd_p_oa : rPos ≠ rOutAddr) (hd_p_jb : rPos ≠ rJbLen) (hd_p_i : rPos ≠ rI)
    (hd_p_b : rPos ≠ rBit) (hd_p_1 : rPos ≠ rOne) (hd_p_t1 : rPos ≠ rTmp1)
    (hd_p_t2 : rPos ≠ rTmp2) (hd_p_t3 : rPos ≠ rTmp3)
    (hd_oa_jb : rOutAddr ≠ rJbLen) (hd_oa_i : rOutAddr ≠ rI) (hd_oa_b : rOutAddr ≠ rBit)
    (hd_oa_1 : rOutAddr ≠ rOne) (hd_oa_t1 : rOutAddr ≠ rTmp1) (hd_oa_t2 : rOutAddr ≠ rTmp2)
    (hd_oa_t3 : rOutAddr ≠ rTmp3)
    (hd_i_jb : rI ≠ rJbLen) (hd_i_b : rI ≠ rBit) (hd_i_1 : rI ≠ rOne)
    (hd_i_t1 : rI ≠ rTmp1) (hd_i_t2 : rI ≠ rTmp2) (hd_i_t3 : rI ≠ rTmp3)
    (hd_b_jb : rBit ≠ rJbLen) (hd_b_1 : rBit ≠ rOne) (_hd_b_t1 : rBit ≠ rTmp1)
    (hd_b_t2 : rBit ≠ rTmp2) (hd_b_t3 : rBit ≠ rTmp3)
    (_hd_1_jb : rOne ≠ rJbLen) (hd_1_t1 : rOne ≠ rTmp1) (_hd_1_t2 : rOne ≠ rTmp2)
    (_hd_1_t3 : rOne ≠ rTmp3)
    (hd_t1_jb : rTmp1 ≠ rJbLen) (hd_t1_t2 : rTmp1 ≠ rTmp2) (hd_t1_t3 : rTmp1 ≠ rTmp3)
    (_hd_t2_jb : rTmp2 ≠ rJbLen) (_hd_t2_t3 : rTmp2 ≠ rTmp3) (_hd_t3_jb : rTmp3 ≠ rJbLen)
    (hw : 2 ≤ w) (proc pos0 u16 : ℕ) (hproc : proc < R) (hpos0 : pos0 + w ≤ u16)
    (hRu16 : R * u16 ≤ R * u / 16) (hRu16_w : R * (u16 + 1) < 2 ^ w)
    (m : SeqMachine) (r rem : ℕ)
    (hmp : m.padded = false) (hmh : m.halted = none) (hmz : m.regs rZeroReg = 0)
    (hm_pos : m.regs rPos = pos0) (hm_oa : m.regs rOutAddr = proc + R * pos0)
    (hm_t2 : m.regs rTmp2 = w) (hm_1 : m.regs rOne = 1) (hm_t3 : m.regs rTmp3 = R)
    (hm_i : m.regs rI = 0) (_hm_jb : m.regs rJbLen < 2 ^ w)
    (hrem : 66 * w + 12 ≤ rem)
    (hpc : m.pc + 5 * (RStmt.whileLt rI rTmp2 (rSeqList
      [rSub rTmp1 rTmp2 rOne, rSub rTmp1 rTmp1 rI, rShr rBit rJbLen rTmp1,
        rBand rBit rBit rOne, rStoreOut rBit rOutAddr, rAdd rPos rPos rOne,
        rAdd rOutAddr rOutAddr rTmp3, rAdd rI rI rOne])).instrCount < 2 ^ w) :
    let body := rSeqList
      [rSub rTmp1 rTmp2 rOne, rSub rTmp1 rTmp1 rI, rShr rBit rJbLen rTmp1,
        rBand rBit rBit rOne, rStoreOut rBit rOutAddr, rAdd rPos rPos rOne,
        rAdd rOutAddr rOutAddr rTmp3, rAdd rI rI rOne]
    let loop := RStmt.whileLt rI rTmp2 body
    ∃ m' r' rem',
      evalRStmt w R A u Dc (fun _ => false) loop m r rem = some (.exited m' r' rem') ∧
      m'.padded = false ∧ m'.halted = none ∧ m'.regs rZeroReg = 0 ∧
      m'.pc = m.pc + 5 * loop.instrCount ∧
      m'.regs rPos = pos0 + w ∧ m'.regs rOutAddr = proc + R * (pos0 + w) ∧
      m'.regs rI = w ∧ m'.regs rOne = 1 ∧ m'.regs rTmp3 = R ∧
      m'.regs rJbLen = m.regs rJbLen ∧ m'.workMem = m.workMem ∧
      rem ≤ rem' + (66 * w + 12) ∧ r' = r + (rem - rem') ∧
      (∀ addr, (∀ i < w, addr ≠ proc + R * (pos0 + i)) → m'.outMem addr = m.outMem addr) ∧
      (∀ i < w, m'.outMem (proc + R * (pos0 + i)) =
        if (m.regs rJbLen).testBit (w - 1 - i) then 1 else 0) ∧
      (∀ reg, reg ≠ rPos → reg ≠ rOutAddr → reg ≠ rI → reg ≠ rBit → reg ≠ rTmp1 →
        reg ≠ rTmp2 → reg ≠ rTmp3 → reg ≠ rOne → reg ≠ rTmpReg → m'.regs reg = m.regs reg) := by
  intro body loop
  let jbL := m.regs rJbLen
  let pc0 := m.pc
  have hw_2w : w < 2 ^ w := Nat.lt_two_pow_self
  have hR_2w : R < 2 ^ w := by
    calc R = R * 1 := (Nat.mul_one R).symm
      _ ≤ R * (u16 + 1) := Nat.mul_le_mul_left _ (by omega)
      _ < 2 ^ w := hRu16_w
  let Inv : ℕ → SeqMachine → Prop := fun k mx =>
    mx.padded = false ∧ mx.halted = none ∧ mx.regs rZeroReg = 0 ∧ mx.pc = pc0 ∧
    k ≤ w ∧ mx.regs rI = w - k ∧ mx.regs rTmp2 = w ∧ mx.regs rOne = 1 ∧
    mx.regs rTmp3 = R ∧ mx.regs rJbLen = jbL ∧
    mx.regs rPos = pos0 + (w - k) ∧ mx.regs rOutAddr = proc + R * (pos0 + (w - k)) ∧
    mx.workMem = m.workMem ∧
    (∀ addr, (∀ i < w - k, addr ≠ proc + R * (pos0 + i)) → mx.outMem addr = m.outMem addr) ∧
    (∀ i < w - k, mx.outMem (proc + R * (pos0 + i)) = if jbL.testBit (w - 1 - i) then 1 else 0) ∧
    (∀ reg, reg ≠ rPos → reg ≠ rOutAddr → reg ≠ rI → reg ≠ rBit → reg ≠ rTmp1 →
      reg ≠ rTmp2 → reg ≠ rTmp3 → reg ≠ rOne → reg ≠ rTmpReg → mx.regs reg = m.regs reg)
  have hInv0 : Inv w m := by
    refine ⟨hmp, hmh, hmz, rfl, le_rfl, ?_, hm_t2, hm_1, hm_t3, rfl, ?_, ?_, rfl, ?_, ?_,
      fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
    · simp [hm_i]
    · simp [hm_pos]
    · simp [hm_oa]
    · intro addr _; rfl
    · intro i hi0; omega
  have hInv_props : ∀ k mx, Inv k mx →
      mx.padded = false ∧ mx.halted = none ∧ mx.regs rZeroReg = 0 ∧ mx.pc = pc0 ∧
      (k = 0 ↔ mx.regs rTmp2 ≤ mx.regs rI) := by
    intro k mx hI
    rcases hI with ⟨hp', hh', hz', hpc', hkw, hi', ht2', _⟩
    refine ⟨hp', hh', hz', hpc', ?_⟩
    rw [hi', ht2']; omega
  have hStep : ∀ k mx rx remx, 0 < k → Inv k mx → k * 66 + 12 ≤ remx →
      ∃ m1 r1 rem1,
        evalRStmt w R A u Dc (fun _ => false) body
          { mx with regs := Function.update mx.regs rTmpReg 1, pc := pc0 + 10 }
          (rx + 12) (remx - 12) = some (.exited m1 r1 rem1) ∧
        m1.padded = false ∧ m1.halted = none ∧ m1.regs rZeroReg = 0 ∧
        remx ≤ rem1 + 66 - 6 ∧ rem1 + 12 ≤ remx ∧ 6 ≤ rem1 ∧
        Inv (k - 1) { m1 with pc := pc0 } := by
    intro k mx rx remx hkpos hI hremx
    rcases hI with ⟨hp', hh', hz', hpc', hkw, hi', ht2', h1', ht3', hjb', hpos', hoa',
      hwm', hom_o', hom_v', hoth'⟩
    let i := w - k
    have hi_lt : i < w := by dsimp only [i]; omega
    have hsub1 : ramWordMask w (w + (2 ^ w - ramWordMask w 1)) = w - 1 := by
      unfold ramWordMask
      rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ w),
        show w + (2 ^ w - 1) = 2 ^ w + (w - 1) by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hsub2 : ramWordMask w ((w - 1) + (2 ^ w - ramWordMask w i)) = w - 1 - i := by
      unfold ramWordMask
      rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ w),
        show (w - 1) + (2 ^ w - i) = 2 ^ w + (w - 1 - i) by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hbit_eq : ramWordMask w (jbL >>> (w - 1 - i)) &&& 1 =
        if jbL.testBit (w - 1 - i) then 1 else 0 := by
      have hmask : ramWordMask w (jbL >>> (w - 1 - i)) &&& 1 = (jbL >>> (w - 1 - i)) &&& 1 := by
        unfold ramWordMask
        rw [Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.mod_mod_of_dvd]
        exact pow_dvd_pow 2 (by omega : 1 ≤ w)
      rw [hmask, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
        Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (jbL / 2 ^ (w - 1 - i)) with h | h <;> simp [h]
    have hbit_lt2 : (if jbL.testBit (w - 1 - i) then 1 else 0) < 2 := by split_ifs <;> omega
    have haddr_lt : proc + R * (pos0 + i) < R * u / 16 := by
      have h1 : proc + R * (pos0 + i) < R * (pos0 + i + 1) := by
        rw [show R * (pos0 + i + 1) = R * (pos0 + i) + R by ring]; omega
      have h2 : R * (pos0 + i + 1) ≤ R * u16 := Nat.mul_le_mul_left _ (by omega)
      omega
    have hpos_next_lt : pos0 + i + 1 < 2 ^ w := by
      have h1 : pos0 + i + 1 ≤ u16 := by omega
      have h2 : u16 ≤ R * (u16 + 1) := by
        have hR1 : 1 ≤ R := Nat.lt_of_le_of_lt (Nat.zero_le _) hproc
        calc u16 ≤ u16 + 1 := Nat.le_succ _
          _ = 1 * (u16 + 1) := (Nat.one_mul _).symm
          _ ≤ R * (u16 + 1) := Nat.mul_le_mul_right _ hR1
      omega
    have hoa_next_lt : proc + R * (pos0 + i) + R < 2 ^ w := by
      have h1 : proc + R * (pos0 + i) + R < R * (pos0 + i + 2) := by
        rw [show R * (pos0 + i + 2) = R * (pos0 + i) + R + R by ring]; omega
      have h2 : R * (pos0 + i + 2) ≤ R * (u16 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hpc_body : body.instrCount = 8 := by
      simp [body, rSeqList, rSub, rShr, rBand, rStoreOut, rAdd, RStmt.instrCount]
    have hloop_ic : loop.instrCount = 11 := by simp [loop, RStmt.instrCount, hpc_body]
    have hpc_w : pc0 + 5 * 11 < 2 ^ w := by rw [← hloop_ic]; exact hpc
    have ht2_reg : Function.update mx.regs rTmpReg 1 rTmp2 = w := by
      rw [Function.update_of_ne ht2.2, ht2']
    have h1_reg : Function.update mx.regs rTmpReg 1 rOne = 1 := by
      rw [Function.update_of_ne h1.2, h1']
    have hi_reg : Function.update mx.regs rTmpReg 1 rI = i := by
      rw [Function.update_of_ne hi.2, hi']
    have hjb_reg : Function.update mx.regs rTmpReg 1 rJbLen = jbL := by
      rw [Function.update_of_ne hjbL_tmp, hjb']
    have hoa_reg : Function.update mx.regs rTmpReg 1 rOutAddr = proc + R * (pos0 + i) := by
      rw [Function.update_of_ne hoa.2, hoa']
    have hpos_reg : Function.update mx.regs rTmpReg 1 rPos = pos0 + i := by
      rw [Function.update_of_ne hp.2, hpos']
    have ht3_reg : Function.update mx.regs rTmpReg 1 rTmp3 = R := by
      rw [Function.update_of_ne ht3.2, ht3']
    dsimp only [body, rSeqList, rSub, rShr, rBand, rStoreOut, rAdd]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rTmp1 rTmp2 rOne 0 _ (rx + 12) (remx - 12) (by exact hp') (by exact hh') (by omega)
      (fun _ _ => rfl)]
    simp only [execSingleOp, hp', hh', Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte,
      ht2_reg, h1_reg, hsub1, show pc0 + 10 + 5 < 2 ^ w by omega,
      show rx + 12 + 6 = rx + 18 by omega, show remx - 12 - 6 = remx - 18 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rTmp1 rTmp1 rI 0 _ (rx + 18) (remx - 18) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_self, Function.update_of_ne hd_i_t1, hi_reg, hsub2,
      show pc0 + 10 + 5 + 5 < 2 ^ w by omega,
      show rx + 18 + 6 = rx + 24 by omega, show remx - 18 - 6 = remx - 24 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rBit rJbLen rTmp1 0 _ (rx + 24) (remx - 24) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_of_ne hd_t1_jb.symm, hjb_reg, Function.update_self,
      show w - 1 - i < w by omega, show pc0 + 10 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 24 + 6 = rx + 30 by omega, show remx - 24 - 6 = remx - 30 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rBit rBit rOne 0 _ (rx + 30) (remx - 30) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_self, Function.update_of_ne hd_b_1.symm, Function.update_of_ne hd_1_t1,
      h1_reg, hbit_eq, show pc0 + 10 + 5 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 30 + 6 = rx + 36 by omega, show remx - 30 - 6 = remx - 36 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rBit rOutAddr 0 0 _ (rx + 36) (remx - 36) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_self, Function.update_of_ne hd_oa_b, Function.update_of_ne hd_oa_t1,
      hoa_reg, haddr_lt, hbit_lt2, and_self,
      show pc0 + 10 + 5 + 5 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 36 + 6 = rx + 42 by omega, show remx - 36 - 6 = remx - 42 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rPos rPos rOne 0 _ (rx + 42) (remx - 42) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_of_ne hd_p_b, Function.update_of_ne hd_p_t1, hpos_reg,
      Function.update_of_ne hd_b_1.symm, Function.update_of_ne hd_1_t1, h1_reg,
      ramWordMask, Nat.mod_eq_of_lt hpos_next_lt,
      show pc0 + 10 + 5 + 5 + 5 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 42 + 6 = rx + 48 by omega, show remx - 42 - 6 = remx - 48 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rOutAddr rOutAddr rTmp3 0 _ (rx + 48) (remx - 48) rfl rfl (by omega) (fun _ _ => rfl)]
    have hoa_next_lt' : proc + R * (pos0 + (i + 1)) < 2 ^ w := by
      rw [show proc + R * (pos0 + (i + 1)) = proc + R * (pos0 + i) + R by ring]; exact hoa_next_lt
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_of_ne hd_p_oa.symm, Function.update_of_ne hd_oa_b,
      Function.update_of_ne hd_oa_t1, hoa_reg, Function.update_of_ne hd_p_t3.symm,
      Function.update_of_ne hd_b_t3.symm, Function.update_of_ne hd_t1_t3.symm, ht3_reg,
      show proc + R * (pos0 + i) + R = proc + R * (pos0 + (i + 1)) by ring,
      ramWordMask, Nat.mod_eq_of_lt hoa_next_lt',
      show pc0 + 10 + 5 + 5 + 5 + 5 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 48 + 6 = rx + 54 by omega, show remx - 48 - 6 = remx - 54 by omega]
    rw [evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rI rI rOne 0 _ (rx + 54) (remx - 54) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_of_ne hd_oa_i.symm, Function.update_of_ne hd_p_i.symm,
      Function.update_of_ne hd_i_b, Function.update_of_ne hd_i_t1, hi_reg,
      Function.update_of_ne hd_oa_1.symm, Function.update_of_ne hd_p_1.symm,
      Function.update_of_ne hd_b_1.symm, Function.update_of_ne hd_1_t1, h1_reg,
      ramWordMask, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ w),
      show pc0 + 10 + 5 + 5 + 5 + 5 + 5 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 54 + 6 = rx + 60 by omega, show remx - 54 - 6 = remx - 60 by omega]
    refine ⟨_, rx + 60, remx - 60, rfl, rfl, rfl, ?_, by omega, by omega, by omega, ?_⟩
    · simp [hi.1.symm, hoa.1.symm, hp.1.symm, hb.1.symm, ht1.1.symm,
        show rZeroReg ≠ rTmpReg by decide, hz']
    · refine ⟨rfl, rfl, ?_, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwm', ?_, ?_, ?_⟩
      · simp [hi.1.symm, hoa.1.symm, hp.1.symm, hb.1.symm, ht1.1.symm,
          show rZeroReg ≠ rTmpReg by decide, hz']
      · simp [show w - (k - 1) = i + 1 by dsimp only [i]; omega]
      · simp [hd_i_t2.symm, hd_oa_t2.symm, hd_p_t2.symm, hd_b_t2.symm,
          hd_t1_t2.symm, ht2.2, ht2']
      · simp [hd_i_1.symm, hd_oa_1.symm, hd_p_1.symm, hd_b_1.symm, hd_1_t1, h1.2, h1']
      · simp [hd_i_t3.symm, hd_oa_t3.symm, hd_p_t3.symm, hd_b_t3.symm,
          hd_t1_t3.symm, ht3.2, ht3']
      · simp [hd_i_jb.symm, hd_oa_jb.symm, hd_p_jb.symm, hd_b_jb.symm,
          hd_t1_jb.symm, hjbL_tmp, hjb']
      · simp [hd_p_i, hd_p_oa,
          show w - (k - 1) = i + 1 by dsimp only [i]; omega, Nat.add_assoc]
      · simp [hd_oa_i,
          show w - (k - 1) = i + 1 by dsimp only [i]; omega, Nat.add_assoc]
      · intro addr haddr'
        rw [show w - (k - 1) = i + 1 by dsimp only [i]; omega] at haddr'
        dsimp only
        rw [Function.update_of_ne (haddr' i (by omega))]
        exact hom_o' addr (fun j hj => haddr' j (by omega))
      · intro j hj
        rw [show w - (k - 1) = i + 1 by dsimp only [i]; omega] at hj
        by_cases hji : j = i
        · subst hji; simp
        · have hj_lt : j < i := by omega
          have hne : proc + R * (pos0 + j) ≠ proc + R * (pos0 + i) := by
            intro heq
            have h := (proc_mul_add_inj hproc hproc heq).2
            omega
          dsimp only
          rw [Function.update_of_ne hne]
          exact hom_v' j hj_lt
      · intro reg hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9
        simp [hr1, hr2, hr3, hr4, hr5, hr9, hoth' reg hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9]
  obtain ⟨m', r', rem', hevW, hpcW, _, hremW, hrW, m0, hI0, hm0⟩ :=
    evalRStmt_whileLt_allFalse_inv w R A u Dc rI rTmp2 body pc0 Inv 66 hInv_props hStep hpc
      w m r rem hInv0 (by omega)
  rcases hI0 with ⟨hp0, hh0, hz0, _, _, hi0, _, h10, ht30, hjb0, hpos0', hoa0', hwm0, hom_o0,
    hom_v0, hoth0⟩
  refine ⟨m', r', rem', hevW, by simp [hm0, hp0], by simp [hm0, hh0], ?_, hpcW, ?_, ?_, ?_, ?_, ?_,
    ?_, by simp [hm0, hwm0], by omega, hrW, ?_, ?_, ?_⟩
  · simp [hm0, show rZeroReg ≠ rTmpReg by decide, hz0]
  · simp [hm0, hp.2, hpos0']
  · simp [hm0, hoa.2, hoa0']
  · simp [hm0, hi.2, hi0]
  · simp [hm0, h1.2, h10]
  · simp [hm0, ht3.2, ht30]
  · simp [hm0, hjbL_tmp, hjb0, jbL]
  · intro addr haddr'; simpa [hm0] using hom_o0 addr (by simpa using haddr')
  · intro i hi'; simpa [hm0] using hom_v0 i (by simpa using hi')
  · intro reg hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9
    simp [hm0, hr9, hoth0 reg hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9]

private lemma evalRStmt_rEmitBodyLoop (w R A u : ℕ) (Dc : ℕ → ℕ)
    (rPos rOutAddr rJbStart rJbLen rI rBit rOne rTmp1 rTmp3 : Fin 16)
    (hp : rPos ≠ rZeroReg ∧ rPos ≠ rTmpReg) (hoa : rOutAddr ≠ rZeroReg ∧ rOutAddr ≠ rTmpReg)
    (hi : rI ≠ rZeroReg ∧ rI ≠ rTmpReg) (hb : rBit ≠ rZeroReg ∧ rBit ≠ rTmpReg)
    (ht1 : rTmp1 ≠ rZeroReg ∧ rTmp1 ≠ rTmpReg)
    (hjbS_tmp : rJbStart ≠ rTmpReg) (hjbL_tmp : rJbLen ≠ rTmpReg)
    (h1_tmp : rOne ≠ rTmpReg) (ht3_tmp : rTmp3 ≠ rTmpReg)
    (hd_p_oa : rPos ≠ rOutAddr) (hd_p_js : rPos ≠ rJbStart) (hd_p_jl : rPos ≠ rJbLen)
    (hd_p_i : rPos ≠ rI) (hd_p_b : rPos ≠ rBit) (hd_p_1 : rPos ≠ rOne)
    (hd_p_t1 : rPos ≠ rTmp1) (hd_p_t3 : rPos ≠ rTmp3)
    (hd_oa_js : rOutAddr ≠ rJbStart) (hd_oa_jl : rOutAddr ≠ rJbLen) (hd_oa_i : rOutAddr ≠ rI)
    (hd_oa_b : rOutAddr ≠ rBit) (hd_oa_1 : rOutAddr ≠ rOne) (hd_oa_t1 : rOutAddr ≠ rTmp1)
    (hd_oa_t3 : rOutAddr ≠ rTmp3)
    (hd_i_js : rI ≠ rJbStart) (hd_i_jl : rI ≠ rJbLen) (hd_i_b : rI ≠ rBit)
    (hd_i_1 : rI ≠ rOne) (hd_i_t1 : rI ≠ rTmp1) (hd_i_t3 : rI ≠ rTmp3)
    (hd_b_js : rBit ≠ rJbStart) (hd_b_jl : rBit ≠ rJbLen) (hd_b_1 : rBit ≠ rOne)
    (_hd_b_t1 : rBit ≠ rTmp1) (hd_b_t3 : rBit ≠ rTmp3)
    (hd_t1_js : rTmp1 ≠ rJbStart) (hd_t1_jl : rTmp1 ≠ rJbLen) (hd_t1_1 : rTmp1 ≠ rOne)
    (hd_t1_t3 : rTmp1 ≠ rTmp3)
    (hw : 2 ≤ w) (proc pos0 u16 jbStart : ℕ) (jb : List Bool) (hproc : proc < R)
    (hpos0 : pos0 + jb.length ≤ u16) (hRu16 : R * u16 ≤ R * u / 16)
    (hRu16_w : R * (u16 + 1) < 2 ^ w)
    (hjb_w : jbStart + jb.length < 2 ^ w)
    (m : SeqMachine) (r rem : ℕ)
    (hmp : m.padded = false) (hmh : m.halted = none) (hmz : m.regs rZeroReg = 0)
    (hm_pos : m.regs rPos = pos0) (hm_oa : m.regs rOutAddr = proc + R * pos0)
    (hm_js : m.regs rJbStart = jbStart) (hm_jl : m.regs rJbLen = jb.length)
    (hm_1 : m.regs rOne = 1) (hm_t3 : m.regs rTmp3 = R) (hm_i : m.regs rI = 0)
    (hwm_jb : ∀ i (hi : i < jb.length), m.workMem (jbStart + i) = if jb[i] then 1 else 0)
    (hrem : 54 * jb.length + 12 ≤ rem)
    (hpc : m.pc + 5 * (RStmt.whileLt rI rJbLen (rSeqList
      [rAdd rTmp1 rJbStart rI, rLoadWork rBit rTmp1, rStoreOut rBit rOutAddr,
        rAdd rPos rPos rOne, rAdd rOutAddr rOutAddr rTmp3, rAdd rI rI rOne])).instrCount < 2 ^ w) :
    let body := rSeqList
      [rAdd rTmp1 rJbStart rI, rLoadWork rBit rTmp1, rStoreOut rBit rOutAddr,
        rAdd rPos rPos rOne, rAdd rOutAddr rOutAddr rTmp3, rAdd rI rI rOne]
    let loop := RStmt.whileLt rI rJbLen body
    ∃ m' r' rem',
      evalRStmt w R A u Dc (fun _ => false) loop m r rem = some (.exited m' r' rem') ∧
      m'.padded = false ∧ m'.halted = none ∧ m'.regs rZeroReg = 0 ∧
      m'.pc = m.pc + 5 * loop.instrCount ∧
      m'.regs rPos = pos0 + jb.length ∧ m'.regs rOutAddr = proc + R * (pos0 + jb.length) ∧
      m'.workMem = m.workMem ∧
      rem ≤ rem' + (54 * jb.length + 12) ∧ r' = r + (rem - rem') ∧
      (∀ addr, (∀ i < jb.length, addr ≠ proc + R * (pos0 + i)) → m'.outMem addr = m.outMem addr) ∧
      (∀ i (hi : i < jb.length), m'.outMem (proc + R * (pos0 + i)) = if jb[i] then 1 else 0) ∧
      (∀ reg, reg ≠ rPos → reg ≠ rOutAddr → reg ≠ rI → reg ≠ rBit → reg ≠ rTmp1 →
        reg ≠ rTmpReg → m'.regs reg = m.regs reg) := by
  intro body loop
  let pc0 := m.pc
  let Inv : ℕ → SeqMachine → Prop := fun k mx =>
    mx.padded = false ∧ mx.halted = none ∧ mx.regs rZeroReg = 0 ∧ mx.pc = pc0 ∧
    k ≤ jb.length ∧ mx.regs rI = jb.length - k ∧ mx.regs rJbLen = jb.length ∧
    mx.regs rJbStart = jbStart ∧ mx.regs rOne = 1 ∧ mx.regs rTmp3 = R ∧
    mx.regs rPos = pos0 + (jb.length - k) ∧ mx.regs rOutAddr = proc + R * (pos0 + (jb.length - k)) ∧
    mx.workMem = m.workMem ∧
    (∀ addr, (∀ i < jb.length - k, addr ≠ proc + R * (pos0 + i)) → mx.outMem addr = m.outMem addr) ∧
    (∀ i (hi : i < jb.length - k),
      mx.outMem (proc + R * (pos0 + i)) = if jb[i]'(by omega) then 1 else 0) ∧
    (∀ reg, reg ≠ rPos → reg ≠ rOutAddr → reg ≠ rI → reg ≠ rBit → reg ≠ rTmp1 →
      reg ≠ rTmpReg → mx.regs reg = m.regs reg)
  have hInv0 : Inv jb.length m := by
    refine ⟨hmp, hmh, hmz, rfl, le_rfl, ?_, hm_jl, hm_js, hm_1, hm_t3, ?_, ?_, rfl, ?_, ?_,
      fun _ _ _ _ _ _ _ => rfl⟩
    · simp [hm_i]
    · simp [hm_pos]
    · simp [hm_oa]
    · intro addr _; rfl
    · intro i hi0; omega
  have hInv_props : ∀ k mx, Inv k mx →
      mx.padded = false ∧ mx.halted = none ∧ mx.regs rZeroReg = 0 ∧ mx.pc = pc0 ∧
      (k = 0 ↔ mx.regs rJbLen ≤ mx.regs rI) := by
    intro k mx hI
    rcases hI with ⟨hp', hh', hz', hpc', hkL, hi', hjl', _⟩
    refine ⟨hp', hh', hz', hpc', ?_⟩
    rw [hi', hjl']; omega
  have hStep : ∀ k mx rx remx, 0 < k → Inv k mx → k * 54 + 12 ≤ remx →
      ∃ m1 r1 rem1,
        evalRStmt w R A u Dc (fun _ => false) body
          { mx with regs := Function.update mx.regs rTmpReg 1, pc := pc0 + 10 }
          (rx + 12) (remx - 12) = some (.exited m1 r1 rem1) ∧
        m1.padded = false ∧ m1.halted = none ∧ m1.regs rZeroReg = 0 ∧
        remx ≤ rem1 + 54 - 6 ∧ rem1 + 12 ≤ remx ∧ 6 ≤ rem1 ∧
        Inv (k - 1) { m1 with pc := pc0 } := by
    intro k mx rx remx hkpos hI hremx
    rcases hI with ⟨hp', hh', hz', hpc', hkL, hi', hjl', hjs', h1', ht3', hpos', hoa',
      hwm', hom_o', hom_v', hoth'⟩
    let i := jb.length - k
    have hi_lt : i < jb.length := by dsimp only [i]; omega
    have hjb_addr_lt : jbStart + i < 2 ^ w := by dsimp only [i]; omega
    have hbit_val : ramWordMask w (mx.workMem (ramWordMask w (jbStart + i))) =
        if jb[i] then 1 else 0 := by
      rw [hwm']
      simp only [ramWordMask, Nat.mod_eq_of_lt hjb_addr_lt, hwm_jb i hi_lt]
      have h2w1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
      split_ifs
      · exact Nat.mod_eq_of_lt h2w1
      · exact Nat.zero_mod _
    have hbit_lt2 : (if jb[i] then 1 else 0) < 2 := by split_ifs <;> omega
    have haddr_lt : proc + R * (pos0 + i) < R * u / 16 := by
      have h1 : proc + R * (pos0 + i) < R * (pos0 + i + 1) := by
        rw [show R * (pos0 + i + 1) = R * (pos0 + i) + R by ring]; omega
      have h2 : R * (pos0 + i + 1) ≤ R * u16 := Nat.mul_le_mul_left _ (by omega)
      omega
    have hpos_next_lt : pos0 + i + 1 < 2 ^ w := by
      have h1 : pos0 + i + 1 ≤ u16 := by omega
      have h2 : u16 ≤ R * (u16 + 1) := by
        have hR1 : 1 ≤ R := Nat.lt_of_le_of_lt (Nat.zero_le _) hproc
        calc u16 ≤ u16 + 1 := Nat.le_succ _
          _ = 1 * (u16 + 1) := (Nat.one_mul _).symm
          _ ≤ R * (u16 + 1) := Nat.mul_le_mul_right _ hR1
      omega
    have hoa_next_lt : proc + R * (pos0 + i) + R < 2 ^ w := by
      have h1 : proc + R * (pos0 + i) + R < R * (pos0 + i + 2) := by
        rw [show R * (pos0 + i + 2) = R * (pos0 + i) + R + R by ring]; omega
      have h2 : R * (pos0 + i + 2) ≤ R * (u16 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hpc_body : body.instrCount = 6 := by
      simp [body, rSeqList, rAdd, rLoadWork, rStoreOut, RStmt.instrCount]
    have hloop_ic : loop.instrCount = 9 := by simp [loop, RStmt.instrCount, hpc_body]
    have hpc_w : pc0 + 5 * 9 < 2 ^ w := by rw [← hloop_ic]; exact hpc
    have hjs_reg : Function.update mx.regs rTmpReg 1 rJbStart = jbStart := by
      rw [Function.update_of_ne hjbS_tmp, hjs']
    have hi_reg : Function.update mx.regs rTmpReg 1 rI = i := by
      rw [Function.update_of_ne hi.2, hi']
    have hoa_reg : Function.update mx.regs rTmpReg 1 rOutAddr = proc + R * (pos0 + i) := by
      rw [Function.update_of_ne hoa.2, hoa']
    have hpos_reg : Function.update mx.regs rTmpReg 1 rPos = pos0 + i := by
      rw [Function.update_of_ne hp.2, hpos']
    have h1_reg : Function.update mx.regs rTmpReg 1 rOne = 1 := by
      rw [Function.update_of_ne h1_tmp, h1']
    have ht3_reg : Function.update mx.regs rTmpReg 1 rTmp3 = R := by
      rw [Function.update_of_ne ht3_tmp, ht3']
    dsimp only [body, rSeqList, rAdd, rLoadWork, rStoreOut]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rTmp1 rJbStart rI 0 _ (rx + 12) (remx - 12) (by exact hp') (by exact hh') (by omega)
      (fun _ _ => rfl)]
    simp only [execSingleOp, hp', hh', Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte,
      hjs_reg, hi_reg, ramWordMask, Nat.mod_eq_of_lt hjb_addr_lt,
      show pc0 + 10 + 5 < 2 ^ w by omega,
      show rx + 12 + 6 = rx + 18 by omega, show remx - 12 - 6 = remx - 18 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rBit rTmp1 0 0 _ (rx + 18) (remx - 18) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_self, hbit_val, show pc0 + 10 + 5 + 5 < 2 ^ w by omega,
      show rx + 18 + 6 = rx + 24 by omega, show remx - 18 - 6 = remx - 24 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rBit rOutAddr 0 0 _ (rx + 24) (remx - 24) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_self, Function.update_of_ne hd_oa_b, Function.update_of_ne hd_oa_t1,
      hoa_reg, haddr_lt, hbit_lt2, and_self,
      show pc0 + 10 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 24 + 6 = rx + 30 by omega, show remx - 24 - 6 = remx - 30 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rPos rPos rOne 0 _ (rx + 30) (remx - 30) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_of_ne hd_p_b, Function.update_of_ne hd_p_t1, hpos_reg,
      Function.update_of_ne hd_b_1.symm, Function.update_of_ne hd_t1_1.symm, h1_reg,
      ramWordMask, Nat.mod_eq_of_lt hpos_next_lt, show pc0 + 10 + 5 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 30 + 6 = rx + 36 by omega, show remx - 30 - 6 = remx - 36 by omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rOutAddr rOutAddr rTmp3 0 _ (rx + 36) (remx - 36) rfl rfl (by omega) (fun _ _ => rfl)]
    have hoa_next_lt' : proc + R * (pos0 + (i + 1)) < 2 ^ w := by
      rw [show proc + R * (pos0 + (i + 1)) = proc + R * (pos0 + i) + R by ring]
      exact hoa_next_lt
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_of_ne hd_p_oa.symm, Function.update_of_ne hd_oa_b,
      Function.update_of_ne hd_oa_t1, hoa_reg, Function.update_of_ne hd_p_t3.symm,
      Function.update_of_ne hd_b_t3.symm, Function.update_of_ne hd_t1_t3.symm, ht3_reg,
      ramWordMask, show proc + R * (pos0 + i) + R = proc + R * (pos0 + (i + 1)) by ring,
      Nat.mod_eq_of_lt hoa_next_lt',
      show pc0 + 10 + 5 + 5 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 36 + 6 = rx + 42 by omega, show remx - 36 - 6 = remx - 42 by omega]
    rw [evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rI rI rOne 0 _ (rx + 42) (remx - 42) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_of_ne hd_oa_i.symm, Function.update_of_ne hd_p_i.symm,
      Function.update_of_ne hd_i_b, Function.update_of_ne hd_i_t1, hi_reg,
      Function.update_of_ne hd_oa_1.symm, Function.update_of_ne hd_p_1.symm,
      Function.update_of_ne hd_b_1.symm, Function.update_of_ne hd_t1_1.symm, h1_reg,
      ramWordMask, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ w),
      show pc0 + 10 + 5 + 5 + 5 + 5 + 5 + 5 < 2 ^ w by omega,
      show rx + 42 + 6 = rx + 48 by omega, show remx - 42 - 6 = remx - 48 by omega]
    refine ⟨_, rx + 48, remx - 48, rfl, rfl, rfl, ?_, by omega, by omega, by omega, ?_⟩
    · simp [hi.1.symm, hoa.1.symm, hp.1.symm, hb.1.symm, ht1.1.symm,
        show rZeroReg ≠ rTmpReg by decide, hz']
    · refine ⟨rfl, rfl, ?_, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwm', ?_, ?_, ?_⟩
      · simp [hi.1.symm, hoa.1.symm, hp.1.symm, hb.1.symm, ht1.1.symm,
          show rZeroReg ≠ rTmpReg by decide, hz']
      · simp [show jb.length - (k - 1) = i + 1 by dsimp only [i]; omega]
      · simp [hd_i_jl.symm, hd_oa_jl.symm, hd_p_jl.symm, hd_b_jl.symm,
          hd_t1_jl.symm, hjbL_tmp, hjl']
      · simp [hd_i_js.symm, hd_oa_js.symm, hd_p_js.symm, hd_b_js.symm,
          hd_t1_js.symm, hjbS_tmp, hjs']
      · simp [hd_i_1.symm, hd_oa_1.symm, hd_p_1.symm, hd_b_1.symm,
          hd_t1_1.symm, h1_tmp, h1']
      · simp [hd_i_t3.symm, hd_oa_t3.symm, hd_p_t3.symm, hd_b_t3.symm,
          hd_t1_t3.symm, ht3_tmp, ht3']
      · simp [hd_p_i, hd_p_oa,
          show jb.length - (k - 1) = i + 1 by dsimp only [i]; omega, Nat.add_assoc]
      · simp [hd_oa_i,
          show jb.length - (k - 1) = i + 1 by dsimp only [i]; omega, Nat.add_assoc]
      · intro addr haddr'
        rw [show jb.length - (k - 1) = i + 1 by dsimp only [i]; omega] at haddr'
        dsimp only
        rw [Function.update_of_ne (haddr' i (by omega))]
        exact hom_o' addr (fun j hj => haddr' j (by omega))
      · intro j hj
        rw [show jb.length - (k - 1) = i + 1 by dsimp only [i]; omega] at hj
        by_cases hji : j = i
        · subst hji; simp
        · have hj_lt : j < i := by omega
          have hne : proc + R * (pos0 + j) ≠ proc + R * (pos0 + i) := by
            intro heq
            have h := (proc_mul_add_inj hproc hproc heq).2
            omega
          dsimp only
          rw [Function.update_of_ne hne]
          exact hom_v' j hj_lt
      · intro reg hr1 hr2 hr3 hr4 hr5 hr6
        simp [hr1, hr2, hr3, hr4, hr5, hr6, hoth' reg hr1 hr2 hr3 hr4 hr5 hr6]
  obtain ⟨m', r', rem', hevW, hpcW, _, hremW, hrW, m0, hI0, hm0⟩ :=
    evalRStmt_whileLt_allFalse_inv w R A u Dc rI rJbLen body pc0 Inv 54 hInv_props hStep hpc
      jb.length m r rem hInv0 (by omega)
  rcases hI0 with ⟨hp0, hh0, hz0, _, _, _, _, _, _, _, hpos0', hoa0', hwm0, hom_o0, hom_v0, hoth0⟩
  refine ⟨m', r', rem', hevW, by simp [hm0, hp0], by simp [hm0, hh0], ?_, hpcW, ?_, ?_,
    by simp [hm0, hwm0], by omega, hrW, ?_, ?_, ?_⟩
  · simp [hm0, show rZeroReg ≠ rTmpReg by decide, hz0]
  · simp [hm0, hp.2, hpos0']
  · simp [hm0, hoa.2, hoa0']
  · intro addr haddr'; simpa [hm0] using hom_o0 addr (by simpa using haddr')
  · intro i hi'; simpa [hm0] using hom_v0 i (by simpa using hi')
  · intro reg hr1 hr2 hr3 hr4 hr5 hr6
    simp [hm0, hr6, hoth0 reg hr1 hr2 hr3 hr4 hr5 hr6]

private lemma evalRStmt_rEmitJob_sIf (w R A u u16 : ℕ) (Dc : ℕ → ℕ)
    (regs : Fin 11 → Fin 16) (hInj : Function.Injective regs)
    (hSafe : ∀ i : Fin 11, regs i ≠ rZeroReg ∧ regs i ≠ rTmpReg)
    (hw : 2 ≤ w) (hRu16_w : R * (u16 + 1) < 2 ^ w)
    (proc pos jbStart : ℕ) (jb : List Bool)
    (hpos : pos ≤ u16)
    (hproc_next : (if pos + (1 + w + jb.length) ≤ u16 then proc else proc + 1) < R)
    (m : SeqMachine) (r rem : ℕ)
    (hmz : m.regs rZeroReg = 0)
    (hm_proc : m.regs (regs 0) = proc) (hm_pos : m.regs (regs 1) = pos)
    (hm_oa : m.regs (regs 2) = proc + R * pos) (hm_js : m.regs (regs 3) = jbStart)
    (hm_jl : m.regs (regs 4) = jb.length)
    (hrem : 66 * w + 54 * jb.length + 156 ≤ rem)
    (hpc_if : m.pc + 25 + 5 * (RStmt.ifZero (regs 8) (rSeqList [rImm (regs 7) 1,
      rAdd (regs 0) (regs 0) (regs 7), rImm (regs 1) 0,
      rCopy (regs 2) (regs 0)]) .nop).instrCount < 2 ^ w) :
    let rProc := regs 0; let rPos := regs 1; let rOutAddr := regs 2
    let rJbStart := regs 3; let rJbLen := regs 4
    let rOne := regs 7; let rTmp1 := regs 8; let rTmp2 := regs 9; let rTmp3 := regs 10
    let proc' := if pos + (1 + w + jb.length) ≤ u16 then proc else proc + 1
    let pos' := if pos + (1 + w + jb.length) ≤ u16 then pos else 0
    let m5 : SeqMachine :=
      { regs := Function.update (Function.update (Function.update (Function.update
          (Function.update m.regs rTmp1 (1 + w)) rTmp1 (1 + w + jb.length))
          rTmp2 (pos + (1 + w + jb.length))) rTmp3 (u16 + 1))
          rTmp1 (if pos + (1 + w + jb.length) < u16 + 1 then 1 else 0),
        pc := m.pc + 5 + 5 + 5 + 5 + 5, padded := false, halted := none,
        workMem := m.workMem, outMem := m.outMem }
    let sIf := RStmt.ifZero rTmp1
      (rSeqList [rImm rOne 1, rAdd rProc rProc rOne, rImm rPos 0, rCopy rOutAddr rProc]) .nop
    ∃ m6 r6 rem6,
      evalRStmt w R A u Dc (fun _ => false) sIf m5 (r + 30) (rem - 30) =
        some (.exited m6 r6 rem6) ∧
      m6.padded = false ∧ m6.halted = none ∧ m6.regs rZeroReg = 0 ∧
      m6.pc = m.pc + 25 + 5 * sIf.instrCount ∧
      m6.regs rProc = proc' ∧ m6.regs rPos = pos' ∧ m6.regs rOutAddr = proc' + R * pos' ∧
      m6.regs rJbStart = jbStart ∧ m6.regs rJbLen = jb.length ∧
      m6.workMem = m.workMem ∧ m6.outMem = m.outMem ∧
      rem ≤ rem6 + 60 ∧ r6 = r + (rem - rem6) ∧
      (∀ reg, (∀ i : Fin 11, reg ≠ regs i) → reg ≠ rTmpReg → m6.regs reg = m.regs reg) := by
  intro rProc rPos rOutAddr rJbStart rJbLen rOne rTmp1 rTmp2 rTmp3 proc' pos' m5 sIf
  let pc5 := m.pc + 25
  have h2w1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hR_2w : R < 2 ^ w := by
    calc R = R * 1 := (Nat.mul_one R).symm
      _ ≤ R * (u16 + 1) := Nat.mul_le_mul_left _ (by omega)
      _ < 2 ^ w := hRu16_w
  have hm5_zero : m5.regs rZeroReg = 0 := by
    simp [m5, rTmp1, rTmp2, rTmp3, (hSafe 8).1.symm, (hSafe 9).1.symm, (hSafe 10).1.symm, hmz]
  have hm5_proc : m5.regs rProc = proc := by
    simp [m5, rProc, rTmp1, rTmp2, rTmp3, hInj.ne (by decide : (0 : Fin 11) ≠ 8),
      hInj.ne (by decide : (0 : Fin 11) ≠ 9), hInj.ne (by decide : (0 : Fin 11) ≠ 10), hm_proc]
  have hm5_pos : m5.regs rPos = pos := by
    simp [m5, rPos, rTmp1, rTmp2, rTmp3, hInj.ne (by decide : (1 : Fin 11) ≠ 8),
      hInj.ne (by decide : (1 : Fin 11) ≠ 9), hInj.ne (by decide : (1 : Fin 11) ≠ 10), hm_pos]
  have hm5_oa : m5.regs rOutAddr = proc + R * pos := by
    simp [m5, rOutAddr, rTmp1, rTmp2, rTmp3, hInj.ne (by decide : (2 : Fin 11) ≠ 8),
      hInj.ne (by decide : (2 : Fin 11) ≠ 9), hInj.ne (by decide : (2 : Fin 11) ≠ 10), hm_oa]
  have hm5_js : m5.regs rJbStart = jbStart := by
    simp [m5, rJbStart, rTmp1, rTmp2, rTmp3, hInj.ne (by decide : (3 : Fin 11) ≠ 8),
      hInj.ne (by decide : (3 : Fin 11) ≠ 9), hInj.ne (by decide : (3 : Fin 11) ≠ 10), hm_js]
  have hm5_jl : m5.regs rJbLen = jb.length := by
    simp [m5, rJbLen, rTmp1, rTmp2, rTmp3, hInj.ne (by decide : (4 : Fin 11) ≠ 8),
      hInj.ne (by decide : (4 : Fin 11) ≠ 9), hInj.ne (by decide : (4 : Fin 11) ≠ 10), hm_jl]
  have hm5_oth : ∀ reg, (∀ i : Fin 11, reg ≠ regs i) → reg ≠ rTmpReg → m5.regs reg = m.regs reg :=
    fun reg hri _ => by
      simp [m5, rTmp1, rTmp2, rTmp3, hri 8, hri 9, hri 10]
  have hm5_pc : m5.pc = pc5 := rfl
  by_cases hfit : pos + (1 + w + jb.length) ≤ u16
  · have hnz : m5.regs rTmp1 ≠ 0 := by
      simp [m5, show pos + (1 + w + jb.length) < u16 + 1 by omega]
    rw [evalRStmt_ifZero_false_allFalse w R A u Dc rTmp1 _ .nop m5
      { m5 with pc := pc5 + 5 } (r + 30) (r + 36) (rem - 30) (rem - 36)
      rfl rfl (by omega) hpc_if hnz
      (by
        rw [evalRStmt]
        simp [hm5_pc, show r + 30 + 6 = r + 36 by omega,
          show rem - 30 - 6 = rem - 36 by omega])
      rfl rfl (by exact hm5_zero) (by omega)]
    refine ⟨_, r + 42, rem - 42, rfl, rfl, rfl, hm5_zero, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl,
      by omega, by omega, hm5_oth⟩
    · simp [proc', hfit, hm5_proc]
    · simp [pos', hfit, hm5_pos]
    · simp [proc', pos', hfit, hm5_oa]
    · exact hm5_js
    · exact hm5_jl
  · have hz1 : m5.regs rTmp1 = 0 := by
      simp [m5, show ¬ pos + (1 + w + jb.length) < u16 + 1 by omega]
    have hp_then : pc5 + 5 + 5 * RStmt.nop.instrCount + 5 = pc5 + 10 := by
      simp [RStmt.instrCount]
    rw [evalRStmt_ifZero_true_allFalse w R A u Dc rTmp1 _ .nop m5 (r + 30) (rem - 30) rfl rfl
      (by omega) hpc_if hz1]
    rw [hm5_pc, show r + 30 + 6 = r + 36 by omega, show rem - 30 - 6 = rem - 36 by omega]
    dsimp only [rSeqList, rImm, rAdd, rCopy]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc (fun _ => false)
      ⟨by decide, by decide, by decide, by decide⟩
      rOne 0 0 1 _ (r + 36) (rem - 36) rfl rfl (by omega) (fun _ _ => rfl)]
    have hm5_padded : m5.padded = false := rfl
    have hm5_halted : m5.halted = none := rfl
    simp only [hm5_padded, hm5_halted, execSingleOp, Bool.false_eq_true, Option.isSome_none,
      or_self, ↓reduceIte, ramWordMask, Nat.mod_eq_of_lt h2w1,
      show r + 36 + 6 = r + 42 by omega, show rem - 36 - 6 = rem - 42 by omega,
      show pc5 + 5 + 5 * RStmt.nop.instrCount + 5 + 5 < 2 ^ w by
        simp [rSeqList, rImm, rAdd, rCopy, RStmt.instrCount] at hpc_if ⊢; omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc (fun _ => false)
      ⟨by decide, by decide, by decide, by decide⟩
      rProc rProc rOne 0 _ (r + 42) (rem - 42) rfl rfl (by omega) (fun _ _ => rfl)]
    have hproc1_2w : proc + 1 < 2 ^ w := by
      have h1 := hproc_next
      rw [if_neg hfit] at h1
      exact lt_trans h1 hR_2w
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_self, Function.update_of_ne (hInj.ne (by decide : (0 : Fin 11) ≠ 7)),
      rProc, rOne, hm5_proc, ramWordMask, Nat.mod_eq_of_lt hproc1_2w,
      show r + 42 + 6 = r + 48 by omega, show rem - 42 - 6 = rem - 48 by omega,
      show pc5 + 5 + 5 * RStmt.nop.instrCount + 5 + 5 + 5 < 2 ^ w by
        simp [rSeqList, rImm, rAdd, rCopy, RStmt.instrCount] at hpc_if ⊢; omega]
    rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc (fun _ => false)
      ⟨by decide, by decide, by decide, by decide⟩
      rPos 0 0 0 _ (r + 48) (rem - 48) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      ramWordMask, Nat.zero_mod, show r + 48 + 6 = r + 54 by omega,
      show rem - 48 - 6 = rem - 54 by omega,
      show pc5 + 5 + 5 * RStmt.nop.instrCount + 5 + 5 + 5 + 5 < 2 ^ w by
        simp [rSeqList, rImm, rAdd, rCopy, RStmt.instrCount] at hpc_if ⊢; omega]
    rw [evalRStmt_nonctrl w R A u Dc (fun _ => false)
      ⟨by decide, by decide, by decide, by decide⟩
      rOutAddr rProc 0 0 _ (r + 54) (rem - 54) rfl rfl (by omega) (fun _ _ => rfl)]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      Function.update_self, Function.update_of_ne (hInj.ne (by decide : (0 : Fin 11) ≠ 1)),
      rProc, rPos,
      show pc5 + 5 + 5 * RStmt.nop.instrCount + 5 + 5 + 5 + 5 + 5 < 2 ^ w by
        simp [rSeqList, rImm, rAdd, rCopy, RStmt.instrCount] at hpc_if ⊢; omega]
    refine ⟨_, r + 60, rem - 60, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl,
      by omega, by omega, ?_⟩
    · simp [rOutAddr, (hSafe 7).1.symm, (hSafe 0).1.symm,
        (hSafe 1).1.symm, (hSafe 2).1.symm, hm5_zero]
    · simp [pc5, sIf, rSeqList, rImm, rAdd, rCopy, RStmt.instrCount]
    · simp [rOutAddr, hInj.ne (by decide : (0 : Fin 11) ≠ 1),
        hInj.ne (by decide : (0 : Fin 11) ≠ 2), proc', hfit]
    · simp [rOutAddr, hInj.ne (by decide : (1 : Fin 11) ≠ 2), pos', hfit]
    · simp [proc', pos', hfit]
    · simp [rJbStart, rOutAddr, hInj.ne (by decide : (3 : Fin 11) ≠ 7),
        hInj.ne (by decide : (3 : Fin 11) ≠ 0), hInj.ne (by decide : (3 : Fin 11) ≠ 1),
        hInj.ne (by decide : (3 : Fin 11) ≠ 2), hm5_js]
    · simp [rJbLen, rOutAddr, hInj.ne (by decide : (4 : Fin 11) ≠ 7),
        hInj.ne (by decide : (4 : Fin 11) ≠ 0), hInj.ne (by decide : (4 : Fin 11) ≠ 1),
        hInj.ne (by decide : (4 : Fin 11) ≠ 2), hm5_jl]
    · intro reg hri htmp
      simp [rOutAddr, hri 7, hri 0, hri 1, hri 2, hm5_oth reg hri htmp]

private lemma rEmitJob_outMem_ok (w R u16 proc' pos' : ℕ) (jb : List Bool)
    (mem : ℕ → ℕ → Bool) (om0 omL omB : ℕ → ℕ)
    (hproc' : proc' < R) (hpos'_fit : pos' + (1 + w + jb.length) ≤ u16)
    (hom0 : ∀ p < R, ∀ b < u16, om0 (p + R * b) = if mem p b then 1 else 0)
    (homL_o : ∀ addr, (∀ i < w, addr ≠ proc' + R * (pos' + 1 + i)) →
      omL addr = Function.update om0 (proc' + R * pos') 1 addr)
    (homL_v : ∀ i < w, omL (proc' + R * (pos' + 1 + i)) =
      if jb.length.testBit (w - 1 - i) then 1 else 0)
    (homB_o : ∀ addr, (∀ i < jb.length, addr ≠ proc' + R * (pos' + 1 + w + i)) →
      omB addr = omL addr)
    (homB_v : ∀ i (hi : i < jb.length), omB (proc' + R * (pos' + 1 + w + i)) =
      if jb[i] then 1 else 0) :
    ∀ p < R, ∀ b < u16, omB (p + R * b) =
      if (if p = proc' ∧ pos' ≤ b ∧ b < pos' + (1 + w + jb.length) then
          (serializeJob w jb).getD (b - pos') false
        else mem p b) then 1 else 0 := by
  intro p hp_lt b hb_lt
  by_cases hin : p = proc' ∧ pos' ≤ b ∧ b < pos' + (1 + w + jb.length)
  · simp only [if_pos hin]
    rcases hin with ⟨hp_eq, hb1, hb2⟩
    subst p
    by_cases hb0 : b = pos'
    · subst hb0
      rw [homB_o _ (fun i hi => by
        intro heq; have := (proc_mul_add_inj hp_lt hp_lt heq).2; omega)]
      rw [homL_o _ (fun i hi => by
        intro heq; have := (proc_mul_add_inj hp_lt hp_lt heq).2; omega)]
      rw [Function.update_self]
      simp [serializeJob]
    · by_cases hbL : b < pos' + 1 + w
      · have h1 := homB_o (proc' + R * b) (fun i hi heq => by
          have := (proc_mul_add_inj hp_lt hp_lt heq).2; omega)
        have h2 := homL_v (b - (pos' + 1)) (by omega)
        have hsub : pos' + 1 + (b - (pos' + 1)) = b := by omega
        rw [hsub] at h2
        rw [h1, h2]
        simp only [serializeJob, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp [bigEndianBits_length]; omega),
          List.getElem?_append_right (by simp; omega)]
        rw [show b - pos' - ([true] : List Bool).length = b - (pos' + 1) by simp; omega,
          bigEndianBits, List.getElem?_map, List.getElem?_range (by omega),
          Option.map_some, Option.getD_some]
      · have h1 := homB_v (b - (pos' + 1 + w)) (by omega)
        have hsub : pos' + 1 + w + (b - (pos' + 1 + w)) = b := by omega
        rw [hsub] at h1
        rw [h1]
        simp only [serializeJob, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp [bigEndianBits_length]; omega),
          show ([true] ++ bigEndianBits w jb.length).length = w + 1 by
            simp [bigEndianBits_length],
          show b - pos' - (w + 1) = b - (pos' + 1 + w) by omega,
          List.getElem?_eq_getElem (by omega)]
        rfl
  · simp only [if_neg hin]
    rw [homB_o _ (fun i hi heq => by
      rcases proc_mul_add_inj hp_lt hproc' heq with ⟨rfl, hb_eq⟩
      apply hin; exact ⟨rfl, by omega, by omega⟩)]
    rw [homL_o _ (fun i hi heq => by
      rcases proc_mul_add_inj hp_lt hproc' heq with ⟨rfl, hb_eq⟩
      apply hin; exact ⟨rfl, by omega, by omega⟩)]
    have hne0 : p + R * b ≠ proc' + R * pos' := by
      intro heq; rcases proc_mul_add_inj hp_lt hproc' heq with ⟨rfl, hb_eq⟩
      apply hin; exact ⟨rfl, by omega, by omega⟩
    rw [Function.update_of_ne hne0]
    exact hom0 p hp_lt b hb_lt

/-- Exact simulation lemma for `rEmitSerializedJob` proving that executing it on a state holding
`(proc, pos, proc + R * pos)` and `workMem[jbStart .. jbStart + jb.length - 1] = jb` advances
the state and `outMem` identically to `packJobsStep w u16 (proc, pos, mem) jb`. -/
lemma evalRStmt_rEmitSerializedJob (w R A u u16 : ℕ) (Dc : ℕ → ℕ)
    (regs : Fin 11 → Fin 16) (hInj : Function.Injective regs)
    (hSafe : ∀ i : Fin 11, regs i ≠ rZeroReg ∧ regs i ≠ rTmpReg)
    (hw : 2 ≤ w) (_hR : 0 < R) (hRu16 : R * u16 ≤ R * u / 16) (hRu16_w : R * (u16 + 1) < 2 ^ w)
    (hu16_w : 2 * u16 < 2 ^ w)
    (proc pos jbStart : ℕ) (jb : List Bool) (mem : ℕ → ℕ → Bool)
    (hpos : pos ≤ u16) (hjb_fit : 1 + w + jb.length ≤ u16) (hjb_w : jbStart + jb.length < 2 ^ w)
    (hjb_len_w : jb.length < 2 ^ w)
    (hproc_next : (if pos + (1 + w + jb.length) ≤ u16 then proc else proc + 1) < R)
    (m : SeqMachine) (r rem : ℕ)
    (hmp : m.padded = false) (hmh : m.halted = none) (hmz : m.regs rZeroReg = 0)
    (hm_proc : m.regs (regs 0) = proc) (hm_pos : m.regs (regs 1) = pos)
    (hm_oa : m.regs (regs 2) = proc + R * pos) (hm_js : m.regs (regs 3) = jbStart)
    (hm_jl : m.regs (regs 4) = jb.length)
    (hwm_jb : ∀ i (hi : i < jb.length), m.workMem (jbStart + i) = if jb[i] then 1 else 0)
    (hom_mem : ∀ p < R, ∀ b < u16, m.outMem (p + R * b) = if mem p b then 1 else 0)
    (hrem : 66 * w + 54 * jb.length + 156 ≤ rem)
    (hpc : m.pc + 5 * (rEmitSerializedJob w R u16 (regs 0) (regs 1) (regs 2) (regs 3)
      (regs 4) (regs 5) (regs 6) (regs 7) (regs 8) (regs 9) (regs 10)).instrCount < 2 ^ w) :
    let st' := packJobsStep w u16 (proc, pos, mem) jb
    ∃ m' r' rem',
      evalRStmt w R A u Dc (fun _ => false)
        (rEmitSerializedJob w R u16 (regs 0) (regs 1) (regs 2) (regs 3) (regs 4) (regs 5)
          (regs 6) (regs 7) (regs 8) (regs 9) (regs 10)) m r rem = some (.exited m' r' rem') ∧
      m'.padded = false ∧ m'.halted = none ∧ m'.regs rZeroReg = 0 ∧
      m'.pc = m.pc + 5 * (rEmitSerializedJob w R u16 (regs 0) (regs 1) (regs 2) (regs 3)
        (regs 4) (regs 5) (regs 6) (regs 7) (regs 8) (regs 9) (regs 10)).instrCount ∧
      m'.regs (regs 0) = st'.1 ∧ m'.regs (regs 1) = st'.2.1 ∧
      m'.regs (regs 2) = st'.1 + R * st'.2.1 ∧ m'.workMem = m.workMem ∧
      rem ≤ rem' + (66 * w + 54 * jb.length + 156) ∧ r' = r + (rem - rem') ∧
      (∀ p < R, ∀ b < u16, m'.outMem (p + R * b) = if st'.2.2 p b then 1 else 0) ∧
      (∀ reg, (∀ i : Fin 11, reg ≠ regs i) → reg ≠ rTmpReg → m'.regs reg = m.regs reg) := by
  classical
  let rProc := regs 0; let rPos := regs 1; let rOutAddr := regs 2
  let rJbStart := regs 3; let rJbLen := regs 4; let rI := regs 5
  let rBit := regs 6; let rOne := regs 7; let rTmp1 := regs 8
  let rTmp2 := regs 9; let rTmp3 := regs 10
  let proc' := if pos + (1 + w + jb.length) ≤ u16 then proc else proc + 1
  let pos' := if pos + (1 + w + jb.length) ≤ u16 then pos else 0
  have hlen_s : (serializeJob w jb).length = 1 + w + jb.length := serializeJob_length w jb
  have hst'_eq : packJobsStep w u16 (proc, pos, mem) jb =
      (proc', pos' + (1 + w + jb.length), fun p b =>
        if p = proc' ∧ pos' ≤ b ∧ b < pos' + (1 + w + jb.length) then
          (serializeJob w jb).getD (b - pos') false
        else mem p b) := by
    simp only [packJobsStep, hlen_s, proc', pos']
    split_ifs <;> rfl
  have h2w1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hR_2w : R < 2 ^ w := by
    calc R = R * 1 := (Nat.mul_one R).symm
      _ ≤ R * (u16 + 1) := Nat.mul_le_mul_left _ (by omega)
      _ < 2 ^ w := hRu16_w
  have h1w_lt : 1 + w + jb.length < 2 ^ w := by omega
  have hpos_sum_lt : pos + (1 + w + jb.length) < 2 ^ w := by omega
  have hpos'_fit : pos' + (1 + w + jb.length) ≤ u16 := by
    dsimp only [pos']; split_ifs <;> omega
  have hif_branch : RStmt.ifZero rTmp1
      (rSeqList [rImm rOne 1, rAdd rProc rProc rOne, rImm rPos 0, rCopy rOutAddr rProc])
      .nop = _ := rfl
  have hpc_ic : 6 ≤ (rEmitSerializedJob w R u16 (regs 0) (regs 1) (regs 2) (regs 3)
      (regs 4) (regs 5) (regs 6) (regs 7) (regs 8) (regs 9) (regs 10)).instrCount := by
    simp [rEmitSerializedJob, rSeqList, rImm, rAdd, rUlt, RStmt.instrCount]; omega
  -- Step 1-5: compute `rTmp1 := decide (pos + (1 + w + jb.length) < u16 + 1)`
  dsimp only [rEmitSerializedJob, rSeqList, rImm, rAdd, rUlt, rCopy, rStoreOut]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rTmp1 0 0 (1 + w) m r rem hmp hmh (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, hmp, hmh, Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte,
    ramWordMask, Nat.mod_eq_of_lt (by omega : 1 + w < 2 ^ w), show m.pc + 5 < 2 ^ w by omega]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rTmp1 rTmp1 rJbLen 0 _ (r + 6) (rem - 6) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    Function.update_apply, rJbLen, rTmp1, hInj.ne (by decide : (4 : Fin 11) ≠ 8), hm_jl,
    ramWordMask, Nat.mod_eq_of_lt h1w_lt, show m.pc + 5 + 5 < 2 ^ w by omega,
    show r + 6 + 6 = r + 12 by omega, show rem - 6 - 6 = rem - 12 by omega]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rTmp2 rPos rTmp1 0 _ (r + 12) (rem - 12) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    Function.update_apply, rPos, rTmp1, hInj.ne (by decide : (1 : Fin 11) ≠ 8), hm_pos,
    ramWordMask, Nat.mod_eq_of_lt hpos_sum_lt, show m.pc + 5 + 5 + 5 < 2 ^ w by omega,
    show r + 12 + 6 = r + 18 by omega, show rem - 12 - 6 = rem - 18 by omega]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rTmp3 0 0 (u16 + 1) _ (r + 18) (rem - 18) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    ramWordMask, Nat.mod_eq_of_lt (by omega : u16 + 1 < 2 ^ w),
    show m.pc + 5 + 5 + 5 + 5 < 2 ^ w by omega,
    show r + 18 + 6 = r + 24 by omega, show rem - 18 - 6 = rem - 24 by omega]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rTmp1 rTmp2 rTmp3 0 _ (r + 24) (rem - 24) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    Function.update_apply, rTmp2, rTmp3, hInj.ne (by decide : (9 : Fin 11) ≠ 10),
    show m.pc + 5 + 5 + 5 + 5 + 5 < 2 ^ w by omega,
    show r + 24 + 6 = r + 30 by omega, show rem - 24 - 6 = rem - 30 by omega]
  let m5 : SeqMachine :=
    { regs := Function.update (Function.update (Function.update (Function.update
        (Function.update m.regs rTmp1 (1 + w)) rTmp1 (1 + w + jb.length))
        rTmp2 (pos + (1 + w + jb.length))) rTmp3 (u16 + 1))
        rTmp1 (if pos + (1 + w + jb.length) < u16 + 1 then 1 else 0),
      pc := m.pc + 5 + 5 + 5 + 5 + 5, padded := false, halted := none,
      workMem := m.workMem, outMem := m.outMem }
  let pc5 := m.pc + 25
  let sIf := RStmt.ifZero rTmp1
    (rSeqList [rImm rOne 1, rAdd rProc rProc rOne, rImm rPos 0, rCopy rOutAddr rProc]) .nop
  have hpc_if : pc5 + 5 * sIf.instrCount < 2 ^ w := by
    have hic_le : 5 + sIf.instrCount ≤ (rEmitSerializedJob w R u16 (regs 0) (regs 1) (regs 2)
        (regs 3) (regs 4) (regs 5) (regs 6) (regs 7) (regs 8) (regs 9)
        (regs 10)).instrCount := by
      simp [sIf, rEmitSerializedJob, rSeqList, rAssertLt, rAssertNonZero, rReject, rImm, rAdd,
        rCopy, rUlt, rStoreOut, rSub, rShr, rBand, rLoadWork, RStmt.instrCount]
    dsimp only [pc5]; omega
  obtain ⟨m6, r6, rem6, hIf_ev, hp6, hh6, hz6, hpc6, hproc6, hpos6, hoa6, hjs6, hjl6,
    hwm6, hom6, hrem6, hr6, hoth6⟩ :=
    evalRStmt_rEmitJob_sIf w R A u u16 Dc regs hInj hSafe hw hRu16_w proc pos jbStart jb
      hpos hproc_next m r rem hmz hm_proc hm_pos hm_oa hm_js hm_jl hrem hpc_if
  change m6.regs rProc = proc' at hproc6
  change m6.regs rPos = pos' at hpos6
  change m6.regs rOutAddr = proc' + R * pos' at hoa6
  dsimp only [sIf, rSeqList, rImm, rAdd, rCopy, rProc, rPos, rOutAddr, rOne, rTmp1, m5,
    rTmp2, rTmp3] at hIf_ev
  rw [evalRStmt_seq, hIf_ev]
  dsimp only
  -- Next 8 instructions write leading `1`, update cursors, and set up `lenLoop`
  have hoa6_lt : proc' + R * pos' < R * u / 16 := by
    have h1 : proc' + R * pos' < R * (pos' + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have h2 : R * (pos' + 1) ≤ R * u16 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hpc_60 : m6.pc + 60 < 2 ^ w := by
    rw [hpc6]
    simp [rEmitSerializedJob, rSeqList, rAssertLt, rAssertNonZero, rReject, rImm, rAdd, rCopy,
      rUlt, rStoreOut, rSub, rShr, rBand, rLoadWork, RStmt.instrCount] at hpc ⊢
    omega
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rTmp3 0 0 R m6 r6 rem6 hp6 hh6 (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, hp6, hh6, Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte,
    ramWordMask, Nat.mod_eq_of_lt hR_2w, show m6.pc + 5 < 2 ^ w by omega]
  dsimp only [rAssertLt, rSeqList, rImm, rUlt]
  rw [evalRStmt_seq, evalRStmt_seq,
    evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
      rTmp1 rProc rTmp3 0 _ (r6 + 6) (rem6 - 6) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    Function.update_self, Function.update_of_ne (hInj.ne (by decide : (0 : Fin 11) ≠ 10)),
    rProc, rTmp3, hproc6, show r6 + 6 + 6 = r6 + 12 by omega,
    show rem6 - 6 - 6 = rem6 - 12 by omega, show m6.pc + 5 + 5 < 2 ^ w by omega]
  have hz7 : Function.update (Function.update m6.regs rTmp3 R) rTmp1
      (if proc' < R then 1 else 0) rZeroReg = 0 := by
    simp [rTmp3, rTmp1, (hSafe 10).1.symm, (hSafe 8).1.symm, hz6]
  have hpc_ass : m6.pc + 10 + 5 * (rAssertNonZero rTmp1).instrCount < 2 ^ w := by
    simp [rAssertNonZero, rReject, RStmt.instrCount]; omega
  rw [evalRStmt_rAssertNonZero w R A u Dc _ rTmp1 _ (r6 + 12) (rem6 - 12)
    rfl rfl hz7 (by omega) hpc_ass (fun _ _ => rfl)]
  dsimp only
  have hne0 : Function.update (Function.update m6.regs (regs 10) R) rTmp1
      (if proc' < R then 1 else 0) rTmp1 ≠ 0 := by
    simp only [Fin.isValue, Function.update_self, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_lt, not_le]
    exact hproc_next
  rw [if_pos hne0]
  rw [show r6 + 12 + 12 = r6 + 24 by omega, show rem6 - 12 - 12 = rem6 - 24 by omega]
  dsimp only
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rOne 0 0 1 _ (r6 + 24) (rem6 - 24) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    ramWordMask, Nat.mod_eq_of_lt h2w1,
    show r6 + 24 + 6 = r6 + 30 by omega, show rem6 - 24 - 6 = rem6 - 30 by omega,
    show m6.pc + 10 + 5 * (rAssertNonZero rTmp1).instrCount + 5 < 2 ^ w by
      simp [rAssertNonZero, rReject, RStmt.instrCount]; omega]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rOne rOutAddr 0 0 _ (r6 + 30) (rem6 - 30) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    Function.update_self, Function.update_of_ne (hInj.ne (by decide : (2 : Fin 11) ≠ 7)),
    Function.update_of_ne (hInj.ne (by decide : (2 : Fin 11) ≠ 8)),
    Function.update_of_ne (hInj.ne (by decide : (2 : Fin 11) ≠ 10)),
    rOutAddr, rOne, rTmp1, hoa6, hoa6_lt, show (1 : ℕ) < 2 by omega, and_self,
    show r6 + 30 + 6 = r6 + 36 by omega, show rem6 - 30 - 6 = rem6 - 36 by omega,
    show m6.pc + 10 + 5 * (rAssertNonZero rTmp1).instrCount + 5 + 5 < 2 ^ w by
      simp [rAssertNonZero, rReject, RStmt.instrCount]; omega]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rPos rPos rOne 0 _ (r6 + 36) (rem6 - 36) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    Function.update_self, Function.update_of_ne (hInj.ne (by decide : (1 : Fin 11) ≠ 7)),
    Function.update_of_ne (hInj.ne (by decide : (1 : Fin 11) ≠ 8)),
    Function.update_of_ne (hInj.ne (by decide : (1 : Fin 11) ≠ 10)),
    rPos, rOne, rTmp1, hpos6, ramWordMask, Nat.mod_eq_of_lt (by omega : pos' + 1 < 2 ^ w),
    show r6 + 36 + 6 = r6 + 42 by omega, show rem6 - 36 - 6 = rem6 - 42 by omega,
    show m6.pc + 10 + 5 * (rAssertNonZero rTmp1).instrCount + 5 + 5 + 5 < 2 ^ w by
      simp [rAssertNonZero, rReject, RStmt.instrCount]; omega]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rOutAddr rOutAddr rTmp3 0 _ (r6 + 42) (rem6 - 42) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    Function.update_of_ne (hInj.ne (by decide : (2 : Fin 11) ≠ 1)),
    Function.update_of_ne (hInj.ne (by decide : (2 : Fin 11) ≠ 7)),
    Function.update_of_ne (hInj.ne (by decide : (2 : Fin 11) ≠ 8)),
    Function.update_of_ne (hInj.ne (by decide : (2 : Fin 11) ≠ 10)),
    Function.update_of_ne (hInj.ne (by decide : (10 : Fin 11) ≠ 1)),
    Function.update_of_ne (hInj.ne (by decide : (10 : Fin 11) ≠ 7)),
    Function.update_of_ne (hInj.ne (by decide : (10 : Fin 11) ≠ 8)),
    Function.update_self, rOutAddr, rTmp1, rTmp3, hoa6, ramWordMask,
    show proc' + R * pos' + R = proc' + R * (pos' + 1) by ring,
    Nat.mod_eq_of_lt (by
      have h1 : proc' + R * (pos' + 1) < R * (pos' + 2) := by
        rw [show R * (pos' + 2) = R * (pos' + 1) + R by ring]; omega
      have h2 : R * (pos' + 2) ≤ R * (u16 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega : proc' + R * (pos' + 1) < 2 ^ w),
    show r6 + 42 + 6 = r6 + 48 by omega, show rem6 - 42 - 6 = rem6 - 48 by omega,
    show m6.pc + 10 + 5 * (rAssertNonZero rTmp1).instrCount + 5 + 5 + 5 + 5 < 2 ^ w by
      simp [rAssertNonZero, rReject, RStmt.instrCount]; omega]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rI 0 0 0 _ (r6 + 48) (rem6 - 48) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    ramWordMask, Nat.zero_mod,
    show r6 + 48 + 6 = r6 + 54 by omega, show rem6 - 48 - 6 = rem6 - 54 by omega,
    show m6.pc + 5 + 5 + 5 * (rAssertNonZero (regs 8)).instrCount + 5 + 5 + 5 + 5 + 5 < 2 ^ w by
      simp [rAssertNonZero, rReject, RStmt.instrCount]; omega]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rTmp2 0 0 w _ (r6 + 54) (rem6 - 54) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    ramWordMask, Nat.mod_eq_of_lt (Nat.lt_two_pow_self : w < 2 ^ w),
    show r6 + 54 + 6 = r6 + 60 by omega, show rem6 - 54 - 6 = rem6 - 60 by omega,
    show m6.pc + 5 + 5 + 5 * (rAssertNonZero (regs 8)).instrCount + 5 + 5 + 5 + 5 + 5 + 5 <
        2 ^ w by
      simp [rAssertNonZero, rReject, RStmt.instrCount]; omega]
  let mL0 : SeqMachine :=
    { regs := Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update m6.regs rTmp3 R)
          rTmp1 (if proc' < R then 1 else 0)) rOne 1) rPos (pos' + 1))
        rOutAddr (proc' + R * (pos' + 1))) rI 0) rTmp2 w
      pc := m6.pc + 5 + 5 + 5 * (rAssertNonZero (regs 8)).instrCount + 5 + 5 + 5 + 5 + 5 + 5
      padded := false
      halted := none
      workMem := m6.workMem
      outMem := Function.update m6.outMem (proc' + R * pos') 1 }
  have hmL0_zero : mL0.regs rZeroReg = 0 := by
    simp [mL0, rTmp2, rI, rOutAddr, rPos, rOne, (hSafe 9).1.symm, (hSafe 5).1.symm,
      (hSafe 2).1.symm, (hSafe 1).1.symm, (hSafe 7).1.symm, hz7]
  have hmL0_jl : mL0.regs rJbLen = jb.length := by
    simp [mL0, rJbLen, rTmp2, rI, rOutAddr, rPos, rOne, rTmp1, rTmp3,
      hInj.ne (by decide : (4 : Fin 11) ≠ 9),
      hInj.ne (by decide : (4 : Fin 11) ≠ 5), hInj.ne (by decide : (4 : Fin 11) ≠ 2),
      hInj.ne (by decide : (4 : Fin 11) ≠ 1), hInj.ne (by decide : (4 : Fin 11) ≠ 7),
      hInj.ne (by decide : (4 : Fin 11) ≠ 8), hInj.ne (by decide : (4 : Fin 11) ≠ 10), hjl6]
  have hmL0_js : mL0.regs rJbStart = jbStart := by
    simp [mL0, rJbStart, rTmp2, rI, rOutAddr, rPos, rOne, rTmp1, rTmp3,
      hInj.ne (by decide : (3 : Fin 11) ≠ 9),
      hInj.ne (by decide : (3 : Fin 11) ≠ 5), hInj.ne (by decide : (3 : Fin 11) ≠ 2),
      hInj.ne (by decide : (3 : Fin 11) ≠ 1), hInj.ne (by decide : (3 : Fin 11) ≠ 7),
      hInj.ne (by decide : (3 : Fin 11) ≠ 8), hInj.ne (by decide : (3 : Fin 11) ≠ 10), hjs6]
  have hpc_lenLoop : mL0.pc + 5 * (RStmt.whileLt rI rTmp2 (rSeqList
      [rSub rTmp1 rTmp2 rOne, rSub rTmp1 rTmp1 rI, rShr rBit rJbLen rTmp1, rBand rBit rBit rOne,
       rStoreOut rBit rOutAddr, rAdd rPos rPos rOne, rAdd rOutAddr rOutAddr rTmp3,
       rAdd rI rI rOne])).instrCount < 2 ^ w := by
    dsimp only [mL0]; rw [hpc6]
    simp [rEmitSerializedJob, rSeqList, rAssertLt, rAssertNonZero, rReject, rImm, rAdd,
      rCopy, rUlt, rStoreOut, rSub, rShr, rBand, rLoadWork, RStmt.instrCount] at hpc ⊢
    omega
  obtain ⟨mL, rL, remL, hevL, hpL, hhL, hzL, hpcL, hposL, hoaL, hiL, h1L, ht3L, hjlL, hwmL,
      hremL, hrL, homL_o, homL_v, hothL⟩ :=
    evalRStmt_rEmitLenLoop w R A u Dc rPos rOutAddr rJbLen rI rBit rOne rTmp1 rTmp2 rTmp3
      (hSafe 1) (hSafe 2) (hSafe 5) (hSafe 6) (hSafe 7) (hSafe 8) (hSafe 9) (hSafe 10)
      (hSafe 4).2
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      hw proc' (pos' + 1) u16 hproc_next (by omega) hRu16 hRu16_w mL0
      (r6 + 60) (rem6 - 60) rfl rfl hmL0_zero
      (by simp [mL0, rPos, rTmp2, rI, rOutAddr, hInj.ne (by decide : (1 : Fin 11) ≠ 9),
        hInj.ne (by decide : (1 : Fin 11) ≠ 5), hInj.ne (by decide : (1 : Fin 11) ≠ 2)])
      (by simp [mL0, rOutAddr, rTmp2, rI, hInj.ne (by decide : (2 : Fin 11) ≠ 9),
        hInj.ne (by decide : (2 : Fin 11) ≠ 5)])
      (by simp [mL0])
      (by simp [mL0, rOne, rTmp2, rI, rOutAddr, rPos, hInj.ne (by decide : (7 : Fin 11) ≠ 9),
        hInj.ne (by decide : (7 : Fin 11) ≠ 5), hInj.ne (by decide : (7 : Fin 11) ≠ 2),
        hInj.ne (by decide : (7 : Fin 11) ≠ 1)])
      (by simp [mL0, rTmp3, rTmp2, rI, rOutAddr, rPos, rOne, rTmp1,
        hInj.ne (by decide : (10 : Fin 11) ≠ 9),
        hInj.ne (by decide : (10 : Fin 11) ≠ 5), hInj.ne (by decide : (10 : Fin 11) ≠ 2),
        hInj.ne (by decide : (10 : Fin 11) ≠ 1), hInj.ne (by decide : (10 : Fin 11) ≠ 7),
        hInj.ne (by decide : (10 : Fin 11) ≠ 8)])
      (by simp [mL0, rI, rTmp2, hInj.ne (by decide : (5 : Fin 11) ≠ 9)])
      (by rw [hmL0_jl]; exact hjb_len_w) (by omega) hpc_lenLoop
  rw [evalRStmt_seq]
  erw [hevL]
  dsimp only
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rI 0 0 0 mL rL remL hpL hhL (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, hpL, hhL, Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte,
    ramWordMask, Nat.zero_mod,
    show mL.pc + 5 < 2 ^ w by
      rw [hpcL]; dsimp only [mL0]; rw [hpc6]
      simp [rEmitSerializedJob, rSeqList, rAssertLt, rAssertNonZero, rReject, rImm, rAdd,
        rCopy, rUlt, rStoreOut, rSub, rShr, rBand, rLoadWork, RStmt.instrCount] at hpc ⊢
      omega]
  let mB0 : SeqMachine :=
    { regs := Function.update mL.regs rI 0
      pc := mL.pc + 5
      padded := false
      halted := none
      workMem := mL.workMem
      outMem := mL.outMem }
  have hmB0_zero : mB0.regs rZeroReg = 0 := by
    simp [mB0, rI, (hSafe 5).1.symm, hzL]
  have hmB0_js : mB0.regs rJbStart = jbStart := by
    have hLjs := hothL rJbStart (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hSafe 3).2
    simp [mB0, rJbStart, rI, hInj.ne (by decide : (3 : Fin 11) ≠ 5), hLjs, hmL0_js]
  have hpc_bodyLoop' : mB0.pc + 5 * (RStmt.whileLt rI rJbLen (rSeqList
      [rAdd rTmp1 rJbStart rI, rLoadWork rBit rTmp1, rStoreOut rBit rOutAddr,
       rAdd rPos rPos rOne, rAdd rOutAddr rOutAddr rTmp3,
       rAdd rI rI rOne])).instrCount < 2 ^ w := by
    dsimp only [mB0]; rw [hpcL]; dsimp only [mL0]; rw [hpc6]
    simp [rEmitSerializedJob, rSeqList, rAssertLt, rAssertNonZero, rReject, rImm, rAdd,
      rCopy, rUlt, rStoreOut, rSub, rShr, rBand, rLoadWork, RStmt.instrCount] at hpc ⊢
    omega
  obtain ⟨mB, rB, remB, hevB, hpB, hhB, hzB, hpcB, hposB, hoaB, hwmB, hremB, hrB, homB_o,
      homB_v, hothB⟩ :=
    evalRStmt_rEmitBodyLoop w R A u Dc rPos rOutAddr rJbStart rJbLen rI rBit rOne rTmp1 rTmp3
      (hSafe 1) (hSafe 2) (hSafe 5) (hSafe 6) (hSafe 8) (hSafe 3).2 (hSafe 4).2 (hSafe 7).2
      (hSafe 10).2
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) hw proc' (pos' + 1 + w) u16 jbStart jb
      hproc_next (by omega) hRu16 hRu16_w hjb_w mB0 (rL + 6) (remL - 6) rfl rfl hmB0_zero
      (by simp [mB0, rPos, rI, hInj.ne (by decide : (1 : Fin 11) ≠ 5), hposL])
      (by simp [mB0, rOutAddr, rI, hInj.ne (by decide : (2 : Fin 11) ≠ 5), hoaL])
      hmB0_js
      (by simp [mB0, rJbLen, rI, hInj.ne (by decide : (4 : Fin 11) ≠ 5), hjlL, hmL0_jl])
      (by simp [mB0, rOne, rI, hInj.ne (by decide : (7 : Fin 11) ≠ 5), h1L])
      (by simp [mB0, rTmp3, rI, hInj.ne (by decide : (10 : Fin 11) ≠ 5), ht3L])
      (by simp [mB0])
      (by dsimp only [mB0]; rw [hwmL]; dsimp only [mL0]; rw [hwm6]; exact hwm_jb)
      (by omega) hpc_bodyLoop'
  have hIf_le := (evalRStmt_progress w R A u Dc (fun _ => false) (rem - 30) sIf m5 m6 (r + 30) r6
    rem6 hIf_ev).1
  have hL_le := (evalRStmt_progress w R A u Dc (fun _ => false) (rem6 - 60) _ mL0 mL (r6 + 60) rL
    remL hevL).1
  have hB_le := (evalRStmt_progress w R A u Dc (fun _ => false) (remL - 6) _ mB0 mB (rL + 6) rB
    remB hevB).1
  erw [hevB]
  refine ⟨mB, rB, remB, rfl, hpB, hhB, hzB, ?_, ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_⟩
  · rw [hpcB]; dsimp only [mB0]; rw [hpcL]; dsimp only [mL0]; rw [hpc6]
    simp [rSeqList, rAssertNonZero, rReject, rImm, rAdd, rCopy, rStoreOut,
      rSub, rShr, rBand, rLoadWork, RStmt.instrCount]
  · have := hothB rProc (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hSafe 0).2
    have hL := hothL rProc (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
      (hInj.ne (by decide)) (hSafe 0).2
    simp [hst'_eq, this, mB0, rProc, rI, hInj.ne (by decide : (0 : Fin 11) ≠ 5), hL,
      mL0, rTmp2, rOutAddr, rPos, rOne, rTmp1, rTmp3,
      hInj.ne (by decide : (0 : Fin 11) ≠ 9), hInj.ne (by decide : (0 : Fin 11) ≠ 2),
      hInj.ne (by decide : (0 : Fin 11) ≠ 1), hInj.ne (by decide : (0 : Fin 11) ≠ 7),
      hInj.ne (by decide : (0 : Fin 11) ≠ 8), hInj.ne (by decide : (0 : Fin 11) ≠ 10), hproc6]
  · rw [hst'_eq, hposB]; simp only [Nat.add_assoc]
  · rw [hst'_eq, hoaB]; simp only [Nat.add_assoc]
  · rw [hwmB]; dsimp only [mB0]; rw [hwmL]; exact hwm6
  · rw [hst'_eq]
    exact rEmitJob_outMem_ok w R u16 proc' pos' jb mem m6.outMem mL.outMem mB.outMem
      hproc_next hpos'_fit (by rw [hom6]; exact hom_mem)
      (fun addr ha => by rw [homL_o addr ha])
      (fun i hi => by rw [homL_v i hi, hmL0_jl])
      (fun addr ha => by rw [homB_o addr ha]) homB_v
  · intro reg hri htmp
    have hB := hothB reg (hri 1) (hri 2) (hri 5) (hri 6) (hri 8) htmp
    have hL := hothL reg (hri 1) (hri 2) (hri 5) (hri 6) (hri 8) (hri 9) (hri 10) (hri 7) htmp
    rw [hB]; dsimp only [mB0]
    rw [Function.update_of_ne (hri 5), hL]
    dsimp only [mL0]
    rw [Function.update_of_ne (hri 9), Function.update_of_ne (hri 5),
      Function.update_of_ne (hri 2), Function.update_of_ne (hri 1),
      Function.update_of_ne (hri 7), Function.update_of_ne (hri 8),
      Function.update_of_ne (hri 10), hoth6 reg hri htmp]

/-! ### Part 3G: Work-Memory Structured DSL (`MemStmt`) Compiled to `RStmt` -/

/-- Binary arithmetic/bitwise/comparison operations supported by `MemStmt`. -/
inductive MemBinOp : Type
  | add | sub | band | bxor | shl | shr | ult | mul | div | mod
  deriving DecidableEq, Repr

/-- Pure specification of `MemBinOp` on `w`-bit words. -/
def evalMemBinOp (w : ℕ) : MemBinOp → ℕ → ℕ → Option ℕ
  | .add, a, b => some (ramWordMask w (a + b))
  | .sub, a, b => some (ramWordMask w (a + (2 ^ w - ramWordMask w b)))
  | .band, a, b => some (a &&& b)
  | .bxor, a, b => some (a ^^^ b)
  | .shl, a, b => some (if b < w then ramWordMask w (a <<< b) else 0)
  | .shr, a, b => some (if b < w then ramWordMask w (a >>> b) else 0)
  | .ult, a, b => some (if a < b then 1 else 0)
  | .mul, a, b => if a * b < 2 ^ w ∧ b < 2 ^ (w - 1) then some (a * b) else none
  | .div, a, b => if a < 2 ^ (w - 1) ∧ 0 < b ∧ 2 * b ≤ 2 ^ w then some (a / b) else none
  | .mod, a, b => if a < 2 ^ (w - 1) ∧ 0 < b ∧ 2 * b ≤ 2 ^ w then some (a % b) else none

/-- Structured imperative DSL whose variables live in `workMem`, compiled cleanly into
choice-free `RStmt` using scratch registers `0..8`. -/
inductive MemStmt : Type
  | nop
  | setConst (dst val : ℕ)
  | copy (dst src : ℕ)
  | binOp (op : MemBinOp) (dst a b : ℕ)
  | loadInd (dst addrSlot : ℕ)
  | storeInd (addrSlot valSlot : ℕ)
  | loadDescr (dst addrSlot : ℕ)
  | storeOut (addrSlot valSlot : ℕ)
  | assertNZ (condSlot : ℕ)
  | ifZero (condSlot : ℕ) (sThen sElse : MemStmt)
  | whileLt (idxSlot boundSlot : ℕ) (sBody : MemStmt)
  | seq (s₁ s₂ : MemStmt)

/-- Compile a `MemStmt` to a `ChoiceFree`, `SafeRegs` `RStmt` using registers `0..8`. -/
def compileMemStmt (w : ℕ) : MemStmt → RStmt
  | .nop => .nop
  | .setConst dst val =>
    rSeqList [rImm 0 val, rWriteWorkConst 0 dst 8]
  | .copy dst src =>
    rSeqList [rReadWorkConst 0 src 8, rWriteWorkConst 0 dst 8]
  | .binOp op dst a b =>
    match op with
    | .add => rSeqList [rReadWorkConst 1 a 8, rReadWorkConst 2 b 8, rAdd 0 1 2,
        rWriteWorkConst 0 dst 8]
    | .sub => rSeqList [rReadWorkConst 1 a 8, rReadWorkConst 2 b 8, rSub 0 1 2,
        rWriteWorkConst 0 dst 8]
    | .band => rSeqList [rReadWorkConst 1 a 8, rReadWorkConst 2 b 8, rBand 0 1 2,
        rWriteWorkConst 0 dst 8]
    | .bxor => rSeqList [rReadWorkConst 1 a 8, rReadWorkConst 2 b 8, rBxor 0 1 2,
        rWriteWorkConst 0 dst 8]
    | .shl => rSeqList [rReadWorkConst 1 a 8, rReadWorkConst 2 b 8, rShl 0 1 2,
        rWriteWorkConst 0 dst 8]
    | .shr => rSeqList [rReadWorkConst 1 a 8, rReadWorkConst 2 b 8, rShr 0 1 2,
        rWriteWorkConst 0 dst 8]
    | .ult => rSeqList [rReadWorkConst 1 a 8, rReadWorkConst 2 b 8, rUlt 0 1 2,
        rWriteWorkConst 0 dst 8]
    | .mul => rSeqList [rReadWorkConst 1 a 8, rReadWorkConst 2 b 8,
        rMulConstBits 0 1 2 3 4 5 6 (w - 1), rWriteWorkConst 0 dst 8]
    | .div => rSeqList [rReadWorkConst 2 a 8, rReadWorkConst 3 b 8,
        rDivModConstBits 0 1 2 3 4 5 6 7 8 (w - 1), rWriteWorkConst 0 dst 8]
    | .mod => rSeqList [rReadWorkConst 2 a 8, rReadWorkConst 3 b 8,
        rDivModConstBits 0 1 2 3 4 5 6 7 8 (w - 1), rWriteWorkConst 1 dst 8]
  | .loadInd dst addrSlot =>
    rSeqList [rReadWorkConst 0 addrSlot 8, rLoadWork 1 0, rWriteWorkConst 1 dst 8]
  | .storeInd addrSlot valSlot =>
    rSeqList [rReadWorkConst 0 addrSlot 8, rReadWorkConst 1 valSlot 8, rStoreWork 1 0]
  | .loadDescr dst addrSlot =>
    rSeqList [rReadWorkConst 0 addrSlot 8, rLoadDescr 1 0, rWriteWorkConst 1 dst 8]
  | .storeOut addrSlot valSlot =>
    rSeqList [rReadWorkConst 0 addrSlot 8, rReadWorkConst 1 valSlot 8, rStoreOut 1 0]
  | .assertNZ condSlot =>
    rSeqList [rReadWorkConst 0 condSlot 8, rAssertNonZero 0]
  | .ifZero condSlot sThen sElse =>
    rSeqList [rReadWorkConst 0 condSlot 8,
      .ifZero 0 (compileMemStmt w sThen) (compileMemStmt w sElse)]
  | .whileLt idxSlot boundSlot sBody =>
    rSeqList
      [ rReadWorkConst 0 idxSlot 8,
        rReadWorkConst 1 boundSlot 8,
        .whileLt 0 1
          (rSeqList [compileMemStmt w sBody, rReadWorkConst 0 idxSlot 8,
            rReadWorkConst 1 boundSlot 8]) ]
  | .seq s₁ s₂ => .seq (compileMemStmt w s₁) (compileMemStmt w s₂)

private lemma rReadWorkConst_safe (dst : Fin 16) (addr : ℕ) (rAddr : Fin 16)
    (hdst : dst ≠ rZeroReg ∧ dst ≠ rTmpReg) (hrA : rAddr ≠ rZeroReg ∧ rAddr ≠ rTmpReg) :
    (rReadWorkConst dst addr rAddr).SafeRegs :=
  rSeqList_safe [rImm rAddr addr, rLoadWork dst rAddr] (fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact rImm_safe rAddr hrA _
    · exact rLoadWork_safe dst rAddr hdst)

private lemma rWriteWorkConst_safe (val : Fin 16) (addr : ℕ) (rAddr : Fin 16)
    (hval : val ≠ rZeroReg ∧ val ≠ rTmpReg) (hrA : rAddr ≠ rZeroReg ∧ rAddr ≠ rTmpReg) :
    (rWriteWorkConst val addr rAddr).SafeRegs :=
  rSeqList_safe [rImm rAddr addr, rStoreWork val rAddr] (fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact rImm_safe rAddr hrA _
    · exact rStoreWork_safe val rAddr hval)

lemma compileMemStmt_safe (w : ℕ) (ms : MemStmt) : (compileMemStmt w ms).SafeRegs := by
  induction ms with
  | nop => trivial
  | setConst dst val =>
    exact ⟨rImm_safe 0 (by decide) _, rWriteWorkConst_safe 0 dst 8 (by decide) (by decide)⟩
  | copy dst src =>
    exact ⟨rReadWorkConst_safe 0 src 8 (by decide) (by decide),
      rWriteWorkConst_safe 0 dst 8 (by decide) (by decide)⟩
  | binOp op dst a b =>
    have hr1 := rReadWorkConst_safe 1 a 8 (by decide) (by decide)
    have hr2 := rReadWorkConst_safe 2 b 8 (by decide) (by decide)
    have hr2' := rReadWorkConst_safe 2 a 8 (by decide) (by decide)
    have hr3 := rReadWorkConst_safe 3 b 8 (by decide) (by decide)
    have hw0 := rWriteWorkConst_safe 0 dst 8 (by decide) (by decide)
    have hw1 := rWriteWorkConst_safe 1 dst 8 (by decide) (by decide)
    cases op
    · exact ⟨hr1, hr2, rAdd_safe _ _ _ (by decide), hw0⟩
    · exact ⟨hr1, hr2, rSub_safe _ _ _ (by decide), hw0⟩
    · exact ⟨hr1, hr2, rBand_safe _ _ _ (by decide), hw0⟩
    · exact ⟨hr1, hr2, rBxor_safe _ _ _ (by decide), hw0⟩
    · exact ⟨hr1, hr2, rShl_safe _ _ _ (by decide), hw0⟩
    · exact ⟨hr1, hr2, rShr_safe _ _ _ (by decide), hw0⟩
    · exact ⟨hr1, hr2, rUlt_safe _ _ _ (by decide), hw0⟩
    · exact ⟨hr1, hr2, rMulConstBits_safe (by decide) (by decide) (by decide) (by decide)
        (by decide), hw0⟩
    · exact ⟨hr2', hr3, rDivModConstBits_safe (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hw0⟩
    · exact ⟨hr2', hr3, rDivModConstBits_safe (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hw1⟩
  | loadInd dst addrSlot =>
    exact ⟨rReadWorkConst_safe 0 addrSlot 8 (by decide) (by decide),
      rLoadWork_safe 1 0 (by decide), rWriteWorkConst_safe 1 dst 8 (by decide) (by decide)⟩
  | storeInd addrSlot valSlot =>
    exact ⟨rReadWorkConst_safe 0 addrSlot 8 (by decide) (by decide),
      rReadWorkConst_safe 1 valSlot 8 (by decide) (by decide), rStoreWork_safe 1 0 (by decide)⟩
  | loadDescr dst addrSlot =>
    exact ⟨rReadWorkConst_safe 0 addrSlot 8 (by decide) (by decide),
      rLoadDescr_safe 1 0 (by decide), rWriteWorkConst_safe 1 dst 8 (by decide) (by decide)⟩
  | storeOut addrSlot valSlot =>
    exact ⟨rReadWorkConst_safe 0 addrSlot 8 (by decide) (by decide),
      rReadWorkConst_safe 1 valSlot 8 (by decide) (by decide), rStoreOut_safe 1 0 (by decide)⟩
  | assertNZ condSlot =>
    exact ⟨rReadWorkConst_safe 0 condSlot 8 (by decide) (by decide), ⟨rReject_safe, trivial⟩⟩
  | ifZero condSlot sThen sElse ihT ihE =>
    exact ⟨rReadWorkConst_safe 0 condSlot 8 (by decide) (by decide), ihT, ihE⟩
  | whileLt idxSlot boundSlot sBody ihB =>
    exact ⟨rReadWorkConst_safe 0 idxSlot 8 (by decide) (by decide),
      rReadWorkConst_safe 1 boundSlot 8 (by decide) (by decide),
      ⟨ihB, rReadWorkConst_safe 0 idxSlot 8 (by decide) (by decide),
        rReadWorkConst_safe 1 boundSlot 8 (by decide) (by decide)⟩⟩
  | seq s₁ s₂ ih1 ih2 => exact ⟨ih1, ih2⟩

lemma compileMemStmt_choiceFree (w : ℕ) (ms : MemStmt) : (compileMemStmt w ms).ChoiceFree := by
  induction ms with
  | nop => trivial
  | setConst _ _ =>
    simp [compileMemStmt, rSeqList, RStmt.ChoiceFree, rWriteWorkConst, rImm, rStoreWork]
  | copy _ _ =>
    simp [compileMemStmt, rSeqList, RStmt.ChoiceFree, rReadWorkConst, rWriteWorkConst, rImm,
      rLoadWork, rStoreWork]
  | binOp op _ _ _ =>
    cases op <;> simp [compileMemStmt, rSeqList, RStmt.ChoiceFree, rReadWorkConst,
      rWriteWorkConst, rImm, rLoadWork, rStoreWork, rAdd, rSub, rBand, rBxor, rShl, rShr, rUlt,
      rMulConstBits_choiceFree, rDivModConstBits_choiceFree]
  | loadInd _ _ =>
    simp [compileMemStmt, rSeqList, RStmt.ChoiceFree, rReadWorkConst, rWriteWorkConst, rImm,
      rLoadWork, rStoreWork]
  | storeInd _ _ =>
    simp [compileMemStmt, rSeqList, RStmt.ChoiceFree, rReadWorkConst, rImm, rLoadWork, rStoreWork]
  | loadDescr _ _ =>
    simp [compileMemStmt, rSeqList, RStmt.ChoiceFree, rReadWorkConst, rWriteWorkConst, rImm,
      rLoadWork, rLoadDescr, rStoreWork]
  | storeOut _ _ =>
    simp [compileMemStmt, rSeqList, RStmt.ChoiceFree, rReadWorkConst, rImm, rLoadWork, rStoreOut]
  | assertNZ _ =>
    simp [compileMemStmt, rSeqList, RStmt.ChoiceFree, rReadWorkConst, rImm, rLoadWork,
      rAssertNonZero, rReject]
  | ifZero _ _ _ ihT ihE =>
    simp [compileMemStmt, rSeqList, RStmt.ChoiceFree, rReadWorkConst, rImm, rLoadWork, ihT, ihE]
  | whileLt _ _ _ ihB =>
    simp [compileMemStmt, rSeqList, RStmt.ChoiceFree, rReadWorkConst, rImm, rLoadWork, ihB]
  | seq _ _ ih1 ih2 => exact ⟨ih1, ih2⟩

/-- Direct operational semantics of `MemStmt` on `(workMem, outMem)` tracking remaining
microstep fuel `rem`. -/
def evalMemStmt (w R A u : ℕ) (Dc : ℕ → ℕ) :
    MemStmt → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Option ((ℕ → ℕ) × (ℕ → ℕ) × ℕ)
  | .nop, wm, om, rem => some (wm, om, rem)
  | .setConst dst val, wm, om, rem =>
    if rem < 18 then none
    else some (Function.update wm dst (ramWordMask w val), om, rem - 18)
  | .copy dst src, wm, om, rem =>
    if rem < 24 then none
    else some (Function.update wm dst (wm src), om, rem - 24)
  | .binOp op dst a b, wm, om, rem =>
    let cost := match op with
      | .mul => 66 * w + 72
      | .div | .mod => 96 * w + 78
      | _ => 42
    if rem < cost then none
    else match evalMemBinOp w op (wm a) (wm b) with
      | none => none
      | some v => some (Function.update wm dst v, om, rem - cost)
  | .loadInd dst addrSlot, wm, om, rem =>
    if rem < 30 then none
    else some (Function.update wm dst (wm (wm addrSlot)), om, rem - 30)
  | .storeInd addrSlot valSlot, wm, om, rem =>
    if rem < 30 then none
    else some (Function.update wm (wm addrSlot) (wm valSlot), om, rem - 30)
  | .loadDescr dst addrSlot, wm, om, rem =>
    if rem < 30 ∨ ¬ (wm addrSlot < R * A) then none
    else some (Function.update wm dst (ramWordMask w (Dc (wm addrSlot))), om, rem - 30)
  | .storeOut addrSlot valSlot, wm, om, rem =>
    if rem < 30 ∨ ¬ (wm addrSlot < R * u / 16) ∨ ¬ (wm valSlot < 2) then none
    else some (wm, Function.update om (wm addrSlot) (wm valSlot), rem - 30)
  | .assertNZ condSlot, wm, om, rem =>
    if rem < 24 ∨ wm condSlot = 0 then none
    else some (wm, om, rem - 24)
  | .ifZero condSlot sThen sElse, wm, om, rem =>
    if rem < 24 then none
    else if wm condSlot = 0 then
      evalMemStmt w R A u Dc sThen wm om (rem - 18)
    else
      match evalMemStmt w R A u Dc sElse wm om (rem - 24) with
      | none => none
      | some (wm', om', rem') => some (wm', om', rem')
  | .whileLt idxSlot boundSlot sBody, wm, om, rem =>
    if _h : rem < 36 then none
    else if wm idxSlot < wm boundSlot then
      match evalMemStmt w R A u Dc sBody wm om (rem - 36) with
      | none => none
      | some (wm', om', rem') =>
        if _hrem' : rem' < 30 ∨ rem ≤ rem' then none
        else evalMemStmt w R A u Dc (.whileLt idxSlot boundSlot sBody) wm' om' (rem' - 30)
    else some (wm, om, rem - 36)
  | .seq s₁ s₂, wm, om, rem =>
    match evalMemStmt w R A u Dc s₁ wm om rem with
    | none => none
    | some (wm', om', rem') =>
      if _hle : rem' ≤ rem then evalMemStmt w R A u Dc s₂ wm' om' rem' else none
termination_by ms _ _ rem => (rem, sizeOf ms)
decreasing_by
  all_goals
    simp only [Prod.lex_def]
    try (left; omega)
    try (right; exact ⟨trivial, by simp only [MemStmt.seq.sizeOf_spec]; omega⟩)
    try
      cases Nat.lt_or_eq_of_le _hle with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr ⟨h, by simp only [MemStmt.seq.sizeOf_spec]; omega⟩

private lemma evalMemBinOp_lt_pow {w : ℕ} (hw : 1 ≤ w) (op : MemBinOp) {a b v : ℕ}
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hv : evalMemBinOp w op a b = some v) :
    v < 2 ^ w := by
  have h2w_pos : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  cases op <;> simp only [evalMemBinOp, Option.some.injEq] at hv
  all_goals
    try (subst hv; exact Nat.mod_lt _ h2w_pos)
  · subst hv; rw [Nat.and_comm]; exact Nat.and_lt_two_pow b ha
  · subst hv; exact Nat.xor_lt_two_pow ha hb
  · subst hv; split_ifs
    · exact Nat.mod_lt _ h2w_pos
    · exact h2w_pos
  · subst hv; split_ifs
    · exact Nat.mod_lt _ h2w_pos
    · exact h2w_pos
  · subst hv; split_ifs <;> omega
  · split_ifs at hv with hc; cases hv; exact hc.1
  · split_ifs at hv with hc; cases hv; exact lt_of_le_of_lt (Nat.div_le_self _ _) ha
  · split_ifs at hv with hc; cases hv; exact lt_of_lt_of_le (Nat.mod_lt _ hc.2.1) (by omega)

private lemma evalMemStmt_binOp_eq (w R A u : ℕ) (Dc : ℕ → ℕ)
    (op : MemBinOp) (dst a b : ℕ) (wm om : ℕ → ℕ) (rem : ℕ) :
    evalMemStmt w R A u Dc (.binOp op dst a b) wm om rem =
      if rem < (match op with | .mul => 66 * w + 72 | .div | .mod => 96 * w + 78 | _ => 42)
      then none
      else match evalMemBinOp w op (wm a) (wm b) with
        | none => none
        | some v => some (Function.update wm dst v, om,
            rem - (match op with
              | .mul => 66 * w + 72 | .div | .mod => 96 * w + 78 | _ => 42)) := by
  cases op <;> simp only [evalMemStmt]

lemma evalMemStmt_props (w R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) :
    ∀ (rem : ℕ) (ms : MemStmt) (wm om wm' om' : ℕ → ℕ) (rem' : ℕ),
      evalMemStmt w R A u Dc ms wm om rem = some (wm', om', rem') →
      (∀ a, wm a < 2 ^ w) →
      rem' ≤ rem ∧ (∀ a, wm' a < 2 ^ w) := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ihRem =>
    intro ms
    induction ms with
    | nop =>
      intro wm om wm' om' rem' hev hwm
      simp only [evalMemStmt, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      exact ⟨le_rfl, hwm⟩
    | setConst dst val =>
      intro wm om wm' om' rem' hev hwm
      simp only [evalMemStmt] at hev
      split_ifs at hev
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      refine ⟨Nat.sub_le _ _, fun a => ?_⟩
      by_cases ha : a = dst
      · subst ha; simp [ramWordMask, Nat.mod_lt _ (Nat.two_pow_pos w)]
      · simp [Function.update_of_ne ha, hwm a]
    | copy dst src =>
      intro wm om wm' om' rem' hev hwm
      simp only [evalMemStmt] at hev
      split_ifs at hev
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      refine ⟨Nat.sub_le _ _, fun a => ?_⟩
      by_cases ha : a = dst
      · subst ha; rw [Function.update_self]; exact hwm src
      · simp [Function.update_of_ne ha, hwm a]
    | binOp op dst a b =>
      intro wm om wm' om' rem' hev hwm
      rw [evalMemStmt_binOp_eq] at hev
      split_ifs at hev with hcost
      cases hv : evalMemBinOp w op (wm a) (wm b) with
        | none => rw [hv] at hev; cases hev
        | some v =>
          rw [hv] at hev
          simp only [Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl, rfl⟩
          refine ⟨Nat.sub_le _ _, fun k => ?_⟩
          by_cases hk : k = dst
          · subst hk; simp [evalMemBinOp_lt_pow hw op (hwm a) (hwm b) hv]
          · simp [Function.update_of_ne hk, hwm k]
    | loadInd dst addrSlot =>
      intro wm om wm' om' rem' hev hwm
      simp only [evalMemStmt] at hev
      split_ifs at hev
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      refine ⟨Nat.sub_le _ _, fun a => ?_⟩
      by_cases ha : a = dst
      · subst ha; simp [hwm _]
      · simp [Function.update_of_ne ha, hwm a]
    | storeInd addrSlot valSlot =>
      intro wm om wm' om' rem' hev hwm
      simp only [evalMemStmt] at hev
      split_ifs at hev
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      refine ⟨Nat.sub_le _ _, fun a => ?_⟩
      by_cases ha : a = wm addrSlot
      · subst ha; simp [hwm valSlot]
      · simp [Function.update_of_ne ha, hwm a]
    | loadDescr dst addrSlot =>
      intro wm om wm' om' rem' hev hwm
      simp only [evalMemStmt] at hev
      split_ifs at hev
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      refine ⟨Nat.sub_le _ _, fun a => ?_⟩
      by_cases ha : a = dst
      · subst ha; simp [ramWordMask, Nat.mod_lt _ (Nat.two_pow_pos w)]
      · simp [Function.update_of_ne ha, hwm a]
    | storeOut addrSlot valSlot =>
      intro wm om wm' om' rem' hev hwm
      simp only [evalMemStmt] at hev
      split_ifs at hev
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      exact ⟨Nat.sub_le _ _, hwm⟩
    | assertNZ condSlot =>
      intro wm om wm' om' rem' hev hwm
      simp only [evalMemStmt] at hev
      split_ifs at hev
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      exact ⟨Nat.sub_le _ _, hwm⟩
    | ifZero condSlot sThen sElse =>
      intro wm om wm' om' rem' hev hwm
      rw [evalMemStmt] at hev
      split_ifs at hev with h24 hc
      · have hsub := ihRem (rem - 18) (by omega) sThen wm om wm' om' rem' hev hwm
        exact ⟨by omega, hsub.2⟩
      · cases hE : evalMemStmt w R A u Dc sElse wm om (rem - 24) with
        | none => rw [hE] at hev; cases hev
        | some res =>
          obtain ⟨rwm, rom, rrem⟩ := res
          rw [hE] at hev
          simp only [Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl, rfl⟩
          have hsub := ihRem (rem - 24) (by omega) sElse wm om rwm rom rrem hE hwm
          exact ⟨by omega, hsub.2⟩
    | whileLt idxSlot boundSlot sBody =>
      intro wm om wm' om' rem' hev hwm
      rw [evalMemStmt] at hev
      split_ifs at hev with h36 hlt
      · cases hB : evalMemStmt w R A u Dc sBody wm om (rem - 36) with
        | none => rw [hB] at hev; cases hev
        | some res =>
          obtain ⟨rwm, rom, rrem⟩ := res
          rw [hB] at hev
          dsimp only at hev
          split_ifs at hev with hrem'
          have hsub1 := ihRem (rem - 36) (by omega) sBody wm om rwm rom rrem hB hwm
          have hsub2 := ihRem (rrem - 30) (by omega) (.whileLt idxSlot boundSlot sBody)
            rwm rom wm' om' rem' hev hsub1.2
          exact ⟨by omega, hsub2.2⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        exact ⟨Nat.sub_le _ _, hwm⟩
    | seq s₁ s₂ ih1 ih2 =>
      intro wm om wm' om' rem' hev hwm
      rw [evalMemStmt] at hev
      cases h1 : evalMemStmt w R A u Dc s₁ wm om rem with
      | none => rw [h1] at hev; cases hev
      | some res =>
        rw [h1] at hev
        obtain ⟨hle1, hwm1⟩ := ih1 wm om res.1 res.2.1 res.2.2 h1 hwm
        dsimp only at hev
        rw [dif_pos hle1] at hev
        rcases Nat.eq_or_lt_of_le hle1 with heq | hlt
        · rw [heq] at hev
          obtain ⟨hle2, hwm2⟩ := ih2 res.1 res.2.1 wm' om' rem' hev hwm1
          exact ⟨by omega, hwm2⟩
        · obtain ⟨hle2, hwm2⟩ := ihRem res.2.2 hlt s₂ res.1 res.2.1 wm' om' rem' hev hwm1
          exact ⟨by omega, hwm2⟩

private lemma evalMemStmt_rem_le (w R A u : ℕ) (Dc : ℕ → ℕ) :
    ∀ (rem : ℕ) (ms : MemStmt) (wm om wm' om' : ℕ → ℕ) (rem' : ℕ),
      evalMemStmt w R A u Dc ms wm om rem = some (wm', om', rem') →
      rem' ≤ rem := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ihRem =>
    intro ms
    induction ms with
    | nop =>
      intro wm om wm' om' rem' hev
      simp only [evalMemStmt, Option.some.injEq, Prod.mk.injEq] at hev
      omega
    | setConst _ _ | copy _ _ | loadInd _ _ | storeInd _ _ | loadDescr _ _ | storeOut _ _
        | assertNZ _ =>
      intro wm om wm' om' rem' hev
      simp only [evalMemStmt] at hev
      split_ifs at hev
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      omega
    | binOp op _ _ _ =>
      intro wm om wm' om' rem' hev
      rw [evalMemStmt_binOp_eq] at hev
      split_ifs at hev
      cases hv : evalMemBinOp w op (wm _) (wm _) <;> rw [hv] at hev <;> cases hev
      omega
    | ifZero condSlot sThen sElse =>
      intro wm om wm' om' rem' hev
      rw [evalMemStmt] at hev
      split_ifs at hev with h24 hc
      · have hsub := ihRem (rem - 18) (by omega) sThen wm om wm' om' rem' hev
        omega
      · cases hE : evalMemStmt w R A u Dc sElse wm om (rem - 24) with
        | none => rw [hE] at hev; cases hev
        | some res =>
          obtain ⟨rwm, rom, rrem⟩ := res
          rw [hE] at hev
          simp only [Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl, rfl⟩
          have hsub := ihRem (rem - 24) (by omega) sElse wm om rwm rom rrem hE
          omega
    | whileLt idxSlot boundSlot sBody =>
      intro wm om wm' om' rem' hev
      rw [evalMemStmt] at hev
      split_ifs at hev with h36 hlt
      · cases hB : evalMemStmt w R A u Dc sBody wm om (rem - 36) with
        | none => rw [hB] at hev; cases hev
        | some res =>
          obtain ⟨rwm, rom, rrem⟩ := res
          rw [hB] at hev
          dsimp only at hev
          split_ifs at hev
          have hsub2 := ihRem (rrem - 30) (by omega) (.whileLt idxSlot boundSlot sBody)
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
        rw [h1] at hev
        have hle1 := ih1 wm om res.1 res.2.1 res.2.2 h1
        dsimp only at hev
        rw [dif_pos hle1] at hev
        rcases Nat.eq_or_lt_of_le hle1 with heq | hlt
        · rw [heq] at hev; exact ih2 res.1 res.2.1 wm' om' rem' hev
        · exact le_trans (ihRem res.2.2 hlt s₂ res.1 res.2.1 wm' om' rem' hev) hlt.le

lemma evalMemStmt_fuel_mono (w R A u : ℕ) (Dc : ℕ → ℕ) :
    ∀ (r₁ : ℕ) (ms : MemStmt) (wm om wm' om' : ℕ → ℕ) (r₁' r₂ : ℕ),
      evalMemStmt w R A u Dc ms wm om r₁ = some (wm', om', r₁') →
      r₁ ≤ r₂ →
      evalMemStmt w R A u Dc ms wm om r₂ = some (wm', om', r₁' + (r₂ - r₁)) := by
  intro r₁
  induction r₁ using Nat.strong_induction_on with
  | _ r₁ ihRem =>
    intro ms
    induction ms with
    | nop =>
      intro wm om wm' om' r₁' r₂ hev hle
      simp only [evalMemStmt, Option.some.injEq, Prod.mk.injEq] at hev ⊢
      rcases hev with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, by omega⟩
    | setConst dst val =>
      intro wm om wm' om' r₁' r₂ hev hle
      simp only [evalMemStmt] at hev ⊢
      split_ifs at hev with h18
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      rw [if_neg (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨trivial, trivial, by omega⟩
    | copy dst src =>
      intro wm om wm' om' r₁' r₂ hev hle
      simp only [evalMemStmt] at hev ⊢
      split_ifs at hev with h24
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      rw [if_neg (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨trivial, trivial, by omega⟩
    | binOp op dst a b =>
      intro wm om wm' om' r₁' r₂ hev hle
      rw [evalMemStmt_binOp_eq] at hev ⊢
      split_ifs at hev with hc
      cases hv : evalMemBinOp w op (wm a) (wm b) with
      | none => rw [hv] at hev; cases hev
      | some v =>
        rw [hv] at hev
        simp only [Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        rw [if_neg (by omega)]
        dsimp only
        simp only [Option.some.injEq, Prod.mk.injEq]
        exact ⟨trivial, trivial, by omega⟩
    | loadInd dst addrSlot =>
      intro wm om wm' om' r₁' r₂ hev hle
      simp only [evalMemStmt] at hev ⊢
      split_ifs at hev with h30
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      rw [if_neg (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨trivial, trivial, by omega⟩
    | storeInd addrSlot valSlot =>
      intro wm om wm' om' r₁' r₂ hev hle
      simp only [evalMemStmt] at hev ⊢
      split_ifs at hev with h30
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      rw [if_neg (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨trivial, trivial, by omega⟩
    | loadDescr dst addrSlot =>
      intro wm om wm' om' r₁' r₂ hev hle
      simp only [evalMemStmt] at hev ⊢
      split_ifs at hev with h30
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      rw [if_neg (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨trivial, trivial, by omega⟩
    | storeOut addrSlot valSlot =>
      intro wm om wm' om' r₁' r₂ hev hle
      simp only [evalMemStmt] at hev ⊢
      split_ifs at hev with h30
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      rw [if_neg (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨trivial, trivial, by omega⟩
    | assertNZ condSlot =>
      intro wm om wm' om' r₁' r₂ hev hle
      simp only [evalMemStmt] at hev ⊢
      split_ifs at hev with h24
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      rw [if_neg (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨trivial, trivial, by omega⟩
    | ifZero condSlot sThen sElse =>
      intro wm om wm' om' r₁' r₂ hev hle
      rw [evalMemStmt] at hev
      rw [evalMemStmt]
      split_ifs at hev with h24 hc
      · rw [if_neg (by omega), if_pos hc]
        have hsub := ihRem (r₁ - 18) (by omega) sThen wm om wm' om' r₁' (r₂ - 18) hev (by omega)
        rwa [show r₂ - 18 - (r₁ - 18) = r₂ - r₁ by omega] at hsub
      · cases hE : evalMemStmt w R A u Dc sElse wm om (r₁ - 24) with
        | none => rw [hE] at hev; cases hev
        | some res =>
          obtain ⟨rwm, rom, rrem⟩ := res
          rw [hE] at hev
          simp only [Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl, rfl⟩
          rw [if_neg (by omega), if_neg hc]
          have hsub := ihRem (r₁ - 24) (by omega) sElse wm om rwm rom rrem (r₂ - 24)
            hE (by omega)
          rw [hsub]
          simp only [Option.some.injEq, Prod.mk.injEq]
          exact ⟨trivial, trivial, by omega⟩
    | whileLt idxSlot boundSlot sBody =>
      intro wm om wm' om' r₁' r₂ hev hle
      rw [evalMemStmt] at hev
      rw [evalMemStmt]
      split_ifs at hev with h36 hlt
      · cases hB : evalMemStmt w R A u Dc sBody wm om (r₁ - 36) with
        | none => rw [hB] at hev; cases hev
        | some res =>
          obtain ⟨rwm, rom, rrem⟩ := res
          rw [hB] at hev
          dsimp only at hev
          split_ifs at hev with hrem'
          rw [dif_neg (by omega), if_pos hlt]
          have hsub1 := ihRem (r₁ - 36) (by omega) sBody wm om rwm rom rrem (r₂ - 36)
            hB (by omega)
          rw [show r₂ - 36 - (r₁ - 36) = r₂ - r₁ by omega] at hsub1
          rw [hsub1]
          dsimp only
          rw [dif_neg (by omega)]
          have hsub2 := ihRem (rrem - 30) (by omega) (.whileLt idxSlot boundSlot sBody)
            rwm rom wm' om' r₁' (rrem + (r₂ - r₁) - 30) hev (by omega)
          rwa [show rrem + (r₂ - r₁) - 30 - (rrem - 30) = r₂ - r₁ by omega] at hsub2
      · simp only [Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        rw [dif_neg (by omega), if_neg hlt]
        simp only [Option.some.injEq, Prod.mk.injEq]
        exact ⟨trivial, trivial, by omega⟩
    | seq s₁ s₂ ih1 ih2 =>
      intro wm om wm' om' r₁' r₂ hev hle
      rw [evalMemStmt] at hev
      rw [evalMemStmt]
      cases h1 : evalMemStmt w R A u Dc s₁ wm om r₁ with
      | none => rw [h1] at hev; cases hev
      | some res =>
        rw [h1] at hev
        have hsub1 := ih1 wm om res.1 res.2.1 res.2.2 r₂ h1 hle
        rw [hsub1]
        have hle1 := evalMemStmt_rem_le w R A u Dc r₁ s₁ wm om res.1 res.2.1 res.2.2 h1
        dsimp only at hev ⊢
        rw [dif_pos hle1] at hev
        rw [dif_pos (by omega)]
        rcases Nat.eq_or_lt_of_le hle1 with heq | hlt
        · have hsub2 := ih2 res.1 res.2.1 wm' om' r₁' (res.2.2 + (r₂ - r₁))
            (by simpa [heq] using hev) (by omega)
          rwa [show res.2.2 + (r₂ - r₁) - r₁ = r₂ - r₁ by omega] at hsub2
        · have hsub2 := ihRem res.2.2 hlt s₂ res.1 res.2.1 wm' om' r₁' (res.2.2 + (r₂ - r₁))
            hev (by omega)
          rwa [show res.2.2 + (r₂ - r₁) - res.2.2 = r₂ - r₁ by omega] at hsub2

/-- Predicate bounding all static slot indices in a `MemStmt` below `B`. -/
def MemStmt.AllSlotsLt (B : ℕ) : MemStmt → Prop
  | .nop => True
  | .setConst dst _ => dst < B
  | .copy dst src => dst < B ∧ src < B
  | .binOp _ dst a b => dst < B ∧ a < B ∧ b < B
  | .loadInd dst addrSlot => dst < B ∧ addrSlot < B
  | .storeInd addrSlot valSlot => addrSlot < B ∧ valSlot < B
  | .loadDescr dst addrSlot => dst < B ∧ addrSlot < B
  | .storeOut addrSlot valSlot => addrSlot < B ∧ valSlot < B
  | .assertNZ condSlot => condSlot < B
  | .ifZero condSlot sThen sElse => condSlot < B ∧ sThen.AllSlotsLt B ∧ sElse.AllSlotsLt B
  | .whileLt idxSlot boundSlot sBody => idxSlot < B ∧ boundSlot < B ∧ sBody.AllSlotsLt B
  | .seq s₁ s₂ => s₁.AllSlotsLt B ∧ s₂.AllSlotsLt B

private lemma evalRStmt_rReadWorkConst (w R A u : ℕ) (Dc : ℕ → ℕ)
    (dst rAddr : Fin 16) (addr : ℕ)
    (_hdst : dst ≠ rZeroReg ∧ dst ≠ rTmpReg) (_hrA : rAddr ≠ rZeroReg ∧ rAddr ≠ rTmpReg)
    (_hne : dst ≠ rAddr) (haddr : addr < 2 ^ w)
    (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (_hz : m.regs rZeroReg = 0)
    (hwm : m.workMem addr < 2 ^ w) (hrem : 12 ≤ rem) (hpc : m.pc + 10 < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (rReadWorkConst dst addr rAddr) m r rem =
      some (.exited
        { regs := Function.update (Function.update m.regs rAddr addr) dst (m.workMem addr),
          pc := m.pc + 10, padded := false, halted := none,
          workMem := m.workMem, outMem := m.outMem }
        (r + 12) (rem - 12)) := by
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

private lemma evalRStmt_rWriteWorkConst (w R A u : ℕ) (Dc : ℕ → ℕ)
    (val rAddr : Fin 16) (addr : ℕ)
    (_hval_tmp : val ≠ rTmpReg) (_hrA : rAddr ≠ rZeroReg ∧ rAddr ≠ rTmpReg)
    (hne : val ≠ rAddr) (haddr : addr < 2 ^ w)
    (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (_hz : m.regs rZeroReg = 0)
    (hv : m.regs val < 2 ^ w) (hrem : 12 ≤ rem) (hpc : m.pc + 10 < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (rWriteWorkConst val addr rAddr) m r rem =
      some (.exited
        { regs := Function.update m.regs rAddr addr,
          pc := m.pc + 10, padded := false, halted := none,
          workMem := Function.update m.workMem addr (m.regs val), outMem := m.outMem }
        (r + 12) (rem - 12)) := by
  dsimp only [rWriteWorkConst, rSeqList, rImm, rStoreWork]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rAddr 0 0 addr m r rem hp hh (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, hp, hh, Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte,
    ramWordMask, Nat.mod_eq_of_lt haddr, show m.pc + 5 < 2 ^ w by omega]
  rw [evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    val rAddr 0 0 _ (r + 6) (rem - 6) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    Function.update_apply, hne, ramWordMask, Nat.mod_eq_of_lt haddr, Nat.mod_eq_of_lt hv,
    show m.pc + 5 + 5 < 2 ^ w by omega, show m.pc + 5 + 5 = m.pc + 10 by omega,
    show r + 6 + 6 = r + 12 by omega, show rem - 6 - 6 = rem - 12 by omega]

private lemma compileMemStmt_binOp_simple_ic (w : ℕ) (op : MemBinOp) (dst a b : ℕ)
    (hm : op ≠ .mul) (hd : op ≠ .div) (hmod : op ≠ .mod) :
    (compileMemStmt w (.binOp op dst a b)).instrCount = 7 := by
  cases op
  all_goals first
    | exact absurd rfl hm | exact absurd rfl hd | exact absurd rfl hmod | rfl

private lemma compileMemStmt_binOp_ic_of_simple (w : ℕ) (op : MemBinOp) (dst a b : ℕ) :
    (compileMemStmt w (.binOp op dst a b)).instrCount =
      match op with
      | .mul => (compileMemStmt w (.binOp .mul dst a b)).instrCount
      | .div => (compileMemStmt w (.binOp .div dst a b)).instrCount
      | .mod => (compileMemStmt w (.binOp .mod dst a b)).instrCount
      | _ => 7 := by
  cases op <;> rfl

/-- Soundness of compiling `MemStmt` to `RStmt` (`evalRStmt_compileMemStmt`):
whenever `evalMemStmt` returns `some (wm', om', remB)`, executing `compileMemStmt w ms` under
`evalRStmt ... (fun _ => false)` exits cleanly with `workMem = wm'`, `outMem = om'`, and
remaining fuel `rem' ≥ remB`. -/
theorem evalRStmt_compileMemStmt (w R A u : ℕ) (Dc : ℕ → ℕ) (hw : 2 ≤ w) :
    ∀ (rem : ℕ) (ms : MemStmt) (m : SeqMachine) (r : ℕ)
      (wm' om' : ℕ → ℕ) (remB : ℕ),
      ms.AllSlotsLt (2 ^ w) →
      (∀ a, m.workMem a < 2 ^ w) →
      m.padded = false → m.halted = none → m.regs rZeroReg = 0 →
      m.pc + 5 * (compileMemStmt w ms).instrCount < 2 ^ w →
      evalMemStmt w R A u Dc ms m.workMem m.outMem rem = some (wm', om', remB) →
      ∃ m' r' rem',
        evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w ms) m r rem =
          some (.exited m' r' rem') ∧
        m'.padded = false ∧ m'.halted = none ∧ m'.regs rZeroReg = 0 ∧
        m'.pc = m.pc + 5 * (compileMemStmt w ms).instrCount ∧
        m'.workMem = wm' ∧ m'.outMem = om' ∧
        remB ≤ rem' ∧ rem' ≤ rem ∧ r' = r + (rem - rem') := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ihRem =>
    intro ms
    induction ms with
    | nop =>
      intro m r wm' om' remB _ _ hp hh hz hpc hev
      simp only [evalMemStmt, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      exact ⟨m, r, rem, by simp [evalRStmt, compileMemStmt], hp, hh, hz,
        by simp [compileMemStmt, RStmt.instrCount], rfl, rfl, le_rfl, le_rfl, by omega⟩
    | setConst dst val =>
      intro m r wm' om' remB hlt _ hp hh hz hpc hev
      simp only [evalMemStmt] at hev
      split_ifs at hev with h18
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      dsimp only [compileMemStmt, rSeqList, rImm]
      rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
        0 0 0 val m r rem hp hh (by omega) (fun _ _ => rfl)]
      simp only [execSingleOp, hp, hh, Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte,
        show m.pc + 5 < 2 ^ w by
          simp [compileMemStmt, rSeqList, rImm, rWriteWorkConst, rStoreWork,
            RStmt.instrCount] at hpc
          omega]
      let m1 : SeqMachine :=
        { regs := Function.update m.regs 0 (ramWordMask w val), pc := m.pc + 5, padded := false,
          halted := none, workMem := m.workMem, outMem := m.outMem }
      have hz1 : m1.regs rZeroReg = 0 := by
        simp [m1, show rZeroReg ≠ 0 by decide, hz]
      have hv1 : m1.regs 0 < 2 ^ w := by
        simp [m1, ramWordMask, Nat.mod_lt _ (Nat.two_pow_pos w)]
      rw [evalRStmt_rWriteWorkConst w R A u Dc 0 8 dst (by decide) ⟨by decide, by decide⟩
        (by decide) hlt m1 (r + 6) (rem - 6) rfl rfl hz1 hv1 (by omega) (by
          dsimp only [m1]
          simp [compileMemStmt, rSeqList, rImm, rWriteWorkConst, rStoreWork,
            RStmt.instrCount] at hpc
          omega)]
      refine ⟨_, r + 6 + 12, rem - 6 - 12, rfl, rfl, rfl, ?_, ?_, rfl, rfl, by omega, by omega,
        by omega⟩
      · simp [show rZeroReg ≠ 8 by decide, hz1]
      · simp [m1, rSeqList, rImm, rWriteWorkConst, rStoreWork, RStmt.instrCount]
    | copy dst src =>
      intro m r wm' om' remB hlt hwm hp hh hz hpc hev
      simp only [evalMemStmt] at hev
      split_ifs at hev with h24
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      dsimp only [compileMemStmt, rSeqList]
      rw [evalRStmt_seq, evalRStmt_rReadWorkConst w R A u Dc 0 8 src ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ (by decide) hlt.2 m r rem hp hh hz (hwm src) (by omega)
        (by
          simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm, rLoadWork,
            rStoreWork, RStmt.instrCount] at hpc
          omega)]
      dsimp only
      let m1 : SeqMachine :=
        { regs := Function.update (Function.update m.regs 8 src) 0 (m.workMem src),
          pc := m.pc + 10, padded := false, halted := none,
          workMem := m.workMem, outMem := m.outMem }
      have hz1 : m1.regs rZeroReg = 0 := by
        simp [m1, show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz]
      have hv1 : m1.regs 0 < 2 ^ w := by simp [m1, hwm src]
      rw [evalRStmt_rWriteWorkConst w R A u Dc 0 8 dst (by decide) ⟨by decide, by decide⟩
        (by decide) hlt.1 m1 (r + 12) (rem - 12) rfl rfl hz1 hv1 (by omega) (by
          dsimp only [m1]
          simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm, rLoadWork,
            rStoreWork, RStmt.instrCount] at hpc
          omega)]
      refine ⟨_, r + 12 + 12, rem - 12 - 12, rfl, rfl, rfl, ?_, ?_, rfl, rfl, by omega, by omega,
        by omega⟩
      · simp [show rZeroReg ≠ 8 by decide, hz1]
      · simp [m1, rSeqList, rReadWorkConst, rWriteWorkConst, rImm, rLoadWork,
          rStoreWork, RStmt.instrCount]
    | binOp op dst a b =>
      intro m r wm' om' remB hlt hwm hp hh hz hpc hev
      rw [evalMemStmt_binOp_eq] at hev
      split_ifs at hev with hcost
      cases hv : evalMemBinOp w op (m.workMem a) (m.workMem b) with
        | none => rw [hv] at hev; cases hev
        | some v =>
          rw [hv] at hev
          simp only [Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl, rfl⟩
          have hv_lt : v < 2 ^ w := evalMemBinOp_lt_pow (by omega) op (hwm a) (hwm b) hv
          have hrem42 : 42 ≤ rem := by cases op <;> simp only at hcost <;> omega
          cases op with
          | mul =>
            have hrem_m : 66 * w + 72 ≤ rem := by dsimp only at hcost; omega
            simp only [evalMemBinOp] at hv
            split_ifs at hv with hmul
            cases hv
            dsimp only [compileMemStmt, rSeqList]
            rw [evalRStmt_seq, evalRStmt_rReadWorkConst w R A u Dc 1 8 a ⟨by decide, by decide⟩
              ⟨by decide, by decide⟩ (by decide) hlt.2.1 m r rem hp hh hz (hwm a) (by omega)
              (by
                simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm,
                  rLoadWork, rStoreWork, RStmt.instrCount] at hpc
                omega)]
            dsimp only
            have hz1 : Function.update (Function.update m.regs 8 a) 1 (m.workMem a) rZeroReg = 0 :=
              by simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 1 by decide, hz]
            let m1 : SeqMachine :=
              { regs := Function.update (Function.update m.regs 8 a) 1 (m.workMem a),
                pc := m.pc + 10, padded := false, halted := none,
                workMem := m.workMem, outMem := m.outMem }
            have hm1_ev := evalRStmt_rReadWorkConst w R A u Dc 2 8 b ⟨by decide, by decide⟩
              ⟨by decide, by decide⟩ (by decide) hlt.2.2 m1 (r + 12) (rem - 12) rfl rfl hz1
              (hwm b) (by omega)
              (by
                dsimp only [m1]
                simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm,
                  rLoadWork, rStoreWork, RStmt.instrCount] at hpc
                omega)
            dsimp only [m1] at hm1_ev
            rw [evalRStmt_seq, hm1_ev]
            dsimp only
            let m2 : SeqMachine :=
              { regs := Function.update (Function.update (Function.update (Function.update m.regs
                  8 a) 1 (m.workMem a)) 8 b) 2 (m.workMem b),
                pc := m.pc + 10 + 10, padded := false, halted := none,
                workMem := m.workMem, outMem := m.outMem }
            have hm2_z : m2.regs rZeroReg = 0 := by
              simpa [m2, show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 2 by decide] using hz1
            have hm2_a : m2.regs 1 = m.workMem a := by simp [m2]
            have hm2_b : m2.regs 2 = m.workMem b := by simp [m2]
            have hpc_mul :
                m2.pc + 5 * (rMulConstBits 0 1 2 3 4 5 6 (w - 1)).instrCount < 2 ^ w := by
              dsimp only [m2]
              simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm,
                rLoadWork, rStoreWork, RStmt.instrCount] at hpc
              omega
            obtain ⟨m3, r3, rem3, hev3, hp3, hh3, hz3, hpc3, hdst3, _, _, hwm3, hom3, hrem3,
                hr3, _⟩ :=
              evalRStmt_rMulConstBits w R A u Dc 0 1 2 3 4 5 6 (w - 1) ⟨by decide, by decide⟩
                ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
                ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by omega) m2 (r + 24) (rem - 24) rfl rfl hm2_z
                (by rw [hm2_b]; exact hmul.2) (by rw [hm2_a, hm2_b]; exact hmul.1)
                (by dsimp only at hcost; omega) hpc_mul
            have hrem3_le : rem3 ≤ rem - 24 :=
              (evalRStmt_progress w R A u Dc (fun _ => false) (rem - 24) _ m2 m3 (r + 24) r3
                rem3 hev3).1
            rw [show r + 12 + 12 = r + 24 by omega, show rem - 12 - 12 = rem - 24 by omega]
            rw [evalRStmt_seq, hev3]
            dsimp only
            have hpc_wr : m3.pc + 10 < 2 ^ w := by
              rw [hpc3]; dsimp only [m2]
              simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm,
                rLoadWork, rStoreWork, RStmt.instrCount] at hpc
              omega
            rw [evalRStmt_rWriteWorkConst w R A u Dc 0 8 dst (by decide) ⟨by decide, by decide⟩
              (by decide) hlt.1 m3 r3 rem3 hp3 hh3 hz3
              (by rw [hdst3, hm2_a, hm2_b]; exact hmul.1) (by omega) hpc_wr]
            refine ⟨_, r3 + 12, rem3 - 12, rfl, rfl, rfl, ?_, ?_, ?_, hom3, by omega, by omega,
              by omega⟩
            · simp [show rZeroReg ≠ 8 by decide, hz3]
            · rw [hpc3]; dsimp only [m2]
              simp [rSeqList, rReadWorkConst, rWriteWorkConst, rImm,
                rLoadWork, rStoreWork, RStmt.instrCount]
              omega
            · rw [hwm3, hdst3, hm2_a, hm2_b]
          | div =>
            have hrem_d : 96 * w + 78 ≤ rem := by dsimp only at hcost; omega
            simp only [evalMemBinOp] at hv
            split_ifs at hv with hdiv
            cases hv
            dsimp only [compileMemStmt, rSeqList]
            rw [evalRStmt_seq, evalRStmt_rReadWorkConst w R A u Dc 2 8 a ⟨by decide, by decide⟩
              ⟨by decide, by decide⟩ (by decide) hlt.2.1 m r rem hp hh hz (hwm a) (by omega)
              (by
                simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm,
                  rLoadWork, rStoreWork, RStmt.instrCount] at hpc
                omega)]
            dsimp only
            have hz1 : Function.update (Function.update m.regs 8 a) 2 (m.workMem a) rZeroReg = 0 :=
              by simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 2 by decide, hz]
            let m1 : SeqMachine :=
              { regs := Function.update (Function.update m.regs 8 a) 2 (m.workMem a),
                pc := m.pc + 10, padded := false, halted := none,
                workMem := m.workMem, outMem := m.outMem }
            have hm1_ev := evalRStmt_rReadWorkConst w R A u Dc 3 8 b ⟨by decide, by decide⟩
              ⟨by decide, by decide⟩ (by decide) hlt.2.2 m1 (r + 12) (rem - 12) rfl rfl hz1
              (hwm b) (by omega)
              (by
                dsimp only [m1]
                simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm,
                  rLoadWork, rStoreWork, RStmt.instrCount] at hpc
                omega)
            dsimp only [m1] at hm1_ev
            rw [evalRStmt_seq, hm1_ev]
            dsimp only
            let m2 : SeqMachine :=
              { regs := Function.update (Function.update (Function.update (Function.update m.regs
                  8 a) 2 (m.workMem a)) 8 b) 3 (m.workMem b),
                pc := m.pc + 10 + 10, padded := false, halted := none,
                workMem := m.workMem, outMem := m.outMem }
            have hm2_z : m2.regs rZeroReg = 0 := by
              simpa [m2, show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 3 by decide] using hz1
            have hm2_a : m2.regs 2 = m.workMem a := by simp [m2]
            have hm2_b : m2.regs 3 = m.workMem b := by simp [m2]
            have hpc_div :
                m2.pc + 5 * (rDivModConstBits 0 1 2 3 4 5 6 7 8 (w - 1)).instrCount < 2 ^ w := by
              dsimp only [m2]
              simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm,
                rLoadWork, rStoreWork, RStmt.instrCount] at hpc
              omega
            obtain ⟨m3, r3, rem3, hev3, hp3, hh3, hz3, hpc3, hq3, _, _, _, hwm3, hom3, hrem3,
                hr3, _⟩ :=
              evalRStmt_rDivModConstBits w R A u Dc 0 1 2 3 4 5 6 7 8 (w - 1)
                ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
                ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
                ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide)
                (by omega) m2 (r + 24) (rem - 24) rfl rfl hm2_z
                (by rw [hm2_a]; exact hdiv.1) (by rw [hm2_b]; exact hdiv.2.1)
                (by rw [hm2_b]; exact hdiv.2.2) (by dsimp only at hcost; omega) hpc_div
            have hrem3_le : rem3 ≤ rem - 24 :=
              (evalRStmt_progress w R A u Dc (fun _ => false) (rem - 24) _ m2 m3 (r + 24) r3
                rem3 hev3).1
            rw [show r + 12 + 12 = r + 24 by omega, show rem - 12 - 12 = rem - 24 by omega]
            rw [evalRStmt_seq, hev3]
            dsimp only
            have hpc_wr : m3.pc + 10 < 2 ^ w := by
              rw [hpc3]; dsimp only [m2]
              simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm,
                rLoadWork, rStoreWork, RStmt.instrCount] at hpc
              omega
            rw [evalRStmt_rWriteWorkConst w R A u Dc 0 8 dst (by decide) ⟨by decide, by decide⟩
              (by decide) hlt.1 m3 r3 rem3 hp3 hh3 hz3
              (by rw [hq3, hm2_a, hm2_b]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (hwm a))
              (by omega) hpc_wr]
            refine ⟨_, r3 + 12, rem3 - 12, rfl, rfl, rfl, ?_, ?_, ?_, hom3, by omega, by omega,
              by omega⟩
            · simp [show rZeroReg ≠ 8 by decide, hz3]
            · rw [hpc3]; dsimp only [m2]
              simp [rSeqList, rReadWorkConst, rWriteWorkConst, rImm,
                rLoadWork, rStoreWork, RStmt.instrCount]
              omega
            · rw [hwm3, hq3, hm2_a, hm2_b]
          | mod =>
            have hrem_d : 96 * w + 78 ≤ rem := by dsimp only at hcost; omega
            simp only [evalMemBinOp] at hv
            split_ifs at hv with hmod
            cases hv
            dsimp only [compileMemStmt, rSeqList]
            rw [evalRStmt_seq, evalRStmt_rReadWorkConst w R A u Dc 2 8 a ⟨by decide, by decide⟩
              ⟨by decide, by decide⟩ (by decide) hlt.2.1 m r rem hp hh hz (hwm a) (by omega)
              (by
                simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm,
                  rLoadWork, rStoreWork, RStmt.instrCount] at hpc
                omega)]
            dsimp only
            have hz1 : Function.update (Function.update m.regs 8 a) 2 (m.workMem a) rZeroReg = 0 :=
              by simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 2 by decide, hz]
            let m1 : SeqMachine :=
              { regs := Function.update (Function.update m.regs 8 a) 2 (m.workMem a),
                pc := m.pc + 10, padded := false, halted := none,
                workMem := m.workMem, outMem := m.outMem }
            have hm1_ev := evalRStmt_rReadWorkConst w R A u Dc 3 8 b ⟨by decide, by decide⟩
              ⟨by decide, by decide⟩ (by decide) hlt.2.2 m1 (r + 12) (rem - 12) rfl rfl hz1
              (hwm b) (by omega)
              (by
                dsimp only [m1]
                simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm,
                  rLoadWork, rStoreWork, RStmt.instrCount] at hpc
                omega)
            dsimp only [m1] at hm1_ev
            rw [evalRStmt_seq, hm1_ev]
            dsimp only
            let m2 : SeqMachine :=
              { regs := Function.update (Function.update (Function.update (Function.update m.regs
                  8 a) 2 (m.workMem a)) 8 b) 3 (m.workMem b),
                pc := m.pc + 10 + 10, padded := false, halted := none,
                workMem := m.workMem, outMem := m.outMem }
            have hm2_z : m2.regs rZeroReg = 0 := by
              simpa [m2, show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 3 by decide] using hz1
            have hm2_a : m2.regs 2 = m.workMem a := by simp [m2]
            have hm2_b : m2.regs 3 = m.workMem b := by simp [m2]
            have hpc_div :
                m2.pc + 5 * (rDivModConstBits 0 1 2 3 4 5 6 7 8 (w - 1)).instrCount < 2 ^ w := by
              dsimp only [m2]
              simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm,
                rLoadWork, rStoreWork, RStmt.instrCount] at hpc
              omega
            obtain ⟨m3, r3, rem3, hev3, hp3, hh3, hz3, hpc3, _, hrem_v3, _, _, hwm3, hom3, hrem3,
                hr3, _⟩ :=
              evalRStmt_rDivModConstBits w R A u Dc 0 1 2 3 4 5 6 7 8 (w - 1)
                ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
                ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
                ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide)
                (by omega) m2 (r + 24) (rem - 24) rfl rfl hm2_z
                (by rw [hm2_a]; exact hmod.1) (by rw [hm2_b]; exact hmod.2.1)
                (by rw [hm2_b]; exact hmod.2.2) (by dsimp only at hcost; omega) hpc_div
            have hrem3_le : rem3 ≤ rem - 24 :=
              (evalRStmt_progress w R A u Dc (fun _ => false) (rem - 24) _ m2 m3 (r + 24) r3
                rem3 hev3).1
            rw [show r + 12 + 12 = r + 24 by omega, show rem - 12 - 12 = rem - 24 by omega]
            rw [evalRStmt_seq, hev3]
            dsimp only
            have hpc_wr : m3.pc + 10 < 2 ^ w := by
              rw [hpc3]; dsimp only [m2]
              simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm,
                rLoadWork, rStoreWork, RStmt.instrCount] at hpc
              omega
            rw [evalRStmt_rWriteWorkConst w R A u Dc 1 8 dst (by decide) ⟨by decide, by decide⟩
              (by decide) hlt.1 m3 r3 rem3 hp3 hh3 hz3
              (by rw [hrem_v3, hm2_a, hm2_b]
                  exact lt_of_lt_of_le (Nat.mod_lt _ hmod.2.1) (by omega))
              (by omega) hpc_wr]
            refine ⟨_, r3 + 12, rem3 - 12, rfl, rfl, rfl, ?_, ?_, ?_, hom3, by omega, by omega,
              by omega⟩
            · simp [show rZeroReg ≠ 8 by decide, hz3]
            · rw [hpc3]; dsimp only [m2]
              simp [rSeqList, rReadWorkConst, rWriteWorkConst, rImm,
                rLoadWork, rStoreWork, RStmt.instrCount]
              omega
            · rw [hwm3, hrem_v3, hm2_a, hm2_b]
          | add | sub | band | bxor | shl | shr | ult =>
            have hpc_35 : m.pc + 35 < 2 ^ w := by
              rw [compileMemStmt_binOp_ic_of_simple] at hpc
              dsimp only at hpc
              omega
            dsimp only [compileMemStmt, rSeqList]
            rw [evalRStmt_seq, evalRStmt_rReadWorkConst w R A u Dc 1 8 a ⟨by decide, by decide⟩
              ⟨by decide, by decide⟩ (by decide) hlt.2.1 m r rem hp hh hz (hwm a) (by omega)
              (by omega)]
            dsimp only
            have hz1 : Function.update (Function.update m.regs 8 a) 1 (m.workMem a) rZeroReg = 0 :=
              by simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 1 by decide, hz]
            let m1 : SeqMachine :=
              { regs := Function.update (Function.update m.regs 8 a) 1 (m.workMem a),
                pc := m.pc + 10, padded := false, halted := none,
                workMem := m.workMem, outMem := m.outMem }
            have hm1_ev := evalRStmt_rReadWorkConst w R A u Dc 2 8 b ⟨by decide, by decide⟩
              ⟨by decide, by decide⟩ (by decide) hlt.2.2 m1 (r + 12) (rem - 12) rfl rfl hz1
              (hwm b) (by omega) (by dsimp only [m1]; omega)
            dsimp only [m1] at hm1_ev
            rw [evalRStmt_seq, hm1_ev]
            dsimp only
            have hz2 : Function.update (Function.update (Function.update (Function.update m.regs
                8 a) 1 (m.workMem a)) 8 b) 2 (m.workMem b) rZeroReg = 0 := by
              simpa [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 2 by decide] using hz1
            rw [show r + 12 + 12 = r + 24 by omega, show rem - 12 - 12 = rem - 24 by omega]
            dsimp only [rAdd, rSub, rBand, rBxor, rShl, rShr, rUlt]
            first
              | rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc (fun _ => false) (op := .add)
                  ⟨by decide, by decide, by decide, by decide⟩ 0 1 2 0 _ (r + 24) (rem - 24)
                  rfl rfl (by omega) (fun _ _ => rfl)]
              | rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc (fun _ => false) (op := .sub)
                  ⟨by decide, by decide, by decide, by decide⟩ 0 1 2 0 _ (r + 24) (rem - 24)
                  rfl rfl (by omega) (fun _ _ => rfl)]
              | rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc (fun _ => false) (op := .band)
                  ⟨by decide, by decide, by decide, by decide⟩ 0 1 2 0 _ (r + 24) (rem - 24)
                  rfl rfl (by omega) (fun _ _ => rfl)]
              | rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc (fun _ => false) (op := .bxor)
                  ⟨by decide, by decide, by decide, by decide⟩ 0 1 2 0 _ (r + 24) (rem - 24)
                  rfl rfl (by omega) (fun _ _ => rfl)]
              | rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc (fun _ => false) (op := .shl)
                  ⟨by decide, by decide, by decide, by decide⟩ 0 1 2 0 _ (r + 24) (rem - 24)
                  rfl rfl (by omega) (fun _ _ => rfl)]
              | rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc (fun _ => false) (op := .shr)
                  ⟨by decide, by decide, by decide, by decide⟩ 0 1 2 0 _ (r + 24) (rem - 24)
                  rfl rfl (by omega) (fun _ _ => rfl)]
              | rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc (fun _ => false) (op := .ult)
                  ⟨by decide, by decide, by decide, by decide⟩ 0 1 2 0 _ (r + 24) (rem - 24)
                  rfl rfl (by omega) (fun _ _ => rfl)]
            all_goals
              have hpc_op : m.pc + 20 + 5 < 2 ^ w := by omega
              have hm2_1 : Function.update (Function.update (Function.update (Function.update m.regs
                  8 a) 1 (m.workMem a)) 8 b) 2 (m.workMem b) 1 = m.workMem a := by simp
              simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
                Function.update_self, hm2_1, hpc_op,
                show r + 24 + 6 = r + 30 by omega, show rem - 24 - 6 = rem - 30 by omega]
              simp only [evalMemBinOp, Option.some.injEq] at hv
              subst hv
            all_goals
              rw [evalRStmt_rWriteWorkConst w R A u Dc 0 8 dst (by decide) ⟨by decide, by decide⟩
                (by decide) hlt.1 _ (r + 30) (rem - 30) rfl rfl
                (by simp [show rZeroReg ≠ 0 by decide, hz2])
                (by simpa using hv_lt) (by omega) (by omega)]
              refine ⟨_, r + 30 + 12, rem - 30 - 12, rfl, rfl, rfl, ?_, ?_, rfl, rfl,
                by omega, by omega, by omega⟩
              · simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz2]
              · simp [rReadWorkConst, rWriteWorkConst, rSeqList, rImm, rLoadWork, rStoreWork,
                  RStmt.instrCount]
    | loadInd dst addrSlot =>
      intro m r wm' om' remB hlt hwm hp hh hz hpc hev
      simp only [evalMemStmt] at hev; split_ifs at hev
      simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
      dsimp only [compileMemStmt, rSeqList, rLoadWork]
      rw [evalRStmt_seq, evalRStmt_rReadWorkConst w R A u Dc 0 8 addrSlot ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ (by decide) hlt.2 m r rem hp hh hz (hwm addrSlot) (by omega)
        (by
          simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm, rLoadWork,
            rStoreWork, RStmt.instrCount] at hpc
          omega)]
      dsimp only
      have hz1 : Function.update (Function.update m.regs 8 addrSlot) 0 (m.workMem addrSlot)
          rZeroReg = 0 := by
        simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz]
      rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc (fun _ => false)
        ⟨by decide, by decide, by decide, by decide⟩ 1 0 0 0 _ (r + 12) (rem - 12) rfl rfl
        (by omega) (fun _ _ => rfl)]
      simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
        Function.update_apply, ramWordMask, Nat.mod_eq_of_lt (hwm addrSlot),
        Nat.mod_eq_of_lt (hwm (m.workMem addrSlot)),
        show m.pc + 10 + 5 < 2 ^ w by
          simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm, rLoadWork,
            rStoreWork, RStmt.instrCount] at hpc
          omega]
      rw [show r + 12 + 6 = r + 18 by omega, show rem - 12 - 6 = rem - 18 by omega]
      rw [evalRStmt_rWriteWorkConst w R A u Dc 1 8 dst (by decide) ⟨by decide, by decide⟩
        (by decide) hlt.1
        { regs := Function.update (Function.update (Function.update m.regs 8 addrSlot)
            0 (m.workMem addrSlot)) 1 (m.workMem (m.workMem addrSlot)),
          pc := m.pc + 10 + 5, padded := false, halted := none,
          workMem := m.workMem, outMem := m.outMem }
        (r + 18) (rem - 18) rfl rfl (by simp [show rZeroReg ≠ 1 by decide, hz1]) (hwm _)
        (by omega)
        (by
          simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm, rLoadWork,
            rStoreWork, RStmt.instrCount] at hpc
          omega)]
      refine ⟨_, r + 18 + 12, rem - 18 - 12, rfl, rfl, rfl, ?_, ?_, ?_, rfl, by omega, by omega,
        by omega⟩
      · simp [show rZeroReg ≠ 1 by decide, show rZeroReg ≠ 8 by decide,
          show rZeroReg ≠ 0 by decide, hz]
      · simp [rSeqList, rReadWorkConst, rWriteWorkConst, rImm, rLoadWork, rStoreWork,
          RStmt.instrCount]
      · simp
    | storeInd addrSlot valSlot =>
      intro m r wm' om' remB hlt hwm hp hh hz hpc hev
      simp only [evalMemStmt] at hev; split_ifs at hev
      simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
      dsimp only [compileMemStmt, rSeqList]
      rw [evalRStmt_seq, evalRStmt_rReadWorkConst w R A u Dc 0 8 addrSlot ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ (by decide) hlt.1 m r rem hp hh hz (hwm addrSlot) (by omega)
        (by
          simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, rStoreWork,
            RStmt.instrCount] at hpc
          omega)]
      dsimp only
      have hz1 : Function.update (Function.update m.regs 8 addrSlot) 0 (m.workMem addrSlot)
          rZeroReg = 0 := by
        simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz]
      rw [evalRStmt_seq, evalRStmt_rReadWorkConst w R A u Dc 1 8 valSlot ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ (by decide) hlt.2
        { regs := Function.update (Function.update m.regs 8 addrSlot) 0 (m.workMem addrSlot),
          pc := m.pc + 10, padded := false, halted := none,
          workMem := m.workMem, outMem := m.outMem }
        (r + 12) (rem - 12) rfl rfl hz1 (hwm valSlot) (by omega)
        (by
          dsimp only
          simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, rStoreWork,
            RStmt.instrCount] at hpc
          omega)]
      dsimp only [rStoreWork]
      rw [show r + 12 + 12 = r + 24 by omega, show rem - 12 - 12 = rem - 24 by omega]
      rw [evalRStmt_nonctrl w R A u Dc (fun _ => false) ⟨by decide, by decide, by decide, by decide⟩
        1 0 0 0 _ (r + 24) (rem - 24) rfl rfl (by omega) (fun _ _ => rfl)]
      simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
        Function.update_of_ne (by decide : (0 : Fin 16) ≠ 1),
        Function.update_of_ne (by decide : (0 : Fin 16) ≠ 8),
        Function.update_self, ramWordMask, Nat.mod_eq_of_lt (hwm addrSlot),
        Nat.mod_eq_of_lt (hwm valSlot),
        show m.pc + 20 + 5 < 2 ^ w by
          simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, rStoreWork,
            RStmt.instrCount] at hpc
          omega]
      refine ⟨_, r + 12 + 12 + 6, rem - 12 - 12 - 6, rfl, rfl, rfl, ?_, ?_, rfl, rfl, by omega,
        by omega, by omega⟩
      · simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 1 by decide, hz1]
      · simp [rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount]
    | loadDescr dst addrSlot =>
      intro m r wm' om' remB hlt hwm hp hh hz hpc hev
      simp only [evalMemStmt] at hev; split_ifs at hev with hbad
      simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
      have haddr_RA : m.workMem addrSlot < R * A := by omega
      dsimp only [compileMemStmt, rSeqList, rLoadDescr]
      rw [evalRStmt_seq, evalRStmt_rReadWorkConst w R A u Dc 0 8 addrSlot ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ (by decide) hlt.2 m r rem hp hh hz (hwm addrSlot) (by omega)
        (by
          simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm, rLoadWork,
            rLoadDescr, rStoreWork, RStmt.instrCount] at hpc
          omega)]
      dsimp only
      have hz1 : Function.update (Function.update m.regs 8 addrSlot) 0 (m.workMem addrSlot)
          rZeroReg = 0 := by
        simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz]
      rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc (fun _ => false)
        ⟨by decide, by decide, by decide, by decide⟩ 1 0 0 0 _ (r + 12) (rem - 12) rfl rfl
        (by omega) (fun _ _ => rfl)]
      simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, true_and,
        ↓reduceIte, Function.update_apply, haddr_RA,
        show m.pc + 10 + 5 < 2 ^ w by
          simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm, rLoadWork,
            rLoadDescr, rStoreWork, RStmt.instrCount] at hpc
          omega]
      rw [show r + 12 + 6 = r + 18 by omega, show rem - 12 - 6 = rem - 18 by omega]
      rw [evalRStmt_rWriteWorkConst w R A u Dc 1 8 dst (by decide) ⟨by decide, by decide⟩
        (by decide) hlt.1
        { regs := Function.update (Function.update (Function.update m.regs 8 addrSlot)
            0 (m.workMem addrSlot)) 1 (ramWordMask w (Dc (m.workMem addrSlot))),
          pc := m.pc + 10 + 5, padded := false, halted := none,
          workMem := m.workMem, outMem := m.outMem }
        (r + 18) (rem - 18) rfl rfl (by simp [show rZeroReg ≠ 1 by decide, hz1])
        (by simp [ramWordMask, Nat.mod_lt _ (Nat.two_pow_pos w)]) (by omega)
        (by
          simp [compileMemStmt, rSeqList, rReadWorkConst, rWriteWorkConst, rImm, rLoadWork,
            rLoadDescr, rStoreWork, RStmt.instrCount] at hpc
          omega)]
      refine ⟨_, r + 18 + 12, rem - 18 - 12, rfl, rfl, rfl, ?_, ?_, ?_, rfl, by omega, by omega,
        by omega⟩
      · simp [show rZeroReg ≠ 1 by decide, show rZeroReg ≠ 8 by decide, hz1]
      · simp [rSeqList, rReadWorkConst, rWriteWorkConst, rImm, rLoadWork, rStoreWork,
          RStmt.instrCount]
      · simp
    | storeOut addrSlot valSlot =>
      intro m r wm' om' remB hlt hwm hp hh hz hpc hev
      simp only [evalMemStmt] at hev; split_ifs at hev with hbad
      simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
      have ha_ok : m.workMem addrSlot < R * u / 16 := by omega
      have hv_ok : m.workMem valSlot < 2 := by omega
      dsimp only [compileMemStmt, rSeqList]
      rw [evalRStmt_seq, evalRStmt_rReadWorkConst w R A u Dc 0 8 addrSlot ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ (by decide) hlt.1 m r rem hp hh hz (hwm addrSlot) (by omega)
        (by
          simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, rStoreOut,
            RStmt.instrCount] at hpc
          omega)]
      dsimp only
      have hz1 : Function.update (Function.update m.regs 8 addrSlot) 0 (m.workMem addrSlot)
          rZeroReg = 0 := by
        simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz]
      rw [evalRStmt_seq, evalRStmt_rReadWorkConst w R A u Dc 1 8 valSlot ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ (by decide) hlt.2
        { regs := Function.update (Function.update m.regs 8 addrSlot) 0 (m.workMem addrSlot),
          pc := m.pc + 10, padded := false, halted := none,
          workMem := m.workMem, outMem := m.outMem }
        (r + 12) (rem - 12) rfl rfl hz1 (hwm valSlot) (by omega)
        (by
          dsimp only
          simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, rStoreOut,
            RStmt.instrCount] at hpc
          omega)]
      dsimp only [rStoreOut]
      rw [show r + 12 + 12 = r + 24 by omega, show rem - 12 - 12 = rem - 24 by omega]
      rw [evalRStmt_nonctrl w R A u Dc (fun _ => false) ⟨by decide, by decide, by decide, by decide⟩
        1 0 0 0 _ (r + 24) (rem - 24) rfl rfl (by omega) (fun _ _ => rfl)]
      simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
        Function.update_of_ne (by decide : (0 : Fin 16) ≠ 1),
        Function.update_of_ne (by decide : (0 : Fin 16) ≠ 8),
        Function.update_self, ha_ok, hv_ok, and_self,
        show m.pc + 20 + 5 < 2 ^ w by
          simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, rStoreOut,
            RStmt.instrCount] at hpc
          omega]
      refine ⟨_, r + 12 + 12 + 6, rem - 12 - 12 - 6, rfl, rfl, rfl, ?_, ?_, rfl, rfl, by omega,
        by omega, by omega⟩
      · simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 1 by decide, hz1]
      · simp [rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount]
    | assertNZ condSlot =>
      intro m r wm' om' remB hlt hwm hp hh hz hpc hev
      simp only [evalMemStmt] at hev; split_ifs at hev with hbad
      simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
      have hnz : m.workMem condSlot ≠ 0 := by omega
      dsimp only [compileMemStmt, rSeqList]
      rw [evalRStmt_seq, evalRStmt_rReadWorkConst w R A u Dc 0 8 condSlot ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ (by decide) hlt m r rem hp hh hz (hwm condSlot) (by omega)
        (by
          simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, rAssertNonZero, rReject,
            RStmt.instrCount] at hpc
          omega)]
      dsimp only
      have hz1 : Function.update (Function.update m.regs 8 condSlot) 0 (m.workMem condSlot)
          rZeroReg = 0 := by
        simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz]
      rw [evalRStmt_rAssertNonZero w R A u Dc (fun _ => false) 0
        { regs := Function.update (Function.update m.regs 8 condSlot) 0 (m.workMem condSlot),
          pc := m.pc + 10, padded := false, halted := none,
          workMem := m.workMem, outMem := m.outMem }
        (r + 12) (rem - 12) rfl rfl hz1
        (by omega)
        (by
          dsimp only
          simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, rAssertNonZero, rReject,
            RStmt.instrCount] at hpc ⊢
          omega)
        (fun _ _ => rfl)]
      simp only [Function.update_apply, hnz, ne_eq, not_false_eq_true, ↓reduceIte]
      refine ⟨_, r + 12 + 12, rem - 12 - 12, rfl, rfl, rfl, ?_, ?_, rfl, rfl, by omega, by omega,
        by omega⟩
      · simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz]
      · simp [rSeqList, rReadWorkConst, rImm, rLoadWork, rAssertNonZero, rReject, RStmt.instrCount]
    | ifZero condSlot sThen sElse =>
      intro m r wm' om' remB hlt hwm hp hh hz hpc hev
      rw [evalMemStmt] at hev
      split_ifs at hev with h24 hc
      · dsimp only [compileMemStmt, rSeqList]
        rw [evalRStmt_seq, evalRStmt_rReadWorkConst w R A u Dc 0 8 condSlot ⟨by decide, by decide⟩
          ⟨by decide, by decide⟩ (by decide) hlt.1 m r rem hp hh hz (hwm condSlot) (by omega)
          (by
            simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount]
              at hpc
            omega)]
        dsimp only
        have hz1 : Function.update (Function.update m.regs 8 condSlot) 0 (m.workMem condSlot)
            rZeroReg = 0 := by
          simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz]
        have hpc_if : m.pc + 10 + 5 * (RStmt.ifZero 0 (compileMemStmt w sThen)
            (compileMemStmt w sElse)).instrCount < 2 ^ w := by
          simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount]
            at hpc ⊢
          omega
        rw [evalRStmt_ifZero_true_allFalse w R A u Dc 0 (compileMemStmt w sThen)
          (compileMemStmt w sElse)
          { regs := Function.update (Function.update m.regs 8 condSlot) 0 (m.workMem condSlot),
            pc := m.pc + 10, padded := false, halted := none,
            workMem := m.workMem, outMem := m.outMem }
          (r + 12) (rem - 12) rfl rfl (by omega) hpc_if (by simp [hc])]
        have hlt18 : rem - 18 < rem := by omega
        have hpc_T : m.pc + 10 + 5 + 5 * (compileMemStmt w sElse).instrCount + 5 +
            5 * (compileMemStmt w sThen).instrCount < 2 ^ w := by
          simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount] at hpc
          omega
        obtain ⟨m', r', rem', hevT, hp', hh', hz', hpc', hwm', hom', hremB, hleT, hr'⟩ :=
          ihRem (rem - 18) hlt18 sThen
            { regs := Function.update (Function.update m.regs 8 condSlot) 0 (m.workMem condSlot),
              pc := m.pc + 10 + 5 + 5 * (compileMemStmt w sElse).instrCount + 5,
              padded := false, halted := none, workMem := m.workMem, outMem := m.outMem }
            (r + 18) wm' om' remB hlt.2.1 hwm rfl rfl hz1 hpc_T hev
        rw [show r + 12 + 6 = r + 18 by omega, show rem - 12 - 6 = rem - 18 by omega]
        refine ⟨m', r', rem', hevT, hp', hh', hz', ?_, hwm', hom', hremB, by omega, by omega⟩
        rw [hpc']
        simp [rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount]
        omega
      · cases hE : evalMemStmt w R A u Dc sElse m.workMem m.outMem (rem - 24) with
        | none => rw [hE] at hev; cases hev
        | some res =>
          rw [hE] at hev
          rcases res with ⟨wmE, omE, remE⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl, rfl⟩
          have hE' := evalMemStmt_fuel_mono w R A u Dc (rem - 24) sElse m.workMem m.outMem
            wmE omE remE (rem - 18) hE (by omega)
          rw [show rem - 18 - (rem - 24) = 6 by omega] at hE'
          dsimp only [compileMemStmt, rSeqList]
          rw [evalRStmt_seq, evalRStmt_rReadWorkConst w R A u Dc 0 8 condSlot ⟨by decide, by decide⟩
            ⟨by decide, by decide⟩ (by decide) hlt.1 m r rem hp hh hz (hwm condSlot) (by omega)
            (by
              simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount]
                at hpc
              omega)]
          dsimp only
          have hz1 : Function.update (Function.update m.regs 8 condSlot) 0 (m.workMem condSlot)
              rZeroReg = 0 := by
            simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz]
          have hpc_if : m.pc + 10 + 5 * (RStmt.ifZero 0 (compileMemStmt w sThen)
              (compileMemStmt w sElse)).instrCount < 2 ^ w := by
            simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount]
              at hpc ⊢
            omega
          have hlt18 : rem - 18 < rem := by omega
          have hpc_E : m.pc + 10 + 5 + 5 * (compileMemStmt w sElse).instrCount < 2 ^ w := by
            simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount]
              at hpc
            omega
          obtain ⟨m1, r1, rem1, hevE, hp1, hh1, hz1', hpc1, hwm1, hom1, hremB1, hleE, hr1⟩ :=
            ihRem (rem - 18) hlt18 sElse
              { regs := Function.update (Function.update m.regs 8 condSlot) 0 (m.workMem condSlot),
                pc := m.pc + 10 + 5, padded := false, halted := none,
                workMem := m.workMem, outMem := m.outMem }
              (r + 18) wmE omE (remE + 6) hlt.2.2 hwm rfl rfl hz1 hpc_E hE'
          rw [evalRStmt_ifZero_false_allFalse w R A u Dc 0 (compileMemStmt w sThen)
            (compileMemStmt w sElse)
            { regs := Function.update (Function.update m.regs 8 condSlot) 0 (m.workMem condSlot),
              pc := m.pc + 10, padded := false, halted := none,
              workMem := m.workMem, outMem := m.outMem }
            m1 (r + 12) r1 (rem - 12) rem1 rfl rfl (by omega)
            hpc_if (by simp [hc])
            (by simpa [show r + 12 + 6 = r + 18 by omega,
              show rem - 12 - 6 = rem - 18 by omega] using hevE)
            hp1 hh1 hz1' (by omega)]
          refine ⟨_, r1 + 6, rem1 - 6, rfl, hp1, hh1, hz1', ?_, hwm1, hom1, by omega, by omega,
            by omega⟩
          simp [rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount]; omega
    | whileLt idxSlot boundSlot sBody =>
      intro m r wm' om' remB hlt hwm hp hh hz hpc hev
      have hLoop : ∀ (remL : ℕ) (mL : SeqMachine) (rL : ℕ) (wmL' omL' : ℕ → ℕ) (remLB : ℕ),
          remL ≤ rem - 24 →
          (∀ a, mL.workMem a < 2 ^ w) →
          mL.padded = false → mL.halted = none → mL.regs rZeroReg = 0 →
          mL.regs 0 = mL.workMem idxSlot → mL.regs 1 = mL.workMem boundSlot →
          mL.pc + 5 * (RStmt.whileLt 0 1 (rSeqList [compileMemStmt w sBody,
            rReadWorkConst 0 idxSlot 8, rReadWorkConst 1 boundSlot 8])).instrCount < 2 ^ w →
          evalMemStmt w R A u Dc (.whileLt idxSlot boundSlot sBody) mL.workMem mL.outMem
            (remL + 24) = some (wmL', omL', remLB) →
          ∃ m' r' rem',
            evalRStmt w R A u Dc (fun _ => false) (RStmt.whileLt 0 1 (rSeqList
              [compileMemStmt w sBody, rReadWorkConst 0 idxSlot 8, rReadWorkConst 1 boundSlot 8]))
              mL rL remL = some (.exited m' r' rem') ∧
            m'.padded = false ∧ m'.halted = none ∧ m'.regs rZeroReg = 0 ∧
            m'.pc = mL.pc + 5 * (RStmt.whileLt 0 1 (rSeqList [compileMemStmt w sBody,
              rReadWorkConst 0 idxSlot 8, rReadWorkConst 1 boundSlot 8])).instrCount ∧
            m'.workMem = wmL' ∧ m'.outMem = omL' ∧
            remLB ≤ rem' ∧ rem' ≤ remL ∧ r' = rL + (remL - rem') := by
        intro remL
        induction remL using Nat.strong_induction_on with
        | _ remL ihL =>
          intro mL rL wmL' omL' remLB hremL_le hwmL hpL hhL hzL hr0 hr1 hpcL hevL
          rw [evalMemStmt] at hevL
          split_ifs at hevL with h36 hcmp
          · cases hB : evalMemStmt w R A u Dc sBody mL.workMem mL.outMem (remL + 24 - 36) with
            | none => rw [hB] at hevL; cases hevL
            | some res =>
              rw [hB] at hevL
              dsimp only at hevL
              split_ifs at hevL with hrem_b
              have hB' := evalMemStmt_fuel_mono w R A u Dc (remL + 24 - 36) sBody mL.workMem
                mL.outMem res.1 res.2.1 res.2.2 (remL - 12) hB (by omega)
              rw [show remL - 12 - (remL + 24 - 36) = 0 by omega, Nat.add_zero] at hB'
              have hremL_pos : 12 ≤ remL := by omega
              have hlt_rem : remL - 12 < rem := by omega
              have hpc_body : mL.pc + 10 + 5 * (compileMemStmt w sBody).instrCount < 2 ^ w := by
                simp [RStmt.instrCount, rSeqList, rReadWorkConst, rImm, rLoadWork] at hpcL; omega
              have hz_body : Function.update mL.regs rTmpReg 1 rZeroReg = 0 := by
                rw [Function.update_of_ne (by decide), hzL]
              obtain ⟨m1, r1, rem1, hev1, hp1, hh1, hz1, hpc1, hwm1, hom1, hremB1, hle1, hr1_eq⟩ :=
                ihRem (remL - 12) hlt_rem sBody
                  { mL with regs := Function.update mL.regs rTmpReg 1, pc := mL.pc + 10 }
                  (rL + 12) res.1 res.2.1 res.2.2 hlt.2.2 hwmL (by exact hpL) (by exact hhL)
                  hz_body hpc_body hB'
              have hwm1_lt : ∀ a, m1.workMem a < 2 ^ w := by
                rw [hwm1]; exact (evalMemStmt_props w R A u Dc (by omega) _ _ _ _ _ _ _ hB hwmL).2
              have hpc_r0 : m1.pc + 10 < 2 ^ w := by
                rw [hpc1]; dsimp only
                simp [RStmt.instrCount, rSeqList, rReadWorkConst, rImm, rLoadWork] at hpcL
                omega
              have hpc_r1 : m1.pc + 10 + 10 < 2 ^ w := by
                rw [hpc1]; dsimp only
                simp [RStmt.instrCount, rSeqList, rReadWorkConst, rImm, rLoadWork] at hpcL
                omega
              have h30_res : 30 ≤ res.2.2 := Nat.le_of_not_lt (fun h => hrem_b (Or.inl h))
              have h30_rem1 : 30 ≤ rem1 := le_trans h30_res hremB1
              have hev_r0 := evalRStmt_rReadWorkConst w R A u Dc 0 8 idxSlot ⟨by decide, by decide⟩
                ⟨by decide, by decide⟩ (by decide) hlt.1 m1 r1 rem1 hp1 hh1 hz1 (hwm1_lt _)
                (by omega : 12 ≤ rem1) hpc_r0
              have hz_r0 : Function.update (Function.update m1.regs 8 idxSlot) 0
                  (m1.workMem idxSlot) rZeroReg = 0 := by
                simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz1]
              have hev_r1 := evalRStmt_rReadWorkConst w R A u Dc 1 8 boundSlot
                ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) hlt.2.1
                { regs := Function.update (Function.update m1.regs 8 idxSlot) 0
                    (m1.workMem idxSlot),
                  pc := m1.pc + 10, padded := false, halted := none,
                  workMem := m1.workMem, outMem := m1.outMem }
                (r1 + 12) (rem1 - 12) rfl rfl hz_r0 (hwm1_lt _) (by omega : 12 ≤ rem1 - 12)
                hpc_r1
              let m2 : SeqMachine :=
                { regs := Function.update (Function.update (Function.update (Function.update
                    m1.regs 8 idxSlot) 0 (m1.workMem idxSlot)) 8 boundSlot) 1
                    (m1.workMem boundSlot),
                  pc := m1.pc + 10 + 10, padded := false, halted := none,
                  workMem := m1.workMem, outMem := m1.outMem }
              have hm2_z : m2.regs rZeroReg = 0 := by
                simp [m2, show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 1 by decide,
                  show rZeroReg ≠ 0 by decide, hz1]
              have hm2_0 : m2.regs 0 = m1.workMem idxSlot := by simp [m2]
              have hm2_1 : m2.regs 1 = m1.workMem boundSlot := by simp [m2]
              have hev_body : evalRStmt w R A u Dc (fun _ => false) (rSeqList
                  [compileMemStmt w sBody, rReadWorkConst 0 idxSlot 8,
                   rReadWorkConst 1 boundSlot 8])
                  { mL with regs := Function.update mL.regs rTmpReg 1, pc := mL.pc + 10 }
                  (rL + 12) (remL - 12) = some (.exited m2 (r1 + 24) (rem1 - 24)) := by
                dsimp only [rSeqList]
                rw [evalRStmt_seq, hev1]; dsimp only
                rw [evalRStmt_seq, hev_r0]; dsimp only
                rw [hev_r1]
                simp [m2, show r1 + 12 + 12 = r1 + 24 by omega,
                  show rem1 - 12 - 12 = rem1 - 24 by omega]
              have hevL' := evalMemStmt_fuel_mono w R A u Dc (res.2.2 - 30)
                (.whileLt idxSlot boundSlot sBody) res.1 res.2.1 wmL' omL' remLB
                (rem1 - 30 + 24) hevL (by omega)
              rw [← hwm1, ← hom1] at hevL'
              have hrec_lt : rem1 - 30 < remL := by omega
              have hpc_m2 : mL.pc + 5 * (RStmt.whileLt 0 1 (rSeqList [compileMemStmt w sBody,
                  rReadWorkConst 0 idxSlot 8, rReadWorkConst 1 boundSlot 8])).instrCount <
                  2 ^ w := hpcL
              obtain ⟨m', r', rem', hevRec, hp', hh', hz', hpc', hwm', hom', hremB', hleRec,
                  hrRec⟩ :=
                ihL (rem1 - 30) hrec_lt { m2 with pc := mL.pc } (r1 + 24 + 6) wmL' omL'
                  (remLB + (rem1 - 30 + 24 - (res.2.2 - 30))) (by omega) hwm1_lt rfl rfl hm2_z
                  hm2_0 hm2_1 hpc_m2 hevL'
              have hev_step : evalRStmt w R A u Dc (fun _ => false) (RStmt.whileLt 0 1 (rSeqList
                  [compileMemStmt w sBody, rReadWorkConst 0 idxSlot 8,
                   rReadWorkConst 1 boundSlot 8])) mL rL remL =
                  evalRStmt w R A u Dc (fun _ => false) (RStmt.whileLt 0 1 (rSeqList
                    [compileMemStmt w sBody, rReadWorkConst 0 idxSlot 8,
                     rReadWorkConst 1 boundSlot 8])) { m2 with pc := mL.pc }
                    (r1 + 24 + 6) (rem1 - 24 - 6) := by
                rw [evalRStmt]
                have hnot12 : ¬ remL < 12 := by omega
                have hlt_reg : mL.regs 0 < mL.regs 1 := by rw [hr0, hr1]; exact hcmp
                have hnot6 : ¬ rem1 - 24 < 6 := by omega
                have hnot_rem : ¬ remL < (rem1 - 24) + 12 := by omega
                have hpc_end : mL.pc + 10 + 5 * (rSeqList [compileMemStmt w sBody,
                    rReadWorkConst 0 idxSlot 8, rReadWorkConst 1 boundSlot 8]).instrCount + 5 <
                    2 ^ w := by
                  simpa [RStmt.instrCount, Nat.mul_add, Nat.add_assoc] using hpcL
                simp only [hnot12, hpL, hhL, Option.isSome_none, Bool.false_eq_true, or_self,
                  hpc_end, not_true_eq_false, ↓reduceIte, ↓reduceDIte, hlt_reg, and_self]
                split
                · rename_i hsub; rw [hev_body] at hsub; cases hsub
                · rename_i hsub; rw [hev_body] at hsub; cases hsub
                · rename_i m'' r'' rem'' hsub
                  rw [hev_body] at hsub
                  simp only [Option.some.injEq, ROutcome.exited.injEq] at hsub
                  rcases hsub with ⟨rfl, rfl, rfl⟩
                  have hm2_p : m2.padded = false := rfl
                  have hm2_h : m2.halted = none := rfl
                  simp only [hnot6, hm2_p, hm2_h, Bool.false_eq_true, Option.isSome_none, hm2_z,
                    ne_eq, not_true_eq_false, hnot_rem, or_self, ↓reduceIte]
              rw [show rem1 - 24 - 6 = rem1 - 30 by omega] at hev_step
              rw [hev_step, hevRec]
              refine ⟨m', r', rem', rfl, hp', hh', hz', hpc', hwm', hom', by omega, by omega,
                by omega⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at hevL
            rcases hevL with ⟨rfl, rfl, rfl⟩
            have hnot12 : ¬ remL < 12 := by omega
            have hge_reg : ¬ mL.regs 0 < mL.regs 1 := by rw [hr0, hr1]; exact hcmp
            have hpc_end : mL.pc + 10 + 5 * (rSeqList [compileMemStmt w sBody,
                rReadWorkConst 0 idxSlot 8, rReadWorkConst 1 boundSlot 8]).instrCount + 5 <
                2 ^ w := by
              simpa [RStmt.instrCount, Nat.mul_add, Nat.add_assoc] using hpcL
            rw [evalRStmt]
            simp only [hnot12, hpL, hhL, Option.isSome_none, Bool.false_eq_true, hpc_end,
              ↓reduceIte, hge_reg]
            refine ⟨_, rL + 12, remL - 12, rfl, rfl, rfl, ?_, ?_, rfl, rfl, by omega, by omega,
              by omega⟩
            · simp [show rZeroReg ≠ rTmpReg by decide, hzL]
            · simp [RStmt.instrCount, Nat.mul_add, Nat.add_assoc]
      have hrem24 : 24 ≤ rem := by
        rw [evalMemStmt] at hev
        split_ifs at hev <;> omega
      have hpc_r0 : m.pc + 10 < 2 ^ w := by
        simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount] at hpc
        omega
      have hpc_r1 : m.pc + 10 + 10 < 2 ^ w := by
        simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount] at hpc
        omega
      have hev_r0 := evalRStmt_rReadWorkConst w R A u Dc 0 8 idxSlot ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ (by decide) hlt.1 m r rem hp hh hz (hwm idxSlot) (by omega) hpc_r0
      have hz0 : Function.update (Function.update m.regs 8 idxSlot) 0 (m.workMem idxSlot)
          rZeroReg = 0 := by
        simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz]
      have hev_r1 := evalRStmt_rReadWorkConst w R A u Dc 1 8 boundSlot ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ (by decide) hlt.2.1
        { regs := Function.update (Function.update m.regs 8 idxSlot) 0 (m.workMem idxSlot),
          pc := m.pc + 10, padded := false, halted := none,
          workMem := m.workMem, outMem := m.outMem } (r + 12) (rem - 12) rfl rfl hz0
        (hwm boundSlot) (by omega) hpc_r1
      let m0 : SeqMachine :=
        { regs := Function.update (Function.update (Function.update (Function.update m.regs
            8 idxSlot) 0 (m.workMem idxSlot)) 8 boundSlot) 1 (m.workMem boundSlot),
          pc := m.pc + 10 + 10, padded := false, halted := none,
          workMem := m.workMem, outMem := m.outMem }
      have hm0_z : m0.regs rZeroReg = 0 := by
        simp [m0, show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide,
          show rZeroReg ≠ 1 by decide, hz]
      have hm0_0 : m0.regs 0 = m.workMem idxSlot := by simp [m0]
      have hm0_1 : m0.regs 1 = m.workMem boundSlot := by simp [m0]
      have hpcL : m0.pc + 5 * (RStmt.whileLt 0 1 (rSeqList [compileMemStmt w sBody,
          rReadWorkConst 0 idxSlot 8, rReadWorkConst 1 boundSlot 8])).instrCount < 2 ^ w := by
        dsimp only [m0]
        simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount]
          at hpc ⊢
        omega
      have hev' : evalMemStmt w R A u Dc (.whileLt idxSlot boundSlot sBody) m0.workMem m0.outMem
          ((rem - 24) + 24) = some (wm', om', remB) := by
        simpa [m0, show rem - 24 + 24 = rem by omega] using hev
      obtain ⟨m', r', rem', hevL, hp', hh', hz', hpc', hwm', hom', hremB', hle', hr'⟩ :=
        hLoop (rem - 24) m0 (r + 24) wm' om' remB le_rfl hwm rfl rfl hm0_z hm0_0 hm0_1 hpcL hev'
      dsimp only [compileMemStmt, rSeqList]
      rw [evalRStmt_seq, hev_r0]; dsimp only
      rw [evalRStmt_seq, hev_r1]; dsimp only
      dsimp only [rSeqList] at hevL
      rw [show r + 12 + 12 = r + 24 by omega, show rem - 12 - 12 = rem - 24 by omega, hevL]
      refine ⟨m', r', rem', rfl, hp', hh', hz', ?_, hwm', hom', hremB', by omega, by omega⟩
      rw [hpc']; dsimp only [m0]
      simp [rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount]; omega
    | seq s₁ s₂ ih1 ih2 =>
      intro m r wm' om' remB hlt hwm hp hh hz hpc hev
      rw [evalMemStmt] at hev
      cases h1 : evalMemStmt w R A u Dc s₁ m.workMem m.outMem rem with
      | none => rw [h1] at hev; cases hev
      | some res =>
        rw [h1] at hev
        dsimp only at hev
        have hpc1 : m.pc + 5 * (compileMemStmt w s₁).instrCount < 2 ^ w := by
          simp [compileMemStmt, RStmt.instrCount] at hpc; omega
        obtain ⟨m1, r1, rem1, hev1, hp1, hh1, hz1, hpc1_eq, hwm1, hom1, hremB1, hle1, hr1⟩ :=
          ih1 m r res.1 res.2.1 res.2.2 hlt.1 hwm hp hh hz hpc1 h1
        have hwm1_lt : ∀ a, m1.workMem a < 2 ^ w := by
          rw [hwm1]; exact (evalMemStmt_props w R A u Dc (by omega) _ _ _ _ _ _ _ h1 hwm).2
        have hpc2 : m1.pc + 5 * (compileMemStmt w s₂).instrCount < 2 ^ w := by
          rw [hpc1_eq]; simp [compileMemStmt, RStmt.instrCount] at hpc; omega
        have hremB1_le : res.2.2 ≤ rem :=
          (evalMemStmt_props w R A u Dc (by omega) _ _ _ _ _ _ _ h1 hwm).1
        rw [dif_pos hremB1_le] at hev
        have hev2 := evalMemStmt_fuel_mono w R A u Dc res.2.2 s₂ res.1 res.2.1 wm' om' remB
          rem1 hev hremB1
        rw [← hwm1, ← hom1] at hev2
        have hres2 : ∃ m2 r2 rem2,
            evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w s₂) m1 r1 rem1 =
              some (.exited m2 r2 rem2) ∧
            m2.padded = false ∧ m2.halted = none ∧ m2.regs rZeroReg = 0 ∧
            m2.pc = m1.pc + 5 * (compileMemStmt w s₂).instrCount ∧
            m2.workMem = wm' ∧ m2.outMem = om' ∧
            remB + (rem1 - res.2.2) ≤ rem2 ∧ rem2 ≤ rem1 ∧ r2 = r1 + (rem1 - rem2) := by
          rcases Nat.eq_or_lt_of_le hle1 with rfl | hlt1
          · exact ih2 m1 r1 wm' om' (remB + (rem1 - res.2.2)) hlt.2 hwm1_lt hp1 hh1 hz1 hpc2 hev2
          · exact ihRem rem1 hlt1 s₂ m1 r1 wm' om' (remB + (rem1 - res.2.2)) hlt.2 hwm1_lt
              hp1 hh1 hz1 hpc2 hev2
        obtain ⟨m2, r2, rem2, hev2_r, hp2, hh2, hz2, hpc2_eq, hwm2, hom2, hremB2, hle2, hr2⟩ :=
          hres2
        dsimp only [compileMemStmt]
        rw [evalRStmt_seq, hev1]; dsimp only
        rw [hev2_r]
        refine ⟨m2, r2, rem2, rfl, hp2, hh2, hz2, ?_, hwm2, hom2, by omega, by omega, by omega⟩
        rw [hpc2_eq, hpc1_eq]; simp [RStmt.instrCount]; omega

end Superlinear.CompressionBridge
