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

public import Superlinear.ComputationBridge.UniversalNPAndDiag
public import Superlinear.CompressionBridge.TermCircuitDefs
public import Superlinear.CompressionBridge.QkEvaluatorTM
public import Superlinear.CompressionBridge.SymbolicQkEvaluatorBase
public import Superlinear.CompressionBridge.SymbolicQkEvaluatorLib
public import Superlinear.CompressionBridge.SymbolicQkEvaluatorLoops

/-!
# Compact Symbolic `Q_k` Evaluator TM (`compression.md §8`, `proof.md §Diag 4`)

Evaluates compact `SymbolicTermProg` terminal descriptions of bit-length
`O(C_2^t * log^{O(1)} n) + numIn` (avoiding `B_0` gate unrolling in `xData`)
over `numHid` hidden variables via a fixed-state `Q_k` Turing machine in `qLang`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### Part 4F.5: Op Dispatch Loop (`23..127`) -/

private lemma run_lblOpDispatch_mid23 {k : ℕ} {p : SymbolicTermProg}
    (xIn : Fin p.numIn → Bool) (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (yAssign : ℕ → Bool) {i : ℕ} (hi : i < p.ops.length)
    (stM : SymTMState) (acc : Bool) (dhM : ℕ)
    (hdhM : dhM ≤ (encodeSymData k p xIn).length)
    (hf0M : stM.flags 0 = !acc)
    (hf1M : stM.flags 1 = (p.ops[i]'hi).eval p.lib p.trie stM.base)
    (hr1M : stM.regs 1 = i) (hr2M : stM.regs 2 = 0)
    (hbaseM : stM.base.length = p.numIn + p.numHid) (hlibM : stM.lib = []) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let op := p.ops[i]'hi
    Simulates d k prog xData yAssign
      ⟨126 * microStride, dhM, 1 + p.numHid, 0,
        symTapeOfList k (flattenBlocks (stM.toBlocks l false none none))⟩
      ⟨23 * microStride, 1 + symOpPos l p (i + 1), 1 + p.numHid, 0,
        symTapeOfList k (flattenBlocks ((SymTMState.mk
          (Function.update stM.flags 0 (!(acc && op.eval p.lib p.trie stM.base)))
          (Function.update (Function.update (Function.update stM.regs 1 (i + 1)) 6 (i + 1)) 6 0)
          stM.base stM.lib).toBlocks l false none none))⟩
      (250 * (k + 15) ^ 2) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  set op := p.ops[i]'hi
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have hwh : 1 + p.numHid ≤ k + 1 := by omega
  have hops_le : p.ops.length ≤ k := sym_opsLen_le_d hlen
  have hpos_end : symOpPos l p (i + 1) + 1 ≤ d :=
    symOpPos_le_d (k := k) (p := p) (xIn := xIn) (i + 1)
  have hk_work : ∀ (s : SymTMState) {b : ℕ},
      s.base.length ≤ p.numIn + p.numHid → s.lib = [] →
      b ≤ (s.toBlocks l false none none).length → blockStart (s.toBlocks l false none none) b ≤ k :=
    fun s {b} hb hl hbi => blockStart_toBlocks_le_work hwork hb (by simp [hl]) false none none hbi
  have h126 := run_xorProgAcc
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 126) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl l stM false none none dhM (1 + p.numHid)
  let stM1 : SymTMState := { stM with
    flags := Function.update stM.flags 0 (stM.flags 0 || !(stM.flags 1)) }
  have h127 := run_incReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 127) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 1 rfl (dh := dhM) hl1 stM1 false none none
    (hk_work stM1 (by dsimp only [stM1]; omega) hlibM
      (by rw [toBlocks_length, if_pos hlibM]; simp only [regBlock]; decide))
    (by omega) (1 + p.numHid) hwh
  let stM2 : SymTMState := { stM1 with regs := Function.update stM1.regs 1 (i + 1) }
  have hstM2_eq : { stM1 with regs := Function.update stM1.regs 1 ((stM1.regs 1 + 1) % 2 ^ l) } =
      stM2 := by
    have : stM1.regs 1 = i := hr1M
    rw [this, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ l)]
  rw [hstM2_eq] at h127
  have hstM2_bs8 : blockStart (stM2.toBlocks l false none none) 8 ≤ k :=
    hk_work stM2 (by simp [stM2, stM1, hbaseM]) hlibM
      (by rw [toBlocks_length, if_pos hlibM]; try decide)
  have hr2M2_zero : stM2.regs 2 % 2 ^ l = 0 := by
    have : stM2.regs 2 = 0 := by simp [stM2, stM1, Function.update, hr2M]
    rw [this, Nat.zero_mod]
  have h128 := run_lblSeekOps xIn hlen yAssign stM2 false none none hstM2_bs8 hdhM hwh
    (by simp [stM2, Function.update]) (by omega : i + 1 ≤ p.ops.length)
    (fun hnz => absurd hr2M2_zero hnz)
  dsimp only at h128
  rw [if_pos hr2M2_zero] at h128
  have hst_final_eq : { { stM2 with regs := Function.update stM2.regs 6 (i + 1) } with
      regs := Function.update (Function.update stM2.regs 6 (i + 1)) 6 0 } =
      SymTMState.mk
        (Function.update stM.flags 0 (!(acc && op.eval p.lib p.trie stM.base)))
        (Function.update (Function.update (Function.update stM.regs 1 (i + 1)) 6 (i + 1)) 6 0)
        stM.base stM.lib := by
    refine symTMState_eq_iff _ _ ?_ ?_ rfl rfl
    · simp [stM2, stM1, hf0M, hf1M, Bool.not_and]
    · funext j; fin_cases j <;> simp [stM2, stM1, Function.update]
  rw [hst_final_eq] at h128
  rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
    show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at h128
  refine ((h126.trans h127).trans h128).mono ?_
  have hk_stM1 : blockStart (stM1.toBlocks l false none none) 8 ≤ k :=
    hk_work stM1 (by simp [stM1, hbaseM]) hlibM
      (by rw [toBlocks_length, if_pos hlibM]; try decide)
  have hbs1 : blockStart (stM1.toBlocks l false none none) (regBlock 1) ≤ k :=
    le_trans (blockStart_mono (by simp only [regBlock]; decide)) hk_stM1
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hk_w := sym_w_le_w2 k
  have h10w2 : 10 * (k + 15) ≤ 10 * (k + 15) ^ 2 := Nat.mul_le_mul_left 10 hk_w
  rw [show regBlock 1 = 1 by decide] at hbs1 ⊢
  clear h126 h127 h128 hk_stM1
  generalize blockStart (stM1.toBlocks l false none none) 1 = b1 at hbs1 ⊢
  have h1 : 4 * b1 + 6 * l ≤ 4 * k + 6 * k :=
    Nat.add_le_add (Nat.mul_le_mul_left 4 hbs1) (Nat.mul_le_mul_left 6 hlk)
  have h2 : 5 + (4 * b1 + 4 * 1 + 6 * l + 9) ≤ 50 * (k + 15) ^ 2 := by
    have h10 : 5 + (4 * b1 + 4 * 1 + 6 * l + 9) ≤ 10 * (k + 15) := by
      rw [show 5 + (4 * b1 + 4 * 1 + 6 * l + 9) = (4 * b1 + 6 * l) + 18 by ring,
        show 10 * (k + 15) = (4 * k + 6 * k) + 150 by ring]
      exact Nat.add_le_add h1 (by decide)
    have h50 : 10 * (k + 15) ^ 2 ≤ 50 * (k + 15) ^ 2 :=
      Nat.mul_le_mul_right _ (by decide)
    exact le_trans (le_trans h10 h10w2) h50
  rw [show 250 * (k + 15) ^ 2 = 50 * (k + 15) ^ 2 + 200 * (k + 15) ^ 2 by ring]
  exact Nat.add_le_add_right h2 _

private lemma run_lblOpDispatch_repeatBlock {k : ℕ} {p : SymbolicTermProg}
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (hcount : p.maxCount ≤ k) (yAssign : ℕ → Bool) {i count : ℕ} {isXor : Bool}
    {cktIdx : ℕ} {args : List (ℕ × ℕ)} (hi : i < p.ops.length)
    (hop_c : p.ops[i]'hi = .repeatBlock count isXor cktIdx args)
    (st : SymTMState) (acc : Bool) (hf0 : st.flags 0 = !acc) (hr1 : st.regs 1 = i)
    (hbase : st.base.length = p.numIn + p.numHid) (hlib : st.lib = [])
    (hpre_3 : Simulates (encodeSymData k p xIn).length k
      (fun idx => encodeSymProgBit k (encodeSymData k p xIn).length p.numHid
        (encodeSymData k p xIn) idx.val)
      (fun j => (encodeSymData k p xIn).getD j false) yAssign
      ⟨23 * microStride, 1 + symOpPos (Nat.clog 2 (k + 2)) p i, 1 + p.numHid, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks (Nat.clog 2 (k + 2)) false none none))⟩
      ⟨26 * microStride, 1 + (symOpPos (Nat.clog 2 (k + 2)) p i + 1), 1 + p.numHid, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks (Nat.clog 2 (k + 2)) false none none))⟩
      3) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let op := p.ops[i]'hi
    ∃ st' : SymTMState,
      st'.flags 0 = !(acc && op.eval p.lib p.trie st.base) ∧
        st'.regs 1 = i + 1 ∧ st'.base = st.base ∧ st'.lib = [] ∧
        Simulates d k prog xData yAssign
          ⟨23 * microStride, 1 + symOpPos l p i, 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st.toBlocks l false none none))⟩
          ⟨23 * microStride, 1 + symOpPos l p (i + 1), 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st'.toBlocks l false none none))⟩
          (48 * (k + 15) ^ 5) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  set op := p.ops[i]'hi
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have hwh : 1 + p.numHid ≤ k + 1 := by omega
  have hlib_le := sym_libLen_le_d hlen
  have hpos_end : symOpPos l p (i + 1) + 1 ≤ d :=
    symOpPos_le_d (k := k) (p := p) (xIn := xIn) (i + 1)
  rw [symOpPos_succ hi] at hpos_end
  have hop_len_ge := symOpLen_ge l op
  have hk_work : ∀ (s : SymTMState) {b : ℕ},
      s.base.length ≤ p.numIn + p.numHid → s.lib = [] →
      b ≤ (s.toBlocks l false none none).length → blockStart (s.toBlocks l false none none) b ≤ k :=
    fun s {b} hb hl hbi => blockStart_toBlocks_le_work hwork hb (by simp [hl]) false none none hbi
  have hwt_kh : 0 < k + 1 := by omega
  have hw_op := hwf.2.2 (p.ops[i]'hi) (List.getElem_mem hi)
  dsimp only [op] at hop_c
  rw [hop_c] at hw_op
  obtain ⟨hckt, hnumIn, hargs_wf⟩ := hw_op
  have hcount_le : count ≤ p.maxCount := by
    have := maxCount_ge (List.getElem_mem hi)
    rw [hop_c] at this; exact this
  have hhd_pos : symOpPos l p i + (2 * l + 3) + 1 ≤ d := by
    have hlen_ge := hop_len_ge; dsimp only [op] at hlen_ge; rw [hop_c] at hlen_ge
    have := symOpHeadLen_add_args l (p.ops[i]'hi); rw [hop_c] at this
    unfold symOpHeadLen at this; rw [hop_c] at hpos_end; omega
  have h26 := run_moveDataRight1
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 26) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl (pos := symOpPos l p i + 1)
    (by omega) (1 + p.numHid) 0 hwt_kh
    (symTapeOfList k (flattenBlocks (st.toBlocks l false none none)))
  have h_cnt_bits : ∀ j < l,
      xData (symOpPos l p i + 1 + 1 + j) = count.testBit (l - 1 - j) := by
    intro j hj
    dsimp only [xData]
    rw [show symOpPos l p i + 1 + 1 + j = symOpPos l p i + (2 + j) by omega,
      symData_ops_op k p xIn hi (by rw [hop_c]; simp [symOpLen]; omega), hop_c]
    unfold encodeSymOp
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_right (by simp), List.length_cons, List.length_cons,
      List.length_nil, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact encodeBitsBE_getD hj
  have h27 := run_readReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 27) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 2 rfl (pos := symOpPos l p i + 1 + 1)
    hl1 st false none none
    (hk_work st (by omega) hlib
      (by rw [toBlocks_length, if_pos hlib]; simp only [regBlock]; decide))
    (by omega) h_cnt_bits (1 + p.numHid) hwh
  rw [Nat.mod_eq_of_lt (by omega : count < 2 ^ l)] at h27
  let st1 : SymTMState := { st with regs := Function.update st.regs 2 count }
  have h28 := run_readFlagFromData
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 28) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (f := 2) rfl l st1 false none none
    (pos := symOpPos l p i + 1 + 1 + l) (by omega) (1 + p.numHid)
  have h_isXor_bit : xData (symOpPos l p i + 1 + 1 + l) = isXor := by
    dsimp only [xData]
    rw [show symOpPos l p i + 1 + 1 + l = symOpPos l p i + (2 + l) by omega,
      symData_ops_op k p xIn hi (by rw [hop_c]; simp [symOpLen]; omega), hop_c]
    unfold encodeSymOp
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_right (by simp [encodeBitsBE_length]; omega),
      show ([true, false] ++ encodeBitsBE l count).length = 2 + l by
        simp [encodeBitsBE_length]; omega,
      Nat.sub_self]
    rfl
  rw [h_isXor_bit] at h28
  let st2 : SymTMState := { st1 with flags := Function.update st1.flags 2 isXor }
  have h_ckt_bits : ∀ j < l,
      xData (symOpPos l p i + 1 + 1 + l + 1 + j) = cktIdx.testBit (l - 1 - j) := by
    intro j hj
    dsimp only [xData]
    rw [show symOpPos l p i + 1 + 1 + l + 1 + j = symOpPos l p i + (2 + l + 1 + j) by omega,
      symData_ops_op k p xIn hi (by rw [hop_c]; simp [symOpLen]; omega), hop_c]
    unfold encodeSymOp
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_right (by simp [encodeBitsBE_length]; omega),
      show ([true, false] ++ encodeBitsBE l count ++ [isXor]).length = 2 + l + 1 by
        simp [encodeBitsBE_length]; omega,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact encodeBitsBE_getD hj
  have h29 := run_readReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 29) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 5 rfl (pos := symOpPos l p i + 1 + 1 + l + 1)
    hl1 st2 false none none
    (hk_work st2 (by dsimp only [st2, st1]; omega) hlib
      (by rw [toBlocks_length, if_pos hlib]; simp only [regBlock]; decide))
    (by omega) h_ckt_bits (1 + p.numHid) hwh
  rw [Nat.mod_eq_of_lt (by omega : cktIdx < 2 ^ l)] at h29
  let st3 : SymTMState := { st2 with regs := Function.update st2.regs 5 cktIdx }
  have h30 := run_initOpAccFromIsXor
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 30) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl l st3 false none none
    (1 + (symOpPos l p i + 1 + 1 + l + 1 + l)) (1 + p.numHid)
  let st4 : SymTMState := { st3 with flags := Function.update st3.flags 1 !(st3.flags 2) }
  have h31 := run_zeroReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 31) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 3 rfl
    (dh := 1 + (symOpPos l p i + 1 + 1 + l + 1 + l)) hl1 st4 false none none
    (hk_work st4 (by dsimp only [st4, st3, st2, st1]; omega) hlib
      (by rw [toBlocks_length, if_pos hlib]; simp only [regBlock]; decide))
    (by omega) (1 + p.numHid) hwh
  let st5 : SymTMState := { st4 with regs := Function.update st4.regs 3 0 }
  have hst5_bs8 := hk_work st5 (by dsimp only [st5, st4, st3, st2, st1]; omega) hlib
    (by rw [toBlocks_length, if_pos hlib]; try decide)
  have h32 := run_branchRegZero
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 32) (onZero := 126) (onNonZero := 73) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) 2 rfl
    (dh := 1 + (symOpPos l p i + 1 + 1 + l + 1 + l)) hl1 st5 false none none
    (le_trans (blockStart_mono (by simp only [regBlock]; try decide)) hst5_bs8)
    (by omega) (1 + p.numHid) hwh
  have hpre_c : 3 + 1 +
      (4 * blockStart (st.toBlocks l false none none) (regBlock 2) + 4 * regBlock 2 + 6 * l + 9) +
      (2 * (2 + 1) + 1) +
      (4 * blockStart (st2.toBlocks l false none none) (regBlock 5) +
        4 * regBlock 5 + 6 * l + 9) +
      (8 + (4 * blockStart (st4.toBlocks l false none none) (regBlock 3) +
        4 * regBlock 3 + 6 * l + 9)) +
      (4 * blockStart (st5.toBlocks l false none none) (regBlock 2) +
        4 * regBlock 2 + 6 * l + 10) ≤ 100 * (k + 15) := by
    have hk0 := hk_work st (by omega) hlib (by rw [toBlocks_length, if_pos hlib]; try decide)
    have hk2 := hk_work st2 (by dsimp only [st2, st1]; omega) hlib
      (by rw [toBlocks_length, if_pos hlib]; try decide)
    have hk4 := hk_work st4 (by dsimp only [st4, st3, st2, st1]; omega) hlib
      (by rw [toBlocks_length, if_pos hlib]; try decide)
    have hbs2 : blockStart (st.toBlocks l false none none) (regBlock 2) ≤ k :=
      le_trans (blockStart_mono (by simp only [regBlock]; try decide)) hk0
    have hbs5 : blockStart (st2.toBlocks l false none none) (regBlock 5) ≤ k :=
      le_trans (blockStart_mono (by simp only [regBlock]; try decide)) hk2
    have hbs3 : blockStart (st4.toBlocks l false none none) (regBlock 3) ≤ k :=
      le_trans (blockStart_mono (by simp only [regBlock]; try decide)) hk4
    have hbs2' : blockStart (st5.toBlocks l false none none) (regBlock 2) ≤ k :=
      le_trans (blockStart_mono (by simp only [regBlock]; try decide)) hst5_bs8
    rw [show regBlock 2 = 2 by decide] at hbs2 hbs2' ⊢
    rw [show regBlock 5 = 5 by decide] at hbs5 ⊢
    rw [show regBlock 3 = 3 by decide] at hbs3 ⊢
    have hlk : l ≤ k := by
      have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
      unfold symDataLen at this; dsimp only [l] at this; omega
    clear hpre_3 h26 h27 h28 h29 h30 h31 h32 h_cnt_bits h_ckt_bits hargs_wf
    omega
  have h120w1 : 120 * (k + 15) ≤ (k + 15) ^ 5 := by
    have h120 : 120 ≤ (k + 15) ^ 2 := by
      calc 120 ≤ 15 * 15 := by decide
        _ ≤ (k + 15) * (k + 15) := Nat.mul_le_mul (by omega) (by omega)
        _ = (k + 15) ^ 2 := by ring
    calc 120 * (k + 15) ≤ (k + 15) ^ 2 * (k + 15) := Nat.mul_le_mul_right _ h120
      _ = (k + 15) ^ 3 := by ring
      _ ≤ (k + 15) ^ 5 := (sym_w_pows_le_w5 k).2.2
  have h260w2 : 260 * (k + 15) ^ 2 ≤ (k + 15) ^ 5 := by
    have h260 : 260 ≤ (k + 15) ^ 3 := by
      calc 260 ≤ 15 * 15 * 15 := by decide
        _ ≤ (k + 15) * (k + 15) * (k + 15) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ = (k + 15) ^ 3 := by ring
    calc 260 * (k + 15) ^ 2 ≤ (k + 15) ^ 3 * (k + 15) ^ 2 := Nat.mul_le_mul_right _ h260
      _ = (k + 15) ^ 5 := by ring
  have hr2_5 : st5.regs 2 = count := by simp [st5, st4, st3, st2, st1, Function.update]
  have hf1_5 : st5.flags 1 = !isXor := by simp [st5, st4, st3, st2, Function.update]
  have hf2_5 : st5.flags 2 = isXor := by simp [st5, st4, st3, st2, Function.update]
  have hf0_5 : st5.flags 0 = !acc := by simp [st5, st4, st3, st2, st1, Function.update, hf0]
  have hr1_5 : st5.regs 1 = i := by simp [st5, st4, st3, st2, st1, Function.update, hr1]
  have hr3_5 : st5.regs 3 = 0 := by simp [st5, Function.update]
  have hr5_5 : st5.regs 5 = cktIdx := by simp [st5, st4, st3, Function.update]
  have hbase_5 : st5.base = st.base := rfl
  have hlib_5 : st5.lib = [] := hlib
  have hpre := (((((((hpre_3.trans h26).trans h27).trans h28).trans h29).trans h30).trans h31))
  cases hc0 : count with
  | zero =>
    dsimp only at h32
    rw [hr2_5, hc0, Nat.zero_mod, if_pos rfl] at h32
    have heval_0 : op.eval p.lib p.trie st.base = !isXor := by
      dsimp only [op]; rw [hop_c, hc0]; simp [SymOp.eval, evalRepeat, hckt]
    have hfin := run_lblOpDispatch_mid23 xIn hlen hwork yAssign hi st5 acc
      (1 + (symOpPos l p i + 1 + 1 + l + 1 + l)) (by omega) hf0_5
      (by rw [hf1_5, heval_0]) hr1_5 (by rw [hr2_5, hc0]) (by rw [hbase_5, hbase]) hlib_5
    dsimp only at hfin
    rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
      show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at hfin
    let stOut : SymTMState := SymTMState.mk
      (Function.update st5.flags 0 (!(acc && op.eval p.lib p.trie st5.base)))
      (Function.update (Function.update (Function.update st5.regs 1 (i + 1)) 6 (i + 1)) 6 0)
      st5.base st5.lib
    have htot := (hpre.trans h32).trans hfin
    refine ⟨stOut, by simp [stOut, Function.update, hbase_5], by simp [stOut, Function.update],
      hbase_5, hlib_5, htot.mono ?_⟩
    clear hpre_3 h26 h27 h28 h29 h30 h31 h32 hpre hfin htot
    rw [show (2 : Fin 5).val = 2 by decide]
    rw [show regBlock 2 = 2 by decide, show regBlock 5 = 5 by decide,
      show regBlock 3 = 3 by decide] at hpre_c ⊢
    generalize blockStart (st.toBlocks l false none none) 2 = b0 at hpre_c ⊢
    generalize blockStart (st2.toBlocks l false none none) 5 = b2 at hpre_c ⊢
    generalize blockStart (st4.toBlocks l false none none) 3 = b4 at hpre_c ⊢
    generalize blockStart (st5.toBlocks l false none none) 2 = b5 at hpre_c ⊢
    have h250 : 250 * (k + 15) ^ 2 ≤ (k + 15) ^ 5 :=
      le_trans (Nat.mul_le_mul_right _ (by decide : 250 ≤ 260)) h260w2
    have h1 : 3 + 1 + (4 * b0 + 4 * 2 + 6 * l + 9) + (2 * (2 + 1) + 1) +
        (4 * b2 + 4 * 5 + 6 * l + 9) + 8 + (4 * b4 + 4 * 3 + 6 * l + 9) +
        (4 * b5 + 4 * 2 + 6 * l + 10) ≤ (k + 15) ^ 5 := by
      rw [show 3 + 1 + (4 * b0 + 4 * 2 + 6 * l + 9) + (2 * (2 + 1) + 1) +
        (4 * b2 + 4 * 5 + 6 * l + 9) + 8 + (4 * b4 + 4 * 3 + 6 * l + 9) +
        (4 * b5 + 4 * 2 + 6 * l + 10) =
        3 + 1 + (4 * b0 + 4 * 2 + 6 * l + 9) + (2 * (2 + 1) + 1) +
        (4 * b2 + 4 * 5 + 6 * l + 9) + (8 + (4 * b4 + 4 * 3 + 6 * l + 9)) +
        (4 * b5 + 4 * 2 + 6 * l + 10) by ring]
      exact le_trans hpre_c (le_trans (Nat.mul_le_mul_right _ (by decide : 100 ≤ 120)) h120w1)
    have hsum := Nat.add_le_add h1 h250
    rw [show (k + 15) ^ 5 + (k + 15) ^ 5 = 2 * (k + 15) ^ 5 by ring] at hsum
    exact le_trans hsum (Nat.mul_le_mul_right _ (by decide : 2 ≤ 48))
  | succ cnt' =>
    dsimp only at h32
    rw [hr2_5, hc0, Nat.mod_eq_of_lt (by omega : cnt' + 1 < 2 ^ l), if_neg (by omega)] at h32
    have hpos_args_eq : symOpPos l p i + 1 + 1 + l + 1 + l =
        symOpPos l p i + symOpHeadLen l op := by
      dsimp only [op]; rw [hop_c]; simp [symOpHeadLen]; omega
    have hpre32 := hpre.trans h32
    rw [hpos_args_eq] at hpre32
    have hrep := run_repeatLoop hwf xIn hlen hwork hcount yAssign (i := i) (cktIdx := cktIdx)
      (count := count) (isXor := isXor) (r := 0) (!isXor) hi hckt
      (by simp [hop_c, symOpArgs, hnumIn])
      (by simpa [hop_c, symOpArgs] using hargs_wf)
      hcount_le (by omega) st5 hf1_5 hf2_5 hr1_5 (by rw [hr2_5, Nat.sub_zero]) hr3_5
      hr5_5 (by rw [hbase_5, hbase]) hlib_5
    dsimp only at hrep
    rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
      show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at hrep
    obtain ⟨st6, dh6, hdh6, hf0_6, hf1_6, hr1_6, hr2_6, hbase_6, hlib_6, hsim_rep⟩ := hrep
    have heval_eq : st6.flags 1 = op.eval p.lib p.trie st.base := by
      rw [hf1_6]; dsimp only [op]; rw [hop_c]
      simp only [SymOp.eval, evalRepeat, List.getElem?_eq_getElem hckt, List.drop_zero,
        symOpArgs, hbase_5]
    have hfin := run_lblOpDispatch_mid23 xIn hlen hwork yAssign hi st6 acc dh6 hdh6
      (hf0_6.trans hf0_5) (by rw [heval_eq, hbase_6, hbase_5]) hr1_6 hr2_6
      (by rw [hbase_6, hbase_5, hbase]) hlib_6
    dsimp only at hfin
    rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
      show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at hfin
    let stOut : SymTMState := SymTMState.mk
      (Function.update st6.flags 0 (!(acc && op.eval p.lib p.trie st6.base)))
      (Function.update (Function.update (Function.update st6.regs 1 (i + 1)) 6 (i + 1)) 6 0)
      st6.base st6.lib
    have htot := (hpre32.trans hsim_rep).trans hfin
    refine ⟨stOut, by simp [stOut, Function.update, hbase_6, hbase_5],
      by simp [stOut, Function.update], by simp [stOut, hbase_6, hbase_5], hlib_6, htot.mono ?_⟩
    have hcnt_mul : (count - 0) * (40 * (k + 15) ^ 4) ≤ 40 * (k + 15) ^ 5 := by
      have h1 : count - 0 ≤ k + 15 := by omega
      have h2 := Nat.mul_le_mul_right (40 * (k + 15) ^ 4) h1
      have h3 : (k + 15) * (40 * (k + 15) ^ 4) = 40 * (k + 15) ^ 5 := by ring
      omega
    have h250 : 250 * (k + 15) ^ 2 ≤ (k + 15) ^ 5 :=
      le_trans (Nat.mul_le_mul_right _ (by decide : 250 ≤ 260)) h260w2
    clear hpre_3 h26 h27 h28 h29 h30 h31 h32 hpre hsim_rep hfin hpre32 htot
    rw [show (2 : Fin 5).val = 2 by decide]
    rw [show regBlock 2 = 2 by decide, show regBlock 5 = 5 by decide,
      show regBlock 3 = 3 by decide] at hpre_c ⊢
    generalize blockStart (st.toBlocks l false none none) 2 = b0 at hpre_c ⊢
    generalize blockStart (st2.toBlocks l false none none) 5 = b2 at hpre_c ⊢
    generalize blockStart (st4.toBlocks l false none none) 3 = b4 at hpre_c ⊢
    generalize blockStart (st5.toBlocks l false none none) 2 = b5 at hpre_c ⊢
    have h1 : 3 + 1 + (4 * b0 + 4 * 2 + 6 * l + 9) + (2 * (2 + 1) + 1) +
        (4 * b2 + 4 * 5 + 6 * l + 9) + 8 + (4 * b4 + 4 * 3 + 6 * l + 9) +
        (4 * b5 + 4 * 2 + 6 * l + 10) ≤ (k + 15) ^ 5 := by
      rw [show 3 + 1 + (4 * b0 + 4 * 2 + 6 * l + 9) + (2 * (2 + 1) + 1) +
        (4 * b2 + 4 * 5 + 6 * l + 9) + 8 + (4 * b4 + 4 * 3 + 6 * l + 9) +
        (4 * b5 + 4 * 2 + 6 * l + 10) =
        3 + 1 + (4 * b0 + 4 * 2 + 6 * l + 9) + (2 * (2 + 1) + 1) +
        (4 * b2 + 4 * 5 + 6 * l + 9) + (8 + (4 * b4 + 4 * 3 + 6 * l + 9)) +
        (4 * b5 + 4 * 2 + 6 * l + 10) by ring]
      exact le_trans hpre_c (le_trans (Nat.mul_le_mul_right _ (by decide : 100 ≤ 120)) h120w1)
    have hsum := Nat.add_le_add (Nat.add_le_add h1 hcnt_mul) h250
    rw [show (k + 15) ^ 5 + 40 * (k + 15) ^ 5 + (k + 15) ^ 5 = 42 * (k + 15) ^ 5 by ring] at hsum
    exact le_trans hsum (Nat.mul_le_mul_right _ (by decide : 42 ≤ 48))

private lemma run_lblOpDispatch_s1Repeat {k : ℕ} {p : SymbolicTermProg}
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (hcount : p.maxCount ≤ k) (yAssign : ℕ → Bool) {i trieRoot selOff selLen qRep : ℕ}
    {argSpecs : List (ℕ × ℕ)} (hi : i < p.ops.length)
    (hop_c : p.ops[i]'hi = .s1Repeat trieRoot selOff selLen qRep argSpecs)
    (st : SymTMState) (acc : Bool) (hf0 : st.flags 0 = !acc) (hr1 : st.regs 1 = i)
    (hbase : st.base.length = p.numIn + p.numHid) (hlib : st.lib = [])
    (hpre_3 : Simulates (encodeSymData k p xIn).length k
      (fun idx => encodeSymProgBit k (encodeSymData k p xIn).length p.numHid
        (encodeSymData k p xIn) idx.val)
      (fun j => (encodeSymData k p xIn).getD j false) yAssign
      ⟨23 * microStride, 1 + symOpPos (Nat.clog 2 (k + 2)) p i, 1 + p.numHid, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks (Nat.clog 2 (k + 2)) false none none))⟩
      ⟨33 * microStride, 1 + (symOpPos (Nat.clog 2 (k + 2)) p i + 1), 1 + p.numHid, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks (Nat.clog 2 (k + 2)) false none none))⟩
      3) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let op := p.ops[i]'hi
    ∃ st' : SymTMState,
      st'.flags 0 = !(acc && op.eval p.lib p.trie st.base) ∧
        st'.regs 1 = i + 1 ∧ st'.base = st.base ∧ st'.lib = [] ∧
        Simulates d k prog xData yAssign
          ⟨23 * microStride, 1 + symOpPos l p i, 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st.toBlocks l false none none))⟩
          ⟨23 * microStride, 1 + symOpPos l p (i + 1), 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st'.toBlocks l false none none))⟩
          (48 * (k + 15) ^ 5) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  set op := p.ops[i]'hi
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hw_op := hwf.2.2 (p.ops[i]'hi) (List.getElem_mem hi)
  dsimp only [op] at hop_c
  rw [hop_c] at hw_op
  obtain ⟨htrieRoot, hsel_le, hresolve, hargs_wf⟩ := hw_op
  have hqRep_le : qRep ≤ p.maxCount := by
    have := maxCount_ge (List.getElem_mem hi)
    rw [hop_c] at this; exact this
  have hs1 := run_lblS1Repeat hwf xIn hlen hwork hcount yAssign hi hop_c st hr1 hbase hlib
  dsimp only at hs1
  rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
    show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at hs1
  have h260w2 : 260 * (k + 15) ^ 2 ≤ (k + 15) ^ 5 := by
    have h260 : 260 ≤ (k + 15) ^ 3 := by
      calc 260 ≤ 15 * 15 * 15 := by decide
        _ ≤ (k + 15) * (k + 15) * (k + 15) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ = (k + 15) ^ 3 := by ring
    calc 260 * (k + 15) ^ 2 ≤ (k + 15) ^ 3 * (k + 15) ^ 2 := Nat.mul_le_mul_right _ h260
      _ = (k + 15) ^ 5 := by ring
  have h45w3 : 45 * (k + 15) ^ 3 ≤ (k + 15) ^ 5 := by
    have h45 : 45 ≤ (k + 15) ^ 2 := by
      calc 45 ≤ 15 * 15 := by decide
        _ ≤ (k + 15) * (k + 15) := Nat.mul_le_mul (by omega) (by omega)
        _ = (k + 15) ^ 2 := by ring
    calc 45 * (k + 15) ^ 3 ≤ (k + 15) ^ 2 * (k + 15) ^ 3 := Nat.mul_le_mul_right _ h45
      _ = (k + 15) ^ 5 := by ring
  have h3w2 : 3 ≤ (k + 15) ^ 2 := le_trans (by omega) (sym_w_le_w2 k)
  cases hq0 : qRep with
  | zero =>
    rw [if_pos hq0] at hs1
    obtain ⟨st1, dh1, hdh1, hf0_1, hf1_1, hr1_1, hr2_1, hbase_1, hlib_1, hsim1⟩ := hs1
    have heval_0 : op.eval p.lib p.trie st.base = true := by
      dsimp only [op]; rw [hop_c, hq0]
      simp only [SymOp.eval, evalRepeat]
      cases p.lib[evalTrie p.trie trieRoot _]? <;> simp
    have hfin := run_lblOpDispatch_mid23 xIn hlen hwork yAssign hi st1 acc dh1 hdh1
      (hf0_1.trans hf0) (by rw [hf1_1, hbase_1, heval_0]) hr1_1 hr2_1
      (by rw [hbase_1, hbase]) hlib_1
    dsimp only at hfin
    rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
      show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at hfin
    let stOut : SymTMState := SymTMState.mk
      (Function.update st1.flags 0 (!(acc && op.eval p.lib p.trie st1.base)))
      (Function.update (Function.update (Function.update st1.regs 1 (i + 1)) 6 (i + 1)) 6 0)
      st1.base st1.lib
    have htot := (hpre_3.trans hsim1).trans hfin
    refine ⟨stOut, by simp [stOut, Function.update, hbase_1], by simp [stOut, Function.update],
      hbase_1, hlib_1, htot.mono ?_⟩
    clear hpre_3 hsim1 hfin htot
    have h3_w5 : 3 ≤ (k + 15) ^ 5 := le_trans h3w2 (sym_w_pows_le_w5 k).2.1
    have h45_w5 : 1 * (45 * (k + 15) ^ 3) ≤ (k + 15) ^ 5 := by
      rw [one_mul]; exact h45w3
    have h250_w5 : 250 * (k + 15) ^ 2 ≤ (k + 15) ^ 5 :=
      le_trans (Nat.mul_le_mul_right _ (by decide : 250 ≤ 260)) h260w2
    have hsum := Nat.add_le_add (Nat.add_le_add h3_w5 h45_w5) h250_w5
    rw [show (k + 15) ^ 5 + (k + 15) ^ 5 + (k + 15) ^ 5 = 3 * (k + 15) ^ 5 by ring] at hsum
    clear * - hsum hq0
    subst hq0
    omega
  | succ q' =>
    rw [if_neg (by omega)] at hs1
    obtain ⟨st1, hf0_1, hf1_1, hf2_1, hr1_1, hr2_1, hr3_1, hr5_1, hbase_1, hlib_1,
      ⟨hckt, hnumIn⟩, hsim1⟩ := hs1
    set selBits := List.ofFn (fun j : Fin selLen => st.base.getD (selOff + j.val) false)
    set cktIdx := evalTrie p.trie trieRoot selBits
    have hrep := run_repeatLoop hwf xIn hlen hwork hcount yAssign (i := i) (cktIdx := cktIdx)
      (count := qRep) (isXor := false) (r := 0) true hi hckt
      (by simpa [hop_c, symOpArgs, selBits, cktIdx, List.getD_eq_getElem?_getD] using hnumIn.symm)
      (by simpa [hop_c, symOpArgs] using hargs_wf)
      hqRep_le (by omega) st1 hf1_1 hf2_1 hr1_1 (by rw [hr2_1, Nat.sub_zero]) hr3_1
      hr5_1 (by rw [hbase_1, hbase]) hlib_1
    dsimp only at hrep
    rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
      show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at hrep
    obtain ⟨st2, dh2, hdh2, hf0_2, hf1_2, hr1_2, hr2_2, hbase_2, hlib_2, hsim_rep⟩ := hrep
    have heval_eq : st2.flags 1 = op.eval p.lib p.trie st.base := by
      rw [hf1_2]; dsimp only [op]; rw [hop_c]
      simp only [SymOp.eval, evalRepeat, List.getElem?_eq_getElem hckt, List.drop_zero,
        symOpArgs, hbase_1, selBits, cktIdx, Bool.not_false]
    have hfin := run_lblOpDispatch_mid23 xIn hlen hwork yAssign hi st2 acc dh2 hdh2
      ((hf0_2.trans hf0_1).trans hf0) (by rw [heval_eq, hbase_2, hbase_1]) hr1_2 hr2_2
      (by rw [hbase_2, hbase_1, hbase]) hlib_2
    dsimp only at hfin
    rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
      show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at hfin
    let stOut : SymTMState := SymTMState.mk
      (Function.update st2.flags 0 (!(acc && op.eval p.lib p.trie st2.base)))
      (Function.update (Function.update (Function.update st2.regs 1 (i + 1)) 6 (i + 1)) 6 0)
      st2.base st2.lib
    have htot := ((hpre_3.trans hsim1).trans hsim_rep).trans hfin
    refine ⟨stOut, by simp [stOut, Function.update, hbase_2, hbase_1],
      by simp [stOut, Function.update], by simp [stOut, hbase_2, hbase_1], hlib_2, htot.mono ?_⟩
    have hq_mul : (qRep - 0) * (40 * (k + 15) ^ 4) ≤ 40 * (k + 15) ^ 5 := by
      have h1 : qRep - 0 ≤ k + 15 := by omega
      have h2 := Nat.mul_le_mul_right (40 * (k + 15) ^ 4) h1
      have h3 : (k + 15) * (40 * (k + 15) ^ 4) = 40 * (k + 15) ^ 5 := by ring
      omega
    clear hpre_3 hsim1 hsim_rep hfin htot
    have h3_w5 : 3 ≤ (k + 15) ^ 5 := le_trans h3w2 (sym_w_pows_le_w5 k).2.1
    have h42_w5 : 42 * (k + 15) ^ 3 ≤ (k + 15) ^ 5 :=
      le_trans (Nat.mul_le_mul_right _ (by decide : 42 ≤ 45)) h45w3
    have h250_w5 : 250 * (k + 15) ^ 2 ≤ (k + 15) ^ 5 :=
      le_trans (Nat.mul_le_mul_right _ (by decide : 250 ≤ 260)) h260w2
    have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h3_w5 h42_w5) hq_mul) h250_w5
    rw [show (k + 15) ^ 5 + (k + 15) ^ 5 + 40 * (k + 15) ^ 5 + (k + 15) ^ 5 =
      43 * (k + 15) ^ 5 by ring] at hsum
    clear * - hsum hq0
    subst hq0
    omega

private lemma run_lblOpDispatch_step {k : ℕ} {p : SymbolicTermProg}
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (hcount : p.maxCount ≤ k) (yAssign : ℕ → Bool) {i : ℕ} (hi : i < p.ops.length)
    (st : SymTMState) (acc : Bool) (hf0 : st.flags 0 = !acc) (hr1 : st.regs 1 = i)
    (hbase : st.base.length = p.numIn + p.numHid) (hlib : st.lib = []) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let op := p.ops[i]'hi
    ∃ st' : SymTMState,
      st'.flags 0 = !(acc && op.eval p.lib p.trie st.base) ∧
        st'.regs 1 = i + 1 ∧ st'.base = st.base ∧ st'.lib = [] ∧
        Simulates d k prog xData yAssign
          ⟨23 * microStride, 1 + symOpPos l p i, 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st.toBlocks l false none none))⟩
          ⟨23 * microStride, 1 + symOpPos l p (i + 1), 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st'.toBlocks l false none none))⟩
          (48 * (k + 15) ^ 5) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  set op := p.ops[i]'hi
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have hwh : 1 + p.numHid ≤ k + 1 := by omega
  have hops_le : p.ops.length ≤ k := sym_opsLen_le_d hlen
  have hlib_le := sym_libLen_le_d hlen
  have hpos_end : symOpPos l p (i + 1) + 1 ≤ d :=
    symOpPos_le_d (k := k) (p := p) (xIn := xIn) (i + 1)
  rw [symOpPos_succ hi] at hpos_end
  have hop_len_ge := symOpLen_ge l op
  have hk_work : ∀ (s : SymTMState) {b : ℕ},
      s.base.length ≤ p.numIn + p.numHid → s.lib = [] →
      b ≤ (s.toBlocks l false none none).length → blockStart (s.toBlocks l false none none) b ≤ k :=
    fun s {b} hb hl hbi => blockStart_toBlocks_le_work hwork hb (by simp [hl]) false none none hbi
  have hop_len_pos : 0 < symOpLen (Nat.clog 2 (k + 2)) (p.ops[i]'hi) := by
    dsimp only [op, l] at hop_len_ge; omega
  have hop_in_d : symOpPos l p i + 2 ≤ d := by
    dsimp only [op] at hop_len_ge; omega
  have hwt_kh : 0 < k + 1 := by omega
  have h23 := run_branchData
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 23) (onZero := 167) (onOne := 24) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
    (pos := symOpPos l p i) (by omega) (1 + p.numHid) 0 hwt_kh
    (symTapeOfList k (flattenBlocks (st.toBlocks l false none none)))
  have hbit0 : xData (symOpPos l p i) = true := by
    dsimp only [xData]
    rw [← Nat.add_zero (symOpPos l p i), symData_ops_op k p xIn hi hop_len_pos]
    cases h_op : p.ops[i]'hi <;> simp [encodeSymOp]
  dsimp only at h23
  rw [hbit0] at h23; simp only [↓reduceIte] at h23
  have h24 := run_moveDataRight1
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 24) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl (pos := symOpPos l p i) (by omega)
    (1 + p.numHid) 0 hwt_kh (symTapeOfList k (flattenBlocks (st.toBlocks l false none none)))
  have h25 := run_branchData
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 25) (onZero := 26) (onOne := 33) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
    (pos := symOpPos l p i + 1) (by omega) (1 + p.numHid) 0 hwt_kh
    (symTapeOfList k (flattenBlocks (st.toBlocks l false none none)))
  cases hop_c : p.ops[i]'hi with
  | repeatBlock count isXor cktIdx args =>
    have hbit1 : xData (symOpPos l p i + 1) = false := by
      dsimp only [xData]
      rw [symData_ops_op k p xIn hi (by rw [hop_c]; simp [symOpLen]; omega), hop_c]
      rfl
    dsimp only at h25
    rw [hbit1] at h25; simp only [Bool.false_eq_true, ↓reduceIte] at h25
    have hpre_3 := (h23.trans h24).trans h25
    rw [show (1 + 1 + 1 : ℕ) = 3 from rfl] at hpre_3
    simpa only [op, hop_c] using
      run_lblOpDispatch_repeatBlock hwf xIn hlen hwork hcount yAssign hi hop_c st acc hf0 hr1
        hbase hlib hpre_3
  | s1Repeat trieRoot selOff selLen qRep argSpecs =>
    have hbit1 : xData (symOpPos l p i + 1) = true := by
      dsimp only [xData]
      rw [symData_ops_op k p xIn hi (by rw [hop_c]; simp [symOpLen]; omega), hop_c]
      rfl
    dsimp only at h25
    rw [hbit1] at h25; simp only [↓reduceIte] at h25
    have hpre_3 := (h23.trans h24).trans h25
    rw [show (1 + 1 + 1 : ℕ) = 3 from rfl] at hpre_3
    simpa only [op, hop_c] using
      run_lblOpDispatch_s1Repeat hwf xIn hlen hwork hcount yAssign hi hop_c st acc hf0 hr1
        hbase hlib hpre_3

private lemma run_lblOpDispatch_loop {k : ℕ} {p : SymbolicTermProg}
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (hcount : p.maxCount ≤ k) (yAssign : ℕ → Bool) {i : ℕ} (hi : i ≤ p.ops.length)
    (st : SymTMState) (acc : Bool) (hf0 : st.flags 0 = !acc) (hr1 : st.regs 1 = i)
    (hbase : st.base.length = p.numIn + p.numHid) (hlib : st.lib = []) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let finalAcc := (p.ops.drop i).foldl
      (fun a op => a && op.eval p.lib p.trie st.base) acc
    ∃ st' : SymTMState,
      st'.flags 0 = !finalAcc ∧ st'.regs 1 = p.ops.length ∧
        st'.base = st.base ∧ st'.lib = [] ∧
        Simulates d k prog xData yAssign
          ⟨23 * microStride, 1 + symOpPos l p i, 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st.toBlocks l false none none))⟩
          ⟨23 * microStride, 1 + symOpPos l p p.ops.length, 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st'.toBlocks l false none none))⟩
          ((p.ops.length - i) * (48 * (k + 15) ^ 5)) := by
  set rem := p.ops.length - i
  have hrem_eq : i + rem = p.ops.length := by omega
  clear_value rem
  induction rem generalizing i st acc with
  | zero =>
    have hi_eq : i = p.ops.length := by omega
    subst hi_eq
    rw [List.drop_length, List.foldl_nil, Nat.zero_mul]
    exact ⟨st, hf0, hr1, rfl, hlib, Simulates.refl _⟩
  | succ rem' ih =>
    have hi_lt : i < p.ops.length := by omega
    have hstep := run_lblOpDispatch_step hwf xIn hlen hwork hcount yAssign hi_lt st acc hf0 hr1
      hbase hlib
    obtain ⟨st1, hf0_1, hr1_1, hbase_1, hlib_1, hsim1⟩ := hstep
    let acc1 := acc && (p.ops[i]'hi_lt).eval p.lib p.trie st.base
    have hih := ih (i := i + 1) (st := st1) (acc := acc1) (hi := by omega)
      (hf0 := hf0_1) (hr1 := hr1_1) (hbase := by rw [hbase_1, hbase])
      (hlib := hlib_1) (hrem_eq := by omega)
    obtain ⟨st', hf0', hr1', hbase', hlib', hsim_ih⟩ := hih
    have hdrop : p.ops.drop i = (p.ops[i]'hi_lt) :: p.ops.drop (i + 1) :=
      List.drop_eq_getElem_cons hi_lt
    have hfold_eq : (p.ops.drop (i + 1)).foldl
        (fun a op => a && op.eval p.lib p.trie st1.base) acc1 =
        (p.ops.drop i).foldl (fun a op => a && op.eval p.lib p.trie st.base) acc := by
      rw [hdrop, List.foldl_cons, hbase_1]
    rw [hfold_eq] at hf0'
    refine ⟨st', hf0', hr1', hbase'.trans hbase_1, hlib', (hsim1.trans hsim_ih).mono ?_⟩
    have hmul : (rem' + 1) * (48 * (k + 15) ^ 5) =
        48 * (k + 15) ^ 5 + rem' * (48 * (k + 15) ^ 5) := by ring
    omega

/-! ### Part 4F.6: Finish (`167..169`) & Full Evaluation -/

private lemma run_symProg_eval {k : ℕ} {p : SymbolicTermProg}
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (hcount : p.maxCount ≤ k) (mask : Fin (2 ^ p.numHid)) {fuel : ℕ}
    (hfuel : 50 * (k + 15) ^ 6 + 1 ≤ fuel) :
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let yAssign : ℕ → Bool := fun j => if j < p.numHid then mask.val.testBit j else false
    qRunVM vSymTM d k prog xData yAssign fuel ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩ =
      p.eval xIn (fun j => mask.val.testBit j.val) := by
  set l := Nat.clog 2 (k + 2)
  set data := encodeSymData k p xIn
  set d := data.length
  set prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
  set xData : ℕ → Bool := fun j => data.getD j false
  set yAssign : ℕ → Bool := fun j => if j < p.numHid then mask.val.testBit j else false
  set zHid : Fin p.numHid → Bool := fun j => mask.val.testBit j.val
  have htot : symHdrLen k + d ≤ k := by dsimp only [d, data]; rw [encodeSymData_length]; exact hlen
  have hd_le : d ≤ k := by
    dsimp only [d, data]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have hops_le : p.ops.length ≤ k := sym_opsLen_le_d hlen
  have hinit := run_symProg_init xIn hlen hwork mask
  let stInit : SymTMState := ⟨fun _ => false, fun _ => 0, List.ofFn xIn ++ List.ofFn zHid, []⟩
  have hops0_eq : (l + 1) + l + (2 * p.numIn + 1) +
      (encodeTrie l p.trie).length + (encodeLib l p.lib).length = symOpPos l p 0 := by
    simp only [symOpPos, symOpsPos, symPosL, symPosT, prefixSumLen_zero, Nat.add_zero]
  dsimp only at hinit
  rw [hops0_eq] at hinit
  have hloop := run_lblOpDispatch_loop hwf xIn hlen hwork hcount yAssign (i := 0) (Nat.zero_le _)
    stInit true (by simp [stInit]) rfl (by simp [stInit, List.length_ofFn]) rfl
  obtain ⟨stEnd, hf0_end, _, hbase_end, hlib_end, hsim_loop⟩ := hloop
  have heval_eq : stEnd.flags 0 = !(p.eval xIn zHid) := by
    rw [hf0_end]; simp [SymbolicTermProg.eval, stInit]
  have hpos_end : symOpPos l p p.ops.length + 1 ≤ d :=
    symOpPos_le_d (k := k) (p := p) (xIn := xIn) p.ops.length
  have h23 := run_branchData
    (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 23) (onZero := 167) (onOne := 24) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
    (pos := symOpPos l p p.ops.length) (by omega) (1 + p.numHid) 0 (by omega)
    (symTapeOfList k (flattenBlocks (stEnd.toBlocks l false none none)))
  dsimp only [xData, data, l] at h23
  simp only [symData_ops_end k p xIn, Bool.false_eq_true, ↓reduceIte] at h23
  have h167 := run_branchFlag
    (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 167) (onZero := 168) (onOne := 169) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) (f := 0) rfl l stEnd
    false none none (1 + symOpPos l p p.ops.length) (1 + p.numHid)
  have hsim_pre := (hinit.trans hsim_loop).trans (h23.trans h167)
  have hbound : 100 * (p.numHid + 4) * (k + 15) +
      (p.ops.length - 0) * (48 * (k + 15) ^ 5) + (1 + (2 * 0 + 3)) ≤ 50 * (k + 15) ^ 6 := by
    have hm1 : 100 * (p.numHid + 4) * (k + 15) ≤ 100 * (k + 15) ^ 2 := by
      have : p.numHid + 4 ≤ k + 15 := by omega
      have h1 := Nat.mul_le_mul_right (k + 15) (Nat.mul_le_mul_left 100 this)
      have h2 : 100 * (k + 15) * (k + 15) = 100 * (k + 15) ^ 2 := by ring
      omega
    have hm2 : (p.ops.length - 0) * (48 * (k + 15) ^ 5) ≤ 48 * (k + 15) ^ 6 := by
      have : p.ops.length - 0 ≤ k + 15 := by omega
      have h1 := Nat.mul_le_mul_right (48 * (k + 15) ^ 5) this
      have h2 : (k + 15) * (48 * (k + 15) ^ 5) = 48 * (k + 15) ^ 6 := by ring
      omega
    have hpow2 : 100 * (k + 15) ^ 2 + 4 ≤ 2 * (k + 15) ^ 6 := by
      have h1 : (k + 15) ^ 2 ≤ (k + 15) ^ 6 := by
        calc (k + 15) ^ 2 = (k + 15) ^ 2 * 1 := (Nat.mul_one _).symm
          _ ≤ (k + 15) ^ 2 * (k + 15) ^ 4 :=
            Nat.mul_le_mul_left _ (Nat.one_le_pow 4 _ (by omega))
          _ = (k + 15) ^ 6 := by ring
      have h2 : 15 ^ 4 * (k + 15) ^ 2 ≤ (k + 15) ^ 6 := by
        calc 15 ^ 4 * (k + 15) ^ 2 ≤ (k + 15) ^ 4 * (k + 15) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 4)
          _ = (k + 15) ^ 6 := by ring
      have hv : 1 ≤ (k + 15) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      omega
    omega
  rw [heval_eq] at hsim_pre
  cases hev : p.eval xIn zHid
  · rw [hev] at hsim_pre; simp only [Bool.not_false, ↓reduceIte] at hsim_pre
    exact qRunVM_of_Simulates_haltReject htot xData yAssign (hsim_pre.mono hbound)
      (by rw [symProgLen_eq]; decide) rfl (by omega)
  · rw [hev] at hsim_pre
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsim_pre
    exact qRunVM_of_Simulates_haltAccept htot xData yAssign (hsim_pre.mono hbound)
      (by rw [symProgLen_eq]; decide) rfl (by omega)

/-! ### Part 4G: Polynomial Time Bound & Main `qLang` / `qRunVM` Simulation Theorems -/

private lemma sym_pow6_le_two_pow : ∀ k : ℕ, 100 ≤ k → 20000 * k ^ 6 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h10 : 10 * (m + 1) ≤ 11 * m := by omega
    have hpow : (10 * (m + 1)) ^ 6 ≤ (11 * m) ^ 6 := Nat.pow_le_pow_left h10 6
    have h6 : 10 ^ 6 * (m + 1) ^ 6 ≤ (2 * 10 ^ 6) * m ^ 6 := by
      calc 10 ^ 6 * (m + 1) ^ 6 = (10 * (m + 1)) ^ 6 := by ring
        _ ≤ (11 * m) ^ 6 := hpow
        _ = 11 ^ 6 * m ^ 6 := by ring
        _ ≤ (2 * 10 ^ 6) * m ^ 6 := Nat.mul_le_mul_right _ (by decide)
    have hm_step : (m + 1) ^ 6 ≤ 2 * m ^ 6 := by
      have h6' : 10 ^ 6 * (m + 1) ^ 6 ≤ 10 ^ 6 * (2 * m ^ 6) := by
        calc 10 ^ 6 * (m + 1) ^ 6 ≤ (2 * 10 ^ 6) * m ^ 6 := h6
          _ = 10 ^ 6 * (2 * m ^ 6) := by ring
      exact Nat.le_of_mul_le_mul_left h6' (by decide)
    calc 20000 * (m + 1) ^ 6 ≤ 20000 * (2 * m ^ 6) := Nat.mul_le_mul_left _ hm_step
      _ = 2 * (20000 * m ^ 6) := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private lemma sym_time_le_two_pow {k : ℕ} {p : SymbolicTermProg}
    (hlen : symTotalLen p k ≤ k) :
    50 * (k + 15) ^ 6 + 1 ≤ 2 ^ k := by
  have hk100 : 100 ≤ k := by
    have hv : 100 ≤ vSymTM := by unfold vSymTM; rw [symProgLen_eq]; unfold microStride; decide
    have h1 : vSymTM ≤ symHdrLen k := by
      unfold symHdrLen; dsimp only
      have hmul : 48 * vSymTM ≤ 48 * vSymTM * (8 + Nat.clog 2 (k + 2)) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h2 : symHdrLen k ≤ symTotalLen p k := by unfold symTotalLen; omega
    omega
  have hk15 : k + 15 ≤ 2 * k := by omega
  have hpow : (k + 15) ^ 6 ≤ (2 * k) ^ 6 := Nat.pow_le_pow_left hk15 6
  have hmul : 50 * (k + 15) ^ 6 + 1 ≤ 20000 * k ^ 6 := by
    have h2 : (2 * k) ^ 6 = 64 * k ^ 6 := by ring
    have h3 : 1 ≤ k ^ 6 := Nat.one_le_pow 6 k (by omega)
    calc 50 * (k + 15) ^ 6 + 1 ≤ 50 * (2 * k) ^ 6 + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 50 hpow) 1
      _ = 3200 * k ^ 6 + 1 := by rw [h2]; ring
      _ ≤ 20000 * k ^ 6 := by omega
  exact le_trans hmul (sym_pow6_le_two_pow k hk100)

private lemma sym_foldl_xor_eq_decide_sum {α : Type*} (f : α → Bool) :
    ∀ xs : List α,
      xs.foldl (fun acc a => Bool.xor acc (f a)) false =
        decide ((xs.map (fun a => if f a then (1 : ZMod 2) else 0)).sum = 1) := by
  intro xs
  suffices h : ∀ (init : Bool) (ys : List α),
      ys.foldl (fun acc a => Bool.xor acc (f a)) init =
        Bool.xor init
          (decide ((ys.map (fun a => if f a then (1 : ZMod 2) else 0)).sum = 1)) by
    simpa using h false xs
  intro init ys
  induction ys generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    generalize hs : (ys.map (fun a => if f a then (1 : ZMod 2) else 0)).sum = s
    fin_cases s <;> cases init <;> cases f y <;> decide

private lemma sym_finPow2_testBit_bijective (n : ℕ) :
    Function.Bijective (fun (m : Fin (2 ^ n)) (j : Fin n) => m.val.testBit j.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_fin]⟩
  intro m1 m2 hm
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact congrFun hm ⟨i, hi⟩
  · have hm1 : m1.val < 2 ^ n := m1.isLt
    have hm2 : m2.val < 2 ^ n := m2.isLt
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm1 (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm2 (Nat.pow_le_pow_right (by decide) (by omega)))]

private lemma encodeSymProgBit_of_ge {k d h : ℕ} {data : List Bool} {idx : ℕ}
    (hidx : symHdrLen k ≤ idx) :
    encodeSymProgBit k d h data idx =
      if idx < symHdrLen k + d then data.getD (idx - symHdrLen k) false else false := by
  have hl3 : 3 * Nat.clog 2 (k + 2) ≤ symHdrLen k := by unfold symHdrLen; dsimp only; omega
  have h1 : ¬ idx < Nat.clog 2 (k + 2) := by omega
  have h2 : ¬ idx < 2 * Nat.clog 2 (k + 2) := by omega
  have h3 : ¬ idx < 3 * Nat.clog 2 (k + 2) := by omega
  have h4 : ¬ idx < symHdrLen k := by omega
  change (if idx < Nat.clog 2 (k + 2) then _ else if idx < 2 * Nat.clog 2 (k + 2) then _
    else if idx < 3 * Nat.clog 2 (k + 2) then _ else if idx < symHdrLen k then _
    else if idx < symHdrLen k + d then data.getD (idx - symHdrLen k) false else false) = _
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]

/-- Running the symbolic `Q_k` evaluator TM on `encodeSymTermProgForQk k p xIn` and hidden
assignment `mask` computes `p.eval xIn (fun j => mask.val.testBit j.val)`. -/
theorem qRunVM_encodeSymTermProgForQk {k : ℕ} (p : SymbolicTermProg)
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (hcount : p.maxCount ≤ k) (mask : Fin (2 ^ p.numHid)) :
    let x := encodeSymTermProgForQk k p xIn
    let d := (encodeSymData k p xIn).length
    let hdr := symHdrLen k
    let xData : ℕ → Bool := fun j =>
      if _hj : j < d then if htot : hdr + j < k then x ⟨hdr + j, htot⟩ else false else false
    let yAssign : ℕ → Bool := fun j => if j < p.numHid then mask.val.testBit j else false
    qRunVM vSymTM d k x xData yAssign (2 ^ k) ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩ =
      p.eval xIn (fun j => mask.val.testBit j.val) := by
  intro x d hdr xData yAssign
  have htot : hdr + d ≤ k := by
    dsimp only [hdr, d]; rw [encodeSymData_length]; exact hlen
  have hxData_eq : xData = fun j => (encodeSymData k p xIn).getD j false := by
    funext j
    dsimp only [xData]
    by_cases hj : j < d
    · have hlt_k : hdr + j < k := by omega
      rw [dif_pos hj, dif_pos hlt_k,
        show x ⟨hdr + j, hlt_k⟩ =
          encodeSymProgBit k d p.numHid (encodeSymData k p xIn) (symHdrLen k + j) from rfl,
        encodeSymProgBit_of_ge (Nat.le_add_right _ _), if_pos (Nat.add_lt_add_left hj _),
        Nat.add_sub_cancel_left]
    · rw [dif_neg hj, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  rw [hxData_eq]
  exact run_symProg_eval hwf xIn hlen hwork hcount mask (sym_time_le_two_pow hlen)

/-- Main theorem: `qLang k (encodeSymTermProgForQk k p xIn) = decide (p.parity xIn = 1)`. -/
theorem qLang_encodeSymTermProgForQk {k : ℕ} (p : SymbolicTermProg)
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (hcount : p.maxCount ≤ k) :
    qLang k (encodeSymTermProgForQk k p xIn) = decide (p.parity xIn = 1) := by
  set x := encodeSymTermProgForQk k p xIn
  set d := (encodeSymData k p xIn).length
  set hdr := symHdrLen k
  have htot : hdr + d ≤ k := by
    dsimp only [hdr, d]; rw [encodeSymData_length]; exact hlen
  have h100 : 100 ≤ k := by
    have hv : 100 ≤ vSymTM := by unfold vSymTM; rw [symProgLen_eq]; unfold microStride; decide
    have h1 : vSymTM ≤ symHdrLen k := by
      unfold symHdrLen; dsimp only
      have hmul : 48 * vSymTM ≤ 48 * vSymTM * (8 + Nat.clog 2 (k + 2)) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h2 : symHdrLen k ≤ symTotalLen p k := by unfold symTotalLen; omega
    omega
  have hk2 : ¬ k < 2 := by omega
  have hd_le : d ≤ k := by omega
  have hh_le : p.numHid ≤ k := by
    have := sym_numInHid_lt_pow hwork; omega
  have hv_ge : 1 ≤ vSymTM := by unfold vSymTM; rw [symProgLen_eq]; unfold microStride; decide
  have hv_le : vSymTM ≤ k := by
    have h1 : vSymTM ≤ symHdrLen k := by
      unfold symHdrLen; dsimp only
      have hmul : 48 * vSymTM ≤ 48 * vSymTM * (8 + Nat.clog 2 (k + 2)) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h2 : symHdrLen k ≤ symTotalLen p k := by unfold symTotalLen; omega
    omega
  have hread' := readFinBE_encodeSymProgBit (k := k) (d := d) (h := p.numHid)
    (data := encodeSymData k p xIn) hh_le htot
  have hpad : (List.finRange k).all
      (fun i => if hdr + d ≤ i.val then !x i else true) = true := by
    rw [List.all_eq_true]
    intro i _
    by_cases hi : hdr + d ≤ i.val
    · have hi' : symHdrLen k + d ≤ i.val := hi
      rw [if_pos hi,
        show x i = encodeSymProgBit k d p.numHid (encodeSymData k p xIn) i.val from rfl,
        encodeSymProgBit_of_ge (by omega)]
      simp only [if_neg (show ¬ i.val < symHdrLen k + d by omega), Bool.not_false]
    · simp [hi]
  unfold qLang
  rw [if_neg hk2]
  dsimp only
  have hx_eq : (fun idx : Fin k => encodeSymProgBit k d p.numHid (encodeSymData k p xIn) idx.val) =
      x := rfl
  rw [hx_eq] at hread'
  rw [hread'.1, hread'.2.1, hread'.2.2]
  change (if 1 ≤ vSymTM ∧ vSymTM ≤ k ∧ d ≤ k ∧ p.numHid ≤ k ∧ hdr + d ≤ k ∧
      (List.finRange k).all (fun i => if hdr + d ≤ i.val then !x i else true) then _ else _) = _
  rw [if_pos ⟨hv_ge, hv_le, hd_le, hh_le, htot, hpad⟩]
  have hfold : (List.finRange (2 ^ p.numHid)).foldl (fun acc mask =>
      Bool.xor acc (qRunVM vSymTM d k x (fun j =>
        if _hj : j < d then
          if htot' : 3 * Nat.clog 2 (k + 2) + 48 * vSymTM * (8 + Nat.clog 2 (k + 2)) + j < k then
            x ⟨3 * Nat.clog 2 (k + 2) + 48 * vSymTM * (8 + Nat.clog 2 (k + 2)) + j, htot'⟩
          else false
        else false)
        (fun j => if j < p.numHid then mask.val.testBit j else false)
        (2 ^ k) ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩)) false =
      (List.finRange (2 ^ p.numHid)).foldl (fun acc mask =>
        Bool.xor acc (p.eval xIn (fun j => mask.val.testBit j.val))) false := by
    refine congr_arg (fun fn => List.foldl fn false (List.finRange (2 ^ p.numHid))) ?_
    funext acc mask
    congr 1
    exact qRunVM_encodeSymTermProgForQk p hwf xIn hlen hwork hcount mask
  rw [hfold, sym_foldl_xor_eq_decide_sum]
  congr 1
  have hsum_fin : ((List.finRange (2 ^ p.numHid)).map
      (fun mask => if p.eval xIn (fun j => mask.val.testBit j.val) then (1 : ZMod 2) else 0)).sum =
      ∑ mask : Fin (2 ^ p.numHid),
        if p.eval xIn (fun j => mask.val.testBit j.val) then (1 : ZMod 2) else 0 := by
    rw [← Fin.sum_univ_def]
  rw [hsum_fin]
  have hbij := sym_finPow2_testBit_bijective p.numHid
  have hsum_eq : (∑ mask : Fin (2 ^ p.numHid),
      if p.eval xIn (fun j => mask.val.testBit j.val) then (1 : ZMod 2) else 0) =
      p.parity xIn := by
    unfold SymbolicTermProg.parity
    exact Fintype.sum_bijective (fun (m : Fin (2 ^ p.numHid)) (j : Fin p.numHid) =>
      m.val.testBit j.val) hbij _ _ (fun _ => rfl)
  rw [hsum_eq]

end Superlinear.CompressionBridge
