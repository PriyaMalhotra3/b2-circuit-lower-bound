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

/-!
# Compact Symbolic `Q_k` Evaluator TM: Loops (`compression.md §8`, `proof.md §Diag 4`)

Part 4F.4 of the compact symbolic `Q_k` evaluator: `s1Repeat`, `lblArgsLoop`,
`lblGatesLoop`, and `lblRepeatLoop` simulations. Continued in `SymbolicQkEvaluatorTM`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### Part 4F.4: `s1Repeat`, `lblArgsLoop`, `lblGatesLoop`, `lblRepeatLoop` -/

private lemma run_skipTrieNodeLoop {k : ℕ} {p : SymbolicTermProg}
    (xIn : Fin p.numIn → Bool) (hlen : symTotalLen p k ≤ k) (yAssign : ℕ → Bool)
    (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk7 : blockStart (st.toBlocks (Nat.clog 2 (k + 2)) t bm lm) 7 ≤ k)
    {wh nodeIdx rem : ℕ} (hwh : wh ≤ k + 1)
    (hrem : rem ≤ nodeIdx) (hnd : nodeIdx ≤ p.trie.length)
    (hr6 : st.regs 6 = rem) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let st' : SymTMState := { st with regs := Function.update st.regs 6 0 }
    Simulates d k prog xData yAssign
      ⟨45 * microStride, 1 + (symPosT l p.numIn + (nodeIdx - rem) * (2 * l + 2)), wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨49 * microStride, 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2)), wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      ((rem + 1) * (20 * (k + 15))) := by
  set l := Nat.clog 2 (k + 2)
  have htot : symHdrLen k + (encodeSymData k p xIn).length ≤ k := by
    rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hpow_k : k < 2 ^ l := by
    have := Nat.le_pow_clog (by decide : 1 < 2) (k + 2); dsimp only [l]; omega
  have htrie_le := sym_trieLen_le_d hlen
  change blockStart (st.toBlocks l t bm lm) 7 ≤ k at hk7
  have hd_pos_end :
      symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1 ≤ (encodeSymData k p xIn).length := by
    rw [encodeSymData_length]; unfold symDataLen symPosT
    have hm : nodeIdx * (2 * l + 2) ≤ p.trie.length * (2 * l + 2) := Nat.mul_le_mul_right _ hnd
    dsimp only [l] at hm ⊢; omega
  induction rem generalizing st with
  | zero =>
    have hst_eq : ({ st with regs := Function.update st.regs 6 0 } : SymTMState) = st :=
      symTMState_eq_iff _ _ rfl (by simp [Function.update_eq_self_iff, hr6]) rfl rfl
    have hbr := run_branchRegZero
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 45) (onZero := 49) (onNonZero := 46) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) 6 rfl
      (dh := 1 + (symPosT l p.numIn + (nodeIdx - 0) * (2 * l + 2))) hl1 st t bm lm
      (by simpa [show regBlock 6 + 1 = 7 by decide] using hk7)
      (by rw [Nat.sub_zero]; omega) wh hwh
    dsimp only at hbr ⊢
    rw [hr6, Nat.zero_mod, if_pos rfl] at hbr
    rw [hst_eq, Nat.sub_zero]
    refine hbr.mono ?_
    have hk6 : blockStart (st.toBlocks l t bm lm) (regBlock 6) ≤ k :=
      le_trans (blockStart_mono (by rw [show regBlock 6 = 6 by decide]; decide)) hk7
    rw [show regBlock 6 = 6 by decide] at hk6 ⊢
    omega
  | succ rem' ih =>
    have hk7_op : blockStart (st.toBlocks l t bm lm) (regBlock 6 + 1) ≤ k := by
      simpa [show regBlock 6 + 1 = 7 by decide] using hk7
    have hpos_cur : symPosT l p.numIn + (nodeIdx - (rem' + 1)) * (2 * l + 2) + (2 * l + 2) ≤
        (encodeSymData k p xIn).length := by
      have hm1 : nodeIdx - (rem' + 1) + 1 ≤ nodeIdx := by omega
      have hmul : (nodeIdx - (rem' + 1) + 1) * (2 * l + 2) ≤ nodeIdx * (2 * l + 2) :=
        Nat.mul_le_mul_right _ hm1
      have hsucc : (nodeIdx - (rem' + 1) + 1) * (2 * l + 2) =
          (nodeIdx - (rem' + 1)) * (2 * l + 2) + (2 * l + 2) := Nat.add_one_mul _ _
      omega
    have hbr := run_branchRegZero
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 45) (onZero := 49) (onNonZero := 46) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) 6 rfl
      (dh := 1 + (symPosT l p.numIn + (nodeIdx - (rem' + 1)) * (2 * l + 2))) hl1 st t bm lm
      hk7_op (by omega) wh hwh
    have hr6_pow : rem' + 1 < 2 ^ l := by omega
    have hr6_mod : st.regs 6 % 2 ^ l = rem' + 1 := by rw [hr6]; exact Nat.mod_eq_of_lt hr6_pow
    dsimp only at hbr
    rw [if_neg (by omega)] at hbr
    have hdec := run_decReg
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 46) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) 6 rfl
      (dh := 1 + (symPosT l p.numIn + (nodeIdx - (rem' + 1)) * (2 * l + 2))) hl1 st t bm lm
      hk7_op (by rw [hr6_mod]; omega) (by omega) wh hwh
    let st1 : SymTMState := { st with regs := Function.update st.regs 6 (st.regs 6 - 1) }
    have hst1_r6 : st1.regs 6 = rem' := by simp [st1, Function.update, hr6]
    have hst1_bs7 : blockStart (st1.toBlocks l t bm lm) 7 ≤ k := by
      have hk := hk7
      rw [blockStart_toBlocks_le8 l st t bm lm (by decide : 7 ≤ 8)] at hk
      rw [blockStart_toBlocks_le8 l st1 t bm lm (by decide : 7 ≤ 8)]
      exact hk
    have hskip := run_skipTrieNode
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 47) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
      (pos := symPosT l p.numIn + (nodeIdx - (rem' + 1)) * (2 * l + 2))
      hl1 st1 t bm lm hst1_bs7 (by omega) wh hwh
    have hjmp := run_jump
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 48) (target := 45) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl
      (1 + (symPosT l p.numIn + (nodeIdx - (rem' + 1)) * (2 * l + 2) + (2 * l + 2)))
      wh 0 (Nat.zero_lt_succ k) (symTapeOfList k (flattenBlocks (st1.toBlocks l t bm lm)))
    have hpos_eq : symPosT l p.numIn + (nodeIdx - (rem' + 1)) * (2 * l + 2) + (2 * l + 2) =
        symPosT l p.numIn + (nodeIdx - rem') * (2 * l + 2) := by
      have hsub : nodeIdx - (rem' + 1) + 1 = nodeIdx - rem' := by omega
      rw [Nat.add_assoc, ← Nat.add_one_mul, hsub]
    have hih := ih (st := st1) (hk7 := hst1_bs7) (hrem := by omega) (hr6 := hst1_r6)
    have hst1_eq : ({ st1 with regs := Function.update st1.regs 6 0 } : SymTMState) =
        { st with regs := Function.update st.regs 6 0 } :=
      symTMState_eq_iff _ _ rfl (by simp [st1, Function.update_idem]) rfl rfl
    dsimp only at hih ⊢
    rw [hst1_eq, ← hpos_eq] at hih
    refine ((((hbr.trans hdec).trans hskip).trans hjmp).trans hih).mono ?_
    have hk6 : blockStart (st.toBlocks l t bm lm) (regBlock 6) ≤ k := by
      rw [show regBlock 6 = 6 by decide]
      exact le_trans (blockStart_mono (by decide : 6 ≤ 7)) hk7
    have hk6' : blockStart (st1.toBlocks l t bm lm) (regBlock 6) ≤ k := by
      rw [show regBlock 6 = 6 by decide]
      exact le_trans (blockStart_mono (by decide : 6 ≤ 7)) hst1_bs7
    have hmul : (rem' + 1 + 1) * (20 * (k + 15)) =
        (rem' + 1) * (20 * (k + 15)) + 20 * (k + 15) := Nat.add_one_mul _ _
    rw [show regBlock 6 = 6 by decide] at hk6 hk6' ⊢
    rw [hmul]
    omega

private lemma run_lblS1Repeat_leaf {k : ℕ} {p : SymbolicTermProg}
    (xIn : Fin p.numIn → Bool) (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (yAssign : ℕ → Bool) {nodeIdx cktIdx step dh wh : ℕ}
    (st : SymTMState) (hr5 : st.regs 5 = nodeIdx)
    (hbase : st.base.length ≤ p.numIn + p.numHid) (hlib : st.lib = [])
    (hnd_lt : nodeIdx < p.trie.length) (hnd_val : p.trie[nodeIdx]'hnd_lt = .leaf cktIdx)
    (hckt : cktIdx < p.lib.length) (hdh : dh ≤ (encodeSymData k p xIn).length)
    (hwh : wh ≤ k + 1) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let st1 : SymTMState := { st with regs := Function.update st.regs 6 0 }
    let st' : SymTMState := { st1 with regs := Function.update st1.regs 5 cktIdx }
    Simulates d k prog xData yAssign
      ⟨43 * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l false (some step) none))⟩
      ⟨68 * microStride, 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l), wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l false (some step) none))⟩
      (40 * (k + 15) ^ 2) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have htrie_le := sym_trieLen_le_d hlen
  have hlib_le := sym_libLen_le_d hlen
  have hrew_d : 2 * l + 1 + (2 * p.numIn + 1) ≤ (encodeSymData k p xIn).length := by
    rw [encodeSymData_length]; unfold symDataLen; dsimp only [l]; omega
  have hrew_hyps := symData_rewind_hyps k p xIn
  have hpow_k : k < 2 ^ l := hnh.2
  have hnd_lt_k : nodeIdx < k := lt_of_lt_of_le hnd_lt htrie_le.2
  have hk_work : ∀ (s : SymTMState) {b : ℕ},
      s.base.length ≤ p.numIn + p.numHid → s.lib = [] →
      b ≤ (s.toBlocks l false (some step) none).length →
      blockStart (s.toBlocks l false (some step) none) b ≤ k :=
    fun s {b} hb hl hbi =>
      blockStart_toBlocks_le_work hwork hb (by simp [hl]) false (some step) none hbi
  have h43 := run_rewindToTrie
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 43) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl (nIn := p.numIn) (dh := dh) hl1 st false (some step) none
    (hk_work st hbase hlib (by rw [toBlocks_length, if_pos hlib]; try decide))
    hrew_d hrew_hyps.1 hrew_hyps.2.1 hrew_hyps.2.2.1 hrew_hyps.2.2.2 (by omega) hwh
  rw [show 2 * l + 1 + (2 * p.numIn + 1) = symPosT l p.numIn by simp only [symPosT]; omega]
    at h43
  have hposT_d : 1 + symPosT l p.numIn ≤ d := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen symPosT; dsimp only [l]
    have h1 : 1 * (2 * l + 2) ≤ p.trie.length * (2 * l + 2) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [l] at h1
    omega
  have h44 := run_copyReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 44) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 5 6 (by decide) rfl (dh := 1 + symPosT l p.numIn)
    hl1 st false (some step) none (Nat.le_succ_of_le hposT_d) hwh
    (hk_work st hbase hlib (by rw [toBlocks_length]; simp only [regBlock]; split_ifs <;> omega))
  let st_cp : SymTMState := { st with regs := Function.update st.regs 6 nodeIdx }
  have hst_cp_eq : { st with regs := Function.update st.regs 6 (st.regs 5 % 2 ^ l) } = st_cp := by
    rw [hr5, Nat.mod_eq_of_lt (by omega)]
  rw [hst_cp_eq] at h44
  have h45 := run_skipTrieNodeLoop xIn hlen yAssign st_cp false (some step) none
    (hk_work st_cp (by dsimp only [st_cp]; exact hbase) hlib
      (by rw [toBlocks_length]; split_ifs <;> omega))
    hwh (le_refl nodeIdx) (by omega) (by simp [st_cp, Function.update])
  dsimp only at h45
  rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at h45
  let st1 : SymTMState := { st with regs := Function.update st.regs 6 0 }
  have hst1_eq : ({ st_cp with regs := Function.update st_cp.regs 6 0 } : SymTMState) = st1 :=
    symTMState_eq_iff _ _ rfl (by simp [st1, st_cp, Function.update_idem]) rfl rfl
  rw [hst1_eq] at h45
  have hd_nd : symPosT l p.numIn + nodeIdx * (2 * l + 2) + (2 * l + 2) ≤ d := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen symPosT
    have hm : (nodeIdx + 1) * (2 * l + 2) ≤ p.trie.length * (2 * l + 2) :=
      Nat.mul_le_mul_right _ hnd_lt
    have hs : (nodeIdx + 1) * (2 * l + 2) = nodeIdx * (2 * l + 2) + (2 * l + 2) :=
      Nat.add_one_mul _ _
    dsimp only [l] at hm hs ⊢
    omega
  have h49 := run_moveDataRight1
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 49) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl (pos := symPosT l p.numIn + nodeIdx * (2 * l + 2))
    (by dsimp only [d] at hd_nd; omega) wh 0 (Nat.zero_lt_succ k)
    (symTapeOfList k (flattenBlocks (st1.toBlocks l false (some step) none)))
  have h50 := run_branchData
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 50) (onZero := 51) (onOne := 54) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
    (pos := symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1)
    (by dsimp only [d] at hd_nd; omega) wh 0 (Nat.zero_lt_succ k)
    (symTapeOfList k (flattenBlocks (st1.toBlocks l false (some step) none)))
  have hbit1 : xData (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1) = false := by
    dsimp only [xData]; rw [symData_trie_node k p xIn hnd_lt (by omega), hnd_val]; rfl
  dsimp only at h50
  rw [hbit1] at h50; simp only [Bool.false_eq_true, ↓reduceIte] at h50
  have h51 := run_moveDataRight1
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 51) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl (pos := symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1)
    (by dsimp only [d] at hd_nd; omega) wh 0 (Nat.zero_lt_succ k)
    (symTapeOfList k (flattenBlocks (st1.toBlocks l false (some step) none)))
  have hckt_bits : ∀ j < l,
      xData (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1 + 1 + j) =
        cktIdx.testBit (l - 1 - j) := by
    intro j hj
    dsimp only [xData]
    rw [show symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1 + 1 + j =
      symPosT l p.numIn + nodeIdx * (2 * l + 2) + (2 + j) by omega]
    rw [symData_trie_node k p xIn hnd_lt (by omega), hnd_val]
    unfold encodeTrieNode
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_right (by simp), List.length_cons, List.length_cons,
      List.length_nil, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact encodeBitsBE_getD (l := l) (n := cktIdx) (j := j) hj
  have h52 := run_readReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 52) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 5 rfl
    (pos := symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1 + 1)
    hl1 st1 false (some step) none
    (hk_work st1 (by dsimp only [st1]; exact hbase) hlib
      (by rw [toBlocks_length]; simp only [regBlock]; split_ifs <;> omega))
    (by dsimp only [d] at hd_nd; omega) hckt_bits wh hwh
  have hckt_mod : cktIdx % 2 ^ l = cktIdx := Nat.mod_eq_of_lt (by omega)
  rw [hckt_mod] at h52
  let st' : SymTMState := { st1 with regs := Function.update st1.regs 5 cktIdx }
  have h53 := run_jump
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 53) (target := 68) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1 + 1 + l)) wh 0 (Nat.zero_lt_succ k)
    (symTapeOfList k (flattenBlocks (st'.toBlocks l false (some step) none)))
  rw [show symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1 + 1 + l =
    symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l by omega] at h53
  rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
    show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at h45
  have h43_45 := (h43.trans h44).trans h45
  have h49_52 := ((h49.trans h50).trans h51).trans h52
  dsimp only [st'] at h53
  refine ((h43_45.trans h49_52).trans h53).mono ?_
  have hk6 : blockStart (st.toBlocks l false (some step) none) 9 ≤ k :=
    hk_work st hbase hlib (by rw [toBlocks_length, if_pos hlib]; try decide)
  have hk5 : blockStart (st1.toBlocks l false (some step) none) 9 ≤ k :=
    hk_work st1 (by dsimp only [st1]; exact hbase) hlib
      (by rw [toBlocks_length, if_pos hlib]; try decide)
  have hcopy_c := sym_copyReg_cost_le hlk
  have hskip_c : (nodeIdx + 1) * (20 * (k + 15)) ≤ 10 * (k + 15) ^ 2 := by
    have h4nd : 4 * nodeIdx ≤ k := by
      have hm1 : nodeIdx * 4 ≤ nodeIdx * (2 * l + 2) := Nat.mul_le_mul_left _ (by omega)
      have hm2 : nodeIdx * (2 * l + 2) ≤ p.trie.length * (2 * l + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hsub : (nodeIdx + 1) * 20 ≤ 10 * (k + 15) := by omega
    calc (nodeIdx + 1) * (20 * (k + 15))
        = ((nodeIdx + 1) * 20) * (k + 15) := by ring
      _ ≤ (10 * (k + 15)) * (k + 15) := Nat.mul_le_mul_right _ hsub
      _ = 10 * (k + 15) ^ 2 := by ring
  have hnumIn_c : 2 * p.numIn ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hr5_bs : blockStart (st1.toBlocks l false (some step) none) (regBlock 5) ≤ k :=
    le_trans (blockStart_mono (by simp only [regBlock]; decide)) hk5
  have hread5_c : 4 * blockStart (st1.toBlocks l false (some step) none) (regBlock 5) +
      4 * regBlock 5 + 6 * l + 9 ≤ 15 * (k + 15) := by
    rw [show regBlock 5 = 5 by decide] at hr5_bs ⊢; omega
  have hrew_c : dh + 4 * blockStart (st.toBlocks l false (some step) none) 6 +
      7 * l + 2 * p.numIn + 35 ≤ 15 * (k + 15) := by
    have hbs6 : blockStart (st.toBlocks l false (some step) none) 6 ≤ k :=
      le_trans (blockStart_mono (by decide : 6 ≤ 9)) hk6
    omega
  have hk_w := sym_w_le_w2 k
  have h2w : 20 * (k + 15) ≤ 2 * (k + 15) ^ 2 := by
    have h1 : 20 ≤ 2 * (k + 15) :=
      le_trans (by decide : 20 ≤ 2 * 15) (Nat.mul_le_mul_left 2 (Nat.le_add_left 15 k))
    calc 20 * (k + 15) ≤ (2 * (k + 15)) * (k + 15) := Nat.mul_le_mul_right _ h1
      _ = 2 * (k + 15) ^ 2 := by ring
  have h10w : 10 * (k + 15) ≤ (k + 15) ^ 2 := by
    have h1 : 10 ≤ k + 15 := le_trans (by decide : 10 ≤ 15) (Nat.le_add_left 15 k)
    calc 10 * (k + 15) ≤ (k + 15) * (k + 15) := Nat.mul_le_mul_right _ h1
      _ = (k + 15) ^ 2 := by ring
  have hmono_leaf :
      (((15 * (k + 15) + 20 * (k + 15) ^ 2) + 10 * (k + 15) ^ 2) +
        (3 + 15 * (k + 15))) + 1 ≤ 40 * (k + 15) ^ 2 := by
    have h30 : 30 * (k + 15) ≤ 3 * (k + 15) ^ 2 := by
      calc 30 * (k + 15) ≤ (3 * (k + 15)) * (k + 15) :=
          Nat.mul_le_mul_right _ (le_trans (by decide : 30 ≤ 3 * 15)
            (Nat.mul_le_mul_left 3 (Nat.le_add_left 15 k)))
        _ = 3 * (k + 15) ^ 2 := by ring
    have h4 : 4 ≤ (k + 15) ^ 2 :=
      le_trans (by decide : 4 ≤ 15) (le_trans (Nat.le_add_left 15 k) hk_w)
    have hsum : (((15 * (k + 15) + 20 * (k + 15) ^ 2) + 10 * (k + 15) ^ 2) +
        (3 + 15 * (k + 15))) + 1 =
        30 * (k + 15) + 4 + 30 * (k + 15) ^ 2 := by ring
    rw [hsum]
    calc 30 * (k + 15) + 4 + 30 * (k + 15) ^ 2
        ≤ 3 * (k + 15) ^ 2 + (k + 15) ^ 2 + 30 * (k + 15) ^ 2 :=
          Nat.add_le_add_right (Nat.add_le_add h30 h4) _
      _ = 34 * (k + 15) ^ 2 := by ring
      _ ≤ 40 * (k + 15) ^ 2 := Nat.mul_le_mul_right _ (by decide)
  rw [show regBlock 5 = 5 by decide] at hread5_c ⊢
  exact le_trans
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add hrew_c hcopy_c) hskip_c)
        (Nat.add_le_add (by decide : 1 + 1 + 1 ≤ 3) hread5_c))
      (le_refl 1))
    hmono_leaf

private lemma run_lblS1Repeat_trieWalk_branch {k : ℕ} {p : SymbolicTermProg}
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (yAssign : ℕ → Bool) {rem' step nodeIdx wh zIdx oIdx : ℕ} (b : Bool)
    (st3 : SymTMState) (hr4_3 : st3.regs 4 = rem') (hf3_3 : st3.flags 3 = b)
    (hbase_3 : st3.base.length = p.numIn + p.numHid) (hlib_3 : st3.lib = [])
    (hnd_lt : nodeIdx < p.trie.length)
    (hnd_val : p.trie[nodeIdx]'hnd_lt = .branch zIdx oIdx) (hwh : wh ≤ k + 1)
    (hd_nd : symPosT (Nat.clog 2 (k + 2)) p.numIn + nodeIdx * (2 * Nat.clog 2 (k + 2) + 2) +
      (2 * Nat.clog 2 (k + 2) + 2) + 1 ≤ (encodeSymData k p xIn).length)
    (hk_st3 : blockStart (st3.toBlocks (Nat.clog 2 (k + 2)) false (some (step + 1)) none) 9 ≤ k) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    ∃ st4 : SymTMState,
      st4.flags 0 = st3.flags 0 ∧ st4.regs 1 = st3.regs 1 ∧ st4.regs 2 = st3.regs 2 ∧
        st4.regs 4 = rem' ∧ st4.regs 5 = (if b then oIdx else zIdx) ∧
        st4.base = st3.base ∧ st4.lib = [] ∧
        Simulates d k prog xData yAssign
          ⟨61 * microStride, 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2), wh, 0,
            symTapeOfList k (flattenBlocks (st3.toBlocks l false (some (step + 1)) none))⟩
          ⟨43 * microStride, 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l + l),
            wh, 0,
            symTapeOfList k (flattenBlocks (st4.toBlocks l false (some (step + 1)) none))⟩
          (20 * (k + 15)) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have htrie_le := sym_trieLen_le_d hlen
  have htrie_k : p.trie.length ≤ k := htrie_le.2
  have hnd_wf := hwf.2.1 (p.trie[nodeIdx]'hnd_lt) (List.getElem_mem hnd_lt)
  rw [hnd_val] at hnd_wf
  have hz_lt : zIdx < p.trie.length := hnd_wf.1
  have ho_lt : oIdx < p.trie.length := hnd_wf.2
  have hk_work : ∀ (s : SymTMState) (m : Option ℕ) {b' : ℕ},
      s.base.length ≤ p.numIn + p.numHid → s.lib = [] →
      b' ≤ (s.toBlocks l false m none).length → blockStart (s.toBlocks l false m none) b' ≤ k :=
    fun s m {b'} hb hl hbi =>
      blockStart_toBlocks_le_work hwork hb (by simp [hl]) false m none hbi
  have hz_bits : ∀ j < l,
      xData (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + j) = zIdx.testBit (l - 1 - j) := by
    intro j hj
    have hpos_rw : symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + j =
        symPosT (Nat.clog 2 (k + 2)) p.numIn +
          nodeIdx * (2 * Nat.clog 2 (k + 2) + 2) + (2 + j) := by dsimp only [l]; omega
    dsimp only [xData]
    rw [hpos_rw, symData_trie_node k p xIn hnd_lt (by dsimp only [l] at hj; omega), hnd_val]
    unfold encodeTrieNode
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [encodeBitsBE_length]; dsimp only [l] at hj; omega),
      List.getElem?_append_right (by simp), List.length_cons, List.length_cons,
      List.length_nil, ← List.getD_eq_getElem?_getD]
    simpa using encodeBitsBE_getD (l := l) (n := zIdx) (j := j) hj
  have ho_bits : ∀ j < l,
      xData (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l + j) =
        oIdx.testBit (l - 1 - j) := by
    intro j hj
    have hpos_rw : symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l + j =
        symPosT (Nat.clog 2 (k + 2)) p.numIn +
          nodeIdx * (2 * Nat.clog 2 (k + 2) + 2) + (2 + l + j) := by dsimp only [l]; omega
    dsimp only [xData]
    rw [hpos_rw, symData_trie_node k p xIn hnd_lt (by dsimp only [l] at hj; omega), hnd_val]
    unfold encodeTrieNode
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by
      simp [encodeBitsBE_length]; dsimp only [l] at hj; omega),
      show ([true, true] ++ encodeBitsBE l zIdx).length = 2 + l by
        simp [encodeBitsBE_length]; omega,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact encodeBitsBE_getD (l := l) (n := oIdx) (j := j) hj
  have h61 := run_branchFlag
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 61) (onZero := 62) (onOne := 65) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) (f := 3) rfl
    l st3 false (some (step + 1)) none (1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2)) wh
  dsimp only at h61
  rw [hf3_3] at h61
  cases hb : b
  · rw [hb] at h61; simp only [Bool.false_eq_true, ↓reduceIte] at h61
    have h62 := run_readReg
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot xData yAssign (opIdx := 62) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) 5 rfl
      (pos := symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2)
      hl1 st3 false (some (step + 1)) none
      (hk_work st3 (some (step + 1)) (by omega) hlib_3
        (by rw [toBlocks_length, if_pos hlib_3]; simp only [regBlock]; decide))
      (by dsimp only [d, l] at hd_nd ⊢; omega) hz_bits wh hwh
    rw [Nat.mod_eq_of_lt (by omega : zIdx < 2 ^ l)] at h62
    let st4 : SymTMState := { st3 with regs := Function.update st3.regs 5 zIdx }
    have h63 := run_skipL
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot xData yAssign (opIdx := 63) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl
      (pos := symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l)
      hl1 st4 false (some (step + 1)) none
      (hk_work st4 (some (step + 1)) (by dsimp only [st4]; omega) hlib_3
        (by rw [toBlocks_length, if_pos hlib_3]; decide))
      (by dsimp only [d, l] at hd_nd ⊢; omega) wh hwh
    have h64 := run_jump
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot xData yAssign (opIdx := 64) (target := 43) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl
      (1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l + l)) wh 0
      (Nat.zero_lt_succ k)
      (symTapeOfList k (flattenBlocks (st4.toBlocks l false (some (step + 1)) none)))
    refine ⟨st4, rfl, by simp [st4, Function.update], by simp [st4, Function.update],
      by simp [st4, Function.update, hr4_3], by simp [st4, Function.update], rfl, hlib_3, ?_⟩
    refine (((h61.trans h62).trans h63).trans h64).mono ?_
    have hr5_bs :
        blockStart (st3.toBlocks l false (some (step + 1)) none) (regBlock 5) ≤ k :=
      le_trans (blockStart_mono (by simp only [regBlock]; decide)) hk_st3
    have hk6_4 : blockStart (st4.toBlocks l false (some (step + 1)) none) 6 ≤ k :=
      le_trans (blockStart_mono (by decide : 6 ≤ 9))
        (hk_work st4 (some (step + 1)) (by dsimp only [st4]; omega) hlib_3
          (by rw [toBlocks_length, if_pos hlib_3]))
    rw [show regBlock 5 = 5 by decide] at hr5_bs ⊢
    omega
  · rw [hb] at h61; simp only [↓reduceIte] at h61
    have h65 := run_skipL
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot xData yAssign (opIdx := 65) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl
      (pos := symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2)
      hl1 st3 false (some (step + 1)) none
      (hk_work st3 (some (step + 1)) (by omega) hlib_3
        (by rw [toBlocks_length, if_pos hlib_3]; decide))
      (by dsimp only [d, l] at hd_nd ⊢; omega) wh hwh
    have h66 := run_readReg
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot xData yAssign (opIdx := 66) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) 5 rfl
      (pos := symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l)
      hl1 st3 false (some (step + 1)) none
      (hk_work st3 (some (step + 1)) (by omega) hlib_3
        (by rw [toBlocks_length, if_pos hlib_3]; simp only [regBlock]; decide))
      (by dsimp only [d, l] at hd_nd ⊢; omega) ho_bits wh hwh
    rw [Nat.mod_eq_of_lt (by omega : oIdx < 2 ^ l)] at h66
    let st4 : SymTMState := { st3 with regs := Function.update st3.regs 5 oIdx }
    have h67 := run_jump
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot xData yAssign (opIdx := 67) (target := 43) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl
      (1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l + l)) wh 0
      (Nat.zero_lt_succ k)
      (symTapeOfList k (flattenBlocks (st4.toBlocks l false (some (step + 1)) none)))
    refine ⟨st4, rfl, by simp [st4, Function.update], by simp [st4, Function.update],
      by simp [st4, Function.update, hr4_3], by simp [st4, Function.update], rfl, hlib_3, ?_⟩
    refine (((h61.trans h65).trans h66).trans h67).mono ?_
    have hr5_bs :
        blockStart (st3.toBlocks l false (some (step + 1)) none) (regBlock 5) ≤ k :=
      le_trans (blockStart_mono (by simp only [regBlock]; decide)) hk_st3
    have hk6_3 : blockStart (st3.toBlocks l false (some (step + 1)) none) 6 ≤ k :=
      le_trans (blockStart_mono (by decide : 6 ≤ 9)) hk_st3
    rw [show regBlock 5 = 5 by decide] at hr5_bs ⊢
    omega

private lemma run_lblS1Repeat_trieWalk_step {k : ℕ} {p : SymbolicTermProg}
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (yAssign : ℕ → Bool) {rem' step nodeIdx dh wh zIdx oIdx : ℕ}
    (st : SymTMState) (hr4 : st.regs 4 = rem' + 1) (hr5 : st.regs 5 = nodeIdx)
    (hbase : st.base.length = p.numIn + p.numHid) (hlib : st.lib = [])
    (hstep : step + (rem' + 1) ≤ st.base.length)
    (hnd_lt : nodeIdx < p.trie.length)
    (hnd_val : p.trie[nodeIdx]'hnd_lt = .branch zIdx oIdx)
    (hdh : dh ≤ (encodeSymData k p xIn).length) (hwh : wh ≤ k + 1) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let nextIdx := if st.base.getD step false then oIdx else zIdx
    let dh4 := 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l + l)
    ∃ (st4 : SymTMState),
      dh4 ≤ d ∧ st4.flags 0 = st.flags 0 ∧ st4.regs 1 = st.regs 1 ∧ st4.regs 2 = st.regs 2 ∧
        st4.regs 4 = rem' ∧ st4.regs 5 = nextIdx ∧ st4.base = st.base ∧ st4.lib = [] ∧
        Simulates d k prog xData yAssign
          ⟨43 * microStride, dh, wh, 0,
            symTapeOfList k (flattenBlocks (st.toBlocks l false (some step) none))⟩
          ⟨43 * microStride, dh4, wh, 0,
            symTapeOfList k (flattenBlocks (st4.toBlocks l false (some (step + 1)) none))⟩
          (40 * (k + 15) ^ 2) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have htrie_le := sym_trieLen_le_d hlen
  have hrew_d : 2 * l + 1 + (2 * p.numIn + 1) ≤ d := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen; dsimp only [l]; omega
  have hrew_hyps := symData_rewind_hyps k p xIn
  have hk_work : ∀ (s : SymTMState) (m : Option ℕ) {b : ℕ},
      s.base.length ≤ p.numIn + p.numHid → s.lib = [] →
      b ≤ (s.toBlocks l false m none).length → blockStart (s.toBlocks l false m none) b ≤ k :=
    fun s m {b} hb hl hbi => blockStart_toBlocks_le_work hwork hb (by simp [hl]) false m none hbi
  have hnd_wf := hwf.2.1 (p.trie[nodeIdx]'hnd_lt) (List.getElem_mem hnd_lt)
  rw [hnd_val] at hnd_wf
  have hz_lt : zIdx < p.trie.length := hnd_wf.1
  have ho_lt : oIdx < p.trie.length := hnd_wf.2
  have hposT_d : symPosT l p.numIn ≤ d := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen symPosT
    dsimp only [l]; omega
  have h43 := run_rewindToTrie
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 43) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl (nIn := p.numIn) (dh := dh) hl1 st false
    (some step) none
    (hk_work st (some step) (by omega) hlib (by rw [toBlocks_length, if_pos hlib]; decide))
    hrew_d hrew_hyps.1 hrew_hyps.2.1 hrew_hyps.2.2.1 hrew_hyps.2.2.2 (by omega) hwh
  rw [show 2 * l + 1 + (2 * p.numIn + 1) = symPosT l p.numIn by simp only [symPosT]; omega]
    at h43
  have h44 := run_copyReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 44) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 5 6 (by decide) rfl (dh := 1 + symPosT l p.numIn) hl1
    st false (some step) none (by omega) hwh
    (hk_work st (some step) (by omega) hlib
      (by rw [toBlocks_length, if_pos hlib]; simp only [regBlock]; decide))
  let st_cp : SymTMState := { st with regs := Function.update st.regs 6 nodeIdx }
  have hst_cp_eq : { st with regs := Function.update st.regs 6 (st.regs 5 % 2 ^ l) } =
      st_cp := by
    rw [hr5, Nat.mod_eq_of_lt (by omega)]
  rw [hst_cp_eq] at h44
  have h45 := run_skipTrieNodeLoop xIn hlen yAssign st_cp false (some step) none
    (hk_work st_cp (some step) (by dsimp only [st_cp]; omega) hlib
      (by rw [toBlocks_length]; split_ifs <;> omega))
    hwh (le_refl nodeIdx) (by omega) (by simp [st_cp, Function.update])
  dsimp only at h45
  rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at h45
  let st1 : SymTMState := { st with regs := Function.update st.regs 6 0 }
  have hst1_eq : ({ st_cp with regs := Function.update st_cp.regs 6 0 } : SymTMState) =
      st1 := symTMState_eq_iff _ _ rfl (by simp [st1, st_cp, Function.update_idem]) rfl rfl
  rw [hst1_eq] at h45
  have hd_nd : symPosT l p.numIn + nodeIdx * (2 * l + 2) + (2 * l + 2) + 1 ≤ d := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen symPosT
    have hm : (nodeIdx + 1) * (2 * l + 2) ≤ p.trie.length * (2 * l + 2) :=
      Nat.mul_le_mul_right _ hnd_lt
    have hs : (nodeIdx + 1) * (2 * l + 2) = nodeIdx * (2 * l + 2) + (2 * l + 2) :=
      Nat.add_one_mul _ _
    dsimp only [l] at hm hs ⊢
    omega
  have h49 := run_moveDataRight1
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 49) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl (pos := symPosT l p.numIn + nodeIdx * (2 * l + 2))
    (by omega) wh 0 (Nat.zero_lt_succ k)
    (symTapeOfList k (flattenBlocks (st1.toBlocks l false (some step) none)))
  have h50 := run_branchData
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 50) (onZero := 51) (onOne := 54) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
    (pos := symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1) (by omega) wh 0
    (Nat.zero_lt_succ k)
    (symTapeOfList k (flattenBlocks (st1.toBlocks l false (some step) none)))
  have hbit1 : xData (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1) = true := by
    dsimp only [xData]; rw [symData_trie_node k p xIn hnd_lt (by omega), hnd_val]; rfl
  dsimp only at h50
  rw [hbit1] at h50; simp only [↓reduceIte] at h50
  have h54 := run_branchRegZero
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 54) (onZero := 55) (onNonZero := 57) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) 4 rfl
    (dh := 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1)) hl1
    st1 false (some step) none
    (hk_work st1 (some step) (by dsimp only [st1]; omega) hlib
      (by rw [toBlocks_length, if_pos hlib]; simp only [regBlock]; decide))
    (by omega) wh hwh
  have hr4_st1 : st1.regs 4 = rem' + 1 := by simp [st1, Function.update, hr4]
  have hr4_pow : rem' + 1 < 2 ^ l := by omega
  have hr4_mod : st1.regs 4 % 2 ^ l = rem' + 1 := by
    rw [hr4_st1]; exact Nat.mod_eq_of_lt hr4_pow
  dsimp only at h54
  rw [if_neg (by omega)] at h54
  have hm_step : step < st1.base.length := by dsimp only [st1]; omega
  have h57 := run_readMarkedBaseToB1
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 57) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (dh := 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1)) hl1 st1 hm_step none
    (by omega) hwh (hk_work st1 (some step) (by dsimp only [st1]; omega) hlib
      (by rw [toBlocks_length]; split_ifs <;> omega))
  let b : Bool := st1.base[step]'hm_step
  let st2 : SymTMState := { st1 with flags := Function.update st1.flags 3 b }
  have h58 := run_advanceBaseMark
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 58) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (dh := 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1)) hl1 st2 (m := step)
    (by dsimp only [st2, st1]; omega) none (by omega) hwh
    (hk_work st2 (some step) (by dsimp only [st2, st1]; omega) hlib
      (by rw [toBlocks_length]; split_ifs <;> omega))
  have h59 := run_decReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 59) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 4 rfl
    (dh := 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1)) hl1 st2 false
    (some (step + 1)) none
    (hk_work st2 (some (step + 1)) (by dsimp only [st2, st1]; omega) hlib
      (by rw [toBlocks_length, if_pos hlib]; simp only [regBlock]; decide))
    (by simp [st2, hr4_st1, Nat.mod_eq_of_lt hr4_pow]) (by omega) wh hwh
  let st3 : SymTMState := { st2 with regs := Function.update st2.regs 4 (st2.regs 4 - 1) }
  have h60 := run_moveDataRight1
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 60) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (pos := symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1) (by omega) wh 0
    (Nat.zero_lt_succ k)
    (symTapeOfList k (flattenBlocks (st3.toBlocks l false (some (step + 1)) none)))
  rw [show symPosT l p.numIn + nodeIdx * (2 * l + 2) + 1 + 1 =
    symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 by omega] at h60
  have hst3_r4 : st3.regs 4 = rem' := by
    dsimp only [st3, st2]
    rw [Function.update_self, hr4_st1, Nat.add_sub_cancel]
  have hst3_f3 : st3.flags 3 = b := by simp [st3, st2, Function.update]
  have hst3_bs9 : blockStart (st3.toBlocks l false (some (step + 1)) none) 9 ≤ k :=
    hk_work st3 (some (step + 1)) (by dsimp only [st3, st2, st1]; omega) hlib
      (by rw [toBlocks_length, if_pos hlib])
  have hbr_jump := run_lblS1Repeat_trieWalk_branch hwf xIn hlen hwork yAssign b st3 hst3_r4
    hst3_f3 (by dsimp only [st3, st2, st1]; omega) hlib hnd_lt hnd_val hwh hd_nd hst3_bs9
  obtain ⟨st4, hf0_4, hr1_4, hr2_4, hr4_4, hr5_4, hbase_4, hlib_4, h61_sim⟩ := hbr_jump
  rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
    show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at h45
  have hstep_sim := (((((((((h43.trans h44).trans h45).trans h49).trans h50).trans h54).trans
    h57).trans h58).trans h59).trans h60).trans h61_sim
  have hbase_4' : st4.base = st.base := hbase_4
  have hf0_4' : st4.flags 0 = st.flags 0 := hf0_4
  have hr1_4' : st4.regs 1 = st.regs 1 := by
    rw [hr1_4]; simp [st3, st2, st1, Function.update]
  have hr2_4' : st4.regs 2 = st.regs 2 := by
    rw [hr2_4]; simp [st3, st2, st1, Function.update]
  have hstep_bound :
      dh + 4 * blockStart (st.toBlocks l false (some step) none) 6 +
        7 * l + 2 * p.numIn + 35 +
      (6 * k + 50 + l * (14 * k + 115)) +
      (nodeIdx + 1) * (20 * (k + 15)) + 1 + 1 +
      (4 * blockStart (st1.toBlocks l false (some step) none) (regBlock 4) +
        4 * regBlock 4 + 6 * l + 10) +
      (4 * blockStart (st1.toBlocks l false (some step) none) 8 + 4 * step + 48) +
      (4 * blockStart (st2.toBlocks l false (some step) none) 8 + 4 * step + 46) +
      (4 * blockStart (st2.toBlocks l false (some (step + 1)) none) (regBlock 4) +
        4 * regBlock 4 + 6 * l + 9) +
      1 + 20 * (k + 15) ≤ 40 * (k + 15) ^ 2 := by
    have hk6 : blockStart (st.toBlocks l false (some step) none) 9 ≤ k :=
      hk_work st (some step) (by omega) hlib (by rw [toBlocks_length, if_pos hlib])
    have hk6_1 : blockStart (st1.toBlocks l false (some step) none) 9 ≤ k :=
      hk_work st1 (some step) (by simp [st1]; omega) hlib (by rw [toBlocks_length, if_pos hlib])
    have hk6_2 : blockStart (st2.toBlocks l false (some step) none) 9 ≤ k :=
      hk_work st2 (some step) (by simp [st2, st1]; omega) hlib
        (by rw [toBlocks_length, if_pos hlib])
    have hk6_2' : blockStart (st2.toBlocks l false (some (step + 1)) none) 9 ≤ k :=
      hk_work st2 (some (step + 1)) (by simp [st2, st1]; omega) hlib
        (by rw [toBlocks_length, if_pos hlib])
    have hcopy_c := sym_copyReg_cost_le hlk
    have hskip_c : (nodeIdx + 1) * (20 * (k + 15)) ≤ 10 * (k + 15) ^ 2 := by
      have ho_k : p.trie.length * (2 * l + 2) ≤ k := htrie_le.1
      have h4nd : 4 * nodeIdx ≤ p.trie.length * (2 * l + 2) := by
        have hm1 : 4 ≤ 2 * l + 2 := by omega
        have h1 : nodeIdx * 4 ≤ nodeIdx * (2 * l + 2) := Nat.mul_le_mul_left _ hm1
        have h2 : nodeIdx * (2 * l + 2) ≤ p.trie.length * (2 * l + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hsq : (nodeIdx + 1) * (20 * (k + 15)) = ((nodeIdx + 1) * 20) * (k + 15) := by ring
      have hsq2 : 10 * (k + 15) ^ 2 = (10 * (k + 15)) * (k + 15) := by ring
      rw [hsq, hsq2]
      exact Nat.mul_le_mul_right _ (by omega)
    have hnumIn_c : 2 * p.numIn ≤ k := by
      have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
      unfold symDataLen at this; dsimp only [l] at this; omega
    have hbs6_0 : blockStart (st.toBlocks l false (some step) none) 6 ≤ k :=
      le_trans (blockStart_mono (by decide : 6 ≤ 9)) hk6
    have hbs8_1 : blockStart (st1.toBlocks l false (some step) none) 8 ≤ k :=
      le_trans (blockStart_mono (by decide : 8 ≤ 9)) hk6_1
    have hbs4_1 : blockStart (st1.toBlocks l false (some step) none) (regBlock 4) ≤ k :=
      le_trans (blockStart_mono (by simp only [regBlock]; decide)) hbs8_1
    have hbs8_2 : blockStart (st2.toBlocks l false (some step) none) 8 ≤ k :=
      le_trans (blockStart_mono (by decide : 8 ≤ 9)) hk6_2
    have hbs8_2' : blockStart (st2.toBlocks l false (some (step + 1)) none) 8 ≤ k :=
      le_trans (blockStart_mono (by decide : 8 ≤ 9)) hk6_2'
    have hbs4_2' :
        blockStart (st2.toBlocks l false (some (step + 1)) none) (regBlock 4) ≤ k :=
      le_trans (blockStart_mono (by simp only [regBlock]; decide)) hbs8_2'
    rw [show regBlock 4 = 4 by decide] at hbs4_1 hbs4_2' ⊢
    have hk_w := sym_w_le_w2 k
    have h7w2 : 70 * (k + 15) ≤ 5 * (k + 15) ^ 2 := by
      have h1 : 70 ≤ 5 * (k + 15) :=
        le_trans (by decide : 70 ≤ 5 * 15) (Nat.mul_le_mul_left 5 (Nat.le_add_left 15 k))
      calc 70 * (k + 15) ≤ (5 * (k + 15)) * (k + 15) := Nat.mul_le_mul_right _ h1
        _ = 5 * (k + 15) ^ 2 := by ring
    have hdh_k : dh ≤ k := le_trans hdh hd_le
    have hstep_k : step ≤ k :=
      le_trans (Nat.le_add_right step _) (le_trans hstep (hbase ▸ le_of_lt hnh.1))
    have ha : dh + 4 * blockStart (st.toBlocks l false (some step)) 6 + 7 * l +
        2 * p.numIn + 35 ≤ 13 * k + 35 := by
      have := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hdh_k
        (Nat.mul_le_mul_left 4 hbs6_0)) (Nat.mul_le_mul_left 7 hlk)) hnumIn_c
      rw [show 13 * k + 35 = k + 4 * k + 7 * k + k + 35 by ring]
      exact Nat.add_le_add_right this 35
    have hb : 4 * blockStart (st1.toBlocks l false (some step)) 4 + 4 * 4 + 6 * l + 10 ≤
        10 * k + 26 := by
      have := Nat.add_le_add (Nat.mul_le_mul_left 4 hbs4_1) (Nat.mul_le_mul_left 6 hlk)
      rw [show 4 * blockStart (st1.toBlocks l false (some step)) 4 + 4 * 4 + 6 * l + 10 =
        (4 * blockStart (st1.toBlocks l false (some step)) 4 + 6 * l) + 26 by ring,
        show 10 * k + 26 = (4 * k + 6 * k) + 26 by ring]
      exact Nat.add_le_add_right this 26
    have hc : 4 * blockStart (st1.toBlocks l false (some step)) 8 + 4 * step + 48 ≤
        8 * k + 48 := by
      have := Nat.add_le_add (Nat.mul_le_mul_left 4 hbs8_1) (Nat.mul_le_mul_left 4 hstep_k)
      rw [show 8 * k + 48 = (4 * k + 4 * k) + 48 by ring]
      exact Nat.add_le_add_right this 48
    have hd' : 4 * blockStart (st2.toBlocks l false (some step)) 8 + 4 * step + 46 ≤
        8 * k + 46 := by
      have := Nat.add_le_add (Nat.mul_le_mul_left 4 hbs8_2) (Nat.mul_le_mul_left 4 hstep_k)
      rw [show 8 * k + 46 = (4 * k + 4 * k) + 46 by ring]
      exact Nat.add_le_add_right this 46
    have he : 4 * blockStart (st2.toBlocks l false (some (step + 1))) 4 + 4 * 4 + 6 * l + 9 ≤
        10 * k + 25 := by
      have := Nat.add_le_add (Nat.mul_le_mul_left 4 hbs4_2') (Nat.mul_le_mul_left 6 hlk)
      rw [show 4 * blockStart (st2.toBlocks l false (some (step + 1))) 4 + 4 * 4 + 6 * l + 9 =
        (4 * blockStart (st2.toBlocks l false (some (step + 1))) 4 + 6 * l) + 25 by ring,
        show 10 * k + 25 = (4 * k + 6 * k) + 25 by ring]
      exact Nat.add_le_add_right this 25
    have hlin : (13 * k + 35) + 1 + 1 + (10 * k + 26) + (8 * k + 48) +
        (8 * k + 46) + (10 * k + 25) + 1 + 20 * (k + 15) ≤ 5 * (k + 15) ^ 2 := by
      refine le_trans ?_ h7w2
      rw [show 70 * (k + 15) = (13 * k + 35) + 1 + 1 + (10 * k + 26) + (8 * k + 48) +
        (8 * k + 46) + (10 * k + 25) + 1 + 20 * (k + 15) + (k + 567) by ring]
      exact Nat.le_add_right _ _
    have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add ha hcopy_c) hskip_c) (le_refl 1)) (le_refl 1))
        hb) hc) hd') he) (le_refl 1)) (le_refl (20 * (k + 15)))
    refine le_trans hsum ?_
    rw [show (13 * k + 35) + 20 * (k + 15) ^ 2 + 10 * (k + 15) ^ 2 + 1 + 1 +
        (10 * k + 26) + (8 * k + 48) + (8 * k + 46) + (10 * k + 25) + 1 + 20 * (k + 15) =
        20 * (k + 15) ^ 2 + 10 * (k + 15) ^ 2 + ((13 * k + 35) + 1 + 1 + (10 * k + 26) +
        (8 * k + 48) + (8 * k + 46) + (10 * k + 25) + 1 + 20 * (k + 15)) by ring]
    have hfin := Nat.add_le_add (Nat.add_le_add (le_refl (20 * (k + 15) ^ 2))
      (le_refl (10 * (k + 15) ^ 2))) hlin
    refine le_trans hfin ?_
    rw [show 20 * (k + 15) ^ 2 + 10 * (k + 15) ^ 2 + 5 * (k + 15) ^ 2 =
      35 * (k + 15) ^ 2 by ring,
      show 40 * (k + 15) ^ 2 = 35 * (k + 15) ^ 2 + 5 * (k + 15) ^ 2 by ring]
    exact Nat.le_add_right _ _
  have hdh4 : 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l + l) ≤ d := by
    rw [show 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l + l) =
      symPosT l p.numIn + nodeIdx * (2 * l + 2) + (2 * l + 2) + 1 by ring]
    exact hd_nd
  have hb_getD : b = st.base.getD step false := by
    dsimp only [b, st1]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by dsimp only [st1] at hm_step; omega)]
    rfl
  refine ⟨st4, hdh4, hf0_4', hr1_4', hr2_4', hr4_4, ?_, hbase_4', hlib_4,
    hstep_sim.mono hstep_bound⟩
  rw [hr5_4, hb_getD]

private lemma run_lblS1Repeat_trieWalk {k : ℕ} {p : SymbolicTermProg}
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (yAssign : ℕ → Bool) {expIn rem step nodeIdx dh wh : ℕ}
    (st : SymTMState) (hr4 : st.regs 4 = rem) (hr5 : st.regs 5 = nodeIdx)
    (hbase : st.base.length = p.numIn + p.numHid) (hlib : st.lib = [])
    (hstep : step + rem ≤ st.base.length)
    (htrie : TrieResolves p.lib p.trie expIn rem nodeIdx)
    (hdh : dh ≤ (encodeSymData k p xIn).length) (hwh : wh ≤ k + 1) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let selBits := List.ofFn (fun j : Fin rem => st.base.getD (step + j.val) false)
    let cktIdx := evalTrie p.trie nodeIdx selBits
    ∃ (st' : SymTMState) (dh' m' : ℕ),
      dh' ≤ d ∧ st'.flags 0 = st.flags 0 ∧ st'.regs 1 = st.regs 1 ∧ st'.regs 2 = st.regs 2 ∧
        st'.regs 5 = cktIdx ∧ st'.base = st.base ∧ st'.lib = [] ∧
        (∃ hckt : cktIdx < p.lib.length, (p.lib[cktIdx]'hckt).numIn = expIn) ∧
        Simulates d k prog xData yAssign
          ⟨43 * microStride, dh, wh, 0,
            symTapeOfList k (flattenBlocks (st.toBlocks l false (some step) none))⟩
          ⟨68 * microStride, dh', wh, 0,
            symTapeOfList k (flattenBlocks (st'.toBlocks l false (some m') none))⟩
          ((rem + 1) * (40 * (k + 15) ^ 2)) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have htrie_le := sym_trieLen_le_d hlen
  have hlib_le := sym_libLen_le_d hlen
  have hrew_d : 2 * l + 1 + (2 * p.numIn + 1) ≤ d := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen; dsimp only [l]; omega
  have hrew_hyps := symData_rewind_hyps k p xIn
  have hk_work : ∀ (s : SymTMState) (m : Option ℕ) {b : ℕ},
      s.base.length ≤ p.numIn + p.numHid → s.lib = [] →
      b ≤ (s.toBlocks l false m none).length → blockStart (s.toBlocks l false m none) b ≤ k :=
    fun s m {b} hb hl hbi => blockStart_toBlocks_le_work hwork hb (by simp [hl]) false m none hbi
  induction rem generalizing step nodeIdx dh st with
  | zero =>
    obtain ⟨cktIdx, hckt, hnd_eq, hnumIn⟩ := htrie
    have hnd_lt : nodeIdx < p.trie.length := (List.getElem?_eq_some_iff.mp hnd_eq).1
    have hnd_val : p.trie[nodeIdx]'hnd_lt = .leaf cktIdx :=
      (List.getElem?_eq_some_iff.mp hnd_eq).2
    have hleaf := run_lblS1Repeat_leaf xIn hlen hwork yAssign st hr5 (by omega) hlib
      (step := step) hnd_lt hnd_val hckt hdh hwh
    let st1 : SymTMState := { st with regs := Function.update st.regs 6 0 }
    let st' : SymTMState := { st1 with regs := Function.update st1.regs 5 cktIdx }
    have hd_nd : 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l) ≤ d := by
      dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen symPosT
      have hm : (nodeIdx + 1) * (2 * l + 2) ≤ p.trie.length * (2 * l + 2) :=
        Nat.mul_le_mul_right _ hnd_lt
      have hs : (nodeIdx + 1) * (2 * l + 2) = nodeIdx * (2 * l + 2) + (2 * l + 2) :=
        Nat.add_one_mul _ _
      dsimp only [l] at hm hs ⊢
      omega
    have heval_eq : evalTrie p.trie nodeIdx
        (List.ofFn (fun j : Fin 0 => st.base.getD (step + j.val) false)) = cktIdx := by
      simp [evalTrie, hnd_eq]
    have hckt_eval : evalTrie p.trie nodeIdx
        (List.ofFn (fun j : Fin 0 => st.base.getD (step + j.val) false)) < p.lib.length :=
      heval_eq.symm ▸ hckt
    have hnum_eval : (p.lib[evalTrie p.trie nodeIdx
        (List.ofFn (fun j : Fin 0 => st.base.getD (step + j.val) false))]'hckt_eval).numIn =
        expIn := by
      simpa only [heval_eq] using hnumIn
    refine ⟨st', 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l), step,
      hd_nd, rfl, by simp [st', st1, Function.update],
      by simp [st', st1, Function.update], ?_, rfl, hlib,
      ⟨hckt_eval, hnum_eval⟩, ?_⟩
    · simp only [st', st1, Function.update, heval_eq]; rfl
    · rw [Nat.zero_add, Nat.one_mul]
      exact hleaf
  | succ rem' ih =>
    cases hnd : p.trie[nodeIdx]? with
    | none => simp [TrieResolves, hnd] at htrie
    | some nd =>
      have hnd_lt : nodeIdx < p.trie.length := (List.getElem?_eq_some_iff.mp hnd).1
      have hnd_val : p.trie[nodeIdx]'hnd_lt = nd := (List.getElem?_eq_some_iff.mp hnd).2
      cases nd with
      | leaf cktIdx =>
        simp only [TrieResolves, hnd] at htrie
        obtain ⟨hckt, hnumIn⟩ := htrie
        have hleaf := run_lblS1Repeat_leaf xIn hlen hwork yAssign st hr5 (by omega) hlib
          (step := step) hnd_lt hnd_val hckt hdh hwh
        let st1 : SymTMState := { st with regs := Function.update st.regs 6 0 }
        let st' : SymTMState := { st1 with regs := Function.update st1.regs 5 cktIdx }
        have hd_nd : 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l) ≤ d := by
          dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen symPosT
          have hm : (nodeIdx + 1) * (2 * l + 2) ≤ p.trie.length * (2 * l + 2) :=
            Nat.mul_le_mul_right _ hnd_lt
          have hs : (nodeIdx + 1) * (2 * l + 2) = nodeIdx * (2 * l + 2) + (2 * l + 2) :=
            Nat.add_one_mul _ _
          dsimp only [l] at hm hs ⊢
          omega
        have heval_eq : evalTrie p.trie nodeIdx
            (List.ofFn (fun j : Fin (rem' + 1) => st.base.getD (step + j.val) false)) =
            cktIdx := by
          simp [evalTrie, hnd]
        refine ⟨st', 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l), step,
          hd_nd, rfl, by simp [st', st1, Function.update],
          by simp [st', st1, Function.update], ?_, rfl, hlib,
          ⟨?_, ?_⟩, ?_⟩
        · simp only [st', st1, Function.update, heval_eq]; rfl
        · simp only [heval_eq]; exact hckt
        · simp only [heval_eq]; exact hnumIn
        · exact hleaf.mono (Nat.le_mul_of_pos_left _ (by omega))
      | branch zIdx oIdx =>
        simp only [TrieResolves, hnd] at htrie
        obtain ⟨ht_z, ht_o⟩ := htrie
        obtain ⟨st4, hdh4, hf0_4, hr1_4, hr2_4, hr4_4, hr5_4, hbase_4, hlib_4, hstep_sim⟩ :=
          run_lblS1Repeat_trieWalk_step hwf xIn hlen hwork yAssign st hr4 hr5
            hbase hlib hstep hnd_lt hnd_val hdh hwh
        let b : Bool := st.base.getD step false
        let nextIdx := if b then oIdx else zIdx
        have hht_next : TrieResolves p.lib p.trie expIn rem' nextIdx := by
          dsimp only [nextIdx]; cases b <;> simp [ht_z, ht_o]
        have hih := ih (step := step + 1) (nodeIdx := nextIdx)
          (dh := 1 + (symPosT l p.numIn + nodeIdx * (2 * l + 2) + 2 + l + l))
          (st := st4) hr4_4 hr5_4 (by rw [hbase_4]; exact hbase) hlib_4
          (by rw [hbase_4]; omega) hht_next hdh4
        obtain ⟨st', dh', m', hdh', hf0', hr1', hr2', hr5', hbase', hlib', hc_pair,
            hsim_ih⟩ := hih
        have hsel_eq : evalTrie p.trie nodeIdx
            (List.ofFn (fun j : Fin (rem' + 1) => st.base.getD (step + j.val) false)) =
            evalTrie p.trie nextIdx
              (List.ofFn (fun j : Fin rem' => st4.base.getD (step + 1 + j.val) false)) := by
          rw [List.ofFn_succ, evalTrie, hnd]
          have hb0 : st.base.getD (step + (0 : Fin (rem' + 1)).val) false = b := rfl
          have htail : (List.ofFn fun j : Fin rem' =>
              st.base.getD (step + j.succ.val) false) =
              List.ofFn (fun j : Fin rem' => st4.base.getD (step + 1 + j.val) false) := by
            congr 1; funext j
            simp only [Fin.val_succ, hbase_4]
            congr 1; omega
          rw [hb0, htail]
        rw [← hsel_eq] at hr5' hc_pair
        refine ⟨st', dh', m', hdh', hf0'.trans hf0_4, hr1'.trans hr1_4, hr2'.trans hr2_4,
          hr5', hbase'.trans hbase_4, hlib', hc_pair, ?_⟩
        rw [show (encodeSymData k p xIn).length = d from rfl] at hsim_ih
        rw [show (fun j => (encodeSymData k p xIn).getD j false) =
          xData from rfl] at hsim_ih
        refine (hstep_sim.trans hsim_ih).mono ?_
        rw [show (rem' + 1 + 1) * (40 * (k + 15) ^ 2) =
          40 * (k + 15) ^ 2 + (rem' + 1) * (40 * (k + 15) ^ 2) by ring]

private lemma sym_sim_tgt_state {d k : ℕ} {prog : Fin k → Bool} {xData yAssign : ℕ → Bool}
    {s₁ : VMConfig k} {st dh wh kh st' : ℕ} {wt : Fin (k + 1) → WorkSym} {n : ℕ}
    (h : Simulates d k prog xData yAssign s₁ ⟨st, dh, wh, kh, wt⟩ n) (hst : st = st') :
    Simulates d k prog xData yAssign s₁ ⟨st', dh, wh, kh, wt⟩ n := by
  cases hst; exact h

private lemma sym_if_neg_elim {P : Prop} [Decidable P] {A B : Prop}
    (h : ¬P) (x : if P then A else B) : B := by
  rw [if_neg h] at x; exact x

private lemma run_lblS1Repeat_pre_walk {k : ℕ} {p : SymbolicTermProg}
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (hcount : p.maxCount ≤ k) (yAssign : ℕ → Bool)
    {i trieRoot selOff selLen qRep : ℕ} {argSpecs : List (ℕ × ℕ)}
    (hi : i < p.ops.length)
    (hop : p.ops[i]'hi = .s1Repeat trieRoot selOff selLen qRep argSpecs)
    (st : SymTMState) (hr1 : st.regs 1 = i)
    (hbase : st.base.length = p.numIn + p.numHid) (hlib : st.lib = []) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let selBits := List.ofFn (fun j : Fin selLen => st.base.getD (selOff + j.val) false)
    let cktIdx := evalTrie p.trie trieRoot selBits
    ∃ (stW : SymTMState) (dhW mW : ℕ),
      dhW ≤ d ∧ stW.flags 0 = st.flags 0 ∧ stW.regs 1 = i ∧ stW.regs 2 = qRep ∧
        stW.regs 5 = cktIdx ∧ stW.base = st.base ∧ stW.lib = [] ∧
        (∃ hc : cktIdx < p.lib.length, (p.lib[cktIdx]'hc).numIn = argSpecs.length) ∧
        Simulates d k prog xData yAssign
          ⟨33 * microStride, 1 + (symOpPos l p i + 1), 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st.toBlocks l false none none))⟩
          ⟨68 * microStride, dhW, 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (stW.toBlocks l false (some mW) none))⟩
          (41 * (k + 15) ^ 3) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have hwh : 1 + p.numHid ≤ k + 1 := by omega
  have hw_op := hwf.2.2 (p.ops[i]'hi) (List.getElem_mem hi)
  rw [hop] at hw_op
  obtain ⟨htrieRoot, hsel_le, hresolve, hargs_wf⟩ := hw_op
  have htrie_le := sym_trieLen_le_d hlen
  have hqRep_le : qRep ≤ k := by
    have := maxCount_ge (List.getElem_mem hi)
    rw [hop] at this; simp only [SymOp.repCount] at this; omega
  have hpow_k : k < 2 ^ l := hnh.2
  have htrieRoot_k : trieRoot < k := by
    have h1 : p.trie.length ≤ p.trie.length * (2 * l + 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hpos_end : symOpPos l p (i + 1) + 1 ≤ d :=
    symOpPos_le_d (k := k) (p := p) (xIn := xIn) (i + 1)
  rw [symOpPos_succ hi, hop] at hpos_end
  dsimp only [d] at hpos_end
  have hhd_len : symOpHeadLen l (.s1Repeat trieRoot selOff selLen qRep argSpecs) = 4 * l + 2 := rfl
  have hhd_pos : symOpPos l p i + (4 * l + 2) + 1 ≤ (encodeSymData k p xIn).length := by
    have := symOpHeadLen_add_args l (p.ops[i]'hi); rw [hop, hhd_len] at this; omega
  have hk_work : ∀ (s : SymTMState) (m : Option ℕ) {b : ℕ},
      s.base.length ≤ p.numIn + p.numHid → s.lib = [] →
      b ≤ (s.toBlocks l false m none).length → blockStart (s.toBlocks l false m none) b ≤ k :=
    fun s m {b} hb hl hbi => blockStart_toBlocks_le_work hwork hb (by simp [hl]) false m none hbi
  have h33 := run_moveDataRight1
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 33) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl (pos := symOpPos l p i + 1)
    (by omega) (1 + p.numHid) 0 (Nat.zero_lt_succ k)
    (symTapeOfList k (flattenBlocks (st.toBlocks l false none none)))
  have h_trieRoot_bits : ∀ j < l,
      xData (symOpPos l p i + 1 + 1 + j) = trieRoot.testBit (l - 1 - j) := by
    intro j hj
    dsimp only [xData]
    rw [show symOpPos l p i + 1 + 1 + j = symOpPos l p i + (2 + j) by omega,
      symData_ops_op k p xIn hi (by rw [hop]; simp [symOpLen]; omega), hop]
    unfold encodeSymOp
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by
      simp [encodeBitsBE_length]; omega),
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_right (by simp), List.length_cons, List.length_cons,
      List.length_nil, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact encodeBitsBE_getD hj
  have h34 := run_readReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 34) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 5 rfl (pos := symOpPos l p i + 1 + 1)
    hl1 st false none none
    (hk_work st none (by omega) hlib
      (by rw [toBlocks_length]; simp only [regBlock]; split_ifs <;> omega))
    (by omega) h_trieRoot_bits (1 + p.numHid) hwh
  rw [Nat.mod_eq_of_lt (by omega : trieRoot < 2 ^ l)] at h34
  let st1 : SymTMState := { st with regs := Function.update st.regs 5 trieRoot }
  have h_selOff_bits : ∀ j < l,
      xData (symOpPos l p i + 1 + 1 + l + j) = selOff.testBit (l - 1 - j) := by
    intro j hj
    dsimp only [xData]
    rw [show symOpPos l p i + 1 + 1 + l + j = symOpPos l p i + (2 + l + j) by omega,
      symData_ops_op k p xIn hi (by rw [hop]; simp [symOpLen]; omega), hop]
    unfold encodeSymOp
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_right (by simp [encodeBitsBE_length]; omega),
      show ([true, true] ++ encodeBitsBE l trieRoot).length = 2 + l by
        simp [encodeBitsBE_length]; omega,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact encodeBitsBE_getD hj
  have h35 := run_readReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 35) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 0 rfl (pos := symOpPos l p i + 1 + 1 + l)
    hl1 st1 false none none
    (hk_work st1 none (by dsimp only [st1]; omega) hlib
      (by rw [toBlocks_length]; simp only [regBlock]; split_ifs <;> omega))
    (by omega) h_selOff_bits (1 + p.numHid) hwh
  rw [Nat.mod_eq_of_lt (by omega : selOff < 2 ^ l)] at h35
  let st2 : SymTMState := { st1 with regs := Function.update st1.regs 0 selOff }
  have h_selLen_bits : ∀ j < l,
      xData (symOpPos l p i + 1 + 1 + l + l + j) = selLen.testBit (l - 1 - j) := by
    intro j hj
    dsimp only [xData]
    rw [show symOpPos l p i + 1 + 1 + l + l + j = symOpPos l p i + (2 + l + l + j) by omega,
      symData_ops_op k p xIn hi (by rw [hop]; simp [symOpLen]; omega), hop]
    unfold encodeSymOp
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_right (by simp [encodeBitsBE_length]; omega),
      show ([true, true] ++ encodeBitsBE l trieRoot ++ encodeBitsBE l selOff).length = 2 + l + l by
        simp [encodeBitsBE_length]; omega,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact encodeBitsBE_getD hj
  have h36 := run_readReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 36) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 4 rfl (pos := symOpPos l p i + 1 + 1 + l + l)
    hl1 st2 false none none
    (hk_work st2 none (by dsimp only [st2, st1]; omega) hlib
      (by rw [toBlocks_length]; simp only [regBlock]; split_ifs <;> omega))
    (by omega) h_selLen_bits (1 + p.numHid) hwh
  rw [Nat.mod_eq_of_lt (by omega : selLen < 2 ^ l)] at h36
  let st3 : SymTMState := { st2 with regs := Function.update st2.regs 4 selLen }
  have h_qRep_bits : ∀ j < l,
      xData (symOpPos l p i + 1 + 1 + l + l + l + j) = qRep.testBit (l - 1 - j) := by
    intro j hj
    dsimp only [xData]
    rw [show symOpPos l p i + 1 + 1 + l + l + l + j = symOpPos l p i + (2 + l + l + l + j) by
      omega, symData_ops_op k p xIn hi (by rw [hop]; simp [symOpLen]; omega), hop]
    unfold encodeSymOp
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_right (by simp [encodeBitsBE_length]; omega),
      show ([true, true] ++ encodeBitsBE l trieRoot ++ encodeBitsBE l selOff ++
        encodeBitsBE l selLen).length = 2 + l + l + l by simp [encodeBitsBE_length]; omega,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact encodeBitsBE_getD hj
  have h37 := run_readReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 37) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 2 rfl (pos := symOpPos l p i + 1 + 1 + l + l + l)
    hl1 st3 false none none
    (hk_work st3 none (by dsimp only [st3, st2, st1]; omega) hlib
      (by rw [toBlocks_length]; simp only [regBlock]; split_ifs <;> omega))
    (by omega) h_qRep_bits (1 + p.numHid) hwh
  rw [Nat.mod_eq_of_lt (by omega : qRep < 2 ^ l)] at h37
  let st4 : SymTMState := { st3 with regs := Function.update st3.regs 2 qRep }
  have h38 := run_initBaseMark
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 38) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (dh := 1 + (symOpPos l p i + 1 + 1 + l + l + l + l)) hl1 st4 none none (by omega) hwh
    (hk_work st4 none (by dsimp only [st4, st3, st2, st1]; omega) hlib
      (by rw [toBlocks_length]; split_ifs <;> omega))
  have h39 := run_advanceBaseMarkLoop
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign (opB := 39) (opDone := 43)
    (opDec := 40) (opAdv := 41) (opJmp := 42)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl rfl rfl rfl rfl rfl
    (dh := 1 + (symOpPos l p i + 1 + 1 + l + l + l + l)) hl1 (by omega : selOff < 2 ^ l)
    (by omega) hwh st4 (by simp [st4, st3, st2, Function.update])
    (by dsimp only [st4, st3, st2, st1]; omega) none
    (fun m hm => hk_work st4 (some m) (by dsimp only [st4, st3, st2, st1]; omega) hlib
      (by rw [toBlocks_length]; split_ifs <;> omega))
    (hk_work { st4 with regs := Function.update st4.regs 0 0 } (some (0 + selOff))
      (by dsimp only [st4, st3, st2, st1]; omega) hlib
      (by rw [toBlocks_length]; simp only [regBlock]; split_ifs <;> omega))
  dsimp only at h39
  rw [Nat.zero_add] at h39
  let st5 : SymTMState := { st4 with regs := Function.update st4.regs 0 0 }
  have hwalk := run_lblS1Repeat_trieWalk hwf xIn hlen hwork yAssign
    (expIn := argSpecs.length) (rem := selLen) (step := selOff) (nodeIdx := trieRoot)
    (dh := 1 + (symOpPos l p i + 1 + 1 + l + l + l + l)) (wh := 1 + p.numHid) st5
    (by simp [st5, st4, st3, Function.update])
    (by simp [st5, st4, st3, st2, st1, Function.update])
    (by dsimp only [st5, st4, st3, st2, st1]; exact hbase) hlib
    (by dsimp only [st5, st4, st3, st2, st1]; omega) hresolve (by omega) hwh
  obtain ⟨stW, dhW, mW, hdhW, hf0W, hr1W, hr2W, hr5W, hbaseW, hlibW, ⟨hcktW, hnumW⟩, hsimW⟩ := hwalk
  rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
    show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at hsimW
  have hf0_W : stW.flags 0 = st.flags 0 := hf0W
  have hr1_W : stW.regs 1 = i := by rw [hr1W]; simp [st5, st4, st3, st2, st1, Function.update, hr1]
  have hr2_W : stW.regs 2 = qRep := by rw [hr2W]; simp [st5, st4, Function.update]
  have hbase_W : stW.base = st.base := hbaseW
  have hwalk_sim := ((((((h33.trans h34).trans h35).trans h36).trans h37).trans h38).trans
    h39).trans hsimW
  refine ⟨stW, dhW, mW, hdhW, hf0_W, hr1_W, hr2_W, hr5W, hbase_W, hlibW, ⟨hcktW, hnumW⟩,
    hwalk_sim.mono ?_⟩
  have hk_st5 : blockStart (st.toBlocks l false none none) 9 ≤ k :=
    hk_work st none (by omega) hlib (by rw [toBlocks_length, if_pos hlib]; try decide)
  have hk_st1 : blockStart (st1.toBlocks l false none none) 9 ≤ k :=
    hk_work st1 none (by dsimp only [st1]; omega) hlib
      (by rw [toBlocks_length, if_pos hlib]; try decide)
  have hk_st2 : blockStart (st2.toBlocks l false none none) 9 ≤ k :=
    hk_work st2 none (by dsimp only [st2, st1]; omega) hlib
      (by rw [toBlocks_length, if_pos hlib]; try decide)
  have hk_st3 : blockStart (st3.toBlocks l false none none) 9 ≤ k :=
    hk_work st3 none (by dsimp only [st3, st2, st1]; omega) hlib
      (by rw [toBlocks_length, if_pos hlib]; try decide)
  have hk_st4 : blockStart (st4.toBlocks l false none none) 9 ≤ k :=
    hk_work st4 none (by dsimp only [st4, st3, st2, st1]; omega) hlib
      (by rw [toBlocks_length, if_pos hlib]; try decide)
  have hbs5 : blockStart (st.toBlocks l false none none) (regBlock 5) ≤ k :=
    le_trans (blockStart_mono (by simp only [regBlock]; decide)) hk_st5
  have hbs0 : blockStart (st1.toBlocks l false none none) (regBlock 0) ≤ k :=
    le_trans (blockStart_mono (by simp only [regBlock]; decide)) hk_st1
  have hbs4 : blockStart (st2.toBlocks l false none none) (regBlock 4) ≤ k :=
    le_trans (blockStart_mono (by simp only [regBlock]; decide)) hk_st2
  have hbs2 : blockStart (st3.toBlocks l false none none) (regBlock 2) ≤ k :=
    le_trans (blockStart_mono (by simp only [regBlock]; decide)) hk_st3
  have hbs8_4 : blockStart (st4.toBlocks l false none none) 8 ≤ k :=
    le_trans (blockStart_mono (by decide : 8 ≤ 9)) hk_st4
  rw [show regBlock 5 = 5 by decide] at hbs5 ⊢
  rw [show regBlock 0 = 7 by decide] at hbs0 ⊢
  rw [show regBlock 4 = 4 by decide] at hbs4 ⊢
  rw [show regBlock 2 = 2 by decide] at hbs2 ⊢
  have hbase4_k : st4.base.length ≤ k := by dsimp only [st4, st3, st2, st1]; omega
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hm1 : (selOff + 1) * (24 * k + 120) ≤ 24 * (k + 15) ^ 2 := by
    have h1 : selOff + 1 ≤ k + 15 := by omega
    have h2 : 24 * k + 120 ≤ 24 * (k + 15) := by omega
    calc (selOff + 1) * (24 * k + 120) ≤ (k + 15) * (24 * (k + 15)) := Nat.mul_le_mul h1 h2
      _ = 24 * (k + 15) ^ 2 := by ring
  have hm2 : (selLen + 1) * (40 * (k + 15) ^ 2) ≤ 40 * (k + 15) ^ 3 := by
    have h1 : selLen + 1 ≤ k + 15 := by omega
    calc (selLen + 1) * (40 * (k + 15) ^ 2) ≤ (k + 15) * (40 * (k + 15) ^ 2) :=
        Nat.mul_le_mul_right _ h1
      _ = 40 * (k + 15) ^ 3 := by ring
  have hk48 : 48 ≤ k := by
    have hv : 1 ≤ vSymTM := by unfold vSymTM; rw [symProgLen_eq]; unfold microStride; decide
    have h_hdr : 48 ≤ symHdrLen k := by
      unfold symHdrLen; dsimp only
      have hm : 48 * 1 * 1 ≤ 48 * vSymTM * (8 + Nat.clog 2 (k + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 48 hv) (by omega)
      exact le_trans hm (Nat.le_add_left _ _)
    unfold symTotalLen at hlen
    exact le_trans h_hdr (le_trans (Nat.le_add_right _ _) hlen)
  have h4w2 : 48 * (k + 15) ≤ 4 * (k + 15) ^ 2 := by
    have h1 : 48 ≤ 4 * (k + 15) := by omega
    calc 48 * (k + 15) ≤ (4 * (k + 15)) * (k + 15) := Nat.mul_le_mul_right _ h1
      _ = 4 * (k + 15) ^ 2 := by ring
  have h28w3 : 28 * (k + 15) ^ 2 ≤ (k + 15) ^ 3 := by
    have h1 : 28 ≤ k + 15 := by omega
    calc 28 * (k + 15) ^ 2 ≤ (k + 15) * (k + 15) ^ 2 := Nat.mul_le_mul_right _ h1
      _ = (k + 15) ^ 3 := by ring
  clear h33 h34 h35 h36 h37 h38 h39 hsimW hwalk_sim h_trieRoot_bits h_selOff_bits
  clear h_selLen_bits h_qRep_bits hresolve hargs_wf
  omega

private lemma run_lblS1Repeat_pre {k : ℕ} {p : SymbolicTermProg}
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (hcount : p.maxCount ≤ k) (yAssign : ℕ → Bool)
    {i trieRoot selOff selLen qRep : ℕ} {argSpecs : List (ℕ × ℕ)}
    (hi : i < p.ops.length)
    (hop : p.ops[i]'hi = .s1Repeat trieRoot selOff selLen qRep argSpecs)
    (st : SymTMState) (hr1 : st.regs 1 = i)
    (hbase : st.base.length = p.numIn + p.numHid) (hlib : st.lib = []) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let selBits := List.ofFn (fun j : Fin selLen => st.base.getD (selOff + j.val) false)
    let cktIdx := evalTrie p.trie trieRoot selBits
    ∃ (st71 : SymTMState) (dhW : ℕ),
      dhW ≤ d ∧ st71.flags 0 = st.flags 0 ∧ st71.flags 1 = true ∧ st71.flags 2 = false ∧
        st71.regs 1 = i ∧ st71.regs 2 = qRep ∧ st71.regs 3 = 0 ∧ st71.regs 5 = cktIdx ∧
        st71.base = st.base ∧ st71.lib = [] ∧
        (∃ hc : cktIdx < p.lib.length, (p.lib[cktIdx]'hc).numIn = argSpecs.length) ∧
        Simulates d k prog xData yAssign
          ⟨33 * microStride, 1 + (symOpPos l p i + 1), 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st.toBlocks l false none none))⟩
          ⟨(if st71.regs 2 % 2 ^ l = 0 then 126 else 128) * microStride, dhW,
            1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st71.toBlocks l false none none))⟩
          (42 * (k + 15) ^ 3) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have hwh : 1 + p.numHid ≤ k + 1 := by omega
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hk_work : ∀ (s : SymTMState) (m : Option ℕ) {b : ℕ},
      s.base.length ≤ p.numIn + p.numHid → s.lib = [] →
      b ≤ (s.toBlocks l false m none).length → blockStart (s.toBlocks l false m none) b ≤ k :=
    fun s m {b} hb hl hbi => blockStart_toBlocks_le_work hwork hb (by simp [hl]) false m none hbi
  obtain ⟨stW, dhW, mW, hdhW, hf0W, hr1W, hr2W, hr5W, hbaseW, hlibW, ⟨hcktW, hnumW⟩, hwalk⟩ :=
    run_lblS1Repeat_pre_walk hwf xIn hlen hwork hcount yAssign hi hop st hr1 hbase hlib
  rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
    show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at hwalk
  have hbase_stW : stW.base.length = p.numIn + p.numHid := by rw [hbaseW, hbase]
  have hstW_bs9 : blockStart (stW.toBlocks l false (some mW) none) 9 ≤ k :=
    hk_work stW (some mW) (by omega) hlibW (by rw [toBlocks_length, if_pos hlibW])
  have h68 := run_clearBaseMarks
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 68) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl (dh := dhW) hl1 stW (some mW) none (by omega) hwh hstW_bs9
  have h69 := run_setFlag
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 69) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (f := 2) (v := false) rfl l stW false none none dhW
    (1 + p.numHid)
  let st69 : SymTMState := { stW with flags := Function.update stW.flags 2 false }
  have h70 := run_setFlag
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 70) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (f := 1) (v := true) rfl l st69 false none none dhW
    (1 + p.numHid)
  let st70 : SymTMState := { st69 with flags := Function.update st69.flags 1 true }
  have h70_bs3 : blockStart (st70.toBlocks l false none none) (regBlock 3 + 1) ≤ k :=
    hk_work st70 none (by dsimp only [st70, st69]; omega) hlibW
      (by rw [toBlocks_length, if_pos hlibW]; simp only [regBlock]; decide)
  have h71 := run_zeroReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 71) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 3 rfl (dh := dhW) hl1 st70 false none none h70_bs3
    (by omega) (1 + p.numHid) hwh
  let st71 : SymTMState := { st70 with regs := Function.update st70.regs 3 0 }
  have hst71_eq :
      ({ flags := st70.flags, regs := Function.update st70.regs 3 0,
          base := st70.base, lib := st70.lib } : SymTMState) = st71 :=
    symTMState_eq_iff _ _ rfl rfl rfl rfl
  dsimp only at h71
  rw [hst71_eq] at h71
  have h71_bs8 : blockStart (st71.toBlocks l false none none) 8 ≤ k :=
    hk_work st71 none (by dsimp only [st71, st70, st69]; omega) hlibW
      (by rw [toBlocks_length, if_pos hlibW]; decide)
  have h71_bs3 : blockStart (st71.toBlocks l false none none) (regBlock 2 + 1) ≤ k :=
    le_trans (blockStart_mono (by rw [show regBlock 2 + 1 = 3 by decide]; decide)) h71_bs8
  have h72 := run_branchRegZero
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 72) (onZero := 126) (onNonZero := 128) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) 2 rfl
    (dh := dhW) hl1 st71 false none none h71_bs3 (by omega) (1 + p.numHid) hwh
  have hr2_71 : st71.regs 2 = qRep := by rw [← hr2W]; simp [st71, st70, st69, Function.update]
  have hr1_71 : st71.regs 1 = i := by rw [← hr1W]; simp [st71, st70, st69, Function.update]
  have hf0_71 : st71.flags 0 = st.flags 0 := by
    rw [← hf0W]; simp [st71, st70, st69, Function.update]
  have hf1_71 : st71.flags 1 = true := by simp [st71, st70, Function.update]
  have hf2_71 : st71.flags 2 = false := by simp [st71, st70, st69, Function.update]
  have hr3_71 : st71.regs 3 = 0 := by simp [st71, Function.update]
  have hr5_71 : st71.regs 5 = evalTrie p.trie trieRoot
      (List.ofFn (fun j : Fin selLen => st.base.getD (selOff + j.val) false)) := by
    rw [← hr5W]; simp [st71, st70, st69, Function.update]
  have hbase_71 : st71.base = st.base := hbaseW
  have hlib_71 : st71.lib = [] := hlibW
  have htot_sim := (((((hwalk.trans h68).trans h69).trans h70).trans h71).trans h72)
  refine ⟨st71, dhW, hdhW, hf0_71, hf1_71, hf2_71, hr1_71, hr2_71, hr3_71, hr5_71,
    hbase_71, hlib_71, ⟨hcktW, hnumW⟩, htot_sim.mono ?_⟩
  have hk_st70 : blockStart (st70.toBlocks l false none none) 9 ≤ k :=
    hk_work st70 none (by dsimp only [st70, st69]; omega) hlibW
      (by rw [toBlocks_length, if_pos hlibW])
  have hbs8_W : blockStart (stW.toBlocks l false (some mW) none) 8 ≤ k :=
    le_trans (blockStart_mono (by decide : 8 ≤ 9)) hstW_bs9
  have hbs3_70 : blockStart (st70.toBlocks l false none none) (regBlock 3) ≤ k :=
    le_trans (blockStart_mono (by simp only [regBlock]; decide)) hk_st70
  have hbs2_71 : blockStart (st71.toBlocks l false none none) (regBlock 2) ≤ k :=
    le_trans (blockStart_mono (by simp only [regBlock]; decide)) h71_bs3
  rw [show regBlock 3 = 3 by decide] at hbs3_70 ⊢
  rw [show regBlock 2 = 2 by decide] at hbs2_71 ⊢
  have hk48 : 48 ≤ k := by
    have hv : 1 ≤ vSymTM := by unfold vSymTM; rw [symProgLen_eq]; unfold microStride; decide
    have h_hdr : 48 ≤ symHdrLen k := by
      unfold symHdrLen; dsimp only
      have hm : 48 * 1 * 1 ≤ 48 * vSymTM * (8 + Nat.clog 2 (k + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 48 hv) (by omega)
      exact le_trans hm (Nat.le_add_left _ _)
    unfold symTotalLen at hlen
    exact le_trans h_hdr (le_trans (Nat.le_add_right _ _) hlen)
  have h30w3 : 30 * (k + 15) ≤ (k + 15) ^ 3 := by
    have h30 : 30 ≤ k + 15 := by omega
    calc 30 * (k + 15) ≤ (k + 15) * (k + 15) := Nat.mul_le_mul_right _ h30
      _ ≤ (k + 15) * (k + 15) * (k + 15) :=
        Nat.le_mul_of_pos_right ((k + 15) * (k + 15)) (Nat.succ_pos _)
      _ = (k + 15) ^ 3 := by ring
  have hbaseW_k : stW.base.length ≤ k := by omega
  clear hwalk h68 h69 h70 h71 h72 htot_sim
  rw [show (2 : Fin 5).val = 2 by decide, show (1 : Fin 5).val = 1 by decide]
  generalize blockStart (stW.toBlocks l false (some mW) none) 8 = bW at hbs8_W ⊢
  generalize blockStart (st70.toBlocks l false none none) 3 = b3 at hbs3_70 ⊢
  generalize blockStart (st71.toBlocks l false none none) 2 = b2 at hbs2_71 ⊢
  generalize stW.base.length = sw at hbaseW_k ⊢
  have h1 : 4 * bW + 6 * sw ≤ 4 * k + 6 * k :=
    Nat.add_le_add (Nat.mul_le_mul_left 4 hbs8_W) (Nat.mul_le_mul_left 6 hbaseW_k)
  have h2 : 4 * b3 + 6 * l ≤ 4 * k + 6 * k :=
    Nat.add_le_add (Nat.mul_le_mul_left 4 hbs3_70) (Nat.mul_le_mul_left 6 hlk)
  have h3 : 4 * b2 + 6 * l ≤ 4 * k + 6 * k :=
    Nat.add_le_add (Nat.mul_le_mul_left 4 hbs2_71) (Nat.mul_le_mul_left 6 hlk)
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) (by decide : 97 ≤ 450)
  have hrest_le :
      (4 * bW + 6 * sw + 46) + (2 * (2 + 1) + 1) + (2 * (1 + 1) + 1) +
        (4 * b3 + 4 * 3 + 6 * l + 9) + (4 * b2 + 4 * 2 + 6 * l + 10) ≤ (k + 15) ^ 3 := by
    rw [show (4 * bW + 6 * sw + 46) + (2 * (2 + 1) + 1) + (2 * (1 + 1) + 1) +
      (4 * b3 + 4 * 3 + 6 * l + 9) + (4 * b2 + 4 * 2 + 6 * l + 10) =
      (((4 * bW + 6 * sw) + (4 * b3 + 6 * l)) + (4 * b2 + 6 * l)) + 97 by ring]
    rw [show (((4 * k + 6 * k) + (4 * k + 6 * k)) + (4 * k + 6 * k)) + 450 =
      30 * (k + 15) by ring] at hsum
    exact le_trans hsum h30w3
  rw [show 41 * (k + 15) ^ 3 + (4 * bW + 6 * sw + 46) + (2 * (2 + 1) + 1) + (2 * (1 + 1) + 1) +
    (4 * b3 + 4 * 3 + 6 * l + 9) + (4 * b2 + 4 * 2 + 6 * l + 10) =
    41 * (k + 15) ^ 3 + ((4 * bW + 6 * sw + 46) + (2 * (2 + 1) + 1) + (2 * (1 + 1) + 1) +
      (4 * b3 + 4 * 3 + 6 * l + 9) + (4 * b2 + 4 * 2 + 6 * l + 10)) by ring,
    show 42 * (k + 15) ^ 3 = 41 * (k + 15) ^ 3 + (k + 15) ^ 3 by ring]
  exact Nat.add_le_add_left hrest_le _

lemma run_lblS1Repeat {k : ℕ} {p : SymbolicTermProg}
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (hcount : p.maxCount ≤ k) (yAssign : ℕ → Bool)
    {i trieRoot selOff selLen qRep : ℕ} {argSpecs : List (ℕ × ℕ)}
    (hi : i < p.ops.length)
    (hop : p.ops[i]'hi = .s1Repeat trieRoot selOff selLen qRep argSpecs)
    (st : SymTMState) (hr1 : st.regs 1 = i)
    (hbase : st.base.length = p.numIn + p.numHid) (hlib : st.lib = []) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let selBits := List.ofFn (fun j : Fin selLen => st.base.getD (selOff + j.val) false)
    let cktIdx := evalTrie p.trie trieRoot selBits
    if qRep = 0 then
      ∃ (st' : SymTMState) (dh' : ℕ),
        dh' ≤ d ∧ st'.flags 0 = st.flags 0 ∧ st'.flags 1 = true ∧ st'.regs 1 = i ∧
          st'.regs 2 = 0 ∧ st'.base = st.base ∧ st'.lib = [] ∧
          Simulates d k prog xData yAssign
            ⟨33 * microStride, 1 + (symOpPos l p i + 1), 1 + p.numHid, 0,
              symTapeOfList k (flattenBlocks (st.toBlocks l false none none))⟩
            ⟨126 * microStride, dh', 1 + p.numHid, 0,
              symTapeOfList k (flattenBlocks (st'.toBlocks l false none none))⟩
            (45 * (k + 15) ^ 3)
    else
      ∃ (st' : SymTMState),
        st'.flags 0 = st.flags 0 ∧ st'.flags 1 = true ∧ st'.flags 2 = false ∧
          st'.regs 1 = i ∧ st'.regs 2 = qRep ∧ st'.regs 3 = 0 ∧ st'.regs 5 = cktIdx ∧
          st'.base = st.base ∧ st'.lib = [] ∧
          (∃ hc : cktIdx < p.lib.length, (p.lib[cktIdx]'hc).numIn = argSpecs.length) ∧
          Simulates d k prog xData yAssign
            ⟨33 * microStride, 1 + (symOpPos l p i + 1), 1 + p.numHid, 0,
              symTapeOfList k (flattenBlocks (st.toBlocks l false none none))⟩
            ⟨73 * microStride, 1 + (symOpPos l p i + symOpHeadLen l (p.ops[i]'hi)),
              1 + p.numHid, 0,
              symTapeOfList k (flattenBlocks (st'.toBlocks l false none none))⟩
            (45 * (k + 15) ^ 3) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have hwh : 1 + p.numHid ≤ k + 1 := by omega
  have hqRep_le : qRep ≤ k := by
    have := maxCount_ge (List.getElem_mem hi)
    rw [hop] at this; simp only [SymOp.repCount] at this; omega
  have hk_work : ∀ (s : SymTMState) (m : Option ℕ) {b : ℕ},
      s.base.length ≤ p.numIn + p.numHid → s.lib = [] →
      b ≤ (s.toBlocks l false m none).length → blockStart (s.toBlocks l false m none) b ≤ k :=
    fun s m {b} hb hl hbi => blockStart_toBlocks_le_work hwork hb (by simp [hl]) false m none hbi
  obtain ⟨st71, dhW, hdhW, hf0_71, hf1_71, hf2_71, hr1_71, hr2_71, hr3_71, hr5_71,
    hbase_71, hlib_71, ⟨hcktW, hnumW⟩, hpre72⟩ :=
    run_lblS1Repeat_pre hwf xIn hlen hwork hcount yAssign hi hop st hr1 hbase hlib
  dsimp only at hcktW hnumW hpre72 ⊢
  rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
    show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at hpre72
  have h71_bs8 : blockStart (st71.toBlocks l false none none) 8 ≤ k :=
    le_trans (blockStart_mono (by decide : 8 ≤ 9))
      (hk_work st71 none (by rw [hbase_71, hbase]) hlib_71
        (by rw [toBlocks_length, if_pos hlib_71]))
  split_ifs with hq0
  · subst hq0
    have hr2_71_eq0 : st71.regs 2 % 2 ^ l = 0 := by rw [hr2_71, Nat.zero_mod]
    have h72_if := sym_sim_tgt_state hpre72 (congrArg (· * microStride) (if_pos hr2_71_eq0))
    exact ⟨st71, dhW, hdhW, hf0_71, hf1_71, hr1_71, hr2_71, hbase_71, hlib_71,
      h72_if.mono (Nat.mul_le_mul_right _ (by decide))⟩
  · have hr2_71_mod : st71.regs 2 % 2 ^ l ≠ 0 := by
      rw [hr2_71, Nat.mod_eq_of_lt (by omega)]; exact hq0
    have h72_if := sym_sim_tgt_state hpre72 (congrArg (· * microStride) (if_neg hr2_71_mod))
    have hseek := run_lblSeekOps xIn hlen yAssign st71 false none none h71_bs8
      (dh := dhW) (wh := 1 + p.numHid) hdhW hwh hr1_71 (by omega) (fun _ => hi)
    have hr2_71_mod' : st71.regs 2 % 2 ^ Nat.clog 2 (k + 2) ≠ 0 := hr2_71_mod
    obtain ⟨_, hseek_sim⟩ := sym_if_neg_elim hr2_71_mod' hseek
    let st71_6 : SymTMState := { st71 with regs := Function.update st71.regs 6 i }
    let st' : SymTMState := { st71_6 with regs := Function.update st71_6.regs 6 0 }
    rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
      show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl,
      show ({ st71_6 with regs := Function.update st71_6.regs 6 0 } : SymTMState) = st' from rfl]
      at hseek_sim
    have htot_sim := h72_if.trans hseek_sim
    have hk384 : 384 ≤ k := by
      have hv : 1 ≤ vSymTM := by
        unfold vSymTM; rw [symProgLen_eq]; unfold microStride; decide
      have h_hdr : 384 ≤ symHdrLen k := by
        unfold symHdrLen; dsimp only
        have hm : 48 * 1 * 8 ≤ 48 * vSymTM * (8 + Nat.clog 2 (k + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 48 hv) (Nat.le_add_right 8 _)
        exact le_trans hm (Nat.le_add_left _ _)
      have h_tot : symHdrLen k ≤ k := by
        unfold symTotalLen at hlen
        exact le_trans (Nat.le_add_right _ _) hlen
      exact le_trans h_hdr h_tot
    have h200 : 200 ≤ 3 * (k + 15) := by
      rw [show 3 * (k + 15) = 3 * k + 45 by ring]
      exact le_trans (by decide : 200 ≤ 3 * 384 + 45)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hk384) 45)
    have h200w2 : 200 * (k + 15) ^ 2 ≤ 3 * (k + 15) ^ 3 := by
      calc 200 * (k + 15) ^ 2 ≤ (3 * (k + 15)) * (k + 15) ^ 2 := Nat.mul_le_mul_right _ h200
        _ = 3 * (k + 15) ^ 3 := by ring
    have hbound : 42 * (k + 15) ^ 3 + 200 * (k + 15) ^ 2 ≤ 45 * (k + 15) ^ 3 := by
      refine le_trans (Nat.add_le_add_left h200w2 (42 * (k + 15) ^ 3)) ?_
      rw [show 42 * (k + 15) ^ 3 + 3 * (k + 15) ^ 3 = 45 * (k + 15) ^ 3 by ring]
    exact ⟨st', hf0_71, hf1_71, hf2_71,
      by dsimp only [st', st71_6]
         rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hr1_71,
      by dsimp only [st', st71_6]
         rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hr2_71,
      by dsimp only [st', st71_6]
         rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hr3_71,
      by dsimp only [st', st71_6]
         rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hr5_71,
      hbase_71, hlib_71, ⟨hcktW, hnumW⟩, htot_sim.mono hbound⟩

private lemma run_addR3MulLoop {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {l dh wh rem st_r0_val st_r3_val : ℕ} (hl1 : 1 ≤ l) (hpow_rem : rem < 2 ^ l)
    (hpow_sum : st_r0_val + rem * st_r3_val < 2 ^ l)
    (hdh : dh ≤ d) (hwh : wh ≤ k + 1) (st : SymTMState)
    (hr0 : st.regs 0 = st_r0_val) (hr3 : st.regs 3 = st_r3_val) (hr6 : st.regs 6 = rem)
    (t : Bool) (bm lm : Option ℕ)
    (hk8 : blockStart (st.toBlocks l t bm lm) 8 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with
      regs := Function.update (Function.update st.regs 6 0) 0 (st_r0_val + rem * st_r3_val) }
    Simulates d k prog xData yAssign
      ⟨77 * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨81 * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      ((rem + 1) * (25 * (k + 15) ^ 2)) := by
  induction rem generalizing st st_r0_val with
  | zero =>
    have hst_eq : ({ st with
        regs := (Function.update (Function.update st.regs 6 0) 0 (st_r0_val + 0 * st_r3_val)) } :
        SymTMState) = st := by
      refine symTMState_eq_iff _ _ rfl ?_ rfl rfl
      funext j; fin_cases j <;> simp [Function.update, hr0, hr6]
    have hk7 : blockStart (st.toBlocks l t bm lm) (regBlock 6 + 1) ≤ k :=
      le_trans (blockStart_mono (by rw [show regBlock 6 + 1 = 7 by decide]; decide)) hk8
    have hbr := run_branchRegZero
      (h := h) (data := data) htot xData yAssign
      (opIdx := 77) (onZero := 81) (onNonZero := 78) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) 6 rfl (dh := dh)
      hl1 st t bm lm hk7 (by omega) wh hwh
    dsimp only at hbr ⊢
    rw [hr6, Nat.zero_mod, if_pos rfl] at hbr
    rw [hst_eq]
    refine hbr.mono ?_
    have hk6 : blockStart (st.toBlocks l t bm lm) 6 ≤ k :=
      le_trans (blockStart_mono (by rw [show regBlock 6 = 6 by decide]; decide)) hk7
    have hl_k : l ≤ k := by
      have h8 := blockStart_toBlocks_le8 l st t bm lm le_rfl
      simp only [Nat.reduceEqDiff, ↓reduceIte] at h8
      omega
    have hpow := sym_w_le_w2 k
    rw [show regBlock 6 = 6 by decide]
    omega
  | succ rem' ih =>
    have hk7 : blockStart (st.toBlocks l t bm lm) (regBlock 6 + 1) ≤ k :=
      le_trans (blockStart_mono (by rw [show regBlock 6 + 1 = 7 by decide]; decide)) hk8
    have hbr := run_branchRegZero
      (h := h) (data := data) htot xData yAssign
      (opIdx := 77) (onZero := 81) (onNonZero := 78) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) 6 rfl (dh := dh)
      hl1 st t bm lm hk7 (by omega) wh hwh
    have hr6_mod : st.regs 6 % 2 ^ l = rem' + 1 := by
      rw [hr6]; exact Nat.mod_eq_of_lt hpow_rem
    dsimp only at hbr
    rw [if_neg (by omega)] at hbr
    have hdec := run_decReg
      (h := h) (data := data) htot xData yAssign (opIdx := 78) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) 6 rfl (dh := dh) hl1 st t bm lm hk7 (by rw [hr6_mod]; omega)
      (by omega) wh hwh
    let st1 : SymTMState := { st with regs := Function.update st.regs 6 (st.regs 6 - 1) }
    have hst1_bs8 : blockStart (st1.toBlocks l t bm lm) 8 ≤ k := by
      have hk := hk8
      rw [blockStart_toBlocks_le8 l st t bm lm le_rfl] at hk
      rw [blockStart_toBlocks_le8 l st1 t bm lm le_rfl]
      exact hk
    have hadd := run_addR3ToR0
      (h := h) (data := data) htot xData yAssign (opIdx := 79) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl (dh := dh) hl1 st1 t bm lm (by omega) hwh hst1_bs8
    let st2 : SymTMState := { st1 with
      regs := (Function.update st1.regs 0 ((st1.regs 0 + st1.regs 3) % 2 ^ l)) }
    have hst2_bs8 : blockStart (st2.toBlocks l t bm lm) 8 ≤ k := by
      have hk := hk8
      rw [blockStart_toBlocks_le8 l st t bm lm le_rfl] at hk
      rw [blockStart_toBlocks_le8 l st2 t bm lm le_rfl]
      exact hk
    have hsum1_lt : st_r0_val + st_r3_val < 2 ^ l := by
      have : st_r3_val ≤ (rem' + 1) * st_r3_val :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    have hst2_r0 : st2.regs 0 = st_r0_val + st_r3_val := by
      simp only [st2, st1, Function.update, hr0, hr3]
      exact Nat.mod_eq_of_lt hsum1_lt
    have hst2_r3 : st2.regs 3 = st_r3_val := by simp [st2, st1, Function.update, hr3]
    have hst2_r6 : st2.regs 6 = rem' := by simp [st2, st1, Function.update, hr6]
    have hwt_st2 : blockStart (st2.toBlocks l t bm lm) 8 ≤ k := hst2_bs8
    have hjmp := run_jump
      (h := h) (data := data) htot xData yAssign (opIdx := 80) (target := 77)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl dh wh 0
      (Nat.zero_lt_succ k)
      (symTapeOfList k (flattenBlocks (st2.toBlocks l t bm lm)))
    have hsum_rem' : (st_r0_val + st_r3_val) + rem' * st_r3_val < 2 ^ l := by
      rw [show (st_r0_val + st_r3_val) + rem' * st_r3_val =
        st_r0_val + (rem' + 1) * st_r3_val by ring]
      exact hpow_sum
    have hih := ih (st_r0_val := st_r0_val + st_r3_val) (by omega) hsum_rem' st2
      hst2_r0 hst2_r3 hst2_r6 hst2_bs8
    have hst2_eq : { st2 with
        regs := (Function.update (Function.update st2.regs 6 0) 0
          (st_r0_val + st_r3_val + rem' * st_r3_val)) } =
        { st with
          regs := (Function.update (Function.update st.regs 6 0) 0
            (st_r0_val + (rem' + 1) * st_r3_val)) } := by
      refine symTMState_eq_iff _ _ rfl ?_ rfl rfl
      funext j; fin_cases j <;> (simp [st2, st1, Function.update]; try ring)
    rw [hst2_eq] at hih
    refine ((((hbr.trans hdec).trans hadd).trans hjmp).trans hih).mono ?_
    have hk6 : blockStart (st.toBlocks l t bm lm) 6 ≤ k :=
      le_trans (blockStart_mono (by rw [show regBlock 6 = 6 by decide]; decide)) hk7
    have hl_k : l ≤ k := by
      have h8 := blockStart_toBlocks_le8 l st t bm lm le_rfl
      simp only [Nat.reduceEqDiff, ↓reduceIte] at h8
      omega
    have hadd_c := sym_addR3_cost_le hl_k
    have hk_w := sym_w_le_w2 k
    have hmul : (rem' + 1 + 1) * (25 * (k + 15) ^ 2) =
        (rem' + 1) * (25 * (k + 15) ^ 2) + 25 * (k + 15) ^ 2 := Nat.add_one_mul _ _
    have h5w : 20 * (k + 15) ≤ 5 * (k + 15) ^ 2 := by
      have h1 : 20 ≤ 5 * (k + 15) := by omega
      calc 20 * (k + 15) ≤ (5 * (k + 15)) * (k + 15) := Nat.mul_le_mul_right _ h1
        _ = 5 * (k + 15) ^ 2 := by ring
    rw [show regBlock 6 = 6 by decide]
    rw [hmul]
    omega

private lemma run_lblArgsLoop_step {k : ℕ} {p : SymbolicTermProg}
    (xIn : Fin p.numIn → Bool) (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (yAssign : ℕ → Bool) {i r count aIdx : ℕ} (hi : i < p.ops.length)
    (hr_lt : r < count)
    (hargs_wf : ∀ a ∈ symOpArgs (p.ops[i]'hi),
      a.1 ≤ p.numIn + p.numHid ∧ a.2 ≤ p.numIn + p.numHid ∧
        ∀ r' < count, a.1 + r' * a.2 < p.numIn + p.numHid)
    (hmax_lib : (symOpArgs (p.ops[i]'hi)).length ≤ maxLibWires p)
    (st : SymTMState) (hr3 : st.regs 3 = r)
    (hbase : st.base.length = p.numIn + p.numHid)
    (ha_lt : aIdx < (symOpArgs (p.ops[i]'hi)).length)
    (hlib : st.lib = ((symOpArgs (p.ops[i]'hi)).take aIdx).map
      (fun a => st.base.getD (a.1 + r * a.2) false)) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let args := symOpArgs (p.ops[i]'hi)
    let posArgs := symOpPos l p i + symOpHeadLen l (p.ops[i]'hi)
    ∃ st' : SymTMState,
      st'.flags 0 = st.flags 0 ∧ st'.flags 1 = st.flags 1 ∧ st'.flags 2 = st.flags 2 ∧
        st'.regs 1 = st.regs 1 ∧ st'.regs 2 = st.regs 2 ∧ st'.regs 3 = st.regs 3 ∧
        st'.regs 5 = st.regs 5 ∧ st'.base = st.base ∧
        st'.lib = (args.take (aIdx + 1)).map (fun a => st.base.getD (a.1 + r * a.2) false) ∧
        Simulates d k prog xData yAssign
          ⟨73 * microStride, 1 + (posArgs + aIdx * (2 * l + 1)), 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st.toBlocks l false none none))⟩
          ⟨73 * microStride, 1 + (posArgs + (aIdx + 1) * (2 * l + 1)), 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st'.toBlocks l false none none))⟩
          (30 * (k + 15) ^ 3) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  set op := p.ops[i]'hi
  set args := symOpArgs op
  set posArgs := symOpPos l p i + symOpHeadLen l op
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have hwh : 1 + p.numHid ≤ k + 1 := by omega
  have hpos_end : symOpPos l p (i + 1) + 1 ≤ d :=
    symOpPos_le_d (k := k) (p := p) (xIn := xIn) (i + 1)
  rw [symOpPos_succ hi, ← symOpHeadLen_add_args l op] at hpos_end
  dsimp only [d, args, posArgs] at hpos_end
  have hlib_len : st.lib.length = aIdx := by rw [hlib, List.length_map, List.length_take]; omega
  have hk_work : ∀ (s : SymTMState) (m : Option ℕ) {b : ℕ},
      s.base.length ≤ p.numIn + p.numHid → s.lib.length ≤ maxLibWires p →
      b ≤ (s.toBlocks l false m none).length → blockStart (s.toBlocks l false m none) b ≤ k :=
    fun s m {b} hb hl hbi => blockStart_toBlocks_le_work hwork hb hl false m none hbi
  have hpos_cur :
      posArgs + aIdx * (2 * l + 1) + (2 * l + 1) + 1 ≤ (encodeSymData k p xIn).length := by
    have hm1 : aIdx + 1 ≤ args.length := ha_lt
    have hm2 : (aIdx + 1) * (2 * l + 1) ≤ args.length * (2 * l + 1) :=
      Nat.mul_le_mul_right _ hm1
    have hs : (aIdx + 1) * (2 * l + 1) = aIdx * (2 * l + 1) + (2 * l + 1) := Nat.add_one_mul _ _
    dsimp only [args, posArgs] at hm2 ⊢
    omega
  have hbr := run_branchData
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 73) (onZero := 90) (onOne := 74) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
    (pos := posArgs + aIdx * (2 * l + 1)) (by dsimp only [posArgs]; omega) (1 + p.numHid) 0
    (Nat.zero_lt_succ k) (symTapeOfList k (flattenBlocks (st.toBlocks l false none none)))
  have hbit0 : xData (posArgs + aIdx * (2 * l + 1)) = true := by
    dsimp only [xData]
    rw [← Nat.add_zero (posArgs + aIdx * (2 * l + 1)),
      symData_op_arg_bit k p xIn hi ha_lt (by omega)]
    rfl
  dsimp only at hbr
  rw [hbit0] at hbr; simp only [↓reduceIte] at hbr
  have h74 := run_moveDataRight1
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 74) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl (pos := posArgs + aIdx * (2 * l + 1))
    (by dsimp only [posArgs]; omega) (1 + p.numHid) 0 (by omega)
    (symTapeOfList k (flattenBlocks (st.toBlocks l false none none)))
  set arg := args[aIdx]'ha_lt
  have harg_wf := hargs_wf arg (List.getElem_mem ha_lt)
  have h_off_bits : ∀ j < l,
      xData (posArgs + aIdx * (2 * l + 1) + 1 + j) = arg.1.testBit (l - 1 - j) := by
    intro j hj
    dsimp only [xData]
    rw [show posArgs + aIdx * (2 * l + 1) + 1 + j =
      posArgs + aIdx * (2 * l + 1) + (1 + j) by omega,
      symData_op_arg_bit k p xIn hi ha_lt (by omega)]
    unfold encodeArg
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD]
    exact encodeBitsBE_getD hj
  have h75 := run_readReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 75) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 0 rfl (pos := posArgs + aIdx * (2 * l + 1) + 1)
    hl1 st false none none
    (hk_work st none (by omega) (by rw [hlib_len]; omega)
      (by rw [toBlocks_length]; simp only [regBlock]; split_ifs <;> omega))
    (by omega) h_off_bits (1 + p.numHid) hwh
  rw [Nat.mod_eq_of_lt (by omega : arg.1 < 2 ^ l)] at h75
  let st1 : SymTMState := { st with regs := Function.update st.regs 0 arg.1 }
  have h_str_bits : ∀ j < l,
      xData (posArgs + aIdx * (2 * l + 1) + 1 + l + j) = arg.2.testBit (l - 1 - j) := by
    intro j hj
    dsimp only [xData]
    rw [show posArgs + aIdx * (2 * l + 1) + 1 + l + j =
      posArgs + aIdx * (2 * l + 1) + (1 + l + j) by omega,
      symData_op_arg_bit k p xIn hi ha_lt (by omega)]
    unfold encodeArg
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp [encodeBitsBE_length]; omega),
      show ([true] ++ encodeBitsBE l arg.1).length = 1 + l by simp [encodeBitsBE_length]; omega,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact encodeBitsBE_getD hj
  have h76 := run_readReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 76) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 6 rfl (pos := posArgs + aIdx * (2 * l + 1) + 1 + l)
    hl1 st1 false none none
    (hk_work st1 none (by dsimp only [st1]; omega) (by dsimp only [st1]; omega)
      (by rw [toBlocks_length]; simp only [regBlock]; split_ifs <;> omega))
    (by omega) h_str_bits (1 + p.numHid) hwh
  rw [Nat.mod_eq_of_lt (by omega : arg.2 < 2 ^ l)] at h76
  let st2 : SymTMState := { st1 with regs := Function.update st1.regs 6 arg.2 }
  have h_prod_lt : arg.1 + arg.2 * r < 2 ^ l := by
    have hm := harg_wf.2.2 r hr_lt
    rw [Nat.mul_comm] at hm
    omega
  have hst2_bs8 : blockStart (st2.toBlocks l false none none) 8 ≤ k :=
    hk_work st2 none (by dsimp only [st2, st1]; omega) (by dsimp only [st2, st1]; omega)
      (by rw [toBlocks_length]; split_ifs <;> omega)
  have h77 := run_addR3MulLoop
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (dh := 1 + (posArgs + aIdx * (2 * l + 1) + 1 + l + l))
    hl1 (by omega : arg.2 < 2 ^ l) h_prod_lt
    (by omega) hwh st2 (by simp [st2, st1, Function.update])
    (by simp [st2, st1, Function.update, hr3]) (by simp [st2, Function.update])
    false none none hst2_bs8
  let st3 : SymTMState := { st2 with
    regs := (Function.update (Function.update st2.regs 6 0) 0 (arg.1 + arg.2 * r)) }
  have hst3_bs9 : blockStart (st3.toBlocks l false none none) 9 ≤ k :=
    hk_work st3 none (by dsimp only [st3, st2, st1]; omega) (by dsimp only [st3, st2, st1]; omega)
      (by rw [toBlocks_length]; split_ifs <;> omega)
  have h81 := run_initBaseMark
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 81) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (dh := 1 + (posArgs + aIdx * (2 * l + 1) + 1 + l + l)) hl1 st3 none none
    (by omega) hwh hst3_bs9
  let mTarget := arg.1 + r * arg.2
  have hmTarget_eq : arg.1 + arg.2 * r = mTarget := by ring
  have hmTarget_lt : mTarget < p.numIn + p.numHid := harg_wf.2.2 r hr_lt
  have h82 := run_advanceBaseMarkLoop
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign (opB := 82) (opDone := 86)
    (opDec := 83) (opAdv := 84) (opJmp := 85)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl rfl rfl rfl rfl rfl
    (dh := 1 + (posArgs + aIdx * (2 * l + 1) + 1 + l + l)) hl1
    (by rw [← hmTarget_eq]; exact h_prod_lt) (by omega) hwh st3
    (by simp [st3, Function.update, hmTarget_eq]) (by dsimp only [st3, st2, st1]; omega) none
    (fun m _ => hk_work st3 (some m) (by dsimp only [st3, st2, st1]; omega)
      (by dsimp only [st3, st2, st1]; omega)
      (by rw [toBlocks_length]; split_ifs <;> omega))
    (hk_work { st3 with regs := Function.update st3.regs 0 0 } (some (0 + mTarget))
      (by dsimp only [st3, st2, st1]; omega) (by dsimp only [st3, st2, st1]; omega)
      (by rw [toBlocks_length]; simp only [regBlock]; split_ifs <;> omega))
  dsimp only at h82
  rw [Nat.zero_add] at h82
  let st4 : SymTMState := { st3 with regs := Function.update st3.regs 0 0 }
  have hmTarget_st4 : mTarget < st4.base.length := by dsimp only [st4, st3, st2, st1]; omega
  have h86 := run_readMarkedBaseToB1
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 86) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (dh := 1 + (posArgs + aIdx * (2 * l + 1) + 1 + l + l)) hl1 st4 hmTarget_st4 none
    (by omega) hwh
    (hk_work st4 (some mTarget) (by dsimp only [st4, st3, st2, st1]; omega)
      (by dsimp only [st4, st3, st2, st1]; omega)
      (by rw [toBlocks_length]; split_ifs <;> omega))
  let bit := st4.base[mTarget]'hmTarget_st4
  let st5 : SymTMState := { st4 with flags := Function.update st4.flags 3 bit }
  have h87 := run_clearBaseMarks
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 87) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (dh := 1 + (posArgs + aIdx * (2 * l + 1) + 1 + l + l)) hl1 st5 (some mTarget) none
    (by omega) hwh
    (hk_work st5 (some mTarget) (by dsimp only [st5, st4, st3, st2, st1]; omega)
      (by dsimp only [st5, st4, st3, st2, st1]; omega)
      (by rw [toBlocks_length]; split_ifs <;> omega))
  let st6 : SymTMState := { st5 with lib := st5.lib ++ [st5.flags 3] }
  have hst6_lib_le : st6.lib.length ≤ maxLibWires p := by
    have : st5.lib.length = aIdx := hlib_len
    simp only [st6, List.length_append, List.length_singleton]
    omega
  have hst6_bs10 : blockStart (st6.toBlocks l false none none) 10 ≤ k :=
    hk_work st6 none (by dsimp only [st6, st5, st4, st3, st2, st1]; omega) hst6_lib_le
      (by rw [toBlocks_length, if_neg (by simp [st6])]; try omega)
  have h88 := run_appendLibWireFromB1
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 88) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (dh := 1 + (posArgs + aIdx * (2 * l + 1) + 1 + l + l)) hl1 st5 false none
    (by omega) hwh hst6_bs10
  have h89 := run_jump
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 89) (target := 73) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (1 + (posArgs + aIdx * (2 * l + 1) + 1 + l + l)) (1 + p.numHid) 0 (Nat.zero_lt_succ k)
    (symTapeOfList k (flattenBlocks (st6.toBlocks l false none none)))
  have hpos_next : posArgs + aIdx * (2 * l + 1) + 1 + l + l =
      posArgs + (aIdx + 1) * (2 * l + 1) := by ring
  have hbit_eq : bit = st.base.getD (arg.1 + r * arg.2) false := by
    simp only [bit, mTarget]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hst6_lib : st6.lib = (args.take (aIdx + 1)).map
      (fun a => st.base.getD (a.1 + r * a.2) false) := by
    have hbase_eq : st6.base = st.base := rfl
    have htake : args.take (aIdx + 1) = args.take aIdx ++ [arg] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ha_lt, Option.toList_some]
    rw [hbase_eq, htake, List.map_append, List.map_cons, List.map_nil]
    change st.lib ++ [st5.flags 3] = _
    rw [hlib, ← hbit_eq]
    congr 1; try simp [st5, st4, st3, st2, st1, Function.update, bit]
  refine ⟨st6,
    by simp [st6, st5, st4, st3, st2, st1, Function.update],
    by simp [st6, st5, st4, st3, st2, st1, Function.update],
    by simp [st6, st5, st4, st3, st2, st1, Function.update],
    by simp [st6, st5, st4, st3, st2, st1, Function.update],
    by simp [st6, st5, st4, st3, st2, st1, Function.update],
    by simp [st6, st5, st4, st3, st2, st1, Function.update],
    by simp [st6, st5, st4, st3, st2, st1, Function.update],
    rfl, hst6_lib, ?_⟩
  have hstep1 := ((((hbr.trans h74).trans h75).trans h76).trans h77).trans h81
  have hstep2 := (((h82.trans h86).trans h87).trans h88).trans h89
  have hstep_sim := hstep1.trans hstep2
  rw [← hpos_next]
  refine hstep_sim.mono ?_
  have hk_0 : blockStart (st.toBlocks l false none none) 9 ≤ k :=
    hk_work st none (by omega) (by rw [hlib_len]; omega)
      (by rw [toBlocks_length]; split_ifs <;> omega)
  have hbs0_0 : blockStart (st.toBlocks l false none none) (regBlock 0) ≤ k :=
    le_trans (blockStart_mono (by simp only [regBlock]; decide)) hk_0
  have hk_1 : blockStart (st1.toBlocks l false none none) 9 ≤ k :=
    hk_work st1 none (by dsimp only [st1]; omega) (by dsimp only [st1]; omega)
      (by rw [toBlocks_length]; split_ifs <;> omega)
  have hbs6_1 : blockStart (st1.toBlocks l false none none) (regBlock 6) ≤ k :=
    le_trans (blockStart_mono (by simp only [regBlock]; decide)) hk_1
  have hbs8_3 : blockStart (st3.toBlocks l false none none) 8 ≤ k :=
    le_trans (blockStart_mono (by decide : 8 ≤ 9)) hst3_bs9
  have hk_4 : blockStart (st4.toBlocks l false (some mTarget) none) 9 ≤ k :=
    hk_work st4 (some mTarget) (by dsimp only [st4, st3, st2, st1]; omega)
      (by dsimp only [st4, st3, st2, st1]; omega)
      (by rw [toBlocks_length]; split_ifs <;> omega)
  have hbs8_4 : blockStart (st4.toBlocks l false (some mTarget) none) 8 ≤ k :=
    le_trans (blockStart_mono (by decide : 8 ≤ 9)) hk_4
  have hk_5 : blockStart (st5.toBlocks l false (some mTarget) none) 9 ≤ k :=
    hk_work st5 (some mTarget) (by dsimp only [st5, st4, st3, st2, st1]; omega)
      (by dsimp only [st5, st4, st3, st2, st1]; omega)
      (by rw [toBlocks_length]; split_ifs <;> omega)
  have hbs8_5 : blockStart (st5.toBlocks l false (some mTarget) none) 8 ≤ k :=
    le_trans (blockStart_mono (by decide : 8 ≤ 9)) hk_5
  have hk9_5 : blockStart (st5.toBlocks l false none none)
      (st5.toBlocks l false none none).length ≤ k :=
    hk_work st5 none (by dsimp only [st5, st4, st3, st2, st1]; omega)
      (by dsimp only [st5, st4, st3, st2, st1]; omega) le_rfl
  have hbs9_5 : blockStart (st5.toBlocks l false none none) 9 ≤ k :=
    le_trans (blockStart_mono (by rw [toBlocks_length]; split_ifs <;> omega)) hk9_5
  rw [show regBlock 0 = 7 by decide] at hbs0_0 ⊢
  rw [show regBlock 6 = 6 by decide] at hbs6_1 ⊢
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hm_mul1 : (arg.2 + 1) * (25 * (k + 15) ^ 2) ≤ (k + 15) * (25 * (k + 15) ^ 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have hm_mul2 : (mTarget + 1) * (24 * k + 120) ≤ (k + 15) * (24 * (k + 15)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsq1 : (k + 15) * (25 * (k + 15) ^ 2) = 25 * (k + 15) ^ 3 := by ring
  have hsq2 : (k + 15) * (24 * (k + 15)) = 24 * (k + 15) ^ 2 := by ring
  have hpow1 := sym_w_le_w2 k
  have hpow2 := sym_w2_le_w3 k
  have hst_base_k : st3.base.length ≤ k ∧ st5.base.length ≤ k ∧ st5.lib.length ≤ k := by
    have hmax_k : maxLibWires p ≤ k := by
      unfold symWorkCells at hwork; dsimp only at hwork; omega
    have hlib5 : st5.lib = st.lib := rfl
    have hb3 : st3.base = st.base := rfl
    have hb5 : st5.base = st.base := rfl
    rw [hlib5, hb3, hb5, hlib_len]
    dsimp only [args] at ha_lt hmax_lib
    omega
  have h24w2 : 24 * (k + 15) ^ 2 ≤ 4 * (k + 15) ^ 3 := by
    have h1 : 24 ≤ 4 * (k + 15) := by omega
    calc 24 * (k + 15) ^ 2 ≤ (4 * (k + 15)) * (k + 15) ^ 2 := Nat.mul_le_mul_right _ h1
      _ = 4 * (k + 15) ^ 3 := by ring
  have h100w : 100 * (k + 15) ≤ (k + 15) ^ 3 := by
    have h1 : 100 ≤ (k + 15) ^ 2 := by
      have hk15 : 15 ≤ k + 15 := by omega
      have h15_2 : 15 ^ 2 ≤ (k + 15) ^ 2 := Nat.pow_le_pow_left hk15 2
      omega
    calc 100 * (k + 15) ≤ (k + 15) ^ 2 * (k + 15) := Nat.mul_le_mul_right _ h1
      _ = (k + 15) ^ 3 := by ring
  clear hbr h74 h75 h76 h77 h81 h82 h86 h87 h88 h89 hstep1 hstep2 hstep_sim
  clear hk_work hargs_wf harg_wf h_off_bits h_str_bits h_prod_lt
  clear hst6_lib hst6_lib_le hbit_eq hpos_next hst2_bs8 hst3_bs9 hst6_bs10
  clear hk_0 hk_1 hk_4 hk_5 hk9_5
  generalize blockStart (st.toBlocks l false none none) 7 = b0 at hbs0_0 ⊢
  generalize blockStart (st1.toBlocks l false none none) 6 = b1 at hbs6_1 ⊢
  generalize blockStart (st3.toBlocks l false none none) 8 = b3 at hbs8_3 ⊢
  generalize blockStart (st4.toBlocks l false (some mTarget) none) 8 = b4 at hbs8_4 ⊢
  generalize blockStart (st5.toBlocks l false (some mTarget) none) 8 = b5 at hbs8_5 ⊢
  generalize blockStart (st5.toBlocks l false none none) 9 = b9 at hbs9_5 ⊢
  generalize st3.base.length = sb3 at hst_base_k ⊢
  generalize st5.base.length = sb5 at hst_base_k ⊢
  generalize st5.lib.length = sl5 at hst_base_k ⊢
  omega

private lemma run_lblArgsLoop {k : ℕ} {p : SymbolicTermProg}
    (xIn : Fin p.numIn → Bool) (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (yAssign : ℕ → Bool) {i r count aIdx : ℕ} (hi : i < p.ops.length)
    (hr_lt : r < count)
    (hargs_wf : ∀ a ∈ symOpArgs (p.ops[i]'hi),
      a.1 ≤ p.numIn + p.numHid ∧ a.2 ≤ p.numIn + p.numHid ∧
        ∀ r' < count, a.1 + r' * a.2 < p.numIn + p.numHid)
    (hmax_lib : (symOpArgs (p.ops[i]'hi)).length ≤ maxLibWires p)
    (st : SymTMState) (hr3 : st.regs 3 = r)
    (hbase : st.base.length = p.numIn + p.numHid)
    (ha : aIdx ≤ (symOpArgs (p.ops[i]'hi)).length)
    (hlib : st.lib = ((symOpArgs (p.ops[i]'hi)).take aIdx).map
      (fun a => st.base.getD (a.1 + r * a.2) false)) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let args := symOpArgs (p.ops[i]'hi)
    let posArgs := symOpPos l p i + symOpHeadLen l (p.ops[i]'hi)
    ∃ st' : SymTMState,
      st'.flags 0 = st.flags 0 ∧ st'.flags 1 = st.flags 1 ∧ st'.flags 2 = st.flags 2 ∧
        st'.regs 1 = st.regs 1 ∧ st'.regs 2 = st.regs 2 ∧ st'.regs 3 = st.regs 3 ∧
        st'.regs 5 = st.regs 5 ∧ st'.base = st.base ∧
        st'.lib = args.map (fun a => st.base.getD (a.1 + r * a.2) false) ∧
        Simulates d k prog xData yAssign
          ⟨73 * microStride, 1 + (posArgs + aIdx * (2 * l + 1)), 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st.toBlocks l false none none))⟩
          ⟨90 * microStride, 1 + (posArgs + args.length * (2 * l + 1)), 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st'.toBlocks l false none none))⟩
          ((args.length - aIdx + 1) * (30 * (k + 15) ^ 3)) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  set op := p.ops[i]'hi
  set args := symOpArgs op
  set posArgs := symOpPos l p i + symOpHeadLen l op
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have hwh : 1 + p.numHid ≤ k + 1 := by omega
  have hpow_k : k < 2 ^ l := hnh.2
  have hpos_end : symOpPos l p (i + 1) + 1 ≤ d :=
    symOpPos_le_d (k := k) (p := p) (xIn := xIn) (i + 1)
  rw [symOpPos_succ hi, ← symOpHeadLen_add_args l op] at hpos_end
  dsimp only [d, args, posArgs] at hpos_end
  set rem := args.length - aIdx
  have hrem_eq : aIdx + rem = args.length := by omega
  clear_value rem
  induction rem generalizing aIdx st with
  | zero =>
    have ha_eq : aIdx = args.length := by omega
    subst ha_eq
    have hlib_eq : st.lib = args.map (fun a => st.base.getD (a.1 + r * a.2) false) := by
      simpa [List.take_length] using hlib
    have hbr := run_branchData
      (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
      (opIdx := 73) (onZero := 90) (onOne := 74) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
      (pos := posArgs + args.length * (2 * l + 1)) (by dsimp only [args, posArgs]; omega)
      (1 + p.numHid) 0 (Nat.zero_lt_succ k)
      (symTapeOfList k (flattenBlocks (st.toBlocks l false none none)))
    dsimp only at hbr
    have hbit0 : xData (posArgs + args.length * (2 * l + 1)) = false :=
      symData_op_arg_end k p xIn hi
    rw [hbit0] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
    refine ⟨st, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlib_eq, ?_⟩
    dsimp only [args, op]
    rw [Nat.sub_self, Nat.zero_add, Nat.one_mul]
    exact hbr.mono (Nat.le_trans (by omega)
      (Nat.mul_le_mul_left 30 (Nat.one_le_pow 3 _ (by omega))))
  | succ rem' ih =>
    have ha_lt : aIdx < args.length := by omega
    have hstep := run_lblArgsLoop_step xIn hlen hwork yAssign hi hr_lt hargs_wf
      hmax_lib st hr3 hbase ha_lt hlib
    dsimp only at hstep
    rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
      show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at hstep
    obtain ⟨st6, hf0_6, hf1_6, hf2_6, hr1_6, hr2_6, hr3_6, hr5_6, hbase_6, hlib_6, hsim_step⟩ :=
      hstep
    have hih := ih (aIdx := aIdx + 1) (st := st6) (hr3_6.trans hr3)
      (by rw [hbase_6, hbase]) (by omega) (by rw [hbase_6]; exact hlib_6) (by omega)
    dsimp only at hih
    obtain ⟨st', hf0', hf1', hf2', hr1', hr2', hr3', hr5', hbase', hlib', hsim_ih⟩ := hih
    refine ⟨st', hf0'.trans hf0_6, hf1'.trans hf1_6, hf2'.trans hf2_6, hr1'.trans hr1_6,
      hr2'.trans hr2_6, hr3'.trans hr3_6, hr5'.trans hr5_6, hbase'.trans hbase_6,
      by rw [hbase_6] at hlib'; exact hlib', (hsim_step.trans hsim_ih).mono ?_⟩
    have hmul_tot : (rem' + 1 + 1) * (30 * (k + 15) ^ 3) =
        30 * (k + 15) ^ 3 + (rem' + 1) * (30 * (k + 15) ^ 3) := by ring
    have hs1 : args.length - aIdx = rem' + 1 := by omega
    have hs2 : args.length - (aIdx + 1) = rem' := by omega
    rw [hs1, hs2, hmul_tot]

private lemma run_skipLibCktLoop {k : ℕ} {p : SymbolicTermProg}
    (xIn : Fin p.numIn → Bool) (hlen : symTotalLen p k ≤ k) (yAssign : ℕ → Bool)
    (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk7 : blockStart (st.toBlocks (Nat.clog 2 (k + 2)) t bm lm) 7 ≤ k)
    {wh cktIdx rem : ℕ} (hwh : wh ≤ k + 1)
    (hrem : rem ≤ cktIdx) (hckt : cktIdx < p.lib.length)
    (hr6 : st.regs 6 = rem) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let st' : SymTMState := { st with regs := Function.update st.regs 6 0 }
    Simulates d k prog xData yAssign
      ⟨93 * microStride, 1 + (symPosL l p + symLibPos l p.lib (cktIdx - rem)), wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨97 * microStride, 1 + (symPosL l p + symLibPos l p.lib cktIdx), wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      ((rem + 1) * (20 * (k + 15)) +
        (((p.lib.drop (cktIdx - rem)).take rem).map (fun c => c.gates.length)).sum *
          (4 * (k + 15) + 7)) := by
  set l := Nat.clog 2 (k + 2)
  have htot : symHdrLen k + (encodeSymData k p xIn).length ≤ k := by
    rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hpow_k : k < 2 ^ l := by
    have := Nat.le_pow_clog (by decide : 1 < 2) (k + 2); dsimp only [l]; omega
  have hlib_le := sym_libLen_le_d hlen
  change blockStart (st.toBlocks l t bm lm) 7 ≤ k at hk7
  induction rem generalizing st with
  | zero =>
    have hst_eq : ({ st with regs := Function.update st.regs 6 0 } : SymTMState) = st :=
      symTMState_eq_iff _ _ rfl (by simp [Function.update_eq_self_iff, hr6]) rfl rfl
    have hpos_le : symPosL l p + symLibPos l p.lib cktIdx < (encodeSymData k p xIn).length := by
      have h1 := symLibPos_le_libLen (l := l) hckt
      have h2 : symPosL l p + (encodeLib l p.lib).length ≤ (encodeSymData k p xIn).length := by
        rw [encodeSymData_length]; unfold symDataLen symPosL symPosT totalLibGates
        rw [encodeTrie_length, encodeLib_length]; dsimp only [l]; omega
      have : 0 < (encodeLibCkt l (p.lib[cktIdx]'hckt)).length := by
        rw [encodeLibCkt_length]; omega
      omega
    have hbr := run_branchRegZero
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 93) (onZero := 97) (onNonZero := 94) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) 6 rfl
      (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx)) hl1 st t bm lm
      (by simpa [show regBlock 6 + 1 = 7 by decide] using hk7) (by omega) wh hwh
    dsimp only at hbr ⊢
    rw [hr6, Nat.zero_mod, if_pos rfl] at hbr
    rw [hst_eq, Nat.sub_zero]
    refine hbr.mono ?_
    have hk6 : blockStart (st.toBlocks l t bm lm) (regBlock 6) ≤ k := by
      rw [show regBlock 6 = 6 by decide]
      exact le_trans (blockStart_mono (by decide : 6 ≤ 7)) hk7
    rw [show regBlock 6 = 6 by decide] at hk6 ⊢
    rw [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_mul, Nat.add_zero]
    omega
  | succ rem' ih =>
    set idx := cktIdx - (rem' + 1)
    have hidx : idx < p.lib.length := by omega
    have hpos_cur : symPosL l p + symLibPos l p.lib idx +
        ((p.lib[idx]'hidx).gates.length * (2 * l + 5) + 2) ≤ (encodeSymData k p xIn).length := by
      have h1 := symLibPos_le_libLen (l := l) hidx
      rw [encodeLibCkt_length] at h1
      have h2 : symPosL l p + (encodeLib l p.lib).length ≤ (encodeSymData k p xIn).length := by
        rw [encodeSymData_length]; unfold symDataLen symPosL symPosT totalLibGates
        rw [encodeTrie_length, encodeLib_length]; dsimp only [l]; omega
      omega
    have hk7_op : blockStart (st.toBlocks l t bm lm) (regBlock 6 + 1) ≤ k := by
      simpa [show regBlock 6 + 1 = 7 by decide] using hk7
    have hbr := run_branchRegZero
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 93) (onZero := 97) (onNonZero := 94) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) 6 rfl
      (dh := 1 + (symPosL l p + symLibPos l p.lib idx)) hl1 st t bm lm
      hk7_op (by omega) wh hwh
    have hr6_pow : rem' + 1 < 2 ^ l := by omega
    have hr6_mod : st.regs 6 % 2 ^ l = rem' + 1 := by rw [hr6]; exact Nat.mod_eq_of_lt hr6_pow
    dsimp only at hbr
    rw [if_neg (by omega)] at hbr
    have hdec := run_decReg
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 94) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) 6 rfl
      (dh := 1 + (symPosL l p + symLibPos l p.lib idx)) hl1 st t bm lm hk7_op
      (by rw [hr6_mod]; omega) (by omega) wh hwh
    let st1 : SymTMState := { st with regs := Function.update st.regs 6 (st.regs 6 - 1) }
    have hst1_r6 : st1.regs 6 = rem' := by simp [st1, Function.update, hr6]
    have hst1_bs7 : blockStart (st1.toBlocks l t bm lm) 7 ≤ k := by
      have hk := hk7
      rw [blockStart_toBlocks_le8 l st t bm lm (by decide : 7 ≤ 8)] at hk
      rw [blockStart_toBlocks_le8 l st1 t bm lm (by decide : 7 ≤ 8)]
      exact hk
    set c := p.lib[idx]'hidx
    have hskip := run_skipLibCkt
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 95) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
      (pos := symPosL l p + symLibPos l p.lib idx)
      hl1 st1 t bm lm hst1_bs7 c (by omega)
      (fun j hj => by
        rw [← encodeLibCkt_length l c] at hj
        exact symData_lib_ckt k p xIn hidx hj) wh hwh
    have hjmp := run_jump
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 96) (target := 93) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl
      (1 + (symPosL l p + symLibPos l p.lib idx + (c.gates.length * (2 * l + 5) + 2)))
      wh 0 (Nat.zero_lt_succ k) (symTapeOfList k (flattenBlocks (st1.toBlocks l t bm lm)))
    have hpos_eq : symPosL l p + symLibPos l p.lib idx + (c.gates.length * (2 * l + 5) + 2) =
        symPosL l p + symLibPos l p.lib (cktIdx - rem') := by
      rw [show cktIdx - rem' = idx + 1 by omega, symLibPos_succ hidx]
      simp only [c]; omega
    have hih := ih (st := st1) (hk7 := hst1_bs7) (hrem := by omega) (hr6 := hst1_r6)
    have hst1_eq : ({ st1 with regs := Function.update st1.regs 6 0 } : SymTMState) =
        { st with regs := Function.update st.regs 6 0 } :=
      symTMState_eq_iff _ _ rfl (by simp [st1, Function.update_idem]) rfl rfl
    dsimp only at hih ⊢
    rw [hst1_eq, ← hpos_eq] at hih
    refine ((((hbr.trans hdec).trans hskip).trans hjmp).trans hih).mono ?_
    have hk6 : blockStart (st.toBlocks l t bm lm) (regBlock 6) ≤ k := by
      rw [show regBlock 6 = 6 by decide]
      exact le_trans (blockStart_mono (by decide : 6 ≤ 7)) hk7
    have hk6_1 : blockStart (st1.toBlocks l t bm lm) 6 ≤ k :=
      le_trans (blockStart_mono (by decide : 6 ≤ 7)) hst1_bs7
    have hb6_l : blockStart (st.toBlocks l t bm lm) 6 + (2 * l + 1) ≤ k := by
      have hk := hk7
      rw [blockStart_toBlocks_le8 l st t bm lm (by decide : 7 ≤ 8)] at hk
      rw [blockStart_toBlocks_le8 l st t bm lm (by decide : 6 ≤ 8)]
      simp only [Nat.reduceEqDiff, ↓reduceIte] at hk ⊢
      omega
    have hb6_1_l : blockStart (st1.toBlocks l t bm lm) 6 + (2 * l + 1) ≤ k := by
      have hk := hst1_bs7
      rw [blockStart_toBlocks_le8 l st1 t bm lm (by decide : 7 ≤ 8)] at hk
      rw [blockStart_toBlocks_le8 l st1 t bm lm (by decide : 6 ≤ 8)]
      simp only [Nat.reduceEqDiff, ↓reduceIte] at hk ⊢
      omega
    have hdrop : ((p.lib.drop idx).take (rem' + 1)).map (fun c => c.gates.length) =
        c.gates.length :: ((p.lib.drop (cktIdx - rem')).take rem').map
          (fun c => c.gates.length) := by
      rw [List.drop_eq_getElem_cons hidx, List.take_succ_cons, List.map_cons,
        show idx + 1 = cktIdx - rem' by omega]
    rw [hdrop, List.sum_cons]
    set S := (((p.lib.drop (cktIdx - rem')).take rem').map (fun c => c.gates.length)).sum
    have hm1 : (c.gates.length + S) * (4 * (k + 15) + 7) =
        c.gates.length * (4 * (k + 15) + 7) + S * (4 * (k + 15) + 7) := Nat.add_mul _ _ _
    have hm2 : c.gates.length * (4 * l + 7) ≤ c.gates.length * (4 * (k + 15) + 7) :=
      Nat.mul_le_mul_left _ (by omega)
    have hmul : (rem' + 1 + 1) * (20 * (k + 15)) =
        (rem' + 1) * (20 * (k + 15)) + 20 * (k + 15) := Nat.add_one_mul _ _
    rw [show regBlock 6 = 6 by decide] at hk6 ⊢
    have h4a : 4 * blockStart (st.toBlocks l t bm lm) 6 + 6 * l ≤ 4 * k := by
      have h1 : 4 * blockStart (st.toBlocks l t bm lm) 6 + 6 * l ≤
          4 * (blockStart (st.toBlocks l t bm lm) 6 + (2 * l + 1)) := by
        rw [show 4 * (blockStart (st.toBlocks l t bm lm) 6 + (2 * l + 1)) =
          (4 * blockStart (st.toBlocks l t bm lm) 6 + 6 * l) + (2 * l + 4) by ring]
        exact Nat.le_add_right _ _
      exact le_trans h1 (Nat.mul_le_mul_left 4 hb6_l)
    have h_br : 4 * blockStart (st.toBlocks l t bm lm) 6 + 4 * 6 + 6 * l + 10 ≤ 4 * k + 34 := by
      rw [show 4 * blockStart (st.toBlocks l t bm lm) 6 + 4 * 6 + 6 * l + 10 =
        (4 * blockStart (st.toBlocks l t bm lm) 6 + 6 * l) + 34 by ring]
      exact Nat.add_le_add_right h4a 34
    have h_dec : 4 * blockStart (st.toBlocks l t bm lm) 6 + 4 * 6 + 6 * l + 9 ≤ 4 * k + 33 := by
      rw [show 4 * blockStart (st.toBlocks l t bm lm) 6 + 4 * 6 + 6 * l + 9 =
        (4 * blockStart (st.toBlocks l t bm lm) 6 + 6 * l) + 33 by ring]
      exact Nat.add_le_add_right h4a 33
    have h_skp : 4 * blockStart (st1.toBlocks l t bm lm) 6 + c.gates.length * (4 * l + 7) + 29 ≤
        4 * k + 29 + c.gates.length * (4 * (k + 15) + 7) := by
      have h1 := Nat.add_le_add (Nat.mul_le_mul_left 4 hk6_1) hm2
      rw [show 4 * blockStart (st1.toBlocks l t bm lm) 6 + c.gates.length * (4 * l + 7) + 29 =
        (4 * blockStart (st1.toBlocks l t bm lm) 6 + c.gates.length * (4 * l + 7)) + 29 by ring,
        show 4 * k + 29 + c.gates.length * (4 * (k + 15) + 7) =
        (4 * k + c.gates.length * (4 * (k + 15) + 7)) + 29 by ring]
      exact Nat.add_le_add_right h1 29
    have h_sum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h_br h_dec)
      h_skp) (le_refl 1)) (le_refl ((rem' + 1) * (20 * (k + 15)) + S * (4 * (k + 15) + 7)))
    refine le_trans h_sum ?_
    have h20 : (4 * k + 34) + (4 * k + 33) + (4 * k + 29) + 1 ≤ 20 * (k + 15) := by
      rw [show 20 * (k + 15) = ((4 * k + 34) + (4 * k + 33) + (4 * k + 29) + 1) +
        (8 * k + 203) by ring]
      exact Nat.le_add_right _ _
    rw [show (4 * k + 34) + (4 * k + 33) + (4 * k + 29 + c.gates.length * (4 * (k + 15) + 7)) +
        1 + ((rem' + 1) * (20 * (k + 15)) + S * (4 * (k + 15) + 7)) =
        ((rem' + 1) * (20 * (k + 15)) + ((4 * k + 34) + (4 * k + 33) + (4 * k + 29) + 1)) +
        (c.gates.length * (4 * (k + 15) + 7) + S * (4 * (k + 15) + 7)) by ring,
      ← hm1, hmul]
    exact Nat.add_le_add_right (Nat.add_le_add_left h20 _) _

private lemma run_lblArgsDone_seekCkt {k : ℕ} {p : SymbolicTermProg}
    (xIn : Fin p.numIn → Bool) (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (yAssign : ℕ → Bool) {i cktIdx : ℕ} (hi : i < p.ops.length) (hckt : cktIdx < p.lib.length)
    (st : SymTMState) (hr5 : st.regs 5 = cktIdx)
    (hbase : st.base.length ≤ p.numIn + p.numHid) (hlib : st.lib.length ≤ maxLibWires p) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let posArgsEnd := symOpPos l p i + symOpHeadLen l (p.ops[i]'hi) +
      (symOpArgs (p.ops[i]'hi)).length * (2 * l + 1)
    let st' : SymTMState := { st with regs := Function.update st.regs 6 0 }
    Simulates d k prog xData yAssign
      ⟨90 * microStride, 1 + posArgsEnd, 1 + p.numHid, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l false none none))⟩
      ⟨98 * microStride, 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1), 1 + p.numHid, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l false none none))⟩
      (60 * (k + 15) ^ 2) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have hwh : 1 + p.numHid ≤ k + 1 := by omega
  have htrie_le := sym_trieLen_le_d hlen
  have hlib_le := sym_libLen_le_d hlen
  have hpos_end : symOpPos l p (i + 1) + 1 ≤ d :=
    symOpPos_le_d (k := k) (p := p) (xIn := xIn) (i + 1)
  rw [symOpPos_succ hi, ← symOpHeadLen_add_args l (p.ops[i]'hi)] at hpos_end
  dsimp only [d] at hpos_end
  have hdh0_k : symOpPos l p i + symOpHeadLen l (p.ops[i]'hi) +
      (symOpArgs (p.ops[i]'hi)).length * (2 * l + 1) ≤ k := by omega
  have hk_work : ∀ (s : SymTMState) {b : ℕ},
      s.base.length ≤ p.numIn + p.numHid → s.lib.length ≤ maxLibWires p →
      b ≤ (s.toBlocks l false none none).length → blockStart (s.toBlocks l false none none) b ≤ k :=
    fun s {b} hb hl hbi => blockStart_toBlocks_le_work hwork hb hl false none none hbi
  have hrew_d : 2 * l + 1 + (2 * p.numIn + 1) ≤ (encodeSymData k p xIn).length := by
    rw [encodeSymData_length]; unfold symDataLen; dsimp only [l]; omega
  have hrew_hyps := symData_rewind_hyps k p xIn
  have hk7_st : blockStart (st.toBlocks l false none none) 7 ≤ k :=
    hk_work st hbase hlib (by rw [toBlocks_length]; split_ifs <;> omega)
  have h90 := run_rewindToTrie
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 90) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl (nIn := p.numIn)
    (dh := 1 + (symOpPos l p i + symOpHeadLen l (p.ops[i]'hi) +
      (symOpArgs (p.ops[i]'hi)).length * (2 * l + 1)))
    hl1 st false none none hk7_st
    hrew_d hrew_hyps.1 hrew_hyps.2.1 hrew_hyps.2.2.1 hrew_hyps.2.2.2 (by omega) hwh
  rw [show 2 * l + 1 + (2 * p.numIn + 1) = symPosT l p.numIn by simp only [symPosT]; omega]
    at h90
  have htrie_d : symPosT l p.numIn + (p.trie.length * (2 * l + 2) + 1) ≤ d := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen symPosT; dsimp only [l]; omega
  have h91 := run_skipTrie
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 91) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl (pos := symPosT l p.numIn)
    hl1 st false none none hk7_st p.trie htrie_d
    (fun j hj => by
      rw [show symPosT l p.numIn = (l + 1 + l) + (2 * p.numIn + 1) by simp only [symPosT]]
      rw [← encodeTrie_length l p.trie] at hj; exact symData_trie k p xIn hj)
    (1 + p.numHid) hwh
  rw [← encodeTrie_length l p.trie] at h91
  have hposL_eq : symPosT l p.numIn + (encodeTrie l p.trie).length = symPosL l p := rfl
  rw [hposL_eq] at h91
  have hposL_d : symPosL l p + 1 ≤ (encodeSymData k p xIn).length := by
    rw [encodeSymData_length]; unfold symDataLen symPosL symPosT
    rw [encodeTrie_length]; dsimp only [l]; omega
  have h92 := run_copyReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 92) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 5 6 (by decide) rfl (dh := 1 + symPosL l p)
    hl1 st false none none (by omega) hwh
    (by simpa [show regBlock 6 + 1 = 7 by decide] using hk7_st)
  let st1 : SymTMState := { st with regs := Function.update st.regs 6 cktIdx }
  have hst1_eq : { st with regs := Function.update st.regs 6 (st.regs 5 % 2 ^ l) } = st1 := by
    rw [hr5, Nat.mod_eq_of_lt (by omega)]
  rw [hst1_eq] at h92
  have hk7_st1 : blockStart (st1.toBlocks l false none none) 7 ≤ k :=
    hk_work st1 (by dsimp only [st1]; exact hbase) (by dsimp only [st1]; exact hlib)
      (by rw [toBlocks_length]; split_ifs <;> omega)
  have h93 := run_skipLibCktLoop xIn hlen yAssign st1 false none none hk7_st1 hwh
    (le_refl cktIdx) hckt (by simp [st1, Function.update])
  dsimp only at h93
  rw [Nat.sub_self] at h93
  let st' : SymTMState := { st with regs := Function.update st.regs 6 0 }
  have hst'_eq : ({ st1 with regs := Function.update st1.regs 6 0 } : SymTMState) = st' :=
    symTMState_eq_iff _ _ rfl (by simp [st', st1, Function.update_idem]) rfl rfl
  rw [hst'_eq] at h93
  have hckt_pos : symPosL l p + symLibPos l p.lib cktIdx + 1 ≤ d := by
    have h1 := symLibPos_le_libLen (l := l) hckt
    rw [encodeLibCkt_length] at h1
    have h2 : symPosL l p + (encodeLib l p.lib).length ≤ d := by
      dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen symPosL symPosT totalLibGates
      rw [encodeTrie_length, encodeLib_length]; dsimp only [l]; omega
    omega
  have h97 := run_moveDataRight1
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 97) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl (pos := symPosL l p + symLibPos l p.lib cktIdx)
    (by omega) (1 + p.numHid) 0 (Nat.zero_lt_succ k)
    (symTapeOfList k (flattenBlocks (st'.toBlocks l false none none)))
  rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
    show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at h93
  have hpre92 := (h90.trans h91).trans h92
  dsimp only [st'] at h93 h97
  refine ((hpre92.trans h93).trans h97).mono ?_
  have hk6 : blockStart (st.toBlocks l false none none) 6 ≤ k :=
    le_trans (blockStart_mono (by decide : 6 ≤ 7)) hk7_st
  have hcopy_c := sym_copyReg_cost_le hlk
  have htrie_c : p.trie.length * (4 * l + 4) ≤ 2 * k := by
    have : p.trie.length * (4 * l + 4) = 2 * (p.trie.length * (2 * l + 2)) := by ring
    omega
  have hsum_gates : (((p.lib.drop 0).take cktIdx).map (fun c => c.gates.length)).sum ≤
      totalLibGates p := by
    rw [List.drop_zero]
    unfold totalLibGates
    nth_rw 2 [← List.take_append_drop cktIdx p.lib]
    simp only [List.map_append, List.sum_append]; omega
  have hgates_c : (((p.lib.drop 0).take cktIdx).map (fun c => c.gates.length)).sum *
      (4 * (k + 15) + 7) ≤ 2 * (k + 15) ^ 2 := by
    have htl : totalLibGates p * (2 * l + 5) ≤ k := by
      have := hlib_le.1; dsimp only [l]; omega
    have h7_le : totalLibGates p * 7 ≤ k := by
      have h5 : 7 ≤ 2 * l + 5 := by dsimp only [l]; omega
      have := Nat.mul_le_mul_left (totalLibGates p) h5
      omega
    have hle1 : (((p.lib.drop 0).take cktIdx).map (fun c => c.gates.length)).sum ≤ k := by
      have : totalLibGates p ≤ totalLibGates p * (2 * l + 5) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h4g : 4 * totalLibGates p ≤ k := by omega
    have hmul' : (((p.lib.drop 0).take cktIdx).map (fun c => c.gates.length)).sum *
        (4 * (k + 15) + 7) ≤ ((((p.lib.drop 0).take cktIdx).map (fun c => c.gates.length)).sum) *
          (5 * (k + 15)) := Nat.mul_le_mul_left _ (by omega)
    have h5k : totalLibGates p * (5 * (k + 15)) ≤ 2 * (k + 15) ^ 2 := by
      have h57 : totalLibGates p * 5 ≤ totalLibGates p * 7 :=
        Nat.mul_le_mul_left _ (by decide)
      have h5_le : totalLibGates p * 5 ≤ k := by omega
      calc totalLibGates p * (5 * (k + 15)) = (totalLibGates p * 5) * (k + 15) := by ring
        _ ≤ k * (k + 15) := Nat.mul_le_mul_right _ h5_le
        _ ≤ 2 * (k + 15) * (k + 15) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (k + 15) ^ 2 := by ring
    exact le_trans hmul' (le_trans (Nat.mul_le_mul_right _ hsum_gates) h5k)
  have hnumIn_c : 2 * p.numIn ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hm_loop : (cktIdx + 1) * (20 * (k + 15)) ≤ 20 * (k + 15) ^ 2 := by
    have : cktIdx + 1 ≤ k + 15 := by omega
    have h1 := Nat.mul_le_mul_right (20 * (k + 15)) this
    have h2 : (k + 15) * (20 * (k + 15)) = 20 * (k + 15) ^ 2 := by ring
    omega
  have hk_w := sym_w_le_w2 k
  have h2w : 20 * (k + 15) ≤ 2 * (k + 15) ^ 2 := by
    have h1 : 20 ≤ 2 * (k + 15) :=
      le_trans (by decide : 20 ≤ 2 * 15) (Nat.mul_le_mul_left 2 (Nat.le_add_left 15 k))
    calc 20 * (k + 15) ≤ (2 * (k + 15)) * (k + 15) := Nat.mul_le_mul_right _ h1
      _ = 2 * (k + 15) ^ 2 := by ring
  generalize blockStart (st.toBlocks l false none none) 6 = b6 at hk6 ⊢
  have h90_c : 1 + (symOpPos l p i + symOpHeadLen l (p.ops[i]'hi) +
      (symOpArgs (p.ops[i]'hi)).length * (2 * l + 1)) +
      4 * b6 + 7 * l + 2 * p.numIn + 35 ≤ 15 * (k + 15) := by
    have hsum1 : 1 + (symOpPos l p i + symOpHeadLen l (p.ops[i]'hi) +
        (symOpArgs (p.ops[i]'hi)).length * (2 * l + 1)) +
        4 * b6 + 7 * l + 2 * p.numIn + 35 ≤ k + 4 * k + 7 * k + k + 36 := by
      have h1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hdh0_k
        (Nat.mul_le_mul_left 4 hk6)) (Nat.mul_le_mul_left 7 hlk)) hnumIn_c) (le_refl 36)
      rw [show 1 + (symOpPos l p i + symOpHeadLen l (p.ops[i]'hi) +
          (symOpArgs (p.ops[i]'hi)).length * (2 * l + 1)) + 4 * b6 + 7 * l + 2 * p.numIn + 35 =
          symOpPos l p i + symOpHeadLen l (p.ops[i]'hi) +
          (symOpArgs (p.ops[i]'hi)).length * (2 * l + 1) +
          4 * b6 + 7 * l + 2 * p.numIn + 36 by ring]
      exact h1
    refine le_trans hsum1 ?_
    rw [show 15 * (k + 15) = (k + 4 * k + 7 * k + k + 36) + (2 * k + 189) by ring]
    exact Nat.le_add_right _ _
  have h91_c : 4 * b6 + p.trie.length * (4 * l + 4) + 27 ≤ 6 * (k + 15) := by
    have h1 := Nat.add_le_add (Nat.mul_le_mul_left 4 hk6) htrie_c
    rw [show 6 * (k + 15) = (4 * k + 2 * k) + 90 by ring]
    exact Nat.add_le_add h1 (by decide)
  have h22_w2 : 22 * (k + 15) ≤ 2 * (k + 15) ^ 2 := by
    have h22 : 22 ≤ 2 * (k + 15) :=
      le_trans (by decide : 22 ≤ 2 * 15) (Nat.mul_le_mul_left 2 (Nat.le_add_left 15 k))
    calc 22 * (k + 15) ≤ (2 * (k + 15)) * (k + 15) := Nat.mul_le_mul_right _ h22
      _ = 2 * (k + 15) ^ 2 := by ring
  have hpre_w2 : (15 * (k + 15) + 6 * (k + 15)) + 1 ≤ 2 * (k + 15) ^ 2 := by
    have h1 : 15 * (k + 15) + 6 * (k + 15) + 1 ≤ 22 * (k + 15) := by
      rw [show 22 * (k + 15) = (15 * (k + 15) + 6 * (k + 15) + 1) + (k + 14) by ring]
      exact Nat.le_add_right _ _
    exact le_trans h1 h22_w2
  have hmono_seek :
      ((15 * (k + 15) + 6 * (k + 15)) + 20 * (k + 15) ^ 2 +
        (20 * (k + 15) ^ 2 + 2 * (k + 15) ^ 2)) + 1 ≤ 60 * (k + 15) ^ 2 := by
    rw [show ((15 * (k + 15) + 6 * (k + 15)) + 20 * (k + 15) ^ 2 +
        (20 * (k + 15) ^ 2 + 2 * (k + 15) ^ 2)) + 1 =
        ((15 * (k + 15) + 6 * (k + 15)) + 1) + 42 * (k + 15) ^ 2 by ring]
    refine le_trans (Nat.add_le_add_right hpre_w2 (42 * (k + 15) ^ 2)) ?_
    rw [show 2 * (k + 15) ^ 2 + 42 * (k + 15) ^ 2 = 44 * (k + 15) ^ 2 by ring,
      show 60 * (k + 15) ^ 2 = 44 * (k + 15) ^ 2 + 16 * (k + 15) ^ 2 by ring]
    exact Nat.le_add_right _ _
  exact le_trans
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add h90_c h91_c)
          hcopy_c)
        (Nat.add_le_add hm_loop hgates_c))
      (le_refl 1))
    hmono_seek

private lemma run_lblGatesLoop_step1 {k : ℕ} {p : SymbolicTermProg}
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (yAssign : ℕ → Bool) {cktIdx : ℕ} (hckt : cktIdx < p.lib.length)
    (xSub : Fin (p.lib[cktIdx]'hckt).numIn → Bool) {gi : ℕ}
    (st : SymTMState) (hbase : st.base.length ≤ p.numIn + p.numHid)
    (hgi_lt : gi < (p.lib[cktIdx]'hckt).gates.length)
    (hlib : st.lib = evalTermGates ((p.lib[cktIdx]'hckt).gates.take gi) (List.ofFn xSub)) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let c := p.lib[cktIdx]'hckt
    let g := c.gates[gi]'hgi_lt
    ∃ st4 : SymTMState,
      st4.flags 0 = st.flags 0 ∧ st4.flags 1 = st.flags 1 ∧ st4.flags 2 = st.flags 2 ∧
        st4.flags 3 = st.lib.getD g.in1 false ∧
        st4.regs 1 = st.regs 1 ∧ st4.regs 2 = st.regs 2 ∧ st4.regs 3 = st.regs 3 ∧
        st4.regs 5 = st.regs 5 ∧ st4.regs 6 = g.in2 ∧
        st4.base = st.base ∧ st4.lib = st.lib ∧
        Simulates d k prog xData yAssign
          ⟨98 * microStride, 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5)),
            1 + p.numHid, 0, symTapeOfList k (flattenBlocks (st.toBlocks l false none none))⟩
          ⟨109 * microStride,
            1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l),
            1 + p.numHid, 0, symTapeOfList k (flattenBlocks (st4.toBlocks l false none none))⟩
          (28 * (k + 15) ^ 2) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  let c := p.lib[cktIdx]'hckt
  have hc_wf := hwf.1 c (List.getElem_mem hckt)
  have hc_max : c.numIn + c.gates.length ≤ maxLibWires p :=
    maxLibWires_ge (List.getElem_mem hckt)
  have hmax_k : maxLibWires p ≤ k := by
    have : 2 * maxLibWires p ≤ symWorkCells p k := by unfold symWorkCells; dsimp only; omega
    omega
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have hwh : 1 + p.numHid ≤ k + 1 := by omega
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hc_end : symPosL l p + symLibPos l p.lib cktIdx + 1 + c.gates.length * (2 * l + 5) < d := by
    have h1 := symLibPos_le_libLen (l := l) hckt
    rw [encodeLibCkt_length] at h1
    have h2 : symPosL l p + (encodeLib l p.lib).length ≤ d := by
      dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen symPosL symPosT totalLibGates
      rw [encodeTrie_length, encodeLib_length]; dsimp only [l]; omega
    dsimp only [c, l] at h1 h2 ⊢; omega
  have hlib_len : st.lib.length = c.numIn + gi := by
    rw [hlib, evalTermGates_length, List.length_ofFn, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hgi_lt)]
  have hlib_ne : st.lib ≠ [] := by
    have hc_gates_pos : 0 < c.gates.length := hc_wf.1.1
    have hc_numIn_pos : 0 < c.numIn := by
      have hg0 := hc_wf.1.2 0 hc_gates_pos
      simp only [hc_wf.2, Nat.add_zero] at hg0; omega
    exact List.ne_nil_of_length_pos (by omega)
  have hlib_le : st.lib.length ≤ maxLibWires p := by
    rw [hlib_len]; dsimp only [c] at hc_max hgi_lt ⊢; omega
  have hk_work : ∀ (s : SymTMState) (m : Option ℕ) {b : ℕ},
      s.base.length ≤ p.numIn + p.numHid → s.lib.length ≤ maxLibWires p →
      b ≤ (s.toBlocks l false none m).length → blockStart (s.toBlocks l false none m) b ≤ k :=
    fun s m {b} hb hl hbi => blockStart_toBlocks_le_work hwork hb hl false none m hbi
  have hpos_cur : symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) +
      (2 * l + 5) ≤ d := by
    have hm1 : gi + 1 ≤ c.gates.length := hgi_lt
    have hm2 : (gi + 1) * (2 * l + 5) ≤ c.gates.length * (2 * l + 5) :=
      Nat.mul_le_mul_right _ hm1
    have hs : (gi + 1) * (2 * l + 5) = gi * (2 * l + 5) + (2 * l + 5) := Nat.add_one_mul _ _
    omega
  have hbr := run_branchData
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 98) (onZero := 120) (onOne := 99) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
    (pos := symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5))
    (by omega) (1 + p.numHid) 0 (Nat.zero_lt_succ k)
    (symTapeOfList k (flattenBlocks (st.toBlocks l false none none)))
  have hbit0 : xData (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5)) = true := by
    dsimp only [xData]
    rw [← Nat.add_zero (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5)),
      symData_lib_gate k p xIn hckt hgi_lt (by omega)]
    rfl
  dsimp only at hbr
  rw [hbit0] at hbr; simp only [↓reduceIte] at hbr
  have h99 := run_moveDataRight1
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 99) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (pos := symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5))
    (by omega) (1 + p.numHid) 0 (by omega)
    (symTapeOfList k (flattenBlocks (st.toBlocks l false none none)))
  let g := c.gates[gi]'hgi_lt
  have hg_wf := hc_wf.1.2 gi hgi_lt
  rw [hc_wf.2, Nat.add_zero] at hg_wf
  have hg1_lt : g.in1 < st.lib.length := by
    rw [hlib_len]; dsimp only [g, c] at hg_wf ⊢; omega
  have hg2_lt : g.in2 < st.lib.length := by
    rw [hlib_len]; dsimp only [g, c] at hg_wf ⊢; omega
  have hg1_pow : g.in1 < 2 ^ l := by omega
  have hg2_pow : g.in2 < 2 ^ l := by omega
  have hin1_bits : ∀ j < l,
      xData (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + j) =
        g.in1.testBit (l - 1 - j) := by
    intro j hj
    dsimp only [xData]
    rw [show symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + j =
      symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + (1 + j) by omega,
      symData_lib_gate k p xIn hckt hgi_lt (by omega)]
    unfold encodeLibGate
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD]
    exact encodeBitsBE_getD hj
  have h100 := run_readReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 100) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 0 rfl
    (pos := symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1)
    hl1 st false none none
    (hk_work st none hbase hlib_le
      (by rw [toBlocks_length]; simp only [regBlock]; split_ifs <;> omega))
    (by omega) hin1_bits (1 + p.numHid) hwh
  rw [Nat.mod_eq_of_lt hg1_pow] at h100
  let st1 : SymTMState := { st with regs := Function.update st.regs 0 g.in1 }
  have hst1_ne : st1.lib ≠ [] := hlib_ne
  have hin2_bits : ∀ j < l,
      xData (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + j) =
        g.in2.testBit (l - 1 - j) := by
    intro j hj
    dsimp only [xData]
    rw [show symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + j =
      symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + (1 + l + j) by omega,
      symData_lib_gate k p xIn hckt hgi_lt (by omega)]
    unfold encodeLibGate
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [encodeBitsBE_length]; omega),
      List.getElem?_append_right (by simp [encodeBitsBE_length]; omega),
      show ([true] ++ encodeBitsBE l g.in1).length = 1 + l by simp [encodeBitsBE_length]; omega,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact encodeBitsBE_getD hj
  have h101 := run_readReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 101) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 6 rfl
    (pos := symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l)
    hl1 st1 false none none
    (hk_work st1 none (by dsimp only [st1]; exact hbase) (by dsimp only [st1]; exact hlib_le)
      (by rw [toBlocks_length]; simp only [regBlock]; split_ifs <;> omega))
    (by omega) hin2_bits (1 + p.numHid) hwh
  rw [Nat.mod_eq_of_lt hg2_pow] at h101
  let st2 : SymTMState := { st1 with regs := Function.update st1.regs 6 g.in2 }
  have hst2_ne : st2.lib ≠ [] := hlib_ne
  have h102 := run_initLibMark
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 102) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l))
    hl1 st2 hst2_ne false none (by omega) hwh
    (hk_work st2 none (by dsimp only [st2, st1]; exact hbase)
      (by dsimp only [st2, st1]; exact hlib_le)
      (by rw [toBlocks_length, if_neg hst2_ne]; try decide))
  have h103 := run_advanceLibMarkLoop
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opB := 103) (opDone := 107)
    (opDec := 104) (opAdv := 105) (opJmp := 106)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl rfl rfl rfl rfl rfl
    (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l))
    hl1 hg1_pow (by omega) hwh st2
    (by simp [st2, st1, Function.update]) (m0 := 0) (by dsimp only [st2, st1]; omega) false none
    (fun m hm => hk_work st2 (some m) (by dsimp only [st2, st1]; exact hbase)
      (by dsimp only [st2, st1]; exact hlib_le)
      (by rw [toBlocks_length, if_neg hst2_ne]; try decide))
  dsimp only at h103
  rw [Nat.zero_add] at h103
  let st3 : SymTMState := { st2 with regs := Function.update st2.regs 0 0 }
  have hin1_st3 : g.in1 < st3.lib.length := hg1_lt
  have h107 := run_readMarkedLibToFlag
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 107) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 3 rfl
    (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l))
    hl1 st3 hin1_st3 false none (by omega) hwh
    (hk_work st3 (some g.in1) (by dsimp only [st3, st2, st1]; exact hbase)
      (by dsimp only [st3, st2, st1]; exact hlib_le)
      (by rw [toBlocks_length, if_neg hlib_ne]; try decide))
  let v1 := st3.lib[g.in1]'hin1_st3
  let st4 : SymTMState := { st3 with flags := Function.update st3.flags 3 v1 }
  have h108 := run_clearLibMarks
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 108) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l))
    hl1 st4 hlib_ne false none (some g.in1) (by omega) hwh
    (hk_work st4 (some g.in1) (by dsimp only [st4, st3, st2, st1]; exact hbase)
      (by dsimp only [st4, st3, st2, st1]; exact hlib_le)
      (by rw [toBlocks_length, if_neg hlib_ne]; try decide))
  have hv1_eq : v1 = st.lib.getD g.in1 false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg1_lt]; rfl
  dsimp only [g, c] at hv1_eq
  refine ⟨st4,
    by simp [st4, st3, st2, st1, Function.update],
    by simp [st4, st3, st2, st1, Function.update],
    by simp [st4, st3, st2, st1, Function.update],
    by simp [st4, Function.update, hv1_eq],
    by simp [st4, st3, st2, st1, Function.update],
    by simp [st4, st3, st2, st1, Function.update],
    by simp [st4, st3, st2, st1, Function.update],
    by simp [st4, st3, st2, st1, Function.update],
    by rw [show st4.regs 6 = g.in2 by simp [st4, st3, st2, Function.update]],
    rfl, rfl, ?_⟩
  have hstep := (((((((hbr.trans h99).trans h100).trans h101).trans h102).trans h103).trans
    h107).trans h108)
  refine hstep.mono ?_
  have hk_0 := hk_work st none hbase hlib_le (by rw [toBlocks_length, if_neg hlib_ne]; try decide)
  have hk_1 := hk_work st1 none (by dsimp only [st1]; exact hbase)
    (by dsimp only [st1]; exact hlib_le) (by rw [toBlocks_length, if_neg hst1_ne]; try decide)
  have hk_2 := hk_work st2 none (by dsimp only [st2, st1]; exact hbase)
    (by dsimp only [st2, st1]; exact hlib_le) (by rw [toBlocks_length, if_neg hst2_ne]; try decide)
  have hk_3 := hk_work st3 (some g.in1) (by dsimp only [st3, st2, st1]; exact hbase)
    (by dsimp only [st3, st2, st1]; exact hlib_le)
    (by rw [toBlocks_length, if_neg hlib_ne]; try decide)
  have hk_4 := hk_work st4 (some g.in1) (by dsimp only [st4, st3, st2, st1]; exact hbase)
    (by dsimp only [st4, st3, st2, st1]; exact hlib_le)
    (by rw [toBlocks_length, if_neg hlib_ne]; try decide)
  have hbs0 : blockStart (st.toBlocks l false none none) (regBlock 0) ≤ k :=
    le_trans (blockStart_mono (by simp only [regBlock]; decide)) hk_0
  have hbs6 : blockStart (st1.toBlocks l false none none) (regBlock 6) ≤ k :=
    le_trans (blockStart_mono (by simp only [regBlock]; decide)) hk_1
  have hbs9_2 : blockStart (st2.toBlocks l false none none) 9 ≤ k :=
    le_trans (blockStart_mono (by decide : 9 ≤ 10)) hk_2
  have hbs9_3 : blockStart (st3.toBlocks l false none (some g.in1)) 9 ≤ k :=
    le_trans (blockStart_mono (by decide : 9 ≤ 10)) hk_3
  have hbs9_4 : blockStart (st4.toBlocks l false none (some g.in1)) 9 ≤ k :=
    le_trans (blockStart_mono (by decide : 9 ≤ 10)) hk_4
  rw [show regBlock 0 = 7 by decide] at hbs0 ⊢
  rw [show regBlock 6 = 6 by decide] at hbs6 ⊢
  have hm_in1 : (g.in1 + 1) * (24 * k + 120) ≤ 24 * (k + 15) ^ 2 := by
    have h1 : g.in1 + 1 ≤ k + 15 := by omega
    have h2 : 24 * k + 120 ≤ 24 * (k + 15) := by omega
    have h3 := Nat.mul_le_mul h1 h2
    rwa [show (k + 15) * (24 * (k + 15)) = 24 * (k + 15) ^ 2 by ring] at h3
  have h42w2 : 42 * (k + 15) ≤ 4 * (k + 15) ^ 2 := by
    have h1 : 42 ≤ 4 * (k + 15) := by omega
    calc 42 * (k + 15) ≤ (4 * (k + 15)) * (k + 15) := Nat.mul_le_mul_right _ h1
      _ = 4 * (k + 15) ^ 2 := by ring
  have hls : st.lib.length ≤ k := by omega
  clear hbr h99 h100 h101 h102 h103 h107 h108 hstep hk_work hk_0 hk_1 hk_2 hk_3 hk_4
  generalize blockStart (st.toBlocks l false none none) 7 = b0 at hbs0 ⊢
  generalize blockStart (st1.toBlocks l false none none) 6 = b1 at hbs6 ⊢
  generalize blockStart (st2.toBlocks l false none none) 9 = b2 at hbs9_2 ⊢
  generalize blockStart (st3.toBlocks l false none (some g.in1)) 9 = b3 at hbs9_3 ⊢
  generalize blockStart (st4.toBlocks l false none (some g.in1)) 9 = b4 at hbs9_4 ⊢
  generalize st.lib.length = ls at hls ⊢
  have hlin :
      1 + 1 + (4 * b0 + 4 * 7 + 6 * l + 9) + (4 * b1 + 4 * 6 + 6 * l + 9) + (4 * b2 + 45) +
        (4 * b3 + 4 * ls + 75) + (4 * b4 + 6 * ls + 50) ≤ 4 * (k + 15) ^ 2 := by
    have hs1 := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hbs0)
      (Nat.mul_le_mul_left 4 hbs6)) (Nat.mul_le_mul_left 4 hbs9_2)
    have hs2 := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hbs9_3)
      (Nat.mul_le_mul_left 4 hbs9_4)) (Nat.mul_le_mul_left 12 hlk)
    have hs3 := Nat.add_le_add (Nat.mul_le_mul_left 4 hls) (Nat.mul_le_mul_left 6 hls)
    have hs := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hs1 hs2) hs3) (by decide : 242 ≤ 630)
    rw [show 1 + 1 + (4 * b0 + 4 * 7 + 6 * l + 9) + (4 * b1 + 4 * 6 + 6 * l + 9) + (4 * b2 + 45) +
        (4 * b3 + 4 * ls + 75) + (4 * b4 + 6 * ls + 50) =
        (((4 * b0 + 4 * b1 + 4 * b2) + (4 * b3 + 4 * b4 + 12 * l)) + (4 * ls + 6 * ls)) + 242
        by ring]
    rw [show (((4 * k + 4 * k + 4 * k) + (4 * k + 4 * k + 12 * k)) + (4 * k + 6 * k)) + 630 =
        42 * (k + 15) by ring] at hs
    exact le_trans hs h42w2
  rw [show ((((((1 + 1 + (4 * b0 + 4 * 7 + 6 * l + 9)) + (4 * b1 + 4 * 6 + 6 * l + 9)) +
      (4 * b2 + 45)) + (g.in1 + 1) * (24 * k + 120)) + (4 * b3 + 4 * ls + 75)) +
      (4 * b4 + 6 * ls + 50)) =
      (1 + 1 + (4 * b0 + 4 * 7 + 6 * l + 9) + (4 * b1 + 4 * 6 + 6 * l + 9) + (4 * b2 + 45) +
        (4 * b3 + 4 * ls + 75) + (4 * b4 + 6 * ls + 50)) + (g.in1 + 1) * (24 * k + 120) by ring,
    show 28 * (k + 15) ^ 2 = 4 * (k + 15) ^ 2 + 24 * (k + 15) ^ 2 by ring]
  exact Nat.add_le_add hlin hm_in1

private lemma run_lblGatesLoop_step2 {k : ℕ} {p : SymbolicTermProg}
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (yAssign : ℕ → Bool) {cktIdx : ℕ} (hckt : cktIdx < p.lib.length)
    (xSub : Fin (p.lib[cktIdx]'hckt).numIn → Bool) {gi : ℕ}
    (st4 : SymTMState) (hbase : st4.base.length ≤ p.numIn + p.numHid)
    (hgi_lt : gi < (p.lib[cktIdx]'hckt).gates.length)
    (hf3 : st4.flags 3 = st4.lib.getD ((p.lib[cktIdx]'hckt).gates[gi]'hgi_lt).in1 false)
    (hr6 : st4.regs 6 = ((p.lib[cktIdx]'hckt).gates[gi]'hgi_lt).in2)
    (hlib : st4.lib = evalTermGates ((p.lib[cktIdx]'hckt).gates.take gi) (List.ofFn xSub)) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let c := p.lib[cktIdx]'hckt
    ∃ st9 : SymTMState,
      st9.flags 0 = st4.flags 0 ∧ st9.flags 1 = st4.flags 1 ∧ st9.flags 2 = st4.flags 2 ∧
        st9.regs 1 = st4.regs 1 ∧ st9.regs 2 = st4.regs 2 ∧ st9.regs 3 = st4.regs 3 ∧
        st9.regs 5 = st4.regs 5 ∧ st9.base = st4.base ∧
        st9.lib = evalTermGates (c.gates.take (gi + 1)) (List.ofFn xSub) ∧
        Simulates d k prog xData yAssign
          ⟨109 * microStride,
            1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l),
            1 + p.numHid, 0, symTapeOfList k (flattenBlocks (st4.toBlocks l false none none))⟩
          ⟨98 * microStride,
            1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + (gi + 1) * (2 * l + 5)),
            1 + p.numHid, 0, symTapeOfList k (flattenBlocks (st9.toBlocks l false none none))⟩
          (42 * (k + 15) ^ 2) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  let c := p.lib[cktIdx]'hckt
  have hc_wf := hwf.1 c (List.getElem_mem hckt)
  have hc_max : c.numIn + c.gates.length ≤ maxLibWires p :=
    maxLibWires_ge (List.getElem_mem hckt)
  have hmax_k : maxLibWires p ≤ k := by
    have : 2 * maxLibWires p ≤ symWorkCells p k := by unfold symWorkCells; dsimp only; omega
    omega
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have hwh : 1 + p.numHid ≤ k + 1 := by omega
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hc_end : symPosL l p + symLibPos l p.lib cktIdx + 1 + c.gates.length * (2 * l + 5) < d := by
    have h1 := symLibPos_le_libLen (l := l) hckt
    rw [encodeLibCkt_length] at h1
    have h2 : symPosL l p + (encodeLib l p.lib).length ≤ d := by
      dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen symPosL symPosT totalLibGates
      rw [encodeTrie_length, encodeLib_length]; dsimp only [l]; omega
    dsimp only [c, l] at h1 h2 ⊢; omega
  have hlib_len : st4.lib.length = c.numIn + gi := by
    rw [hlib, evalTermGates_length, List.length_ofFn, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hgi_lt)]
  have hlib_ne : st4.lib ≠ [] := by
    have hc_gates_pos : 0 < c.gates.length := hc_wf.1.1
    have hc_numIn_pos : 0 < c.numIn := by
      have hg0 := hc_wf.1.2 0 hc_gates_pos
      simp only [hc_wf.2, Nat.add_zero] at hg0; omega
    exact List.ne_nil_of_length_pos (by omega)
  have hlib_le : st4.lib.length ≤ maxLibWires p := by
    rw [hlib_len]; dsimp only [c] at hc_max hgi_lt ⊢; omega
  have hk_work : ∀ (s : SymTMState) (m : Option ℕ) {b : ℕ},
      s.base.length ≤ p.numIn + p.numHid → s.lib.length ≤ maxLibWires p →
      b ≤ (s.toBlocks l false none m).length → blockStart (s.toBlocks l false none m) b ≤ k :=
    fun s m {b} hb hl hbi => blockStart_toBlocks_le_work hwork hb hl false none m hbi
  have hpos_cur : symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) +
      (2 * l + 5) ≤ d := by
    have hm1 : gi + 1 ≤ c.gates.length := hgi_lt
    have hm2 : (gi + 1) * (2 * l + 5) ≤ c.gates.length * (2 * l + 5) :=
      Nat.mul_le_mul_right _ hm1
    have hs : (gi + 1) * (2 * l + 5) = gi * (2 * l + 5) + (2 * l + 5) := Nat.add_one_mul _ _
    omega
  let g := c.gates[gi]'hgi_lt
  have hg_wf := hc_wf.1.2 gi hgi_lt
  rw [hc_wf.2, Nat.add_zero] at hg_wf
  have hg2_lt : g.in2 < st4.lib.length := by
    rw [hlib_len]; dsimp only [g, c] at hg_wf ⊢; omega
  have hg2_pow : g.in2 < 2 ^ l := by omega
  have hpos_gi_end : symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) +
      1 + l + l + 4 ≤ d := by omega
  have h109 := run_copyReg
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 109) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 6 0 (by decide) rfl
    (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l))
    hl1 st4 false none none (by omega) hwh
    (hk_work st4 none hbase hlib_le
      (by rw [toBlocks_length, if_neg hlib_ne]; simp only [regBlock]; decide))
  let st5 : SymTMState := { st4 with regs := Function.update st4.regs 0 g.in2 }
  have hst5_eq : { st4 with regs := Function.update st4.regs 0 (st4.regs 6 % 2 ^ l) } = st5 := by
    have : st4.regs 6 = g.in2 := hr6
    rw [this, Nat.mod_eq_of_lt hg2_pow]
  rw [hst5_eq] at h109
  have h110 := run_initLibMark
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 110) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l))
    hl1 st5 hlib_ne false none (by omega) hwh
    (hk_work st5 none (by dsimp only [st5]; exact hbase) (by dsimp only [st5]; exact hlib_le)
      (by rw [toBlocks_length, if_neg hlib_ne]; try decide))
  have h111 := run_advanceLibMarkLoop
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opB := 111) (opDone := 115)
    (opDec := 112) (opAdv := 113) (opJmp := 114)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl rfl rfl rfl rfl rfl
    (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l))
    hl1 hg2_pow (by omega) hwh st5 rfl
    (m0 := 0) (by dsimp only [st5]; omega) false none
    (fun m hm => hk_work st5 (some m) (by dsimp only [st5]; exact hbase)
      (by dsimp only [st5]; exact hlib_le)
      (by rw [toBlocks_length, if_neg hlib_ne]; try decide))
  dsimp only at h111
  rw [Nat.zero_add] at h111
  let st6 : SymTMState := { st5 with regs := Function.update st5.regs 0 0 }
  have hin2_st6 : g.in2 < st6.lib.length := hg2_lt
  have h115 := run_readMarkedLibToFlag
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 115) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 4 rfl
    (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l))
    hl1 st6 hin2_st6 false none (by omega) hwh
    (hk_work st6 (some g.in2) (by dsimp only [st6, st5]; exact hbase)
      (by dsimp only [st6, st5]; exact hlib_le)
      (by rw [toBlocks_length, if_neg hlib_ne]; try decide))
  let v2 := st6.lib[g.in2]'hin2_st6
  let st7 : SymTMState := { st6 with flags := Function.update st6.flags 4 v2 }
  have h116 := run_clearLibMarks
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 116) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l))
    hl1 st7 hlib_ne false none (some g.in2) (by omega) hwh
    (hk_work st7 (some g.in2) (by dsimp only [st7, st6, st5]; exact hbase)
      (by dsimp only [st7, st6, st5]; exact hlib_le)
      (by rw [toBlocks_length, if_neg hlib_ne]; try decide))
  have h117 := run_evalGateTT
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 117) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl l st7 false none none
    (pos := symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l)
    (by omega) (1 + p.numHid)
  let ttIdx := (if st7.flags 3 then 2 else 0) + (if st7.flags 4 then 1 else 0)
  let gOut := xData (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) +
    1 + l + l + ttIdx)
  let st8 : SymTMState := { st7 with flags := Function.update st7.flags 3 gOut }
  have hgOut_eq : gOut = g.tt (st4.lib.getD g.in1 false) (st4.lib.getD g.in2 false) := by
    have hf3' : st7.flags 3 = st4.lib.getD g.in1 false := by
      dsimp only [st7, st6, st5]
      simp only [Function.update]
      rw [dif_neg (by decide : (3 : Fin 5) ≠ 4)]
      exact hf3
    have hf4' : st7.flags 4 = st4.lib.getD g.in2 false := by
      have h_eq : v2 = st4.lib.getD g.in2 false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg2_lt]; rfl
      simp [st7, Function.update, h_eq]
    have htt_lt : ttIdx < 4 := by dsimp only [ttIdx]; split_ifs <;> omega
    dsimp only [gOut, xData]
    rw [show symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l + ttIdx =
      symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + (1 + 2 * l + ttIdx) by
        omega,
      symData_lib_gate k p xIn hckt hgi_lt (by omega)]
    unfold encodeLibGate
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp [encodeBitsBE_length]; omega),
      show ([true] ++ encodeBitsBE l g.in1 ++ encodeBitsBE l g.in2).length = 1 + 2 * l by
        simp [encodeBitsBE_length]; omega,
      Nat.add_sub_cancel_left]
    dsimp only [ttIdx]
    rw [hf3', hf4']
    cases (st4.lib.getD g.in1 false) <;> cases (st4.lib.getD g.in2 false) <;> rfl
  let st9 : SymTMState := { st8 with lib := st8.lib ++ [st8.flags 3] }
  have hst9_lib_eq : st9.lib = evalTermGates (c.gates.take (gi + 1)) (List.ofFn xSub) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hgi_lt, Option.toList_some]
    simp only [evalTermGates, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change st8.lib ++ [st8.flags 3] = _
    have hst8_lib : st8.lib = evalTermGates (c.gates.take gi) (List.ofFn xSub) := hlib
    have hst8_f3 : st8.flags 3 = gOut := by simp [st8, Function.update]
    rw [hst8_lib, hst8_f3, hgOut_eq]
    simp only [evalTermGates, hlib, g, c]
  have hst9_lib_le : st9.lib.length ≤ maxLibWires p := by
    rw [hst9_lib_eq, evalTermGates_length, List.length_ofFn, List.length_take]
    rw [Nat.min_eq_left hgi_lt]
    dsimp only [c] at hgi_lt hc_max ⊢; omega
  have hst9_ne : st9.lib ≠ [] := by
    simp only [st9, ne_eq, List.append_eq_nil_iff, List.cons_ne_nil, and_false, not_false_eq_true]
  have h118 := run_appendLibWireFromB1
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 118) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l + 4))
    hl1 st8 false none (by omega) hwh
    (hk_work st9 none (by dsimp only [st9, st8, st7, st6, st5]; exact hbase)
      hst9_lib_le (by rw [toBlocks_length, if_neg hst9_ne]; try omega))
  have h119 := run_jump
    (h := p.numHid) (data := encodeSymData k p xIn)
    htot xData yAssign (opIdx := 119) (target := 98) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl
    (1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l + 4))
    (1 + p.numHid) 0 (Nat.zero_lt_succ k)
    (symTapeOfList k (flattenBlocks (st9.toBlocks l false none none)))
  have hpos_next : symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + 1 + l + l +
      4 = symPosL l p + symLibPos l p.lib cktIdx + 1 + (gi + 1) * (2 * l + 5) := by ring
  refine ⟨st9,
    by simp [st9, st8, st7, st6, st5, Function.update],
    by simp [st9, st8, st7, st6, st5, Function.update],
    by simp [st9, st8, st7, st6, st5, Function.update],
    by simp [st9, st8, st7, st6, st5, Function.update],
    by simp [st9, st8, st7, st6, st5, Function.update],
    by simp [st9, st8, st7, st6, st5, Function.update],
    by simp [st9, st8, st7, st6, st5, Function.update],
    rfl, hst9_lib_eq, ?_⟩
  have hstep := ((((((h109.trans h110).trans h111).trans h115).trans h116).trans h117).trans
    h118).trans h119
  rw [← hpos_next]
  refine hstep.mono ?_
  have hk_5 := hk_work st5 none (by dsimp only [st5]; exact hbase)
    (by dsimp only [st5]; exact hlib_le) (by rw [toBlocks_length, if_neg hlib_ne]; try decide)
  have hk_6 := hk_work st6 (some g.in2) (by dsimp only [st6, st5]; exact hbase)
    (by dsimp only [st6, st5]; exact hlib_le) (by rw [toBlocks_length, if_neg hlib_ne]; try decide)
  have hk_7 := hk_work st7 (some g.in2) (by dsimp only [st7, st6, st5]; exact hbase)
    (by dsimp only [st7, st6, st5]; exact hlib_le)
    (by rw [toBlocks_length, if_neg hlib_ne]; try decide)
  have hk_8 := hk_work st8 none (by dsimp only [st8, st7, st6, st5]; exact hbase)
    (by dsimp only [st8, st7, st6, st5]; exact hlib_le)
    (by rw [toBlocks_length, if_neg hlib_ne]; try decide)
  have hbs9_5 : blockStart (st5.toBlocks l false none none) 9 ≤ k :=
    le_trans (blockStart_mono (by decide : 9 ≤ 10)) hk_5
  have hbs9_6 : blockStart (st6.toBlocks l false none (some g.in2)) 9 ≤ k :=
    le_trans (blockStart_mono (by decide : 9 ≤ 10)) hk_6
  have hbs9_7 : blockStart (st7.toBlocks l false none (some g.in2)) 9 ≤ k :=
    le_trans (blockStart_mono (by decide : 9 ≤ 10)) hk_7
  have hbs9_8 : blockStart (st8.toBlocks l false none none) 9 ≤ k :=
    le_trans (blockStart_mono (by decide : 9 ≤ 10)) hk_8
  have hcopy_tight : 6 * k + 50 + l * (14 * k + 115) ≤ 15 * (k + 15) ^ 2 := by
    have h1 : l * (14 * k + 115) ≤ k * (14 * k + 115) := Nat.mul_le_mul_right _ hlk
    have h2 : 6 * k + 50 + k * (14 * k + 115) + (k ^ 2 + 329 * k + 3325) =
        15 * (k + 15) ^ 2 := by ring
    omega
  have hm_in2 : (g.in2 + 1) * (24 * k + 120) ≤ 24 * (k + 15) ^ 2 := by
    have h1 : g.in2 + 1 ≤ k + 15 := by omega
    have h2 : 24 * k + 120 ≤ 24 * (k + 15) := by omega
    have h3 := Nat.mul_le_mul h1 h2
    rwa [show (k + 15) * (24 * (k + 15)) = 24 * (k + 15) ^ 2 by ring] at h3
  have h32w2 : 32 * (k + 15) ≤ 3 * (k + 15) ^ 2 := by
    have h1 : 32 ≤ 3 * (k + 15) := by omega
    calc 32 * (k + 15) ≤ (3 * (k + 15)) * (k + 15) := Nat.mul_le_mul_right _ h1
      _ = 3 * (k + 15) ^ 2 := by ring
  have hl4 : st4.lib.length ≤ k := by omega
  clear h109 h110 h111 h115 h116 h117 h118 h119 hstep hk_work hk_5 hk_6 hk_7 hk_8
  generalize blockStart (st5.toBlocks l false none none) 9 = b5 at hbs9_5 ⊢
  generalize blockStart (st6.toBlocks l false none (some g.in2)) 9 = b6 at hbs9_6 ⊢
  generalize blockStart (st7.toBlocks l false none (some g.in2)) 9 = b7 at hbs9_7 ⊢
  generalize blockStart (st8.toBlocks l false none none) 9 = b8 at hbs9_8 ⊢
  generalize st4.lib.length = l4 at hl4 ⊢
  have hlin :
      (4 * b5 + 45) + (4 * b6 + 4 * l4 + 75) + (4 * b7 + 6 * l4 + 50) + 15 +
        (4 * b8 + 6 * l4 + 75) + 1 ≤ 3 * (k + 15) ^ 2 := by
    have hs1 := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hbs9_5)
      (Nat.mul_le_mul_left 4 hbs9_6)) (Nat.mul_le_mul_left 4 hbs9_7)
    have hs2 := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hbs9_8)
      (Nat.mul_le_mul_left 4 hl4)) (Nat.add_le_add (Nat.mul_le_mul_left 6 hl4)
      (Nat.mul_le_mul_left 6 hl4))
    have hs := Nat.add_le_add (Nat.add_le_add hs1 hs2) (by decide : 261 ≤ 480)
    rw [show (4 * b5 + 45) + (4 * b6 + 4 * l4 + 75) + (4 * b7 + 6 * l4 + 50) + 15 +
        (4 * b8 + 6 * l4 + 75) + 1 =
        ((4 * b5 + 4 * b6 + 4 * b7) + (4 * b8 + 4 * l4 + (6 * l4 + 6 * l4))) + 261 by ring]
    rw [show ((4 * k + 4 * k + 4 * k) + (4 * k + 4 * k + (6 * k + 6 * k))) + 480 =
        32 * (k + 15) by ring] at hs
    exact le_trans hs h32w2
  rw [show (((((((6 * k + 50 + l * (14 * k + 115)) + (4 * b5 + 45)) +
      (g.in2 + 1) * (24 * k + 120)) + (4 * b6 + 4 * l4 + 75)) +
      (4 * b7 + 6 * l4 + 50)) + 15) + (4 * b8 + 6 * l4 + 75)) + 1 =
      (6 * k + 50 + l * (14 * k + 115)) + ((g.in2 + 1) * (24 * k + 120)) +
        ((4 * b5 + 45) + (4 * b6 + 4 * l4 + 75) + (4 * b7 + 6 * l4 + 50) + 15 +
          (4 * b8 + 6 * l4 + 75) + 1) by ring,
    show 42 * (k + 15) ^ 2 = 15 * (k + 15) ^ 2 + 24 * (k + 15) ^ 2 + 3 * (k + 15) ^ 2 by ring]
  exact Nat.add_le_add (Nat.add_le_add hcopy_tight hm_in2) hlin

private lemma run_lblGatesLoop {k : ℕ} {p : SymbolicTermProg}
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (yAssign : ℕ → Bool) {cktIdx : ℕ} (hckt : cktIdx < p.lib.length)
    (xSub : Fin (p.lib[cktIdx]'hckt).numIn → Bool) {gi : ℕ}
    (st : SymTMState) (hbase : st.base.length ≤ p.numIn + p.numHid)
    (hgi : gi ≤ (p.lib[cktIdx]'hckt).gates.length)
    (hlib : st.lib = evalTermGates ((p.lib[cktIdx]'hckt).gates.take gi) (List.ofFn xSub)) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let c := p.lib[cktIdx]'hckt
    ∃ st' : SymTMState,
      st'.flags 0 = st.flags 0 ∧ st'.flags 1 = st.flags 1 ∧ st'.flags 2 = st.flags 2 ∧
        st'.regs 1 = st.regs 1 ∧ st'.regs 2 = st.regs 2 ∧ st'.regs 3 = st.regs 3 ∧
        st'.regs 5 = st.regs 5 ∧ st'.base = st.base ∧
        st'.lib = evalTermGates c.gates (List.ofFn xSub) ∧
        Simulates d k prog xData yAssign
          ⟨98 * microStride, 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5)),
            1 + p.numHid, 0, symTapeOfList k (flattenBlocks (st.toBlocks l false none none))⟩
          ⟨120 * microStride,
            1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + c.gates.length * (2 * l + 5)),
            1 + p.numHid, 0, symTapeOfList k (flattenBlocks (st'.toBlocks l false none none))⟩
          ((c.gates.length - gi + 1) * (70 * (k + 15) ^ 2)) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  let c := p.lib[cktIdx]'hckt
  have hc_wf := hwf.1 c (List.getElem_mem hckt)
  have hc_gates_pos : 0 < c.gates.length := hc_wf.1.1
  have hc_numIn_pos : 0 < c.numIn := by
    have hg0 := hc_wf.1.2 0 hc_gates_pos
    simp only [hc_wf.2, Nat.add_zero] at hg0
    omega
  have hc_max : c.numIn + c.gates.length ≤ maxLibWires p :=
    maxLibWires_ge (List.getElem_mem hckt)
  have hmax_k : maxLibWires p ≤ k := by
    have : 2 * maxLibWires p ≤ symWorkCells p k := by unfold symWorkCells; dsimp only; omega
    omega
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have hpow_k : k < 2 ^ l := hnh.2
  have hwh : 1 + p.numHid ≤ k + 1 := by omega
  have hc_end : symPosL l p + symLibPos l p.lib cktIdx + 1 + c.gates.length * (2 * l + 5) < d := by
    have h1 := symLibPos_le_libLen (l := l) hckt
    rw [encodeLibCkt_length] at h1
    have h2 : symPosL l p + (encodeLib l p.lib).length ≤ d := by
      dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen symPosL symPosT totalLibGates
      rw [encodeTrie_length, encodeLib_length]; dsimp only [l]; omega
    dsimp only [c, l] at h1 h2 ⊢; omega
  set rem := c.gates.length - gi
  have hrem_eq : gi + rem = c.gates.length := by dsimp only [c, rem]; omega
  clear_value rem
  induction rem generalizing gi st with
  | zero =>
    have hgi_eq : gi = c.gates.length := by omega
    have hlib_eq : st.lib = evalTermGates c.gates (List.ofFn xSub) := by
      change st.lib = evalTermGates ((p.lib[cktIdx]'hckt).gates.take gi) (List.ofFn xSub) at hlib
      rw [hgi_eq, List.take_length] at hlib
      exact hlib
    have hlib_le : st.lib.length ≤ maxLibWires p := by
      rw [hlib_eq, evalTermGates_length, List.length_ofFn]; exact hc_max
    have hbr := run_branchData
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot xData yAssign (opIdx := 98) (onZero := 120) (onOne := 99)
      (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
      (pos := symPosL l p + symLibPos l p.lib cktIdx + 1 + c.gates.length * (2 * l + 5))
      hc_end (1 + p.numHid) 0 (Nat.zero_lt_succ k)
      (symTapeOfList k (flattenBlocks (st.toBlocks l false none none)))
    dsimp only at hbr
    have hbit0 : xData (symPosL l p + symLibPos l p.lib cktIdx + 1 +
        c.gates.length * (2 * l + 5)) = false :=
      symData_lib_gate_end k p xIn hckt
    rw [hbit0] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
    refine ⟨st, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlib_eq, ?_⟩
    rw [hgi_eq, Nat.sub_self, Nat.zero_add, Nat.one_mul]
    have hk_w := sym_w_le_w2 k
    exact hbr.mono (by omega)
  | succ rem' ih =>
    have hgi_lt : gi < c.gates.length := by omega
    have hs1 := run_lblGatesLoop_step1 hwf xIn hlen hwork yAssign hckt xSub st hbase hgi_lt hlib
    dsimp only at hs1
    rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
      show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at hs1
    obtain ⟨st4, hf0_4, hf1_4, hf2_4, hf3_4, hr1_4, hr2_4, hr3_4, hr5_4, hr6_4, hbase_4, hlib_4,
      hsim1⟩ := hs1
    have hs2 := run_lblGatesLoop_step2 hwf xIn hlen hwork yAssign hckt xSub st4
      (by rw [hbase_4]; exact hbase) hgi_lt (by rw [hlib_4]; exact hf3_4) hr6_4
      (by rw [hlib_4]; exact hlib)
    dsimp only at hs2
    rw [show Nat.clog 2 (k + 2) = l from rfl, show (encodeSymData k p xIn).length = d from rfl,
      show (fun j => (encodeSymData k p xIn).getD j false) = xData from rfl] at hs2
    obtain ⟨st9, hf0_9, hf1_9, hf2_9, hr1_9, hr2_9, hr3_9, hr5_9, hbase_9, hlib_9, hsim2⟩ := hs2
    have hih := ih (gi := gi + 1) (st := st9) (by rw [hbase_9, hbase_4]; exact hbase)
      (by dsimp only [c] at hgi_lt ⊢; omega) hlib_9 (by dsimp only [c] at hrem_eq ⊢; omega)
    dsimp only at hih
    obtain ⟨st', hf0', hf1', hf2', hr1', hr2', hr3', hr5', hbase', hlib', hsim_ih⟩ := hih
    refine ⟨st', hf0'.trans (hf0_9.trans hf0_4), hf1'.trans (hf1_9.trans hf1_4),
      hf2'.trans (hf2_9.trans hf2_4), hr1'.trans (hr1_9.trans hr1_4),
      hr2'.trans (hr2_9.trans hr2_4), hr3'.trans (hr3_9.trans hr3_4),
      hr5'.trans (hr5_9.trans hr5_4), hbase'.trans (hbase_9.trans hbase_4), hlib',
      ((hsim1.trans hsim2).trans hsim_ih).mono ?_⟩
    have hsub_eq : (p.lib[cktIdx]'hckt).gates.length - gi = rem' + 1 := by
      dsimp only [c] at hrem_eq; omega
    have hsub_eq' : (p.lib[cktIdx]'hckt).gates.length - (gi + 1) = rem' := by
      dsimp only [c] at hrem_eq; omega
    have hmul : (rem' + 1 + 1) * (70 * (k + 15) ^ 2) =
        28 * (k + 15) ^ 2 + 42 * (k + 15) ^ 2 + (rem' + 1) * (70 * (k + 15) ^ 2) := by ring
    rw [hsub_eq, hsub_eq', hmul]

private lemma repeatLoop_cost_le (x1 x2 x3 x4 x5 x6 x7 x8 x9 F R : ℕ)
    (h : x1 + x2 + x3 + x4 + 9 + x5 + x6 + x7 + x8 + x9 ≤ F) :
    x1 + x2 + x3 + x4 + 9 + (x5 + x6 + x7) + x8 + x9 + (R + 1) * F ≤ (R + 1 + 1) * F := by
  rw [Nat.succ_mul (R + 1)]
  omega

lemma run_repeatLoop {k : ℕ} {p : SymbolicTermProg}
    (hwf : p.WellFormed) (xIn : Fin p.numIn → Bool)
    (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (hcount : p.maxCount ≤ k) (yAssign : ℕ → Bool)
    {i cktIdx count r : ℕ} (isXor : Bool) (accB : Bool)
    (hi : i < p.ops.length) (hckt : cktIdx < p.lib.length)
    (hnumIn : (symOpArgs (p.ops[i]'hi)).length = (p.lib[cktIdx]'hckt).numIn)
    (hargs_wf : ∀ a ∈ symOpArgs (p.ops[i]'hi),
      a.1 ≤ p.numIn + p.numHid ∧ a.2 ≤ p.numIn + p.numHid ∧
        ∀ r' < count, a.1 + r' * a.2 < p.numIn + p.numHid)
    (hcount_le : count ≤ p.maxCount) (hr_le : r < count)
    (st : SymTMState) (hf1 : st.flags 1 = accB) (hf2 : st.flags 2 = isXor)
    (hr1 : st.regs 1 = i) (hr2 : st.regs 2 = count - r) (hr3 : st.regs 3 = r)
    (hr5 : st.regs 5 = cktIdx) (hbase : st.base.length = p.numIn + p.numHid) (hlib : st.lib = []) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let args := symOpArgs (p.ops[i]'hi)
    let c := p.lib[cktIdx]'hckt
    let finalAcc := ((List.range count).drop r).foldl (fun a r' =>
      let xSub : Fin c.numIn → Bool := fun j =>
        let spec := args.getD j.val (0, 0)
        st.base.getD (spec.1 + r' * spec.2) false
      let bit := c.eval xSub (fun _ => false)
      if isXor then Bool.xor a bit else a && bit) accB
    ∃ (st' : SymTMState) (dh' : ℕ),
      dh' ≤ d ∧ st'.flags 0 = st.flags 0 ∧ st'.flags 1 = finalAcc ∧
        st'.regs 1 = i ∧ st'.regs 2 = 0 ∧ st'.base = st.base ∧ st'.lib = [] ∧
        Simulates d k prog xData yAssign
          ⟨73 * microStride, 1 + (symOpPos l p i + symOpHeadLen l (p.ops[i]'hi)),
            1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st.toBlocks l false none none))⟩
          ⟨126 * microStride, dh', 1 + p.numHid, 0,
            symTapeOfList k (flattenBlocks (st'.toBlocks l false none none))⟩
          ((count - r) * (40 * (k + 15) ^ 4)) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  set args := symOpArgs (p.ops[i]'hi)
  let c := p.lib[cktIdx]'hckt
  have hc_wf := hwf.1 c (List.getElem_mem hckt)
  have hc_gates_pos : 0 < c.gates.length := hc_wf.1.1
  have hc_numIn_pos : 0 < c.numIn := by
    have hg0 := hc_wf.1.2 0 hc_gates_pos
    rw [hc_wf.2, Nat.add_zero] at hg0; omega
  have hc_max : c.numIn + c.gates.length ≤ maxLibWires p :=
    maxLibWires_ge (List.getElem_mem hckt)
  have hmax_k : maxLibWires p ≤ k := by
    have : 2 * maxLibWires p ≤ symWorkCells p k := by unfold symWorkCells; dsimp only; omega
    omega
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hnh := sym_numInHid_lt_pow hwork
  have hpow_k : k < 2 ^ l := hnh.2
  have hwh : 1 + p.numHid ≤ k + 1 := by omega
  have hpos_args_end : symOpPos l p i + symOpHeadLen l (p.ops[i]'hi) +
      args.length * (2 * l + 1) ≤ d := by
    have h1 : symOpPos l p (i + 1) + 1 ≤ d :=
      symOpPos_le_d (k := k) (p := p) (xIn := xIn) (i + 1)
    rw [symOpPos_succ hi, ← symOpHeadLen_add_args l (p.ops[i]'hi)] at h1
    dsimp only [args]; omega
  have hk_work : ∀ (s : SymTMState) {b : ℕ},
      s.base.length ≤ p.numIn + p.numHid → s.lib.length ≤ maxLibWires p →
      b ≤ (s.toBlocks l false none none).length →
      blockStart (s.toBlocks l false none none) b ≤ k :=
    fun s {b} hb hl hbi => blockStart_toBlocks_le_work hwork hb hl false none none hbi
  set rem := count - r
  have hrem_pos : 0 < rem := by omega
  have hr_eq : r + rem = count := by omega
  clear_value rem
  induction rem generalizing r accB st with
  | zero => omega
  | succ rem' ih =>
    have hargs_max : args.length ≤ maxLibWires p := by
      rw [hnumIn]; dsimp only [c] at hc_max; omega
    have hargs := run_lblArgsLoop xIn hlen hwork yAssign hi hr_le hargs_wf
      hargs_max st hr3 hbase (Nat.zero_le _) (by simp [hlib])
    dsimp only at hargs
    rw [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hargs
    obtain ⟨st1, hf0_1, hf1_1, hf2_1, hr1_1, hr2_1, hr3_1, hr5_1, hbase_1, hlib_1, hsim_args⟩ :=
      hargs
    let xSub : Fin c.numIn → Bool := fun j =>
      let spec := args.getD j.val (0, 0)
      st.base.getD (spec.1 + r * spec.2) false
    have hst1_lib_xSub : st1.lib = List.ofFn xSub := by
      rw [hlib_1]
      refine List.ext_getElem
        (by simp only [List.length_map, List.length_ofFn]; dsimp only [args, c]; exact hnumIn)
        (fun j hj1 hj2 => ?_)
      have hj_lt : j < (symOpArgs (p.ops[i]'hi)).length := by simpa only [List.length_map] using hj1
      simp only [List.getElem_map, List.getElem_ofFn, xSub, args,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]; rfl
    have hseek_ckt := run_lblArgsDone_seekCkt xIn hlen hwork yAssign hi hckt st1
      (by rw [hr5_1, hr5]) (by rw [hbase_1, hbase])
      (by rw [hst1_lib_xSub, List.length_ofFn]; dsimp only [c] at hc_max ⊢; omega)
    let st2 : SymTMState := { st1 with regs := Function.update st1.regs 6 0 }
    have hgates := run_lblGatesLoop hwf xIn hlen hwork yAssign hckt xSub st2
      (by dsimp only [st2]; rw [hbase_1, hbase]) (Nat.zero_le _)
      (by simp [st2, hst1_lib_xSub, evalTermGates])
    dsimp only at hgates
    rw [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hgates
    obtain ⟨st3, hf0_3, hf1_3, hf2_3, hr1_3, hr2_3, hr3_3, hr5_3, hbase_3, hlib_3, hsim_gates⟩ :=
      hgates
    have hst3_lib_ne : st3.lib ≠ [] := by
      have hc_pos : 0 < c.numIn + c.gates.length := by omega
      dsimp only [c] at hc_pos
      rw [hlib_3]; refine List.ne_nil_of_length_pos ?_
      rw [evalTermGates_length, List.length_ofFn]; exact hc_pos
    have hst3_lib_le : st3.lib.length ≤ maxLibWires p := by
      rw [hlib_3, evalTermGates_length, List.length_ofFn]; exact hc_max
    have hst3_base_le : st3.base.length ≤ p.numIn + p.numHid := by
      rw [hbase_3, hbase_1, hbase]
    have hst3_bs10 : blockStart (st3.toBlocks l false none none) 10 ≤ k :=
      hk_work st3 hst3_base_le hst3_lib_le
        (by rw [toBlocks_length, if_neg hst3_lib_ne]; try decide)
    have hc_gate_pos : symPosL l p + symLibPos l p.lib cktIdx + 1 +
        c.gates.length * (2 * l + 5) < d := by
      have h1 := symLibPos_le_libLen (l := l) hckt
      rw [encodeLibCkt_length] at h1
      have h2 : symPosL l p + (encodeLib l p.lib).length ≤ d := by
        dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen symPosL symPosT totalLibGates
        rw [encodeTrie_length, encodeLib_length]; dsimp only [l]; omega
      dsimp only [c, l] at h1 h2 ⊢; omega
    have h120 := run_readLastLibWireToB1
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot xData yAssign (opIdx := 120) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl
      (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + c.gates.length * (2 * l + 5)))
      hl1 st3 hst3_lib_ne false none (by omega) hwh hst3_bs10
    let lastBit := st3.lib[st3.lib.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hst3_lib_ne)
      Nat.zero_lt_one)
    have hlast_eq : lastBit = c.eval xSub (fun _ => false) := by
      have hc_hid : c.numHid = 0 := hc_wf.2
      unfold TermCircuit.eval
      have hinit : List.ofFn xSub ++ List.ofFn (fun _ : Fin c.numHid => false) =
          List.ofFn xSub := by
        have : (List.ofFn (fun _ : Fin c.numHid => false)) = [] :=
          List.length_eq_zero_iff.mp (by rw [List.length_ofFn, hc_hid])
        rw [this, List.append_nil]
      dsimp only [c]
      have h_last : ∀ (xs : List Bool),
          xs ≠ [] → xs.getLastD false = xs.getD (xs.length - 1) false := by
        intro xs hxs
        induction xs with
        | nil => exact absurd rfl hxs
        | cons a as ih_xs =>
          cases as with
          | nil => simp
          | cons b bs =>
            change (b :: bs).getLastD false =
              (a :: b :: bs).getD ((a :: b :: bs).length - 1) false
            rw [ih_xs (List.cons_ne_nil _ _), List.getD_eq_getElem?_getD,
              List.getD_eq_getElem?_getD]
            simp
      rw [hinit, ← hlib_3, h_last st3.lib hst3_lib_ne, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hst3_lib_ne)
        Nat.zero_lt_one)]
      rfl
    let st4 : SymTMState := { st3 with flags := Function.update st3.flags 3 lastBit }
    have hst4_ne : st4.lib ≠ [] := hst3_lib_ne
    have hst4_bs10 : blockStart (st4.toBlocks l false none none) 10 ≤ k :=
      hk_work st4 hst3_base_le hst3_lib_le (by rw [toBlocks_length, if_neg hst4_ne]; try decide)
    have hst4_bs8 : blockStart (st4.toBlocks l false none none) 8 ≤ k :=
      le_trans (blockStart_mono (by decide : 8 ≤ 10)) hst4_bs10
    have h121 := run_combineOpAcc
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot xData yAssign (opIdx := 121) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl l st4 false none none
      (1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + c.gates.length * (2 * l + 5)))
      (1 + p.numHid)
    let combBit := if st4.flags 2 then Bool.xor (st4.flags 1) (st4.flags 3)
      else st4.flags 1 && st4.flags 3
    have hcomb_eq : combBit = (if isXor then Bool.xor accB (c.eval xSub (fun _ => false))
        else accB && c.eval xSub (fun _ => false)) := by
      have hf1_4 : st4.flags 1 = accB := by
        simp [st4, Function.update, hf1_3, st2, hf1_1, hf1]
      have hf2_4 : st4.flags 2 = isXor := by
        simp [st4, Function.update, hf2_3, st2, hf2_1, hf2]
      have hf3_4 : st4.flags 3 = c.eval xSub (fun _ => false) := by
        simp [st4, Function.update, hlast_eq]
      dsimp only [combBit]; rw [hf1_4, hf2_4, hf3_4]
    let st5 : SymTMState := { st4 with flags := Function.update st4.flags 1 combBit }
    have hst5_lib_clear : blockStart (st5.toBlocks l false none none) 9 +
        (if st5.lib = [] then 1 else 2 * st5.lib.length + 1) ≤ k := by
      have hst5_ne : st5.lib ≠ [] := hst4_ne
      have h10 : blockStart (st5.toBlocks l false none none) 10 ≤ k :=
        hk_work st5 hst3_base_le hst3_lib_le (by rw [toBlocks_length, if_neg hst5_ne]; try decide)
      rw [blockStart_toBlocks_10 hst5_ne] at h10
      rw [if_neg hst5_ne, blockStart_toBlocks_9]
      omega
    have h122 := run_clearLibWires
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot xData yAssign (opIdx := 122) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl
      (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + c.gates.length * (2 * l + 5)))
      hl1 st5 false none (by omega) hwh hst5_lib_clear
    let st6 : SymTMState := { st5 with lib := [] }
    have hst6_r2 : st6.regs 2 = rem' + 1 := by
      have : st2.regs 2 = rem' + 1 := by simp [st2, hr2_1, hr2]
      simpa [← this] using hr2_3
    have hst6_lib : st6.lib = [] := rfl
    have hst6_bs3 : blockStart (st6.toBlocks l false none none) (regBlock 2 + 1) ≤ k :=
      hk_work st6 hst3_base_le (by simp [st6])
        (by rw [toBlocks_length, if_pos hst6_lib]; simp only [regBlock]; try decide)
    have h123 := run_decReg
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot xData yAssign (opIdx := 123) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) 2 rfl
      (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + c.gates.length * (2 * l + 5)))
      hl1 st6 false none none hst6_bs3
      (by rw [hst6_r2]; rw [Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ l)]; omega)
      (by omega) (1 + p.numHid) hwh
    let st7 : SymTMState := { st6 with regs := Function.update st6.regs 2 (st6.regs 2 - 1) }
    have hst7_lib : st7.lib = [] := rfl
    have hst7_bs4 : blockStart (st7.toBlocks l false none none) (regBlock 3 + 1) ≤ k :=
      hk_work st7 hst3_base_le (by simp [st7, st6])
        (by rw [toBlocks_length, if_pos hst7_lib]; simp only [regBlock]; try decide)
    have h124 := run_incReg
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot xData yAssign (opIdx := 124) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) 3 rfl
      (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + c.gates.length * (2 * l + 5)))
      hl1 st7 false none none hst7_bs4 (by omega) (1 + p.numHid) hwh
    let st8 : SymTMState :=
      { st7 with regs := (Function.update st7.regs 3 ((st7.regs 3 + 1) % 2 ^ l)) }
    have hst8_lib : st8.lib = [] := rfl
    have hst8_bs8 : blockStart (st8.toBlocks l false none none) 8 ≤ k :=
      hk_work st8 hst3_base_le (by simp [st8, st7, st6])
        (by rw [toBlocks_length, if_pos hst8_lib]; try decide)
    have hst8_bs3 : blockStart (st8.toBlocks l false none none) (regBlock 2 + 1) ≤ k :=
      le_trans (blockStart_mono (by simp only [regBlock]; try decide)) hst8_bs8
    have h125 := run_branchRegZero
      (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
      (opIdx := 125) (onZero := 126) (onNonZero := 128) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) 2 rfl
      (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + c.gates.length * (2 * l + 5)))
      hl1 st8 false none none hst8_bs3 (by omega) (1 + p.numHid) hwh
    have hr2_8 : st8.regs 2 = rem' := by simp [st8, st7, Function.update, hst6_r2]
    have hr3_8 : st8.regs 3 = r + 1 := by
      have : st7.regs 3 = r := by
        have : st2.regs 3 = r := by simp [st2, hr3_1, hr3]
        rw [← this, ← hr3_3]; rfl
      simp only [st8, Function.update, this]
      exact Nat.mod_eq_of_lt (by omega : r + 1 < 2 ^ l)
    have hr1_8 : st8.regs 1 = i := by
      have : st2.regs 1 = i := by simp [st2, hr1_1, hr1]
      rw [← this, ← hr1_3]; rfl
    have hr5_8 : st8.regs 5 = cktIdx := by
      have : st2.regs 5 = cktIdx := by simp [st2, hr5_1, hr5]
      rw [← this, ← hr5_3]; rfl
    have hf0_8 : st8.flags 0 = st.flags 0 := by
      have : st2.flags 0 = st.flags 0 := by simp [st2, hf0_1]
      rw [← this, ← hf0_3]; rfl
    have hf1_8 : st8.flags 1 = combBit := by simp [st8, st7, st6, st5, Function.update]
    have hf2_8 : st8.flags 2 = isXor := by
      have : st2.flags 2 = isXor := by simp [st2, hf2_1, hf2]
      rw [← this, ← hf2_3]; rfl
    have hdrop_eq : (List.range count).drop r = r :: (List.range count).drop (r + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hr_le]), List.getElem_range]
    have hpre1 := (((hsim_args.trans hseek_ckt).trans hsim_gates).trans h120).trans h121
    have hpre2 := (h122.trans h123).trans h124
    have hpre := hpre1.trans hpre2
    have hiter_bound :
        (args.length + 1) * (30 * (k + 15) ^ 3) + 60 * (k + 15) ^ 2 +
        (c.gates.length + 1) * (70 * (k + 15) ^ 2) +
        (4 * blockStart (st3.toBlocks l false none none) 9 + 6 * st3.lib.length + 75) + 9 +
        (4 * blockStart (st5.toBlocks l false none none) 9 + 4 * st5.lib.length + 50) +
        (4 * blockStart (st6.toBlocks l false none none) (regBlock 2) +
          4 * regBlock 2 + 6 * l + 9) +
        (4 * blockStart (st7.toBlocks l false none none) (regBlock 3) +
          4 * regBlock 3 + 6 * l + 9) +
        (4 * blockStart (st8.toBlocks l false none none) (regBlock 2) +
          4 * regBlock 2 + 6 * l + 10) +
        200 * (k + 15) ^ 2 ≤ 40 * (k + 15) ^ 4 := by
      have hk9_3 := le_trans (blockStart_mono (by decide : 9 ≤ 10)) hst3_bs10
      have hk9_5 := le_trans (blockStart_mono (by decide : 9 ≤ 10))
        (hk_work st5 hst3_base_le hst3_lib_le (by rw [toBlocks_length, if_neg hst4_ne]; try decide))
      have hbs2_6 : blockStart (st6.toBlocks l false none none) (regBlock 2) ≤ k :=
        le_trans (blockStart_mono (by simp only [regBlock]; try decide)) hst6_bs3
      have hbs3_7 : blockStart (st7.toBlocks l false none none) (regBlock 3) ≤ k :=
        le_trans (blockStart_mono (by simp only [regBlock]; try decide)) hst7_bs4
      have hbs2_8 : blockStart (st8.toBlocks l false none none) (regBlock 2) ≤ k :=
        le_trans (blockStart_mono (by simp only [regBlock]; try decide)) hst8_bs3
      rw [show regBlock 2 = 2 by decide] at hbs2_6 hbs2_8 ⊢
      rw [show regBlock 3 = 3 by decide] at hbs3_7 ⊢
      have hargs_k : args.length + 1 ≤ k + 15 := by omega
      have hgates_k : c.gates.length + 1 ≤ k + 15 := by omega
      have hm1 : (args.length + 1) * (30 * (k + 15) ^ 3) ≤ 30 * (k + 15) ^ 4 := by
        have h1 := Nat.mul_le_mul_right (30 * (k + 15) ^ 3) hargs_k
        have h2 : (k + 15) * (30 * (k + 15) ^ 3) = 30 * (k + 15) ^ 4 := by ring
        omega
      have hm2 : (c.gates.length + 1) * (70 * (k + 15) ^ 2) ≤ 70 * (k + 15) ^ 3 := by
        have h1 := Nat.mul_le_mul_right (70 * (k + 15) ^ 2) hgates_k
        have h2 : (k + 15) * (70 * (k + 15) ^ 2) = 70 * (k + 15) ^ 3 := by ring
        omega
      have hlk : l ≤ k := by
        have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
        unfold symDataLen at this; dsimp only [l] at this; omega
      have hlib_k : st3.lib.length ≤ k ∧ st5.lib.length ≤ k := by
        have : st5.lib.length = st3.lib.length := rfl
        omega
      have hpow1 : k + 15 ≤ (k + 15) ^ 2 := sym_w_le_w2 k
      have hpow2 : (k + 15) ^ 2 ≤ (k + 15) ^ 3 := sym_w2_le_w3 k
      have hpow3 : 15 * (k + 15) ^ 3 ≤ (k + 15) ^ 4 := by
        calc 15 * (k + 15) ^ 3 ≤ (k + 15) * (k + 15) ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = (k + 15) ^ 4 := by ring
      have h5_4 : 30 * (k + 15) ^ 4 + 10 * (k + 15) ^ 4 = 40 * (k + 15) ^ 4 := by ring
      -- since `70 * W^3 + 300 * W^2 + 30 * W ≤ 10 * W^4` for `W ≥ 15`:
      have h70 := sym_w3_le_w4 k
      omega
    cases hrem' : rem' with
    | zero =>
      dsimp only at h125
      rw [hr2_8, hrem', Nat.zero_mod, if_pos rfl] at h125
      dsimp only
      rw [hdrop_eq, List.foldl_cons, ← hcomb_eq]
      have hdrop_empty : (List.range count).drop (r + 1) = [] := by
        rw [List.drop_eq_nil_iff, List.length_range]; omega
      rw [hdrop_empty, List.foldl_nil]
      refine ⟨st8, 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + c.gates.length * (2 * l + 5)),
        by omega, hf0_8, hf1_8, hr1_8, by rw [hr2_8, hrem'], by rw [hbase_3, hbase_1],
        rfl, (hpre.trans h125).mono ?_⟩
      change _ ≤ 1 * (40 * (k + 15) ^ 4)
      dsimp only [args, c] at hiter_bound ⊢
      rw [show regBlock 2 = 2 by decide, show regBlock 3 = 3 by decide] at hiter_bound ⊢
      omega
    | succ rem'' =>
      dsimp only at h125
      rw [hr2_8, hrem', Nat.mod_eq_of_lt (by omega : rem'' + 1 < 2 ^ l),
        if_neg (by omega)] at h125
      have hseek_next := run_lblSeekOps xIn hlen yAssign st8 false none none hst8_bs8
        (dh := 1 + (symPosL l p + symLibPos l p.lib cktIdx + 1 + c.gates.length * (2 * l + 5)))
        (wh := 1 + p.numHid) (by omega) hwh hr1_8 (by omega) (fun _ => hi)
      dsimp only at hseek_next
      rw [if_neg (by rw [hr2_8, hrem', Nat.mod_eq_of_lt (by omega)]; omega)] at hseek_next
      obtain ⟨_, hseek_sim⟩ := hseek_next
      let st9 := { { st8 with regs := Function.update st8.regs 6 i } with
        regs := Function.update (Function.update st8.regs 6 i) 6 0 }
      have hih := ih (r := r + 1) (accB := combBit) (by omega) st9
        (by simp [st9, hf1_8]) (by simp [st9, hf2_8])
        (by simp [st9, hr1_8]) (by simp [st9, hr3_8])
        (by simp [st9, hr5_8])
        (by dsimp only [st9, st8, st7, st6, st5, st4, st2]; rw [hbase_3, hbase_1, hbase])
        rfl (by simp [st9, hr2_8, hrem']) (by omega) (by omega)
      obtain ⟨st', dh', hdh', hf0', hf1', hr1', hr2', hbase', hlib', hsim_ih⟩ := hih
      dsimp only
      rw [hdrop_eq, List.foldl_cons, ← hcomb_eq]
      have hfold_eq : List.foldl (fun a r' =>
          let xSub_r : Fin c.numIn → Bool := fun j =>
            let spec := args.getD j.val (0, 0)
            st9.base.getD (spec.1 + r' * spec.2) false
          let bit := c.eval xSub_r (fun _ => false)
          if isXor then Bool.xor a bit else a && bit) combBit ((List.range count).drop (r + 1)) =
          List.foldl (fun a r' =>
          let xSub_r : Fin c.numIn → Bool := fun j =>
            let spec := args.getD j.val (0, 0)
            st.base.getD (spec.1 + r' * spec.2) false
          let bit := c.eval xSub_r (fun _ => false)
          if isXor then Bool.xor a bit else a && bit) combBit
            ((List.range count).drop (r + 1)) := by
        have h9b : st9.base = st.base := by
          dsimp only [st9, st8, st7, st6, st5, st4, st2]; rw [hbase_3, hbase_1]
        rw [h9b]
      rw [← hfold_eq]
      refine ⟨st', dh', hdh', hf0'.trans hf0_8, hf1', hr1', hr2',
        by simp [st9, st8, st7, st6, st5, st4, st2, hbase', hbase_3, hbase_1], hlib',
        (((hpre.trans h125).trans hseek_sim).trans hsim_ih).mono ?_⟩
      clear ih hsim_ih hseek_sim h125 hpre hpre1 hpre2 hfold_eq hdrop_eq
      rw [show regBlock 2 = 2 by decide, show regBlock 3 = 3 by decide] at hiter_bound ⊢
      generalize blockStart (st3.toBlocks l false none none) 9 = b3 at hiter_bound ⊢
      generalize blockStart (st5.toBlocks l false none none) 9 = b5 at hiter_bound ⊢
      generalize blockStart (st6.toBlocks l false none none) 2 = b6 at hiter_bound ⊢
      generalize blockStart (st7.toBlocks l false none none) 3 = b7 at hiter_bound ⊢
      generalize blockStart (st8.toBlocks l false none none) 2 = b8 at hiter_bound ⊢
      generalize st3.lib.length = l3 at hiter_bound ⊢
      generalize st5.lib.length = l5 at hiter_bound ⊢
      dsimp only [args, c] at hiter_bound ⊢
      clear * - hiter_bound hrem'
      subst hrem'
      exact repeatLoop_cost_le _ _ _ _ _ _ _ _ _ _ _ hiter_bound

end Superlinear.CompressionBridge
