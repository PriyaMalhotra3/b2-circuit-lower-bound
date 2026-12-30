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
public import Superlinear.CompressionBridge.CircuitToRAMBundles
public import Superlinear.CompressionBridge.SymEmitMemStmt
public import Superlinear.CompressionBridge.PackingContractionSteps
public import Superlinear.CompressionBridge.SymbolicQkEvaluatorBase
public import Superlinear.CompressionBridge.SymbolicQkEvaluatorTM

/-!
# Circuit-to-RAM Compilation and `Diag` Parity Wiring (`proof.md §§Diag 3–5`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear.ComputationBridge

/-- Master `diagProgWrapper` + `rCollectChoices` + `compileMemStmt w ms` collapse theorem:
collapses the uniform sum over choice bits directly into `1 + ∑ good b, ∏ jobs, qOracle`. -/
theorem sum_runRAMSeq_diagProgWrapper_memStmt_eq
    (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w R A u k N base : ℕ) (Dc : Fin (R * A) → ℕ)
    (rIdx rBound rAddr rVal rOne : Fin 16) (ms : MemStmt)
    (h1 : rIdx ≠ rZeroReg ∧ rIdx ≠ rTmpReg) (h2 : rBound ≠ rZeroReg ∧ rBound ≠ rTmpReg)
    (h3 : rOne ≠ rZeroReg ∧ rOne ≠ rTmpReg) (h4 : rAddr ≠ rZeroReg ∧ rAddr ≠ rTmpReg)
    (h5 : rVal ≠ rZeroReg ∧ rVal ≠ rTmpReg) (hrVal0 : rVal ≠ 0)
    (hd12 : rIdx ≠ rBound) (hd13 : rIdx ≠ rOne) (hd14 : rIdx ≠ rAddr) (hd15 : rIdx ≠ rVal)
    (hd23 : rBound ≠ rOne) (hd24 : rBound ≠ rAddr) (hd25 : rBound ≠ rVal)
    (hd34 : rOne ≠ rAddr) (hd35 : rOne ≠ rVal) (hd45 : rAddr ≠ rVal)
    (hms_lt : ms.AllSlotsLt (2 ^ w))
    (hw : 2 ≤ w) (hR : 0 < R) (hu16 : 0 < u / 16)
    (hN : N < 2 ^ w) (hBase : base + N < 2 ^ w)
    (hsteps : 48 + 42 * N ≤ ramSeqNumSteps R A u)
    (good : (Fin N → Bool) → Prop) [DecidablePred good]
    (jobsOf : (Fin N → Bool) → List (List Bool))
    (hprog : ProgramLoaded R A 0 (fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0)
      (compileRStmt 0 (diagProgWrapper (.seq (rCollectChoices N base rIdx rBound rAddr rVal rOne)
        (.seq (compileMemStmt w ms) rAccept)))))
    (hw_pc : 5 * (diagProgWrapper (.seq (rCollectChoices N base rIdx rBound rAddr rVal rOne)
      (.seq (compileMemStmt w ms) rAccept))).instrCount < 2 ^ w)
    (hGood : ∀ b, good b →
      ∃ wm' om' rem',
        evalMemStmt w R A u (fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0) ms
          (fun a => if h : base ≤ a ∧ a < base + N then
            if b ⟨a - base, by omega⟩ then 1 else 0 else 0)
          (fun _ => 0) (ramSeqNumSteps R A u - (48 + 42 * N)) = some (wm', om', rem') ∧
        6 ≤ rem' ∧
        (∀ jb ∈ jobsOf b, jb.length ≤ k ∧ jb.length < 2 ^ w ∧ 1 + w + jb.length ≤ (u / 16) / 2) ∧
        ((jobsOf b |>.map (fun jb => 1 + w + jb.length)).sum + (u / 16) / 2 <
            R * (u / 16 - (u / 16) / 2) ∨ jobsOf b = []) ∧
        (∀ i : Fin R, ∀ j < u / 16,
          om' (i.val + R * j) = if (packJobs w (u / 16) (jobsOf b)).2.2 i.val j then 1 else 0))
    (hBad : ∀ b, ¬ good b → ∀ (m : SeqMachine) (r : ℕ),
      m.padded = false → m.halted = none → m.regs rZeroReg = 0 →
      m.pc = 10 + 5 * (rCollectChoices N base rIdx rBound rAddr rVal rOne).instrCount →
      m.workMem = (fun a => if h : base ≤ a ∧ a < base + N then
        if b ⟨a - base, by omega⟩ then 1 else 0 else 0) →
      m.outMem = (fun _ => 0) →
      evalRStmt w R A u (fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0)
        (fun _ => false) (compileMemStmt w ms) m r
        (ramSeqNumSteps R A u - (48 + 42 * N)) = none) :
    (∑ ch : Fin (ramSeqNumSteps R A u) → Bool,
      match runRAMSeq w R A u Dc ch with
      | none => 0
      | some outMem =>
        ∏ i : Fin R,
          if checkJobStreamWith qOracle w k
              (fun j => if j < u / 16 then decide (outMem (i.val + R * j) % 2 = 1) else false)
              (u / 16) 0 (u / 16 + 1)
          then (1 : ZMod 2) else 0) =
    1 + ∑ b : Fin N → Bool,
      if good b then
        if (jobsOf b).all (fun jb => qOracle k (padJobToK k jb)) then (1 : ZMod 2) else 0
      else 0 := by
  let col := rCollectChoices N base rIdx rBound rAddr rVal rOne
  let sTail := RStmt.seq (compileMemStmt w ms) rAccept
  let DcNat : ℕ → ℕ := fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0
  have htail_safe : sTail.SafeRegs := ⟨compileMemStmt_safe w ms, rAccept_safe⟩
  have htail_cf : sTail.ChoiceFree :=
    ⟨compileMemStmt_choiceFree w ms, by simp [rAccept, RStmt.ChoiceFree]⟩
  have hsum := sum_runRAMSeq_diagProgWrapper_collectChoices_eq qOracle w R A u k N base Dc rIdx
    rBound rAddr rVal rOne sTail h1 h2 h3 h4 h5 hrVal0 hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34
    hd35 hd45 htail_safe htail_cf hw hN hBase hsteps hu16 hprog hw_pc
  dsimp only at hsum
  refine hsum.trans (congrArg (1 + ·) (Finset.sum_congr rfl fun b _ => ?_))
  let m0 : SeqMachine :=
    { regs := fun reg =>
        if reg = rTmpReg then 0
        else if reg = rIdx then N
        else if reg = rBound then N
        else if reg = rOne then 1
        else if reg = rAddr then base + N
        else if reg = rVal then
          if hN0 : N = 0 then 0 else if b ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero hN0)
            Nat.one_pos⟩ then 1 else 0
        else Function.update (fun _ => 0) 0 1 reg,
      pc := 10 + 5 * col.instrCount,
      padded := false,
      halted := none,
      workMem := fun a =>
        if h : base ≤ a ∧ a < base + N then
          if b ⟨a - base, by omega⟩ then 1 else 0
        else 0,
      outMem := fun _ => 0 }
  have hm0_zero : m0.regs rZeroReg = 0 := by
    have hz_ne1 : rZeroReg ≠ rTmpReg := by decide
    simp [m0, hz_ne1, h1.1.symm, h2.1.symm, h3.1.symm, h4.1.symm, h5.1.symm,
      show rZeroReg ≠ 0 by decide]
  have hm0_wm_w : ∀ a, m0.workMem a < 2 ^ w := fun a => by
    dsimp only [m0]
    split_ifs
    · exact Nat.one_lt_two_pow (by omega)
    · exact Nat.two_pow_pos w
    · exact Nat.two_pow_pos w
  have hm0_pc : m0.pc + 5 * (compileMemStmt w ms).instrCount < 2 ^ w := by
    have hhw := hw_pc
    simp only [diagProgWrapper, rChoice, rAccept, rReject, rSeqList, RStmt.instrCount] at hhw
    change 10 + 5 * (rCollectChoices N base rIdx rBound rAddr rVal rOne).instrCount +
      5 * (compileMemStmt w ms).instrCount < 2 ^ w
    omega
  by_cases hgb : good b
  · rw [if_pos hgb]
    obtain ⟨wm', om', rem', hevM, hrem6, hjb, htot, hom⟩ := hGood b hgb
    obtain ⟨m1, r1, rem1, hevR, hp1, hh1, hz1, _, _, hom1, hrem1, _, _⟩ :=
      evalRStmt_compileMemStmt w R A u DcNat hw (ramSeqNumSteps R A u - (48 + 42 * N)) ms
        m0 (R * A + 48 + 42 * N) wm' om' rem' hms_lt hm0_wm_w rfl rfl hm0_zero hm0_pc hevM
    have hevAcc : evalRStmt w R A u DcNat (fun _ => false) rAccept m1 r1 rem1 =
        some (.halted m1.outMem) := by
      rw [evalRStmt_rAccept w R A u DcNat (fun _ => false) m1 r1 rem1 hp1 hh1 (by omega)]
      simp
    have hevTail : evalRStmt w R A u DcNat (fun _ => false) sTail m0
        (R * A + 48 + 42 * N) (ramSeqNumSteps R A u - (48 + 42 * N)) =
        some (.halted m1.outMem) := by
      dsimp only [sTail]; rw [evalRStmt_seq, hevR]; exact hevAcc
    rw [show evalRStmt w R A u (fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0)
        (fun _ => false) sTail
        { regs := fun reg =>
            if reg = rTmpReg then 0
            else if reg = rIdx then N
            else if reg = rBound then N
            else if reg = rOne then 1
            else if reg = rAddr then base + N
            else if reg = rVal then
              if hN0 : N = 0 then 0 else if b ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero hN0)
                Nat.one_pos⟩ then 1 else 0
            else Function.update (fun _ => 0) 0 1 reg,
          pc := 10 + 5 * col.instrCount,
          padded := false,
          halted := none,
          workMem := fun a =>
            if h : base ≤ a ∧ a < base + N then
              if b ⟨a - base, by omega⟩ then 1 else 0
            else 0,
          outMem := fun _ => 0 }
        (R * A + 48 + 42 * N) (ramSeqNumSteps R A u - (48 + 42 * N)) =
        some (.halted m1.outMem) from hevTail]
    dsimp only
    have hprod_eq :
        (∏ i : Fin R,
          if checkJobStreamWith qOracle w k
              (fun j => if j < u / 16 then decide (m1.outMem (i.val + R * j) % 2 = 1) else false)
              (u / 16) 0 (u / 16 + 1)
          then (1 : ZMod 2) else 0) =
        if (List.finRange R).all (fun i =>
            checkJobStreamWith qOracle w k
              (fun j => if j < u / 16 then decide (m1.outMem (i.val + R * j) % 2 = 1) else false)
              (u / 16) 0 (u / 16 + 1)) then (1 : ZMod 2) else 0 := by
      by_cases hAll : ∀ i ∈ List.finRange R,
          checkJobStreamWith qOracle w k
            (fun j => if j < u / 16 then decide (m1.outMem (i.val + R * j) % 2 = 1) else false)
            (u / 16) 0 (u / 16 + 1) = true
      · have hall_t : (List.finRange R).all (fun i =>
            checkJobStreamWith qOracle w k
              (fun j =>
                if j < u / 16 then decide (m1.outMem (i.val + R * j) % 2 = 1) else false)
              (u / 16) 0 (u / 16 + 1)) = true := List.all_eq_true.mpr hAll
        rw [if_pos hall_t]
        exact Finset.prod_eq_one fun i _ => by rw [hAll i (List.mem_finRange i)]; rfl
      · have hall_f : (List.finRange R).all (fun i =>
            checkJobStreamWith qOracle w k
              (fun j =>
                if j < u / 16 then decide (m1.outMem (i.val + R * j) % 2 = 1) else false)
              (u / 16) 0 (u / 16 + 1)) = false := by
          rw [Bool.eq_false_iff]; intro h; exact hAll (List.all_eq_true.mp h)
        rw [if_neg (by rw [hall_f]; decide)]
        push Not at hAll
        rcases hAll with ⟨i0, _, hi0⟩
        have hi0_f : checkJobStreamWith qOracle w k
            (fun j => if j < u / 16 then decide (m1.outMem (i0.val + R * j) % 2 = 1) else false)
            (u / 16) 0 (u / 16 + 1) = false := Bool.eq_false_iff.mpr hi0
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (by rw [hi0_f]; rfl)
    rw [hprod_eq]
    have hfun_eq : ∀ i : Fin R,
        (fun j => if j < u / 16 then decide (m1.outMem (i.val + R * j) % 2 = 1) else false) =
        (fun j => if j < u / 16 then (packJobs w (u / 16) (jobsOf b)).2.2 i.val j else false) := by
      intro i; funext j; split_ifs with hj
      · rw [hom1, hom i j hj]
        cases hpk : (packJobs w (u / 16) (jobsOf b)).2.2 i.val j <;> simp
      · rfl
    simp_rw [hfun_eq]
    rw [all_checkJobStreamWith_packJobs qOracle w k (u / 16) R hR hu16 (jobsOf b) hjb htot]
  · rw [if_neg hgb]
    have hevR := hBad b hgb m0 (R * A + 48 + 42 * N) rfl rfl hm0_zero rfl rfl rfl
    have hevTail : evalRStmt w R A u DcNat (fun _ => false) sTail m0
        (R * A + 48 + 42 * N) (ramSeqNumSteps R A u - (48 + 42 * N)) = none := by
      dsimp only [sTail]; rw [evalRStmt_seq, hevR]
    rw [show evalRStmt w R A u (fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0)
        (fun _ => false) sTail
        { regs := fun reg =>
            if reg = rTmpReg then 0
            else if reg = rIdx then N
            else if reg = rBound then N
            else if reg = rOne then 1
            else if reg = rAddr then base + N
            else if reg = rVal then
              if hN0 : N = 0 then 0 else if b ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero hN0)
                Nat.one_pos⟩ then 1 else 0
            else Function.update (fun _ => 0) 0 1 reg,
          pc := 10 + 5 * col.instrCount,
          padded := false,
          halted := none,
          workMem := fun a =>
            if h : base ≤ a ∧ a < base + N then
              if b ⟨a - base, by omega⟩ then 1 else 0
            else 0,
          outMem := fun _ => 0 }
        (R * A + 48 + 42 * N) (ramSeqNumSteps R A u - (48 + 42 * N)) = none from hevTail]

lemma evalRStmt_compileMemStmt_seq_reject (w R A u : ℕ) (Dc : ℕ → ℕ) (hw : 2 ≤ w)
    (p q : MemStmt) (hp_lt : p.AllSlotsLt (2 ^ w))
    (m : SeqMachine) (r rem : ℕ) (wm1 om1 : ℕ → ℕ) (rem1 : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w)
    (hp : m.padded = false) (hh : m.halted = none) (hz : m.regs rZeroReg = 0)
    (hpc : m.pc + 5 * (compileMemStmt w (.seq p q)).instrCount < 2 ^ w)
    (hevP : evalMemStmt w R A u Dc p m.workMem m.outMem rem = some (wm1, om1, rem1))
    (hQ : ∀ (m1 : SeqMachine) (r1 rem1' : ℕ), rem1 ≤ rem1' →
      m1.padded = false → m1.halted = none → m1.regs rZeroReg = 0 →
      m1.pc = m.pc + 5 * (compileMemStmt w p).instrCount →
      m1.workMem = wm1 → m1.outMem = om1 →
      evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w q) m1 r1 rem1' = none) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (.seq p q)) m r rem = none := by
  have hpcP : m.pc + 5 * (compileMemStmt w p).instrCount < 2 ^ w := by
    simp only [compileMemStmt, RStmt.instrCount] at hpc; omega
  obtain ⟨m1, r1, rem1', hevR, hp1, hh1, hz1, hpc1, hwm1, hom1, hrem1_le, _, _⟩ :=
    evalRStmt_compileMemStmt w R A u Dc hw rem p m r wm1 om1 rem1 hp_lt hwm hp hh hz hpcP hevP
  simp only [compileMemStmt, evalRStmt_seq, hevR,
    hQ m1 r1 rem1' hrem1_le hp1 hh1 hz1 hpc1 hwm1 hom1]

private lemma evalMemBinOp_add_eq {w a b : ℕ} (hab : a + b < 2 ^ w) :
    evalMemBinOp w .add a b = some (a + b) := by
  simp [evalMemBinOp, ramWordMask, Nat.mod_eq_of_lt hab]

private lemma evalMemStmt_seq_of_eq {w R A u : ℕ} {Dc : ℕ → ℕ} {s₁ s₂ : MemStmt}
    {wm om : ℕ → ℕ} {rem : ℕ} {wm1 om1 : ℕ → ℕ} {rem1 : ℕ}
    (h1 : evalMemStmt w R A u Dc s₁ wm om rem = some (wm1, om1, rem1)) (hle : rem1 ≤ rem) :
    evalMemStmt w R A u Dc (.seq s₁ s₂) wm om rem = evalMemStmt w R A u Dc s₂ wm1 om1 rem1 := by
  rw [evalMemStmt, h1]
  dsimp only
  exact dif_pos hle

/-- Assert `wm a = wm b` using scratch slot `tmp`. -/
def mAssertEq (a b tmp : ℕ) : MemStmt :=
  mSeqList [.binOp .bxor tmp a b, .ifZero tmp (.setConst tmp 1) (.setConst tmp 0), .assertNZ tmp]

lemma evalMemStmt_mAssertEq {w R A u : ℕ} {Dc : ℕ → ℕ} {a b tmp : ℕ}
    (hw : 2 ≤ w)
    {wm om : ℕ → ℕ} {rem : ℕ} (hrem : 110 ≤ rem)
    (hwm : ∀ k, wm k < 2 ^ w) :
    (wm a = wm b →
      ∃ wm', evalMemStmt w R A u Dc (mAssertEq a b tmp) wm om rem = some (wm', om, rem - 102) ∧
        (∀ k, k ≠ tmp → wm' k = wm k)) ∧
    (wm a ≠ wm b →
      ∀ (m : SeqMachine) (r : ℕ),
        m.workMem = wm → m.outMem = om → m.padded = false → m.halted = none →
        m.regs rZeroReg = 0 →
        m.pc + 5 * (compileMemStmt w (mAssertEq a b tmp)).instrCount < 2 ^ w →
        a < 2 ^ w → b < 2 ^ w → tmp < 2 ^ w →
        evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (mAssertEq a b tmp)) m r rem =
          none) := by
  have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  constructor
  · intro heq
    refine ⟨Function.update wm tmp 1, ?_, fun k hk => Function.update_of_ne hk 1 wm⟩
    have hev1 : evalMemStmt w R A u Dc (.binOp .bxor tmp a b) wm om rem =
        some (Function.update wm tmp 0, om, rem - 42) := by
      simp [evalMemStmt, show ¬ rem < 42 by omega, evalMemBinOp, heq]
    have hev2 : evalMemStmt w R A u Dc
        (.ifZero tmp (.setConst tmp 1) (.setConst tmp 0))
        (Function.update wm tmp 0) om (rem - 42) =
        some (Function.update wm tmp 1, om, rem - 42 - 18 - 18) := by
      simp [evalMemStmt, show ¬ rem - 42 < 24 by omega, show ¬ rem - 42 - 18 < 18 by omega,
        ramWordMask, Nat.mod_eq_of_lt h1_lt, Function.update_idem]
    have hev3 : evalMemStmt w R A u Dc (.assertNZ tmp)
        (Function.update wm tmp 1) om (rem - 42 - 18 - 18) =
        some (Function.update wm tmp 1, om, rem - 102) := by
      simp only [evalMemStmt, Function.update_self,
        if_neg (show ¬ (rem - 42 - 18 - 18 < 24 ∨ (1 : ℕ) = 0) by omega)]
      exact congrArg (fun r => some (Function.update wm tmp 1, om, r)) (by omega)
    have hseq : mAssertEq a b tmp =
        .seq (.binOp .bxor tmp a b)
          (.seq (.ifZero tmp (.setConst tmp 1) (.setConst tmp 0)) (.assertNZ tmp)) := rfl
    rw [hseq, evalMemStmt_seq_of_eq hev1 (by omega), evalMemStmt_seq_of_eq hev2 (by omega), hev3]
  · intro hne m r hm_wm hm_om hp hh hz hpc ha hb htmp
    have hmod : ramWordMask w (wm a ^^^ wm b) = wm a ^^^ wm b := by
      simp [ramWordMask, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (hwm a) (hwm b))]
    have hxor_ne : ramWordMask w (wm a ^^^ wm b) ≠ 0 := by
      rw [hmod]
      intro h0
      apply hne
      exact Nat.eq_of_testBit_eq fun i => by
        have hi := congrArg (fun n => n.testBit i) h0
        have h0t : Nat.testBit 0 i = false := by simp
        rw [Nat.testBit_xor, h0t] at hi
        cases ha' : (wm a).testBit i <;> cases hb' : (wm b).testBit i <;> simp_all
    have hev1 : evalMemStmt w R A u Dc (.binOp .bxor tmp a b) m.workMem m.outMem rem =
        some (Function.update wm tmp (ramWordMask w (wm a ^^^ wm b)), om, rem - 42) := by
      rw [hm_wm, hm_om]
      simp [evalMemStmt, show ¬ rem < 42 by omega, evalMemBinOp, hmod]
    have hpc1 : m.pc + 5 * (compileMemStmt w (.binOp .bxor tmp a b)).instrCount < 2 ^ w := by
      simp only [mAssertEq, mSeqList, compileMemStmt, RStmt.instrCount] at hpc ⊢; omega
    obtain ⟨m1, r1, rem1, hevR1, hp1, hh1, hz1, hpc1', hwm1, hom1, hrem1, _, _⟩ :=
      evalRStmt_compileMemStmt w R A u Dc hw rem (.binOp .bxor tmp a b) m r
        (Function.update wm tmp (ramWordMask w (wm a ^^^ wm b))) om (rem - 42)
        ⟨htmp, ha, hb⟩ (hm_wm ▸ hwm) hp hh hz hpc1 hev1
    set wm1 := Function.update wm tmp (ramWordMask w (wm a ^^^ wm b))
    have hwm1_t : wm1 tmp ≠ 0 := by simpa [wm1] using hxor_ne
    have hev2 : evalMemStmt w R A u Dc
        (.ifZero tmp (.setConst tmp 1) (.setConst tmp 0)) wm1 om rem1 =
        some (Function.update wm1 tmp 0, om, rem1 - 24 - 18) := by
      simp [evalMemStmt, show ¬ rem1 < 24 by omega, show ¬ rem1 - 24 < 18 by omega,
        hwm1_t, ramWordMask, Nat.zero_mod]
    have hwm1_bd : ∀ k, m1.workMem k < 2 ^ w := fun k => by
      rw [hwm1]; dsimp only [wm1]
      by_cases hk : k = tmp
      · subst hk; simp [ramWordMask, Nat.mod_lt _ (Nat.two_pow_pos w)]
      · rw [Function.update_of_ne hk]; exact hwm k
    have hpc2 : m1.pc + 5 * (compileMemStmt w
        (.seq (.ifZero tmp (.setConst tmp 1) (.setConst tmp 0)) (.assertNZ tmp))).instrCount <
        2 ^ w := by
      rw [hpc1']
      simp only [mAssertEq, mSeqList, compileMemStmt, RStmt.instrCount] at hpc ⊢; omega
    have hev2_r := evalRStmt_compileMemStmt_seq_reject w R A u Dc hw
      (.ifZero tmp (.setConst tmp 1) (.setConst tmp 0)) (.assertNZ tmp)
      ⟨htmp, htmp, htmp⟩ m1 r1 rem1 (Function.update wm1 tmp 0) om (rem1 - 24 - 18)
      hwm1_bd hp1 hh1 hz1 hpc2 (by rw [hwm1, hom1]; exact hev2) ?_
    · dsimp only [mAssertEq, mSeqList]
      rw [compileMemStmt, evalRStmt_seq, hevR1]
      exact hev2_r
    · intro m2 r2 rem2 hrem2 hp2 hh2 hz2 hpc2' hwm2 _
      exact evalRStmt_compileMemStmt_assertNZ_zero w R A u Dc tmp htmp m2 r2 rem2
        hp2 hh2 hz2 (by rw [hwm2]; simp) (by omega)
        (by rw [hpc2']
            simp only [compileMemStmt, RStmt.instrCount] at hpc2 ⊢
            omega)

/-- Read `wm lenSlot` big-endian bit words from `wm[wm srcStart ..]` into `wm dst`. -/
def mReadBitsBE (dst srcStart lenSlot sConst1 sIdx sRec sBit : ℕ) : MemStmt :=
  mSeqList
    [ .setConst dst 0,
      .setConst sIdx 0,
      .whileLt sIdx lenSlot
        (mSeqList
          [ .binOp .shl dst dst sConst1,
            .binOp .add sRec srcStart sIdx,
            .loadInd sBit sRec,
            .binOp .add dst dst sBit,
            .binOp .add sIdx sIdx sConst1 ]) ]

lemma evalMemStmt_mReadBitsBE {w R A u : ℕ} {Dc : ℕ → ℕ}
    (dst srcStart lenSlot sConst1 sIdx sRec sBit : ℕ)
    (hDisj : [dst, srcStart, lenSlot, sConst1, sIdx, sRec, sBit].Nodup)
    (hw : 2 ≤ w) (wm om : ℕ → ℕ) (src0 len : ℕ) (bs : Fin len → Bool)
    (hlen_w : len < w) (hsrc_w : src0 + len < 2 ^ w)
    (hS_src : wm srcStart = src0) (hS_len : wm lenSlot = len) (hS_1 : wm sConst1 = 1)
    (hbits_disj : ∀ k < len, src0 + k ∉ [dst, srcStart, lenSlot, sConst1, sIdx, sRec, sBit])
    (hbits_mem : ∀ k (hk : k < len), wm (src0 + k) = if bs ⟨k, hk⟩ then 1 else 0)
    (rem : ℕ) (hrem : 90 + 270 * len ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mReadBitsBE dst srcStart lenSlot sConst1 sIdx sRec sBit) wm om rem =
        some (wm', om, rem') ∧
      rem - (90 + 270 * len) ≤ rem' ∧
      wm' dst = (List.finRange len).foldl
        (fun acc i => 2 * acc + if bs i then 1 else 0) 0 ∧
      (∀ a, a ∉ [dst, sIdx, sRec, sBit] → wm' a = wm a) := by
  have hInj : Function.Injective ([dst, srcStart, lenSlot, sConst1, sIdx, sRec, sBit].get) :=
    List.nodup_iff_injective_get.mp hDisj
  have hne_s : ∀ i j : Fin 7, i ≠ j →
      ([dst, srcStart, lenSlot, sConst1, sIdx, sRec, sBit].get i) ≠
      ([dst, srcStart, lenSlot, sConst1, sIdx, sRec, sBit].get j) := fun i j hij => hInj.ne hij
  have hne_0_5 : dst ≠ sRec := hne_s ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_0_6 : dst ≠ sBit := hne_s ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_1_0 : srcStart ≠ dst := hne_s ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_1_4 : srcStart ≠ sIdx := hne_s ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_1_5 : srcStart ≠ sRec := hne_s ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_1_6 : srcStart ≠ sBit := hne_s ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_2_0 : lenSlot ≠ dst := hne_s ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_2_4 : lenSlot ≠ sIdx := hne_s ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_2_5 : lenSlot ≠ sRec := hne_s ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_2_6 : lenSlot ≠ sBit := hne_s ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_3_0 : sConst1 ≠ dst := hne_s ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_3_4 : sConst1 ≠ sIdx := hne_s ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hne_3_5 : sConst1 ≠ sRec := hne_s ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_3_6 : sConst1 ≠ sBit := hne_s ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hne_4_0 : sIdx ≠ dst := hne_s ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hne_4_5 : sIdx ≠ sRec := hne_s ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hne_4_6 : sIdx ≠ sBit := hne_s ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide)
  have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hLoop : ∀ (nRem i0 acc : ℕ) (wmL : ℕ → ℕ) (remL : ℕ),
      i0 ≤ len → nRem = len - i0 → acc < 2 ^ i0 →
      wmL sIdx = i0 → wmL dst = acc →
      wmL srcStart = src0 → wmL lenSlot = len → wmL sConst1 = 1 →
      (∀ k (hk : k < len), wmL (src0 + k) = if bs ⟨k, hk⟩ then 1 else 0) →
      36 + 270 * nRem ≤ remL →
      ∃ wmL' remL',
        evalMemStmt w R A u Dc
          (.whileLt sIdx lenSlot
            (mSeqList
              [ .binOp .shl dst dst sConst1,
                .binOp .add sRec srcStart sIdx,
                .loadInd sBit sRec,
                .binOp .add dst dst sBit,
                .binOp .add sIdx sIdx sConst1 ]))
          wmL om remL = some (wmL', om, remL') ∧
        remL - (36 + 270 * nRem) ≤ remL' ∧
        wmL' dst = ((List.finRange len).drop i0).foldl
          (fun a i => 2 * a + if bs i then 1 else 0) acc ∧
        (∀ a, a ∉ [dst, sIdx, sRec, sBit] → wmL' a = wmL a) := by
    intro nRem
    induction nRem with
    | zero =>
      intro i0 acc wmL remL hi0 hn _ wmi wmd _ wml _ _ hrl
      have hin : i0 = len := by omega
      rw [evalMemStmt, dif_neg (by omega), if_neg (by rw [wmi, wml, hin]; omega)]
      have hdrop : (List.finRange len).drop i0 = [] :=
        List.drop_of_length_le (by simp [hin])
      refine ⟨wmL, remL - 36, rfl, by omega, ?_, fun _ _ => rfl⟩
      rw [hdrop]; simp [wmd]
    | succ d ih =>
      intro i0 acc wmL remL hi0 hn hacc wmi wmd wms wml wm1 hmemL hrl
      have hin : i0 < len := by omega
      have h2i_lt : 2 ^ (i0 + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
      have h2acc_lt : 2 * acc + (if bs ⟨i0, hin⟩ then 1 else 0) < 2 ^ (i0 + 1) := by
        rw [Nat.pow_succ]; split_ifs <;> omega
      have hev1 : evalMemStmt w R A u Dc (.binOp .shl dst dst sConst1) wmL om (remL - 36) =
          some (Function.update wmL dst (2 * acc), om, remL - 36 - 42) := by
        simp only [evalMemStmt, if_neg (show ¬ remL - 36 < 42 by omega), wmd, wm1,
          evalMemBinOp, if_pos (by omega : 1 < w), ramWordMask, Nat.shiftLeft_eq, pow_one,
          Nat.mul_comm acc 2, Nat.mod_eq_of_lt (by omega : 2 * acc < 2 ^ w)]
      set wm1' := Function.update wmL dst (2 * acc)
      have hev2 : evalMemStmt w R A u Dc (.binOp .add sRec srcStart sIdx) wm1' om
          (remL - 36 - 42) =
          some (Function.update wm1' sRec (src0 + i0), om, remL - 36 - 42 - 42) := by
        have h1s : wm1' srcStart = src0 := by
          dsimp only [wm1']; rw [Function.update_of_ne hne_1_0, wms]
        have h1i : wm1' sIdx = i0 := by
          dsimp only [wm1']; rw [Function.update_of_ne hne_4_0, wmi]
        simp only [evalMemStmt, if_neg (show ¬ remL - 36 - 42 < 42 by omega), h1s, h1i,
          evalMemBinOp_add_eq (by omega : src0 + i0 < 2 ^ w)]
      set wm2 := Function.update wm1' sRec (src0 + i0)
      have h2_b : wm2 (src0 + i0) = if bs ⟨i0, hin⟩ then 1 else 0 := by
        have hne1 : src0 + i0 ≠ sRec := fun h => hbits_disj i0 hin (by simp [h])
        have hne2 : src0 + i0 ≠ dst := fun h => hbits_disj i0 hin (by simp [h])
        dsimp only [wm2, wm1']
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2, hmemL i0 hin]
      have hev3 : evalMemStmt w R A u Dc (.loadInd sBit sRec) wm2 om (remL - 36 - 42 - 42) =
          some (Function.update wm2 sBit (if bs ⟨i0, hin⟩ then 1 else 0), om,
            remL - 36 - 42 - 42 - 30) := by
        simp only [evalMemStmt, if_neg (show ¬ remL - 36 - 42 - 42 < 30 by omega),
          show wm2 sRec = src0 + i0 by simp [wm2], h2_b]
      set wm3 := Function.update wm2 sBit (if bs ⟨i0, hin⟩ then 1 else 0)
      have h3_d : wm3 dst = 2 * acc := by
        dsimp only [wm3, wm2]
        rw [Function.update_of_ne hne_0_6, Function.update_of_ne hne_0_5]; simp [wm1']
      have hev4 : evalMemStmt w R A u Dc (.binOp .add dst dst sBit) wm3 om
          (remL - 36 - 42 - 42 - 30) =
          some (Function.update wm3 dst (2 * acc + if bs ⟨i0, hin⟩ then 1 else 0), om,
            remL - 36 - 42 - 42 - 30 - 42) := by
        simp only [evalMemStmt, if_neg (show ¬ remL - 36 - 42 - 42 - 30 < 42 by omega), h3_d,
          show wm3 sBit = if bs ⟨i0, hin⟩ then 1 else 0 by simp [wm3],
          evalMemBinOp_add_eq (by omega : 2 * acc + (if bs ⟨i0, hin⟩ then 1 else 0) < 2 ^ w)]
      set wm4 := Function.update wm3 dst (2 * acc + if bs ⟨i0, hin⟩ then 1 else 0)
      have h4_i : wm4 sIdx = i0 := by
        dsimp only [wm4, wm3, wm2, wm1']
        rw [Function.update_of_ne hne_4_0, Function.update_of_ne hne_4_6,
          Function.update_of_ne hne_4_5, Function.update_of_ne hne_4_0, wmi]
      have h4_1 : wm4 sConst1 = 1 := by
        dsimp only [wm4, wm3, wm2, wm1']
        rw [Function.update_of_ne hne_3_0, Function.update_of_ne hne_3_6,
          Function.update_of_ne hne_3_5, Function.update_of_ne hne_3_0, wm1]
      have hev5 : evalMemStmt w R A u Dc (.binOp .add sIdx sIdx sConst1) wm4 om
          (remL - 36 - 42 - 42 - 30 - 42) =
          some (Function.update wm4 sIdx (i0 + 1), om,
            remL - 36 - 42 - 42 - 30 - 42 - 42) := by
        simp only [evalMemStmt, if_neg (show ¬ remL - 36 - 42 - 42 - 30 - 42 < 42 by omega),
          h4_i, h4_1, evalMemBinOp_add_eq (by omega : i0 + 1 < 2 ^ w)]
      set wm5 := Function.update wm4 sIdx (i0 + 1)
      have hbody : evalMemStmt w R A u Dc
          (mSeqList
            [ .binOp .shl dst dst sConst1,
              .binOp .add sRec srcStart sIdx,
              .loadInd sBit sRec,
              .binOp .add dst dst sBit,
              .binOp .add sIdx sIdx sConst1 ])
          wmL om (remL - 36) =
          some (wm5, om, remL - 36 - 42 - 42 - 30 - 42 - 42) := by
        dsimp only [mSeqList]
        rw [evalMemStmt_seq_of_eq hev1 (by omega), evalMemStmt_seq_of_eq hev2 (by omega),
          evalMemStmt_seq_of_eq hev3 (by omega), evalMemStmt_seq_of_eq hev4 (by omega), hev5]
      rw [evalMemStmt, dif_neg (by omega), if_pos (by rw [wmi, wml]; exact hin)]
      rw [hbody]
      dsimp only
      rw [dif_neg (by omega)]
      have h5_pres : ∀ a, a ∉ [dst, sIdx, sRec, sBit] → wm5 a = wmL a := fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
        simp [wm5, wm4, wm3, wm2, wm1', Function.update_of_ne ha.2.1, Function.update_of_ne ha.1,
          Function.update_of_ne ha.2.2.2, Function.update_of_ne ha.2.2.1]
      obtain ⟨wmL', remL', hevRec, hremRec, hdstRec, hothRec⟩ :=
        ih (i0 + 1) (2 * acc + if bs ⟨i0, hin⟩ then 1 else 0) wm5
          (remL - 36 - 42 - 42 - 30 - 42 - 42 - 30) (by omega) (by omega) h2acc_lt
          (by simp [wm5])
          (by dsimp only [wm5]; rw [Function.update_of_ne hne_4_0.symm]; simp [wm4])
          (by rw [h5_pres _ (by simp [hne_1_0, hne_1_4, hne_1_5, hne_1_6]), wms])
          (by rw [h5_pres _ (by simp [hne_2_0, hne_2_4, hne_2_5, hne_2_6]), wml])
          (by rw [h5_pres _ (by simp [hne_3_0, hne_3_4, hne_3_5, hne_3_6]), wm1])
          (fun k hk => by
            rw [h5_pres _ (fun h => hbits_disj k hk (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
              rcases h with h | h | h | h <;> simp [h])), hmemL k hk])
          (by omega)
      refine ⟨wmL', remL', hevRec, by omega, ?_, fun a ha => ?_⟩
      · have hdrop_eq : (List.finRange len).drop i0 =
            ⟨i0, hin⟩ :: (List.finRange len).drop (i0 + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [hin])]; simp
        rw [hdrop_eq, List.foldl_cons, hdstRec]
      · rw [hothRec a ha, h5_pres a ha]
  have hev_d : evalMemStmt w R A u Dc (.setConst dst 0) wm om rem =
      some (Function.update wm dst 0, om, rem - 18) := by
    simp [evalMemStmt, show ¬ rem < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm0 := Function.update wm dst 0
  have hev_i : evalMemStmt w R A u Dc (.setConst sIdx 0) wm0 om (rem - 18) =
      some (Function.update wm0 sIdx 0, om, rem - 18 - 18) := by
    simp [evalMemStmt, show ¬ rem - 18 < 18 by omega, ramWordMask, Nat.zero_mod]
  set wm1 := Function.update wm0 sIdx 0
  have h1_pres : ∀ a, a ≠ dst → a ≠ sIdx → wm1 a = wm a := fun a h1 h2 => by
    simp [wm1, wm0, Function.update_of_ne h2, Function.update_of_ne h1]
  obtain ⟨wm', rem', hevL, hremL, hdstL, hothL⟩ :=
    hLoop len 0 0 wm1 (rem - 18 - 18) (Nat.zero_le _) (Nat.sub_zero len).symm (by decide)
      (by simp [wm1]) (by dsimp only [wm1]; rw [Function.update_of_ne hne_4_0.symm]; simp [wm0])
      (by rw [h1_pres _ hne_1_0 hne_1_4, hS_src])
      (by rw [h1_pres _ hne_2_0 hne_2_4, hS_len])
      (by rw [h1_pres _ hne_3_0 hne_3_4, hS_1])
      (fun k hk => by
        rw [h1_pres _ (fun h => hbits_disj k hk (by simp [h]))
          (fun h => hbits_disj k hk (by simp [h])), hbits_mem k hk])
      (by omega)
  refine ⟨wm', rem', ?_, by omega, by simpa using hdstL, fun a ha => ?_⟩
  · change evalMemStmt w R A u Dc
        (.seq (.setConst dst 0) (.seq (.setConst sIdx 0)
          (.whileLt sIdx lenSlot
            (mSeqList
              [ .binOp .shl dst dst sConst1,
                .binOp .add sRec srcStart sIdx,
                .loadInd sBit sRec,
                .binOp .add dst dst sBit,
                .binOp .add sIdx sIdx sConst1 ]))))
        wm om rem = some (wm', om, rem')
    rw [evalMemStmt_seq_of_eq hev_d (by omega), evalMemStmt_seq_of_eq hev_i (by omega), hevL]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    rw [hothL a (by simp [ha]), h1_pres a ha.1 ha.2.1]

/-- Assert `wm a ≤ wm b` using scratch slot `tmp`. -/
def mAssertLe (a b tmp : ℕ) : MemStmt :=
  mSeqList [.binOp .ult tmp b a, .ifZero tmp (.setConst tmp 1) (.setConst tmp 0), .assertNZ tmp]

lemma evalMemStmt_mAssertLe {w R A u : ℕ} {Dc : ℕ → ℕ} {a b tmp : ℕ}
    (hw : 2 ≤ w) {wm om : ℕ → ℕ} {rem : ℕ} (hrem : 110 ≤ rem)
    (hwm : ∀ k, wm k < 2 ^ w) :
    (wm a ≤ wm b →
      ∃ wm', evalMemStmt w R A u Dc (mAssertLe a b tmp) wm om rem = some (wm', om, rem - 102) ∧
        (∀ k, k ≠ tmp → wm' k = wm k)) ∧
    (¬ wm a ≤ wm b →
      ∀ (m : SeqMachine) (r : ℕ),
        m.workMem = wm → m.outMem = om → m.padded = false → m.halted = none →
        m.regs rZeroReg = 0 →
        m.pc + 5 * (compileMemStmt w (mAssertLe a b tmp)).instrCount < 2 ^ w →
        a < 2 ^ w → b < 2 ^ w → tmp < 2 ^ w →
        evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (mAssertLe a b tmp)) m r rem =
          none) := by
  have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  constructor
  · intro hle
    refine ⟨Function.update wm tmp 1, ?_, fun k hk => Function.update_of_ne hk 1 wm⟩
    have hev1 : evalMemStmt w R A u Dc (.binOp .ult tmp b a) wm om rem =
        some (Function.update wm tmp 0, om, rem - 42) := by
      simp [evalMemStmt, show ¬ rem < 42 by omega, evalMemBinOp, show ¬ wm b < wm a by omega]
    have hev2 : evalMemStmt w R A u Dc
        (.ifZero tmp (.setConst tmp 1) (.setConst tmp 0))
        (Function.update wm tmp 0) om (rem - 42) =
        some (Function.update wm tmp 1, om, rem - 42 - 18 - 18) := by
      simp [evalMemStmt, show ¬ rem - 42 < 24 by omega, show ¬ rem - 42 - 18 < 18 by omega,
        ramWordMask, Nat.mod_eq_of_lt h1_lt, Function.update_idem]
    have hev3 : evalMemStmt w R A u Dc (.assertNZ tmp)
        (Function.update wm tmp 1) om (rem - 42 - 18 - 18) =
        some (Function.update wm tmp 1, om, rem - 102) := by
      simp only [evalMemStmt, Function.update_self,
        if_neg (show ¬ (rem - 42 - 18 - 18 < 24 ∨ (1 : ℕ) = 0) by omega)]
      exact congrArg (fun r => some (Function.update wm tmp 1, om, r)) (by omega)
    have hseq : mAssertLe a b tmp =
        .seq (.binOp .ult tmp b a)
          (.seq (.ifZero tmp (.setConst tmp 1) (.setConst tmp 0)) (.assertNZ tmp)) := rfl
    rw [hseq, evalMemStmt_seq_of_eq hev1 (by omega), evalMemStmt_seq_of_eq hev2 (by omega), hev3]
  · intro hnle m r hm_wm hm_om hp hh hz hpc ha hb htmp
    have hlt : wm b < wm a := by omega
    have hev1 : evalMemStmt w R A u Dc (.binOp .ult tmp b a) m.workMem m.outMem rem =
        some (Function.update wm tmp 1, om, rem - 42) := by
      rw [hm_wm, hm_om]
      simp [evalMemStmt, show ¬ rem < 42 by omega, evalMemBinOp, hlt]
    have hpc1 : m.pc + 5 * (compileMemStmt w (.binOp .ult tmp b a)).instrCount < 2 ^ w := by
      simp only [mAssertLe, mSeqList, compileMemStmt, RStmt.instrCount] at hpc ⊢; omega
    obtain ⟨m1, r1, rem1, hevR1, hp1, hh1, hz1, hpc1', hwm1, hom1, hrem1, _, _⟩ :=
      evalRStmt_compileMemStmt w R A u Dc hw rem (.binOp .ult tmp b a) m r
        (Function.update wm tmp 1) om (rem - 42)
        ⟨htmp, hb, ha⟩ (hm_wm ▸ hwm) hp hh hz hpc1 hev1
    set wm1 := Function.update wm tmp 1
    have hev2 : evalMemStmt w R A u Dc
        (.ifZero tmp (.setConst tmp 1) (.setConst tmp 0)) wm1 om rem1 =
        some (Function.update wm1 tmp 0, om, rem1 - 24 - 18) := by
      simp [evalMemStmt, show ¬ rem1 < 24 by omega, show ¬ rem1 - 24 < 18 by omega,
        wm1, ramWordMask, Nat.zero_mod]
    have hwm1_bd : ∀ k, m1.workMem k < 2 ^ w := fun k => by
      rw [hwm1]; dsimp only [wm1]
      by_cases hk : k = tmp
      · subst hk; simpa using h1_lt
      · rw [Function.update_of_ne hk]; exact hwm k
    have hpc2 : m1.pc + 5 * (compileMemStmt w
        (.seq (.ifZero tmp (.setConst tmp 1) (.setConst tmp 0)) (.assertNZ tmp))).instrCount <
        2 ^ w := by
      rw [hpc1']
      simp only [mAssertLe, mSeqList, compileMemStmt, RStmt.instrCount] at hpc ⊢; omega
    have hev2_r := evalRStmt_compileMemStmt_seq_reject w R A u Dc hw
      (.ifZero tmp (.setConst tmp 1) (.setConst tmp 0)) (.assertNZ tmp)
      ⟨htmp, htmp, htmp⟩ m1 r1 rem1 (Function.update wm1 tmp 0) om (rem1 - 24 - 18)
      hwm1_bd hp1 hh1 hz1 hpc2 (by rw [hwm1, hom1]; exact hev2) ?_
    · dsimp only [mAssertLe, mSeqList]
      rw [compileMemStmt, evalRStmt_seq, hevR1]
      exact hev2_r
    · intro m2 r2 rem2 hrem2 hp2 hh2 hz2 hpc2' hwm2 _
      exact evalRStmt_compileMemStmt_assertNZ_zero w R A u Dc tmp htmp m2 r2 rem2
        hp2 hh2 hz2 (by rw [hwm2]; simp) (by omega)
        (by rw [hpc2']
            simp only [compileMemStmt, RStmt.instrCount] at hpc2 ⊢
            omega)

lemma zmod2_ite_all_eq_prod {α : Type*} (xs : List α) (f : α → Bool) :
    (if xs.all f then (1 : ZMod 2) else 0) =
      (xs.map (fun x => if f x then (1 : ZMod 2) else 0)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.all_cons, List.map_cons, List.prod_cons, ← ih]
    cases hx : f x <;> cases hxs : xs.all f <;> simp

/-- Combined `Z_eval = ClosedVal = 1 + ∑ good b, ∏ jobs, qLang` master bridge theorem. -/
theorem closedVal_pairedCircuitBaseNet_eq_one_add_memStmt
    (M w eBeta eHigh eu A L N base : ℕ)
    (rIdx rBound rAddr rVal rOne : Fin 16) (ms : MemStmt)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (hn : 64 ≤ M / 2)
    (hw : w = 64 * Nat.clog 2 (M / 2 + 2))
    (h4w : 4 * w ≤ M / 2)
    (hR_pow : isPow2Bool (2 ^ (eBeta + eHigh)) = true)
    (hA_pow : isPow2Bool A = true)
    (hu_pow : isPow2Bool (2 ^ eu) = true)
    (hRn : 2 ^ (eBeta + eHigh) ≤ M / 2) (hAn : A ≤ M / 2) (hun : 2 ^ eu ≤ M / 2)
    (hu16 : 16 ≤ 2 ^ eu) (hAu : A ≤ 2 ^ eu / 16)
    (hL_pos : 1 ≤ L) (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (hL_eq : L = Nat.clog 2 (2 ^ (eBeta + eHigh)) + Nat.clog 2 (2 ^ eu))
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (hDc : ∀ a : Fin (2 ^ (eBeta + eHigh) * A), Dc a < 2 ^ w)
    (h1 : rIdx ≠ rZeroReg ∧ rIdx ≠ rTmpReg) (h2 : rBound ≠ rZeroReg ∧ rBound ≠ rTmpReg)
    (h3 : rOne ≠ rZeroReg ∧ rOne ≠ rTmpReg) (h4 : rAddr ≠ rZeroReg ∧ rAddr ≠ rTmpReg)
    (h5 : rVal ≠ rZeroReg ∧ rVal ≠ rTmpReg) (hrVal0 : rVal ≠ 0)
    (hd12 : rIdx ≠ rBound) (hd13 : rIdx ≠ rOne) (hd14 : rIdx ≠ rAddr) (hd15 : rIdx ≠ rVal)
    (hd23 : rBound ≠ rOne) (hd24 : rBound ≠ rAddr) (hd25 : rBound ≠ rVal)
    (hd34 : rOne ≠ rAddr) (hd35 : rOne ≠ rVal) (hd45 : rAddr ≠ rVal)
    (hms_lt : ms.AllSlotsLt (2 ^ w))
    (hw2 : 2 ≤ w) (hN : N < 2 ^ w) (hBase : base + N < 2 ^ w)
    (hsteps : 48 + 42 * N ≤ ramSeqNumSteps (2 ^ (eBeta + eHigh)) A (2 ^ eu))
    (good : (Fin N → Bool) → Prop) [DecidablePred good]
    (jobsOf : (Fin N → Bool) → List (List Bool))
    (hprog : ProgramLoaded (2 ^ (eBeta + eHigh)) A 0
      (fun a => if h : a < 2 ^ (eBeta + eHigh) * A then Dc ⟨a, h⟩ else 0)
      (compileRStmt 0 (diagProgWrapper (.seq (rCollectChoices N base rIdx rBound rAddr rVal rOne)
        (.seq (compileMemStmt w ms) rAccept)))))
    (hw_pc : 5 * (diagProgWrapper (.seq (rCollectChoices N base rIdx rBound rAddr rVal rOne)
      (.seq (compileMemStmt w ms) rAccept))).instrCount < 2 ^ w)
    (hGood : ∀ b, good b →
      ∃ wm' om' rem',
        evalMemStmt w (2 ^ (eBeta + eHigh)) A (2 ^ eu)
          (fun a => if h : a < 2 ^ (eBeta + eHigh) * A then Dc ⟨a, h⟩ else 0) ms
          (fun a => if h : base ≤ a ∧ a < base + N then
            if b ⟨a - base, by omega⟩ then 1 else 0 else 0)
          (fun _ => 0) (ramSeqNumSteps (2 ^ (eBeta + eHigh)) A (2 ^ eu) - (48 + 42 * N)) =
          some (wm', om', rem') ∧
        6 ≤ rem' ∧
        (∀ jb ∈ jobsOf b, jb.length ≤ natRoot200 M ∧ jb.length < 2 ^ w ∧
          1 + w + jb.length ≤ (2 ^ eu / 16) / 2) ∧
        ((jobsOf b |>.map (fun jb => 1 + w + jb.length)).sum + (2 ^ eu / 16) / 2 <
            2 ^ (eBeta + eHigh) * (2 ^ eu / 16 - (2 ^ eu / 16) / 2) ∨ jobsOf b = []) ∧
        (∀ i : Fin (2 ^ (eBeta + eHigh)), ∀ j < 2 ^ eu / 16,
          om' (i.val + 2 ^ (eBeta + eHigh) * j) =
            if (packJobs w (2 ^ eu / 16) (jobsOf b)).2.2 i.val j then 1 else 0))
    (hBad : ∀ b, ¬ good b → ∀ (m : SeqMachine) (r : ℕ),
      m.padded = false → m.halted = none → m.regs rZeroReg = 0 →
      m.pc = 10 + 5 * (rCollectChoices N base rIdx rBound rAddr rVal rOne).instrCount →
      m.workMem = (fun a => if h : base ≤ a ∧ a < base + N then
        if b ⟨a - base, by omega⟩ then 1 else 0 else 0) →
      m.outMem = (fun _ => 0) →
      evalRStmt w (2 ^ (eBeta + eHigh)) A (2 ^ eu)
        (fun a => if h : a < 2 ^ (eBeta + eHigh) * A then Dc ⟨a, h⟩ else 0)
        (fun _ => false) (compileMemStmt w ms) m r
        (ramSeqNumSteps (2 ^ (eBeta + eHigh)) A (2 ^ eu) - (48 + 42 * N)) = none)
    (hCe : ∀ x : Fin (M / 2) → Bool, C.eval x = diagH M x) :
    let G := pairedCircuitBaseNet (M / 2) eBeta eHigh eu w A L hL_pos hRu hfit C
    (∑ s : ((e : G.E) → Fin (G.w e) → ZMod 2),
      ∏ v : G.V, bundledCircuitFactor M w eBeta eHigh eu A L hL_pos hRu hfit C Dc v
        (sharedSupOnBase s)) =
    1 + ∑ b : Fin N → Bool,
      if good b then
        if (jobsOf b).all (fun jb => qLang (natRoot200 M) (padJobToK (natRoot200 M) jb))
        then (1 : ZMod 2) else 0
      else 0 := by
  have hw_pos : 0 < w := by omega
  have hR_pos : 0 < 2 ^ (eBeta + eHigh) := Nat.two_pow_pos _
  have hu16_pos : 0 < 2 ^ eu / 16 := by omega
  intro G
  have hcl := bundledCircuit_closedVal_eq_Zeval M w eBeta eHigh eu A L hw_pos hL_pos hRu h4w hfit
    C Dc
  dsimp only at hcl ⊢
  rw [hcl]
  have hC_diag : (∑ x : PairedTraceVars w (2 ^ (eBeta + eHigh)) (2 ^ eu) L,
      ∏ i : Fin (2 ^ (eBeta + eHigh)),
        if C.eval (pairedInput M w (2 ^ (eBeta + eHigh)) A (2 ^ eu) L Dc x i)
        then (1 : ZMod 2) else 0) =
      (∑ x : PairedTraceVars w (2 ^ (eBeta + eHigh)) (2 ^ eu) L,
        ∏ i : Fin (2 ^ (eBeta + eHigh)),
          if diagHWithOracle qLang M (pairedInput M w (2 ^ (eBeta + eHigh)) A (2 ^ eu) L Dc x i)
          then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => ?_
    rw [hCe]; rfl
  rw [hC_diag, sum_paired_diagH_eq_sum_runRAMSeq qLang M w (2 ^ (eBeta + eHigh)) A (2 ^ eu) L
    Dc hn hw h4w hR_pow hA_pow hu_pow hRn hAn hun hu16 hAu hL_eq hfit hDc]
  exact sum_runRAMSeq_diagProgWrapper_memStmt_eq qLang w (2 ^ (eBeta + eHigh)) A (2 ^ eu)
    (natRoot200 M) N base Dc rIdx rBound rAddr rVal rOne ms h1 h2 h3 h4 h5 hrVal0 hd12 hd13
    hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45 hms_lt hw2 hR_pos hu16_pos hN hBase hsteps good jobsOf
    hprog hw_pc hGood hBad

/-! ### Part 4C.3a: Self-Contained `Dc` Encoder (`prog ++ tmTbl ++ C`) -/

/-- Bounded-immediate predicate on `RStmt`. -/
def RStmt.AllImmLt (B : ℕ) : RStmt → Prop
  | .nop => True
  | .single _ _ _ _ imm => imm < B
  | .seq s₁ s₂ => s₁.AllImmLt B ∧ s₂.AllImmLt B
  | .ifZero _ sThen sElse => sThen.AllImmLt B ∧ sElse.AllImmLt B
  | .whileLt _ _ sBody => sBody.AllImmLt B

lemma rSeqList_allImmLt {B : ℕ} :
    ∀ ss : List RStmt, (∀ s ∈ ss, s.AllImmLt B) → (rSeqList ss).AllImmLt B
  | [], _ => trivial
  | [s], hs => hs s (by simp)
  | s :: t :: rest, hs =>
    ⟨hs s (by simp), rSeqList_allImmLt (t :: rest) (fun u hu => hs u (by simp [hu]))⟩

lemma compileRStmt_imm_lt {B : ℕ} (_h17 : 17 ≤ B) :
    ∀ (s : RStmt) (baseWord : ℕ), s.AllImmLt B → baseWord + 5 * s.instrCount < B →
      ∀ i ∈ compileRStmt baseWord s,
        encodeRAMOpcode i.op < 17 ∧ i.x.val < 16 ∧ i.y.val < 16 ∧ i.z.val < 16 ∧ i.imm < B := by
  intro s
  induction s with
  | nop =>
    intro baseWord _ _ i hi
    simp [compileRStmt] at hi
  | single op x y z imm =>
    intro baseWord himm _ i hi
    simp only [compileRStmt, List.mem_singleton] at hi
    subst hi
    refine ⟨?_, x.isLt, y.isLt, z.isLt, himm⟩
    dsimp; cases op <;> decide
  | seq s₁ s₂ ih₁ ih₂ =>
    intro baseWord himm hbd i hi
    simp only [compileRStmt, List.mem_append] at hi
    simp only [RStmt.instrCount] at hbd
    rcases hi with h₁ | h₂
    · exact ih₁ baseWord himm.1 (by omega) i h₁
    · exact ih₂ (baseWord + 5 * s₁.instrCount) himm.2 (by omega) i h₂
  | ifZero rx sThen sElse ihT ihE =>
    intro baseWord himm hbd i hi
    simp only [compileRStmt, List.mem_append, List.mem_singleton] at hi
    simp only [RStmt.instrCount] at hbd
    rcases hi with ((h1 | h2) | h3)
    · rcases h1 with rfl | h2e
      · refine ⟨by dsimp; decide, rx.isLt, by dsimp; decide, by dsimp; decide, by dsimp; omega⟩
      · exact ihE (baseWord + 5) himm.2 (by omega) i h2e
    · subst h2
      refine ⟨by dsimp; decide, rZeroReg.isLt, by dsimp; decide, by dsimp; decide, by dsimp; omega⟩
    · exact ihT (baseWord + 5 + 5 * sElse.instrCount + 5) himm.1 (by omega) i h3
  | whileLt rIdx rBound sBody ihB =>
    intro baseWord himm hbd i hi
    simp only [compileRStmt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    simp only [RStmt.instrCount] at hbd
    rcases hi with (h1 | hbody) | h2
    · rcases h1 with rfl | rfl
      · refine ⟨by dsimp; decide, rTmpReg.isLt, rIdx.isLt, rBound.isLt, by dsimp; omega⟩
      · refine ⟨by dsimp; decide, rTmpReg.isLt, by dsimp; decide, by dsimp; decide,
          by dsimp; omega⟩
    · exact ihB (baseWord + 10) himm (by omega) i hbody
    · subst h2
      refine ⟨by dsimp; decide, rZeroReg.isLt, by dsimp; decide, by dsimp; decide, by dsimp; omega⟩

/-- Bounded-constant predicate on `MemStmt`. -/
def MemStmt.AllConstsLt (B : ℕ) : MemStmt → Prop
  | .nop => True
  | .setConst _ val => val < B
  | .copy _ _ => True
  | .binOp _ _ _ _ => True
  | .loadInd _ _ => True
  | .storeInd _ _ => True
  | .loadDescr _ _ => True
  | .storeOut _ _ => True
  | .assertNZ _ => True
  | .ifZero _ sThen sElse => sThen.AllConstsLt B ∧ sElse.AllConstsLt B
  | .whileLt _ _ sBody => sBody.AllConstsLt B
  | .seq s₁ s₂ => s₁.AllConstsLt B ∧ s₂.AllConstsLt B

lemma mSeqList_allConstsLt {bd : ℕ} :
    ∀ ss : List MemStmt, (∀ s ∈ ss, s.AllConstsLt bd) → (mSeqList ss).AllConstsLt bd
  | [], _ => trivial
  | [s], hs => hs s (by simp)
  | s :: t :: rest, hs =>
    ⟨hs s (by simp), mSeqList_allConstsLt (t :: rest) (fun u hu => hs u (by simp [hu]))⟩

private lemma rReadWorkConst_allImmLt {B : ℕ} (h0 : 0 < B) (dst rA : Fin 16) (addr : ℕ)
    (ha : addr < B) : (rReadWorkConst dst addr rA).AllImmLt B := ⟨ha, h0⟩

private lemma rWriteWorkConst_allImmLt {B : ℕ} (h0 : 0 < B) (val rA : Fin 16) (addr : ℕ)
    (ha : addr < B) : (rWriteWorkConst val addr rA).AllImmLt B := ⟨ha, h0⟩

private lemma rMulConstBits_allImmLt {B : ℕ} (h0 : 0 < B) (h1 : 1 < B)
    (dst a b rI rBit rShiftA rOne : Fin 16) (bitBound : ℕ) (hb : bitBound < B) :
    (rMulConstBits dst a b rI rBit rShiftA rOne bitBound).AllImmLt B := by
  apply rSeqList_allImmLt
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h0
  · exact h1
  · exact hb
  · apply rSeqList_allImmLt
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact h0
    · exact h0
    · refine ⟨trivial, ⟨h0, h0⟩⟩
    · exact h0

private lemma rDivModConstBits_allImmLt {B : ℕ} (h0 : 0 < B) (h1 : 1 < B)
    (rQ rRem rA rB rI rBit rOne rSh rCond : Fin 16) (bitBound : ℕ) (hb : bitBound < B) :
    (rDivModConstBits rQ rRem rA rB rI rBit rOne rSh rCond bitBound).AllImmLt B := by
  apply rSeqList_allImmLt
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h0
  · exact h0
  · exact h1
  · exact hb
  · apply rSeqList_allImmLt
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h0
    · exact h0
    · exact h0
    · exact h0
    · exact h0
    · exact h0
    · exact h0
    · refine ⟨⟨h0, h0⟩, trivial⟩
    · exact h0

lemma compileMemStmt_allImmLt {w : ℕ} (hw : 1 ≤ w) :
    ∀ ms : MemStmt, ms.AllSlotsLt (2 ^ w) → ms.AllConstsLt (2 ^ w) →
      (compileMemStmt w ms).AllImmLt (2 ^ w) := by
  have h0 : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hwm1 : w - 1 < 2 ^ w := lt_of_le_of_lt (Nat.sub_le w 1) (Nat.lt_two_pow_self)
  intro ms
  induction ms with
  | nop => intro _ _; trivial
  | setConst dst val =>
    intro hsl hcl
    exact ⟨hcl, rWriteWorkConst_allImmLt h0 0 8 dst hsl⟩
  | copy dst src =>
    intro hsl _
    exact ⟨rReadWorkConst_allImmLt h0 0 8 src hsl.2, rWriteWorkConst_allImmLt h0 0 8 dst hsl.1⟩
  | binOp op dst a b =>
    intro hsl _
    cases op with
    | mul =>
      exact ⟨rReadWorkConst_allImmLt h0 1 8 a hsl.2.1, rReadWorkConst_allImmLt h0 2 8 b hsl.2.2,
        rMulConstBits_allImmLt h0 h1 0 1 2 3 4 5 6 (w - 1) hwm1,
        rWriteWorkConst_allImmLt h0 0 8 dst hsl.1⟩
    | div =>
      exact ⟨rReadWorkConst_allImmLt h0 2 8 a hsl.2.1, rReadWorkConst_allImmLt h0 3 8 b hsl.2.2,
        rDivModConstBits_allImmLt h0 h1 0 1 2 3 4 5 6 7 8 (w - 1) hwm1,
        rWriteWorkConst_allImmLt h0 0 8 dst hsl.1⟩
    | mod =>
      exact ⟨rReadWorkConst_allImmLt h0 2 8 a hsl.2.1, rReadWorkConst_allImmLt h0 3 8 b hsl.2.2,
        rDivModConstBits_allImmLt h0 h1 0 1 2 3 4 5 6 7 8 (w - 1) hwm1,
        rWriteWorkConst_allImmLt h0 1 8 dst hsl.1⟩
    | _ =>
      exact ⟨rReadWorkConst_allImmLt h0 1 8 a hsl.2.1, rReadWorkConst_allImmLt h0 2 8 b hsl.2.2,
        h0, rWriteWorkConst_allImmLt h0 0 8 dst hsl.1⟩
  | loadInd dst addrSlot =>
    intro hsl _
    exact ⟨rReadWorkConst_allImmLt h0 0 8 addrSlot hsl.2, h0,
      rWriteWorkConst_allImmLt h0 1 8 dst hsl.1⟩
  | storeInd addrSlot valSlot =>
    intro hsl _
    exact ⟨rReadWorkConst_allImmLt h0 0 8 addrSlot hsl.1,
      rReadWorkConst_allImmLt h0 1 8 valSlot hsl.2, h0⟩
  | loadDescr dst addrSlot =>
    intro hsl _
    exact ⟨rReadWorkConst_allImmLt h0 0 8 addrSlot hsl.2, h0,
      rWriteWorkConst_allImmLt h0 1 8 dst hsl.1⟩
  | storeOut addrSlot valSlot =>
    intro hsl _
    exact ⟨rReadWorkConst_allImmLt h0 0 8 addrSlot hsl.1,
      rReadWorkConst_allImmLt h0 1 8 valSlot hsl.2, h0⟩
  | assertNZ condSlot =>
    intro hsl _
    exact ⟨rReadWorkConst_allImmLt h0 0 8 condSlot hsl, h0, trivial⟩
  | ifZero condSlot sThen sElse ihT ihE =>
    intro hsl hcl
    exact ⟨rReadWorkConst_allImmLt h0 0 8 condSlot hsl.1, ihT hsl.2.1 hcl.1, ihE hsl.2.2 hcl.2⟩
  | whileLt idxSlot boundSlot sBody ihB =>
    intro hsl hcl
    exact ⟨rReadWorkConst_allImmLt h0 0 8 idxSlot hsl.1,
      rReadWorkConst_allImmLt h0 1 8 boundSlot hsl.2.1, ihB hsl.2.2 hcl,
      rReadWorkConst_allImmLt h0 0 8 idxSlot hsl.1,
      rReadWorkConst_allImmLt h0 1 8 boundSlot hsl.2.1⟩
  | seq s₁ s₂ ih₁ ih₂ =>
    intro hsl hcl
    exact ⟨ih₁ hsl.1 hcl.1, ih₂ hsl.2 hcl.2⟩

lemma diagProgWrapper_allImmLt {B : ℕ} {b1 : RStmt} (h0 : 0 < B) (hb : b1.AllImmLt B) :
    (diagProgWrapper b1).AllImmLt B :=
  ⟨h0, h0, hb, h0⟩

lemma rCollectChoices_allImmLt {B N base : ℕ} {rIdx rBound rAddr rVal rOne : Fin 16}
    (h1 : 1 < B) (hN : N < B) (hbase : base < B) :
    (rCollectChoices N base rIdx rBound rAddr rVal rOne).AllImmLt B := by
  have h0 : 0 < B := by omega
  apply rSeqList_allImmLt
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact hN
  · exact h1
  · exact hbase
  · apply rSeqList_allImmLt
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact h0

/-- Compact word encoding of a `B2Circuit n`: header `[n, numGates, out]` plus `6`-word gates
`(in1, in2, tt00, tt01, tt10, tt11)`. -/
def dcCircuitWords {n : ℕ} (C : ModelTransfer.B2Circuit n) : List ℕ :=
  [n, C.numGates, C.out.val] ++
    (List.finRange C.numGates).flatMap fun g =>
      let gt := C.gates g
      [ gt.in1.val, gt.in2.val,
        if gt.tt false false then 1 else 0,
        if gt.tt false true then 1 else 0,
        if gt.tt true false then 1 else 0,
        if gt.tt true true then 1 else 0 ]

lemma dcCircuitWords_length {n : ℕ} (C : ModelTransfer.B2Circuit n) :
    (dcCircuitWords C).length = 3 + 6 * C.numGates := by
  unfold dcCircuitWords
  have h1 : ∀ g : Fin C.numGates,
      (let gt := C.gates g
       [ gt.in1.val, gt.in2.val,
         if gt.tt false false then 1 else 0,
         if gt.tt false true then 1 else 0,
         if gt.tt true false then 1 else 0,
         if gt.tt true true then 1 else 0 ]).length = 6 := fun _ => rfl
  rw [List.length_append, List.length_flatMap,
    show (List.finRange C.numGates).map _ = List.replicate C.numGates 6 by
      simp only [h1, List.map_const', List.length_finRange],
    List.sum_replicate, smul_eq_mul]
  simp; ring

lemma dcCircuitWords_lt {n B : ℕ} (C : ModelTransfer.B2Circuit n)
    (hB : max (n + C.numGates + 1) 2 ≤ B) :
    ∀ x ∈ dcCircuitWords C, x < B := by
  intro x hx
  unfold dcCircuitWords at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and] at hx
  rcases hx with (rfl | rfl | rfl) | ⟨g, hg⟩
  · omega
  · omega
  · have := C.out.isLt; omega
  · rcases hg with rfl | rfl | h1 | h2 | h3 | h4
    · have := (C.gates g).in1.isLt; omega
    · have := (C.gates g).in2.isLt; omega
    · subst h1; split_ifs <;> omega
    · subst h2; split_ifs <;> omega
    · subst h3; split_ifs <;> omega
    · subst h4; split_ifs <;> omega

lemma dcCircuitWords_gate {n : ℕ} (C : ModelTransfer.B2Circuit n) (g : Fin C.numGates) :
    let cw := dcCircuitWords C
    let gt := C.gates g
    cw[3 + 6 * g.val]'(by rw [dcCircuitWords_length]; omega) = gt.in1.val ∧
    cw[3 + 6 * g.val + 1]'(by rw [dcCircuitWords_length]; omega) = gt.in2.val ∧
    cw[3 + 6 * g.val + 2]'(by rw [dcCircuitWords_length]; omega) =
      (if gt.tt false false then 1 else 0) ∧
    cw[3 + 6 * g.val + 3]'(by rw [dcCircuitWords_length]; omega) =
      (if gt.tt false true then 1 else 0) ∧
    cw[3 + 6 * g.val + 4]'(by rw [dcCircuitWords_length]; omega) =
      (if gt.tt true false then 1 else 0) ∧
    cw[3 + 6 * g.val + 5]'(by rw [dcCircuitWords_length]; omega) =
      (if gt.tt true true then 1 else 0) := by
  intro cw gt
  let f : Fin C.numGates → List ℕ := fun g' =>
    let gt' := C.gates g'
    [ gt'.in1.val, gt'.in2.val,
      if gt'.tt false false then 1 else 0,
      if gt'.tt false true then 1 else 0,
      if gt'.tt true false then 1 else 0,
      if gt'.tt true true then 1 else 0 ]
  have hcw : cw = [n, C.numGates, C.out.val] ++ (List.finRange C.numGates).flatMap f := rfl
  have hflat : ∀ (xs : List (Fin C.numGates)) (m : ℕ) (hm : m < xs.length) (k : ℕ) (hk : k < 6),
      (∀ y ∈ xs, (f y).length = 6) →
      ((xs.flatMap f)[6 * m + k]'(by
        have hlen : (xs.flatMap f).length = 6 * xs.length := by
          rw [List.length_flatMap]
          have hflen : ∀ y, (f y).length = 6 := fun _ => rfl
          have : xs.map (fun y => (f y).length) = List.replicate xs.length 6 := by
            simp only [hflen, List.map_const']
          rw [this, List.sum_replicate, smul_eq_mul]; ring
        omega)) = (f xs[m])[k]'(by dsimp [f]; omega) := by
    intro xs
    induction xs with
    | nil => intro m hm; simp at hm
    | cons a as iha =>
      intro m hm k hk hfl
      cases m with
      | zero =>
        simp only [List.flatMap_cons, List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add]
        have hlen_f : (f a).length = 6 := rfl
        exact List.getElem_append_left (by rw [hlen_f]; exact hk)
      | succ m' =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        have hlen_a : (f a).length = 6 := rfl
        have hcongr : ∀ {a b : ℕ} (ha : a < (as.flatMap f).length)
            (hb : b < (as.flatMap f).length), a = b →
            (as.flatMap f)[a]'ha = (as.flatMap f)[b]'hb := by
          intro a b ha hb hab; subst hab; rfl
        have hlen_as : (as.flatMap f).length = 6 * as.length := by
          rw [List.length_flatMap]
          have hflen : ∀ y, (f y).length = 6 := fun _ => rfl
          have : as.map (fun y => (f y).length) = List.replicate as.length 6 := by
            simp only [hflen, List.map_const']
          rw [this, List.sum_replicate, smul_eq_mul]; ring
        rw [List.getElem_append_right (by omega)]
        exact (hcongr _ (by simp at hm; rw [hlen_as]; omega) (by rw [hlen_a]; omega)).trans
          (iha m' (by simp at hm; omega) k hk (fun y hy => rfl))
  have hbase : ∀ d, (hd : d < 6) →
      cw[3 + 6 * g.val + d]'(by rw [dcCircuitWords_length]; omega) =
        (f g)[d]'(by dsimp [f]; omega) := by
    intro d hd
    have hidx : 3 + 6 * g.val + d = 3 + (6 * g.val + d) := by omega
    simp_rw [hidx]
    have hlen3 : ([n, C.numGates, C.out.val] : List ℕ).length = 3 := rfl
    have hr := List.getElem_append_right
      (as := [n, C.numGates, C.out.val])
      (bs := (List.finRange C.numGates).flatMap f)
      (i := 3 + (6 * g.val + d)) (by simp [hlen3])
      (h₂ := by
        have hlenC := dcCircuitWords_length C
        have heq : ([n, C.numGates, C.out.val] ++
            (List.finRange C.numGates).flatMap f).length = (dcCircuitWords C).length := rfl
        rw [heq, hlenC]
        omega)
    have hcw_len : cw.length = 3 + 6 * C.numGates := dcCircuitWords_length C
    have hflat_len : ((List.finRange C.numGates).flatMap f).length = 6 * C.numGates := by
      have : cw.length = 3 + ((List.finRange C.numGates).flatMap f).length := by
        simp only [hcw, List.length_append, List.length_cons, List.length_nil]
      omega
    have hcw_eq : cw[3 + (6 * g.val + d)]'(by omega) =
        ((List.finRange C.numGates).flatMap f)[6 * g.val + d]'(by omega) := by
      refine hr.trans ?_
      congr 1; omega
    rw [hcw_eq, hflat (List.finRange C.numGates) g.val (by simp) d hd (fun _ _ => rfl)]
    simp only [List.getElem_finRange, Fin.cast_mk]
  refine ⟨hbase 0 (by decide), hbase 1 (by decide), hbase 2 (by decide),
    hbase 3 (by decide), hbase 4 (by decide), hbase 5 (by decide)⟩

/-- Flat word list for `Dc`: `encodeRAMInstrs prog ++ tmTblWords ++ dcCircuitWords C`. -/
def dcPayloadWords (prog : List RAMInstr) (tmTbl : List Bool)
    {n : ℕ} (C : ModelTransfer.B2Circuit n) : List ℕ :=
  encodeRAMInstrs prog ++ tmTbl.map (fun b => if b then 1 else 0) ++ dcCircuitWords C

lemma dcPayloadWords_length (prog : List RAMInstr) (tmTbl : List Bool)
    {n : ℕ} (C : ModelTransfer.B2Circuit n) :
    (dcPayloadWords prog tmTbl C).length =
      5 * prog.length + tmTbl.length + (3 + 6 * C.numGates) := by
  unfold dcPayloadWords
  simp only [List.length_append, encodeRAMInstrs_length, List.length_map, dcCircuitWords_length]

/-- Concrete `Dc : Fin (R * A) → ℕ` vector storing `prog`, `tmTbl`, and `C`. -/
def dcPayload (R A : ℕ) (prog : List RAMInstr) (tmTbl : List Bool)
    {n : ℕ} (C : ModelTransfer.B2Circuit n) : Fin (R * A) → ℕ :=
  fun a => (dcPayloadWords prog tmTbl C).getD a.val 0

lemma dcPayload_lt {R A w : ℕ} (prog : List RAMInstr) (tmTbl : List Bool)
    {n : ℕ} (C : ModelTransfer.B2Circuit n)
    (hw5 : 5 ≤ w) (hnC : n + C.numGates + 1 < 2 ^ w)
    (hprog_lt : ∀ i ∈ prog,
      encodeRAMOpcode i.op < 17 ∧ i.x.val < 16 ∧ i.y.val < 16 ∧ i.z.val < 16 ∧ i.imm < 2 ^ w) :
    ∀ a : Fin (R * A), dcPayload R A prog tmTbl C a < 2 ^ w := by
  intro a
  unfold dcPayload
  rw [List.getD_eq_getElem?_getD]
  cases hget : (dcPayloadWords prog tmTbl C)[a.val]? with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    have hv : v ∈ dcPayloadWords prog tmTbl C := List.mem_of_getElem? hget
    unfold dcPayloadWords at hv
    simp only [List.mem_append, List.mem_map] at hv
    have h17 : 17 ≤ 2 ^ w := by
      have : 2 ^ 5 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw5
      omega
    rcases hv with (hp | ⟨b, _, rfl⟩) | hc
    · unfold encodeRAMInstrs at hp
      rw [List.mem_flatMap] at hp
      rcases hp with ⟨i, hi, hv⟩
      obtain ⟨h0, h1, h2, h3, h4⟩ := hprog_lt i hi
      simp only [encodeRAMInstr, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
    · split_ifs <;> omega
    · exact dcCircuitWords_lt C (by omega) v hc

lemma dcPayload_programLoaded {R A : ℕ} (prog : List RAMInstr) (tmTbl : List Bool)
    {n : ℕ} (C : ModelTransfer.B2Circuit n)
    (hlen : 5 * prog.length ≤ R * A) :
    ProgramLoaded R A 0
      (fun a => if h : a < R * A then dcPayload R A prog tmTbl C ⟨a, h⟩ else 0) prog := by
  refine ⟨by omega, fun idx hidx => ?_⟩
  have henc_get : ∀ d : ℕ, (hd : d < 5) →
      (encodeRAMInstrs prog)[5 * idx + d]'(by rw [encodeRAMInstrs_length]; omega) =
        (encodeRAMInstr prog[idx])[d]'hd := by
    intro d hd
    clear hlen
    induction prog generalizing idx with
    | nil => simp at hidx
    | cons i rest ih =>
      cases idx with
      | zero =>
        simp only [encodeRAMInstrs, List.flatMap_cons, List.getElem_cons_zero,
          Nat.mul_zero, Nat.zero_add]
        exact List.getElem_append_left
          (by simp only [encodeRAMInstr, List.length_cons, List.length_nil]; exact hd)
      | succ idx' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hidx
        simp only [encodeRAMInstrs, List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right
          (by simp only [encodeRAMInstr, List.length_cons, List.length_nil]; omega)]
        have hlen5 : (encodeRAMInstr i).length = 5 := rfl
        have hcongr : ∀ {a b : ℕ} (ha : a < (encodeRAMInstrs rest).length)
            (hb : b < (encodeRAMInstrs rest).length), a = b →
            (encodeRAMInstrs rest)[a]'ha = (encodeRAMInstrs rest)[b]'hb := by
          intro a b ha hb hab; subst hab; rfl
        exact (hcongr _ (by rw [encodeRAMInstrs_length]; omega) (by rw [hlen5]; omega)).trans
          (ih idx' hidx)
  have hslot : ∀ d : ℕ, (hd : d < 5) →
      (if h : 5 * idx + d < R * A then
        dcPayload R A prog tmTbl C ⟨5 * idx + d, h⟩ else 0) =
      (encodeRAMInstr prog[idx])[d]'hd := by
    intro d hd
    have hlt : 5 * idx + d < R * A := by omega
    rw [dif_pos hlt]
    unfold dcPayload dcPayloadWords
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      simp [encodeRAMInstrs_length, dcCircuitWords_length]; omega)]
    simp only [Option.getD_some, List.append_assoc]
    rw [List.getElem_append_left (by rw [encodeRAMInstrs_length]; omega)]
    exact henc_get d hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [encodeRAMInstr, List.getElem_cons_zero, Nat.zero_add, Nat.add_zero] using
      hslot 0 (by decide)
  · simpa only [encodeRAMInstr, List.getElem_cons_succ, List.getElem_cons_zero, Nat.zero_add] using
      hslot 1 (by decide)
  · simpa only [encodeRAMInstr, List.getElem_cons_succ, List.getElem_cons_zero, Nat.zero_add] using
      hslot 2 (by decide)
  · simpa only [encodeRAMInstr, List.getElem_cons_succ, List.getElem_cons_zero, Nat.zero_add] using
      hslot 3 (by decide)
  · simpa only [encodeRAMInstr, List.getElem_cons_succ, List.getElem_cons_zero, Nat.zero_add] using
      hslot 4 (by decide)

lemma dcPayload_tmTbl_bits {R A : ℕ} (prog : List RAMInstr) (tmTbl : List Bool)
    {n : ℕ} (C : ModelTransfer.B2Circuit n)
    (hlen : 5 * prog.length + tmTbl.length ≤ R * A) :
    ∀ m, (hm : m < tmTbl.length) →
      (if h : 5 * prog.length + m < R * A then
        dcPayload R A prog tmTbl C ⟨5 * prog.length + m, h⟩ else 0) =
      if tmTbl[m]'hm then 1 else 0 := by
  intro m hm
  have hlt : 5 * prog.length + m < R * A := by omega
  rw [dif_pos hlt]
  unfold dcPayload dcPayloadWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
    simp [encodeRAMInstrs_length, dcCircuitWords_length]; omega)]
  simp only [Option.getD_some]
  rw [List.getElem_append_left (by simp [encodeRAMInstrs_length]; omega)]
  rw [List.getElem_append_right (by rw [encodeRAMInstrs_length]; omega)]
  simp [encodeRAMInstrs_length]

lemma dcPayload_circuitWords {R A : ℕ} (prog : List RAMInstr) (tmTbl : List Bool)
    {n : ℕ} (C : ModelTransfer.B2Circuit n)
    (hlen : 5 * prog.length + tmTbl.length + (3 + 6 * C.numGates) ≤ R * A) :
    ∀ m, (hm : m < 3 + 6 * C.numGates) →
      (if h : 5 * prog.length + tmTbl.length + m < R * A then
        dcPayload R A prog tmTbl C ⟨5 * prog.length + tmTbl.length + m, h⟩ else 0) =
      (dcCircuitWords C)[m]'(by rw [dcCircuitWords_length]; exact hm) := by
  intro m hm
  have hlt : 5 * prog.length + tmTbl.length + m < R * A := by omega
  rw [dif_pos hlt]
  unfold dcPayload dcPayloadWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
    simp [encodeRAMInstrs_length, dcCircuitWords_length]; omega)]
  simp only [Option.getD_some]
  rw [List.getElem_append_right (by simp [encodeRAMInstrs_length])]
  have hcongr : ∀ {a b : ℕ} (ha : a < (dcCircuitWords C).length)
      (hb : b < (dcCircuitWords C).length), a = b →
      (dcCircuitWords C)[a]'ha = (dcCircuitWords C)[b]'hb := by
    intro a b ha hb hab; subst hab; rfl
  refine hcongr _ (by rw [dcCircuitWords_length]; exact hm) ?_
  simp [encodeRAMInstrs_length]

/-! ### Part 4C.3b: Bridge from `memSymProgBits` to `SymbolicQkEvaluatorTM.qLang` -/

private lemma list_flatMap_congr {α β : Type*} (xs : List α) {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private lemma finRange_flatMap_getElem {α β : Type*} (xs : List α) (g : α → List β) :
    (List.finRange xs.length).flatMap (fun i => g xs[i]) = xs.flatMap g := by
  have hmap : (List.finRange xs.length).map (fun i => xs[i]) = xs := by
    apply List.ext_getElem <;> simp
  conv_rhs => rw [← hmap, List.flatMap_map]

/-- Canonical `memTrieNodeBits` field tuple for `p.trie[i]`. -/
def symNodesOf (p : SymbolicTermProg) (i : Fin p.trie.length) : ℕ × ℕ × ℕ :=
  match p.trie[i] with
  | .leaf cktIdx => (0, cktIdx, 0)
  | .branch zIdx oIdx => (1, zIdx, oIdx)

/-- Canonical `nG` extractor for `p.lib[i]`. -/
def symLibNG (p : SymbolicTermProg) (i : Fin p.lib.length) : ℕ :=
  p.lib[i].gates.length

/-- Canonical gate field extractor for `p.lib[i].gates[j]`. -/
def symLibGates (p : SymbolicTermProg) (i : Fin p.lib.length)
    (j : Fin (symLibNG p i)) : ℕ × ℕ × Bool × Bool × Bool × Bool :=
  let gt := p.lib[i].gates[j]
  (gt.in1, gt.in2, gt.tt false false, gt.tt false true, gt.tt true false, gt.tt true true)

/-- Argument list of a `SymOp`. -/
def symOpArgsList : SymOp → List (ℕ × ℕ)
  | .repeatBlock _ _ _ args => args
  | .s1Repeat _ _ _ _ argSpecs => argSpecs

/-- Canonical `SymOp` field extractor for `p.ops[i]`. -/
def symOpsOf (p : SymbolicTermProg) (opsArg0 : Fin p.ops.length → ℕ)
    (i : Fin p.ops.length) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match p.ops[i] with
  | .repeatBlock count isXor cktIdx args =>
    (0, count, if isXor then 1 else 0, cktIdx, 0, args.length, opsArg0 i)
  | .s1Repeat trieRoot selOff selLen qRep argSpecs =>
    (1, trieRoot, selOff, selLen, qRep, argSpecs.length, opsArg0 i)

/-- Canonical argument `(baseOff, stride)` extractor for `p.ops[i]`. -/
def symOpArgsOf (p : SymbolicTermProg) (opsArg0 : Fin p.ops.length → ℕ)
    (i : Fin p.ops.length) (j : Fin (symOpsOf p opsArg0 i).2.2.2.2.2.1) : ℕ × ℕ :=
  let op := p.ops[i]
  have hlen : j.val < (symOpArgsList op).length := by
    have hj := j.isLt
    dsimp only [symOpsOf] at hj
    dsimp only [op, symOpArgsList]
    cases hop : p.ops[i] with
    | repeatBlock count isXor cktIdx args =>
      simp only [hop] at hj; exact hj
    | s1Repeat trieRoot selOff selLen qRep argSpecs =>
      simp only [hop] at hj; exact hj
  (symOpArgsList op)[j.val]'hlen

/-- Fixed transition table bitlist matching `encodeSymProgBit` on `[3 * l, symHdrLen k)`. -/
def symTableBits (k : ℕ) : List Bool :=
  (List.range (48 * vSymTM * (8 + Nat.clog 2 (k + 2)))).map fun idx =>
    encodeSymProgBit k 0 0 [] (3 * Nat.clog 2 (k + 2) + idx)

private lemma symOpItem_eq (l arg0 : ℕ) (op : SymOp)
    (nArgs t0 t1 t2 t3 t4 t5 : ℕ)
    (htup : (t0, t1, t2, t3, t4, nArgs, t5) = match op with
      | .repeatBlock count isXor cktIdx args =>
        (0, count, if isXor then 1 else 0, cktIdx, 0, args.length, arg0)
      | .s1Repeat trieRoot selOff selLen qRep argSpecs =>
        (1, trieRoot, selOff, selLen, qRep, argSpecs.length, arg0))
    (hn : nArgs = (symOpArgsList op).length)
    (argsFn : Fin nArgs → ℕ × ℕ)
    (hargs : ∀ j : Fin nArgs, argsFn j = (symOpArgsList op)[j.val]'(hn ▸ j.isLt)) :
    memSymOpBits l t0 t1 t2 t3 t4 nArgs argsFn = encodeSymOp l op := by
  have hbits : ∀ n, memBitsBE l n = encodeBitsBE l n := fun _ => rfl
  have hargs_fn : ∀ (as : List (ℕ × ℕ)) (hne : nArgs = as.length) (fn : Fin nArgs → ℕ × ℕ)
      (hfn : ∀ j : Fin nArgs, fn j = as[j.val]'(hne ▸ j.isLt)),
      (List.finRange nArgs).flatMap (fun j => memArgBits l (fn j).1 (fn j).2) ++ [false] =
        encodeArgs l as := by
    intro as hne fn hfn
    subst hne
    unfold encodeArgs
    rw [← finRange_flatMap_getElem as (encodeArg l)]
    congr 1
    refine list_flatMap_congr _ fun j _ => ?_
    rw [hfn j]
    simp [memArgBits, encodeArg, hbits]
  cases op with
  | repeatBlock count isXor cktIdx args =>
    dsimp only [symOpArgsList] at hn hargs htup
    rcases htup with ⟨rfl, rfl, rfl, rfl, rfl, hna, rfl⟩
    have hbe := hargs_fn args hn argsFn hargs
    have hbx : ((if isXor then 1 else 0) == 1) = isXor := by cases isXor <;> rfl
    unfold memSymOpBits encodeSymOp
    simp only [↓reduceIte, hbits, hbx, hbe, List.append_assoc]
  | s1Repeat trieRoot selOff selLen qRep argSpecs =>
    dsimp only [symOpArgsList] at hn hargs htup
    rcases htup with ⟨rfl, rfl, rfl, rfl, rfl, hna, rfl⟩
    have hbe := hargs_fn argSpecs hn argsFn hargs
    unfold memSymOpBits encodeSymOp
    simp only [Nat.one_ne_zero, ↓reduceIte, hbits, hbe, List.append_assoc]

private lemma list_getElem_eq_of_list_eq {α : Type*} {xs ys : List α} (hxy : xs = ys)
    {i : ℕ} (hx : i < xs.length) (hy : i < ys.length) :
    xs[i]'hx = ys[i]'hy := by
  subst hxy; rfl

lemma symTableBits_length (k : ℕ) :
    (symTableBits k).length = 48 * vSymTM * (8 + Nat.clog 2 (k + 2)) := by
  simp [symTableBits]

lemma memSymData_eq_encodeSymData (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool)
    (opsArg0 : Fin p.ops.length → ℕ) :
    memSymData (Nat.clog 2 (k + 2)) p.numHid p.numIn xIn p.trie.length (symNodesOf p)
      p.lib.length (symLibNG p) (symLibGates p) p.ops.length (symOpsOf p opsArg0)
      (symOpArgsOf p opsArg0) = encodeSymData k p xIn := by
  set l := Nat.clog 2 (k + 2)
  have hbits : ∀ n, memBitsBE l n = encodeBitsBE l n := fun _ => rfl
  have hxin : (List.finRange p.numIn).flatMap (fun i => [true, xIn i]) ++ [false] =
      encodeXIn p.numIn xIn := by
    unfold encodeXIn
    have hmap : (List.finRange p.numIn).map xIn = List.ofFn xIn := by
      apply List.ext_getElem <;> simp
    rw [← hmap, List.flatMap_map]
  have htrie : (List.finRange p.trie.length).flatMap (fun i =>
      memTrieNodeBits l (symNodesOf p i).1 (symNodesOf p i).2.1 (symNodesOf p i).2.2) ++ [false] =
      encodeTrie l p.trie := by
    unfold encodeTrie
    rw [← finRange_flatMap_getElem p.trie (encodeTrieNode l)]
    congr 1
    refine list_flatMap_congr _ fun i _ => ?_
    dsimp only [symNodesOf]
    cases p.trie[i] with
    | leaf cktIdx => simp [memTrieNodeBits, encodeTrieNode, hbits]
    | branch zIdx oIdx => simp [memTrieNodeBits, encodeTrieNode, hbits]
  have hlib : (List.finRange p.lib.length).flatMap (fun i =>
      memLibCktBits l (symLibNG p i) (symLibGates p i)) ++ [false] = encodeLib l p.lib := by
    unfold encodeLib
    rw [← finRange_flatMap_getElem p.lib (encodeLibCkt l)]
    congr 1
    refine list_flatMap_congr _ fun i _ => ?_
    unfold memLibCktBits encodeLibCkt symLibNG
    rw [← finRange_flatMap_getElem p.lib[i].gates (encodeLibGate l)]
    refine congrArg (fun xs => [true] ++ xs ++ [false]) ?_
    refine list_flatMap_congr _ fun j _ => ?_
    simp [memLibGateBits, encodeLibGate, symLibGates, hbits]; rfl
  have hops : (List.finRange p.ops.length).flatMap (fun i =>
      memSymOpBits l (symOpsOf p opsArg0 i).1 (symOpsOf p opsArg0 i).2.1
        (symOpsOf p opsArg0 i).2.2.1 (symOpsOf p opsArg0 i).2.2.2.1
        (symOpsOf p opsArg0 i).2.2.2.2.1 (symOpsOf p opsArg0 i).2.2.2.2.2.1
        (symOpArgsOf p opsArg0 i)) ++ [false] = encodeSymOps l p.ops := by
    unfold encodeSymOps
    rw [← finRange_flatMap_getElem p.ops (encodeSymOp l)]
    congr 1
    refine list_flatMap_congr _ fun i _ => ?_
    let t := symOpsOf p opsArg0 i
    have hmatch : ∀ op : SymOp,
        (let s := match op with
          | .repeatBlock count isXor cktIdx args =>
            (0, count, if isXor then 1 else 0, cktIdx, 0, args.length, opsArg0 i)
          | .s1Repeat trieRoot selOff selLen qRep argSpecs =>
            (1, trieRoot, selOff, selLen, qRep, argSpecs.length, opsArg0 i)
         (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2)) =
        match op with
        | .repeatBlock count isXor cktIdx args =>
          (0, count, if isXor then 1 else 0, cktIdx, 0, args.length, opsArg0 i)
        | .s1Repeat trieRoot selOff selLen qRep argSpecs =>
          (1, trieRoot, selOff, selLen, qRep, argSpecs.length, opsArg0 i) := by
      intro op; cases op <;> rfl
    have hlen_op : ∀ op : SymOp,
        (match op with
          | .repeatBlock count isXor cktIdx args =>
            (0, count, if isXor then 1 else 0, cktIdx, 0, args.length, opsArg0 i)
          | .s1Repeat trieRoot selOff selLen qRep argSpecs =>
            (1, trieRoot, selOff, selLen, qRep, argSpecs.length, opsArg0 i)).2.2.2.2.2.1 =
        (symOpArgsList op).length := by
      intro op; cases op <;> rfl
    have htup : (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
          t.2.2.2.2.2.2) = match p.ops[i] with
        | .repeatBlock count isXor cktIdx args =>
          (0, count, if isXor then 1 else 0, cktIdx, 0, args.length, opsArg0 i)
        | .s1Repeat trieRoot selOff selLen qRep argSpecs =>
          (1, trieRoot, selOff, selLen, qRep, argSpecs.length, opsArg0 i) :=
      hmatch p.ops[i]
    have hn : t.2.2.2.2.2.1 = (symOpArgsList p.ops[i]).length := by
      dsimp only [t, symOpsOf]; exact hlen_op p.ops[i]
    exact symOpItem_eq l (opsArg0 i) p.ops[i]
      t.2.2.2.2.2.1 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.2
      htup hn (symOpArgsOf p opsArg0 i) (fun _ => rfl)
  unfold memSymData encodeSymData
  rw [hbits, hxin, htrie, hlib, hops]

private lemma getElem_idx_congr {α : Type*} (xs : List α) {i j : ℕ}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst h; rfl

private lemma memSymProgBits_getElem (k l v nh : ℕ) (tmTbl data : List Bool)
    (htot : 3 * l + tmTbl.length + data.length ≤ k)
    (hlen_tbl : tmTbl.length = 48 * vSymTM * (8 + l))
    (m : ℕ) (hm : m < k) :
    (memSymProgBits k l v nh tmTbl data)[m]'(by rw [memSymProgBits_length htot]; exact hm) =
      if m < l then v.testBit (l - 1 - m)
      else if m < 2 * l then data.length.testBit (l - 1 - (m - l))
      else if m < 3 * l then nh.testBit (l - 1 - (m - 2 * l))
      else if m < 3 * l + 48 * vSymTM * (8 + l) then tmTbl.getD (m - 3 * l) false
      else if m < 3 * l + 48 * vSymTM * (8 + l) + data.length then
        data.getD (m - (3 * l + 48 * vSymTM * (8 + l))) false
      else false := by
  unfold memSymProgBits
  have h1 : (memBitsBE l v).length = l := by simp [memBitsBE]
  have h2 : (memBitsBE l data.length).length = l := by simp [memBitsBE]
  have h3 : (memBitsBE l nh).length = l := by simp [memBitsBE]
  by_cases hm1 : m < l
  · rw [if_pos hm1]
    have hl5 : m < (memBitsBE l v ++ memBitsBE l data.length ++ memBitsBE l nh ++
        tmTbl ++ data).length := by simp only [List.length_append, h1, h2, h3]; omega
    rw [List.getElem_append_left hl5]
    rw [List.getElem_append_left (by simp only [List.length_append, h1, h2, h3]; omega)]
    rw [List.getElem_append_left (by simp only [List.length_append, h1, h2, h3]; omega)]
    rw [List.getElem_append_left (by simp only [List.length_append, h1, h2]; omega)]
    rw [List.getElem_append_left (by simp only [h1]; omega)]
    simp [memBitsBE]
  · rw [if_neg hm1]
    by_cases hm2 : m < 2 * l
    · rw [if_pos hm2]
      have hl5 : m < (memBitsBE l v ++ memBitsBE l data.length ++ memBitsBE l nh ++
          tmTbl ++ data).length := by simp only [List.length_append, h1, h2, h3]; omega
      rw [List.getElem_append_left hl5]
      rw [List.getElem_append_left (by simp only [List.length_append, h1, h2, h3]; omega)]
      rw [List.getElem_append_left (by simp only [List.length_append, h1, h2, h3]; omega)]
      rw [List.getElem_append_left (by simp only [List.length_append, h1, h2]; omega)]
      rw [List.getElem_append_right (by simp only [h1]; omega)]
      simp [memBitsBE]
    · rw [if_neg hm2]
      by_cases hm3 : m < 3 * l
      · rw [if_pos hm3]
        have hl5 : m < (memBitsBE l v ++ memBitsBE l data.length ++ memBitsBE l nh ++
            tmTbl ++ data).length := by simp only [List.length_append, h1, h2, h3]; omega
        rw [List.getElem_append_left hl5]
        rw [List.getElem_append_left (by simp only [List.length_append, h1, h2, h3]; omega)]
        rw [List.getElem_append_left (by simp only [List.length_append, h1, h2, h3]; omega)]
        rw [List.getElem_append_right (by simp only [List.length_append, h1, h2]; omega)]
        simp [memBitsBE, show m - (l + l) = m - 2 * l by omega]
      · rw [if_neg hm3]
        by_cases hm4 : m < 3 * l + 48 * vSymTM * (8 + l)
        · rw [if_pos hm4]
          have hl5 : m < (memBitsBE l v ++ memBitsBE l data.length ++ memBitsBE l nh ++
              tmTbl ++ data).length := by
            simp only [List.length_append, h1, h2, h3, hlen_tbl]; omega
          rw [List.getElem_append_left hl5]
          rw [List.getElem_append_left (by
            simp only [List.length_append, h1, h2, h3, hlen_tbl]; omega)]
          rw [List.getElem_append_right (by simp only [List.length_append, h1, h2, h3]; omega)]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hlen_tbl]; omega)]
          simp only [Option.getD_some]
          exact getElem_idx_congr _ _ _ (by simp only [List.length_append, h1, h2, h3]; omega)
        · rw [if_neg hm4]
          by_cases hm5 : m < 3 * l + 48 * vSymTM * (8 + l) + data.length
          · rw [if_pos hm5]
            have hl5 : m < (memBitsBE l v ++ memBitsBE l data.length ++ memBitsBE l nh ++
                tmTbl ++ data).length := by
              simp only [List.length_append, h1, h2, h3, hlen_tbl]; omega
            rw [List.getElem_append_left hl5]
            rw [List.getElem_append_right (by
              simp only [List.length_append, h1, h2, h3, hlen_tbl]; omega)]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
            simp only [Option.getD_some]
            exact getElem_idx_congr _ _ _
              (by simp only [List.length_append, h1, h2, h3, hlen_tbl]; omega)
          · rw [if_neg hm5]
            rw [List.getElem_append_right (by
              simp only [List.length_append, h1, h2, h3, hlen_tbl]; omega)]
            simp

private lemma encodeSymProgBit_lt_l (k d h m : ℕ) (data : List Bool)
    (hm : m < Nat.clog 2 (k + 2)) :
    encodeSymProgBit k d h data m = vSymTM.testBit (Nat.clog 2 (k + 2) - 1 - m) := by
  unfold encodeSymProgBit
  rw [if_pos hm]

private lemma encodeSymProgBit_lt_2l (k d h m : ℕ) (data : List Bool)
    (h1 : ¬ m < Nat.clog 2 (k + 2)) (h2 : m < 2 * Nat.clog 2 (k + 2)) :
    encodeSymProgBit k d h data m =
      d.testBit (Nat.clog 2 (k + 2) - 1 - (m - Nat.clog 2 (k + 2))) := by
  unfold encodeSymProgBit
  rw [if_neg h1, if_pos h2]

private lemma encodeSymProgBit_lt_3l (k d h m : ℕ) (data : List Bool)
    (h1 : ¬ m < Nat.clog 2 (k + 2)) (h2 : ¬ m < 2 * Nat.clog 2 (k + 2))
    (h3 : m < 3 * Nat.clog 2 (k + 2)) :
    encodeSymProgBit k d h data m =
      h.testBit (Nat.clog 2 (k + 2) - 1 - (m - 2 * Nat.clog 2 (k + 2))) := by
  unfold encodeSymProgBit
  rw [if_neg h1, if_neg h2, if_pos h3]

private lemma list_getD_range_map (n j : ℕ) (g : ℕ → Bool) (hj : j < n) :
    ((List.range n).map g).getD j false = g j := by
  have hlen : j < ((List.range n).map g).length := by
    simp only [List.length_map, List.length_range]; exact hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp only [Option.getD_some, List.getElem_map, List.getElem_range]

private lemma symTableBits_getD (k j : ℕ)
    (hj : j < 48 * vSymTM * (8 + Nat.clog 2 (k + 2))) :
    (symTableBits k).getD j false =
      encodeSymProgBit k 0 0 [] (3 * Nat.clog 2 (k + 2) + j) :=
  list_getD_range_map _ j _ hj

private lemma ite_congr_neg {α : Sort*} {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂]
    (h1 : ¬ c₁) (h2 : ¬ c₂) {t₁ t₂ e₁ e₂ : α} (he : e₁ = e₂) :
    (if c₁ then t₁ else e₁) = (if c₂ then t₂ else e₂) := by
  rw [if_neg h1, if_neg h2, he]

private lemma ite_congr_pos {α : Sort*} {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂]
    (h1 : c₁) (h2 : c₂) {t₁ t₂ e₁ e₂ : α} (ht : t₁ = t₂) :
    (if c₁ then t₁ else e₁) = (if c₂ then t₂ else e₂) := by
  rw [if_pos h1, if_pos h2, ht]

private lemma encodeSymProgBit_hdr_indep (k d h m : ℕ) (data : List Bool)
    (h1 : ¬ m < Nat.clog 2 (k + 2)) (h2 : ¬ m < 2 * Nat.clog 2 (k + 2))
    (h3 : ¬ m < 3 * Nat.clog 2 (k + 2)) (h4 : m < symHdrLen k) :
    encodeSymProgBit k d h data m = encodeSymProgBit k 0 0 [] m := by
  change (if m < Nat.clog 2 (k + 2) then _
      else if m < 2 * Nat.clog 2 (k + 2) then _
      else if m < 3 * Nat.clog 2 (k + 2) then _
      else if m < symHdrLen k then _
      else if m < symHdrLen k + d then data.getD (m - symHdrLen k) false else false) =
    (if m < Nat.clog 2 (k + 2) then _
      else if m < 2 * Nat.clog 2 (k + 2) then _
      else if m < 3 * Nat.clog 2 (k + 2) then _
      else if m < symHdrLen k then _
      else if m < symHdrLen k + 0 then ([] : List Bool).getD (m - symHdrLen k) false else false)
  apply ite_congr_neg h1 h1
  apply ite_congr_neg h2 h2
  apply ite_congr_neg h3 h3
  apply ite_congr_pos h4 h4
  with_reducible rfl

private lemma encodeSymProgBit_hdr (k d h m : ℕ) (data : List Bool)
    (hm_ge : 3 * Nat.clog 2 (k + 2) ≤ m) (hm_lt : m < symHdrLen k) :
    encodeSymProgBit k d h data m =
      (symTableBits k).getD (m - 3 * Nat.clog 2 (k + 2)) false := by
  have h1 : ¬ m < Nat.clog 2 (k + 2) := by omega
  have h2 : ¬ m < 2 * Nat.clog 2 (k + 2) := by omega
  have h3 : ¬ m < 3 * Nat.clog 2 (k + 2) := by omega
  have hm_lt' := hm_lt
  unfold symHdrLen at hm_lt'
  dsimp only at hm_lt'
  rw [symTableBits_getD k (m - 3 * Nat.clog 2 (k + 2)) (by omega),
    Nat.add_sub_cancel' hm_ge]
  exact encodeSymProgBit_hdr_indep k d h m data h1 h2 h3 hm_lt

private lemma encodeSymProgBit_data (k d h m : ℕ) (data : List Bool)
    (hm_ge : symHdrLen k ≤ m) (hm_lt : m < symHdrLen k + d) :
    encodeSymProgBit k d h data m = data.getD (m - symHdrLen k) false := by
  have hm_ge' := hm_ge
  unfold symHdrLen at hm_ge'
  dsimp only at hm_ge'
  have h1 : ¬ m < Nat.clog 2 (k + 2) := by omega
  have h2 : ¬ m < 2 * Nat.clog 2 (k + 2) := by omega
  have h3 : ¬ m < 3 * Nat.clog 2 (k + 2) := by omega
  have h4 : ¬ m < symHdrLen k := by omega
  unfold encodeSymProgBit
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos hm_lt]

private lemma encodeSymProgBit_false (k d h m : ℕ) (data : List Bool)
    (hm_ge : symHdrLen k + d ≤ m) :
    encodeSymProgBit k d h data m = false := by
  have hm_ge' := hm_ge
  unfold symHdrLen at hm_ge'
  dsimp only at hm_ge'
  have h1 : ¬ m < Nat.clog 2 (k + 2) := by omega
  have h2 : ¬ m < 2 * Nat.clog 2 (k + 2) := by omega
  have h3 : ¬ m < 3 * Nat.clog 2 (k + 2) := by omega
  have h4 : ¬ m < symHdrLen k := by omega
  have h5 : ¬ m < symHdrLen k + d := by omega
  unfold encodeSymProgBit
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]

lemma padJobToK_memSymProgBits_eq_encodeSymTermProgForQk (k : ℕ) (p : SymbolicTermProg)
    (xIn : Fin p.numIn → Bool) (hlen : symTotalLen p k ≤ k) :
    let l := Nat.clog 2 (k + 2)
    let jb := memSymProgBits k l vSymTM p.numHid (symTableBits k) (encodeSymData k p xIn)
    padJobToK k jb = encodeSymTermProgForQk k p xIn := by
  intro l jb
  have hd_eq : (encodeSymData k p xIn).length = symDataLen p k := encodeSymData_length k p xIn
  have htbl_len : (symTableBits k).length = 48 * vSymTM * (8 + l) := symTableBits_length k
  have hhdr_eq : 3 * l + (symTableBits k).length = symHdrLen k := by
    unfold symHdrLen; rw [htbl_len]
  have htot : 3 * l + (symTableBits k).length + (encodeSymData k p xIn).length ≤ k := by
    rw [hhdr_eq, hd_eq]; exact hlen
  have hjb_len : jb.length = k := memSymProgBits_length htot
  funext idx
  unfold padJobToK encodeSymTermProgForQk
  rw [dif_pos (by rw [hjb_len]; exact idx.isLt),
    memSymProgBits_getElem k l vSymTM p.numHid (symTableBits k) (encodeSymData k p xIn)
      htot htbl_len idx.val idx.isLt]
  by_cases hi1 : idx.val < l
  · rw [if_pos hi1,
      encodeSymProgBit_lt_l k (encodeSymData k p xIn).length p.numHid idx.val
        (encodeSymData k p xIn) hi1]
  · rewrite [if_neg hi1]
    by_cases hi2 : idx.val < 2 * l
    · rw [if_pos hi2,
        encodeSymProgBit_lt_2l k (encodeSymData k p xIn).length p.numHid idx.val
          (encodeSymData k p xIn) hi1 hi2]
    · rewrite [if_neg hi2]
      by_cases hi3 : idx.val < 3 * l
      · rw [if_pos hi3,
          encodeSymProgBit_lt_3l k (encodeSymData k p xIn).length p.numHid idx.val
            (encodeSymData k p xIn) hi1 hi2 hi3]
      · rewrite [if_neg hi3]
        have hsymHdr : symHdrLen k = 3 * l + 48 * vSymTM * (8 + l) := rfl
        by_cases hi4 : idx.val < symHdrLen k
        · rewrite [if_pos (by rw [← hsymHdr]; exact hi4),
            encodeSymProgBit_hdr k (encodeSymData k p xIn).length p.numHid idx.val
              (encodeSymData k p xIn) (by omega) hi4]
          exact congrArg (fun j => (symTableBits k).getD j false) rfl
        · rewrite [if_neg (by rw [← hsymHdr]; exact hi4)]
          by_cases hi5 : idx.val < symHdrLen k + (encodeSymData k p xIn).length
          · rewrite [if_pos (by rw [← hsymHdr]; exact hi5),
              encodeSymProgBit_data k (encodeSymData k p xIn).length p.numHid idx.val
                (encodeSymData k p xIn) (by omega) hi5]
            exact congrArg (fun j => (encodeSymData k p xIn).getD j false)
              (by rw [← hsymHdr])
          · rw [if_neg (by rw [← hsymHdr]; exact hi5),
              encodeSymProgBit_false k (encodeSymData k p xIn).length p.numHid idx.val
                (encodeSymData k p xIn) (by omega)]

private lemma padJobToK_append_replicate_false (k n : ℕ) (jb : List Bool) :
    padJobToK k (jb ++ List.replicate n false) = padJobToK k jb := by
  funext j
  unfold padJobToK
  by_cases hj : j.val < jb.length
  · rw [dif_pos (by simp; omega), dif_pos hj, List.getElem_append_left hj]
  · rw [dif_neg hj]
    by_cases hj2 : j.val < (jb ++ List.replicate n false).length
    · rw [dif_pos hj2, List.getElem_append_right (by omega)]
      simp
    · rw [dif_neg hj2]

theorem qLang_padJobToK_memSymProgBits (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool)
    (opsArg0 : Fin p.ops.length → ℕ)
    (hwf : p.WellFormed) (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (hcount : p.maxCount ≤ k) :
    let data := memSymData (Nat.clog 2 (k + 2)) p.numHid p.numIn xIn p.trie.length
      (symNodesOf p) p.lib.length (symLibNG p) (symLibGates p) p.ops.length
      (symOpsOf p opsArg0) (symOpArgsOf p opsArg0)
    let jb := memSymProgBits k (Nat.clog 2 (k + 2)) vSymTM p.numHid (symTableBits k) data
    qLang k (padJobToK k jb) = decide (p.parity xIn = 1) := by
  intro data jb
  have hdata : data = encodeSymData k p xIn :=
    memSymData_eq_encodeSymData k p xIn opsArg0
  dsimp only [jb]
  rw [hdata, padJobToK_memSymProgBits_eq_encodeSymTermProgForQk k p xIn hlen]
  exact qLang_encodeSymTermProgForQk p hwf xIn hlen hwork hcount

theorem qLang_padJobToK_memSymProgBitsTight (k : ℕ) (p : SymbolicTermProg)
    (xIn : Fin p.numIn → Bool) (opsArg0 : Fin p.ops.length → ℕ)
    (hwf : p.WellFormed) (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (hcount : p.maxCount ≤ k) :
    let data := memSymData (Nat.clog 2 (k + 2)) p.numHid p.numIn xIn p.trie.length
      (symNodesOf p) p.lib.length (symLibNG p) (symLibGates p) p.ops.length
      (symOpsOf p opsArg0) (symOpArgsOf p opsArg0)
    let jb := memSymProgBitsTight (Nat.clog 2 (k + 2)) vSymTM p.numHid (symTableBits k) data
    qLang k (padJobToK k jb) = decide (p.parity xIn = 1) := by
  intro data jb
  have hpad : padJobToK k jb =
      padJobToK k
        (memSymProgBits k (Nat.clog 2 (k + 2)) vSymTM p.numHid (symTableBits k) data) := by
    change padJobToK k jb = padJobToK k (jb ++ List.replicate
      (k - (3 * Nat.clog 2 (k + 2) + (symTableBits k).length + data.length)) false)
    exact (padJobToK_append_replicate_false k _ jb).symm
  rw [hpad]
  exact qLang_padJobToK_memSymProgBits k p xIn opsArg0 hwf hlen hwork hcount

end Superlinear.CompressionBridge
