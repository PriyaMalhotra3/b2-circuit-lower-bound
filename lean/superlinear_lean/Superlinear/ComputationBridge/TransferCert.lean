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

public import Superlinear.ComputationBridge.CheckT3Subroutines
public import Superlinear.ComputationBridge.TransferLayout

/-!
# Verified `MiniVM` subroutine for one `transferVerifies` stage certificate (`tvCert`)

* `TblMemOk`: stored-table heap layout (offset array, length array, pattern bits).
* `tvStageBP` / `tvStageTP`: the `BStarParams` / `T3Params` records of stage `j`, with
  `t3StageParam_tvStage` (`t3StageParam = tvReadStageParam`) and validity lemmas.
* `tvCertCode`: computes the stage-`j` fields from the instance bits, allocates and fills the
  two records and calls `checkT3Majority`; `tvCert_execOk` is its `MiniExecBlockOk` spec.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.TransferCert

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib Superlinear.ComputationBridge.TransferSpec
open CoreSubroutines FieldSubroutines CircuitAndRAMSubroutines CheckBStarSubroutines
open CheckT3Subroutines

/-! ## Arithmetic layer -/

/-- Standing hypotheses of the arithmetic layer. -/
structure TvArithHyp (M W : ℕ) : Prop where
  hW : (M + 2) ^ 128 < 2 ^ W
  hv : tvValid M (tvParams M)

section Arith

variable {M W : ℕ}

/-! ### Generic numeric helpers -/

private theorem nbig {N : ℕ} (hN : 2 ^ 21 ≤ N) : 2097152 ≤ N :=
  le_trans (by norm_num) hN

private theorem pstep {N : ℕ} (hN : 2 ^ 21 ≤ N) (e : ℕ) : N ^ e * 2097152 ≤ N ^ e * N :=
  Nat.mul_le_mul_left _ (nbig hN)

private theorem pjump {N : ℕ} (hN : 2 ^ 21 ≤ N) (e f : ℕ) (h : e < f := by norm_num) :
    N ^ e * 2097152 ≤ N ^ f :=
  calc N ^ e * 2097152 ≤ N ^ e * N := pstep hN e
    _ = N ^ (e + 1) := (pow_succ N e).symm
    _ ≤ N ^ f := Nat.pow_le_pow_right (lt_of_lt_of_le (by norm_num) hN) h

private theorem pconst {N : ℕ} (hN : 2 ^ 21 ≤ N) (f : ℕ) (hf : 0 < f := by norm_num) :
    2097152 ≤ N ^ f :=
  calc 2097152 ≤ N := nbig hN
    _ = N ^ 1 := (pow_one N).symm
    _ ≤ N ^ f := Nat.pow_le_pow_right (lt_of_lt_of_le (by norm_num) hN) hf

private theorem ltW {N W x : ℕ} (k : ℕ) (hN : 2 ≤ N) (hW : N ^ 128 < 2 ^ W) (hk : k < 128)
    (hx : x ≤ N ^ k) : x < 2 ^ W :=
  lt_of_le_of_lt hx (lt_trans (Nat.pow_lt_pow_right hN hk) hW)

private theorem w_of_pow {N W k : ℕ} (hW : N ^ 128 < 2 ^ W) (hk : 2 ^ k ≤ N) : 128 * k < W := by
  by_contra hc
  have h1 : 2 ^ W ≤ 2 ^ (128 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (128 * k) ≤ N ^ 128 := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hk 128
  exact lt_irrefl _ (lt_of_le_of_lt (h1.trans h2) hW)

private theorem pow_clog_lt {x : ℕ} (hx : 1 < x) : 2 ^ Nat.clog 2 x < 2 * x := by
  have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) hx
  have h2 : 0 < Nat.clog 2 x := Nat.clog_pos (by norm_num) hx
  obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 x = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h2).symm⟩
  rw [hc] at h1 ⊢
  simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel] at h1
  rw [pow_succ]
  omega

private theorem le2 {x : ℕ} (h : x ≤ M) : x ≤ M + 2 := h.trans (Nat.le_add_right _ _)

private theorem sq_gen {N x : ℕ} (hN : 2 ^ 21 ≤ N) (hx : x ≤ N) : 2 * (x + 2) ≤ N ^ 2 := by
  linarith [pstep hN 1, nbig hN]

private theorem cube_gen {N : ℕ} (hN : 2 ^ 21 ≤ N) : 2 * (N ^ 2 + 2) ≤ N ^ 3 := by
  linarith [pstep hN 1, pstep hN 2, nbig hN]

private theorem dens_gen {N M : ℕ} (hN : 2 ^ 21 ≤ N) (hM : M ≤ N) :
    2 * (128 * M * M * M * M + 2) ≤ N ^ 6 := by
  have h1 : M * M * M * M ≤ N * N * N * N := by gcongr
  linarith [pstep hN 1, pstep hN 2, pstep hN 3, pstep hN 4, pstep hN 5, nbig hN]

private theorem q_le_gen {N L : ℕ} (hN : 2 ^ 21 ≤ N) (hL : 2 ^ L < 2 * N) :
    2 ^ (40 * L) ≤ N ^ 42 := by
  rw [pow_mul']
  have h1 : (2 ^ L) ^ 40 ≤ (2 * N) ^ 40 := Nat.pow_le_pow_left hL.le 40
  have h2 : 2 ^ 40 ≤ N ^ 2 := by
    calc 2 ^ 40 ≤ 2 ^ 21 * 2 ^ 21 := by norm_num
      _ ≤ N * N := Nat.mul_le_mul hN hN
      _ = N ^ 2 := (sq N).symm
  calc (2 ^ L) ^ 40 ≤ (2 * N) ^ 40 := h1
    _ = 2 ^ 40 * N ^ 40 := mul_pow 2 N 40
    _ ≤ N ^ 2 * N ^ 40 := Nat.mul_le_mul_right _ h2
    _ = N ^ 42 := (pow_add N 2 40).symm

private theorem E_gen {N b m q D : ℕ} (hN : 2 ^ 21 ≤ N) (hb : b ≤ N) (hm : m ≤ N)
    (hq : q ≤ N ^ 42) (hD : D = N ^ 2) : (2 * b + 1) * m + q * q * (1 + D) ≤ N ^ 87 := by
  have h1 : (2 * b + 1) * m ≤ (2 * N + 1) * N := Nat.mul_le_mul (by omega) hm
  have h2 : q * q * (1 + D) ≤ N ^ 42 * N ^ 42 * (1 + N ^ 2) := by rw [hD]; gcongr
  linarith [pjump hN 1 87, pjump hN 2 87, pjump hN 84 87, pjump hN 86 87, Nat.zero_le (N ^ 87)]

private theorem hIdx_gen {N W L h a : ℕ} (hN : 2 ^ 21 ≤ N) (hW : N ^ 128 < 2 ^ W)
    (hL : 2 ^ L < 2 * N) (hh : h ≤ 2 * L + 1) (hhN : h ≤ N) (ha : a ≤ N) :
    2 ^ h < 2 ^ W ∧ 2 * h + 2 ^ h * (2 * h + 4) < 2 ^ W ∧ 2 + a + 2 ^ h < 2 ^ W := by
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN
  have hL' := hL.le
  have h1 : 2 ^ h ≤ 8 * N ^ 2 := by
    calc 2 ^ h ≤ 2 ^ (2 * L + 1) := Nat.pow_le_pow_right (by norm_num) hh
      _ = 2 * (2 ^ L * 2 ^ L) := by ring
      _ ≤ 2 * ((2 * N) * (2 * N)) := by gcongr
      _ = 8 * N ^ 2 := by ring
  have h2 : 2 ^ h * (2 * h + 4) ≤ 8 * N ^ 2 * (2 * N + 4) := Nat.mul_le_mul h1 (by omega)
  refine ⟨ltW 3 hN2 hW (by norm_num) ?_, ltW 4 hN2 hW (by norm_num) ?_,
    ltW 3 hN2 hW (by norm_num) ?_⟩
  · linarith [pstep hN 1, pstep hN 2, nbig hN]
  · linarith [pstep hN 1, pstep hN 2, pstep hN 3, nbig hN]
  · linarith [pstep hN 1, pstep hN 2, nbig hN]

private theorem D_gen {N W a w : ℕ} (hN : 2 ^ 21 ≤ N) (hW : N ^ 128 < 2 ^ W) (ha : a ≤ N)
    (hw : w ≤ N) : N ^ 2 < 2 ^ W ∧ 2 + a + N ^ 2 < 2 ^ W ∧ (N ^ 2 + 1) * w < 2 ^ W := by
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN
  have h1 : (N ^ 2 + 1) * w ≤ (N ^ 2 + 1) * N := Nat.mul_le_mul_left _ hw
  refine ⟨ltW 2 hN2 hW (by norm_num) le_rfl, ltW 3 hN2 hW (by norm_num) ?_,
    ltW 4 hN2 hW (by norm_num) ?_⟩
  · linarith [pstep hN 1, pstep hN 2, nbig hN]
  · linarith [pstep hN 1, pstep hN 2, pstep hN 3, nbig hN]

private theorem q_gen {N M W q b m D T d : ℕ} (hN : 2 ^ 21 ≤ N) (hW : N ^ 128 < 2 ^ W)
    (hM : M ≤ N) (hq : q ≤ N ^ 42) (hb : b ≤ N) (hm : m ≤ N) (hD : D = N ^ 2) (hT : T ≤ N)
    (hd : 2 ^ d ≤ N ^ 6) :
    2 * q < 2 ^ W ∧ q * q < 2 ^ W ∧ q * q * (1 + D) < 2 ^ W ∧
    128 * M ^ 4 * (q * q) + q * q < 2 ^ W ∧ q * q * 2 ^ d < 2 ^ W ∧
    2 * M ^ 4 * (q * q) < 2 ^ W ∧ 2 * b < 2 ^ W ∧ 2 * b + 1 + 2 * b < 2 ^ W ∧
    (2 * b + 1) * m + q * q * (1 + D) < 2 ^ W ∧
    T * ((2 * b + 1) * m + q * q * (1 + D)) < 2 ^ W ∧ 2 * T < 2 ^ W ∧ q < 2 ^ W := by
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN
  have hqq : q * q ≤ N ^ 42 * N ^ 42 := Nat.mul_le_mul hq hq
  have hM4 : M ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left hM 4
  have hE := E_gen hN hb hm hq hD
  have h3 : q * q * (1 + D) ≤ N ^ 42 * N ^ 42 * (1 + N ^ 2) := by rw [hD]; gcongr
  have h4 : M ^ 4 * (q * q) ≤ N ^ 4 * (N ^ 42 * N ^ 42) := Nat.mul_le_mul hM4 hqq
  have h5 : q * q * 2 ^ d ≤ N ^ 42 * N ^ 42 * N ^ 6 := Nat.mul_le_mul hqq hd
  have h10 : T * ((2 * b + 1) * m + q * q * (1 + D)) ≤ N * N ^ 87 := Nat.mul_le_mul hT hE
  refine ⟨ltW 43 hN2 hW (by norm_num) ?_, ltW 84 hN2 hW (by norm_num) ?_,
    ltW 87 hN2 hW (by norm_num) ?_, ltW 89 hN2 hW (by norm_num) ?_,
    ltW 90 hN2 hW (by norm_num) ?_, ltW 89 hN2 hW (by norm_num) ?_,
    ltW 2 hN2 hW (by norm_num) ?_, ltW 2 hN2 hW (by norm_num) ?_,
    ltW 87 hN2 hW (by norm_num) hE, ltW 88 hN2 hW (by norm_num) ?_,
    ltW 2 hN2 hW (by norm_num) ?_, ltW 42 hN2 hW (by norm_num) hq⟩
  · linarith [pjump hN 42 43]
  · linarith
  · linarith [pjump hN 84 87, pjump hN 86 87, Nat.zero_le (N ^ 87)]
  · linarith [pjump hN 84 89, pjump hN 88 89, Nat.zero_le (N ^ 89)]
  · linarith
  · linarith [pjump hN 88 89, Nat.zero_le (N ^ 89)]
  · linarith [pstep hN 1]
  · linarith [pstep hN 1, nbig hN]
  · linarith
  · linarith [pstep hN 1]

/-! ### Generic cost bounds -/

private theorem bhcMem_le {N m a l D : ℕ} (hN : 2 ^ 21 ≤ N) (hm : m ≤ N) (ha : a ≤ N)
    (hl : l ≤ N) (hD : D ≤ N ^ 2) : bhcMem m a l D ≤ N ^ 6 := by
  have h1 : bhcMem m a l D ≤ bhcMem N N N (N ^ 2) := by
    unfold bhcMem bhcBodyMem rleMem rleBodyMem rleIterMem bhcIterMem gfPowMem gfPowStepMem
      hlMem hlBodyMem fcrpMem fcrpBodyMem fcrpStepMem evalDeg30Mem evalDeg30StepMem
      evalGFPolyMem evalGFPolyStepMem
    gcongr
  refine h1.trans ?_
  unfold bhcMem bhcBodyMem rleMem rleBodyMem rleIterMem bhcIterMem gfPowMem gfPowStepMem
    hlMem hlBodyMem fcrpMem fcrpBodyMem fcrpStepMem evalDeg30Mem evalDeg30StepMem
    evalGFPolyMem evalGFPolyStepMem
  linarith [pstep hN 1, pstep hN 2, pstep hN 3, pstep hN 4, pstep hN 5, nbig hN]

private theorem bccMem_le {N D h a l w : ℕ} (hN : 2 ^ 21 ≤ N) (hD : D ≤ N ^ 2) (hh : h ≤ N)
    (ha : a ≤ N) (hl : l ≤ N) (hw : w ≤ N) : bccMem D h a l w ≤ N ^ 6 := by
  have h1 : bccMem D h a l w ≤ bccMem (N ^ 2) N N N N := by
    unfold bccMem bccBodyMem bccIterMem bcrMem bcrBodyMem bcrStepMem evalB2FlatWitMem
      evalB2PreMem evalB2PadStepMem evalB2InitStepMem evalB2GateStepMem hlMem hlBodyMem
      fcrpMem fcrpBodyMem fcrpStepMem evalDeg30Mem evalDeg30StepMem evalGFPolyMem
      evalGFPolyStepMem
    gcongr
  refine h1.trans ?_
  unfold bccMem bccBodyMem bccIterMem bcrMem bcrBodyMem bcrStepMem evalB2FlatWitMem
    evalB2PreMem evalB2PadStepMem evalB2InitStepMem evalB2GateStepMem hlMem hlBodyMem
    fcrpMem fcrpBodyMem fcrpStepMem evalDeg30Mem evalDeg30StepMem evalGFPolyMem
    evalGFPolyStepMem
  linarith [pstep hN 1, pstep hN 2, pstep hN 3, pstep hN 4, pstep hN 5, nbig hN]

private theorem bhcTime_le {N m a l D : ℕ} (hN : 2 ^ 21 ≤ N) (hm : m ≤ N) (ha : a ≤ N)
    (hl : l ≤ N) (hD : D ≤ N ^ 2) : bhcTime m a l D ≤ N ^ 6 := by
  have h1 : bhcTime m a l D ≤ bhcTime N N N (N ^ 2) := by
    unfold bhcTime bhcBodyTime rleTime rleBodyTime rleIterTime bhcIterTime gfPowTime
      gfPowStepTime hlTime hlBodyTime fcrpTime fcrpBodyTime fcrpStepTime evalDeg30Time
      evalGFPolyTime evalGFPolyStepTime
    gcongr
  refine h1.trans ?_
  unfold bhcTime bhcBodyTime rleTime rleBodyTime rleIterTime bhcIterTime gfPowTime
    gfPowStepTime hlTime hlBodyTime fcrpTime fcrpBodyTime fcrpStepTime evalDeg30Time
    evalGFPolyTime evalGFPolyStepTime
  linarith [pstep hN 1, pstep hN 2, pstep hN 3, pstep hN 4, pstep hN 5, nbig hN]

private theorem bccTime_le {N D h a l w : ℕ} (hN : 2 ^ 21 ≤ N) (hD : D ≤ N ^ 2) (hh : h ≤ N)
    (ha : a ≤ N) (hl : l ≤ N) (hw : w ≤ N) : bccTime D h a l w ≤ N ^ 6 := by
  have h1 : bccTime D h a l w ≤ bccTime (N ^ 2) N N N N := by
    unfold bccTime bccBodyTime bccIterTime bcrTime bcrBodyTime bcrStepTime evalB2FlatWitTime
      evalB2GateStepTime hlTime hlBodyTime fcrpTime fcrpBodyTime fcrpStepTime evalDeg30Time
      evalGFPolyTime evalGFPolyStepTime
    gcongr
  refine h1.trans ?_
  unfold bccTime bccBodyTime bccIterTime bcrTime bcrBodyTime bcrStepTime evalB2FlatWitTime
    evalB2GateStepTime hlTime hlBodyTime fcrpTime fcrpBodyTime fcrpStepTime evalDeg30Time
    evalGFPolyTime evalGFPolyStepTime
  linarith [pstep hN 1, pstep hN 2, pstep hN 3, pstep hN 4, pstep hN 5, nbig hN]

private theorem cbMem_le {N m a l D h w : ℕ} (hN : 2 ^ 21 ≤ N) (hm : m ≤ N) (ha : a ≤ N)
    (hl : l ≤ N) (hD : D ≤ N ^ 2) (hh : h ≤ N) (hw : w ≤ N) : cbMem m a l D h w ≤ N ^ 9 := by
  have hX : max (bhcMem m a l D) (bccMem D h a l w) ≤ N ^ 6 :=
    max_le (bhcMem_le hN hm ha hl hD) (bccMem_le hN hD hh ha hl hw)
  have hDX := Nat.mul_le_mul hD hX
  unfold cbMem cbBodyMem cbIterMem
  linarith [pstep hN 1, pstep hN 2, pstep hN 3, pstep hN 4, pstep hN 5, pstep hN 6,
    pstep hN 7, pstep hN 8, nbig hN]

private theorem cbTime_le {N m a l D h w : ℕ} (hN : 2 ^ 21 ≤ N) (hm : m ≤ N) (ha : a ≤ N)
    (hl : l ≤ N) (hD : D ≤ N ^ 2) (hh : h ≤ N) (hw : w ≤ N) :
    cbTime m a l D h w ≤ N ^ 9 := by
  have hX : max (bhcTime m a l D) (bccTime D h a l w) ≤ N ^ 6 :=
    max_le (bhcTime_le hN hm ha hl hD) (bccTime_le hN hD hh ha hl hw)
  have hDX := Nat.mul_le_mul hD hX
  unfold cbTime cbBodyTime cbIterTime
  linarith [pstep hN 1, pstep hN 2, pstep hN 3, pstep hN 4, pstep hN 5, pstep hN 6,
    pstep hN 7, pstep hN 8, nbig hN]

private theorem csMem_le {N m a b D h l w : ℕ} (hN : 2 ^ 21 ≤ N) (hm : m ≤ N) (ha : a ≤ N)
    (hb : b ≤ N) (hD : D ≤ N ^ 2) (hh : h ≤ N) (hl : l ≤ N) (hw : w ≤ N) :
    csMem m a b D h l w ≤ N ^ 10 := by
  have hX := cbMem_le hN hm ha hl hD hh hw
  have hbm := Nat.mul_le_mul hb hm
  unfold csMem csBodyMem csIdxStepMem csBitStepMem
  linarith [pstep hN 1, pstep hN 2, pstep hN 3, pstep hN 4, pstep hN 5, pstep hN 6,
    pstep hN 7, pstep hN 8, pstep hN 9, nbig hN]

private theorem csTime_le {N m a b D h l w : ℕ} (hN : 2 ^ 21 ≤ N) (hm : m ≤ N) (ha : a ≤ N)
    (hb : b ≤ N) (hD : D ≤ N ^ 2) (hh : h ≤ N) (hl : l ≤ N) (hw : w ≤ N) :
    csTime m a b D h l w ≤ N ^ 10 := by
  have hX := cbTime_le hN hm ha hl hD hh hw
  have hbm := Nat.mul_le_mul hb hm
  unfold csTime csBodyTime csIdxStepTime csBitStepTime
  linarith [pstep hN 1, pstep hN 2, pstep hN 3, pstep hN 4, pstep hN 5, pstep hN 6,
    pstep hN 7, pstep hN 8, pstep hN 9, nbig hN]

private theorem ttMem_le {N b m q : ℕ} (hN : 2 ^ 21 ≤ N) (hb : b ≤ N) (hm : m ≤ N)
    (hq : q ≤ N ^ 42) : ttMem b (2 * b) m q (N ^ 10) ≤ N ^ 100 := by
  have h1 : ttMem b (2 * b) m q (N ^ 10) ≤ ttMem N (2 * N) N (N ^ 42) (N ^ 10) := by
    unfold ttMem ttBodyMem ttScoreStepMem srMem srBodyMem srStepMem ttSlotOuterMem
      ttSlotInnerMem ttVecStepMem ttCoeffStepMem gfInvMem gfPowMem gfPowStepMem evalGFPolyMem
      evalGFPolyStepMem
    gcongr
  refine h1.trans ?_
  unfold ttMem ttBodyMem ttScoreStepMem srMem srBodyMem srStepMem ttSlotOuterMem
    ttSlotInnerMem ttVecStepMem ttCoeffStepMem gfInvMem gfPowMem gfPowStepMem evalGFPolyMem
    evalGFPolyStepMem
  linarith [pconst hN 100, pjump hN 1 100, pjump hN 2 100, pjump hN 3 100, pjump hN 10 100,
    pjump hN 11 100, pjump hN 42 100, pjump hN 43 100, pjump hN 44 100, pjump hN 45 100,
    pjump hN 52 100, pjump hN 53 100, pjump hN 84 100, pjump hN 85 100, pjump hN 86 100,
    pjump hN 94 100, pjump hN 95 100, Nat.zero_le (N ^ 100)]

private theorem ttTime_le {N b m q : ℕ} (hN : 2 ^ 21 ≤ N) (hb : b ≤ N) (hm : m ≤ N)
    (hq : q ≤ N ^ 42) : ttTime b (2 * b) m q (N ^ 10) ≤ N ^ 100 := by
  have h1 : ttTime b (2 * b) m q (N ^ 10) ≤ ttTime N (2 * N) N (N ^ 42) (N ^ 10) := by
    unfold ttTime ttBodyTime ttScoreStepTime srTime srBodyTime srStepTime ttSlotOuterTime
      ttSlotInnerTime ttVecStepTime ttCoeffStepTime gfInvTime gfPowTime gfPowStepTime
      evalGFPolyTime evalGFPolyStepTime
    gcongr
  refine h1.trans ?_
  unfold ttTime ttBodyTime ttScoreStepTime srTime srBodyTime srStepTime ttSlotOuterTime
    ttSlotInnerTime ttVecStepTime ttCoeffStepTime gfInvTime gfPowTime gfPowStepTime
    evalGFPolyTime evalGFPolyStepTime
  linarith [pconst hN 100, pjump hN 1 100, pjump hN 2 100, pjump hN 3 100, pjump hN 10 100,
    pjump hN 11 100, pjump hN 42 100, pjump hN 43 100, pjump hN 44 100, pjump hN 45 100,
    pjump hN 52 100, pjump hN 53 100, pjump hN 84 100, pjump hN 85 100, pjump hN 86 100,
    pjump hN 94 100, pjump hN 95 100, Nat.zero_le (N ^ 100)]

private theorem tmMem_le {N T : ℕ} (hN : 2 ^ 21 ≤ N) (hT : T ≤ N) :
    tmMem T (N ^ 100) ≤ N ^ 104 := by
  have h1 : tmMem T (N ^ 100) ≤ tmMem N (N ^ 100) := by
    unfold tmMem tmBodyMem tmStepMem
    gcongr
  refine h1.trans ?_
  unfold tmMem tmBodyMem tmStepMem
  linarith [pconst hN 104, pjump hN 1 104, pjump hN 100 104, pjump hN 101 104,
    Nat.zero_le (N ^ 104)]

private theorem tmTime_le {N T : ℕ} (hN : 2 ^ 21 ≤ N) (hT : T ≤ N) :
    tmTime T (N ^ 100) ≤ N ^ 104 := by
  have h1 : tmTime T (N ^ 100) ≤ tmTime N (N ^ 100) := by
    unfold tmTime tmBodyTime tmStepTime
    gcongr
  refine h1.trans ?_
  unfold tmTime tmBodyTime tmStepTime
  linarith [pconst hN 104, pjump hN 1 104, pjump hN 100 104, pjump hN 101 104,
    Nat.zero_le (N ^ 104)]

/-! ### Unfolding facts about `tvParams` -/

private theorem tvP_m (M : ℕ) : (tvParams M).m = 40 * Nat.clog 2 (M + 2) := rfl

private theorem tvP_D (M : ℕ) : (tvParams M).D = (M + 2) ^ 2 := rfl

private theorem tvP_Q (M : ℕ) : (tvParams M).Q = 2 ^ (tvParams M).logQ := rfl

private theorem tvP_logQ (M : ℕ) : Nat.clog 2 ((tvParams M).a + 2) ≤ (tvParams M).logQ :=
  le_max_left _ _

private theorem tvP_rec (M : ℕ) :
    (tvParams M).recBits = (tvParams M).jBlkBits + (tvParams M).tPosBits + 1 +
      (tvParams M).rPrefLen + (tvParams M).a * (tvParams M).Q + (tvParams M).densBits +
      (tvParams M).T * (tvParams M).trialBits := rfl

private theorem tvP_hIdx (M : ℕ) :
    (tvParams M).hIdx = Nat.clog 2 (2 + (tvParams M).a + (tvParams M).D + 2) := rfl

private theorem tvP_wT (M : ℕ) : (tvParams M).wT = 32 * Nat.clog 2 (M + 2) := rfl

private theorem tvP_rPref (M : ℕ) :
    (tvParams M).rPrefLen = (tvParams M).wT + (tvParams M).wH := rfl

private theorem tvP_tbl (M : ℕ) :
    (tvParams M).tblEntries = ((tvParams M).D + 1) * ((tvParams M).wT + (tvParams M).wH) := rfl

private theorem tvP_jBlk (M : ℕ) : (tvParams M).jBlkBits = Nat.clog 2 ((tvParams M).D + 2) :=
  rfl

private theorem tvP_tPos (M : ℕ) :
    (tvParams M).tPosBits = Nat.clog 2 ((tvParams M).wT + (tvParams M).wH + 2) := rfl

private theorem tvP_dens (M : ℕ) :
    (tvParams M).densBits = Nat.clog 2 (128 * M * M * M * M + 2) := rfl

private theorem tvP_irred (M : ℕ) : (tvParams M).irred = findIrredF2 (tvParams M).m := by
  dsimp only [tvParams]

private theorem tvP_trial (M : ℕ) :
    (tvParams M).trialBits = (2 * (tvParams M).b + 2) * (tvParams M).m := rfl

/-! ### Base facts -/

private theorem tvB_core (h : TvArithHyp M W) :
    1 ≤ (tvParams M).m ∧ 1 ≤ (tvParams M).b ∧ 1 ≤ (tvParams M).J ∧
    1 + (tvParams M).n + (tvParams M).J * (tvParams M).recBits ≤ M ∧
    (tvParams M).a = ((tvParams M).b + 1) * (tvParams M).m := by
  have hv := h.hv
  unfold tvValid at hv
  exact ⟨hv.2.1, hv.2.2.2.1, hv.2.2.1, hv.1, hv.2.2.2.2.2⟩

private theorem tvB_aQ (h : TvArithHyp M W) :
    (tvParams M).a * 2 ^ (tvParams M).logQ ≤ M ∧
    (tvParams M).T * (tvParams M).trialBits ≤ M ∧ (tvParams M).rPrefLen ≤ M := by
  obtain ⟨-, -, hJ, hrec, -⟩ := tvB_core h
  have h1 : (tvParams M).recBits ≤ (tvParams M).J * (tvParams M).recBits :=
    Nat.le_mul_of_pos_left _ hJ
  have h2 := tvP_rec M
  rw [tvP_Q] at h2
  omega

private theorem tvB_Q (M : ℕ) : (tvParams M).a + 2 ≤ 2 ^ (tvParams M).logQ :=
  (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (tvP_logQ M))

private theorem tvB_boot (h : TvArithHyp M W) (k : ℕ) (hk : 2 ^ k < M + 2) :
    6400 * ((k + 1) * (k + 1)) ≤ M := by
  obtain ⟨hm1, hb1, -, -, ha⟩ := tvB_core h
  obtain ⟨haQ, -⟩ := tvB_aQ h
  have hL : k < Nat.clog 2 (M + 2) := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 hk
  have hm := tvP_m M
  have h2m : 2 * (tvParams M).m ≤ (tvParams M).a := by
    rw [ha]; exact Nat.mul_le_mul_right _ (by omega)
  have hQ := tvB_Q M
  have h80 : 80 * (k + 1) ≤ (tvParams M).a := by omega
  have h3 : (80 * (k + 1)) * (80 * (k + 1)) ≤ (tvParams M).a * 2 ^ (tvParams M).logQ :=
    Nat.mul_le_mul h80 (by omega)
  linarith

private theorem tvB_N (h : TvArithHyp M W) : 2 ^ 21 ≤ M + 2 := by
  have h0 := tvB_boot h 0 (by rw [pow_zero]; omega)
  have h1 := tvB_boot h 12 (by norm_num; omega)
  have h2 := tvB_boot h 20 (by norm_num; omega)
  norm_num at h2 ⊢
  omega

private theorem tvB_hIdx (haM : (tvParams M).a ≤ M) :
    (tvParams M).hIdx ≤ 2 * Nat.clog 2 (M + 2) + 1 := by
  rw [tvP_hIdx]
  apply Nat.clog_le_of_le_pow
  have hNL : M + 2 ≤ 2 ^ Nat.clog 2 (M + 2) := Nat.le_pow_clog (by norm_num) _
  have hsq : (M + 2) * (M + 2) ≤ 2 ^ Nat.clog 2 (M + 2) * 2 ^ Nat.clog 2 (M + 2) :=
    Nat.mul_le_mul hNL hNL
  have he : 2 ^ (2 * Nat.clog 2 (M + 2) + 1) =
      2 * (2 ^ Nat.clog 2 (M + 2) * 2 ^ Nat.clog 2 (M + 2)) := by ring
  rw [he, tvP_D]
  nlinarith

/-- Bundled base facts about `tvParams M`. -/
private structure TvB (M : ℕ) : Prop where
  hN : 2 ^ 21 ≤ M + 2
  hL1 : 1 ≤ Nat.clog 2 (M + 2)
  hLN : 2 ^ Nat.clog 2 (M + 2) < 2 * (M + 2)
  hmpos : 1 ≤ (tvParams M).m
  hmM : (tvParams M).m ≤ M
  hbM : (tvParams M).b ≤ M
  haM : (tvParams M).a ≤ M
  hlogQ1 : 1 ≤ (tvParams M).logQ
  hQM : 2 ^ (tvParams M).logQ ≤ M
  hlogQM : (tvParams M).logQ ≤ M
  hTM : (tvParams M).T ≤ M
  hwT : (tvParams M).wT ≤ M
  hrPref : (tvParams M).rPrefLen ≤ M
  hhIdx : (tvParams M).hIdx ≤ 2 * Nat.clog 2 (M + 2) + 1
  hhIdxM : (tvParams M).hIdx ≤ M

private theorem tvB (h : TvArithHyp M W) : TvB M := by
  obtain ⟨hm1, hb1, -, -, ha⟩ := tvB_core h
  obtain ⟨haQ, hTt, hrP⟩ := tvB_aQ h
  have hN := tvB_N h
  have hL1 : 1 ≤ Nat.clog 2 (M + 2) := Nat.clog_pos (by norm_num) (by omega)
  have hm := tvP_m M
  have hQ := tvB_Q M
  have hba : (tvParams M).b + 1 ≤ (tvParams M).a := by
    rw [ha]; exact Nat.le_mul_of_pos_right _ hm1
  have hma : (tvParams M).m ≤ (tvParams M).a := by
    rw [ha]; exact Nat.le_mul_of_pos_left _ (by omega)
  have haM : (tvParams M).a ≤ M :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) haQ
  have hQM : 2 ^ (tvParams M).logQ ≤ M := le_trans (Nat.le_mul_of_pos_left _ (by omega)) haQ
  have hlogQ1 : 1 ≤ (tvParams M).logQ :=
    le_trans (Nat.clog_pos (by norm_num) (by omega)) (tvP_logQ M)
  have hlogQ : (tvParams M).logQ < 2 ^ (tvParams M).logQ := Nat.lt_two_pow_self
  have htr : 1 ≤ (tvParams M).trialBits := by
    rw [tvP_trial]; exact Nat.mul_pos (by omega) hm1
  have hTM : (tvParams M).T ≤ M := le_trans (Nat.le_mul_of_pos_right _ htr) hTt
  have hwT : (tvParams M).wT ≤ M := by have := tvP_rPref M; omega
  have hhIdx := tvB_hIdx haM
  exact { hN, hL1, hLN := pow_clog_lt (by omega), hmpos := hm1, hmM := by omega,
          hbM := by omega, haM, hlogQ1, hQM, hlogQM := by omega, hTM, hwT, hrPref := hrP,
          hhIdx, hhIdxM := by omega }

private theorem tvq_le (B : TvB M) : 2 ^ (tvParams M).m ≤ (M + 2) ^ 42 := by
  rw [tvP_m]
  exact q_le_gen B.hN B.hLN

private theorem tvdens_le (B : TvB M) : 2 ^ (tvParams M).densBits ≤ (M + 2) ^ 6 := by
  rw [tvP_dens]
  exact (pow_clog_lt (by omega)).le.trans (dens_gen B.hN (by omega))

private theorem tvw_le (B : TvB M) : (tvParams M).wT + (tvParams M).wH ≤ M + 2 := by
  have := B.hrPref
  rw [tvP_rPref] at this
  omega

/-! ### `BStarParams.Valid` ingredients -/

theorem tvA_m_pos (h : TvArithHyp M W) : 1 ≤ (tvParams M).m :=
  (tvB_core h).1

theorem tvA_irred (h : TvArithHyp M W) :
    2 ^ (tvParams M).m ≤ (tvParams M).irred ∧ (tvParams M).irred < 2 ^ ((tvParams M).m + 1) := by
  rw [tvP_irred]
  exact findIrredF2_bounds (tvA_m_pos h)

theorem tvA_m_W (h : TvArithHyp M W) : 2 * (tvParams M).m + 1 < W := by
  have B := tvB h
  have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (show 1 < M + 2 by omega)
  have h2 := w_of_pow h.hW h1.le
  have h3 : 20 < Nat.clog 2 (M + 2) :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (lt_of_lt_of_le (by norm_num) B.hN)
  simp only [Nat.pred_eq_sub_one] at h2
  rw [tvP_m]
  omega

theorem tvA_irredQ (h : TvArithHyp M W) :
    2 ^ (tvParams M).logQ ≤ (tvParams M).irredQ ∧
      (tvParams M).irredQ < 2 ^ ((tvParams M).logQ + 1) :=
  findIrredF2_bounds (tvB h).hlogQ1

theorem tvA_a_le_Q (h : TvArithHyp M W) : (tvParams M).a ≤ 2 ^ (tvParams M).logQ := by
  have _hm := tvA_m_pos h
  have := tvB_Q M
  omega

theorem tvA_logQ_W (h : TvArithHyp M W) : 2 * (tvParams M).logQ + 1 < W := by
  have B := tvB h
  have h1 := w_of_pow h.hW (le2 B.hQM)
  have := B.hlogQ1
  omega

theorem tvA_31_W (h : TvArithHyp M W) : 31 < W := by
  have h1 := w_of_pow (k := 1) h.hW (by omega)
  omega

theorem tvA_hIdx (h : TvArithHyp M W) :
    2 ^ (tvParams M).hIdx < 2 ^ W ∧
    2 * (tvParams M).hIdx + 2 ^ (tvParams M).hIdx * (2 * (tvParams M).hIdx + 4) < 2 ^ W ∧
    2 + (tvParams M).a + 2 ^ (tvParams M).hIdx < 2 ^ W := by
  have B := tvB h
  exact hIdx_gen B.hN h.hW B.hLN B.hhIdx (le2 B.hhIdxM) (le2 B.haM)

theorem tvA_D (h : TvArithHyp M W) :
    (tvParams M).D < 2 ^ W ∧ 2 + (tvParams M).a + (tvParams M).D < 2 ^ W ∧
      (tvParams M).tblEntries < 2 ^ W := by
  have B := tvB h
  rw [tvP_tbl, tvP_D]
  exact D_gen B.hN h.hW (le2 B.haM) (tvw_le B)

/-- Record layout: stage record `j` (with its trial block) lies inside the instance. -/
theorem tvA_layout (h : TvArithHyp M W) {j : ℕ} (hj : j < (tvParams M).J) :
    tvRecBase (tvParams M) j + (tvParams M).recBits ≤ M ∧
    tvT0 (tvParams M) j + (tvParams M).T * (tvParams M).trialBits ≤ M ∧
    tvA0 (tvParams M) j + (tvParams M).a * (tvParams M).Q ≤ M := by
  obtain ⟨-, -, -, hrec, -⟩ := tvB_core h
  have hJ : (j + 1) * (tvParams M).recBits ≤ (tvParams M).J * (tvParams M).recBits :=
    Nat.mul_le_mul_right _ hj
  have hs := add_one_mul j (tvParams M).recBits
  have hr := tvP_rec M
  unfold tvT0 tvD0 tvA0 tvCOff tvRecBase
  omega

/-- Bit widths read with `readBEData` fit in a word. -/
theorem tvA_widths (h : TvArithHyp M W) :
    2 ^ (tvParams M).jBlkBits < 2 ^ W ∧ 2 ^ (tvParams M).tPosBits < 2 ^ W ∧
      2 ^ (tvParams M).densBits < 2 ^ W ∧ 2 * M + 2 < 2 ^ W := by
  have B := tvB h
  have hN2 : 2 ≤ M + 2 := by omega
  refine ⟨ltW 3 hN2 h.hW (by norm_num) ?_, ltW 2 hN2 h.hW (by norm_num) ?_,
    ltW 6 hN2 h.hW (by norm_num) (tvdens_le B), ltW 2 hN2 h.hW (by norm_num) ?_⟩
  · rw [tvP_jBlk]
    refine (pow_clog_lt (by omega)).le.trans ?_
    rw [tvP_D]
    exact cube_gen B.hN
  · rw [tvP_tPos]
    exact (pow_clog_lt (by omega)).le.trans (sq_gen B.hN (tvw_le B))
  · exact le_trans (by omega) (sq_gen B.hN (x := M) (by omega))

/-! ### `T3Params.Valid` ingredients (`q = 2 ^ m`, `degBound = 2 * b`) -/

theorem tvA_q (h : TvArithHyp M W) :
    let p := tvParams M
    let q := 2 ^ p.m
    2 * q < 2 ^ W ∧ q * q < 2 ^ W ∧ q * q * (1 + p.D) < 2 ^ W ∧
    128 * M ^ 4 * (q * q) + q * q < 2 ^ W ∧
    q * q * 2 ^ p.densBits < 2 ^ W ∧
    2 * M ^ 4 * (q * q) < 2 ^ W ∧
    2 * p.b < 2 ^ W ∧ 2 * p.b + 1 + 2 * p.b < 2 ^ W ∧
    (2 * p.b + 1) * p.m + q * q * (1 + p.D) < 2 ^ W ∧
    p.T * ((2 * p.b + 1) * p.m + q * q * (1 + p.D)) < 2 ^ W ∧
    2 * p.T < 2 ^ W ∧ 2 ^ p.m < 2 ^ W := by
  have B := tvB h
  dsimp only
  exact q_gen B.hN h.hW (by omega) (tvq_le B) (le2 B.hbM) (le2 B.hmM) (tvP_D M) (le2 B.hTM)
    (tvdens_le B)

/-- Witness-window bound used for the `wOff` precondition of `checkT3Majority`. -/
theorem tvA_wwin (h : TvArithHyp M W) :
    let p := tvParams M
    p.T + p.T * ((2 * p.b + 1) * p.m + 2 ^ p.m * 2 ^ p.m * (1 + p.D)) + 2 * p.hIdx ≤
      (M + 2) ^ 100 := by
  have B := tvB h
  dsimp only
  have hN := B.hN
  have hE := E_gen hN (le2 B.hbM) (le2 B.hmM) (tvq_le B) (tvP_D M)
  have hT := le2 B.hTM
  have hh := le2 B.hhIdxM
  have h1 := Nat.mul_le_mul hT hE
  linarith [pjump hN 1 100, pjump hN 88 100, Nat.zero_le ((M + 2) ^ 100)]

/-! ### Cost caps (`csCap = (M + 2) ^ 10`, `ttCap = (M + 2) ^ 100`, `tmCap = (M + 2) ^ 104`) -/

theorem tvA_caps_W (h : TvArithHyp M W) :
    (M + 2) ^ 10 < 2 ^ W ∧ (M + 2) ^ 100 < 2 ^ W ∧ (M + 2) ^ 104 < 2 ^ W := by
  have hN2 : 2 ≤ M + 2 := by omega
  exact ⟨ltW 10 hN2 h.hW (by norm_num) le_rfl, ltW 100 hN2 h.hW (by norm_num) le_rfl,
    ltW 104 hN2 h.hW (by norm_num) le_rfl⟩

theorem tvA_cs (h : TvArithHyp M W) :
    let p := tvParams M
    csMem p.m p.a p.b p.D p.hIdx p.logQ p.wT ≤ (M + 2) ^ 10 ∧
    csTime p.m p.a p.b p.D p.hIdx p.logQ p.wT ≤ (M + 2) ^ 10 := by
  have B := tvB h
  dsimp only
  exact ⟨csMem_le B.hN (le2 B.hmM) (le2 B.haM) (le2 B.hbM) (tvP_D M).le (le2 B.hhIdxM)
      (le2 B.hlogQM) (le2 B.hwT),
    csTime_le B.hN (le2 B.hmM) (le2 B.haM) (le2 B.hbM) (tvP_D M).le (le2 B.hhIdxM)
      (le2 B.hlogQM) (le2 B.hwT)⟩

theorem tvA_tt (h : TvArithHyp M W) :
    let p := tvParams M
    ttMem p.b (2 * p.b) p.m (2 ^ p.m) ((M + 2) ^ 10) ≤ (M + 2) ^ 100 ∧
    ttTime p.b (2 * p.b) p.m (2 ^ p.m) ((M + 2) ^ 10) ≤ (M + 2) ^ 100 := by
  have B := tvB h
  dsimp only
  exact ⟨ttMem_le B.hN (le2 B.hbM) (le2 B.hmM) (tvq_le B),
    ttTime_le B.hN (le2 B.hbM) (le2 B.hmM) (tvq_le B)⟩

theorem tvA_tm (h : TvArithHyp M W) :
    let p := tvParams M
    tmMem p.T ((M + 2) ^ 100) ≤ (M + 2) ^ 104 ∧
    tmTime p.T ((M + 2) ^ 100) ≤ (M + 2) ^ 104 := by
  have B := tvB h
  dsimp only
  exact ⟨tmMem_le B.hN (le2 B.hTM), tmTime_le B.hN (le2 B.hTM)⟩

end Arith

/-! ## Heap layouts -/

section Layout

/-- Stored-table heap layout: exactly the table part of `BStarBaseMemOk`. -/
def TblMemOk (cfg : MiniCfg) (mem : List ℕ) (offPtr lenPtr entries : ℕ)
    (tbl : Array (Array Bool)) : Prop :=
  offPtr + entries < 2 ^ cfg.W ∧ lenPtr + entries < 2 ^ cfg.W ∧
  (∀ e, e < entries →
    offPtr + e < mem.length ∧ offPtr + e ≠ cfg.M ∧
    lenPtr + e < mem.length ∧ lenPtr + e ≠ cfg.M ∧
    mem.getD (lenPtr + e) 0 = (tbl.getD e #[]).size ∧
    mem.getD (offPtr + e) 0 + (tbl.getD e #[]).size < 2 ^ cfg.W) ∧
  (∀ e, e < entries → ∀ pat, pat < (tbl.getD e #[]).size →
    let off := mem.getD (offPtr + e) 0
    off + pat < mem.length ∧ off + pat ≠ cfg.M ∧
    mem.getD (off + pat) 0 = if (tbl.getD e #[]).getD pat false then 1 else 0)

theorem tblMemOk_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {offPtr lenPtr entries : ℕ} {tbl : Array (Array Bool)}
    (hfr : MemFrame cfg.M Mut s1 s2) (hdisj : ∀ x, x < s1.mem.length → ¬ Mut x)
    (hm : TblMemOk cfg s1.mem offPtr lenPtr entries tbl) :
    TblMemOk cfg s2.mem offPtr lenPtr entries tbl := by
  rcases hm with ⟨htoW, htlW, htbl, hpat⟩
  have heq : ∀ x, x < s1.mem.length → x ≠ cfg.M → s2.mem.getD x 0 = s1.mem.getD x 0 :=
    fun x hx hM => by
      rw [List.getD_eq_getElem?_getD, hfr.2 x hx (hdisj x hx) hM,
        ← List.getD_eq_getElem?_getD]
  refine ⟨htoW, htlW, fun e he => ?_, fun e he q hq => ?_⟩
  · have h := htbl e he
    refine ⟨lt_of_lt_of_le h.1 hfr.1, h.2.1, lt_of_lt_of_le h.2.2.1 hfr.1, h.2.2.2.1, ?_, ?_⟩
    · rw [heq _ h.2.2.1 h.2.2.2.1]; exact h.2.2.2.2.1
    · rw [heq _ h.1 h.2.1]; exact h.2.2.2.2.2
  · have hte := htbl e he
    have hp0 := hpat e he q hq
    have hoff : s2.mem.getD (offPtr + e) 0 = s1.mem.getD (offPtr + e) 0 := heq _ hte.1 hte.2.1
    dsimp only at hp0 ⊢
    rw [hoff]
    refine ⟨lt_of_lt_of_le hp0.1 hfr.1, hp0.2.1, ?_⟩
    rw [heq _ hp0.1 hp0.2.1]; exact hp0.2.2

theorem tblMemOk_frameFalse {cfg : MiniCfg} {s1 s2 : MiniState}
    {offPtr lenPtr entries : ℕ} {tbl : Array (Array Bool)}
    (hfr : MemFrame cfg.M (fun _ => False) s1 s2)
    (hm : TblMemOk cfg s1.mem offPtr lenPtr entries tbl) :
    TblMemOk cfg s2.mem offPtr lenPtr entries tbl :=
  tblMemOk_frame hfr (fun _ _ h => h) hm

/-- Query-point buffer: `mem[xPtPtr .. xPtPtr + p.b)` stores `xPt`, each entry `< 2 ^ p.m`. -/
def XPtMemOk (cfg : MiniCfg) (mem : List ℕ) (xPtPtr : ℕ) (p : TVParams) (xPt : ℕ → ℕ) :
    Prop :=
  xPtPtr + p.b < 2 ^ cfg.W ∧
  ∀ idx, idx < p.b → xPtPtr + idx < mem.length ∧ xPtPtr + idx ≠ cfg.M ∧
    mem.getD (xPtPtr + idx) 0 = xPt idx ∧ xPt idx < 2 ^ p.m

theorem xPtMemOk_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {xPtPtr : ℕ} {p : TVParams} {xPt : ℕ → ℕ}
    (hfr : MemFrame cfg.M Mut s1 s2) (hdisj : ∀ x, x < s1.mem.length → ¬ Mut x)
    (hm : XPtMemOk cfg s1.mem xPtPtr p xPt) : XPtMemOk cfg s2.mem xPtPtr p xPt := by
  refine ⟨hm.1, fun idx hidx => ?_⟩
  obtain ⟨hlt, hne, hv, hb⟩ := hm.2 idx hidx
  refine ⟨lt_of_lt_of_le hlt hfr.1, hne, ?_, hb⟩
  rw [List.getD_eq_getElem?_getD, hfr.2 _ hlt (hdisj _ hlt) hne, ← List.getD_eq_getElem?_getD]
  exact hv

end Layout

/-! ## Stage records -/

section Records

/-- The instance bits as a `Fin cfg.M`-indexed vector. -/
def tvDataX (cfg : MiniCfg) (dataBits : ℕ → Bool) : Fin cfg.M → Bool := fun i => dataBits i.1

/-- The witness as a list (`cfg.wLen` bits of `witBits`). -/
def tvWitList (cfg : MiniCfg) (witBits : ℕ → Bool) : List Bool :=
  List.ofFn (fun i : Fin cfg.wLen => witBits i.1)

theorem tvWf_tvWitList (cfg : MiniCfg) (witBits : ℕ → Bool) :
    tvWf (tvWitList cfg witBits) = fun i => if i < cfg.wLen then witBits i else false := by
  funext i
  simp only [tvWf, tvWitList, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : i < cfg.wLen <;> simp [h]

/-- Cost caps passed to `checkT3Majority` and its callees. -/
def tvCsCap (M : ℕ) : ℕ := (M + 2) ^ 10
def tvTtCap (M : ℕ) : ℕ := (M + 2) ^ 100
def tvTmCap (M : ℕ) : ℕ := (M + 2) ^ 104

/-- `BStarParams` record of stage `j` (table pointers `offPtr`, `lenPtr`). -/
def tvStageBP {M : ℕ} (p : TVParams) (x : Fin M → Bool) (j offPtr lenPtr : ℕ) : BStarParams where
  irred := p.irred
  m := p.m
  irredQ := p.irredQ
  logQ := p.logQ
  hIdx := p.hIdx
  D := p.D
  a := p.a
  wT := p.wT
  wH := p.wH
  Q := p.Q
  jBlk := readFinBE x p.jBlkBits (tvRecBase p j)
  tPos := readFinBE x p.tPosBits (tvRecBase p j + p.jBlkBits)
  cBit := readFinBE x 1 (tvCOff p j)
  rp0 := tvCOff p j + 1
  a0 := tvA0 p j
  tblOffPtr := offPtr
  tblLenPtr := lenPtr
  tblEntries := p.tblEntries

/-- `T3Params` record of stage `j` (`degBound = 2 * b`, `q = 2 ^ m`, polynomial caps). -/
def tvStageTP (M : ℕ) (p : TVParams) (x : Fin M → Bool) (j : ℕ) : T3Params where
  b := p.b
  degBound := 2 * p.b
  T := p.T
  q := 2 ^ p.m
  densInt := readFinBE x p.densBits (tvD0 p j)
  t0 := tvT0 p j
  trialBits := p.trialBits
  coeffBits := (2 * p.b + 1) * p.m
  trialStride := (2 * p.b + 1) * p.m + 2 ^ p.m * 2 ^ p.m * (1 + p.D)
  csMemCap := tvCsCap M
  csTimeCap := tvCsCap M
  ttMemCap := tvTtCap M
  ttTimeCap := tvTtCap M

theorem tc_readBigEndian_congr (len : ℕ) {f g : ℕ → Bool} (off : ℕ)
    (h : ∀ i, i < len → f (off + i) = g (off + i)) :
    readBigEndian len f off = readBigEndian len g off := by
  induction len generalizing off with
  | zero => rfl
  | succ n ih =>
    have h0 : f off = g off := by simpa using h 0 (by omega)
    have ht : readBigEndian n f (off + 1) = readBigEndian n g (off + 1) :=
      ih (off + 1) fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show off + (i + 1) = off + 1 + i by omega] at this
    simp only [readBigEndian, h0, ht]

theorem readFinBE_tvDataX_eq_slice (cfg : MiniCfg) (dataBits : ℕ → Bool) (len off : ℕ) :
    readFinBE (tvDataX cfg dataBits) len off =
      readBigEndian len (fun i => if i < cfg.M then dataBits (0 + i) else false) off := by
  unfold readFinBE
  congr 1
  funext i
  by_cases h : i < cfg.M <;> simp [h, tvDataX]

theorem readFinBE_tvDataX_eq (cfg : MiniCfg) (dataBits : ℕ → Bool) {len off : ℕ}
    (h : off + len ≤ cfg.M) :
    readFinBE (tvDataX cfg dataBits) len off = readBigEndian len dataBits off := by
  unfold readFinBE
  refine tc_readBigEndian_congr len off fun i hi => ?_
  have : off + i < cfg.M := by omega
  simp [this, tvDataX]

theorem tvX_tvDataX (cfg : MiniCfg) (dataBits : ℕ → Bool) {i : ℕ} (h : i < cfg.M) :
    tvX (tvDataX cfg dataBits) i = dataBits i := by
  simp [tvX, h, tvDataX]

theorem readFinBE_one {k : ℕ} (x : Fin k → Bool) (off : ℕ) :
    readFinBE x 1 off = if tvX x off then 1 else 0 := by
  have h : readFinBE x 1 off =
      (if (if hi : off < k then x ⟨off, hi⟩ else false) then 2 ^ 0 else 0) + 0 := rfl
  rw [h]
  unfold tvX
  generalize (if hi : off < k then x ⟨off, hi⟩ else false) = c
  cases c <;> rfl

theorem decide_readFinBE_one {k : ℕ} (x : Fin k → Bool) (off : ℕ) :
    decide (readFinBE x 1 off = 1) = tvX x off := by
  rw [readFinBE_one]; cases tvX x off <;> simp

/-- Layout facts used by the `t3StageParam` bridge. -/
structure TvLayoutOk (M : ℕ) (p : TVParams) (j : ℕ) : Prop where
  hA0 : tvA0 p j + p.a * p.Q ≤ M
  hT0 : tvT0 p j + p.T * p.trialBits ≤ M
  hTB : p.trialBits = (2 * p.b + 2) * p.m
  hRP : p.rPrefLen = p.wT + p.wH

theorem t3StageParam_tvStage (cfg : MiniCfg) (dataBits : ℕ → Bool) (p : TVParams)
    (j offPtr lenPtr : ℕ) (hl : TvLayoutOk cfg.M p j) :
    t3StageParam dataBits (tvStageBP p (tvDataX cfg dataBits) j offPtr lenPtr)
        (tvStageTP cfg.M p (tvDataX cfg dataBits) j) =
      tvReadStageParam cfg.M (tvDataX cfg dataBits) p j := by
  have hA0 := hl.hA0
  have hT0 := hl.hT0
  have hTB := hl.hTB
  unfold t3StageParam tvReadStageParam
  congr 1
  · exact decide_readFinBE_one _ _
  · funext q
    have hq : q.1 < p.rPrefLen := by have := q.2; rw [hl.hRP]; exact this
    have hlt : tvCOff p j + 1 + q.1 < cfg.M := by
      have : tvA0 p j = tvCOff p j + 1 + p.rPrefLen := rfl
      omega
    exact (tvX_tvDataX cfg dataBits hlt).symm
  · funext r col
    have hr : r.1 < p.a := r.2
    have hc : col.1 < p.Q := col.2
    have hrq : r.1 * p.Q + col.1 < p.a * p.Q := by
      have h1 : r.1 * p.Q + col.1 < r.1 * p.Q + p.Q := by omega
      have h2 : r.1 * p.Q + p.Q ≤ p.a * p.Q := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
      omega
    have hlt : tvA0 p j + (r.1 * p.Q + col.1) < cfg.M := by omega
    rw [tvX_tvDataX cfg dataBits hlt]
    simp only [tvStageBP, Nat.add_assoc]
  · funext t
    have ht : t.1 < p.T := t.2
    have hoff : tvT0 p j + t.1 * p.trialBits + p.trialBits ≤ cfg.M := by
      have : t.1 * p.trialBits + p.trialBits ≤ p.T * p.trialBits := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
      omega
    simp only [tvTrial, tvStageTP, tvStageBP]
    have hm0 : ∀ k, k + 1 ≤ 2 * p.b + 2 →
        readFinBE (tvDataX cfg dataBits) p.m (tvT0 p j + t.1 * p.trialBits + k * p.m) =
          readBigEndian p.m dataBits (tvT0 p j + t.1 * p.trialBits + k * p.m) := by
      intro k hk
      refine readFinBE_tvDataX_eq cfg dataBits ?_
      have : k * p.m + p.m ≤ (2 * p.b + 2) * p.m := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
      have : k * p.m + p.m ≤ p.trialBits := by rw [hTB]; exact this
      omega
    have e0 := hm0 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at e0
    refine Prod.ext e0.symm (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext idx
      have hidx : idx.1 < p.b := idx.2
      have e := hm0 (1 + idx.1) (by omega)
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at e
      exact e.symm
    · funext idx
      have hidx : idx.1 < p.b := idx.2
      have e := hm0 (p.b + 1 + idx.1) (by omega)
      rw [Nat.add_mul (p.b + 1), ← Nat.add_assoc] at e
      exact e.symm
    · exact (hm0 (2 * p.b + 1) (by omega)).symm

/-- `tvCert` is `checkT3MajorityCert` with the stage records' parameters. -/
theorem tvCert_eq_cert (M : ℕ) (p : TVParams) (ha : p.a = (p.b + 1) * p.m)
    (prm : StageAuditParam p.D p.a p.wT p.wH p.Q p.T p.b) (tbl : Array (Array Bool))
    (wf : ℕ → Bool) (off : ℕ) (xPt : Fin p.b → ℕ) (rep : ℕ) :
    tvCert M p prm tbl wf off xPt rep =
      checkT3MajorityCert p.irred p.m p.irredQ p.logQ M (2 * p.b) p.hIdx ha prm tbl wf off xPt
        rep := by
  simp only [tvCert, dif_pos ha]

end Records

/-! ## Arithmetic facts and record validity -/

section Validity

/-- Arithmetic facts about `p = tvParams M` (discharged from `TvArithHyp M W`). -/
structure TvFacts (M W : ℕ) (p : TVParams) : Prop where
  mpos : 1 ≤ p.m
  irred : 2 ^ p.m ≤ p.irred ∧ p.irred < 2 ^ (p.m + 1)
  mW : 2 * p.m + 1 < W
  irredQ : 2 ^ p.logQ ≤ p.irredQ ∧ p.irredQ < 2 ^ (p.logQ + 1)
  aQ : p.a ≤ 2 ^ p.logQ
  logQW : 2 * p.logQ + 1 < W
  w31 : 31 < W
  hIdx : 2 ^ p.hIdx < 2 ^ W ∧ 2 * p.hIdx + 2 ^ p.hIdx * (2 * p.hIdx + 4) < 2 ^ W ∧
    2 + p.a + 2 ^ p.hIdx < 2 ^ W
  hD : p.D < 2 ^ W ∧ 2 + p.a + p.D < 2 ^ W ∧ p.tblEntries < 2 ^ W
  layout : ∀ j, j < p.J → tvRecBase p j + p.recBits ≤ M ∧ tvT0 p j + p.T * p.trialBits ≤ M ∧
    tvA0 p j + p.a * p.Q ≤ M
  widths : 2 ^ p.jBlkBits < 2 ^ W ∧ 2 ^ p.tPosBits < 2 ^ W ∧ 2 ^ p.densBits < 2 ^ W ∧
    2 * M + 2 < 2 ^ W
  hq : 2 * 2 ^ p.m < 2 ^ W ∧ 2 ^ p.m * 2 ^ p.m < 2 ^ W ∧
    2 ^ p.m * 2 ^ p.m * (1 + p.D) < 2 ^ W ∧
    128 * M ^ 4 * (2 ^ p.m * 2 ^ p.m) + 2 ^ p.m * 2 ^ p.m < 2 ^ W ∧
    2 ^ p.m * 2 ^ p.m * 2 ^ p.densBits < 2 ^ W ∧
    2 * M ^ 4 * (2 ^ p.m * 2 ^ p.m) < 2 ^ W ∧
    2 * p.b < 2 ^ W ∧ 2 * p.b + 1 + 2 * p.b < 2 ^ W ∧
    (2 * p.b + 1) * p.m + 2 ^ p.m * 2 ^ p.m * (1 + p.D) < 2 ^ W ∧
    p.T * ((2 * p.b + 1) * p.m + 2 ^ p.m * 2 ^ p.m * (1 + p.D)) < 2 ^ W ∧
    2 * p.T < 2 ^ W ∧ 2 ^ p.m < 2 ^ W
  wwin : p.T + p.T * ((2 * p.b + 1) * p.m + 2 ^ p.m * 2 ^ p.m * (1 + p.D)) + 2 * p.hIdx ≤
    (M + 2) ^ 100
  capsW : (M + 2) ^ 10 < 2 ^ W ∧ (M + 2) ^ 100 < 2 ^ W ∧ (M + 2) ^ 104 < 2 ^ W
  cs : csMem p.m p.a p.b p.D p.hIdx p.logQ p.wT ≤ (M + 2) ^ 10 ∧
    csTime p.m p.a p.b p.D p.hIdx p.logQ p.wT ≤ (M + 2) ^ 10
  tt : ttMem p.b (2 * p.b) p.m (2 ^ p.m) ((M + 2) ^ 10) ≤ (M + 2) ^ 100 ∧
    ttTime p.b (2 * p.b) p.m (2 ^ p.m) ((M + 2) ^ 10) ≤ (M + 2) ^ 100
  tm : tmMem p.T ((M + 2) ^ 100) ≤ (M + 2) ^ 104 ∧ tmTime p.T ((M + 2) ^ 100) ≤ (M + 2) ^ 104

/-- Definitional shape facts of `tvParams`. -/
structure TvShape (p : TVParams) : Prop where
  tblE : p.tblEntries = (p.D + 1) * (p.wT + p.wH)
  wH : p.wH = 2 * p.m + 1
  Q : p.Q = 2 ^ p.logQ
  rPref : p.rPrefLen = p.wT + p.wH
  trialBits : p.trialBits = (2 * p.b + 2) * p.m

theorem tvShape_tvParams (M : ℕ) : TvShape (tvParams M) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem tvFacts_of_hyp {M W : ℕ} (h : TvArithHyp M W) : TvFacts M W (tvParams M) :=
  ⟨tvA_m_pos h, tvA_irred h, tvA_m_W h, tvA_irredQ h, tvA_a_le_Q h, tvA_logQ_W h, tvA_31_W h,
    tvA_hIdx h, tvA_D h, fun _ hj => tvA_layout h hj, tvA_widths h, tvA_q h, tvA_wwin h,
    tvA_caps_W h, tvA_cs h, tvA_tt h, tvA_tm h⟩

theorem tvLayoutOk_of_facts {M W j : ℕ} {p : TVParams} (hf : TvFacts M W p) (hs : TvShape p)
    (hj : j < p.J) : TvLayoutOk M p j :=
  ⟨(hf.layout j hj).2.2, (hf.layout j hj).2.1, hs.trialBits, hs.rPref⟩

/-- Stage-`j` range facts read from the instance (guaranteed by `tvParamsValid`). -/
def TvRangeOk (M : ℕ) (x : Fin M → Bool) (p : TVParams) (j : ℕ) : Prop :=
  readFinBE x p.jBlkBits (tvRecBase p j) < p.D + 1 ∧
    readFinBE x p.tPosBits (tvRecBase p j + p.jBlkBits) < p.wT + p.wH

theorem readFinBE_one_lt_two {k : ℕ} (x : Fin k → Bool) (off : ℕ) : readFinBE x 1 off < 2 := by
  rw [readFinBE_one]; split <;> omega

theorem readFinBE_lt_two_pow {k : ℕ} (x : Fin k → Bool) (len off : ℕ) :
    readFinBE x len off < 2 ^ len := by
  unfold readFinBE; exact readBigEndian_lt_two_pow _ _ _

theorem tvStageBP_valid (cfg : MiniCfg) {p : TVParams} (x : Fin cfg.M → Bool) {j : ℕ}
    (offPtr lenPtr : ℕ) (hf : TvFacts cfg.M cfg.W p) (hs : TvShape p) (hj : j < p.J)
    (hr : TvRangeOk cfg.M x p j) : (tvStageBP p x j offPtr lenPtr).Valid cfg := by
  have hl := hf.layout j hj
  have hcb := readFinBE_one_lt_two x (tvCOff p j)
  have hrp : tvA0 p j = tvCOff p j + 1 + p.rPrefLen := rfl
  have hrp2 := hs.rPref
  have hw := hs.wH
  exact ⟨hf.mpos, hf.irred.1, hf.irred.2, hf.mW, hf.irredQ.1, hf.irredQ.2, hf.aQ, hf.logQW,
    hf.w31, hf.hIdx.1, hf.hIdx.2.1, hf.hIdx.2.2, hf.hD.1, hf.hD.2.1, hs.tblE, hf.hD.2.2,
    by change 2 * p.m + 1 ≤ p.wH; omega, hs.Q, hr.1, hr.2, hcb,
    by change tvCOff p j + 1 + (p.wT + p.wH) ≤ cfg.M; omega, hl.2.2⟩

theorem tvStageTP_valid (cfg : MiniCfg) {p : TVParams} (x : Fin cfg.M → Bool) {j : ℕ}
    (offPtr lenPtr : ℕ) (hf : TvFacts cfg.M cfg.W p) (hs : TvShape p) (hv : tvValid cfg.M p)
    (hj : j < p.J) : (tvStageTP cfg.M p x j).Valid cfg (tvStageBP p x j offPtr lenPtr) := by
  have hl := hf.layout j hj
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := hf.hq
  have hdens := readFinBE_lt_two_pow x p.densBits (tvD0 p j)
  have q5' : 2 ^ p.m * 2 ^ p.m * readFinBE x p.densBits (tvD0 p j) < 2 ^ cfg.W :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hdens.le) q5
  exact ⟨hv.2.2.2.1, hv.ha, rfl, rfl, rfl, hs.trialBits, hl.2.1, q1, q2, q3, q4, q5', q6, q1,
    q7, q8, q9, q10, q11, q12, hf.capsW.1, hf.capsW.1, hf.capsW.2.1, hf.capsW.2.1⟩

theorem tvStage_capsValid (cfg : MiniCfg) {p : TVParams} (x : Fin cfg.M → Bool) {j : ℕ}
    (offPtr lenPtr : ℕ) (hf : TvFacts cfg.M cfg.W p) :
    (tvStageTP cfg.M p x j).CapsValid (tvStageBP p x j offPtr lenPtr) :=
  ⟨hf.cs.1, hf.cs.2, hf.tt.1, hf.tt.2⟩

end Validity

/-! ## Code -/

section Code

/-- Locals (`K = 16`): `0: P`, `1: j`, `2: offPtr`, `3: lenPtr`, `4: xPtPtr`, `5: wOff`,
`6: reply`, `7: base`, `8: cOff`, `9: jBlk`, `10: tPos`, `11: cBit`, `12: densInt`,
`13: bpPtr`, `14: tpPtr`, `15: result`.  `tcP i` loads slot `i` of the parameter record. -/
def tcP (i : ℕ) : MiniExpr 16 := .load (.bin .add (.var 0) (.const i))

/-- `(M + 2) ^ k` as an expression. -/
def tcNPow : ℕ → MiniExpr 16
  | 0 => .const 1
  | k + 1 => .bin .mul (tcNPow k) (.bin .add .dataLen (.const 2))

def tcBaseE : MiniExpr 16 :=
  .bin .add (.bin .add (.const 1) (tcP 0)) (.bin .mul (.var 1) (tcP 23))
def tcCOffE : MiniExpr 16 := .bin .add (.bin .add (.var 7) (tcP 15)) (tcP 16)
def tcRp0E : MiniExpr 16 := .bin .add (.var 8) (.const 1)
def tcA0E : MiniExpr 16 := .bin .add tcRp0E (tcP 17)
def tcD0E : MiniExpr 16 := .bin .add tcA0E (.bin .mul (tcP 8) (tcP 19))
def tcT0E : MiniExpr 16 := .bin .add tcD0E (tcP 21)
def tcQE : MiniExpr 16 := .bin .shl (.const 1) (tcP 3)
def tcCoeffE : MiniExpr 16 :=
  .bin .mul (.bin .add (.bin .mul (.const 2) (tcP 7)) (.const 1)) (tcP 3)
def tcStrideE : MiniExpr 16 :=
  .bin .add tcCoeffE (.bin .mul (.bin .mul tcQE tcQE) (.bin .add (.const 1) (tcP 10)))

def tcArgsJ : List (MiniExpr 16) := [tcP 15, .var 7, .const 0, .dataLen]
def tcArgsT : List (MiniExpr 16) := [tcP 16, .bin .add (.var 7) (tcP 15), .const 0, .dataLen]
def tcArgsC : List (MiniExpr 16) := [.const 1, .var 8, .const 0, .dataLen]
def tcArgsD : List (MiniExpr 16) := [tcP 21, tcD0E, .const 0, .dataLen]
def tcArgsTm : List (MiniExpr 16) :=
  [.var 13, .var 14, .var 4, .var 5, .var 6, tcNPow 104, tcNPow 104]

/-- Values of the 18 `BStarParams` slots. -/
def tcBpVals : List (MiniExpr 16) :=
  [tcP 24, tcP 3, tcP 25, tcP 18, tcP 11, tcP 10, tcP 8, tcP 12, tcP 13, tcP 19, .var 9, .var 10,
    .var 11, tcRp0E, tcA0E, .var 2, .var 3, tcP 14]

/-- Values of the 13 `T3Params` slots. -/
def tcTpVals : List (MiniExpr 16) :=
  [tcP 7, .bin .mul (.const 2) (tcP 7), tcP 20, tcQE, .var 12, tcT0E, tcP 22, tcCoeffE,
    tcStrideE, tcNPow 10, tcNPow 10, tcNPow 100, tcNPow 100]

def tcSetVar (i : Fin 16) (e : MiniExpr 16) : List MiniInstr :=
  seqMini (e.compile 0) (setLocalProg 0 i.1)

def tcCall (off : ℕ) (argEs : List (MiniExpr 16)) (i : Fin 16) : List MiniInstr :=
  seqMini (compileArgs 0 argEs) (seqMini [⟨.call, off⟩] (setLocalProg 0 i.1))

def tcAlloc (i : Fin 16) (n : ℕ) : List MiniInstr :=
  seqMini ((MiniExpr.const n : MiniExpr 16).compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 i.1))

def tcAddrE (ptrVar : Fin 16) (i : ℕ) : MiniExpr 16 := .bin .add (.var ptrVar) (.const i)

def tcStoreAt (ptrVar : Fin 16) (i : ℕ) (v : MiniExpr 16) : List MiniInstr :=
  seqMini ((tcAddrE ptrVar i).compile 0) (seqMini (v.compile 1) [⟨.store, 0⟩])

def tcStores (ptrVar : Fin 16) : ℕ → List (MiniExpr 16) → List MiniInstr
  | _, [] => []
  | i, v :: vs => seqMini (tcStoreAt ptrVar i v) (tcStores ptrVar (i + 1) vs)

def tcRet : List MiniInstr := seqMini ((MiniExpr.var 15 : MiniExpr 16).compile 0) freeFrameProg

def tvCertBody (beOff tmOff : ℕ) : List MiniInstr :=
  seqMini (tcSetVar 7 tcBaseE) (seqMini (tcSetVar 8 tcCOffE)
    (seqMini (tcCall beOff tcArgsJ 9) (seqMini (tcCall beOff tcArgsT 10)
    (seqMini (tcCall beOff tcArgsC 11) (seqMini (tcCall beOff tcArgsD 12)
    (seqMini (tcAlloc 13 18) (seqMini (tcAlloc 14 13)
    (seqMini (tcStores 13 0 tcBpVals) (seqMini (tcStores 14 0 tcTpVals)
    (seqMini (tcCall tmOff tcArgsTm 15) tcRet))))))))))

/-- `tvCert` stage-certificate subroutine; args `[P, j, offPtr, lenPtr, xPtPtr, wOff, reply]`.
`beOff` is the entry of `readBEDataSliceCode`, `tmOff` the entry of `checkT3MajorityCode`. -/
def tvCertCode (beOff tmOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 7 16) (tvCertBody beOff tmOff)

def tvCertBodyMem (M : ℕ) : ℕ := tvTmCap M + 1000 * (M + 2) + 20000
def tvCertBodyTime (M : ℕ) : ℕ := tvTmCap M + 1000 * (M + 2) + 20000
/-- Memory bound (`MemExtra`) of `tvCertCode`. -/
def tvCertMem (M : ℕ) : ℕ := 16 + 4 + 14 * 7 + tvCertBodyMem M
/-- Time bound (`TimeCost`) of `tvCertCode`. -/
def tvCertTime (M : ℕ) : ℕ := 2 + 6 * 7 + tvCertBodyTime M

end Code

/-! ## Pre/Post -/

section PrePost

/-- Hypotheses on the heap `mem` and the arguments of `tvCertCode`. -/
structure TvCertHyps (cfg : MiniCfg) (dataBits : ℕ → Bool) (mem : List ℕ)
    (P j offPtr lenPtr xPtPtr wOff reply : ℕ) (tbl : Array (Array Bool)) (xPt : ℕ → ℕ) :
    Prop where
  hW : (cfg.M + 2) ^ 128 < 2 ^ cfg.W
  hv : tvValid cfg.M (tvParams cfg.M)
  hj : j < (tvParams cfg.M).J
  hP : TVParamsMemOk cfg mem P (tvParams cfg.M)
  hTbl : TblMemOk cfg mem offPtr lenPtr (tvParams cfg.M).tblEntries tbl
  hX : XPtMemOk cfg mem xPtPtr (tvParams cfg.M) xPt
  hRange : TvRangeOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) j
  hShape : ∀ e, e < (tvParams cfg.M).tblEntries →
    (findCommonRows (tvParams cfg.M).irredQ (tvParams cfg.M).logQ (tvParams cfg.M).a e
      (tvTargetPoly cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) j)).length ≤ 30 ∨
    (tbl.getD e #[]).size = 0
  hwOff : wOff + (cfg.M + 2) ^ 100 < 2 ^ cfg.W
  hRep : reply < 2 ^ cfg.W

theorem tvCertHyps_frame {cfg : MiniCfg} {dataBits : ℕ → Bool} {Mut : ℕ → Prop}
    {s1 s2 : MiniState} {P j offPtr lenPtr xPtPtr wOff reply : ℕ} {tbl : Array (Array Bool)}
    {xPt : ℕ → ℕ} (hfr : MemFrame cfg.M Mut s1 s2) (hdisj : ∀ x, x < s1.mem.length → ¬ Mut x)
    (h : TvCertHyps cfg dataBits s1.mem P j offPtr lenPtr xPtPtr wOff reply tbl xPt) :
    TvCertHyps cfg dataBits s2.mem P j offPtr lenPtr xPtPtr wOff reply tbl xPt :=
  ⟨h.hW, h.hv, h.hj, tvParamsMemOk_frame hfr hdisj h.hP, tblMemOk_frame hfr hdisj h.hTbl,
    xPtMemOk_frame hfr hdisj h.hX, h.hRange, h.hShape, h.hwOff, h.hRep⟩

theorem tvCertHyps_frameFalse {cfg : MiniCfg} {dataBits : ℕ → Bool}
    {s1 s2 : MiniState} {P j offPtr lenPtr xPtPtr wOff reply : ℕ} {tbl : Array (Array Bool)}
    {xPt : ℕ → ℕ} (hfr : MemFrame cfg.M (fun _ => False) s1 s2)
    (h : TvCertHyps cfg dataBits s1.mem P j offPtr lenPtr xPtPtr wOff reply tbl xPt) :
    TvCertHyps cfg dataBits s2.mem P j offPtr lenPtr xPtPtr wOff reply tbl xPt :=
  tvCertHyps_frame hfr (fun _ _ h => h) h

/-- The specification value: the stage-`j` certificate check `tvCert` of `transferVerifies`. -/
def tvCertSpec (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (j wOff reply : ℕ)
    (tbl : Array (Array Bool)) (xPt : ℕ → ℕ) : Bool :=
  (tvCert cfg.M (tvParams cfg.M) (tvReadStageParam cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) j)
    tbl (tvWf (tvWitList cfg witBits)) wOff (fun i => xPt i.1) reply).1

def TvCertPre (cfg : MiniCfg) (dataBits : ℕ → Bool) (m0 args : List ℕ) : Prop :=
  ∃ P j offPtr lenPtr xPtPtr wOff reply tbl xPt,
    args = [P, j, offPtr, lenPtr, xPtPtr, wOff, reply] ∧
    TvCertHyps cfg dataBits m0 P j offPtr lenPtr xPtPtr wOff reply tbl xPt

def TvCertPost (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (m0 args _m1 res : List ℕ) :
    Prop :=
  ∃ P j offPtr lenPtr xPtPtr wOff reply v,
    args = [P, j, offPtr, lenPtr, xPtPtr, wOff, reply] ∧ res = [v] ∧ v < 2 ∧
    ∀ tbl xPt, TvCertHyps cfg dataBits m0 P j offPtr lenPtr xPtPtr wOff reply tbl xPt →
      v = if tvCertSpec cfg dataBits witBits j wOff reply tbl xPt then 1 else 0

theorem tvCertPre_frameFalse {cfg : MiniCfg} {dataBits : ℕ → Bool} {m0 m1 : MiniState}
    {args : List ℕ} (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpre : TvCertPre cfg dataBits m0.mem args) : TvCertPre cfg dataBits m1.mem args := by
  rcases hpre with ⟨P, j, o, l, xp, wo, rep, tbl, xPt, rfl, h⟩
  exact ⟨P, j, o, l, xp, wo, rep, tbl, xPt, rfl, tvCertHyps_frameFalse hfr h⟩

theorem memFrame_callPush (cfg : MiniCfg) (m : MiniState) (v : ℕ) :
    MemFrame cfg.M (fun _ => False) m (miniCallPush cfg.M v m) := by
  refine ⟨by simp [miniCallPush], fun a ha _ hne => ?_⟩
  simp only [miniCallPush]
  rw [List.getElem?_set_ne hne.symm, List.getElem?_append_left ha]

theorem tvCertPre_callPush {cfg : MiniCfg} {dataBits : ℕ → Bool} {m : MiniState} {v : ℕ}
    {args : List ℕ} (hpre : TvCertPre cfg dataBits m.mem args) :
    TvCertPre cfg dataBits (miniCallPush cfg.M v m).mem args :=
  tvCertPre_frameFalse (memFrame_callPush cfg m v) hpre

theorem tvCertPost_frame {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpost : TvCertPost cfg dataBits witBits m1.mem args m2.mem res) :
    TvCertPost cfg dataBits witBits m0.mem args m2.mem res := by
  rcases hpost with ⟨P, j, o, l, xp, wo, rep, v, rfl, hres, hv2, hv⟩
  exact ⟨P, j, o, l, xp, wo, rep, v, rfl, hres, hv2,
    fun tbl xPt h => hv tbl xPt (tvCertHyps_frameFalse h01 h)⟩

end PrePost

/-! ## Execution helpers -/

section ExecHelpers

/-- `e` is safe and evaluates to `v`. -/
def TcOk {K : ℕ} (cfg : MiniCfg) (witBits : ℕ → Bool) (mem : List ℕ) (env : Fin K → ℕ)
    (e : MiniExpr K) (v : ℕ) : Prop :=
  e.safe cfg witBits mem env ∧ e.eval cfg witBits mem env = v

/-- Argument list `es` is safe and evaluates to `vs`. -/
def TcArgsOk {K : ℕ} (cfg : MiniCfg) (witBits : ℕ → Bool) (mem : List ℕ) (env : Fin K → ℕ)
    (es : List (MiniExpr K)) (vs : List ℕ) : Prop :=
  argsSafe cfg witBits mem env es ∧ evalArgs cfg witBits mem env es = vs

variable {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ} {env : Fin K → ℕ}

theorem tcOk_const {c : ℕ} (h : c < 2 ^ cfg.W) : TcOk cfg witBits mem env (.const c) c :=
  ⟨h, rfl⟩

theorem tcOk_var (i : Fin K) : TcOk cfg witBits mem env (.var i) (env i) := ⟨trivial, rfl⟩

theorem tcOk_dataLen : TcOk cfg witBits mem env .dataLen cfg.M := ⟨trivial, rfl⟩

theorem tcOk_congr {e : MiniExpr K} {v v' : ℕ} (h : TcOk cfg witBits mem env e v) (hv : v = v') :
    TcOk cfg witBits mem env e v' := hv ▸ h

theorem tcOk_add {e1 e2 : MiniExpr K} {v1 v2 : ℕ} (h1 : TcOk cfg witBits mem env e1 v1)
    (h2 : TcOk cfg witBits mem env e2 v2) (h : v1 + v2 < 2 ^ cfg.W) :
    TcOk cfg witBits mem env (.bin .add e1 e2) (v1 + v2) := by
  refine ⟨⟨by simp [isMiniBinOp], h1.1, h2.1, ?_⟩, ?_⟩
  · change e1.eval cfg witBits mem env + e2.eval cfg witBits mem env < 2 ^ cfg.W
    rw [h1.2, h2.2]; exact h
  · change e1.eval cfg witBits mem env + e2.eval cfg witBits mem env = v1 + v2
    rw [h1.2, h2.2]

theorem tcOk_mul {e1 e2 : MiniExpr K} {v1 v2 : ℕ} (h1 : TcOk cfg witBits mem env e1 v1)
    (h2 : TcOk cfg witBits mem env e2 v2) (h : v1 * v2 < 2 ^ cfg.W) :
    TcOk cfg witBits mem env (.bin .mul e1 e2) (v1 * v2) := by
  refine ⟨⟨by simp [isMiniBinOp], h1.1, h2.1, ?_⟩, ?_⟩
  · change e1.eval cfg witBits mem env * e2.eval cfg witBits mem env < 2 ^ cfg.W
    rw [h1.2, h2.2]; exact h
  · change e1.eval cfg witBits mem env * e2.eval cfg witBits mem env = v1 * v2
    rw [h1.2, h2.2]

theorem tcOk_shl1 {e2 : MiniExpr K} {v2 : ℕ} (h2 : TcOk cfg witBits mem env e2 v2)
    (h : 2 ^ v2 < 2 ^ cfg.W) : TcOk cfg witBits mem env (.bin .shl (.const 1) e2) (2 ^ v2) := by
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  refine ⟨⟨by simp [isMiniBinOp], h1W, h2.1, ?_⟩, ?_⟩
  · change 1 = 0 ∨ 1 <<< e2.eval cfg witBits mem env < 2 ^ cfg.W
    rw [h2.2, Nat.shiftLeft_eq, Nat.one_mul]; exact Or.inr h
  · change 1 <<< e2.eval cfg witBits mem env = 2 ^ v2
    rw [h2.2, Nat.shiftLeft_eq, Nat.one_mul]

theorem tcOk_load {e : MiniExpr K} {a : ℕ} (h : TcOk cfg witBits mem env e a)
    (ha : a < mem.length) (hM : a ≠ cfg.M) :
    TcOk cfg witBits mem env (.load e) (mem.getD a 0) :=
  ⟨⟨h.1, by rw [h.2]; exact ha, by rw [h.2]; exact hM⟩, by
    change mem.getD (e.eval cfg witBits mem env) 0 = mem.getD a 0
    rw [h.2]⟩

theorem tcArgsOk_nil : TcArgsOk cfg witBits mem env [] [] := ⟨trivial, rfl⟩

theorem tcArgsOk_cons {e : MiniExpr K} {es : List (MiniExpr K)} {v : ℕ} {vs : List ℕ}
    (h : TcOk cfg witBits mem env e v) (hs : TcArgsOk cfg witBits mem env es vs) :
    TcArgsOk cfg witBits mem env (e :: es) (v :: vs) := by
  refine ⟨⟨h.1, hs.1⟩, ?_⟩
  have h2 := hs.2
  simp only [evalArgs, List.map_cons] at h2 ⊢
  rw [h.2, h2]

end ExecHelpers

theorem tcNPow_memCost (k : ℕ) : (tcNPow k).memCost = 8 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tcNPow, MiniExpr.memCost, ih]; omega

theorem tcNPow_timeCost (k : ℕ) : (tcNPow k).timeCost = 4 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tcNPow, MiniExpr.timeCost, ih]; omega

theorem tcOk_nPow {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ} {env : Fin 16 → ℕ}
    (k : ℕ) (h : (cfg.M + 2) ^ k < 2 ^ cfg.W) (hM2 : cfg.M + 2 < 2 ^ cfg.W) :
    TcOk cfg witBits mem env (tcNPow k) ((cfg.M + 2) ^ k) := by
  induction k with
  | zero => exact tcOk_const (by simpa using h)
  | succ k ih =>
    have hle : (cfg.M + 2) ^ k ≤ (cfg.M + 2) ^ (k + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : TcOk cfg witBits mem env (.bin .add .dataLen (.const 2)) (cfg.M + 2) :=
      tcOk_add tcOk_dataLen (tcOk_const (by omega)) hM2
    exact tcOk_congr (tcOk_mul (ih (lt_of_le_of_lt hle h)) h2 (by rw [← pow_succ]; exact h))
      (pow_succ _ _).symm

theorem frameInv_mono_delta {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp K : ℕ} {s0 : MiniState} {env : Fin K → ℕ} {vs cs : List ℕ} {Δ Δ' : ℕ} {s : MiniState}
    (h : FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s) (hle : Δ ≤ Δ') :
    FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ' s :=
  ⟨h.1, h.2.1, by have := h.2.2; omega⟩

theorem miniStateOk_exists {α : Type} {lib blk : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {P Q : α → MiniState → Prop} {c : ℕ}
    (h : ∀ a, MiniStateOk lib blk cfg dataBits witBits (P a) (Q a) c) :
    MiniStateOk lib blk cfg dataBits witBits (fun s => ∃ a, P a s) (fun s => ∃ a, Q a s) c := by
  intro code hext off ms b rem hc hrel hlen hpc hp hcont
  obtain ⟨a, hpa⟩ := hp
  exact h a hext hc hrel hlen hpc hpa (fun ms' hpc' hq => hcont ms' hpc' ⟨a, hq⟩)

def tcEnv (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℕ) : Fin 16 → ℕ
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5
  | ⟨6, _⟩ => a6
  | ⟨7, _⟩ => a7
  | ⟨8, _⟩ => a8
  | ⟨9, _⟩ => a9
  | ⟨10, _⟩ => a10
  | ⟨11, _⟩ => a11
  | ⟨12, _⟩ => a12
  | ⟨13, _⟩ => a13
  | ⟨14, _⟩ => a14
  | ⟨15, _⟩ => a15
  | _ => 0

theorem tcEnv_upd7 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 v : ℕ} :
    Function.update (tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)
      (7 : Fin 16) v = tcEnv a0 a1 a2 a3 a4 a5 a6 v a8 a9 a10 a11 a12 a13 a14 a15 := by
  funext i; fin_cases i <;> rfl

theorem tcEnv_upd8 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 v : ℕ} :
    Function.update (tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)
      (8 : Fin 16) v = tcEnv a0 a1 a2 a3 a4 a5 a6 a7 v a9 a10 a11 a12 a13 a14 a15 := by
  funext i; fin_cases i <;> rfl

theorem tcEnv_upd9 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 v : ℕ} :
    Function.update (tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)
      (9 : Fin 16) v = tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 v a10 a11 a12 a13 a14 a15 := by
  funext i; fin_cases i <;> rfl

theorem tcEnv_upd10 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 v : ℕ} :
    Function.update (tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)
      (10 : Fin 16) v = tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v a11 a12 a13 a14 a15 := by
  funext i; fin_cases i <;> rfl

theorem tcEnv_upd11 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 v : ℕ} :
    Function.update (tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)
      (11 : Fin 16) v = tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v a12 a13 a14 a15 := by
  funext i; fin_cases i <;> rfl

theorem tcEnv_upd12 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 v : ℕ} :
    Function.update (tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)
      (12 : Fin 16) v = tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 v a13 a14 a15 := by
  funext i; fin_cases i <;> rfl

theorem tcEnv_upd13 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 v : ℕ} :
    Function.update (tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)
      (13 : Fin 16) v = tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 v a14 a15 := by
  funext i; fin_cases i <;> rfl

theorem tcEnv_upd14 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 v : ℕ} :
    Function.update (tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)
      (14 : Fin 16) v = tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v a15 := by
  funext i; fin_cases i <;> rfl

theorem tcEnv_upd15 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 v : ℕ} :
    Function.update (tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)
      (15 : Fin 16) v = tcEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 v := by
  funext i; fin_cases i <;> rfl

/-! ## Body context -/

/-- Fixed data of one `tvCertCode` body execution. -/
structure TcCtx where
  cfg : MiniCfg
  dataBits : ℕ → Bool
  witBits : ℕ → Bool
  Mut0 : ℕ → Prop
  vs : List ℕ
  cs : List ℕ
  fp : ℕ
  orig : MiniState
  s0 : MiniState
  P : ℕ
  j : ℕ
  offPtr : ℕ
  lenPtr : ℕ
  xPtPtr : ℕ
  wOff : ℕ
  reply : ℕ
  tbl : Array (Array Bool)
  xPt : ℕ → ℕ

namespace TcCtx

variable (c : TcCtx)

abbrev p : TVParams := tvParams c.cfg.M
abbrev x : Fin c.cfg.M → Bool := tvDataX c.cfg c.dataBits
def base : ℕ := tvRecBase c.p c.j
def cOff : ℕ := tvCOff c.p c.j
def jb : ℕ := readFinBE c.x c.p.jBlkBits c.base
def tps : ℕ := readFinBE c.x c.p.tPosBits (c.base + c.p.jBlkBits)
def cb : ℕ := readFinBE c.x 1 c.cOff
def dens : ℕ := readFinBE c.x c.p.densBits (tvD0 c.p c.j)
def bp : BStarParams := tvStageBP c.p c.x c.j c.offPtr c.lenPtr
def tp : T3Params := tvStageTP c.cfg.M c.p c.x c.j

/-- Locals `7 .. 15` on top of the seven arguments. -/
def env (a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℕ) : Fin 16 → ℕ :=
  tcEnv c.P c.j c.offPtr c.lenPtr c.xPtPtr c.wOff c.reply a7 a8 a9 a10 a11 a12 a13 a14 a15

/-- Frame invariant with base state `s0`. -/
def FI (Mut : ℕ → Prop) (env : Fin 16 → ℕ) (Δ : ℕ) (s : MiniState) : Prop :=
  FrameInv c.cfg Mut c.dataBits c.witBits c.fp 16 c.s0 env c.vs c.cs Δ s

/-- Standing hypotheses of the body proof. -/
structure Ok : Prop where
  hMin : c.cfg.minAddr ≤ c.fp
  hfp : c.orig.mem.length + 2 = c.fp
  hfps0 : c.fp + 16 ≤ c.s0.mem.length
  hBound : ∀ a, c.Mut0 a → c.cfg.minAddr ≤ a ∧ a < c.fp
  hfr0 : MemFrame c.cfg.M (fun _ => False) c.orig c.s0
  hyp : TvCertHyps c.cfg c.dataBits c.orig.mem c.P c.j c.offPtr c.lenPtr c.xPtPtr c.wOff c.reply
    c.tbl c.xPt
  facts : TvFacts c.cfg.M c.cfg.W c.p
  hmax : c.s0.mem.length + tvCertBodyMem c.cfg.M ≤ c.cfg.maxMem

variable {c}

theorem Ok.frameOrig (hc : c.Ok) {Mut : ℕ → Prop} {env : Fin 16 → ℕ} {Δ : ℕ} {s : MiniState}
    (h : c.FI Mut env Δ s) : MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 16) c.orig s :=
  ⟨le_trans hc.hfr0.1 h.2.1.1, fun a ha hnot hne => by
    rw [h.2.1.2 a (lt_of_lt_of_le ha hc.hfr0.1) hnot hne, hc.hfr0.2 a ha (fun f => f) hne]⟩

theorem Ok.disj (hc : c.Ok) : ∀ y, y < c.orig.mem.length → ¬ (c.fp ≤ y ∧ y < c.fp + 16) := by
  intro y hy h; have := hc.hfp; omega

theorem Ok.hypsAt (hc : c.Ok) {Mut : ℕ → Prop} {env : Fin 16 → ℕ} {Δ : ℕ} {s : MiniState}
    (h : c.FI Mut env Δ s) {tbl : Array (Array Bool)} {xPt : ℕ → ℕ}
    (hh : TvCertHyps c.cfg c.dataBits c.orig.mem c.P c.j c.offPtr c.lenPtr c.xPtPtr c.wOff
      c.reply tbl xPt) :
    TvCertHyps c.cfg c.dataBits s.mem c.P c.j c.offPtr c.lenPtr c.xPtPtr c.wOff c.reply tbl xPt :=
  tvCertHyps_frame (hc.frameOrig h) hc.disj hh

theorem Ok.len (hc : c.Ok) {Mut : ℕ → Prop} {env : Fin 16 → ℕ} {Δ : ℕ} {s : MiniState}
    (h : c.FI Mut env Δ s) : c.s0.mem.length ≤ s.mem.length ∧ s.mem.length ≤ c.s0.mem.length + Δ ∧
      c.cfg.M + 2 + 16 ≤ c.s0.mem.length := by
  have := c.cfg.minAddr_ge; have := hc.hMin; have := hc.hfps0
  exact ⟨h.2.1.1, h.2.2, by omega⟩

theorem Ok.tcPOk (hc : c.Ok) {Mut : ℕ → Prop} {env : Fin 16 → ℕ} {Δ : ℕ} {s : MiniState}
    (h : c.FI Mut env Δ s) (h0 : env 0 = c.P) {i : ℕ} (hi : i < 28) :
    TcOk c.cfg c.witBits s.mem env (tcP i) (c.p.slot i) := by
  have hP := (hc.hypsAt h hc.hyp).hP
  obtain ⟨hlt, hne, hv⟩ := hP.2 i hi
  have hPW : c.P + 28 < 2 ^ c.cfg.W := hP.1
  have hA : TcOk c.cfg c.witBits s.mem env (.bin .add (.var 0) (.const i)) (c.P + i) :=
    tcOk_add (tcOk_congr (tcOk_var 0) h0) (tcOk_const (by omega)) (by omega)
  exact tcOk_congr (tcOk_load hA hlt hne) hv

end TcCtx

open TcCtx

/-! ## Generic body steps -/

section Steps

variable {lib : List MiniInstr}

theorem tc_setVar_step (c : TcCtx) {Mut : ℕ → Prop} {env env' : Fin 16 → ℕ} {Δ : ℕ}
    (i : Fin 16) (e : MiniExpr 16) (v : ℕ) (henv : Function.update env i v = env')
    (hE : ∀ s, c.FI Mut env Δ s → TcOk c.cfg c.witBits s.mem env e v)
    (hm : e.memCost ≤ 90) (hmax : c.s0.mem.length + Δ + 110 ≤ c.cfg.maxMem) :
    MiniStateOk lib (tcSetVar i e) c.cfg c.dataBits c.witBits (c.FI Mut env Δ)
      (c.FI Mut env' (Δ + 100)) (e.timeCost + 5) :=
  miniStateOk_setVar (i := i) (e := e) (envOf := readEnv c.fp 16) (Δ := Δ) (s0 := c.s0)
    (fun s hs => by
      rw [miniFrameOk_readEnv_eq hs.1]
      exact ⟨hs, (hE s hs).1, by have := hs.2.2; omega⟩)
    (fun s s' hs hf' _ => by
      rw [miniFrameOk_readEnv_eq hs.1, (hE s hs).2, henv] at hf'
      exact frameInv_mono_delta hf' (by omega))

/-- `readBEDataSliceCode` contract (as in `CoreSpecs.specReadBEData`). -/
def BEPre (cfg : MiniCfg) : List ℕ → List ℕ → Prop := fun _ args =>
  ∃ len off base limit, args = [len, off, base, limit] ∧
    2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
    off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W

def BEPost (dataBits : ℕ → Bool) :
    List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
  ∃ len off base limit, args = [len, off, base, limit] ∧
    res = [readBigEndian len (fun i => if i < limit then dataBits (base + i) else false) off]

def BEMem : List ℕ → ℕ := fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160)
def BETime : List ℕ → ℕ := fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80)

theorem tc_callBE_step {beOff : ℕ} (c : TcCtx)
    (hBE : MiniSubSpec readBEDataSliceCode lib beOff c.cfg c.dataBits c.witBits (BEPre c.cfg)
      (BEPost c.dataBits) BEMem BETime)
    {Mut : ℕ → Prop} {env env' : Fin 16 → ℕ} {Δ : ℕ} (i : Fin 16) (argEs : List (MiniExpr 16))
    (len off : ℕ)
    (henv : Function.update env i (readFinBE (tvDataX c.cfg c.dataBits) len off) = env')
    (hA : ∀ s, c.FI Mut env Δ s → TcArgsOk c.cfg c.witBits s.mem env argEs [len, off, 0, c.cfg.M])
    (hlen : len ≤ c.cfg.M) (hoff : off + len ≤ c.cfg.M) (hpow : 2 ^ len < 2 ^ c.cfg.W)
    (hMW : 2 * c.cfg.M + 2 < 2 ^ c.cfg.W) (hmc : argsMemCost argEs ≤ 100)
    (hmax : c.s0.mem.length + Δ + 140 * c.cfg.M + 400 ≤ c.cfg.maxMem) :
    MiniStateOk lib (tcCall beOff argEs i) c.cfg c.dataBits c.witBits (c.FI Mut env Δ)
      (c.FI Mut env' (Δ + 140 * c.cfg.M + 400))
      (argsTimeCost argEs + (80 * c.cfg.M + 126) + 7) :=
  miniStateOk_callSet (i := i) (argEs := argEs) (envOf := readEnv c.fp 16) (Δ := Δ)
    (s0 := c.s0) (maxExtra := 140 * c.cfg.M + 226) (maxTime := 80 * c.cfg.M + 126) hBE
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
    (fun s hs => by
      rw [miniFrameOk_readEnv_eq hs.1]
      have hAs := hA s hs
      dsimp only
      rw [hAs.2]
      refine ⟨hs, hAs.1, ⟨len, off, 0, c.cfg.M, rfl, hpow, by omega, by omega, by omega⟩,
        ?_, ?_, ?_⟩
      · dsimp only [BEMem, List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
      · dsimp only [BETime, List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
      · dsimp only [BEMem, List.getD, List.getElem?_cons_zero, Option.getD_some]
        have := hs.2.2; omega)
    (fun s s' rv hs hf' _ hpost => by
      rw [miniFrameOk_readEnv_eq hs.1] at hf' hpost
      rw [(hA s hs).2] at hpost
      obtain ⟨len', off', b', l', hargs, hres⟩ := hpost
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hargs
      simp only [List.cons.injEq, and_true] at hres
      rw [hres, ← readFinBE_tvDataX_eq_slice, henv] at hf'
      exact frameInv_mono_delta hf' (by omega))

theorem tc_alloc_step (c : TcCtx) {Mut : ℕ → Prop} {env : Fin 16 → ℕ}
    {env' : ℕ → Fin 16 → ℕ} {Δ lo : ℕ} (i : Fin 16) (n : ℕ)
    (henv : ∀ ptr, Function.update env i ptr = env' ptr) (hn : n < 2 ^ c.cfg.W)
    (hmax : c.s0.mem.length + Δ + n + 30 ≤ c.cfg.maxMem) :
    MiniStateOk lib (tcAlloc i n) c.cfg c.dataBits c.witBits
      (fun s => c.FI Mut env Δ s ∧ lo ≤ s.mem.length)
      (fun s => ∃ ptr, lo ≤ ptr ∧ ptr + n ≤ s.mem.length ∧
        c.FI (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n)) (env' ptr) (Δ + n + 20) s) 7 :=
  FieldSubroutines.miniStateOk_allocSet (i := i) (nE := .const n) (envOf := readEnv c.fp 16)
    (Δ := Δ) (s0 := c.s0)
    (fun s hs => by
      rw [miniFrameOk_readEnv_eq hs.1.1]
      exact ⟨hs.1, hn, by
        change s.mem.length + 2 + n + 16 ≤ c.cfg.maxMem
        have := hs.1.2.2; omega⟩)
    (fun s s' ptr hs hle hlen' hf' _ => by
      rw [miniFrameOk_readEnv_eq hs.1.1, henv] at hf'
      refine ⟨ptr, le_trans hs.2 hle, by
        change s'.mem.length = ptr + n + 12 at hlen'; omega, ?_⟩
      exact frameInv_mono_delta hf' (by change Δ + 2 + n + 12 ≤ Δ + n + 20; omega))

end Steps

/-! ## Store sequences -/

section Stores

variable {lib : List MiniInstr}

/-- Slots `ptr + i`, `i < k`, hold `f i`. -/
def TcCells (mem : List ℕ) (ptr k : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i, i < k → mem[ptr + i]? = some (f i)

/-- Value obligations of a store list starting at slot `i`. -/
def TcValsOk (Good : MiniState → Prop) (cfg : MiniCfg) (witBits : ℕ → Bool)
    (env : Fin 16 → ℕ) (f : ℕ → ℕ) : ℕ → List (MiniExpr 16) → Prop
  | _, [] => True
  | i, v :: vs => (∀ s, Good s → TcOk cfg witBits s.mem env v (f i)) ∧
      TcValsOk Good cfg witBits env f (i + 1) vs

theorem tc_len_mono {M addr : ℕ} {s s' : MiniState} (hM : M + 1 < s.mem.length)
    (hlt : addr < s'.mem.length)
    (hpres : ∀ idx, idx < s.mem.length → idx ≠ addr → idx ≠ M → s'.mem[idx]? = s.mem[idx]?) :
    s.mem.length ≤ s'.mem.length := by
  by_cases h : s.mem.length - 1 = addr
  · omega
  · have h1 := hpres (s.mem.length - 1) (by omega) h (by omega)
    rcases Nat.lt_or_ge (s.mem.length - 1) s'.mem.length with h3 | h3
    · omega
    · exfalso
      rw [List.getElem?_eq_none h3, List.getElem?_eq_getElem (by omega)] at h1
      cases h1

theorem tc_store_step (c : TcCtx) (hc : c.Ok) {Mut : ℕ → Prop} {env : Fin 16 → ℕ}
    (ptrVar : Fin 16) {ptr n : ℕ} (f : ℕ → ℕ) (Keep : MiniState → Prop) (C Ct : ℕ)
    (hptr : env ptrVar = ptr) (hs0 : c.s0.mem.length ≤ ptr)
    (hMut : ∀ a, ptr ≤ a → a < ptr + n → Mut a) (hW : ptr + n < 2 ^ c.cfg.W)
    (hKeep : ∀ s s', Keep s → s.mem.length ≤ s'.mem.length →
      (∀ idx, idx < s.mem.length → (idx < ptr ∨ ptr + n ≤ idx) → idx ≠ c.cfg.M →
        s'.mem[idx]? = s.mem[idx]?) → Keep s')
    (v : MiniExpr 16) (i0 Δ0 : ℕ) (hi : i0 < n) (hvc : v.memCost ≤ C) (hvt : v.timeCost ≤ Ct)
    (hv : ∀ s, (Keep s ∧ ∃ Δ, c.FI Mut env Δ s) → TcOk c.cfg c.witBits s.mem env v (f i0))
    (hmax : c.s0.mem.length + Δ0 + C + 24 ≤ c.cfg.maxMem) :
    MiniStateOk lib (tcStoreAt ptrVar i0 v) c.cfg c.dataBits c.witBits
      (fun s => c.FI Mut env Δ0 s ∧ ptr + n ≤ s.mem.length ∧ TcCells s.mem ptr i0 f ∧ Keep s)
      (fun s => c.FI Mut env (Δ0 + (C + 12)) s ∧ ptr + n ≤ s.mem.length ∧
        TcCells s.mem ptr (i0 + 1) f ∧ Keep s) (Ct + 8) := by
  have hA : ∀ (mem : List ℕ), TcOk c.cfg c.witBits mem env (tcAddrE ptrVar i0) (ptr + i0) :=
    fun _ => tcOk_add (tcOk_congr (tcOk_var ptrVar) hptr) (tcOk_const (by omega)) (by omega)
  have hAm : (tcAddrE ptrVar i0).memCost = 12 := rfl
  have hAt : (tcAddrE ptrVar i0).timeCost = 6 := rfl
  unfold tcStoreAt
  have hS : MiniStateOk lib
      (seqMini ((tcAddrE ptrVar i0).compile 0) (seqMini (v.compile 1) [⟨.store, 0⟩]))
      c.cfg c.dataBits c.witBits
      (fun s => c.FI Mut env Δ0 s ∧ ptr + n ≤ s.mem.length ∧ TcCells s.mem ptr i0 f ∧ Keep s)
      (fun s => c.FI Mut env (Δ0 + (C + 12)) s ∧ ptr + n ≤ s.mem.length ∧
        TcCells s.mem ptr (i0 + 1) f ∧ Keep s)
      ((tcAddrE ptrVar i0).timeCost + v.timeCost + 1) := by
    refine FieldSubroutines.miniStateOk_store (addrE := tcAddrE ptrVar i0) (valE := v)
      (envOf := readEnv c.fp 16) (Δ := Δ0) (s0 := c.s0) (Mut := Mut) (fp := c.fp)
      (vs := c.vs) (cs := c.cs) ?_ ?_
    · intro s ⟨hs, hlen, _, hk⟩
      rw [miniFrameOk_readEnv_eq hs.1]
      have hl := hc.len hs
      have hfp := hc.hfps0
      refine ⟨hs, (hA s.mem).1, (hv s ⟨hk, Δ0, hs⟩).1, by omega, ?_⟩
      rw [(hA s.mem).2]
      exact ⟨hMut _ (by omega) (by omega), by omega, by omega, by omega⟩
    · intro s s' ⟨hs, hlen, hcells, hk⟩
      dsimp only
      intro hf' hlen' hpres hval
      rw [miniFrameOk_readEnv_eq hs.1] at hf' hpres hval
      rw [(hA s.mem).2] at hpres hval
      rw [(hv s ⟨hk, Δ0, hs⟩).2] at hval
      have hl := hc.len hs
      have hfp := hc.hfps0
      have hmono : s.mem.length ≤ s'.mem.length :=
        tc_len_mono (M := c.cfg.M) (by omega) (List.getElem?_eq_some_iff.mp hval).1 hpres
      refine ⟨frameInv_mono_delta hf' (by omega), by omega, fun i hi' => ?_, ?_⟩
      · rcases Nat.lt_or_ge i i0 with h1 | h1
        · rw [hpres (ptr + i) (by omega) (by omega) (by omega)]
          exact hcells i h1
        · rw [show i = i0 by omega]; exact hval
      · exact hKeep s s' hk hmono fun idx hidx hout hM => hpres idx hidx (by omega) hM
  intro code hext off ms b rem hcl hrel hlen hpc hp hcont
  exact miniHaltsWith_mono (by dsimp only; omega) (hS hext hcl hrel hlen hpc hp hcont)

theorem tc_stores_ok (c : TcCtx) (hc : c.Ok) {Mut : ℕ → Prop} {env : Fin 16 → ℕ}
    (ptrVar : Fin 16) {ptr n : ℕ} (f : ℕ → ℕ) (Keep : MiniState → Prop) (C Ct : ℕ)
    (hptr : env ptrVar = ptr) (hs0 : c.s0.mem.length ≤ ptr)
    (hMut : ∀ a, ptr ≤ a → a < ptr + n → Mut a) (hW : ptr + n < 2 ^ c.cfg.W)
    (hKeep : ∀ s s', Keep s → s.mem.length ≤ s'.mem.length →
      (∀ idx, idx < s.mem.length → (idx < ptr ∨ ptr + n ≤ idx) → idx ≠ c.cfg.M →
        s'.mem[idx]? = s.mem[idx]?) → Keep s') :
    ∀ (vals : List (MiniExpr 16)) (i0 Δ0 : ℕ), i0 + vals.length ≤ n →
      (∀ v ∈ vals, v.memCost ≤ C ∧ v.timeCost ≤ Ct) →
      TcValsOk (fun s => Keep s ∧ ∃ Δ, c.FI Mut env Δ s) c.cfg c.witBits env f i0 vals →
      c.s0.mem.length + Δ0 + vals.length * (C + 12) + 12 ≤ c.cfg.maxMem →
      MiniStateOk lib (tcStores ptrVar i0 vals) c.cfg c.dataBits c.witBits
        (fun s => c.FI Mut env Δ0 s ∧ ptr + n ≤ s.mem.length ∧ TcCells s.mem ptr i0 f ∧ Keep s)
        (fun s => c.FI Mut env (Δ0 + vals.length * (C + 12)) s ∧ ptr + n ≤ s.mem.length ∧
          TcCells s.mem ptr (i0 + vals.length) f ∧ Keep s)
        (vals.length * (Ct + 8))
  | [], i0, Δ0, _, _, _, _ => by
    simp only [List.length_nil, Nat.zero_mul, Nat.add_zero]
    exact miniStateOk_nil
  | v :: vs, i0, Δ0, hn, hcost, hvals, hmax => by
    simp only [List.length_cons] at hn hmax ⊢
    have hvc := hcost v (List.mem_cons_self ..)
    have e1 : (vs.length + 1) * (C + 12) = vs.length * (C + 12) + (C + 12) := Nat.succ_mul _ _
    have e2 : (vs.length + 1) * (Ct + 8) = vs.length * (Ct + 8) + (Ct + 8) := Nat.succ_mul _ _
    refine miniStateOk_mono (c := (Ct + 8) + vs.length * (Ct + 8))
      (c' := (vs.length + 1) * (Ct + 8)) (fun _ h => h)
      (fun s h => ⟨frameInv_mono_delta h.1 (by omega), h.2.1,
        by rw [show i0 + (vs.length + 1) = i0 + 1 + vs.length by omega]; exact h.2.2.1,
        h.2.2.2⟩) (by omega)
      (miniStateOk_seq
        (tc_store_step (lib := lib) c hc ptrVar f Keep C Ct hptr hs0 hMut hW hKeep v i0
          Δ0 (by omega) hvc.1 hvc.2 hvals.1 (by omega))
        (tc_stores_ok c hc ptrVar f Keep C Ct hptr hs0 hMut hW hKeep vs (i0 + 1)
          (Δ0 + (C + 12)) (by omega) (fun w hw => hcost w (List.mem_cons_of_mem _ hw)) hvals.2
          (by omega)))

end Stores

/-! ## Concrete body steps: prefix -/

section Prefix

variable {lib : List MiniInstr}

theorem miniStateOk_post {blk : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {P Q Q' : MiniState → Prop} {c c' : ℕ}
    (h : MiniStateOk lib blk cfg dataBits witBits P Q c) (hQ : ∀ s, Q s → Q' s) (hc : c ≤ c') :
    MiniStateOk lib blk cfg dataBits witBits P Q' c' := by
  intro code hext off ms b rem hcl hrel hlen hpc hp hcont
  exact miniHaltsWith_mono (by dsimp only; omega)
    (h hext hcl hrel hlen hpc hp fun ms' hpc' hq => hcont ms' hpc' (hQ ms' hq))

namespace TcCtx

variable {c : TcCtx}

theorem Ok.ld (hc : c.Ok) {Mut : ℕ → Prop} {env : Fin 16 → ℕ} {Δ : ℕ} {s : MiniState}
    (h : c.FI Mut env Δ s) (h0 : env 0 = c.P) {i : ℕ} (hi : i < 28) {v : ℕ}
    (hv : c.p.slot i = v) : TcOk c.cfg c.witBits s.mem env (tcP i) v :=
  tcOk_congr (hc.tcPOk h h0 hi) hv

theorem Ok.lay (hc : c.Ok) :
    c.cfg.M < 2 ^ c.cfg.W ∧ 2 * c.cfg.M + 2 < 2 ^ c.cfg.W ∧ c.base + c.p.recBits ≤ c.cfg.M ∧
    c.p.recBits = c.p.jBlkBits + c.p.tPosBits + 1 + c.p.rPrefLen + c.p.a * c.p.Q +
      c.p.densBits + c.p.T * c.p.trialBits ∧
    c.base = 1 + c.p.n + c.j * c.p.recBits ∧ c.cOff = c.base + c.p.jBlkBits + c.p.tPosBits ∧
    tvD0 c.p c.j = c.cOff + 1 + c.p.rPrefLen + c.p.a * c.p.Q :=
  ⟨c.cfg.hMW, hc.facts.widths.2.2.2, (hc.facts.layout c.j hc.hyp.hj).1, rfl, rfl, rfl, rfl⟩

theorem Ok.mem (hc : c.Ok) :
    c.s0.mem.length + tvTmCap c.cfg.M + 1000 * (c.cfg.M + 2) + 20000 ≤ c.cfg.maxMem := by
  have h := hc.hmax
  unfold tvCertBodyMem at h
  rwa [← Nat.add_assoc, ← Nat.add_assoc] at h

/-- Linear memory budget below `tvTmCap` (keeps `omega` goals free of the large cap). -/
theorem Ok.cfg_le (hc : c.Ok) : c.s0.mem.length + 1000 * (c.cfg.M + 2) + 20000 ≤ c.cfg.maxMem := by
  have h := hc.mem
  have h0 : 0 ≤ tvTmCap c.cfg.M := Nat.zero_le _
  linarith

end TcCtx

open TcCtx

theorem tc_s1 (c : TcCtx) (hc : c.Ok) :
    MiniStateOk lib (tcSetVar 7 tcBaseE) c.cfg c.dataBits c.witBits
      (c.FI c.Mut0 (c.env 0 0 0 0 0 0 0 0 0) 0) (c.FI c.Mut0 (c.env c.base 0 0 0 0 0 0 0 0) 100)
      (tcBaseE.timeCost + 5) := by
  obtain ⟨hM, -, hlay, -, hbase, -⟩ := hc.lay
  have hmem := hc.cfg_le
  have hE : ∀ s, c.FI c.Mut0 (c.env 0 0 0 0 0 0 0 0 0) 0 s →
      TcOk c.cfg c.witBits s.mem (c.env 0 0 0 0 0 0 0 0 0) tcBaseE c.base := fun s hs => by
    have h0 := hc.ld hs rfl (i := 0) (by decide) (v := c.p.n) rfl
    have h23 := hc.ld hs rfl (i := 23) (by decide) (v := c.p.recBits) rfl
    have hj : TcOk c.cfg c.witBits s.mem (c.env 0 0 0 0 0 0 0 0 0) (.var 1) c.j := tcOk_var 1
    exact tcOk_congr (tcOk_add (tcOk_add (tcOk_const (by omega)) h0 (by omega))
      (tcOk_mul hj h23 (by omega)) (by omega)) hbase.symm
  intro code hext off ms b rem hcl hrel hlen hpc hp hcont
  exact tc_setVar_step c 7 tcBaseE c.base tcEnv_upd7 hE (by decide) (by omega)
    hext hcl hrel hlen hpc hp hcont

theorem tc_s2 (c : TcCtx) (hc : c.Ok) :
    MiniStateOk lib (tcSetVar 8 tcCOffE) c.cfg c.dataBits c.witBits
      (c.FI c.Mut0 (c.env c.base 0 0 0 0 0 0 0 0) 100)
      (c.FI c.Mut0 (c.env c.base c.cOff 0 0 0 0 0 0 0) 200) (tcCOffE.timeCost + 5) := by
  obtain ⟨hM, -, hlay, hrec, -, hcOff, -⟩ := hc.lay
  have hmem := hc.cfg_le
  have hE : ∀ s, c.FI c.Mut0 (c.env c.base 0 0 0 0 0 0 0 0) 100 s →
      TcOk c.cfg c.witBits s.mem (c.env c.base 0 0 0 0 0 0 0 0) tcCOffE c.cOff := fun s hs => by
    have h15 := hc.ld hs rfl (i := 15) (by decide) (v := c.p.jBlkBits) rfl
    have h16 := hc.ld hs rfl (i := 16) (by decide) (v := c.p.tPosBits) rfl
    have h7 : TcOk c.cfg c.witBits s.mem (c.env c.base 0 0 0 0 0 0 0 0) (.var 7) c.base :=
      tcOk_var 7
    exact tcOk_congr (tcOk_add (tcOk_add h7 h15 (by omega)) h16 (by omega)) hcOff.symm
  intro code hext off ms b rem hcl hrel hlen hpc hp hcont
  exact tc_setVar_step c 8 tcCOffE c.cOff tcEnv_upd8 hE (by decide) (by omega)
    hext hcl hrel hlen hpc hp hcont

theorem tc_c1 {beOff : ℕ} (c : TcCtx) (hc : c.Ok)
    (hBE : MiniSubSpec readBEDataSliceCode lib beOff c.cfg c.dataBits c.witBits (BEPre c.cfg)
      (BEPost c.dataBits) BEMem BETime) :
    MiniStateOk lib (tcCall beOff tcArgsJ 9) c.cfg c.dataBits c.witBits
      (c.FI c.Mut0 (c.env c.base c.cOff 0 0 0 0 0 0 0) 200)
      (c.FI c.Mut0 (c.env c.base c.cOff c.jb 0 0 0 0 0 0) (200 + 140 * c.cfg.M + 400))
      (argsTimeCost tcArgsJ + (80 * c.cfg.M + 126) + 7) := by
  obtain ⟨hM, hMW, hlay, hrec, -, -, -⟩ := hc.lay
  have hmem := hc.cfg_le
  have hA : ∀ s, c.FI c.Mut0 (c.env c.base c.cOff 0 0 0 0 0 0 0) 200 s →
      TcArgsOk c.cfg c.witBits s.mem (c.env c.base c.cOff 0 0 0 0 0 0 0) tcArgsJ
        [c.p.jBlkBits, c.base, 0, c.cfg.M] := fun s hs =>
    tcArgsOk_cons (hc.ld hs rfl (i := 15) (by decide) rfl)
      (tcArgsOk_cons (tcOk_var 7) (tcArgsOk_cons (tcOk_const (by omega))
        (tcArgsOk_cons tcOk_dataLen tcArgsOk_nil)))
  intro code hext off ms b rem hcl hrel hlen hpc hp hcont
  exact tc_callBE_step c hBE 9 tcArgsJ c.p.jBlkBits c.base tcEnv_upd9 hA
    (by omega) (by omega) hc.facts.widths.1 hMW (by decide) (by omega)
    hext hcl hrel hlen hpc hp hcont

theorem tc_c2 {beOff : ℕ} (c : TcCtx) (hc : c.Ok)
    (hBE : MiniSubSpec readBEDataSliceCode lib beOff c.cfg c.dataBits c.witBits (BEPre c.cfg)
      (BEPost c.dataBits) BEMem BETime) :
    MiniStateOk lib (tcCall beOff tcArgsT 10) c.cfg c.dataBits c.witBits
      (c.FI c.Mut0 (c.env c.base c.cOff c.jb 0 0 0 0 0 0) (200 + 140 * c.cfg.M + 400))
      (c.FI c.Mut0 (c.env c.base c.cOff c.jb c.tps 0 0 0 0 0)
        (200 + 140 * c.cfg.M + 400 + 140 * c.cfg.M + 400))
      (argsTimeCost tcArgsT + (80 * c.cfg.M + 126) + 7) := by
  obtain ⟨hM, hMW, hlay, hrec, -, -, -⟩ := hc.lay
  have hmem := hc.cfg_le
  have hA : ∀ s, c.FI c.Mut0 (c.env c.base c.cOff c.jb 0 0 0 0 0 0) (200 + 140 * c.cfg.M + 400) s →
      TcArgsOk c.cfg c.witBits s.mem (c.env c.base c.cOff c.jb 0 0 0 0 0 0) tcArgsT
        [c.p.tPosBits, c.base + c.p.jBlkBits, 0, c.cfg.M] := fun s hs => by
    have h15 := hc.ld hs rfl (i := 15) (by decide) (v := c.p.jBlkBits) rfl
    have h7 : TcOk c.cfg c.witBits s.mem (c.env c.base c.cOff c.jb 0 0 0 0 0 0) (.var 7)
      c.base := tcOk_var 7
    exact tcArgsOk_cons (hc.ld hs rfl (i := 16) (by decide) rfl)
      (tcArgsOk_cons (tcOk_add h7 h15 (by omega)) (tcArgsOk_cons (tcOk_const (by omega))
        (tcArgsOk_cons tcOk_dataLen tcArgsOk_nil)))
  intro code hext off ms b rem hcl hrel hlen hpc hp hcont
  have hmx : c.s0.mem.length + (200 + 140 * c.cfg.M + 400) + 140 * c.cfg.M + 400 ≤
      c.cfg.maxMem := by
    have := hc.cfg_le; linarith
  exact tc_callBE_step c hBE 10 tcArgsT c.p.tPosBits (c.base + c.p.jBlkBits) tcEnv_upd10 hA
    (by omega) (by omega) hc.facts.widths.2.1 hMW (by decide) hmx
    hext hcl hrel hlen hpc hp hcont

theorem tc_c3 {beOff : ℕ} (c : TcCtx) (hc : c.Ok)
    (hBE : MiniSubSpec readBEDataSliceCode lib beOff c.cfg c.dataBits c.witBits (BEPre c.cfg)
      (BEPost c.dataBits) BEMem BETime) :
    MiniStateOk lib (tcCall beOff tcArgsC 11) c.cfg c.dataBits c.witBits
      (c.FI c.Mut0 (c.env c.base c.cOff c.jb c.tps 0 0 0 0 0)
        (200 + 140 * c.cfg.M + 400 + 140 * c.cfg.M + 400))
      (c.FI c.Mut0 (c.env c.base c.cOff c.jb c.tps c.cb 0 0 0 0)
        (200 + 140 * c.cfg.M + 400 + 140 * c.cfg.M + 400 + 140 * c.cfg.M + 400))
      (argsTimeCost tcArgsC + (80 * c.cfg.M + 126) + 7) := by
  obtain ⟨hM, hMW, hlay, hrec, -, hcOff, -⟩ := hc.lay
  have hmem := hc.cfg_le
  have h4 := c.cfg.hM4
  have hA : ∀ s, c.FI c.Mut0 (c.env c.base c.cOff c.jb c.tps 0 0 0 0 0)
      (200 + 140 * c.cfg.M + 400 + 140 * c.cfg.M + 400) s →
      TcArgsOk c.cfg c.witBits s.mem (c.env c.base c.cOff c.jb c.tps 0 0 0 0 0) tcArgsC
        [1, c.cOff, 0, c.cfg.M] := fun _ _ =>
    tcArgsOk_cons (tcOk_const (by omega)) (tcArgsOk_cons (tcOk_var 8)
      (tcArgsOk_cons (tcOk_const (by omega)) (tcArgsOk_cons tcOk_dataLen tcArgsOk_nil)))
  intro code hext off ms b rem hcl hrel hlen hpc hp hcont
  have hmx : c.s0.mem.length + (200 + 140 * c.cfg.M + 400 + 140 * c.cfg.M + 400) +
      140 * c.cfg.M + 400 ≤ c.cfg.maxMem := by
    have := hc.cfg_le; linarith
  exact tc_callBE_step c hBE 11 tcArgsC 1 c.cOff tcEnv_upd11 hA
    (by omega) (by omega) (by rw [pow_one]; omega) hMW (by decide) hmx
    hext hcl hrel hlen hpc hp hcont

theorem tc_c4 {beOff : ℕ} (c : TcCtx) (hc : c.Ok)
    (hBE : MiniSubSpec readBEDataSliceCode lib beOff c.cfg c.dataBits c.witBits (BEPre c.cfg)
      (BEPost c.dataBits) BEMem BETime) :
    MiniStateOk lib (tcCall beOff tcArgsD 12) c.cfg c.dataBits c.witBits
      (c.FI c.Mut0 (c.env c.base c.cOff c.jb c.tps c.cb 0 0 0 0)
        (200 + 140 * c.cfg.M + 400 + 140 * c.cfg.M + 400 + 140 * c.cfg.M + 400))
      (c.FI c.Mut0 (c.env c.base c.cOff c.jb c.tps c.cb c.dens 0 0 0)
        (200 + 140 * c.cfg.M + 400 + 140 * c.cfg.M + 400 + 140 * c.cfg.M + 400 +
          140 * c.cfg.M + 400))
      (argsTimeCost tcArgsD + (80 * c.cfg.M + 126) + 7) := by
  obtain ⟨hM, hMW, hlay, hrec, -, hcOff, hd0⟩ := hc.lay
  have hmem := hc.cfg_le
  have hA : ∀ s, c.FI c.Mut0 (c.env c.base c.cOff c.jb c.tps c.cb 0 0 0 0)
      (200 + 140 * c.cfg.M + 400 + 140 * c.cfg.M + 400 + 140 * c.cfg.M + 400) s →
      TcArgsOk c.cfg c.witBits s.mem (c.env c.base c.cOff c.jb c.tps c.cb 0 0 0 0) tcArgsD
        [c.p.densBits, tvD0 c.p c.j, 0, c.cfg.M] := fun s hs => by
    have h8 : TcOk c.cfg c.witBits s.mem (c.env c.base c.cOff c.jb c.tps c.cb 0 0 0 0) (.var 8)
      c.cOff := tcOk_var 8
    have h17 := hc.ld hs rfl (i := 17) (by decide) (v := c.p.rPrefLen) rfl
    have h8' := hc.ld hs rfl (i := 8) (by decide) (v := c.p.a) rfl
    have h19 := hc.ld hs rfl (i := 19) (by decide) (v := c.p.Q) rfl
    have hD0 : TcOk c.cfg c.witBits s.mem (c.env c.base c.cOff c.jb c.tps c.cb 0 0 0 0) tcD0E
        (tvD0 c.p c.j) :=
      tcOk_congr (tcOk_add (tcOk_add (tcOk_add h8 (tcOk_const (by omega)) (by omega)) h17
        (by omega)) (tcOk_mul h8' h19 (by omega)) (by omega)) hd0.symm
    exact tcArgsOk_cons (hc.ld hs rfl (i := 21) (by decide) rfl) (tcArgsOk_cons hD0
      (tcArgsOk_cons (tcOk_const (by omega)) (tcArgsOk_cons tcOk_dataLen tcArgsOk_nil)))
  intro code hext off ms b rem hcl hrel hlen hpc hp hcont
  have hmx : c.s0.mem.length +
      (200 + 140 * c.cfg.M + 400 + 140 * c.cfg.M + 400 + 140 * c.cfg.M + 400) +
      140 * c.cfg.M + 400 ≤ c.cfg.maxMem := by
    have := hc.cfg_le; linarith
  exact tc_callBE_step c hBE 12 tcArgsD c.p.densBits (tvD0 c.p c.j) tcEnv_upd12 hA
    (by omega) (by omega) hc.facts.widths.2.2.1 hMW (by decide) hmx
    hext hcl hrel hlen hpc hp hcont

end Prefix

/-! ## Concrete body steps: records -/

section Records2

variable {lib : List MiniInstr}

def tcΔ6 (M : ℕ) : ℕ := 200 + 140 * M + 400 + 140 * M + 400 + 140 * M + 400 + 140 * M + 400
def tcΔ7 (M : ℕ) : ℕ := tcΔ6 M + 18 + 20
def tcΔ8 (M : ℕ) : ℕ := tcΔ7 M + 13 + 20
def tcΔ9 (M : ℕ) : ℕ := tcΔ8 M + tcBpVals.length * (30 + 12)
def tcΔ10 (M : ℕ) : ℕ := tcΔ9 M + tcTpVals.length * (810 + 12)
def tcΔ11 (M : ℕ) : ℕ := tcΔ10 M + argsMemCost tcArgsTm + tvTmCap M + 12

theorem argsMemCost_tcArgsTm : argsMemCost tcArgsTm = 1708 := by
  simp only [argsMemCost, tcArgsTm, tcNPow_memCost, MiniExpr.memCost]

theorem argsTimeCost_tcArgsTm : argsTimeCost tcArgsTm = 854 := by
  simp only [argsTimeCost, tcArgsTm, tcNPow_timeCost, MiniExpr.timeCost]

theorem tcΔ10_le (M : ℕ) : tcΔ10 M ≤ 560 * M + 13500 := by
  have h2 : tcBpVals.length = 18 := rfl
  have h3 : tcTpVals.length = 13 := rfl
  unfold tcΔ10 tcΔ9 tcΔ8 tcΔ7 tcΔ6
  rw [h2, h3]; omega

theorem tcΔ11_eq (M : ℕ) : tcΔ11 M = tcΔ10 M + 1720 + tvTmCap M := by
  unfold tcΔ11; rw [argsMemCost_tcArgsTm]; omega

theorem tc_a1 (c : TcCtx) (hc : c.Ok) :
    MiniStateOk lib (tcAlloc 13 18) c.cfg c.dataBits c.witBits
      (c.FI c.Mut0 (c.env c.base c.cOff c.jb c.tps c.cb c.dens 0 0 0) (tcΔ6 c.cfg.M))
      (fun s => ∃ pb, c.s0.mem.length ≤ pb ∧ pb + 18 ≤ s.mem.length ∧
        c.FI (fun a => c.Mut0 a ∨ (pb ≤ a ∧ a < pb + 18))
          (c.env c.base c.cOff c.jb c.tps c.cb c.dens pb 0 0) (tcΔ7 c.cfg.M) s) 7 := by
  have hcl := hc.cfg_le
  have hW := c.cfg.hMaxW
  have h18 : 18 < 2 ^ c.cfg.W := by linarith
  have hmx : c.s0.mem.length + tcΔ6 c.cfg.M + 18 + 30 ≤ c.cfg.maxMem := by
    unfold tcΔ6; linarith
  intro code hext off ms b rem hcl' hrel hlen hpc hp hcont
  exact tc_alloc_step c (Mut := c.Mut0) (env := c.env c.base c.cOff c.jb c.tps c.cb c.dens 0 0 0)
    (env' := fun pb => c.env c.base c.cOff c.jb c.tps c.cb c.dens pb 0 0)
    (Δ := tcΔ6 c.cfg.M) (lo := c.s0.mem.length) 13 18 (fun _ => tcEnv_upd13) h18 hmx
    hext hcl' hrel hlen hpc ⟨hp, hp.2.1.1⟩ hcont

theorem tc_a2 (c : TcCtx) (hc : c.Ok) (pb : ℕ) :
    MiniStateOk lib (tcAlloc 14 13) c.cfg c.dataBits c.witBits
      (fun s => pb + 18 ≤ s.mem.length ∧ c.FI (fun a => c.Mut0 a ∨ (pb ≤ a ∧ a < pb + 18))
          (c.env c.base c.cOff c.jb c.tps c.cb c.dens pb 0 0) (tcΔ7 c.cfg.M) s)
      (fun s => ∃ pt, pb + 18 ≤ pt ∧ pt + 13 ≤ s.mem.length ∧
        c.FI (fun a => (c.Mut0 a ∨ (pb ≤ a ∧ a < pb + 18)) ∨ (pt ≤ a ∧ a < pt + 13))
          (c.env c.base c.cOff c.jb c.tps c.cb c.dens pb pt 0) (tcΔ8 c.cfg.M) s) 7 := by
  have hcl := hc.cfg_le
  have hW := c.cfg.hMaxW
  have h13 : 13 < 2 ^ c.cfg.W := by linarith
  have hmx : c.s0.mem.length + tcΔ7 c.cfg.M + 13 + 30 ≤ c.cfg.maxMem := by
    unfold tcΔ7 tcΔ6; linarith
  intro code hext off ms b rem hcl' hrel hlen hpc hp hcont
  exact tc_alloc_step c (Mut := fun a => c.Mut0 a ∨ (pb ≤ a ∧ a < pb + 18))
    (env := c.env c.base c.cOff c.jb c.tps c.cb c.dens pb 0 0)
    (env' := fun pt => c.env c.base c.cOff c.jb c.tps c.cb c.dens pb pt 0)
    (Δ := tcΔ7 c.cfg.M) (lo := pb + 18) 14 13 (fun _ => tcEnv_upd14) h13 hmx
    hext hcl' hrel hlen hpc ⟨hp.2, hp.1⟩ hcont

end Records2

/-! ## Concrete body steps: stores -/

namespace TcCtx

/-- Locals after both allocations. -/
abbrev E8 (c : TcCtx) (pb pt : ℕ) : Fin 16 → ℕ :=
  c.env c.base c.cOff c.jb c.tps c.cb c.dens pb pt 0

/-- Mutable set after both allocations. -/
abbrev Mut2 (c : TcCtx) (pb pt : ℕ) : ℕ → Prop :=
  fun a => (c.Mut0 a ∨ (pb ≤ a ∧ a < pb + 18)) ∨ (pt ≤ a ∧ a < pt + 13)

variable {c : TcCtx}

theorem Ok.s0M (hc : c.Ok) : c.cfg.M + 18 ≤ c.s0.mem.length := by
  have := c.cfg.minAddr_ge; have := hc.hMin; have := hc.hfps0; omega

theorem Ok.lenW (hc : c.Ok) {Mut : ℕ → Prop} {env : Fin 16 → ℕ} {Δ : ℕ} {s : MiniState}
    (h : c.FI Mut env Δ s) (hΔ : Δ ≤ 1000 * (c.cfg.M + 2) + 20000) :
    s.mem.length < 2 ^ c.cfg.W := by
  have h1 := h.2.2
  have h2 := hc.cfg_le
  have h3 := c.cfg.hMaxW
  linarith

end TcCtx

section Stores2

variable {lib : List MiniInstr}

attribute [local irreducible] readBigEndian Nat.clog

theorem tcΔ8_le (M : ℕ) : tcΔ8 M ≤ 560 * M + 2000 := by
  unfold tcΔ8 tcΔ7 tcΔ6; omega

theorem tcΔ9_le (M : ℕ) : tcΔ9 M ≤ 560 * M + 2800 := by
  have h2 : tcBpVals.length = 18 := rfl
  unfold tcΔ9; rw [h2]; have := tcΔ8_le M; omega

theorem tc_bpVals (c : TcCtx) (hc : c.Ok) (pb pt : ℕ) :
    TcValsOk (fun s => pt + 13 ≤ s.mem.length ∧ ∃ Δ, c.FI (c.Mut2 pb pt) (c.E8 pb pt) Δ s)
      c.cfg c.witBits (c.E8 pb pt) c.bp.slot 0 tcBpVals := by
  obtain ⟨hM, hMW, hlay, hrec, -, hcOff, -⟩ := hc.lay
  have hv8 : ∀ (mem : List ℕ), TcOk c.cfg c.witBits mem (c.E8 pb pt) (.var 8) c.cOff :=
    fun _ => tcOk_var 8
  have hRp : ∀ (mem : List ℕ), TcOk c.cfg c.witBits mem (c.E8 pb pt) tcRp0E (c.cOff + 1) :=
    fun _ => tcOk_add (hv8 _) (tcOk_const (by omega)) (by omega)
  exact And.intro (fun s ⟨_, _, hs⟩ => hc.ld hs rfl (i := 24) (by decide) rfl) <|
    And.intro (fun s ⟨_, _, hs⟩ => hc.ld hs rfl (i := 3) (by decide) rfl) <|
    And.intro (fun s ⟨_, _, hs⟩ => hc.ld hs rfl (i := 25) (by decide) rfl) <|
    And.intro (fun s ⟨_, _, hs⟩ => hc.ld hs rfl (i := 18) (by decide) rfl) <|
    And.intro (fun s ⟨_, _, hs⟩ => hc.ld hs rfl (i := 11) (by decide) rfl) <|
    And.intro (fun s ⟨_, _, hs⟩ => hc.ld hs rfl (i := 10) (by decide) rfl) <|
    And.intro (fun s ⟨_, _, hs⟩ => hc.ld hs rfl (i := 8) (by decide) rfl) <|
    And.intro (fun s ⟨_, _, hs⟩ => hc.ld hs rfl (i := 12) (by decide) rfl) <|
    And.intro (fun s ⟨_, _, hs⟩ => hc.ld hs rfl (i := 13) (by decide) rfl) <|
    And.intro (fun s ⟨_, _, hs⟩ => hc.ld hs rfl (i := 19) (by decide) rfl) <|
    And.intro (fun _ _ => tcOk_congr (tcOk_var 9) rfl) <|
    And.intro (fun _ _ => tcOk_congr (tcOk_var 10) rfl) <|
    And.intro (fun _ _ => tcOk_congr (tcOk_var 11) rfl) <|
    And.intro (fun s _ => tcOk_congr (hRp s.mem) rfl) <|
    And.intro (fun s ⟨_, _, hs⟩ => tcOk_congr (tcOk_add (hRp s.mem)
      (hc.ld hs rfl (i := 17) (by decide) (v := c.p.rPrefLen) rfl) (by omega)) rfl) <|
    And.intro (fun _ _ => tcOk_congr (tcOk_var 2) rfl) <|
    And.intro (fun _ _ => tcOk_congr (tcOk_var 3) rfl) <|
    And.intro (fun s ⟨_, _, hs⟩ => hc.ld hs rfl (i := 14) (by decide) rfl) trivial

theorem tc_tpVals (c : TcCtx) (hc : c.Ok) (pb pt : ℕ) :
    TcValsOk (fun s => (TcCells s.mem pb 18 c.bp.slot ∧ pb + 18 ≤ s.mem.length) ∧
        ∃ Δ, c.FI (c.Mut2 pb pt) (c.E8 pb pt) Δ s)
      c.cfg c.witBits (c.E8 pb pt) c.tp.slot 0 tcTpVals := by
  obtain ⟨hM, hMW, hlay, hrec, -, hcOff, hd0⟩ := hc.lay
  have hT0le := (hc.facts.layout c.j hc.hyp.hj).2.1
  have ht0 : tvT0 c.p c.j = tvD0 c.p c.j + c.p.densBits := rfl
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := hc.facts.hq
  have hD := hc.facts.hD
  have hcaps := hc.facts.capsW
  have h2 : (2 : ℕ) < 2 ^ c.cfg.W := by omega
  have hM2 : c.cfg.M + 2 < 2 ^ c.cfg.W := by omega
  have hv8 : ∀ (mem : List ℕ), TcOk c.cfg c.witBits mem (c.E8 pb pt) (.var 8) c.cOff :=
    fun _ => tcOk_var 8
  have hRp : ∀ (mem : List ℕ), TcOk c.cfg c.witBits mem (c.E8 pb pt) tcRp0E (c.cOff + 1) :=
    fun _ => tcOk_add (hv8 _) (tcOk_const (by omega)) (by omega)
  have hb2 : ∀ s, (∃ Δ, c.FI (c.Mut2 pb pt) (c.E8 pb pt) Δ s) →
      TcOk c.cfg c.witBits s.mem (c.E8 pb pt) (.bin .mul (.const 2) (tcP 7)) (2 * c.p.b) :=
    fun s ⟨_, hs⟩ => tcOk_mul (tcOk_const h2) (hc.ld hs rfl (i := 7) (by decide) rfl) q7
  have hq : ∀ s, (∃ Δ, c.FI (c.Mut2 pb pt) (c.E8 pb pt) Δ s) →
      TcOk c.cfg c.witBits s.mem (c.E8 pb pt) tcQE (2 ^ c.p.m) :=
    fun s ⟨_, hs⟩ => tcOk_shl1 (hc.ld hs rfl (i := 3) (by decide) rfl) q12
  have hcf : ∀ s, (∃ Δ, c.FI (c.Mut2 pb pt) (c.E8 pb pt) Δ s) →
      TcOk c.cfg c.witBits s.mem (c.E8 pb pt) tcCoeffE ((2 * c.p.b + 1) * c.p.m) :=
    fun s ⟨Δ, hs⟩ => tcOk_mul (tcOk_add (hb2 s ⟨Δ, hs⟩) (tcOk_const (by omega)) (by omega))
      (hc.ld hs rfl (i := 3) (by decide) rfl) (by omega)
  exact And.intro (fun s ⟨_, _, hs⟩ => hc.ld hs rfl (i := 7) (by decide) rfl) <|
    And.intro (fun s ⟨_, h⟩ => tcOk_congr (hb2 s h) rfl) <|
    And.intro (fun s ⟨_, _, hs⟩ => hc.ld hs rfl (i := 20) (by decide) rfl) <|
    And.intro (fun s ⟨_, h⟩ => tcOk_congr (hq s h) rfl) <|
    And.intro (fun _ _ => tcOk_congr (tcOk_var 12) rfl) <|
    And.intro (fun s ⟨_, _, hs⟩ => tcOk_congr (tcOk_add (tcOk_add (tcOk_add (hRp s.mem)
      (hc.ld hs rfl (i := 17) (by decide) (v := c.p.rPrefLen) rfl) (by omega))
      (tcOk_mul (hc.ld hs rfl (i := 8) (by decide) (v := c.p.a) rfl)
        (hc.ld hs rfl (i := 19) (by decide) (v := c.p.Q) rfl) (by omega)) (by omega))
      (hc.ld hs rfl (i := 21) (by decide) (v := c.p.densBits) rfl) (by omega)) rfl) <|
    And.intro (fun s ⟨_, _, hs⟩ => hc.ld hs rfl (i := 22) (by decide) rfl) <|
    And.intro (fun s ⟨_, h⟩ => tcOk_congr (hcf s h) rfl) <|
    And.intro (fun s ⟨_, Δ, hs⟩ => tcOk_congr (tcOk_add (hcf s ⟨Δ, hs⟩)
      (tcOk_mul (tcOk_mul (hq s ⟨Δ, hs⟩) (hq s ⟨Δ, hs⟩) q2)
        (tcOk_add (tcOk_const (by omega)) (hc.ld hs rfl (i := 10) (by decide) (v := c.p.D) rfl)
          (by omega))
        q3) q9) rfl) <|
    And.intro (fun _ _ => tcOk_nPow 10 hcaps.1 hM2) <|
    And.intro (fun _ _ => tcOk_nPow 10 hcaps.1 hM2) <|
    And.intro (fun _ _ => tcOk_nPow 100 hcaps.2.1 hM2) <|
    And.intro (fun _ _ => tcOk_nPow 100 hcaps.2.1 hM2) trivial

theorem tc_st1 (c : TcCtx) (hc : c.Ok) (pb pt : ℕ) (hpb : c.s0.mem.length ≤ pb)
    (hpt : pb + 18 ≤ pt) :
    MiniStateOk lib (tcStores 13 0 tcBpVals) c.cfg c.dataBits c.witBits
      (fun s => pt + 13 ≤ s.mem.length ∧ c.FI (c.Mut2 pb pt) (c.E8 pb pt) (tcΔ8 c.cfg.M) s)
      (fun s => c.FI (c.Mut2 pb pt) (c.E8 pb pt) (tcΔ9 c.cfg.M) s ∧
        pb + 18 ≤ s.mem.length ∧ TcCells s.mem pb (0 + tcBpVals.length) c.bp.slot ∧
        pt + 13 ≤ s.mem.length)
      (tcBpVals.length * (30 + 8)) := by
  have hcl := hc.cfg_le
  have h8 := tcΔ8_le c.cfg.M
  have hmx : c.s0.mem.length + tcΔ8 c.cfg.M + tcBpVals.length * (30 + 12) + 12 ≤
      c.cfg.maxMem := by
    have h2 : tcBpVals.length = 18 := rfl
    rw [h2]; linarith
  have hcost : ∀ v ∈ tcBpVals, v.memCost ≤ 30 ∧ v.timeCost ≤ 30 := by decide
  intro code hext off ms b rem hcl' hrel hlen hpc hp hcont
  have hW : pb + 18 < 2 ^ c.cfg.W := by
    have := hc.lenW hp.2 (by linarith); linarith
  exact tc_stores_ok c hc (Mut := c.Mut2 pb pt) (env := c.E8 pb pt) 13 (ptr := pb) (n := 18)
    c.bp.slot (fun s => pt + 13 ≤ s.mem.length) 30 30 rfl hpb
    (fun _ h1 h2 => Or.inl (Or.inr ⟨h1, h2⟩)) hW (fun _ _ h hle _ => le_trans h hle)
    tcBpVals 0 (tcΔ8 c.cfg.M) (by decide) hcost (tc_bpVals c hc pb pt) hmx
    hext hcl' hrel hlen hpc ⟨hp.2, by omega, fun i hi => absurd hi (Nat.not_lt_zero _), hp.1⟩
    hcont

theorem tc_st2 (c : TcCtx) (hc : c.Ok) (pb pt : ℕ) (hpb : c.s0.mem.length ≤ pb)
    (hpt : pb + 18 ≤ pt) :
    MiniStateOk lib (tcStores 14 0 tcTpVals) c.cfg c.dataBits c.witBits
      (fun s => c.FI (c.Mut2 pb pt) (c.E8 pb pt) (tcΔ9 c.cfg.M) s ∧
        pb + 18 ≤ s.mem.length ∧ TcCells s.mem pb (0 + tcBpVals.length) c.bp.slot ∧
        pt + 13 ≤ s.mem.length)
      (fun s => c.FI (c.Mut2 pb pt) (c.E8 pb pt) (tcΔ10 c.cfg.M) s ∧
        pt + 13 ≤ s.mem.length ∧ TcCells s.mem pt (0 + tcTpVals.length) c.tp.slot ∧
        TcCells s.mem pb 18 c.bp.slot ∧ pb + 18 ≤ s.mem.length)
      (tcTpVals.length * (410 + 8)) := by
  have hcl := hc.cfg_le
  have h9 := tcΔ9_le c.cfg.M
  have hs0M := hc.s0M
  have hmx : c.s0.mem.length + tcΔ9 c.cfg.M + tcTpVals.length * (810 + 12) + 12 ≤
      c.cfg.maxMem := by
    have h3 : tcTpVals.length = 13 := rfl
    rw [h3]; linarith
  have hcost : ∀ v ∈ tcTpVals, v.memCost ≤ 810 ∧ v.timeCost ≤ 410 := by
    intro v hv
    simp only [tcTpVals, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | (rw [tcNPow_memCost, tcNPow_timeCost]; omega)
        | decide
  intro code hext off ms b rem hcl' hrel hlen hpc hp hcont
  have hW : pt + 13 < 2 ^ c.cfg.W := by
    have := hc.lenW hp.1 (by linarith); linarith
  exact tc_stores_ok c hc (Mut := c.Mut2 pb pt) (env := c.E8 pb pt) 14 (ptr := pt) (n := 13)
    c.tp.slot (fun s => TcCells s.mem pb 18 c.bp.slot ∧ pb + 18 ≤ s.mem.length) 810 410 rfl
    (by omega) (fun _ h1 h2 => Or.inr ⟨h1, h2⟩) hW
    (fun s s' ⟨hcells, hl⟩ hle hpres => ⟨fun i hi => by
      have h1 := hcells i hi
      have hlt := getElem?_some_lt h1
      rw [hpres (pb + i) hlt (Or.inl (by omega)) (by omega)]; exact h1, le_trans hl hle⟩)
    tcTpVals 0 (tcΔ9 c.cfg.M) (by decide) hcost (tc_tpVals c hc pb pt) hmx
    hext hcl' hrel hlen hpc
    ⟨hp.1, hp.2.2.2, fun i hi => absurd hi (Nat.not_lt_zero _), hp.2.2.1, hp.2.1⟩ hcont

end Stores2

/-! ## Concrete body steps: `checkT3Majority` call and return -/

section CallRet

variable {lib : List MiniInstr}

attribute [local irreducible] readBigEndian Nat.clog

theorem miniStateOk_exists_elim {α : Type} {blk : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {P : α → MiniState → Prop} {Q : MiniState → Prop} {c : ℕ}
    (h : ∀ a, MiniStateOk lib blk cfg dataBits witBits (P a) Q c) :
    MiniStateOk lib blk cfg dataBits witBits (fun s => ∃ a, P a s) Q c := by
  intro code hext off ms b rem hcl hrel hlen hpc hp hcont
  obtain ⟨a, hpa⟩ := hp
  exact h a hext hcl hrel hlen hpc hpa hcont

theorem miniStateOk_of_pure {φ : Prop} {blk : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {P Q : MiniState → Prop} {c : ℕ}
    (h : φ → MiniStateOk lib blk cfg dataBits witBits P Q c) :
    MiniStateOk lib blk cfg dataBits witBits (fun s => φ ∧ P s) Q c := by
  intro code hext off ms b rem hcl hrel hlen hpc hp hcont
  exact h hp.1 hext hcl hrel hlen hpc hp.2 hcont

theorem tcCells_get {mem : List ℕ} {ptr k : ℕ} {f : ℕ → ℕ} (h : TcCells mem ptr k f) {M : ℕ}
    (hM : M < ptr) :
    ∀ i, i < k → ptr + i < mem.length ∧ ptr + i ≠ M ∧ mem.getD (ptr + i) 0 = f i :=
  fun i hi => ⟨getElem?_some_lt (h i hi), by omega, getElem?_some_getD (h i hi)⟩

theorem tc_t3MemOk (c : TcCtx) (hc : c.Ok) {Mut : ℕ → Prop} {env : Fin 16 → ℕ} {Δ : ℕ}
    {s : MiniState} (hs : c.FI Mut env Δ s) (hΔ : Δ ≤ 1000 * (c.cfg.M + 2) + 20000)
    {pb pt : ℕ} (hpb : c.s0.mem.length ≤ pb) (hpt : pb + 18 ≤ pt)
    (hptl : pt + 13 ≤ s.mem.length) (hcT : TcCells s.mem pt 13 c.tp.slot)
    (hcB : TcCells s.mem pb 18 c.bp.slot)
    (_hpbl : pb + 18 ≤ s.mem.length) {tbl : Array (Array Bool)} {xPt : ℕ → ℕ}
    (hh : TvCertHyps c.cfg c.dataBits s.mem c.P c.j c.offPtr c.lenPtr c.xPtPtr c.wOff c.reply
      tbl xPt) :
    T3MemOk c.cfg s.mem pb pt c.xPtPtr c.bp c.tp tbl xPt := by
  have hW := hc.lenW hs hΔ
  have hs0M := hc.s0M
  have hgB := tcCells_get hcB (M := c.cfg.M) (by omega)
  have hgT := tcCells_get hcT (M := c.cfg.M) (by omega)
  obtain ⟨htoW, htlW, htbl, hpat⟩ := hh.hTbl
  exact ⟨⟨by omega, htoW, htlW, hgB, htbl, hpat⟩, by omega, hh.hX.1, hgT, hh.hX.2⟩

theorem tc_cert_eq (c : TcCtx) (hc : c.Ok) (tbl : Array (Array Bool)) (xPt : ℕ → ℕ)
    (htv : c.tp.Valid c.cfg c.bp) :
    (checkT3MajorityCert c.bp.irred c.bp.m c.bp.irredQ c.bp.logQ c.cfg.M c.tp.degBound
      c.bp.hIdx htv.2.1 (t3StageParam c.dataBits c.bp c.tp) tbl
      (fun i => if i < c.cfg.wLen then c.witBits i else false) c.wOff (fun idx => xPt idx.1)
      c.reply).1 = tvCertSpec c.cfg c.dataBits c.witBits c.j c.wOff c.reply tbl xPt := by
  have e := t3StageParam_tvStage c.cfg c.dataBits c.p c.j c.offPtr c.lenPtr
    (tvLayoutOk_of_facts hc.facts (tvShape_tvParams _) hc.hyp.hj)
  unfold tvCertSpec
  rw [tvCert_eq_cert _ _ hc.hyp.hv.ha, tvWf_tvWitList, ← e]
  rfl

theorem tc_ww (c : TcCtx) (hc : c.Ok) :
    c.wOff + c.tp.T + c.tp.T * c.tp.trialStride + 2 * c.bp.hIdx < 2 ^ c.cfg.W := by
  have h1 := hc.hyp.hwOff
  have h2 := hc.facts.wwin
  change c.wOff + c.p.T + c.p.T * ((2 * c.p.b + 1) * c.p.m + 2 ^ c.p.m * 2 ^ c.p.m * (1 + c.p.D)) +
    2 * c.p.hIdx < 2 ^ c.cfg.W
  generalize (c.cfg.M + 2) ^ 100 = X at h1 h2
  generalize c.p.T * ((2 * c.p.b + 1) * c.p.m + 2 ^ c.p.m * 2 ^ c.p.m * (1 + c.p.D)) = Y at h2 ⊢
  linarith

theorem tc_ctm {tmOff ttOff : ℕ} (c : TcCtx) (hc : c.Ok)
    (hTm : MiniSubSpec (checkT3MajorityCode ttOff) lib tmOff c.cfg c.dataBits c.witBits
      (CheckT3MajorityPre c.cfg) (CheckT3MajorityPost c.cfg c.dataBits c.witBits)
      (fun args => args.getD 5 0) (fun args => args.getD 6 0))
    (pb pt : ℕ) (hpb : c.s0.mem.length ≤ pb) (hpt : pb + 18 ≤ pt) :
    MiniStateOk lib (tcCall tmOff tcArgsTm 15) c.cfg c.dataBits c.witBits
      (fun s => c.FI (c.Mut2 pb pt) (c.E8 pb pt) (tcΔ10 c.cfg.M) s ∧
        pt + 13 ≤ s.mem.length ∧ TcCells s.mem pt (0 + tcTpVals.length) c.tp.slot ∧
        TcCells s.mem pb 18 c.bp.slot ∧ pb + 18 ≤ s.mem.length)
      (fun s => ∃ v, c.FI (c.Mut2 pb pt) (c.env c.base c.cOff c.jb c.tps c.cb c.dens pb pt v)
        (tcΔ11 c.cfg.M) s ∧ v < 2 ∧
        ∀ tbl xPt, TvCertHyps c.cfg c.dataBits c.orig.mem c.P c.j c.offPtr c.lenPtr c.xPtPtr
          c.wOff c.reply tbl xPt →
          v = if tvCertSpec c.cfg c.dataBits c.witBits c.j c.wOff c.reply tbl xPt then 1 else 0)
      (argsTimeCost tcArgsTm + tvTmCap c.cfg.M + 7) :=
  have hM2 : c.cfg.M + 2 < 2 ^ c.cfg.W := by have := hc.facts.widths.2.2.2; omega
  have hA : ∀ (mem : List ℕ), TcArgsOk c.cfg c.witBits mem (c.E8 pb pt) tcArgsTm
      [pb, pt, c.xPtPtr, c.wOff, c.reply, tvTmCap c.cfg.M, tvTmCap c.cfg.M] := fun _ =>
    tcArgsOk_cons (tcOk_var 13) (tcArgsOk_cons (tcOk_var 14) (tcArgsOk_cons (tcOk_var 4)
      (tcArgsOk_cons (tcOk_var 5) (tcArgsOk_cons (tcOk_var 6)
        (tcArgsOk_cons (tcOk_nPow 104 hc.facts.capsW.2.2 hM2)
          (tcArgsOk_cons (tcOk_nPow 104 hc.facts.capsW.2.2 hM2) tcArgsOk_nil))))))
  have hbpV := tvStageBP_valid c.cfg c.x c.offPtr c.lenPtr hc.facts (tvShape_tvParams _)
    hc.hyp.hj hc.hyp.hRange
  have htpV := tvStageTP_valid c.cfg c.x c.offPtr c.lenPtr hc.facts (tvShape_tvParams _)
    hc.hyp.hv hc.hyp.hj
  have hcapsV := tvStage_capsValid c.cfg c.x (j := c.j) c.offPtr c.lenPtr hc.facts
  have hΔ10 := tcΔ10_le c.cfg.M
  miniStateOk_callSet (i := 15) (argEs := tcArgsTm) (envOf := readEnv c.fp 16)
    (Δ := tcΔ10 c.cfg.M) (s0 := c.s0) (maxExtra := tvTmCap c.cfg.M)
    (maxTime := tvTmCap c.cfg.M) hTm
    (fun _ _ _ hfr h => checkT3MajorityPre_frameFalse hfr h)
    (fun _ _ _ _ _ _ h => checkT3MajorityPre_callPush h)
    (fun _ _ _ _ _ h01 _ h => checkT3MajorityPost_frame h01 h)
    (fun _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, hres, _⟩ => by rw [hres]; rfl)
    (fun s hs => by
      rw [miniFrameOk_readEnv_eq hs.1.1]
      dsimp only
      rw [(hA s.mem).2]
      have hmem := hc.mem
      have hl := hs.1.2.2
      have hT3 := tc_t3MemOk c hc hs.1 (by omega) hpb hpt hs.2.1 hs.2.2.1 hs.2.2.2.1
        hs.2.2.2.2 (hc.hypsAt hs.1 hc.hyp)
      refine ⟨hs.1, (hA s.mem).1, ⟨pb, pt, c.xPtPtr, c.wOff, c.reply, tvTmCap c.cfg.M,
        tvTmCap c.cfg.M, c.bp, c.tp, c.tbl, c.xPt, rfl, hbpV, htpV, hcapsV, hT3, tc_ww c hc,
        hc.hyp.hRep, hc.facts.tm.1, hc.facts.tm.2, hc.hyp.hShape⟩, le_refl _, le_refl _, ?_⟩
      change s.mem.length + argsMemCost tcArgsTm + tvTmCap c.cfg.M + 20 ≤ c.cfg.maxMem
      rw [argsMemCost_tcArgsTm]
      generalize tvTmCap c.cfg.M = T at hmem ⊢
      linarith)
    (fun s s' rv hs hf' _ hpost => by
      rw [miniFrameOk_readEnv_eq hs.1.1] at hf' hpost
      rw [(hA s.mem).2] at hpost
      obtain ⟨c1, t1, x1, w1, r1, m1, n1, v, ha, hres, hv2, hv⟩ := hpost
      simp only [List.cons.injEq, and_true] at ha hres
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ha
      subst hres
      have e : Function.update (c.E8 pb pt) 15 rv =
          c.env c.base c.cOff c.jb c.tps c.cb c.dens pb pt rv := tcEnv_upd15
      rw [e] at hf'
      refine ⟨rv, hf', hv2, fun tbl xPt hh => ?_⟩
      have hhs := hc.hypsAt hs.1 hh
      have hT3 := tc_t3MemOk c hc hs.1 (by omega) hpb hpt hs.2.1 hs.2.2.1 hs.2.2.2.1
        hs.2.2.2.2 hhs
      rw [hv c.bp c.tp tbl xPt htpV hbpV hT3 (tc_ww c hc) hh.hShape, tc_cert_eq c hc tbl xPt htpV])

/-- Postcondition of the body. -/
def TcCtx.Final (c : TcCtx) : MiniState → Prop := fun s' =>
  ∃ res, MiniMachineOk c.cfg c.Mut0 c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
    MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 16) c.s0 s' ∧
    s'.mem.length ≤ c.s0.mem.length + tvCertBodyMem c.cfg.M ∧
    TvCertPost c.cfg c.dataBits c.witBits c.orig.mem
      [c.P, c.j, c.offPtr, c.lenPtr, c.xPtPtr, c.wOff, c.reply] s'.mem res

theorem tc_ret (c : TcCtx) (hc : c.Ok) (pb pt : ℕ) (v : ℕ) :
    MiniStateOk lib tcRet c.cfg c.dataBits c.witBits
      (fun s => c.FI (c.Mut2 pb pt) (c.env c.base c.cOff c.jb c.tps c.cb c.dens pb pt v)
        (tcΔ11 c.cfg.M) s ∧ v < 2 ∧
        ∀ tbl xPt, TvCertHyps c.cfg c.dataBits c.orig.mem c.P c.j c.offPtr c.lenPtr c.xPtPtr
          c.wOff c.reply tbl xPt →
          v = if tvCertSpec c.cfg c.dataBits c.witBits c.j c.wOff c.reply tbl xPt then 1 else 0)
      c.Final ((MiniExpr.var 15 : MiniExpr 16).timeCost + 2) := by
  have hΔ10 := tcΔ10_le c.cfg.M
  have h11 := tcΔ11_eq c.cfg.M
  have hmem := hc.mem
  have h8 : (MiniExpr.var 15 : MiniExpr 16).memCost = 8 := rfl
  have hR : MiniStateOk lib tcRet c.cfg c.dataBits c.witBits
      (fun s => c.FI (c.Mut2 pb pt) (c.env c.base c.cOff c.jb c.tps c.cb c.dens pb pt v)
        (tcΔ11 c.cfg.M) s ∧ v < 2 ∧
        ∀ tbl xPt, TvCertHyps c.cfg c.dataBits c.orig.mem c.P c.j c.offPtr c.lenPtr c.xPtPtr
          c.wOff c.reply tbl xPt →
          v = if tvCertSpec c.cfg c.dataBits c.witBits c.j c.wOff c.reply tbl xPt then 1 else 0)
      (fun s' => ∃ res, MiniMachineOk c.cfg c.Mut0 c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
        MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 16) c.s0 s' ∧
        s'.mem.length ≤ c.s0.mem.length + tcΔ11 c.cfg.M + (MiniExpr.var 15 : MiniExpr 16).memCost +
          4 ∧
        TvCertPost c.cfg c.dataBits c.witBits c.orig.mem
          [c.P, c.j, c.offPtr, c.lenPtr, c.xPtPtr, c.wOff, c.reply] s'.mem res)
      ((MiniExpr.var 15 : MiniExpr 16).timeCost + 2) :=
    FieldSubroutines.miniStateOk_returnExpr_shrink (e := .var 15)
      (envOf := readEnv c.fp 16) (Δ := tcΔ11 c.cfg.M) (s0 := c.s0) (OrigMut := c.Mut0)
      (Mut := c.Mut2 pb pt) (fp := c.fp) (vs := c.vs) (cs := c.cs)
      (PostMem := fun _ a m r => TvCertPost c.cfg c.dataBits c.witBits c.orig.mem a m r)
      (args := [c.P, c.j, c.offPtr, c.lenPtr, c.xPtPtr, c.wOff, c.reply])
      (fun _ h => Or.inl (Or.inl h)) hc.hBound
      (fun s hs => by
        rw [miniFrameOk_readEnv_eq hs.1.1]
        refine ⟨hs.1, trivial, ?_⟩
        have hl := hs.1.2.2
        rw [h8]
        rw [h11] at hl
        generalize tvTmCap c.cfg.M = T at hmem hl
        linarith)
      (fun s s' hs _ _ => by
        rw [miniFrameOk_readEnv_eq hs.1.1]
        exact ⟨c.P, c.j, c.offPtr, c.lenPtr, c.xPtPtr, c.wOff, c.reply, v, rfl, rfl, hs.2.1,
          hs.2.2⟩)
  intro code hext off ms b rem hcl hrel hlen hpc hp hcont
  refine hR hext hcl hrel hlen hpc hp (fun ms' hpc' hq => hcont ms' hpc' ?_)
  obtain ⟨res, h1, h2, h3, h4⟩ := hq
  refine ⟨res, h1, h2, ?_, h4⟩
  rw [h8, h11] at h3
  unfold tvCertBodyMem
  generalize tvTmCap c.cfg.M = T at h3 ⊢
  linarith

end CallRet

/-! ## Assembly -/

section Assembly

variable {lib : List MiniInstr}

theorem tc_tail {tmOff ttOff : ℕ} (c : TcCtx) (hc : c.Ok)
    (hTm : MiniSubSpec (checkT3MajorityCode ttOff) lib tmOff c.cfg c.dataBits c.witBits
      (CheckT3MajorityPre c.cfg) (CheckT3MajorityPost c.cfg c.dataBits c.witBits)
      (fun args => args.getD 5 0) (fun args => args.getD 6 0))
    (pb pt : ℕ) (hpb : c.s0.mem.length ≤ pb) (hpt : pb + 18 ≤ pt) :
    MiniStateOk lib (seqMini (tcStores 13 0 tcBpVals) (seqMini (tcStores 14 0 tcTpVals)
        (seqMini (tcCall tmOff tcArgsTm 15) tcRet))) c.cfg c.dataBits c.witBits
      (fun s => pt + 13 ≤ s.mem.length ∧ c.FI (c.Mut2 pb pt) (c.E8 pb pt) (tcΔ8 c.cfg.M) s)
      c.Final (tvTmCap c.cfg.M + 7000) :=
  miniStateOk_post (miniStateOk_seq (tc_st1 c hc pb pt hpb hpt)
    (miniStateOk_seq (tc_st2 c hc pb pt hpb hpt) (miniStateOk_seq (tc_ctm c hc hTm pb pt hpb hpt)
      (miniStateOk_exists_elim fun v => tc_ret c hc pb pt v)))) (fun _ h => h) (by
    have h2 : tcBpVals.length = 18 := rfl
    have h3 : tcTpVals.length = 13 := rfl
    have h4 : (MiniExpr.var 15 : MiniExpr 16).timeCost = 4 := rfl
    rw [h2, h3, h4, argsTimeCost_tcArgsTm]
    generalize tvTmCap c.cfg.M = T
    linarith)

theorem tc_mid {tmOff ttOff : ℕ} (c : TcCtx) (hc : c.Ok)
    (hTm : MiniSubSpec (checkT3MajorityCode ttOff) lib tmOff c.cfg c.dataBits c.witBits
      (CheckT3MajorityPre c.cfg) (CheckT3MajorityPost c.cfg c.dataBits c.witBits)
      (fun args => args.getD 5 0) (fun args => args.getD 6 0))
    (pb : ℕ) (hpb : c.s0.mem.length ≤ pb) :
    MiniStateOk lib (seqMini (tcAlloc 14 13) (seqMini (tcStores 13 0 tcBpVals)
        (seqMini (tcStores 14 0 tcTpVals) (seqMini (tcCall tmOff tcArgsTm 15) tcRet))))
      c.cfg c.dataBits c.witBits
      (fun s => pb + 18 ≤ s.mem.length ∧ c.FI (fun a => c.Mut0 a ∨ (pb ≤ a ∧ a < pb + 18))
          (c.env c.base c.cOff c.jb c.tps c.cb c.dens pb 0 0) (tcΔ7 c.cfg.M) s)
      c.Final (7 + (tvTmCap c.cfg.M + 7000)) :=
  miniStateOk_seq (tc_a2 c hc pb)
    (miniStateOk_exists_elim fun pt => miniStateOk_of_pure fun hpt =>
      tc_tail c hc hTm pb pt hpb hpt)

theorem tc_body {beOff tmOff ttOff : ℕ} (c : TcCtx) (hc : c.Ok)
    (hBE : MiniSubSpec readBEDataSliceCode lib beOff c.cfg c.dataBits c.witBits (BEPre c.cfg)
      (BEPost c.dataBits) BEMem BETime)
    (hTm : MiniSubSpec (checkT3MajorityCode ttOff) lib tmOff c.cfg c.dataBits c.witBits
      (CheckT3MajorityPre c.cfg) (CheckT3MajorityPost c.cfg c.dataBits c.witBits)
      (fun args => args.getD 5 0) (fun args => args.getD 6 0)) :
    MiniStateOk lib (tvCertBody beOff tmOff) c.cfg c.dataBits c.witBits
      (c.FI c.Mut0 (c.env 0 0 0 0 0 0 0 0 0) 0) c.Final (tvCertBodyTime c.cfg.M) :=
  miniStateOk_post (miniStateOk_seq (tc_s1 c hc) (miniStateOk_seq (tc_s2 c hc)
    (miniStateOk_seq (tc_c1 c hc hBE) (miniStateOk_seq (tc_c2 c hc hBE)
    (miniStateOk_seq (tc_c3 c hc hBE) (miniStateOk_seq (tc_c4 c hc hBE)
    (miniStateOk_seq (tc_a1 c hc) (miniStateOk_exists_elim fun pb =>
      miniStateOk_of_pure fun hpb => tc_mid c hc hTm pb hpb))))))))
    (fun _ h => h) (by
      have t1 : tcBaseE.timeCost = 22 := rfl
      have t2 : tcCOffE.timeCost = 20 := rfl
      have t3 : argsTimeCost tcArgsJ = 13 := rfl
      have t4 : argsTimeCost tcArgsT = 21 := rfl
      have t5 : argsTimeCost tcArgsC = 7 := rfl
      have t6 : argsTimeCost tcArgsD = 39 := rfl
      rw [t1, t2, t3, t4, t5, t6]
      unfold tvCertBodyTime
      generalize tvTmCap c.cfg.M = T
      linarith)

end Assembly

/-! ## Main theorem -/

/-- **`tvCert` subroutine spec.**  `tvCertCode beOff tmOff` with args
`[P, j, offPtr, lenPtr, xPtPtr, wOff, reply]` returns `[v]` with
`v = if tvCertSpec .. then 1 else 0` (the stage-`j` certificate check `tvCert` of
`transferVerifies`), in the `miniSubSpec_appendSubLib` shape. -/
theorem tvCert_execOk {lib : List MiniInstr} {beOff ttOff tmOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hBE : MiniSubSpec readBEDataSliceCode lib beOff cfg dataBits witBits (BEPre cfg)
      (BEPost dataBits) BEMem BETime)
    (hTm : MiniSubSpec (checkT3MajorityCode ttOff) lib tmOff cfg dataBits witBits
      (CheckT3MajorityPre cfg) (CheckT3MajorityPost cfg dataBits witBits)
      (fun args => args.getD 5 0) (fun args => args.getD 6 0)) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (tvCertCode beOff tmOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          TvCertPre cfg dataBits s.mem args ∧ s.mem.length + tvCertMem cfg.M + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvCertMem cfg.M ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          TvCertPost cfg dataBits witBits s.mem args s'.mem res)
        (fun _ => tvCertTime cfg.M) :=
  miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 7) (K := 16)
    (fun _ => tvCertBodyMem cfg.M) (fun _ => tvCertBodyTime cfg.M)
    (body := tvCertBody beOff tmOff) (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (PreMem := TvCertPre cfg dataBits) (PostMem := TvCertPost cfg dataBits witBits)
    (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, _, _, _, hargs, _⟩ => by rw [hargs]; rfl)
    (fun Mut0 a0 vs0 cs0 fp orig s0 _ hfp horigFp hfps0 hBound hfr0 hpre => by
      rcases hpre with ⟨P, j, o, l, xp, wo, rep, tbl, xPt, rfl, hh⟩
      intro code hext off ms b rem hcl hrel hlenC hpc hp hcont
      obtain ⟨hf, hmm⟩ := hp
      have hs0 := hf.2.1.1
      have hmax : s0.mem.length + tvCertBodyMem cfg.M ≤ cfg.maxMem := by
        generalize tvCertBodyMem cfg.M = T at hmm ⊢
        linarith
      let c : TcCtx := ⟨cfg, dataBits, witBits, Mut0, vs0, cs0, fp, orig, s0, P, j, o, l, xp, wo,
        rep, tbl, xPt⟩
      have hc : c.Ok := ⟨hfp, horigFp, hfps0, hBound, hfr0, hh, tvFacts_of_hyp ⟨hh.hW, hh.hv⟩,
        hmax⟩
      have henv : (fun k : Fin 16 => ([P, j, o, l, xp, wo, rep] : List ℕ).getD k.1 0) =
          c.env 0 0 0 0 0 0 0 0 0 := by
        funext k; fin_cases k <;> rfl
      rw [henv] at hf
      exact tc_body c hc hBE hTm hext hcl hrel hlenC hpc hf hcont)

/-- `tvCert_execOk` instantiated with the library specs (`CoreSpecs`, `T3Specs`). -/
theorem tvCert_execOk_specs {lib : List MiniInstr} {tOffs : T3Offsets} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} (hC : CoreSpecs lib coreOffs cfg dataBits witBits)
    (hT : T3Specs lib tOffs cfg dataBits witBits) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (tvCertCode coreOffs.offReadBEData tOffs.offCheckT3Majority) cfg
        dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          TvCertPre cfg dataBits s.mem args ∧ s.mem.length + tvCertMem cfg.M + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvCertMem cfg.M ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          TvCertPost cfg dataBits witBits s.mem args s'.mem res)
        (fun _ => tvCertTime cfg.M) :=
  tvCert_execOk hC.specReadBEData hT.specCheckT3Majority

end Superlinear.ComputationBridge.TransferCert
