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

public import Superlinear.ComputationBridge.Prog2Glue
public import Superlinear.ComputationBridge.TransferAudit
public import Superlinear.ComputationBridge.TransferJobs

/-!
# Width, Witness/Data-View, and Polynomial Cost Bridges for Program 2 Assembly

Connects `Prog2Glue` (`targetW`, `finDataBits`, `listWitBits`) to `TransferSetup`, `TransferCert`,
`TransferAudit`, `TransferJobs`, and the `t5Schedule` width requirement above a single threshold
`tvM0 := 2 ^ 25`, and establishes polynomial upper bounds `(M + 2) ^ e` on all subroutine `Mem`
and `Time` costs (plus the unconditional `tvAuditCapMem`/`tvAuditCapTime` wrapper).
-/

@[expose] public section

namespace Superlinear.ComputationBridge.TransferBounds

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.WordRAM
open Superlinear.ComputationBridge.MiniCEK Superlinear.ComputationBridge.MiniLib
open CoreSubroutines FieldSubroutines CircuitAndRAMSubroutines Prog2Reduction Prog2Glue
open Superlinear.ComputationBridge.TransferSpec Superlinear.ComputationBridge.TransferSetup
open Superlinear.ComputationBridge.TransferCert Superlinear.ComputationBridge.TransferAudit
open Superlinear.ComputationBridge.TransferJobs

/-- Concrete threshold `M₀ = 2 ^ 25` ensuring all constant factors fit cleanly below `M + 2`. -/
def tvM0 : ℕ := 2 ^ 25

/-! ## Generic power and `targetW` helpers -/

section Helpers

theorem pow_targetW_lt {M e : ℕ} (he : e ≤ 1299) : (M + 2) ^ e < 2 ^ targetW M :=
  lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by omega)) (pow_targetW_ge M)

private theorem m0_ge {M : ℕ} (hM : tvM0 ≤ M) : 33554432 ≤ M + 2 := by
  unfold tvM0 at hM; omega

private theorem clog_two_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n)).le

private theorem pow_clog_two_lt {n : ℕ} (hn : 2 ≤ n) : 2 ^ Nat.clog 2 n < 2 * n := by
  have hp : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have heq : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
    conv_lhs => rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  omega

private theorem two_pow_mul_le {B e k : ℕ} (h : 2 ^ e ≤ B) : 2 ^ (e * k) ≤ B ^ k := by
  rw [Nat.pow_mul]; exact Nat.pow_le_pow_left h k

private theorem two_pow_200_le {B : ℕ} (hB : 33554432 ≤ B) : 2 ^ 200 ≤ B ^ 10 :=
  two_pow_mul_le (e := 20) (k := 10) (le_trans (by decide) (by omega : 1048576 ≤ B))

private theorem two_pow_64_le {B : ℕ} (hB : 33554432 ≤ B) : 2 ^ 64 ≤ B ^ 3 :=
  le_trans (Nat.pow_le_pow_right (by decide) (by decide : 64 ≤ 66))
    (two_pow_mul_le (e := 22) (k := 3) (le_trans (by decide) (by omega : 4194304 ≤ B)))

private theorem two_pow_40_le {B : ℕ} (hB : 33554432 ≤ B) : 2 ^ 40 ≤ B ^ 2 :=
  two_pow_mul_le (e := 20) (k := 2) (le_trans (by decide) (by omega : 1048576 ≤ B))

private theorem two_pow_30_le {B : ℕ} (hB : 33554432 ≤ B) : 2 ^ 30 ≤ B ^ 2 :=
  two_pow_mul_le (e := 15) (k := 2) (le_trans (by decide) (by omega : 32768 ≤ B))

private theorem two_pow_28_le {B : ℕ} (hB : 33554432 ≤ B) : 2 ^ 28 ≤ B ^ 2 :=
  le_trans (Nat.pow_le_pow_right (by decide) (by decide)) (two_pow_30_le hB)

/-- Opaque wrapper for `B ^ k` so `whnf`/`omega`/`linarith` never unfold large exponents. -/
private def bp (B k : ℕ) : ℕ := B ^ k

private theorem bp_def (B k : ℕ) : bp B k = B ^ k := rfl
private theorem bp_1 (B : ℕ) : bp B 1 = B := Nat.pow_one B
private theorem bp_add (B i j : ℕ) : bp B (i + j) = bp B i * bp B j := Nat.pow_add B i j
private theorem bp_mono {B i j : ℕ} (hB : 1 ≤ B) (h : i ≤ j) : bp B i ≤ bp B j :=
  Nat.pow_le_pow_right hB h
private theorem bp_pos {B i : ℕ} (hB : 1 ≤ B) : 1 ≤ bp B i := Nat.one_le_pow _ _ hB

private theorem bp_le {B x i j : ℕ} (hB : 1 ≤ B) (hx : x ≤ bp B i) (h : i ≤ j) : x ≤ bp B j :=
  le_trans hx (bp_mono hB h)

private theorem bp_c {B c j : ℕ} (hB : 1 ≤ B) (hc : c ≤ B) (hj : 1 ≤ j) : c ≤ bp B j :=
  le_trans (by rwa [bp_1]) (bp_mono hB hj)

private theorem bp_mul {B x y i j k : ℕ} (hx : x ≤ bp B i) (hy : y ≤ bp B j) (hk : i + j = k) :
    x * y ≤ bp B k := by
  subst hk; rw [bp_add]; exact Nat.mul_le_mul hx hy

private theorem bp_sc {B x c i : ℕ} (hc : c ≤ B) (hx : x ≤ c * bp B i) : x ≤ bp B (i + 1) := by
  rw [bp_add, bp_1]; exact le_trans hx (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hc)

private theorem bp_sum2 {B x y i : ℕ} (hB : 2 ≤ B) (hx : x ≤ bp B i) (hy : y ≤ bp B i) :
    x + y ≤ bp B (i + 1) := bp_sc hB (by omega)

private theorem bp_succ {B x i : ℕ} (hB : 2 ≤ B) (hx : x ≤ bp B i) : x + 1 ≤ bp B (i + 1) :=
  bp_sum2 hB hx (bp_pos (by omega))

private theorem bp_2 {B : ℕ} : bp B 2 = B * B := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, bp_add, bp_1]

private theorem bp_lin {B c x d i : ℕ} (hB : 33554432 ≤ B) (hc : c ≤ B / 2) (hd : d ≤ B / 2)
    (hx : x ≤ bp B i) : c * x + d ≤ bp B (i + 1) := by
  have h1 : 1 ≤ bp B i := bp_pos (by omega)
  have h2 : c * x ≤ c * bp B i := Nat.mul_le_mul_left c hx
  have h3 : d ≤ d * bp B i := Nat.le_mul_of_pos_right d h1
  have h4 : c * bp B i + d * bp B i = (c + d) * bp B i := (Nat.add_mul c d _).symm
  exact bp_sc (c := c + d) (by omega) (by omega)

private theorem tvP_k_eq (M : ℕ) : (tvParams M).k = natRoot200 M := rfl
private theorem tvP_m_eq (M : ℕ) : (tvParams M).m = 40 * Nat.clog 2 (M + 2) := rfl
private theorem tvP_b_eq (M : ℕ) :
    (tvParams M).b = 2 * (2 * natRoot200 M +
      3 * (1 + 4 * Nat.clog 2 (natRoot200 M + 2) + 2 * (natRoot200 M + 1) +
        (natRoot200 M + 1))) := rfl
private theorem tvP_a_eq (M : ℕ) : (tvParams M).a = ((tvParams M).b + 1) * (tvParams M).m := rfl
private theorem tvP_tbl_eq (M : ℕ) :
    (tvParams M).tblEntries =
      ((M + 2) ^ 2 + 1) * (32 * Nat.clog 2 (M + 2) + (2 * (40 * Nat.clog 2 (M + 2)) + 1)) := rfl
private theorem tvP_logQ_eq (M : ℕ) :
    (tvParams M).logQ = max (Nat.clog 2 ((tvParams M).a + 2))
      ((Nat.clog 2 ((tvParams M).tblEntries + 2) + 30) / 31) := rfl

end Helpers

attribute [local irreducible] bp tvParams natRoot200 Nat.clog t5Schedule findIrredF2

/-! ## Width bridges -/

section Width

theorem tvWidthOk_of_targetW {cfg : MiniCfg} (hW : cfg.W = targetW cfg.M) (hM : tvM0 ≤ cfg.M) :
    TVWidthOk cfg := by
  have hB := m0_ge hM
  refine ⟨?_, ?_, ?_⟩
  · rw [hW]; exact pow_targetW_lt (by decide)
  · rw [hW]
    have h1 : 2 ^ 200 ≤ bp (cfg.M + 2) 10 := by rw [bp_def]; exact two_pow_200_le hB
    have h2 : cfg.M + 1 ≤ bp (cfg.M + 2) 1 := by rw [bp_1]; omega
    have h3 : 2 ^ 200 * (cfg.M + 1) ≤ bp (cfg.M + 2) 11 := bp_mul h1 h2 rfl
    rw [bp_def] at h3; exact lt_of_le_of_lt h3 (pow_targetW_lt (by decide))
  · rw [hW]; unfold targetW; omega

theorem tvArithHyp_of_targetW {cfg : MiniCfg} (hW : cfg.W = targetW cfg.M) :
    tvM0 ≤ cfg.M → tvValid cfg.M (tvParams cfg.M) → TvArithHyp cfg.M cfg.W :=
  fun _ hv => ⟨hW ▸ pow_targetW_lt (by decide), hv⟩

theorem tvAuditWidth_of_targetW {cfg : MiniCfg} (hW : cfg.W = targetW cfg.M) (hM : tvM0 ≤ cfg.M) :
    TVAuditWidth cfg :=
  ⟨tvWidthOk_of_targetW hW hM, hW ▸ pow_targetW_lt (by decide)⟩

theorem jobsWidthOk_of_targetW {cfg : MiniCfg} (hW : cfg.W = targetW cfg.M) (hM : tvM0 ≤ cfg.M) :
    JobsWidthOk cfg := by
  have hB := m0_ge hM
  refine ⟨?_, ?_, ?_⟩
  · rw [hW]; unfold targetW; omega
  · rw [hW]
    have h1 : 2 ^ 64 ≤ bp (cfg.M + 2) 3 := by rw [bp_def]; exact two_pow_64_le hB
    have h2 : 2 ^ 64 * bp (cfg.M + 2) 16 ≤ bp (cfg.M + 2) 19 := bp_mul h1 le_rfl rfl
    rw [bp_def, bp_def] at h2; exact lt_of_le_of_lt h2 (pow_targetW_lt (by decide))
  · exact (tvWidthOk_of_targetW hW hM).hRoot

theorem t5SchedWidth_of_targetW {cfg : MiniCfg} (hW : cfg.W = targetW cfg.M) (hM : tvM0 ≤ cfg.M) :
    2 ^ 28 * ((tvParams cfg.M).k + 2) ^ 4 < 2 ^ cfg.W := by
  have hB := m0_ge hM
  rw [hW, tvP_k_eq]
  have hk : natRoot200 cfg.M ≤ cfg.M := natRoot200_le cfg.M
  have h1 : 2 ^ 28 ≤ bp (cfg.M + 2) 2 := by rw [bp_def]; exact two_pow_28_le hB
  have h2 : (natRoot200 cfg.M + 2) ^ 4 ≤ bp (cfg.M + 2) 4 := by
    rw [bp_def]; exact Nat.pow_le_pow_left (by omega) 4
  have h3 := bp_mul h1 h2 (k := 6) rfl
  rw [bp_def] at h3; exact lt_of_le_of_lt h3 (pow_targetW_lt (by decide))

end Width

/-! ## Witness and data-view bridges -/

section Views

theorem tvDataX_finDataBits (cfg : MiniCfg) (x : Fin cfg.M → Bool) :
    tvDataX cfg (finDataBits x) = x := by
  funext i; exact dif_pos i.isLt

theorem tvx_finDataBits (cfg : MiniCfg) (x : Fin cfg.M → Bool) :
    tvx cfg (finDataBits x) = x :=
  tvDataX_finDataBits cfg x

theorem tvWitList_listWitBits (cfg : MiniCfg) (w : List Bool) (hw : cfg.wLen = w.length) :
    tvWitList cfg (listWitBits w) = w := by
  apply List.ext_getElem
  · simp [tvWitList, hw]
  · intro i hi1 hi2
    simp [tvWitList, listWitBits, List.getD_eq_getElem?_getD, hi2]

theorem tvPay_eq_finDataBits (M : ℕ) (x : Fin M → Bool) :
    (fun j : Fin (M / 2) => finDataBits x (1 + j.1)) = tvPay M x := rfl

theorem extractDiagJobs_finDataBits (cfg : MiniCfg) (x : Fin cfg.M → Bool) :
    extractDiagJobs cfg.M (fun j : Fin (cfg.M / 2) => finDataBits x (1 + j.1)) =
      extractDiagJobs cfg.M (tvPay cfg.M x) := rfl

end Views

/-! ## Unconditional parameter and `findIrred` bounds -/

section ParamsAndIrred

private theorem tvP_uncond_le {M : ℕ} (hM : tvM0 ≤ M) :
    (tvParams M).m ≤ bp (M + 2) 2 ∧ (tvParams M).b ≤ bp (M + 2) 2 ∧
    (tvParams M).a ≤ bp (M + 2) 5 ∧ (tvParams M).tblEntries ≤ bp (M + 2) 6 ∧
    (tvParams M).logQ ≤ 40 * Nat.clog 2 (M + 2) ∧ (tvParams M).logQ ≤ bp (M + 2) 2 := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = M + 2 := ⟨_, rfl⟩
  have hB : 33554432 ≤ B := hBdef ▸ m0_ge hM
  obtain ⟨L, hLdef⟩ : ∃ L, L = Nat.clog 2 (M + 2) := ⟨_, rfl⟩
  have hL : L ≤ B := by rw [hLdef, hBdef]; exact clog_two_le (M + 2)
  have hk : natRoot200 M ≤ M := natRoot200_le M
  have hlQ : Nat.clog 2 (natRoot200 M + 2) ≤ L := by
    rw [hLdef]; exact Nat.clog_mono_right 2 (by omega)
  have hB1 : B ≤ bp B 1 := by rw [bp_1]
  have hm : (tvParams M).m ≤ bp B 2 := by
    rw [tvP_m_eq, ← hLdef]
    exact le_trans (by omega : 40 * L ≤ 40 * B + 0) (bp_lin hB (by omega) (by omega) hB1)
  have hbP : (tvParams M).b ≤ bp B 2 := by
    have hbb : (tvParams M).b ≤ 46 * B + 0 := by rw [tvP_b_eq]; omega
    exact le_trans hbb (bp_lin hB (by omega) (by omega) hB1)
  have ha : (tvParams M).a ≤ bp B 5 := by
    rw [tvP_a_eq]; exact bp_mul (bp_succ (by omega) hbP) hm rfl
  have htbl : (tvParams M).tblEntries ≤ bp B 6 := by
    rw [tvP_tbl_eq, ← hLdef, ← hBdef, ← bp_def]
    have h1 : bp B 2 + 1 ≤ bp B 3 := bp_succ (by omega) le_rfl
    have h2 : 32 * L + (2 * (40 * L) + 1) ≤ bp B 2 :=
      le_trans (by omega : _ ≤ 112 * B + 1) (bp_lin hB (by omega) (by omega) hB1)
    exact bp_le (by omega) (bp_mul h1 h2 rfl) (by decide)
  have hBL : B ≤ 2 ^ L := by rw [hBdef, hLdef]; exact Nat.le_pow_clog (by decide) (M + 2)
  have hcA : Nat.clog 2 ((tvParams M).a + 2) ≤ 6 * L := by
    have h1 : (tvParams M).a + 2 ≤ bp B 6 :=
      bp_sum2 (by omega) ha (bp_c (by omega) (by omega) (by decide))
    rw [bp_def] at h1
    have h2 : B ^ 6 ≤ 2 ^ (6 * L) := by
      rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left hBL 6
    exact Nat.clog_le_of_le_pow (le_trans h1 h2)
  have hcT : Nat.clog 2 ((tvParams M).tblEntries + 2) ≤ 7 * L := by
    have h1 : (tvParams M).tblEntries + 2 ≤ bp B 7 :=
      bp_sum2 (by omega) htbl (bp_c (by omega) (by omega) (by decide))
    rw [bp_def] at h1
    have h2 : B ^ 7 ≤ 2 ^ (7 * L) := by
      rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left hBL 7
    exact Nat.clog_le_of_le_pow (le_trans h1 h2)
  have hlogQ : (tvParams M).logQ ≤ 40 * L := by rw [tvP_logQ_eq]; omega
  have hlogQP : (tvParams M).logQ ≤ bp B 2 := by
    have hm' := hm; rw [tvP_m_eq, ← hLdef] at hm'; exact le_trans hlogQ hm'
  rw [hBdef, hLdef] at *
  exact ⟨hm, hbP, ha, htbl, hlogQ, hlogQP⟩

private theorem two_pow_40clog_le {M : ℕ} (hM : tvM0 ≤ M) :
    2 ^ (40 * Nat.clog 2 (M + 2)) ≤ bp (M + 2) 42 := by
  have hB := m0_ge hM
  have hlt : 2 ^ Nat.clog 2 (M + 2) < 2 * (M + 2) := pow_clog_two_lt (by omega)
  have h1 : 2 ^ (40 * Nat.clog 2 (M + 2)) ≤ 2 ^ 40 * (M + 2) ^ 40 := by
    rw [Nat.mul_comm, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (le_of_lt hlt) 40
  have h2 : 2 ^ 40 ≤ bp (M + 2) 2 := by rw [bp_def]; exact two_pow_40_le hB
  rw [← bp_def (M + 2) 40] at h1
  exact le_trans h1 (bp_mul h2 (j := 40) le_rfl rfl)

private theorem findIrred_core {B d step : ℕ} (hB : 33554432 ≤ B)
    (h2d : 2 ^ d ≤ bp B 42) (hst : step ≤ bp B 5) :
    (2 ^ d + 1) * step + 200 ≤ bp B 50 := by
  have hmul : (2 ^ d + 1) * step ≤ bp B 48 := bp_mul (bp_succ (by omega) h2d) hst rfl
  exact bp_le (by omega)
    (bp_sum2 (by omega) hmul (bp_c (by omega) (by omega) (by decide))) (by decide)

theorem findIrredMem_le {M d : ℕ} (hM : tvM0 ≤ M) (hd : d ≤ 40 * Nat.clog 2 (M + 2)) :
    findIrredMem d ≤ (M + 2) ^ 50 := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = M + 2 := ⟨_, rfl⟩
  have hB : 33554432 ≤ B := hBdef ▸ m0_ge hM
  have hdL : d ≤ 40 * B := le_trans hd (Nat.mul_le_mul_left 40 (by rw [hBdef]; exact clog_two_le _))
  have hstep : isIrredStepMem d ≤ bp B 3 := by
    unfold isIrredStepMem
    have hdd : d * d ≤ 1600 * (B * B) := by have := Nat.mul_le_mul hdL hdL; linarith
    have h1 : d * (d * 370 + 520) + (2 * d + 4) * ((d + 1) * 130 + 360) + 920 ≤
        2000000 * (B * B) + 2000000 := by
      have : B ≤ B * B := Nat.le_mul_self B
      nlinarith
    rw [← bp_2] at h1
    exact le_trans h1 (bp_lin hB (by omega) (by omega) le_rfl)
  have hfstep : findIrredStepMem d ≤ bp B 5 := by
    unfold findIrredStepMem isIrredMem
    have h1 : d / 2 + 1 ≤ 40 * B := by omega
    have hprod : (d / 2 + 1) * isIrredStepMem d ≤ 40 * (B * bp B 3) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul h1 hstep
    have h4 : B * bp B 3 = bp B 4 := by rw [show (4 : ℕ) = 1 + 3 from rfl, bp_add, bp_1]
    rw [h4] at hprod
    exact le_trans (by omega : _ ≤ 40 * bp B 4 + 400) (bp_lin hB (by omega) (by omega) le_rfl)
  have h2d : 2 ^ d ≤ bp B 42 := by
    rw [hBdef]; exact le_trans (Nat.pow_le_pow_right (by decide) hd) (two_pow_40clog_le hM)
  rw [← hBdef, ← bp_def]; exact findIrred_core hB h2d hfstep

theorem findIrredTime_le {M d : ℕ} (hM : tvM0 ≤ M) (hd : d ≤ 40 * Nat.clog 2 (M + 2)) :
    findIrredTime d ≤ (M + 2) ^ 50 := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = M + 2 := ⟨_, rfl⟩
  have hB : 33554432 ≤ B := hBdef ▸ m0_ge hM
  have hdL : d ≤ 40 * B := le_trans hd (Nat.mul_le_mul_left 40 (by rw [hBdef]; exact clog_two_le _))
  have hstep : isIrredStepTime d ≤ bp B 3 := by
    unfold isIrredStepTime
    have hdd : d * d ≤ 1600 * (B * B) := by have := Nat.mul_le_mul hdL hdL; linarith
    have h1 : 490 + (d + 1) * (d * 198 + 333) + (2 * d + 5) * (165 + (d + 2) * 70) ≤
        2000000 * (B * B) + 2000000 := by
      have : B ≤ B * B := Nat.le_mul_self B
      nlinarith
    rw [← bp_2] at h1
    exact le_trans h1 (bp_lin hB (by omega) (by omega) le_rfl)
  have hfstep : findIrredStepTime d ≤ bp B 5 := by
    unfold findIrredStepTime isIrredTime
    have h1 : d / 2 + 2 ≤ 40 * B := by omega
    have hprod : (d / 2 + 2) * isIrredStepTime d ≤ 40 * (B * bp B 3) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul h1 hstep
    have h4 : B * bp B 3 = bp B 4 := by rw [show (4 : ℕ) = 1 + 3 from rfl, bp_add, bp_1]
    rw [h4] at hprod
    exact le_trans (by omega : _ ≤ 40 * bp B 4 + 200) (bp_lin hB (by omega) (by omega) le_rfl)
  have h2d : 2 ^ d ≤ bp B 42 := by
    rw [hBdef]; exact le_trans (Nat.pow_le_pow_right (by decide) hd) (two_pow_40clog_le hM)
  have hw := findIrred_core hB h2d hfstep
  rw [← hBdef, ← bp_def]; unfold findIrredTime; omega

end ParamsAndIrred

/-! ## Setup, jobs, and certificate polynomial bounds -/

section SetupAndCert

theorem tvParamsMem_le {M : ℕ} (hM : tvM0 ≤ M) : tvParamsMem M ≤ (M + 2) ^ 60 := by
  have hfm : findIrredMem (tvParams M).m ≤ bp (M + 2) 50 := by
    rw [bp_def]; exact findIrredMem_le hM (le_of_eq (tvP_m_eq M))
  have hfq : findIrredMem (tvParams M).logQ ≤ bp (M + 2) 50 := by
    rw [bp_def]; exact findIrredMem_le hM (tvP_uncond_le hM).2.2.2.2.1
  obtain ⟨B, hBdef⟩ : ∃ B, B = M + 2 := ⟨_, rfl⟩
  have hB : 33554432 ≤ B := hBdef ▸ m0_ge hM
  rw [← hBdef] at hfm hfq ⊢
  have hM1 : M + 1 ≤ bp B 50 := bp_c (by omega) (by omega) (by decide)
  have h1 : 1 ≤ bp B 50 := bp_pos (by omega)
  have hsc : 500000 * bp B 50 ≤ bp B 51 := bp_sc (by omega) le_rfl
  have htot : tvParamsMem M ≤ 500000 * bp B 50 := by
    unfold tvParamsMem tvPBodyMem tvPSB tvPEX; linarith
  rw [← bp_def]; exact bp_le (by omega) (le_trans htot hsc) (by decide)

theorem tvParamsTime_le {M : ℕ} (hM : tvM0 ≤ M) : tvParamsTime M ≤ (M + 2) ^ 60 := by
  have hfm : findIrredTime (tvParams M).m ≤ bp (M + 2) 50 := by
    rw [bp_def]; exact findIrredTime_le hM (le_of_eq (tvP_m_eq M))
  have hfq : findIrredTime (tvParams M).logQ ≤ bp (M + 2) 50 := by
    rw [bp_def]; exact findIrredTime_le hM (tvP_uncond_le hM).2.2.2.2.1
  obtain ⟨B, hBdef⟩ : ∃ B, B = M + 2 := ⟨_, rfl⟩
  have hB : 33554432 ≤ B := hBdef ▸ m0_ge hM
  rw [← hBdef] at hfm hfq ⊢
  have hM2 : M + 2 ≤ bp B 50 := bp_c (by omega) (by omega) (by decide)
  have h1 : 1 ≤ bp B 50 := bp_pos (by omega)
  have hsc : 300000 * bp B 50 ≤ bp B 51 := bp_sc (by omega) le_rfl
  have htot : tvParamsTime M ≤ 300000 * bp B 50 := by
    unfold tvParamsTime tvPBodyTime tvPTX; linarith
  rw [← bp_def]; exact bp_le (by omega) (le_trans htot hsc) (by decide)

theorem tvValidMem_le {M : ℕ} (hM : tvM0 ≤ M) : tvValidMem ≤ (M + 2) ^ 1 := by
  have := m0_ge hM; unfold tvValidMem; rw [Nat.pow_one]; omega

theorem tvValidTime_le {M : ℕ} (hM : tvM0 ≤ M) : tvValidTime ≤ (M + 2) ^ 1 := by
  have := m0_ge hM; unfold tvValidTime; rw [Nat.pow_one]; omega

theorem tvPadOkMem_le {M : ℕ} (hM : tvM0 ≤ M) : tvPadOkMem M ≤ (M + 2) ^ 2 := by
  have hB := m0_ge hM; unfold tvPadOkMem
  have h1 : 88 * (M + 1) + 62 ≤ 89 * (M + 2) := by omega
  exact le_trans h1 (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega))

theorem tvPadOkTime_le {M : ℕ} (hM : tvM0 ≤ M) : tvPadOkTime M ≤ (M + 2) ^ 2 := by
  have hB := m0_ge hM; unfold tvPadOkTime
  have h1 : 46 * (M + 1) + 50 ≤ 47 * (M + 2) := by omega
  exact le_trans h1 (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega))

theorem tvParamsValidMem_le {M : ℕ} (hM : tvM0 ≤ M) : tvParamsValidMem M ≤ (M + 2) ^ 4 := by
  have := m0_ge hM; unfold tvParamsValidMem
  exact pw_scale (show 3000 ≤ M + 2 by omega) (by rw [Nat.mul_comm])

theorem tvParamsValidTime_le {M : ℕ} (hM : tvM0 ≤ M) : tvParamsValidTime M ≤ (M + 2) ^ 4 := by
  have := m0_ge hM; unfold tvParamsValidTime
  exact pw_scale (show 1000 ≤ M + 2 by omega) (by rw [Nat.mul_comm])

theorem tvMode0PayOkMem_le {M : ℕ} (hM : tvM0 ≤ M) : tvMode0PayOkMem M ≤ (M + 2) ^ 2 := by
  have := m0_ge hM; unfold tvMode0PayOkMem
  exact pw_scale (show 700 ≤ M + 2 by omega) (by rw [Nat.mul_comm])

theorem tvMode0PayOkTime_le {M : ℕ} (hM : tvM0 ≤ M) : tvMode0PayOkTime M ≤ (M + 2) ^ 2 := by
  have := m0_ge hM; unfold tvMode0PayOkTime
  exact pw_scale (show 400 ≤ M + 2 by omega) (by rw [Nat.mul_comm])

theorem jobsMem_le {M : ℕ} (hM : tvM0 ≤ M) : jobsMem M ≤ (M + 2) ^ 4 := by
  have := m0_ge hM; unfold jobsMem
  exact pw_scale (show 4000000 ≤ M + 2 by omega) (by rw [Nat.mul_comm])

theorem jobsTime_le {M : ℕ} (hM : tvM0 ≤ M) : jobsTime M ≤ (M + 2) ^ 4 := by
  have := m0_ge hM; unfold jobsTime
  exact pw_scale (show 2000000 ≤ M + 2 by omega) (by rw [Nat.mul_comm])

theorem tvCertMem_le {M : ℕ} (hM : tvM0 ≤ M) : tvCertMem M ≤ (M + 2) ^ 110 := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = M + 2 := ⟨_, rfl⟩
  have hB : 33554432 ≤ B := hBdef ▸ m0_ge hM
  unfold tvCertMem tvCertBodyMem tvTmCap
  rw [← hBdef, ← bp_def, ← bp_def]
  have h1 : B ≤ bp B 104 := bp_c (by omega) le_rfl (by decide)
  have h2 : 1 ≤ bp B 104 := bp_pos (by omega)
  have h3 : 16 + 4 + 14 * 7 + (bp B 104 + 1000 * B + 20000) ≤ 25000 * bp B 104 := by linarith
  have hc : 25000 ≤ B := by linarith
  exact bp_le (by linarith) (bp_sc (c := 25000) (i := 104) hc h3) (by decide)

theorem tvCertTime_le {M : ℕ} (hM : tvM0 ≤ M) : tvCertTime M ≤ (M + 2) ^ 110 := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = M + 2 := ⟨_, rfl⟩
  have hB : 33554432 ≤ B := hBdef ▸ m0_ge hM
  unfold tvCertTime tvCertBodyTime tvTmCap
  rw [← hBdef, ← bp_def, ← bp_def]
  have h1 : B ≤ bp B 104 := bp_c (by omega) le_rfl (by decide)
  have h2 : 1 ≤ bp B 104 := bp_pos (by omega)
  have h3 : 2 + 6 * 7 + (bp B 104 + 1000 * B + 20000) ≤ 25000 * bp B 104 := by linarith
  have hc : 25000 ≤ B := by linarith
  exact bp_le (by linarith) (bp_sc (c := 25000) (i := 104) hc h3) (by decide)

end SetupAndCert

/-! ## Audit total polynomial bounds and unconditional cap wrapper -/

section AuditBounds

private theorem small_callees_mem {B m b a lQ : ℕ} (hB : 33554432 ≤ B)
    (hm : m ≤ bp B 2) (hb : b ≤ bp B 2) (ha : a ≤ bp B 5) (hl : lQ ≤ bp B 2) :
    et2Mem a lQ ≤ bp B 15 ∧ ufqMem m b ≤ bp B 15 ∧ tsqMem b ≤ bp B 15 ∧
    etsrMem m ≤ bp B 15 ∧ fcrMem a lQ ≤ bp B 15 := by
  have h1 : 1 ≤ bp B 2 := bp_pos (by omega)
  have hed : evalDeg30Mem lQ ≤ bp B 3 := by
    unfold evalDeg30Mem evalDeg30StepMem evalGFPolyMem evalGFPolyStepMem
    exact bp_sc (c := 40000) (by omega) (by linarith)
  have het2 : et2Mem a lQ ≤ bp B 15 := by
    unfold et2Mem et2BodyMem et2StepMem
    have hs : 4400 + evalDeg30Mem lQ ≤ bp B 4 :=
      le_trans (by omega : _ ≤ 1 * evalDeg30Mem lQ + 4400) (bp_lin hB (by omega) (by omega) hed)
    have hp : (a + 1) * (4400 + evalDeg30Mem lQ) ≤ bp B 10 := bp_mul (bp_succ (by omega) ha) hs rfl
    have ha10 : a ≤ bp B 10 := bp_le (by omega) ha (by decide)
    have h10 : 1 ≤ bp B 10 := bp_pos (by omega)
    exact bp_le (by omega) (bp_sc (c := 300) (by omega) (by linarith)) (by decide)
  have hufq : ufqMem m b ≤ bp B 15 := by
    unfold ufqMem ufqBodyMem ufqOuterStepMem ufqInnerStepMem
    have ho : 140 + (m + 1) * 120 ≤ bp B 3 := bp_sc (c := 400) (by omega) (by linarith)
    have hb2 : b + 2 ≤ bp B 3 := bp_sum2 (by omega) hb (bp_c (by omega) (by omega) (by decide))
    have hp : (b + 2) * (140 + (m + 1) * 120) ≤ bp B 6 := bp_mul hb2 ho rfl
    have hb6 : b ≤ bp B 6 := bp_le (by omega) hb (by decide)
    have h6 : 1 ≤ bp B 6 := bp_pos (by omega)
    exact bp_le (by omega) (bp_sc (c := 200) (by omega) (by linarith)) (by decide)
  have htsq : tsqMem b ≤ bp B 15 := by
    unfold tsqMem tsqBodyMem tsqStepMem
    exact bp_le (by omega) (bp_sc (c := 2000) (i := 2) (by omega) (by linarith)) (by decide)
  have hetsr : etsrMem m ≤ bp B 15 := by
    unfold etsrMem etsrBodyMem
    exact bp_le (by omega) (bp_sc (c := 7000) (i := 2) (by omega) (by linarith)) (by decide)
  have hfcr : fcrMem a lQ ≤ bp B 15 := by
    unfold fcrMem fcrBodyMem fcrStepMem
    have hac : argsMemCost (K := 10) ([.var 0, .var 1, .var 3, .var 7] : List (MiniExpr 10)) =
        32 := rfl
    rw [hac]
    have h3 : 1 ≤ bp B 3 := bp_pos (by omega)
    have hs : 2 * (32 + (7 + 4 + 14 * 4 + evalDeg30Mem lQ) + 12) + 180 ≤ bp B 4 :=
      bp_sc (c := 500) (by omega) (by linarith)
    have hp : (a + 1) * (2 * (32 + (7 + 4 + 14 * 4 + evalDeg30Mem lQ) + 12) + 180) ≤ bp B 10 :=
      bp_mul (bp_succ (by omega) ha) hs rfl
    have h10 : 1 ≤ bp B 10 := bp_pos (by omega)
    exact bp_le (by omega) (bp_sc (c := 400) (by omega) (by linarith)) (by decide)
  exact ⟨het2, hufq, htsq, hetsr, hfcr⟩

private theorem small_callees_time {B m b a lQ : ℕ} (hB : 33554432 ≤ B)
    (hm : m ≤ bp B 2) (hb : b ≤ bp B 2) (ha : a ≤ bp B 5) (hl : lQ ≤ bp B 2) :
    et2Time a lQ ≤ bp B 15 ∧ ufqTime m b ≤ bp B 15 ∧ tsqTime b ≤ bp B 15 ∧
    etsrTime m ≤ bp B 15 ∧ fcrTime a lQ ≤ bp B 15 := by
  have h1 : 1 ≤ bp B 2 := bp_pos (by omega)
  have hed : evalDeg30Time lQ ≤ bp B 3 := by
    unfold evalDeg30Time evalGFPolyTime evalGFPolyStepTime
    exact bp_sc (c := 30000) (by omega) (by linarith)
  have het2 : et2Time a lQ ≤ bp B 15 := by
    unfold et2Time et2BodyTime et2StepTime
    have h3 : 1 ≤ bp B 3 := bp_pos (by omega)
    have hs : 2500 + evalDeg30Time lQ + 20 ≤ bp B 4 := bp_sc (c := 3000) (by omega) (by linarith)
    have hp : (a + 1) * (2500 + evalDeg30Time lQ + 20) ≤ bp B 10 :=
      bp_mul (bp_succ (by omega) ha) hs rfl
    have h10 : 1 ≤ bp B 10 := bp_pos (by omega)
    exact bp_le (by omega) (bp_sc (c := 200) (by omega) (by linarith)) (by decide)
  have hufq : ufqTime m b ≤ bp B 15 := by
    unfold ufqTime ufqBodyTime ufqOuterStepTime
    have ho : 60 + (m + 1) * 65 + 20 ≤ bp B 3 := bp_sc (c := 300) (by omega) (by linarith)
    have hb2 : b + 2 ≤ bp B 3 := bp_sum2 (by omega) hb (bp_c (by omega) (by omega) (by decide))
    have hp : (b + 2) * (60 + (m + 1) * 65 + 20) ≤ bp B 6 := bp_mul hb2 ho rfl
    have h6 : 1 ≤ bp B 6 := bp_pos (by omega)
    exact bp_le (by omega) (bp_sc (c := 200) (by omega) (by linarith)) (by decide)
  have htsq : tsqTime b ≤ bp B 15 := by
    unfold tsqTime tsqBodyTime tsqStepTime
    exact bp_le (by omega) (bp_sc (c := 2000) (i := 2) (by omega) (by linarith)) (by decide)
  have hetsr : etsrTime m ≤ bp B 15 := by
    unfold etsrTime etsrBodyTime
    exact bp_le (by omega) (bp_sc (c := 5000) (i := 2) (by omega) (by linarith)) (by decide)
  have hfcr : fcrTime a lQ ≤ bp B 15 := by
    unfold fcrTime fcrBodyTime fcrStepTime
    have hac : argsTimeCost (K := 10) ([.var 0, .var 1, .var 3, .var 7] : List (MiniExpr 10)) =
        16 := rfl
    rw [hac]
    have h3 : 1 ≤ bp B 3 := bp_pos (by omega)
    have hs : 2 * (16 + (2 + 6 * 4 + evalDeg30Time lQ) + 7) + 90 + 30 ≤ bp B 4 :=
      bp_sc (c := 400) (by omega) (by linarith)
    have hp : (a + 1) * (2 * (16 + (2 + 6 * 4 + evalDeg30Time lQ) + 7) + 90 + 30) ≤ bp B 10 :=
      bp_mul (bp_succ (by omega) ha) hs rfl
    have h10 : 1 ≤ bp B 10 := bp_pos (by omega)
    exact bp_le (by omega) (bp_sc (c := 200) (by omega) (by linarith)) (by decide)
  exact ⟨het2, hufq, htsq, hetsr, hfcr⟩

theorem tvAuditTotalMem_le {M : ℕ} (hM : tvM0 ≤ M) (hv : tvValid M (tvParams M)) :
    tvAuditTotalMem M ≤ (M + 2) ^ 200 := by
  obtain ⟨hm, hbP, ha, htbl, _, hlQ⟩ := tvP_uncond_le hM
  have hJ : (tvParams M).J ≤ M := tvValid_J_le hv
  have hcert : tvCertMem M ≤ bp (M + 2) 110 := by rw [bp_def]; exact tvCertMem_le hM
  obtain ⟨B, hBdef⟩ : ∃ B, B = M + 2 := ⟨_, rfl⟩
  have hB : 33554432 ≤ B := hBdef ▸ m0_ge hM
  rw [← hBdef] at hm hbP ha htbl hlQ hcert ⊢
  obtain ⟨het2, hufq, htsq, hetsr, hfcr⟩ := small_callees_mem hB hm hbP ha hlQ
  obtain ⟨q30, hq30⟩ : ∃ q30, q30 = 2 ^ 30 := ⟨_, rfl⟩
  have hq30b : q30 ≤ bp B 2 := by rw [hq30, bp_def]; exact two_pow_30_le hB
  have hpat : tvPatMem M ≤ bp B 111 := by
    unfold tvPatMem tvAPHeadMem tvAPHeadBodyMem tvAPTailMem tvAPTailBodyMem tvAPQMem
      tvAPReadFEMem tvAPGfMulMem
    dsimp only
    have h15 : bp B 15 ≤ bp B 110 := bp_mono (by omega) (by decide)
    have h2 : bp B 2 ≤ bp B 110 := bp_mono (by omega) (by decide)
    have h1 : 1 ≤ bp B 110 := bp_pos (by omega)
    exact bp_sc (c := 5000) (by omega) (by linarith)
  have hent : tvEntryMem M (tvPatMem M) ≤ bp B 115 := by
    unfold tvEntryMem tvEntryBodyMem tvEntryStepMem
    rw [← hq30]
    have hst : tvPatMem M + 300 ≤ bp B 112 :=
      bp_sum2 (by omega) hpat (bp_c (by omega) (by omega) (by decide))
    have hmul : q30 * (tvPatMem M + 300) ≤ bp B 114 := bp_mul hq30b hst rfl
    have h15 : bp B 15 ≤ bp B 114 := bp_mono (by omega) (by decide)
    have h2 : bp B 2 ≤ bp B 114 := bp_mono (by omega) (by decide)
    have hM' : M ≤ bp B 114 := bp_c (by omega) (by omega) (by decide)
    have h1 : 1 ≤ bp B 114 := bp_pos (by omega)
    exact bp_sc (c := 3000) (by omega) (by linarith)
  have hstg : tvStageMem M (tvEntryMem M (tvPatMem M)) ≤ bp B 123 := by
    unfold tvStageMem tvASStageBodyMem tvASStageStepMem
    have hst : tvEntryMem M (tvPatMem M) + 300 ≤ bp B 116 :=
      bp_sum2 (by omega) hent (bp_c (by omega) (by omega) (by decide))
    have hmul : (tvParams M).tblEntries * (tvEntryMem M (tvPatMem M) + 300) ≤ bp B 122 :=
      bp_mul htbl hst rfl
    have h6 : bp B 6 ≤ bp B 122 := bp_mono (by omega) (by decide)
    have h1 : 1 ≤ bp B 122 := bp_pos (by omega)
    exact bp_sc (c := 500) (by omega) (by linarith)
  rw [← bp_def]
  unfold tvAuditTotalMem tvAuditMem tvASAuditBodyMem tvASAuditInitStepMem tvASAuditStepMem
  dsimp only
  have hst : tvStageMem M (tvEntryMem M (tvPatMem M)) + 300 ≤ bp B 124 :=
    bp_sum2 (by omega) hstg (bp_c (by omega) (by omega) (by decide))
  have hJb : (tvParams M).J ≤ bp B 1 := by rw [bp_1]; omega
  have hmul : (tvParams M).J * (tvStageMem M (tvEntryMem M (tvPatMem M)) + 300) ≤ bp B 125 :=
    bp_mul hJb hst rfl
  have h6 : bp B 6 ≤ bp B 125 := bp_mono (by omega) (by decide)
  have hJ' : (tvParams M).J ≤ bp B 125 := bp_le (by omega) hJb (by decide)
  have h1 : 1 ≤ bp B 125 := bp_pos (by omega)
  exact bp_le (by omega) (bp_sc (c := 1000) (by omega) (by linarith)) (by decide)

theorem tvAuditTotalTime_le {M : ℕ} (hM : tvM0 ≤ M) (hv : tvValid M (tvParams M)) :
    tvAuditTotalTime M ≤ (M + 2) ^ 200 := by
  obtain ⟨hm, hbP, ha, htbl, _, hlQ⟩ := tvP_uncond_le hM
  have hJ : (tvParams M).J ≤ M := tvValid_J_le hv
  have hcert : tvCertTime M ≤ bp (M + 2) 110 := by rw [bp_def]; exact tvCertTime_le hM
  obtain ⟨B, hBdef⟩ : ∃ B, B = M + 2 := ⟨_, rfl⟩
  have hB : 33554432 ≤ B := hBdef ▸ m0_ge hM
  rw [← hBdef] at hm hbP ha htbl hlQ hcert ⊢
  obtain ⟨het2, hufq, htsq, hetsr, hfcr⟩ := small_callees_time hB hm hbP ha hlQ
  obtain ⟨q30, hq30⟩ : ∃ q30, q30 = 2 ^ 30 := ⟨_, rfl⟩
  have hq30b : q30 ≤ bp B 2 := by rw [hq30, bp_def]; exact two_pow_30_le hB
  have hpat : tvPatTime M ≤ bp B 111 := by
    unfold tvPatTime tvAPHeadTime tvAPHeadBodyTime tvAPTailTime tvAPTailBodyTime tvAPQTime
      tvAPReadFETime tvAPGfMulTime
    dsimp only
    have h15 : bp B 15 ≤ bp B 110 := bp_mono (by omega) (by decide)
    have h2 : bp B 2 ≤ bp B 110 := bp_mono (by omega) (by decide)
    have h1 : 1 ≤ bp B 110 := bp_pos (by omega)
    exact bp_sc (c := 3000) (by omega) (by linarith)
  have hent : tvEntryTime M (tvPatTime M) ≤ bp B 116 := by
    unfold tvEntryTime tvEntryBodyTime tvEntryStepTime
    rw [← hq30]
    have h111 : 1 ≤ bp B 111 := bp_pos (by omega)
    have hst : tvPatTime M + 120 + 20 ≤ bp B 112 := bp_sc (c := 200) (by omega) (by linarith)
    have hmul : (q30 + 1) * (tvPatTime M + 120 + 20) ≤ bp B 115 :=
      bp_mul (bp_succ (by omega) hq30b) hst rfl
    have h15 : bp B 15 ≤ bp B 115 := bp_mono (by omega) (by decide)
    have hM' : M ≤ bp B 115 := bp_c (by omega) (by omega) (by decide)
    have h1 : 1 ≤ bp B 115 := bp_pos (by omega)
    exact bp_sc (c := 2000) (by omega) (by linarith)
  have hstg : tvStageTime M (tvEntryTime M (tvPatTime M)) ≤ bp B 125 := by
    unfold tvStageTime tvASStageBodyTime tvASStageStepTime
    have h116 : 1 ≤ bp B 116 := bp_pos (by omega)
    have hst : 12 + (tvEntryTime M (tvPatTime M) + 120) + 2 ≤ bp B 117 :=
      bp_sc (c := 200) (by omega) (by linarith)
    have hmul : ((tvParams M).tblEntries + 1) *
        (12 + (tvEntryTime M (tvPatTime M) + 120) + 2) ≤ bp B 124 :=
      bp_mul (bp_succ (by omega) htbl) hst rfl
    have h1 : 1 ≤ bp B 124 := bp_pos (by omega)
    exact bp_sc (c := 200) (by omega) (by linarith)
  rw [← bp_def]
  unfold tvAuditTotalTime tvAuditTime tvASAuditBodyTime tvASAuditInitStepTime tvASAuditStepTime
  dsimp only
  have h125 : 1 ≤ bp B 125 := bp_pos (by omega)
  have hst : 11 + (tvStageTime M (tvEntryTime M (tvPatTime M)) + 120) + 2 ≤ bp B 126 :=
    bp_sc (c := 200) (by omega) (by linarith)
  have hJ1 : (tvParams M).J + 1 ≤ bp B 1 := by rw [bp_1]; omega
  have hmul : ((tvParams M).J + 1) *
      (11 + (tvStageTime M (tvEntryTime M (tvPatTime M)) + 120) + 2) ≤ bp B 127 :=
    bp_mul hJ1 hst rfl
  have hJ1' : (tvParams M).J + 1 ≤ bp B 127 := bp_le (by omega) hJ1 (by decide)
  have h1 : 1 ≤ bp B 127 := bp_pos (by omega)
  exact bp_le (by omega) (bp_sc (c := 500) (by omega) (by linarith)) (by decide)

/-- Weaken the `MemExtra` and `TimeCost` functions of a `MiniSubSpec` pointwise under `PreMem`. -/
theorem miniSubSpec_mono_cost {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {M1 T1 M2 T2 : List ℕ → ℕ}
    (h : MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem PostMem M1 T1)
    (hM : ∀ m0 args, PreMem m0 args → M1 args ≤ M2 args)
    (hT : ∀ m0 args, PreMem m0 args → T1 args ≤ T2 args) :
    MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem PostMem M2 T2 := by
  refine ⟨h.1, h.2.1, fun hc hext hpc hok hpre hmm hcont => ?_⟩
  have hm1 := hM _ _ hpre
  have ht1 := hT _ _ hpre
  exact miniHaltsWith_mono (by omega)
    (h.2.2 hc hext hpc hok hpre (by omega) fun ms' res hpc' hok' hfr hml hp =>
      hcont ms' res hpc' hok' hfr (by omega) hp)

/-- Unconditional memory cap for `tvAudit` (`0` when `tvValid` fails). -/
def tvAuditCapMem (M : ℕ) : ℕ :=
  if tvValid M (tvParams M) then tvAuditTotalMem M else 0

/-- Unconditional time cap for `tvAudit` (`0` when `tvValid` fails). -/
def tvAuditCapTime (M : ℕ) : ℕ :=
  if tvValid M (tvParams M) then tvAuditTotalTime M else 0

/-- End-to-end `MiniSubSpec` for `tvAuditCode` using `tvAuditCapMem`/`tvAuditCapTime`. -/
theorem tvAudit_specOf_cap {baseLib : List MiniInstr} {L : TVAuditLib} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} (hS : TVAuditSpecs baseLib L cfg dataBits witBits)
    (hW : TVAuditWidth cfg) :
    MiniSubSpec (tvAuditCode (tvAuditOffsOf baseLib L).offStage)
      (tvAuditLibOf baseLib L) (tvAuditOffsOf baseLib L).offAudit
      cfg dataBits witBits (TVAuditPre cfg dataBits) (TVAuditPost cfg dataBits witBits)
      (fun _ => tvAuditCapMem cfg.M) (fun _ => tvAuditCapTime cfg.M) :=
  miniSubSpec_mono_cost (tvAudit_specOf hS hW)
    (fun _ _ ⟨_, _, _, _, _, hv, _⟩ => by simp [tvAuditCapMem, hv])
    (fun _ _ ⟨_, _, _, _, _, hv, _⟩ => by simp [tvAuditCapTime, hv])

theorem tvAuditCapMem_le {M : ℕ} (hM : tvM0 ≤ M) : tvAuditCapMem M ≤ (M + 2) ^ 200 := by
  unfold tvAuditCapMem
  split_ifs with hv
  · exact tvAuditTotalMem_le hM hv
  · exact Nat.zero_le _

theorem tvAuditCapTime_le {M : ℕ} (hM : tvM0 ≤ M) : tvAuditCapTime M ≤ (M + 2) ^ 200 := by
  unfold tvAuditCapTime
  split_ifs with hv
  · exact tvAuditTotalTime_le hM hv
  · exact Nat.zero_le _

end AuditBounds

end Superlinear.ComputationBridge.TransferBounds
