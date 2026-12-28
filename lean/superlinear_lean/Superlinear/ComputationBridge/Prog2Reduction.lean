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

public import Superlinear.ComputationBridge.MiniLib

/-!
# Program 2 Reduction: `TransferProg2SimHyp` from a Whole-Program `MiniVM` Spec

Reduces `TransferProg2SimHyp computationLangs` (`UniversalNPAndDiag.lean`) to an abstract
whole-program `MiniVM` specification `TransferMiniSpec code`: from `miniInitState`, `code` halts
safely with result `transferVerifies M x w` within `(M + 2) ^ ct` steps, using at most
`M + 2 + 2 * code.length + w.length + (M + 2) ^ cm` memory words.

The reduction pins the `WordRAM` compilation `miniProgOfCode code` as the Program 2 prefix and
applies `MiniCEK.miniVM_to_runVM`, discharging all clock/tape/width side conditions for large `N`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.Prog2Reduction

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.WordRAM
open Superlinear.ComputationBridge.MiniCEK Superlinear.ComputationBridge.MiniLib

section PowCalculus

/-! ### Crude polynomial bound calculus over a base `B` -/

theorem pw_const {B c : ℕ} (hc : c ≤ B) : c ≤ B ^ 1 := by
  rw [Nat.pow_one]; exact hc

theorem pw_mono {B a i j : ℕ} (hB : 1 ≤ B) (ha : a ≤ B ^ i) (hij : i ≤ j) : a ≤ B ^ j :=
  le_trans ha (Nat.pow_le_pow_right hB hij)

theorem pw_add {B a b i : ℕ} (hB : 2 ≤ B) (ha : a ≤ B ^ i) (hb : b ≤ B ^ i) :
    a + b ≤ B ^ (i + 1) := by
  rw [Nat.pow_succ]
  have h2 : B ^ i * 2 ≤ B ^ i * B := Nat.mul_le_mul_left _ hB
  omega

theorem pw_mul {B a b i j : ℕ} (ha : a ≤ B ^ i) (hb : b ≤ B ^ j) : a * b ≤ B ^ (i + j) := by
  rw [Nat.pow_add]; exact Nat.mul_le_mul ha hb

theorem pw_base {A B k i : ℕ} (hAB : A ≤ B) (hB : 1 ≤ B) (hk : k ≤ i) : A ^ k ≤ B ^ i :=
  le_trans (Nat.pow_le_pow_left hAB k) (Nat.pow_le_pow_right hB hk)

theorem pw_one {B i : ℕ} (hB : 1 ≤ B) : 1 ≤ B ^ i := Nat.one_le_pow _ _ hB

theorem pw_scale {B a i c : ℕ} (hc : c ≤ B) (ha : a ≤ B ^ i * c) : a ≤ B ^ (i + 1) := by
  rw [Nat.pow_succ]; exact le_trans ha (Nat.mul_le_mul_left _ hc)

end PowCalculus

section TargetWBounds

theorem four_mul_pow_le_two_pow_targetW (M : ℕ) : (4 * (M + 2)) ^ 1300 ≤ 2 ^ targetW M := by
  have h1 : M + 2 ≤ 2 ^ Nat.clog 2 (M + 2) := Nat.le_pow_clog (by decide) (M + 2)
  have h2 : 4 * (M + 2) ≤ 2 ^ (Nat.clog 2 (M + 2) + 2) := by
    rw [Nat.pow_add, Nat.pow_two]; omega
  have h3 : (4 * (M + 2)) ^ 1300 ≤ (2 ^ (Nat.clog 2 (M + 2) + 2)) ^ 1300 :=
    pow_le_pow_left₀ (Nat.zero_le _) h2 1300
  have h4 : (2 ^ (Nat.clog 2 (M + 2) + 2)) ^ 1300 = 2 ^ (1300 * (Nat.clog 2 (M + 2) + 2)) := by
    rw [← pow_mul, Nat.mul_comm]
  unfold targetW
  rw [← h4]
  exact h3

theorem targetW_le_linear (M : ℕ) : targetW M ≤ 1300 * (M + 4) := by
  have h : Nat.clog 2 (M + 2) ≤ M + 2 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := M + 2)).le
  unfold targetW; omega

theorem usedTapeLen_le (R W mx : ℕ) :
    usedTapeLen R W mx ≤ 1 + (W + 1) * (R + 2) + mx * (3 * (W + 1)) := by
  unfold usedTapeLen memStartCell regColStride
  split_ifs <;> omega

end TargetWBounds

section MaxImm

/-- Largest immediate appearing in a `MiniInstr` program. -/
def codeMaxImm (code : List MiniInstr) : ℕ :=
  (code.map MiniInstr.imm).foldr max 0

theorem imm_le_codeMaxImm (code : List MiniInstr) : ∀ ins ∈ code, ins.imm ≤ codeMaxImm code := by
  induction code with
  | nil => intro ins h; simp at h
  | cons c cs ih =>
    intro ins h
    change ins.imm ≤ max c.imm (codeMaxImm cs)
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_max_left _ _
    · exact le_trans (ih ins h') (Nat.le_max_right _ _)

end MaxImm

section Spec

/-- Data-bit view of `x : Fin M → Bool` (zero beyond `M`). -/
def finDataBits {M : ℕ} (x : Fin M → Bool) : ℕ → Bool :=
  fun j => if h : j < M then x ⟨j, h⟩ else false

/-- Witness-bit view of `w : List Bool`. -/
def listWitBits (w : List Bool) : ℕ → Bool :=
  fun j => w.getD j false

/-- Whole-program `MiniVM` specification of `transferVerifies` with polynomial memory
`(M + 2) ^ cm` (`cm ≤ 1200`) and polynomial fuel `(M + 2) ^ ct` (`ct ≤ 5000`). -/
def TransferMiniSpec (code : List MiniInstr) : Prop :=
  ∃ M₀ cm ct : ℕ, cm ≤ 1200 ∧ ct ≤ 5000 ∧
    ∀ M : ℕ, M₀ ≤ M → ∀ (x : Fin M → Bool) (w : List Bool), w.length ≤ witBound M →
      ∀ maxMem : ℕ, M + 2 + 2 * code.length + w.length + (M + 2) ^ cm ≤ maxMem →
        maxMem < 2 ^ targetW M →
        MiniHaltsWith (targetW M) maxMem M w.length code
          (miniInitState (finDataBits x) (listWitBits w) M w.length code)
          (transferVerifies M x w) ((M + 2) ^ ct)

end Spec

section Arith

/-! ### Opaque-power calculus

Large literal exponents are kept behind an abstract `P : ℕ → ℕ` (instantiated with `B ^ ·`) so
that unification never tries to evaluate `B ^ 1200`-style terms. -/

theorem qw_mono {P : ℕ → ℕ} (hPmono : ∀ i j, i ≤ j → P i ≤ P j) {a i j : ℕ}
    (ha : a ≤ P i) (hij : i ≤ j) : a ≤ P j :=
  le_trans ha (hPmono i j hij)

theorem qw_mul {P : ℕ → ℕ} (hPmul : ∀ i j, P (i + j) = P i * P j) {a b i j : ℕ}
    (ha : a ≤ P i) (hb : b ≤ P j) : a * b ≤ P (i + j) := by
  rw [hPmul]; exact Nat.mul_le_mul ha hb

theorem qw_scale {P : ℕ → ℕ} {B : ℕ} (hPmul : ∀ i j, P (i + j) = P i * P j) (hP1 : P 1 = B)
    {a i c : ℕ} (hc : c ≤ B) (ha : a ≤ P i * c) : a ≤ P (i + 1) := by
  rw [hPmul, hP1]; exact le_trans ha (Nat.mul_le_mul_left _ hc)

theorem qw_add {P : ℕ → ℕ} {B : ℕ} (hPmul : ∀ i j, P (i + j) = P i * P j) (hP1 : P 1 = B)
    (hB : 2 ≤ B) {a b i : ℕ} (ha : a ≤ P i) (hb : b ≤ P i) : a + b ≤ P (i + 1) := by
  rw [hPmul, hP1]
  have h2 : P i * 2 ≤ P i * B := Nat.mul_le_mul_left _ hB
  omega

theorem qw_const {P : ℕ → ℕ} {B : ℕ} (hP1 : P 1 = B) {c : ℕ} (hc : c ≤ B) : c ≤ P 1 := by
  rw [hP1]; exact hc

/-- Polynomial-size side bounds, stated over an abstract power function `P k = B ^ k`. -/
theorem prog2_side_bounds_core {P : ℕ → ℕ} {B M C I cm ct wl mx W : ℕ}
    (hPmul : ∀ i j, P (i + j) = P i * P j) (hP1 : P 1 = B)
    (hPmono : ∀ i j, i ≤ j → P i ≤ P j) (hPpos : ∀ i, 1 ≤ P i)
    (hB : 16384 ≤ B) (hAB : M + 2 ≤ B) (hC : C ≤ M) (hI : I ≤ M) (hwl : wl ≤ P 500)
    (hWlin : W ≤ 1300 * (M + 4)) (hW3900 : 3900 ≤ W)
    (hAcm : (M + 2) ^ cm ≤ P 1200) (hAct : (M + 2) ^ ct ≤ P 5000)
    (hwB0 : witBound M + 2 ≤ P (100 + 300 + 2))
    (hmx : mx = M + 2 + 2 * C + wl + 4 + (M + 2) ^ cm) :
    mx ≤ P 1200 * 5 ∧ usedTapeLen 16 W mx ≤ P 10000 ∧
    (10500 + (M + 2) * 30 + (W + 1) * 5100 + (witBound M + 2) * 7 +
        (2 + 2 * C) * (3 * W + 8) + 25 + (wl + 2) * 8 +
        ((M + 2) ^ ct + 1) * (miniStepBound W mx I + 2) + 20) *
      wordExecStepBound 16 W mx M wl ≤ P 10000 := by
  have hB1 : 1 ≤ B := by omega
  have hB2 : 2 ≤ B := by omega
  have qm := @qw_mono P hPmono
  have qx := @qw_mul P hPmul
  have qs := @qw_scale P B hPmul hP1
  have qa := @qw_add P B hPmul hP1 hB2
  have qc := @qw_const P B hP1
  have hBB : 16384 * B ≤ B * B := Nat.mul_le_mul_right B hB
  have hP2 : P 2 = B * B := by
    have h := hPmul 1 1
    rw [hP1] at h
    exact h
  have hW1 : W + 1 ≤ P 2 := by rw [hP2]; omega
  have hW4 : W + 4 ≤ P 2 := by rw [hP2]; omega
  have hC2 : 2 + 2 * C ≤ P 2 := by rw [hP2]; omega
  have h3W : 3 * (W + 1) ≤ P 3 := qx (qc (show 3 ≤ B by omega)) hW1
  have h4W : 4 * (W + 1) ≤ P 3 := qx (qc (show 4 ≤ B by omega)) hW1
  have h3W8 : 3 * W + 8 ≤ P 3 := by omega
  have hwB : witBound M + 2 ≤ P 402 := qm hwB0 (by decide)
  have hBle : B ≤ P 1200 := qm (qc le_rfl) (by decide)
  have hwl1200 : wl ≤ P 1200 := qm hwl (by decide)
  -- Memory bound.
  have hmx5 : mx ≤ P 1200 * 5 := by omega
  have hmxP : mx ≤ P 1201 := qs (by omega) hmx5
  -- Tape bound.
  have hU0 := usedTapeLen_le 16 W mx
  have hUm : mx * (3 * (W + 1)) ≤ P 1204 := qx hmxP h3W
  have hU18 : (W + 1) * (16 + 2) ≤ P 1204 :=
    qm (qx hW1 (qc (show 16 + 2 ≤ B by omega))) (by decide)
  have hU1 : 1 ≤ P 1204 := hPpos 1204
  have hUsum : usedTapeLen 16 W mx ≤ P 1204 * 3 := by omega
  have hUP : usedTapeLen 16 W mx ≤ P 1205 := qs (by omega) hUsum
  have hT : usedTapeLen 16 W mx ≤ P 10000 := qm hUP (by decide)
  refine ⟨hmx5, hT, ?_⟩
  -- First factor: each summand `≤ P 6300`.
  have e6300 : B ≤ P 6300 := qm (qc le_rfl) (by decide)
  have t2 : (M + 2) * 30 ≤ P 6300 := qm (qx (qc hAB) (qc (show 30 ≤ B by omega))) (by decide)
  have t3 : (W + 1) * 5100 ≤ P 6300 := qm (qx hW1 (qc (show 5100 ≤ B by omega))) (by decide)
  have t4 : (witBound M + 2) * 7 ≤ P 6300 :=
    qm (qx hwB (qc (show 7 ≤ B by omega))) (by decide)
  have t5 : (2 + 2 * C) * (3 * W + 8) ≤ P 6300 := qm (qx hC2 h3W8) (by decide)
  have t7 : (wl + 2) * 8 ≤ P 6300 := by
    have h1 : wl + 2 ≤ P (500 + 1) := qa hwl (qm (qc (show 2 ≤ B by omega)) (by decide))
    exact qm (qx h1 (qc (show 8 ≤ B by omega))) (by decide)
  have hmsb : miniStepBound W mx I + 2 ≤ P 1203 := by
    unfold miniStepBound
    have a1 : 120 * (W + 1) ≤ P 1202 := qm (qx (qc (show 120 ≤ B by omega)) hW1) (by decide)
    have a2 : 4 * mx ≤ P 1202 := qx (qc (show 4 ≤ B by omega)) hmxP
    have a3 : 15 * I ≤ P 1202 :=
      qm (qx (qc (show 15 ≤ B by omega)) (qc (show I ≤ B by omega))) (by decide)
    have a4 : 552 ≤ P 1202 := qm (qc (show 552 ≤ B by omega)) (by decide)
    have hsum : 120 * W + 4 * mx + 15 * I + 550 + 2 ≤ P 1202 * 4 := by omega
    exact qs (by omega) hsum
  have t8 : ((M + 2) ^ ct + 1) * (miniStepBound W mx I + 2) ≤ P 6300 := by
    have h1 : (M + 2) ^ ct + 1 ≤ P (5000 + 1) := qa hAct (hPpos 5000)
    exact qm (qx h1 hmsb) (by decide)
  have hF : 10500 + (M + 2) * 30 + (W + 1) * 5100 + (witBound M + 2) * 7 +
      (2 + 2 * C) * (3 * W + 8) + 25 + (wl + 2) * 8 +
      ((M + 2) ^ ct + 1) * (miniStepBound W mx I + 2) + 20 ≤ P 6300 * 9 := by omega
  have hFP : 10500 + (M + 2) * 30 + (W + 1) * 5100 + (witBound M + 2) * 7 +
      (2 + 2 * C) * (3 * W + 8) + 25 + (wl + 2) * 8 +
      ((M + 2) ^ ct + 1) * (miniStepBound W mx I + 2) + 20 ≤ P 6301 := qs (by omega) hF
  -- Second factor: `wordExecStepBound ≤ P 2410`.
  have hWE : wordExecStepBound 16 W mx M wl ≤ P 2410 := by
    have hWEeq : wordExecStepBound 16 W mx M wl =
        (mx + 2) * (6 * (W + 1) * 18 + 3 * (W + 1) * mx + 4 * usedTapeLen 16 W mx + 32) +
          (W + 4) * (4 * usedTapeLen 16 W mx + 4 * (W + 1) * 20 + 32) + M + wl + 64 := rfl
    rw [hWEeq]
    have m2 : mx + 2 ≤ P 1202 := qa hmxP (qm (qc (show 2 ≤ B by omega)) (by decide))
    have i1 : 3 * (W + 1) * mx ≤ P 1206 := qm (qx h3W hmxP) (by decide)
    have i2 : 6 * (W + 1) * 18 ≤ P 1206 :=
      qm (qx (qx (qc (show 6 ≤ B by omega)) hW1) (qc (show 18 ≤ B by omega))) (by decide)
    have i3 : 4 * usedTapeLen 16 W mx ≤ P 1206 := qx (qc (show 4 ≤ B by omega)) hUP
    have i4 : 32 ≤ P 1206 := qm (qc (show 32 ≤ B by omega)) (by decide)
    have inner1 : 6 * (W + 1) * 18 + 3 * (W + 1) * mx + 4 * usedTapeLen 16 W mx + 32 ≤
        P 1207 := by
      have hs : 6 * (W + 1) * 18 + 3 * (W + 1) * mx + 4 * usedTapeLen 16 W mx + 32 ≤
          P 1206 * 4 := by omega
      exact qs (by omega) hs
    have j1 : 4 * (W + 1) * 20 ≤ P 1206 :=
      qm (qx h4W (qc (show 20 ≤ B by omega))) (by decide)
    have inner2 : 4 * usedTapeLen 16 W mx + 4 * (W + 1) * 20 + 32 ≤ P 1207 := by
      have hs : 4 * usedTapeLen 16 W mx + 4 * (W + 1) * 20 + 32 ≤ P 1206 * 3 := by
        omega
      exact qs (by omega) hs
    have p1 : (mx + 2) * (6 * (W + 1) * 18 + 3 * (W + 1) * mx +
        4 * usedTapeLen 16 W mx + 32) ≤ P 2409 :=
      qm (qx m2 inner1) (by decide)
    have p2 : (W + 4) * (4 * usedTapeLen 16 W mx + 4 * (W + 1) * 20 + 32) ≤ P 2409 :=
      qm (qx hW4 inner2) (by decide)
    have hMB : M + wl + 64 ≤ P 2409 := by
      have hM64 : M + 64 ≤ P 2 := by rw [hP2]; omega
      have h1 : M + 64 + wl ≤ P (500 + 1) := qa (qm hM64 (by decide)) hwl
      have h2 : M + 64 + wl ≤ P 2409 := qm h1 (by decide)
      omega
    have hsum : (mx + 2) * (6 * (W + 1) * 18 + 3 * (W + 1) * mx +
          4 * usedTapeLen 16 W mx + 32) +
        (W + 4) * (4 * usedTapeLen 16 W mx + 4 * (W + 1) * 20 + 32) + M + wl + 64 ≤
        P 2409 * 3 := by omega
    exact qs (by omega) hsum
  have hprod := Nat.mul_le_mul hFP hWE
  rw [← hPmul] at hprod
  exact qm hprod (by decide)

/-- Witness-bound size: `witBound`-shaped terms are polynomial in `B ≥ A`. -/
theorem wb_aux {A B a b : ℕ} (hAB : A ≤ B) (hB2 : 2 ≤ B) :
    (1 + A ^ a) * A ^ b + 2 ≤ B ^ (a + b + 2) := by
  have hB1 : 1 ≤ B := by omega
  have h1 : 1 + A ^ a ≤ B ^ (a + 1) := pw_add hB2 (pw_one hB1) (pw_base hAB hB1 le_rfl)
  have h2 : A ^ b ≤ B ^ b := pw_base hAB hB1 le_rfl
  have h3 : (1 + A ^ a) * A ^ b ≤ B ^ (a + 1 + b) := pw_mul h1 h2
  have h4 : 2 ≤ B ^ (a + 1 + b) := pw_mono hB1 (pw_const hB2) (by omega)
  have h5 : (1 + A ^ a) * A ^ b + 2 ≤ B ^ (a + 1 + b + 1) := pw_add hB2 h3 h4
  have he : a + 1 + b + 1 = a + b + 2 := by omega
  rw [he] at h5
  exact h5

/-- `mx ≤ 5 B^e` and `(4 (M + 2))^f ≤ 2^W` with `e + 3 ≤ f`, `B ≤ 2 (M + 2)` give `mx < 2^W`. -/
theorem lt_two_pow_of_le {B M W mx e f : ℕ} (hB1 : 1 ≤ B) (hBA : B ≤ 2 * (M + 2))
    (hef : e + 3 ≤ f) (hmx : mx ≤ B ^ e * 5) (hW2 : (4 * (M + 2)) ^ f ≤ 2 ^ W) :
    mx < 2 ^ W := by
  have h2B : (2 * B) ^ f ≤ (4 * (M + 2)) ^ f := Nat.pow_le_pow_left (by omega) f
  have h2Beq : (2 * B) ^ f = 2 ^ f * B ^ f := Nat.mul_pow 2 B f
  have h8 : 8 ≤ 2 ^ f :=
    le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  have hBe : B ^ e ≤ B ^ f := Nat.pow_le_pow_right hB1 (by omega)
  have hBe1 : 1 ≤ B ^ e := Nat.one_le_pow _ _ hB1
  have hZ : 8 * B ^ f ≤ 2 ^ f * B ^ f := Nat.mul_le_mul_right _ h8
  omega

theorem lt_two_pow_of_le_self {I M W k : ℕ} (hk : k ≠ 0) (hI : I ≤ M)
    (hpw : (M + 2) ^ k ≤ 2 ^ W) : I < 2 ^ W :=
  lt_of_lt_of_le (by omega) (le_trans (Nat.le_self_pow hk (M + 2)) hpw)

/-- All `runVM` side conditions of `miniVM_to_runVM` for `B = N + 2`, `M + 2 ≤ B ≤ 2 (M + 2)`. -/
theorem prog2_side_bounds {M N C I cm ct wl mx : ℕ}
    (hcm : cm ≤ 1200) (hct : ct ≤ 5000)
    (hAB : M + 2 ≤ N + 2) (hBA : N + 2 ≤ 2 * (M + 2)) (hB : 16384 ≤ N + 2)
    (hC : C ≤ M) (hI : I ≤ M) (hwl : wl ≤ (N + 2) ^ 500)
    (hmx : mx = M + 2 + 2 * C + wl + 4 + (M + 2) ^ cm) :
    mx < 2 ^ targetW M ∧ I < 2 ^ targetW M ∧
    usedTapeLen 16 (targetW M) mx ≤ (N + 2) ^ 10000 ∧
    (10500 + (M + 2) * 30 + (targetW M + 1) * 5100 + (witBound M + 2) * 7 +
        (2 + 2 * C) * (3 * targetW M + 8) + 25 + (wl + 2) * 8 +
        ((M + 2) ^ ct + 1) * (miniStepBound (targetW M) mx I + 2) + 20) *
      wordExecStepBound 16 (targetW M) mx M wl ≤ (N + 2) ^ 10000 := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = N + 2 := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W, W = targetW M := ⟨_, rfl⟩
  rw [← hBdef] at hAB hBA hB hwl ⊢
  rw [← hWdef]
  have hB1 : 1 ≤ B := by omega
  have hB2 : 2 ≤ B := by omega
  have hWlin : W ≤ 1300 * (M + 4) := hWdef ▸ targetW_le_linear M
  have hW3900 : 3900 ≤ W := hWdef ▸ targetW_ge_3900 M
  have hAcm := pw_base (i := 1200) hAB hB1 hcm
  have hAct := pw_base (i := 5000) hAB hB1 hct
  have hwB0 := wb_aux (a := 100) (b := 300) hAB hB2
  have hcore := prog2_side_bounds_core (P := fun k => B ^ k) (B := B) (W := W)
    (fun i j => Nat.pow_add B i j) (Nat.pow_one B)
    (fun _ _ h => Nat.pow_le_pow_right hB1 h) (fun _ => Nat.one_le_pow _ _ hB1)
    hB hAB hC hI hwl hWlin hW3900 hAcm hAct hwB0 hmx
  obtain ⟨hmx5, hT, hrem⟩ := hcore
  have hW2 := four_mul_pow_le_two_pow_targetW M
  rw [← hWdef] at hW2
  have hpw := pow_targetW_ge M
  rw [← hWdef] at hpw
  have hmxW := lt_two_pow_of_le (e := 1200) (f := 1300) hB1 hBA (by decide) hmx5 hW2
  have hIW := lt_two_pow_of_le_self (k := 1300) (by decide) hI hpw
  exact ⟨hmxW, hIW, hT, hrem⟩

end Arith

section Reduction

theorem transferProg2SimHyp_of_miniSpec {code : List MiniInstr} (hSpec : TransferMiniSpec code) :
    TransferProg2SimHyp computationLangs := by
  obtain ⟨M₀, cm, ct, hcm, hct, hrun⟩ := hSpec
  let P := miniProgOfCode code
  let v := P.length * wordStride 16
  let K := progTotalBits v
  let I := codeMaxImm code
  refine ⟨K * K + 2 * M₀ + 2 * code.length + 2 * I + 16384, fun N hN => ?_⟩
  have hrN : progPrefixLen N ≤ N := Nat.sqrt_le_self N
  have hrr : progPrefixLen N * progPrefixLen N ≤ N := Nat.sqrt_le N
  have hr2 : 2 ≤ progPrefixLen N := Nat.le_sqrt.2 (by omega)
  have hKr : K ≤ progPrefixLen N := Nat.le_sqrt.2 (by omega)
  have h2r : 2 * progPrefixLen N ≤ progPrefixLen N * progPrefixLen N :=
    Nat.mul_le_mul_right _ hr2
  have hMdef : dataLen N = N - progPrefixLen N := rfl
  have hNM : N ≤ 2 * dataLen N := by omega
  have hN4 : 4 ≤ N := by omega
  have hM4 : 4 ≤ dataLen N := by omega
  have hMM₀ : M₀ ≤ dataLen N := by omega
  have hMC : code.length ≤ dataLen N := by omega
  have hMI : I ≤ dataLen N := by omega
  have hP : 1 ≤ P.length := by simp [P, miniProgOfCode]
  have hv1 : 1 ≤ v := Nat.mul_pos hP (by unfold wordStride; omega)
  obtain ⟨prog, hprogdef⟩ : ∃ prog : Fin (progPrefixLen N) → Bool,
      prog = progFromList (r := progPrefixLen N) (encodeProgList v (compileWordTrans P)) :=
    ⟨_, rfl⟩
  have hparse : parseProgHeader prog = some v := by
    rw [hprogdef]; exact parseProgHeader_encodeProg v hv1 (compileWordTrans P) hKr
  refine ⟨hN4, by omega, prog, fun x => ?_⟩
  -- Pinned verifier equals the `MiniVM` result gated by `witBound`.
  have hver : ∀ w : List Bool, w.length ≤ W_bound N →
      verifierAccepts N (ModelTransfer.pinInput (pinProgInputMap N prog) x) w =
        (decide (w.length ≤ witBound (dataLen N)) && transferVerifies (dataLen N) x w) := by
    intro w hw
    have hN4n : ¬ N < 4 := by omega
    have hwn : ¬ w.length > W_bound N := by omega
    have hprog : (fun i : Fin (progPrefixLen N) =>
        ModelTransfer.pinInput (pinProgInputMap N prog) x
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrN⟩) = prog := by
      funext i
      have hpin : pinProgInputMap N prog ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrN⟩ =
          Sum.inr (prog i) := by
        unfold pinProgInputMap
        split_ifs with h
        · rfl
        · exact absurd i.isLt h
      change Sum.elim x id (pinProgInputMap N prog ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrN⟩) =
        prog i
      rw [hpin]
      rfl
    have hdata : (fun j : ℕ =>
        if hj : progPrefixLen N + j < N then
          ModelTransfer.pinInput (pinProgInputMap N prog) x ⟨progPrefixLen N + j, hj⟩
        else false) = finDataBits x := by
      funext j
      by_cases hj : progPrefixLen N + j < N
      · have hjM : j < dataLen N := by omega
        have hnr : ¬ progPrefixLen N + j < progPrefixLen N := by omega
        have hpin : pinProgInputMap N prog ⟨progPrefixLen N + j, hj⟩ = Sum.inl ⟨j, hjM⟩ := by
          unfold pinProgInputMap
          split_ifs with h
          · exact absurd h hnr
          · simp
        rw [dif_pos hj]
        change Sum.elim x id (pinProgInputMap N prog ⟨progPrefixLen N + j, hj⟩) =
          finDataBits x j
        rw [hpin]
        unfold finDataBits
        rw [dif_pos hjM]
        rfl
      · have hjM : ¬ j < dataLen N := by omega
        rw [dif_neg hj]
        unfold finDataBits
        rw [dif_neg hjM]
    obtain ⟨mx, hmx⟩ : ∃ mx, mx = dataLen N + 2 + 2 * code.length + w.length + 4 +
        (dataLen N + 2) ^ cm := ⟨_, rfl⟩
    have hwB : w.length ≤ (N + 2) ^ 500 := hw
    obtain ⟨hmxW, hIW, hT, hrem⟩ := prog2_side_bounds (M := dataLen N) (N := N)
      (C := code.length) (I := I) (cm := cm) (ct := ct) (wl := w.length) (mx := mx)
      hcm hct (by omega) (by omega) (by omega) hMC hMI hwB hmx
    have hvm := miniVM_to_runVM (code := code) (r := progPrefixLen N) (T := T_bound N) hKr
      (finDataBits x) (dataLen N) (listWitBits w) w.length mx I ((dataLen N + 2) ^ ct)
      (T_bound N) (decide (w.length ≤ witBound (dataLen N)) && transferVerifies (dataLen N) x w)
      (by omega) hmxW (imm_le_codeMaxImm code) hIW hT
      (fun h => by
        rcases h with h | h
        · omega
        · have hnot : ¬ w.length ≤ witBound (dataLen N) := by omega
          simp [hnot])
      (fun ⟨_, hwl⟩ => by
        have hd : decide (w.length ≤ witBound (dataLen N)) = true := decide_eq_true hwl
        rw [hd, Bool.true_and]
        exact hrun (dataLen N) hMM₀ x w hwl mx (by omega) hmxW)
      hrem
    unfold verifierAccepts
    simp only [hN4n, ↓reduceIte, hwn]
    change (match parseProgHeader (fun i : Fin (progPrefixLen N) =>
        ModelTransfer.pinInput (pinProgInputMap N prog) x
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrN⟩) with
      | none => false
      | some v => runVM _ v _ (dataLen N) (fun j => w.getD j false) w.length (T_bound N)
          ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩) = _
    rw [hprog, hparse, hdata, hprogdef]
    exact hvm
  change (∃ w : List Bool, w.length ≤ W_bound N ∧
      verifierAccepts N (ModelTransfer.pinInput (pinProgInputMap N prog) x) w = true) ↔
    transferB (dataLen N) x = true
  constructor
  · rintro ⟨w, hw, hacc⟩
    rw [hver w hw, Bool.and_eq_true] at hacc
    obtain ⟨h1, h2⟩ := hacc
    have hwl : w.length ≤ transferWitBound (dataLen N) := of_decide_eq_true h1
    unfold transferB
    rw [if_neg (show ¬ dataLen N < 4 by omega)]
    exact @decide_eq_true _ (Classical.propDecidable _) ⟨w, hwl, h2⟩
  · intro htb
    unfold transferB at htb
    rw [if_neg (show ¬ dataLen N < 4 by omega)] at htb
    obtain ⟨w, hwl, hv⟩ := @of_decide_eq_true _ (Classical.propDecidable _) htb
    have hwW : w.length ≤ W_bound N := le_trans hwl (w_B_le_w_bound N hN4)
    refine ⟨w, hwW, ?_⟩
    rw [hver w hwW]
    have hwl' : w.length ≤ witBound (dataLen N) := hwl
    simp [hwl', hv]

end Reduction

end Superlinear.ComputationBridge.Prog2Reduction
