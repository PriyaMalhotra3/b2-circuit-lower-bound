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

public import Superlinear.Spec
public import Superlinear.Interfaces
public import ModelTransfer.T4CircuitTransfer

/-!
# Top-Level Assembly Theorem (`main_contradiction_from_bridges`)

Proves with zero `sorry` that the five Stage-3 bridge propositions (`GeometryBridgeProp`,
`WalksBridgeProp`, `CompressionDiagBridgeProp`, `TransferBridgeProp`, `ProgramsFitInLProp`)
imply the headline unconditional superlinear `B_2` circuit lower bound for `L_NP`:
`∃ N₀, ∀ N ≥ N₀, ∀ C : B2Circuit N, C computes L_NP N → (1 / 10) * N * √(log₂ N) < C.numGates`.
-/

@[expose] public section

namespace Superlinear

/-- Monotonicity of `B2SizeLe` in the gate budget. -/
lemma b2SizeLe_mono {n : ℕ} {f : (Fin n → Bool) → Bool} {s₁ s₂ : ℕ}
    (hf : ModelTransfer.B2SizeLe f s₁) (hle : s₁ ≤ s₂) :
    ModelTransfer.B2SizeLe f s₂ := by
  rcases hf with ⟨C, hCs, hCe⟩
  exact ⟨C, le_trans hCs hle, hCe⟩

private lemma rpow_one_div_ge_nat {K d N : ℕ} (hd : 1 ≤ d) (hN : K ^ d ≤ N) :
    (K : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKd : ((K : ℝ) ^ d) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : ((K : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) ≤ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hK0 d) hKd (by positivity)
  rw [← Real.rpow_natCast (K : ℝ) d, ← Real.rpow_mul hK0] at h1
  rwa [mul_one_div_cancel hd0, Real.rpow_one] at h1

private lemma logb2_sqrt_transfer_bound {N : ℕ} (hN : 2 ^ 21 ≤ N) :
    (1 / 10 : ℝ) * (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) + 1 ≤
      (11 / 100 : ℝ) * (dataLen N : ℝ) * Real.sqrt (Real.logb 2 (dataLen N : ℝ)) := by
  have hN_ge_441 : 441 ≤ N := by omega
  have hsqrtN : Nat.sqrt N ≤ N / 21 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hmul : (Nat.sqrt N) * 21 ≤ N := by
      have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := by simpa [pow_two] using Nat.sqrt_le' N
      have h21 : 21 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr hN_ge_441
      exact le_trans (Nat.mul_le_mul_left (Nat.sqrt N) h21) hsq
    exact hmul
  have hM_ge : 20 * N ≤ 21 * dataLen N := by
    unfold dataLen progPrefixLen
    omega
  have hM_ge_pow : 2 ^ 20 ≤ dataLen N := by
    have : 21 * 2 ^ 20 ≤ 20 * N := by omega
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (dataLen N : ℝ) := by positivity
  have hNM : (N : ℝ) ≤ (21 / 20 : ℝ) * (dataLen N : ℝ) := by
    have hM_ge' : (20 : ℝ) * (N : ℝ) ≤ (21 : ℝ) * (dataLen N : ℝ) := by exact_mod_cast hM_ge
    linarith
  have hlogM_ge : (20 : ℝ) ≤ Real.logb 2 (dataLen N : ℝ) := by
    have h1 : ((2 : ℝ) ^ (20 : ℕ)) ≤ (dataLen N : ℝ) := by exact_mod_cast hM_ge_pow
    have h2 : Real.logb 2 ((2 : ℝ) ^ (20 : ℕ)) ≤ Real.logb 2 (dataLen N : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
    have hpow : Real.logb 2 ((2 : ℝ) ^ (20 : ℕ)) = (20 : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    linarith
  have hlogM_pos : (0 : ℝ) < Real.logb 2 (dataLen N : ℝ) := by linarith
  have hN_le_2M : (N : ℝ) ≤ 2 * (dataLen N : ℝ) := by linarith
  have hlog_step : Real.logb 2 (N : ℝ) ≤ (21 / 20 : ℝ) * Real.logb 2 (dataLen N : ℝ) := by
    have h1 : Real.logb 2 (N : ℝ) ≤ Real.logb 2 (2 * (dataLen N : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) hN_pos hN_le_2M
    have hmul : Real.logb 2 (2 * (dataLen N : ℝ)) =
        Real.logb 2 2 + Real.logb 2 (dataLen N : ℝ) :=
      Real.logb_mul (by norm_num) hM_pos.ne'
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    linarith
  have hsqrt_step : Real.sqrt (Real.logb 2 (N : ℝ)) ≤
      (103 / 100 : ℝ) * Real.sqrt (Real.logb 2 (dataLen N : ℝ)) := by
    have h1 : Real.sqrt (Real.logb 2 (N : ℝ)) ≤
        Real.sqrt ((21 / 20 : ℝ) * Real.logb 2 (dataLen N : ℝ)) :=
      Real.sqrt_le_sqrt hlog_step
    rw [Real.sqrt_mul (by norm_num)] at h1
    have h2120 : Real.sqrt (21 / 20 : ℝ) ≤ (103 / 100 : ℝ) := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    have hsq_nn : 0 ≤ Real.sqrt (Real.logb 2 (dataLen N : ℝ)) := Real.sqrt_nonneg _
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2120 hsq_nn)
  have hsqM_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.logb 2 (dataLen N : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) hlogM_pos.le]
    linarith
  have hM_big : (1000 : ℝ) ≤ (dataLen N : ℝ) * Real.sqrt (Real.logb 2 (dataLen N : ℝ)) := by
    have hM500 : (1000 : ℝ) ≤ (dataLen N : ℝ) := by
      have : 1000 ≤ dataLen N := by omega
      exact_mod_cast this
    calc (1000 : ℝ) ≤ (dataLen N : ℝ) := hM500
      _ = (dataLen N : ℝ) * 1 := by ring
      _ ≤ (dataLen N : ℝ) * Real.sqrt (Real.logb 2 (dataLen N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqM_ge1 hM_pos.le
  have hprod : (1 / 10 : ℝ) * (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) ≤
      (1 / 10 : ℝ) * ((21 / 20 : ℝ) * (dataLen N : ℝ)) *
        ((103 / 100 : ℝ) * Real.sqrt (Real.logb 2 (dataLen N : ℝ))) := by
    have hsqN_nn : 0 ≤ Real.sqrt (Real.logb 2 (N : ℝ)) := Real.sqrt_nonneg _
    have h1 : (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) ≤
        ((21 / 20 : ℝ) * (dataLen N : ℝ)) *
          ((103 / 100 : ℝ) * Real.sqrt (Real.logb 2 (dataLen N : ℝ))) :=
      mul_le_mul hNM hsqrt_step hsqN_nn (by positivity)
    linarith
  linarith

private lemma eventual_n_log_le_half_pow {ν : ℝ} (hν : 0 < ν) :
    ∃ N_lim : ℕ, ∀ N : ℕ, N_lim ≤ N →
      (1 / 10 : ℝ) * (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) + 2 ≤
        (((dataLen N / 2 : ℕ) : ℝ)) ^ ((1 : ℝ) + ν) ∧
      (1 / 10 : ℝ) * (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) + 1 ≤
        (dataLen N : ℝ) ^ ((3 : ℝ) / 2) := by
  let ν' : ℝ := min ν (1 / 2 : ℝ)
  have hν' : 0 < ν' := lt_min hν (by norm_num)
  have hν'_le_ν : ν' ≤ ν := min_le_left ν (1 / 2)
  have hν'_le_half : ν' ≤ 1 / 2 := min_le_right ν (1 / 2)
  obtain ⟨d₀, hd₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ν' / 2 by positivity)
  let d : ℕ := max 2 (d₀ + 1)
  have hd_ge2 : 2 ≤ d := le_max_left 2 (d₀ + 1)
  have hd_gt : d₀ + 1 ≤ d := le_max_right 2 (d₀ + 1)
  have hε_pos : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hε_le : (1 : ℝ) / (d : ℝ) ≤ ν' / 2 := by
    have h1 : (d₀ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd_gt
    have h2 : (1 : ℝ) / (d : ℝ) ≤ (1 : ℝ) / ((d₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h1
    exact le_trans h2 hd₀.le
  have h2ε_le : 2 * ((1 : ℝ) / (d : ℝ)) ≤ ν' := by linarith
  let ε : ℝ := (1 : ℝ) / (d : ℝ)
  have hln2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let C_const : ℝ := (1 / 10 : ℝ) / Real.sqrt ((2 * ε) * Real.log 2) + 1
  have hC_pos : 0 < C_const := by positivity
  let K : ℕ := Nat.ceil (C_const * 4 ^ (1 + ν')) + 10
  refine ⟨max 100 (K ^ d), fun N hN => ?_⟩
  have hN100 : 100 ≤ N := le_trans (le_max_left _ _) hN
  have hNK : K ^ d ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsqrtN : Nat.sqrt N ≤ N / 10 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    exact le_trans (Nat.mul_le_mul_left (Nat.sqrt N) (Nat.le_sqrt'.mpr hN100))
      (by simpa [pow_two] using Nat.sqrt_le' N)
  have hM_ge : 9 * N ≤ 10 * dataLen N := by
    unfold dataLen progPrefixLen
    omega
  have hM2_ge : N ≤ 4 * (dataLen N / 2) := by
    omega
  have hM2_ge1 : (1 : ℝ) ≤ ((dataLen N / 2 : ℕ) : ℝ) := by
    have : 1 ≤ dataLen N / 2 := by omega
    exact_mod_cast this
  have hN_le_4M2 : (N : ℝ) ≤ 4 * ((dataLen N / 2 : ℕ) : ℝ) := by exact_mod_cast hM2_ge
  have hlog_bd : Real.log (N : ℝ) ≤ (N : ℝ) ^ (2 * ε) / (2 * ε) :=
    Real.log_le_rpow_div hN_pos.le (by positivity)
  have hlogb_bd : Real.logb 2 (N : ℝ) ≤ (N : ℝ) ^ (2 * ε) / ((2 * ε) * Real.log 2) := by
    rw [Real.logb]
    calc Real.log (N : ℝ) / Real.log 2
        ≤ ((N : ℝ) ^ (2 * ε) / (2 * ε)) / Real.log 2 :=
          div_le_div_of_nonneg_right hlog_bd hln2_pos.le
      _ = (N : ℝ) ^ (2 * ε) / ((2 * ε) * Real.log 2) := by ring
  have hsqrt_bd : Real.sqrt (Real.logb 2 (N : ℝ)) ≤
      (N : ℝ) ^ ε / Real.sqrt ((2 * ε) * Real.log 2) := by
    have h1 : Real.sqrt (Real.logb 2 (N : ℝ)) ≤
        Real.sqrt ((N : ℝ) ^ (2 * ε) / ((2 * ε) * Real.log 2)) :=
      Real.sqrt_le_sqrt hlogb_bd
    rw [Real.sqrt_div (Real.rpow_nonneg hN_pos.le _)] at h1
    have hsq : Real.sqrt ((N : ℝ) ^ (2 * ε)) = (N : ℝ) ^ ε := by
      have hr : (N : ℝ) ^ (2 * ε) = ((N : ℝ) ^ ε) ^ 2 := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ ε) 2, ← Real.rpow_mul hN_pos.le]
        ring_nf
      rw [hr, Real.sqrt_sq (Real.rpow_nonneg hN_pos.le ε)]
    rwa [hsq] at h1
  have hN_ge_K : (K : ℝ) ≤ (N : ℝ) ^ ε := rpow_one_div_ge_nat (by omega) hNK
  have hNε_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ε := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    exact le_trans hK1 hN_ge_K
  have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlhs_le : (1 / 10 : ℝ) * (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) + 2 ≤
      C_const * (N : ℝ) ^ ((1 : ℝ) + ε) := by
    have h1 : (1 / 10 : ℝ) * (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) ≤
        (1 / 10 : ℝ) * (N : ℝ) * ((N : ℝ) ^ ε / Real.sqrt ((2 * ε) * Real.log 2)) :=
      mul_le_mul_of_nonneg_left hsqrt_bd (by positivity)
    have h2 : (1 / 10 : ℝ) * (N : ℝ) * ((N : ℝ) ^ ε / Real.sqrt ((2 * ε) * Real.log 2)) =
        ((1 / 10 : ℝ) / Real.sqrt ((2 * ε) * Real.log 2)) * ((N : ℝ) * (N : ℝ) ^ ε) := by ring
    have h3 : (N : ℝ) * (N : ℝ) ^ ε = (N : ℝ) ^ ((1 : ℝ) + ε) := by
      rw [Real.rpow_add hN_pos, Real.rpow_one]
    have h4 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) + ε) := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have hpow : (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) + ε) := by
        calc (N : ℝ) = (N : ℝ) * 1 := by ring
          _ ≤ (N : ℝ) * (N : ℝ) ^ ε := mul_le_mul_of_nonneg_left hNε_ge1 hN_pos.le
          _ = (N : ℝ) ^ ((1 : ℝ) + ε) := h3
      linarith
    have h4' : (2 : ℝ) ≤ 1 * (N : ℝ) ^ ((1 : ℝ) + ε) := by linarith
    have h123 : (1 / 10 : ℝ) * (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) ≤
        ((1 / 10 : ℝ) / Real.sqrt ((2 * ε) * Real.log 2)) * (N : ℝ) ^ ((1 : ℝ) + ε) := by
      rw [← h3, ← h2]
      exact h1
    calc (1 / 10 : ℝ) * (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) + 2
        ≤ ((1 / 10 : ℝ) / Real.sqrt ((2 * ε) * Real.log 2)) * (N : ℝ) ^ ((1 : ℝ) + ε) +
            1 * (N : ℝ) ^ ((1 : ℝ) + ε) := by linarith
      _ = C_const * (N : ℝ) ^ ((1 : ℝ) + ε) := by
          dsimp [C_const]
          ring
  have hrhs_ge : C_const * (N : ℝ) ^ ((1 : ℝ) + ε) ≤
      (((dataLen N / 2 : ℕ) : ℝ)) ^ ((1 : ℝ) + ν') := by
    have hC4 : C_const * 4 ^ (1 + ν') ≤ (N : ℝ) ^ ε := by
      have hk_le : (Nat.ceil (C_const * 4 ^ (1 + ν')) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (C_const * 4 ^ (1 + ν')) ≤ K)
      exact le_trans (le_trans (Nat.le_ceil _) hk_le) hN_ge_K
    have hpow_cmp : (N : ℝ) ^ ((1 : ℝ) + ε) * (N : ℝ) ^ ε = (N : ℝ) ^ ((1 : ℝ) + 2 * ε) := by
      rw [← Real.rpow_add hN_pos]
      ring_nf
    have hpow2 : (N : ℝ) ^ ((1 : ℝ) + 2 * ε) ≤ (N : ℝ) ^ ((1 : ℝ) + ν') :=
      Real.rpow_le_rpow_of_exponent_le hN1_ge1 (by linarith)
    have hM_pow : (N : ℝ) ^ ((1 : ℝ) + ν') ≤
        4 ^ (1 + ν') * (((dataLen N / 2 : ℕ) : ℝ)) ^ ((1 : ℝ) + ν') := by
      have h1 : (N : ℝ) ^ ((1 : ℝ) + ν') ≤ (4 * ((dataLen N / 2 : ℕ) : ℝ)) ^ ((1 : ℝ) + ν') :=
        Real.rpow_le_rpow hN_pos.le hN_le_4M2 (by positivity)
      rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
      exact h1
    have hmain : C_const * 4 ^ (1 + ν') * (N : ℝ) ^ ((1 : ℝ) + ε) ≤
        (N : ℝ) ^ ε * (N : ℝ) ^ ((1 : ℝ) + ε) :=
      mul_le_mul_of_nonneg_right hC4 (Real.rpow_nonneg hN_pos.le _)
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (1 + ν') := by positivity
    have h_mul_comm :
        (N : ℝ) ^ ε * (N : ℝ) ^ ((1 : ℝ) + ε) = (N : ℝ) ^ ((1 : ℝ) + ε) * (N : ℝ) ^ ε := by
      ring
    have hbound : C_const * 4 ^ (1 + ν') * (N : ℝ) ^ ((1 : ℝ) + ε) ≤
        4 ^ (1 + ν') * (((dataLen N / 2 : ℕ) : ℝ)) ^ ((1 : ℝ) + ν') := by
      calc C_const * 4 ^ (1 + ν') * (N : ℝ) ^ ((1 : ℝ) + ε)
          ≤ (N : ℝ) ^ ε * (N : ℝ) ^ ((1 : ℝ) + ε) := hmain
        _ = (N : ℝ) ^ ((1 : ℝ) + 2 * ε) := by rw [h_mul_comm, hpow_cmp]
        _ ≤ (N : ℝ) ^ ((1 : ℝ) + ν') := hpow2
        _ ≤ 4 ^ (1 + ν') * (((dataLen N / 2 : ℕ) : ℝ)) ^ ((1 : ℝ) + ν') := hM_pow
    have hdiv := div_le_div_of_nonneg_right hbound h4pos.le
    calc C_const * (N : ℝ) ^ ((1 : ℝ) + ε)
        = (C_const * 4 ^ (1 + ν') * (N : ℝ) ^ ((1 : ℝ) + ε)) / (4 ^ (1 + ν')) := by
          field_simp [h4pos.ne']
      _ ≤ (4 ^ (1 + ν') * (((dataLen N / 2 : ℕ) : ℝ)) ^ ((1 : ℝ) + ν')) / (4 ^ (1 + ν')) := hdiv
      _ = (((dataLen N / 2 : ℕ) : ℝ)) ^ ((1 : ℝ) + ν') := by
          field_simp [h4pos.ne']
  have h1 : (((dataLen N / 2 : ℕ) : ℝ)) ^ ((1 : ℝ) + ν') ≤
      (((dataLen N / 2 : ℕ) : ℝ)) ^ ((1 : ℝ) + ν) :=
    Real.rpow_le_rpow_of_exponent_le hM2_ge1 (by linarith)
  have h2 : (((dataLen N / 2 : ℕ) : ℝ)) ^ ((1 : ℝ) + ν') ≤
      (dataLen N : ℝ) ^ ((3 : ℝ) / 2) := by
    have hM_half : ((dataLen N / 2 : ℕ) : ℝ) ≤ (dataLen N : ℝ) := by
      exact_mod_cast Nat.div_le_self (dataLen N) 2
    have h_a : (((dataLen N / 2 : ℕ) : ℝ)) ^ ((1 : ℝ) + ν') ≤
        (dataLen N : ℝ) ^ ((1 : ℝ) + ν') :=
      Real.rpow_le_rpow (by positivity) hM_half (by positivity)
    have hM1 : (1 : ℝ) ≤ (dataLen N : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ dataLen N)
    have h_b : (dataLen N : ℝ) ^ ((1 : ℝ) + ν') ≤ (dataLen N : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    exact le_trans h_a h_b
  constructor
  · exact le_trans (le_trans hlhs_le hrhs_ge) h1
  · linarith [le_trans hlhs_le (le_trans hrhs_ge h2)]

private lemma sqrt_le_half {N : ℕ} (hN : 4 ≤ N) : Nat.sqrt N ≤ N / 2 := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h2 : 2 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr (by omega)
  exact le_trans (Nat.mul_le_mul_left (Nat.sqrt N) h2) (by simpa [pow_two] using Nat.sqrt_le' N)

/-- Top-level assembly theorem: any valid instantiation of the Stage-3 bridge propositions gives
the headline superlinear `B_2` circuit lower bound for `L_NP`. -/
theorem main_contradiction_from_bridges
    (L : ComputationLangs)
    (hGeom : GeometryBridgeProp)
    (hWalks : WalksBridgeProp)
    (hCompDiag : CompressionDiagBridgeProp L)
    (hTrans : TransferBridgeProp L)
    (hProg : ProgramsFitInLProp L) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ C : ModelTransfer.B2Circuit N,
        (∀ x : Fin N → Bool, C.eval x = L_NP N x) →
        (1 / 10 : ℝ) * (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) < (C.numGates : ℝ) := by
  by_contra hnot
  push Not at hnot
  rcases hWalks hGeom with ⟨k, t, b, hk9, ht1, hb3, htb, hCF⟩
  rcases hProg.1 k t b hk9 ht1 hb3 htb with ⟨N₁, hN₁⟩
  have hcf : ComparisonFamily := by
    apply hCF
    intro M₀
    let N_min := max N₁ (max (2 ^ 21) (2 * M₀ + 100))
    rcases hnot N_min with ⟨N, hN_ge, C, hCe, hCsz⟩
    have hN_pow21 : 2 ^ 21 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge
    have hN_M0 : 2 * M₀ + 100 ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge
    have hN_N1 : N₁ ≤ N := le_trans (le_max_left _ _) hN_ge
    have hsqrtN : Nat.sqrt N ≤ N / 2 := sqrt_le_half (by omega)
    have hM_ge_M0 : M₀ ≤ dataLen N := by
      unfold dataLen progPrefixLen
      omega
    have hLN : ModelTransfer.B2SizeLe (L_NP N) C.numGates := ⟨C, le_rfl, hCe⟩
    have hShift : ModelTransfer.B2SizeLe (ShiftTableTest k t b (dataLen N)) (C.numGates + 1) :=
      hN₁ N hN_N1 C.numGates hLN
    have hbd := logb2_sqrt_transfer_bound hN_pow21
    have hC_plus : ((C.numGates + 1 : ℕ) : ℝ) ≤
        (11 / 100 : ℝ) * (dataLen N : ℝ) * Real.sqrt (Real.logb 2 (dataLen N : ℝ)) := by
      push_cast
      linarith
    have hfloor : C.numGates + 1 ≤
        Nat.floor ((11 / 100 : ℝ) * (dataLen N : ℝ) * Real.sqrt (Real.logb 2 (dataLen N : ℝ))) :=
      Nat.le_floor hC_plus
    exact ⟨dataLen N, hM_ge_M0, b2SizeLe_mono hShift hfloor⟩
  rcases hCompDiag hcf with ⟨ν, hν, M₀, hDiag⟩
  rcases hTrans with ⟨M₁, hTrans'⟩
  rcases hProg.2 with ⟨N₂, hProg2⟩
  rcases eventual_n_log_le_half_pow hν with ⟨N_lim, hlim⟩
  let N_start := max (max N₂ N_lim) (2 * max M₀ M₁ + 100)
  rcases hnot N_start with ⟨N, hN_ge, C, hCe, hCsz⟩
  have hN_N2 : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge
  have hN_Nlim : N_lim ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge
  have hN_M : 2 * max M₀ M₁ + 100 ≤ N := le_trans (le_max_right _ _) hN_ge
  have hsqrtN : Nat.sqrt N ≤ N / 2 := sqrt_le_half (by omega)
  have hM_ge_M0 : M₀ ≤ dataLen N := by
    unfold dataLen progPrefixLen
    omega
  have hM_ge_M1 : M₁ ≤ dataLen N := by
    unfold dataLen progPrefixLen
    omega
  rcases hlim N hN_Nlim with ⟨hlim1, hlim2⟩
  have hLN : ModelTransfer.B2SizeLe (L_NP N) C.numGates := ⟨C, le_rfl, hCe⟩
  have hTB : ModelTransfer.B2SizeLe (L.transferB (dataLen N)) (C.numGates + 1) :=
    hProg2 N hN_N2 C.numGates hLN
  have hs32 : ((C.numGates + 1 : ℕ) : ℝ) ≤ (dataLen N : ℝ) ^ ((3 : ℝ) / 2) := by
    push_cast
    linarith
  have hs32_nat : C.numGates + 1 ≤ Nat.floor ((dataLen N : ℝ) ^ ((3 : ℝ) / 2)) :=
    Nat.le_floor hs32
  have hDH : ModelTransfer.B2SizeLe (L.diagH (dataLen N)) (C.numGates + 2) :=
    hTrans' (dataLen N) hM_ge_M1 (C.numGates + 1) hs32_nat hTB
  have hC2 : ((C.numGates + 2 : ℕ) : ℝ) ≤
      (((dataLen N / 2 : ℕ) : ℝ)) ^ ((1 : ℝ) + ν) := by
    push_cast
    linarith
  have hC2_nat : C.numGates + 2 ≤ Nat.floor ((((dataLen N / 2 : ℕ) : ℝ)) ^ ((1 : ℝ) + ν)) :=
    Nat.le_floor hC2
  exact hDiag (dataLen N) hM_ge_M0 (b2SizeLe_mono hDH hC2_nat)

end Superlinear
