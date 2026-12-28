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

public import Superlinear.CompressionBridge.CompressionDiagWiringSched

/-!
# Compression-to-Diag Parametric Schedule Budget (`§4B.4c`)

Derives all asymptotic capacity, `Dc` fit, microstep fuel, heap, `Q_k`, `packJobs`,
`S1EmitOK`, `WiringBitsFit`, and word-width inequalities required by `CompressionDiagWiring`
from `DiagScheduleBounds` for any normalized `EB := bridge_normalizeExplicitParams EB0` and
any `EB0`-dependent constants `(K_prog, K_cost, K_heap, K_const, d_cost)`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section WiringBudgetDefs

/-- Initial position count `(n + 3 * numGates + 2) * 2 * 2 ^ eHigh`. -/
def wiringNumPos0 (n numGates eHigh : ℕ) : ℕ :=
  (n + 3 * numGates + 2) * 2 * 2 ^ eHigh

/-- `Dc`-independent upper bound on `∑ pos, (Cinit.p pos).ops.length`. -/
def wiringInitSumOpsCap (n numGates eBeta eHigh A w : ℕ) : ℕ :=
  (4 + A) * w * 2 ^ (eBeta + eHigh) + wiringNumPos0 n numGates eHigh * (2 * eBeta + 2)

/-- Uniform upper bound on `maxWidth b + 1` (hence `maxWidth b`) across all `≤ t * (s₀ + 1)`
steps starting from `W₀ = B0`. -/
noncomputable def wiringMaxWidth (EB0 : ExplicitLaneSymBlockParams) (t B0 : ℕ) : ℕ :=
  canonStepW (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams ^
    (t * (EB0.s₀ + 1)) * (B0 + 1)

/-- Uniform upper bound on `op.argsLen` across all steps (initial bound `3`, step `canonStepA`). -/
noncomputable def wiringMaxArgs (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  max 3 (canonStepA (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams)

/-- Uniform upper bound on `∑ pos, (C.p pos).ops.length` across all `≤ t * (s₀ + 1)` steps. -/
noncomputable def wiringSumOpsCap (EB0 : ExplicitLaneSymBlockParams)
    (t numPos0 initSumOps : ℕ) : ℕ :=
  t * (EB0.s₀ + 1) *
    canonStepO (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams * numPos0 + initSumOps

/-- Uniform upper bound on `(C.p pos).ops.length` across all `≤ t * (s₀ + 1)` steps. -/
noncomputable def wiringMaxOpsPtwCap (EB0 : ExplicitLaneSymBlockParams)
    (t eBeta : ℕ) : ℕ :=
  let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
  canonStepF B ^ (t * (EB0.s₀ + 1)) *
    (2 * eBeta + 2 + 2 ^ eBeta + t * (EB0.s₀ + 1) * canonStepOptw B)

/-- Uniform upper bound on `(C.p pos).numHid` across all `≤ t * (s₀ + 1)` steps. -/
noncomputable def wiringMaxHidCap (EB0 : ExplicitLaneSymBlockParams)
    (t eBeta : ℕ) : ℕ :=
  let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
  let W := wiringMaxWidth EB0 t (2 ^ eBeta)
  let initHid := 384 * 2 ^ eBeta + eBeta * 2 ^ eBeta
  (max (canonStepF B) 1) ^ (t * (EB0.s₀ + 1)) *
    (initHid + (t * (EB0.s₀ + 1) + 1) *
      (canonStepH B + 2 * canonStepD B * canonStepW B) *
      W ^ 2 * (Nat.clog 2 (W + 1) + 2))

/-- Uniform upper bound on `(C.p pos).maxCount` across all `≤ t * (s₀ + 1)` steps. -/
noncomputable def wiringMaxCountCap (EB0 : ExplicitLaneSymBlockParams)
    (t B0 : ℕ) : ℕ :=
  let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
  let W := wiringMaxWidth EB0 t B0
  max (canonStepM B * W ^ 2 * (Nat.clog 2 (W + 1) + 2)) B0

/-- Integer ceiling of the additive energy constant in `canonWChainPtw_compression`. -/
noncomputable def wiringTermWidthConst (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
  Nat.ceil (Real.sqrt (4 * B.toLaneBlockParams.Eblk /
    (1 - 4 / (B.toLaneBlockParams.κblk : ℝ) ^ 2)))

/-- `Dc`-independent upper bound on terminal total arc width `∑ f, bT f`. -/
noncomputable def wiringTermWidthCap (EB0 : ExplicitLaneSymBlockParams)
    (t numPos0 B0 : ℕ) : ℕ :=
  Nat.floor ((2 : ℝ)⁻¹ ^ t * (numPos0 : ℝ) *
    (64 * (B0 : ℝ) + (wiringTermWidthConst EB0 : ℝ)))

/-- Fixed `Dc`-independent choice-tape length `N` for `wiringStepTapeDecoder` with
`bS = bE = w - 2` (using `bS + bE ≤ 2 * w`). -/
noncomputable def wiringChoiceLen (EB0 : ExplicitLaneSymBlockParams)
    (t w numPos0 B0 : ℕ) : ℕ :=
  t * (EB0.s₀ + 1) * (wiringStepBitsConst EB0 * (2 * w) * numPos0) +
    wiringTermWidthCap EB0 t numPos0 B0

/-- Per-job header constant in `wiring_symTotalLen_le` for `B.combLibOf initLib`. -/
noncomputable def wiringHdrConst (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  let lib := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib
  48 * vSymTM * 8 + 2 * lib.length + 5 * (lib.map fun c => c.gates.length).sum + 10

/-- Library wire bound for `B.combLibOf initLib`. -/
noncomputable def wiringLibWiresConst (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  max initLibMaxWires (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.libWiresConst

/-- Simple linear-in-`(numPos0 + R * A) * (w + 1)` bound on `wiringSumOpsCap`. -/
lemma wiring_sumOpsCap_le (EB0 : ExplicitLaneSymBlockParams)
    {n numGates eBeta eHigh A w t : ℕ}
    (hA : 1 ≤ A) (ht : t ≤ w) (heB : eBeta ≤ w) :
    let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let np0 := wiringNumPos0 n numGates eHigh
    let R := 2 ^ (eBeta + eHigh)
    wiringSumOpsCap EB0 t np0 (wiringInitSumOpsCap n numGates eBeta eHigh A w) ≤
      ((EB0.s₀ + 1) * canonStepO B + 5) * (np0 + R * A) * (w + 1) := by
  intro B np0 R
  have h1 : t * (EB0.s₀ + 1) * canonStepO B * np0 ≤
      (EB0.s₀ + 1) * canonStepO B * (np0 + R * A) * (w + 1) := by
    calc t * (EB0.s₀ + 1) * canonStepO B * np0
        = (EB0.s₀ + 1) * canonStepO B * np0 * t := by ring
      _ ≤ (EB0.s₀ + 1) * canonStepO B * (np0 + R * A) * (w + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (by omega)
  have h2 : (4 + A) * w * R ≤ 5 * (R * A) * (w + 1) := by
    have h4A : 4 + A ≤ 5 * A := by omega
    calc (4 + A) * w * R ≤ (5 * A) * (w + 1) * R :=
          Nat.mul_le_mul_right R (Nat.mul_le_mul h4A (Nat.le_succ w))
      _ = 5 * (R * A) * (w + 1) := by ring
  have h3 : np0 * (2 * eBeta + 2) ≤ 5 * np0 * (w + 1) := by
    calc np0 * (2 * eBeta + 2) ≤ np0 * (5 * (w + 1)) :=
          Nat.mul_le_mul_left np0 (by omega)
      _ = 5 * np0 * (w + 1) := by ring
  dsimp only [wiringSumOpsCap, wiringInitSumOpsCap]
  have h23 : (4 + A) * w * R + np0 * (2 * eBeta + 2) ≤ 5 * (np0 + R * A) * (w + 1) := by
    have heq : 5 * (np0 + R * A) * (w + 1) = 5 * (R * A) * (w + 1) + 5 * np0 * (w + 1) := by
      ring
    rw [heq]; exact Nat.add_le_add h2 h3
  have hrhs : ((EB0.s₀ + 1) * canonStepO B + 5) * (np0 + R * A) * (w + 1) =
      (EB0.s₀ + 1) * canonStepO B * (np0 + R * A) * (w + 1) +
      5 * (np0 + R * A) * (w + 1) := by ring
  rw [hrhs]
  exact Nat.add_le_add h1 h23

/-- Bundled asymptotic inequalities at `(M, C)` for `CompressionDiagWiring`. -/
structure WiringBudgetOK (EB0 : ExplicitLaneSymBlockParams)
    (K_prog K_cost K_heap K_const d_cost K_sym d_sym M : ℕ)
    (C : ModelTransfer.B2Circuit (M / 2)) : Prop where
  hs : DiagScheduleBounds
    (canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams) M K_sym d_sym
  hw12 : 12 ≤ diagSchedW M
  hL_w : diagSchedL
    (canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams) M <
    diagSchedW M - 1
  h2L_w : 2 ^ diagSchedL
    (canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams) M <
    2 ^ (diagSchedW M - 1)
  ht_le_w : diagSchedT
    (canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams) M ≤
    diagSchedW M
  heBeta_le_w : diagSchedEBeta M ≤ diagSchedW M
  hR_ge4 : 4 ≤ diagSchedR
    (canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams) M
  hu16_ge4 : 4 ≤ diagSchedU
    (canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams) M / 16
  hRA_half : diagSchedR
    (canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams) M *
    diagSchedA M < 2 ^ (diagSchedW M - 1)
  hRu16_w : diagSchedR
    (canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams) M *
    (diagSchedU
      (canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams) M / 16 + 1) <
    2 ^ diagSchedW M
  hl_w : Nat.clog 2 (natRoot200 M + 2) < diagSchedW M
  hv_w : vSymTM < 2 ^ diagSchedW M
  hkQ_le_n : natRoot200 M ≤ M / 2
  hWmax_le_kQ :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    wiringMaxWidth EB0 (diagSchedT p M) (diagSchedB0 M) ≤ natRoot200 M
  hmaxHid_le_kQ :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    wiringMaxHidCap EB0 (diagSchedT p M) (diagSchedEBeta M) ≤ natRoot200 M
  hconst_w2 :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let t := diagSchedT p M
    let w := diagSchedW M
    let B0 := diagSchedB0 M
    let R := diagSchedR p M
    let A := diagSchedA M
    let np0 := wiringNumPos0 (M / 2) C.numGates (p.b₀ * t)
    let N := wiringChoiceLen EB0 t w np0 B0
    let Wmax := wiringMaxWidth EB0 t B0
    let Hmax := wiringMaxHidCap EB0 t (diagSchedEBeta M)
    K_const * (np0 + R * A + N + Wmax + Hmax + 1) ^ 4 * (w + 1) ^ d_cost < 2 ^ (w - 2)
  hdc_ra :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    5 * K_prog + (symTableBits (natRoot200 M)).length + (3 + 6 * C.numGates) ≤
      diagSchedR p M * diagSchedA M
  hwork :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let t := diagSchedT p M
    let w := diagSchedW M
    let R := diagSchedR p M
    let A := diagSchedA M
    let u := diagSchedU p M
    let np0 := wiringNumPos0 (M / 2) C.numGates (p.b₀ * t)
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    48 + 42 * N + K_cost * (np0 + R * A + N + 1) * (w + 1) ^ d_cost + 6 ≤
      ramSeqNumSteps R A u
  hheap :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let t := diagSchedT p M
    let w := diagSchedW M
    let R := diagSchedR p M
    let A := diagSchedA M
    let np0 := wiringNumPos0 (M / 2) C.numGates (p.b₀ * t)
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    300 + N + K_heap * (np0 + R * A + N + 1) * (w + 1) ^ d_cost < 2 ^ (w - 1)
  hbits_fit :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    WiringBitsFit EB0 (wiringMaxWidth EB0 (diagSchedT p M) (diagSchedB0 M))
      (diagSchedW M - 2) (diagSchedW M - 2)
  hs1_six :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    S1EmitOK sixSiteRatSpec EB0.Esix (initLib.length + basicLibLen) (diagSchedW M)
      (2 * wiringMaxWidth EB0 (diagSchedT p M) (diagSchedB0 M) + 1) (diagSchedW M)
  hs1_D :
    let EB := bridge_normalizeExplicitParams EB0
    let p := canonBlockParams EB.toLaneSymBlockParams
    S1EmitOK (deg4RatSpec EB0.Dg (two_pow_pos_nat EB0.kD) EB0.H_nat) EB0.ED
      (initLib.length + basicLibLen + EB.lib₆.length) (diagSchedW M)
      (wiringMaxWidth EB0 (diagSchedT p M) (diagSchedB0 M)) (diagSchedW M)
  hjb_u :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    1 + diagSchedW M + natRoot200 M ≤ (diagSchedU p M / 16) / 2
  hjb_tot :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let t := diagSchedT p M
    let w := diagSchedW M
    let B0 := diagSchedB0 M
    let R := diagSchedR p M
    let A := diagSchedA M
    let u16 := diagSchedU p M / 16
    let l := Nat.clog 2 (natRoot200 M + 2)
    let np0 := wiringNumPos0 (M / 2) C.numGates (p.b₀ * t)
    let iOps := wiringInitSumOpsCap (M / 2) C.numGates (diagSchedEBeta M) (p.b₀ * t) A w
    let sOps := wiringSumOpsCap EB0 t np0 iOps
    let tw := wiringTermWidthCap EB0 t np0 B0
    (np0 * (1 + w + wiringHdrConst EB0 * (l + 1)) + 4 * tw +
      sOps * ((4 + 2 * wiringMaxArgs EB0) * (l + 1))) + u16 / 2 < R * (u16 - u16 / 2)
  hqk_len :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let t := diagSchedT p M
    let l := Nat.clog 2 (natRoot200 M + 2)
    wiringHdrConst EB0 * (l + 1) + 2 * (128 * wiringMaxWidth EB0 t (diagSchedB0 M)) +
      wiringMaxOpsPtwCap EB0 t (diagSchedEBeta M) *
        ((4 + 2 * wiringMaxArgs EB0) * (l + 1)) ≤ natRoot200 M
  hqk_work :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let t := diagSchedT p M
    let l := Nat.clog 2 (natRoot200 M + 2)
    14 * l + 2 * (128 * wiringMaxWidth EB0 t (diagSchedB0 M)) +
      2 * wiringMaxHidCap EB0 t (diagSchedEBeta M) +
      2 * wiringLibWiresConst EB0 + 17 ≤ natRoot200 M
  hqk_cnt :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    wiringMaxCountCap EB0 (diagSchedT p M) (diagSchedB0 M) ≤ natRoot200 M

end WiringBudgetDefs

section WiringBudgetProof

private lemma wb_natRoot200_pow_le (M : ℕ) : natRoot200 M ^ 200 ≤ M := by
  unfold natRoot200
  have hlt : M < (M + 1) ^ 200 := by
    have h1 : M + 1 ≤ (M + 1) ^ 200 :=
      Nat.le_self_pow (by decide) (M + 1)
    omega
  have hsome : ((List.range (M + 1)).find? (fun k => decide (M < (k + 1) ^ 200))).isSome = true :=
    List.find?_isSome.mpr ⟨M, List.mem_range.mpr (Nat.lt_succ_self M), decide_eq_true hlt⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨_, l₁, l₂, hl, hnone⟩ := List.find?_eq_some_iff_append.mp hk
  rw [hk, Option.getD_some]
  cases k with
  | zero => simp
  | succ k' =>
    have hlen : l₁.length < M + 1 := by
      have := congrArg List.length hl
      simp only [List.length_range, List.length_append, List.length_cons] at this
      omega
    have hkl : k' + 1 = l₁.length := by
      have hidx := congrArg (·[l₁.length]?) hl
      rw [List.getElem?_range hlen, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero] at hidx
      exact (Option.some.inj hidx).symm
    have hmem : k' ∈ l₁ := by
      have hidx := congrArg (·[k']?) hl
      rw [List.getElem?_range (by omega), List.getElem?_append_left (by omega)] at hidx
      exact List.mem_of_getElem? hidx.symm
    have hf := hnone k' hmem
    by_contra hgt
    rw [decide_eq_true (Nat.lt_of_not_le hgt)] at hf
    cases hf

private lemma wb_clog_le_logb {n : ℕ} (hn : 64 ≤ n) :
    (Nat.clog 2 (n + 2) : ℝ) ≤ Real.logb 2 (n : ℝ) + 2 := by
  set c := Nat.clog 2 (n + 2)
  have hc_pos : 1 ≤ c := Nat.clog_pos (by decide) (by omega)
  have hpow_lt : 2 ^ (c - 1) < n + 2 :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < n + 2)
  have hpow_le : 2 ^ (c - 1) ≤ 2 * n := by omega
  have hR : (2 : ℝ) ^ (c - 1) ≤ 2 * (n : ℝ) := by exact_mod_cast hpow_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : ((c - 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    simpa [Real.rpow_natCast] using hR
  have hmul : Real.logb 2 (2 * (n : ℝ)) = 1 + Real.logb 2 (n : ℝ) := by
    rw [Real.logb_mul (by norm_num) hn_pos.ne', Real.logb_self_eq_one (by norm_num)]
  have hcast : (c : ℝ) = ((c - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hc_pos).symm
  linarith

private lemma wb_n_lt_four_u_sq (p : CompressionBlockParams) {M : ℕ} (hn : 64 ≤ M / 2) :
    M / 2 < 4 * diagSchedU p M ^ 2 := by
  set n := M / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn1
  set alpha : ℝ := ((1 / 200 : ℝ) / 32) / (1024 * p.D0)
  have hD0 : 1 ≤ p.D0 := p.one_le_D0
  have halpha_le : alpha ≤ 1 := by
    dsimp only [alpha]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have he_ge : (1 / 2 : ℝ) ≤ 1 - alpha / 4 := by linarith
  set eu := diagSchedEU p M
  have hfl : (1 - alpha / 4) * Real.logb 2 (n : ℝ) < (eu : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2fl : Real.logb 2 (n : ℝ) < 2 * ((eu : ℝ) + 1) := by nlinarith
  have hr : (n : ℝ) < (4 * (2 ^ eu) ^ 2 : ℕ) := by
    calc (n : ℝ) = (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
      _ < (2 : ℝ) ^ (2 * ((eu : ℝ) + 1)) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2fl
      _ = (2 : ℝ) ^ ((2 * eu + 2 : ℕ) : ℝ) := by congr 1; push_cast; ring
      _ = ((2 ^ (2 * eu + 2) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
      _ = ((4 * (2 ^ eu) ^ 2 : ℕ) : ℝ) := by
          congr 1; rw [pow_add, pow_mul']; ring
  exact_mod_cast hr

private lemma wb_kQ_le_u_div (p : CompressionBlockParams) {M : ℕ}
    (hn : 64 ≤ M / 2) (hk : 1000 ≤ natRoot200 M) :
    100 * natRoot200 M ≤ diagSchedU p M := by
  set k := natRoot200 M
  set u := diagSchedU p M
  have hk200 : k ^ 200 ≤ M := wb_natRoot200_pow_le M
  have hk4 : k ^ 4 ≤ k ^ 200 := Nat.pow_le_pow_right (by omega) (by decide)
  have hM3 : M ≤ 3 * (M / 2) := by omega
  have hnu : M / 2 < 4 * u ^ 2 := wb_n_lt_four_u_sq p hn
  have hk4_u : k ^ 4 < 12 * u ^ 2 := by omega
  have h1000 : 1000000 * k ^ 2 ≤ k ^ 4 := by
    have : 1000 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    calc 1000000 * k ^ 2 = 1000 ^ 2 * k ^ 2 := by norm_num
      _ ≤ k ^ 2 * k ^ 2 := Nat.mul_le_mul_right _ this
      _ = k ^ 4 := by ring
  have hsq : (100 * k) ^ 2 < u ^ 2 := by
    have : (100 * k) ^ 2 = 10000 * k ^ 2 := by ring
    omega
  by_contra hgt
  have hle : u ^ 2 ≤ (100 * k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

private lemma wb_ramSeq_ge {R A u : ℕ} (hAu : A ≤ u / 16) (_hu16 : 16 ≤ u) :
    R * (u / 16) / 4 ≤ ramSeqNumSteps R A u := by
  dsimp only [ramSeqNumSteps]
  have h1 : 16 * (u / 16) ≤ u := Nat.mul_div_le u 16
  have h2 : R * (16 * (u / 16)) ≤ R * u := Nat.mul_le_mul_left R h1
  have h3 : R * A ≤ R * (u / 16) := Nat.mul_le_mul_left R hAu
  have h4 : 16 * (R * u / 16) ≤ R * u := Nat.mul_div_le (R * u) 16
  have h5 : R * (16 * (u / 16)) = 16 * (R * (u / 16)) := by ring
  omega

private lemma wb_pack_tot_lt {S R u16 : ℕ} (hR : 4 ≤ R) (hu : 4 ≤ u16)
    (hS : S ≤ R * u16 / 4) : S + u16 / 2 < R * (u16 - u16 / 2) := by
  set h := u16 / 2
  have hh_ge : 2 ≤ h := by omega
  have hu_le : u16 ≤ 2 * h + 1 := by omega
  have hsub : h ≤ u16 - h := by omega
  have h1 : R * u16 ≤ R * (2 * h + 1) := Nat.mul_le_mul_left R hu_le
  have h2 : R * h ≤ R * (u16 - h) := Nat.mul_le_mul_left R hsub
  have h3 : 4 * S ≤ R * u16 := by omega
  have h4 : 4 * (S + h) < 4 * (R * h) := by
    have hr : R * (2 * h + 1) = 2 * (R * h) + R := by ring
    have hRh : R + 4 * h < 2 * (R * h) := by
      have ha : R ≤ R * (h - 1) := Nat.le_mul_of_pos_right R (by omega)
      have hb : 4 * h ≤ R * h := Nat.mul_le_mul_right h hR
      nlinarith
    omega
  omega

private lemma wb_pow63_le_two_pow_w2 {M : ℕ} (hn : 64 ≤ M / 2) :
    (M / 2 + 2) ^ 63 ≤ 2 ^ (diagSchedW M - 2) := by
  set n := M / 2
  set c := Nat.clog 2 (n + 2)
  have hc : 2 ≤ c := by
    have : 2 ^ 1 < n + 2 := by omega
    exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr this
  have hle : n + 2 ≤ 2 ^ c := Nat.le_pow_clog (by decide) _
  have hexp : 63 * c ≤ 64 * c - 2 := by omega
  calc (n + 2) ^ 63 ≤ (2 ^ c) ^ 63 := Nat.pow_le_pow_left hle 63
    _ = 2 ^ (c * 63) := (pow_mul 2 c 63).symm
    _ = 2 ^ (63 * c) := by rw [Nat.mul_comm]
    _ ≤ 2 ^ (64 * c - 2) := Nat.pow_le_pow_right (by decide) hexp

private lemma wb_fw_le_c2 (B : LaneSymBlockParams) (t : ℕ) :
    canonStepF B ^ (t * (B.s₀ + 1)) * (canonStepW B ^ (t * (B.s₀ + 1))) ^ 2 ≤
      canonC2Nat B ^ t := by
  have hbase : canonStepF B ^ (B.s₀ + 1) * (canonStepW B ^ (B.s₀ + 1)) ^ 2 ≤ canonC2Nat B := by
    have h1 : 4 * canonStepF B ^ (B.s₀ + 1) * (canonStepW B ^ (B.s₀ + 1)) ^ 2 ≤ canonC2Nat B :=
      le_max_right _ _
    have h2 : canonStepF B ^ (B.s₀ + 1) * (canonStepW B ^ (B.s₀ + 1)) ^ 2 ≤
        4 * canonStepF B ^ (B.s₀ + 1) * (canonStepW B ^ (B.s₀ + 1)) ^ 2 := by
      rw [Nat.mul_assoc 4]
      exact Nat.le_mul_of_pos_left _ (by decide)
    exact h2.trans h1
  calc canonStepF B ^ (t * (B.s₀ + 1)) * (canonStepW B ^ (t * (B.s₀ + 1))) ^ 2
      = (canonStepF B ^ (B.s₀ + 1)) ^ t * ((canonStepW B ^ (B.s₀ + 1)) ^ t) ^ 2 := by
        rw [Nat.mul_comm t, pow_mul, pow_mul]
    _ = (canonStepF B ^ (B.s₀ + 1) * (canonStepW B ^ (B.s₀ + 1)) ^ 2) ^ t := by
        rw [mul_pow, pow_right_comm (canonStepW B ^ (B.s₀ + 1)) t 2]
    _ ≤ canonC2Nat B ^ t := Nat.pow_le_pow_left hbase t

private lemma wb_clog_Wmax_le (EB0 : ExplicitLaneSymBlockParams) (t eBeta : ℕ) :
    let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let W := wiringMaxWidth EB0 t (2 ^ eBeta)
    Nat.clog 2 (W + 1) + 2 ≤
      (t * (EB0.s₀ + 1) * (Nat.clog 2 (canonStepW B) + 1) + eBeta + 4) := by
  intro B W
  set cW := Nat.clog 2 (canonStepW B) + 1
  have hW_pow : canonStepW B ≤ 2 ^ cW :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hB0_pow : 2 ^ eBeta + 1 ≤ 2 ^ (eBeta + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := eBeta); omega
  have h1 : W ≤ 2 ^ (t * (EB0.s₀ + 1) * cW + (eBeta + 1)) := by
    dsimp only [W, wiringMaxWidth]
    calc canonStepW B ^ (t * (EB0.s₀ + 1)) * (2 ^ eBeta + 1)
        ≤ (2 ^ cW) ^ (t * (EB0.s₀ + 1)) * 2 ^ (eBeta + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hW_pow _) hB0_pow
      _ = 2 ^ (t * (EB0.s₀ + 1) * cW + (eBeta + 1)) := by
          rw [← pow_mul, Nat.mul_comm cW, ← pow_add]
  have h2 : W + 1 ≤ 2 ^ (t * (EB0.s₀ + 1) * cW + eBeta + 2) := by
    have hp : 2 ^ (t * (EB0.s₀ + 1) * cW + eBeta + 2) =
        2 * 2 ^ (t * (EB0.s₀ + 1) * cW + (eBeta + 1)) := by
      rw [show t * (EB0.s₀ + 1) * cW + eBeta + 2 =
        (t * (EB0.s₀ + 1) * cW + (eBeta + 1)) + 1 by omega, pow_succ']
    have hpos : 1 ≤ 2 ^ (t * (EB0.s₀ + 1) * cW + (eBeta + 1)) := Nat.one_le_two_pow
    omega
  have hc := (Nat.clog_le_iff_le_pow (by decide)).mpr h2
  omega

private lemma wb_pow_mono_real {L : ℝ} (hL : 1 ≤ L) {a b : ℕ} (hab : a ≤ b) :
    L ^ a ≤ L ^ b := pow_le_pow_right₀ hL hab

private lemma wb_nat_le_of_real_le {a b : ℕ} (h : (a : ℝ) ≤ (b : ℝ)) : a ≤ b :=
  Nat.cast_le.mp h

private lemma wb_le_sq_real {x : ℝ} (hx : 1 ≤ x) : x ≤ x ^ 2 := by nlinarith

private lemma wb_self_le_succ_sq_real {x : ℝ} (hx : 0 ≤ x) : x ≤ (x + 1) ^ 2 := by nlinarith

private lemma wb_sum7_le (a b c d e f g : ℕ) :
    let S := a + b + c + d + e + f + g + 1
    a ≤ S ∧ c + b ≤ S ∧ d ≤ S ∧ e ≤ S ∧ f ≤ S ∧ g ≤ S := by
  dsimp only; omega

private lemma wb_sum4_le (a b c d : ℕ) :
    let S := a + b + c + d
    a ≤ S ∧ b ≤ S ∧ c ≤ S ∧ d ≤ S := by
  dsimp only; omega

private lemma wb_sum2_le (a b : ℕ) : a ≤ a + b + 1 ∧ b ≤ a + b + 1 := by omega

private structure WbScalars (p : CompressionBlockParams) (M K_sym d_sym : ℕ) : Prop where
  hw12 : 12 ≤ diagSchedW M
  hL_w : diagSchedL p M < diagSchedW M - 1
  h2L_w : 2 ^ diagSchedL p M < 2 ^ (diagSchedW M - 1)
  ht_le_w : diagSchedT p M ≤ diagSchedW M
  heB_le_w : diagSchedEBeta M ≤ diagSchedW M
  hR_ge4 : 4 ≤ diagSchedR p M
  hu16_ge4 : 4 ≤ diagSchedU p M / 16
  hRA_half : diagSchedR p M * diagSchedA M < 2 ^ (diagSchedW M - 1)
  hRu16_w : diagSchedR p M * (diagSchedU p M / 16 + 1) < 2 ^ diagSchedW M
  hl_w : Nat.clog 2 (natRoot200 M + 2) < diagSchedW M
  hkQ_le_n : natRoot200 M ≤ M / 2
  hjb_u : 1 + diagSchedW M + natRoot200 M ≤ (diagSchedU p M / 16) / 2
  hw1_le_kQ : diagSchedW M + 1 ≤ natRoot200 M
  hA_pos : 1 ≤ diagSchedA M
  hR_pos : 1 ≤ diagSchedR p M
  hlg1 : (1 : ℝ) ≤ Real.logb 2 ((M / 2 : ℕ) : ℝ) + 2
  hw1_lg : ((diagSchedW M + 1 : ℕ) : ℝ) ≤ 128 * (Real.logb 2 ((M / 2 : ℕ) : ℝ) + 2)
  hl_lg : (Nat.clog 2 (natRoot200 M + 2) : ℝ) ≤ Real.logb 2 ((M / 2 : ℕ) : ℝ) + 2
  hl1_lg : ((Nat.clog 2 (natRoot200 M + 2) + 1 : ℕ) : ℝ) ≤
    2 * (Real.logb 2 ((M / 2 : ℕ) : ℝ) + 2)
  ht_lg : (diagSchedT p M : ℝ) ≤ Real.logb 2 ((M / 2 : ℕ) : ℝ) + 2
  heB_lg : (diagSchedEBeta M : ℝ) ≤ Real.logb 2 ((M / 2 : ℕ) : ℝ) + 2
  hKlg_kQ : (K_sym : ℝ) * (Real.logb 2 ((M / 2 : ℕ) : ℝ) + 2) ^ d_sym ≤ (natRoot200 M : ℝ)
  hn_le_X : ((M / 2 : ℕ) : ℝ) ≤ ((M / 2 : ℕ) : ℝ) ^ ((1 : ℝ) + p.nu)
  hR_eq : diagSchedR p M = 2 ^ (diagSchedEBeta M + p.b₀ * diagSchedT p M)

private lemma wb_basic_scalars (p : CompressionBlockParams) {M K_sym d_sym : ℕ}
    (hs : DiagScheduleBounds p M K_sym d_sym)
    (sc : BridgeSchedScalars p M)
    (hK1000 : 1000 ≤ K_sym) (hd1 : 1 ≤ d_sym) :
    WbScalars p M K_sym d_sym := by
  let n := M / 2
  let w := diagSchedW M
  let t := diagSchedT p M
  let eB := diagSchedEBeta M
  let B0 := diagSchedB0 M
  let R := diagSchedR p M
  let A := diagSchedA M
  let u := diagSchedU p M
  let L := diagSchedL p M
  let kQ := natRoot200 M
  let l := Nat.clog 2 (kQ + 2)
  let c := Nat.clog 2 (n + 2)
  let lg : ℝ := Real.logb 2 (n : ℝ) + 2
  have hn64 : 64 ≤ n := hs.hn64
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn1R
  have hlg1 : (1 : ℝ) ≤ lg := by dsimp only [lg]; linarith only [hlog_nn]
  have hc_ge7 : 7 ≤ c := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  have hw_eq : w = 64 * c := rfl
  have hw12 : 12 ≤ w := by omega
  have hc_lg : (c : ℝ) ≤ lg := wb_clog_le_logb hn64
  have hw1_lg : ((w + 1 : ℕ) : ℝ) ≤ 128 * lg := by
    have heq : ((w + 1 : ℕ) : ℝ) = 64 * (c : ℝ) + 1 := by
      rw [hw_eq]; push_cast; ring
    linarith only [heq, hc_lg, hlg1]
  have hpow_rel := diagScheduleBounds_pow_relations p M K_sym d_sym hs
  have hkQ_le_n : kQ ≤ n := hpow_rel.2.2.2.2.2.2.1
  have ht_lg : (t : ℝ) ≤ lg := hpow_rel.2.2.2.2.2.2.2.2
  have hl_le_c : l ≤ c := Nat.clog_mono_right 2 (by omega)
  have hl_w : l < w := by omega
  have hl_lg : (l : ℝ) ≤ lg := le_trans (by exact_mod_cast hl_le_c) hc_lg
  have hl1_lg : ((l + 1 : ℕ) : ℝ) ≤ 2 * lg := by
    push_cast; linarith only [hl_lg, hlg1]
  have hnc : n ≤ 2 ^ c := le_trans (by omega) (Nat.le_pow_clog (by decide) (n + 2))
  have hL_le_2c : L ≤ 2 * c := by
    have hRu : 2 ^ L = R * u := hpow_rel.2.2.2.1.symm
    have h2 : 2 ^ L ≤ 2 ^ (2 * c) := by
      rw [hRu, two_mul, pow_add]
      exact Nat.mul_le_mul (hs.hRn.trans hnc) (hs.hun.trans hnc)
    exact (Nat.pow_le_pow_iff_right (by decide)).mp h2
  have hL_w : L < w - 1 := by omega
  have h2L_w : 2 ^ L < 2 ^ (w - 1) := Nat.pow_lt_pow_right (by decide) hL_w
  have heB_le_c : eB ≤ c := by
    have hB0_le_n : 2 ^ eB ≤ n :=
      (Nat.le_mul_of_pos_right B0 (Nat.two_pow_pos (p.b₀ * t))).trans hs.hRn
    exact (Nat.pow_le_pow_iff_right (by decide)).mp (hB0_le_n.trans hnc)
  have heB_lg : (eB : ℝ) ≤ lg := le_trans (by exact_mod_cast heB_le_c) hc_lg
  have heB_le_w : eB ≤ w := by omega
  have hLsum : eB + p.b₀ * t + diagSchedEU p M = L := sc.hL_sum
  have ht_le_w : t ≤ w := by
    have h1 : t ≤ p.b₀ * t := Nat.le_mul_of_pos_left t p.hb₀
    omega
  have hA_pos : 1 ≤ A := Nat.one_le_two_pow
  have hR_pos : 1 ≤ R := by
    change 1 ≤ diagSchedR p M; rw [sc.hR_eq]; exact Nat.one_le_two_pow
  have hC2_ge1 : (1 : ℝ) ≤ p.C₂ := p.hC₂
  have hC2_2t : (1 : ℝ) ≤ p.C₂ ^ (2 * t) := one_le_pow₀ hC2_ge1
  have hB01_ge1 : (1 : ℝ) ≤ (B0 : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg B0)
  have hKlg_kQ : (K_sym : ℝ) * lg ^ d_sym ≤ (kQ : ℝ) := by
    have hmid : (1 : ℝ) ≤ p.C₂ ^ (2 * t) * ((B0 : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le hC2_2t hB01_ge1
    calc (K_sym : ℝ) * lg ^ d_sym
        = (K_sym : ℝ) * 1 * lg ^ d_sym := by ring
      _ ≤ (K_sym : ℝ) * (p.C₂ ^ (2 * t) * ((B0 : ℝ) + 1)) * lg ^ d_sym :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmid (Nat.cast_nonneg _)) (by positivity)
      _ ≤ (kQ : ℝ) := hs.hqk_cap
  have hK_le_kQ : K_sym ≤ kQ := wb_nat_le_of_real_le <| by
    calc (K_sym : ℝ) = (K_sym : ℝ) * 1 := (mul_one _).symm
      _ ≤ (K_sym : ℝ) * lg ^ d_sym :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hlg1) (Nat.cast_nonneg _)
      _ ≤ (kQ : ℝ) := hKlg_kQ
  have h100k_u : 100 * kQ ≤ u := wb_kQ_le_u_div p hn64 (hK1000.trans hK_le_kQ)
  have hu16_ge4 : 4 ≤ u / 16 := by omega
  have hw1_le_kQ : w + 1 ≤ kQ := wb_nat_le_of_real_le <| by
    have h128 : (128 : ℝ) ≤ (K_sym : ℝ) := by exact_mod_cast (show 128 ≤ K_sym by omega)
    calc ((w + 1 : ℕ) : ℝ) ≤ 128 * lg ^ 1 := by simpa only [pow_one] using hw1_lg
      _ ≤ (K_sym : ℝ) * lg ^ d_sym :=
          mul_le_mul h128 (wb_pow_mono_real hlg1 hd1) (by positivity) (Nat.cast_nonneg _)
      _ ≤ (kQ : ℝ) := hKlg_kQ
  have hjb_u : 1 + w + kQ ≤ (u / 16) / 2 := by omega
  let X : ℝ := (n : ℝ) ^ ((1 : ℝ) + p.nu)
  have hnu_pos : 0 < p.nu := p.nu_pos
  have hn_le_X : (n : ℝ) ≤ X := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ ((1 : ℝ) + p.nu) :=
          Real.rpow_le_rpow_of_exponent_le hn1R (by linarith only [hnu_pos])
  have hR_ge4 : 4 ≤ R := by
    have h1 : (4 : ℝ) * (n : ℝ) ≤ (R : ℝ) * (A : ℝ) := by
      have h4K : (4 : ℝ) ≤ (K_sym : ℝ) := by exact_mod_cast (show 4 ≤ K_sym by omega)
      calc (4 : ℝ) * (n : ℝ) ≤ (K_sym : ℝ) * X * 1 := by
            rw [mul_one]; exact mul_le_mul h4K hn_le_X (by positivity) (Nat.cast_nonneg _)
        _ ≤ (K_sym : ℝ) * X * lg ^ d_sym :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hlg1) (by positivity)
        _ ≤ (R : ℝ) * (A : ℝ) := hs.hRA_cap
    have h2 : (R : ℝ) * (A : ℝ) ≤ (R : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hs.hAn) (Nat.cast_nonneg _)
    exact_mod_cast le_of_mul_le_mul_right (h1.trans h2) hn_posR
  have hRA_half : R * A < 2 ^ (w - 1) := by
    have h1 : R * A ≤ R * u := Nat.mul_le_mul_left R (hs.hAu.trans (Nat.div_le_self u 16))
    have h2 : R * u ≤ R * u * w := Nat.le_mul_of_pos_right _ (by omega)
    exact lt_of_le_of_lt (h1.trans h2) hs.hRu_w
  have hRu16_w : R * (u / 16 + 1) < 2 ^ w := by
    have hu16 : 16 ≤ u := hs.hu16
    have h1 : u / 16 + 1 ≤ u := by omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left R h1) hs.hRu_lt_w
  exact ⟨hw12, hL_w, h2L_w, ht_le_w, heB_le_w, hR_ge4, hu16_ge4, hRA_half, hRu16_w,
    hl_w, hkQ_le_n, hjb_u, hw1_le_kQ, hA_pos, hR_pos, hlg1, hw1_lg, hl_lg, hl1_lg,
    ht_lg, heB_lg, hKlg_kQ, hn_le_X, sc.hR_eq⟩

private lemma wb_dc_fit {K_prog K_dc K_sym d_sym kQ nG R A : ℕ} {X lg : ℝ}
    (hKdc_eq : K_dc = 5 * K_prog + 48 * vSymTM * 9 + 10)
    (hKdc_le : K_dc ≤ K_sym) (hd1 : 1 ≤ d_sym)
    (hX_ge1 : 1 ≤ X) (hlg1 : 1 ≤ lg)
    (hl_lg : (Nat.clog 2 (kQ + 2) : ℝ) ≤ lg)
    (hCg_X : (nG : ℝ) ≤ X)
    (hRA_cap : (K_sym : ℝ) * X * lg ^ d_sym ≤ (R : ℝ) * (A : ℝ)) :
    5 * K_prog + (symTableBits kQ).length + (3 + 6 * nG) ≤ R * A := by
  refine wb_nat_le_of_real_le ?_
  rw [symTableBits_length]
  let l := Nat.clog 2 (kQ + 2)
  have h8l : ((8 + l : ℕ) : ℝ) ≤ 9 * lg := by push_cast; linarith only [hl_lg, hlg1]
  have hKdc : (K_dc : ℝ) ≤ (K_sym : ℝ) := by exact_mod_cast hKdc_le
  have h1 : 5 * (K_prog : ℝ) ≤ 5 * (K_prog : ℝ) * (X * lg) :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hX_ge1 hlg1)
  have hv48 : (0 : ℝ) ≤ 48 * (vSymTM : ℝ) :=
    mul_nonneg (by norm_num) (Nat.cast_nonneg vSymTM)
  have h2 : 48 * (vSymTM : ℝ) * ((8 + l : ℕ) : ℝ) ≤ 48 * (vSymTM : ℝ) * 9 * (X * lg) := by
    calc 48 * (vSymTM : ℝ) * ((8 + l : ℕ) : ℝ)
        ≤ 48 * (vSymTM : ℝ) * (9 * lg) := mul_le_mul_of_nonneg_left h8l hv48
      _ = 48 * (vSymTM : ℝ) * 9 * (1 * lg) := by ring
      _ ≤ 48 * (vSymTM : ℝ) * 9 * (X * lg) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hX_ge1 (le_trans zero_le_one hlg1))
            (mul_nonneg hv48 (by norm_num))
  have h3 : 3 + 6 * (nG : ℝ) ≤ 10 * (X * lg) := by
    have ha : 3 + 6 * (nG : ℝ) ≤ 10 * X * 1 := by linarith only [hCg_X, hX_ge1]
    calc _ ≤ 10 * X * lg := ha.trans (mul_le_mul_of_nonneg_left hlg1 (by positivity))
      _ = 10 * (X * lg) := by ring
  have hsum : ((5 * K_prog + 48 * vSymTM * (8 + l) + (3 + 6 * nG) : ℕ) : ℝ) =
      5 * (K_prog : ℝ) + 48 * (vSymTM : ℝ) * ((8 + l : ℕ) : ℝ) + (3 + 6 * (nG : ℝ)) := by
    push_cast; ring
  have hKeq : (K_dc : ℝ) * X * lg =
      5 * (K_prog : ℝ) * (X * lg) + 48 * (vSymTM : ℝ) * 9 * (X * lg) + 10 * (X * lg) := by
    rw [hKdc_eq]; push_cast; ring
  have hlhs : ((5 * K_prog + 48 * vSymTM * (8 + l) + (3 + 6 * nG) : ℕ) : ℝ) ≤
      (K_dc : ℝ) * X * lg ^ 1 := by
    rw [pow_one]; linarith only [hsum, hKeq, h1, h2, h3]
  calc _ ≤ (K_dc : ℝ) * X * lg ^ 1 := hlhs
    _ ≤ (K_sym : ℝ) * X * lg ^ d_sym :=
        mul_le_mul (mul_le_mul_of_nonneg_right hKdc (by positivity))
          (wb_pow_mono_real hlg1 hd1) (by positivity) (by positivity)
    _ ≤ (R : ℝ) * (A : ℝ) := hRA_cap
    _ = ((R * A : ℕ) : ℝ) := (Nat.cast_mul R A).symm

private lemma wb_np0_tw_N {n nG eH t w B0 R np0 tw N s1 sbK Etw K_N : ℕ}
    {X T1 T3 Tsum : ℝ}
    (hn64 : 64 ≤ n) (hB0_pos : 1 ≤ B0) (hR_mul : R = B0 * 2 ^ eH)
    (ht_le_w : t ≤ w) (hn_le_X : (n : ℝ) ≤ X) (hCg_X : (nG : ℝ) ≤ X)
    (hT1_eq : T1 = X * ((R : ℝ) / (B0 : ℝ)))
    (hT3_eq : T3 = (2 : ℝ)⁻¹ ^ t * T1 * ((B0 : ℝ) + 1))
    (hT1_le : T1 ≤ Tsum) (hT3_le : T3 ≤ Tsum) (hTsum_nn : 0 ≤ Tsum)
    (hnp0_eq : np0 = (n + 3 * nG + 2) * 2 * 2 ^ eH)
    (htw_fl : (tw : ℝ) ≤ (2 : ℝ)⁻¹ ^ t * (np0 : ℝ) * (64 * (B0 : ℝ) + (Etw : ℝ)))
    (hN_eq : N = t * s1 * (sbK * (2 * w) * np0) + tw)
    (hKN_eq : K_N = 2 * s1 * sbK + (64 + Etw) + 1) :
    (np0 : ℝ) ≤ 10 * T1 ∧
    (tw : ℝ) ≤ 10 * (64 + (Etw : ℝ)) * T3 ∧
    (N : ℝ) ≤ (K_N : ℝ) * (10 * Tsum) * ((w + 1 : ℕ) : ℝ) ^ 2 := by
  have hRdiv : (R : ℝ) / (B0 : ℝ) = ((2 ^ eH : ℕ) : ℝ) := by
    have hB0p : (0 : ℝ) < (B0 : ℝ) := by exact_mod_cast hB0_pos
    have hReq : (R : ℝ) = (B0 : ℝ) * ((2 ^ eH : ℕ) : ℝ) := by exact_mod_cast hR_mul
    rw [hReq, mul_div_cancel_left₀ _ hB0p.ne']
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hnp0_T1 : (np0 : ℝ) ≤ 10 * T1 := by
    have hsite : ((n : ℝ) + 3 * (nG : ℝ) + 2) * 2 ≤ 10 * X := by
      linarith only [hn_le_X, hCg_X, hn2]
    calc (np0 : ℝ) = ((n : ℝ) + 3 * (nG : ℝ) + 2) * 2 * ((2 ^ eH : ℕ) : ℝ) := by
          rw [hnp0_eq]; push_cast; ring
      _ ≤ (10 * X) * ((R : ℝ) / (B0 : ℝ)) := by
          rw [← hRdiv]; exact mul_le_mul_of_nonneg_right hsite (by positivity)
      _ = 10 * T1 := by rw [hT1_eq]; ring
  have hT1_nn : 0 ≤ T1 := by
    have hnp_nn : (0 : ℝ) ≤ (np0 : ℝ) := Nat.cast_nonneg np0
    linarith only [hnp_nn, hnp0_T1]
  have htw_T3 : (tw : ℝ) ≤ 10 * (64 + (Etw : ℝ)) * T3 := by
    have hbe : 64 * (B0 : ℝ) + (Etw : ℝ) ≤ (64 + (Etw : ℝ)) * ((B0 : ℝ) + 1) := by
      have hp : (0 : ℝ) ≤ (Etw : ℝ) * (B0 : ℝ) := by positivity
      linarith only [hp]
    calc (tw : ℝ) ≤ (2 : ℝ)⁻¹ ^ t * (10 * T1) * ((64 + (Etw : ℝ)) * ((B0 : ℝ) + 1)) :=
          htw_fl.trans (mul_le_mul (mul_le_mul_of_nonneg_left hnp0_T1 (by positivity))
            hbe (by positivity) (by positivity))
      _ = 10 * (64 + (Etw : ℝ)) * T3 := by rw [hT3_eq]; ring
  have hw1_ge1 : (1 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos w
  have hw1_sq : (1 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hw1_ge1
  have htw_le : (t : ℝ) * (w : ℝ) ≤ ((w + 1 : ℕ) : ℝ) ^ 2 := by
    have hnat : t * w ≤ (w + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (Nat.le_succ w)
    exact_mod_cast hnat
  have hnp : (np0 : ℝ) ≤ 10 * Tsum := by linarith only [hnp0_T1, hT1_le]
  have hp1 : ((t * s1 * (sbK * (2 * w) * np0) : ℕ) : ℝ) ≤
      (2 * (s1 : ℝ) * (sbK : ℝ)) * (10 * Tsum) * ((w + 1 : ℕ) : ℝ) ^ 2 := by
    calc ((t * s1 * (sbK * (2 * w) * np0) : ℕ) : ℝ)
        = (2 * (s1 : ℝ) * (sbK : ℝ)) * (np0 : ℝ) * ((t : ℝ) * (w : ℝ)) := by
          push_cast; ring
      _ ≤ (2 * (s1 : ℝ) * (sbK : ℝ)) * (10 * Tsum) * ((w + 1 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnp (by positivity))
            htw_le (by positivity) (by positivity)
  have hp2 : (tw : ℝ) ≤ (64 + (Etw : ℝ)) * (10 * Tsum) * ((w + 1 : ℕ) : ℝ) ^ 2 := by
    have h10 : 10 * T3 ≤ 10 * Tsum := by linarith only [hT3_le]
    calc (tw : ℝ) ≤ (64 + (Etw : ℝ)) * (10 * T3) * 1 := by linarith only [htw_T3]
      _ ≤ (64 + (Etw : ℝ)) * (10 * Tsum) * ((w + 1 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h10 (by positivity))
            hw1_sq (by positivity) (by positivity)
  have hNeq : (N : ℝ) = ((t * s1 * (sbK * (2 * w) * np0) : ℕ) : ℝ) + (tw : ℝ) := by
    rw [hN_eq]; push_cast; ring
  have hKNeq : (K_N : ℝ) * (10 * Tsum) * ((w + 1 : ℕ) : ℝ) ^ 2 =
      (2 * (s1 : ℝ) * (sbK : ℝ)) * (10 * Tsum) * ((w + 1 : ℕ) : ℝ) ^ 2 +
      (64 + (Etw : ℝ)) * (10 * Tsum) * ((w + 1 : ℕ) : ℝ) ^ 2 +
      1 * (10 * Tsum) * ((w + 1 : ℕ) : ℝ) ^ 2 := by
    rw [hKN_eq]; push_cast; ring
  have hpos0 : 0 ≤ 1 * (10 * Tsum) * ((w + 1 : ℕ) : ℝ) ^ 2 := by positivity
  exact ⟨hnp0_T1, htw_T3, by linarith only [hNeq, hKNeq, hp1, hp2, hpos0]⟩

private lemma wb_work_q {np0 R A N w K_N K_cost K_work_raw d_cost cap : ℕ} {Tsum : ℝ}
    (hTsum_ge1 : 1 ≤ Tsum)
    (hnp : (np0 : ℝ) ≤ 10 * Tsum)
    (hRA : (R : ℝ) * (A : ℝ) ≤ Tsum)
    (hN_le : (N : ℝ) ≤ (K_N : ℝ) * (10 * Tsum) * ((w + 1 : ℕ) : ℝ) ^ 2)
    (hKw : 54 + 42 * K_N + K_cost * (2 + K_N) ≤ K_work_raw)
    (hcap : (K_work_raw : ℝ) * (10 * Tsum) * ((w + 1 : ℕ) : ℝ) ^ (d_cost + 2) ≤ (cap : ℝ)) :
    48 + 42 * N + K_cost * (np0 + R * A + N + 1) * (w + 1) ^ d_cost + 6 ≤ cap := by
  refine wb_nat_le_of_real_le ?_
  let W1 : ℝ := ((w + 1 : ℕ) : ℝ)
  have hw1_ge1 : (1 : ℝ) ≤ W1 := by
    dsimp only [W1]; exact_mod_cast (show 1 ≤ w + 1 from Nat.succ_pos w)
  have hW2 : W1 ^ 2 ≤ W1 ^ (d_cost + 2) := wb_pow_mono_real hw1_ge1 (by omega)
  have hW0 : (1 : ℝ) ≤ W1 ^ (d_cost + 2) := one_le_pow₀ hw1_ge1
  have h10T : (1 : ℝ) ≤ 10 * Tsum := by linarith only [hTsum_ge1]
  have hnp_ra : (np0 : ℝ) + (R : ℝ) * (A : ℝ) + 1 ≤ 2 * (10 * Tsum) := by
    linarith only [hnp, hRA, hTsum_ge1]
  have hnp_w : (np0 : ℝ) + (R : ℝ) * (A : ℝ) + 1 ≤ 2 * (10 * Tsum) * W1 ^ 2 :=
    hnp_ra.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw1_ge1))
  have hbase : ((np0 + R * A + N + 1 : ℕ) : ℝ) ≤
      ((2 + K_N : ℕ) : ℝ) * (10 * Tsum) * W1 ^ 2 := by
    have heq : ((np0 + R * A + N + 1 : ℕ) : ℝ) =
        ((np0 : ℝ) + (R : ℝ) * (A : ℝ) + 1) + (N : ℝ) := by push_cast; ring
    have hr : ((2 + K_N : ℕ) : ℝ) * (10 * Tsum) * W1 ^ 2 =
        2 * (10 * Tsum) * W1 ^ 2 + (K_N : ℝ) * (10 * Tsum) * W1 ^ 2 := by push_cast; ring
    linarith only [heq, hr, hnp_w, hN_le]
  have ha : (54 : ℝ) ≤ 54 * (10 * Tsum) * W1 ^ (d_cost + 2) := by
    have hm := one_le_mul_of_one_le_of_one_le h10T hW0; linarith only [hm]
  have hb : 42 * (N : ℝ) ≤ 42 * (K_N : ℝ) * (10 * Tsum) * W1 ^ (d_cost + 2) := by
    calc 42 * (N : ℝ) ≤ 42 * ((K_N : ℝ) * (10 * Tsum) * W1 ^ 2) :=
          mul_le_mul_of_nonneg_left hN_le (by positivity)
      _ = 42 * (K_N : ℝ) * (10 * Tsum) * W1 ^ 2 := by ring
      _ ≤ 42 * (K_N : ℝ) * (10 * Tsum) * W1 ^ (d_cost + 2) :=
          mul_le_mul_of_nonneg_left hW2 (by positivity)
  have hc' : (K_cost : ℝ) * ((np0 + R * A + N + 1 : ℕ) : ℝ) * W1 ^ d_cost ≤
      (K_cost : ℝ) * ((2 + K_N : ℕ) : ℝ) * (10 * Tsum) * W1 ^ (d_cost + 2) := by
    calc _ ≤ (K_cost : ℝ) * (((2 + K_N : ℕ) : ℝ) * (10 * Tsum) * W1 ^ 2) * W1 ^ d_cost :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _)) (by positivity)
      _ = (K_cost : ℝ) * ((2 + K_N : ℕ) : ℝ) * (10 * Tsum) * (W1 ^ d_cost * W1 ^ 2) := by ring
      _ = _ := by rw [← pow_add]
  have hKsub : 54 + 42 * (K_N : ℝ) + (K_cost : ℝ) * ((2 + K_N : ℕ) : ℝ) ≤
      (K_work_raw : ℝ) := by exact_mod_cast hKw
  have hlhs : ((48 + 42 * N + K_cost * (np0 + R * A + N + 1) * (w + 1) ^ d_cost + 6 : ℕ) : ℝ) =
      54 + 42 * (N : ℝ) + (K_cost : ℝ) * ((np0 + R * A + N + 1 : ℕ) : ℝ) * W1 ^ d_cost := by
    dsimp only [W1]; push_cast; ring
  calc _ ≤ (54 + 42 * (K_N : ℝ) + (K_cost : ℝ) * ((2 + K_N : ℕ) : ℝ)) *
          (10 * Tsum) * W1 ^ (d_cost + 2) := by linarith only [hlhs, ha, hb, hc']
    _ ≤ (K_work_raw : ℝ) * (10 * Tsum) * W1 ^ (d_cost + 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hKsub (by positivity)) (by positivity)
    _ ≤ (cap : ℝ) := hcap

private lemma wb_jb_q {np0 R A w l tw sOps hdrK Etw mA K_ops K_work_raw d_cost cap : ℕ}
    {T1 T3 Tsum : ℝ}
    (hl_w : l < w) (hTsum_nn : 0 ≤ Tsum)
    (hnp0_T1 : (np0 : ℝ) ≤ 10 * T1)
    (hT1_le : T1 ≤ Tsum) (hT3_le : T3 ≤ Tsum)
    (hT12_le : T1 + (R : ℝ) * (A : ℝ) ≤ Tsum)
    (htw_T3 : (tw : ℝ) ≤ 10 * (64 + (Etw : ℝ)) * T3)
    (hsOps_le : sOps ≤ K_ops * (np0 + R * A) * (w + 1))
    (hKw : 1 + hdrK + 4 * (64 + Etw) + K_ops * (4 + 2 * mA) ≤ K_work_raw)
    (hcap : (K_work_raw : ℝ) * (10 * Tsum) * ((w + 1 : ℕ) : ℝ) ^ (d_cost + 2) ≤ (cap : ℝ)) :
    np0 * (1 + w + hdrK * (l + 1)) + 4 * tw +
      sOps * ((4 + 2 * mA) * (l + 1)) ≤ cap := by
  refine wb_nat_le_of_real_le ?_
  let W1 : ℝ := ((w + 1 : ℕ) : ℝ)
  have hw1_ge1 : (1 : ℝ) ≤ W1 := by
    dsimp only [W1]; exact_mod_cast (show 1 ≤ w + 1 from Nat.succ_pos w)
  have hW2 : W1 ^ 2 ≤ W1 ^ (d_cost + 2) := wb_pow_mono_real hw1_ge1 (by omega)
  have hl1_w1 : l + 1 ≤ w + 1 := by omega
  have h1 : (np0 : ℝ) * ((1 + w + hdrK * (l + 1) : ℕ) : ℝ) ≤
      (1 + (hdrK : ℝ)) * (10 * Tsum) * W1 ^ 2 := by
    have hn1 : 1 + w + hdrK * (l + 1) ≤ (1 + hdrK) * (w + 1) ^ 2 := by
      have ha : 1 + w + hdrK * (l + 1) ≤ (1 + hdrK) * (w + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hl1_w1)
      exact ha.trans (Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.le_mul_self _))
    have hnp : (np0 : ℝ) ≤ 10 * Tsum := by linarith only [hnp0_T1, hT1_le]
    calc _ ≤ (10 * Tsum) * ((1 + (hdrK : ℝ)) * W1 ^ 2) :=
          mul_le_mul hnp (by dsimp only [W1]; exact_mod_cast hn1)
            (by positivity) (by positivity)
      _ = (1 + (hdrK : ℝ)) * (10 * Tsum) * W1 ^ 2 := by ring
  have h2 : 4 * (tw : ℝ) ≤ 4 * (64 + (Etw : ℝ)) * (10 * Tsum) * W1 ^ 2 := by
    have hT3' : 4 * (64 + (Etw : ℝ)) * (10 * T3) ≤ 4 * (64 + (Etw : ℝ)) * (10 * Tsum) :=
      mul_le_mul_of_nonneg_left (by linarith only [hT3_le]) (by positivity)
    have h2a : 4 * (tw : ℝ) ≤ 4 * (64 + (Etw : ℝ)) * (10 * Tsum) := by
      linarith only [htw_T3, hT3']
    exact h2a.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw1_ge1))
  have h3 : (sOps : ℝ) * (((4 + 2 * mA) * (l + 1) : ℕ) : ℝ) ≤
      (K_ops : ℝ) * (4 + 2 * (mA : ℝ)) * (10 * Tsum) * W1 ^ 2 := by
    have hRA_nn : (0 : ℝ) ≤ (R : ℝ) * (A : ℝ) := by positivity
    have hnpra : ((np0 + R * A : ℕ) : ℝ) ≤ 10 * Tsum := by
      push_cast; linarith only [hnp0_T1, hT12_le, hRA_nn]
    have hsR : (sOps : ℝ) ≤ (K_ops : ℝ) * (10 * Tsum) * W1 := by
      calc (sOps : ℝ) ≤ (K_ops : ℝ) * ((np0 + R * A : ℕ) : ℝ) * W1 := by
            dsimp only [W1]; exact_mod_cast hsOps_le
        _ ≤ (K_ops : ℝ) * (10 * Tsum) * W1 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnpra (Nat.cast_nonneg _)) (by positivity)
    have hmR : (((4 + 2 * mA) * (l + 1) : ℕ) : ℝ) ≤ (4 + 2 * (mA : ℝ)) * W1 := by
      dsimp only [W1]; exact_mod_cast Nat.mul_le_mul_left (4 + 2 * mA) hl1_w1
    calc _ ≤ ((K_ops : ℝ) * (10 * Tsum) * W1) * ((4 + 2 * (mA : ℝ)) * W1) :=
          mul_le_mul hsR hmR (by positivity) (by positivity)
      _ = _ := by ring
  have hKsub : 1 + (hdrK : ℝ) + 4 * (64 + (Etw : ℝ)) +
      (K_ops : ℝ) * (4 + 2 * (mA : ℝ)) ≤ (K_work_raw : ℝ) := by exact_mod_cast hKw
  have hlhs : ((np0 * (1 + w + hdrK * (l + 1)) + 4 * tw +
      sOps * ((4 + 2 * mA) * (l + 1)) : ℕ) : ℝ) =
      (np0 : ℝ) * ((1 + w + hdrK * (l + 1) : ℕ) : ℝ) + 4 * (tw : ℝ) +
      (sOps : ℝ) * (((4 + 2 * mA) * (l + 1) : ℕ) : ℝ) := by push_cast; ring
  calc _ ≤ (1 + (hdrK : ℝ) + 4 * (64 + (Etw : ℝ)) +
          (K_ops : ℝ) * (4 + 2 * (mA : ℝ))) * (10 * Tsum) * W1 ^ 2 := by
        linarith only [hlhs, h1, h2, h3]
    _ ≤ (K_work_raw : ℝ) * (10 * Tsum) * W1 ^ (d_cost + 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hKsub (by positivity))
          hW2 (by positivity) (by positivity)
    _ ≤ (cap : ℝ) := hcap

private lemma wb_work_cap_raw {K_work_raw K_sym w d_cost d_sym cap : ℕ} {Tsum lg : ℝ}
    (hTsum_nn : 0 ≤ Tsum) (hlg1 : 1 ≤ lg)
    (hw1_lg : ((w + 1 : ℕ) : ℝ) ≤ 128 * lg)
    (hKw : K_work_raw * 10 * 128 ^ (d_cost + 2) ≤ K_sym)
    (hd : d_cost + 2 ≤ d_sym)
    (hwork_cap : (K_sym : ℝ) * Tsum * lg ^ d_sym ≤ (cap : ℝ)) :
    (K_work_raw : ℝ) * (10 * Tsum) * ((w + 1 : ℕ) : ℝ) ^ (d_cost + 2) ≤ (cap : ℝ) := by
  have hwp : ((w + 1 : ℕ) : ℝ) ^ (d_cost + 2) ≤
      (128 : ℝ) ^ (d_cost + 2) * lg ^ (d_cost + 2) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hw1_lg _
  have hKwR : ((K_work_raw * 10 * 128 ^ (d_cost + 2) : ℕ) : ℝ) ≤ (K_sym : ℝ) := by
    exact_mod_cast hKw
  calc (K_work_raw : ℝ) * (10 * Tsum) * ((w + 1 : ℕ) : ℝ) ^ (d_cost + 2)
      ≤ (K_work_raw : ℝ) * (10 * Tsum) *
          ((128 : ℝ) ^ (d_cost + 2) * lg ^ (d_cost + 2)) :=
        mul_le_mul_of_nonneg_left hwp (by positivity)
    _ = ((K_work_raw * 10 * 128 ^ (d_cost + 2) : ℕ) : ℝ) * Tsum * lg ^ (d_cost + 2) := by
        push_cast; ring
    _ ≤ (K_sym : ℝ) * Tsum * lg ^ d_sym :=
        mul_le_mul (mul_le_mul_of_nonneg_right hKwR (by positivity))
          (wb_pow_mono_real hlg1 hd) (by positivity) (by positivity)
    _ ≤ (cap : ℝ) := hwork_cap

private lemma wb_qk_OH {t s1 eB B0 cW stepF stepW stepO hC c2n Wmax Omax Hmax
    K_opsPtw K_hid : ℕ} {C2 lg : ℝ}
    (hB0_eq : B0 = 2 ^ eB) (hF_pos : 1 ≤ stepF) (hW_pos : 1 ≤ stepW)
    (hfw : stepF ^ (t * s1) * (stepW ^ (t * s1)) ^ 2 ≤ c2n ^ t)
    (hC2_eq : (c2n : ℝ) = C2) (hC2_ge1 : 1 ≤ C2)
    (hlg1 : 1 ≤ lg) (ht_lg : (t : ℝ) ≤ lg) (heB_lg : (eB : ℝ) ≤ lg)
    (hWmax_eq : Wmax = stepW ^ (t * s1) * (B0 + 1))
    (hclogW : Nat.clog 2 (Wmax + 1) + 2 ≤ t * s1 * cW + eB + 4)
    (hOmax_eq : Omax = stepF ^ (t * s1) * (2 * eB + 2 + B0 + t * s1 * stepO))
    (hHmax_eq : Hmax = stepF ^ (t * s1) *
      (384 * B0 + eB * B0 + (t * s1 + 1) * hC * Wmax ^ 2 * (Nat.clog 2 (Wmax + 1) + 2)))
    (hKo_eq : K_opsPtw = 4 + s1 * stepO)
    (hKh_eq : K_hid = 386 + (s1 + 1) * hC * (s1 * cW + 6)) :
    let Qbase : ℝ := C2 ^ (2 * t) * ((B0 : ℝ) + 1) ^ 2
    B0 ≤ Wmax ∧
    ((Wmax ^ 2 : ℕ) : ℝ) ≤ Qbase ∧
    (Wmax : ℝ) ≤ Qbase ∧
    ((Nat.clog 2 (Wmax + 1) + 2 : ℕ) : ℝ) ≤ ((s1 * cW + 6 : ℕ) : ℝ) * lg ∧
    (Omax : ℝ) ≤ (K_opsPtw : ℝ) * Qbase * lg ∧
    (Hmax : ℝ) ≤ (K_hid : ℝ) * Qbase * lg ^ 2 := by
  intro Qbase
  have hC2_2t : C2 ^ t ≤ C2 ^ (2 * t) := pow_le_pow_right₀ hC2_ge1 (by omega)
  have hB01_ge1 : (1 : ℝ) ≤ (B0 : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg B0)
  have hF1 : 1 ≤ stepF ^ (t * s1) := Nat.one_le_pow _ _ hF_pos
  have hWp1 : 1 ≤ stepW ^ (t * s1) := Nat.one_le_pow _ _ hW_pos
  have hW1' : 1 ≤ (stepW ^ (t * s1)) ^ 2 := Nat.one_le_pow _ _ hWp1
  have hB0_W : B0 ≤ Wmax := by
    rw [hWmax_eq]; exact (Nat.le_succ B0).trans (Nat.le_mul_of_pos_left _ hWp1)
  have hC2t_eq : ((c2n ^ t : ℕ) : ℝ) = C2 ^ t := by rw [Nat.cast_pow, hC2_eq]
  have hF_le : ((stepF ^ (t * s1) : ℕ) : ℝ) ≤ C2 ^ (2 * t) := by
    have hnat : stepF ^ (t * s1) ≤ c2n ^ t := (Nat.le_mul_of_pos_right _ hW1').trans hfw
    exact (by exact_mod_cast hnat : _ ≤ ((c2n ^ t : ℕ) : ℝ)).trans (hC2t_eq.le.trans hC2_2t)
  have hFW2_Q : ((stepF ^ (t * s1) * Wmax ^ 2 : ℕ) : ℝ) ≤ Qbase := by
    have h1 : stepF ^ (t * s1) * Wmax ^ 2 ≤ c2n ^ t * (B0 + 1) ^ 2 := by
      calc stepF ^ (t * s1) * Wmax ^ 2
          = (stepF ^ (t * s1) * (stepW ^ (t * s1)) ^ 2) * (B0 + 1) ^ 2 := by
            rw [hWmax_eq]; ring
        _ ≤ c2n ^ t * (B0 + 1) ^ 2 := Nat.mul_le_mul_right _ hfw
    calc ((stepF ^ (t * s1) * Wmax ^ 2 : ℕ) : ℝ)
        ≤ ((c2n ^ t : ℕ) : ℝ) * ((B0 : ℝ) + 1) ^ 2 := by exact_mod_cast h1
      _ = C2 ^ t * ((B0 : ℝ) + 1) ^ 2 := by rw [hC2t_eq]
      _ ≤ Qbase := mul_le_mul_of_nonneg_right hC2_2t (by positivity)
  have hWmax2_Q : ((Wmax ^ 2 : ℕ) : ℝ) ≤ Qbase :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left (Wmax ^ 2) hF1) hFW2_Q
  have hWmax_Q : (Wmax : ℝ) ≤ Qbase :=
    le_trans (by exact_mod_cast (by rw [sq]; exact Nat.le_mul_self Wmax : Wmax ≤ Wmax ^ 2))
      hWmax2_Q
  have hclogW_lg : ((Nat.clog 2 (Wmax + 1) + 2 : ℕ) : ℝ) ≤ ((s1 * cW + 6 : ℕ) : ℝ) * lg := by
    have h1R : ((Nat.clog 2 (Wmax + 1) + 2 : ℕ) : ℝ) ≤
        (t : ℝ) * ((s1 * cW : ℕ) : ℝ) + (eB : ℝ) + 4 := by
      calc _ ≤ ((t * s1 * cW + eB + 4 : ℕ) : ℝ) := by exact_mod_cast hclogW
        _ = _ := by push_cast; ring
    have ht' : (t : ℝ) * ((s1 * cW : ℕ) : ℝ) ≤ ((s1 * cW : ℕ) : ℝ) * lg := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left ht_lg (Nat.cast_nonneg _)
    have hr : ((s1 * cW + 6 : ℕ) : ℝ) * lg = ((s1 * cW : ℕ) : ℝ) * lg + 6 * lg := by
      push_cast; ring
    linarith only [h1R, ht', hr, heB_lg, hlg1]
  have hOmax_le : (Omax : ℝ) ≤ (K_opsPtw : ℝ) * Qbase * lg := by
    have heB_B0 : eB ≤ B0 := by rw [hB0_eq]; exact (Nat.lt_two_pow_self (n := eB)).le
    have hB_sq : (B0 : ℝ) + 1 ≤ ((B0 : ℝ) + 1) ^ 2 := wb_le_sq_real hB01_ge1
    have h1 : ((2 * eB + 2 + B0 : ℕ) : ℝ) ≤ 4 * ((B0 : ℝ) + 1) ^ 2 * lg := by
      have hnat : 2 * eB + 2 + B0 ≤ 4 * (B0 + 1) := by omega
      have hR : ((2 * eB + 2 + B0 : ℕ) : ℝ) ≤ 4 * ((B0 : ℝ) + 1) := by exact_mod_cast hnat
      exact (show _ ≤ 4 * ((B0 : ℝ) + 1) ^ 2 by linarith only [hR, hB_sq]).trans
        (le_mul_of_one_le_right (by positivity) hlg1)
    have h2 : ((t * s1 * stepO : ℕ) : ℝ) ≤
        ((s1 * stepO : ℕ) : ℝ) * ((B0 : ℝ) + 1) ^ 2 * lg := by
      have hb1 : (1 : ℝ) ≤ ((B0 : ℝ) + 1) ^ 2 := one_le_pow₀ hB01_ge1
      calc ((t * s1 * stepO : ℕ) : ℝ)
          = ((s1 * stepO : ℕ) : ℝ) * 1 * (t : ℝ) := by push_cast; ring
        _ ≤ ((s1 * stepO : ℕ) : ℝ) * ((B0 : ℝ) + 1) ^ 2 * lg :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _))
              ht_lg (by positivity) (by positivity)
    have hinner : ((2 * eB + 2 + B0 + t * s1 * stepO : ℕ) : ℝ) ≤
        (K_opsPtw : ℝ) * ((B0 : ℝ) + 1) ^ 2 * lg := by
      have heq : ((2 * eB + 2 + B0 + t * s1 * stepO : ℕ) : ℝ) =
          ((2 * eB + 2 + B0 : ℕ) : ℝ) + ((t * s1 * stepO : ℕ) : ℝ) := by push_cast; ring
      have hK : (K_opsPtw : ℝ) * ((B0 : ℝ) + 1) ^ 2 * lg =
          4 * ((B0 : ℝ) + 1) ^ 2 * lg +
          ((s1 * stepO : ℕ) : ℝ) * ((B0 : ℝ) + 1) ^ 2 * lg := by
        rw [hKo_eq]; push_cast; ring
      linarith only [heq, hK, h1, h2]
    calc (Omax : ℝ) = ((stepF ^ (t * s1) : ℕ) : ℝ) *
            ((2 * eB + 2 + B0 + t * s1 * stepO : ℕ) : ℝ) := by
          rw [hOmax_eq]; push_cast; ring
      _ ≤ C2 ^ (2 * t) * ((K_opsPtw : ℝ) * ((B0 : ℝ) + 1) ^ 2 * lg) :=
          mul_le_mul hF_le hinner (by positivity) (by positivity)
      _ = (K_opsPtw : ℝ) * Qbase * lg := by dsimp only [Qbase]; ring
  have hHmax_le : (Hmax : ℝ) ≤ (K_hid : ℝ) * Qbase * lg ^ 2 := by
    have h1 : ((stepF ^ (t * s1) * (384 * B0 + eB * B0) : ℕ) : ℝ) ≤ 386 * Qbase * lg ^ 2 := by
      have h384 : 384 + (eB : ℝ) ≤ 386 * lg := by linarith only [heB_lg, hlg1]
      have hB_sq : (B0 : ℝ) ≤ ((B0 : ℝ) + 1) ^ 2 := wb_self_le_succ_sq_real (Nat.cast_nonneg _)
      have hi : ((384 * B0 + eB * B0 : ℕ) : ℝ) ≤ 386 * ((B0 : ℝ) + 1) ^ 2 * lg := by
        calc ((384 * B0 + eB * B0 : ℕ) : ℝ) = (384 + (eB : ℝ)) * (B0 : ℝ) := by push_cast; ring
          _ ≤ (386 * lg) * ((B0 : ℝ) + 1) ^ 2 :=
              mul_le_mul h384 hB_sq (by positivity) (by positivity)
          _ = 386 * ((B0 : ℝ) + 1) ^ 2 * lg := by ring
      calc ((stepF ^ (t * s1) * (384 * B0 + eB * B0) : ℕ) : ℝ)
          = ((stepF ^ (t * s1) : ℕ) : ℝ) * ((384 * B0 + eB * B0 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ C2 ^ (2 * t) * (386 * ((B0 : ℝ) + 1) ^ 2 * lg) :=
            mul_le_mul hF_le hi (by positivity) (by positivity)
        _ = 386 * Qbase * lg ^ 1 := by dsimp only [Qbase]; ring
        _ ≤ 386 * Qbase * lg ^ 2 :=
            mul_le_mul_of_nonneg_left (wb_pow_mono_real hlg1 (by decide)) (by positivity)
    have h2 : ((stepF ^ (t * s1) *
        ((t * s1 + 1) * hC * Wmax ^ 2 * (Nat.clog 2 (Wmax + 1) + 2)) : ℕ) : ℝ) ≤
        (((s1 + 1) * hC * (s1 * cW + 6) : ℕ) : ℝ) * Qbase * lg ^ 2 := by
      have hts : ((t * s1 + 1 : ℕ) : ℝ) ≤ ((s1 + 1 : ℕ) : ℝ) * lg := by
        have ht' : (t : ℝ) * (s1 : ℝ) ≤ (s1 : ℝ) * lg := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left ht_lg (Nat.cast_nonneg _)
        push_cast; linarith only [ht', hlg1]
      calc _ = ((stepF ^ (t * s1) * Wmax ^ 2 : ℕ) : ℝ) * (hC : ℝ) *
              ((t * s1 + 1 : ℕ) : ℝ) * ((Nat.clog 2 (Wmax + 1) + 2 : ℕ) : ℝ) := by
            push_cast; ring
        _ ≤ Qbase * (hC : ℝ) * (((s1 + 1 : ℕ) : ℝ) * lg) *
              (((s1 * cW + 6 : ℕ) : ℝ) * lg) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_right hFW2_Q (Nat.cast_nonneg _))
                hts (by positivity) (by positivity))
              hclogW_lg (by positivity) (by positivity)
        _ = (((s1 + 1) * hC * (s1 * cW + 6) : ℕ) : ℝ) * Qbase * lg ^ 2 := by
            push_cast; ring
    have hHeq : (Hmax : ℝ) =
        ((stepF ^ (t * s1) * (384 * B0 + eB * B0) : ℕ) : ℝ) +
        ((stepF ^ (t * s1) *
          ((t * s1 + 1) * hC * Wmax ^ 2 * (Nat.clog 2 (Wmax + 1) + 2)) : ℕ) : ℝ) := by
      rw [hHmax_eq]; push_cast; ring
    have hKeq : (K_hid : ℝ) * Qbase * lg ^ 2 =
        386 * Qbase * lg ^ 2 +
        (((s1 + 1) * hC * (s1 * cW + 6) : ℕ) : ℝ) * Qbase * lg ^ 2 := by
      rw [hKh_eq]; push_cast; ring
    linarith only [hHeq, hKeq, h1, h2]
  exact ⟨hB0_W, hWmax2_Q, hWmax_Q, hclogW_lg, hOmax_le, hHmax_le⟩

private lemma wb_qk_finish {B0 l kQ s1 cW mA hdrK libW stepM Wmax Omax Hmax
    K_opsPtw K_hid K_qk : ℕ} {Qbase lg : ℝ}
    (hQbase_ge1 : 1 ≤ Qbase) (hlg1 : 1 ≤ lg)
    (hl_lg : (l : ℝ) ≤ lg) (hl1_lg : ((l + 1 : ℕ) : ℝ) ≤ 2 * lg)
    (hB0_W : B0 ≤ Wmax)
    (hWmax2_Q : ((Wmax ^ 2 : ℕ) : ℝ) ≤ Qbase)
    (hWmax_Q : (Wmax : ℝ) ≤ Qbase)
    (hclogW_lg : ((Nat.clog 2 (Wmax + 1) + 2 : ℕ) : ℝ) ≤ ((s1 * cW + 6 : ℕ) : ℝ) * lg)
    (hOmax_le : (Omax : ℝ) ≤ (K_opsPtw : ℝ) * Qbase * lg)
    (hHmax_le : (Hmax : ℝ) ≤ (K_hid : ℝ) * Qbase * lg ^ 2)
    (hK1 : hdrK * 2 + 256 + K_opsPtw * (4 + 2 * mA) * 2 ≤ K_qk)
    (hK2 : 14 + 256 + 2 * K_hid + 2 * libW + 17 ≤ K_qk)
    (hK3 : stepM * (s1 * cW + 6) + 1 ≤ K_qk)
    (hQ_cap : (K_qk : ℝ) * Qbase * lg ^ 2 ≤ (kQ : ℝ)) :
    hdrK * (l + 1) + 2 * (128 * Wmax) + Omax * ((4 + 2 * mA) * (l + 1)) ≤ kQ ∧
    14 * l + 2 * (128 * Wmax) + 2 * Hmax + 2 * libW + 17 ≤ kQ ∧
    max (stepM * Wmax ^ 2 * (Nat.clog 2 (Wmax + 1) + 2)) B0 ≤ kQ ∧
    Wmax ≤ kQ ∧ Hmax ≤ kQ := by
  have hQlg2_ge1 : (1 : ℝ) ≤ Qbase * lg ^ 2 :=
    one_le_mul_of_one_le_of_one_le hQbase_ge1 (one_le_pow₀ hlg1)
  have hlg_le_sq : lg ≤ lg ^ 2 := wb_le_sq_real hlg1
  have hW_Q : (Wmax : ℝ) ≤ Qbase * lg ^ 2 :=
    hWmax_Q.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlg1))
  have hqk_len : hdrK * (l + 1) + 2 * (128 * Wmax) + Omax * ((4 + 2 * mA) * (l + 1)) ≤ kQ := by
    refine wb_nat_le_of_real_le ?_
    have ha : (hdrK : ℝ) * ((l + 1 : ℕ) : ℝ) ≤ (hdrK : ℝ) * 2 * (Qbase * lg ^ 2) := by
      calc _ ≤ (hdrK : ℝ) * (2 * lg) := mul_le_mul_of_nonneg_left hl1_lg (Nat.cast_nonneg _)
        _ = (hdrK : ℝ) * 2 * (1 * lg) := by ring
        _ ≤ (hdrK : ℝ) * 2 * (Qbase * lg ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hQbase_ge1 hlg_le_sq (by positivity) (by positivity)) (by positivity)
    have hb : 256 * (Wmax : ℝ) ≤ 256 * (Qbase * lg ^ 2) := by linarith only [hW_Q]
    have hc' : (Omax : ℝ) * (((4 + 2 * mA) * (l + 1) : ℕ) : ℝ) ≤
        (K_opsPtw : ℝ) * (4 + 2 * (mA : ℝ)) * 2 * (Qbase * lg ^ 2) := by
      have hm : (((4 + 2 * mA) * (l + 1) : ℕ) : ℝ) ≤ (4 + 2 * (mA : ℝ)) * (2 * lg) := by
        rw [Nat.cast_mul]; push_cast
        exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add, Nat.cast_one] using hl1_lg)
          (by positivity)
      calc _ ≤ ((K_opsPtw : ℝ) * Qbase * lg) * ((4 + 2 * (mA : ℝ)) * (2 * lg)) :=
            mul_le_mul hOmax_le hm (by positivity) (by positivity)
        _ = _ := by ring
    have hKsub : (hdrK : ℝ) * 2 + 256 + (K_opsPtw : ℝ) * (4 + 2 * (mA : ℝ)) * 2 ≤
        (K_qk : ℝ) := by exact_mod_cast hK1
    have hlhs : ((hdrK * (l + 1) + 2 * (128 * Wmax) +
        Omax * ((4 + 2 * mA) * (l + 1)) : ℕ) : ℝ) =
        (hdrK : ℝ) * ((l + 1 : ℕ) : ℝ) + 256 * (Wmax : ℝ) +
        (Omax : ℝ) * (((4 + 2 * mA) * (l + 1) : ℕ) : ℝ) := by push_cast; ring
    calc _ ≤ ((hdrK : ℝ) * 2 + 256 + (K_opsPtw : ℝ) * (4 + 2 * (mA : ℝ)) * 2) *
            (Qbase * lg ^ 2) := by linarith only [hlhs, ha, hb, hc']
      _ ≤ (K_qk : ℝ) * (Qbase * lg ^ 2) := mul_le_mul_of_nonneg_right hKsub (by positivity)
      _ = (K_qk : ℝ) * Qbase * lg ^ 2 := by ring
      _ ≤ (kQ : ℝ) := hQ_cap
  have hqk_work : 14 * l + 2 * (128 * Wmax) + 2 * Hmax + 2 * libW + 17 ≤ kQ := by
    refine wb_nat_le_of_real_le ?_
    have hl_Q : (l : ℝ) ≤ Qbase * lg ^ 2 := by
      calc (l : ℝ) ≤ 1 * lg ^ 2 := by linarith only [hl_lg, hlg_le_sq]
        _ ≤ Qbase * lg ^ 2 := mul_le_mul_of_nonneg_right hQbase_ge1 (by positivity)
    have hlib_Q : 2 * (libW : ℝ) + 17 ≤ (2 * (libW : ℝ) + 17) * (Qbase * lg ^ 2) :=
      le_mul_of_one_le_right (by positivity) hQlg2_ge1
    have hKsub : 14 + 256 + 2 * (K_hid : ℝ) + 2 * (libW : ℝ) + 17 ≤ (K_qk : ℝ) := by
      exact_mod_cast hK2
    have hlhs : ((14 * l + 2 * (128 * Wmax) + 2 * Hmax + 2 * libW + 17 : ℕ) : ℝ) =
        14 * (l : ℝ) + 256 * (Wmax : ℝ) + 2 * (Hmax : ℝ) + (2 * (libW : ℝ) + 17) := by
      push_cast; ring
    calc _ ≤ (14 + 256 + 2 * (K_hid : ℝ) + 2 * (libW : ℝ) + 17) * (Qbase * lg ^ 2) := by
          linarith only [hlhs, hl_Q, hW_Q, hHmax_le, hlib_Q]
      _ ≤ (K_qk : ℝ) * (Qbase * lg ^ 2) := mul_le_mul_of_nonneg_right hKsub (by positivity)
      _ = (K_qk : ℝ) * Qbase * lg ^ 2 := by ring
      _ ≤ (kQ : ℝ) := hQ_cap
  have hqk_cnt : max (stepM * Wmax ^ 2 * (Nat.clog 2 (Wmax + 1) + 2)) B0 ≤ kQ := by
    refine max_le (wb_nat_le_of_real_le ?_) (by omega)
    have hKsub : ((stepM * (s1 * cW + 6) : ℕ) : ℝ) ≤ (K_qk : ℝ) := by
      exact_mod_cast (show stepM * (s1 * cW + 6) ≤ K_qk by omega)
    calc ((stepM * Wmax ^ 2 * (Nat.clog 2 (Wmax + 1) + 2) : ℕ) : ℝ)
        = (stepM : ℝ) * ((Wmax ^ 2 : ℕ) : ℝ) *
            ((Nat.clog 2 (Wmax + 1) + 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (stepM : ℝ) * Qbase * (((s1 * cW + 6 : ℕ) : ℝ) * lg) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hWmax2_Q (Nat.cast_nonneg _))
            hclogW_lg (by positivity) (by positivity)
      _ = ((stepM * (s1 * cW + 6) : ℕ) : ℝ) * Qbase * lg := by push_cast; ring
      _ ≤ (K_qk : ℝ) * Qbase * lg ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hKsub (by positivity))
            hlg_le_sq (by positivity) (by positivity)
      _ ≤ (kQ : ℝ) := hQ_cap
  exact ⟨hqk_len, hqk_work, hqk_cnt, by omega, by omega⟩

private lemma wb_master_w2 (p : CompressionBlockParams)
    {M nG eH B0 R A u np0 N Wmax Hmax kQ K_all K_sym d_cost d_sym : ℕ} {lg : ℝ}
    (hn64 : 64 ≤ M / 2) (hB0_pos : 1 ≤ B0) (hR_mul : R = B0 * 2 ^ eH)
    (hRn : R ≤ M / 2) (hAn : A ≤ M / 2) (hun : u ≤ M / 2)
    (hnp0_eq : np0 = (M / 2 + 3 * nG + 2) * 2 * 2 ^ eH)
    (hCg_X : (nG : ℝ) ≤ ((M / 2 : ℕ) : ℝ) ^ ((1 : ℝ) + p.nu))
    (hN_le_q : N ≤ R * (u / 16) / 4)
    (hW_kQ : Wmax ≤ kQ) (hH_kQ : Hmax ≤ kQ) (hkQ_n : kQ ≤ M / 2)
    (hlg1 : 1 ≤ lg) (hw1_lg : ((diagSchedW M + 1 : ℕ) : ℝ) ≤ 128 * lg)
    (hKa : K_all * 20 ^ 4 * 128 ^ d_cost ≤ K_sym) (hd : d_cost ≤ d_sym)
    (hKlg_kQ : (K_sym : ℝ) * lg ^ d_sym ≤ (kQ : ℝ)) :
    K_all * (np0 + R * A + N + Wmax + Hmax + 1) ^ 4 * (diagSchedW M + 1) ^ d_cost <
      2 ^ (diagSchedW M - 2) := by
  let n := M / 2
  let w := diagSchedW M
  let Sbig := np0 + R * A + N + Wmax + Hmax + 1
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnu_le1 : p.nu ≤ 1 := by
    dsimp only [CompressionBlockParams.nu]
    have hD0 : 1 ≤ p.D0 := p.one_le_D0
    have hdiv : (1 / 200 : ℝ) / 32 / (1024 * p.D0) ≤ 1 :=
      div_le_one_of_le₀ (by linarith only [hD0]) (by positivity)
    linarith only [hdiv]
  have hCg_n2 : nG ≤ n ^ 2 := wb_nat_le_of_real_le <| by
    calc (nG : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) + p.nu) := hCg_X
      _ ≤ (n : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1R (by linarith only [hnu_le1])
      _ = ((n ^ 2 : ℕ) : ℝ) := by norm_cast
  have heH_n : 2 ^ eH ≤ n := by
    have h1 : 2 ^ eH ≤ B0 * 2 ^ eH := Nat.le_mul_of_pos_left _ hB0_pos
    exact (hR_mul ▸ h1).trans hRn
  have hnp0_n3 : np0 ≤ 10 * n ^ 3 := by
    have hn_n2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
    have h1 : (n + 3 * nG + 2) * 2 ≤ 10 * n ^ 2 := by omega
    calc np0 ≤ 10 * n ^ 2 * n := by rw [hnp0_eq]; exact Nat.mul_le_mul h1 heH_n
      _ = 10 * n ^ 3 := by ring
  have hRA_n3 : R * A ≤ n ^ 3 := by
    have h1 : R * A ≤ n * n := Nat.mul_le_mul hRn hAn
    have h2 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
    simpa [pow_succ, sq] using h1.trans h2
  have hN_n3 : N ≤ n ^ 3 := by
    have h1 : N ≤ R * u := hN_le_q.trans
      ((Nat.div_le_self _ 4).trans (Nat.mul_le_mul_left R (Nat.div_le_self u 16)))
    have h2 : R * u ≤ n * n := Nat.mul_le_mul hRn hun
    have h3 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
    simpa [pow_succ, sq] using (h1.trans h2).trans h3
  have hn_n3 : n ≤ n ^ 3 := Nat.le_self_pow (by decide) n
  have hSbig : Sbig ≤ 20 * n ^ 3 := by dsimp only [Sbig]; omega
  have hKw_n : K_all * 20 ^ 4 * (w + 1) ^ d_cost ≤ n := wb_nat_le_of_real_le <| by
    have hwp : ((w + 1 : ℕ) : ℝ) ^ d_cost ≤ (128 : ℝ) ^ d_cost * lg ^ d_cost := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hw1_lg _
    have hKaR : ((K_all * 20 ^ 4 * 128 ^ d_cost : ℕ) : ℝ) ≤ (K_sym : ℝ) := by exact_mod_cast hKa
    calc ((K_all * 20 ^ 4 * (w + 1) ^ d_cost : ℕ) : ℝ)
        = (K_all : ℝ) * (20 : ℝ) ^ 4 * ((w + 1 : ℕ) : ℝ) ^ d_cost := by push_cast; ring
      _ ≤ (K_all : ℝ) * (20 : ℝ) ^ 4 * ((128 : ℝ) ^ d_cost * lg ^ d_cost) :=
          mul_le_mul_of_nonneg_left hwp (by positivity)
      _ = ((K_all * 20 ^ 4 * 128 ^ d_cost : ℕ) : ℝ) * lg ^ d_cost := by push_cast; ring
      _ ≤ (K_sym : ℝ) * lg ^ d_sym :=
          mul_le_mul hKaR (wb_pow_mono_real hlg1 hd) (by positivity) (Nat.cast_nonneg _)
      _ ≤ (kQ : ℝ) := hKlg_kQ
      _ ≤ (n : ℝ) := by exact_mod_cast hkQ_n
  have h13 : K_all * Sbig ^ 4 * (w + 1) ^ d_cost ≤ n ^ 13 := by
    calc K_all * Sbig ^ 4 * (w + 1) ^ d_cost
        ≤ K_all * (20 * n ^ 3) ^ 4 * (w + 1) ^ d_cost :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSbig 4))
      _ = (K_all * 20 ^ 4 * (w + 1) ^ d_cost) * n ^ 12 := by ring
      _ ≤ n * n ^ 12 := Nat.mul_le_mul_right _ hKw_n
      _ = n ^ 13 := by ring
  have hlt63 : n ^ 13 < (n + 2) ^ 63 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 13)
      (Nat.pow_lt_pow_right (by omega) (by decide))
  exact lt_of_le_of_lt h13 (lt_of_lt_of_le hlt63 (wb_pow63_le_two_pow_w2 hn64))

private lemma wb_from_master_nat {np0 RA N Wmax Hmax w d_cost K_const K_heap s1K6 s1KD
    bitK vK K_all : ℕ}
    (hw12 : 12 ≤ w) (hw1_np : w + 1 ≤ np0)
    (hK : K_const ≤ K_all ∧ 300 + K_heap ≤ K_all ∧ s1K6 * 4 ≤ K_all ∧
      s1KD ≤ K_all ∧ bitK ≤ K_all ∧ vK ≤ K_all)
    (hmaster : K_all * (np0 + RA + N + Wmax + Hmax + 1) ^ 4 * (w + 1) ^ d_cost <
      2 ^ (w - 2)) :
    K_const * (np0 + RA + N + Wmax + Hmax + 1) ^ 4 * (w + 1) ^ d_cost < 2 ^ (w - 2) ∧
    vK < 2 ^ w ∧
    300 + N + K_heap * (np0 + RA + N + 1) * (w + 1) ^ d_cost < 2 ^ (w - 1) ∧
    bitK * (Wmax + 1) < 2 ^ (w - 2) ∧
    s1K6 * (2 * Wmax + 1 + 1) ^ 2 * (w + 1) < 2 ^ (w - 1) ∧
    s1KD * (Wmax + 1) ^ 2 * (w + 1) < 2 ^ (w - 1) := by
  let Sbig := np0 + RA + N + Wmax + Hmax + 1
  have hS1 : 1 ≤ Sbig := Nat.succ_pos _
  have hS4_ge : Sbig ≤ Sbig ^ 4 := Nat.le_self_pow (by decide) Sbig
  have hWd_ge1 : 1 ≤ (w + 1) ^ d_cost := Nat.one_le_pow _ _ (Nat.succ_pos w)
  have hw2_w1 : 2 ^ (w - 2) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hw1_w : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hsub : ∀ {K' : ℕ}, K' ≤ K_all → K' * Sbig ^ 4 * (w + 1) ^ d_cost < 2 ^ (w - 2) :=
    fun hK' => lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK')) hmaster
  have hW1_S : Wmax + 1 ≤ Sbig := by dsimp only [Sbig]; omega
  have hw1_S : w + 1 ≤ Sbig := by dsimp only [Sbig]; omega
  have hsq : (Wmax + 1) ^ 2 * (w + 1) ≤ Sbig ^ 4 := by
    calc (Wmax + 1) ^ 2 * (w + 1) ≤ Sbig ^ 2 * Sbig :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hW1_S 2) hw1_S
      _ = Sbig ^ 3 := by ring
      _ ≤ Sbig ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  refine ⟨hsub hK.1, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : vK ≤ vK * Sbig ^ 4 * (w + 1) ^ d_cost :=
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hS1)).trans
        (Nat.le_mul_of_pos_right _ hWd_ge1)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (hsub hK.2.2.2.2.2) (hw2_w1.trans hw1_w))
  · have h1 : 300 + N ≤ 300 * Sbig ^ 4 * (w + 1) ^ d_cost :=
      ((show 300 + N ≤ 300 * Sbig by dsimp only [Sbig]; omega).trans
        (Nat.mul_le_mul_left 300 hS4_ge)).trans (Nat.le_mul_of_pos_right _ hWd_ge1)
    have h2 : K_heap * (np0 + RA + N + 1) * (w + 1) ^ d_cost ≤
        K_heap * Sbig ^ 4 * (w + 1) ^ d_cost :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        ((show np0 + RA + N + 1 ≤ Sbig by dsimp only [Sbig]; omega).trans hS4_ge))
    have hsum : 300 + N + K_heap * (np0 + RA + N + 1) * (w + 1) ^ d_cost ≤
        (300 + K_heap) * Sbig ^ 4 * (w + 1) ^ d_cost := by
      have heq : (300 + K_heap) * Sbig ^ 4 * (w + 1) ^ d_cost =
          300 * Sbig ^ 4 * (w + 1) ^ d_cost + K_heap * Sbig ^ 4 * (w + 1) ^ d_cost := by ring
      rw [heq]; exact Nat.add_le_add h1 h2
    exact lt_of_le_of_lt hsum (lt_of_lt_of_le (hsub hK.2.1) hw2_w1)
  · have h1 : bitK * (Wmax + 1) ≤ bitK * Sbig ^ 4 * (w + 1) ^ d_cost :=
      (Nat.mul_le_mul_left bitK (hW1_S.trans hS4_ge)).trans (Nat.le_mul_of_pos_right _ hWd_ge1)
    exact lt_of_le_of_lt h1 (hsub hK.2.2.2.2.1)
  · have h1 : s1K6 * (2 * Wmax + 1 + 1) ^ 2 * (w + 1) ≤
        (s1K6 * 4) * Sbig ^ 4 * (w + 1) ^ d_cost := by
      calc s1K6 * (2 * Wmax + 1 + 1) ^ 2 * (w + 1)
          = (s1K6 * 4) * ((Wmax + 1) ^ 2 * (w + 1)) := by ring
        _ ≤ (s1K6 * 4) * Sbig ^ 4 := Nat.mul_le_mul_left _ hsq
        _ ≤ (s1K6 * 4) * Sbig ^ 4 * (w + 1) ^ d_cost := Nat.le_mul_of_pos_right _ hWd_ge1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (hsub hK.2.2.1) hw2_w1)
  · have h1 : s1KD * (Wmax + 1) ^ 2 * (w + 1) ≤ s1KD * Sbig ^ 4 * (w + 1) ^ d_cost := by
      calc s1KD * (Wmax + 1) ^ 2 * (w + 1) = s1KD * ((Wmax + 1) ^ 2 * (w + 1)) := by ring
        _ ≤ s1KD * Sbig ^ 4 := Nat.mul_le_mul_left _ hsq
        _ ≤ s1KD * Sbig ^ 4 * (w + 1) ^ d_cost := Nat.le_mul_of_pos_right _ hWd_ge1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (hsub hK.2.2.2.1) hw2_w1)

private lemma wb_bits_fit_of_lt {cd6 sm6 Sm6 cdD smD SmD Wmax B : ℕ}
    (h : (cd6 * 2 * (sm6 + Sm6 + 1) + cdD * (smD + SmD + 1) + 1) * (Wmax + 1) < B) :
    cd6 * (2 * Wmax + 2) * sm6 < B ∧
    cd6 * (2 * Wmax + 2) * Sm6 < B ∧
    cdD * (Wmax + 1) * smD < B ∧
    cdD * (Wmax + 1) * SmD < B := by
  let bitK := cd6 * 2 * (sm6 + Sm6 + 1) + cdD * (smD + SmD + 1) + 1
  have hb : ∀ {c0 : ℕ}, c0 ≤ bitK → c0 * (Wmax + 1) < B := fun hc0 =>
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hc0) h
  have h6a : cd6 * 2 * sm6 ≤ cd6 * 2 * (sm6 + Sm6 + 1) := Nat.mul_le_mul_left _ (by omega)
  have h6b : cd6 * 2 * Sm6 ≤ cd6 * 2 * (sm6 + Sm6 + 1) := Nat.mul_le_mul_left _ (by omega)
  have hDa : cdD * smD ≤ cdD * (smD + SmD + 1) := Nat.mul_le_mul_left _ (by omega)
  have hDb : cdD * SmD ≤ cdD * (smD + SmD + 1) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show cd6 * (2 * Wmax + 2) * sm6 = (cd6 * 2 * sm6) * (Wmax + 1) by ring]
    exact hb (by dsimp only [bitK]; omega)
  · rw [show cd6 * (2 * Wmax + 2) * Sm6 = (cd6 * 2 * Sm6) * (Wmax + 1) by ring]
    exact hb (by dsimp only [bitK]; omega)
  · rw [show cdD * (Wmax + 1) * smD = (cdD * smD) * (Wmax + 1) by ring]
    exact hb (by dsimp only [bitK]; omega)
  · rw [show cdD * (Wmax + 1) * SmD = (cdD * SmD) * (Wmax + 1) by ring]
    exact hb (by dsimp only [bitK]; omega)

private lemma wb_ib_lt {ib6 ibD M : ℕ}
    (hM : 2 * 2 ^ (2 * max ib6 ibD + 4) + 2 ≤ M) :
    2 * ib6 < diagSchedW M - 1 ∧ 2 * ibD < diagSchedW M - 1 := by
  have hn_ge : 2 ^ (2 * max ib6 ibD + 4) < M / 2 + 2 := by omega
  have hc_gt : 2 * max ib6 ibD + 4 < Nat.clog 2 (M / 2 + 2) :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mpr hn_ge
  have hw : diagSchedW M = 64 * Nat.clog 2 (M / 2 + 2) := rfl
  have h1 : ib6 ≤ max ib6 ibD := le_max_left _ _
  have h2 : ibD ≤ max ib6 ibD := le_max_right _ _
  omega

private lemma wb_N_le_of_work {N x cap : ℕ} (h : 48 + 42 * N + x + 6 ≤ cap) : N ≤ cap := by
  omega

private lemma wb_n_le_np0 (n nG eH : ℕ) : n ≤ wiringNumPos0 n nG eH :=
  (show n ≤ (n + 3 * nG + 2) * 2 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos eH))

private lemma wb_Tsum_bounds {C2t T1 T2 T3 : ℝ}
    (hC2t : 1 ≤ C2t) (hT1 : 0 ≤ T1) (hT2 : 1 ≤ T2) (hT3 : 0 ≤ T3) :
    let Tsum := C2t * T1 + T2 + T3
    0 ≤ Tsum ∧ 1 ≤ Tsum ∧ T1 ≤ Tsum ∧ T2 ≤ Tsum ∧ T3 ≤ Tsum ∧ T1 + T2 ≤ Tsum := by
  intro Tsum
  have h1 : T1 ≤ C2t * T1 := le_mul_of_one_le_left hT1 hC2t
  exact ⟨by linarith only [h1, hT1, hT2, hT3], by linarith only [h1, hT1, hT2, hT3],
    by linarith only [h1, hT2, hT3], by linarith only [h1, hT1, hT3],
    by linarith only [h1, hT1, hT2], by linarith only [h1, hT3]⟩

private lemma wb_q_cap {K_qk K_sym d_sym kQ : ℕ} {Qbase lg : ℝ}
    (hKq : K_qk ≤ K_sym) (hd : 2 ≤ d_sym) (hQ : 0 ≤ Qbase) (hlg1 : 1 ≤ lg)
    (hcap : (K_sym : ℝ) * Qbase * lg ^ d_sym ≤ (kQ : ℝ)) :
    (K_qk : ℝ) * Qbase * lg ^ 2 ≤ (kQ : ℝ) := by
  have hKqR : (K_qk : ℝ) ≤ (K_sym : ℝ) := by exact_mod_cast hKq
  calc (K_qk : ℝ) * Qbase * lg ^ 2
      ≤ (K_sym : ℝ) * Qbase * lg ^ d_sym :=
        mul_le_mul (mul_le_mul_of_nonneg_right hKqR hQ)
          (wb_pow_mono_real hlg1 hd) (by positivity) (by positivity)
    _ ≤ (kQ : ℝ) := hcap

/-- Given any `EB0` and any `EB0`-dependent budget constants
`(K_prog, K_cost, K_heap, K_const, d_cost)`, there exist `(K_sym, d_sym, M₀)` such that for all
`M ≥ M₀` and every `B2Circuit (M / 2)` with `C.numGates ≤ ⌊(M / 2) ^ (1 + p.nu)⌋₊`,
`WiringBudgetOK` holds. -/
theorem wiring_schedule_budget (EB0 : ExplicitLaneSymBlockParams)
    (K_prog K_cost K_heap K_const d_cost : ℕ) :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    ∃ K_sym d_sym M₀ : ℕ, ∀ M ≥ M₀,
      ∀ C : ModelTransfer.B2Circuit (M / 2),
        C.numGates ≤ Nat.floor (((M / 2 : ℕ) : ℝ) ^ ((1 : ℝ) + p.nu)) →
        WiringBudgetOK EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C := by
  intro p
  let EB := bridge_normalizeExplicitParams EB0
  let B := EB.toLaneSymBlockParams
  let s1 := EB0.s₀ + 1
  let cW := Nat.clog 2 (canonStepW B) + 1
  let mA := wiringMaxArgs EB0
  let hdrK := wiringHdrConst EB0
  let libW := wiringLibWiresConst EB0
  let Etw := wiringTermWidthConst EB0
  let sbK := wiringStepBitsConst EB0
  let s1K6 := wiringS1EmitConst sixSiteRatSpec EB0.Esix (initLib.length + basicLibLen)
  let s1KD := wiringS1EmitConst (deg4RatSpec EB0.Dg (two_pow_pos_nat EB0.kD) EB0.H_nat) EB0.ED
    (initLib.length + basicLibLen + EB.lib₆.length)
  let bitK := EB0.Esix.C_d * 2 * (EB0.Esix.P.W.sm + EB0.Esix.P.W.Sm + 1) +
    EB0.ED.C_d * (EB0.ED.P.W.sm + EB0.ED.P.W.Sm + 1) + 1
  let K_all := K_const + K_heap + 300 + s1K6 * 4 + s1KD + bitK + vSymTM + 1
  let K_N := 2 * s1 * sbK + (64 + Etw) + 1
  let K_ops := s1 * canonStepO B + 5
  let Kw1 := 54 + 42 * K_N + K_cost * (2 + K_N)
  let Kw2 := 1 + hdrK + 4 * (64 + Etw) + K_ops * (4 + 2 * mA)
  let K_work_raw := Kw1 + Kw2 + 1
  let K_dc := 5 * K_prog + 48 * vSymTM * 9 + 10
  let K_opsPtw := 4 + s1 * canonStepOptw B
  let hC := canonStepH B + 2 * canonStepD B * canonStepW B
  let K_hid := 386 + (s1 + 1) * hC * (s1 * cW + 6)
  let Kq1 := hdrK * 2 + 256 + K_opsPtw * (4 + 2 * mA) * 2
  let Kq2 := 14 + 256 + 2 * K_hid + 2 * libW + 17
  let Kq3 := canonStepM B * (s1 * cW + 6) + 1
  let K_qk := Kq1 + Kq2 + Kq3 + 1000
  let d_sym := d_cost + 4
  let K_sym := max (max K_dc K_qk)
    (max (K_work_raw * 10 * 128 ^ (d_cost + 2))
      (K_all * 20 ^ 4 * 128 ^ d_cost + 1000))
  obtain ⟨_, _, M₀, hM₀⟩ := bridge_schedule_package EB K_sym d_sym
  let M_ib := 2 * 2 ^ (2 * max EB0.Esix.P.W.ib EB0.ED.P.W.ib + 4) + 2
  refine ⟨K_sym, d_sym, max M₀ M_ib, fun M hM C hCg => ?_⟩
  obtain ⟨hs, sc, _, _⟩ := hM₀ M (le_trans (le_max_left _ _) hM)
  have hKq_le := wb_sum4_le Kq1 Kq2 Kq3 1000
  have hKqk_sym : K_qk ≤ K_sym := (le_max_right K_dc K_qk).trans (le_max_left _ _)
  have hKdc_sym : K_dc ≤ K_sym := (le_max_left K_dc K_qk).trans (le_max_left _ _)
  have hKw_sym : K_work_raw * 10 * 128 ^ (d_cost + 2) ≤ K_sym :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hKa_sym : K_all * 20 ^ 4 * 128 ^ d_cost ≤ K_sym :=
    (Nat.le_add_right _ 1000).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hd1 : 1 ≤ d_sym := Nat.le_add_left 1 (d_cost + 3)
  have hd2 : 2 ≤ d_sym := Nat.le_add_left 2 (d_cost + 2)
  have hdc2 : d_cost + 2 ≤ d_sym := Nat.add_le_add_left (by decide : 2 ≤ 4) d_cost
  have hdc0 : d_cost ≤ d_sym := Nat.le_add_right d_cost 4
  have ws := wb_basic_scalars p hs sc (hKq_le.2.2.2.trans hKqk_sym) hd1
  let n := M / 2
  let w := diagSchedW M
  let t := diagSchedT p M
  let eB := diagSchedEBeta M
  let eH := p.b₀ * t
  let B0 := diagSchedB0 M
  let R := diagSchedR p M
  let A := diagSchedA M
  let u := diagSchedU p M
  let kQ := natRoot200 M
  let X : ℝ := (n : ℝ) ^ ((1 : ℝ) + p.nu)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (by decide : 1 ≤ 64) hs.hn64
  have hX_ge1 : (1 : ℝ) ≤ X := hn1R.trans ws.hn_le_X
  have hCg_X : (C.numGates : ℝ) ≤ X :=
    le_trans (by exact_mod_cast hCg) (Nat.floor_le (le_trans zero_le_one hX_ge1))
  have hdc_ra := wb_dc_fit (K_dc := K_dc) rfl hKdc_sym hd1 hX_ge1 ws.hlg1
    ws.hl_lg hCg_X hs.hRA_cap
  let np0 := wiringNumPos0 n C.numGates eH
  let tw := wiringTermWidthCap EB0 t np0 B0
  let N := wiringChoiceLen EB0 t w np0 B0
  let iOps := wiringInitSumOpsCap n C.numGates eB eH A w
  let sOps := wiringSumOpsCap EB0 t np0 iOps
  let T1 : ℝ := X * ((R : ℝ) / (B0 : ℝ))
  let T2 : ℝ := (R : ℝ) * (A : ℝ)
  let T3 : ℝ := (2 : ℝ)⁻¹ ^ t * T1 * ((B0 : ℝ) + 1)
  have hT1_nn : 0 ≤ T1 := mul_nonneg (le_trans zero_le_one hX_ge1)
    (div_nonneg (Nat.cast_nonneg R) (Nat.cast_nonneg B0))
  have hT2_ge1 : (1 : ℝ) ≤ T2 :=
    one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast ws.hR_pos) (by exact_mod_cast ws.hA_pos)
  have hT3_nn : 0 ≤ T3 := mul_nonneg
    (mul_nonneg (pow_nonneg (by norm_num) t) hT1_nn)
    (add_nonneg (Nat.cast_nonneg B0) zero_le_one)
  obtain ⟨hTs_nn, hTs_ge1, hT1_le, hT2_le, hT3_le, hT12_le⟩ :=
    wb_Tsum_bounds (one_le_pow₀ p.hC₂) hT1_nn hT2_ge1 hT3_nn
  have htw_fl : (tw : ℝ) ≤ (2 : ℝ)⁻¹ ^ t * (np0 : ℝ) * (64 * (B0 : ℝ) + (Etw : ℝ)) :=
    Nat.floor_le (mul_nonneg
      (mul_nonneg (pow_nonneg (by norm_num) t) (Nat.cast_nonneg np0))
      (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg B0)) (Nat.cast_nonneg Etw)))
  obtain ⟨hnp0_T1, htw_T3, hN_le⟩ :=
    wb_np0_tw_N hs.hn64 hs.hB0_pos rfl ws.ht_le_w ws.hn_le_X hCg_X rfl rfl
      hT1_le hT3_le hTs_nn rfl htw_fl rfl rfl
  have hcap_raw := wb_work_cap_raw hTs_nn ws.hlg1 ws.hw1_lg hKw_sym hdc2 hs.hwork_cap
  have hKw_le := wb_sum2_le Kw1 Kw2
  have hnp_Ts : (np0 : ℝ) ≤ 10 * (p.C₂ ^ t * T1 + T2 + T3) :=
    hnp0_T1.trans (mul_le_mul_of_nonneg_left hT1_le (by norm_num))
  have hwork_q := wb_work_q hTs_ge1 hnp_Ts hT2_le hN_le hKw_le.1 hcap_raw
  have hwork := hwork_q.trans (wb_ramSeq_ge hs.hAu hs.hu16)
  have hsOps_le : sOps ≤ K_ops * (np0 + R * A) * (w + 1) := by
    have h := wiring_sumOpsCap_le EB0 (n := n) (numGates := C.numGates)
      (eBeta := eB) (eHigh := eH) (A := A) (w := w) (t := t)
      ws.hA_pos ws.ht_le_w ws.heB_le_w
    dsimp only at h
    rw [← ws.hR_eq] at h
    exact h
  have hjb_tot_q := wb_jb_q ws.hl_w hTs_nn hnp0_T1 hT1_le hT3_le hT12_le htw_T3
    hsOps_le hKw_le.2 hcap_raw
  have hjb_tot := wb_pack_tot_lt ws.hR_ge4 ws.hu16_ge4 hjb_tot_q
  let Wmax := wiringMaxWidth EB0 t B0
  let Hmax := wiringMaxHidCap EB0 t eB
  let Omax := wiringMaxOpsPtwCap EB0 t eB
  have hHmax_eq : Hmax = canonStepF B ^ (t * s1) *
      (384 * B0 + eB * B0 + (t * s1 + 1) * hC * Wmax ^ 2 * (Nat.clog 2 (Wmax + 1) + 2)) := by
    change (max (canonStepF B) 1) ^ (t * s1) *
      (384 * B0 + eB * B0 + (t * s1 + 1) * hC * Wmax ^ 2 * (Nat.clog 2 (Wmax + 1) + 2)) = _
    rw [max_eq_left (one_le_canonStepF B)]
  obtain ⟨hB0_W, hWmax2_Q, hWmax_Q, hclogW_lg, hOmax_le, hHmax_le⟩ :=
    wb_qk_OH (B0 := B0) (eB := eB) (C2 := p.C₂) rfl (one_le_canonStepF B)
      (one_le_canonStepW B) (wb_fw_le_c2 B t) rfl p.hC₂ ws.hlg1 ws.ht_lg ws.heB_lg
      (Wmax := Wmax) rfl (wb_clog_Wmax_le EB0 t eB) (Omax := Omax) rfl hHmax_eq
      (K_opsPtw := K_opsPtw) rfl (K_hid := K_hid) rfl
  have hQbase_ge1 : (1 : ℝ) ≤ p.C₂ ^ (2 * t) * ((B0 : ℝ) + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ p.hC₂)
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg B0)))
  have hQ_cap := wb_q_cap hKqk_sym hd2 (le_trans zero_le_one hQbase_ge1) ws.hlg1 hs.hqk_sq_cap
  obtain ⟨hqk_len, hqk_work, hqk_cnt, hWmax_le_kQ, hmaxHid_le_kQ⟩ :=
    wb_qk_finish hQbase_ge1 ws.hlg1 ws.hl_lg ws.hl1_lg hB0_W hWmax2_Q hWmax_Q hclogW_lg
      hOmax_le hHmax_le hKq_le.1 hKq_le.2.1 hKq_le.2.2.1 hQ_cap
  have hmaster := wb_master_w2 p hs.hn64 hs.hB0_pos rfl hs.hRn hs.hAn hs.hun
    (np0 := np0) rfl hCg_X (wb_N_le_of_work hwork_q) hWmax_le_kQ hmaxHid_le_kQ
    ws.hkQ_le_n ws.hlg1 ws.hw1_lg hKa_sym hdc0 ws.hKlg_kQ
  have hw1_np : w + 1 ≤ np0 :=
    (ws.hw1_le_kQ.trans ws.hkQ_le_n).trans (wb_n_le_np0 n C.numGates eH)
  obtain ⟨hconst_w2, hv_w, hheap, hbit_lt, hs1_6_lt, hs1_D_lt⟩ :=
    wb_from_master_nat ws.hw12 hw1_np
      (wb_sum7_le K_const K_heap 300 (s1K6 * 4) s1KD bitK vSymTM) hmaster
  have hbits_fit : WiringBitsFit EB0 Wmax (w - 2) (w - 2) := wb_bits_fit_of_lt hbit_lt
  obtain ⟨hib6, hibD⟩ := wb_ib_lt (le_trans (le_max_right M₀ M_ib) hM)
  have hw1 : 1 ≤ w := le_trans (by decide : 1 ≤ 12) ws.hw12
  have hs1_six := wiring_s1EmitOK_of_bounds sixSiteRatSpec EB0.Esix hw1 hib6 hs1_6_lt
  have hs1_D := wiring_s1EmitOK_of_bounds
    (deg4RatSpec EB0.Dg (two_pow_pos_nat EB0.kD) EB0.H_nat) EB0.ED hw1 hibD hs1_D_lt
  exact ⟨hs, ws.hw12, ws.hL_w, ws.h2L_w, ws.ht_le_w, ws.heB_le_w, ws.hR_ge4, ws.hu16_ge4,
    ws.hRA_half, ws.hRu16_w, ws.hl_w, hv_w, ws.hkQ_le_n, hWmax_le_kQ, hmaxHid_le_kQ,
    hconst_w2, hdc_ra, hwork, hheap, hbits_fit, hs1_six, hs1_D, ws.hjb_u, hjb_tot,
    hqk_len, hqk_work, hqk_cnt⟩

end WiringBudgetProof

end Superlinear.CompressionBridge
