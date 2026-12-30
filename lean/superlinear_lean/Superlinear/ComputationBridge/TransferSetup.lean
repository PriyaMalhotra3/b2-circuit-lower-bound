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
# Verified `MiniVM` setup subroutines for `transferVerifies`

MiniSubSpec-ready `_execOk` theorems (in the `appendSubLib` / frame-body style of
`CheckT3Subroutines`) for the parameter-record and validity pieces of `TransferSpec`:

* `tvParamsCode`: `[J] → [P]`, allocates and fills the `TVParams` record (`TVParamsMemOk`).
* `tvValidCode`, `tvPadOkCode`, `tvParamsValidCode`, `tvMode0PayOkCode`: `[P] → [0/1]`.

Conventions: the input is `x := tvx cfg dataBits` (`x i = dataBits i`), the record is
`tvParams cfg.M` stored at `P` (`TVParamsMemOk cfg mem P (tvParams cfg.M)`).
-/

@[expose] public section

namespace Superlinear.ComputationBridge.TransferSetup

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open Superlinear.ComputationBridge.TransferSpec

section Base

/-- The `transferVerifies` input as seen by the `MiniVM`: `x i = dataBits i`. -/
def tvx (cfg : MiniCfg) (dataBits : ℕ → Bool) : Fin cfg.M → Bool := fun i => dataBits i.1

theorem tvX_tvx (cfg : MiniCfg) (dataBits : ℕ → Bool) (i : ℕ) :
    tvX (tvx cfg dataBits) i = if i < cfg.M then dataBits i else false := by
  unfold tvX tvx
  by_cases h : i < cfg.M <;> simp [h]

theorem readFinBE_tvx (cfg : MiniCfg) (dataBits : ℕ → Bool) (len off : ℕ) :
    readFinBE (tvx cfg dataBits) len off =
      readBigEndian len (fun i => if i < cfg.M then dataBits (0 + i) else false) off := by
  unfold readFinBE tvx
  congr 1
  funext i
  by_cases h : i < cfg.M <;> simp [h]

theorem readFinBE_tvPay (cfg : MiniCfg) (dataBits : ℕ → Bool) (len off : ℕ) :
    readFinBE (tvPay cfg.M (tvx cfg dataBits)) len off =
      readBigEndian len (fun i => if i < cfg.M / 2 then dataBits (1 + i) else false) off := by
  unfold readFinBE tvPay
  congr 1
  funext i
  by_cases h : i < cfg.M / 2
  · have h2 : 1 + i < cfg.M := by have := cfg.hM4; omega
    simp [h, tvX, tvx, h2]
  · simp [h]

/-- Word-width hypotheses shared by all setup subroutines (`targetW`-style). -/
structure TVWidthOk (cfg : MiniCfg) : Prop where
  hPoly : (cfg.M + 2) ^ 20 < 2 ^ cfg.W
  hRoot : 2 ^ 200 * (cfg.M + 1) < 2 ^ cfg.W
  hIrred : 2 * (40 * Nat.clog 2 (cfg.M + 2)) + 3 < cfg.W

/-- Expression loading slot `i` of the parameter record whose pointer is local `iP`. -/
def slotE {K : ℕ} (iP : Fin K) (i : ℕ) : MiniExpr K := .load (.bin .add (.var iP) (.const i))

theorem slotE_memCost {K : ℕ} (iP : Fin K) (i : ℕ) : (slotE iP i).memCost = 14 := rfl

theorem slotE_timeCost {K : ℕ} (iP : Fin K) (i : ℕ) : (slotE iP i).timeCost = 7 := rfl

theorem slotE_eval_safe {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ}
    {env : Fin K → ℕ} {iP : Fin K} {P : ℕ} {p : TVParams} (hP : env iP = P)
    (hm : TVParamsMemOk cfg mem P p) {i : ℕ} (hi : i < tvSlots) :
    (slotE iP i).eval cfg witBits mem env = p.slot i ∧
      (slotE iP i).safe cfg witBits mem env := by
  obtain ⟨hlt, hne, hv⟩ := hm.2 i hi
  have hW := hm.1
  have hiW : P + i < 2 ^ cfg.W := by omega
  refine ⟨?_, ?_⟩
  · simp only [slotE, MiniExpr.eval, miniBinEval, hP]
    exact hv
  · simp only [slotE, MiniExpr.safe, MiniExpr.eval, miniBinEval, hP, MiniBinSafe]
    exact ⟨⟨Or.inl rfl, trivial, by omega, hiW⟩, hlt, hne⟩

theorem tvParams_recBits_pos (M : ℕ) : 1 ≤ (tvParams M).recBits := by
  simp only [tvParams]
  omega

theorem tvValid_J_le {M : ℕ} (h : tvValid M (tvParams M)) : (tvParams M).J ≤ M := by
  have h1 := h.1
  have h2 : (tvParams M).J ≤ (tvParams M).J * (tvParams M).recBits :=
    Nat.le_mul_of_pos_right _ (tvParams_recBits_pos M)
  omega

theorem tvValid_recBits_le {M : ℕ} (h : tvValid M (tvParams M)) : (tvParams M).recBits ≤ M := by
  have h1 := h.1
  have hJ := h.2.2.1
  have h2 : (tvParams M).recBits ≤ (tvParams M).J * (tvParams M).recBits :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Every stage record `j < J` lies inside the input: `recBase j + recBits ≤ M`. -/
theorem tvValid_recEnd_le {M : ℕ} (h : tvValid M (tvParams M)) {j : ℕ}
    (hj : j < (tvParams M).J) : tvRecBase (tvParams M) j + (tvParams M).recBits ≤ M := by
  have h1 := h.1
  have h2 : (j + 1) * (tvParams M).recBits ≤ (tvParams M).J * (tvParams M).recBits :=
    Nat.mul_le_mul_right _ hj
  unfold tvRecBase
  rw [Nat.succ_mul] at h2
  omega

end Base

section TVValid

/-! ### `tvValid (P)`: `[P] → [tvValid M (tvParams M) ? 1 : 0]` -/

theorem tvValid_band01 (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0 : ℕ) &&& (if q then 1 else 0 : ℕ)) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem tvValid_ite_congr {c d : Prop} [Decidable c] [Decidable d] (h : c ↔ d) :
    (if c then 1 else 0 : ℕ) = if d then 1 else 0 := by
  by_cases hc : c
  · rw [if_pos hc, if_pos (h.1 hc)]
  · rw [if_neg hc, if_neg (fun hd => hc (h.2 hd))]

/-- Overflow-free form of `tvValid` for `tvParams` (`recBits ≥ 1`, `a = (b + 1) * m`). -/
theorem tvValid_tvParams_iff (M : ℕ) : tvValid M (tvParams M) ↔
    ((tvParams M).n < M ∧
      (tvParams M).J - (M - 1 - (tvParams M).n) / (tvParams M).recBits < 1 ∧
      0 < (tvParams M).m ∧ 0 < (tvParams M).J ∧ 0 < (tvParams M).b ∧ 0 < (tvParams M).n) := by
  have hr := tvParams_recBits_pos M
  have ha : (tvParams M).a = ((tvParams M).b + 1) * (tvParams M).m := rfl
  have hdiv : (tvParams M).J ≤ (M - 1 - (tvParams M).n) / (tvParams M).recBits ↔
      (tvParams M).J * (tvParams M).recBits ≤ M - 1 - (tvParams M).n :=
    Nat.le_div_iff_mul_le (by omega)
  unfold tvValid
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, _⟩
    have := hdiv.2 (by omega)
    exact ⟨by omega, by omega, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have := hdiv.1 (by omega)
    exact ⟨by omega, h3, h4, h5, h6, ha⟩

/-- `[n < M] ∧ [J - (M - 1 - n) / recBits < 1] ∧ [0 < m] ∧ [0 < J] ∧ [0 < b] ∧ [0 < n]`. -/
def tvValidE : MiniExpr 1 :=
  .bin .band (.bin .lt (slotE 0 0) .dataLen)
    (.bin .band (.bin .lt (.bin .sub (slotE 0 9)
        (.bin .div (.bin .sub (.bin .sub .dataLen (.const 1)) (slotE 0 0)) (slotE 0 23)))
        (.const 1))
      (.bin .band (.bin .lt (.const 0) (slotE 0 3))
        (.bin .band (.bin .lt (.const 0) (slotE 0 9))
          (.bin .band (.bin .lt (.const 0) (slotE 0 7)) (.bin .lt (.const 0) (slotE 0 0))))))

theorem tvValidE_memCost : tvValidE.memCost = 158 := rfl

theorem tvValidE_timeCost : tvValidE.timeCost = 79 := rfl

theorem tvValidE_eval_safe {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ}
    {env : Fin 1 → ℕ} {P : ℕ} (hP : env 0 = P) (hm : TVParamsMemOk cfg mem P (tvParams cfg.M)) :
    tvValidE.eval cfg witBits mem env = (if tvValid cfg.M (tvParams cfg.M) then 1 else 0) ∧
      tvValidE.safe cfg witBits mem env := by
  obtain ⟨e0, s0⟩ := slotE_eval_safe (witBits := witBits) hP hm (i := 0) (by decide)
  obtain ⟨e3, s3⟩ := slotE_eval_safe (witBits := witBits) hP hm (i := 3) (by decide)
  obtain ⟨e7, s7⟩ := slotE_eval_safe (witBits := witBits) hP hm (i := 7) (by decide)
  obtain ⟨e9, s9⟩ := slotE_eval_safe (witBits := witBits) hP hm (i := 9) (by decide)
  obtain ⟨e23, s23⟩ := slotE_eval_safe (witBits := witBits) hP hm (i := 23) (by decide)
  have e0' : (slotE (0 : Fin 1) 0).eval cfg witBits mem env = (tvParams cfg.M).n := e0
  have e3' : (slotE (0 : Fin 1) 3).eval cfg witBits mem env = (tvParams cfg.M).m := e3
  have e7' : (slotE (0 : Fin 1) 7).eval cfg witBits mem env = (tvParams cfg.M).b := e7
  have e9' : (slotE (0 : Fin 1) 9).eval cfg witBits mem env = (tvParams cfg.M).J := e9
  have e23' : (slotE (0 : Fin 1) 23).eval cfg witBits mem env = (tvParams cfg.M).recBits := e23
  have hr : (tvParams cfg.M).recBits ≠ 0 := by have := tvParams_recBits_pos cfg.M; omega
  have hc1 : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide : 1 < 2 ^ 5) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  refine ⟨?_, ?_⟩
  · simp only [tvValidE, MiniExpr.eval, miniBinEval, e0', e3', e7', e9', e23', hr, if_false,
      tvValid_band01]
    exact tvValid_ite_congr (tvValid_tvParams_iff cfg.M).symm
  · simp [tvValidE, MiniExpr.safe, MiniBinSafe, isMiniBinOp, s0, s3, s7, s9, s23, hc1]

/-- Locals (`K = 1`): `0: P`. Returns `tvValidE`. -/
def tvValidCode : List MiniInstr :=
  seqMini (allocFrameProg 1 1) (seqMini (tvValidE.compile 0) freeFrameProg)

/-- Memory bound of `tvValidCode`: `1 + 4 + 14 * 1 + (tvValidE.memCost + 12)`. -/
def tvValidMem : ℕ := 189

/-- Time bound of `tvValidCode`: `2 + 6 * 1 + (tvValidE.timeCost + 2)`. -/
def tvValidTime : ℕ := 89

/-- `tvValid_execOk` in the raw `miniExecBlockOk_frameSubBody` shape. -/
theorem tvValid_execOk_frame {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib tvValidCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ P, args = [P] ∧ TVParamsMemOk cfg s.mem P (tvParams cfg.M)) ∧
          s.mem.length + (1 + 4 + 14 * 1 + (tvValidE.memCost + 12)) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (1 + 4 + 14 * 1 + (tvValidE.memCost + 12)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ P, args = [P] ∧ res = [if tvValid cfg.M (tvParams cfg.M) then 1 else 0]))
        (fun _ => 2 + 6 * 1 + (tvValidE.timeCost + 2)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun mem args =>
    ∃ P, args = [P] ∧ TVParamsMemOk cfg mem P (tvParams cfg.M)
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ P, args = [P] ∧ res = [if tvValid cfg.M (tvParams cfg.M) then 1 else 0]
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 1) (K := 1)
    (fun _ => tvValidE.memCost + 12) (fun _ => tvValidE.timeCost + 2)
    (PreMem := PreMem) (PostMem := PostMem)
    (by decide)
    (fun _ _ ⟨_, h, _⟩ => by rw [h]; rfl)
    (fun _ _ _ hfr ⟨P, h, hm⟩ => ⟨P, h, tvParamsMemOk_frameFalse hfr hm⟩)
    (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  obtain ⟨P, hargs, hPm⟩ := hpre
  subst hargs
  exact miniStateOk_mono (fun _ h => h)
    (fun _ ⟨res, h1, h2, h3, h4⟩ => ⟨res, h1, h2, by omega, h4⟩) le_rfl
    (miniStateOk_returnExpr (lib := lib) (e := tvValidE)
      (P := fun s => FrameInv cfg Mut dataBits witBits fp 1 s0
          (fun j : Fin 1 => ([P] : List ℕ).getD j.1 0) vs cs 0 s ∧
        TVParamsMemOk cfg s.mem P (tvParams cfg.M) ∧
        s.mem.length + (tvValidE.memCost + 12) ≤ cfg.maxMem)
      (envOf := fun _ => fun j : Fin 1 => ([P] : List ℕ).getD j.1 0)
      (args := [P]) (PostMem := PostMem) hMutB
      (fun _ ⟨hf, hm, hmm⟩ => ⟨hf, (tvValidE_eval_safe rfl hm).2, by omega⟩)
      (fun _ _ ⟨_, hm, _⟩ _ _ => ⟨P, rfl, by rw [(tvValidE_eval_safe rfl hm).1]⟩))
    hext hc hrel hlen hpc ⟨hfi, hPm, hmm⟩ hcont

theorem tvValid_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib tvValidCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ P, args = [P] ∧ TVParamsMemOk cfg s.mem P (tvParams cfg.M)) ∧
          s.mem.length + tvValidMem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvValidMem ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ P, args = [P] ∧ res = [if tvValid cfg.M (tvParams cfg.M) then 1 else 0]))
        (fun _ => tvValidTime) := by
  intro Mut args vs r cs
  refine miniExecBlockOk_mono ?_ ?_ ?_ (tvValid_execOk_frame Mut args vs r cs)
  · rintro s ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [tvValidE_memCost]; unfold tvValidMem at h3; omega
  · rintro s s' _ ⟨res, h1, h2, h3, h4, h5⟩
    exact ⟨res, h1, h2, by rw [tvValidE_memCost] at h3; unfold tvValidMem; omega, h4, h5⟩
  · intro _ _
    rw [tvValidE_timeCost]; unfold tvValidTime; omega

end TVValid

section TVPadOk

/-! ### `tvPadOk (P)`: `[P] → [tvPadOk M x (tvParams M) ? 1 : 0]` -/

theorem tvPad_one_lt (cfg : MiniCfg) : 1 < 2 ^ cfg.W :=
  lt_of_lt_of_le (by decide : 1 < 2 ^ 5) (Nat.pow_le_pow_right (by decide) cfg.hW5)

/-- Locals of `tvPadOkCode` (`K = 4`): `0: P`, `1: bound`, `2: idx`, `3: acc`. -/
def tvPadEnv (P bd idx acc : ℕ) : Fin 4 → ℕ := fun j =>
  match j.1 with
  | 0 => P
  | 1 => bd
  | 2 => idx
  | _ => acc

theorem tvPadEnv_init (P : ℕ) :
    (fun j : Fin 4 => ([P] : List ℕ).getD j.1 0) = tvPadEnv P 0 0 0 := by
  funext j; fin_cases j <;> rfl

theorem tvPadEnv_upd1 (P bd idx acc v : ℕ) :
    Function.update (tvPadEnv P bd idx acc) (1 : Fin 4) v = tvPadEnv P v idx acc := by
  funext j; fin_cases j <;> rfl

theorem tvPadEnv_upd2 (P bd idx acc v : ℕ) :
    Function.update (tvPadEnv P bd idx acc) (2 : Fin 4) v = tvPadEnv P bd v acc := by
  funext j; fin_cases j <;> rfl

theorem tvPadEnv_upd3 (P bd idx acc v : ℕ) :
    Function.update (tvPadEnv P bd idx acc) (3 : Fin 4) v = tvPadEnv P bd idx v := by
  funext j; fin_cases j <;> rfl

/-- The padding start `1 + n + J * recBits` of `tvPadOk`. -/
def tvPadBound (M : ℕ) : ℕ := 1 + (tvParams M).n + (tvParams M).J * (tvParams M).recBits

/-- Per-index test of `tvPadOk`. -/
def tvPadF (M : ℕ) (x : Fin M → Bool) (p : TVParams) (idx : ℕ) : Bool :=
  if 1 + p.n + p.J * p.recBits ≤ idx then !tvX x idx else true

/-- Loop accumulator of `tvPadOkCode` after `idx` iterations. -/
def tvPadAcc (cfg : MiniCfg) (dataBits : ℕ → Bool) (idx : ℕ) : ℕ :=
  if (List.range idx).all (tvPadF cfg.M (tvx cfg dataBits) (tvParams cfg.M)) then 1 else 0

theorem tvPadAcc_zero (cfg : MiniCfg) (dataBits : ℕ → Bool) : tvPadAcc cfg dataBits 0 = 1 := by
  simp [tvPadAcc]

theorem tvPadAcc_M (cfg : MiniCfg) (dataBits : ℕ → Bool) :
    tvPadAcc cfg dataBits cfg.M =
      if tvPadOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0 := rfl

theorem tvPad_accStep (b d : Bool) (bd idx : ℕ) :
    ((if b then 1 else 0 : ℕ) &&& ((if idx < bd then 1 else 0 : ℕ) |||
      (if (if d then 1 else 0 : ℕ) = 0 then 1 else 0 : ℕ))) =
      if (b && (if bd ≤ idx then !d else true)) then 1 else 0 := by
  rcases Nat.lt_or_ge idx bd with h | h
  · have h' : ¬ bd ≤ idx := by omega
    cases b <;> cases d <;> simp [h, h']
  · have h' : ¬ idx < bd := by omega
    cases b <;> cases d <;> simp [h, h']

theorem tvPadAcc_succ (cfg : MiniCfg) (dataBits : ℕ → Bool) {idx : ℕ} (hidx : idx < cfg.M) :
    (tvPadAcc cfg dataBits idx &&& ((if idx < tvPadBound cfg.M then 1 else 0 : ℕ) |||
      (if (if dataBits idx then 1 else 0 : ℕ) = 0 then 1 else 0 : ℕ))) =
      tvPadAcc cfg dataBits (idx + 1) := by
  have hd : tvX (tvx cfg dataBits) idx = dataBits idx := by rw [tvX_tvx, if_pos hidx]
  unfold tvPadAcc
  rw [tvPad_accStep, List.range_succ, List.all_append]
  rcases Nat.lt_or_ge idx (tvPadBound cfg.M) with hb | hb
  · have hb' : ¬ tvPadBound cfg.M ≤ idx := by omega
    unfold tvPadBound at hb'
    simp [tvPadF, tvPadBound, hb']
  · unfold tvPadBound at hb
    simp [tvPadF, tvPadBound, hd, hb]

/-- `1 + n + J * recBits` (no overflow under `tvValid`). -/
def tvPadBoundE : MiniExpr 4 :=
  .bin .add (.bin .add (.const 1) (slotE 0 0)) (.bin .mul (slotE 0 9) (slotE 0 23))

/-- `idx < M`. -/
def tvPadCondE : MiniExpr 4 := .bin .lt (.var 2) .dataLen

/-- `acc &&& ([idx < bound] ||| [x idx = 0])`. -/
def tvPadAccE : MiniExpr 4 :=
  .bin .band (.var 3)
    (.bin .bor (.bin .lt (.var 2) (.var 1)) (.bin .eq (.load (.var 2)) (.const 0)))

/-- `idx + 1`. -/
def tvPadStepE : MiniExpr 4 := .bin .add (.var 2) (.const 1)

theorem tvPadBoundE_memCost : tvPadBoundE.memCost = 50 := rfl

theorem tvPadCondE_memCost : tvPadCondE.memCost = 12 := rfl

theorem tvPadAccE_memCost : tvPadAccE.memCost = 44 := rfl

theorem tvPadStepE_memCost : tvPadStepE.memCost = 12 := rfl

theorem tvPadBoundE_eval_safe {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ}
    {P bd idx acc : ℕ} (hm : TVParamsMemOk cfg mem P (tvParams cfg.M))
    (hv : tvValid cfg.M (tvParams cfg.M)) :
    tvPadBoundE.eval cfg witBits mem (tvPadEnv P bd idx acc) = tvPadBound cfg.M ∧
      tvPadBoundE.safe cfg witBits mem (tvPadEnv P bd idx acc) := by
  have hP : tvPadEnv P bd idx acc 0 = P := rfl
  obtain ⟨e0, s0⟩ := slotE_eval_safe (witBits := witBits) hP hm (i := 0) (by decide)
  obtain ⟨e9, s9⟩ := slotE_eval_safe (witBits := witBits) hP hm (i := 9) (by decide)
  obtain ⟨e23, s23⟩ := slotE_eval_safe (witBits := witBits) hP hm (i := 23) (by decide)
  have e0' : (slotE (0 : Fin 4) 0).eval cfg witBits mem (tvPadEnv P bd idx acc) =
      (tvParams cfg.M).n := e0
  have e9' : (slotE (0 : Fin 4) 9).eval cfg witBits mem (tvPadEnv P bd idx acc) =
      (tvParams cfg.M).J := e9
  have e23' : (slotE (0 : Fin 4) 23).eval cfg witBits mem (tvPadEnv P bd idx acc) =
      (tvParams cfg.M).recBits := e23
  have hb := hv.1
  have hMW := cfg.hMW
  refine ⟨?_, ?_⟩
  · simp only [tvPadBoundE, tvPadBound, MiniExpr.eval, miniBinEval, e0', e9', e23']
  · dsimp only [tvPadBoundE, MiniExpr.safe]
    refine ⟨isMiniBinOp_add, ⟨isMiniBinOp_add, tvPad_one_lt cfg, s0, ?_⟩,
      ⟨isMiniBinOp_mul, s9, s23, ?_⟩, ?_⟩
    · change 1 + (slotE (0 : Fin 4) 0).eval cfg witBits mem (tvPadEnv P bd idx acc) < 2 ^ cfg.W
      rw [e0']; omega
    · change (slotE (0 : Fin 4) 9).eval cfg witBits mem (tvPadEnv P bd idx acc) *
        (slotE (0 : Fin 4) 23).eval cfg witBits mem (tvPadEnv P bd idx acc) < 2 ^ cfg.W
      rw [e9', e23']; omega
    · change 1 + (slotE (0 : Fin 4) 0).eval cfg witBits mem (tvPadEnv P bd idx acc) +
        (slotE (0 : Fin 4) 9).eval cfg witBits mem (tvPadEnv P bd idx acc) *
        (slotE (0 : Fin 4) 23).eval cfg witBits mem (tvPadEnv P bd idx acc) < 2 ^ cfg.W
      rw [e0', e9', e23']; omega

theorem tvPadCondE_safe {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ}
    {env : Fin 4 → ℕ} : tvPadCondE.safe cfg witBits mem env := by
  dsimp only [tvPadCondE, MiniExpr.safe]
  exact ⟨isMiniBinOp_lt, trivial, trivial, trivial⟩

theorem tvPadCondE_eval {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ}
    {P bd idx acc : ℕ} :
    tvPadCondE.eval cfg witBits mem (tvPadEnv P bd idx acc) = if idx < cfg.M then 1 else 0 :=
  rfl

theorem tvPadAccE_eval_safe {cfg : MiniCfg} {dataBits witBits : ℕ → Bool} {mem : List ℕ}
    {P bd idx acc : ℕ} (hidx : idx < cfg.M) (hlen : idx < mem.length)
    (hbit : mem[idx]? = some (if dataBits idx then 1 else 0)) :
    tvPadAccE.eval cfg witBits mem (tvPadEnv P bd idx acc) =
        (acc &&& ((if idx < bd then 1 else 0 : ℕ) |||
          (if (if dataBits idx then 1 else 0 : ℕ) = 0 then 1 else 0 : ℕ))) ∧
      tvPadAccE.safe cfg witBits mem (tvPadEnv P bd idx acc) := by
  have hget : mem.getD idx 0 = if dataBits idx then 1 else 0 := by simp [List.getD, hbit]
  refine ⟨?_, ?_⟩
  · change (acc &&& ((if idx < bd then 1 else 0 : ℕ) |||
      (if mem.getD idx 0 = 0 then 1 else 0 : ℕ))) = _
    rw [hget]
  · dsimp only [tvPadAccE, MiniExpr.safe]
    exact ⟨isMiniBinOp_band, trivial, ⟨isMiniBinOp_bor, ⟨isMiniBinOp_lt, trivial, trivial, trivial⟩,
      ⟨isMiniBinOp_eq, ⟨trivial, hlen, Nat.ne_of_lt hidx⟩, Nat.two_pow_pos _, trivial⟩, trivial⟩,
      trivial⟩

theorem tvPadStepE_eval {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ}
    {P bd idx acc : ℕ} : tvPadStepE.eval cfg witBits mem (tvPadEnv P bd idx acc) = idx + 1 :=
  rfl

theorem tvPadStepE_safe {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ}
    {P bd idx acc : ℕ} (hidx : idx < cfg.M) :
    tvPadStepE.safe cfg witBits mem (tvPadEnv P bd idx acc) := by
  have := cfg.hMW
  dsimp only [tvPadStepE, MiniExpr.safe]
  exact ⟨isMiniBinOp_add, trivial, tvPad_one_lt cfg, show idx + 1 < 2 ^ cfg.W by omega⟩

/-- Loop body of `tvPadOkCode`. -/
def tvPadLoopBody : List MiniInstr :=
  seqMini (seqMini (tvPadAccE.compile 0) (setLocalProg 0 3))
    (seqMini (tvPadStepE.compile 0) (setLocalProg 0 2))

/-- Body of `tvPadOkCode` after the frame allocation. -/
def tvPadOkBody : List MiniInstr :=
  seqMini (seqMini (tvPadBoundE.compile 0) (setLocalProg 0 1))
    (seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 4).compile 0) (setLocalProg 0 3))
      (seqMini (whileMini (tvPadCondE.compile 0) tvPadLoopBody)
        (seqMini ((MiniExpr.var 3 : MiniExpr 4).compile 0) freeFrameProg)))

/-- `bound := 1 + n + J * recBits; acc := 1; for idx < M: acc &&&= [idx < bound ∨ ¬ x idx]`. -/
def tvPadOkCode : List MiniInstr := seqMini (allocFrameProg 1 4) tvPadOkBody

/-- Body memory bound of `tvPadOkCode`. -/
def tvPadOkBodyMem (M : ℕ) : ℕ := 88 * (M + 1) + 40

/-- Body time bound of `tvPadOkCode`. -/
def tvPadOkBodyTime (M : ℕ) : ℕ := 46 * (M + 1) + 42

/-- Memory bound of `tvPadOkCode`: `4 + 4 + 14 * 1 + tvPadOkBodyMem M`. -/
def tvPadOkMem (M : ℕ) : ℕ := 88 * (M + 1) + 62

/-- Time bound of `tvPadOkCode`: `2 + 6 * 1 + tvPadOkBodyTime M`. -/
def tvPadOkTime (M : ℕ) : ℕ := 46 * (M + 1) + 50

theorem tvPadOk_loopBody {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ} {P idx : ℕ}
    (hmm0 : s0.mem.length + tvPadOkBodyMem cfg.M ≤ cfg.maxMem) :
    MiniStateOk lib tvPadLoopBody cfg dataBits witBits
      (fun s => idx < cfg.M ∧ FrameInv cfg Mut dataBits witBits fp 4 s0
        (tvPadEnv P (tvPadBound cfg.M) idx (tvPadAcc cfg dataBits idx)) vs cs
        (72 + 88 * idx + 12) s)
      (fun s => idx + 1 ≤ cfg.M ∧ FrameInv cfg Mut dataBits witBits fp 4 s0
        (tvPadEnv P (tvPadBound cfg.M) (idx + 1) (tvPadAcc cfg dataBits (idx + 1))) vs cs
        (72 + 88 * (idx + 1)) s)
      38 := by
  have hmm1 : s0.mem.length + (88 * (cfg.M + 1) + 40) ≤ cfg.maxMem := hmm0
  have hAcc : MiniStateOk lib (seqMini (tvPadAccE.compile 0) (setLocalProg 0 3))
      cfg dataBits witBits
      (fun s => idx < cfg.M ∧ FrameInv cfg Mut dataBits witBits fp 4 s0
        (tvPadEnv P (tvPadBound cfg.M) idx (tvPadAcc cfg dataBits idx)) vs cs
        (72 + 88 * idx + 12) s)
      (fun s => idx < cfg.M ∧ FrameInv cfg Mut dataBits witBits fp 4 s0
        (tvPadEnv P (tvPadBound cfg.M) idx (tvPadAcc cfg dataBits (idx + 1))) vs cs
        (72 + 88 * idx + 66) s) 27 :=
    miniStateOk_setVar (i := (3 : Fin 4)) (e := tvPadAccE)
      (envOf := fun _ => tvPadEnv P (tvPadBound cfg.M) idx (tvPadAcc cfg dataBits idx))
      (fun s ⟨hidx, hf⟩ => by
        have hlen : idx < s.mem.length := by
          have := hf.1.1.hLen; have := MiniCfg.minAddr_ge cfg; omega
        refine ⟨hf, (tvPadAccE_eval_safe hidx hlen (hf.1.1.hData idx hidx)).2, ?_⟩
        have := hf.2.2; rw [tvPadAccE_memCost]; omega)
      (fun s s' ⟨hidx, hf⟩ hfi _ => by
        have hlen : idx < s.mem.length := by
          have := hf.1.1.hLen; have := MiniCfg.minAddr_ge cfg; omega
        rw [(tvPadAccE_eval_safe hidx hlen (hf.1.1.hData idx hidx)).1,
          tvPadAcc_succ cfg dataBits hidx, tvPadEnv_upd3] at hfi
        refine ⟨hidx, hfi.1, hfi.2.1, ?_⟩
        have := hfi.2.2; rw [tvPadAccE_memCost] at this; omega)
    |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hStep : MiniStateOk lib (seqMini (tvPadStepE.compile 0) (setLocalProg 0 2))
      cfg dataBits witBits
      (fun s => idx < cfg.M ∧ FrameInv cfg Mut dataBits witBits fp 4 s0
        (tvPadEnv P (tvPadBound cfg.M) idx (tvPadAcc cfg dataBits (idx + 1))) vs cs
        (72 + 88 * idx + 66) s)
      (fun s => idx + 1 ≤ cfg.M ∧ FrameInv cfg Mut dataBits witBits fp 4 s0
        (tvPadEnv P (tvPadBound cfg.M) (idx + 1) (tvPadAcc cfg dataBits (idx + 1))) vs cs
        (72 + 88 * (idx + 1)) s) 11 :=
    miniStateOk_setVar (i := (2 : Fin 4)) (e := tvPadStepE)
      (envOf := fun _ => tvPadEnv P (tvPadBound cfg.M) idx (tvPadAcc cfg dataBits (idx + 1)))
      (fun s ⟨hidx, hf⟩ => by
        refine ⟨hf, tvPadStepE_safe hidx, ?_⟩
        have := hf.2.2; rw [tvPadStepE_memCost]; omega)
      (fun s s' ⟨hidx, hf⟩ hfi _ => by
        rw [tvPadStepE_eval, tvPadEnv_upd2] at hfi
        refine ⟨hidx, hfi.1, hfi.2.1, ?_⟩
        have := hfi.2.2; rw [tvPadStepE_memCost] at this; omega)
    |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  intro code hext
  exact miniStateOk_mono (c' := 38) (fun _ h => h) (fun _ h => h) (by decide)
    (miniStateOk_seq hAcc hStep) hext

theorem tvPadOk_loop {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ} {P : ℕ}
    (hmm0 : s0.mem.length + tvPadOkBodyMem cfg.M ≤ cfg.maxMem) :
    MiniStateOk lib (whileMini (tvPadCondE.compile 0) tvPadLoopBody) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 4 s0
        (tvPadEnv P (tvPadBound cfg.M) 0 (tvPadAcc cfg dataBits 0)) vs cs 72 s)
      (fun s => FrameInv cfg Mut dataBits witBits fp 4 s0
        (tvPadEnv P (tvPadBound cfg.M) cfg.M (tvPadAcc cfg dataBits cfg.M)) vs cs
        (72 + 88 * cfg.M + 12) s)
      ((cfg.M + 1) * 46) := by
  have hmm1 : s0.mem.length + (88 * (cfg.M + 1) + 40) ≤ cfg.maxMem := hmm0
  let Inv : MiniState → Prop := fun s => ∃ idx, idx ≤ cfg.M ∧
    FrameInv cfg Mut dataBits witBits fp 4 s0
      (tvPadEnv P (tvPadBound cfg.M) idx (tvPadAcc cfg dataBits idx)) vs cs (72 + 88 * idx) s
  let BodyPre : MiniState → Prop := fun s => ∃ idx, idx < cfg.M ∧
    FrameInv cfg Mut dataBits witBits fp 4 s0
      (tvPadEnv P (tvPadBound cfg.M) idx (tvPadAcc cfg dataBits idx)) vs cs
      (72 + 88 * idx + 12) s
  let LoopPost : MiniState → Prop := fun s => FrameInv cfg Mut dataBits witBits fp 4 s0
    (tvPadEnv P (tvPadBound cfg.M) cfg.M (tvPadAcc cfg dataBits cfg.M)) vs cs
    (72 + 88 * cfg.M + 12) s
  let Var : MiniState → ℕ := fun s => cfg.M - readEnv fp 4 s (2 : Fin 4)
  have hBody : MiniExecBlockOk lib tvPadLoopBody cfg dataBits witBits BodyPre
      (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => 38) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨idx0, hidx0, hf0⟩ hcont'
    have hvar0 : Var ms' = cfg.M - idx0 := by
      dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf0.1]; rfl
    exact (tvPadOk_loopBody (idx := idx0) hmm0) he' hc' hrel' hlen' hpc' ⟨hidx0, hf0⟩
      fun s2 hpc2 ⟨hidx2, hf2⟩ => hcont' s2 hpc2 ⟨⟨idx0 + 1, hidx2, hf2⟩, by
        have hvar2 : Var s2 = cfg.M - (idx0 + 1) := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf2.1]; rfl
        omega⟩
  have hWhile : MiniExecBlockOk lib (whileMini (tvPadCondE.compile 0) tvPadLoopBody)
      cfg dataBits witBits Inv (fun _ s' => LoopPost s')
      (fun s => (Var s + 1) * (tvPadCondE.timeCost + 38 + 2)) :=
    miniStateOk_whileExpr Inv BodyPre LoopPost Var (readEnv fp 4) tvPadCondE 38 vs cs
      (fun s ⟨idx, hidx, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        refine ⟨hf.1, tvPadCondE_safe, ?_⟩
        have := hf.2.2; rw [tvPadCondE_memCost]; omega)
      hBody
      (fun s s1 ⟨idx, hidx, hf⟩ hfr hml hf1 hcz => by
        rw [miniFrameOk_readEnv_eq hf.1, tvPadCondE_eval] at hcz
        rw [miniFrameOk_readEnv_eq hf.1] at hf1
        have hnlt : ¬ idx < cfg.M := fun h => by
          rw [if_pos h] at hcz; exact one_ne_zero hcz
        have hieq : idx = cfg.M := by omega
        subst hieq
        refine ⟨hf1, memFrame_false_to_frameMut hf.2.1 hfr, ?_⟩
        have := hf.2.2; rw [tvPadCondE_memCost] at hml; omega)
      (fun s s1 ⟨idx, hidx, hf⟩ hfr hml hf1 hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1, tvPadCondE_eval] at hcnz
        rw [miniFrameOk_readEnv_eq hf.1] at hf1
        have hlt : idx < cfg.M := by
          by_contra hge; rw [if_neg hge] at hcnz; exact hcnz rfl
        have hvar1 : Var s1 = cfg.M - idx := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1]; rfl
        have hvars : Var s = cfg.M - idx := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        refine ⟨⟨idx, hlt, hf1, memFrame_false_to_frameMut hf.2.1 hfr, ?_⟩, by omega⟩
        have := hf.2.2; rw [tvPadCondE_memCost] at hml; omega)
      (fun _ s' _ ⟨idx, hidx, hf⟩ => by
        refine ⟨hf.1.1.hLen, ?_⟩
        have := hf.2.2; omega)
      (fun s p ⟨idx, hidx, hf⟩ => ⟨idx, hidx, frameInv_with_pc p hf⟩)
      (fun _ _ => rfl)
      (fun s p ⟨idx, hidx, hf⟩ => ⟨idx, hidx, frameInv_with_pc p hf⟩)
      (fun s p hf => frameInv_with_pc p hf)
      (fun s ⟨idx, hidx, hf⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; change 0 < cfg.M - idx; omega)
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  have hvar : Var ms = cfg.M := by
    dsimp only [Var]; rw [miniFrameOk_readEnv_eq hp.1]; rfl
  have htc : tvPadCondE.timeCost = 6 := rfl
  have hp0 : Inv ms := ⟨0, Nat.zero_le _, by rw [Nat.mul_zero, Nat.add_zero]; exact hp⟩
  refine miniHaltsWith_mono ?_ (hWhile hext hc hrel hlen hpc hp0 hcont)
  change (Var ms + 1) * (tvPadCondE.timeCost + 38 + 2) + remFuel ≤ (cfg.M + 1) * 46 + remFuel
  rw [hvar, htc]

theorem tvPadOk_body {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ} {P : ℕ}
    (hMutB : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp)
    (hv : tvValid cfg.M (tvParams cfg.M)) :
    MiniStateOk lib tvPadOkBody cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 4 s0 (tvPadEnv P 0 0 0) vs cs 0 s ∧
        TVParamsMemOk cfg s.mem P (tvParams cfg.M) ∧
        s.mem.length + tvPadOkBodyMem cfg.M ≤ cfg.maxMem)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 4) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + tvPadOkBodyMem cfg.M ∧
        (∃ P', [P] = [P'] ∧
          res = [if tvPadOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0]))
      (tvPadOkBodyTime cfg.M) := by
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hf, hm, hmm⟩ hcont
  have hmm0 : s0.mem.length + tvPadOkBodyMem cfg.M ≤ cfg.maxMem := by
    have := hf.2.1.1; omega
  have hmm1 : s0.mem.length + (88 * (cfg.M + 1) + 40) ≤ cfg.maxMem := hmm0
  have hS1 : MiniStateOk lib (seqMini (tvPadBoundE.compile 0) (setLocalProg 0 1))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 4 s0 (tvPadEnv P 0 0 0) vs cs 0 s ∧
        TVParamsMemOk cfg s.mem P (tvParams cfg.M))
      (fun s => FrameInv cfg Mut dataBits witBits fp 4 s0
        (tvPadEnv P (tvPadBound cfg.M) 0 0) vs cs 60 s) 30 :=
    miniStateOk_setVar (i := (1 : Fin 4)) (e := tvPadBoundE)
      (envOf := fun _ => tvPadEnv P 0 0 0)
      (fun s ⟨hf, hm⟩ => by
        refine ⟨hf, (tvPadBoundE_eval_safe hm hv).2, ?_⟩
        have := hf.2.2; rw [tvPadBoundE_memCost]; omega)
      (fun s s' ⟨_, hm⟩ hfi _ => by
        rw [(tvPadBoundE_eval_safe hm hv).1, tvPadEnv_upd1] at hfi
        refine ⟨hfi.1, hfi.2.1, ?_⟩
        have := hfi.2.2; rw [tvPadBoundE_memCost] at this; omega)
    |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hS2 : MiniStateOk lib
      (seqMini ((MiniExpr.const 1 : MiniExpr 4).compile 0) (setLocalProg 0 3))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 4 s0
        (tvPadEnv P (tvPadBound cfg.M) 0 0) vs cs 60 s)
      (fun s => FrameInv cfg Mut dataBits witBits fp 4 s0
        (tvPadEnv P (tvPadBound cfg.M) 0 (tvPadAcc cfg dataBits 0)) vs cs 72 s) 6 :=
    miniStateOk_setVar (i := (3 : Fin 4)) (e := (.const 1 : MiniExpr 4))
      (envOf := fun _ => tvPadEnv P (tvPadBound cfg.M) 0 0)
      (fun s hf => ⟨hf, tvPad_one_lt cfg, by
        have := hf.2.2; have : (MiniExpr.const 1 : MiniExpr 4).memCost = 2 := rfl; omega⟩)
      (fun s s' _ hfi _ => by
        rw [tvPadEnv_upd3] at hfi
        rw [tvPadAcc_zero]
        refine ⟨hfi.1, hfi.2.1, ?_⟩
        have := hfi.2.2; have : (MiniExpr.const 1 : MiniExpr 4).memCost = 2 := rfl; omega)
    |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 3 : MiniExpr 4).compile 0) freeFrameProg)
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 4 s0
        (tvPadEnv P (tvPadBound cfg.M) cfg.M (tvPadAcc cfg dataBits cfg.M)) vs cs
        (72 + 88 * cfg.M + 12) s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 4) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + tvPadOkBodyMem cfg.M ∧
        (∃ P', [P] = [P'] ∧
          res = [if tvPadOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0])) 6 :=
    miniStateOk_returnExpr (e := (.var 3 : MiniExpr 4))
      (envOf := fun _ => tvPadEnv P (tvPadBound cfg.M) cfg.M (tvPadAcc cfg dataBits cfg.M))
      (args := [P])
      (PostMem := fun _ args _ res => ∃ P', args = [P'] ∧
        res = [if tvPadOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0])
      hMutB
      (fun s hf => ⟨hf, trivial, by
        have := hf.2.2; have : (MiniExpr.var 3 : MiniExpr 4).memCost = 8 := rfl; omega⟩)
      (fun _ _ _ _ _ => ⟨P, rfl, congrArg (fun v => [v]) (tvPadAcc_M cfg dataBits)⟩)
    |> miniStateOk_mono (fun _ h => h)
      (fun _ ⟨res, h1, h2, h3, h4⟩ => ⟨res, h1, h2, by
        have : (MiniExpr.var 3 : MiniExpr 4).memCost = 8 := rfl
        unfold tvPadOkBodyMem; omega, h4⟩) (by decide)
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by unfold tvPadOkBodyTime; omega)
    (miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq (tvPadOk_loop hmm0) hRet)))
    hext hc hrel hlen hpc ⟨hf, hm⟩ hcont

/-- `tvPadOk_execOk` in the raw `miniExecBlockOk_frameSubBody` shape. -/
theorem tvPadOk_execOk_frame {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib tvPadOkCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ P, args = [P] ∧ TVParamsMemOk cfg s.mem P (tvParams cfg.M) ∧
            tvValid cfg.M (tvParams cfg.M)) ∧
          s.mem.length + (4 + 4 + 14 * 1 + tvPadOkBodyMem cfg.M) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (4 + 4 + 14 * 1 + tvPadOkBodyMem cfg.M) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ P, args = [P] ∧
            res = [if tvPadOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0]))
        (fun _ => 2 + 6 * 1 + tvPadOkBodyTime cfg.M) := by
  let PreMem : List ℕ → List ℕ → Prop := fun mem args =>
    ∃ P, args = [P] ∧ TVParamsMemOk cfg mem P (tvParams cfg.M) ∧ tvValid cfg.M (tvParams cfg.M)
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ P, args = [P] ∧
      res = [if tvPadOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0]
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 1) (K := 4)
    (fun _ => tvPadOkBodyMem cfg.M) (fun _ => tvPadOkBodyTime cfg.M)
    (PreMem := PreMem) (PostMem := PostMem)
    (by decide)
    (fun _ _ ⟨_, h, _⟩ => by rw [h]; rfl)
    (fun _ _ _ hfr ⟨P, h, hm, hv⟩ => ⟨P, h, tvParamsMemOk_frameFalse hfr hm, hv⟩)
    (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  obtain ⟨P, hargs, hPm, hv⟩ := hpre
  subst hargs
  rw [tvPadEnv_init] at hfi
  exact tvPadOk_body hMutB hv hext hc hrel hlen hpc ⟨hfi, hPm, hmm⟩ hcont

theorem tvPadOk_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib tvPadOkCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ P, args = [P] ∧ TVParamsMemOk cfg s.mem P (tvParams cfg.M) ∧
            tvValid cfg.M (tvParams cfg.M)) ∧
          s.mem.length + tvPadOkMem cfg.M + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvPadOkMem cfg.M ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ P, args = [P] ∧
            res = [if tvPadOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0]))
        (fun _ => tvPadOkTime cfg.M) := by
  intro Mut args vs r cs
  refine miniExecBlockOk_mono ?_ ?_ ?_ (tvPadOk_execOk_frame Mut args vs r cs)
  · rintro s ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    unfold tvPadOkMem at h3; unfold tvPadOkBodyMem; omega
  · rintro s s' _ ⟨res, h1, h2, h3, h4, h5⟩
    exact ⟨res, h1, h2, by unfold tvPadOkBodyMem at h3; unfold tvPadOkMem; omega, h4, h5⟩
  · intro _ _
    unfold tvPadOkTime tvPadOkBodyTime; omega

end TVPadOk

/-! ## `tvParamsCode : [J] → [P]` -/

section TVParamsCode

/- Keep the definitional unfolding of `tvParams` fields structural (no symbolic evaluation of
`t5Schedule` / `natRoot200` / `Nat.clog` / `findIrredF2`). -/
attribute [local irreducible] t5Schedule natRoot200 Nat.clog findIrredF2

/-! ### Arithmetic bounds on `tvParams` -/

theorem tvB_clog_le (x : ℕ) : Nat.clog 2 x ≤ x :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le

theorem tvB_pow_clog_le {x : ℕ} (hx : 1 ≤ x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  rcases Nat.lt_or_ge 1 x with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by decide) h
    have h2 : 0 < Nat.clog 2 x := Nat.clog_pos (by decide) h
    obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 x = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h2).symm⟩
    rw [hc] at h1 ⊢
    simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel] at h1
    rw [pow_succ]
    omega
  · have hx1 : x = 1 := by omega
    subst hx1
    simp

theorem tvB_six_pow {N : ℕ} (hN : 6 ≤ N) (d : ℕ) : 6 * N ^ d ≤ N ^ (d + 1) := by
  rw [pow_succ]
  calc 6 * N ^ d = N ^ d * 6 := by ring
    _ ≤ N ^ d * N := Nat.mul_le_mul_left _ hN

theorem tvB_lin {M : ℕ} (hM : 4 ≤ M) :
    (tvParams M).n ≤ M + 2 ∧ (tvParams M).k ≤ M + 2 ∧ (tvParams M).L ≤ M + 2 ∧
    1 ≤ (tvParams M).L ∧ (tvParams M).lQ ≤ M + 2 ∧ (tvParams M).m ≤ 40 * (M + 2) ∧
    (tvParams M).cfgBits ≤ 8 * (M + 2) ∧ (tvParams M).lHalf ≤ 26 * (M + 2) ∧
    (tvParams M).b ≤ 52 * (M + 2) ∧ (tvParams M).wT ≤ 32 * (M + 2) ∧
    (tvParams M).wH ≤ 81 * (M + 2) ∧ (tvParams M).rPrefLen ≤ 113 * (M + 2) := by
  have hk : (tvParams M).k ≤ M := natRoot200_le M
  have hL : (tvParams M).L ≤ M + 2 := tvB_clog_le (M + 2)
  have hL1 : 0 < (tvParams M).L := Nat.clog_pos (b := 2) (n := M + 2) (by decide) (by omega)
  have hlQ : (tvParams M).lQ ≤ (tvParams M).k + 2 := tvB_clog_le ((tvParams M).k + 2)
  have hm : (tvParams M).m = 40 * (tvParams M).L := rfl
  have hcfg : (tvParams M).cfgBits =
      1 + 4 * (tvParams M).lQ + 2 * ((tvParams M).k + 1) + ((tvParams M).k + 1) := rfl
  have hlH : (tvParams M).lHalf = 2 * (tvParams M).k + 3 * (tvParams M).cfgBits := rfl
  have hb : (tvParams M).b = 2 * (tvParams M).lHalf := rfl
  have hwT : (tvParams M).wT = 32 * (tvParams M).L := rfl
  have hwH : (tvParams M).wH = 2 * (tvParams M).m + 1 := rfl
  have hrp : (tvParams M).rPrefLen = (tvParams M).wT + (tvParams M).wH := rfl
  have hn : (tvParams M).n = M / 2 := rfl
  omega

theorem tvB_a {M : ℕ} (hM : 4 ≤ M) : (tvParams M).a ≤ 2120 * (M + 2) ^ 2 := by
  obtain ⟨-, -, -, -, -, hm, -, -, hb, -⟩ := tvB_lin hM
  have h : (tvParams M).a = ((tvParams M).b + 1) * (tvParams M).m := rfl
  rw [h]
  calc ((tvParams M).b + 1) * (tvParams M).m ≤ (53 * (M + 2)) * (40 * (M + 2)) :=
        Nat.mul_le_mul (by omega) hm
    _ = 2120 * (M + 2) ^ 2 := by ring

theorem tvB_tbl {M : ℕ} (hM : 4 ≤ M) : (tvParams M).tblEntries ≤ 226 * (M + 2) ^ 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hwT, hwH, -⟩ := tvB_lin hM
  have h : (tvParams M).tblEntries =
      ((tvParams M).D + 1) * ((tvParams M).wT + (tvParams M).wH) := rfl
  have hD : (tvParams M).D = (M + 2) ^ 2 := rfl
  have h1 : 1 ≤ (M + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  rw [h, hD]
  calc ((M + 2) ^ 2 + 1) * ((tvParams M).wT + (tvParams M).wH) ≤
        (2 * (M + 2) ^ 2) * (113 * (M + 2)) := Nat.mul_le_mul (by omega) (by omega)
    _ = 226 * (M + 2) ^ 3 := by ring

theorem tvB_Q (M : ℕ) :
    (tvParams M).Q ≤ 2 * ((tvParams M).a + 2) + 2 * ((tvParams M).tblEntries + 2) := by
  have hQ : (tvParams M).Q = 2 ^ (tvParams M).logQ := rfl
  have hlog : (tvParams M).logQ = max (Nat.clog 2 ((tvParams M).a + 2))
      ((Nat.clog 2 ((tvParams M).tblEntries + 2) + 30) / 31) := rfl
  have hA := tvB_pow_clog_le (x := (tvParams M).a + 2) (by omega)
  have hC := tvB_pow_clog_le (x := (tvParams M).tblEntries + 2) (by omega)
  have hC1 : 0 < Nat.clog 2 ((tvParams M).tblEntries + 2) := Nat.clog_pos (by decide) (by omega)
  have hBC : (Nat.clog 2 ((tvParams M).tblEntries + 2) + 30) / 31 ≤
      Nat.clog 2 ((tvParams M).tblEntries + 2) := by omega
  have hB := Nat.pow_le_pow_right (by decide : 0 < 2) hBC
  rw [hQ, hlog]
  rcases le_total (Nat.clog 2 ((tvParams M).a + 2))
      ((Nat.clog 2 ((tvParams M).tblEntries + 2) + 30) / 31) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem tvB_mono {M : ℕ} (hM : 4 ≤ M) (J : ℕ) :
    M + 2 ≤ (M + 2) ^ 2 ∧ 6 * (M + 2) ≤ (M + 2) ^ 2 ∧ 6 * (M + 2) ^ 2 ≤ (M + 2) ^ 3 ∧
    6 * (M + 2) ^ 3 ≤ (M + 2) ^ 4 ∧ 6 * (M + 2) ^ 4 ≤ (M + 2) ^ 5 ∧
    (M + 2) ^ 5 ≤ (J + 2) * (M + 2) ^ 5 ∧
    (J + 2) * (M + 2) ^ 2 ≤ (J + 2) * (M + 2) ^ 5 ∧
    (J + 2) * (M + 2) ^ 4 ≤ (J + 2) * (M + 2) ^ 5 ∧
    (M + 2) ^ 2 ≤ (J + 2) * (M + 2) ^ 2 ∧
    J + 3 ≤ (J + 2) * (M + 2) ^ 2 := by
  have hN : 6 ≤ M + 2 := by omega
  have h1 : 6 * (M + 2) ≤ (M + 2) ^ 2 := by simpa using tvB_six_pow hN 1
  have h2 : 6 * (M + 2) ^ 2 ≤ (M + 2) ^ 3 := tvB_six_pow hN 2
  have h3 : 6 * (M + 2) ^ 3 ≤ (M + 2) ^ 4 := tvB_six_pow hN 3
  have h4 : 6 * (M + 2) ^ 4 ≤ (M + 2) ^ 5 := tvB_six_pow hN 4
  have hp1 : M + 2 ≤ (M + 2) ^ 2 := by omega
  have hp2 : (M + 2) ^ 2 ≤ (M + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hp4 : (M + 2) ^ 4 ≤ (M + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hJ1 : 0 < J + 2 := by omega
  have hq : 36 ≤ (M + 2) ^ 2 := by omega
  refine ⟨hp1, h1, h2, h3, h4, Nat.le_mul_of_pos_left _ hJ1, Nat.mul_le_mul_left _ hp2,
    Nat.mul_le_mul_left _ hp4, Nat.le_mul_of_pos_left _ hJ1, ?_⟩
  calc J + 3 ≤ (J + 2) * 36 := by omega
    _ ≤ (J + 2) * (M + 2) ^ 2 := Nat.mul_le_mul_left _ hq

theorem tvB_Qb {M : ℕ} (hM : 4 ≤ M) : (tvParams M).Q ≤ 1300 * (M + 2) ^ 3 := by
  have ha := tvB_a hM
  have htbl := tvB_tbl hM
  have hQ0 := tvB_Q M
  obtain ⟨-, h1, h2, -⟩ := tvB_mono hM 0
  omega

theorem tvB_aQ {M : ℕ} (hM : 4 ≤ M) :
    (tvParams M).a * (tvParams M).Q ≤ 2756000 * (M + 2) ^ 5 :=
  calc (tvParams M).a * (tvParams M).Q ≤ (2120 * (M + 2) ^ 2) * (1300 * (M + 2) ^ 3) :=
        Nat.mul_le_mul (tvB_a hM) (tvB_Qb hM)
    _ = 2756000 * (M + 2) ^ 5 := by ring

theorem tvB_T {M : ℕ} (hM : 4 ≤ M) :
    (tvParams M).T ≤ 2121 * (((tvParams M).J + 2) * (M + 2) ^ 2) := by
  have ha := tvB_a hM
  obtain ⟨-, -, -, -, -, -, -, -, hq2, hJ3⟩ := tvB_mono hM (tvParams M).J
  have hT0 : (tvParams M).T = (tvParams M).a + Nat.clog 2 ((tvParams M).J + 1) + 2 := rfl
  have hcJ := tvB_clog_le ((tvParams M).J + 1)
  omega

theorem tvB_trial {M : ℕ} (hM : 4 ≤ M) : (tvParams M).trialBits ≤ 4240 * (M + 2) ^ 2 := by
  obtain ⟨-, -, -, -, -, hm, -, -, hb, -⟩ := tvB_lin hM
  have htr0 : (tvParams M).trialBits = (2 * (tvParams M).b + 2) * (tvParams M).m := rfl
  rw [htr0]
  calc (2 * (tvParams M).b + 2) * (tvParams M).m ≤ (106 * (M + 2)) * (40 * (M + 2)) :=
        Nat.mul_le_mul (by omega) hm
    _ = 4240 * (M + 2) ^ 2 := by ring

theorem tvB_Ttrial {M : ℕ} (hM : 4 ≤ M) :
    (tvParams M).T * (tvParams M).trialBits ≤
      8993040 * (((tvParams M).J + 2) * (M + 2) ^ 4) :=
  calc (tvParams M).T * (tvParams M).trialBits ≤
        (2121 * (((tvParams M).J + 2) * (M + 2) ^ 2)) * (4240 * (M + 2) ^ 2) :=
        Nat.mul_le_mul (tvB_T hM) (tvB_trial hM)
    _ = 8993040 * (((tvParams M).J + 2) * (M + 2) ^ 4) := by ring

theorem tvB_M4 (M : ℕ) : 128 * M * M * M * M ≤ 128 * (M + 2) ^ 4 := by
  have : M ^ 4 ≤ (M + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 128 * M * M * M * M = 128 * M ^ 4 := by ring
    _ ≤ 128 * (M + 2) ^ 4 := Nat.mul_le_mul_left _ this

theorem tvB_lt {M W J x : ℕ} (hM : 4 ≤ M) (hZ : (J + 2) * (M + 2) ^ 16 < 2 ^ W)
    (hx : x ≤ 2 ^ 27 * ((J + 2) * (M + 2) ^ 5)) : x < 2 ^ W := by
  have h11 : 2 ^ 28 ≤ (M + 2) ^ 11 := by
    calc 2 ^ 28 ≤ 6 ^ 11 := by norm_num
      _ ≤ (M + 2) ^ 11 := Nat.pow_le_pow_left (by omega) 11
  have h16 : (M + 2) ^ 16 = (M + 2) ^ 5 * (M + 2) ^ 11 := by ring
  have hU : 2 ^ 28 * ((J + 2) * (M + 2) ^ 5) ≤ (J + 2) * (M + 2) ^ 16 := by
    rw [h16]
    calc 2 ^ 28 * ((J + 2) * (M + 2) ^ 5) = ((J + 2) * (M + 2) ^ 5) * 2 ^ 28 := by ring
      _ ≤ ((J + 2) * (M + 2) ^ 5) * (M + 2) ^ 11 := Nat.mul_le_mul_left _ h11
      _ = (J + 2) * ((M + 2) ^ 5 * (M + 2) ^ 11) := by ring
  omega

theorem tvB_logQ {M W : ℕ} (hM : 4 ≤ M)
    (hZ : ((tvParams M).J + 2) * (M + 2) ^ 16 < 2 ^ W) : 2 * (tvParams M).logQ + 3 < W := by
  have hQ := tvB_Qb hM
  have hQd : (tvParams M).Q = 2 ^ (tvParams M).logQ := rfl
  have hsq : 2 ^ (2 * (tvParams M).logQ + 3) = 8 * ((tvParams M).Q * (tvParams M).Q) := by
    rw [pow_add, pow_mul', ← hQd]; ring
  have hN : 6 ≤ M + 2 := by omega
  have h10 : 2 ^ 24 ≤ (M + 2) ^ 10 := by
    calc 2 ^ 24 ≤ 6 ^ 10 := by norm_num
      _ ≤ (M + 2) ^ 10 := Nat.pow_le_pow_left hN 10
  have hQQ : (tvParams M).Q * (tvParams M).Q ≤ (1300 * (M + 2) ^ 3) * (1300 * (M + 2) ^ 3) :=
    Nat.mul_le_mul hQ hQ
  have hbig : 8 * ((1300 * (M + 2) ^ 3) * (1300 * (M + 2) ^ 3)) ≤ (M + 2) ^ 16 := by
    calc 8 * ((1300 * (M + 2) ^ 3) * (1300 * (M + 2) ^ 3)) = 13520000 * (M + 2) ^ 6 := by ring
      _ ≤ 2 ^ 24 * (M + 2) ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ (M + 2) ^ 10 * (M + 2) ^ 6 := Nat.mul_le_mul_right _ h10
      _ = (M + 2) ^ 16 := by ring
  have hJ : (M + 2) ^ 16 ≤ ((tvParams M).J + 2) * (M + 2) ^ 16 :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hlt : 2 ^ (2 * (tvParams M).logQ + 3) < 2 ^ W := by omega
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp hlt

/-! ### Frame layout and generic steps of `tvParamsCode` -/

/-- Locals of `tvParamsCode` (`K = 3`): `0: J`, `1: P` (record pointer), `2: t` (call result). -/
def tvPEnv (J ptr t : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => J
  | ⟨1, _⟩ => ptr
  | ⟨2, _⟩ => t

@[simp] theorem tvPEnv_zero (J ptr t : ℕ) : tvPEnv J ptr t 0 = J := rfl
@[simp] theorem tvPEnv_one (J ptr t : ℕ) : tvPEnv J ptr t 1 = ptr := rfl
@[simp] theorem tvPEnv_two (J ptr t : ℕ) : tvPEnv J ptr t 2 = t := rfl

theorem tvPEnv_upd1 (J ptr t v : ℕ) :
    Function.update (tvPEnv J ptr t) (1 : Fin 3) v = tvPEnv J v t := by
  funext j; fin_cases j <;> rfl

theorem tvPEnv_upd2 (J ptr t v : ℕ) :
    Function.update (tvPEnv J ptr t) (2 : Fin 3) v = tvPEnv J ptr v := by
  funext j; fin_cases j <;> rfl

/-- Address of slot `i` of the record (pointer in local `1`). -/
def tvPAddr (i : ℕ) : MiniExpr 3 := .bin .add (.var 1) (.const i)

/-- Load slot `j` of the record. -/
def tvPLd (j : ℕ) : MiniExpr 3 := .load (tvPAddr j)

/-- Slots `0 .. i - 1` of the record at `ptr` already hold `tvParams cfg.M`. -/
def TVPRec (cfg : MiniCfg) (mem : List ℕ) (ptr i : ℕ) : Prop :=
  ptr + 28 < 2 ^ cfg.W ∧ ∀ j, j < i →
    ptr + j < mem.length ∧ ptr + j ≠ cfg.M ∧ mem.getD (ptr + j) 0 = (tvParams cfg.M).slot j

theorem tvPLd_ok {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ} {J ptr t i : ℕ}
    (h : TVPRec cfg mem ptr i) {j : ℕ} (hj : j < i) (hj28 : j ≤ 28) :
    (tvPLd j).eval cfg witBits mem (tvPEnv J ptr t) = (tvParams cfg.M).slot j ∧
      (tvPLd j).safe cfg witBits mem (tvPEnv J ptr t) := by
  obtain ⟨hlt, hne, hv⟩ := h.2 j hj
  have hW := h.1
  refine ⟨?_, ?_⟩
  · simp only [tvPLd, tvPAddr, MiniExpr.eval, miniBinEval, tvPEnv_one]
    exact hv
  · simp only [tvPLd, tvPAddr, MiniExpr.safe, MiniExpr.eval, miniBinEval, MiniBinSafe,
      tvPEnv_one]
    exact ⟨⟨isMiniBinOp_add, trivial, by omega, by omega⟩, hlt, hne⟩

/-- Invariant of `tvParamsCode` after the record allocation (fixed `ptr`). -/
def TVPInvT (cfg : MiniCfg) (Mut : ℕ → Prop) (dataBits witBits : ℕ → Bool) (fp : ℕ)
    (s0 : MiniState) (vs cs : List ℕ) (J B ptr i Δ tv : ℕ) (s : MiniState) : Prop :=
  s0.mem.length ≤ ptr ∧ fp + 3 ≤ ptr ∧
  FrameInv cfg (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + 28)) dataBits witBits fp 3 s0
    (tvPEnv J ptr tv) vs cs Δ s ∧
  TVPRec cfg s.mem ptr i ∧ s0.mem.length + B ≤ cfg.maxMem

theorem miniStateOk_tvExists {α : Type} {lib blk : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {P : α → MiniState → Prop} {Q : MiniState → Prop} {c : ℕ}
    (h : ∀ x, MiniStateOk lib blk cfg dataBits witBits (P x) Q c) :
    MiniStateOk lib blk cfg dataBits witBits (fun s => ∃ x, P x s) Q c := by
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨x, hx⟩ hcont
  exact h x hext hc hrel hlen hpc hx hcont

/-- Store block for slot `i`. -/
def tvPStoreBlk (i : ℕ) (e : MiniExpr 3) : List MiniInstr :=
  seqMini ((tvPAddr i).compile 0) (seqMini (e.compile 1) [⟨.store, 0⟩])

/-- Call block `t := sub(argE)`. -/
def tvPCallBlk (entry : ℕ) (argE : MiniExpr 3) : List MiniInstr :=
  seqMini (compileArgs 0 [argE]) (seqMini [⟨.call, entry⟩] (setLocalProg 0 2))

/-- Record allocation block `P := alloc 28`. -/
def tvPAllocBlk : List MiniInstr :=
  seqMini ((MiniExpr.const 28 : MiniExpr 3).compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 1))

/-- Return block `return P`. -/
def tvPRetBlk : List MiniInstr :=
  seqMini ((MiniExpr.var 1 : MiniExpr 3).compile 0) freeFrameProg

theorem tvP_frame_facts {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ} {J B ptr i Δ tv : ℕ} {s : MiniState}
    (h : TVPInvT cfg Mut dataBits witBits fp s0 vs cs J B ptr i Δ tv s) :
    cfg.M + 2 ≤ fp ∧ ptr + 28 ≤ s.mem.length ∧ s.mem.length ≤ s0.mem.length + Δ := by
  obtain ⟨_, _, hfi, _, _⟩ := h
  have hmin := hfi.1.2.1
  have hge := cfg.minAddr_ge
  have hb := hfi.1.1.hMutBound (ptr + 27) (Or.inl (Or.inr ⟨by omega, by omega⟩))
  exact ⟨by omega, by omega, hfi.2.2⟩

theorem tvP_store_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {J B ptr tv i Δ Δ' : ℕ} (e : MiniExpr 3)
    (hi : i < 28) (hΔ : Δ + 12 + e.memCost ≤ Δ') (hB : Δ' + 12 ≤ B)
    (hE : ∀ mem, TVPRec cfg mem ptr i →
      e.safe cfg witBits mem (tvPEnv J ptr tv) ∧
      e.eval cfg witBits mem (tvPEnv J ptr tv) = (tvParams cfg.M).slot i) :
    MiniStateOk lib (tvPStoreBlk i e) cfg dataBits witBits
      (TVPInvT cfg Mut dataBits witBits fp s0 vs cs J B ptr i Δ tv)
      (TVPInvT cfg Mut dataBits witBits fp s0 vs cs J B ptr (i + 1) Δ' tv)
      (6 + e.timeCost + 1) := by
  have hAm : (tvPAddr i).memCost = 12 := rfl
  have hAt : (tvPAddr i).timeCost = 6 := rfl
  unfold tvPStoreBlk
  rw [← hAt]
  intro code hext
  refine (FieldSubroutines.miniStateOk_store (lib := lib) (cfg := cfg)
    (Mut := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + 28)) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 3) (s0 := s0)
    (vs := vs) (cs := cs) (addrE := tvPAddr i) (valE := e)
    (P := TVPInvT cfg Mut dataBits witBits fp s0 vs cs J B ptr i Δ tv)
    (Q := TVPInvT cfg Mut dataBits witBits fp s0 vs cs J B ptr (i + 1) Δ' tv)
    (envOf := readEnv fp 3) (Δ := Δ) ?_ ?_) hext
  · intro s hs
    obtain ⟨hs0, hfp, hfi, hrec, hbud⟩ := hs
    obtain ⟨hMfp, hplen, hslen⟩ := tvP_frame_facts ⟨hs0, hfp, hfi, hrec, hbud⟩
    have henv : readEnv fp 3 s = tvPEnv J ptr tv := miniFrameOk_readEnv_eq hfi.1
    rw [henv]
    obtain ⟨hes, -⟩ := hE s.mem hrec
    have hW := hrec.1
    refine ⟨hfi, ?_, hes, by omega, ?_⟩
    · simp only [tvPAddr, MiniExpr.safe, MiniExpr.eval, MiniBinSafe, tvPEnv_one]
      exact ⟨isMiniBinOp_add, trivial, by omega, by omega⟩
    · simp only [tvPAddr, MiniExpr.eval, miniBinEval, tvPEnv_one]
      exact ⟨Or.inr ⟨by omega, by omega⟩, by omega, by omega, by omega⟩
  · intro s s' hs
    dsimp only
    intro hfi' hlen' hpres hval
    obtain ⟨hs0, hfp, hfi, hrec, hbud⟩ := hs
    obtain ⟨hMfp, hplen, hslen⟩ := tvP_frame_facts ⟨hs0, hfp, hfi, hrec, hbud⟩
    have henv : readEnv fp 3 s = tvPEnv J ptr tv := miniFrameOk_readEnv_eq hfi.1
    rw [henv] at hfi' hval hpres
    obtain ⟨-, hev⟩ := hE s.mem hrec
    rw [hev] at hval
    have haddr : (tvPAddr i).eval cfg witBits s.mem (tvPEnv J ptr tv) = ptr + i := by
      simp only [tvPAddr, MiniExpr.eval, miniBinEval, tvPEnv_one]
    rw [haddr] at hpres hval
    refine ⟨hs0, hfp, ⟨hfi'.1, hfi'.2.1, by have := hfi'.2.2; omega⟩, ⟨hrec.1, ?_⟩, hbud⟩
    intro j hj
    rcases Nat.lt_or_ge j i with hji | hji
    · obtain ⟨hlt, hne, hv⟩ := hrec.2 j hji
      have hget := hpres (ptr + j) hlt (by omega) hne
      refine ⟨getElem?_some_lt (hget.trans (List.getElem?_eq_getElem hlt)), hne, ?_⟩
      rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD]
      exact hv
    · have hji' : j = i := by omega
      subst hji'
      exact ⟨getElem?_some_lt hval, by omega, getElem?_some_getD hval⟩

theorem tvP_call_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {J B ptr tv i Δ Δ' : ℕ} {sub : List MiniInstr} {entry : ℕ}
    (f : ℕ → ℕ) (cond : ℕ → Prop) (mex tim : List ℕ → ℕ)
    (hSub : MiniSubSpec sub lib entry cfg dataBits witBits
      (fun _ args => ∃ x, args = [x] ∧ cond x) (fun _ args _ res => ∃ x, args = [x] ∧ res = [f x])
      mex tim)
    (argE : MiniExpr 3) (v maxE maxT : ℕ)
    (hArg : ∀ mem, TVPRec cfg mem ptr i →
      argE.safe cfg witBits mem (tvPEnv J ptr tv) ∧ argE.eval cfg witBits mem (tvPEnv J ptr tv) = v)
    (hcond : cond v) (hmex : mex [v] ≤ maxE) (htim : tim [v] ≤ maxT)
    (hΔ : Δ + argE.memCost + maxE + 12 ≤ Δ') (hB : Δ + argE.memCost + maxE + 20 ≤ B) :
    MiniStateOk lib (tvPCallBlk entry argE) cfg dataBits witBits
      (TVPInvT cfg Mut dataBits witBits fp s0 vs cs J B ptr i Δ tv)
      (TVPInvT cfg Mut dataBits witBits fp s0 vs cs J B ptr i Δ' (f v))
      (argE.timeCost + maxT + 7) := by
  have hAm : argsMemCost [argE] = argE.memCost := by simp [argsMemCost]
  have hAt : argsTimeCost [argE] = argE.timeCost := by simp [argsTimeCost]
  unfold tvPCallBlk
  rw [← hAt]
  intro code hext
  refine (miniStateOk_callSet (lib := lib) (cfg := cfg)
    (Mut := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + 28)) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 3) (s0 := s0) (vs := vs) (cs := cs)
    (i := 2) (argEs := [argE]) (envOf := readEnv fp 3) (maxExtra := maxE) (maxTime := maxT)
    (P := TVPInvT cfg Mut dataBits witBits fp s0 vs cs J B ptr i Δ tv)
    (Q := TVPInvT cfg Mut dataBits witBits fp s0 vs cs J B ptr i Δ' (f v))
    (Δ := Δ) hSub
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, hres⟩ => by rw [hres]; rfl) ?_ ?_) hext
  · intro s hs
    dsimp only
    obtain ⟨hs0, hfp, hfi, hrec, hbud⟩ := hs
    obtain ⟨hMfp, hplen, hslen⟩ := tvP_frame_facts ⟨hs0, hfp, hfi, hrec, hbud⟩
    have henv : readEnv fp 3 s = tvPEnv J ptr tv := miniFrameOk_readEnv_eq hfi.1
    rw [henv]
    obtain ⟨hsa, hev⟩ := hArg s.mem hrec
    have hargs : evalArgs cfg witBits s.mem (tvPEnv J ptr tv) [argE] = [v] := by
      simp [evalArgs, hev]
    rw [hargs, hAm]
    exact ⟨hfi, ⟨hsa, trivial⟩, ⟨v, rfl, hcond⟩, hmex, htim, by omega⟩
  · intro s s' rv hs
    dsimp only
    intro hfi' hfr' hpost
    obtain ⟨hs0, hfp, hfi, hrec, hbud⟩ := hs
    obtain ⟨hMfp, hplen, hslen⟩ := tvP_frame_facts ⟨hs0, hfp, hfi, hrec, hbud⟩
    have henv : readEnv fp 3 s = tvPEnv J ptr tv := miniFrameOk_readEnv_eq hfi.1
    rw [henv] at hfi' hpost
    obtain ⟨-, hev⟩ := hArg s.mem hrec
    have hargs : evalArgs cfg witBits s.mem (tvPEnv J ptr tv) [argE] = [v] := by
      simp [evalArgs, hev]
    rw [hargs] at hpost
    obtain ⟨x, hx, hres⟩ := hpost
    have hxv : x = v := by injection hx with h; exact h.symm
    have hrv : rv = f v := by rw [← hxv]; injection hres
    rw [hrv, tvPEnv_upd2] at hfi'
    refine ⟨hs0, hfp, ⟨hfi'.1, hfi'.2.1, by have := hfi'.2.2; rw [hAm] at this; omega⟩,
      ⟨hrec.1, fun j hj => ?_⟩, hbud⟩
    obtain ⟨hlt, hne, hv⟩ := hrec.2 j hj
    have hget := hfr'.2 (ptr + j) hlt (by omega) hne
    refine ⟨getElem?_some_lt (hget.trans (List.getElem?_eq_getElem hlt)), hne, ?_⟩
    rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD]
    exact hv

theorem tvP_alloc_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {J B Δa : ℕ} (hΔa : 42 ≤ Δa) (hB : Δa + 100 ≤ B) :
    MiniStateOk lib tvPAllocBlk cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 3 s0 (tvPEnv J 0 0) vs cs 0 s ∧
        s0.mem.length + B ≤ cfg.maxMem)
      (fun s => ∃ ptr, TVPInvT cfg Mut dataBits witBits fp s0 vs cs J B ptr 0 Δa 0 s) 7 := by
  unfold tvPAllocBlk
  intro code hext
  refine (FieldSubroutines.miniStateOk_allocSet (lib := lib) (cfg := cfg) (Mut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 3) (s0 := s0)
    (vs := vs) (cs := cs) (i := 1) (nE := (MiniExpr.const 28 : MiniExpr 3))
    (P := fun s => FrameInv cfg Mut dataBits witBits fp 3 s0 (tvPEnv J 0 0) vs cs 0 s ∧
      s0.mem.length + B ≤ cfg.maxMem)
    (Q := fun s => ∃ ptr, TVPInvT cfg Mut dataBits witBits fp s0 vs cs J B ptr 0 Δa 0 s)
    (envOf := readEnv fp 3) (Δ := 0) ?_ ?_) hext
  · intro s ⟨hfi, hbud⟩
    have henv : readEnv fp 3 s = tvPEnv J 0 0 := miniFrameOk_readEnv_eq hfi.1
    rw [henv]
    have hslen := hfi.2.2
    have hW := cfg.hMaxW
    have h32 : 2 ^ 5 ≤ 2 ^ cfg.W := Nat.pow_le_pow_right (by decide) cfg.hW5
    refine ⟨hfi, ?_, ?_⟩
    · change 28 < 2 ^ cfg.W
      omega
    · change s.mem.length + 2 + 28 + 16 ≤ cfg.maxMem
      omega
  · intro s s' ptr hs
    dsimp only
    intro hptr hlen' hfi' _
    obtain ⟨hfi, hbud⟩ := hs
    have henv : readEnv fp 3 s = tvPEnv J 0 0 := miniFrameOk_readEnv_eq hfi.1
    rw [henv, tvPEnv_upd1] at hfi'
    change s'.mem.length = ptr + 28 + 12 at hlen'
    change FrameInv cfg (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + 28)) dataBits witBits fp 3 s0
      (tvPEnv J ptr 0) vs cs (0 + 2 + 28 + 12) s' at hfi'
    have hfpK := hfi.1.2.2.1
    have hs0s := hfi.2.1.1
    have hW := cfg.hMaxW
    have hslen' := hfi'.2.2
    exact ⟨ptr, by omega, by omega, ⟨hfi'.1, hfi'.2.1, by omega⟩,
      ⟨by omega, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, hbud⟩

/-- Post-condition of `tvParamsCode`. -/
def TVParamsPost (cfg : MiniCfg) : List ℕ → List ℕ → List ℕ → List ℕ → Prop :=
  fun _ args mem' res => ∃ J P, args = [J] ∧ res = [P] ∧ TVParamsMemOk cfg mem' P (tvParams cfg.M)

theorem tvP_ret_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {J B ptr Δ tv : ℕ} (hBound : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp)
    (hB : Δ + 20 ≤ B) :
    MiniStateOk lib tvPRetBlk cfg dataBits witBits
      (TVPInvT cfg Mut dataBits witBits fp s0 vs cs J B ptr 28 Δ tv)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 3) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + Δ + (MiniExpr.var 1 : MiniExpr 3).memCost + 4 ∧
        TVParamsPost cfg s0.mem [J] s'.mem res) 6 := by
  have hm : (MiniExpr.var 1 : MiniExpr 3).memCost = 8 := rfl
  have ht : (MiniExpr.var 1 : MiniExpr 3).timeCost = 4 := rfl
  rw [show (6 : ℕ) = (MiniExpr.var 1 : MiniExpr 3).timeCost + 2 from rfl]
  unfold tvPRetBlk
  intro code hext
  refine (CircuitAndRAMSubroutines.miniStateOk_returnExpr_shrink_pres (lib := lib) (cfg := cfg)
    (Mut := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + 28)) (OrigMut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 3)
    (s0 := s0) (vs := vs) (cs := cs) (e := (MiniExpr.var 1 : MiniExpr 3))
    (P := TVPInvT cfg Mut dataBits witBits fp s0 vs cs J B ptr 28 Δ tv)
    (envOf := readEnv fp 3) (Δ := Δ) (PostMem := TVParamsPost cfg) (args := [J])
    (fun _ h => Or.inl h) hBound ?_ ?_) hext
  · intro s hs
    obtain ⟨hs0, hfp, hfi, hrec, hbud⟩ := hs
    obtain ⟨hMfp, hplen, hslen⟩ := tvP_frame_facts ⟨hs0, hfp, hfi, hrec, hbud⟩
    have henv : readEnv fp 3 s = tvPEnv J ptr tv := miniFrameOk_readEnv_eq hfi.1
    rw [henv, hm]
    exact ⟨hfi, trivial, by omega⟩
  · intro s s' hs _ hfrS _
    obtain ⟨hs0, hfp, hfi, hrec, hbud⟩ := hs
    obtain ⟨hMfp, hplen, hslen⟩ := tvP_frame_facts ⟨hs0, hfp, hfi, hrec, hbud⟩
    have henv : readEnv fp 3 s = tvPEnv J ptr tv := miniFrameOk_readEnv_eq hfi.1
    rw [henv]
    refine ⟨J, ptr, rfl, rfl, ⟨hrec.1, fun j hj => ?_⟩⟩
    obtain ⟨hlt, hne, hv⟩ := hrec.2 j hj
    have hget := hfrS.2 (ptr + j) hlt (fun h => h) hne
    refine ⟨getElem?_some_lt (hget.trans (List.getElem?_eq_getElem hlt)), hne, ?_⟩
    rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD]
    exact hv

/-! ### Slot expressions -/

theorem tvP_mbe_add (a b : ℕ) : miniBinEval .add a b = a + b := rfl
theorem tvP_mbe_sub (a b : ℕ) : miniBinEval .sub a b = a - b := rfl
theorem tvP_mbe_mul (a b : ℕ) : miniBinEval .mul a b = a * b := rfl
theorem tvP_mbe_shl (a b : ℕ) : miniBinEval .shl a b = a <<< b := rfl
theorem tvP_mbe_div2 (a : ℕ) : miniBinEval .div a 2 = a / 2 := rfl
theorem tvP_mbe_div31 (a : ℕ) : miniBinEval .div a 31 = a / 31 := rfl
theorem tvP_mbs_add (W a b : ℕ) : MiniBinSafe .add W a b = (a + b < 2 ^ W) := rfl
theorem tvP_mbs_mul (W a b : ℕ) : MiniBinSafe .mul W a b = (a * b < 2 ^ W) := rfl
theorem tvP_mbs_shl (W a b : ℕ) : MiniBinSafe .shl W a b = (a = 0 ∨ a <<< b < 2 ^ W) := rfl
theorem tvP_mbs_sub (W a b : ℕ) : MiniBinSafe .sub W a b = True := rfl
theorem tvP_mbs_div (W a b : ℕ) : MiniBinSafe .div W a b = True := rfl

/-- All arithmetic bounds used by the slot expressions. -/
theorem tvB_ctx {M : ℕ} (hM : 4 ≤ M) :
    ((tvParams M).n ≤ M + 2 ∧ (tvParams M).k ≤ M + 2 ∧ (tvParams M).L ≤ M + 2 ∧
      1 ≤ (tvParams M).L ∧ (tvParams M).lQ ≤ M + 2 ∧ (tvParams M).m ≤ 40 * (M + 2) ∧
      (tvParams M).cfgBits ≤ 8 * (M + 2) ∧ (tvParams M).lHalf ≤ 26 * (M + 2) ∧
      (tvParams M).b ≤ 52 * (M + 2) ∧ (tvParams M).wT ≤ 32 * (M + 2) ∧
      (tvParams M).wH ≤ 81 * (M + 2) ∧ (tvParams M).rPrefLen ≤ 113 * (M + 2)) ∧
    (tvParams M).a ≤ 2120 * (M + 2) ^ 2 ∧ (tvParams M).tblEntries ≤ 226 * (M + 2) ^ 3 ∧
    (tvParams M).Q ≤ 1300 * (M + 2) ^ 3 ∧
    (tvParams M).a * (tvParams M).Q ≤ 2756000 * (M + 2) ^ 5 ∧
    (tvParams M).T ≤ 2121 * (((tvParams M).J + 2) * (M + 2) ^ 2) ∧
    (tvParams M).trialBits ≤ 4240 * (M + 2) ^ 2 ∧
    (tvParams M).T * (tvParams M).trialBits ≤
      8993040 * (((tvParams M).J + 2) * (M + 2) ^ 4) ∧
    128 * M * M * M * M ≤ 128 * (M + 2) ^ 4 ∧
    (tvParams M).D = (M + 2) ^ 2 ∧
    (tvParams M).jBlkBits ≤ (tvParams M).D + 2 ∧
    (tvParams M).tPosBits ≤ (tvParams M).wT + (tvParams M).wH + 2 ∧
    (tvParams M).densBits ≤ 128 * M * M * M * M + 2 ∧
    (tvParams M).logQ < (tvParams M).Q ∧
    (M + 2 ≤ (M + 2) ^ 2 ∧ 6 * (M + 2) ≤ (M + 2) ^ 2 ∧ 6 * (M + 2) ^ 2 ≤ (M + 2) ^ 3 ∧
      6 * (M + 2) ^ 3 ≤ (M + 2) ^ 4 ∧ 6 * (M + 2) ^ 4 ≤ (M + 2) ^ 5 ∧
      (M + 2) ^ 5 ≤ ((tvParams M).J + 2) * (M + 2) ^ 5 ∧
      ((tvParams M).J + 2) * (M + 2) ^ 2 ≤ ((tvParams M).J + 2) * (M + 2) ^ 5 ∧
      ((tvParams M).J + 2) * (M + 2) ^ 4 ≤ ((tvParams M).J + 2) * (M + 2) ^ 5 ∧
      (M + 2) ^ 2 ≤ ((tvParams M).J + 2) * (M + 2) ^ 2 ∧
      (tvParams M).J + 3 ≤ ((tvParams M).J + 2) * (M + 2) ^ 2) :=
  ⟨tvB_lin hM, tvB_a hM, tvB_tbl hM, tvB_Qb hM, tvB_aQ hM, tvB_T hM, tvB_trial hM,
    tvB_Ttrial hM, tvB_M4 M, rfl, tvB_clog_le ((tvParams M).D + 2),
    tvB_clog_le ((tvParams M).wT + (tvParams M).wH + 2), tvB_clog_le (128 * M * M * M * M + 2),
    Nat.lt_two_pow_self, tvB_mono hM _⟩

/-- Leaf discharger for the `tvParamsCode` expression side conditions. -/
macro "tvp_leaf" hM:term:max hZ:term:max : tactic => `(tactic| first
  | exact True.intro
  | with_reducible assumption
  | with_reducible exact isMiniBinOp_add
  | with_reducible exact isMiniBinOp_sub
  | with_reducible exact isMiniBinOp_mul
  | with_reducible exact isMiniBinOp_div
  | with_reducible exact isMiniBinOp_shl
  | exact tvB_lt $hM $hZ (by omega))

def tvPE0 : MiniExpr 3 := .bin .div .dataLen (.const 2)
def tvPE2 : MiniExpr 3 := .clog2 (.bin .add .dataLen (.const 2))
def tvPE3 : MiniExpr 3 := .bin .mul (.const 40) (tvPLd 2)
def tvPE4 : MiniExpr 3 := .clog2 (.bin .add (tvPLd 1) (.const 2))
def tvPE5 : MiniExpr 3 :=
  .bin .add (.bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (tvPLd 4)))
    (.bin .mul (.const 2) (.bin .add (tvPLd 1) (.const 1)))) (.bin .add (tvPLd 1) (.const 1))
def tvPE6 : MiniExpr 3 :=
  .bin .add (.bin .mul (.const 2) (tvPLd 1)) (.bin .mul (.const 3) (tvPLd 5))
def tvPE7 : MiniExpr 3 := .bin .mul (.const 2) (tvPLd 6)
def tvPE8 : MiniExpr 3 := .bin .mul (.bin .add (tvPLd 7) (.const 1)) (tvPLd 3)
def tvPE10 : MiniExpr 3 :=
  .bin .mul (.bin .add .dataLen (.const 2)) (.bin .add .dataLen (.const 2))
def tvPE11 : MiniExpr 3 :=
  .clog2 (.bin .add (.bin .add (.bin .add (.const 2) (tvPLd 8)) (tvPLd 10)) (.const 2))
def tvPE12 : MiniExpr 3 := .bin .mul (.const 32) (tvPLd 2)
def tvPE13 : MiniExpr 3 := .bin .add (.bin .mul (.const 2) (tvPLd 3)) (.const 1)
def tvPE14 : MiniExpr 3 :=
  .bin .mul (.bin .add (tvPLd 10) (.const 1)) (.bin .add (tvPLd 12) (tvPLd 13))
def tvPE15 : MiniExpr 3 := .clog2 (.bin .add (tvPLd 10) (.const 2))
def tvPE16 : MiniExpr 3 := .clog2 (.bin .add (.bin .add (tvPLd 12) (tvPLd 13)) (.const 2))
def tvPE17 : MiniExpr 3 := .bin .add (tvPLd 12) (tvPLd 13)
def tvPE18X : MiniExpr 3 := .clog2 (.bin .add (tvPLd 8) (.const 2))
def tvPE18Y : MiniExpr 3 :=
  .bin .div (.bin .add (.clog2 (.bin .add (tvPLd 14) (.const 2))) (.const 30)) (.const 31)
def tvPE18 : MiniExpr 3 := .bin .add tvPE18X (.bin .sub tvPE18Y tvPE18X)
def tvPE19 : MiniExpr 3 := .bin .shl (.const 1) (tvPLd 18)
def tvPE20 : MiniExpr 3 :=
  .bin .add (.bin .add (tvPLd 8) (.clog2 (.bin .add (.var 0) (.const 1)))) (.const 2)
def tvPE21 : MiniExpr 3 :=
  .clog2 (.bin .add (.bin .mul (.bin .mul (.bin .mul (.bin .mul (.const 128) .dataLen) .dataLen)
    .dataLen) .dataLen) (.const 2))
def tvPE22 : MiniExpr 3 :=
  .bin .mul (.bin .add (.bin .mul (.const 2) (tvPLd 7)) (.const 2)) (tvPLd 3)
def tvPE23 : MiniExpr 3 :=
  .bin .add (.bin .add (.bin .add (.bin .add (.bin .add (.bin .add (tvPLd 15) (tvPLd 16))
    (.const 1)) (tvPLd 17)) (.bin .mul (tvPLd 8) (tvPLd 19))) (tvPLd 21))
    (.bin .mul (tvPLd 20) (tvPLd 22))
def tvPE26 : MiniExpr 3 := .clog2 (.bin .add (.var 0) (.const 2))
def tvPE27 : MiniExpr 3 := .clog2 (.bin .add (tvPLd 3) (.const 2))

/-- Hypotheses shared by the slot-expression lemmas. -/
def TVPHyp (cfg : MiniCfg) : Prop :=
  4 ≤ cfg.M ∧ ((tvParams cfg.M).J + 2) * (cfg.M + 2) ^ 16 < 2 ^ cfg.W

/-- Correctness of slot expression `e` for slot `i` under record prefix `TVPRec .. i`. -/
def TVPSlotOk (cfg : MiniCfg) (witBits : ℕ → Bool) (i : ℕ) (e : MiniExpr 3) : Prop :=
  ∀ mem ptr t, TVPRec cfg mem ptr i →
    e.safe cfg witBits mem (tvPEnv (tvParams cfg.M).J ptr t) ∧
    e.eval cfg witBits mem (tvPEnv (tvParams cfg.M).J ptr t) = (tvParams cfg.M).slot i

theorem tvPE0_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 0 tvPE0 := by
  intro mem ptr t _
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  simp only [tvPE0, MiniExpr.safe, MiniExpr.eval, tvP_mbe_div2, tvP_mbs_div, TVParams.slot]
  exact ⟨⟨isMiniBinOp_div, trivial, tvB_lt hM hZ (by omega), trivial⟩, rfl⟩

theorem tvPE2_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 2 tvPE2 := by
  intro mem ptr t _
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  simp only [tvPE2, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbs_add, TVParams.slot]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE3_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 3 tvPE3 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v2, s2⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 2) (by omega) (by omega)
  simp only [TVParams.slot] at v2 ⊢
  simp only [tvPE3, MiniExpr.safe, MiniExpr.eval, tvP_mbe_mul, tvP_mbs_mul, v2]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE4_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 4 tvPE4 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v1, s1⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 1) (by omega) (by omega)
  simp only [TVParams.slot] at v1 ⊢
  simp only [tvPE4, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbs_add, v1]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE5_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 5 tvPE5 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v1, s1⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 1) (by omega) (by omega)
  obtain ⟨v4, s4⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 4) (by omega) (by omega)
  simp only [TVParams.slot] at v1 v4 ⊢
  simp only [tvPE5, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbe_mul, tvP_mbs_add,
    tvP_mbs_mul, v1, v4]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE6_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 6 tvPE6 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v1, s1⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 1) (by omega) (by omega)
  obtain ⟨v5, s5⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 5) (by omega) (by omega)
  simp only [TVParams.slot] at v1 v5 ⊢
  simp only [tvPE6, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbe_mul, tvP_mbs_add,
    tvP_mbs_mul, v1, v5]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE7_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 7 tvPE7 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v6, s6⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 6) (by omega) (by omega)
  simp only [TVParams.slot] at v6 ⊢
  simp only [tvPE7, MiniExpr.safe, MiniExpr.eval, tvP_mbe_mul, tvP_mbs_mul, v6]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE8_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 8 tvPE8 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v3, s3⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 3) (by omega) (by omega)
  obtain ⟨v7, s7⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 7) (by omega) (by omega)
  simp only [TVParams.slot] at v3 v7 ⊢
  simp only [tvPE8, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbe_mul, tvP_mbs_add,
    tvP_mbs_mul, v3, v7]
  have ha : (tvParams cfg.M).a = ((tvParams cfg.M).b + 1) * (tvParams cfg.M).m := rfl
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE10_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 10 tvPE10 := by
  intro mem ptr t _
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  simp only [tvPE10, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbe_mul, tvP_mbs_add,
    tvP_mbs_mul, TVParams.slot]
  have hsq : (cfg.M + 2) * (cfg.M + 2) = (cfg.M + 2) ^ 2 := by ring
  refine ⟨?_, by rw [hsq]; rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE11_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 11 tvPE11 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v8, s8⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 8) (by omega) (by omega)
  obtain ⟨v10, s10⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 10) (by omega) (by omega)
  simp only [TVParams.slot] at v8 v10 ⊢
  simp only [tvPE11, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbs_add, v8, v10]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE12_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 12 tvPE12 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v2, s2⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 2) (by omega) (by omega)
  simp only [TVParams.slot] at v2 ⊢
  simp only [tvPE12, MiniExpr.safe, MiniExpr.eval, tvP_mbe_mul, tvP_mbs_mul, v2]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE13_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 13 tvPE13 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v3, s3⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 3) (by omega) (by omega)
  simp only [TVParams.slot] at v3 ⊢
  simp only [tvPE13, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbe_mul, tvP_mbs_add,
    tvP_mbs_mul, v3]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE14_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 14 tvPE14 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v10, s10⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 10) (by omega) (by omega)
  obtain ⟨v12, s12⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 12) (by omega) (by omega)
  obtain ⟨v13, s13⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 13) (by omega) (by omega)
  simp only [TVParams.slot] at v10 v12 v13 ⊢
  simp only [tvPE14, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbe_mul, tvP_mbs_add,
    tvP_mbs_mul, v10, v12, v13]
  have htbl : (tvParams cfg.M).tblEntries =
      ((tvParams cfg.M).D + 1) * ((tvParams cfg.M).wT + (tvParams cfg.M).wH) := rfl
  refine ⟨?_, htbl.symm⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE15_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 15 tvPE15 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v10, s10⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 10) (by omega) (by omega)
  simp only [TVParams.slot] at v10 ⊢
  simp only [tvPE15, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbs_add, v10]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE16_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 16 tvPE16 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v12, s12⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 12) (by omega) (by omega)
  obtain ⟨v13, s13⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 13) (by omega) (by omega)
  simp only [TVParams.slot] at v12 v13 ⊢
  simp only [tvPE16, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbs_add, v12, v13]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE17_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 17 tvPE17 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v12, s12⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 12) (by omega) (by omega)
  obtain ⟨v13, s13⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 13) (by omega) (by omega)
  simp only [TVParams.slot] at v12 v13 ⊢
  simp only [tvPE17, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbs_add, v12, v13]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE18_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 18 tvPE18 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v8, s8⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 8) (by omega) (by omega)
  obtain ⟨v14, s14⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 14) (by omega) (by omega)
  simp only [TVParams.slot] at v8 v14 ⊢
  simp only [tvPE18, tvPE18X, tvPE18Y, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbe_sub,
    tvP_mbe_div31, tvP_mbs_add, tvP_mbs_sub, tvP_mbs_div, v8, v14]
  have hlog : (tvParams cfg.M).logQ = max (Nat.clog 2 ((tvParams cfg.M).a + 2))
      ((Nat.clog 2 ((tvParams cfg.M).tblEntries + 2) + 30) / 31) := rfl
  have hC := tvB_clog_le ((tvParams cfg.M).a + 2)
  have hC2 := tvB_clog_le ((tvParams cfg.M).tblEntries + 2)
  refine ⟨?_, by rw [hlog]; omega⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE19_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 19 tvPE19 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v18, s18⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 18) (by omega) (by omega)
  simp only [TVParams.slot] at v18 ⊢
  simp only [tvPE19, MiniExpr.safe, MiniExpr.eval, tvP_mbe_shl, tvP_mbs_shl, v18,
    Nat.one_shiftLeft]
  have hQ : (tvParams cfg.M).Q = 2 ^ (tvParams cfg.M).logQ := rfl
  rw [← hQ]
  refine ⟨⟨isMiniBinOp_shl, ?_, s18, Or.inr ?_⟩, rfl⟩
  · exact tvB_lt hM hZ (by omega)
  · exact tvB_lt hM hZ (by omega)

theorem tvPE20_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 20 tvPE20 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v8, s8⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 8) (by omega) (by omega)
  simp only [TVParams.slot] at v8 ⊢
  simp only [tvPE20, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbs_add, v8, tvPEnv_zero]
  have hc := tvB_clog_le ((tvParams cfg.M).J + 1)
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE21_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 21 tvPE21 := by
  intro mem ptr t _
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  have hM1 : cfg.M ≤ 128 * cfg.M := by omega
  have hM2 : 128 * cfg.M ≤ 128 * cfg.M * cfg.M := Nat.le_mul_of_pos_right _ (by omega)
  have hM3 : 128 * cfg.M * cfg.M ≤ 128 * cfg.M * cfg.M * cfg.M :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hM4 : 128 * cfg.M * cfg.M * cfg.M ≤ 128 * cfg.M * cfg.M * cfg.M * cfg.M :=
    Nat.le_mul_of_pos_right _ (by omega)
  simp only [tvPE21, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbe_mul, tvP_mbs_add,
    tvP_mbs_mul, TVParams.slot]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE22_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 22 tvPE22 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v3, s3⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 3) (by omega) (by omega)
  obtain ⟨v7, s7⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 7) (by omega) (by omega)
  simp only [TVParams.slot] at v3 v7 ⊢
  simp only [tvPE22, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbe_mul, tvP_mbs_add,
    tvP_mbs_mul, v3, v7]
  have htr : (tvParams cfg.M).trialBits =
      (2 * (tvParams cfg.M).b + 2) * (tvParams cfg.M).m := rfl
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE23_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 23 tvPE23 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v8, s8⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 8) (by omega) (by omega)
  obtain ⟨v15, s15⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 15) (by omega) (by omega)
  obtain ⟨v16, s16⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 16) (by omega) (by omega)
  obtain ⟨v17, s17⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 17) (by omega) (by omega)
  obtain ⟨v19, s19⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 19) (by omega) (by omega)
  obtain ⟨v20, s20⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 20) (by omega) (by omega)
  obtain ⟨v21, s21⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 21) (by omega) (by omega)
  obtain ⟨v22, s22⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 22) (by omega) (by omega)
  simp only [TVParams.slot] at v8 v15 v16 v17 v19 v20 v21 v22 ⊢
  simp only [tvPE23, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbe_mul, tvP_mbs_add,
    tvP_mbs_mul, v8, v15, v16, v17, v19, v20, v21, v22]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE26_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 26 tvPE26 := by
  intro mem ptr t _
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  simp only [tvPE26, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbs_add, tvPEnv_zero,
    TVParams.slot]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

theorem tvPE27_ok {cfg : MiniCfg} {witBits : ℕ → Bool} (hH : TVPHyp cfg) :
    TVPSlotOk cfg witBits 27 tvPE27 := by
  intro mem ptr t h
  obtain ⟨hM, hZ⟩ := hH
  have B := tvB_ctx hM
  obtain ⟨v3, s3⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := t) h
    (j := 3) (by omega) (by omega)
  simp only [TVParams.slot] at v3 ⊢
  simp only [tvPE27, MiniExpr.safe, MiniExpr.eval, tvP_mbe_add, tvP_mbs_add, v3]
  refine ⟨?_, rfl⟩
  repeat' with_reducible apply And.intro
  all_goals tvp_leaf hM hZ

/-! ### Budgets and assembly of `tvParamsCode` -/

/-- Callee memory budget (`natRoot200`, `findIrredF2 m`, `findIrredF2 logQ`). -/
def tvPEX (M : ℕ) : ℕ :=
  (5 + 4 + 14 * 1 + ((M + 1) * 14000 + 100)) +
    (6 + 4 + 14 * 1 + findIrredMem (tvParams M).m) +
    (6 + 4 + 14 * 1 + findIrredMem (tvParams M).logQ)

/-- Callee time budget. -/
def tvPTX (M : ℕ) : ℕ :=
  (2 + 6 * 1 + (28 + (M + 2) * 7100)) + (2 + 6 * 1 + findIrredTime (tvParams M).m) +
    (2 + 6 * 1 + findIrredTime (tvParams M).logQ)

/-- Per-block memory budget. -/
def tvPSB (M : ℕ) : ℕ := 200 + tvPEX M

/-- Body memory budget of `tvParamsCode`. -/
def tvPBodyMem (M : ℕ) : ℕ := 42 + 32 * tvPSB M

/-- Body time budget of `tvParamsCode`. -/
def tvPBodyTime (M : ℕ) : ℕ := 7 + 32 * (300 + tvPTX M)

/-- `MemExtra` of `tvParamsCode`. -/
def tvParamsMem (M : ℕ) : ℕ := 3 + 4 + 14 * 1 + tvPBodyMem M

/-- `TimeCost` of `tvParamsCode`. -/
def tvParamsTime (M : ℕ) : ℕ := 2 + 6 * 1 + tvPBodyTime M

theorem tvPSB_ge (M : ℕ) : 200 ≤ tvPSB M := by unfold tvPSB; omega

theorem tvP_st_bound {SB st : ℕ} (hst : st + 1 ≤ 31) : (st + 1) * SB ≤ 31 * SB :=
  Nat.mul_le_mul_right _ hst

theorem tvP_store_st {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {ptr tv i : ℕ} (st : ℕ) (hst : st + 1 ≤ 31) (e : MiniExpr 3) (hi : i < 28)
    (hmc : e.memCost ≤ 150) (htc : e.timeCost ≤ 150)
    (hE : ∀ mem, TVPRec cfg mem ptr i →
      e.safe cfg witBits mem (tvPEnv (tvParams cfg.M).J ptr tv) ∧
      e.eval cfg witBits mem (tvPEnv (tvParams cfg.M).J ptr tv) = (tvParams cfg.M).slot i) :
    MiniStateOk lib (tvPStoreBlk i e) cfg dataBits witBits
      (TVPInvT cfg Mut dataBits witBits fp s0 vs cs (tvParams cfg.M).J (tvPBodyMem cfg.M) ptr i
        (42 + st * tvPSB cfg.M) tv)
      (TVPInvT cfg Mut dataBits witBits fp s0 vs cs (tvParams cfg.M).J (tvPBodyMem cfg.M) ptr
        (i + 1) (42 + (st + 1) * tvPSB cfg.M) tv) 160 := by
  have hSB := tvPSB_ge cfg.M
  have h31 := tvP_st_bound (SB := tvPSB cfg.M) hst
  have hsucc : (st + 1) * tvPSB cfg.M = st * tvPSB cfg.M + tvPSB cfg.M := Nat.succ_mul _ _
  have hBM : tvPBodyMem cfg.M = 42 + 32 * tvPSB cfg.M := rfl
  intro code hext
  refine (miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_ (tvP_store_ok e hi ?_ ?_ hE)) hext
  · omega
  · omega
  · omega

theorem tvP_callNat_st {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {ptr tv i : ℕ} (hC : CoreSpecs lib coreOffs cfg dataBits witBits) (hW : TVWidthOk cfg)
    (st : ℕ) (hst : st + 1 ≤ 31) :
    MiniStateOk lib (tvPCallBlk coreOffs.offNatRoot200 .dataLen) cfg dataBits witBits
      (TVPInvT cfg Mut dataBits witBits fp s0 vs cs (tvParams cfg.M).J (tvPBodyMem cfg.M) ptr i
        (42 + st * tvPSB cfg.M) tv)
      (TVPInvT cfg Mut dataBits witBits fp s0 vs cs (tvParams cfg.M).J (tvPBodyMem cfg.M) ptr i
        (42 + (st + 1) * tvPSB cfg.M) (natRoot200 cfg.M)) (tvPTX cfg.M + 10) := by
  have hSB := tvPSB_ge cfg.M
  have h31 := tvP_st_bound (SB := tvPSB cfg.M) hst
  have hsucc : (st + 1) * tvPSB cfg.M = st * tvPSB cfg.M + tvPSB cfg.M := Nat.succ_mul _ _
  have hdm : (MiniExpr.dataLen : MiniExpr 3).memCost = 2 := rfl
  have hdt : (MiniExpr.dataLen : MiniExpr 3).timeCost = 1 := rfl
  have hBM : tvPBodyMem cfg.M = 42 + 32 * tvPSB cfg.M := rfl
  have hSBd : tvPSB cfg.M = 200 + tvPEX cfg.M := rfl
  intro code hext
  refine (miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
    (tvP_call_ok natRoot200 (fun M => 2 ^ 200 * (M + 1) < 2 ^ cfg.W) _ _ hC.specNatRoot200
      .dataLen cfg.M (tvPEX cfg.M) (tvPTX cfg.M) (fun _ _ => ⟨trivial, rfl⟩) hW.hRoot
      ?_ ?_ ?_ ?_)) hext
  · omega
  · simp only [List.getD_cons_zero, tvPEX]; omega
  · simp only [List.getD_cons_zero, tvPTX]; omega
  · omega
  · omega

theorem tvP_callIrred_st {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {ptr tv i : ℕ} (hF : FieldSpecs lib coreOffs fieldOffs cfg dataBits witBits)
    (st : ℕ) (hst : st + 1 ≤ 31) (j : ℕ) (hji : j < i) (hj : j ≤ 28)
    (hcond : 2 * (tvParams cfg.M).slot j + 3 < cfg.W)
    (hmex : findIrredMem ((tvParams cfg.M).slot j) ≤
      findIrredMem (tvParams cfg.M).m + findIrredMem (tvParams cfg.M).logQ)
    (htim : findIrredTime ((tvParams cfg.M).slot j) ≤
      findIrredTime (tvParams cfg.M).m + findIrredTime (tvParams cfg.M).logQ) :
    MiniStateOk lib (tvPCallBlk fieldOffs.offFindIrred (tvPLd j)) cfg dataBits witBits
      (TVPInvT cfg Mut dataBits witBits fp s0 vs cs (tvParams cfg.M).J (tvPBodyMem cfg.M) ptr i
        (42 + st * tvPSB cfg.M) tv)
      (TVPInvT cfg Mut dataBits witBits fp s0 vs cs (tvParams cfg.M).J (tvPBodyMem cfg.M) ptr i
        (42 + (st + 1) * tvPSB cfg.M) (findIrredF2 ((tvParams cfg.M).slot j)))
      (tvPTX cfg.M + 20) := by
  have hSB := tvPSB_ge cfg.M
  have h31 := tvP_st_bound (SB := tvPSB cfg.M) hst
  have hsucc : (st + 1) * tvPSB cfg.M = st * tvPSB cfg.M + tvPSB cfg.M := Nat.succ_mul _ _
  have hlm : (tvPLd j).memCost = 14 := rfl
  have hlt : (tvPLd j).timeCost = 7 := rfl
  have hBM : tvPBodyMem cfg.M = 42 + 32 * tvPSB cfg.M := rfl
  have hSBd : tvPSB cfg.M = 200 + tvPEX cfg.M := rfl
  intro code hext
  refine (miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
    (tvP_call_ok findIrredF2 (fun m => 2 * m + 3 < cfg.W) _ _ hF.specFindIrred
      (tvPLd j) ((tvParams cfg.M).slot j) (tvPEX cfg.M) (tvPTX cfg.M)
      (fun _ h => by
        obtain ⟨hv, hs⟩ := tvPLd_ok (witBits := witBits) (J := (tvParams cfg.M).J) (t := tv) h
          hji hj
        exact ⟨hs, hv⟩)
      hcond ?_ ?_ ?_ ?_)) hext
  · omega
  · simp only [List.getD_cons_zero, tvPEX]; omega
  · simp only [List.getD_cons_zero, tvPTX]; omega
  · omega
  · omega

/-- Blocks of `tvParamsCode` after the record allocation. -/
def tvParamsRest : List (List MiniInstr) :=
  [tvPStoreBlk 0 tvPE0,
    tvPCallBlk coreOffs.offNatRoot200 .dataLen, tvPStoreBlk 1 (.var 2),
    tvPStoreBlk 2 tvPE2, tvPStoreBlk 3 tvPE3, tvPStoreBlk 4 tvPE4, tvPStoreBlk 5 tvPE5,
    tvPStoreBlk 6 tvPE6, tvPStoreBlk 7 tvPE7, tvPStoreBlk 8 tvPE8, tvPStoreBlk 9 (.var 0),
    tvPStoreBlk 10 tvPE10, tvPStoreBlk 11 tvPE11, tvPStoreBlk 12 tvPE12, tvPStoreBlk 13 tvPE13,
    tvPStoreBlk 14 tvPE14, tvPStoreBlk 15 tvPE15, tvPStoreBlk 16 tvPE16, tvPStoreBlk 17 tvPE17,
    tvPStoreBlk 18 tvPE18, tvPStoreBlk 19 tvPE19, tvPStoreBlk 20 tvPE20, tvPStoreBlk 21 tvPE21,
    tvPStoreBlk 22 tvPE22, tvPStoreBlk 23 tvPE23,
    tvPCallBlk fieldOffs.offFindIrred (tvPLd 3), tvPStoreBlk 24 (.var 2),
    tvPCallBlk fieldOffs.offFindIrred (tvPLd 18), tvPStoreBlk 25 (.var 2),
    tvPStoreBlk 26 tvPE26, tvPStoreBlk 27 tvPE27, tvPRetBlk]

/-- Body of `tvParamsCode` (after the frame allocation). -/
def tvParamsBody : List MiniInstr := seqListMini (tvPAllocBlk :: tvParamsRest)

/-- `tvParamsCode : [J] → [P]`: allocates and fills the `TVParams` record. -/
def tvParamsCode : List MiniInstr := seqMini (allocFrameProg 1 3) tvParamsBody

/-- Pre-condition of `tvParamsCode`. -/
def TVParamsPre (cfg : MiniCfg) : List ℕ → List ℕ → Prop :=
  fun _ args => ∃ J, args = [J] ∧ J = (tvParams cfg.M).J ∧
    (J + 2) * (cfg.M + 2) ^ 16 < 2 ^ cfg.W

theorem tvP_varSlot_ok {cfg : MiniCfg} {witBits : ℕ → Bool} {ptr i : ℕ} (k : Fin 3)
    (v : ℕ) (hv : tvPEnv (tvParams cfg.M).J ptr v k = (tvParams cfg.M).slot i) :
    ∀ mem, TVPRec cfg mem ptr i →
      (MiniExpr.var k : MiniExpr 3).safe cfg witBits mem (tvPEnv (tvParams cfg.M).J ptr v) ∧
      (MiniExpr.var k : MiniExpr 3).eval cfg witBits mem (tvPEnv (tvParams cfg.M).J ptr v) =
        (tvParams cfg.M).slot i :=
  fun _ _ => ⟨trivial, hv⟩

theorem tvParams_rest_ok {lib : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hC : CoreSpecs lib coreOffs cfg dataBits witBits)
    (hF : FieldSpecs lib coreOffs fieldOffs cfg dataBits witBits) (hW : TVWidthOk cfg)
    (hH : TVPHyp cfg) {Mut : ℕ → Prop} {vs cs : List ℕ} {fp : ℕ} {s0 : MiniState}
    (hBound : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp) (ptr : ℕ) :
    MiniStateOk lib (seqListMini tvParamsRest) cfg dataBits witBits
      (TVPInvT cfg Mut dataBits witBits fp s0 vs cs (tvParams cfg.M).J (tvPBodyMem cfg.M) ptr 0
        (42 + 0 * tvPSB cfg.M) 0)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 3) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + (42 + (30 + 1) * tvPSB cfg.M) +
          (MiniExpr.var 1 : MiniExpr 3).memCost + 4 ∧
        TVParamsPost cfg s0.mem [(tvParams cfg.M).J] s'.mem res)
      (28 * 160 + 3 * (tvPTX cfg.M + 20) + 6) := by
  simp only [tvParamsRest, seqListMini_cons, seqListMini_nil]
  intro code hext
  refine (miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_ (
    miniStateOk_seq (tvP_store_st (lib := lib) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs) (ptr := ptr) (tv := 0)
      0 (by norm_num) tvPE0 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE0_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_callNat_st hC hW 1 (by norm_num)) <|
    miniStateOk_seq (tvP_store_st 2 (by norm_num) (.var 2) (by norm_num) (by decide)
      (by decide) (by exact tvP_varSlot_ok 2 _ rfl)) <|
    miniStateOk_seq (tvP_store_st 3 (by norm_num) tvPE2 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE2_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 4 (by norm_num) tvPE3 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE3_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 5 (by norm_num) tvPE4 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE4_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 6 (by norm_num) tvPE5 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE5_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 7 (by norm_num) tvPE6 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE6_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 8 (by norm_num) tvPE7 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE7_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 9 (by norm_num) tvPE8 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE8_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 10 (by norm_num) (.var 0) (by norm_num) (by decide)
      (by decide) (by exact tvP_varSlot_ok 0 _ rfl)) <|
    miniStateOk_seq (tvP_store_st 11 (by norm_num) tvPE10 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE10_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 12 (by norm_num) tvPE11 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE11_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 13 (by norm_num) tvPE12 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE12_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 14 (by norm_num) tvPE13 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE13_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 15 (by norm_num) tvPE14 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE14_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 16 (by norm_num) tvPE15 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE15_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 17 (by norm_num) tvPE16 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE16_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 18 (by norm_num) tvPE17 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE17_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 19 (by norm_num) tvPE18 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE18_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 20 (by norm_num) tvPE19 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE19_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 21 (by norm_num) tvPE20 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE20_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 22 (by norm_num) tvPE21 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE21_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 23 (by norm_num) tvPE22 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE22_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 24 (by norm_num) tvPE23 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE23_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_callIrred_st hF 25 (by norm_num) 3 (by norm_num) (by norm_num)
      hW.hIrred (Nat.le_add_right _ _) (Nat.le_add_right _ _)) <|
    miniStateOk_seq (tvP_store_st 26 (by norm_num) (.var 2) (by norm_num) (by decide)
      (by decide) (by exact tvP_varSlot_ok 2 _ rfl)) <|
    miniStateOk_seq (tvP_callIrred_st hF 27 (by norm_num) 18 (by norm_num) (by norm_num)
      (tvB_logQ hH.1 hH.2) (Nat.le_add_left _ _) (Nat.le_add_left _ _)) <|
    miniStateOk_seq (tvP_store_st 28 (by norm_num) (.var 2) (by norm_num) (by decide)
      (by decide) (by exact tvP_varSlot_ok 2 _ rfl)) <|
    miniStateOk_seq (tvP_store_st 29 (by norm_num) tvPE26 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE26_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_store_st 30 (by norm_num) tvPE27 (by norm_num) (by decide) (by decide)
      (by exact fun mem h => tvPE27_ok hH mem _ _ h)) <|
    miniStateOk_seq (tvP_ret_ok hBound (by unfold tvPBodyMem; have := tvPSB_ge cfg.M; omega))
      miniStateOk_nil)) hext
  omega

theorem tvParams_execOk {lib : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hC : CoreSpecs lib coreOffs cfg dataBits witBits)
    (hF : FieldSpecs lib coreOffs fieldOffs cfg dataBits witBits) (hW : TVWidthOk cfg) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib tvParamsCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          TVParamsPre cfg s.mem args ∧ s.mem.length + tvParamsMem cfg.M + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvParamsMem cfg.M ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ TVParamsPost cfg s.mem args s'.mem res)
        (fun _ => tvParamsTime cfg.M) := by
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 1) (K := 3)
    (fun _ => tvPBodyMem cfg.M) (fun _ => tvPBodyTime cfg.M) (body := tvParamsBody)
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (PreMem := TVParamsPre cfg) (PostMem := TVParamsPost cfg) (by decide)
    (fun _ _ ⟨_, h, _⟩ => by rw [h]; rfl) ?_
  intro Mut args vs cs fp orig s0 _ _ _ _ hBound _ hpre
  obtain ⟨J, rfl, rfl, hZ⟩ := hpre
  have hH : TVPHyp cfg := ⟨cfg.hM4, hZ⟩
  have hSB := tvPSB_ge cfg.M
  have henv : (fun j : Fin 3 => ([(tvParams cfg.M).J] : List ℕ).getD j.1 0) =
      tvPEnv (tvParams cfg.M).J 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [show tvParamsBody = seqMini tvPAllocBlk (seqListMini tvParamsRest) from rfl]
  intro code hext
  refine (miniStateOk_mono
    (P' := fun s => FrameInv cfg Mut dataBits witBits fp 3 s0
      (fun j : Fin 3 => ([(tvParams cfg.M).J] : List ℕ).getD j.1 0) vs cs 0 s ∧
      s.mem.length + tvPBodyMem cfg.M ≤ cfg.maxMem)
    (Q' := fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 3) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + tvPBodyMem cfg.M ∧
      TVParamsPost cfg orig.mem [(tvParams cfg.M).J] s'.mem res)
    (c' := tvPBodyTime cfg.M) ?_ ?_ ?_ (miniStateOk_seq
    (tvP_alloc_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs) (J := (tvParams cfg.M).J)
      (B := tvPBodyMem cfg.M) (Δa := 42 + 0 * tvPSB cfg.M) (by omega)
      (by unfold tvPBodyMem; omega))
    (miniStateOk_tvExists (fun ptr => tvParams_rest_ok hC hF hW hH hBound ptr)))) hext
  · intro s hs
    obtain ⟨hfi, hm⟩ := hs
    rw [henv] at hfi
    have h0 := hfi.2.1.1
    exact ⟨hfi, by omega⟩
  · intro s' hs'
    obtain ⟨res, hok, hfr, hlen, hp⟩ := hs'
    have hvm : (MiniExpr.var 1 : MiniExpr 3).memCost = 8 := rfl
    exact ⟨res, hok, hfr, by unfold tvPBodyMem; omega, hp⟩
  · unfold tvPBodyTime
    omega

end TVParamsCode

section TVParamsValid

/-! ### `tvParamsValidCode`: `[P] → [if tvParamsValid then 1 else 0]`

Locals (`K = 7`): `0: P`, `1: acc`, `2: j`, `3: t`, `4: base`, `5: off`, `6: r`.
`base` walks the stage records (`tvRecBase`), `off` walks the trials of record `j`, and every
field is read with `readBEData (len, off, 0, M)`. `acc` is a `0/1` product of all checks. -/

/-- `local i := e`. -/
def tvPVSet (i : Fin 7) (e : MiniExpr 7) : List MiniInstr :=
  seqMini (e.compile 0) (setLocalProg 0 i.1)

/-- `r := readBEData(argEs)`. -/
def tvPVCallB (argEs : List (MiniExpr 7)) : List MiniInstr :=
  seqMini (compileArgs 0 argEs)
    (seqMini [⟨.call, coreOffs.offReadBEData⟩] (setLocalProg 0 (6 : Fin 7).1))

def tvPVArgs1 : List (MiniExpr 7) := [slotE 0 15, .var 4, .const 0, .dataLen]
def tvPVArgs2 : List (MiniExpr 7) :=
  [slotE 0 16, .bin .add (.var 4) (slotE 0 15), .const 0, .dataLen]
def tvPVArgs3 : List (MiniExpr 7) := [slotE 0 3, .var 5, .const 0, .dataLen]
def tvPVAcc1E : MiniExpr 7 :=
  .bin .mul (.var 1) (.bin .lt (.var 6) (.bin .add (slotE 0 10) (.const 1)))
def tvPVAcc2E : MiniExpr 7 := .bin .mul (.var 1) (.bin .lt (.var 6) (slotE 0 17))
def tvPVAcc3E : MiniExpr 7 := .bin .mul (.var 1) (.bin .lt (.const 0) (.var 6))
def tvPVBase0E : MiniExpr 7 := .bin .add (.const 1) (slotE 0 0)
def tvPVBaseIncE : MiniExpr 7 := .bin .add (.var 4) (slotE 0 23)
def tvPVOff0E : MiniExpr 7 := .bin .sub (.var 4) (.bin .mul (slotE 0 20) (slotE 0 22))
def tvPVOffIncE : MiniExpr 7 := .bin .add (.var 5) (slotE 0 22)
def tvPVIncE (i : Fin 7) : MiniExpr 7 := .bin .add (.var i) (.const 1)
def tvPVCondIn : MiniExpr 7 := .bin .lt (.var 3) (slotE 0 20)
def tvPVCondOut : MiniExpr 7 := .bin .lt (.var 2) (slotE 0 9)

def tvPVInnerBody : List MiniInstr :=
  seqMini (tvPVCallB tvPVArgs3)
    (seqMini (tvPVSet 1 tvPVAcc3E) (seqMini (tvPVSet 5 tvPVOffIncE) (tvPVSet 3 (tvPVIncE 3))))

def tvPVInnerLoop : List MiniInstr := whileMini (tvPVCondIn.compile 0) tvPVInnerBody

def tvPVRowPre : List MiniInstr :=
  seqMini (tvPVCallB tvPVArgs1) (seqMini (tvPVSet 1 tvPVAcc1E) (seqMini (tvPVCallB tvPVArgs2)
    (seqMini (tvPVSet 1 tvPVAcc2E) (seqMini (tvPVSet 4 tvPVBaseIncE)
      (seqMini (tvPVSet 5 tvPVOff0E) (tvPVSet 3 (.const 0)))))))

def tvPVRow : List MiniInstr :=
  seqMini tvPVRowPre (seqMini tvPVInnerLoop (tvPVSet 2 (tvPVIncE 2)))

def tvPVOuterLoop : List MiniInstr := whileMini (tvPVCondOut.compile 0) tvPVRow

def tvPVBody : List MiniInstr :=
  seqMini (tvPVSet 1 (.const 1)) (seqMini (tvPVSet 4 tvPVBase0E)
    (seqMini tvPVOuterLoop (seqMini ((MiniExpr.var 1 : MiniExpr 7).compile 0) freeFrameProg)))

/-- `[P] → [if tvParamsValid M x (tvParams M) then 1 else 0]`. -/
def tvParamsValidCode : List MiniInstr := seqMini (allocFrameProg 1 7) tvPVBody

/-! #### Specification prefixes -/

/-- The `jBlk` / `tPos` check of stage `j`. -/
def tvPVRow0 (M : ℕ) (x : Fin M → Bool) (p : TVParams) (j : ℕ) : Bool :=
  decide (readFinBE x p.jBlkBits (tvRecBase p j) < p.D + 1 ∧
    readFinBE x p.tPosBits (tvRecBase p j + p.jBlkBits) < p.wT + p.wH)

/-- The first `tN` trial checks of stage `j`. -/
def tvPVTrials (M : ℕ) (x : Fin M → Bool) (p : TVParams) (j tN : ℕ) : Bool :=
  (List.range tN).all fun t => decide ((tvTrial M x p j t).1 ≠ 0)

/-- The first `jN` stage checks. -/
def tvPVPref (M : ℕ) (x : Fin M → Bool) (p : TVParams) (jN : ℕ) : Bool :=
  (List.range jN).all fun j => tvPVRow0 M x p j && tvPVTrials M x p j p.T

/-- Accumulator value inside stage `j` after `t` trials. -/
def tvPVInner (M : ℕ) (x : Fin M → Bool) (p : TVParams) (j t : ℕ) : Bool :=
  tvPVPref M x p j && tvPVRow0 M x p j && tvPVTrials M x p j t

/-- `0/1` encoding of a `Bool`. -/
def tvPVB (b : Bool) : ℕ := if b then 1 else 0

theorem tvParamsValid_eq_pref (M : ℕ) (x : Fin M → Bool) (p : TVParams) :
    tvParamsValid M x p = tvPVPref M x p p.J := rfl

theorem tvPVPref_zero (M : ℕ) (x : Fin M → Bool) (p : TVParams) : tvPVPref M x p 0 = true := by
  simp [tvPVPref]

theorem tvPVB_le (b : Bool) : tvPVB b ≤ 1 := by
  cases b <;> simp [tvPVB]

theorem tvPVB_mul (b : Bool) (q : Prop) [Decidable q] :
    tvPVB b * (if q then 1 else 0) = tvPVB (b && decide q) := by
  cases b <;> by_cases hq : q <;> simp [tvPVB, hq]

theorem tvPVB_mul_pos (b : Bool) (r : ℕ) :
    tvPVB b * (if 0 < r then 1 else 0) = tvPVB (b && decide (r ≠ 0)) := by
  cases b <;> by_cases hr : r = 0 <;> simp [tvPVB, hr, Nat.pos_iff_ne_zero]

theorem tvPVInner_zero (M : ℕ) (x : Fin M → Bool) (j : ℕ) :
    ((tvPVPref M x (tvParams M) j &&
        decide (readFinBE x (tvParams M).jBlkBits (tvRecBase (tvParams M) j) <
          (tvParams M).D + 1)) &&
      decide (readFinBE x (tvParams M).tPosBits
        (tvRecBase (tvParams M) j + (tvParams M).jBlkBits) < (tvParams M).rPrefLen)) =
      tvPVInner M x (tvParams M) j 0 := by
  simp only [tvPVInner, tvPVRow0, tvPVTrials, List.range_zero, List.all_nil, Bool.and_true,
    Bool.decide_and, Bool.and_assoc]
  rfl

theorem tvPVInner_succ (M : ℕ) (x : Fin M → Bool) (p : TVParams) (j t : ℕ) :
    tvPVInner M x p j (t + 1) = (tvPVInner M x p j t && decide ((tvTrial M x p j t).1 ≠ 0)) := by
  simp only [tvPVInner, tvPVTrials, List.range_succ, List.all_append, List.all_cons,
    List.all_nil, Bool.and_true, Bool.and_assoc]

theorem tvPVInner_last (M : ℕ) (x : Fin M → Bool) (p : TVParams) (j : ℕ) :
    tvPVInner M x p j p.T = tvPVPref M x p (j + 1) := by
  simp only [tvPVInner, tvPVPref, List.range_succ, List.all_append, List.all_cons,
    List.all_nil, Bool.and_true, Bool.and_assoc]

/-! #### Parameter facts -/

theorem tvPV_recBits_eq (M : ℕ) : (tvParams M).recBits =
    (tvParams M).jBlkBits + (tvParams M).tPosBits + 1 + (tvParams M).rPrefLen +
      (tvParams M).a * (tvParams M).Q + (tvParams M).densBits +
      (tvParams M).T * (tvParams M).trialBits := rfl

theorem tvPV_trialBits_eq (M : ℕ) :
    (tvParams M).trialBits = (2 * (tvParams M).b + 2) * (tvParams M).m := rfl

theorem tvPV_T_ge (M : ℕ) : 2 ≤ (tvParams M).T := Nat.le_add_left _ _

theorem tvPV_m_le_trial (M : ℕ) : (tvParams M).m ≤ (tvParams M).trialBits := by
  rw [tvPV_trialBits_eq]; exact Nat.le_mul_of_pos_left _ (by omega)

theorem tvPV_trial_le (M : ℕ) :
    (tvParams M).trialBits ≤ (tvParams M).T * (tvParams M).trialBits :=
  Nat.le_mul_of_pos_left _ (by have := tvPV_T_ge M; omega)

/-- `tvT0 j + T * trialBits = tvRecBase j + recBits`. -/
theorem tvPV_t0_eq (M j : ℕ) : tvT0 (tvParams M) j + (tvParams M).T * (tvParams M).trialBits =
    tvRecBase (tvParams M) j + (tvParams M).recBits := by
  have h := tvPV_recBits_eq M
  unfold tvT0 tvD0 tvA0 tvCOff
  omega

theorem tvPV_recBase_succ (p : TVParams) (j : ℕ) :
    tvRecBase p (j + 1) = tvRecBase p j + p.recBits := by
  unfold tvRecBase; rw [Nat.succ_mul]; omega

/-- Length bounds under `tvValid`: every field read has `len ≤ M`. -/
theorem tvPV_lens_le {M : ℕ} (hv : tvValid M (tvParams M)) :
    (tvParams M).jBlkBits + (tvParams M).tPosBits ≤ (tvParams M).recBits ∧
    (tvParams M).T * (tvParams M).trialBits ≤ (tvParams M).recBits ∧
    (tvParams M).recBits ≤ M ∧ (tvParams M).m ≤ M ∧ (tvParams M).T ≤ M ∧
    (tvParams M).J ≤ M ∧ 1 + (tvParams M).n ≤ M := by
  have h := tvPV_recBits_eq M
  have hr := tvValid_recBits_le hv
  have h1 := tvPV_m_le_trial M
  have h2 := tvPV_trial_le M
  have hm : 1 ≤ (tvParams M).m := hv.2.1
  have h3 : (tvParams M).T ≤ (tvParams M).T * (tvParams M).trialBits :=
    Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨by omega, by omega, hr, by omega, by omega, tvValid_J_le hv, hv.pay⟩

/-- Word-width bounds: `2 ^ len < 2 ^ W` for the three read lengths and `D + 1 < 2 ^ W`. -/
theorem tvPV_widths {cfg : MiniCfg} (hW : TVWidthOk cfg) :
    2 ^ (tvParams cfg.M).jBlkBits < 2 ^ cfg.W ∧ 2 ^ (tvParams cfg.M).tPosBits < 2 ^ cfg.W ∧
    2 ^ (tvParams cfg.M).m < 2 ^ cfg.W ∧ (tvParams cfg.M).D + 1 < 2 ^ cfg.W := by
  have hP := hW.hPoly
  have h18 : (262144 : ℕ) ≤ (cfg.M + 2) ^ 18 :=
    calc (262144 : ℕ) = 2 ^ 18 := by norm_num
      _ ≤ (cfg.M + 2) ^ 18 := Nat.pow_le_pow_left (by omega) 18
  have h19 : (524288 : ℕ) ≤ (cfg.M + 2) ^ 19 :=
    calc (524288 : ℕ) = 2 ^ 19 := by norm_num
      _ ≤ (cfg.M + 2) ^ 19 := Nat.pow_le_pow_left (by omega) 19
  have hA : (cfg.M + 2) ^ 2 * 262144 ≤ (cfg.M + 2) ^ 20 := by
    rw [show (cfg.M + 2) ^ 20 = (cfg.M + 2) ^ 2 * (cfg.M + 2) ^ 18 by rw [← pow_add]]
    exact Nat.mul_le_mul_left _ h18
  have hB : (cfg.M + 2) * 524288 ≤ (cfg.M + 2) ^ 20 := by
    rw [show (cfg.M + 2) ^ 20 = (cfg.M + 2) * (cfg.M + 2) ^ 19 by rw [pow_succ']]
    exact Nat.mul_le_mul_left _ h19
  have hsq : 1 ≤ (cfg.M + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := CoreSubroutines.two_pow_clog_lt_two_mul (n := (cfg.M + 2) ^ 2 + 2) (by omega)
    change 2 ^ Nat.clog 2 ((cfg.M + 2) ^ 2 + 2) < 2 ^ cfg.W
    omega
  · have hL := CoreSubroutines.two_pow_clog_lt_two_mul (n := cfg.M + 2) (by omega)
    have hL2 : Nat.clog 2 (cfg.M + 2) < 2 ^ Nat.clog 2 (cfg.M + 2) := Nat.lt_two_pow_self
    have h1 := CoreSubroutines.two_pow_clog_lt_two_mul
      (n := 32 * Nat.clog 2 (cfg.M + 2) + (2 * (40 * Nat.clog 2 (cfg.M + 2)) + 1) + 2)
      (by omega)
    change 2 ^ Nat.clog 2 (32 * Nat.clog 2 (cfg.M + 2) +
      (2 * (40 * Nat.clog 2 (cfg.M + 2)) + 1) + 2) < 2 ^ cfg.W
    omega
  · have h := hW.hIrred
    exact Nat.pow_lt_pow_right (by norm_num)
      (by change 40 * Nat.clog 2 (cfg.M + 2) < cfg.W; omega)
  · change (cfg.M + 2) ^ 2 + 1 < 2 ^ cfg.W
    omega

/-! #### Memory / time budgets -/

/-- Memory unit: bounds the growth of any single statement (including one `readBEData`). -/
def tvPVU (M : ℕ) : ℕ := 140 * M + 1000

/-- Time unit: bounds the cost of any single statement (including one `readBEData`). -/
def tvPVTu (M : ℕ) : ℕ := 80 * M + 300

/-- Memory of one outer iteration: `8` statements, `T` inner iterations of `5`, `j++`, slack. -/
def tvPVRowMem (M : ℕ) : ℕ := (tvParams M).T * (5 * tvPVU M) + 10 * tvPVU M

/-- Memory offset at the head of outer iteration `j`. -/
def tvPVG (M j : ℕ) : ℕ := 3 * tvPVU M + j * tvPVRowMem M

/-- Total body memory. -/
def tvPVBodyB (M : ℕ) : ℕ := 5 * tvPVU M + (tvParams M).J * tvPVRowMem M

def tvPVInnerT (M : ℕ) : ℕ := ((tvParams M).T + 1) * (5 * tvPVTu M)

def tvPVRowT (M : ℕ) : ℕ := 8 * tvPVTu M + tvPVInnerT M

def tvPVBodyT (M : ℕ) : ℕ := 4 * tvPVTu M + ((tvParams M).J + 1) * (tvPVRowT M + tvPVTu M)

/-- `MEM` of `tvParamsValidCode`. -/
def tvParamsValidMem (M : ℕ) : ℕ := 3000 * (M + 2) ^ 3

/-- `TIME` of `tvParamsValidCode`. -/
def tvParamsValidTime (M : ℕ) : ℕ := 1000 * (M + 2) ^ 3

theorem tvPV_mem_aux (M J T U B : ℕ) (hJ : J ≤ M) (hT : T ≤ M)
    (hpoly : 25 + (5 * U + M * (M * (5 * U) + 10 * U)) ≤ B) :
    25 + (5 * U + J * (T * (5 * U) + 10 * U)) ≤ B := by
  have h1 : J * (T * (5 * U) + 10 * U) ≤ M * (M * (5 * U) + 10 * U) :=
    Nat.mul_le_mul hJ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hT) _)
  omega

theorem tvPV_mem_le {M : ℕ} (hJ : (tvParams M).J ≤ M) (hT : (tvParams M).T ≤ M) :
    25 + tvPVBodyB M ≤ tvParamsValidMem M := by
  unfold tvPVBodyB tvPVRowMem tvParamsValidMem tvPVU
  exact tvPV_mem_aux M _ _ (140 * M + 1000) _ hJ hT (by ring_nf; omega)

theorem tvPV_time_aux (M J T X B : ℕ) (hJ : J ≤ M) (hT : T ≤ M)
    (hpoly : 8 + (4 * X + (M + 1) * (8 * X + (M + 1) * (5 * X) + X)) ≤ B) :
    8 + (4 * X + (J + 1) * (8 * X + (T + 1) * (5 * X) + X)) ≤ B := by
  have h1 : (T + 1) * (5 * X) ≤ (M + 1) * (5 * X) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (J + 1) * (8 * X + (T + 1) * (5 * X) + X) ≤
      (M + 1) * (8 * X + (M + 1) * (5 * X) + X) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

theorem tvPV_time_le {M : ℕ} (hJ : (tvParams M).J ≤ M) (hT : (tvParams M).T ≤ M) :
    8 + tvPVBodyT M ≤ tvParamsValidTime M := by
  unfold tvPVBodyT tvPVRowT tvPVInnerT tvParamsValidTime tvPVTu
  exact tvPV_time_aux M _ _ (80 * M + 300) _ hJ hT (by ring_nf; omega)

/-- Row budget: everything an outer iteration `j < J` allocates fits in `tvPVBodyB`. -/
theorem tvPV_row_le {M j : ℕ} (hj : j < (tvParams M).J) :
    tvPVG M j + tvPVRowMem M + 2 * tvPVU M ≤ tvPVBodyB M := by
  have h := Nat.mul_le_mul_right (tvPVRowMem M) (show j + 1 ≤ (tvParams M).J by omega)
  rw [Nat.succ_mul] at h
  unfold tvPVG tvPVBodyB
  omega


/-! #### Frame context and generic statement lemmas -/

/-- Everything fixed while `tvPVBody` runs. -/
structure TVPVCtx where
  cfg : MiniCfg
  dataBits : ℕ → Bool
  witBits : ℕ → Bool
  Mut : ℕ → Prop
  vs : List ℕ
  cs : List ℕ
  fp : ℕ
  orig : MiniState
  s0 : MiniState
  P : ℕ

structure TVPVHyps (c : TVPVCtx) : Prop where
  hm : TVParamsMemOk c.cfg c.orig.mem c.P (tvParams c.cfg.M)
  hv : tvValid c.cfg.M (tvParams c.cfg.M)
  hW : TVWidthOk c.cfg
  horigFp : c.orig.mem.length + 2 = c.fp
  hBound : ∀ a, c.Mut a → c.cfg.minAddr ≤ a ∧ a < c.fp
  hfr0 : MemFrame c.cfg.M (fun _ => False) c.orig c.s0
  hMax : c.s0.mem.length + tvPVBodyB c.cfg.M ≤ c.cfg.maxMem

/-- Frame invariant of `tvPVBody` with locals `env` and memory growth `≤ Δ`. -/
abbrev TVPVSt (c : TVPVCtx) (env : Fin 7 → ℕ) (Δ : ℕ) (s : MiniState) : Prop :=
  FrameInv c.cfg c.Mut c.dataBits c.witBits c.fp 7 c.s0 env c.vs c.cs Δ s

def tvPVEnv (P acc j t base off r : ℕ) : Fin 7 → ℕ
  | ⟨0, _⟩ => P
  | ⟨1, _⟩ => acc
  | ⟨2, _⟩ => j
  | ⟨3, _⟩ => t
  | ⟨4, _⟩ => base
  | ⟨5, _⟩ => off
  | _ => r

theorem tvPVEnv_upd {P acc j t base off r v : ℕ} :
    Function.update (tvPVEnv P acc j t base off r) (1 : Fin 7) v =
      tvPVEnv P v j t base off r ∧
    Function.update (tvPVEnv P acc j t base off r) (2 : Fin 7) v =
      tvPVEnv P acc v t base off r ∧
    Function.update (tvPVEnv P acc j t base off r) (3 : Fin 7) v =
      tvPVEnv P acc j v base off r ∧
    Function.update (tvPVEnv P acc j t base off r) (4 : Fin 7) v =
      tvPVEnv P acc j t v off r ∧
    Function.update (tvPVEnv P acc j t base off r) (5 : Fin 7) v =
      tvPVEnv P acc j t base v r ∧
    Function.update (tvPVEnv P acc j t base off r) (6 : Fin 7) v =
      tvPVEnv P acc j t base off v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (funext k; fin_cases k <;> rfl)

/-- Locals inside stage `j` after `t` trials. -/
abbrev tvPVInEnv (c : TVPVCtx) (j t r : ℕ) : Fin 7 → ℕ :=
  tvPVEnv c.P (tvPVB (tvPVInner c.cfg.M (tvx c.cfg c.dataBits) (tvParams c.cfg.M) j t)) j t
    (tvRecBase (tvParams c.cfg.M) (j + 1))
    (tvT0 (tvParams c.cfg.M) j + t * (tvParams c.cfg.M).trialBits) r

/-- Locals at the head of stage `j`. -/
abbrev tvPVOutEnv (c : TVPVCtx) (j t off r : ℕ) : Fin 7 → ℕ :=
  tvPVEnv c.P (tvPVB (tvPVPref c.cfg.M (tvx c.cfg c.dataBits) (tvParams c.cfg.M) j)) j t
    (tvRecBase (tvParams c.cfg.M) j) off r

theorem tvPV_one_lt (cfg : MiniCfg) : 1 < 2 ^ cfg.W :=
  lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)

theorem tvPV_memOk {c : TVPVCtx} (hc : TVPVHyps c) {env : Fin 7 → ℕ} {Δ : ℕ} {s : MiniState}
    (hf : TVPVSt c env Δ s) : TVParamsMemOk c.cfg s.mem c.P (tvParams c.cfg.M) := by
  refine ⟨hc.hm.1, fun i hi => ?_⟩
  obtain ⟨hlt, hne, hv⟩ := hc.hm.2 i hi
  have hlt0 : c.P + i < c.s0.mem.length := lt_of_lt_of_le hlt hc.hfr0.1
  have h0 := hc.hfr0.2 (c.P + i) hlt (fun h => h) hne
  have h1 := hf.2.1.2 (c.P + i) hlt0 (by have := hc.horigFp; omega) hne
  refine ⟨lt_of_lt_of_le hlt0 hf.2.1.1, hne, ?_⟩
  rw [List.getD_eq_getElem?_getD, h1, h0, ← List.getD_eq_getElem?_getD]
  exact hv

theorem tvPV_slotEq (p : TVParams) :
    p.slot 0 = p.n ∧ p.slot 3 = p.m ∧ p.slot 9 = p.J ∧ p.slot 10 = p.D ∧
    p.slot 15 = p.jBlkBits ∧ p.slot 16 = p.tPosBits ∧ p.slot 17 = p.rPrefLen ∧
    p.slot 20 = p.T ∧ p.slot 22 = p.trialBits ∧ p.slot 23 = p.recBits :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tvPV_slot {c : TVPVCtx} (hc : TVPVHyps c) {acc j t base off r Δ : ℕ} {s : MiniState}
    (hf : TVPVSt c (tvPVEnv c.P acc j t base off r) Δ s) {i v : ℕ} (hi : i < tvSlots)
    (hv : (tvParams c.cfg.M).slot i = v) :
    (slotE (0 : Fin 7) i).safe c.cfg c.witBits s.mem (tvPVEnv c.P acc j t base off r) ∧
    (slotE (0 : Fin 7) i).eval c.cfg c.witBits s.mem (tvPVEnv c.P acc j t base off r) = v :=
  have h := slotE_eval_safe (witBits := c.witBits) (iP := (0 : Fin 7)) rfl (tvPV_memOk hc hf) hi
  ⟨h.2, h.1.trans hv⟩

theorem tvPV_var_ok {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ}
    {env : Fin K → ℕ} (i : Fin K) :
    (MiniExpr.var i).safe cfg witBits mem env ∧ (MiniExpr.var i).eval cfg witBits mem env = env i :=
  ⟨trivial, rfl⟩

theorem tvPV_var_eq {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ}
    {env : Fin K → ℕ} (i : Fin K) {v : ℕ} (h : env i = v) :
    (MiniExpr.var i).safe cfg witBits mem env ∧ (MiniExpr.var i).eval cfg witBits mem env = v :=
  ⟨trivial, h⟩

theorem tvPV_const_ok {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ}
    {env : Fin K → ℕ} {n : ℕ} (h : n < 2 ^ cfg.W) :
    (MiniExpr.const n).safe cfg witBits mem env ∧
      (MiniExpr.const n).eval cfg witBits mem env = n :=
  ⟨h, rfl⟩

theorem tvPV_bin_ok {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ}
    {env : Fin K → ℕ} {op : MiniOp} {e1 e2 : MiniExpr K} {v1 v2 : ℕ} (hop : isMiniBinOp op)
    (h1 : e1.safe cfg witBits mem env ∧ e1.eval cfg witBits mem env = v1)
    (h2 : e2.safe cfg witBits mem env ∧ e2.eval cfg witBits mem env = v2)
    (hs : MiniBinSafe op cfg.W v1 v2) :
    (MiniExpr.bin op e1 e2).safe cfg witBits mem env ∧
      (MiniExpr.bin op e1 e2).eval cfg witBits mem env = miniBinEval op v1 v2 := by
  refine ⟨⟨hop, h1.1, h2.1, ?_⟩, ?_⟩
  · rw [h1.2, h2.2]; exact hs
  · simp only [MiniExpr.eval, h1.2, h2.2]

theorem tvPV_acc_lt {W : ℕ} (hW : 1 < 2 ^ W) (b : Bool) (q : Prop) [Decidable q] :
    tvPVB b * (if q then 1 else 0) < 2 ^ W := by
  rw [tvPVB_mul]; have := tvPVB_le (b && decide q); omega

theorem tvPV_st_mono {c : TVPVCtx} {env : Fin 7 → ℕ} {Δ Δ' : ℕ} {s : MiniState}
    (hf : TVPVSt c env Δ s) (h : Δ ≤ Δ') : TVPVSt c env Δ' s :=
  ⟨hf.1, hf.2.1, by have := hf.2.2; omega⟩

theorem tvPV_st_cond {c : TVPVCtx} {env : Fin 7 → ℕ} {Δ k : ℕ} {s s1 : MiniState}
    (hf : TVPVSt c env Δ s) (hfr : MemFrame c.cfg.M (fun _ => False) s s1)
    (hml : s1.mem.length ≤ s.mem.length + k)
    (hf1 : MiniFrameOk c.cfg c.Mut c.dataBits c.witBits s1 c.fp 7 env [] c.vs c.cs) :
    TVPVSt c env (Δ + k) s1 :=
  ⟨hf1, memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩

theorem tvPV_fit {c : TVPVCtx} (hc : TVPVHyps c) {env : Fin 7 → ℕ} {Δ : ℕ} {s : MiniState}
    (hf : TVPVSt c env Δ s) (hΔ : Δ + tvPVU c.cfg.M ≤ tvPVBodyB c.cfg.M) :
    s.mem.length + tvPVU c.cfg.M ≤ c.cfg.maxMem := by
  have := hf.2.2; have := hc.hMax; omega

theorem tvPV_ex {lib blk : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {α : Type} {P : α → MiniState → Prop} {Q : MiniState → Prop} {cost : ℕ}
    (h : ∀ a, MiniStateOk lib blk cfg dataBits witBits (P a) Q cost) :
    MiniStateOk lib blk cfg dataBits witBits (fun s => ∃ a, P a s) Q cost := by
  intro code hext off ms b rem hcl hrel hlen hpc hp hcont
  obtain ⟨a, ha⟩ := hp
  exact h a hext hcl hrel hlen hpc ha hcont

theorem tvPV_post {lib blk : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {P Q Q' : MiniState → Prop} {k k' : ℕ}
    (h : MiniStateOk lib blk cfg dataBits witBits P Q k) (hQ : ∀ s, Q s → Q' s) (hk : k ≤ k') :
    MiniStateOk lib blk cfg dataBits witBits P Q' k' :=
  miniStateOk_mono (fun _ h => h) hQ hk h

theorem tvPV_loopConv {lib blk : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {Inv Post P : MiniState → Prop} {Cost : MiniState → ℕ} {k : ℕ}
    (hW : MiniExecBlockOk lib blk cfg dataBits witBits Inv (fun _ s' => Post s') Cost)
    (hP : ∀ s, P s → Inv s) (hk : ∀ s, P s → Cost s ≤ k) :
    MiniStateOk lib blk cfg dataBits witBits P Post k :=
  miniExecBlockOk_mono hP (fun _ _ _ h => h) hk hW

theorem tvPV_execMono {lib blk : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {Pre Pre' : MiniState → Prop} {Post Post' : MiniState → MiniState → Prop}
    {Cost Cost' : MiniState → ℕ}
    (hOk : MiniExecBlockOk lib blk cfg dataBits witBits Pre Post Cost)
    (hPre : ∀ s, Pre' s → Pre s) (hPost : ∀ s s', Pre' s → Post s s' → Post' s s')
    (hCost : ∀ s, Pre' s → Cost s ≤ Cost' s) :
    MiniExecBlockOk lib blk cfg dataBits witBits Pre' Post' Cost' :=
  miniExecBlockOk_mono hPre hPost hCost hOk

theorem tvPV_lt_eval (a b : ℕ) : miniBinEval .lt a b = if a < b then 1 else 0 := rfl

theorem tvPVU_ge (M : ℕ) : 1000 ≤ tvPVU M := by unfold tvPVU; omega

theorem tvPVTu_ge (M : ℕ) : 300 ≤ tvPVTu M := by unfold tvPVTu; omega

/-- `local i := e` inside `tvPVBody`, normalized to one memory / time unit. -/
theorem tvPV_set {lib : List MiniInstr} {c : TVPVCtx} (hc : TVPVHyps c) {i : Fin 7}
    {e : MiniExpr 7} {env env' : Fin 7 → ℕ} {Δ Δ' v : ℕ}
    (hcost : e.memCost ≤ 500) (htime : e.timeCost ≤ 100)
    (hΔ : Δ + tvPVU c.cfg.M ≤ tvPVBodyB c.cfg.M) (hΔ' : Δ + tvPVU c.cfg.M ≤ Δ')
    (henv : Function.update env i v = env')
    (hpre : ∀ s, TVPVSt c env Δ s →
      e.safe c.cfg c.witBits s.mem env ∧ e.eval c.cfg c.witBits s.mem env = v) :
    MiniStateOk lib (tvPVSet i e) c.cfg c.dataBits c.witBits (TVPVSt c env Δ) (TVPVSt c env' Δ')
      (tvPVTu c.cfg.M) :=
  miniStateOk_mono (fun _ h => h) (fun _ h => h) (by unfold tvPVTu; omega)
    (miniStateOk_setVar (Mut := c.Mut) (fp := c.fp) (K := 7) (s0 := c.s0) (vs := c.vs)
      (cs := c.cs) (i := i) (e := e) (envOf := fun _ => env) (Δ := Δ)
      (P := TVPVSt c env Δ) (Q := TVPVSt c env' Δ')
      (fun s hs => ⟨hs, (hpre s hs).1, by
        have := tvPV_fit hc hs hΔ; unfold tvPVU at this; omega⟩)
      (fun s s' hs hf' _ => by
        rw [(hpre s hs).2, henv] at hf'
        exact tvPV_st_mono hf' (by unfold tvPVU at hΔ'; omega)))

/-- `r := readBEData(len, off, 0, M)` inside `tvPVBody`, normalized to one unit. -/
theorem tvPV_call {lib : List MiniInstr} {c : TVPVCtx} (hc : TVPVHyps c)
    (hC : CoreSpecs lib coreOffs c.cfg c.dataBits c.witBits)
    {argEs : List (MiniExpr 7)} {env env' : Fin 7 → ℕ} {Δ Δ' len off : ℕ}
    (hcost : argsMemCost argEs ≤ 500) (htime : argsTimeCost argEs ≤ 100)
    (hΔ : Δ + tvPVU c.cfg.M ≤ tvPVBodyB c.cfg.M) (hΔ' : Δ + tvPVU c.cfg.M ≤ Δ')
    (hlen : len ≤ c.cfg.M) (hlenW : 2 ^ len < 2 ^ c.cfg.W) (hoff : off + len ≤ c.cfg.M)
    (henv : Function.update env 6 (readFinBE (tvx c.cfg c.dataBits) len off) = env')
    (hpre : ∀ s, TVPVSt c env Δ s → argsSafe c.cfg c.witBits s.mem env argEs ∧
      evalArgs c.cfg c.witBits s.mem env argEs = [len, off, 0, c.cfg.M]) :
    MiniStateOk lib (tvPVCallB argEs) c.cfg c.dataBits c.witBits (TVPVSt c env Δ)
      (TVPVSt c env' Δ') (tvPVTu c.cfg.M) :=
  have hMW := c.cfg.hMW
  miniStateOk_mono (c' := tvPVTu c.cfg.M) (fun _ h => h) (fun _ h => h)
    (by unfold tvPVTu; omega)
    (miniStateOk_callSet (Mut := c.Mut) (fp := c.fp) (K := 7) (s0 := c.s0) (vs := c.vs)
      (cs := c.cs) (i := 6) (argEs := argEs) (envOf := fun _ => env) (Δ := Δ)
      (P := TVPVSt c env Δ) (Q := TVPVSt c env' Δ')
      (maxExtra := 140 * c.cfg.M + 226) (maxTime := 80 * c.cfg.M + 126)
      hC.specReadBEData
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
      (fun s hs => by
        obtain ⟨hsafe, hev⟩ := hpre s hs
        have hfit := tvPV_fit hc hs hΔ
        unfold tvPVU at hfit
        dsimp only
        rw [hev]
        refine ⟨hs, hsafe, ⟨len, off, 0, c.cfg.M, rfl, hlenW, by omega, by omega, by omega⟩,
          ?_, ?_, ?_⟩
        · change 6 + 4 + 14 * 4 + (len * 140 + 160) ≤ 140 * c.cfg.M + 226
          omega
        · change 2 + 6 * 4 + (20 + (len + 1) * 80) ≤ 80 * c.cfg.M + 126
          omega
        · change s.mem.length + argsMemCost argEs + (6 + 4 + 14 * 4 + (len * 140 + 160)) + 20 ≤
            c.cfg.maxMem
          omega)
      (fun s s' rv hs hf' _ hpost => by
        obtain ⟨_, hev⟩ := hpre s hs
        obtain ⟨len', off', base', lim', hargs, hres⟩ := hpost
        rw [hev] at hargs
        simp only [List.cons.injEq, and_true] at hargs hres
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hargs
        rw [hres, ← readFinBE_tvx, henv] at hf'
        exact tvPV_st_mono hf' (by unfold tvPVU at hΔ'; omega)))

/-! #### Inner loop over trials `t < T` -/

/-- The trial value read in iteration `t` of stage `j`. -/
abbrev tvPVTr (c : TVPVCtx) (j t : ℕ) : ℕ :=
  readFinBE (tvx c.cfg c.dataBits) (tvParams c.cfg.M).m
    (tvT0 (tvParams c.cfg.M) j + t * (tvParams c.cfg.M).trialBits)

theorem tvPV_condIn_ok {c : TVPVCtx} (hc : TVPVHyps c) {acc j t base off r Δ : ℕ}
    {s : MiniState} (hf : TVPVSt c (tvPVEnv c.P acc j t base off r) Δ s) :
    tvPVCondIn.safe c.cfg c.witBits s.mem (tvPVEnv c.P acc j t base off r) ∧
    tvPVCondIn.eval c.cfg c.witBits s.mem (tvPVEnv c.P acc j t base off r) =
      miniBinEval .lt t (tvParams c.cfg.M).T :=
  tvPV_bin_ok isMiniBinOp_lt (tvPV_var_eq 3 (v := t) rfl)
    (tvPV_slot hc hf (i := 20) (by decide) (tvPV_slotEq _).2.2.2.2.2.2.2.1) trivial

theorem tvPV_condOut_ok {c : TVPVCtx} (hc : TVPVHyps c) {acc j t base off r Δ : ℕ}
    {s : MiniState} (hf : TVPVSt c (tvPVEnv c.P acc j t base off r) Δ s) :
    tvPVCondOut.safe c.cfg c.witBits s.mem (tvPVEnv c.P acc j t base off r) ∧
    tvPVCondOut.eval c.cfg c.witBits s.mem (tvPVEnv c.P acc j t base off r) =
      miniBinEval .lt j (tvParams c.cfg.M).J :=
  tvPV_bin_ok isMiniBinOp_lt (tvPV_var_eq 2 (v := j) rfl)
    (tvPV_slot hc hf (i := 9) (by decide) (tvPV_slotEq _).2.2.1) trivial

/-- One trial: `r := read(m, off)`, `acc := acc * (0 < r)`, `off += trialBits`, `t++`. -/
theorem tvPV_innerBody_ok {lib : List MiniInstr} {c : TVPVCtx} (hc : TVPVHyps c)
    (hC : CoreSpecs lib coreOffs c.cfg c.dataBits c.witBits) {j t r : ℕ}
    (hj : j < (tvParams c.cfg.M).J) (ht : t < (tvParams c.cfg.M).T) :
    MiniStateOk lib tvPVInnerBody c.cfg c.dataBits c.witBits
      (TVPVSt c (tvPVInEnv c j t r)
        (tvPVG c.cfg.M j + 8 * tvPVU c.cfg.M + t * (5 * tvPVU c.cfg.M) + tvPVU c.cfg.M))
      (fun s => ∃ r', TVPVSt c (tvPVInEnv c j (t + 1) r')
        (tvPVG c.cfg.M j + 8 * tvPVU c.cfg.M + (t + 1) * (5 * tvPVU c.cfg.M)) s)
      (4 * tvPVTu c.cfg.M) := by
  obtain ⟨_, _, _, hL4, _, _, _⟩ := tvPV_lens_le hc.hv
  have hWd := tvPV_widths hc.hW
  have hend := tvValid_recEnd_le hc.hv hj
  have ht0 := tvPV_t0_eq c.cfg.M j
  have hmt := tvPV_m_le_trial c.cfg.M
  have hst := Nat.mul_le_mul_right (tvParams c.cfg.M).trialBits (Nat.succ_le_of_lt ht)
  have hsV := Nat.mul_le_mul_right (5 * tvPVU c.cfg.M) (Nat.succ_le_of_lt ht)
  have hsc : (t + 1) * (5 * tvPVU c.cfg.M) = t * (5 * tvPVU c.cfg.M) + 5 * tvPVU c.cfg.M :=
    Nat.succ_mul _ _
  have hrow := tvPV_row_le (M := c.cfg.M) hj
  have hMW := c.cfg.hMW
  have h1W := tvPV_one_lt c.cfg
  have hTM := (tvPV_lens_le hc.hv).2.2.2.2.1
  rw [Nat.succ_mul] at hst hsV
  unfold tvPVRowMem at hrow
  have s1 : MiniStateOk lib (tvPVCallB tvPVArgs3) c.cfg c.dataBits c.witBits _ _ _ :=
    tvPV_call (lib := lib) hc hC (argEs := tvPVArgs3) (env := tvPVInEnv c j t r)
    (env' := tvPVInEnv c j t (tvPVTr c j t))
    (Δ := tvPVG c.cfg.M j + 8 * tvPVU c.cfg.M + t * (5 * tvPVU c.cfg.M) + tvPVU c.cfg.M)
    (Δ' := tvPVG c.cfg.M j + 8 * tvPVU c.cfg.M + t * (5 * tvPVU c.cfg.M) + 2 * tvPVU c.cfg.M)
    (len := (tvParams c.cfg.M).m)
    (off := tvT0 (tvParams c.cfg.M) j + t * (tvParams c.cfg.M).trialBits)
    (by decide) (by decide) (by omega) (by omega) hL4 hWd.2.2.1 (by omega)
    tvPVEnv_upd.2.2.2.2.2 (fun s hs => by
      have h3 := tvPV_slot hc hs (i := 3) (by decide) (tvPV_slotEq _).2.1
      refine ⟨⟨h3.1, trivial, Nat.two_pow_pos _, trivial, trivial⟩, ?_⟩
      rw [show evalArgs c.cfg c.witBits s.mem (tvPVInEnv c j t r) tvPVArgs3 =
        [(slotE (0 : Fin 7) 3).eval c.cfg c.witBits s.mem (tvPVInEnv c j t r),
          tvT0 (tvParams c.cfg.M) j + t * (tvParams c.cfg.M).trialBits, 0, c.cfg.M] from rfl,
        h3.2])
  have s2 : MiniStateOk lib (tvPVSet 1 tvPVAcc3E) c.cfg c.dataBits c.witBits _ _ _ :=
    tvPV_set (lib := lib) hc (i := 1) (e := tvPVAcc3E)
    (env := tvPVInEnv c j t (tvPVTr c j t))
    (env' := tvPVEnv c.P (tvPVB (tvPVInner c.cfg.M (tvx c.cfg c.dataBits) (tvParams c.cfg.M) j
      (t + 1))) j t (tvRecBase (tvParams c.cfg.M) (j + 1))
      (tvT0 (tvParams c.cfg.M) j + t * (tvParams c.cfg.M).trialBits) (tvPVTr c j t))
    (Δ := tvPVG c.cfg.M j + 8 * tvPVU c.cfg.M + t * (5 * tvPVU c.cfg.M) + 2 * tvPVU c.cfg.M)
    (Δ' := tvPVG c.cfg.M j + 8 * tvPVU c.cfg.M + t * (5 * tvPVU c.cfg.M) + 3 * tvPVU c.cfg.M)
    (v := tvPVB (tvPVInner c.cfg.M (tvx c.cfg c.dataBits) (tvParams c.cfg.M) j (t + 1)))
    (by decide) (by decide) (by omega) (by omega) tvPVEnv_upd.1 (fun s _ => by
      have h := tvPV_bin_ok (cfg := c.cfg) (witBits := c.witBits) (mem := s.mem)
        (env := tvPVInEnv c j t (tvPVTr c j t)) isMiniBinOp_mul (tvPV_var_ok 1)
        (tvPV_bin_ok isMiniBinOp_lt (tvPV_const_ok (Nat.two_pow_pos _)) (tvPV_var_ok 6) trivial)
        (by
          change tvPVB _ * (if 0 < tvPVTr c j t then 1 else 0) < 2 ^ c.cfg.W
          exact tvPV_acc_lt h1W _ _)
      refine ⟨h.1, h.2.trans ?_⟩
      change tvPVB _ * (if 0 < tvPVTr c j t then 1 else 0) = _
      rw [tvPVB_mul_pos, tvPVInner_succ]
      rfl)
  have s3 : MiniStateOk lib (tvPVSet 5 tvPVOffIncE) c.cfg c.dataBits c.witBits _ _ _ :=
    tvPV_set (lib := lib) hc (i := 5) (e := tvPVOffIncE)
    (env := tvPVEnv c.P (tvPVB (tvPVInner c.cfg.M (tvx c.cfg c.dataBits) (tvParams c.cfg.M) j
      (t + 1))) j t (tvRecBase (tvParams c.cfg.M) (j + 1))
      (tvT0 (tvParams c.cfg.M) j + t * (tvParams c.cfg.M).trialBits) (tvPVTr c j t))
    (env' := tvPVEnv c.P (tvPVB (tvPVInner c.cfg.M (tvx c.cfg c.dataBits) (tvParams c.cfg.M) j
      (t + 1))) j t (tvRecBase (tvParams c.cfg.M) (j + 1))
      (tvT0 (tvParams c.cfg.M) j + (t + 1) * (tvParams c.cfg.M).trialBits) (tvPVTr c j t))
    (Δ := tvPVG c.cfg.M j + 8 * tvPVU c.cfg.M + t * (5 * tvPVU c.cfg.M) + 3 * tvPVU c.cfg.M)
    (Δ' := tvPVG c.cfg.M j + 8 * tvPVU c.cfg.M + t * (5 * tvPVU c.cfg.M) + 4 * tvPVU c.cfg.M)
    (v := tvT0 (tvParams c.cfg.M) j + (t + 1) * (tvParams c.cfg.M).trialBits)
    (by decide) (by decide) (by omega) (by omega) tvPVEnv_upd.2.2.2.2.1 (fun s hs => by
      have h := tvPV_bin_ok isMiniBinOp_add (tvPV_var_ok 5)
        (tvPV_slot hc hs (i := 22) (by decide) (tvPV_slotEq _).2.2.2.2.2.2.2.2.1)
        (by
          change tvT0 (tvParams c.cfg.M) j + t * (tvParams c.cfg.M).trialBits +
            (tvParams c.cfg.M).trialBits < 2 ^ c.cfg.W
          omega)
      refine ⟨h.1, h.2.trans ?_⟩
      change tvT0 (tvParams c.cfg.M) j + t * (tvParams c.cfg.M).trialBits +
        (tvParams c.cfg.M).trialBits = _
      rw [Nat.succ_mul]
      omega)
  have s4 : MiniStateOk lib (tvPVSet 3 (tvPVIncE 3)) c.cfg c.dataBits c.witBits _ _ _ :=
    tvPV_set (lib := lib) hc (i := 3) (e := tvPVIncE 3)
    (env := tvPVEnv c.P (tvPVB (tvPVInner c.cfg.M (tvx c.cfg c.dataBits) (tvParams c.cfg.M) j
      (t + 1))) j t (tvRecBase (tvParams c.cfg.M) (j + 1))
      (tvT0 (tvParams c.cfg.M) j + (t + 1) * (tvParams c.cfg.M).trialBits) (tvPVTr c j t))
    (env' := tvPVInEnv c j (t + 1) (tvPVTr c j t))
    (Δ := tvPVG c.cfg.M j + 8 * tvPVU c.cfg.M + t * (5 * tvPVU c.cfg.M) + 4 * tvPVU c.cfg.M)
    (Δ' := tvPVG c.cfg.M j + 8 * tvPVU c.cfg.M + t * (5 * tvPVU c.cfg.M) + 5 * tvPVU c.cfg.M)
    (v := t + 1)
    (by decide) (by decide) (by omega) (by omega) tvPVEnv_upd.2.2.1 (fun s _ => by
      have h := tvPV_bin_ok (cfg := c.cfg) (witBits := c.witBits) (mem := s.mem)
        (env := tvPVEnv c.P (tvPVB (tvPVInner c.cfg.M (tvx c.cfg c.dataBits) (tvParams c.cfg.M)
          j (t + 1))) j t (tvRecBase (tvParams c.cfg.M) (j + 1))
          (tvT0 (tvParams c.cfg.M) j + (t + 1) * (tvParams c.cfg.M).trialBits) (tvPVTr c j t))
        isMiniBinOp_add (tvPV_var_ok 3) (tvPV_const_ok h1W)
        (by change t + 1 < 2 ^ c.cfg.W; omega)
      exact ⟨h.1, h.2⟩)
  apply tvPV_post (miniStateOk_seq s1 (miniStateOk_seq s2 (miniStateOk_seq s3 s4)))
  · intro s h
    exact ⟨_, tvPV_st_mono h (by omega)⟩
  · omega

/-- The inner `while t < T` loop of stage `j`. -/
theorem tvPV_innerLoop_ok {lib : List MiniInstr} {c : TVPVCtx} (hc : TVPVHyps c)
    (hC : CoreSpecs lib coreOffs c.cfg c.dataBits c.witBits) {j : ℕ}
    (hj : j < (tvParams c.cfg.M).J) :
    MiniStateOk lib tvPVInnerLoop c.cfg c.dataBits c.witBits
      (fun s => ∃ r, TVPVSt c (tvPVInEnv c j 0 r) (tvPVG c.cfg.M j + 8 * tvPVU c.cfg.M) s)
      (fun s => ∃ r, TVPVSt c (tvPVInEnv c j (tvParams c.cfg.M).T r)
        (tvPVG c.cfg.M j + 9 * tvPVU c.cfg.M + (tvParams c.cfg.M).T * (5 * tvPVU c.cfg.M)) s)
      (tvPVInnerT c.cfg.M) := by
  have hrow := tvPV_row_le (M := c.cfg.M) hj
  unfold tvPVRowMem at hrow
  have hU := tvPVU_ge c.cfg.M
  have hct : tvPVCondIn.timeCost ≤ 12 := by decide
  have hcm : tvPVCondIn.memCost ≤ 24 := by decide
  let Inv : MiniState → Prop := fun s => ∃ t r, t ≤ (tvParams c.cfg.M).T ∧
    TVPVSt c (tvPVInEnv c j t r)
      (tvPVG c.cfg.M j + 8 * tvPVU c.cfg.M + t * (5 * tvPVU c.cfg.M)) s
  let BodyPre : MiniState → Prop := fun s => ∃ t r, t < (tvParams c.cfg.M).T ∧
    TVPVSt c (tvPVInEnv c j t r)
      (tvPVG c.cfg.M j + 8 * tvPVU c.cfg.M + t * (5 * tvPVU c.cfg.M) + tvPVU c.cfg.M) s
  let Post : MiniState → Prop := fun s => ∃ r, TVPVSt c (tvPVInEnv c j (tvParams c.cfg.M).T r)
    (tvPVG c.cfg.M j + 9 * tvPVU c.cfg.M + (tvParams c.cfg.M).T * (5 * tvPVU c.cfg.M)) s
  let Var : MiniState → ℕ := fun s => (tvParams c.cfg.M).T - readEnv c.fp 7 s 3
  have hW : MiniExecBlockOk lib tvPVInnerLoop c.cfg c.dataBits c.witBits Inv
      (fun _ s' => Post s')
      (fun s => (Var s + 1) * (tvPVCondIn.timeCost + 4 * tvPVTu c.cfg.M + 2)) :=
    miniStateOk_whileExpr Inv BodyPre Post Var (readEnv c.fp 7) tvPVCondIn
      (4 * tvPVTu c.cfg.M) c.vs c.cs
      (fun s ⟨t, r, ht, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hsV := Nat.mul_le_mul_right (5 * tvPVU c.cfg.M) ht
        have hfit := tvPV_fit hc hf (by omega)
        exact ⟨hf.1, (tvPV_condIn_ok hc hf).1, by unfold tvPVU at hfit; omega⟩)
      (fun {code} hext off ms b rem hcl hrel hlen hpc ⟨t, r, ht, hf⟩ hcont => by
        have hv0 : Var ms = (tvParams c.cfg.M).T - t := by
          have h3 : tvPVInEnv c j t r 3 = t := rfl
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1, h3]
        exact tvPV_innerBody_ok hc hC hj ht hext hcl hrel hlen hpc hf
          (fun s1 hpc1 ⟨r', hf1⟩ => hcont s1 hpc1 ⟨⟨t + 1, r', ht, hf1⟩, by
            have hv1 : Var s1 = (tvParams c.cfg.M).T - (t + 1) := by
              have h3 : tvPVInEnv c j (t + 1) r' 3 = t + 1 := rfl
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1, h3]
            omega⟩))
      (fun s s1 ⟨t, r, ht, hf⟩ hfr hml hf1 hcz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcz hf1
        rw [(tvPV_condIn_ok hc hf).2] at hcz
        rw [tvPV_lt_eval] at hcz
        have hte : t = (tvParams c.cfg.M).T := by
          by_contra hne; rw [if_pos (by omega)] at hcz; exact one_ne_zero hcz
        subst hte
        exact ⟨r, tvPV_st_mono (tvPV_st_cond hf hfr hml hf1) (by omega)⟩)
      (fun s s1 ⟨t, r, ht, hf⟩ hfr hml hf1 hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcnz hf1
        rw [(tvPV_condIn_ok hc hf).2] at hcnz
        rw [tvPV_lt_eval] at hcnz
        have htl : t < (tvParams c.cfg.M).T := by
          by_contra hne; rw [if_neg hne] at hcnz; exact hcnz rfl
        have hvar : Var s1 = Var s := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1, miniFrameOk_readEnv_eq hf.1]
        exact ⟨⟨t, r, htl, tvPV_st_mono (tvPV_st_cond hf hfr hml hf1) (by omega)⟩,
          le_of_eq hvar⟩)
      (fun _ s' _ ⟨t, r, ht, hf⟩ => by
        have hsV := Nat.mul_le_mul_right (5 * tvPVU c.cfg.M) ht
        have hfit := tvPV_fit hc hf (by omega)
        exact ⟨hf.1.1.hLen, by unfold tvPVU at hfit; omega⟩)
      (fun _ p ⟨t, r, ht, hf⟩ => ⟨t, r, ht, frameInv_with_pc p hf⟩)
      (fun s p => congrArg (fun e : Fin 7 → ℕ => (tvParams c.cfg.M).T - e 3)
        (rfl : readEnv c.fp 7 { s with pc := p } = readEnv c.fp 7 s))
      (fun _ p ⟨t, r, ht, hf⟩ => ⟨t, r, ht, frameInv_with_pc p hf⟩)
      (fun _ p ⟨r, hf⟩ => ⟨r, frameInv_with_pc p hf⟩)
      (fun s ⟨t, r, ht, hf⟩ => by
        have h3 : tvPVInEnv c j t r 3 = t := rfl
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1, h3]; omega)
  have hTu := tvPVTu_ge c.cfg.M
  have hle : tvPVCondIn.timeCost + 4 * tvPVTu c.cfg.M + 2 ≤ 5 * tvPVTu c.cfg.M := by omega
  apply tvPV_loopConv hW
  · rintro s ⟨r, hf⟩
    exact ⟨0, r, Nat.zero_le _, tvPV_st_mono hf (by omega)⟩
  · rintro s ⟨r, hf⟩
    have h3 : tvPVInEnv c j 0 r 3 = 0 := rfl
    have hvar : Var s = (tvParams c.cfg.M).T := by
      dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1, h3, Nat.sub_zero]
    rw [hvar]
    exact Nat.mul_le_mul_left _ hle

/-! #### One outer iteration (stage `j`) -/

/-- The `jBlk` read of stage `j`. -/
abbrev tvPVJb (c : TVPVCtx) (j : ℕ) : ℕ :=
  readFinBE (tvx c.cfg c.dataBits) (tvParams c.cfg.M).jBlkBits (tvRecBase (tvParams c.cfg.M) j)

/-- The `tPos` read of stage `j`. -/
abbrev tvPVTp (c : TVPVCtx) (j : ℕ) : ℕ :=
  readFinBE (tvx c.cfg c.dataBits) (tvParams c.cfg.M).tPosBits
    (tvRecBase (tvParams c.cfg.M) j + (tvParams c.cfg.M).jBlkBits)

/-- Accumulator after the `jBlk` check of stage `j`. -/
abbrev tvPVA1 (c : TVPVCtx) (j : ℕ) : ℕ :=
  tvPVB (tvPVPref c.cfg.M (tvx c.cfg c.dataBits) (tvParams c.cfg.M) j &&
    decide (tvPVJb c j < (tvParams c.cfg.M).D + 1))

/-- Accumulator after both header checks of stage `j`. -/
abbrev tvPVA2 (c : TVPVCtx) (j : ℕ) : ℕ :=
  tvPVB (tvPVInner c.cfg.M (tvx c.cfg c.dataBits) (tvParams c.cfg.M) j 0)

/-- First half of stage `j`: the two header reads and checks, then `base`, `off`, `t`. -/
theorem tvPV_rowHead_ok {lib : List MiniInstr} {c : TVPVCtx} (hc : TVPVHyps c)
    (hC : CoreSpecs lib coreOffs c.cfg c.dataBits c.witBits) {j t off r : ℕ}
    (hj : j < (tvParams c.cfg.M).J) {rest : List MiniInstr} {Q : MiniState → Prop} {k : ℕ}
    (hrest : MiniStateOk lib rest c.cfg c.dataBits c.witBits
      (TVPVSt c (tvPVEnv c.P (tvPVA2 c j) j t (tvRecBase (tvParams c.cfg.M) j) off (tvPVTp c j))
        (tvPVG c.cfg.M j + 5 * tvPVU c.cfg.M)) Q k) :
    MiniStateOk lib
      (seqMini (tvPVCallB tvPVArgs1) (seqMini (tvPVSet 1 tvPVAcc1E)
        (seqMini (tvPVCallB tvPVArgs2) (seqMini (tvPVSet 1 tvPVAcc2E) rest))))
      c.cfg c.dataBits c.witBits
      (TVPVSt c (tvPVOutEnv c j t off r) (tvPVG c.cfg.M j + tvPVU c.cfg.M)) Q
      (4 * tvPVTu c.cfg.M + k) := by
  obtain ⟨hL1, _, _, _, _, _, _⟩ := tvPV_lens_le hc.hv
  have hWd := tvPV_widths hc.hW
  have hend := tvValid_recEnd_le hc.hv hj
  have hrow := tvPV_row_le (M := c.cfg.M) hj
  have hMW := c.cfg.hMW
  have h1W := tvPV_one_lt c.cfg
  have hSE := tvPV_slotEq (tvParams c.cfg.M)
  unfold tvPVRowMem at hrow
  have s1 : MiniStateOk lib (tvPVCallB tvPVArgs1) c.cfg c.dataBits c.witBits _ _ _ :=
    tvPV_call (lib := lib) hc hC (argEs := tvPVArgs1) (env := tvPVOutEnv c j t off r)
      (env' := tvPVOutEnv c j t off (tvPVJb c j))
      (Δ := tvPVG c.cfg.M j + tvPVU c.cfg.M) (Δ' := tvPVG c.cfg.M j + 2 * tvPVU c.cfg.M)
      (len := (tvParams c.cfg.M).jBlkBits) (off := tvRecBase (tvParams c.cfg.M) j)
      (by decide) (by decide) (by omega) (by omega) (by omega) hWd.1 (by omega)
      tvPVEnv_upd.2.2.2.2.2 (fun s hs => by
        have h15 := tvPV_slot hc hs (i := 15) (by decide) hSE.2.2.2.2.1
        refine ⟨⟨h15.1, trivial, Nat.two_pow_pos _, trivial, trivial⟩, ?_⟩
        rw [show evalArgs c.cfg c.witBits s.mem (tvPVOutEnv c j t off r) tvPVArgs1 =
          [(slotE (0 : Fin 7) 15).eval c.cfg c.witBits s.mem (tvPVOutEnv c j t off r),
            tvRecBase (tvParams c.cfg.M) j, 0, c.cfg.M] from rfl, h15.2])
  have s2 : MiniStateOk lib (tvPVSet 1 tvPVAcc1E) c.cfg c.dataBits c.witBits _ _ _ :=
    tvPV_set (lib := lib) hc (i := 1) (e := tvPVAcc1E)
      (env := tvPVOutEnv c j t off (tvPVJb c j))
      (env' := tvPVEnv c.P (tvPVA1 c j) j t (tvRecBase (tvParams c.cfg.M) j) off (tvPVJb c j))
      (Δ := tvPVG c.cfg.M j + 2 * tvPVU c.cfg.M) (Δ' := tvPVG c.cfg.M j + 3 * tvPVU c.cfg.M)
      (v := tvPVA1 c j) (by decide) (by decide) (by omega) (by omega) tvPVEnv_upd.1
      (fun s hs => by
        have h10 := tvPV_slot hc hs (i := 10) (by decide) hSE.2.2.2.1
        have hadd := tvPV_bin_ok isMiniBinOp_add h10 (tvPV_const_ok h1W) hWd.2.2.2
        have hlt := tvPV_bin_ok isMiniBinOp_lt (tvPV_var_ok 6) hadd trivial
        have h := tvPV_bin_ok isMiniBinOp_mul (tvPV_var_ok 1) hlt (by
          change tvPVB _ * (if tvPVJb c j < (tvParams c.cfg.M).D + 1 then 1 else 0) <
            2 ^ c.cfg.W
          exact tvPV_acc_lt h1W _ _)
        refine ⟨h.1, h.2.trans ?_⟩
        change tvPVB _ * (if tvPVJb c j < (tvParams c.cfg.M).D + 1 then 1 else 0) = _
        rw [tvPVB_mul])
  have s3 : MiniStateOk lib (tvPVCallB tvPVArgs2) c.cfg c.dataBits c.witBits _ _ _ :=
    tvPV_call (lib := lib) hc hC (argEs := tvPVArgs2)
      (env := tvPVEnv c.P (tvPVA1 c j) j t (tvRecBase (tvParams c.cfg.M) j) off (tvPVJb c j))
      (env' := tvPVEnv c.P (tvPVA1 c j) j t (tvRecBase (tvParams c.cfg.M) j) off (tvPVTp c j))
      (Δ := tvPVG c.cfg.M j + 3 * tvPVU c.cfg.M) (Δ' := tvPVG c.cfg.M j + 4 * tvPVU c.cfg.M)
      (len := (tvParams c.cfg.M).tPosBits)
      (off := tvRecBase (tvParams c.cfg.M) j + (tvParams c.cfg.M).jBlkBits)
      (by decide) (by decide) (by omega) (by omega) (by omega) hWd.2.1 (by omega)
      tvPVEnv_upd.2.2.2.2.2 (fun s hs => by
        have h15 := tvPV_slot hc hs (i := 15) (by decide) hSE.2.2.2.2.1
        have h16 := tvPV_slot hc hs (i := 16) (by decide) hSE.2.2.2.2.2.1
        have hadd := tvPV_bin_ok isMiniBinOp_add (tvPV_var_ok 4) h15 (by
          change tvRecBase (tvParams c.cfg.M) j + (tvParams c.cfg.M).jBlkBits < 2 ^ c.cfg.W
          omega)
        refine ⟨⟨h16.1, hadd.1, Nat.two_pow_pos _, trivial, trivial⟩, ?_⟩
        rw [show evalArgs c.cfg c.witBits s.mem (tvPVEnv c.P (tvPVA1 c j) j t
            (tvRecBase (tvParams c.cfg.M) j) off (tvPVJb c j)) tvPVArgs2 =
          [(slotE (0 : Fin 7) 16).eval c.cfg c.witBits s.mem (tvPVEnv c.P (tvPVA1 c j) j t
              (tvRecBase (tvParams c.cfg.M) j) off (tvPVJb c j)),
            (MiniExpr.bin .add (.var 4) (slotE 0 15) : MiniExpr 7).eval c.cfg c.witBits s.mem
              (tvPVEnv c.P (tvPVA1 c j) j t (tvRecBase (tvParams c.cfg.M) j) off (tvPVJb c j)),
            0, c.cfg.M] from rfl, h16.2, hadd.2]
        rfl)
  have s4 : MiniStateOk lib (tvPVSet 1 tvPVAcc2E) c.cfg c.dataBits c.witBits _ _ _ :=
    tvPV_set (lib := lib) hc (i := 1) (e := tvPVAcc2E)
      (env := tvPVEnv c.P (tvPVA1 c j) j t (tvRecBase (tvParams c.cfg.M) j) off (tvPVTp c j))
      (env' := tvPVEnv c.P (tvPVA2 c j) j t (tvRecBase (tvParams c.cfg.M) j) off (tvPVTp c j))
      (Δ := tvPVG c.cfg.M j + 4 * tvPVU c.cfg.M) (Δ' := tvPVG c.cfg.M j + 5 * tvPVU c.cfg.M)
      (v := tvPVA2 c j) (by decide) (by decide) (by omega) (by omega) tvPVEnv_upd.1
      (fun s hs => by
        have h17 := tvPV_slot hc hs (i := 17) (by decide) hSE.2.2.2.2.2.2.1
        have hlt := tvPV_bin_ok isMiniBinOp_lt (tvPV_var_ok 6) h17 trivial
        have h := tvPV_bin_ok isMiniBinOp_mul (tvPV_var_ok 1) hlt (by
          change tvPVB _ * (if tvPVTp c j < (tvParams c.cfg.M).rPrefLen then 1 else 0) <
            2 ^ c.cfg.W
          exact tvPV_acc_lt h1W _ _)
        refine ⟨h.1, h.2.trans ?_⟩
        change tvPVB _ * (if tvPVTp c j < (tvParams c.cfg.M).rPrefLen then 1 else 0) = _
        rw [tvPVB_mul]
        exact congrArg tvPVB (tvPVInner_zero c.cfg.M (tvx c.cfg c.dataBits) j))
  apply tvPV_post (miniStateOk_seq s1 (miniStateOk_seq s2 (miniStateOk_seq s3
    (miniStateOk_seq s4 hrest))))
  · exact fun _ h => h
  · omega

/-- Second half of the stage head: `base += recBits`, `off := base - T * trialBits`, `t := 0`. -/
theorem tvPV_rowMid_ok {lib : List MiniInstr} {c : TVPVCtx} (hc : TVPVHyps c) {j t off : ℕ}
    (hj : j < (tvParams c.cfg.M).J) :
    MiniStateOk lib
      (seqMini (tvPVSet 4 tvPVBaseIncE) (seqMini (tvPVSet 5 tvPVOff0E) (tvPVSet 3 (.const 0))))
      c.cfg c.dataBits c.witBits
      (TVPVSt c (tvPVEnv c.P (tvPVA2 c j) j t (tvRecBase (tvParams c.cfg.M) j) off (tvPVTp c j))
        (tvPVG c.cfg.M j + 5 * tvPVU c.cfg.M))
      (fun s => ∃ r', TVPVSt c (tvPVInEnv c j 0 r') (tvPVG c.cfg.M j + 8 * tvPVU c.cfg.M) s)
      (3 * tvPVTu c.cfg.M) := by
  obtain ⟨_, hL2, _, _, _, _, _⟩ := tvPV_lens_le hc.hv
  have hend := tvValid_recEnd_le hc.hv hj
  have hrow := tvPV_row_le (M := c.cfg.M) hj
  have ht0 := tvPV_t0_eq c.cfg.M j
  have hrs := tvPV_recBase_succ (tvParams c.cfg.M) j
  have hMW := c.cfg.hMW
  have hSE := tvPV_slotEq (tvParams c.cfg.M)
  unfold tvPVRowMem at hrow
  have s1 : MiniStateOk lib (tvPVSet 4 tvPVBaseIncE) c.cfg c.dataBits c.witBits _ _ _ :=
    tvPV_set (lib := lib) hc (i := 4) (e := tvPVBaseIncE)
      (env := tvPVEnv c.P (tvPVA2 c j) j t (tvRecBase (tvParams c.cfg.M) j) off (tvPVTp c j))
      (env' := tvPVEnv c.P (tvPVA2 c j) j t (tvRecBase (tvParams c.cfg.M) (j + 1)) off
        (tvPVTp c j))
      (Δ := tvPVG c.cfg.M j + 5 * tvPVU c.cfg.M) (Δ' := tvPVG c.cfg.M j + 6 * tvPVU c.cfg.M)
      (v := tvRecBase (tvParams c.cfg.M) (j + 1)) (by decide) (by decide) (by omega) (by omega)
      tvPVEnv_upd.2.2.2.1 (fun s hs => by
        have h := tvPV_bin_ok isMiniBinOp_add (tvPV_var_ok 4)
          (tvPV_slot hc hs (i := 23) (by decide) hSE.2.2.2.2.2.2.2.2.2) (by
            change tvRecBase (tvParams c.cfg.M) j + (tvParams c.cfg.M).recBits < 2 ^ c.cfg.W
            omega)
        refine ⟨h.1, h.2.trans ?_⟩
        change tvRecBase (tvParams c.cfg.M) j + (tvParams c.cfg.M).recBits = _
        rw [hrs])
  have s2 : MiniStateOk lib (tvPVSet 5 tvPVOff0E) c.cfg c.dataBits c.witBits _ _ _ :=
    tvPV_set (lib := lib) hc (i := 5) (e := tvPVOff0E)
      (env := tvPVEnv c.P (tvPVA2 c j) j t (tvRecBase (tvParams c.cfg.M) (j + 1)) off
        (tvPVTp c j))
      (env' := tvPVEnv c.P (tvPVA2 c j) j t (tvRecBase (tvParams c.cfg.M) (j + 1))
        (tvT0 (tvParams c.cfg.M) j + 0 * (tvParams c.cfg.M).trialBits) (tvPVTp c j))
      (Δ := tvPVG c.cfg.M j + 6 * tvPVU c.cfg.M) (Δ' := tvPVG c.cfg.M j + 7 * tvPVU c.cfg.M)
      (v := tvT0 (tvParams c.cfg.M) j + 0 * (tvParams c.cfg.M).trialBits)
      (by decide) (by decide) (by omega) (by omega) tvPVEnv_upd.2.2.2.2.1 (fun s hs => by
        have hmul := tvPV_bin_ok isMiniBinOp_mul
          (tvPV_slot hc hs (i := 20) (by decide) hSE.2.2.2.2.2.2.2.1)
          (tvPV_slot hc hs (i := 22) (by decide) hSE.2.2.2.2.2.2.2.2.1) (by
            change (tvParams c.cfg.M).T * (tvParams c.cfg.M).trialBits < 2 ^ c.cfg.W
            omega)
        have h := tvPV_bin_ok isMiniBinOp_sub (tvPV_var_ok 4) hmul trivial
        refine ⟨h.1, h.2.trans ?_⟩
        change tvRecBase (tvParams c.cfg.M) (j + 1) -
          (tvParams c.cfg.M).T * (tvParams c.cfg.M).trialBits = _
        omega)
  have s3 : MiniStateOk lib (tvPVSet 3 (.const 0)) c.cfg c.dataBits c.witBits _ _ _ :=
    tvPV_set (lib := lib) hc (i := 3) (e := .const 0)
      (env := tvPVEnv c.P (tvPVA2 c j) j t (tvRecBase (tvParams c.cfg.M) (j + 1))
        (tvT0 (tvParams c.cfg.M) j + 0 * (tvParams c.cfg.M).trialBits) (tvPVTp c j))
      (env' := tvPVInEnv c j 0 (tvPVTp c j))
      (Δ := tvPVG c.cfg.M j + 7 * tvPVU c.cfg.M) (Δ' := tvPVG c.cfg.M j + 8 * tvPVU c.cfg.M)
      (v := 0) (by decide) (by decide) (by omega) (by omega) tvPVEnv_upd.2.2.1
      (fun _ _ => tvPV_const_ok (Nat.two_pow_pos _))
  apply tvPV_post (miniStateOk_seq s1 (miniStateOk_seq s2 s3))
  · intro s h
    exact ⟨_, h⟩
  · omega

/-- One full outer iteration: header, inner loop, `j++`. -/
theorem tvPV_row_ok {lib : List MiniInstr} {c : TVPVCtx} (hc : TVPVHyps c)
    (hC : CoreSpecs lib coreOffs c.cfg c.dataBits c.witBits) {j t off r : ℕ}
    (hj : j < (tvParams c.cfg.M).J) :
    MiniStateOk lib tvPVRow c.cfg c.dataBits c.witBits
      (TVPVSt c (tvPVOutEnv c j t off r) (tvPVG c.cfg.M j + tvPVU c.cfg.M))
      (fun s => ∃ t' off' r', TVPVSt c (tvPVOutEnv c (j + 1) t' off' r')
        (tvPVG c.cfg.M (j + 1)) s)
      (tvPVRowT c.cfg.M) := by
  have hrow := tvPV_row_le (M := c.cfg.M) hj
  have hJM := (tvPV_lens_le hc.hv).2.2.2.2.2.1
  have hMW := c.cfg.hMW
  have h1W := tvPV_one_lt c.cfg
  have hg : tvPVG c.cfg.M (j + 1) = tvPVG c.cfg.M j + tvPVRowMem c.cfg.M := by
    have := Nat.add_mul j 1 (tvPVRowMem c.cfg.M)
    unfold tvPVG; omega
  unfold tvPVRowMem at hrow hg
  have sInc : ∀ r', MiniStateOk lib (tvPVSet 2 (tvPVIncE 2)) c.cfg c.dataBits c.witBits
      (TVPVSt c (tvPVInEnv c j (tvParams c.cfg.M).T r')
        (tvPVG c.cfg.M j + 9 * tvPVU c.cfg.M + (tvParams c.cfg.M).T * (5 * tvPVU c.cfg.M)))
      (fun s => ∃ t' off' r'', TVPVSt c (tvPVOutEnv c (j + 1) t' off' r'')
        (tvPVG c.cfg.M (j + 1)) s)
      (tvPVTu c.cfg.M) := fun r' => by
    apply tvPV_post (tvPV_set (lib := lib) hc (i := 2) (e := tvPVIncE 2)
      (env := tvPVInEnv c j (tvParams c.cfg.M).T r')
      (env' := tvPVOutEnv c (j + 1) (tvParams c.cfg.M).T
        (tvT0 (tvParams c.cfg.M) j + (tvParams c.cfg.M).T * (tvParams c.cfg.M).trialBits) r')
      (Δ := tvPVG c.cfg.M j + 9 * tvPVU c.cfg.M + (tvParams c.cfg.M).T * (5 * tvPVU c.cfg.M))
      (Δ' := tvPVG c.cfg.M (j + 1)) (v := j + 1)
      (by decide) (by decide) (by omega) (by omega)
      (tvPVEnv_upd.2.1.trans (by rw [tvPVInner_last]))
      (fun s _ => tvPV_bin_ok isMiniBinOp_add (tvPV_var_eq 2 (v := j) rfl) (tvPV_const_ok h1W)
        (by change j + 1 < 2 ^ c.cfg.W; omega)))
    · intro s h
      exact ⟨_, _, _, h⟩
    · exact le_rfl
  apply tvPV_post (miniStateOk_seq (tvPV_rowHead_ok hc hC hj (tvPV_rowMid_ok hc hj))
    (miniStateOk_seq (tvPV_innerLoop_ok hc hC hj) (tvPV_ex sInc)))
  · exact fun _ h => h
  · unfold tvPVRowT; omega

/-! #### Outer loop over stages `j < J` and the whole body -/

theorem tvPV_outerLoop_ok {lib : List MiniInstr} {c : TVPVCtx} (hc : TVPVHyps c)
    (hC : CoreSpecs lib coreOffs c.cfg c.dataBits c.witBits) :
    MiniStateOk lib tvPVOuterLoop c.cfg c.dataBits c.witBits
      (TVPVSt c (tvPVOutEnv c 0 0 0 0) (3 * tvPVU c.cfg.M))
      (fun s => ∃ j t off r, j = (tvParams c.cfg.M).J ∧
        TVPVSt c (tvPVOutEnv c j t off r) (tvPVG c.cfg.M j + tvPVU c.cfg.M) s)
      (((tvParams c.cfg.M).J + 1) * (tvPVRowT c.cfg.M + tvPVTu c.cfg.M)) := by
  have hU := tvPVU_ge c.cfg.M
  have hct : tvPVCondOut.timeCost ≤ 12 := by decide
  have hcm : tvPVCondOut.memCost ≤ 24 := by decide
  have hBB : ∀ j, j ≤ (tvParams c.cfg.M).J →
      tvPVG c.cfg.M j + 2 * tvPVU c.cfg.M ≤ tvPVBodyB c.cfg.M := fun j hj => by
    have := Nat.mul_le_mul_right (tvPVRowMem c.cfg.M) hj
    unfold tvPVG tvPVBodyB; omega
  let Inv : MiniState → Prop := fun s => ∃ j t off r, j ≤ (tvParams c.cfg.M).J ∧
    TVPVSt c (tvPVOutEnv c j t off r) (tvPVG c.cfg.M j) s
  let BodyPre : MiniState → Prop := fun s => ∃ j t off r, j < (tvParams c.cfg.M).J ∧
    TVPVSt c (tvPVOutEnv c j t off r) (tvPVG c.cfg.M j + tvPVU c.cfg.M) s
  let Post : MiniState → Prop := fun s => ∃ j t off r, j = (tvParams c.cfg.M).J ∧
    TVPVSt c (tvPVOutEnv c j t off r) (tvPVG c.cfg.M j + tvPVU c.cfg.M) s
  let Var : MiniState → ℕ := fun s => (tvParams c.cfg.M).J - readEnv c.fp 7 s 2
  have hW : MiniExecBlockOk lib tvPVOuterLoop c.cfg c.dataBits c.witBits Inv
      (fun _ s' => Post s')
      (fun s => (Var s + 1) * (tvPVCondOut.timeCost + tvPVRowT c.cfg.M + 2)) :=
    miniStateOk_whileExpr Inv BodyPre Post Var (readEnv c.fp 7) tvPVCondOut
      (tvPVRowT c.cfg.M) c.vs c.cs
      (fun s ⟨j, t, o, r, hj, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hfit := tvPV_fit hc hf (by have := hBB j hj; omega)
        exact ⟨hf.1, (tvPV_condOut_ok hc hf).1, by unfold tvPVU at hfit; omega⟩)
      (fun {code} hext off ms b rem hcl hrel hlen hpc ⟨j, t, o, r, hj, hf⟩ hcont => by
        have hv0 : Var ms = (tvParams c.cfg.M).J - j := by
          have h2 : tvPVOutEnv c j t o r 2 = j := rfl
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1, h2]
        exact tvPV_row_ok hc hC hj hext hcl hrel hlen hpc hf
          (fun s1 hpc1 ⟨t', o', r', hf1⟩ => hcont s1 hpc1 ⟨⟨j + 1, t', o', r', hj, hf1⟩, by
            have hv1 : Var s1 = (tvParams c.cfg.M).J - (j + 1) := by
              have h2 : tvPVOutEnv c (j + 1) t' o' r' 2 = j + 1 := rfl
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1, h2]
            omega⟩))
      (fun s s1 ⟨j, t, o, r, hj, hf⟩ hfr hml hf1 hcz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcz hf1
        rw [(tvPV_condOut_ok hc hf).2, tvPV_lt_eval] at hcz
        have hje : ¬ j < (tvParams c.cfg.M).J := fun hlt => by
          rw [if_pos hlt] at hcz; exact one_ne_zero hcz
        exact ⟨j, t, o, r, by omega, tvPV_st_mono (tvPV_st_cond hf hfr hml hf1) (by omega)⟩)
      (fun s s1 ⟨j, t, o, r, hj, hf⟩ hfr hml hf1 hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcnz hf1
        rw [(tvPV_condOut_ok hc hf).2] at hcnz
        rw [tvPV_lt_eval] at hcnz
        have hjl : j < (tvParams c.cfg.M).J := by
          by_contra hne; rw [if_neg hne] at hcnz; exact hcnz rfl
        have hvar : Var s1 = Var s := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1, miniFrameOk_readEnv_eq hf.1]
        exact ⟨⟨j, t, o, r, hjl, tvPV_st_mono (tvPV_st_cond hf hfr hml hf1) (by omega)⟩,
          le_of_eq hvar⟩)
      (fun _ s' _ ⟨j, t, o, r, hj, hf⟩ => by
        have hfit := tvPV_fit hc hf (by have := hBB j hj; omega)
        exact ⟨hf.1.1.hLen, by unfold tvPVU at hfit; omega⟩)
      (fun _ p ⟨j, t, o, r, hj, hf⟩ => ⟨j, t, o, r, hj, frameInv_with_pc p hf⟩)
      (fun s p => congrArg (fun e : Fin 7 → ℕ => (tvParams c.cfg.M).J - e 2)
        (rfl : readEnv c.fp 7 { s with pc := p } = readEnv c.fp 7 s))
      (fun _ p ⟨j, t, o, r, hj, hf⟩ => ⟨j, t, o, r, hj, frameInv_with_pc p hf⟩)
      (fun _ p ⟨j, t, o, r, hj, hf⟩ => ⟨j, t, o, r, hj, frameInv_with_pc p hf⟩)
      (fun s ⟨j, t, o, r, hj, hf⟩ => by
        have h2 : tvPVOutEnv c j t o r 2 = j := rfl
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1, h2]; omega)
  have hTu := tvPVTu_ge c.cfg.M
  have hle : tvPVCondOut.timeCost + tvPVRowT c.cfg.M + 2 ≤ tvPVRowT c.cfg.M + tvPVTu c.cfg.M := by
    omega
  apply tvPV_loopConv hW
  · intro s hf
    exact ⟨0, 0, 0, 0, Nat.zero_le _, tvPV_st_mono hf (by unfold tvPVG; omega)⟩
  · intro s hf
    have h2 : tvPVOutEnv c 0 0 0 0 2 = 0 := rfl
    have hvar : Var s = (tvParams c.cfg.M).J := by
      dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1, h2, Nat.sub_zero]
    rw [hvar]
    exact Nat.mul_le_mul_left _ hle

/-- The whole body: `acc := 1`, `base := 1 + n`, the outer loop, `return acc`. -/
theorem tvPV_body_ok {lib : List MiniInstr} {c : TVPVCtx} (hc : TVPVHyps c)
    (hC : CoreSpecs lib coreOffs c.cfg c.dataBits c.witBits) :
    MiniStateOk lib tvPVBody c.cfg c.dataBits c.witBits
      (TVPVSt c (tvPVEnv c.P 0 0 0 0 0 0) 0)
      (fun s' => ∃ res, MiniMachineOk c.cfg c.Mut c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
        MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 7) c.s0 s' ∧
        s'.mem.length ≤ c.s0.mem.length + tvPVBodyB c.cfg.M ∧
        res = [tvPVB (tvParamsValid c.cfg.M (tvx c.cfg c.dataBits) (tvParams c.cfg.M))])
      (tvPVBodyT c.cfg.M) := by
  have hL7 := (tvPV_lens_le hc.hv).2.2.2.2.2.2
  have hMW := c.cfg.hMW
  have h1W := tvPV_one_lt c.cfg
  have hU := tvPVU_ge c.cfg.M
  have hBB : tvPVG c.cfg.M (tvParams c.cfg.M).J + 2 * tvPVU c.cfg.M = tvPVBodyB c.cfg.M := by
    unfold tvPVG tvPVBodyB; omega
  have hG0 : 3 * tvPVU c.cfg.M ≤ tvPVBodyB c.cfg.M := by unfold tvPVBodyB; omega
  have hTu := tvPVTu_ge c.cfg.M
  have hm8 : (MiniExpr.var (1 : Fin 7)).memCost = 8 := rfl
  have ht4 : (MiniExpr.var (1 : Fin 7)).timeCost = 4 := rfl
  have s1 : MiniStateOk lib (tvPVSet 1 (.const 1)) c.cfg c.dataBits c.witBits _ _ _ :=
    tvPV_set (lib := lib) hc (i := 1) (e := .const 1) (env := tvPVEnv c.P 0 0 0 0 0 0)
      (env' := tvPVEnv c.P (tvPVB (tvPVPref c.cfg.M (tvx c.cfg c.dataBits) (tvParams c.cfg.M) 0))
        0 0 0 0 0)
      (Δ := 0) (Δ' := tvPVU c.cfg.M)
      (v := tvPVB (tvPVPref c.cfg.M (tvx c.cfg c.dataBits) (tvParams c.cfg.M) 0))
      (by decide) (by decide) (by omega) (by omega) tvPVEnv_upd.1
      (fun _ _ => ⟨h1W, by rw [tvPVPref_zero]; rfl⟩)
  have s2 : MiniStateOk lib (tvPVSet 4 tvPVBase0E) c.cfg c.dataBits c.witBits _ _ _ :=
    tvPV_set (lib := lib) hc (i := 4) (e := tvPVBase0E)
      (env := tvPVEnv c.P (tvPVB (tvPVPref c.cfg.M (tvx c.cfg c.dataBits) (tvParams c.cfg.M) 0))
        0 0 0 0 0)
      (env' := tvPVOutEnv c 0 0 0 0)
      (Δ := tvPVU c.cfg.M) (Δ' := 3 * tvPVU c.cfg.M) (v := tvRecBase (tvParams c.cfg.M) 0)
      (by decide) (by decide) (by omega) (by omega) tvPVEnv_upd.2.2.2.1
      (fun s hs => by
        have h := tvPV_bin_ok isMiniBinOp_add (tvPV_const_ok h1W)
          (tvPV_slot hc hs (i := 0) (by decide) (tvPV_slotEq _).1)
          (by change 1 + (tvParams c.cfg.M).n < 2 ^ c.cfg.W; omega)
        refine ⟨h.1, h.2.trans ?_⟩
        change 1 + (tvParams c.cfg.M).n = tvRecBase (tvParams c.cfg.M) 0
        unfold tvRecBase; omega)
  have s4 : MiniStateOk lib (seqMini ((MiniExpr.var 1 : MiniExpr 7).compile 0) freeFrameProg)
      c.cfg c.dataBits c.witBits
      (fun s => ∃ j t off r, j = (tvParams c.cfg.M).J ∧
        TVPVSt c (tvPVOutEnv c j t off r) (tvPVG c.cfg.M j + tvPVU c.cfg.M) s) _ _ :=
    miniStateOk_returnExpr (Mut := c.Mut) (fp := c.fp) (K := 7) (s0 := c.s0) (vs := c.vs)
      (cs := c.cs) (e := (MiniExpr.var 1 : MiniExpr 7)) (envOf := readEnv c.fp 7)
      (Δ := tvPVG c.cfg.M (tvParams c.cfg.M).J + tvPVU c.cfg.M)
      (PostMem := fun _ _ _ res =>
        res = [tvPVB (tvParamsValid c.cfg.M (tvx c.cfg c.dataBits) (tvParams c.cfg.M))])
      (args := [c.P]) hc.hBound
      (fun s ⟨j, t, off, r, hj, hf⟩ => by
        have hf' : TVPVSt c (tvPVOutEnv c j t off r)
            (tvPVG c.cfg.M (tvParams c.cfg.M).J + tvPVU c.cfg.M) s :=
          tvPV_st_mono hf (le_of_eq (by rw [hj]))
        rw [miniFrameOk_readEnv_eq hf.1]
        have hfit := tvPV_fit hc hf' (by omega)
        exact ⟨hf', trivial, by unfold tvPVU at hfit; omega⟩)
      (fun s s' ⟨j, t, off, r, hj, hf⟩ _ _ => by
        rw [miniFrameOk_readEnv_eq hf.1, hj]
        rfl)
  apply tvPV_post (miniStateOk_seq s1 (miniStateOk_seq s2
    (miniStateOk_seq (tvPV_outerLoop_ok hc hC) s4)))
  · rintro s ⟨res, h1, h2, h3, h4⟩
    exact ⟨res, h1, h2, by omega, h4⟩
  · unfold tvPVBodyT; omega

/-- **`tvParamsValidCode` spec**: on `[P]` with the parameter record of `tvParams M` at `P`
and `tvValid M (tvParams M)`, returns `[if tvParamsValid M x (tvParams M) then 1 else 0]`. -/
theorem tvParamsValid_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} (hC : CoreSpecs lib coreOffs cfg dataBits witBits)
    (hW : TVWidthOk cfg) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib tvParamsValidCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ P, args = [P] ∧ TVParamsMemOk cfg s.mem P (tvParams cfg.M) ∧
            tvValid cfg.M (tvParams cfg.M)) ∧
          s.mem.length + tvParamsValidMem cfg.M + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvParamsValidMem cfg.M ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ P, args = [P] ∧
            res = [if tvParamsValid cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0]))
        (fun _ => tvParamsValidTime cfg.M) := by
  intro Mut args vs r cs
  have hM8 : 25 ≤ tvParamsValidMem cfg.M := by
    have := Nat.one_le_pow 3 (cfg.M + 2) (by omega)
    unfold tvParamsValidMem; omega
  have hT8 : 8 ≤ tvParamsValidTime cfg.M := by
    have := Nat.one_le_pow 3 (cfg.M + 2) (by omega)
    unfold tvParamsValidTime; omega
  have hBase := miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 1) (K := 7)
    (fun _ => tvParamsValidMem cfg.M - 25) (fun _ => tvParamsValidTime cfg.M - 8)
    (body := tvPVBody) (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (PreMem := fun mem args => ∃ P, args = [P] ∧ TVParamsMemOk cfg mem P (tvParams cfg.M) ∧
      tvValid cfg.M (tvParams cfg.M))
    (PostMem := fun _ args _ res => ∃ P, args = [P] ∧
      res = [if tvParamsValid cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0])
    (by decide) (fun _ _ ⟨_, h, _⟩ => by rw [h]; rfl)
    (fun Mut0 a0 vs0 cs0 fp orig s0 _ _ horig _ hBound hfr0 hpre => by
      obtain ⟨P, rfl, hm, hv⟩ := hpre
      intro code hext off ms b rem hcl hrel hlenC hpc ⟨hf0, hmm0⟩ hcont
      have hJ := (tvPV_lens_le hv).2.2.2.2.2.1
      have hTM := (tvPV_lens_le hv).2.2.2.2.1
      have hMm := tvPV_mem_le (M := cfg.M) hJ hTM
      have hTt := tvPV_time_le (M := cfg.M) hJ hTM
      have hs0 : s0.mem.length ≤ ms.mem.length := hf0.2.1.1
      have hc : TVPVHyps ⟨cfg, dataBits, witBits, Mut0, vs0, cs0, fp, orig, s0, P⟩ :=
        ⟨hm, hv, hW, horig, hBound, hfr0, by
          change s0.mem.length + tvPVBodyB cfg.M ≤ cfg.maxMem
          omega⟩
      have henv0 : (fun j : Fin 7 => ([P] : List ℕ).getD j.1 0) = tvPVEnv P 0 0 0 0 0 0 := by
        funext j; fin_cases j <;> rfl
      rw [henv0] at hf0
      exact (tvPV_post (tvPV_body_ok hc hC) (fun _ h => h)
          (show tvPVBodyT cfg.M ≤ tvParamsValidTime cfg.M - 8 by omega))
        hext hcl hrel hlenC hpc hf0 (fun ms' hpc' ⟨res, h1, h2, h3, h4⟩ => hcont ms' hpc'
          ⟨res, h1, h2, by
            change ms'.mem.length ≤ s0.mem.length + tvPVBodyB cfg.M at h3
            omega, ⟨P, rfl, h4⟩⟩))
  have hB := @hBase Mut args vs r cs
  apply tvPV_execMono hB
  · rintro s ⟨hm, hp, hmm⟩
    refine ⟨hm, hp, ?_⟩
    omega
  · rintro s s' - ⟨res, h1, h2, h3, h4, h5⟩
    refine ⟨res, h1, h2, ?_, h4, h5⟩
    omega
  · intro s _
    omega

end TVParamsValid

section TVMode0PayOk

/-! ### `tvMode0PayOkCode`: `[P] → [if tvMode0PayOk M x p then 1 else 0]`

Locals (`K = 6`): `0: P`, `1: lim`, `2: ok`, `3: idx`, `4: jReq`, `5: coord`, where
`lim = jReqBits + coordBits + b * m`. Two `readBEData` calls read `jReq` and `coord` from the
payload (`base = 1`, `limit = n`), then the loop `idx < n` folds the zero-padding check into
`ok := ok * (1 - (1 - (idx < lim)) * data[1 + idx])`. -/

attribute [local irreducible] readBigEndian Nat.clog

/-- Local environment of `tvMode0PayOkCode`. -/
def tvM0Env (P lim ok idx jr co : ℕ) : Fin 6 → ℕ := fun j =>
  match j.1 with
  | 0 => P | 1 => lim | 2 => ok | 3 => idx | 4 => jr | _ => co

theorem tvM0Env_1 (P lim ok idx jr co : ℕ) : tvM0Env P lim ok idx jr co 1 = lim := rfl

theorem tvM0Env_4 (P lim ok idx jr co : ℕ) : tvM0Env P lim ok idx jr co 4 = jr := rfl

theorem tvM0Env_5 (P lim ok idx jr co : ℕ) : tvM0Env P lim ok idx jr co 5 = co := rfl

theorem tvM0Env_upd1 (P lim ok idx jr co v : ℕ) :
    Function.update (tvM0Env P lim ok idx jr co) 1 v = tvM0Env P v ok idx jr co := by
  funext j; fin_cases j <;> rfl

theorem tvM0Env_upd2 (P lim ok idx jr co v : ℕ) :
    Function.update (tvM0Env P lim ok idx jr co) 2 v = tvM0Env P lim v idx jr co := by
  funext j; fin_cases j <;> rfl

theorem tvM0Env_upd3 (P lim ok idx jr co v : ℕ) :
    Function.update (tvM0Env P lim ok idx jr co) 3 v = tvM0Env P lim ok v jr co := by
  funext j; fin_cases j <;> rfl

theorem tvM0Env_upd4 (P lim ok idx jr co v : ℕ) :
    Function.update (tvM0Env P lim ok idx jr co) 4 v = tvM0Env P lim ok idx v co := by
  funext j; fin_cases j <;> rfl

theorem tvM0Env_upd5 (P lim ok idx jr co v : ℕ) :
    Function.update (tvM0Env P lim ok idx jr co) 5 v = tvM0Env P lim ok idx jr v := by
  funext j; fin_cases j <;> rfl

/-- Arguments of the `jReq` read: `[jReqBits, 0, 1, n]`. -/
def tvM0Args1 : List (MiniExpr 6) := [slotE 0 26, .const 0, .const 1, slotE 0 0]

/-- Arguments of the `coord` read: `[coordBits, jReqBits, 1, n]`. -/
def tvM0Args2 : List (MiniExpr 6) := [slotE 0 27, slotE 0 26, .const 1, slotE 0 0]

/-- `lim = jReqBits + coordBits + b * m`. -/
def tvM0LimE : MiniExpr 6 :=
  .bin .add (.bin .add (slotE 0 26) (slotE 0 27)) (.bin .mul (slotE 0 7) (slotE 0 3))

/-- `ok = (jReq < J) * (coord < m) * (lim < n + 1)`. -/
def tvM0OkE : MiniExpr 6 :=
  .bin .mul (.bin .mul (.bin .lt (.var 4) (slotE 0 9)) (.bin .lt (.var 5) (slotE 0 3)))
    (.bin .lt (.var 1) (.bin .add (slotE 0 0) (.const 1)))

/-- Loop condition `idx < n`. -/
def tvM0CondE : MiniExpr 6 := .bin .lt (.var 3) (slotE 0 0)

/-- Loop step `ok * (1 - (1 - (idx < lim)) * data[1 + idx])`. -/
def tvM0StepE : MiniExpr 6 :=
  .bin .mul (.var 2) (.bin .sub (.const 1)
    (.bin .mul (.bin .sub (.const 1) (.bin .lt (.var 3) (.var 1)))
      (.load (.bin .add (.const 1) (.var 3)))))

/-- Loop increment `idx + 1`. -/
def tvM0IncE : MiniExpr 6 := .bin .add (.var 3) (.const 1)

/-- Loop body of `tvMode0PayOkCode`. -/
def tvM0Body : List MiniInstr :=
  seqMini (seqMini (tvM0StepE.compile 0) (setLocalProg 0 2))
    (seqMini (tvM0IncE.compile 0) (setLocalProg 0 3))

/-- Body (after the frame allocation) of `tvMode0PayOkCode`. -/
def tvM0MainBody : List MiniInstr :=
  seqMini (seqMini (compileArgs 0 tvM0Args1)
      (seqMini [⟨.call, coreOffs.offReadBEData⟩] (setLocalProg 0 4)))
    (seqMini (seqMini (compileArgs 0 tvM0Args2)
        (seqMini [⟨.call, coreOffs.offReadBEData⟩] (setLocalProg 0 5)))
      (seqMini (seqMini (tvM0LimE.compile 0) (setLocalProg 0 1))
        (seqMini (seqMini (tvM0OkE.compile 0) (setLocalProg 0 2))
          (seqMini (whileMini (tvM0CondE.compile 0) tvM0Body)
            (seqMini ((MiniExpr.var 2 : MiniExpr 6).compile 0) freeFrameProg)))))

/-- `[P] → [if tvMode0PayOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0]`. -/
def tvMode0PayOkCode : List MiniInstr := seqMini (allocFrameProg 1 6) tvM0MainBody

/-- Memory bound of `tvMode0PayOkCode`. -/
def tvMode0PayOkMem (M : ℕ) : ℕ := 700 * (M + 2) ^ 1

/-- Time bound of `tvMode0PayOkCode`. -/
def tvMode0PayOkTime (M : ℕ) : ℕ := 400 * (M + 2) ^ 1

/-- `maxExtra` of one `readBEData` call (`len ≤ M + 2`). -/
def tvM0CallMem (M : ℕ) : ℕ := (M + 2) * 140 + 226

/-- `maxTime` of one `readBEData` call (`len ≤ M + 2`). -/
def tvM0CallTime (M : ℕ) : ℕ := 2 + 6 * 4 + (20 + (M + 3) * 80)

/-- Memory budget of the body. -/
def tvM0BodyMem (M : ℕ) : ℕ := 600 * (M + 2)

/-- Time budget of the body. -/
def tvM0BodyTime (M : ℕ) : ℕ := 300 * (M + 2)

/-- Memory slack at loop entry. -/
def tvM0Dl (M : ℕ) : ℕ := 2 * tvM0CallMem M + 262

theorem tvM0_defs (M : ℕ) :
    tvM0Dl M = 280 * M + 1274 ∧ tvM0CallMem M = 140 * M + 506 ∧
      tvM0BodyMem M = 600 * M + 1200 ∧ (tvParams M).n = M / 2 := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · unfold tvM0Dl tvM0CallMem; omega
  · unfold tvM0CallMem; omega
  · unfold tvM0BodyMem; omega

/-! #### Pure values -/

/-- `jReq = readFinBE pay jReqBits 0` (`readBEData` with `base = 1`, `limit = n`). -/
abbrev tvM0Jr (cfg : MiniCfg) (dataBits : ℕ → Bool) : ℕ :=
  readBigEndian (tvParams cfg.M).jReqBits
    (fun i => if i < (tvParams cfg.M).n then dataBits (1 + i) else false) 0

/-- `coord = readFinBE pay coordBits jReqBits` (`readBEData` with `base = 1`, `limit = n`). -/
abbrev tvM0Co (cfg : MiniCfg) (dataBits : ℕ → Bool) : ℕ :=
  readBigEndian (tvParams cfg.M).coordBits
    (fun i => if i < (tvParams cfg.M).n then dataBits (1 + i) else false)
    (tvParams cfg.M).jReqBits

/-- `lim = jReqBits + coordBits + b * m`. -/
def tvM0Lim (M : ℕ) : ℕ := (tvParams M).jReqBits + (tvParams M).coordBits +
  (tvParams M).b * (tvParams M).m

/-- The header part of `tvMode0PayOk`. -/
def tvM0C0 (cfg : MiniCfg) (dataBits : ℕ → Bool) : Bool :=
  decide (tvM0Jr cfg dataBits < (tvParams cfg.M).J ∧ tvM0Co cfg dataBits < (tvParams cfg.M).m ∧
    tvM0Lim cfg.M ≤ (tvParams cfg.M).n)

/-- One padding test of `tvMode0PayOk`. -/
def tvM0G (cfg : MiniCfg) (dataBits : ℕ → Bool) : ℕ → Bool :=
  fun j => if tvM0Lim cfg.M ≤ j then !dataBits (1 + j) else true

/-- The `ok` accumulator after `idx` loop iterations. -/
def tvM0Acc (cfg : MiniCfg) (dataBits : ℕ → Bool) (idx : ℕ) : ℕ :=
  if (tvM0C0 cfg dataBits && (List.range idx).all (tvM0G cfg dataBits)) then 1 else 0

attribute [local irreducible] tvM0Acc

/-- Loop-time environment. -/
def tvM0E (cfg : MiniCfg) (dataBits : ℕ → Bool) (P ok idx : ℕ) : Fin 6 → ℕ :=
  tvM0Env P (tvM0Lim cfg.M) ok idx (tvM0Jr cfg dataBits) (tvM0Co cfg dataBits)

theorem tvM0E_3 (cfg : MiniCfg) (dataBits : ℕ → Bool) (P ok idx : ℕ) :
    tvM0E cfg dataBits P ok idx 3 = idx := rfl

theorem tvM0E_upd2 (cfg : MiniCfg) (dataBits : ℕ → Bool) (P ok idx v : ℕ) :
    Function.update (tvM0E cfg dataBits P ok idx) 2 v = tvM0E cfg dataBits P v idx :=
  tvM0Env_upd2 _ _ _ _ _ _ _

theorem tvM0E_upd3 (cfg : MiniCfg) (dataBits : ℕ → Bool) (P ok idx v : ℕ) :
    Function.update (tvM0E cfg dataBits P ok idx) 3 v = tvM0E cfg dataBits P ok v :=
  tvM0Env_upd3 _ _ _ _ _ _ _

theorem tvM0Acc_le_one (cfg : MiniCfg) (dataBits : ℕ → Bool) (idx : ℕ) :
    tvM0Acc cfg dataBits idx ≤ 1 := by
  unfold tvM0Acc; split <;> omega

theorem tvM0_ite3 (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    (if a then 1 else 0) * (if b then 1 else 0) * (if c then 1 else 0) =
      if decide (a ∧ b ∧ c) = true then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

theorem tvM0_acc0 (cfg : MiniCfg) (dataBits : ℕ → Bool) :
    (if tvM0Jr cfg dataBits < (tvParams cfg.M).J then 1 else 0) *
        (if tvM0Co cfg dataBits < (tvParams cfg.M).m then 1 else 0) *
        (if tvM0Lim cfg.M < (tvParams cfg.M).n + 1 then 1 else 0) =
      tvM0Acc cfg dataBits 0 := by
  rw [tvM0_ite3]
  unfold tvM0Acc tvM0C0
  simp only [Nat.lt_add_one_iff, List.range_zero, List.all_nil, Bool.and_true]

theorem tvM0_stepVal (c d : Bool) (lim idx : ℕ) :
    (if c = true then 1 else 0) *
        (1 - (1 - (if idx < lim then 1 else 0)) * (if d = true then 1 else 0)) =
      if (c && (if lim ≤ idx then !d else true)) = true then 1 else 0 := by
  by_cases h : idx < lim
  · rw [if_pos h, if_neg (Nat.not_le.mpr h)]
    cases c <;> cases d <;> decide
  · rw [if_neg h, if_pos (Nat.not_lt.mp h)]
    cases c <;> cases d <;> decide

theorem tvM0Acc_step (cfg : MiniCfg) (dataBits : ℕ → Bool) (idx : ℕ) :
    tvM0Acc cfg dataBits idx *
        (1 - (1 - (if idx < tvM0Lim cfg.M then 1 else 0)) *
          (if dataBits (1 + idx) = true then 1 else 0)) =
      tvM0Acc cfg dataBits (idx + 1) := by
  have h : tvM0Acc cfg dataBits (idx + 1) =
      if ((tvM0C0 cfg dataBits && (List.range idx).all (tvM0G cfg dataBits)) &&
        tvM0G cfg dataBits idx) = true then 1 else 0 := by
    unfold tvM0Acc
    rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_assoc]
  rw [h]
  unfold tvM0Acc
  exact tvM0_stepVal (tvM0C0 cfg dataBits && (List.range idx).all (tvM0G cfg dataBits))
    (dataBits (1 + idx)) (tvM0Lim cfg.M) idx

theorem tvM0Acc_final (cfg : MiniCfg) (dataBits : ℕ → Bool) :
    tvM0Acc cfg dataBits (tvParams cfg.M).n =
      if tvMode0PayOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0 := by
  have hpt : ∀ idx ∈ List.range (tvParams cfg.M).n, tvM0G cfg dataBits idx =
      (if (tvParams cfg.M).jReqBits + (tvParams cfg.M).coordBits +
          (tvParams cfg.M).b * (tvParams cfg.M).m ≤ idx then
        !tvX (tvx cfg dataBits) (1 + idx) else true) := by
    intro idx hidx
    rw [List.mem_range] at hidx
    have h1 : 1 + idx < cfg.M := by
      have : (tvParams cfg.M).n = cfg.M / 2 := rfl
      have := cfg.hM4
      omega
    rw [tvX_tvx, if_pos h1]
    rfl
  have hall : (List.range (tvParams cfg.M).n).all (tvM0G cfg dataBits) =
      (List.range (tvParams cfg.M).n).all (fun idx =>
        if (tvParams cfg.M).jReqBits + (tvParams cfg.M).coordBits +
            (tvParams cfg.M).b * (tvParams cfg.M).m ≤ idx then
          !tvX (tvx cfg dataBits) (1 + idx) else true) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun h idx hi => by rw [← hpt idx hi]; exact h idx hi,
      fun h idx hi => by rw [hpt idx hi]; exact h idx hi⟩
  unfold tvM0Acc tvM0C0 tvMode0PayOk
  rw [hall, readFinBE_tvPay, readFinBE_tvPay]
  rfl

/-! #### Bounds -/

/-- Size facts on `tvParams` used by `tvMode0PayOkCode`. -/
structure TVM0Bounds (cfg : MiniCfg) : Prop where
  hj : (tvParams cfg.M).jReqBits ≤ cfg.M + 2
  hc : (tvParams cfg.M).coordBits ≤ cfg.M + 2
  hjW : (tvParams cfg.M).jReqBits < cfg.W
  hcW : (tvParams cfg.M).coordBits < cfg.W
  hbm : (tvParams cfg.M).b * (tvParams cfg.M).m ≤ cfg.M
  hpay : 1 + (tvParams cfg.M).n ≤ cfg.M
  hlin : 8 * (cfg.M + 1) < 2 ^ cfg.W

theorem tvM0_bm_le {M : ℕ} (hv : tvValid M (tvParams M)) :
    (tvParams M).b * (tvParams M).m + (tvParams M).m ≤ M := by
  have h1 := tvValid_recBits_le hv
  have h2 : (tvParams M).a ≤ (tvParams M).a * (tvParams M).Q := by
    rw [show (tvParams M).Q = 2 ^ (tvParams M).logQ from rfl]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h3 : (tvParams M).recBits = (tvParams M).jBlkBits + (tvParams M).tPosBits + 1 +
      (tvParams M).rPrefLen + (tvParams M).a * (tvParams M).Q + (tvParams M).densBits +
      (tvParams M).T * (tvParams M).trialBits := rfl
  have h4 : (tvParams M).a = (tvParams M).b * (tvParams M).m + (tvParams M).m := by
    rw [show (tvParams M).a = ((tvParams M).b + 1) * (tvParams M).m from rfl, Nat.add_mul,
      Nat.one_mul]
  omega

theorem tvM0_lin {cfg : MiniCfg} (hW : TVWidthOk cfg) : 8 * (cfg.M + 1) < 2 ^ cfg.W := by
  have h8 : 2 ^ 3 ≤ 2 ^ 200 := Nat.pow_le_pow_right (by decide) (by decide)
  have h : 8 * (cfg.M + 1) ≤ 2 ^ 200 * (cfg.M + 1) := Nat.mul_le_mul_right _ h8
  exact lt_of_le_of_lt h hW.hRoot

theorem tvM0_bounds {cfg : MiniCfg} (hv : tvValid cfg.M (tvParams cfg.M)) (hW : TVWidthOk cfg) :
    TVM0Bounds cfg := by
  have hL : Nat.clog 2 (cfg.M + 2) < cfg.W := by have := hW.hIrred; omega
  have hLM : Nat.clog 2 (cfg.M + 2) ≤ cfg.M + 2 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have hJ : (tvParams cfg.M).J ≤ cfg.M := tvValid_J_le hv
  have hbm := tvM0_bm_le hv
  have hm : (tvParams cfg.M).m ≤ cfg.M := by omega
  have hj : (tvParams cfg.M).jReqBits ≤ Nat.clog 2 (cfg.M + 2) := by
    simp only [tvParams] at hJ ⊢
    exact Nat.clog_mono_right 2 (by omega)
  have hc : (tvParams cfg.M).coordBits ≤ Nat.clog 2 (cfg.M + 2) := by
    simp only [tvParams] at hm ⊢
    exact Nat.clog_mono_right 2 (by omega)
  exact ⟨by omega, by omega, by omega, by omega, by omega, hv.pay, tvM0_lin hW⟩

/-! #### Expressions -/

theorem tvM0_slot {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ} {P : ℕ}
    (hm : TVParamsMemOk cfg mem P (tvParams cfg.M)) (lim ok idx jr co : ℕ) {i : ℕ}
    (hi : i < tvSlots) :
    (slotE (0 : Fin 6) i).eval cfg witBits mem (tvM0Env P lim ok idx jr co) =
        (tvParams cfg.M).slot i ∧
      (slotE (0 : Fin 6) i).safe cfg witBits mem (tvM0Env P lim ok idx jr co) :=
  slotE_eval_safe rfl hm hi

theorem tvM0_limE {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ} {P : ℕ}
    (hm : TVParamsMemOk cfg mem P (tvParams cfg.M)) (lim ok idx jr co : ℕ)
    (hb : (tvParams cfg.M).jReqBits + (tvParams cfg.M).coordBits +
      (tvParams cfg.M).b * (tvParams cfg.M).m < 2 ^ cfg.W) :
    tvM0LimE.eval cfg witBits mem (tvM0Env P lim ok idx jr co) = tvM0Lim cfg.M ∧
      tvM0LimE.safe cfg witBits mem (tvM0Env P lim ok idx jr co) := by
  have h26 := tvM0_slot (witBits := witBits) hm lim ok idx jr co (i := 26) (by decide)
  have h27 := tvM0_slot (witBits := witBits) hm lim ok idx jr co (i := 27) (by decide)
  have h7 := tvM0_slot (witBits := witBits) hm lim ok idx jr co (i := 7) (by decide)
  have h3 := tvM0_slot (witBits := witBits) hm lim ok idx jr co (i := 3) (by decide)
  have e26 : (slotE (0 : Fin 6) 26).eval cfg witBits mem (tvM0Env P lim ok idx jr co) =
      (tvParams cfg.M).jReqBits := h26.1
  have e27 : (slotE (0 : Fin 6) 27).eval cfg witBits mem (tvM0Env P lim ok idx jr co) =
      (tvParams cfg.M).coordBits := h27.1
  have e7 : (slotE (0 : Fin 6) 7).eval cfg witBits mem (tvM0Env P lim ok idx jr co) =
      (tvParams cfg.M).b := h7.1
  have e3 : (slotE (0 : Fin 6) 3).eval cfg witBits mem (tvM0Env P lim ok idx jr co) =
      (tvParams cfg.M).m := h3.1
  refine ⟨?_, ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], h26.2, h27.2, ?_⟩,
    ⟨by simp [isMiniBinOp], h7.2, h3.2, ?_⟩, ?_⟩⟩
  · simp only [tvM0LimE, MiniExpr.eval, miniBinEval, e26, e27, e7, e3, tvM0Lim]
  · simp only [MiniBinSafe, e26, e27]; omega
  · simp only [MiniBinSafe, e7, e3]; omega
  · simp only [MiniBinSafe, MiniExpr.eval, miniBinEval, e26, e27, e7, e3]; omega

theorem tvM0_okE {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ} {P : ℕ}
    (hm : TVParamsMemOk cfg mem P (tvParams cfg.M)) (lim ok idx jr co : ℕ)
    (hW1 : 1 < 2 ^ cfg.W) (hnW : (tvParams cfg.M).n + 1 < 2 ^ cfg.W) :
    tvM0OkE.eval cfg witBits mem (tvM0Env P lim ok idx jr co) =
        (if jr < (tvParams cfg.M).J then 1 else 0) * (if co < (tvParams cfg.M).m then 1 else 0) *
          (if lim < (tvParams cfg.M).n + 1 then 1 else 0) ∧
      tvM0OkE.safe cfg witBits mem (tvM0Env P lim ok idx jr co) := by
  have h9 := tvM0_slot (witBits := witBits) hm lim ok idx jr co (i := 9) (by decide)
  have h3 := tvM0_slot (witBits := witBits) hm lim ok idx jr co (i := 3) (by decide)
  have h0 := tvM0_slot (witBits := witBits) hm lim ok idx jr co (i := 0) (by decide)
  have e9 : (slotE (0 : Fin 6) 9).eval cfg witBits mem (tvM0Env P lim ok idx jr co) =
      (tvParams cfg.M).J := h9.1
  have e3 : (slotE (0 : Fin 6) 3).eval cfg witBits mem (tvM0Env P lim ok idx jr co) =
      (tvParams cfg.M).m := h3.1
  have e0 : (slotE (0 : Fin 6) 0).eval cfg witBits mem (tvM0Env P lim ok idx jr co) =
      (tvParams cfg.M).n := h0.1
  have ha : (if jr < (tvParams cfg.M).J then 1 else 0) *
      (if co < (tvParams cfg.M).m then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hc : (if lim < (tvParams cfg.M).n + 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hac := Nat.mul_le_mul ha hc
  refine ⟨?_, ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp],
    ⟨by simp [isMiniBinOp], trivial, h9.2, trivial⟩,
    ⟨by simp [isMiniBinOp], trivial, h3.2, trivial⟩, ?_⟩,
    ⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp], h0.2, hW1, ?_⟩, trivial⟩, ?_⟩⟩
  · simp only [tvM0OkE, MiniExpr.eval, miniBinEval, e9, e3, e0, tvM0Env_1, tvM0Env_4, tvM0Env_5]
  · simp only [MiniBinSafe, MiniExpr.eval, miniBinEval, e9, e3, tvM0Env_4, tvM0Env_5]; omega
  · simp only [MiniBinSafe, MiniExpr.eval, e0]; omega
  · simp only [MiniBinSafe, MiniExpr.eval, miniBinEval, e9, e3, e0, tvM0Env_1, tvM0Env_4,
      tvM0Env_5]
    omega

theorem tvM0_condE {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ} {P : ℕ}
    (hm : TVParamsMemOk cfg mem P (tvParams cfg.M)) (lim ok idx jr co : ℕ) :
    tvM0CondE.eval cfg witBits mem (tvM0Env P lim ok idx jr co) =
        (if idx < (tvParams cfg.M).n then 1 else 0) ∧
      tvM0CondE.safe cfg witBits mem (tvM0Env P lim ok idx jr co) := by
  have h0 := tvM0_slot (witBits := witBits) hm lim ok idx jr co (i := 0) (by decide)
  have e0 : (slotE (0 : Fin 6) 0).eval cfg witBits mem (tvM0Env P lim ok idx jr co) =
      (tvParams cfg.M).n := h0.1
  refine ⟨?_, by simp [isMiniBinOp], trivial, h0.2, trivial⟩
  change (if idx < (slotE (0 : Fin 6) 0).eval cfg witBits mem (tvM0Env P lim ok idx jr co)
    then 1 else 0) = _
  rw [e0]

theorem tvM0_stepE {cfg : MiniCfg} {witBits dataBits : ℕ → Bool} {mem : List ℕ}
    (P lim ok idx jr co : ℕ) (hok : ok ≤ 1) (hidx : 1 + idx < cfg.M) (hlen : cfg.M < mem.length)
    (hbit : mem.getD (1 + idx) 0 = if dataBits (1 + idx) then 1 else 0) (hW1 : 1 < 2 ^ cfg.W)
    (hiW : 1 + idx < 2 ^ cfg.W) :
    tvM0StepE.eval cfg witBits mem (tvM0Env P lim ok idx jr co) =
        ok * (1 - (1 - (if idx < lim then 1 else 0)) * (if dataBits (1 + idx) then 1 else 0)) ∧
      tvM0StepE.safe cfg witBits mem (tvM0Env P lim ok idx jr co) := by
  have hl1 : (1 - (if idx < lim then 1 else 0)) * (if dataBits (1 + idx) then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  have hs1 : 1 - (1 - (if idx < lim then 1 else 0)) * (if dataBits (1 + idx) then 1 else 0) ≤ 1 :=
    by omega
  have hm2 := Nat.mul_le_mul hok hs1
  refine ⟨?_, ⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp], hW1,
    ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], hW1,
      ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, trivial⟩,
      ⟨⟨by simp [isMiniBinOp], hW1, trivial, hiW⟩, show 1 + idx < mem.length by omega,
        show 1 + idx ≠ cfg.M by omega⟩, ?_⟩, trivial⟩, ?_⟩⟩
  · change ok * (1 - (1 - (if idx < lim then 1 else 0)) * mem.getD (1 + idx) 0) = _
    rw [hbit]
  · change (1 - (if idx < lim then 1 else 0)) * mem.getD (1 + idx) 0 < 2 ^ cfg.W
    rw [hbit]; omega
  · change ok * (1 - (1 - (if idx < lim then 1 else 0)) * mem.getD (1 + idx) 0) < 2 ^ cfg.W
    rw [hbit]; omega

theorem tvM0_incE {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ}
    (P lim ok idx jr co : ℕ) (hW1 : 1 < 2 ^ cfg.W) (hiW : idx + 1 < 2 ^ cfg.W) :
    tvM0IncE.eval cfg witBits mem (tvM0Env P lim ok idx jr co) = idx + 1 ∧
      tvM0IncE.safe cfg witBits mem (tvM0Env P lim ok idx jr co) :=
  ⟨rfl, Or.inl rfl, trivial, hW1, hiW⟩

theorem tvM0_condE' {cfg : MiniCfg} {witBits dataBits : ℕ → Bool} {mem : List ℕ} {P : ℕ}
    (hm : TVParamsMemOk cfg mem P (tvParams cfg.M)) (ok idx : ℕ) :
    tvM0CondE.eval cfg witBits mem (tvM0E cfg dataBits P ok idx) =
        (if idx < (tvParams cfg.M).n then 1 else 0) ∧
      tvM0CondE.safe cfg witBits mem (tvM0E cfg dataBits P ok idx) :=
  tvM0_condE hm _ _ _ _ _

theorem tvM0_incE' {cfg : MiniCfg} {witBits dataBits : ℕ → Bool} {mem : List ℕ}
    (P ok idx : ℕ) (hW1 : 1 < 2 ^ cfg.W) (hiW : idx + 1 < 2 ^ cfg.W) :
    tvM0IncE.eval cfg witBits mem (tvM0E cfg dataBits P ok idx) = idx + 1 ∧
      tvM0IncE.safe cfg witBits mem (tvM0E cfg dataBits P ok idx) :=
  tvM0_incE _ _ _ _ _ _ hW1 hiW

/-! #### Body steps -/

/-- Shared hypotheses of the `tvMode0PayOkCode` body. -/
structure TVM0Ctx (cfg : MiniCfg) (fp : ℕ) (orig s0 : MiniState) (P : ℕ) : Prop where
  hfp : orig.mem.length + 2 = fp
  hfr0 : MemFrame cfg.M (fun _ => False) orig s0
  hPm : TVParamsMemOk cfg orig.mem P (tvParams cfg.M)
  hv : tvValid cfg.M (tvParams cfg.M)
  hW : TVWidthOk cfg

theorem TVM0Ctx.pm {cfg : MiniCfg} {fp : ℕ} {orig s0 : MiniState} {P : ℕ}
    (hx : TVM0Ctx cfg fp orig s0 P) {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {env : Fin 6 → ℕ} {vs cs : List ℕ} {Δ : ℕ} {s : MiniState}
    (hf : FrameInv cfg Mut dataBits witBits fp 6 s0 env vs cs Δ s) :
    TVParamsMemOk cfg s.mem P (tvParams cfg.M) := by
  have hm0 := tvParamsMemOk_frameFalse hx.hfr0 hx.hPm
  refine ⟨hx.hPm.1, fun i hi => ?_⟩
  obtain ⟨hlt, hne, _⟩ := hx.hPm.2 i hi
  obtain ⟨hlt0, _, hv0⟩ := hm0.2 i hi
  have := hx.hfp
  refine ⟨lt_of_lt_of_le hlt0 hf.2.1.1, hne, ?_⟩
  rw [List.getD_eq_getElem?_getD, hf.2.1.2 _ hlt0 (by omega) hne,
    ← List.getD_eq_getElem?_getD]
  exact hv0

/-- Body state: frame invariant plus the body memory budget. -/
abbrev tvM0St (cfg : MiniCfg) (Mut : ℕ → Prop) (dataBits witBits : ℕ → Bool) (fp : ℕ)
    (s0 : MiniState) (vs cs : List ℕ) (env : Fin 6 → ℕ) (Δ : ℕ) (s : MiniState) : Prop :=
  FrameInv cfg Mut dataBits witBits fp 6 s0 env vs cs Δ s ∧
    s0.mem.length + tvM0BodyMem cfg.M ≤ cfg.maxMem

theorem tvM0_ev1 {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ} {P : ℕ}
    (hm : TVParamsMemOk cfg mem P (tvParams cfg.M)) :
    evalArgs cfg witBits mem (tvM0Env P 0 0 0 0 0) tvM0Args1 =
      [(tvParams cfg.M).jReqBits, 0, 1, (tvParams cfg.M).n] := by
  have e26 : (slotE (0 : Fin 6) 26).eval cfg witBits mem (tvM0Env P 0 0 0 0 0) =
      (tvParams cfg.M).jReqBits := (tvM0_slot hm 0 0 0 0 0 (i := 26) (by decide)).1
  have e0 : (slotE (0 : Fin 6) 0).eval cfg witBits mem (tvM0Env P 0 0 0 0 0) =
      (tvParams cfg.M).n := (tvM0_slot hm 0 0 0 0 0 (i := 0) (by decide)).1
  dsimp only [tvM0Args1, evalArgs, List.map]
  rw [e26, e0]; rfl

theorem tvM0_ev2 {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ} {P jr : ℕ}
    (hm : TVParamsMemOk cfg mem P (tvParams cfg.M)) :
    evalArgs cfg witBits mem (tvM0Env P 0 0 0 jr 0) tvM0Args2 =
      [(tvParams cfg.M).coordBits, (tvParams cfg.M).jReqBits, 1, (tvParams cfg.M).n] := by
  have e27 : (slotE (0 : Fin 6) 27).eval cfg witBits mem (tvM0Env P 0 0 0 jr 0) =
      (tvParams cfg.M).coordBits := (tvM0_slot hm 0 0 0 jr 0 (i := 27) (by decide)).1
  have e26 : (slotE (0 : Fin 6) 26).eval cfg witBits mem (tvM0Env P 0 0 0 jr 0) =
      (tvParams cfg.M).jReqBits := (tvM0_slot hm 0 0 0 jr 0 (i := 26) (by decide)).1
  have e0 : (slotE (0 : Fin 6) 0).eval cfg witBits mem (tvM0Env P 0 0 0 jr 0) =
      (tvParams cfg.M).n := (tvM0_slot hm 0 0 0 jr 0 (i := 0) (by decide)).1
  dsimp only [tvM0Args2, evalArgs, List.map]
  rw [e27, e26, e0]; rfl

theorem tvM0_rv1 {cfg : MiniCfg} {dataBits : ℕ → Bool} {rv len off base limit : ℕ}
    (hargs : [(tvParams cfg.M).jReqBits, 0, 1, (tvParams cfg.M).n] = [len, off, base, limit])
    (hres : [rv] =
      [readBigEndian len (fun i => if i < limit then dataBits (base + i) else false) off]) :
    rv = tvM0Jr cfg dataBits := by
  simp only [List.cons.injEq, and_true] at hargs hres
  obtain ⟨h1, h2, h3, h4⟩ := hargs
  rw [hres, ← h1, ← h2, ← h3, ← h4]

theorem tvM0_rv2 {cfg : MiniCfg} {dataBits : ℕ → Bool} {rv len off base limit : ℕ}
    (hargs : [(tvParams cfg.M).coordBits, (tvParams cfg.M).jReqBits, 1, (tvParams cfg.M).n] =
      [len, off, base, limit])
    (hres : [rv] =
      [readBigEndian len (fun i => if i < limit then dataBits (base + i) else false) off]) :
    rv = tvM0Co cfg dataBits := by
  simp only [List.cons.injEq, and_true] at hargs hres
  obtain ⟨h1, h2, h3, h4⟩ := hargs
  rw [hres, ← h1, ← h2, ← h3, ← h4]

theorem tvM0_call1P {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ}
    {orig s0 : MiniState} {vs cs : List ℕ} {P : ℕ} (hx : TVM0Ctx cfg fp orig s0 P)
    (s : MiniState) (hs : tvM0St cfg Mut dataBits witBits fp s0 vs cs (tvM0Env P 0 0 0 0 0) 0 s) :
    FrameInv cfg Mut dataBits witBits fp 6 s0 (readEnv fp 6 s) vs cs 0 s ∧
      argsSafe cfg witBits s.mem (readEnv fp 6 s) tvM0Args1 ∧
      (∃ len off base limit, evalArgs cfg witBits s.mem (readEnv fp 6 s) tvM0Args1 =
          [len, off, base, limit] ∧ 2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
        off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W) ∧
      6 + 4 + 14 * 4 + ((evalArgs cfg witBits s.mem (readEnv fp 6 s) tvM0Args1).getD 0 0 * 140 +
        160) ≤ tvM0CallMem cfg.M ∧
      2 + 6 * 4 + (20 + ((evalArgs cfg witBits s.mem (readEnv fp 6 s) tvM0Args1).getD 0 0 + 1) *
        80) ≤ tvM0CallTime cfg.M ∧
      s.mem.length + argsMemCost tvM0Args1 + (6 + 4 + 14 * 4 +
        ((evalArgs cfg witBits s.mem (readEnv fp 6 s) tvM0Args1).getD 0 0 * 140 + 160)) + 20 ≤
        cfg.maxMem := by
  obtain ⟨hf, hm⟩ := hs
  have hb := tvM0_bounds hx.hv hx.hW
  have := hb.hj
  have := hb.hlin
  obtain ⟨_, _, _, _⟩ := tvM0_defs cfg.M
  have : argsMemCost tvM0Args1 = 32 := rfl
  have hpm := hx.pm hf
  have := hf.2.2
  rw [miniFrameOk_readEnv_eq hf.1, tvM0_ev1 hpm]
  refine ⟨hf, ⟨(tvM0_slot hpm 0 0 0 0 0 (i := 26) (by decide)).2, Nat.two_pow_pos _,
    show 1 < 2 ^ cfg.W by omega, (tvM0_slot hpm 0 0 0 0 0 (i := 0) (by decide)).2, trivial⟩,
    ⟨(tvParams cfg.M).jReqBits, 0, 1, (tvParams cfg.M).n, rfl,
      Nat.pow_lt_pow_right (by decide) hb.hjW, hb.hpay, by omega, by omega⟩, ?_, ?_, ?_⟩
  · change 6 + 4 + 14 * 4 + ((tvParams cfg.M).jReqBits * 140 + 160) ≤ tvM0CallMem cfg.M
    omega
  · change 2 + 6 * 4 + (20 + ((tvParams cfg.M).jReqBits + 1) * 80) ≤ tvM0CallTime cfg.M
    unfold tvM0CallTime; omega
  · change s.mem.length + argsMemCost tvM0Args1 +
      (6 + 4 + 14 * 4 + ((tvParams cfg.M).jReqBits * 140 + 160)) + 20 ≤ cfg.maxMem
    omega

theorem tvM0_call1Q {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ}
    {orig s0 : MiniState} {vs cs : List ℕ} {P : ℕ} (hx : TVM0Ctx cfg fp orig s0 P)
    (s s' : MiniState) (rv : ℕ)
    (hs : tvM0St cfg Mut dataBits witBits fp s0 vs cs (tvM0Env P 0 0 0 0 0) 0 s)
    (hf' : FrameInv cfg Mut dataBits witBits fp 6 s0 (Function.update (readEnv fp 6 s) 4 rv)
      vs cs (0 + argsMemCost tvM0Args1 + tvM0CallMem cfg.M + 12) s')
    (hpost : ∃ len off base limit, evalArgs cfg witBits s.mem (readEnv fp 6 s) tvM0Args1 =
        [len, off, base, limit] ∧
      [rv] = [readBigEndian len (fun i => if i < limit then dataBits (base + i) else false) off]) :
    tvM0St cfg Mut dataBits witBits fp s0 vs cs (tvM0Env P 0 0 0 (tvM0Jr cfg dataBits) 0)
      (tvM0CallMem cfg.M + 44) s' := by
  obtain ⟨hf, hm⟩ := hs
  have : argsMemCost tvM0Args1 = 32 := rfl
  have hlen' := hf'.2.2
  rw [miniFrameOk_readEnv_eq hf.1, tvM0_ev1 (hx.pm hf)] at hpost
  rw [miniFrameOk_readEnv_eq hf.1, tvM0Env_upd4] at hf'
  obtain ⟨_, _, _, _, hargs, hres⟩ := hpost
  rw [tvM0_rv1 hargs hres] at hf'
  exact ⟨⟨hf'.1, hf'.2.1, by omega⟩, hm⟩

theorem tvM0_call1 {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ} {P : ℕ}
    (hC : CoreSpecs lib coreOffs cfg dataBits witBits) (hx : TVM0Ctx cfg fp orig s0 P) :
    MiniStateOk lib
      (seqMini (compileArgs 0 tvM0Args1)
        (seqMini [⟨.call, coreOffs.offReadBEData⟩] (setLocalProg 0 (4 : Fin 6).1)))
      cfg dataBits witBits
      (tvM0St cfg Mut dataBits witBits fp s0 vs cs (tvM0Env P 0 0 0 0 0) 0)
      (tvM0St cfg Mut dataBits witBits fp s0 vs cs (tvM0Env P 0 0 0 (tvM0Jr cfg dataBits) 0)
        (tvM0CallMem cfg.M + 44))
      (argsTimeCost tvM0Args1 + tvM0CallTime cfg.M + 7) := by
  intro _ hext
  exact (miniStateOk_callSet (Mut := Mut) (fp := fp) (K := 6) (s0 := s0) (vs := vs) (cs := cs)
    (Δ := 0) (i := 4) (argEs := tvM0Args1) (envOf := readEnv fp 6)
    (maxExtra := tvM0CallMem cfg.M) (maxTime := tvM0CallTime cfg.M) hC.specReadBEData
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
    (fun s hs => tvM0_call1P hx s hs)
    (fun s s' rv hs hf' _ hpost => tvM0_call1Q hx s s' rv hs hf' hpost)) hext

theorem tvM0_call2P {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ}
    {orig s0 : MiniState} {vs cs : List ℕ} {P : ℕ} (hx : TVM0Ctx cfg fp orig s0 P)
    (s : MiniState) (hs : tvM0St cfg Mut dataBits witBits fp s0 vs cs
      (tvM0Env P 0 0 0 (tvM0Jr cfg dataBits) 0) (tvM0CallMem cfg.M + 44) s) :
    FrameInv cfg Mut dataBits witBits fp 6 s0 (readEnv fp 6 s) vs cs
        (tvM0CallMem cfg.M + 44) s ∧
      argsSafe cfg witBits s.mem (readEnv fp 6 s) tvM0Args2 ∧
      (∃ len off base limit, evalArgs cfg witBits s.mem (readEnv fp 6 s) tvM0Args2 =
          [len, off, base, limit] ∧ 2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
        off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W) ∧
      6 + 4 + 14 * 4 + ((evalArgs cfg witBits s.mem (readEnv fp 6 s) tvM0Args2).getD 0 0 * 140 +
        160) ≤ tvM0CallMem cfg.M ∧
      2 + 6 * 4 + (20 + ((evalArgs cfg witBits s.mem (readEnv fp 6 s) tvM0Args2).getD 0 0 + 1) *
        80) ≤ tvM0CallTime cfg.M ∧
      s.mem.length + argsMemCost tvM0Args2 + (6 + 4 + 14 * 4 +
        ((evalArgs cfg witBits s.mem (readEnv fp 6 s) tvM0Args2).getD 0 0 * 140 + 160)) + 20 ≤
        cfg.maxMem := by
  obtain ⟨hf, hm⟩ := hs
  have hb := tvM0_bounds hx.hv hx.hW
  have := hb.hj
  have := hb.hc
  have := hb.hlin
  obtain ⟨_, _, _, _⟩ := tvM0_defs cfg.M
  have : argsMemCost tvM0Args2 = 44 := rfl
  have hpm := hx.pm hf
  have := hf.2.2
  rw [miniFrameOk_readEnv_eq hf.1, tvM0_ev2 hpm]
  refine ⟨hf, ⟨(tvM0_slot hpm 0 0 0 _ 0 (i := 27) (by decide)).2,
    (tvM0_slot hpm 0 0 0 _ 0 (i := 26) (by decide)).2, show 1 < 2 ^ cfg.W by omega,
    (tvM0_slot hpm 0 0 0 _ 0 (i := 0) (by decide)).2, trivial⟩,
    ⟨(tvParams cfg.M).coordBits, (tvParams cfg.M).jReqBits, 1, (tvParams cfg.M).n, rfl,
      Nat.pow_lt_pow_right (by decide) hb.hcW, hb.hpay, by omega, by omega⟩, ?_, ?_, ?_⟩
  · change 6 + 4 + 14 * 4 + ((tvParams cfg.M).coordBits * 140 + 160) ≤ tvM0CallMem cfg.M
    omega
  · change 2 + 6 * 4 + (20 + ((tvParams cfg.M).coordBits + 1) * 80) ≤ tvM0CallTime cfg.M
    unfold tvM0CallTime; omega
  · change s.mem.length + argsMemCost tvM0Args2 +
      (6 + 4 + 14 * 4 + ((tvParams cfg.M).coordBits * 140 + 160)) + 20 ≤ cfg.maxMem
    omega

theorem tvM0_call2Q {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ}
    {orig s0 : MiniState} {vs cs : List ℕ} {P : ℕ} (hx : TVM0Ctx cfg fp orig s0 P)
    (s s' : MiniState) (rv : ℕ)
    (hs : tvM0St cfg Mut dataBits witBits fp s0 vs cs
      (tvM0Env P 0 0 0 (tvM0Jr cfg dataBits) 0) (tvM0CallMem cfg.M + 44) s)
    (hf' : FrameInv cfg Mut dataBits witBits fp 6 s0 (Function.update (readEnv fp 6 s) 5 rv)
      vs cs (tvM0CallMem cfg.M + 44 + argsMemCost tvM0Args2 + tvM0CallMem cfg.M + 12) s')
    (hpost : ∃ len off base limit, evalArgs cfg witBits s.mem (readEnv fp 6 s) tvM0Args2 =
        [len, off, base, limit] ∧
      [rv] = [readBigEndian len (fun i => if i < limit then dataBits (base + i) else false) off]) :
    tvM0St cfg Mut dataBits witBits fp s0 vs cs
      (tvM0Env P 0 0 0 (tvM0Jr cfg dataBits) (tvM0Co cfg dataBits))
      (2 * tvM0CallMem cfg.M + 100) s' := by
  obtain ⟨hf, hm⟩ := hs
  have : argsMemCost tvM0Args2 = 44 := rfl
  have hlen' := hf'.2.2
  rw [miniFrameOk_readEnv_eq hf.1, tvM0_ev2 (hx.pm hf)] at hpost
  rw [miniFrameOk_readEnv_eq hf.1, tvM0Env_upd5] at hf'
  obtain ⟨_, _, _, _, hargs, hres⟩ := hpost
  rw [tvM0_rv2 hargs hres] at hf'
  exact ⟨⟨hf'.1, hf'.2.1, by omega⟩, hm⟩

theorem tvM0_call2 {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ} {P : ℕ}
    (hC : CoreSpecs lib coreOffs cfg dataBits witBits) (hx : TVM0Ctx cfg fp orig s0 P) :
    MiniStateOk lib
      (seqMini (compileArgs 0 tvM0Args2)
        (seqMini [⟨.call, coreOffs.offReadBEData⟩] (setLocalProg 0 (5 : Fin 6).1)))
      cfg dataBits witBits
      (tvM0St cfg Mut dataBits witBits fp s0 vs cs (tvM0Env P 0 0 0 (tvM0Jr cfg dataBits) 0)
        (tvM0CallMem cfg.M + 44))
      (tvM0St cfg Mut dataBits witBits fp s0 vs cs
        (tvM0Env P 0 0 0 (tvM0Jr cfg dataBits) (tvM0Co cfg dataBits))
        (2 * tvM0CallMem cfg.M + 100))
      (argsTimeCost tvM0Args2 + tvM0CallTime cfg.M + 7) := by
  intro _ hext
  exact (miniStateOk_callSet (Mut := Mut) (fp := fp) (K := 6) (s0 := s0) (vs := vs) (cs := cs)
    (Δ := tvM0CallMem cfg.M + 44) (i := 5) (argEs := tvM0Args2) (envOf := readEnv fp 6)
    (maxExtra := tvM0CallMem cfg.M) (maxTime := tvM0CallTime cfg.M) hC.specReadBEData
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
    (fun s hs => tvM0_call2P hx s hs)
    (fun s s' rv hs hf' _ hpost => tvM0_call2Q hx s s' rv hs hf' hpost)) hext

theorem tvM0_setLim {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ} {P : ℕ}
    (hx : TVM0Ctx cfg fp orig s0 P) :
    MiniStateOk lib (seqMini (tvM0LimE.compile 0) (setLocalProg 0 (1 : Fin 6).1))
      cfg dataBits witBits
      (tvM0St cfg Mut dataBits witBits fp s0 vs cs
        (tvM0Env P 0 0 0 (tvM0Jr cfg dataBits) (tvM0Co cfg dataBits))
        (2 * tvM0CallMem cfg.M + 100))
      (tvM0St cfg Mut dataBits witBits fp s0 vs cs
        (tvM0Env P (tvM0Lim cfg.M) 0 0 (tvM0Jr cfg dataBits) (tvM0Co cfg dataBits))
        (2 * tvM0CallMem cfg.M + 172))
      36 := by
  have hbd := tvM0_bounds hx.hv hx.hW
  have := hbd.hj
  have := hbd.hc
  have := hbd.hbm
  have := hbd.hlin
  obtain ⟨_, _, _, _⟩ := tvM0_defs cfg.M
  have : tvM0LimE.memCost = 62 := rfl
  have hb : (tvParams cfg.M).jReqBits + (tvParams cfg.M).coordBits +
      (tvParams cfg.M).b * (tvParams cfg.M).m < 2 ^ cfg.W := by omega
  intro _ hext
  refine (miniStateOk_setVar (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 6) (vs := vs) (cs := cs)
    (i := 1) (e := tvM0LimE) (envOf := readEnv fp 6) (s0 := s0)
      (Δ := 2 * tvM0CallMem cfg.M + 100) (fun s hs => ?_)
    (fun s s' hs hfi _ => ?_)) hext
  · obtain ⟨hf, _⟩ := hs
    rw [miniFrameOk_readEnv_eq hf.1]
    exact ⟨hf, (tvM0_limE (hx.pm hf) _ _ _ _ _ hb).2, by have := hf.2.2; omega⟩
  · obtain ⟨hf, hm⟩ := hs
    rw [miniFrameOk_readEnv_eq hf.1, (tvM0_limE (hx.pm hf) _ _ _ _ _ hb).1,
      tvM0Env_upd1] at hfi
    exact ⟨⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩

theorem tvM0_setOk {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ} {P : ℕ}
    (hx : TVM0Ctx cfg fp orig s0 P) :
    MiniStateOk lib (seqMini (tvM0OkE.compile 0) (setLocalProg 0 (2 : Fin 6).1))
      cfg dataBits witBits
      (tvM0St cfg Mut dataBits witBits fp s0 vs cs
        (tvM0Env P (tvM0Lim cfg.M) 0 0 (tvM0Jr cfg dataBits) (tvM0Co cfg dataBits))
        (2 * tvM0CallMem cfg.M + 172))
      (tvM0St cfg Mut dataBits witBits fp s0 vs cs
        (tvM0E cfg dataBits P (tvM0Acc cfg dataBits 0) 0) (tvM0Dl cfg.M))
      45 := by
  have hbd := tvM0_bounds hx.hv hx.hW
  have := hbd.hpay
  have := hbd.hlin
  obtain ⟨_, _, _, _⟩ := tvM0_defs cfg.M
  have : tvM0OkE.memCost = 80 := rfl
  have hW1 : 1 < 2 ^ cfg.W := by omega
  have hnW : (tvParams cfg.M).n + 1 < 2 ^ cfg.W := by omega
  intro _ hext
  refine (miniStateOk_setVar (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 6) (vs := vs) (cs := cs)
    (i := 2) (e := tvM0OkE) (envOf := readEnv fp 6) (s0 := s0)
      (Δ := 2 * tvM0CallMem cfg.M + 172) (fun s hs => ?_)
    (fun s s' hs hfi _ => ?_)) hext
  · obtain ⟨hf, _⟩ := hs
    rw [miniFrameOk_readEnv_eq hf.1]
    exact ⟨hf, (tvM0_okE (hx.pm hf) _ _ _ _ _ hW1 hnW).2, by have := hf.2.2; omega⟩
  · obtain ⟨hf, hm⟩ := hs
    rw [miniFrameOk_readEnv_eq hf.1, (tvM0_okE (hx.pm hf) _ _ _ _ _ hW1 hnW).1, tvM0_acc0,
      tvM0Env_upd2] at hfi
    exact ⟨⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩

theorem tvM0_step {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ} {P : ℕ}
    (hx : TVM0Ctx cfg fp orig s0 P) (idx : ℕ) (hidx : idx < (tvParams cfg.M).n) :
    MiniStateOk lib (seqMini (tvM0StepE.compile 0) (setLocalProg 0 (2 : Fin 6).1))
      cfg dataBits witBits
      (tvM0St cfg Mut dataBits witBits fp s0 vs cs
        (tvM0E cfg dataBits P (tvM0Acc cfg dataBits idx) idx) (tvM0Dl cfg.M + idx * 108 + 24))
      (tvM0St cfg Mut dataBits witBits fp s0 vs cs
        (tvM0E cfg dataBits P (tvM0Acc cfg dataBits (idx + 1)) idx)
        (tvM0Dl cfg.M + idx * 108 + 86))
      31 := by
  have hbd := tvM0_bounds hx.hv hx.hW
  have := hbd.hpay
  have := hbd.hlin
  have := cfg.hM4
  obtain ⟨_, _, _, _⟩ := tvM0_defs cfg.M
  have : tvM0StepE.memCost = 52 := rfl
  have hfact : ∀ s : MiniState, MiniFrameOk cfg Mut dataBits witBits s fp 6
      (tvM0E cfg dataBits P (tvM0Acc cfg dataBits idx) idx) [] vs cs →
      tvM0StepE.eval cfg witBits s.mem (tvM0E cfg dataBits P (tvM0Acc cfg dataBits idx) idx) =
          tvM0Acc cfg dataBits (idx + 1) ∧
        tvM0StepE.safe cfg witBits s.mem
          (tvM0E cfg dataBits P (tvM0Acc cfg dataBits idx) idx) := fun s hf => by
    have h1 : 1 + idx < cfg.M := by omega
    have hlenM : cfg.M < s.mem.length := by
      have := hf.1.hLen; unfold MiniCfg.minAddr at this; omega
    have hbit : s.mem.getD (1 + idx) 0 = if dataBits (1 + idx) then 1 else 0 := by
      simp [List.getD, hf.1.hData (1 + idx) h1]
    have h := tvM0_stepE (witBits := witBits) P (tvM0Lim cfg.M) (tvM0Acc cfg dataBits idx) idx
      (tvM0Jr cfg dataBits) (tvM0Co cfg dataBits) (tvM0Acc_le_one cfg dataBits idx) h1 hlenM
      hbit (by omega) (by omega)
    rw [tvM0Acc_step] at h
    exact h
  intro _ hext
  refine (miniStateOk_setVar (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 6) (vs := vs) (cs := cs)
    (i := 2) (e := tvM0StepE) (envOf := readEnv fp 6) (s0 := s0)
      (Δ := tvM0Dl cfg.M + idx * 108 + 24) (fun s hs => ?_)
    (fun s s' hs hfi _ => ?_)) hext
  · obtain ⟨hf, _⟩ := hs
    rw [miniFrameOk_readEnv_eq hf.1]
    exact ⟨hf, (hfact s hf.1).2, by have := hf.2.2; omega⟩
  · obtain ⟨hf, hm⟩ := hs
    rw [miniFrameOk_readEnv_eq hf.1, (hfact s hf.1).1, tvM0E_upd2] at hfi
    exact ⟨⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩

theorem tvM0_inc {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ} {P : ℕ}
    (hx : TVM0Ctx cfg fp orig s0 P) (idx : ℕ) (hidx : idx < (tvParams cfg.M).n) :
    MiniStateOk lib (seqMini (tvM0IncE.compile 0) (setLocalProg 0 (3 : Fin 6).1))
      cfg dataBits witBits
      (tvM0St cfg Mut dataBits witBits fp s0 vs cs
        (tvM0E cfg dataBits P (tvM0Acc cfg dataBits (idx + 1)) idx)
        (tvM0Dl cfg.M + idx * 108 + 86))
      (tvM0St cfg Mut dataBits witBits fp s0 vs cs
        (tvM0E cfg dataBits P (tvM0Acc cfg dataBits (idx + 1)) (idx + 1))
        (tvM0Dl cfg.M + (idx + 1) * 108))
      11 := by
  have hbd := tvM0_bounds hx.hv hx.hW
  have := hbd.hpay
  have := hbd.hlin
  have := cfg.hM4
  obtain ⟨_, _, _, _⟩ := tvM0_defs cfg.M
  have : tvM0IncE.memCost = 12 := rfl
  have hW1 : 1 < 2 ^ cfg.W := by omega
  have hiW : idx + 1 < 2 ^ cfg.W := by omega
  intro _ hext
  refine (miniStateOk_setVar (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 6) (vs := vs) (cs := cs)
    (i := 3) (e := tvM0IncE) (envOf := readEnv fp 6) (s0 := s0)
      (Δ := tvM0Dl cfg.M + idx * 108 + 86) (fun s hs => ?_)
    (fun s s' hs hfi _ => ?_)) hext
  · obtain ⟨hf, _⟩ := hs
    rw [miniFrameOk_readEnv_eq hf.1]
    exact ⟨hf, (tvM0_incE' (witBits := witBits) (mem := s.mem) _ _ _ hW1 hiW).2,
      by have := hf.2.2; omega⟩
  · obtain ⟨hf, hm⟩ := hs
    rw [miniFrameOk_readEnv_eq hf.1,
      (tvM0_incE' (witBits := witBits) (mem := s.mem) _ _ _ hW1 hiW).1, tvM0E_upd3] at hfi
    exact ⟨⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩

theorem tvM0_loop {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ} {P : ℕ}
    (hx : TVM0Ctx cfg fp orig s0 P) :
    MiniStateOk lib (whileMini (tvM0CondE.compile 0) tvM0Body) cfg dataBits witBits
      (tvM0St cfg Mut dataBits witBits fp s0 vs cs
        (tvM0E cfg dataBits P (tvM0Acc cfg dataBits 0) 0) (tvM0Dl cfg.M))
      (tvM0St cfg Mut dataBits witBits fp s0 vs cs
        (tvM0E cfg dataBits P (tvM0Acc cfg dataBits (tvParams cfg.M).n) (tvParams cfg.M).n)
        (tvM0Dl cfg.M + (tvParams cfg.M).n * 108 + 24))
      (((tvParams cfg.M).n + 1) * 56) := by
  have := cfg.hM4
  obtain ⟨_, _, _, _⟩ := tvM0_defs cfg.M
  have : tvM0CondE.memCost = 24 := rfl
  let Inv : MiniState → Prop := fun s => ∃ idx, idx ≤ (tvParams cfg.M).n ∧
    tvM0St cfg Mut dataBits witBits fp s0 vs cs
      (tvM0E cfg dataBits P (tvM0Acc cfg dataBits idx) idx) (tvM0Dl cfg.M + idx * 108) s
  let BodyPre : MiniState → Prop := fun s => ∃ idx, idx < (tvParams cfg.M).n ∧
    tvM0St cfg Mut dataBits witBits fp s0 vs cs
      (tvM0E cfg dataBits P (tvM0Acc cfg dataBits idx) idx) (tvM0Dl cfg.M + idx * 108 + 24) s
  let Post : MiniState → Prop := tvM0St cfg Mut dataBits witBits fp s0 vs cs
    (tvM0E cfg dataBits P (tvM0Acc cfg dataBits (tvParams cfg.M).n) (tvParams cfg.M).n)
    (tvM0Dl cfg.M + (tvParams cfg.M).n * 108 + 24)
  let Var : MiniState → ℕ := fun s => (tvParams cfg.M).n - readEnv fp 6 s 3
  have hBody : MiniExecBlockOk lib tvM0Body cfg dataBits witBits BodyPre
      (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => 42) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨idx0, hlt0, hp0⟩ hcont'
    have hvar0 : Var ms' = (tvParams cfg.M).n - idx0 := by
      dsimp only [Var]; rw [miniFrameOk_readEnv_eq hp0.1.1, tvM0E_3]
    exact (miniStateOk_seq (tvM0_step (Mut := Mut) (vs := vs) (cs := cs) hx idx0 hlt0)
      (tvM0_inc (Mut := Mut) (vs := vs) (cs := cs) hx idx0 hlt0))
      he' hc' hrel' hlen' hpc' hp0 fun s2 hpc2 hq2 => hcont' s2 hpc2 ⟨⟨idx0 + 1, hlt0, hq2⟩, by
        have : Var s2 = (tvParams cfg.M).n - (idx0 + 1) := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hq2.1.1, tvM0E_3]
        omega⟩
  have hWhile : MiniExecBlockOk lib (whileMini (tvM0CondE.compile 0) tvM0Body) cfg dataBits
      witBits Inv (fun _ s' => Post s')
      (fun s => (Var s + 1) * (tvM0CondE.timeCost + 42 + 2)) :=
    miniStateOk_whileExpr (lib := lib) (bodyBlk := tvM0Body) (Mut := Mut)
    (fp := fp) Inv BodyPre Post Var (readEnv fp 6) tvM0CondE 42 vs cs
    (fun s ⟨idx, hidx, hf, hm⟩ => by
      have hml := hf.2.2
      rw [miniFrameOk_readEnv_eq hf.1]
      exact ⟨hf.1, (tvM0_condE' (hx.pm hf) _ _).2, by omega⟩)
    hBody
    (fun s s1 ⟨idx, hidx, hf, hm⟩ hfr hml hf1 hcz => by
      rw [miniFrameOk_readEnv_eq hf.1] at hcz hf1
      rw [(tvM0_condE' (hx.pm hf) _ _).1] at hcz
      have hieq : idx = (tvParams cfg.M).n := by
        by_contra hne
        rw [if_pos (show idx < (tvParams cfg.M).n by omega)] at hcz
        exact one_ne_zero hcz
      subst hieq
      exact ⟨⟨hf1, memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩, hm⟩)
    (fun s s1 ⟨idx, _, hf, hm⟩ hfr hml hf1 hcnz => by
      rw [miniFrameOk_readEnv_eq hf.1] at hcnz hf1
      rw [(tvM0_condE' (hx.pm hf) _ _).1] at hcnz
      have hlt : idx < (tvParams cfg.M).n := by
        by_contra hge
        rw [if_neg hge] at hcnz
        exact hcnz rfl
      have hv1 : Var s1 = (tvParams cfg.M).n - idx := by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1, tvM0E_3]
      have hv0 : Var s = (tvParams cfg.M).n - idx := by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1, tvM0E_3]
      exact ⟨⟨idx, hlt, ⟨hf1, memFrame_false_to_frameMut hf.2.1 hfr,
        by have := hf.2.2; omega⟩, hm⟩, by omega⟩)
    (fun _ s' _ ⟨idx, hidx, hf, hm⟩ => ⟨hf.1.1.hLen, by have := hf.2.2; omega⟩)
    (fun s p ⟨idx, hidx, hf, hm⟩ => ⟨idx, hidx, frameInv_with_pc p hf, hm⟩)
    (fun _ _ => rfl)
    (fun s p ⟨idx, hidx, hf, hm⟩ => ⟨idx, hidx, frameInv_with_pc p hf, hm⟩)
    (fun s p ⟨hf, hm⟩ => ⟨frameInv_with_pc p hf, hm⟩)
    (fun s ⟨idx, hidx, hf, _⟩ => by
      dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1, tvM0E_3]; omega)
  intro _ hext
  refine (miniExecBlockOk_mono (fun s h => ⟨0, Nat.zero_le _, h⟩) (fun _ _ _ h => h)
    (fun s ⟨hf, _⟩ => by
      have hvar : Var s = (tvParams cfg.M).n := by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1, tvM0E_3, Nat.sub_zero]
      have htc : tvM0CondE.timeCost = 12 := rfl
      rw [hvar, htc])
    hWhile) hext

theorem tvM0_ret {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ} {P : ℕ}
    (hMutB : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp) :
    MiniStateOk lib (seqMini ((MiniExpr.var 2 : MiniExpr 6).compile 0) freeFrameProg)
      cfg dataBits witBits
      (tvM0St cfg Mut dataBits witBits fp s0 vs cs
        (tvM0E cfg dataBits P (tvM0Acc cfg dataBits (tvParams cfg.M).n) (tvParams cfg.M).n)
        (tvM0Dl cfg.M + (tvParams cfg.M).n * 108 + 24))
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 6) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + tvM0BodyMem cfg.M ∧
        ∃ P', [P] = [P'] ∧
          res = [if tvMode0PayOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0])
      6 := by
  have := cfg.hM4
  obtain ⟨_, _, _, _⟩ := tvM0_defs cfg.M
  have : (MiniExpr.var 2 : MiniExpr 6).memCost = 8 := rfl
  intro _ hext _ ms _ _ hc hrel hlen hpc hp hcont
  refine (miniStateOk_returnExpr (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 6) (vs := vs) (cs := cs)
      (e := (.var 2 : MiniExpr 6)) (envOf := readEnv fp 6) (s0 := s0)
      (P := tvM0St cfg Mut dataBits witBits fp s0 vs cs
        (tvM0E cfg dataBits P (tvM0Acc cfg dataBits (tvParams cfg.M).n) (tvParams cfg.M).n)
        (tvM0Dl cfg.M + (tvParams cfg.M).n * 108 + 24))
      (Δ := tvM0Dl cfg.M + (tvParams cfg.M).n * 108 + 24) (args := [P])
      (PostMem := fun _ args _ res => ∃ P', args = [P'] ∧
        res = [if tvMode0PayOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0])
      hMutB (fun s hs => ?_) (fun s _ hs _ _ => ?_)) hext hc hrel hlen hpc hp
    (fun ms' hpc' hq => hcont ms' hpc' ?_)
  · obtain ⟨hf, _⟩ := hs
    have := hf.2.2
    rw [miniFrameOk_readEnv_eq hf.1]
    exact ⟨hf, trivial, by omega⟩
  · obtain ⟨hf, _⟩ := hs
    rw [miniFrameOk_readEnv_eq hf.1]
    exact ⟨P, rfl, congrArg (fun x => [x]) (tvM0Acc_final cfg dataBits)⟩
  · obtain ⟨res, hok, hfr, hml, hp'⟩ := hq
    exact ⟨res, hok, hfr, by omega, hp'⟩

theorem tvM0_body {lib : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hC : CoreSpecs lib coreOffs cfg dataBits witBits) (hW : TVWidthOk cfg)
    (Mut : ℕ → Prop) (args vs cs : List ℕ) (fp : ℕ) (orig s0 : MiniState)
    (hfp : orig.mem.length + 2 = fp) (hMutB : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp)
    (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    (hpre : ∃ P, args = [P] ∧ TVParamsMemOk cfg orig.mem P (tvParams cfg.M) ∧
      tvValid cfg.M (tvParams cfg.M)) :
    MiniStateOk lib tvM0MainBody cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 6 s0
          (fun j : Fin 6 => args.getD j.1 0) vs cs 0 s ∧
        s.mem.length + tvM0BodyMem cfg.M ≤ cfg.maxMem)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 6) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + tvM0BodyMem cfg.M ∧
        ∃ P, args = [P] ∧
          res = [if tvMode0PayOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0])
      (tvM0BodyTime cfg.M) := by
  obtain ⟨P, rfl, hPm, hv⟩ := hpre
  have hx : TVM0Ctx cfg fp orig s0 P := ⟨hfp, hfr0, hPm, hv, hW⟩
  have henv0 : (fun j : Fin 6 => ([P] : List ℕ).getD j.1 0) = tvM0Env P 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  have := cfg.hM4
  have : argsTimeCost tvM0Args1 = 16 := rfl
  have : argsTimeCost tvM0Args2 = 22 := rfl
  have : tvM0CallTime cfg.M = 2 + 6 * 4 + (20 + (cfg.M + 3) * 80) := rfl
  have : (tvParams cfg.M).n = cfg.M / 2 := rfl
  have : tvM0BodyTime cfg.M = 300 * (cfg.M + 2) := rfl
  intro _ hext _ ms _ _ hc hrel hlen hpc hp hcont
  obtain ⟨hf, hm⟩ := hp
  have := hf.2.1.1
  rw [henv0] at hf
  refine miniHaltsWith_mono ?_
    ((miniStateOk_seq (tvM0_call1 (Mut := Mut) (vs := vs) (cs := cs) hC hx)
      (miniStateOk_seq (tvM0_call2 (Mut := Mut) (vs := vs) (cs := cs) hC hx)
        (miniStateOk_seq (tvM0_setLim (Mut := Mut) (vs := vs) (cs := cs) hx)
          (miniStateOk_seq (tvM0_setOk (Mut := Mut) (vs := vs) (cs := cs) hx)
            (miniStateOk_seq (tvM0_loop (Mut := Mut) (vs := vs) (cs := cs) hx)
              (tvM0_ret (vs := vs) (cs := cs) (P := P) hMutB))))))
      hext hc hrel hlen hpc ⟨hf, by omega⟩ hcont)
  dsimp only
  omega

/-- `tvMode0PayOkCode` meets its `MiniSubSpec`-ready contract. -/
theorem tvMode0PayOk_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hC : CoreSpecs lib coreOffs cfg dataBits witBits) (hW : TVWidthOk cfg) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib tvMode0PayOkCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ P, args = [P] ∧ TVParamsMemOk cfg s.mem P (tvParams cfg.M) ∧
            tvValid cfg.M (tvParams cfg.M)) ∧
          s.mem.length + tvMode0PayOkMem cfg.M + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvMode0PayOkMem cfg.M ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ P, args = [P] ∧
            res = [if tvMode0PayOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0]))
        (fun _ => tvMode0PayOkTime cfg.M) := by
  intro Mut args vs r cs
  have := cfg.hM4
  have : tvMode0PayOkMem cfg.M = 700 * (cfg.M + 2) := by rw [tvMode0PayOkMem, pow_one]
  have : tvMode0PayOkTime cfg.M = 400 * (cfg.M + 2) := by rw [tvMode0PayOkTime, pow_one]
  have : tvM0BodyMem cfg.M = 600 * (cfg.M + 2) := rfl
  have : tvM0BodyTime cfg.M = 300 * (cfg.M + 2) := rfl
  unfold tvMode0PayOkCode
  intro _ hext _ ms _ _ hc hrel hlen hpc hp hcont
  obtain ⟨hok, hpre, hmm⟩ := hp
  refine miniHaltsWith_mono ?_
    ((miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 1) (K := 6)
      (body := tvM0MainBody) (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
      (fun _ => tvM0BodyMem cfg.M) (fun _ => tvM0BodyTime cfg.M)
      (PreMem := fun mem args => ∃ P, args = [P] ∧ TVParamsMemOk cfg mem P (tvParams cfg.M) ∧
        tvValid cfg.M (tvParams cfg.M))
      (PostMem := fun _ args _ res => ∃ P, args = [P] ∧
        res = [if tvMode0PayOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0])
      (by decide) (fun _ _ ⟨_, h, _⟩ => by rw [h]; rfl)
      (fun Mut' args' vs' cs' fp orig s0 _ _ hfp _ hMutB hfr0 hpre' =>
        tvM0_body hC hW Mut' args' vs' cs' fp orig s0 hfp hMutB hfr0 hpre') Mut args vs r cs)
      hext hc hrel hlen hpc ⟨hok, hpre, ?_⟩ (fun ms' hpc' hq => hcont ms' hpc' ?_))
  · change 2 + 6 * 1 + tvM0BodyTime cfg.M + _ ≤ tvMode0PayOkTime cfg.M + _
    omega
  · omega
  · obtain ⟨res, hok', hfr, hml, hmm', hp'⟩ := hq
    have hml' : ms'.mem.length ≤ ms.mem.length + (6 + 4 + 14 * 1 + tvM0BodyMem cfg.M) := hml
    exact ⟨res, hok', hfr, by omega, hmm', hp'⟩

end TVMode0PayOk

end Superlinear.ComputationBridge.TransferSetup
