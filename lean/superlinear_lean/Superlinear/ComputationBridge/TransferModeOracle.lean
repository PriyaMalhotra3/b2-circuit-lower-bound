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

public import Superlinear.ComputationBridge.TransferModeBase

@[expose] public section

namespace Superlinear.ComputationBridge.TransferMode

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines
open Superlinear.ComputationBridge.TransferSpec Superlinear.ComputationBridge.TransferSetup
open Superlinear.ComputationBridge.TransferCert

section Oracle

attribute [local irreducible] natRoot200 Nat.clog t5Schedule findIrredF2

/-- Locals (`K = 13`): `0: ctx`, `1: jobPtr`, `2: kVal`, `3: k`, `4: jobsPtr`, `5: ansPtr`,
`6: nJobs`, `7: i`, `8: base`, `9: found`, `10: res`, `11: j`, `12: eq`. -/
def orEqStepE : MiniExpr 13 :=
  .bin .band (.var 12)
    (.bin .eq (tmIdx (.var 8) (.var 11)) (tmIdx (.var 1) (.var 11)))

def orInnerBody : List MiniInstr :=
  seqListMini [tmSet (K := 13) 12 orEqStepE, tmSet (K := 13) 11 (.bin .add (.var 11) (.const 1))]

def orInnerLoop : List MiniInstr :=
  tmWhile (K := 13) (.bin .lt (.var 11) (.var 3)) orInnerBody

def orOuterCheck : List MiniInstr :=
  seqListMini
    [tmSet (K := 13) 11 (.const 0), tmSet (K := 13) 12 (.const 1), orInnerLoop,
     tmIf (K := 13) (.var 12) []
       (seqListMini [tmSet (K := 13) 9 (.const 1),
         tmSet (K := 13) 10 (tmIdx (.var 5) (.var 7))])]

def orOuterBody : List MiniInstr :=
  seqListMini
    [tmIf (K := 13) (.var 9) orOuterCheck [],
     tmSet (K := 13) 8 (.bin .add (.var 8) (.var 3)),
     tmSet (K := 13) 7 (.bin .add (.var 7) (.const 1))]

def orMatchBody : List MiniInstr :=
  seqListMini
    [tmSet (K := 13) 6 (.load (.var 4)),
     tmSet (K := 13) 7 (.const 0),
     tmSet (K := 13) 8 (.bin .add (.var 4) (.const 1)),
     tmSet (K := 13) 9 (.const 0),
     tmWhile (K := 13) (.bin .lt (.var 7) (.var 6)) orOuterBody]

def tvOracleBody : List MiniInstr :=
  seqListMini
    [tmSet (K := 13) 3 (.load (.var 0)),
     tmSet (K := 13) 4 (tmIdx (.var 0) (.const 1)),
     tmSet (K := 13) 5 (tmIdx (.var 0) (.const 2)),
     tmSet (K := 13) 10 (.const 0),
     tmIf (K := 13) (.bin .eq (.var 2) (.var 3)) [] orMatchBody,
     tmRet (K := 13) (.var 10)]

/-- Oracle subroutine `[ctx, jobPtr, kVal] → [if tvQOracle jobCerts kVal job then 1 else 0]`. -/
def tvOracleCode : List MiniInstr := seqMini (allocFrameProg 3 13) tvOracleBody

def orBodyMem (M : ℕ) : ℕ := 500 * (M + 2) ^ 2 - 60
def orBodyTime (M : ℕ) : ℕ := 500 * (M + 2) ^ 2 - 20

private theorem orCosts :
    orEqStepE.memCost = 52 ∧ orEqStepE.timeCost = 26 ∧
    (tmIdx (.var 5) (.var 7) : MiniExpr 13).memCost = 20 ∧
    (tmIdx (.var 5) (.var 7) : MiniExpr 13).timeCost = 10 ∧
    ((MiniExpr.bin .lt (.var 11) (.var 3) : MiniExpr 13)).memCost = 18 ∧
    ((MiniExpr.bin .lt (.var 11) (.var 3) : MiniExpr 13)).timeCost = 9 ∧
    ((MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 13)).memCost = 12 ∧
    ((MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 13)).timeCost = 6 ∧
    ((MiniExpr.bin .lt (.var 7) (.var 6) : MiniExpr 13)).memCost = 18 ∧
    ((MiniExpr.bin .lt (.var 7) (.var 6) : MiniExpr 13)).timeCost = 9 ∧
    ((MiniExpr.bin .add (.var 8) (.var 3) : MiniExpr 13)).memCost = 18 ∧
    ((MiniExpr.bin .add (.var 8) (.var 3) : MiniExpr 13)).timeCost = 9 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem or_cW {cfg : MiniCfg} {c : ℕ} (hc : c ≤ 2) : c < 2 ^ cfg.W :=
  lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) cfg.hW5)

private theorem tvPatMatch_eq {k : ℕ} (q jb : Fin k → Bool) {j : ℕ} (hj : j < k) :
    tvPatMatch q jb j = decide (q ⟨j, hj⟩ = jb ⟨j, hj⟩) := by
  simp [tvPatMatch, tvX, hj]

private theorem tvOracle_find_succ {α : Type} (xs : List α) (pr : α → Bool) {i : ℕ}
    (hi : i < xs.length) :
    (xs.take (i + 1)).find? pr =
      ((xs.take i).find? pr).or (if pr xs[i] then some xs[i] else none) := by
  rw [list_take_succ_getElem xs hi, List.find?_append]
  congr 1
  simp only [List.find?_cons, List.find?_nil]
  cases pr xs[i] <;> rfl

private theorem tvOracle_inner_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ}
    {ctx jobPtr jobsPtr ansPtr i Δ0 : ℕ}
    {jobCerts : List ((Fin (natRoot200 cfg.M) → Bool) × Bool)}
    {job : Fin (natRoot200 cfg.M) → Bool}
    (horig : orig.mem.length ≤ fp)
    (hCtx : CertsCtxOk cfg jobCerts orig.mem ctx)
    (hJob : BoolArrOk cfg orig.mem jobPtr (natRoot200 cfg.M)
      (fun j => if h : j < natRoot200 cfg.M then job ⟨j, h⟩ else false))
    (hJP : jobsPtr = orig.mem.getD (ctx + 1) 0)
    (_hAP : ansPtr = orig.mem.getD (ctx + 2) 0)
    (hi : i < jobCerts.length)
    (hB : s0.mem.length + Δ0 + natRoot200 cfg.M * 120 + 40 ≤ cfg.maxMem) :
    let k := natRoot200 cfg.M
    let Inv (j : ℕ) (env : Fin 13 → ℕ) (m : List ℕ) : Prop :=
      MemMono cfg.M orig.mem m ∧ env 0 = ctx ∧ env 1 = jobPtr ∧ env 2 = k ∧ env 3 = k ∧
      env 4 = jobsPtr ∧ env 5 = ansPtr ∧ env 6 = jobCerts.length ∧ env 7 = i ∧
      env 8 = jobsPtr + 1 + i * k ∧ env 9 = 0 ∧ env 10 = 0 ∧ env 11 = j ∧
      env 12 = if (List.range j).all (tvPatMatch (jobCerts[i]'hi).1 job) then 1 else 0
    MiniStateOk lib orInnerLoop cfg dataBits witBits
      (TmInv cfg Mut dataBits witBits fp s0 vs cs (Inv 0) Δ0)
      (TmInv cfg Mut dataBits witBits fp s0 vs cs (Inv k) (Δ0 + k * 120 + 18))
      ((k + 1) * 58) := by
  let k := natRoot200 cfg.M
  have hJM : JobsMemOk cfg orig.mem jobsPtr k (jobCerts.map Prod.fst) := by
    rw [hJP]; exact hCtx.2.2.2.2.2.1
  let Inv (j : ℕ) (env : Fin 13 → ℕ) (m : List ℕ) : Prop :=
    MemMono cfg.M orig.mem m ∧ env 0 = ctx ∧ env 1 = jobPtr ∧ env 2 = k ∧ env 3 = k ∧
    env 4 = jobsPtr ∧ env 5 = ansPtr ∧ env 6 = jobCerts.length ∧ env 7 = i ∧
    env 8 = jobsPtr + 1 + i * k ∧ env 9 = 0 ∧ env 10 = 0 ∧ env 11 = j ∧
    env 12 = if (List.range j).all (tvPatMatch (jobCerts[i]'hi).1 job) then 1 else 0
  have hcm : (MiniExpr.bin .lt (.var 11) (.var 3) : MiniExpr 13).memCost = 18 := rfl
  have hct : (MiniExpr.bin .lt (.var 11) (.var 3) : MiniExpr 13).timeCost = 9 := rfl
  dsimp only; intro _code hext; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (Nat.mul_le_mul_left _ (by rw [hct]))
    (tmWhile_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
      k Inv 11 (.bin .lt (.var 11) (.var 3)) Δ0 120 47 (by rw [hcm]; omega)
      (fun j env m hj hI => by
        obtain ⟨hm, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := hI
        have hkE : TmOk cfg witBits m env (.bin .lt (.var 11) (.var 3))
            (if j < k then 1 else 0) :=
          tmOk_lt (tmOk_congr (tmOk_var 11) e11) (tmOk_congr (tmOk_var 3) e3)
        refine ⟨e11, hkE.1, ?_, fun m' hmm =>
          ⟨memMono_trans hm hmm, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩⟩
        rw [hkE.2]; by_cases hlt : j < k <;> simp [hlt] <;> omega)
      (fun j hj => by
        have hstepB : s0.mem.length + (Δ0 + j * 120 + 18) + 100 ≤ cfg.maxMem := by
          have : (j + 1) * 120 ≤ k * 120 := Nat.mul_le_mul_right 120 hj
          rw [Nat.succ_mul] at this; omega
        let Mid (env : Fin 13 → ℕ) (m : List ℕ) : Prop :=
          MemMono cfg.M orig.mem m ∧ env 0 = ctx ∧ env 1 = jobPtr ∧ env 2 = k ∧ env 3 = k ∧
          env 4 = jobsPtr ∧ env 5 = ansPtr ∧ env 6 = jobCerts.length ∧ env 7 = i ∧
          env 8 = jobsPtr + 1 + i * k ∧ env 9 = 0 ∧ env 10 = 0 ∧ env 11 = j ∧
          env 12 = if (List.range (j + 1)).all (tvPatMatch (jobCerts[i]'hi).1 job) then 1 else 0
        have hiL : i < (jobCerts.map Prod.fst).length := by simpa using hi
        obtain ⟨hne1, hv1⟩ := hJM.2.2.2.2.2 i hiL j hj
        have hmul : i * k + j < jobCerts.length * k := by
          have : (i + 1) * k ≤ jobCerts.length * k := Nat.mul_le_mul_right k hi
          rw [Nat.succ_mul] at this; omega
        have hJMl := hJM.2.2.2.1; have hJMW := hJM.2.2.2.2.1
        simp only [List.length_map] at hJMl hJMW
        have hgd : (jobCerts.map Prod.fst).getD i (fun _ => false) = (jobCerts[i]'hi).1 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
        rw [hgd] at hv1
        obtain ⟨hlt2, hne2, hW2, hv2⟩ := boolArrOk_get hJob hj
        rw [dif_pos hj] at hv2
        have hS1 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut := Mut)
          (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (s0 := s0) (vs := vs) (cs := cs) (G := Inv j) (G' := Mid) (i := 12)
          (e := orEqStepE) (Δ := Δ0 + j * 120 + 18) (Δ' := Δ0 + j * 120 + 90)
          (by rw [orCosts.1]; omega) (by rw [orCosts.1]; omega)
          (fun env m hI => by
            obtain ⟨hm, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := hI
            have hA1 := tmOk_add (cfg := cfg) (witBits := witBits) (mem :=
              m) (tmOk_congr (tmOk_var 8) e8) (tmOk_congr (tmOk_var 11) e11)
              (by omega)
            have hL1 := tmOk_load hA1 (by have := hm.1; omega) hne1
            have hA2 := tmOk_add (cfg := cfg) (witBits := witBits) (mem :=
              m) (tmOk_congr (tmOk_var 1) e1) (tmOk_congr (tmOk_var 11) e11) hW2
            have hL2 := tmOk_load hA2 (lt_of_lt_of_le hlt2 hm.1) hne2
            have hEq := tmOk_band (tmOk_congr (tmOk_var 12) e12) (tmOk_eq hL1 hL2)
            refine ⟨hEq.1, fun sa sb hma hfr => ?_⟩
            dsimp only [orEqStepE, tmIdx]; rw [hEq.2, ← hma]
            have hm' := memMono_stepFrame horig (hma.symm ▸ hm) hfr
            have hm1 : m.getD (jobsPtr + 1 + i * k + j) 0 =
                if (jobCerts[i]'hi).1 ⟨j, hj⟩ then 1 else 0 := by
              rw [memMono_getD hm (by omega) hne1, List.getD_eq_getElem?_getD, hv1]; rfl
            have hm2 : m.getD (jobPtr + j) 0 = if job ⟨j, hj⟩ then 1 else 0 :=
              (memMono_getD hm hlt2 hne2).trans hv2
            refine ⟨hm', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
            rw [Function.update_self, hma, hm1, hm2, List.range_succ, List.all_append,
              List.all_cons, List.all_nil, Bool.and_true, tvPatMatch_eq _ _ hj]
            cases (List.range j).all (tvPatMatch (jobCerts[i]'hi).1 job) <;>
              cases (jobCerts[i]'hi).1 ⟨j, hj⟩ <;> cases job ⟨j, hj⟩ <;> rfl)
        have hS2 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut := Mut)
          (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (s0 := s0) (vs := vs) (cs := cs) (G := Mid) (G' := Inv (j + 1)) (i := 11)
          (e := .bin .add (.var 11) (.const 1)) (Δ := Δ0 + j * 120 + 90)
          (Δ' := Δ0 + (j + 1) * 120)
          (by rw [orCosts.2.2.2.2.2.2.1]; omega)
          (by rw [orCosts.2.2.2.2.2.2.1, Nat.succ_mul]; omega)
          (fun env m hI => by
            obtain ⟨hm, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := hI
            have hA := tmOk_add (cfg := cfg) (witBits := witBits) (mem :=
              m) (tmOk_congr (tmOk_var 11) e11)
              (tmOk_const (or_cW (c := 1) (by decide))) (by omega)
            refine ⟨hA.1, fun sa sb hma hfr => ?_⟩
            refine ⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
              ?_, ?_, ?_, ?_⟩
            all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
            rw [Function.update_self, hA.2])
        unfold orInnerBody seqListMini
        intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by
          rw [orCosts.2.1, orCosts.2.2.2.2.2.2.2.1]; omega)
          (miniStateOk_seq hS1 (miniStateOk_seq hS2 miniStateOk_nil))) he))) hext

private theorem tvOracle_outer_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ}
    {ctx jobPtr jobsPtr ansPtr Δ0 : ℕ}
    {jobCerts : List ((Fin (natRoot200 cfg.M) → Bool) × Bool)}
    {job : Fin (natRoot200 cfg.M) → Bool}
    (horig : orig.mem.length ≤ fp)
    (hCtx : CertsCtxOk cfg jobCerts orig.mem ctx)
    (hJob : BoolArrOk cfg orig.mem jobPtr (natRoot200 cfg.M)
      (fun j => if h : j < natRoot200 cfg.M then job ⟨j, h⟩ else false))
    (hJP : jobsPtr = orig.mem.getD (ctx + 1) 0)
    (hAP : ansPtr = orig.mem.getD (ctx + 2) 0)
    (hB : s0.mem.length + Δ0 + jobCerts.length * (200 + natRoot200 cfg.M * 120) + 40 ≤
      cfg.maxMem) :
    let k := natRoot200 cfg.M
    let pr : (Fin k → Bool) × Bool → Bool := fun q => (List.range k).all (tvPatMatch q.1 job)
    let stM := 200 + k * 120
    let Inv (i : ℕ) (env : Fin 13 → ℕ) (m : List ℕ) : Prop :=
      MemMono cfg.M orig.mem m ∧ env 0 = ctx ∧ env 1 = jobPtr ∧ env 2 = k ∧ env 3 = k ∧
      env 4 = jobsPtr ∧ env 5 = ansPtr ∧ env 6 = jobCerts.length ∧ env 7 = i ∧
      env 8 = jobsPtr + 1 + i * k ∧
      env 9 = (if ((jobCerts.take i).find? pr).isSome then 1 else 0) ∧
      env 10 = (if tvCertLookup (jobCerts.take i) pr then 1 else 0)
    MiniStateOk lib (tmWhile (K := 13) (.bin .lt (.var 7) (.var 6)) orOuterBody)
      cfg dataBits witBits
      (TmInv cfg Mut dataBits witBits fp s0 vs cs (Inv 0) Δ0)
      (TmInv cfg Mut dataBits witBits fp s0 vs cs (Inv jobCerts.length)
        (Δ0 + jobCerts.length * stM + 18))
      ((jobCerts.length + 1) * (120 + (k + 1) * 58)) := by
  let k := natRoot200 cfg.M
  let pr : (Fin k → Bool) × Bool → Bool := fun q => (List.range k).all (tvPatMatch q.1 job)
  set stM := 200 + k * 120
  have hJM : JobsMemOk cfg orig.mem jobsPtr k (jobCerts.map Prod.fst) := by
    rw [hJP]; exact hCtx.2.2.2.2.2.1
  have hBA : BoolArrOk cfg orig.mem ansPtr jobCerts.length
      (fun i => (jobCerts.getD i (fun _ => false, false)).2) := by
    rw [hAP]; exact hCtx.2.2.2.2.2.2
  have hJMW : jobsPtr + 1 + jobCerts.length * k < 2 ^ cfg.W := by
    simpa [List.length_map] using hJM.2.2.2.2.1
  let Inv (i : ℕ) (env : Fin 13 → ℕ) (m : List ℕ) : Prop :=
    MemMono cfg.M orig.mem m ∧ env 0 = ctx ∧ env 1 = jobPtr ∧ env 2 = k ∧ env 3 = k ∧
    env 4 = jobsPtr ∧ env 5 = ansPtr ∧ env 6 = jobCerts.length ∧ env 7 = i ∧
    env 8 = jobsPtr + 1 + i * k ∧
    env 9 = (if ((jobCerts.take i).find? pr).isSome then 1 else 0) ∧
    env 10 = (if tvCertLookup (jobCerts.take i) pr then 1 else 0)
  have hcm : (MiniExpr.bin .lt (.var 7) (.var 6) : MiniExpr 13).memCost = 18 := rfl
  have hct : (MiniExpr.bin .lt (.var 7) (.var 6) : MiniExpr 13).timeCost = 9 := rfl
  dsimp only; intro _code hext; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (Nat.mul_le_mul_left _ (by rw [hct]; dsimp only [k]; omega))
    (tmWhile_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
      jobCerts.length Inv 7 (.bin .lt (.var 7) (.var 6)) Δ0 stM (100 + (k + 1) * 58)
      (by rw [hcm]; omega)
      (fun i env m hi hI => by
        obtain ⟨hm, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hI
        have hc : TmOk cfg witBits m env (.bin .lt (.var 7) (.var 6))
            (if i < jobCerts.length then 1 else 0) :=
          tmOk_lt (tmOk_congr (tmOk_var 7) e7) (tmOk_congr (tmOk_var 6) e6)
        refine ⟨e7, hc.1, ?_, fun m' hmm =>
          ⟨memMono_trans hm hmm, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩⟩
        rw [hc.2]; by_cases hlt : i < jobCerts.length <;> simp [hlt] <;> omega)
      (fun i hi => by
        have hstepB : s0.mem.length + (Δ0 + i * stM + 18) + (182 + k * 120) + 40 ≤ cfg.maxMem := by
          have : (i + 1) * stM ≤ jobCerts.length * stM := Nat.mul_le_mul_right stM hi
          rw [Nat.succ_mul] at this; dsimp only [stM] at hB this ⊢; omega
        let Mid (env : Fin 13 → ℕ) (m : List ℕ) : Prop :=
          MemMono cfg.M orig.mem m ∧ env 0 = ctx ∧ env 1 = jobPtr ∧ env 2 = k ∧ env 3 = k ∧
          env 4 = jobsPtr ∧ env 5 = ansPtr ∧ env 6 = jobCerts.length ∧ env 7 = i ∧
          env 8 = jobsPtr + 1 + i * k ∧
          env 9 = (if ((jobCerts.take (i + 1)).find? pr).isSome then 1 else 0) ∧
          env 10 = (if tvCertLookup (jobCerts.take (i + 1)) pr then 1 else 0)
        let G0 (env : Fin 13 → ℕ) (m : List ℕ) : Prop :=
          MemMono cfg.M orig.mem m ∧ env 0 = ctx ∧ env 1 = jobPtr ∧ env 2 = k ∧ env 3 = k ∧
          env 4 = jobsPtr ∧ env 5 = ansPtr ∧ env 6 = jobCerts.length ∧ env 7 = i ∧
          env 8 = jobsPtr + 1 + i * k ∧ env 9 = 0 ∧ env 10 = 0
        let G0a (env : Fin 13 → ℕ) (m : List ℕ) : Prop := G0 env m ∧ env 11 = 0
        let G0b (j : ℕ) (env : Fin 13 → ℕ) (m : List ℕ) : Prop :=
          MemMono cfg.M orig.mem m ∧ env 0 = ctx ∧ env 1 = jobPtr ∧ env 2 = k ∧ env 3 = k ∧
          env 4 = jobsPtr ∧ env 5 = ansPtr ∧ env 6 = jobCerts.length ∧ env 7 = i ∧
          env 8 = jobsPtr + 1 + i * k ∧ env 9 = 0 ∧ env 10 = 0 ∧ env 11 = j ∧
          env 12 = if (List.range j).all (tvPatMatch (jobCerts[i]'hi).1 job) then 1 else 0
        let d0 := Δ0 + i * stM + 26
        have hCheck : MiniStateOk lib orOuterCheck cfg dataBits witBits
            (TmInv cfg Mut dataBits witBits fp s0 vs cs
              (fun env m => G0 env m ∧ (jobCerts.take i).find? pr = none) d0)
            (TmInv cfg Mut dataBits witBits fp s0 vs cs Mid (Δ0 + i * stM + 120 + k * 120))
            (40 + (k + 1) * 58) := by
          have hset11 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut :=
            Mut) (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
            (G := fun env m => G0 env m ∧ (jobCerts.take i).find? pr = none)
            (G' := fun env m => G0a env m ∧ (jobCerts.take i).find? pr = none)
            (i := 11) (e := .const 0) (Δ := d0) (Δ' := d0 + 12)
              (by dsimp only [d0, MiniExpr.memCost]; omega)
            (by dsimp only [d0, MiniExpr.memCost]; omega)
            (fun env m ⟨hG, hfn⟩ => ⟨or_cW (by decide), fun sa sb hma hfr => by
              obtain ⟨hm, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hG
              refine ⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                ?_, ?_, ?_⟩, ?_⟩, hfn⟩
              all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
              rw [Function.update_self]; rfl⟩)
          have hset12 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut :=
            Mut) (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
            (G := fun env m => G0a env m ∧ (jobCerts.take i).find? pr = none)
            (G' := fun env m => G0b 0 env m ∧ (jobCerts.take i).find? pr = none)
            (i := 12) (e := .const 1) (Δ := d0 + 12) (Δ' := d0 + 24)
              (by dsimp only [d0, MiniExpr.memCost]; omega)
            (by dsimp only [d0, MiniExpr.memCost]; omega)
            (fun env m ⟨⟨hG, e11⟩, hfn⟩ => ⟨or_cW (by decide), fun sa sb hma hfr => by
              obtain ⟨hm, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hG
              refine ⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                ?_, ?_, ?_, ?_, ?_⟩, hfn⟩
              all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
              rw [Function.update_self]; rfl⟩)
          have hIn : MiniStateOk _ _ _ _ _ _ _ _ := tvOracle_inner_ok (lib := lib) (Mut :=
            Mut) (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (orig := orig) (s0 := s0) (vs := vs) (cs := cs)
            (Δ0 := d0 + 24) horig hCtx hJob hJP hAP hi (by dsimp only [d0]; omega)
          have hIn' : MiniStateOk lib orInnerLoop cfg dataBits witBits
              (TmInv cfg Mut dataBits witBits fp s0 vs cs
                (fun env m => G0b 0 env m ∧ (jobCerts.take i).find? pr = none) (d0 + 24))
              (TmInv cfg Mut dataBits witBits fp s0 vs cs
                (fun env m => G0b k env m ∧ (jobCerts.take i).find? pr = none)
                (d0 + 24 + k * 120 + 18)) ((k + 1) * 58) :=
            fun hext' _ _ _ _ hc' hrel' hlen' hpc' ⟨hf', hG, hfn⟩ hcont' =>
              hIn hext' hc' hrel' hlen' hpc' ⟨hf', hG⟩ fun ms'' hpc'' ⟨hf'', hG'⟩ =>
                hcont' ms'' hpc'' ⟨hf'', hG', hfn⟩
          let d1 := d0 + 24 + k * 120 + 18
          obtain ⟨haLt, haNe, haW, haVal⟩ := boolArrOk_get hBA hi
          have hagd : (jobCerts.getD i (fun _ => false, false)).2 = (jobCerts[i]'hi).2 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          rw [hagd] at haVal
          have hIfEq : MiniStateOk _ _ _ _ _ _ _ _ := tmIf_ok (lib := lib) (cfg := cfg) (Mut :=
            Mut) (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
            (G := fun env m => G0b k env m ∧ (jobCerts.take i).find? pr = none)
            (G0 := Mid)
            (G1 := fun env m => G0 env m ∧ (jobCerts.take i).find? pr = none ∧
              pr (jobCerts[i]'hi) = true)
            (G' := Mid) (cE := .var 12) (Δ := d1) (Δ0 := d1 + 8)
            (Δ' := Δ0 + i * stM + 120 + k * 120) (b0 := 0) (b1 := 21)
            (by dsimp only [d1, d0, MiniExpr.memCost]; omega)
            (by dsimp only [d1, d0, MiniExpr.memCost]; omega) (by omega)
            (fun env m ⟨hG, hfn⟩ => by
              obtain ⟨hm, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, _, e12⟩ := hG
              refine ⟨trivial, fun hev m' hmm => ?_, fun hev m' hmm => ?_⟩
              · have hpf : pr (jobCerts[i]'hi) = false := by
                  change env 12 = 0 at hev; rw [e12] at hev
                  cases hp : pr (jobCerts[i]'hi)
                  · rfl
                  · dsimp only [pr] at hp; simp [hp] at hev
                have hf1 := tvOracle_find_succ jobCerts pr hi
                rw [hfn, hpf] at hf1
                refine ⟨memMono_trans hm hmm, e0, e1, e2, e3, e4, e5, e6, e7, e8, ?_, ?_⟩
                · rw [hf1]; simpa using e9
                · unfold tvCertLookup; rw [hf1]; simpa using e10
              · have hpt : pr (jobCerts[i]'hi) = true := by
                  change env 12 ≠ 0 at hev; rw [e12] at hev
                  cases hp : pr (jobCerts[i]'hi)
                  · dsimp only [pr] at hp; simp [hp] at hev
                  · rfl
                exact ⟨⟨memMono_trans hm hmm, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩,
                  hfn, hpt⟩)
            (miniStateOk_mono (fun _ => tmInv_mono (fun _ _ h => h) (by dsimp only [d1, d0]; omega))
              (fun _ h => h) le_rfl miniStateOk_nil)
            (show MiniStateOk lib
              (seqListMini [tmSet (K := 13) 9 (.const 1),
                tmSet (K := 13) 10 (tmIdx (.var 5) (.var 7))]) _ _ _ _ _ _ from by
              have hS9 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut :=
                Mut) (dataBits := dataBits)
                (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
                (G := fun env m => G0 env m ∧ (jobCerts.take i).find? pr = none ∧
                  pr (jobCerts[i]'hi) = true)
                (G' := fun env m => MemMono cfg.M orig.mem m ∧ env 0 = ctx ∧ env 1 = jobPtr ∧
                  env 2 = k ∧ env 3 = k ∧ env 4 = jobsPtr ∧ env 5 = ansPtr ∧
                  env 6 = jobCerts.length ∧ env 7 = i ∧ env 8 = jobsPtr + 1 + i * k ∧
                  env 9 = 1 ∧ (jobCerts.take i).find? pr = none ∧ pr (jobCerts[i]'hi) = true)
                (i := 9) (e := .const 1) (Δ := d1 + 8) (Δ' := d1 + 20)
                (by dsimp only [d1, d0, MiniExpr.memCost]; omega)
                (by dsimp only [d1, d0, MiniExpr.memCost]; omega)
                (fun env m ⟨hG, hfn, hpt⟩ => ⟨or_cW (by decide), fun sa sb hma hfr => by
                  obtain ⟨hm, e0, e1, e2, e3, e4, e5, e6, e7, e8, _, _⟩ := hG
                  refine ⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
                    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                    ?_, ?_, hfn, hpt⟩
                  all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
                  rw [Function.update_self]; rfl⟩)
              have hS10 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut :=
                Mut) (dataBits := dataBits)
                (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
                (G := fun env m => MemMono cfg.M orig.mem m ∧ env 0 = ctx ∧ env 1 = jobPtr ∧
                  env 2 = k ∧ env 3 = k ∧ env 4 = jobsPtr ∧ env 5 = ansPtr ∧
                  env 6 = jobCerts.length ∧ env 7 = i ∧ env 8 = jobsPtr + 1 + i * k ∧
                  env 9 = 1 ∧ (jobCerts.take i).find? pr = none ∧ pr (jobCerts[i]'hi) = true)
                (G' := Mid) (i := 10) (e := tmIdx (.var 5) (.var 7)) (Δ := d1 + 20)
                (Δ' := Δ0 + i * stM + 120 + k * 120)
                (by rw [orCosts.2.2.1]; dsimp only [d1, d0]; omega)
                (by rw [orCosts.2.2.1]; dsimp only [d1, d0]; omega)
                (fun env m ⟨hm, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, hfn, hpt⟩ => by
                  have hA := tmOk_add (cfg := cfg) (witBits := witBits) (mem :=
                    m) (tmOk_congr (tmOk_var 5) e5) (tmOk_congr (tmOk_var 7) e7) haW
                  have hL := tmOk_load hA (lt_of_lt_of_le haLt hm.1) haNe
                  refine ⟨hL.1, fun sa sb hma hfr => ?_⟩
                  have hf1 := tvOracle_find_succ jobCerts pr hi
                  rw [hfn, hpt] at hf1
                  have hv : m.getD (ansPtr + i) 0 = if (jobCerts[i]'hi).2 then 1 else 0 :=
                    (memMono_getD hm haLt haNe).trans haVal
                  refine ⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
                    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                    ?_, ?_, ?_⟩
                  all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
                  · rw [Function.update_of_ne (by decide), e9, hf1]; rfl
                  · dsimp only [tmIdx]; unfold tvCertLookup
                    rw [Function.update_self, hL.2, hv, hf1]; rfl)
              unfold seqListMini
              intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
                (by rw [orCosts.2.2.2.1]; dsimp only [MiniExpr.timeCost]; omega)
                (miniStateOk_seq hS9 (miniStateOk_seq hS10 miniStateOk_nil))) he)
          unfold orOuterCheck seqListMini
          intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
            (by dsimp only [MiniExpr.timeCost]; omega)
            (miniStateOk_seq hset11 (miniStateOk_seq hset12
              (miniStateOk_seq hIn' (miniStateOk_seq hIfEq miniStateOk_nil))))) he
        have hIfF : MiniStateOk _ _ _ _ _ _ _ _ := tmIf_ok (lib := lib) (cfg := cfg) (Mut := Mut)
          (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (s0 := s0) (vs := vs) (cs := cs) (G := Inv i)
          (G0 := fun env m => G0 env m ∧ (jobCerts.take i).find? pr = none) (G1 := Mid) (G' := Mid)
          (cE := .var 9) (Δ := Δ0 + i * stM + 18) (Δ0 := d0) (Δ' := Δ0 + i * stM + 120 + k * 120)
          (b0 := 40 + (k + 1) * 58) (b1 := 0)
          (by dsimp only [MiniExpr.memCost]; omega)
            (by dsimp only [d0, MiniExpr.memCost]; omega) (by omega)
          (fun env m hI => by
            obtain ⟨hm, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hI
            refine ⟨trivial, fun hev m' hmm => ?_, fun hev m' hmm => ?_⟩
            · have hfn : (jobCerts.take i).find? pr = none := by
                change env 9 = 0 at hev; rw [e9] at hev
                cases hf : (jobCerts.take i).find? pr <;> simp_all
              have he10' : env 10 = 0 := by rw [e10]; unfold tvCertLookup; rw [hfn]; rfl
              exact ⟨⟨memMono_trans hm hmm, e0, e1, e2, e3, e4, e5, e6, e7, e8, hev, he10'⟩, hfn⟩
            · obtain ⟨q, hq⟩ : ∃ q, (jobCerts.take i).find? pr = some q := by
                change env 9 ≠ 0 at hev; rw [e9] at hev
                cases hf : (jobCerts.take i).find? pr <;> simp_all
              have hf1 := tvOracle_find_succ jobCerts pr hi
              rw [hq] at hf1
              refine ⟨memMono_trans hm hmm, e0, e1, e2, e3, e4, e5, e6, e7, e8, ?_, ?_⟩
              · rw [hf1, e9, hq, Option.some_or]
              · rw [e10]; unfold tvCertLookup; rw [hf1, hq, Option.some_or])
          hCheck
          (miniStateOk_mono (fun _ => tmInv_mono (fun _ _ h => h) (by dsimp only [d0]; omega))
            (fun _ h => h) le_rfl miniStateOk_nil)
        have hIncB : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut := Mut)
          (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (s0 := s0) (vs := vs) (cs := cs) (G := Mid)
          (G' := fun env m => MemMono cfg.M orig.mem m ∧ env 0 = ctx ∧ env 1 = jobPtr ∧
            env 2 = k ∧ env 3 = k ∧ env 4 = jobsPtr ∧ env 5 = ansPtr ∧ env 6 = jobCerts.length ∧
            env 7 = i ∧ env 8 = jobsPtr + 1 + (i + 1) * k ∧
            env 9 = (if ((jobCerts.take (i + 1)).find? pr).isSome then 1 else 0) ∧
            env 10 = (if tvCertLookup (jobCerts.take (i + 1)) pr then 1 else 0))
          (i := 8) (e := .bin .add (.var 8) (.var 3)) (Δ := Δ0 + i * stM + 120 + k * 120)
          (Δ' := Δ0 + i * stM + 150 + k * 120)
          (by rw [orCosts.2.2.2.2.2.2.2.2.2.2.1]; omega)
          (by rw [orCosts.2.2.2.2.2.2.2.2.2.2.1]; omega)
          (fun env m ⟨hm, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ => by
            have hle : (i + 1) * k ≤ jobCerts.length * k := Nat.mul_le_mul_right k hi
            have hA := tmOk_add (cfg := cfg) (witBits := witBits) (mem :=
              m) (tmOk_congr (tmOk_var 8) e8) (tmOk_congr (tmOk_var 3) e3)
              (by rw [Nat.succ_mul] at hle; omega)
            refine ⟨hA.1, fun sa sb hma hfr => ?_⟩
            refine ⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
              ?_, ?_⟩
            all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
            rw [Function.update_self, hA.2, Nat.succ_mul]; omega)
        have hIncI : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut := Mut)
          (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
          (G := fun env m => MemMono cfg.M orig.mem m ∧ env 0 = ctx ∧ env 1 = jobPtr ∧
            env 2 = k ∧ env 3 = k ∧ env 4 = jobsPtr ∧ env 5 = ansPtr ∧ env 6 = jobCerts.length ∧
            env 7 = i ∧ env 8 = jobsPtr + 1 + (i + 1) * k ∧
            env 9 = (if ((jobCerts.take (i + 1)).find? pr).isSome then 1 else 0) ∧
            env 10 = (if tvCertLookup (jobCerts.take (i + 1)) pr then 1 else 0))
          (G' := Inv (i + 1)) (i := 7) (e := .bin .add (.var 7) (.const 1))
          (Δ := Δ0 + i * stM + 150 + k * 120) (Δ' := Δ0 + (i + 1) * stM)
          (by dsimp only [MiniExpr.memCost]; omega)
          (by rw [Nat.succ_mul]; dsimp only [stM, MiniExpr.memCost]; omega)
          (fun env m ⟨hm, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ => by
            have hA := tmOk_add (cfg := cfg) (witBits := witBits) (mem :=
              m) (tmOk_congr (tmOk_var 7) e7)
              (tmOk_const (or_cW (c := 1) (by decide))) (by have := hCtx.1; have := cfg.hMW; omega)
            refine ⟨hA.1, fun sa sb hma hfr => ?_⟩
            refine ⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
              ?_, ?_⟩
            all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
            rw [Function.update_self, hA.2])
        unfold orOuterBody seqListMini
        intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by rw [orCosts.2.2.2.2.2.2.2.2.2.2.2]; dsimp only [MiniExpr.timeCost]; omega)
          (miniStateOk_seq hIfF (miniStateOk_seq hIncB
            (miniStateOk_seq hIncI miniStateOk_nil)))) he))) hext

/-- `tvOracleCode` spec in `miniSubSpec_appendSubLib` shape, matching
`DiagRAMSubroutines.diagCheckJobStreamWith_spec`. -/
theorem tvOracle_execOk {lib : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (jobCerts : List ((Fin (natRoot200 cfg.M) → Bool) × Bool)) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib tvOracleCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          TVOraclePre cfg jobCerts s.mem args ∧
          s.mem.length + tvOracleMem cfg.M + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvOracleMem cfg.M ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          TVOraclePost cfg jobCerts s.mem args s'.mem res)
        (fun _ => tvOracleTime cfg.M) := by
  have hM := cfg.hM4
  have hMW := cfg.hMW
  have hMemEq : 13 + 4 + 14 * 3 + orBodyMem cfg.M ≤ tvOracleMem cfg.M := by
    unfold orBodyMem tvOracleMem
    have : 36 ≤ (cfg.M + 2) ^ 2 := by nlinarith
    omega
  have hTimeEq : 2 + 6 * 3 + orBodyTime cfg.M ≤ tvOracleTime cfg.M := by
    unfold orBodyTime tvOracleTime
    have : 36 ≤ (cfg.M + 2) ^ 2 := by nlinarith
    omega
  intro Mut args vs r cs
  refine miniExecBlockOk_mono
    (fun s ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩)
    (fun s s' _ ⟨res, h1, h2, h3, _, h5⟩ => ⟨res, h1, h2, by omega, by omega, h5⟩)
    (fun _ _ => hTimeEq)
    (miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 3) (K := 13)
      (fun _ => orBodyMem cfg.M) (fun _ => orBodyTime cfg.M) (body := tvOracleBody)
      (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
      (PreMem := TVOraclePre cfg jobCerts) (PostMem := TVOraclePost cfg jobCerts)
      (by decide) (fun _ _ ⟨_, _, _, _, ha, _, _⟩ => by rw [ha]; rfl) ?_ Mut args vs r cs)
  intro Mut0 a0 vs0 cs0 fp orig s0 _ hfp horigFp hfps0 hBound hfr0 hpre
  obtain ⟨ctx, jobPtr, kVal, job0, rfl, hCtx, hJob0⟩ := hpre
  let k := natRoot200 cfg.M
  have horig : orig.mem.length ≤ fp := by omega
  have hkLe : k ≤ cfg.M := natRoot200_le cfg.M
  have hNLe : jobCerts.length ≤ cfg.M := hCtx.1
  have hBudAll : 400 + (jobCerts.length + 1) * (200 + (k + 1) * 120) ≤ orBodyMem cfg.M := by
    unfold orBodyMem
    have h1 : (jobCerts.length + 1) * (200 + (k + 1) * 120) ≤
        (cfg.M + 2) * (200 + (cfg.M + 2) * 120) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (cfg.M + 2) * (200 + (cfg.M + 2) * 120) + 460 ≤ 500 * (cfg.M + 2) ^ 2 := by
      nlinarith
    omega
  have hTimeAll : 200 + (jobCerts.length + 1) * (120 + (k + 1) * 58) ≤ orBodyTime cfg.M := by
    unfold orBodyTime
    have h1 : (jobCerts.length + 1) * (120 + (k + 1) * 58) ≤
        (cfg.M + 2) * (120 + (cfg.M + 2) * 58) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (cfg.M + 2) * (120 + (cfg.M + 2) * 58) + 220 ≤ 500 * (cfg.M + 2) ^ 2 := by
      nlinarith
    omega
  set jobsPtr := orig.mem.getD (ctx + 1) 0
  set ansPtr := orig.mem.getD (ctx + 2) 0
  have hCtxW := hCtx.2.1; have hCtxL := hCtx.2.2.1; have hCtxNe := hCtx.2.2.2.1
  have hJM : JobsMemOk cfg orig.mem jobsPtr k (jobCerts.map Prod.fst) := hCtx.2.2.2.2.2.1
  have hJM0 : orig.mem.getD jobsPtr 0 = jobCerts.length := by
    rw [List.getD_eq_getElem?_getD, hJM.2.2.1]; simp
  intro code hext off ms b rem hc hrel hlen hpc ⟨hf0, hs0Max⟩ hcont
  have hs0B : s0.mem.length + orBodyMem cfg.M ≤ cfg.maxMem := by
    have := hf0.2.1.1; omega
  let GInit (env : Fin 13 → ℕ) (m : List ℕ) : Prop :=
    MemMono cfg.M orig.mem m ∧ env 0 = ctx ∧ env 1 = jobPtr ∧ env 2 = kVal
  let G1 (env : Fin 13 → ℕ) (m : List ℕ) : Prop := GInit env m ∧ env 3 = k
  let G2 (env : Fin 13 → ℕ) (m : List ℕ) : Prop := G1 env m ∧ env 4 = jobsPtr
  let G3 (env : Fin 13 → ℕ) (m : List ℕ) : Prop := G2 env m ∧ env 5 = ansPtr
  let G4 (env : Fin 13 → ℕ) (m : List ℕ) : Prop := G3 env m ∧ env 10 = 0
  let GFin (env : Fin 13 → ℕ) (m : List ℕ) : Prop :=
    MemMono cfg.M orig.mem m ∧ env 10 = if tvQOracle jobCerts kVal job0 then 1 else 0
  have mkS := fun (i : Fin 13) (e : MiniExpr 13) (Δ Δ' : ℕ) {G G'} =>
    tmSet_ok (lib := lib) (cfg := cfg) (Mut := Mut0) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0) (G := G) (G' := G')
      (i := i) (e := e) (Δ := Δ) (Δ' := Δ')
  have hS3 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkS 3 (.load (.var 0)) 0 24 (by dsimp only [MiniExpr.memCost]; omega)
    (by dsimp only [MiniExpr.memCost]; omega) (G := GInit) (G' := G1)
    fun env m ⟨hm, e0, e1, e2⟩ => by
      have hL : TmOk cfg witBits m env (.load (.var 0)) (m.getD ctx 0) :=
        tmOk_load (tmOk_congr (tmOk_var 0) e0) (by have := hm.1; omega)
        (by simpa using hCtxNe 0 (by decide))
      refine ⟨hL.1, fun sa sb hma hfr => ⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
        by rw [Function.update_of_ne (by decide)]; exact e0,
        by rw [Function.update_of_ne (by decide)]; exact e1,
        by rw [Function.update_of_ne (by decide)]; exact e2⟩, ?_⟩⟩
      rw [Function.update_self, hL.2, memMono_getD hm (by omega)
        (by simpa using hCtxNe 0 (by decide))]
      exact hCtx.2.2.2.2.1
  have hS4 : MiniStateOk _ _ _ _ _ _ _ _ := mkS 4 (tmIdx (.var 0) (.const 1)) 24 50
    (by dsimp only [MiniExpr.memCost, tmIdx]; omega)
    (by dsimp only [MiniExpr.memCost, tmIdx]; omega) (G := G1) (G' := G2)
    fun env m ⟨⟨hm, e0, e1, e2⟩, e3⟩ => by
      have hL := tmOk_load (K := _) (cfg := cfg) (witBits := witBits) (mem := m) (env :=
        env) (tmOk_add (tmOk_congr (tmOk_var 0) e0)
        (tmOk_const (or_cW (c := 1) (by decide))) (by omega))
        (by have := hm.1; omega) (hCtxNe 1 (by decide))
      refine ⟨hL.1, fun sa sb hma hfr => ⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
        by rw [Function.update_of_ne (by decide)]; exact e0,
        by rw [Function.update_of_ne (by decide)]; exact e1,
        by rw [Function.update_of_ne (by decide)]; exact e2⟩,
        by rw [Function.update_of_ne (by decide)]; exact e3⟩, ?_⟩⟩
      dsimp only [tmIdx]
      rw [Function.update_self, hL.2, memMono_getD hm (by omega) (hCtxNe 1 (by decide))]
  have hS5 : MiniStateOk _ _ _ _ _ _ _ _ := mkS 5 (tmIdx (.var 0) (.const 2)) 50 76
    (by dsimp only [MiniExpr.memCost, tmIdx]; omega)
    (by dsimp only [MiniExpr.memCost, tmIdx]; omega) (G := G2) (G' := G3)
    fun env m ⟨⟨⟨hm, e0, e1, e2⟩, e3⟩, e4⟩ => by
      have hL := tmOk_load (K := _) (cfg := cfg) (witBits := witBits) (mem := m) (env :=
        env) (tmOk_add (tmOk_congr (tmOk_var 0) e0)
        (tmOk_const (or_cW (c := 2) (by decide))) (by omega))
        (by have := hm.1; omega) (hCtxNe 2 (by decide))
      refine ⟨hL.1, fun sa sb hma hfr => ⟨⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
        by rw [Function.update_of_ne (by decide)]; exact e0,
        by rw [Function.update_of_ne (by decide)]; exact e1,
        by rw [Function.update_of_ne (by decide)]; exact e2⟩,
        by rw [Function.update_of_ne (by decide)]; exact e3⟩,
        by rw [Function.update_of_ne (by decide)]; exact e4⟩, ?_⟩⟩
      dsimp only [tmIdx]
      rw [Function.update_self, hL.2, memMono_getD hm (by omega) (hCtxNe 2 (by decide))]
  have hS10 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkS 10 (.const 0) 76 90 (by dsimp only [MiniExpr.memCost, tmIdx]; omega)
    (by dsimp only [MiniExpr.memCost, tmIdx]; omega) (G := G3) (G' := G4)
    fun env m ⟨⟨⟨⟨hm, e0, e1, e2⟩, e3⟩, e4⟩, e5⟩ =>
      ⟨or_cW (by decide), fun sa sb hma hfr => ⟨⟨⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
        by rw [Function.update_of_ne (by decide)]; exact e0,
        by rw [Function.update_of_ne (by decide)]; exact e1,
        by rw [Function.update_of_ne (by decide)]; exact e2⟩,
        by rw [Function.update_of_ne (by decide)]; exact e3⟩,
        by rw [Function.update_of_ne (by decide)]; exact e4⟩,
        by rw [Function.update_of_ne (by decide)]; exact e5⟩, by rw [Function.update_self]; rfl⟩⟩
  have hMulLe : jobCerts.length * (200 + k * 120) ≤
      (jobCerts.length + 1) * (200 + (k + 1) * 120) :=
    Nat.mul_le_mul (Nat.le_succ _) (by rw [Nat.succ_mul]; omega)
  let dFin := 178 + jobCerts.length * (200 + k * 120) + 18
  have hMatch : kVal = k → MiniStateOk lib orMatchBody cfg dataBits witBits
      (TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 G4 110)
      (TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 GFin dFin)
      (60 + (jobCerts.length + 1) * (120 + (k + 1) * 58)) := by
    rintro rfl
    have hM6 : MiniStateOk _ _ _ _ _ _ _ _ := mkS 6 (.load (.var 4)) 110 132
      (by dsimp only [MiniExpr.memCost]; omega)
      (by dsimp only [MiniExpr.memCost]; omega) (G := G4)
      (G' := fun env m => G4 env m ∧ env 6 = jobCerts.length)
      fun env m ⟨⟨⟨⟨⟨hm, e0, e1, e2⟩, e3⟩, e4⟩, e5⟩, e10⟩ => by
        have hL := tmOk_load (K := _) (cfg := cfg) (witBits := witBits) (mem := m) (env :=
          env) (tmOk_congr (tmOk_var 4) e4) (lt_of_lt_of_le hJM.1 hm.1) hJM.2.1
        refine ⟨hL.1, fun sa sb hma hfr => ⟨⟨⟨⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
          by rw [Function.update_of_ne (by decide)]; exact e0,
          by rw [Function.update_of_ne (by decide)]; exact e1,
          by rw [Function.update_of_ne (by decide)]; exact e2⟩,
          by rw [Function.update_of_ne (by decide)]; exact e3⟩,
          by rw [Function.update_of_ne (by decide)]; exact e4⟩,
          by rw [Function.update_of_ne (by decide)]; exact e5⟩,
          by rw [Function.update_of_ne (by decide)]; exact e10⟩,
          by rw [Function.update_self, hL.2, memMono_getD hm hJM.1 hJM.2.1, hJM0]⟩⟩
    have hM7 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkS 7 (.const 0) 132 144 (by dsimp only [MiniExpr.memCost, tmIdx]; omega)
      (by dsimp only [MiniExpr.memCost, tmIdx]; omega)
      (G := fun env m => G4 env m ∧ env 6 = jobCerts.length)
      (G' := fun env m => G4 env m ∧ env 6 = jobCerts.length ∧ env 7 = 0)
      fun env m ⟨⟨⟨⟨⟨⟨hm, e0, e1, e2⟩, e3⟩, e4⟩, e5⟩, e10⟩, e6⟩ =>
        ⟨or_cW (by decide), fun sa sb hma hfr => ⟨⟨⟨⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
          by rw [Function.update_of_ne (by decide)]; exact e0,
          by rw [Function.update_of_ne (by decide)]; exact e1,
          by rw [Function.update_of_ne (by decide)]; exact e2⟩,
          by rw [Function.update_of_ne (by decide)]; exact e3⟩,
          by rw [Function.update_of_ne (by decide)]; exact e4⟩,
          by rw [Function.update_of_ne (by decide)]; exact e5⟩,
          by rw [Function.update_of_ne (by decide)]; exact e10⟩,
          by rw [Function.update_of_ne (by decide)]; exact e6, by rw [Function.update_self]; rfl⟩⟩
    have hM8 : MiniStateOk _ _ _ _ _ _ _ _ := mkS 8 (.bin .add (.var 4) (.const 1)) 144 166
      (by dsimp only [MiniExpr.memCost]; omega)
      (by dsimp only [MiniExpr.memCost]; omega)
      (G := fun env m => G4 env m ∧ env 6 = jobCerts.length ∧ env 7 = 0)
      (G' := fun env m => G4 env m ∧ env 6 = jobCerts.length ∧ env 7 = 0 ∧ env 8 = jobsPtr + 1)
      fun env m ⟨⟨⟨⟨⟨⟨hm, e0, e1, e2⟩, e3⟩, e4⟩, e5⟩, e10⟩, e6, e7⟩ => by
        have hA := tmOk_add (cfg := cfg) (witBits := witBits) (mem :=
          m) (tmOk_congr (tmOk_var 4) e4) (tmOk_const (or_cW (c := 1) (by decide)))
          (by have := hJM.2.2.2.2.1; omega)
        refine ⟨hA.1, fun sa sb hma hfr => ⟨⟨⟨⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
          by rw [Function.update_of_ne (by decide)]; exact e0,
          by rw [Function.update_of_ne (by decide)]; exact e1,
          by rw [Function.update_of_ne (by decide)]; exact e2⟩,
          by rw [Function.update_of_ne (by decide)]; exact e3⟩,
          by rw [Function.update_of_ne (by decide)]; exact e4⟩,
          by rw [Function.update_of_ne (by decide)]; exact e5⟩,
          by rw [Function.update_of_ne (by decide)]; exact e10⟩,
          by rw [Function.update_of_ne (by decide)]; exact e6,
          by rw [Function.update_of_ne (by decide)]; exact e7, by rw [Function.update_self, hA.2]⟩⟩
    have hOut : MiniStateOk _ _ _ _ _ _ _ _ := tvOracle_outer_ok (lib := lib) (Mut :=
      Mut0) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (orig := orig) (s0 := s0) (vs := vs0) (cs := cs0)
      (Δ0 := 178) horig hCtx hJob0 rfl rfl (by
        change s0.mem.length + 178 + jobCerts.length * (200 + k * 120) + 40 ≤ cfg.maxMem
        omega)
    have hM9 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkS 9 (.const 0) 166 178 (by dsimp only [MiniExpr.memCost, tmIdx]; omega)
      (by dsimp only [MiniExpr.memCost, tmIdx]; omega)
      (G := fun env m => G4 env m ∧ env 6 = jobCerts.length ∧ env 7 = 0 ∧ env 8 = jobsPtr + 1)
      (G' := fun env m => MemMono cfg.M orig.mem m ∧ env 0 = ctx ∧ env 1 = jobPtr ∧ env 2 = k ∧
        env 3 = k ∧ env 4 = jobsPtr ∧ env 5 = ansPtr ∧ env 6 = jobCerts.length ∧ env 7 = 0 ∧
        env 8 = jobsPtr + 1 + 0 * k ∧
        env 9 = (if ((jobCerts.take 0).find?
          (fun q => (List.range k).all (tvPatMatch q.1 job0))).isSome then 1 else 0) ∧
        env 10 = (if tvCertLookup (jobCerts.take 0)
          (fun q => (List.range k).all (tvPatMatch q.1 job0)) then 1 else 0))
      fun env m ⟨⟨⟨⟨⟨⟨hm, e0, e1, e2⟩, e3⟩, e4⟩, e5⟩, e10⟩, e6, e7, e8⟩ =>
        ⟨or_cW (by decide), fun sa sb hma hfr => ⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
          by rw [Function.update_of_ne (by decide)]; exact e0,
          by rw [Function.update_of_ne (by decide)]; exact e1,
          by rw [Function.update_of_ne (by decide)]; exact e2,
          by rw [Function.update_of_ne (by decide)]; exact e3,
          by rw [Function.update_of_ne (by decide)]; exact e4,
          by rw [Function.update_of_ne (by decide)]; exact e5,
          by rw [Function.update_of_ne (by decide)]; exact e6,
          by rw [Function.update_of_ne (by decide)]; exact e7,
          by rw [Function.update_of_ne (by decide)]; simpa using e8,
          by rw [Function.update_self]; rfl,
          by rw [Function.update_of_ne (by decide)]; simpa [tvCertLookup] using e10⟩⟩
    unfold orMatchBody seqListMini
    intro _c he; exact (miniStateOk_mono (fun _ h => h)
      (fun _ => tmInv_mono (fun (env : Fin 13 → ℕ) (m : List ℕ)
          ⟨hm, _, _, _, _, _, _, _, _, _, _, e10⟩ =>
        ⟨hm, by simpa [tvQOracle, k, List.take_length] using e10⟩) le_rfl)
      (by
        dsimp only [MiniExpr.timeCost]
        change _ ≤ 60 + (jobCerts.length + 1) * (120 + (natRoot200 cfg.M + 1) * 58)
        omega)
      (miniStateOk_seq hM6 (miniStateOk_seq hM7 (miniStateOk_seq hM8
        (miniStateOk_seq hM9 (miniStateOk_seq hOut miniStateOk_nil)))))) he
  have hIfK : MiniStateOk _ _ _ _ _ _ _ _ := tmIf_ok (lib := lib) (cfg := cfg) (Mut :=
    Mut0) (dataBits := dataBits)
    (witBits := witBits)
    (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0) (G := G4)
    (G0 := GFin) (G1 := fun env m => G4 env m ∧ kVal = k) (G' := GFin)
    (cE := .bin .eq (.var 2) (.var 3)) (Δ := 90) (Δ0 := 110) (Δ' := dFin + 8)
    (b0 := 0) (b1 := 60 + (jobCerts.length + 1) * (120 + (k + 1) * 58))
    (by dsimp only [MiniExpr.memCost]; omega)
    (by dsimp only [MiniExpr.memCost]; omega)
    (by dsimp only [dFin]; omega)
    (fun env m ⟨⟨⟨⟨⟨hm, e0, e1, e2⟩, e3⟩, e4⟩, e5⟩, e10⟩ => by
      have hC : TmOk cfg witBits m env (.bin .eq (.var 2) (.var 3))
          (if kVal = k then 1 else 0) :=
        tmOk_eq (tmOk_congr (tmOk_var 2) e2) (tmOk_congr (tmOk_var 3) e3)
      refine ⟨hC.1, fun hev m' hmm => ?_, fun hev m' hmm => ?_⟩
      · have hne : kVal ≠ k := by rw [hC.2] at hev; intro he; simp [he] at hev
        exact ⟨memMono_trans hm hmm, by rw [e10]; dsimp only [tvQOracle, k] at hne ⊢; simp [hne]⟩
      · have he : kVal = k := by rw [hC.2] at hev; by_contra hne; simp [hne] at hev
        exact ⟨⟨⟨⟨⟨⟨memMono_trans hm hmm, e0, e1, e2⟩, e3⟩, e4⟩, e5⟩, e10⟩, he⟩)
    (miniStateOk_mono (fun _ => tmInv_mono (fun _ _ h => h) (by dsimp only [dFin]; omega))
      (fun _ h => h) le_rfl miniStateOk_nil)
    (fun hext' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨hf', hG4, hkk⟩ hcont' =>
      hMatch hkk hext' hc' hrel' hlen' hpc' ⟨hf', hG4⟩ fun ms'' hpc'' ⟨hf'', hGF⟩ =>
        hcont' ms'' hpc'' ⟨⟨hf''.1, hf''.2.1, by have := hf''.2.2; omega⟩, hGF⟩)
  have hRet : MiniStateOk _ _ _ _ _ _ _ _ := miniStateOk_returnExpr (lib := lib) (cfg :=
    cfg) (Mut := Mut0)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 13) (s0 := s0) (vs := vs0)
    (cs := cs0) (e := .var 10) (P := TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 GFin (dFin + 8))
    (envOf := readEnv fp 13) (Δ := dFin + 8) (PostMem := TVOraclePost cfg jobCerts)
    (args := [ctx, jobPtr, kVal]) hBound
    (fun s hs => ⟨hs.1, trivial, by
      have h1 := hs.1.2.2; dsimp only [MiniExpr.memCost, dFin] at h1 ⊢; omega⟩)
    (fun s s' hs _ _ => by
      refine ⟨ctx, jobPtr, kVal, rfl, fun job hJob => ?_⟩
      have heqJ : job = job0 := by
        funext ⟨j, hj⟩
        have h1 := (boolArrOk_get hJob hj).2.2.2
        have h2 :=
          (boolArrOk_get (boolArrOk_mono (memMono_of_frameFalse hfr0) hJob0) hj).2.2.2
        simp only [hj, ↓reduceDIte] at h1 h2
        rw [h1] at h2
        cases hja : job ⟨j, hj⟩ <;> cases hjb : job0 ⟨j, hj⟩ <;> simp_all
      rw [heqJ]; exact congrArg (fun v => [v]) hs.2.2)
  have hAll : MiniStateOk lib tvOracleBody cfg dataBits witBits
      (TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 GInit 0)
      (fun s' => ∃ res, MiniMachineOk cfg Mut0 dataBits witBits s' (res ++ vs0) cs0 ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 13) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + orBodyMem cfg.M ∧
        TVOraclePost cfg jobCerts orig.mem [ctx, jobPtr, kVal] s'.mem res)
      (orBodyTime cfg.M) := by
    unfold tvOracleBody seqListMini
    intro _c he; exact (miniStateOk_mono (fun _ h => h)
      (fun (s' : MiniState) ⟨res, h1, h2, h3, ⟨c', jp', kv', ha, hq⟩⟩ =>
        ⟨res, h1, h2, by dsimp only [dFin, MiniExpr.memCost] at h3; omega,
          ⟨c', jp', kv', ha, fun job hJob => hq job (by
            have hfr' := memMono_of_frameFalse hfr0
            have ha' : c' = ctx ∧ jp' = jobPtr ∧ kv' = kVal := by
              have h := List.cons.inj ha; have h2 := List.cons.inj h.2
              have h3 := List.cons.inj h2.2; exact ⟨h.1.symm, h2.1.symm, h3.1.symm⟩
            rcases ha' with ⟨rfl, rfl, rfl⟩
            exact boolArrOk_mono hfr' hJob)⟩⟩)
      (by dsimp only [MiniExpr.timeCost, tmIdx]; rw [Nat.zero_max]; omega)
      (miniStateOk_seq hS3 (miniStateOk_seq hS4 (miniStateOk_seq hS5
        (miniStateOk_seq hS10 (miniStateOk_seq hIfK (miniStateOk_seq hRet miniStateOk_nil))))))) he
  have hInit : TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 GInit 0 ms := by
    have heq := miniFrameOk_readEnv_eq hf0.1
    exact ⟨by rw [heq]; exact hf0,
      ⟨memMono_stepFrame horig (memMono_of_frameFalse hfr0) hf0.2.1,
        by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl⟩⟩
  exact hAll hext hc hrel hlen hpc hInit hcont

theorem tvOracle_mem_le {cfg : MiniCfg}
    {jobCerts : List ((Fin (natRoot200 cfg.M) → Bool) × Bool)}
    (m : List ℕ) (ctx ptr k : ℕ) (_ : CertsCtxOk cfg jobCerts m ctx) :
    (fun _ => tvOracleMem cfg.M) [ctx, ptr, k] ≤ tvOracleMem cfg.M := le_rfl

theorem tvOracle_time_le {cfg : MiniCfg}
    {jobCerts : List ((Fin (natRoot200 cfg.M) → Bool) × Bool)}
    (m : List ℕ) (ctx ptr k : ℕ) (_ : CertsCtxOk cfg jobCerts m ctx) :
    (fun _ => tvOracleTime cfg.M) [ctx, ptr, k] ≤ tvOracleTime cfg.M := le_rfl

end Oracle

/-! ## Pre-audit inline framed block (`tvPreAuditSub`) -/

section PreAudit

attribute [local irreducible] natRoot200 Nat.clog t5Schedule findIrredF2 readBigEndian
  tvPadOk tvParamsValid tvAudit

/-- Expected scalar returned by `tvPreAuditSub`: `stopStage + 1` if valid, padded, and
params-valid; `0` otherwise. -/
def tvPreAuditSpec (cfg : MiniCfg) (dataBits : ℕ → Bool) : ℕ :=
  let p := tvParams cfg.M
  let x := tvDataX cfg dataBits
  if decide (tvValid cfg.M p) && tvPadOk cfg.M x p && tvParamsValid cfg.M x p then
    (if tvX x 0 then p.J - 1 else min (p.J - 1) (readFinBE (tvPay cfg.M x) p.jReqBits 0)) + 1
  else 0

def tvPreAuditPre (cfg : MiniCfg) (m : List ℕ) (args : List ℕ) : Prop :=
  ∃ P, args = [P] ∧ TVParamsMemOk cfg m P (tvParams cfg.M)

def tvPreAuditPost (cfg : MiniCfg) (dataBits : ℕ → Bool) (_ args _ res : List ℕ) : Prop :=
  ∃ P, args = [P] ∧ res = [tvPreAuditSpec cfg dataBits]

/-- Locals (`K = 6`): `0: P`, `1: ok`, `2: jReq`, `3: mode`, `4: _`, `5: res`. -/
def tvPreAuditStop : List MiniInstr :=
  let jE := slotE (K := 6) 0 9
  let jm1 := MiniExpr.bin .sub jE (.const 1)
  seqListMini
    [tmSet (K := 6) 3 (.load (.const 0)),
     tmCall (K := 6) coreOffs.offReadBEData [slotE 0 26, .const 0, .const 1, slotE 0 0] 2,
     tmSet (K := 6) 5 jE,
     tmIf (K := 6) (.var 3)
       (tmIf (K := 6) (.bin .lt (.var 2) jm1) []
         (tmSet (K := 6) 5 (.bin .add (.var 2) (.const 1))))
       []]

def tvPreAuditBody (offs : TVMainOffsets) : List MiniInstr :=
  seqListMini
    [tmSet (K := 6) 5 (.const 0),
     tmCall (K := 6) offs.offValid [.var 0] 1,
     tmIf (K := 6) (.var 1) []
       (seqListMini
         [tmCall (K := 6) offs.offPad [.var 0] 1,
          tmIf (K := 6) (.var 1) []
            (seqListMini
              [tmCall (K := 6) offs.offPValid [.var 0] 1,
               tmIf (K := 6) (.var 1) [] tvPreAuditStop])]),
     tmRet (K := 6) (.var 5)]

/-- Inline framed block `[P] → [tvPreAuditSpec cfg dataBits]`. -/
def tvPreAuditSub (offs : TVMainOffsets) : List MiniInstr :=
  seqMini (allocFrameProg 1 6) (tvPreAuditBody offs)

def tvPreAuditMem (M : ℕ) : ℕ := 5000 * (M + 2) ^ 3
def tvPreAuditTime (M : ℕ) : ℕ := 3000 * (M + 2) ^ 3

private theorem tvPreAudit_stop_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ}
    {P Δ0 : ℕ}
    (hC : CoreSpecs lib coreOffs cfg dataBits witBits)
    (hW : TVMainWidth cfg)
    (hv : tvValid cfg.M (tvParams cfg.M))
    (hpad : tvPadOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true)
    (hpv : tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true)
    (horig : orig.mem.length ≤ fp)
    (hD0 : 0 < orig.mem.length ∧ orig.mem.getD 0 0 = if dataBits 0 then 1 else 0)
    (hP : TVParamsMemOk cfg orig.mem P (tvParams cfg.M))
    (hB : s0.mem.length + Δ0 + 140 * (cfg.M + 2) + 400 ≤ cfg.maxMem) :
    let G (env : Fin 6 → ℕ) (m : List ℕ) : Prop := MemMono cfg.M orig.mem m ∧ env 0 = P
    let G' (env : Fin 6 → ℕ) (m : List ℕ) : Prop :=
      MemMono cfg.M orig.mem m ∧ env 5 = tvPreAuditSpec cfg dataBits
    MiniStateOk lib tvPreAuditStop cfg dataBits witBits
      (TmInv cfg Mut dataBits witBits fp s0 vs cs G Δ0)
      (TmInv cfg Mut dataBits witBits fp s0 vs cs G' (Δ0 + 140 * (cfg.M + 2) + 380))
      (80 * (cfg.M + 2) + 220) := by
  have hM := cfg.hM4
  have hWf := tvMainWidth_facts hW
  have hJle : (tvParams cfg.M).J ≤ cfg.M := tvValid_J_le hv
  have hJpos : 1 ≤ (tvParams cfg.M).J := hv.2.2.1
  have hJrPow : 2 ^ (tvParams cfg.M).jReqBits ≤ 2 * (cfg.M + 2) := tvParams_jReqBits_pow hM hJle
  have hJrLe : (tvParams cfg.M).jReqBits ≤ cfg.M + 2 :=
    le_trans (tvB_clog_le ((tvParams cfg.M).J + 2)) (by omega)
  have hJrW : 2 ^ (tvParams cfg.M).jReqBits < 2 ^ cfg.W := by
    have hs : 6 * (cfg.M + 2) ^ 1 ≤ (cfg.M + 2) ^ 2 := tm_pow_step (show 6 ≤ cfg.M + 2 by omega) 1
    have h2 : (cfg.M + 2) ^ 2 ≤ (cfg.M + 2) ^ 17 :=
      tm_pow_le (show 6 ≤ cfg.M + 2 by omega) (by decide)
    rw [pow_one] at hs
    exact lt_of_le_of_lt (by omega) hWf.2.2.2.1
  have hMW : cfg.M + 2 < 2 ^ cfg.W := by
    have h1 : cfg.M + 2 ≤ (cfg.M + 2) ^ 17 := by
      simpa using tm_pow_le (show 6 ≤ cfg.M + 2 by omega) (a := 1) (b := 17) (by decide)
    exact lt_of_le_of_lt h1 hWf.2.2.2.1
  have hcW : ∀ c, c ≤ 2 → c < 2 ^ cfg.W := fun c hc =>
    lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  set jReq := readFinBE (tvPay cfg.M (tvDataX cfg dataBits)) (tvParams cfg.M).jReqBits 0
  let G (env : Fin 6 → ℕ) (m : List ℕ) : Prop := MemMono cfg.M orig.mem m ∧ env 0 = P
  let G1 (env : Fin 6 → ℕ) (m : List ℕ) : Prop :=
    G env m ∧ env 3 = if dataBits 0 then 1 else 0
  let G2 (env : Fin 6 → ℕ) (m : List ℕ) : Prop := G1 env m ∧ env 2 = jReq
  let G3 (env : Fin 6 → ℕ) (m : List ℕ) : Prop := G2 env m ∧ env 5 = (tvParams cfg.M).J
  let G' (env : Fin 6 → ℕ) (m : List ℕ) : Prop :=
    MemMono cfg.M orig.mem m ∧ env 5 = tvPreAuditSpec cfg dataBits
  have hSpecEq : tvPreAuditSpec cfg dataBits =
      (if dataBits 0 then (tvParams cfg.M).J - 1 else min ((tvParams cfg.M).J - 1) jReq) + 1 := by
    unfold tvPreAuditSpec
    simp only [decide_eq_true hv, hpad, hpv, Bool.and_self, ↓reduceIte, tvX, tvDataX,
      show 0 < cfg.M by omega, ↓reduceDIte]; rfl
  have hS3 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut :=
    Mut) (dataBits := dataBits)
    (witBits := witBits)
    (fp := fp) (s0 := s0) (vs := vs) (cs := cs) (G := G) (G' := G1) (i := 3)
    (e := .load (.const 0)) (Δ := Δ0) (Δ' := Δ0 + 20)
      (by dsimp only [MiniExpr.memCost]; omega) (by dsimp only [MiniExpr.memCost]; omega)
    fun env m ⟨hm, e0⟩ => by
      have hL := tmOk_load (K := 6) (cfg := cfg) (witBits := witBits) (mem := m) (env :=
        env) (tmOk_const (hcW 0 (by decide))) (lt_of_lt_of_le hD0.1 hm.1) (by omega)
      refine ⟨hL.1, fun sa sb hma hfr => ⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
        by rw [Function.update_of_ne (by decide)]; exact e0⟩, ?_⟩⟩
      rw [Function.update_self, hL.2, memMono_getD hm hD0.1 (by omega), hD0.2]
  let es : List (MiniExpr 6) := [slotE 0 26, .const 0, .const 1, slotE 0 0]
  have hesM : argsMemCost es = 32 := rfl
  have hesT : argsTimeCost es = 16 := rfl
  let d2 := Δ0 + 140 * (cfg.M + 2) + 292
  have hC2 : MiniStateOk _ _ _ _ _ _ _ _ := tmCall_ok (lib := lib) (cfg := cfg) (Mut := Mut)
    (fp := fp) (s0 := s0) (vs := vs) (cs := cs) hC.specReadBEData
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, _, _, _, hr⟩ => by rw [hr]; rfl)
    (G := G1) (G' := G2) (i := 2) (es := es) (Δ := Δ0 + 20) (Δ' := d2)
    (maxE := 226 + 140 * (cfg.M + 2)) (maxT := 46 + (cfg.M + 3) * 80)
    (by rw [hesM]; linarith only [hB]) (by rw [hesM]; dsimp only [d2]; linarith only)
    fun env m ⟨⟨hm, e0⟩, e3⟩ => by
      have ha := tmOk_args_cons (tmOk_slot (witBits := witBits) e0 (tvParamsMemOk_mono hm hP)
        (i := 26) (by decide))
        (tmOk_args_cons (tmOk_const (hcW 0 (by decide)))
        (tmOk_args_cons (tmOk_const (hcW 1 (by decide)))
        (tmOk_args_cons (tmOk_slot (witBits := witBits) e0 (tvParamsMemOk_mono hm hP)
          (i := 0) (by decide)) tmOk_args_nil)))
      refine ⟨ha.1, ?_, ?_, ?_, fun sa sb rv hma hfr hp => ?_⟩
      · rw [ha.2]
        exact ⟨(tvParams cfg.M).jReqBits, 0, 1, (tvParams cfg.M).n,
          rfl, hJrW, hv.pay, by omega, by omega⟩
      · rw [ha.2]
        change 6 + 4 + 14 * 4 + ((tvParams cfg.M).jReqBits * 140 + 160) ≤ _
        linarith only [hJrLe]
      · rw [ha.2]
        change 2 + 6 * 4 + (20 + ((tvParams cfg.M).jReqBits + 1) * 80) ≤ _
        linarith only [hJrLe]
      · rw [ha.2] at hp
        obtain ⟨l', o', b', li', ha', hr'⟩ := hp
        simp only [List.cons.injEq, and_true] at ha'
        rcases ha' with ⟨rfl, rfl, rfl, rfl⟩
        injection hr' with erv _
        refine ⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
          by rw [Function.update_of_ne (by decide)]; exact e0⟩,
          by rw [Function.update_of_ne (by decide)]; exact e3⟩, ?_⟩
        rw [Function.update_self, erv]
        exact readBE_pay_eq cfg dataBits _ 0
  have hS5 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut :=
    Mut) (dataBits := dataBits)
    (witBits := witBits)
    (fp := fp) (s0 := s0) (vs := vs) (cs := cs) (G := G2) (G' := G3) (i := 5)
    (e := slotE 0 9) (Δ := d2) (Δ' := d2 + 24)
    (by dsimp only [d2, slotE, MiniExpr.memCost]; linarith only [hB])
    (by dsimp only [d2, slotE, MiniExpr.memCost]; linarith only)
    fun env m ⟨⟨⟨hm, e0⟩, e3⟩, e2⟩ => by
      have hJ := tmOk_slot (witBits := witBits) e0 (tvParamsMemOk_mono hm hP) (i := 9) (by decide)
      refine ⟨hJ.1, fun sa sb hma hfr => ⟨⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
        by rw [Function.update_of_ne (by decide)]; exact e0⟩,
        by rw [Function.update_of_ne (by decide)]; exact e3⟩,
        by rw [Function.update_of_ne (by decide)]; exact e2⟩,
        by rw [Function.update_self, hJ.2]; rfl⟩⟩
  let jm1 : MiniExpr 6 := .bin .sub (slotE 0 9) (.const 1)
  have hIfMin : MiniStateOk _ _ _ _ _ _ _ _ := tmIf_ok (lib := lib) (cfg := cfg) (Mut :=
    Mut) (dataBits := dataBits)
    (witBits := witBits)
    (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    (G := fun env m => G3 env m ∧ dataBits 0 = false)
    (G0 := G')
    (G1 := fun env m => G3 env m ∧ dataBits 0 = false ∧ jReq < (tvParams cfg.M).J - 1)
    (G' := G') (cE := .bin .lt (.var 2) jm1) (Δ := d2 + 32) (Δ0 := d2 + 60)
    (Δ' := Δ0 + 140 * (cfg.M + 2) + 380) (b0 := 0) (b1 := 14)
    (by dsimp only [d2, jm1, slotE, MiniExpr.memCost]; linarith only [hB])
    (by dsimp only [d2, jm1, slotE, MiniExpr.memCost]; linarith only) (by linarith only [hB])
    (fun env m ⟨⟨⟨⟨⟨hm, e0⟩, e3⟩, e2⟩, e5⟩, hd0⟩ => by
      have hJ := tmOk_slot (witBits := witBits) e0 (tvParamsMemOk_mono hm hP) (i := 9) (by decide)
      have hC := tmOk_lt (tmOk_congr (tmOk_var 2) e2) (tmOk_sub hJ (tmOk_const (hcW 1 (by decide))))
      refine ⟨hC.1, fun hev m' hmm => ?_, fun hev m' hmm => ?_⟩
      · have hge : (tvParams cfg.M).J - 1 ≤ jReq := by
          rw [hC.2] at hev
          change (if jReq < (tvParams cfg.M).J - 1 then 1 else 0) = 0 at hev
          by_cases h : jReq < (tvParams cfg.M).J - 1
          · simp [h] at hev
          · omega
        exact ⟨memMono_trans hm hmm, by rw [e5, hSpecEq, hd0]; simp [min_eq_left hge]; omega⟩
      · have hlt : jReq < (tvParams cfg.M).J - 1 := by
          rw [hC.2] at hev
          change (if jReq < (tvParams cfg.M).J - 1 then 1 else 0) ≠ 0 at hev
          split_ifs at hev <;> omega
        exact ⟨⟨⟨⟨⟨memMono_trans hm hmm, e0⟩, e3⟩, e2⟩, e5⟩, hd0, hlt⟩)
    (miniStateOk_mono (fun _ => tmInv_mono (fun _ _ h => h) (by dsimp only [d2]; linarith only))
      (fun _ h => h) le_rfl miniStateOk_nil)
    (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by dsimp only [MiniExpr.timeCost]; omega)
      (tmSet_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
        (G := fun env m => G3 env m ∧ dataBits 0 = false ∧ jReq < (tvParams cfg.M).J - 1)
        (G' := G') (i := 5) (e := .bin .add (.var 2) (.const 1))
        (Δ := d2 + 60) (Δ' := Δ0 + 140 * (cfg.M + 2) + 380)
        (by dsimp only [d2, MiniExpr.memCost]; linarith only [hB])
        (by dsimp only [d2, MiniExpr.memCost]; linarith only)
        fun env m ⟨⟨⟨⟨⟨hm, _⟩, _⟩, e2⟩, _⟩, hd0, hlt⟩ => by
          have hA := tmOk_add (cfg := cfg) (witBits := witBits) (mem :=
            m) (tmOk_congr (tmOk_var 2) e2) (tmOk_const (hcW 1 (by decide)))
            (by omega)
          refine ⟨hA.1, fun sa sb hma hfr => ⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr, ?_⟩⟩
          rw [Function.update_self, hA.2, hSpecEq, hd0]; simp [min_eq_right hlt.le]))
  have hIfMode : MiniStateOk _ _ _ _ _ _ _ _ := tmIf_ok (lib := lib) (cfg := cfg) (Mut :=
    Mut) (dataBits := dataBits)
    (witBits := witBits)
    (fp := fp) (s0 := s0) (vs := vs) (cs := cs) (G := G3)
    (G0 := fun env m => G3 env m ∧ dataBits 0 = false) (G1 := G') (G' := G')
    (cE := .var 3) (Δ := d2 + 24) (Δ0 := d2 + 32) (Δ' := Δ0 + 140 * (cfg.M + 2) + 380)
    (b0 := 30) (b1 := 0) (by dsimp only [d2, MiniExpr.memCost]; linarith only [hB])
    (by dsimp only [d2, MiniExpr.memCost]; linarith only) (by linarith only [hB])
    (fun env m ⟨⟨⟨⟨hm, e0⟩, e3⟩, e2⟩, e5⟩ => by
      refine ⟨trivial, fun hev m' hmm => ?_, fun hev m' hmm => ?_⟩
      · have hd0 : dataBits 0 = false := by
          change env 3 = 0 at hev; rw [e3] at hev; cases h : dataBits 0 <;> simp [h] at hev ⊢
        exact ⟨⟨⟨⟨⟨memMono_trans hm hmm, e0⟩, e3⟩, e2⟩, e5⟩, hd0⟩
      · have hd0 : dataBits 0 = true := by
          change env 3 ≠ 0 at hev; rw [e3] at hev; cases h : dataBits 0 <;> simp [h] at hev ⊢
        exact ⟨memMono_trans hm hmm, by rw [e5, hSpecEq, hd0]; simp; omega⟩)
    (miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by dsimp only [jm1, slotE, MiniExpr.timeCost]; rw [Nat.zero_max]) hIfMin)
    (miniStateOk_mono (fun _ => tmInv_mono (fun _ _ h => h) (by dsimp only [d2]; linarith only))
      (fun _ h => h) le_rfl miniStateOk_nil)
  unfold tvPreAuditStop seqListMini
  dsimp only; intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by rw [hesT]; dsimp only [slotE, MiniExpr.timeCost]; omega)
    (miniStateOk_seq hS3 (miniStateOk_seq hC2 (miniStateOk_seq hS5
      (miniStateOk_seq hIfMode miniStateOk_nil))))) he

theorem tvPreAudit_execOk {lib : List MiniInstr} {offs : TVMainOffsets} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hC : CoreSpecs lib coreOffs cfg dataBits witBits)
    (hValid : MiniSubSpec tvValidCode lib offs.offValid cfg dataBits witBits
      (fun mem args => ∃ P, args = [P] ∧ TVParamsMemOk cfg mem P (tvParams cfg.M))
      (fun _ args _ res => ∃ P, args = [P] ∧
        res = [if tvValid cfg.M (tvParams cfg.M) then 1 else 0])
      (fun _ => tvValidMem) (fun _ => tvValidTime))
    (hPad : MiniSubSpec tvPadOkCode lib offs.offPad cfg dataBits witBits
      (fun mem args => ∃ P, args = [P] ∧ TVParamsMemOk cfg mem P (tvParams cfg.M) ∧
        tvValid cfg.M (tvParams cfg.M))
      (fun _ args _ res => ∃ P, args = [P] ∧
        res = [if tvPadOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0])
      (fun _ => tvPadOkMem cfg.M) (fun _ => tvPadOkTime cfg.M))
    (hPValid : MiniSubSpec tvParamsValidCode lib offs.offPValid cfg dataBits witBits
      (fun mem args => ∃ P, args = [P] ∧ TVParamsMemOk cfg mem P (tvParams cfg.M) ∧
        tvValid cfg.M (tvParams cfg.M))
      (fun _ args _ res => ∃ P, args = [P] ∧
        res = [if tvParamsValid cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0])
      (fun _ => tvParamsValidMem cfg.M) (fun _ => tvParamsValidTime cfg.M))
    (hW : TVMainWidth cfg) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (tvPreAuditSub offs) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          tvPreAuditPre cfg s.mem args ∧
          s.mem.length + tvPreAuditMem cfg.M + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvPreAuditMem cfg.M ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          tvPreAuditPost cfg dataBits s.mem args s'.mem res)
        (fun _ => tvPreAuditTime cfg.M) := by
  have hM := cfg.hM4
  have hN3 : 216 ≤ (cfg.M + 2) ^ 3 := Nat.pow_le_pow_left (show 6 ≤ cfg.M + 2 by omega) 3
  have hN13 : cfg.M + 2 ≤ (cfg.M + 2) ^ 3 :=
    by simpa using tm_pow_le (show 6 ≤ cfg.M + 2 by omega) (a := 1) (b := 3) (by decide)
  let bM := tvPreAuditMem cfg.M - 40
  let bT := tvPreAuditTime cfg.M - 20
  intro Mut args vs r cs
  refine miniExecBlockOk_mono
    (fun s ⟨h1, h2, h3⟩ => ⟨h1, h2, by dsimp only [bM, tvPreAuditMem] at h3 ⊢; omega⟩)
    (fun s s' _ ⟨res, h1, h2, h3, _, h5⟩ =>
      ⟨res, h1, h2, by dsimp only [bM, tvPreAuditMem] at h3 ⊢; omega, by omega, h5⟩)
    (fun _ _ => by dsimp only [bT, tvPreAuditTime]; omega)
    (miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 1) (K := 6) (fun _ => bM) (fun _ => bT)
      (body := tvPreAuditBody offs) (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
      (PreMem := tvPreAuditPre cfg) (PostMem := tvPreAuditPost cfg dataBits)
      (by decide) (fun _ _ ⟨_, ha, _⟩ => by rw [ha]; rfl) ?_ Mut args vs r cs)
  intro Mut0 a0 vs0 cs0 fp orig s0 _ _ horigFp _ hBound hfr0 ⟨P, ha0, hP⟩
  subst ha0
  have horig : orig.mem.length ≤ fp := by omega
  have hcW : 0 < 2 ^ cfg.W := Nat.two_pow_pos _
  intro code hext off ms b rem hc hrel hlen hpc ⟨hf0, hs0Max⟩ hcont
  have hs0B : s0.mem.length + bM ≤ cfg.maxMem := by have := hf0.2.1.1; omega
  have hD0s : s0.mem[0]? = some (if dataBits 0 then 1 else 0) := by
    have h1 := hf0.1.1.hData 0 (by omega)
    have h2 := hf0.2.1.2 0 (by have := hf0.1.1.hLen; have := cfg.minAddr_ge; omega) (by omega)
      (by omega)
    exact h2.symm.trans h1
  have hD0 : 0 < orig.mem.length ∧ orig.mem.getD 0 0 = if dataBits 0 then 1 else 0 := by
    have hlt : 0 < orig.mem.length := by
      have := hP.2 0 (by decide); omega
    have h1 := hfr0.2 0 hlt (fun h => h) (by omega)
    rw [hD0s] at h1
    exact ⟨hlt, by rw [List.getD_eq_getElem?_getD, ← h1]; rfl⟩
  let G0 (env : Fin 6 → ℕ) (m : List ℕ) : Prop := MemMono cfg.M orig.mem m ∧ env 0 = P
  let Gz (env : Fin 6 → ℕ) (m : List ℕ) : Prop := G0 env m ∧ env 5 = 0
  let Gf (env : Fin 6 → ℕ) (m : List ℕ) : Prop :=
    MemMono cfg.M orig.mem m ∧ env 5 = tvPreAuditSpec cfg dataBits
  let d1 := 32 + tvValidMem
  let d2 := d1 + 40 + tvPadOkMem cfg.M
  let d3 := d2 + 40 + tvParamsValidMem cfg.M
  let dFin := d3 + 140 * (cfg.M + 2) + 400
  have hdFinB : dFin + 100 ≤ bM := by
    dsimp only [dFin, d3, d2, d1, bM, tvPreAuditMem, tvValidMem, tvPadOkMem, tvParamsValidMem]
    omega
  have htmB : 600 + tvValidTime + tvPadOkTime cfg.M + tvParamsValidTime cfg.M +
      80 * (cfg.M + 2) ≤ bT := by
    dsimp only [bT, tvPreAuditTime, tvValidTime, tvPadOkTime, tvParamsValidTime]
    omega
  have hS5 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut :=
    Mut0) (dataBits := dataBits)
    (witBits := witBits)
    (fp := fp) (s0 := s0) (vs := vs0)
      (cs := cs0) (G := G0) (G' := Gz) (i := 5) (e := .const 0) (Δ := 0) (Δ' := 12)
    (by dsimp only [MiniExpr.memCost]; omega) (by dsimp only [MiniExpr.memCost]; omega)
    fun env m ⟨hm, e0⟩ => ⟨hcW, fun sa sb hma hfr =>
      ⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
        by rw [Function.update_of_ne (by decide)]; exact e0⟩, by rw [Function.update_self]; rfl⟩⟩
  have hCV : MiniStateOk _ _ _ _ _ _ _ _ := tmCall_ok (lib := lib) (cfg := cfg) (Mut := Mut0)
    (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0) hValid
    (fun _ _ _ hm ⟨Q, ha, hQ⟩ => ⟨Q, ha, tvParamsMemOk_mono hm hQ⟩)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, hr⟩ => by rw [hr]; rfl)
    (G := Gz) (G' := fun env m =>
      Gz env m ∧ env 1 = if tvValid cfg.M (tvParams cfg.M) then 1 else 0)
    (i := 1) (es := [.var 0]) (Δ := 12) (Δ' := d1) (maxE := tvValidMem) (maxT := tvValidTime)
    (by dsimp only [argsMemCost, MiniExpr.memCost]
        dsimp only [dFin, d3, d2, d1] at hdFinB; linarith only [hs0B, hdFinB])
    (by dsimp only [argsMemCost, MiniExpr.memCost, d1]; linarith only)
    fun env m ⟨⟨hm, e0⟩, e5⟩ => ⟨⟨trivial, trivial⟩,
      ⟨P, by simp [evalArgs, MiniExpr.eval, e0], tvParamsMemOk_mono hm hP⟩, le_rfl, le_rfl,
      fun sa sb rv hma hfr ⟨_, _, hr⟩ => by
        injection hr with erv _
        exact ⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
          by rw [Function.update_of_ne (by decide)]; exact e0⟩,
          by rw [Function.update_of_ne (by decide)]; exact e5⟩, by rw [Function.update_self, erv]⟩⟩
  have hBranch1 : tvValid cfg.M (tvParams cfg.M) →
      MiniStateOk lib
        (seqListMini [tmCall (K := 6) offs.offPad [.var 0] 1,
          tmIf (K := 6) (.var 1) [] (seqListMini [tmCall (K := 6) offs.offPValid [.var 0] 1,
            tmIf (K := 6) (.var 1) [] tvPreAuditStop])])
        cfg dataBits witBits
        (TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 Gz (d1 + 8))
        (TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 Gf dFin)
        (400 + tvPadOkTime cfg.M + tvParamsValidTime cfg.M + 80 * (cfg.M + 2)) := by
    intro hv
    have hCP : MiniStateOk _ _ _ _ _ _ _ _ := tmCall_ok (lib := lib) (cfg := cfg) (Mut := Mut0)
      (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0) hPad
      (fun _ _ _ hm ⟨Q, ha, hQ, hv'⟩ => ⟨Q, ha, tvParamsMemOk_mono hm hQ, hv'⟩)
      (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, hr⟩ => by rw [hr]; rfl)
      (G := Gz) (G' := fun env m => Gz env m ∧
        env 1 = if tvPadOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) then 1 else 0)
      (i := 1) (es := [.var 0]) (Δ := d1 + 8) (Δ' := d2)
      (maxE := tvPadOkMem cfg.M) (maxT := tvPadOkTime cfg.M)
      (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
      (by dsimp only [argsMemCost, MiniExpr.memCost, d2]; omega)
      fun env m ⟨⟨hm, e0⟩, e5⟩ => ⟨⟨trivial, trivial⟩,
        ⟨P, by simp [evalArgs, MiniExpr.eval, e0], tvParamsMemOk_mono hm hP, hv⟩, le_rfl, le_rfl,
        fun sa sb rv hma hfr ⟨_, _, hr⟩ => by
          injection hr with erv _
          exact ⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
            by rw [Function.update_of_ne (by decide)]; exact e0⟩,
            by rw [Function.update_of_ne (by decide)]; exact e5⟩,
            by rw [Function.update_self, erv]; rfl⟩⟩
    have hBranch2 : tvPadOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true →
        MiniStateOk lib
          (seqListMini [tmCall (K := 6) offs.offPValid [.var 0] 1,
            tmIf (K := 6) (.var 1) [] tvPreAuditStop])
          cfg dataBits witBits
          (TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 Gz (d2 + 8))
          (TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 Gf dFin)
          (300 + tvParamsValidTime cfg.M + 80 * (cfg.M + 2)) := by
      intro hpad
      have hCPV : MiniStateOk _ _ _ _ _ _ _ _ := tmCall_ok (lib := lib) (cfg := cfg) (Mut := Mut0)
        (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0) hPValid
        (fun _ _ _ hm ⟨Q, ha, hQ, hv'⟩ => ⟨Q, ha, tvParamsMemOk_mono hm hQ, hv'⟩)
        (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, hr⟩ => by rw [hr]; rfl)
        (G := Gz) (G' := fun env m => Gz env m ∧
          env 1 = if tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) then 1 else 0)
        (i := 1) (es := [.var 0]) (Δ := d2 + 8) (Δ' := d3)
        (maxE := tvParamsValidMem cfg.M) (maxT := tvParamsValidTime cfg.M)
        (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
        (by dsimp only [argsMemCost, MiniExpr.memCost, d3]; omega)
        fun env m ⟨⟨hm, e0⟩, e5⟩ => ⟨⟨trivial, trivial⟩,
          ⟨P, by simp [evalArgs, MiniExpr.eval, e0], tvParamsMemOk_mono hm hP, hv⟩, le_rfl, le_rfl,
          fun sa sb rv hma hfr ⟨_, _, hr⟩ => by
            injection hr with erv _
            exact ⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
              by rw [Function.update_of_ne (by decide)]; exact e0⟩,
              by rw [Function.update_of_ne (by decide)]; exact e5⟩,
              by rw [Function.update_self, erv]; rfl⟩⟩
      have hIf3 : MiniStateOk _ _ _ _ _ _ _ _ := tmIf_ok (lib := lib) (cfg := cfg) (Mut :=
        Mut0) (dataBits := dataBits)
        (witBits := witBits)
        (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0) (G := fun env m => Gz env m ∧
          env 1 = if tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) then 1 else 0)
        (G0 := Gf) (G1 := fun env m => G0 env m ∧
          tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true) (G' := Gf)
        (cE := .var 1) (Δ := d3) (Δ0 := d3 + 8) (Δ' := dFin) (b0 := 0)
        (b1 := 80 * (cfg.M + 2) + 220)
        (by dsimp only [MiniExpr.memCost]
            dsimp only [dFin] at hdFinB; linarith only [hs0B, hdFinB])
        (by dsimp only [MiniExpr.memCost]; linarith only)
        (by linarith only [hs0B, hdFinB])
        (fun env m ⟨⟨⟨hm, e0⟩, e5⟩, e1⟩ => ⟨trivial, fun hev m' hmm => by
          have hf : tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = false := by
            change env 1 = 0 at hev; rw [e1] at hev
            cases h : tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) <;>
              simp [h] at hev ⊢
          exact ⟨memMono_trans hm hmm, by unfold tvPreAuditSpec; simp [hf, e5]⟩,
          fun hev m' hmm => by
            have ht : tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true := by
              change env 1 ≠ 0 at hev; rw [e1] at hev
              cases h : tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) <;>
                simp [h] at hev ⊢
            exact ⟨⟨memMono_trans hm hmm, e0⟩, ht⟩⟩)
        (miniStateOk_mono (fun _ => tmInv_mono (fun _ _ h => h)
          (by dsimp only [dFin]; linarith only)) (fun _ h => h) le_rfl
          miniStateOk_nil)
        (fun hext' _ _ _ _ hc' hrel' hlen' hpc' ⟨hf', hG0, hpv⟩ hcont' =>
          tvPreAudit_stop_ok (Mut := Mut0) (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (orig := orig) (s0 := s0) (vs := vs0) (cs := cs0) (Δ0 := d3 + 8)
            hC hW hv hpad hpv horig hD0 hP
            (by dsimp only [dFin] at hdFinB; linarith only [hs0B, hdFinB])
            hext' hc' hrel' hlen' hpc' ⟨hf', hG0⟩ fun ms'' hpc'' ⟨hf'', hGf⟩ =>
              hcont' ms'' hpc'' ⟨⟨hf''.1, hf''.2.1,
                by have h1 := hf''.2.2; dsimp only [dFin]; linarith only [h1]⟩, hGf⟩)
      unfold seqListMini
      intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega)
        (miniStateOk_seq hCPV (miniStateOk_seq hIf3 miniStateOk_nil))) he
    have hIf2 : MiniStateOk _ _ _ _ _ _ _ _ := tmIf_ok (lib := lib) (cfg := cfg) (Mut :=
      Mut0) (dataBits := dataBits)
      (witBits := witBits)
      (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0) (G := fun env m => Gz env m ∧
        env 1 = if tvPadOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) then 1 else 0)
      (G0 := Gf) (G1 := fun env m => Gz env m ∧
        tvPadOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true) (G' := Gf)
      (cE := .var 1) (Δ := d2) (Δ0 := d2 + 8) (Δ' := dFin) (b0 := 0)
      (b1 := 300 + tvParamsValidTime cfg.M + 80 * (cfg.M + 2))
      (by dsimp only [MiniExpr.memCost]
          dsimp only [dFin, d3] at hdFinB; linarith only [hs0B, hdFinB])
      (by dsimp only [MiniExpr.memCost]; linarith only)
      (by linarith only [hs0B, hdFinB])
      (fun env m ⟨⟨⟨hm, e0⟩, e5⟩, e1⟩ => ⟨trivial, fun hev m' hmm => by
        have hf : tvPadOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = false := by
          change env 1 = 0 at hev; rw [e1] at hev
          cases h : tvPadOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) <;> simp [h] at hev ⊢
        exact ⟨memMono_trans hm hmm, by unfold tvPreAuditSpec; simp [hf, e5]⟩,
        fun hev m' hmm => by
          have ht : tvPadOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true := by
            change env 1 ≠ 0 at hev; rw [e1] at hev
            cases h : tvPadOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) <;> simp [h] at hev ⊢
          exact ⟨⟨⟨memMono_trans hm hmm, e0⟩, e5⟩, ht⟩⟩)
      (miniStateOk_mono (fun _ => tmInv_mono (fun _ _ h => h)
        (by dsimp only [dFin, d3]; linarith only)) (fun _ h => h) le_rfl
        miniStateOk_nil)
      (fun hext' _ _ _ _ hc' hrel' hlen' hpc' ⟨hf', hGz, hpad⟩ hcont' =>
        hBranch2 hpad hext' hc' hrel' hlen' hpc' ⟨hf', hGz⟩ hcont')
    unfold seqListMini
    intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega)
      (miniStateOk_seq hCP (miniStateOk_seq hIf2 miniStateOk_nil))) he
  have hIf1 : MiniStateOk _ _ _ _ _ _ _ _ := tmIf_ok (lib := lib) (cfg := cfg) (Mut :=
    Mut0) (dataBits := dataBits)
    (witBits := witBits)
    (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0) (G := fun env m => Gz env m ∧
      env 1 = if tvValid cfg.M (tvParams cfg.M) then 1 else 0)
    (G0 := Gf) (G1 := fun env m => Gz env m ∧ tvValid cfg.M (tvParams cfg.M)) (G' := Gf)
    (cE := .var 1) (Δ := d1) (Δ0 := d1 + 8) (Δ' := dFin) (b0 := 0)
    (b1 := 400 + tvPadOkTime cfg.M + tvParamsValidTime cfg.M + 80 * (cfg.M + 2))
    (by dsimp only [MiniExpr.memCost]
        dsimp only [dFin, d3, d2] at hdFinB; linarith only [hs0B, hdFinB])
    (by dsimp only [MiniExpr.memCost]; linarith only)
    (by linarith only [hs0B, hdFinB])
    (fun env m ⟨⟨⟨hm, e0⟩, e5⟩, e1⟩ => ⟨trivial, fun hev m' hmm => by
      have hf : ¬ tvValid cfg.M (tvParams cfg.M) := by
        change env 1 = 0 at hev; rw [e1] at hev; split_ifs at hev; omega
      exact ⟨memMono_trans hm hmm, by unfold tvPreAuditSpec; simp [hf, e5]⟩,
      fun hev m' hmm => by
        have ht : tvValid cfg.M (tvParams cfg.M) := by
          change env 1 ≠ 0 at hev; rw [e1] at hev
          by_cases h : tvValid cfg.M (tvParams cfg.M)
          · exact h
          · simp [h] at hev
        exact ⟨⟨⟨memMono_trans hm hmm, e0⟩, e5⟩, ht⟩⟩)
    (miniStateOk_mono (fun _ => tmInv_mono (fun _ _ h => h)
      (by dsimp only [dFin, d3, d2]; linarith only)) (fun _ h => h) le_rfl
      miniStateOk_nil)
    (fun hext' _ _ _ _ hc' hrel' hlen' hpc' ⟨hf', hGz, hv⟩ hcont' =>
      hBranch1 hv hext' hc' hrel' hlen' hpc' ⟨hf', hGz⟩ hcont')
  have hRet : MiniStateOk _ _ _ _ _ _ _ _ := miniStateOk_returnExpr (lib := lib) (cfg :=
    cfg) (Mut := Mut0)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 6) (s0 := s0) (vs := vs0)
    (cs := cs0) (e := .var 5) (P := TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 Gf dFin)
    (envOf := readEnv fp 6) (Δ := dFin) (PostMem := tvPreAuditPost cfg dataBits) (args := [P])
    hBound (fun s hs => ⟨hs.1, trivial, by
      have h1 := hs.1.2.2; dsimp only [MiniExpr.memCost]; linarith only [h1, hs0B, hdFinB]⟩)
    (fun s _ hs _ _ => ⟨P, rfl, congrArg (fun v => [v]) hs.2.2⟩)
  have hAll : MiniStateOk lib (tvPreAuditBody offs) cfg dataBits witBits
      (TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 G0 0)
      (fun s' => ∃ res, MiniMachineOk cfg Mut0 dataBits witBits s' (res ++ vs0) cs0 ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 6) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bM ∧ tvPreAuditPost cfg dataBits orig.mem [P] s'.mem res)
      bT := by
    unfold tvPreAuditBody seqListMini
    intro _c he; exact (miniStateOk_mono (fun _ h => h)
      (fun (s' : MiniState) ⟨res, h1, h2, h3, ⟨Q, ha, hr⟩⟩ =>
        ⟨res, h1, h2, by dsimp only [MiniExpr.memCost] at h3; linarith only [h3, hdFinB],
          ⟨Q, ha, hr⟩⟩)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega)
      (miniStateOk_seq hS5 (miniStateOk_seq hCV (miniStateOk_seq hIf1
        (miniStateOk_seq hRet miniStateOk_nil))))) he
  have heq := miniFrameOk_readEnv_eq hf0.1
  exact hAll hext hc hrel hlen hpc
    ⟨by rw [heq]; exact hf0,
      ⟨memMono_stepFrame horig (memMono_of_frameFalse hfr0) hf0.2.1, by rw [heq]; rfl⟩⟩ hcont

end PreAudit


end Superlinear.ComputationBridge.TransferMode
