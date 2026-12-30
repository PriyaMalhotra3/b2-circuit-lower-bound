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

public import Superlinear.ComputationBridge.FieldSubroutines

/-!
# Circuit, `T2`/`T3` Audit, and `T5` Schedule `MiniCEK` Subroutines

Provides verified `MiniSubSpec` implementations for `findCommonRows`, `findCommonRowsPattern`,
`checkBStarWitness`, `checkT3MajorityCert`, `buildQStepCircuit`, `t5Schedule`, `t5StageQueries`,
and `evalT5StageRule`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.CircuitAndRAMSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines

section CommonHelpers

private theorem list1_eq_inj {a a' : ℕ} (h : [a] = [a']) : a = a' := by
  injection h

theorem miniMachineOk_data_getD {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {s : MiniState} {vs cs : List ℕ}
    (hmok : MiniMachineOk cfg Mut dataBits witBits s vs cs) {i : ℕ} (hi : i < cfg.M) :
    s.mem.getD i 0 = if dataBits i then 1 else 0 := by
  have hd := hmok.hData i hi
  simp [List.getD, hd]

theorem miniMachineOk_data_safe {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {s : MiniState} {vs cs : List ℕ}
    (hmok : MiniMachineOk cfg Mut dataBits witBits s vs cs) {i : ℕ} (hi : i < cfg.M) :
    i < s.mem.length ∧ i ≠ cfg.M :=
      ⟨by have := hmok.hLen; unfold MiniCfg.minAddr at this; omega, Nat.ne_of_lt hi⟩

theorem findIrredF2_bounds {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m ≤ findIrredF2 m ∧ findIrredF2 m < 2 ^ (m + 1) := by
  unfold findIrredF2
  cases h : ((List.range (2 ^ m)).find? (fun tail => isIrredF2 (2 ^ m + tail) m)) with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    have h2 : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    rw [pow_succ']
    omega
  | some tail =>
    have hmem := List.mem_of_find?_eq_some h
    rw [List.mem_range] at hmem
    simp only [Option.map_some, Option.getD_some]
    rw [pow_succ']
    omega

theorem miniStateOk_returnExpr_shrink_pres {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut OrigMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {e : MiniExpr K} {P : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop} {args : List ℕ}
    (hSubMut : ∀ a, OrigMut a → Mut a)
    (hBound : ∀ a, OrigMut a → cfg.minAddr ≤ a ∧ a < fp)
    (hP : ∀ s, P s → FrameInv cfg Mut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      e.safe cfg witBits s.mem (envOf s) ∧ s.mem.length + e.memCost + 12 ≤ cfg.maxMem)
    (hPost : ∀ s s', P s →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s' →
      MemFrame cfg.M (fun _ => False) s s' →
      s'.mem.length ≤ s0.mem.length + Δ + e.memCost + 4 →
      PostMem s0.mem args s'.mem [e.eval cfg witBits s.mem (envOf s)]) :
    MiniStateOk lib (seqMini (e.compile 0) freeFrameProg) cfg dataBits witBits P
      (fun s' => ∃ res, MiniMachineOk cfg OrigMut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + Δ + e.memCost + 4 ∧
        PostMem s0.mem args s'.mem res)
      (e.timeCost + 2) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  obtain ⟨⟨hf, hf0, hml⟩, hs, hmm⟩ := hP ms hp
  let resVal := e.eval cfg witBits ms.mem (envOf ms)
  have h1 : MiniExecBlockOk lib (e.compile 0) cfg dataBits witBits
      (fun s => s = ms ∧ P s)
      (fun _ s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [resVal] vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + e.memCost)
      (fun _ => e.timeCost) :=
    (miniFrameOk_expr (lib := lib) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (envOf ms) e [] vs cs)
      |> miniExecBlockOk_mono (Pre' := fun s => s = ms ∧ P s)
        (Post' := fun _ s1 =>
          MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [resVal] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + e.memCost)
        (fun _ h => by rw [h.1]; exact ⟨hf, hs, by omega⟩)
        (fun _ _ ⟨heq, _⟩ ⟨hf1, hfr1, hm1⟩ =>
          ⟨by rw [heq] at hf1; exact hf1, by rw [heq] at hfr1; exact hfr1,
            by rw [heq] at hm1; exact hm1⟩)
        (fun _ _ => le_rfl)
  have h2 : MiniExecBlockOk lib freeFrameProg cfg dataBits witBits
      (fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [resVal] vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + e.memCost)
      (fun _ s' => ∃ res, MiniMachineOk cfg OrigMut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + Δ + e.memCost + 4 ∧
        PostMem s0.mem args s'.mem res)
      (fun _ => 2) :=
    miniExecBlockOk_mono
      (fun s1 ⟨hf1, _, hm1⟩ => ⟨hf1, by omega⟩)
      (fun s1 s2 ⟨_, hms1, hm1⟩ ⟨hok2, hfr2, hm2⟩ => by
        have hfrAll : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s2 :=
          memFrame_false_to_frameMut (memFrame_false_to_frameMut hf0 hms1) hfr2
        have hfrSelf : MemFrame cfg.M (fun _ => False) ms s2 :=
          memFrame_trans hms1 hfr2 (fun _ _ h => h)
        have hml0' : s2.mem.length ≤ s0.mem.length + Δ + e.memCost + 4 := by omega
        exact ⟨[resVal], by simpa using hok2, hfrAll, hml0',
          hPost ms s2 hp hfrAll hfrSelf hml0'⟩)
      (fun _ _ => le_rfl)
      (miniExecBlockOk_of_blockOk
        (miniFrameOk_freeFrame_shrink (envOf ms) resVal vs cs hSubMut hBound))
  refine miniHaltsWith_mono (by omega)
    (miniExecBlockOk_seq h1 h2
      (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun _ _ => by omega) (fun _ _ _ _ => le_rfl)
      hext hc hrel hlen hpc ⟨rfl, hp⟩ hcont)

end CommonHelpers

/-! ### Subroutine 1: `findCommonRows` -/

section FindCommonRows

def cmnNatPref (irredQ logQ poly1 poly2 r : ℕ) : List ℕ :=
  if poly1 = poly2 then []
  else (List.range r).filter fun j =>
    decide (evalDeg30Addr irredQ logQ poly1 j = evalDeg30Addr irredQ logQ poly2 j)

theorem cmnNatPref_succ (irredQ logQ poly1 poly2 r : ℕ) (hne : poly1 ≠ poly2) :
    cmnNatPref irredQ logQ poly1 poly2 (r + 1) =
      cmnNatPref irredQ logQ poly1 poly2 r ++
        (if evalDeg30Addr irredQ logQ poly1 r = evalDeg30Addr irredQ logQ poly2 r then [r]
          else []) := by
  simp only [cmnNatPref, hne, ↓reduceIte, List.range_succ, List.filter_append, List.filter_cons,
    List.filter_nil]
  by_cases heq : evalDeg30Addr irredQ logQ poly1 r = evalDeg30Addr irredQ logQ poly2 r <;>
    simp [heq]

theorem cmnNatPref_mono {irredQ logQ poly1 poly2 r1 r2 : ℕ} (h : r1 ≤ r2) :
    (cmnNatPref irredQ logQ poly1 poly2 r1).length ≤
      (cmnNatPref irredQ logQ poly1 poly2 r2).length ∧
    ∀ j, j < (cmnNatPref irredQ logQ poly1 poly2 r1).length →
      (cmnNatPref irredQ logQ poly1 poly2 r2).getD j 0 =
        (cmnNatPref irredQ logQ poly1 poly2 r1).getD j 0 := by
  by_cases hne : poly1 = poly2
  · simp [cmnNatPref, hne]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => simp
    | succ d ih =>
      have ih' := ih (by omega)
      rw [← Nat.add_assoc, cmnNatPref_succ _ _ _ _ (r1 + d) hne]
      refine ⟨le_trans ih'.1 (by simp), fun j hj => ?_⟩
      have hj2 : j < (cmnNatPref irredQ logQ poly1 poly2 (r1 + d)).length :=
        lt_of_lt_of_le hj ih'.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj2,
        ← List.getD_eq_getElem?_getD]
      exact ih'.2 j hj

theorem cmnNatPref_eq_findCommonRows (irredQ logQ a poly1 poly2 : ℕ) :
    cmnNatPref irredQ logQ poly1 poly2 a =
      (findCommonRows irredQ logQ a poly1 poly2).map Fin.val := by
  unfold cmnNatPref findCommonRows
  by_cases hne : poly1 = poly2
  · simp [hne]
  · simp only [hne, ↓reduceIte]
    have hmap : ((List.finRange a).filter fun r =>
        decide (evalDeg30Addr irredQ logQ poly1 r.val =
          evalDeg30Addr irredQ logQ poly2 r.val)).map Fin.val =
        ((List.finRange a).map Fin.val).filter
          (fun j => decide (evalDeg30Addr irredQ logQ poly1 j =
            evalDeg30Addr irredQ logQ poly2 j)) := by
      induction (List.finRange a) with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons, List.map_cons]
        split_ifs <;> simp [ih]
    have hfin : (List.finRange a).map Fin.val = List.range a :=
      List.ext_getElem (by simp) (fun i hi1 hi2 => by simp)
    rw [hmap, hfin]

def fcrCond : MiniExpr 10 :=
  .bin .mul (.bin .sub (.const 1) (.bin .eq (.var 3) (.var 4)))
    (.bin .mul (.bin .lt (.var 7) (.var 2)) (.bin .lt (.var 5) (.const 31)))

def fcrStepBody (evalDeg30Off : ℕ) : List MiniInstr :=
  let c1Call := seqMini (compileArgs 0 ([.var 0, .var 1, .var 3, .var 7] : List (MiniExpr 10)))
    (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 8))
  let c2Call := seqMini (compileArgs 0 ([.var 0, .var 1, .var 4, .var 7] : List (MiniExpr 10)))
    (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 9))
  let storeAddr : MiniExpr 10 := .bin .add (.var 6) (.bin .add (.const 1) (.var 5))
  let incCnt := seqMini ((MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 10).compile 0)
    (setLocalProg 0 5)
  let onMatch := seqMini
    (seqMini (storeAddr.compile 0) (seqMini ((MiniExpr.var 7 : MiniExpr 10).compile 1)
      [⟨.store, 0⟩]))
    incCnt
  let ifMatch := seqMini ((MiniExpr.bin .eq (.var 8) (.var 9) : MiniExpr 10).compile 0)
    (ifJzMini [] onMatch)
  let incR := seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 10).compile 0)
    (setLocalProg 0 7)
  seqMini c1Call (seqMini c2Call (seqMini ifMatch incR))

def findCommonRowsBody (evalDeg30Off : ℕ) : List MiniInstr :=
  let allocCmn := seqMini ((MiniExpr.const 32 : MiniExpr 10).compile 0)
    (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 6))
  let loop := whileMini (fcrCond.compile 0) (fcrStepBody evalDeg30Off)
  let storeCnt := seqMini ((MiniExpr.var 6 : MiniExpr 10).compile 0)
    (seqMini ((MiniExpr.var 5 : MiniExpr 10).compile 1) [⟨.store, 0⟩])
  let retPtr := seqMini ((MiniExpr.var 6 : MiniExpr 10).compile 0) freeFrameProg
  seqMini allocCmn (seqMini loop (seqMini storeCnt retPtr))

def findCommonRowsCode (evalDeg30Off : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 5 10) (findCommonRowsBody evalDeg30Off)

def fcrStepMem (logQ : ℕ) : ℕ :=
  2 * (argsMemCost (K := 10) ([.var 0, .var 1, .var 3, .var 7] : List (MiniExpr 10)) +
    (7 + 4 + 14 * 4 + evalDeg30Mem logQ) + 12) + 180

private theorem fcrStepMem_eq (logQ : ℕ) :
    fcrStepMem logQ = 2 * (32 + (7 + 4 + 14 * 4 + evalDeg30Mem logQ) + 12) + 180 := rfl

def fcrBodyMem (a logQ : ℕ) : ℕ :=
  32 + 56 + (a + 1) * fcrStepMem logQ + 140

def fcrMem (a logQ : ℕ) : ℕ :=
  10 + 4 + 14 * 5 + fcrBodyMem a logQ

def fcrStepTime (logQ : ℕ) : ℕ :=
  2 * (argsTimeCost (K := 10) ([.var 0, .var 1, .var 3, .var 7] : List (MiniExpr 10)) +
    (2 + 6 * 4 + evalDeg30Time logQ) + 7) + 90

private theorem fcrStepTime_eq (logQ : ℕ) :
    fcrStepTime logQ = 2 * (16 + (2 + 6 * 4 + evalDeg30Time logQ) + 7) + 90 := rfl

def fcrBodyTime (a logQ : ℕ) : ℕ :=
  40 + (a + 1) * (fcrStepTime logQ + 30) + 40

def fcrTime (a logQ : ℕ) : ℕ :=
  2 + 6 * 5 + fcrBodyTime a logQ

private theorem fcrCond_memCost : fcrCond.memCost = 56 := rfl
private theorem fcrCond_timeCost : fcrCond.timeCost = 28 := rfl

def fcrEnv (irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2 : ℕ) : Fin 10 → ℕ
  | ⟨0, _⟩ => irredQ
  | ⟨1, _⟩ => logQ
  | ⟨2, _⟩ => a
  | ⟨3, _⟩ => poly1
  | ⟨4, _⟩ => poly2
  | ⟨5, _⟩ => cnt
  | ⟨6, _⟩ => cmnPtr
  | ⟨7, _⟩ => r
  | ⟨8, _⟩ => c1
  | ⟨9, _⟩ => c2

private theorem fcrEnv_upd5 (irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2 v : ℕ) :
    Function.update (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2) (5 : Fin 10) v =
      fcrEnv irredQ logQ a poly1 poly2 v cmnPtr r c1 c2 := by
  funext j; fin_cases j <;> rfl

private theorem fcrEnv_upd6 (irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2 v : ℕ) :
    Function.update (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2) (6 : Fin 10) v =
      fcrEnv irredQ logQ a poly1 poly2 cnt v r c1 c2 := by
  funext j; fin_cases j <;> rfl

private theorem fcrEnv_upd7 (irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2 v : ℕ) :
    Function.update (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2) (7 : Fin 10) v =
      fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr v c1 c2 := by
  funext j; fin_cases j <;> rfl

private theorem fcrEnv_upd8 (irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2 v : ℕ) :
    Function.update (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2) (8 : Fin 10) v =
      fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r v c2 := by
  funext j; fin_cases j <;> rfl

private theorem fcrEnv_upd9 (irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2 v : ℕ) :
    Function.update (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2) (9 : Fin 10) v =
      fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r c1 v := by
  funext j; fin_cases j <;> rfl

private theorem fcr_step_mem_le (r a logQ s0Len sLen extra Δ0 memBud : ℕ)
    (hr : r < a) (hΔ0 : Δ0 = 50 + r * fcrStepMem logQ)
    (hs : sLen ≤ s0Len + (Δ0 + extra))
    (hex : extra ≤ fcrStepMem logQ)
    (hB : 50 + a * fcrStepMem logQ + 140 ≤ memBud) :
    sLen + 20 ≤ s0Len + memBud := by
  have h1 : r + 1 ≤ a := hr
  have h2 : (r + 1) * fcrStepMem logQ ≤ a * fcrStepMem logQ :=
    Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at h2
  omega

private theorem fcr_end_mem_le (r a logQ s0Len sLen memBud : ℕ)
    (hr : r ≤ a) (hs : sLen ≤ s0Len + (50 + r * fcrStepMem logQ + 56))
    (hB : 50 + a * fcrStepMem logQ + 140 ≤ memBud) :
    sLen + 60 ≤ s0Len + memBud := by
  have h1 : r * fcrStepMem logQ ≤ a * fcrStepMem logQ :=
    Nat.mul_le_mul_right _ hr
  omega

private theorem fcr_step_body_ok {lib : List MiniInstr} {evalGFPolyOff evalDeg30Off : ℕ}
    {cfg : MiniCfg} {Mut Mut' : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {irredQ logQ a poly1 poly2 cmnPtr r0 memBud : ℕ}
    (hDeg30 : MiniSubSpec (evalDeg30AddrCode evalGFPolyOff) lib evalDeg30Off cfg dataBits witBits
      (fun _ args => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        2 ^ lQ ≤ iQ ∧ iQ < 2 ^ (lQ + 1) ∧ r < 2 ^ lQ ∧ 2 * lQ + 1 < cfg.W ∧ p < 2 ^ cfg.W)
      (fun _ args _ res => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        res = [evalDeg30Addr iQ lQ p r])
      (fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
      (fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0)))
    (hiqLo : 2 ^ logQ ≤ irredQ) (hiqHi : irredQ < 2 ^ (logQ + 1))
    (haQ : a ≤ 2 ^ logQ) (h2W : 2 * logQ + 1 < cfg.W)
    (hp1W : poly1 < 2 ^ cfg.W) (hp2W : poly2 < 2 ^ cfg.W)
    (hne : poly1 ≠ poly2) (hcmn0 : s0.mem.length ≤ cmnPtr) (hcmnFp : fp + 10 ≤ cmnPtr)
    (hMut' : Mut' = fun x => Mut x ∨ (cmnPtr ≤ x ∧ x < cmnPtr + 32))
    (hB : 50 + a * fcrStepMem logQ + 140 ≤ memBud) :
    let cmnPref := cmnNatPref irredQ logQ poly1 poly2
    let Inv : MiniState → Prop := fun s =>
      ∃ r cnt c1 c2, r ≤ a ∧ cnt ≤ 31 ∧
        (cnt = 31 → 31 ≤ (cmnPref r).length) ∧
        (cnt < 31 → cnt = (cmnPref r).length) ∧
        (∀ j, j < cnt → s.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref r).getD j 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 10 s0
          (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2) vs cs
          (50 + r * fcrStepMem logQ) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    let BodyPreAt : ℕ → MiniState → Prop := fun r s =>
      ∃ cnt c1 c2, r < a ∧ cnt < 31 ∧
        (∀ j, j < cnt → s.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref r).getD j 0) ∧
        cnt = (cmnPref r).length ∧
        FrameInv cfg Mut' dataBits witBits fp 10 s0
          (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2) vs cs
          (50 + r * fcrStepMem logQ + 56) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    let Var : MiniState → ℕ := fun s => a - readEnv fp 10 s 7
    MiniStateOk lib (fcrStepBody evalDeg30Off) cfg dataBits witBits
      (BodyPreAt r0) (fun s' => Inv s' ∧ Var s' < a - r0) (fcrStepTime logQ) := by
  intro cmnPref Inv BodyPreAt Var
  let arg1Es : List (MiniExpr 10) := [.var 0, .var 1, .var 3, .var 7]
  let arg2Es : List (MiniExpr 10) := [.var 0, .var 1, .var 4, .var 7]
  have hArgs1Mem : argsMemCost arg1Es = 32 := rfl
  have hArgs2Mem : argsMemCost arg2Es = 32 := rfl
  have hArgs1Tm : argsTimeCost arg1Es = 16 := rfl
  have hArgs2Tm : argsTimeCost arg2Es = 16 := rfl
  let maxExtra := 7 + 4 + 14 * 4 + evalDeg30Mem logQ
  let maxTime := 2 + 6 * 4 + evalDeg30Time logQ
  let Mid1 : MiniState → Prop := fun s =>
    ∃ cnt c2, r0 < a ∧ cnt < 31 ∧
      (∀ j, j < cnt → s.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref r0).getD j 0) ∧
      cnt = (cmnPref r0).length ∧
      FrameInv cfg Mut' dataBits witBits fp 10 s0
        (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r0
          (evalDeg30Addr irredQ logQ poly1 r0) c2) vs cs
        (50 + r0 * fcrStepMem logQ + 56 + (32 + maxExtra + 12)) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let Mid2 : MiniState → Prop := fun s =>
    ∃ cnt, r0 < a ∧ cnt < 31 ∧
      (∀ j, j < cnt → s.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref r0).getD j 0) ∧
      cnt = (cmnPref r0).length ∧
      FrameInv cfg Mut' dataBits witBits fp 10 s0
        (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r0
          (evalDeg30Addr irredQ logQ poly1 r0) (evalDeg30Addr irredQ logQ poly2 r0)) vs cs
        (50 + r0 * fcrStepMem logQ + 56 + 2 * (32 + maxExtra + 12)) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let Mid3 : MiniState → Prop := fun s =>
    ∃ cnt', r0 < a ∧ cnt' ≤ 31 ∧
      (cnt' = 31 → 31 ≤ (cmnPref (r0 + 1)).length) ∧
      (cnt' < 31 → cnt' = (cmnPref (r0 + 1)).length) ∧
      (∀ j, j < cnt' → s.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref (r0 + 1)).getD j 0) ∧
      FrameInv cfg Mut' dataBits witBits fp 10 s0
        (fcrEnv irredQ logQ a poly1 poly2 cnt' cmnPtr r0
          (evalDeg30Addr irredQ logQ poly1 r0) (evalDeg30Addr irredQ logQ poly2 r0)) vs cs
        (50 + r0 * fcrStepMem logQ + 56 + 2 * (32 + maxExtra + 12) + 70) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  have hc1 : MiniStateOk lib
      (seqMini (compileArgs 0 arg1Es) (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 8)))
      cfg dataBits witBits (BodyPreAt r0) Mid1 (16 + maxTime + 7) :=
    miniStateOk_callSet (Mut := Mut') (i := 8) (argEs := arg1Es)
      (envOf := readEnv fp 10) (maxExtra := maxExtra) (maxTime := maxTime)
      hDeg30
      (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
      (fun s ⟨cnt, c1, c2, hlt, hcnt, hmem, hpref, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have harg : evalArgs cfg witBits s.mem
            (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r0 c1 c2) arg1Es =
            [irredQ, logQ, poly1, r0] := rfl
        have hrQ : r0 < 2 ^ logQ := lt_of_lt_of_le hlt haQ
        have hmm : s.mem.length + argsMemCost arg1Es + (7 + 4 + 14 * 4 + evalDeg30Mem logQ) + 20 ≤
            cfg.maxMem := by
          have hmem2 := hf1.2.2
          have hM1 : s.mem.length + (32 + maxExtra + 20) ≤
              s0.mem.length + (50 + (r0 + 1) * fcrStepMem logQ) := by
            rw [Nat.succ_mul]
            have : 56 + (32 + maxExtra + 20) ≤ fcrStepMem logQ := by
              dsimp only [fcrStepMem, maxExtra]; omega
            omega
          have hM2 : (r0 + 1) * fcrStepMem logQ ≤ a * fcrStepMem logQ :=
            Nat.mul_le_mul_right _ hlt
          rw [hArgs1Mem]
          omega
        refine ⟨hf1, ⟨trivial, trivial, trivial, trivial, trivial⟩,
          ⟨irredQ, logQ, poly1, r0, harg, hiqLo, hiqHi, hrQ, h2W, hp1W⟩,
          le_rfl, le_rfl, by simpa [harg] using hmm⟩)
      (fun s s' rv ⟨cnt, c1, c2, hlt, hcnt, hmem, hpref, hf1, hm⟩ hf' hfr' hp' => by
        rw [miniFrameOk_readEnv_eq hf1.1, fcrEnv_upd8] at hf'
        have hrveq : rv = evalDeg30Addr irredQ logQ poly1 r0 := by
          rcases hp' with ⟨iQ, lQ, p, rr, haeq, hres⟩
          rw [miniFrameOk_readEnv_eq hf1.1] at haeq
          dsimp only [arg1Es, evalArgs, MiniExpr.eval, fcrEnv] at haeq
          simp only [List.map, List.cons.injEq, and_true] at haeq
          rcases haeq with ⟨rfl, rfl, rfl, rfl⟩
          exact list1_eq_inj hres
        rw [hrveq] at hf'
        have hmem' : ∀ j, j < cnt →
            s'.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref r0).getD j 0 := fun j hj => by
          rw [← hmem j hj]
          have hltS : cmnPtr + 1 + j < s.mem.length :=
            (hf1.1.1.hMutBound (cmnPtr + 1 + j)
              (Or.inl (hMut'.symm ▸ Or.inr ⟨by omega, by omega⟩))).2
          have hneM : cmnPtr + 1 + j ≠ cfg.M := by
            have := hf1.1.2.1; unfold MiniCfg.minAddr at this; omega
          have hnot : ¬ (fp ≤ cmnPtr + 1 + j ∧ cmnPtr + 1 + j < fp + 10) := by omega
          have hget := hfr'.2 (cmnPtr + 1 + j) hltS hnot hneM
          simp [List.getD, hget]
        refine ⟨cnt, c2, hlt, hcnt, hmem', hpref,
          ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hArgs1Mem] at this; omega⟩, hm⟩)
  have hc2 : MiniStateOk lib
      (seqMini (compileArgs 0 arg2Es) (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 9)))
      cfg dataBits witBits Mid1 Mid2 (16 + maxTime + 7) :=
    miniStateOk_callSet (Mut := Mut') (i := 9) (argEs := arg2Es)
      (envOf := readEnv fp 10) (maxExtra := maxExtra) (maxTime := maxTime)
      hDeg30
      (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
      (fun s ⟨cnt, c2, hlt, hcnt, hmem, hpref, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have harg : evalArgs cfg witBits s.mem
            (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r0
              (evalDeg30Addr irredQ logQ poly1 r0) c2) arg2Es =
            [irredQ, logQ, poly2, r0] := rfl
        have hrQ : r0 < 2 ^ logQ := lt_of_lt_of_le hlt haQ
        have hmm : s.mem.length + argsMemCost arg2Es + (7 + 4 + 14 * 4 + evalDeg30Mem logQ) + 20 ≤
            cfg.maxMem := by
          have hmem2 := hf1.2.2
          have hM1 : s.mem.length + (32 + maxExtra + 20) ≤
              s0.mem.length + (50 + (r0 + 1) * fcrStepMem logQ) := by
            rw [Nat.succ_mul]
            have : 56 + (32 + maxExtra + 12) + (32 + maxExtra + 20) ≤ fcrStepMem logQ := by
              dsimp only [fcrStepMem, maxExtra]; omega
            omega
          have hM2 : (r0 + 1) * fcrStepMem logQ ≤ a * fcrStepMem logQ :=
            Nat.mul_le_mul_right _ hlt
          rw [hArgs2Mem]
          omega
        refine ⟨hf1, ⟨trivial, trivial, trivial, trivial, trivial⟩,
          ⟨irredQ, logQ, poly2, r0, harg, hiqLo, hiqHi, hrQ, h2W, hp2W⟩,
          le_rfl, le_rfl, by simpa [harg] using hmm⟩)
      (fun s s' rv ⟨cnt, c2, hlt, hcnt, hmem, hpref, hf1, hm⟩ hf' hfr' hp' => by
        rw [miniFrameOk_readEnv_eq hf1.1, fcrEnv_upd9] at hf'
        have hrveq : rv = evalDeg30Addr irredQ logQ poly2 r0 := by
          rcases hp' with ⟨iQ, lQ, p, rr, haeq, hres⟩
          rw [miniFrameOk_readEnv_eq hf1.1] at haeq
          dsimp only [arg2Es, evalArgs, MiniExpr.eval, fcrEnv] at haeq
          simp only [List.map, List.cons.injEq, and_true] at haeq
          rcases haeq with ⟨rfl, rfl, rfl, rfl⟩
          exact list1_eq_inj hres
        rw [hrveq] at hf'
        have hmem' : ∀ j, j < cnt →
            s'.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref r0).getD j 0 := fun j hj => by
          rw [← hmem j hj]
          have hltS : cmnPtr + 1 + j < s.mem.length :=
            (hf1.1.1.hMutBound (cmnPtr + 1 + j)
              (Or.inl (hMut'.symm ▸ Or.inr ⟨by omega, by omega⟩))).2
          have hneM : cmnPtr + 1 + j ≠ cfg.M := by
            have := hf1.1.2.1; unfold MiniCfg.minAddr at this; omega
          have hnot : ¬ (fp ≤ cmnPtr + 1 + j ∧ cmnPtr + 1 + j < fp + 10) := by omega
          have hget := hfr'.2 (cmnPtr + 1 + j) hltS hnot hneM
          simp [List.getD, hget]
        refine ⟨cnt, hlt, hcnt, hmem', hpref,
          ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hArgs2Mem] at this; omega⟩, hm⟩)
  let eqE : MiniExpr 10 := .bin .eq (.var 8) (.var 9)
  let storeAddr : MiniExpr 10 := .bin .add (.var 6) (.bin .add (.const 1) (.var 5))
  let incCntE : MiniExpr 10 := .bin .add (.var 5) (.const 1)
  let onMatch := seqMini
    (seqMini (storeAddr.compile 0)
      (seqMini ((MiniExpr.var 7 : MiniExpr 10).compile 1) [⟨.store, 0⟩]))
    (seqMini (incCntE.compile 0) (setLocalProg 0 5))
  let ifMatch := seqMini (eqE.compile 0) (ifJzMini [] onMatch)
  have hMatchElse : MiniStateOk lib onMatch cfg dataBits witBits
      (fun s => ∃ sm, Mid2 sm ∧ eqE.eval cfg witBits sm.mem (readEnv fp 10 sm) ≠ 0 ∧
        MiniFrameOk cfg Mut' dataBits witBits s fp 10 (readEnv fp 10 sm) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) sm s ∧ s.mem.length ≤ sm.mem.length + eqE.memCost)
      Mid3 40 := by
    let PElse : MiniState → Prop := fun s =>
      ∃ cnt, r0 < a ∧ cnt < 31 ∧
        evalDeg30Addr irredQ logQ poly1 r0 = evalDeg30Addr irredQ logQ poly2 r0 ∧
        (∀ j, j < cnt → s.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref r0).getD j 0) ∧
        cnt = (cmnPref r0).length ∧
        FrameInv cfg Mut' dataBits witBits fp 10 s0
          (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r0
            (evalDeg30Addr irredQ logQ poly1 r0) (evalDeg30Addr irredQ logQ poly2 r0)) vs cs
          (50 + r0 * fcrStepMem logQ + 56 + 2 * (32 + maxExtra + 12) + 18) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    let MidStore : MiniState → Prop := fun s =>
      ∃ cnt, r0 < a ∧ cnt < 31 ∧
        evalDeg30Addr irredQ logQ poly1 r0 = evalDeg30Addr irredQ logQ poly2 r0 ∧
        (∀ j, j < cnt + 1 → s.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref (r0 + 1)).getD j 0) ∧
        cnt + 1 = (cmnPref (r0 + 1)).length ∧
        FrameInv cfg Mut' dataBits witBits fp 10 s0
          (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r0
            (evalDeg30Addr irredQ logQ poly1 r0) (evalDeg30Addr irredQ logQ poly2 r0)) vs cs
          (50 + r0 * fcrStepMem logQ + 56 + 2 * (32 + maxExtra + 12) + 18 + 30) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    have hStore : MiniStateOk lib
        (seqMini (storeAddr.compile 0)
          (seqMini ((MiniExpr.var 7 : MiniExpr 10).compile 1) [⟨.store, 0⟩]))
        cfg dataBits witBits PElse MidStore 16 :=
      miniStateOk_store (addrE := storeAddr) (valE := .var 7) (envOf := readEnv fp 10)
        (fun s ⟨cnt, hlt, hcnt, heq, hmem, hpref, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have h1W : 1 < 2 ^ cfg.W :=
            lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
          have h31W : 31 < 2 ^ cfg.W :=
            lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
          have hlenBound : cmnPtr + 1 + cnt < s.mem.length :=
            (hf1.1.1.hMutBound (cmnPtr + 1 + cnt)
              (Or.inl (hMut'.symm ▸ Or.inr ⟨by omega, by omega⟩))).2
          have hsMem := hf1.2.2
          have hM1 : s.mem.length ≤ s0.mem.length + (50 + (r0 + 1) * fcrStepMem logQ) := by
            rw [Nat.succ_mul]
            have : 56 + 2 * (32 + maxExtra + 12) + 18 ≤ fcrStepMem logQ := by
              dsimp only [fcrStepMem, maxExtra]; omega
            omega
          have hM2 : (r0 + 1) * fcrStepMem logQ ≤ a * fcrStepMem logQ :=
            Nat.mul_le_mul_right _ hlt
          have hsMax : s.mem.length < cfg.maxMem := by omega
          have hcmnW : cmnPtr + (1 + cnt) < 2 ^ cfg.W :=
            lt_trans (by omega) (lt_trans hsMax cfg.hMaxW)
          have hsa : storeAddr.safe cfg witBits s.mem
              (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r0
                (evalDeg30Addr irredQ logQ poly1 r0) (evalDeg30Addr irredQ logQ poly2 r0)) :=
            ⟨Or.inl rfl, trivial, ⟨Or.inl rfl, h1W, trivial, by change 1 + cnt < 2 ^ cfg.W; omega⟩,
              hcmnW⟩
          have hma : storeAddr.memCost = 22 := rfl
          have hmv : (MiniExpr.var 7 : MiniExpr 10).memCost = 8 := rfl
          have hevAddr : storeAddr.eval cfg witBits s.mem
              (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r0
                (evalDeg30Addr irredQ logQ poly1 r0) (evalDeg30Addr irredQ logQ poly2 r0)) =
              cmnPtr + (1 + cnt) := rfl
          refine ⟨hf1, hsa, trivial, ?_, ?_⟩
          · rw [hma, hmv]
            have h1 : (r0 + 1) * fcrStepMem logQ ≤ a * fcrStepMem logQ :=
              Nat.mul_le_mul_right _ hlt
            have h2 : (r0 + 1) * fcrStepMem logQ = r0 * fcrStepMem logQ + fcrStepMem logQ :=
              Nat.succ_mul _ _
            have h3 : 56 + 2 * (32 + maxExtra + 12) + 18 + 42 ≤ fcrStepMem logQ := by
              dsimp only [fcrStepMem, maxExtra]; omega
            omega
          · rw [hevAddr]
            refine ⟨hMut'.symm ▸ Or.inr ⟨by omega, by omega⟩, by omega, by omega, by omega⟩)
        (fun s s' ⟨cnt, hlt, hcnt, heq, hmem, hpref, hf1, hm⟩ hf' hml' hpres hset => by
          let envS := fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r0
            (evalDeg30Addr irredQ logQ poly1 r0) (evalDeg30Addr irredQ logQ poly2 r0)
          have henv : readEnv fp 10 s = envS := miniFrameOk_readEnv_eq hf1.1
          rw [henv] at hf' hpres hset
          have hevA : storeAddr.eval cfg witBits s.mem envS = cmnPtr + 1 + cnt := by
            dsimp only [storeAddr, MiniExpr.eval, miniBinEval, envS, fcrEnv]; omega
          have hevV : (MiniExpr.var 7 : MiniExpr 10).eval cfg witBits s.mem envS = r0 := rfl
          rw [hevA] at hpres hset
          rw [hevV] at hset
          have hs'Mem : ∀ j, j < cnt + 1 →
              s'.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref (r0 + 1)).getD j 0 := by
            intro j hj
            dsimp only [cmnPref]
            rw [cmnNatPref_succ _ _ _ _ r0 hne]
            simp only [heq, ↓reduceIte]
            by_cases hjlt : j < cnt
            · have hltS : cmnPtr + 1 + j < s.mem.length :=
                (hf1.1.1.hMutBound (cmnPtr + 1 + j)
                  (Or.inl (hMut'.symm ▸ Or.inr ⟨by omega, by omega⟩))).2
              have hneM : cmnPtr + 1 + j ≠ cfg.M := by
                have := hf1.1.2.1; unfold MiniCfg.minAddr at this; omega
              have hneA : cmnPtr + 1 + j ≠ cmnPtr + 1 + cnt := by omega
              have hsmj := hpres (cmnPtr + 1 + j) hltS hneA hneM
              rw [List.getD_eq_getElem?_getD, hsmj, ← List.getD_eq_getElem?_getD, hmem j hjlt]
              have hj2 : j < (cmnPref r0).length := by omega
              simp only [cmnPref, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_left hj2]
            · obtain rfl : j = cnt := by omega
              rw [List.getD_eq_getElem?_getD, hset]
              simp only [Option.getD_some]
              have hlenP : (cmnNatPref irredQ logQ poly1 poly2 r0).length = j := hpref.symm
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenP,
                Nat.sub_self]
              rfl
          have hpref' : cnt + 1 = (cmnPref (r0 + 1)).length := by
            dsimp only [cmnPref] at hpref ⊢
            rw [cmnNatPref_succ _ _ _ _ r0 hne]; simp [heq, hpref]
          have hma : storeAddr.memCost = 22 := rfl
          have hmv : (MiniExpr.var 7 : MiniExpr 10).memCost = 8 := rfl
          refine ⟨cnt, hlt, hcnt, heq, hs'Mem, hpref',
            ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hma, hmv] at hml'; omega⟩, hm⟩)
    have hInc : MiniStateOk lib (seqMini (incCntE.compile 0) (setLocalProg 0 5))
        cfg dataBits witBits MidStore Mid3 11 :=
      miniStateOk_setVar (i := 5) (e := incCntE) (envOf := readEnv fp 10)
        (fun s ⟨cnt, hlt, hcnt, heq, hmem, hpref, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have h1W : 1 < 2 ^ cfg.W :=
            lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
          have h32W : cnt + 1 < 2 ^ cfg.W := by
            have : (32 : ℕ) ≤ 2 ^ cfg.W := show 2 ^ 5 ≤ 2 ^ cfg.W from
              Nat.pow_le_pow_right (by decide) cfg.hW5
            omega
          let envS := fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r0
            (evalDeg30Addr irredQ logQ poly1 r0) (evalDeg30Addr irredQ logQ poly2 r0)
          have hsE : incCntE.safe cfg witBits s.mem envS :=
            ⟨Or.inl rfl, trivial, h1W, h32W⟩
          have hme : incCntE.memCost = 12 := rfl
          have hM1 : s.mem.length + 26 ≤ s0.mem.length + (50 + (r0 + 1) * fcrStepMem logQ) := by
            rw [Nat.succ_mul]
            have hstep : 56 + 2 * (32 + maxExtra + 12) + 18 + 30 + 26 ≤ fcrStepMem logQ := by
              rw [fcrStepMem_eq]; dsimp only [maxExtra]; omega
            have := hf1.2.2; omega
          have hM2 : (r0 + 1) * fcrStepMem logQ ≤ a * fcrStepMem logQ :=
            Nat.mul_le_mul_right _ hlt
          exact ⟨hf1, hsE, by rw [hme]; omega⟩)
        (fun s s' ⟨cnt, hlt, hcnt, heq, hmem, hpref, hf1, hm⟩ hf' hfr' => by
          rw [miniFrameOk_readEnv_eq hf1.1, fcrEnv_upd5] at hf'
          have hev : incCntE.eval cfg witBits s.mem
              (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r0
                (evalDeg30Addr irredQ logQ poly1 r0)
                (evalDeg30Addr irredQ logQ poly2 r0)) = cnt + 1 := rfl
          rw [hev] at hf'
          have hmem' : ∀ j, j < cnt + 1 →
              s'.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref (r0 + 1)).getD j 0 := fun j hj => by
            rw [← hmem j hj]
            have hltS : cmnPtr + 1 + j < s.mem.length :=
              (hf1.1.1.hMutBound (cmnPtr + 1 + j)
                (Or.inl (hMut'.symm ▸ Or.inr ⟨by omega, by omega⟩))).2
            have hneM : cmnPtr + 1 + j ≠ cfg.M := by
              have := hf1.1.2.1; unfold MiniCfg.minAddr at this; omega
            have hnot : ¬ (fp ≤ cmnPtr + 1 + j ∧ cmnPtr + 1 + j < fp + 10) := by omega
            have hget := hfr'.2 (cmnPtr + 1 + j) hltS hnot hneM
            simp [List.getD, hget]
          have h31 : cnt + 1 = 31 → 31 ≤ (cmnPref (r0 + 1)).length := fun hc31 => by
            dsimp only [cmnPref] at hpref ⊢
            omega
          have hme : incCntE.memCost = 12 := rfl
          refine ⟨cnt + 1, hlt, by omega, h31, fun _ => hpref, hmem',
            ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hme] at this; omega⟩, hm⟩)
    have hMatchElsePre : ∀ s,
        (∃ sm, Mid2 sm ∧ eqE.eval cfg witBits sm.mem (readEnv fp 10 sm) ≠ 0 ∧
          MiniFrameOk cfg Mut' dataBits witBits s fp 10 (readEnv fp 10 sm) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) sm s ∧ s.mem.length ≤ sm.mem.length + eqE.memCost) →
        PElse s := by
      intro s ⟨sm, hm2, hev, hfs, hfr, hml⟩
      rcases hm2 with ⟨cnt, hlt, hcnt, hmem, hpref, hf1, hm⟩
      rw [miniFrameOk_readEnv_eq hf1.1] at hev hfs
      have heq : evalDeg30Addr irredQ logQ poly1 r0 = evalDeg30Addr irredQ logQ poly2 r0 := by
        dsimp only [eqE, MiniExpr.eval, miniBinEval, fcrEnv] at hev
        by_cases h : evalDeg30Addr irredQ logQ poly1 r0 = evalDeg30Addr irredQ logQ poly2 r0
        · exact h
        · simp [h] at hev
      have hm18 : eqE.memCost = 18 := rfl
      rw [hm18] at hml
      have hmem' : ∀ j, j < cnt →
          s.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref r0).getD j 0 := fun j hj => by
        have hltS : cmnPtr + 1 + j < sm.mem.length :=
          (hf1.1.1.hMutBound (cmnPtr + 1 + j)
            (Or.inl (hMut'.symm ▸ Or.inr ⟨by omega, by omega⟩))).2
        have hneM : cmnPtr + 1 + j ≠ cfg.M := by
          have := hf1.1.2.1; unfold MiniCfg.minAddr at this; omega
        have hget := hfr.2 (cmnPtr + 1 + j) hltS (fun h => h) hneM
        rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD, hmem j hj]
      exact ⟨cnt, hlt, hcnt, heq, hmem', hpref,
        ⟨hfs, memFrame_false_to_frameMut hf1.2.1 hfr, by have := hf1.2.2; omega⟩, hm⟩
    exact (miniStateOk_mono (c' := 40) hMatchElsePre (fun _ h => h) (by decide)
      (miniStateOk_seq hStore hInc) : MiniStateOk lib onMatch cfg dataBits witBits _ Mid3 40)
  have hMatchThen : MiniStateOk lib ([] : List MiniInstr) cfg dataBits witBits
      (fun s => ∃ sm, Mid2 sm ∧ eqE.eval cfg witBits sm.mem (readEnv fp 10 sm) = 0 ∧
        MiniFrameOk cfg Mut' dataBits witBits s fp 10 (readEnv fp 10 sm) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) sm s ∧ s.mem.length ≤ sm.mem.length + eqE.memCost)
      Mid3 0 :=
    miniStateOk_mono (fun s ⟨sm, ⟨cnt, hlt, hcnt, hmem, hpref, hf1, hm⟩, hev, hfs, hfr, hml⟩ => by
      rw [miniFrameOk_readEnv_eq hf1.1] at hev hfs
      have hneEq : evalDeg30Addr irredQ logQ poly1 r0 ≠ evalDeg30Addr irredQ logQ poly2 r0 := by
        dsimp only [eqE, MiniExpr.eval, miniBinEval, fcrEnv] at hev
        intro heq; rw [heq] at hev
        simp at hev
      have hm18 : eqE.memCost = 18 := rfl
      rw [hm18] at hml
      have hpref' : cnt = (cmnPref (r0 + 1)).length := by
        dsimp only [cmnPref] at hpref ⊢
        rw [cmnNatPref_succ _ _ _ _ r0 hne]; simp [hneEq, hpref]
      have hmem' : ∀ j, j < cnt →
          s.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref (r0 + 1)).getD j 0 := fun j hj => by
        have hltS : cmnPtr + 1 + j < sm.mem.length :=
          (hf1.1.1.hMutBound (cmnPtr + 1 + j)
            (Or.inl (hMut'.symm ▸ Or.inr ⟨by omega, by omega⟩))).2
        have hneM : cmnPtr + 1 + j ≠ cfg.M := by
          have := hf1.1.2.1; unfold MiniCfg.minAddr at this; omega
        have hget := hfr.2 (cmnPtr + 1 + j) hltS (fun h => h) hneM
        rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD, hmem j hj]
        dsimp only [cmnPref]
        rw [cmnNatPref_succ _ _ _ _ r0 hne]; simp only [hneEq, ↓reduceIte, List.append_nil]
      exact ⟨cnt, hlt, by omega, fun h31 => absurd h31 (by omega), fun _ => hpref', hmem',
        ⟨hfs, memFrame_false_to_frameMut hf1.2.1 hfr, by have := hf1.2.2; omega⟩, hm⟩)
      (fun _ h => h) le_rfl miniStateOk_nil
  have hIfMatch : MiniStateOk lib ifMatch cfg dataBits witBits Mid2 Mid3 60 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by have : eqE.timeCost = 9 := rfl; omega)
      (miniStateOk_ifExpr (readEnv fp 10) eqE vs cs
        (fun s ⟨cnt, hlt, hcnt, hmem, hpref, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hm18 : eqE.memCost = 18 := rfl
          have hM1 : s.mem.length + 30 ≤
              s0.mem.length + (50 + (r0 + 1) * fcrStepMem logQ) := by
            rw [Nat.succ_mul]
            have : 56 + 2 * (32 + maxExtra + 12) + 30 ≤ fcrStepMem logQ := by
              dsimp only [fcrStepMem, maxExtra]; omega
            have := hf1.2.2; omega
          have hM2 : (r0 + 1) * fcrStepMem logQ ≤ a * fcrStepMem logQ :=
            Nat.mul_le_mul_right _ hlt
          exact ⟨hf1.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by rw [hm18]; omega⟩)
        hMatchThen hMatchElse
        (fun s ⟨cnt', hlt, _, _, _, _, hf1, hm⟩ => by
          have hM1 : s.mem.length + 4 ≤ s0.mem.length + (50 + (r0 + 1) * fcrStepMem logQ) := by
            rw [Nat.succ_mul]
            have : 56 + 2 * (32 + maxExtra + 12) + 70 + 4 ≤ fcrStepMem logQ := by
              rw [fcrStepMem_eq]; dsimp only [maxExtra]; omega
            have := hf1.2.2; omega
          have hM2 : (r0 + 1) * fcrStepMem logQ ≤ a * fcrStepMem logQ :=
            Nat.mul_le_mul_right _ hlt
          exact ⟨hf1.1.1.hLen, by omega⟩)
        (fun s p ⟨cnt', h1, h2, h3, h4, h5, hf1, hm⟩ =>
          ⟨cnt', h1, h2, h3, h4, h5, frameInv_with_pc p hf1, hm⟩))
  let incRE : MiniExpr 10 := .bin .add (.var 7) (.const 1)
  have hIncR : MiniStateOk lib (seqMini (incRE.compile 0) (setLocalProg 0 7))
      cfg dataBits witBits Mid3 (fun s => Inv s ∧ Var s < a - r0) 11 := by
    refine miniStateOk_setVar (i := 7) (e := incRE) (envOf := readEnv fp 10)
      (fun s ⟨cnt', hlt, hcnt', h31, hlt31, hmem, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have h1W : 1 < 2 ^ cfg.W :=
          lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
        have hlogW : logQ < cfg.W := by omega
        have hr1Q : r0 + 1 < 2 ^ cfg.W :=
          lt_of_le_of_lt (le_trans hlt haQ) (Nat.pow_lt_pow_right (by decide) hlogW)
        have hme : incRE.memCost = 12 := rfl
        have hM1 : s.mem.length + 12 + 10 ≤ s0.mem.length + (50 + (r0 + 1) * fcrStepMem logQ) := by
          rw [Nat.succ_mul]
          have : 56 + 2 * (32 + maxExtra + 12) + 70 + 22 ≤ fcrStepMem logQ := by
            rw [fcrStepMem_eq]; dsimp only [maxExtra]; omega
          have := hf1.2.2; omega
        have hM2 : (r0 + 1) * fcrStepMem logQ ≤ a * fcrStepMem logQ :=
          Nat.mul_le_mul_right _ hlt
        exact ⟨hf1, ⟨Or.inl rfl, trivial, h1W, hr1Q⟩, by rw [hme]; omega⟩)
      (fun s s' ⟨cnt', hlt, hcnt', h31, hlt31, hmem, hf1, hm⟩ hf' hfr' => by
        rw [miniFrameOk_readEnv_eq hf1.1, fcrEnv_upd7] at hf'
        have hev : incRE.eval cfg witBits s.mem
            (fcrEnv irredQ logQ a poly1 poly2 cnt' cmnPtr r0
              (evalDeg30Addr irredQ logQ poly1 r0)
              (evalDeg30Addr irredQ logQ poly2 r0)) = r0 + 1 := rfl
        rw [hev] at hf'
        have hmem' : ∀ j, j < cnt' →
            s'.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref (r0 + 1)).getD j 0 := fun j hj => by
          rw [← hmem j hj]
          have hltS : cmnPtr + 1 + j < s.mem.length :=
            (hf1.1.1.hMutBound (cmnPtr + 1 + j)
              (Or.inl (hMut'.symm ▸ Or.inr ⟨by omega, by omega⟩))).2
          have hneM : cmnPtr + 1 + j ≠ cfg.M := by
            have := hf1.1.2.1; unfold MiniCfg.minAddr at this; omega
          have hnot : ¬ (fp ≤ cmnPtr + 1 + j ∧ cmnPtr + 1 + j < fp + 10) := by omega
          have hget := hfr'.2 (cmnPtr + 1 + j) hltS hnot hneM
          simp [List.getD, hget]
        have hme : incRE.memCost = 12 := rfl
        have hleMem : 50 + r0 * fcrStepMem logQ + 56 + 2 * (32 + maxExtra + 12) + 70 + 12 + 10 ≤
            50 + (r0 + 1) * fcrStepMem logQ := by
          rw [Nat.add_mul, Nat.one_mul, fcrStepMem_eq]
          dsimp only [maxExtra]; omega
        have hinv' : Inv s' := ⟨r0 + 1, cnt', _, _, hlt, hcnt', h31, hlt31, hmem',
          ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hm⟩
        have hvar' : Var s' = a - (r0 + 1) := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf'.1]; rfl
        exact ⟨hinv', by omega⟩)
  exact (miniStateOk_mono (c' := fcrStepTime logQ) (fun _ h => h) (fun _ h => h)
    (by rw [fcrStepTime_eq]; dsimp only [maxTime]; omega)
    (miniStateOk_seq hc1 (miniStateOk_seq hc2 (miniStateOk_seq hIfMatch hIncR))) :
    MiniStateOk lib (fcrStepBody evalDeg30Off) cfg dataBits witBits
      (BodyPreAt r0) (fun s' => Inv s' ∧ Var s' < a - r0) (fcrStepTime logQ))

theorem findCommonRows_execOk {lib : List MiniInstr} {evalGFPolyOff evalDeg30Off : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hDeg30 : MiniSubSpec (evalDeg30AddrCode evalGFPolyOff) lib evalDeg30Off cfg dataBits witBits
      (fun _ args => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        2 ^ lQ ≤ iQ ∧ iQ < 2 ^ (lQ + 1) ∧ r < 2 ^ lQ ∧ 2 * lQ + 1 < cfg.W ∧ p < 2 ^ cfg.W)
      (fun _ args _ res => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        res = [evalDeg30Addr iQ lQ p r])
      (fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
      (fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (findCommonRowsCode evalDeg30Off) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ irredQ logQ a poly1 poly2, args = [irredQ, logQ, a, poly1, poly2] ∧
            2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ a ≤ 2 ^ logQ ∧
            2 * logQ + 1 < cfg.W ∧ poly1 < 2 ^ cfg.W ∧ poly2 < 2 ^ cfg.W) ∧
          s.mem.length + fcrMem (args.getD 2 0) (args.getD 1 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + fcrMem (args.getD 2 0) (args.getD 1 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          ∃ irredQ logQ a poly1 poly2 cmnPtr, args = [irredQ, logQ, a, poly1, poly2] ∧
            res = [cmnPtr] ∧
            let cmn := findCommonRows irredQ logQ a poly1 poly2
            let cnt := s'.mem.getD cmnPtr 0
            (cmn.length > 30 → 30 < cnt) ∧
            (cmn.length ≤ 30 → cnt = cmn.length ∧
              ∀ j (hj : j < cmn.length), s'.mem.getD (cmnPtr + 1 + j) 0 = (cmn[j]'hj).val))
        (fun _ => fcrTime (args.getD 2 0) (args.getD 1 0)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ irredQ logQ a poly1 poly2, args = [irredQ, logQ, a, poly1, poly2] ∧
      2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ a ≤ 2 ^ logQ ∧
      2 * logQ + 1 < cfg.W ∧ poly1 < 2 ^ cfg.W ∧ poly2 < 2 ^ cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args m' res =>
    ∃ irredQ logQ a poly1 poly2 cmnPtr, args = [irredQ, logQ, a, poly1, poly2] ∧
      res = [cmnPtr] ∧
      let cmn := findCommonRows irredQ logQ a poly1 poly2
      let cnt := m'.getD cmnPtr 0
      (cmn.length > 30 → 30 < cnt) ∧
      (cmn.length ≤ 30 → cnt = cmn.length ∧
        ∀ j (hj : j < cmn.length), m'.getD (cmnPtr + 1 + j) 0 = (cmn[j]'hj).val)
  let bodyMem : List ℕ → ℕ := fun args => fcrBodyMem (args.getD 2 0) (args.getD 1 0)
  let bodyTime : List ℕ → ℕ := fun args => fcrBodyTime (args.getD 2 0) (args.getD 1 0)
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 5) (K := 10) bodyMem bodyTime
    (PreMem := PreMem) (PostMem := PostMem) (by decide)
    (fun _ _ ⟨_, _, _, _, _, hargs, _⟩ => by rw [hargs]; rfl)
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 hlen hfp hfps0 hBound => ?_)
  intro code hext off ms b rem hc hrel hlenC hpc ⟨hf0, hpre, hmm0⟩ hcont
  rcases hpre with ⟨irredQ, logQ, a, poly1, poly2, rfl, hiqLo, hiqHi, haQ, h2W, hp1W, hp2W⟩
  have henv0 : (fun j : Fin 10 => ([irredQ, logQ, a, poly1, poly2] : List ℕ).getD j.1 0) =
      fcrEnv irredQ logQ a poly1 poly2 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hB : 50 + a * fcrStepMem logQ + 140 ≤ bodyMem [irredQ, logQ, a, poly1, poly2] := by
    change 50 + a * fcrStepMem logQ + 140 ≤ 32 + 56 + (a + 1) * fcrStepMem logQ + 140
    have hmul := Nat.mul_le_mul_right (fcrStepMem logQ) (Nat.le_add_right a 1)
    omega
  let memBud := bodyMem [irredQ, logQ, a, poly1, poly2]
  have hmemBudEq : memBud = 32 + 56 + (a + 1) * fcrStepMem logQ + 140 := rfl
  have hbodyTimeEq : bodyTime [irredQ, logQ, a, poly1, poly2] =
      40 + (a + 1) * (fcrStepTime logQ + 30) + 40 := rfl
  let cmnPref := cmnNatPref irredQ logQ poly1 poly2
  let PAlloc : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 10 s0
      (fcrEnv irredQ logQ a poly1 poly2 0 0 0 0 0) vs cs 0 s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let InvAt : ℕ → MiniState → Prop := fun cmnPtr s =>
    ∃ r cnt c1 c2, r ≤ a ∧ cnt ≤ 31 ∧
      (poly1 = poly2 → cnt = 0) ∧
      (cnt = 31 → 31 ≤ (cmnPref r).length) ∧
      (cnt < 31 → cnt = (cmnPref r).length) ∧
      (∀ j, j < cnt → s.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref r).getD j 0) ∧
      FrameInv cfg (fun x => Mut x ∨ (cmnPtr ≤ x ∧ x < cmnPtr + 32))
        dataBits witBits fp 10 s0
        (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2) vs cs
        (50 + r * fcrStepMem logQ) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let PostLoopAt : ℕ → MiniState → Prop := fun cmnPtr s =>
    ∃ cnt r c1 c2, cnt ≤ 31 ∧
      (poly1 = poly2 → cnt = 0) ∧
      (cnt = 31 → 31 ≤ (cmnPref a).length) ∧
      (cnt < 31 → cnt = (cmnPref a).length) ∧
      (∀ j, j < cnt → s.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref a).getD j 0) ∧
      FrameInv cfg (fun x => Mut x ∨ (cmnPtr ≤ x ∧ x < cmnPtr + 32))
        dataBits witBits fp 10 s0
        (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2) vs cs
        (50 + a * fcrStepMem logQ + 56) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let PostAll : MiniState → Prop := fun s =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s (res ++ vs) cs ∧
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 10) s0 s ∧
      s.mem.length ≤ s0.mem.length + memBud ∧
      PostMem s0.mem [irredQ, logQ, a, poly1, poly2] s.mem res
  let allocCmn := seqMini ((MiniExpr.const 32 : MiniExpr 10).compile 0)
    (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 6))
  have hAlloc : MiniStateOk lib allocCmn cfg dataBits witBits PAlloc
      (fun s => ∃ cmnPtr, s0.mem.length ≤ cmnPtr ∧ InvAt cmnPtr s) 7 :=
    miniStateOk_allocSet (i := 6) (lenE := .const 32) (envOf := readEnv fp 10)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have h32W : 32 < 2 ^ cfg.W := by
          have := hf1.2.2; have := hm; have := cfg.hMaxW
          rw [hmemBudEq] at hm; omega
        have hs0len : s.mem.length = s0.mem.length :=
          le_antisymm (Nat.add_zero s0.mem.length ▸ hf1.2.2) hf1.2.1.1
        refine ⟨hf1, h32W, ?_⟩
        dsimp only [MiniExpr.eval, MiniExpr.memCost]
        rw [hmemBudEq] at hm; omega)
      (fun s s' ptr ⟨hf1, hm⟩ hp1 hp2 hf' _ _ => by
        rw [miniFrameOk_readEnv_eq hf1.1, fcrEnv_upd6] at hf'
        have hptr : s0.mem.length ≤ ptr := le_trans hf1.2.1.1 hp1
        refine ⟨ptr, hptr, 0, 0, 0, 0, Nat.zero_le _, by decide, fun _ => rfl,
          fun h31 => absurd h31 (by decide), fun _ => by simp [cmnPref, cmnNatPref],
          fun _ hj => absurd hj (Nat.not_lt_zero _), ?_, hm⟩
        exact ⟨hf'.1, hf'.2.1, by
          have := hf'.2.2; dsimp only [MiniExpr.eval, MiniExpr.memCost] at this; omega⟩)
  let afterLoop := seqMini (whileMini (fcrCond.compile 0) (fcrStepBody evalDeg30Off))
    (seqMini (seqMini ((MiniExpr.var 6 : MiniExpr 10).compile 0)
        (seqMini ((MiniExpr.var 5 : MiniExpr 10).compile 1) [⟨.store, 0⟩]))
      (seqMini ((MiniExpr.var 6 : MiniExpr 10).compile 0) freeFrameProg))
  have hAfter : MiniStateOk lib afterLoop cfg dataBits witBits
      (fun s => ∃ cmnPtr, s0.mem.length ≤ cmnPtr ∧ InvAt cmnPtr s) PostAll
      ((a + 1) * (fcrStepTime logQ + 30) + 40) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨cmnPtr, hcmn0, hinv0⟩ hcont'
    let Mut' : ℕ → Prop := fun x => Mut x ∨ (cmnPtr ≤ x ∧ x < cmnPtr + 32)
    let Inv := InvAt cmnPtr
    let PostLoop := PostLoopAt cmnPtr
    let Var : MiniState → ℕ := fun s => a - readEnv fp 10 s 7
    let BodyPre : MiniState → Prop := fun s =>
      ∃ r cnt c1 c2, poly1 ≠ poly2 ∧ r < a ∧ cnt < 31 ∧
        (∀ j, j < cnt → s.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref r).getD j 0) ∧
        cnt = (cmnPref r).length ∧
        FrameInv cfg Mut' dataBits witBits fp 10 s0
          (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2) vs cs
          (50 + r * fcrStepMem logQ + 56) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    have hWhile : MiniExecBlockOk lib
        (whileMini (fcrCond.compile 0) (fcrStepBody evalDeg30Off))
        cfg dataBits witBits Inv (fun _ s' => PostLoop s')
        (fun s => (Var s + 1) * (fcrCond.timeCost + fcrStepTime logQ + 2)) :=
      miniStateOk_whileExpr Inv BodyPre PostLoop Var (readEnv fp 10)
        fcrCond (fcrStepTime logQ) vs cs
        (fun s ⟨r, cnt, c1, c2, hr, hcnt, _, _, _, _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have h31W : 31 < 2 ^ cfg.W :=
            lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
          have h1W : 1 < 2 ^ cfg.W :=
            lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
          have hlt1 : (if poly1 = poly2 then 1 else 0) ≤ 1 := by split_ifs <;> decide
          have hlt2 : (if r < a then 1 else 0) ≤ 1 := by split_ifs <;> decide
          have hlt3 : (if cnt < 31 then 1 else 0) ≤ 1 := by split_ifs <;> decide
          have hsCond : fcrCond.safe cfg witBits s.mem
              (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2) := by
            dsimp only [fcrCond, MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval,
              miniBinEval, fcrEnv]
            refine ⟨by simp, ⟨by simp, h1W, ⟨by simp, trivial, trivial, trivial⟩, trivial⟩,
              ⟨by simp, ⟨by simp, trivial, trivial, trivial⟩,
                ⟨by simp, trivial, h31W, trivial⟩,
                lt_of_le_of_lt (Nat.mul_le_mul hlt2 hlt3) h1W⟩,
              lt_of_le_of_lt (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul hlt2 hlt3)) h1W⟩
          have hmCond := fcr_end_mem_le r a logQ s0.mem.length s.mem.length memBud hr
            (by have := hf1.2.2; omega) hB
          have hm1 : r * fcrStepMem logQ ≤ a * fcrStepMem logQ :=
            Nat.mul_le_mul_right _ hr
          have hm2 : a * fcrStepMem logQ ≤ (a + 1) * fcrStepMem logQ :=
            Nat.mul_le_mul_right _ (Nat.le_add_right a 1)
          exact ⟨hf1.1, hsCond, by
            have := hf1.2.2; rw [hmemBudEq] at hm; rw [fcrCond_memCost]; omega⟩)
        (fun {cW} heW offW msW bW remW hcW hrelW hlenW hpcW
            ⟨r0, cnt0, c10, c20, hne, hlt0, hcnt0, hmem0, hpref0, hfW, hmW⟩ hcontW => by
          have hfpCmn : fp + 10 ≤ cmnPtr := by
            have := hf0.1.2.2.1; have := hf0.2.2; omega
          refine (fcr_step_body_ok (Mut := Mut) (vs := vs) (cs := cs) (r0 := r0) (cmnPtr := cmnPtr)
              hDeg30 hiqLo hiqHi haQ h2W hp1W hp2W hne hcmn0 hfpCmn rfl hB)
            heW hcW hrelW hlenW hpcW ⟨cnt0, c10, c20, hlt0, hcnt0, hmem0,
              hpref0, hfW, hmW⟩ fun s' hpc' ⟨hinv', hvar'⟩ => ?_
          rcases hinv' with ⟨r1, cnt1, c11, c21, hr1, hc11, h31, hlt31, hmem1, hf1, hm1⟩
          have hinvFull : Inv s' := ⟨r1, cnt1, c11, c21, hr1, hc11,
            fun hp => absurd hp hne, h31, hlt31, hmem1, hf1, hm1⟩
          have hvar0 : Var msW = a - r0 := by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfW.1]; rfl
          exact hcontW s' hpc' ⟨hinvFull, by rw [hvar0]; exact hvar'⟩)
        (fun s s1 ⟨r, cnt, c1, c2, hr, hcnt, hp2, h31, hlt31, hmem, hf1, hm⟩
            hfr hml hfs hcz => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hcz hfs
          have hzero : poly1 = poly2 ∨ a ≤ r ∨ 31 ≤ cnt := by
            dsimp only [fcrCond, MiniExpr.eval, miniBinEval, fcrEnv] at hcz
            by_cases hp : poly1 = poly2
            · exact Or.inl hp
            · by_cases hra : r < a
              · by_cases hca : cnt < 31
                · simp [hp, hra, hca] at hcz
                · exact Or.inr (Or.inr (by omega))
              · exact Or.inr (Or.inl (by omega))
          have hmem1 : ∀ j, j < cnt →
              s1.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref a).getD j 0 := by
            intro j hj
            have hltS : cmnPtr + 1 + j < s.mem.length :=
              (hf1.1.1.hMutBound (cmnPtr + 1 + j)
                (Or.inl (Or.inr ⟨by omega, by omega⟩))).2
            have hneM : cmnPtr + 1 + j ≠ cfg.M := by
              have := hf1.1.2.1; unfold MiniCfg.minAddr at this
              have := hf0.1.2.2.1; have := hf0.2.2; omega
            have hget := hfr.2 (cmnPtr + 1 + j) hltS (fun h => h) hneM
            rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD, hmem j hj]
            have hmono := (cmnNatPref_mono (irredQ := irredQ) (logQ := logQ)
              (poly1 := poly1) (poly2 := poly2) hr).2 j (by
                by_cases hlt31c : cnt < 31
                · have := hlt31 hlt31c; dsimp only [cmnPref] at this; omega
                · have := h31 (by omega); dsimp only [cmnPref] at this; omega)
            exact hmono.symm
          have hlt31' : cnt < 31 → cnt = (cmnPref a).length := by
            intro hclt
            rcases hzero with hp | hra | hca
            · rw [hp2 hp]; simp [cmnPref, cmnNatPref, hp]
            · have hreq : r = a := by omega
              exact hreq ▸ hlt31 hclt
            · omega
          have h31a : cnt = 31 → 31 ≤ (cmnPref a).length := fun hc31 => by
            have := h31 hc31
            have := (cmnNatPref_mono (irredQ := irredQ) (logQ := logQ)
              (poly1 := poly1) (poly2 := poly2) hr).1
            dsimp only [cmnPref] at *; omega
          have hleMem : s1.mem.length ≤ s0.mem.length + (50 + a * fcrStepMem logQ + 56) := by
            have h1 : r * fcrStepMem logQ ≤ a * fcrStepMem logQ :=
              Nat.mul_le_mul_right _ hr
            have := hf1.2.2; rw [fcrCond_memCost] at hml; omega
          exact ⟨cnt, r, c1, c2, hcnt, hp2, h31a, hlt31', hmem1,
            ⟨hfs, memFrame_false_to_frameMut hf1.2.1 hfr, hleMem⟩, hm⟩)
        (fun s s1 ⟨r, cnt, c1, c2, hr, hcnt, _, _, hlt31, hmem, hf1, hm⟩
            hfr hml hfs hcnz => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hcnz hfs
          have hnz : poly1 ≠ poly2 ∧ r < a ∧ cnt < 31 := by
            dsimp only [fcrCond, MiniExpr.eval, miniBinEval, fcrEnv] at hcnz
            by_cases hp : poly1 = poly2
            · simp [hp] at hcnz
            · by_cases hra : r < a
              · by_cases hca : cnt < 31
                · exact ⟨hp, hra, hca⟩
                · simp [hp, hra, hca] at hcnz
              · simp [hp, hra] at hcnz
          have hmem1 : ∀ j, j < cnt →
              s1.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref r).getD j 0 := fun j hj => by
            have hltS : cmnPtr + 1 + j < s.mem.length :=
              (hf1.1.1.hMutBound (cmnPtr + 1 + j)
                (Or.inl (Or.inr ⟨by omega, by omega⟩))).2
            have hneM : cmnPtr + 1 + j ≠ cfg.M := by
              have := hf1.1.2.1; unfold MiniCfg.minAddr at this
              have := hf0.1.2.2.1; have := hf0.2.2; omega
            have hget := hfr.2 (cmnPtr + 1 + j) hltS (fun h => h) hneM
            rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD, hmem j hj]
          have hvar1 : Var s1 = a - r := by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs]; rfl
          have hvars : Var s = a - r := by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
          have hleMem : s1.mem.length ≤ s0.mem.length + (50 + r * fcrStepMem logQ + 56) := by
            have := hf1.2.2; rw [fcrCond_memCost] at hml; omega
          exact ⟨⟨r, cnt, c1, c2, hnz.1, hnz.2.1, hnz.2.2, hmem1, hlt31 hnz.2.2,
            ⟨hfs, memFrame_false_to_frameMut hf1.2.1 hfr, hleMem⟩, hm⟩, by omega⟩)
        (fun _ s' _ ⟨r', _, _, _, hr', _, _, _, _, _, hf', hm'⟩ => by
          have hmul := Nat.mul_le_mul_right (fcrStepMem logQ) hr'
          have hlt1 : s'.mem.length ≤ s0.mem.length + (50 + a * fcrStepMem logQ) := by
            have := hf'.2.2; omega
          have hmemBudLe : 50 + a * fcrStepMem logQ + 140 ≤ memBud := hB
          exact ⟨hf'.1.1.hLen, by omega⟩)
        (fun s p ⟨r, cnt, c1, c2, h1, h2, h3, h4, h5, hf1, hm⟩ =>
          ⟨r, cnt, c1, c2, h1, h2, h3, h4, h5, frameInv_with_pc p hf1, hm⟩)
        (fun _ _ => rfl)
        (fun s p ⟨r, cnt, c1, c2, h1, h2, h3, h4, h5, h6, hf1, hm⟩ =>
          ⟨r, cnt, c1, c2, h1, h2, h3, h4, h5, h6, frameInv_with_pc p hf1, hm⟩)
        (fun s p ⟨cnt, r, c1, c2, h1, h2, h3, h4, h5, hf1, hm⟩ =>
          ⟨cnt, r, c1, c2, h1, h2, h3, h4, h5, frameInv_with_pc p hf1, hm⟩)
        (fun s ⟨r, _, _, _, _, hlt, _, _, _, hf1, _⟩ => by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; exact Nat.sub_pos_of_lt hlt)
    let MidStoreCnt : MiniState → Prop := fun s =>
      ∃ cnt r c1 c2, cnt ≤ 31 ∧
        s.mem.getD cmnPtr 0 = cnt ∧
        (poly1 = poly2 → cnt = 0) ∧
        (cnt = 31 → 31 ≤ (cmnPref a).length) ∧
        (cnt < 31 → cnt = (cmnPref a).length) ∧
        (∀ j, j < cnt → s.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref a).getD j 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 10 s0
          (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2) vs cs
          (50 + a * fcrStepMem logQ + 56 + 16) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    have hStoreCnt : MiniStateOk lib
        (seqMini ((MiniExpr.var 6 : MiniExpr 10).compile 0)
          (seqMini ((MiniExpr.var 5 : MiniExpr 10).compile 1) [⟨.store, 0⟩]))
        cfg dataBits witBits PostLoop MidStoreCnt 9 :=
      miniStateOk_store (addrE := .var 6) (valE := .var 5) (envOf := readEnv fp 10)
        (fun s ⟨cnt, r, c1, c2, hcnt, hp2, h31, hlt31, hmem, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hltCmn : cmnPtr < s.mem.length :=
            (hf1.1.1.hMutBound cmnPtr (Or.inl (Or.inr ⟨le_rfl, by omega⟩))).2
          have hm6 : (MiniExpr.var 6 : MiniExpr 10).memCost = 8 := rfl
          have hm5 : (MiniExpr.var 5 : MiniExpr 10).memCost = 8 := rfl
          have hev6 : (MiniExpr.var 6 : MiniExpr 10).eval cfg witBits s.mem
              (fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2) = cmnPtr := rfl
          have hmul := Nat.mul_le_mul_right (fcrStepMem logQ) (Nat.le_add_right a 1)
          have hMin : cfg.M < fp := by
            have := hf1.1.2.1; unfold MiniCfg.minAddr at this; omega
          have hfpCm : fp + 10 ≤ cmnPtr := by
            have := hf0.1.2.2.1; have := hf0.2.2; omega
          refine ⟨hf1, trivial, trivial, ?_, ?_, ?_, ?_, hltCmn⟩
          · have := hf1.2.2; rw [hmemBudEq] at hm; rw [hm6, hm5]; omega
          · rw [hev6]; exact Or.inr ⟨le_rfl, by omega⟩
          · rw [hev6]; omega
          · rw [hev6]; omega)
        (fun s s' ⟨cnt, r, c1, c2, hcnt, hp2, h31, hlt31, hmem, hf1, hm⟩
            hf' hml' hpres hset => by
          let envS := fcrEnv irredQ logQ a poly1 poly2 cnt cmnPtr r c1 c2
          have henv : readEnv fp 10 s = envS := miniFrameOk_readEnv_eq hf1.1
          rw [henv] at hf' hpres hset
          have hevA : (MiniExpr.var 6 : MiniExpr 10).eval cfg witBits s.mem envS = cmnPtr := rfl
          have hevV : (MiniExpr.var 5 : MiniExpr 10).eval cfg witBits s.mem envS = cnt := rfl
          rw [hevA] at hpres hset
          rw [hevV] at hset
          have hs'0 : s'.mem.getD cmnPtr 0 = cnt := by
            rw [List.getD_eq_getElem?_getD, hset]; rfl
          have hs'j : ∀ j, j < cnt →
              s'.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref a).getD j 0 := fun j hj => by
            have hltS : cmnPtr + 1 + j < s.mem.length :=
              (hf1.1.1.hMutBound (cmnPtr + 1 + j) (Or.inl (Or.inr ⟨by omega, by omega⟩))).2
            have hneM : cmnPtr + 1 + j ≠ cfg.M := by
              have := hf1.1.2.1; unfold MiniCfg.minAddr at this; omega
            have hsmj := hpres (cmnPtr + 1 + j) hltS (by omega) hneM
            rw [List.getD_eq_getElem?_getD, hsmj, ← List.getD_eq_getElem?_getD, hmem j hj]
          have hm6 : (MiniExpr.var 6 : MiniExpr 10).memCost = 8 := rfl
          have hm5 : (MiniExpr.var 5 : MiniExpr 10).memCost = 8 := rfl
          exact ⟨cnt, r, c1, c2, hcnt, hs'0, hp2, h31, hlt31, hs'j,
            ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hm6, hm5] at hml'; omega⟩, hm⟩)
    have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 6).compile 0) freeFrameProg)
        cfg dataBits witBits MidStoreCnt PostAll 6 :=
      miniStateOk_returnExpr_shrink_pres (OrigMut := Mut) (Mut := Mut') (e := .var 6)
        (envOf := readEnv fp 10) (PostMem := PostMem)
        (args := [irredQ, logQ, a, poly1, poly2])
        (fun x hx => Or.inl hx) hBound
        (fun s ⟨cnt, r, c1, c2, hcnt, hs0, hp2, h31, hlt31, hmem, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmul := Nat.mul_le_mul_right (fcrStepMem logQ) (Nat.le_add_right a 1)
          have hm6 : (MiniExpr.var 6 : MiniExpr 10).memCost = 8 := rfl
          refine ⟨?_, trivial, ?_⟩
          · change FrameInv cfg Mut' dataBits witBits fp 10 s0 _ vs cs
              (32 + 56 + (a + 1) * fcrStepMem logQ + 128) s
            exact ⟨hf1.1, hf1.2.1, by have := hf1.2.2; omega⟩
          · have := hf1.2.2; rw [hmemBudEq] at hm; rw [hm6]; omega)
        (fun s s' ⟨cnt, r, c1, c2, hcnt, hs0, hp2, h31, hlt31, hmem, hf1, hm⟩
            _ hfrSelf _ => by
          have hm_eq := cmnNatPref_eq_findCommonRows irredQ logQ a poly1 poly2
          have hs'0 : s'.mem.getD cmnPtr 0 = cnt := by
            have hltS : cmnPtr < s.mem.length :=
              (hf1.1.1.hMutBound cmnPtr (Or.inl (Or.inr ⟨le_rfl, by omega⟩))).2
            have hneM : cmnPtr ≠ cfg.M := by
              have := hf1.1.2.1; unfold MiniCfg.minAddr at this
              have := hf0.1.2.2.1; have := hf0.2.2; omega
            have hget := hfrSelf.2 cmnPtr hltS (fun h => h) hneM
            rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD, hs0]
          have hs'j : ∀ j, j < cnt →
              s'.mem.getD (cmnPtr + 1 + j) 0 = (cmnPref a).getD j 0 := fun j hj => by
            have hltS : cmnPtr + 1 + j < s.mem.length :=
              (hf1.1.1.hMutBound (cmnPtr + 1 + j) (Or.inl (Or.inr ⟨by omega, by omega⟩))).2
            have hneM : cmnPtr + 1 + j ≠ cfg.M := by
              have := hf1.1.2.1; unfold MiniCfg.minAddr at this
              have := hf0.1.2.2.1; have := hf0.2.2; omega
            have hget := hfrSelf.2 (cmnPtr + 1 + j) hltS (fun h => h) hneM
            rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD, hmem j hj]
          have hev : (MiniExpr.var 6 : MiniExpr 10).eval cfg witBits s.mem
              (readEnv fp 10 s) = cmnPtr := by
            rw [miniFrameOk_readEnv_eq hf1.1]; rfl
          rw [hev]
          refine ⟨irredQ, logQ, a, poly1, poly2, cmnPtr, rfl, rfl, ?_, ?_⟩
          · intro hgt30
            by_contra hle30
            have hlt31' : cnt < 31 := by omega
            have heq := hlt31 hlt31'
            dsimp only [cmnPref] at heq
            rw [hm_eq, List.length_map] at heq
            rw [hs'0] at hle30
            omega
          · intro hle30
            have hlt31' : cnt < 31 := by
              by_contra hc31
              have h31' : cnt = 31 := by omega
              have hle31 := h31 h31'
              dsimp only [cmnPref] at hle31
              rw [hm_eq, List.length_map] at hle31
              omega
            have heq := hlt31 hlt31'
            dsimp only [cmnPref] at heq
            rw [hm_eq, List.length_map] at heq
            refine ⟨by rw [hs'0, heq], fun j hj => ?_⟩
            have hj' : j < cnt := by omega
            dsimp only [cmnPref] at hs'j
            rw [hs'j j hj', hm_eq, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp [hj])]
            simp)
    have hWhileMono : MiniStateOk lib
        (whileMini (fcrCond.compile 0) (fcrStepBody evalDeg30Off))
        cfg dataBits witBits Inv PostLoop ((a + 1) * (fcrStepTime logQ + 30)) :=
      miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
        (fun s ⟨r, cnt, c1, c2, hr, _, _, _, _, _, hf1, _⟩ => by
          have hvar : Var s = a - r := by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
          rw [hvar, fcrCond_timeCost]
          exact Nat.mul_le_mul (by omega) (by omega))
        hWhile
    refine miniHaltsWith_mono (by dsimp only; omega)
      (miniStateOk_seq hWhileMono (miniStateOk_seq hStoreCnt hRet)
        he' hc' hrel' hlen' hpc' hinv0 hcont')
  exact miniHaltsWith_mono (by dsimp only; rw [hbodyTimeEq]; omega)
    (miniStateOk_seq hAlloc hAfter hext hc hrel hlenC hpc
      ⟨hf0, by have := hf0.2.1.1; omega⟩ hcont)

end FindCommonRows

/-! ### Subroutine 2: `findCommonRowsPattern` -/

section FindCommonRowsPattern

def cmnPatPref (irredQ logQ poly1 poly2 : ℕ) (yQ : ℕ → Bool) (r : ℕ) : ℕ × ℕ :=
  if poly1 = poly2 then (0, 0)
  else (List.range r).foldl (fun st j =>
    if evalDeg30Addr irredQ logQ poly1 j = evalDeg30Addr irredQ logQ poly2 j then
      (st.1 + 1, if st.1 < 31 ∧ yQ j then st.2 + 2 ^ st.1 else st.2)
    else st) (0, 0)

theorem cmnPatPref_succ (irredQ logQ poly1 poly2 : ℕ) (yQ : ℕ → Bool) (r : ℕ)
    (hne : poly1 ≠ poly2) :
    cmnPatPref irredQ logQ poly1 poly2 yQ (r + 1) =
      let st := cmnPatPref irredQ logQ poly1 poly2 yQ r
      if evalDeg30Addr irredQ logQ poly1 r = evalDeg30Addr irredQ logQ poly2 r then
        (st.1 + 1, if st.1 < 31 ∧ yQ r then st.2 + 2 ^ st.1 else st.2)
      else st := by
  simp only [cmnPatPref, hne, ↓reduceIte, List.range_succ, List.foldl_concat]

theorem cmnPatPref_congr {irredQ logQ poly1 poly2 r : ℕ} {y1 y2 : ℕ → Bool}
    (h : ∀ j, j < r → y1 j = y2 j) :
    cmnPatPref irredQ logQ poly1 poly2 y1 r = cmnPatPref irredQ logQ poly1 poly2 y2 r := by
  by_cases hne : poly1 = poly2
  · simp [cmnPatPref, hne]
  · induction r with
    | zero => simp [cmnPatPref, hne]
    | succ r ih =>
      rw [cmnPatPref_succ _ _ _ _ _ _ hne, cmnPatPref_succ _ _ _ _ _ _ hne]
      rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h r (Nat.lt_succ_self r)]

theorem cmnPatPref_fst_eq (irredQ logQ poly1 poly2 : ℕ) (yQ : ℕ → Bool) (r : ℕ) :
    (cmnPatPref irredQ logQ poly1 poly2 yQ r).1 =
      (cmnNatPref irredQ logQ poly1 poly2 r).length := by
  by_cases hne : poly1 = poly2
  · simp [cmnPatPref, cmnNatPref, hne]
  · induction r with
    | zero => simp [cmnPatPref, cmnNatPref, hne]
    | succ r ih =>
      rw [cmnPatPref_succ _ _ _ _ _ _ hne, cmnNatPref_succ _ _ _ _ _ hne]
      by_cases heq : evalDeg30Addr irredQ logQ poly1 r = evalDeg30Addr irredQ logQ poly2 r
      · simp [heq, ih]
      · simp [heq, ih]

theorem cmnPatPref_lt (irredQ logQ poly1 poly2 : ℕ) (yQ : ℕ → Bool) (r : ℕ) :
    (cmnPatPref irredQ logQ poly1 poly2 yQ r).2 <
      2 ^ min (cmnPatPref irredQ logQ poly1 poly2 yQ r).1 31 := by
  by_cases hne : poly1 = poly2
  · simp [cmnPatPref, hne]
  · induction r with
    | zero => simp [cmnPatPref, hne]
    | succ r ih =>
      rw [cmnPatPref_succ _ _ _ _ _ _ hne]
      dsimp only
      split_ifs with heq hlt
      · have hmin : min (cmnPatPref irredQ logQ poly1 poly2 yQ r).1 31 =
            (cmnPatPref irredQ logQ poly1 poly2 yQ r).1 := Nat.min_eq_left (by omega)
        rw [hmin] at ih
        have hlt1 : (cmnPatPref irredQ logQ poly1 poly2 yQ r).2 +
            2 ^ (cmnPatPref irredQ logQ poly1 poly2 yQ r).1 <
            2 ^ ((cmnPatPref irredQ logQ poly1 poly2 yQ r).1 + 1) := by
          rw [Nat.pow_succ]; omega
        exact lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (by omega))
      · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
      · exact ih

private theorem zipIdx_foldl_eq_from {α : Type} (f : ℕ → α → ℕ → ℕ) (xs : List α)
    (init off : ℕ) :
    (xs.zipIdx off).foldl (fun acc p => f acc p.1 p.2) init =
      (xs.zipIdx 0).foldl (fun acc p => f acc p.1 (off + p.2)) init := by
  induction xs generalizing f init off with
  | nil => simp
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.foldl_cons, Nat.add_zero]
    rw [ih f _ (off + 1), ih (fun acc a k => f acc a (off + k)) _ 1]
    congr 1; funext acc p; rw [show off + 1 + p.2 = off + (1 + p.2) by omega]

private theorem zipIdx_foldl_concat_zero {α : Type} (f : ℕ → α → ℕ → ℕ) (xs : List α)
    (x : α) (init : ℕ) :
    ((xs ++ [x]).zipIdx).foldl (fun acc p => f acc p.1 p.2) init =
      f ((xs.zipIdx).foldl (fun acc p => f acc p.1 p.2) init) x xs.length := by
  induction xs generalizing f init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.cons_append, List.zipIdx_cons, List.foldl_cons]
    rw [zipIdx_foldl_eq_from (off := 1), zipIdx_foldl_eq_from (off := 1)]
    simp only [List.length_cons]
    have ih' := ih (fun acc a k => f acc a (1 + k)) (f init hd 0)
    simpa [Nat.add_comm 1 tl.length] using ih'

theorem cmnPatPref_eq_commonRowsPattern {irredQ logQ a poly1 poly2 : ℕ}
    (yQ : ℕ → Bool) (hle : (findCommonRows irredQ logQ a poly1 poly2).length ≤ 30) :
    (cmnPatPref irredQ logQ poly1 poly2 yQ a).2 =
      commonRowsPattern (findCommonRows irredQ logQ a poly1 poly2) (fun r => yQ r.1) := by
  by_cases hne : poly1 = poly2
  · simp [cmnPatPref, commonRowsPattern, findCommonRows, hne]
  · have hm : cmnNatPref irredQ logQ poly1 poly2 a =
        List.map Fin.val (findCommonRows irredQ logQ a poly1 poly2) :=
      cmnNatPref_eq_findCommonRows irredQ logQ a poly1 poly2
    have hpat : ∀ r, (cmnNatPref irredQ logQ poly1 poly2 r).length ≤ 30 →
        (cmnPatPref irredQ logQ poly1 poly2 yQ r).2 =
          ((cmnNatPref irredQ logQ poly1 poly2 r).zipIdx).foldl
            (fun acc p => if yQ p.1 then acc + 2 ^ p.2 else acc) 0 := by
      intro r hr
      induction r with
      | zero => simp [cmnPatPref, cmnNatPref, hne]
      | succ r ih =>
        rw [cmnPatPref_succ _ _ _ _ _ _ hne, cmnNatPref_succ _ _ _ _ _ hne]
        have hr0 : (cmnNatPref irredQ logQ poly1 poly2 r).length ≤
            (cmnNatPref irredQ logQ poly1 poly2 (r + 1)).length :=
          (cmnNatPref_mono (irredQ := irredQ) (logQ := logQ) (poly1 := poly1)
            (poly2 := poly2) (Nat.le_succ r)).1
        rw [cmnNatPref_succ _ _ _ _ _ hne] at hr
        by_cases heq : evalDeg30Addr irredQ logQ poly1 r = evalDeg30Addr irredQ logQ poly2 r
        · simp only [heq, ↓reduceIte, List.length_append, List.length_singleton] at hr ⊢
          have ih' := ih (by omega)
          rw [cmnPatPref_fst_eq, ih']
          rw [zipIdx_foldl_concat_zero (f := fun acc x idx => if yQ x then acc + 2 ^ idx else acc)]
          have hlt31 : (cmnNatPref irredQ logQ poly1 poly2 r).length < 31 := by omega
          simp [hlt31]
        · simp only [heq, ↓reduceIte, List.append_nil] at hr ⊢
          exact ih hr
    have haLen : (cmnNatPref irredQ logQ poly1 poly2 a).length ≤ 30 := by
      rw [hm, List.length_map]; exact hle
    rw [hpat a haLen, hm]
    have hmap : ∀ (l : List (Fin a)) (off : ℕ) (init : ℕ),
        ((l.map Fin.val).zipIdx off).foldl
          (fun acc p => if yQ p.1 then acc + 2 ^ p.2 else acc) init =
        (l.zipIdx off).foldl
          (fun acc (p : Fin a × ℕ) => if yQ p.1.1 then acc + 2 ^ p.2 else acc) init := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        intro off init
        simp only [List.map_cons, List.zipIdx_cons, List.foldl_cons]
        exact ih (off + 1) _
    exact hmap (findCommonRows irredQ logQ a poly1 poly2) 0 0

def fcrpCond : MiniExpr 11 :=
  .bin .mul (.bin .sub (.const 1) (.bin .eq (.var 3) (.var 4))) (.bin .lt (.var 8) (.var 2))

private theorem fcrpCond_memCost : fcrpCond.memCost = 42 := rfl
private theorem fcrpCond_timeCost : fcrpCond.timeCost = 21 := rfl

def fcrpStepBody (evalDeg30Off : ℕ) : List MiniInstr :=
  let c1Call := seqMini (compileArgs 0 ([.var 0, .var 1, .var 3, .var 8] : List (MiniExpr 11)))
    (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 9))
  let c2Call := seqMini (compileArgs 0 ([.var 0, .var 1, .var 4, .var 8] : List (MiniExpr 11)))
    (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 10))
  let condBit : MiniExpr 11 :=
    .bin .mul (.bin .lt (.var 6) (.const 31)) (.load (.bin .add (.var 5) (.var 8)))
  let newPat : MiniExpr 11 := .bin .add (.var 7) (.bin .shl (.const 1) (.var 6))
  let ifBit := seqMini (condBit.compile 0) (ifJzMini [] (seqMini (newPat.compile 0)
    (setLocalProg 0 7)))
  let incIdx := seqMini ((MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 11).compile 0)
    (setLocalProg 0 6)
  let onMatch := seqMini ifBit incIdx
  let ifMatch := seqMini ((MiniExpr.bin .eq (.var 9) (.var 10) : MiniExpr 11).compile 0)
    (ifJzMini [] onMatch)
  let incR := seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 11).compile 0)
    (setLocalProg 0 8)
  seqMini c1Call (seqMini c2Call (seqMini ifMatch incR))

def findCommonRowsPatternCode (evalDeg30Off : ℕ) : List MiniInstr :=
  let loop := whileMini (fcrpCond.compile 0) (fcrpStepBody evalDeg30Off)
  let retPat := seqMini ((MiniExpr.var 7 : MiniExpr 11).compile 0) freeFrameProg
  seqMini (allocFrameProg 6 11) (seqMini loop retPat)

def fcrpStepMem (logQ : ℕ) : ℕ :=
  42 + 2 * (32 + (7 + 4 + 14 * 4 + evalDeg30Mem logQ) + 12) + 140

def fcrpBodyMem (a logQ : ℕ) : ℕ :=
  42 + (a + 1) * fcrpStepMem logQ + 80

def fcrpMem (a logQ : ℕ) : ℕ :=
  11 + 4 + 14 * 6 + fcrpBodyMem a logQ

def fcrpStepTime (logQ : ℕ) : ℕ :=
  2 * (16 + (2 + 6 * 4 + evalDeg30Time logQ) + 7) + 100

def fcrpBodyTime (a logQ : ℕ) : ℕ :=
  (a + 1) * (fcrpStepTime logQ + 23) + 20

def fcrpTime (a logQ : ℕ) : ℕ :=
  2 + 6 * 6 + fcrpBodyTime a logQ

def fcrpEnv (irredQ logQ a poly1 poly2 yPtr idx pat r c1 c2 : ℕ) : Fin 11 → ℕ
  | ⟨0, _⟩ => irredQ
  | ⟨1, _⟩ => logQ
  | ⟨2, _⟩ => a
  | ⟨3, _⟩ => poly1
  | ⟨4, _⟩ => poly2
  | ⟨5, _⟩ => yPtr
  | ⟨6, _⟩ => idx
  | ⟨7, _⟩ => pat
  | ⟨8, _⟩ => r
  | ⟨9, _⟩ => c1
  | ⟨10, _⟩ => c2

private theorem fcrpEnv_upd6 (irredQ logQ a poly1 poly2 yPtr idx pat r c1 c2 v : ℕ) :
    Function.update (fcrpEnv irredQ logQ a poly1 poly2 yPtr idx pat r c1 c2) (6 : Fin 11) v =
      fcrpEnv irredQ logQ a poly1 poly2 yPtr v pat r c1 c2 := by
  funext j; fin_cases j <;> rfl

private theorem fcrpEnv_upd7 (irredQ logQ a poly1 poly2 yPtr idx pat r c1 c2 v : ℕ) :
    Function.update (fcrpEnv irredQ logQ a poly1 poly2 yPtr idx pat r c1 c2) (7 : Fin 11) v =
      fcrpEnv irredQ logQ a poly1 poly2 yPtr idx v r c1 c2 := by
  funext j; fin_cases j <;> rfl

private theorem fcrpEnv_upd8 (irredQ logQ a poly1 poly2 yPtr idx pat r c1 c2 v : ℕ) :
    Function.update (fcrpEnv irredQ logQ a poly1 poly2 yPtr idx pat r c1 c2) (8 : Fin 11) v =
      fcrpEnv irredQ logQ a poly1 poly2 yPtr idx pat v c1 c2 := by
  funext j; fin_cases j <;> rfl

private theorem fcrpEnv_upd9 (irredQ logQ a poly1 poly2 yPtr idx pat r c1 c2 v : ℕ) :
    Function.update (fcrpEnv irredQ logQ a poly1 poly2 yPtr idx pat r c1 c2) (9 : Fin 11) v =
      fcrpEnv irredQ logQ a poly1 poly2 yPtr idx pat r v c2 := by
  funext j; fin_cases j <;> rfl

private theorem fcrpEnv_upd10 (irredQ logQ a poly1 poly2 yPtr idx pat r c1 c2 v : ℕ) :
    Function.update (fcrpEnv irredQ logQ a poly1 poly2 yPtr idx pat r c1 c2) (10 : Fin 11) v =
      fcrpEnv irredQ logQ a poly1 poly2 yPtr idx pat r c1 v := by
  funext j; fin_cases j <;> rfl

private theorem fcrp_step_body_ok {lib : List MiniInstr} {evalGFPolyOff evalDeg30Off : ℕ}
    {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {irredQ logQ a poly1 poly2 yPtr r0 memBud : ℕ}
    (hDeg30 : MiniSubSpec (evalDeg30AddrCode evalGFPolyOff) lib evalDeg30Off cfg dataBits witBits
      (fun _ args => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        2 ^ lQ ≤ iQ ∧ iQ < 2 ^ (lQ + 1) ∧ r < 2 ^ lQ ∧ 2 * lQ + 1 < cfg.W ∧ p < 2 ^ cfg.W)
      (fun _ args _ res => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        res = [evalDeg30Addr iQ lQ p r])
      (fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
      (fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0)))
    (hiqLo : 2 ^ logQ ≤ irredQ) (hiqHi : irredQ < 2 ^ (logQ + 1))
    (haQ : a ≤ 2 ^ logQ) (h2W : 2 * logQ + 1 < cfg.W) (h31W : 31 < cfg.W)
    (hp1W : poly1 < 2 ^ cfg.W) (hp2W : poly2 < 2 ^ cfg.W) (hne : poly1 ≠ poly2)
    (hyOk : ∀ j, j < a → yPtr + j < s0.mem.length ∧ yPtr + j ≠ cfg.M ∧
      s0.mem.getD (yPtr + j) 0 < 2 ∧ s0.mem.getD (yPtr + j) 0 =
        if s0.mem.getD (yPtr + j) 0 = 1 then 1 else 0)
    (hyNot : ∀ j, j < a → ¬ (fp ≤ yPtr + j ∧ yPtr + j < fp + 11))
    (hB : 42 + (a + 1) * fcrpStepMem logQ + 80 ≤ memBud) :
    let yQ : ℕ → Bool := fun j => decide (s0.mem.getD (yPtr + j) 0 = 1)
    let pref := cmnPatPref irredQ logQ poly1 poly2 yQ
    let Inv : MiniState → Prop := fun s =>
      ∃ r c1 c2, r ≤ a ∧
        FrameInv cfg Mut dataBits witBits fp 11 s0
          (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r).1 (pref r).2 r c1 c2) vs cs
          (42 + r * fcrpStepMem logQ) s ∧
        (∀ j, j < a → s.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0) ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    let BodyPreAt : ℕ → MiniState → Prop := fun r s =>
      ∃ c1 c2, r < a ∧
        FrameInv cfg Mut dataBits witBits fp 11 s0
          (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r).1 (pref r).2 r c1 c2) vs cs
          (42 + r * fcrpStepMem logQ + 42) s ∧
        (∀ j, j < a → s.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0) ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    let Var : MiniState → ℕ := fun s => a - readEnv fp 11 s 8
    MiniStateOk lib (fcrpStepBody evalDeg30Off) cfg dataBits witBits
      (BodyPreAt r0) (fun s' => Inv s' ∧ Var s' < a - r0) (fcrpStepTime logQ) := by
  intro yQ pref Inv BodyPreAt Var
  let arg1Es : List (MiniExpr 11) := [.var 0, .var 1, .var 3, .var 8]
  let arg2Es : List (MiniExpr 11) := [.var 0, .var 1, .var 4, .var 8]
  have hArgs1Mem : argsMemCost arg1Es = 32 := rfl
  have hArgs2Mem : argsMemCost arg2Es = 32 := rfl
  have hArgs1Tm : argsTimeCost arg1Es = 16 := rfl
  have hArgs2Tm : argsTimeCost arg2Es = 16 := rfl
  let maxExtra := 7 + 4 + 14 * 4 + evalDeg30Mem logQ
  let maxTime := 2 + 6 * 4 + evalDeg30Time logQ
  let Mid1 : MiniState → Prop := fun s =>
    ∃ c2, r0 < a ∧
      FrameInv cfg Mut dataBits witBits fp 11 s0
        (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r0).1 (pref r0).2 r0
          (evalDeg30Addr irredQ logQ poly1 r0) c2) vs cs
        (42 + r0 * fcrpStepMem logQ + 42 + (32 + maxExtra + 12)) s ∧
      (∀ j, j < a → s.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0) ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let Mid2 : MiniState → Prop := fun s =>
    r0 < a ∧
      FrameInv cfg Mut dataBits witBits fp 11 s0
        (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r0).1 (pref r0).2 r0
          (evalDeg30Addr irredQ logQ poly1 r0) (evalDeg30Addr irredQ logQ poly2 r0)) vs cs
        (42 + r0 * fcrpStepMem logQ + 42 + 2 * (32 + maxExtra + 12)) s ∧
      (∀ j, j < a → s.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0) ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let Mid3 : MiniState → Prop := fun s =>
    r0 < a ∧
      FrameInv cfg Mut dataBits witBits fp 11 s0
        (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref (r0 + 1)).1 (pref (r0 + 1)).2 r0
          (evalDeg30Addr irredQ logQ poly1 r0) (evalDeg30Addr irredQ logQ poly2 r0)) vs cs
        (42 + r0 * fcrpStepMem logQ + 42 + 2 * (32 + maxExtra + 12) + 106) s ∧
      (∀ j, j < a → s.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0) ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  have hc1 : MiniStateOk lib
      (seqMini (compileArgs 0 arg1Es) (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 9)))
      cfg dataBits witBits (BodyPreAt r0) Mid1 (16 + maxTime + 7) :=
    miniStateOk_callSet (Mut := Mut) (i := 9) (argEs := arg1Es)
      (envOf := readEnv fp 11) (maxExtra := maxExtra) (maxTime := maxTime)
      hDeg30
      (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
      (fun s ⟨c1, c2, hlt, hf1, hyS, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have harg' : evalArgs cfg witBits s.mem
            (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r0).1 (pref r0).2 r0 c1 c2) arg1Es =
            [irredQ, logQ, poly1, r0] := rfl
        have hrQ : r0 < 2 ^ logQ := lt_of_lt_of_le hlt haQ
        have hmm : s.mem.length + argsMemCost arg1Es + (7 + 4 + 14 * 4 + evalDeg30Mem logQ) + 20 ≤
            cfg.maxMem := by
          have hM1 : s.mem.length + (32 + maxExtra + 20) ≤
              s0.mem.length + (42 + (r0 + 1) * fcrpStepMem logQ) := by
            rw [Nat.add_mul, Nat.one_mul]
            have : 42 + (32 + maxExtra + 20) ≤ fcrpStepMem logQ := by
              dsimp only [fcrpStepMem, maxExtra]; omega
            have := hf1.2.2; omega
          have hM2 : (r0 + 1) * fcrpStepMem logQ ≤ (a + 1) * fcrpStepMem logQ :=
            Nat.mul_le_mul_right _ (by omega)
          have := hf1.2.2; rw [hArgs1Mem]; omega
        refine ⟨hf1, ⟨trivial, trivial, trivial, trivial, trivial⟩,
          ⟨irredQ, logQ, poly1, r0, harg', hiqLo, hiqHi, hrQ, h2W, hp1W⟩,
          le_rfl, le_rfl, by simpa [harg'] using hmm⟩)
      (fun s s' rv ⟨c1, c2, hlt, hf1, hyS, hm⟩ hf' hfr' hp' => by
        rw [miniFrameOk_readEnv_eq hf1.1, fcrpEnv_upd9] at hf'
        have hrveq : rv = evalDeg30Addr irredQ logQ poly1 r0 := by
          rcases hp' with ⟨iQ, lQ, p, rr, haeq, hres⟩
          rw [miniFrameOk_readEnv_eq hf1.1] at haeq
          dsimp only [arg1Es, evalArgs, MiniExpr.eval, fcrpEnv] at haeq
          simp only [List.map, List.cons.injEq, and_true] at haeq
          rcases haeq with ⟨rfl, rfl, rfl, rfl⟩
          exact list1_eq_inj hres
        rw [hrveq] at hf'
        have hyS' : ∀ j, j < a → s'.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0 := by
          intro j hj
          rw [← hyS j hj]
          have hlt0 := (hyOk j hj).1
          have hltS : yPtr + j < s.mem.length := lt_of_lt_of_le hlt0 hf1.2.1.1
          have hneM := (hyOk j hj).2.1
          have hget := hfr'.2 (yPtr + j) hltS (hyNot j hj) hneM
          simp [List.getD, hget]
        refine ⟨c2, hlt,
          ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hArgs1Mem] at this; omega⟩, hyS', hm⟩)
  have hc2 : MiniStateOk lib
      (seqMini (compileArgs 0 arg2Es) (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 10)))
      cfg dataBits witBits Mid1 Mid2 (16 + maxTime + 7) :=
    miniStateOk_callSet (Mut := Mut) (i := 10) (argEs := arg2Es)
      (envOf := readEnv fp 11) (maxExtra := maxExtra) (maxTime := maxTime)
      hDeg30
      (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
      (fun s ⟨c2, hlt, hf1, hyS, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have harg : evalArgs cfg witBits s.mem
            (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r0).1 (pref r0).2 r0
              (evalDeg30Addr irredQ logQ poly1 r0) c2) arg2Es =
            [irredQ, logQ, poly2, r0] := rfl
        have hrQ : r0 < 2 ^ logQ := lt_of_lt_of_le hlt haQ
        have hmm : s.mem.length + argsMemCost arg2Es + (7 + 4 + 14 * 4 + evalDeg30Mem logQ) + 20 ≤
            cfg.maxMem := by
          have hM1 : s.mem.length + (32 + maxExtra + 20) ≤
              s0.mem.length + (42 + (r0 + 1) * fcrpStepMem logQ) := by
            rw [Nat.add_mul, Nat.one_mul]
            have : 42 + (32 + maxExtra + 12) + (32 + maxExtra + 20) ≤ fcrpStepMem logQ := by
              dsimp only [fcrpStepMem, maxExtra]; omega
            have := hf1.2.2; omega
          have hM2 : (r0 + 1) * fcrpStepMem logQ ≤ (a + 1) * fcrpStepMem logQ :=
            Nat.mul_le_mul_right _ (by omega)
          have := hf1.2.2; rw [hArgs2Mem]; omega
        refine ⟨hf1, ⟨trivial, trivial, trivial, trivial, trivial⟩,
          ⟨irredQ, logQ, poly2, r0, harg, hiqLo, hiqHi, hrQ, h2W, hp2W⟩,
          le_rfl, le_rfl, by simpa [harg] using hmm⟩)
      (fun s s' rv ⟨c2, hlt, hf1, hyS, hm⟩ hf' hfr' hp' => by
        rw [miniFrameOk_readEnv_eq hf1.1, fcrpEnv_upd10] at hf'
        have hrveq : rv = evalDeg30Addr irredQ logQ poly2 r0 := by
          rcases hp' with ⟨iQ, lQ, p, rr, haeq, hres⟩
          rw [miniFrameOk_readEnv_eq hf1.1] at haeq
          dsimp only [arg2Es, evalArgs, MiniExpr.eval, fcrpEnv] at haeq
          simp only [List.map, List.cons.injEq, and_true] at haeq
          rcases haeq with ⟨rfl, rfl, rfl, rfl⟩
          exact list1_eq_inj hres
        rw [hrveq] at hf'
        have hyS' : ∀ j, j < a → s'.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0 := by
          intro j hj
          rw [← hyS j hj]
          have hlt0 := (hyOk j hj).1
          have hltS : yPtr + j < s.mem.length := lt_of_lt_of_le hlt0 hf1.2.1.1
          have hneM := (hyOk j hj).2.1
          have hget := hfr'.2 (yPtr + j) hltS (hyNot j hj) hneM
          simp [List.getD, hget]
        refine ⟨hlt,
          ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hArgs2Mem] at this; omega⟩, hyS', hm⟩)
  let eqE : MiniExpr 11 := .bin .eq (.var 9) (.var 10)
  let condBit : MiniExpr 11 :=
    .bin .mul (.bin .lt (.var 6) (.const 31)) (.load (.bin .add (.var 5) (.var 8)))
  let newPat : MiniExpr 11 := .bin .add (.var 7) (.bin .shl (.const 1) (.var 6))
  let ifBit := seqMini (condBit.compile 0) (ifJzMini [] (seqMini (newPat.compile 0)
    (setLocalProg 0 7)))
  let incIdxE : MiniExpr 11 := .bin .add (.var 6) (.const 1)
  let onMatch := seqMini ifBit (seqMini (incIdxE.compile 0) (setLocalProg 0 6))
  let ifMatch := seqMini (eqE.compile 0) (ifJzMini [] onMatch)
  have hMatchElse : MiniStateOk lib onMatch cfg dataBits witBits
      (fun s => ∃ sm, Mid2 sm ∧ eqE.eval cfg witBits sm.mem (readEnv fp 11 sm) ≠ 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp 11 (readEnv fp 11 sm) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) sm s ∧ s.mem.length ≤ sm.mem.length + eqE.memCost)
      Mid3 60 := by
    let PElse : MiniState → Prop := fun s =>
      r0 < a ∧
      evalDeg30Addr irredQ logQ poly1 r0 = evalDeg30Addr irredQ logQ poly2 r0 ∧
      FrameInv cfg Mut dataBits witBits fp 11 s0
        (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r0).1 (pref r0).2 r0
          (evalDeg30Addr irredQ logQ poly1 r0) (evalDeg30Addr irredQ logQ poly2 r0)) vs cs
        (42 + r0 * fcrpStepMem logQ + 42 + 2 * (32 + maxExtra + 12) + 18) s ∧
      (∀ j, j < a → s.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0) ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    let MidBit : MiniState → Prop := fun s =>
      r0 < a ∧
      evalDeg30Addr irredQ logQ poly1 r0 = evalDeg30Addr irredQ logQ poly2 r0 ∧
      FrameInv cfg Mut dataBits witBits fp 11 s0
        (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r0).1 (pref (r0 + 1)).2 r0
          (evalDeg30Addr irredQ logQ poly1 r0) (evalDeg30Addr irredQ logQ poly2 r0)) vs cs
        (42 + r0 * fcrpStepMem logQ + 42 + 2 * (32 + maxExtra + 12) + 18 + 66) s ∧
      (∀ j, j < a → s.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0) ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hBitElse : MiniStateOk lib (seqMini (newPat.compile 0) (setLocalProg 0 7))
        cfg dataBits witBits
        (fun s => ∃ sm, PElse sm ∧ condBit.eval cfg witBits sm.mem (readEnv fp 11 sm) ≠ 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 11 (readEnv fp 11 sm) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) sm s ∧
          s.mem.length ≤ sm.mem.length + condBit.memCost)
        MidBit 16 :=
      miniStateOk_setVar (i := 7) (e := newPat) (envOf := readEnv fp 11)
        (Δ := 42 + r0 * fcrpStepMem logQ + 42 + 2 * (32 + maxExtra + 12) + 18 + 34)
        (fun s ⟨sm, ⟨hlt, heq, hf1, hyS, hm⟩, hcb, hfs, hfr, hml⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hcb hfs
          have hyEq : sm.mem.getD (yPtr + r0) 0 = s0.mem.getD (yPtr + r0) 0 := hyS r0 hlt
          have hcond : (pref r0).1 < 31 ∧ yQ r0 = true := by
            dsimp only [condBit, MiniExpr.eval, miniBinEval, fcrpEnv, yQ] at hcb
            rw [hyEq] at hcb
            have hy01 : s0.mem.getD (yPtr + r0) 0 = 0 ∨ s0.mem.getD (yPtr + r0) 0 = 1 := by
              have := (hyOk r0 hlt).2.2.1; omega
            by_cases hlt31 : (pref r0).1 < 31
            · rcases hy01 with hy0 | hy1
              · rw [hy0] at hcb; simp [hlt31] at hcb
              · exact ⟨hlt31, by dsimp only [yQ]; rw [hy1]; decide⟩
            · simp [hlt31] at hcb
          have h1W : 1 < 2 ^ cfg.W :=
            lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
          have hshlLt : 1 <<< (pref r0).1 < 2 ^ cfg.W := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]
            exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hcond.1)
              (Nat.pow_le_pow_right (by decide) (le_of_lt h31W))
          have hpatLt := cmnPatPref_lt irredQ logQ poly1 poly2 yQ r0
          have hmin : min (pref r0).1 31 = (pref r0).1 := Nat.min_eq_left (by omega)
          have hsumLt : (pref r0).2 + (1 <<< (pref r0).1) < 2 ^ cfg.W := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]
            have h1 : (pref r0).2 + 2 ^ (pref r0).1 < 2 ^ ((pref r0).1 + 1) := by
              dsimp only [pref] at hmin ⊢
              rw [hmin] at hpatLt; rw [Nat.pow_succ, Nat.mul_two]; omega
            exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
          have hsE : newPat.safe cfg witBits s.mem
              (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r0).1 (pref r0).2 r0
                (evalDeg30Addr irredQ logQ poly1 r0) (evalDeg30Addr irredQ logQ poly2 r0)) :=
            ⟨Or.inl rfl, trivial, ⟨by simp [isMiniBinOp], h1W, trivial, Or.inr hshlLt⟩, hsumLt⟩
          have hcb34 : condBit.memCost = 34 := rfl
          have hnp22 : newPat.memCost = 22 := rfl
          rw [hcb34] at hml
          have hM1 : s.mem.length + 32 ≤ s0.mem.length + (42 + (r0 + 1) * fcrpStepMem logQ) := by
            rw [Nat.add_mul, Nat.one_mul]
            have : 42 + 2 * (32 + maxExtra + 12) + 18 + 34 + 32 ≤ fcrpStepMem logQ := by
              dsimp only [fcrpStepMem, maxExtra]; omega
            have := hf1.2.2; omega
          have hM2 : (r0 + 1) * fcrpStepMem logQ ≤ (a + 1) * fcrpStepMem logQ :=
            Nat.mul_le_mul_right _ (by omega)
          rw [miniFrameOk_readEnv_eq hfs, hnp22]
          exact ⟨⟨hfs, memFrame_false_to_frameMut hf1.2.1 hfr, by have := hf1.2.2; omega⟩,
            hsE, by omega⟩)
        (fun s s' ⟨sm, ⟨hlt, heq, hf1, hyS, hm⟩, hcb, hfs, hfr, hml⟩ hf' hfr' => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hcb hfs
          rw [miniFrameOk_readEnv_eq hfs, fcrpEnv_upd7] at hf'
          have hyEq : sm.mem.getD (yPtr + r0) 0 = s0.mem.getD (yPtr + r0) 0 := hyS r0 hlt
          have hcond : (pref r0).1 < 31 ∧ yQ r0 = true := by
            dsimp only [condBit, MiniExpr.eval, miniBinEval, fcrpEnv, yQ] at hcb
            rw [hyEq] at hcb
            have hy01 : s0.mem.getD (yPtr + r0) 0 = 0 ∨ s0.mem.getD (yPtr + r0) 0 = 1 := by
              have := (hyOk r0 hlt).2.2.1; omega
            by_cases hlt31 : (pref r0).1 < 31
            · rcases hy01 with hy0 | hy1
              · rw [hy0] at hcb; simp [hlt31] at hcb
              · exact ⟨hlt31, by dsimp only [yQ]; rw [hy1]; decide⟩
            · simp [hlt31] at hcb
          have hev : newPat.eval cfg witBits s.mem
              (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r0).1 (pref r0).2 r0
                (evalDeg30Addr irredQ logQ poly1 r0)
                (evalDeg30Addr irredQ logQ poly2 r0)) =
              (pref (r0 + 1)).2 := by
            dsimp only [newPat, MiniExpr.eval, miniBinEval, fcrpEnv, pref] at hcond ⊢
            rw [cmnPatPref_succ _ _ _ _ _ _ hne]
            simp [heq, hcond.1, hcond.2, Nat.shiftLeft_eq]
          rw [hev] at hf'
          have hcb34 : condBit.memCost = 34 := rfl
          have hnp22 : newPat.memCost = 22 := rfl
          have hyS' : ∀ j, j < a → s'.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0 := by
            intro j hj
            have hlt0 := (hyOk j hj).1
            have hltSm : yPtr + j < sm.mem.length := lt_of_lt_of_le hlt0 hf1.2.1.1
            have hltS : yPtr + j < s.mem.length := lt_of_lt_of_le hltSm hfr.1
            have hneM := (hyOk j hj).2.1
            have hg1 := hfr.2 (yPtr + j) hltSm (fun h => h) hneM
            have hg2 := hfr'.2 (yPtr + j) hltS (hyNot j hj) hneM
            rw [List.getD_eq_getElem?_getD, hg2, hg1, ← List.getD_eq_getElem?_getD, hyS j hj]
          exact ⟨hlt, heq, ⟨hf'.1, hf'.2.1, by
            have := hf'.2.2; rw [hnp22] at this; omega⟩,
            hyS', hm⟩)
    have hBitThen : MiniStateOk lib ([] : List MiniInstr) cfg dataBits witBits
        (fun s => ∃ sm, PElse sm ∧ condBit.eval cfg witBits sm.mem (readEnv fp 11 sm) = 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 11 (readEnv fp 11 sm) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) sm s ∧
          s.mem.length ≤ sm.mem.length + condBit.memCost)
        MidBit 0 :=
      miniStateOk_mono (fun s ⟨sm, ⟨hlt, heq, hf1, hyS, hm⟩, hcb, hfs, hfr, hml⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcb hfs
        have hyEq : sm.mem.getD (yPtr + r0) 0 = s0.mem.getD (yPtr + r0) 0 := hyS r0 hlt
        have hnot : ¬ ((pref r0).1 < 31 ∧ yQ r0 = true) := by
          dsimp only [condBit, MiniExpr.eval, miniBinEval, fcrpEnv, yQ] at hcb
          rw [hyEq] at hcb
          intro ⟨hlt31, hy1⟩
          have hyEq1 : s0.mem.getD (yPtr + r0) 0 = 1 := by
            dsimp only [yQ] at hy1; exact of_decide_eq_true hy1
          rw [hyEq1] at hcb; simp [hlt31] at hcb
        have hpatEq : (pref r0).2 = (pref (r0 + 1)).2 := by
          dsimp only [pref]
          rw [cmnPatPref_succ _ _ _ _ _ _ hne]
          simp only [heq, ↓reduceIte]
          rw [if_neg (by intro ⟨h1, h2⟩; exact hnot ⟨h1, h2⟩)]
        have hcb34 : condBit.memCost = 34 := rfl
        have hyS' : ∀ j, j < a → s.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0 := by
          intro j hj
          have hlt0 := (hyOk j hj).1
          have hltSm : yPtr + j < sm.mem.length := lt_of_lt_of_le hlt0 hf1.2.1.1
          have hneM := (hyOk j hj).2.1
          have hg1 := hfr.2 (yPtr + j) hltSm (fun h => h) hneM
          rw [List.getD_eq_getElem?_getD, hg1, ← List.getD_eq_getElem?_getD, hyS j hj]
        dsimp only [MidBit]
        rw [← hpatEq]
        exact ⟨hlt, heq, ⟨hfs, memFrame_false_to_frameMut hf1.2.1 hfr,
          by rw [hcb34] at hml; have := hf1.2.2; omega⟩, hyS', hm⟩)
        (fun _ h => h) le_rfl miniStateOk_nil
    have hIfBit : MiniStateOk lib ifBit cfg dataBits witBits PElse MidBit 45 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have : condBit.timeCost = 17 := rfl; omega)
        (miniStateOk_ifExpr (readEnv fp 11) condBit vs cs
          (fun s ⟨hlt, heq, hf1, hyS, hm⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have h31W' : 31 < 2 ^ cfg.W :=
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
            have hyrLt : yPtr + r0 < s.mem.length := lt_of_lt_of_le (hyOk r0 hlt).1 hf1.2.1.1
            have hyrNe : yPtr + r0 ≠ cfg.M := (hyOk r0 hlt).2.1
            have hyrW : yPtr + r0 < 2 ^ cfg.W := lt_trans hyrLt (lt_trans (by
              have hM1 : s.mem.length ≤ s0.mem.length + (42 + (r0 + 1) * fcrpStepMem logQ) := by
                rw [Nat.add_mul, Nat.one_mul]
                have : 42 + 2 * (32 + maxExtra + 12) + 18 ≤ fcrpStepMem logQ := by
                  dsimp only [fcrpStepMem, maxExtra]; omega
                have := hf1.2.2; omega
              have hM2 : (r0 + 1) * fcrpStepMem logQ ≤ (a + 1) * fcrpStepMem logQ :=
                Nat.mul_le_mul_right _ (by omega)
              have := hf1.2.2; omega) cfg.hMaxW)
            have hyVal : s.mem.getD (yPtr + r0) 0 < 2 := by
              rw [hyS r0 hlt]; exact (hyOk r0 hlt).2.2.1
            have h1W : 1 < 2 ^ cfg.W :=
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
            have hsCB : condBit.safe cfg witBits s.mem
                (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r0).1 (pref r0).2 r0
                  (evalDeg30Addr irredQ logQ poly1 r0) (evalDeg30Addr irredQ logQ poly2 r0)) := by
              refine ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial, h31W', trivial⟩,
                ⟨⟨Or.inl rfl, trivial, trivial, hyrW⟩, hyrLt, hyrNe⟩, ?_⟩
              simp only [MiniExpr.eval, miniBinEval, fcrpEnv, MiniBinSafe,
                List.getD_eq_getElem?_getD] at hyVal ⊢
              (by_cases hlt31 : (pref r0).1 < 31 <;> simp [hlt31]); omega
            have hcb34 : condBit.memCost = 34 := rfl
            have hM1 : s.mem.length + 46 ≤ s0.mem.length + (42 + (r0 + 1) * fcrpStepMem logQ) := by
              rw [Nat.add_mul, Nat.one_mul]
              have : 42 + 2 * (32 + maxExtra + 12) + 18 + 46 ≤ fcrpStepMem logQ := by
                dsimp only [fcrpStepMem, maxExtra]; omega
              have := hf1.2.2; omega
            have hM2 : (r0 + 1) * fcrpStepMem logQ ≤ (a + 1) * fcrpStepMem logQ :=
              Nat.mul_le_mul_right _ (by omega)
            exact ⟨hf1.1, hsCB, by rw [hcb34]; have := hf1.2.2; omega⟩)
          hBitThen hBitElse
          (fun s ⟨hlt, _, hf1, _, hm⟩ => by
            have hM1 : s.mem.length + 4 ≤ s0.mem.length + (42 + (r0 + 1) * fcrpStepMem logQ) := by
              rw [Nat.add_mul, Nat.one_mul]
              have : 42 + 2 * (32 + maxExtra + 12) + 18 + 66 + 4 ≤ fcrpStepMem logQ := by
                dsimp only [fcrpStepMem, maxExtra]; omega
              have := hf1.2.2; omega
            have hM2 : (r0 + 1) * fcrpStepMem logQ ≤ (a + 1) * fcrpStepMem logQ :=
              Nat.mul_le_mul_right _ (by omega)
            exact ⟨hf1.1.1.hLen, by omega⟩)
          (fun s p ⟨h1, h2, hf1, hyS, hm⟩ => ⟨h1, h2, frameInv_with_pc p hf1, hyS, hm⟩))
    have hIncIdx : MiniStateOk lib (seqMini (incIdxE.compile 0) (setLocalProg 0 6))
        cfg dataBits witBits MidBit Mid3 11 :=
      miniStateOk_setVar (i := 6) (e := incIdxE) (envOf := readEnv fp 11)
        (fun s ⟨hlt, heq, hf1, hyS, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have h1W : 1 < 2 ^ cfg.W :=
            lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
          have hIdxLt : (pref r0).1 + 1 < 2 ^ cfg.W := by
            have hle : (pref r0).1 ≤ r0 := by
              dsimp only [pref]; rw [cmnPatPref_fst_eq]
              by_cases h : poly1 = poly2
              · simp [cmnNatPref, h]
              · simpa [cmnNatPref, h, List.length_range] using
                  List.length_filter_le
                    (fun j => decide (evalDeg30Addr irredQ logQ poly1 j =
                      evalDeg30Addr irredQ logQ poly2 j)) (List.range r0)
            have haW : a < 2 ^ cfg.W := lt_of_le_of_lt haQ
              (Nat.pow_lt_pow_right (by decide) (by omega))
            omega
          have hsE : incIdxE.safe cfg witBits s.mem
              (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r0).1 (pref (r0 + 1)).2 r0
                (evalDeg30Addr irredQ logQ poly1 r0) (evalDeg30Addr irredQ logQ poly2 r0)) :=
            ⟨Or.inl rfl, trivial, h1W, hIdxLt⟩
          have hii12 : incIdxE.memCost = 12 := rfl
          have hM1 : s.mem.length + 22 ≤ s0.mem.length + (42 + (r0 + 1) * fcrpStepMem logQ) := by
            rw [Nat.add_mul, Nat.one_mul]
            have : 42 + 2 * (32 + maxExtra + 12) + 18 + 66 + 22 ≤ fcrpStepMem logQ := by
              dsimp only [fcrpStepMem, maxExtra]; omega
            have := hf1.2.2; omega
          have hM2 : (r0 + 1) * fcrpStepMem logQ ≤ (a + 1) * fcrpStepMem logQ :=
            Nat.mul_le_mul_right _ (by omega)
          rw [hii12]; exact ⟨hf1, hsE, by have := hf1.2.2; omega⟩)
        (fun s s' ⟨hlt, heq, hf1, hyS, hm⟩ hf' hfr' => by
          rw [miniFrameOk_readEnv_eq hf1.1, fcrpEnv_upd6] at hf'
          have hev : incIdxE.eval cfg witBits s.mem
              (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r0).1 (pref (r0 + 1)).2 r0
                (evalDeg30Addr irredQ logQ poly1 r0)
                (evalDeg30Addr irredQ logQ poly2 r0)) = (pref (r0 + 1)).1 := by
            dsimp only [incIdxE, MiniExpr.eval, miniBinEval, fcrpEnv, pref]
            rw [cmnPatPref_succ _ _ _ _ _ _ hne]; simp [heq]
          rw [hev] at hf'
          have hii12 : incIdxE.memCost = 12 := rfl
          have hyS' : ∀ j, j < a → s'.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0 := by
            intro j hj
            rw [← hyS j hj]
            have hlt0 := (hyOk j hj).1
            have hltS : yPtr + j < s.mem.length := lt_of_lt_of_le hlt0 hf1.2.1.1
            have hneM := (hyOk j hj).2.1
            have hget := hfr'.2 (yPtr + j) hltS (hyNot j hj) hneM
            simp [List.getD, hget]
          exact ⟨hlt, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hii12] at this; omega⟩, hyS', hm⟩)
    have hMatchElsePre : ∀ s,
        (∃ sm, Mid2 sm ∧ eqE.eval cfg witBits sm.mem (readEnv fp 11 sm) ≠ 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 11 (readEnv fp 11 sm) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) sm s ∧ s.mem.length ≤ sm.mem.length + eqE.memCost) →
        PElse s := by
      intro s ⟨sm, ⟨hlt, hf1, hyS, hm⟩, hev, hfs, hfr, hml⟩
      rw [miniFrameOk_readEnv_eq hf1.1] at hev hfs
      have heq : evalDeg30Addr irredQ logQ poly1 r0 = evalDeg30Addr irredQ logQ poly2 r0 := by
        dsimp only [eqE, MiniExpr.eval, miniBinEval, fcrpEnv] at hev
        by_cases h : evalDeg30Addr irredQ logQ poly1 r0 = evalDeg30Addr irredQ logQ poly2 r0
        · exact h
        · simp [h] at hev
      have hm18 : eqE.memCost = 18 := rfl
      rw [hm18] at hml
      have hyS' : ∀ j, j < a → s.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0 := by
        intro j hj
        have hlt0 := (hyOk j hj).1
        have hltSm : yPtr + j < sm.mem.length := lt_of_lt_of_le hlt0 hf1.2.1.1
        have hneM := (hyOk j hj).2.1
        have hget := hfr.2 (yPtr + j) hltSm (fun h => h) hneM
        rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD, hyS j hj]
      exact ⟨hlt, heq, ⟨hfs, memFrame_false_to_frameMut hf1.2.1 hfr,
        by have := hf1.2.2; omega⟩, hyS', hm⟩
    exact (miniStateOk_mono (c' := 60) hMatchElsePre (fun _ h => h) (by decide)
      (miniStateOk_seq hIfBit hIncIdx) : MiniStateOk lib onMatch cfg dataBits witBits _ Mid3 60)
  have hMatchThen : MiniStateOk lib ([] : List MiniInstr) cfg dataBits witBits
      (fun s => ∃ sm, Mid2 sm ∧ eqE.eval cfg witBits sm.mem (readEnv fp 11 sm) = 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp 11 (readEnv fp 11 sm) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) sm s ∧ s.mem.length ≤ sm.mem.length + eqE.memCost)
      Mid3 0 :=
    miniStateOk_mono (fun s ⟨sm, ⟨hlt, hf1, hyS, hm⟩, hev, hfs, hfr, hml⟩ => by
      rw [miniFrameOk_readEnv_eq hf1.1] at hev hfs
      have hneEq : evalDeg30Addr irredQ logQ poly1 r0 ≠ evalDeg30Addr irredQ logQ poly2 r0 := by
        dsimp only [eqE, MiniExpr.eval, miniBinEval, fcrpEnv] at hev
        intro heq; rw [heq] at hev; simp at hev
      have hm18 : eqE.memCost = 18 := rfl
      have hprefEq : pref r0 = pref (r0 + 1) := by
        dsimp only [pref]; rw [cmnPatPref_succ _ _ _ _ _ _ hne]; simp [hneEq]
      have hyS' : ∀ j, j < a → s.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0 := by
        intro j hj
        have hlt0 := (hyOk j hj).1
        have hltSm : yPtr + j < sm.mem.length := lt_of_lt_of_le hlt0 hf1.2.1.1
        have hneM := (hyOk j hj).2.1
        have hget := hfr.2 (yPtr + j) hltSm (fun h => h) hneM
        rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD, hyS j hj]
      dsimp only [Mid3]
      rw [← hprefEq]
      exact ⟨hlt, ⟨hfs, memFrame_false_to_frameMut hf1.2.1 hfr,
        by rw [hm18] at hml; have := hf1.2.2; omega⟩, hyS', hm⟩)
      (fun _ h => h) le_rfl miniStateOk_nil
  have hIfMatch : MiniStateOk lib ifMatch cfg dataBits witBits Mid2 Mid3 75 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by have : eqE.timeCost = 9 := rfl; omega)
      (miniStateOk_ifExpr (readEnv fp 11) eqE vs cs
        (fun s ⟨hlt, hf1, hyS, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hm18 : eqE.memCost = 18 := rfl
          have hM1 : s.mem.length + 30 ≤ s0.mem.length + (42 + (r0 + 1) * fcrpStepMem logQ) := by
            rw [Nat.add_mul, Nat.one_mul]
            have : 42 + 2 * (32 + maxExtra + 12) + 30 ≤ fcrpStepMem logQ := by
              dsimp only [fcrpStepMem, maxExtra]; omega
            have := hf1.2.2; omega
          have hM2 : (r0 + 1) * fcrpStepMem logQ ≤ (a + 1) * fcrpStepMem logQ :=
            Nat.mul_le_mul_right _ (by omega)
          exact ⟨hf1.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
        hMatchThen hMatchElse
        (fun s ⟨hlt, hf1, _, hm⟩ => by
          have hM1 : s.mem.length + 4 ≤ s0.mem.length + (42 + (r0 + 1) * fcrpStepMem logQ) := by
            rw [Nat.add_mul, Nat.one_mul]
            have : 42 + 2 * (32 + maxExtra + 12) + 106 + 4 ≤ fcrpStepMem logQ := by
              dsimp only [fcrpStepMem, maxExtra]; omega
            have := hf1.2.2; omega
          have hM2 : (r0 + 1) * fcrpStepMem logQ ≤ (a + 1) * fcrpStepMem logQ :=
            Nat.mul_le_mul_right _ (by omega)
          exact ⟨hf1.1.1.hLen, by omega⟩)
        (fun s p ⟨h1, hf1, hyS, hm⟩ => ⟨h1, frameInv_with_pc p hf1, hyS, hm⟩))
  let incRE : MiniExpr 11 := .bin .add (.var 8) (.const 1)
  have hIncR : MiniStateOk lib (seqMini (incRE.compile 0) (setLocalProg 0 8))
      cfg dataBits witBits Mid3 (fun s => Inv s ∧ Var s < a - r0) 11 :=
    miniStateOk_setVar (i := 8) (e := incRE) (envOf := readEnv fp 11)
      (fun s ⟨hlt, hf1, hyS, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have h1W : 1 < 2 ^ cfg.W :=
          lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
        have hr1W : r0 + 1 < 2 ^ cfg.W := by
          have haW : a < 2 ^ cfg.W := lt_of_le_of_lt haQ
            (Nat.pow_lt_pow_right (by decide) (by omega))
          omega
        have hii12 : incRE.memCost = 12 := rfl
        have hM1 : s.mem.length + 22 ≤ s0.mem.length + (42 + (r0 + 1) * fcrpStepMem logQ) := by
          rw [Nat.add_mul, Nat.one_mul]
          have : 42 + 2 * (32 + maxExtra + 12) + 106 + 22 ≤ fcrpStepMem logQ := by
            dsimp only [fcrpStepMem, maxExtra]; omega
          have := hf1.2.2; omega
        have hM2 : (r0 + 1) * fcrpStepMem logQ ≤ (a + 1) * fcrpStepMem logQ :=
          Nat.mul_le_mul_right _ (by omega)
        exact ⟨hf1, ⟨Or.inl rfl, trivial, h1W, hr1W⟩, by omega⟩)
      (fun s s' ⟨hlt, hf1, hyS, hm⟩ hf' hfr' => by
        rw [miniFrameOk_readEnv_eq hf1.1, fcrpEnv_upd8] at hf'
        have hev : incRE.eval cfg witBits s.mem
            (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref (r0 + 1)).1 (pref (r0 + 1)).2 r0
              (evalDeg30Addr irredQ logQ poly1 r0)
              (evalDeg30Addr irredQ logQ poly2 r0)) = r0 + 1 := rfl
        rw [hev] at hf'
        have hii12 : incRE.memCost = 12 := rfl
        have hstep : 42 + r0 * fcrpStepMem logQ + 42 + 2 * (32 + maxExtra + 12) + 106 + 22 ≤
            42 + (r0 + 1) * fcrpStepMem logQ := by
          rw [Nat.add_mul, Nat.one_mul]
          dsimp only [fcrpStepMem, maxExtra]; omega
        have hyS' : ∀ j, j < a → s'.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0 := by
          intro j hj
          rw [← hyS j hj]
          have hlt0 := (hyOk j hj).1
          have hltS : yPtr + j < s.mem.length := lt_of_lt_of_le hlt0 hf1.2.1.1
          have hneM := (hyOk j hj).2.1
          have hget := hfr'.2 (yPtr + j) hltS (hyNot j hj) hneM
          simp [List.getD, hget]
        have hinv' : Inv s' := ⟨r0 + 1, _, _, hlt,
          ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hii12] at this; omega⟩, hyS', hm⟩
        have hvar' : Var s' = a - (r0 + 1) := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf'.1]; rfl
        exact ⟨hinv', by omega⟩)
  exact (miniStateOk_mono (c' := fcrpStepTime logQ) (fun _ h => h) (fun _ h => h)
    (by dsimp only [fcrpStepTime, maxTime]; omega)
    (miniStateOk_seq hc1 (miniStateOk_seq hc2 (miniStateOk_seq hIfMatch hIncR))) :
    MiniStateOk lib (fcrpStepBody evalDeg30Off) cfg dataBits witBits
      (BodyPreAt r0) (fun s' => Inv s' ∧ Var s' < a - r0) (fcrpStepTime logQ))

theorem findCommonRowsPattern_execOk {lib : List MiniInstr} {evalGFPolyOff evalDeg30Off : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hDeg30 : MiniSubSpec (evalDeg30AddrCode evalGFPolyOff) lib evalDeg30Off cfg dataBits witBits
      (fun _ args => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        2 ^ lQ ≤ iQ ∧ iQ < 2 ^ (lQ + 1) ∧ r < 2 ^ lQ ∧ 2 * lQ + 1 < cfg.W ∧ p < 2 ^ cfg.W)
      (fun _ args _ res => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        res = [evalDeg30Addr iQ lQ p r])
      (fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
      (fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (findCommonRowsPatternCode evalDeg30Off) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ irredQ logQ a poly1 poly2 yPtr, args = [irredQ, logQ, a, poly1, poly2, yPtr] ∧
            2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ a ≤ 2 ^ logQ ∧
            2 * logQ + 1 < cfg.W ∧ 31 < cfg.W ∧ poly1 < 2 ^ cfg.W ∧ poly2 < 2 ^ cfg.W ∧
            ∀ j, j < a → yPtr + j < s.mem.length ∧ yPtr + j ≠ cfg.M ∧
              s.mem.getD (yPtr + j) 0 < 2) ∧
          s.mem.length + fcrpMem (args.getD 2 0) (args.getD 1 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + fcrpMem (args.getD 2 0) (args.getD 1 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          ∃ irredQ logQ a poly1 poly2 yPtr pat,
            args = [irredQ, logQ, a, poly1, poly2, yPtr] ∧ res = [pat] ∧ pat < 2 ^ 31 ∧
            ((∀ j, j < a → yPtr + j < s.mem.length ∧ yPtr + j ≠ cfg.M ∧
                s.mem.getD (yPtr + j) 0 < 2) →
              (findCommonRows irredQ logQ a poly1 poly2).length ≤ 30 →
                pat = commonRowsPattern (findCommonRows irredQ logQ a poly1 poly2)
                  (fun r => decide (s.mem.getD (yPtr + r.1) 0 = 1))))
        (fun _ => fcrpTime (args.getD 2 0) (args.getD 1 0)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun m0 args =>
    ∃ irredQ logQ a poly1 poly2 yPtr, args = [irredQ, logQ, a, poly1, poly2, yPtr] ∧
      2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ a ≤ 2 ^ logQ ∧
      2 * logQ + 1 < cfg.W ∧ 31 < cfg.W ∧ poly1 < 2 ^ cfg.W ∧ poly2 < 2 ^ cfg.W ∧
      ∀ j, j < a → yPtr + j < m0.length ∧ yPtr + j ≠ cfg.M ∧ m0.getD (yPtr + j) 0 < 2
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun m0 args _ res =>
    ∃ irredQ logQ a poly1 poly2 yPtr pat,
      args = [irredQ, logQ, a, poly1, poly2, yPtr] ∧ res = [pat] ∧ pat < 2 ^ 31 ∧
      ((∀ j, j < a → yPtr + j < m0.length ∧ yPtr + j ≠ cfg.M ∧ m0.getD (yPtr + j) 0 < 2) →
        (findCommonRows irredQ logQ a poly1 poly2).length ≤ 30 →
          pat = commonRowsPattern (findCommonRows irredQ logQ a poly1 poly2)
            (fun r => decide (m0.getD (yPtr + r.1) 0 = 1)))
  let bodyMem : List ℕ → ℕ := fun args => fcrpBodyMem (args.getD 2 0) (args.getD 1 0)
  let bodyTime : List ℕ → ℕ := fun args => fcrpBodyTime (args.getD 2 0) (args.getD 1 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 6) (K := 11)
    (body := seqMini (whileMini (fcrpCond.compile 0) (fcrpStepBody evalDeg30Off))
      (seqMini ((MiniExpr.var 7 : MiniExpr 11).compile 0) freeFrameProg))
    bodyMem bodyTime
    (PreMem := PreMem) (PostMem := PostMem) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, hargs, _⟩ => by rw [hargs]; rfl)
    (fun Mut args vs cs fp orig s0 hlen hfp horigFp hfps0 hBound hfr0 hpre => ?_)
  intro code hext off ms b rem hc hrel hlenC hpc ⟨hf0, hmm0⟩ hcont
  rcases hpre with ⟨irredQ, logQ, a, poly1, poly2, yPtr, rfl, hiqLo, hiqHi, haQ,
    h2W, h31W, hp1W, hp2W, hyOrig⟩
  have henv0 : (fun j : Fin 11 =>
      ([irredQ, logQ, a, poly1, poly2, yPtr] : List ℕ).getD j.1 0) =
      fcrpEnv irredQ logQ a poly1 poly2 yPtr 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  let yQ : ℕ → Bool := fun j => decide (orig.mem.getD (yPtr + j) 0 = 1)
  let pref := cmnPatPref irredQ logQ poly1 poly2 yQ
  let memBud := bodyMem [irredQ, logQ, a, poly1, poly2, yPtr]
  have hmemBudEq : memBud = 42 + (a + 1) * fcrpStepMem logQ + 80 := rfl
  have hbodyTimeEq : bodyTime [irredQ, logQ, a, poly1, poly2, yPtr] =
      (a + 1) * (fcrpStepTime logQ + 23) + 20 := rfl
  have hyNot : ∀ j, j < a → ¬ (fp ≤ yPtr + j ∧ yPtr + j < fp + 11) := fun j hj => by
    have := (hyOrig j hj).1; omega
  have hs0Mem : ∀ j, j < a → s0.mem.getD (yPtr + j) 0 = orig.mem.getD (yPtr + j) 0 := by
    intro j hj
    have hget := hfr0.2 (yPtr + j) (hyOrig j hj).1 (fun h => h) (hyOrig j hj).2.1
    rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD]
  have hyOk : ∀ j, j < a → yPtr + j < s0.mem.length ∧ yPtr + j ≠ cfg.M ∧
      s0.mem.getD (yPtr + j) 0 < 2 ∧ s0.mem.getD (yPtr + j) 0 =
        if s0.mem.getD (yPtr + j) 0 = 1 then 1 else 0 := fun j hj => by
    have h := hyOrig j hj
    have hget := hs0Mem j hj
    refine ⟨lt_of_lt_of_le h.1 hfr0.1, h.2.1, by rw [hget]; exact h.2.2, ?_⟩
    have := h.2.2; rw [hget]; split_ifs <;> omega
  let Inv : MiniState → Prop := fun s =>
    ∃ r c1 c2, r ≤ a ∧
      FrameInv cfg Mut dataBits witBits fp 11 s0
        (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r).1 (pref r).2 r c1 c2) vs cs
        (42 + r * fcrpStepMem logQ) s ∧
      (∀ j, j < a → s.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0) ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let PostLoop : MiniState → Prop := fun s =>
    ∃ r c1 c2,
      FrameInv cfg Mut dataBits witBits fp 11 s0
        (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref a).1 (pref a).2 r c1 c2) vs cs
        (42 + a * fcrpStepMem logQ + 42) s ∧
      (∀ j, j < a → s.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0) ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let Var : MiniState → ℕ := fun s => a - readEnv fp 11 s 8
  let BodyPre : MiniState → Prop := fun s =>
    ∃ r c1 c2, r < a ∧ poly1 ≠ poly2 ∧
      FrameInv cfg Mut dataBits witBits fp 11 s0
        (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r).1 (pref r).2 r c1 c2) vs cs
        (42 + r * fcrpStepMem logQ + 42) s ∧
      (∀ j, j < a → s.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0) ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  have hyQeq : ∀ j, j < a →
      decide (s0.mem.getD (yPtr + j) 0 = 1) = yQ j := fun j hj => by
    dsimp only [yQ]; rw [hs0Mem j hj]
  have hWhile : MiniExecBlockOk lib
      (whileMini (fcrpCond.compile 0) (fcrpStepBody evalDeg30Off))
      cfg dataBits witBits Inv (fun _ s' => PostLoop s')
      (fun s => (Var s + 1) * (fcrpCond.timeCost + fcrpStepTime logQ + 2)) :=
    miniStateOk_whileExpr Inv BodyPre PostLoop Var (readEnv fp 11)
      fcrpCond (fcrpStepTime logQ) vs cs
      (fun s ⟨r, c1, c2, hr, hf1, hyS, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have h1W : 1 < 2 ^ cfg.W :=
          lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
        have hlt1 : (if poly1 = poly2 then 1 else 0) ≤ 1 := by split_ifs <;> decide
        have hlt2 : (if r < a then 1 else 0) ≤ 1 := by split_ifs <;> decide
        have hsCond : fcrpCond.safe cfg witBits s.mem
            (fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref r).1 (pref r).2 r c1 c2) := by
          dsimp only [fcrpCond, MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval,
            miniBinEval, fcrpEnv]
          refine ⟨by simp, ⟨by simp, h1W, ⟨by simp, trivial, trivial, trivial⟩, trivial⟩,
            ⟨by simp, trivial, trivial, trivial⟩,
            lt_of_le_of_lt (Nat.mul_le_mul (Nat.sub_le _ _) hlt2) h1W⟩
        have hm1 : r * fcrpStepMem logQ ≤ a * fcrpStepMem logQ :=
          Nat.mul_le_mul_right _ hr
        have hm2 : a * fcrpStepMem logQ ≤ (a + 1) * fcrpStepMem logQ :=
          Nat.mul_le_mul_right _ (Nat.le_add_right a 1)
        refine ⟨hf1.1, hsCond, ?_⟩
        have := hf1.2.2; rw [hmemBudEq] at hm; rw [fcrpCond_memCost]; omega)
      (fun {cW} heW offW msW bW remW hcW hrelW hlenW hpcW
          ⟨r0, c10, c20, hlt0, hne, hfW, hyW, hmW⟩ hcontW => by
        have hpref0 : cmnPatPref irredQ logQ poly1 poly2
            (fun j => decide (s0.mem.getD (yPtr + j) 0 = 1)) r0 = pref r0 :=
          cmnPatPref_congr (fun j hj => hyQeq j (lt_trans hj hlt0))
        rw [← hpref0] at hfW
        refine (fcrp_step_body_ok (Mut := Mut) (vs := vs) (cs := cs) (r0 := r0)
            hDeg30 hiqLo hiqHi haQ h2W h31W hp1W hp2W hne hyOk hyNot (by omega))
          heW hcW hrelW hlenW hpcW ⟨c10, c20, hlt0, hfW, hyW, hmW⟩
          fun s' hpc' ⟨⟨r1, c11, c21, hr1, hf1, hy1, hm1⟩, hvar'⟩ => ?_
        have hpref1 : cmnPatPref irredQ logQ poly1 poly2
            (fun j => decide (s0.mem.getD (yPtr + j) 0 = 1)) r1 = pref r1 :=
          cmnPatPref_congr (fun j hj => hyQeq j (lt_of_lt_of_le hj hr1))
        rw [hpref1] at hf1
        have hvar0 : Var msW = a - r0 := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfW.1]; rfl
        exact hcontW s' hpc' ⟨⟨r1, c11, c21, hr1, hf1, hy1, hm1⟩, by rw [hvar0]; exact hvar'⟩)
      (fun s s1 ⟨r, c1, c2, hr, hf1, hyS, hm⟩ hfr hml hfs hcz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz hfs
        have hzero : poly1 = poly2 ∨ r = a := by
          dsimp only [fcrpCond, MiniExpr.eval, miniBinEval, fcrpEnv] at hcz
          by_cases hp : poly1 = poly2
          · exact Or.inl hp
          · by_cases hra : r < a
            · simp [hp, hra] at hcz
            · exact Or.inr (by omega)
        have hprefEq : pref r = pref a := by
          rcases hzero with hp | rfl
          · simp [pref, cmnPatPref, hp]
          · rfl
        have hyS' : ∀ j, j < a → s1.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0 := by
          intro j hj
          have hlt0 := (hyOk j hj).1
          have hltS : yPtr + j < s.mem.length := lt_of_lt_of_le hlt0 hf1.2.1.1
          have hneM := (hyOk j hj).2.1
          have hget := hfr.2 (yPtr + j) hltS (fun h => h) hneM
          rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD, hyS j hj]
        have hm1 : r * fcrpStepMem logQ ≤ a * fcrpStepMem logQ :=
          Nat.mul_le_mul_right _ hr
        have hleMem : s1.mem.length ≤ s0.mem.length + (42 + a * fcrpStepMem logQ + 42) := by
          have := hf1.2.2; rw [fcrpCond_memCost] at hml; omega
        refine ⟨r, c1, c2, ?_, hyS', hm⟩
        rw [← hprefEq]
        exact ⟨hfs, memFrame_false_to_frameMut hf1.2.1 hfr, hleMem⟩)
      (fun s s1 ⟨r, c1, c2, hr, hf1, hyS, hm⟩ hfr hml hfs hcnz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcnz hfs
        have hnz : poly1 ≠ poly2 ∧ r < a := by
          dsimp only [fcrpCond, MiniExpr.eval, miniBinEval, fcrpEnv] at hcnz
          by_cases hp : poly1 = poly2
          · simp [hp] at hcnz
          · by_cases hra : r < a
            · exact ⟨hp, hra⟩
            · simp [hp, hra] at hcnz
        have hyS' : ∀ j, j < a → s1.mem.getD (yPtr + j) 0 = s0.mem.getD (yPtr + j) 0 := by
          intro j hj
          have hlt0 := (hyOk j hj).1
          have hltS : yPtr + j < s.mem.length := lt_of_lt_of_le hlt0 hf1.2.1.1
          have hneM := (hyOk j hj).2.1
          have hget := hfr.2 (yPtr + j) hltS (fun h => h) hneM
          rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD, hyS j hj]
        have hvar1 : Var s1 = a - r := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs]; rfl
        have hvars : Var s = a - r := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        have hleMem : s1.mem.length ≤ s0.mem.length + (42 + r * fcrpStepMem logQ + 42) := by
          have := hf1.2.2; rw [fcrpCond_memCost] at hml; omega
        exact ⟨⟨r, c1, c2, hnz.2, hnz.1, ⟨hfs, memFrame_false_to_frameMut hf1.2.1 hfr, hleMem⟩,
          hyS', hm⟩, by omega⟩)
      (fun _ s' _ ⟨r', _, _, hr', hf', hm'⟩ => by
        have hm1 : r' * fcrpStepMem logQ ≤ a * fcrpStepMem logQ :=
          Nat.mul_le_mul_right _ hr'
        have hm2 : a * fcrpStepMem logQ ≤ (a + 1) * fcrpStepMem logQ :=
          Nat.mul_le_mul_right _ (Nat.le_add_right a 1)
        have := hf'.2.2; rw [hmemBudEq] at hm'; exact ⟨hf'.1.1.hLen, by omega⟩)
      (fun s p ⟨r, c1, c2, h1, h2, hf1, hyS, hm⟩ =>
        ⟨r, c1, c2, h1, h2, frameInv_with_pc p hf1, hyS, hm⟩)
      (fun _ _ => rfl)
      (fun s p ⟨r, c1, c2, h1, hf1, hyS, hm⟩ =>
        ⟨r, c1, c2, h1, frameInv_with_pc p hf1, hyS, hm⟩)
      (fun s p ⟨r, c1, c2, hf1, hyS, hm⟩ => ⟨r, c1, c2, frameInv_with_pc p hf1, hyS, hm⟩)
      (fun s ⟨r, _, _, hlt, _, hf1, _⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; exact Nat.sub_pos_of_lt hlt)
  have hWhileMono : MiniStateOk lib
      (whileMini (fcrpCond.compile 0) (fcrpStepBody evalDeg30Off))
      cfg dataBits witBits Inv PostLoop ((a + 1) * (fcrpStepTime logQ + 23)) :=
    miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
      (fun s ⟨r, c1, c2, hr, hf1, _, _⟩ => by
        have hvar : Var s = a - r := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        rw [hvar, fcrpCond_timeCost]
        exact Nat.mul_le_mul (by omega) (by omega))
      hWhile
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 7 : MiniExpr 11).compile 0) freeFrameProg)
      cfg dataBits witBits PostLoop
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 11) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + memBud ∧
        PostMem orig.mem [irredQ, logQ, a, poly1, poly2, yPtr] s'.mem res) 6 :=
    miniStateOk_returnExpr_shrink_pres (OrigMut := Mut) (Mut := Mut) (e := (.var 7 : MiniExpr 11))
      (envOf := readEnv fp 11) (PostMem := fun _ => PostMem orig.mem)
      (args := [irredQ, logQ, a, poly1, poly2, yPtr])
      (fun x hx => hx) hBound
      (fun s ⟨r, c1, c2, hf1, hyS, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hm1 : a * fcrpStepMem logQ ≤ (a + 1) * fcrpStepMem logQ :=
          Nat.mul_le_mul_right _ (Nat.le_add_right a 1)
        have hm7 : (MiniExpr.var 7 : MiniExpr 11).memCost = 8 := rfl
        refine ⟨?_, trivial, ?_⟩
        · change FrameInv cfg Mut dataBits witBits fp 11 s0 _ vs cs
            (42 + (a + 1) * fcrpStepMem logQ + 68) s
          exact ⟨hf1.1, hf1.2.1, by have := hf1.2.2; omega⟩
        · have := hf1.2.2; rw [hmemBudEq] at hm; rw [hm7]; omega)
      (fun s _ ⟨r, c1, c2, hf1, _, _⟩ _ _ _ => by
        have hev : (MiniExpr.var 7 : MiniExpr 11).eval cfg witBits s.mem
            (readEnv fp 11 s) = (pref a).2 := by
          rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        rw [hev]
        have hlt31 : (pref a).2 < 2 ^ 31 :=
          lt_of_lt_of_le (cmnPatPref_lt irredQ logQ poly1 poly2 yQ a)
            (Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _))
        exact ⟨irredQ, logQ, a, poly1, poly2, yPtr, (pref a).2, rfl, rfl, hlt31,
          fun _ hle => cmnPatPref_eq_commonRowsPattern yQ hle⟩)
  have hInv0 : Inv ms := by
    have hp0 : pref 0 = (0, 0) := by
      dsimp only [pref, cmnPatPref]
      split_ifs <;> rfl
    have heq0 : fcrpEnv irredQ logQ a poly1 poly2 yPtr (pref 0).1 (pref 0).2 0 0 0 =
        fcrpEnv irredQ logQ a poly1 poly2 yPtr 0 0 0 0 0 := by
      rw [hp0]
    refine ⟨0, 0, 0, Nat.zero_le _, ?_, fun j hj => ?_, ?_⟩
    · rw [heq0]
      exact ⟨hf0.1, hf0.2.1, by rw [Nat.zero_mul]; have := hf0.2.2; omega⟩
    · have hlt := (hyOk j hj).1
      have hneM := (hyOk j hj).2.1
      have hget := hf0.2.1.2 (yPtr + j) hlt (hyNot j hj) hneM
      rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD]
    · have := hf0.2.1.1; omega
  exact miniHaltsWith_mono (by dsimp only; rw [hbodyTimeEq]; omega)
    (miniStateOk_seq hWhileMono hRet hext hc hrel hlenC hpc hInv0 hcont)

end FindCommonRowsPattern

section CmnLib

/-- Library offsets for `findCommonRows` and `findCommonRowsPattern`. -/
structure CmnOffsets where
  offFindCommonRows : ℕ
  offFindCommonRowsPattern : ℕ

/-- Bundled `MiniSubSpec` proofs for `findCommonRows` and `findCommonRowsPattern`. -/
structure CmnSpecs (lib : List MiniInstr) (fOffs : FieldOffsets) (mOffs : CmnOffsets)
    (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) : Prop where
  specFindCommonRows : MiniSubSpec (findCommonRowsCode fOffs.offEvalDeg30) lib
      mOffs.offFindCommonRows cfg dataBits witBits
    (fun _ args => ∃ irredQ logQ a poly1 poly2, args = [irredQ, logQ, a, poly1, poly2] ∧
      2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ a ≤ 2 ^ logQ ∧
      2 * logQ + 1 < cfg.W ∧ poly1 < 2 ^ cfg.W ∧ poly2 < 2 ^ cfg.W)
    (fun _ args m' res => ∃ irredQ logQ a poly1 poly2 cmnPtr,
      args = [irredQ, logQ, a, poly1, poly2] ∧ res = [cmnPtr] ∧
      let cmn := findCommonRows irredQ logQ a poly1 poly2
      let cnt := m'.getD cmnPtr 0
      (cmn.length > 30 → 30 < cnt) ∧
      (cmn.length ≤ 30 → cnt = cmn.length ∧
        ∀ j (hj : j < cmn.length), m'.getD (cmnPtr + 1 + j) 0 = (cmn[j]'hj).val))
    (fun args => fcrMem (args.getD 2 0) (args.getD 1 0))
    (fun args => fcrTime (args.getD 2 0) (args.getD 1 0))
  specFindCommonRowsPattern : MiniSubSpec (findCommonRowsPatternCode fOffs.offEvalDeg30) lib
      mOffs.offFindCommonRowsPattern cfg dataBits witBits
    (fun m0 args => ∃ irredQ logQ a poly1 poly2 yPtr,
      args = [irredQ, logQ, a, poly1, poly2, yPtr] ∧
      2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ a ≤ 2 ^ logQ ∧
      2 * logQ + 1 < cfg.W ∧ 31 < cfg.W ∧ poly1 < 2 ^ cfg.W ∧ poly2 < 2 ^ cfg.W ∧
      ∀ j, j < a → yPtr + j < m0.length ∧ yPtr + j ≠ cfg.M ∧ m0.getD (yPtr + j) 0 < 2)
    (fun m0 args _ res => ∃ irredQ logQ a poly1 poly2 yPtr pat,
      args = [irredQ, logQ, a, poly1, poly2, yPtr] ∧ res = [pat] ∧ pat < 2 ^ 31 ∧
      ((∀ j, j < a → yPtr + j < m0.length ∧ yPtr + j ≠ cfg.M ∧ m0.getD (yPtr + j) 0 < 2) →
        (findCommonRows irredQ logQ a poly1 poly2).length ≤ 30 →
          pat = commonRowsPattern (findCommonRows irredQ logQ a poly1 poly2)
            (fun r => decide (m0.getD (yPtr + r.1) 0 = 1))))
    (fun args => fcrpMem (args.getD 2 0) (args.getD 1 0))
    (fun args => fcrpTime (args.getD 2 0) (args.getD 1 0))

theorem cmnSpecs_mono_lib {lib1 lib2 : List MiniInstr} {fOffs : FieldOffsets}
    {mOffs : CmnOffsets} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hext : CodeExtends lib1 lib2)
    (h : CmnSpecs lib1 fOffs mOffs cfg dataBits witBits) :
    CmnSpecs lib2 fOffs mOffs cfg dataBits witBits :=
  ⟨miniSubSpec_mono_lib hext h.specFindCommonRows,
   miniSubSpec_mono_lib hext h.specFindCommonRowsPattern⟩

def cmnLib1 : List MiniInstr :=
  appendSubLib fieldLib (findCommonRowsCode fieldOffs.offEvalDeg30)

def cmnLib : List MiniInstr :=
  appendSubLib cmnLib1 (findCommonRowsPatternCode fieldOffs.offEvalDeg30)

def cmnOffs : CmnOffsets where
  offFindCommonRows := fieldLib.length
  offFindCommonRowsPattern := cmnLib1.length

theorem codeExtends_fieldLib_cmnLib : CodeExtends fieldLib cmnLib :=
  codeExtends_trans (codeExtends_appendSubLib _ _) (codeExtends_appendSubLib _ _)

theorem cmnSpecs_cmnLib (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) :
    CmnSpecs cmnLib fieldOffs cmnOffs cfg dataBits witBits := by
  have he01 : CodeExtends fieldLib cmnLib1 := codeExtends_appendSubLib _ _
  have he12 : CodeExtends cmnLib1 cmnLib := codeExtends_appendSubLib _ _
  have hF1 := fieldSpecs_mono_lib he01 (fieldSpecs_fieldLib cfg dataBits witBits)
  have hF2 := fieldSpecs_mono_lib he12 hF1
  let fcrPre : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ irredQ logQ a poly1 poly2, args = [irredQ, logQ, a, poly1, poly2] ∧
      2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ a ≤ 2 ^ logQ ∧
      2 * logQ + 1 < cfg.W ∧ poly1 < 2 ^ cfg.W ∧ poly2 < 2 ^ cfg.W
  let fcrPost : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args m' res =>
    ∃ irredQ logQ a poly1 poly2 cmnPtr, args = [irredQ, logQ, a, poly1, poly2] ∧
      res = [cmnPtr] ∧
      let cmn := findCommonRows irredQ logQ a poly1 poly2
      let cnt := m'.getD cmnPtr 0
      (cmn.length > 30 → 30 < cnt) ∧
      (cmn.length ≤ 30 → cnt = cmn.length ∧
        ∀ j (hj : j < cmn.length), m'.getD (cmnPtr + 1 + j) 0 = (cmn[j]'hj).val)
  let fcrMemFn : List ℕ → ℕ := fun args => fcrMem (args.getD 2 0) (args.getD 1 0)
  let fcrTimeFn : List ℕ → ℕ := fun args => fcrTime (args.getD 2 0) (args.getD 1 0)
  have sFcr1 : MiniSubSpec (findCommonRowsCode fieldOffs.offEvalDeg30) cmnLib1
      fieldLib.length cfg dataBits witBits fcrPre fcrPost fcrMemFn fcrTimeFn :=
    miniSubSpec_appendSubLib (lib := fieldLib)
      (sub := findCommonRowsCode fieldOffs.offEvalDeg30)
      fcrPre fcrPost fcrMemFn fcrTimeFn
      (findCommonRows_execOk hF1.specEvalDeg30)
  let fcrpPre : List ℕ → List ℕ → Prop := fun m0 args =>
    ∃ irredQ logQ a poly1 poly2 yPtr, args = [irredQ, logQ, a, poly1, poly2, yPtr] ∧
      2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ a ≤ 2 ^ logQ ∧
      2 * logQ + 1 < cfg.W ∧ 31 < cfg.W ∧ poly1 < 2 ^ cfg.W ∧ poly2 < 2 ^ cfg.W ∧
      ∀ j, j < a → yPtr + j < m0.length ∧ yPtr + j ≠ cfg.M ∧ m0.getD (yPtr + j) 0 < 2
  let fcrpPost : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun m0 args _ res =>
    ∃ irredQ logQ a poly1 poly2 yPtr pat,
      args = [irredQ, logQ, a, poly1, poly2, yPtr] ∧ res = [pat] ∧ pat < 2 ^ 31 ∧
      ((∀ j, j < a → yPtr + j < m0.length ∧ yPtr + j ≠ cfg.M ∧ m0.getD (yPtr + j) 0 < 2) →
        (findCommonRows irredQ logQ a poly1 poly2).length ≤ 30 →
          pat = commonRowsPattern (findCommonRows irredQ logQ a poly1 poly2)
            (fun r => decide (m0.getD (yPtr + r.1) 0 = 1)))
  let fcrpMemFn : List ℕ → ℕ := fun args => fcrpMem (args.getD 2 0) (args.getD 1 0)
  let fcrpTimeFn : List ℕ → ℕ := fun args => fcrpTime (args.getD 2 0) (args.getD 1 0)
  have sFcrp : MiniSubSpec (findCommonRowsPatternCode fieldOffs.offEvalDeg30) cmnLib
      cmnLib1.length cfg dataBits witBits fcrpPre fcrpPost fcrpMemFn fcrpTimeFn :=
    miniSubSpec_appendSubLib (lib := cmnLib1)
      (sub := findCommonRowsPatternCode fieldOffs.offEvalDeg30)
      fcrpPre fcrpPost fcrpMemFn fcrpTimeFn
      (findCommonRowsPattern_execOk hF2.specEvalDeg30)
  exact ⟨miniSubSpec_mono_lib he12 sFcr1, sFcrp⟩

end CmnLib

end Superlinear.ComputationBridge.CircuitAndRAMSubroutines

