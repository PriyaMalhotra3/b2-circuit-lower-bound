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

public import Superlinear.ComputationBridge.TransferAuditBase

/-!
# Verified `MiniVM` subroutine for one table-entry step (`tvEntryCode`)

Implements `tvEntryRes` for args `[P, jj, tblsPtr, e, cur, opPtr]`:
1. Computes `targetPoly = tvTargetPoly M x p jj = jBlk * (wT + wH) + tPos` via `readBEData`.
2. Calls `findCommonRows [irredQ, logQ, a, e, targetPoly]` (using a locally strengthened
   `MiniSubSpec` of the existing `findCommonRowsCode` that also exposes `cmnPtr` bounds).
3. If `cnt = mem[cmnPtr] > 30`, returns `[0, cur, 0, 0]`.
4. Otherwise allocates `patArr` of size `2 ^ cnt`, loops `pat` over `0 .. 2 ^ cnt` calling
   `patOff` while `ok = 1` and storing each output bit at `patArr + pat`, and returns
   `[ok, cur, patArr, len]`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.TransferAudit

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines
open Superlinear.ComputationBridge.TransferSpec Superlinear.ComputationBridge.TransferSetup
open Superlinear.ComputationBridge.TransferCert

/-! ## Semantic lemmas -/

section Semantics

attribute [local irreducible] t5Schedule natRoot200 Nat.clog findIrredF2 readBigEndian
  checkT3MajorityCert findCommonRows unpackFieldQuery t5StageQueries evalT5StageRule
  readFieldElem readFinBE evalT2SampleAddr evalDeg30Addr opUsesQ1 opUsesQ2 gfMul gfLambda
  tvCert tvAddr tvArrPat tvReadStageParam tvWf

/-- Prefix of the pattern fold after `k` steps (`Array.mkEmpty (2 ^ |cmn|)` initial buffer). -/
def tvAE_patFold (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (e : ℕ) (cmn : List (Fin p.a)) (cur0 k : ℕ) :
    Bool × ℕ × Array Bool :=
  (List.range k).foldl (tvPatStep M x w p jj stored e cmn)
    (true, cur0, Array.mkEmpty (2 ^ cmn.length))

theorem tvAE_patFold_zero (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (e : ℕ) (cmn : List (Fin p.a)) (cur0 : ℕ) :
    tvAE_patFold M x w p jj stored e cmn cur0 0 =
      (true, cur0, Array.mkEmpty (2 ^ cmn.length)) := rfl

theorem tvAE_patFold_succ (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (e : ℕ) (cmn : List (Fin p.a)) (cur0 k : ℕ) :
    tvAE_patFold M x w p jj stored e cmn cur0 (k + 1) =
      tvPatStep M x w p jj stored e cmn (tvAE_patFold M x w p jj stored e cmn cur0 k) k := by
  unfold tvAE_patFold
  rw [List.range_succ, List.foldl_concat]

theorem tvAE_patStep_false (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (e : ℕ) (cmn : List (Fin p.a))
    (cur : ℕ) (arr : Array Bool) (pat : ℕ) :
    tvPatStep M x w p jj stored e cmn (false, cur, arr) pat = (false, cur, arr) := by
  unfold tvPatStep tvPatStepG
  rfl

theorem tvAE_patStep_push (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (e : ℕ) (cmn : List (Fin p.a))
    (cur : ℕ) (arr : Array Bool) (pat : ℕ) :
    tvPatStep M x w p jj stored e cmn (true, cur, arr) pat =
      let r := tvPatRes M x w p jj stored e cmn cur pat
      (r.1, r.2.1, arr.push r.2.2) := by
  unfold tvPatRes tvPatStep tvPatStepG
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem tvAE_array_push_getD (arr : Array Bool) (b : Bool) (i : ℕ) :
    (arr.push b).getD i false =
      if i < arr.size then arr.getD i false else if i = arr.size then b else false := by
  simp only [Array.getD, Array.size_push]
  by_cases h1 : i < arr.size
  · have h2 : i < arr.size + 1 := Nat.lt_succ_of_lt h1
    simp [h1, h2, Array.getElem_push_lt]
  · by_cases h2 : i = arr.size
    · subst h2; simp
    · have h3 : ¬ i < arr.size + 1 := by omega
      simp [h1, h2, h3]

theorem tvAE_entryRes_gt30 {M : ℕ} {x : Fin M → Bool} {w : List Bool} {p : TVParams}
    {jj : ℕ} {stored : Array (Array (Array Bool))} {e cur : ℕ}
    (h : (tvCmn M x p jj e).length > 30) :
    tvEntryRes M x w p jj stored e cur = (false, cur, none) := by
  unfold tvEntryRes
  exact if_pos h

theorem tvAE_entryRes_le30 {M : ℕ} {x : Fin M → Bool} {w : List Bool} {p : TVParams}
    {jj : ℕ} {stored : Array (Array (Array Bool))} {e cur : ℕ}
    (h : (tvCmn M x p jj e).length ≤ 30) :
    let cmn := tvCmn M x p jj e
    let r := tvAE_patFold M x w p jj stored e cmn cur (2 ^ cmn.length)
    tvEntryRes M x w p jj stored e cur = (r.1, r.2.1, some r.2.2) := by
  unfold tvEntryRes tvAE_patFold
  exact if_neg (by omega)

theorem tvAE_targetPoly_lt {M : ℕ} {x : Fin M → Bool} {jj : ℕ}
    (hpv : tvParamsValid M x (tvParams M) = true) (hjj : jj < (tvParams M).J) :
    let p := tvParams M
    readFinBE x p.jBlkBits (tvRecBase p jj) < p.D + 1 ∧
    readFinBE x p.tPosBits (tvRecBase p jj + p.jBlkBits) < p.wT + p.wH ∧
    tvTargetPoly M x p jj < p.tblEntries := by
  dsimp only [tvParamsValid] at hpv
  have hall := (List.all_eq_true.mp hpv) jj (List.mem_range.mpr hjj)
  rw [Bool.and_eq_true, decide_eq_true_iff] at hall
  obtain ⟨⟨hjB, htP⟩, _⟩ := hall
  refine ⟨hjB, htP, ?_⟩
  unfold tvTargetPoly
  have htbl : (tvParams M).tblEntries =
      ((tvParams M).D + 1) * ((tvParams M).wT + (tvParams M).wH) := rfl
  rw [htbl]
  have hmul : (readFinBE x (tvParams M).jBlkBits (tvRecBase (tvParams M) jj) + 1) *
      ((tvParams M).wT + (tvParams M).wH) ≤
      ((tvParams M).D + 1) * ((tvParams M).wT + (tvParams M).wH) :=
    Nat.mul_le_mul_right _ hjB
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

end Semantics

/-! ## Frame, multi-return, and multi-result call helpers -/

section FrameHelpers

theorem tvAE_memFrame_callPush (M v : ℕ) (m : MiniState) :
    MemFrame M (fun _ => False) m (miniCallPush M v m) := by
  dsimp only [miniCallPush, MemFrame]
  refine ⟨by simp, fun a ha _ hne => ?_⟩
  rw [List.getElem?_set_ne hne.symm, List.getElem?_append_left ha]

theorem tvAE_getD_of_memFrame {M : ℕ} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    (hfr : MemFrame M Mut s1 s2) {a : ℕ} (ha : a < s1.mem.length) (hnm : ¬ Mut a)
    (hne : a ≠ M) : s2.mem.getD a 0 = s1.mem.getD a 0 := by
  rw [List.getD_eq_getElem?_getD, hfr.2 a ha hnm hne, ← List.getD_eq_getElem?_getD]

theorem tvAE_t5Op_frameFalse {cfg : MiniCfg} {s1 s2 : MiniState} {opPtr : ℕ} {op : T5StageOp}
    (hfr : MemFrame cfg.M (fun _ => False) s1 s2) (hm : T5OpMemOk cfg s1.mem opPtr op) :
    T5OpMemOk cfg s2.mem opPtr op := by
  rcases hm with ⟨hlt, hW, hu, hbody⟩
  have hEq : ∀ u, u < 4 → s2.mem.getD (opPtr + u) 0 = s1.mem.getD (opPtr + u) 0 := fun u hu4 =>
    tvAE_getD_of_memFrame hfr (by omega) (fun h => h) (hu u hu4).1
  have hEq0 : s2.mem.getD opPtr 0 = s1.mem.getD opPtr 0 := hEq 0 (by decide)
  have hEq1 : s2.mem.getD (opPtr + 1) 0 = s1.mem.getD (opPtr + 1) 0 := hEq 1 (by decide)
  have hEq2 : s2.mem.getD (opPtr + 2) 0 = s1.mem.getD (opPtr + 2) 0 := hEq 2 (by decide)
  have hEq3 : s2.mem.getD (opPtr + 3) 0 = s1.mem.getD (opPtr + 3) 0 := hEq 3 (by decide)
  refine ⟨lt_of_lt_of_le hlt hfr.1, hW,
    fun u hu4 => ⟨(hu u hu4).1, by rw [hEq u hu4]; exact (hu u hu4).2⟩, ?_⟩
  cases op with
  | constBool _ | inputVar _ | bivar _ _ _ _ _ _ | coordFold _ _ _ | project _ _ _ | xorElim _ _ =>
    simpa only [hEq0, hEq1, hEq2, hEq3] using hbody
  | rebind jPrev mapIdx =>
    rcases hbody with ⟨h0, h1, h3, h3W, h2W, hmap⟩
    refine ⟨hEq0.trans h0, hEq1.trans h1, hEq3.trans h3, by rw [hEq3]; exact h3W,
      by rw [hEq2]; exact h2W, fun u hu => ?_⟩
    obtain ⟨mlt, mne, mv, mW⟩ := hmap u hu
    rw [hEq2]
    refine ⟨lt_of_lt_of_le mlt hfr.1, mne, ?_, mW⟩
    rw [tvAE_getD_of_memFrame hfr mlt (fun h => h) mne]
    exact mv

theorem tvAE_cmn_of_eq {cfg : MiniCfg} {m1 m2 : List ℕ} {cmnPtr a : ℕ} {cmn : List (Fin a)}
    (hlen : cmnPtr + 32 ≤ m2.length)
    (heq : ∀ x, cmnPtr ≤ x → x < cmnPtr + 32 → x ≠ cfg.M → m2[x]? = m1[x]?)
    (hm : TVCmnMemOk cfg m1 cmnPtr cmn) : TVCmnMemOk cfg m2 cmnPtr cmn := by
  rcases hm with ⟨hcl, hW, _, hne0, hcnt, hrest⟩
  refine ⟨hcl, hW, by omega, hne0, ?_, fun j hj => ?_⟩
  · rw [List.getD_eq_getElem?_getD, heq cmnPtr le_rfl (by omega) hne0,
      ← List.getD_eq_getElem?_getD, hcnt]
  · obtain ⟨_, hnej, hvj⟩ := hrest j hj
    refine ⟨by omega, hnej, ?_⟩
    rw [List.getD_eq_getElem?_getD, heq (cmnPtr + 1 + j) (by omega) (by omega) hnej,
      ← List.getD_eq_getElem?_getD, hvj]

theorem tvAE_cmn_frameFalse {cfg : MiniCfg} {s1 s2 : MiniState} {cmnPtr a : ℕ}
    {cmn : List (Fin a)} (hfr : MemFrame cfg.M (fun _ => False) s1 s2)
    (h32 : cmnPtr + 32 ≤ s1.mem.length) (hm : TVCmnMemOk cfg s1.mem cmnPtr cmn) :
    TVCmnMemOk cfg s2.mem cmnPtr cmn :=
  tvAE_cmn_of_eq (le_trans h32 hfr.1)
    (fun x _ hx hne => hfr.2 x (by omega) (fun h => h) hne) hm

theorem tvAE_cmn_frameMut {cfg : MiniCfg} {fp K : ℕ} {s1 s2 : MiniState} {cmnPtr a : ℕ}
    {cmn : List (Fin a)} (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) s1 s2)
    (hfp : fp + K ≤ cmnPtr) (h32 : cmnPtr + 32 ≤ s1.mem.length)
    (hm : TVCmnMemOk cfg s1.mem cmnPtr cmn) : TVCmnMemOk cfg s2.mem cmnPtr cmn :=
  tvAE_cmn_of_eq (le_trans h32 hfr.1)
    (fun x hlo hhi hne => hfr.2 x (by omega) (by omega) hne) hm

theorem tvAE_cmn_frameAny {cfg : MiniCfg} {s1 s2 : MiniState} {cmnPtr a : ℕ}
    {cmn : List (Fin a)} (hfr : MemFrame cfg.M (fun _ => False) s1 s2)
    (hm : TVCmnMemOk cfg s1.mem cmnPtr cmn) : TVCmnMemOk cfg s2.mem cmnPtr cmn := by
  rcases hm with ⟨hcl, hW, hlt0, hne0, hcnt, hrest⟩
  refine ⟨hcl, hW, lt_of_lt_of_le hlt0 hfr.1, hne0, ?_, fun j hj => ?_⟩
  · rw [tvAE_getD_of_memFrame hfr hlt0 (fun h => h) hne0, hcnt]
  · obtain ⟨hltj, hnej, hvj⟩ := hrest j hj
    exact ⟨lt_of_lt_of_le hltj hfr.1, hnej,
      by rw [tvAE_getD_of_memFrame hfr hltj (fun h => h) hnej, hvj]⟩

theorem tvAE_patPre_frameFalse {cfg : MiniCfg} {dataBits : ℕ → Bool} {s1 s2 : MiniState}
    {args : List ℕ} (hfr : MemFrame cfg.M (fun _ => False) s1 s2)
    (hp : TVPatPre cfg dataBits s1.mem args) : TVPatPre cfg dataBits s2.mem args := by
  rcases hp with ⟨P, jj, tblsPtr, e, cmnPtr, pat, cur, opPtr, hargs, hPm, hv, hjj, he, hpv,
    ⟨st, hst, hsh⟩, hcmn, hpat, hop, hcur⟩
  exact ⟨P, jj, tblsPtr, e, cmnPtr, pat, cur, opPtr, hargs,
    tvParamsMemOk_frameFalse hfr hPm, hv, hjj, he, hpv,
    ⟨st, storedTblsMemOk_frameFalse hfr hst, hsh⟩, tvAE_cmn_frameAny hfr hcmn, hpat,
    tvAE_t5Op_frameFalse hfr hop, hcur⟩

theorem tvAE_patPost_frameFalse {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {s0 s1 s2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) s0 s1)
    (hp : TVPatPost cfg dataBits witBits s1.mem args s2.mem res) :
    TVPatPost cfg dataBits witBits s0.mem args s2.mem res := by
  rcases hp with ⟨P, jj, tblsPtr, e, cmnPtr, pat, cur, opPtr, hargs, hrest⟩
  exact ⟨P, jj, tblsPtr, e, cmnPtr, pat, cur, opPtr, hargs, fun st hst hsh =>
    hrest st (storedTblsMemOk_frameFalse h01 hst) hsh⟩

theorem tvAE_list1_inj {a b : ℕ} (h : [a] = [b]) : a = b := by injection h

/-- Push local `i` and swap it beneath `fp`, leaving `fp` at top of stack. -/
def tvAE_pushVarSwap {K : ℕ} (i : Fin K) : List MiniInstr :=
  seqMini ((MiniExpr.var i : MiniExpr K).compile 0) [⟨.swap, 0⟩]

theorem tvAE_pushVarSwap_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} (env : Fin K → ℕ) (i : Fin K) (vs cs : List ℕ) :
    MiniExecBlockOk lib (tvAE_pushVarSwap i) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
        s.mem.length + 20 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env [] (env i :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length ≤ s.mem.length + 12)
      (fun _ => 5) := by
  have h1 : MiniExecBlockOk lib ((MiniExpr.var i : MiniExpr K).compile 0) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
        s.mem.length + 20 ≤ cfg.maxMem)
      (fun s s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K env [env i] vs cs ∧
        MemFrame cfg.M (fun _ => False) s s1 ∧ s1.mem.length ≤ s.mem.length + 8)
      (fun _ => 4) :=
    miniExecBlockOk_mono (fun s ⟨hf, hm⟩ => ⟨hf, trivial, hm⟩)
      (fun _ _ _ h => h) (fun _ _ => le_rfl) (miniFrameOk_expr env (.var i) [] vs cs)
  have h2 : MiniExecBlockOk lib [⟨.swap, 0⟩] cfg dataBits witBits
      (fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K env [env i] vs cs ∧
        s1.mem.length + 12 ≤ cfg.maxMem)
      (fun s1 s2 => MiniFrameOk cfg Mut dataBits witBits s2 fp K env [] (env i :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s1 s2 ∧ s2.mem.length ≤ s1.mem.length + 4)
      (fun _ => 1) := by
    intro code _ off ms b rem hc hrel hlen hpc ⟨hf1, hm1⟩ hcont
    exact miniBlockOk_swap (cfg := cfg) (Mut := frameMut Mut fp K) (dataBits := dataBits)
      (witBits := witBits) (a := fp) (b := env i) vs cs
      hc hrel hlen hpc ⟨by simpa using hf1.1, by omega⟩
      fun ms' hpc' ⟨hok', hfr', hml'⟩ => by
        have hMin := cfg.minAddr_ge
        refine hcont ms' hpc' ⟨⟨by simpa using hok', hf1.2.1, le_trans hf1.2.2.1 hfr'.1,
          fun j => (hfr'.2 (fp + j.1) (by have := hf1.2.2.1; omega) (fun h => h)
            (by have := hf1.2.1; omega)).trans (hf1.2.2.2 j)⟩, hfr', by omega⟩
  intro code hext
  exact miniExecBlockOk_seq
    (PostSeq := fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env [] (env i :: vs) cs ∧
      MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length ≤ s.mem.length + 12)
    (BSeq := fun _ => 5)
    h1 h2
    (fun _ _ ⟨_, hm⟩ ⟨hf1, _, hm1⟩ => ⟨hf1, by omega⟩)
    (fun _ _ _ _ ⟨_, hf1, hm1⟩ ⟨hf2, hf12, hm2⟩ =>
      ⟨hf2, memFrame_trans hf1 hf12 (fun _ _ h => h), by omega⟩)
    (fun _ _ => by omega) (fun _ _ _ _ => le_rfl) hext

/-- Return four local variables `[i0, i1, i2, i3]` and drop `fp`. -/
def tvAE_return4Vars {K : ℕ} (i0 i1 i2 i3 : Fin K) : List MiniInstr :=
  seqMini (tvAE_pushVarSwap i3)
    (seqMini (tvAE_pushVarSwap i2)
      (seqMini (tvAE_pushVarSwap i1)
        (seqMini ((MiniExpr.var i0 : MiniExpr K).compile 0) freeFrameProg)))

theorem tvAE_return4Vars_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {P : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    (i0 i1 i2 i3 : Fin K) (hSubMut : ∀ a, OrigMut a → Mut a)
    (hBound : ∀ a, OrigMut a → cfg.minAddr ≤ a ∧ a < fp)
    (hP : ∀ s, P s → FrameInv cfg Mut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      s.mem.length + 60 ≤ cfg.maxMem) :
    MiniExecBlockOk lib (tvAE_return4Vars i0 i1 i2 i3) cfg dataBits witBits P
      (fun s s' => let env := envOf s
        MiniMachineOk cfg OrigMut dataBits witBits s'
          ([env i0, env i1, env i2, env i3] ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s' ∧
        MemFrame cfg.M (fun _ => False) s s' ∧
        s'.mem.length ≤ s0.mem.length + Δ + 48 ∧
        s'.mem.length + 4 ≤ cfg.maxMem)
      (fun _ => 21) := by
  intro code hext off ms b rem hc hrel hlen hpc hp hcont
  obtain ⟨⟨hf0, hfr0, hml0⟩, hmm⟩ := hP ms hp
  let env := envOf ms
  let v3 := env i3 :: vs
  let v2 := env i2 :: v3
  let v1 := env i1 :: v2
  let QEnd : ℕ → MiniState → MiniState → Prop := fun d s s' =>
    MiniMachineOk cfg OrigMut dataBits witBits s' (env i0 :: v1) cs ∧
    MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length ≤ s.mem.length + d
  have s3 : MiniExecBlockOk lib (tvAE_pushVarSwap i3) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
        s.mem.length + 20 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env [] v3 cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length ≤ s.mem.length + 12) (fun _ => 5) :=
    tvAE_pushVarSwap_ok env i3 vs cs
  have s2 : MiniExecBlockOk lib (tvAE_pushVarSwap i2) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [] v3 cs ∧
        s.mem.length + 20 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env [] v2 cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length ≤ s.mem.length + 12) (fun _ => 5) :=
    tvAE_pushVarSwap_ok env i2 v3 cs
  have s1 : MiniExecBlockOk lib (tvAE_pushVarSwap i1) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [] v2 cs ∧
        s.mem.length + 20 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env [] v1 cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length ≤ s.mem.length + 12) (fun _ => 5) :=
    tvAE_pushVarSwap_ok env i1 v2 cs
  have s0e : MiniExecBlockOk lib ((MiniExpr.var i0 : MiniExpr K).compile 0) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [] v1 cs ∧
        s.mem.length + 20 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env [env i0] v1 cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length ≤ s.mem.length + 8)
      (fun _ => 4) :=
    miniExecBlockOk_mono (fun s ⟨hf, hm⟩ => ⟨hf, trivial, hm⟩)
      (fun _ _ _ h => h) (fun _ _ => le_rfl) (miniFrameOk_expr env (.var i0) [] v1 cs)
  have sfr : MiniExecBlockOk lib freeFrameProg cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [env i0] v1 cs ∧
        s.mem.length + 8 ≤ cfg.maxMem)
      (fun s s' => MiniMachineOk cfg OrigMut dataBits witBits s' (env i0 :: v1) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 4) (fun _ => 2) :=
    miniExecBlockOk_of_blockOk (miniFrameOk_freeFrame_shrink env (env i0) v1 cs hSubMut hBound)
  have h12 : MiniExecBlockOk lib (seqMini ((MiniExpr.var i0 : MiniExpr K).compile 0) freeFrameProg)
      cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [] v1 cs ∧
        s.mem.length + 20 ≤ cfg.maxMem) (QEnd 12) (fun _ => 6) :=
    miniExecBlockOk_seq (PostSeq := QEnd 12) (BSeq := fun _ => 6) s0e sfr
      (fun _ _ ⟨_, hm⟩ ⟨hf, _, hm'⟩ => ⟨hf, by omega⟩)
      (fun _ _ _ _ ⟨_, hf1, hm1⟩ ⟨hok, hf2, hm2⟩ =>
        ⟨hok, memFrame_trans hf1 hf2 (fun _ _ h => h), by omega⟩)
      (fun _ _ => by omega) (fun _ _ _ _ => le_rfl)
  have h3 : MiniExecBlockOk lib _ cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [] v2 cs ∧
        s.mem.length + 32 ≤ cfg.maxMem) (QEnd 24) (fun _ => 11) :=
    miniExecBlockOk_seq (PostSeq := QEnd 24) (BSeq := fun _ => 11)
      (miniExecBlockOk_mono (fun s ⟨hf, hm⟩ => ⟨hf, by omega⟩) (fun _ _ _ h => h)
        (fun _ _ => le_rfl) s1) h12
      (fun _ _ ⟨_, hm⟩ ⟨hf, _, hm'⟩ => ⟨hf, by omega⟩)
      (fun _ _ _ _ ⟨_, hf1, hm1⟩ ⟨hok, hf2, hm2⟩ =>
        ⟨hok, memFrame_trans hf1 hf2 (fun _ _ h => h), by omega⟩)
      (fun _ _ => by omega) (fun _ _ _ _ => le_rfl)
  have h4 : MiniExecBlockOk lib _ cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [] v3 cs ∧
        s.mem.length + 44 ≤ cfg.maxMem) (QEnd 36) (fun _ => 16) :=
    miniExecBlockOk_seq (PostSeq := QEnd 36) (BSeq := fun _ => 16)
      (miniExecBlockOk_mono (fun s ⟨hf, hm⟩ => ⟨hf, by omega⟩) (fun _ _ _ h => h)
        (fun _ _ => le_rfl) s2) h3
      (fun _ _ ⟨_, hm⟩ ⟨hf, _, hm'⟩ => ⟨hf, by omega⟩)
      (fun _ _ _ _ ⟨_, hf1, hm1⟩ ⟨hok, hf2, hm2⟩ =>
        ⟨hok, memFrame_trans hf1 hf2 (fun _ _ h => h), by omega⟩)
      (fun _ _ => by omega) (fun _ _ _ _ => le_rfl)
  have h5 : MiniExecBlockOk lib (tvAE_return4Vars i0 i1 i2 i3) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
        s.mem.length + 56 ≤ cfg.maxMem) (QEnd 48) (fun _ => 21) :=
    miniExecBlockOk_seq (PostSeq := QEnd 48) (BSeq := fun _ => 21)
      (miniExecBlockOk_mono (fun s ⟨hf, hm⟩ => ⟨hf, by omega⟩) (fun _ _ _ h => h)
        (fun _ _ => le_rfl) s3) h4
      (fun _ _ ⟨_, hm⟩ ⟨hf, _, hm'⟩ => ⟨hf, by omega⟩)
      (fun _ _ _ _ ⟨_, hf1, hm1⟩ ⟨hok, hf2, hm2⟩ =>
        ⟨hok, memFrame_trans hf1 hf2 (fun _ _ h => h), by omega⟩)
      (fun _ _ => by omega) (fun _ _ _ _ => le_rfl)
  exact h5 hext hc hrel hlen hpc ⟨hf0, by omega⟩ fun ms' hpc' ⟨hok, hfr, hml⟩ =>
    hcont ms' hpc' ⟨by simpa [v1, v2, v3, env] using hok,
      memFrame_false_to_frameMut hfr0 hfr, hfr, by omega, by omega⟩

/-- Call `entryOff` with `argEs` and pop three return values into `i0, i1, i2`. -/
def tvAE_callSet3 {K : ℕ} (entryOff : ℕ) (argEs : List (MiniExpr K))
    (i0 i1 i2 : Fin K) : List MiniInstr :=
  seqMini (compileArgs 0 argEs)
    (seqMini [⟨.call, entryOff⟩]
      (seqMini (setLocalProg 2 i0.1)
        (seqMini (setLocalProg 1 i1.1) (setLocalProg 0 i2.1))))

theorem tvAE_callSet3_ok {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {MemExtra TimeCost : List ℕ → ℕ}
    (hSub : MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem PostMem MemExtra TimeCost)
    (hPreFrame : ∀ (m0 m1 : MiniState) a, MemFrame cfg.M (fun _ => False) m0 m1 →
      PreMem m0.mem a → PreMem m1.mem a)
    (hPostFrame : ∀ (m0 m1 m2 : MiniState) a res,
      MemFrame cfg.M (fun _ => False) m0 m1 →
      PostMem m1.mem a m2.mem res → PostMem m0.mem a m2.mem res)
    (hPostSet : ∀ (m0 m1 m2 : MiniState) a res,
      PostMem m0.mem a m1.mem res → PostMem m0.mem a m2.mem res)
    (hResThree : ∀ m0 args m1 res, PreMem m0 args → PostMem m0 args m1 res →
      ∃ r0 r1 r2, res = [r0, r1, r2])
    {i0 i1 i2 : Fin K} {argEs : List (MiniExpr K)} {P Q : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ maxExtra maxTime : ℕ}
    (hP : ∀ s, P s →
      let args := evalArgs cfg witBits s.mem (envOf s) argEs
      FrameInv cfg Mut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      argsSafe cfg witBits s.mem (envOf s) argEs ∧
      PreMem s.mem args ∧ MemExtra args ≤ maxExtra ∧ TimeCost args ≤ maxTime ∧
      s.mem.length + argsMemCost argEs + maxExtra + 46 ≤ cfg.maxMem)
    (hQ : ∀ s s' r0 r1 r2, P s →
      let args := evalArgs cfg witBits s.mem (envOf s) argEs
      let env' := Function.update (Function.update (Function.update (envOf s) i0 r0) i1 r1) i2 r2
      FrameInv cfg Mut dataBits witBits fp K s0 env' vs cs
        (Δ + argsMemCost argEs + maxExtra + 32) s' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
      PostMem s.mem args s'.mem [r0, r1, r2] → Q s') :
    MiniStateOk lib (tvAE_callSet3 entryOff argEs i0 i1 i2) cfg dataBits witBits
      P Q (argsTimeCost argEs + maxTime + 17) := by
  intro code hext off ms b rem hc hrel hlen hpc hp hcont
  obtain ⟨⟨hf0, hfr0, hml0⟩, has, hpre, hex, htm, hmm⟩ := hP ms hp
  let env := envOf ms
  let args := evalArgs cfg witBits ms.mem env argEs
  change PreMem ms.mem args at hpre
  change MemExtra args ≤ maxExtra at hex
  change TimeCost args ≤ maxTime at htm
  let hP' := fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K env args vs cs ∧
    MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + argsMemCost argEs
  let hP2 : MiniState → Prop := fun s2 => ∃ r0 r1 r2,
    MiniFrameOk cfg Mut dataBits witBits s2 fp K env [r0, r1, r2] vs cs ∧
    MemFrame cfg.M (fun _ => False) ms s2 ∧
    s2.mem.length ≤ ms.mem.length + argsMemCost argEs + maxExtra + 2 ∧
    PostMem ms.mem args s2.mem [r0, r1, r2]
  have hArgs : MiniExecBlockOk lib (compileArgs 0 argEs) cfg dataBits witBits
      (fun s => s = ms) (fun _ s1 => hP' s1) (fun _ => argsTimeCost argEs) :=
    miniExecBlockOk_mono (fun s hs => by rw [hs]; exact ⟨hf0, has, by omega⟩)
      (fun s s1 hs ⟨hf1, hfr1, hml1⟩ => by
        rw [hs] at hf1 hfr1 hml1; exact ⟨by simpa using hf1, hfr1, hml1⟩)
      (fun _ _ => le_rfl)
      (miniFrameOk_compileArgs (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) env argEs [] vs cs)
  have hCall : MiniExecBlockOk lib [⟨.call, entryOff⟩] cfg dataBits witBits
      hP' (fun _ s2 => hP2 s2) (fun _ => TimeCost args + 2) :=
    miniExecBlockOk_mono
      (fun s1 ⟨hf1, hfr1, hml1⟩ =>
        ⟨by simpa using hf1, hPreFrame ms s1 args hfr1 hpre, by omega⟩)
      (fun s1 s2 ⟨_, hfr1, hml1⟩ ⟨res, hf2, hfr2, hml2, hp2⟩ => by
        have hp' := hPostFrame ms s1 s2 args res hfr1 hp2
        obtain ⟨r0, r1, r2, rfl⟩ := hResThree ms.mem args s2.mem res hpre hp'
        exact ⟨r0, r1, r2, by simpa using hf2, memFrame_trans hfr1 hfr2 (fun _ _ h => h),
          by omega, hp'⟩)
      (fun _ _ => le_rfl)
      (miniFrameOk_call (cfg := cfg) (Mut := Mut) (fp := fp) hSub
        (fun m a _ _ pc0 _ hm => hPreFrame m _ a (tvAE_memFrame_callPush cfg.M (pc0 + 1) m) hm)
        (fun m0 m1 m2 a res h01 _ hp => hPostFrame m0 m1 m2 a res h01 hp) env args [] vs cs)
  have hSets : MiniExecBlockOk lib
      (seqMini (setLocalProg 2 i0.1) (seqMini (setLocalProg 1 i1.1) (setLocalProg 0 i2.1)))
      cfg dataBits witBits hP2 (fun _ s' => Q s') (fun _ => 15) := by
    intro c' he' off' s2 b' rem' hc' hrel' hlen' hpc' ⟨r0, r1, r2, hf2, hfr2, hml2, hp2⟩ hct'
    let e1 := Function.update env i0 r0
    let e2 := Function.update e1 i1 r1
    let e3 := Function.update e2 i2 r2
    let QSet : ℕ → MiniState → MiniState → Prop := fun d s s' =>
      MiniFrameOk cfg Mut dataBits witBits s' fp K e3 [] vs cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧ s'.mem.length ≤ s.mem.length + d
    have p0 : MiniExecBlockOk lib (setLocalProg 2 i0.1) cfg dataBits witBits
        (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [r0, r1, r2] vs cs ∧
          s.mem.length + 14 ≤ cfg.maxMem)
        (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K e1 [r1, r2] vs cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
          s'.mem.length = s.mem.length + 10) (fun _ => 5) :=
      miniFrameOk_setLocal env i0 (v := r0) [r1, r2] vs cs
    have p1 : MiniExecBlockOk lib (setLocalProg 1 i1.1) cfg dataBits witBits
        (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K e1 [r1, r2] vs cs ∧
          s.mem.length + 14 ≤ cfg.maxMem)
        (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K e2 [r2] vs cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
          s'.mem.length = s.mem.length + 10) (fun _ => 5) :=
      miniFrameOk_setLocal e1 i1 (v := r1) [r2] vs cs
    have p2 : MiniExecBlockOk lib (setLocalProg 0 i2.1) cfg dataBits witBits
        (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K e2 [r2] vs cs ∧
          s.mem.length + 14 ≤ cfg.maxMem)
        (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K e3 [] vs cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
          s'.mem.length = s.mem.length + 10) (fun _ => 5) :=
      miniFrameOk_setLocal e2 i2 (v := r2) [] vs cs
    have p12 : MiniExecBlockOk lib _ cfg dataBits witBits
        (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K e1 [r1, r2] vs cs ∧
          s.mem.length + 24 ≤ cfg.maxMem) (QSet 20) (fun _ => 10) :=
      miniExecBlockOk_seq (PostSeq := QSet 20) (BSeq := fun _ => 10)
        (miniExecBlockOk_mono (fun s ⟨hf, hm⟩ => ⟨hf, by omega⟩) (fun _ _ _ h => h)
          (fun _ _ => le_rfl) p1) p2
        (fun _ _ ⟨_, hm⟩ ⟨hf, _, hm'⟩ => ⟨hf, by omega⟩)
        (fun _ _ _ _ ⟨_, hf1, hm1⟩ ⟨hf2, hf12, hm2⟩ =>
          ⟨hf2, memFrame_frameMut_trans hf1 hf12, by omega⟩)
        (fun _ _ => by omega) (fun _ _ _ _ => le_rfl)
    have p012 : MiniExecBlockOk lib
        (seqMini (setLocalProg 2 i0.1) (seqMini (setLocalProg 1 i1.1) (setLocalProg 0 i2.1)))
        cfg dataBits witBits
        (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [r0, r1, r2] vs cs ∧
          s.mem.length + 34 ≤ cfg.maxMem) (QSet 30) (fun _ => 15) :=
      miniExecBlockOk_seq (PostSeq := QSet 30) (BSeq := fun _ => 15)
        (miniExecBlockOk_mono (fun s ⟨hf, hm⟩ => ⟨hf, by omega⟩) (fun _ _ _ h => h)
          (fun _ _ => le_rfl) p0) p12
        (fun _ _ ⟨_, hm⟩ ⟨hf, _, hm'⟩ => ⟨hf, by omega⟩)
        (fun _ _ _ _ ⟨_, hf1, hm1⟩ ⟨hf2, hf12, hm2⟩ =>
          ⟨hf2, memFrame_frameMut_trans hf1 hf12, by omega⟩)
        (fun _ _ => by omega) (fun _ _ _ _ => le_rfl)
    exact p012 he' hc' hrel' hlen' hpc' ⟨hf2, by omega⟩ fun s' hpc'' ⟨hf', hfr', hml'⟩ => by
      have hfm : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) ms s' :=
        memFrame_frameMut_trans (memFrame_false_to_frameMut (memFrame_refl _ _ ms) hfr2) hfr'
      exact hct' s' hpc'' (hQ ms s' r0 r1 r2 hp
        ⟨hf', memFrame_frameMut_trans hfr0 hfm, by omega⟩ hfm (hPostSet ms s2 s' args _ hp2))
  have hCS : MiniExecBlockOk lib _ cfg dataBits witBits
      hP' (fun _ s' => Q s') (fun _ => TimeCost args + 17) :=
    miniExecBlockOk_seq (PostSeq := fun _ s' => Q s') (BSeq := fun _ => TimeCost args + 17)
      hCall hSets (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun _ _ => by omega) (fun _ _ _ _ => le_rfl)
  refine miniHaltsWith_mono (by dsimp only; omega)
    (miniExecBlockOk_seq (PostSeq := fun _ s' => Q s')
      (BSeq := fun _ => argsTimeCost argEs + (TimeCost args + 17))
      hArgs hCS (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun _ _ => by omega) (fun _ _ _ _ => le_rfl)
      hext hc hrel hlen hpc rfl hcont)

end FrameHelpers

/-! ## Strengthened `MiniSubSpec` for `findCommonRowsCode` (exposing `cmnPtr` bounds) -/

section FcrStrong

/-- Precondition of `findCommonRowsCode` (matching `CmnSpecs.specFindCommonRows`). -/
def tvAE_FcrPre (cfg : MiniCfg) (_m0 args : List ℕ) : Prop :=
  ∃ irredQ logQ a poly1 poly2, args = [irredQ, logQ, a, poly1, poly2] ∧
    2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ a ≤ 2 ^ logQ ∧
    2 * logQ + 1 < cfg.W ∧ poly1 < 2 ^ cfg.W ∧ poly2 < 2 ^ cfg.W

/-- Strengthened postcondition of `findCommonRowsCode`: adds `m0.length ≤ cmnPtr` and
`cmnPtr + 32 ≤ m'.length` so callers can safely read `mem[cmnPtr .. cmnPtr + 32)`. -/
def tvAE_FcrPost (_cfg : MiniCfg) (m0 args m' res : List ℕ) : Prop :=
  ∃ irredQ logQ a poly1 poly2 cmnPtr,
    args = [irredQ, logQ, a, poly1, poly2] ∧ res = [cmnPtr] ∧
    m0.length ≤ cmnPtr ∧ cmnPtr + 32 ≤ m'.length ∧
    let cmn := findCommonRows irredQ logQ a poly1 poly2
    let cnt := m'.getD cmnPtr 0
    (cmn.length > 30 → 30 < cnt) ∧
    (cmn.length ≤ 30 → cnt = cmn.length ∧
      ∀ j (hj : j < cmn.length), m'.getD (cmnPtr + 1 + j) 0 = (cmn[j]'hj).val)

private theorem tvAE_fcrEnv_upd (i : Fin 10) (irredQ logQ a p1 p2 cnt ptr r c1 c2 v : ℕ) :
    Function.update (fcrEnv irredQ logQ a p1 p2 cnt ptr r c1 c2) (5 : Fin 10) v =
      fcrEnv irredQ logQ a p1 p2 v ptr r c1 c2 ∧
    Function.update (fcrEnv irredQ logQ a p1 p2 cnt ptr r c1 c2) (6 : Fin 10) v =
      fcrEnv irredQ logQ a p1 p2 cnt v r c1 c2 ∧
    Function.update (fcrEnv irredQ logQ a p1 p2 cnt ptr r c1 c2) (7 : Fin 10) v =
      fcrEnv irredQ logQ a p1 p2 cnt ptr v c1 c2 ∧
    Function.update (fcrEnv irredQ logQ a p1 p2 cnt ptr r c1 c2) (8 : Fin 10) v =
      fcrEnv irredQ logQ a p1 p2 cnt ptr r v c2 ∧
    Function.update (fcrEnv irredQ logQ a p1 p2 cnt ptr r c1 c2) (9 : Fin 10) v =
      fcrEnv irredQ logQ a p1 p2 cnt ptr r c1 v := by
  let _ := i
  exact ⟨by funext j; fin_cases j <;> rfl, by funext j; fin_cases j <;> rfl,
    by funext j; fin_cases j <;> rfl, by funext j; fin_cases j <;> rfl,
    by funext j; fin_cases j <;> rfl⟩

private theorem tvAE_fcrStepMem_eq (logQ : ℕ) :
    fcrStepMem logQ = 2 * (32 + (7 + 4 + 14 * 4 + evalDeg30Mem logQ) + 12) + 180 := rfl

private theorem tvAE_fcrStepTime_eq (logQ : ℕ) :
    fcrStepTime logQ = 2 * (16 + (2 + 6 * 4 + evalDeg30Time logQ) + 7) + 90 := rfl

private theorem tvAE_fcrCond_mc : fcrCond.memCost = 56 := rfl
private theorem tvAE_fcrCond_tc : fcrCond.timeCost = 28 := rfl

/-- Bundled fixed state of one `findCommonRowsCode` call. -/
private structure TvAEFcrCtx where
  cfg : MiniCfg
  Mut : ℕ → Prop
  dataBits : ℕ → Bool
  witBits : ℕ → Bool
  fp : ℕ
  orig : MiniState
  s0 : MiniState
  vs : List ℕ
  cs : List ℕ
  irredQ : ℕ
  logQ : ℕ
  a : ℕ
  p1 : ℕ
  p2 : ℕ
  cmnPtr : ℕ

private def TvAEFcrCtx.Mut' (c : TvAEFcrCtx) : ℕ → Prop :=
  fun x => c.Mut x ∨ (c.cmnPtr ≤ x ∧ x < c.cmnPtr + 32)

private def TvAEFcrCtx.pref (c : TvAEFcrCtx) (r : ℕ) : List ℕ :=
  cmnNatPref c.irredQ c.logQ c.p1 c.p2 r

private def TvAEFcrCtx.bud (c : TvAEFcrCtx) : ℕ := fcrBodyMem c.a c.logQ

private def TvAEFcrCtx.entries (c : TvAEFcrCtx) (mem : List ℕ) (cnt r : ℕ) : Prop :=
  ∀ j, j < cnt → mem.getD (c.cmnPtr + 1 + j) 0 = (c.pref r).getD j 0

private def TvAEFcrCtx.FI (c : TvAEFcrCtx) (cnt r c1 c2 Δ : ℕ) (s : MiniState) : Prop :=
  FrameInv c.cfg c.Mut' c.dataBits c.witBits c.fp 10 c.s0
    (fcrEnv c.irredQ c.logQ c.a c.p1 c.p2 cnt c.cmnPtr r c1 c2) c.vs c.cs Δ s

private structure TvAEFcrOk (c : TvAEFcrCtx) : Prop where
  hiqLo : 2 ^ c.logQ ≤ c.irredQ
  hiqHi : c.irredQ < 2 ^ (c.logQ + 1)
  haQ : c.a ≤ 2 ^ c.logQ
  h2W : 2 * c.logQ + 1 < c.cfg.W
  hp1W : c.p1 < 2 ^ c.cfg.W
  hp2W : c.p2 < 2 ^ c.cfg.W
  hfpMin : c.cfg.minAddr ≤ c.fp
  hfpOrig : c.orig.mem.length + 2 = c.fp
  hfpS0 : c.fp + 10 ≤ c.s0.mem.length
  hMutB : ∀ x, c.Mut x → c.cfg.minAddr ≤ x ∧ x < c.fp
  hfr0 : MemFrame c.cfg.M (fun _ => False) c.orig c.s0
  hcmnS0 : c.s0.mem.length ≤ c.cmnPtr
  hmax : c.s0.mem.length + c.bud ≤ c.cfg.maxMem

private theorem tvAE_fcr_entries_frame {c : TvAEFcrCtx} (hc : TvAEFcrOk c)
    {cnt cnt' r r' c1 c2 Δ : ℕ} {s s' : MiniState} (hf : c.FI cnt' r' c1 c2 Δ s) (hcnt : cnt ≤ 31)
    (hfr : MemFrame c.cfg.M (fun x => c.fp ≤ x ∧ x < c.fp + 10) s s')
    (he : c.entries s.mem cnt r) : c.entries s'.mem cnt r := fun j hj => by
  rw [← he j hj]
  have hlt : c.cmnPtr + 1 + j < s.mem.length :=
    (hf.1.1.hMutBound _ (Or.inl (Or.inr ⟨by omega, by omega⟩))).2
  have hMin := c.cfg.minAddr_ge
  exact tvAE_getD_of_memFrame hfr hlt (by have := hc.hfpS0; have := hc.hcmnS0; omega)
    (by have := hc.hfpMin; have := hc.hfpS0; have := hc.hcmnS0; omega)

private theorem tvAE_fcr_entries_false {c : TvAEFcrCtx} (hc : TvAEFcrOk c)
    {cnt cnt' r r' c1 c2 Δ : ℕ} {s s' : MiniState} (hf : c.FI cnt' r' c1 c2 Δ s) (hcnt : cnt ≤ 31)
    (hfr : MemFrame c.cfg.M (fun _ => False) s s')
    (he : c.entries s.mem cnt r) : c.entries s'.mem cnt r :=
  tvAE_fcr_entries_frame hc hf hcnt (memFrame_false_to_frameMut (memFrame_refl _ _ s) hfr) he

private theorem tvAE_fcr_match_ok {lib : List MiniInstr} (c : TvAEFcrCtx) (hc : TvAEFcrOk c)
    (hne : c.p1 ≠ c.p2) (r0 : ℕ) (hr0 : r0 < c.a) :
    let v1 := evalDeg30Addr c.irredQ c.logQ c.p1 r0
    let v2 := evalDeg30Addr c.irredQ c.logQ c.p2 r0
    let Δ2 := 50 + r0 * fcrStepMem c.logQ + 56 + 2 * (32 + (67 + evalDeg30Mem c.logQ) + 12)
    let Mid2 : MiniState → Prop := fun s => ∃ cnt, cnt < 31 ∧
      c.entries s.mem cnt r0 ∧ cnt = (c.pref r0).length ∧ c.FI cnt r0 v1 v2 Δ2 s
    let Mid3 : MiniState → Prop := fun s => ∃ cnt', cnt' ≤ 31 ∧
      (cnt' = 31 → 31 ≤ (c.pref (r0 + 1)).length) ∧
      (cnt' < 31 → cnt' = (c.pref (r0 + 1)).length) ∧
      c.entries s.mem cnt' (r0 + 1) ∧ c.FI cnt' r0 v1 v2 (Δ2 + 70) s
    let storeAddr : MiniExpr 10 := .bin .add (.var 6) (.bin .add (.const 1) (.var 5))
    let onMatch := seqMini
      (seqMini (storeAddr.compile 0)
        (seqMini ((MiniExpr.var 7 : MiniExpr 10).compile 1) [⟨.store, 0⟩]))
      (seqMini ((MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 10).compile 0) (setLocalProg 0 5))
    MiniStateOk lib (seqMini ((MiniExpr.bin .eq (.var 8) (.var 9) : MiniExpr 10).compile 0)
      (ifJzMini [] onMatch)) c.cfg c.dataBits c.witBits Mid2 Mid3 60 := by
  intro v1 v2 Δ2 Mid2 Mid3 storeAddr onMatch
  have h1W : 1 < 2 ^ c.cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) c.cfg.hW5)
  have h32W : 32 ≤ 2 ^ c.cfg.W :=
    show 2 ^ 5 ≤ 2 ^ c.cfg.W from Nat.pow_le_pow_right (by decide) c.cfg.hW5
  have hstep : 50 + r0 * fcrStepMem c.logQ + fcrStepMem c.logQ + 140 ≤ c.bud := by
    have hmul : (r0 + 1) * fcrStepMem c.logQ ≤ (c.a + 1) * fcrStepMem c.logQ :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    unfold TvAEFcrCtx.bud fcrBodyMem; omega
  have hΔ2 : Δ2 + 120 ≤ 50 + r0 * fcrStepMem c.logQ + fcrStepMem c.logQ := by
    dsimp only [Δ2]; rw [tvAE_fcrStepMem_eq]; omega
  let eqE : MiniExpr 10 := .bin .eq (.var 8) (.var 9)
  let incCntE : MiniExpr 10 := .bin .add (.var 5) (.const 1)
  have hThen : MiniStateOk lib [] c.cfg c.dataBits c.witBits
      (fun s => ∃ sm, Mid2 sm ∧ eqE.eval c.cfg c.witBits sm.mem (readEnv c.fp 10 sm) = 0 ∧
        MiniFrameOk c.cfg c.Mut' c.dataBits c.witBits s c.fp 10 (readEnv c.fp 10 sm) [] c.vs c.cs ∧
        MemFrame c.cfg.M (fun _ => False) sm s ∧ s.mem.length ≤ sm.mem.length + eqE.memCost)
      Mid3 0 :=
    miniStateOk_mono (fun s ⟨sm, ⟨cnt, hcnt, hent, hlen, hf⟩, hev, hfs, hfr, hml⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1] at hev hfs
      have hneV : v1 ≠ v2 := fun h => by
        dsimp only [eqE, MiniExpr.eval, miniBinEval, fcrEnv] at hev; simp [h] at hev
      have hps : c.pref (r0 + 1) = c.pref r0 := by
        dsimp only [TvAEFcrCtx.pref]; rw [cmnNatPref_succ _ _ _ _ r0 hne]; simp [hneV, v1, v2]
      exact ⟨cnt, by omega, (fun h => absurd h (by omega)), (fun _ => by rw [hps]; exact hlen),
        fun j hj => by rw [hps]; exact tvAE_fcr_entries_false hc hf (by omega) hfr hent j hj,
        ⟨hfs, memFrame_false_to_frameMut hf.2.1 hfr, by
          have := hf.2.2; have : eqE.memCost = 18 := rfl; omega⟩⟩)
      (fun _ h => h) le_rfl miniStateOk_nil
  let MidSt : MiniState → Prop := fun s => ∃ cnt, cnt < 31 ∧ v1 = v2 ∧
    c.entries s.mem (cnt + 1) (r0 + 1) ∧ cnt + 1 = (c.pref (r0 + 1)).length ∧
    c.FI cnt r0 v1 v2 (Δ2 + 48) s
  have hSt : MiniStateOk lib
      (seqMini (storeAddr.compile 0)
        (seqMini ((MiniExpr.var 7 : MiniExpr 10).compile 1) [⟨.store, 0⟩]))
      c.cfg c.dataBits c.witBits
      (fun s => ∃ cnt, cnt < 31 ∧ v1 = v2 ∧ c.entries s.mem cnt r0 ∧ cnt = (c.pref r0).length ∧
        c.FI cnt r0 v1 v2 (Δ2 + 18) s) MidSt 16 :=
    FieldSubroutines.miniStateOk_store (addrE := storeAddr) (valE := .var 7)
      (envOf := readEnv c.fp 10)
      (fun s ⟨cnt, hcnt, _, _, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hlt : c.cmnPtr + 1 + cnt < s.mem.length :=
          (hf.1.1.hMutBound _ (Or.inl (Or.inr ⟨by omega, by omega⟩))).2
        have hW : c.cmnPtr + (1 + cnt) < 2 ^ c.cfg.W :=
          lt_trans (by have := hf.2.2; have := hc.hmax; omega) c.cfg.hMaxW
        have hma : storeAddr.memCost = 22 := rfl
        have hmv : (MiniExpr.var 7 : MiniExpr 10).memCost = 8 := rfl
        have hevA : storeAddr.eval c.cfg c.witBits s.mem
            (fcrEnv c.irredQ c.logQ c.a c.p1 c.p2 cnt c.cmnPtr r0 v1 v2) =
            c.cmnPtr + (1 + cnt) := rfl
        have hfpS0 := hc.hfpS0; have hcmnS0 := hc.hcmnS0; have hml := hf.2.2; have hmx := hc.hmax
        refine ⟨hf, ⟨isMiniBinOp_add, trivial,
          ⟨isMiniBinOp_add, h1W, trivial, by change 1 + cnt < 2 ^ c.cfg.W; omega⟩, hW⟩,
          trivial, by omega, ?_, ?_, ?_, ?_⟩ <;> rw [hevA]
        · exact Or.inr ⟨by omega, by omega⟩
        · omega
        · omega
        · omega)
      (fun s s' ⟨cnt, hcnt, heqV, hent, hlen, hf⟩ hf' hml' hpres hset => by
        rw [miniFrameOk_readEnv_eq hf.1] at hf' hpres hset
        have hma : storeAddr.memCost = 22 := rfl
        have hmv : (MiniExpr.var 7 : MiniExpr 10).memCost = 8 := rfl
        have hevA : storeAddr.eval c.cfg c.witBits s.mem
            (fcrEnv c.irredQ c.logQ c.a c.p1 c.p2 cnt c.cmnPtr r0 v1 v2) =
            c.cmnPtr + (1 + cnt) := rfl
        have hevV : (MiniExpr.var 7 : MiniExpr 10).eval c.cfg c.witBits s.mem
            (fcrEnv c.irredQ c.logQ c.a c.p1 c.p2 cnt c.cmnPtr r0 v1 v2) = r0 := rfl
        rw [hevA] at hpres hset; rw [hevV] at hset
        have hps : c.pref (r0 + 1) = c.pref r0 ++ [r0] := by
          dsimp only [TvAEFcrCtx.pref]; rw [cmnNatPref_succ _ _ _ _ r0 hne]; simp [heqV, v1, v2]
        refine ⟨cnt, hcnt, heqV, fun j hj => ?_, by rw [hps, List.length_append]; simp [hlen],
          ⟨hf'.1, hf'.2.1, by have := hf.2.2; omega⟩⟩
        rw [hps, List.getD_eq_getElem?_getD]
        by_cases hjc : j < cnt
        · have hlt : c.cmnPtr + 1 + j < s.mem.length :=
            (hf.1.1.hMutBound _ (Or.inl (Or.inr ⟨by omega, by omega⟩))).2
          have hMin := c.cfg.minAddr_ge
          rw [List.getD_eq_getElem?_getD,
            hpres _ hlt (by omega)
              (by have := hc.hfpMin; have := hc.hfpS0; have := hc.hcmnS0; omega),
            ← List.getD_eq_getElem?_getD, hent j hjc, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
        · obtain rfl : j = cnt := by omega
          rw [show c.cmnPtr + (1 + j) = c.cmnPtr + 1 + j by omega] at hset
          rw [List.getD_eq_getElem?_getD, hset, List.getElem?_append_right (by omega), ← hlen,
            Nat.sub_self]; rfl)
  have hInc : MiniStateOk lib (seqMini (incCntE.compile 0) (setLocalProg 0 5))
      c.cfg c.dataBits c.witBits MidSt Mid3 11 :=
    miniStateOk_setVar (i := 5) (e := incCntE) (envOf := readEnv c.fp 10)
      (fun s ⟨cnt, hcnt, _, _, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmc : incCntE.memCost = 12 := rfl
        have hml := hf.2.2; have hmx := hc.hmax
        exact ⟨hf, ⟨isMiniBinOp_add, trivial, h1W, by change cnt + 1 < 2 ^ c.cfg.W; omega⟩,
          by omega⟩)
      (fun s s' ⟨cnt, hcnt, _, hent, hlen, hf⟩ hf' hfr' => by
        rw [miniFrameOk_readEnv_eq hf.1, (tvAE_fcrEnv_upd 0 _ _ _ _ _ _ _ _ _ _ _).1] at hf'
        have hmc : incCntE.memCost = 12 := rfl
        have hev : incCntE.eval c.cfg c.witBits s.mem
            (fcrEnv c.irredQ c.logQ c.a c.p1 c.p2 cnt c.cmnPtr r0 v1 v2) = cnt + 1 := rfl
        rw [hev] at hf'
        exact ⟨cnt + 1, by omega, fun h => by omega, fun _ => hlen,
          tvAE_fcr_entries_frame hc hf (by omega) hfr' hent,
          ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩⟩)
  have hElse : MiniStateOk lib onMatch c.cfg c.dataBits c.witBits
      (fun s => ∃ sm, Mid2 sm ∧ eqE.eval c.cfg c.witBits sm.mem (readEnv c.fp 10 sm) ≠ 0 ∧
        MiniFrameOk c.cfg c.Mut' c.dataBits c.witBits s c.fp 10 (readEnv c.fp 10 sm) [] c.vs c.cs ∧
        MemFrame c.cfg.M (fun _ => False) sm s ∧ s.mem.length ≤ sm.mem.length + eqE.memCost)
      Mid3 40 :=
    miniStateOk_mono (fun s ⟨sm, ⟨cnt, hcnt, hent, hlen, hf⟩, hev, hfs, hfr, hml⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1] at hev hfs
      have heqV : v1 = v2 := by
        dsimp only [eqE, MiniExpr.eval, miniBinEval, fcrEnv] at hev
        by_cases h : v1 = v2
        · exact h
        · simp [h] at hev
      exact ⟨cnt, hcnt, heqV, tvAE_fcr_entries_false hc hf (by omega) hfr hent, hlen,
        ⟨hfs, memFrame_false_to_frameMut hf.2.1 hfr, by
          have := hf.2.2; have : eqE.memCost = 18 := rfl; omega⟩⟩)
      (fun _ h => h) (by decide) (miniStateOk_seq hSt hInc)
  have hIf0 : MiniStateOk lib (seqMini (eqE.compile 0) (ifJzMini [] onMatch))
      c.cfg c.dataBits c.witBits Mid2 Mid3 (eqE.timeCost + max 0 40 + 2) :=
    miniStateOk_ifExpr (readEnv c.fp 10) eqE c.vs c.cs
      (fun s ⟨_, _, _, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hml := hf.2.2; have hmx := hc.hmax; have : eqE.memCost = 18 := rfl
        exact ⟨hf.1, ⟨isMiniBinOp_eq, trivial, trivial, trivial⟩, by omega⟩)
      hThen hElse
      (fun s ⟨_, _, _, _, _, hf⟩ => ⟨hf.1.1.hLen, by have := hf.2.2; have := hc.hmax; omega⟩)
      (fun s p ⟨a, b, d, e, f, hf⟩ => ⟨a, b, d, e, f, frameInv_with_pc p hf⟩)
  intro code hext
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by have : eqE.timeCost = 9 := rfl; omega) hIf0 hext

private theorem tvAE_fcr_step_ok {lib : List MiniInstr} {evalGFPolyOff evalDeg30Off : ℕ}
    (c : TvAEFcrCtx) (hc : TvAEFcrOk c)
    (hDeg30 : MiniSubSpec (evalDeg30AddrCode evalGFPolyOff) lib evalDeg30Off c.cfg c.dataBits
      c.witBits
      (fun _ args => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        2 ^ lQ ≤ iQ ∧ iQ < 2 ^ (lQ + 1) ∧ r < 2 ^ lQ ∧ 2 * lQ + 1 < c.cfg.W ∧ p < 2 ^ c.cfg.W)
      (fun _ args _ res => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        res = [evalDeg30Addr iQ lQ p r])
      (fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
      (fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0)))
    (hne : c.p1 ≠ c.p2) (r0 : ℕ) (hr0 : r0 < c.a) :
    let Inv : MiniState → Prop := fun s => ∃ r cnt c1 c2, r ≤ c.a ∧ cnt ≤ 31 ∧
      (c.p1 = c.p2 → cnt = 0) ∧ (cnt = 31 → 31 ≤ (c.pref r).length) ∧
      (cnt < 31 → cnt = (c.pref r).length) ∧ c.entries s.mem cnt r ∧
      c.FI cnt r c1 c2 (50 + r * fcrStepMem c.logQ) s
    let BodyPre : MiniState → Prop := fun s => ∃ cnt c1 c2, cnt < 31 ∧
      c.entries s.mem cnt r0 ∧ cnt = (c.pref r0).length ∧
      c.FI cnt r0 c1 c2 (50 + r0 * fcrStepMem c.logQ + 56) s
    MiniStateOk lib (fcrStepBody evalDeg30Off) c.cfg c.dataBits c.witBits
      BodyPre (fun s' => Inv s' ∧ c.a - readEnv c.fp 10 s' 7 < c.a - r0)
      (fcrStepTime c.logQ) := by
  intro Inv BodyPre
  have h1W : 1 < 2 ^ c.cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) c.cfg.hW5)
  have hstep : 50 + r0 * fcrStepMem c.logQ + fcrStepMem c.logQ + 140 ≤ c.bud := by
    have hmul : (r0 + 1) * fcrStepMem c.logQ ≤ (c.a + 1) * fcrStepMem c.logQ :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    unfold TvAEFcrCtx.bud fcrBodyMem; omega
  let mE := 67 + evalDeg30Mem c.logQ
  let tE := 26 + evalDeg30Time c.logQ
  let v1 := evalDeg30Addr c.irredQ c.logQ c.p1 r0
  let v2 := evalDeg30Addr c.irredQ c.logQ c.p2 r0
  let Δ0 := 50 + r0 * fcrStepMem c.logQ
  have hsm : fcrStepMem c.logQ = 2 * (32 + mE + 12) + 180 := tvAE_fcrStepMem_eq c.logQ
  have hst : fcrStepTime c.logQ = 2 * (16 + tE + 7) + 90 := tvAE_fcrStepTime_eq c.logQ
  let Mid1 : MiniState → Prop := fun s => ∃ cnt c2, cnt < 31 ∧ c.entries s.mem cnt r0 ∧
    cnt = (c.pref r0).length ∧ c.FI cnt r0 v1 c2 (Δ0 + 56 + (32 + mE + 12)) s
  let Mid2 : MiniState → Prop := fun s => ∃ cnt, cnt < 31 ∧ c.entries s.mem cnt r0 ∧
    cnt = (c.pref r0).length ∧ c.FI cnt r0 v1 v2 (Δ0 + 56 + 2 * (32 + mE + 12)) s
  let Mid3 : MiniState → Prop := fun s => ∃ cnt', cnt' ≤ 31 ∧
    (cnt' = 31 → 31 ≤ (c.pref (r0 + 1)).length) ∧
    (cnt' < 31 → cnt' = (c.pref (r0 + 1)).length) ∧
    c.entries s.mem cnt' (r0 + 1) ∧ c.FI cnt' r0 v1 v2 (Δ0 + 56 + 2 * (32 + mE + 12) + 70) s
  have hc1 : MiniStateOk lib
      (seqMini (compileArgs 0 ([.var 0, .var 1, .var 3, .var 7] : List (MiniExpr 10)))
        (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 8)))
      c.cfg c.dataBits c.witBits BodyPre Mid1 (16 + tE + 7) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) le_rfl
      (miniStateOk_callSet (Mut := c.Mut') (i := 8) (argEs := [.var 0, .var 1, .var 3, .var 7])
        (envOf := readEnv c.fp 10) (maxExtra := mE) (maxTime := tE) hDeg30
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ ⟨_, _, _, _, _, hr⟩ => by rw [hr]; rfl)
        (fun s ⟨cnt, c1, c2, _, _, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have harg : evalArgs c.cfg c.witBits s.mem
              (fcrEnv c.irredQ c.logQ c.a c.p1 c.p2 cnt c.cmnPtr r0 c1 c2)
              ([.var 0, .var 1, .var 3, .var 7] : List (MiniExpr 10)) =
              [c.irredQ, c.logQ, c.p1, r0] := rfl
          have hmc : argsMemCost ([.var 0, .var 1, .var 3, .var 7] : List (MiniExpr 10)) = 32 := rfl
          have hml := hf.2.2; have hmx := hc.hmax
          refine ⟨hf, ⟨trivial, trivial, trivial, trivial, trivial⟩,
            ⟨c.irredQ, c.logQ, c.p1, r0, harg, hc.hiqLo, hc.hiqHi, lt_of_lt_of_le hr0 hc.haQ,
              hc.h2W, hc.hp1W⟩, by rw [harg]; exact le_rfl, by rw [harg]; exact le_rfl, ?_⟩
          rw [harg, hmc]
          change s.mem.length + 32 + (7 + 4 + 14 * 4 + evalDeg30Mem c.logQ) + 20 ≤ c.cfg.maxMem
          omega)
        (fun s s' rv ⟨cnt, c1, c2, hcnt, hent, hlen, hf⟩ hf' hfr' hp' => by
          rw [miniFrameOk_readEnv_eq hf.1, (tvAE_fcrEnv_upd 0 _ _ _ _ _ _ _ _ _ _ _).2.2.2.1] at hf'
          rcases hp' with ⟨iQ, lQ, pp, rr, ha, hr⟩
          have harg : evalArgs c.cfg c.witBits s.mem (readEnv c.fp 10 s)
              ([.var 0, .var 1, .var 3, .var 7] : List (MiniExpr 10)) =
              [c.irredQ, c.logQ, c.p1, r0] := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [harg] at ha; injection ha with h1 ha; injection ha with h2 ha
          injection ha with h3 ha; injection ha with h4 _
          have h1' : c.irredQ = iQ := h1; have h2' : c.logQ = lQ := h2
          have h3' : c.p1 = pp := h3; have h4' : r0 = rr := h4
          rw [← h1', ← h2', ← h3', ← h4'] at hr; rw [tvAE_list1_inj hr] at hf'
          have hmc : argsMemCost ([.var 0, .var 1, .var 3, .var 7] : List (MiniExpr 10)) = 32 := rfl
          exact ⟨cnt, c2, hcnt, tvAE_fcr_entries_frame hc hf (by omega) hfr' hent, hlen,
            hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hc2 : MiniStateOk lib
      (seqMini (compileArgs 0 ([.var 0, .var 1, .var 4, .var 7] : List (MiniExpr 10)))
        (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 9)))
      c.cfg c.dataBits c.witBits Mid1 Mid2 (16 + tE + 7) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) le_rfl
      (miniStateOk_callSet (Mut := c.Mut') (i := 9) (argEs := [.var 0, .var 1, .var 4, .var 7])
        (envOf := readEnv c.fp 10) (maxExtra := mE) (maxTime := tE) hDeg30
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ ⟨_, _, _, _, _, hr⟩ => by rw [hr]; rfl)
        (fun s ⟨cnt, c2, _, _, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have harg : evalArgs c.cfg c.witBits s.mem
              (fcrEnv c.irredQ c.logQ c.a c.p1 c.p2 cnt c.cmnPtr r0 v1 c2)
              ([.var 0, .var 1, .var 4, .var 7] : List (MiniExpr 10)) =
              [c.irredQ, c.logQ, c.p2, r0] := rfl
          have hmc : argsMemCost ([.var 0, .var 1, .var 4, .var 7] : List (MiniExpr 10)) = 32 := rfl
          have hml := hf.2.2; have hmx := hc.hmax
          refine ⟨hf, ⟨trivial, trivial, trivial, trivial, trivial⟩,
            ⟨c.irredQ, c.logQ, c.p2, r0, harg, hc.hiqLo, hc.hiqHi, lt_of_lt_of_le hr0 hc.haQ,
              hc.h2W, hc.hp2W⟩, by rw [harg]; exact le_rfl, by rw [harg]; exact le_rfl, ?_⟩
          rw [harg, hmc]
          change s.mem.length + 32 + (7 + 4 + 14 * 4 + evalDeg30Mem c.logQ) + 20 ≤ c.cfg.maxMem
          omega)
        (fun s s' rv ⟨cnt, c2, hcnt, hent, hlen, hf⟩ hf' hfr' hp' => by
          rw [miniFrameOk_readEnv_eq hf.1, (tvAE_fcrEnv_upd 0 _ _ _ _ _ _ _ _ _ _ _).2.2.2.2] at hf'
          rcases hp' with ⟨iQ, lQ, pp, rr, ha, hr⟩
          have harg : evalArgs c.cfg c.witBits s.mem (readEnv c.fp 10 s)
              ([.var 0, .var 1, .var 4, .var 7] : List (MiniExpr 10)) =
              [c.irredQ, c.logQ, c.p2, r0] := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [harg] at ha; injection ha with h1 ha; injection ha with h2 ha
          injection ha with h3 ha; injection ha with h4 _
          have h1' : c.irredQ = iQ := h1; have h2' : c.logQ = lQ := h2
          have h3' : c.p2 = pp := h3; have h4' : r0 = rr := h4
          rw [← h1', ← h2', ← h3', ← h4'] at hr; rw [tvAE_list1_inj hr] at hf'
          have hmc : argsMemCost ([.var 0, .var 1, .var 4, .var 7] : List (MiniExpr 10)) = 32 := rfl
          exact ⟨cnt, hcnt, tvAE_fcr_entries_frame hc hf (by omega) hfr' hent, hlen,
            ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩⟩))
  have hIncR : MiniStateOk lib
      (seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 10).compile 0)
        (setLocalProg 0 7)) c.cfg c.dataBits c.witBits Mid3
      (fun s' => Inv s' ∧ c.a - readEnv c.fp 10 s' 7 < c.a - r0) 11 :=
    miniStateOk_setVar (i := 7) (e := .bin .add (.var 7) (.const 1)) (envOf := readEnv c.fp 10)
      (fun s ⟨cnt', _, _, _, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hrW : r0 + 1 < 2 ^ c.cfg.W := lt_of_le_of_lt (le_trans hr0 hc.haQ)
          (Nat.pow_lt_pow_right (by decide) (by have := hc.h2W; omega))
        have hmc : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 10).memCost = 12 := rfl
        have hml := hf.2.2; have hmx := hc.hmax
        exact ⟨hf, ⟨isMiniBinOp_add, trivial, h1W, hrW⟩, by omega⟩)
      (fun s s' ⟨cnt', hcnt', h31, hlt31, hent, hf⟩ hf' hfr' => by
        rw [miniFrameOk_readEnv_eq hf.1, (tvAE_fcrEnv_upd 0 _ _ _ _ _ _ _ _ _ _ _).2.2.1] at hf'
        have hmc : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 10).memCost = 12 := rfl
        have hnv : readEnv c.fp 10 s' 7 = r0 + 1 := by rw [miniFrameOk_readEnv_eq hf'.1]; rfl
        have hle : Δ0 + 56 + 2 * (32 + mE + 12) + 70 + 12 + 10 ≤
            50 + (r0 + 1) * fcrStepMem c.logQ := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact ⟨⟨r0 + 1, cnt', _, _, hr0, hcnt', fun h => absurd h hne, h31, hlt31,
          tvAE_fcr_entries_frame hc hf hcnt' hfr' hent,
          ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩⟩, by rw [hnv]; omega⟩)
  intro code hext
  exact miniStateOk_mono
    (c := (16 + tE + 7) + ((16 + tE + 7) + (60 + 11))) (c' := fcrStepTime c.logQ)
    (fun _ h => h) (fun _ h => h) (by omega)
    (miniStateOk_seq hc1 (miniStateOk_seq hc2
      (miniStateOk_seq (tvAE_fcr_match_ok c hc hne r0 hr0) hIncR))) hext

private theorem tvAE_fcr_while_ok {lib : List MiniInstr} {evalGFPolyOff evalDeg30Off : ℕ}
    (c : TvAEFcrCtx) (hc : TvAEFcrOk c)
    (hDeg30 : MiniSubSpec (evalDeg30AddrCode evalGFPolyOff) lib evalDeg30Off c.cfg c.dataBits
      c.witBits
      (fun _ args => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        2 ^ lQ ≤ iQ ∧ iQ < 2 ^ (lQ + 1) ∧ r < 2 ^ lQ ∧ 2 * lQ + 1 < c.cfg.W ∧ p < 2 ^ c.cfg.W)
      (fun _ args _ res => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        res = [evalDeg30Addr iQ lQ p r])
      (fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
      (fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0))) :
    let Inv : MiniState → Prop := fun s => ∃ r cnt c1 c2, r ≤ c.a ∧ cnt ≤ 31 ∧
      (c.p1 = c.p2 → cnt = 0) ∧ (cnt = 31 → 31 ≤ (c.pref r).length) ∧
      (cnt < 31 → cnt = (c.pref r).length) ∧ c.entries s.mem cnt r ∧
      c.FI cnt r c1 c2 (50 + r * fcrStepMem c.logQ) s
    let PostLoop : MiniState → Prop := fun s => ∃ cnt r c1 c2, cnt ≤ 31 ∧
      (c.p1 = c.p2 → cnt = 0) ∧ (cnt = 31 → 31 ≤ (c.pref c.a).length) ∧
      (cnt < 31 → cnt = (c.pref c.a).length) ∧ c.entries s.mem cnt c.a ∧
      c.FI cnt r c1 c2 (50 + c.a * fcrStepMem c.logQ + 56) s
    MiniStateOk lib (whileMini (fcrCond.compile 0) (fcrStepBody evalDeg30Off))
      c.cfg c.dataBits c.witBits Inv PostLoop ((c.a + 1) * (fcrStepTime c.logQ + 30)) := by
  intro Inv PostLoop
  have h1W : 1 < 2 ^ c.cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) c.cfg.hW5)
  have h31W : 31 < 2 ^ c.cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) c.cfg.hW5)
  have hBa : 50 + c.a * fcrStepMem c.logQ + 140 ≤ c.bud := by
    have := Nat.mul_le_mul_right (fcrStepMem c.logQ) (Nat.le_add_right c.a 1)
    unfold TvAEFcrCtx.bud fcrBodyMem; omega
  let BodyPre : MiniState → Prop := fun s => ∃ r cnt c1 c2, c.p1 ≠ c.p2 ∧ r < c.a ∧ cnt < 31 ∧
    c.entries s.mem cnt r ∧ cnt = (c.pref r).length ∧
    c.FI cnt r c1 c2 (50 + r * fcrStepMem c.logQ + 56) s
  let Var : MiniState → ℕ := fun s => c.a - readEnv c.fp 10 s 7
  have hW : MiniExecBlockOk lib (whileMini (fcrCond.compile 0) (fcrStepBody evalDeg30Off))
      c.cfg c.dataBits c.witBits Inv (fun _ s' => PostLoop s')
      (fun s => (Var s + 1) * (fcrCond.timeCost + fcrStepTime c.logQ + 2)) :=
    miniStateOk_whileExpr (Mut := c.Mut') (fp := c.fp) Inv BodyPre PostLoop Var
      (readEnv c.fp 10) fcrCond (fcrStepTime c.logQ) c.vs c.cs ?_ ?_ ?_ ?_ ?_ ?_
      (fun _ _ => rfl) ?_ ?_ ?_
  · intro code hext
    exact miniExecBlockOk_mono (Cost' := fun _ => (c.a + 1) * (fcrStepTime c.logQ + 30))
      (fun _ h => h) (fun _ _ _ h => h)
      (fun s ⟨r, _, _, _, _, _, _, _, _, _, hf⟩ => by
        have hv : Var s = c.a - r := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        rw [hv, tvAE_fcrCond_tc]
        exact Nat.mul_le_mul (by omega) (by omega)) hW hext
  · intro s ⟨r, cnt, c1, c2, hr, _, _, _, _, _, hf⟩
    rw [miniFrameOk_readEnv_eq hf.1]
    have hm := Nat.mul_le_mul_right (fcrStepMem c.logQ) hr
    have hml := hf.2.2; have hmx := hc.hmax
    have hs : fcrCond.safe c.cfg c.witBits s.mem
        (fcrEnv c.irredQ c.logQ c.a c.p1 c.p2 cnt c.cmnPtr r c1 c2) := by
      dsimp only [fcrCond, MiniExpr.safe, MiniBinSafe, MiniExpr.eval, miniBinEval, fcrEnv]
      have b1 : 1 - (if c.p1 = c.p2 then 1 else 0) ≤ 1 := by split_ifs <;> decide
      have b2 : (if r < c.a then 1 else 0) ≤ 1 := by split_ifs <;> decide
      have b3 : (if cnt < 31 then 1 else 0) ≤ 1 := by split_ifs <;> decide
      refine ⟨isMiniBinOp_mul, ⟨isMiniBinOp_sub, h1W, ⟨isMiniBinOp_eq, trivial, trivial, trivial⟩,
        trivial⟩, ⟨isMiniBinOp_mul, ⟨isMiniBinOp_lt, trivial, trivial, trivial⟩,
        ⟨isMiniBinOp_lt, trivial, h31W, trivial⟩, lt_of_le_of_lt (Nat.mul_le_mul b2 b3) h1W⟩,
        lt_of_le_of_lt (Nat.mul_le_mul b1 (Nat.mul_le_mul b2 b3)) h1W⟩
    exact ⟨hf.1, hs, by rw [tvAE_fcrCond_mc]; omega⟩
  · intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨r0, cnt, c1, c2, hne, hr0, hcnt, hent,
      hlen, hf⟩ hct'
    have hv0 : Var ms' = c.a - r0 := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
    exact tvAE_fcr_step_ok c hc hDeg30 hne r0 hr0 he' hc' hrel' hlen' hpc'
      ⟨cnt, c1, c2, hcnt, hent, hlen, hf⟩ fun s' hpc'' ⟨hi, hv⟩ =>
      hct' s' hpc'' ⟨hi, by rw [hv0]; exact hv⟩
  · intro s s1 ⟨r, cnt, c1, c2, hr, hcnt, hp2, h31, hlt31, hent, hf⟩ hfr hml hf1 hcz
    rw [miniFrameOk_readEnv_eq hf.1] at hcz hf1
    have hzero : c.p1 = c.p2 ∨ c.a ≤ r ∨ 31 ≤ cnt := by
      dsimp only [fcrCond, MiniExpr.eval, miniBinEval, fcrEnv] at hcz
      by_cases h1 : c.p1 = c.p2
      · exact Or.inl h1
      · by_cases h2 : r < c.a
        · by_cases h3 : cnt < 31
          · simp [h1, h2, h3] at hcz
          · exact Or.inr (Or.inr (by omega))
        · exact Or.inr (Or.inl (by omega))
    have hmono := cmnNatPref_mono (irredQ := c.irredQ) (logQ := c.logQ)
      (poly1 := c.p1) (poly2 := c.p2) hr
    have hm := Nat.mul_le_mul_right (fcrStepMem c.logQ) hr
    refine ⟨cnt, r, c1, c2, hcnt, hp2,
      fun h => by have := h31 h; dsimp only [TvAEFcrCtx.pref] at *; omega,
      fun h => ?_, fun j hj => ?_,
      ⟨hf1, memFrame_false_to_frameMut hf.2.1 hfr,
        by have := hf.2.2; rw [tvAE_fcrCond_mc] at hml; omega⟩⟩
    · rcases hzero with h1 | h2 | h3
      · rw [hp2 h1]; simp [TvAEFcrCtx.pref, cmnNatPref, h1]
      · exact (show r = c.a by omega) ▸ hlt31 h
      · omega
    · rw [tvAE_fcr_entries_false hc hf hcnt hfr hent j hj]
      refine (hmono.2 j ?_).symm
      by_cases h3 : cnt < 31
      · have := hlt31 h3; dsimp only [TvAEFcrCtx.pref] at this; omega
      · have := h31 (by omega); dsimp only [TvAEFcrCtx.pref] at this; omega
  · intro s s1 ⟨r, cnt, c1, c2, hr, hcnt, _, _, hlt31, hent, hf⟩ hfr hml hf1 hcnz
    rw [miniFrameOk_readEnv_eq hf.1] at hcnz hf1
    have hnz : c.p1 ≠ c.p2 ∧ r < c.a ∧ cnt < 31 := by
      dsimp only [fcrCond, MiniExpr.eval, miniBinEval, fcrEnv] at hcnz
      by_cases h1 : c.p1 = c.p2
      · simp [h1] at hcnz
      · by_cases h2 : r < c.a
        · by_cases h3 : cnt < 31
          · exact ⟨h1, h2, h3⟩
          · simp [h1, h2, h3] at hcnz
        · simp [h1, h2] at hcnz
    have hv1 : Var s1 = c.a - r := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1]; rfl
    have hvs : Var s = c.a - r := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
    exact ⟨⟨r, cnt, c1, c2, hnz.1, hnz.2.1, hnz.2.2,
      tvAE_fcr_entries_false hc hf hcnt hfr hent, hlt31 hnz.2.2,
      ⟨hf1, memFrame_false_to_frameMut hf.2.1 hfr,
        by have := hf.2.2; rw [tvAE_fcrCond_mc] at hml; omega⟩⟩, by omega⟩
  · intro _ s' _ ⟨r, _, _, _, hr, _, _, _, _, _, hf⟩
    have hm := Nat.mul_le_mul_right (fcrStepMem c.logQ) hr
    exact ⟨hf.1.1.hLen, by have := hf.2.2; have := hc.hmax; omega⟩
  · intro s p ⟨a, b, d, e, f, g, h, i, j, hf⟩
    exact ⟨a, b, d, e, f, g, h, i, j, frameInv_with_pc p hf⟩
  · intro s p ⟨a, b, d, e, f, g, h, i, j, k, hf⟩
    exact ⟨a, b, d, e, f, g, h, i, j, k, frameInv_with_pc p hf⟩
  · intro s p ⟨a, b, d, e, f, g, h, i, j, hf⟩
    exact ⟨a, b, d, e, f, g, h, i, j, frameInv_with_pc p hf⟩
  · intro s ⟨r, _, _, _, _, hr, _, _, _, hf⟩
    dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; exact Nat.sub_pos_of_lt hr

private theorem tvAE_fcr_after_ok {lib : List MiniInstr} {evalGFPolyOff evalDeg30Off : ℕ}
    (c : TvAEFcrCtx) (hc : TvAEFcrOk c)
    (hDeg30 : MiniSubSpec (evalDeg30AddrCode evalGFPolyOff) lib evalDeg30Off c.cfg c.dataBits
      c.witBits
      (fun _ args => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        2 ^ lQ ≤ iQ ∧ iQ < 2 ^ (lQ + 1) ∧ r < 2 ^ lQ ∧ 2 * lQ + 1 < c.cfg.W ∧ p < 2 ^ c.cfg.W)
      (fun _ args _ res => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        res = [evalDeg30Addr iQ lQ p r])
      (fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
      (fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0))) :
    MiniStateOk lib
      (seqMini (whileMini (fcrCond.compile 0) (fcrStepBody evalDeg30Off))
        (seqMini (seqMini ((MiniExpr.var 6 : MiniExpr 10).compile 0)
            (seqMini ((MiniExpr.var 5 : MiniExpr 10).compile 1) [⟨.store, 0⟩]))
          (seqMini ((MiniExpr.var 6 : MiniExpr 10).compile 0) freeFrameProg)))
      c.cfg c.dataBits c.witBits
      (fun s => c.FI 0 0 0 0 50 s)
      (fun s' => ∃ res, MiniMachineOk c.cfg c.Mut c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
        MemFrame c.cfg.M (fun x => c.fp ≤ x ∧ x < c.fp + 10) c.s0 s' ∧
        s'.mem.length ≤ c.s0.mem.length + c.bud ∧
        tvAE_FcrPost c.cfg c.orig.mem [c.irredQ, c.logQ, c.a, c.p1, c.p2] s'.mem res)
      ((c.a + 1) * (fcrStepTime c.logQ + 30) + 40) := by
  have hBa : 50 + c.a * fcrStepMem c.logQ + 140 ≤ c.bud := by
    have := Nat.mul_le_mul_right (fcrStepMem c.logQ) (Nat.le_add_right c.a 1)
    unfold TvAEFcrCtx.bud fcrBodyMem; omega
  let PostLoop : MiniState → Prop := fun s => ∃ cnt r c1 c2, cnt ≤ 31 ∧
    (c.p1 = c.p2 → cnt = 0) ∧ (cnt = 31 → 31 ≤ (c.pref c.a).length) ∧
    (cnt < 31 → cnt = (c.pref c.a).length) ∧ c.entries s.mem cnt c.a ∧
    c.FI cnt r c1 c2 (50 + c.a * fcrStepMem c.logQ + 56) s
  let MidCnt : MiniState → Prop := fun s => ∃ cnt r c1 c2, cnt ≤ 31 ∧
    s.mem.getD c.cmnPtr 0 = cnt ∧ (cnt = 31 → 31 ≤ (c.pref c.a).length) ∧
    (cnt < 31 → cnt = (c.pref c.a).length) ∧ c.entries s.mem cnt c.a ∧
    c.FI cnt r c1 c2 (50 + c.a * fcrStepMem c.logQ + 56 + 16) s
  have hW : MiniStateOk lib (whileMini (fcrCond.compile 0) (fcrStepBody evalDeg30Off))
      c.cfg c.dataBits c.witBits (fun s => c.FI 0 0 0 0 50 s) PostLoop
      ((c.a + 1) * (fcrStepTime c.logQ + 30)) :=
    miniStateOk_mono (fun s hf => ⟨0, 0, 0, 0, Nat.zero_le _, by decide, fun _ => rfl,
      fun h => absurd h (by decide), fun _ => by simp [TvAEFcrCtx.pref, cmnNatPref],
      fun _ hj => absurd hj (Nat.not_lt_zero _), by simpa using hf⟩)
      (fun _ h => h) le_rfl (tvAE_fcr_while_ok c hc hDeg30)
  have hSt : MiniStateOk lib
      (seqMini ((MiniExpr.var 6 : MiniExpr 10).compile 0)
        (seqMini ((MiniExpr.var 5 : MiniExpr 10).compile 1) [⟨.store, 0⟩]))
      c.cfg c.dataBits c.witBits PostLoop MidCnt 9 :=
    FieldSubroutines.miniStateOk_store (addrE := .var 6) (valE := .var 5)
      (envOf := readEnv c.fp 10)
      (fun s ⟨cnt, r, c1, c2, _, _, _, _, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hlt := (hf.1.1.hMutBound c.cmnPtr (Or.inl (Or.inr ⟨le_rfl, by omega⟩))).2
        have hm6 : (MiniExpr.var 6 : MiniExpr 10).memCost = 8 := rfl
        have hm5 : (MiniExpr.var 5 : MiniExpr 10).memCost = 8 := rfl
        have hev6 : (MiniExpr.var 6 : MiniExpr 10).eval c.cfg c.witBits s.mem
            (fcrEnv c.irredQ c.logQ c.a c.p1 c.p2 cnt c.cmnPtr r c1 c2) = c.cmnPtr := rfl
        have hml := hf.2.2; have hmx := hc.hmax; have hfp := hc.hfpS0; have hcs := hc.hcmnS0
        exact ⟨hf, trivial, trivial, by omega, by rw [hev6]; exact Or.inr ⟨le_rfl, by omega⟩,
          by rw [hev6]; omega, by rw [hev6]; exact hcs, by rw [hev6]; exact hlt⟩)
      (fun s s' ⟨cnt, r, c1, c2, hcnt, _, h31, hlt31, hent, hf⟩ hf' hml' hpres hset => by
        rw [miniFrameOk_readEnv_eq hf.1] at hf' hpres hset
        have hm6 : (MiniExpr.var 6 : MiniExpr 10).memCost = 8 := rfl
        have hm5 : (MiniExpr.var 5 : MiniExpr 10).memCost = 8 := rfl
        have hev6 : (MiniExpr.var 6 : MiniExpr 10).eval c.cfg c.witBits s.mem
            (fcrEnv c.irredQ c.logQ c.a c.p1 c.p2 cnt c.cmnPtr r c1 c2) = c.cmnPtr := rfl
        have hev5 : (MiniExpr.var 5 : MiniExpr 10).eval c.cfg c.witBits s.mem
            (fcrEnv c.irredQ c.logQ c.a c.p1 c.p2 cnt c.cmnPtr r c1 c2) = cnt := rfl
        rw [hev6] at hpres hset; rw [hev5] at hset
        refine ⟨cnt, r, c1, c2, hcnt, by rw [List.getD_eq_getElem?_getD, hset]; rfl, h31, hlt31,
          fun j hj => ?_, ⟨hf'.1, hf'.2.1, by have := hf.2.2; omega⟩⟩
        have hlt := (hf.1.1.hMutBound (c.cmnPtr + 1 + j)
          (Or.inl (Or.inr ⟨by omega, by omega⟩))).2
        have hMin := c.cfg.minAddr_ge
        rw [List.getD_eq_getElem?_getD,
          hpres _ hlt (by omega)
            (by have := hc.hfpMin; have := hc.hfpS0; have := hc.hcmnS0; omega),
          ← List.getD_eq_getElem?_getD, hent j hj])
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 6 : MiniExpr 10).compile 0) freeFrameProg)
      c.cfg c.dataBits c.witBits MidCnt
      (fun s' => ∃ res, MiniMachineOk c.cfg c.Mut c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
        MemFrame c.cfg.M (fun x => c.fp ≤ x ∧ x < c.fp + 10) c.s0 s' ∧
        s'.mem.length ≤ c.s0.mem.length + c.bud ∧
        tvAE_FcrPost c.cfg c.orig.mem [c.irredQ, c.logQ, c.a, c.p1, c.p2] s'.mem res) 6 := by
    have hm6 : (MiniExpr.var 6 : MiniExpr 10).memCost = 8 := rfl
    intro code hext
    refine miniStateOk_mono (c := (MiniExpr.var 6 : MiniExpr 10).timeCost + 2) (c' := 6)
      (fun _ h => h) (fun _ ⟨res, h1, h2, h3, h4⟩ => ⟨res, h1, h2, by omega, h4⟩)
      (by have : (MiniExpr.var 6 : MiniExpr 10).timeCost = 4 := rfl; omega)
      (miniStateOk_returnExpr_shrink_pres (lib := lib) (OrigMut := c.Mut) (Mut := c.Mut')
        (fp := c.fp) (s0 := c.s0) (vs := c.vs) (cs := c.cs)
        (e := (MiniExpr.var 6 : MiniExpr 10)) (P := MidCnt) (envOf := readEnv c.fp 10)
        (Δ := 50 + c.a * fcrStepMem c.logQ + 56 + 16)
        (PostMem := fun _ a m' r => tvAE_FcrPost c.cfg c.orig.mem a m' r)
        (args := [c.irredQ, c.logQ, c.a, c.p1, c.p2])
        (fun x hx => Or.inl hx) hc.hMutB
        (fun s ⟨_, _, _, _, _, _, _, _, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          exact ⟨hf, trivial, by have := hf.2.2; have := hc.hmax; omega⟩)
        (fun s s' ⟨cnt, _, _, _, hcnt, hs0, h31, hlt31, hent, hf⟩ _ hfrS _ => by
          have hev : (MiniExpr.var 6 : MiniExpr 10).eval c.cfg c.witBits s.mem
              (readEnv c.fp 10 s) = c.cmnPtr := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev]
          have hlt31s := (hf.1.1.hMutBound (c.cmnPtr + 31)
            (Or.inl (Or.inr ⟨by omega, by omega⟩))).2
          have hMin := c.cfg.minAddr_ge
          have hne0 : c.cmnPtr ≠ c.cfg.M := by
            have := hc.hfpMin; have := hc.hfpS0; have := hc.hcmnS0; omega
          have h0 : s'.mem.getD c.cmnPtr 0 = cnt := by
            rw [tvAE_getD_of_memFrame hfrS (by omega) (fun h => h) hne0, hs0]
          have hmeq := cmnNatPref_eq_findCommonRows c.irredQ c.logQ c.a c.p1 c.p2
          refine ⟨c.irredQ, c.logQ, c.a, c.p1, c.p2, c.cmnPtr, rfl, rfl,
            le_trans hc.hfr0.1 hc.hcmnS0, le_trans hlt31s hfrS.1, fun hgt => ?_, fun hle => ?_⟩
          · by_contra hle; have he := hlt31 (by rw [h0] at hle; omega)
            dsimp only [TvAEFcrCtx.pref] at he; rw [hmeq, List.length_map] at he; omega
          · have hlt : cnt < 31 := by
              by_contra hge; have := h31 (by omega)
              dsimp only [TvAEFcrCtx.pref] at this; rw [hmeq, List.length_map] at this; omega
            have he := hlt31 hlt
            dsimp only [TvAEFcrCtx.pref] at he; rw [hmeq, List.length_map] at he
            refine ⟨by rw [h0, he], fun j hj => ?_⟩
            have he' := tvAE_fcr_entries_false hc hf hcnt hfrS hent j (by omega)
            dsimp only [TvAEFcrCtx.pref] at he'
            rw [he', hmeq, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp [hj])]; simp)) hext
  intro code hext
  exact miniStateOk_mono
    (c := (c.a + 1) * (fcrStepTime c.logQ + 30) + (9 + 6))
    (c' := (c.a + 1) * (fcrStepTime c.logQ + 30) + 40)
    (fun _ h => h) (fun _ h => h) (by omega)
    (miniStateOk_seq hW (miniStateOk_seq hSt hRet)) hext

theorem tvAE_fcrSpec {lib : List MiniInstr} {fOffs : FieldOffsets} {mOffs : CmnOffsets}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hDeg30 : MiniSubSpec (evalDeg30AddrCode fOffs.offEvalGFPoly) lib fOffs.offEvalDeg30
      cfg dataBits witBits
      (fun _ args => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        2 ^ lQ ≤ iQ ∧ iQ < 2 ^ (lQ + 1) ∧ r < 2 ^ lQ ∧ 2 * lQ + 1 < cfg.W ∧ p < 2 ^ cfg.W)
      (fun _ args _ res => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        res = [evalDeg30Addr iQ lQ p r])
      (fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
      (fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0)))
    (hFcrLen : mOffs.offFindCommonRows + (findCommonRowsCode fOffs.offEvalDeg30).length + 1 ≤
      lib.length)
    (hFcrRel : MiniRelocatesTo (findCommonRowsCode fOffs.offEvalDeg30 ++ [⟨.ret, 0⟩]) lib
      mOffs.offFindCommonRows) :
    MiniSubSpec (findCommonRowsCode fOffs.offEvalDeg30) lib mOffs.offFindCommonRows
      cfg dataBits witBits (tvAE_FcrPre cfg) (tvAE_FcrPost cfg)
      (fun args => fcrMem (args.getD 2 0) (args.getD 1 0))
      (fun args => fcrTime (args.getD 2 0) (args.getD 1 0)) := by
  refine miniSubSpec_of_execBlockOk _ _ _ _ hFcrLen hFcrRel ?_
  refine miniExecBlockOk_frameSubBody_mem (nArgs := 5) (K := 10)
    (fun args => fcrBodyMem (args.getD 2 0) (args.getD 1 0))
    (fun args => fcrBodyTime (args.getD 2 0) (args.getD 1 0)) (by decide)
    (fun _ _ ⟨_, _, _, _, _, h, _⟩ => by rw [h]; rfl) ?_
  intro Mut args vs cs fp orig s0 _ hfpMin hfpOrig hfpS0 hMutB hfr0 hpre
  rcases hpre with ⟨irredQ, logQ, a, p1, p2, rfl, hiqLo, hiqHi, haQ, h2W, hp1W, hp2W⟩
  intro code hext off ms b rem hc hrel hlen hpc ⟨hf0, hmm0⟩ hcont
  have henv0 : (fun j : Fin 10 => ([irredQ, logQ, a, p1, p2] : List ℕ).getD j.1 0) =
      fcrEnv irredQ logQ a p1 p2 0 0 0 0 0 := by funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hmax : s0.mem.length + fcrBodyMem a logQ ≤ cfg.maxMem := by
    have := hf0.2.1.1; exact le_trans (Nat.add_le_add_right this _) hmm0
  have hAlloc : MiniStateOk lib
      (seqMini ((MiniExpr.const 32 : MiniExpr 10).compile 0)
        (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 6))) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 10 s0
        (fcrEnv irredQ logQ a p1 p2 0 0 0 0 0) vs cs 0 s)
      (fun s => ∃ cmnPtr, s0.mem.length ≤ cmnPtr ∧
        FrameInv cfg (fun x => Mut x ∨ (cmnPtr ≤ x ∧ x < cmnPtr + 32)) dataBits witBits fp 10 s0
          (fcrEnv irredQ logQ a p1 p2 0 cmnPtr 0 0 0) vs cs 50 s) 7 :=
    FieldSubroutines.miniStateOk_allocSet (i := 6) (nE := .const 32) (envOf := readEnv fp 10)
      (fun s hf => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have h32 : 32 < 2 ^ cfg.W := lt_of_lt_of_le
          (by unfold fcrBodyMem at hmax; omega) cfg.hMaxW.le
        have hmc : (MiniExpr.const 32 : MiniExpr 10).memCost = 2 := rfl
        have hev : (MiniExpr.const 32 : MiniExpr 10).eval cfg witBits s.mem
            (fcrEnv irredQ logQ a p1 p2 0 0 0 0 0) = 32 := rfl
        exact ⟨hf, h32, by have := hf.2.2; rw [hmc, hev]; unfold fcrBodyMem at hmax; omega⟩)
      (fun s s' ptr hf hp1 _ hf' _ => by
        rw [miniFrameOk_readEnv_eq hf.1, (tvAE_fcrEnv_upd 0 _ _ _ _ _ _ _ _ _ _ _).2.1] at hf'
        have hmc : (MiniExpr.const 32 : MiniExpr 10).memCost = 2 := rfl
        have hev : (MiniExpr.const 32 : MiniExpr 10).eval cfg witBits s.mem
            (fcrEnv irredQ logQ a p1 p2 0 0 0 0 0) = 32 := rfl
        exact ⟨ptr, le_trans hf.2.1.1 hp1, hf'.1, hf'.2.1,
          by have := hf'.2.2; rw [hmc, hev] at this; omega⟩)
  have hAfter : MiniStateOk lib
      (seqMini (whileMini (fcrCond.compile 0) (fcrStepBody fOffs.offEvalDeg30))
        (seqMini (seqMini ((MiniExpr.var 6 : MiniExpr 10).compile 0)
            (seqMini ((MiniExpr.var 5 : MiniExpr 10).compile 1) [⟨.store, 0⟩]))
          (seqMini ((MiniExpr.var 6 : MiniExpr 10).compile 0) freeFrameProg)))
      cfg dataBits witBits
      (fun s => ∃ cmnPtr, s0.mem.length ≤ cmnPtr ∧
        FrameInv cfg (fun x => Mut x ∨ (cmnPtr ≤ x ∧ x < cmnPtr + 32)) dataBits witBits fp 10 s0
          (fcrEnv irredQ logQ a p1 p2 0 cmnPtr 0 0 0) vs cs 50 s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 10) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + fcrBodyMem a logQ ∧
        tvAE_FcrPost cfg orig.mem [irredQ, logQ, a, p1, p2] s'.mem res)
      ((a + 1) * (fcrStepTime logQ + 30) + 40) :=
    miniStateOk_exists_elim fun cmnPtr =>
      miniStateOk_of_pure fun hcs =>
        tvAE_fcr_after_ok ⟨cfg, Mut, dataBits, witBits, fp, orig, s0, vs, cs,
          irredQ, logQ, a, p1, p2, cmnPtr⟩
          ⟨hiqLo, hiqHi, haQ, h2W, hp1W, hp2W, hfpMin, hfpOrig, hfpS0, hMutB, hfr0, hcs, hmax⟩
          hDeg30
  exact miniStateOk_mono
    (c := 7 + ((a + 1) * (fcrStepTime logQ + 30) + 40)) (c' := fcrBodyTime a logQ)
    (fun _ h => h) (fun _ h => h) (by unfold fcrBodyTime; omega)
    (miniStateOk_seq hAlloc hAfter) hext hc hrel hlen hpc hf0 hcont

end FcrStrong

/-! ## `tvEntryCode` and closed-form memory / time bounds -/

section CodeAndCosts

/-- Per-iteration memory budget of the pattern loop in `tvEntryCode`. -/
def tvEntryStepMem (patMem : ℕ) : ℕ := patMem + 300

/-- Body memory budget of `tvEntryCode` (after `allocFrameProg 6 18`). -/
def tvEntryBodyMem (M patMem : ℕ) : ℕ :=
  140 * M + fcrMem (tvParams M).a (tvParams M).logQ + 2 ^ 30 +
    2 ^ 30 * tvEntryStepMem patMem + 2000

/-- Memory bound of `tvEntryCode`. -/
def tvEntryMem (M patMem : ℕ) : ℕ := 18 + 4 + 14 * 6 + tvEntryBodyMem M patMem

/-- Per-iteration time budget of the pattern loop in `tvEntryCode`. -/
def tvEntryStepTime (patTime : ℕ) : ℕ := patTime + 120

/-- Body time budget of `tvEntryCode` (after `allocFrameProg 6 18`). -/
def tvEntryBodyTime (M patTime : ℕ) : ℕ :=
  80 * M + fcrTime (tvParams M).a (tvParams M).logQ +
    (2 ^ 30 + 1) * (tvEntryStepTime patTime + 20) + 1000

/-- Time bound of `tvEntryCode`. -/
def tvEntryTime (M patTime : ℕ) : ℕ := 2 + 6 * 6 + tvEntryBodyTime M patTime

/-- Locals of `tvEntryCode` (`K = 18`):
`0:P, 1:jj, 2:tblsPtr, 3:e, 4:cur, 5:opPtr, 6:recBase, 7:jBlk, 8:tPos, 9:targetPoly,
10:cmnPtr, 11:cnt, 12:patArr, 13:ok, 14:len, 15:pat, 16:bit, 17:nPat`. -/
def tvAE_env (P jj tblsPtr e cur opPtr recBase jBlk tPos tPoly cmnPtr cnt patArr
    ok len pat bit nPat : ℕ) : Fin 18 → ℕ := fun i =>
  match i.1 with
  | 0 => P | 1 => jj | 2 => tblsPtr | 3 => e | 4 => cur | 5 => opPtr
  | 6 => recBase | 7 => jBlk | 8 => tPos | 9 => tPoly | 10 => cmnPtr | 11 => cnt
  | 12 => patArr | 13 => ok | 14 => len | 15 => pat | 16 => bit | _ => nPat

def tvAE_recBaseE : MiniExpr 18 :=
  .bin .add (.bin .add (.const 1) (slotE 0 0)) (.bin .mul (.var 1) (slotE 0 23))

def tvAE_jBlkArgs : List (MiniExpr 18) := [slotE 0 15, .var 6, .const 0, .dataLen]

def tvAE_tPosArgs : List (MiniExpr 18) :=
  [slotE 0 16, .bin .add (.var 6) (slotE 0 15), .const 0, .dataLen]

def tvAE_tPolyE : MiniExpr 18 := .bin .add (.bin .mul (.var 7) (slotE 0 17)) (.var 8)

def tvAE_fcrArgs : List (MiniExpr 18) := [slotE 0 25, slotE 0 18, slotE 0 8, .var 3, .var 9]

def tvAE_cntE : MiniExpr 18 := .load (.var 10)
def tvAE_gt30E : MiniExpr 18 := .bin .lt (.const 30) (.var 11)
def tvAE_nPatE : MiniExpr 18 := .bin .shl (.const 1) (.var 11)
def tvAE_loopCondE : MiniExpr 18 := .bin .lt (.var 15) (.var 17)
def tvAE_incPatE : MiniExpr 18 := .bin .add (.var 15) (.const 1)
def tvAE_storeAddrE : MiniExpr 18 := .bin .add (.var 12) (.var 15)

def tvAE_patArgs : List (MiniExpr 18) :=
  [.var 0, .var 1, .var 2, .var 3, .var 10, .var 15, .var 4, .var 5]

/-- Return `[ok, cur, patArr, len]`. -/
def tvAE_ret : List MiniInstr := tvAE_return4Vars (K := 18) 13 4 12 14

/-- Execute one pattern call when `ok = 1`, store its bit at `patArr + pat`, set `len := pat+1`. -/
def tvAE_callBranch (patOff : ℕ) : List MiniInstr :=
  seqMini (tvAE_callSet3 patOff tvAE_patArgs 13 4 16)
    (seqMini (seqMini (tvAE_storeAddrE.compile 0)
        (seqMini ((MiniExpr.var 16 : MiniExpr 18).compile 1) [⟨.store, 0⟩]))
      (seqMini (tvAE_incPatE.compile 0) (setLocalProg 0 14)))

/-- Body of the `while pat < nPat` loop. -/
def tvAE_loopBody (patOff : ℕ) : List MiniInstr :=
  seqMini (seqMini ((MiniExpr.var 13 : MiniExpr 18).compile 0)
      (ifJzMini [] (tvAE_callBranch patOff)))
    (seqMini (tvAE_incPatE.compile 0) (setLocalProg 0 15))

/-- Branch `cnt ≤ 30`: allocate `patArr`, run the pattern loop, return `[ok, cur, patArr, len]`. -/
def tvAE_thenBody (patOff : ℕ) : List MiniInstr :=
  seqMini (seqMini (tvAE_nPatE.compile 0) (setLocalProg 0 17))
    (seqMini (seqMini ((MiniExpr.var 17 : MiniExpr 18).compile 0)
        (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 12)))
      (seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 18).compile 0) (setLocalProg 0 13))
        (seqMini (whileMini (tvAE_loopCondE.compile 0) (tvAE_loopBody patOff)) tvAE_ret)))

/-- Body of `tvEntryCode` after `allocFrameProg 6 18`. -/
def tvAE_body (patOff : ℕ) : List MiniInstr :=
  seqMini
    (seqMini (seqMini (tvAE_recBaseE.compile 0) (setLocalProg 0 6))
      (seqMini (seqMini (compileArgs 0 tvAE_jBlkArgs)
          (seqMini [⟨.call, coreOffs.offReadBEData⟩] (setLocalProg 0 7)))
        (seqMini (compileArgs 0 tvAE_tPosArgs)
          (seqMini [⟨.call, coreOffs.offReadBEData⟩] (setLocalProg 0 8)))))
    (seqMini
      (seqMini (seqMini (tvAE_tPolyE.compile 0) (setLocalProg 0 9))
        (seqMini (seqMini (compileArgs 0 tvAE_fcrArgs)
            (seqMini [⟨.call, cmnOffs.offFindCommonRows⟩] (setLocalProg 0 10)))
          (seqMini (tvAE_cntE.compile 0) (setLocalProg 0 11))))
      (seqMini (tvAE_gt30E.compile 0) (ifJzMini (tvAE_thenBody patOff) tvAE_ret)))

/-- `MiniVM` implementation of one table-entry step (`[P, jj, tblsPtr, e, cur, opPtr] →
[ok, cur', patPtr, patLen]`). -/
def tvEntryCode (patOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 6 18) (tvAE_body patOff)

end CodeAndCosts

/-! ## Correctness proof -/

section Proof

attribute [local irreducible] t5Schedule natRoot200 Nat.clog findIrredF2 readBigEndian
  fcrMem fcrTime tvPatCost tvPatRes tvEntryRes tvPatStep tvPatStepG tvCmn tvAE_patFold
  findCommonRows tvParamsValid

/-- Fixed context of one `tvEntryCode` invocation. -/
private structure TvAECtx where
  lib : List MiniInstr
  L : TVAuditLib
  cfg : MiniCfg
  dataBits : ℕ → Bool
  witBits : ℕ → Bool
  patSub : List MiniInstr
  patOff : ℕ
  patMem : ℕ
  patTime : ℕ
  Mut : ℕ → Prop
  vs : List ℕ
  cs : List ℕ
  fp : ℕ
  orig : MiniState
  s0 : MiniState
  P : ℕ
  jj : ℕ
  tblsPtr : ℕ
  e : ℕ
  cur0 : ℕ
  opPtr : ℕ
  stored0 : Array (Array (Array Bool))

private def TvAECtx.p (c : TvAECtx) : TVParams := tvParams c.cfg.M
private def TvAECtx.x (c : TvAECtx) : Fin c.cfg.M → Bool := tvDataX c.cfg c.dataBits
private def TvAECtx.w (c : TvAECtx) : List Bool := tvWitList c.cfg c.witBits
private def TvAECtx.args (c : TvAECtx) : List ℕ :=
  [c.P, c.jj, c.tblsPtr, c.e, c.cur0, c.opPtr]
private def TvAECtx.base (c : TvAECtx) : ℕ := tvRecBase c.p c.jj
private def TvAECtx.jBlk (c : TvAECtx) : ℕ := readFinBE c.x c.p.jBlkBits c.base
private def TvAECtx.tPos (c : TvAECtx) : ℕ := readFinBE c.x c.p.tPosBits (c.base + c.p.jBlkBits)
private def TvAECtx.tPoly (c : TvAECtx) : ℕ := tvTargetPoly c.cfg.M c.x c.p c.jj
private def TvAECtx.cmn (c : TvAECtx) : List (Fin c.p.a) := tvCmn c.cfg.M c.x c.p c.jj c.e

private def TvAECtx.env (c : TvAECtx) (cur rb jb tp tpo cp cnt pa ok len pat bit np : ℕ) :
    Fin 18 → ℕ :=
  tvAE_env c.P c.jj c.tblsPtr c.e cur c.opPtr rb jb tp tpo cp cnt pa ok len pat bit np

private def TvAECtx.FI (c : TvAECtx) (Mut : ℕ → Prop) (env : Fin 18 → ℕ) (Δ : ℕ)
    (s : MiniState) : Prop :=
  FrameInv c.cfg Mut c.dataBits c.witBits c.fp 18 c.s0 env c.vs c.cs Δ s

private def TvAECtx.ValidSt (c : TvAECtx) (st : Array (Array (Array Bool))) : Prop :=
  StoredTblsMemOk c.cfg c.orig.mem c.tblsPtr c.jj c.p.tblEntries st ∧
    TVStoredShape c.cfg c.dataBits c.jj st

private def TvAECtx.Post (c : TvAECtx) (s' : MiniState) : Prop :=
  ∃ res, MiniMachineOk c.cfg c.Mut c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
    MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 18) c.s0 s' ∧
    s'.mem.length ≤ c.s0.mem.length + tvEntryBodyMem c.cfg.M c.patMem ∧
    s'.mem.length + 4 ≤ c.cfg.maxMem ∧
    TVEntryPost c.cfg c.dataBits c.witBits c.orig.mem c.args s'.mem res

private structure TvAEOk (c : TvAECtx) : Prop where
  hS : TVAuditSpecs c.lib c.L c.cfg c.dataBits c.witBits
  hPat : MiniSubSpec c.patSub c.lib c.patOff c.cfg c.dataBits c.witBits
    (TVPatPre c.cfg c.dataBits) (TVPatPost c.cfg c.dataBits c.witBits)
    (fun _ => c.patMem) (fun _ => c.patTime)
  hW : TVAuditWidth c.cfg
  hPm : TVParamsMemOk c.cfg c.orig.mem c.P c.p
  hv : tvValid c.cfg.M c.p
  hjj : c.jj < c.p.J
  he : c.e < c.p.tblEntries
  hpv : tvParamsValid c.cfg.M c.x c.p = true
  hst0 : c.ValidSt c.stored0
  hop : T5OpMemOk c.cfg c.orig.mem c.opPtr (tvOp c.p c.jj)
  hcur : c.cur0 + 2 ^ 30 * tvPatCost c.p < 2 ^ c.cfg.W
  hfpMin : c.cfg.minAddr ≤ c.fp
  hfpOrig : c.orig.mem.length + 2 = c.fp
  hfpS0 : c.fp + 18 ≤ c.s0.mem.length
  hMutB : ∀ a, c.Mut a → c.cfg.minAddr ≤ a ∧ a < c.fp
  hfr0 : MemFrame c.cfg.M (fun _ => False) c.orig c.s0
  hmax : c.s0.mem.length + tvEntryBodyMem c.cfg.M c.patMem ≤ c.cfg.maxMem

private theorem TvAEOk.facts {c : TvAECtx} (hc : TvAEOk c) :
    TvFacts c.cfg.M c.cfg.W c.p :=
  tvFacts_of_hyp ⟨hc.hW.2, hc.hv⟩

private theorem TvAEOk.origFr {c : TvAECtx} (hc : TvAEOk c) {Mut : ℕ → Prop}
    {env : Fin 18 → ℕ} {Δ : ℕ} {s : MiniState} (hf : c.FI Mut env Δ s) :
    MemFrame c.cfg.M (fun _ => False) c.orig s :=
  memFrame_of_alloc_frame hc.hfr0 hc.hfpOrig.symm hf.2.1 (memFrame_refl _ _ s)

private theorem TvAEOk.pm {c : TvAECtx} (hc : TvAEOk c) {Mut : ℕ → Prop}
    {env : Fin 18 → ℕ} {Δ : ℕ} {s : MiniState} (hf : c.FI Mut env Δ s) :
    TVParamsMemOk c.cfg s.mem c.P c.p :=
  tvParamsMemOk_frameFalse (hc.origFr hf) hc.hPm

private theorem TvAEOk.layout {c : TvAECtx} (hc : TvAEOk c) :
    c.base + c.p.recBits ≤ c.cfg.M ∧ c.base = 1 + c.p.n + c.jj * c.p.recBits ∧
    c.p.recBits = c.p.jBlkBits + c.p.tPosBits + 1 + c.p.rPrefLen + c.p.a * c.p.Q +
      c.p.densBits + c.p.T * c.p.trialBits :=
  ⟨(hc.facts.layout c.jj hc.hjj).1, rfl, rfl⟩

private theorem TvAEOk.w1 {c : TvAECtx} (_hc : TvAEOk c) : 1 < 2 ^ c.cfg.W :=
  lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) c.cfg.hW5)

private theorem TvAEOk.w30 {c : TvAECtx} (_hc : TvAEOk c) : 30 < 2 ^ c.cfg.W :=
  lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) c.cfg.hW5)

private theorem tvAE_pref_le (M F S : ℕ) :
    140 * M + F + 1200 ≤ 140 * M + F + 2 ^ 30 + 2 ^ 30 * S + 2000 := by
  omega

private theorem TvAEOk.pref_bud {c : TvAECtx} (hc : TvAEOk c) :
    c.s0.mem.length + (140 * c.cfg.M + fcrMem c.p.a c.p.logQ + 1200) ≤ c.cfg.maxMem :=
  le_trans (Nat.add_le_add_left (tvAE_pref_le c.cfg.M _ _) _) hc.hmax

private theorem TvAEOk.hmax' {c : TvAECtx} (hc : TvAEOk c) :
    c.s0.mem.length + (140 * c.cfg.M + fcrMem c.p.a c.p.logQ + 2 ^ 30 +
      2 ^ 30 * tvEntryStepMem c.patMem + 2000) ≤ c.cfg.maxMem :=
  hc.hmax

private theorem tvAE_env_init (P jj tblsPtr e cur opPtr : ℕ) :
    (fun j : Fin 18 => ([P, jj, tblsPtr, e, cur, opPtr] : List ℕ).getD j.1 0) =
      tvAE_env P jj tblsPtr e cur opPtr 0 0 0 0 0 0 0 0 0 0 0 0 := by
  funext j; fin_cases j <;> rfl

private theorem tvAE_upd4 {P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np v : ℕ} :
    Function.update (tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np) 4 v =
      tvAE_env P jj t e v op rb jb tp tpo cp cnt pa ok len pat bit np := by
  funext j; fin_cases j <;> rfl

private theorem tvAE_upd6 {P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np v : ℕ} :
    Function.update (tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np) 6 v =
      tvAE_env P jj t e cu op v jb tp tpo cp cnt pa ok len pat bit np := by
  funext j; fin_cases j <;> rfl

private theorem tvAE_upd7 {P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np v : ℕ} :
    Function.update (tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np) 7 v =
      tvAE_env P jj t e cu op rb v tp tpo cp cnt pa ok len pat bit np := by
  funext j; fin_cases j <;> rfl

private theorem tvAE_upd8 {P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np v : ℕ} :
    Function.update (tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np) 8 v =
      tvAE_env P jj t e cu op rb jb v tpo cp cnt pa ok len pat bit np := by
  funext j; fin_cases j <;> rfl

private theorem tvAE_upd9 {P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np v : ℕ} :
    Function.update (tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np) 9 v =
      tvAE_env P jj t e cu op rb jb tp v cp cnt pa ok len pat bit np := by
  funext j; fin_cases j <;> rfl

private theorem tvAE_upd10 {P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np v : ℕ} :
    Function.update (tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np) 10 v =
      tvAE_env P jj t e cu op rb jb tp tpo v cnt pa ok len pat bit np := by
  funext j; fin_cases j <;> rfl

private theorem tvAE_upd11 {P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np v : ℕ} :
    Function.update (tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np) 11 v =
      tvAE_env P jj t e cu op rb jb tp tpo cp v pa ok len pat bit np := by
  funext j; fin_cases j <;> rfl

private theorem tvAE_upd12 {P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np v : ℕ} :
    Function.update (tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np) 12 v =
      tvAE_env P jj t e cu op rb jb tp tpo cp cnt v ok len pat bit np := by
  funext j; fin_cases j <;> rfl

private theorem tvAE_upd13 {P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np v : ℕ} :
    Function.update (tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np) 13 v =
      tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa v len pat bit np := by
  funext j; fin_cases j <;> rfl

private theorem tvAE_upd14 {P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np v : ℕ} :
    Function.update (tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np) 14 v =
      tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok v pat bit np := by
  funext j; fin_cases j <;> rfl

private theorem tvAE_upd15 {P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np v : ℕ} :
    Function.update (tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np) 15 v =
      tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len v bit np := by
  funext j; fin_cases j <;> rfl

private theorem tvAE_upd16 {P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np v : ℕ} :
    Function.update (tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np) 16 v =
      tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat v np := by
  funext j; fin_cases j <;> rfl

private theorem tvAE_upd17 {P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np v : ℕ} :
    Function.update (tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np) 17 v =
      tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit v := by
  funext j; fin_cases j <;> rfl

private theorem tvAE_prefix1_ok (c : TvAECtx) (hc : TvAEOk c) :
    MiniStateOk c.lib
      (seqMini (seqMini (tvAE_recBaseE.compile 0) (setLocalProg 0 6))
        (seqMini (seqMini (compileArgs 0 tvAE_jBlkArgs)
            (seqMini [⟨.call, coreOffs.offReadBEData⟩] (setLocalProg 0 7)))
          (seqMini (compileArgs 0 tvAE_tPosArgs)
            (seqMini [⟨.call, coreOffs.offReadBEData⟩] (setLocalProg 0 8)))))
      c.cfg c.dataBits c.witBits
      (c.FI c.Mut (c.env c.cur0 0 0 0 0 0 0 0 0 0 0 0 0) 0)
      (c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos 0 0 0 0 0 0 0 0 0) (600 + 140 * c.cfg.M))
      (400 + 80 * c.cfg.M) := by
  obtain ⟨hlay, hbase, hrec⟩ := hc.layout
  have hMW := c.cfg.hMW
  have hpb := hc.pref_bud
  have hw := hc.facts.widths
  have hS1 : MiniStateOk c.lib (seqMini (tvAE_recBaseE.compile 0) (setLocalProg 0 6))
      c.cfg c.dataBits c.witBits
      (c.FI c.Mut (c.env c.cur0 0 0 0 0 0 0 0 0 0 0 0 0) 0)
      (c.FI c.Mut (c.env c.cur0 c.base 0 0 0 0 0 0 0 0 0 0 0) 60) 30 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 6) (e := tvAE_recBaseE)
        (envOf := fun _ => c.env c.cur0 0 0 0 0 0 0 0 0 0 0 0 0)
        (fun s hf => by
          have hP : (c.env c.cur0 0 0 0 0 0 0 0 0 0 0 0 0) 0 = c.P := rfl
          obtain ⟨e0, s0⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hf) (i := 0)
            (by decide)
          obtain ⟨e23, s23⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hf) (i := 23)
            (by decide)
          have hmc : tvAE_recBaseE.memCost = 44 := rfl
          refine ⟨hf, ?_, by have := hf.2.2; omega⟩
          dsimp only [tvAE_recBaseE, MiniExpr.safe, MiniBinSafe, MiniExpr.eval, miniBinEval]
          rw [e0, e23]
          exact ⟨isMiniBinOp_add,
            ⟨isMiniBinOp_add, hc.w1, s0, by change 1 + c.p.n < 2 ^ c.cfg.W; omega⟩,
            ⟨isMiniBinOp_mul, trivial, s23, by change c.jj * c.p.recBits < 2 ^ c.cfg.W; omega⟩,
            by change 1 + c.p.n + c.jj * c.p.recBits < 2 ^ c.cfg.W; omega⟩)
        (fun s _ hf hf' _ => by
          have hP : (c.env c.cur0 0 0 0 0 0 0 0 0 0 0 0 0) 0 = c.P := rfl
          obtain ⟨e0, _⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hf) (i := 0)
            (by decide)
          obtain ⟨e23, _⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hf) (i := 23)
            (by decide)
          have hev : tvAE_recBaseE.eval c.cfg c.witBits s.mem
              (c.env c.cur0 0 0 0 0 0 0 0 0 0 0 0 0) = c.base := by
            dsimp only [tvAE_recBaseE, MiniExpr.eval, miniBinEval]
            rw [e0, e23]; exact hbase.symm
          rw [hev] at hf'; unfold TvAECtx.env at hf' ⊢; rw [tvAE_upd6] at hf'
          have hmc : tvAE_recBaseE.memCost = 44 := rfl
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS2 : MiniStateOk c.lib
      (seqMini (compileArgs 0 tvAE_jBlkArgs)
        (seqMini [⟨.call, coreOffs.offReadBEData⟩] (setLocalProg 0 7)))
      c.cfg c.dataBits c.witBits
      (c.FI c.Mut (c.env c.cur0 c.base 0 0 0 0 0 0 0 0 0 0 0) 60)
      (c.FI c.Mut (c.env c.cur0 c.base c.jBlk 0 0 0 0 0 0 0 0 0 0)
        (330 + 140 * c.p.jBlkBits)) (160 + 80 * c.p.jBlkBits) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by have : argsTimeCost tvAE_jBlkArgs = 13 := rfl; omega)
      (miniStateOk_callSet (Mut := c.Mut) (i := 7) (argEs := tvAE_jBlkArgs)
        (envOf := fun _ => c.env c.cur0 c.base 0 0 0 0 0 0 0 0 0 0 0)
        (maxExtra := 226 + 140 * c.p.jBlkBits) (maxTime := 126 + 80 * c.p.jBlkBits)
        hc.hS.core.specReadBEData (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, hr⟩ => by rw [hr]; rfl)
        (fun s hf => by
          have hP : (c.env c.cur0 c.base 0 0 0 0 0 0 0 0 0 0 0) 0 = c.P := rfl
          obtain ⟨e15, s15⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hf) (i := 15)
            (by decide)
          have harg : evalArgs c.cfg c.witBits s.mem
              (c.env c.cur0 c.base 0 0 0 0 0 0 0 0 0 0 0) tvAE_jBlkArgs =
              [c.p.jBlkBits, c.base, 0, c.cfg.M] := by
            dsimp only [evalArgs, tvAE_jBlkArgs, List.map, MiniExpr.eval]
            rw [e15]; rfl
          have hmc : argsMemCost tvAE_jBlkArgs = 26 := rfl
          refine ⟨hf, ⟨s15, trivial, Nat.two_pow_pos _, trivial, trivial⟩,
            ⟨c.p.jBlkBits, c.base, 0, c.cfg.M, harg, hw.1, by omega, by omega, by omega⟩,
            ?_, ?_, ?_⟩
          · rw [harg]; change 6 + 4 + 14 * 4 + (c.p.jBlkBits * 140 + 160) ≤ _; omega
          · rw [harg]; change 2 + 6 * 4 + (20 + (c.p.jBlkBits + 1) * 80) ≤ _; omega
          · rw [harg, hmc]
            change s.mem.length + 26 + (6 + 4 + 14 * 4 + (c.p.jBlkBits * 140 + 160)) + 20 ≤ _
            have := hf.2.2; omega)
        (fun s _ rv hf hf' _ hp' => by
          have hP : (c.env c.cur0 c.base 0 0 0 0 0 0 0 0 0 0 0) 0 = c.P := rfl
          obtain ⟨e15, _⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hf) (i := 15)
            (by decide)
          rcases hp' with ⟨l', o', b', li', ha, hr⟩
          dsimp only [evalArgs, tvAE_jBlkArgs, List.map, MiniExpr.eval] at ha
          rw [e15] at ha
          change [c.p.jBlkBits, c.base, 0, c.cfg.M] = _ at ha
          injection ha with h1 ha; injection ha with h2 ha
          injection ha with h3 ha; injection ha with h4 _
          have h1' : c.p.jBlkBits = l' := h1; have h2' : c.base = o' := h2
          have h3' : 0 = b' := h3; have h4' : c.cfg.M = li' := h4
          rw [← h1', ← h2', ← h3', ← h4'] at hr
          have hrv : rv = c.jBlk := (tvAE_list1_inj hr).trans
            (readFinBE_tvDataX_eq_slice c.cfg c.dataBits c.p.jBlkBits c.base).symm
          rw [hrv] at hf'; unfold TvAECtx.env at hf' ⊢; rw [tvAE_upd7] at hf'
          have hmc : argsMemCost tvAE_jBlkArgs = 26 := rfl
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS3 : MiniStateOk c.lib
      (seqMini (compileArgs 0 tvAE_tPosArgs)
        (seqMini [⟨.call, coreOffs.offReadBEData⟩] (setLocalProg 0 8)))
      c.cfg c.dataBits c.witBits
      (c.FI c.Mut (c.env c.cur0 c.base c.jBlk 0 0 0 0 0 0 0 0 0 0) (330 + 140 * c.p.jBlkBits))
      (c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos 0 0 0 0 0 0 0 0 0) (600 + 140 * c.cfg.M))
      (170 + 80 * c.p.tPosBits) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by have : argsTimeCost tvAE_tPosArgs = 21 := rfl; omega)
      (miniStateOk_callSet (Mut := c.Mut) (i := 8) (argEs := tvAE_tPosArgs)
        (envOf := fun _ => c.env c.cur0 c.base c.jBlk 0 0 0 0 0 0 0 0 0 0)
        (maxExtra := 226 + 140 * c.p.tPosBits) (maxTime := 126 + 80 * c.p.tPosBits)
        hc.hS.core.specReadBEData (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, hr⟩ => by rw [hr]; rfl)
        (fun s hf => by
          have hP : (c.env c.cur0 c.base c.jBlk 0 0 0 0 0 0 0 0 0 0) 0 = c.P := rfl
          obtain ⟨e15, s15⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hf) (i := 15)
            (by decide)
          obtain ⟨e16, s16⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hf) (i := 16)
            (by decide)
          have harg : evalArgs c.cfg c.witBits s.mem
              (c.env c.cur0 c.base c.jBlk 0 0 0 0 0 0 0 0 0 0) tvAE_tPosArgs =
              [c.p.tPosBits, c.base + c.p.jBlkBits, 0, c.cfg.M] := by
            dsimp only [evalArgs, tvAE_tPosArgs, List.map, MiniExpr.eval, miniBinEval]
            rw [e15, e16]; rfl
          have hmc : argsMemCost tvAE_tPosArgs = 42 := rfl
          have hsOff : (MiniExpr.bin .add (.var 6) (slotE 0 15) : MiniExpr 18).safe c.cfg
              c.witBits s.mem (c.env c.cur0 c.base c.jBlk 0 0 0 0 0 0 0 0 0 0) := by
            dsimp only [MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
            rw [e15]; exact ⟨isMiniBinOp_add, trivial, s15,
              by change c.base + c.p.jBlkBits < 2 ^ c.cfg.W; omega⟩
          refine ⟨hf, ⟨s16, hsOff, Nat.two_pow_pos _, trivial, trivial⟩,
            ⟨c.p.tPosBits, c.base + c.p.jBlkBits, 0, c.cfg.M, harg, hw.2.1,
              by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
          · rw [harg]; change 6 + 4 + 14 * 4 + (c.p.tPosBits * 140 + 160) ≤ _; omega
          · rw [harg]; change 2 + 6 * 4 + (20 + (c.p.tPosBits + 1) * 80) ≤ _; omega
          · rw [harg, hmc]
            change s.mem.length + 42 + (6 + 4 + 14 * 4 + (c.p.tPosBits * 140 + 160)) + 20 ≤ _
            have := hf.2.2; omega)
        (fun s _ rv hf hf' _ hp' => by
          have hP : (c.env c.cur0 c.base c.jBlk 0 0 0 0 0 0 0 0 0 0) 0 = c.P := rfl
          obtain ⟨e15, _⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hf) (i := 15)
            (by decide)
          obtain ⟨e16, _⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hf) (i := 16)
            (by decide)
          rcases hp' with ⟨l', o', b', li', ha, hr⟩
          dsimp only [evalArgs, tvAE_tPosArgs, List.map, MiniExpr.eval, miniBinEval] at ha
          rw [e15, e16] at ha
          change [c.p.tPosBits, c.base + c.p.jBlkBits, 0, c.cfg.M] = _ at ha
          injection ha with h1 ha; injection ha with h2 ha
          injection ha with h3 ha; injection ha with h4 _
          have h1' : c.p.tPosBits = l' := h1; have h2' : c.base + c.p.jBlkBits = o' := h2
          have h3' : 0 = b' := h3; have h4' : c.cfg.M = li' := h4
          rw [← h1', ← h2', ← h3', ← h4'] at hr
          have hrv : rv = c.tPos := (tvAE_list1_inj hr).trans
            (readFinBE_tvDataX_eq_slice c.cfg c.dataBits c.p.tPosBits _).symm
          rw [hrv] at hf'; unfold TvAECtx.env at hf' ⊢; rw [tvAE_upd8] at hf'
          have hmc : argsMemCost tvAE_tPosArgs = 42 := rfl
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  intro code hext
  exact miniStateOk_mono
    (c := 30 + ((160 + 80 * c.p.jBlkBits) + (170 + 80 * c.p.tPosBits))) (c' := 400 + 80 * c.cfg.M)
    (fun _ h => h) (fun _ h => h) (by omega)
    (miniStateOk_seq hS1 (miniStateOk_seq hS2 hS3)) hext

private def TvAECtx.CmnOk (c : TvAECtx) (cmnPtr cnt : ℕ) (mem : List ℕ) : Prop :=
  c.s0.mem.length ≤ cmnPtr ∧ cmnPtr + 32 ≤ mem.length ∧
  cmnPtr + 32 < 2 ^ c.cfg.W ∧ cmnPtr ≠ c.cfg.M ∧ mem.getD cmnPtr 0 = cnt ∧
  (c.cmn.length > 30 → 30 < cnt) ∧
  (c.cmn.length ≤ 30 → cnt = c.cmn.length ∧ TVCmnMemOk c.cfg mem cmnPtr c.cmn)

private theorem tvAE_prefix2_ok (c : TvAECtx) (hc : TvAEOk c) :
    let Δp := 800 + 140 * c.cfg.M + fcrMem c.p.a c.p.logQ
    MiniStateOk c.lib
      (seqMini (seqMini (tvAE_tPolyE.compile 0) (setLocalProg 0 9))
        (seqMini (seqMini (compileArgs 0 tvAE_fcrArgs)
            (seqMini [⟨.call, cmnOffs.offFindCommonRows⟩] (setLocalProg 0 10)))
          (seqMini (tvAE_cntE.compile 0) (setLocalProg 0 11))))
      c.cfg c.dataBits c.witBits
      (c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos 0 0 0 0 0 0 0 0 0) (600 + 140 * c.cfg.M))
      (fun s => ∃ cmnPtr cnt, c.CmnOk cmnPtr cnt s.mem ∧
        c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly cmnPtr cnt 0 0 0 0 0 0) Δp s)
      (100 + fcrTime c.p.a c.p.logQ) := by
  intro Δp
  have hpb := hc.pref_bud
  have hf := hc.facts
  have htpLt : c.tPoly < 2 ^ c.cfg.W :=
    lt_trans (tvAE_targetPoly_lt hc.hpv hc.hjj).2.2 hf.hD.2.2
  have hS4 : MiniStateOk c.lib (seqMini (tvAE_tPolyE.compile 0) (setLocalProg 0 9))
      c.cfg c.dataBits c.witBits
      (c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos 0 0 0 0 0 0 0 0 0) (600 + 140 * c.cfg.M))
      (c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly 0 0 0 0 0 0 0 0)
        (650 + 140 * c.cfg.M)) 25 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 9) (e := tvAE_tPolyE)
        (envOf := fun _ => c.env c.cur0 c.base c.jBlk c.tPos 0 0 0 0 0 0 0 0 0)
        (fun s hfi => by
          have hP : (c.env c.cur0 c.base c.jBlk c.tPos 0 0 0 0 0 0 0 0 0) 0 = c.P := rfl
          obtain ⟨e17, s17⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hfi) (i := 17)
            (by decide)
          have hmc : tvAE_tPolyE.memCost = 34 := rfl
          have hrp : c.p.slot 17 = c.p.wT + c.p.wH := rfl
          have htp : c.jBlk * (c.p.wT + c.p.wH) + c.tPos = c.tPoly := rfl
          refine ⟨hfi, ?_, by have := hfi.2.2; omega⟩
          dsimp only [tvAE_tPolyE, MiniExpr.safe, MiniBinSafe, MiniExpr.eval, miniBinEval]
          rw [e17, hrp]
          exact ⟨isMiniBinOp_add,
            ⟨isMiniBinOp_mul, trivial, s17,
              by change c.jBlk * (c.p.wT + c.p.wH) < 2 ^ c.cfg.W; omega⟩,
            trivial, by change c.jBlk * (c.p.wT + c.p.wH) + c.tPos < 2 ^ c.cfg.W; omega⟩)
        (fun s _ hfi hf' _ => by
          have hP : (c.env c.cur0 c.base c.jBlk c.tPos 0 0 0 0 0 0 0 0 0) 0 = c.P := rfl
          obtain ⟨e17, _⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hfi) (i := 17)
            (by decide)
          have hev : tvAE_tPolyE.eval c.cfg c.witBits s.mem
              (c.env c.cur0 c.base c.jBlk c.tPos 0 0 0 0 0 0 0 0 0) = c.tPoly := by
            dsimp only [tvAE_tPolyE, MiniExpr.eval, miniBinEval]
            rw [e17]; rfl
          rw [hev] at hf'; unfold TvAECtx.env at hf' ⊢; rw [tvAE_upd9] at hf'
          have hmc : tvAE_tPolyE.memCost = 34 := rfl
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hFcrSpec := tvAE_fcrSpec hc.hS.field.specEvalDeg30
    hc.hS.cmn.specFindCommonRows.1 hc.hS.cmn.specFindCommonRows.2.1
  let Mid5 : MiniState → Prop := fun s => ∃ cmnPtr,
    c.s0.mem.length ≤ cmnPtr ∧ cmnPtr + 32 ≤ s.mem.length ∧
    (c.cmn.length > 30 → 30 < s.mem.getD cmnPtr 0) ∧
    (c.cmn.length ≤ 30 → s.mem.getD cmnPtr 0 = c.cmn.length ∧
      ∀ j (hj : j < c.cmn.length), s.mem.getD (cmnPtr + 1 + j) 0 = (c.cmn[j]'hj).val) ∧
    c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly cmnPtr 0 0 0 0 0 0 0)
      (730 + 140 * c.cfg.M + fcrMem c.p.a c.p.logQ) s
  have hS5 : MiniStateOk c.lib
      (seqMini (compileArgs 0 tvAE_fcrArgs)
        (seqMini [⟨.call, cmnOffs.offFindCommonRows⟩] (setLocalProg 0 10)))
      c.cfg c.dataBits c.witBits
      (c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly 0 0 0 0 0 0 0 0)
        (650 + 140 * c.cfg.M))
      Mid5 (40 + fcrTime c.p.a c.p.logQ) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by have : argsTimeCost tvAE_fcrArgs = 29 := rfl; omega)
      (miniStateOk_callSet (Mut := c.Mut) (i := 10) (argEs := tvAE_fcrArgs)
        (envOf := fun _ => c.env c.cur0 c.base c.jBlk c.tPos c.tPoly 0 0 0 0 0 0 0 0)
        (maxExtra := fcrMem c.p.a c.p.logQ) (maxTime := fcrTime c.p.a c.p.logQ) hFcrSpec
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
        (fun m0 m1 m2 a res h01 _ ⟨iQ, lQ, aa, p1, p2, cp, ha, hr, hlo, hhi, h1, h2⟩ =>
          ⟨iQ, lQ, aa, p1, p2, cp, ha, hr, le_trans h01.1 hlo, hhi, h1, h2⟩)
        (fun m0 m1 m2 a res hfpM hfpL hfm ⟨iQ, lQ, aa, p1, p2, cp, ha, hr, hlo, hhi, h1, h2⟩ => by
          have hMin := c.cfg.minAddr_ge
          have hEq : ∀ x, cp ≤ x → x < cp + 32 → m2.mem.getD x 0 = m1.mem.getD x 0 :=
            fun x hx1 hx2 => tvAE_getD_of_memFrame hfm (by omega) (by omega) (by omega)
          refine ⟨iQ, lQ, aa, p1, p2, cp, ha, hr, hlo, le_trans hhi hfm.1,
            fun hg => by rw [hEq cp le_rfl (by omega)]; exact h1 hg, fun hl => ?_⟩
          obtain ⟨hc1, hc2⟩ := h2 hl
          exact ⟨by rw [hEq cp le_rfl (by omega)]; exact hc1,
            fun j hj => by rw [hEq (cp + 1 + j) (by omega) (by omega)]; exact hc2 j hj⟩)
        (fun _ _ _ _ ⟨_, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
        (fun s hfi => by
          have hP : (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly 0 0 0 0 0 0 0 0) 0 = c.P := rfl
          obtain ⟨e25, s25⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hfi) (i := 25)
            (by decide)
          obtain ⟨e18, s18⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hfi) (i := 18)
            (by decide)
          obtain ⟨e8, s8⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hfi) (i := 8)
            (by decide)
          have harg : evalArgs c.cfg c.witBits s.mem
              (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly 0 0 0 0 0 0 0 0) tvAE_fcrArgs =
              [c.p.irredQ, c.p.logQ, c.p.a, c.e, c.tPoly] := by
            dsimp only [evalArgs, tvAE_fcrArgs, List.map, MiniExpr.eval]
            rw [e25, e18, e8]; rfl
          have hmc : argsMemCost tvAE_fcrArgs = 58 := rfl
          refine ⟨hfi, ⟨s25, s18, s8, trivial, trivial, trivial⟩,
            ⟨c.p.irredQ, c.p.logQ, c.p.a, c.e, c.tPoly, harg, hf.irredQ.1, hf.irredQ.2,
              hf.aQ, hf.logQW, lt_trans hc.he hf.hD.2.2, htpLt⟩,
            by rw [harg]; exact le_rfl, by rw [harg]; exact le_rfl, ?_⟩
          rw [harg, hmc]
          change s.mem.length + 58 + fcrMem c.p.a c.p.logQ + 20 ≤ c.cfg.maxMem
          have := hfi.2.2; omega)
        (fun s s' rv hfi hf' _ hp' => by
          have hP : (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly 0 0 0 0 0 0 0 0) 0 = c.P := rfl
          obtain ⟨e25, _⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hfi) (i := 25)
            (by decide)
          obtain ⟨e18, _⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hfi) (i := 18)
            (by decide)
          obtain ⟨e8, _⟩ := slotE_eval_safe (witBits := c.witBits) hP (hc.pm hfi) (i := 8)
            (by decide)
          rcases hp' with ⟨iQ, lQ, aa, p1, p2, cp, ha, hr, hlo, hhi, h1, h2⟩
          dsimp only [evalArgs, tvAE_fcrArgs, List.map, MiniExpr.eval] at ha
          rw [e25, e18, e8] at ha
          change [c.p.irredQ, c.p.logQ, c.p.a, c.e, c.tPoly] = _ at ha
          injection ha with x1 ha; injection ha with x2 ha
          injection ha with x3 ha; injection ha with x4 ha; injection ha with x5 _
          have x1' : iQ = c.p.irredQ := x1.symm; have x2' : lQ = c.p.logQ := x2.symm
          have x3' : aa = c.p.a := x3.symm; have x4' : p1 = c.e := x4.symm
          have x5' : p2 = c.tPoly := x5.symm
          subst x1' x2' x3' x4' x5'
          rw [tvAE_list1_inj hr] at hf'
          unfold TvAECtx.env at hf'; rw [tvAE_upd10] at hf'
          have hmc : argsMemCost tvAE_fcrArgs = 58 := rfl
          have hcmnEq : findCommonRows c.p.irredQ c.p.logQ c.p.a c.e c.tPoly = c.cmn := by
            unfold TvAECtx.cmn TvAECtx.tPoly tvCmn; rfl
          rw [hcmnEq] at h1 h2
          exact ⟨cp, le_trans hfi.2.1.1 hlo, hhi, h1, h2,
            hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS6 : MiniStateOk c.lib (seqMini (tvAE_cntE.compile 0) (setLocalProg 0 11))
      c.cfg c.dataBits c.witBits Mid5
      (fun s => ∃ cmnPtr cnt, c.CmnOk cmnPtr cnt s.mem ∧
        c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly cmnPtr cnt 0 0 0 0 0 0) Δp s) 15 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 11) (e := tvAE_cntE) (envOf := readEnv c.fp 18)
        (fun s ⟨cp, hlo, hhi, _, _, hfi⟩ => by
          rw [miniFrameOk_readEnv_eq hfi.1]
          have hMin := c.cfg.minAddr_ge; have hfpM := hc.hfpMin; have hfpS := hc.hfpS0
          have hmc : tvAE_cntE.memCost = 10 := rfl
          exact ⟨hfi, ⟨trivial, by change cp < s.mem.length; omega,
            by change cp ≠ c.cfg.M; omega⟩, by have := hfi.2.2; omega⟩)
        (fun s s' ⟨cp, hlo, hhi, h1, h2, hfi⟩ hf' hfr' => by
          rw [miniFrameOk_readEnv_eq hfi.1] at hf'
          have hev : tvAE_cntE.eval c.cfg c.witBits s.mem
              (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly cp 0 0 0 0 0 0 0) = s.mem.getD cp 0 := rfl
          rw [hev] at hf'
          unfold TvAECtx.env at hf'; rw [tvAE_upd11] at hf'
          have hMin := c.cfg.minAddr_ge; have hfpM := hc.hfpMin; have hfpS := hc.hfpS0
          have hmc : tvAE_cntE.memCost = 10 := rfl
          have hEq : ∀ x, cp ≤ x → x < cp + 32 → s'.mem.getD x 0 = s.mem.getD x 0 :=
            fun x hx1 hx2 => tvAE_getD_of_memFrame hfr' (by omega) (by omega) (by omega)
          have h32s' : cp + 32 ≤ s'.mem.length := le_trans hhi hfr'.1
          have h32W : cp + 32 < 2 ^ c.cfg.W :=
            lt_trans (by have := hf'.2.2; omega) c.cfg.hMaxW
          refine ⟨cp, s.mem.getD cp 0, ⟨hlo, h32s', h32W, by omega, hEq cp le_rfl (by omega),
            h1, fun hl => ?_⟩, hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩
          obtain ⟨hc1, hc2⟩ := h2 hl
          exact ⟨hc1, hl, h32W, by omega, by omega, by rw [hEq cp le_rfl (by omega)]; exact hc1,
            fun j hj => ⟨by omega, by omega,
              by rw [hEq (cp + 1 + j) (by omega) (by omega)]; exact hc2 j hj⟩⟩))
  intro code hext
  exact miniStateOk_mono
    (c := 25 + ((40 + fcrTime c.p.a c.p.logQ) + 15)) (c' := 100 + fcrTime c.p.a c.p.logQ)
    (fun _ h => h) (fun _ h => h) (by omega)
    (miniStateOk_seq hS4 (miniStateOk_seq hS5 hS6)) hext

private theorem tvAE_else_ok (c : TvAECtx) (hc : TvAEOk c) :
    let Δp := 800 + 140 * c.cfg.M + fcrMem c.p.a c.p.logQ
    MiniStateOk c.lib tvAE_ret c.cfg c.dataBits c.witBits
      (fun s => ∃ cmnPtr cnt, c.CmnOk cmnPtr cnt s.mem ∧ 30 < cnt ∧
        c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly cmnPtr cnt 0 0 0 0 0 0)
          (Δp + 12) s)
      c.Post 25 := by
  intro Δp
  have hpb := hc.pref_bud
  let PE : MiniState → Prop := fun s => ∃ cmnPtr cnt, c.CmnOk cmnPtr cnt s.mem ∧ 30 < cnt ∧
    c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly cmnPtr cnt 0 0 0 0 0 0) (Δp + 12) s
  have hR : MiniExecBlockOk c.lib (tvAE_return4Vars 13 4 12 14) c.cfg c.dataBits c.witBits PE
      (fun s s' => let env := readEnv c.fp 18 s
        MiniMachineOk c.cfg c.Mut c.dataBits c.witBits s'
          ([env 13, env 4, env 12, env 14] ++ c.vs) c.cs ∧
        MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 18) c.s0 s' ∧
        MemFrame c.cfg.M (fun _ => False) s s' ∧
        s'.mem.length ≤ c.s0.mem.length + (Δp + 12) + 48 ∧
        s'.mem.length + 4 ≤ c.cfg.maxMem)
      (fun _ => 21) :=
    tvAE_return4Vars_ok (lib := c.lib) (Mut := c.Mut) (OrigMut := c.Mut)
      (P := PE) (envOf := readEnv c.fp 18) 13 4 12 14 (fun _ h => h) hc.hMutB
      (fun s ⟨_, _, _, _, hfi⟩ => by
        rw [miniFrameOk_readEnv_eq hfi.1]; exact ⟨hfi, by have := hfi.2.2; omega⟩)
  have h21 : MiniStateOk c.lib tvAE_ret c.cfg c.dataBits c.witBits PE c.Post 21 := by
    dsimp only [tvAE_ret]
    intro code hext off ms b rem hcl hrel hlen hpc hp hcont
    refine hR hext hcl hrel hlen hpc hp fun s' hpc' ⟨hok', hfr0', _, hml', hmax'⟩ => ?_
    rcases hp with ⟨cmnPtr, cnt, hcmn, hgt, hfi⟩
    rw [miniFrameOk_readEnv_eq hfi.1] at hok'
    have hclGt : c.cmn.length > 30 := by
      by_contra hle; have := (hcmn.2.2.2.2.2.2 (by omega)).1; omega
    have hbm : Δp + 12 + 48 ≤ tvEntryBodyMem c.cfg.M c.patMem := by
      dsimp only [Δp]; unfold tvEntryBodyMem TvAECtx.p; omega
    have hok0 : MiniMachineOk c.cfg c.Mut c.dataBits c.witBits s'
        ([0, c.cur0, 0, 0] ++ c.vs) c.cs := hok'
    refine hcont s' hpc' ⟨[0, c.cur0, 0, 0], hok0, hfr0', by omega, hmax',
      c.P, c.jj, c.tblsPtr, c.e, c.cur0, c.opPtr, rfl, fun st _ _ => ?_⟩
    have hgt' := tvAE_entryRes_gt30 (w := c.w) (stored := st) (cur := c.cur0) hclGt
    dsimp only [TvAECtx.x, TvAECtx.w, TvAECtx.p] at hgt'
    rw [hgt']
    exact ⟨0, 0, rfl, Nat.le_add_right _ _, Nat.two_pow_pos _, fun _ => rfl, fun _ h => by cases h⟩
  intro code hext
  exact miniStateOk_mono (c := 21) (c' := 25) (fun _ h => h) (fun _ h => h) (by decide) h21 hext

private def TvAECtx.LoopSpec (c : TvAECtx) (patArr ok cur len k : ℕ) (mem : List ℕ) : Prop :=
  ∀ st, c.ValidSt st →
    let acc := tvAE_patFold c.cfg.M c.x c.w c.p c.jj st c.e c.cmn c.cur0 k
    ok = (if acc.1 then 1 else 0) ∧ cur = acc.2.1 ∧ len = acc.2.2.size ∧
    (acc.1 = true → len = k) ∧ len ≤ k ∧ cur ≤ c.cur0 + k * tvPatCost c.p ∧
    ∀ i, i < len → mem.getD (patArr + i) 0 = if acc.2.2.getD i false then 1 else 0

private def TvAECtx.Mut' (c : TvAECtx) (patArr nPat : ℕ) : ℕ → Prop :=
  fun a => c.Mut a ∨ (patArr ≤ a ∧ a < patArr + nPat)

private def TvAECtx.Δ0 (c : TvAECtx) (nPat : ℕ) : ℕ :=
  900 + 140 * c.cfg.M + fcrMem c.p.a c.p.logQ + nPat

private theorem tvAE_loopStep_false {c : TvAECtx} {patArr cur len k : ℕ} {mem : List ℕ}
    (hs : c.LoopSpec patArr 0 cur len k mem) : c.LoopSpec patArr 0 cur len (k + 1) mem := by
  intro st hst
  obtain ⟨hok, hcur, hlen, htr, hlk, hcb, hmem⟩ := hs st hst
  dsimp only
  rw [tvAE_patFold_succ]
  cases hacc : (tvAE_patFold c.cfg.M c.x c.w c.p c.jj st c.e c.cmn c.cur0 k) with
  | mk b rest =>
    rcases rest with ⟨ac, aa⟩
    rw [hacc] at hok hcur hlen htr hmem
    cases b
    · rw [tvAE_patStep_false]
      have hcb' : cur ≤ c.cur0 + (k + 1) * tvPatCost c.p := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact ⟨hok, hcur, hlen, (fun h => by cases h), by omega, hcb', hmem⟩
    · simp at hok

private theorem tvAE_patArgs_eval (cfg : MiniCfg) (wb : ℕ → Bool) (mem : List ℕ)
    (P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np : ℕ) :
    evalArgs cfg wb mem (tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np)
      tvAE_patArgs = [P, jj, t, e, cp, pat, cu, op] := rfl

private theorem tvAE_patArgs_safe (cfg : MiniCfg) (wb : ℕ → Bool) (mem : List ℕ)
    (env : Fin 18 → ℕ) : argsSafe cfg wb mem env tvAE_patArgs :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem tvAE_patArgs_mc : argsMemCost tvAE_patArgs = 64 := rfl
private theorem tvAE_patArgs_tc : argsTimeCost tvAE_patArgs = 32 := rfl

private theorem tvAE_upd_pat
    {P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np ok' cur' bit' : ℕ} :
    Function.update (Function.update (Function.update
      (tvAE_env P jj t e cu op rb jb tp tpo cp cnt pa ok len pat bit np) 13 ok') 4 cur') 16 bit' =
      tvAE_env P jj t e cur' op rb jb tp tpo cp cnt pa ok' len pat bit' np := by
  rw [tvAE_upd13, tvAE_upd4, tvAE_upd16]

private theorem tvAE_patRes_three {cfg : MiniCfg} {db wb : ℕ → Bool} {m0 args m1 res : List ℕ}
    (hp : TVPatPre cfg db m0 args) (hq : TVPatPost cfg db wb m0 args m1 res) :
    ∃ r0 r1 r2, res = [r0, r1, r2] := by
  rcases hp with ⟨_, _, _, _, _, _, _, _, rfl, _, _, _, _, _, ⟨st, hst, hsh⟩, _⟩
  rcases hq with ⟨_, _, _, _, _, _, _, _, ha', hr⟩
  injection ha' with e1 ha'; injection ha' with e2 ha'; injection ha' with e3 ha'
  injection ha' with e4 ha'; injection ha' with e5 ha'; injection ha' with e6 ha'
  injection ha' with e7 ha'; injection ha' with e8 _
  subst e1 e2 e3 e4 e5 e6 e7 e8
  exact ⟨_, _, _, (hr st hst hsh).1⟩

private theorem tvAE_patPost_unpack {cfg : MiniCfg} {db wb : ℕ → Bool}
    {m0 m' : List ℕ} {P jj tp e cp pt cu op ok' cur' bit' : ℕ}
    (hp : TVPatPost cfg db wb m0 [P, jj, tp, e, cp, pt, cu, op] m' [ok', cur', bit']) :
    ∀ st, StoredTblsMemOk cfg m0 tp jj (tvParams cfg.M).tblEntries st →
      TVStoredShape cfg db jj st →
      let r := tvPatRes cfg.M (tvDataX cfg db) (tvWitList cfg wb) (tvParams cfg.M) jj
        st e (tvCmn cfg.M (tvDataX cfg db) (tvParams cfg.M) jj e) cu pt
      ok' = (if r.1 then 1 else 0) ∧ cur' = r.2.1 ∧ bit' = (if r.2.2 then 1 else 0) ∧
      r.2.1 ≤ cu + tvPatCost (tvParams cfg.M) := by
  rcases hp with ⟨_, _, _, _, _, _, _, _, ha', hres⟩
  injection ha' with e1 ha'; injection ha' with e2 ha'; injection ha' with e3 ha'
  injection ha' with e4 ha'; injection ha' with e5 ha'; injection ha' with e6 ha'
  injection ha' with e7 ha'; injection ha' with e8 _
  subst e1 e2 e3 e4 e5 e6 e7 e8
  intro st hst hsh
  obtain ⟨hr1, hr2⟩ := hres st hst hsh
  injection hr1 with r1 hr1; injection hr1 with r2 hr1; injection hr1 with r3 _
  exact ⟨r1, r2, r3, hr2⟩

private theorem tvAE_callBranch_pre {c : TvAECtx} (hc : TvAEOk c)
    {cmnPtr patArr k cur ok len bit Δs : ℕ} {s : MiniState}
    (hk : k < 2 ^ c.cmn.length) (hk30 : k + 1 ≤ 2 ^ 30)
    (hbud : c.s0.mem.length + (Δs + c.patMem + 200) ≤ c.cfg.maxMem)
    (hcmn : TVCmnMemOk c.cfg s.mem cmnPtr c.cmn)
    (hls : c.LoopSpec patArr ok cur len k s.mem)
    (hfi : c.FI (c.Mut' patArr (2 ^ c.cmn.length))
      (c.env cur c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr ok len k bit
        (2 ^ c.cmn.length)) Δs s) :
    let args := evalArgs c.cfg c.witBits s.mem (readEnv c.fp 18 s) tvAE_patArgs
    FrameInv c.cfg (c.Mut' patArr (2 ^ c.cmn.length)) c.dataBits c.witBits c.fp 18 c.s0
      (readEnv c.fp 18 s) c.vs c.cs Δs s ∧
    argsSafe c.cfg c.witBits s.mem (readEnv c.fp 18 s) tvAE_patArgs ∧
    TVPatPre c.cfg c.dataBits s.mem args ∧
    c.patMem ≤ c.patMem ∧ c.patTime ≤ c.patTime ∧
    s.mem.length + argsMemCost tvAE_patArgs + c.patMem + 46 ≤ c.cfg.maxMem := by
  dsimp only
  rw [miniFrameOk_readEnv_eq hfi.1, tvAE_patArgs_mc]
  have hev : evalArgs c.cfg c.witBits s.mem
      (c.env cur c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr ok len k bit
        (2 ^ c.cmn.length)) tvAE_patArgs =
      [c.P, c.jj, c.tblsPtr, c.e, cmnPtr, k, cur, c.opPtr] := rfl
  rw [hev]
  have hfrO := hc.origFr hfi
  have hcb := (hls c.stored0 hc.hst0).2.2.2.2.2.1
  have hmul := Nat.mul_le_mul_right (tvPatCost c.p) hk30
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hcuW : cur + tvPatCost c.p < 2 ^ c.cfg.W := by have := hc.hcur; omega
  exact ⟨hfi, tvAE_patArgs_safe _ _ _ _,
    ⟨c.P, c.jj, c.tblsPtr, c.e, cmnPtr, k, cur, c.opPtr, rfl,
      tvParamsMemOk_frameFalse hfrO hc.hPm, hc.hv, hc.hjj, hc.he, hc.hpv,
      ⟨c.stored0, storedTblsMemOk_frameFalse hfrO hc.hst0.1, hc.hst0.2⟩,
      hcmn, hk, tvAE_t5Op_frameFalse hfrO hc.hop, hcuW⟩,
    le_rfl, le_rfl, by have := hfi.2.2; omega⟩

private theorem tvAE_callBranch_post {c : TvAECtx} (hc : TvAEOk c)
    {cmnPtr patArr k cur ok len bit ok' cur' bit' Δs : ℕ} {s s' : MiniState}
    (hcs0 : c.s0.mem.length ≤ cmnPtr) (hcpPa : cmnPtr + 32 ≤ patArr)
    (hk : k < 2 ^ c.cmn.length) (hoknz : ok ≠ 0)
    (hcmn : TVCmnMemOk c.cfg s.mem cmnPtr c.cmn)
    (hpaLen : patArr + 2 ^ c.cmn.length ≤ s.mem.length)
    (hls : c.LoopSpec patArr ok cur len k s.mem)
    (hfi : c.FI (c.Mut' patArr (2 ^ c.cmn.length))
      (c.env cur c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr ok len k bit
        (2 ^ c.cmn.length)) Δs s)
    (hf' : FrameInv c.cfg (c.Mut' patArr (2 ^ c.cmn.length)) c.dataBits c.witBits c.fp 18 c.s0
      (Function.update (Function.update (Function.update
        (readEnv c.fp 18 s) 13 ok') 4 cur') 16 bit') c.vs c.cs
      (Δs + argsMemCost tvAE_patArgs + c.patMem + 32) s')
    (hfm : MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 18) s s')
    (hp' : TVPatPost c.cfg c.dataBits c.witBits s.mem
      (evalArgs c.cfg c.witBits s.mem (readEnv c.fp 18 s) tvAE_patArgs) s'.mem
      [ok', cur', bit']) :
    TVCmnMemOk c.cfg s'.mem cmnPtr c.cmn ∧ patArr + 2 ^ c.cmn.length ≤ s'.mem.length ∧
    c.LoopSpec patArr 1 cur k k s'.mem ∧
    (∀ st, c.ValidSt st → let r := tvPatRes c.cfg.M c.x c.w c.p c.jj st c.e c.cmn cur k
      ok' = (if r.1 then 1 else 0) ∧ cur' = r.2.1 ∧ bit' = (if r.2.2 then 1 else 0) ∧
      r.2.1 ≤ cur + tvPatCost c.p) ∧
    c.FI (c.Mut' patArr (2 ^ c.cmn.length))
      (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr
        ok' k k bit' (2 ^ c.cmn.length)) (Δs + c.patMem + 96) s' := by
  have hMin := c.cfg.minAddr_ge; have hfpM := hc.hfpMin; have hfpS := hc.hfpS0
  rw [miniFrameOk_readEnv_eq hfi.1] at hf' hp'
  have h0 := hls c.stored0 hc.hst0
  have hokEq := h0.1
  have hbT : (tvAE_patFold c.cfg.M c.x c.w c.p c.jj c.stored0 c.e c.cmn c.cur0 k).1 = true := by
    cases hb : (tvAE_patFold c.cfg.M c.x c.w c.p c.jj c.stored0 c.e c.cmn c.cur0 k).1
    · rw [hb] at hokEq; exact absurd hokEq hoknz
    · rfl
  obtain rfl : ok = 1 := by rw [hbT] at hokEq; exact hokEq
  obtain rfl : len = k := h0.2.2.2.1 hbT
  unfold TvAECtx.env at hf' hp'
  rw [tvAE_upd_pat, tvAE_patArgs_mc] at hf'
  rw [tvAE_patArgs_eval] at hp'
  have hup := tvAE_patPost_unpack hp'
  have hfrO := hc.origFr hfi
  have hcmn32 : cmnPtr + 32 ≤ s.mem.length :=
    le_trans hcpPa (le_trans (Nat.le_add_right _ _) hpaLen)
  refine ⟨tvAE_cmn_frameMut hfm (le_trans hc.hfpS0 hcs0) hcmn32 hcmn,
    le_trans hpaLen hfm.1, fun st hst => ?_, fun st hst => ?_,
    hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hls st hst
    exact ⟨a1, a2, a3, a4, a5, a6, fun i hi => by
      have hlt : patArr + i < s.mem.length :=
        lt_of_lt_of_le (Nat.add_lt_add_left (lt_trans hi hk) patArr) hpaLen
      rw [tvAE_getD_of_memFrame hfm hlt (by omega) (by omega), a7 i hi]⟩
  · exact hup st (storedTblsMemOk_frameFalse hfrO hst.1) hst.2

private theorem tvAE_callBranch_call_ok (c : TvAECtx) (hc : TvAEOk c)
    (cmnPtr patArr k : ℕ) (hcl : c.cmn.length ≤ 30) (hcs0 : c.s0.mem.length ≤ cmnPtr)
    (hcpPa : cmnPtr + 32 ≤ patArr) (hk : k < 2 ^ c.cmn.length) :
    let nPat := 2 ^ c.cmn.length
    let Mut' := c.Mut' patArr nPat
    let Δs := c.Δ0 nPat + k * tvEntryStepMem c.patMem + 26
    MiniStateOk c.lib (tvAE_callSet3 c.patOff tvAE_patArgs 13 4 16) c.cfg c.dataBits c.witBits
      (fun s => ∃ cur ok len bit, ok ≠ 0 ∧
        TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧ patArr + nPat ≤ s.mem.length ∧
        c.LoopSpec patArr ok cur len k s.mem ∧
        c.FI Mut' (c.env cur c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr
          ok len k bit nPat) Δs s)
      (fun s => ∃ cur ok' cur' bit',
        TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧ patArr + nPat ≤ s.mem.length ∧
        c.LoopSpec patArr 1 cur k k s.mem ∧
        (∀ st, c.ValidSt st → let r := tvPatRes c.cfg.M c.x c.w c.p c.jj st c.e c.cmn cur k
          ok' = (if r.1 then 1 else 0) ∧ cur' = r.2.1 ∧ bit' = (if r.2.2 then 1 else 0) ∧
          r.2.1 ≤ cur + tvPatCost c.p) ∧
        c.FI Mut' (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr
          ok' k k bit' nPat) (Δs + c.patMem + 96) s)
      (c.patTime + 49) := by
  intro nPat Mut' Δs
  have hnp30 : nPat ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hcl
  have hk30 : k + 1 ≤ 2 ^ 30 := by omega
  have hbud : c.s0.mem.length + (Δs + c.patMem + 200) ≤ c.cfg.maxMem := by
    have hmul := Nat.mul_le_mul_right (tvEntryStepMem c.patMem) hk30
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hm := hc.hmax'
    dsimp only [Δs, TvAECtx.Δ0, tvEntryStepMem] at hm hmul ⊢; omega
  let PreC : MiniState → Prop := fun s => ∃ cur ok len bit, ok ≠ 0 ∧
    TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧ patArr + nPat ≤ s.mem.length ∧
    c.LoopSpec patArr ok cur len k s.mem ∧
    c.FI Mut' (c.env cur c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr
      ok len k bit nPat) Δs s
  let PostC : MiniState → Prop := fun s => ∃ cur ok' cur' bit',
    TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧ patArr + nPat ≤ s.mem.length ∧
    c.LoopSpec patArr 1 cur k k s.mem ∧
    (∀ st, c.ValidSt st → let r := tvPatRes c.cfg.M c.x c.w c.p c.jj st c.e c.cmn cur k
      ok' = (if r.1 then 1 else 0) ∧ cur' = r.2.1 ∧ bit' = (if r.2.2 then 1 else 0) ∧
      r.2.1 ≤ cur + tvPatCost c.p) ∧
    c.FI Mut' (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr
      ok' k k bit' nPat) (Δs + c.patMem + 96) s
  have hCall : MiniStateOk c.lib (tvAE_callSet3 c.patOff tvAE_patArgs 13 4 16)
      c.cfg c.dataBits c.witBits PreC PostC (argsTimeCost tvAE_patArgs + c.patTime + 17) :=
    tvAE_callSet3_ok (Mut := Mut') (s0 := c.s0) (vs := c.vs) (cs := c.cs)
      (i0 := 13) (i1 := 4) (i2 := 16) (argEs := tvAE_patArgs)
      (P := PreC) (Q := PostC) (envOf := readEnv c.fp 18) (Δ := Δs)
      (maxExtra := c.patMem) (maxTime := c.patTime) hc.hPat
      (fun _ _ _ hfr hp => tvAE_patPre_frameFalse hfr hp)
      (fun _ _ _ _ _ h01 hp => tvAE_patPost_frameFalse h01 hp)
      (fun _ _ _ _ _ hp => hp) (fun _ _ _ _ hp hq => tvAE_patRes_three hp hq)
      (fun _ ⟨_, _, _, _, _, hcmn, _, hls, hfi⟩ =>
        tvAE_callBranch_pre hc hk hk30 hbud hcmn hls hfi)
      (fun _ _ ok' cur' bit' ⟨cur, _, _, _, hoknz, hcmn, hpaLen, hls, hfi⟩ hf' hfm hp' =>
        ⟨cur, ok', cur', bit',
          tvAE_callBranch_post hc hcs0 hcpPa hk hoknz hcmn hpaLen hls hfi hf' hfm hp'⟩)
  intro code hext
  exact miniStateOk_mono (c := argsTimeCost tvAE_patArgs + c.patTime + 17) (c' := c.patTime + 49)
    (fun _ h => h) (fun _ h => h) (by rw [tvAE_patArgs_tc]; omega) hCall hext

private theorem tvAE_loopSpec_push {c : TvAECtx} {patArr k cur ok' cur' bit' : ℕ}
    {m m' : List ℕ} (hMin : c.cfg.M + 2 ≤ patArr) (hpaLen : patArr + k < m.length)
    (hpres : ∀ idx, idx < m.length → idx ≠ patArr + k → idx ≠ c.cfg.M → m'[idx]? = m[idx]?)
    (hset : m'[patArr + k]? = some (if bit' = 1 then 1 else 0)) (hbit : bit' ≤ 1)
    (hls : c.LoopSpec patArr 1 cur k k m)
    (hpr : ∀ st, c.ValidSt st → let r := tvPatRes c.cfg.M c.x c.w c.p c.jj st c.e c.cmn cur k
      ok' = (if r.1 then 1 else 0) ∧ cur' = r.2.1 ∧ bit' = (if r.2.2 then 1 else 0) ∧
      r.2.1 ≤ cur + tvPatCost c.p) :
    c.LoopSpec patArr ok' cur' (k + 1) (k + 1) m' := by
  intro st hst
  obtain ⟨hok, hcur, hlen, _, _, hcb, hmem⟩ := hls st hst
  obtain ⟨ro, rc, rb, rcb⟩ := hpr st hst
  dsimp only
  rw [tvAE_patFold_succ]
  cases hacc : (tvAE_patFold c.cfg.M c.x c.w c.p c.jj st c.e c.cmn c.cur0 k) with
  | mk b rest =>
    rcases rest with ⟨ac, aa⟩
    rw [hacc] at hok hcur hlen hmem
    dsimp only at hok hcur hlen hmem
    cases b
    · simp at hok
    · subst hcur
      rw [tvAE_patStep_push]
      dsimp only
      refine ⟨ro, rc, by rw [Array.size_push]; omega, (fun _ => rfl), le_rfl,
        by rw [Nat.add_mul, Nat.one_mul]; omega, fun i hi => ?_⟩
      rw [tvAE_array_push_getD]
      by_cases hik : i < k
      · have hia : i < aa.size := by omega
        rw [if_pos hia, List.getD_eq_getElem?_getD,
          hpres _ (by omega) (by omega) (by omega), ← List.getD_eq_getElem?_getD]
        exact hmem i hik
      · obtain rfl : i = k := by omega
        have hnia : ¬ i < aa.size := by omega
        have hbEq : (if bit' = 1 then 1 else 0) = bit' := by
          by_cases hb : bit' = 1
          · rw [if_pos hb, hb]
          · rw [if_neg hb]; omega
        rw [if_neg hnia, if_pos hlen, List.getD_eq_getElem?_getD, hset, Option.getD_some,
          hbEq]
        exact rb

private theorem tvAE_store_mc : tvAE_storeAddrE.memCost = 18 := rfl
private theorem tvAE_var16_mc : (MiniExpr.var 16 : MiniExpr 18).memCost = 8 := rfl
private theorem tvAE_incPat_mc : tvAE_incPatE.memCost = 12 := rfl

private theorem tvAE_store_pre {c : TvAECtx} (hc : TvAEOk c)
    {cmnPtr patArr k cur' ok' bit' Δs : ℕ} {s : MiniState}
    (hcs0 : c.s0.mem.length ≤ cmnPtr) (hcpPa : cmnPtr + 32 ≤ patArr)
    (hk : k < 2 ^ c.cmn.length) (hpaLen : patArr + 2 ^ c.cmn.length ≤ s.mem.length)
    (hbud : c.s0.mem.length + (Δs + c.patMem + 200) ≤ c.cfg.maxMem)
    (hfi : c.FI (c.Mut' patArr (2 ^ c.cmn.length))
      (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr ok' k k bit'
        (2 ^ c.cmn.length)) (Δs + c.patMem + 96) s) :
    FrameInv c.cfg (c.Mut' patArr (2 ^ c.cmn.length)) c.dataBits c.witBits c.fp 18 c.s0
      (readEnv c.fp 18 s) c.vs c.cs (Δs + c.patMem + 96) s ∧
    tvAE_storeAddrE.safe c.cfg c.witBits s.mem (readEnv c.fp 18 s) ∧
    (MiniExpr.var 16 : MiniExpr 18).safe c.cfg c.witBits s.mem (readEnv c.fp 18 s) ∧
    s.mem.length + tvAE_storeAddrE.memCost + (MiniExpr.var 16 : MiniExpr 18).memCost + 12 ≤
      c.cfg.maxMem ∧
    let addr := tvAE_storeAddrE.eval c.cfg c.witBits s.mem (readEnv c.fp 18 s)
    c.Mut' patArr (2 ^ c.cmn.length) addr ∧ ¬ (c.fp ≤ addr ∧ addr < c.fp + 18) ∧
      c.s0.mem.length ≤ addr ∧ addr < s.mem.length := by
  dsimp only
  rw [miniFrameOk_readEnv_eq hfi.1, tvAE_store_mc, tvAE_var16_mc]
  have hlt : patArr + k < s.mem.length := lt_of_lt_of_le (Nat.add_lt_add_left hk patArr) hpaLen
  have haW : patArr + k < 2 ^ c.cfg.W := lt_trans (by have := hfi.2.2; omega) c.cfg.hMaxW
  have hfpS := hc.hfpS0
  refine ⟨hfi, ⟨isMiniBinOp_add, trivial, trivial, haW⟩, trivial,
    by have := hfi.2.2; omega, ?_⟩
  change c.Mut' patArr (2 ^ c.cmn.length) (patArr + k) ∧
    ¬ (c.fp ≤ patArr + k ∧ patArr + k < c.fp + 18) ∧
    c.s0.mem.length ≤ patArr + k ∧ patArr + k < s.mem.length
  exact ⟨Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩, by omega, by omega, hlt⟩

private theorem tvAE_store_post {c : TvAECtx} (hc : TvAEOk c)
    {cmnPtr patArr k cur ok' cur' bit' Δs : ℕ} {s s' : MiniState}
    (hcs0 : c.s0.mem.length ≤ cmnPtr) (hcpPa : cmnPtr + 32 ≤ patArr)
    (hk : k < 2 ^ c.cmn.length)
    (hcmn : TVCmnMemOk c.cfg s.mem cmnPtr c.cmn)
    (hpaLen : patArr + 2 ^ c.cmn.length ≤ s.mem.length)
    (hls : c.LoopSpec patArr 1 cur k k s.mem)
    (hpr : ∀ st, c.ValidSt st → let r := tvPatRes c.cfg.M c.x c.w c.p c.jj st c.e c.cmn cur k
      ok' = (if r.1 then 1 else 0) ∧ cur' = r.2.1 ∧ bit' = (if r.2.2 then 1 else 0) ∧
      r.2.1 ≤ cur + tvPatCost c.p)
    (hfi : c.FI (c.Mut' patArr (2 ^ c.cmn.length))
      (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr ok' k k bit'
        (2 ^ c.cmn.length)) (Δs + c.patMem + 96) s)
    (hf' : FrameInv c.cfg (c.Mut' patArr (2 ^ c.cmn.length)) c.dataBits c.witBits c.fp 18 c.s0
      (readEnv c.fp 18 s) c.vs c.cs
      (Δs + c.patMem + 96 + tvAE_storeAddrE.memCost + (MiniExpr.var 16 : MiniExpr 18).memCost) s')
    (hpres : ∀ idx, idx < s.mem.length →
      idx ≠ tvAE_storeAddrE.eval c.cfg c.witBits s.mem (readEnv c.fp 18 s) →
      idx ≠ c.cfg.M → s'.mem[idx]? = s.mem[idx]?)
    (hset : s'.mem[tvAE_storeAddrE.eval c.cfg c.witBits s.mem (readEnv c.fp 18 s)]? =
      some ((MiniExpr.var 16 : MiniExpr 18).eval c.cfg c.witBits s.mem (readEnv c.fp 18 s))) :
    TVCmnMemOk c.cfg s'.mem cmnPtr c.cmn ∧ patArr + 2 ^ c.cmn.length ≤ s'.mem.length ∧
    c.LoopSpec patArr ok' cur' (k + 1) (k + 1) s'.mem ∧
    c.FI (c.Mut' patArr (2 ^ c.cmn.length))
      (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr
        ok' k k bit' (2 ^ c.cmn.length)) (Δs + c.patMem + 122) s' := by
  rw [miniFrameOk_readEnv_eq hfi.1] at hf' hpres hset
  rw [tvAE_store_mc, tvAE_var16_mc] at hf'
  change ∀ idx, idx < s.mem.length → idx ≠ patArr + k → idx ≠ c.cfg.M →
    s'.mem[idx]? = s.mem[idx]? at hpres
  change s'.mem[patArr + k]? = some bit' at hset
  have h1np : 1 ≤ 2 ^ c.cmn.length := Nat.one_le_pow _ _ (by decide)
  have hpaLen' : patArr + 2 ^ c.cmn.length ≤ s'.mem.length := by
    have hm := (hf'.1.1.hMutBound (patArr + (2 ^ c.cmn.length - 1))
      (Or.inl (Or.inr ⟨Nat.le_add_right _ _, by omega⟩))).2
    omega
  have hcmn32' : cmnPtr + 32 ≤ s'.mem.length :=
    le_trans hcpPa (le_trans (Nat.le_add_right _ _) hpaLen')
  have hcmn32 : cmnPtr + 32 ≤ s.mem.length :=
    le_trans hcpPa (le_trans (Nat.le_add_right _ _) hpaLen)
  have hcmn' : TVCmnMemOk c.cfg s'.mem cmnPtr c.cmn :=
    tvAE_cmn_of_eq hcmn32' (fun x _ hx hne => hpres x (by omega) (by omega) hne) hcmn
  have hbit : bit' ≤ 1 := by
    have hb := (hpr c.stored0 hc.hst0).2.2.1
    rw [hb]; split_ifs <;> decide
  have hbEq : bit' = if bit' = 1 then 1 else 0 := by
    by_cases h : bit' = 1
    · rw [if_pos h, h]
    · rw [if_neg h]; omega
  rw [hbEq] at hset
  have hMin : c.cfg.M + 2 ≤ patArr := by
    have := c.cfg.minAddr_ge; have := hc.hfpMin; have := hc.hfpS0; omega
  have hlt : patArr + k < s.mem.length := lt_of_lt_of_le (Nat.add_lt_add_left hk patArr) hpaLen
  exact ⟨hcmn', hpaLen', tvAE_loopSpec_push hMin hlt hpres hset hbit hls hpr,
    hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩

private theorem tvAE_incLen_post {c : TvAECtx} (hc : TvAEOk c)
    {cmnPtr patArr k cur' ok' bit' Δs : ℕ} {s s' : MiniState}
    (hcs0 : c.s0.mem.length ≤ cmnPtr) (hcpPa : cmnPtr + 32 ≤ patArr)
    (hk : k < 2 ^ c.cmn.length)
    (hcmn : TVCmnMemOk c.cfg s.mem cmnPtr c.cmn)
    (hpaLen : patArr + 2 ^ c.cmn.length ≤ s.mem.length)
    (hls : c.LoopSpec patArr ok' cur' (k + 1) (k + 1) s.mem)
    (hfi : c.FI (c.Mut' patArr (2 ^ c.cmn.length))
      (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr ok' k k bit'
        (2 ^ c.cmn.length)) (Δs + c.patMem + 122) s)
    (hf' : FrameInv c.cfg (c.Mut' patArr (2 ^ c.cmn.length)) c.dataBits c.witBits c.fp 18 c.s0
      (Function.update (readEnv c.fp 18 s) 14
        (tvAE_incPatE.eval c.cfg c.witBits s.mem (readEnv c.fp 18 s))) c.vs c.cs
      (Δs + c.patMem + 122 + tvAE_incPatE.memCost + 10) s')
    (hfm : MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 18) s s') :
    TVCmnMemOk c.cfg s'.mem cmnPtr c.cmn ∧ patArr + 2 ^ c.cmn.length ≤ s'.mem.length ∧
    c.LoopSpec patArr ok' cur' (k + 1) (k + 1) s'.mem ∧
    c.FI (c.Mut' patArr (2 ^ c.cmn.length))
      (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr
        ok' (k + 1) k bit' (2 ^ c.cmn.length)) (Δs + c.patMem + 144) s' := by
  rw [miniFrameOk_readEnv_eq hfi.1, tvAE_incPat_mc] at hf'
  have hev : tvAE_incPatE.eval c.cfg c.witBits s.mem
      (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr ok' k k bit'
        (2 ^ c.cmn.length)) = k + 1 := rfl
  rw [hev] at hf'
  unfold TvAECtx.env at hf'; rw [tvAE_upd14] at hf'
  have hcmn32 : cmnPtr + 32 ≤ s.mem.length :=
    le_trans hcpPa (le_trans (Nat.le_add_right _ _) hpaLen)
  have hMin := c.cfg.minAddr_ge; have hfpM := hc.hfpMin; have hfpS := hc.hfpS0
  refine ⟨tvAE_cmn_frameMut hfm (le_trans hfpS hcs0) hcmn32 hcmn,
    le_trans hpaLen hfm.1, fun st hst => ?_,
    hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hls st hst
  exact ⟨a1, a2, a3, a4, a5, a6, fun i hi => by
    have hlt : patArr + i < s.mem.length :=
      lt_of_lt_of_le (Nat.add_lt_add_left (lt_of_le_of_lt (Nat.lt_succ_iff.mp hi) hk) patArr) hpaLen
    rw [tvAE_getD_of_memFrame hfm hlt (by omega) (by omega), a7 i hi]⟩

private def TvAECtx.SMid1 (c : TvAECtx) (cmnPtr patArr k Δs : ℕ) (s : MiniState) : Prop :=
  ∃ cur ok' cur' bit',
    TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧ patArr + 2 ^ c.cmn.length ≤ s.mem.length ∧
    c.LoopSpec patArr 1 cur k k s.mem ∧
    (∀ st, c.ValidSt st → let r := tvPatRes c.cfg.M c.x c.w c.p c.jj st c.e c.cmn cur k
      ok' = (if r.1 then 1 else 0) ∧ cur' = r.2.1 ∧ bit' = (if r.2.2 then 1 else 0) ∧
      r.2.1 ≤ cur + tvPatCost c.p) ∧
    c.FI (c.Mut' patArr (2 ^ c.cmn.length))
      (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr
        ok' k k bit' (2 ^ c.cmn.length)) (Δs + c.patMem + 96) s

private def TvAECtx.SMid2 (c : TvAECtx) (cmnPtr patArr k Δs : ℕ) (s : MiniState) : Prop :=
  ∃ cur' ok' bit',
    TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧ patArr + 2 ^ c.cmn.length ≤ s.mem.length ∧
    c.LoopSpec patArr ok' cur' (k + 1) (k + 1) s.mem ∧
    c.FI (c.Mut' patArr (2 ^ c.cmn.length))
      (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr
        ok' k k bit' (2 ^ c.cmn.length)) (Δs + c.patMem + 122) s

private def TvAECtx.SPost (c : TvAECtx) (cmnPtr patArr k Δs : ℕ) (s : MiniState) : Prop :=
  ∃ cur' ok' len' bit',
    TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧ patArr + 2 ^ c.cmn.length ≤ s.mem.length ∧
    c.LoopSpec patArr ok' cur' len' (k + 1) s.mem ∧
    c.FI (c.Mut' patArr (2 ^ c.cmn.length))
      (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr
        ok' len' k bit' (2 ^ c.cmn.length)) (Δs + c.patMem + 144) s

private theorem tvAE_store_tc :
    tvAE_storeAddrE.timeCost + (MiniExpr.var 16 : MiniExpr 18).timeCost + 1 = 14 := rfl

private theorem tvAE_store_hP (c : TvAECtx) (hc : TvAEOk c)
    (cmnPtr patArr k Δs : ℕ) (hcs0 : c.s0.mem.length ≤ cmnPtr) (hcpPa : cmnPtr + 32 ≤ patArr)
    (hk : k < 2 ^ c.cmn.length)
    (hbud : c.s0.mem.length + (Δs + c.patMem + 200) ≤ c.cfg.maxMem) :
    ∀ s, c.SMid1 cmnPtr patArr k Δs s →
      FrameInv c.cfg (c.Mut' patArr (2 ^ c.cmn.length)) c.dataBits c.witBits c.fp 18 c.s0
        (readEnv c.fp 18 s) c.vs c.cs (Δs + c.patMem + 96) s ∧
      tvAE_storeAddrE.safe c.cfg c.witBits s.mem (readEnv c.fp 18 s) ∧
      (MiniExpr.var 16 : MiniExpr 18).safe c.cfg c.witBits s.mem (readEnv c.fp 18 s) ∧
      s.mem.length + tvAE_storeAddrE.memCost + (MiniExpr.var 16 : MiniExpr 18).memCost + 12 ≤
        c.cfg.maxMem ∧
      let addr := tvAE_storeAddrE.eval c.cfg c.witBits s.mem (readEnv c.fp 18 s)
      c.Mut' patArr (2 ^ c.cmn.length) addr ∧ ¬ (c.fp ≤ addr ∧ addr < c.fp + 18) ∧
        c.s0.mem.length ≤ addr ∧ addr < s.mem.length :=
  fun s h =>
    Exists.elim h fun _ h => Exists.elim h fun ok' h => Exists.elim h fun cur' h =>
      Exists.elim h fun bit' h =>
        tvAE_store_pre (cur' := cur') (ok' := ok') (bit' := bit') (s := s)
          hc hcs0 hcpPa hk h.2.1 hbud h.2.2.2.2

private theorem tvAE_store_hQ (c : TvAECtx) (hc : TvAEOk c)
    (cmnPtr patArr k Δs : ℕ) (hcs0 : c.s0.mem.length ≤ cmnPtr) (hcpPa : cmnPtr + 32 ≤ patArr)
    (hk : k < 2 ^ c.cmn.length) :
    ∀ s s', c.SMid1 cmnPtr patArr k Δs s →
      let addr := tvAE_storeAddrE.eval c.cfg c.witBits s.mem (readEnv c.fp 18 s)
      let val := (MiniExpr.var 16 : MiniExpr 18).eval c.cfg c.witBits s.mem (readEnv c.fp 18 s)
      FrameInv c.cfg (c.Mut' patArr (2 ^ c.cmn.length)) c.dataBits c.witBits c.fp 18 c.s0
        (readEnv c.fp 18 s) c.vs c.cs
        (Δs + c.patMem + 96 + tvAE_storeAddrE.memCost +
          (MiniExpr.var 16 : MiniExpr 18).memCost) s' →
      s'.mem.length ≤ s.mem.length + tvAE_storeAddrE.memCost +
        (MiniExpr.var 16 : MiniExpr 18).memCost →
      (∀ idx, idx < s.mem.length → idx ≠ addr → idx ≠ c.cfg.M → s'.mem[idx]? = s.mem[idx]?) →
      s'.mem[addr]? = some val →
      c.SMid2 cmnPtr patArr k Δs s' :=
  fun s s' h hf' _ hpres hset =>
    Exists.elim h fun cur h => Exists.elim h fun ok' h => Exists.elim h fun cur' h =>
      Exists.elim h fun bit' h =>
        ⟨cur', ok', bit',
          tvAE_store_post (cur := cur) (ok' := ok') (cur' := cur') (bit' := bit')
            (s := s) (s' := s') hc hcs0 hcpPa hk
            h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hf' hpres hset⟩

private theorem tvAE_storeStep_ok (c : TvAECtx) (hc : TvAEOk c)
    (cmnPtr patArr k Δs : ℕ) (hcs0 : c.s0.mem.length ≤ cmnPtr) (hcpPa : cmnPtr + 32 ≤ patArr)
    (hk : k < 2 ^ c.cmn.length)
    (hbud : c.s0.mem.length + (Δs + c.patMem + 200) ≤ c.cfg.maxMem) :
    MiniStateOk c.lib
      (seqMini (tvAE_storeAddrE.compile 0)
        (seqMini ((MiniExpr.var 16 : MiniExpr 18).compile 1) [⟨.store, 0⟩]))
      c.cfg c.dataBits c.witBits (c.SMid1 cmnPtr patArr k Δs) (c.SMid2 cmnPtr patArr k Δs) 14 := by
  intro code hext
  exact miniStateOk_mono
    (c := tvAE_storeAddrE.timeCost + (MiniExpr.var 16 : MiniExpr 18).timeCost + 1) (c' := 14)
    (fun _ h => h) (fun _ h => h) (le_of_eq tvAE_store_tc)
    (FieldSubroutines.miniStateOk_store (lib := c.lib) (cfg := c.cfg)
      (Mut := c.Mut' patArr (2 ^ c.cmn.length)) (dataBits := c.dataBits) (witBits := c.witBits)
      (fp := c.fp) (K := 18) (s0 := c.s0) (vs := c.vs) (cs := c.cs)
      (addrE := tvAE_storeAddrE) (valE := .var 16)
      (P := c.SMid1 cmnPtr patArr k Δs) (Q := c.SMid2 cmnPtr patArr k Δs)
      (envOf := readEnv c.fp 18) (Δ := Δs + c.patMem + 96)
      (tvAE_store_hP c hc cmnPtr patArr k Δs hcs0 hcpPa hk hbud)
      (tvAE_store_hQ c hc cmnPtr patArr k Δs hcs0 hcpPa hk)) hext

private theorem tvAE_incLen_ok (c : TvAECtx) (hc : TvAEOk c)
    (cmnPtr patArr k Δs : ℕ) (hcs0 : c.s0.mem.length ≤ cmnPtr) (hcpPa : cmnPtr + 32 ≤ patArr)
    (hk : k < 2 ^ c.cmn.length) (hkW : k + 1 < 2 ^ c.cfg.W)
    (hbud : c.s0.mem.length + (Δs + c.patMem + 200) ≤ c.cfg.maxMem) :
    MiniStateOk c.lib (seqMini (tvAE_incPatE.compile 0) (setLocalProg 0 14))
      c.cfg c.dataBits c.witBits (c.SMid2 cmnPtr patArr k Δs) (c.SPost cmnPtr patArr k Δs) 11 :=
  miniStateOk_setVar (Mut := c.Mut' patArr (2 ^ c.cmn.length)) (s0 := c.s0)
    (vs := c.vs) (cs := c.cs) (i := 14) (e := tvAE_incPatE)
    (P := c.SMid2 cmnPtr patArr k Δs) (Q := c.SPost cmnPtr patArr k Δs)
    (envOf := readEnv c.fp 18) (Δ := Δs + c.patMem + 122)
    (fun _ ⟨_, _, _, _, _, _, hfi⟩ => by
      rw [miniFrameOk_readEnv_eq hfi.1, tvAE_incPat_mc]
      exact ⟨hfi, ⟨isMiniBinOp_add, trivial, hc.w1, hkW⟩, by have := hfi.2.2; omega⟩)
    (fun _ _ ⟨cur', ok', bit', hcmn, hpaLen, hls, hfi⟩ hf' hfm =>
      ⟨cur', ok', k + 1, bit', tvAE_incLen_post hc hcs0 hcpPa hk hcmn hpaLen hls hfi hf' hfm⟩)

private theorem tvAE_callBranch_store_ok (c : TvAECtx) (hc : TvAEOk c)
    (cmnPtr patArr k : ℕ) (hcl : c.cmn.length ≤ 30) (hcs0 : c.s0.mem.length ≤ cmnPtr)
    (hcpPa : cmnPtr + 32 ≤ patArr) (hk : k < 2 ^ c.cmn.length) :
    let nPat := 2 ^ c.cmn.length
    let Mut' := c.Mut' patArr nPat
    let Δs := c.Δ0 nPat + k * tvEntryStepMem c.patMem + 26
    MiniStateOk c.lib
      (seqMini (seqMini (tvAE_storeAddrE.compile 0)
          (seqMini ((MiniExpr.var 16 : MiniExpr 18).compile 1) [⟨.store, 0⟩]))
        (seqMini (tvAE_incPatE.compile 0) (setLocalProg 0 14)))
      c.cfg c.dataBits c.witBits
      (fun s => ∃ cur ok' cur' bit',
        TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧ patArr + nPat ≤ s.mem.length ∧
        c.LoopSpec patArr 1 cur k k s.mem ∧
        (∀ st, c.ValidSt st → let r := tvPatRes c.cfg.M c.x c.w c.p c.jj st c.e c.cmn cur k
          ok' = (if r.1 then 1 else 0) ∧ cur' = r.2.1 ∧ bit' = (if r.2.2 then 1 else 0) ∧
          r.2.1 ≤ cur + tvPatCost c.p) ∧
        c.FI Mut' (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr
          ok' k k bit' nPat) (Δs + c.patMem + 96) s)
      (fun s => ∃ cur' ok' len' bit',
        TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧ patArr + nPat ≤ s.mem.length ∧
        c.LoopSpec patArr ok' cur' len' (k + 1) s.mem ∧
        c.FI Mut' (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr
          ok' len' k bit' nPat) (Δs + c.patMem + 144) s)
      25 := by
  intro nPat _ Δs
  have hnp30 : nPat ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hcl
  have hk30 : k + 1 ≤ 2 ^ 30 := by omega
  have hkW : k + 1 < 2 ^ c.cfg.W :=
    lt_of_le_of_lt hk30 (Nat.pow_lt_pow_right (by decide) (by have := hc.facts.w31; omega))
  have hbud : c.s0.mem.length + (Δs + c.patMem + 200) ≤ c.cfg.maxMem := by
    have hmul := Nat.mul_le_mul_right (tvEntryStepMem c.patMem) hk30
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hm := hc.hmax'
    dsimp only [Δs, TvAECtx.Δ0, tvEntryStepMem] at hm hmul ⊢; omega
  intro code hext
  exact miniStateOk_mono (c := 14 + 11) (c' := 25) (fun _ h => h) (fun _ h => h) (by decide)
    (miniStateOk_seq (tvAE_storeStep_ok c hc cmnPtr patArr k Δs hcs0 hcpPa hk hbud)
      (tvAE_incLen_ok c hc cmnPtr patArr k Δs hcs0 hcpPa hk hkW hbud)) hext

private theorem tvAE_callBranch_ok (c : TvAECtx) (hc : TvAEOk c)
    (cmnPtr patArr k : ℕ) (hcl : c.cmn.length ≤ 30) (hcs0 : c.s0.mem.length ≤ cmnPtr)
    (hcpPa : cmnPtr + 32 ≤ patArr) (hk : k < 2 ^ c.cmn.length) :
    let nPat := 2 ^ c.cmn.length
    let Mut' := c.Mut' patArr nPat
    let Δs := c.Δ0 nPat + k * tvEntryStepMem c.patMem + 26
    MiniStateOk c.lib (tvAE_callBranch c.patOff) c.cfg c.dataBits c.witBits
      (fun s => ∃ cur ok len bit, ok ≠ 0 ∧
        TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧ patArr + nPat ≤ s.mem.length ∧
        c.LoopSpec patArr ok cur len k s.mem ∧
        c.FI Mut' (c.env cur c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr
          ok len k bit nPat) Δs s)
      (fun s => ∃ cur' ok' len' bit',
        TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧ patArr + nPat ≤ s.mem.length ∧
        c.LoopSpec patArr ok' cur' len' (k + 1) s.mem ∧
        c.FI Mut' (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr
          ok' len' k bit' nPat) (Δs + c.patMem + 144) s)
      (c.patTime + 74) := by
  intro nPat Mut' Δs code hext
  exact miniStateOk_mono (c := (c.patTime + 49) + 25) (c' := c.patTime + 74)
    (fun _ h => h) (fun _ h => h) (by omega)
    (miniStateOk_seq (tvAE_callBranch_call_ok c hc cmnPtr patArr k hcl hcs0 hcpPa hk)
      (tvAE_callBranch_store_ok c hc cmnPtr patArr k hcl hcs0 hcpPa hk)) hext

private def TvAECtx.LoopInv (c : TvAECtx) (cmnPtr patArr : ℕ) (s : MiniState) : Prop :=
  let nPat := 2 ^ c.cmn.length
  ∃ k cur ok len bit, k ≤ nPat ∧ TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧
    patArr + nPat ≤ s.mem.length ∧ c.LoopSpec patArr ok cur len k s.mem ∧
    c.FI (c.Mut' patArr nPat)
      (c.env cur c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr ok len k bit nPat)
      (c.Δ0 nPat + k * tvEntryStepMem c.patMem) s

private theorem tvAE_loopBody_ok (c : TvAECtx) (hc : TvAEOk c)
    (cmnPtr patArr k : ℕ) (hcl : c.cmn.length ≤ 30) (hcs0 : c.s0.mem.length ≤ cmnPtr)
    (hcpPa : cmnPtr + 32 ≤ patArr) (hk : k < 2 ^ c.cmn.length) :
    let nPat := 2 ^ c.cmn.length
    MiniStateOk c.lib (tvAE_loopBody c.patOff) c.cfg c.dataBits c.witBits
      (fun s => ∃ cur ok len bit, TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧
        patArr + nPat ≤ s.mem.length ∧ c.LoopSpec patArr ok cur len k s.mem ∧
        c.FI (c.Mut' patArr nPat)
          (c.env cur c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr ok len k bit nPat)
          (c.Δ0 nPat + k * tvEntryStepMem c.patMem + 18) s)
      (fun s' => c.LoopInv cmnPtr patArr s' ∧ nPat - readEnv c.fp 18 s' 15 < nPat - k)
      (tvEntryStepTime c.patTime) := by
  intro nPat
  have hnp30 : nPat ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hcl
  have hk30 : k + 1 ≤ 2 ^ 30 := by omega
  have hnpW : nPat < 2 ^ c.cfg.W :=
    lt_of_le_of_lt hnp30 (Nat.pow_lt_pow_right (by decide) (by have := hc.facts.w31; omega))
  have hbud : c.s0.mem.length + (c.Δ0 nPat + k * tvEntryStepMem c.patMem + c.patMem + 220) ≤
      c.cfg.maxMem := by
    have hmul : (k + 1) * tvEntryStepMem c.patMem ≤ 2 ^ 30 * tvEntryStepMem c.patMem :=
      Nat.mul_le_mul_right _ hk30
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hm := hc.hmax
    dsimp only [TvAECtx.Δ0, tvEntryStepMem, tvEntryBodyMem, TvAECtx.p] at hm hmul ⊢
    omega
  have hMin := c.cfg.minAddr_ge; have hfpM := hc.hfpMin; have hfpS := hc.hfpS0
  let Mid : MiniState → Prop := fun s => ∃ cur' ok' len' bit',
    TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧ patArr + nPat ≤ s.mem.length ∧
    c.LoopSpec patArr ok' cur' len' (k + 1) s.mem ∧
    c.FI (c.Mut' patArr nPat)
      (c.env cur' c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr ok' len' k bit' nPat)
      (c.Δ0 nPat + k * tvEntryStepMem c.patMem + 26 + c.patMem + 144) s
  have hIf : MiniStateOk c.lib
      (seqMini ((MiniExpr.var 13 : MiniExpr 18).compile 0) (ifJzMini [] (tvAE_callBranch c.patOff)))
      c.cfg c.dataBits c.witBits
      (fun s => ∃ cur ok len bit, TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧
        patArr + nPat ≤ s.mem.length ∧ c.LoopSpec patArr ok cur len k s.mem ∧
        c.FI (c.Mut' patArr nPat)
          (c.env cur c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr ok len k bit nPat)
          (c.Δ0 nPat + k * tvEntryStepMem c.patMem + 18) s)
      Mid (c.patTime + 80) := by
    let PLB : MiniState → Prop := fun s => ∃ cur ok len bit, TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧
      patArr + nPat ≤ s.mem.length ∧ c.LoopSpec patArr ok cur len k s.mem ∧
      c.FI (c.Mut' patArr nPat) (c.env cur c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length
        patArr ok len k bit nPat) (c.Δ0 nPat + k * tvEntryStepMem c.patMem + 18) s
    have hIfT : MiniStateOk c.lib [] c.cfg c.dataBits c.witBits
        (fun s => ∃ sm, PLB sm ∧
          (MiniExpr.var 13 : MiniExpr 18).eval c.cfg c.witBits sm.mem (readEnv c.fp 18 sm) = 0 ∧
          MiniFrameOk c.cfg (c.Mut' patArr nPat) c.dataBits c.witBits s c.fp 18
            (readEnv c.fp 18 sm) [] c.vs c.cs ∧
          MemFrame c.cfg.M (fun _ => False) sm s ∧
          s.mem.length ≤ sm.mem.length + (MiniExpr.var 13 : MiniExpr 18).memCost) Mid 0 :=
      miniStateOk_mono (fun s ⟨sm, ⟨cur, ok, len, bit, hcmn, hpaLen, hls, hfi⟩,
          hev, hfs, hfr, hml⟩ => by
        rw [miniFrameOk_readEnv_eq hfi.1] at hev hfs
        obtain rfl : ok = 0 := hev
        have hmc : (MiniExpr.var 13 : MiniExpr 18).memCost = 8 := rfl
        refine ⟨cur, 0, len, bit, tvAE_cmn_frameFalse hfr (by omega) hcmn,
          le_trans hpaLen hfr.1, tvAE_loopStep_false fun st hst => ?_,
          ⟨hfs, memFrame_false_to_frameMut hfi.2.1 hfr,
            by have h1 := hfi.2.2; rw [hmc] at hml; dsimp only [nPat] at h1 ⊢; omega⟩⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hls st hst
        exact ⟨a1, a2, a3, a4, a5, a6, fun i hi => by
          rw [tvAE_getD_of_memFrame hfr (by omega) (fun h => h) (by omega), a7 i hi]⟩)
        (fun _ h => h) le_rfl miniStateOk_nil
    have hIfE : MiniStateOk c.lib (tvAE_callBranch c.patOff) c.cfg c.dataBits c.witBits
        (fun s => ∃ sm, PLB sm ∧
          (MiniExpr.var 13 : MiniExpr 18).eval c.cfg c.witBits sm.mem (readEnv c.fp 18 sm) ≠ 0 ∧
          MiniFrameOk c.cfg (c.Mut' patArr nPat) c.dataBits c.witBits s c.fp 18
            (readEnv c.fp 18 sm) [] c.vs c.cs ∧
          MemFrame c.cfg.M (fun _ => False) sm s ∧
          s.mem.length ≤ sm.mem.length + (MiniExpr.var 13 : MiniExpr 18).memCost)
        Mid (c.patTime + 74) :=
      miniStateOk_mono (fun s ⟨sm, ⟨cur, ok, len, bit, hcmn, hpaLen, hls, hfi⟩,
          hev, hfs, hfr, hml⟩ => by
        rw [miniFrameOk_readEnv_eq hfi.1] at hev hfs
        have hmc : (MiniExpr.var 13 : MiniExpr 18).memCost = 8 := rfl
        refine ⟨cur, ok, len, bit, hev, tvAE_cmn_frameFalse hfr (by omega) hcmn,
          le_trans hpaLen hfr.1, fun st hst => ?_,
          ⟨hfs, memFrame_false_to_frameMut hfi.2.1 hfr,
            by have h1 := hfi.2.2; rw [hmc] at hml; dsimp only [nPat] at h1 ⊢; omega⟩⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hls st hst
        exact ⟨a1, a2, a3, a4, a5, a6, fun i hi => by
          rw [tvAE_getD_of_memFrame hfr (by omega) (fun h => h) (by omega), a7 i hi]⟩)
        (fun _ h => h) le_rfl (tvAE_callBranch_ok c hc cmnPtr patArr k hcl hcs0 hcpPa hk)
    intro code hext
    exact miniStateOk_mono
      (c := (MiniExpr.var 13 : MiniExpr 18).timeCost + max 0 (c.patTime + 74) + 2)
      (c' := c.patTime + 80) (fun _ h => h) (fun _ h => h)
      (by have : (MiniExpr.var 13 : MiniExpr 18).timeCost = 4 := rfl; omega)
      (miniStateOk_ifExpr (readEnv c.fp 18) (.var 13) c.vs c.cs
        (fun s ⟨_, _, _, _, _, _, _, hfi⟩ => by
          rw [miniFrameOk_readEnv_eq hfi.1]
          have : (MiniExpr.var 13 : MiniExpr 18).memCost = 8 := rfl
          exact ⟨hfi.1, trivial, by have := hfi.2.2; omega⟩)
        hIfT hIfE
        (fun s ⟨_, _, _, _, _, _, _, hfi⟩ => ⟨hfi.1.1.hLen, by have := hfi.2.2; omega⟩)
        (fun s p ⟨a, b, d, e, f, g, h, hfi⟩ => ⟨a, b, d, e, f, g, h, frameInv_with_pc p hfi⟩)) hext
  have hInc : MiniStateOk c.lib (seqMini (tvAE_incPatE.compile 0) (setLocalProg 0 15))
      c.cfg c.dataBits c.witBits Mid
      (fun s' => c.LoopInv cmnPtr patArr s' ∧ nPat - readEnv c.fp 18 s' 15 < nPat - k) 11 :=
    miniStateOk_setVar (i := 15) (e := tvAE_incPatE) (envOf := readEnv c.fp 18)
      (fun s ⟨_, _, _, _, _, _, _, hfi⟩ => by
        rw [miniFrameOk_readEnv_eq hfi.1]
        have : tvAE_incPatE.memCost = 12 := rfl
        exact ⟨hfi, ⟨isMiniBinOp_add, trivial, hc.w1, by change k + 1 < 2 ^ c.cfg.W; omega⟩,
          by have := hfi.2.2; omega⟩)
      (fun s s' ⟨cur', ok', len', bit', hcmn, hpaLen, hls, hfi⟩ hf' hfm => by
        rw [miniFrameOk_readEnv_eq hfi.1] at hf'
        unfold TvAECtx.env at hf'; rw [tvAE_upd15] at hf'
        have hnv : readEnv c.fp 18 s' 15 = k + 1 := by rw [miniFrameOk_readEnv_eq hf'.1]; rfl
        have hsm : c.Δ0 nPat + k * tvEntryStepMem c.patMem + 26 + c.patMem + 144 + 22 ≤
            c.Δ0 nPat + (k + 1) * tvEntryStepMem c.patMem := by
          rw [Nat.add_mul, Nat.one_mul]; unfold tvEntryStepMem; omega
        refine ⟨⟨k + 1, cur', ok', len', bit', hk,
          tvAE_cmn_frameMut hfm (by omega) (by omega) hcmn, le_trans hpaLen hfm.1,
          fun st hst => ?_, hf'.1, hf'.2.1,
          by have h1 := hf'.2.2; have hmc : tvAE_incPatE.memCost = 12 := rfl
             rw [hmc] at h1; dsimp only [nPat] at h1 hsm ⊢; omega⟩, by rw [hnv]; omega⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hls st hst
        exact ⟨a1, a2, a3, a4, a5, a6, fun i hi => by
          rw [tvAE_getD_of_memFrame hfm (by omega) (by omega) (by omega), a7 i hi]⟩)
  intro code hext
  exact miniStateOk_mono (c := (c.patTime + 80) + 11) (c' := tvEntryStepTime c.patTime)
    (fun _ h => h) (fun _ h => h) (by unfold tvEntryStepTime; omega)
    (miniStateOk_seq hIf hInc) hext

private theorem tvAE_while_ok (c : TvAECtx) (hc : TvAEOk c)
    (cmnPtr patArr : ℕ) (hcl : c.cmn.length ≤ 30) (hcs0 : c.s0.mem.length ≤ cmnPtr)
    (hcpPa : cmnPtr + 32 ≤ patArr) :
    let nPat := 2 ^ c.cmn.length
    let PostLoop : MiniState → Prop := fun s => ∃ cur ok len bit,
      patArr + nPat ≤ s.mem.length ∧ c.LoopSpec patArr ok cur len nPat s.mem ∧
      c.FI (c.Mut' patArr nPat)
        (c.env cur c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr ok len nPat bit nPat)
        (c.Δ0 nPat + nPat * tvEntryStepMem c.patMem + 18) s
    MiniStateOk c.lib (whileMini (tvAE_loopCondE.compile 0) (tvAE_loopBody c.patOff))
      c.cfg c.dataBits c.witBits (c.LoopInv cmnPtr patArr) PostLoop
      ((2 ^ 30 + 1) * (tvEntryStepTime c.patTime + 20)) := by
  intro nPat PostLoop
  have hnp30 : nPat ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hcl
  have hbud : ∀ k, k ≤ nPat →
      c.s0.mem.length + (c.Δ0 nPat + k * tvEntryStepMem c.patMem + 100) ≤ c.cfg.maxMem := by
    intro k hk
    have hmul := Nat.mul_le_mul_right (tvEntryStepMem c.patMem) (le_trans hk hnp30)
    have hm := hc.hmax
    dsimp only [TvAECtx.Δ0, tvEntryBodyMem, TvAECtx.p] at hm ⊢; omega
  have hMin := c.cfg.minAddr_ge; have hfpM := hc.hfpMin; have hfpS := hc.hfpS0
  let BodyPre : MiniState → Prop := fun s => ∃ k cur ok len bit, k < nPat ∧
    TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧ patArr + nPat ≤ s.mem.length ∧
    c.LoopSpec patArr ok cur len k s.mem ∧
    c.FI (c.Mut' patArr nPat)
      (c.env cur c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr ok len k bit nPat)
      (c.Δ0 nPat + k * tvEntryStepMem c.patMem + 18) s
  let Var : MiniState → ℕ := fun s => nPat - readEnv c.fp 18 s 15
  have hW : MiniExecBlockOk c.lib (whileMini (tvAE_loopCondE.compile 0) (tvAE_loopBody c.patOff))
      c.cfg c.dataBits c.witBits (c.LoopInv cmnPtr patArr) (fun _ s' => PostLoop s')
      (fun s => (Var s + 1) * (tvAE_loopCondE.timeCost + tvEntryStepTime c.patTime + 2)) :=
    miniStateOk_whileExpr (Mut := c.Mut' patArr nPat) (fp := c.fp) (c.LoopInv cmnPtr patArr)
      BodyPre PostLoop Var (readEnv c.fp 18) tvAE_loopCondE (tvEntryStepTime c.patTime) c.vs c.cs
      ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => rfl) ?_ ?_ ?_
  · intro code hext
    exact miniExecBlockOk_mono
      (Cost' := fun _ => (2 ^ 30 + 1) * (tvEntryStepTime c.patTime + 20))
      (fun _ h => h) (fun _ _ _ h => h)
      (fun _ _ => Nat.mul_le_mul (by dsimp only [Var]; omega)
        (by have : tvAE_loopCondE.timeCost = 9 := rfl; omega)) hW hext
  · intro s ⟨k, _, _, _, _, hk, _, _, _, hfi⟩
    rw [miniFrameOk_readEnv_eq hfi.1]
    have hb := hbud k hk; have hmc : tvAE_loopCondE.memCost = 18 := rfl
    exact ⟨hfi.1, ⟨isMiniBinOp_lt, trivial, trivial, trivial⟩,
      by have h1 := hfi.2.2; dsimp only [nPat] at h1 hb ⊢; omega⟩
  · intro c' he' off' ms' b' rem' hcl' hrel' hlen' hpc'
      ⟨k, cur, ok, len, bit, hk, hcmn, hpaLen, hls, hfi⟩ hct'
    have hv0 : Var ms' = nPat - k := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
    exact tvAE_loopBody_ok c hc cmnPtr patArr k hcl hcs0 hcpPa hk
      he' hcl' hrel' hlen' hpc' ⟨cur, ok, len, bit, hcmn, hpaLen, hls, hfi⟩
      fun s' hpc'' ⟨hi, hv⟩ => hct' s' hpc'' ⟨hi, by rw [hv0]; exact hv⟩
  · intro s s1 ⟨k, cur, ok, len, bit, hk, _, hpaLen, hls, hfi⟩ hfr hml hf1 hcz
    rw [miniFrameOk_readEnv_eq hfi.1] at hcz hf1
    have hkeq : k = nPat := by
      change (if k < nPat then 1 else 0) = 0 at hcz
      by_cases hlt : k < nPat
      · rw [if_pos hlt] at hcz; exact absurd hcz (by decide)
      · omega
    subst hkeq
    refine ⟨cur, ok, len, bit, le_trans hpaLen hfr.1, fun st hst => ?_,
      hf1, memFrame_false_to_frameMut hfi.2.1 hfr,
      by have h1 := hfi.2.2; have hmc : tvAE_loopCondE.memCost = 18 := rfl
         rw [hmc] at hml; dsimp only [nPat] at h1 ⊢; omega⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hls st hst
    exact ⟨a1, a2, a3, a4, a5, a6, fun i hi => by
      rw [tvAE_getD_of_memFrame hfr (by omega) (fun h => h) (by omega), a7 i hi]⟩
  · intro s s1 ⟨k, cur, ok, len, bit, _, hcmn, hpaLen, hls, hfi⟩ hfr hml hf1 hcnz
    rw [miniFrameOk_readEnv_eq hfi.1] at hcnz hf1
    have hklt : k < nPat := by
      change (if k < nPat then 1 else 0) ≠ 0 at hcnz
      by_contra hge; rw [if_neg hge] at hcnz; exact hcnz rfl
    have hv1 : Var s1 = nPat - k := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1]; rfl
    have hvs : Var s = nPat - k := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
    refine ⟨⟨k, cur, ok, len, bit, hklt, tvAE_cmn_frameFalse hfr (by omega) hcmn,
      le_trans hpaLen hfr.1, fun st hst => ?_, hf1, memFrame_false_to_frameMut hfi.2.1 hfr,
      by have h1 := hfi.2.2; have hmc : tvAE_loopCondE.memCost = 18 := rfl
         rw [hmc] at hml; dsimp only [nPat] at h1 ⊢; omega⟩, by omega⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hls st hst
    exact ⟨a1, a2, a3, a4, a5, a6, fun i hi => by
      rw [tvAE_getD_of_memFrame hfr (by omega) (fun h => h) (by omega), a7 i hi]⟩
  · intro _ s' _ ⟨k, _, _, _, _, hk, _, _, _, hfi⟩
    have hb := hbud k hk
    exact ⟨hfi.1.1.hLen, by have h1 := hfi.2.2; dsimp only [nPat] at h1 hb ⊢; omega⟩
  · intro s p ⟨a, b, d, e, f, g, h, i, j, hfi⟩
    exact ⟨a, b, d, e, f, g, h, i, j, frameInv_with_pc p hfi⟩
  · intro s p ⟨a, b, d, e, f, g, h, i, j, hfi⟩
    exact ⟨a, b, d, e, f, g, h, i, j, frameInv_with_pc p hfi⟩
  · intro s p ⟨a, b, d, e, f, g, hfi⟩
    exact ⟨a, b, d, e, f, g, frameInv_with_pc p hfi⟩
  · intro s ⟨k, _, _, _, _, hk, _, _, _, hfi⟩
    dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfi.1]; exact Nat.sub_pos_of_lt hk

private theorem tvAE_then_after_ok (c : TvAECtx) (hc : TvAEOk c)
    (cmnPtr patArr : ℕ) (hcl : c.cmn.length ≤ 30) (hcs0 : c.s0.mem.length ≤ cmnPtr)
    (hcpPa : cmnPtr + 32 ≤ patArr) :
    MiniStateOk c.lib
      (seqMini (whileMini (tvAE_loopCondE.compile 0) (tvAE_loopBody c.patOff)) tvAE_ret)
      c.cfg c.dataBits c.witBits (c.LoopInv cmnPtr patArr) c.Post
      ((2 ^ 30 + 1) * (tvEntryStepTime c.patTime + 20) + 21) := by
  let nPat := 2 ^ c.cmn.length
  have hnp30 : nPat ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hcl
  have hmul := Nat.mul_le_mul_right (tvEntryStepMem c.patMem) hnp30
  have hbm : c.Δ0 nPat + nPat * tvEntryStepMem c.patMem + 18 + 60 ≤
      tvEntryBodyMem c.cfg.M c.patMem := by
    dsimp only [TvAECtx.Δ0, tvEntryBodyMem, TvAECtx.p]; omega
  have hMin := c.cfg.minAddr_ge; have hfpM := hc.hfpMin; have hfpS := hc.hfpS0
  have hRet : MiniStateOk c.lib tvAE_ret c.cfg c.dataBits c.witBits
      (fun s => ∃ cur ok len bit, patArr + nPat ≤ s.mem.length ∧
        c.LoopSpec patArr ok cur len nPat s.mem ∧
        c.FI (c.Mut' patArr nPat)
          (c.env cur c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr ok len nPat bit nPat)
          (c.Δ0 nPat + nPat * tvEntryStepMem c.patMem + 18) s) c.Post 21 := by
    dsimp only [tvAE_ret]
    intro code hext off ms b rem hcl' hrel hlen hpc hp hcont
    let PR : MiniState → Prop := fun s => ∃ cur ok len bit, patArr + nPat ≤ s.mem.length ∧
      c.LoopSpec patArr ok cur len nPat s.mem ∧
      c.FI (c.Mut' patArr nPat)
        (c.env cur c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr ok len nPat bit nPat)
        (c.Δ0 nPat + nPat * tvEntryStepMem c.patMem + 18) s
    have hR : MiniExecBlockOk c.lib (tvAE_return4Vars 13 4 12 14) c.cfg c.dataBits c.witBits PR
        (fun s s' => let env := readEnv c.fp 18 s
          MiniMachineOk c.cfg c.Mut c.dataBits c.witBits s'
            ([env 13, env 4, env 12, env 14] ++ c.vs) c.cs ∧
          MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 18) c.s0 s' ∧
          MemFrame c.cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ c.s0.mem.length +
            (c.Δ0 nPat + nPat * tvEntryStepMem c.patMem + 18) + 48 ∧
          s'.mem.length + 4 ≤ c.cfg.maxMem)
        (fun _ => 21) :=
      tvAE_return4Vars_ok (lib := c.lib) (Mut := c.Mut' patArr nPat) (OrigMut := c.Mut)
        (P := PR) (envOf := readEnv c.fp 18) 13 4 12 14 (fun _ h => Or.inl h) hc.hMutB
        (fun s ⟨_, _, _, _, _, _, hfi⟩ => by
          rw [miniFrameOk_readEnv_eq hfi.1]
          exact ⟨hfi, by have := hfi.2.2; have := hc.hmax; omega⟩)
    refine hR hext hcl' hrel hlen hpc hp fun s' hpc' ⟨hok', hfr0', hfrS, hml', hmax'⟩ => ?_
    rcases hp with ⟨cur, ok, len, bit, hpaLen, hls, hfi⟩
    rw [miniFrameOk_readEnv_eq hfi.1] at hok'
    have hok0 : MiniMachineOk c.cfg c.Mut c.dataBits c.witBits s'
        ([ok, cur, patArr, len] ++ c.vs) c.cs := hok'
    refine hcont s' hpc' ⟨[ok, cur, patArr, len], hok0, hfr0', by omega, hmax',
      c.P, c.jj, c.tblsPtr, c.e, c.cur0, c.opPtr, rfl, fun st hst hsh => ?_⟩
    obtain ⟨hok, hcur, hlenE, _, hln, hcb, hmem⟩ := hls st ⟨hst, hsh⟩
    have hle' := tvAE_entryRes_le30 (w := c.w) (stored := st) (cur := c.cur0) hcl
    dsimp only [TvAECtx.x, TvAECtx.w, TvAECtx.p, TvAECtx.cmn] at hle'
    dsimp only [TvAECtx.x, TvAECtx.w, TvAECtx.p, TvAECtx.cmn, nPat] at hok hcur hlenE hmem
    rw [hle']
    have hcb30 : cur ≤ c.cur0 + 2 ^ 30 * tvPatCost c.p :=
      le_trans hcb (Nat.add_le_add_left (Nat.mul_le_mul_right _ hnp30) _)
    have hpaM : patArr + len ≤ ms.mem.length := le_trans (Nat.add_le_add_left hln patArr) hpaLen
    have hpaS : patArr + len ≤ s'.mem.length := le_trans hpaM hfrS.1
    have hpaMin : c.cfg.M + 2 ≤ patArr := by omega
    have hplW : patArr + len < 2 ^ c.cfg.W :=
      lt_trans (lt_of_le_of_lt hpaS (by omega)) c.cfg.hMaxW
    refine ⟨patArr, len, by dsimp only; exact congrArg₂ (fun a b => [a, b, patArr, len]) hok hcur,
      by dsimp only; rw [← hcur]; exact hcb30, hplW,
      (fun h => by dsimp only at h; cases h), fun arr ha => ?_⟩
    dsimp only at ha; injection ha with ha'; subst ha'
    refine ⟨by have := hc.hfr0.1; omega, hlenE, fun i hi => ?_⟩
    have hil : i < len := by omega
    refine ⟨lt_of_lt_of_le (Nat.add_lt_add_left hil patArr) hpaS, by omega, ?_⟩
    have hltM : patArr + i < ms.mem.length := lt_of_lt_of_le (Nat.add_lt_add_left hil patArr) hpaM
    rw [tvAE_getD_of_memFrame hfrS hltM (fun h => h) (by omega)]
    exact hmem i hil
  intro code hext
  exact miniStateOk_seq (tvAE_while_ok c hc cmnPtr patArr hcl hcs0 hcpPa) hRet hext

private theorem tvAE_then_ok (c : TvAECtx) (hc : TvAEOk c) :
    let Δp := 800 + 140 * c.cfg.M + fcrMem c.p.a c.p.logQ
    MiniStateOk c.lib (tvAE_thenBody c.patOff) c.cfg c.dataBits c.witBits
      (fun s => ∃ cmnPtr cnt, c.CmnOk cmnPtr cnt s.mem ∧ cnt ≤ 30 ∧
        c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly cmnPtr cnt 0 0 0 0 0 0)
          (Δp + 12) s)
      c.Post ((2 ^ 30 + 1) * (tvEntryStepTime c.patTime + 20) + 60) := by
  intro Δp
  have hMin := c.cfg.minAddr_ge; have hfpM := hc.hfpMin; have hfpS := hc.hfpS0
  have h31W := hc.facts.w31
  let nPat := 2 ^ c.cmn.length
  let MidA : MiniState → Prop := fun s => ∃ cmnPtr, c.cmn.length ≤ 30 ∧
    c.s0.mem.length ≤ cmnPtr ∧ cmnPtr + 32 ≤ s.mem.length ∧
    TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧
    c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length 0 0 0 0 0 nPat)
      (Δp + 34) s
  let MidB : MiniState → Prop := fun s => ∃ cmnPtr patArr, c.cmn.length ≤ 30 ∧
    c.s0.mem.length ≤ cmnPtr ∧ cmnPtr + 32 ≤ patArr ∧ patArr + nPat ≤ s.mem.length ∧
    TVCmnMemOk c.cfg s.mem cmnPtr c.cmn ∧
    c.FI (c.Mut' patArr nPat)
      (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly cmnPtr c.cmn.length patArr 0 0 0 0 nPat)
      (Δp + 54 + nPat) s
  let MidC : MiniState → Prop := fun s => ∃ cmnPtr patArr, c.cmn.length ≤ 30 ∧
    c.s0.mem.length ≤ cmnPtr ∧ cmnPtr + 32 ≤ patArr ∧ c.LoopInv cmnPtr patArr s
  have hNp : MiniStateOk c.lib (seqMini (tvAE_nPatE.compile 0) (setLocalProg 0 17))
      c.cfg c.dataBits c.witBits
      (fun s => ∃ cmnPtr cnt, c.CmnOk cmnPtr cnt s.mem ∧ cnt ≤ 30 ∧
        c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly cmnPtr cnt 0 0 0 0 0 0)
          (Δp + 12) s) MidA 11 :=
    miniStateOk_setVar (i := 17) (e := tvAE_nPatE) (envOf := readEnv c.fp 18)
      (fun s ⟨_, cnt, _, hcnt, hfi⟩ => by
        rw [miniFrameOk_readEnv_eq hfi.1]
        have hsh : 1 <<< cnt < 2 ^ c.cfg.W := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide) (by omega)
        have hpb := hc.pref_bud; have : tvAE_nPatE.memCost = 12 := rfl
        exact ⟨hfi, ⟨isMiniBinOp_shl, hc.w1, trivial, Or.inr hsh⟩, by have := hfi.2.2; omega⟩)
      (fun s s' ⟨cp, cnt, hcmn, hcnt, hfi⟩ hf' hfm => by
        have hcl : c.cmn.length ≤ 30 := by
          by_contra hgt; have := hcmn.2.2.2.2.2.1 (by omega); omega
        obtain ⟨hceq, hcmnOk⟩ := hcmn.2.2.2.2.2.2 hcl
        have hsh : 1 <<< cnt = nPat := by rw [Nat.shiftLeft_eq, Nat.one_mul, hceq]
        rw [miniFrameOk_readEnv_eq hfi.1] at hf'
        have hev : tvAE_nPatE.eval c.cfg c.witBits s.mem
            (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly cp cnt 0 0 0 0 0 0) = nPat := hsh
        rw [hev] at hf'; rw [hceq] at hf'
        unfold TvAECtx.env at hf'; rw [tvAE_upd17] at hf'
        exact ⟨cp, hcl, hcmn.1, le_trans hcmn.2.1 hfm.1,
          tvAE_cmn_frameMut hfm (by have := hcmn.1; omega) hcmn.2.1 hcmnOk,
          hf'.1, hf'.2.1, by have := hf'.2.2; have : tvAE_nPatE.memCost = 12 := rfl; omega⟩)
  have hAl : MiniStateOk c.lib
      (seqMini ((MiniExpr.var 17 : MiniExpr 18).compile 0)
        (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 12)))
      c.cfg c.dataBits c.witBits MidA MidB 10 :=
    CoreSubroutines.miniStateOk_allocSet (i := 12) (lenE := .var 17) (envOf := readEnv c.fp 18)
      (fun s ⟨cp, hcl, _, _, _, hfi⟩ => by
        rw [miniFrameOk_readEnv_eq hfi.1]
        have hnp30 : nPat ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hcl
        have hm := hc.hmax
        change c.s0.mem.length + (140 * c.cfg.M + fcrMem c.p.a c.p.logQ + 2 ^ 30 +
          2 ^ 30 * tvEntryStepMem c.patMem + 2000) ≤ c.cfg.maxMem at hm
        have hev17 : (MiniExpr.var 17 : MiniExpr 18).eval c.cfg c.witBits s.mem
            (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly cp c.cmn.length 0 0 0 0 0 nPat) =
            nPat := rfl
        have : (MiniExpr.var 17 : MiniExpr 18).memCost = 8 := rfl
        exact ⟨hfi, trivial, by rw [hev17]; have := hfi.2.2; dsimp only [Δp] at this; omega⟩)
      (fun s s' ptr ⟨cp, hcl, hlo, h32, hcmnOk, hfi⟩ hp1 _ hf' hfm hz => by
        rw [miniFrameOk_readEnv_eq hfi.1] at hf' hz
        have hev17 : (MiniExpr.var 17 : MiniExpr 18).eval c.cfg c.witBits s.mem
            (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly cp c.cmn.length 0 0 0 0 0 nPat) =
            nPat := rfl
        rw [hev17] at hf' hz
        unfold TvAECtx.env at hf'; rw [tvAE_upd12] at hf'
        have hpos : 1 ≤ nPat := Nat.one_le_pow _ _ (by decide)
        have hlast := getElem?_some_lt (hz (nPat - 1) (by omega))
        exact ⟨cp, ptr, hcl, hlo, le_trans h32 hp1, by omega,
          tvAE_cmn_frameMut hfm (by omega) h32 hcmnOk,
          hf'.1, hf'.2.1,
          by have := hf'.2.2; have : (MiniExpr.var 17 : MiniExpr 18).memCost = 8 := rfl; omega⟩)
  have hOk : MiniStateOk c.lib
      (seqMini ((MiniExpr.const 1 : MiniExpr 18).compile 0) (setLocalProg 0 13))
      c.cfg c.dataBits c.witBits MidB MidC 6 :=
    miniStateOk_exists_elim fun cp => miniStateOk_exists_elim fun pa =>
      miniStateOk_of_pure fun hcl => miniStateOk_of_pure fun hlo =>
        miniStateOk_of_pure fun hcpPa =>
          miniStateOk_setVar (Mut := c.Mut' pa nPat) (i := 13) (e := .const 1)
            (envOf := readEnv c.fp 18)
            (fun s ⟨_, _, hfi⟩ => by
              rw [miniFrameOk_readEnv_eq hfi.1]
              have hnp30 : nPat ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hcl
              have hm := hc.hmax
              change c.s0.mem.length + (140 * c.cfg.M + fcrMem c.p.a c.p.logQ + 2 ^ 30 +
                2 ^ 30 * tvEntryStepMem c.patMem + 2000) ≤ c.cfg.maxMem at hm
              have : (MiniExpr.const 1 : MiniExpr 18).memCost = 2 := rfl
              exact ⟨hfi, hc.w1, by have := hfi.2.2; dsimp only [Δp] at this; omega⟩)
            (fun s s' ⟨hpaLen, hcmnOk, hfi⟩ hf' hfm => by
              rw [miniFrameOk_readEnv_eq hfi.1] at hf'
              unfold TvAECtx.env at hf'; rw [tvAE_upd13] at hf'
              refine ⟨cp, pa, hcl, hlo, hcpPa, 0, c.cur0, 1, 0, 0, Nat.zero_le _,
                tvAE_cmn_frameMut hfm (by omega)
                  (le_trans hcpPa (le_trans (Nat.le_add_right _ _) hpaLen)) hcmnOk,
                le_trans hpaLen hfm.1,
                fun st _ => ?_, hf'.1, hf'.2.1, by
                  have := hf'.2.2; have : (MiniExpr.const 1 : MiniExpr 18).memCost = 2 := rfl
                  dsimp only [TvAECtx.Δ0, Δp] at this ⊢; omega⟩
              rw [tvAE_patFold_zero]
              exact ⟨rfl, rfl, by simp, fun _ => rfl, le_rfl,
                by simp, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
  have hAfter : MiniStateOk c.lib
      (seqMini (whileMini (tvAE_loopCondE.compile 0) (tvAE_loopBody c.patOff)) tvAE_ret)
      c.cfg c.dataBits c.witBits MidC c.Post
      ((2 ^ 30 + 1) * (tvEntryStepTime c.patTime + 20) + 21) :=
    miniStateOk_exists_elim fun cp => miniStateOk_exists_elim fun pa =>
      miniStateOk_of_pure fun hcl => miniStateOk_of_pure fun hlo =>
        miniStateOk_of_pure fun hcpPa => tvAE_then_after_ok c hc cp pa hcl hlo hcpPa
  intro code hext
  exact miniStateOk_mono
    (c := 11 + (10 + (6 + ((2 ^ 30 + 1) * (tvEntryStepTime c.patTime + 20) + 21))))
    (c' := (2 ^ 30 + 1) * (tvEntryStepTime c.patTime + 20) + 60)
    (fun _ h => h) (fun _ h => h) (by omega)
    (miniStateOk_seq hNp (miniStateOk_seq hAl (miniStateOk_seq hOk hAfter))) hext

private theorem tvAE_bodyTime_le (M F X : ℕ) :
    (400 + 80 * M) + ((100 + F) + (X + 100)) ≤ 80 * M + F + X + 1000 := by omega

private theorem tvAE_body_ok (c : TvAECtx) (hc : TvAEOk c) :
    MiniStateOk c.lib (tvAE_body c.patOff) c.cfg c.dataBits c.witBits
      (c.FI c.Mut (c.env c.cur0 0 0 0 0 0 0 0 0 0 0 0 0) 0) c.Post
      (tvEntryBodyTime c.cfg.M c.patTime) := by
  let Δp := 800 + 140 * c.cfg.M + fcrMem c.p.a c.p.logQ
  have hpb := hc.pref_bud
  have hMin := c.cfg.minAddr_ge; have hfpM := hc.hfpMin; have hfpS := hc.hfpS0
  have hCmnFr : ∀ {s sm : MiniState} {cp cnt : ℕ},
      MemFrame c.cfg.M (fun _ => False) sm s → c.CmnOk cp cnt sm.mem → c.CmnOk cp cnt s.mem := by
    intro s sm cp cnt hfr ⟨hlo, h32, hW, hne, hc0, h1, h2⟩
    refine ⟨hlo, le_trans h32 hfr.1, hW, hne,
      by rw [tvAE_getD_of_memFrame hfr (by omega) (fun h => h) hne, hc0], h1,
      fun hl => ⟨(h2 hl).1, tvAE_cmn_frameFalse hfr h32 (h2 hl).2⟩⟩
  have hIf : MiniStateOk c.lib
      (seqMini (tvAE_gt30E.compile 0) (ifJzMini (tvAE_thenBody c.patOff) tvAE_ret))
      c.cfg c.dataBits c.witBits
      (fun s => ∃ cp cnt, c.CmnOk cp cnt s.mem ∧
        c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly cp cnt 0 0 0 0 0 0) Δp s)
      c.Post ((2 ^ 30 + 1) * (tvEntryStepTime c.patTime + 20) + 100) := by
    let PIf : MiniState → Prop := fun s => ∃ cp cnt, c.CmnOk cp cnt s.mem ∧
      c.FI c.Mut (c.env c.cur0 c.base c.jBlk c.tPos c.tPoly cp cnt 0 0 0 0 0 0) Δp s
    have hIfT : MiniStateOk c.lib (tvAE_thenBody c.patOff) c.cfg c.dataBits c.witBits
        (fun s => ∃ sm, PIf sm ∧
          tvAE_gt30E.eval c.cfg c.witBits sm.mem (readEnv c.fp 18 sm) = 0 ∧
          MiniFrameOk c.cfg c.Mut c.dataBits c.witBits s c.fp 18 (readEnv c.fp 18 sm) [] c.vs c.cs ∧
          MemFrame c.cfg.M (fun _ => False) sm s ∧
          s.mem.length ≤ sm.mem.length + tvAE_gt30E.memCost)
        c.Post ((2 ^ 30 + 1) * (tvEntryStepTime c.patTime + 20) + 60) :=
      miniStateOk_mono (fun s ⟨sm, ⟨cp, cnt, hcmn, hfi⟩, hev, hfs, hfr, hml⟩ => by
        rw [miniFrameOk_readEnv_eq hfi.1] at hev hfs
        have hle : cnt ≤ 30 := by
          change (if 30 < cnt then 1 else 0) = 0 at hev
          by_cases h : 30 < cnt
          · rw [if_pos h] at hev; exact absurd hev (by decide)
          · omega
        exact ⟨cp, cnt, hCmnFr hfr hcmn, hle, hfs, memFrame_false_to_frameMut hfi.2.1 hfr,
          by have := hfi.2.2; have : tvAE_gt30E.memCost = 12 := rfl; omega⟩)
        (fun _ h => h) le_rfl (tvAE_then_ok c hc)
    have hIfE : MiniStateOk c.lib tvAE_ret c.cfg c.dataBits c.witBits
        (fun s => ∃ sm, PIf sm ∧
          tvAE_gt30E.eval c.cfg c.witBits sm.mem (readEnv c.fp 18 sm) ≠ 0 ∧
          MiniFrameOk c.cfg c.Mut c.dataBits c.witBits s c.fp 18 (readEnv c.fp 18 sm) [] c.vs c.cs ∧
          MemFrame c.cfg.M (fun _ => False) sm s ∧
          s.mem.length ≤ sm.mem.length + tvAE_gt30E.memCost)
        c.Post 25 :=
      miniStateOk_mono (fun s ⟨sm, ⟨cp, cnt, hcmn, hfi⟩, hev, hfs, hfr, hml⟩ => by
        rw [miniFrameOk_readEnv_eq hfi.1] at hev hfs
        have hgt : 30 < cnt := by
          change (if 30 < cnt then 1 else 0) ≠ 0 at hev
          by_contra h; rw [if_neg h] at hev; exact hev rfl
        exact ⟨cp, cnt, hCmnFr hfr hcmn, hgt, hfs, memFrame_false_to_frameMut hfi.2.1 hfr,
          by have := hfi.2.2; have : tvAE_gt30E.memCost = 12 := rfl; omega⟩)
        (fun _ h => h) le_rfl (tvAE_else_ok c hc)
    intro code hext
    exact miniStateOk_mono
      (c := tvAE_gt30E.timeCost + max ((2 ^ 30 + 1) * (tvEntryStepTime c.patTime + 20) + 60) 25 + 2)
      (c' := (2 ^ 30 + 1) * (tvEntryStepTime c.patTime + 20) + 100)
      (fun _ h => h) (fun _ h => h) (by have : tvAE_gt30E.timeCost = 6 := rfl; omega)
      (miniStateOk_ifExpr (readEnv c.fp 18) tvAE_gt30E c.vs c.cs
        (fun s ⟨_, _, _, hfi⟩ => by
          rw [miniFrameOk_readEnv_eq hfi.1]
          have : tvAE_gt30E.memCost = 12 := rfl
          exact ⟨hfi.1, ⟨isMiniBinOp_lt, hc.w30, trivial, trivial⟩, by have := hfi.2.2; omega⟩)
        hIfT hIfE
        (fun s ⟨_, hok, _, _, hm4, _⟩ => ⟨hok.hLen, hm4⟩)
        (fun s p ⟨res, hok, h1, h2, h3, h4⟩ =>
          ⟨res, miniMachineOk_with_pc p hok, h1, h2, h3, h4⟩)) hext
  intro code hext
  refine miniStateOk_mono
    (c := (400 + 80 * c.cfg.M) + ((100 + fcrTime c.p.a c.p.logQ) +
      ((2 ^ 30 + 1) * (tvEntryStepTime c.patTime + 20) + 100)))
    (c' := tvEntryBodyTime c.cfg.M c.patTime)
    (fun _ h => h) (fun _ h => h) ?_
    (miniStateOk_seq (tvAE_prefix1_ok c hc) (miniStateOk_seq (tvAE_prefix2_ok c hc) hIf)) hext
  unfold tvEntryBodyTime TvAECtx.p
  exact tvAE_bodyTime_le c.cfg.M (fcrTime (tvParams c.cfg.M).a (tvParams c.cfg.M).logQ)
    ((2 ^ 30 + 1) * (tvEntryStepTime c.patTime + 20))

/-- Correctness of `tvEntryCode`: computes `tvEntryRes` on `[P, jj, tblsPtr, e, cur, opPtr]`,
allocating a fresh pattern array (preserving caller memory via `MemFrame (fun _ => False)`). -/
theorem tvEntry_execOk {lib : List MiniInstr} {L : TVAuditLib} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {patSub : List MiniInstr} {patOff patMem patTime : ℕ}
    (hS : TVAuditSpecs lib L cfg dataBits witBits)
    (hPat : MiniSubSpec patSub lib patOff cfg dataBits witBits
      (TVPatPre cfg dataBits) (TVPatPost cfg dataBits witBits)
      (fun _ => patMem) (fun _ => patTime))
    (hW : TVAuditWidth cfg) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (tvEntryCode patOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          TVEntryPre cfg dataBits s.mem args ∧
          s.mem.length + tvEntryMem cfg.M patMem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvEntryMem cfg.M patMem ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          TVEntryPost cfg dataBits witBits s.mem args s'.mem res)
        (fun _ => tvEntryTime cfg.M patTime) := by
  refine miniExecBlockOk_frameSubBody_mem (nArgs := 6) (K := 18)
    (fun _ => tvEntryBodyMem cfg.M patMem) (fun _ => tvEntryBodyTime cfg.M patTime) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, h, _⟩ => by rw [h]; rfl) ?_
  intro Mut args vs cs fp orig s0 _ hfpMin hfpOrig hfpS0 hMutB hfr0 hpre
  rcases hpre with ⟨P, jj, tblsPtr, e, cur0, opPtr, rfl, hPm, hv, hjj, he, hpv,
    ⟨st0, hst0, hsh0⟩, hop, hcur⟩
  intro code hext off ms b rem hcl hrel hlen hpc ⟨hfi, hmm⟩ hcont
  have hmax : s0.mem.length + tvEntryBodyMem cfg.M patMem ≤ cfg.maxMem := by
    have := hfi.2.1.1; omega
  rw [tvAE_env_init] at hfi
  let c : TvAECtx := ⟨lib, L, cfg, dataBits, witBits, patSub, patOff, patMem, patTime,
    Mut, vs, cs, fp, orig, s0, P, jj, tblsPtr, e, cur0, opPtr, st0⟩
  have hc : TvAEOk c := ⟨hS, hPat, hW, hPm, hv, hjj, he, hpv, ⟨hst0, hsh0⟩, hop, hcur,
    hfpMin, hfpOrig, hfpS0, hMutB, hfr0, hmax⟩
  exact tvAE_body_ok c hc hext hcl hrel hlen hpc hfi fun s' hpc' ⟨res, h1, h2, h3, _, h5⟩ =>
    hcont s' hpc' ⟨res, h1, h2, h3, h5⟩

end Proof

end Superlinear.ComputationBridge.TransferAudit
