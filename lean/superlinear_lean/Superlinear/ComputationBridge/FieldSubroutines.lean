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

public import Superlinear.ComputationBridge.CoreSubroutines

/-!
# Finite-Field and Flat-Circuit `MiniCEK` Subroutines

Provides verified `MiniSubSpec` implementations for `gfMul`, `f2XTwoPowMod`, `isIrredF2`,
`findIrredF2`, `gfPowLoop`, `gfInv`, `evalGFPolyMem`, `evalDeg30Addr`, and `evalB2FlatWit`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.FieldSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines

section MemCombinators

private theorem gfMul_time_le (m : ℕ) :
    m * 58 + 119 + (m * 140 + 137 + 6) ≤ m * 198 + 262 := by omega

private theorem list1_eq_inj {a a' : ℕ} (h : [a] = [a']) : a = a' := by
  injection h

private theorem list2_eq_inj {a b a' b' : ℕ} (h : [a, b] = [a', b']) : a = a' ∧ b = b' := by
  injection h with ha hr; injection hr with hb; exact ⟨ha, hb⟩

private theorem list3_eq_inj {a b c a' b' c' : ℕ} (h : [a, b, c] = [a', b', c']) :
    a = a' ∧ b = b' ∧ c = c' := by
  injection h with ha hr; injection hr with hb hr2; injection hr2 with hc; exact ⟨ha, hb, hc⟩

private theorem list4_eq_inj {a b c d a' b' c' d' : ℕ}
    (h : [a, b, c, d] = [a', b', c', d']) : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  injection h with ha hr; injection hr with hb hr2
  injection hr2 with hc hr3; injection hr3 with hd; exact ⟨ha, hb, hc, hd⟩

private theorem list5_eq_inj {a b c d e a' b' c' d' e' : ℕ}
    (h : [a, b, c, d, e] = [a', b', c', d', e']) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
  injection h with ha hr; injection hr with hb hr2; injection hr2 with hc hr3
  injection hr3 with hd hr4; injection hr4 with he; exact ⟨ha, hb, hc, hd, he⟩

private theorem list6_eq_inj {a b c d e f a' b' c' d' e' f' : ℕ}
    (h : [a, b, c, d, e, f] = [a', b', c', d', e', f']) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' := by
  injection h with ha hr; injection hr with hb hr2; injection hr2 with hc hr3
  injection hr3 with hd hr4; injection hr4 with he hr5; injection hr5 with hf
  exact ⟨ha, hb, hc, hd, he, hf⟩

private theorem bud_le_add (sLen s0Len Y d memBud k0 k tot : ℕ)
    (hs : sLen ≤ s0Len + (Y + k0)) (hm : s0Len + memBud ≤ d)
    (hmem : memBud = Y + tot) (hk : k0 + k ≤ tot) :
    sLen + k ≤ d := by
  rw [hmem] at hm; omega

private theorem step_mul_le (idx cap stepMem s0Len sLen a b : ℕ)
    (hi : idx < cap) (hs : sLen ≤ s0Len + (idx * stepMem + a))
    (hab : a + b ≤ stepMem) :
    sLen + b ≤ s0Len + (cap * stepMem) := by
  have h1 : idx + 1 ≤ cap := hi
  have h2 : idx * stepMem + stepMem ≤ cap * stepMem := by
    calc idx * stepMem + stepMem = (idx + 1) * stepMem := (Nat.succ_mul _ _).symm
      _ ≤ cap * stepMem := Nat.mul_le_mul_right stepMem h1
  omega

private theorem step_succ_eq (idx stepMem s0Len sLen a b c : ℕ)
    (hs : sLen ≤ s0Len + (idx * stepMem + a) + b + c)
    (habc : a + b + c ≤ stepMem) :
    sLen ≤ s0Len + ((idx + 1) * stepMem) := by
  rw [Nat.succ_mul]; omega

theorem memFrame_ge_len_eq {M fp K : ℕ} {s0 s' : MiniState}
    (h : MemFrame M (fun a => (fp ≤ a ∧ a < fp + K) ∨ s0.mem.length ≤ a) s0 s') :
    MemFrame M (fun a => fp ≤ a ∧ a < fp + K) s0 s' :=
  ⟨h.1, fun a ha hnot hne =>
    h.2 a ha (fun hor => hor.elim hnot (fun hge => absurd ha (Nat.not_lt.mpr hge))) hne⟩

theorem memFrame_set_after_len {M fp K addr val : ℕ} {s0 s s' : MiniState}
    (hf : MemFrame M (fun a => fp ≤ a ∧ a < fp + K) s0 s)
    (hlen : s0.mem.length ≤ addr) (hset : s'.mem = s.mem.set addr val) :
    MemFrame M (fun a => fp ≤ a ∧ a < fp + K) s0 s' := by
  refine ⟨by rw [hset, List.length_set]; exact hf.1, fun a ha hnot hne => ?_⟩
  have hneAddr : a ≠ addr := fun heq => absurd (heq ▸ ha) (Nat.not_lt.mpr hlen)
  rw [hset, List.getElem?_set_ne hneAddr.symm]
  exact hf.2 a ha hnot hne

theorem miniExpr_eval_memFrame {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool}
    {s1 s2 : MiniState} {env : Fin K → ℕ} (hf : MemFrame cfg.M (fun _ => False) s1 s2)
    (e : MiniExpr K) (hsafe : e.safe cfg witBits s1.mem env) :
    e.eval cfg witBits s2.mem env = e.eval cfg witBits s1.mem env ∧
      e.safe cfg witBits s2.mem env := by
  induction e with
  | const c => exact ⟨rfl, hsafe⟩
  | var i => exact ⟨rfl, trivial⟩
  | dataLen => exact ⟨rfl, trivial⟩
  | witLen => exact ⟨rfl, trivial⟩
  | witBit e ih =>
    obtain ⟨hev, hsf⟩ := ih hsafe
    exact ⟨by simp [MiniExpr.eval, hev], by simp [MiniExpr.safe, hsf]⟩
  | load e ih =>
    obtain ⟨hev, hsf⟩ := ih hsafe.1
    have hlt1 : e.eval cfg witBits s1.mem env < s1.mem.length := hsafe.2.1
    have hneM : e.eval cfg witBits s1.mem env ≠ cfg.M := hsafe.2.2
    have hget : s2.mem[e.eval cfg witBits s1.mem env]? =
        s1.mem[e.eval cfg witBits s1.mem env]? :=
      hf.2 _ hlt1 (fun h => h) hneM
    have hlt2 : e.eval cfg witBits s2.mem env < s2.mem.length := by
      rw [hev]; exact lt_of_lt_of_le hlt1 hf.1
    refine ⟨?_, hsf, hlt2, by rw [hev]; exact hneM⟩
    simp only [MiniExpr.eval, List.getD_eq_getElem?_getD, hev, hget]
  | clog2 e ih =>
    obtain ⟨hev, hsf⟩ := ih hsafe
    exact ⟨by simp [MiniExpr.eval, hev], by simp [MiniExpr.safe, hsf]⟩
  | bin op e1 e2 ih1 ih2 =>
    obtain ⟨hop, hs1, hs2, hbin⟩ := hsafe
    obtain ⟨hev1, hsf1⟩ := ih1 hs1
    obtain ⟨hev2, hsf2⟩ := ih2 hs2
    refine ⟨by simp [MiniExpr.eval, hev1, hev2], ?_⟩
    simp only [MiniExpr.safe, hev1, hev2]
    exact ⟨hop, hsf1, hsf2, hbin⟩

theorem miniStateOk_allocSet {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {i : Fin K} {nE : MiniExpr K} {P Q : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    (hP : ∀ s, P s → FrameInv cfg Mut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      nE.safe cfg witBits s.mem (envOf s) ∧
      s.mem.length + nE.memCost + nE.eval cfg witBits s.mem (envOf s) + 16 ≤ cfg.maxMem)
    (hQ : ∀ s s' ptr, P s →
      let n := nE.eval cfg witBits s.mem (envOf s)
      let Mut' : ℕ → Prop := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n)
      s.mem.length ≤ ptr →
      s'.mem.length = ptr + n + 12 →
      FrameInv cfg Mut' dataBits witBits fp K s0
        (Function.update (envOf s) i ptr) vs cs
        (Δ + nE.memCost + n + 12) s' →
      (∀ idx, idx < n → s'.mem[ptr + idx]? = some 0) → Q s') :
    MiniStateOk lib
      (seqMini (nE.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 i.1)))
      cfg dataBits witBits P Q (nE.timeCost + 6) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  obtain ⟨⟨hf, hf0, hml⟩, hs, hmm⟩ := hP ms hp
  let n := nE.eval cfg witBits ms.mem (envOf ms)
  have h1 : MiniExecBlockOk lib (nE.compile 0) cfg dataBits witBits
      (fun s => s = ms ∧ P s)
      (fun _ s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [n] vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + nE.memCost)
      (fun _ => nE.timeCost) :=
    (miniFrameOk_expr (lib := lib) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (envOf ms) nE [] vs cs)
      |> miniExecBlockOk_mono (Pre' := fun s => s = ms ∧ P s)
        (Post' := fun _ s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [n] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + nE.memCost)
        (fun _ h => by rw [h.1]; exact ⟨hf, hs, by omega⟩)
        (fun _ _ ⟨heq, _⟩ ⟨hf1, hfr1, hm1⟩ =>
          ⟨by rw [heq] at hf1; exact hf1, by rw [heq] at hfr1; exact hfr1,
            by rw [heq] at hm1; exact hm1⟩)
        (fun _ _ => le_rfl)
  let MidA : MiniState → Prop := fun s2 =>
    ∃ s1, MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [n] vs cs ∧
      MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + nE.memCost ∧
      let ptr := s1.mem.length
      let Mut' : ℕ → Prop := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n)
      MiniFrameOk cfg Mut' dataBits witBits s2 fp K (envOf ms) [ptr] vs cs ∧
      MemFrame cfg.M (fun _ => False) s1 s2 ∧ s2.mem.length = ptr + n + 2 ∧
      ∀ idx, idx < n → s2.mem[ptr + idx]? = some 0
  let PostA : MiniState → Prop := fun s' =>
    ∃ ptr, ms.mem.length ≤ ptr ∧ s'.mem.length = ptr + n + 12 ∧
      FrameInv cfg (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n)) dataBits witBits fp K s0
        (Function.update (envOf ms) i ptr) vs cs (Δ + nE.memCost + n + 12) s' ∧
      (∀ idx, idx < n → s'.mem[ptr + idx]? = some 0)
  have hAlloc : MiniExecBlockOk lib [⟨.alloc, 0⟩] cfg dataBits witBits
      (fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [n] vs cs ∧
        s1.mem.length + n + 4 ≤ cfg.maxMem)
      (fun s1 s2 =>
        let ptr := s1.mem.length
        let Mut' : ℕ → Prop := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n)
        MiniFrameOk cfg Mut' dataBits witBits s2 fp K (envOf ms) [ptr] vs cs ∧
        MemFrame cfg.M (fun _ => False) s1 s2 ∧ s2.mem.length = ptr + n + 2 ∧
        ∀ idx, idx < n → s2.mem[ptr + idx]? = some 0)
      (fun _ => 1) :=
    fun {c2} he2 => miniFrameOk_alloc (lib := lib) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (envOf ms) (n := n) [] vs cs he2
  have hSetLoc : MiniExecBlockOk lib (setLocalProg 0 i.1) cfg dataBits witBits
      MidA (fun _ s' => PostA s') (fun _ => 5) :=
    fun {code2} he2 off2 ms2 b2 rem2 hc2 hrel2 hlen2 hpc2 hmid hcont2 => by
      rcases hmid with ⟨s1, hf1, hms1, hs1len, hf2, hfr2, hm2len, hz2⟩
      let ptr := s1.mem.length
      let Mut' : ℕ → Prop := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n)
      have hm2Max : ms2.mem.length + 14 ≤ cfg.maxMem := by omega
      exact (miniFrameOk_setLocal (lib := lib) (Mut := Mut') (envOf ms) i (v := ptr) [] vs cs)
        he2 hc2 hrel2 hlen2 hpc2 ⟨hf2, hm2Max⟩
        fun s' hpc' ⟨hf', hfr', hm'len⟩ => by
          have hfrAll : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s' :=
            memFrame_frameMut_trans
              (memFrame_false_to_frameMut (memFrame_false_to_frameMut hf0 hms1) hfr2) hfr'
          have hz' : ∀ idx, idx < n → s'.mem[ptr + idx]? = some 0 := by
            intro idx hidx
            have hlt : ptr + idx < ms2.mem.length := by rw [hm2len]; omega
            have hne : ¬ (fp ≤ ptr + idx ∧ ptr + idx < fp + K) := by
              have := hf1.2.2.1; have := hms1.1; omega
            have hneM : ptr + idx ≠ cfg.M := by
              have := cfg.minAddr_ge; have := hf1.2.1; have := hf1.2.2.1; have := hms1.1; omega
            exact (hfr'.2 (ptr + idx) hlt hne hneM).trans (hz2 idx hidx)
          exact hcont2 s' hpc' ⟨ptr, hms1.1, by omega, ⟨hf', hfrAll, by omega⟩, hz'⟩
  have h2 : MiniExecBlockOk lib (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 i.1)) cfg dataBits witBits
      (fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [n] vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + nE.memCost)
      (fun _ s' => PostA s') (fun _ => 6) :=
    miniExecBlockOk_seq
      (hAlloc |> miniExecBlockOk_mono
        (Pre' := fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [n] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + nE.memCost)
        (fun s1 ⟨hf1, _, hm1⟩ => ⟨hf1, by omega⟩) (fun _ _ _ h => h) (fun _ _ => le_rfl))
      hSetLoc
      (fun s1 s2 ⟨hf1, hms1, hm1⟩ ⟨hf2, hfr2, hm2, hz2⟩ =>
        ⟨s1, hf1, hms1, hm1, hf2, hfr2, hm2, hz2⟩)
      (fun _ _ _ _ _ h => h) (fun _ _ => by decide) (fun _ _ _ _ => by decide)
  refine miniHaltsWith_mono (by omega)
    (miniExecBlockOk_seq
      (PostSeq := fun _ s' => Q s') (BSeq := fun _ => nE.timeCost + 6)
      h1 h2
      (fun _ _ _ h => h)
      (fun s _ s' ⟨heqS, hsP⟩ _ ⟨ptr, hptr, hlen', hfInv, hz⟩ => by
        subst heqS; exact hQ s s' ptr hsP hptr hlen' hfInv hz)
      (fun _ _ => by omega) (fun _ _ _ _ => le_rfl)
      hext hc hrel hlen hpc ⟨rfl, hp⟩ hcont)

theorem miniStateOk_store {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {addrE valE : MiniExpr K} {P Q : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    (hP : ∀ s, P s → FrameInv cfg Mut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      addrE.safe cfg witBits s.mem (envOf s) ∧
      valE.safe cfg witBits s.mem (envOf s) ∧
      s.mem.length + addrE.memCost + valE.memCost + 12 ≤ cfg.maxMem ∧
      let addr := addrE.eval cfg witBits s.mem (envOf s)
      Mut addr ∧ ¬ (fp ≤ addr ∧ addr < fp + K) ∧ s0.mem.length ≤ addr ∧ addr < s.mem.length)
    (hQ : ∀ s s', P s →
      let addr := addrE.eval cfg witBits s.mem (envOf s)
      let val := valE.eval cfg witBits s.mem (envOf s)
      FrameInv cfg Mut dataBits witBits fp K s0 (envOf s) vs cs
        (Δ + addrE.memCost + valE.memCost) s' →
      s'.mem.length ≤ s.mem.length + addrE.memCost + valE.memCost →
      (∀ idx, idx < s.mem.length → idx ≠ addr → idx ≠ cfg.M → s'.mem[idx]? = s.mem[idx]?) →
      s'.mem[addr]? = some val →
      Q s') :
    MiniStateOk lib
      (seqMini (addrE.compile 0) (seqMini (valE.compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits P Q (addrE.timeCost + valE.timeCost + 1) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  obtain ⟨⟨hf, hf0, hml⟩, hsA, hsV, hmm, hmut, hnout, hge0, hltMs⟩ := hP ms hp
  let addr := addrE.eval cfg witBits ms.mem (envOf ms)
  let val := valE.eval cfg witBits ms.mem (envOf ms)
  have h1 : MiniExecBlockOk lib (addrE.compile 0) cfg dataBits witBits
      (fun s => s = ms ∧ P s)
      (fun _ s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [addr] vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + addrE.memCost)
      (fun _ => addrE.timeCost) :=
    (miniFrameOk_expr (lib := lib) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (envOf ms) addrE [] vs cs)
      |> miniExecBlockOk_mono (Pre' := fun s => s = ms ∧ P s)
        (Post' := fun _ s1 =>
          MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [addr] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + addrE.memCost)
        (fun _ h => by rw [h.1]; exact ⟨hf, hsA, by omega⟩)
        (fun _ _ ⟨heq, _⟩ ⟨hf1, hfr1, hm1⟩ =>
          ⟨by rw [heq] at hf1; exact hf1, by rw [heq] at hfr1; exact hfr1,
            by rw [heq] at hm1; exact hm1⟩)
        (fun _ _ => le_rfl)
  have h2 : MiniExecBlockOk lib (seqMini (valE.compile 1) [⟨.store, 0⟩]) cfg dataBits witBits
      (fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [addr] vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + addrE.memCost)
      (fun _ s' => FrameInv cfg Mut dataBits witBits fp K s0 (envOf ms) vs cs
        (Δ + addrE.memCost + valE.memCost) s' ∧
        s'.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost ∧
        (∀ idx, idx < ms.mem.length → idx ≠ addr → idx ≠ cfg.M → s'.mem[idx]? = ms.mem[idx]?) ∧
        s'.mem[addr]? = some val)
      (fun _ => valE.timeCost + 1) := by
    have hVexpr : MiniExecBlockOk lib (valE.compile 1) cfg dataBits witBits
        (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K (envOf ms) [addr] vs cs ∧
          valE.safe cfg witBits s.mem (envOf ms) ∧ s.mem.length + valE.memCost + 12 ≤ cfg.maxMem)
        (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K (envOf ms)
          (valE.eval cfg witBits s.mem (envOf ms) :: [addr]) vs cs ∧
          MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length ≤ s.mem.length + valE.memCost)
        (fun _ => valE.timeCost) :=
      miniFrameOk_expr (lib := lib) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (envOf ms) valE [addr] vs cs
    have hSt : MiniExecBlockOk lib [⟨.store, 0⟩] cfg dataBits witBits
        (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K (envOf ms) [val, addr] vs cs ∧
          s.mem.length + 4 ≤ cfg.maxMem ∧ Mut addr ∧ ¬ (fp ≤ addr ∧ addr < fp + K))
        (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K (envOf ms) [] vs cs ∧
          MemFrame cfg.M Mut s s' ∧ s'.mem.length = s.mem.length ∧
          s'.mem = s.mem.set addr val)
        (fun _ => 1) :=
      miniFrameOk_store (lib := lib) (cfg := cfg) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) (fp := fp) (envOf ms) (addr := addr)
        (val := val) [] vs cs
    have hV : MiniExecBlockOk lib (valE.compile 1) cfg dataBits witBits
        (fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [addr] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + addrE.memCost)
        (fun _ m2 =>
          MiniFrameOk cfg Mut dataBits witBits m2 fp K (envOf ms) [val, addr] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms m2 ∧
          m2.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost)
        (fun _ => valE.timeCost) :=
      hVexpr |> miniExecBlockOk_mono
        (Pre' := fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [addr] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + addrE.memCost)
        (Post' := fun _ m2 =>
          MiniFrameOk cfg Mut dataBits witBits m2 fp K (envOf ms) [val, addr] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms m2 ∧
          m2.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost)
        (fun s1 ⟨hf1, hfr1, hm1⟩ =>
          ⟨hf1, (miniExpr_eval_memFrame hfr1 valE hsV).2, by omega⟩)
        (fun s1 m2 ⟨_, hfr1, hm1⟩ ⟨hf2, hfr2, hm2⟩ => by
          have hevV := (miniExpr_eval_memFrame hfr1 valE hsV).1
          change valE.eval cfg witBits s1.mem (envOf ms) = val at hevV
          rw [hevV] at hf2
          exact ⟨hf2, memFrame_trans hfr1 hfr2 (fun _ _ h => h), by omega⟩)
        (fun _ _ => le_rfl)
    have hS : MiniExecBlockOk lib [⟨.store, 0⟩] cfg dataBits witBits
        (fun m2 =>
          MiniFrameOk cfg Mut dataBits witBits m2 fp K (envOf ms) [val, addr] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms m2 ∧
          m2.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost)
        (fun _ s' => FrameInv cfg Mut dataBits witBits fp K s0 (envOf ms) vs cs
          (Δ + addrE.memCost + valE.memCost) s' ∧
          s'.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost ∧
          (∀ idx, idx < ms.mem.length → idx ≠ addr → idx ≠ cfg.M →
            s'.mem[idx]? = ms.mem[idx]?) ∧
          s'.mem[addr]? = some val)
        (fun _ => 1) :=
      hSt |> miniExecBlockOk_mono
        (Pre' := fun m2 =>
          MiniFrameOk cfg Mut dataBits witBits m2 fp K (envOf ms) [val, addr] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms m2 ∧
          m2.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost)
        (Post' := fun _ s' => FrameInv cfg Mut dataBits witBits fp K s0 (envOf ms) vs cs
          (Δ + addrE.memCost + valE.memCost) s' ∧
          s'.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost ∧
          (∀ idx, idx < ms.mem.length → idx ≠ addr → idx ≠ cfg.M →
            s'.mem[idx]? = ms.mem[idx]?) ∧
          s'.mem[addr]? = some val)
        (fun m2 ⟨hf2, _, hm12⟩ => ⟨hf2, by omega, hmut, hnout⟩)
        (fun m2 s' ⟨_, hfr12, hm12⟩ ⟨hf', _, hm', hset'⟩ => by
          have hfrAll : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s' :=
            memFrame_set_after_len (memFrame_false_to_frameMut hf0 hfr12) hge0 hset'
          have hltAddr : addr < m2.mem.length := lt_of_lt_of_le hltMs hfr12.1
          refine ⟨⟨hf', hfrAll, by omega⟩, by omega,
            fun idx hltIdx hne hneM => ?_, by rw [hset']; simp [hltAddr]⟩
          rw [hset', List.getElem?_set_ne hne.symm]
          exact hfr12.2 idx hltIdx (fun h => h) hneM)
        (fun _ _ => le_rfl)
    intro c2 he2
    refine miniExecBlockOk_seq
      (PostSeq := fun _ s' => FrameInv cfg Mut dataBits witBits fp K s0 (envOf ms) vs cs
        (Δ + addrE.memCost + valE.memCost) s' ∧
        s'.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost ∧
        (∀ idx, idx < ms.mem.length → idx ≠ addr → idx ≠ cfg.M →
          s'.mem[idx]? = ms.mem[idx]?) ∧
        s'.mem[addr]? = some val)
      (BSeq := fun _ => valE.timeCost + 1)
      hV hS (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun _ _ => by omega) (fun _ _ _ _ => le_rfl) he2
  refine miniHaltsWith_mono (by omega)
    (miniExecBlockOk_seq
      (PostSeq := fun _ s' => Q s') (BSeq := fun _ => addrE.timeCost + valE.timeCost + 1)
      h1 h2
      (fun _ _ _ h => h)
      (fun s _ s' ⟨heqS, hsP⟩ _ ⟨hfInv, hlen', hpres, hval⟩ => by
        subst heqS; exact hQ s s' hsP hfInv hlen' hpres hval)
      (fun _ _ => by omega) (fun _ _ _ _ => le_rfl)
      hext hc hrel hlen hpc ⟨rfl, hp⟩ hcont)

theorem miniStateOk_returnExpr_shrink {lib : List MiniInstr} {cfg : MiniCfg}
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
        have hml0' : s2.mem.length ≤ s0.mem.length + Δ + e.memCost + 4 := by omega
        exact ⟨[resVal], by simpa using hok2, hfrAll, hml0', hPost ms s2 hp hfrAll hml0'⟩)
      (fun _ _ => le_rfl)
      (miniExecBlockOk_of_blockOk
        (miniFrameOk_freeFrame_shrink (envOf ms) resVal vs cs hSubMut hBound))
  refine miniHaltsWith_mono (by omega)
    (miniExecBlockOk_seq h1 h2
      (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun _ _ => by omega) (fun _ _ _ _ => le_rfl)
      hext hc hrel hlen hpc ⟨rfl, hp⟩ hcont)

theorem getElem?_some_lt {α : Type _} {l : List α} {i : ℕ} {v : α}
    (h : l[i]? = some v) : i < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem getElem?_some_getD {l : List ℕ} {i v : ℕ} (h : l[i]? = some v) :
    l.getD i 0 = v := by
  simp [List.getD, h]

theorem memFrame_false_range_getD {M : ℕ} {m0 m1 : MiniState} {ptr len : ℕ}
    (hfr : MemFrame M (fun _ => False) m0 m1)
    (hOk : ∀ j, j < len → ptr + j < m0.mem.length ∧ ptr + j ≠ M) :
    ∀ j, j < len → ptr + j < m1.mem.length ∧ ptr + j ≠ M ∧
      m1.mem.getD (ptr + j) 0 = m0.mem.getD (ptr + j) 0 := by
  intro j hj
  obtain ⟨hlt, hne⟩ := hOk j hj
  refine ⟨lt_of_lt_of_le hlt hfr.1, hne, ?_⟩
  have hget := hfr.2 (ptr + j) hlt (fun h => h) hne
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]

theorem memFrame_mut_range_getD {M fp K : ℕ} {s0 s1 : MiniState} {ptr len : ℕ}
    (hfr : MemFrame M (fun a => fp ≤ a ∧ a < fp + K) s0 s1)
    (hOk : ∀ j, j < len → ptr + j < s0.mem.length ∧ ptr + j ≠ M ∧ ptr + j < fp) :
    ∀ j, j < len → ptr + j < s1.mem.length ∧ ptr + j ≠ M ∧ ptr + j < fp ∧
      s1.mem.getD (ptr + j) 0 = s0.mem.getD (ptr + j) 0 := by
  intro j hj
  obtain ⟨hlt, hne, hfp⟩ := hOk j hj
  refine ⟨lt_of_lt_of_le hlt hfr.1, hne, hfp, ?_⟩
  have hget := hfr.2 (ptr + j) hlt (by omega) hne
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]

theorem miniCallPush_range_getD {M v : ℕ} {m : MiniState} {ptr len : ℕ}
    (hOk : ∀ j, j < len → ptr + j < m.mem.length ∧ ptr + j ≠ M) :
    (miniCallPush M v m).mem.length = m.mem.length + 2 ∧
    ∀ j, j < len → ptr + j < (miniCallPush M v m).mem.length ∧ ptr + j ≠ M ∧
      (miniCallPush M v m).mem.getD (ptr + j) 0 = m.mem.getD (ptr + j) 0 := by
  dsimp only [miniCallPush]
  have hlen : ((m.mem ++ [v, m.csp]).set M (m.mem ++ [v, m.csp]).length).length =
      m.mem.length + 2 := by
    simp [List.length_set, List.length_append]
  refine ⟨hlen, fun j hj => ?_⟩
  obtain ⟨hlt, hne⟩ := hOk j hj
  refine ⟨by omega, hne, ?_⟩
  have hget : ((m.mem ++ [v, m.csp]).set M (m.mem.length + 2))[ptr + j]? = m.mem[ptr + j]? := by
    rw [List.getElem?_set_ne hne.symm, List.getElem?_append_left hlt]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hget]

theorem miniExecBlockOk_frameSubBody_mem {lib : List MiniInstr} {nArgs K : ℕ}
    (bodyMem bodyTime : List ℕ → ℕ)
    {body : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    (hArgsK : nArgs ≤ K)
    (hPreArgs : ∀ mem args, PreMem mem args → args.length = nArgs)
    (hBody : ∀ (Mut : ℕ → Prop) (args vs cs : List ℕ) (fp : ℕ) (orig s0 : MiniState),
      args.length = nArgs → cfg.minAddr ≤ fp → orig.mem.length + 2 = fp →
      fp + K ≤ s0.mem.length → (∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp) →
      MemFrame cfg.M (fun _ => False) orig s0 → PreMem orig.mem args →
      MiniStateOk lib body cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp K s0
            (fun j : Fin K => args.getD j.1 0) vs cs 0 s ∧
          s.mem.length + bodyMem args ≤ cfg.maxMem)
        (fun s' => ∃ res,
          MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem args ∧
          PostMem orig.mem args s'.mem res)
        (bodyTime args)) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (seqMini (allocFrameProg nArgs K) body) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          PreMem s.mem args ∧
          s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ PostMem s.mem args s'.mem res)
        (fun _ => 2 + 6 * nArgs + bodyTime args) := by
  intro Mut args vs r cs code hext off ms b remFuel hc hrel hlen hpc
    ⟨hok0, hpre0, hmm0⟩ hcont
  have hArgsLen : args.length = nArgs := hPreArgs ms.mem args hpre0
  let fp := ms.mem.length + 2
  let env0 : Fin K → ℕ := fun j : Fin K => args.getD j.1 0
  have hfpMin : cfg.minAddr ≤ fp := by have := hok0.hLen; dsimp only [fp]; omega
  have hMutB : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp := by
    intro a ha; have := hok0.hMutBound a ha; dsimp only [fp]; omega
  have hAllocLen : (allocFrameProg nArgs K).length =
      (allocFrameProg args.length K).length := by rw [hArgsLen]
  let PreA : MiniState → Prop := fun s =>
    MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
      s = ms ∧ PreMem s.mem args ∧
      s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) + 4 ≤ cfg.maxMem
  let MidA : MiniState → MiniState → Prop := fun _ s1 =>
    FrameInv cfg Mut dataBits witBits fp K s1 env0 vs (r :: cs) 0 s1 ∧
    MemFrame cfg.M (fun _ => False) ms s1 ∧
    s1.mem.length = ms.mem.length + K + 4 + 14 * nArgs ∧
    s1.mem.length + bodyMem args ≤ cfg.maxMem
  let PostOut : MiniState → MiniState → Prop := fun s s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
      MemFrame cfg.M (fun _ => False) s s' ∧
      s'.mem.length ≤ s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) ∧
      s'.mem.length + 4 ≤ cfg.maxMem ∧ PostMem s.mem args s'.mem res
  have hAllocExec : MiniExecBlockOk lib (allocFrameProg nArgs K) cfg dataBits witBits
      PreA MidA (fun _ => 2 + 6 * nArgs) := by
    intro c' _ off' ms' b' rem' hc' hrel' hlen' hpc' ⟨hok', hmEq, hpre', hmm'⟩ hcont'
    refine miniHaltsWith_mono (by dsimp only; rw [hArgsLen])
      (miniBlockOk_allocFrame (cfg := cfg) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) args K
        (by rw [hArgsLen]; exact hArgsK) vs (r :: cs)
        hc' (by simpa [hArgsLen] using hrel') (by simpa [hArgsLen] using hlen')
        hpc' ⟨hok', by rw [hArgsLen]; omega⟩ (fun s1 hpc1 ⟨hf1, hfr1, hm1, hfp1⟩ => ?_))
    have henvEq : (fun j : Fin K => if h : j.1 < args.length then args[j.1]'h else 0) =
        env0 := by
      funext j; simp only [env0, List.getD_eq_getElem?_getD]
      split_ifs with hj
      · rw [List.getElem?_eq_getElem hj]; rfl
      · rw [List.getElem?_eq_none (by omega)]; rfl
    rw [henvEq, hmEq] at hf1
    rw [hArgsLen, hmEq] at hm1
    have hfrMs : MemFrame cfg.M (fun _ => False) ms s1 := hmEq ▸ hfr1
    exact hcont' s1 (by simpa [hArgsLen] using hpc1)
      ⟨⟨hf1, memFrame_refl cfg.M _ s1, le_rfl⟩, hfrMs, hm1, by rw [hmEq] at hmm'; omega⟩
  exact (miniExecBlockOk_seq
    (Pre1 := PreA) (Pre2 := fun s1 => ∃ s0, MidA s0 s1)
    (Post1 := MidA) (Post2 := fun s1 s' => ∃ s0, MidA s0 s1 ∧ PostOut ms s')
    (PostSeq := PostOut) (B1 := fun _ => 2 + 6 * nArgs) (B2 := fun _ => bodyTime args)
    (BSeq := fun _ => 2 + 6 * nArgs + bodyTime args)
    hAllocExec
    (fun {c'} he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨s0, hmid⟩ hcont' =>
      (hBody Mut args vs (r :: cs) fp ms ms' hArgsLen hfpMin rfl
        (by dsimp only [fp]; omega) hMutB hmid.2.1 hpre0)
        he' hc' hrel' hlen' hpc' ⟨hmid.1, hmid.2.2.2⟩
        fun s2 hpc2 ⟨res, hok2, hf12, hml2, hp2⟩ =>
          have hfMs2 : MemFrame cfg.M (fun _ => False) ms s2 :=
            memFrame_of_alloc_frame hmid.2.1 rfl hf12 (memFrame_refl cfg.M _ s2)
          hcont' s2 hpc2 ⟨s0, hmid, res, hok2, hfMs2, by omega, by omega, hp2⟩)
    (fun s0 s1 _ hmid => ⟨s0, hmid⟩)
    (fun s s1 s2 ⟨_, hmEq, _, _⟩ ⟨_, _, hm1, _⟩ ⟨_, _, res, hok2, hfMs2, hml2, hmm2, hp2⟩ => by
      subst hmEq
      exact ⟨res, hok2, hfMs2, hml2, hmm2, hp2⟩)
    (fun _ _ => by omega)
    (fun _ _ _ _ => by omega))
    hext hc hrel hlen hpc ⟨hok0, rfl, hpre0, hmm0⟩ hcont

end MemCombinators

section FieldMath

theorem f2XTwoPowMod_lt {p m e : ℕ} (hpLo : 2 ^ m ≤ p) (hpHi : p < 2 ^ (m + 1)) :
    f2XTwoPowMod p m e < 2 ^ m := by
  induction e with
  | zero => exact f2PolyMod_lt hpLo hpHi
  | succ _ _ => exact f2PolyMod_lt hpLo hpHi

def f2XTwoPowLoop (p m rem : ℕ) : ℕ → ℕ
  | 0 => rem
  | k + 1 => f2XTwoPowLoop p m (f2PolyMod (f2PolyMul rem rem) p m) k

theorem f2XTwoPowLoop_spec (p m idx k : ℕ) :
    f2XTwoPowLoop p m (f2XTwoPowMod p m idx) k = f2XTwoPowMod p m (idx + k) := by
  induction k generalizing idx with
  | zero => rfl
  | succ k' ih =>
    rw [f2XTwoPowLoop, Nat.add_succ, ← Nat.succ_add]
    exact ih (idx + 1)

theorem gfMul_lt {irred m a b : ℕ} (hpLo : 2 ^ m ≤ irred) (hpHi : irred < 2 ^ (m + 1)) :
    gfMul irred m a b < 2 ^ m :=
  f2PolyMod_lt hpLo hpHi

theorem gfPowLoop_lt {irred m base e acc bit : ℕ}
    (hpLo : 2 ^ m ≤ irred) (hpHi : irred < 2 ^ (m + 1)) (hacc : acc < 2 ^ m) :
    gfPowLoop irred m base e acc bit < 2 ^ m := by
  induction bit generalizing base e acc with
  | zero => exact hacc
  | succ b' ih =>
    dsimp only [gfPowLoop]
    apply ih
    split_ifs
    · exact gfMul_lt hpLo hpHi
    · exact hacc

theorem list_range_find_split (n k : ℕ) (f : ℕ → Bool)
    (hnone : (List.range k).find? f = none) (hk : k ≤ n) :
    (List.range n).find? f =
      ((List.range (n - k)).map (k + ·)).find? f := by
  have hsplit : List.range n = List.range k ++ (List.range (n - k)).map (k + ·) := by
    rw [← Nat.add_sub_of_le hk, List.range_add]
    congr 1; simp
  rw [hsplit, List.find?_append, hnone]; simp

end FieldMath

section FieldOps

/-! ### 9. `gfMul (irred, m, a, b)` -/

/-- Multiplication in `F_{2^m}`: `f2PolyMod (f2PolyMul a b) irred m`.
Locals (`K = 5`): `0: irred`, `1: m`, `2: a`, `3: b`, `4: prod`. -/
def gfMulCode (mulOff modOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 4 5)
    (seqMini
      (seqMini (compileArgs 0 [(.var 2 : MiniExpr 5), .var 3])
        (seqMini [⟨.call, mulOff⟩] (setLocalProg 0 4)))
      (seqMini
        (seqMini (compileArgs 0 [(.var 4 : MiniExpr 5), .var 0, .var 1])
          (seqMini [⟨.call, modOff⟩] (setLocalProg 0 4)))
        (seqMini ((MiniExpr.var 4 : MiniExpr 5).compile 0) freeFrameProg)))

theorem gfMul_execOk {lib : List MiniInstr} {cOffs : CoreOffsets} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} (hCore : CoreSpecs lib cOffs cfg dataBits witBits) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (gfMulCode cOffs.offF2PolyMul cOffs.offF2PolyMod) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧
            a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W) ∧
          s.mem.length + (5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360)) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b]))
        (fun _ => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧
      a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b]
  let memFn : List ℕ → ℕ := fun args => args.getD 1 0 * 370 + 360
  let timeFn : List ℕ → ℕ := fun args => args.getD 1 0 * 198 + 262
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 4) (K := 5)
    memFn timeFn (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, _, _, _, h, _⟩ => by rw [h]; rfl)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  rcases hpre with ⟨irred, m, a, bV, hargs, hirLo, hirHi, haM, hbM, hm2W⟩
  subst hargs
  have hmW : m < cfg.W := by omega
  have hm1W : m + 1 < cfg.W := by omega
  have h2mW : 2 * m < cfg.W := by omega
  have hpowMW : 2 ^ m < 2 ^ cfg.W := Nat.pow_lt_pow_right (by decide) hmW
  have ha1W : a + 1 < 2 ^ cfg.W := by omega
  let memBud := m * 370 + 360
  have hmemBudEq : memFn [irred, m, a, bV] = memBud := rfl
  let envFn : ℕ → Fin 5 → ℕ := fun prod j =>
    match j.1 with | 0 => irred | 1 => m | 2 => a | 3 => bV | _ => prod
  have henv0 : (fun j : Fin 5 => ([irred, m, a, bV] : List ℕ).getD j.1 0) = envFn 0 := by
    funext j; fin_cases j <;> rfl
  let Mid1 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn (f2PolyMul a bV)) vs cs (m * 110 + 165) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let OutPost : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 5) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [irred, m, a, bV] s'.mem res
  have hCall1 : MiniStateOk lib
      (seqMini (compileArgs 0 [(.var 2 : MiniExpr 5), .var 3])
        (seqMini [⟨.call, cOffs.offF2PolyMul⟩] (setLocalProg 0 4)))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0) vs cs 0 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      Mid1 (m * 58 + 119) :=
    miniStateOk_callSet hCore.specF2PolyMul
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, h⟩ => by rw [h]; rfl)
      (i := (4 : Fin 5)) (argEs := [(.var 2 : MiniExpr 5), .var 3]) (envOf := readEnv fp 5)
      (maxExtra := 37 + (m * 110 + 100)) (maxTime := 14 + (32 + (m + 1) * 58))
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hargsEv : evalArgs cfg witBits s.mem (envFn 0) [(.var 2 : MiniExpr 5), .var 3] =
            [a, bV] := rfl
        have has : argsSafe cfg witBits s.mem (envFn 0) [(.var 2 : MiniExpr 5), .var 3] :=
          ⟨trivial, trivial, trivial⟩
        have hlogA : Nat.clog 2 (a + 1) ≤ m := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
        have hmulEx : Nat.clog 2 (a + 1) * 110 ≤ m * 110 := Nat.mul_le_mul_right 110 hlogA
        have hmulTm : (Nat.clog 2 (a + 1) + 1) * 58 ≤ (m + 1) * 58 :=
          Nat.mul_le_mul_right 58 (by omega)
        have hmcA : argsMemCost [(.var 2 : MiniExpr 5), .var 3] = 16 := rfl
        refine ⟨hf1, has, ?_, ?_, ?_, ?_⟩
        · rw [hargsEv]; exact ⟨a, bV, m, m, rfl, haM, hbM, ha1W, by omega⟩
        · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
        · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
        · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
          have hs := hf1.2.2; dsimp only [memBud] at hm; omega)
      (fun s s' rv ⟨hf1, hm⟩ hf' _ hp' => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hf' hp'
        rcases hp' with ⟨a', b', hargsEq, hresEq⟩
        have hargsEq' : [a, bV] = [a', b'] := hargsEq
        obtain ⟨haEq, hbEq⟩ := list2_eq_inj hargsEq'
        subst haEq; subst hbEq
        have hrv : rv = f2PolyMul a bV := by
          have hhd := congrArg List.head? hresEq
          change some rv = some (f2PolyMul a bV) at hhd
          simpa using hhd
        subst hrv
        have hupd : Function.update (envFn 0) (4 : Fin 5) (f2PolyMul a bV) =
            envFn (f2PolyMul a bV) := by funext j; fin_cases j <;> rfl
        rw [hupd] at hf'
        have hmcA : argsMemCost [(.var 2 : MiniExpr 5), .var 3] = 16 := rfl
        have hs' := hf'.2.2; rw [hmcA] at hs'
        exact ⟨⟨hf'.1, hf'.2.1, by omega⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have : argsTimeCost [(.var 2 : MiniExpr 5), .var 3] = 8 := rfl; omega)
  let prodV := f2PolyMul a bV
  have hprodLt : prodV < 2 ^ (2 * m) := by
    rw [show 2 * m = m + m by omega]; exact f2PolyMul_lt haM hbM
  have hprod1W : prodV + 1 < 2 ^ cfg.W :=
    lt_of_le_of_lt hprodLt (Nat.pow_lt_pow_right (by decide) h2mW)
  have hCall2 : MiniStateOk lib
      (seqMini (compileArgs 0 [(.var 4 : MiniExpr 5), .var 0, .var 1])
        (seqMini [⟨.call, cOffs.offF2PolyMod⟩] (setLocalProg 0 4)))
      cfg dataBits witBits Mid1
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn (gfMul irred m a bV)) vs cs
        (m * 370 + 332) s ∧ s0.mem.length + memBud ≤ cfg.maxMem)
      (m * 140 + 137) :=
    miniStateOk_callSet hCore.specF2PolyMod
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, h⟩ => by rw [h]; rfl)
      (i := (4 : Fin 5)) (argEs := [(.var 4 : MiniExpr 5), .var 0, .var 1]) (envOf := readEnv fp 5)
      (maxExtra := 51 + (2 * m * 130 + 80)) (maxTime := 20 + (28 + (2 * m + 1) * 70))
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hargsEv : evalArgs cfg witBits s.mem (envFn prodV)
            [(.var 4 : MiniExpr 5), .var 0, .var 1] = [prodV, irred, m] := rfl
        have has : argsSafe cfg witBits s.mem (envFn prodV)
            [(.var 4 : MiniExpr 5), .var 0, .var 1] := ⟨trivial, trivial, trivial, trivial⟩
        have hlogP : Nat.clog 2 (prodV + 1) ≤ 2 * m :=
          (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
        have hmulEx : Nat.clog 2 (prodV + 1) * 130 ≤ 2 * m * 130 :=
          Nat.mul_le_mul_right 130 hlogP
        have hmulTm : (Nat.clog 2 (prodV + 1) + 1) * 70 ≤ (2 * m + 1) * 70 :=
          Nat.mul_le_mul_right 70 (by omega)
        have hmcA : argsMemCost [(.var 4 : MiniExpr 5), .var 0, .var 1] = 24 := rfl
        refine ⟨hf1, has, ?_, ?_, ?_, ?_⟩
        · rw [hargsEv]; exact ⟨prodV, irred, m, 2 * m, rfl, hirLo, hirHi, hprodLt, hprod1W,
            h2mW, hm1W⟩
        · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
        · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
        · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
          have hs := hf1.2.2; dsimp only [memBud] at hm; omega)
      (fun s s' rv ⟨hf1, hm⟩ hf' _ hp' => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hf' hp'
        rcases hp' with ⟨a', p', m', hargsEq, hresEq⟩
        have hargsEq' : [prodV, irred, m] = [a', p', m'] := hargsEq
        obtain ⟨haEq, hpEq, hmEq⟩ := list3_eq_inj hargsEq'
        subst haEq; subst hpEq; subst hmEq
        have hrv : rv = gfMul irred m a bV := by
          have hhd := congrArg List.head? hresEq
          change some rv = some (gfMul irred m a bV) at hhd
          simpa using hhd
        subst hrv
        have hupd : Function.update (envFn prodV) (4 : Fin 5) (gfMul irred m a bV) =
            envFn (gfMul irred m a bV) := by funext j; fin_cases j <;> rfl
        rw [hupd] at hf'
        have hmcA : argsMemCost [(.var 4 : MiniExpr 5), .var 0, .var 1] = 24 := rfl
        have hs' := hf'.2.2; rw [hmcA] at hs'
        exact ⟨⟨hf'.1, hf'.2.1, by omega⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have : argsTimeCost [(.var 4 : MiniExpr 5), .var 0, .var 1] = 12 := rfl; omega)
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 4 : MiniExpr 5).compile 0) freeFrameProg)
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn (gfMul irred m a bV)) vs cs
        (m * 370 + 332) s ∧ s0.mem.length + memBud ≤ cfg.maxMem)
      OutPost 6 :=
    miniStateOk_mono (fun _ h => h)
      (fun s' ⟨res, hok, hfr, hml, hp⟩ => ⟨res, hok, hfr,
        bud_le_add s'.mem.length s0.mem.length (m * 370) (s0.mem.length + memBud) memBud 344 0 360
          (by have hmV : (MiniExpr.var 4 : MiniExpr 5).memCost = 8 := rfl
              rw [hmV] at hml; exact hml) le_rfl rfl (by decide), hp⟩) le_rfl
      (miniStateOk_returnExpr (e := (.var 4 : MiniExpr 5)) (envOf := readEnv fp 5)
        (Δ := m * 370 + 332) (args := [irred, m, a, bV]) (PostMem := PostMem) hMutB
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmV : (MiniExpr.var 4 : MiniExpr 5).memCost = 8 := rfl
          have hleMax : s.mem.length + (MiniExpr.var 4 : MiniExpr 5).memCost + 12 ≤ cfg.maxMem := by
            rw [hmV, Nat.add_assoc s.mem.length]
            exact bud_le_add s.mem.length s0.mem.length (m * 370) cfg.maxMem memBud 332 20 360
              hf1.2.2 hm rfl (by decide)
          exact ⟨hf1, trivial, hleMax⟩)
        (fun s s' ⟨hf1, hm⟩ hfr hml => by
          rw [miniFrameOk_readEnv_eq hf1.1]; exact ⟨irred, m, a, bV, rfl, rfl⟩))
  have hSeq : MiniStateOk lib
      (seqMini
        (seqMini (compileArgs 0 [(.var 2 : MiniExpr 5), .var 3])
          (seqMini [⟨.call, cOffs.offF2PolyMul⟩] (setLocalProg 0 4)))
        (seqMini
          (seqMini (compileArgs 0 [(.var 4 : MiniExpr 5), .var 0, .var 1])
            (seqMini [⟨.call, cOffs.offF2PolyMod⟩] (setLocalProg 0 4)))
          (seqMini ((MiniExpr.var 4 : MiniExpr 5).compile 0) freeFrameProg)))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0) vs cs 0 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      OutPost (m * 58 + 119 + (m * 140 + 137 + 6)) :=
    miniStateOk_seq hCall1 (miniStateOk_seq hCall2 hRet)
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0
      (fun j : Fin 5 => ([irred, m, a, bV] : List ℕ).getD j.1 0) vs cs 0 s ∧
    PreMem s.mem [irred, m, a, bV] ∧ s.mem.length + memBud ≤ cfg.maxMem
  let QExit : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 5) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [irred, m, a, bV] s'.mem res
  have hmm' : ms.mem.length + memBud ≤ cfg.maxMem := hmm
  have htmEq : timeFn [irred, m, a, bV] = m * 198 + 262 := rfl
  have hmono : MiniStateOk lib
      (seqMini
        (seqMini (compileArgs 0 [(.var 2 : MiniExpr 5), .var 3])
          (seqMini [⟨.call, cOffs.offF2PolyMul⟩] (setLocalProg 0 4)))
        (seqMini
          (seqMini (compileArgs 0 [(.var 4 : MiniExpr 5), .var 0, .var 1])
            (seqMini [⟨.call, cOffs.offF2PolyMod⟩] (setLocalProg 0 4)))
          (seqMini ((MiniExpr.var 4 : MiniExpr 5).compile 0) freeFrameProg)))
      cfg dataBits witBits PEntry QExit (m * 198 + 262) :=
    hSeq |> miniStateOk_mono (P' := PEntry) (Q' := QExit) (c' := m * 198 + 262)
      (fun s ⟨hf, _, hm⟩ =>
        have hlen0 : s.mem.length = s0.mem.length :=
          le_antisymm (Nat.add_zero s0.mem.length ▸ hf.2.2) hf.2.1.1
        ⟨by rw [henv0] at hf; exact hf, by rw [← hlen0]; exact hm⟩)
      (fun s' h => h) (gfMul_time_le m)
  rw [← htmEq] at hmono
  exact hmono hext hc hrel hlen hpc
    ⟨hfi, ⟨irred, m, a, bV, rfl, hirLo, hirHi, haM, hbM, hm2W⟩, hmm'⟩ hcont

/-! ### 10. `f2XTwoPowMod (p, m, e)` -/

private theorem f2x_step_mem_le (m a b c : ℕ) (h : a + b + c ≤ 520) :
    (m * 370 + a) + b + c ≤ m * 370 + 520 := by omega

private theorem f2x_init_le (e m s0Len sLen a b : ℕ) (hs : sLen ≤ s0Len + a)
    (ha : a + b ≤ 440) : sLen + b ≤ s0Len + (440 + e * (m * 370 + 520) + 60) := by omega

private theorem f2x_loop_mem (idx e m s0Len sLen memBud a b : ℕ)
    (hi : idx < e) (hs : sLen ≤ s0Len + (440 + idx * (m * 370 + 520) + a))
    (hab : a + b ≤ 520) (hbm : memBud = 440 + e * (m * 370 + 520) + 60) :
    sLen + (m * 370 + b) ≤ s0Len + memBud := by
  have h1 : idx + 1 ≤ e := hi
  have h2 : (idx + 1) * (m * 370 + 520) ≤ e * (m * 370 + 520) :=
    Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at h2
  rw [hbm]; omega

private theorem f2x_loop_succ (idx m s0Len sLen a b : ℕ)
    (hs : sLen ≤ s0Len + (440 + idx * (m * 370 + 520) + (m * 370 + a)) + b)
    (hab : a + b ≤ 520) :
    sLen ≤ s0Len + (440 + (idx + 1) * (m * 370 + 520)) := by
  rw [Nat.succ_mul]; omega

private theorem f2x_loop_mem_inc (idx e m s0Len sLen memBud a b : ℕ)
    (hi : idx < e) (hs : sLen ≤ s0Len + (440 + idx * (m * 370 + 520) + (m * 370 + a)))
    (hab : a + b ≤ 520) (hbm : memBud = 440 + e * (m * 370 + 520) + 60) :
    sLen + b ≤ s0Len + memBud := by
  have h1 : idx + 1 ≤ e := hi
  have h2 : (idx + 1) * (m * 370 + 520) ≤ e * (m * 370 + 520) :=
    Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at h2
  rw [hbm]; omega

private theorem f2x_end_le (idx e m s0Len sLen memBud k : ℕ)
    (hie : idx ≤ e) (hs : sLen ≤ s0Len + (440 + idx * (m * 370 + 520)))
    (hbm : memBud = 440 + e * (m * 370 + 520) + 60) (hk : k ≤ 60) :
    sLen + k ≤ s0Len + memBud := by
  have h1 : idx * (m * 370 + 520) ≤ e * (m * 370 + 520) := Nat.mul_le_mul_right _ hie
  rw [hbm]; omega

private theorem f2x_end_le_18 (e m s0Len sLen d memBud k : ℕ)
    (hs : sLen ≤ s0Len + (440 + e * (m * 370 + 520) + 18))
    (hm : s0Len + memBud ≤ d) (hbm : memBud = 440 + e * (m * 370 + 520) + 60)
    (hk : 18 + k ≤ 60) :
    sLen + k ≤ d := by
  rw [hbm] at hm; omega

private theorem f2x_ret_le (e m s0Len sLen memBud c : ℕ)
    (hs : sLen ≤ s0Len + (440 + e * (m * 370 + 520) + 18) + c + 4)
    (hc : c = 8) (hbm : memBud = 440 + e * (m * 370 + 520) + 60) :
    sLen ≤ s0Len + memBud := by
  subst hc; rw [hbm]; omega

private theorem f2x_time_le (m e : ℕ) :
    274 + (6 + ((e + 1) * (m * 198 + 333) + 6)) ≤ 286 + (e + 1) * (m * 198 + 333) := by omega

/-- Repeated squaring `(X ^ (2 ^ e)) mod p` over `F_2[X]`.
Locals (`K = 5`): `0: p`, `1: m`, `2: e`, `3: rem`, `4: idx`. -/
def f2XTwoPowModCode (modOff gfMulOff : ℕ) : List MiniInstr :=
  let cond : MiniExpr 5 := .bin .lt (.var 4) (.var 2)
  let body : List MiniInstr :=
    seqMini
      (seqMini (compileArgs 0 [(.var 0 : MiniExpr 5), .var 1, .var 3, .var 3])
        (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 3)))
      (seqMini ((MiniExpr.bin .add (.var 4) (.const 1) : MiniExpr 5).compile 0) (setLocalProg 0 4))
  seqMini (allocFrameProg 3 5)
    (seqMini
      (seqMini (compileArgs 0 [(.const 2 : MiniExpr 5), .var 0, .var 1])
        (seqMini [⟨.call, modOff⟩] (setLocalProg 0 3)))
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 4))
        (seqMini (whileMini (cond.compile 0) body)
          (seqMini ((MiniExpr.var 3 : MiniExpr 5).compile 0) freeFrameProg))))

theorem f2XTwoPowMod_execOk {lib : List MiniInstr} {cOffs : CoreOffsets} {gfMulOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hCore : CoreSpecs lib cOffs cfg dataBits witBits)
    (hGfMul : MiniSubSpec (gfMulCode cOffs.offF2PolyMul cOffs.offF2PolyMod) lib gfMulOff
      cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (f2XTwoPowModCode cOffs.offF2PolyMod gfMulOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ p m e, args = [p, m, e] ∧ 1 ≤ m ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1) ∧
            2 * m + 1 < cfg.W ∧ e < 2 ^ cfg.W) ∧
          s.mem.length +
            (5 + 4 + 14 * 3 + (440 + args.getD 2 0 * (args.getD 1 0 * 370 + 520) + 60)) + 4 ≤
            cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length +
            (5 + 4 + 14 * 3 + (440 + args.getD 2 0 * (args.getD 1 0 * 370 + 520) + 60)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ p m e, args = [p, m, e] ∧ res = [f2XTwoPowMod p m e]))
        (fun _ => 2 + 6 * 3 + (286 + (args.getD 2 0 + 1) * (args.getD 1 0 * 198 + 333))) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ p m e, args = [p, m, e] ∧ 1 ≤ m ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1) ∧
      2 * m + 1 < cfg.W ∧ e < 2 ^ cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ p m e, args = [p, m, e] ∧ res = [f2XTwoPowMod p m e]
  let memFn : List ℕ → ℕ := fun args => 440 + args.getD 2 0 * (args.getD 1 0 * 370 + 520) + 60
  let timeFn : List ℕ → ℕ := fun args =>
    286 + (args.getD 2 0 + 1) * (args.getD 1 0 * 198 + 333)
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 3) (K := 5)
    memFn timeFn (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, _, _, h, _⟩ => by rw [h]; rfl)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  rcases hpre with ⟨p, m, e, hargs, hm1, hpLo, hpHi, hm2W, heW⟩
  subst hargs
  have hmW : m < cfg.W := by omega
  have hm1W : m + 1 < cfg.W := by omega
  have hcaW : max 2 m < cfg.W := by have := cfg.hW5; omega
  let stepMem := m * 370 + 520
  let memBud := 440 + e * stepMem + 60
  have hmemBudEq : memFn [p, m, e] = memBud := rfl
  let envFn : ℕ → ℕ → Fin 5 → ℕ := fun rem idx j =>
    match j.1 with | 0 => p | 1 => m | 2 => e | 3 => rem | _ => idx
  have henv0 : (fun j : Fin 5 => ([p, m, e] : List ℕ).getD j.1 0) = envFn 0 0 := by
    funext j; fin_cases j <;> rfl
  let rem0 := f2PolyMod 2 p m
  have hrem0Eq : rem0 = f2XTwoPowMod p m 0 := rfl
  have hCallMod : MiniStateOk lib
      (seqMini (compileArgs 0 [(.const 2 : MiniExpr 5), .var 0, .var 1])
        (seqMini [⟨.call, cOffs.offF2PolyMod⟩] (setLocalProg 0 3)))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0 0) vs cs 0 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn rem0 0) vs cs 421 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) 274 :=
    miniStateOk_callSet hCore.specF2PolyMod
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, h⟩ => by rw [h]; rfl)
      (i := (3 : Fin 5)) (argEs := [(.const 2 : MiniExpr 5), .var 0, .var 1])
      (envOf := readEnv fp 5) (maxExtra := 51 + (2 * 130 + 80)) (maxTime := 20 + (28 + 3 * 70))
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hargsEv : evalArgs cfg witBits s.mem (envFn 0 0)
            [(.const 2 : MiniExpr 5), .var 0, .var 1] = [2, p, m] := rfl
        have h2W : 2 < 2 ^ cfg.W :=
          lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
        have h3W : 2 + 1 < 2 ^ cfg.W :=
          lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
        have has : argsSafe cfg witBits s.mem (envFn 0 0)
            [(.const 2 : MiniExpr 5), .var 0, .var 1] := ⟨h2W, trivial, trivial, trivial⟩
        have hclog2 : Nat.clog 2 3 = 2 := by decide
        have hmcA : argsMemCost [(.const 2 : MiniExpr 5), .var 0, .var 1] = 18 := rfl
        refine ⟨hf1, has, ?_, ?_, ?_, ?_⟩
        · rw [hargsEv]; exact ⟨2, p, m, 2, rfl, hpLo, hpHi, by decide, h3W, by omega, hm1W⟩
        · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hclog2]
        · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hclog2]
        · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hmcA, hclog2]
          have hinit : s.mem.length + (18 + (51 + (2 * 130 + 80)) + 20) ≤
              s0.mem.length + memBud :=
            f2x_init_le e m s0.mem.length s.mem.length 0
              (18 + (51 + (2 * 130 + 80)) + 20) hf1.2.2 (by decide)
          exact le_trans hinit hm)
      (fun s s' rv ⟨hf1, hm⟩ hf' _ hp' => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hf' hp'
        rcases hp' with ⟨a', p', m', hargsEq, hresEq⟩
        have hargsEq' : [2, p, m] = [a', p', m'] := hargsEq
        obtain ⟨haEq, hpEq, hmEq⟩ := list3_eq_inj hargsEq'
        subst haEq; subst hpEq; subst hmEq
        have hrv : rv = rem0 := by
          have hhd := congrArg List.head? hresEq
          change some rv = some rem0 at hhd; simpa using hhd
        subst hrv
        have hupd : Function.update (envFn 0 0) (3 : Fin 5) rem0 = envFn rem0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hf'
        have hmcA : argsMemCost [(.const 2 : MiniExpr 5), .var 0, .var 1] = 18 := rfl
        exact ⟨⟨hf'.1, hf'.2.1, by
          have h1 := hf'.2.2; rw [hmcA] at h1
          exact le_trans h1 (Nat.add_le_add_left (by decide) _)⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have : argsTimeCost [(.const 2 : MiniExpr 5), .var 0, .var 1] = 9 := rfl; omega)
  have hInitIdx : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 4))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn rem0 0) vs cs 421 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn rem0 0) vs cs 433 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) 6 :=
    miniStateOk_setVar (i := (4 : Fin 5)) (e := (.const 0 : MiniExpr 5)) (envOf := readEnv fp 5)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 0 : MiniExpr 5).memCost = 2 := rfl
        exact ⟨hf1, Nat.two_pow_pos _, by
          rw [hmc]
          exact le_trans (f2x_init_le e m s0.mem.length s.mem.length 421 (2 + 14)
            hf1.2.2 (by decide)) hm⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : (MiniExpr.const 0 : MiniExpr 5).eval cfg witBits s.mem (envFn rem0 0) = 0 := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn rem0 0) (4 : Fin 5) 0 = envFn rem0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : (MiniExpr.const 0 : MiniExpr 5).memCost = 2 := rfl
        exact ⟨⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; exact h1⟩, hm⟩)
  let cond : MiniExpr 5 := .bin .lt (.var 4) (.var 2)
  let body : List MiniInstr :=
    seqMini
      (seqMini (compileArgs 0 [(.var 0 : MiniExpr 5), .var 1, .var 3, .var 3])
        (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 3)))
      (seqMini ((MiniExpr.bin .add (.var 4) (.const 1) : MiniExpr 5).compile 0) (setLocalProg 0 4))
  let Inv : MiniState → Prop := fun s =>
    ∃ idx, idx ≤ e ∧
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn (f2XTwoPowMod p m idx) idx) vs cs
        (440 + idx * stepMem) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let BodyPreAt : ℕ → MiniState → Prop := fun idx s =>
    idx < e ∧
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn (f2XTwoPowMod p m idx) idx) vs cs
        (440 + idx * stepMem + 18) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let BodyPre : MiniState → Prop := fun s => ∃ idx, BodyPreAt idx s
  let LoopPost : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn (f2XTwoPowMod p m e) e) vs cs
      (440 + e * stepMem + 18) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let Var : MiniState → ℕ := fun s => e - readEnv fp 5 s (4 : Fin 5)
  have hBody : MiniExecBlockOk lib body cfg dataBits witBits
      BodyPre (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => m * 198 + 322) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨idx, hltE, hf0, hm0⟩ hc0
    have hvar0 : Var ms' = e - idx := by
      dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf0.1]; rfl
    let remV := f2XTwoPowMod p m idx
    have hremV_lt : remV < 2 ^ m := f2XTwoPowMod_lt hpLo hpHi
    have hMul : MiniStateOk lib
        (seqMini (compileArgs 0 [(.var 0 : MiniExpr 5), .var 1, .var 3, .var 3])
          (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 3)))
        cfg dataBits witBits
        (BodyPreAt idx)
        (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0
          (envFn (f2XTwoPowMod p m (idx + 1)) idx) vs cs
          (440 + idx * stepMem + (m * 370 + 487)) s ∧
          s0.mem.length + memBud ≤ cfg.maxMem)
        (m * 198 + 311) :=
      miniStateOk_callSet hGfMul
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, h⟩ => by rw [h]; rfl)
        (i := (3 : Fin 5)) (argEs := [(.var 0 : MiniExpr 5), .var 1, .var 3, .var 3])
        (envOf := readEnv fp 5)
        (maxExtra := 65 + (m * 370 + 360)) (maxTime := 26 + (m * 198 + 262))
        (fun s ⟨hi, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hargsEv : evalArgs cfg witBits s.mem (envFn remV idx)
              [(.var 0 : MiniExpr 5), .var 1, .var 3, .var 3] = [p, m, remV, remV] := rfl
          have has : argsSafe cfg witBits s.mem (envFn remV idx)
              [(.var 0 : MiniExpr 5), .var 1, .var 3, .var 3] :=
            ⟨trivial, trivial, trivial, trivial, trivial⟩
          have hmcA : argsMemCost [(.var 0 : MiniExpr 5), .var 1, .var 3, .var 3] = 32 := rfl
          refine ⟨hf1, has, ?_, ?_, ?_, ?_⟩
          · rw [hargsEv]; exact ⟨p, m, remV, remV, rfl, hpLo, hpHi, hremV_lt, hremV_lt, hm2W⟩
          · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
          · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
          · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]
            rw [hmcA]
            have hmem1 := f2x_loop_mem idx e m s0.mem.length s.mem.length memBud 18
              (32 + 65 + 360 + 20) hi hf1.2.2 (by decide) rfl
            have hadd : (s.mem.length + 32 + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 20) =
                s.mem.length + (m * 370 + (32 + 65 + 360 + 20)) := by omega
            rw [hadd]
            exact le_trans hmem1 hm)
        (fun s s' rv ⟨hi, hf1, hm⟩ hf' _ hp' => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hf' hp'
          rcases hp' with ⟨ir', m', a', b', hargsEq, hresEq⟩
          have hargsEq' : [p, m, remV, remV] = [ir', m', a', b'] := hargsEq
          obtain ⟨hirEq, hmEq, haEq, hbEq⟩ := list4_eq_inj hargsEq'
          subst hirEq; subst hmEq; subst haEq; subst hbEq
          have hrv : rv = f2XTwoPowMod p m (idx + 1) := by
            have hhd := congrArg List.head? hresEq
            change some rv = some (f2XTwoPowMod p m (idx + 1)) at hhd; simpa using hhd
          subst hrv
          have hupd : Function.update (envFn remV idx) (3 : Fin 5) (f2XTwoPowMod p m (idx + 1)) =
              envFn (f2XTwoPowMod p m (idx + 1)) idx := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hf'
          have hmcA : argsMemCost [(.var 0 : MiniExpr 5), .var 1, .var 3, .var 3] = 32 := rfl
          have hs' := hf'.2.2; rw [hmcA] at hs'
          have heqLen : 440 + idx * stepMem + 18 + 32 + (65 + (m * 370 + 360)) + 12 =
              440 + idx * stepMem + (m * 370 + 487) := by omega
          rw [heqLen] at hs'
          exact ⟨⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have : argsTimeCost [(.var 0 : MiniExpr 5), .var 1, .var 3, .var 3] = 16 := rfl
              omega)
    have hInc : MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 4) (.const 1) : MiniExpr 5).compile 0)
          (setLocalProg 0 4))
        cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0
          (envFn (f2XTwoPowMod p m (idx + 1)) idx) vs cs
          (440 + idx * stepMem + (m * 370 + 487)) s ∧
          s0.mem.length + memBud ≤ cfg.maxMem)
        (fun s' => Inv s' ∧ Var s' < e - idx) 11 :=
      miniStateOk_setVar (i := (4 : Fin 5))
        (e := (.bin .add (.var 4) (.const 1) : MiniExpr 5)) (envOf := readEnv fp 5)
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hsafe : (MiniExpr.bin .add (.var 4) (.const 1) : MiniExpr 5).safe cfg witBits
              s.mem (envFn (f2XTwoPowMod p m (idx + 1)) idx) := by
            dsimp only [MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
            exact ⟨isMiniBinOp_add, trivial, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
              (Nat.pow_le_pow_right (by decide) cfg.hW5), by
                change idx + 1 < 2 ^ cfg.W; exact lt_of_le_of_lt hltE heW⟩
          have hmc : (MiniExpr.bin .add (.var 4) (.const 1) : MiniExpr 5).memCost = 12 := rfl
          have hleMem := f2x_loop_mem_inc idx e m s0.mem.length s.mem.length memBud 487 26
            hltE hf1.2.2 (by decide) rfl
          have hm1 : s.mem.length + 12 + 14 ≤ cfg.maxMem := by
            rw [Nat.add_assoc]
            exact le_trans hleMem hm
          exact ⟨hf1, hsafe, by rw [hmc]; exact hm1⟩)
        (fun s s' ⟨hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.bin .add (.var 4) (.const 1) : MiniExpr 5).eval cfg witBits s.mem
              (envFn (f2XTwoPowMod p m (idx + 1)) idx) = idx + 1 := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn (f2XTwoPowMod p m (idx + 1)) idx) (4 : Fin 5)
              (idx + 1) = envFn (f2XTwoPowMod p m (idx + 1)) (idx + 1) := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : (MiniExpr.bin .add (.var 4) (.const 1) : MiniExpr 5).memCost = 12 := rfl
          have hml' : s'.mem.length ≤ s0.mem.length + (440 + (idx + 1) * stepMem) :=
            f2x_loop_succ idx m s0.mem.length s'.mem.length 487 (12 + 10)
              (by have h1 := hfi.2.2; rw [hmc] at h1; exact h1) (by decide)
          have hinv' : Inv s' := ⟨idx + 1, hltE, ⟨hfi.1, hfi.2.1, hml'⟩, hm⟩
          have hvar' : Var s' = e - (idx + 1) := by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
          exact ⟨hinv', by rw [hvar']; omega⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    have hSeqB : MiniStateOk lib body cfg dataBits witBits (BodyPreAt idx)
        (fun s' => Inv s' ∧ Var s' < e - idx) (m * 198 + 322) :=
      miniStateOk_seq hMul hInc
    exact miniStateOk_mono (P' := BodyPreAt idx)
      (Q' := fun s' => Inv s' ∧ Var s' < Var ms') (c' := m * 198 + 322)
      (fun _ h => h) (fun _ ⟨hi, hv⟩ => ⟨hi, by rw [hvar0]; exact hv⟩) le_rfl
      hSeqB he' hc' hrel' hlen' hpc' ⟨hltE, hf0, hm0⟩ hc0
  have hWhile : MiniExecBlockOk lib (whileMini (cond.compile 0) body) cfg dataBits witBits
      Inv (fun _ s' => LoopPost s')
      (fun s => (Var s + 1) * (cond.timeCost + (m * 198 + 322) + 2)) :=
    miniStateOk_whileExpr Inv BodyPre LoopPost Var (readEnv fp 5) cond (m * 198 + 322) vs cs
      (fun s ⟨idx, hie, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : cond.safe cfg witBits s.mem (envFn (f2XTwoPowMod p m idx) idx) := by
          dsimp only [cond, MiniExpr.safe, MiniBinSafe]
          exact ⟨isMiniBinOp_lt, trivial, trivial, trivial⟩
        have hmc : cond.memCost = 18 := rfl
        have hleMax : s.mem.length + cond.memCost + 12 ≤ cfg.maxMem := by
          rw [hmc, Nat.add_assoc]
          exact le_trans
            (f2x_end_le idx e m s0.mem.length s.mem.length memBud 30 hie hf1.2.2 rfl (by decide))
            hm
        exact ⟨hf1.1, hsafe, hleMax⟩)
      hBody
      (fun s s1 ⟨idx, hie, hf1, hm⟩ hfr hml hf1' hcz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz
        have hev : cond.eval cfg witBits s.mem (envFn (f2XTwoPowMod p m idx) idx) =
            if idx < e then 1 else 0 := rfl
        rw [hev] at hcz
        have heqIdx : idx = e := by
          by_contra hne
          have hlt : idx < e := lt_of_le_of_ne hie hne
          rw [if_pos hlt] at hcz; cases hcz
        subst heqIdx
        have hmc : cond.memCost = 18 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + (440 + idx * stepMem + 18) := by
          calc s1.mem.length ≤ s.mem.length + 18 := by rw [← hmc]; exact hml
            _ ≤ s0.mem.length + (440 + idx * stepMem) + 18 := Nat.add_le_add_right hf1.2.2 18
            _ = s0.mem.length + (440 + idx * stepMem + 18) := by omega
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        exact ⟨⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩)
      (fun s s1 ⟨idx, hie, hf1, hm⟩ hfr hml hf1' hcnz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
        have hev : cond.eval cfg witBits s.mem (envFn (f2XTwoPowMod p m idx) idx) =
            if idx < e then 1 else 0 := rfl
        rw [hev] at hcnz
        have hlt : idx < e := by
          by_cases h : idx < e
          · exact h
          · rw [if_neg h] at hcnz; contradiction
        have hmc : cond.memCost = 18 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + (440 + idx * stepMem + 18) := by
          calc s1.mem.length ≤ s.mem.length + 18 := by rw [← hmc]; exact hml
            _ ≤ s0.mem.length + (440 + idx * stepMem) + 18 := Nat.add_le_add_right hf1.2.2 18
            _ = s0.mem.length + (440 + idx * stepMem + 18) := by omega
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        have hvar1 : Var s1 = e - idx := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1']; rfl
        have hvars : Var s = e - idx := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        exact ⟨⟨idx, hlt, ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩,
          by rw [hvar1, hvars]⟩)
      (fun _ s' _ ⟨idx, hie, hf1, hm⟩ => ⟨hf1.1.1.hLen,
        le_trans (f2x_end_le idx e m s0.mem.length s'.mem.length memBud 4 hie hf1.2.2 rfl
          (by decide)) hm⟩)
      (fun s p ⟨idx, hlt, hf1, hm⟩ => ⟨idx, hlt, frameInv_with_pc p hf1, hm⟩)
      (fun _ _ => rfl)
      (fun s p ⟨idx, hie, hf1, hm⟩ => ⟨idx, hie, frameInv_with_pc p hf1, hm⟩)
      (fun s p ⟨hf1, hm⟩ => ⟨frameInv_with_pc p hf1, hm⟩)
      (fun s ⟨idx, hlt, hf1, _⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; exact Nat.sub_pos_of_lt hlt)
  have hWhileState : MiniStateOk lib (whileMini (cond.compile 0) body) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn rem0 0) vs cs 433 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      LoopPost ((e + 1) * (m * 198 + 333)) :=
    miniExecBlockOk_mono
      (fun _ ⟨hf1, hm⟩ => ⟨0, Nat.zero_le e, ⟨hf1.1, hf1.2.1,
        le_trans hf1.2.2 (Nat.add_le_add_left (by
          rw [Nat.zero_mul, Nat.add_zero]; decide) _)⟩, hm⟩)
      (fun _ _ _ h => h)
      (fun s ⟨hf1, _⟩ => by
        have hvar : Var s = e := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; exact Nat.sub_zero e
        have htc : cond.timeCost = 9 := rfl
        rw [hvar, htc]; exact Nat.mul_le_mul_left (e + 1) (by omega))
      hWhile
  let OutPost : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 5) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [p, m, e] s'.mem res
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 3 : MiniExpr 5).compile 0) freeFrameProg)
      cfg dataBits witBits LoopPost OutPost 6 :=
    miniStateOk_mono (fun _ h => h)
      (fun s' ⟨res, hok, hfr, hml, hp⟩ => ⟨res, hok, hfr,
        f2x_ret_le e m s0.mem.length s'.mem.length memBud _ hml rfl rfl, hp⟩) le_rfl
      (miniStateOk_returnExpr (e := (.var 3 : MiniExpr 5)) (envOf := readEnv fp 5)
        (Δ := 440 + e * stepMem + 18) (args := [p, m, e]) (PostMem := PostMem) hMutB
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmV : (MiniExpr.var 3 : MiniExpr 5).memCost = 8 := rfl
          have hleMax : s.mem.length + (MiniExpr.var 3 : MiniExpr 5).memCost + 12 ≤ cfg.maxMem := by
            rw [hmV, Nat.add_assoc s.mem.length]
            exact f2x_end_le_18 e m s0.mem.length s.mem.length cfg.maxMem memBud 20
              hf1.2.2 hm rfl (by decide)
          exact ⟨hf1, trivial, hleMax⟩)
        (fun s s' ⟨hf1, hm⟩ hfr hml => by
          rw [miniFrameOk_readEnv_eq hf1.1]; exact ⟨p, m, e, rfl, rfl⟩))
  have hSeq : MiniStateOk lib
      (seqMini
        (seqMini (compileArgs 0 [(.const 2 : MiniExpr 5), .var 0, .var 1])
          (seqMini [⟨.call, cOffs.offF2PolyMod⟩] (setLocalProg 0 3)))
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 4))
          (seqMini (whileMini (cond.compile 0) body)
            (seqMini ((MiniExpr.var 3 : MiniExpr 5).compile 0) freeFrameProg))))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0 0) vs cs 0 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      OutPost (274 + (6 + ((e + 1) * (m * 198 + 333) + 6))) :=
    miniStateOk_seq hCallMod (miniStateOk_seq hInitIdx (miniStateOk_seq hWhileState hRet))
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0
      (fun j : Fin 5 => ([p, m, e] : List ℕ).getD j.1 0) vs cs 0 s ∧
    PreMem s.mem [p, m, e] ∧ s.mem.length + memBud ≤ cfg.maxMem
  let QExit : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 5) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [p, m, e] s'.mem res
  have hmm' : ms.mem.length + memBud ≤ cfg.maxMem := hmm
  have htmEq : timeFn [p, m, e] = 286 + (e + 1) * (m * 198 + 333) := rfl
  have hmono : MiniStateOk lib
      (seqMini
        (seqMini (compileArgs 0 [(.const 2 : MiniExpr 5), .var 0, .var 1])
          (seqMini [⟨.call, cOffs.offF2PolyMod⟩] (setLocalProg 0 3)))
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 4))
          (seqMini (whileMini (cond.compile 0) body)
            (seqMini ((MiniExpr.var 3 : MiniExpr 5).compile 0) freeFrameProg))))
      cfg dataBits witBits PEntry QExit (286 + (e + 1) * (m * 198 + 333)) :=
    hSeq |> miniStateOk_mono (P' := PEntry) (Q' := QExit)
      (c' := 286 + (e + 1) * (m * 198 + 333))
      (fun s ⟨hf, _, hm⟩ =>
        have hlen0 : s.mem.length = s0.mem.length :=
          le_antisymm (Nat.add_zero s0.mem.length ▸ hf.2.2) hf.2.1.1
        ⟨by rw [henv0] at hf; exact hf, by rw [← hlen0]; exact hm⟩)
      (fun s' h => h) (f2x_time_le m e)
  rw [← htmEq] at hmono
  exact hmono hext hc hrel hlen hpc ⟨hfi, ⟨p, m, e, rfl, hm1, hpLo, hpHi, hm2W, heW⟩, hmm'⟩
    hcont

/-! ### 11. `isIrredF2 (p, m)` -/

def isIrredStepMem (m : ℕ) : ℕ :=
  m * (m * 370 + 520) + (2 * m + 4) * ((m + 1) * 130 + 360) + 920

def isIrredMem (m : ℕ) : ℕ :=
  (m / 2 + 1) * isIrredStepMem m + 200

def isIrredStepTime (m : ℕ) : ℕ :=
  490 + (m + 1) * (m * 198 + 333) + (2 * m + 5) * (165 + (m + 2) * 70)

def isIrredTime (m : ℕ) : ℕ :=
  100 + (m / 2 + 2) * isIrredStepTime m

private theorem isIrred_base_le (m s0Len sLen memBud k : ℕ)
    (hs : sLen ≤ s0Len + m * (m * 370 + 520) + 740)
    (hbm : memBud = isIrredMem m) (hk : 740 + k ≤ 920) :
    sLen + k ≤ s0Len + memBud := by
  have h1 : 1 ≤ m / 2 + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have h2 : isIrredStepMem m ≤ (m / 2 + 1) * isIrredStepMem m := by
    calc isIrredStepMem m = 1 * isIrredStepMem m := (Nat.one_mul _).symm
      _ ≤ (m / 2 + 1) * isIrredStepMem m := Nat.mul_le_mul_right _ h1
  have h3 : m * (m * 370 + 520) + 920 ≤ isIrredStepMem m := by
    dsimp only [isIrredStepMem]; omega
  rw [hbm]; dsimp only [isIrredMem]; omega

private theorem isIrred_step_mem_le (idx m s0Len sLen memBud extra : ℕ)
    (hidx : idx < m / 2)
    (hs : sLen ≤ s0Len + (idx + 1) * isIrredStepMem m + 60)
    (hex : 60 + extra ≤ isIrredStepMem m) (hbm : memBud = isIrredMem m) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : idx + 2 ≤ m / 2 + 1 := by omega
  have h2 : (idx + 1) * isIrredStepMem m + isIrredStepMem m ≤ (m / 2 + 1) * isIrredStepMem m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  rw [hbm]; dsimp only [isIrredMem]; omega

private theorem isIrred_step_succ (idx m s0Len sLen a b : ℕ)
    (hs : sLen ≤ s0Len + (idx + 1) * isIrredStepMem m + a + b)
    (hab : a + b ≤ isIrredStepMem m) :
    sLen ≤ s0Len + (idx + 2) * isIrredStepMem m := by
  rw [Nat.succ_mul (idx + 1)]; omega

private theorem isIrred_add0 (a b m : ℕ) (h : a ≤ b + 0) :
    a ≤ b + (0 * isIrredStepMem m + 0) := by
  rw [Nat.zero_mul, Nat.add_zero]; exact h

private theorem isIrred_base_step (sLen s0Len m k : ℕ)
    (h : sLen ≤ s0Len + (m * (m * 370 + 520) + k)) (hk : k ≤ 740) :
    sLen ≤ s0Len + m * (m * 370 + 520) + 740 := by
  omega

private theorem isIrred_callM_mem (sLen s0Len m memBud : ℕ)
    (h2 : sLen ≤ s0Len + 86) (hbm : memBud = isIrredMem m) :
    sLen + 24 + (51 + (440 + m * (m * 370 + 520) + 60)) + 20 ≤ s0Len + memBud := by
  set T := m * (m * 370 + 520)
  have h5 := isIrred_base_le m s0Len (s0Len + T + 681) memBud 0 (by omega) hbm (by decide)
  omega

private theorem isIrred_base_le_step (m : ℕ) :
    m * (m * 370 + 520) + 920 ≤ isIrredStepMem m := by
  dsimp only [isIrredStepMem]; omega

private theorem isIrred_callXD_eq (s0 s b1 b2 : ℕ) (h : b1 ≤ b2) :
    s0 + (s + 58) + 24 + (51 + (440 + b1 + 60)) + 20 ≤ s0 + (s + (b2 + 920)) := by
  omega

private theorem isIrred_callXD_mem (idx m dV s0Len sLen memBud : ℕ)
    (hlt : idx < m / 2) (hd : dV ≤ m)
    (hs : sLen ≤ s0Len + ((idx + 1) * isIrredStepMem m + 58))
    (hbm : memBud = isIrredMem m) :
    sLen + 24 + (51 + (440 + dV * (m * 370 + 520) + 60)) + 20 ≤ s0Len + memBud := by
  have hmul : dV * (m * 370 + 520) ≤ m * (m * 370 + 520) := Nat.mul_le_mul_right _ hd
  have h1 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hs 24)
    (51 + (440 + dV * (m * 370 + 520) + 60))) 20
  have h2 := le_trans h1 (isIrred_callXD_eq s0Len ((idx + 1) * isIrredStepMem m)
    (dV * (m * 370 + 520)) (m * (m * 370 + 520)) hmul)
  have h3 := le_trans h2 (Nat.add_le_add_left
    (Nat.add_le_add_left (isIrred_base_le_step m) ((idx + 1) * isIrredStepMem m)) s0Len)
  have hstep : (idx + 1) * isIrredStepMem m + isIrredStepMem m ≤
      (m / 2 + 1) * isIrredStepMem m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have h4 := le_trans h3 (Nat.add_le_add_left hstep s0Len)
  rw [hbm]; dsimp only [isIrredMem]
  exact le_trans h4 (Nat.add_le_add_left (Nat.le_add_right _ _) s0Len)

private theorem isIrred_end_le (k m s0Len sLen memBud d extra : ℕ)
    (hk : k ≤ m / 2 + 1) (hs : sLen ≤ s0Len + (k * isIrredStepMem m + d))
    (hbm : memBud = isIrredMem m) (hde : d + extra ≤ 200) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : k * isIrredStepMem m ≤ (m / 2 + 1) * isIrredStepMem m :=
    Nat.mul_le_mul_right _ hk
  rw [hbm]; dsimp only [isIrredMem]; omega

private theorem isIrred_gcd_mem (idx m s0Len sLen memBud : ℕ)
    (hidx : idx < m / 2)
    (hs : sLen ≤ s0Len + ((idx + 1) * isIrredStepMem m + (m * (m * 370 + 520) + 645)))
    (hbm : memBud = isIrredMem m) :
    sLen + 36 + (52 + (2 * m + 4) * ((m + 1) * 130 + 360) + 80) + 20 ≤ s0Len + memBud := by
  have h1 : idx + 2 ≤ m / 2 + 1 := by omega
  have h2 : (idx + 1) * isIrredStepMem m + isIrredStepMem m ≤ (m / 2 + 1) * isIrredStepMem m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  have h3 : m * (m * 370 + 520) + (2 * m + 4) * ((m + 1) * 130 + 360) + 880 ≤
      isIrredStepMem m := by
    dsimp only [isIrredStepMem]; omega
  rw [hbm]; dsimp only [isIrredMem]; omega

private theorem isIrred_mid_add (a b c : ℕ) :
    a + (b + (c + 825)) + 12 + 2 + 10 ≤ a + (b + (c + 849)) := by
  omega

private theorem isIrred_gcd_call_add (s e1 e2 : ℕ) (h : e1 ≤ e2) :
    s + 36 + (52 + (e1 + 80)) + 20 ≤ s + 36 + (52 + e2 + 80) + 20 := by
  omega

private theorem isIrred_skip_mem (sLen s1Len s0Len a b : ℕ)
    (h1 : sLen ≤ s1Len + 18) (h2 : s1Len ≤ s0Len + (a + 40)) :
    sLen ≤ s0Len + (a + (b + 849)) := by
  omega

private theorem isIrred_step_tail_le (idx m s0Len sLen memBud a k : ℕ)
    (hidx : idx < m / 2)
    (hs : sLen ≤ s0Len + ((idx + 1) * isIrredStepMem m +
      (m * (m * 370 + 520) + (2 * m + 4) * ((m + 1) * 130 + 360) + a)))
    (hak : a + k ≤ 920) (hbm : memBud = isIrredMem m) :
    sLen + k ≤ s0Len + memBud := by
  have h1 : idx + 2 ≤ m / 2 + 1 := by omega
  have h2 : (idx + 1) * isIrredStepMem m + isIrredStepMem m ≤ (m / 2 + 1) * isIrredStepMem m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  have h3 : m * (m * 370 + 520) + (2 * m + 4) * ((m + 1) * 130 + 360) + 920 =
      isIrredStepMem m := rfl
  rw [hbm]; dsimp only [isIrredMem]; omega

private theorem isIrred_step_tail_succ (idx m s0Len sLen a b : ℕ)
    (hs : sLen ≤ s0Len + ((idx + 1) * isIrredStepMem m +
      (m * (m * 370 + 520) + (2 * m + 4) * ((m + 1) * 130 + 360) + a)) + b)
    (hab : a + b ≤ 920) :
    sLen ≤ s0Len + (idx + 2) * isIrredStepMem m := by
  have h3 : m * (m * 370 + 520) + (2 * m + 4) * ((m + 1) * 130 + 360) + 920 =
      isIrredStepMem m := rfl
  rw [Nat.succ_mul (idx + 1)]; omega

private theorem isIrred_loop_time_le (m : ℕ) :
    10 + (isIrredStepTime m - 15) ≤ isIrredStepTime m := by
  dsimp only [isIrredStepTime]; omega

private theorem isIrred_total_time_le (m : ℕ) :
    41 + (6 + (325 + (m + 1) * (m * 198 + 333) + (11 + (11 + (6 +
      (m / 2 + 1) * (10 + (isIrredStepTime m - 15) + 2))))) + 6) ≤ isIrredTime m := by
  have h1 : isIrredStepTime m ≥ 490 + (m + 1) * (m * 198 + 333) := by
    dsimp only [isIrredStepTime]; omega
  have h2 : (m / 2 + 1) * (10 + (isIrredStepTime m - 15) + 2) ≤
      (m / 2 + 1) * isIrredStepTime m := by
    apply Nat.mul_le_mul_left; dsimp only [isIrredStepTime]; omega
  dsimp only [isIrredTime]
  rw [Nat.succ_mul (m / 2 + 1)]
  omega

/-- Rabin irreducibility test over `F_2` for monic degree-`m` polynomial `p`.
Locals (`K = 7`): `0: p`, `1: m`, `2: lim`, `3: idx`, `4: ok`, `5: tmp`, `6: d`. -/
def isIrredF2Code (xTwoPowOff gcdOff : ℕ) : List MiniInstr :=
  let okExpr : MiniExpr 7 :=
    .bin .band (.bin .lt (.const 0) (.var 1))
      (.bin .band
        (.bin .eq (.bin .lt (.var 0) (.bin .shl (.const 1) (.var 1))) (.const 0))
        (.bin .lt (.var 0) (.bin .shl (.const 1) (.bin .add (.var 1) (.const 1)))))
  let gcdArgs : List (MiniExpr 7) :=
    [.bin .bxor (.var 5) (.const 2), .var 0,
     .bin .add (.bin .mul (.const 2) (.var 1)) (.const 4)]
  let checkDivBody : List MiniInstr :=
    seqMini
      (seqMini (compileArgs 0 [(.var 0 : MiniExpr 7), .var 1, .var 6])
        (seqMini [⟨.call, xTwoPowOff⟩] (setLocalProg 0 5)))
      (seqMini
        (seqMini (compileArgs 0 gcdArgs)
          (seqMini [⟨.call, gcdOff⟩] (setLocalProg 0 5)))
        (seqMini ((MiniExpr.bin .eq (.var 5) (.const 1) : MiniExpr 7).compile 0)
          (ifJzMini (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 4)) [])))
  let loopBody : List MiniInstr :=
    seqMini
      (seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 7).compile 0)
        (setLocalProg 0 6))
      (seqMini
        (seqMini ((MiniExpr.bin .mod (.var 1) (.var 6) : MiniExpr 7).compile 0)
          (ifJzMini checkDivBody []))
        (seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 7).compile 0)
          (setLocalProg 0 3)))
  let mainBranch : List MiniInstr :=
    seqMini
      (seqMini (compileArgs 0 [(.var 0 : MiniExpr 7), .var 1, .var 1])
        (seqMini [⟨.call, xTwoPowOff⟩] (setLocalProg 0 5)))
      (seqMini
        (seqMini ((MiniExpr.bin .eq (.var 5) (.const 2) : MiniExpr 7).compile 0)
          (setLocalProg 0 4))
        (seqMini
          (seqMini ((MiniExpr.bin .div (.var 1) (.const 2) : MiniExpr 7).compile 0)
            (setLocalProg 0 2))
          (seqMini
            (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 3))
            (whileMini ((MiniExpr.bin .lt (.var 3) (.var 2) : MiniExpr 7).compile 0) loopBody))))
  seqMini (allocFrameProg 2 7)
    (seqMini (seqMini (okExpr.compile 0) (setLocalProg 0 4))
      (seqMini (seqMini ((MiniExpr.var 4 : MiniExpr 7).compile 0) (ifJzMini [] mainBranch))
        (seqMini ((MiniExpr.var 4 : MiniExpr 7).compile 0) freeFrameProg)))

theorem isIrredF2_execOk {lib : List MiniInstr} {cOffs : CoreOffsets} {gfMulOff xTwoPowOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hCore : CoreSpecs lib cOffs cfg dataBits witBits)
    (hXTwoPow : MiniSubSpec (f2XTwoPowModCode cOffs.offF2PolyMod gfMulOff) lib xTwoPowOff
      cfg dataBits witBits
      (fun _ args => ∃ p m e, args = [p, m, e] ∧ 1 ≤ m ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1) ∧
        2 * m + 1 < cfg.W ∧ e < 2 ^ cfg.W)
      (fun _ args _ res => ∃ p m e, args = [p, m, e] ∧ res = [f2XTwoPowMod p m e])
      (fun args => 5 + 4 + 14 * 3 + (440 + args.getD 2 0 * (args.getD 1 0 * 370 + 520) + 60))
      (fun args => 2 + 6 * 3 + (286 + (args.getD 2 0 + 1) * (args.getD 1 0 * 198 + 333)))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (isIrredF2Code xTwoPowOff cOffs.offF2PolyGcd) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ p m, args = [p, m] ∧ 2 * m + 3 < cfg.W ∧ p < 2 ^ cfg.W) ∧
          s.mem.length + (7 + 4 + 14 * 2 + isIrredMem (args.getD 1 0)) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (7 + 4 + 14 * 2 + isIrredMem (args.getD 1 0)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ p m, args = [p, m] ∧ res = [if isIrredF2 p m then 1 else 0]))
        (fun _ => 2 + 6 * 2 + isIrredTime (args.getD 1 0)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ p m, args = [p, m] ∧ 2 * m + 3 < cfg.W ∧ p < 2 ^ cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ p m, args = [p, m] ∧ res = [if isIrredF2 p m then 1 else 0]
  let memFn : List ℕ → ℕ := fun args => isIrredMem (args.getD 1 0)
  let timeFn : List ℕ → ℕ := fun args => isIrredTime (args.getD 1 0)
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 2) (K := 7)
    memFn timeFn (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, _, h, _⟩ => by rw [h]; rfl)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  rcases hpre with ⟨p, m, hargs, hm2W, hpW⟩
  subst hargs
  have hmW : m < cfg.W := by omega
  have hm1W : m + 1 < cfg.W := by omega
  have hmLtPowW : m < 2 ^ cfg.W := lt_of_lt_of_le hmW (Nat.le_of_lt (Nat.lt_two_pow_self))
  have h2m4W : 2 * m + 4 < 2 ^ cfg.W :=
    lt_of_le_of_lt hm2W (Nat.lt_two_pow_self)
  have hpowMW : 2 ^ m < 2 ^ cfg.W := Nat.pow_lt_pow_right (by decide) hmW
  have hpowM1W : 2 ^ (m + 1) < 2 ^ cfg.W := Nat.pow_lt_pow_right (by decide) hm1W
  let memBud := isIrredMem m
  have hmemBudEq : memFn [p, m] = memBud := rfl
  let envFn : ℕ → ℕ → ℕ → ℕ → ℕ → Fin 7 → ℕ := fun lim idx ok tmp d j =>
    match j.1 with | 0 => p | 1 => m | 2 => lim | 3 => idx | 4 => ok | 5 => tmp | _ => d
  have henv0 : (fun j : Fin 7 => ([p, m] : List ℕ).getD j.1 0) = envFn 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  let okExpr : MiniExpr 7 :=
    .bin .band (.bin .lt (.const 0) (.var 1))
      (.bin .band
        (.bin .eq (.bin .lt (.var 0) (.bin .shl (.const 1) (.var 1))) (.const 0))
        (.bin .lt (.var 0) (.bin .shl (.const 1) (.bin .add (.var 1) (.const 1)))))
  let okInit := if 1 ≤ m ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1) then 1 else 0
  have hev0 : envFn 0 0 0 0 0 0 = p := rfl
  have hev1 : envFn 0 0 0 0 0 1 = m := rfl
  have hOkEval : okExpr.eval cfg witBits ms.mem (envFn 0 0 0 0 0) = okInit := by
    have heval : okExpr.eval cfg witBits ms.mem (envFn 0 0 0 0 0) =
        ((if 0 < m then 1 else 0) &&&
          ((if (if p < 1 <<< m then 1 else 0) = 0 then 1 else 0) &&&
            (if p < 1 <<< (m + 1) then 1 else 0))) := rfl
    have ha : (if 0 < m then 1 else 0) = if 1 ≤ m then 1 else 0 := by
      by_cases hm : 1 ≤ m
      · have h0m : 0 < m := hm
        rw [if_pos h0m, if_pos hm]
      · have h0m : ¬ 0 < m := by omega
        rw [if_neg h0m, if_neg hm]
    have hb : (if (if p < 2 ^ m then 1 else 0) = 0 then 1 else 0) = if 2 ^ m ≤ p then 1 else 0 := by
      by_cases hp : 2 ^ m ≤ p
      · rw [if_neg (Nat.not_lt.mpr hp), if_pos rfl, if_pos hp]
      · rw [if_pos (lt_of_not_ge hp), if_neg (by decide), if_neg hp]
    rw [heval, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, ha, hb]
    dsimp only [okInit]
    by_cases h1 : 1 ≤ m
    · by_cases h2 : 2 ^ m ≤ p
      · by_cases h3 : p < 2 ^ (m + 1)
        · rw [if_pos h1, if_pos h2, if_pos h3, if_pos ⟨h1, h2, h3⟩]; rfl
        · have hnot : ¬ (1 ≤ m ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1)) := fun h => h3 h.2.2
          rw [if_pos h1, if_pos h2, if_neg h3, if_neg hnot]; rfl
      · have hnot : ¬ (1 ≤ m ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1)) := fun h => h2 h.2.1
        rw [if_pos h1, if_neg h2, if_neg hnot, Nat.zero_and, Nat.and_zero]
    · have hnot : ¬ (1 ≤ m ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1)) := fun h => h1 h.1
      rw [if_neg h1, if_neg hnot, Nat.zero_and]
  have hSetOk0 : MiniStateOk lib (seqMini (okExpr.compile 0) (setLocalProg 0 4))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0 0 0 0) vs cs 0 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0 okInit 0 0) vs cs 78 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) 41 :=
    miniStateOk_setVar (i := (4 : Fin 7)) (e := okExpr) (envOf := readEnv fp 7)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have h1W : 1 < 2 ^ cfg.W :=
          lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
        have hm1B : m + 1 < 2 ^ cfg.W := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self)
        have hsh1 : 1 <<< (envFn 0 0 0 0 0 1) < 2 ^ cfg.W := by
          rw [hev1, Nat.shiftLeft_eq, Nat.one_mul]; exact hpowMW
        have hsh2 : 1 <<< (miniBinEval .add (envFn 0 0 0 0 0 1) 1) < 2 ^ cfg.W := by
          rw [hev1]; dsimp only [miniBinEval]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hpowM1W
        have hm1B' : envFn 0 0 0 0 0 1 + 1 < 2 ^ cfg.W := by rw [hev1]; exact hm1B
        have hsafe : okExpr.safe cfg witBits s.mem (envFn 0 0 0 0 0) := by
          dsimp only [okExpr, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
          refine ⟨isMiniBinOp_band, ⟨isMiniBinOp_lt, Nat.two_pow_pos _, trivial, trivial⟩,
            ⟨isMiniBinOp_band, ⟨isMiniBinOp_eq, ⟨isMiniBinOp_lt, trivial,
              ⟨isMiniBinOp_shl, h1W, trivial, Or.inr hsh1⟩,
              trivial⟩, Nat.two_pow_pos _, trivial⟩,
            ⟨isMiniBinOp_lt, trivial,
              ⟨isMiniBinOp_shl, h1W, ⟨isMiniBinOp_add, trivial, h1W, hm1B'⟩,
                Or.inr hsh2⟩, trivial⟩, trivial⟩, trivial⟩
        have hmc : okExpr.memCost = 68 := rfl
        have hle0 := isIrred_add0 s.mem.length s0.mem.length m hf1.2.2
        have hleMax : s.mem.length + okExpr.memCost + 14 ≤ cfg.maxMem := by
          rw [hmc, Nat.add_assoc]
          exact le_trans (isIrred_end_le 0 m s0.mem.length s.mem.length memBud 0 (68 + 14)
            (Nat.zero_le _) hle0 rfl (by decide)) hm
        exact ⟨hf1, hsafe, hleMax⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : okExpr.eval cfg witBits s.mem (envFn 0 0 0 0 0) = okInit := by
          have : okExpr.eval cfg witBits s.mem (envFn 0 0 0 0 0) =
              okExpr.eval cfg witBits ms.mem (envFn 0 0 0 0 0) := rfl
          rw [this, hOkEval]
        rw [hev] at hfi
        have hupd : Function.update (envFn 0 0 0 0 0) (4 : Fin 7) okInit =
            envFn 0 0 okInit 0 0 := by funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : okExpr.memCost = 68 := rfl
        exact ⟨⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; exact h1⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have htc : okExpr.timeCost = 34 := rfl; rw [htc]; decide)
  let gcdArgs : List (MiniExpr 7) :=
    [.bin .bxor (.var 5) (.const 2), .var 0,
     .bin .add (.bin .mul (.const 2) (.var 1)) (.const 4)]
  let checkDivBody : List MiniInstr :=
    seqMini
      (seqMini (compileArgs 0 [(.var 0 : MiniExpr 7), .var 1, .var 6])
        (seqMini [⟨.call, xTwoPowOff⟩] (setLocalProg 0 5)))
      (seqMini
        (seqMini (compileArgs 0 gcdArgs)
          (seqMini [⟨.call, cOffs.offF2PolyGcd⟩] (setLocalProg 0 5)))
        (seqMini ((MiniExpr.bin .eq (.var 5) (.const 1) : MiniExpr 7).compile 0)
          (ifJzMini (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 4)) [])))
  let loopBody : List MiniInstr :=
    seqMini
      (seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 7).compile 0)
        (setLocalProg 0 6))
      (seqMini
        (seqMini ((MiniExpr.bin .mod (.var 1) (.var 6) : MiniExpr 7).compile 0)
          (ifJzMini checkDivBody []))
        (seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 7).compile 0)
          (setLocalProg 0 3)))
  let mainBranch : List MiniInstr :=
    seqMini
      (seqMini (compileArgs 0 [(.var 0 : MiniExpr 7), .var 1, .var 1])
        (seqMini [⟨.call, xTwoPowOff⟩] (setLocalProg 0 5)))
      (seqMini
        (seqMini ((MiniExpr.bin .eq (.var 5) (.const 2) : MiniExpr 7).compile 0)
          (setLocalProg 0 4))
        (seqMini
          (seqMini ((MiniExpr.bin .div (.var 1) (.const 2) : MiniExpr 7).compile 0)
            (setLocalProg 0 2))
          (seqMini
            (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 3))
            (whileMini ((MiniExpr.bin .lt (.var 3) (.var 2) : MiniExpr 7).compile 0) loopBody))))
  let PostOuter : MiniState → Prop := fun s =>
    ∃ lim idx tmp d,
      FrameInv cfg Mut dataBits witBits fp 7 s0
        (envFn lim idx (if isIrredF2 p m then 1 else 0) tmp d) vs cs
        ((m / 2 + 1) * isIrredStepMem m + 160) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let branchTime := 325 + (m + 1) * (m * 198 + 333) +
    (11 + (11 + (6 + (m / 2 + 1) * (10 + (isIrredStepTime m - 15) + 2))))
  have hMain : MiniStateOk lib mainBranch cfg dataBits witBits
      (fun s => 1 ≤ m ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1) ∧
        FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0 1 0 0) vs cs 86 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      PostOuter branchTime := by
    intro cM heM offM msM bM remM hcM hrelM hlenM hpcM ⟨hm1, hpLo, hpHi, hfStart, hmStart⟩ hcontM
    let xPowM := f2XTwoPowMod p m m
    have hCallM : MiniStateOk lib
        (seqMini (compileArgs 0 [(.var 0 : MiniExpr 7), .var 1, .var 1])
          (seqMini [⟨.call, xTwoPowOff⟩] (setLocalProg 0 5)))
        cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0 1 0 0) vs cs 86 s ∧
          s0.mem.length + memBud ≤ cfg.maxMem)
        (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0 1 xPowM 0) vs cs
          (m * (m * 370 + 520) + 673) s ∧ s0.mem.length + memBud ≤ cfg.maxMem)
        (325 + (m + 1) * (m * 198 + 333)) :=
      miniStateOk_callSet hXTwoPow
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, h⟩ => by rw [h]; rfl)
        (i := (5 : Fin 7)) (argEs := [(.var 0 : MiniExpr 7), .var 1, .var 1])
        (envOf := readEnv fp 7)
        (maxExtra := 51 + (440 + m * (m * 370 + 520) + 60))
        (maxTime := 20 + (286 + (m + 1) * (m * 198 + 333)))
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hargsEv : evalArgs cfg witBits s.mem (envFn 0 0 1 0 0)
              [(.var 0 : MiniExpr 7), .var 1, .var 1] = [p, m, m] := rfl
          have has : argsSafe cfg witBits s.mem (envFn 0 0 1 0 0)
              [(.var 0 : MiniExpr 7), .var 1, .var 1] := ⟨trivial, trivial, trivial, trivial⟩
          have hmcA : argsMemCost [(.var 0 : MiniExpr 7), .var 1, .var 1] = 24 := rfl
          refine ⟨hf1, has, ?_, ?_, ?_, ?_⟩
          · rw [hargsEv]; exact ⟨p, m, m, rfl, hm1, hpLo, hpHi, by omega, hmLtPowW⟩
          · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
          · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
          · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]
            rw [hmcA]
            exact le_trans (isIrred_callM_mem s.mem.length s0.mem.length m memBud hf1.2.2 rfl) hm)
        (fun s s' rv ⟨hf1, hm⟩ hf' _ hp' => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hf' hp'
          rcases hp' with ⟨p', m', e', hargsEq, hresEq⟩
          have hargsEq' : [p, m, m] = [p', m', e'] := hargsEq
          obtain ⟨hpEq, hmEq, heEq⟩ := list3_eq_inj hargsEq'
          subst hpEq; subst hmEq; subst heEq
          have hrv : rv = xPowM := by
            have hhd := congrArg List.head? hresEq
            change some rv = some xPowM at hhd; simpa using hhd
          subst hrv
          have hupd :
              Function.update (envFn 0 0 1 0 0) (5 : Fin 7) xPowM = envFn 0 0 1 xPowM 0 := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hf'
          have hmcA : argsMemCost [(.var 0 : MiniExpr 7), .var 1, .var 1] = 24 := rfl
          have hs' : s'.mem.length ≤ s0.mem.length + (m * (m * 370 + 520) + 673) := by
            have h1 := hf'.2.2; rw [hmcA] at h1; omega
          exact ⟨⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have : argsTimeCost [(.var 0 : MiniExpr 7), .var 1, .var 1] = 12 := rfl; omega)
    let ok0 := if xPowM = 2 then 1 else 0
    have hSetOk1 : MiniStateOk lib
        (seqMini ((MiniExpr.bin .eq (.var 5) (.const 2) : MiniExpr 7).compile 0) (setLocalProg 0 4))
        cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0 1 xPowM 0) vs cs
          (m * (m * 370 + 520) + 673) s ∧ s0.mem.length + memBud ≤ cfg.maxMem)
        (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0 ok0 xPowM 0) vs cs
          (m * (m * 370 + 520) + 695) s ∧ s0.mem.length + memBud ≤ cfg.maxMem) 11 :=
      miniStateOk_setVar (i := (4 : Fin 7)) (e := (.bin .eq (.var 5) (.const 2) : MiniExpr 7))
        (envOf := readEnv fp 7)
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hsafe : (MiniExpr.bin .eq (.var 5) (.const 2) : MiniExpr 7).safe cfg witBits s.mem
              (envFn 0 0 1 xPowM 0) := by
            dsimp only [MiniExpr.safe, MiniBinSafe]
            exact ⟨isMiniBinOp_eq, trivial, lt_of_lt_of_le (by decide)
              (Nat.pow_le_pow_right (by decide) cfg.hW5), trivial⟩
          have hmc : (MiniExpr.bin .eq (.var 5) (.const 2) : MiniExpr 7).memCost = 12 := rfl
          have h1 := isIrred_base_step s.mem.length s0.mem.length m 673 hf1.2.2 (by decide)
          have hleMax := isIrred_base_le m s0.mem.length s.mem.length memBud 26 h1 rfl (by decide)
          exact ⟨hf1, hsafe, by rw [hmc]; exact le_trans hleMax hm⟩)
        (fun s s' ⟨hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.bin .eq (.var 5) (.const 2) : MiniExpr 7).eval cfg witBits s.mem
              (envFn 0 0 1 xPowM 0) = ok0 := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn 0 0 1 xPowM 0) (4 : Fin 7) ok0 =
              envFn 0 0 ok0 xPowM 0 := by funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : (MiniExpr.bin .eq (.var 5) (.const 2) : MiniExpr 7).memCost = 12 := rfl
          exact ⟨⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; omega⟩, hm⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    have hSetLim : MiniStateOk lib
        (seqMini ((MiniExpr.bin .div (.var 1) (.const 2) : MiniExpr 7).compile 0)
          (setLocalProg 0 2))
        cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0 ok0 xPowM 0) vs cs
          (m * (m * 370 + 520) + 695) s ∧ s0.mem.length + memBud ≤ cfg.maxMem)
        (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn (m / 2) 0 ok0 xPowM 0) vs cs
          (m * (m * 370 + 520) + 717) s ∧ s0.mem.length + memBud ≤ cfg.maxMem) 11 :=
      miniStateOk_setVar (i := (2 : Fin 7)) (e := (.bin .div (.var 1) (.const 2) : MiniExpr 7))
        (envOf := readEnv fp 7)
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hsafe : (MiniExpr.bin .div (.var 1) (.const 2) : MiniExpr 7).safe cfg witBits s.mem
              (envFn 0 0 ok0 xPowM 0) := by
            dsimp only [MiniExpr.safe, MiniBinSafe]
            exact ⟨isMiniBinOp_div, trivial, lt_of_lt_of_le (by decide)
              (Nat.pow_le_pow_right (by decide) cfg.hW5), trivial⟩
          have hmc : (MiniExpr.bin .div (.var 1) (.const 2) : MiniExpr 7).memCost = 12 := rfl
          have h1 := isIrred_base_step s.mem.length s0.mem.length m 695 hf1.2.2 (by decide)
          have hleMax := isIrred_base_le m s0.mem.length s.mem.length memBud 26 h1 rfl (by decide)
          exact ⟨hf1, hsafe, by rw [hmc]; exact le_trans hleMax hm⟩)
        (fun s s' ⟨hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.bin .div (.var 1) (.const 2) : MiniExpr 7).eval cfg witBits s.mem
              (envFn 0 0 ok0 xPowM 0) = m / 2 := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn 0 0 ok0 xPowM 0) (2 : Fin 7) (m / 2) =
              envFn (m / 2) 0 ok0 xPowM 0 := by funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : (MiniExpr.bin .div (.var 1) (.const 2) : MiniExpr 7).memCost = 12 := rfl
          exact ⟨⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; omega⟩, hm⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    have hSetIdx : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 3))
        cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn (m / 2) 0 ok0 xPowM 0) vs cs
          (m * (m * 370 + 520) + 717) s ∧ s0.mem.length + memBud ≤ cfg.maxMem)
        (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn (m / 2) 0 ok0 xPowM 0) vs cs
          (m * (m * 370 + 520) + 729) s ∧ s0.mem.length + memBud ≤ cfg.maxMem) 6 :=
      miniStateOk_setVar (i := (3 : Fin 7)) (e := (.const 0 : MiniExpr 7)) (envOf := readEnv fp 7)
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
          have h1 := isIrred_base_step s.mem.length s0.mem.length m 717 hf1.2.2 (by decide)
          have hleMax := isIrred_base_le m s0.mem.length s.mem.length memBud 16 h1 rfl (by decide)
          exact ⟨hf1, Nat.two_pow_pos _, by rw [hmc]; exact le_trans hleMax hm⟩)
        (fun s s' ⟨hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.const 0 : MiniExpr 7).eval cfg witBits s.mem
              (envFn (m / 2) 0 ok0 xPowM 0) = 0 := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn (m / 2) 0 ok0 xPowM 0) (3 : Fin 7) 0 =
              envFn (m / 2) 0 ok0 xPowM 0 := by funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
          exact ⟨⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; omega⟩, hm⟩)
    let prefOk : ℕ → Bool := fun idx =>
      xPowM == 2 && (List.range idx).all fun j =>
        let d := j + 1
        if m % d = 0 then decide (f2PolyGcd (f2XTwoPowMod p m d ^^^ 2) p (2 * m + 4) = 1) else true
    let InInv : MiniState → Prop := fun s =>
      ∃ idx tmp d, idx ≤ m / 2 ∧
        FrameInv cfg Mut dataBits witBits fp 7 s0
          (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp d) vs cs
          ((idx + 1) * isIrredStepMem m) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    let InBodyPreAt : ℕ → ℕ → ℕ → MiniState → Prop := fun idx tmp d s =>
      idx < m / 2 ∧
        FrameInv cfg Mut dataBits witBits fp 7 s0
          (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp d) vs cs
          ((idx + 1) * isIrredStepMem m + 18) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    let InBodyPre : MiniState → Prop := fun s => ∃ idx tmp d, InBodyPreAt idx tmp d s
    let InPost : MiniState → Prop := fun s =>
      ∃ tmp d,
        FrameInv cfg Mut dataBits witBits fp 7 s0
          (envFn (m / 2) (m / 2) (if prefOk (m / 2) then 1 else 0) tmp d) vs cs
          ((m / 2 + 1) * isIrredStepMem m + 18) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    let InVar : MiniState → ℕ := fun s => m / 2 - readEnv fp 7 s (3 : Fin 7)
    have hInBody : MiniExecBlockOk lib loopBody cfg dataBits witBits
        InBodyPre (fun sc s' => InInv s' ∧ InVar s' < InVar sc)
        (fun _ => isIrredStepTime m - 15) := by
      intro cB heB offB msB bB remB hcB hrelB hlenB hpcB ⟨idx, tmp0, d0, hltM, hfB0, hmB0⟩ hcB0
      have hvar0 : InVar msB = m / 2 - idx := by
        dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfB0.1]; rfl
      have hSetD : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 7).compile 0)
            (setLocalProg 0 6))
          cfg dataBits witBits
          (InBodyPreAt idx tmp0 d0)
          (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0
            (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 (idx + 1)) vs cs
            ((idx + 1) * isIrredStepMem m + 40) s ∧ s0.mem.length + memBud ≤ cfg.maxMem) 11 :=
        miniStateOk_setVar (i := (6 : Fin 7))
          (e := (.bin .add (.var 3) (.const 1) : MiniExpr 7)) (envOf := readEnv fp 7)
          (fun s ⟨hi, hf1, hm⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hsafe : (MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 7).safe cfg witBits s.mem
                (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 d0) := by
              dsimp only [MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
              exact ⟨isMiniBinOp_add, trivial, lt_of_lt_of_le (by decide)
                (Nat.pow_le_pow_right (by decide) cfg.hW5), by
                  change idx + 1 < 2 ^ cfg.W
                  exact lt_of_le_of_lt (by omega : idx + 1 ≤ m) hmLtPowW⟩
            have hmc : (MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 7).memCost = 12 := rfl
            have h1 : s.mem.length ≤ s0.mem.length + (idx + 1) * isIrredStepMem m + 60 := by
              have := hf1.2.2; omega
            have hle := isIrred_step_mem_le idx m s0.mem.length s.mem.length memBud 26 hi h1
              (by dsimp only [isIrredStepMem]; omega) rfl
            exact ⟨hf1, hsafe, by rw [hmc]; exact le_trans hle hm⟩)
          (fun s s' ⟨hi, hf1, hm⟩ hfi _ => by
            rw [miniFrameOk_readEnv_eq hf1.1] at hfi
            have hev : (MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 7).eval cfg witBits s.mem
                (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 d0) = idx + 1 := rfl
            rw [hev] at hfi
            have hupd : Function.update (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 d0)
                (6 : Fin 7) (idx + 1) =
                envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 (idx + 1) := by
              funext j; fin_cases j <;> rfl
            rw [hupd] at hfi
            have hmc : (MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 7).memCost = 12 := rfl
            exact ⟨⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; omega⟩, hm⟩)
          |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      let dV := idx + 1
      let xPowD := f2XTwoPowMod p m dV
      let gcdD := f2PolyGcd (xPowD ^^^ 2) p (2 * m + 4)
      let nextOkVal := if prefOk (idx + 1) then 1 else 0
      let modExpr : MiniExpr 7 := .bin .mod (.var 1) (.var 6)
      let MidCheck : MiniState → Prop := fun s =>
        ∃ tmp1,
          FrameInv cfg Mut dataBits witBits fp 7 s0
            (envFn (m / 2) idx nextOkVal tmp1 dV) vs cs
            ((idx + 1) * isIrredStepMem m +
              (m * (m * 370 + 520) + (2 * m + 4) * ((m + 1) * 130 + 360) + 849)) s ∧
          s0.mem.length + memBud ≤ cfg.maxMem
      let CheckPre : MiniState → Prop := fun s =>
        ∃ s1,
          (FrameInv cfg Mut dataBits witBits fp 7 s0
            (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 dV) vs cs
            ((idx + 1) * isIrredStepMem m + 40) s1 ∧
          s0.mem.length + memBud ≤ cfg.maxMem) ∧
          modExpr.eval cfg witBits s1.mem (readEnv fp 7 s1) = 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 7 (readEnv fp 7 s1) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) s1 s ∧
          s.mem.length ≤ s1.mem.length + modExpr.memCost
      let MidXD : MiniState → Prop := fun s =>
        m % dV = 0 ∧
        FrameInv cfg Mut dataBits witBits fp 7 s0
          (envFn (m / 2) idx (if prefOk idx then 1 else 0) xPowD dV) vs cs
          ((idx + 1) * isIrredStepMem m + (m * (m * 370 + 520) + 645)) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
      let MidGcd : MiniState → Prop := fun s =>
        m % dV = 0 ∧
        FrameInv cfg Mut dataBits witBits fp 7 s0
          (envFn (m / 2) idx (if prefOk idx then 1 else 0) gcdD dV) vs cs
          ((idx + 1) * isIrredStepMem m +
            (m * (m * 370 + 520) + (2 * m + 4) * ((m + 1) * 130 + 360) + 825)) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
      have hCallXD : MiniStateOk lib
          (seqMini (compileArgs 0 [(.var 0 : MiniExpr 7), .var 1, .var 6])
            (seqMini [⟨.call, xTwoPowOff⟩] (setLocalProg 0 5)))
          cfg dataBits witBits CheckPre MidXD (325 + (m + 1) * (m * 198 + 333)) :=
        miniStateOk_callSet hXTwoPow
          (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
          (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
          (fun _ _ _ _ ⟨_, _, _, _, h⟩ => by rw [h]; rfl)
          (i := (5 : Fin 7)) (argEs := [(.var 0 : MiniExpr 7), .var 1, .var 6])
          (envOf := readEnv fp 7)
          (maxExtra := 51 + (440 + m * (m * 370 + 520) + 60))
          (maxTime := 20 + (286 + (m + 1) * (m * 198 + 333)))
          (fun s ⟨s1, ⟨hf1, hm⟩, hcz, hfs, hfr, hml⟩ => by
            have henv1 : readEnv fp 7 s1 =
                envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 dV :=
              miniFrameOk_readEnv_eq hf1.1
            have henv : readEnv fp 7 s =
                envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 dV :=
              (miniFrameOk_readEnv_eq hfs).trans henv1
            rw [henv]
            have hmcM : modExpr.memCost = 18 := rfl
            have hargsEv : evalArgs cfg witBits s.mem
                (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 dV)
                [(.var 0 : MiniExpr 7), .var 1, .var 6] = [p, m, dV] := rfl
            have has : argsSafe cfg witBits s.mem
                (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 dV)
                [(.var 0 : MiniExpr 7), .var 1, .var 6] := ⟨trivial, trivial, trivial, trivial⟩
            have hdLeM : dV ≤ m := by omega
            have hdLtW : dV < 2 ^ cfg.W := lt_of_le_of_lt hdLeM hmLtPowW
            have hmulEx : dV * (m * 370 + 520) ≤ m * (m * 370 + 520) :=
              Nat.mul_le_mul_right _ hdLeM
            have hmulTm : (dV + 1) * (m * 198 + 333) ≤ (m + 1) * (m * 198 + 333) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_succ hdLeM)
            have hmcA : argsMemCost [(.var 0 : MiniExpr 7), .var 1, .var 6] = 24 := rfl
            have hsLen : s.mem.length ≤ s0.mem.length + ((idx + 1) * isIrredStepMem m + 58) := by
              have hs1 : s.mem.length ≤ s1.mem.length + 18 := by rw [← hmcM]; exact hml
              have hs2 : s1.mem.length + 18 ≤
                  s0.mem.length + ((idx + 1) * isIrredStepMem m + 40) + 18 :=
                Nat.add_le_add_right hf1.2.2 18
              rw [Nat.add_assoc, Nat.add_assoc, (by decide : 40 + 18 = 58)] at hs2
              exact le_trans hs1 hs2
            have hpreMem : s.mem.length + 24 + (51 + (440 + dV * (m * 370 + 520) + 60)) + 20 ≤
                cfg.maxMem :=
              le_trans (isIrred_callXD_mem idx m dV s0.mem.length s.mem.length memBud hltM hdLeM
                hsLen rfl) hm
            have hfAll : FrameInv cfg Mut dataBits witBits fp 7 s0 (readEnv fp 7 s) vs cs
                ((idx + 1) * isIrredStepMem m + 58) s :=
              ⟨by rw [miniFrameOk_readEnv_eq hfs]; exact hfs,
               memFrame_false_to_frameMut hf1.2.1 hfr, hsLen⟩
            rw [henv] at hfAll
            refine ⟨hfAll, has, ?_, ?_, ?_, ?_⟩
            · rw [hargsEv]; exact ⟨p, m, dV, rfl, hm1, hpLo, hpHi, by omega, hdLtW⟩
            · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some]; omega
            · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some]; omega
            · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some]
              exact hpreMem)
          (fun s s' rv ⟨s1, ⟨hf1, hm⟩, hcz, hfs, hfr, hml⟩ hf' _ hp' => by
            have henv1 : readEnv fp 7 s1 =
                envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 dV :=
              miniFrameOk_readEnv_eq hf1.1
            have henv : readEnv fp 7 s =
                envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 dV :=
              (miniFrameOk_readEnv_eq hfs).trans henv1
            rw [henv] at hf' hp'
            have hevM : modExpr.eval cfg witBits s1.mem (readEnv fp 7 s1) = m % dV := by
              rw [henv1]; rfl
            rw [hevM] at hcz
            rcases hp' with ⟨p', m', e', hargsEq, hresEq⟩
            have hargsEq' : [p, m, dV] = [p', m', e'] := hargsEq
            obtain ⟨hpEq, hmEq, heEq⟩ := list3_eq_inj hargsEq'
            subst hpEq; subst hmEq; subst heEq
            have hrv : rv = xPowD := by
              have hhd := congrArg List.head? hresEq
              change some rv = some xPowD at hhd; simpa using hhd
            subst hrv
            have hupd : Function.update
                (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 dV) (5 : Fin 7) xPowD =
                envFn (m / 2) idx (if prefOk idx then 1 else 0) xPowD dV := by
              funext j; fin_cases j <;> rfl
            rw [hupd] at hf'
            have hmcA : argsMemCost [(.var 0 : MiniExpr 7), .var 1, .var 6] = 24 := rfl
            have hs' : s'.mem.length ≤
                s0.mem.length + ((idx + 1) * isIrredStepMem m + (m * (m * 370 + 520) + 645)) := by
              have h1 := hf'.2.2; rw [hmcA] at h1; omega
            exact ⟨hcz, ⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
          |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
            (by have : argsTimeCost [(.var 0 : MiniExpr 7), .var 1, .var 6] = 12 := rfl; omega)
      have hCallGcd : MiniStateOk lib
          (seqMini (compileArgs 0 gcdArgs)
            (seqMini [⟨.call, cOffs.offF2PolyGcd⟩] (setLocalProg 0 5)))
          cfg dataBits witBits MidXD MidGcd (61 + (2 * m + 5) * (165 + (m + 2) * 70)) :=
        miniStateOk_callSet hCore.specF2PolyGcd
          (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
          (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
          (fun _ _ _ _ ⟨_, _, _, _, h⟩ => by rw [h]; rfl)
          (i := (5 : Fin 7)) (argEs := gcdArgs) (envOf := readEnv fp 7)
          (maxExtra := 52 + ((2 * m + 4) * ((m + 1) * 130 + 360) + 80))
          (maxTime := 20 + (16 + (2 * m + 5) * (165 + (m + 2) * 70)))
          (fun s ⟨hmod0, hf1, hm⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have h2W : 2 < 2 ^ cfg.W :=
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
            have h4W : 4 < 2 ^ cfg.W :=
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
            have h2mW' : 2 * m < 2 ^ cfg.W := lt_of_le_of_lt (by omega) h2m4W
            have hargsEv : evalArgs cfg witBits s.mem
                (envFn (m / 2) idx (if prefOk idx then 1 else 0) xPowD dV) gcdArgs =
                [xPowD ^^^ 2, p, 2 * m + 4] := rfl
            have has : argsSafe cfg witBits s.mem
                (envFn (m / 2) idx (if prefOk idx then 1 else 0) xPowD dV) gcdArgs := by
              refine ⟨⟨isMiniBinOp_bxor, trivial, h2W, trivial⟩, trivial,
                ⟨isMiniBinOp_add,
                  ⟨isMiniBinOp_mul, h2W, trivial, by change 2 * m < 2 ^ cfg.W; exact h2mW'⟩,
                  h4W, by change 2 * m + 4 < 2 ^ cfg.W; exact h2m4W⟩, trivial⟩
            have hxLt : xPowD < 2 ^ (m + 1) :=
              lt_trans (f2XTwoPowMod_lt hpLo hpHi)
                (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
            have h2Lt : 2 < 2 ^ (m + 1) := by
              have h4 : 2 ^ 2 ≤ 2 ^ (m + 1) :=
                Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              omega
            have hxorLt : xPowD ^^^ 2 < 2 ^ (m + 1) := Nat.xor_lt_two_pow hxLt h2Lt
            have hmax1 : max (xPowD ^^^ 2) p + 1 ≤ 2 ^ (m + 1) :=
              Nat.succ_le_of_lt (max_lt hxorLt hpHi)
            have hclogLe : Nat.clog 2 (max (xPowD ^^^ 2) p + 1) ≤ m + 1 :=
              (Nat.clog_le_iff_le_pow (by decide)).mpr hmax1
            have hmulEx : Nat.clog 2 (max (xPowD ^^^ 2) p + 1) * 130 + 360 ≤
                (m + 1) * 130 + 360 :=
              Nat.add_le_add_right (Nat.mul_le_mul_right 130 hclogLe) 360
            have hmulEx2 : (2 * m + 4) * (Nat.clog 2 (max (xPowD ^^^ 2) p + 1) * 130 + 360) ≤
                (2 * m + 4) * ((m + 1) * 130 + 360) :=
              Nat.mul_le_mul_left _ hmulEx
            have hmulTm : (Nat.clog 2 (max (xPowD ^^^ 2) p + 1) + 1) * 70 ≤ (m + 2) * 70 :=
              Nat.mul_le_mul_right 70 (by omega)
            have hmulTm2 : (2 * m + 5) * (165 + (Nat.clog 2 (max (xPowD ^^^ 2) p + 1) + 1) * 70) ≤
                (2 * m + 5) * (165 + (m + 2) * 70) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_left hmulTm 165)
            have hmcA : argsMemCost gcdArgs = 36 := rfl
            have hmemGcd := isIrred_gcd_mem idx m s0.mem.length s.mem.length memBud hltM
              hf1.2.2 rfl
            refine ⟨hf1, has, ?_, ?_, ?_, ?_⟩
            · rw [hargsEv]; exact ⟨xPowD ^^^ 2, p, 2 * m + 4, rfl, by omega⟩
            · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some]
              exact Nat.add_le_add_left (Nat.add_le_add_right hmulEx2 80) 52
            · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some]
              exact Nat.add_le_add_left (Nat.add_le_add_left hmulTm2 16) 20
            · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some]
              rw [hmcA]
              have h52 : 6 + 4 + 14 * 3 = 52 := rfl
              have hle1 := isIrred_gcd_call_add s.mem.length _ _ hmulEx2
              rw [← h52] at hle1
              exact le_trans hle1 (le_trans hmemGcd hm))
          (fun s s' rv ⟨hmod0, hf1, hm⟩ hf' _ hp' => by
            rw [miniFrameOk_readEnv_eq hf1.1] at hf' hp'
            rcases hp' with ⟨a', b', f', hargsEq, hresEq⟩
            have hargsEq' : [xPowD ^^^ 2, p, 2 * m + 4] = [a', b', f'] := hargsEq
            obtain ⟨haEq, hbEq, hfEq⟩ := list3_eq_inj hargsEq'
            subst haEq; subst hbEq; subst hfEq
            have hrv : rv = gcdD := by
              have hhd := congrArg List.head? hresEq
              change some rv = some gcdD at hhd; simpa using hhd
            subst hrv
            have hupd : Function.update
                (envFn (m / 2) idx (if prefOk idx then 1 else 0) xPowD dV) (5 : Fin 7) gcdD =
                envFn (m / 2) idx (if prefOk idx then 1 else 0) gcdD dV := by
              funext j; fin_cases j <;> rfl
            rw [hupd] at hf'
            have hmcA : argsMemCost gcdArgs = 36 := rfl
            have hs' : s'.mem.length ≤ s0.mem.length + ((idx + 1) * isIrredStepMem m +
                (m * (m * 370 + 520) + (2 * m + 4) * ((m + 1) * 130 + 360) + 825)) := by
              have h1 := hf'.2.2; rw [hmcA] at h1
              have h52 : (645 + 36 + (52 + ((2 * m + 4) * ((m + 1) * 130 + 360) + 80)) + 12) =
                  (2 * m + 4) * ((m + 1) * 130 + 360) + 825 := by omega
              omega
            exact ⟨hmod0, ⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
          |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
            (by have : argsTimeCost gcdArgs = 18 := rfl; omega)
      let eqCond : MiniExpr 7 := .bin .eq (.var 5) (.const 1)
      have hThenZero : MiniStateOk lib
          (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 4))
          cfg dataBits witBits
          (fun s => ∃ s1, MidGcd s1 ∧ eqCond.eval cfg witBits s1.mem (readEnv fp 7 s1) = 0 ∧
            MiniFrameOk cfg Mut dataBits witBits s fp 7 (readEnv fp 7 s1) [] vs cs ∧
            MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + eqCond.memCost)
          MidCheck 6 :=
        miniStateOk_setVar (i := (4 : Fin 7)) (e := (.const 0 : MiniExpr 7)) (envOf := readEnv fp 7)
          (fun s ⟨s1, ⟨hmod0, hf1, hm⟩, hcz, hfs, hfr, hml⟩ => by
            have henv1 : readEnv fp 7 s1 =
                envFn (m / 2) idx (if prefOk idx then 1 else 0) gcdD dV :=
              miniFrameOk_readEnv_eq hf1.1
            have henv : readEnv fp 7 s =
                envFn (m / 2) idx (if prefOk idx then 1 else 0) gcdD dV :=
              (miniFrameOk_readEnv_eq hfs).trans henv1
            rw [henv]
            have hmc1 : eqCond.memCost = 12 := rfl
            have hmc2 : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
            have hfAll : FrameInv cfg Mut dataBits witBits fp 7 s0 (readEnv fp 7 s) vs cs
                ((idx + 1) * isIrredStepMem m +
                  (m * (m * 370 + 520) + (2 * m + 4) * ((m + 1) * 130 + 360) + 837)) s := by
              refine ⟨by rw [miniFrameOk_readEnv_eq hfs]; exact hfs,
                memFrame_false_to_frameMut hf1.2.1 hfr, ?_⟩
              rw [hmc1] at hml; have := hf1.2.2; omega
            rw [henv] at hfAll
            have hleMax := isIrred_step_tail_le idx m s0.mem.length s.mem.length memBud 837 (2 + 14)
              hltM hfAll.2.2 (by decide) rfl
            exact ⟨hfAll, Nat.two_pow_pos _, by rw [hmc2]; exact le_trans hleMax hm⟩)
          (fun s s' ⟨s1, ⟨hmod0, hf1, hm⟩, hcz, hfs, hfr, hml⟩ hfi _ => by
            have henv1 : readEnv fp 7 s1 =
                envFn (m / 2) idx (if prefOk idx then 1 else 0) gcdD dV :=
              miniFrameOk_readEnv_eq hf1.1
            have henv : readEnv fp 7 s =
                envFn (m / 2) idx (if prefOk idx then 1 else 0) gcdD dV :=
              (miniFrameOk_readEnv_eq hfs).trans henv1
            rw [henv] at hfi
            have hneq1 : gcdD ≠ 1 := by
              rw [henv1] at hcz
              change (if gcdD = 1 then 1 else 0) = 0 at hcz
              intro h; rw [if_pos h] at hcz; cases hcz
            have hprefFalse : prefOk (idx + 1) = false := by
              have hlist : ((List.range (idx + 1)).all fun j =>
                  let d := j + 1
                  if m % d = 0 then decide (f2PolyGcd (f2XTwoPowMod p m d ^^^ 2) p (2 * m + 4) = 1)
                  else true) = false := by
                rw [List.all_eq_false]
                refine ⟨idx, List.mem_range.mpr (Nat.lt_succ_self idx), ?_⟩
                intro h
                change (if m % dV = 0 then decide (gcdD = 1) else true) = true at h
                rw [if_pos hmod0] at h
                exact hneq1 (of_decide_eq_true h)
              dsimp only [prefOk]
              rw [hlist, Bool.and_false]
            have hnextZero : nextOkVal = 0 := by simp [nextOkVal, hprefFalse]
            have hev : (MiniExpr.const 0 : MiniExpr 7).eval cfg witBits s.mem
                (envFn (m / 2) idx (if prefOk idx then 1 else 0) gcdD dV) = 0 := rfl
            rw [hev] at hfi
            have hupd : Function.update
                (envFn (m / 2) idx (if prefOk idx then 1 else 0) gcdD dV) (4 : Fin 7) 0 =
                envFn (m / 2) idx nextOkVal gcdD dV := by
              rw [hnextZero]; funext j; fin_cases j <;> rfl
            rw [hupd] at hfi
            have hmc2 : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
            have hle' : s'.mem.length ≤ s0.mem.length + ((idx + 1) * isIrredStepMem m +
                (m * (m * 370 + 520) + (2 * m + 4) * ((m + 1) * 130 + 360) + 849)) := by
              have h1 := hfi.2.2; rw [hmc2] at h1
              exact le_trans h1 (isIrred_mid_add s0.mem.length ((idx + 1) * isIrredStepMem m)
                (m * (m * 370 + 520) + (2 * m + 4) * ((m + 1) * 130 + 360)))
            exact ⟨gcdD, ⟨hfi.1, hfi.2.1, hle'⟩, hm⟩)
      have hElseKeep : MiniStateOk lib [] cfg dataBits witBits
          (fun s => ∃ s1, MidGcd s1 ∧ eqCond.eval cfg witBits s1.mem (readEnv fp 7 s1) ≠ 0 ∧
            MiniFrameOk cfg Mut dataBits witBits s fp 7 (readEnv fp 7 s1) [] vs cs ∧
            MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + eqCond.memCost)
          MidCheck 0 :=
        miniStateOk_mono
          (fun s ⟨s1, ⟨hmod0, hf1, hm⟩, hcnz, hfs, hfr, hml⟩ => by
            have henv1 : readEnv fp 7 s1 =
                envFn (m / 2) idx (if prefOk idx then 1 else 0) gcdD dV :=
              miniFrameOk_readEnv_eq hf1.1
            have heq1 : gcdD = 1 := by
              rw [henv1] at hcnz
              change (if gcdD = 1 then 1 else 0) ≠ 0 at hcnz
              by_contra hne; rw [if_neg hne] at hcnz; exact hcnz rfl
            have hprefEq : prefOk (idx + 1) = prefOk idx := by
              have hstep : (if m % (idx + 1) = 0 then
                  decide (f2PolyGcd (f2XTwoPowMod p m (idx + 1) ^^^ 2) p (2 * m + 4) = 1)
                  else true) = true := by
                change (if m % dV = 0 then decide (gcdD = 1) else true) = true
                rw [if_pos hmod0, decide_eq_true heq1]
              dsimp only [prefOk]
              rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, hstep,
                Bool.and_true, Bool.and_true]
            have hnextEq : nextOkVal = if prefOk idx then 1 else 0 := by
              simp [nextOkVal, hprefEq]
            have hmc1 : eqCond.memCost = 12 := rfl
            refine ⟨gcdD, ⟨?_, memFrame_false_to_frameMut hf1.2.1 hfr, ?_⟩, hm⟩
            · rw [← hnextEq] at henv1
              rw [henv1] at hfs; exact hfs
            · rw [hmc1] at hml; have := hf1.2.2; omega)
          (fun _ h => h) le_rfl (miniStateOk_nil (lib := lib))
      have hIfEq1 : MiniStateOk lib
          (seqMini (eqCond.compile 0)
            (ifJzMini (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 4)) []))
          cfg dataBits witBits MidGcd MidCheck 14 :=
        miniStateOk_ifExpr (readEnv fp 7) eqCond vs cs
          (fun s ⟨_, hf1, hm⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hsafe : eqCond.safe cfg witBits s.mem
                (envFn (m / 2) idx (if prefOk idx then 1 else 0) gcdD dV) := by
              dsimp only [eqCond, MiniExpr.safe, MiniBinSafe]
              exact ⟨isMiniBinOp_eq, trivial, lt_of_lt_of_le (by decide)
                (Nat.pow_le_pow_right (by decide) cfg.hW5), trivial⟩
            have hmc : eqCond.memCost = 12 := rfl
            have hleMax := isIrred_step_tail_le idx m s0.mem.length s.mem.length
              memBud 825 (12 + 12)
              hltM hf1.2.2 (by decide) rfl
            exact ⟨hf1.1, hsafe, by rw [hmc]; exact le_trans hleMax hm⟩)
          hThenZero hElseKeep
          (fun s ⟨_, hf1, hm⟩ => ⟨hf1.1.1.hLen,
            le_trans (isIrred_step_tail_le idx m s0.mem.length s.mem.length memBud 849 4
              hltM hf1.2.2 (by decide) rfl) hm⟩)
          (fun s p ⟨t, hf1, hm⟩ => ⟨t, frameInv_with_pc p hf1, hm⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      have hCheckSeq : MiniStateOk lib checkDivBody cfg dataBits witBits
          CheckPre MidCheck
            (400 + (m + 1) * (m * 198 + 333) + (2 * m + 5) * (165 + (m + 2) * 70)) :=
        miniStateOk_seq hCallXD (miniStateOk_seq hCallGcd hIfEq1)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
      have hSkipDiv : MiniStateOk lib [] cfg dataBits witBits
          (fun s => ∃ s1,
            (FrameInv cfg Mut dataBits witBits fp 7 s0
              (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 dV) vs cs
              ((idx + 1) * isIrredStepMem m + 40) s1 ∧
            s0.mem.length + memBud ≤ cfg.maxMem) ∧
            modExpr.eval cfg witBits s1.mem (readEnv fp 7 s1) ≠ 0 ∧
            MiniFrameOk cfg Mut dataBits witBits s fp 7 (readEnv fp 7 s1) [] vs cs ∧
            MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + modExpr.memCost)
          MidCheck 0 :=
        miniStateOk_mono
          (fun s ⟨s1, ⟨hf1, hm⟩, hcnz, hfs, hfr, hml⟩ => by
            have henv1 : readEnv fp 7 s1 =
                envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 dV :=
              miniFrameOk_readEnv_eq hf1.1
            have hmodNe : m % dV ≠ 0 := by rw [henv1] at hcnz; exact hcnz
            have hprefEq : prefOk (idx + 1) = prefOk idx := by
              have hstep : (if m % (idx + 1) = 0 then
                  decide (f2PolyGcd (f2XTwoPowMod p m (idx + 1) ^^^ 2) p (2 * m + 4) = 1)
                  else true) = true := by
                change (if m % dV = 0 then decide (gcdD = 1) else true) = true
                rw [if_neg hmodNe]
              dsimp only [prefOk]
              rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, hstep,
                Bool.and_true, Bool.and_true]
            have hnextEq : nextOkVal = if prefOk idx then 1 else 0 := by
              simp [nextOkVal, hprefEq]
            have hmc1 : modExpr.memCost = 18 := rfl
            have hle : s.mem.length ≤ s0.mem.length + ((idx + 1) * isIrredStepMem m +
                (m * (m * 370 + 520) + (2 * m + 4) * ((m + 1) * 130 + 360) + 849)) := by
              rw [hmc1] at hml
              exact isIrred_skip_mem s.mem.length s1.mem.length s0.mem.length
                ((idx + 1) * isIrredStepMem m)
                (m * (m * 370 + 520) + (2 * m + 4) * ((m + 1) * 130 + 360)) hml hf1.2.2
            refine ⟨tmp0, ⟨?_, memFrame_false_to_frameMut hf1.2.1 hfr, hle⟩, hm⟩
            rw [← hnextEq] at henv1; rw [henv1] at hfs; exact hfs)
          (fun _ h => h) le_rfl (miniStateOk_nil (lib := lib))
      have hIfDiv : MiniStateOk lib
          (seqMini (modExpr.compile 0) (ifJzMini checkDivBody [])) cfg dataBits witBits
          (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0
            (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 dV) vs cs
            ((idx + 1) * isIrredStepMem m + 40) s ∧ s0.mem.length + memBud ≤ cfg.maxMem)
          MidCheck (411 + (m + 1) * (m * 198 + 333) + (2 * m + 5) * (165 + (m + 2) * 70)) :=
        miniStateOk_ifExpr (readEnv fp 7) modExpr vs cs
          (fun s ⟨hf1, hm⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hsafe : modExpr.safe cfg witBits s.mem
                (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 dV) := by
              dsimp only [modExpr, MiniExpr.safe, MiniBinSafe]
              exact ⟨isMiniBinOp_mod, trivial, trivial, trivial⟩
            have hmc : modExpr.memCost = 18 := rfl
            have h1 : s.mem.length ≤ s0.mem.length + (idx + 1) * isIrredStepMem m + 60 := by
              have := hf1.2.2; omega
            have hle := isIrred_step_mem_le idx m s0.mem.length s.mem.length memBud (18 + 12)
              hltM h1 (by dsimp only [isIrredStepMem]; omega) rfl
            exact ⟨hf1.1, hsafe, by rw [hmc]; exact le_trans hle hm⟩)
          hCheckSeq hSkipDiv
          (fun s ⟨_, hf1, hm⟩ => ⟨hf1.1.1.hLen,
            le_trans (isIrred_step_tail_le idx m s0.mem.length s.mem.length memBud 849 4
              hltM hf1.2.2 (by decide) rfl) hm⟩)
          (fun s p ⟨t, hf1, hm⟩ => ⟨t, frameInv_with_pc p hf1, hm⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have htc : modExpr.timeCost = 9 := rfl
              rw [htc, Nat.max_zero]
              set A := (m + 1) * (m * 198 + 333)
              set B := (2 * m + 5) * (165 + (m + 2) * 70)
              omega)
      have hIncIdx : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 7).compile 0)
            (setLocalProg 0 3))
          cfg dataBits witBits MidCheck (fun s' => InInv s' ∧ InVar s' < m / 2 - idx) 11 :=
        miniStateOk_setVar (i := (3 : Fin 7))
          (e := (.bin .add (.var 3) (.const 1) : MiniExpr 7)) (envOf := readEnv fp 7)
          (fun s ⟨tmp1, hf1, hm⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hsafe : (MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 7).safe cfg witBits s.mem
                (envFn (m / 2) idx nextOkVal tmp1 dV) := by
              dsimp only [MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
              exact ⟨isMiniBinOp_add, trivial, lt_of_lt_of_le (by decide)
                (Nat.pow_le_pow_right (by decide) cfg.hW5), by
                  change idx + 1 < 2 ^ cfg.W
                  exact lt_of_le_of_lt (by omega : idx + 1 ≤ m) hmLtPowW⟩
            have hmc : (MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 7).memCost = 12 := rfl
            have hle := isIrred_step_tail_le idx m s0.mem.length s.mem.length memBud 849 (12 + 14)
              hltM hf1.2.2 (by decide) rfl
            exact ⟨hf1, hsafe, by rw [hmc]; exact le_trans hle hm⟩)
          (fun s s' ⟨tmp1, hf1, hm⟩ hfi _ => by
            rw [miniFrameOk_readEnv_eq hf1.1] at hfi
            have hev : (MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 7).eval cfg witBits s.mem
                (envFn (m / 2) idx nextOkVal tmp1 dV) = idx + 1 := rfl
            rw [hev] at hfi
            have hupd :
                Function.update (envFn (m / 2) idx nextOkVal tmp1 dV) (3 : Fin 7) (idx + 1) =
                envFn (m / 2) (idx + 1) nextOkVal tmp1 dV := by
              funext j; fin_cases j <;> rfl
            rw [hupd] at hfi
            have hmc : (MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 7).memCost = 12 := rfl
            have hml' := isIrred_step_tail_succ idx m s0.mem.length s'.mem.length 849 (12 + 10)
              (by have h1 := hfi.2.2; rw [hmc] at h1; exact h1) (by decide)
            have hinv' : InInv s' := ⟨idx + 1, tmp1, dV, hltM, ⟨hfi.1, hfi.2.1, hml'⟩, hm⟩
            have hvar' : InVar s' = m / 2 - (idx + 1) := by
              dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
            exact ⟨hinv', by rw [hvar']; omega⟩)
          |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      have hBodySeq : MiniStateOk lib loopBody cfg dataBits witBits
          (InBodyPreAt idx tmp0 d0) (fun s' => InInv s' ∧ InVar s' < m / 2 - idx)
          (11 + (411 + (m + 1) * (m * 198 + 333) + (2 * m + 5) * (165 + (m + 2) * 70) + 11)) :=
        miniStateOk_seq hSetD (miniStateOk_seq hIfDiv hIncIdx)
      exact miniStateOk_mono (P' := InBodyPreAt idx tmp0 d0)
        (Q' := fun s' => InInv s' ∧ InVar s' < InVar msB) (c' := isIrredStepTime m - 15)
        (fun _ h => h) (fun _ ⟨hi, hv⟩ => ⟨hi, by rw [hvar0]; exact hv⟩)
        (by dsimp only [isIrredStepTime]; omega)
        hBodySeq heB hcB hrelB hlenB hpcB ⟨hltM, hfB0, hmB0⟩ hcB0
    let condLt : MiniExpr 7 := .bin .lt (.var 3) (.var 2)
    have hInWhile : MiniExecBlockOk lib (whileMini (condLt.compile 0) loopBody) cfg dataBits witBits
        InInv (fun _ s' => InPost s')
        (fun s => (InVar s + 1) * (condLt.timeCost + (isIrredStepTime m - 15) + 2)) :=
      miniStateOk_whileExpr InInv InBodyPre InPost InVar (readEnv fp 7) condLt
        (isIrredStepTime m - 15) vs cs
        (fun s ⟨idx, tmp0, d0, hle, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hsafe : condLt.safe cfg witBits s.mem
              (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 d0) := by
            dsimp only [condLt, MiniExpr.safe, MiniBinSafe]
            exact ⟨isMiniBinOp_lt, trivial, trivial, trivial⟩
          have hmc : condLt.memCost = 18 := rfl
          have hleMax := isIrred_end_le (idx + 1) m s0.mem.length s.mem.length memBud 0 (18 + 12)
            (Nat.succ_le_succ hle) (by simpa using hf1.2.2) rfl (by decide)
          exact ⟨hf1.1, hsafe, by rw [hmc]; exact le_trans hleMax hm⟩)
        hInBody
        (fun s s1 ⟨idx, tmp0, d0, hle, hf1, hm⟩ hfr hml hf1' hcz => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hcz
          have hev : condLt.eval cfg witBits s.mem
              (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 d0) =
              if idx < m / 2 then 1 else 0 := rfl
          rw [hev] at hcz
          have heqIdx : idx = m / 2 := by
            by_contra hne
            have hlt : idx < m / 2 := lt_of_le_of_ne hle hne
            rw [if_pos hlt] at hcz; cases hcz
          subst heqIdx
          have hmc : condLt.memCost = 18 := rfl
          have hml1 : s1.mem.length ≤ s0.mem.length + ((m / 2 + 1) * isIrredStepMem m + 18) := by
            calc s1.mem.length ≤ s.mem.length + 18 := by rw [← hmc]; exact hml
              _ ≤ s0.mem.length + (m / 2 + 1) * isIrredStepMem m + 18 :=
                  Nat.add_le_add_right hf1.2.2 18
              _ = s0.mem.length + ((m / 2 + 1) * isIrredStepMem m + 18) := by omega
          rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
          exact ⟨tmp0, d0, ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩)
        (fun s s1 ⟨idx, tmp0, d0, hle, hf1, hm⟩ hfr hml hf1' hcnz => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
          have hev : condLt.eval cfg witBits s.mem
              (envFn (m / 2) idx (if prefOk idx then 1 else 0) tmp0 d0) =
              if idx < m / 2 then 1 else 0 := rfl
          rw [hev] at hcnz
          have hlt : idx < m / 2 := by
            by_cases h : idx < m / 2
            · exact h
            · rw [if_neg h] at hcnz; contradiction
          have hmc : condLt.memCost = 18 := rfl
          have hml1 : s1.mem.length ≤ s0.mem.length + ((idx + 1) * isIrredStepMem m + 18) := by
            calc s1.mem.length ≤ s.mem.length + 18 := by rw [← hmc]; exact hml
              _ ≤ s0.mem.length + (idx + 1) * isIrredStepMem m + 18 :=
                  Nat.add_le_add_right hf1.2.2 18
              _ = s0.mem.length + ((idx + 1) * isIrredStepMem m + 18) := by omega
          rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
          have hvar1 : InVar s1 = m / 2 - idx := by
            dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1']; rfl
          have hvars : InVar s = m / 2 - idx := by
            dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
          exact ⟨⟨idx, tmp0, d0, hlt, ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩,
            by rw [hvar1, hvars]⟩)
        (fun _ s' _ hinv => by
          rcases hinv with ⟨idx, tmp0, d0, hle, hf1, hm⟩
          exact ⟨hf1.1.1.hLen,
            le_trans (isIrred_end_le (idx + 1) m s0.mem.length s'.mem.length memBud 0 4
              (Nat.succ_le_succ hle) (by rw [Nat.add_zero]; exact hf1.2.2) rfl (by decide)) hm⟩)
        (fun s p ⟨idx, tmp0, d0, hlt, hf1, hm⟩ =>
          ⟨idx, tmp0, d0, hlt, frameInv_with_pc p hf1, hm⟩)
        (fun _ _ => rfl)
        (fun s p ⟨idx, tmp0, d0, hle, hf1, hm⟩ =>
          ⟨idx, tmp0, d0, hle, frameInv_with_pc p hf1, hm⟩)
        (fun s p ⟨tmp0, d0, hf1, hm⟩ => ⟨tmp0, d0, frameInv_with_pc p hf1, hm⟩)
        (fun s hpre => by
          rcases hpre with ⟨idx, tmp0, d0, hlt, hf1, _⟩
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; exact Nat.sub_pos_of_lt hlt)
    have hInWhileState : MiniStateOk lib (whileMini (condLt.compile 0) loopBody)
        cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn (m / 2) 0 ok0 xPowM 0) vs cs
          (m * (m * 370 + 520) + 729) s ∧ s0.mem.length + memBud ≤ cfg.maxMem)
        PostOuter ((m / 2 + 1) * (10 + (isIrredStepTime m - 15) + 2)) :=
      miniExecBlockOk_mono
        (fun _ ⟨hf1, hm⟩ => by
          have hpref0 : prefOk 0 = (xPowM == 2) := by simp [prefOk]
          have hok0Eq : (if prefOk 0 then 1 else 0) = ok0 := by
            rw [hpref0]; dsimp only [ok0]
            by_cases hx2 : xPowM = 2 <;> simp [hx2]
          have hstep1 : m * (m * 370 + 520) + 729 ≤ 1 * isIrredStepMem m := by
            dsimp only [isIrredStepMem]; omega
          refine ⟨0, xPowM, 0, Nat.zero_le _, ?_, hm⟩
          rw [hok0Eq]; exact ⟨hf1.1, hf1.2.1, le_trans hf1.2.2 (Nat.add_le_add_left hstep1 _)⟩)
        (fun _ _ _ ⟨tmp0, d0, hf1, hm⟩ => by
          have hisEq : prefOk (m / 2) = isIrredF2 p m := by
            dsimp only [prefOk, isIrredF2]
            have hb1 : (1 ≤ m) := hm1
            have hb2 : decide (2 ^ m ≤ p ∧ p < 2 ^ (m + 1)) = true := decide_eq_true ⟨hpLo, hpHi⟩
            simp only [hb1, hb2, decide_true, Bool.true_and]
            by_cases hx2 : xPowM = 2
            · simp [xPowM, hx2]
            · simp [xPowM, hx2]
          rw [hisEq] at hf1
          exact ⟨m / 2, m / 2, tmp0, d0,
            ⟨hf1.1, hf1.2.1,
              le_trans hf1.2.2 (Nat.add_le_add_left (Nat.add_le_add_left (by decide) _) _)⟩,
            hm⟩)
        (fun s ⟨hf1, _⟩ => by
          have hvar : InVar s = m / 2 := by
            dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; exact Nat.sub_zero _
          have htc : condLt.timeCost = 9 := rfl
          rw [hvar, htc]; exact Nat.mul_le_mul_left _ (by omega))
        hInWhile
    have hMainSeq : MiniStateOk lib mainBranch cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0 1 0 0) vs cs 86 s ∧
          s0.mem.length + memBud ≤ cfg.maxMem)
        PostOuter branchTime :=
      miniStateOk_seq hCallM (miniStateOk_seq hSetOk1 (miniStateOk_seq hSetLim
        (miniStateOk_seq hSetIdx hInWhileState)))
    exact hMainSeq heM hcM hrelM hlenM hpcM ⟨hfStart, hmStart⟩ hcontM
  let var4E : MiniExpr 7 := .var 4
  have hSkipOuter : MiniStateOk lib [] cfg dataBits witBits
      (fun s => ∃ s1,
        (FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0 okInit 0 0) vs cs 78 s1 ∧
          s0.mem.length + memBud ≤ cfg.maxMem) ∧
        var4E.eval cfg witBits s1.mem (readEnv fp 7 s1) = 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp 7 (readEnv fp 7 s1) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + var4E.memCost)
      PostOuter 0 :=
    miniStateOk_mono
      (fun s ⟨s1, ⟨hf1, hm⟩, hcz, hfs, hfr, hml⟩ => by
        have henv1 : readEnv fp 7 s1 = envFn 0 0 okInit 0 0 := miniFrameOk_readEnv_eq hf1.1
        have hokZ : okInit = 0 := by rw [henv1] at hcz; exact hcz
        have hfail : ¬ (1 ≤ m ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1)) := by
          dsimp only [okInit] at hokZ
          intro h; rw [if_pos h] at hokZ; cases hokZ
        have hisFalse : isIrredF2 p m = false := by
          dsimp only [isIrredF2]
          by_cases h1 : 1 ≤ m
          · have hnot : ¬ (2 ^ m ≤ p ∧ p < 2 ^ (m + 1)) := fun h2 => hfail ⟨h1, h2⟩
            simp [h1, hnot]
          · simp [h1]
        have hmc : var4E.memCost = 8 := rfl
        have hle : s.mem.length ≤ s0.mem.length + ((m / 2 + 1) * isIrredStepMem m + 160) := by
          rw [hmc] at hml; have := hf1.2.2; omega
        refine ⟨0, 0, 0, 0, ⟨?_, memFrame_false_to_frameMut hf1.2.1 hfr, hle⟩, hm⟩
        have hif : (if isIrredF2 p m = true then 1 else 0) = 0 := by rw [hisFalse]; rfl
        rw [hif]
        rw [hokZ] at henv1; rw [henv1] at hfs; exact hfs)
      (fun _ h => h) le_rfl (miniStateOk_nil (lib := lib))
  have hGoOuter : MiniStateOk lib mainBranch cfg dataBits witBits
      (fun s => ∃ s1,
        (FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0 okInit 0 0) vs cs 78 s1 ∧
          s0.mem.length + memBud ≤ cfg.maxMem) ∧
        var4E.eval cfg witBits s1.mem (readEnv fp 7 s1) ≠ 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp 7 (readEnv fp 7 s1) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + var4E.memCost)
      PostOuter branchTime :=
    miniStateOk_mono
      (fun s ⟨s1, ⟨hf1, hm⟩, hcnz, hfs, hfr, hml⟩ => by
        have henv1 : readEnv fp 7 s1 = envFn 0 0 okInit 0 0 := miniFrameOk_readEnv_eq hf1.1
        have hokOne : okInit = 1 := by
          rw [henv1] at hcnz; dsimp only [var4E, MiniExpr.eval, envFn] at hcnz
          dsimp only [okInit] at hcnz ⊢
          by_cases hcond : 1 ≤ m ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1)
          · exact if_pos hcond
          · rw [if_neg hcond] at hcnz; exact absurd rfl hcnz
        have hcond : 1 ≤ m ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1) := by
          dsimp only [okInit] at hokOne
          by_contra hnot; rw [if_neg hnot] at hokOne; cases hokOne
        have hmc : var4E.memCost = 8 := rfl
        have hle : s.mem.length ≤ s0.mem.length + 86 := by rw [hmc] at hml; have := hf1.2.2; omega
        refine ⟨hcond.1, hcond.2.1, hcond.2.2,
          ⟨?_, memFrame_false_to_frameMut hf1.2.1 hfr, hle⟩, hm⟩
        rw [hokOne] at henv1; rw [henv1] at hfs; exact hfs)
      (fun _ h => h) le_rfl hMain
  let PreOuter : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0 okInit 0 0) vs cs 78 s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  have hIfOuter : MiniStateOk lib
      (seqMini (var4E.compile 0) (ifJzMini [] mainBranch)) cfg dataBits witBits
      PreOuter PostOuter (6 + branchTime) :=
    (miniStateOk_ifExpr (P := PreOuter) (Q := PostOuter) (readEnv fp 7) var4E vs cs
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : var4E.memCost = 8 := rfl
        have hle0 : s.mem.length ≤ s0.mem.length + (0 * isIrredStepMem m + 78) := by
          rw [Nat.zero_mul, Nat.zero_add]; exact hf1.2.2
        have hle := isIrred_end_le 0 m s0.mem.length s.mem.length memBud 78 (8 + 12)
          (Nat.zero_le _) hle0 rfl (by decide)
        exact ⟨hf1.1, trivial, by rw [hmc]; exact le_trans hle hm⟩)
      hSkipOuter hGoOuter
      (fun s ⟨_, _, _, _, hf1, hm⟩ => ⟨hf1.1.1.hLen,
        le_trans (isIrred_end_le (m / 2 + 1) m s0.mem.length s.mem.length memBud 160 4
          le_rfl hf1.2.2 rfl (by decide)) hm⟩)
      (fun s pc' ⟨l, ix, tm, d, hf1, hm⟩ => ⟨l, ix, tm, d, frameInv_with_pc pc' hf1, hm⟩))
    |> miniStateOk_mono (P' := PreOuter) (Q' := PostOuter)
      (fun _ h => h) (fun _ h => h)
      (by have htc : var4E.timeCost = 4 := rfl
          rw [htc, Nat.zero_max]
          set B := branchTime
          omega)
  let OutPost : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 7) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [p, m] s'.mem res
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 4 : MiniExpr 7).compile 0) freeFrameProg)
      cfg dataBits witBits PostOuter OutPost 6 :=
    miniStateOk_mono (P' := PostOuter) (Q' := OutPost) (fun _ h => h)
      (fun s' h => by
        rcases h with ⟨res, hok, hfr, hml, hp⟩
        have hmV : (MiniExpr.var 4 : MiniExpr 7).memCost = 8 := rfl
        have h1 := isIrred_end_le (m / 2 + 1) m s0.mem.length
          (s0.mem.length + ((m / 2 + 1) * isIrredStepMem m + 160)) memBud 160 (8 + 4)
          le_rfl le_rfl rfl (by decide)
        rw [hmV, Nat.add_assoc] at hml
        exact ⟨res, hok, hfr, le_trans hml h1, hp⟩) le_rfl
      (miniStateOk_returnExpr (e := (.var 4 : MiniExpr 7)) (envOf := readEnv fp 7)
        (Δ := (m / 2 + 1) * isIrredStepMem m + 160) (args := [p, m]) (PostMem := PostMem) hMutB
        (fun s ⟨_, _, _, _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmV : (MiniExpr.var 4 : MiniExpr 7).memCost = 8 := rfl
          have hleMax := isIrred_end_le (m / 2 + 1) m s0.mem.length s.mem.length memBud 160 (8 + 12)
            le_rfl hf1.2.2 rfl (by decide)
          exact ⟨hf1, trivial, by rw [hmV]; exact le_trans hleMax hm⟩)
        (fun s s' ⟨_, _, _, _, hf1, _⟩ hfr hml => by
          rw [miniFrameOk_readEnv_eq hf1.1]; exact ⟨p, m, rfl, rfl⟩))
  have hSeq : MiniStateOk lib
      (seqMini (seqMini (okExpr.compile 0) (setLocalProg 0 4))
        (seqMini (seqMini ((MiniExpr.var 4 : MiniExpr 7).compile 0) (ifJzMini [] mainBranch))
          (seqMini ((MiniExpr.var 4 : MiniExpr 7).compile 0) freeFrameProg)))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0 0 0 0) vs cs 0 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      OutPost (41 + ((6 + branchTime) + 6)) :=
    miniStateOk_seq hSetOk0 (miniStateOk_seq hIfOuter hRet)
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 7 s0
      (fun j : Fin 7 => ([p, m] : List ℕ).getD j.1 0) vs cs 0 s ∧
    PreMem s.mem [p, m] ∧ s.mem.length + memBud ≤ cfg.maxMem
  let QExit : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 7) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [p, m] s'.mem res
  have hmm' : ms.mem.length + memBud ≤ cfg.maxMem := hmm
  have htmEq : timeFn [p, m] = isIrredTime m := rfl
  have hmono : MiniStateOk lib
      (seqMini (seqMini (okExpr.compile 0) (setLocalProg 0 4))
        (seqMini (seqMini ((MiniExpr.var 4 : MiniExpr 7).compile 0) (ifJzMini [] mainBranch))
          (seqMini ((MiniExpr.var 4 : MiniExpr 7).compile 0) freeFrameProg)))
      cfg dataBits witBits PEntry QExit (isIrredTime m) :=
    hSeq |> miniStateOk_mono (P' := PEntry) (Q' := QExit) (c' := isIrredTime m)
      (fun s ⟨hf, _, hm⟩ =>
        have hlen0 : s.mem.length = s0.mem.length :=
          le_antisymm (Nat.add_zero s0.mem.length ▸ hf.2.2) hf.2.1.1
        ⟨by rw [henv0] at hf; exact hf, by rw [← hlen0]; exact hm⟩)
      (fun s' h => h) (by have h := isIrred_total_time_le m; exact h)
  rw [← htmEq] at hmono
  exact hmono hext hc hrel hlen hpc ⟨hfi, ⟨p, m, rfl, hm2W, hpW⟩, hmm'⟩ hcont

/-! ### 12. `findIrredF2 (m)` -/

def findIrredStepMem (m : ℕ) : ℕ :=
  isIrredMem m + 200

def findIrredMem (m : ℕ) : ℕ :=
  (2 ^ m + 1) * findIrredStepMem m + 200

def findIrredStepTime (m : ℕ) : ℕ :=
  isIrredTime m + 100

def findIrredTime (m : ℕ) : ℕ :=
  100 + (2 ^ m + 1) * findIrredStepTime m

private theorem findIrred_add0 (a b m : ℕ) (h : a ≤ b + 68) :
    a ≤ b + (0 + 1) * findIrredStepMem m := by
  dsimp only [findIrredStepMem]; omega

private theorem findIrred_step_mem_le (tail m s0Len sLen memBud extra : ℕ)
    (ht : tail < 2 ^ m)
    (hs : sLen ≤ s0Len + ((tail + 1) * findIrredStepMem m + 40))
    (hex : 40 + extra ≤ findIrredStepMem m) (hbm : memBud = findIrredMem m) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : tail + 2 ≤ 2 ^ m + 1 := by omega
  have h2 : (tail + 1) * findIrredStepMem m + findIrredStepMem m ≤
      (2 ^ m + 1) * findIrredStepMem m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  rw [hbm]; dsimp only [findIrredMem]; omega

private theorem findIrred_call_mem (tail m s0Len sLen memBud : ℕ)
    (ht : tail < 2 ^ m)
    (hs : sLen ≤ s0Len + ((tail + 1) * findIrredStepMem m + 26))
    (hbm : memBud = findIrredMem m) :
    sLen + 26 + (7 + 4 + 14 * 2 + isIrredMem m) + 20 ≤ s0Len + memBud := by
  have h1 : tail + 2 ≤ 2 ^ m + 1 := by omega
  have h2 : (tail + 1) * findIrredStepMem m + findIrredStepMem m ≤
      (2 ^ m + 1) * findIrredStepMem m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  have h3 : 26 + 26 + (7 + 4 + 14 * 2 + isIrredMem m) + 20 ≤ findIrredStepMem m := by
    dsimp only [findIrredStepMem]; omega
  rw [hbm]; dsimp only [findIrredMem]; omega

private theorem findIrred_tail_mem_le (tail m s0Len sLen memBud a extra : ℕ)
    (ht : tail < 2 ^ m)
    (hs : sLen ≤ s0Len + ((tail + 1) * findIrredStepMem m + (isIrredMem m + a)))
    (hex : a + extra ≤ 200) (hbm : memBud = findIrredMem m) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : tail + 2 ≤ 2 ^ m + 1 := by omega
  have h2 : (tail + 1) * findIrredStepMem m + findIrredStepMem m ≤
      (2 ^ m + 1) * findIrredStepMem m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  have h3 : isIrredMem m + 200 = findIrredStepMem m := rfl
  rw [hbm]; dsimp only [findIrredMem]; omega

private theorem findIrred_tail_succ (tail m s0Len sLen a b : ℕ)
    (hs : sLen ≤ s0Len + ((tail + 1) * findIrredStepMem m + (isIrredMem m + a)) + b)
    (hab : a + b ≤ 200) :
    sLen ≤ s0Len + (tail + 2) * findIrredStepMem m := by
  have h3 : isIrredMem m + 200 = findIrredStepMem m := rfl
  rw [Nat.succ_mul (tail + 1)]; omega

private theorem findIrred_skip_mem (sLen s1Len s0Len a m : ℕ)
    (h1 : sLen ≤ s1Len + 8) (h2 : s1Len ≤ s0Len + (a + 18)) :
    sLen ≤ s0Len + (a + (isIrredMem m + 172)) := by
  omega

private theorem findIrred_end_le (k m s0Len sLen memBud d extra : ℕ)
    (hk : k ≤ 2 ^ m + 1) (hs : sLen ≤ s0Len + (k * findIrredStepMem m + d))
    (hbm : memBud = findIrredMem m) (hde : d + extra ≤ 200) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : k * findIrredStepMem m ≤ (2 ^ m + 1) * findIrredStepMem m :=
    Nat.mul_le_mul_right _ hk
  rw [hbm]; dsimp only [findIrredMem]; omega

private theorem findIrred_total_time_le (m : ℕ) :
    11 + (11 + (6 + (6 + ((2 ^ m + 1) * (9 + (findIrredStepTime m - 15) + 2) + 6)))) ≤
      findIrredTime m := by
  have h1 : (2 ^ m + 1) * (9 + (findIrredStepTime m - 15) + 2) ≤
      (2 ^ m + 1) * findIrredStepTime m := by
    apply Nat.mul_le_mul_left; dsimp only [findIrredStepTime]; omega
  dsimp only [findIrredTime]; omega

private theorem findIrred_find_hit (tail m : ℕ) (h : isIrredF2 (2 ^ m + tail) m = true)
    (hnone : (List.range tail).find? (fun t => isIrredF2 (2 ^ m + t) m) = none) :
    (List.range (tail + 1)).find? (fun t => isIrredF2 (2 ^ m + t) m) = some tail := by
  rw [List.range_succ, List.find?_append, hnone]; simp [h]

private theorem findIrred_find_miss (tail m : ℕ) (h : isIrredF2 (2 ^ m + tail) m = false)
    (hnone : (List.range tail).find? (fun t => isIrredF2 (2 ^ m + t) m) = none) :
    (List.range (tail + 1)).find? (fun t => isIrredF2 (2 ^ m + t) m) = none := by
  rw [List.range_succ, List.find?_append, hnone]; simp [h]

private theorem findIrred_find_keep (tail m t0 : ℕ)
    (hsome : (List.range tail).find? (fun t => isIrredF2 (2 ^ m + t) m) = some t0) :
    (List.range (tail + 1)).find? (fun t => isIrredF2 (2 ^ m + t) m) = some t0 := by
  rw [List.range_succ, List.find?_append, hsome]; rfl

/-- Lexicographically first monic irreducible degree-`m` polynomial over `F_2`.
Locals (`K = 6`): `0: m`, `1: lim`, `2: tail`, `3: found`, `4: ans`, `5: ok`. -/
def findIrredF2Code (isIrredOff : ℕ) : List MiniInstr :=
  let setHit : List MiniInstr :=
    seqMini
      (seqMini ((MiniExpr.bin .add (.var 1) (.var 2) : MiniExpr 6).compile 0) (setLocalProg 0 4))
      (seqMini ((MiniExpr.const 1 : MiniExpr 6).compile 0) (setLocalProg 0 3))
  let checkTail : List MiniInstr :=
    seqMini
      (seqMini (compileArgs 0 [(.bin .add (.var 1) (.var 2) : MiniExpr 6), .var 0])
        (seqMini [⟨.call, isIrredOff⟩] (setLocalProg 0 5)))
      (seqMini ((MiniExpr.var 5 : MiniExpr 6).compile 0) (ifJzMini [] setHit))
  let loopBody : List MiniInstr :=
    seqMini
      (seqMini ((MiniExpr.var 3 : MiniExpr 6).compile 0) (ifJzMini checkTail []))
      (seqMini ((MiniExpr.bin .add (.var 2) (.const 1) : MiniExpr 6).compile 0) (setLocalProg 0 2))
  seqMini (allocFrameProg 1 6)
    (seqMini
      (seqMini ((MiniExpr.bin .shl (.const 1) (.var 0) : MiniExpr 6).compile 0) (setLocalProg 0 1))
      (seqMini
        (seqMini ((MiniExpr.bin .add (.var 1) (.const 1) : MiniExpr 6).compile 0)
          (setLocalProg 0 4))
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 6).compile 0) (setLocalProg 0 2))
          (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 6).compile 0) (setLocalProg 0 3))
            (seqMini
              (whileMini ((MiniExpr.bin .lt (.var 2) (.var 1) : MiniExpr 6).compile 0) loopBody)
              (seqMini ((MiniExpr.var 4 : MiniExpr 6).compile 0) freeFrameProg))))))

theorem findIrredF2_execOk {lib : List MiniInstr} {xTwoPowOff gcdOff isIrredOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hIsIrred : MiniSubSpec (isIrredF2Code xTwoPowOff gcdOff) lib isIrredOff
      cfg dataBits witBits
      (fun _ args => ∃ p m, args = [p, m] ∧ 2 * m + 3 < cfg.W ∧ p < 2 ^ cfg.W)
      (fun _ args _ res => ∃ p m, args = [p, m] ∧
        res = [if isIrredF2 p m then 1 else 0])
      (fun args => 7 + 4 + 14 * 2 + isIrredMem (args.getD 1 0))
      (fun args => 2 + 6 * 2 + isIrredTime (args.getD 1 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (findIrredF2Code isIrredOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ m, args = [m] ∧ 2 * m + 3 < cfg.W) ∧
          s.mem.length + (6 + 4 + 14 * 1 + findIrredMem (args.getD 0 0)) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (6 + 4 + 14 * 1 + findIrredMem (args.getD 0 0)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ m, args = [m] ∧ res = [findIrredF2 m]))
        (fun _ => 2 + 6 * 1 + findIrredTime (args.getD 0 0)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args => ∃ m, args = [m] ∧ 2 * m + 3 < cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ m, args = [m] ∧ res = [findIrredF2 m]
  let memFn : List ℕ → ℕ := fun args => findIrredMem (args.getD 0 0)
  let timeFn : List ℕ → ℕ := fun args => findIrredTime (args.getD 0 0)
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 1) (K := 6)
    memFn timeFn (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, h, _⟩ => by rw [h]; rfl)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  rcases hpre with ⟨m, hargs, hm2W⟩
  subst hargs
  have hmW : m < cfg.W := by omega
  have hm1W : m + 1 < cfg.W := by omega
  have hpowMW : 2 ^ m < 2 ^ cfg.W := Nat.pow_lt_pow_right (by decide) hmW
  have hpowM1W : 2 ^ (m + 1) < 2 ^ cfg.W := Nat.pow_lt_pow_right (by decide) hm1W
  let memBud := findIrredMem m
  let envFn : ℕ → ℕ → ℕ → ℕ → ℕ → Fin 6 → ℕ := fun lim tail found ans ok j =>
    match j.1 with | 0 => m | 1 => lim | 2 => tail | 3 => found | 4 => ans | _ => ok
  have henv0 : (fun j : Fin 6 => ([m] : List ℕ).getD j.1 0) = envFn 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  have hev0 : envFn 0 0 0 0 0 0 = m := rfl
  have hSetLim : MiniStateOk lib
      (seqMini ((MiniExpr.bin .shl (.const 1) (.var 0) : MiniExpr 6).compile 0)
        (setLocalProg 0 1))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn 0 0 0 0 0) vs cs 0 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s => FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn (2 ^ m) 0 0 0 0) vs cs 22 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) 11 :=
    miniStateOk_setVar (i := (1 : Fin 6))
      (e := (.bin .shl (.const 1) (.var 0) : MiniExpr 6)) (envOf := readEnv fp 6)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have h1W : 1 < 2 ^ cfg.W :=
          lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
        have hsh : 1 <<< envFn 0 0 0 0 0 0 < 2 ^ cfg.W := by
          rw [hev0, Nat.shiftLeft_eq, Nat.one_mul]; exact hpowMW
        have hsafe : (MiniExpr.bin .shl (.const 1) (.var 0) : MiniExpr 6).safe cfg witBits s.mem
            (envFn 0 0 0 0 0) :=
          ⟨isMiniBinOp_shl, h1W, trivial, Or.inr hsh⟩
        have hmc : (MiniExpr.bin .shl (.const 1) (.var 0) : MiniExpr 6).memCost = 12 := rfl
        have hle0 : s.mem.length ≤ s0.mem.length + (0 * findIrredStepMem m + 0) := by
          rw [Nat.zero_mul, Nat.add_zero]; exact hf1.2.2
        have hle := findIrred_end_le 0 m s0.mem.length s.mem.length memBud 0 (12 + 14)
          (Nat.zero_le _) hle0 rfl (by decide)
        exact ⟨hf1, hsafe, by rw [hmc]; exact le_trans hle hm⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : (MiniExpr.bin .shl (.const 1) (.var 0) : MiniExpr 6).eval cfg witBits s.mem
            (envFn 0 0 0 0 0) = 2 ^ m := by
          change 1 <<< m = 2 ^ m; rw [Nat.shiftLeft_eq, Nat.one_mul]
        rw [hev] at hfi
        have hupd : Function.update (envFn 0 0 0 0 0) (1 : Fin 6) (2 ^ m) =
            envFn (2 ^ m) 0 0 0 0 := by funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : (MiniExpr.bin .shl (.const 1) (.var 0) : MiniExpr 6).memCost = 12 := rfl
        exact ⟨⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; exact h1⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hevLim1 : envFn (2 ^ m) 0 0 0 0 1 = 2 ^ m := rfl
  have hSetAns : MiniStateOk lib
      (seqMini ((MiniExpr.bin .add (.var 1) (.const 1) : MiniExpr 6).compile 0)
        (setLocalProg 0 4))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn (2 ^ m) 0 0 0 0) vs cs 22 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s => FrameInv cfg Mut dataBits witBits fp 6 s0
        (envFn (2 ^ m) 0 0 (2 ^ m + 1) 0) vs cs 44 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) 11 :=
    miniStateOk_setVar (i := (4 : Fin 6))
      (e := (.bin .add (.var 1) (.const 1) : MiniExpr 6)) (envOf := readEnv fp 6)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have h1W : 1 < 2 ^ cfg.W :=
          lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
        have hm2W' : m + 2 ≤ cfg.W := by omega
        have h2m1 : envFn (2 ^ m) 0 0 0 0 1 + 1 < 2 ^ cfg.W := by
          rw [hevLim1]
          have hle : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
            rw [pow_succ, Nat.mul_two]; exact Nat.add_le_add_left Nat.one_le_two_pow _
          exact lt_of_le_of_lt hle (lt_of_lt_of_le
            (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
            (Nat.pow_le_pow_right (by decide) hm2W'))
        have hsafe : (MiniExpr.bin .add (.var 1) (.const 1) : MiniExpr 6).safe cfg witBits s.mem
            (envFn (2 ^ m) 0 0 0 0) :=
          ⟨isMiniBinOp_add, trivial, h1W, h2m1⟩
        have hmc : (MiniExpr.bin .add (.var 1) (.const 1) : MiniExpr 6).memCost = 12 := rfl
        have hle0 : s.mem.length ≤ s0.mem.length + (0 * findIrredStepMem m + 22) := by
          rw [Nat.zero_mul, Nat.zero_add]; exact hf1.2.2
        have hle := findIrred_end_le 0 m s0.mem.length s.mem.length memBud 22 (12 + 14)
          (Nat.zero_le _) hle0 rfl (by decide)
        exact ⟨hf1, hsafe, by rw [hmc]; exact le_trans hle hm⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : (MiniExpr.bin .add (.var 1) (.const 1) : MiniExpr 6).eval cfg witBits s.mem
            (envFn (2 ^ m) 0 0 0 0) = 2 ^ m + 1 := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn (2 ^ m) 0 0 0 0) (4 : Fin 6) (2 ^ m + 1) =
            envFn (2 ^ m) 0 0 (2 ^ m + 1) 0 := by funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : (MiniExpr.bin .add (.var 1) (.const 1) : MiniExpr 6).memCost = 12 := rfl
        exact ⟨⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; omega⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hSetTail : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 6).compile 0) (setLocalProg 0 2))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 6 s0
        (envFn (2 ^ m) 0 0 (2 ^ m + 1) 0) vs cs 44 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s => FrameInv cfg Mut dataBits witBits fp 6 s0
        (envFn (2 ^ m) 0 0 (2 ^ m + 1) 0) vs cs 56 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) 6 :=
    miniStateOk_setVar (i := (2 : Fin 6)) (e := (.const 0 : MiniExpr 6)) (envOf := readEnv fp 6)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 0 : MiniExpr 6).memCost = 2 := rfl
        have hle0 : s.mem.length ≤ s0.mem.length + (0 * findIrredStepMem m + 44) := by
          rw [Nat.zero_mul, Nat.zero_add]; exact hf1.2.2
        have hle := findIrred_end_le 0 m s0.mem.length s.mem.length memBud 44 (2 + 14)
          (Nat.zero_le _) hle0 rfl (by decide)
        exact ⟨hf1, Nat.two_pow_pos _, by rw [hmc]; exact le_trans hle hm⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : (MiniExpr.const 0 : MiniExpr 6).eval cfg witBits s.mem
            (envFn (2 ^ m) 0 0 (2 ^ m + 1) 0) = 0 := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn (2 ^ m) 0 0 (2 ^ m + 1) 0) (2 : Fin 6) 0 =
            envFn (2 ^ m) 0 0 (2 ^ m + 1) 0 := by funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : (MiniExpr.const 0 : MiniExpr 6).memCost = 2 := rfl
        exact ⟨⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; omega⟩, hm⟩)
  have hSetFound : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 6).compile 0) (setLocalProg 0 3))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 6 s0
        (envFn (2 ^ m) 0 0 (2 ^ m + 1) 0) vs cs 56 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s => FrameInv cfg Mut dataBits witBits fp 6 s0
        (envFn (2 ^ m) 0 0 (2 ^ m + 1) 0) vs cs 68 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) 6 :=
    miniStateOk_setVar (i := (3 : Fin 6)) (e := (.const 0 : MiniExpr 6)) (envOf := readEnv fp 6)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 0 : MiniExpr 6).memCost = 2 := rfl
        have hle0 : s.mem.length ≤ s0.mem.length + (0 * findIrredStepMem m + 56) := by
          rw [Nat.zero_mul, Nat.zero_add]; exact hf1.2.2
        have hle := findIrred_end_le 0 m s0.mem.length s.mem.length memBud 56 (2 + 14)
          (Nat.zero_le _) hle0 rfl (by decide)
        exact ⟨hf1, Nat.two_pow_pos _, by rw [hmc]; exact le_trans hle hm⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : (MiniExpr.const 0 : MiniExpr 6).eval cfg witBits s.mem
            (envFn (2 ^ m) 0 0 (2 ^ m + 1) 0) = 0 := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn (2 ^ m) 0 0 (2 ^ m + 1) 0) (3 : Fin 6) 0 =
            envFn (2 ^ m) 0 0 (2 ^ m + 1) 0 := by funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : (MiniExpr.const 0 : MiniExpr 6).memCost = 2 := rfl
        exact ⟨⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; omega⟩, hm⟩)
  let hitFn : ℕ → Option ℕ := fun tail => (List.range tail).find? fun t => isIrredF2 (2 ^ m + t) m
  let invRel : ℕ → ℕ → ℕ → Prop := fun tail found ans =>
    (hitFn tail = none → found = 0 ∧ ans = 2 ^ m + 1) ∧
    (∀ t, hitFn tail = some t → found = 1 ∧ ans = 2 ^ m + t)
  let InInv : MiniState → Prop := fun s =>
    ∃ tail found ans ok, tail ≤ 2 ^ m ∧ invRel tail found ans ∧
      FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn (2 ^ m) tail found ans ok) vs cs
        ((tail + 1) * findIrredStepMem m) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let InBodyPreAt : ℕ → ℕ → ℕ → ℕ → MiniState → Prop := fun tail found ans ok s =>
    tail < 2 ^ m ∧ invRel tail found ans ∧
      FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn (2 ^ m) tail found ans ok) vs cs
        ((tail + 1) * findIrredStepMem m + 18) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let InBodyPre : MiniState → Prop := fun s => ∃ tail found ans ok, InBodyPreAt tail found ans ok s
  let InPost : MiniState → Prop := fun s =>
    ∃ found ans ok, invRel (2 ^ m) found ans ∧
      FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn (2 ^ m) (2 ^ m) found ans ok) vs cs
        ((2 ^ m + 1) * findIrredStepMem m + 18) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let InVar : MiniState → ℕ := fun s => 2 ^ m - readEnv fp 6 s (2 : Fin 6)
  let setHit : List MiniInstr :=
    seqMini
      (seqMini ((MiniExpr.bin .add (.var 1) (.var 2) : MiniExpr 6).compile 0) (setLocalProg 0 4))
      (seqMini ((MiniExpr.const 1 : MiniExpr 6).compile 0) (setLocalProg 0 3))
  let checkTail : List MiniInstr :=
    seqMini
      (seqMini (compileArgs 0 [(.bin .add (.var 1) (.var 2) : MiniExpr 6), .var 0])
        (seqMini [⟨.call, isIrredOff⟩] (setLocalProg 0 5)))
      (seqMini ((MiniExpr.var 5 : MiniExpr 6).compile 0) (ifJzMini [] setHit))
  let loopBody : List MiniInstr :=
    seqMini
      (seqMini ((MiniExpr.var 3 : MiniExpr 6).compile 0) (ifJzMini checkTail []))
      (seqMini ((MiniExpr.bin .add (.var 2) (.const 1) : MiniExpr 6).compile 0) (setLocalProg 0 2))
  have hInBody : MiniExecBlockOk lib loopBody cfg dataBits witBits
      InBodyPre (fun sc s' => InInv s' ∧ InVar s' < InVar sc)
      (fun _ => findIrredStepTime m - 15) := by
    intro cB heB offB msB bB remB hcB hrelB hlenB hpcB
      ⟨tail, found, ans, ok0, hlt, hrel0, hfB0, hmB0⟩ hcB0
    have hvar0 : InVar msB = 2 ^ m - tail := by
      dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfB0.1]; rfl
    let var3E : MiniExpr 6 := .var 3
    let MidBranch : MiniState → Prop := fun s =>
      ∃ found1 ans1 ok1, invRel (tail + 1) found1 ans1 ∧
        FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn (2 ^ m) tail found1 ans1 ok1) vs cs
          ((tail + 1) * findIrredStepMem m + (isIrredMem m + 172)) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    let CheckPre : MiniState → Prop := fun s =>
      ∃ s1, InBodyPreAt tail found ans ok0 s1 ∧
        var3E.eval cfg witBits s1.mem (readEnv fp 6 s1) = 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp 6 (readEnv fp 6 s1) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + var3E.memCost
    let okBit := if isIrredF2 (2 ^ m + tail) m then 1 else 0
    let MidCall : MiniState → Prop := fun s =>
      hitFn tail = none ∧
      FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn (2 ^ m) tail found ans okBit) vs cs
        ((tail + 1) * findIrredStepMem m + (isIrredMem m + 114)) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    let argEs : List (MiniExpr 6) := [.bin .add (.var 1) (.var 2), .var 0]
    have hCall : MiniStateOk lib
        (seqMini (compileArgs 0 argEs) (seqMini [⟨.call, isIrredOff⟩] (setLocalProg 0 5)))
        cfg dataBits witBits CheckPre MidCall (20 + isIrredTime m + 14) :=
      miniStateOk_callSet hIsIrred
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, h⟩ => by rw [h]; rfl)
        (i := (5 : Fin 6)) (argEs := argEs) (envOf := readEnv fp 6)
        (maxExtra := 7 + 4 + 14 * 2 + isIrredMem m)
        (maxTime := 2 + 6 * 2 + isIrredTime m)
        (fun s ⟨s1, ⟨ht1, hrl1, hf1, hm⟩, hcz, hfs, hfr, hml⟩ => by
          have henv1 : readEnv fp 6 s1 = envFn (2 ^ m) tail found ans ok0 :=
            miniFrameOk_readEnv_eq hf1.1
          have henv : readEnv fp 6 s = envFn (2 ^ m) tail found ans ok0 :=
            (miniFrameOk_readEnv_eq hfs).trans henv1
          rw [henv]
          have hf0z : found = 0 := by
            rw [henv1] at hcz; exact hcz
          have hnone : hitFn tail = none := by
            by_contra hne
            cases hOpt : hitFn tail with
            | none => exact hne hOpt
            | some t =>
              have h1 := (hrl1.2 t hOpt).1
              rw [hf0z] at h1; cases h1
          have hevA : evalArgs cfg witBits s.mem (envFn (2 ^ m) tail found ans ok0) argEs =
              [2 ^ m + tail, m] := rfl
          have haddW : envFn (2 ^ m) tail found ans ok0 1 +
              envFn (2 ^ m) tail found ans ok0 2 < 2 ^ cfg.W := by
            change 2 ^ m + tail < 2 ^ cfg.W
            exact lt_trans (by omega : 2 ^ m + tail < 2 ^ (m + 1)) hpowM1W
          have has : argsSafe cfg witBits s.mem (envFn (2 ^ m) tail found ans ok0) argEs :=
            ⟨⟨isMiniBinOp_add, trivial, trivial, haddW⟩, trivial, trivial⟩
          have hmcV : var3E.memCost = 8 := rfl
          have hmcA : argsMemCost argEs = 26 := rfl
          have hsLen : s.mem.length ≤ s0.mem.length + ((tail + 1) * findIrredStepMem m + 26) := by
            have := hf1.2.2; rw [hmcV] at hml; omega
          have hpreMem := findIrred_call_mem tail m s0.mem.length s.mem.length memBud ht1
            hsLen rfl
          have hfAll : FrameInv cfg Mut dataBits witBits fp 6 s0 (readEnv fp 6 s) vs cs
              ((tail + 1) * findIrredStepMem m + 26) s :=
            ⟨by rw [miniFrameOk_readEnv_eq hfs]; exact hfs,
             memFrame_false_to_frameMut hf1.2.1 hfr, hsLen⟩
          rw [henv] at hfAll
          refine ⟨hfAll, has, ?_, ?_, ?_, ?_⟩
          · rw [hevA]; refine ⟨2 ^ m + tail, m, rfl, hm2W, ?_⟩
            exact lt_trans (by omega : 2 ^ m + tail < 2 ^ (m + 1)) hpowM1W
          · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
          · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
          · rw [hevA, hmcA]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_trans hpreMem hm)
        (fun s s' rv ⟨s1, ⟨ht1, hrl1, hf1, hm⟩, hcz, hfs, hfr, hml⟩ hf' _ hp' => by
          have henv1 : readEnv fp 6 s1 = envFn (2 ^ m) tail found ans ok0 :=
            miniFrameOk_readEnv_eq hf1.1
          have henv : readEnv fp 6 s = envFn (2 ^ m) tail found ans ok0 :=
            (miniFrameOk_readEnv_eq hfs).trans henv1
          rw [henv] at hf' hp'
          have hf0z : found = 0 := by rw [henv1] at hcz; exact hcz
          have hnone : hitFn tail = none := by
            by_contra hne
            cases hOpt : hitFn tail with
            | none => exact hne hOpt
            | some t =>
              have h1 := (hrl1.2 t hOpt).1
              rw [hf0z] at h1; cases h1
          rcases hp' with ⟨p', m', hargsEq, hresEq⟩
          have hargsEq' : [2 ^ m + tail, m] = [p', m'] := hargsEq
          obtain ⟨hpEq, hmEq⟩ := list2_eq_inj hargsEq'
          subst hpEq; subst hmEq
          have hrv : rv = okBit := by
            have hhd := congrArg List.head? hresEq
            change some rv = some okBit at hhd; simpa using hhd
          subst hrv
          have hupd : Function.update (envFn (2 ^ m) tail found ans ok0) (5 : Fin 6) okBit =
              envFn (2 ^ m) tail found ans okBit := by funext j; fin_cases j <;> rfl
          rw [hupd] at hf'
          have hmcA : argsMemCost argEs = 26 := rfl
          have hs' : s'.mem.length ≤
              s0.mem.length + ((tail + 1) * findIrredStepMem m + (isIrredMem m + 114)) := by
            have h1 := hf'.2.2; rw [hmcA] at h1
            set R := (tail + 1) * findIrredStepMem m
            set I := isIrredMem m
            omega
          exact ⟨hnone, ⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have : argsTimeCost argEs = 13 := rfl; omega)
    let var5E : MiniExpr 6 := .var 5
    have hSkipHit : MiniStateOk lib [] cfg dataBits witBits
        (fun s => ∃ s1, MidCall s1 ∧ var5E.eval cfg witBits s1.mem (readEnv fp 6 s1) = 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 6 (readEnv fp 6 s1) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + var5E.memCost)
        MidBranch 0 :=
      miniStateOk_mono
        (fun s ⟨s1, ⟨hnone, hf1, hm⟩, hcz, hfs, hfr, hml⟩ => by
          have henv1 : readEnv fp 6 s1 = envFn (2 ^ m) tail found ans okBit :=
            miniFrameOk_readEnv_eq hf1.1
          have hokZ : okBit = 0 := by rw [henv1] at hcz; exact hcz
          have hirrFalse : isIrredF2 (2 ^ m + tail) m = false := by
            dsimp only [okBit] at hokZ
            by_cases h : isIrredF2 (2 ^ m + tail) m
            · rw [if_pos h] at hokZ; cases hokZ
            · exact Bool.eq_false_iff.mpr h
          have hnone' : hitFn (tail + 1) = none := findIrred_find_miss tail m hirrFalse hnone
          have hrl0' : invRel (tail + 1) found ans := by
            refine ⟨fun _ => hrel0.1 hnone, fun t ht => by rw [hnone'] at ht; cases ht⟩
          have hmc : var5E.memCost = 8 := rfl
          have hle : s.mem.length ≤ s0.mem.length +
              ((tail + 1) * findIrredStepMem m + (isIrredMem m + 172)) := by
            have := hf1.2.2; rw [hmc] at hml; omega
          refine ⟨found, ans, okBit, hrl0', ⟨?_, memFrame_false_to_frameMut hf1.2.1 hfr, hle⟩, hm⟩
          rw [henv1] at hfs; exact hfs)
        (fun _ h => h) le_rfl (miniStateOk_nil (lib := lib))
    let PreHit : MiniState → Prop := fun s =>
      hitFn tail = none ∧ isIrredF2 (2 ^ m + tail) m = true ∧
      FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn (2 ^ m) tail found ans okBit) vs cs
        ((tail + 1) * findIrredStepMem m + (isIrredMem m + 122)) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    let MidHitA : MiniState → Prop := fun s =>
      hitFn tail = none ∧ isIrredF2 (2 ^ m + tail) m = true ∧
      FrameInv cfg Mut dataBits witBits fp 6 s0
        (envFn (2 ^ m) tail found (2 ^ m + tail) okBit) vs cs
        ((tail + 1) * findIrredStepMem m + (isIrredMem m + 154)) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hA : MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 1) (.var 2) : MiniExpr 6).compile 0)
          (setLocalProg 0 4))
        cfg dataBits witBits PreHit MidHitA 14 :=
      miniStateOk_setVar (i := (4 : Fin 6))
        (e := (.bin .add (.var 1) (.var 2) : MiniExpr 6)) (envOf := readEnv fp 6)
        (fun s ⟨_, _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have haddW : envFn (2 ^ m) tail found ans okBit 1 +
              envFn (2 ^ m) tail found ans okBit 2 < 2 ^ cfg.W := by
            change 2 ^ m + tail < 2 ^ cfg.W
            exact lt_trans (by omega : 2 ^ m + tail < 2 ^ (m + 1)) hpowM1W
          have hsafe : (MiniExpr.bin .add (.var 1) (.var 2) : MiniExpr 6).safe cfg witBits s.mem
              (envFn (2 ^ m) tail found ans okBit) :=
            ⟨isMiniBinOp_add, trivial, trivial, haddW⟩
          have hmc : (MiniExpr.bin .add (.var 1) (.var 2) : MiniExpr 6).memCost = 18 := rfl
          have hle := findIrred_tail_mem_le tail m s0.mem.length s.mem.length memBud 122 (18 + 14)
            hlt hf1.2.2 (by decide) rfl
          exact ⟨hf1, hsafe, by rw [hmc]; exact le_trans hle hm⟩)
        (fun s s' ⟨hnone, hirr, hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.bin .add (.var 1) (.var 2) : MiniExpr 6).eval cfg witBits s.mem
              (envFn (2 ^ m) tail found ans okBit) = 2 ^ m + tail := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn (2 ^ m) tail found ans okBit) (4 : Fin 6)
              (2 ^ m + tail) = envFn (2 ^ m) tail found (2 ^ m + tail) okBit := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : (MiniExpr.bin .add (.var 1) (.var 2) : MiniExpr 6).memCost = 18 := rfl
          have hs' : s'.mem.length ≤
              s0.mem.length + ((tail + 1) * findIrredStepMem m + (isIrredMem m + 154)) := by
            have h1 := hfi.2.2; rw [hmc] at h1; omega
          exact ⟨hnone, hirr, ⟨hfi.1, hfi.2.1, hs'⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have : (MiniExpr.bin .add (.var 1) (.var 2) : MiniExpr 6).timeCost = 9 := rfl; omega)
    have hB : MiniStateOk lib
        (seqMini ((MiniExpr.const 1 : MiniExpr 6).compile 0) (setLocalProg 0 3))
        cfg dataBits witBits MidHitA MidBranch 6 :=
      miniStateOk_setVar (i := (3 : Fin 6))
        (e := (.const 1 : MiniExpr 6)) (envOf := readEnv fp 6)
        (fun s ⟨_, _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmc : (MiniExpr.const 1 : MiniExpr 6).memCost = 2 := rfl
          have hle := findIrred_tail_mem_le tail m s0.mem.length s.mem.length memBud 154 (2 + 14)
            hlt hf1.2.2 (by decide) rfl
          exact ⟨hf1, lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5),
            by rw [hmc]; exact le_trans hle hm⟩)
        (fun s s' ⟨hnone, hirr, hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.const 1 : MiniExpr 6).eval cfg witBits s.mem
              (envFn (2 ^ m) tail found (2 ^ m + tail) okBit) = 1 := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn (2 ^ m) tail found (2 ^ m + tail) okBit) (3 : Fin 6)
              1 = envFn (2 ^ m) tail 1 (2 ^ m + tail) okBit := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hhit' : hitFn (tail + 1) = some tail := findIrred_find_hit tail m hirr hnone
          have hrl' : invRel (tail + 1) 1 (2 ^ m + tail) :=
            ⟨(fun hn => by rw [hhit'] at hn; cases hn),
             (fun t ht => by rw [hhit'] at ht; cases ht; exact ⟨rfl, rfl⟩)⟩
          have hmc : (MiniExpr.const 1 : MiniExpr 6).memCost = 2 := rfl
          have hs' : s'.mem.length ≤
              s0.mem.length + ((tail + 1) * findIrredStepMem m + (isIrredMem m + 172)) := by
            have h1 := hfi.2.2; rw [hmc] at h1; omega
          exact ⟨1, 2 ^ m + tail, okBit, hrl', ⟨hfi.1, hfi.2.1, hs'⟩, hm⟩)
    have hSetHit : MiniStateOk lib setHit cfg dataBits witBits
        (fun s => ∃ s1, MidCall s1 ∧ var5E.eval cfg witBits s1.mem (readEnv fp 6 s1) ≠ 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 6 (readEnv fp 6 s1) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + var5E.memCost)
        MidBranch 20 :=
      (miniStateOk_seq hA hB) |> miniStateOk_mono
        (P' := fun s => ∃ s1, MidCall s1 ∧ var5E.eval cfg witBits s1.mem (readEnv fp 6 s1) ≠ 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 6 (readEnv fp 6 s1) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + var5E.memCost)
        (Q' := MidBranch) (c' := 20)
        (fun s ⟨s1, ⟨hnone, hf1, hm⟩, hcnz, hfs, hfr, hml⟩ => by
          have henv1 : readEnv fp 6 s1 = envFn (2 ^ m) tail found ans okBit :=
            miniFrameOk_readEnv_eq hf1.1
          have hokOne : okBit = 1 := by
            rw [henv1] at hcnz; dsimp only [okBit] at hcnz ⊢
            by_cases h : isIrredF2 (2 ^ m + tail) m
            · exact if_pos h
            · rw [if_neg h] at hcnz; exact absurd rfl hcnz
          have hirrTrue : isIrredF2 (2 ^ m + tail) m = true := by
            dsimp only [okBit] at hokOne
            by_contra hnot; rw [if_neg hnot] at hokOne; cases hokOne
          have hmc : var5E.memCost = 8 := rfl
          have hle : s.mem.length ≤ s0.mem.length +
              ((tail + 1) * findIrredStepMem m + (isIrredMem m + 122)) := by
            have := hf1.2.2; rw [hmc] at hml; omega
          refine ⟨hnone, hirrTrue, ⟨?_, memFrame_false_to_frameMut hf1.2.1 hfr, hle⟩, hm⟩
          rw [henv1] at hfs; exact hfs)
        (fun _ h => h) (by decide)
    have hIfHit : MiniStateOk lib (seqMini (var5E.compile 0) (ifJzMini [] setHit))
        cfg dataBits witBits MidCall MidBranch 26 :=
      miniStateOk_ifExpr (readEnv fp 6) var5E vs cs
        (fun s ⟨_, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmc : var5E.memCost = 8 := rfl
          have hle := findIrred_tail_mem_le tail m s0.mem.length s.mem.length memBud 114 (8 + 12)
            hlt hf1.2.2 (by decide) rfl
          exact ⟨hf1.1, trivial, by rw [hmc]; exact le_trans hle hm⟩)
        hSkipHit hSetHit
        (fun s ⟨_, _, _, _, hf1, hm⟩ => ⟨hf1.1.1.hLen,
          le_trans (findIrred_tail_mem_le tail m s0.mem.length s.mem.length memBud 172 4
            hlt hf1.2.2 (by decide) rfl) hm⟩)
        (fun s pc' ⟨f1, a1, o1, hrl1, hf1, hm⟩ => ⟨f1, a1, o1, hrl1, frameInv_with_pc pc' hf1, hm⟩)
      |> miniStateOk_mono (P' := MidCall) (Q' := MidBranch) (c' := 26)
        (fun _ h => h) (fun _ h => h)
        (by have htc : var5E.timeCost = 4 := rfl; rw [htc, Nat.zero_max])
    have hCheckSeq : MiniStateOk lib checkTail cfg dataBits witBits CheckPre MidBranch
        (isIrredTime m + 60) :=
      miniStateOk_seq hCall hIfHit
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
    have hSkipTail : MiniStateOk lib [] cfg dataBits witBits
        (fun s => ∃ s1, InBodyPreAt tail found ans ok0 s1 ∧
          var3E.eval cfg witBits s1.mem (readEnv fp 6 s1) ≠ 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 6 (readEnv fp 6 s1) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + var3E.memCost)
        MidBranch 0 :=
      miniStateOk_mono
        (fun s ⟨s1, ⟨_, hrl1, hf1, hm⟩, hcnz, hfs, hfr, hml⟩ => by
          have henv1 : readEnv fp 6 s1 = envFn (2 ^ m) tail found ans ok0 :=
            miniFrameOk_readEnv_eq hf1.1
          have hfnz : found ≠ 0 := by rw [henv1] at hcnz; exact hcnz
          have hsome : ∃ t0, hitFn tail = some t0 := by
            cases hOpt : hitFn tail with
            | none => exact absurd (hrl1.1 hOpt).1 hfnz
            | some t0 => exact ⟨t0, rfl⟩
          rcases hsome with ⟨t0, ht0⟩
          have ht0' : hitFn (tail + 1) = some t0 := findIrred_find_keep tail m t0 ht0
          have hrl' : invRel (tail + 1) found ans := by
            refine ⟨(fun hn => by rw [ht0'] at hn; cases hn), fun t ht => ?_⟩
            rw [ht0'] at ht; cases ht; exact hrl1.2 t0 ht0
          have hmc : var3E.memCost = 8 := rfl
          have hle := findIrred_skip_mem s.mem.length s1.mem.length s0.mem.length
            ((tail + 1) * findIrredStepMem m) m (by rw [← hmc]; exact hml) hf1.2.2
          refine ⟨found, ans, ok0, hrl', ⟨?_, memFrame_false_to_frameMut hf1.2.1 hfr, hle⟩, hm⟩
          rw [henv1] at hfs; exact hfs)
        (fun _ h => h) le_rfl (miniStateOk_nil (lib := lib))
    have hIfBranch : MiniStateOk lib (seqMini (var3E.compile 0) (ifJzMini checkTail []))
        cfg dataBits witBits (InBodyPreAt tail found ans ok0) MidBranch (isIrredTime m + 66) :=
      miniStateOk_ifExpr (readEnv fp 6) var3E vs cs
        (fun s ⟨_, _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmc : var3E.memCost = 8 := rfl
          have hle := findIrred_step_mem_le tail m s0.mem.length s.mem.length memBud (8 + 12)
            hlt (le_trans hf1.2.2 (Nat.add_le_add_left (by decide : 18 ≤ 40) _))
            (by dsimp only [findIrredStepMem]; omega) rfl
          exact ⟨hf1.1, trivial, by rw [hmc]; exact le_trans hle hm⟩)
        hCheckSeq hSkipTail
        (fun s ⟨_, _, _, _, hf1, hm⟩ => ⟨hf1.1.1.hLen,
          le_trans (findIrred_tail_mem_le tail m s0.mem.length s.mem.length memBud 172 4
            hlt hf1.2.2 (by decide) rfl) hm⟩)
        (fun s pc' ⟨f1, a1, o1, hrl1, hf1, hm⟩ => ⟨f1, a1, o1, hrl1, frameInv_with_pc pc' hf1, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have htc : var3E.timeCost = 4 := rfl
            rw [htc, Nat.max_zero]
            set T := isIrredTime m
            omega)
    have hIncTail : MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 2) (.const 1) : MiniExpr 6).compile 0)
          (setLocalProg 0 2))
        cfg dataBits witBits MidBranch (fun s' => InInv s' ∧ InVar s' < 2 ^ m - tail) 11 :=
      miniStateOk_setVar (i := (2 : Fin 6))
        (e := (.bin .add (.var 2) (.const 1) : MiniExpr 6)) (envOf := readEnv fp 6)
        (fun s ⟨f1, a1, o1, _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have h1W : 1 < 2 ^ cfg.W :=
            lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
          have htW : envFn (2 ^ m) tail f1 a1 o1 2 + 1 < 2 ^ cfg.W := by
            change tail + 1 < 2 ^ cfg.W
            exact lt_of_le_of_lt (by omega : tail + 1 ≤ 2 ^ m) hpowMW
          have hsafe : (MiniExpr.bin .add (.var 2) (.const 1) : MiniExpr 6).safe cfg witBits s.mem
              (envFn (2 ^ m) tail f1 a1 o1) :=
            ⟨isMiniBinOp_add, trivial, h1W, htW⟩
          have hmc : (MiniExpr.bin .add (.var 2) (.const 1) : MiniExpr 6).memCost = 12 := rfl
          have hle := findIrred_tail_mem_le tail m s0.mem.length s.mem.length memBud 172 (12 + 14)
            hlt hf1.2.2 (by decide) rfl
          exact ⟨hf1, hsafe, by rw [hmc]; exact le_trans hle hm⟩)
        (fun s s' ⟨f1, a1, o1, hrl1, hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.bin .add (.var 2) (.const 1) : MiniExpr 6).eval cfg witBits s.mem
              (envFn (2 ^ m) tail f1 a1 o1) = tail + 1 := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn (2 ^ m) tail f1 a1 o1) (2 : Fin 6) (tail + 1) =
              envFn (2 ^ m) (tail + 1) f1 a1 o1 := by funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : (MiniExpr.bin .add (.var 2) (.const 1) : MiniExpr 6).memCost = 12 := rfl
          have hml' := findIrred_tail_succ tail m s0.mem.length s'.mem.length 172 (12 + 10)
            (by have h1 := hfi.2.2; rw [hmc] at h1; exact h1) (by decide)
          have hinv' : InInv s' := ⟨tail + 1, f1, a1, o1, hlt, hrl1, ⟨hfi.1, hfi.2.1, hml'⟩, hm⟩
          have hvar' : InVar s' = 2 ^ m - (tail + 1) := by
            dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
          exact ⟨hinv', by rw [hvar']; omega⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    have hBodySeq : MiniStateOk lib loopBody cfg dataBits witBits
        (InBodyPreAt tail found ans ok0) (fun s' => InInv s' ∧ InVar s' < 2 ^ m - tail)
        (isIrredTime m + 77) :=
      miniStateOk_seq hIfBranch hIncTail
    exact miniStateOk_mono (P' := InBodyPreAt tail found ans ok0)
      (Q' := fun s' => InInv s' ∧ InVar s' < InVar msB) (c' := findIrredStepTime m - 15)
      (fun _ h => h) (fun _ ⟨hi, hv⟩ => ⟨hi, by rw [hvar0]; exact hv⟩)
      (by dsimp only [findIrredStepTime]; omega)
      hBodySeq heB hcB hrelB hlenB hpcB ⟨hlt, hrel0, hfB0, hmB0⟩ hcB0
  let condLt : MiniExpr 6 := .bin .lt (.var 2) (.var 1)
  have hInWhile : MiniExecBlockOk lib (whileMini (condLt.compile 0) loopBody) cfg dataBits witBits
      InInv (fun _ s' => InPost s')
      (fun s => (InVar s + 1) * (condLt.timeCost + (findIrredStepTime m - 15) + 2)) :=
    miniStateOk_whileExpr InInv InBodyPre InPost InVar (readEnv fp 6) condLt
      (findIrredStepTime m - 15) vs cs
      (fun s ⟨tail, found, ans, ok0, hle, _, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : condLt.safe cfg witBits s.mem (envFn (2 ^ m) tail found ans ok0) := by
          dsimp only [condLt, MiniExpr.safe, MiniBinSafe]
          exact ⟨isMiniBinOp_lt, trivial, trivial, trivial⟩
        have hmc : condLt.memCost = 18 := rfl
        have hleMax := findIrred_end_le (tail + 1) m s0.mem.length s.mem.length memBud 0 (18 + 12)
          (Nat.succ_le_succ hle) (by rw [Nat.add_zero]; exact hf1.2.2) rfl (by decide)
        exact ⟨hf1.1, hsafe, by rw [hmc]; exact le_trans hleMax hm⟩)
      hInBody
      (fun s s1 ⟨tail, found, ans, ok0, hle, hrl, hf1, hm⟩ hfr hml hf1' hcz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz
        have hev : condLt.eval cfg witBits s.mem (envFn (2 ^ m) tail found ans ok0) =
            if tail < 2 ^ m then 1 else 0 := rfl
        rw [hev] at hcz
        have heqT : tail = 2 ^ m := by
          by_contra hne
          have hlt : tail < 2 ^ m := lt_of_le_of_ne hle hne
          rw [if_pos hlt] at hcz; cases hcz
        subst heqT
        have hmc : condLt.memCost = 18 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + ((2 ^ m + 1) * findIrredStepMem m + 18) := by
          have h1 : s1.mem.length ≤ s.mem.length + 18 := by rw [← hmc]; exact hml
          have h2 : s.mem.length + 18 ≤ s0.mem.length + ((2 ^ m + 1) * findIrredStepMem m + 18) :=
            Nat.add_le_add_right hf1.2.2 18
          exact le_trans h1 h2
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        exact ⟨found, ans, ok0, hrl, ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩)
      (fun s s1 ⟨tail, found, ans, ok0, hle, hrl, hf1, hm⟩ hfr hml hf1' hcnz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
        have hev : condLt.eval cfg witBits s.mem (envFn (2 ^ m) tail found ans ok0) =
            if tail < 2 ^ m then 1 else 0 := rfl
        rw [hev] at hcnz
        have hlt : tail < 2 ^ m := by
          by_cases h : tail < 2 ^ m
          · exact h
          · rw [if_neg h] at hcnz; contradiction
        have hmc : condLt.memCost = 18 := rfl
        have hml1 : s1.mem.length ≤
            s0.mem.length + ((tail + 1) * findIrredStepMem m + 18) := by
          have h1 : s1.mem.length ≤ s.mem.length + 18 := by rw [← hmc]; exact hml
          have h2 : s.mem.length + 18 ≤
              s0.mem.length + ((tail + 1) * findIrredStepMem m + 18) :=
            Nat.add_le_add_right hf1.2.2 18
          exact le_trans h1 h2
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        have hvar1 : InVar s1 = 2 ^ m - tail := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1']; rfl
        have hvars : InVar s = 2 ^ m - tail := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        exact ⟨⟨tail, found, ans, ok0, hlt, hrl,
          ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩,
          by rw [hvar1, hvars]⟩)
      (fun _ s' _ hinv => by
        rcases hinv with ⟨tail, _, _, _, hle, _, hf1, hm⟩
        exact ⟨hf1.1.1.hLen,
          le_trans (findIrred_end_le (tail + 1) m s0.mem.length s'.mem.length memBud 0 4
            (Nat.succ_le_succ hle) (by rw [Nat.add_zero]; exact hf1.2.2) rfl (by decide)) hm⟩)
      (fun s p ⟨tail, found, ans, ok0, hlt, hrl, hf1, hm⟩ =>
        ⟨tail, found, ans, ok0, hlt, hrl, frameInv_with_pc p hf1, hm⟩)
      (fun _ _ => rfl)
      (fun s p ⟨tail, found, ans, ok0, hle, hrl, hf1, hm⟩ =>
        ⟨tail, found, ans, ok0, hle, hrl, frameInv_with_pc p hf1, hm⟩)
      (fun s p ⟨found, ans, ok0, hrl, hf1, hm⟩ =>
        ⟨found, ans, ok0, hrl, frameInv_with_pc p hf1, hm⟩)
      (fun s hpre => by
        rcases hpre with ⟨tail, _, _, _, hlt, _, hf1, _⟩
        dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; exact Nat.sub_pos_of_lt hlt)
  have hInWhileState : MiniStateOk lib (whileMini (condLt.compile 0) loopBody)
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 6 s0
        (envFn (2 ^ m) 0 0 (2 ^ m + 1) 0) vs cs 68 s ∧ s0.mem.length + memBud ≤ cfg.maxMem)
      InPost ((2 ^ m + 1) * (9 + (findIrredStepTime m - 15) + 2)) :=
    miniExecBlockOk_mono
      (fun _ ⟨hf1, hm⟩ => by
        have hrl0 : invRel 0 0 (2 ^ m + 1) := by
          refine ⟨fun _ => ⟨rfl, rfl⟩, fun t ht => ?_⟩
          dsimp only [hitFn] at ht; simp at ht
        refine ⟨0, 0, 2 ^ m + 1, 0, Nat.zero_le _, hrl0,
          ⟨hf1.1, hf1.2.1, findIrred_add0 _ _ m hf1.2.2⟩, hm⟩)
      (fun _ _ _ h => h)
      (fun s ⟨hf1, _⟩ => by
        have hvar : InVar s = 2 ^ m := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; exact Nat.sub_zero _
        have htc : condLt.timeCost = 9 := rfl
        rw [hvar, htc])
      hInWhile
  let OutPost : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 6) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [m] s'.mem res
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 4 : MiniExpr 6).compile 0) freeFrameProg)
      cfg dataBits witBits InPost OutPost 6 :=
    miniStateOk_mono (P' := InPost) (Q' := OutPost) (fun _ h => h)
      (fun s' h => by
        rcases h with ⟨res, hok, hfr, hml, hp⟩
        have hmV : (MiniExpr.var 4 : MiniExpr 6).memCost = 8 := rfl
        have h1 := findIrred_end_le (2 ^ m + 1) m s0.mem.length
          (s0.mem.length + ((2 ^ m + 1) * findIrredStepMem m + 18)) memBud 18 (8 + 4)
          le_rfl le_rfl rfl (by decide)
        rw [hmV, Nat.add_assoc] at hml
        exact ⟨res, hok, hfr, le_trans hml h1, hp⟩) le_rfl
      (miniStateOk_returnExpr (e := (.var 4 : MiniExpr 6)) (envOf := readEnv fp 6)
        (Δ := (2 ^ m + 1) * findIrredStepMem m + 18) (args := [m]) (PostMem := PostMem) hMutB
        (fun s ⟨found, ans, ok0, _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmV : (MiniExpr.var 4 : MiniExpr 6).memCost = 8 := rfl
          have hleMax := findIrred_end_le (2 ^ m + 1) m s0.mem.length s.mem.length memBud
            18 (8 + 12) le_rfl hf1.2.2 rfl (by decide)
          exact ⟨hf1, trivial, by rw [hmV]; exact le_trans hleMax hm⟩)
        (fun s s' ⟨found, ans, ok0, hrl, hf1, _⟩ _ _ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hansEq : ans = findIrredF2 m := by
            dsimp only [findIrredF2]
            cases hOpt : hitFn (2 ^ m) with
            | none =>
              have hnone' : (List.range (2 ^ m)).find? (fun t => isIrredF2 (2 ^ m + t) m) = none :=
                hOpt
              rw [hnone']; simp [(hrl.1 hOpt).2]
            | some t =>
              have hsome' : (List.range (2 ^ m)).find? (fun t => isIrredF2 (2 ^ m + t) m) =
                  some t := hOpt
              rw [hsome']; simp [(hrl.2 t hOpt).2]
          exact ⟨m, rfl, by change [ans] = [findIrredF2 m]; rw [hansEq]⟩))
  have hSeq : MiniStateOk lib _ cfg dataBits witBits _ OutPost _ :=
    miniStateOk_seq hSetLim (miniStateOk_seq hSetAns
      (miniStateOk_seq hSetTail (miniStateOk_seq hSetFound (miniStateOk_seq hInWhileState hRet))))
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 6 s0
      (fun j : Fin 6 => ([m] : List ℕ).getD j.1 0) vs cs 0 s ∧
    PreMem s.mem [m] ∧ s.mem.length + memBud ≤ cfg.maxMem
  let QExit : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 6) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [m] s'.mem res
  have hmm' : ms.mem.length + memBud ≤ cfg.maxMem := hmm
  have htmEq : timeFn [m] = findIrredTime m := rfl
  have hmono : MiniStateOk lib
      (seqMini (seqMini ((MiniExpr.bin .shl (.const 1) (.var 0) : MiniExpr 6).compile 0)
          (setLocalProg 0 1))
        (seqMini (seqMini ((MiniExpr.bin .add (.var 1) (.const 1) : MiniExpr 6).compile 0)
            (setLocalProg 0 4))
          (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 6).compile 0) (setLocalProg 0 2))
            (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 6).compile 0) (setLocalProg 0 3))
              (seqMini (whileMini (condLt.compile 0) loopBody)
                (seqMini ((MiniExpr.var 4 : MiniExpr 6).compile 0) freeFrameProg))))))
      cfg dataBits witBits PEntry QExit (findIrredTime m) :=
    hSeq |> miniStateOk_mono (P' := PEntry) (Q' := QExit) (c' := findIrredTime m)
      (fun s ⟨hf, _, hm⟩ =>
        have hlen0 : s.mem.length = s0.mem.length :=
          le_antisymm (Nat.add_zero s0.mem.length ▸ hf.2.2) hf.2.1.1
        ⟨by rw [henv0] at hf; exact hf, by rw [← hlen0]; exact hm⟩)
      (fun s' h => h) (findIrred_total_time_le m)
  rw [← htmEq] at hmono
  exact hmono hext hc hrel hlen hpc ⟨hfi, ⟨m, rfl, hm2W⟩, hmm'⟩ hcont

/-! ### 13. `gfPowLoop (irred, m, base, e, acc, fuel)` -/

def gfPowStep (irred m : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (gfMul irred m t.1 t.1, t.2.1 / 2,
    if t.2.1 % 2 = 1 then gfMul irred m t.2.2 t.1 else t.2.2)

def gfPowTriple (irred m : ℕ) (t : ℕ × ℕ × ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => t
  | k + 1 => gfPowTriple irred m (gfPowStep irred m t) k

theorem gfPowTriple_succ (irred m : ℕ) (t : ℕ × ℕ × ℕ) (k : ℕ) :
    gfPowTriple irred m t (k + 1) = gfPowStep irred m (gfPowTriple irred m t k) := by
  induction k generalizing t with
  | zero => rfl
  | succ k' ih => exact ih (gfPowStep irred m t)

theorem gfPowTriple_snd (irred m b e a k : ℕ) :
    (gfPowTriple irred m (b, e, a) k).2.2 = gfPowLoop irred m b e a k := by
  induction k generalizing b e a with
  | zero => rfl
  | succ k' ih => exact ih _ _ _

theorem gfPowTriple_bounds {irred m b e a k : ℕ}
    (hpLo : 2 ^ m ≤ irred) (hpHi : irred < 2 ^ (m + 1)) (hb : b < 2 ^ m) (ha : a < 2 ^ m) :
    (gfPowTriple irred m (b, e, a) k).1 < 2 ^ m ∧
    (gfPowTriple irred m (b, e, a) k).2.1 ≤ e ∧
    (gfPowTriple irred m (b, e, a) k).2.2 < 2 ^ m := by
  induction k generalizing b e a with
  | zero => exact ⟨hb, le_rfl, ha⟩
  | succ k' ih =>
    have hst := ih (b := gfMul irred m b b) (e := e / 2)
      (a := if e % 2 = 1 then gfMul irred m a b else a)
      (gfMul_lt hpLo hpHi) (by split_ifs <;> [exact gfMul_lt hpLo hpHi; exact ha])
    exact ⟨hst.1, le_trans hst.2.1 (Nat.div_le_self e 2), hst.2.2⟩

def gfPowStepMem (m : ℕ) : ℕ :=
  2 * (m * 370 + 425) + 220

def gfPowMem (m fuel : ℕ) : ℕ :=
  (fuel + 1) * gfPowStepMem m + 160

def gfPowStepTime (m : ℕ) : ℕ :=
  2 * (m * 198 + 290) + 120

def gfPowTime (m fuel : ℕ) : ℕ :=
  80 + (fuel + 1) * gfPowStepTime m

private theorem gfPow_add0 (a b m : ℕ) (h : a ≤ b + 12) :
    a ≤ b + (0 + 1) * gfPowStepMem m := by
  dsimp only [gfPowStepMem]; omega

private theorem gfPow_step_le (idx fuel m s0Len sLen memBud extra : ℕ)
    (hi : idx < fuel)
    (hs : sLen ≤ s0Len + ((idx + 1) * gfPowStepMem m + 40))
    (hex : 40 + extra ≤ gfPowStepMem m) (hbm : memBud = gfPowMem m fuel) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : idx + 2 ≤ fuel + 1 := by omega
  have h2 : (idx + 1) * gfPowStepMem m + gfPowStepMem m ≤ (fuel + 1) * gfPowStepMem m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  rw [hbm]; dsimp only [gfPowMem]; omega

private theorem gfPow_call1_ok (m : ℕ) :
    36 + 32 + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 20 ≤ gfPowStepMem m := by
  dsimp only [gfPowStepMem]; omega

private theorem gfPow_add5_le (s R a b c d G : ℕ) (h : a + b + c + d ≤ G) :
    s + (R + a) + b + c + d ≤ s + (R + G) := by
  omega

private theorem gfPow_call1_mem (idx fuel m s0Len sLen memBud : ℕ)
    (hi : idx < fuel)
    (hs : sLen ≤ s0Len + ((idx + 1) * gfPowStepMem m + 36))
    (hbm : memBud = gfPowMem m fuel) :
    sLen + 32 + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 20 ≤ s0Len + memBud := by
  have h1 : idx + 2 ≤ fuel + 1 := by omega
  have h2 : (idx + 1) * gfPowStepMem m + gfPowStepMem m ≤ (fuel + 1) * gfPowStepMem m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  have h3 := gfPow_call1_ok m
  have hA := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hs 32)
    (5 + 4 + 14 * 4 + (m * 370 + 360))) 20
  have hB : s0Len + ((idx + 1) * gfPowStepMem m + 36) + 32 +
      (5 + 4 + 14 * 4 + (m * 370 + 360)) + 20 ≤
      s0Len + ((idx + 1) * gfPowStepMem m + gfPowStepMem m) :=
    gfPow_add5_le s0Len ((idx + 1) * gfPowStepMem m) 36 32
      (5 + 4 + 14 * 4 + (m * 370 + 360)) 20 (gfPowStepMem m) h3
  have hC : s0Len + ((idx + 1) * gfPowStepMem m + gfPowStepMem m) ≤ s0Len + memBud := by
    rw [hbm]; dsimp only [gfPowMem]
    exact Nat.le_trans (Nat.add_le_add_left h2 s0Len)
      (Nat.add_le_add_left (Nat.le_add_right ((fuel + 1) * gfPowStepMem m) 160) s0Len)
  exact le_trans hA (le_trans hB hC)

private theorem gfPow_call2_ok (m : ℕ) :
    (m * 370 + 425) + 80 + 32 + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 20 ≤
      gfPowStepMem m := by
  dsimp only [gfPowStepMem]; omega

private theorem gfPow_call2_mem (idx fuel m s0Len sLen memBud : ℕ)
    (hi : idx < fuel)
    (hs : sLen ≤ s0Len + ((idx + 1) * gfPowStepMem m + ((m * 370 + 425) + 80)))
    (hbm : memBud = gfPowMem m fuel) :
    sLen + 32 + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 20 ≤ s0Len + memBud := by
  have h1 : idx + 2 ≤ fuel + 1 := by omega
  have h2 : (idx + 1) * gfPowStepMem m + gfPowStepMem m ≤ (fuel + 1) * gfPowStepMem m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  have h3 := gfPow_call2_ok m
  have hA := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hs 32)
    (5 + 4 + 14 * 4 + (m * 370 + 360))) 20
  have hB : s0Len + ((idx + 1) * gfPowStepMem m + ((m * 370 + 425) + 80)) + 32 +
      (5 + 4 + 14 * 4 + (m * 370 + 360)) + 20 ≤
      s0Len + ((idx + 1) * gfPowStepMem m + gfPowStepMem m) :=
    gfPow_add5_le s0Len ((idx + 1) * gfPowStepMem m) ((m * 370 + 425) + 80) 32
      (5 + 4 + 14 * 4 + (m * 370 + 360)) 20 (gfPowStepMem m) h3
  have hC : s0Len + ((idx + 1) * gfPowStepMem m + gfPowStepMem m) ≤ s0Len + memBud := by
    rw [hbm]; dsimp only [gfPowMem]
    exact Nat.le_trans (Nat.add_le_add_left h2 s0Len)
      (Nat.add_le_add_left (Nat.le_add_right ((fuel + 1) * gfPowStepMem m) 160) s0Len)
  exact le_trans hA (le_trans hB hC)

private theorem gfPow_tail_le (idx fuel m s0Len sLen memBud a extra : ℕ)
    (hi : idx < fuel)
    (hs : sLen ≤ s0Len + ((idx + 1) * gfPowStepMem m + (2 * (m * 370 + 425) + a)))
    (hex : a + extra ≤ 220) (hbm : memBud = gfPowMem m fuel) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : idx + 2 ≤ fuel + 1 := by omega
  have h2 : (idx + 1) * gfPowStepMem m + gfPowStepMem m ≤ (fuel + 1) * gfPowStepMem m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  have h3 : 2 * (m * 370 + 425) + 220 = gfPowStepMem m := rfl
  rw [hbm]; dsimp only [gfPowMem]; omega

private theorem gfPow_tail_succ (idx m s0Len sLen a b : ℕ)
    (hs : sLen ≤ s0Len + ((idx + 1) * gfPowStepMem m + (2 * (m * 370 + 425) + a)) + b)
    (hab : a + b ≤ 220) :
    sLen ≤ s0Len + (idx + 2) * gfPowStepMem m := by
  have h3 : 2 * (m * 370 + 425) + 220 = gfPowStepMem m := rfl
  rw [Nat.succ_mul (idx + 1)]; omega

private theorem gfPow_skip_mem (sLen s1Len s0Len a m : ℕ)
    (h1 : sLen ≤ s1Len + 18) (h2 : s1Len ≤ s0Len + (a + 18)) :
    sLen ≤ s0Len + (a + ((m * 370 + 425) + 80)) := by
  omega

private theorem gfPow_end_le (k fuel m s0Len sLen memBud d extra : ℕ)
    (hk : k ≤ fuel + 1) (hs : sLen ≤ s0Len + (k * gfPowStepMem m + d))
    (hbm : memBud = gfPowMem m fuel) (hde : d + extra ≤ 160) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : k * gfPowStepMem m ≤ (fuel + 1) * gfPowStepMem m := Nat.mul_le_mul_right _ hk
  rw [hbm]; dsimp only [gfPowMem]; omega

private theorem gfPow_total_time_le (m fuel : ℕ) :
    6 + ((fuel + 1) * (9 + (gfPowStepTime m - 15) + 2) + 6) ≤ gfPowTime m fuel := by
  have h1 : (fuel + 1) * (9 + (gfPowStepTime m - 15) + 2) ≤ (fuel + 1) * gfPowStepTime m := by
    apply Nat.mul_le_mul_left; dsimp only [gfPowStepTime]; omega
  dsimp only [gfPowTime]; omega

private theorem gfPow_acc_eq (R C : ℕ) :
    R + 36 + 32 + (5 + 4 + 14 * 4 + (C + 360)) + 12 = R + ((C + 425) + 80) := by
  omega

private theorem gfPow_base_le (R C : ℕ) :
    R + ((C + 425) + 80) + 32 + (5 + 4 + 14 * 4 + (C + 360)) + 12 ≤
      R + (2 * (C + 425) + 144) := by
  omega

private theorem gfPow_if4_le (R C : ℕ) :
    R + ((C + 425) + 80) + 4 ≤ R + (2 * (C + 425) + 220) := by
  omega

private theorem gfPow_acc_mem_post (sLen s0Len R m : ℕ)
    (h : sLen ≤ s0Len + (R + 36 + 32 + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 12)) :
    sLen ≤ s0Len + (R + ((m * 370 + 425) + 80)) := by
  rw [gfPow_acc_eq R (m * 370)] at h; exact h

private theorem gfPow_base_mem_post (sLen s0Len R m : ℕ)
    (h : sLen ≤ s0Len + (R + ((m * 370 + 425) + 80) + 32 +
      (5 + 4 + 14 * 4 + (m * 370 + 360)) + 12)) :
    sLen ≤ s0Len + (R + (2 * (m * 370 + 425) + 144)) := by
  exact le_trans h (Nat.add_le_add_left (gfPow_base_le R (m * 370)) s0Len)

private theorem gfPow_if_post_end (idx fuel m s0Len sLen memBud : ℕ)
    (hi : idx < fuel)
    (hs : sLen ≤ s0Len + ((idx + 1) * gfPowStepMem m + ((m * 370 + 425) + 80)))
    (hbm : memBud = gfPowMem m fuel) :
    sLen + 4 ≤ s0Len + memBud := by
  have h1 : idx + 2 ≤ fuel + 1 := by omega
  have h2 : (idx + 1) * gfPowStepMem m + gfPowStepMem m ≤ (fuel + 1) * gfPowStepMem m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  have h3 : sLen + 4 ≤ s0Len + ((idx + 1) * gfPowStepMem m + gfPowStepMem m) := by
    dsimp only [gfPowStepMem]
    exact le_trans (Nat.add_le_add_right hs 4)
      (Nat.add_le_add_left (gfPow_if4_le ((idx + 1) * gfPowStepMem m) (m * 370)) s0Len)
  rw [hbm]; dsimp only [gfPowMem]
  exact le_trans h3 (le_trans (Nat.add_le_add_left h2 s0Len)
    (Nat.add_le_add_left (Nat.le_add_right _ 160) s0Len))

/-- Repeated-squaring loop `acc * base ^ e` in `F_{2^m}` for `fuel` iterations.
Locals (`K = 7`): `0: irred`, `1: m`, `2: base`, `3: e`, `4: acc`, `5: fuel`, `6: idx`. -/
def gfPowLoopCode (gfMulOff : ℕ) : List MiniInstr :=
  let mulArgsAcc : List (MiniExpr 7) := [.var 0, .var 1, .var 4, .var 2]
  let mulArgsBase : List (MiniExpr 7) := [.var 0, .var 1, .var 2, .var 2]
  let loopBody : List MiniInstr :=
    seqMini
      (seqMini ((MiniExpr.bin .mod (.var 3) (.const 2) : MiniExpr 7).compile 0)
        (ifJzMini [] (seqMini (compileArgs 0 mulArgsAcc)
          (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 4)))))
      (seqMini
        (seqMini (compileArgs 0 mulArgsBase) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 2)))
        (seqMini
          (seqMini ((MiniExpr.bin .div (.var 3) (.const 2) : MiniExpr 7).compile 0)
            (setLocalProg 0 3))
          (seqMini ((MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 7).compile 0)
            (setLocalProg 0 6))))
  seqMini (allocFrameProg 6 7)
    (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 6))
      (seqMini
        (whileMini ((MiniExpr.bin .lt (.var 6) (.var 5) : MiniExpr 7).compile 0) loopBody)
        (seqMini ((MiniExpr.var 4 : MiniExpr 7).compile 0) freeFrameProg)))

theorem gfPowLoop_execOk {lib : List MiniInstr} {mulOff modOff gfMulOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hGfMul : MiniSubSpec (gfMulCode mulOff modOff) lib gfMulOff cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (gfPowLoopCode gfMulOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ irred m base e acc fuel, args = [irred, m, base, e, acc, fuel] ∧
            2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ base < 2 ^ m ∧ acc < 2 ^ m ∧
            2 * m + 1 < cfg.W ∧ e < 2 ^ cfg.W ∧ fuel < 2 ^ cfg.W) ∧
          s.mem.length + (7 + 4 + 14 * 6 + gfPowMem (args.getD 1 0) (args.getD 5 0)) + 4 ≤
            cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤
            s.mem.length + (7 + 4 + 14 * 6 + gfPowMem (args.getD 1 0) (args.getD 5 0)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ irred m base e acc fuel, args = [irred, m, base, e, acc, fuel] ∧
            res = [gfPowLoop irred m base e acc fuel]))
        (fun _ => 2 + 6 * 6 + gfPowTime (args.getD 1 0) (args.getD 5 0)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ irred m base e acc fuel, args = [irred, m, base, e, acc, fuel] ∧
      2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ base < 2 ^ m ∧ acc < 2 ^ m ∧
      2 * m + 1 < cfg.W ∧ e < 2 ^ cfg.W ∧ fuel < 2 ^ cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ irred m base e acc fuel, args = [irred, m, base, e, acc, fuel] ∧
      res = [gfPowLoop irred m base e acc fuel]
  let memFn : List ℕ → ℕ := fun args => gfPowMem (args.getD 1 0) (args.getD 5 0)
  let timeFn : List ℕ → ℕ := fun args => gfPowTime (args.getD 1 0) (args.getD 5 0)
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 6) (K := 7)
    memFn timeFn (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, _, _, _, _, _, h, _⟩ => by rw [h]; rfl)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  rcases hpre with ⟨irred, m, base, e, acc, fuel, hargs, hpLo, hpHi, hbLt, haLt, hm2W, heW, hfW⟩
  subst hargs
  let memBud := gfPowMem m fuel
  let envFn : ℕ → ℕ → ℕ → ℕ → Fin 7 → ℕ := fun bV eV aV idx j =>
    match j.1 with | 0 => irred | 1 => m | 2 => bV | 3 => eV | 4 => aV | 5 => fuel | _ => idx
  have henv0 : (fun j : Fin 7 => ([irred, m, base, e, acc, fuel] : List ℕ).getD j.1 0) =
      envFn base e acc 0 := by funext j; fin_cases j <;> rfl
  have hSetIdx : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 6))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn base e acc 0) vs cs 0 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn base e acc 0) vs cs 12 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) 6 :=
    miniStateOk_setVar (i := (6 : Fin 7)) (e := (.const 0 : MiniExpr 7)) (envOf := readEnv fp 7)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
        have hle0 : s.mem.length ≤ s0.mem.length + (0 * gfPowStepMem m + 0) := by
          rw [Nat.zero_mul, Nat.zero_add]; exact hf1.2.2
        have hle := gfPow_end_le 0 fuel m s0.mem.length s.mem.length memBud 0 (2 + 14)
          (Nat.zero_le _) hle0 rfl (by decide)
        exact ⟨hf1, Nat.two_pow_pos _, by rw [hmc]; exact le_trans hle hm⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : (MiniExpr.const 0 : MiniExpr 7).eval cfg witBits s.mem
            (envFn base e acc 0) = 0 := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn base e acc 0) (6 : Fin 7) 0 = envFn base e acc 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
        exact ⟨⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; exact h1⟩, hm⟩)
  let trFn : ℕ → ℕ × ℕ × ℕ := fun idx => gfPowTriple irred m (base, e, acc) idx
  let InInv : MiniState → Prop := fun s =>
    ∃ idx, idx ≤ fuel ∧
      FrameInv cfg Mut dataBits witBits fp 7 s0
        (envFn (trFn idx).1 (trFn idx).2.1 (trFn idx).2.2 idx) vs cs
        ((idx + 1) * gfPowStepMem m) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let InBodyPreAt : ℕ → MiniState → Prop := fun idx s =>
    idx < fuel ∧
      FrameInv cfg Mut dataBits witBits fp 7 s0
        (envFn (trFn idx).1 (trFn idx).2.1 (trFn idx).2.2 idx) vs cs
        ((idx + 1) * gfPowStepMem m + 18) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let InBodyPre : MiniState → Prop := fun s => ∃ idx, InBodyPreAt idx s
  let InPost : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 7 s0
      (envFn (trFn fuel).1 (trFn fuel).2.1 (trFn fuel).2.2 fuel) vs cs
      ((fuel + 1) * gfPowStepMem m + 18) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let InVar : MiniState → ℕ := fun s => fuel - readEnv fp 7 s (6 : Fin 7)
  let mulArgsAcc : List (MiniExpr 7) := [.var 0, .var 1, .var 4, .var 2]
  let mulArgsBase : List (MiniExpr 7) := [.var 0, .var 1, .var 2, .var 2]
  let loopBody : List MiniInstr :=
    seqMini
      (seqMini ((MiniExpr.bin .mod (.var 3) (.const 2) : MiniExpr 7).compile 0)
        (ifJzMini [] (seqMini (compileArgs 0 mulArgsAcc)
          (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 4)))))
      (seqMini
        (seqMini (compileArgs 0 mulArgsBase) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 2)))
        (seqMini
          (seqMini ((MiniExpr.bin .div (.var 3) (.const 2) : MiniExpr 7).compile 0)
            (setLocalProg 0 3))
          (seqMini ((MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 7).compile 0)
            (setLocalProg 0 6))))
  have hInBody : MiniExecBlockOk lib loopBody cfg dataBits witBits
      InBodyPre (fun sc s' => InInv s' ∧ InVar s' < InVar sc)
      (fun _ => gfPowStepTime m - 15) := by
    intro cB heB offB msB bB remB hcB hrelB hlenB hpcB ⟨idx, hlt, hfB0, hmB0⟩ hcB0
    have hvar0 : InVar msB = fuel - idx := by
      dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfB0.1]; rfl
    have hbnds := gfPowTriple_bounds (e := e) (k := idx) hpLo hpHi hbLt haLt
    let bV := (trFn idx).1
    let eV := (trFn idx).2.1
    let aV := (trFn idx).2.2
    let aNext := if eV % 2 = 1 then gfMul irred m aV bV else aV
    let bNext := gfMul irred m bV bV
    let modE : MiniExpr 7 := .bin .mod (.var 3) (.const 2)
    let MidAcc : MiniState → Prop := fun s =>
      FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn bV eV aNext idx) vs cs
        ((idx + 1) * gfPowStepMem m + ((m * 370 + 425) + 80)) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hSkipAcc : MiniStateOk lib [] cfg dataBits witBits
        (fun s => ∃ s1, InBodyPreAt idx s1 ∧ modE.eval cfg witBits s1.mem (readEnv fp 7 s1) = 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 7 (readEnv fp 7 s1) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + modE.memCost)
        MidAcc 0 :=
      miniStateOk_mono
        (fun s ⟨s1, ⟨_, hf1, hm⟩, hcz, hfs, hfr, hml⟩ => by
          have henv1 : readEnv fp 7 s1 = envFn bV eV aV idx := miniFrameOk_readEnv_eq hf1.1
          have hmod0 : eV % 2 = 0 := by rw [henv1] at hcz; exact hcz
          have han : aNext = aV := by dsimp only [aNext]; rw [if_neg (by omega)]
          have hmc : modE.memCost = 12 := rfl
          have hle := gfPow_skip_mem s.mem.length s1.mem.length s0.mem.length
            ((idx + 1) * gfPowStepMem m) m
            (le_trans hml (by rw [hmc]; exact Nat.add_le_add_left (by decide) _)) hf1.2.2
          refine ⟨?_, hm⟩
          rw [han]; rw [henv1] at hfs; exact ⟨hfs, memFrame_false_to_frameMut hf1.2.1 hfr, hle⟩)
        (fun _ h => h) le_rfl (miniStateOk_nil (lib := lib))
    have hMulAcc : MiniStateOk lib
        (seqMini (compileArgs 0 mulArgsAcc) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 4)))
        cfg dataBits witBits
        (fun s => ∃ s1, InBodyPreAt idx s1 ∧ modE.eval cfg witBits s1.mem (readEnv fp 7 s1) ≠ 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 7 (readEnv fp 7 s1) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + modE.memCost)
        MidAcc (m * 198 + 311) :=
      miniStateOk_callSet hGfMul
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, h⟩ => by rw [h]; rfl)
        (i := (4 : Fin 7)) (argEs := mulArgsAcc) (envOf := readEnv fp 7)
        (maxExtra := 5 + 4 + 14 * 4 + (m * 370 + 360))
        (maxTime := 2 + 6 * 4 + (m * 198 + 262))
        (fun s ⟨s1, ⟨hi1, hf1, hm⟩, hcnz, hfs, hfr, hml⟩ => by
          have henv1 : readEnv fp 7 s1 = envFn bV eV aV idx := miniFrameOk_readEnv_eq hf1.1
          have henv : readEnv fp 7 s = envFn bV eV aV idx :=
            (miniFrameOk_readEnv_eq hfs).trans henv1
          rw [henv]
          have hevA : evalArgs cfg witBits s.mem (envFn bV eV aV idx) mulArgsAcc =
              [irred, m, aV, bV] := rfl
          have has : argsSafe cfg witBits s.mem (envFn bV eV aV idx) mulArgsAcc :=
            ⟨trivial, trivial, trivial, trivial, trivial⟩
          have hmcM : modE.memCost = 12 := rfl
          have hmcA : argsMemCost mulArgsAcc = 32 := rfl
          have hsLen : s.mem.length ≤ s0.mem.length + ((idx + 1) * gfPowStepMem m + 36) := by
            have := hf1.2.2; rw [hmcM] at hml; omega
          have hpre := gfPow_call1_mem idx fuel m s0.mem.length s.mem.length memBud hi1 hsLen rfl
          have hfAll : FrameInv cfg Mut dataBits witBits fp 7 s0 (readEnv fp 7 s) vs cs
              ((idx + 1) * gfPowStepMem m + 36) s :=
            ⟨by rw [miniFrameOk_readEnv_eq hfs]; exact hfs,
             memFrame_false_to_frameMut hf1.2.1 hfr, hsLen⟩
          rw [henv] at hfAll
          refine ⟨hfAll, has, ?_, ?_, ?_, ?_⟩
          · rw [hevA]; exact ⟨irred, m, aV, bV, rfl, hpLo, hpHi, hbnds.2.2, hbnds.1, hm2W⟩
          · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
          · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
          · rw [hevA, hmcA]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_trans hpre hm)
        (fun s s' rv ⟨s1, ⟨hi1, hf1, hm⟩, hcnz, hfs, hfr, hml⟩ hf' _ hp' => by
          have henv1 : readEnv fp 7 s1 = envFn bV eV aV idx := miniFrameOk_readEnv_eq hf1.1
          have henv : readEnv fp 7 s = envFn bV eV aV idx :=
            (miniFrameOk_readEnv_eq hfs).trans henv1
          rw [henv] at hf' hp'
          have hmod1 : eV % 2 = 1 := by
            rw [henv1] at hcnz; change eV % 2 ≠ 0 at hcnz; omega
          have han : aNext = gfMul irred m aV bV := by dsimp only [aNext]; rw [if_pos hmod1]
          rcases hp' with ⟨ir', m', a', b', hargsEq, hresEq⟩
          have hargsEq' : [irred, m, aV, bV] = [ir', m', a', b'] := hargsEq
          obtain ⟨hirEq, hmEq, haEq, hbEq⟩ := list4_eq_inj hargsEq'
          subst hirEq; subst hmEq; subst haEq; subst hbEq
          have hrv : rv = gfMul irred m aV bV := by
            have hhd := congrArg List.head? hresEq
            cases hhd; rfl
          subst hrv
          have hupd : Function.update (envFn bV eV aV idx) (4 : Fin 7) (gfMul irred m aV bV) =
              envFn bV eV aNext idx := by rw [han]; funext j; fin_cases j <;> rfl
          rw [hupd] at hf'
          have hmcA : argsMemCost mulArgsAcc = 32 := rfl
          have hs' : s'.mem.length ≤
              s0.mem.length + ((idx + 1) * gfPowStepMem m + ((m * 370 + 425) + 80)) := by
            have h1 := hf'.2.2; rw [hmcA] at h1
            exact gfPow_acc_mem_post s'.mem.length s0.mem.length ((idx + 1) * gfPowStepMem m) m h1
          exact ⟨⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have htc : argsTimeCost mulArgsAcc = 16 := rfl; rw [htc]; omega)
    have hIfAcc : MiniStateOk lib
        (seqMini (modE.compile 0) (ifJzMini [] (seqMini (compileArgs 0 mulArgsAcc)
          (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 4)))))
        cfg dataBits witBits (InBodyPreAt idx) MidAcc (m * 198 + 322) :=
      miniStateOk_ifExpr (readEnv fp 7) modE vs cs
        (fun s ⟨hi, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hsafe : modE.safe cfg witBits s.mem (envFn bV eV aV idx) := by
            dsimp only [modE, MiniExpr.safe, MiniBinSafe]
            exact ⟨isMiniBinOp_mod, trivial,
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5), trivial⟩
          have hmc : modE.memCost = 12 := rfl
          have hle := gfPow_step_le idx fuel m s0.mem.length s.mem.length memBud (12 + 12)
            hi (le_trans hf1.2.2 (Nat.add_le_add_left (Nat.add_le_add_left (by decide) _) _))
            (by dsimp only [gfPowStepMem]; omega) rfl
          exact ⟨hf1.1, hsafe, by rw [hmc]; exact le_trans hle hm⟩)
        hSkipAcc hMulAcc
        (fun s ⟨hf1, hm⟩ => ⟨hf1.1.1.hLen,
          le_trans (gfPow_if_post_end idx fuel m s0.mem.length s.mem.length memBud
            hlt hf1.2.2 rfl) hm⟩)
        (fun s pc' ⟨hf1, hm⟩ => ⟨frameInv_with_pc pc' hf1, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have htc : modE.timeCost = 6 := rfl
            rw [htc, Nat.zero_max]; set M := m * 198; omega)
    let MidBase : MiniState → Prop := fun s =>
      FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn bNext eV aNext idx) vs cs
        ((idx + 1) * gfPowStepMem m + (2 * (m * 370 + 425) + 144)) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hMulBase : MiniStateOk lib
        (seqMini (compileArgs 0 mulArgsBase) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 2)))
        cfg dataBits witBits MidAcc MidBase (m * 198 + 311) :=
      miniStateOk_callSet hGfMul
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, h⟩ => by rw [h]; rfl)
        (i := (2 : Fin 7)) (argEs := mulArgsBase) (envOf := readEnv fp 7)
        (maxExtra := 5 + 4 + 14 * 4 + (m * 370 + 360))
        (maxTime := 2 + 6 * 4 + (m * 198 + 262))
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hevA : evalArgs cfg witBits s.mem (envFn bV eV aNext idx) mulArgsBase =
              [irred, m, bV, bV] := rfl
          have has : argsSafe cfg witBits s.mem (envFn bV eV aNext idx) mulArgsBase :=
            ⟨trivial, trivial, trivial, trivial, trivial⟩
          have hmcA : argsMemCost mulArgsBase = 32 := rfl
          have hpre := gfPow_call2_mem idx fuel m s0.mem.length s.mem.length memBud hlt hf1.2.2 rfl
          refine ⟨hf1, has, ?_, ?_, ?_, ?_⟩
          · rw [hevA]; exact ⟨irred, m, bV, bV, rfl, hpLo, hpHi, hbnds.1, hbnds.1, hm2W⟩
          · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
          · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
          · rw [hevA, hmcA]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_trans hpre hm)
        (fun s s' rv ⟨hf1, hm⟩ hf' _ hp' => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hf' hp'
          rcases hp' with ⟨ir', m', a', b', hargsEq, hresEq⟩
          have hargsEq' : [irred, m, bV, bV] = [ir', m', a', b'] := hargsEq
          obtain ⟨hirEq, hmEq, haEq, hbEq⟩ := list4_eq_inj hargsEq'
          subst hirEq; subst hmEq; subst haEq; subst hbEq
          have hrv : rv = bNext := by
            have hhd := congrArg List.head? hresEq
            cases hhd; rfl
          subst hrv
          have hupd : Function.update (envFn bV eV aNext idx) (2 : Fin 7) bNext =
              envFn bNext eV aNext idx := by funext j; fin_cases j <;> rfl
          rw [hupd] at hf'
          have hmcA : argsMemCost mulArgsBase = 32 := rfl
          have hs' : s'.mem.length ≤
              s0.mem.length + ((idx + 1) * gfPowStepMem m + (2 * (m * 370 + 425) + 144)) := by
            have h1 := hf'.2.2; rw [hmcA] at h1
            exact gfPow_base_mem_post s'.mem.length s0.mem.length ((idx + 1) * gfPowStepMem m) m h1
          exact ⟨⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have htc : argsTimeCost mulArgsBase = 16 := rfl; rw [htc]; omega)
    let MidDiv : MiniState → Prop := fun s =>
      FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn bNext (eV / 2) aNext idx) vs cs
        ((idx + 1) * gfPowStepMem m + (2 * (m * 370 + 425) + 166)) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hDivE : MiniStateOk lib
        (seqMini ((MiniExpr.bin .div (.var 3) (.const 2) : MiniExpr 7).compile 0)
          (setLocalProg 0 3))
        cfg dataBits witBits MidBase MidDiv 11 :=
      miniStateOk_setVar (i := (3 : Fin 7))
        (e := (.bin .div (.var 3) (.const 2) : MiniExpr 7)) (envOf := readEnv fp 7)
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hsafe : (MiniExpr.bin .div (.var 3) (.const 2) : MiniExpr 7).safe cfg witBits s.mem
              (envFn bNext eV aNext idx) :=
            ⟨isMiniBinOp_div, trivial,
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5), trivial⟩
          have hmc : (MiniExpr.bin .div (.var 3) (.const 2) : MiniExpr 7).memCost = 12 := rfl
          have hle := gfPow_tail_le idx fuel m s0.mem.length s.mem.length memBud 144 (12 + 14)
            hlt hf1.2.2 (by decide) rfl
          exact ⟨hf1, hsafe, by rw [hmc]; exact le_trans hle hm⟩)
        (fun s s' ⟨hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.bin .div (.var 3) (.const 2) : MiniExpr 7).eval cfg witBits s.mem
              (envFn bNext eV aNext idx) = eV / 2 := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn bNext eV aNext idx) (3 : Fin 7) (eV / 2) =
              envFn bNext (eV / 2) aNext idx := by funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : (MiniExpr.bin .div (.var 3) (.const 2) : MiniExpr 7).memCost = 12 := rfl
          exact ⟨⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; omega⟩, hm⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    have hIncIdx : MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 7).compile 0)
          (setLocalProg 0 6))
        cfg dataBits witBits MidDiv (fun s' => InInv s' ∧ InVar s' < fuel - idx) 11 :=
      miniStateOk_setVar (i := (6 : Fin 7))
        (e := (.bin .add (.var 6) (.const 1) : MiniExpr 7)) (envOf := readEnv fp 7)
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have h1W : 1 < 2 ^ cfg.W :=
            lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
          have hiW : envFn bNext (eV / 2) aNext idx 6 + 1 < 2 ^ cfg.W := by
            change idx + 1 < 2 ^ cfg.W; exact lt_of_le_of_lt (by omega : idx + 1 ≤ fuel) hfW
          have hsafe : (MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 7).safe cfg witBits s.mem
              (envFn bNext (eV / 2) aNext idx) :=
            ⟨isMiniBinOp_add, trivial, h1W, hiW⟩
          have hmc : (MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 7).memCost = 12 := rfl
          have hle := gfPow_tail_le idx fuel m s0.mem.length s.mem.length memBud 166 (12 + 14)
            hlt hf1.2.2 (by decide) rfl
          exact ⟨hf1, hsafe, by rw [hmc]; exact le_trans hle hm⟩)
        (fun s s' ⟨hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 7).eval cfg witBits s.mem
              (envFn bNext (eV / 2) aNext idx) = idx + 1 := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn bNext (eV / 2) aNext idx) (6 : Fin 7) (idx + 1) =
              envFn bNext (eV / 2) aNext (idx + 1) := by funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hsucc := gfPowTriple_succ irred m (base, e, acc) idx
          have heq1 : (trFn (idx + 1)).1 = bNext := by
            change (gfPowTriple irred m (base, e, acc) (idx + 1)).1 = bNext
            rw [hsucc]; rfl
          have heq2 : (trFn (idx + 1)).2.1 = eV / 2 := by
            change (gfPowTriple irred m (base, e, acc) (idx + 1)).2.1 = eV / 2
            rw [hsucc]; rfl
          have heq3 : (trFn (idx + 1)).2.2 = aNext := by
            change (gfPowTriple irred m (base, e, acc) (idx + 1)).2.2 = aNext
            rw [hsucc]; rfl
          have hmc : (MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 7).memCost = 12 := rfl
          have hml' := gfPow_tail_succ idx m s0.mem.length s'.mem.length 166 (12 + 10)
            (by have h1 := hfi.2.2; rw [hmc] at h1; exact h1) (by decide)
          have hinv' : InInv s' := by
            refine ⟨idx + 1, hlt, ⟨?_, hfi.2.1, hml'⟩, hm⟩
            rw [heq1, heq2, heq3]; exact hfi.1
          have hvar' : InVar s' = fuel - (idx + 1) := by
            dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
          exact ⟨hinv', by rw [hvar']; omega⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    have hBodySeq : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
      miniStateOk_seq hIfAcc (miniStateOk_seq hMulBase (miniStateOk_seq hDivE hIncIdx))
    exact miniStateOk_mono (P' := InBodyPreAt idx)
      (Q' := fun s' => InInv s' ∧ InVar s' < InVar msB) (c' := gfPowStepTime m - 15)
      (fun _ h => h) (fun _ ⟨hi, hv⟩ => ⟨hi, by rw [hvar0]; exact hv⟩)
      (by dsimp only [gfPowStepTime]; omega)
      hBodySeq heB hcB hrelB hlenB hpcB ⟨hlt, hfB0, hmB0⟩ hcB0
  let condLt : MiniExpr 7 := .bin .lt (.var 6) (.var 5)
  have hInWhile : MiniExecBlockOk lib (whileMini (condLt.compile 0) loopBody) cfg dataBits witBits
      InInv (fun _ s' => InPost s')
      (fun s => (InVar s + 1) * (condLt.timeCost + (gfPowStepTime m - 15) + 2)) :=
    miniStateOk_whileExpr InInv InBodyPre InPost InVar (readEnv fp 7) condLt
      (gfPowStepTime m - 15) vs cs
      (fun s ⟨idx, hle, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : condLt.safe cfg witBits s.mem
            (envFn (trFn idx).1 (trFn idx).2.1 (trFn idx).2.2 idx) :=
          ⟨isMiniBinOp_lt, trivial, trivial, trivial⟩
        have hmc : condLt.memCost = 18 := rfl
        have hleMax := gfPow_end_le (idx + 1) fuel m s0.mem.length s.mem.length memBud 0 (18 + 12)
          (Nat.succ_le_succ hle) (by rw [Nat.add_zero]; exact hf1.2.2) rfl (by decide)
        exact ⟨hf1.1, hsafe, by rw [hmc]; exact le_trans hleMax hm⟩)
      hInBody
      (fun s s1 ⟨idx, hle, hf1, hm⟩ hfr hml hf1' hcz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz
        have hev : condLt.eval cfg witBits s.mem
            (envFn (trFn idx).1 (trFn idx).2.1 (trFn idx).2.2 idx) =
            if idx < fuel then 1 else 0 := rfl
        rw [hev] at hcz
        have heqI : idx = fuel := by
          by_contra hne
          have hlt : idx < fuel := lt_of_le_of_ne hle hne
          rw [if_pos hlt] at hcz; cases hcz
        rw [heqI] at hf1
        have hmc : condLt.memCost = 18 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + ((fuel + 1) * gfPowStepMem m + 18) := by
          have h1 : s1.mem.length ≤ s.mem.length + 18 := by rw [← hmc]; exact hml
          have h2 : s.mem.length + 18 ≤ s0.mem.length + ((fuel + 1) * gfPowStepMem m + 18) :=
            Nat.add_le_add_right hf1.2.2 18
          exact le_trans h1 h2
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        have hmf' : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 7) s0 s1 :=
          memFrame_false_to_frameMut hf1.2.1 hfr
        exact ⟨⟨hf1', hmf', hml1⟩, hm⟩)
      (fun s s1 ⟨idx, hle, hf1, hm⟩ hfr hml hf1' hcnz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
        have hev : condLt.eval cfg witBits s.mem
            (envFn (trFn idx).1 (trFn idx).2.1 (trFn idx).2.2 idx) =
            if idx < fuel then 1 else 0 := rfl
        rw [hev] at hcnz
        have hlt : idx < fuel := by
          by_cases h : idx < fuel
          · exact h
          · rw [if_neg h] at hcnz; contradiction
        have hmc : condLt.memCost = 18 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + ((idx + 1) * gfPowStepMem m + 18) := by
          have h1 : s1.mem.length ≤ s.mem.length + 18 := by rw [← hmc]; exact hml
          have h2 : s.mem.length + 18 ≤ s0.mem.length + ((idx + 1) * gfPowStepMem m + 18) :=
            Nat.add_le_add_right hf1.2.2 18
          exact le_trans h1 h2
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        have hvar1 : InVar s1 = fuel - idx := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1']; rfl
        have hvars : InVar s = fuel - idx := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        exact ⟨⟨idx, hlt, ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩,
          by rw [hvar1, hvars]⟩)
      (fun _ s' _ hinv => by
        rcases hinv with ⟨idx, hle, hf1, hm⟩
        exact ⟨hf1.1.1.hLen,
          le_trans (gfPow_end_le (idx + 1) fuel m s0.mem.length s'.mem.length memBud 0 4
            (Nat.succ_le_succ hle) (by rw [Nat.add_zero]; exact hf1.2.2) rfl (by decide)) hm⟩)
      (fun s p ⟨idx, hlt, hf1, hm⟩ => ⟨idx, hlt, frameInv_with_pc p hf1, hm⟩)
      (fun _ _ => rfl)
      (fun s p ⟨idx, hle, hf1, hm⟩ => ⟨idx, hle, frameInv_with_pc p hf1, hm⟩)
      (fun s p ⟨hf1, hm⟩ => ⟨frameInv_with_pc p hf1, hm⟩)
      (fun s hpre => by
        rcases hpre with ⟨idx, hlt, hf1, _⟩
        dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; exact Nat.sub_pos_of_lt hlt)
  have hInWhileState : MiniStateOk lib (whileMini (condLt.compile 0) loopBody)
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn base e acc 0) vs cs 12 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      InPost ((fuel + 1) * (9 + (gfPowStepTime m - 15) + 2)) :=
    miniExecBlockOk_mono
      (fun _ ⟨hf1, hm⟩ => ⟨0, Nat.zero_le _, ⟨hf1.1, hf1.2.1, gfPow_add0 _ _ m hf1.2.2⟩, hm⟩)
      (fun _ _ _ h => h)
      (fun s ⟨hf1, _⟩ => by
        have hvar : InVar s = fuel := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; exact Nat.sub_zero _
        have htc : condLt.timeCost = 9 := rfl
        rw [hvar, htc])
      hInWhile
  let OutPost : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 7) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧
      PostMem s0.mem [irred, m, base, e, acc, fuel] s'.mem res
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 4 : MiniExpr 7).compile 0) freeFrameProg)
      cfg dataBits witBits InPost OutPost 6 :=
    miniStateOk_mono (P' := InPost) (Q' := OutPost) (fun _ h => h)
      (fun s' h => by
        rcases h with ⟨res, hok, hfr, hml, hp⟩
        have hmV : (MiniExpr.var 4 : MiniExpr 7).memCost = 8 := rfl
        have h1 := gfPow_end_le (fuel + 1) fuel m s0.mem.length
          (s0.mem.length + ((fuel + 1) * gfPowStepMem m + 18)) memBud 18 (8 + 4)
          le_rfl le_rfl rfl (by decide)
        rw [hmV, Nat.add_assoc] at hml
        exact ⟨res, hok, hfr, le_trans hml h1, hp⟩) le_rfl
      (miniStateOk_returnExpr (e := (.var 4 : MiniExpr 7)) (envOf := readEnv fp 7)
        (Δ := (fuel + 1) * gfPowStepMem m + 18)
        (args := [irred, m, base, e, acc, fuel]) (PostMem := PostMem) hMutB
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmV : (MiniExpr.var 4 : MiniExpr 7).memCost = 8 := rfl
          have hleMax := gfPow_end_le (fuel + 1) fuel m s0.mem.length s.mem.length memBud 18
            (8 + 12) le_rfl hf1.2.2 rfl (by decide)
          exact ⟨hf1, trivial, by rw [hmV]; exact le_trans hleMax hm⟩)
        (fun s s' ⟨hf1, _⟩ _ _ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hres : (trFn fuel).2.2 = gfPowLoop irred m base e acc fuel :=
            gfPowTriple_snd irred m base e acc fuel
          exact ⟨irred, m, base, e, acc, fuel, rfl, by
            change [(trFn fuel).2.2] = [gfPowLoop irred m base e acc fuel]; rw [hres]⟩))
  have hSeq : MiniStateOk lib _ cfg dataBits witBits _ OutPost _ :=
    miniStateOk_seq hSetIdx (miniStateOk_seq hInWhileState hRet)
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 7 s0
      (fun j : Fin 7 => ([irred, m, base, e, acc, fuel] : List ℕ).getD j.1 0) vs cs 0 s ∧
    PreMem s.mem [irred, m, base, e, acc, fuel] ∧ s.mem.length + memBud ≤ cfg.maxMem
  let QExit : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 7) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧
      PostMem s0.mem [irred, m, base, e, acc, fuel] s'.mem res
  have hmm' : ms.mem.length + memBud ≤ cfg.maxMem := hmm
  have htmEq : timeFn [irred, m, base, e, acc, fuel] = gfPowTime m fuel := rfl
  have hmono : MiniStateOk lib
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 6))
        (seqMini (whileMini (condLt.compile 0) loopBody)
          (seqMini ((MiniExpr.var 4 : MiniExpr 7).compile 0) freeFrameProg)))
      cfg dataBits witBits PEntry QExit (gfPowTime m fuel) :=
    hSeq |> miniStateOk_mono (P' := PEntry) (Q' := QExit) (c' := gfPowTime m fuel)
      (fun s ⟨hf, _, hm⟩ =>
        have hlen0 : s.mem.length = s0.mem.length :=
          le_antisymm (Nat.add_zero s0.mem.length ▸ hf.2.2) hf.2.1.1
        ⟨by rw [henv0] at hf; exact hf, by rw [← hlen0]; exact hm⟩)
      (fun s' h => h) (gfPow_total_time_le m fuel)
  rw [← htmEq] at hmono
  exact hmono hext hc hrel hlen hpc
    ⟨hfi, ⟨irred, m, base, e, acc, fuel, rfl, hpLo, hpHi, hbLt, haLt, hm2W, heW, hfW⟩, hmm'⟩
    hcont

/-! ### 14. `gfInv (irred, m, a)` -/

def gfInvMem (m : ℕ) : ℕ :=
  gfPowMem m m + 250

def gfInvTime (m : ℕ) : ℕ :=
  gfPowTime m m + 100

private theorem gfInv_skip_mem (sLen s1Len s0Len P : ℕ)
    (h1 : sLen ≤ s1Len + 26) (h2 : s1Len ≤ s0Len + 12) :
    sLen ≤ s0Len + (P + 195) := by
  omega

private theorem gfInv_call_mem_pre (sLen s0Len m memBud : ℕ)
    (h : sLen ≤ s0Len + 38) (hbm : memBud = gfInvMem m) :
    sLen + 50 + (7 + 4 + 14 * 6 + gfPowMem m m) + 20 ≤ s0Len + memBud := by
  rw [hbm]; dsimp only [gfInvMem]; omega

private theorem gfInv_call_mem_post (sLen s0Len m : ℕ)
    (h : sLen ≤ s0Len + (38 + 50 + (7 + 4 + 14 * 6 + gfPowMem m m) + 12)) :
    sLen ≤ s0Len + (gfPowMem m m + 195) := by
  omega

private theorem gfInv_if_time (T : ℕ) : 13 + (T + 70) + 2 ≤ T + 85 := by omega
private theorem gfInv_total_time (T : ℕ) : 6 + ((T + 85) + 6) ≤ T + 100 := by omega

private theorem gfInv_if_le0 (sLen s0Len P : ℕ) (h : sLen ≤ s0Len + 12) :
    sLen ≤ s0Len + (P + 12) := by
  omega

private theorem gfInv_ret_le {sLen s0Len m memBud : ℕ}
    (h1 : sLen ≤ s0Len + (gfPowMem m m + 195) + 8 + 4) (hbm : memBud = gfInvMem m) :
    sLen ≤ s0Len + memBud := by
  rw [hbm]; dsimp only [gfInvMem]; omega

private theorem gfInv_end_le (sLen s0Len m memBud d extra : ℕ)
    (hs : sLen ≤ s0Len + (gfPowMem m m + d))
    (hde : d + extra ≤ 250) (hbm : memBud = gfInvMem m) :
    sLen + extra ≤ s0Len + memBud := by
  rw [hbm]; dsimp only [gfInvMem]; omega

/-- Multiplicative inverse `a^(2^m - 2)` in `F_{2^m}` (`0 ↦ 0`).
Locals (`K = 4`): `0: irred`, `1: m`, `2: a`, `3: ans`. -/
def gfInvBody (gfPowOff : ℕ) : List MiniInstr :=
  let condExpr : MiniExpr 4 :=
    .bin .band (.bin .lt (.const 0) (.var 2)) (.bin .lt (.const 0) (.var 1))
  let callArgs : List (MiniExpr 4) :=
    [.var 0, .var 1, .var 2, .bin .sub (.bin .shl (.const 1) (.var 1)) (.const 2),
     .const 1, .var 1]
  seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 4).compile 0) (setLocalProg 0 3))
    (seqMini
      (seqMini (condExpr.compile 0)
        (ifJzMini [] (seqMini (compileArgs 0 callArgs)
          (seqMini [⟨.call, gfPowOff⟩] (setLocalProg 0 3)))))
      (seqMini ((MiniExpr.var 3 : MiniExpr 4).compile 0) freeFrameProg))

def gfInvCode (gfPowOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 3 4) (gfInvBody gfPowOff)

theorem gfInv_execOk {lib : List MiniInstr} {gfMulOff gfPowOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hPow : MiniSubSpec (gfPowLoopCode gfMulOff) lib gfPowOff cfg dataBits witBits
      (fun _ args => ∃ irred m base e acc fuel, args = [irred, m, base, e, acc, fuel] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ base < 2 ^ m ∧ acc < 2 ^ m ∧
        2 * m + 1 < cfg.W ∧ e < 2 ^ cfg.W ∧ fuel < 2 ^ cfg.W)
      (fun _ args _ res => ∃ irred m base e acc fuel, args = [irred, m, base, e, acc, fuel] ∧
        res = [gfPowLoop irred m base e acc fuel])
      (fun args => 7 + 4 + 14 * 6 + gfPowMem (args.getD 1 0) (args.getD 5 0))
      (fun args => 2 + 6 * 6 + gfPowTime (args.getD 1 0) (args.getD 5 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (gfInvCode gfPowOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ irred m a, args = [irred, m, a] ∧
            2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ 2 * m + 1 < cfg.W) ∧
          s.mem.length + (4 + 4 + 14 * 3 + gfInvMem (args.getD 1 0)) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (4 + 4 + 14 * 3 + gfInvMem (args.getD 1 0)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ irred m a, args = [irred, m, a] ∧ res = [gfInv irred m a]))
        (fun _ => 2 + 6 * 3 + gfInvTime (args.getD 1 0)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ irred m a, args = [irred, m, a] ∧
      2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ 2 * m + 1 < cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ irred m a, args = [irred, m, a] ∧ res = [gfInv irred m a]
  let memFn : List ℕ → ℕ := fun args => gfInvMem (args.getD 1 0)
  let timeFn : List ℕ → ℕ := fun args => gfInvTime (args.getD 1 0)
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 3) (K := 4)
    memFn timeFn (body := gfInvBody gfPowOff) (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, _, _, h, _⟩ => by rw [h]; rfl)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  rcases hpre with ⟨irred, m, a, hargs, hpLo, hpHi, haLt, hm2W⟩
  subst hargs
  have hmW : m < cfg.W := by omega
  have hmLtPowW : m < 2 ^ cfg.W := lt_trans hmW (Nat.lt_two_pow_self (n := cfg.W))
  have hpowMW : 2 ^ m < 2 ^ cfg.W := Nat.pow_lt_pow_right (by decide) hmW
  let memBud := gfInvMem m
  let envFn : ℕ → Fin 4 → ℕ := fun ans j =>
    match j.1 with | 0 => irred | 1 => m | 2 => a | _ => ans
  have henv0 : (fun j : Fin 4 => ([irred, m, a] : List ℕ).getD j.1 0) = envFn 0 := by
    funext j; fin_cases j <;> rfl
  have hSetAns : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 4).compile 0) (setLocalProg 0 3))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 4 s0 (envFn 0) vs cs 0 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s => FrameInv cfg Mut dataBits witBits fp 4 s0 (envFn 0) vs cs 12 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) 6 :=
    miniStateOk_setVar (i := (3 : Fin 4)) (e := (.const 0 : MiniExpr 4)) (envOf := readEnv fp 4)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 0 : MiniExpr 4).memCost = 2 := rfl
        have hle0 : s.mem.length ≤ s0.mem.length + (gfPowMem m m + 0) :=
          le_trans hf1.2.2 (Nat.add_le_add_left (Nat.zero_le _) _)
        have hle := gfInv_end_le s.mem.length s0.mem.length m memBud 0 (2 + 14)
          hle0 (by decide) rfl
        exact ⟨hf1, Nat.two_pow_pos _, by rw [hmc]; exact le_trans hle hm⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : (MiniExpr.const 0 : MiniExpr 4).eval cfg witBits s.mem (envFn 0) = 0 := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn 0) (3 : Fin 4) 0 = envFn 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : (MiniExpr.const 0 : MiniExpr 4).memCost = 2 := rfl
        exact ⟨⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; exact h1⟩, hm⟩)
  let condExpr : MiniExpr 4 :=
    .bin .band (.bin .lt (.const 0) (.var 2)) (.bin .lt (.const 0) (.var 1))
  let callArgs : List (MiniExpr 4) :=
    [.var 0, .var 1, .var 2, .bin .sub (.bin .shl (.const 1) (.var 1)) (.const 2),
     .const 1, .var 1]
  let PostIf : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 4 s0 (envFn (gfInv irred m a)) vs cs
      (gfPowMem m m + 195) s ∧ s0.mem.length + memBud ≤ cfg.maxMem
  have hSkip : MiniStateOk lib [] cfg dataBits witBits
      (fun s => ∃ s1,
        (FrameInv cfg Mut dataBits witBits fp 4 s0 (envFn 0) vs cs 12 s1 ∧
          s0.mem.length + memBud ≤ cfg.maxMem) ∧
        condExpr.eval cfg witBits s1.mem (readEnv fp 4 s1) = 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp 4 (readEnv fp 4 s1) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + condExpr.memCost)
      PostIf 0 :=
    miniStateOk_mono
      (fun s ⟨s1, ⟨hf1, hm⟩, hcz, hfs, hfr, hml⟩ => by
        have henv1 : readEnv fp 4 s1 = envFn 0 := miniFrameOk_readEnv_eq hf1.1
        have hfail : a = 0 ∨ m = 0 := by
          rw [henv1] at hcz
          have hev : condExpr.eval cfg witBits s1.mem (envFn 0) =
              ((if 0 < a then 1 else 0) &&& (if 0 < m then 1 else 0)) := rfl
          rw [hev] at hcz
          by_cases ha0 : a = 0
          · exact Or.inl ha0
          · by_cases hm0 : m = 0
            · exact Or.inr hm0
            · rw [if_pos (Nat.pos_of_ne_zero ha0), if_pos (Nat.pos_of_ne_zero hm0)] at hcz
              cases hcz
        have hinv0 : gfInv irred m a = 0 := if_pos hfail
        have hmc : condExpr.memCost = 26 := rfl
        have hle : s.mem.length ≤ s0.mem.length + (gfPowMem m m + 195) := by
          rw [hmc] at hml
          exact gfInv_skip_mem s.mem.length s1.mem.length s0.mem.length (gfPowMem m m)
            hml hf1.2.2
        refine ⟨⟨?_, memFrame_false_to_frameMut hf1.2.1 hfr, hle⟩, hm⟩
        rw [hinv0]; rw [henv1] at hfs; exact hfs)
      (fun _ h => h) le_rfl (miniStateOk_nil (lib := lib))
  have hCall : MiniStateOk lib
      (seqMini (compileArgs 0 callArgs) (seqMini [⟨.call, gfPowOff⟩] (setLocalProg 0 3)))
      cfg dataBits witBits
      (fun s => ∃ s1,
        (FrameInv cfg Mut dataBits witBits fp 4 s0 (envFn 0) vs cs 12 s1 ∧
          s0.mem.length + memBud ≤ cfg.maxMem) ∧
        condExpr.eval cfg witBits s1.mem (readEnv fp 4 s1) ≠ 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp 4 (readEnv fp 4 s1) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + condExpr.memCost)
      PostIf (gfPowTime m m + 70) :=
    miniStateOk_callSet hPow
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, _, _, h⟩ => by rw [h]; rfl)
      (i := (3 : Fin 4)) (argEs := callArgs) (envOf := readEnv fp 4)
      (maxExtra := 7 + 4 + 14 * 6 + gfPowMem m m)
      (maxTime := 2 + 6 * 6 + gfPowTime m m)
      (fun s ⟨s1, ⟨hf1, hm⟩, hcnz, hfs, hfr, hml⟩ => by
        have henv1 : readEnv fp 4 s1 = envFn 0 := miniFrameOk_readEnv_eq hf1.1
        have henv : readEnv fp 4 s = envFn 0 := (miniFrameOk_readEnv_eq hfs).trans henv1
        rw [henv]
        have hnz : a ≠ 0 ∧ m ≠ 0 := by
          rw [henv1] at hcnz
          have hev : condExpr.eval cfg witBits s1.mem (envFn 0) =
              ((if 0 < a then 1 else 0) &&& (if 0 < m then 1 else 0)) := rfl
          rw [hev] at hcnz
          by_cases ha0 : a = 0
          · rw [if_neg (by omega), Nat.zero_and] at hcnz; exact absurd rfl hcnz
          · by_cases hm0 : m = 0
            · rw [if_pos (Nat.pos_of_ne_zero ha0), if_neg (by omega), Nat.and_zero] at hcnz
              exact absurd rfl hcnz
            · exact ⟨ha0, hm0⟩
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hnz.2
        have h2m : 1 < 2 ^ m := Nat.one_lt_two_pow hnz.2
        have h1W : 1 < 2 ^ cfg.W :=
          lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
        have hsh : 1 <<< envFn 0 1 < 2 ^ cfg.W := by
          change 1 <<< m < 2 ^ cfg.W; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hpowMW
        have has : argsSafe cfg witBits s.mem (envFn 0) callArgs :=
          ⟨trivial, trivial, trivial,
            ⟨isMiniBinOp_sub, ⟨isMiniBinOp_shl, h1W, trivial, Or.inr hsh⟩,
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5), trivial⟩,
            h1W, trivial, trivial⟩
        have hevA : evalArgs cfg witBits s.mem (envFn 0) callArgs =
            [irred, m, a, 2 ^ m - 2, 1, m] := by
          change [irred, m, a, 1 <<< m - 2, 1, m] = _
          rw [Nat.shiftLeft_eq, Nat.one_mul]
        have hmcC : condExpr.memCost = 26 := rfl
        have hmcA : argsMemCost callArgs = 50 := rfl
        have hsLen : s.mem.length ≤ s0.mem.length + 38 := by
          have := hf1.2.2; rw [hmcC] at hml; omega
        have hpreMem := gfInv_call_mem_pre s.mem.length s0.mem.length m memBud hsLen rfl
        have hfAll : FrameInv cfg Mut dataBits witBits fp 4 s0 (readEnv fp 4 s) vs cs 38 s :=
          ⟨by rw [miniFrameOk_readEnv_eq hfs]; exact hfs,
           memFrame_false_to_frameMut hf1.2.1 hfr, hsLen⟩
        rw [henv] at hfAll
        refine ⟨hfAll, has, ?_, ?_, ?_, ?_⟩
        · rw [hevA]; refine ⟨irred, m, a, 2 ^ m - 2, 1, m, rfl, hpLo, hpHi, haLt, h2m, hm2W,
            lt_trans (by omega : 2 ^ m - 2 < 2 ^ m) hpowMW, hmLtPowW⟩
        · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
        · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
        · rw [hevA, hmcA]; dsimp only [List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]; exact le_trans hpreMem hm)
      (fun s s' rv ⟨s1, ⟨hf1, hm⟩, hcnz, hfs, hfr, hml⟩ hf' _ hp' => by
        have henv1 : readEnv fp 4 s1 = envFn 0 := miniFrameOk_readEnv_eq hf1.1
        have henv : readEnv fp 4 s = envFn 0 := (miniFrameOk_readEnv_eq hfs).trans henv1
        rw [henv] at hf' hp'
        have hnz : a ≠ 0 ∧ m ≠ 0 := by
          rw [henv1] at hcnz
          have hev : condExpr.eval cfg witBits s1.mem (envFn 0) =
              ((if 0 < a then 1 else 0) &&& (if 0 < m then 1 else 0)) := rfl
          rw [hev] at hcnz
          by_cases ha0 : a = 0
          · rw [if_neg (by omega), Nat.zero_and] at hcnz; exact absurd rfl hcnz
          · by_cases hm0 : m = 0
            · rw [if_pos (Nat.pos_of_ne_zero ha0), if_neg (by omega), Nat.and_zero] at hcnz
              exact absurd rfl hcnz
            · exact ⟨ha0, hm0⟩
        have hinvEq : gfInv irred m a = gfPowLoop irred m a (2 ^ m - 2) 1 m := by
          dsimp only [gfInv]; rw [if_neg (not_or.mpr hnz)]
        rcases hp' with ⟨ir', m', b', e', ac', fu', hargsEq, hresEq⟩
        have hargsEq' : [irred, m, a, 2 ^ m - 2, 1, m] = [ir', m', b', e', ac', fu'] := by
          have hevA' : evalArgs cfg witBits s.mem (envFn 0) callArgs =
              [irred, m, a, 2 ^ m - 2, 1, m] := by
            change [irred, m, a, 1 <<< m - 2, 1, m] = _
            rw [Nat.shiftLeft_eq, Nat.one_mul]
          rw [hevA'] at hargsEq; exact hargsEq
        obtain ⟨hirEq, hmEq, hbEq, heEq, hacEq, hfuEq⟩ := list6_eq_inj hargsEq'
        subst hirEq; subst hmEq; subst hbEq; subst heEq; subst hacEq; subst hfuEq
        have hrv : rv = gfInv irred m a := by
          have hhd := congrArg List.head? hresEq
          rw [← hinvEq] at hhd
          cases hhd; rfl
        subst hrv
        have hupd : Function.update (envFn 0) (3 : Fin 4) (gfInv irred m a) =
            envFn (gfInv irred m a) := by funext j; fin_cases j <;> rfl
        rw [hupd] at hf'
        have hmcA : argsMemCost callArgs = 50 := rfl
        have hs' : s'.mem.length ≤ s0.mem.length + (gfPowMem m m + 195) := by
          have h1 := hf'.2.2; rw [hmcA] at h1
          exact gfInv_call_mem_post s'.mem.length s0.mem.length m h1
        exact ⟨⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have htc : argsTimeCost callArgs = 25 := rfl
            rw [htc]
            set P := gfPowTime m m
            omega)
  have hIf : MiniStateOk lib
      (seqMini (condExpr.compile 0) (ifJzMini [] (seqMini (compileArgs 0 callArgs)
        (seqMini [⟨.call, gfPowOff⟩] (setLocalProg 0 3)))))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 4 s0 (envFn 0) vs cs 12 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      PostIf (gfPowTime m m + 85) :=
    miniStateOk_ifExpr (readEnv fp 4) condExpr vs cs
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : condExpr.safe cfg witBits s.mem (envFn 0) :=
          ⟨isMiniBinOp_band, ⟨isMiniBinOp_lt, Nat.two_pow_pos _, trivial, trivial⟩,
            ⟨isMiniBinOp_lt, Nat.two_pow_pos _, trivial, trivial⟩, trivial⟩
        have hmc : condExpr.memCost = 26 := rfl
        have hle0 := gfInv_if_le0 s.mem.length s0.mem.length (gfPowMem m m) hf1.2.2
        have hle := gfInv_end_le s.mem.length s0.mem.length m memBud 12 (26 + 12)
          hle0 (by decide) rfl
        exact ⟨hf1.1, hsafe, by rw [hmc]; exact le_trans hle hm⟩)
      hSkip hCall
      (fun s ⟨hf1, hm⟩ => ⟨hf1.1.1.hLen,
        le_trans (gfInv_end_le s.mem.length s0.mem.length m memBud 195 4
          hf1.2.2 (by decide) rfl) hm⟩)
      (fun s pc' ⟨hf1, hm⟩ => ⟨frameInv_with_pc pc' hf1, hm⟩)
    |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by have htc : condExpr.timeCost = 13 := rfl
          rw [htc, Nat.zero_max]
          exact gfInv_if_time (gfPowTime m m))
  let OutPost : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 4) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [irred, m, a] s'.mem res
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 3 : MiniExpr 4).compile 0) freeFrameProg)
      cfg dataBits witBits PostIf OutPost 6 :=
    miniStateOk_mono (P' := PostIf) (Q' := OutPost) (fun _ h => h)
      (fun s' h => by
        rcases h with ⟨res, hok, hfr, hml, hp⟩
        have hmV : (MiniExpr.var 3 : MiniExpr 4).memCost = 8 := rfl
        rw [hmV] at hml
        exact ⟨res, hok, hfr, gfInv_ret_le hml rfl, hp⟩) le_rfl
      (miniStateOk_returnExpr (e := (.var 3 : MiniExpr 4)) (envOf := readEnv fp 4)
        (Δ := gfPowMem m m + 195) (args := [irred, m, a]) (PostMem := PostMem) hMutB
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmV : (MiniExpr.var 3 : MiniExpr 4).memCost = 8 := rfl
          have hleMax := gfInv_end_le s.mem.length s0.mem.length m memBud 195 (8 + 12)
            hf1.2.2 (by decide) rfl
          exact ⟨hf1, trivial, by rw [hmV]; exact le_trans hleMax hm⟩)
        (fun s s' ⟨hf1, _⟩ _ _ => by
          rw [miniFrameOk_readEnv_eq hf1.1]; exact ⟨irred, m, a, rfl, rfl⟩))
  have hSeq : MiniStateOk lib _ cfg dataBits witBits _ OutPost _ :=
    miniStateOk_seq hSetAns (miniStateOk_seq hIf hRet)
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 4 s0
      (fun j : Fin 4 => ([irred, m, a] : List ℕ).getD j.1 0) vs cs 0 s ∧
    PreMem s.mem [irred, m, a] ∧ s.mem.length + memBud ≤ cfg.maxMem
  let QExit : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 4) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [irred, m, a] s'.mem res
  have hmm' : ms.mem.length + memBud ≤ cfg.maxMem := hmm
  have htmEq : timeFn [irred, m, a] = gfInvTime m := rfl
  have hmono : MiniStateOk lib
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 4).compile 0) (setLocalProg 0 3))
        (seqMini (seqMini (condExpr.compile 0) (ifJzMini [] (seqMini (compileArgs 0 callArgs)
          (seqMini [⟨.call, gfPowOff⟩] (setLocalProg 0 3)))))
          (seqMini ((MiniExpr.var 3 : MiniExpr 4).compile 0) freeFrameProg)))
      cfg dataBits witBits PEntry QExit (gfInvTime m) :=
    hSeq |> miniStateOk_mono (P' := PEntry) (Q' := QExit) (c' := gfInvTime m)
      (fun s ⟨hf, _, hm⟩ =>
        have hlen0 : s.mem.length = s0.mem.length :=
          le_antisymm (Nat.add_zero s0.mem.length ▸ hf.2.2) hf.2.1.1
        ⟨by rw [henv0] at hf; exact hf, by rw [← hlen0]; exact hm⟩)
      (fun s' h => h) (by dsimp only [gfInvTime]; exact gfInv_total_time (gfPowTime m m))
  rw [← htmEq] at hmono
  exact hmono hext hc hrel hlen hpc ⟨hfi, ⟨irred, m, a, rfl, hpLo, hpHi, haLt, hm2W⟩, hmm'⟩
    hcont

/-! ### 15. `evalGFPolyMem (irred, m, ptr, len, t)` -/

def evalGFPolyLoop (irred m : ℕ) (f : ℕ → ℕ) (t : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | rem + 1, acc => evalGFPolyLoop irred m f t rem ((gfMul irred m acc t) ^^^ f rem)

theorem evalGFPolyLoop_eq (irred m : ℕ) (f : ℕ → ℕ) (t len acc : ℕ) :
    ((List.range len).map f).foldr (fun c a => (gfMul irred m a t) ^^^ c) acc =
      evalGFPolyLoop irred m f t len acc := by
  induction len generalizing acc with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.foldr_append]
    exact ih ((gfMul irred m acc t) ^^^ f k)

theorem evalGFPolyLoop_lt {irred m : ℕ} {f : ℕ → ℕ} {t rem acc : ℕ}
    (hpLo : 2 ^ m ≤ irred) (hpHi : irred < 2 ^ (m + 1))
    (ha : acc < 2 ^ m) (hf : ∀ j, j < rem → f j < 2 ^ m) :
    evalGFPolyLoop irred m f t rem acc < 2 ^ m := by
  induction rem generalizing acc with
  | zero => exact ha
  | succ k ih =>
    exact ih (Nat.xor_lt_two_pow (gfMul_lt hpLo hpHi) (hf k (Nat.lt_succ_self k)))
      (fun j hj => hf j (Nat.lt_trans hj (Nat.lt_succ_self k)))

def evalGFPolyStepMem (m : ℕ) : ℕ :=
  m * 370 + 600

def evalGFPolyMem (m len : ℕ) : ℕ :=
  (len + 1) * evalGFPolyStepMem m + 160

def evalGFPolyStepTime (m : ℕ) : ℕ :=
  m * 198 + 380

def evalGFPolyTime (m len : ℕ) : ℕ :=
  80 + (len + 1) * evalGFPolyStepTime m

private theorem evalGFPoly_add0 (a b m : ℕ) (h : a ≤ b + 30) :
    a ≤ b + (0 + 1) * evalGFPolyStepMem m := by
  dsimp only [evalGFPolyStepMem]; omega

private theorem evalGFPoly_pre_step_le (k len m s0Len sLen memBud a extra : ℕ)
    (hk : k < len) (hs : sLen ≤ s0Len + ((k + 1) * evalGFPolyStepMem m + a))
    (ha : a + extra ≤ 40) (hbm : memBud = evalGFPolyMem m len) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : k + 2 ≤ len + 1 := by omega
  have h2 : (k + 1) * evalGFPolyStepMem m + evalGFPolyStepMem m ≤
      (len + 1) * evalGFPolyStepMem m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  have h3 : 40 ≤ evalGFPolyStepMem m := by dsimp only [evalGFPolyStepMem]; omega
  rw [hbm]; dsimp only [evalGFPolyMem]; omega

private theorem evalGFPoly_add5_le (s R a b c d G : ℕ) (h : a + b + c + d ≤ G) :
    s + (R + a) + b + c + d ≤ s + (R + G) := by
  omega

private theorem evalGFPoly_add3_le (s R a b G : ℕ) (h : a + b ≤ G) :
    s + (R + a) + b ≤ s + (R + G) := by
  omega

private theorem evalGFPoly_dec_post (sLen s0Len R : ℕ)
    (h : sLen ≤ s0Len + (R + 12) + 12 + 10) : sLen ≤ s0Len + (R + 36) := by
  omega

private theorem evalGFPoly_call_mem (k len m s0Len sLen memBud : ℕ)
    (hk : k < len) (hs : sLen ≤ s0Len + ((k + 1) * evalGFPolyStepMem m + 36))
    (hbm : memBud = evalGFPolyMem m len) :
    sLen + 32 + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 20 ≤ s0Len + memBud := by
  have h1 : k + 2 ≤ len + 1 := by omega
  have h2 : (k + 1) * evalGFPolyStepMem m + evalGFPolyStepMem m ≤
      (len + 1) * evalGFPolyStepMem m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  have h3 : 36 + 32 + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 20 ≤ evalGFPolyStepMem m := by
    dsimp only [evalGFPolyStepMem]; omega
  rw [hbm]; dsimp only [evalGFPolyMem]
  have hA := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hs 32)
    (5 + 4 + 14 * 4 + (m * 370 + 360))) 20
  have hB := evalGFPoly_add5_le s0Len ((k + 1) * evalGFPolyStepMem m) 36 32
    (5 + 4 + 14 * 4 + (m * 370 + 360)) 20 (evalGFPolyStepMem m) h3
  exact le_trans hA (le_trans hB (le_trans (Nat.add_le_add_left h2 s0Len)
    (Nat.add_le_add_left (Nat.le_add_right _ 160) s0Len)))

private theorem evalGFPoly_xor_mem_le (k len m s0Len sLen memBud : ℕ)
    (hk : k < len)
    (hs : sLen ≤ s0Len + ((k + 1) * evalGFPolyStepMem m + (m * 370 + 505)))
    (hbm : memBud = evalGFPolyMem m len) :
    sLen + (30 + 14) ≤ s0Len + memBud := by
  have h1 : k + 2 ≤ len + 1 := by omega
  have h2 : (k + 1) * evalGFPolyStepMem m + evalGFPolyStepMem m ≤
      (len + 1) * evalGFPolyStepMem m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  have h3 : (m * 370 + 505) + (30 + 14) ≤ evalGFPolyStepMem m := by
    dsimp only [evalGFPolyStepMem]; omega
  rw [hbm]; dsimp only [evalGFPolyMem]
  have hA := Nat.add_le_add_right hs (30 + 14)
  have hB := evalGFPoly_add3_le s0Len ((k + 1) * evalGFPolyStepMem m)
    (m * 370 + 505) (30 + 14) (evalGFPolyStepMem m) h3
  exact le_trans hA (le_trans hB (le_trans (Nat.add_le_add_left h2 s0Len)
    (Nat.add_le_add_left (Nat.le_add_right _ 160) s0Len)))

private theorem evalGFPoly_post_call_eq (R C : ℕ) :
    R + 36 + 32 + (5 + 4 + 14 * 4 + (C + 360)) + 12 = R + (C + 505) := by
  omega

private theorem evalGFPoly_xor_succ (k m s0Len sLen : ℕ)
    (hs : sLen ≤ s0Len + ((k + 1) * evalGFPolyStepMem m + (m * 370 + 505)) + 30 + 10) :
    sLen ≤ s0Len + (k + 2) * evalGFPolyStepMem m := by
  have h3 : (m * 370 + 505) + 30 + 10 ≤ evalGFPolyStepMem m := by
    dsimp only [evalGFPolyStepMem]; omega
  rw [Nat.succ_mul (k + 1)]
  set R := (k + 1) * evalGFPolyStepMem m
  set G := evalGFPolyStepMem m
  set C := m * 370 + 505
  omega

private theorem evalGFPoly_end_le (k len m s0Len sLen memBud d extra : ℕ)
    (hk : k ≤ len + 1) (hs : sLen ≤ s0Len + (k * evalGFPolyStepMem m + d))
    (hbm : memBud = evalGFPolyMem m len) (hde : d + extra ≤ 160) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : k * evalGFPolyStepMem m ≤ (len + 1) * evalGFPolyStepMem m :=
    Nat.mul_le_mul_right _ hk
  rw [hbm]; dsimp only [evalGFPolyMem]; omega

private theorem evalGFPoly_total_time_le (m len : ℕ) :
    6 + (9 + ((len + 1) * (6 + (evalGFPolyStepTime m - 15) + 2) + 6)) ≤
      evalGFPolyTime m len := by
  have h1 : (len + 1) * (6 + (evalGFPolyStepTime m - 15) + 2) ≤
      (len + 1) * evalGFPolyStepTime m := by
    apply Nat.mul_le_mul_left; dsimp only [evalGFPolyStepTime]; omega
  dsimp only [evalGFPolyTime]; omega

/-- Evaluate polynomial `coeffs[ptr .. ptr + len)` in `F_{2^m}` at `t` using Horner's rule.
Locals (`K = 7`): `0: irred`, `1: m`, `2: ptr`, `3: len`, `4: t`, `5: acc`, `6: rem`. -/
def evalGFPolyMemBody (gfMulOff : ℕ) : List MiniInstr :=
  let mulArgs : List (MiniExpr 7) := [.var 0, .var 1, .var 5, .var 4]
  let xorExpr : MiniExpr 7 := .bin .bxor (.var 5) (.load (.bin .add (.var 2) (.var 6)))
  let loopBody : List MiniInstr :=
    seqMini
      (seqMini ((MiniExpr.bin .sub (.var 6) (.const 1) : MiniExpr 7).compile 0)
        (setLocalProg 0 6))
      (seqMini
        (seqMini (compileArgs 0 mulArgs) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 5)))
        (seqMini (xorExpr.compile 0) (setLocalProg 0 5)))
  seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 5))
    (seqMini (seqMini ((MiniExpr.var 3 : MiniExpr 7).compile 0) (setLocalProg 0 6))
      (seqMini
        (whileMini ((MiniExpr.bin .lt (.const 0) (.var 6) : MiniExpr 7).compile 0) loopBody)
        (seqMini ((MiniExpr.var 5 : MiniExpr 7).compile 0) freeFrameProg)))

def evalGFPolyMemCode (gfMulOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 5 7) (evalGFPolyMemBody gfMulOff)

theorem evalGFPolyMem_execOk {lib : List MiniInstr} {mulOff modOff gfMulOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hGfMul : MiniSubSpec (gfMulCode mulOff modOff) lib gfMulOff cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (evalGFPolyMemCode gfMulOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
            2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < cfg.W ∧
            len < 2 ^ cfg.W ∧ ptr + len < 2 ^ cfg.W ∧
            (∀ j, j < len → ptr + j < s.mem.length ∧ ptr + j ≠ cfg.M ∧
              s.mem.getD (ptr + j) 0 < 2 ^ m)) ∧
          s.mem.length +
            (7 + 4 + 14 * 5 + evalGFPolyMem (args.getD 1 0) (args.getD 3 0)) + 4 ≤
            cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length +
            (7 + 4 + 14 * 5 + evalGFPolyMem (args.getD 1 0) (args.getD 3 0)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧ res.length = 1 ∧
            ((∀ j, j < len → ptr + j < s.mem.length ∧ ptr + j ≠ cfg.M ∧
              s.mem.getD (ptr + j) 0 < 2 ^ m) →
              res = [evalGFPoly irred m
                ((List.range len).map fun j => s.mem.getD (ptr + j) 0) t])))
        (fun _ => 2 + 6 * 5 + evalGFPolyTime (args.getD 1 0) (args.getD 3 0)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun m0 args =>
    ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
      2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < cfg.W ∧
      len < 2 ^ cfg.W ∧ ptr + len < 2 ^ cfg.W ∧
      (∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m)
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun m0 args _ res =>
    ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧ res.length = 1 ∧
      ((∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m) →
        res = [evalGFPoly irred m ((List.range len).map fun j => m0.getD (ptr + j) 0) t])
  let memFn : List ℕ → ℕ := fun args => evalGFPolyMem (args.getD 1 0) (args.getD 3 0)
  let timeFn : List ℕ → ℕ := fun args => evalGFPolyTime (args.getD 1 0) (args.getD 3 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 5) (K := 7)
    memFn timeFn (body := evalGFPolyMemBody gfMulOff)
    (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, _, _, _, _, h, _⟩ => by rw [h]; rfl)
    (fun Mut args vs cs fp orig s0 _ _ hfpOrig hfpK hMutB hfrOrig hPreOrig => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hmm⟩ hcont
  rcases hPreOrig with ⟨irred, m, ptr, len, t, hargs, hpLo, hpHi, htLt, hm2W, hlenW, hplW, hPtr⟩
  subst hargs
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hmW : m < cfg.W := by omega
  have hpowMW : 2 ^ m < 2 ^ cfg.W := Nat.pow_lt_pow_right (by decide) hmW
  let f : ℕ → ℕ := fun j => orig.mem.getD (ptr + j) 0
  let target : ℕ := evalGFPoly irred m ((List.range len).map f) t
  let memBud := evalGFPolyMem m len
  let envFn : ℕ → ℕ → Fin 7 → ℕ := fun acc rem j =>
    match j.1 with | 0 => irred | 1 => m | 2 => ptr | 3 => len | 4 => t | 5 => acc | _ => rem
  have henv0 : (fun j : Fin 7 => ([irred, m, ptr, len, t] : List ℕ).getD j.1 0) =
      envFn 0 0 := by funext j; fin_cases j <;> rfl
  have hSetAcc : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 5))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0) vs cs 0 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0) vs cs 12 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) 6 :=
    miniStateOk_setVar (i := (5 : Fin 7)) (e := (.const 0 : MiniExpr 7)) (envOf := readEnv fp 7)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
        have hle0 : s.mem.length ≤ s0.mem.length + (0 * evalGFPolyStepMem m + 0) := by
          rw [Nat.zero_mul, Nat.zero_add]; exact hf1.2.2
        have hle := evalGFPoly_end_le 0 len m s0.mem.length s.mem.length memBud 0 (2 + 14)
          (Nat.zero_le _) hle0 rfl (by decide)
        exact ⟨hf1, Nat.two_pow_pos _, by rw [hmc]; exact le_trans hle hm⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : (MiniExpr.const 0 : MiniExpr 7).eval cfg witBits s.mem (envFn 0 0) = 0 := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn 0 0) (5 : Fin 7) 0 = envFn 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
        exact ⟨⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; exact h1⟩, hm⟩)
  have hSetRem : MiniStateOk lib
      (seqMini ((MiniExpr.var 3 : MiniExpr 7).compile 0) (setLocalProg 0 6))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0) vs cs 12 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 len) vs cs 30 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) 9 :=
    miniStateOk_setVar (i := (6 : Fin 7)) (e := (.var 3 : MiniExpr 7)) (envOf := readEnv fp 7)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.var 3 : MiniExpr 7).memCost = 8 := rfl
        have hle := evalGFPoly_end_le 0 len m s0.mem.length s.mem.length memBud 12 (8 + 14)
          (Nat.zero_le _) (by rw [Nat.zero_mul]; exact hf1.2.2) rfl (by decide)
        exact ⟨hf1, trivial, by rw [hmc]; exact le_trans hle hm⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : (MiniExpr.var 3 : MiniExpr 7).eval cfg witBits s.mem (envFn 0 0) = len := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn 0 0) (6 : Fin 7) len = envFn 0 len := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : (MiniExpr.var 3 : MiniExpr 7).memCost = 8 := rfl
        exact ⟨⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; omega⟩, hm⟩)
  let InInv : MiniState → Prop := fun s =>
    ∃ rem acc, rem ≤ len ∧ evalGFPolyLoop irred m f t rem acc = target ∧ acc < 2 ^ m ∧
      FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn acc rem) vs cs
        ((len - rem + 1) * evalGFPolyStepMem m) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let InBodyPreAt : ℕ → ℕ → MiniState → Prop := fun rem acc s =>
    0 < rem ∧ rem ≤ len ∧ evalGFPolyLoop irred m f t rem acc = target ∧ acc < 2 ^ m ∧
      FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn acc rem) vs cs
        ((len - rem + 1) * evalGFPolyStepMem m + 12) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let InBodyPre : MiniState → Prop := fun s => ∃ rem acc, InBodyPreAt rem acc s
  let InPost : MiniState → Prop := fun s =>
    ∃ acc, acc = target ∧
      FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn acc 0) vs cs
        ((len + 1) * evalGFPolyStepMem m + 12) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let InVar : MiniState → ℕ := fun s => readEnv fp 7 s (6 : Fin 7)
  let mulArgs : List (MiniExpr 7) := [.var 0, .var 1, .var 5, .var 4]
  let xorExpr : MiniExpr 7 := .bin .bxor (.var 5) (.load (.bin .add (.var 2) (.var 6)))
  let loopBody : List MiniInstr :=
    seqMini
      (seqMini ((MiniExpr.bin .sub (.var 6) (.const 1) : MiniExpr 7).compile 0)
        (setLocalProg 0 6))
      (seqMini
        (seqMini (compileArgs 0 mulArgs) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 5)))
        (seqMini (xorExpr.compile 0) (setLocalProg 0 5)))
  have hInBody : MiniExecBlockOk lib loopBody cfg dataBits witBits
      InBodyPre (fun sc s' => InInv s' ∧ InVar s' < InVar sc)
      (fun _ => evalGFPolyStepTime m - 15) := by
    intro cB heB offB msB bB remB hcB hrelB hlenB hpcB
      ⟨rem, acc, hpos, hleLen, hevEq, haLt, hfB0, hmB0⟩ hcB0
    have hvar0 : InVar msB = rem := by
      dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfB0.1]; rfl
    let k := len - rem
    let rem' := rem - 1
    have hkLt : k < len := by dsimp only [k]; omega
    have hremEq : rem = rem' + 1 := by omega
    let prodAcc := gfMul irred m acc t
    let accNext := prodAcc ^^^ f rem'
    let MidRem : MiniState → Prop := fun s =>
      FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn acc rem') vs cs
        ((k + 1) * evalGFPolyStepMem m + 36) s ∧ s0.mem.length + memBud ≤ cfg.maxMem
    have hDecRem : MiniStateOk lib
        (seqMini ((MiniExpr.bin .sub (.var 6) (.const 1) : MiniExpr 7).compile 0)
          (setLocalProg 0 6))
        cfg dataBits witBits (InBodyPreAt rem acc) MidRem 11 :=
      miniStateOk_setVar (i := (6 : Fin 7))
        (e := (.bin .sub (.var 6) (.const 1) : MiniExpr 7)) (envOf := readEnv fp 7)
        (fun s ⟨_, _, _, _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmc : (MiniExpr.bin .sub (.var 6) (.const 1) : MiniExpr 7).memCost = 12 := rfl
          have hle := evalGFPoly_pre_step_le k len m s0.mem.length s.mem.length memBud 12
            (12 + 14) hkLt hf1.2.2 (by decide) rfl
          exact ⟨hf1, ⟨isMiniBinOp_sub, trivial, h1W, trivial⟩,
            by rw [hmc]; exact le_trans hle hm⟩)
        (fun s s' ⟨_, _, _, _, hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.bin .sub (.var 6) (.const 1) : MiniExpr 7).eval cfg witBits s.mem
              (envFn acc rem) = rem' := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn acc rem) (6 : Fin 7) rem' = envFn acc rem' := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : (MiniExpr.bin .sub (.var 6) (.const 1) : MiniExpr 7).memCost = 12 := rfl
          have h1 := hfi.2.2; rw [hmc] at h1
          exact ⟨⟨hfi.1, hfi.2.1, evalGFPoly_dec_post s'.mem.length s0.mem.length
            ((k + 1) * evalGFPolyStepMem m) h1⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    let MidMul : MiniState → Prop := fun s =>
      FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn prodAcc rem') vs cs
        ((k + 1) * evalGFPolyStepMem m + (m * 370 + 505)) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hMul : MiniStateOk lib
        (seqMini (compileArgs 0 mulArgs) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 5)))
        cfg dataBits witBits MidRem MidMul (m * 198 + 311) :=
      miniStateOk_callSet hGfMul
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, h⟩ => by rw [h]; rfl)
        (i := (5 : Fin 7)) (argEs := mulArgs) (envOf := readEnv fp 7)
        (maxExtra := 5 + 4 + 14 * 4 + (m * 370 + 360))
        (maxTime := 2 + 6 * 4 + (m * 198 + 262))
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hevA : evalArgs cfg witBits s.mem (envFn acc rem') mulArgs =
              [irred, m, acc, t] := rfl
          have has : argsSafe cfg witBits s.mem (envFn acc rem') mulArgs :=
            ⟨trivial, trivial, trivial, trivial, trivial⟩
          have hmcA : argsMemCost mulArgs = 32 := rfl
          have hpre := evalGFPoly_call_mem k len m s0.mem.length s.mem.length memBud
            hkLt hf1.2.2 rfl
          refine ⟨hf1, has, ?_, ?_, ?_, ?_⟩
          · rw [hevA]; exact ⟨irred, m, acc, t, rfl, hpLo, hpHi, haLt, htLt, hm2W⟩
          · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
          · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
          · rw [hevA, hmcA]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_trans hpre hm)
        (fun s s' rv ⟨hf1, hm⟩ hf' _ hp' => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hf' hp'
          rcases hp' with ⟨ir', m', a', b', hargsEq, hresEq⟩
          have hargsEq' : [irred, m, acc, t] = [ir', m', a', b'] := hargsEq
          obtain ⟨hirEq, hmEq, haEq, hbEq⟩ := list4_eq_inj hargsEq'
          subst hirEq; subst hmEq; subst haEq; subst hbEq
          have hrv : rv = prodAcc := by
            have hhd := congrArg List.head? hresEq; cases hhd; rfl
          subst hrv
          have hupd : Function.update (envFn acc rem') (5 : Fin 7) prodAcc =
              envFn prodAcc rem' := by funext j; fin_cases j <;> rfl
          rw [hupd] at hf'
          have hmcA : argsMemCost mulArgs = 32 := rfl
          have hs' : s'.mem.length ≤
              s0.mem.length + ((k + 1) * evalGFPolyStepMem m + (m * 370 + 505)) := by
            have h1 := hf'.2.2; rw [hmcA] at h1
            rw [evalGFPoly_post_call_eq ((k + 1) * evalGFPolyStepMem m) (m * 370)] at h1
            exact h1
          exact ⟨⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have htc : argsTimeCost mulArgs = 16 := rfl; rw [htc]; omega)
    have hXor : MiniStateOk lib (seqMini (xorExpr.compile 0) (setLocalProg 0 5))
        cfg dataBits witBits MidMul (fun s' => InInv s' ∧ InVar s' < rem) 20 :=
      miniStateOk_setVar (i := (5 : Fin 7)) (e := xorExpr) (envOf := readEnv fp 7)
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hPtr' := memFrame_mut_range_getD hf1.2.1 (fun j hj => by
            obtain ⟨hlt, hne, _⟩ := hPtr j hj
            have hltS0 : ptr + j < s0.mem.length := lt_of_lt_of_le hlt hfrOrig.1
            have hfpJ : ptr + j < fp := by omega
            exact ⟨hltS0, hne, hfpJ⟩)
          obtain ⟨hltS, hneM, _, _⟩ := hPtr' rem' (by omega)
          have haddW : envFn prodAcc rem' 2 + envFn prodAcc rem' 6 < 2 ^ cfg.W := by
            change ptr + rem' < 2 ^ cfg.W; omega
          have hsafe : xorExpr.safe cfg witBits s.mem (envFn prodAcc rem') :=
            ⟨isMiniBinOp_bxor, trivial,
              ⟨⟨isMiniBinOp_add, trivial, trivial, haddW⟩, hltS, hneM⟩, trivial⟩
          have hmc : xorExpr.memCost = 30 := rfl
          have hle := evalGFPoly_xor_mem_le k len m s0.mem.length s.mem.length memBud
            hkLt hf1.2.2 rfl
          exact ⟨hf1, hsafe, by rw [hmc]; exact le_trans hle hm⟩)
        (fun s s' ⟨hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hPtr' := memFrame_mut_range_getD hf1.2.1 (fun j hj => by
            obtain ⟨hlt, hne, _⟩ := hPtr j hj
            have hltS0 : ptr + j < s0.mem.length := lt_of_lt_of_le hlt hfrOrig.1
            have hfpJ : ptr + j < fp := by omega
            exact ⟨hltS0, hne, hfpJ⟩)
          obtain ⟨_, _, _, hgetS⟩ := hPtr' rem' (by omega)
          have hgetO : s0.mem.getD (ptr + rem') 0 = f rem' := by
            have hget0 := (memFrame_false_range_getD hfrOrig (fun j hj =>
              ⟨(hPtr j hj).1, (hPtr j hj).2.1⟩) rem' (by omega)).2.2
            exact hget0
          have hev : xorExpr.eval cfg witBits s.mem (envFn prodAcc rem') = accNext := by
            change prodAcc ^^^ s.mem.getD (ptr + rem') 0 = prodAcc ^^^ f rem'
            rw [hgetS, hgetO]
          rw [hev] at hfi
          have hupd : Function.update (envFn prodAcc rem') (5 : Fin 7) accNext =
              envFn accNext rem' := by funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : xorExpr.memCost = 30 := rfl
          have hml' : s'.mem.length ≤ s0.mem.length + (len - rem' + 1) * evalGFPolyStepMem m := by
            have hk1 : len - rem' + 1 = k + 2 := by dsimp only [k]; omega
            rw [hk1]
            exact evalGFPoly_xor_succ k m s0.mem.length s'.mem.length (by rw [← hmc]; exact hfi.2.2)
          have hevNext : evalGFPolyLoop irred m f t rem' accNext = target := by
            rw [← hevEq, hremEq]; rfl
          have haNextLt : accNext < 2 ^ m :=
            Nat.xor_lt_two_pow (gfMul_lt hpLo hpHi) (hPtr rem' (by omega)).2.2
          have hinv' : InInv s' := ⟨rem', accNext, by omega, hevNext, haNextLt,
            ⟨hfi.1, hfi.2.1, hml'⟩, hm⟩
          have hvar' : InVar s' = rem' := by
            dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
          exact ⟨hinv', by rw [hvar']; omega⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have htc : xorExpr.timeCost = 15 := rfl; rw [htc])
    have hBodySeq : MiniStateOk lib loopBody cfg dataBits witBits
        (InBodyPreAt rem acc) (fun s' => InInv s' ∧ InVar s' < rem) _ :=
      miniStateOk_seq hDecRem (miniStateOk_seq hMul hXor)
    exact miniStateOk_mono (P' := InBodyPreAt rem acc)
      (Q' := fun s' => InInv s' ∧ InVar s' < InVar msB) (c' := evalGFPolyStepTime m - 15)
      (fun _ h => h) (fun _ ⟨hi, hv⟩ => ⟨hi, by rw [hvar0]; exact hv⟩)
      (by dsimp only [evalGFPolyStepTime]; set M := m * 198; omega)
      hBodySeq heB hcB hrelB hlenB hpcB ⟨hpos, hleLen, hevEq, haLt, hfB0, hmB0⟩ hcB0
  let condGt : MiniExpr 7 := .bin .lt (.const 0) (.var 6)
  have hInWhile : MiniExecBlockOk lib (whileMini (condGt.compile 0) loopBody) cfg dataBits witBits
      InInv (fun _ s' => InPost s')
      (fun s => (InVar s + 1) * (condGt.timeCost + (evalGFPolyStepTime m - 15) + 2)) :=
    miniStateOk_whileExpr InInv InBodyPre InPost InVar (readEnv fp 7) condGt
      (evalGFPolyStepTime m - 15) vs cs
      (fun s ⟨rem, acc, hleLen, _, _, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : condGt.safe cfg witBits s.mem (envFn acc rem) :=
          ⟨isMiniBinOp_lt, Nat.two_pow_pos _, trivial, trivial⟩
        have hmc : condGt.memCost = 12 := rfl
        have hleMax := evalGFPoly_end_le (len - rem + 1) len m s0.mem.length s.mem.length
          memBud 0 (12 + 12) (by omega) (by rw [Nat.add_zero]; exact hf1.2.2) rfl (by decide)
        exact ⟨hf1.1, hsafe, by rw [hmc]; exact le_trans hleMax hm⟩)
      hInBody
      (fun s s1 ⟨rem, acc, hleLen, hevEq, _, hf1, hm⟩ hfr hml hf1' hcz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz
        have hev : condGt.eval cfg witBits s.mem (envFn acc rem) =
            if 0 < rem then 1 else 0 := rfl
        rw [hev] at hcz
        have hrem0 : rem = 0 := by
          by_contra hne
          rw [if_pos (Nat.pos_of_ne_zero hne)] at hcz; cases hcz
        rw [hrem0] at hf1 hevEq
        have haccEq : acc = target := by rw [← hevEq]; rfl
        have hmc : condGt.memCost = 12 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + ((len + 1) * evalGFPolyStepMem m + 12) := by
          have hk0 : len - 0 + 1 = len + 1 := by omega
          rw [hk0] at hf1
          have h1 : s1.mem.length ≤ s.mem.length + 12 := by rw [← hmc]; exact hml
          have h2 : s.mem.length + 12 ≤ s0.mem.length + ((len + 1) * evalGFPolyStepMem m + 12) :=
            Nat.add_le_add_right hf1.2.2 12
          exact le_trans h1 h2
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        exact ⟨acc, haccEq, ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩)
      (fun s s1 ⟨rem, acc, hleLen, hevEq, haLt, hf1, hm⟩ hfr hml hf1' hcnz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
        have hev : condGt.eval cfg witBits s.mem (envFn acc rem) =
            if 0 < rem then 1 else 0 := rfl
        rw [hev] at hcnz
        have hpos : 0 < rem := by
          by_cases h : 0 < rem
          · exact h
          · rw [if_neg h] at hcnz; contradiction
        have hmc : condGt.memCost = 12 := rfl
        have hml1 : s1.mem.length ≤
            s0.mem.length + ((len - rem + 1) * evalGFPolyStepMem m + 12) := by
          have h1 : s1.mem.length ≤ s.mem.length + 12 := by rw [← hmc]; exact hml
          have h2 : s.mem.length + 12 ≤
              s0.mem.length + ((len - rem + 1) * evalGFPolyStepMem m + 12) :=
            Nat.add_le_add_right hf1.2.2 12
          exact le_trans h1 h2
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        have hvar1 : InVar s1 = rem := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1']; rfl
        have hvars : InVar s = rem := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        exact ⟨⟨rem, acc, hpos, hleLen, hevEq, haLt,
          ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩,
          by rw [hvar1, hvars]⟩)
      (fun _ s' _ hinv => by
        rcases hinv with ⟨rem, _, hleLen, _, _, hf1, hm⟩
        exact ⟨hf1.1.1.hLen,
          le_trans (evalGFPoly_end_le (len - rem + 1) len m s0.mem.length s'.mem.length memBud
            0 4 (by omega) (by rw [Nat.add_zero]; exact hf1.2.2) rfl (by decide)) hm⟩)
      (fun s p ⟨rem, acc, hpos, hleLen, hevEq, haLt, hf1, hm⟩ =>
        ⟨rem, acc, hpos, hleLen, hevEq, haLt, frameInv_with_pc p hf1, hm⟩)
      (fun _ _ => rfl)
      (fun s p ⟨rem, acc, hleLen, hevEq, haLt, hf1, hm⟩ =>
        ⟨rem, acc, hleLen, hevEq, haLt, frameInv_with_pc p hf1, hm⟩)
      (fun s p ⟨acc, ha, hf1, hm⟩ => ⟨acc, ha, frameInv_with_pc p hf1, hm⟩)
      (fun s hpre => by
        rcases hpre with ⟨rem, acc, hpos, _, _, _, hf1, _⟩
        dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; exact hpos)
  have hInWhileState : MiniStateOk lib (whileMini (condGt.compile 0) loopBody)
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 len) vs cs 30 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      InPost ((len + 1) * (6 + (evalGFPolyStepTime m - 15) + 2)) :=
    miniExecBlockOk_mono
      (fun _ ⟨hf1, hm⟩ => by
        have hk0 : len - len + 1 = 0 + 1 := by omega
        refine ⟨len, 0, le_rfl, (evalGFPolyLoop_eq irred m f t len 0).symm, Nat.two_pow_pos _,
          ⟨hf1.1, hf1.2.1, by rw [hk0]; exact evalGFPoly_add0 _ _ m hf1.2.2⟩, hm⟩)
      (fun _ _ _ h => h)
      (fun s ⟨hf1, _⟩ => by
        have hvar : InVar s = len := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        have htc : condGt.timeCost = 6 := rfl
        rw [hvar, htc])
      hInWhile
  let OutPost : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 7) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧
      PostMem orig.mem [irred, m, ptr, len, t] s'.mem res
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 5 : MiniExpr 7).compile 0) freeFrameProg)
      cfg dataBits witBits InPost OutPost 6 :=
    miniStateOk_mono (P' := InPost) (Q' := OutPost) (fun _ h => h)
      (fun s' h => by
        rcases h with ⟨res, hok, hfr, hml, hp⟩
        have hmV : (MiniExpr.var 5 : MiniExpr 7).memCost = 8 := rfl
        have h1 := evalGFPoly_end_le (len + 1) len m s0.mem.length
          (s0.mem.length + ((len + 1) * evalGFPolyStepMem m + 12)) memBud 12 (8 + 4)
          le_rfl le_rfl rfl (by decide)
        rw [hmV, Nat.add_assoc] at hml
        exact ⟨res, hok, hfr, le_trans hml h1,
          ⟨irred, m, ptr, len, t, rfl, by rw [hp]; rfl, fun _ => hp⟩⟩) le_rfl
      (miniStateOk_returnExpr (e := (.var 5 : MiniExpr 7)) (envOf := readEnv fp 7)
        (Δ := (len + 1) * evalGFPolyStepMem m + 12)
        (args := [irred, m, ptr, len, t])
        (PostMem := fun _ _ _ res => res = [target]) hMutB
        (fun s ⟨acc, _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmV : (MiniExpr.var 5 : MiniExpr 7).memCost = 8 := rfl
          have hleMax := evalGFPoly_end_le (len + 1) len m s0.mem.length s.mem.length memBud 12
            (8 + 12) le_rfl hf1.2.2 rfl (by decide)
          exact ⟨hf1, trivial, by rw [hmV]; exact le_trans hleMax hm⟩)
        (fun s s' ⟨acc, ha, hf1, _⟩ _ _ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          change [acc] = [target]; rw [ha]))
  have hSeq : MiniStateOk lib _ cfg dataBits witBits _ OutPost _ :=
    miniStateOk_seq hSetAcc (miniStateOk_seq hSetRem (miniStateOk_seq hInWhileState hRet))
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 7 s0
      (fun j : Fin 7 => ([irred, m, ptr, len, t] : List ℕ).getD j.1 0) vs cs 0 s ∧
    s.mem.length + memBud ≤ cfg.maxMem
  have hmono : MiniStateOk lib (evalGFPolyMemBody gfMulOff) cfg dataBits witBits PEntry OutPost
      (evalGFPolyTime m len) :=
    hSeq |> miniStateOk_mono (P' := PEntry) (Q' := OutPost) (c' := evalGFPolyTime m len)
      (fun s ⟨hf, hm⟩ =>
        have hlen0 : s.mem.length = s0.mem.length :=
          le_antisymm (Nat.add_zero s0.mem.length ▸ hf.2.2) hf.2.1.1
        ⟨by rw [henv0] at hf; exact hf, by rw [← hlen0]; exact hm⟩)
      (fun s' h => h) (evalGFPoly_total_time_le m len)
  have hmm' : ms.mem.length + memBud ≤ cfg.maxMem := hmm
  have htmEq : timeFn [irred, m, ptr, len, t] = evalGFPolyTime m len := rfl
  rw [← htmEq] at hmono
  exact hmono hext hc hrel hlen hpc ⟨hfi, hmm'⟩ hcont

/-! ### 16. `evalDeg30Addr (irredQ, logQ, polyCode, rowVal)` -/

theorem evalDeg30_step_shift {logQ cur d polyCode : ℕ}
    (hcur : cur = polyCode / (2 ^ logQ) ^ d) :
    cur >>> logQ = polyCode / (2 ^ logQ) ^ (d + 1) := by
  rw [hcur, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_succ]

theorem evalDeg30_step_mod {logQ cur d polyCode : ℕ}
    (hcur : cur = polyCode / (2 ^ logQ) ^ d) :
    cur % (1 <<< logQ) = (polyCode / (2 ^ logQ) ^ d) % 2 ^ logQ := by
  rw [hcur, Nat.shiftLeft_eq, Nat.one_mul]

def evalDeg30StepMem : ℕ := 160
def evalDeg30Mem (logQ : ℕ) : ℕ := 32 * evalDeg30StepMem + evalGFPolyMem logQ 31 + 350
def evalDeg30Time (logQ : ℕ) : ℕ := 32 * 90 + evalGFPolyTime logQ 31 + 250

private theorem evalDeg30_add0 (a b : ℕ) (h : a ≤ b + 75) :
    a ≤ b + (0 + 1) * evalDeg30StepMem := by
  dsimp only [evalDeg30StepMem]; omega

private theorem evalDeg30_step_mem_le (d s0Len sLen logQ memBud extra : ℕ)
    (hd : d < 31) (hs : sLen ≤ s0Len + ((d + 1) * evalDeg30StepMem + 12))
    (hex : 12 + extra ≤ evalDeg30StepMem) (hbm : memBud = evalDeg30Mem logQ) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : d + 2 ≤ 32 := by omega
  have h2 : (d + 1) * evalDeg30StepMem + evalDeg30StepMem ≤ 32 * evalDeg30StepMem := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  rw [hbm]; dsimp only [evalDeg30Mem]
  set P := evalGFPolyMem logQ 31
  omega

private theorem evalDeg30_store_mem_le (d s0Len sLen logQ memBud : ℕ)
    (hd : d < 31) (hs : sLen ≤ s0Len + ((d + 1) * evalDeg30StepMem + 12))
    (hbm : memBud = evalDeg30Mem logQ) :
    sLen + 18 + 22 + 12 ≤ s0Len + memBud := by
  exact evalDeg30_step_mem_le d s0Len sLen logQ memBud (18 + 22 + 12) hd hs
    (by dsimp only [evalDeg30StepMem]; omega) hbm

private theorem evalDeg30_tail_mem_le (d s0Len sLen logQ memBud a extra : ℕ)
    (hd : d < 31) (hs : sLen ≤ s0Len + ((d + 1) * evalDeg30StepMem + a))
    (ha : a + extra ≤ evalDeg30StepMem) (hbm : memBud = evalDeg30Mem logQ) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : d + 2 ≤ 32 := by omega
  have h2 : (d + 1) * evalDeg30StepMem + evalDeg30StepMem ≤ 32 * evalDeg30StepMem := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  rw [hbm]; dsimp only [evalDeg30Mem]
  set P := evalGFPolyMem logQ 31
  omega

private theorem evalDeg30_tail_succ (d s0Len sLen a b : ℕ)
    (hs : sLen ≤ s0Len + ((d + 1) * evalDeg30StepMem + a) + b)
    (hab : a + b ≤ evalDeg30StepMem) :
    sLen ≤ s0Len + (d + 2) * evalDeg30StepMem := by
  rw [Nat.succ_mul (d + 1)]; omega

private theorem evalDeg30_call_mem_pre (s0Len sLen logQ memBud : ℕ)
    (hs : sLen ≤ s0Len + (32 * evalDeg30StepMem + 18)) (hbm : memBud = evalDeg30Mem logQ) :
    sLen + 34 + (7 + 4 + 14 * 5 + evalGFPolyMem logQ 31) + 20 ≤ s0Len + memBud := by
  rw [hbm]; dsimp only [evalDeg30Mem]
  set A := 32 * evalDeg30StepMem
  set P := evalGFPolyMem logQ 31
  omega

private theorem evalDeg30_call_mem_post (s0Len sLen logQ memBud : ℕ)
    (hs : sLen ≤ s0Len + (32 * evalDeg30StepMem + 18 + 34 +
      (7 + 4 + 14 * 5 + evalGFPolyMem logQ 31) + 12))
    (hbm : memBud = evalDeg30Mem logQ) :
    sLen + 8 + 12 ≤ s0Len + memBud := by
  rw [hbm]; dsimp only [evalDeg30Mem]
  set A := 32 * evalDeg30StepMem
  set P := evalGFPolyMem logQ 31
  omega

private theorem evalDeg30_ret_le (s0Len sLen logQ memBud : ℕ)
    (hs : sLen ≤ s0Len + (32 * evalDeg30StepMem + 18 + 34 +
      (7 + 4 + 14 * 5 + evalGFPolyMem logQ 31) + 12) + 8 + 4)
    (hbm : memBud = evalDeg30Mem logQ) :
    sLen ≤ s0Len + memBud := by
  rw [hbm]; dsimp only [evalDeg30Mem]
  set A := 32 * evalDeg30StepMem
  set P := evalGFPolyMem logQ 31
  omega

private theorem evalDeg30_end_pre (k s0Len sLen logQ memBud d extra : ℕ)
    (hk : k ≤ 32) (hs : sLen ≤ s0Len + (k * evalDeg30StepMem + d))
    (hbm : memBud = evalDeg30Mem logQ) (hde : d + extra ≤ 350) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : k * evalDeg30StepMem ≤ 32 * evalDeg30StepMem := Nat.mul_le_mul_right _ hk
  rw [hbm]; dsimp only [evalDeg30Mem]
  set A := 32 * evalDeg30StepMem
  set P := evalGFPolyMem logQ 31
  omega

private theorem evalDeg30_total_time_le (logQ : ℕ) :
    7 + (9 + (6 + (32 * (9 + 64 + 2) + (evalGFPolyTime logQ 31 + 125 + 6)))) ≤
      evalDeg30Time logQ := by
  dsimp only [evalDeg30Time]; set P := evalGFPolyTime logQ 31; omega

/-- Evaluate degree-`≤ 30` univariate polynomial `polyCode` over `F_{2^logQ}` at `rowVal`.
Locals (`K = 7`): `0: irredQ`, `1: logQ`, `2: polyCode`, `3: rowVal`,
`4: arrPtr`, `5: d`, `6: curCode`. -/
def evalDeg30AddrBody (evalGFPolyOff : ℕ) : List MiniInstr :=
  let storeAddr : MiniExpr 7 := .bin .add (.var 4) (.var 5)
  let storeVal : MiniExpr 7 := .bin .mod (.var 6) (.bin .shl (.const 1) (.var 1))
  let callArgs : List (MiniExpr 7) := [.var 0, .var 1, .var 4, .const 31, .var 3]
  let loopBody : List MiniInstr :=
    seqMini (seqMini (storeAddr.compile 0) (seqMini (storeVal.compile 1) [⟨.store, 0⟩]))
      (seqMini
        (seqMini ((MiniExpr.bin .shr (.var 6) (.var 1) : MiniExpr 7).compile 0)
          (setLocalProg 0 6))
        (seqMini ((MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 7).compile 0)
          (setLocalProg 0 5)))
  seqMini
    (seqMini ((MiniExpr.const 31 : MiniExpr 7).compile 0)
      (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 4)))
    (seqMini (seqMini ((MiniExpr.var 2 : MiniExpr 7).compile 0) (setLocalProg 0 6))
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 5))
        (seqMini
          (whileMini ((MiniExpr.bin .lt (.var 5) (.const 31) : MiniExpr 7).compile 0) loopBody)
          (seqMini
            (seqMini (compileArgs 0 callArgs)
              (seqMini [⟨.call, evalGFPolyOff⟩] (setLocalProg 0 5)))
            (seqMini ((MiniExpr.var 5 : MiniExpr 7).compile 0) freeFrameProg)))))

private def evalDeg30AllocProg : List MiniInstr :=
  seqMini ((MiniExpr.const 31 : MiniExpr 7).compile 0)
    (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 4))

private def evalDeg30RestProg (evalGFPolyOff : ℕ) : List MiniInstr :=
  let storeAddr : MiniExpr 7 := .bin .add (.var 4) (.var 5)
  let storeVal : MiniExpr 7 := .bin .mod (.var 6) (.bin .shl (.const 1) (.var 1))
  let callArgs : List (MiniExpr 7) := [.var 0, .var 1, .var 4, .const 31, .var 3]
  let loopBody : List MiniInstr :=
    seqMini (seqMini (storeAddr.compile 0) (seqMini (storeVal.compile 1) [⟨.store, 0⟩]))
      (seqMini
        (seqMini ((MiniExpr.bin .shr (.var 6) (.var 1) : MiniExpr 7).compile 0)
          (setLocalProg 0 6))
        (seqMini ((MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 7).compile 0)
          (setLocalProg 0 5)))
  seqMini (seqMini ((MiniExpr.var 2 : MiniExpr 7).compile 0) (setLocalProg 0 6))
    (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 5))
      (seqMini
        (whileMini ((MiniExpr.bin .lt (.var 5) (.const 31) : MiniExpr 7).compile 0) loopBody)
        (seqMini
          (seqMini (compileArgs 0 callArgs)
            (seqMini [⟨.call, evalGFPolyOff⟩] (setLocalProg 0 5)))
          (seqMini ((MiniExpr.var 5 : MiniExpr 7).compile 0) freeFrameProg))))

private theorem evalDeg30AddrBody_eq (evalGFPolyOff : ℕ) :
    seqMini evalDeg30AllocProg (evalDeg30RestProg evalGFPolyOff) =
      evalDeg30AddrBody evalGFPolyOff :=
  rfl

def evalDeg30AddrCode (evalGFPolyOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 4 7) (evalDeg30AddrBody evalGFPolyOff)

theorem evalDeg30Addr_execOk {lib : List MiniInstr} {gfMulOff evalGFPolyOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hPoly : MiniSubSpec (evalGFPolyMemCode gfMulOff) lib evalGFPolyOff cfg dataBits witBits
      (fun m0 args => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < cfg.W ∧
        len < 2 ^ cfg.W ∧ ptr + len < 2 ^ cfg.W ∧
        (∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m))
      (fun m0 args _ res => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        res.length = 1 ∧
        ((∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m) →
          res = [evalGFPoly irred m ((List.range len).map fun j => m0.getD (ptr + j) 0) t]))
      (fun args => 7 + 4 + 14 * 5 + evalGFPolyMem (args.getD 1 0) (args.getD 3 0))
      (fun args => 2 + 6 * 5 + evalGFPolyTime (args.getD 1 0) (args.getD 3 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (evalDeg30AddrCode evalGFPolyOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ irredQ logQ polyCode rowVal, args = [irredQ, logQ, polyCode, rowVal] ∧
            2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ rowVal < 2 ^ logQ ∧
            2 * logQ + 1 < cfg.W ∧ polyCode < 2 ^ cfg.W) ∧
          s.mem.length + (7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0)) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ irredQ logQ polyCode rowVal, args = [irredQ, logQ, polyCode, rowVal] ∧
            res = [evalDeg30Addr irredQ logQ polyCode rowVal]))
        (fun _ => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ irredQ logQ polyCode rowVal, args = [irredQ, logQ, polyCode, rowVal] ∧
      2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ rowVal < 2 ^ logQ ∧
      2 * logQ + 1 < cfg.W ∧ polyCode < 2 ^ cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ irredQ logQ polyCode rowVal, args = [irredQ, logQ, polyCode, rowVal] ∧
      res = [evalDeg30Addr irredQ logQ polyCode rowVal]
  let memFn : List ℕ → ℕ := fun args => evalDeg30Mem (args.getD 1 0)
  let timeFn : List ℕ → ℕ := fun args => evalDeg30Time (args.getD 1 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 4) (K := 7)
    memFn timeFn (body := evalDeg30AddrBody evalGFPolyOff)
    (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, _, _, _, h, _⟩ => by rw [h]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfpOrig hfpK hMutB _ hPreOrig => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hmm⟩ hcont
  rcases hPreOrig with ⟨irredQ, logQ, polyCode, rowVal, hargs, hpLo, hpHi, hrLt, hm2W, hpcW⟩
  subst hargs
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h31W : 31 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hmW : logQ < cfg.W := by omega
  have hpowMW : 2 ^ logQ < 2 ^ cfg.W := Nat.pow_lt_pow_right (by decide) hmW
  have hMltFp : cfg.M < fp := by dsimp only [MiniCfg.minAddr] at hfpMin; omega
  let memBud := evalDeg30Mem logQ
  let envFn : ℕ → ℕ → ℕ → Fin 7 → ℕ := fun arrPtr d curCode j =>
    match j.1 with
    | 0 => irredQ | 1 => logQ | 2 => polyCode | 3 => rowVal
    | 4 => arrPtr | 5 => d | _ => curCode
  have henv0 : (fun j : Fin 7 => ([irredQ, logQ, polyCode, rowVal] : List ℕ).getD j.1 0) =
      envFn 0 0 0 := by funext j; fin_cases j <;> rfl
  let MidAllocAt : ℕ → MiniState → Prop := fun arrPtr s =>
    (∀ j, j < 31 → arrPtr + j < s.mem.length) ∧
    FrameInv cfg (fun a => Mut a ∨ (arrPtr ≤ a ∧ a < arrPtr + 31))
      dataBits witBits fp 7 s0 (envFn arrPtr 0 0) vs cs 45 s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let MidAlloc : MiniState → Prop := fun s =>
    ∃ arrPtr, s0.mem.length ≤ arrPtr ∧ arrPtr ≤ s0.mem.length + 2 ∧ MidAllocAt arrPtr s
  have hAlloc : MiniStateOk lib
      (seqMini ((MiniExpr.const 31 : MiniExpr 7).compile 0)
        (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 4)))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0 0) vs cs 0 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      MidAlloc 7 :=
    miniStateOk_allocSet (i := (4 : Fin 7)) (nE := (.const 31 : MiniExpr 7))
      (envOf := readEnv fp 7)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 31 : MiniExpr 7).memCost = 2 := rfl
        have hev : (MiniExpr.const 31 : MiniExpr 7).eval cfg witBits s.mem (envFn 0 0 0) = 31 := rfl
        have hle := evalDeg30_end_pre 0 s0.mem.length s.mem.length logQ memBud 0 (2 + 31 + 16)
          (Nat.zero_le _) (by rw [Nat.zero_mul]; exact hf1.2.2) rfl (by decide)
        have hle2 : s.mem.length + 2 + 31 + 16 ≤ s0.mem.length + memBud := by
          rw [Nat.add_assoc, Nat.add_assoc]; exact hle
        exact ⟨hf1, h31W, by rw [hmc, hev]; exact le_trans hle2 hm⟩)
      (fun s s' ptr ⟨hf1, hm⟩ hp1 hs'len hf' hz => by
        have henv : readEnv fp 7 s = envFn 0 0 0 := miniFrameOk_readEnv_eq hf1.1
        rw [henv] at hf'
        have hupd : Function.update (envFn 0 0 0) (4 : Fin 7) ptr = envFn ptr 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hf'
        have hlen0 : s.mem.length = s0.mem.length :=
          le_antisymm (Nat.add_zero s0.mem.length ▸ hf1.2.2) hf1.2.1.1
        have hmc : (MiniExpr.const 31 : MiniExpr 7).memCost = 2 := rfl
        have hev : (MiniExpr.const 31 : MiniExpr 7).eval cfg witBits s.mem (envFn 0 0 0) = 31 := rfl
        rw [hmc, hev, Nat.zero_add] at hf'
        rw [henv, hev] at hs'len hz
        have hp2 : ptr ≤ s0.mem.length + 2 := by
          have := hf'.2.2; omega
        exact ⟨ptr, le_trans (le_of_eq hlen0.symm) hp1, hp2,
          fun j hj => getElem?_some_lt (hz j hj), hf', hm⟩)
  let OutPost : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 7) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧
      PostMem s0.mem [irredQ, logQ, polyCode, rowVal] s'.mem res
  let coeffFn : ℕ → ℕ := fun j => (polyCode / (2 ^ logQ) ^ j) % 2 ^ logQ
  let storeAddr : MiniExpr 7 := .bin .add (.var 4) (.var 5)
  let storeVal : MiniExpr 7 := .bin .mod (.var 6) (.bin .shl (.const 1) (.var 1))
  let callArgs : List (MiniExpr 7) := [.var 0, .var 1, .var 4, .const 31, .var 3]
  let loopBody : List MiniInstr :=
    seqMini (seqMini (storeAddr.compile 0) (seqMini (storeVal.compile 1) [⟨.store, 0⟩]))
      (seqMini
        (seqMini ((MiniExpr.bin .shr (.var 6) (.var 1) : MiniExpr 7).compile 0)
          (setLocalProg 0 6))
        (seqMini ((MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 7).compile 0)
          (setLocalProg 0 5)))
  let condLt : MiniExpr 7 := .bin .lt (.var 5) (.const 31)
  have hRest : ∀ (arrPtr : ℕ), s0.mem.length ≤ arrPtr → arrPtr ≤ s0.mem.length + 2 →
      MiniStateOk lib
        (seqMini (seqMini ((MiniExpr.var 2 : MiniExpr 7).compile 0) (setLocalProg 0 6))
          (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 5))
            (seqMini (whileMini (condLt.compile 0) loopBody)
              (seqMini (seqMini (compileArgs 0 callArgs)
                  (seqMini [⟨.call, evalGFPolyOff⟩] (setLocalProg 0 5)))
                (seqMini ((MiniExpr.var 5 : MiniExpr 7).compile 0) freeFrameProg)))))
        cfg dataBits witBits (MidAllocAt arrPtr) OutPost
        (9 + (6 + (32 * (9 + 64 + 2) + (evalGFPolyTime logQ 31 + 125 + 6)))) := by
    intro arrPtr ha1 ha2
    let Mut' : ℕ → Prop := fun a => Mut a ∨ (arrPtr ≤ a ∧ a < arrPtr + 31)
    let MidCur : MiniState → Prop := fun s =>
      (∀ j, j < 31 → arrPtr + j < s.mem.length) ∧
      FrameInv cfg Mut' dataBits witBits fp 7 s0 (envFn arrPtr 0 polyCode) vs cs 63 s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hSetCur : MiniStateOk lib
        (seqMini ((MiniExpr.var 2 : MiniExpr 7).compile 0) (setLocalProg 0 6))
        cfg dataBits witBits (MidAllocAt arrPtr) MidCur 9 :=
      miniStateOk_setVar (i := (6 : Fin 7)) (e := (.var 2 : MiniExpr 7)) (envOf := readEnv fp 7)
        (fun s ⟨_, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmc : (MiniExpr.var 2 : MiniExpr 7).memCost = 8 := rfl
          have hle := evalDeg30_end_pre 0 s0.mem.length s.mem.length logQ memBud 45 (8 + 14)
            (Nat.zero_le _) (by rw [Nat.zero_mul]; exact hf1.2.2) rfl (by decide)
          exact ⟨hf1, trivial, by rw [hmc]; exact le_trans hle hm⟩)
        (fun s s' ⟨hltArr, hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.var 2 : MiniExpr 7).eval cfg witBits s.mem (envFn arrPtr 0 0) =
              polyCode := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn arrPtr 0 0) (6 : Fin 7) polyCode =
              envFn arrPtr 0 polyCode := by funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : (MiniExpr.var 2 : MiniExpr 7).memCost = 8 := rfl
          exact ⟨fun j hj =>
              (hfi.1.1.hMutBound (arrPtr + j)
                (Or.inl (Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj arrPtr⟩))).2,
            ⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; omega⟩, hm⟩)
    let MidInit : MiniState → Prop := fun s =>
      (∀ j, j < 31 → arrPtr + j < s.mem.length) ∧
      FrameInv cfg Mut' dataBits witBits fp 7 s0 (envFn arrPtr 0 polyCode) vs cs 75 s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hSetD : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 5))
        cfg dataBits witBits MidCur MidInit 6 :=
      miniStateOk_setVar (i := (5 : Fin 7)) (e := (.const 0 : MiniExpr 7)) (envOf := readEnv fp 7)
        (fun s ⟨_, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
          have hle := evalDeg30_end_pre 0 s0.mem.length s.mem.length logQ memBud 63 (2 + 14)
            (Nat.zero_le _) (by rw [Nat.zero_mul]; exact hf1.2.2) rfl (by decide)
          exact ⟨hf1, Nat.two_pow_pos _, by rw [hmc]; exact le_trans hle hm⟩)
        (fun s s' ⟨hltArr, hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.const 0 : MiniExpr 7).eval cfg witBits s.mem
              (envFn arrPtr 0 polyCode) = 0 := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn arrPtr 0 polyCode) (5 : Fin 7) 0 =
              envFn arrPtr 0 polyCode := by funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
          exact ⟨fun j hj =>
              (hfi.1.1.hMutBound (arrPtr + j)
                (Or.inl (Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj arrPtr⟩))).2,
            ⟨hfi.1, hfi.2.1, by have h1 := hfi.2.2; rw [hmc] at h1; omega⟩, hm⟩)
    let InInv : MiniState → Prop := fun s =>
      ∃ d curCode, d ≤ 31 ∧ curCode = polyCode / (2 ^ logQ) ^ d ∧
        (∀ j, j < 31 → arrPtr + j < s.mem.length) ∧
        (∀ j, j < d → s.mem.getD (arrPtr + j) 0 = coeffFn j) ∧
        FrameInv cfg Mut' dataBits witBits fp 7 s0 (envFn arrPtr d curCode) vs cs
          ((d + 1) * evalDeg30StepMem) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    let InBodyPreAt : ℕ → ℕ → MiniState → Prop := fun d curCode s =>
      d < 31 ∧ curCode = polyCode / (2 ^ logQ) ^ d ∧
        (∀ j, j < 31 → arrPtr + j < s.mem.length) ∧
        (∀ j, j < d → s.mem.getD (arrPtr + j) 0 = coeffFn j) ∧
        FrameInv cfg Mut' dataBits witBits fp 7 s0 (envFn arrPtr d curCode) vs cs
          ((d + 1) * evalDeg30StepMem + 12) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    let InBodyPre : MiniState → Prop := fun s => ∃ d curCode, InBodyPreAt d curCode s
    let InPost : MiniState → Prop := fun s =>
      ∃ curCode, (∀ j, j < 31 → arrPtr + j < s.mem.length) ∧
        (∀ j, j < 31 → s.mem.getD (arrPtr + j) 0 = coeffFn j) ∧
        FrameInv cfg Mut' dataBits witBits fp 7 s0 (envFn arrPtr 31 curCode) vs cs
          (32 * evalDeg30StepMem + 12) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    let InVar : MiniState → ℕ := fun s => 31 - readEnv fp 7 s (5 : Fin 7)
    have hInBody : MiniExecBlockOk lib loopBody cfg dataBits witBits
        InBodyPre (fun sc s' => InInv s' ∧ InVar s' < InVar sc) (fun _ => 64) := by
      intro cB heB offB msB bB remB hcB hrelB hlenB hpcB
        ⟨d, curCode, hd, hcur, hltArr, hcoeffs, hfB0, hmB0⟩ hcB0
      have hvar0 : InVar msB = 31 - d := by
        dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfB0.1]; rfl
      let MidStore : MiniState → Prop := fun s =>
        (∀ j, j < 31 → arrPtr + j < s.mem.length) ∧
        (∀ j, j < d + 1 → s.mem.getD (arrPtr + j) 0 = coeffFn j) ∧
        FrameInv cfg Mut' dataBits witBits fp 7 s0 (envFn arrPtr d curCode) vs cs
          ((d + 1) * evalDeg30StepMem + 52) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
      have hStore : MiniStateOk lib
          (seqMini (storeAddr.compile 0) (seqMini (storeVal.compile 1) [⟨.store, 0⟩]))
          cfg dataBits witBits (InBodyPreAt d curCode) MidStore 38 :=
        miniStateOk_store (addrE := storeAddr) (valE := storeVal) (envOf := readEnv fp 7)
          (fun s ⟨hd', _, hltArr', _, hf1, hm⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hleMem : s.mem.length ≤ cfg.maxMem :=
              le_trans (evalDeg30_step_mem_le d s0.mem.length s.mem.length logQ memBud 0 hd'
                hf1.2.2 (by dsimp only [evalDeg30StepMem]; omega) rfl) hm
            have haddW : arrPtr + d < 2 ^ cfg.W :=
              lt_trans (lt_of_lt_of_le (hltArr' d hd') hleMem) cfg.hMaxW
            have hshlW : 1 <<< logQ < 2 ^ cfg.W := by
              rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hpowMW
            have hsA : storeAddr.safe cfg witBits s.mem (envFn arrPtr d curCode) :=
              ⟨isMiniBinOp_add, trivial, trivial, haddW⟩
            have hsV : storeVal.safe cfg witBits s.mem (envFn arrPtr d curCode) :=
              ⟨isMiniBinOp_mod, trivial, ⟨isMiniBinOp_shl, h1W, trivial, Or.inr hshlW⟩, trivial⟩
            have hmcA : storeAddr.memCost = 18 := rfl
            have hmcV : storeVal.memCost = 22 := rfl
            have hevA : storeAddr.eval cfg witBits s.mem (envFn arrPtr d curCode) = arrPtr + d :=
              rfl
            have hle := evalDeg30_store_mem_le d s0.mem.length s.mem.length logQ memBud
              hd' hf1.2.2 rfl
            refine ⟨hf1, hsA, hsV, by rw [hmcA, hmcV]; exact le_trans hle hm, ?_⟩
            rw [hevA]
            refine ⟨Or.inr ⟨Nat.le_add_right _ _, by omega⟩, by omega, by omega, hltArr' d hd'⟩)
          (fun s s' ⟨hd', hcur', hltArr', hcoeffs', hf1, hm⟩ hf' hml' hpres hset => by
            have henv : readEnv fp 7 s = envFn arrPtr d curCode := miniFrameOk_readEnv_eq hf1.1
            rw [henv] at hf' hpres hset
            have hmcA : storeAddr.memCost = 18 := rfl
            have hmcV : storeVal.memCost = 22 := rfl
            have hevA : storeAddr.eval cfg witBits s.mem (envFn arrPtr d curCode) = arrPtr + d :=
              rfl
            have hevV : storeVal.eval cfg witBits s.mem (envFn arrPtr d curCode) = coeffFn d := by
              have hshlNe : 1 <<< logQ ≠ 0 := by
                rw [Nat.shiftLeft_eq, Nat.one_mul]
                exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)
              change (if 1 <<< logQ = 0 then 0 else curCode % (1 <<< logQ)) =
                (polyCode / (2 ^ logQ) ^ d) % 2 ^ logQ
              rw [if_neg hshlNe]
              exact evalDeg30_step_mod hcur'
            rw [hevA] at hpres hset
            rw [hevV] at hset
            have hltArr'' : ∀ j, j < 31 → arrPtr + j < s'.mem.length :=
              fun j hj =>
                (hf'.1.1.hMutBound (arrPtr + j)
                  (Or.inl (Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj arrPtr⟩))).2
            have hcoeffs'' : ∀ j, j < d + 1 → s'.mem.getD (arrPtr + j) 0 = coeffFn j := by
              intro j hj
              by_cases hjd : j = d
              · subst hjd; exact getElem?_some_getD hset
              · have hjLt : j < d := by omega
                have hne : arrPtr + j ≠ arrPtr + d := by omega
                have hneM : arrPtr + j ≠ cfg.M := by omega
                have hget := hpres (arrPtr + j) (hltArr' j (by omega)) hne hneM
                have hgd : s'.mem.getD (arrPtr + j) 0 = s.mem.getD (arrPtr + j) 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
                rw [hgd]; exact hcoeffs' j hjLt
            have hs' : s'.mem.length ≤ s0.mem.length + ((d + 1) * evalDeg30StepMem + 52) := by
              have h1 := hf'.2.2; rw [hmcA, hmcV] at h1; omega
            exact ⟨hltArr'', hcoeffs'', ⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have htc1 : storeAddr.timeCost = 9 := rfl
              have htc2 : storeVal.timeCost = 11 := rfl
              rw [htc1, htc2]; omega)
      let curNext := polyCode / (2 ^ logQ) ^ (d + 1)
      let MidShr : MiniState → Prop := fun s =>
        (∀ j, j < 31 → arrPtr + j < s.mem.length) ∧
        (∀ j, j < d + 1 → s.mem.getD (arrPtr + j) 0 = coeffFn j) ∧
        FrameInv cfg Mut' dataBits witBits fp 7 s0 (envFn arrPtr d curNext) vs cs
          ((d + 1) * evalDeg30StepMem + 80) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
      have hSetShr : MiniStateOk lib
          (seqMini ((MiniExpr.bin .shr (.var 6) (.var 1) : MiniExpr 7).compile 0)
            (setLocalProg 0 6))
          cfg dataBits witBits MidStore MidShr 14 :=
        miniStateOk_setVar (i := (6 : Fin 7))
          (e := (.bin .shr (.var 6) (.var 1) : MiniExpr 7)) (envOf := readEnv fp 7)
          (fun s ⟨_, _, hf1, hm⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hmc : (MiniExpr.bin .shr (.var 6) (.var 1) : MiniExpr 7).memCost = 18 := rfl
            have hle := evalDeg30_tail_mem_le d s0.mem.length s.mem.length logQ memBud 52 (18 + 14)
              hd hf1.2.2 (by decide) rfl
            exact ⟨hf1, ⟨isMiniBinOp_shr, trivial, trivial, trivial⟩,
              by rw [hmc]; exact le_trans hle hm⟩)
          (fun s s' ⟨hltArr', hcoeffs', hf1, hm⟩ hfi hfr => by
            rw [miniFrameOk_readEnv_eq hf1.1] at hfi
            have hev : (MiniExpr.bin .shr (.var 6) (.var 1) : MiniExpr 7).eval cfg witBits s.mem
                (envFn arrPtr d curCode) = curNext :=
              evalDeg30_step_shift hcur
            rw [hev] at hfi
            have hupd : Function.update (envFn arrPtr d curCode) (6 : Fin 7) curNext =
                envFn arrPtr d curNext := by funext j; fin_cases j <;> rfl
            rw [hupd] at hfi
            have hltArr'' : ∀ j, j < 31 → arrPtr + j < s'.mem.length :=
              fun j hj =>
                (hfi.1.1.hMutBound (arrPtr + j)
                  (Or.inl (Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj arrPtr⟩))).2
            have hcoeffs'' : ∀ j, j < d + 1 → s'.mem.getD (arrPtr + j) 0 = coeffFn j := by
              intro j hj
              have hneM : arrPtr + j ≠ cfg.M := by omega
              have hnot : ¬ (fp ≤ arrPtr + j ∧ arrPtr + j < fp + 7) := by omega
              have hget := hfr.2 (arrPtr + j) (hltArr' j (by omega)) hnot hneM
              have hgd : s'.mem.getD (arrPtr + j) 0 = s.mem.getD (arrPtr + j) 0 := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
              rw [hgd]; exact hcoeffs' j hj
            have hmc : (MiniExpr.bin .shr (.var 6) (.var 1) : MiniExpr 7).memCost = 18 := rfl
            have hs' : s'.mem.length ≤ s0.mem.length + ((d + 1) * evalDeg30StepMem + 80) := by
              have h1 := hfi.2.2; rw [hmc] at h1; omega
            exact ⟨hltArr'', hcoeffs'', ⟨hfi.1, hfi.2.1, hs'⟩, hm⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      have hIncD : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 7).compile 0)
            (setLocalProg 0 5))
          cfg dataBits witBits MidShr (fun s' => InInv s' ∧ InVar s' < 31 - d) 11 :=
        miniStateOk_setVar (i := (5 : Fin 7))
          (e := (.bin .add (.var 5) (.const 1) : MiniExpr 7)) (envOf := readEnv fp 7)
          (fun s ⟨_, _, hf1, hm⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hdW : envFn arrPtr d curNext 5 + 1 < 2 ^ cfg.W := by
              change d + 1 < 2 ^ cfg.W; exact lt_of_le_of_lt hd h31W
            have hmc : (MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 7).memCost = 12 := rfl
            have hle := evalDeg30_tail_mem_le d s0.mem.length s.mem.length logQ memBud 80 (12 + 14)
              hd hf1.2.2 (by decide) rfl
            exact ⟨hf1, ⟨isMiniBinOp_add, trivial, h1W, hdW⟩,
              by rw [hmc]; exact le_trans hle hm⟩)
          (fun s s' ⟨hltArr', hcoeffs', hf1, hm⟩ hfi hfr => by
            rw [miniFrameOk_readEnv_eq hf1.1] at hfi
            have hev : (MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 7).eval cfg witBits s.mem
                (envFn arrPtr d curNext) = d + 1 := rfl
            rw [hev] at hfi
            have hupd : Function.update (envFn arrPtr d curNext) (5 : Fin 7) (d + 1) =
                envFn arrPtr (d + 1) curNext := by funext j; fin_cases j <;> rfl
            rw [hupd] at hfi
            have hltArr'' : ∀ j, j < 31 → arrPtr + j < s'.mem.length :=
              fun j hj =>
                (hfi.1.1.hMutBound (arrPtr + j)
                  (Or.inl (Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj arrPtr⟩))).2
            have hcoeffs'' : ∀ j, j < d + 1 → s'.mem.getD (arrPtr + j) 0 = coeffFn j := by
              intro j hj
              have hneM : arrPtr + j ≠ cfg.M := by omega
              have hnot : ¬ (fp ≤ arrPtr + j ∧ arrPtr + j < fp + 7) := by omega
              have hget := hfr.2 (arrPtr + j) (hltArr' j (by omega)) hnot hneM
              have hgd : s'.mem.getD (arrPtr + j) 0 = s.mem.getD (arrPtr + j) 0 := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
              rw [hgd]; exact hcoeffs' j hj
            have hmc : (MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 7).memCost = 12 := rfl
            have hs' := evalDeg30_tail_succ d s0.mem.length s'.mem.length 80 (12 + 10)
              (by have h1 := hfi.2.2; rw [hmc] at h1; exact h1) (by decide)
            have hinv' : InInv s' := ⟨d + 1, curNext, hd, rfl, hltArr'',
              hcoeffs'', ⟨hfi.1, hfi.2.1, hs'⟩, hm⟩
            have hvar' : InVar s' = 31 - (d + 1) := by
              dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
            exact ⟨hinv', by rw [hvar']; omega⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      have hBodySeq : MiniStateOk lib loopBody cfg dataBits witBits
          (InBodyPreAt d curCode) (fun s' => InInv s' ∧ InVar s' < 31 - d) 63 :=
        miniStateOk_seq hStore (miniStateOk_seq hSetShr hIncD)
      exact miniStateOk_mono (P' := InBodyPreAt d curCode)
        (Q' := fun s' => InInv s' ∧ InVar s' < InVar msB) (c' := 64)
        (fun _ h => h) (fun _ ⟨hi, hv⟩ => ⟨hi, by rw [hvar0]; exact hv⟩) (by decide)
        hBodySeq heB hcB hrelB hlenB hpcB ⟨hd, hcur, hltArr, hcoeffs, hfB0, hmB0⟩ hcB0
    have hInWhile : MiniExecBlockOk lib (whileMini (condLt.compile 0) loopBody) cfg dataBits witBits
        InInv (fun _ s' => InPost s') (fun s => (InVar s + 1) * (condLt.timeCost + 64 + 2)) :=
      miniStateOk_whileExpr InInv InBodyPre InPost InVar (readEnv fp 7) condLt 64 vs cs
        (fun s hinv => by
          rcases hinv with ⟨d, curCode, hd, _, _, _, hf1, hm⟩
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmc : condLt.memCost = 12 := rfl
          have hle := evalDeg30_end_pre (d + 1) s0.mem.length s.mem.length logQ memBud 0 (12 + 12)
            (Nat.add_le_add_right hd 1) (by rw [Nat.add_zero]; exact hf1.2.2) rfl (by decide)
          exact ⟨hf1.1, ⟨isMiniBinOp_lt, trivial, h31W, trivial⟩,
            by rw [hmc]; exact le_trans hle hm⟩)
        hInBody
        (fun s s1 ⟨d, curCode, hd, _, hltArr, hcoeffs, hf1, hm⟩ hfr hml hf1' hcz => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hcz
          have hev : condLt.eval cfg witBits s.mem (envFn arrPtr d curCode) =
              if d < 31 then 1 else 0 := rfl
          rw [hev] at hcz
          have hd31 : d = 31 := by
            by_contra hne
            have hlt : d < 31 := lt_of_le_of_ne hd hne
            rw [if_pos hlt] at hcz; cases hcz
          rw [hd31] at hf1 hcoeffs
          have hltArr1 : ∀ j, j < 31 → arrPtr + j < s1.mem.length :=
            fun j hj => lt_of_lt_of_le (hltArr j hj) hfr.1
          have hcoeffs1 : ∀ j, j < 31 → s1.mem.getD (arrPtr + j) 0 = coeffFn j := by
            intro j hj
            have hneM : arrPtr + j ≠ cfg.M := by have := cfg.minAddr_ge; omega
            have hget := hfr.2 (arrPtr + j) (hltArr j hj) (fun h => h) hneM
            have hgd : s1.mem.getD (arrPtr + j) 0 = s.mem.getD (arrPtr + j) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
            rw [hgd]; exact hcoeffs j hj
          have hmc : condLt.memCost = 12 := rfl
          have hml1 : s1.mem.length ≤ s0.mem.length + (32 * evalDeg30StepMem + 12) := by
            have h1 : s1.mem.length ≤ s.mem.length + 12 := by rw [← hmc]; exact hml
            have h2 : s.mem.length + 12 ≤ s0.mem.length + (32 * evalDeg30StepMem + 12) :=
              Nat.add_le_add_right hf1.2.2 12
            exact le_trans h1 h2
          rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
          exact ⟨curCode, hltArr1, hcoeffs1,
            ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩)
        (fun s s1 ⟨d, curCode, hd, hcur, hltArr, hcoeffs, hf1, hm⟩ hfr hml hf1' hcnz => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
          have hev : condLt.eval cfg witBits s.mem (envFn arrPtr d curCode) =
              if d < 31 then 1 else 0 := rfl
          rw [hev] at hcnz
          have hlt : d < 31 := by
            by_cases h : d < 31
            · exact h
            · rw [if_neg h] at hcnz; contradiction
          have hltArr1 : ∀ j, j < 31 → arrPtr + j < s1.mem.length :=
            fun j hj => lt_of_lt_of_le (hltArr j hj) hfr.1
          have hcoeffs1 : ∀ j, j < d → s1.mem.getD (arrPtr + j) 0 = coeffFn j := by
            intro j hj
            have hneM : arrPtr + j ≠ cfg.M := by have := cfg.minAddr_ge; omega
            have hget := hfr.2 (arrPtr + j) (hltArr j (by omega)) (fun h => h) hneM
            have hgd : s1.mem.getD (arrPtr + j) 0 = s.mem.getD (arrPtr + j) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
            rw [hgd]; exact hcoeffs j hj
          have hmc : condLt.memCost = 12 := rfl
          have hml1 : s1.mem.length ≤ s0.mem.length + ((d + 1) * evalDeg30StepMem + 12) := by
            have h1 : s1.mem.length ≤ s.mem.length + 12 := by rw [← hmc]; exact hml
            have h2 : s.mem.length + 12 ≤ s0.mem.length + ((d + 1) * evalDeg30StepMem + 12) :=
              Nat.add_le_add_right hf1.2.2 12
            exact le_trans h1 h2
          rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
          have hvar1 : InVar s1 = 31 - d := by
            dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1']; rfl
          have hvars : InVar s = 31 - d := by
            dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
          exact ⟨⟨d, curCode, hlt, hcur, hltArr1, hcoeffs1,
            ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩,
            by rw [hvar1, hvars]⟩)
        (fun _ s' _ hinv => by
          rcases hinv with ⟨d, _, hd, _, _, _, hf1, hm⟩
          exact ⟨hf1.1.1.hLen,
            le_trans (evalDeg30_end_pre (d + 1) s0.mem.length s'.mem.length logQ memBud 0 4
              (by omega) (by rw [Nat.add_zero]; exact hf1.2.2) rfl (by decide)) hm⟩)
        (fun s p ⟨d, curCode, hlt, hcur, hltArr, hcoeffs, hf1, hm⟩ =>
          ⟨d, curCode, hlt, hcur, hltArr, hcoeffs, frameInv_with_pc p hf1, hm⟩)
        (fun _ _ => rfl)
        (fun s p ⟨d, curCode, hd, hcur, hltArr, hcoeffs, hf1, hm⟩ =>
          ⟨d, curCode, hd, hcur, hltArr, hcoeffs, frameInv_with_pc p hf1, hm⟩)
        (fun s p ⟨curCode, hltArr, hcoeffs, hf1, hm⟩ =>
          ⟨curCode, hltArr, hcoeffs, frameInv_with_pc p hf1, hm⟩)
        (fun s hpre => by
          rcases hpre with ⟨d, curCode, hlt, _, _, _, hf1, _⟩
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; exact Nat.sub_pos_of_lt hlt)
    have hInWhileState : MiniStateOk lib (whileMini (condLt.compile 0) loopBody)
        cfg dataBits witBits MidInit InPost (32 * (9 + 64 + 2)) :=
      miniExecBlockOk_mono
        (fun _ ⟨hltArr, hf1, hm⟩ =>
          ⟨0, polyCode, Nat.zero_le _, by simp, hltArr,
            fun _ h => absurd h (by omega),
            ⟨hf1.1, hf1.2.1, evalDeg30_add0 _ _ hf1.2.2⟩, hm⟩)
        (fun _ _ _ h => h)
        (fun s ⟨_, hf1, _⟩ => by
          have hvar : InVar s = 31 := by
            dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
          have htc : condLt.timeCost = 6 := rfl
          rw [hvar, htc]; omega)
        hInWhile
    let MidCall : MiniState → Prop := fun s =>
      ∃ curCode, FrameInv cfg Mut' dataBits witBits fp 7 s0
        (envFn arrPtr (evalDeg30Addr irredQ logQ polyCode rowVal) curCode) vs cs
        (32 * evalDeg30StepMem + 18 + 34 + (7 + 4 + 14 * 5 + evalGFPolyMem logQ 31) + 12) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hCall : MiniStateOk lib
        (seqMini (compileArgs 0 callArgs) (seqMini [⟨.call, evalGFPolyOff⟩] (setLocalProg 0 5)))
        cfg dataBits witBits InPost MidCall (evalGFPolyTime logQ 31 + 125) :=
      miniStateOk_callSet (Mut := Mut') hPoly
        (fun m0 m1 a hfr ⟨ir, m, pt, ln, tt, harg, h1, h2, h3, h4, h5, h6, hR⟩ =>
          ⟨ir, m, pt, ln, tt, harg, h1, h2, h3, h4, h5, h6, fun j hj => by
            have hget := memFrame_false_range_getD hfr (fun k hk =>
              ⟨(hR k hk).1, (hR k hk).2.1⟩) j hj
            exact ⟨hget.1, hget.2.1, by rw [hget.2.2]; exact (hR j hj).2.2⟩⟩)
        (fun m a _ _ pc hok hPre => by
          rcases hPre with ⟨ir, m', pt, ln, tt, harg, h1, h2, h3, h4, h5, h6, hR⟩
          refine ⟨ir, m', pt, ln, tt, harg, h1, h2, h3, h4, h5, h6, fun j hj => ?_⟩
          have hget := (miniCallPush_range_getD (M := cfg.M) (v := pc + 1) (m := m) (fun k hk =>
            ⟨(hR k hk).1, (hR k hk).2.1⟩)).2 j hj
          exact ⟨hget.1, hget.2.1, by rw [hget.2.2]; exact (hR j hj).2.2⟩)
        (fun m0 m1 m2 a res hfr01 _ ⟨ir, m', pt, ln, tt, harg, hrl, himp⟩ =>
          ⟨ir, m', pt, ln, tt, harg, hrl, fun hR0 => by
            have hR1 : ∀ j, j < ln → pt + j < m1.mem.length ∧ pt + j ≠ cfg.M ∧
                m1.mem.getD (pt + j) 0 < 2 ^ m' := fun j hj => by
              have hget := memFrame_false_range_getD hfr01 (fun k hk =>
                ⟨(hR0 k hk).1, (hR0 k hk).2.1⟩) j hj
              exact ⟨hget.1, hget.2.1, by rw [hget.2.2]; exact (hR0 j hj).2.2⟩
            have hres := himp hR1
            have hmap : ((List.range ln).map fun j => m1.mem.getD (pt + j) 0) =
                ((List.range ln).map fun j => m0.mem.getD (pt + j) 0) :=
              List.map_congr_left fun j hj =>
                (memFrame_false_range_getD hfr01 (fun k hk =>
                  ⟨(hR0 k hk).1, (hR0 k hk).2.1⟩) j (List.mem_range.mp hj)).2.2
            rwa [hmap] at hres⟩)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, _, h, _⟩ => h)
        (i := (5 : Fin 7)) (argEs := callArgs) (envOf := readEnv fp 7)
        (maxExtra := 7 + 4 + 14 * 5 + evalGFPolyMem logQ 31)
        (maxTime := 2 + 6 * 5 + evalGFPolyTime logQ 31)
        (fun s ⟨curCode, hltArr, hcoeffs, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have h31p : arrPtr + 31 < 2 ^ cfg.W := by
            have h30 := hltArr 30 (by decide)
            have hleMax : s.mem.length ≤ cfg.maxMem :=
              le_trans (evalDeg30_end_pre 32 s0.mem.length s.mem.length logQ memBud 12 0
                le_rfl hf1.2.2 rfl (by decide)) hm
            have h30p1 : arrPtr + 30 + 1 ≤ s.mem.length := h30
            exact lt_of_le_of_lt (le_trans h30p1 hleMax) cfg.hMaxW
          have has : argsSafe cfg witBits s.mem (envFn arrPtr 31 curCode) callArgs :=
            ⟨trivial, trivial, trivial, h31W, trivial, trivial⟩
          have hevA : evalArgs cfg witBits s.mem (envFn arrPtr 31 curCode) callArgs =
              [irredQ, logQ, arrPtr, 31, rowVal] := rfl
          have hmcA : argsMemCost callArgs = 34 := rfl
          have hsLen : s.mem.length ≤ s0.mem.length + (32 * evalDeg30StepMem + 18) :=
            le_trans hf1.2.2 (Nat.add_le_add_left (by decide) _)
          have hpre := evalDeg30_call_mem_pre s0.mem.length s.mem.length logQ memBud hsLen rfl
          have hfAll : FrameInv cfg Mut' dataBits witBits fp 7 s0 (readEnv fp 7 s) vs cs
              (32 * evalDeg30StepMem + 18) s := by
            rw [miniFrameOk_readEnv_eq hf1.1]; exact ⟨hf1.1, hf1.2.1, hsLen⟩
          rw [miniFrameOk_readEnv_eq hf1.1] at hfAll
          refine ⟨hfAll, has, ?_, ?_, ?_, ?_⟩
          · rw [hevA]; refine ⟨irredQ, logQ, arrPtr, 31, rowVal, rfl, hpLo, hpHi, hrLt, hm2W,
              h31W, h31p, fun j hj => ?_⟩
            refine ⟨hltArr j hj, by have := cfg.minAddr_ge; omega, ?_⟩
            rw [hcoeffs j hj]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
          · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
          · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_rfl
          · rw [hevA, hmcA]; dsimp only [List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]; exact le_trans hpre hm)
        (fun s s' rv ⟨curCode, hltArr, hcoeffs, hf1, hm⟩ hf' _ hp' => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hf' hp'
          rcases hp' with ⟨ir', m', pt', ln', tt', hargsEq, _, himp⟩
          have hargsEq' : [irredQ, logQ, arrPtr, 31, rowVal] =
              [ir', m', pt', ln', tt'] := hargsEq
          obtain ⟨hirEq, hmEq, hptEq, hlnEq, httEq⟩ := list5_eq_inj hargsEq'
          subst hirEq; subst hmEq; subst hptEq; subst hlnEq; subst httEq
          have hR : ∀ j, j < 31 → arrPtr + j < s.mem.length ∧ arrPtr + j ≠ cfg.M ∧
              s.mem.getD (arrPtr + j) 0 < 2 ^ logQ := fun j hj =>
            ⟨hltArr j hj, by have := cfg.minAddr_ge; omega, by
              rw [hcoeffs j hj]; exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩
          have hresEq := himp hR
          have hmap : ((List.range 31).map fun j => s.mem.getD (arrPtr + j) 0) =
              ((List.range 31).map coeffFn) :=
            List.map_congr_left fun j hj => hcoeffs j (List.mem_range.mp hj)
          rw [hmap] at hresEq
          have hrv : rv = evalDeg30Addr irredQ logQ polyCode rowVal := by
            have hhd := congrArg List.head? hresEq; cases hhd; rfl
          subst hrv
          have hupd : Function.update (envFn arrPtr 31 curCode) (5 : Fin 7)
              (evalDeg30Addr irredQ logQ polyCode rowVal) =
              envFn arrPtr (evalDeg30Addr irredQ logQ polyCode rowVal) curCode := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hf'
          have hmcA : argsMemCost callArgs = 34 := rfl
          rw [hmcA] at hf'
          exact ⟨curCode, hf', hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have htc : argsTimeCost callArgs = 17 := rfl
            rw [htc]; set P := evalGFPolyTime logQ 31; omega)
    have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 5 : MiniExpr 7).compile 0) freeFrameProg)
        cfg dataBits witBits MidCall OutPost 6 :=
      miniStateOk_mono (P' := MidCall) (Q' := OutPost) (fun _ h => h)
        (fun s' h => by
          rcases h with ⟨res, hok, hfr, hml, hp⟩
          have hmV : (MiniExpr.var 5 : MiniExpr 7).memCost = 8 := rfl
          rw [hmV] at hml
          exact ⟨res, hok, hfr, evalDeg30_ret_le s0.mem.length s'.mem.length logQ memBud hml rfl,
            hp⟩)
        le_rfl
        (miniStateOk_returnExpr_shrink (e := (.var 5 : MiniExpr 7)) (envOf := readEnv fp 7)
          (Δ := 32 * evalDeg30StepMem + 18 + 34 +
            (7 + 4 + 14 * 5 + evalGFPolyMem logQ 31) + 12)
          (args := [irredQ, logQ, polyCode, rowVal]) (PostMem := PostMem)
          (OrigMut := Mut) (fun _ h => Or.inl h) hMutB
          (fun s ⟨curCode, hf1, hm⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hmV : (MiniExpr.var 5 : MiniExpr 7).memCost = 8 := rfl
            have hle := evalDeg30_call_mem_post s0.mem.length s.mem.length logQ memBud hf1.2.2 rfl
            exact ⟨hf1, trivial, by rw [hmV]; exact le_trans hle hm⟩)
          (fun s s' ⟨curCode, hf1, _⟩ _ _ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            exact ⟨irredQ, logQ, polyCode, rowVal, rfl, rfl⟩))
    exact fun {code'} hext' =>
      (miniStateOk_seq hSetCur (miniStateOk_seq hSetD
        (miniStateOk_seq hInWhileState (miniStateOk_seq hCall hRet)))) hext'
  let restT : ℕ := 9 + (6 + (32 * (9 + 64 + 2) + (evalGFPolyTime logQ 31 + 125 + 6)))
  have hAfterAlloc : MiniStateOk lib (evalDeg30RestProg evalGFPolyOff)
      cfg dataBits witBits MidAlloc OutPost restT :=
    fun {c'} he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨arrPtr, ha1, ha2, hmid⟩ hcont' =>
      hRest arrPtr ha1 ha2 he' hc' hrel' hlen' hpc' hmid hcont'
  let P0 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 7 s0 (envFn 0 0 0) vs cs 0 s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  have hSeq : MiniStateOk lib (seqMini evalDeg30AllocProg (evalDeg30RestProg evalGFPolyOff))
      cfg dataBits witBits P0 OutPost (7 + restT) :=
    miniStateOk_seq hAlloc hAfterAlloc
  rw [evalDeg30AddrBody_eq] at hSeq
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 7 s0
      (fun j : Fin 7 => ([irredQ, logQ, polyCode, rowVal] : List ℕ).getD j.1 0) vs cs 0 s ∧
    s.mem.length + memBud ≤ cfg.maxMem
  have hmono : MiniStateOk lib (evalDeg30AddrBody evalGFPolyOff) cfg dataBits witBits
      PEntry OutPost (evalDeg30Time logQ) :=
    miniStateOk_mono (P := P0) (P' := PEntry) (Q := OutPost) (Q' := OutPost)
      (c := 7 + restT) (c' := evalDeg30Time logQ)
      (fun s ⟨hf, hm⟩ =>
        have hlen0 : s.mem.length = s0.mem.length :=
          le_antisymm (Nat.add_zero s0.mem.length ▸ hf.2.2) hf.2.1.1
        ⟨by rw [henv0] at hf; exact hf, by rw [← hlen0]; exact hm⟩)
      (fun s' h => h) (by dsimp only [restT]; exact evalDeg30_total_time_le logQ) hSeq
  have hmm' : ms.mem.length + memBud ≤ cfg.maxMem := hmm
  have htmEq : timeFn [irredQ, logQ, polyCode, rowVal] = evalDeg30Time logQ := rfl
  rw [← htmEq] at hmono
  exact hmono hext hc hrel hlen hpc ⟨hfi, hmm'⟩ hcont

/-! ### 17. `evalB2FlatWit (D, hIdx, nIn, witOff, xPtr)` -/

theorem readBigEndian_shift (len : ℕ) (f : ℕ → Bool) (base off : ℕ) :
    readBigEndian len (fun i => f (base + i)) off = readBigEndian len f (base + off) := by
  induction len generalizing off with
  | zero => rfl
  | succ k ih =>
    unfold readBigEndian
    rw [ih (off + 1), Nat.add_assoc]

private theorem finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · simp [hi]
  · simp [hi]

private theorem finRange_foldl_eq_range {α : Type _} (f : α → ℕ → α) (init : α) (n : ℕ) :
    (List.finRange n).foldl (fun a (i : Fin n) => f a i.1) init = (List.range n).foldl f init := by
  rw [← finRange_map_val n, List.foldl_map]

private theorem list_range_all_succ (n : ℕ) (p : ℕ → Bool) :
    (List.range (n + 1)).all p = ((List.range n).all p && p n) := by
  rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]

private def evalB2GateStepPure (hIdx nIn : ℕ) (pBits : ℕ → Bool)
    (acc : Bool × List Bool) (g : ℕ) : Bool × List Bool :=
  if !acc.1 then acc
  else
    let hdrBits := 2 * hIdx
    let gateBits := 2 * hIdx + 4
    let off := hdrBits + g * gateBits
    let w1 := readBigEndian hIdx pBits off
    let w2 := readBigEndian hIdx pBits (off + hIdx)
    if w1 < 2 + nIn + g ∧ w2 < 2 + nIn + g then
      let b1 := acc.2.getD w1 false
      let b2 := acc.2.getD w2 false
      let ttIdx := (if b1 then 2 else 0) + (if b2 then 1 else 0)
      let outBit := pBits (off + 2 * hIdx + ttIdx)
      (true, acc.2 ++ [outBit])
    else (false, acc.2)

private theorem evalB2_fold_len (hIdx nIn : ℕ) (pBits : ℕ → Bool) (init : List Bool)
    (hi : init.length = 2 + nIn) (k : ℕ) :
    ((List.range k).foldl (evalB2GateStepPure hIdx nIn pBits) (true, init)).1 = true →
      ((List.range k).foldl (evalB2GateStepPure hIdx nIn pBits) (true, init)).2.length =
        2 + nIn + k := by
  induction k with
  | zero => intro _; simpa using hi
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    intro hok
    have hprev :
        ((List.range k).foldl (evalB2GateStepPure hIdx nIn pBits) (true, init)).1 = true := by
      by_contra hf
      have hf' := Bool.eq_false_iff.mpr hf
      dsimp only [evalB2GateStepPure] at hok; simp [hf'] at hok
    have ih' := ih hprev
    dsimp only [evalB2GateStepPure] at hok ⊢
    rw [hprev] at hok ⊢
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hw : readBigEndian hIdx pBits (2 * hIdx + k * (2 * hIdx + 4)) < 2 + nIn + k ∧
        readBigEndian hIdx pBits (2 * hIdx + k * (2 * hIdx + 4) + hIdx) < 2 + nIn + k
    · rw [if_pos hw] at hok ⊢; simp only [List.length_append, List.length_singleton]; omega
    · rw [if_neg hw] at hok; simp at hok

private theorem evalB2_fold_false_stable (hIdx nIn : ℕ) (pBits : ℕ → Bool) (init : List Bool)
    (g k : ℕ) (hgk : g ≤ k)
    (hf : ((List.range g).foldl (evalB2GateStepPure hIdx nIn pBits) (true, init)).1 = false) :
    ((List.range k).foldl (evalB2GateStepPure hIdx nIn pBits) (true, init)).1 = false := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hgk
  clear hgk
  induction d with
  | zero => simpa using hf
  | succ d ih =>
    rw [← Nat.add_assoc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [evalB2GateStepPure]
    rw [ih]; simp only [Bool.not_false, ↓reduceIte]; exact ih

private theorem evalB2_fold_mem_eq (hIdx nIn : ℕ) (pBits : ℕ → Bool)
    (wiresPtr cfgM : ℕ) (s s' : MiniState) (g : ℕ) (acc : Bool × List Bool)
    (ha1 : acc.1 = true) (hlen : acc.2.length = 2 + nIn + g)
    (hmem : ∀ j, j < 2 + nIn + g →
      s.mem.getD (wiresPtr + j) 0 = if acc.2.getD j false then 1 else 0)
    (hw1 : readBigEndian hIdx pBits (2 * hIdx + g * (2 * hIdx + 4)) < 2 + nIn + g)
    (hw2 : readBigEndian hIdx pBits (2 * hIdx + g * (2 * hIdx + 4) + hIdx) < 2 + nIn + g)
    (outBit : Bool)
    (hout : outBit = pBits (2 * hIdx + g * (2 * hIdx + 4) + 2 * hIdx +
      ((if acc.2.getD (readBigEndian hIdx pBits (2 * hIdx + g * (2 * hIdx + 4))) false
          then 2 else 0) +
       (if acc.2.getD (readBigEndian hIdx pBits (2 * hIdx + g * (2 * hIdx + 4) + hIdx)) false
          then 1 else 0))))
    (hpres : ∀ idx, idx < s.mem.length → idx ≠ wiresPtr + (2 + nIn + g) → idx ≠ cfgM →
      s'.mem[idx]? = s.mem[idx]?)
    (hltPrev : ∀ j, j < 2 + nIn + g → wiresPtr + j < s.mem.length ∧ wiresPtr + j ≠ cfgM)
    (hset : s'.mem[wiresPtr + (2 + nIn + g)]? = some (if outBit then 1 else 0)) :
    ∀ j, j < 2 + nIn + (g + 1) →
      s'.mem.getD (wiresPtr + j) 0 =
        if (evalB2GateStepPure hIdx nIn pBits acc g).2.getD j false then 1 else 0 := by
  have hstep : (evalB2GateStepPure hIdx nIn pBits acc g).2 = acc.2 ++ [outBit] := by
    dsimp only [evalB2GateStepPure]
    rw [ha1]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hw1, hw2, and_self,
      ↓reduceIte, hout]
  rw [hstep]
  intro j hj
  by_cases hjg : j = 2 + nIn + g
  · subst hjg
    rw [getElem?_some_getD hset, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    simp
  · have hjLt : j < 2 + nIn + g := by omega
    have hne : wiresPtr + j ≠ wiresPtr + (2 + nIn + g) := by omega
    have hp := hpres (wiresPtr + j) (hltPrev j hjLt).1 hne (hltPrev j hjLt).2
    have hgd : s'.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hp]
    rw [hgd, hmem j hjLt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]

private theorem evalB2_totBits_le_gates (hIdx numGates D : ℕ)
    (htot : 2 * hIdx + numGates * (2 * hIdx + 4) ≤ D) :
    numGates ≤ D := by
  have h1 : numGates * 4 ≤ numGates * (2 * hIdx + 4) := Nat.mul_le_mul_left _ (by omega)
  omega

def evalB2PreMem (hIdx nIn D : ℕ) : ℕ := 2 * hIdx * 100 + (2 + nIn + D) + 520
def evalB2PadStepMem : ℕ := 120
def evalB2InitStepMem : ℕ := 100
def evalB2GateStepMem (hIdx : ℕ) : ℕ := 200 * hIdx + 700
def evalB2GateStepTime (hIdx : ℕ) : ℕ := 100 * hIdx + 420

def evalB2FlatWitMem (D hIdx nIn : ℕ) : ℕ :=
  evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + (nIn + 1) * evalB2InitStepMem +
    (D + 1) * evalB2GateStepMem hIdx + 300

def evalB2FlatWitTime (D hIdx nIn : ℕ) : ℕ :=
  2 * (hIdx * 50 + 160) + (D + 1) * 60 + (nIn + 1) * 50 +
    (D + 1) * evalB2GateStepTime hIdx + 400

def evalB2PadCond : MiniExpr 15 :=
  .bin .band (.var 9) (.bin .lt (.var 10) (.bin .sub (.var 0) (.var 8)))

def evalB2PadStep : List MiniInstr :=
  let bitOk : MiniExpr 15 :=
    .bin .eq (.witBit (.bin .add (.bin .add (.var 3) (.var 8)) (.var 10))) (.const 0)
  seqMini (seqMini (bitOk.compile 0) (setLocalProg 0 9))
    (seqMini ((MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).compile 0) (setLocalProg 0 10))

def evalB2InitCond : MiniExpr 15 := .bin .lt (.var 10) (.var 2)

def evalB2InitStep : List MiniInstr :=
  let sAddr : MiniExpr 15 := .bin .add (.bin .add (.var 11) (.const 2)) (.var 10)
  let sVal : MiniExpr 15 := .load (.bin .add (.var 4) (.var 10))
  seqMini (seqMini (sAddr.compile 0) (seqMini (sVal.compile 1) [⟨.store, 0⟩]))
    (seqMini ((MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).compile 0) (setLocalProg 0 10))

def evalB2GateCond : MiniExpr 15 :=
  .bin .band (.var 9) (.bin .lt (.var 10) (.var 5))

def evalB2ThenGate : List MiniInstr :=
  let sAddr : MiniExpr 15 :=
    .bin .add (.bin .add (.var 11) (.const 2)) (.bin .add (.var 2) (.var 10))
  let sVal : MiniExpr 15 :=
    .witBit (.bin .add (.bin .add (.var 12) (.bin .mul (.const 2) (.var 1)))
      (.bin .add (.bin .mul (.const 2) (.var 13)) (.var 14)))
  seqMini (seqMini ((MiniExpr.load (.bin .add (.var 11) (.var 13)) : MiniExpr 15).compile 0)
      (setLocalProg 0 13))
    (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 11) (.var 14)) : MiniExpr 15).compile 0)
        (setLocalProg 0 14))
      (seqMini (sAddr.compile 0) (seqMini (sVal.compile 1) [⟨.store, 0⟩])))

def evalB2GateStep (readBEWitOff : ℕ) : List MiniInstr :=
  let offE : MiniExpr 15 :=
    .bin .add (.bin .add (.var 3) (.bin .mul (.const 2) (.var 1)))
      (.bin .mul (.var 10) (.var 7))
  let okE : MiniExpr 15 :=
    .bin .band
      (.bin .lt (.var 13) (.bin .add (.const 2) (.bin .add (.var 2) (.var 10))))
      (.bin .lt (.var 14) (.bin .add (.const 2) (.bin .add (.var 2) (.var 10))))
  seqMini (seqMini (offE.compile 0) (setLocalProg 0 12))
    (seqMini (seqMini (compileArgs 0 ([.var 1, .var 12] : List (MiniExpr 15)))
        (seqMini [⟨.call, readBEWitOff⟩] (setLocalProg 0 13)))
      (seqMini (seqMini (compileArgs 0
            ([.var 1, .bin .add (.var 12) (.var 1)] : List (MiniExpr 15)))
          (seqMini [⟨.call, readBEWitOff⟩] (setLocalProg 0 14)))
        (seqMini (seqMini (okE.compile 0) (setLocalProg 0 9))
          (seqMini
            (seqMini ((MiniExpr.var 9 : MiniExpr 15).compile 0) (ifJzMini [] evalB2ThenGate))
            (seqMini ((MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).compile 0)
              (setLocalProg 0 10))))))

def evalB2ThenProg (readBEWitOff : ℕ) : List MiniInstr :=
  seqMini (seqMini ((MiniExpr.var 11 : MiniExpr 15).compile 0)
      (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 1) [⟨.store, 0⟩]))
    (seqMini (seqMini ((MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 15).compile 0)
        (seqMini ((MiniExpr.const 1 : MiniExpr 15).compile 1) [⟨.store, 0⟩]))
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 10))
        (seqMini (whileMini (evalB2InitCond.compile 0) evalB2InitStep)
          (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 10))
            (seqMini (whileMini (evalB2GateCond.compile 0) (evalB2GateStep readBEWitOff))
              (seqMini ((MiniExpr.bin .band (.var 9)
                  (.load (.bin .add (.var 11) (.var 6))) : MiniExpr 15).compile 0)
                (setLocalProg 0 9)))))))

def evalB2PreludeProg (readBEWitOff : ℕ) : List MiniInstr :=
  let gBitsE : MiniExpr 15 := .bin .add (.bin .mul (.const 2) (.var 1)) (.const 4)
  let totE : MiniExpr 15 :=
    .bin .add (.bin .mul (.const 2) (.var 1)) (.bin .mul (.var 5) (.var 7))
  let okE : MiniExpr 15 :=
    .bin .band (.bin .eq (.bin .lt (.var 0) (.var 8)) (.const 0))
      (.bin .lt (.var 6) (.bin .add (.const 2) (.bin .add (.var 2) (.var 5))))
  let allocE : MiniExpr 15 :=
    .bin .mul (.var 9) (.bin .add (.const 2) (.bin .add (.var 2) (.var 5)))
  seqMini (seqMini (compileArgs 0 ([.var 1, .var 3] : List (MiniExpr 15)))
      (seqMini [⟨.call, readBEWitOff⟩] (setLocalProg 0 5)))
    (seqMini (seqMini (compileArgs 0
          ([.var 1, .bin .add (.var 3) (.var 1)] : List (MiniExpr 15)))
        (seqMini [⟨.call, readBEWitOff⟩] (setLocalProg 0 6)))
      (seqMini (seqMini (gBitsE.compile 0) (setLocalProg 0 7))
        (seqMini (seqMini (totE.compile 0) (setLocalProg 0 8))
          (seqMini (seqMini (okE.compile 0) (setLocalProg 0 9))
            (seqMini (allocE.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 11)))))))

def evalB2PostAllocProg (readBEWitOff : ℕ) : List MiniInstr :=
  seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 10))
    (seqMini (whileMini (evalB2PadCond.compile 0) evalB2PadStep)
      (seqMini (seqMini ((MiniExpr.var 9 : MiniExpr 15).compile 0)
          (ifJzMini [] (evalB2ThenProg readBEWitOff)))
        (seqMini ((MiniExpr.var 9 : MiniExpr 15).compile 0) freeFrameProg)))

/-- Deterministic flat `B_2` circuit evaluator on witness slice `witOff` and input array `xPtr`.
Locals (`K = 15`): `0: D`, `1: hIdx`, `2: nIn`, `3: witOff`, `4: xPtr`,
`5: numGates`, `6: outWire`, `7: gateBits`, `8: totBits`, `9: ok`,
`10: idx`, `11: wiresPtr`, `12: off`, `13: w1`, `14: w2`. -/
def evalB2FlatWitBody (readBEWitOff : ℕ) : List MiniInstr :=
  seqMini (evalB2PreludeProg readBEWitOff) (evalB2PostAllocProg readBEWitOff)

def evalB2FlatWitCode (readBEWitOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 5 15) (evalB2FlatWitBody readBEWitOff)

private def evalB2Env (D hIdx nIn witOff xPtr numGates outWire gateBits totBits ok idx
    wiresPtr off w1 w2 : ℕ) (j : Fin 15) : ℕ :=
  match j.1 with
  | 0 => D | 1 => hIdx | 2 => nIn | 3 => witOff | 4 => xPtr
  | 5 => numGates | 6 => outWire | 7 => gateBits | 8 => totBits | 9 => ok
  | 10 => idx | 11 => wiresPtr | 12 => off | 13 => w1 | _ => w2

private theorem evalB2_pad_mem_le (idx D s0Len sLen Δ0 memBud a extra : ℕ)
    (hidx : idx < D) (hs : sLen ≤ s0Len + (Δ0 + (idx + 1) * evalB2PadStepMem + a))
    (hex : a + extra ≤ evalB2PadStepMem)
    (hΔ : Δ0 + (D + 1) * evalB2PadStepMem ≤ memBud) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : idx + 2 ≤ D + 1 := by omega
  have h2 : (idx + 1) * evalB2PadStepMem + evalB2PadStepMem ≤ (D + 1) * evalB2PadStepMem := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  omega

private theorem evalB2_pad_end_le (idx D s0Len sLen Δ0 memBud extra : ℕ)
    (hidx : idx ≤ D) (hs : sLen ≤ s0Len + (Δ0 + (idx + 1) * evalB2PadStepMem))
    (hΔ : Δ0 + (D + 1) * evalB2PadStepMem + 50 ≤ memBud) (hex : extra ≤ 50) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : idx + 1 ≤ D + 1 := by omega
  have h2 : (idx + 1) * evalB2PadStepMem ≤ (D + 1) * evalB2PadStepMem :=
    Nat.mul_le_mul_right _ h1
  omega

private theorem evalB2_pad_succ (idx s0Len sLen Δ0 a b : ℕ)
    (hs : sLen ≤ s0Len + (Δ0 + (idx + 1) * evalB2PadStepMem + a) + b)
    (hab : a + b ≤ evalB2PadStepMem) :
    sLen ≤ s0Len + (Δ0 + (idx + 2) * evalB2PadStepMem) := by
  rw [Nat.succ_mul (idx + 1)]; omega

private theorem evalB2PadLoop_ok {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut' : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {D hIdx nIn witOff xPtr numGates outWire gateBits totBits wiresPtr Δ0 memBud : ℕ}
    (ok0 : Bool)
    (hok0 : ok0 = true → totBits ≤ D)
    (hwitW : witOff + D < 2 ^ cfg.W)
    (hΔ : Δ0 + (D + 1) * evalB2PadStepMem + 50 ≤ memBud) :
    MiniStateOk lib (whileMini (evalB2PadCond.compile 0) evalB2PadStep) cfg dataBits witBits
      (fun s => FrameInv cfg Mut' dataBits witBits fp 15 s0
          (evalB2Env D hIdx nIn witOff xPtr numGates outWire gateBits totBits
            (if ok0 then 1 else 0) 0 wiresPtr 0 0 0) vs cs (Δ0 + 12) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s => ∃ idx, FrameInv cfg Mut' dataBits witBits fp 15 s0
          (evalB2Env D hIdx nIn witOff xPtr numGates outWire gateBits totBits
            (if ok0 ∧ (List.range (D - totBits)).all
              (fun d => !(if witOff + totBits + d < cfg.wLen
                then witBits (witOff + totBits + d) else false)) then 1 else 0)
            idx wiresPtr 0 0 0) vs cs
          (Δ0 + (D + 1) * evalB2PadStepMem + 38) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      ((D + 1) * 55) := by
  let wSlice : ℕ → Bool := fun i => if i < cfg.wLen then witBits i else false
  let padPref : ℕ → Bool := fun k => (List.range k).all fun d => !wSlice (witOff + totBits + d)
  let okValFn : ℕ → ℕ := fun k => if ok0 ∧ padPref k then 1 else 0
  let envAt : ℕ → ℕ → Fin 15 → ℕ := fun k okV =>
    evalB2Env D hIdx nIn witOff xPtr numGates outWire gateBits totBits okV k wiresPtr 0 0 0
  let InInv : MiniState → Prop := fun s =>
    ∃ idx, idx ≤ D - totBits ∧ (idx > 0 → ok0 = true) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt idx (okValFn idx)) vs cs
        (Δ0 + (idx + 1) * evalB2PadStepMem) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let InBodyPreAt : ℕ → MiniState → Prop := fun idx s =>
    ok0 = true ∧ padPref idx = true ∧ idx < D - totBits ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt idx 1) vs cs
        (Δ0 + (idx + 1) * evalB2PadStepMem + 38) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let InBodyPre : MiniState → Prop := fun s => ∃ idx, InBodyPreAt idx s
  let InPost : MiniState → Prop := fun s =>
    ∃ idx, FrameInv cfg Mut' dataBits witBits fp 15 s0
      (envAt idx (okValFn (D - totBits))) vs cs
      (Δ0 + (D + 1) * evalB2PadStepMem + 38) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let InVar : MiniState → ℕ := fun s =>
    if readEnv fp 15 s 9 = 1 then (D - totBits) - readEnv fp 15 s 10 else 0
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hInBody : MiniExecBlockOk lib evalB2PadStep cfg dataBits witBits
      InBodyPre (fun sc s' => InInv s' ∧ InVar s' < InVar sc) (fun _ => 33) := by
    intro cB heB offB msB bB remB hcB hrelB hlenB hpcB ⟨idx, hok, hpref, hlt, hfB0, hmB0⟩ hcB0
    have htotD : totBits ≤ D := hok0 hok
    have hvar0 : InVar msB = D - totBits - idx := by
      dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfB0.1]; rfl
    let bitOk : MiniExpr 15 :=
      .bin .eq (.witBit (.bin .add (.bin .add (.var 3) (.var 8)) (.var 10))) (.const 0)
    let nextOk : ℕ := if !wSlice (witOff + totBits + idx) then 1 else 0
    let MidOk : MiniState → Prop := fun s =>
      FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt idx nextOk) vs cs
        (Δ0 + (idx + 1) * evalB2PadStepMem + 82) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hSetOk : MiniStateOk lib (seqMini (bitOk.compile 0) (setLocalProg 0 9))
        cfg dataBits witBits (InBodyPreAt idx) MidOk 22 :=
      miniStateOk_setVar (i := (9 : Fin 15)) (e := bitOk)
        (P := InBodyPreAt idx) (Q := MidOk) (envOf := readEnv fp 15)
        (fun s ⟨_, _, hlt', hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hwt : witOff + totBits < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hwitW
          have hwa : witOff + totBits + idx < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hwitW
          have hsafe : bitOk.safe cfg witBits s.mem (envAt idx 1) :=
            ⟨isMiniBinOp_eq, ⟨isMiniBinOp_add, ⟨isMiniBinOp_add, trivial, trivial, hwt⟩,
              trivial, hwa⟩, Nat.two_pow_pos _, trivial⟩
          have hmc : bitOk.memCost = 34 := rfl
          have hle := evalB2_pad_mem_le idx D s0.mem.length s.mem.length Δ0 memBud 38 (34 + 14)
            (by omega) hf1.2.2 (by dsimp only [evalB2PadStepMem]; omega) (by omega)
          rw [hmc]
          exact ⟨hf1, hsafe, by rw [Nat.add_assoc]; exact le_trans hle hm⟩)
        (fun s s' ⟨_, _, _, hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hwb : MiniExpr.eval cfg witBits s.mem (envAt idx 1)
              (.witBit (.bin .add (.bin .add (.var 3) (.var 8)) (.var 10))) =
              if wSlice (witOff + totBits + idx) then 1 else 0 := by
            dsimp only [MiniExpr.eval, wSlice]
            change (if witOff + totBits + idx < cfg.wLen then
              if witBits (witOff + totBits + idx) then 1 else 0 else 0) =
              if (if witOff + totBits + idx < cfg.wLen then
                witBits (witOff + totBits + idx) else false) then 1 else 0
            by_cases hw : witOff + totBits + idx < cfg.wLen <;> simp [hw]
          have hev : bitOk.eval cfg witBits s.mem (envAt idx 1) = nextOk := by
            change (if MiniExpr.eval cfg witBits s.mem (envAt idx 1)
                (.witBit (.bin .add (.bin .add (.var 3) (.var 8)) (.var 10))) = 0
                then 1 else 0) = nextOk
            rw [hwb]; dsimp only [nextOk]; cases wSlice (witOff + totBits + idx) <;> rfl
          rw [hev] at hfi
          have hupd : Function.update (envAt idx 1) (9 : Fin 15) nextOk = envAt idx nextOk := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : bitOk.memCost = 34 := rfl
          have hs' : s'.mem.length ≤ s0.mem.length + (Δ0 + (idx + 1) * evalB2PadStepMem + 82) := by
            have h1 := hfi.2.2; rw [hmc] at h1; omega
          exact ⟨⟨hfi.1, hfi.2.1, hs'⟩, hm⟩)
    have hInc : MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).compile 0)
          (setLocalProg 0 10))
        cfg dataBits witBits MidOk (fun s' => InInv s' ∧ InVar s' < D - totBits - idx) 11 :=
      miniStateOk_setVar (i := (10 : Fin 15))
        (e := (.bin .add (.var 10) (.const 1) : MiniExpr 15))
        (P := MidOk) (Q := fun s' => InInv s' ∧ InVar s' < D - totBits - idx)
        (envOf := readEnv fp 15)
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hiW : idx + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hwitW
          have hmc : (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).memCost = 12 := rfl
          have hle := evalB2_pad_mem_le idx D s0.mem.length s.mem.length Δ0 memBud 82 (12 + 14)
            (by omega) hf1.2.2 (by dsimp only [evalB2PadStepMem]; omega) (by omega)
          rw [hmc]
          exact ⟨hf1, ⟨isMiniBinOp_add, trivial, h1W, hiW⟩,
            by rw [Nat.add_assoc]; exact le_trans hle hm⟩)
        (fun s s' ⟨hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).eval cfg witBits s.mem
              (envAt idx nextOk) = idx + 1 := rfl
          rw [hev] at hfi
          have hupd : Function.update (envAt idx nextOk) (10 : Fin 15) (idx + 1) =
              envAt (idx + 1) nextOk := by funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hpref' : padPref (idx + 1) = !wSlice (witOff + totBits + idx) := by
            dsimp only [padPref] at hpref ⊢
            rw [list_range_all_succ, hpref, Bool.true_and]
          have hokEq : nextOk = okValFn (idx + 1) := by
            dsimp only [nextOk, okValFn]
            rw [hok, hpref']; simp
          rw [hokEq] at hfi
          have hmc : (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).memCost = 12 := rfl
          have hs' := evalB2_pad_succ idx s0.mem.length s'.mem.length Δ0 82 (12 + 10)
            (by have h1 := hfi.2.2; rw [hmc] at h1; omega) (by dsimp only [evalB2PadStepMem]; omega)
          have hinv' : InInv s' := ⟨idx + 1, hlt, fun _ => hok, ⟨hfi.1, hfi.2.1, hs'⟩, hm⟩
          have hvar' : InVar s' = if okValFn (idx + 1) = 1 then D - totBits - (idx + 1) else 0 := by
            dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
          refine ⟨hinv', ?_⟩
          rw [hvar']
          split_ifs with hv <;> omega)
    have hBodySeq : MiniStateOk lib evalB2PadStep cfg dataBits witBits
        (InBodyPreAt idx) (fun s' => InInv s' ∧ InVar s' < D - totBits - idx) 33 :=
      miniStateOk_seq hSetOk hInc
    exact miniStateOk_mono (P := InBodyPreAt idx) (P' := InBodyPreAt idx)
      (Q := fun s' => InInv s' ∧ InVar s' < D - totBits - idx)
      (Q' := fun s' => InInv s' ∧ InVar s' < InVar msB) (c := 33) (c' := 33)
      (fun _ h => h) (fun _ ⟨hi, hv⟩ => ⟨hi, by rw [hvar0]; exact hv⟩) le_rfl
      hBodySeq heB hcB hrelB hlenB hpcB ⟨hok, hpref, hlt, hfB0, hmB0⟩ hcB0
  have hInWhile : MiniExecBlockOk lib (whileMini (evalB2PadCond.compile 0) evalB2PadStep)
      cfg dataBits witBits InInv (fun _ s' => InPost s')
      (fun s => (InVar s + 1) * (evalB2PadCond.timeCost + 33 + 2)) :=
    miniStateOk_whileExpr InInv InBodyPre InPost InVar (readEnv fp 15) evalB2PadCond 33 vs cs
      (fun s hinv => by
        rcases hinv with ⟨idx, hleD, _, hf1, hm⟩
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : evalB2PadCond.memCost = 38 := rfl
        have hle := evalB2_pad_end_le idx D s0.mem.length s.mem.length Δ0 memBud (38 + 12)
          (by omega) hf1.2.2 hΔ (by decide)
        exact ⟨hf1.1, ⟨isMiniBinOp_band, trivial, ⟨isMiniBinOp_lt, trivial,
          ⟨isMiniBinOp_sub, trivial, trivial, trivial⟩, trivial⟩, trivial⟩,
          by rw [hmc]; exact le_trans hle hm⟩)
      hInBody
      (fun s s1 ⟨idx, hleD, _, hf1, hm⟩ hfr hml hf1' hcz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz
        have hev : evalB2PadCond.eval cfg witBits s.mem (envAt idx (okValFn idx)) =
            if okValFn idx ≠ 0 ∧ idx < D - totBits then 1 else 0 := by
          dsimp only [evalB2PadCond, MiniExpr.eval, miniBinEval, envAt, evalB2Env, okValFn]
          by_cases hc1 : ok0 ∧ padPref idx <;> by_cases hc2 : idx < D - totBits <;>
            simp [hc1, hc2]
        rw [hev] at hcz
        have hnotC : ¬ (okValFn idx ≠ 0 ∧ idx < D - totBits) := by
          by_contra hc; rw [if_pos hc] at hcz; cases hcz
        have hFinalOk : okValFn idx = okValFn (D - totBits) := by
          by_cases h1 : ok0 ∧ padPref idx
          · have hneq : ¬ (idx < D - totBits) := fun hl => hnotC ⟨by simp [okValFn, h1], hl⟩
            have hid : idx = D - totBits := by omega
            rw [hid]
          · dsimp only [okValFn]
            have h1' : ¬ (ok0 = true ∧ padPref (D - totBits) = true) := by
              intro ⟨ha, hb⟩
              apply h1 ⟨ha, ?_⟩
              dsimp only [padPref] at hb ⊢
              rw [List.all_eq_true] at hb ⊢
              intro d hd
              exact hb d (List.mem_range.mpr (lt_of_lt_of_le (List.mem_range.mp hd) hleD))
            rw [if_neg h1, if_neg h1']
        rw [miniFrameOk_readEnv_eq hf1.1, hFinalOk] at hf1'
        have hmc : evalB2PadCond.memCost = 38 := rfl
        have hml1 := evalB2_pad_end_le idx D s0.mem.length s.mem.length Δ0 memBud 38
          (le_trans hleD (Nat.sub_le _ _)) hf1.2.2 hΔ (by decide)
        have hs1 : s1.mem.length ≤ s0.mem.length + (Δ0 + (D + 1) * evalB2PadStepMem + 38) := by
          have h1 : (idx + 1) * evalB2PadStepMem ≤ (D + 1) * evalB2PadStepMem :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 := hf1.2.2; rw [hmc] at hml; omega
        exact ⟨idx, ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hs1⟩, hm⟩)
      (fun s s1 ⟨idx, hleD, _, hf1, hm⟩ hfr hml hf1' hcnz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
        have hev : evalB2PadCond.eval cfg witBits s.mem (envAt idx (okValFn idx)) =
            if okValFn idx ≠ 0 ∧ idx < D - totBits then 1 else 0 := by
          dsimp only [evalB2PadCond, MiniExpr.eval, miniBinEval, envAt, evalB2Env, okValFn]
          by_cases hc1 : ok0 ∧ padPref idx <;> by_cases hc2 : idx < D - totBits <;>
            simp [hc1, hc2]
        rw [hev] at hcnz
        have hcond : okValFn idx ≠ 0 ∧ idx < D - totBits := by
          by_contra hc; rw [if_neg hc] at hcnz; contradiction
        have hok1 : ok0 = true ∧ padPref idx = true := by
          by_contra hc
          have hz : okValFn idx = 0 := by dsimp only [okValFn]; rw [if_neg hc]
          exact hcond.1 hz
        have hokEq1 : okValFn idx = 1 := by dsimp only [okValFn]; rw [if_pos hok1]
        rw [hokEq1] at hf1
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        have hmc : evalB2PadCond.memCost = 38 := rfl
        have hs1 : s1.mem.length ≤ s0.mem.length + (Δ0 + (idx + 1) * evalB2PadStepMem + 38) := by
          have h2 := hf1.2.2; rw [hmc] at hml; omega
        have hvar1 : InVar s1 = D - totBits - idx := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1']; rfl
        have hvars : InVar s = D - totBits - idx := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        exact ⟨⟨idx, hok1.1, hok1.2, hcond.2,
          ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hs1⟩, hm⟩,
          by rw [hvar1, hvars]⟩)
      (fun _ s' _ hinv => by
        rcases hinv with ⟨idx, hleD, _, hf1, hm⟩
        exact ⟨hf1.1.1.hLen, le_trans (evalB2_pad_end_le idx D s0.mem.length s'.mem.length Δ0
          memBud 4 (le_trans hleD (Nat.sub_le _ _)) hf1.2.2 hΔ (by decide)) hm⟩)
      (fun s p ⟨idx, hok, hpref, hlt, hf1, hm⟩ =>
        ⟨idx, hok, hpref, hlt, frameInv_with_pc p hf1, hm⟩)
      (fun _ _ => rfl)
      (fun s p ⟨idx, hle, hp, hf1, hm⟩ => ⟨idx, hle, hp, frameInv_with_pc p hf1, hm⟩)
      (fun s p ⟨idx, hf1, hm⟩ => ⟨idx, frameInv_with_pc p hf1, hm⟩)
      (fun s ⟨idx, hok, hpref, hlt, hf1, _⟩ => by
        dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]
        exact Nat.sub_pos_of_lt hlt)
  let PreGoal : MiniState → Prop := fun s =>
    FrameInv cfg Mut' dataBits witBits fp 15 s0
      (evalB2Env D hIdx nIn witOff xPtr numGates outWire gateBits totBits
        (if ok0 then 1 else 0) 0 wiresPtr 0 0 0) vs cs (Δ0 + 12) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let PostGoal : MiniState → Prop := fun s =>
    ∃ idx, FrameInv cfg Mut' dataBits witBits fp 15 s0
      (evalB2Env D hIdx nIn witOff xPtr numGates outWire gateBits totBits
        (if ok0 ∧ padPref (D - totBits) then 1 else 0)
        idx wiresPtr 0 0 0) vs cs (Δ0 + (D + 1) * evalB2PadStepMem + 38) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  have hFin : MiniStateOk lib (whileMini (evalB2PadCond.compile 0) evalB2PadStep)
      cfg dataBits witBits PreGoal PostGoal ((D + 1) * 55) :=
    miniExecBlockOk_mono
      (Pre := InInv) (Pre' := PreGoal)
      (Post := fun _ s' => InPost s') (Post' := fun _ s' => PostGoal s')
      (Cost := fun s => (InVar s + 1) * (evalB2PadCond.timeCost + 33 + 2))
      (Cost' := fun _ => (D + 1) * 55)
      (fun s ⟨hf1, hm⟩ => by
        have hok0Eq : (if ok0 then 1 else 0) = okValFn 0 := by
          dsimp only [okValFn, padPref]; simp
        rw [hok0Eq] at hf1
        exact ⟨0, Nat.zero_le _, fun h => absurd h (by omega),
          ⟨hf1.1, hf1.2.1, by have := hf1.2.2; dsimp only [evalB2PadStepMem]; omega⟩, hm⟩)
      (fun _ _ _ ⟨idx, hf1, hm⟩ => ⟨idx, hf1, hm⟩)
      (fun s ⟨hf1, _⟩ => by
        have hvarLe : InVar s ≤ D := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]
          split_ifs <;> omega
        have htc : evalB2PadCond.timeCost = 19 := rfl
        rw [htc]
        exact Nat.mul_le_mul (Nat.add_le_add_right hvarLe 1) (by decide))
      hInWhile
  intro code hext
  exact hFin hext

private theorem evalB2_mut_bound {cfg : MiniCfg} {Mut Mut' : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {s : MiniState} {fp K : ℕ} {vs cs : List ℕ} {w len : ℕ}
    (hMut' : Mut' = fun a => Mut a ∨ (w ≤ a ∧ a < w + len))
    (hmok : MiniMachineOk cfg (frameMut Mut' fp K) dataBits witBits s vs cs)
    (j : ℕ) (hj : j < len) :
    w + j < s.mem.length :=
  (hmok.hMutBound (w + j)
    (Or.inl (hMut'.symm ▸ Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj w⟩))).2

private theorem initWires_getD {nIn : ℕ} (xBits : Fin nIn → Bool) (j : ℕ) (hj : j < nIn) :
    ([false, true] ++ (List.finRange nIn).map xBits).getD (2 + j) false = xBits ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
    show 2 + j - ([false, true] : List Bool).length = j by simp]
  simp [hj]

private theorem evalB2_init_mem_le (idx nIn s0Len sLen Δ1 memBud a extra : ℕ)
    (hidx : idx < nIn) (hs : sLen ≤ s0Len + (Δ1 + (idx + 1) * evalB2InitStepMem + a))
    (hex : a + extra ≤ evalB2InitStepMem)
    (hΔ : Δ1 + (nIn + 1) * evalB2InitStepMem ≤ memBud) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : idx + 2 ≤ nIn + 1 := by omega
  have h2 : (idx + 1) * evalB2InitStepMem + evalB2InitStepMem ≤ (nIn + 1) * evalB2InitStepMem := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  omega

private theorem evalB2_init_end_le (idx nIn s0Len sLen Δ1 memBud extra : ℕ)
    (hidx : idx ≤ nIn) (hs : sLen ≤ s0Len + (Δ1 + (idx + 1) * evalB2InitStepMem))
    (hΔ : Δ1 + (nIn + 1) * evalB2InitStepMem + 30 ≤ memBud) (hex : extra ≤ 30) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : idx + 1 ≤ nIn + 1 := by omega
  have h2 : (idx + 1) * evalB2InitStepMem ≤ (nIn + 1) * evalB2InitStepMem :=
    Nat.mul_le_mul_right _ h1
  omega

private theorem evalB2_init_succ (idx s0Len sLen Δ1 a b : ℕ)
    (hs : sLen ≤ s0Len + (Δ1 + (idx + 1) * evalB2InitStepMem + a) + b)
    (hab : a + b ≤ evalB2InitStepMem) :
    sLen ≤ s0Len + (Δ1 + (idx + 2) * evalB2InitStepMem) := by
  rw [Nat.succ_mul (idx + 1)]; omega

private theorem evalB2InitLoop_ok {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut Mut' : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState}
    {vs cs : List ℕ}
    {D hIdx nIn witOff xPtr numGates outWire gateBits totBits wiresPtr Δ1 memBud : ℕ}
    (hMltFp : cfg.M < fp)
    (hfpOrig : orig.mem.length + 2 = fp)
    (hfpK : fp + 15 ≤ s0.mem.length)
    (hwires1 : s0.mem.length ≤ wiresPtr)
    (hfrOrig : MemFrame cfg.M (fun _ => False) orig s0)
    (hMut' : Mut' = fun a => Mut a ∨ (wiresPtr ≤ a ∧ a < wiresPtr + (2 + nIn + numGates)))
    (hxOrig : ∀ j, j < nIn →
      xPtr + j < orig.mem.length ∧ xPtr + j ≠ cfg.M ∧ orig.mem.getD (xPtr + j) 0 < 2)
    (hnInW : 2 + nIn < 2 ^ cfg.W)
    (hxW : xPtr + nIn < 2 ^ cfg.W)
    (hΔ : Δ1 + (nIn + 1) * evalB2InitStepMem + 30 ≤ memBud) :
    MiniStateOk lib (whileMini (evalB2InitCond.compile 0) evalB2InitStep) cfg dataBits witBits
      (fun s =>
        (∀ j, j < 2 → s.mem.getD (wiresPtr + j) 0 =
          if ([false, true] ++ (List.finRange nIn).map
            (fun k : Fin nIn => decide (orig.mem.getD (xPtr + k.1) 0 = 1))).getD j false
          then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (evalB2Env D hIdx nIn witOff xPtr numGates outWire gateBits totBits
            1 0 wiresPtr 0 0 0) vs cs (Δ1 + 12) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s =>
        (∀ j, j < 2 + nIn → s.mem.getD (wiresPtr + j) 0 =
          if ([false, true] ++ (List.finRange nIn).map
            (fun k : Fin nIn => decide (orig.mem.getD (xPtr + k.1) 0 = 1))).getD j false
          then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (evalB2Env D hIdx nIn witOff xPtr numGates outWire gateBits totBits
            1 nIn wiresPtr 0 0 0) vs cs (Δ1 + (nIn + 1) * evalB2InitStepMem + 18) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      ((nIn + 1) * 48) := by
  let xBits : Fin nIn → Bool := fun k => decide (orig.mem.getD (xPtr + k.1) 0 = 1)
  let initWires : List Bool := [false, true] ++ (List.finRange nIn).map xBits
  let envAt : ℕ → Fin 15 → ℕ := fun k =>
    evalB2Env D hIdx nIn witOff xPtr numGates outWire gateBits totBits 1 k wiresPtr 0 0 0
  let InInv : MiniState → Prop := fun s =>
    ∃ idx, idx ≤ nIn ∧
      (∀ j, j < 2 + idx → s.mem.getD (wiresPtr + j) 0 =
        if initWires.getD j false then 1 else 0) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt idx) vs cs
        (Δ1 + (idx + 1) * evalB2InitStepMem) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let InBodyPreAt : ℕ → MiniState → Prop := fun idx s =>
    idx < nIn ∧
      (∀ j, j < 2 + idx → s.mem.getD (wiresPtr + j) 0 =
        if initWires.getD j false then 1 else 0) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt idx) vs cs
        (Δ1 + (idx + 1) * evalB2InitStepMem + 18) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let InBodyPre : MiniState → Prop := fun s => ∃ idx, InBodyPreAt idx s
  let InPost : MiniState → Prop := fun s =>
    (∀ j, j < 2 + nIn → s.mem.getD (wiresPtr + j) 0 =
      if initWires.getD j false then 1 else 0) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt nIn) vs cs
      (Δ1 + (nIn + 1) * evalB2InitStepMem + 18) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let InVar : MiniState → ℕ := fun s => nIn - readEnv fp 15 s 10
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h2W : 2 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hInBody : MiniExecBlockOk lib evalB2InitStep cfg dataBits witBits
      InBodyPre (fun sc s' => InInv s' ∧ InVar s' < InVar sc) (fun _ => 36) := by
    intro cB heB offB msB bB remB hcB hrelB hlenB hpcB ⟨idx, hlt, hwires, hfB0, hmB0⟩ hcB0
    have hvar0 : InVar msB = nIn - idx := by
      dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfB0.1]; rfl
    let sAddr : MiniExpr 15 := .bin .add (.bin .add (.var 11) (.const 2)) (.var 10)
    let sVal : MiniExpr 15 := .load (.bin .add (.var 4) (.var 10))
    let MidStore : MiniState → Prop := fun s =>
      (∀ j, j < 2 + (idx + 1) → s.mem.getD (wiresPtr + j) 0 =
        if initWires.getD j false then 1 else 0) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt idx) vs cs
        (Δ1 + (idx + 1) * evalB2InitStepMem + 60) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hStore : MiniStateOk lib
        (seqMini (sAddr.compile 0) (seqMini (sVal.compile 1) [⟨.store, 0⟩]))
        cfg dataBits witBits (InBodyPreAt idx) MidStore 24 :=
      miniStateOk_store (addrE := sAddr) (valE := sVal) (envOf := readEnv fp 15)
        (fun s ⟨hlt', _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmemW := fun j (hj : j < 2 + nIn + numGates) =>
            evalB2_mut_bound hMut' hf1.1.1 j hj
          have hleMem : s.mem.length ≤ cfg.maxMem :=
            le_trans (evalB2_init_mem_le idx nIn s0.mem.length s.mem.length Δ1 memBud 18 0 hlt'
              hf1.2.2 (by dsimp only [evalB2InitStepMem]; omega) (by omega)) hm
          have hw2W : wiresPtr + 2 < 2 ^ cfg.W :=
            lt_trans (hmemW 2 (by omega)) (lt_of_le_of_lt hleMem cfg.hMaxW)
          have hw2iLt : wiresPtr + 2 + idx < s.mem.length := by
            have := hmemW (2 + idx) (by omega); omega
          have hw2iW : wiresPtr + 2 + idx < 2 ^ cfg.W :=
            lt_trans hw2iLt (lt_of_le_of_lt hleMem cfg.hMaxW)
          have hx0 : ∀ k, k < nIn → xPtr + k < s0.mem.length ∧ xPtr + k ≠ cfg.M ∧
              s0.mem.getD (xPtr + k) 0 = orig.mem.getD (xPtr + k) 0 :=
            fun k hk => memFrame_false_range_getD hfrOrig
              (fun j hj => ⟨(hxOrig j hj).1, (hxOrig j hj).2.1⟩) k hk
          have hxS := memFrame_mut_range_getD hf1.2.1
            (fun k hk => ⟨(hx0 k hk).1, (hx0 k hk).2.1, by have := (hxOrig k hk).1; omega⟩)
            idx hlt'
          have hsA : sAddr.safe cfg witBits s.mem (envAt idx) :=
            ⟨isMiniBinOp_add, ⟨isMiniBinOp_add, trivial, h2W, hw2W⟩, trivial, hw2iW⟩
          have hsV : sVal.safe cfg witBits s.mem (envAt idx) :=
            ⟨⟨isMiniBinOp_add, trivial, trivial,
                show xPtr + idx < 2 ^ cfg.W from lt_of_le_of_lt (by omega) hxW⟩,
              hxS.1, hxS.2.1⟩
          have hmcA : sAddr.memCost = 22 := rfl
          have hmcV : sVal.memCost = 20 := rfl
          have hle := evalB2_init_mem_le idx nIn s0.mem.length s.mem.length Δ1 memBud 18
            (22 + 20 + 12) hlt' hf1.2.2
            (by dsimp only [evalB2InitStepMem]; omega) (by omega)
          refine ⟨hf1, hsA, hsV, by rw [hmcA, hmcV]; omega, ?_⟩
          change Mut' (wiresPtr + 2 + idx) ∧
            ¬ (fp ≤ wiresPtr + 2 + idx ∧ wiresPtr + 2 + idx < fp + 15) ∧
            s0.mem.length ≤ wiresPtr + 2 + idx ∧ wiresPtr + 2 + idx < s.mem.length
          refine ⟨?_, by omega, by omega, hw2iLt⟩
          rw [hMut']; exact Or.inr ⟨by omega, by omega⟩)
        (fun s s' ⟨hlt', hwires', hf1, hm⟩ hf' hml' hpres hset => by
          have henv : readEnv fp 15 s = envAt idx := miniFrameOk_readEnv_eq hf1.1
          rw [henv] at hf' hpres hset
          have hevA : sAddr.eval cfg witBits s.mem (envAt idx) = wiresPtr + 2 + idx := rfl
          have hx0 : ∀ k, k < nIn → xPtr + k < s0.mem.length ∧ xPtr + k ≠ cfg.M ∧
              s0.mem.getD (xPtr + k) 0 = orig.mem.getD (xPtr + k) 0 :=
            fun k hk => memFrame_false_range_getD hfrOrig
              (fun j hj => ⟨(hxOrig j hj).1, (hxOrig j hj).2.1⟩) k hk
          have hxS := memFrame_mut_range_getD hf1.2.1
            (fun k hk => ⟨(hx0 k hk).1, (hx0 k hk).2.1, by have := (hxOrig k hk).1; omega⟩)
            idx hlt'
          have hevV : sVal.eval cfg witBits s.mem (envAt idx) =
              if xBits ⟨idx, hlt'⟩ then 1 else 0 := by
            change s.mem.getD (xPtr + idx) 0 = _
            rw [hxS.2.2.2, (hx0 idx hlt').2.2]
            have hlt2 := (hxOrig idx hlt').2.2
            dsimp only [xBits]
            have h01 : orig.mem.getD (xPtr + idx) 0 = 0 ∨ orig.mem.getD (xPtr + idx) 0 = 1 := by
              omega
            change orig.mem.getD (xPtr + idx) 0 =
              if decide (orig.mem.getD (xPtr + idx) 0 = 1) = true then 1 else 0
            rcases h01 with h0 | h1
            · rw [h0]; rfl
            · rw [h1]; rfl
          rw [hevA] at hpres hset
          rw [hevV] at hset
          have hwires'' : ∀ j, j < 2 + (idx + 1) →
              s'.mem.getD (wiresPtr + j) 0 = if initWires.getD j false then 1 else 0 := by
            intro j hj
            by_cases hji : j = 2 + idx
            · subst hji
              have hshow : wiresPtr + (2 + idx) = wiresPtr + 2 + idx := by omega
              rw [hshow, getElem?_some_getD hset, initWires_getD xBits idx hlt']
            · have hjLt : j < 2 + idx := by omega
              have hmemPrev := evalB2_mut_bound hMut' hf1.1.1 j (by omega)
              have hne : wiresPtr + j ≠ wiresPtr + 2 + idx := by omega
              have hneM : wiresPtr + j ≠ cfg.M := by omega
              have hget := hpres (wiresPtr + j) hmemPrev hne hneM
              have hgd : s'.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
              rw [hgd]; exact hwires' j hjLt
          have hmcA : sAddr.memCost = 22 := rfl
          have hmcV : sVal.memCost = 20 := rfl
          have hs' : s'.mem.length ≤ s0.mem.length + (Δ1 + (idx + 1) * evalB2InitStepMem + 60) := by
            have h1 := hf'.2.2; rw [hmcA, hmcV] at h1; omega
          exact ⟨hwires'', ⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have h1 : sAddr.timeCost = 11 := rfl
            have h2 : sVal.timeCost = 10 := rfl
            rw [h1, h2]; omega)
    have hInc : MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).compile 0)
          (setLocalProg 0 10))
        cfg dataBits witBits MidStore (fun s' => InInv s' ∧ InVar s' < nIn - idx) 11 :=
      miniStateOk_setVar (i := (10 : Fin 15))
        (e := (.bin .add (.var 10) (.const 1) : MiniExpr 15)) (envOf := readEnv fp 15)
        (fun s ⟨_, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hiW : idx + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hnInW
          have hmc : (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).memCost = 12 := rfl
          have hle := evalB2_init_mem_le idx nIn s0.mem.length s.mem.length Δ1 memBud 60
            (12 + 14) hlt hf1.2.2 (by dsimp only [evalB2InitStepMem]; omega) (by omega)
          exact ⟨hf1, ⟨isMiniBinOp_add, trivial, h1W, hiW⟩,
            by rw [hmc, Nat.add_assoc]; exact le_trans hle hm⟩)
        (fun s s' ⟨hwires', hf1, hm⟩ hfi hfr => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).eval cfg witBits s.mem
              (envAt idx) = idx + 1 := rfl
          rw [hev] at hfi
          have hupd : Function.update (envAt idx) (10 : Fin 15) (idx + 1) = envAt (idx + 1) := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hwires'' : ∀ j, j < 2 + (idx + 1) →
              s'.mem.getD (wiresPtr + j) 0 = if initWires.getD j false then 1 else 0 := by
            intro j hj
            have hmemPrev := evalB2_mut_bound hMut' hf1.1.1 j (by omega)
            have hneM : wiresPtr + j ≠ cfg.M := by omega
            have hnot : ¬ (fp ≤ wiresPtr + j ∧ wiresPtr + j < fp + 15) := by omega
            have hget := hfr.2 (wiresPtr + j) hmemPrev hnot hneM
            have hgd : s'.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
            rw [hgd]; exact hwires' j hj
          have hmc : (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).memCost = 12 := rfl
          have hs' := evalB2_init_succ idx s0.mem.length s'.mem.length Δ1 60 (12 + 14)
            (by have h1 := hfi.2.2; rw [hmc] at h1; omega)
            (by dsimp only [evalB2InitStepMem]; omega)
          have hinv' : InInv s' := ⟨idx + 1, hlt, hwires'', ⟨hfi.1, hfi.2.1, hs'⟩, hm⟩
          have hvar' : InVar s' = nIn - (idx + 1) := by
            dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
          exact ⟨hinv', by rw [hvar']; omega⟩)
    have hBodySeq : MiniStateOk lib evalB2InitStep cfg dataBits witBits
        (InBodyPreAt idx) (fun s' => InInv s' ∧ InVar s' < nIn - idx) 35 :=
      miniStateOk_seq hStore hInc
    exact miniStateOk_mono (P := InBodyPreAt idx) (P' := InBodyPreAt idx)
      (Q := fun s' => InInv s' ∧ InVar s' < nIn - idx)
      (Q' := fun s' => InInv s' ∧ InVar s' < InVar msB) (c := 35) (c' := 36)
      (fun _ h => h) (fun _ ⟨hi, hv⟩ => ⟨hi, by rw [hvar0]; exact hv⟩) (by decide)
      hBodySeq heB hcB hrelB hlenB hpcB ⟨hlt, hwires, hfB0, hmB0⟩ hcB0
  have hInWhile : MiniExecBlockOk lib (whileMini (evalB2InitCond.compile 0) evalB2InitStep)
      cfg dataBits witBits InInv (fun _ s' => InPost s')
      (fun s => (InVar s + 1) * (evalB2InitCond.timeCost + 36 + 2)) :=
    miniStateOk_whileExpr InInv InBodyPre InPost InVar (readEnv fp 15) evalB2InitCond 36 vs cs
      (fun s hinv => by
        rcases hinv with ⟨idx, hle, _, hf1, hm⟩
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : evalB2InitCond.memCost = 18 := rfl
        have hleMax := evalB2_init_end_le idx nIn s0.mem.length s.mem.length Δ1 memBud (18 + 12)
          hle hf1.2.2 hΔ (by decide)
        exact ⟨hf1.1, ⟨isMiniBinOp_lt, trivial, trivial, trivial⟩,
          by rw [hmc]; exact le_trans hleMax hm⟩)
      hInBody
      (fun s s1 ⟨idx, hle, hwires, hf1, hm⟩ hfr hml hf1' hcz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz
        have hev : evalB2InitCond.eval cfg witBits s.mem (envAt idx) =
            if idx < nIn then 1 else 0 := rfl
        rw [hev] at hcz
        have hidxN : idx = nIn := by
          by_contra hne
          rw [if_pos (lt_of_le_of_ne hle hne)] at hcz; cases hcz
        rw [hidxN] at hwires hf1
        have hwires1 : ∀ j, j < 2 + nIn →
            s1.mem.getD (wiresPtr + j) 0 = if initWires.getD j false then 1 else 0 := by
          intro j hj
          have hmemPrev := evalB2_mut_bound hMut' hf1.1.1 j (by omega)
          have hneM : wiresPtr + j ≠ cfg.M := by omega
          have hget := hfr.2 (wiresPtr + j) hmemPrev (fun h => h) hneM
          have hgd : s1.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
          rw [hgd]; exact hwires j hj
        have hmc : evalB2InitCond.memCost = 18 := rfl
        have hs1 : s1.mem.length ≤ s0.mem.length + (Δ1 + (nIn + 1) * evalB2InitStepMem + 18) := by
          have h1 := hf1.2.2; rw [hmc] at hml; omega
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        exact ⟨hwires1, ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hs1⟩, hm⟩)
      (fun s s1 ⟨idx, hle, hwires, hf1, hm⟩ hfr hml hf1' hcnz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
        have hev : evalB2InitCond.eval cfg witBits s.mem (envAt idx) =
            if idx < nIn then 1 else 0 := rfl
        rw [hev] at hcnz
        have hlt : idx < nIn := by
          by_cases h : idx < nIn
          · exact h
          · rw [if_neg h] at hcnz; contradiction
        have hwires1 : ∀ j, j < 2 + idx →
            s1.mem.getD (wiresPtr + j) 0 = if initWires.getD j false then 1 else 0 := by
          intro j hj
          have hmemPrev := evalB2_mut_bound hMut' hf1.1.1 j (by omega)
          have hneM : wiresPtr + j ≠ cfg.M := by omega
          have hget := hfr.2 (wiresPtr + j) hmemPrev (fun h => h) hneM
          have hgd : s1.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
          rw [hgd]; exact hwires j hj
        have hmc : evalB2InitCond.memCost = 18 := rfl
        have hs1 : s1.mem.length ≤ s0.mem.length + (Δ1 + (idx + 1) * evalB2InitStepMem + 18) := by
          have h1 := hf1.2.2; rw [hmc] at hml; omega
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        have hvar1 : InVar s1 = nIn - idx := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1']; rfl
        have hvars : InVar s = nIn - idx := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        exact ⟨⟨idx, hlt, hwires1, ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hs1⟩, hm⟩,
          by rw [hvar1, hvars]⟩)
      (fun _ s' _ hinv => by
        rcases hinv with ⟨idx, hle, _, hf1, hm⟩
        exact ⟨hf1.1.1.hLen, le_trans (evalB2_init_end_le idx nIn s0.mem.length s'.mem.length Δ1
          memBud 4 hle hf1.2.2 hΔ (by decide)) hm⟩)
      (fun s p ⟨idx, hlt, hwires, hf1, hm⟩ => ⟨idx, hlt, hwires, frameInv_with_pc p hf1, hm⟩)
      (fun _ _ => rfl)
      (fun s p ⟨idx, hle, hwires, hf1, hm⟩ => ⟨idx, hle, hwires, frameInv_with_pc p hf1, hm⟩)
      (fun s p ⟨hwires, hf1, hm⟩ => ⟨hwires, frameInv_with_pc p hf1, hm⟩)
      (fun s h => by
        rcases h with ⟨idx, hlt', _, hf1, _⟩
        dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; exact Nat.sub_pos_of_lt hlt')
  let PreInit : MiniState → Prop := fun s =>
    (∀ j, j < 2 → s.mem.getD (wiresPtr + j) 0 =
      if initWires.getD j false then 1 else 0) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt 0) vs cs (Δ1 + 12) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let PostInit : MiniState → Prop := fun s =>
    (∀ j, j < 2 + nIn → s.mem.getD (wiresPtr + j) 0 =
      if initWires.getD j false then 1 else 0) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt nIn) vs cs
      (Δ1 + (nIn + 1) * evalB2InitStepMem + 18) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  have hFin : MiniStateOk lib (whileMini (evalB2InitCond.compile 0) evalB2InitStep)
      cfg dataBits witBits PreInit PostInit ((nIn + 1) * 48) :=
    miniExecBlockOk_mono
      (Pre := InInv) (Pre' := PreInit)
      (Post := fun _ s' => InPost s') (Post' := fun _ s' => PostInit s')
      (Cost := fun s => (InVar s + 1) * (evalB2InitCond.timeCost + 36 + 2))
      (Cost' := fun _ => (nIn + 1) * 48)
      (fun s ⟨hwires, hf1, hm⟩ =>
        ⟨0, Nat.zero_le _, hwires,
          ⟨hf1.1, hf1.2.1, by have := hf1.2.2; dsimp only [evalB2InitStepMem]; omega⟩, hm⟩)
      (fun _ _ _ h => h)
      (fun s ⟨_, hf1, _⟩ => by
        have hvar : InVar s = nIn := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        have htc : evalB2InitCond.timeCost = 9 := rfl
        rw [hvar, htc]; omega)
      hInWhile
  intro code hext
  exact hFin hext

private theorem evalB2_gate_mem_le (g numGates hIdx s0Len sLen Δ2 memBud a extra : ℕ)
    (hg : g < numGates) (hs : sLen ≤ s0Len + (Δ2 + (g + 1) * evalB2GateStepMem hIdx + a))
    (hex : a + extra ≤ evalB2GateStepMem hIdx)
    (hΔ : Δ2 + (numGates + 1) * evalB2GateStepMem hIdx ≤ memBud) :
    sLen + extra ≤ s0Len + memBud := by
  set G := evalB2GateStepMem hIdx
  have h1 : g + 2 ≤ numGates + 1 := by omega
  have h2 : (g + 1) * G + G ≤ (numGates + 1) * G := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  omega

private theorem evalB2_gate_mid_le (g numGates hIdx s0Len sLen Δ2 memBud a extra : ℕ)
    (hg : g < numGates)
    (hs : sLen ≤ s0Len + (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (hIdx * 100 + a)))
    (hex : a + extra ≤ 700)
    (hΔ : Δ2 + (numGates + 1) * evalB2GateStepMem hIdx ≤ memBud) :
    sLen + extra ≤ s0Len + memBud := by
  set G := evalB2GateStepMem hIdx
  have h1 : g + 2 ≤ numGates + 1 := by omega
  have h2 : (g + 1) * G + G ≤ (numGates + 1) * G := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  have hG : hIdx * 100 + a + extra ≤ G := by dsimp only [G, evalB2GateStepMem]; omega
  omega

private theorem evalB2_gate_tail_le (g numGates hIdx s0Len sLen Δ2 memBud a extra : ℕ)
    (hg : g < numGates)
    (hs : sLen ≤ s0Len + (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + a)))
    (hex : a + extra ≤ 700)
    (hΔ : Δ2 + (numGates + 1) * evalB2GateStepMem hIdx ≤ memBud) :
    sLen + extra ≤ s0Len + memBud := by
  set G := evalB2GateStepMem hIdx
  have h1 : g + 2 ≤ numGates + 1 := by omega
  have h2 : (g + 1) * G + G ≤ (numGates + 1) * G := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  have hG : 200 * hIdx + a + extra ≤ G := by dsimp only [G, evalB2GateStepMem]; omega
  omega

private theorem evalB2_gate_succ (g hIdx s0Len sLen Δ2 a b : ℕ)
    (hs : sLen ≤ s0Len + (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + a)) + b)
    (hab : a + b ≤ 700) :
    sLen ≤ s0Len + (Δ2 + (g + 2) * evalB2GateStepMem hIdx) := by
  rw [Nat.succ_mul (g + 1)]
  dsimp only [evalB2GateStepMem] at *
  omega

private theorem evalB2_gate_end_le (g numGates hIdx s0Len sLen Δ2 memBud extra : ℕ)
    (hg : g ≤ numGates) (hs : sLen ≤ s0Len + (Δ2 + (g + 1) * evalB2GateStepMem hIdx))
    (hΔ : Δ2 + (numGates + 1) * evalB2GateStepMem hIdx + 40 ≤ memBud) (hex : extra ≤ 40) :
    sLen + extra ≤ s0Len + memBud := by
  have h1 : g + 1 ≤ numGates + 1 := by omega
  have h2 : (g + 1) * evalB2GateStepMem hIdx ≤ (numGates + 1) * evalB2GateStepMem hIdx :=
    Nat.mul_le_mul_right _ h1
  omega

private theorem evalB2_gate_step_time_le (hIdx : ℕ) :
    26 + (50 * hIdx + 120) + (50 * hIdx + 130) + 38 + 77 + 11 ≤
      evalB2GateStepTime hIdx - 16 := by
  dsimp only [evalB2GateStepTime]; omega

private theorem evalB2ThenGate_eq :
    let sAddrG : MiniExpr 15 :=
      .bin .add (.bin .add (.var 11) (.const 2)) (.bin .add (.var 2) (.var 10))
    let sValG : MiniExpr 15 :=
      .witBit (.bin .add (.bin .add (.var 12) (.bin .mul (.const 2) (.var 1)))
        (.bin .add (.bin .mul (.const 2) (.var 13)) (.var 14)))
    seqMini (seqMini ((MiniExpr.load (.bin .add (.var 11) (.var 13)) : MiniExpr 15).compile 0)
        (setLocalProg 0 13))
      (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 11) (.var 14)) : MiniExpr 15).compile 0)
          (setLocalProg 0 14))
        (seqMini (sAddrG.compile 0) (seqMini (sValG.compile 1) [⟨.store, 0⟩]))) =
      evalB2ThenGate :=
  rfl

private theorem evalB2ThenGate_ok {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut Mut' : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {D hIdx nIn witOff xPtr numGates outWire gateBits wiresPtr Δ2 memBud
      g w1Val w2Val : ℕ}
    (initWires : List Bool)
    (hInitLen : initWires.length = 2 + nIn)
    (hMltFp : cfg.M < fp) (hfpK : fp + 15 ≤ s0.mem.length) (hwires1 : s0.mem.length ≤ wiresPtr)
    (hMut' : Mut' = fun a => Mut a ∨ (wiresPtr ≤ a ∧ a < wiresPtr + (2 + nIn + numGates)))
    (hgBits : gateBits = 2 * hIdx + 4) (hnInG : 2 + nIn + numGates < 2 ^ cfg.W)
    (hwitW : witOff + D < 2 ^ cfg.W)
    (hΔ : Δ2 + (numGates + 1) * evalB2GateStepMem hIdx + 40 ≤ memBud)
    (hg : g < numGates) (hoffValLt : witOff + 2 * hIdx + g * gateBits + 2 * hIdx + 4 ≤ witOff + D)
    (h2W : 2 < 2 ^ cfg.W) (h2hW : 2 * hIdx < 2 ^ cfg.W)
    (ha1 : ((List.range g).foldl (evalB2GateStepPure hIdx nIn
      (fun i => if witOff + i < cfg.wLen then witBits (witOff + i) else false))
      (true, initWires)).1 = true)
    (hlenG : ((List.range g).foldl (evalB2GateStepPure hIdx nIn
      (fun i => if witOff + i < cfg.wLen then witBits (witOff + i) else false))
      (true, initWires)).2.length = 2 + nIn + g)
    (hw1Eq : w1Val = readBigEndian hIdx
      (fun i => if witOff + i < cfg.wLen then witBits (witOff + i) else false)
      (2 * hIdx + g * gateBits))
    (hw2Eq : w2Val = readBigEndian hIdx
      (fun i => if witOff + i < cfg.wLen then witBits (witOff + i) else false)
      (2 * hIdx + g * gateBits + hIdx)) :
    let wSlice : ℕ → Bool := fun i => if i < cfg.wLen then witBits i else false
    let pSlice : ℕ → Bool := fun i => wSlice (witOff + i)
    let accAt : ℕ → Bool × List Bool := fun k =>
      (List.range k).foldl (evalB2GateStepPure hIdx nIn pSlice) (true, initWires)
    let totBits := 2 * hIdx + numGates * gateBits
    let offNext := witOff + 2 * hIdx + g * gateBits
    let envAt : ℕ → ℕ → ℕ → ℕ → ℕ → Fin 15 → ℕ := fun okV gV offV w1V w2V =>
      evalB2Env D hIdx nIn witOff xPtr numGates outWire gateBits totBits okV gV wiresPtr
        offV w1V w2V
    let okNext : Bool := decide (w1Val < 2 + nIn + g ∧ w2Val < 2 + nIn + g)
    MiniStateOk lib evalB2ThenGate cfg dataBits witBits
      (fun s => okNext = true ∧
        (∀ j, j < 2 + nIn + g → s.mem.getD (wiresPtr + j) 0 =
          if (accAt g).2.getD j false then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt 1 g offNext w1Val w2Val) vs cs
          (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 462)) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s => ∃ w1' w2',
        ((accAt (g + 1)).1 = true → (accAt (g + 1)).2.length = 2 + nIn + (g + 1) ∧
          ∀ j, j < 2 + nIn + (g + 1) →
            s.mem.getD (wiresPtr + j) 0 = if (accAt (g + 1)).2.getD j false then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (envAt (if (accAt (g + 1)).1 then 1 else 0) g offNext w1' w2') vs cs
          (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 602)) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      71 := by
  intro wSlice pSlice accAt totBits offNext envAt okNext cG heG offG msG bG remG
    hcG hrelG hlenCG hpcG hpG hcontG
  have hps :
      (fun i => if witOff + i < cfg.wLen then witBits (witOff + i) else false) = pSlice := rfl
  rw [hps] at ha1 hlenG hw1Eq hw2Eq
  let MidAfterIf : MiniState → Prop := fun s =>
    ∃ w1' w2',
      ((accAt (g + 1)).1 = true → (accAt (g + 1)).2.length = 2 + nIn + (g + 1) ∧
        ∀ j, j < 2 + nIn + (g + 1) →
          s.mem.getD (wiresPtr + j) 0 = if (accAt (g + 1)).2.getD j false then 1 else 0) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (envAt (if (accAt (g + 1)).1 then 1 else 0) g offNext w1' w2') vs cs
        (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 602)) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let b1Bool := (accAt g).2.getD w1Val false
  let b2Bool := (accAt g).2.getD w2Val false
  let b1Val := if b1Bool then 1 else 0
  let b2Val := if b2Bool then 1 else 0
  let PreThen : MiniState → Prop := fun s =>
    okNext = true ∧
    (∀ j, j < 2 + nIn + g → s.mem.getD (wiresPtr + j) 0 =
      if (accAt g).2.getD j false then 1 else 0) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt 1 g offNext w1Val w2Val) vs cs
      (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 462)) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let MidB1 : MiniState → Prop := fun s =>
    okNext = true ∧
    (∀ j, j < 2 + nIn + g → s.mem.getD (wiresPtr + j) 0 =
      if (accAt g).2.getD j false then 1 else 0) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt 1 g offNext b1Val w2Val) vs cs
      (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 492)) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  have hLoadB1 : MiniStateOk lib
      (seqMini ((MiniExpr.load (.bin .add (.var 11) (.var 13)) : MiniExpr 15).compile 0)
        (setLocalProg 0 13))
      cfg dataBits witBits PreThen MidB1 15 :=
    miniStateOk_setVar (i := (13 : Fin 15))
      (e := (.load (.bin .add (.var 11) (.var 13)) : MiniExpr 15)) (envOf := readEnv fp 15)
      (fun s ⟨hokN, _, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hw1 : w1Val < 2 + nIn + g := (of_decide_eq_true hokN).1
        have hmemW := evalB2_mut_bound hMut' hf1.1.1 w1Val (by omega)
        have hleMem : s.mem.length ≤ cfg.maxMem :=
          le_trans (evalB2_gate_tail_le g numGates hIdx s0.mem.length s.mem.length Δ2 memBud
            462 0 hg hf1.2.2 (by decide) (by omega)) hm
        have hwW : wiresPtr + w1Val < 2 ^ cfg.W :=
          lt_trans hmemW (lt_of_le_of_lt hleMem cfg.hMaxW)
        have hmc :
            (MiniExpr.load (.bin .add (.var 11) (.var 13)) : MiniExpr 15).memCost = 20 := rfl
        have hle := evalB2_gate_tail_le g numGates hIdx s0.mem.length s.mem.length Δ2 memBud
          462 (20 + 14) hg hf1.2.2 (by decide) (by omega)
        exact ⟨hf1, ⟨⟨isMiniBinOp_add, trivial, trivial, hwW⟩, hmemW,
            show wiresPtr + w1Val ≠ cfg.M from by omega⟩,
          by rw [hmc, Nat.add_assoc]; exact le_trans hle hm⟩)
      (fun s s' ⟨hokN, hwires', hf1, hm⟩ hfi hfr => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hw1 : w1Val < 2 + nIn + g := (of_decide_eq_true hokN).1
        have hev : (MiniExpr.load (.bin .add (.var 11) (.var 13)) : MiniExpr 15).eval
            cfg witBits s.mem (envAt 1 g offNext w1Val w2Val) = b1Val := by
          change s.mem.getD (wiresPtr + w1Val) 0 = b1Val
          exact hwires' w1Val hw1
        rw [hev] at hfi
        have hupd : Function.update (envAt 1 g offNext w1Val w2Val) (13 : Fin 15) b1Val =
            envAt 1 g offNext b1Val w2Val := by funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hwires'' : ∀ j, j < 2 + nIn + g →
            s'.mem.getD (wiresPtr + j) 0 = if (accAt g).2.getD j false then 1 else 0 := by
          intro j hj
          have hmemPrev := evalB2_mut_bound hMut' hf1.1.1 j (by omega)
          have hget := hfr.2 (wiresPtr + j) hmemPrev (by omega) (by omega)
          have hgd : s'.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
          rw [hgd]; exact hwires' j hj
        have hmc :
            (MiniExpr.load (.bin .add (.var 11) (.var 13)) : MiniExpr 15).memCost = 20 := rfl
        have hs' : s'.mem.length ≤ s0.mem.length +
            (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 492)) := by
          have h1 := hf1.2.2; have h2 := hfi.2.2; rw [hmc] at h2; omega
        exact ⟨hokN, hwires'', ⟨hfi.1, hfi.2.1, hs'⟩, hm⟩)
  let MidB2 : MiniState → Prop := fun s =>
    okNext = true ∧
    (∀ j, j < 2 + nIn + g → s.mem.getD (wiresPtr + j) 0 =
      if (accAt g).2.getD j false then 1 else 0) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt 1 g offNext b1Val b2Val) vs cs
      (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 522)) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  have hLoadB2 : MiniStateOk lib
      (seqMini ((MiniExpr.load (.bin .add (.var 11) (.var 14)) : MiniExpr 15).compile 0)
        (setLocalProg 0 14))
      cfg dataBits witBits MidB1 MidB2 15 :=
    miniStateOk_setVar (i := (14 : Fin 15))
      (e := (.load (.bin .add (.var 11) (.var 14)) : MiniExpr 15)) (envOf := readEnv fp 15)
      (fun s ⟨hokN, _, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hw2 : w2Val < 2 + nIn + g := (of_decide_eq_true hokN).2
        have hmemW := evalB2_mut_bound hMut' hf1.1.1 w2Val (by omega)
        have hleMem : s.mem.length ≤ cfg.maxMem :=
          le_trans (evalB2_gate_tail_le g numGates hIdx s0.mem.length s.mem.length Δ2 memBud
            492 0 hg hf1.2.2 (by decide) (by omega)) hm
        have hwW : wiresPtr + w2Val < 2 ^ cfg.W :=
          lt_trans hmemW (lt_of_le_of_lt hleMem cfg.hMaxW)
        have hmc :
            (MiniExpr.load (.bin .add (.var 11) (.var 14)) : MiniExpr 15).memCost = 20 := rfl
        have hle := evalB2_gate_tail_le g numGates hIdx s0.mem.length s.mem.length Δ2 memBud
          492 (20 + 14) hg hf1.2.2 (by decide) (by omega)
        exact ⟨hf1, ⟨⟨isMiniBinOp_add, trivial, trivial, hwW⟩, hmemW,
            show wiresPtr + w2Val ≠ cfg.M from by omega⟩,
          by rw [hmc, Nat.add_assoc]; exact le_trans hle hm⟩)
      (fun s s' ⟨hokN, hwires', hf1, hm⟩ hfi hfr => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hw2 : w2Val < 2 + nIn + g := (of_decide_eq_true hokN).2
        have hev : (MiniExpr.load (.bin .add (.var 11) (.var 14)) : MiniExpr 15).eval
            cfg witBits s.mem (envAt 1 g offNext b1Val w2Val) = b2Val := by
          change s.mem.getD (wiresPtr + w2Val) 0 = b2Val
          exact hwires' w2Val hw2
        rw [hev] at hfi
        have hupd : Function.update (envAt 1 g offNext b1Val w2Val) (14 : Fin 15) b2Val =
            envAt 1 g offNext b1Val b2Val := by funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hwires'' : ∀ j, j < 2 + nIn + g →
            s'.mem.getD (wiresPtr + j) 0 = if (accAt g).2.getD j false then 1 else 0 := by
          intro j hj
          have hmemPrev := evalB2_mut_bound hMut' hf1.1.1 j (by omega)
          have hget := hfr.2 (wiresPtr + j) hmemPrev (by omega) (by omega)
          have hgd : s'.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
          rw [hgd]; exact hwires' j hj
        have hmc :
            (MiniExpr.load (.bin .add (.var 11) (.var 14)) : MiniExpr 15).memCost = 20 := rfl
        have hs' : s'.mem.length ≤ s0.mem.length +
            (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 522)) := by
          have h1 := hf1.2.2; have h2 := hfi.2.2; rw [hmc] at h2; omega
        exact ⟨hokN, hwires'', ⟨hfi.1, hfi.2.1, hs'⟩, hm⟩)
  let sAddrG : MiniExpr 15 :=
    .bin .add (.bin .add (.var 11) (.const 2)) (.bin .add (.var 2) (.var 10))
  let sValG : MiniExpr 15 :=
    .witBit (.bin .add (.bin .add (.var 12) (.bin .mul (.const 2) (.var 1)))
      (.bin .add (.bin .mul (.const 2) (.var 13)) (.var 14)))
  have hStoreG : MiniStateOk lib
      (seqMini (sAddrG.compile 0) (seqMini (sValG.compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits MidB2 MidAfterIf 41 :=
    miniStateOk_store (addrE := sAddrG) (valE := sValG) (envOf := readEnv fp 15)
      (fun s ⟨_, _, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmemW := fun j (hj : j < 2 + nIn + numGates) =>
          evalB2_mut_bound hMut' hf1.1.1 j hj
        have hleMem : s.mem.length ≤ cfg.maxMem :=
          le_trans (evalB2_gate_tail_le g numGates hIdx s0.mem.length s.mem.length Δ2 memBud
            522 0 hg hf1.2.2 (by decide) (by omega)) hm
        have hw2W : wiresPtr + 2 < 2 ^ cfg.W :=
          lt_trans (hmemW 2 (by omega)) (lt_of_le_of_lt hleMem cfg.hMaxW)
        have hnIg : nIn + g < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hnInG
        have hwAllLt : wiresPtr + (2 + nIn + g) < s.mem.length := hmemW (2 + nIn + g) (by omega)
        have hwAllW : wiresPtr + 2 + (nIn + g) < 2 ^ cfg.W :=
          lt_trans (by omega : wiresPtr + 2 + (nIn + g) < s.mem.length)
            (lt_of_le_of_lt hleMem cfg.hMaxW)
        have hb12 : b1Val ≤ 1 := by dsimp only [b1Val]; split_ifs <;> omega
        have hb22 : b2Val ≤ 1 := by dsimp only [b2Val]; split_ifs <;> omega
        have hsA : sAddrG.safe cfg witBits s.mem (envAt 1 g offNext b1Val b2Val) :=
          ⟨isMiniBinOp_add, ⟨isMiniBinOp_add, trivial, h2W, hw2W⟩,
            ⟨isMiniBinOp_add, trivial, trivial, hnIg⟩,
            show wiresPtr + 2 + (nIn + g) < 2 ^ cfg.W from hwAllW⟩
        have h4W : 4 ≤ 2 ^ cfg.W :=
          le_trans (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
        have hsV : sValG.safe cfg witBits s.mem (envAt 1 g offNext b1Val b2Val) :=
          ⟨isMiniBinOp_add, ⟨isMiniBinOp_add, trivial, ⟨isMiniBinOp_mul, h2W, trivial, h2hW⟩,
              show offNext + 2 * hIdx < 2 ^ cfg.W from lt_of_le_of_lt (by omega) hwitW⟩,
            ⟨isMiniBinOp_add, ⟨isMiniBinOp_mul, h2W, trivial,
                show 2 * b1Val < 2 ^ cfg.W from lt_of_lt_of_le (by omega) h4W⟩,
              trivial,
              show 2 * b1Val + b2Val < 2 ^ cfg.W from lt_of_lt_of_le (by omega) h4W⟩,
            show offNext + 2 * hIdx + (2 * b1Val + b2Val) < 2 ^ cfg.W from
              lt_of_le_of_lt (by omega) hwitW⟩
        have hmcA : sAddrG.memCost = 32 := rfl
        have hmcV : sValG.memCost = 48 := rfl
        have hevA : sAddrG.eval cfg witBits s.mem (envAt 1 g offNext b1Val b2Val) =
            wiresPtr + (2 + nIn + g) := by
          change wiresPtr + 2 + (nIn + g) = wiresPtr + (2 + nIn + g); omega
        have hle := evalB2_gate_tail_le g numGates hIdx s0.mem.length s.mem.length Δ2 memBud
          522 (32 + 48 + 12) hg hf1.2.2 (by decide) (by omega)
        refine ⟨hf1, hsA, hsV, by rw [hmcA, hmcV]; exact le_trans hle hm, ?_⟩
        rw [hevA, hMut']
        exact ⟨Or.inr ⟨by omega, by omega⟩, by omega, by omega, by omega⟩)
      (fun s s' ⟨hokN, hwires', hf1, hm⟩ hf' hml' hpres hset => by
        have henv : readEnv fp 15 s = envAt 1 g offNext b1Val b2Val :=
          miniFrameOk_readEnv_eq hf1.1
        rw [henv] at hf' hpres hset
        have hevA : sAddrG.eval cfg witBits s.mem (envAt 1 g offNext b1Val b2Val) =
            wiresPtr + (2 + nIn + g) := by
          change wiresPtr + 2 + (nIn + g) = wiresPtr + (2 + nIn + g); omega
        have httEq : 2 * b1Val + b2Val =
            (if b1Bool then 2 else 0) + (if b2Bool then 1 else 0) := by
          dsimp only [b1Val, b2Val]; cases b1Bool <;> cases b2Bool <;> rfl
        let outB := pSlice (2 * hIdx + g * gateBits + 2 * hIdx +
          ((if b1Bool then 2 else 0) + (if b2Bool then 1 else 0)))
        have hevV : sValG.eval cfg witBits s.mem (envAt 1 g offNext b1Val b2Val) =
            if outB then 1 else 0 := by
          have hidxEq : (offNext + 2 * hIdx) + (2 * b1Val + b2Val) =
              witOff + (2 * hIdx + g * gateBits + 2 * hIdx +
              ((if b1Bool then 2 else 0) + (if b2Bool then 1 else 0))) := by
            dsimp only [offNext]; rw [httEq]; omega
          change (if (offNext + 2 * hIdx) + (2 * b1Val + b2Val) < cfg.wLen then
            if witBits ((offNext + 2 * hIdx) + (2 * b1Val + b2Val)) then 1 else 0 else 0) =
            if outB then 1 else 0
          rw [hidxEq]
          by_cases hlt : witOff + (2 * hIdx + g * gateBits + 2 * hIdx +
              ((if b1Bool then 2 else 0) + (if b2Bool then 1 else 0))) < cfg.wLen <;>
            simp [outB, pSlice, wSlice, hlt]
        rw [hevA] at hpres hset
        rw [hevV] at hset
        have haccNext : (accAt (g + 1)).1 = true := by
          dsimp only [accAt]; rw [List.range_succ, List.foldl_append, List.foldl_cons,
            List.foldl_nil, evalB2GateStepPure, ha1]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hw := of_decide_eq_true hokN
          rw [← hgBits, ← hw1Eq, ← hw2Eq]; simp [hw]
        have hltPrev :
            ∀ j, j < 2 + nIn + g → wiresPtr + j < s.mem.length ∧ wiresPtr + j ≠ cfg.M :=
          fun j hj => ⟨evalB2_mut_bound hMut' hf1.1.1 j (by omega), by omega⟩
        have hwires'' : ∀ j, j < 2 + nIn + (g + 1) →
            s'.mem.getD (wiresPtr + j) 0 = if (accAt (g + 1)).2.getD j false then 1 else 0 := by
          have hstep : accAt (g + 1) = evalB2GateStepPure hIdx nIn pSlice (accAt g) g := by
            dsimp only [accAt]
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hstep]
          have hw := of_decide_eq_true hokN
          exact evalB2_fold_mem_eq hIdx nIn pSlice wiresPtr cfg.M s s' g (accAt g)
            ha1 hlenG hwires' (by rw [← hgBits, ← hw1Eq]; exact hw.1)
            (by rw [← hgBits, ← hw2Eq]; exact hw.2)
            outB (by simp [outB, b1Bool, b2Bool, hgBits, hw1Eq, hw2Eq]) hpres hltPrev hset
        have hmcA : sAddrG.memCost = 32 := rfl
        have hmcV : sValG.memCost = 48 := rfl
        have hs' : s'.mem.length ≤ s0.mem.length +
            (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 602)) := by
          have h1 := hf1.2.2; have h2 := hf'.2.2; rw [hmcA, hmcV] at h2; omega
        dsimp only [MidAfterIf]
        refine ⟨b1Val, b2Val, fun _ => ⟨evalB2_fold_len hIdx nIn pSlice initWires
          hInitLen (g + 1) haccNext, hwires''⟩, ?_, hm⟩
        rw [haccNext]; exact ⟨hf'.1, hf'.2.1, hs'⟩)
    |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hThenSeq : MiniStateOk lib _ cfg dataBits witBits PreThen MidAfterIf 71 :=
    miniStateOk_seq hLoadB1 (miniStateOk_seq hLoadB2 hStoreG)
  rw [evalB2ThenGate_eq] at hThenSeq
  exact hThenSeq heG hcG hrelG hlenCG hpcG hpG hcontG

private theorem evalB2GateStep_eq (readBEWitOff : ℕ) :
    let offE : MiniExpr 15 :=
      .bin .add (.bin .add (.var 3) (.bin .mul (.const 2) (.var 1)))
        (.bin .mul (.var 10) (.var 7))
    let okE : MiniExpr 15 :=
      .bin .band
        (.bin .lt (.var 13) (.bin .add (.const 2) (.bin .add (.var 2) (.var 10))))
        (.bin .lt (.var 14) (.bin .add (.const 2) (.bin .add (.var 2) (.var 10))))
    seqMini (seqMini (offE.compile 0) (setLocalProg 0 12))
      (seqMini (seqMini (compileArgs 0 ([.var 1, .var 12] : List (MiniExpr 15)))
          (seqMini [⟨.call, readBEWitOff⟩] (setLocalProg 0 13)))
        (seqMini (seqMini (compileArgs 0
              ([.var 1, .bin .add (.var 12) (.var 1)] : List (MiniExpr 15)))
            (seqMini [⟨.call, readBEWitOff⟩] (setLocalProg 0 14)))
          (seqMini (seqMini (okE.compile 0) (setLocalProg 0 9))
            (seqMini
              (seqMini ((MiniExpr.var 9 : MiniExpr 15).compile 0) (ifJzMini [] evalB2ThenGate))
              (seqMini ((MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).compile 0)
                (setLocalProg 0 10)))))) =
      evalB2GateStep readBEWitOff :=
  rfl

private theorem evalB2GateLoop_ok {lib : List MiniInstr} {readBEWitOff : ℕ} {cfg : MiniCfg}
    {Mut Mut' : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState}
    {vs cs : List ℕ}
    {D hIdx nIn witOff xPtr numGates outWire gateBits wiresPtr Δ2 memBud : ℕ}
    (initWires : List Bool)
    (hInitLen : initWires.length = 2 + nIn)
    (hReadBE : MiniSubSpec readBEWitSliceCode lib readBEWitOff cfg dataBits witBits
      (fun _ args => ∃ len off, args = [len, off] ∧ 2 ^ len < 2 ^ cfg.W ∧ off + len < 2 ^ cfg.W)
      (fun _ args _ res => ∃ len off, args = [len, off] ∧
        res = [readBigEndian len (fun i => if i < cfg.wLen then witBits i else false) off])
      (fun args => 4 + 4 + 14 * 2 + (args.getD 0 0 * 100 + 80))
      (fun args => 2 + 6 * 2 + (20 + (args.getD 0 0 + 1) * 50)))
    (hMltFp : cfg.M < fp)
    (hfpK : fp + 15 ≤ s0.mem.length)
    (hwires1 : s0.mem.length ≤ wiresPtr)
    (hMut' : Mut' = fun a => Mut a ∨ (wiresPtr ≤ a ∧ a < wiresPtr + (2 + nIn + numGates)))
    (hgBits : gateBits = 2 * hIdx + 4)
    (htot : 2 * hIdx + numGates * (2 * hIdx + 4) ≤ D)
    (hpowH : 2 ^ hIdx < 2 ^ cfg.W)
    (hnInG : 2 + nIn + numGates < 2 ^ cfg.W)
    (hwitW : witOff + D < 2 ^ cfg.W)
    (hΔ : Δ2 + (numGates + 1) * evalB2GateStepMem hIdx + 40 ≤ memBud) :
    MiniStateOk lib
      (whileMini (evalB2GateCond.compile 0) (evalB2GateStep readBEWitOff))
      cfg dataBits witBits
      (fun s =>
        (∀ j, j < 2 + nIn → s.mem.getD (wiresPtr + j) 0 =
          if initWires.getD j false then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (evalB2Env D hIdx nIn witOff xPtr numGates outWire gateBits
            (2 * hIdx + numGates * gateBits) 1 0 wiresPtr 0 0 0) vs cs (Δ2 + 12) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s =>
        let pSlice : ℕ → Bool := fun i =>
          if witOff + i < cfg.wLen then witBits (witOff + i) else false
        let res :=
          (List.range numGates).foldl (evalB2GateStepPure hIdx nIn pSlice) (true, initWires)
        ∃ g offV w1V w2V,
          (res.1 = true → res.2.length = 2 + nIn + numGates ∧
            ∀ j, j < 2 + nIn + numGates →
              s.mem.getD (wiresPtr + j) 0 = if res.2.getD j false then 1 else 0) ∧
          FrameInv cfg Mut' dataBits witBits fp 15 s0
            (evalB2Env D hIdx nIn witOff xPtr numGates outWire gateBits
              (2 * hIdx + numGates * gateBits) (if res.1 then 1 else 0) g
              wiresPtr offV w1V w2V) vs cs (Δ2 + (numGates + 1) * evalB2GateStepMem hIdx + 28) s ∧
          s0.mem.length + memBud ≤ cfg.maxMem)
      ((numGates + 1) * evalB2GateStepTime hIdx) := by
  let wSlice : ℕ → Bool := fun i => if i < cfg.wLen then witBits i else false
  let pSlice : ℕ → Bool := fun i => wSlice (witOff + i)
  let accAt : ℕ → Bool × List Bool := fun g =>
    (List.range g).foldl (evalB2GateStepPure hIdx nIn pSlice) (true, initWires)
  let totBits := 2 * hIdx + numGates * gateBits
  let envAt : ℕ → ℕ → ℕ → ℕ → ℕ → Fin 15 → ℕ := fun okV g offV w1V w2V =>
    evalB2Env D hIdx nIn witOff xPtr numGates outWire gateBits totBits okV g wiresPtr offV w1V w2V
  let InInv : MiniState → Prop := fun s =>
    ∃ g offV w1V w2V, g ≤ numGates ∧
      ((accAt g).1 = true → (accAt g).2.length = 2 + nIn + g ∧
        ∀ j, j < 2 + nIn + g → s.mem.getD (wiresPtr + j) 0 =
          if (accAt g).2.getD j false then 1 else 0) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (envAt (if (accAt g).1 then 1 else 0) g offV w1V w2V) vs cs
        (Δ2 + (g + 1) * evalB2GateStepMem hIdx) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let InBodyPreAt : ℕ → ℕ → ℕ → ℕ → MiniState → Prop := fun g offV w1V w2V s =>
    g < numGates ∧ (accAt g).1 = true ∧
      (accAt g).2.length = 2 + nIn + g ∧
      (∀ j, j < 2 + nIn + g → s.mem.getD (wiresPtr + j) 0 =
        if (accAt g).2.getD j false then 1 else 0) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt 1 g offV w1V w2V) vs cs
        (Δ2 + (g + 1) * evalB2GateStepMem hIdx + 28) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let InBodyPre : MiniState → Prop := fun s => ∃ g offV w1V w2V, InBodyPreAt g offV w1V w2V s
  let InPost : MiniState → Prop := fun s =>
    ∃ g offV w1V w2V,
      ((accAt numGates).1 = true → (accAt numGates).2.length = 2 + nIn + numGates ∧
        ∀ j, j < 2 + nIn + numGates →
          s.mem.getD (wiresPtr + j) 0 = if (accAt numGates).2.getD j false then 1 else 0) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (envAt (if (accAt numGates).1 then 1 else 0) g offV w1V w2V) vs cs
        (Δ2 + (numGates + 1) * evalB2GateStepMem hIdx + 28) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let InVar : MiniState → ℕ := fun s =>
    if readEnv fp 15 s 9 = 1 then numGates - readEnv fp 15 s 10 else 0
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h2W : 2 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hInBody : MiniExecBlockOk lib (evalB2GateStep readBEWitOff) cfg dataBits witBits
      InBodyPre (fun sc s' => InInv s' ∧ InVar s' < InVar sc)
      (fun _ => evalB2GateStepTime hIdx - 16) := by
    intro cB heB offB msB bB remB hcB hrelB hlenB hpcB
      ⟨g, offV0, w1V0, w2V0, hg, ha1, hlenG, hwires, hfB0, hmB0⟩ hcB0
    have hvar0 : InVar msB = numGates - g := by
      dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfB0.1]; rfl
    have h2hW : 2 * hIdx < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hwitW
    have hgbLt : g * gateBits < D := by
      have h1 : (g + 1) * (2 * hIdx + 4) ≤ numGates * (2 * hIdx + 4) :=
        Nat.mul_le_mul_right _ hg
      rw [Nat.succ_mul] at h1
      rw [hgBits]; omega
    have h2hgW : 2 * hIdx + g * gateBits < 2 ^ cfg.W := by
      have h1 : (g + 1) * (2 * hIdx + 4) ≤ numGates * (2 * hIdx + 4) :=
        Nat.mul_le_mul_right _ hg
      rw [Nat.succ_mul] at h1
      rw [hgBits]; exact lt_of_le_of_lt (by omega : 2 * hIdx + g * (2 * hIdx + 4) ≤ witOff + D)
        hwitW
    have hoffValLt : witOff + 2 * hIdx + g * gateBits + 2 * hIdx + 4 ≤ witOff + D := by
      have h1 : (g + 1) * (2 * hIdx + 4) ≤ numGates * (2 * hIdx + 4) :=
        Nat.mul_le_mul_right _ hg
      rw [Nat.succ_mul] at h1
      rw [hgBits]; omega
    let offNext := witOff + 2 * hIdx + g * gateBits
    let offE : MiniExpr 15 :=
      .bin .add (.bin .add (.var 3) (.bin .mul (.const 2) (.var 1))) (.bin .mul (.var 10) (.var 7))
    let MidOff : MiniState → Prop := fun s =>
      (∀ j, j < 2 + nIn + g → s.mem.getD (wiresPtr + j) 0 =
        if (accAt g).2.getD j false then 1 else 0) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt 1 g offNext w1V0 w2V0) vs cs
        (Δ2 + (g + 1) * evalB2GateStepMem hIdx + 80) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hSetOff : MiniStateOk lib (seqMini (offE.compile 0) (setLocalProg 0 12))
        cfg dataBits witBits (InBodyPreAt g offV0 w1V0 w2V0) MidOff 26 :=
      miniStateOk_setVar (i := (12 : Fin 15)) (e := offE) (envOf := readEnv fp 15)
        (fun s ⟨hg', _, _, _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hsA : offE.safe cfg witBits s.mem (envAt 1 g offV0 w1V0 w2V0) :=
            ⟨isMiniBinOp_add, ⟨isMiniBinOp_add, trivial,
              ⟨isMiniBinOp_mul, h2W, trivial, h2hW⟩,
              show witOff + 2 * hIdx < 2 ^ cfg.W from lt_of_le_of_lt (by omega) hwitW⟩,
              ⟨isMiniBinOp_mul, trivial, trivial,
                lt_trans hgbLt (lt_of_le_of_lt (Nat.le_add_left _ _) hwitW)⟩,
              show witOff + 2 * hIdx + g * gateBits < 2 ^ cfg.W from
                lt_of_le_of_lt (by omega) hwitW⟩
          have hmc : offE.memCost = 42 := rfl
          have hle := evalB2_gate_mem_le g numGates hIdx s0.mem.length s.mem.length Δ2 memBud 28
            (42 + 14) hg' hf1.2.2 (by dsimp only [evalB2GateStepMem]; omega) (by omega)
          exact ⟨hf1, hsA, by rw [hmc, Nat.add_assoc]; exact le_trans hle hm⟩)
        (fun s s' ⟨_, _, _, hwires', hf1, hm⟩ hfi hfr => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : offE.eval cfg witBits s.mem (envAt 1 g offV0 w1V0 w2V0) = offNext := by
            change witOff + 2 * hIdx + g * gateBits = offNext; rfl
          rw [hev] at hfi
          have hupd : Function.update (envAt 1 g offV0 w1V0 w2V0) (12 : Fin 15) offNext =
              envAt 1 g offNext w1V0 w2V0 := by funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hwires'' : ∀ j, j < 2 + nIn + g →
              s'.mem.getD (wiresPtr + j) 0 = if (accAt g).2.getD j false then 1 else 0 := by
            intro j hj
            have hmemPrev := evalB2_mut_bound hMut' hf1.1.1 j (by omega)
            have hget := hfr.2 (wiresPtr + j) hmemPrev (by omega) (by omega)
            have hgd : s'.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
            rw [hgd]; exact hwires' j hj
          have hmc : offE.memCost = 42 := rfl
          have hs' : s'.mem.length ≤
              s0.mem.length + (Δ2 + (g + 1) * evalB2GateStepMem hIdx + 80) := by
            have h1 := hf1.2.2; have h2 := hfi.2.2; rw [hmc] at h2; omega
          exact ⟨hwires'', ⟨hfi.1, hfi.2.1, hs'⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    let w1Val := readBigEndian hIdx pSlice (2 * hIdx + g * gateBits)
    let w2Val := readBigEndian hIdx pSlice (2 * hIdx + g * gateBits + hIdx)
    let MidW1 : MiniState → Prop := fun s =>
      (∀ j, j < 2 + nIn + g → s.mem.getD (wiresPtr + j) 0 =
        if (accAt g).2.getD j false then 1 else 0) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt 1 g offNext w1Val w2V0) vs cs
        (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (hIdx * 100 + 224)) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hCallW1 : MiniStateOk lib
        (seqMini (compileArgs 0 [.var 1, .var 12])
          (seqMini [⟨.call, readBEWitOff⟩] (setLocalProg 0 13)))
        cfg dataBits witBits MidOff MidW1 (50 * hIdx + 120) :=
      miniStateOk_callSet (Mut := Mut') hReadBE
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, h⟩ => by rw [h]; rfl)
        (i := (13 : Fin 15)) (argEs := [.var 1, .var 12]) (envOf := readEnv fp 15)
        (maxExtra := 4 + 4 + 14 * 2 + (hIdx * 100 + 80))
        (maxTime := 2 + 6 * 2 + (20 + (hIdx + 1) * 50))
        (fun s ⟨_, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmcA : argsMemCost ([.var 1, .var 12] : List (MiniExpr 15)) = 16 := rfl
          have hevA : evalArgs cfg witBits s.mem (envAt 1 g offNext w1V0 w2V0)
              [.var 1, .var 12] = [hIdx, offNext] := rfl
          have hpre := evalB2_gate_mem_le g numGates hIdx s0.mem.length s.mem.length Δ2 memBud 80
            (16 + (4 + 4 + 14 * 2 + (hIdx * 100 + 80)) + 20) hg
            hf1.2.2 (by dsimp only [evalB2GateStepMem]; omega) (by omega)
          refine ⟨hf1, ⟨trivial, trivial, trivial⟩,
            ⟨hIdx, offNext, rfl, hpowH, lt_of_le_of_lt (by omega) hwitW⟩,
            by rw [hevA]; exact le_rfl, by rw [hevA]; exact le_rfl,
            by rw [hmcA, hevA]
               dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
               simpa only [Nat.add_assoc] using le_trans hpre hm⟩)
        (fun s s' rv ⟨hwires', hf1, hm⟩ hf' hfr hp' => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hf' hp'
          rcases hp' with ⟨l', o', harg, hres⟩
          obtain ⟨hl', ho'⟩ := list2_eq_inj harg
          subst hl'; subst ho'
          have hrv : rv = w1Val := by
            have hhd := congrArg List.head? hres; cases hhd
            dsimp only [w1Val, pSlice, wSlice, offNext]
            change readBigEndian hIdx (fun i => if i < cfg.wLen then witBits i else false)
              (witOff + 2 * hIdx + g * gateBits) = _
            have hs := readBigEndian_shift hIdx
              (fun j => if j < cfg.wLen then witBits j else false) witOff
              (2 * hIdx + g * gateBits)
            rw [← Nat.add_assoc] at hs
            exact hs.symm
          subst hrv
          have hupd : Function.update (envAt 1 g offNext w1V0 w2V0) (13 : Fin 15) w1Val =
              envAt 1 g offNext w1Val w2V0 := by funext j; fin_cases j <;> rfl
          rw [hupd] at hf'
          have hwires'' : ∀ j, j < 2 + nIn + g →
              s'.mem.getD (wiresPtr + j) 0 = if (accAt g).2.getD j false then 1 else 0 := by
            intro j hj
            have hmemPrev := evalB2_mut_bound hMut' hf1.1.1 j (by omega)
            have hget := hfr.2 (wiresPtr + j) hmemPrev (by omega) (by omega)
            have hgd : s'.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
            rw [hgd]; exact hwires' j hj
          have hmcA : argsMemCost ([.var 1, .var 12] : List (MiniExpr 15)) = 16 := rfl
          have hs' : s'.mem.length ≤ s0.mem.length +
              (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (hIdx * 100 + 224)) := by
            have h1 := hf'.2.2; rw [hmcA] at h1; omega
          exact ⟨hwires'', ⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have htc : argsTimeCost ([.var 1, .var 12] : List (MiniExpr 15)) = 8 := rfl
            rw [htc]; omega)
    let MidW2 : MiniState → Prop := fun s =>
      (∀ j, j < 2 + nIn + g → s.mem.getD (wiresPtr + j) 0 =
        if (accAt g).2.getD j false then 1 else 0) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt 1 g offNext w1Val w2Val) vs cs
        (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 378)) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hCallW2 : MiniStateOk lib
        (seqMini (compileArgs 0 [.var 1, .bin .add (.var 12) (.var 1)])
          (seqMini [⟨.call, readBEWitOff⟩] (setLocalProg 0 14)))
        cfg dataBits witBits MidW1 MidW2 (50 * hIdx + 130) :=
      miniStateOk_callSet (Mut := Mut') hReadBE
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, h⟩ => by rw [h]; rfl)
        (i := (14 : Fin 15)) (argEs := [.var 1, .bin .add (.var 12) (.var 1)])
        (envOf := readEnv fp 15)
        (maxExtra := 4 + 4 + 14 * 2 + (hIdx * 100 + 80))
        (maxTime := 2 + 6 * 2 + (20 + (hIdx + 1) * 50))
        (fun s ⟨_, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmcA : argsMemCost ([.var 1, .bin .add (.var 12) (.var 1)] : List (MiniExpr 15)) =
              26 := rfl
          have hevA : evalArgs cfg witBits s.mem (envAt 1 g offNext w1Val w2V0)
              [.var 1, .bin .add (.var 12) (.var 1)] = [hIdx, offNext + hIdx] := rfl
          have hpre : s.mem.length + (26 + (4 + 4 + 14 * 2 + (hIdx * 100 + 80)) + 20) ≤
              s0.mem.length + memBud := by
            have h1 := hf1.2.2
            have h2 : (g + 1) * evalB2GateStepMem hIdx + evalB2GateStepMem hIdx ≤
                (numGates + 1) * evalB2GateStepMem hIdx := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            dsimp only [evalB2GateStepMem] at *; omega
          refine ⟨hf1, ⟨trivial, ⟨isMiniBinOp_add, trivial, trivial,
              show offNext + hIdx < 2 ^ cfg.W from lt_of_le_of_lt (by omega) hwitW⟩, trivial⟩,
            ⟨hIdx, offNext + hIdx, rfl, hpowH, lt_of_le_of_lt (by omega) hwitW⟩,
            by rw [hevA]; exact le_rfl, by rw [hevA]; exact le_rfl,
            by rw [hmcA, hevA]
               dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
               simpa only [Nat.add_assoc] using le_trans hpre hm⟩)
        (fun s s' rv ⟨hwires', hf1, hm⟩ hf' hfr hp' => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hf' hp'
          rcases hp' with ⟨l', o', harg, hres⟩
          obtain ⟨hl', ho'⟩ := list2_eq_inj harg
          subst hl'; subst ho'
          have hrv : rv = w2Val := by
            have hhd := congrArg List.head? hres; cases hhd
            dsimp only [w2Val, pSlice, wSlice, offNext]
            change readBigEndian hIdx (fun i => if i < cfg.wLen then witBits i else false)
              (witOff + 2 * hIdx + g * gateBits + hIdx) = _
            have hs := readBigEndian_shift hIdx
              (fun j => if j < cfg.wLen then witBits j else false) witOff
              (2 * hIdx + g * gateBits + hIdx)
            rw [← Nat.add_assoc, ← Nat.add_assoc] at hs
            exact hs.symm
          subst hrv
          have hupd : Function.update (envAt 1 g offNext w1Val w2V0) (14 : Fin 15) w2Val =
              envAt 1 g offNext w1Val w2Val := by funext j; fin_cases j <;> rfl
          rw [hupd] at hf'
          have hwires'' : ∀ j, j < 2 + nIn + g →
              s'.mem.getD (wiresPtr + j) 0 = if (accAt g).2.getD j false then 1 else 0 := by
            intro j hj
            have hmemPrev := evalB2_mut_bound hMut' hf1.1.1 j (by omega)
            have hget := hfr.2 (wiresPtr + j) hmemPrev (by omega) (by omega)
            have hgd : s'.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
            rw [hgd]; exact hwires' j hj
          have hmcA : argsMemCost ([.var 1, .bin .add (.var 12) (.var 1)] : List (MiniExpr 15)) =
              26 := rfl
          have hs' : s'.mem.length ≤ s0.mem.length +
              (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 378)) := by
            have h1 := hf'.2.2; rw [hmcA] at h1; omega
          exact ⟨hwires'', ⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have htc : argsTimeCost
              ([.var 1, .bin .add (.var 12) (.var 1)] : List (MiniExpr 15)) = 13 := rfl
            rw [htc]; omega)
    let okNext : Bool := decide (w1Val < 2 + nIn + g ∧ w2Val < 2 + nIn + g)
    let okE : MiniExpr 15 :=
      .bin .band
        (.bin .lt (.var 13) (.bin .add (.const 2) (.bin .add (.var 2) (.var 10))))
        (.bin .lt (.var 14) (.bin .add (.const 2) (.bin .add (.var 2) (.var 10))))
    let MidOk : MiniState → Prop := fun s =>
      (∀ j, j < 2 + nIn + g → s.mem.getD (wiresPtr + j) 0 =
        if (accAt g).2.getD j false then 1 else 0) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (envAt (if okNext then 1 else 0) g offNext w1Val w2Val) vs cs
        (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 454)) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hSetOk : MiniStateOk lib (seqMini (okE.compile 0) (setLocalProg 0 9))
        cfg dataBits witBits MidW2 MidOk 38 :=
      miniStateOk_setVar (i := (9 : Fin 15)) (e := okE) (envOf := readEnv fp 15)
        (fun s ⟨_, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hnIg : nIn + g < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hnInG
          have h2nIg : 2 + (nIn + g) < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hnInG
          have hsA : okE.safe cfg witBits s.mem (envAt 1 g offNext w1Val w2Val) :=
            ⟨isMiniBinOp_band,
              ⟨isMiniBinOp_lt, trivial, ⟨isMiniBinOp_add, h2W,
                ⟨isMiniBinOp_add, trivial, trivial, hnIg⟩, h2nIg⟩, trivial⟩,
              ⟨isMiniBinOp_lt, trivial, ⟨isMiniBinOp_add, h2W,
                ⟨isMiniBinOp_add, trivial, trivial, hnIg⟩, h2nIg⟩, trivial⟩, trivial⟩
          have hmc : okE.memCost = 66 := rfl
          have hle := evalB2_gate_tail_le g numGates hIdx s0.mem.length s.mem.length Δ2 memBud
            378 (66 + 14) hg hf1.2.2 (by decide) (by omega)
          exact ⟨hf1, hsA, by rw [hmc, Nat.add_assoc]; exact le_trans hle hm⟩)
        (fun s s' ⟨hwires', hf1, hm⟩ hfi hfr => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : okE.eval cfg witBits s.mem (envAt 1 g offNext w1Val w2Val) =
              if okNext then 1 else 0 := by
            have hsub : okE.eval cfg witBits s.mem (envAt 1 g offNext w1Val w2Val) =
                miniBinEval .band
                  (if w1Val < 2 + (nIn + g) then 1 else 0)
                  (if w2Val < 2 + (nIn + g) then 1 else 0) := rfl
            rw [hsub]
            dsimp only [miniBinEval, okNext]
            rw [← Nat.add_assoc]
            by_cases h1 : w1Val < 2 + nIn + g <;> by_cases h2 : w2Val < 2 + nIn + g <;>
              simp [h1, h2]
          rw [hev] at hfi
          have hupd : Function.update (envAt 1 g offNext w1Val w2Val) (9 : Fin 15)
              (if okNext then 1 else 0) =
              envAt (if okNext then 1 else 0) g offNext w1Val w2Val := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hwires'' : ∀ j, j < 2 + nIn + g →
              s'.mem.getD (wiresPtr + j) 0 = if (accAt g).2.getD j false then 1 else 0 := by
            intro j hj
            have hmemPrev := evalB2_mut_bound hMut' hf1.1.1 j (by omega)
            have hget := hfr.2 (wiresPtr + j) hmemPrev (by omega) (by omega)
            have hgd : s'.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
            rw [hgd]; exact hwires' j hj
          have hmc : okE.memCost = 66 := rfl
          have hs' : s'.mem.length ≤ s0.mem.length +
              (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 454)) := by
            have h1 := hf1.2.2; have h2 := hfi.2.2; rw [hmc] at h2; omega
          exact ⟨hwires'', ⟨hfi.1, hfi.2.1, hs'⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    let MidAfterIf : MiniState → Prop := fun s =>
      ∃ w1' w2',
        ((accAt (g + 1)).1 = true → (accAt (g + 1)).2.length = 2 + nIn + (g + 1) ∧
          ∀ j, j < 2 + nIn + (g + 1) →
            s.mem.getD (wiresPtr + j) 0 = if (accAt (g + 1)).2.getD j false then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (envAt (if (accAt (g + 1)).1 then 1 else 0) g offNext w1' w2') vs cs
          (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 602)) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    have hThenSeq : MiniStateOk lib evalB2ThenGate cfg dataBits witBits
        (fun s => okNext = true ∧
          (∀ j, j < 2 + nIn + g → s.mem.getD (wiresPtr + j) 0 =
            if (accAt g).2.getD j false then 1 else 0) ∧
          FrameInv cfg Mut' dataBits witBits fp 15 s0 (envAt 1 g offNext w1Val w2Val) vs cs
            (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 462)) s ∧
          s0.mem.length + memBud ≤ cfg.maxMem)
        MidAfterIf 71 :=
      evalB2ThenGate_ok (D := D) (xPtr := xPtr) (outWire := outWire) initWires hInitLen hMltFp
        hfpK hwires1 hMut' hgBits hnInG hwitW hΔ hg hoffValLt h2W h2hW ha1 hlenG rfl rfl
    have hIf : MiniStateOk lib
        (seqMini ((MiniExpr.var 9 : MiniExpr 15).compile 0) (ifJzMini [] evalB2ThenGate))
        cfg dataBits witBits MidOk MidAfterIf 77 :=
      miniStateOk_ifExpr (readEnv fp 15) (.var 9) vs cs
        (fun s ⟨_, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmc : (MiniExpr.var 9 : MiniExpr 15).memCost = 8 := rfl
          have hle := evalB2_gate_tail_le g numGates hIdx s0.mem.length s.mem.length Δ2 memBud
            454 (8 + 12) hg hf1.2.2 (by decide) (by omega)
          exact ⟨hf1.1, trivial, by rw [hmc]; exact le_trans hle hm⟩)
        (miniStateOk_mono
          (fun s h => by
            rcases h with ⟨s1, ⟨_, hf1, hm⟩, hcz, hfs, hfr, hml⟩
            have henv1 : readEnv fp 15 s1 =
                envAt (if okNext then 1 else 0) g offNext w1Val w2Val :=
              miniFrameOk_readEnv_eq hf1.1
            have hokF : okNext = false := by
              rw [henv1] at hcz
              by_contra hc
              have hc' : okNext = true := by cases h : okNext <;> simp_all
              rw [if_pos hc'] at hcz; cases hcz
            have haccF : (accAt (g + 1)).1 = false := by
              dsimp only [accAt]; rw [List.range_succ, List.foldl_append, List.foldl_cons,
                List.foldl_nil, evalB2GateStepPure, ha1]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hnot : ¬ (w1Val < 2 + nIn + g ∧ w2Val < 2 + nIn + g) := by
                intro h; have : okNext = true := decide_eq_true h; rw [this] at hokF; cases hokF
              rw [← hgBits]; simp [w1Val, w2Val, hnot]
            rw [hokF] at henv1
            dsimp only [MidAfterIf]
            rw [haccF]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hmc : (MiniExpr.var 9 : MiniExpr 15).memCost = 8 := rfl
            have hs : s.mem.length ≤ s0.mem.length +
                (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 602)) := by
              have h1 := hf1.2.2; rw [hmc] at hml; omega
            refine ⟨w1Val, w2Val, (fun h => False.elim h),
              ⟨?_, memFrame_false_to_frameMut hf1.2.1 hfr, hs⟩, hm⟩
            simpa only [henv1, Bool.false_eq_true, ↓reduceIte] using hfs)
          (fun _ h => h) le_rfl (miniStateOk_nil (lib := lib)))
        (miniStateOk_mono
          (fun s h => by
            rcases h with ⟨s1, ⟨hwires', hf1, hm⟩, hcnz, hfs, hfr, hml⟩
            have henv1 : readEnv fp 15 s1 =
                envAt (if okNext then 1 else 0) g offNext w1Val w2Val :=
              miniFrameOk_readEnv_eq hf1.1
            have hokN : okNext = true := by
              rw [henv1] at hcnz
              cases h : okNext
              · change (if okNext then 1 else 0) ≠ 0 at hcnz
                rw [h] at hcnz; exact absurd rfl hcnz
              · rfl
            rw [hokN] at henv1
            simp only [↓reduceIte] at henv1
            have hwires1 : ∀ j, j < 2 + nIn + g →
                s.mem.getD (wiresPtr + j) 0 = if (accAt g).2.getD j false then 1 else 0 := by
              intro j hj
              have hmemPrev := evalB2_mut_bound hMut' hf1.1.1 j (by omega)
              have hget := hfr.2 (wiresPtr + j) hmemPrev (fun h => h) (by omega)
              have hgd : s.mem.getD (wiresPtr + j) 0 = s1.mem.getD (wiresPtr + j) 0 := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
              rw [hgd]; exact hwires' j hj
            have hmc : (MiniExpr.var 9 : MiniExpr 15).memCost = 8 := rfl
            have hs : s.mem.length ≤ s0.mem.length +
                (Δ2 + (g + 1) * evalB2GateStepMem hIdx + (200 * hIdx + 462)) := by
              have h1 := hf1.2.2; rw [hmc] at hml; omega
            refine ⟨hokN, hwires1, ⟨?_, memFrame_false_to_frameMut hf1.2.1 hfr, hs⟩, hm⟩
            simpa only [henv1] using hfs)
          (fun _ h => h) le_rfl hThenSeq)
        (fun s ⟨_, _, _, hf1, hm⟩ =>
          ⟨hf1.1.1.hLen, le_trans (evalB2_gate_tail_le g numGates hIdx s0.mem.length s.mem.length
            Δ2 memBud 602 4 hg hf1.2.2 (by decide) (by omega)) hm⟩)
        (fun s p ⟨w1', w2', hw, hf1, hm⟩ => ⟨w1', w2', hw, frameInv_with_pc p hf1, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have htc : (MiniExpr.var 9 : MiniExpr 15).timeCost = 4 := rfl
            rw [htc]; omega)
    have hIncG : MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).compile 0)
          (setLocalProg 0 10))
        cfg dataBits witBits MidAfterIf (fun s' => InInv s' ∧ InVar s' < numGates - g) 11 :=
      miniStateOk_setVar (i := (10 : Fin 15))
        (e := (.bin .add (.var 10) (.const 1) : MiniExpr 15)) (envOf := readEnv fp 15)
        (fun s ⟨w1', w2', _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hgW : g + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hnInG
          have hmc : (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).memCost = 12 := rfl
          have hle := evalB2_gate_tail_le g numGates hIdx s0.mem.length s.mem.length Δ2 memBud
            602 (12 + 14) hg hf1.2.2 (by decide) (by omega)
          exact ⟨hf1, ⟨isMiniBinOp_add, trivial, h1W, hgW⟩,
            by rw [hmc, Nat.add_assoc]; exact le_trans hle hm⟩)
        (fun s s' ⟨w1', w2', hw, hf1, hm⟩ hfi hfr => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).eval cfg witBits s.mem
              (envAt (if (accAt (g + 1)).1 then 1 else 0) g offNext w1' w2') = g + 1 := rfl
          rw [hev] at hfi
          have hupd : Function.update
              (envAt (if (accAt (g + 1)).1 then 1 else 0) g offNext w1' w2') (10 : Fin 15)
              (g + 1) = envAt (if (accAt (g + 1)).1 then 1 else 0) (g + 1) offNext w1' w2' := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hw' : (accAt (g + 1)).1 = true → (accAt (g + 1)).2.length = 2 + nIn + (g + 1) ∧
              ∀ j, j < 2 + nIn + (g + 1) → s'.mem.getD (wiresPtr + j) 0 =
                if (accAt (g + 1)).2.getD j false then 1 else 0 := by
            intro hacc
            obtain ⟨hl, hm0⟩ := hw hacc
            refine ⟨hl, fun j hj => ?_⟩
            have hmemPrev := evalB2_mut_bound hMut' hf1.1.1 j (by omega)
            have hget := hfr.2 (wiresPtr + j) hmemPrev (by omega) (by omega)
            have hgd : s'.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
            rw [hgd]; exact hm0 j hj
          have hmc : (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 15).memCost = 12 := rfl
          have hs' := evalB2_gate_succ g hIdx s0.mem.length s'.mem.length Δ2 602 (12 + 10)
            (by have h2 := hfi.2.2; rw [hmc] at h2; simpa only [Nat.add_assoc] using h2)
            (by decide)
          have hinv' : InInv s' := ⟨g + 1, offNext, w1', w2', hg, hw', ⟨hfi.1, hfi.2.1, hs'⟩, hm⟩
          have hvar' : InVar s' =
              if (if (accAt (g + 1)).1 then 1 else 0) = 1 then numGates - (g + 1) else 0 := by
            dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
          refine ⟨hinv', ?_⟩
          rw [hvar']; split_ifs <;> omega)
    have hS5 : MiniStateOk lib _ cfg dataBits witBits MidOk
        (fun s' => InInv s' ∧ InVar s' < numGates - g) (77 + 11) :=
      miniStateOk_seq hIf hIncG
    have hS4 : MiniStateOk lib _ cfg dataBits witBits MidW2
        (fun s' => InInv s' ∧ InVar s' < numGates - g) (38 + (77 + 11)) :=
      miniStateOk_seq hSetOk hS5
    have hS3 : MiniStateOk lib _ cfg dataBits witBits MidW1
        (fun s' => InInv s' ∧ InVar s' < numGates - g) (50 * hIdx + 130 + (38 + (77 + 11))) :=
      miniStateOk_seq hCallW2 hS4
    have hS2 : MiniStateOk lib _ cfg dataBits witBits MidOff
        (fun s' => InInv s' ∧ InVar s' < numGates - g)
        ((50 * hIdx + 120) + (50 * hIdx + 130 + (38 + (77 + 11)))) :=
      miniStateOk_seq hCallW1 hS3
    have hBodySeq : MiniStateOk lib _ cfg dataBits witBits
        (InBodyPreAt g offV0 w1V0 w2V0) (fun s' => InInv s' ∧ InVar s' < numGates - g)
        (26 + (50 * hIdx + 120) + (50 * hIdx + 130) + 38 + 77 + 11) :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
        (miniStateOk_seq hSetOff hS2)
    rw [evalB2GateStep_eq] at hBodySeq
    exact miniStateOk_mono (P := InBodyPreAt g offV0 w1V0 w2V0)
      (P' := InBodyPreAt g offV0 w1V0 w2V0)
      (Q := fun s' => InInv s' ∧ InVar s' < numGates - g)
      (Q' := fun s' => InInv s' ∧ InVar s' < InVar msB)
      (c := 26 + (50 * hIdx + 120) + (50 * hIdx + 130) + 38 + 77 + 11)
      (c' := evalB2GateStepTime hIdx - 16)
      (fun _ h => h) (fun _ ⟨hi, hv⟩ => ⟨hi, by rw [hvar0]; exact hv⟩)
      (evalB2_gate_step_time_le hIdx)
      hBodySeq heB hcB hrelB hlenB hpcB ⟨hg, ha1, hlenG, hwires, hfB0, hmB0⟩ hcB0
  have hInWhile : MiniExecBlockOk lib
      (whileMini (evalB2GateCond.compile 0) (evalB2GateStep readBEWitOff))
      cfg dataBits witBits InInv (fun _ s' => InPost s')
      (fun s => (InVar s + 1) * (evalB2GateCond.timeCost + (evalB2GateStepTime hIdx - 16) + 2)) :=
    miniStateOk_whileExpr InInv InBodyPre InPost InVar (readEnv fp 15) evalB2GateCond
      (evalB2GateStepTime hIdx - 16) vs cs
      (fun s hinv => by
        rcases hinv with ⟨g, offV, w1V, w2V, hg, _, hf1, hm⟩
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : evalB2GateCond.memCost = 28 := rfl
        have hle := evalB2_gate_end_le g numGates hIdx s0.mem.length s.mem.length Δ2 memBud
          (28 + 12) hg hf1.2.2 hΔ (by decide)
        exact ⟨hf1.1, ⟨isMiniBinOp_band, trivial, ⟨isMiniBinOp_lt, trivial, trivial, trivial⟩,
          trivial⟩, by rw [hmc]; exact le_trans hle hm⟩)
      hInBody
      (fun s s1 ⟨g, offV, w1V, w2V, hg, hw, hf1, hm⟩ hfr hml hf1' hcz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz
        have hev : evalB2GateCond.eval cfg witBits s.mem
            (envAt (if (accAt g).1 then 1 else 0) g offV w1V w2V) =
            if (accAt g).1 = true ∧ g < numGates then 1 else 0 := by
          dsimp only [evalB2GateCond, MiniExpr.eval, miniBinEval, envAt, evalB2Env]
          cases (accAt g).1 <;> by_cases hgn : g < numGates <;> simp [hgn]
        rw [hev] at hcz
        have hnotC : ¬ ((accAt g).1 = true ∧ g < numGates) := by
          by_contra hc; rw [if_pos hc] at hcz; cases hcz
        have hAccEq : (accAt g).1 = (accAt numGates).1 := by
          cases ha : (accAt g).1
          · exact (evalB2_fold_false_stable hIdx nIn pSlice initWires g numGates hg ha).symm
          · have hgn : g = numGates := by
              by_contra hne
              exact hnotC ⟨ha, lt_of_le_of_ne hg hne⟩
            rw [hgn] at ha; exact ha.symm
        have hw1 : (accAt numGates).1 = true → (accAt numGates).2.length = 2 + nIn + numGates ∧
            ∀ j, j < 2 + nIn + numGates → s1.mem.getD (wiresPtr + j) 0 =
              if (accAt numGates).2.getD j false then 1 else 0 := by
          intro haccN
          have hgn : g = numGates := by
            by_contra hne
            have hlt : g < numGates := lt_of_le_of_ne hg hne
            have haF : (accAt g).1 = false := by
              by_contra haT
              have haT' : (accAt g).1 = true := by cases h : (accAt g).1 <;> simp_all
              exact hnotC ⟨haT', hlt⟩
            rw [haF] at hAccEq; rw [← hAccEq] at haccN; cases haccN
          subst hgn
          obtain ⟨hl, hm0⟩ := hw haccN
          refine ⟨hl, fun j hj => ?_⟩
          have hmemPrev := evalB2_mut_bound hMut' hf1.1.1 j (by omega)
          have hget := hfr.2 (wiresPtr + j) hmemPrev (fun h => h) (by omega)
          have hgd : s1.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
          rw [hgd]; exact hm0 j hj
        rw [miniFrameOk_readEnv_eq hf1.1, hAccEq] at hf1'
        have hmc : evalB2GateCond.memCost = 28 := rfl
        have hs1 : s1.mem.length ≤ s0.mem.length +
            (Δ2 + (numGates + 1) * evalB2GateStepMem hIdx + 28) := by
          have h1 : (g + 1) * evalB2GateStepMem hIdx ≤ (numGates + 1) * evalB2GateStepMem hIdx :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 := hf1.2.2; rw [hmc] at hml; omega
        exact ⟨g, offV, w1V, w2V, hw1,
          ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hs1⟩, hm⟩)
      (fun s s1 ⟨g, offV, w1V, w2V, hg, hw, hf1, hm⟩ hfr hml hf1' hcnz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
        have hev : evalB2GateCond.eval cfg witBits s.mem
            (envAt (if (accAt g).1 then 1 else 0) g offV w1V w2V) =
            if (accAt g).1 = true ∧ g < numGates then 1 else 0 := by
          dsimp only [evalB2GateCond, MiniExpr.eval, miniBinEval, envAt, evalB2Env]
          cases (accAt g).1 <;> by_cases hgn : g < numGates <;> simp [hgn]
        rw [hev] at hcnz
        have hcond : (accAt g).1 = true ∧ g < numGates := by
          by_contra hc; rw [if_neg hc] at hcnz; contradiction
        obtain ⟨ha1, hlt⟩ := hcond
        obtain ⟨hlenG, hwires⟩ := hw ha1
        have hwires1 : ∀ j, j < 2 + nIn + g → s1.mem.getD (wiresPtr + j) 0 =
            if (accAt g).2.getD j false then 1 else 0 := by
          intro j hj
          have hmemPrev := evalB2_mut_bound hMut' hf1.1.1 j (by omega)
          have hget := hfr.2 (wiresPtr + j) hmemPrev (fun h => h) (by omega)
          have hgd : s1.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
          rw [hgd]; exact hwires j hj
        rw [ha1] at hf1
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        have hmc : evalB2GateCond.memCost = 28 := rfl
        have hs1 : s1.mem.length ≤ s0.mem.length +
            (Δ2 + (g + 1) * evalB2GateStepMem hIdx + 28) := by
          have h1 := hf1.2.2; rw [hmc] at hml; omega
        have hvar1 : InVar s1 = numGates - g := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1']; rfl
        have hvars : InVar s = numGates - g := by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        exact ⟨⟨g, offV, w1V, w2V, hlt, ha1, hlenG, hwires1,
          ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hs1⟩, hm⟩,
          by rw [hvar1, hvars]⟩)
      (fun _ s' _ hinv => by
        rcases hinv with ⟨g, _, _, _, hg, _, hf1, hm⟩
        exact ⟨hf1.1.1.hLen, le_trans (evalB2_gate_end_le g numGates hIdx s0.mem.length
          s'.mem.length Δ2 memBud 4 hg hf1.2.2 hΔ (by decide)) hm⟩)
      (fun s p ⟨g, offV, w1V, w2V, hlt, ha1, hl, hw, hf1, hm⟩ =>
        ⟨g, offV, w1V, w2V, hlt, ha1, hl, hw, frameInv_with_pc p hf1, hm⟩)
      (fun _ _ => rfl)
      (fun s p ⟨g, offV, w1V, w2V, hg, hw, hf1, hm⟩ =>
        ⟨g, offV, w1V, w2V, hg, hw, frameInv_with_pc p hf1, hm⟩)
      (fun s p ⟨g, offV, w1V, w2V, hw, hf1, hm⟩ =>
        ⟨g, offV, w1V, w2V, hw, frameInv_with_pc p hf1, hm⟩)
      (fun s ⟨g, offV, w1V, w2V, hlt, ha1, _, _, hf1, _⟩ => by
        dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; exact Nat.sub_pos_of_lt hlt)
  intro cL heL offL msL bL remL hcL hrelL hlenL hpcL hpL hcontL
  refine miniExecBlockOk_mono (Pre := InInv)
    (Pre' := fun s =>
      (∀ j, j < 2 + nIn → s.mem.getD (wiresPtr + j) 0 =
        if initWires.getD j false then 1 else 0) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (evalB2Env D hIdx nIn witOff xPtr numGates outWire gateBits
          (2 * hIdx + numGates * gateBits) 1 0 wiresPtr 0 0 0) vs cs (Δ2 + 12) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem)
    (Cost' := fun _ => (numGates + 1) * evalB2GateStepTime hIdx)
    ?_ (fun _ _ _ h => h) ?_ hInWhile heL hcL hrelL hlenL hpcL hpL hcontL
  · intro s ⟨hwires, hf1, hm⟩
    have ha0 : (accAt 0).1 = true := rfl
    refine ⟨0, 0, 0, 0, Nat.zero_le _, fun _ => ⟨hInitLen, hwires⟩, ?_, hm⟩
    have hfz : (if (accAt 0).1 then 1 else 0) = 1 := by rw [ha0]; rfl
    rw [hfz]
    exact ⟨hf1.1, hf1.2.1, by have := hf1.2.2; dsimp only [evalB2GateStepMem]; omega⟩
  · intro s ⟨_, hf1, _⟩
    have hvarLe : InVar s ≤ numGates := by
      dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; split_ifs <;> omega
    have htc : evalB2GateCond.timeCost = 14 := rfl
    rw [htc]
    have h1 : 14 + (evalB2GateStepTime hIdx - 16) + 2 = evalB2GateStepTime hIdx := by
      dsimp only [evalB2GateStepTime]; omega
    rw [h1]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem evalB2_pre_mem_le (hIdx nIn D s0Len sLen a extra : ℕ)
    (hs : sLen ≤ s0Len + (200 * hIdx + a))
    (ha : a + extra ≤ 520) :
    sLen + extra ≤ s0Len + evalB2FlatWitMem D hIdx nIn := by
  dsimp only [evalB2FlatWitMem, evalB2PreMem]; omega

private theorem evalB2_alloc_mem_le (hIdx nIn D allocLen s0Len sLen : ℕ)
    (ha : allocLen ≤ 2 + nIn + D) (hs : sLen ≤ s0Len + (200 * hIdx + 436)) :
    sLen + 32 + allocLen + 16 ≤ s0Len + evalB2FlatWitMem D hIdx nIn := by
  dsimp only [evalB2FlatWitMem, evalB2PreMem]; omega

private theorem evalB2_then_mem_le (hIdx nIn numGates D s0Len sLen off : ℕ)
    (hg : numGates ≤ D) (hs : sLen ≤ s0Len + (evalB2PreMem hIdx nIn D +
      (D + 1) * evalB2PadStepMem + (nIn + 1) * evalB2InitStepMem +
      (numGates + 1) * evalB2GateStepMem hIdx + off)) (hoff : off ≤ 180) :
    sLen + 12 ≤ s0Len + evalB2FlatWitMem D hIdx nIn := by
  have h1 : (numGates + 1) * evalB2GateStepMem hIdx ≤ (D + 1) * evalB2GateStepMem hIdx :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp only [evalB2FlatWitMem]; omega

private theorem evalB2_total_time_le (D hIdx nIn numGates : ℕ) (hg : numGates ≤ D) :
    (50 * hIdx + 120) + (50 * hIdx + 130) + 13 + 21 + 33 + 22 + 6 + (D + 1) * 55 + 4 + 7 + 9 + 6 +
      (nIn + 1) * 48 + 6 + (numGates + 1) * evalB2GateStepTime hIdx + 20 + 4 + 6 ≤
      evalB2FlatWitTime D hIdx nIn := by
  have h1 : (numGates + 1) * evalB2GateStepTime hIdx ≤ (D + 1) * evalB2GateStepTime hIdx :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp only [evalB2FlatWitTime]; omega

private theorem evalB2_total_time_no_then_le (D hIdx nIn : ℕ) :
    (50 * hIdx + 120) + (50 * hIdx + 130) + 13 + 21 + 33 + 22 + 6 + (D + 1) * 55 + 4 + 6 ≤
      evalB2FlatWitTime D hIdx nIn := by
  dsimp only [evalB2FlatWitTime]; omega

private theorem evalB2FlatWitBody_eq (readBEWitOff : ℕ) :
    seqMini (evalB2PreludeProg readBEWitOff) (evalB2PostAllocProg readBEWitOff) =
      evalB2FlatWitBody readBEWitOff :=
  rfl

private theorem evalB2PostAllocProg_eq (readBEWitOff : ℕ) :
    seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 10))
      (seqMini (whileMini (evalB2PadCond.compile 0) evalB2PadStep)
        (seqMini (seqMini ((MiniExpr.var 9 : MiniExpr 15).compile 0)
            (ifJzMini [] (evalB2ThenProg readBEWitOff)))
          (seqMini ((MiniExpr.var 9 : MiniExpr 15).compile 0) freeFrameProg))) =
      evalB2PostAllocProg readBEWitOff :=
  rfl

private theorem evalB2_flat_total_time_le (D hIdx nIn : ℕ) :
    (50 * hIdx + 120) + ((50 * hIdx + 130) + (13 + (21 + (33 + 22)))) +
      (6 + (D + 1) * 55 + 6 + (7 + 9 + 6 + (nIn + 1) * 48 + 6 +
        (D + 1) * evalB2GateStepTime hIdx + 20) + 6) ≤
      evalB2FlatWitTime D hIdx nIn := by
  dsimp only [evalB2FlatWitTime, evalB2GateStepTime]; omega

private theorem evalB2Flat_eq_foldl (D hIdx nIn : ℕ) (pSlice : ℕ → Bool) (xBits : Fin nIn → Bool) :
    let numGates := readBigEndian hIdx pSlice 0
    let outWire := readBigEndian hIdx pSlice hIdx
    let gateBits := 2 * hIdx + 4
    let totBits := 2 * hIdx + numGates * gateBits
    let initWires := [false, true] ++ (List.finRange nIn).map xBits
    let resFold := (List.range numGates).foldl (evalB2GateStepPure hIdx nIn pSlice)
      (true, initWires)
    evalB2Flat D hIdx nIn pSlice xBits =
      if totBits ≤ D ∧ outWire < 2 + nIn + numGates then
        if (List.range (D - totBits)).all (fun d => !pSlice (totBits + d)) then
          if resFold.1 then resFold.2.getD outWire false else false
        else false
      else false := by
  intro numGates outWire gateBits totBits initWires resFold
  dsimp only [evalB2Flat]
  change (if totBits ≤ D ∧ outWire < 2 + nIn + numGates then
    if (List.range (D - totBits)).all (fun d => !pSlice (totBits + d)) then
      let res := (List.finRange numGates).foldl (fun acc g =>
        evalB2GateStepPure hIdx nIn pSlice acc g.1) (true, initWires)
      if res.1 then res.2.getD outWire false else false
    else false else false) = _
  rw [finRange_foldl_eq_range]

private theorem evalB2ThenProg_ok {lib : List MiniInstr} {readBEWitOff : ℕ}
    {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ}
    {D hIdx nIn witOff xPtr numGates outWire gateBits wiresPtr allocLen : ℕ}
    (hReadBE : MiniSubSpec readBEWitSliceCode lib readBEWitOff cfg dataBits witBits
      (fun _ args => ∃ len off, args = [len, off] ∧ 2 ^ len < 2 ^ cfg.W ∧ off + len < 2 ^ cfg.W)
      (fun _ args _ res => ∃ len off, args = [len, off] ∧
        res = [readBigEndian len (fun i => if i < cfg.wLen then witBits i else false) off])
      (fun args => 4 + 4 + 14 * 2 + (args.getD 0 0 * 100 + 80))
      (fun args => 2 + 6 * 2 + (20 + (args.getD 0 0 + 1) * 50)))
    (hMltFp : cfg.M < fp)
    (hfpOrig : orig.mem.length + 2 = fp)
    (hfpK : fp + 15 ≤ s0.mem.length)
    (hw1 : s0.mem.length ≤ wiresPtr)
    (hfrOrig : MemFrame cfg.M (fun _ => False) orig s0)
    (hxOrig : ∀ j, j < nIn →
      xPtr + j < orig.mem.length ∧ xPtr + j ≠ cfg.M ∧ orig.mem.getD (xPtr + j) 0 < 2)
    (hgBits : gateBits = 2 * hIdx + 4)
    (hnumG : numGates = readBigEndian hIdx
      (fun i => if witOff + i < cfg.wLen then witBits (witOff + i) else false) 0)
    (houtW : outWire = readBigEndian hIdx
      (fun i => if witOff + i < cfg.wLen then witBits (witOff + i) else false) hIdx)
    (hpowH : 2 ^ hIdx < 2 ^ cfg.W)
    (hnInDW : 2 + nIn + D < 2 ^ cfg.W)
    (hwitDW : witOff + D < 2 ^ cfg.W)
    (hxW : xPtr + nIn < 2 ^ cfg.W)
    (hallocEq : 2 * hIdx + numGates * gateBits ≤ D → outWire < 2 + nIn + numGates →
      allocLen = 2 + nIn + numGates) :
    let Mut' : ℕ → Prop := fun a => Mut a ∨ (wiresPtr ≤ a ∧ a < wiresPtr + allocLen)
    let totBits : ℕ := 2 * hIdx + numGates * gateBits
    let wSlice : ℕ → Bool := fun i => if i < cfg.wLen then witBits i else false
    let pSlice : ℕ → Bool := fun i => wSlice (witOff + i)
    let padPref : ℕ → Bool := fun k => (List.range k).all fun d => !wSlice (witOff + totBits + d)
    let xBits : Fin nIn → Bool := fun k => decide (orig.mem.getD (xPtr + k.1) 0 = 1)
    let targetVal : ℕ := if evalB2Flat D hIdx nIn pSlice xBits then 1 else 0
    let memBud := evalB2FlatWitMem D hIdx nIn
    let envAt := evalB2Env D hIdx nIn witOff xPtr
    MiniStateOk lib (evalB2ThenProg readBEWitOff) cfg dataBits witBits
      (fun s => decide (totBits ≤ D ∧ outWire < 2 + nIn + numGates) = true ∧
        padPref (D - totBits) = true ∧
        ∃ idx, FrameInv cfg Mut' dataBits witBits fp 15 s0
          (envAt numGates outWire gateBits totBits 1 idx wiresPtr 0 0 0) vs cs
          (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + 50) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s => ∃ idx offV w1V w2V,
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (envAt numGates outWire gateBits totBits targetVal idx wiresPtr offV w1V w2V) vs cs
          (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + (nIn + 1) * evalB2InitStepMem +
            (D + 1) * evalB2GateStepMem hIdx + 280) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (7 + 9 + 6 + (nIn + 1) * 48 + 6 + (D + 1) * evalB2GateStepTime hIdx + 20) := by
  intro Mut' totBits wSlice pSlice padPref xBits targetVal memBud envAt
    cT heT offT msT bT remT hcT hrelT hlenT hpcT ⟨hokT, hpadT, idx0, hfT, hmT⟩ hcontT
  have htotD : totBits ≤ D := (of_decide_eq_true hokT).1
  have houtBound : outWire < 2 + nIn + numGates := (of_decide_eq_true hokT).2
  have htotDG : 2 * hIdx + numGates * gateBits ≤ D := htotD
  have hnumLeD : numGates ≤ D :=
    evalB2_totBits_le_gates hIdx numGates D (by rw [← hgBits]; exact htotDG)
  have hallocEq' : allocLen = 2 + nIn + numGates := hallocEq htotD houtBound
  have hMutEq :
      Mut' = fun a => Mut a ∨ (wiresPtr ≤ a ∧ a < wiresPtr + (2 + nIn + numGates)) := by
    funext a; dsimp only [Mut']; rw [hallocEq']
  let initWires : List Bool := [false, true] ++ (List.finRange nIn).map xBits
  let w0Env : Fin 15 → ℕ := envAt numGates outWire gateBits totBits 1 idx0 wiresPtr 0 0 0
  let MidW0 : MiniState → Prop := fun s =>
    s.mem.getD wiresPtr 0 = 0 ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0 w0Env vs cs
      (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + 60) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  have hStore0 : MiniStateOk lib
      (seqMini ((MiniExpr.var 11 : MiniExpr 15).compile 0)
        (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut' dataBits witBits fp 15 s0 w0Env vs cs
        (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + 50) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      MidW0 7 :=
    miniStateOk_store (addrE := (.var 11 : MiniExpr 15))
      (valE := (.const 0 : MiniExpr 15)) (envOf := readEnv fp 15)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hMutW : Mut' wiresPtr := by rw [hMutEq]; exact Or.inr ⟨le_rfl, by omega⟩
        have hmemW := (hf1.1.1.hMutBound wiresPtr (Or.inl hMutW)).2
        have hle : s.mem.length + 8 + 2 + 12 ≤ s0.mem.length + memBud := by
          have := hf1.2.2
          have h1 : (numGates + 1) * evalB2GateStepMem hIdx ≤
              (D + 1) * evalB2GateStepMem hIdx := Nat.mul_le_mul_right _ (by omega)
          dsimp only [memBud, evalB2FlatWitMem] at *; omega
        have hleMax : s.mem.length ≤ cfg.maxMem := le_trans (by omega) hm
        have hw0W : wiresPtr < 2 ^ cfg.W :=
          lt_trans hmemW (lt_of_le_of_lt hleMax cfg.hMaxW)
        have hevA : (MiniExpr.var 11 : MiniExpr 15).eval cfg witBits s.mem w0Env = wiresPtr := rfl
        refine ⟨hf1, trivial, Nat.two_pow_pos _, le_trans hle hm, ?_⟩
        rw [hevA]
        exact ⟨hMutW, by omega, by omega, hmemW⟩)
      (fun s s' ⟨hf1, hm⟩ hf' _ _ hset => by
        have henv : readEnv fp 15 s = w0Env := miniFrameOk_readEnv_eq hf1.1
        rw [henv] at hf' hset
        have hmcA : (MiniExpr.var 11 : MiniExpr 15).memCost = 8 := rfl
        have hmcV : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
        have hs' : s'.mem.length ≤ s0.mem.length +
            (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + 60) := by
          have h1 := hf'.2.2; have h2 := hf1.2.2; rw [hmcA, hmcV] at h1; omega
        exact ⟨getElem?_some_getD hset, ⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
    |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  let MidW1 : MiniState → Prop := fun s =>
    (∀ j, j < 2 → s.mem.getD (wiresPtr + j) 0 = if initWires.getD j false then 1 else 0) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0 w0Env vs cs
      (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + 74) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  have hStore1 : MiniStateOk lib
      (seqMini ((MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 15).compile 0)
        (seqMini ((MiniExpr.const 1 : MiniExpr 15).compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits MidW0 MidW1 9 :=
    miniStateOk_store (addrE := (.bin .add (.var 11) (.const 1) : MiniExpr 15))
      (valE := (.const 1 : MiniExpr 15)) (envOf := readEnv fp 15)
      (fun s ⟨_, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hMutW : Mut' (wiresPtr + 1) := by
          rw [hMutEq]; exact Or.inr ⟨Nat.le_add_right _ _, by omega⟩
        have hmemW := (hf1.1.1.hMutBound (wiresPtr + 1) (Or.inl hMutW)).2
        have hle : s.mem.length + 12 + 2 + 12 ≤ s0.mem.length + memBud := by
          have := hf1.2.2
          have h1 : (numGates + 1) * evalB2GateStepMem hIdx ≤
              (D + 1) * evalB2GateStepMem hIdx := Nat.mul_le_mul_right _ (by omega)
          dsimp only [memBud, evalB2FlatWitMem] at *; omega
        have hleMax : s.mem.length ≤ cfg.maxMem := le_trans (by omega) hm
        have hw1W : wiresPtr + 1 < 2 ^ cfg.W :=
          lt_trans hmemW (lt_of_le_of_lt hleMax cfg.hMaxW)
        have h1W : 1 < 2 ^ cfg.W :=
          lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
        have hevA : (MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 15).eval
            cfg witBits s.mem w0Env = wiresPtr + 1 := rfl
        refine ⟨hf1, ⟨isMiniBinOp_add, trivial, h1W, hw1W⟩, h1W, le_trans hle hm, ?_⟩
        rw [hevA]
        exact ⟨hMutW, by omega, by omega, hmemW⟩)
      (fun s s' ⟨hw0, hf1, hm⟩ hf' _ hpres hset => by
        have henv : readEnv fp 15 s = w0Env := miniFrameOk_readEnv_eq hf1.1
        rw [henv] at hf' hpres hset
        have hevA : (MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 15).eval
            cfg witBits s.mem w0Env = wiresPtr + 1 := rfl
        rw [hevA] at hpres hset
        have hw01 : ∀ j, j < 2 →
            s'.mem.getD (wiresPtr + j) 0 = if initWires.getD j false then 1 else 0 := by
          intro j hj
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · have hMut0 : Mut' wiresPtr := by rw [hMutEq]; exact Or.inr ⟨le_rfl, by omega⟩
            have hmem0 := (hf1.1.1.hMutBound wiresPtr (Or.inl hMut0)).2
            have hget := hpres wiresPtr hmem0 (by omega) (by omega)
            have hgd : s'.mem.getD wiresPtr 0 = s.mem.getD wiresPtr 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
            rw [Nat.add_zero, hgd, hw0]; rfl
          · change s'.mem[wiresPtr + 1]? = some 1 at hset
            rw [getElem?_some_getD hset]; rfl
        have hmcA : (MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 15).memCost = 12 := rfl
        have hmcV : (MiniExpr.const 1 : MiniExpr 15).memCost = 2 := rfl
        have hs' : s'.mem.length ≤ s0.mem.length +
            (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + 74) := by
          have h1 := hf'.2.2; have h2 := hf1.2.2; rw [hmcA, hmcV] at h1; omega
        exact ⟨hw01, ⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
    |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  let MidInit0 : MiniState → Prop := fun s =>
    (∀ j, j < 2 → s.mem.getD (wiresPtr + j) 0 = if initWires.getD j false then 1 else 0) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0
      (envAt numGates outWire gateBits totBits 1 0 wiresPtr 0 0 0) vs cs
      (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + 86) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  have hSetI0 : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 10))
      cfg dataBits witBits MidW1 MidInit0 6 :=
    miniStateOk_setVar (i := (10 : Fin 15)) (e := (.const 0 : MiniExpr 15))
      (envOf := readEnv fp 15)
      (fun s ⟨_, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
        have hle : s.mem.length + 2 + 14 ≤ s0.mem.length + memBud := by
          have := hf1.2.2; dsimp only [memBud, evalB2FlatWitMem] at *; omega
        exact ⟨hf1, Nat.two_pow_pos _, by rw [hmc]; exact le_trans hle hm⟩)
      (fun s s' ⟨hw01, hf1, hm⟩ hfi hfr => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : (MiniExpr.const 0 : MiniExpr 15).eval cfg witBits s.mem w0Env = 0 := rfl
        rw [hev] at hfi
        have hupd : Function.update w0Env (10 : Fin 15) 0 =
            envAt numGates outWire gateBits totBits 1 0 wiresPtr 0 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hw01' : ∀ j, j < 2 →
            s'.mem.getD (wiresPtr + j) 0 = if initWires.getD j false then 1 else 0 := by
          intro j hj
          have hMutPrev : Mut' (wiresPtr + j) := by
            rw [hMutEq]
            exact Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) wiresPtr⟩
          have hmemPrev := (hf1.1.1.hMutBound (wiresPtr + j) (Or.inl hMutPrev)).2
          have hget := hfr.2 (wiresPtr + j) hmemPrev (by omega) (by omega)
          have hgd : s'.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
          rw [hgd]; exact hw01 j hj
        have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
        have hs' : s'.mem.length ≤ s0.mem.length +
            (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + 86) := by
          have h1 := hfi.2.2; rw [hmc] at h1; omega
        exact ⟨hw01', ⟨hfi.1, hfi.2.1, hs'⟩, hm⟩)
  let Δ1 := evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + 74
  let MidAfterInit : MiniState → Prop := fun s =>
    (∀ j, j < 2 + nIn → s.mem.getD (wiresPtr + j) 0 =
      if initWires.getD j false then 1 else 0) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0
      (envAt numGates outWire gateBits totBits 1 nIn wiresPtr 0 0 0) vs cs
      (Δ1 + (nIn + 1) * evalB2InitStepMem + 18) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  have hInitLoop : MiniStateOk lib (whileMini (evalB2InitCond.compile 0) evalB2InitStep)
      cfg dataBits witBits MidInit0 MidAfterInit ((nIn + 1) * 48) :=
    evalB2InitLoop_ok hMltFp hfpOrig hfpK hw1 hfrOrig hMutEq hxOrig
      (lt_of_le_of_lt (by omega) hnInDW) hxW
      (by dsimp only [Δ1, memBud, evalB2FlatWitMem]; omega)
  let Δ2 := Δ1 + (nIn + 1) * evalB2InitStepMem + 18
  let MidGate0 : MiniState → Prop := fun s =>
    (∀ j, j < 2 + nIn → s.mem.getD (wiresPtr + j) 0 =
      if initWires.getD j false then 1 else 0) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0
      (envAt numGates outWire gateBits totBits 1 0 wiresPtr 0 0 0) vs cs
      (Δ2 + 12) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  have hSetG0 : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 10))
      cfg dataBits witBits MidAfterInit MidGate0 6 :=
    miniStateOk_setVar (i := (10 : Fin 15)) (e := (.const 0 : MiniExpr 15))
      (envOf := readEnv fp 15)
      (fun s ⟨_, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
        have hle : s.mem.length + 2 + 14 ≤ s0.mem.length + memBud := by
          have := hf1.2.2; dsimp only [Δ1, memBud, evalB2FlatWitMem] at *; omega
        exact ⟨hf1, Nat.two_pow_pos _, by rw [hmc]; exact le_trans hle hm⟩)
      (fun s s' ⟨hw, hf1, hm⟩ hfi hfr => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : (MiniExpr.const 0 : MiniExpr 15).eval cfg witBits s.mem
            (envAt numGates outWire gateBits totBits 1 nIn wiresPtr 0 0 0) = 0 := rfl
        rw [hev] at hfi
        have hupd : Function.update
            (envAt numGates outWire gateBits totBits 1 nIn wiresPtr 0 0 0) (10 : Fin 15) 0 =
            envAt numGates outWire gateBits totBits 1 0 wiresPtr 0 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hw' : ∀ j, j < 2 + nIn → s'.mem.getD (wiresPtr + j) 0 =
            if initWires.getD j false then 1 else 0 := by
          intro j hj
          have hMutPrev : Mut' (wiresPtr + j) := by
            rw [hMutEq]
            exact Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) wiresPtr⟩
          have hmemPrev := (hf1.1.1.hMutBound (wiresPtr + j) (Or.inl hMutPrev)).2
          have hget := hfr.2 (wiresPtr + j) hmemPrev (by omega) (by omega)
          have hgd : s'.mem.getD (wiresPtr + j) 0 = s.mem.getD (wiresPtr + j) 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
          rw [hgd]; exact hw j hj
        have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
        have hs' : s'.mem.length ≤ s0.mem.length + (Δ2 + 12) := by
          have h1 := hfi.2.2; rw [hmc] at h1; omega
        exact ⟨hw', ⟨hfi.1, hfi.2.1, hs'⟩, hm⟩)
  let resFold :=
    (List.range numGates).foldl (evalB2GateStepPure hIdx nIn pSlice) (true, initWires)
  let MidAfterGates : MiniState → Prop := fun s =>
    ∃ g offV w1V w2V,
      (resFold.1 = true → resFold.2.length = 2 + nIn + numGates ∧
        ∀ j, j < 2 + nIn + numGates → s.mem.getD (wiresPtr + j) 0 =
          if resFold.2.getD j false then 1 else 0) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (envAt numGates outWire gateBits totBits (if resFold.1 then 1 else 0) g
          wiresPtr offV w1V w2V) vs cs (Δ2 + (numGates + 1) * evalB2GateStepMem hIdx + 28) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  have hGateLoop : MiniStateOk lib
      (whileMini (evalB2GateCond.compile 0) (evalB2GateStep readBEWitOff))
      cfg dataBits witBits MidGate0 MidAfterGates ((numGates + 1) * evalB2GateStepTime hIdx) :=
    evalB2GateLoop_ok (vs := vs) (cs := cs) (xPtr := xPtr) (outWire := outWire)
      (Δ2 := Δ2) (memBud := memBud) initWires (by simp [initWires]; omega)
      hReadBE hMltFp hfpK hw1 hMutEq hgBits (by rw [← hgBits]; exact htotDG)
      hpowH (lt_of_le_of_lt (by omega) hnInDW) hwitDW
      (by have h1 :
            (numGates + 1) * evalB2GateStepMem hIdx ≤ (D + 1) * evalB2GateStepMem hIdx :=
            Nat.mul_le_mul_right _ (by omega)
          clear hStore0 hStore1 hSetI0 hInitLoop hSetG0
          dsimp only [Δ2, Δ1, memBud, evalB2FlatWitMem]; omega)
  let retLoad : MiniExpr 15 := .bin .band (.var 9) (.load (.bin .add (.var 11) (.var 6)))
  let MidIfPost : MiniState → Prop := fun s =>
    ∃ idx offV w1V w2V,
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (envAt numGates outWire gateBits totBits targetVal idx wiresPtr offV w1V w2V) vs cs
        (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + (nIn + 1) * evalB2InitStepMem +
          (D + 1) * evalB2GateStepMem hIdx + 280) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  have hLoadOut : MiniStateOk lib (seqMini (retLoad.compile 0) (setLocalProg 0 9))
      cfg dataBits witBits MidAfterGates MidIfPost 20 :=
    miniStateOk_setVar (i := (9 : Fin 15)) (e := retLoad) (envOf := readEnv fp 15)
      (fun s ⟨g, offV, w1V, w2V, _, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hMutW : Mut' (wiresPtr + outWire) := by
          rw [hMutEq]
          exact Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left houtBound wiresPtr⟩
        have hmemW := (hf1.1.1.hMutBound (wiresPtr + outWire) (Or.inl hMutW)).2
        have hle := evalB2_then_mem_le hIdx nIn numGates D s0.mem.length s.mem.length
          120 hnumLeD (by have := hf1.2.2; dsimp only [Δ2, Δ1] at *; omega) (by decide)
        have hleMax : s.mem.length ≤ cfg.maxMem :=
          le_trans (by clear hInitLoop hGateLoop hStore0 hStore1 hSetI0 hSetG0; omega) hm
        have hwOutW : wiresPtr + outWire < 2 ^ cfg.W :=
          lt_trans hmemW (lt_of_le_of_lt hleMax cfg.hMaxW)
        have hmc : retLoad.memCost = 30 := rfl
        have hle1 : s.mem.length + 30 + 14 ≤ s0.mem.length + memBud := by
          have := hf1.2.2
          have h1 : (numGates + 1) * evalB2GateStepMem hIdx ≤
              (D + 1) * evalB2GateStepMem hIdx := Nat.mul_le_mul_right _ (by omega)
          dsimp only [Δ2, Δ1, memBud, evalB2FlatWitMem] at *
          clear hInitLoop hGateLoop hStore0 hStore1 hSetI0 hSetG0; omega
        exact ⟨hf1, ⟨isMiniBinOp_band, trivial,
            ⟨⟨isMiniBinOp_add, trivial, trivial, hwOutW⟩, hmemW,
              show wiresPtr + outWire ≠ cfg.M from by
                clear hInitLoop hGateLoop hStore0 hStore1 hSetI0 hSetG0; omega⟩,
            trivial⟩,
          by rw [hmc, Nat.add_assoc]; exact le_trans hle1 hm⟩)
      (fun s s' ⟨g, offV, w1V, w2V, hw, hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have htarget : (if resFold.1 then 1 else 0) &&& s.mem.getD (wiresPtr + outWire) 0 =
            targetVal := by
          have hevalEq :
              evalB2Flat D hIdx nIn pSlice xBits =
                (if resFold.1 then resFold.2.getD outWire false else false) := by
            have hf0 := evalB2Flat_eq_foldl D hIdx nIn pSlice xBits
            have hps : (fun i =>
                if witOff + i < cfg.wLen then witBits (witOff + i) else false) = pSlice := rfl
            rw [hps] at hnumG houtW
            simp only [← hnumG, ← houtW, ← hgBits] at hf0
            have hpadP : (List.range (D - totBits)).all (fun d => !pSlice (totBits + d)) =
                true := by
              simpa [padPref, pSlice, Nat.add_assoc] using hpadT
            rw [hf0, if_pos ⟨htotD, houtBound⟩, hpadP, if_pos rfl]
          dsimp only [targetVal]; rw [hevalEq]
          cases hr1 : resFold.1
          · simp
          · simp only [if_true]
            have hmOut := (hw hr1).2 outWire houtBound
            rw [hmOut]
            cases resFold.2.getD outWire false <;> decide
        have hev : retLoad.eval cfg witBits s.mem
            (envAt numGates outWire gateBits totBits (if resFold.1 then 1 else 0) g
              wiresPtr offV w1V w2V) = targetVal := by
          change (if resFold.1 then 1 else 0) &&& s.mem.getD (wiresPtr + outWire) 0 = _
          exact htarget
        rw [hev] at hfi
        have hupd : Function.update
            (envAt numGates outWire gateBits totBits (if resFold.1 then 1 else 0) g
              wiresPtr offV w1V w2V) (9 : Fin 15) targetVal =
            envAt numGates outWire gateBits totBits targetVal g wiresPtr offV w1V w2V := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : retLoad.memCost = 30 := rfl
        have hs' : s'.mem.length ≤ s0.mem.length +
            (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem +
              (nIn + 1) * evalB2InitStepMem + (D + 1) * evalB2GateStepMem hIdx + 280) := by
          have h1 : (numGates + 1) * evalB2GateStepMem hIdx ≤
              (D + 1) * evalB2GateStepMem hIdx := Nat.mul_le_mul_right _ (by omega)
          have h2 := hfi.2.2; rw [hmc] at h2; dsimp only [Δ2, Δ1] at h2; omega
        exact ⟨g, offV, w1V, w2V, ⟨hfi.1, hfi.2.1, hs'⟩, hm⟩)
    |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hSeqT : MiniStateOk lib (evalB2ThenProg readBEWitOff) cfg dataBits witBits
      (fun s => FrameInv cfg Mut' dataBits witBits fp 15 s0 w0Env vs cs
        (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + 50) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      MidIfPost
      (7 + (9 + (6 + ((nIn + 1) * 48 +
        (6 + ((numGates + 1) * evalB2GateStepTime hIdx + 20)))))) :=
    miniStateOk_seq hStore0 (miniStateOk_seq hStore1 (miniStateOk_seq hSetI0
      (miniStateOk_seq hInitLoop (miniStateOk_seq hSetG0 (miniStateOk_seq hGateLoop hLoadOut)))))
  exact miniStateOk_mono (P := fun s => FrameInv cfg Mut' dataBits witBits fp 15 s0
      w0Env vs cs (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + 50) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem)
    (P' := fun s => FrameInv cfg Mut' dataBits witBits fp 15 s0 w0Env vs cs
      (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + 50) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem)
    (Q := MidIfPost) (Q' := MidIfPost)
    (c := 7 + (9 + (6 + ((nIn + 1) * 48 +
      (6 + ((numGates + 1) * evalB2GateStepTime hIdx + 20))))))
    (c' := 7 + 9 + 6 + (nIn + 1) * 48 + 6 + (D + 1) * evalB2GateStepTime hIdx + 20)
    (fun _ h => h) (fun _ h => h)
    (by have h1 : (numGates + 1) * evalB2GateStepTime hIdx ≤
          (D + 1) * evalB2GateStepTime hIdx := Nat.mul_le_mul_right _ (by omega)
        clear hStore0 hStore1 hSetI0 hInitLoop hSetG0 hGateLoop hLoadOut
        omega) hSeqT heT hcT hrelT hlenT hpcT ⟨hfT, hmT⟩ hcontT

theorem evalB2FlatWit_execOk {lib : List MiniInstr} {readBEWitOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hReadBE : MiniSubSpec readBEWitSliceCode lib readBEWitOff cfg dataBits witBits
      (fun _ args => ∃ len off, args = [len, off] ∧ 2 ^ len < 2 ^ cfg.W ∧ off + len < 2 ^ cfg.W)
      (fun _ args _ res => ∃ len off, args = [len, off] ∧
        res = [readBigEndian len (fun i => if i < cfg.wLen then witBits i else false) off])
      (fun args => 4 + 4 + 14 * 2 + (args.getD 0 0 * 100 + 80))
      (fun args => 2 + 6 * 2 + (20 + (args.getD 0 0 + 1) * 50))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (evalB2FlatWitCode readBEWitOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ D hIdx nIn witOff xPtr, args = [D, hIdx, nIn, witOff, xPtr] ∧
            2 ^ hIdx < 2 ^ cfg.W ∧ 2 * hIdx + 2 ^ hIdx * (2 * hIdx + 4) < 2 ^ cfg.W ∧
            2 + nIn + 2 ^ hIdx < 2 ^ cfg.W ∧ D < 2 ^ cfg.W ∧ 2 + nIn + D < 2 ^ cfg.W ∧
            witOff + D < 2 ^ cfg.W ∧ witOff + 2 * hIdx < 2 ^ cfg.W ∧
            xPtr + nIn < 2 ^ cfg.W ∧
            ∀ j, j < nIn → xPtr + j < s.mem.length ∧ xPtr + j ≠ cfg.M ∧
              s.mem.getD (xPtr + j) 0 < 2) ∧
          s.mem.length + (15 + 4 + 14 * 5 +
            evalB2FlatWitMem (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (15 + 4 + 14 * 5 +
            evalB2FlatWitMem (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ D hIdx nIn witOff xPtr, args = [D, hIdx, nIn, witOff, xPtr] ∧
            res.length = 1 ∧
            ((∀ j, j < nIn → xPtr + j < s.mem.length ∧ xPtr + j ≠ cfg.M ∧
                s.mem.getD (xPtr + j) 0 < 2) →
              res = [if evalB2Flat D hIdx nIn
                (fun i => if witOff + i < cfg.wLen then witBits (witOff + i) else false)
                (fun k => decide (s.mem.getD (xPtr + k.1) 0 = 1)) then 1 else 0])))
        (fun _ => 2 + 6 * 5 +
          evalB2FlatWitTime (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun m0 args =>
    ∃ D hIdx nIn witOff xPtr, args = [D, hIdx, nIn, witOff, xPtr] ∧
      2 ^ hIdx < 2 ^ cfg.W ∧ 2 * hIdx + 2 ^ hIdx * (2 * hIdx + 4) < 2 ^ cfg.W ∧
      2 + nIn + 2 ^ hIdx < 2 ^ cfg.W ∧ D < 2 ^ cfg.W ∧ 2 + nIn + D < 2 ^ cfg.W ∧
      witOff + D < 2 ^ cfg.W ∧ witOff + 2 * hIdx < 2 ^ cfg.W ∧ xPtr + nIn < 2 ^ cfg.W ∧
      ∀ j, j < nIn → xPtr + j < m0.length ∧ xPtr + j ≠ cfg.M ∧ m0.getD (xPtr + j) 0 < 2
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun m0 args _ res =>
    ∃ D hIdx nIn witOff xPtr, args = [D, hIdx, nIn, witOff, xPtr] ∧ res.length = 1 ∧
      ((∀ j, j < nIn → xPtr + j < m0.length ∧ xPtr + j ≠ cfg.M ∧ m0.getD (xPtr + j) 0 < 2) →
        res = [if evalB2Flat D hIdx nIn
          (fun i => if witOff + i < cfg.wLen then witBits (witOff + i) else false)
          (fun k => decide (m0.getD (xPtr + k.1) 0 = 1)) then 1 else 0])
  let memFn : List ℕ → ℕ := fun args =>
    evalB2FlatWitMem (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)
  let timeFn : List ℕ → ℕ := fun args =>
    evalB2FlatWitTime (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 5) (K := 15)
    memFn timeFn (body := evalB2FlatWitBody readBEWitOff)
    (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, _, _, _, _, h, _⟩ => by rw [h]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfpOrig hfpK hMutB hfrOrig hPreOrig => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hmm⟩ hcont
  rcases hPreOrig with ⟨D, hIdx, nIn, witOff, xPtr, hargs, hpowH, h2hPowW, hnInPowW, hDW,
    hnInDW, hwitDW, hwit2hW, hxW, hxOrig⟩
  subst hargs
  have hMltFp : cfg.M < fp := by dsimp only [MiniCfg.minAddr] at hfpMin; omega
  have h2W : 2 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h4W : 4 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  let wSlice : ℕ → Bool := fun i => if i < cfg.wLen then witBits i else false
  let pSlice : ℕ → Bool := fun i => wSlice (witOff + i)
  let numGates := readBigEndian hIdx pSlice 0
  let outWire := readBigEndian hIdx pSlice hIdx
  have hnumG_eq : numGates = readBigEndian hIdx wSlice witOff := by
    dsimp only [numGates, pSlice]; rw [readBigEndian_shift, Nat.add_zero]
  have houtW_eq : outWire = readBigEndian hIdx wSlice (witOff + hIdx) := by
    dsimp only [outWire, pSlice]; rw [readBigEndian_shift]
  have hnumGLt : numGates < 2 ^ hIdx := readBigEndian_lt_two_pow hIdx pSlice 0
  have houtWLt : outWire < 2 ^ hIdx := readBigEndian_lt_two_pow hIdx pSlice hIdx
  let gateBits := 2 * hIdx + 4
  let totBits := 2 * hIdx + numGates * gateBits
  let ok0 : Bool := decide (totBits ≤ D ∧ outWire < 2 + nIn + numGates)
  let ok0Val : ℕ := if ok0 then 1 else 0
  let allocLen : ℕ := ok0Val * (2 + nIn + numGates)
  have hallocLe : allocLen ≤ 2 + nIn + D := by
    dsimp only [allocLen, ok0Val, ok0]
    split_ifs with h
    · have h1 := evalB2_totBits_le_gates hIdx numGates D (of_decide_eq_true h).1
      omega
    · omega
  let memBud := evalB2FlatWitMem D hIdx nIn
  let envAt := evalB2Env D hIdx nIn witOff xPtr
  let MidNG : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 15 s0 (envAt numGates 0 0 0 0 0 0 0 0 0) vs cs
      (100 * hIdx + 144) s ∧ s0.mem.length + memBud ≤ cfg.maxMem
  have hCallNG : MiniStateOk lib
      (seqMini (compileArgs 0 [.var 1, .var 3])
        (seqMini [⟨.call, readBEWitOff⟩] (setLocalProg 0 5)))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0 (envAt 0 0 0 0 0 0 0 0 0 0) vs cs 0 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      MidNG (50 * hIdx + 120) :=
    miniStateOk_callSet (Mut := Mut) hReadBE
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, h⟩ => by rw [h]; rfl)
      (i := (5 : Fin 15)) (argEs := [.var 1, .var 3]) (envOf := readEnv fp 15)
      (maxExtra := 4 + 4 + 14 * 2 + (hIdx * 100 + 80))
      (maxTime := 2 + 6 * 2 + (20 + (hIdx + 1) * 50))
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmcA : argsMemCost ([.var 1, .var 3] : List (MiniExpr 15)) = 16 := rfl
        have hevA : evalArgs cfg witBits s.mem (envAt 0 0 0 0 0 0 0 0 0 0)
            [.var 1, .var 3] = [hIdx, witOff] := rfl
        have hpre : s.mem.length + (16 + (4 + 4 + 14 * 2 + (hIdx * 100 + 80)) + 20) ≤
            s0.mem.length + memBud := by
          have := hf1.2.2; dsimp only [memBud, evalB2FlatWitMem, evalB2PreMem]; omega
        refine ⟨hf1, ⟨trivial, trivial, trivial⟩,
          ⟨hIdx, witOff, rfl, hpowH, lt_of_le_of_lt (by omega) hwit2hW⟩,
          by rw [hevA]; exact le_rfl, by rw [hevA]; exact le_rfl,
          by rw [hevA, hmcA]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
             simpa only [Nat.add_assoc] using le_trans hpre hm⟩)
      (fun s s' rv ⟨hf1, hm⟩ hf' _ hp' => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hf' hp'
        rcases hp' with ⟨l', o', harg, hres⟩
        obtain ⟨hl', ho'⟩ := list2_eq_inj harg
        subst hl'; subst ho'
        have hrv : rv = numGates := by
          have hhd := congrArg List.head? hres; cases hhd; exact hnumG_eq.symm
        subst hrv
        have hupd : Function.update (envAt 0 0 0 0 0 0 0 0 0 0) (5 : Fin 15) numGates =
            envAt numGates 0 0 0 0 0 0 0 0 0 := by funext j; fin_cases j <;> rfl
        rw [hupd] at hf'
        have hmcA : argsMemCost ([.var 1, .var 3] : List (MiniExpr 15)) = 16 := rfl
        have hs' : s'.mem.length ≤ s0.mem.length + (100 * hIdx + 144) := by
          have h1 := hf'.2.2; rw [hmcA] at h1; omega
        exact ⟨⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
    |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by have htc : argsTimeCost ([.var 1, .var 3] : List (MiniExpr 15)) = 8 := rfl
          rw [htc]; omega)
  let MidOW : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 15 s0 (envAt numGates outWire 0 0 0 0 0 0 0 0) vs cs
      (200 * hIdx + 298) s ∧ s0.mem.length + memBud ≤ cfg.maxMem
  have hCallOW : MiniStateOk lib
      (seqMini (compileArgs 0 [.var 1, .bin .add (.var 3) (.var 1)])
        (seqMini [⟨.call, readBEWitOff⟩] (setLocalProg 0 6)))
      cfg dataBits witBits MidNG MidOW (50 * hIdx + 130) :=
    miniStateOk_callSet (Mut := Mut) hReadBE
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, h⟩ => by rw [h]; rfl)
      (i := (6 : Fin 15)) (argEs := [.var 1, .bin .add (.var 3) (.var 1)])
      (envOf := readEnv fp 15)
      (maxExtra := 4 + 4 + 14 * 2 + (hIdx * 100 + 80))
      (maxTime := 2 + 6 * 2 + (20 + (hIdx + 1) * 50))
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmcA : argsMemCost ([.var 1, .bin .add (.var 3) (.var 1)] : List (MiniExpr 15)) =
            26 := rfl
        have hevA : evalArgs cfg witBits s.mem (envAt numGates 0 0 0 0 0 0 0 0 0)
            [.var 1, .bin .add (.var 3) (.var 1)] = [hIdx, witOff + hIdx] := rfl
        have hpre : s.mem.length + (26 + (4 + 4 + 14 * 2 + (hIdx * 100 + 80)) + 20) ≤
            s0.mem.length + memBud := by
          have := hf1.2.2; dsimp only [memBud, evalB2FlatWitMem, evalB2PreMem]; omega
        have hwAddW : (envAt numGates 0 0 0 0 0 0 0 0 0 3) +
            (envAt numGates 0 0 0 0 0 0 0 0 0 1) < 2 ^ cfg.W := by
          change witOff + hIdx < 2 ^ cfg.W; exact lt_of_le_of_lt (by omega) hwit2hW
        refine ⟨hf1, ⟨trivial, ⟨isMiniBinOp_add, trivial, trivial, hwAddW⟩, trivial⟩,
          ⟨hIdx, witOff + hIdx, rfl, hpowH, lt_of_le_of_lt (by omega) hwit2hW⟩,
          by rw [hevA]; exact le_rfl, by rw [hevA]; exact le_rfl,
          by rw [hevA, hmcA]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
             simpa only [Nat.add_assoc] using le_trans hpre hm⟩)
      (fun s s' rv ⟨hf1, hm⟩ hf' _ hp' => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hf' hp'
        rcases hp' with ⟨l', o', harg, hres⟩
        obtain ⟨hl', ho'⟩ := list2_eq_inj harg
        subst hl'; subst ho'
        have hrv : rv = outWire := by
          have hhd := congrArg List.head? hres; cases hhd; exact houtW_eq.symm
        subst hrv
        have hupd : Function.update (envAt numGates 0 0 0 0 0 0 0 0 0) (6 : Fin 15) outWire =
            envAt numGates outWire 0 0 0 0 0 0 0 0 := by funext j; fin_cases j <;> rfl
        rw [hupd] at hf'
        have hmcA : argsMemCost ([.var 1, .bin .add (.var 3) (.var 1)] : List (MiniExpr 15)) =
            26 := rfl
        have hs' : s'.mem.length ≤ s0.mem.length + (200 * hIdx + 298) := by
          have h1 := hf'.2.2; rw [hmcA] at h1; omega
        exact ⟨⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
    |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by have htc : argsTimeCost
            ([.var 1, .bin .add (.var 3) (.var 1)] : List (MiniExpr 15)) = 13 := rfl
          rw [htc]; omega)
  let gBitsE : MiniExpr 15 := .bin .add (.bin .mul (.const 2) (.var 1)) (.const 4)
  let MidGB : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 15 s0 (envAt numGates outWire gateBits 0 0 0 0 0 0 0)
      vs cs (200 * hIdx + 324) s ∧ s0.mem.length + memBud ≤ cfg.maxMem
  have hSetGB : MiniStateOk lib (seqMini (gBitsE.compile 0) (setLocalProg 0 7))
      cfg dataBits witBits MidOW MidGB 13 :=
    miniStateOk_setVar (i := (7 : Fin 15)) (e := gBitsE)
      (P := MidOW) (Q := MidGB) (envOf := readEnv fp 15)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have h2hW : 2 * hIdx < 2 ^ cfg.W := lt_of_le_of_lt (by omega) h2hPowW
        have hgbW : 2 * hIdx + 4 < 2 ^ cfg.W := by
          have : 1 ≤ 2 ^ hIdx := Nat.one_le_two_pow
          nlinarith
        have hmc : gBitsE.memCost = 16 := rfl
        have hle := evalB2_pre_mem_le hIdx nIn D s0.mem.length s.mem.length 298 (16 + 14)
          hf1.2.2 (by decide)
        rw [hmc]
        exact ⟨hf1, ⟨isMiniBinOp_add, ⟨isMiniBinOp_mul, h2W, trivial, h2hW⟩, h4W, hgbW⟩,
          by rw [Nat.add_assoc]; exact le_trans hle hm⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : gBitsE.eval cfg witBits s.mem (envAt numGates outWire 0 0 0 0 0 0 0 0) =
            gateBits := rfl
        rw [hev] at hfi
        have hupd : Function.update (envAt numGates outWire 0 0 0 0 0 0 0 0) (7 : Fin 15) gateBits =
            envAt numGates outWire gateBits 0 0 0 0 0 0 0 := by funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : gBitsE.memCost = 16 := rfl
        have hs' : s'.mem.length ≤ s0.mem.length + (200 * hIdx + 324) := by
          have h1 := hfi.2.2; rw [hmc] at h1; omega
        exact ⟨⟨hfi.1, hfi.2.1, hs'⟩, hm⟩)
  let totE : MiniExpr 15 :=
    .bin .add (.bin .mul (.const 2) (.var 1)) (.bin .mul (.var 5) (.var 7))
  let MidTot : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (envAt numGates outWire gateBits totBits 0 0 0 0 0 0) vs cs (200 * hIdx + 366) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  have hSetTot : MiniStateOk lib (seqMini (totE.compile 0) (setLocalProg 0 8))
      cfg dataBits witBits MidGB MidTot 21 :=
    miniStateOk_setVar (i := (8 : Fin 15)) (e := totE)
      (P := MidGB) (Q := MidTot) (envOf := readEnv fp 15)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have h2hW : 2 * hIdx < 2 ^ cfg.W := lt_of_le_of_lt (by omega) h2hPowW
        have hnggb : numGates * gateBits < 2 ^ hIdx * (2 * hIdx + 4) := by
          exact Nat.mul_lt_mul_of_pos_right hnumGLt (by omega)
        have hmulW : numGates * gateBits < 2 ^ cfg.W := lt_of_le_of_lt (by omega) h2hPowW
        have htotW : 2 * hIdx + numGates * gateBits < 2 ^ cfg.W :=
          lt_of_lt_of_le (by omega) h2hPowW.le
        have hmc : totE.memCost = 32 := rfl
        have hle := evalB2_pre_mem_le hIdx nIn D s0.mem.length s.mem.length 324 (32 + 14)
          hf1.2.2 (by decide)
        rw [hmc]
        exact ⟨hf1, ⟨isMiniBinOp_add, ⟨isMiniBinOp_mul, h2W, trivial, h2hW⟩,
          ⟨isMiniBinOp_mul, trivial, trivial, hmulW⟩, htotW⟩,
          by rw [Nat.add_assoc]; exact le_trans hle hm⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : totE.eval cfg witBits s.mem
            (envAt numGates outWire gateBits 0 0 0 0 0 0 0) = totBits := rfl
        rw [hev] at hfi
        have hupd : Function.update (envAt numGates outWire gateBits 0 0 0 0 0 0 0) (8 : Fin 15)
            totBits = envAt numGates outWire gateBits totBits 0 0 0 0 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : totE.memCost = 32 := rfl
        have hs' : s'.mem.length ≤ s0.mem.length + (200 * hIdx + 366) := by
          have h1 := hfi.2.2; rw [hmc] at h1; omega
        exact ⟨⟨hfi.1, hfi.2.1, hs'⟩, hm⟩)
  let okE : MiniExpr 15 :=
    .bin .band (.bin .eq (.bin .lt (.var 0) (.var 8)) (.const 0))
      (.bin .lt (.var 6) (.bin .add (.const 2) (.bin .add (.var 2) (.var 5))))
  let MidOk0 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (envAt numGates outWire gateBits totBits ok0Val 0 0 0 0 0) vs cs (200 * hIdx + 436) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  have hSetOk0 : MiniStateOk lib (seqMini (okE.compile 0) (setLocalProg 0 9))
      cfg dataBits witBits MidTot MidOk0 33 :=
    miniStateOk_setVar (i := (9 : Fin 15)) (e := okE)
      (P := MidTot) (Q := MidOk0) (envOf := readEnv fp 15)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hnInNumW : nIn + numGates < 2 ^ cfg.W := lt_trans (by omega) hnInPowW
        have h2nInNumW : 2 + (nIn + numGates) < 2 ^ cfg.W := lt_trans (by omega) hnInPowW
        have hsA : okE.safe cfg witBits s.mem
            (envAt numGates outWire gateBits totBits 0 0 0 0 0 0) :=
          ⟨isMiniBinOp_band,
            ⟨isMiniBinOp_eq, ⟨isMiniBinOp_lt, trivial, trivial, trivial⟩,
              Nat.two_pow_pos _, trivial⟩,
            ⟨isMiniBinOp_lt, trivial,
              ⟨isMiniBinOp_add, h2W, ⟨isMiniBinOp_add, trivial, trivial, hnInNumW⟩, h2nInNumW⟩,
              trivial⟩,
            trivial⟩
        have hmc : okE.memCost = 56 := rfl
        have hle := evalB2_pre_mem_le hIdx nIn D s0.mem.length s.mem.length 366 (56 + 14)
          hf1.2.2 (by decide)
        rw [hmc]
        exact ⟨hf1, hsA, by rw [Nat.add_assoc]; exact le_trans hle hm⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : okE.eval cfg witBits s.mem
            (envAt numGates outWire gateBits totBits 0 0 0 0 0 0) = ok0Val := by
          have hsub : okE.eval cfg witBits s.mem
              (envAt numGates outWire gateBits totBits 0 0 0 0 0 0) =
              miniBinEval .band
                (miniBinEval .eq (if D < totBits then 1 else 0) 0)
                (if outWire < 2 + (nIn + numGates) then 1 else 0) := rfl
          rw [hsub]
          dsimp only [miniBinEval, ok0Val, ok0]
          rw [← Nat.add_assoc]
          by_cases h1 : totBits ≤ D <;> by_cases h2 : outWire < 2 + nIn + numGates <;>
            simp [h1, h2, show D < totBits ↔ ¬ totBits ≤ D by omega]
        rw [hev] at hfi
        have hupd : Function.update (envAt numGates outWire gateBits totBits 0 0 0 0 0 0)
            (9 : Fin 15) ok0Val = envAt numGates outWire gateBits totBits ok0Val 0 0 0 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : okE.memCost = 56 := rfl
        have hs' : s'.mem.length ≤ s0.mem.length + (200 * hIdx + 436) := by
          have h1 := hfi.2.2; rw [hmc] at h1
          exact Nat.le_trans h1 (Nat.add_le_add_left
            (by simpa only [Nat.add_assoc] using
              Nat.add_le_add_left (by decide : 366 + 56 + 10 ≤ 436) (200 * hIdx)) _)
        exact ⟨⟨hfi.1, hfi.2.1, hs'⟩, hm⟩)
  let allocE : MiniExpr 15 :=
    .bin .mul (.var 9) (.bin .add (.const 2) (.bin .add (.var 2) (.var 5)))
  let MidAllocAt : ℕ → MiniState → Prop := fun wiresPtr s =>
    FrameInv cfg (fun a => Mut a ∨ (wiresPtr ≤ a ∧ a < wiresPtr + allocLen))
      dataBits witBits fp 15 s0
      (envAt numGates outWire gateBits totBits ok0Val 0 wiresPtr 0 0 0) vs cs
      (evalB2PreMem hIdx nIn D) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let MidAlloc : MiniState → Prop := fun s =>
    ∃ wiresPtr, s0.mem.length ≤ wiresPtr ∧ wiresPtr ≤ s0.mem.length + (200 * hIdx + 436 + 32) ∧
      MidAllocAt wiresPtr s
  have hAlloc : MiniStateOk lib
      (seqMini (allocE.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 11)))
      cfg dataBits witBits MidOk0 MidAlloc 22 :=
    miniStateOk_allocSet (i := (11 : Fin 15)) (nE := allocE) (envOf := readEnv fp 15)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hnInNumW : nIn + numGates < 2 ^ cfg.W := lt_trans (by omega) hnInPowW
        have h2nInNumW : 2 + (nIn + numGates) < 2 ^ cfg.W := lt_trans (by omega) hnInPowW
        have hallocW : allocLen < 2 ^ cfg.W := by
          dsimp only [allocLen, ok0Val]
          split_ifs
          · rw [Nat.one_mul, Nat.add_assoc]; exact h2nInNumW
          · rw [Nat.zero_mul]; exact Nat.two_pow_pos _
        have hsA : allocE.safe cfg witBits s.mem
            (envAt numGates outWire gateBits totBits ok0Val 0 0 0 0 0) := by
          refine ⟨isMiniBinOp_mul, trivial, ⟨isMiniBinOp_add, h2W,
            ⟨isMiniBinOp_add, trivial, trivial, hnInNumW⟩, h2nInNumW⟩, ?_⟩
          change ok0Val * (2 + (nIn + numGates)) < 2 ^ cfg.W
          rw [← Nat.add_assoc]; exact hallocW
        have hev : allocE.eval cfg witBits s.mem
            (envAt numGates outWire gateBits totBits ok0Val 0 0 0 0 0) = allocLen := by
          change ok0Val * (2 + (nIn + numGates)) = allocLen
          dsimp only [allocLen]; rw [Nat.add_assoc]
        have hmc : allocE.memCost = 32 := rfl
        have hle := evalB2_alloc_mem_le hIdx nIn D allocLen s0.mem.length s.mem.length
          hallocLe hf1.2.2
        exact ⟨hf1, hsA, by rw [hmc, hev]; exact le_trans hle hm⟩)
      (fun s s' ptr ⟨hf1, hm⟩ hp1 hs'len hf' _ => by
        have henv : readEnv fp 15 s = envAt numGates outWire gateBits totBits ok0Val 0 0 0 0 0 :=
          miniFrameOk_readEnv_eq hf1.1
        rw [henv] at hf' hs'len
        have hev : allocE.eval cfg witBits s.mem
            (envAt numGates outWire gateBits totBits ok0Val 0 0 0 0 0) = allocLen := by
          change ok0Val * (2 + (nIn + numGates)) = allocLen
          dsimp only [allocLen]; rw [Nat.add_assoc]
        have hmc : allocE.memCost = 32 := rfl
        rw [hev] at hf' hs'len
        rw [hmc] at hf'
        have hupd : Function.update (envAt numGates outWire gateBits totBits ok0Val 0 0 0 0 0)
            (11 : Fin 15) ptr =
            envAt numGates outWire gateBits totBits ok0Val 0 ptr 0 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hf'
        have hp2 : ptr ≤ s0.mem.length + (200 * hIdx + 436 + 32) := by
          have := hf'.2.2; omega
        have hs' : s'.mem.length ≤ s0.mem.length + evalB2PreMem hIdx nIn D := by
          dsimp only [evalB2PreMem]; omega
        exact ⟨ptr, le_trans hf1.2.1.1 hp1, hp2, ⟨hf'.1, hf'.2.1, hs'⟩, hm⟩)
    |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  let xBits : Fin nIn → Bool := fun k => decide (orig.mem.getD (xPtr + k.1) 0 = 1)
  let targetRes : Bool := evalB2Flat D hIdx nIn pSlice xBits
  let targetVal : ℕ := if targetRes then 1 else 0
  let OutPost : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 15) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧
      PostMem orig.mem [D, hIdx, nIn, witOff, xPtr] s'.mem res
  let padPref : ℕ → Bool := fun k => (List.range k).all fun d => !wSlice (witOff + totBits + d)
  let okPadVal : ℕ := if ok0 ∧ padPref (D - totBits) then 1 else 0
  have hRest : ∀ (wiresPtr : ℕ), s0.mem.length ≤ wiresPtr →
      MiniStateOk lib (evalB2PostAllocProg readBEWitOff) cfg dataBits witBits
        (MidAllocAt wiresPtr) OutPost
        (6 + (D + 1) * 55 + 6 + (7 + 9 + 6 + (nIn + 1) * 48 + 6 +
          (D + 1) * evalB2GateStepTime hIdx + 20) + 6) := by
    intro wiresPtr hw1
    let Mut' : ℕ → Prop := fun a => Mut a ∨ (wiresPtr ≤ a ∧ a < wiresPtr + allocLen)
    let MidIdx0 : MiniState → Prop := fun s =>
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (envAt numGates outWire gateBits totBits ok0Val 0 wiresPtr 0 0 0) vs cs
        (evalB2PreMem hIdx nIn D + 4 + 12) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hSetIdx0 : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 10))
        cfg dataBits witBits (MidAllocAt wiresPtr) MidIdx0 6 :=
      miniStateOk_setVar (i := (10 : Fin 15)) (e := (.const 0 : MiniExpr 15))
        (envOf := readEnv fp 15)
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
          have hle : s.mem.length + 2 + 14 ≤ s0.mem.length + memBud := by
            have := hf1.2.2; dsimp only [memBud, evalB2FlatWitMem]; omega
          exact ⟨hf1, Nat.two_pow_pos _, by rw [hmc]; exact le_trans hle hm⟩)
        (fun s s' ⟨hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.const 0 : MiniExpr 15).eval cfg witBits s.mem
              (envAt numGates outWire gateBits totBits ok0Val 0 wiresPtr 0 0 0) = 0 := rfl
          rw [hev] at hfi
          have hupd : Function.update
              (envAt numGates outWire gateBits totBits ok0Val 0 wiresPtr 0 0 0) (10 : Fin 15) 0 =
              envAt numGates outWire gateBits totBits ok0Val 0 wiresPtr 0 0 0 := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
          have hs' : s'.mem.length ≤ s0.mem.length + (evalB2PreMem hIdx nIn D + 4 + 12) := by
            have h1 := hfi.2.2; rw [hmc] at h1; omega
          exact ⟨⟨hfi.1, hfi.2.1, hs'⟩, hm⟩)
    let MidAfterPad : MiniState → Prop := fun s =>
      ∃ idx, FrameInv cfg Mut' dataBits witBits fp 15 s0
        (envAt numGates outWire gateBits totBits okPadVal idx wiresPtr 0 0 0) vs cs
        (evalB2PreMem hIdx nIn D + 4 + (D + 1) * evalB2PadStepMem + 38) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hΔPad : (evalB2PreMem hIdx nIn D + 4) + (D + 1) * evalB2PadStepMem + 50 ≤ memBud := by
      dsimp only [memBud, evalB2FlatWitMem]; omega
    have hPad0 : MiniStateOk lib (whileMini (evalB2PadCond.compile 0) evalB2PadStep)
        cfg dataBits witBits
        (fun s => FrameInv cfg Mut' dataBits witBits fp 15 s0
            (evalB2Env D hIdx nIn witOff xPtr numGates outWire gateBits totBits
              (if ok0 then 1 else 0) 0 wiresPtr 0 0 0) vs cs
            (evalB2PreMem hIdx nIn D + 4 + 12) s ∧
          s0.mem.length + memBud ≤ cfg.maxMem)
        (fun s => ∃ idx, FrameInv cfg Mut' dataBits witBits fp 15 s0
            (evalB2Env D hIdx nIn witOff xPtr numGates outWire gateBits totBits
              (if ok0 ∧ (List.range (D - totBits)).all
                (fun d => !(if witOff + totBits + d < cfg.wLen
                  then witBits (witOff + totBits + d) else false)) then 1 else 0)
              idx wiresPtr 0 0 0) vs cs
            (evalB2PreMem hIdx nIn D + 4 + (D + 1) * evalB2PadStepMem + 38) s ∧
          s0.mem.length + memBud ≤ cfg.maxMem)
        ((D + 1) * 55) :=
      evalB2PadLoop_ok (totBits := totBits) (Δ0 := evalB2PreMem hIdx nIn D + 4)
        (memBud := memBud) ok0 (fun h => (of_decide_eq_true h).1) hwitDW hΔPad
    have hPad : MiniStateOk lib (whileMini (evalB2PadCond.compile 0) evalB2PadStep)
        cfg dataBits witBits MidIdx0 MidAfterPad ((D + 1) * 55) :=
      miniStateOk_mono
        (fun s ⟨hf1, hm⟩ => ⟨by simpa only [ok0Val] using hf1, hm⟩)
        (fun s ⟨idx, hf1, hm⟩ => ⟨idx, by simpa only [okPadVal, padPref, wSlice] using hf1, hm⟩)
        le_rfl hPad0
    let MidIfPost : MiniState → Prop := fun s =>
      ∃ idx offV w1V w2V,
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (envAt numGates outWire gateBits totBits targetVal idx wiresPtr offV w1V w2V) vs cs
          (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + (nIn + 1) * evalB2InitStepMem +
            (D + 1) * evalB2GateStepMem hIdx + 280) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    let PreThen : MiniState → Prop := fun s =>
      ok0 = true ∧ padPref (D - totBits) = true ∧
      ∃ idx, FrameInv cfg Mut' dataBits witBits fp 15 s0
        (envAt numGates outWire gateBits totBits 1 idx wiresPtr 0 0 0) vs cs
        (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + 50) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    have hThen :
        MiniStateOk lib (evalB2ThenProg readBEWitOff) cfg dataBits witBits PreThen MidIfPost
          (7 + 9 + 6 + (nIn + 1) * 48 + 6 + (D + 1) * evalB2GateStepTime hIdx + 20) :=
      evalB2ThenProg_ok hReadBE hMltFp hfpOrig hfpK hw1 hfrOrig hxOrig rfl
        (by dsimp only [numGates, pSlice, wSlice])
        (by dsimp only [outWire, pSlice, wSlice])
        hpowH hnInDW hwitDW hxW (fun h1 h2 => by
          dsimp only [allocLen, ok0Val, ok0]; rw [if_pos (decide_eq_true ⟨h1, h2⟩)]; simp)
    have hIf : MiniStateOk lib
        (seqMini ((MiniExpr.var 9 : MiniExpr 15).compile 0)
          (ifJzMini [] (evalB2ThenProg readBEWitOff)))
        cfg dataBits witBits MidAfterPad MidIfPost
        (6 + (7 + 9 + 6 + (nIn + 1) * 48 + 6 + (D + 1) * evalB2GateStepTime hIdx + 20)) :=
      miniStateOk_ifExpr (readEnv fp 15) (.var 9) vs cs
        (fun s ⟨idx, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmc : (MiniExpr.var 9 : MiniExpr 15).memCost = 8 := rfl
          have hle : s.mem.length + 8 + 12 ≤ s0.mem.length + memBud := by
            have := hf1.2.2; dsimp only [memBud, evalB2FlatWitMem]; omega
          exact ⟨hf1.1, trivial, by rw [hmc]; exact le_trans hle hm⟩)
        (miniStateOk_mono
          (fun s h => by
            rcases h with ⟨s1, ⟨idx, hf1, hm⟩, hcz, hfs, hfr, hml⟩
            have henv1 : readEnv fp 15 s1 =
                envAt numGates outWire gateBits totBits okPadVal idx wiresPtr 0 0 0 :=
              miniFrameOk_readEnv_eq hf1.1
            have hval1' : (MiniExpr.var 9 : MiniExpr 15).eval cfg witBits s1.mem
                (envAt numGates outWire gateBits totBits okPadVal idx wiresPtr 0 0 0) =
                okPadVal := rfl
            have hnotP : ¬ (ok0 = true ∧ padPref (D - totBits) = true) := by
              intro h
              have hval1 : okPadVal = 1 := by dsimp only [okPadVal]; rw [if_pos h]
              rw [henv1, hval1', hval1] at hcz; cases hcz
            have hokP0 : okPadVal = 0 := by dsimp only [okPadVal]; rw [if_neg hnotP]
            have htres0 : targetRes = false := by
              dsimp only [targetRes, evalB2Flat]
              have hpadP : ¬ (totBits ≤ D ∧ outWire < 2 + nIn + numGates ∧
                  (List.range (D - totBits)).all (fun d => !pSlice (totBits + d)) = true) := by
                intro ⟨h1, h2, h3⟩
                apply hnotP ⟨decide_eq_true ⟨h1, h2⟩, ?_⟩
                simpa [padPref, pSlice, Nat.add_assoc] using h3
              change (if totBits ≤ D ∧ outWire < 2 + nIn + numGates then
                if (List.range (D - totBits)).all (fun d => !pSlice (totBits + d)) then _
                else false else false) = false
              by_cases ha : totBits ≤ D ∧ outWire < 2 + nIn + numGates
              · rw [if_pos ha]
                by_cases hb : (List.range (D - totBits)).all (fun d => !pSlice (totBits + d)) =
                    true
                · exact absurd ⟨ha.1, ha.2, hb⟩ hpadP
                · rw [if_neg hb]
              · rw [if_neg ha]
            have htarg0 : targetVal = 0 := by dsimp only [targetVal]; rw [htres0]; rfl
            rw [hokP0] at henv1
            have hmc : (MiniExpr.var 9 : MiniExpr 15).memCost = 8 := rfl
            have hs : s.mem.length ≤ s0.mem.length +
                (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem +
                  (nIn + 1) * evalB2InitStepMem + (D + 1) * evalB2GateStepMem hIdx + 280) := by
              have h1 := hf1.2.2; rw [hmc] at hml; omega
            refine ⟨idx, 0, 0, 0, ⟨?_, memFrame_false_to_frameMut hf1.2.1 hfr, hs⟩, hm⟩
            rw [htarg0, ← henv1]; exact hfs)
          (fun _ h => h) le_rfl (miniStateOk_nil (lib := lib)))
        (miniStateOk_mono
          (fun s h => by
            rcases h with ⟨s1, ⟨idx, hf1, hm⟩, hcnz, hfs, hfr, hml⟩
            have henv1 : readEnv fp 15 s1 =
                envAt numGates outWire gateBits totBits okPadVal idx wiresPtr 0 0 0 :=
              miniFrameOk_readEnv_eq hf1.1
            have hval0' : (MiniExpr.var 9 : MiniExpr 15).eval cfg witBits s1.mem
                (envAt numGates outWire gateBits totBits okPadVal idx wiresPtr 0 0 0) =
                okPadVal := rfl
            have hokP1 : ok0 = true ∧ padPref (D - totBits) = true := by
              rw [henv1, hval0'] at hcnz
              by_contra hc
              have hz : okPadVal = 0 := by dsimp only [okPadVal]; rw [if_neg hc]
              rw [hz] at hcnz; exact hcnz rfl
            have hval1 : okPadVal = 1 := by dsimp only [okPadVal]; rw [if_pos hokP1]
            rw [hval1] at henv1
            have hmc : (MiniExpr.var 9 : MiniExpr 15).memCost = 8 := rfl
            have hs : s.mem.length ≤ s0.mem.length +
                (evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem + 50) := by
              have h1 := hf1.2.2; rw [hmc] at hml; omega
            refine ⟨hokP1.1, hokP1.2, idx, ⟨?_, memFrame_false_to_frameMut hf1.2.1 hfr, hs⟩, hm⟩
            simpa only [henv1] using hfs)
          (fun _ h => h) le_rfl hThen)
        (fun s ⟨idx, offV, w1V, w2V, hf1, hm⟩ => by
          have hle : s.mem.length + 4 ≤ s0.mem.length + memBud := by
            have := hf1.2.2; dsimp only [memBud, evalB2FlatWitMem]; clear hThen; omega
          exact ⟨hf1.1.1.hLen, le_trans hle hm⟩)
        (fun s p ⟨idx, offV, w1V, w2V, hf1, hm⟩ =>
          ⟨idx, offV, w1V, w2V, frameInv_with_pc p hf1, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have htc : (MiniExpr.var 9 : MiniExpr 15).timeCost = 4 := rfl
            rw [htc]; clear hThen; omega)
    have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 9 : MiniExpr 15).compile 0) freeFrameProg)
        cfg dataBits witBits MidIfPost OutPost 6 :=
      miniStateOk_mono (P := MidIfPost) (P' := MidIfPost) (Q' := OutPost)
        (fun _ h => h)
        (fun s' h => by
          rcases h with ⟨res, hok, hfr, hml, hp⟩
          have hmv : (MiniExpr.var 9 : MiniExpr 15).memCost = 8 := rfl
          rw [hmv] at hml
          rcases hp with ⟨D', hI', n', wO', xP', harg, hrlen, hres⟩
          have hxEq : (fun k : Fin nIn => decide (s0.mem.getD (xPtr + k.1) 0 = 1)) = xBits := by
            funext k
            rw [(memFrame_false_range_getD hfrOrig
              (fun j hj => ⟨(hxOrig j hj).1, (hxOrig j hj).2.1⟩) k.1 k.2).2.2]
          refine ⟨res, hok, hfr,
            by dsimp only [memBud, evalB2FlatWitMem]
               simp only [Nat.add_assoc] at hml ⊢
               exact le_trans hml (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
                 (Nat.add_le_add_left (Nat.add_le_add_left (by decide) _) _) _) _) _),
            ⟨D', hI', n', wO', xP', harg, hrlen, fun hx => ?_⟩⟩
          obtain ⟨hD', hI'', hn', hwO', hxP'⟩ :=
            show D = D' ∧ hIdx = hI' ∧ nIn = n' ∧ witOff = wO' ∧ xPtr = xP' by
              have h1 := congrArg (fun l => l.getD 0 0) harg
              have h2 := congrArg (fun l => l.getD 1 0) harg
              have h3 := congrArg (fun l => l.getD 2 0) harg
              have h4 := congrArg (fun l => l.getD 3 0) harg
              have h5 := congrArg (fun l => l.getD 4 0) harg
              exact ⟨h1, h2, h3, h4, h5⟩
          subst hD'; subst hI''; subst hn'; subst hwO'; subst hxP'
          have hres0 := hres (fun j hj => by
            have hfr0 := memFrame_false_range_getD hfrOrig
              (fun j' hj' => ⟨(hxOrig j' hj').1, (hxOrig j' hj').2.1⟩) j hj
            exact ⟨hfr0.1, hfr0.2.1, by rw [hfr0.2.2]; exact (hx j hj).2.2⟩)
          simpa only [hxEq] using hres0)
        le_rfl
        (miniStateOk_returnExpr_shrink (lib := lib) (K := 15) (P := MidIfPost)
          (e := (.var 9 : MiniExpr 15)) (envOf := readEnv fp 15)
          (Δ := evalB2PreMem hIdx nIn D + (D + 1) * evalB2PadStepMem +
            (nIn + 1) * evalB2InitStepMem + (D + 1) * evalB2GateStepMem hIdx + 280)
          (args := [D, hIdx, nIn, witOff, xPtr]) (PostMem := PostMem)
          (OrigMut := Mut) (fun _ h => Or.inl h) hMutB
          (fun s ⟨_, _, _, _, hf1, hm⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hmV : (MiniExpr.var 9 : MiniExpr 15).memCost = 8 := rfl
            have hle : s.mem.length + 8 + 12 ≤ s0.mem.length + memBud := by
              have := hf1.2.2; dsimp only [memBud, evalB2FlatWitMem]; clear hThen hIf hPad; omega
            exact ⟨hf1, trivial, by rw [hmV]; exact le_trans hle hm⟩)
          (fun s s' ⟨_, _, _, _, hf1, _⟩ _ _ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            refine ⟨D, hIdx, nIn, witOff, xPtr, rfl, rfl, fun _ => ?_⟩
            change [targetVal] = _
            have hxEq : (fun k : Fin nIn => decide (s0.mem.getD (xPtr + k.1) 0 = 1)) = xBits := by
              funext k
              rw [(memFrame_false_range_getD hfrOrig
                (fun j hj => ⟨(hxOrig j hj).1, (hxOrig j hj).2.1⟩) k.1 k.2).2.2]
            dsimp only [targetVal, targetRes, pSlice, wSlice]
            rw [hxEq]))
    have hSeqR : MiniStateOk lib _ cfg dataBits witBits (MidAllocAt wiresPtr) OutPost
        (6 + (D + 1) * 55 + 6 + (7 + 9 + 6 + (nIn + 1) * 48 + 6 +
          (D + 1) * evalB2GateStepTime hIdx + 20) + 6) :=
      miniStateOk_mono
      (P := MidAllocAt wiresPtr) (P' := MidAllocAt wiresPtr)
      (Q := OutPost) (Q' := OutPost)
      (c := 6 + ((D + 1) * 55 + (6 + (7 + 9 + 6 + (nIn + 1) * 48 + 6 +
        (D + 1) * evalB2GateStepTime hIdx + 20) + 6)))
      (c' := 6 + (D + 1) * 55 + 6 + (7 + 9 + 6 + (nIn + 1) * 48 + 6 +
        (D + 1) * evalB2GateStepTime hIdx + 20) + 6)
      (fun _ h => h) (fun _ h => h)
      (by clear hSetIdx0 hPad hThen hIf hRet; omega)
      (miniStateOk_seq hSetIdx0 (miniStateOk_seq hPad (miniStateOk_seq hIf hRet)))
    rw [evalB2PostAllocProg_eq] at hSeqR
    intro code' hext'
    exact hSeqR hext'
  let postT := 6 + (D + 1) * 55 + 6 + (7 + 9 + 6 + (nIn + 1) * 48 + 6 +
    (D + 1) * evalB2GateStepTime hIdx + 20) + 6
  have hAfterAlloc : MiniStateOk lib (evalB2PostAllocProg readBEWitOff) cfg dataBits witBits
      MidAlloc OutPost postT :=
    fun {c'} he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨wiresPtr, hw1, _, hmid⟩ hcont' =>
      hRest wiresPtr hw1 he' hc' hrel' hlen' hpc' hmid hcont'
  let P0 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 15 s0 (envAt 0 0 0 0 0 0 0 0 0 0) vs cs 0 s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  have hPreSeq : MiniStateOk lib (evalB2PreludeProg readBEWitOff) cfg dataBits witBits P0 MidAlloc
      ((50 * hIdx + 120) + ((50 * hIdx + 130) + (13 + (21 + (33 + 22))))) :=
    miniStateOk_seq hCallNG (miniStateOk_seq hCallOW (miniStateOk_seq hSetGB
      (miniStateOk_seq hSetTot (miniStateOk_seq hSetOk0 hAlloc))))
  have hSeq : MiniStateOk lib
      (seqMini (evalB2PreludeProg readBEWitOff) (evalB2PostAllocProg readBEWitOff))
      cfg dataBits witBits P0 OutPost
      ((50 * hIdx + 120) + ((50 * hIdx + 130) + (13 + (21 + (33 + 22)))) + postT) :=
    miniStateOk_seq hPreSeq hAfterAlloc
  rw [evalB2FlatWitBody_eq] at hSeq
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (fun j : Fin 15 => ([D, hIdx, nIn, witOff, xPtr] : List ℕ).getD j.1 0) vs cs 0 s ∧
    s.mem.length + memBud ≤ cfg.maxMem
  have henv0 : (fun j : Fin 15 => ([D, hIdx, nIn, witOff, xPtr] : List ℕ).getD j.1 0) =
      envAt 0 0 0 0 0 0 0 0 0 0 := by funext j; fin_cases j <;> rfl
  have hmono : MiniStateOk lib (evalB2FlatWitBody readBEWitOff) cfg dataBits witBits
      PEntry OutPost (evalB2FlatWitTime D hIdx nIn) :=
    miniStateOk_mono (P := P0) (P' := PEntry) (Q := OutPost) (Q' := OutPost)
      (c := (50 * hIdx + 120) + ((50 * hIdx + 130) + (13 + (21 + (33 + 22)))) + postT)
      (c' := evalB2FlatWitTime D hIdx nIn)
      (fun s ⟨hf, hm⟩ =>
        have hlen0 : s.mem.length = s0.mem.length :=
          le_antisymm (Nat.add_zero s0.mem.length ▸ hf.2.2) hf.2.1.1
        ⟨by rw [henv0] at hf; exact hf, by rw [← hlen0]; exact hm⟩)
      (fun _ h => h)
      (evalB2_flat_total_time_le D hIdx nIn)
      hSeq
  have hmm' : ms.mem.length + memBud ≤ cfg.maxMem := hmm
  have htmEq : timeFn [D, hIdx, nIn, witOff, xPtr] = evalB2FlatWitTime D hIdx nIn := rfl
  rw [← htmEq] at hmono
  exact hmono hext hc hrel hlen hpc ⟨hfi, hmm'⟩ hcont

/-! ### `FieldOffsets`, `FieldSpecs`, and `fieldLib` -/

/-- Entry offsets of the 9 finite-field and `evalB2Flat` subroutines. -/
structure FieldOffsets where
  offGfMul : ℕ
  offXTwoPowMod : ℕ
  offIsIrred : ℕ
  offFindIrred : ℕ
  offGfPowLoop : ℕ
  offGfInv : ℕ
  offEvalGFPoly : ℕ
  offEvalDeg30 : ℕ
  offEvalB2FlatWit : ℕ

/-- Bundled `MiniSubSpec` proofs for all 9 subroutines in `FieldSubroutines` inside `lib`. -/
structure FieldSpecs (lib : List MiniInstr) (cOffs : CoreOffsets) (fOffs : FieldOffsets)
    (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) : Prop where
  specGfMul : MiniSubSpec (gfMulCode cOffs.offF2PolyMul cOffs.offF2PolyMod) lib
      fOffs.offGfMul cfg dataBits witBits
    (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
      irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
    (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
    (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
    (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))
  specXTwoPowMod : MiniSubSpec (f2XTwoPowModCode cOffs.offF2PolyMod fOffs.offGfMul) lib
      fOffs.offXTwoPowMod cfg dataBits witBits
    (fun _ args => ∃ p m e, args = [p, m, e] ∧ 1 ≤ m ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1) ∧
      2 * m + 1 < cfg.W ∧ e < 2 ^ cfg.W)
    (fun _ args _ res => ∃ p m e, args = [p, m, e] ∧ res = [f2XTwoPowMod p m e])
    (fun args => 5 + 4 + 14 * 3 + (440 + args.getD 2 0 * (args.getD 1 0 * 370 + 520) + 60))
    (fun args => 2 + 6 * 3 + (286 + (args.getD 2 0 + 1) * (args.getD 1 0 * 198 + 333)))
  specIsIrred : MiniSubSpec (isIrredF2Code fOffs.offXTwoPowMod cOffs.offF2PolyGcd) lib
      fOffs.offIsIrred cfg dataBits witBits
    (fun _ args => ∃ p m, args = [p, m] ∧ 2 * m + 3 < cfg.W ∧ p < 2 ^ cfg.W)
    (fun _ args _ res => ∃ p m, args = [p, m] ∧ res = [if isIrredF2 p m then 1 else 0])
    (fun args => 7 + 4 + 14 * 2 + isIrredMem (args.getD 1 0))
    (fun args => 2 + 6 * 2 + isIrredTime (args.getD 1 0))
  specFindIrred : MiniSubSpec (findIrredF2Code fOffs.offIsIrred) lib
      fOffs.offFindIrred cfg dataBits witBits
    (fun _ args => ∃ m, args = [m] ∧ 2 * m + 3 < cfg.W)
    (fun _ args _ res => ∃ m, args = [m] ∧ res = [findIrredF2 m])
    (fun args => 6 + 4 + 14 * 1 + findIrredMem (args.getD 0 0))
    (fun args => 2 + 6 * 1 + findIrredTime (args.getD 0 0))
  specGfPowLoop : MiniSubSpec (gfPowLoopCode fOffs.offGfMul) lib
      fOffs.offGfPowLoop cfg dataBits witBits
    (fun _ args => ∃ irred m base e acc fuel, args = [irred, m, base, e, acc, fuel] ∧
      2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ base < 2 ^ m ∧ acc < 2 ^ m ∧
      2 * m + 1 < cfg.W ∧ e < 2 ^ cfg.W ∧ fuel < 2 ^ cfg.W)
    (fun _ args _ res => ∃ irred m base e acc fuel, args = [irred, m, base, e, acc, fuel] ∧
      res = [gfPowLoop irred m base e acc fuel])
    (fun args => 7 + 4 + 14 * 6 + gfPowMem (args.getD 1 0) (args.getD 5 0))
    (fun args => 2 + 6 * 6 + gfPowTime (args.getD 1 0) (args.getD 5 0))
  specGfInv : MiniSubSpec (gfInvCode fOffs.offGfPowLoop) lib
      fOffs.offGfInv cfg dataBits witBits
    (fun _ args => ∃ irred m a, args = [irred, m, a] ∧
      2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ 2 * m + 1 < cfg.W)
    (fun _ args _ res => ∃ irred m a, args = [irred, m, a] ∧ res = [gfInv irred m a])
    (fun args => 4 + 4 + 14 * 3 + gfInvMem (args.getD 1 0))
    (fun args => 2 + 6 * 3 + gfInvTime (args.getD 1 0))
  specEvalGFPoly : MiniSubSpec (evalGFPolyMemCode fOffs.offGfMul) lib
      fOffs.offEvalGFPoly cfg dataBits witBits
    (fun m0 args => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
      2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < cfg.W ∧
      len < 2 ^ cfg.W ∧ ptr + len < 2 ^ cfg.W ∧
      (∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m))
    (fun m0 args _ res => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧ res.length = 1 ∧
      ((∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m) →
        res = [evalGFPoly irred m ((List.range len).map fun j => m0.getD (ptr + j) 0) t]))
    (fun args => 7 + 4 + 14 * 5 + evalGFPolyMem (args.getD 1 0) (args.getD 3 0))
    (fun args => 2 + 6 * 5 + evalGFPolyTime (args.getD 1 0) (args.getD 3 0))
  specEvalDeg30 : MiniSubSpec (evalDeg30AddrCode fOffs.offEvalGFPoly) lib
      fOffs.offEvalDeg30 cfg dataBits witBits
    (fun _ args => ∃ irredQ logQ polyCode rowVal, args = [irredQ, logQ, polyCode, rowVal] ∧
      2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ rowVal < 2 ^ logQ ∧
      2 * logQ + 1 < cfg.W ∧ polyCode < 2 ^ cfg.W)
    (fun _ args _ res => ∃ irredQ logQ polyCode rowVal, args = [irredQ, logQ, polyCode, rowVal] ∧
      res = [evalDeg30Addr irredQ logQ polyCode rowVal])
    (fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
    (fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0))
  specEvalB2FlatWit : MiniSubSpec (evalB2FlatWitCode cOffs.offReadBEWit) lib
      fOffs.offEvalB2FlatWit cfg dataBits witBits
    (fun m0 args => ∃ D hIdx nIn witOff xPtr, args = [D, hIdx, nIn, witOff, xPtr] ∧
      2 ^ hIdx < 2 ^ cfg.W ∧ 2 * hIdx + 2 ^ hIdx * (2 * hIdx + 4) < 2 ^ cfg.W ∧
      2 + nIn + 2 ^ hIdx < 2 ^ cfg.W ∧ D < 2 ^ cfg.W ∧ 2 + nIn + D < 2 ^ cfg.W ∧
      witOff + D < 2 ^ cfg.W ∧ witOff + 2 * hIdx < 2 ^ cfg.W ∧ xPtr + nIn < 2 ^ cfg.W ∧
      ∀ j, j < nIn → xPtr + j < m0.length ∧ xPtr + j ≠ cfg.M ∧ m0.getD (xPtr + j) 0 < 2)
    (fun m0 args _ res => ∃ D hIdx nIn witOff xPtr, args = [D, hIdx, nIn, witOff, xPtr] ∧
      res.length = 1 ∧
      ((∀ j, j < nIn → xPtr + j < m0.length ∧ xPtr + j ≠ cfg.M ∧ m0.getD (xPtr + j) 0 < 2) →
        res = [if evalB2Flat D hIdx nIn
          (fun i => if witOff + i < cfg.wLen then witBits (witOff + i) else false)
          (fun k => decide (m0.getD (xPtr + k.1) 0 = 1)) then 1 else 0]))
    (fun args => 15 + 4 + 14 * 5 +
      evalB2FlatWitMem (args.getD 0 0) (args.getD 1 0) (args.getD 2 0))
    (fun args => 2 + 6 * 5 +
      evalB2FlatWitTime (args.getD 0 0) (args.getD 1 0) (args.getD 2 0))

theorem fieldSpecs_mono_lib {lib1 lib2 : List MiniInstr} {cOffs : CoreOffsets}
    {fOffs : FieldOffsets} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hext : CodeExtends lib1 lib2)
    (h : FieldSpecs lib1 cOffs fOffs cfg dataBits witBits) :
    FieldSpecs lib2 cOffs fOffs cfg dataBits witBits :=
  ⟨miniSubSpec_mono_lib hext h.specGfMul,
   miniSubSpec_mono_lib hext h.specXTwoPowMod,
   miniSubSpec_mono_lib hext h.specIsIrred,
   miniSubSpec_mono_lib hext h.specFindIrred,
   miniSubSpec_mono_lib hext h.specGfPowLoop,
   miniSubSpec_mono_lib hext h.specGfInv,
   miniSubSpec_mono_lib hext h.specEvalGFPoly,
   miniSubSpec_mono_lib hext h.specEvalDeg30,
   miniSubSpec_mono_lib hext h.specEvalB2FlatWit⟩

def fieldLib1 : List MiniInstr :=
  appendSubLib coreLib (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod)
def fieldLib2 : List MiniInstr :=
  appendSubLib fieldLib1 (f2XTwoPowModCode coreOffs.offF2PolyMod coreLib.length)
def fieldLib3 : List MiniInstr :=
  appendSubLib fieldLib2 (isIrredF2Code fieldLib1.length coreOffs.offF2PolyGcd)
def fieldLib4 : List MiniInstr := appendSubLib fieldLib3 (findIrredF2Code fieldLib2.length)
def fieldLib5 : List MiniInstr := appendSubLib fieldLib4 (gfPowLoopCode coreLib.length)
def fieldLib6 : List MiniInstr := appendSubLib fieldLib5 (gfInvCode fieldLib4.length)
def fieldLib7 : List MiniInstr := appendSubLib fieldLib6 (evalGFPolyMemCode coreLib.length)
def fieldLib8 : List MiniInstr := appendSubLib fieldLib7 (evalDeg30AddrCode fieldLib6.length)
def fieldLib : List MiniInstr := appendSubLib fieldLib8 (evalB2FlatWitCode coreOffs.offReadBEWit)

def fieldOffs : FieldOffsets where
  offGfMul := coreLib.length
  offXTwoPowMod := fieldLib1.length
  offIsIrred := fieldLib2.length
  offFindIrred := fieldLib3.length
  offGfPowLoop := fieldLib4.length
  offGfInv := fieldLib5.length
  offEvalGFPoly := fieldLib6.length
  offEvalDeg30 := fieldLib7.length
  offEvalB2FlatWit := fieldLib8.length

theorem codeExtends_coreLib_fieldLib : CodeExtends coreLib fieldLib := by
  have he1 : CodeExtends coreLib fieldLib1 := codeExtends_appendSubLib _ _
  have he2 : CodeExtends fieldLib1 fieldLib2 := codeExtends_appendSubLib _ _
  have he3 : CodeExtends fieldLib2 fieldLib3 := codeExtends_appendSubLib _ _
  have he4 : CodeExtends fieldLib3 fieldLib4 := codeExtends_appendSubLib _ _
  have he5 : CodeExtends fieldLib4 fieldLib5 := codeExtends_appendSubLib _ _
  have he6 : CodeExtends fieldLib5 fieldLib6 := codeExtends_appendSubLib _ _
  have he7 : CodeExtends fieldLib6 fieldLib7 := codeExtends_appendSubLib _ _
  have he8 : CodeExtends fieldLib7 fieldLib8 := codeExtends_appendSubLib _ _
  have he9 : CodeExtends fieldLib8 fieldLib := codeExtends_appendSubLib _ _
  exact codeExtends_trans he1 (codeExtends_trans he2 (codeExtends_trans he3 (codeExtends_trans he4
    (codeExtends_trans he5 (codeExtends_trans he6 (codeExtends_trans he7
      (codeExtends_trans he8 he9)))))))

theorem fieldSpecs_fieldLib (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) :
    FieldSpecs fieldLib coreOffs fieldOffs cfg dataBits witBits := by
  have he12 : CodeExtends fieldLib1 fieldLib2 := codeExtends_appendSubLib _ _
  have he23 : CodeExtends fieldLib2 fieldLib3 := codeExtends_appendSubLib _ _
  have he34 : CodeExtends fieldLib3 fieldLib4 := codeExtends_appendSubLib _ _
  have he45 : CodeExtends fieldLib4 fieldLib5 := codeExtends_appendSubLib _ _
  have he56 : CodeExtends fieldLib5 fieldLib6 := codeExtends_appendSubLib _ _
  have he67 : CodeExtends fieldLib6 fieldLib7 := codeExtends_appendSubLib _ _
  have he78 : CodeExtends fieldLib7 fieldLib8 := codeExtends_appendSubLib _ _
  have he89 : CodeExtends fieldLib8 fieldLib := codeExtends_appendSubLib _ _
  have he79 : CodeExtends fieldLib7 fieldLib := codeExtends_trans he78 he89
  have he69 : CodeExtends fieldLib6 fieldLib := codeExtends_trans he67 he79
  have he59 : CodeExtends fieldLib5 fieldLib := codeExtends_trans he56 he69
  have he49 : CodeExtends fieldLib4 fieldLib := codeExtends_trans he45 he59
  have he39 : CodeExtends fieldLib3 fieldLib := codeExtends_trans he34 he49
  have he29 : CodeExtends fieldLib2 fieldLib := codeExtends_trans he23 he39
  have he19 : CodeExtends fieldLib1 fieldLib := codeExtends_trans he12 he29
  have hCore1 := coreSpecs_mono_lib
    (codeExtends_appendSubLib coreLib (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod))
    (coreSpecs_coreLib cfg dataBits witBits)
  have hCore2 := coreSpecs_mono_lib he12 hCore1
  have hCore3 := coreSpecs_mono_lib he23 hCore2
  have hCore := coreSpecs_mono_lib codeExtends_coreLib_fieldLib
    (coreSpecs_coreLib cfg dataBits witBits)
  let gfMulPre : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
      irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W
  let gfMulPost : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b]
  let gfMulMem : List ℕ → ℕ := fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360)
  let gfMulTime : List ℕ → ℕ := fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)
  have s9Lib1 : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) fieldLib1
      coreLib.length cfg dataBits witBits gfMulPre gfMulPost gfMulMem gfMulTime :=
    miniSubSpec_appendSubLib (lib := coreLib)
      (sub := gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod)
      gfMulPre gfMulPost gfMulMem gfMulTime
      (fun Mut args vs r cs => gfMul_execOk hCore1 Mut args vs r cs)
  have s9Lib2 := miniSubSpec_mono_lib he12 s9Lib1
  have s9 := miniSubSpec_mono_lib he19 s9Lib1
  let xTwoPre : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ p m e, args = [p, m, e] ∧ 1 ≤ m ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1) ∧
      2 * m + 1 < cfg.W ∧ e < 2 ^ cfg.W
  let xTwoPost : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ p m e, args = [p, m, e] ∧ res = [f2XTwoPowMod p m e]
  let xTwoMem : List ℕ → ℕ :=
    fun args => 5 + 4 + 14 * 3 + (440 + args.getD 2 0 * (args.getD 1 0 * 370 + 520) + 60)
  let xTwoTime : List ℕ → ℕ :=
    fun args => 2 + 6 * 3 + (286 + (args.getD 2 0 + 1) * (args.getD 1 0 * 198 + 333))
  have s10Lib2 : MiniSubSpec (f2XTwoPowModCode coreOffs.offF2PolyMod coreLib.length) fieldLib2
      fieldLib1.length cfg dataBits witBits xTwoPre xTwoPost xTwoMem xTwoTime :=
    miniSubSpec_appendSubLib (lib := fieldLib1)
      (sub := f2XTwoPowModCode coreOffs.offF2PolyMod coreLib.length)
      xTwoPre xTwoPost xTwoMem xTwoTime
      (fun Mut args vs r cs => f2XTwoPowMod_execOk hCore2 s9Lib2 Mut args vs r cs)
  have s10Lib3 := miniSubSpec_mono_lib he23 s10Lib2
  have s10 := miniSubSpec_mono_lib he29 s10Lib2
  let isIrPre : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ p m, args = [p, m] ∧ 2 * m + 3 < cfg.W ∧ p < 2 ^ cfg.W
  let isIrPost : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ p m, args = [p, m] ∧ res = [if isIrredF2 p m then 1 else 0]
  let isIrMem : List ℕ → ℕ := fun args => 7 + 4 + 14 * 2 + isIrredMem (args.getD 1 0)
  let isIrTime : List ℕ → ℕ := fun args => 2 + 6 * 2 + isIrredTime (args.getD 1 0)
  have s11Lib3 : MiniSubSpec (isIrredF2Code fieldLib1.length coreOffs.offF2PolyGcd) fieldLib3
      fieldLib2.length cfg dataBits witBits isIrPre isIrPost isIrMem isIrTime :=
    miniSubSpec_appendSubLib (lib := fieldLib2)
      (sub := isIrredF2Code fieldLib1.length coreOffs.offF2PolyGcd)
      isIrPre isIrPost isIrMem isIrTime
      (fun Mut args vs r cs => isIrredF2_execOk hCore3 s10Lib3 Mut args vs r cs)
  have s11Lib4 := miniSubSpec_mono_lib he34 s11Lib3
  have s11 := miniSubSpec_mono_lib he39 s11Lib3
  let powPre : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ irred m base e acc fuel, args = [irred, m, base, e, acc, fuel] ∧
      2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ base < 2 ^ m ∧ acc < 2 ^ m ∧
      2 * m + 1 < cfg.W ∧ e < 2 ^ cfg.W ∧ fuel < 2 ^ cfg.W
  let powPost : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ irred m base e acc fuel, args = [irred, m, base, e, acc, fuel] ∧
      res = [gfPowLoop irred m base e acc fuel]
  let powMem : List ℕ → ℕ :=
    fun args => 7 + 4 + 14 * 6 + gfPowMem (args.getD 1 0) (args.getD 5 0)
  let powTime : List ℕ → ℕ :=
    fun args => 2 + 6 * 6 + gfPowTime (args.getD 1 0) (args.getD 5 0)
  have s13Lib5 : MiniSubSpec (gfPowLoopCode coreLib.length) fieldLib5
      fieldLib4.length cfg dataBits witBits powPre powPost powMem powTime :=
    miniSubSpec_appendSubLib (lib := fieldLib4)
      (sub := gfPowLoopCode coreLib.length) powPre powPost powMem powTime
      (fun Mut args vs r cs =>
        gfPowLoop_execOk (miniSubSpec_mono_lib (codeExtends_trans he12
          (codeExtends_trans he23 (codeExtends_trans he34 he45))) s9Lib1) Mut args vs r cs)
  have s13Lib6 := miniSubSpec_mono_lib he56 s13Lib5
  have s13 := miniSubSpec_mono_lib he59 s13Lib5
  let polyPre : List ℕ → List ℕ → Prop := fun m0 args =>
    ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
      2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < cfg.W ∧
      len < 2 ^ cfg.W ∧ ptr + len < 2 ^ cfg.W ∧
      (∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m)
  let polyPost : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun m0 args _ res =>
    ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧ res.length = 1 ∧
      ((∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m) →
        res = [evalGFPoly irred m ((List.range len).map fun j => m0.getD (ptr + j) 0) t])
  let polyMem : List ℕ → ℕ :=
    fun args => 7 + 4 + 14 * 5 + evalGFPolyMem (args.getD 1 0) (args.getD 3 0)
  let polyTime : List ℕ → ℕ :=
    fun args => 2 + 6 * 5 + evalGFPolyTime (args.getD 1 0) (args.getD 3 0)
  have s15Lib7 : MiniSubSpec (evalGFPolyMemCode coreLib.length) fieldLib7
      fieldLib6.length cfg dataBits witBits polyPre polyPost polyMem polyTime :=
    miniSubSpec_appendSubLib (lib := fieldLib6)
      (sub := evalGFPolyMemCode coreLib.length) polyPre polyPost polyMem polyTime
      (fun Mut args vs r cs =>
        evalGFPolyMem_execOk (miniSubSpec_mono_lib (codeExtends_trans he12
          (codeExtends_trans he23 (codeExtends_trans he34
            (codeExtends_trans he45 (codeExtends_trans he56 he67))))) s9Lib1) Mut args vs r cs)
  have s15Lib8 := miniSubSpec_mono_lib he78 s15Lib7
  have s15 := miniSubSpec_mono_lib he79 s15Lib7
  refine ⟨s9, s10, s11,
    miniSubSpec_mono_lib he49
      (miniSubSpec_appendSubLib (lib := fieldLib3) (sub := findIrredF2Code fieldLib2.length)
        _ _ _ _ (fun Mut args vs r cs => findIrredF2_execOk s11Lib4 Mut args vs r cs)),
    s13,
    miniSubSpec_mono_lib he69
      (miniSubSpec_appendSubLib (lib := fieldLib5) (sub := gfInvCode fieldLib4.length)
        _ _ _ _ (fun Mut args vs r cs => gfInv_execOk s13Lib6 Mut args vs r cs)),
    s15,
    miniSubSpec_mono_lib he89
      (miniSubSpec_appendSubLib (lib := fieldLib7) (sub := evalDeg30AddrCode fieldLib6.length)
        _ _ _ _ (fun Mut args vs r cs => evalDeg30Addr_execOk s15Lib8 Mut args vs r cs)),
    miniSubSpec_appendSubLib (lib := fieldLib8) (sub := evalB2FlatWitCode coreOffs.offReadBEWit)
      _ _ _ _ (fun Mut args vs r cs =>
        evalB2FlatWit_execOk hCore.specReadBEWit Mut args vs r cs)⟩

end FieldOps

end Superlinear.ComputationBridge.FieldSubroutines
