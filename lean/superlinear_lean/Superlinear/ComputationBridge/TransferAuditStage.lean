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
# Verified `MiniVM` subroutines for stage and full audit (`tvStageCode`, `tvAuditCode`)

* Memory-frame and `TblFresh` preservation helpers.
* Multi-value `MiniVM` call/return combinators (`tvASCallSet4Prog`, `tvASReturn4Prog`).
* Arithmetic cursor and width bounds under `TVAuditWidth` and `tvValid`.
* Pure semantics of `tvEntryStep`, `tvStageStep`, `tvStageRes`, and `tvAudit`, including
  `tvAudit_storedShape` and `tvAudit_cursor_le`.
* `tvStageCode`: loops over `e < tblEntries`, calls `entryOff` when `ok ≠ 0`, stores
  `(patPtr, patLen)` into fresh `offArr` / `lenArr`, and returns `[ok, cur, offArr, lenArr]`.
* `tvAuditCode`: allocates a shared zero array `Z` and `tbls` of `2 * (stop + 1)` words initialized
  to `(Z, Z)`, loops over `j ≤ stop`, calls `stageOff` when `ok ≠ 0`, stores `(offArr, lenArr)` at
  `tbls[2*j..2*j+1]`, allocates `[ok, cur, tbls]`, and returns `[outPtr]`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.TransferAudit

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines
open Superlinear.ComputationBridge.TransferSpec Superlinear.ComputationBridge.TransferSetup
open Superlinear.ComputationBridge.TransferCert

/-! ## Memory-frame and freshness helpers -/

section FrameHelpers

private theorem tvAS_binAdd : isMiniBinOp .add := Or.inl rfl
private theorem tvAS_binMul : isMiniBinOp .mul := Or.inr (Or.inr (Or.inl rfl))
private theorem tvAS_binLt : isMiniBinOp .lt :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl rfl))))))))))

private theorem tvAS_getD_of_frame {M : ℕ} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    (hfr : MemFrame M Mut s1 s2) {a : ℕ} (hlt : a < s1.mem.length)
    (hnm : ¬ Mut a) (hne : a ≠ M) : s2.mem.getD a 0 = s1.mem.getD a 0 := by
  rw [List.getD_eq_getElem?_getD, hfr.2 a hlt hnm hne, ← List.getD_eq_getElem?_getD]

private theorem tvAS_memFrame_mono {M : ℕ} {P Q : ℕ → Prop} {s1 s2 : MiniState}
    (hfr : MemFrame M P s1 s2) (hPQ : ∀ a, P a → Q a) : MemFrame M Q s1 s2 :=
  ⟨hfr.1, fun a ha hq hne => hfr.2 a ha (fun hp => hq (hPQ a hp)) hne⟩

private theorem tvAS_memFrame_of_alloc {M fp K : ℕ} {orig s0 s : MiniState}
    (hfp : orig.mem.length + 2 = fp) (hfr0 : MemFrame M (fun _ => False) orig s0)
    (hfr : MemFrame M (fun a => fp ≤ a ∧ a < fp + K) s0 s) :
    MemFrame M (fun a => orig.mem.length ≤ a) orig s :=
  memFrame_trans (tvAS_memFrame_mono hfr0 (fun _ h => h.elim))
    (tvAS_memFrame_mono hfr (fun _ ha => by omega)) (fun _ _ h => h)

private theorem tvAS_len_le_of_pres {M addr : ℕ} {s1 s2 : MiniState}
    (hM : M < s1.mem.length) (hpres : ∀ idx, idx < s1.mem.length → idx ≠ addr → idx ≠ M →
      s2.mem[idx]? = s1.mem[idx]?)
    (hval : ∃ v, s2.mem[addr]? = some v) (hM2 : M < s2.mem.length) :
    s1.mem.length ≤ s2.mem.length := by
  rcases hval with ⟨v, hv⟩
  set last := s1.mem.length - 1
  by_cases ha : last = addr
  · have := getElem?_some_lt hv; omega
  · by_cases hm : last = M
    · omega
    · have h1 := hpres last (by omega) ha hm
      have h2 : s1.mem[last]? = some (s1.mem[last]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      have := getElem?_some_lt (h1.trans h2); omega

private theorem tvAS_alloc_end_le {mem : List ℕ} {ptr n : ℕ} (hn : 0 < n)
    (hz : ∀ j, j < n → mem[ptr + j]? = some 0) : ptr + n ≤ mem.length := by
  have := getElem?_some_lt (hz (n - 1) (by omega))
  omega

private theorem tvAS_t5Op_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {opPtr : ℕ} {op : T5StageOp} (hfr : MemFrame cfg.M Mut s1 s2)
    (hdisj : ∀ a, a < s1.mem.length → ¬ Mut a) (hm : T5OpMemOk cfg s1.mem opPtr op) :
    T5OpMemOk cfg s2.mem opPtr op := by
  have heq : ∀ a, a < s1.mem.length → a ≠ cfg.M → s2.mem.getD a 0 = s1.mem.getD a 0 :=
    fun a ha hM => tvAS_getD_of_frame hfr ha (hdisj a ha) hM
  rcases hm with ⟨h4l, h4W, hu, htag⟩
  have g0 : s2.mem.getD opPtr 0 = s1.mem.getD opPtr 0 :=
    heq _ (by omega) (by simpa using (hu 0 (by omega)).1)
  have g1 : s2.mem.getD (opPtr + 1) 0 = s1.mem.getD (opPtr + 1) 0 :=
    heq _ (by omega) (hu 1 (by omega)).1
  have g2 : s2.mem.getD (opPtr + 2) 0 = s1.mem.getD (opPtr + 2) 0 :=
    heq _ (by omega) (hu 2 (by omega)).1
  have g3 : s2.mem.getD (opPtr + 3) 0 = s1.mem.getD (opPtr + 3) 0 :=
    heq _ (by omega) (hu 3 (by omega)).1
  refine ⟨lt_of_lt_of_le h4l hfr.1, h4W, fun u hlu => ?_, ?_⟩
  · exact ⟨(hu u hlu).1, by rw [heq _ (by omega) (hu u hlu).1]; exact (hu u hlu).2⟩
  · cases op with
    | rebind _ _ =>
      rcases htag with ⟨c0, c1, c3, c3W, c2W, hall⟩
      refine ⟨g0.trans c0, g1.trans c1, g3.trans c3, g3.symm ▸ c3W, g2.symm ▸ c2W, fun u hlu => ?_⟩
      obtain ⟨ul, un, uv, uW⟩ := hall u hlu
      rw [g2]
      exact ⟨lt_of_lt_of_le ul hfr.1, un, (heq _ ul un).trans uv, uW⟩
    | _ =>
      dsimp only at htag ⊢
      rwa [g0, g1, g2, g3]

private theorem tvAS_t5Ops_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {opsPtr : ℕ} {ops : List T5StageOp} (hfr : MemFrame cfg.M Mut s1 s2)
    (hdisj : ∀ a, a < s1.mem.length → ¬ Mut a) (hm : T5OpsMemOk cfg s1.mem opsPtr ops) :
    T5OpsMemOk cfg s2.mem opsPtr ops :=
  ⟨hm.1, hm.2.1, fun j hj => tvAS_t5Op_frame hfr hdisj (hm.2.2 j hj)⟩

private theorem tvAS_storedTbls_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {tblsPtr n entries : ℕ} {tbls : Array (Array (Array Bool))}
    (hfr : MemFrame cfg.M Mut s1 s2) (hdisj : ∀ a, a < s1.mem.length → ¬ Mut a)
    (hm : StoredTblsMemOk cfg s1.mem tblsPtr n entries tbls) :
    StoredTblsMemOk cfg s2.mem tblsPtr n entries tbls := by
  refine ⟨hm.1, fun j hj => ?_⟩
  obtain ⟨hlt, hne0, hne1, htbl⟩ := hm.2 j hj
  have g0 := tvAS_getD_of_frame hfr (a := tblsPtr + 2 * j) (by omega) (hdisj _ (by omega)) hne0
  have g1 := tvAS_getD_of_frame hfr hlt (hdisj _ hlt) hne1
  refine ⟨lt_of_lt_of_le hlt hfr.1, hne0, hne1, ?_⟩
  rw [g0, g1]
  exact tblMemOk_frame hfr hdisj htbl

private theorem tvAS_storedTbls_take {cfg : MiniCfg} {mem : List ℕ}
    {tblsPtr k n entries : ℕ} {tbls : Array (Array (Array Bool))}
    (hkn : k ≤ n) (hm : StoredTblsMemOk cfg mem tblsPtr n entries tbls) :
    StoredTblsMemOk cfg mem tblsPtr k entries tbls :=
  ⟨by have := hm.1; omega, fun j hj => hm.2 j (lt_of_lt_of_le hj hkn)⟩

private theorem tvAS_tblFresh_mono {lo1 lo2 : ℕ} {mem : List ℕ}
    {offPtr lenPtr entries : ℕ} {tbl : Array (Array Bool)}
    (h : lo1 ≤ lo2) (hf : TblFresh lo2 mem offPtr lenPtr entries tbl) :
    TblFresh lo1 mem offPtr lenPtr entries tbl :=
  ⟨le_trans h hf.1, le_trans h hf.2.1, fun e he hs => le_trans h (hf.2.2 e he hs)⟩

private theorem tvAS_tblMemOk_of_disj {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {lo offPtr lenPtr entries : ℕ} {tbl : Array (Array Bool)}
    (hfr : MemFrame cfg.M Mut s1 s2) (hMut : ∀ a, Mut a → a < lo)
    (hm : TblMemOk cfg s1.mem offPtr lenPtr entries tbl)
    (hf : TblFresh lo s1.mem offPtr lenPtr entries tbl) :
    TblMemOk cfg s2.mem offPtr lenPtr entries tbl ∧
      TblFresh lo s2.mem offPtr lenPtr entries tbl := by
  have heq : ∀ a, lo ≤ a → a < s1.mem.length → a ≠ cfg.M →
      s2.mem.getD a 0 = s1.mem.getD a 0 :=
    fun a hlo hlt hM => tvAS_getD_of_frame hfr hlt (fun h => by have := hMut a h; omega) hM
  rcases hm with ⟨hoW, hlW, hent, hpat⟩
  have hgo : ∀ e, e < entries → s2.mem.getD (offPtr + e) 0 = s1.mem.getD (offPtr + e) 0 :=
    fun e he => heq _ (by have := hf.1; omega) (hent e he).1 (hent e he).2.1
  refine ⟨⟨hoW, hlW, fun e he => ?_, fun e he p hp => ?_⟩,
    hf.1, hf.2.1, fun e he hs => by rw [hgo e he]; exact hf.2.2 e he hs⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hent e he
    refine ⟨lt_of_lt_of_le h1 hfr.1, h2, lt_of_lt_of_le h3 hfr.1, h4, ?_, ?_⟩
    · rw [heq _ (by have := hf.2.1; omega) h3 h4]; exact h5
    · rw [hgo e he]; exact h6
  · have hp0 := hpat e he p hp
    dsimp only at hp0 ⊢
    rw [hgo e he]
    have hlo : lo ≤ s1.mem.getD (offPtr + e) 0 := hf.2.2 e he (by omega)
    exact ⟨lt_of_lt_of_le hp0.1 hfr.1, hp0.2.1, (heq _ (by omega) hp0.1 hp0.2.1).trans hp0.2.2⟩

private theorem tvAS_tblMemOk_of_range_disj {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {Z entries : ℕ} (hfr : MemFrame cfg.M Mut s1 s2)
    (hMut : ∀ a, Mut a → ¬ (Z ≤ a ∧ a < Z + entries))
    (hm : TblMemOk cfg s1.mem Z Z entries #[]) :
    TblMemOk cfg s2.mem Z Z entries #[] := by
  rcases hm with ⟨hW, _, hent, _⟩
  refine ⟨hW, hW, fun e he => ?_, fun _ _ _ hp => by simp at hp⟩
  obtain ⟨h1, h2, _, _, h5, h6⟩ := hent e he
  have hnm : ¬ Mut (Z + e) := fun h => hMut _ h ⟨by omega, by omega⟩
  have hg := tvAS_getD_of_frame hfr h1 hnm h2
  exact ⟨lt_of_lt_of_le h1 hfr.1, h2, lt_of_lt_of_le h1 hfr.1, h2, hg.trans h5, hg.symm ▸ h6⟩

private theorem tvAS_tblMemOk_zero {cfg : MiniCfg} {mem : List ℕ} {offPtr lenPtr entries : ℕ}
    (hW : 0 < 2 ^ cfg.W) (hoW : offPtr + entries < 2 ^ cfg.W) (hlW : lenPtr + entries < 2 ^ cfg.W)
    (ho : ∀ e, e < entries → offPtr + e ≠ cfg.M ∧ mem[offPtr + e]? = some 0)
    (hl : ∀ e, e < entries → lenPtr + e ≠ cfg.M ∧ mem[lenPtr + e]? = some 0) :
    TblMemOk cfg mem offPtr lenPtr entries #[] := by
  refine ⟨hoW, hlW, fun e he => ?_, fun _ _ _ hp => by simp at hp⟩
  obtain ⟨hneO, hgetO⟩ := ho e he
  obtain ⟨hneL, hgetL⟩ := hl e he
  rw [getElem?_some_getD hgetO, getElem?_some_getD hgetL]
  exact ⟨getElem?_some_lt hgetO, hneO, getElem?_some_lt hgetL, hneL, rfl, hW⟩

private theorem tvAS_entryPre_frameFalse {cfg : MiniCfg} {dataBits : ℕ → Bool}
    {m0 m1 : MiniState} {a : List ℕ} (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : TVEntryPre cfg dataBits m0.mem a) : TVEntryPre cfg dataBits m1.mem a := by
  rcases hp with ⟨P, jj, tp, e, cur, op, rfl, hP, hv, hj, he, hpv, ⟨st, hst, hsh⟩, hop, hcur⟩
  exact ⟨P, jj, tp, e, cur, op, rfl, tvParamsMemOk_frameFalse hfr hP, hv, hj, he, hpv,
    ⟨st, storedTblsMemOk_frameFalse hfr hst, hsh⟩, tvAS_t5Op_frame hfr (fun _ _ h => h) hop, hcur⟩

private theorem tvAS_entryPost_frame {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {m0 m1 m2 : MiniState} {a res : List ℕ} (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : TVEntryPost cfg dataBits witBits m1.mem a m2.mem res) :
    TVEntryPost cfg dataBits witBits m0.mem a m2.mem res := by
  rcases hp with ⟨P, jj, tp, e, cur, op, rfl, hall⟩
  refine ⟨P, jj, tp, e, cur, op, rfl, fun st hst hsh => ?_⟩
  obtain ⟨pp, pl, hres, hcur, hpW, hnone, hsome⟩ := hall st (storedTblsMemOk_frameFalse h01 hst) hsh
  exact ⟨pp, pl, hres, hcur, hpW, hnone, fun arr harr =>
    ⟨le_trans h01.1 (hsome arr harr).1, (hsome arr harr).2⟩⟩

private theorem tvAS_entryPost_set {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {fp K : ℕ} {m0 m1 m2 : MiniState} {a res : List ℕ} (hfp : fp + K ≤ m0.mem.length)
    (h12 : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : TVEntryPost cfg dataBits witBits m0.mem a m1.mem res) :
    TVEntryPost cfg dataBits witBits m0.mem a m2.mem res := by
  rcases hp with ⟨P, jj, tp, e, cur, op, rfl, hall⟩
  refine ⟨P, jj, tp, e, cur, op, rfl, fun st hst hsh => ?_⟩
  obtain ⟨pp, pl, hres, hcur, hpW, hnone, hsome⟩ := hall st hst hsh
  refine ⟨pp, pl, hres, hcur, hpW, hnone, fun arr harr => ?_⟩
  obtain ⟨hge, hlen, hbits⟩ := hsome arr harr
  refine ⟨hge, hlen, fun i hi => ?_⟩
  obtain ⟨ilt, ine, iv⟩ := hbits i hi
  exact ⟨lt_of_lt_of_le ilt h12.1, ine,
    (tvAS_getD_of_frame h12 ilt (fun h => by omega) ine).trans iv⟩

private theorem tvAS_entryPost_congr {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {m0 m' res : List ℕ} {P jj tp e cur op : ℕ}
    {s1 s2 : Array (Array (Array Bool))}
    (hp : TVEntryPost cfg dataBits witBits m0 [P, jj, tp, e, cur, op] m' res)
    (hs1 : StoredTblsMemOk cfg m0 tp jj (tvParams cfg.M).tblEntries s1)
    (hsh1 : TVStoredShape cfg dataBits jj s1)
    (hs2 : StoredTblsMemOk cfg m0 tp jj (tvParams cfg.M).tblEntries s2)
    (hsh2 : TVStoredShape cfg dataBits jj s2) :
    tvEntryRes cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) (tvParams cfg.M) jj s2 e cur =
    tvEntryRes cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits)
      (tvParams cfg.M) jj s1 e cur := by
  rcases hp with ⟨_, _, _, _, _, _, hargs, hall⟩
  cases hargs
  obtain ⟨pp1, pl1, hr1, _, _, _, hm1⟩ := hall s1 hs1 hsh1
  obtain ⟨pp2, pl2, hr2, _, _, _, hm2⟩ := hall s2 hs2 hsh2
  set r1 := tvEntryRes cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits)
    (tvParams cfg.M) jj s1 e cur
  set r2 := tvEntryRes cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits)
    (tvParams cfg.M) jj s2 e cur
  have heq := hr2.symm.trans hr1
  have h1 : r2.1 = r1.1 := by
    cases a : r2.1 <;> cases b : r1.1 <;> simp [a, b] at heq ⊢
  have h2 : r2.2.1 = r1.2.1 := by simp only [List.cons.injEq] at heq; exact heq.2.1
  have hpp : pp2 = pp1 := by simp only [List.cons.injEq] at heq; exact heq.2.2.1
  have hpl : pl2 = pl1 := by simp only [List.cons.injEq] at heq; exact heq.2.2.2.1
  have h3 : r2.2.2 = r1.2.2 := by
    cases ha : r2.2.2 with
    | none =>
      have hgt : (tvCmn cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) jj e).length > 30 := by
        simp only [r2, tvEntryRes] at ha; split_ifs at ha with hc; exact hc
      simp only [r1, tvEntryRes, hgt, ↓reduceIte]
    | some a2 =>
      have hle : ¬ (tvCmn cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) jj e).length > 30 := by
        simp only [r2, tvEntryRes] at ha; split_ifs at ha with hc; exact hc
      cases hb : r1.2.2 with
      | none => simp only [r1, tvEntryRes, hle, ↓reduceIte] at hb; cases hb
      | some a1 =>
        congr 1
        obtain ⟨_, hsl2, hbt2⟩ := hm2 a2 ha
        obtain ⟨_, hsl1, hbt1⟩ := hm1 a1 hb
        have hsz : a2.size = a1.size := by omega
        refine Array.ext hsz fun i hi2 hi1 => ?_
        have e2 := (hbt2 i hi2).2.2
        have e1 := (hbt1 i hi1).2.2
        rw [hpp, e1] at e2
        simp only [Array.getD, hi2, hi1, ↓reduceDIte] at e2
        cases x : a2[i] <;> cases y : a1[i] <;> simp [x, y] at e2 ⊢
  rcases r1 with ⟨_, _, _⟩; rcases r2 with ⟨_, _, _⟩
  dsimp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl

private theorem tvAS_stagePre_frameFalse {cfg : MiniCfg} {dataBits : ℕ → Bool}
    {m0 m1 : MiniState} {a : List ℕ} (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : TVStagePre cfg dataBits m0.mem a) : TVStagePre cfg dataBits m1.mem a := by
  rcases hp with ⟨P, j, tp, cur, ops, rfl, hP, hv, hj, hpv, ⟨st, hst, hsh⟩, hops, hcur⟩
  exact ⟨P, j, tp, cur, ops, rfl, tvParamsMemOk_frameFalse hfr hP, hv, hj, hpv,
    ⟨st, storedTblsMemOk_frameFalse hfr hst, hsh⟩, tvAS_t5Ops_frame hfr (fun _ _ h => h) hops, hcur⟩

private theorem tvAS_stagePost_frame {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {m0 m1 m2 : MiniState} {a res : List ℕ} (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : TVStagePost cfg dataBits witBits m1.mem a m2.mem res) :
    TVStagePost cfg dataBits witBits m0.mem a m2.mem res := by
  rcases hp with ⟨P, j, tp, cur, ops, rfl, hall⟩
  refine ⟨P, j, tp, cur, ops, rfl, fun st hst hsh => ?_⟩
  obtain ⟨oa, la, hres, hcur, htbl, hfr⟩ := hall st (storedTblsMemOk_frameFalse h01 hst) hsh
  exact ⟨oa, la, hres, hcur, htbl, tvAS_tblFresh_mono h01.1 hfr⟩

private theorem tvAS_stagePost_set {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {fp K : ℕ} {m0 m1 m2 : MiniState} {a res : List ℕ} (hfp : fp + K ≤ m0.mem.length)
    (h12 : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : TVStagePost cfg dataBits witBits m0.mem a m1.mem res) :
    TVStagePost cfg dataBits witBits m0.mem a m2.mem res := by
  rcases hp with ⟨P, j, tp, cur, ops, rfl, hall⟩
  refine ⟨P, j, tp, cur, ops, rfl, fun st hst hsh => ?_⟩
  obtain ⟨oa, la, hres, hcur, htbl, hfr⟩ := hall st hst hsh
  obtain ⟨ht2, hf2⟩ := tvAS_tblMemOk_of_disj h12 (fun _ hx => by omega) htbl hfr
  exact ⟨oa, la, hres, hcur, ht2, hf2⟩

end FrameHelpers

/-! ## Multi-value `MiniVM` call and return combinators -/

section Combinators

private theorem tvAS_pushBelow {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K Δ : ℕ} {s0 : MiniState} {env : Fin K → ℕ}
    {vs cs : List ℕ} (i : Fin K) {P : MiniState → Prop}
    (hP : ∀ s, P s → FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s ∧
      s.mem.length + 20 ≤ cfg.maxMem) :
    MiniStateOk lib (seqMini ((MiniExpr.var i).compile 0) [⟨.swap, 0⟩]) cfg dataBits witBits P
      (fun s' => ∃ s, P s ∧
        FrameInv cfg Mut dataBits witBits fp K s0 env (env i :: vs) cs (Δ + 12) s' ∧
        MemFrame cfg.M (fun _ => False) s s') 5 := by
  intro code hext off ms b rem hc hrel hlen hpc hp hcont
  obtain ⟨⟨hf, hf0, hml⟩, hmm⟩ := hP ms hp
  let e : MiniExpr K := .var i
  have h1 : MiniExecBlockOk lib (e.compile 0) cfg dataBits witBits (fun s => s = ms)
      (fun _ s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K env [env i] vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + 8)
      (fun _ => 4) :=
    miniExecBlockOk_mono
      (fun s hs => by subst hs; exact ⟨hf, trivial, hmm⟩)
      (fun s _ hs ⟨hf1, hfr1, hm1⟩ => by subst hs; exact ⟨hf1, hfr1, hm1⟩)
      (fun _ _ => le_rfl)
      (miniFrameOk_expr (lib := lib) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) env e [] vs cs)
  have h2 : MiniExecBlockOk lib [⟨.swap, 0⟩] cfg dataBits witBits
      (fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K env [env i] vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + 8)
      (fun _ s' => FrameInv cfg Mut dataBits witBits fp K s0 env (env i :: vs) cs
        (Δ + 12) s' ∧ MemFrame cfg.M (fun _ => False) ms s')
      (fun _ => 1) :=
    miniExecBlockOk_mono
      (fun _ ⟨hf1, _, hm1⟩ => ⟨by simpa using hf1.1, by omega⟩)
      (fun _ s2 ⟨hf1, hfr1, hm1⟩ ⟨hok2, hfr2, hm2⟩ => by
        have hfr12 := memFrame_trans hfr1 hfr2 (fun _ _ h => h)
        have hM := cfg.minAddr_ge; have hfpM := hf1.2.1; have hfpL := hf1.2.2.1
        have henv' : ∀ j : Fin K, s2.mem[fp + j.1]? = some (env j) := fun j =>
          (hfr2.2 _ (by omega) (fun h => h) (by omega)).trans (hf1.2.2.2 j)
        exact ⟨⟨⟨by simpa using hok2, hfpM, le_trans hfpL hfr2.1, henv'⟩,
          memFrame_false_to_frameMut hf0 hfr12, by omega⟩, hfr12⟩)
      (fun _ _ => le_rfl)
      (miniExecBlockOk_of_blockOk (lib := lib)
        (miniBlockOk_swap (cfg := cfg) (Mut := frameMut Mut fp K) (dataBits := dataBits)
          (witBits := witBits) (a := fp) (b := env i) vs cs))
  exact miniExecBlockOk_seq
    (PostSeq := fun _ s' => FrameInv cfg Mut dataBits witBits fp K s0 env (env i :: vs) cs
      (Δ + 12) s' ∧ MemFrame cfg.M (fun _ => False) ms s')
    (BSeq := fun _ => 5) h1 h2 (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ => by omega) (fun _ _ _ _ => le_rfl)
    hext hc hrel hlen hpc rfl fun s' hpc' ⟨hfi', hfr'⟩ => hcont s' hpc' ⟨ms, hp, hfi', hfr'⟩

/-- Push locals `i3, i2, i1, i0` below `fp` and drop `fp`, leaving `[i0, i1, i2, i3] ++ vs`. -/
def tvASReturn4Prog {K : ℕ} (i0 i1 i2 i3 : Fin K) : List MiniInstr :=
  seqMini (seqMini ((MiniExpr.var i3).compile 0) [⟨.swap, 0⟩]) <|
  seqMini (seqMini ((MiniExpr.var i2).compile 0) [⟨.swap, 0⟩]) <|
  seqMini (seqMini ((MiniExpr.var i1).compile 0) [⟨.swap, 0⟩]) <|
    seqMini ((MiniExpr.var i0).compile 0) freeFrameProg

private theorem tvAS_return4 {lib : List MiniInstr} {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K Δ : ℕ} {s0 : MiniState} {env : Fin K → ℕ}
    {vs cs : List ℕ} (i0 i1 i2 i3 : Fin K) {P : MiniState → Prop}
    {Post : List ℕ → List ℕ → Prop}
    (hSubMut : ∀ a, OrigMut a → Mut a) (hBound : ∀ a, OrigMut a → cfg.minAddr ≤ a ∧ a < fp)
    (hMax : s0.mem.length + Δ + 56 ≤ cfg.maxMem)
    (hP : ∀ s, P s → FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s)
    (hPost : ∀ s s', P s → MemFrame cfg.M (fun _ => False) s s' →
      Post s'.mem [env i0, env i1, env i2, env i3]) :
    MiniStateOk lib (tvASReturn4Prog i0 i1 i2 i3) cfg dataBits witBits P
      (fun s' => ∃ res, MiniMachineOk cfg OrigMut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + Δ + 48 ∧ Post s'.mem res) 21 := by
  let Q1 (s1 : MiniState) := ∃ s, P s ∧
    FrameInv cfg Mut dataBits witBits fp K s0 env (env i3 :: vs) cs (Δ + 12) s1 ∧
    MemFrame cfg.M (fun _ => False) s s1
  let Q2 (s2 : MiniState) := ∃ s, P s ∧
    FrameInv cfg Mut dataBits witBits fp K s0 env (env i2 :: env i3 :: vs) cs (Δ + 24) s2 ∧
    MemFrame cfg.M (fun _ => False) s s2
  let Q3 (s3 : MiniState) := ∃ s, P s ∧
    FrameInv cfg Mut dataBits witBits fp K s0 env (env i1 :: env i2 :: env i3 :: vs) cs
      (Δ + 36) s3 ∧
    MemFrame cfg.M (fun _ => False) s s3
  have h1 : MiniStateOk lib _ cfg dataBits witBits P Q1 5 :=
    tvAS_pushBelow i3 fun s hp => ⟨hP s hp, by have := (hP s hp).2.2; omega⟩
  have h2 : MiniStateOk lib _ cfg dataBits witBits Q1 Q2 5 :=
    miniStateOk_mono (fun _ h => h)
      (fun _ ⟨_, ⟨s, hp, _, h01⟩, hfi, h12⟩ =>
        ⟨s, hp, hfi, memFrame_trans h01 h12 (fun _ _ h => h)⟩) le_rfl
      (tvAS_pushBelow i2 fun _ ⟨_, _, hfi, _⟩ => ⟨hfi, by have := hfi.2.2; omega⟩)
  have h3 : MiniStateOk lib _ cfg dataBits witBits Q2 Q3 5 :=
    miniStateOk_mono (fun _ h => h)
      (fun _ ⟨_, ⟨s, hp, _, h02⟩, hfi, h23⟩ =>
        ⟨s, hp, hfi, memFrame_trans h02 h23 (fun _ _ h => h)⟩) le_rfl
      (tvAS_pushBelow i1 fun _ ⟨_, _, hfi, _⟩ => ⟨hfi, by have := hfi.2.2; omega⟩)
  let PM : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ _ m' r =>
    r = [env i0] ∧ Post m' [env i0, env i1, env i2, env i3]
  have h4 : MiniStateOk lib (seqMini ((MiniExpr.var i0).compile 0) freeFrameProg)
      cfg dataBits witBits Q3
      (fun s' => ∃ r0, MiniMachineOk cfg OrigMut dataBits witBits s'
          (r0 ++ (env i1 :: env i2 :: env i3 :: vs)) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + (Δ + 36) + (MiniExpr.var i0 : MiniExpr K).memCost + 4 ∧
        PM s0.mem [] s'.mem r0) 6 :=
    miniStateOk_returnExpr_shrink_pres (lib := lib) (e := MiniExpr.var i0)
    (P := Q3) (envOf := fun _ => env) (Δ := Δ + 36)
    (vs := env i1 :: env i2 :: env i3 :: vs) (cs := cs) (PostMem := PM) (args := [])
    hSubMut hBound
    (fun _ ⟨_, _, hfi, _⟩ => ⟨hfi, trivial, by
      have := hfi.2.2; change _ + 8 + 12 ≤ _; omega⟩)
    (fun _ s' ⟨s, hp, _, h03⟩ _ h3' _ =>
      ⟨rfl, hPost s s' hp (memFrame_trans h03 h3' (fun _ _ h => h))⟩)
  intro code hext
  exact miniStateOk_mono (fun _ h => h)
    (fun s' ⟨_, hok, hfr, hml, hr0, hpm⟩ =>
      ⟨[env i0, env i1, env i2, env i3], by simpa [hr0] using hok, hfr,
        by change s'.mem.length ≤ s0.mem.length + (Δ + 36) + 8 + 4 at hml; omega, hpm⟩)
    (by decide : 5 + (5 + (5 + 6)) ≤ 21)
    (miniStateOk_seq h1 (miniStateOk_seq h2 (miniStateOk_seq h3 h4))) hext

/-- Compile `argEs`, call `entryOff`, and pop 4 return values into locals `i0, i1, i2, i3`. -/
def tvASCallSet4Prog {K : ℕ} (entryOff : ℕ) (argEs : List (MiniExpr K))
    (i0 i1 i2 i3 : Fin K) : List MiniInstr :=
  seqMini (compileArgs 0 argEs) <|
  seqMini [⟨.call, entryOff⟩] <|
  seqMini (setLocalProg 3 i0.1) <|
  seqMini (setLocalProg 2 i1.1) <|
  seqMini (setLocalProg 1 i2.1) (setLocalProg 0 i3.1)

private theorem tvAS_popLocal {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K Δ : ℕ} {s0 sStart : MiniState} {vs cs : List ℕ}
    (env : Fin K → ℕ) (i : Fin K) (v : ℕ) (stk : List ℕ) {R : MiniState → Prop}
    (hMax : s0.mem.length + Δ + 14 ≤ cfg.maxMem)
    (hR : ∀ s s', R s → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → R s') :
    MiniStateOk lib (setLocalProg stk.length i.1) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env (v :: stk) vs cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) sStart s ∧
        s.mem.length ≤ s0.mem.length + Δ ∧ R s)
      (fun s' => MiniFrameOk cfg Mut dataBits witBits s' fp K (Function.update env i v) stk vs cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) sStart s' ∧
        s'.mem.length ≤ s0.mem.length + (Δ + 10) ∧ R s') 5 := by
  intro code hext
  exact miniExecBlockOk_mono
    (Pre' := fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env (v :: stk) vs cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) sStart s ∧
      s.mem.length ≤ s0.mem.length + Δ ∧ R s)
    (Post' := fun _ s' => MiniFrameOk cfg Mut dataBits witBits s' fp K (Function.update env i v)
      stk vs cs ∧ MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) sStart s' ∧
      s'.mem.length ≤ s0.mem.length + (Δ + 10) ∧ R s')
    (Cost' := fun _ => 5)
    (fun _ ⟨hf, _, hml, _⟩ => ⟨hf, by omega⟩)
    (fun _ _ ⟨_, hfr0, hml, hr⟩ ⟨hf', hfr', hml'⟩ =>
      ⟨hf', memFrame_frameMut_trans hfr0 hfr', by omega, hR _ _ hr hfr'⟩)
    (fun _ _ => le_rfl)
    (miniFrameOk_setLocal (lib := lib) (Mut := Mut) (fp := fp) env i (v := v) stk vs cs) hext

private theorem tvAS_callSet4 {sub lib : List MiniInstr} {entryOff maxExtra maxTime : ℕ}
    {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K Δ : ℕ}
    {s0 : MiniState} {vs cs : List ℕ} {env : Fin K → ℕ}
    {PreMem : List ℕ → List ℕ → Prop} {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    (hSub : MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem PostMem
      (fun _ => maxExtra) (fun _ => maxTime))
    (hPreFrame : ∀ (m0 m1 : MiniState) a, MemFrame cfg.M (fun _ => False) m0 m1 →
      PreMem m0.mem a → PreMem m1.mem a)
    (hPostFrame : ∀ (m0 m1 m2 : MiniState) a res, MemFrame cfg.M (fun _ => False) m0 m1 →
      MemFrame cfg.M (fun _ => False) m1 m2 → PostMem m1.mem a m2.mem res →
      PostMem m0.mem a m2.mem res)
    (hPostSet : ∀ (m0 m1 m2 : MiniState) a res, fp + K ≤ m0.mem.length →
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2 →
      PostMem m0.mem a m1.mem res → PostMem m0.mem a m2.mem res)
    (hResFour : ∀ m0 a m1 res, PreMem m0 a → PostMem m0 a m1 res →
      ∃ v0 v1 v2 v3, res = [v0, v1, v2, v3])
    {argEs : List (MiniExpr K)} (i0 i1 i2 i3 : Fin K) {P Q : MiniState → Prop}
    (hMax : s0.mem.length + Δ + argsMemCost argEs + maxExtra + 50 ≤ cfg.maxMem)
    (hP : ∀ s, P s →
      FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s ∧
      argsSafe cfg witBits s.mem env argEs ∧
      PreMem s.mem (evalArgs cfg witBits s.mem env argEs))
    (hQ : ∀ s s' v0 v1 v2 v3, P s →
      FrameInv cfg Mut dataBits witBits fp K s0
        (Function.update (Function.update (Function.update
          (Function.update env i0 v0) i1 v1) i2 v2) i3 v3)
        vs cs (Δ + argsMemCost argEs + maxExtra + 42) s' ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
      PostMem s.mem (evalArgs cfg witBits s.mem env argEs) s'.mem [v0, v1, v2, v3] → Q s') :
    MiniStateOk lib (tvASCallSet4Prog entryOff argEs i0 i1 i2 i3) cfg dataBits witBits P Q
      (argsTimeCost argEs + maxTime + 22) := by
  intro code hext off ms b rem hc hrel hlen hpc hp hcont
  obtain ⟨⟨hf, hf0, hml⟩, has, hpre⟩ := hP ms hp
  let args := evalArgs cfg witBits ms.mem env argEs
  let Δ1 := Δ + argsMemCost argEs
  let Δ2 := Δ1 + maxExtra + 2
  have h1 : MiniStateOk lib (compileArgs 0 argEs) cfg dataBits witBits (fun s => s = ms)
      (fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K env (args ++ []) vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ s0.mem.length + Δ1)
      (argsTimeCost argEs) :=
    miniExecBlockOk_mono (fun s hs => by subst hs; exact ⟨hf, has, by omega⟩)
      (fun s _ hs ⟨hf1, hfr1, hm1⟩ => by subst hs; exact ⟨hf1, hfr1, by omega⟩)
      (fun _ _ => le_rfl)
      (miniFrameOk_compileArgs (lib := lib) (Mut := Mut) (fp := fp) env argEs [] vs cs)
  have hPrePush : ∀ m a vs0 cs0 pc0, MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits
      { m with pc := pc0 } (a ++ vs0) cs0 → PreMem m.mem a →
      PreMem (miniCallPush cfg.M (pc0 + 1) m).mem a :=
    fun m a _ _ pc0 _ hpm => hPreFrame m { miniCallPush cfg.M (pc0 + 1) m with pc := pc0 } a
      (memFrame_callPush cfg.M (pc0 + 1) pc0 m) hpm
  have h2 : MiniStateOk lib [⟨.call, entryOff⟩] cfg dataBits witBits
      (fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K env (args ++ []) vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ s0.mem.length + Δ1)
      (fun s2 => ∃ v0 v1 v2 v3,
        MiniFrameOk cfg Mut dataBits witBits s2 fp K env [v0, v1, v2, v3] vs cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) ms s2 ∧
        s2.mem.length ≤ s0.mem.length + Δ2 ∧ PostMem ms.mem args s2.mem [v0, v1, v2, v3])
      (maxTime + 2) :=
    miniExecBlockOk_mono
      (fun s1 ⟨hf1, hfr01, hm1⟩ => ⟨hf1, hPreFrame ms s1 args hfr01 hpre, by omega⟩)
      (fun s1 s2 ⟨_, hfr01, hm1⟩ ⟨res, hf2, hfr12, hm2, hp12⟩ => by
        have hp02 := hPostFrame ms s1 s2 args res hfr01 hfr12 hp12
        obtain ⟨v0, v1, v2, v3, rfl⟩ := hResFour ms.mem args s2.mem res hpre hp02
        have hfr02 := memFrame_trans hfr01 hfr12 (fun _ _ h => h)
        exact ⟨v0, v1, v2, v3, by simpa using hf2,
          tvAS_memFrame_mono hfr02 (fun _ h => h.elim), by omega, hp02⟩)
      (fun _ _ => le_rfl)
      (miniFrameOk_call hSub hPrePush hPostFrame env args [] vs cs)
  have h3 : MiniStateOk lib
      (seqMini (setLocalProg 3 i0.1) (seqMini (setLocalProg 2 i1.1)
        (seqMini (setLocalProg 1 i2.1) (setLocalProg 0 i3.1))))
      cfg dataBits witBits
      (fun s2 => ∃ v0 v1 v2 v3,
        MiniFrameOk cfg Mut dataBits witBits s2 fp K env [v0, v1, v2, v3] vs cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) ms s2 ∧
        s2.mem.length ≤ s0.mem.length + Δ2 ∧ PostMem ms.mem args s2.mem [v0, v1, v2, v3])
      Q 20 := by
    refine miniStateOk_exists_elim fun v0 => miniStateOk_exists_elim fun v1 =>
      miniStateOk_exists_elim fun v2 => miniStateOk_exists_elim fun v3 => ?_
    let R (s : MiniState) := PostMem ms.mem args s.mem [v0, v1, v2, v3]
    have hRs : ∀ s s', R s → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → R s' :=
      fun s s' hr hfr => hPostSet ms s s' args [v0, v1, v2, v3] hf.2.2.1 hfr hr
    let Mk (e : Fin K → ℕ) (stk : List ℕ) (d : ℕ) (s : MiniState) :=
      MiniFrameOk cfg Mut dataBits witBits s fp K e stk vs cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) ms s ∧
      s.mem.length ≤ s0.mem.length + d ∧ R s
    let e1 := Function.update env i0 v0
    let e2 := Function.update e1 i1 v1
    let e3 := Function.update e2 i2 v2
    have hp0 : MiniStateOk lib (setLocalProg 3 i0.1) cfg dataBits witBits
        (Mk env [v0, v1, v2, v3] Δ2) (Mk e1 [v1, v2, v3] (Δ2 + 10)) 5 :=
      tvAS_popLocal (s0 := s0) (sStart := ms) env i0 v0 [v1, v2, v3] (by omega) hRs
    have hp1 : MiniStateOk lib (setLocalProg 2 i1.1) cfg dataBits witBits
        (Mk e1 [v1, v2, v3] (Δ2 + 10)) (Mk e2 [v2, v3] (Δ2 + 20)) 5 :=
      tvAS_popLocal (s0 := s0) (sStart := ms) e1 i1 v1 [v2, v3] (by omega) hRs
    have hp2 : MiniStateOk lib (setLocalProg 1 i2.1) cfg dataBits witBits
        (Mk e2 [v2, v3] (Δ2 + 20)) (Mk e3 [v3] (Δ2 + 30)) 5 :=
      tvAS_popLocal (s0 := s0) (sStart := ms) e2 i2 v2 [v3] (by omega) hRs
    have hp3 : MiniStateOk lib (setLocalProg 0 i3.1) cfg dataBits witBits
        (Mk e3 [v3] (Δ2 + 30)) Q 5 :=
      miniStateOk_mono (fun _ h => h)
        (fun s' ⟨hf', hfr', hm', hp'⟩ => hQ ms s' v0 v1 v2 v3 hp
          ⟨⟨hf', memFrame_frameMut_trans hf0 hfr', by omega⟩, hfr', hp'⟩) le_rfl
        (tvAS_popLocal (s0 := s0) (sStart := ms) e3 i3 v3 [] (by omega) hRs)
    intro c' he'
    exact (miniStateOk_seq hp0 (miniStateOk_seq hp1 (miniStateOk_seq hp2 hp3))) he'
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
    (miniStateOk_seq h1 (miniStateOk_seq h2 h3))) hext hc hrel hlen hpc rfl hcont

end Combinators

/-! ## Arithmetic bounds -/

section Arith

attribute [local irreducible] t5Schedule natRoot200 Nat.clog findIrredF2 readBigEndian

private theorem tvAS_tblEntries_pos (M : ℕ) : 0 < (tvParams M).tblEntries := by
  have ht : (tvParams M).tblEntries =
      ((M + 2) ^ 2 + 1) * ((tvParams M).wT + (2 * (tvParams M).m + 1)) := rfl
  rw [ht]
  exact Nat.mul_pos (Nat.succ_pos _) (by omega)

private theorem tvAS_aQ_le {M : ℕ} (hv : tvValid M (tvParams M)) :
    (tvParams M).a * 2 ^ (tvParams M).logQ ≤ M ∧ (tvParams M).rPrefLen ≤ M := by
  have hrec := tvValid_recBits_le hv
  have hr : (tvParams M).recBits = (tvParams M).jBlkBits + (tvParams M).tPosBits + 1 +
      (tvParams M).rPrefLen + (tvParams M).a * 2 ^ (tvParams M).logQ +
      (tvParams M).densBits + (tvParams M).T * (tvParams M).trialBits := rfl
  omega

private theorem tvAS_boot_step {M : ℕ} (hv : tvValid M (tvParams M)) (k : ℕ)
    (hk : 2 ^ k < M + 2) : 6400 * ((k + 1) * (k + 1)) ≤ M := by
  have hb1 : 1 ≤ (tvParams M).b := hv.2.2.2.1
  have ha : (tvParams M).a = ((tvParams M).b + 1) * (tvParams M).m := hv.2.2.2.2.2
  have haQ := (tvAS_aQ_le hv).1
  have hL : k < Nat.clog 2 (M + 2) := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 hk
  have hm : (tvParams M).m = 40 * Nat.clog 2 (M + 2) := rfl
  have h2m : 2 * (tvParams M).m ≤ (tvParams M).a := by
    rw [ha]; exact Nat.mul_le_mul_right _ (by omega)
  have hQ : (tvParams M).a + 2 ≤ 2 ^ (tvParams M).logQ :=
    (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have h80 : 80 * (k + 1) ≤ (tvParams M).a := by omega
  have h3 : (80 * (k + 1)) * (80 * (k + 1)) ≤ (tvParams M).a * 2 ^ (tvParams M).logQ :=
    Nat.mul_le_mul h80 (by omega)
  linarith

private theorem tvAS_M_boot {M : ℕ} (hv : tvValid M (tvParams M)) : 2 ^ 21 ≤ M + 2 := by
  have _ := tvAS_boot_step hv 0 (by rw [pow_zero]; omega)
  have _ := tvAS_boot_step hv 12 (by norm_num; omega)
  have h2 := tvAS_boot_step hv 20 (by norm_num; omega)
  norm_num at h2 ⊢
  omega

private theorem tvAS_m_le {M : ℕ} (hv : tvValid M (tvParams M)) : (tvParams M).m ≤ M := by
  have hb1 : 1 ≤ (tvParams M).b := hv.2.2.2.1
  have ha : (tvParams M).a = ((tvParams M).b + 1) * (tvParams M).m := hv.2.2.2.2.2
  have haQ := (tvAS_aQ_le hv).1
  have hma : (tvParams M).m ≤ (tvParams M).a := by
    rw [ha]; exact Nat.le_mul_of_pos_left _ (by omega)
  have haM : (tvParams M).a ≤ M := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) haQ
  omega

theorem tvAS_tblEntries_le {M : ℕ} (hv : tvValid M (tvParams M)) :
    (tvParams M).tblEntries ≤ 2 * (M + 2) ^ 3 := by
  have ht : (tvParams M).tblEntries = ((M + 2) ^ 2 + 1) * (tvParams M).rPrefLen := rfl
  have hr := (tvAS_aQ_le hv).2
  have h1 : (M + 2) ^ 2 + 1 ≤ 2 * (M + 2) ^ 2 := by nlinarith
  have h2 : (tvParams M).rPrefLen ≤ M + 2 := by omega
  rw [ht]
  calc ((M + 2) ^ 2 + 1) * (tvParams M).rPrefLen ≤ 2 * (M + 2) ^ 2 * (M + 2) :=
        Nat.mul_le_mul h1 h2
    _ = 2 * (M + 2) ^ 3 := by ring

private theorem tvAS_patCost_le {M W : ℕ} (h : TvArithHyp M W) :
    tvPatCost (tvParams M) ≤ 6 * (M + 2) ^ 100 := by
  have hww := tvA_wwin h
  dsimp only at hww
  have hm := tvAS_m_le h.hv
  have hm100 : M ≤ (M + 2) ^ 100 := by
    calc M ≤ M + 2 := Nat.le_add_right _ _
      _ = (M + 2) ^ 1 := (pow_one _).symm
      _ ≤ (M + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h100 : 1 ≤ (M + 2) ^ 100 := Nat.one_le_pow _ _ (by omega)
  have hD : (tvParams M).D = (M + 2) ^ 2 := rfl
  have hD50 : (tvParams M).D ^ 50 = (M + 2) ^ 100 := by rw [hD, ← pow_mul]
  unfold tvPatCost tvCertStride
  rw [hD50]
  omega

/-- Full audit cursor budget fits strictly inside `2 ^ W`. -/
theorem tvAS_auditCursor_lt_W {M W : ℕ} (h : TvArithHyp M W) :
    (tvParams M).J * ((tvParams M).tblEntries * (2 ^ 30 * tvPatCost (tvParams M))) < 2 ^ W := by
  have hJ : (tvParams M).J ≤ M + 2 := (tvValid_J_le h.hv).trans (Nat.le_add_right _ _)
  have hE := tvAS_tblEntries_le h.hv
  have hC := tvAS_patCost_le h
  have hN := tvAS_M_boot h.hv
  have hK : 12 * 2 ^ 30 ≤ (M + 2) ^ 2 := by
    calc 12 * 2 ^ 30 ≤ 2 ^ 21 * 2 ^ 21 := by norm_num
      _ ≤ (M + 2) * (M + 2) := Nat.mul_le_mul hN hN
      _ = (M + 2) ^ 2 := (sq _).symm
  have hprod : (tvParams M).J * ((tvParams M).tblEntries * (2 ^ 30 * tvPatCost (tvParams M))) ≤
      (M + 2) ^ 106 := by
    calc _ ≤ (M + 2) * (2 * (M + 2) ^ 3 * (2 ^ 30 * (6 * (M + 2) ^ 100))) := by gcongr
      _ = (12 * 2 ^ 30) * (M + 2) ^ 104 := by ring
      _ ≤ (M + 2) ^ 2 * (M + 2) ^ 104 := Nat.mul_le_mul_right _ hK
      _ = (M + 2) ^ 106 := by ring
  exact lt_of_le_of_lt hprod
    (lt_trans (Nat.pow_lt_pow_right (by omega) (by norm_num)) h.hW)

private theorem tvAS_auditCursor_stop_lt_W {M W stop : ℕ} (h : TvArithHyp M W)
    (hs : stop < (tvParams M).J) :
    (stop + 1) * ((tvParams M).tblEntries * (2 ^ 30 * tvPatCost (tvParams M))) < 2 ^ W :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ hs) (tvAS_auditCursor_lt_W h)

private theorem tvAS_twoPow_ge32 {W : ℕ} (hW5 : 5 ≤ W) : 32 ≤ 2 ^ W :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW5)

private theorem tvAS_stop_bounds {M W stop : ℕ} (h : TvArithHyp M W)
    (hs : stop < (tvParams M).J) :
    stop + 1 < 2 ^ W ∧ 2 * (stop + 1) < 2 ^ W ∧ (tvParams M).tblEntries < 2 ^ W := by
  have hJ := tvValid_J_le h.hv
  have hM := (tvA_widths h).2.2.2
  have hD := (tvA_D h).2.2
  omega

end Arith

/-! ## Pure semantics of `tvEntryStep`, `tvStageStep`, `tvStageRes`, `tvAudit` -/

section Semantics

attribute [local irreducible] t5Schedule natRoot200 Nat.clog findIrredF2 readBigEndian

private theorem tvAS_foldl_range_succ {α : Type} (f : α → ℕ → α) (init : α) (k : ℕ) :
    (List.range (k + 1)).foldl f init = f ((List.range k).foldl f init) k := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem tvAS_getD_push {α : Type} (arr : Array α) (v d : α) (i : ℕ) :
    (arr.push v).getD i d = if i = arr.size then v else arr.getD i d := by
  by_cases h1 : i < arr.size
  · have h2 : i < arr.size + 1 := by omega
    simp [Array.getD, h1, h2, Nat.ne_of_lt h1, Array.getElem_push_lt]
  · by_cases h2 : i = arr.size
    · subst h2; simp [Array.getD]
    · have h3 : ¬ i < arr.size + 1 := by omega
      simp [Array.getD, h1, h2, h3]

private theorem tvAS_getD_ge {α : Type} (arr : Array α) (d : α) {i : ℕ} (hi : arr.size ≤ i) :
    arr.getD i d = d := by
  simp [Array.getD, Nat.not_lt.mpr hi]

private theorem tvAS_getD_optElim_ne {α : Type} (acc : Array α) (opt : Option α) (d : α)
    {i : ℕ} (hi : i ≠ acc.size) : (opt.elim acc acc.push).getD i d = acc.getD i d := by
  cases opt with
  | none => rfl
  | some v => exact (tvAS_getD_push acc v d i).trans (if_neg hi)

private theorem tvAS_getD_optElim_eq {α : Type} (acc : Array α) (opt : Option α) (d : α) :
    (opt.elim acc acc.push).getD acc.size d = opt.elim d id := by
  cases opt with
  | none => exact tvAS_getD_ge acc d le_rfl
  | some v => exact (tvAS_getD_push acc v d acc.size).trans (if_pos rfl)

/-- `tvEntryStep` is a no-op when `ok = false`. -/
theorem tvAS_entryStep_false (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (cur : ℕ) (acc : Array (Array Bool)) (e : ℕ) :
    tvEntryStep M x w p jj stored (false, cur, acc) e = (false, cur, acc) := rfl

/-- `tvEntryStep` when `ok = true` equals `tvEntryRes` plus an optional push. -/
theorem tvAS_entryStep_true (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (cur : ℕ) (acc : Array (Array Bool)) (e : ℕ) :
    tvEntryStep M x w p jj stored (true, cur, acc) e =
      let r := tvEntryRes M x w p jj stored e cur
      (r.1, r.2.1, match r.2.2 with | none => acc | some a => acc.push a) := by
  rw [tvEntryStep_eq]
  change (if (findCommonRows p.irredQ p.logQ p.a e (tvTargetPoly M x p jj)).length > 30
    then (false, cur, acc) else _) = _
  unfold tvEntryRes tvEntryFin tvCmn
  by_cases h : (findCommonRows p.irredQ p.logQ p.a e (tvTargetPoly M x p jj)).length > 30
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]

/-- `tvStageStep` is a no-op when `ok = false`. -/
theorem tvAS_stageStep_false (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams)
    (cur : ℕ) (stored : Array (Array (Array Bool))) (j : ℕ) :
    tvStageStep M x w p (false, cur, stored) j = (false, cur, stored) := rfl

/-- `tvStageStep` when `ok = true` and `j < p.J` calls `tvStageRes` and pushes the table. -/
theorem tvAS_stageStep_true (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams)
    (cur : ℕ) (stored : Array (Array (Array Bool))) {j : ℕ} (hj : j < p.J) :
    tvStageStep M x w p (true, cur, stored) j =
      let r := tvStageRes M x w p j stored cur
      (r.1, r.2.1, stored.push r.2.2) := by
  rw [tvStageStep_eq]
  simp only [tvStageRes, tvStageFin, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Nat.min_eq_left (show j ≤ p.J - 1 by omega)]

private theorem tvAS_stagePref_inv (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams)
    (j : ℕ) (stored : Array (Array (Array Bool))) (cur : ℕ) (k : ℕ) :
    let st := (List.range k).foldl (tvEntryStep M x w p j stored)
      (true, cur, Array.mkEmpty p.tblEntries)
    (st.1 = true → st.2.2.size = k) ∧ st.2.2.size ≤ k ∧
    ∀ e, e < st.2.2.size → (tvCmn M x p j e).length ≤ 30 := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [tvAS_foldl_range_succ]
    rcases hst : (List.range k).foldl (tvEntryStep M x w p j stored)
        (true, cur, Array.mkEmpty p.tblEntries) with ⟨ok, c, acc⟩
    rw [hst] at ih
    obtain ⟨hok, hle, hsh⟩ := ih
    dsimp only at hok hle hsh
    cases ok
    · rw [tvAS_entryStep_false]
      exact ⟨fun h => by simp at h, by dsimp only; omega, hsh⟩
    · rw [tvAS_entryStep_true]
      have hsz : acc.size = k := hok rfl
      set r := tvEntryRes M x w p j stored k c
      cases hr : r.2.2 with
      | none =>
        have hrf : r.1 = false := by
          by_cases hc : (tvCmn M x p j k).length > 30
          · simp only [r, tvEntryRes, hc, ↓reduceIte]
          · simp only [r, tvEntryRes, hc, ↓reduceIte] at hr; cases hr
        dsimp only; rw [hr]; dsimp only
        exact ⟨fun h => by simp [hrf] at h, by omega, hsh⟩
      | some a =>
        have hcmn : (tvCmn M x p j k).length ≤ 30 := by
          by_contra hc
          have hgt : (tvCmn M x p j k).length > 30 := Nat.lt_of_not_ge hc
          simp only [r, tvEntryRes, hgt, ↓reduceIte] at hr
          cases hr
        dsimp only; rw [hr]; dsimp only
        refine ⟨fun _ => by rw [Array.size_push, hsz], by rw [Array.size_push]; omega,
          fun e he => ?_⟩
        rw [Array.size_push, hsz] at he
        by_cases hek : e < k
        · exact hsh e (by omega)
        · have : e = k := by omega
          subst this; exact hcmn

/-- Every table produced by `tvStageRes` satisfies the `TVStoredShape` entry predicate. -/
theorem tvAS_stageRes_shape (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams)
    (j : ℕ) (stored : Array (Array (Array Bool))) (cur e : ℕ) :
    (tvCmn M x p j e).length ≤ 30 ∨
      ((tvStageRes M x w p j stored cur).2.2.getD e #[]).size = 0 := by
  have h := (tvAS_stagePref_inv M x w p j stored cur p.tblEntries).2.2
  by_cases he : e < (tvStageRes M x w p j stored cur).2.2.size
  · exact Or.inl (h e he)
  · exact Or.inr (by rw [tvAS_getD_ge _ _ (Nat.le_of_not_lt he)]; rfl)

private theorem tvAS_auditPref_inv (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams)
    {stop : ℕ} (hstop : stop < p.J) :
    ∀ k, k ≤ stop + 1 →
      let st := (List.range k).foldl (tvStageStep M x w p)
        (true, 0, Array.mkEmpty (stop + 1))
      (st.1 = true → st.2.2.size = k) ∧ st.2.2.size ≤ k ∧
      ∀ j, j < st.2.2.size → ∀ e,
        (tvCmn M x p j e).length ≤ 30 ∨ ((st.2.2.getD j #[]).getD e #[]).size = 0
  | 0, _ => by simp
  | k + 1, hk => by
    dsimp only
    rw [tvAS_foldl_range_succ]
    have ih := tvAS_auditPref_inv M x w p hstop k (by omega)
    dsimp only at ih
    rcases hst : (List.range k).foldl (tvStageStep M x w p)
        (true, 0, Array.mkEmpty (stop + 1)) with ⟨ok, c, acc⟩
    rw [hst] at ih
    obtain ⟨hok, hle, hsh⟩ := ih
    dsimp only at hok hle hsh
    cases ok
    · rw [tvAS_stageStep_false]
      exact ⟨fun h => by simp at h, by dsimp only; omega, hsh⟩
    · rw [tvAS_stageStep_true M x w p c acc (by omega)]
      have hsz : acc.size = k := hok rfl
      dsimp only
      refine ⟨fun _ => by rw [Array.size_push, hsz], by rw [Array.size_push]; omega,
        fun j hj e => ?_⟩
      rw [Array.size_push, hsz] at hj
      rw [tvAS_getD_push, hsz]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte]; exact tvAS_stageRes_shape M x w p j acc c e
      · simp only [hjk, ↓reduceIte]; exact hsh j (by omega) e

private theorem tvAS_storedShape_of_inv (cfg : MiniCfg) (dataBits : ℕ → Bool) {n : ℕ}
    {tbls : Array (Array (Array Bool))}
    (h : ∀ j, j < tbls.size → ∀ e,
      (tvCmn cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) j e).length ≤ 30 ∨
      ((tbls.getD j #[]).getD e #[]).size = 0) :
    TVStoredShape cfg dataBits n tbls := by
  intro j _ e _
  by_cases hj : j < tbls.size
  · exact h j hj e
  · exact Or.inr (by rw [tvAS_getD_ge _ _ (Nat.le_of_not_lt hj)]; rfl)

/-- Every stored table produced by `tvAudit` satisfies `TVStoredShape`. -/
theorem tvAudit_storedShape (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) {stop : ℕ}
    (hstop : stop < (tvParams cfg.M).J) :
    TVStoredShape cfg dataBits (stop + 1)
      (tvAudit cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) (tvParams cfg.M) stop).2.2 := by
  rw [tvAudit_eq]
  exact tvAS_storedShape_of_inv cfg dataBits
    (tvAS_auditPref_inv cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits)
      (tvParams cfg.M) hstop (stop + 1) le_rfl).2.2

private theorem tvAS_patStep_cur_le (M : ℕ) (x : Fin M → Bool) (w : List Bool) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (e : ℕ) (cmn : List (Fin (tvParams M).a))
    (pst : Bool × ℕ × Array Bool) (pat : ℕ) :
    (tvPatStep M x w (tvParams M) jj stored e cmn pst pat).2.1 ≤
      pst.2.1 + tvPatCost (tvParams M) := by
  have hgen : ∀ (cert : TVCert (tvParams M)),
      (∀ sp tbl wf c q r, (cert sp tbl wf c q r).2 = tvCertStride (tvParams M)) →
      (tvPatStepG M x w (tvParams M) cert (tvAddr (tvParams M)) jj stored e cmn pst pat).2.1 ≤
        pst.2.1 + tvPatCost (tvParams M) := by
    intro cert hcert
    unfold tvPatStepG tvPatCost
    rcases pst with ⟨ok, cur, arr⟩
    cases ok
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      all_goals
        try dsimp only
        try rw [hcert]
        try rw [hcert]
        omega
  exact hgen (tvCert M (tvParams M)) (tvCert_snd M)

private theorem tvAS_patFold_cur_le (M : ℕ) (x : Fin M → Bool) (w : List Bool) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (e : ℕ) (cmn : List (Fin (tvParams M).a))
    (cur : ℕ) (k : ℕ) :
    ((List.range k).foldl (tvPatStep M x w (tvParams M) jj stored e cmn)
      (true, cur, Array.mkEmpty (2 ^ cmn.length))).2.1 ≤ cur + k * tvPatCost (tvParams M) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tvAS_foldl_range_succ, Nat.succ_mul]
    set prev := (List.range k).foldl (tvPatStep M x w (tvParams M) jj stored e cmn)
      (true, cur, Array.mkEmpty (2 ^ cmn.length))
    have h := tvAS_patStep_cur_le M x w jj stored e cmn prev k
    omega

private theorem tvAS_entryStep_cur_le (M : ℕ) (x : Fin M → Bool) (w : List Bool) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (est : Bool × ℕ × Array (Array Bool)) (e : ℕ) :
    (tvEntryStep M x w (tvParams M) jj stored est e).2.1 ≤
      est.2.1 + 2 ^ 30 * tvPatCost (tvParams M) := by
  rw [tvEntryStep_eq]
  split_ifs with h1
  · omega
  · dsimp only; split_ifs with h2
    · dsimp only; omega
    · unfold tvEntryFin
      set cmn := findCommonRows (tvParams M).irredQ (tvParams M).logQ (tvParams M).a e
        (tvTargetPoly M x (tvParams M) jj)
      have hpow : 2 ^ cmn.length ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hf := tvAS_patFold_cur_le M x w jj stored e cmn est.2.1 (2 ^ cmn.length)
      have hm := Nat.mul_le_mul_right (tvPatCost (tvParams M)) hpow
      dsimp only [cmn] at hf ⊢
      exact le_trans hf (Nat.add_le_add_left hm _)

private theorem tvAS_stagePref_cur_le (M : ℕ) (x : Fin M → Bool) (w : List Bool) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (cur : ℕ) (k : ℕ) :
    ((List.range k).foldl (tvEntryStep M x w (tvParams M) jj stored)
      (true, cur, Array.mkEmpty (tvParams M).tblEntries)).2.1 ≤
      cur + k * (2 ^ 30 * tvPatCost (tvParams M)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tvAS_foldl_range_succ, Nat.succ_mul]
    set prev := (List.range k).foldl (tvEntryStep M x w (tvParams M) jj stored)
      (true, cur, Array.mkEmpty (tvParams M).tblEntries)
    have h := tvAS_entryStep_cur_le M x w jj stored prev k
    omega

/-- Pure upper bound on the witness cursor returned by `tvAudit`. -/
theorem tvAudit_cursor_le (M : ℕ) (x : Fin M → Bool) (w : List Bool) (stop : ℕ) :
    (tvAudit M x w (tvParams M) stop).2.1 ≤
      (stop + 1) * ((tvParams M).tblEntries * (2 ^ 30 * tvPatCost (tvParams M))) := by
  rw [tvAudit_eq]
  suffices ∀ k, ((List.range k).foldl (tvStageStep M x w (tvParams M))
      (true, 0, Array.mkEmpty (stop + 1))).2.1 ≤
      k * ((tvParams M).tblEntries * (2 ^ 30 * tvPatCost (tvParams M))) from this (stop + 1)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tvAS_foldl_range_succ, Nat.succ_mul, tvStageStep_eq]
    split_ifs
    · omega
    · unfold tvStageFin
      set prev := (List.range k).foldl (tvStageStep M x w (tvParams M))
        (true, 0, Array.mkEmpty (stop + 1))
      have hs := tvAS_stagePref_cur_le M x w (min k ((tvParams M).J - 1)) prev.2.2 prev.2.1
        (tvParams M).tblEntries
      dsimp only
      exact le_trans hs (Nat.add_le_add_right ih _)

end Semantics

/-! ## Stage subroutine (`tvStageCode`) -/

section Stage

attribute [local irreducible] t5Schedule natRoot200 Nat.clog findIrredF2 readBigEndian

/-- Per-entry memory overhead in `tvStageCode`. -/
def tvASStageStepMem (entMem : ℕ) : ℕ := entMem + 300

/-- Body memory overhead of `tvStageCode`. -/
def tvASStageBodyMem (M entMem : ℕ) : ℕ :=
  2 * (tvParams M).tblEntries + (tvParams M).tblEntries * tvASStageStepMem entMem + 300

/-- Memory overhead of `tvStageCode` given `entryOff`'s memory overhead `entMem`. -/
def tvStageMem (M entMem : ℕ) : ℕ := 11 + 4 + 14 * 5 + tvASStageBodyMem M entMem

/-- Per-entry step bound in `tvStageCode`. -/
def tvASStageStepTime (entTime : ℕ) : ℕ := entTime + 120

/-- Body step bound of `tvStageCode`. -/
def tvASStageBodyTime (M entTime : ℕ) : ℕ :=
  100 + ((tvParams M).tblEntries + 1) * (12 + tvASStageStepTime entTime + 2)

/-- Step bound of `tvStageCode` given `entryOff`'s step bound `entTime`. -/
def tvStageTime (M entTime : ℕ) : ℕ := 2 + 6 * 5 + tvASStageBodyTime M entTime

def tvASStageCond : MiniExpr 11 := .bin .lt (.var 8) (slotE 0 14)

def tvASStageArgs : List (MiniExpr 11) :=
  [.var 0, .var 1, .var 2, .var 8, .var 3, .bin .add (.var 4) (.bin .mul (.const 4) (.var 1))]

def tvASStageOffAddr : MiniExpr 11 := .bin .add (.var 5) (.var 8)
def tvASStageLenAddr : MiniExpr 11 := .bin .add (.var 6) (.var 8)
def tvASStageIncE : MiniExpr 11 := .bin .add (.var 8) (.const 1)

def tvASStageThenCall (entryOff : ℕ) : List MiniInstr :=
  seqMini (tvASCallSet4Prog entryOff tvASStageArgs 7 3 9 10) <|
  seqMini (seqMini (tvASStageOffAddr.compile 0)
      (seqMini ((MiniExpr.var 9 : MiniExpr 11).compile 1) [⟨.store, 0⟩])) <|
    seqMini (tvASStageLenAddr.compile 0)
      (seqMini ((MiniExpr.var 10 : MiniExpr 11).compile 1) [⟨.store, 0⟩])

def tvASStageLoopBody (entryOff : ℕ) : List MiniInstr :=
  seqMini (seqMini ((MiniExpr.var 7 : MiniExpr 11).compile 0)
      (ifJzMini [] (tvASStageThenCall entryOff))) <|
    seqMini (tvASStageIncE.compile 0) (setLocalProg 0 8)

def tvASStageBody (entryOff : ℕ) : List MiniInstr :=
  seqMini (seqMini ((slotE (K := 11) 0 14).compile 0)
      (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 5))) <|
  seqMini (seqMini ((slotE (K := 11) 0 14).compile 0)
      (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 6))) <|
  seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 11).compile 0) (setLocalProg 0 7)) <|
  seqMini (whileMini (tvASStageCond.compile 0) (tvASStageLoopBody entryOff)) <|
    tvASReturn4Prog (K := 11) 7 3 5 6

/-- `MiniVM` subroutine for one audit stage: args `[P, j, tblsPtr, cur, opsPtr]`, returns
`[ok, cur', offArr, lenArr]`. -/
def tvStageCode (entryOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 5 11) (tvASStageBody entryOff)

private def tvASStageEnv (P j tblsPtr cur opsPtr offArr lenArr ok e patPtr patLen : ℕ) :
    Fin 11 → ℕ
  | ⟨0, _⟩ => P
  | ⟨1, _⟩ => j
  | ⟨2, _⟩ => tblsPtr
  | ⟨3, _⟩ => cur
  | ⟨4, _⟩ => opsPtr
  | ⟨5, _⟩ => offArr
  | ⟨6, _⟩ => lenArr
  | ⟨7, _⟩ => ok
  | ⟨8, _⟩ => e
  | ⟨9, _⟩ => patPtr
  | ⟨10, _⟩ => patLen

private structure tvASStageCtx where
  cfg : MiniCfg
  dataBits : ℕ → Bool
  witBits : ℕ → Bool
  Mut0 : ℕ → Prop
  vs : List ℕ
  cs : List ℕ
  fp : ℕ
  orig : MiniState
  s0 : MiniState
  entMem : ℕ
  P : ℕ
  j : ℕ
  tblsPtr : ℕ
  cur0 : ℕ
  opsPtr : ℕ
  stored : Array (Array (Array Bool))
  offArr : ℕ
  lenArr : ℕ

private abbrev tvASStageCtx.p (c : tvASStageCtx) : TVParams := tvParams c.cfg.M
private abbrev tvASStageCtx.E (c : tvASStageCtx) : ℕ := c.p.tblEntries
private abbrev tvASStageCtx.x (c : tvASStageCtx) : Fin c.cfg.M → Bool := tvDataX c.cfg c.dataBits
private abbrev tvASStageCtx.w (c : tvASStageCtx) : List Bool := tvWitList c.cfg c.witBits
private abbrev tvASStageCtx.lo (c : tvASStageCtx) : ℕ := c.lenArr + c.E

private def tvASStageCtx.Mut2 (c : tvASStageCtx) (a : ℕ) : Prop :=
  (c.Mut0 a ∨ (c.offArr ≤ a ∧ a < c.offArr + c.E)) ∨ (c.lenArr ≤ a ∧ a < c.lenArr + c.E)

private def tvASStageCtx.prefOf (c : tvASStageCtx) (st : Array (Array (Array Bool))) (e : ℕ) :
    Bool × ℕ × Array (Array Bool) :=
  (List.range e).foldl (tvEntryStep c.cfg.M c.x c.w c.p c.j st)
    (true, c.cur0, Array.mkEmpty c.E)

private def tvASStageCtx.pref (c : tvASStageCtx) (e : ℕ) : Bool × ℕ × Array (Array Bool) :=
  c.prefOf c.stored e

private def tvASStageCtx.Δ (c : tvASStageCtx) (e : ℕ) : ℕ :=
  2 * c.E + 80 + e * tvASStageStepMem c.entMem

private structure tvASStageCtx.Ok (c : tvASStageCtx) : Prop where
  hW : TVAuditWidth c.cfg
  hfp : c.cfg.minAddr ≤ c.fp
  horig : c.orig.mem.length + 2 = c.fp
  hfps0 : c.fp + 11 ≤ c.s0.mem.length
  hBound : ∀ a, c.Mut0 a → c.cfg.minAddr ≤ a ∧ a < c.fp
  hfr0 : MemFrame c.cfg.M (fun _ => False) c.orig c.s0
  hP : TVParamsMemOk c.cfg c.orig.mem c.P c.p
  hv : tvValid c.cfg.M c.p
  hj : c.j < c.p.J
  hpv : tvParamsValid c.cfg.M c.x c.p = true
  hst : StoredTblsMemOk c.cfg c.orig.mem c.tblsPtr c.j c.E c.stored
  hsh : TVStoredShape c.cfg c.dataBits c.j c.stored
  hops : T5OpsMemOk c.cfg c.orig.mem c.opsPtr (t5Schedule c.p.k)
  hcur : c.cur0 + c.E * (2 ^ 30 * tvPatCost c.p) < 2 ^ c.cfg.W
  hmax : c.s0.mem.length + tvASStageBodyMem c.cfg.M c.entMem ≤ c.cfg.maxMem
  hoff0 : c.s0.mem.length ≤ c.offArr
  hlen0 : c.offArr + c.E ≤ c.lenArr
  hoffW : c.offArr + c.E < 2 ^ c.cfg.W
  hlenW : c.lenArr + c.E < 2 ^ c.cfg.W

private def tvASStageCtx.patFresh (c : tvASStageCtx) (mem : List ℕ)
    (acc : Array (Array Bool)) : Prop :=
  ∀ idx, idx < c.E → 0 < (acc.getD idx #[]).size → c.lo ≤ mem.getD (c.offArr + idx) 0

private def tvASStageCtx.congrAt (c : tvASStageCtx) (e : ℕ) : Prop :=
  ∀ st, StoredTblsMemOk c.cfg c.orig.mem c.tblsPtr c.j c.E st →
    TVStoredShape c.cfg c.dataBits c.j st → c.prefOf st e = c.pref e

private def tvASStageCtx.stateAt (c : tvASStageCtx) (e patPtr patLen Δextra : ℕ)
    (s : MiniState) : Prop :=
  let st := c.pref e
  e ≤ c.E ∧
  FrameInv c.cfg c.Mut2 c.dataBits c.witBits c.fp 11 c.s0
    (tvASStageEnv c.P c.j c.tblsPtr st.2.1 c.opsPtr c.offArr c.lenArr
      (if st.1 then 1 else 0) e patPtr patLen)
    c.vs c.cs (c.Δ e + Δextra) s ∧
  c.lo ≤ s.mem.length ∧
  st.2.1 ≤ c.cur0 + e * (2 ^ 30 * tvPatCost c.p) ∧
  TblMemOk c.cfg s.mem c.offArr c.lenArr c.E st.2.2 ∧
  c.patFresh s.mem st.2.2 ∧ c.congrAt e

private def tvASStageCtx.Inv (c : tvASStageCtx) (s : MiniState) : Prop :=
  ∃ e patPtr patLen, c.stateAt e patPtr patLen 0 s

private def tvASStageCtx.BodyPre (c : tvASStageCtx) (s : MiniState) : Prop :=
  ∃ e patPtr patLen, e < c.E ∧ c.stateAt e patPtr patLen 24 s

private def tvASStageCtx.afterIf (c : tvASStageCtx) (e : ℕ) (s : MiniState) : Prop :=
  ∃ patPtr patLen,
    let st1 := c.pref (e + 1)
    FrameInv c.cfg c.Mut2 c.dataBits c.witBits c.fp 11 c.s0
      (tvASStageEnv c.P c.j c.tblsPtr st1.2.1 c.opsPtr c.offArr c.lenArr
        (if st1.1 then 1 else 0) e patPtr patLen)
      c.vs c.cs (c.Δ e + c.entMem + 200) s ∧
    c.lo ≤ s.mem.length ∧
    st1.2.1 ≤ c.cur0 + (e + 1) * (2 ^ 30 * tvPatCost c.p) ∧
    TblMemOk c.cfg s.mem c.offArr c.lenArr c.E st1.2.2 ∧
    c.patFresh s.mem st1.2.2 ∧ c.congrAt (e + 1)

private def tvASStageCtx.afterCall (c : tvASStageCtx) (e pp pl : ℕ) (s1 : MiniState) : Prop :=
  let st := c.pref e
  let r := tvEntryRes c.cfg.M c.x c.w c.p c.j c.stored e st.2.1
  FrameInv c.cfg c.Mut2 c.dataBits c.witBits c.fp 11 c.s0
    (tvASStageEnv c.P c.j c.tblsPtr r.2.1 c.opsPtr c.offArr c.lenArr
      (if r.1 then 1 else 0) e pp pl)
    c.vs c.cs (c.Δ e + c.entMem + 136) s1 ∧
  c.lo ≤ s1.mem.length ∧
  r.2.1 ≤ c.cur0 + (e + 1) * (2 ^ 30 * tvPatCost c.p) ∧
  pp + pl < 2 ^ c.cfg.W ∧ (r.2.2 = none → pl = 0) ∧
  (∀ arr, r.2.2 = some arr → c.lo ≤ pp ∧ pl = arr.size ∧
    ∀ i, i < arr.size → pp + i < s1.mem.length ∧ pp + i ≠ c.cfg.M ∧
      s1.mem.getD (pp + i) 0 = if arr.getD i false then 1 else 0) ∧
  TblMemOk c.cfg s1.mem c.offArr c.lenArr c.E st.2.2 ∧ c.patFresh s1.mem st.2.2 ∧
  c.congrAt (e + 1)

private theorem tvASStageCtx.patFresh_frame {c : tvASStageCtx} {Mut : ℕ → Prop}
    {s1 s2 : MiniState} {acc : Array (Array Bool)} (hfr : MemFrame c.cfg.M Mut s1 s2)
    (hMut : ∀ a, Mut a → ¬ (c.offArr ≤ a ∧ a < c.offArr + c.E))
    (ht : TblMemOk c.cfg s1.mem c.offArr c.lenArr c.E acc) (hp : c.patFresh s1.mem acc) :
    c.patFresh s2.mem acc := fun idx hidx hs => by
  have he := ht.2.2.1 idx hidx
  have hg := tvAS_getD_of_frame hfr he.1 (fun hm => hMut _ hm ⟨by omega, by omega⟩) he.2.1
  rw [hg]; exact hp idx hidx hs

private theorem tvASStageCtx.tbl_frame_fp {c : tvASStageCtx} (hc : c.Ok)
    {s1 s2 : MiniState} {acc : Array (Array Bool)}
    (hfr : MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 11) s1 s2)
    (ht : TblMemOk c.cfg s1.mem c.offArr c.lenArr c.E acc) (hp : c.patFresh s1.mem acc) :
    TblMemOk c.cfg s2.mem c.offArr c.lenArr c.E acc ∧ c.patFresh s2.mem acc := by
  have hf : TblFresh c.offArr s1.mem c.offArr c.lenArr c.E acc :=
    ⟨le_rfl, by have := hc.hlen0; omega, fun i hi hs => by
      have := hp i hi hs; have := hc.hlen0
      dsimp only [tvASStageCtx.lo, tvASStageCtx.E, tvASStageCtx.p] at *; omega⟩
  exact ⟨(tvAS_tblMemOk_of_disj hfr (fun _ hx => by
      have := hc.hfps0; have := hc.hoff0; omega) ht hf).1,
    c.patFresh_frame hfr (fun _ hx ⟨h1, _⟩ => by have := hc.hfps0; have := hc.hoff0; omega) ht hp⟩

private theorem tvASStageCtx.tbl_store_entry {c : tvASStageCtx} (hc : c.Ok)
    {s1 s2 s3 : MiniState} {e patPtr patLen : ℕ} {acc : Array (Array Bool)}
    {opt : Option (Array Bool)} (he : e < c.E) (hsz : acc.size = e)
    (ht1 : TblMemOk c.cfg s1.mem c.offArr c.lenArr c.E acc) (hp1 : c.patFresh s1.mem acc)
    (h12 : s1.mem.length ≤ s2.mem.length)
    (hp12 : ∀ idx, idx < s1.mem.length → idx ≠ c.offArr + e → idx ≠ c.cfg.M →
      s2.mem[idx]? = s1.mem[idx]?)
    (hv12 : s2.mem[c.offArr + e]? = some patPtr)
    (h23 : s2.mem.length ≤ s3.mem.length)
    (hp23 : ∀ idx, idx < s2.mem.length → idx ≠ c.lenArr + e → idx ≠ c.cfg.M →
      s3.mem[idx]? = s2.mem[idx]?)
    (hv23 : s3.mem[c.lenArr + e]? = some patLen)
    (hpW : patPtr + patLen < 2 ^ c.cfg.W) (hnone : opt = none → patLen = 0)
    (hsome : ∀ arr, opt = some arr → c.lo ≤ patPtr ∧ patLen = arr.size ∧
      ∀ i, i < arr.size → patPtr + i < s1.mem.length ∧ patPtr + i ≠ c.cfg.M ∧
        s1.mem.getD (patPtr + i) 0 = if arr.getD i false then 1 else 0) :
    TblMemOk c.cfg s3.mem c.offArr c.lenArr c.E (opt.elim acc acc.push) ∧
      c.patFresh s3.mem (opt.elim acc acc.push) := by
  have hM := c.cfg.minAddr_ge
  have hfp := hc.hfp; have hfps0 := hc.hfps0; have hoff0 := hc.hoff0; have hlen0 := hc.hlen0
  have hne : ∀ a, a < s1.mem.length → a ≠ c.offArr + e → a ≠ c.lenArr + e → a ≠ c.cfg.M →
      s3.mem.getD a 0 = s1.mem.getD a 0 := fun a ha ha1 ha2 haM => by
    rw [List.getD_eq_getElem?_getD, hp23 a (lt_of_lt_of_le ha h12) ha2 haM,
      hp12 a ha ha1 haM, ← List.getD_eq_getElem?_getD]
  have hoe : s3.mem.getD (c.offArr + e) 0 = patPtr :=
    getElem?_some_getD ((hp23 (c.offArr + e) (getElem?_some_lt hv12) (by omega)
      (by omega)).trans hv12)
  have hle : s3.mem.getD (c.lenArr + e) 0 = patLen := getElem?_some_getD hv23
  have hget_ne : ∀ idx, idx ≠ e → (opt.elim acc acc.push).getD idx #[] = acc.getD idx #[] :=
    fun _ hidx => tvAS_getD_optElim_ne acc opt #[] (by omega)
  have hget_e : (opt.elim acc acc.push).getD e #[] = opt.elim #[] id :=
    hsz ▸ tvAS_getD_optElim_eq acc opt #[]
  have hent1 := ht1.2.2.1; have hpat1 := ht1.2.2.2
  refine ⟨⟨hc.hoffW, hc.hlenW, fun idx hidx => ?_, fun idx hidx q hq => ?_⟩, fun idx hidx hs => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hent1 idx hidx
    refine ⟨by omega, h2, by omega, h4, ?_, ?_⟩
    · by_cases hie : idx = e
      · subst hie; rw [hle, hget_e]; cases opt with
        | none => simpa [Option.elim] using hnone rfl
        | some arr => exact (hsome arr rfl).2.1
      · rw [hget_ne idx hie, hne _ h3 (by omega) (by omega) h4]; exact h5
    · by_cases hie : idx = e
      · subst hie; rw [hoe, hget_e]; cases opt with
        | none => simp [Option.elim]; omega
        | some arr => dsimp only [Option.elim, id]; rw [← (hsome arr rfl).2.1]; exact hpW
      · rw [hget_ne idx hie, hne _ h1 (by omega) (by omega) h2]; exact h6
  · dsimp only
    by_cases hie : idx = e
    · subst hie; rw [hoe]; rw [hget_e] at hq ⊢
      cases opt with
      | none => simp at hq
      | some arr =>
        obtain ⟨hge, _, hbits⟩ := hsome arr rfl
        obtain ⟨qlt, qne, qv⟩ := hbits q hq
        unfold tvASStageCtx.lo at hge
        exact ⟨by omega, qne, (hne _ qlt (by omega) (by omega) qne).trans qv⟩
    · rw [hget_ne idx hie] at hq ⊢
      have h1 := hent1 idx hidx
      rw [hne _ h1.1 (by omega) (by omega) h1.2.1]
      have hp0 := hpat1 idx hidx q hq; dsimp only at hp0
      have hge := hp1 idx hidx (by omega); unfold tvASStageCtx.lo at hge
      exact ⟨by omega, hp0.2.1, (hne _ hp0.1 (by omega) (by omega) hp0.2.1).trans hp0.2.2⟩
  · by_cases hie : idx = e
    · subst hie; rw [hoe]; rw [hget_e] at hs
      cases opt with
      | none => simp at hs
      | some arr => exact (hsome arr rfl).1
    · rw [hget_ne idx hie] at hs
      have h1 := hent1 idx hidx
      rw [hne _ h1.1 (by omega) (by omega) h1.2.1]
      exact hp1 idx hidx hs

private theorem tvAS_stage_call {lib entSub : List MiniInstr} {entryOff entTime : ℕ}
    (c : tvASStageCtx) (hc : c.Ok)
    (hEnt : MiniSubSpec entSub lib entryOff c.cfg c.dataBits c.witBits
      (TVEntryPre c.cfg c.dataBits) (TVEntryPost c.cfg c.dataBits c.witBits)
      (fun _ => c.entMem) (fun _ => entTime))
    {e patPtr patLen : ℕ} (he : e < c.E) (hok : (c.pref e).1 = true) :
    MiniStateOk lib (tvASCallSet4Prog entryOff tvASStageArgs 7 3 9 10) c.cfg c.dataBits c.witBits
      (fun s => c.stateAt e patPtr patLen 32 s) (fun s1 => ∃ pp pl, c.afterCall e pp pl s1)
      (entTime + 53) := by
  let st := c.pref e
  let r := tvEntryRes c.cfg.M c.x c.w c.p c.j c.stored e st.2.1
  let env0 := tvASStageEnv c.P c.j c.tblsPtr st.2.1 c.opsPtr c.offArr c.lenArr 1 e patPtr patLen
  have henv0 : tvASStageEnv c.P c.j c.tblsPtr st.2.1 c.opsPtr c.offArr c.lenArr
      (if st.1 then 1 else 0) e patPtr patLen = env0 := by simp [st, hok, env0]
  have hW32 := tvAS_twoPow_ge32 c.cfg.hW5
  have hMaxCall : c.s0.mem.length + (c.Δ e + 32) + argsMemCost tvASStageArgs + c.entMem + 50 ≤
      c.cfg.maxMem := by
    have ha : argsMemCost tvASStageArgs = 62 := rfl
    have hmul : (e + 1) * tvASStageStepMem c.entMem ≤ c.E * tvASStageStepMem c.entMem :=
      Nat.mul_le_mul_right _ he
    rw [Nat.succ_mul] at hmul
    have := hc.hmax
    dsimp only [tvASStageBodyMem, tvASStageStepMem, tvASStageCtx.Δ, tvASStageCtx.E,
      tvASStageCtx.p] at *; omega
  intro code hext
  refine (miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by have ht : argsTimeCost tvASStageArgs = 31 := rfl
          change argsTimeCost tvASStageArgs + entTime + 22 ≤ entTime + 53; omega) <|
    tvAS_callSet4 (Mut := c.Mut2) (fp := c.fp) (s0 := c.s0) (vs := c.vs) (cs := c.cs)
      (env := env0) (Δ := c.Δ e + 32) hEnt (fun _ _ _ => tvAS_entryPre_frameFalse)
      (fun _ _ _ _ _ h01 _ => tvAS_entryPost_frame h01)
      (fun _ _ _ _ _ hfp h12 => tvAS_entryPost_set hfp h12)
      (fun _ _ _ _ hpre hpost => by
        rcases hpre with ⟨_, _, _, _, _, _, rfl, _, _, _, _, _, ⟨s, hs, hsh⟩, _, _⟩
        rcases hpost with ⟨_, _, _, _, _, _, hargs, hall⟩
        cases hargs; obtain ⟨pp, pl, hres, _⟩ := hall s hs hsh; exact ⟨_, _, pp, pl, hres⟩)
      7 3 9 10 hMaxCall ?_ ?_) hext
  · intro s ⟨_, hfi, _, hcur', _, _, _⟩
    rw [henv0] at hfi
    have hfrO := tvAS_memFrame_of_alloc hc.horig hc.hfr0 hfi.2.1
    have hdisj : ∀ a, a < c.orig.mem.length → ¬ (c.orig.mem.length ≤ a) := fun _ h => by omega
    have hj' : c.j < (t5Schedule c.p.k).length := hc.hj
    have h4j : 4 * c.j < 2 ^ c.cfg.W := by have := hc.hops.1; omega
    have hopW : c.opsPtr + 4 * c.j < 2 ^ c.cfg.W := by have := hc.hops.2.1; omega
    have has : argsSafe c.cfg c.witBits s.mem env0 tvASStageArgs := by
      simp [tvASStageArgs, argsSafe, MiniExpr.safe, MiniExpr.eval, miniBinEval, MiniBinSafe,
        isMiniBinOp, env0, tvASStageEnv, h4j, hopW]; omega
    have hopEq : (t5Schedule c.p.k)[c.j] = tvOp c.p c.j := by simp [tvOp, hj']
    have hmul : (e + 1) * (2 ^ 30 * tvPatCost c.p) ≤ c.E * (2 ^ 30 * tvPatCost c.p) :=
      Nat.mul_le_mul_right _ he
    rw [Nat.succ_mul] at hmul
    refine ⟨hfi, has, c.P, c.j, c.tblsPtr, e, st.2.1, c.opsPtr + 4 * c.j, rfl,
      tvParamsMemOk_frame hfrO hdisj hc.hP, hc.hv, hc.hj, he, hc.hpv,
      ⟨c.stored, tvAS_storedTbls_frame hfrO hdisj hc.hst, hc.hsh⟩,
      hopEq ▸ tvAS_t5Op_frame hfrO hdisj (hc.hops.2.2 c.j hj'),
      by have := hc.hcur; dsimp only [st, tvASStageCtx.p] at *; omega⟩
  · intro s s1 _ _ pp pl ⟨_, hfi, hlo, hcur', htbl, hpf, hcg⟩ ⟨hfi1, hfr1, hpost⟩
    have hfrO := tvAS_memFrame_of_alloc hc.horig hc.hfr0 hfi.2.1
    have hdisj : ∀ a, a < c.orig.mem.length → ¬ (c.orig.mem.length ≤ a) := fun _ h => by omega
    have hstS := tvAS_storedTbls_frame hfrO hdisj hc.hst
    have hpost' : TVEntryPost c.cfg c.dataBits c.witBits s.mem
        [c.P, c.j, c.tblsPtr, e, st.2.1, c.opsPtr + 4 * c.j] s1.mem _ := hpost
    have hcg1 : c.congrAt (e + 1) := fun st2 hst2 hsh2 => by
      have heqE := hcg st2 hst2 hsh2
      have hst2S := tvAS_storedTbls_frame hfrO hdisj hst2
      have hrEq := tvAS_entryPost_congr hpost' hstS hc.hsh hst2S hsh2
      unfold tvASStageCtx.pref tvASStageCtx.prefOf at heqE ⊢
      rw [tvAS_foldl_range_succ, tvAS_foldl_range_succ, heqE]
      change tvEntryStep c.cfg.M c.x c.w c.p c.j st2 st e =
        tvEntryStep c.cfg.M c.x c.w c.p c.j c.stored st e
      rw [show st = (true, st.2.1, st.2.2) from Prod.ext hok rfl]
      rw [tvAS_entryStep_true, tvAS_entryStep_true]
      dsimp only; rw [hrEq]
    rcases hpost' with ⟨_, _, _, _, _, _, hargs, hall⟩
    cases hargs
    obtain ⟨pp0, pl0, hres, hrcur, hpW, hnone, hsome⟩ := hall c.stored hstS hc.hsh
    cases hres
    have hupd : Function.update (Function.update (Function.update
        (Function.update env0 7 (if r.1 then 1 else 0)) 3 r.2.1) 9 pp) 10 pl =
        tvASStageEnv c.P c.j c.tblsPtr r.2.1 c.opsPtr c.offArr c.lenArr
          (if r.1 then 1 else 0) e pp pl := by funext k; fin_cases k <;> rfl
    rw [hupd] at hfi1
    obtain ⟨htbl1, hpf1⟩ := c.tbl_frame_fp hc hfr1 htbl hpf
    have ha : argsMemCost tvASStageArgs = 62 := rfl
    exact ⟨pp, pl, ⟨hfi1.1, hfi1.2.1, by rw [ha] at hfi1; have := hfi1.2.2; omega⟩,
      le_trans hlo hfr1.1,
      by rw [Nat.succ_mul e]; dsimp only [r, st, tvASStageCtx.p, tvASStageCtx.x,
        tvASStageCtx.w] at hrcur hcur' ⊢; omega, hpW, hnone,
      fun arr harr => ⟨le_trans hlo (hsome arr harr).1, (hsome arr harr).2⟩, htbl1, hpf1, hcg1⟩

private theorem tvAS_stage_stores {lib : List MiniInstr} (c : tvASStageCtx) (hc : c.Ok)
    {e : ℕ} (he : e < c.E) (hok : (c.pref e).1 = true) (pp pl : ℕ) :
    MiniStateOk lib
      (seqMini (seqMini (tvASStageOffAddr.compile 0)
          (seqMini ((MiniExpr.var 9 : MiniExpr 11).compile 1) [⟨.store, 0⟩]))
        (seqMini (tvASStageLenAddr.compile 0)
          (seqMini ((MiniExpr.var 10 : MiniExpr 11).compile 1) [⟨.store, 0⟩])))
      c.cfg c.dataBits c.witBits (c.afterCall e pp pl) (c.afterIf e) 28 := by
  let st := c.pref e
  let r := tvEntryRes c.cfg.M c.x c.w c.p c.j c.stored e st.2.1
  let env1 := tvASStageEnv c.P c.j c.tblsPtr r.2.1 c.opsPtr c.offArr c.lenArr
    (if r.1 then 1 else 0) e pp pl
  have hM := c.cfg.minAddr_ge
  have hmul : (e + 1) * tvASStageStepMem c.entMem ≤ c.E * tvASStageStepMem c.entMem :=
    Nat.mul_le_mul_right _ he
  rw [Nat.succ_mul] at hmul
  have hstep_eq : c.pref (e + 1) = (r.1, r.2.1, r.2.2.elim st.2.2 st.2.2.push) := by
    unfold tvASStageCtx.pref tvASStageCtx.prefOf
    rw [tvAS_foldl_range_succ]
    change tvEntryStep c.cfg.M c.x c.w c.p c.j c.stored st e = _
    have hstEq : st = (true, st.2.1, st.2.2) := Prod.ext hok rfl
    conv_lhs => rw [hstEq]
    rw [tvAS_entryStep_true]
    dsimp only [r]
    cases (tvEntryRes c.cfg.M c.x c.w c.p c.j c.stored e st.2.1).2.2 <;> rfl
  let P2 (s2 : MiniState) := ∃ s1, c.afterCall e pp pl s1 ∧
    FrameInv c.cfg c.Mut2 c.dataBits c.witBits c.fp 11 c.s0 env1 c.vs c.cs
      (c.Δ e + c.entMem + 162) s2 ∧
    s1.mem.length ≤ s2.mem.length ∧
    (∀ idx, idx < s1.mem.length → idx ≠ c.offArr + e → idx ≠ c.cfg.M →
      s2.mem[idx]? = s1.mem[idx]?) ∧
    s2.mem[c.offArr + e]? = some pp
  have hSt1 : MiniStateOk lib _ c.cfg c.dataBits c.witBits (c.afterCall e pp pl) P2 14 :=
    FieldSubroutines.miniStateOk_store (addrE := tvASStageOffAddr) (valE := .var 9)
      (envOf := fun _ => env1) (Δ := c.Δ e + c.entMem + 136)
      (fun s1 h1 => by
        have hm1 := h1.1.2.2; have hlo1 := h1.2.1
        have := hc.hmax; have := hc.hoff0; have := hc.hlen0; have := hc.hfps0; have := hc.hoffW
        dsimp only [tvASStageBodyMem, tvASStageStepMem, tvASStageCtx.Δ, tvASStageCtx.lo,
          tvASStageCtx.E, tvASStageCtx.p] at *
        have hac : tvASStageOffAddr.memCost = 18 := rfl
        have hvc : (MiniExpr.var 9 : MiniExpr 11).memCost = 8 := rfl
        have ev : ∀ m, tvASStageOffAddr.eval c.cfg c.witBits m env1 = c.offArr + e := fun _ => rfl
        have hsafe : tvASStageOffAddr.safe c.cfg c.witBits s1.mem env1 :=
          ⟨tvAS_binAdd, trivial, trivial, by
            dsimp only [MiniBinSafe, MiniExpr.eval, env1, tvASStageEnv]; omega⟩
        refine ⟨h1.1, hsafe, trivial, by omega, ?_, ?_, ?_, ?_⟩
        · rw [ev]
          exact Or.inl (Or.inr ⟨by omega, by dsimp only [tvASStageCtx.E, tvASStageCtx.p]; omega⟩)
        · rw [ev]; omega
        · rw [ev]; omega
        · rw [ev]; omega)
      (fun s1 _ h1 hfi2 _ hpres hv => by
        have h12 := tvAS_len_le_of_pres (by have := h1.1.1.1.hLen; omega) hpres ⟨pp, hv⟩
          (by have := hfi2.1.1.hLen; omega)
        have h2 := hfi2.2.2
        have hac : tvASStageOffAddr.memCost = 18 := rfl
        have hvc : (MiniExpr.var 9 : MiniExpr 11).memCost = 8 := rfl
        exact ⟨s1, h1, ⟨hfi2.1, hfi2.2.1, by omega⟩, h12, hpres, hv⟩)
  have hSt2 : MiniStateOk lib _ c.cfg c.dataBits c.witBits P2 (c.afterIf e) 14 :=
    FieldSubroutines.miniStateOk_store (addrE := tvASStageLenAddr) (valE := .var 10)
      (envOf := fun _ => env1) (Δ := c.Δ e + c.entMem + 162)
      (fun s2 ⟨_, h1, hfi2, hl12, _, _⟩ => by
        have hm2 := hfi2.2.2; have hlo1 := h1.2.1
        have := hc.hmax; have := hc.hoff0; have := hc.hlen0; have := hc.hfps0; have := hc.hlenW
        dsimp only [tvASStageBodyMem, tvASStageStepMem, tvASStageCtx.Δ, tvASStageCtx.lo,
          tvASStageCtx.E, tvASStageCtx.p] at *
        have hac : tvASStageLenAddr.memCost = 18 := rfl
        have hvc : (MiniExpr.var 10 : MiniExpr 11).memCost = 8 := rfl
        have ev : ∀ m, tvASStageLenAddr.eval c.cfg c.witBits m env1 = c.lenArr + e := fun _ => rfl
        have hsafe : tvASStageLenAddr.safe c.cfg c.witBits s2.mem env1 :=
          ⟨tvAS_binAdd, trivial, trivial, by
            dsimp only [MiniBinSafe, MiniExpr.eval, env1, tvASStageEnv]; omega⟩
        refine ⟨hfi2, hsafe, trivial, by omega, ?_, ?_, ?_, ?_⟩
        · rw [ev]
          exact Or.inr ⟨by omega, by dsimp only [tvASStageCtx.E, tvASStageCtx.p]; omega⟩
        · rw [ev]; omega
        · rw [ev]; omega
        · rw [ev]; omega)
      (fun _ _ ⟨_, h1, _, hl12, hp12, hv12⟩ hfi3 _ hp23 hv23 => by
        have hl23 := tvAS_len_le_of_pres (by have := h1.1.1.1.hLen; omega) hp23 ⟨pl, hv23⟩
          (by have := hfi3.1.1.hLen; omega)
        have hsz := (tvAS_stagePref_inv c.cfg.M c.x c.w c.p c.j c.stored c.cur0 e).1 hok
        obtain ⟨htbl3, hpf3⟩ := c.tbl_store_entry hc he hsz h1.2.2.2.2.2.2.1
          h1.2.2.2.2.2.2.2.1 hl12 hp12 hv12 hl23 hp23 hv23 h1.2.2.2.1 h1.2.2.2.2.1
          h1.2.2.2.2.2.1
        have h3 := hfi3.2.2
        have hac : tvASStageLenAddr.memCost = 18 := rfl
        have hvc : (MiniExpr.var 10 : MiniExpr 11).memCost = 8 := rfl
        exact ⟨pp, pl, by
          rw [hstep_eq]
          exact ⟨⟨hfi3.1, hfi3.2.1, by omega⟩,
            by have := h1.2.1; omega, h1.2.2.1, htbl3, hpf3, h1.2.2.2.2.2.2.2.2⟩⟩)
  intro code hext
  exact miniStateOk_seq hSt1 hSt2 hext

private theorem tvAS_stage_loopBody {lib entSub : List MiniInstr} {entryOff entTime : ℕ}
    (c : tvASStageCtx) (hc : c.Ok)
    (hEnt : MiniSubSpec entSub lib entryOff c.cfg c.dataBits c.witBits
      (TVEntryPre c.cfg c.dataBits) (TVEntryPost c.cfg c.dataBits c.witBits)
      (fun _ => c.entMem) (fun _ => entTime)) :
    MiniExecBlockOk lib (tvASStageLoopBody entryOff) c.cfg c.dataBits c.witBits c.BodyPre
      (fun sc s' => c.Inv s' ∧ c.E - readEnv c.fp 11 s' 8 < c.E - readEnv c.fp 11 sc 8)
      (fun _ => tvASStageStepTime entTime) := by
  intro code hext off ms b rem hc' hrel hlen hpc ⟨e, pp, pl, he, hsAt⟩ hcont
  have hre0 : readEnv c.fp 11 ms 8 = e := by rw [miniFrameOk_readEnv_eq hsAt.2.1.1]; rfl
  have hmul : (e + 1) * tvASStageStepMem c.entMem ≤ c.E * tvASStageStepMem c.entMem :=
    Nat.mul_le_mul_right _ he
  rw [Nat.succ_mul] at hmul
  have hIf : MiniStateOk lib
      (seqMini ((MiniExpr.var 7 : MiniExpr 11).compile 0)
        (ifJzMini [] (tvASStageThenCall entryOff)))
      c.cfg c.dataBits c.witBits (fun s => c.stateAt e pp pl 24 s) (c.afterIf e)
      (4 + max 0 (entTime + 81) + 2) :=
    miniStateOk_ifExpr (Mut := c.Mut2) (fp := c.fp) (readEnv c.fp 11) (.var 7) c.vs c.cs
      (fun _ ⟨_, hfi, _⟩ => by
        rw [miniFrameOk_readEnv_eq hfi.1]
        have := hc.hmax; have := hfi.2.2
        dsimp only [tvASStageBodyMem, tvASStageStepMem, tvASStageCtx.Δ, tvASStageCtx.E,
          tvASStageCtx.p, MiniExpr.memCost] at *
        exact ⟨hfi.1, trivial, by omega⟩)
      (miniStateOk_mono
        (fun s hs => by
          obtain ⟨_, ⟨_, hfi0, hlo, hcur', htbl, hpf, hcg⟩, hev, hf1, hfr01, hm1⟩ := hs
          rw [miniFrameOk_readEnv_eq hfi0.1] at hev hf1
          have hokF : (c.pref e).1 = false := by
            cases h : (c.pref e).1 <;> simp [h, MiniExpr.eval, tvASStageEnv] at hev ⊢
          have hstep : c.pref (e + 1) = c.pref e := by
            set st := c.pref e
            have hstEq : st = (false, st.2.1, st.2.2) := Prod.ext hokF rfl
            unfold tvASStageCtx.pref tvASStageCtx.prefOf
            rw [tvAS_foldl_range_succ]
            change tvEntryStep c.cfg.M c.x c.w c.p c.j c.stored st e = st
            rw [hstEq, tvAS_entryStep_false]
          have hcg1 : c.congrAt (e + 1) := fun st2 hst2 hsh2 => by
            have heq := hcg st2 hst2 hsh2
            set st := c.pref e
            have hstEq : st = (false, st.2.1, st.2.2) := Prod.ext hokF rfl
            unfold tvASStageCtx.prefOf at heq
            unfold tvASStageCtx.pref tvASStageCtx.prefOf
            rw [tvAS_foldl_range_succ, tvAS_foldl_range_succ, heq]
            change tvEntryStep c.cfg.M c.x c.w c.p c.j st2 st e =
              tvEntryStep c.cfg.M c.x c.w c.p c.j c.stored st e
            rw [hstEq, tvAS_entryStep_false, tvAS_entryStep_false]
          have hcm : (e + 1) * (2 ^ 30 * tvPatCost c.p) =
              e * (2 ^ 30 * tvPatCost c.p) + 2 ^ 30 * tvPatCost c.p := Nat.succ_mul _ _
          refine ⟨pp, pl, ?_⟩
          rw [hstep]
          exact ⟨⟨hf1, memFrame_false_to_frameMut hfi0.2.1 hfr01,
              by have := hfi0.2.2; dsimp only [MiniExpr.memCost] at hm1; omega⟩,
            le_trans hlo hfr01.1, by omega, tblMemOk_frameFalse hfr01 htbl,
            c.patFresh_frame hfr01 (fun _ h => h.elim) htbl hpf, hcg1⟩)
        (fun _ h => h) le_rfl miniStateOk_nil)
      (miniStateOk_mono
        (fun s hs => by
          obtain ⟨_, ⟨_, hfi0, hlo, hcur', htbl, hpf, hcg⟩, hev, hf1, hfr01, hm1⟩ := hs
          rw [miniFrameOk_readEnv_eq hfi0.1] at hev hf1
          have hokT : (c.pref e).1 = true := by
            cases h : (c.pref e).1 <;> simp [h, MiniExpr.eval, tvASStageEnv] at hev ⊢
          exact ⟨hokT, le_of_lt he,
            ⟨hf1, memFrame_false_to_frameMut hfi0.2.1 hfr01,
              by have := hfi0.2.2; dsimp only [MiniExpr.memCost] at hm1; omega⟩,
            le_trans hlo hfr01.1, hcur', tblMemOk_frameFalse hfr01 htbl,
            c.patFresh_frame hfr01 (fun _ h => h.elim) htbl hpf, hcg⟩)
        (fun _ h => h) le_rfl
        (miniStateOk_of_pure fun hokT =>
          miniStateOk_seq (tvAS_stage_call c hc hEnt he hokT)
            (miniStateOk_exists_elim fun pp' => miniStateOk_exists_elim fun pl' =>
              tvAS_stage_stores c hc he hokT pp' pl')))
      (fun _ ⟨_, _, hfi, _⟩ => by
        have := hc.hmax; have := hfi.2.2
        dsimp only [tvASStageBodyMem, tvASStageStepMem, tvASStageCtx.Δ, tvASStageCtx.E,
          tvASStageCtx.p] at *
        exact ⟨hfi.1.1.hLen, by omega⟩)
      (fun _ p ⟨pp', pl', hfi, hrest⟩ => ⟨pp', pl', frameInv_with_pc p hfi, hrest⟩)
  have hInc : MiniStateOk lib (seqMini (tvASStageIncE.compile 0) (setLocalProg 0 8))
      c.cfg c.dataBits c.witBits (c.afterIf e)
      (fun s' => c.Inv s' ∧ c.E - readEnv c.fp 11 s' 8 < c.E - e) 11 :=
    miniStateOk_exists_elim fun pp' => miniStateOk_exists_elim fun pl' =>
    let st1 := c.pref (e + 1)
    let envA := tvASStageEnv c.P c.j c.tblsPtr st1.2.1 c.opsPtr c.offArr c.lenArr
      (if st1.1 then 1 else 0) e pp' pl'
    miniStateOk_setVar (i := 8) (e := tvASStageIncE) (envOf := fun _ => envA)
      (Δ := c.Δ e + c.entMem + 200)
      (fun s ⟨hfi, _⟩ => by
        have hW32 := tvAS_twoPow_ge32 c.cfg.hW5
        have hEW := (tvA_D ⟨hc.hW.2, hc.hv⟩).2.2
        have := hc.hmax; have := hfi.2.2
        have hic : tvASStageIncE.memCost = 12 := rfl
        dsimp only [tvASStageBodyMem, tvASStageStepMem, tvASStageCtx.Δ, tvASStageCtx.E,
          tvASStageCtx.p] at *
        have hsafe : tvASStageIncE.safe c.cfg c.witBits s.mem envA :=
          ⟨tvAS_binAdd, trivial, by dsimp only [MiniExpr.safe]; omega, by
            dsimp only [MiniBinSafe, MiniExpr.eval, envA, tvASStageEnv]; omega⟩
        exact ⟨hfi, hsafe, by omega⟩)
      (fun _ s' ⟨_, hlo, hcur1, htbl, hpf, hcg1⟩ hfi' hfr' => by
        have hupd : Function.update envA 8 (e + 1) =
            tvASStageEnv c.P c.j c.tblsPtr st1.2.1 c.opsPtr c.offArr c.lenArr
              (if st1.1 then 1 else 0) (e + 1) pp' pl' := by funext k; fin_cases k <;> rfl
        dsimp only [tvASStageIncE, MiniExpr.eval, miniBinEval, envA, tvASStageEnv] at hfi'
        rw [hupd] at hfi'
        have hre1 : readEnv c.fp 11 s' 8 = e + 1 := by rw [miniFrameOk_readEnv_eq hfi'.1]; rfl
        obtain ⟨htbl', hpf'⟩ := c.tbl_frame_fp hc hfr' htbl hpf
        refine ⟨⟨e + 1, pp', pl', he, ⟨hfi'.1, hfi'.2.1, ?_⟩,
          le_trans hlo hfr'.1, hcur1, htbl', hpf', hcg1⟩, by omega⟩
        have := hfi'.2.2
        dsimp only [tvASStageCtx.Δ, tvASStageStepMem, tvASStageIncE, MiniExpr.memCost] at *
        rw [Nat.succ_mul e]; omega)
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => by rwa [hre0])
    (by unfold tvASStageStepTime; omega) (miniStateOk_seq hIf hInc))
    hext hc' hrel hlen hpc hsAt hcont

private theorem tvAS_stage_tail {lib entSub : List MiniInstr} {entryOff entTime : ℕ}
    (c : tvASStageCtx) (hc : c.Ok)
    (hEnt : MiniSubSpec entSub lib entryOff c.cfg c.dataBits c.witBits
      (TVEntryPre c.cfg c.dataBits) (TVEntryPost c.cfg c.dataBits c.witBits)
      (fun _ => c.entMem) (fun _ => entTime)) :
    MiniStateOk lib
      (seqMini (whileMini (tvASStageCond.compile 0) (tvASStageLoopBody entryOff))
        (tvASReturn4Prog (K := 11) 7 3 5 6))
      c.cfg c.dataBits c.witBits c.Inv
      (fun s' => ∃ res, MiniMachineOk c.cfg c.Mut0 c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
        MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 11) c.s0 s' ∧
        s'.mem.length ≤ c.s0.mem.length + tvASStageBodyMem c.cfg.M c.entMem ∧
        TVStagePost c.cfg c.dataBits c.witBits c.orig.mem
          [c.P, c.j, c.tblsPtr, c.cur0, c.opsPtr] s'.mem res)
      ((c.E + 1) * (12 + tvASStageStepTime entTime + 2) + 21) := by
  let Post (s : MiniState) := ∃ pp pl, c.stateAt c.E pp pl 24 s
  have hWhile : MiniStateOk lib (whileMini (tvASStageCond.compile 0) (tvASStageLoopBody entryOff))
      c.cfg c.dataBits c.witBits c.Inv Post ((c.E + 1) * (12 + tvASStageStepTime entTime + 2)) :=
    miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
      (fun _ _ => Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.sub_le _ _))) <|
    miniStateOk_whileExpr c.Inv c.BodyPre Post (fun s => c.E - readEnv c.fp 11 s 8)
      (readEnv c.fp 11) tvASStageCond (tvASStageStepTime entTime) c.vs c.cs
      (fun _ ⟨e, pp, pl, he, hfi, _⟩ => by
        rw [miniFrameOk_readEnv_eq hfi.1]
        have hfrO := tvAS_memFrame_of_alloc hc.horig hc.hfr0 hfi.2.1
        have hP := tvParamsMemOk_frame hfrO (fun _ h => by omega) hc.hP
        let envE := tvASStageEnv c.P c.j c.tblsPtr (c.pref e).2.1 c.opsPtr c.offArr c.lenArr
          (if (c.pref e).1 then 1 else 0) e pp pl
        have hsl := slotE_eval_safe (witBits := c.witBits) (iP := 0) (env := envE) (P := c.P)
          (p := c.p) rfl hP (i := 14) (by decide)
        have hmul := Nat.mul_le_mul_right (tvASStageStepMem c.entMem) he
        have := hc.hmax; have := hfi.2.2
        have hcc : tvASStageCond.memCost = 24 := rfl
        dsimp only [tvASStageBodyMem, tvASStageCtx.Δ, tvASStageCtx.E, tvASStageCtx.p] at *
        refine ⟨hfi.1, ?_, by omega⟩
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl rfl)))))))))), trivial, hsl.2, trivial⟩)
      (tvAS_stage_loopBody c hc hEnt)
      (fun s _ ⟨e, pp, pl, he, hfi, hlo, hcur', htbl, hpf, hcg⟩ hfr01 hm1 hf1 hev => by
        rw [miniFrameOk_readEnv_eq hfi.1] at hev hf1
        have hfrO := tvAS_memFrame_of_alloc hc.horig hc.hfr0 hfi.2.1
        have hP := tvParamsMemOk_frame hfrO (fun _ h => by omega) hc.hP
        let envE := tvASStageEnv c.P c.j c.tblsPtr (c.pref e).2.1 c.opsPtr c.offArr c.lenArr
          (if (c.pref e).1 then 1 else 0) e pp pl
        have hsl := (slotE_eval_safe (witBits := c.witBits) (iP := 0) (env := envE) (P := c.P)
          (p := c.p) rfl hP (i := 14) (by decide)).1
        have hlt : ¬ e < c.E := by
          simp only [tvASStageCond, MiniExpr.eval, miniBinEval] at hev
          change (if e < (slotE (K := 11) 0 14).eval c.cfg c.witBits s.mem envE then 1 else 0) = 0
            at hev
          rw [hsl] at hev
          change (if e < c.E then 1 else 0) = 0 at hev
          by_contra h; rw [if_pos h] at hev; exact Nat.one_ne_zero hev
        have heq : e = c.E := by omega
        subst heq
        exact ⟨pp, pl, le_rfl, ⟨hf1, memFrame_false_to_frameMut hfi.2.1 hfr01,
          by have := hfi.2.2; have hcc : tvASStageCond.memCost = 24 := rfl; omega⟩,
          le_trans hlo hfr01.1, hcur', tblMemOk_frameFalse hfr01 htbl,
          c.patFresh_frame hfr01 (fun _ h => h.elim) htbl hpf, hcg⟩)
      (fun s s1 ⟨e, pp, pl, he, hfi, hlo, hcur', htbl, hpf, hcg⟩ hfr01 hm1 hf1 hev => by
        rw [miniFrameOk_readEnv_eq hfi.1] at hev hf1
        have hfrO := tvAS_memFrame_of_alloc hc.horig hc.hfr0 hfi.2.1
        have hP := tvParamsMemOk_frame hfrO (fun _ h => by omega) hc.hP
        let envE := tvASStageEnv c.P c.j c.tblsPtr (c.pref e).2.1 c.opsPtr c.offArr c.lenArr
          (if (c.pref e).1 then 1 else 0) e pp pl
        have hsl := (slotE_eval_safe (witBits := c.witBits) (iP := 0) (env := envE) (P := c.P)
          (p := c.p) rfl hP (i := 14) (by decide)).1
        have hlt : e < c.E := by
          simp only [tvASStageCond, MiniExpr.eval, miniBinEval] at hev
          change (if e < (slotE (K := 11) 0 14).eval c.cfg c.witBits s.mem envE then 1 else 0) ≠ 0
            at hev
          rw [hsl] at hev
          change (if e < c.E then 1 else 0) ≠ 0 at hev
          by_contra h; rw [if_neg h] at hev; exact hev rfl
        have hr0 : readEnv c.fp 11 s 8 = e := by rw [miniFrameOk_readEnv_eq hfi.1]; rfl
        have hr1 : readEnv c.fp 11 s1 8 = e := by rw [miniFrameOk_readEnv_eq hf1]; rfl
        exact ⟨⟨e, pp, pl, hlt, he, ⟨hf1, memFrame_false_to_frameMut hfi.2.1 hfr01,
            by have := hfi.2.2; have hcc : tvASStageCond.memCost = 24 := rfl; omega⟩,
          le_trans hlo hfr01.1, hcur', tblMemOk_frameFalse hfr01 htbl,
          c.patFresh_frame hfr01 (fun _ h => h.elim) htbl hpf, hcg⟩, by omega⟩)
      (fun _ _ _ ⟨e, _, _, he, hfi, _⟩ => by
        have hmul := Nat.mul_le_mul_right (tvASStageStepMem c.entMem) he
        have := hc.hmax; have := hfi.2.2
        dsimp only [tvASStageBodyMem, tvASStageCtx.Δ, tvASStageCtx.E, tvASStageCtx.p] at *
        exact ⟨hfi.1.1.hLen, by omega⟩)
      (fun _ p ⟨e, pp, pl, hlt, he, hfi, hr⟩ => ⟨e, pp, pl, hlt, he, frameInv_with_pc p hfi, hr⟩)
      (fun _ _ => rfl)
      (fun _ p ⟨e, pp, pl, he, hfi, hr⟩ => ⟨e, pp, pl, he, frameInv_with_pc p hfi, hr⟩)
      (fun _ p ⟨pp, pl, he, hfi, hr⟩ => ⟨pp, pl, he, frameInv_with_pc p hfi, hr⟩)
      (fun _ ⟨e, _, _, hlt, _, hfi, _⟩ => by
        rw [miniFrameOk_readEnv_eq hfi.1]; dsimp only [tvASStageEnv]; omega)
  have hRet : MiniStateOk lib (tvASReturn4Prog (K := 11) 7 3 5 6) c.cfg c.dataBits c.witBits Post
      (fun s' => ∃ res, MiniMachineOk c.cfg c.Mut0 c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
        MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 11) c.s0 s' ∧
        s'.mem.length ≤ c.s0.mem.length + tvASStageBodyMem c.cfg.M c.entMem ∧
        TVStagePost c.cfg c.dataBits c.witBits c.orig.mem
          [c.P, c.j, c.tblsPtr, c.cur0, c.opsPtr] s'.mem res) 21 := by
    refine miniStateOk_exists_elim fun pp => miniStateOk_exists_elim fun pl => ?_
    intro code hext
    refine (miniStateOk_mono (fun _ h => h) (fun s' ⟨res, hok, hfr, hml, hpm⟩ =>
      ⟨res, hok, hfr, by
        have hD : c.Δ c.E + 24 + 48 ≤ tvASStageBodyMem c.cfg.M c.entMem := by
          dsimp only [tvASStageBodyMem, tvASStageCtx.Δ, tvASStageCtx.E, tvASStageCtx.p]; omega
        omega, hpm⟩) le_rfl <|
      tvAS_return4 (Mut := c.Mut2) (OrigMut := c.Mut0) (Δ := c.Δ c.E + 24)
        (env := tvASStageEnv c.P c.j c.tblsPtr (c.pref c.E).2.1 c.opsPtr c.offArr c.lenArr
          (if (c.pref c.E).1 then 1 else 0) c.E pp pl) 7 3 5 6
        (P := fun s => c.stateAt c.E pp pl 24 s)
        (Post := TVStagePost c.cfg c.dataBits c.witBits c.orig.mem
          [c.P, c.j, c.tblsPtr, c.cur0, c.opsPtr])
        (fun _ ha => Or.inl (Or.inl ha)) hc.hBound
        (by have := hc.hmax
            have hD : c.Δ c.E + 24 + 56 ≤ tvASStageBodyMem c.cfg.M c.entMem := by
              dsimp only [tvASStageBodyMem, tvASStageCtx.Δ, tvASStageCtx.E, tvASStageCtx.p]; omega
            omega)
        (fun _ hs => hs.2.1)
        (fun _ _ ⟨_, _, _, hcur', htbl, hpf, hcg⟩ hfr => by
          refine ⟨c.P, c.j, c.tblsPtr, c.cur0, c.opsPtr, rfl, fun st hst hsh => ?_⟩
          have heq := hcg st hst hsh
          have hr : tvStageRes c.cfg.M c.x c.w c.p c.j st c.cur0 = c.pref c.E := heq
          refine ⟨c.offArr, c.lenArr, ?_, ?_, ?_, ?_⟩
          · simp [tvASStageEnv, hr]
          · rw [hr]; exact hcur'
          · rw [hr]; exact tblMemOk_frameFalse hfr htbl
          · rw [hr]
            have hpf' := c.patFresh_frame hfr (fun _ h => h.elim) htbl hpf
            have h0 := hc.horig; have hf := hc.hfps0; have ho := hc.hoff0; have hl := hc.hlen0
            exact ⟨by omega, by omega, fun e he hs => by
              have := hpf' e he hs; dsimp only [tvASStageCtx.lo] at this; omega⟩)) hext
  intro code hext
  exact miniStateOk_seq hWhile hRet hext

/-- Stage initialization (`ok := 1`) followed by the entry loop and 4-value return. -/
private theorem tvAS_stage_setOkAndTail {lib entSub : List MiniInstr} {entryOff entTime : ℕ}
    (c : tvASStageCtx)
    (hEnt : MiniSubSpec entSub lib entryOff c.cfg c.dataBits c.witBits
      (TVEntryPre c.cfg c.dataBits) (TVEntryPost c.cfg c.dataBits c.witBits)
      (fun _ => c.entMem) (fun _ => entTime))
    (hW : TVAuditWidth c.cfg) (hfp : c.cfg.minAddr ≤ c.fp) (horig : c.orig.mem.length + 2 = c.fp)
    (hfps0 : c.fp + 11 ≤ c.s0.mem.length)
    (hBound : ∀ a, c.Mut0 a → c.cfg.minAddr ≤ a ∧ a < c.fp)
    (hfr0 : MemFrame c.cfg.M (fun _ => False) c.orig c.s0)
    (hP : TVParamsMemOk c.cfg c.orig.mem c.P c.p) (hv : tvValid c.cfg.M c.p)
    (hj : c.j < c.p.J) (hpv : tvParamsValid c.cfg.M c.x c.p = true)
    (hst0 : StoredTblsMemOk c.cfg c.orig.mem c.tblsPtr c.j c.E c.stored)
    (hsh0 : TVStoredShape c.cfg c.dataBits c.j c.stored)
    (hops : T5OpsMemOk c.cfg c.orig.mem c.opsPtr (t5Schedule c.p.k))
    (hcur : c.cur0 + c.E * (2 ^ 30 * tvPatCost c.p) < 2 ^ c.cfg.W)
    (hmax : c.s0.mem.length + tvASStageBodyMem c.cfg.M c.entMem ≤ c.cfg.maxMem)
    (hoa0 : c.s0.mem.length ≤ c.offArr) (hla0 : c.offArr + c.E ≤ c.lenArr) :
    MiniStateOk lib
      (seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 11).compile 0) (setLocalProg 0 7)) <|
        seqMini (whileMini (tvASStageCond.compile 0) (tvASStageLoopBody entryOff)) <|
          tvASReturn4Prog (K := 11) 7 3 5 6)
      c.cfg c.dataBits c.witBits
      (fun s2 => c.lenArr + c.E ≤ s2.mem.length ∧
        FrameInv c.cfg c.Mut2 c.dataBits c.witBits c.fp 11 c.s0
          (tvASStageEnv c.P c.j c.tblsPtr c.cur0 c.opsPtr c.offArr c.lenArr 0 0 0 0)
          c.vs c.cs (2 * c.E + 52) s2 ∧
        (∀ idx, idx < c.E → s2.mem[c.offArr + idx]? = some 0) ∧
        (∀ idx, idx < c.E → s2.mem[c.lenArr + idx]? = some 0))
      (fun s' => ∃ res, MiniMachineOk c.cfg c.Mut0 c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
        MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 11) c.s0 s' ∧
        s'.mem.length ≤ c.s0.mem.length + tvASStageBodyMem c.cfg.M c.entMem ∧
        TVStagePost c.cfg c.dataBits c.witBits c.orig.mem
          [c.P, c.j, c.tblsPtr, c.cur0, c.opsPtr] s'.mem res)
      (6 + ((c.E + 1) * (12 + tvASStageStepTime entTime + 2) + 21)) := by
  have hM := c.cfg.minAddr_ge
  have hW32 := tvAS_twoPow_ge32 c.cfg.hW5
  have hBM : 2 * c.E + 52 + 30 ≤ tvASStageBodyMem c.cfg.M c.entMem := by
    dsimp only [tvASStageBodyMem, tvASStageCtx.E, tvASStageCtx.p]; omega
  let envI := tvASStageEnv c.P c.j c.tblsPtr c.cur0 c.opsPtr c.offArr c.lenArr 0 0 0 0
  have hSetOk : MiniStateOk lib
      (seqMini ((MiniExpr.const 1 : MiniExpr 11).compile 0) (setLocalProg 0 7))
      c.cfg c.dataBits c.witBits
      (fun s2 => c.lenArr + c.E ≤ s2.mem.length ∧
        FrameInv c.cfg c.Mut2 c.dataBits c.witBits c.fp 11 c.s0 envI c.vs c.cs
          (2 * c.E + 52) s2 ∧
        (∀ idx, idx < c.E → s2.mem[c.offArr + idx]? = some 0) ∧
        (∀ idx, idx < c.E → s2.mem[c.lenArr + idx]? = some 0)) c.Inv 6 :=
    miniStateOk_setVar (Mut := c.Mut2) (fp := c.fp) (s0 := c.s0) (vs := c.vs) (cs := c.cs)
      (i := 7) (e := .const 1) (envOf := fun _ => envI) (Δ := 2 * c.E + 52)
      (fun _ ⟨_, hfi, _⟩ => by
        have h2 := hfi.2.2
        have mc : (MiniExpr.const 1 : MiniExpr 11).memCost = 2 := rfl
        exact ⟨hfi, by dsimp only [MiniExpr.safe]; omega, by omega⟩)
      (fun _ s3 ⟨hlaE, _, hzo, hzl⟩ hfi3 hfr23 => by
        have hupd : Function.update envI 7 1 =
            tvASStageEnv c.P c.j c.tblsPtr c.cur0 c.opsPtr c.offArr c.lenArr 1 0 0 0 := by
          funext k; fin_cases k <;> rfl
        dsimp only [MiniExpr.eval] at hfi3
        rw [hupd] at hfi3
        have hl3 := le_trans hlaE hfr23.1
        have h2 := hfi3.2.2
        have mc : (MiniExpr.const 1 : MiniExpr 11).memCost = 2 := rfl
        have hltW : s3.mem.length < 2 ^ c.cfg.W := lt_of_le_of_lt (by omega) c.cfg.hMaxW
        have hΔ0 : c.Δ 0 = 2 * c.E + 80 := by simp only [tvASStageCtx.Δ, Nat.zero_mul, Nat.add_zero]
        have hp0 : c.pref 0 = (true, c.cur0, #[]) := by
          simp [tvASStageCtx.pref, tvASStageCtx.prefOf]
        refine ⟨0, 0, 0, Nat.zero_le _, ⟨hfi3.1, hfi3.2.1, by omega⟩,
          hl3, by rw [hp0]; simp, ?_, fun _ _ hs => by rw [hp0] at hs; simp at hs,
          fun _ _ _ => by simp only [tvASStageCtx.pref, tvASStageCtx.prefOf, List.range_zero,
            List.foldl_nil]⟩
        rw [hp0]
        exact tvAS_tblMemOk_zero (offPtr := c.offArr) (lenPtr := c.lenArr) (entries := c.E)
          (by omega) (by omega) (by omega)
          (fun idx hidx => ⟨by omega,
            (hfr23.2 (c.offArr + idx) (by omega) (by omega) (by omega)).trans (hzo idx hidx)⟩)
          (fun idx hidx => ⟨by omega,
            (hfr23.2 (c.lenArr + idx) (by omega) (by omega) (by omega)).trans (hzl idx hidx)⟩))
  have hTail : MiniStateOk lib
      (seqMini (whileMini (tvASStageCond.compile 0) (tvASStageLoopBody entryOff))
        (tvASReturn4Prog (K := 11) 7 3 5 6))
      c.cfg c.dataBits c.witBits c.Inv
      (fun s' => ∃ res, MiniMachineOk c.cfg c.Mut0 c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
        MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 11) c.s0 s' ∧
        s'.mem.length ≤ c.s0.mem.length + tvASStageBodyMem c.cfg.M c.entMem ∧
        TVStagePost c.cfg c.dataBits c.witBits c.orig.mem
          [c.P, c.j, c.tblsPtr, c.cur0, c.opsPtr] s'.mem res)
      ((c.E + 1) * (12 + tvASStageStepTime entTime + 2) + 21) := by
    intro c' he' o' m' b' rm' hc' hr' hl' hp' hinv hct'
    have hltW : m'.mem.length < 2 ^ c.cfg.W := by
      obtain ⟨e, _, _, he, hfi, _⟩ := hinv
      have hm1 : e * tvASStageStepMem c.entMem ≤ c.E * tvASStageStepMem c.entMem :=
        Nat.mul_le_mul_right _ he
      have h2 := hfi.2.2
      dsimp only [tvASStageBodyMem, tvASStageCtx.Δ, tvASStageCtx.E, tvASStageCtx.p] at hm1 h2 hmax
      exact lt_of_le_of_lt (by omega) c.cfg.hMaxW
    have hlo : c.lenArr + c.E ≤ m'.mem.length := by
      obtain ⟨_, _, _, _, _, hlo, _⟩ := hinv; exact hlo
    have hcOk : c.Ok := ⟨hW, hfp, horig, hfps0, hBound, hfr0, hP, hv, hj, hpv, hst0, hsh0,
      hops, hcur, hmax, hoa0, hla0, by omega, by omega⟩
    exact tvAS_stage_tail c hcOk hEnt he' hc' hr' hl' hp' hinv hct'
  intro c1 he1
  exact miniStateOk_seq hSetOk hTail he1

/-- Stage subroutine spec: `[P, j, tblsPtr, cur, opsPtr] → [ok, cur', offArr, lenArr]`. -/
theorem tvStage_execOk {lib : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {entSub : List MiniInstr} {entryOff entMem entTime : ℕ}
    (hEnt : MiniSubSpec entSub lib entryOff cfg dataBits witBits
      (TVEntryPre cfg dataBits) (TVEntryPost cfg dataBits witBits)
      (fun _ => entMem) (fun _ => entTime))
    (hW : TVAuditWidth cfg) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (tvStageCode entryOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          TVStagePre cfg dataBits s.mem args ∧
          s.mem.length + tvStageMem cfg.M entMem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvStageMem cfg.M entMem ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          TVStagePost cfg dataBits witBits s.mem args s'.mem res)
        (fun _ => tvStageTime cfg.M entTime) := by
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 5) (K := 11)
    (fun _ => tvASStageBodyMem cfg.M entMem) (fun _ => tvASStageBodyTime cfg.M entTime)
    (body := tvASStageBody entryOff) (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (PreMem := TVStagePre cfg dataBits) (PostMem := TVStagePost cfg dataBits witBits)
    (by decide) (fun _ _ ⟨_, _, _, _, _, h, _⟩ => by rw [h]; rfl) ?_
  intro Mut0 _ vs cs fp orig s0 _ hfp horig hfps0 hBound hfr0 hpre
  rcases hpre with ⟨P, j, tp, cur0, ops, rfl, hP, hv, hj, hpv, ⟨st0, hst0, hsh0⟩, hops, hcur⟩
  set p := tvParams cfg.M
  set E := p.tblEntries
  have hEpos := tvAS_tblEntries_pos cfg.M
  have hM := cfg.minAddr_ge
  have hW32 := tvAS_twoPow_ge32 cfg.hW5
  let env0 : Fin 11 → ℕ := fun k => ([P, j, tp, cur0, ops] : List ℕ).getD k.1 0
  let Final (s' : MiniState) := ∃ res, MiniMachineOk cfg Mut0 dataBits witBits s' (res ++ vs) cs ∧
    MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 11) s0 s' ∧
    s'.mem.length ≤ s0.mem.length + tvASStageBodyMem cfg.M entMem ∧
    TVStagePost cfg dataBits witBits orig.mem [P, j, tp, cur0, ops] s'.mem res
  intro code hext off ms b rem hc hrel hlen hpc ⟨hfi0, hmax0⟩ hcont
  have hmax : s0.mem.length + tvASStageBodyMem cfg.M entMem ≤ cfg.maxMem := by
    have := hfi0.2.1.1; omega
  let P1 (s1 : MiniState) := ∃ oa, s0.mem.length ≤ oa ∧ oa + E ≤ s1.mem.length ∧
    FrameInv cfg (fun a => Mut0 a ∨ (oa ≤ a ∧ a < oa + E)) dataBits witBits fp 11 s0
      (tvASStageEnv P j tp cur0 ops oa 0 0 0 0 0) vs cs (E + 26) s1 ∧
    ∀ idx, idx < E → s1.mem[oa + idx]? = some 0
  have hA1 : MiniStateOk lib _ cfg dataBits witBits
      (fun s => FrameInv cfg Mut0 dataBits witBits fp 11 s0 env0 vs cs 0 s) P1 13 :=
    CoreSubroutines.miniStateOk_allocSet (i := 5) (lenE := slotE 0 14) (envOf := fun _ => env0)
      (Δ := 0)
      (fun _ hfi => by
        have hfrO := tvAS_memFrame_of_alloc horig hfr0 hfi.2.1
        have hPs := tvParamsMemOk_frame hfrO (fun _ h => by omega) hP
        have hsl := slotE_eval_safe (witBits := witBits) (iP := 0) (env := env0) (P := P)
          (p := p) rfl hPs (i := 14) (by decide)
        refine ⟨hfi, hsl.2, ?_⟩
        rw [hsl.1]; change _ + E + 14 + 18 ≤ _
        have := hfi.2.2; dsimp only [tvASStageBodyMem, E, p] at *; omega)
      (fun _ _ oa hfi hle _ hfi1 _ hz => by
        have hfrO := tvAS_memFrame_of_alloc horig hfr0 hfi.2.1
        have hPs := tvParamsMemOk_frame hfrO (fun _ h => by omega) hP
        have hsl : (slotE (K := 11) 0 14).eval cfg witBits _ env0 = E :=
          (slotE_eval_safe (witBits := witBits) (iP := 0) (env := env0) (P := P)
            (p := p) rfl hPs (i := 14) (by decide)).1
        rw [hsl] at hfi1 hz
        have hupd : Function.update env0 5 oa = tvASStageEnv P j tp cur0 ops oa 0 0 0 0 0 := by
          funext k; fin_cases k <;> rfl
        rw [hupd] at hfi1
        exact ⟨oa, le_trans hfi.2.1.1 hle, tvAS_alloc_end_le hEpos hz,
          ⟨hfi1.1, hfi1.2.1, by
            have h1 := hfi1.2.2; have sc : (slotE (K := 11) 0 14).memCost = 14 := rfl; omega⟩, hz⟩)
  have hRest : MiniStateOk lib
      (seqMini (seqMini ((slotE (K := 11) 0 14).compile 0)
          (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 6))) <|
        seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 11).compile 0) (setLocalProg 0 7)) <|
        seqMini (whileMini (tvASStageCond.compile 0) (tvASStageLoopBody entryOff)) <|
          tvASReturn4Prog (K := 11) 7 3 5 6)
      cfg dataBits witBits P1 Final
      (13 + (6 + ((E + 1) * (12 + tvASStageStepTime entTime + 2) + 21))) := by
    refine miniStateOk_exists_elim fun oa => miniStateOk_of_pure fun hoa0 => ?_
    let Mut1 (a : ℕ) := Mut0 a ∨ (oa ≤ a ∧ a < oa + E)
    let P2 (s2 : MiniState) := ∃ la, oa + E ≤ la ∧ la + E ≤ s2.mem.length ∧
      FrameInv cfg (fun a => Mut1 a ∨ (la ≤ a ∧ a < la + E)) dataBits witBits fp 11 s0
        (tvASStageEnv P j tp cur0 ops oa la 0 0 0 0) vs cs (2 * E + 52) s2 ∧
      (∀ idx, idx < E → s2.mem[oa + idx]? = some 0) ∧
      (∀ idx, idx < E → s2.mem[la + idx]? = some 0)
    have hA2 : MiniStateOk lib _ cfg dataBits witBits
        (fun s1 => oa + E ≤ s1.mem.length ∧
          FrameInv cfg Mut1 dataBits witBits fp 11 s0
            (tvASStageEnv P j tp cur0 ops oa 0 0 0 0 0) vs cs (E + 26) s1 ∧
          ∀ idx, idx < E → s1.mem[oa + idx]? = some 0) P2 13 :=
      CoreSubroutines.miniStateOk_allocSet (i := 6) (lenE := slotE 0 14)
        (envOf := fun _ => tvASStageEnv P j tp cur0 ops oa 0 0 0 0 0) (Δ := E + 26)
        (fun _ ⟨_, hfi, _⟩ => by
          have hfrO := tvAS_memFrame_of_alloc horig hfr0 hfi.2.1
          have hPs := tvParamsMemOk_frame hfrO (fun _ h => by omega) hP
          have hsl := slotE_eval_safe (witBits := witBits) (iP := 0)
            (env := tvASStageEnv P j tp cur0 ops oa 0 0 0 0 0) (P := P) (p := p) rfl hPs
            (i := 14) (by decide)
          refine ⟨hfi, hsl.2, ?_⟩
          rw [hsl.1]; change _ + E + 14 + 18 ≤ _
          have := hfi.2.2; dsimp only [tvASStageBodyMem, E, p] at *; omega)
        (fun _ _ la ⟨hoaE, hfi, hzo⟩ hle _ hfi2 hfr12 hzl => by
          have hfrO := tvAS_memFrame_of_alloc horig hfr0 hfi.2.1
          have hPs := tvParamsMemOk_frame hfrO (fun _ h => by omega) hP
          have hsl : (slotE (K := 11) 0 14).eval cfg witBits _
              (tvASStageEnv P j tp cur0 ops oa 0 0 0 0 0) = E :=
            (slotE_eval_safe (witBits := witBits) (iP := 0)
              (env := tvASStageEnv P j tp cur0 ops oa 0 0 0 0 0) (P := P) (p := p) rfl hPs
              (i := 14) (by decide)).1
          rw [hsl] at hfi2 hzl
          have hupd : Function.update (tvASStageEnv P j tp cur0 ops oa 0 0 0 0 0) 6 la =
              tvASStageEnv P j tp cur0 ops oa la 0 0 0 0 := by funext k; fin_cases k <;> rfl
          rw [hupd] at hfi2
          exact ⟨la, le_trans hoaE hle, tvAS_alloc_end_le hEpos hzl,
            ⟨hfi2.1, hfi2.2.1, by
              have h2 := hfi2.2.2; have sc : (slotE (K := 11) 0 14).memCost = 14 := rfl; omega⟩,
            fun idx hidx => (hfr12.2 _ (by omega) (by omega) (by omega)).trans (hzo idx hidx),
            hzl⟩)
    have hAfter : MiniStateOk lib
        (seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 11).compile 0) (setLocalProg 0 7)) <|
          seqMini (whileMini (tvASStageCond.compile 0) (tvASStageLoopBody entryOff)) <|
            tvASReturn4Prog (K := 11) 7 3 5 6)
        cfg dataBits witBits P2 Final
        (6 + ((E + 1) * (12 + tvASStageStepTime entTime + 2) + 21)) := by
      refine miniStateOk_exists_elim fun la => miniStateOk_of_pure fun hla0 => ?_
      exact tvAS_stage_setOkAndTail
        ⟨cfg, dataBits, witBits, Mut0, vs, cs, fp, orig, s0, entMem, P, j, tp, cur0, ops, st0,
          oa, la⟩
        hEnt hW hfp horig hfps0 hBound hfr0 hP hv hj hpv hst0 hsh0 hops hcur hmax hoa0 hla0
    intro c1 he1; exact miniStateOk_seq hA2 hAfter he1
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by dsimp only [tvASStageBodyTime, E, p]; omega) (miniStateOk_seq hA1 hRest))
    hext hc hrel hlen hpc hfi0 hcont

end Stage

/-! ## Audit subroutine (`tvAuditCode`) -/

section Audit

attribute [local irreducible] t5Schedule natRoot200 Nat.clog findIrredF2 readBigEndian

/-- Per-slot init memory overhead in `tvAuditCode`. -/
def tvASAuditInitStepMem : ℕ := 160
/-- Per-stage memory overhead in `tvAuditCode`. -/
def tvASAuditStepMem (stMem : ℕ) : ℕ := stMem + 300

/-- Body memory overhead of `tvAuditCode`. -/
def tvASAuditBodyMem (M stMem : ℕ) : ℕ :=
  let p := tvParams M
  p.tblEntries + 2 * p.J + p.J * tvASAuditInitStepMem + p.J * tvASAuditStepMem stMem + 400

/-- Memory overhead of `tvAuditCode` given `stageOff`'s memory overhead `stMem`. -/
def tvAuditMem (M stMem : ℕ) : ℕ := 12 + 4 + 14 * 3 + tvASAuditBodyMem M stMem

/-- Per-slot init step bound in `tvAuditCode`. -/
def tvASAuditInitStepTime : ℕ := 60
/-- Per-stage step bound in `tvAuditCode`. -/
def tvASAuditStepTime (stTime : ℕ) : ℕ := stTime + 120

/-- Body step bound of `tvAuditCode`. -/
def tvASAuditBodyTime (M stTime : ℕ) : ℕ :=
  let p := tvParams M
  200 + (p.J + 1) * (11 + tvASAuditInitStepTime + 2) +
    (p.J + 1) * (11 + tvASAuditStepTime stTime + 2)

/-- Step bound of `tvAuditCode` given `stageOff`'s step bound `stTime`. -/
def tvAuditTime (M stTime : ℕ) : ℕ := 2 + 6 * 3 + tvASAuditBodyTime M stTime

def tvASAuditN : MiniExpr 12 := .bin .add (.var 1) (.const 1)
def tvASAudit2N : MiniExpr 12 := .bin .mul (.const 2) tvASAuditN
def tvASAuditInitCond : MiniExpr 12 := .bin .lt (.var 5) tvASAuditN
def tvASAuditSlot0 (v : Fin 12) : MiniExpr 12 :=
  .bin .add (.var 4) (.bin .mul (.const 2) (.var v))
def tvASAuditSlot1 (v : Fin 12) : MiniExpr 12 :=
  .bin .add (tvASAuditSlot0 v) (.const 1)
def tvASAuditInc (v : Fin 12) : MiniExpr 12 := .bin .add (.var v) (.const 1)
def tvASAuditStageCond : MiniExpr 12 := .bin .lt (.var 11) tvASAuditN
def tvASAuditArgs : List (MiniExpr 12) := [.var 0, .var 11, .var 4, .var 6, .var 2]

def tvASAuditInitBody : List MiniInstr :=
  seqMini (seqMini ((tvASAuditSlot0 5).compile 0)
      (seqMini ((MiniExpr.var 3 : MiniExpr 12).compile 1) [⟨.store, 0⟩])) <|
  seqMini (seqMini ((tvASAuditSlot1 5).compile 0)
      (seqMini ((MiniExpr.var 3 : MiniExpr 12).compile 1) [⟨.store, 0⟩])) <|
    seqMini ((tvASAuditInc 5).compile 0) (setLocalProg 0 5)

def tvASAuditThenCall (stageOff : ℕ) : List MiniInstr :=
  seqMini (tvASCallSet4Prog stageOff tvASAuditArgs 7 6 8 9) <|
  seqMini (seqMini ((tvASAuditSlot0 11).compile 0)
      (seqMini ((MiniExpr.var 8 : MiniExpr 12).compile 1) [⟨.store, 0⟩])) <|
    seqMini ((tvASAuditSlot1 11).compile 0)
      (seqMini ((MiniExpr.var 9 : MiniExpr 12).compile 1) [⟨.store, 0⟩])

def tvASAuditLoopBody (stageOff : ℕ) : List MiniInstr :=
  seqMini (seqMini ((MiniExpr.var 7 : MiniExpr 12).compile 0)
      (ifJzMini [] (tvASAuditThenCall stageOff))) <|
    seqMini ((tvASAuditInc 11).compile 0) (setLocalProg 0 11)

def tvASAuditEpilogue : List MiniInstr :=
  seqMini (seqMini ((MiniExpr.const 3 : MiniExpr 12).compile 0)
      (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 10))) <|
  seqMini (seqMini ((MiniExpr.var 10 : MiniExpr 12).compile 0)
      (seqMini ((MiniExpr.var 7 : MiniExpr 12).compile 1) [⟨.store, 0⟩])) <|
  seqMini (seqMini ((MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 12).compile 0)
      (seqMini ((MiniExpr.var 6 : MiniExpr 12).compile 1) [⟨.store, 0⟩])) <|
  seqMini (seqMini ((MiniExpr.bin .add (.var 10) (.const 2) : MiniExpr 12).compile 0)
      (seqMini ((MiniExpr.var 4 : MiniExpr 12).compile 1) [⟨.store, 0⟩])) <|
    seqMini ((MiniExpr.var 10 : MiniExpr 12).compile 0) freeFrameProg

def tvASAuditBody (stageOff : ℕ) : List MiniInstr :=
  seqMini (seqMini ((slotE (K := 12) 0 14).compile 0)
      (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 3))) <|
  seqMini (seqMini (tvASAudit2N.compile 0)
      (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 4))) <|
  seqMini (whileMini (tvASAuditInitCond.compile 0) tvASAuditInitBody) <|
  seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 12).compile 0) (setLocalProg 0 7)) <|
  seqMini (whileMini (tvASAuditStageCond.compile 0) (tvASAuditLoopBody stageOff)) <|
    tvASAuditEpilogue

/-- `MiniVM` subroutine for the full stage audit: args `[P, stop, opsPtr]`, returns `[outPtr]`
pointing to `[auditOk, wCursor, tblsPtr]`. -/
def tvAuditCode (stageOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 3 12) (tvASAuditBody stageOff)

private def tvASAuditEnv (P stop opsPtr Z tbls i cur ok offArr lenArr outPtr j : ℕ) :
    Fin 12 → ℕ
  | ⟨0, _⟩ => P
  | ⟨1, _⟩ => stop
  | ⟨2, _⟩ => opsPtr
  | ⟨3, _⟩ => Z
  | ⟨4, _⟩ => tbls
  | ⟨5, _⟩ => i
  | ⟨6, _⟩ => cur
  | ⟨7, _⟩ => ok
  | ⟨8, _⟩ => offArr
  | ⟨9, _⟩ => lenArr
  | ⟨10, _⟩ => outPtr
  | ⟨11, _⟩ => j

private structure tvASAuditCtx where
  cfg : MiniCfg
  dataBits : ℕ → Bool
  witBits : ℕ → Bool
  Mut0 : ℕ → Prop
  vs : List ℕ
  cs : List ℕ
  fp : ℕ
  orig : MiniState
  s0 : MiniState
  stMem : ℕ
  P : ℕ
  stop : ℕ
  opsPtr : ℕ
  Z : ℕ
  tbls : ℕ

private abbrev tvASAuditCtx.p (c : tvASAuditCtx) : TVParams := tvParams c.cfg.M
private abbrev tvASAuditCtx.E (c : tvASAuditCtx) : ℕ := c.p.tblEntries
private abbrev tvASAuditCtx.N (c : tvASAuditCtx) : ℕ := c.stop + 1
private abbrev tvASAuditCtx.x (c : tvASAuditCtx) : Fin c.cfg.M → Bool := tvDataX c.cfg c.dataBits
private abbrev tvASAuditCtx.w (c : tvASAuditCtx) : List Bool := tvWitList c.cfg c.witBits
private abbrev tvASAuditCtx.lo (c : tvASAuditCtx) : ℕ := c.tbls + 2 * c.N

private def tvASAuditCtx.Mut2 (c : tvASAuditCtx) (a : ℕ) : Prop :=
  (c.Mut0 a ∨ (c.Z ≤ a ∧ a < c.Z + c.E)) ∨ (c.tbls ≤ a ∧ a < c.tbls + 2 * c.N)

private def tvASAuditCtx.pref (c : tvASAuditCtx) (j : ℕ) :
    Bool × ℕ × Array (Array (Array Bool)) :=
  (List.range j).foldl (tvStageStep c.cfg.M c.x c.w c.p) (true, 0, Array.mkEmpty c.N)

private def tvASAuditCtx.base (c : tvASAuditCtx) : ℕ :=
  c.E + 2 * c.N + 100 + c.N * tvASAuditInitStepMem

private def tvASAuditCtx.Δ (c : tvASAuditCtx) (j : ℕ) : ℕ :=
  c.base + j * tvASAuditStepMem c.stMem

private structure tvASAuditCtx.Ok (c : tvASAuditCtx) : Prop where
  hW : TVAuditWidth c.cfg
  hfp : c.cfg.minAddr ≤ c.fp
  horig : c.orig.mem.length + 2 = c.fp
  hfps0 : c.fp + 12 ≤ c.s0.mem.length
  hBound : ∀ a, c.Mut0 a → c.cfg.minAddr ≤ a ∧ a < c.fp
  hfr0 : MemFrame c.cfg.M (fun _ => False) c.orig c.s0
  hP : TVParamsMemOk c.cfg c.orig.mem c.P c.p
  hv : tvValid c.cfg.M c.p
  hstop : c.stop < c.p.J
  hpv : tvParamsValid c.cfg.M c.x c.p = true
  hops : T5OpsMemOk c.cfg c.orig.mem c.opsPtr (t5Schedule c.p.k)
  hmax : c.s0.mem.length + tvASAuditBodyMem c.cfg.M c.stMem ≤ c.cfg.maxMem
  hZ0 : c.s0.mem.length ≤ c.Z
  ht0 : c.Z + c.E ≤ c.tbls
  htW : c.tbls + 2 * c.N < 2 ^ c.cfg.W
  hZW : c.Z + c.E < 2 ^ c.cfg.W

private def tvASAuditCtx.slotDisj (c : tvASAuditCtx) (mem : List ℕ) (j' : ℕ)
    (tbl : Array (Array Bool)) : Prop :=
  (mem.getD (c.tbls + 2 * j') 0 = c.Z ∧ mem.getD (c.tbls + 2 * j' + 1) 0 = c.Z ∧ tbl = #[]) ∨
  TblFresh c.lo mem (mem.getD (c.tbls + 2 * j') 0) (mem.getD (c.tbls + 2 * j' + 1) 0) c.E tbl

private def tvASAuditCtx.initAt (c : tvASAuditCtx) (i Δextra : ℕ) (s : MiniState) : Prop :=
  i ≤ c.N ∧
  FrameInv c.cfg c.Mut2 c.dataBits c.witBits c.fp 12 c.s0
    (tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls i 0 0 0 0 0 0)
    c.vs c.cs (c.E + 2 * c.N + 60 + i * tvASAuditInitStepMem + Δextra) s ∧
  c.lo ≤ s.mem.length ∧
  TblMemOk c.cfg s.mem c.Z c.Z c.E #[] ∧
  ∀ k, k < i → s.mem[c.tbls + 2 * k]? = some c.Z ∧ s.mem[c.tbls + 2 * k + 1]? = some c.Z

private def tvASAuditCtx.stageAt (c : tvASAuditCtx) (j oa la Δextra : ℕ) (s : MiniState) : Prop :=
  let st := c.pref j
  j ≤ c.N ∧
  FrameInv c.cfg c.Mut2 c.dataBits c.witBits c.fp 12 c.s0
    (tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N st.2.1 (if st.1 then 1 else 0) oa la 0 j)
    c.vs c.cs (c.Δ j + Δextra) s ∧
  c.lo ≤ s.mem.length ∧
  st.2.1 ≤ j * (c.E * (2 ^ 30 * tvPatCost c.p)) ∧
  StoredTblsMemOk c.cfg s.mem c.tbls c.N c.E st.2.2 ∧
  ∀ j', j' < c.N → c.slotDisj s.mem j' (st.2.2.getD j' #[])

private def tvASAuditCtx.afterIf (c : tvASAuditCtx) (j : ℕ) (s : MiniState) : Prop :=
  ∃ oa la,
    let st1 := c.pref (j + 1)
    FrameInv c.cfg c.Mut2 c.dataBits c.witBits c.fp 12 c.s0
      (tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N st1.2.1 (if st1.1 then 1 else 0)
        oa la 0 j)
      c.vs c.cs (c.Δ j + c.stMem + 200) s ∧
    c.lo ≤ s.mem.length ∧
    st1.2.1 ≤ (j + 1) * (c.E * (2 ^ 30 * tvPatCost c.p)) ∧
    StoredTblsMemOk c.cfg s.mem c.tbls c.N c.E st1.2.2 ∧
    ∀ j', j' < c.N → c.slotDisj s.mem j' (st1.2.2.getD j' #[])

private def tvASAuditCtx.afterCall (c : tvASAuditCtx) (j oa la : ℕ) (s1 : MiniState) : Prop :=
  let st := c.pref j
  let r := tvStageRes c.cfg.M c.x c.w c.p j st.2.2 st.2.1
  FrameInv c.cfg c.Mut2 c.dataBits c.witBits c.fp 12 c.s0
    (tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N r.2.1 (if r.1 then 1 else 0) oa la 0 j)
    c.vs c.cs (c.Δ j + c.stMem + 120) s1 ∧
  c.lo ≤ s1.mem.length ∧
  r.2.1 ≤ (j + 1) * (c.E * (2 ^ 30 * tvPatCost c.p)) ∧
  TblMemOk c.cfg s1.mem oa la c.E r.2.2 ∧
  TblFresh c.lo s1.mem oa la c.E r.2.2 ∧
  StoredTblsMemOk c.cfg s1.mem c.tbls c.N c.E st.2.2 ∧
  ∀ j', j' < c.N → c.slotDisj s1.mem j' (st.2.2.getD j' #[])

private theorem tvASAuditCtx.stored_frame_fp {c : tvASAuditCtx} (hc : c.Ok) {s1 s2 : MiniState}
    {tbls : Array (Array (Array Bool))}
    (hfr : MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 12) s1 s2)
    (hs : StoredTblsMemOk c.cfg s1.mem c.tbls c.N c.E tbls)
    (hd : ∀ j', j' < c.N → c.slotDisj s1.mem j' (tbls.getD j' #[])) :
    StoredTblsMemOk c.cfg s2.mem c.tbls c.N c.E tbls ∧
      ∀ j', j' < c.N → c.slotDisj s2.mem j' (tbls.getD j' #[]) := by
  have hf := hc.hfps0; have hz := hc.hZ0; have ht := hc.ht0
  have hget : ∀ j', j' < c.N →
      s2.mem.getD (c.tbls + 2 * j') 0 = s1.mem.getD (c.tbls + 2 * j') 0 ∧
      s2.mem.getD (c.tbls + 2 * j' + 1) 0 = s1.mem.getD (c.tbls + 2 * j' + 1) 0 := by
    intro j' hj'
    obtain ⟨hlt, hn0, hn1, _⟩ := hs.2 j' hj'
    exact ⟨tvAS_getD_of_frame hfr (by omega) (by omega) hn0,
      tvAS_getD_of_frame hfr hlt (by omega) hn1⟩
  refine ⟨⟨hs.1, fun j' hj' => ?_⟩, fun j' hj' => ?_⟩
  · obtain ⟨hlt, hn0, hn1, htbl⟩ := hs.2 j' hj'
    obtain ⟨g0, g1⟩ := hget j' hj'
    refine ⟨lt_of_lt_of_le hlt hfr.1, hn0, hn1, ?_⟩
    rw [g0, g1]
    rcases hd j' hj' with ⟨e0, e1, et⟩ | hfresh
    · rw [e0, e1, et] at htbl ⊢
      exact tvAS_tblMemOk_of_range_disj hfr (fun _ hx ⟨h1, _⟩ => by omega) htbl
    · exact (tvAS_tblMemOk_of_disj hfr (fun _ hx => by
        unfold tvASAuditCtx.lo; omega) htbl hfresh).1
  · obtain ⟨g0, g1⟩ := hget j' hj'
    unfold tvASAuditCtx.slotDisj; rw [g0, g1]
    rcases hd j' hj' with h1 | hfresh
    · exact Or.inl h1
    · have htbl := (hs.2 j' hj').2.2.2
      exact Or.inr (tvAS_tblMemOk_of_disj hfr (fun _ hx => by
        unfold tvASAuditCtx.lo; omega) htbl hfresh).2

private theorem tvASAuditCtx.bodyMem_bound {c : tvASAuditCtx} (hc : c.Ok) :
    c.E + 2 * c.N + c.N * tvASAuditInitStepMem + c.N * tvASAuditStepMem c.stMem + 400 ≤
      tvASAuditBodyMem c.cfg.M c.stMem := by
  have hNJ : c.N ≤ c.p.J := hc.hstop
  have h1 := Nat.mul_le_mul_right tvASAuditInitStepMem hNJ
  have h2 := Nat.mul_le_mul_right (tvASAuditStepMem c.stMem) hNJ
  dsimp only [tvASAuditBodyMem, tvASAuditCtx.E, tvASAuditCtx.p, tvASAuditCtx.N] at *; omega

private theorem tvASAuditCtx.init_body {c : tvASAuditCtx} (hc : c.Ok) {lib : List MiniInstr} :
    MiniExecBlockOk lib tvASAuditInitBody c.cfg c.dataBits c.witBits
      (fun s => ∃ i, i < c.N ∧ c.initAt i 22 s)
      (fun sc s' => (∃ i, c.initAt i 0 s') ∧
        c.N - readEnv c.fp 12 s' 5 < c.N - readEnv c.fp 12 sc 5)
      (fun _ => tvASAuditInitStepTime) := by
  intro code hext off ms b rem hc' hrel hlen hpc ⟨i, hi, hiAt⟩ hcont
  have hre0 : readEnv c.fp 12 ms 5 = i := by rw [miniFrameOk_readEnv_eq hiAt.2.1.1]; rfl
  have hM := c.cfg.minAddr_ge; have hW32 := tvAS_twoPow_ge32 c.cfg.hW5
  have hbm := c.bodyMem_bound hc; have hmax := hc.hmax
  have hmul : (i + 1) * tvASAuditInitStepMem ≤ c.N * tvASAuditInitStepMem :=
    Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hmul
  let env0 := tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls i 0 0 0 0 0 0
  let Δ0 := c.E + 2 * c.N + 60 + i * tvASAuditInitStepMem + 22
  let P1 (s1 : MiniState) := FrameInv c.cfg c.Mut2 c.dataBits c.witBits c.fp 12 c.s0
      env0 c.vs c.cs (Δ0 + 30) s1 ∧ c.lo ≤ s1.mem.length ∧
    TblMemOk c.cfg s1.mem c.Z c.Z c.E #[] ∧
    (∀ k, k < i → s1.mem[c.tbls + 2 * k]? = some c.Z ∧ s1.mem[c.tbls + 2 * k + 1]? = some c.Z) ∧
    s1.mem[c.tbls + 2 * i]? = some c.Z
  let P2 (s2 : MiniState) := FrameInv c.cfg c.Mut2 c.dataBits c.witBits c.fp 12 c.s0
      env0 c.vs c.cs (Δ0 + 64) s2 ∧ c.lo ≤ s2.mem.length ∧
    TblMemOk c.cfg s2.mem c.Z c.Z c.E #[] ∧
    (∀ k, k < i + 1 → s2.mem[c.tbls + 2 * k]? = some c.Z ∧ s2.mem[c.tbls + 2 * k + 1]? = some c.Z)
  have hS1 : MiniStateOk lib _ c.cfg c.dataBits c.witBits (c.initAt i 22) P1 16 :=
    FieldSubroutines.miniStateOk_store (addrE := tvASAuditSlot0 5) (valE := .var 3)
      (envOf := fun _ => env0) (Δ := Δ0)
      (fun _ h => by
        have := h.2.1.2.2; have := h.2.2.1; have := hc.hfps0; have := hc.hZ0; have := hc.ht0
        have := hc.htW
        dsimp only [tvASAuditInitStepMem, tvASAuditCtx.lo, Δ0] at *
        have ac : (tvASAuditSlot0 5).memCost = 22 := rfl
        have vc : (MiniExpr.var 3 : MiniExpr 12).memCost = 8 := rfl
        have ev : ∀ m, (tvASAuditSlot0 5).eval c.cfg c.witBits m env0 = c.tbls + 2 * i :=
          fun _ => rfl
        refine ⟨h.2.1, by simp [tvASAuditSlot0, MiniExpr.safe, MiniExpr.eval, miniBinEval,
            MiniBinSafe, isMiniBinOp, env0, tvASAuditEnv]; omega,
          trivial, by omega, ?_, ?_, ?_, ?_⟩
        · rw [ev]; exact Or.inr ⟨by omega, by omega⟩
        · rw [ev]; omega
        · rw [ev]; omega
        · rw [ev]; omega)
      (fun s _ h hfi1 _ hpres hv => by
        have ev : (tvASAuditSlot0 5).eval c.cfg c.witBits s.mem env0 = c.tbls + 2 * i := rfl
        rw [ev] at hpres hv
        have hl1 := tvAS_len_le_of_pres (by have := h.2.1.1.1.hLen; omega) hpres ⟨c.Z, hv⟩
          (by have := hfi1.1.1.hLen; omega)
        have hfr : MemFrame c.cfg.M (fun a => a = c.tbls + 2 * i) s _ := ⟨hl1, hpres⟩
        have := hc.hfp; have := hc.hfps0; have := hc.hZ0; have := hc.ht0
        have h1 := hfi1.2.2
        have ac : (tvASAuditSlot0 5).memCost = 22 := rfl
        have vc : (MiniExpr.var 3 : MiniExpr 12).memCost = 8 := rfl
        refine ⟨⟨hfi1.1, hfi1.2.1, by omega⟩, le_trans h.2.2.1 hl1,
          tvAS_tblMemOk_of_range_disj hfr (fun _ hx ⟨_, _⟩ => by omega) h.2.2.2.1,
          fun k hk => ?_, hv⟩
        obtain ⟨a, b⟩ := h.2.2.2.2 k hk
        exact ⟨(hpres _ (getElem?_some_lt a) (by omega) (by omega)).trans a,
          (hpres _ (getElem?_some_lt b) (by omega) (by omega)).trans b⟩)
  have hS2 : MiniStateOk lib _ c.cfg c.dataBits c.witBits P1 P2 18 :=
    FieldSubroutines.miniStateOk_store (addrE := tvASAuditSlot1 5) (valE := .var 3)
      (envOf := fun _ => env0) (Δ := Δ0 + 30)
      (fun _ h => by
        have := h.1.2.2; have := h.2.1; have := hc.hfps0; have := hc.hZ0; have := hc.ht0
        have := hc.htW; have := c.cfg.hW5
        dsimp only [tvASAuditInitStepMem, tvASAuditCtx.lo, Δ0] at *
        have ac : (tvASAuditSlot1 5).memCost = 26 := rfl
        have vc : (MiniExpr.var 3 : MiniExpr 12).memCost = 8 := rfl
        have ev : ∀ m, (tvASAuditSlot1 5).eval c.cfg c.witBits m env0 = c.tbls + 2 * i + 1 :=
          fun _ => rfl
        refine ⟨h.1, by simp [tvASAuditSlot1, tvASAuditSlot0, MiniExpr.safe, MiniExpr.eval,
            miniBinEval, MiniBinSafe, isMiniBinOp, env0, tvASAuditEnv]; omega,
          trivial, by omega, ?_, ?_, ?_, ?_⟩
        · rw [ev]; exact Or.inr ⟨by omega, by omega⟩
        · rw [ev]; omega
        · rw [ev]; omega
        · rw [ev]; omega)
      (fun s _ h hfi2 _ hpres hv => by
        have ev : (tvASAuditSlot1 5).eval c.cfg c.witBits s.mem env0 = c.tbls + 2 * i + 1 := rfl
        rw [ev] at hpres hv
        have hl2 := tvAS_len_le_of_pres (by have := h.1.1.1.hLen; omega) hpres ⟨c.Z, hv⟩
          (by have := hfi2.1.1.hLen; omega)
        have hfr : MemFrame c.cfg.M (fun a => a = c.tbls + 2 * i + 1) s _ := ⟨hl2, hpres⟩
        have := hc.hfp; have := hc.hfps0; have := hc.hZ0; have := hc.ht0
        have h2 := hfi2.2.2
        have ac : (tvASAuditSlot1 5).memCost = 26 := rfl
        have vc : (MiniExpr.var 3 : MiniExpr 12).memCost = 8 := rfl
        refine ⟨⟨hfi2.1, hfi2.2.1, by omega⟩, le_trans h.2.1 hl2,
          tvAS_tblMemOk_of_range_disj hfr (fun _ hx ⟨_, _⟩ => by omega) h.2.2.1, fun k hk => ?_⟩
        by_cases hki : k < i
        · obtain ⟨a, b⟩ := h.2.2.2.1 k hki
          exact ⟨(hpres _ (getElem?_some_lt a) (by omega) (by omega)).trans a,
            (hpres _ (getElem?_some_lt b) (by omega) (by omega)).trans b⟩
        · have : k = i := by omega
          subst this
          exact ⟨(hpres _ (getElem?_some_lt h.2.2.2.2) (by omega) (by omega)).trans h.2.2.2.2, hv⟩)
  have hInc : MiniStateOk lib _ c.cfg c.dataBits c.witBits P2
      (fun s' => (∃ i', c.initAt i' 0 s') ∧ c.N - readEnv c.fp 12 s' 5 < c.N - i) 11 :=
    miniStateOk_setVar (i := 5) (e := tvASAuditInc 5) (envOf := fun _ => env0) (Δ := Δ0 + 64)
      (fun s h => by
        have := h.1.2.2; have hsb := (tvAS_stop_bounds ⟨hc.hW.2, hc.hv⟩ hc.hstop).1
        have ic : (tvASAuditInc 5).memCost = 12 := rfl
        dsimp only [tvASAuditInitStepMem, tvASAuditCtx.N, tvASAuditCtx.E, tvASAuditCtx.p, Δ0] at *
        have hsafe : (tvASAuditInc 5).safe c.cfg c.witBits s.mem env0 :=
          ⟨tvAS_binAdd, trivial, by dsimp only [MiniExpr.safe]; omega, by
            dsimp only [MiniBinSafe, MiniExpr.eval, env0, tvASAuditEnv]; omega⟩
        exact ⟨h.1, hsafe, by omega⟩)
      (fun _ s' ⟨_, hlo, hZ, hks⟩ hfi' hfr' => by
        have hupd : Function.update env0 5 (i + 1) =
            tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls (i + 1) 0 0 0 0 0 0 := by
          funext k; fin_cases k <;> rfl
        dsimp only [tvASAuditInc, MiniExpr.eval, miniBinEval, env0, tvASAuditEnv] at hfi'
        rw [hupd] at hfi'
        have := hc.hfp; have := hc.hfps0; have := hc.hZ0; have := hc.ht0
        refine ⟨⟨i + 1, hi, ⟨hfi'.1, hfi'.2.1, ?_⟩, le_trans hlo hfr'.1,
          tvAS_tblMemOk_of_range_disj hfr' (fun _ hx ⟨_, _⟩ => by omega) hZ, fun k hk => ?_⟩, ?_⟩
        · have := hfi'.2.2; have ic : (tvASAuditInc 5).memCost = 12 := rfl
          dsimp only [tvASAuditInc] at ic
          dsimp only [Δ0, tvASAuditInitStepMem] at *
          rw [Nat.succ_mul]; omega
        · obtain ⟨a, b⟩ := hks k hk
          exact ⟨(hfr'.2 _ (getElem?_some_lt a) (by omega) (by omega)).trans a,
            (hfr'.2 _ (getElem?_some_lt b) (by omega) (by omega)).trans b⟩
        · rw [miniFrameOk_readEnv_eq hfi'.1]; dsimp only [tvASAuditEnv]; omega)
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => by rwa [hre0])
    (by unfold tvASAuditInitStepTime; omega) (miniStateOk_seq hS1 (miniStateOk_seq hS2 hInc)))
    hext hc' hrel hlen hpc hiAt hcont

private theorem tvASAuditCtx.init_loop {c : tvASAuditCtx} (hc : c.Ok) {lib : List MiniInstr} :
    MiniStateOk lib (whileMini (tvASAuditInitCond.compile 0) tvASAuditInitBody)
      c.cfg c.dataBits c.witBits (fun s => ∃ i, c.initAt i 0 s) (c.initAt c.N 22)
      ((c.N + 1) * (11 + tvASAuditInitStepTime + 2)) :=
  miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
    (fun _ _ => Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.sub_le _ _))) <|
  miniStateOk_whileExpr (fun s => ∃ i, c.initAt i 0 s)
    (fun s => ∃ i, i < c.N ∧ c.initAt i 22 s) (c.initAt c.N 22)
    (fun s => c.N - readEnv c.fp 12 s 5) (readEnv c.fp 12) tvASAuditInitCond
    tvASAuditInitStepTime c.vs c.cs
    (fun _ ⟨i, hi, hfi, _⟩ => by
      rw [miniFrameOk_readEnv_eq hfi.1]
      have hW32 := tvAS_twoPow_ge32 c.cfg.hW5
      have hsb := (tvAS_stop_bounds ⟨hc.hW.2, hc.hv⟩ hc.hstop).1
      have hbm := c.bodyMem_bound hc; have hmax := hc.hmax; have := hfi.2.2
      have hmul := Nat.mul_le_mul_right tvASAuditInitStepMem hi
      have cc : tvASAuditInitCond.memCost = 22 := rfl
      refine ⟨hfi.1, ?_, by omega⟩
      exact ⟨tvAS_binLt, trivial, ⟨tvAS_binAdd, trivial, by dsimp only [MiniExpr.safe]; omega,
        by dsimp only [MiniBinSafe, MiniExpr.eval, tvASAuditEnv]; omega⟩, trivial⟩)
    (c.init_body hc)
    (fun _ _ ⟨i, hi, hfi, hlo, hZ, hks⟩ hfr hm1 hf1 hev => by
        rw [miniFrameOk_readEnv_eq hfi.1] at hev hf1
        have hlt : ¬ i < c.N := by
          change (if i < c.N then 1 else 0) = 0 at hev
          by_contra h; simp [h] at hev
        have heq : i = c.N := by omega
        subst heq
        have hM := c.cfg.minAddr_ge; have := hc.hfp; have := hc.hfps0
        have := hc.hZ0; have := hc.ht0; have := hfi.2.2
        have cc : tvASAuditInitCond.memCost = 22 := rfl
        refine ⟨le_rfl, ⟨hf1, memFrame_false_to_frameMut hfi.2.1 hfr, by omega⟩,
          le_trans hlo hfr.1, tblMemOk_frameFalse hfr hZ, fun k hk => ?_⟩
        obtain ⟨a, b⟩ := hks k hk
        exact ⟨(hfr.2 _ (getElem?_some_lt a) (fun h => h) (by omega)).trans a,
          (hfr.2 _ (getElem?_some_lt b) (fun h => h) (by omega)).trans b⟩)
      (fun s s1 ⟨i, hi, hfi, hlo, hZ, hks⟩ hfr hm1 hf1 hev => by
        rw [miniFrameOk_readEnv_eq hfi.1] at hev hf1
        have hlt : i < c.N := by
          change (if i < c.N then 1 else 0) ≠ 0 at hev
          by_contra h; simp [h] at hev
        have hM := c.cfg.minAddr_ge; have := hc.hfp; have := hc.hfps0
        have := hc.hZ0; have := hc.ht0; have := hfi.2.2
        have cc : tvASAuditInitCond.memCost = 22 := rfl
        have r0 : readEnv c.fp 12 s 5 = i := by rw [miniFrameOk_readEnv_eq hfi.1]; rfl
        have r1 : readEnv c.fp 12 s1 5 = i := by rw [miniFrameOk_readEnv_eq hf1]; rfl
        refine ⟨⟨i, hlt, hi, ⟨hf1, memFrame_false_to_frameMut hfi.2.1 hfr, by omega⟩,
          le_trans hlo hfr.1, tblMemOk_frameFalse hfr hZ, fun k hk => ?_⟩, by omega⟩
        obtain ⟨a, b⟩ := hks k hk
        exact ⟨(hfr.2 _ (getElem?_some_lt a) (fun h => h) (by omega)).trans a,
          (hfr.2 _ (getElem?_some_lt b) (fun h => h) (by omega)).trans b⟩)
    (fun _ _ _ ⟨i, hi, hfi, _⟩ => by
      have hbm := c.bodyMem_bound hc; have hmax := hc.hmax; have := hfi.2.2
      have hmul := Nat.mul_le_mul_right tvASAuditInitStepMem hi
      exact ⟨hfi.1.1.hLen, by omega⟩)
    (fun _ p ⟨i, hlt, hi, hfi, hr⟩ => ⟨i, hlt, hi, frameInv_with_pc p hfi, hr⟩)
    (fun _ _ => rfl)
    (fun _ p ⟨i, hi, hfi, hr⟩ => ⟨i, hi, frameInv_with_pc p hfi, hr⟩)
    (fun _ p ⟨hi, hfi, hr⟩ => ⟨hi, frameInv_with_pc p hfi, hr⟩)
    (fun _ ⟨i, hlt, _, hfi, _⟩ => by
      rw [miniFrameOk_readEnv_eq hfi.1]; dsimp only [tvASAuditEnv]; omega)

private theorem tvASAuditCtx.stage_call {lib stSub : List MiniInstr} {stageOff stTime : ℕ}
    (c : tvASAuditCtx) (hc : c.Ok)
    (hSt : MiniSubSpec stSub lib stageOff c.cfg c.dataBits c.witBits
      (TVStagePre c.cfg c.dataBits) (TVStagePost c.cfg c.dataBits c.witBits)
      (fun _ => c.stMem) (fun _ => stTime))
    {j oa la : ℕ} (hj : j < c.N) (hok : (c.pref j).1 = true) :
    MiniStateOk lib (tvASCallSet4Prog stageOff tvASAuditArgs 7 6 8 9) c.cfg c.dataBits c.witBits
      (fun s => c.stageAt j oa la 30 s) (fun s1 => ∃ oa' la', c.afterCall j oa' la' s1)
      (stTime + 42) := by
  let st := c.pref j
  let r := tvStageRes c.cfg.M c.x c.w c.p j st.2.2 st.2.1
  let env0 := tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N st.2.1 1 oa la 0 j
  have henv0 : tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N st.2.1
      (if st.1 then 1 else 0) oa la 0 j = env0 := by simp [st, hok, env0]
  have hbm := c.bodyMem_bound hc
  have hmul : (j + 1) * tvASAuditStepMem c.stMem ≤ c.N * tvASAuditStepMem c.stMem :=
    Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at hmul
  have hMaxCall : c.s0.mem.length + (c.Δ j + 30) + argsMemCost tvASAuditArgs + c.stMem + 50 ≤
      c.cfg.maxMem := by
    have ha : argsMemCost tvASAuditArgs = 40 := rfl
    have := hc.hmax
    dsimp only [tvASAuditCtx.Δ, tvASAuditCtx.base, tvASAuditStepMem] at *; omega
  have hsh : TVStoredShape c.cfg c.dataBits j st.2.2 :=
    tvAS_storedShape_of_inv c.cfg c.dataBits
      (tvAS_auditPref_inv c.cfg.M c.x c.w c.p hc.hstop j (le_of_lt hj)).2.2
  intro code hext
  refine (miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by have ht : argsTimeCost tvASAuditArgs = 20 := rfl
          change argsTimeCost tvASAuditArgs + stTime + 22 ≤ stTime + 42; omega) <|
    tvAS_callSet4 (Mut := c.Mut2) (fp := c.fp) (s0 := c.s0) (vs := c.vs) (cs := c.cs)
      (env := env0) (Δ := c.Δ j + 30) hSt (fun _ _ _ => tvAS_stagePre_frameFalse)
      (fun _ _ _ _ _ h01 _ => tvAS_stagePost_frame h01)
      (fun _ _ _ _ _ hfp h12 => tvAS_stagePost_set hfp h12)
      (fun _ _ _ _ hpre hpost => by
        rcases hpre with ⟨_, _, _, _, _, rfl, _, _, _, _, ⟨s, hs, hsh'⟩, _, _⟩
        rcases hpost with ⟨_, _, _, _, _, hargs, hall⟩
        cases hargs; obtain ⟨oa', la', hres, _⟩ := hall s hs hsh'; exact ⟨_, _, oa', la', hres⟩)
      7 6 8 9 hMaxCall ?_ ?_) hext
  · intro s ⟨_, hfi, _, hcur', hstS, _⟩
    rw [henv0] at hfi
    have hfrO := tvAS_memFrame_of_alloc hc.horig hc.hfr0 hfi.2.1
    have hdisj : ∀ a, a < c.orig.mem.length → ¬ (c.orig.mem.length ≤ a) := fun _ h => by omega
    have hcm : (j + 1) * (c.E * (2 ^ 30 * tvPatCost c.p)) ≤
        c.N * (c.E * (2 ^ 30 * tvPatCost c.p)) := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at hcm
    have hcw := tvAS_auditCursor_stop_lt_W ⟨hc.hW.2, hc.hv⟩ hc.hstop
    have has : argsSafe c.cfg c.witBits s.mem env0 tvASAuditArgs := by
      simp [tvASAuditArgs, argsSafe, MiniExpr.safe]
    refine ⟨hfi, has, c.P, j, c.tbls, st.2.1, c.opsPtr, rfl,
      tvParamsMemOk_frame hfrO hdisj hc.hP, hc.hv,
      by have := hc.hstop; dsimp only [tvASAuditCtx.p, tvASAuditCtx.N] at *; omega, hc.hpv,
      ⟨st.2.2, tvAS_storedTbls_take (le_of_lt hj) hstS, hsh⟩,
      tvAS_t5Ops_frame hfrO hdisj hc.hops,
      by dsimp only [st, tvASAuditCtx.N, tvASAuditCtx.E, tvASAuditCtx.p] at *; omega⟩
  · intro s s1 _ _ oa' la' ⟨_, _, hlo, hcur', hstS, hdj⟩ ⟨hfi1, hfr1, hpost⟩
    rcases hpost with ⟨_, _, _, _, _, hargs, hall⟩
    change [c.P, j, c.tbls, st.2.1, c.opsPtr] = _ at hargs
    cases hargs
    obtain ⟨oa0, la0, hres, hrcur, htbl, hfresh⟩ :=
      hall st.2.2 (tvAS_storedTbls_take (le_of_lt hj) hstS) hsh
    cases hres
    have hupd : Function.update (Function.update (Function.update
        (Function.update env0 7 (if r.1 then 1 else 0)) 6 r.2.1) 8 oa') 9 la' =
        tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N r.2.1 (if r.1 then 1 else 0)
          oa' la' 0 j := by funext k; fin_cases k <;> rfl
    rw [hupd] at hfi1
    obtain ⟨hst1, hdj1⟩ := c.stored_frame_fp hc hfr1 hstS hdj
    have ha : argsMemCost tvASAuditArgs = 40 := rfl
    exact ⟨oa', la', ⟨hfi1.1, hfi1.2.1, by rw [ha] at hfi1; have := hfi1.2.2; omega⟩,
      le_trans hlo hfr1.1,
      by rw [Nat.succ_mul j]; dsimp only [r, st, tvASAuditCtx.p, tvASAuditCtx.E,
        tvASAuditCtx.x, tvASAuditCtx.w] at hrcur hcur' ⊢; omega,
      htbl, tvAS_tblFresh_mono hlo hfresh,
      hst1, hdj1⟩

private theorem tvASAuditCtx.stored_update_slot {c : tvASAuditCtx} (hc : c.Ok)
    {s1 s2 s3 : MiniState} {j oa la : ℕ} {tbls : Array (Array (Array Bool))}
    {tbl : Array (Array Bool)} (hj : j < c.N) (hsz : tbls.size = j)
    (ht : TblMemOk c.cfg s1.mem oa la c.E tbl) (hf : TblFresh c.lo s1.mem oa la c.E tbl)
    (hs1 : StoredTblsMemOk c.cfg s1.mem c.tbls c.N c.E tbls)
    (hd1 : ∀ j', j' < c.N → c.slotDisj s1.mem j' (tbls.getD j' #[]))
    (h12 : s1.mem.length ≤ s2.mem.length)
    (hp12 : ∀ idx, idx < s1.mem.length → idx ≠ c.tbls + 2 * j → idx ≠ c.cfg.M →
      s2.mem[idx]? = s1.mem[idx]?)
    (hv12 : s2.mem[c.tbls + 2 * j]? = some oa)
    (h23 : s2.mem.length ≤ s3.mem.length)
    (hp23 : ∀ idx, idx < s2.mem.length → idx ≠ c.tbls + 2 * j + 1 → idx ≠ c.cfg.M →
      s3.mem[idx]? = s2.mem[idx]?)
    (hv23 : s3.mem[c.tbls + 2 * j + 1]? = some la) :
    StoredTblsMemOk c.cfg s3.mem c.tbls c.N c.E (tbls.push tbl) ∧
      ∀ j', j' < c.N → c.slotDisj s3.mem j' ((tbls.push tbl).getD j' #[]) := by
  have hM := c.cfg.minAddr_ge; have := hc.hfp; have := hc.hfps0; have := hc.hZ0; have := hc.ht0
  have hfr : MemFrame c.cfg.M (fun a => a = c.tbls + 2 * j ∨ a = c.tbls + 2 * j + 1) s1 s3 :=
    ⟨le_trans h12 h23, fun a ha hnm haM =>
      (hp23 a (lt_of_lt_of_le ha h12) (fun h => hnm (Or.inr h)) haM).trans
        (hp12 a ha (fun h => hnm (Or.inl h)) haM)⟩
  have gj0 : s3.mem.getD (c.tbls + 2 * j) 0 = oa :=
    getElem?_some_getD ((hp23 _ (getElem?_some_lt hv12) (by omega) (by omega)).trans hv12)
  have gj1 : s3.mem.getD (c.tbls + 2 * j + 1) 0 = la := getElem?_some_getD hv23
  obtain ⟨ht3, hf3⟩ := tvAS_tblMemOk_of_disj hfr (fun _ hx => by
    unfold tvASAuditCtx.lo; rcases hx with rfl | rfl <;> omega) ht hf
  refine ⟨⟨hs1.1, fun j' hj' => ?_⟩, fun j' hj' => ?_⟩
  · obtain ⟨hlt, hn0, hn1, htbl'⟩ := hs1.2 j' hj'
    rw [tvAS_getD_push, hsz]
    by_cases hjj : j' = j
    · subst hjj; simp only [↓reduceIte]; rw [gj0, gj1]
      exact ⟨le_trans hlt hfr.1, hn0, hn1, ht3⟩
    · simp only [hjj, ↓reduceIte]
      have g0 := tvAS_getD_of_frame hfr (a := c.tbls + 2 * j') (by omega)
        (fun h => by rcases h with h | h <;> omega) hn0
      have g1 := tvAS_getD_of_frame hfr hlt (fun h => by rcases h with h | h <;> omega) hn1
      refine ⟨lt_of_lt_of_le hlt hfr.1, hn0, hn1, ?_⟩
      rw [g0, g1]
      rcases hd1 j' hj' with ⟨e0, e1, et⟩ | hfr'
      · rw [e0, e1, et] at htbl' ⊢
        exact tvAS_tblMemOk_of_range_disj hfr
          (fun _ hx ⟨_, _⟩ => by rcases hx with rfl | rfl <;> omega) htbl'
      · exact (tvAS_tblMemOk_of_disj hfr (fun _ hx => by
          unfold tvASAuditCtx.lo; rcases hx with rfl | rfl <;> omega) htbl' hfr').1
  · rw [tvAS_getD_push, hsz]
    unfold tvASAuditCtx.slotDisj
    by_cases hjj : j' = j
    · subst hjj; simp only [↓reduceIte]; rw [gj0, gj1]; exact Or.inr hf3
    · simp only [hjj, ↓reduceIte]
      obtain ⟨hlt, hn0, hn1, htbl'⟩ := hs1.2 j' hj'
      have g0 := tvAS_getD_of_frame hfr (a := c.tbls + 2 * j') (by omega)
        (fun h => by rcases h with h | h <;> omega) hn0
      have g1 := tvAS_getD_of_frame hfr hlt (fun h => by rcases h with h | h <;> omega) hn1
      rw [g0, g1]
      rcases hd1 j' hj' with h1 | hfr'
      · exact Or.inl h1
      · exact Or.inr (tvAS_tblMemOk_of_disj hfr (fun _ hx => by
          unfold tvASAuditCtx.lo; rcases hx with rfl | rfl <;> omega) htbl' hfr').2

private theorem tvASAuditCtx.stage_stores {lib : List MiniInstr} (c : tvASAuditCtx) (hc : c.Ok)
    {j : ℕ} (hj : j < c.N) (hok : (c.pref j).1 = true) (oa la : ℕ) :
    MiniStateOk lib
      (seqMini (seqMini ((tvASAuditSlot0 11).compile 0)
          (seqMini ((MiniExpr.var 8 : MiniExpr 12).compile 1) [⟨.store, 0⟩]))
        (seqMini ((tvASAuditSlot1 11).compile 0)
          (seqMini ((MiniExpr.var 9 : MiniExpr 12).compile 1) [⟨.store, 0⟩])))
      c.cfg c.dataBits c.witBits (c.afterCall j oa la) (c.afterIf j) 34 := by
  let st := c.pref j
  let r := tvStageRes c.cfg.M c.x c.w c.p j st.2.2 st.2.1
  let env1 := tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N r.2.1 (if r.1 then 1 else 0)
    oa la 0 j
  have hM := c.cfg.minAddr_ge; have hW32 := tvAS_twoPow_ge32 c.cfg.hW5
  have hbm := c.bodyMem_bound hc; have hmax := hc.hmax
  have hmul : (j + 1) * tvASAuditStepMem c.stMem ≤ c.N * tvASAuditStepMem c.stMem :=
    Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at hmul
  have hstep : c.pref (j + 1) = (r.1, r.2.1, st.2.2.push r.2.2) := by
    unfold tvASAuditCtx.pref; rw [tvAS_foldl_range_succ]
    change tvStageStep c.cfg.M c.x c.w c.p st j = _
    rw [show st = (true, st.2.1, st.2.2) from Prod.ext hok rfl]
    exact tvAS_stageStep_true _ _ _ _ _ _
      (by have := hc.hstop; dsimp only [tvASAuditCtx.N] at *; omega)
  let P2 (s2 : MiniState) := ∃ s1, c.afterCall j oa la s1 ∧
    FrameInv c.cfg c.Mut2 c.dataBits c.witBits c.fp 12 c.s0 env1 c.vs c.cs
      (c.Δ j + c.stMem + 150) s2 ∧
    s1.mem.length ≤ s2.mem.length ∧
    (∀ idx, idx < s1.mem.length → idx ≠ c.tbls + 2 * j → idx ≠ c.cfg.M →
      s2.mem[idx]? = s1.mem[idx]?) ∧
    s2.mem[c.tbls + 2 * j]? = some oa
  have hS1 : MiniStateOk lib _ c.cfg c.dataBits c.witBits (c.afterCall j oa la) P2 16 :=
    FieldSubroutines.miniStateOk_store (addrE := tvASAuditSlot0 11) (valE := .var 8)
      (envOf := fun _ => env1) (Δ := c.Δ j + c.stMem + 120)
      (fun _ h1 => by
        have := h1.1.2.2; have := h1.2.1; have := hc.hfps0; have := hc.hZ0; have := hc.ht0
        have := hc.htW
        dsimp only [tvASAuditCtx.Δ, tvASAuditCtx.base, tvASAuditStepMem, tvASAuditCtx.lo] at *
        have ac : (tvASAuditSlot0 11).memCost = 22 := rfl
        have vc : (MiniExpr.var 8 : MiniExpr 12).memCost = 8 := rfl
        have ev : ∀ m, (tvASAuditSlot0 11).eval c.cfg c.witBits m env1 = c.tbls + 2 * j :=
          fun _ => rfl
        refine ⟨h1.1, by simp [tvASAuditSlot0, MiniExpr.safe, MiniExpr.eval, miniBinEval,
            MiniBinSafe, isMiniBinOp, env1, tvASAuditEnv]; omega,
          trivial, by omega, ?_, ?_, ?_, ?_⟩
        · rw [ev]; exact Or.inr ⟨by omega, by omega⟩
        · rw [ev]; omega
        · rw [ev]; omega
        · rw [ev]; omega)
      (fun s1 _ h1 hfi2 _ hpres hv => by
        have ev : (tvASAuditSlot0 11).eval c.cfg c.witBits s1.mem env1 = c.tbls + 2 * j := rfl
        rw [ev] at hpres hv
        have h2 := hfi2.2.2
        have ac : (tvASAuditSlot0 11).memCost = 22 := rfl
        have vc : (MiniExpr.var 8 : MiniExpr 12).memCost = 8 := rfl
        exact ⟨s1, h1, ⟨hfi2.1, hfi2.2.1, by omega⟩,
          tvAS_len_le_of_pres (by have := h1.1.1.1.hLen; omega) hpres ⟨oa, hv⟩
            (by have := hfi2.1.1.hLen; omega), hpres, hv⟩)
  have hS2 : MiniStateOk lib _ c.cfg c.dataBits c.witBits P2 (c.afterIf j) 18 :=
    FieldSubroutines.miniStateOk_store (addrE := tvASAuditSlot1 11) (valE := .var 9)
      (envOf := fun _ => env1) (Δ := c.Δ j + c.stMem + 150)
      (fun _ ⟨_, h1, hfi2, hl12, _, _⟩ => by
        have := hfi2.2.2; have := h1.2.1; have := hc.hfps0; have := hc.hZ0; have := hc.ht0
        have := hc.htW; have := c.cfg.hW5
        dsimp only [tvASAuditCtx.Δ, tvASAuditCtx.base, tvASAuditStepMem, tvASAuditCtx.lo] at *
        have ac : (tvASAuditSlot1 11).memCost = 26 := rfl
        have vc : (MiniExpr.var 9 : MiniExpr 12).memCost = 8 := rfl
        have ev : ∀ m, (tvASAuditSlot1 11).eval c.cfg c.witBits m env1 = c.tbls + 2 * j + 1 :=
          fun _ => rfl
        refine ⟨hfi2, by simp [tvASAuditSlot1, tvASAuditSlot0, MiniExpr.safe, MiniExpr.eval,
            miniBinEval, MiniBinSafe, isMiniBinOp, env1, tvASAuditEnv]; omega,
          trivial, by omega, ?_, ?_, ?_, ?_⟩
        · rw [ev]; exact Or.inr ⟨by omega, by omega⟩
        · rw [ev]; omega
        · rw [ev]; omega
        · rw [ev]; omega)
      (fun s2 _ ⟨_, h1, _, hl12, hp12, hv12⟩ hfi3 _ hp23 hv23 => by
        have ev : (tvASAuditSlot1 11).eval c.cfg c.witBits s2.mem env1 = c.tbls + 2 * j + 1 := rfl
        rw [ev] at hp23 hv23
        have hl23 := tvAS_len_le_of_pres (by have := h1.1.1.1.hLen; omega) hp23 ⟨la, hv23⟩
          (by have := hfi3.1.1.hLen; omega)
        have hsz := (tvAS_auditPref_inv c.cfg.M c.x c.w c.p hc.hstop j (le_of_lt hj)).1 hok
        obtain ⟨hst3, hdj3⟩ := c.stored_update_slot hc hj hsz h1.2.2.2.1 h1.2.2.2.2.1
          h1.2.2.2.2.2.1 h1.2.2.2.2.2.2 hl12 hp12 hv12 hl23 hp23 hv23
        have h3 := hfi3.2.2
        have ac : (tvASAuditSlot1 11).memCost = 26 := rfl
        have vc : (MiniExpr.var 9 : MiniExpr 12).memCost = 8 := rfl
        exact ⟨oa, la, by
          rw [hstep]
          exact ⟨⟨hfi3.1, hfi3.2.1, by omega⟩,
            by have := h1.2.1; omega, h1.2.2.1, hst3, hdj3⟩⟩)
  intro code hext
  exact miniStateOk_seq hS1 hS2 hext

private theorem tvASAuditCtx.stage_loopBody {lib stSub : List MiniInstr} {stageOff stTime : ℕ}
    (c : tvASAuditCtx) (hc : c.Ok)
    (hSt : MiniSubSpec stSub lib stageOff c.cfg c.dataBits c.witBits
      (TVStagePre c.cfg c.dataBits) (TVStagePost c.cfg c.dataBits c.witBits)
      (fun _ => c.stMem) (fun _ => stTime)) :
    MiniExecBlockOk lib (tvASAuditLoopBody stageOff) c.cfg c.dataBits c.witBits
      (fun s => ∃ j oa la, j < c.N ∧ c.stageAt j oa la 22 s)
      (fun sc s' => (∃ j oa la, c.stageAt j oa la 0 s') ∧
        c.N - readEnv c.fp 12 s' 11 < c.N - readEnv c.fp 12 sc 11)
      (fun _ => tvASAuditStepTime stTime) := by
  intro code hext off ms b rem hc' hrel hlen hpc ⟨j, oa, la, hj, hjAt⟩ hcont
  have hre0 : readEnv c.fp 12 ms 11 = j := by rw [miniFrameOk_readEnv_eq hjAt.2.1.1]; rfl
  have hbm := c.bodyMem_bound hc; have hmax := hc.hmax
  have hmul : (j + 1) * tvASAuditStepMem c.stMem ≤ c.N * tvASAuditStepMem c.stMem :=
    Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at hmul
  have hIf : MiniStateOk lib
      (seqMini ((MiniExpr.var 7 : MiniExpr 12).compile 0)
        (ifJzMini [] (tvASAuditThenCall stageOff)))
      c.cfg c.dataBits c.witBits (fun s => c.stageAt j oa la 22 s) (c.afterIf j)
      (4 + max 0 (stTime + 76) + 2) :=
    miniStateOk_ifExpr (Mut := c.Mut2) (fp := c.fp) (readEnv c.fp 12) (.var 7) c.vs c.cs
      (fun _ ⟨_, hfi, _⟩ => by
        rw [miniFrameOk_readEnv_eq hfi.1]
        have := hfi.2.2
        have vc : (MiniExpr.var 7 : MiniExpr 12).memCost = 8 := rfl
        dsimp only [tvASAuditCtx.Δ, tvASAuditCtx.base, tvASAuditStepMem] at *
        exact ⟨hfi.1, trivial, by omega⟩)
      (miniStateOk_mono (fun s hs => by
          obtain ⟨_, ⟨_, hfi0, hlo, hcur', hstS, hdj⟩, hev, hf1, hfr01, hm1⟩ := hs
          rw [miniFrameOk_readEnv_eq hfi0.1] at hev hf1
          have hokF : (c.pref j).1 = false := by
            cases h : (c.pref j).1 <;> simp [h, MiniExpr.eval, tvASAuditEnv] at hev ⊢
          have hstep : c.pref (j + 1) = c.pref j := by
            set st := c.pref j
            have hstEq : st = (false, st.2.1, st.2.2) := Prod.ext hokF rfl
            unfold tvASAuditCtx.pref; rw [tvAS_foldl_range_succ]
            change tvStageStep c.cfg.M c.x c.w c.p st j = st
            rw [hstEq, tvAS_stageStep_false]
          obtain ⟨hst1, hdj1⟩ := c.stored_frame_fp hc
            (tvAS_memFrame_mono hfr01 (fun _ h => h.elim)) hstS hdj
          refine ⟨oa, la, ?_⟩
          rw [hstep]
          exact ⟨⟨hf1, memFrame_false_to_frameMut hfi0.2.1 hfr01,
              by have := hfi0.2.2; dsimp only [MiniExpr.memCost] at hm1; omega⟩,
            le_trans hlo hfr01.1, by rw [Nat.succ_mul]; omega, hst1, hdj1⟩)
        (fun _ h => h) le_rfl miniStateOk_nil)
      (miniStateOk_mono
        (fun s hs => by
          obtain ⟨_, ⟨_, hfi0, hlo, hcur', hstS, hdj⟩, hev, hf1, hfr01, hm1⟩ := hs
          rw [miniFrameOk_readEnv_eq hfi0.1] at hev hf1
          have hokT : (c.pref j).1 = true := by
            cases h : (c.pref j).1 <;> simp [h, MiniExpr.eval, tvASAuditEnv] at hev ⊢
          obtain ⟨hst1, hdj1⟩ := c.stored_frame_fp hc
            (tvAS_memFrame_mono hfr01 (fun _ h => h.elim)) hstS hdj
          exact ⟨hokT, le_of_lt hj,
            ⟨hf1, memFrame_false_to_frameMut hfi0.2.1 hfr01,
              by have := hfi0.2.2; dsimp only [MiniExpr.memCost] at hm1; omega⟩,
            le_trans hlo hfr01.1, hcur', hst1, hdj1⟩)
        (fun _ h => h) le_rfl
        (miniStateOk_of_pure fun hokT =>
          miniStateOk_seq (c.stage_call hc hSt hj hokT)
            (miniStateOk_exists_elim fun oa' => miniStateOk_exists_elim fun la' =>
              c.stage_stores hc hj hokT oa' la')))
      (fun _ ⟨_, _, hfi, _⟩ => by
        have := hfi.2.2; unfold tvASAuditCtx.Δ tvASAuditCtx.base tvASAuditStepMem at *
        exact ⟨hfi.1.1.hLen, by omega⟩)
      (fun _ p ⟨oa', la', hfi, hr⟩ => ⟨oa', la', frameInv_with_pc p hfi, hr⟩)
  have hInc : MiniStateOk lib _ c.cfg c.dataBits c.witBits (c.afterIf j)
      (fun s' => (∃ j' oa' la', c.stageAt j' oa' la' 0 s') ∧
        c.N - readEnv c.fp 12 s' 11 < c.N - j) 11 :=
    miniStateOk_exists_elim fun oa' => miniStateOk_exists_elim fun la' =>
    let st1 := c.pref (j + 1)
    let envA := tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N st1.2.1
      (if st1.1 then 1 else 0) oa' la' 0 j
    miniStateOk_setVar (i := 11) (e := tvASAuditInc 11) (envOf := fun _ => envA)
      (Δ := c.Δ j + c.stMem + 200)
      (fun s ⟨hfi, _⟩ => by
        have hW32 := tvAS_twoPow_ge32 c.cfg.hW5
        have hsb := (tvAS_stop_bounds ⟨hc.hW.2, hc.hv⟩ hc.hstop).1
        have := hfi.2.2
        have ic : (tvASAuditInc 11).memCost = 12 := rfl
        dsimp only [tvASAuditCtx.Δ, tvASAuditCtx.base, tvASAuditStepMem, tvASAuditCtx.N] at *
        have hsafe : (tvASAuditInc 11).safe c.cfg c.witBits s.mem envA :=
          ⟨tvAS_binAdd, trivial, by dsimp only [MiniExpr.safe]; omega, by
            dsimp only [MiniBinSafe, MiniExpr.eval, envA, tvASAuditEnv]; omega⟩
        exact ⟨hfi, hsafe, by omega⟩)
      (fun _ s' ⟨_, hlo, hcur1, hstS, hdj⟩ hfi' hfr' => by
        have hupd : Function.update envA 11 (j + 1) =
            tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N st1.2.1
              (if st1.1 then 1 else 0) oa' la' 0 (j + 1) := by funext k; fin_cases k <;> rfl
        dsimp only [tvASAuditInc, MiniExpr.eval, miniBinEval, envA, tvASAuditEnv] at hfi'
        rw [hupd] at hfi'
        obtain ⟨hst', hdj'⟩ := c.stored_frame_fp hc hfr' hstS hdj
        refine ⟨⟨j + 1, oa', la', hj, ⟨hfi'.1, hfi'.2.1, ?_⟩,
          le_trans hlo hfr'.1, hcur1, hst', hdj'⟩, ?_⟩
        · have := hfi'.2.2; have ic : (tvASAuditInc 11).memCost = 12 := rfl
          dsimp only [tvASAuditInc] at ic
          dsimp only [tvASAuditCtx.Δ, tvASAuditStepMem] at *; rw [Nat.succ_mul]; omega
        · rw [miniFrameOk_readEnv_eq hfi'.1]; dsimp only [tvASAuditEnv]; omega)
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => by rwa [hre0])
    (by unfold tvASAuditStepTime; omega) (miniStateOk_seq hIf hInc))
    hext hc' hrel hlen hpc hjAt hcont

private theorem tvASAuditCtx.stage_loop {lib stSub : List MiniInstr} {stageOff stTime : ℕ}
    (c : tvASAuditCtx) (hc : c.Ok)
    (hSt : MiniSubSpec stSub lib stageOff c.cfg c.dataBits c.witBits
      (TVStagePre c.cfg c.dataBits) (TVStagePost c.cfg c.dataBits c.witBits)
      (fun _ => c.stMem) (fun _ => stTime)) :
    MiniStateOk lib (whileMini (tvASAuditStageCond.compile 0) (tvASAuditLoopBody stageOff))
      c.cfg c.dataBits c.witBits (fun s => ∃ j oa la, c.stageAt j oa la 0 s)
      (fun s => ∃ oa la, c.stageAt c.N oa la 22 s)
      ((c.N + 1) * (11 + tvASAuditStepTime stTime + 2)) :=
  miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
    (fun _ _ => Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.sub_le _ _))) <|
  miniStateOk_whileExpr (fun s => ∃ j oa la, c.stageAt j oa la 0 s)
    (fun s => ∃ j oa la, j < c.N ∧ c.stageAt j oa la 22 s)
    (fun s => ∃ oa la, c.stageAt c.N oa la 22 s)
    (fun s => c.N - readEnv c.fp 12 s 11) (readEnv c.fp 12) tvASAuditStageCond
    (tvASAuditStepTime stTime) c.vs c.cs
    (fun _ ⟨j, _, _, hj, hfi, _⟩ => by
      rw [miniFrameOk_readEnv_eq hfi.1]
      have hW32 := tvAS_twoPow_ge32 c.cfg.hW5
      have hsb := (tvAS_stop_bounds ⟨hc.hW.2, hc.hv⟩ hc.hstop).1
      have hbm := c.bodyMem_bound hc; have hmax := hc.hmax; have := hfi.2.2
      have hmul := Nat.mul_le_mul_right (tvASAuditStepMem c.stMem) hj
      have cc : tvASAuditStageCond.memCost = 22 := rfl
      dsimp only [tvASAuditCtx.Δ, tvASAuditCtx.base] at *
      refine ⟨hfi.1, ?_, by omega⟩
      exact ⟨tvAS_binLt, trivial, ⟨tvAS_binAdd, trivial, by dsimp only [MiniExpr.safe]; omega,
        by dsimp only [MiniBinSafe, MiniExpr.eval, tvASAuditEnv]; omega⟩, trivial⟩)
    (c.stage_loopBody hc hSt)
    (fun _ _ ⟨j, oa, la, hj, hfi, hlo, hcur', hstS, hdj⟩ hfr hm1 hf1 hev => by
      rw [miniFrameOk_readEnv_eq hfi.1] at hev hf1
      have hlt : ¬ j < c.N := by
        change (if j < c.N then 1 else 0) = 0 at hev
        by_contra h; simp [h] at hev
      have heq : j = c.N := by omega
      subst heq
      obtain ⟨hst1, hdj1⟩ := c.stored_frame_fp hc
        (tvAS_memFrame_mono hfr (fun _ h => h.elim)) hstS hdj
      exact ⟨oa, la, le_rfl, ⟨hf1, memFrame_false_to_frameMut hfi.2.1 hfr,
          by have := hfi.2.2; have cc : tvASAuditStageCond.memCost = 22 := rfl; omega⟩,
        le_trans hlo hfr.1, hcur', hst1, hdj1⟩)
    (fun s s1 ⟨j, oa, la, hj, hfi, hlo, hcur', hstS, hdj⟩ hfr hm1 hf1 hev => by
      rw [miniFrameOk_readEnv_eq hfi.1] at hev hf1
      have hlt : j < c.N := by
        change (if j < c.N then 1 else 0) ≠ 0 at hev
        by_contra h; simp [h] at hev
      obtain ⟨hst1, hdj1⟩ := c.stored_frame_fp hc
        (tvAS_memFrame_mono hfr (fun _ h => h.elim)) hstS hdj
      have r0 : readEnv c.fp 12 s 11 = j := by rw [miniFrameOk_readEnv_eq hfi.1]; rfl
      have r1 : readEnv c.fp 12 s1 11 = j := by rw [miniFrameOk_readEnv_eq hf1]; rfl
      exact ⟨⟨j, oa, la, hlt, hj, ⟨hf1, memFrame_false_to_frameMut hfi.2.1 hfr,
          by have := hfi.2.2; have cc : tvASAuditStageCond.memCost = 22 := rfl; omega⟩,
        le_trans hlo hfr.1, hcur', hst1, hdj1⟩, by omega⟩)
    (fun _ _ _ ⟨j, _, _, hj, hfi, _⟩ => by
      have hbm := c.bodyMem_bound hc; have hmax := hc.hmax; have := hfi.2.2
      have hmul := Nat.mul_le_mul_right (tvASAuditStepMem c.stMem) hj
      unfold tvASAuditCtx.Δ tvASAuditCtx.base at *
      exact ⟨hfi.1.1.hLen, by omega⟩)
    (fun _ p ⟨j, oa, la, hlt, hj, hfi, hr⟩ => ⟨j, oa, la, hlt, hj, frameInv_with_pc p hfi, hr⟩)
    (fun _ _ => rfl)
    (fun _ p ⟨j, oa, la, hj, hfi, hr⟩ => ⟨j, oa, la, hj, frameInv_with_pc p hfi, hr⟩)
    (fun _ p ⟨oa, la, hj, hfi, hr⟩ => ⟨oa, la, hj, frameInv_with_pc p hfi, hr⟩)
    (fun _ ⟨j, _, _, hlt, _, hfi, _⟩ => by
      rw [miniFrameOk_readEnv_eq hfi.1]; dsimp only [tvASAuditEnv]; omega)

private theorem tvASAuditCtx.stored_frame_fp_or_above {c : tvASAuditCtx} (hc : c.Ok)
    {s1 s2 : MiniState} {hi : ℕ} {tbls : Array (Array (Array Bool))} (hhi : s1.mem.length ≤ hi)
    (hfr : MemFrame c.cfg.M (fun a => (c.fp ≤ a ∧ a < c.fp + 12) ∨ hi ≤ a) s1 s2)
    (hs : StoredTblsMemOk c.cfg s1.mem c.tbls c.N c.E tbls)
    (hd : ∀ j', j' < c.N → c.slotDisj s1.mem j' (tbls.getD j' #[])) :
    StoredTblsMemOk c.cfg s2.mem c.tbls c.N c.E tbls :=
  (c.stored_frame_fp hc ⟨hfr.1, fun a ha hnm hM =>
    hfr.2 a ha (fun h => h.elim hnm (by omega)) hM⟩ hs hd).1

private theorem tvASAuditCtx.epilogue {lib : List MiniInstr} (c : tvASAuditCtx) (hc : c.Ok)
    (oa la : ℕ) :
    MiniStateOk lib tvASAuditEpilogue c.cfg c.dataBits c.witBits (c.stageAt c.N oa la 22)
      (fun s' => ∃ res, MiniMachineOk c.cfg c.Mut0 c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
        MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 12) c.s0 s' ∧
        s'.mem.length ≤ c.s0.mem.length + tvASAuditBodyMem c.cfg.M c.stMem ∧
        TVAuditPost c.cfg c.dataBits c.witBits c.orig.mem [c.P, c.stop, c.opsPtr] s'.mem res)
      44 := by
  let r := c.pref c.N
  let Δ0 := c.Δ c.N + 22
  have hbm := c.bodyMem_bound hc; have hmax := hc.hmax
  have hM := c.cfg.minAddr_ge; have hW32 := tvAS_twoPow_ge32 c.cfg.hW5
  have hD : Δ0 + 100 ≤ tvASAuditBodyMem c.cfg.M c.stMem := by
    dsimp only [Δ0, tvASAuditCtx.Δ, tvASAuditCtx.base]; omega
  let BaseOk (outPtr : ℕ) (s : MiniState) := c.lo ≤ outPtr ∧ outPtr + 3 ≤ s.mem.length ∧
    ∃ s0', s0'.mem.length ≤ outPtr ∧ StoredTblsMemOk c.cfg s0'.mem c.tbls c.N c.E r.2.2 ∧
      (∀ j', j' < c.N → c.slotDisj s0'.mem j' (r.2.2.getD j' #[])) ∧
      MemFrame c.cfg.M (fun a => (c.fp ≤ a ∧ a < c.fp + 12) ∨ outPtr ≤ a) s0' s
  let P1 (s1 : MiniState) := ∃ outPtr, BaseOk outPtr s1 ∧
    FrameInv c.cfg (fun a => c.Mut2 a ∨ (outPtr ≤ a ∧ a < outPtr + 3)) c.dataBits c.witBits
      c.fp 12 c.s0
      (tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N r.2.1 (if r.1 then 1 else 0)
        oa la outPtr c.N) c.vs c.cs (Δ0 + 17) s1
  have hA : MiniStateOk lib _ c.cfg c.dataBits c.witBits (c.stageAt c.N oa la 22) P1 7 :=
    CoreSubroutines.miniStateOk_allocSet (i := 10) (lenE := .const 3)
      (envOf := fun _ => tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N r.2.1
        (if r.1 then 1 else 0) oa la 0 c.N) (Δ := Δ0)
      (fun _ hs => ⟨hs.2.1, by dsimp only [MiniExpr.safe]; omega,
        by have := hs.2.1.2.2; change _ + 3 + 2 + 18 ≤ _; omega⟩)
      (fun s _ outPtr ⟨_, _, hlo, _, hstS, hdj⟩ hle _ hfi1 hfr01 hz => by
        have hupd : Function.update (tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N r.2.1
            (if r.1 then 1 else 0) oa la 0 c.N) 10 outPtr =
            tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N r.2.1 (if r.1 then 1 else 0)
              oa la outPtr c.N := by funext k; fin_cases k <;> rfl
        dsimp only [MiniExpr.eval] at hfi1 hz
        rw [hupd] at hfi1
        exact ⟨outPtr, ⟨le_trans hlo hle, tvAS_alloc_end_le (by omega) hz,
            s, hle, hstS, hdj, tvAS_memFrame_mono hfr01 (fun _ => Or.inl)⟩,
          ⟨hfi1.1, hfi1.2.1, by
            have h1 := hfi1.2.2; change _ ≤ _ + (Δ0 + 3 + 2 + 12) at h1; omega⟩⟩)
  have hTail : MiniStateOk lib
      (seqMini (seqMini ((MiniExpr.var 10 : MiniExpr 12).compile 0)
          (seqMini ((MiniExpr.var 7 : MiniExpr 12).compile 1) [⟨.store, 0⟩])) <|
        seqMini (seqMini ((MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 12).compile 0)
          (seqMini ((MiniExpr.var 6 : MiniExpr 12).compile 1) [⟨.store, 0⟩])) <|
        seqMini (seqMini ((MiniExpr.bin .add (.var 10) (.const 2) : MiniExpr 12).compile 0)
          (seqMini ((MiniExpr.var 4 : MiniExpr 12).compile 1) [⟨.store, 0⟩])) <|
          seqMini ((MiniExpr.var 10 : MiniExpr 12).compile 0) freeFrameProg)
      c.cfg c.dataBits c.witBits P1
      (fun s' => ∃ res, MiniMachineOk c.cfg c.Mut0 c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
        MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 12) c.s0 s' ∧
        s'.mem.length ≤ c.s0.mem.length + tvASAuditBodyMem c.cfg.M c.stMem ∧
        TVAuditPost c.cfg c.dataBits c.witBits c.orig.mem [c.P, c.stop, c.opsPtr] s'.mem res)
      37 := by
    refine miniStateOk_exists_elim fun outPtr => ?_
    let Mut3 (a : ℕ) := c.Mut2 a ∨ (outPtr ≤ a ∧ a < outPtr + 3)
    let env := tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N r.2.1 (if r.1 then 1 else 0)
      oa la outPtr c.N
    have hBaseStep : ∀ {s1 s2 : MiniState} {u : ℕ},
        BaseOk outPtr s1 → s1.mem.length ≤ s2.mem.length →
        (∀ idx, idx < s1.mem.length → idx ≠ outPtr + u → idx ≠ c.cfg.M →
          s2.mem[idx]? = s1.mem[idx]?) → BaseOk outPtr s2 := by
      intro _ _ _ ⟨hlo, hl, s0', hle0, hst, hdj, hfr⟩ h12 hpres
      exact ⟨hlo, le_trans hl h12, s0', hle0, hst, hdj,
        memFrame_trans hfr ⟨h12, fun a ha hnm hM => hpres a ha (by omega) hM⟩ (fun _ _ h => h)⟩
    let Q1 (s : MiniState) := BaseOk outPtr s ∧
      FrameInv c.cfg Mut3 c.dataBits c.witBits c.fp 12 c.s0 env c.vs c.cs (Δ0 + 33) s ∧
      s.mem[outPtr]? = some (if r.1 then 1 else 0)
    let Q2 (s : MiniState) := BaseOk outPtr s ∧
      FrameInv c.cfg Mut3 c.dataBits c.witBits c.fp 12 c.s0 env c.vs c.cs (Δ0 + 53) s ∧
      s.mem[outPtr]? = some (if r.1 then 1 else 0) ∧ s.mem[outPtr + 1]? = some r.2.1
    let Q3 (s : MiniState) := BaseOk outPtr s ∧
      FrameInv c.cfg Mut3 c.dataBits c.witBits c.fp 12 c.s0 env c.vs c.cs (Δ0 + 73) s ∧
      s.mem[outPtr]? = some (if r.1 then 1 else 0) ∧ s.mem[outPtr + 1]? = some r.2.1 ∧
      s.mem[outPtr + 2]? = some c.tbls
    have hS0 : MiniStateOk lib _ c.cfg c.dataBits c.witBits
        (fun s1 => BaseOk outPtr s1 ∧
          FrameInv c.cfg Mut3 c.dataBits c.witBits c.fp 12 c.s0 env c.vs c.cs (Δ0 + 17) s1) Q1 9 :=
      FieldSubroutines.miniStateOk_store (addrE := .var 10) (valE := .var 7)
        (envOf := fun _ => env) (Δ := Δ0 + 17)
        (fun _ ⟨hb, hfi⟩ => by
          have := hfi.2.2; have := hb.1; have := hb.2.1; have := hc.hfps0
          have := hc.hZ0; have := hc.ht0; unfold tvASAuditCtx.lo at *
          have ac : (MiniExpr.var 10 : MiniExpr 12).memCost = 8 := rfl
          have vc : (MiniExpr.var 7 : MiniExpr 12).memCost = 8 := rfl
          have ev : ∀ m, (MiniExpr.var 10 : MiniExpr 12).eval c.cfg c.witBits m env = outPtr :=
            fun _ => rfl
          refine ⟨hfi, trivial, trivial, by omega, ?_, ?_, ?_, ?_⟩
          · rw [ev]; exact Or.inr ⟨by omega, by omega⟩
          · rw [ev]; omega
          · rw [ev]; omega
          · rw [ev]; omega)
        (fun s1 _ ⟨hb, hfi⟩ hfi' _ hpres hv => by
          have ev : (MiniExpr.var 10 : MiniExpr 12).eval c.cfg c.witBits s1.mem env = outPtr := rfl
          have ev2 : (MiniExpr.var 7 : MiniExpr 12).eval c.cfg c.witBits s1.mem env =
              if r.1 then 1 else 0 := rfl
          rw [ev] at hpres hv; rw [ev2] at hv
          have hl := tvAS_len_le_of_pres (by have := hfi.1.1.hLen; omega) hpres ⟨_, hv⟩
            (by have := hfi'.1.1.hLen; omega)
          have h' := hfi'.2.2
          have ac : (MiniExpr.var 10 : MiniExpr 12).memCost = 8 := rfl
          have vc : (MiniExpr.var 7 : MiniExpr 12).memCost = 8 := rfl
          exact ⟨hBaseStep (u := 0) hb hl (by simpa using hpres),
            ⟨hfi'.1, hfi'.2.1, by omega⟩, hv⟩)
    have hS1 : MiniStateOk lib _ c.cfg c.dataBits c.witBits Q1 Q2 11 :=
      FieldSubroutines.miniStateOk_store (addrE := .bin .add (.var 10) (.const 1))
        (valE := .var 6) (envOf := fun _ => env) (Δ := Δ0 + 33)
        (fun s1 ⟨hb, hfi, _⟩ => by
          have := hfi.2.2; have := hb.1; have := hb.2.1; have := hc.hfps0
          have := hc.hZ0; have := hc.ht0; unfold tvASAuditCtx.lo at *
          have hoW : outPtr + 3 < 2 ^ c.cfg.W :=
            lt_of_le_of_lt (by omega) c.cfg.hMaxW
          have ac : (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 12).memCost = 12 := rfl
          have vc : (MiniExpr.var 6 : MiniExpr 12).memCost = 8 := rfl
          have ev : ∀ m, (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 12).eval
              c.cfg c.witBits m env = outPtr + 1 := fun _ => rfl
          refine ⟨hfi, ⟨tvAS_binAdd, trivial, by dsimp only [MiniExpr.safe]; omega,
            by dsimp only [MiniBinSafe, MiniExpr.eval, env, tvASAuditEnv]; omega⟩,
            trivial, by omega, ?_, ?_, ?_, ?_⟩
          · rw [ev]; exact Or.inr ⟨by omega, by omega⟩
          · rw [ev]; omega
          · rw [ev]; omega
          · rw [ev]; omega)
        (fun s1 _ ⟨hb, hfi, hv0⟩ hfi' _ hpres hv1 => by
          have ev : (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 12).eval
              c.cfg c.witBits s1.mem env = outPtr + 1 := rfl
          rw [ev] at hpres hv1
          have hl := tvAS_len_le_of_pres (by have := hfi.1.1.hLen; omega) hpres ⟨_, hv1⟩
            (by have := hfi'.1.1.hLen; omega)
          have := hb.1; have := hc.hfp; have := hc.hfps0; have := hc.hZ0; have := hc.ht0
          unfold tvASAuditCtx.lo at *
          have h' := hfi'.2.2
          have ac : (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 12).memCost = 12 := rfl
          have vc : (MiniExpr.var 6 : MiniExpr 12).memCost = 8 := rfl
          exact ⟨hBaseStep (u := 1) hb hl hpres,
            ⟨hfi'.1, hfi'.2.1, by omega⟩,
            (hpres _ (getElem?_some_lt hv0) (by omega) (by omega)).trans hv0, hv1⟩)
    have hS2 : MiniStateOk lib _ c.cfg c.dataBits c.witBits Q2 Q3 11 :=
      FieldSubroutines.miniStateOk_store (addrE := .bin .add (.var 10) (.const 2))
        (valE := .var 4) (envOf := fun _ => env) (Δ := Δ0 + 53)
        (fun _ ⟨hb, hfi, _⟩ => by
          have := hfi.2.2; have := hb.1; have := hb.2.1; have := hc.hfps0
          have := hc.hZ0; have := hc.ht0; unfold tvASAuditCtx.lo at *
          have hoW : outPtr + 3 < 2 ^ c.cfg.W :=
            lt_of_le_of_lt (by omega) c.cfg.hMaxW
          have ac : (MiniExpr.bin .add (.var 10) (.const 2) : MiniExpr 12).memCost = 12 := rfl
          have vc : (MiniExpr.var 4 : MiniExpr 12).memCost = 8 := rfl
          have ev : ∀ m, (MiniExpr.bin .add (.var 10) (.const 2) : MiniExpr 12).eval
              c.cfg c.witBits m env = outPtr + 2 := fun _ => rfl
          refine ⟨hfi, ⟨tvAS_binAdd, trivial, by dsimp only [MiniExpr.safe]; omega,
            by dsimp only [MiniBinSafe, MiniExpr.eval, env, tvASAuditEnv]; omega⟩,
            trivial, by omega, ?_, ?_, ?_, ?_⟩
          · rw [ev]; exact Or.inr ⟨by omega, by omega⟩
          · rw [ev]; omega
          · rw [ev]; omega
          · rw [ev]; omega)
        (fun s1 _ ⟨hb, hfi, hv0, hv1⟩ hfi' _ hpres hv2 => by
          have ev : (MiniExpr.bin .add (.var 10) (.const 2) : MiniExpr 12).eval
              c.cfg c.witBits s1.mem env = outPtr + 2 := rfl
          rw [ev] at hpres hv2
          have hl := tvAS_len_le_of_pres (by have := hfi.1.1.hLen; omega) hpres ⟨_, hv2⟩
            (by have := hfi'.1.1.hLen; omega)
          have := hb.1; have := hc.hfp; have := hc.hfps0; have := hc.hZ0; have := hc.ht0
          unfold tvASAuditCtx.lo at *
          have h' := hfi'.2.2
          have ac : (MiniExpr.bin .add (.var 10) (.const 2) : MiniExpr 12).memCost = 12 := rfl
          have vc : (MiniExpr.var 4 : MiniExpr 12).memCost = 8 := rfl
          exact ⟨hBaseStep (u := 2) hb hl hpres,
            ⟨hfi'.1, hfi'.2.1, by omega⟩,
            (hpres _ (getElem?_some_lt hv0) (by omega) (by omega)).trans hv0,
            (hpres _ (getElem?_some_lt hv1) (by omega) (by omega)).trans hv1, hv2⟩)
    let PM : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ _ m' res =>
      TVAuditPost c.cfg c.dataBits c.witBits c.orig.mem [c.P, c.stop, c.opsPtr] m' res
    have hRet : MiniStateOk lib _ c.cfg c.dataBits c.witBits Q3
        (fun s' => ∃ res, MiniMachineOk c.cfg c.Mut0 c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
          MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 12) c.s0 s' ∧
          s'.mem.length ≤ c.s0.mem.length + Δ0 + 73 + 8 + 4 ∧
          PM c.s0.mem [] s'.mem res) 6 :=
      miniStateOk_mono (fun _ h => h) (fun _ ⟨res, hok, hfr, hml, hpm⟩ =>
        ⟨res, hok, hfr, by
          have vc : (MiniExpr.var 10 : MiniExpr 12).memCost = 8 := rfl; omega, hpm⟩) le_rfl <|
      miniStateOk_returnExpr_shrink_pres (e := .var 10) (envOf := fun _ => env) (Δ := Δ0 + 73)
        (Mut := Mut3) (OrigMut := c.Mut0) (PostMem := PM) (args := [])
        (fun _ ha => Or.inl (Or.inl (Or.inl ha))) hc.hBound
        (fun _ ⟨_, hfi, _⟩ => ⟨hfi, trivial, by
          have := hfi.2.2; have vc : (MiniExpr.var 10 : MiniExpr 12).memCost = 8 := rfl; omega⟩)
        (fun _ s' ⟨⟨hlo, hl, s0', hle0, hst, hdj, hfr0⟩, hfi, hv0, hv1, hv2⟩ _ hfrSelf _ => by
          have := hc.hfp; have := hc.hfps0; have := hc.hZ0; have := hc.ht0
          unfold tvASAuditCtx.lo at hlo
          have hoW : outPtr + 3 < 2 ^ c.cfg.W :=
            lt_of_le_of_lt (by have := hfi.2.2; omega) c.cfg.hMaxW
          have g0 : s'.mem.getD outPtr 0 = if r.1 then 1 else 0 :=
            (tvAS_getD_of_frame hfrSelf (by omega) (fun h => h) (by omega)).trans
              (getElem?_some_getD hv0)
          have g1 : s'.mem.getD (outPtr + 1) 0 = r.2.1 :=
            (tvAS_getD_of_frame hfrSelf (by omega) (fun h => h) (by omega)).trans
              (getElem?_some_getD hv1)
          have g2 : s'.mem.getD (outPtr + 2) 0 = c.tbls :=
            (tvAS_getD_of_frame hfrSelf (by omega) (fun h => h) (by omega)).trans
              (getElem?_some_getD hv2)
          have hfrAll : MemFrame c.cfg.M (fun a => (c.fp ≤ a ∧ a < c.fp + 12) ∨ outPtr ≤ a)
              s0' s' :=
            memFrame_trans hfr0 (tvAS_memFrame_mono hfrSelf (fun _ h => h.elim)) (fun _ _ h => h)
          have hrEq : tvAudit c.cfg.M c.x c.w c.p c.stop = r := rfl
          refine ⟨c.P, c.stop, c.opsPtr, outPtr, rfl, rfl, ?_⟩
          dsimp only; rw [hrEq]
          exact ⟨hoW, fun u hu => ⟨by have := hfrSelf.1; omega, by omega⟩, g0, g1,
            by rw [g2]; exact c.stored_frame_fp_or_above hc hle0 hfrAll hst hdj⟩)
    intro code hext
    exact (miniStateOk_mono (fun _ h => h)
      (fun _ ⟨res, hok, hfr, hml, hpm⟩ => ⟨res, hok, hfr, by omega, hpm⟩) le_rfl
      (miniStateOk_seq hS0 (miniStateOk_seq hS1 (miniStateOk_seq hS2 hRet)))) hext
  intro code hext
  exact miniStateOk_seq hA hTail hext

private theorem tvASAuditCtx.run {lib stSub : List MiniInstr} {stageOff stTime : ℕ}
    (c : tvASAuditCtx)
    (hSt : MiniSubSpec stSub lib stageOff c.cfg c.dataBits c.witBits
      (TVStagePre c.cfg c.dataBits) (TVStagePost c.cfg c.dataBits c.witBits)
      (fun _ => c.stMem) (fun _ => stTime))
    (hW : TVAuditWidth c.cfg) (hfp : c.cfg.minAddr ≤ c.fp) (horig : c.orig.mem.length + 2 = c.fp)
    (hfps0 : c.fp + 12 ≤ c.s0.mem.length)
    (hBound : ∀ a, c.Mut0 a → c.cfg.minAddr ≤ a ∧ a < c.fp)
    (hfr0 : MemFrame c.cfg.M (fun _ => False) c.orig c.s0)
    (hP : TVParamsMemOk c.cfg c.orig.mem c.P c.p) (hv : tvValid c.cfg.M c.p)
    (hstop : c.stop < c.p.J) (hpv : tvParamsValid c.cfg.M c.x c.p = true)
    (hops : T5OpsMemOk c.cfg c.orig.mem c.opsPtr (t5Schedule c.p.k))
    (hmax : c.s0.mem.length + tvASAuditBodyMem c.cfg.M c.stMem ≤ c.cfg.maxMem)
    (hZ0 : c.s0.mem.length ≤ c.Z) (ht0 : c.Z + c.E ≤ c.tbls) :
    MiniStateOk lib
      (seqMini (whileMini (tvASAuditInitCond.compile 0) tvASAuditInitBody) <|
        seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 12).compile 0) (setLocalProg 0 7)) <|
        seqMini (whileMini (tvASAuditStageCond.compile 0) (tvASAuditLoopBody stageOff)) <|
          tvASAuditEpilogue)
      c.cfg c.dataBits c.witBits
      (fun s2 => c.tbls + 2 * c.N ≤ s2.mem.length ∧
        FrameInv c.cfg c.Mut2 c.dataBits c.witBits c.fp 12 c.s0
          (tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls 0 0 0 0 0 0 0) c.vs c.cs
          (c.E + 2 * c.N + 60) s2 ∧
        ∀ idx, idx < c.E → s2.mem[c.Z + idx]? = some 0)
      (fun s' => ∃ res, MiniMachineOk c.cfg c.Mut0 c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
        MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 12) c.s0 s' ∧
        s'.mem.length ≤ c.s0.mem.length + tvASAuditBodyMem c.cfg.M c.stMem ∧
        TVAuditPost c.cfg c.dataBits c.witBits c.orig.mem [c.P, c.stop, c.opsPtr] s'.mem res)
      ((c.p.J + 1) * (11 + tvASAuditInitStepTime + 2) + 6 +
        (c.p.J + 1) * (11 + tvASAuditStepTime stTime + 2) + 44) := by
  intro c' he' o' m' b' rm' hc' hr' hl' hp' ⟨htN, hfi2, hzz⟩ hct'
  have hM := c.cfg.minAddr_ge
  have hW32 := tvAS_twoPow_ge32 c.cfg.hW5
  have hNJ : c.N ≤ c.p.J := hstop
  have hltW : m'.mem.length < 2 ^ c.cfg.W :=
    lt_of_le_of_lt (by
      have h2 := hfi2.2.2
      dsimp only [tvASAuditBodyMem, tvASAuditCtx.E, tvASAuditCtx.p, tvASAuditCtx.N] at *
      omega) c.cfg.hMaxW
  have hcOk : c.Ok := ⟨hW, hfp, horig, hfps0, hBound, hfr0, hP, hv, hstop, hpv, hops, hmax,
    hZ0, ht0, by omega, by omega⟩
  have hbm := c.bodyMem_bound hcOk
  have hInit0 : c.initAt 0 0 m' := ⟨Nat.zero_le _,
    ⟨hfi2.1, hfi2.2.1, by have h2 := hfi2.2.2; simp only [Nat.zero_mul, Nat.add_zero]; exact h2⟩,
    htN, tvAS_tblMemOk_zero (by omega) (by omega) (by omega)
      (fun idx hidx => ⟨by omega, hzz idx hidx⟩)
      (fun idx hidx => ⟨by omega, hzz idx hidx⟩),
    fun _ hk => by omega⟩
  have hSetOk : MiniStateOk lib
      (seqMini ((MiniExpr.const 1 : MiniExpr 12).compile 0) (setLocalProg 0 7))
      c.cfg c.dataBits c.witBits (c.initAt c.N 22) (fun s => ∃ j oa la, c.stageAt j oa la 0 s) 6 :=
    miniStateOk_setVar (Mut := c.Mut2) (fp := c.fp) (s0 := c.s0) (vs := c.vs) (cs := c.cs)
      (i := 7) (e := .const 1)
      (envOf := fun _ => tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N 0 0 0 0 0 0)
      (Δ := c.E + 2 * c.N + 60 + c.N * tvASAuditInitStepMem + 22)
      (fun _ ⟨_, hfi, _⟩ => by
        have h2 := hfi.2.2
        have mc : (MiniExpr.const 1 : MiniExpr 12).memCost = 2 := rfl
        exact ⟨hfi, by dsimp only [MiniExpr.safe]; omega, by omega⟩)
      (fun _ s3 ⟨_, _, hlo, hZ, hks⟩ hfi3 hfr => by
        have hupd : Function.update
            (tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N 0 0 0 0 0 0) 7 1 =
            tvASAuditEnv c.P c.stop c.opsPtr c.Z c.tbls c.N 0 1 0 0 0 0 := by
          funext k; fin_cases k <;> rfl
        dsimp only [MiniExpr.eval] at hfi3
        rw [hupd] at hfi3
        have hZ3 := tvAS_tblMemOk_of_range_disj hfr (fun _ hx ⟨_, _⟩ => by omega) hZ
        dsimp only [tvASAuditCtx.lo] at hlo
        have hget : ∀ j', j' < c.N → s3.mem.getD (c.tbls + 2 * j') 0 = c.Z ∧
            s3.mem.getD (c.tbls + 2 * j' + 1) 0 = c.Z := fun j' hj' => by
          obtain ⟨a, b⟩ := hks j' hj'
          exact ⟨getElem?_some_getD ((hfr.2 _ (getElem?_some_lt a) (by omega) (by omega)).trans a),
            getElem?_some_getD ((hfr.2 _ (getElem?_some_lt b) (by omega) (by omega)).trans b)⟩
        have hΔ0 : c.Δ 0 = c.E + 2 * c.N + 100 + c.N * tvASAuditInitStepMem := by
          simp only [tvASAuditCtx.Δ, tvASAuditCtx.base, Nat.zero_mul, Nat.add_zero]
        have h3 := hfi3.2.2
        have mc : (MiniExpr.const 1 : MiniExpr 12).memCost = 2 := rfl
        refine ⟨0, 0, 0, Nat.zero_le _, ⟨hfi3.1, hfi3.2.1, by omega⟩,
          le_trans hlo hfr.1, by simp [tvASAuditCtx.pref],
          ⟨hcOk.htW, fun j' hj' => ?_⟩, fun j' hj' => ?_⟩
        · obtain ⟨g0, g1⟩ := hget j' hj'
          refine ⟨by have := hfr.1; omega, by omega, by omega, ?_⟩
          rw [g0, g1]
          simpa [tvASAuditCtx.pref] using hZ3
        · obtain ⟨g0, g1⟩ := hget j' hj'
          exact Or.inl ⟨g0, g1, by simp [tvASAuditCtx.pref]⟩)
  have ht1 : (c.N + 1) * (11 + tvASAuditInitStepTime + 2) ≤
      (c.p.J + 1) * (11 + tvASAuditInitStepTime + 2) := Nat.mul_le_mul_right _ (by omega)
  have ht2 : (c.N + 1) * (11 + tvASAuditStepTime stTime + 2) ≤
      (c.p.J + 1) * (11 + tvASAuditStepTime stTime + 2) := Nat.mul_le_mul_right _ (by omega)
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega) <|
    miniStateOk_seq (c.init_loop hcOk) <|
    miniStateOk_seq hSetOk <|
    miniStateOk_seq (c.stage_loop hcOk hSt) <|
    miniStateOk_exists_elim fun oa => miniStateOk_exists_elim fun la => c.epilogue hcOk oa la)
    he' hc' hr' hl' hp' ⟨0, hInit0⟩ hct'

/-- Full audit subroutine spec: `[P, stop, opsPtr] → [outPtr]` where `outPtr` holds
`[auditOk, wCursor, tblsPtr]`. -/
theorem tvAudit_execOk {lib : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {stSub : List MiniInstr} {stageOff stMem stTime : ℕ}
    (hSt : MiniSubSpec stSub lib stageOff cfg dataBits witBits
      (TVStagePre cfg dataBits) (TVStagePost cfg dataBits witBits)
      (fun _ => stMem) (fun _ => stTime))
    (hW : TVAuditWidth cfg) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (tvAuditCode stageOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          TVAuditPre cfg dataBits s.mem args ∧
          s.mem.length + tvAuditMem cfg.M stMem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvAuditMem cfg.M stMem ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          TVAuditPost cfg dataBits witBits s.mem args s'.mem res)
        (fun _ => tvAuditTime cfg.M stTime) := by
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 3) (K := 12)
    (fun _ => tvASAuditBodyMem cfg.M stMem) (fun _ => tvASAuditBodyTime cfg.M stTime)
    (body := tvASAuditBody stageOff) (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (PreMem := TVAuditPre cfg dataBits) (PostMem := TVAuditPost cfg dataBits witBits)
    (by decide) (fun _ _ ⟨_, _, _, h, _⟩ => by rw [h]; rfl) ?_
  intro Mut0 _ vs cs fp orig s0 _ hfp horig hfps0 hBound hfr0 hpre
  rcases hpre with ⟨P, stop, ops, rfl, hP, hv, hstop, hpv, hops⟩
  set p := tvParams cfg.M
  set E := p.tblEntries
  set N := stop + 1
  have hEpos := tvAS_tblEntries_pos cfg.M
  have hM := cfg.minAddr_ge; have hW32 := tvAS_twoPow_ge32 cfg.hW5
  have hsb := tvAS_stop_bounds ⟨hW.2, hv⟩ hstop
  let env0 : Fin 12 → ℕ := fun k => ([P, stop, ops] : List ℕ).getD k.1 0
  let Final (s' : MiniState) := ∃ res, MiniMachineOk cfg Mut0 dataBits witBits s' (res ++ vs) cs ∧
    MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 12) s0 s' ∧
    s'.mem.length ≤ s0.mem.length + tvASAuditBodyMem cfg.M stMem ∧
    TVAuditPost cfg dataBits witBits orig.mem [P, stop, ops] s'.mem res
  intro code hext off ms b rem hc hrel hlen hpc ⟨hfi0, hmax0⟩ hcont
  have hmax : s0.mem.length + tvASAuditBodyMem cfg.M stMem ≤ cfg.maxMem := by
    have := hfi0.2.1.1; omega
  have hNJ : N ≤ p.J := hstop
  let P1 (s1 : MiniState) := ∃ Z, s0.mem.length ≤ Z ∧ Z + E ≤ s1.mem.length ∧
    FrameInv cfg (fun a => Mut0 a ∨ (Z ≤ a ∧ a < Z + E)) dataBits witBits fp 12 s0
      (tvASAuditEnv P stop ops Z 0 0 0 0 0 0 0 0) vs cs (E + 26) s1 ∧
    ∀ idx, idx < E → s1.mem[Z + idx]? = some 0
  have hA1 : MiniStateOk lib _ cfg dataBits witBits
      (fun s => FrameInv cfg Mut0 dataBits witBits fp 12 s0 env0 vs cs 0 s) P1 13 :=
    CoreSubroutines.miniStateOk_allocSet (i := 3) (lenE := slotE 0 14) (envOf := fun _ => env0)
      (Δ := 0)
      (fun _ hfi => by
        have hfrO := tvAS_memFrame_of_alloc horig hfr0 hfi.2.1
        have hPs := tvParamsMemOk_frame hfrO (fun _ h => by omega) hP
        have hsl := slotE_eval_safe (witBits := witBits) (iP := 0) (env := env0) (P := P)
          (p := p) rfl hPs (i := 14) (by decide)
        refine ⟨hfi, hsl.2, ?_⟩
        rw [hsl.1]; change _ + E + 14 + 18 ≤ _
        have := hfi.2.2; dsimp only [tvASAuditBodyMem, E, p] at *; omega)
      (fun _ _ Z hfi hle _ hfi1 _ hz => by
        have hfrO := tvAS_memFrame_of_alloc horig hfr0 hfi.2.1
        have hPs := tvParamsMemOk_frame hfrO (fun _ h => by omega) hP
        have hsl : (slotE (K := 12) 0 14).eval cfg witBits _ env0 = E :=
          (slotE_eval_safe (witBits := witBits) (iP := 0) (env := env0) (P := P)
            (p := p) rfl hPs (i := 14) (by decide)).1
        rw [hsl] at hfi1 hz
        have hupd : Function.update env0 3 Z = tvASAuditEnv P stop ops Z 0 0 0 0 0 0 0 0 := by
          funext k; fin_cases k <;> rfl
        rw [hupd] at hfi1
        exact ⟨Z, le_trans hfi.2.1.1 hle, tvAS_alloc_end_le hEpos hz,
          ⟨hfi1.1, hfi1.2.1, by
            have h1 := hfi1.2.2; have sc : (slotE (K := 12) 0 14).memCost = 14 := rfl; omega⟩, hz⟩)
  have hRest : MiniStateOk lib
      (seqMini (seqMini (tvASAudit2N.compile 0)
          (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 4))) <|
        seqMini (whileMini (tvASAuditInitCond.compile 0) tvASAuditInitBody) <|
        seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 12).compile 0) (setLocalProg 0 7)) <|
        seqMini (whileMini (tvASAuditStageCond.compile 0) (tvASAuditLoopBody stageOff)) <|
          tvASAuditEpilogue)
      cfg dataBits witBits P1 Final
      (14 + ((p.J + 1) * (11 + tvASAuditInitStepTime + 2) + 6 +
        (p.J + 1) * (11 + tvASAuditStepTime stTime + 2) + 44)) := by
    refine miniStateOk_exists_elim fun Z => miniStateOk_of_pure fun hZ0 => ?_
    let Mut1 (a : ℕ) := Mut0 a ∨ (Z ≤ a ∧ a < Z + E)
    let P2 (s2 : MiniState) := ∃ tbls, Z + E ≤ tbls ∧ tbls + 2 * N ≤ s2.mem.length ∧
      FrameInv cfg (fun a => Mut1 a ∨ (tbls ≤ a ∧ a < tbls + 2 * N)) dataBits witBits fp 12 s0
        (tvASAuditEnv P stop ops Z tbls 0 0 0 0 0 0 0) vs cs (E + 2 * N + 60) s2 ∧
      ∀ idx, idx < E → s2.mem[Z + idx]? = some 0
    have hA2 : MiniStateOk lib _ cfg dataBits witBits
        (fun s1 => Z + E ≤ s1.mem.length ∧
          FrameInv cfg Mut1 dataBits witBits fp 12 s0
            (tvASAuditEnv P stop ops Z 0 0 0 0 0 0 0 0) vs cs (E + 26) s1 ∧
          ∀ idx, idx < E → s1.mem[Z + idx]? = some 0) P2 14 :=
      CoreSubroutines.miniStateOk_allocSet (i := 4) (lenE := tvASAudit2N)
        (envOf := fun _ => tvASAuditEnv P stop ops Z 0 0 0 0 0 0 0 0) (Δ := E + 26)
        (fun _ ⟨_, hfi, _⟩ => by
          have := hfi.2.2; have := hsb.1; have := hsb.2
          dsimp only [tvASAuditBodyMem, E, p, N] at *
          refine ⟨hfi, ?_, by change _ + 2 * (stop + 1) + 16 + 18 ≤ _; omega⟩
          exact ⟨tvAS_binMul, by dsimp only [MiniExpr.safe]; omega,
            ⟨tvAS_binAdd, trivial, by dsimp only [MiniExpr.safe]; omega,
              by dsimp only [MiniBinSafe, MiniExpr.eval, tvASAuditEnv]; omega⟩,
            by dsimp only [tvASAuditN, MiniBinSafe, MiniExpr.eval, miniBinEval,
              tvASAuditEnv]; omega⟩)
        (fun _ _ tbls ⟨hZE, _, hzz⟩ hle _ hfi2 hfr12 hzt => by
          dsimp only [tvASAudit2N, tvASAuditN, MiniExpr.eval, miniBinEval,
            tvASAuditEnv] at hfi2 hfr12 hzt
          have hupd : Function.update (tvASAuditEnv P stop ops Z 0 0 0 0 0 0 0 0) 4 tbls =
              tvASAuditEnv P stop ops Z tbls 0 0 0 0 0 0 0 := by funext k; fin_cases k <;> rfl
          rw [hupd] at hfi2
          exact ⟨tbls, le_trans hZE hle, tvAS_alloc_end_le (by omega) hzt,
            ⟨hfi2.1, hfi2.2.1, by
                have h2 := hfi2.2.2; change _ ≤ _ + (E + 26 + 2 * N + 16 + 12) at h2; omega⟩,
            fun idx hidx => (hfr12.2 _ (by omega) (by omega) (by omega)).trans (hzz idx hidx)⟩)
    have hAfter : MiniStateOk lib
        (seqMini (whileMini (tvASAuditInitCond.compile 0) tvASAuditInitBody) <|
          seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 12).compile 0) (setLocalProg 0 7)) <|
          seqMini (whileMini (tvASAuditStageCond.compile 0) (tvASAuditLoopBody stageOff)) <|
            tvASAuditEpilogue)
        cfg dataBits witBits P2 Final
        ((p.J + 1) * (11 + tvASAuditInitStepTime + 2) + 6 +
          (p.J + 1) * (11 + tvASAuditStepTime stTime + 2) + 44) := by
      refine miniStateOk_exists_elim fun tbls => miniStateOk_of_pure fun ht0 => ?_
      intro c1 he1
      exact (tvASAuditCtx.mk cfg dataBits witBits Mut0 vs cs fp orig s0 stMem P stop ops Z
        tbls).run hSt hW hfp horig hfps0 hBound hfr0 hP hv hstop hpv hops hmax hZ0 ht0 he1
    intro c1 he1; exact miniStateOk_seq hA2 hAfter he1
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by dsimp only [tvASAuditBodyTime, p]; omega) (miniStateOk_seq hA1 hRest))
    hext hc hrel hlen hpc hfi0 hcont

end Audit

end Superlinear.ComputationBridge.TransferAudit

