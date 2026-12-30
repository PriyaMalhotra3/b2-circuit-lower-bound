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

public import Superlinear.CompressionBridge.CompressionDiagPackPlanPart2

/-!
# Compression-to-Diag `hBuildPackPlan` (Phase 4b and Top-Level Builder)

Completes `hBuildPackPlan` for `canonPack` Move 5 (`canonPackSt5`), building on
`CompressionDiagPackPlanPart1` and `CompressionDiagPackPlanPart2`:
- Phase 4b (`packPlanHPhase4`): per-vertex `outSlotsL`, `inSlotsL`, `uRel`/`wRel`,
  site rows (`demSlices`, `supSegList`), slot maps, and `vertHdr`.
- Top-level `hBuildPackPlan`, structural lemmas, cost bound, and `evalMemStmt_hBuildPackPlan`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### §1: Phase 4b `MemStmt` Definitions and Well-Formedness -/

section PackPlanPhase4b

private lemma ppl_keep_empty {cl : List ℕ} {s v : ℕ} {w1 w2 : ℕ → ℕ}
    (hf : packPlanFr cl 0 0 w1 w2) (hs : 32 ≤ s ∧ s < 300)
    (hn : packPlanNotInB s cl = true) (hv : w1 s = v) : w2 s = v :=
  (packPlanFr_reg hf (Or.inl rfl) hs hn).trans hv

private lemma ppl_keepH_empty {cl : List ℕ} {x v : ℕ} {w1 w2 : ℕ → ℕ}
    (hf : packPlanFr cl 0 0 w1 w2) (hcl : packPlanAllLt300B cl = true)
    (hx : 300 ≤ x) (hv : w1 x = v) : w2 x = v :=
  (packPlanFr_heap hf hcl hx (Or.inr (Nat.zero_le _))).trans hv

private lemma ppl_keep_ge {cl : List ℕ} {lo hi s v : ℕ} {w1 w2 : ℕ → ℕ}
    (hf : packPlanFr cl lo hi w1 w2) (hlo : 300 ≤ lo) (hs : 32 ≤ s ∧ s < 300)
    (hn : packPlanNotInB s cl = true) (hv : w1 s = v) : w2 s = v :=
  (packPlanFr_reg hf (Or.inr hlo) hs hn).trans hv

private lemma ppl_keep_addr {w1 w2 : ℕ → ℕ} {addr s v : ℕ}
    (hf : ∀ x, 32 ≤ x → x ≠ addr → w2 x = w1 x) (ha : 300 ≤ addr)
    (hs : 32 ≤ s ∧ s < 300) (hv : w1 s = v) : w2 s = v :=
  (hf s hs.1 (packPlan_ne_reg ha hs.2).symm).trans hv

private lemma ppl_wf_a {K d : ℕ} {e : HExpr} (hd : d < 300) (hsp : e.depth ≤ 32)
    (hv : packPlanVarsInB e = true) (hc : e.maxConst ≤ K) : packPlanWF K (hAssign d e) :=
  packPlanWF_assign hd hsp hv hc

/-- Loop body of `packPlanHEmitSupList`. -/
def packPlanHEmitSupBody (tbl : Fin 6 → List ℕ) : MemStmt :=
  mSeqList
    [ packPlanHLoad2 95 243 dvJ 88 89,
      hAssign 90 (eShl (eV 88) (eC 3)),
      packPlanHSwitch6 89 (fun v0 => packPlanHWriteOffs dvHeap 90 (tbl v0)) ]

/-- Emits `outSlotsL` or `inSlotsL` from `sitePairs` (`243`, len `244`), saving `(rPtr, rLen)`. -/
def packPlanHEmitSupList (tbl : Fin 6 → List ℕ) (rPtr rLen : ℕ) : MemStmt :=
  mSeqList
    [ hAssign rPtr (eV dvHeap),
      hForRange dvJ dvJBnd (eC 0) (eV 244) (packPlanHEmitSupBody tbl),
      hAssign rLen (eSub (eV dvHeap) (eV rPtr)) ]

/-- Records `rRel[90] := 249` and advances `249` by `aTbl[3 * 90 + 2]`. -/
def packPlanHScanDemStep (rRel : ℕ) : MemStmt :=
  mSeqList
    [ hStore (eAdd (eV rRel) (eV 90)) (eV 249),
      hAssign 91 (eAdd (eV packPlanRATbl) (eMul (eV 90) (eC 3))),
      hAssign 91 (eLoad (eAdd (eV 91) (eC 2))),
      hAssign 249 (eAdd (eV 249) (eV 91)) ]

def packPlanHScanDemBody (vA vB rRel : ℕ) : MemStmt :=
  .seq (packPlanHLoad2 95 243 dvJ 88 89)
    (hIfZero (eXor (eV 89) (eC vA))
      (.seq (hAssign 90 (eV 88)) (packPlanHScanDemStep rRel))
      (hIfZero (eXor (eV 89) (eC vB))
        (.seq (hAssign 90 (eLoad (eAdd (eV packPlanRGamToCd) (eV 88))))
          (packPlanHScanDemStep rRel))
        .nop))

/-- Scans `sitePairs` to populate `uRel` (`vA=0, vB=2`) or `wRel` (`vA=1, vB=3`) and advance `249`.
-/
def packPlanHScanDem (vA vB rRel : ℕ) : MemStmt :=
  hForRange dvJ dvJBnd (eC 0) (eV 244) (packPlanHScanDemBody vA vB rRel)

/-- Emits `demSlices` (length 1), `supSegList`, and 7-word `sRow` for `v₀ ∈ {0, 1, 2, 3}`. -/
noncomputable def packPlanHEmitSiteRowDem (v0 : Fin 6) (useCd : Bool) (rRel : ℕ) : MemStmt :=
  mSeqList
    [ if useCd then hAssign 91 (eLoad (eAdd (eV packPlanRGamToCd) (eV 88)))
      else hAssign 91 (eV 88),
      hAssign 92 (eLoad (eAdd (eV rRel) (eV 91))),
      hAssign 91 (eAdd (eV packPlanRATbl) (eMul (eV 91) (eC 3))),
      hAssign 93 (eLoad (eAdd (eV 91) (eC 2))),
      hAssign 91 (eV dvHeap),
      packPlanHWriteItems dvHeap [.inl 0, .inr 92, .inr 93],
      hAssign 92 (eV dvHeap),
      packPlanHWriteSupSegs dvHeap 90 (packPlanSupSegPairs v0),
      packPlanHWriteItems 94
        [.inr 88, .inl (Fintype.equivFin six_site_net.V v0).val, .inl 1, .inr 91,
         .inl (packPlanSupSegPairs v0).length, .inr 92, .inr 93] ]

/-- Emits empty `demSlices`, `supSegList`, and 7-word `sRow` for `v₀ ∈ {4, 5}`. -/
noncomputable def packPlanHEmitSiteRowPlain (v0 : Fin 6) : MemStmt :=
  mSeqList
    [ hAssign 92 (eV dvHeap),
      packPlanHWriteSupSegs dvHeap 90 (packPlanSupSegPairs v0),
      packPlanHWriteItems 94
        [.inr 88, .inl (Fintype.equivFin six_site_net.V v0).val, .inl 0, .inr 92,
         .inl (packPlanSupSegPairs v0).length, .inr 92, .inl 0] ]

noncomputable def packPlanHEmitSiteRow : Fin 6 → MemStmt
  | 0 => packPlanHEmitSiteRowDem 0 false packPlanRURel
  | 1 => packPlanHEmitSiteRowDem 1 false packPlanRWRel
  | 2 => packPlanHEmitSiteRowDem 2 true packPlanRURel
  | 3 => packPlanHEmitSiteRowDem 3 true packPlanRWRel
  | 4 => packPlanHEmitSiteRowPlain 4
  | 5 => packPlanHEmitSiteRowPlain 5

noncomputable def packPlanHEmitSiteRowsBody : MemStmt :=
  mSeqList
    [ packPlanHLoad2 95 243 dvJ 88 89,
      hAssign 90 (eShl (eV 88) (eC 3)),
      hAssign 94 (eAdd (eV 250) (eMul (eV dvJ) (eC 7))),
      packPlanHSwitch6 89 packPlanHEmitSiteRow ]

/-- Allocates and fills all 7-word site rows (pointer saved in `250`) and their sub-arrays. -/
noncomputable def packPlanHEmitSiteRows : MemStmt :=
  mSeqList
    [ hAssign 250 (eV dvHeap),
      hAssign dvHeap (eAdd (eV dvHeap) (eMul (eV 244) (eC 7))),
      hForRange dvJ dvJBnd (eC 0) (eV 244) packPlanHEmitSiteRowsBody ]

def packPlanHEmitSlotMapBody (rRel : ℕ) : MemStmt :=
  mSeqList
    [ hAssign 88 (eAdd (eV 255) (eMul (eV dvJ) (eC 2))),
      hAssign 88 (eLoad (eV 88)),
      hAssign 88 (eLoad (eAdd (eV rRel) (eV 88))),
      packPlanHWriteItems dvHeap [.inl 1, .inr 88] ]

/-- Emits `row + 7` (`outSlots`) or `row + 8` (`inSlots`) `(1, rel)` pairs, saving ptr in `rOut`. -/
def packPlanHEmitSlotMap (degOff ptrOff rRel rOut : ℕ) : MemStmt :=
  mSeqList
    [ hAssign rOut (eV dvHeap),
      hAssign 254 (eLoad (eAdd (eV 253) (eC degOff))),
      hAssign 255 (eLoad (eAdd (eV 253) (eC ptrOff))),
      hForRange dvJ dvJBnd (eC 0) (eV 254) (packPlanHEmitSlotMapBody rRel) ]

/-- Per-vertex body of Phase 4. -/
noncomputable def packPlanHPhase4Body (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign 253 (eAdd (eV packPlanRVTbl) (eMul (eV dvI) (eC 5))),
      packPlanHBuildSitePairs m,
      packPlanHEmitSupList packPlanSupOutEIdxs 245 246,
      packPlanHEmitSupList packPlanSupInEIdxs 247 248,
      hAssign 249 (eC 0),
      packPlanHScanDem 0 2 packPlanRURel,
      packPlanHScanDem 1 3 packPlanRWRel,
      packPlanHEmitSiteRows,
      packPlanHEmitSlotMap 0 3 packPlanRURel 251,
      packPlanHEmitSlotMap 1 4 packPlanRWRel 252,
      hAssign 95 (eAdd (eV packPlanRVertHdr) (eMul (eV dvI) (eC 9))),
      packPlanHWriteItems 95
        [.inr 246, .inr 245, .inr 248, .inr 247, .inr 249, .inr 244, .inr 250, .inr 251, .inr 252] ]

/-- Phase 4: builds `vertHdr` and all per-vertex sub-arrays in `[pt.pool, planEnd)`. -/
noncomputable def packPlanHPhase4 (m : ℕ) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV packPlanRNumV) (packPlanHPhase4Body m)

def packPlanSupListCost (m w : ℕ) : ℕ := 296 + canonPackSitesBound m * (66 * w + 3404)
def packPlanScanDemCost (m w : ℕ) : ℕ := 126 + canonPackSitesBound m * (132 * w + 1614)
def packPlanSiteRowsCost (m w : ℕ) : ℕ :=
  66 * w + 386 + canonPackSitesBound m * (198 * w + 12924)
def packPlanSlotMapCost (m w : ℕ) : ℕ := 456 + canonPackDeg4 m * (66 * w + 1014)
def packPlanPhase4BodyCost (m w : ℕ) : ℕ :=
  132 * w + 2270 + packPlanSitePairsCost m w + 2 * packPlanSupListCost m w +
    2 * packPlanScanDemCost m w + packPlanSiteRowsCost m w + 2 * packPlanSlotMapCost m w
def packPlanPhase4Cost (nX Lp m w : ℕ) : ℕ :=
  packPlanNumV nX Lp m * (packPlanPhase4BodyCost m w + 174) + 126

private lemma ppl_emitSupBody_wf {K : ℕ} (h8 : 8 ≤ K) (tbl : Fin 6 → List ℕ)
    (ht : ∀ v x, x ∈ tbl v → x < 8) : packPlanWF K (packPlanHEmitSupBody tbl) :=
  packPlanWF_seq (packPlanHLoad2_wf (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanHSwitch6_wf (by omega) (by decide) _ fun v =>
        packPlanHWriteOffs_wf (by omega) (by decide) (by decide) (tbl v)
          fun x hx => by have := ht v x hx; omega))

private lemma ppl_emitSupList_wf {K rPtr rLen : ℕ} (h8 : 8 ≤ K) (tbl : Fin 6 → List ℕ)
    (ht : ∀ v x, x ∈ tbl v → x < 8) (hp : 32 ≤ rPtr ∧ rPtr < 300) (hl : rLen < 300) :
    packPlanWF K (packPlanHEmitSupList tbl rPtr rLen) :=
  packPlanWF_seq (ppl_wf_a hp.2 (by simp [HExpr.depth]) rfl (Nat.zero_le K))
    (packPlanWF_seq (packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
        (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (Nat.zero_le K)
        (ppl_emitSupBody_wf h8 tbl ht))
      (ppl_wf_a hl (by simp [HExpr.depth]) (by simp [packPlanVarsInB, dvHeap, hp])
        (by simp [HExpr.maxConst])))

private lemma ppl_scanDemBody_wf {K vA vB rRel : ℕ} (h3 : 3 ≤ K) (ha : vA ≤ K) (hb : vB ≤ K)
    (hr : 32 ≤ rRel ∧ rRel < 300) : packPlanWF K (packPlanHScanDemBody vA vB rRel) := by
  have hS : packPlanWF K (packPlanHScanDemStep rRel) :=
    packPlanWF_seq (packPlanWF_store (by simp [HExpr.depth]) (by simp [HExpr.depth])
        (by simp [packPlanVarsInB, hr]) rfl (by simp [HExpr.maxConst]) (Nat.zero_le K))
      (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
          (by simp [HExpr.maxConst, h3]))
      (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
          (by simp [HExpr.maxConst]; omega))
        (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))))
  exact packPlanWF_seq (packPlanHLoad2_wf (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (packPlanWF_ifZero (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst, ha])
      (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (Nat.zero_le K)) hS)
      (packPlanWF_ifZero (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst, hb])
        (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
            (by simp [HExpr.maxConst])) hS)
        (packPlanWF_nop K)))

private lemma ppl_emitSiteRowDem_wf {K rRel : ℕ} (h16 : 16 ≤ K) (v0 : Fin 6) (useCd : Bool)
    (hr : 32 ≤ rRel ∧ rRel < 300) : packPlanWF K (packPlanHEmitSiteRowDem v0 useCd rRel) := by
  obtain ⟨hslen, hsok⟩ := packPlanSupSegPairs_props v0
  have hvlt : (Fintype.equivFin six_site_net.V v0).val < 6 :=
    (Fin.isLt _).trans_eq packPlan_six_cardV
  have h0 : packPlanWF K (if useCd then hAssign 91 (eLoad (eAdd (eV packPlanRGamToCd) (eV 88)))
      else hAssign 91 (eV 88)) := by
    cases useCd
    · exact ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (Nat.zero_le K)
    · exact ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst])
  dsimp only [packPlanHEmitSiteRowDem, mSeqList]
  refine packPlanWF_seq h0 (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth])
      (by simp [packPlanVarsInB, hr]) (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (Nat.zero_le K))
    (packPlanWF_seq (packPlanHWriteItems_wf (by omega) (by decide) _ fun it hit => ?_)
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (Nat.zero_le K))
    (packPlanWF_seq (packPlanHWriteSupSegs_wf (by omega) (by decide) (by decide) _
      fun p hp => ⟨by have := (hsok p hp).1; omega, by have := (hsok p hp).2; omega⟩)
      (packPlanHWriteItems_wf (by omega) (by decide) _ fun it hit => ?_))))))))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact Nat.zero_le K
    · exact (by decide : 32 ≤ 92 ∧ 92 < 300)
    · exact (by decide : 32 ≤ 93 ∧ 93 < 300)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : 32 ≤ 88 ∧ 88 < 300)
    · dsimp only [Sum.elim_inl]; omega
    · dsimp only [Sum.elim_inl]; omega
    · exact (by decide : 32 ≤ 91 ∧ 91 < 300)
    · dsimp only [Sum.elim_inl]; omega
    · exact (by decide : 32 ≤ 92 ∧ 92 < 300)
    · exact (by decide : 32 ≤ 93 ∧ 93 < 300)

private lemma ppl_emitSiteRowPlain_wf {K : ℕ} (h16 : 16 ≤ K) (v0 : Fin 6) :
    packPlanWF K (packPlanHEmitSiteRowPlain v0) := by
  obtain ⟨hslen, hsok⟩ := packPlanSupSegPairs_props v0
  have hvlt : (Fintype.equivFin six_site_net.V v0).val < 6 :=
    (Fin.isLt _).trans_eq packPlan_six_cardV
  refine packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (Nat.zero_le K))
    (packPlanWF_seq (packPlanHWriteSupSegs_wf (by omega) (by decide) (by decide) _
      fun p hp => ⟨by have := (hsok p hp).1; omega, by have := (hsok p hp).2; omega⟩)
      (packPlanHWriteItems_wf (by omega) (by decide) _ fun it hit => ?_))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : 32 ≤ 88 ∧ 88 < 300)
  · dsimp only [Sum.elim_inl]; omega
  · exact Nat.zero_le K
  · exact (by decide : 32 ≤ 92 ∧ 92 < 300)
  · dsimp only [Sum.elim_inl]; omega
  · exact (by decide : 32 ≤ 92 ∧ 92 < 300)
  · exact Nat.zero_le K

private lemma ppl_emitSiteRowsBody_wf {K : ℕ} (h16 : 16 ≤ K) :
    packPlanWF K packPlanHEmitSiteRowsBody :=
  packPlanWF_seq (packPlanHLoad2_wf (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanHSwitch6_wf (by omega) (by decide) _ fun v => by
        fin_cases v
        · exact ppl_emitSiteRowDem_wf h16 0 false (by decide)
        · exact ppl_emitSiteRowDem_wf h16 1 false (by decide)
        · exact ppl_emitSiteRowDem_wf h16 2 true (by decide)
        · exact ppl_emitSiteRowDem_wf h16 3 true (by decide)
        · exact ppl_emitSiteRowPlain_wf h16 4
        · exact ppl_emitSiteRowPlain_wf h16 5)))

private lemma ppl_emitSlotMapBody_wf {K rRel : ℕ} (h2 : 2 ≤ K) (hr : 32 ≤ rRel ∧ rRel < 300) :
    packPlanWF K (packPlanHEmitSlotMapBody rRel) :=
  packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst, h2]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth])
        (by simp [packPlanVarsInB, hr]) (by simp [HExpr.maxConst]))
      (packPlanHWriteItems_wf (by omega) (by decide) _ fun it hit => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl
        · dsimp only [Sum.elim_inl]; omega
        · exact (by decide : 32 ≤ 88 ∧ 88 < 300))))

private lemma ppl_emitSlotMap_wf {K dO pO rRel rOut : ℕ} (h4 : 4 ≤ K) (hd : dO ≤ K) (hp : pO ≤ K)
    (hr : 32 ≤ rRel ∧ rRel < 300) (ho : rOut < 300) :
    packPlanWF K (packPlanHEmitSlotMap dO pO rRel rOut) :=
  packPlanWF_seq (ppl_wf_a ho (by simp [HExpr.depth]) rfl (Nat.zero_le K))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst, hd]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst, hp]))
      (packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
        (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (Nat.zero_le K)
        (ppl_emitSlotMapBody_wf (by omega) hr))))

lemma packPlanHPhase4Body_wf {K m : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) :
    packPlanWF K (packPlanHPhase4Body m) := by
  have h16 : 16 ≤ K := le_trans (packPlan_param_lt_J m).1 hJ
  have hSR : packPlanWF K packPlanHEmitSiteRows :=
    packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (Nat.zero_le K))
      (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
          (by simp [HExpr.maxConst]; omega))
        (packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
          (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (Nat.zero_le K)
          (ppl_emitSiteRowsBody_wf h16)))
  have hSD : ∀ vA vB rRel, vA ≤ K → vB ≤ K → 32 ≤ rRel ∧ rRel < 300 →
      packPlanWF K (packPlanHScanDem vA vB rRel) := fun _ _ _ ha hb hr =>
    packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
      (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (Nat.zero_le K)
      (ppl_scanDemBody_wf (by omega) ha hb hr)
  refine packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (packPlanHBuildSitePairs_wf hJ)
    (packPlanWF_seq (ppl_emitSupList_wf (by omega) packPlanSupOutEIdxs
      (fun v => (packPlanSupOutEIdxs_props v).2) (by decide) (by decide))
    (packPlanWF_seq (ppl_emitSupList_wf (by omega) packPlanSupInEIdxs
      (fun v => (packPlanSupInEIdxs_props v).2) (by decide) (by decide))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (Nat.zero_le K))
    (packPlanWF_seq (hSD 0 2 packPlanRURel (Nat.zero_le K) (by omega) (by decide))
    (packPlanWF_seq (hSD 1 3 packPlanRWRel (by omega) (by omega) (by decide))
    (packPlanWF_seq hSR
    (packPlanWF_seq (ppl_emitSlotMap_wf (by omega) (Nat.zero_le K) (by omega)
      (by decide) (by decide))
    (packPlanWF_seq (ppl_emitSlotMap_wf (by omega) (by omega) (by omega)
      (by decide) (by decide))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst]; omega))
      (packPlanHWriteItems_wf (by omega) (by decide) _ fun it hit => ?_)))))))))))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [Sum.elim_inr]; decide)

lemma packPlanHPhase4_wf {K m : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) :
    packPlanWF K (packPlanHPhase4 m) := by
  have h16 := (packPlan_param_lt_J m).1
  exact packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
    (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (Nat.zero_le K) (packPlanHPhase4Body_wf hJ)

/-! ### §2: Correctness of `emitSupList`, `scanDem`, `emitSiteRows`, and `emitSlotMap` -/

private lemma ppl_list_flatMap_len_le {α β : Type*} (f : α → List β) (B : ℕ)
    (hB : ∀ a, (f a).length ≤ B) : ∀ l : List α, (l.flatMap f).length ≤ B * l.length
  | [] => by simp
  | a :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ih := ppl_list_flatMap_len_le f B hB xs
    have ha := hB a
    have : B * (xs.length + 1) = B * xs.length + B := by ring
    omega

private lemma ppl_list_take_succ_flatMap {α β : Type*} (l : List α) (f : α → List β)
    {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).flatMap f = (l.take k).flatMap f ++ f (l[k]'hk) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.flatMap_append, List.flatMap_singleton]

private lemma ppl_emitSupList {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (tbl : Fin 6 → List ℕ) (rPtr rLen : ℕ) (pairs : List (ℕ × Fin 6))
    {m pairsP hp numG : ℕ}
    (htbl : ∀ v, (tbl v).length ≤ 8 ∧ ∀ x ∈ tbl v, x < 8)
    (hrP : 32 ≤ rPtr ∧ rPtr < 300)
    (hrP_not : packPlanNotInB rPtr [49, 80, 81, 88, 89, 90, 95, 243, 244] = true)
    (hrPL : rPtr ≠ rLen) (hrLH : dvHeap ≠ rLen) (hrL300 : rLen < 300)
    (hpairs_g : ∀ pr ∈ pairs, pr.1 < numG)
    (hlen_bd : pairs.length ≤ canonPackSitesBound m)
    (h8Gw : 8 * numG < 2 ^ w)
    (hpP300 : 300 ≤ pairsP) (hpP_le : pairsP + 2 * pairs.length ≤ hp)
    (hend : hp + 8 * pairs.length < 2 ^ w)
    (hR0 : wm 243 = pairsP) (hR1 : wm 244 = pairs.length) (hHp : wm dvHeap = hp)
    (hPM : PackPlanPairsMem wm pairsP (pairs.map fun pr => (pr.1, pr.2.val))) :
    let out := pairs.flatMap fun pr => (tbl pr.2).map (fun x => pr.1 * 8 + x)
    packPlanRuns w R A u Dc (packPlanHEmitSupList tbl rPtr rLen) wm om (packPlanSupListCost m w)
      (fun w' => w' rPtr = hp ∧ w' rLen = out.length ∧ w' dvHeap = hp + out.length ∧
        out.length ≤ 8 * pairs.length ∧
        (∀ (j : ℕ) (hj : j < out.length), w' (hp + j) = out[j]'hj) ∧
        packPlanFr [49, 80, 81, 88, 89, 90, 95, rPtr, rLen] hp (hp + out.length) wm w') := by
  intro out
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have hhp : 300 ≤ hp := le_trans hpP300 (le_trans (Nat.le_add_right _ _) hpP_le)
  have h3w : 3 < w := lt_of_lt_of_le (by decide) hw
  let seg : ℕ × Fin 6 → List ℕ := fun pr => (tbl pr.2).map (fun x => pr.1 * 8 + x)
  have hout_le : out.length ≤ 8 * pairs.length :=
    ppl_list_flatMap_len_le seg 8 (fun pr => by
      dsimp only [seg]; rw [List.length_map]; exact (htbl pr.2).1) pairs
  have hcost : 50 + ((pairs.length * ((66 * w + 3230) + 174) + 126) + 120) ≤
      packPlanSupListCost m w := by
    dsimp only [packPlanSupListCost]
    have hm := Nat.mul_le_mul_right (66 * w + 3404) hlen_bd
    have he : 50 + (pairs.length * (66 * w + 3230 + 174) + 126 + 120) =
        296 + pairs.length * (66 * w + 3404) := by ring
    rw [he]; exact Nat.add_le_add_left hm 296
  have hrP_nm := packPlan_notMem_of_B hrP_not
  have hne_of : ∀ x, x ∈ ([49, 80, 81, 88, 89, 90, 95, 243, 244] : List ℕ) → x ≠ rPtr :=
    fun x hx h => hrP_nm (h ▸ hx)
  let clL : List ℕ := [49, 80, 81, 88, 89, 90, 95]
  have hns := (ppl_emitSupBody_wf (K := 8) le_rfl tbl (fun v => (htbl v).2)).2.2
  dsimp only [packPlanHEmitSupList, mSeqList]
  refine packPlan_cost hcost ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aV hw hwm rPtr dvHeap (by decide) hHp) fun w1 hw1 ⟨vp1, f1⟩ => ?_
  have hR1_1 := packPlan_keep f1 (by decide) (hne_of 244 (by simp)) hR1
  have hR0_1 := packPlan_keep f1 (by decide) (hne_of 243 (by simp)) hR0
  have hHp_1 := packPlan_keep f1 (by decide) (hne_of 49 (by simp)) hHp
  refine packPlan_seq hw1_le hw1
    (packPlan_for0V hw dvJ dvJBnd 244 (by decide) (by decide) (by decide) (by decide) (by decide)
      pairs.length (packPlanHEmitSupBody tbl) (66 * w + 3230) hns hw1 hR1_1
      (fun k w' =>
        let ok := (pairs.take k).flatMap seg
        w' dvHeap = hp + ok.length ∧
        (∀ (j : ℕ) (hj : j < ok.length), w' (hp + j) = ok[j]'hj) ∧
        packPlanFr clL hp (hp + ok.length) w1 w')
      (fun k wa wb heq ⟨h1, h2, h3⟩ =>
        ⟨(heq dvHeap (by decide) (by decide) (by decide)).symm.trans h1,
         fun j hj => (heq _ (le_trans (by decide) (le_trans hhp (Nat.le_add_right _ _)))
           (packPlan_ne_reg (le_trans hhp (Nat.le_add_right _ _)) (by decide))
           (packPlan_ne_reg (le_trans hhp (Nat.le_add_right _ _)) (by decide))).symm.trans
             (h2 j hj),
         packPlan_fr_idx_bnd rfl rfl heq h3⟩)
      ⟨hHp_1, fun _ h => absurd h (Nat.not_lt_zero _), packPlanFr_refl _ _ _ _⟩
      (fun k wa oma hk hwa hj hjb ⟨hHpa, hprev, hfr⟩ => by
        let pr := pairs[k]'hk
        let ok := (pairs.take k).flatMap seg
        have hsucc : (pairs.take (k + 1)).flatMap seg = ok ++ seg pr :=
          ppl_list_take_succ_flatMap pairs seg hk
        have hseg_len : (seg pr).length = (tbl pr.2).length := List.length_map _
        have hlen_eq : ((pairs.take (k + 1)).flatMap seg).length =
            ok.length + (tbl pr.2).length := by
          rw [hsucc, List.length_append, hseg_len]
        have hok_le : ok.length + (tbl pr.2).length ≤ out.length := by
          have h1 : ((pairs.take (k + 1)).flatMap seg).length ≤ out.length := by
            dsimp only [out]
            conv_rhs => rw [← List.take_append_drop (k + 1) pairs, List.flatMap_append,
              List.length_append]
            exact Nat.le_add_right _ _
          exact hlen_eq.symm.trans_le h1
        have hpk_lt : pairsP + 2 * k + 1 < hp := by
          have h2 : 2 * (k + 1) ≤ 2 * pairs.length := Nat.mul_le_mul_left 2 hk
          have h1 : 2 * k + 1 < 2 * (k + 1) := by
            rw [Nat.mul_add]; exact Nat.add_lt_add_left (by decide : 1 < 2) _
          exact lt_of_lt_of_le (by
            rw [Nat.add_assoc]
            exact Nat.add_lt_add_left (lt_of_lt_of_le h1 h2) pairsP) hpP_le
        have hpk0_300 : 300 ≤ pairsP + 2 * k := le_trans hpP300 (Nat.le_add_right _ _)
        have hpk1_300 : 300 ≤ pairsP + 2 * k + 1 := le_trans hpk0_300 (Nat.le_add_right _ _)
        have hpm_k := hPM k (by rw [List.length_map]; exact hk)
        simp only [List.getElem_map] at hpm_k
        have hm0 : wa (pairsP + 2 * k) = pr.1 :=
          (packPlanFr_heap hfr rfl hpk0_300
            (Or.inl (lt_of_le_of_lt (Nat.le_add_right _ 1) hpk_lt))).trans
            (packPlan_keepH f1 hrP.2 hpk0_300 hpm_k.1)
        have hm1 : wa (pairsP + 2 * k + 1) = pr.2.val :=
          (packPlanFr_heap hfr rfl hpk1_300 (Or.inl hpk_lt)).trans
            (packPlan_keepH f1 hrP.2 hpk1_300 hpm_k.2)
        have hpg : pr.1 < numG := hpairs_g pr (List.getElem_mem hk)
        have hg8_lt : ∀ x, x < 8 → pr.1 * 8 + x < 2 ^ w := fun x hx => by
          have := packPlan_mulAdd_lt hpg hx
          exact lt_trans (this.trans_eq (Nat.mul_comm _ _)) h8Gw
        have hhp_ok : 300 ≤ hp + ok.length := le_trans hhp (Nat.le_add_right _ _)
        have hhp_ok_w : hp + ok.length + (tbl pr.2).length < 2 ^ w := by
          rw [Nat.add_assoc]
          exact lt_of_le_of_lt (Nat.add_le_add_left (le_trans hok_le hout_le) hp) hend
        dsimp only [packPlanHEmitSupBody, mSeqList]
        refine packPlan_cost (c1 := (66 * w + 430) + (120 + (600 + 2080))) (le_of_eq (by ring)) ?_
        refine packPlan_seq hw1_le hwa
          (packPlan_load2 hw hwa 95 243 dvJ 88 89 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hpP300
            (lt_trans hpk_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hend))
            (ppl_keep_ge hfr hhp (by decide) rfl hR0_1) hj hm0 hm1)
          fun u1 hu1 ⟨ug, uv, q1⟩ => ?_
        refine packPlan_seq hw1_le hu1
          (packPlan_aShlC hw hu1 90 88 3 (by decide) ug h3w
            (by simpa using hg8_lt 0 (by decide))) fun u2 hu2 ⟨ug8, q2⟩ => ?_
        have t2 : packPlanFr [88, 89, 90, 95] 0 0 wa u2 :=
          packPlan_fr_cons_reg (packPlanFr_widen_empty rfl q1) rfl q2
        refine packPlan_switch6 hw hu2 89 (by decide) _ pr.2
          (packPlan_keep q2 (by decide) (by decide) uv) 2080 fun u3 hu3 q3 => ?_
        have t3 := packPlanFr_trans t2 (packPlanFr_of_ge32 q3)
        have hlen_v := (htbl pr.2).1
        refine packPlan_mono (c1 := 260 * (tbl pr.2).length) (Nat.mul_le_mul_left 260 hlen_v)
          (packPlan_writeOffs hw dvHeap 90 (by decide) (by decide) (by decide) (tbl pr.2) hu3
            (ppl_keep_empty t3 (by decide) rfl hHpa) ((q3 90 (by decide)).trans ug8)
            hhp_ok hhp_ok_w (fun x hx => hg8_lt x ((htbl pr.2).2 x hx)))
          fun u4 _ ⟨hHp4, hget4, q4⟩ => ?_
        refine ⟨ppl_keep_ge q4 hhp_ok (by decide) rfl (ppl_keep_empty t3 (by decide) rfl hj),
          ppl_keep_ge q4 hhp_ok (by decide) rfl (ppl_keep_empty t3 (by decide) rfl hjb),
          by rw [hlen_eq, ← Nat.add_assoc]; exact hHp4,
          fun j hj' => ?_, ?_⟩
        · by_cases hlt : j < ok.length
          · have hj300 : 300 ≤ hp + j := le_trans hhp (Nat.le_add_right _ _)
            simp only [hsucc, List.getElem_append_left hlt]
            exact (packPlanFr_heap q4 rfl hj300 (Or.inl (Nat.add_lt_add_left hlt hp))).trans
              (ppl_keepH_empty t3 rfl hj300 (hprev j hlt))
          · have hge : ok.length ≤ j := Nat.le_of_not_lt hlt
            have hsub : j - ok.length < (tbl pr.2).length :=
              Nat.sub_lt_left_of_lt_add hge (hj'.trans_eq hlen_eq)
            simp only [hsucc, List.getElem_append_right hge, seg, List.getElem_map]
            have hje : hp + j = hp + ok.length + (j - ok.length) := by
              rw [Nat.add_assoc, Nat.add_sub_cancel' hge]
            rw [hje]
            exact hget4 ⟨j - ok.length, hsub⟩
        · rw [hlen_eq, ← Nat.add_assoc]
          exact packPlanFr_trans
            (packPlanFr_trans (packPlanFr_widen rfl le_rfl (Nat.le_add_right _ _) hfr)
              (packPlanFr_widen_empty rfl t3))
            (packPlanFr_widen rfl (Nat.le_add_right _ _) le_rfl q4)))
    fun w2 hw2 ⟨hHp2, hget2, f2⟩ => ?_
  have htk : pairs.take pairs.length = pairs := List.take_length
  rw [htk] at hHp2 hget2 f2
  have vp2 : w2 rPtr = hp :=
    (f2 rPtr hrP.1 (fun hm => hrP_nm (by
      simp only [clL, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      (Or.inl (lt_of_lt_of_le hrP.2 hhp))).trans vp1
  refine packPlan_mono le_rfl
    (packPlan_aSubV hw hw2 rLen dvHeap rPtr (by decide) hrP hHp2 vp2 (Nat.le_add_right _ _))
    fun w3 _ ⟨vl3, f3⟩ => ?_
  rw [Nat.add_sub_cancel_left] at vl3
  refine ⟨packPlan_keep f3 hrP.1 hrPL vp2, vl3,
    packPlan_keep f3 (by decide) hrLH hHp2, hout_le,
    fun j hj => packPlan_keepH f3 hrL300 (le_trans hhp (Nat.le_add_right _ _)) (hget2 j hj),
    fun x hx hnot hrg => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
  rcases hnot with ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8⟩
  exact (f3 x hx n8).trans
    ((f2 x hx (by simp [clL, n0, n1, n2, n3, n4, n5, n6]) hrg).trans (f1 x hx n7))

private lemma ppl_map_filter_eq_filterMap {α β : Type*} (p : α → Bool) (g : α → β) :
    ∀ l : List α, (l.filter p).map g = l.filterMap (fun a => if p a then some (g a) else none)
  | [] => rfl
  | a :: xs => by cases h : p a <;> simp [h, ppl_map_filter_eq_filterMap p g xs]

private lemma ppl_mul2_add1_lt {k n : ℕ} (h : k < n) : 2 * k + 1 < 2 * n := by omega

/-- Pure equality relating `canonPackSupOut`/`canonPackSupIn` to `packPlanSup{Out,In}EIdxs`. -/
private lemma ppl_supInc_map_eq {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) {S : LaneState G} {p : P.Phase1Pos}
    (sites : List {v : Σ _ : P.Piece, Fin 6 // canonPackSite P S v.1 v.2 = p})
    (f : Fin 8 → Fin 6) :
    (sites.flatMap fun v =>
      (List.finRange 8).filterMap
        (β := {e : Σ _ : P.Piece, Fin 8 // canonPackSite P S e.1 (f e.2) = p}) fun e =>
        if h : f e = v.1.2 then
          some ⟨⟨v.1.1, e⟩, (congrArg (canonPackSite P S v.1.1) h).trans v.2⟩
        else none).map (fun e => ((packPieceEquiv P eX).symm e.1.1).val * 8 +
          packPlanSixEIdx e.1.2) =
    (sites.map fun v => (((packPieceEquiv P eX).symm v.1.1).val, v.1.2)).flatMap fun pr =>
      (((List.finRange 8).filter fun e : Fin 8 => decide (f e = pr.2)).map
        packPlanSixEIdx).map (fun x => pr.1 * 8 + x) := by
  rw [List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun v _ => ?_
  dsimp only [Function.comp_apply]
  rw [List.map_filterMap, List.map_map, ppl_map_filter_eq_filterMap]
  refine List.filterMap_congr fun e _ => ?_
  by_cases h : f e = v.1.2 <;> simp [h]

private lemma ppl_scanDemStep {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (rRel : ℕ)
    {relP aTblP a3 acc wd : ℕ}
    (hr : 32 ≤ rRel ∧ rRel < 300)
    (hrel300 : 300 ≤ relP) (hrelw : relP + a3 < 2 ^ w)
    (ha300 : 300 ≤ aTblP) (ha_lt : aTblP + 3 * a3 + 2 < relP)
    (haccw : acc + wd < 2 ^ w)
    (hR : wm rRel = relP) (hAT : wm packPlanRATbl = aTblP)
    (hA : wm 90 = a3) (hAcc : wm 249 = acc)
    (hmW : wm (aTblP + 3 * a3 + 2) = wd) :
    packPlanRuns w R A u Dc (packPlanHScanDemStep rRel) wm om (66 * w + 620)
      (fun w' => w' (relP + a3) = acc ∧ w' 249 = acc + wd ∧
        (∀ x, 300 ≤ x → x ≠ relP + a3 → w' x = wm x) ∧
        packPlanFr [91, 249] (relP + a3) (relP + a3 + 1) wm w') := by
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have hra300 : 300 ≤ relP + a3 := le_trans hrel300 (Nat.le_add_right _ _)
  have haw : aTblP + 3 * a3 + 2 < 2 ^ w :=
    lt_trans ha_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hrelw)
  dsimp only [packPlanHScanDemStep, mSeqList]
  refine packPlan_cost (c1 := 150 + ((66 * w + 210) + (140 + 120))) (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_sAddVV hw hwm rRel 90 249 hr (by decide) (by decide) hR hA hrelw hAcc)
    fun w1 hw1 ⟨s1, f1⟩ => ?_
  refine packPlan_seq hw1_le hw1
    (packPlan_aAddMulC hw hw1 91 packPlanRATbl 90 3 (by decide) (by decide)
      (ppl_keep_addr f1 hra300 (by decide) hAT) (ppl_keep_addr f1 hra300 (by decide) hA)
      (by decide) (lt_of_le_of_lt (Nat.le_add_right _ 2) haw)) fun w2 hw2 ⟨v2, f2⟩ => ?_
  have ha2_300 : 300 ≤ aTblP + 3 * a3 + 2 :=
    le_trans ha300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hmW2 : w2 (aTblP + 3 * a3 + 2) = wd :=
    packPlan_keepH f2 (by decide) ha2_300
      ((f1 _ (le_trans (by decide) ha2_300)
        (Nat.ne_of_lt (lt_of_lt_of_le ha_lt (Nat.le_add_right _ _)))).trans hmW)
  refine packPlan_seq hw1_le hw2
    (packPlan_aLoadAddC hw hw2 91 91 2 (by decide) v2 (le_trans (by decide) ha2_300) haw hmW2)
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have hAcc3 := packPlan_keep f3 (by decide) (by decide)
    (packPlan_keep f2 (by decide) (by decide) (ppl_keep_addr f1 hra300 (by decide) hAcc))
  refine packPlan_mono le_rfl
    (packPlan_aAddV hw hw3 249 249 91 (by decide) (by decide) hAcc3 v3 haccw)
    fun w4 _ ⟨v4, f4⟩ => ?_
  exact ⟨packPlan_keepH f4 (by decide) hra300 (packPlan_keepH f3 (by decide) hra300
      (packPlan_keepH f2 (by decide) hra300 s1)),
    v4,
    fun x hx hne => packPlan_keepH f4 (by decide) hx (packPlan_keepH f3 (by decide) hx
      (packPlan_keepH f2 (by decide) hx (f1 x (le_trans (by decide) hx) hne))),
    packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlan_fr_cons_reg
      (packPlanFr_of_addr le_rfl (Nat.lt_succ_self _) f1) rfl f2) rfl f3) rfl f4⟩

/-- Demand-incidence list for `f : Fin 2 → Fin 6` over a list of sites at `p`. -/
private noncomputable def ppl_demInc {G : LaneBaseGraph} (P : LanePackSetup G)
    (S : LaneState G) (p : P.Phase1Pos) (f : Fin 2 → Fin 6)
    (ls : List {v : Σ _ : P.Piece, Fin 6 // canonPackSite P S v.1 v.2 = p}) :
    List {i : Σ _ : P.Piece, Fin 2 // canonPackSite P S i.1 (f i.2) = p} :=
  ls.flatMap fun v =>
    (List.finRange 2).filterMap fun i =>
      if h : f i = v.1.2 then
        some ⟨⟨v.1.1, i⟩, (congrArg (canonPackSite P S v.1.1) h).trans v.2⟩
      else none

private lemma ppl_demInc_one {G : LaneBaseGraph} (P : LanePackSetup G)
    (S : LaneState G) (p : P.Phase1Pos) (f : Fin 2 → Fin 6) (hne : f 0 ≠ f 1)
    (v : {v : Σ _ : P.Piece, Fin 6 // canonPackSite P S v.1 v.2 = p}) :
    (∀ h : f 0 = v.1.2, ppl_demInc P S p f [v] =
      [⟨⟨v.1.1, 0⟩, (congrArg (canonPackSite P S v.1.1) h).trans v.2⟩]) ∧
    (∀ h : f 1 = v.1.2, ppl_demInc P S p f [v] =
      [⟨⟨v.1.1, 1⟩, (congrArg (canonPackSite P S v.1.1) h).trans v.2⟩]) ∧
    (f 0 ≠ v.1.2 → f 1 ≠ v.1.2 → ppl_demInc P S p f [v] = []) := by
  have hfr : List.finRange 2 = [(0 : Fin 2), 1] := by decide
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun n0 n1 => ?_⟩
  · have n1 : f 1 ≠ v.1.2 := fun h1 => hne (h0.trans h1.symm)
    simp [ppl_demInc, hfr, h0, n1]
  · have n0 : f 0 ≠ v.1.2 := fun h0 => hne (h0.trans h1.symm)
    simp [ppl_demInc, hfr, n0, h1]
  · simp [ppl_demInc, hfr, n0, n1]

private lemma ppl_scanDem {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {m Lp : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + Lp} {hd_pos : 0 < cf.G.d}
    {hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP : ℕ}
    (C : PackPlanP4Ctx w wm cf b hd hL hd_pos hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP)
    (p : (canonPackSetup cf.G hd hL cf.eX).Phase1Pos)
    (f : Fin 2 → Fin 6) (hfne : f 0 ≠ f 1) (rRel : ℕ) {relP pairsP acc0 : ℕ}
    (hr : 32 ≤ rRel ∧ rRel < 300)
    (hr_not : packPlanNotInB rRel [80, 81, 88, 89, 90, 91, 95, 249] = true)
    (hrel_lo : PackPlanPtrs.vertHdr ⟨hp0, cf.nX, Lp, m⟩ ≤ relP)
    (hrel_hi : relP + 2 * packPlanNumG cf.nX Lp m ≤ pairsP)
    (hpP_w : pairsP + 2 * (canonPackSites (canonPackSetup cf.G hd hL cf.eX) (packDummy b)
      (canonPackS4 (canonPackSetup cf.G hd hL cf.eX) (packDummy b)) p).length < 2 ^ w)
    (hacc_w :
      let P := canonPackSetup cf.G hd hL cf.eX
      let S := packDummy b
      let d := ppl_demInc P S p f (canonPackSites P S (canonPackS4 P S) p)
      acc0 + (d.map fun i => canonPieceDem P S i.1.1 i.1.2).sum < 2 ^ w)
    (hR : wm rRel = relP) (hR0 : wm 243 = pairsP)
    (hR1 : wm 244 = (canonPackSites (canonPackSetup cf.G hd hL cf.eX) (packDummy b)
      (canonPackS4 (canonPackSetup cf.G hd hL cf.eX) (packDummy b)) p).length)
    (hAcc : wm 249 = acc0)
    (hPairs :
      let P := canonPackSetup cf.G hd hL cf.eX
      let S := packDummy b
      PackPlanPairsMem wm pairsP
        (packPlanSitePairList P cf.eX (canonPackSites P S (canonPackS4 P S) p))) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let S4 := canonPackS4 P S
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos)
      (packPhase1PosEquiv P cf.eX) P.phase1Map
    let cA3 := packPhase3ArcEquiv P S cf.eX cA1
    let d := ppl_demInc P S p f (canonPackSites P S S4 p)
    let wdFn := fun i : {i : Σ _ : P.Piece, Fin 2 // canonPackSite P S i.1 (f i.2) = p} =>
      canonPieceDem P S i.1.1 i.1.2
    packPlanRuns w R A u Dc (packPlanHScanDem (f 0).val (f 1).val rRel) wm om
      (packPlanScanDemCost m w)
      (fun w' => w' 249 = acc0 + (d.map wdFn).sum ∧
        (∀ (t : ℕ) (ht : t < d.length),
          w' (relP + (cA3.symm (canonPackArcOf P S (d[t]'ht).1.1 (d[t]'ht).1.2)).val) =
            acc0 + ((d.take t).map wdFn).sum) ∧
        packPlanFr [80, 81, 88, 89, 90, 91, 95, 249] relP
          (relP + 2 * packPlanNumG cf.nX Lp m) wm w') := by
  intro P S S4 cA1 cA3 d wdFn
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPlan_512 hw
  let pt : PackPlanPtrs := ⟨hp0, cf.nX, Lp, m⟩
  let sites := canonPackSites P S S4 p
  let cΓ := packPieceEquiv P cf.eX
  let cNTT := packNonTTEquiv P S cA1
  let aIdx : (Σ _ : P.Piece, Fin 2) → ℕ := fun i => (cA3.symm (canonPackArcOf P S i.1 i.2)).val
  have hGEq := (packPlan_num_eqs cf hd hL).2.2.2.2.1
  have hnttLen := packPlan_nonTTList_length cf b hd_pos P
  have ho := packPlan_pt_p4_ord pt (le_trans C.h300 C.hlo) C.hEnd
  have hv300 : 300 ≤ pt.vertHdr := ho.2.2.2.2.2.2.2.2.2.1
  have hrel300 : 300 ≤ relP := le_trans hv300 hrel_lo
  have hpP300 : 300 ≤ pairsP := le_trans hrel300 (le_trans (Nat.le_add_right _ _) hrel_hi)
  have hrel_w : relP + 2 * packPlanNumG cf.nX Lp m < 2 ^ w :=
    lt_of_le_of_lt (le_trans hrel_hi (Nat.le_add_right _ _)) hpP_w
  have hgc300 : 300 ≤ pt.gamToCd := by
    dsimp only [pt] at ho ⊢; have := C.h300; have := C.hlo; omega
  have hgc_v : pt.gamToCd + packPlanNumG cf.nX Lp m = pt.vertHdr := ho.2.2.2.2.2.1
  have hhp_v : hp0 ≤ pt.vertHdr := by dsimp only [pt] at ho ⊢; omega
  have ⟨_, _, hfgLo, hfg4, hvEnd, haEnd, _, hfA⟩ := C.fg
  rw [C.haEq] at hvEnd haEnd hfA
  have ha300 : 300 ≤ aTblP :=
    le_trans C.h300 (le_trans hfgLo (le_trans (Nat.le_add_right _ _)
      (le_trans hfg4 (le_trans (Nat.le_add_right _ _) hvEnd))))
  have hd_nd : d.Nodup := canonPackInc_nodup P S S4 p f
  have hlen_bd : sites.length ≤ canonPackSitesBound m := (packPlan_s4_deg_bounds P b).2.2 p
  have hcost : sites.length * ((132 * w + 1440) + 174) + 126 ≤ packPlanScanDemCost m w := by
    dsimp only [packPlanScanDemCost]
    have hm := Nat.mul_le_mul_right (132 * w + 1614) hlen_bd
    have he : sites.length * (132 * w + 1440 + 174) + 126 =
        126 + sites.length * (132 * w + 1614) := by ring
    rw [he]; exact Nat.add_le_add_left hm 126
  have hns := (ppl_scanDemBody_wf (K := 6) (vA := (f 0).val) (vB := (f 1).val) (rRel := rRel)
    (by decide) (Nat.le_of_lt (f 0).isLt) (Nat.le_of_lt (f 1).isLt) hr).2.2
  have haIdx_lt : ∀ i : Σ _ : P.Piece, Fin 2, aIdx i < 2 * packPlanNumG cf.nX Lp m := fun i => by
    have h := (cA3.symm (canonPackArcOf P S i.1 i.2)).isLt
    have he : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) +
        (packNonTTList P S cA1).length = 2 * packPlanNumG cf.nX Lp m := by
      rw [hnttLen, hGEq, two_mul]
    exact h.trans_eq he
  have haIdx_inj : ∀ i1 i2, aIdx i1 = aIdx i2 → i1 = i2 := fun i1 i2 h => by
    obtain ⟨h1, h2⟩ := canonPackArcOf_inj P S i1.1 i2.1 i1.2 i2.2 (cA3.symm.injective (Fin.ext h))
    cases i1; cases i2; dsimp only at h1 h2; subst h1; subst h2; rfl
  let cl : List ℕ := [80, 81, 88, 89, 90, 91, 95, 249]
  refine packPlan_mono hcost
    (packPlan_for0V hw dvJ dvJBnd 244 (by decide) (by decide) (by decide) (by decide) (by decide)
      sites.length (packPlanHScanDemBody (f 0).val (f 1).val rRel) (132 * w + 1440) hns hwm hR1
      (fun k w' =>
        let dk := ppl_demInc P S p f (sites.take k)
        w' 249 = acc0 + (dk.map wdFn).sum ∧
        (∀ (t : ℕ) (ht : t < dk.length),
          w' (relP + aIdx (dk[t]'ht).1) = acc0 + ((dk.take t).map wdFn).sum) ∧
        packPlanFr cl relP (relP + 2 * packPlanNumG cf.nX Lp m) wm w')
      (fun k wa wb heq ⟨h1, h2, h3⟩ =>
        ⟨(heq 249 (by decide) (by decide) (by decide)).symm.trans h1,
         fun t ht => (heq _ (le_trans (by decide) (le_trans hrel300 (Nat.le_add_right _ _)))
           (packPlan_ne_reg (le_trans hrel300 (Nat.le_add_right _ _)) (by decide))
           (packPlan_ne_reg (le_trans hrel300 (Nat.le_add_right _ _)) (by decide))).symm.trans
           (h2 t ht),
         packPlan_fr_idx_bnd rfl rfl heq h3⟩)
      ⟨by simpa [ppl_demInc] using hAcc, fun _ h => absurd h (Nat.not_lt_zero _),
       packPlanFr_refl _ _ _ _⟩
      (fun k wa oma hk hwa hj hjb ⟨hAcca, hprev, hfr⟩ => ?_))
    (fun _ _ h => by
      have htk : sites.take sites.length = sites := List.take_length
      dsimp only at h
      rw [htk] at h
      exact h)
  let v := sites[k]'hk
  set dk := ppl_demInc P S p f (sites.take k)
  have hsucc : ppl_demInc P S p f (sites.take (k + 1)) = dk ++ ppl_demInc P S p f [v] := by
    dsimp only [ppl_demInc, dk]
    rw [ppl_list_take_succ_flatMap sites _ hk, List.flatMap_singleton]
  have hpref_d : d = ppl_demInc P S p f (sites.take (k + 1)) ++
      ppl_demInc P S p f (sites.drop (k + 1)) := by
    change ppl_demInc P S p f sites = _
    dsimp only [ppl_demInc]
    conv_lhs => rw [← List.take_append_drop (k + 1) sites, List.flatMap_append]
  have hdo_hit : ∀ (x : {i : Σ _ : P.Piece, Fin 2 // canonPackSite P S i.1 (f i.2) = p}),
      ppl_demInc P S p f [v] = [x] →
      ∀ (u0 : ℕ → ℕ), (∀ a, u0 a < 2 ^ w) →
      packPlanFr [88, 89, 90, 95] 0 0 wa u0 → u0 90 = aIdx x.1 →
      packPlanRuns w R A u Dc (packPlanHScanDemStep rRel) u0 oma (66 * w + 620)
        (fun u' => u' dvJ = k ∧ u' dvJBnd = sites.length ∧
          u' 249 = acc0 + ((ppl_demInc P S p f (sites.take (k + 1))).map wdFn).sum ∧
          (∀ (t : ℕ) (ht : t < (ppl_demInc P S p f (sites.take (k + 1))).length),
            u' (relP + aIdx ((ppl_demInc P S p f (sites.take (k + 1)))[t]'ht).1) =
              acc0 + (((ppl_demInc P S p f (sites.take (k + 1))).take t).map wdFn).sum) ∧
          packPlanFr cl relP (relP + 2 * packPlanNumG cf.nX Lp m) wm u') := by
    intro x hx u0 hu0 fu0 h90
    have hsk : ppl_demInc P S p f (sites.take (k + 1)) = dk ++ [x] := by rw [hsucc, hx]
    have hsum_le : (dk.map wdFn).sum + wdFn x ≤ (d.map wdFn).sum := by
      rw [hpref_d, hsk, List.map_append, List.map_append, List.sum_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]; exact Nat.le_add_right _ _
    have hacc_lt : acc0 + (dk.map wdFn).sum + wdFn x < 2 ^ w := by
      rw [Nat.add_assoc]; exact lt_of_le_of_lt (Nat.add_le_add_left hsum_le acc0) hacc_w
    have ha_lt_2G : aIdx x.1 < 2 * packPlanNumG cf.nX Lp m := haIdx_lt x.1
    let ax := cA3.symm (canonPackArcOf P S x.1.1 x.1.2)
    have har' : wm (aTblP + 3 * aIdx x.1 + 2) = wdFn x :=
      (hfA ax).2.2.trans (congrArg (P.phase3b S).b (cA3.apply_symm_apply _))
    have hax_hp0 : aTblP + 3 * aIdx x.1 + 2 < hp0 :=
      lt_of_lt_of_le (by
        rw [Nat.add_assoc]
        exact Nat.add_lt_add_left (packPlan_mul3_add2_lt ax.isLt) aTblP) haEnd
    have hax_rel : aTblP + 3 * aIdx x.1 + 2 < relP :=
      lt_of_lt_of_le hax_hp0 (le_trans hhp_v hrel_lo)
    have hax300 : 300 ≤ aTblP + 3 * aIdx x.1 + 2 :=
      le_trans ha300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hmW0 : u0 (aTblP + 3 * aIdx x.1 + 2) = wdFn x :=
      ppl_keepH_empty fu0 rfl hax300
        ((packPlanFr_heap hfr rfl hax300 (Or.inl hax_rel)).trans har')
    have hR_0 : u0 rRel = relP :=
      (fu0 rRel hr.1 (packPlan_notMem_sub (l2 := cl) rfl (packPlan_notMem_of_B hr_not))
        (Or.inr (Nat.zero_le _))).trans (ppl_keep_ge hfr hrel300 hr hr_not hR)
    have hAT_0 := ppl_keep_empty fu0 (by decide) rfl
      (ppl_keep_ge hfr hrel300 (by decide) rfl C.env.rATbl)
    refine packPlan_mono le_rfl
      (ppl_scanDemStep hw hu0 rRel hr hrel300 (lt_trans (Nat.add_lt_add_left ha_lt_2G _) hrel_w)
        ha300 hax_rel hacc_lt hR_0 hAT_0 h90
        (ppl_keep_empty fu0 (by decide) rfl hAcca) hmW0)
      fun u' _ ⟨hs, hacc', hfx, f'⟩ => ?_
    have hra300 : 300 ≤ relP + aIdx x.1 := le_trans hrel300 (Nat.le_add_right _ _)
    have hnd_k : (dk ++ [x]).Nodup := by
      rw [← hsk]; exact (List.nodup_append.mp (hpref_d ▸ hd_nd)).1
    refine ⟨ppl_keep_ge f' hra300 (by decide) rfl (ppl_keep_empty fu0 (by decide) rfl hj),
      ppl_keep_ge f' hra300 (by decide) rfl (ppl_keep_empty fu0 (by decide) rfl hjb),
      by rw [hsk, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
           ← Nat.add_assoc]; exact hacc',
      fun t ht => ?_,
      packPlanFr_trans hfr (packPlanFr_trans (packPlanFr_widen_empty rfl fu0)
        (packPlanFr_widen rfl (Nat.le_add_right _ _) (Nat.add_le_add_left ha_lt_2G _) f'))⟩
    have ht' : t < dk.length + 1 := by
      simpa only [hsk, List.length_append, List.length_singleton] using ht
    by_cases hlt : t < dk.length
    · simp only [hsk, List.getElem_append_left hlt, List.take_append_of_le_length
        (Nat.le_of_lt hlt)]
      have hne_x : dk[t]'hlt ≠ x :=
        (List.nodup_append.mp hnd_k).2.2 _ (List.getElem_mem hlt) x (List.mem_singleton_self x)
      have hne_a : relP + aIdx (dk[t]'hlt).1 ≠ relP + aIdx x.1 := fun he =>
        hne_x (Subtype.ext (haIdx_inj _ _ (Nat.add_left_cancel he)))
      have ht300 : 300 ≤ relP + aIdx (dk[t]'hlt).1 := le_trans hrel300 (Nat.le_add_right _ _)
      exact (hfx _ ht300 hne_a).trans (ppl_keepH_empty fu0 rfl ht300 (hprev t hlt))
    · have heq : t = dk.length := Nat.le_antisymm (Nat.lt_succ_iff.mp ht') (Nat.le_of_not_lt hlt)
      subst heq
      simp only [hsk, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        List.take_append_of_le_length le_rfl, List.take_length]
      exact hs
  have hpk := hPairs k (by simp only [packPlanSitePairList, List.length_map]; exact hk)
  simp only [packPlanSitePairList, List.getElem_map] at hpk
  have hpk_w : pairsP + 2 * k + 1 < 2 ^ w :=
    lt_trans (by
      rw [Nat.add_assoc]; exact Nat.add_lt_add_left (ppl_mul2_add1_lt hk) pairsP) hpP_w
  have hm0 : wa (pairsP + 2 * k) = (cΓ.symm v.1.1).val :=
    (packPlanFr_heap hfr rfl (le_trans hpP300 (Nat.le_add_right _ _))
      (Or.inr (le_trans hrel_hi (Nat.le_add_right _ _)))).trans hpk.1
  have hm1 : wa (pairsP + 2 * k + 1) = v.1.2.val :=
    (packPlanFr_heap hfr rfl (le_trans hpP300 (le_trans (Nat.le_add_right _ _)
      (Nat.le_add_right _ _)))
      (Or.inr (le_trans hrel_hi (le_trans (Nat.le_add_right _ _)
        (Nat.le_add_right _ _))))).trans hpk.2
  obtain ⟨hone0, hone1, honeN⟩ := ppl_demInc_one P S p f hfne v
  dsimp only [packPlanHScanDemBody]
  refine packPlan_cost (c1 := (66 * w + 430) + (120 + (120 + (150 + (66 * w + 620)))))
    (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwa
    (packPlan_load2 hw hwa 95 243 dvJ 88 89 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hpP300 hpk_w
      (ppl_keep_ge hfr hrel300 (by decide) rfl hR0) hj hm0 hm1)
    fun u1 hu1 ⟨ug, uv, q1⟩ => ?_
  have hf0w : (f 0).val < 2 ^ w := lt_of_lt_of_le (lt_trans (f 0).isLt (by decide)) h512
  have hf1w : (f 1).val < 2 ^ w := lt_of_lt_of_le (lt_trans (f 1).isLt (by decide)) h512
  refine packPlan_ifEqC hw hu1 (by decide) uv hf0w
    (fun he0 u2 hu2 q2 => by
      have h0 : f 0 = v.1.2 := Fin.ext he0.symm
      refine packPlan_cost (c1 := 50 + (66 * w + 620))
        (le_trans (Nat.add_le_add_right (by decide : 50 ≤ 150) _) (Nat.le_add_left _ 120)) ?_
      refine packPlan_seq hw1_le hu2
        (packPlan_aV hw hu2 90 88 (by decide) ((q2 88 (by decide)).trans ug))
        fun u3 hu3 ⟨v90, q3⟩ => ?_
      have ha0 : aIdx ⟨v.1.1, 0⟩ = (cΓ.symm v.1.1).val :=
        padZeroArcEquiv_symm_inl cΓ cNTT v.1.1
      have t3 : packPlanFr [88, 89, 90, 95] 0 0 wa u3 :=
        packPlan_fr_cons_reg (packPlanFr_trans (packPlanFr_widen_empty rfl q1)
          (packPlanFr_of_ge32 q2)) rfl q3
      exact hdo_hit ⟨⟨v.1.1, 0⟩, (congrArg (canonPackSite P S v.1.1) h0).trans v.2⟩
        (hone0 h0) u3 hu3 t3 (v90.trans ha0.symm))
    (fun hn0 u2 hu2 q2 => by
      refine packPlan_ifEqC hw hu2 (by decide) ((q2 89 (by decide)).trans uv) hf1w
        (fun he1 u3 hu3 q3 => by
          have h1 : f 1 = v.1.2 := Fin.ext he1.symm
          have t3 : packPlanFr [88, 89, 90, 95] 0 0 wa u3 :=
            packPlanFr_trans (packPlanFr_widen_empty rfl q1)
              (packPlanFr_of_ge32 fun a ha => (q3 a ha).trans (q2 a ha))
          have hγ_lt : (cΓ.symm v.1.1).val < packPlanNumG cf.nX Lp m :=
            (Fin.isLt _).trans_eq hGEq
          have hgc_eq := (C.pm (cΓ.symm v.1.1) hγ_lt).2.2.1.trans
            (congrArg (fun z =>
              cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) +
                (cNTT.symm (canonCdSub P S z)).val) (cΓ.apply_symm_apply v.1.1))
          have ha1 : aIdx ⟨v.1.1, 1⟩ =
              cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) +
                (cNTT.symm (canonCdSub P S v.1.1)).val :=
            padZeroArcEquiv_symm_inr cΓ cNTT (canonCdSub P S v.1.1)
          have hgc_lt : pt.gamToCd + (cΓ.symm v.1.1).val < relP :=
            lt_of_lt_of_le ((Nat.add_lt_add_left hγ_lt _).trans_eq hgc_v) hrel_lo
          have hgc_a300 : 300 ≤ pt.gamToCd + (cΓ.symm v.1.1).val :=
            le_trans hgc300 (Nat.le_add_right _ _)
          have hm_gc : u3 (pt.gamToCd + (cΓ.symm v.1.1).val) = aIdx ⟨v.1.1, 1⟩ :=
            ppl_keepH_empty t3 rfl hgc_a300
              ((packPlanFr_heap hfr rfl hgc_a300 (Or.inl hgc_lt)).trans (hgc_eq.trans ha1.symm))
          refine packPlan_seq hw1_le hu3
            (packPlan_aLoadAddV hw hu3 90 packPlanRGamToCd 88 (by decide) (by decide)
              (ppl_keep_empty t3 (by decide) rfl
                (ppl_keep_ge hfr hrel300 (by decide) rfl C.env.rGamToCd))
              ((q3 88 (by decide)).trans ((q2 88 (by decide)).trans ug))
              (le_trans (by decide) hgc_a300)
              (lt_trans hgc_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hrel_w)) hm_gc)
            fun u4 hu4 ⟨v90, q4⟩ => ?_
          exact hdo_hit ⟨⟨v.1.1, 1⟩, (congrArg (canonPackSite P S v.1.1) h1).trans v.2⟩
            (hone1 h1) u4 hu4 (packPlan_fr_cons_reg t3 rfl q4) v90)
        (fun hn1 u3 hu3 q3 => by
          have hnil : ppl_demInc P S p f (sites.take (k + 1)) = dk := by
            rw [hsucc, honeN (fun h => hn0 (congrArg Fin.val h).symm)
              (fun h => hn1 (congrArg Fin.val h).symm), List.append_nil]
          have t3 : packPlanFr [88, 89, 90, 95] 0 0 wa u3 :=
            packPlanFr_trans (packPlanFr_widen_empty rfl q1)
              (packPlanFr_of_ge32 fun a ha => (q3 a ha).trans (q2 a ha))
          refine packPlan_cost (Nat.zero_le _) (packPlan_nop hu3 ?_)
          refine ⟨ppl_keep_empty t3 (by decide) rfl hj,
            ppl_keep_empty t3 (by decide) rfl hjb,
            by rw [hnil]; exact ppl_keep_empty t3 (by decide) rfl hAcca,
            fun t ht => by
              simp only [hnil] at ht ⊢
              exact ppl_keepH_empty t3 rfl (le_trans hrel300 (Nat.le_add_right _ _)) (hprev t ht),
            packPlanFr_trans hfr (packPlanFr_widen_empty rfl t3)⟩))

/-- Pure `ℕ`-level invariant for a single 7-word site row and its `demSlices`/`supSegList`. -/
private def PplSiteRowRaw (wm : ℕ → ℕ) (sRow subLo subHi gam : ℕ)
    (v0 : Fin 6) (demOpt : Option (ℕ × ℕ)) : Prop :=
  let ps := packPlanSupSegPairs v0
  wm sRow = gam ∧
  wm (sRow + 1) = (Fintype.equivFin six_site_net.V v0).val ∧
  (match demOpt with
   | none => wm (sRow + 2) = 0 ∧ subLo ≤ wm (sRow + 3) ∧ wm (sRow + 3) ≤ subHi ∧
       wm (sRow + 6) = 0
   | some (rel, len) => wm (sRow + 2) = 1 ∧ subLo ≤ wm (sRow + 3) ∧
       wm (sRow + 3) + 3 ≤ subHi ∧
       wm (wm (sRow + 3)) = 0 ∧ wm (wm (sRow + 3) + 1) = rel ∧
       wm (wm (sRow + 3) + 2) = len ∧ wm (sRow + 6) = len) ∧
  wm (sRow + 4) = ps.length ∧
  subLo ≤ wm (sRow + 5) ∧ wm (sRow + 5) + 3 * ps.length ≤ subHi ∧
  (∀ k : Fin ps.length,
    let t := ps[k.val]'k.isLt
    wm (wm (sRow + 5) + 3 * k.val) = t.1 ∧
    wm (wm (sRow + 5) + 3 * k.val + 1) = gam * 8 + t.1 ∧
    wm (wm (sRow + 5) + 3 * k.val + 2) = t.2)

private lemma ppl_siteRowRaw_frame {w1 w2 : ℕ → ℕ} {sRow lo1 hi1 lo2 hi2 gam : ℕ}
    {v0 : Fin 6} {demOpt : Option (ℕ × ℕ)}
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2)
    (h : PplSiteRowRaw w1 sRow lo1 hi1 gam v0 demOpt)
    (hR : ∀ x, sRow ≤ x → x < sRow + 7 → w2 x = w1 x)
    (hS : ∀ x, lo1 ≤ x → x < hi1 → w2 x = w1 x) :
    PplSiteRowRaw w2 sRow lo2 hi2 gam v0 demOpt := by
  rcases h with ⟨r0, r1, rd, r4, r5l, r5h, rs⟩
  have hr : ∀ d < 7, w2 (sRow + d) = w1 (sRow + d) := fun d hd => hR _ (by omega) (by omega)
  have h5 : w2 (sRow + 5) = w1 (sRow + 5) := hr 5 (by decide)
  refine ⟨(hr 0 (by decide)).trans r0, (hr 1 (by decide)).trans r1, ?_,
    (hr 4 (by decide)).trans r4, by rw [h5]; exact le_trans hlo r5l,
    by rw [h5]; exact le_trans r5h hhi, fun k => ?_⟩
  · have h3 : w2 (sRow + 3) = w1 (sRow + 3) := hr 3 (by decide)
    cases demOpt with
    | none =>
      rcases rd with ⟨d2, d3l, d3h, d6⟩
      exact ⟨(hr 2 (by decide)).trans d2, by rw [h3]; exact le_trans hlo d3l,
        by rw [h3]; exact le_trans d3h hhi, (hr 6 (by decide)).trans d6⟩
    | some pr =>
      rcases pr with ⟨rel, len⟩
      rcases rd with ⟨d2, d3l, d3h, m0, m1, m2, d6⟩
      refine ⟨(hr 2 (by decide)).trans d2, by rw [h3]; exact le_trans hlo d3l,
        by rw [h3]; exact le_trans d3h hhi, ?_, ?_, ?_, (hr 6 (by decide)).trans d6⟩
      · rw [h3]; exact (hS _ (by omega) (by omega)).trans m0
      · rw [h3]; exact (hS _ (by omega) (by omega)).trans m1
      · rw [h3]; exact (hS _ (by omega) (by omega)).trans m2
  · have hk := k.isLt; obtain ⟨s0, s1, s2⟩ := rs k
    rw [h5]
    exact ⟨(hS _ (by omega) (by omega)).trans s0,
      (hS _ (by omega) (by omega)).trans s1,
      (hS _ (by omega) (by omega)).trans s2⟩

private lemma ppl_emitSiteRowDem {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (v0 : Fin 6) (useCd : Bool) (rRel : ℕ)
    {gam a3 rel len gcP relP aTblP sRow hp : ℕ}
    (hr : 32 ≤ rRel ∧ rRel < 300) (hr91 : rRel ≠ 91)
    (hgc300 : 300 ≤ gcP) (hgcw : gcP + gam < 2 ^ w)
    (hrel300 : 300 ≤ relP) (hrelw : relP + a3 < 2 ^ w)
    (ha300 : 300 ≤ aTblP) (haw : aTblP + 3 * a3 + 2 < 2 ^ w)
    (hg8w : gam * 8 + 8 ≤ 2 ^ w)
    (hsr300 : 300 ≤ sRow) (hsr_hp : sRow + 7 ≤ hp) (hend : hp + 51 < 2 ^ w)
    (hG : wm 88 = gam) (hG8 : wm 90 = gam * 8) (hSR : wm 94 = sRow) (hHp : wm dvHeap = hp)
    (hGC : wm packPlanRGamToCd = gcP) (hR : wm rRel = relP) (hAT : wm packPlanRATbl = aTblP)
    (ha3 : if useCd then wm (gcP + gam) = a3 else gam = a3)
    (hmRel : wm (relP + a3) = rel) (hmLen : wm (aTblP + 3 * a3 + 2) = len) :
    let hp' := hp + 3 + 3 * (packPlanSupSegPairs v0).length
    packPlanRuns w R A u Dc (packPlanHEmitSiteRowDem v0 useCd rRel) wm om (66 * w + 11390)
      (fun w' => w' dvHeap = hp' ∧ hp ≤ hp' ∧ hp' ≤ hp + 51 ∧
        PplSiteRowRaw w' sRow hp hp' gam v0 (some (rel, len)) ∧
        (∀ x, 300 ≤ x → (x < sRow ∨ sRow + 7 ≤ x) → (x < hp ∨ hp' ≤ x) → w' x = wm x) ∧
        packPlanFr [49, 91, 92, 93, 94] sRow hp' wm w') := by
  intro hp'
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPlan_512 hw
  obtain ⟨hslen, hsok⟩ := packPlanSupSegPairs_props v0
  have hvlt : (Fintype.equivFin six_site_net.V v0).val < 6 :=
    (Fin.isLt _).trans_eq packPlan_six_cardV
  have hhp300 : 300 ≤ hp := by omega
  have hhp'_le : hp' ≤ hp + 51 := by dsimp only [hp']; omega
  have hhp'_w : hp' < 2 ^ w := lt_of_le_of_lt hhp'_le hend
  have hstep0 : packPlanRuns w R A u Dc
      (if useCd then hAssign 91 (eLoad (eAdd (eV packPlanRGamToCd) (eV 88)))
       else hAssign 91 (eV 88)) wm om 150
      (fun w1 => w1 91 = a3 ∧ ∀ x, 32 ≤ x → x ≠ 91 → w1 x = wm x) := by
    cases useCd
    · simp only [Bool.false_eq_true, ↓reduceIte] at ha3 ⊢
      exact packPlan_cost (by decide) (packPlan_aV hw hwm 91 88 (by decide) (hG.trans ha3))
    · simp only [↓reduceIte] at ha3 ⊢
      exact packPlan_aLoadAddV hw hwm 91 packPlanRGamToCd 88 (by decide) (by decide) hGC hG
        (le_trans (by decide) (le_trans hgc300 (Nat.le_add_right _ _))) hgcw ha3
  have hcost : 150 + (150 + ((66 * w + 210) + (140 + (50 + (200 * 3 + (50 +
      (540 * (packPlanSupSegPairs v0).length + 200 * 7))))))) ≤ 66 * w + 11390 := by
    have hm : 540 * (packPlanSupSegPairs v0).length ≤ 540 * 16 :=
      Nat.mul_le_mul_left 540 hslen
    have he : 150 + (150 + (66 * w + 210 + (140 + (50 + (200 * 3 + (50 +
        (540 * (packPlanSupSegPairs v0).length + 200 * 7))))))) =
        66 * w + 2750 + 540 * (packPlanSupSegPairs v0).length := by ring
    rw [he]; omega
  let clR : List ℕ := [91, 92, 93]
  dsimp only [packPlanHEmitSiteRowDem, mSeqList]
  refine packPlan_cost hcost ?_
  refine packPlan_seq hw1_le hwm hstep0 fun w1 hw1 ⟨v1, f1⟩ => ?_
  have s1 : packPlanFr clR 0 0 wm w1 := packPlanFr_of_reg rfl f1
  refine packPlan_seq hw1_le hw1
    (packPlan_aLoadAddV hw hw1 92 rRel 91 hr (by decide)
      (packPlan_keep f1 hr.1 hr91 hR) v1
      (le_trans (by decide) (le_trans hrel300 (Nat.le_add_right _ _))) hrelw
      (ppl_keepH_empty s1 rfl (le_trans hrel300 (Nat.le_add_right _ _)) hmRel))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have s2 := packPlan_fr_cons_reg s1 rfl f2
  refine packPlan_seq hw1_le hw2
    (packPlan_aAddMulC hw hw2 91 packPlanRATbl 91 3 (by decide) (by decide)
      (ppl_keep_empty s2 (by decide) rfl hAT) (packPlan_keep f2 (by decide) (by decide) v1)
      (by decide) (lt_of_le_of_lt (Nat.le_add_right _ 2) haw)) fun w3 hw3 ⟨v3, f3⟩ => ?_
  have s3 := packPlan_fr_cons_reg s2 rfl f3
  have ha2_300 : 300 ≤ aTblP + 3 * a3 + 2 :=
    le_trans ha300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  refine packPlan_seq hw1_le hw3
    (packPlan_aLoadAddC hw hw3 93 91 2 (by decide) v3 (le_trans (by decide) ha2_300) haw
      (ppl_keepH_empty s3 rfl ha2_300 hmLen)) fun w4 hw4 ⟨v4, f4⟩ => ?_
  have s4 := packPlan_fr_cons_reg s3 rfl f4
  refine packPlan_seq hw1_le hw4
    (packPlan_aV hw hw4 91 dvHeap (by decide) (ppl_keep_empty s4 (by decide) rfl hHp))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have s5 := packPlan_fr_cons_reg s4 rfl f5
  have v2_5 : w5 92 = rel := packPlan_keep f5 (by decide) (by decide)
    (packPlan_keep f4 (by decide) (by decide) (packPlan_keep f3 (by decide) (by decide) v2))
  have v4_5 : w5 93 = len := packPlan_keep f5 (by decide) (by decide) v4
  have hok3 : ∀ it ∈ ([.inl 0, .inr 92, .inr 93] : List (ℕ ⊕ ℕ)),
      Sum.elim (· < 2 ^ w) (fun r => 32 ≤ r ∧ r < 300 ∧ r ≠ dvHeap) it := by
    intro it hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact Nat.two_pow_pos w
    · exact (by decide : 32 ≤ 92 ∧ 92 < 300 ∧ 92 ≠ dvHeap)
    · exact (by decide : 32 ≤ 93 ∧ 93 < 300 ∧ 93 ≠ dvHeap)
  refine packPlan_seq hw1_le hw5
    (packPlan_writeItems hw dvHeap (by decide) _ hw5 hok3
      (ppl_keep_empty s5 (by decide) rfl hHp) hhp300
      (lt_of_le_of_lt (Nat.le_add_right _ _) hhp'_w)) fun w6 hw6 ⟨hHp6, hg3, f6⟩ => ?_
  refine packPlan_seq hw1_le hw6
    (packPlan_aV hw hw6 92 dvHeap (by decide) hHp6) fun w7 hw7 ⟨v7, f7⟩ => ?_
  have hhp3_300 : 300 ≤ hp + 3 := le_trans hhp300 (Nat.le_add_right _ _)
  have hG8_7 : w7 90 = gam * 8 := packPlan_keep f7 (by decide) (by decide)
    (ppl_keep_ge f6 hhp300 (by decide) rfl (ppl_keep_empty s5 (by decide) rfl hG8))
  refine packPlan_seq hw1_le hw7
    (packPlan_writeSupSegs hw dvHeap 90 (by decide) (by decide) (by decide)
      (packPlanSupSegPairs v0) hw7 (packPlan_keep f7 (by decide) (by decide) hHp6) hG8_7
      hhp3_300 hhp'_w (fun pr hpr =>
        ⟨lt_of_lt_of_le (Nat.add_lt_add_left (hsok pr hpr).1 _) hg8w,
         lt_of_le_of_lt (hsok pr hpr).2 (lt_of_lt_of_le (by decide) h512)⟩))
    fun w8 hw8 ⟨hHp8, hgS, f8⟩ => ?_
  let rowIts : List (ℕ ⊕ ℕ) :=
    [.inr 88, .inl (Fintype.equivFin six_site_net.V v0).val, .inl 1, .inr 91,
     .inl (packPlanSupSegPairs v0).length, .inr 92, .inr 93]
  have hok7 : ∀ it ∈ rowIts, Sum.elim (· < 2 ^ w) (fun r => 32 ≤ r ∧ r < 300 ∧ r ≠ 94) it := by
    intro it hit; simp only [rowIts, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : 32 ≤ 88 ∧ 88 < 300 ∧ 88 ≠ 94)
    · exact lt_of_lt_of_le (lt_trans hvlt (by decide)) h512
    · exact lt_of_lt_of_le (by decide) h512
    · exact (by decide : 32 ≤ 91 ∧ 91 < 300 ∧ 91 ≠ 94)
    · exact lt_of_le_of_lt hslen (lt_of_lt_of_le (by decide) h512)
    · exact (by decide : 32 ≤ 92 ∧ 92 < 300 ∧ 92 ≠ 94)
    · exact (by decide : 32 ≤ 93 ∧ 93 < 300 ∧ 93 ≠ 94)
  have hSR8 : w8 94 = sRow := ppl_keep_ge f8 hhp3_300 (by decide) rfl
    (packPlan_keep f7 (by decide) (by decide)
      (ppl_keep_ge f6 hhp300 (by decide) rfl (ppl_keep_empty s5 (by decide) rfl hSR)))
  refine packPlan_mono le_rfl
    (packPlan_writeItems hw 94 (by decide) rowIts hw8 hok7 hSR8 hsr300
      (lt_of_le_of_lt (le_trans hsr_hp (Nat.le_add_right _ _)) hend))
    fun w9 _ ⟨_, hg7, f9⟩ => ?_
  have hgi7 : ∀ k (hk : k < 7), w9 (sRow + k) = packPlanItemVal w8 (rowIts[k]'hk) :=
    fun k hk => hg7 ⟨k, hk⟩
  have hgi3 : ∀ k (hk : k < 3), w6 (hp + k) =
      packPlanItemVal w5 (([.inl 0, .inr 92, .inr 93] : List (ℕ ⊕ ℕ))[k]'hk) :=
    fun k hk => hg3 ⟨k, hk⟩
  have hG8' : w8 88 = gam := ppl_keep_ge f8 hhp3_300 (by decide) rfl
    (packPlan_keep f7 (by decide) (by decide)
      (ppl_keep_ge f6 hhp300 (by decide) rfl (ppl_keep_empty s5 (by decide) rfl hG)))
  have h91_8 : w8 91 = hp := ppl_keep_ge f8 hhp3_300 (by decide) rfl
    (packPlan_keep f7 (by decide) (by decide) (ppl_keep_ge f6 hhp300 (by decide) rfl v5))
  have h92_8 : w8 92 = hp + 3 := ppl_keep_ge f8 hhp3_300 (by decide) rfl v7
  have h93_8 : w8 93 = len := ppl_keep_ge f8 hhp3_300 (by decide) rfl
    (packPlan_keep f7 (by decide) (by decide) (ppl_keep_ge f6 hhp300 (by decide) rfl v4_5))
  have h98_ge : ∀ x, hp ≤ x → w9 x = w8 x := fun x hx =>
    packPlanFr_heap f9 rfl (le_trans hhp300 hx) (Or.inr (le_trans hsr_hp hx))
  have h96_d : ∀ d < 3, w9 (hp + d) = w6 (hp + d) := fun d hd =>
    (h98_ge _ (Nat.le_add_right _ _)).trans
      ((packPlanFr_heap f8 rfl (le_trans hhp300 (Nat.le_add_right _ _))
        (Or.inl (Nat.add_lt_add_left hd hp))).trans
        (packPlan_keepH f7 (by decide) (le_trans hhp300 (Nat.le_add_right _ _)) rfl))
  have hr3 : w9 (sRow + 3) = hp := (hgi7 3 (by decide)).trans h91_8
  have hr5 : w9 (sRow + 5) = hp + 3 := (hgi7 5 (by decide)).trans h92_8
  have hhp_le : hp ≤ hp' := le_trans (Nat.le_add_right hp 3) (Nat.le_add_right _ _)
  refine ⟨ppl_keep_ge f9 hsr300 (by decide) rfl hHp8, hhp_le, hhp'_le, ?_, ?_, ?_⟩
  · refine ⟨(hgi7 0 (by decide)).trans hG8', hgi7 1 (by decide), ?_,
      hgi7 4 (by decide), by rw [hr5]; exact Nat.le_add_right _ _,
      by rw [hr5], fun k => ?_⟩
    · refine ⟨hgi7 2 (by decide), by rw [hr3], by rw [hr3]; exact Nat.le_add_right _ _,
        by rw [hr3]; exact (h96_d 0 (by decide)).trans (hgi3 0 (by decide)),
        by rw [hr3]; exact (h96_d 1 (by decide)).trans ((hgi3 1 (by decide)).trans v2_5),
        by rw [hr3]; exact (h96_d 2 (by decide)).trans ((hgi3 2 (by decide)).trans v4_5),
        (hgi7 6 (by decide)).trans h93_8⟩
    · obtain ⟨a0, a1, a2⟩ := hgS k
      rw [hr5]
      have hge0 : hp ≤ hp + 3 + 3 * k.val :=
        le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      exact ⟨(h98_ge _ hge0).trans a0,
        (h98_ge _ (le_trans hge0 (Nat.le_add_right _ _))).trans a1,
        (h98_ge _ (le_trans hge0 (Nat.le_add_right _ _))).trans a2⟩
  · intro x hx h1 h2
    have h2a : x < hp ∨ hp + 3 ≤ x :=
      h2.imp_right (le_trans (Nat.le_add_right (hp + 3) _))
    have h2b : x < hp + 3 ∨ hp' ≤ x :=
      h2.imp_left (fun h => lt_of_lt_of_le h (Nat.le_add_right hp 3))
    exact (packPlanFr_heap f9 rfl hx h1).trans
      ((packPlanFr_heap f8 rfl hx h2b).trans
        (packPlan_keepH f7 (by decide) hx
          ((packPlanFr_heap f6 rfl hx h2a).trans (ppl_keepH_empty s5 rfl hx rfl))))
  · have hsr_le : sRow ≤ hp := le_trans (Nat.le_add_right sRow 7) hsr_hp
    exact packPlanFr_trans (packPlanFr_widen_empty rfl s5)
      (packPlanFr_trans (packPlanFr_widen rfl hsr_le (Nat.le_add_right _ _) f6)
        (packPlanFr_trans (packPlanFr_of_reg rfl f7)
          (packPlanFr_trans (packPlanFr_widen rfl (le_trans hsr_le (Nat.le_add_right _ _))
              le_rfl f8)
            (packPlanFr_widen rfl le_rfl (le_trans hsr_hp hhp_le) f9))))

private lemma ppl_emitSiteRowPlain {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (v0 : Fin 6) {gam sRow hp : ℕ}
    (hg8w : gam * 8 + 8 ≤ 2 ^ w)
    (hsr300 : 300 ≤ sRow) (hsr_hp : sRow + 7 ≤ hp) (hend : hp + 51 < 2 ^ w)
    (hG : wm 88 = gam) (hG8 : wm 90 = gam * 8) (hSR : wm 94 = sRow) (hHp : wm dvHeap = hp) :
    let hp' := hp + 3 * (packPlanSupSegPairs v0).length
    packPlanRuns w R A u Dc (packPlanHEmitSiteRowPlain v0) wm om (66 * w + 11390)
      (fun w' => w' dvHeap = hp' ∧ hp ≤ hp' ∧ hp' ≤ hp + 51 ∧
        PplSiteRowRaw w' sRow hp hp' gam v0 none ∧
        (∀ x, 300 ≤ x → (x < sRow ∨ sRow + 7 ≤ x) → (x < hp ∨ hp' ≤ x) → w' x = wm x) ∧
        packPlanFr [49, 91, 92, 93, 94] sRow hp' wm w') := by
  intro hp'
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPlan_512 hw
  obtain ⟨hslen, hsok⟩ := packPlanSupSegPairs_props v0
  have hvlt : (Fintype.equivFin six_site_net.V v0).val < 6 :=
    (Fin.isLt _).trans_eq packPlan_six_cardV
  have hhp300 : 300 ≤ hp := by omega
  have hhp'_le : hp' ≤ hp + 51 := by dsimp only [hp']; omega
  have hcost : 50 + (540 * (packPlanSupSegPairs v0).length + 200 * 7) ≤ 66 * w + 11390 := by
    have hm : 540 * (packPlanSupSegPairs v0).length ≤ 540 * 16 :=
      Nat.mul_le_mul_left 540 hslen
    exact le_trans (Nat.add_le_add_left (Nat.add_le_add_right hm _) 50)
      (le_trans (by decide : 50 + (540 * 16 + 200 * 7) ≤ 11390) (Nat.le_add_left _ _))
  dsimp only [packPlanHEmitSiteRowPlain, mSeqList]
  refine packPlan_cost hcost ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aV hw hwm 92 dvHeap (by decide) hHp) fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine packPlan_seq hw1_le hw1
    (packPlan_writeSupSegs hw dvHeap 90 (by decide) (by decide) (by decide)
      (packPlanSupSegPairs v0) hw1 (packPlan_keep f1 (by decide) (by decide) hHp)
      (packPlan_keep f1 (by decide) (by decide) hG8) hhp300 (lt_of_le_of_lt hhp'_le hend)
      (fun pr hpr => ⟨lt_of_lt_of_le (Nat.add_lt_add_left (hsok pr hpr).1 _) hg8w,
        lt_of_le_of_lt (hsok pr hpr).2 (lt_of_lt_of_le (by decide) h512)⟩))
    fun w2 hw2 ⟨hHp2, hgS, f2⟩ => ?_
  let rowIts : List (ℕ ⊕ ℕ) :=
    [.inr 88, .inl (Fintype.equivFin six_site_net.V v0).val, .inl 0, .inr 92,
     .inl (packPlanSupSegPairs v0).length, .inr 92, .inl 0]
  have hok7 : ∀ it ∈ rowIts, Sum.elim (· < 2 ^ w) (fun r => 32 ≤ r ∧ r < 300 ∧ r ≠ 94) it := by
    intro it hit; simp only [rowIts, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : 32 ≤ 88 ∧ 88 < 300 ∧ 88 ≠ 94)
    · exact lt_of_lt_of_le (lt_trans hvlt (by decide)) h512
    · exact Nat.two_pow_pos w
    · exact (by decide : 32 ≤ 92 ∧ 92 < 300 ∧ 92 ≠ 94)
    · exact lt_of_le_of_lt hslen (lt_of_lt_of_le (by decide) h512)
    · exact (by decide : 32 ≤ 92 ∧ 92 < 300 ∧ 92 ≠ 94)
    · exact Nat.two_pow_pos w
  have hSR2 := ppl_keep_ge f2 hhp300 (by decide) rfl (packPlan_keep f1 (by decide) (by decide) hSR)
  refine packPlan_mono le_rfl
    (packPlan_writeItems hw 94 (by decide) rowIts hw2 hok7 hSR2 hsr300
      (lt_of_le_of_lt (le_trans hsr_hp (Nat.le_add_right _ _)) hend))
    fun w3 _ ⟨_, hg7, f3⟩ => ?_
  have hgi7 : ∀ k (hk : k < 7), w3 (sRow + k) = packPlanItemVal w2 (rowIts[k]'hk) :=
    fun k hk => hg7 ⟨k, hk⟩
  have h92_2 := ppl_keep_ge f2 hhp300 (by decide) rfl v1
  have hG2 := ppl_keep_ge f2 hhp300 (by decide) rfl (packPlan_keep f1 (by decide) (by decide) hG)
  have hr3 : w3 (sRow + 3) = hp := (hgi7 3 (by decide)).trans h92_2
  have hr5 : w3 (sRow + 5) = hp := (hgi7 5 (by decide)).trans h92_2
  have h32_ge : ∀ x, hp ≤ x → w3 x = w2 x := fun x hx =>
    packPlanFr_heap f3 rfl (le_trans hhp300 hx) (Or.inr (le_trans hsr_hp hx))
  have hhp_le : hp ≤ hp' := Nat.le_add_right _ _
  refine ⟨ppl_keep_ge f3 hsr300 (by decide) rfl hHp2, hhp_le, hhp'_le, ?_, ?_, ?_⟩
  · refine ⟨(hgi7 0 (by decide)).trans hG2, hgi7 1 (by decide),
      ⟨hgi7 2 (by decide), by rw [hr3], by rw [hr3]; exact hhp_le, hgi7 6 (by decide)⟩,
      hgi7 4 (by decide), by rw [hr5], by rw [hr5], fun k => ?_⟩
    obtain ⟨a0, a1, a2⟩ := hgS k
    rw [hr5]
    exact ⟨(h32_ge _ (Nat.le_add_right _ _)).trans a0,
      (h32_ge _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))).trans a1,
      (h32_ge _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))).trans a2⟩
  · intro x hx h1 h2
    exact (packPlanFr_heap f3 rfl hx h1).trans
      ((packPlanFr_heap f2 rfl hx h2).trans (packPlan_keepH f1 (by decide) hx rfl))
  · exact packPlanFr_trans (packPlanFr_of_reg rfl f1)
      (packPlanFr_trans (packPlanFr_widen rfl (le_trans (Nat.le_add_right sRow 7) hsr_hp)
          le_rfl f2)
        (packPlanFr_widen rfl le_rfl (le_trans hsr_hp hhp_le) f3))

/-- Expected `demOpt` read from `(gcP, uRelP, wRelP, aTblP)` for a `(gam, v0)` pair. -/
private def ppl_demOptOf (wm : ℕ → ℕ) (gcP uRelP wRelP aTblP : ℕ) (pr : ℕ × Fin 6) :
    Option (ℕ × ℕ) :=
  match pr.2 with
  | 0 => some (wm (uRelP + pr.1), wm (aTblP + 3 * pr.1 + 2))
  | 1 => some (wm (wRelP + pr.1), wm (aTblP + 3 * pr.1 + 2))
  | 2 => let a3 := wm (gcP + pr.1); some (wm (uRelP + a3), wm (aTblP + 3 * a3 + 2))
  | 3 => let a3 := wm (gcP + pr.1); some (wm (wRelP + a3), wm (aTblP + 3 * a3 + 2))
  | 4 => none
  | 5 => none

private lemma ppl_emitSiteRows {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (pairs : List (ℕ × Fin 6)) {m numG pairsP gcP uRelP wRelP aTblP sitesP : ℕ}
    (hlen_bd : pairs.length ≤ canonPackSitesBound m)
    (hpairs_g : ∀ pr ∈ pairs, pr.1 < numG)
    (hcd_lt : ∀ g < numG, wm (gcP + g) < 2 * numG)
    (h8Gw : 8 * numG < 2 ^ w)
    (ha300 : 300 ≤ aTblP) (ha_le : aTblP + 3 * (2 * numG) ≤ sitesP)
    (hgc300 : 300 ≤ gcP) (hgc_le : gcP + numG ≤ sitesP)
    (hu300 : 300 ≤ uRelP) (hu_le : uRelP + 2 * numG ≤ sitesP)
    (hw300 : 300 ≤ wRelP) (hw_le : wRelP + 2 * numG ≤ sitesP)
    (hpP300 : 300 ≤ pairsP) (hpP_le : pairsP + 2 * pairs.length ≤ sitesP)
    (hend : sitesP + 58 * pairs.length < 2 ^ w)
    (hR0 : wm 243 = pairsP) (hR1 : wm 244 = pairs.length) (hHp : wm dvHeap = sitesP)
    (hGC : wm packPlanRGamToCd = gcP) (hUR : wm packPlanRURel = uRelP)
    (hWR : wm packPlanRWRel = wRelP) (hAT : wm packPlanRATbl = aTblP)
    (hPM : PackPlanPairsMem wm pairsP (pairs.map fun pr => (pr.1, pr.2.val))) :
    let clSR : List ℕ := [49, 80, 81, 88, 89, 90, 91, 92, 93, 94, 95, 250]
    packPlanRuns w R A u Dc packPlanHEmitSiteRows wm om (packPlanSiteRowsCost m w)
      (fun w' => ∃ hpEnd, w' 250 = sitesP ∧ w' dvHeap = hpEnd ∧
        sitesP + 7 * pairs.length ≤ hpEnd ∧ hpEnd ≤ sitesP + 58 * pairs.length ∧
        (∀ (k : ℕ) (hk : k < pairs.length),
          PplSiteRowRaw w' (sitesP + 7 * k) (sitesP + 7 * pairs.length) hpEnd
            (pairs[k]'hk).1 (pairs[k]'hk).2
            (ppl_demOptOf wm gcP uRelP wRelP aTblP (pairs[k]'hk))) ∧
        packPlanFr clSR sitesP hpEnd wm w') := by
  intro clSR
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have h3w : 3 < w := lt_of_lt_of_le (by decide) hw
  have hs300 : 300 ≤ sitesP := le_trans hpP300 (le_trans (Nat.le_add_right _ _) hpP_le)
  have hsw : sitesP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hend
  have hcost : 50 + ((66 * w + 210) + (pairs.length * ((198 * w + 12750) + 174) + 126)) ≤
      packPlanSiteRowsCost m w := by
    dsimp only [packPlanSiteRowsCost]
    have hm := Nat.mul_le_mul_right (198 * w + 12924) hlen_bd
    have he : 50 + (66 * w + 210 + (pairs.length * (198 * w + 12750 + 174) + 126)) =
        66 * w + 386 + pairs.length * (198 * w + 12924) := by ring
    rw [he]; exact Nat.add_le_add_left hm _
  have hns := (ppl_emitSiteRowsBody_wf (K := 16) le_rfl).2.2
  let sub0 := sitesP + 7 * pairs.length
  have hsub0_w : sub0 < 2 ^ w := lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 7 ≤ 58)) sitesP) hend
  dsimp only [packPlanHEmitSiteRows, mSeqList]
  refine packPlan_cost hcost ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aV hw hwm 250 dvHeap (by decide) hHp) fun w1 hw1 ⟨vp1, f1⟩ => ?_
  refine packPlan_seq hw1_le hw1
    (packPlan_aAddMulC hw hw1 dvHeap dvHeap 244 7 (by decide) (by decide)
      (packPlan_keep f1 (by decide) (by decide) hHp)
      (packPlan_keep f1 (by decide) (by decide) hR1) (by decide) hsub0_w)
    fun w2 hw2 ⟨hHp2, f2⟩ => ?_
  have s02 : packPlanFr [49, 250] 0 0 wm w2 :=
    packPlan_fr_cons_reg (packPlanFr_of_reg rfl f1) rfl f2
  have vp2 : w2 250 = sitesP := packPlan_keep f2 (by decide) (by decide) vp1
  let clL : List ℕ := [49, 80, 81, 88, 89, 90, 91, 92, 93, 94, 95]
  refine packPlan_mono le_rfl
    (packPlan_for0V hw dvJ dvJBnd 244 (by decide) (by decide) (by decide) (by decide) (by decide)
      pairs.length packPlanHEmitSiteRowsBody (198 * w + 12750) hns hw2
      (ppl_keep_empty s02 (by decide) rfl hR1)
      (fun k w' => ∃ hpCur, w' dvHeap = hpCur ∧ sub0 ≤ hpCur ∧ hpCur ≤ sub0 + 51 * k ∧
        (∀ (j : ℕ) (hj : j < k), ∃ hjl : j < pairs.length,
          PplSiteRowRaw w' (sitesP + 7 * j) sub0 hpCur (pairs[j]'hjl).1 (pairs[j]'hjl).2
            (ppl_demOptOf wm gcP uRelP wRelP aTblP (pairs[j]'hjl))) ∧
        packPlanFr clL sitesP hpCur w2 w')
      (fun k wa wb heq ⟨hpC, h1, h2, h3, h4, h5⟩ =>
        ⟨hpC, (heq dvHeap (by decide) (by decide) (by decide)).symm.trans h1, h2, h3,
         fun j hj => let ⟨hjl, hr⟩ := h4 j hj
           ⟨hjl, ppl_siteRowRaw_frame le_rfl le_rfl hr
             (fun x hx _ => (heq x (le_trans (by decide) (le_trans hs300
               (le_trans (Nat.le_add_right _ _) hx)))
               (packPlan_ne_reg (le_trans hs300 (le_trans (Nat.le_add_right _ _) hx)) (by decide))
               (packPlan_ne_reg (le_trans hs300 (le_trans (Nat.le_add_right _ _) hx))
                 (by decide))).symm)
             (fun x hx _ => (heq x (le_trans (by decide) (le_trans hs300
               (le_trans (Nat.le_add_right _ _) hx)))
               (packPlan_ne_reg (le_trans hs300 (le_trans (Nat.le_add_right _ _) hx)) (by decide))
               (packPlan_ne_reg (le_trans hs300 (le_trans (Nat.le_add_right _ _) hx))
                 (by decide))).symm)⟩,
         packPlan_fr_idx_bnd rfl rfl heq h5⟩)
      ⟨sub0, hHp2, le_rfl, by simp, fun _ h => absurd h (Nat.not_lt_zero _),
       packPlanFr_refl _ _ _ _⟩
      (fun k wa oma hk hwa hj hjb ⟨hpC, hHpa, hsub_le, hC_le, hprev, hfr⟩ => ?_))
    (fun w' _ ⟨hpE, h1, h2, h3, h4, h5⟩ =>
      ⟨hpE, ppl_keep_ge h5 hs300 (by decide) rfl vp2, h1, h2,
       le_trans h3 (le_of_eq (by dsimp only [sub0]; ring)),
       fun k hk => (h4 k hk).2,
       packPlanFr_trans (packPlanFr_widen_empty rfl s02)
         (packPlanFr_widen rfl le_rfl le_rfl h5)⟩)
  let pr := pairs[k]'hk
  have hpg : pr.1 < numG := hpairs_g pr (List.getElem_mem hk)
  have hg8_le : pr.1 * 8 + 8 ≤ 2 ^ w := by
    have : (pr.1 + 1) * 8 ≤ numG * 8 := Nat.mul_le_mul_right 8 hpg
    have he : (pr.1 + 1) * 8 = pr.1 * 8 + 8 := by ring
    exact Nat.le_of_lt (lt_of_le_of_lt (he ▸ this) (by rwa [Nat.mul_comm]))
  have hsr_hp : sitesP + 7 * k + 7 ≤ hpC := by
    have : 7 * k + 7 ≤ 7 * pairs.length := by
      have := Nat.mul_le_mul_left 7 hk; omega
    exact le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left this sitesP) hsub_le
  have hC51_le : hpC + 51 ≤ sub0 + 51 * (k + 1) := by
    have : 51 * (k + 1) = 51 * k + 51 := by ring
    omega
  have hC51_w : hpC + 51 < 2 ^ w := by
    have h1 : 51 * (k + 1) ≤ 51 * pairs.length := Nat.mul_le_mul_left 51 hk
    have h2 : sub0 + 51 * pairs.length = sitesP + 58 * pairs.length := by dsimp only [sub0]; ring
    exact lt_of_le_of_lt (le_trans hC51_le (h2 ▸ Nat.add_le_add_left h1 sub0)) hend
  have hpre : ∀ x, 300 ≤ x → x < sitesP → wa x = wm x := fun x hx hlt =>
    (packPlanFr_heap hfr rfl hx (Or.inl hlt)).trans (ppl_keepH_empty s02 rfl hx rfl)
  have hpk := hPM k (by rw [List.length_map]; exact hk)
  simp only [List.getElem_map] at hpk
  have hpk_lt : pairsP + 2 * k + 1 < sitesP := by
    have : 2 * k + 1 < 2 * pairs.length := by
      have := Nat.mul_le_mul_left 2 hk; omega
    exact lt_of_lt_of_le (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left this pairsP) hpP_le
  dsimp only [packPlanHEmitSiteRowsBody, mSeqList]
  refine packPlan_cost (c1 := (66 * w + 430) + (120 + ((66 * w + 210) + (600 + (66 * w + 11390)))))
    (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwa
    (packPlan_load2 hw hwa 95 243 dvJ 88 89 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hpP300 (lt_trans hpk_lt hsw)
      (ppl_keep_ge hfr hs300 (by decide) rfl (ppl_keep_empty s02 (by decide) rfl hR0)) hj
      ((hpre _ (le_trans hpP300 (Nat.le_add_right _ _))
        (lt_of_le_of_lt (Nat.le_add_right _ 1) hpk_lt)).trans hpk.1)
      ((hpre _ (le_trans hpP300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        hpk_lt).trans hpk.2)) fun u1 hu1 ⟨ug, uv, q1⟩ => ?_
  refine packPlan_seq hw1_le hu1
    (packPlan_aShlC hw hu1 90 88 3 (by decide) ug h3w
      (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) hg8_le))
    fun u2 hu2 ⟨ug8, q2⟩ => ?_
  have t2 : packPlanFr [88, 89, 90, 94, 95] 0 0 wa u2 :=
    packPlan_fr_cons_reg (packPlanFr_widen_empty rfl q1) rfl q2
  have hsr300 : 300 ≤ sitesP + 7 * k := le_trans hs300 (Nat.le_add_right _ _)
  refine packPlan_seq hw1_le hu2
    (packPlan_aAddMulC hw hu2 94 250 dvJ 7 (by decide) (by decide)
      (ppl_keep_empty t2 (by decide) rfl (ppl_keep_ge hfr hs300 (by decide) rfl vp2))
      (ppl_keep_empty t2 (by decide) rfl hj) (by decide)
      (lt_of_le_of_lt (le_trans (Nat.le_add_right _ 7)
        (le_trans hsr_hp (Nat.le_add_right _ 51))) hC51_w))
    fun u3 hu3 ⟨usr, q3⟩ => ?_
  have t3 := packPlan_fr_cons_reg t2 rfl q3
  have uv3 := packPlan_keep q3 (by decide) (by decide) (packPlan_keep q2 (by decide) (by decide) uv)
  refine packPlan_switch6 hw hu3 89 (by decide) _ pr.2 uv3 (66 * w + 11390) fun u4 hu4 q4 => ?_
  have t4 := packPlanFr_trans t3 (packPlanFr_of_ge32 q4)
  have hpre4 : ∀ x, 300 ≤ x → x < sitesP → u4 x = wm x := fun x hx hlt =>
    ppl_keepH_empty t4 rfl hx (hpre x hx hlt)
  have hG4 : u4 88 = pr.1 := (q4 88 (by decide)).trans
    (packPlan_keep q3 (by decide) (by decide) (packPlan_keep q2 (by decide) (by decide) ug))
  have hG8_4 : u4 90 = pr.1 * 8 :=
    (q4 90 (by decide)).trans (packPlan_keep q3 (by decide) (by decide) ug8)
  have hSR4 : u4 94 = sitesP + 7 * k := (q4 94 (by decide)).trans usr
  have hHp4 : u4 dvHeap = hpC := ppl_keep_empty t4 (by decide) rfl hHpa
  have hGC4 := ppl_keep_empty t4 (by decide) rfl
    (ppl_keep_ge hfr hs300 (by decide) rfl (ppl_keep_empty s02 (by decide) rfl hGC))
  have hUR4 := ppl_keep_empty t4 (by decide) rfl
    (ppl_keep_ge hfr hs300 (by decide) rfl (ppl_keep_empty s02 (by decide) rfl hUR))
  have hWR4 := ppl_keep_empty t4 (by decide) rfl
    (ppl_keep_ge hfr hs300 (by decide) rfl (ppl_keep_empty s02 (by decide) rfl hWR))
  have hAT4 := ppl_keep_empty t4 (by decide) rfl
    (ppl_keep_ge hfr hs300 (by decide) rfl (ppl_keep_empty s02 (by decide) rfl hAT))
  have hgc_lt : gcP + pr.1 < sitesP := lt_of_lt_of_le (Nat.add_lt_add_left hpg _) hgc_le
  have hrun_row : packPlanRuns w R A u Dc (packPlanHEmitSiteRow pr.2) u4 oma (66 * w + 11390)
      (fun u5 => ∃ hp', u5 dvHeap = hp' ∧ hpC ≤ hp' ∧ hp' ≤ hpC + 51 ∧
        PplSiteRowRaw u5 (sitesP + 7 * k) hpC hp' pr.1 pr.2
          (ppl_demOptOf wm gcP uRelP wRelP aTblP pr) ∧
        (∀ x, 300 ≤ x → (x < sitesP + 7 * k ∨ sitesP + 7 * k + 7 ≤ x) →
          (x < hpC ∨ hp' ≤ x) → u5 x = u4 x) ∧
        packPlanFr [49, 91, 92, 93, 94] (sitesP + 7 * k) hp' u4 u5) := by
    have hdem : ∀ (v0 : Fin 6) (useCd : Bool) (rRel relP a3 : ℕ),
        32 ≤ rRel ∧ rRel < 300 → rRel ≠ 91 → 300 ≤ relP → relP + 2 * numG ≤ sitesP →
        u4 rRel = relP → a3 < 2 * numG →
        (if useCd then u4 (gcP + pr.1) = a3 else pr.1 = a3) →
        packPlanRuns w R A u Dc (packPlanHEmitSiteRowDem v0 useCd rRel) u4 oma (66 * w + 11390)
          (fun u5 => ∃ hp', u5 dvHeap = hp' ∧ hpC ≤ hp' ∧ hp' ≤ hpC + 51 ∧
            PplSiteRowRaw u5 (sitesP + 7 * k) hpC hp' pr.1 v0
              (some (wm (relP + a3), wm (aTblP + 3 * a3 + 2))) ∧
            (∀ x, 300 ≤ x → (x < sitesP + 7 * k ∨ sitesP + 7 * k + 7 ≤ x) →
              (x < hpC ∨ hp' ≤ x) → u5 x = u4 x) ∧
            packPlanFr [49, 91, 92, 93, 94] (sitesP + 7 * k) hp' u4 u5) := by
      intro v0 useCd rRel relP a3 hr hr91 hr300 hrle hR4 ha3lt ha3eq
      have hrl : relP + a3 < sitesP := lt_of_lt_of_le (Nat.add_lt_add_left ha3lt _) hrle
      have hal : aTblP + 3 * a3 + 2 < sitesP := lt_of_lt_of_le
        (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left (packPlan_mul3_add2_lt ha3lt) aTblP) ha_le
      exact packPlan_mono le_rfl
        (ppl_emitSiteRowDem hw hu4 v0 useCd rRel hr hr91 hgc300 (lt_trans hgc_lt hsw)
          hr300 (lt_trans hrl hsw) ha300 (lt_trans hal hsw) hg8_le hsr300 hsr_hp hC51_w
          hG4 hG8_4 hSR4 hHp4 hGC4 hR4 hAT4 ha3eq
          (hpre4 _ (le_trans hr300 (Nat.le_add_right _ _)) hrl)
          (hpre4 _ (le_trans ha300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hal))
        fun _ _ h => ⟨_, h⟩
    have hpg2 : pr.1 < 2 * numG := lt_of_lt_of_le hpg (Nat.le_mul_of_pos_left _ (by decide))
    have hcd4 : u4 (gcP + pr.1) = wm (gcP + pr.1) :=
      hpre4 _ (le_trans hgc300 (Nat.le_add_right _ _)) hgc_lt
    dsimp only [ppl_demOptOf]
    cases hv : pr.2 using Fin.cases with
    | zero =>
      exact hdem 0 false packPlanRURel uRelP pr.1 (by decide) (by decide)
        hu300 hu_le hUR4 hpg2 rfl
    | succ v1 => cases v1 using Fin.cases with
      | zero =>
        exact hdem 1 false packPlanRWRel wRelP pr.1 (by decide) (by decide)
          hw300 hw_le hWR4 hpg2 rfl
      | succ v2 => cases v2 using Fin.cases with
        | zero =>
          exact hdem 2 true packPlanRURel uRelP (wm (gcP + pr.1)) (by decide) (by decide)
            hu300 hu_le hUR4 (hcd_lt pr.1 hpg) hcd4
        | succ v3 => cases v3 using Fin.cases with
          | zero =>
            exact hdem 3 true packPlanRWRel wRelP (wm (gcP + pr.1)) (by decide) (by decide)
              hw300 hw_le hWR4 (hcd_lt pr.1 hpg) hcd4
          | succ v4 => cases v4 using Fin.cases with
            | zero =>
              exact packPlan_mono le_rfl (ppl_emitSiteRowPlain hw hu4 4 hg8_le hsr300
                hsr_hp hC51_w hG4 hG8_4 hSR4 hHp4) fun _ _ h => ⟨_, h⟩
            | succ v5 =>
              have : v5 = 0 := Fin.ext (Nat.lt_one_iff.mp v5.isLt); subst this
              exact packPlan_mono le_rfl (ppl_emitSiteRowPlain hw hu4 5 hg8_le hsr300
                hsr_hp hC51_w hG4 hG8_4 hSR4 hHp4) fun _ _ h => ⟨_, h⟩
  refine packPlan_mono le_rfl hrun_row fun u5 _ ⟨hp', hHp5, hle1, hle2, hrow5, hfx5, f5⟩ => ?_
  refine ⟨ppl_keep_ge f5 hsr300 (by decide) rfl (ppl_keep_empty t4 (by decide) rfl hj),
    ppl_keep_ge f5 hsr300 (by decide) rfl (ppl_keep_empty t4 (by decide) rfl hjb),
    hp', hHp5, le_trans hsub_le hle1, le_trans hle2 hC51_le, fun j hj' => ?_, ?_⟩
  · by_cases hlt : j < k
    · obtain ⟨hjl, hrj⟩ := hprev j hlt
      refine ⟨hjl, ppl_siteRowRaw_frame le_rfl hle1 hrj (fun x hx1 hx2 => ?_)
        (fun x hx1 hx2 => ?_)⟩
      · have hx300 : 300 ≤ x := le_trans hs300 (le_trans (Nat.le_add_right _ _) hx1)
        have h7 : sitesP + 7 * j + 7 ≤ sitesP + 7 * k := by
          have := Nat.mul_le_mul_left 7 hlt; omega
        have hxl : x < sitesP + 7 * k := lt_of_lt_of_le hx2 h7
        exact (hfx5 x hx300 (Or.inl hxl)
          (Or.inl (lt_of_lt_of_le hxl (le_trans (Nat.le_add_right _ 7) hsr_hp)))).trans
          (ppl_keepH_empty t4 rfl hx300 rfl)
      · have hx300 : 300 ≤ x := le_trans hs300 (le_trans (Nat.le_add_right _ _) hx1)
        have h7 : sitesP + 7 * k + 7 ≤ sub0 := by
          have := Nat.mul_le_mul_left 7 hk; dsimp only [sub0]; omega
        exact (hfx5 x hx300 (Or.inr (le_trans h7 hx1)) (Or.inl hx2)).trans
          (ppl_keepH_empty t4 rfl hx300 rfl)
    · have heq : j = k := Nat.le_antisymm (Nat.lt_succ_iff.mp hj') (Nat.le_of_not_lt hlt)
      subst heq
      exact ⟨hk, ppl_siteRowRaw_frame hsub_le le_rfl hrow5 (fun _ _ _ => rfl) (fun _ _ _ => rfl)⟩
  · exact packPlanFr_trans (packPlanFr_widen rfl le_rfl hle1 hfr)
      (packPlanFr_trans (packPlanFr_widen_empty rfl t4)
        (packPlanFr_widen rfl (Nat.le_add_right _ _) le_rfl f5))

private lemma ppl_emitSlotMap {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (degOff ptrOff rRel rOut : ℕ) {m vRow deg slotP relP numG hp : ℕ}
    (hr : 32 ≤ rRel ∧ rRel < 300)
    (hr_not : packPlanNotInB rRel [49, 80, 81, 88, 254, 255] = true)
    (ho : 32 ≤ rOut ∧ rOut < 300)
    (ho_not : packPlanNotInB rOut [49, 80, 81, 88, 253, 254, 255] = true)
    (hro : rRel ≠ rOut)
    (hdeg_bd : deg ≤ canonPackDeg4 m)
    (hvr300 : 300 ≤ vRow) (hdO : degOff ≤ 4) (hpO : ptrOff ≤ 4) (hvrw : vRow + 4 < 2 ^ w)
    (hrel300 : 300 ≤ relP) (hrel_le : relP + 2 * numG ≤ hp)
    (hend : hp + 2 * deg < 2 ^ w)
    (hRow : wm 253 = vRow) (hR : wm rRel = relP) (hHp : wm dvHeap = hp)
    (hmD : wm (vRow + degOff) = deg) (hmP : wm (vRow + ptrOff) = slotP)
    (hSlots : 0 < deg → 300 ≤ slotP ∧ slotP + 2 * deg ≤ hp ∧
      ∀ j < deg, wm (slotP + 2 * j) < 2 * numG) :
    packPlanRuns w R A u Dc (packPlanHEmitSlotMap degOff ptrOff rRel rOut) wm om
      (packPlanSlotMapCost m w)
      (fun w' => w' rOut = hp ∧ w' dvHeap = hp + 2 * deg ∧
        (∀ j < deg, w' (hp + 2 * j) = 1 ∧
          w' (hp + 2 * j + 1) = wm (relP + wm (slotP + 2 * j))) ∧
        packPlanFr [49, 80, 81, 88, 254, 255, rOut] hp (hp + 2 * deg) wm w') := by
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have h1w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) (packPlan_512 hw)
  have hhp : 300 ≤ hp := le_trans hrel300 (le_trans (Nat.le_add_right _ _) hrel_le)
  have hhpw : hp < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hend
  have hcost : 50 + (140 + (140 + (deg * ((66 * w + 840) + 174) + 126))) ≤
      packPlanSlotMapCost m w := by
    dsimp only [packPlanSlotMapCost]
    have hm := Nat.mul_le_mul_right (66 * w + 1014) hdeg_bd
    have he : 50 + (140 + (140 + (deg * (66 * w + 840 + 174) + 126))) =
        456 + deg * (66 * w + 1014) := by ring
    rw [he]; exact Nat.add_le_add_left hm 456
  have ho_nm := packPlan_notMem_of_B ho_not
  have hne_o : ∀ x, x ∈ ([49, 80, 81, 88, 253, 254, 255] : List ℕ) → x ≠ rOut :=
    fun x hx h => ho_nm (h ▸ hx)
  have hr_nm := packPlan_notMem_of_B hr_not
  have hns := (ppl_emitSlotMapBody_wf (K := 2) le_rfl hr).2.2
  dsimp only [packPlanHEmitSlotMap, mSeqList]
  refine packPlan_cost hcost ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aV hw hwm rOut dvHeap (by decide) hHp) fun w1 hw1 ⟨vo1, f1⟩ => ?_
  have hRow1 := packPlan_keep f1 (by decide) (hne_o 253 (by simp)) hRow
  refine packPlan_seq hw1_le hw1
    (packPlan_aLoadAddC hw hw1 254 253 degOff (by decide) hRow1
      (le_trans (by decide) (le_trans hvr300 (Nat.le_add_right _ _)))
      (lt_of_le_of_lt (Nat.add_le_add_left hdO vRow) hvrw)
      (packPlan_keepH f1 ho.2 (le_trans hvr300 (Nat.le_add_right _ _)) hmD))
    fun w2 hw2 ⟨vd2, f2⟩ => ?_
  refine packPlan_seq hw1_le hw2
    (packPlan_aLoadAddC hw hw2 255 253 ptrOff (by decide)
      (packPlan_keep f2 (by decide) (by decide) hRow1)
      (le_trans (by decide) (le_trans hvr300 (Nat.le_add_right _ _)))
      (lt_of_le_of_lt (Nat.add_le_add_left hpO vRow) hvrw)
      (packPlan_keepH f2 (by decide) (le_trans hvr300 (Nat.le_add_right _ _))
        (packPlan_keepH f1 ho.2 (le_trans hvr300 (Nat.le_add_right _ _)) hmP)))
    fun w3 hw3 ⟨vp3, f3⟩ => ?_
  have hHp3 : w3 dvHeap = hp := packPlan_keep f3 (by decide) (by decide)
    (packPlan_keep f2 (by decide) (by decide)
      (packPlan_keep f1 (by decide) (hne_o 49 (by simp)) hHp))
  have hR3 : w3 rRel = relP :=
    packPlan_keep f3 hr.1 (fun h => hr_nm (by simp [h]))
      (packPlan_keep f2 hr.1 (fun h => hr_nm (by simp [h]))
        (packPlan_keep f1 hr.1 hro hR))
  have hpre3 : ∀ x, 300 ≤ x → w3 x = wm x := fun x hx =>
    packPlan_keepH f3 (by decide) hx
      (packPlan_keepH f2 (by decide) hx (packPlan_keepH f1 ho.2 hx rfl))
  let clL : List ℕ := [49, 80, 81, 88]
  refine packPlan_mono le_rfl
    (packPlan_for0V hw dvJ dvJBnd 254 (by decide) (by decide) (by decide) (by decide) (by decide)
      deg (packPlanHEmitSlotMapBody rRel) (66 * w + 840) hns hw3
      (packPlan_keep f3 (by decide) (by decide) vd2)
      (fun k w' => w' dvHeap = hp + 2 * k ∧
        (∀ j < k, w' (hp + 2 * j) = 1 ∧
          w' (hp + 2 * j + 1) = wm (relP + wm (slotP + 2 * j))) ∧
        packPlanFr clL hp (hp + 2 * k) w3 w')
      (fun k wa wb heq ⟨h1, h2, h3⟩ =>
        ⟨(heq dvHeap (by decide) (by decide) (by decide)).symm.trans h1,
         fun j hj =>
           ⟨(heq _ (by omega) (packPlan_ne_reg (by omega) (by decide))
              (packPlan_ne_reg (by omega) (by decide))).symm.trans (h2 j hj).1,
            (heq _ (by omega) (packPlan_ne_reg (by omega) (by decide))
              (packPlan_ne_reg (by omega) (by decide))).symm.trans (h2 j hj).2⟩,
         packPlan_fr_idx_bnd rfl rfl heq h3⟩)
      ⟨hHp3, fun _ h => absurd h (Nat.not_lt_zero _), packPlanFr_refl _ _ _ _⟩
      (fun k wa oma hk hwa hj hjb ⟨hHpa, hprev, hfr⟩ => by
        obtain ⟨hs300, hs_le, hs_lt⟩ := hSlots (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)
        have hsk_lt : slotP + 2 * k < hp :=
          lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hk (by decide)) _) hs_le
        have ha3_lt : wm (slotP + 2 * k) < 2 * numG := hs_lt k hk
        have hrl_lt : relP + wm (slotP + 2 * k) < hp :=
          lt_of_lt_of_le (Nat.add_lt_add_left ha3_lt _) hrel_le
        have hsk300 : 300 ≤ slotP + 2 * k := le_trans hs300 (Nat.le_add_right _ _)
        have hrl300 : 300 ≤ relP + wm (slotP + 2 * k) := le_trans hrel300 (Nat.le_add_right _ _)
        have hma : wa (slotP + 2 * k) = wm (slotP + 2 * k) :=
          (packPlanFr_heap hfr rfl hsk300 (Or.inl hsk_lt)).trans (hpre3 _ hsk300)
        have hmr : wa (relP + wm (slotP + 2 * k)) = wm (relP + wm (slotP + 2 * k)) :=
          (packPlanFr_heap hfr rfl hrl300 (Or.inl hrl_lt)).trans (hpre3 _ hrl300)
        dsimp only [packPlanHEmitSlotMapBody, mSeqList]
        refine packPlan_cost (c1 := (66 * w + 210) + (80 + (150 + 200 * 2))) (le_of_eq (by ring)) ?_
        refine packPlan_seq hw1_le hwa
          (packPlan_aAddMulC hw hwa 88 255 dvJ 2 (by decide) (by decide)
            (ppl_keep_ge hfr hhp (by decide) rfl vp3) hj (by decide) (lt_trans hsk_lt hhpw))
          fun u1 hu1 ⟨a1, q1⟩ => ?_
        refine packPlan_seq hw1_le hu1
          (packPlan_aLoadV hw hu1 88 88 (by decide) a1 (le_trans (by decide) hsk300)
            (packPlan_keepH q1 (by decide) hsk300 hma)) fun u2 hu2 ⟨a2, q2⟩ => ?_
        have hR_2 : u2 rRel = relP :=
          packPlan_keep q2 hr.1 (fun h => hr_nm (by simp [h]))
            (packPlan_keep q1 hr.1 (fun h => hr_nm (by simp [h]))
              ((hfr rRel hr.1 (fun hm => hr_nm (by
                simp only [clL, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl <;> simp))
                (Or.inl (lt_of_lt_of_le hr.2 hhp))).trans hR3))
        refine packPlan_seq hw1_le hu2
          (packPlan_aLoadAddV hw hu2 88 rRel 88 hr (by decide) hR_2 a2
            (le_trans (by decide) hrl300) (lt_trans hrl_lt hhpw)
            (packPlan_keepH q2 (by decide) hrl300 (packPlan_keepH q1 (by decide) hrl300 hmr)))
          fun u3 hu3 ⟨a3, q3⟩ => ?_
        have t3 : packPlanFr [88] 0 0 wa u3 :=
          packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlanFr_of_reg rfl q1) rfl q2) rfl q3
        have hok2 : ∀ it ∈ ([.inl 1, .inr 88] : List (ℕ ⊕ ℕ)),
            Sum.elim (· < 2 ^ w) (fun r => 32 ≤ r ∧ r < 300 ∧ r ≠ dvHeap) it := by
          intro it hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
          rcases hit with rfl | rfl
          · exact h1w
          · exact (by decide : 32 ≤ 88 ∧ 88 < 300 ∧ 88 ≠ dvHeap)
        have hpk_w : hp + 2 * k + 2 < 2 ^ w := by
          have : 2 * k + 2 ≤ 2 * deg := by have := Nat.mul_le_mul_left 2 hk; omega
          exact lt_of_le_of_lt (by rw [Nat.add_assoc]; exact Nat.add_le_add_left this hp) hend
        have hpk300 : 300 ≤ hp + 2 * k := le_trans hhp (Nat.le_add_right _ _)
        refine packPlan_mono le_rfl
          (packPlan_writeItems hw dvHeap (by decide) _ hu3 hok2
            (ppl_keep_empty t3 (by decide) rfl hHpa) hpk300 hpk_w)
          fun u4 _ ⟨hHp4, hg, q4⟩ => ?_
        have hgi : ∀ i (hi : i < 2), u4 (hp + 2 * k + i) =
            packPlanItemVal u3 (([.inl 1, .inr 88] : List (ℕ ⊕ ℕ))[i]'hi) := fun i hi => hg ⟨i, hi⟩
        have h2k : hp + 2 * k + 2 = hp + 2 * (k + 1) := by ring
        refine ⟨ppl_keep_ge q4 hpk300 (by decide) rfl (ppl_keep_empty t3 (by decide) rfl hj),
          ppl_keep_ge q4 hpk300 (by decide) rfl (ppl_keep_empty t3 (by decide) rfl hjb),
          hHp4.trans h2k, fun j hj' => ?_, ?_⟩
        · by_cases hlt : j < k
          · have h2j : hp + 2 * j + 1 < hp + 2 * k := by omega
            exact ⟨(packPlanFr_heap q4 rfl (by omega) (Or.inl (by omega))).trans
                (ppl_keepH_empty t3 rfl (by omega) (hprev j hlt).1),
              (packPlanFr_heap q4 rfl (by omega) (Or.inl h2j)).trans
                (ppl_keepH_empty t3 rfl (by omega) (hprev j hlt).2)⟩
          · have heq : j = k := Nat.le_antisymm (Nat.lt_succ_iff.mp hj') (Nat.le_of_not_lt hlt)
            subst heq
            exact ⟨hgi 0 (by decide), (hgi 1 (by decide)).trans a3⟩
        · rw [← h2k]
          exact packPlanFr_trans
            (packPlanFr_trans (packPlanFr_widen rfl le_rfl (Nat.le_add_right _ 2) hfr)
              (packPlanFr_widen_empty rfl t3))
            (packPlanFr_widen rfl (Nat.le_add_right _ _) le_rfl q4)))
    fun w4 _ ⟨hHp4, hget4, f4⟩ => ?_
  have vo4 : w4 rOut = hp :=
    (f4 rOut ho.1 (fun hm => ho_nm (by
      simp only [clL, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> simp))
      (Or.inl (lt_of_lt_of_le ho.2 hhp))).trans
      (packPlan_keep f3 ho.1 (hne_o 255 (by simp)).symm
        (packPlan_keep f2 ho.1 (hne_o 254 (by simp)).symm vo1))
  refine ⟨vo4, hHp4, hget4, fun x hx hnot hrg => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
  rcases hnot with ⟨n0, n1, n2, n3, n4, n5, n6⟩
  exact (f4 x hx (by simp [clL, n0, n1, n2, n3]) hrg).trans
    ((f3 x hx n5).trans ((f2 x hx n4).trans (f1 x hx n6)))

/-! ### §3: Per-Vertex Invariant, Pure `SubstPlanMem` Bridge, and Phase 4 Correctness -/

/-- Pure `ℕ`-level invariant for one 9-word `vertHdr` row and all its pool sub-arrays. -/
private def PplVertRaw (wm : ℕ → ℕ) (row poolLo poolHi : ℕ)
    (outL inL : List ℕ) (uw : ℕ) (pairs : List (ℕ × Fin 6))
    (dems : Fin pairs.length → Option (ℕ × ℕ))
    (outDeg inDeg : ℕ) (outMap : Fin outDeg → ℕ) (inMap : Fin inDeg → ℕ) : Prop :=
  wm row = outL.length ∧
  poolLo ≤ wm (row + 1) ∧ wm (row + 1) + outL.length ≤ poolHi ∧
  (∀ (j : ℕ) (hj : j < outL.length), wm (wm (row + 1) + j) = outL[j]'hj) ∧
  wm (row + 2) = inL.length ∧
  poolLo ≤ wm (row + 3) ∧ wm (row + 3) + inL.length ≤ poolHi ∧
  (∀ (j : ℕ) (hj : j < inL.length), wm (wm (row + 3) + j) = inL[j]'hj) ∧
  wm (row + 4) = uw ∧
  wm (row + 5) = pairs.length ∧
  poolLo ≤ wm (row + 6) ∧ wm (row + 6) + 7 * pairs.length ≤ poolHi ∧
  (∀ k : Fin pairs.length,
    PplSiteRowRaw wm (wm (row + 6) + 7 * k.val) poolLo poolHi
      (pairs[k.val]'k.isLt).1 (pairs[k.val]'k.isLt).2 (dems k)) ∧
  poolLo ≤ wm (row + 7) ∧ wm (row + 7) + 2 * outDeg ≤ poolHi ∧
  (∀ j : Fin outDeg, wm (wm (row + 7) + 2 * j.val) = 1 ∧
    wm (wm (row + 7) + 2 * j.val + 1) = outMap j) ∧
  poolLo ≤ wm (row + 8) ∧ wm (row + 8) + 2 * inDeg ≤ poolHi ∧
  (∀ j : Fin inDeg, wm (wm (row + 8) + 2 * j.val) = 1 ∧
    wm (wm (row + 8) + 2 * j.val + 1) = inMap j)

private lemma ppl_vertRaw_frame {w1 w2 : ℕ → ℕ} {row lo1 hi1 lo2 hi2 uw outDeg inDeg : ℕ}
    {outL inL : List ℕ} {pairs : List (ℕ × Fin 6)}
    {dems : Fin pairs.length → Option (ℕ × ℕ)}
    {outMap : Fin outDeg → ℕ} {inMap : Fin inDeg → ℕ}
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2)
    (h : PplVertRaw w1 row lo1 hi1 outL inL uw pairs dems outDeg inDeg outMap inMap)
    (hR : ∀ x, row ≤ x → x < row + 9 → w2 x = w1 x)
    (hP : ∀ x, lo1 ≤ x → x < hi1 → w2 x = w1 x) :
    PplVertRaw w2 row lo2 hi2 outL inL uw pairs dems outDeg inDeg outMap inMap := by
  rcases h with ⟨r0, r1l, r1h, r1e, r2, r3l, r3h, r3e, r4, r5, r6l, r6h, r6e,
    r7l, r7h, r7e, r8l, r8h, r8e⟩
  have hr : ∀ d < 9, w2 (row + d) = w1 (row + d) := fun d hd => hR _ (by omega) (by omega)
  have h1 := hr 1 (by decide); have h3 := hr 3 (by decide); have h6 := hr 6 (by decide)
  have h7 := hr 7 (by decide); have h8 := hr 8 (by decide)
  refine ⟨(hr 0 (by decide)).trans r0,
    by rw [h1]; exact le_trans hlo r1l, by rw [h1]; exact le_trans r1h hhi,
    fun j hj => by rw [h1]; exact (hP _ (by omega) (by omega)).trans (r1e j hj),
    (hr 2 (by decide)).trans r2,
    by rw [h3]; exact le_trans hlo r3l, by rw [h3]; exact le_trans r3h hhi,
    fun j hj => by rw [h3]; exact (hP _ (by omega) (by omega)).trans (r3e j hj),
    (hr 4 (by decide)).trans r4, (hr 5 (by decide)).trans r5,
    by rw [h6]; exact le_trans hlo r6l, by rw [h6]; exact le_trans r6h hhi,
    fun k => by
      rw [h6]; have hk := k.isLt
      exact ppl_siteRowRaw_frame hlo hhi (r6e k)
        (fun x hx1 hx2 => hP x (by omega) (by omega)) hP,
    by rw [h7]; exact le_trans hlo r7l, by rw [h7]; exact le_trans r7h hhi,
    fun j => by
      rw [h7]; have hj := j.isLt
      exact ⟨(hP _ (by omega) (by omega)).trans (r7e j).1,
        (hP _ (by omega) (by omega)).trans (r7e j).2⟩,
    by rw [h8]; exact le_trans hlo r8l, by rw [h8]; exact le_trans r8h hhi,
    fun j => by
      rw [h8]; have hj := j.isLt
      exact ⟨(hP _ (by omega) (by omega)).trans (r8e j).1,
        (hP _ (by omega) (by omega)).trans (r8e j).2⟩⟩

/-- Typed `(γIdx, v₀)` pair list for `canonPackSites` at `p`. -/
private noncomputable def ppl_sitePairs {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (S : LaneState G) (p : P.Phase1Pos) : List (ℕ × Fin 6) :=
  (canonPackSites P S (canonPackS4 P S) p).map fun v =>
    (((packPieceEquiv P eX).symm v.1.1).val, v.1.2)

private lemma ppl_sitePairs_len {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (S : LaneState G) (p : P.Phase1Pos) :
    (ppl_sitePairs P eX S p).length = (canonPackSites P S (canonPackS4 P S) p).length := by
  simp only [ppl_sitePairs, List.length_map]

private lemma ppl_sitePairs_map {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (S : LaneState G) (p : P.Phase1Pos) :
    (ppl_sitePairs P eX S p).map (fun pr => (pr.1, pr.2.val)) =
      packPlanSitePairList P eX (canonPackSites P S (canonPackS4 P S) p) := by
  unfold ppl_sitePairs packPlanSitePairList; rw [List.map_map]; rfl

private noncomputable def ppl_specDemOpt {G : LaneBaseGraph} (P : LanePackSetup G)
    (S : LaneState G) (uFn wFn : (P.phase3b S).Arc → ℕ) (γ : P.Piece) :
    Fin 6 → Option (ℕ × ℕ)
  | 0 => some (uFn (canonPackArcOf P S γ 0), canonPieceDem P S γ 0)
  | 1 => some (wFn (canonPackArcOf P S γ 0), canonPieceDem P S γ 0)
  | 2 => some (uFn (canonPackArcOf P S γ 1), canonPieceDem P S γ 1)
  | 3 => some (wFn (canonPackArcOf P S γ 1), canonPieceDem P S γ 1)
  | 4 => none
  | 5 => none

/-- Canonical per-vertex specification (independent of `DecidableEq` instances and `Rz`). -/
private def PplVertSpec {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (S : LaneState G)
    (wm : ℕ → ℕ) (row poolLo poolHi : ℕ) (p : P.Phase1Pos) : Prop :=
  let S4 := canonPackS4 P S
  let sites := canonPackSites P S S4 p
  let pairs := ppl_sitePairs P eX S p
  let dU := canonPackDemU P S S4 p
  let dW := canonPackDemW P S S4 p
  let uW := (dU.map fun x => canonPieceDem P S x.1.1 x.1.2).sum
  let wW := (dW.map fun x => canonPieceDem P S x.1.1 x.1.2).sum
  let outL := pairs.flatMap fun pr => (packPlanSupOutEIdxs pr.2).map (fun x => pr.1 * 8 + x)
  let inL := pairs.flatMap fun pr => (packPlanSupInEIdxs pr.2).map (fun x => pr.1 * 8 + x)
  ∃ (uFn wFn : (P.phase3b S).Arc → ℕ),
    (∀ (t : ℕ) (ht : t < dU.length),
      uFn (canonPackArcOf P S (dU[t]'ht).1.1 (dU[t]'ht).1.2) =
        ((dU.take t).map fun x => canonPieceDem P S x.1.1 x.1.2).sum) ∧
    (∀ (t : ℕ) (ht : t < dW.length),
      wFn (canonPackArcOf P S (dW[t]'ht).1.1 (dW[t]'ht).1.2) =
        uW + ((dW.take t).map fun x => canonPieceDem P S x.1.1 x.1.2).sum) ∧
    PplVertRaw wm row poolLo poolHi outL inL (uW + wW) pairs
      (fun k =>
        let v := sites[k.val]'(k.isLt.trans_eq (ppl_sitePairs_len P eX S p))
        ppl_specDemOpt P S uFn wFn v.1.1 v.1.2)
      (S4.outDeg p) (S4.inDeg p)
      (fun j => uFn (S4.outSlots p j).1)
      (fun j => wFn (S4.inSlots p j).1)

private lemma ppl_vertSpec_frame {G : LaneBaseGraph} {P : LanePackSetup G} {nX : ℕ}
    {eX : Fin nX ≃ G.X} {S : LaneState G} {w1 w2 : ℕ → ℕ}
    {row lo1 hi1 lo2 hi2 : ℕ} {p : P.Phase1Pos}
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2)
    (h : PplVertSpec P eX S w1 row lo1 hi1 p)
    (hR : ∀ x, row ≤ x → x < row + 9 → w2 x = w1 x)
    (hP : ∀ x, lo1 ≤ x → x < hi1 → w2 x = w1 x) :
    PplVertSpec P eX S w2 row lo2 hi2 p := by
  rcases h with ⟨uFn, wFn, hu, hw, hr⟩
  exact ⟨uFn, wFn, hu, hw, ppl_vertRaw_frame hlo hhi hr hR hP⟩

private lemma ppl_substArc_inr_val {sh : FGShape} {L : LocalRealization}
    {Pl : FGState.DemandPlacement sh.dummy L} {Γ : Type} {numΓ : ℕ}
    (cND : Fin 0 ≃ Pl.NonDem) (cΓ : Fin numΓ ≃ Γ) (γ : Γ) (e : six_site_net.E) :
    ((substArcEquiv (N := six_site_net) cND cΓ).symm (.inr ⟨γ, e⟩)).val =
      (cΓ.symm γ).val * 8 + (eIdx six_site_net e).val := by
  have h := substArcEquiv_symm_inr (N := six_site_net) cND cΓ γ e
  exact h.trans ((congrArg (· + (eIdx six_site_net e).val) (Nat.zero_add _)).trans
    (congrArg (fun c => (cΓ.symm γ).val * c + (eIdx six_site_net e).val) packPlan_six_cardE))

private lemma ppl_dem_one_ok {wm : ℕ → ℕ} {sRow lo hi planEnd rel len : ℕ}
    (hlo : 300 ≤ lo) (hhi : hi ≤ planEnd)
    {ds : SliceMap} (hds : ds = [⟨0, rel, len⟩])
    (hd : wm (sRow + 2) = 1 ∧ lo ≤ wm (sRow + 3) ∧ wm (sRow + 3) + 3 ≤ hi ∧
      wm (wm (sRow + 3)) = 0 ∧ wm (wm (sRow + 3) + 1) = rel ∧
      wm (wm (sRow + 3) + 2) = len ∧ wm (sRow + 6) = len) :
    wm (sRow + 2) = ds.length ∧
    300 ≤ wm (sRow + 3) ∧ wm (sRow + 3) + 3 * ds.length ≤ planEnd ∧
    (∀ k : Fin ds.length,
      let s := ds[k.val]'k.isLt
      let q := wm (sRow + 3) + 3 * k.val
      wm q = s.srcOff ∧ wm (q + 1) = s.dstOff ∧ wm (q + 2) = s.len) ∧
    wm (sRow + 6) = len := by
  subst hds
  rcases hd with ⟨d2, d3l, d3h, m0, m1, m2, d6⟩
  refine ⟨d2, le_trans hlo d3l, le_trans d3h hhi, fun k => ?_, d6⟩
  have hk0 : k.val = 0 := Nat.lt_one_iff.mp k.isLt
  simp only [hk0, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
  exact ⟨m0, m1, m2⟩

private lemma ppl_dem_nil_ok {wm : ℕ → ℕ} {sRow lo hi planEnd : ℕ}
    (hlo : 300 ≤ lo) (hhi : hi ≤ planEnd)
    {ds : SliceMap} (hds : ds = [])
    (hd : wm (sRow + 2) = 0 ∧ lo ≤ wm (sRow + 3) ∧ wm (sRow + 3) ≤ hi ∧
      wm (sRow + 6) = 0) :
    wm (sRow + 2) = ds.length ∧
    300 ≤ wm (sRow + 3) ∧ wm (sRow + 3) + 3 * ds.length ≤ planEnd ∧
    (∀ k : Fin ds.length,
      let s := ds[k.val]'k.isLt
      let q := wm (sRow + 3) + 3 * k.val
      wm q = s.srcOff ∧ wm (q + 1) = s.dstOff ∧ wm (q + 2) = s.len) ∧
    wm (sRow + 6) = 0 := by
  subst hds
  rcases hd with ⟨d2, d3l, d3h, d6⟩
  exact ⟨d2, le_trans hlo d3l, le_trans d3h hhi,
    fun k => absurd k.isLt (Nat.not_lt_zero _), d6⟩

private def ppl_genDemOpt {Γ Arc : Type} (a : Γ → Fin 2 → ℕ)
    (arcOf : Γ → Fin 2 → Arc) (uFn wFn : Arc → ℕ) (γ : Γ) :
    Fin 6 → Option (ℕ × ℕ)
  | 0 => some (uFn (arcOf γ 0), a γ 0)
  | 1 => some (wFn (arcOf γ 0), a γ 0)
  | 2 => some (uFn (arcOf γ 1), a γ 1)
  | 3 => some (wFn (arcOf γ 1), a γ 1)
  | 4 => none
  | 5 => none

private lemma ppl_specDemOpt_eq_gen {G : LaneBaseGraph} (P : LanePackSetup G)
    (S : LaneState G) (uFn wFn : (P.phase3b S).Arc → ℕ) (γ : P.Piece) (v₀ : Fin 6) :
    ppl_specDemOpt P S uFn wFn γ v₀ =
      ppl_genDemOpt (canonPieceDem P S) (canonPackArcOf P S) uFn wFn γ v₀ := by
  fin_cases v₀ <;> rfl

private lemma ppl_siteRowRaw_congr {wm : ℕ → ℕ} {sRow lo hi g1 g2 : ℕ}
    {v1 v2 : Fin 6} {d1 d2 : Option (ℕ × ℕ)}
    (hg : g1 = g2) (hv : v1 = v2) (hd : d1 = d2)
    (h : PplSiteRowRaw wm sRow lo hi g1 v1 d1) :
    PplSiteRowRaw wm sRow lo hi g2 v2 d2 := by
  subst hg; subst hv; subst hd; exact h

private lemma ppl_vertRaw_dems {wm : ℕ → ℕ} {row lo hi uw outDeg inDeg : ℕ}
    {outL inL : List ℕ} {pairs : List (ℕ × Fin 6)}
    {d1 d2 : Fin pairs.length → Option (ℕ × ℕ)}
    {outMap : Fin outDeg → ℕ} {inMap : Fin inDeg → ℕ}
    (hd : d1 = d2)
    (h : PplVertRaw wm row lo hi outL inL uw pairs d1 outDeg inDeg outMap inMap) :
    PplVertRaw wm row lo hi outL inL uw pairs d2 outDeg inDeg outMap inMap := by
  subst hd; exact h

private lemma ppl_siteRow_to_subst {Γ : Type} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ)
    {sh : FGShape} {L : LocalRealization}
    {Pl : FGState.DemandPlacement sh.dummy L} (cND : Fin 0 ≃ Pl.NonDem)
    (a : Γ → six_site_net.I → ℕ) (arcOf : Γ → six_site_net.I → sh.Arc)
    (site : (Σ _ : Γ, six_site_net.V) → sh.Pos) (p : sh.Pos)
    {wm : ℕ → ℕ} {sRow lo hi planEnd : ℕ}
    (hlo : 300 ≤ lo) (hhi : hi ≤ planEnd)
    (uFn wFn : sh.Arc → ℕ)
    (uRel : {i : Σ _ : Γ, six_site_net.I // site ⟨i.1, six_site_net.demSrc i.2⟩ = p} → ℕ)
    (wRel : {i : Σ _ : Γ, six_site_net.I // site ⟨i.1, six_site_net.demDst i.2⟩ = p} → ℕ)
    (huEq : ∀ i, uFn (arcOf i.1.1 i.1.2) = uRel i)
    (hwEq : ∀ i, wFn (arcOf i.1.1 i.1.2) = wRel i)
    (γ : Γ) (v₀ : Fin 6) (hv : site ⟨γ, v₀⟩ = p)
    (demSrcTgt demDstTgt : six_site_net.I → ℕ)
    (hST : ∀ (i : six_site_net.I) (h : six_site_net.demSrc i = v₀),
      demSrcTgt i = uRel ⟨⟨γ, i⟩, (congrArg site (congrArg (Sigma.mk γ) h)).trans hv⟩)
    (hDT : ∀ (i : six_site_net.I) (h : six_site_net.demDst i = v₀),
      demDstTgt i = wRel ⟨⟨γ, i⟩, (congrArg site (congrArg (Sigma.mk γ) h)).trans hv⟩)
    (hraw : PplSiteRowRaw wm sRow lo hi (cΓ.symm γ).val v₀
      (ppl_genDemOpt a arcOf uFn wFn γ v₀)) :
    let cA' := substArcEquiv (N := six_site_net) cND cΓ
    let b1 := segTotal (a γ) (incDemSrc six_site_net v₀)
    let b2 := b1 + segTotal (a γ) (incDemDst six_site_net v₀)
    let demSlices :=
      segSliceMap 0 (a γ) demSrcTgt (incDemSrc six_site_net v₀) ++
      segSliceMap b1 (a γ) demDstTgt (incDemDst six_site_net v₀)
    let supSegList :=
      (incSupSrc six_site_net v₀).map (fun e =>
        ((eIdx six_site_net e).val, (cA'.symm (.inr ⟨γ, e⟩)).val, 0)) ++
      (incSupDst six_site_net v₀).map (fun e =>
        ((eIdx six_site_net e).val, (cA'.symm (.inr ⟨γ, e⟩)).val, 1))
    wm sRow = (cΓ.symm γ).val ∧
    wm (sRow + 1) = (Fintype.equivFin six_site_net.V v₀).val ∧
    wm (sRow + 2) = demSlices.length ∧
    300 ≤ wm (sRow + 3) ∧ wm (sRow + 3) + 3 * demSlices.length ≤ planEnd ∧
    (∀ k : Fin demSlices.length,
      let s := demSlices[k.val]'k.isLt
      let q := wm (sRow + 3) + 3 * k.val
      wm q = s.srcOff ∧ wm (q + 1) = s.dstOff ∧ wm (q + 2) = s.len) ∧
    wm (sRow + 4) = supSegList.length ∧
    300 ≤ wm (sRow + 5) ∧ wm (sRow + 5) + 3 * supSegList.length ≤ planEnd ∧
    (∀ k : Fin supSegList.length,
      let t := supSegList[k.val]'k.isLt
      let q := wm (sRow + 5) + 3 * k.val
      wm q = t.1 ∧ wm (q + 1) = t.2.1 ∧ wm (q + 2) = t.2.2) ∧
    wm (sRow + 6) = b2 := by
  intro cA' b1 b2 demSlices supSegList
  rcases hraw with ⟨r0, r1, rd, r4, r5l, r5h, rs⟩
  have hsup : supSegList = (packPlanSupSegPairs v₀).map
      (fun t => (t.1, (cΓ.symm γ).val * 8 + t.1, t.2)) := by
    dsimp only [supSegList, packPlanSupSegPairs]
    rw [List.map_append, List.map_map, List.map_map]
    congr 1 <;> refine List.map_congr_left fun e _ => ?_ <;>
      · dsimp only [Function.comp_apply]
        rw [ppl_substArc_inr_val cND cΓ γ e]
  have hsup_len : supSegList.length = (packPlanSupSegPairs v₀).length := by
    rw [hsup, List.length_map]
  have hdem :
      wm (sRow + 2) = demSlices.length ∧
      300 ≤ wm (sRow + 3) ∧ wm (sRow + 3) + 3 * demSlices.length ≤ planEnd ∧
      (∀ k : Fin demSlices.length,
        let s := demSlices[k.val]'k.isLt
        let q := wm (sRow + 3) + 3 * k.val
        wm q = s.srcOff ∧ wm (q + 1) = s.dstOff ∧ wm (q + 2) = s.len) ∧
      wm (sRow + 6) = b2 := by
    have hS := packPlan_six_incDemSrc v₀
    have hD := packPlan_six_incDemDst v₀
    have hsrc : ∀ (i : Fin 2) (h : six_site_net.demSrc i = v₀),
        incDemSrc six_site_net v₀ = [i] → incDemDst six_site_net v₀ = [] →
        demSlices = [⟨0, uFn (arcOf γ i), a γ i⟩] ∧ b2 = a γ i := by
      intro i h hi hd'
      have ht : demSrcTgt i = uFn (arcOf γ i) :=
        (hST i h).trans (huEq _).symm
      constructor
      · dsimp only [demSlices]; rw [hi, hd']
        simp only [segSliceMap, List.append_nil, ht]
      · dsimp only [b2, b1, segTotal]; rw [hi, hd']; rfl
    have hdst : ∀ (i : Fin 2) (h : six_site_net.demDst i = v₀),
        incDemSrc six_site_net v₀ = [] → incDemDst six_site_net v₀ = [i] →
        demSlices = [⟨0, wFn (arcOf γ i), a γ i⟩] ∧ b2 = a γ i := by
      intro i h hi hd'
      have ht : demDstTgt i = wFn (arcOf γ i) :=
        (hDT i h).trans (hwEq _).symm
      have hb1 : b1 = 0 := by dsimp only [b1, segTotal]; rw [hi]; rfl
      constructor
      · dsimp only [demSlices]; rw [hi, hd', hb1]
        simp only [segSliceMap, List.nil_append, ht]
      · dsimp only [b2, segTotal]; rw [hb1, hd', Nat.zero_add]; rfl
    have hnone : incDemSrc six_site_net v₀ = [] → incDemDst six_site_net v₀ = [] →
        demSlices = [] ∧ b2 = 0 := by
      intro hi hd'
      exact ⟨by dsimp only [demSlices]; rw [hi, hd']; rfl,
        by dsimp only [b2, b1, segTotal]; rw [hi, hd']; rfl⟩
    fin_cases v₀
    · obtain ⟨h1, h2⟩ := hsrc 0 rfl hS hD
      rw [h2]; exact ppl_dem_one_ok hlo hhi h1 rd
    · obtain ⟨h1, h2⟩ := hdst 0 rfl hS hD
      rw [h2]; exact ppl_dem_one_ok hlo hhi h1 rd
    · obtain ⟨h1, h2⟩ := hsrc 1 rfl hS hD
      rw [h2]; exact ppl_dem_one_ok hlo hhi h1 rd
    · obtain ⟨h1, h2⟩ := hdst 1 rfl hS hD
      rw [h2]; exact ppl_dem_one_ok hlo hhi h1 rd
    · obtain ⟨h1, h2⟩ := hnone hS hD
      rw [h2]; exact ppl_dem_nil_ok hlo hhi h1 rd
    · obtain ⟨h1, h2⟩ := hnone hS hD
      rw [h2]; exact ppl_dem_nil_ok hlo hhi h1 rd
  refine ⟨r0, r1, hdem.1, hdem.2.1, hdem.2.2.1, hdem.2.2.2.1,
    r4.trans hsup_len.symm, le_trans hlo r5l,
    by rw [hsup_len]; exact le_trans r5h hhi, fun k => ?_, hdem.2.2.2.2⟩
  have hk' : k.val < (packPlanSupSegPairs v₀).length := k.isLt.trans_eq hsup_len
  have hget : supSegList[k.val]'k.isLt =
      ((packPlanSupSegPairs v₀)[k.val]'hk' |>.1,
       (cΓ.symm γ).val * 8 + ((packPlanSupSegPairs v₀)[k.val]'hk').1,
       ((packPlanSupSegPairs v₀)[k.val]'hk').2) := by
    simp only [hsup, List.getElem_map]
  dsimp only; rw [hget]; exact rs ⟨k.val, hk'⟩

private lemma ppl_pt_subst_ord (pt : PackPlanPtrs) (h300 : 300 ≤ pt.hp0) :
    pt.hp0 + 12 ≤ pt.pool ∧ 300 ≤ pt.aArr ∧
    pt.aArr + packPlanNumG pt.nX pt.Lp pt.m * 2 ≤ pt.pool ∧
    300 ≤ pt.supArcs ∧ pt.supArcs + 2 * (packPlanNumG pt.nX pt.Lp pt.m * 8) ≤ pt.pool ∧
    300 ≤ pt.vertHdr ∧ pt.vertHdr + 9 * packPlanNumV pt.nX pt.Lp pt.m ≤ pt.pool ∧
    300 ≤ pt.pool := by
  have hc := pt.chain
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma ppl_map_nil_append {α β γ : Type*} {l1 : List α} (h : l1 = [])
    (f : α → β) (l2 : List β) (g : β → γ) :
    (l1.map f ++ l2).map g = l2.map g := by subst h; rfl

private lemma ppl_supOut_map_eq {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (S : LaneState G) (S4 : CanonSlots (P.phase3b S).shape)
    (p : P.Phase1Pos) :
    (canonPackSupOut P S S4 p).map
        (fun e => ((packPieceEquiv P eX).symm e.1.1).val * 8 +
          (eIdx six_site_net e.1.2).val) =
      ((canonPackSites P S S4 p).map fun v =>
        (((packPieceEquiv P eX).symm v.1.1).val, v.1.2)).flatMap fun pr =>
          (packPlanSupOutEIdxs pr.2).map (fun x => pr.1 * 8 + x) :=
  ppl_supInc_map_eq P eX (canonPackSites P S S4 p) packPlanSixSupSrc

private lemma ppl_supIn_map_eq {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (S : LaneState G) (S4 : CanonSlots (P.phase3b S).shape)
    (p : P.Phase1Pos) :
    (canonPackSupIn P S S4 p).map
        (fun e => ((packPieceEquiv P eX).symm e.1.1).val * 8 +
          (eIdx six_site_net e.1.2).val) =
      ((canonPackSites P S S4 p).map fun v =>
        (((packPieceEquiv P eX).symm v.1.1).val, v.1.2)).flatMap fun pr =>
          (packPlanSupInEIdxs pr.2).map (fun x => pr.1 * 8 + x) :=
  ppl_supInc_map_eq P eX (canonPackSites P S S4 p) packPlanSixSupDst

private lemma ppl_finSum_congr {α : Type*} (l : List α) (f g : α → ℕ)
    (hfg : ∀ x, f x = g x) :
    (∑ k : Fin l.length, f (l[k.val]'k.isLt)) = (l.map g).sum := by
  have h : f = g := funext hfg
  subst h; exact packPlan_finSum_list f l

private lemma ppl_finPrefixOff_congr {α : Type*} (l : List α) (f g : α → ℕ)
    (hfg : ∀ x, f x = g x) (t : Fin l.length) :
    finPrefixOff (fun k : Fin l.length => f (l[k.val]'k.isLt)) t =
      ((l.take t.val).map g).sum := by
  have h : f = g := funext hfg
  subst h; exact packPlan_finPrefixOff_list f l t

private lemma ppl_uw_list_eq {G : LaneBaseGraph} (P : LanePackSetup G) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (S4 : CanonSlots (P.phase3b S).shape) (p : P.Phase1Pos) :
    let L := familyLocal fun γ => Rz (canonPieceDem P S γ)
    let dU := canonPackDemU P S S4 p
    let dW := canonPackDemW P S S4 p
    (∑ k : Fin dU.length, L.a (dU[k.val]'k.isLt).1) =
      (dU.map fun x => canonPieceDem P S x.1.1 x.1.2).sum ∧
    (∑ k : Fin dW.length, L.a (dW[k.val]'k.isLt).1) =
      (dW.map fun x => canonPieceDem P S x.1.1 x.1.2).sum ∧
    (dU.map fun x => canonPieceDem P S x.1.1 x.1.2).sum +
      (dW.map fun x => canonPieceDem P S x.1.1 x.1.2).sum = S4.nBits p := by
  intro L dU dW
  have hLa : ∀ i : Σ _ : P.Piece, six_site_net.I, L.a i = canonPieceDem P S i.1 i.2 :=
    fun _ => by dsimp only [L, familyLocal]
  have h1 : (∑ k : Fin dU.length, L.a (dU[k.val]'k.isLt).1) =
      (dU.map fun x => canonPieceDem P S x.1.1 x.1.2).sum :=
    ppl_finSum_congr dU (fun x => L.a x.1) (fun x => canonPieceDem P S x.1.1 x.1.2)
      (fun x => hLa x.1)
  have h2 : (∑ k : Fin dW.length, L.a (dW[k.val]'k.isLt).1) =
      (dW.map fun x => canonPieceDem P S x.1.1 x.1.2).sum :=
    ppl_finSum_congr dW (fun x => L.a x.1) (fun x => canonPieceDem P S x.1.1 x.1.2)
      (fun x => hLa x.1)
  exact ⟨h1, h2, (congrArg₂ (· + ·) h1.symm h2.symm).trans (packPlan_uw_eq_nBits P Rz S S4 p)⟩

private lemma ppl_rel_eq {α : Type*} (l : List α) (e : Fin l.length ≃ α)
    (he : ∀ x, l[(e.symm x).val]'(e.symm x).isLt = x)
    (val f g : α → ℕ) (acc0 acc1 : ℕ) (hacc : acc1 = acc0) (hfg : ∀ x, f x = g x)
    (hval : ∀ (t : ℕ) (ht : t < l.length),
      val (l[t]'ht) = acc0 + ((l.take t).map g).sum) (i : α) :
    val i = acc1 + finPrefixOff (fun k : Fin l.length => f (l[k.val]'k.isLt)) (e.symm i) := by
  have h1 : val i = acc0 + ((l.take (e.symm i).val).map g).sum :=
    (congrArg val (he i).symm).trans (hval (e.symm i).val (e.symm i).isLt)
  have h2 := ppl_finPrefixOff_congr l f g hfg (e.symm i)
  exact h1.trans (congrArg₂ (· + ·) hacc.symm h2.symm)

private lemma ppl_rel_eq0 {α : Type*} (l : List α) (e : Fin l.length ≃ α)
    (he : ∀ x, l[(e.symm x).val]'(e.symm x).isLt = x)
    (val f g : α → ℕ) (hfg : ∀ x, f x = g x)
    (hval : ∀ (t : ℕ) (ht : t < l.length),
      val (l[t]'ht) = ((l.take t).map g).sum) (i : α) :
    val i = finPrefixOff (fun k : Fin l.length => f (l[k.val]'k.isLt)) (e.symm i) :=
  (ppl_rel_eq l e he val f g 0 0 rfl hfg
    (fun t ht => (hval t ht).trans (Nat.zero_add _).symm) i).trans (Nat.zero_add _)

private lemma ppl_list_get_of_map_eq {α β : Type*} {f : α → β} {l1 : List α} {l2 : List β}
    (h : l1.map f = l2) :
    l2.length = l1.length ∧
    ∀ (j : ℕ) (hj1 : j < l1.length) (hj2 : j < l2.length), l2[j]'hj2 = f (l1[j]'hj1) := by
  subst h
  exact ⟨List.length_map f, fun _ _ _ => by simp only [List.getElem_map]⟩

private lemma ppl_pl_arcOf {G : LaneBaseGraph} (P : LanePackSetup G) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (i : Σ _ : P.Piece, six_site_net.I) :
    (canonPackPlacement P Rz S).toDummy.arcOf i = canonPackArcOf P S i.1 i.2 := rfl

private lemma ppl_dite_pos {Q : Prop} {inst : Decidable Q} {t : Q → Prop} {el : ¬ Q → Prop}
    (h : Q) (ht : ∀ h' : Q, t h') : @dite Prop Q inst t el := by
  cases inst with
  | isTrue h' => exact ht h'
  | isFalse hn => exact absurd h hn

/-- Abstract per-vertex specification parameterized over `Γ`, `sh`, `a`, `arcOf`, and `S4` so that
`ppl_substPlanMem_six` never unfolds `canonPack*` definitions. -/
private def PplGenVertSpec {Γ : Type} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ)
    {sh : FGShape} (a : Γ → six_site_net.I → ℕ) (arcOf : Γ → six_site_net.I → sh.Arc)
    (S4 : CanonSlots sh)
    {qU qW : (Σ _ : Γ, six_site_net.I) → Prop} {qV : (Σ _ : Γ, six_site_net.V) → Prop}
    (dU : List {i // qU i}) (dW : List {i // qW i}) (sites : List {v // qV v})
    (wm : ℕ → ℕ) (row poolLo poolHi : ℕ) (p : sh.Pos) : Prop :=
  let pairs : List (ℕ × Fin 6) := sites.map fun v => ((cΓ.symm v.1.1).val, v.1.2)
  let uW := (dU.map fun x => a x.1.1 x.1.2).sum
  let wW := (dW.map fun x => a x.1.1 x.1.2).sum
  let outL := pairs.flatMap fun pr => (packPlanSupOutEIdxs pr.2).map (fun x => pr.1 * 8 + x)
  let inL := pairs.flatMap fun pr => (packPlanSupInEIdxs pr.2).map (fun x => pr.1 * 8 + x)
  ∃ (uFn wFn : sh.Arc → ℕ),
    (∀ (t : ℕ) (ht : t < dU.length),
      uFn (arcOf (dU[t]'ht).1.1 (dU[t]'ht).1.2) =
        ((dU.take t).map fun x => a x.1.1 x.1.2).sum) ∧
    (∀ (t : ℕ) (ht : t < dW.length),
      wFn (arcOf (dW[t]'ht).1.1 (dW[t]'ht).1.2) =
        uW + ((dW.take t).map fun x => a x.1.1 x.1.2).sum) ∧
    PplVertRaw wm row poolLo poolHi outL inL (uW + wW) pairs
      (fun k =>
        let v := sites[k.val]'(k.isLt.trans_eq (List.length_map _))
        ppl_genDemOpt a arcOf uFn wFn v.1.1 v.1.2)
      (S4.outDeg p) (S4.inDeg p)
      (fun j => uFn (S4.outSlots p j).1)
      (fun j => wFn (S4.inSlots p j).1)

private lemma ppl_vertSpec_to_gen {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (S : LaneState G)
    {wm : ℕ → ℕ} {row lo hi : ℕ} (p : P.Phase1Pos)
    (h : PplVertSpec P eX S wm row lo hi p) :
    PplGenVertSpec (sh := (P.phase3b S).shape)
      (packPieceEquiv P eX) (canonPieceDem P S) (canonPackArcOf P S)
      (canonPackS4 P S)
      (canonPackDemU P S (canonPackS4 P S) p)
      (canonPackDemW P S (canonPackS4 P S) p)
      (canonPackSites P S (canonPackS4 P S) p)
      wm row lo hi p := by
  rcases h with ⟨uFn, wFn, hu, hw, hr⟩
  refine ⟨uFn, wFn, hu, hw, ?_⟩
  have hdem : (fun k : Fin (ppl_sitePairs P eX S p).length =>
      let v := (canonPackSites P S (canonPackS4 P S) p)[k.val]'(k.isLt.trans_eq
        (ppl_sitePairs_len P eX S p))
      ppl_specDemOpt P S uFn wFn v.1.1 v.1.2) =
    (fun k : Fin (ppl_sitePairs P eX S p).length =>
      let v := (canonPackSites P S (canonPackS4 P S) p)[k.val]'(k.isLt.trans_eq
        (ppl_sitePairs_len P eX S p))
      ppl_genDemOpt (canonPieceDem P S) (canonPackArcOf P S) uFn wFn v.1.1 v.1.2) :=
    funext fun _ => ppl_specDemOpt_eq_gen P S uFn wFn _ _
  exact ppl_vertRaw_dems hdem hr

private lemma ppl_vertSpec_to_gen_pl {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) {C₀ : ℝ}
    (Rz : (a : six_site_net.I → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) {wm : ℕ → ℕ} {row lo hi : ℕ} (p : P.Phase1Pos)
    (h : PplVertSpec P eX S wm row lo hi p) :
    let Pl := (canonPackPlacement P Rz S).toDummy
    let S4 := canonPackS4 P S
    PplGenVertSpec (sh := (P.phase3b S).shape)
      (packPieceEquiv P eX) (canonPieceDem P S) (canonPackArcOf P S) S4
      (qU := fun i => Pl.site ⟨i.1, six_site_net.demSrc i.2⟩ = p)
      (qW := fun i => Pl.site ⟨i.1, six_site_net.demDst i.2⟩ = p)
      (qV := fun v => Pl.site v = p)
      (canonPackDemU P S S4 p) (canonPackDemW P S S4 p) (canonPackSites P S S4 p)
      wm row lo hi p :=
  ppl_vertSpec_to_gen P eX S p h

/-- Generic `six_site_net` (`numND = 0`) constructor for `SubstPlanMem` over abstract placement
and slot data. -/
private lemma ppl_substPlanMem_six
    {Esix : ExplicitS1Realization six_site_net (63 / 32) sixSiteRatSpec}
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] {numΓ : ℕ} {cΓ : Fin numΓ ≃ Γ}
    {a : Γ → six_site_net.I → ℕ} {sh : FGShape} {S4 : CanonSlots sh}
    {Pl : FGState.DemandPlacement sh.dummy
      (familyLocal fun γ => (Esix.R (a γ)).toOuterWireRealization)}
    {supOut : ∀ p, List {e : Σ _ : Γ, six_site_net.E //
      Pl.site ⟨e.1, six_site_net.supSrc e.2⟩ = p}}
    {supOut_nd : ∀ p, (supOut p).Nodup} {supOut_mem : ∀ p e, e ∈ supOut p}
    {supIn : ∀ p, List {e : Σ _ : Γ, six_site_net.E //
      Pl.site ⟨e.1, six_site_net.supDst e.2⟩ = p}}
    {supIn_nd : ∀ p, (supIn p).Nodup} {supIn_mem : ∀ p e, e ∈ supIn p}
    {demU : ∀ p, List {i : Σ _ : Γ, six_site_net.I //
      Pl.site ⟨i.1, six_site_net.demSrc i.2⟩ = p}}
    {demU_nd : ∀ p, (demU p).Nodup} {demU_mem : ∀ p i, i ∈ demU p}
    {demW : ∀ p, List {i : Σ _ : Γ, six_site_net.I //
      Pl.site ⟨i.1, six_site_net.demDst i.2⟩ = p}}
    {demW_nd : ∀ p, (demW p).Nodup} {demW_mem : ∀ p i, i ∈ demW p}
    {sites : ∀ p, List {v : Σ _ : Γ, six_site_net.V // Pl.site v = p}}
    {numV numA : ℕ} {cV : Fin numV ≃ sh.Pos} {cA : Fin numA ≃ sh.Arc}
    {cND : Fin 0 ≃ Pl.NonDem}
    {wm : ℕ → ℕ} {pt : PackPlanPtrs} {planEnd bS bE maxDeg maxArgs : ℕ}
    (arcOf : Γ → six_site_net.I → sh.Arc)
    (h300 : 300 ≤ pt.hp0) (hpool_le : pt.pool ≤ planEnd)
    (hGEq : numΓ = packPlanNumG pt.nX pt.Lp pt.m)
    (hVEq : numV = packPlanNumV pt.nX pt.Lp pt.m)
    (hHdr : PackPlanHdrMem wm pt.hp0 (packPlanNumV pt.nX pt.Lp pt.m)
      (packPlanNumG pt.nX pt.Lp pt.m) bS bE (s1FrameSize six_site_net Esix.P) maxDeg maxArgs
      pt.aArr pt.supArcs pt.vertHdr)
    (haArr : ∀ (γ : Fin numΓ) (i : Fin (Fintype.card six_site_net.I)),
      wm (pt.aArr + γ.val * 2 + i.val) = a (cΓ γ) ((iIdx six_site_net).symm i))
    (hSupArcs : ∀ (γ : Fin numΓ) (e : Fin (Fintype.card six_site_net.E)),
      wm (pt.supArcs + 2 * (γ.val * 8 + e.val)) =
        (cV.symm (Pl.site ⟨cΓ γ, six_site_net.supSrc ((eIdx six_site_net).symm e)⟩)).val ∧
      wm (pt.supArcs + 2 * (γ.val * 8 + e.val) + 1) =
        (cV.symm (Pl.site ⟨cΓ γ, six_site_net.supDst ((eIdx six_site_net).symm e)⟩)).val)
    (hArcOf : ∀ i : Σ _ : Γ, six_site_net.I, Pl.arcOf i = arcOf i.1 i.2)
    (hSupOut : ∀ p : sh.Pos,
      (supOut p).map (fun e => (cΓ.symm e.1.1).val * 8 + (eIdx six_site_net e.1.2).val) =
        ((sites p).map fun v => ((cΓ.symm v.1.1).val, (v.1.2 : Fin 6))).flatMap fun pr =>
          (packPlanSupOutEIdxs pr.2).map (fun x => pr.1 * 8 + x))
    (hSupIn : ∀ p : sh.Pos,
      (supIn p).map (fun e => (cΓ.symm e.1.1).val * 8 + (eIdx six_site_net e.1.2).val) =
        ((sites p).map fun v => ((cΓ.symm v.1.1).val, (v.1.2 : Fin 6))).flatMap fun pr =>
          (packPlanSupInEIdxs pr.2).map (fun x => pr.1 * 8 + x))
    (hV : ∀ wIdx : Fin numV,
      PplGenVertSpec cΓ a arcOf S4 (demU (cV wIdx)) (demW (cV wIdx)) (sites (cV wIdx))
        wm (pt.vertHdr + 9 * wIdx.val) pt.pool planEnd (cV wIdx)) :
    SubstPlanMem wm pt.hp0 planEnd sixSiteRatSpec Esix cΓ a S4 Pl
      supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
      demU demU_nd demU_mem demW demW_nd demW_mem
      sites cV cA cND bS bE maxDeg maxArgs := by
  rcases hHdr with ⟨hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7, hh8, hh9, hh10, hh11⟩
  have hord := ppl_pt_subst_ord pt h300
  refine
    { hdr_numV := hh0.trans hVEq.symm
      hdr_numG := hh1.trans hGEq.symm
      hdr_numND := hh2
      hdr_bS := hh3
      hdr_bE := hh4
      hdr_s1Sz := hh5
      hdr_maxDeg := hh6
      hdr_maxArgs := hh7
      range_hdr := ⟨h300, le_trans hord.1 hpool_le⟩
      range_aArr := by
        rw [hh8, hGEq, packPlan_six_cardI]
        exact ⟨hord.2.1, le_trans hord.2.2.1 hpool_le⟩
      range_ndArcs := by
        rw [hh9, Nat.mul_zero, Nat.add_zero]
        exact ⟨hord.2.2.2.1, le_trans (le_trans (Nat.le_add_right _ _) hord.2.2.2.2.1) hpool_le⟩
      range_supArcs := by
        rw [hh10, hGEq, packPlan_six_cardE]
        exact ⟨hord.2.2.2.1, le_trans hord.2.2.2.2.1 hpool_le⟩
      range_vertHdr := by
        rw [hh11, hVEq]
        exact ⟨hord.2.2.2.2.2.1, le_trans hord.2.2.2.2.2.2.1 hpool_le⟩
      aArr_eq := fun γ i => by
        rw [hh8]
        have hidx : pt.aArr + γ.val * Fintype.card six_site_net.I + i.val =
            pt.aArr + γ.val * 2 + i.val :=
          congrArg (fun c => pt.aArr + γ.val * c + i.val) packPlan_six_cardI
        rw [hidx]; exact haArr γ i
      ndArcs_eq := fun k => absurd k.isLt (Nat.not_lt_zero _)
      supArcs_eq := fun γ e => by
        dsimp only; rw [hh10]
        have hidx : pt.supArcs + 2 * (γ.val * Fintype.card six_site_net.E + e.val) =
            pt.supArcs + 2 * (γ.val * 8 + e.val) :=
          congrArg (fun c => pt.supArcs + 2 * (γ.val * c + e.val)) packPlan_six_cardE
        rw [hidx]; exact hSupArcs γ e
      vert_ok := fun wIdx => ?_ }
  intro L p cA' row outSlotsL inSlotsL uW_p wW_p uEquiv wEquiv uRel wRel
  have hrow : row = pt.vertHdr + 9 * wIdx.val := by dsimp only [row]; rw [hh11]
  have hpl300 : 300 ≤ pt.pool := hord.2.2.2.2.2.2.2
  have hVp : PplGenVertSpec cΓ a arcOf S4 (demU p) (demW p) (sites p)
      wm row pt.pool planEnd p := by
    rw [hrow]; exact hV wIdx
  rcases hVp with ⟨uFn, wFn, huFn, hwFn, r0, r1l, r1h, r1e, r2, r3l, r3h, r3e, r4, r5,
    r6l, r6h, r6e, r7l, r7h, r7e, r8l, r8h, r8e⟩
  let pairs : List (ℕ × Fin 6) := (sites p).map fun v => ((cΓ.symm v.1.1).val, v.1.2)
  have hndO : substNonDemOutList S4 Pl p = [] := by
    cases substNonDemOutList S4 Pl p with
    | nil => rfl
    | cons x _ => exact Fin.elim0 (cND.symm x.1)
  have hndI : substNonDemInList S4 Pl p = [] := by
    cases substNonDemInList S4 Pl p with
    | nil => rfl
    | cons x _ => exact Fin.elim0 (cND.symm x.1)
  have hout_eq : outSlotsL.map Fin.val =
      pairs.flatMap fun pr => (packPlanSupOutEIdxs pr.2).map (fun x => pr.1 * 8 + x) := by
    dsimp only [outSlotsL]
    refine (ppl_map_nil_append hndO _ _ Fin.val).trans ?_
    rw [List.map_map]
    exact (List.map_congr_left fun e _ =>
      ppl_substArc_inr_val cND cΓ e.1.1 e.1.2).trans (hSupOut p)
  have hin_eq : inSlotsL.map Fin.val =
      pairs.flatMap fun pr => (packPlanSupInEIdxs pr.2).map (fun x => pr.1 * 8 + x) := by
    dsimp only [inSlotsL]
    refine (ppl_map_nil_append hndI _ _ Fin.val).trans ?_
    rw [List.map_map]
    exact (List.map_congr_left fun e _ =>
      ppl_substArc_inr_val cND cΓ e.1.1 e.1.2).trans (hSupIn p)
  obtain ⟨hout_len, hout_get⟩ := ppl_list_get_of_map_eq hout_eq
  obtain ⟨hin_len, hin_get⟩ := ppl_list_get_of_map_eq hin_eq
  have hLa : ∀ i : Σ _ : Γ, six_site_net.I, L.a i = a i.1 i.2 := fun _ => rfl
  have huW : uW_p = ((demU p).map fun x => a x.1.1 x.1.2).sum :=
    ppl_finSum_congr (demU p) (fun x => L.a x.1) (fun x => a x.1.1 x.1.2) (fun x => hLa x.1)
  have hwW : wW_p = ((demW p).map fun x => a x.1.1 x.1.2).sum :=
    ppl_finSum_congr (demW p) (fun x => L.a x.1) (fun x => a x.1.1 x.1.2) (fun x => hLa x.1)
  have huEq : ∀ i : {i : Σ _ : Γ, six_site_net.I //
      Pl.site ⟨i.1, six_site_net.demSrc i.2⟩ = p},
      uFn (arcOf i.1.1 i.1.2) = uRel i :=
    ppl_rel_eq0 (demU p) uEquiv uEquiv.apply_symm_apply
      (fun x => uFn (arcOf x.1.1 x.1.2))
      (fun x => L.a x.1) (fun x => a x.1.1 x.1.2) (fun x => hLa x.1) huFn
  have hwEq : ∀ i : {i : Σ _ : Γ, six_site_net.I //
      Pl.site ⟨i.1, six_site_net.demDst i.2⟩ = p},
      wFn (arcOf i.1.1 i.1.2) = wRel i :=
    ppl_rel_eq (demW p) wEquiv wEquiv.apply_symm_apply
      (fun x => wFn (arcOf x.1.1 x.1.2))
      (fun x => L.a x.1) (fun x => a x.1.1 x.1.2) _ uW_p huW (fun x => hLa x.1) hwFn
  obtain ⟨hp_len, hp_get⟩ :=
    ppl_list_get_of_map_eq (f := fun v => ((cΓ.symm v.1.1).val, (v.1.2 : Fin 6)))
      (l1 := sites p) (l2 := pairs) rfl
  have hNoND : ∀ e : sh.Arc, ∃ i : L.I, Pl.arcOf i = e := fun e => by
    by_contra h; exact Fin.elim0 (cND.symm ⟨e, h⟩)
  refine ⟨r0.trans hout_len, le_trans hpl300 r1l,
    (congrArg (wm (row + 1) + ·) hout_len.symm).trans_le r1h,
    fun j =>
      let hj' := j.isLt.trans_eq hout_len.symm
      (r1e j.val hj').trans (hout_get j.val j.isLt hj'),
    r2.trans hin_len, le_trans hpl300 r3l,
    (congrArg (wm (row + 3) + ·) hin_len.symm).trans_le r3h,
    fun j =>
      let hj' := j.isLt.trans_eq hin_len.symm
      (r3e j.val hj').trans (hin_get j.val j.isLt hj'),
    r4.trans (congrArg₂ (· + ·) huW.symm hwW.symm),
    r5.trans hp_len, le_trans hpl300 r6l,
    (congrArg (fun n => wm (row + 6) + 7 * n) hp_len.symm).trans_le r6h,
    fun sIdx => ?_, le_trans hpl300 r7l, r7h, fun j => ?_,
    le_trans hpl300 r8l, r8h, fun j => ?_⟩
  · intro v γ v₀ sRow demSrcTgt demDstTgt
    have hk' := sIdx.isLt.trans_eq hp_len.symm
    have hpg := hp_get sIdx.val sIdx.isLt hk'
    have hrk' := ppl_siteRowRaw_congr (congrArg Prod.fst hpg) (congrArg Prod.snd hpg) rfl
      (r6e ⟨sIdx.val, hk'⟩)
    exact ppl_siteRow_to_subst cΓ cND a arcOf Pl.site p hpl300 le_rfl uFn wFn uRel wRel
      huEq hwEq γ v₀ v.2 demSrcTgt demDstTgt
      (fun i h => dif_pos h) (fun i h => dif_pos h) hrk'
  · intro e q
    refine ppl_dite_pos (hNoND e.1) fun h => ?_
    intro i hsite
    let i' : Σ _ : Γ, six_site_net.I := i
    have hcs : arcOf i'.1 i'.2 = e.1 := (hArcOf i').symm.trans h.choose_spec
    exact ⟨(r7e j).1, (r7e j).2.trans ((congrArg uFn hcs.symm).trans (huEq ⟨i', hsite⟩))⟩
  · intro e q
    refine ppl_dite_pos (hNoND e.1) fun h => ?_
    intro i hsite
    let i' : Σ _ : Γ, six_site_net.I := i
    have hcs : arcOf i'.1 i'.2 = e.1 := (hArcOf i').symm.trans h.choose_spec
    exact ⟨(r8e j).1, (r8e j).2.trans ((congrArg wFn hcs.symm).trans (hwEq ⟨i', hsite⟩))⟩

/-- Pure bridge assembling `SubstPlanMem` from `PackPlanHdrMem`, `PackPlanPieceMem`, and
per-vertex `PplVertSpec`. -/
private lemma ppl_to_substPlanMem {cf : CanonCfg} {b : cf.G.Arc → ℕ} {hd_pos : 0 < cf.G.d}
    (P : LanePackSetup cf.G) (Esix : ExplicitS1Realization six_site_net (63 / 32) sixSiteRatSpec)
    {wm : ℕ → ℕ} {pt : PackPlanPtrs} {planEnd bS bE maxDeg maxArgs : ℕ}
    (h300 : 300 ≤ pt.hp0) (hpool_le : pt.pool ≤ planEnd)
    (hGEq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) =
      packPlanNumG pt.nX pt.Lp pt.m)
    (hVEq : cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2) =
      packPlanNumV pt.nX pt.Lp pt.m)
    (hHdr : PackPlanHdrMem wm pt.hp0 (packPlanNumV pt.nX pt.Lp pt.m)
      (packPlanNumG pt.nX pt.Lp pt.m) bS bE (s1FrameSize six_site_net Esix.P) maxDeg maxArgs
      pt.aArr pt.supArcs pt.vertHdr)
    (hPM : PackPlanPieceMem wm pt cf b hd_pos P (packPlanNumG pt.nX pt.Lp pt.m))
    (hV : ∀ wIdx : Fin (cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
        (cf.nX * 2 ^ cf.G.L +
          cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)),
      PplVertSpec P cf.eX (packDummy b) wm (pt.vertHdr + 9 * wIdx.val) pt.pool planEnd
        (packPhase1PosEquiv P cf.eX wIdx)) :
    let S := packDummy b
    let Rz := fun a => (Esix.R a).toOuterWireRealization
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1 P.phase1Map
    let cA3 := packPhase3ArcEquiv P S cf.eX cA1
    let cΓ := packPieceEquiv P cf.eX
    let cND := packNonDemEquiv P Rz S
    let S4 := canonPackS4 P S
    SubstPlanMem wm pt.hp0 planEnd sixSiteRatSpec Esix cΓ (canonPieceDem P S) S4
      (canonPackPlacement P Rz S).toDummy
      (canonPackSupOut P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.supSrc)
      (fun p => canonPackInc_mem P S S4 p six_site_net.supSrc)
      (canonPackSupIn P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.supDst)
      (fun p => canonPackInc_mem P S S4 p six_site_net.supDst)
      (canonPackDemU P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.demSrc)
      (fun p => canonPackInc_mem P S S4 p six_site_net.demSrc)
      (canonPackDemW P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.demDst)
      (fun p => canonPackInc_mem P S S4 p six_site_net.demDst)
      (canonPackSites P S S4) cV1 cA3 cND bS bE maxDeg maxArgs := by
  intro S Rz cV1 cA1 cA3 cΓ cND S4
  exact ppl_substPlanMem_six (canonPackArcOf P S) h300 hpool_le hGEq hVEq hHdr
    (fun γ i => (hPM γ (γ.isLt.trans_eq hGEq)).2.2.2.1 i)
    (fun γ e => (hPM γ (γ.isLt.trans_eq hGEq)).2.2.2.2 e)
    (ppl_pl_arcOf P Rz S)
    (fun p => ppl_supOut_map_eq P cf.eX S S4 p)
    (fun p => ppl_supIn_map_eq P cf.eX S S4 p)
    (fun wIdx => ppl_vertSpec_to_gen_pl P cf.eX Rz S (cV1 wIdx) (hV wIdx))

/-- Pure `ℕ`-level correctness of steps 8–12 of `packPlanHPhase4Body`
(`emitSiteRows`, `emitSlotMap` out/in, and writing the 9-word `vertHdr` row). -/
private lemma ppl_phase4_tail {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (pairs : List (ℕ × Fin 6)) (outL inL : List ℕ)
    {m numG numV k uw outDeg inDeg vRow outSlotP inSlotP
      aTblP gcP vhP uRelP wRelP poolP hpCur outP inP sitesP : ℕ}
    (hk : k < numV)
    (hlen_bd : pairs.length ≤ canonPackSitesBound m)
    (ho_bd : outDeg ≤ canonPackDeg4 m) (hi_bd : inDeg ≤ canonPackDeg4 m)
    (hpairs_g : ∀ pr ∈ pairs, pr.1 < numG)
    (hcd_lt : ∀ g < numG, wm (gcP + g) < 2 * numG)
    (h8Gw : 8 * numG < 2 ^ w)
    (hvr300 : 300 ≤ vRow) (hvr_le : vRow + 4 < sitesP)
    (ha300 : 300 ≤ aTblP) (ha_le : aTblP + 3 * (2 * numG) ≤ sitesP)
    (hgc300 : 300 ≤ gcP) (hgc_le : gcP + numG ≤ vhP)
    (hvh_u : vhP + 9 * numV = uRelP)
    (hu_w : uRelP + 2 * numG = wRelP) (hw_p : wRelP + 2 * numG = poolP)
    (hp_cur : poolP ≤ hpCur)
    (hpP_le : hpCur + 2 * pairs.length ≤ sitesP)
    (hout_rg : hpCur ≤ outP ∧ outP + outL.length ≤ sitesP)
    (hin_rg : hpCur ≤ inP ∧ inP + inL.length ≤ sitesP)
    (hsites_bd : sitesP ≤ hpCur + 18 * pairs.length)
    (hend : hpCur + packPlanPerVertHeap m < 2 ^ w)
    (hI : wm dvI = k) (hRow : wm 253 = vRow)
    (h243 : wm 243 = hpCur) (h244 : wm 244 = pairs.length)
    (h245 : wm 245 = outP) (h246 : wm 246 = outL.length)
    (h247 : wm 247 = inP) (h248 : wm 248 = inL.length)
    (h249 : wm 249 = uw) (hHp : wm dvHeap = sitesP)
    (hGC : wm packPlanRGamToCd = gcP) (hVH : wm packPlanRVertHdr = vhP)
    (hUR : wm packPlanRURel = uRelP) (hWR : wm packPlanRWRel = wRelP)
    (hAT : wm packPlanRATbl = aTblP)
    (hPM : PackPlanPairsMem wm hpCur (pairs.map fun pr => (pr.1, pr.2.val)))
    (hOutM : ∀ (j : ℕ) (hj : j < outL.length), wm (outP + j) = outL[j]'hj)
    (hInM : ∀ (j : ℕ) (hj : j < inL.length), wm (inP + j) = inL[j]'hj)
    (hmOD : wm vRow = outDeg) (hmOP : wm (vRow + 3) = outSlotP)
    (hmID : wm (vRow + 1) = inDeg) (hmIP : wm (vRow + 4) = inSlotP)
    (hOS : 0 < outDeg → 300 ≤ outSlotP ∧ outSlotP + 2 * outDeg ≤ sitesP ∧
      ∀ j < outDeg, wm (outSlotP + 2 * j) < 2 * numG)
    (hIS : 0 < inDeg → 300 ≤ inSlotP ∧ inSlotP + 2 * inDeg ≤ sitesP ∧
      ∀ j < inDeg, wm (inSlotP + 2 * j) < 2 * numG) :
    let cl4T : List ℕ := [49, 80, 81, 88, 89, 90, 91, 92, 93, 94, 95, 250, 251, 252, 254, 255]
    let row := vhP + 9 * k
    let tail := mSeqList
      [ packPlanHEmitSiteRows,
        packPlanHEmitSlotMap 0 3 packPlanRURel 251,
        packPlanHEmitSlotMap 1 4 packPlanRWRel 252,
        hAssign 95 (eAdd (eV packPlanRVertHdr) (eMul (eV dvI) (eC 9))),
        packPlanHWriteItems 95
          [.inr 246, .inr 245, .inr 248, .inr 247, .inr 249, .inr 244, .inr 250, .inr 251,
           .inr 252] ]
    packPlanRuns w R A u Dc tail wm om
      (packPlanSiteRowsCost m w + (packPlanSlotMapCost m w + (packPlanSlotMapCost m w +
        ((66 * w + 210) + 200 * 9))))
      (fun w' => ∃ hpNext, w' dvHeap = hpNext ∧ sitesP ≤ hpNext ∧
        hpNext ≤ hpCur + packPlanPerVertHeap m ∧
        PplVertRaw w' row hpCur hpNext outL inL uw pairs
          (fun i => ppl_demOptOf wm gcP uRelP wRelP aTblP (pairs[i.val]'i.isLt))
          outDeg inDeg
          (fun j => wm (uRelP + wm (outSlotP + 2 * j.val)))
          (fun j => wm (wRelP + wm (inSlotP + 2 * j.val))) ∧
        (∀ x, 300 ≤ x → (x < row ∨ row + 9 ≤ x) → (x < sitesP ∨ hpNext ≤ x) → w' x = wm x) ∧
        packPlanFr cl4T vhP hpNext wm w') := by
  intro cl4T row tail
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have hvh300 : 300 ≤ vhP := le_trans hgc300 (le_trans (Nat.le_add_right _ _) hgc_le)
  have hu300 : 300 ≤ uRelP := by omega
  have hw300 : 300 ≤ wRelP := by omega
  have hcur300 : 300 ≤ hpCur := by omega
  have hs300 : 300 ≤ sitesP := by omega
  have hrow_u : row + 9 ≤ uRelP := by dsimp only [row]; omega
  have hrow_cur : row + 9 ≤ hpCur := by omega
  have hrow300 : 300 ≤ row := by dsimp only [row]; omega
  have hbud : sitesP + 58 * pairs.length + 2 * outDeg + 2 * inDeg ≤
      hpCur + packPlanPerVertHeap m := by
    unfold packPlanPerVertHeap; omega
  have hbud_w : sitesP + 58 * pairs.length + 2 * outDeg + 2 * inDeg < 2 ^ w :=
    lt_of_le_of_lt hbud hend
  have hvrw : vRow + 4 < 2 ^ w := lt_trans hvr_le (by omega)
  dsimp only [tail, mSeqList]
  refine packPlan_seq hw1_le hwm
    (ppl_emitSiteRows hw hwm pairs hlen_bd hpairs_g hcd_lt h8Gw ha300 ha_le
      hgc300 (by omega) hu300 (by omega) hw300 (by omega) hcur300 hpP_le (by omega)
      h243 h244 hHp hGC hUR hWR hAT hPM)
    fun w8 hw8 ⟨hp8, v250, hHp8, h8_lo, h8_hi, hSR8, f8⟩ => ?_
  have hpre8 : ∀ x, 300 ≤ x → x < sitesP → w8 x = wm x := fun x hx hlt =>
    packPlanFr_heap f8 rfl hx (Or.inl hlt)
  have hOS8 : 0 < outDeg → 300 ≤ outSlotP ∧ outSlotP + 2 * outDeg ≤ hp8 ∧
      ∀ j < outDeg, w8 (outSlotP + 2 * j) < 2 * numG := fun hpos => by
    obtain ⟨a, b, c⟩ := hOS hpos
    refine ⟨a, by omega, fun j hj => ?_⟩
    rw [hpre8 _ (by omega) (by omega)]; exact c j hj
  refine packPlan_seq hw1_le hw8
    (ppl_emitSlotMap hw hw8 0 3 packPlanRURel 251 (by decide) rfl (by decide) rfl (by decide)
      ho_bd hvr300 (by decide) (by decide) hvrw hu300 (by omega) (by omega)
      (ppl_keep_ge f8 hs300 (by decide) rfl hRow)
      (ppl_keep_ge f8 hs300 (by decide) rfl hUR) hHp8
      ((hpre8 _ hvr300 (by omega)).trans hmOD)
      ((hpre8 _ (by omega) (by omega)).trans hmOP) hOS8)
    fun w9 hw9 ⟨v251, hHp9, hOM9, f9⟩ => ?_
  let hp9 := hp8 + 2 * outDeg
  have h8_300 : 300 ≤ hp8 := by omega
  have h9_300 : 300 ≤ hp9 := by dsimp only [hp9]; omega
  have s89 : packPlanFr cl4T sitesP hp9 wm w9 :=
    packPlanFr_trans (packPlanFr_widen rfl le_rfl (Nat.le_add_right _ _) f8)
      (packPlanFr_widen rfl (by omega) le_rfl f9)
  have hpre9 : ∀ x, 300 ≤ x → x < sitesP → w9 x = wm x := fun x hx hlt =>
    packPlanFr_heap s89 rfl hx (Or.inl hlt)
  have hIS9 : 0 < inDeg → 300 ≤ inSlotP ∧ inSlotP + 2 * inDeg ≤ hp9 ∧
      ∀ j < inDeg, w9 (inSlotP + 2 * j) < 2 * numG := fun hpos => by
    obtain ⟨a, b, c⟩ := hIS hpos
    refine ⟨a, by dsimp only [hp9]; omega, fun j hj => ?_⟩
    rw [hpre9 _ (by omega) (by omega)]; exact c j hj
  refine packPlan_seq hw1_le hw9
    (ppl_emitSlotMap hw hw9 1 4 packPlanRWRel 252 (by decide) rfl (by decide) rfl (by decide)
      hi_bd hvr300 (by decide) (by decide) hvrw hw300 (by omega)
      (by omega)
      (ppl_keep_ge s89 hs300 (by decide) rfl hRow)
      (ppl_keep_ge s89 hs300 (by decide) rfl hWR) hHp9
      ((hpre9 _ (by omega) (by omega)).trans hmID)
      ((hpre9 _ (by omega) hvr_le).trans hmIP) hIS9)
    fun w10 hw10 ⟨v252, hHp10, hIM10, f10⟩ => ?_
  let hp10 := hp9 + 2 * inDeg
  have s810 : packPlanFr cl4T sitesP hp10 wm w10 :=
    packPlanFr_trans (packPlanFr_widen rfl le_rfl (Nat.le_add_right _ _) s89)
      (packPlanFr_widen rfl (by omega) le_rfl f10)
  have hrow_w : row + 9 < 2 ^ w := by omega
  refine packPlan_seq hw1_le hw10
    (packPlan_aAddMulC hw hw10 95 packPlanRVertHdr dvI 9 (by decide) (by decide)
      (ppl_keep_ge s810 hs300 (by decide) rfl hVH)
      (ppl_keep_ge s810 hs300 (by decide) rfl hI) (by decide)
      (by dsimp only [row] at hrow_w; omega))
    fun w11 hw11 ⟨v95, f11⟩ => ?_
  have s811 : packPlanFr cl4T sitesP hp10 wm w11 := packPlan_fr_cons_reg s810 rfl f11
  let its : List (ℕ ⊕ ℕ) :=
    [.inr 246, .inr 245, .inr 248, .inr 247, .inr 249, .inr 244, .inr 250, .inr 251, .inr 252]
  have hok9 : ∀ it ∈ its, Sum.elim (· < 2 ^ w) (fun r => 32 ≤ r ∧ r < 300 ∧ r ≠ 95) it := by
    intro it hit; simp only [its, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [Sum.elim_inr]; decide)
  refine packPlan_mono le_rfl
    (packPlan_writeItems hw 95 (by decide) its hw11 hok9 v95 hrow300 hrow_w)
    fun w12 _ ⟨_, hg9, f12⟩ => ?_
  have hgi : ∀ i (hi : i < 9), w12 (row + i) = packPlanItemVal w11 (its[i]'hi) :=
    fun i hi => hg9 ⟨i, hi⟩
  have h12_10 : ∀ x, hpCur ≤ x → w12 x = w10 x := fun x hx =>
    (packPlanFr_heap f12 rfl (le_trans hcur300 hx) (Or.inr (le_trans hrow_cur hx))).trans
      (packPlan_keepH f11 (by decide) (le_trans hcur300 hx) rfl)
  have h12_0 : ∀ x, hpCur ≤ x → x < sitesP → w12 x = wm x := fun x hx1 hx2 =>
    (h12_10 x hx1).trans (packPlanFr_heap s810 rfl (by omega) (Or.inl hx2))
  have h12_8 : ∀ x, sitesP ≤ x → x < hp8 → w12 x = w8 x := fun x hx1 hx2 =>
    (h12_10 x (by omega)).trans
      ((packPlanFr_heap f10 rfl (by omega) (Or.inl (by omega))).trans
        (packPlanFr_heap f9 rfl (by omega) (Or.inl hx2)))
  have h12_9 : ∀ x, hp8 ≤ x → x < hp9 → w12 x = w9 x := fun x hx1 hx2 =>
    (h12_10 x (by omega)).trans (packPlanFr_heap f10 rfl (by omega) (Or.inl hx2))
  have r0 : w12 row = outL.length :=
    (hgi 0 (by decide)).trans (ppl_keep_ge s811 hs300 (by decide) rfl h246)
  have r1 : w12 (row + 1) = outP :=
    (hgi 1 (by decide)).trans (ppl_keep_ge s811 hs300 (by decide) rfl h245)
  have r2 : w12 (row + 2) = inL.length :=
    (hgi 2 (by decide)).trans (ppl_keep_ge s811 hs300 (by decide) rfl h248)
  have r3 : w12 (row + 3) = inP :=
    (hgi 3 (by decide)).trans (ppl_keep_ge s811 hs300 (by decide) rfl h247)
  have r4 : w12 (row + 4) = uw :=
    (hgi 4 (by decide)).trans (ppl_keep_ge s811 hs300 (by decide) rfl h249)
  have r5 : w12 (row + 5) = pairs.length :=
    (hgi 5 (by decide)).trans (ppl_keep_ge s811 hs300 (by decide) rfl h244)
  have r6 : w12 (row + 6) = sitesP :=
    (hgi 6 (by decide)).trans (packPlan_keep f11 (by decide) (by decide)
      (ppl_keep_ge f10 h9_300 (by decide) rfl (ppl_keep_ge f9 h8_300 (by decide) rfl v250)))
  have r7 : w12 (row + 7) = hp8 :=
    (hgi 7 (by decide)).trans (packPlan_keep f11 (by decide) (by decide)
      (ppl_keep_ge f10 h9_300 (by decide) rfl v251))
  have r8 : w12 (row + 8) = hp9 :=
    (hgi 8 (by decide)).trans (packPlan_keep f11 (by decide) (by decide) v252)
  have hs_10 : sitesP ≤ hp10 := by dsimp only [hp10, hp9]; omega
  have h10_bd : hp10 ≤ hpCur + packPlanPerVertHeap m := by dsimp only [hp10, hp9]; omega
  refine ⟨hp10, ppl_keep_ge f12 hrow300 (by decide) rfl
      (packPlan_keep f11 (by decide) (by decide) hHp10),
    hs_10, h10_bd, ?_, ?_, ?_⟩
  · refine ⟨r0, by rw [r1]; exact hout_rg.1, by rw [r1]; omega,
      fun j hj => by rw [r1]; exact (h12_0 _ (by omega) (by omega)).trans (hOutM j hj),
      r2, by rw [r3]; exact hin_rg.1, by rw [r3]; omega,
      fun j hj => by rw [r3]; exact (h12_0 _ (by omega) (by omega)).trans (hInM j hj),
      r4, r5, by rw [r6]; omega, by rw [r6]; dsimp only [hp10, hp9]; omega,
      fun i => by
        rw [r6]; have hi := i.isLt
        exact ppl_siteRowRaw_frame (by omega) (by dsimp only [hp10, hp9]; omega)
          (hSR8 i.val hi) (fun x hx1 hx2 => h12_8 x (by omega) (by omega))
          (fun x hx1 hx2 => h12_8 x (by omega) hx2),
      by rw [r7]; omega, by rw [r7]; dsimp only [hp10, hp9]; omega,
      fun j => by
        rw [r7]; have hj := j.isLt
        obtain ⟨oa, ob, oc⟩ := hOS (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)
        have h1 := (hOM9 j.val hj).1; have h2 := (hOM9 j.val hj).2
        have hlt := oc j.val hj
        rw [hpre8 (outSlotP + 2 * j.val) (by omega) (by omega),
          hpre8 (uRelP + wm (outSlotP + 2 * j.val)) (by omega) (by omega)] at h2
        exact ⟨(h12_9 _ (by omega) (by dsimp only [hp9]; omega)).trans h1,
          (h12_9 _ (by omega) (by dsimp only [hp9]; omega)).trans h2⟩,
      by rw [r8]; dsimp only [hp9]; omega, by rw [r8],
      fun j => by
        rw [r8]; have hj := j.isLt
        obtain ⟨ia, ib, ic⟩ := hIS (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)
        have h1 := (hIM10 j.val hj).1; have h2 := (hIM10 j.val hj).2
        have hlt := ic j.val hj
        rw [hpre9 (inSlotP + 2 * j.val) (by omega) (by omega),
          hpre9 (wRelP + wm (inSlotP + 2 * j.val)) (by omega) (by omega)] at h2
        exact ⟨(h12_10 _ (by dsimp only [hp9]; omega)).trans h1,
          (h12_10 _ (by dsimp only [hp9]; omega)).trans h2⟩⟩
  · intro x hx hr hs
    exact (packPlanFr_heap f12 rfl hx hr).trans (packPlanFr_heap s811 rfl hx hs)
  · exact packPlanFr_trans
      (packPlanFr_widen rfl (by omega) le_rfl s811)
      (packPlanFr_widen rfl (Nat.le_add_right _ _)
        (le_trans hrow_cur (le_trans (le_trans (Nat.le_add_right _ _) hpP_le) hs_10)) f12)

/-- Pure `FGMem` + `PackPlanPieceMem` extraction for one vertex `pIdx` (abstract `P`). -/
private lemma ppl_p4_fg_facts {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {hd_pos : 0 < cf.G.d} {P : LanePackSetup cf.G}
    {pt : PackPlanPtrs} {hpLo fgPtr vTblP aTblP : ℕ}
    (h300 : 300 ≤ hpLo)
    (hGEq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) =
      packPlanNumG pt.nX pt.Lp pt.m)
    (hPM : PackPlanPieceMem wm pt cf b hd_pos P (packPlanNumG pt.nX pt.Lp pt.m))
    (hFG :
      let S := packDummy b
      let cV1 := packPhase1PosEquiv P cf.eX
      let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1
        P.phase1Map
      FGMem wm fgPtr (canonPackS4 P S) cV1 (packPhase3ArcEquiv P S cf.eX cA1) hpLo pt.hp0)
    (hvEq : wm (fgPtr + 2) = vTblP) (haEq : wm (fgPtr + 3) = aTblP)
    (pIdx : Fin (cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2))) :
    let S := packDummy b
    let S4 := canonPackS4 P S
    let p := packPhase1PosEquiv P cf.eX pIdx
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos)
      (packPhase1PosEquiv P cf.eX) P.phase1Map
    let cA3 := packPhase3ArcEquiv P S cf.eX cA1
    let nG := packPlanNumG pt.nX pt.Lp pt.m
    let vRow := vTblP + 5 * pIdx.val
    let outSP := wm (vRow + 3)
    let inSP := wm (vRow + 4)
    300 ≤ vRow ∧ vRow + 4 < pt.hp0 ∧
    300 ≤ aTblP ∧ aTblP + 3 * (2 * nG) ≤ pt.hp0 ∧
    (∀ g < nG, wm (pt.gamToCd + g) < 2 * nG) ∧
    (∀ γ : P.Piece,
      (cA3.symm (canonPackArcOf P S γ 0)).val = ((packPieceEquiv P cf.eX).symm γ).val ∧
      wm (pt.gamToCd + ((packPieceEquiv P cf.eX).symm γ).val) =
        (cA3.symm (canonPackArcOf P S γ 1)).val) ∧
    (∀ (γ : P.Piece) (i : Fin 2),
      wm (aTblP + 3 * (cA3.symm (canonPackArcOf P S γ i)).val + 2) = canonPieceDem P S γ i) ∧
    wm vRow = S4.outDeg p ∧ wm (vRow + 1) = S4.inDeg p ∧ wm (vRow + 2) = S4.nBits p ∧
    (0 < S4.outDeg p → 300 ≤ outSP ∧ outSP + 2 * S4.outDeg p ≤ pt.hp0 ∧
      (∀ j < S4.outDeg p, wm (outSP + 2 * j) < 2 * nG) ∧
      (∀ j : Fin (S4.outDeg p), wm (outSP + 2 * j.val) = (cA3.symm (S4.outSlots p j).1).val)) ∧
    (0 < S4.inDeg p → 300 ≤ inSP ∧ inSP + 2 * S4.inDeg p ≤ pt.hp0 ∧
      (∀ j < S4.inDeg p, wm (inSP + 2 * j) < 2 * nG) ∧
      (∀ j : Fin (S4.inDeg p), wm (inSP + 2 * j.val) = (cA3.symm (S4.inSlots p j).1).val)) := by
  intro S S4 p cA1 cA3 nG vRow outSP inSP
  let cΓ := packPieceEquiv P cf.eX
  let cNTT := packNonTTEquiv P S cA1
  have hnttLen := packPlan_nonTTList_length cf b hd_pos P
  have hA3Eq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) +
      (packNonTTList P S cA1).length = 2 * nG := by
    rw [hnttLen, hGEq, two_mul]
  rcases hFG with ⟨_, _, hfgLo, hfg4, hvEnd, haEnd, hfV, hfA⟩
  rw [hvEq] at hfg4 hvEnd
  rw [haEq] at hvEnd haEnd
  have hv300 : 300 ≤ vTblP :=
    le_trans h300 (le_trans hfgLo (le_trans (Nat.le_add_right _ 4) hfg4))
  have ha300 : 300 ≤ aTblP := le_trans hv300 (le_trans (Nat.le_add_right _ _) hvEnd)
  have hvr_lt : vRow + 4 < pt.hp0 :=
    lt_of_lt_of_le (by
      dsimp only [vRow]; rw [Nat.add_assoc]
      exact Nat.add_lt_add_left (packPlan_mul5_add4_lt pIdx.isLt) vTblP)
      (le_trans hvEnd (le_trans (Nat.le_add_right _ _) haEnd))
  have ha_le : aTblP + 3 * (2 * nG) ≤ pt.hp0 := by rw [← hA3Eq]; exact haEnd
  have hcd_lt : ∀ g < nG, wm (pt.gamToCd + g) < 2 * nG := fun g hg => by
    let γ : Fin _ := ⟨g, hg.trans_eq hGEq.symm⟩
    have hm := (hPM γ hg).2.2.1
    change wm (pt.gamToCd + g) = _ at hm
    have hm' := hm.trans (congrArg (· + _) hGEq)
    rw [hm', two_mul]
    exact Nat.add_lt_add_left ((Fin.isLt _).trans_eq (hnttLen.trans hGEq)) nG
  have hgc_eq : ∀ γ : P.Piece,
      (cA3.symm (canonPackArcOf P S γ 0)).val = (cΓ.symm γ).val ∧
      wm (pt.gamToCd + (cΓ.symm γ).val) = (cA3.symm (canonPackArcOf P S γ 1)).val := fun γ => by
    refine ⟨padZeroArcEquiv_symm_inl cΓ cNTT γ, ?_⟩
    have hm := (hPM (cΓ.symm γ) ((Fin.isLt _).trans_eq hGEq)).2.2.1
    dsimp only at hm; rw [cΓ.apply_symm_apply] at hm
    exact hm.trans (padZeroArcEquiv_symm_inr cΓ cNTT (canonCdSub P S γ)).symm
  have hwd_eq : ∀ (γ : P.Piece) (i : Fin 2),
      wm (aTblP + 3 * (cA3.symm (canonPackArcOf P S γ i)).val + 2) =
        canonPieceDem P S γ i := fun γ i => by
    have har := (hfA (cA3.symm (canonPackArcOf P S γ i))).2.2
    dsimp only at har
    rw [haEq] at har
    exact har.trans (congrArg (P.phase3b S).b (cA3.apply_symm_apply _))
  have hfv := hfV pIdx
  dsimp only at hfv; rw [hvEq] at hfv
  rcases hfv with ⟨hOD, hID, hNB, hOS, hIS⟩
  refine ⟨le_trans hv300 (Nat.le_add_right _ _), hvr_lt, ha300, ha_le, hcd_lt,
    hgc_eq, hwd_eq, hOD, hID, hNB, fun hpos => ?_, fun hpos => ?_⟩
  · obtain ⟨lo, hi, he⟩ := hOS hpos
    exact ⟨le_trans h300 lo, hi,
      fun j hj => by rw [(he ⟨j, hj⟩).1]; exact (Fin.isLt _).trans_eq hA3Eq,
      fun j => (he j).1⟩
  · obtain ⟨lo, hi, he⟩ := hIS hpos
    exact ⟨le_trans h300 lo, hi,
      fun j hj => by rw [(he ⟨j, hj⟩).1]; exact (Fin.isLt _).trans_eq hA3Eq,
      fun j => (he j).1⟩

private lemma ppl_p4_pt_ord (pt : PackPlanPtrs) {w : ℕ} (h300 : 300 ≤ pt.hp0)
    (hEnd : pt.hp0 + packPlanHeapSz pt.nX pt.Lp pt.m < 2 ^ w) :
    pt.hp0 ≤ pt.gamToCd ∧ 300 ≤ pt.gamToCd ∧
    pt.gamToCd + packPlanNumG pt.nX pt.Lp pt.m = pt.vertHdr ∧
    pt.vertHdr + 9 * packPlanNumV pt.nX pt.Lp pt.m = pt.uRel ∧
    pt.uRel + 2 * packPlanNumG pt.nX pt.Lp pt.m = pt.wRel ∧
    pt.wRel + 2 * packPlanNumG pt.nX pt.Lp pt.m = pt.pool ∧
    300 ≤ pt.vertHdr ∧ 300 ≤ pt.uRel ∧ 300 ≤ pt.wRel ∧ 300 ≤ pt.pool ∧
    pt.pool + packPlanNumV pt.nX pt.Lp pt.m * packPlanPerVertHeap pt.m < 2 ^ w ∧
    8 * packPlanNumG pt.nX pt.Lp pt.m < 2 ^ w := by
  have ho := packPlan_pt_p4_ord pt h300 hEnd
  exact ⟨by omega, by omega, ho.2.2.2.2.2.1, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.1,
    ho.2.2.2.2.2.2.2.2.1, by omega, by omega, by omega, by omega,
    ho.2.2.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma ppl_p4_head_bud {hpCur nS oL iL m W : ℕ}
    (hn : nS ≤ canonPackSitesBound m) (ho : oL ≤ 8 * nS) (hi : iL ≤ 8 * nS)
    (hend : hpCur + packPlanPerVertHeap m < W) :
    hpCur + 2 * canonPackSitesBound m < W ∧
    hpCur + 2 * nS + 8 * nS < W ∧
    hpCur + 2 * nS + oL + 8 * nS < W ∧
    hpCur + 2 * nS + oL + iL ≤ hpCur + 18 * nS := by
  unfold packPlanPerVertHeap at hend
  exact ⟨by omega, by omega, by omega, by omega⟩

private def ppl_cl4B : List ℕ :=
  [49, 80, 81, 82, 83, 88, 89, 90, 91, 92, 93, 94, 95,
   243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257]

private lemma ppl_demOpt_eq {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (S : LaneState G) (aIdx : (P.phase3b S).Arc → ℕ)
    (w7 : ℕ → ℕ) (gcP uRelP wRelP aTblP : ℕ) (γ : P.Piece) (v₀ : Fin 6)
    (hg0 : aIdx (canonPackArcOf P S γ 0) = ((packPieceEquiv P eX).symm γ).val)
    (hg1 : w7 (gcP + ((packPieceEquiv P eX).symm γ).val) = aIdx (canonPackArcOf P S γ 1))
    (hwd : ∀ i : Fin 2, w7 (aTblP + 3 * aIdx (canonPackArcOf P S γ i) + 2) =
      canonPieceDem P S γ i) :
    ppl_demOptOf w7 gcP uRelP wRelP aTblP (((packPieceEquiv P eX).symm γ).val, v₀) =
      ppl_specDemOpt P S (fun e => w7 (uRelP + aIdx e)) (fun e => w7 (wRelP + aIdx e)) γ v₀ := by
  fin_cases v₀
  · dsimp only [ppl_demOptOf, ppl_specDemOpt]; rw [← hg0, hwd 0]
  · dsimp only [ppl_demOptOf, ppl_specDemOpt]; rw [← hg0, hwd 0]
  · dsimp only [ppl_demOptOf, ppl_specDemOpt]; rw [hg1, hwd 1]
  · dsimp only [ppl_demOptOf, ppl_specDemOpt]; rw [hg1, hwd 1]
  · rfl
  · rfl

private lemma ppl_raw_to_vertSpec {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (S : LaneState G) (p : P.Phase1Pos)
    (aIdx : (P.phase3b S).Arc → ℕ) {w7 w' : ℕ → ℕ}
    {gcP uRelP wRelP aTblP outSP inSP row lo hi : ℕ}
    (hgc : ∀ γ : P.Piece,
      aIdx (canonPackArcOf P S γ 0) = ((packPieceEquiv P eX).symm γ).val ∧
      w7 (gcP + ((packPieceEquiv P eX).symm γ).val) = aIdx (canonPackArcOf P S γ 1))
    (hwd : ∀ (γ : P.Piece) (i : Fin 2),
      w7 (aTblP + 3 * aIdx (canonPackArcOf P S γ i) + 2) = canonPieceDem P S γ i)
    (hOS : ∀ j : Fin ((canonPackS4 P S).outDeg p),
      w7 (outSP + 2 * j.val) = aIdx ((canonPackS4 P S).outSlots p j).1)
    (hIS : ∀ j : Fin ((canonPackS4 P S).inDeg p),
      w7 (inSP + 2 * j.val) = aIdx ((canonPackS4 P S).inSlots p j).1)
    (hu :
      let dU := canonPackDemU P S (canonPackS4 P S) p
      ∀ (t : ℕ) (ht : t < dU.length),
        w7 (uRelP + aIdx (canonPackArcOf P S (dU[t]'ht).1.1 (dU[t]'ht).1.2)) =
          ((dU.take t).map fun x => canonPieceDem P S x.1.1 x.1.2).sum)
    (hw :
      let S4 := canonPackS4 P S
      let dU := canonPackDemU P S S4 p
      let dW := canonPackDemW P S S4 p
      ∀ (t : ℕ) (ht : t < dW.length),
        w7 (wRelP + aIdx (canonPackArcOf P S (dW[t]'ht).1.1 (dW[t]'ht).1.2)) =
          (dU.map fun x => canonPieceDem P S x.1.1 x.1.2).sum +
            ((dW.take t).map fun x => canonPieceDem P S x.1.1 x.1.2).sum)
    (hraw :
      let S4 := canonPackS4 P S
      let pairs := ppl_sitePairs P eX S p
      let outL := pairs.flatMap fun pr => (packPlanSupOutEIdxs pr.2).map (fun x => pr.1 * 8 + x)
      let inL := pairs.flatMap fun pr => (packPlanSupInEIdxs pr.2).map (fun x => pr.1 * 8 + x)
      let uW := ((canonPackDemU P S S4 p).map fun x => canonPieceDem P S x.1.1 x.1.2).sum
      let wW := ((canonPackDemW P S S4 p).map fun x => canonPieceDem P S x.1.1 x.1.2).sum
      PplVertRaw w' row lo hi outL inL (uW + wW) pairs
        (fun i => ppl_demOptOf w7 gcP uRelP wRelP aTblP (pairs[i.val]'i.isLt))
        (S4.outDeg p) (S4.inDeg p)
        (fun j => w7 (uRelP + w7 (outSP + 2 * j.val)))
        (fun j => w7 (wRelP + w7 (inSP + 2 * j.val)))) :
    PplVertSpec P eX S w' row lo hi p := by
  let uFn : (P.phase3b S).Arc → ℕ := fun e => w7 (uRelP + aIdx e)
  let wFn : (P.phase3b S).Arc → ℕ := fun e => w7 (wRelP + aIdx e)
  let pairs := ppl_sitePairs P eX S p
  have hd : (fun i : Fin pairs.length =>
      ppl_demOptOf w7 gcP uRelP wRelP aTblP (pairs[i.val]'i.isLt)) =
      (fun i : Fin pairs.length =>
        let v := (canonPackSites P S (canonPackS4 P S) p)[i.val]'(
          i.isLt.trans_eq (ppl_sitePairs_len P eX S p))
        ppl_specDemOpt P S uFn wFn v.1.1 v.1.2) := by
    funext i
    simp only [pairs, ppl_sitePairs, List.getElem_map]
    exact ppl_demOpt_eq P eX S aIdx w7 gcP uRelP wRelP aTblP _ _
      (hgc _).1 (hgc _).2 (hwd _)
  have ho : (fun j : Fin ((canonPackS4 P S).outDeg p) =>
      w7 (uRelP + w7 (outSP + 2 * j.val))) =
      (fun j => uFn ((canonPackS4 P S).outSlots p j).1) := by
    funext j; dsimp only [uFn]; rw [hOS j]
  have hi : (fun j : Fin ((canonPackS4 P S).inDeg p) =>
      w7 (wRelP + w7 (inSP + 2 * j.val))) =
      (fun j => wFn ((canonPackS4 P S).inSlots p j).1) := by
    funext j; dsimp only [wFn]; rw [hIS j]
  dsimp only at hraw
  rw [hd, ho, hi] at hraw
  exact ⟨uFn, wFn, hu, hw, hraw⟩

private def ppl_sixDemSrc : Fin 2 → Fin 6 := ![0, 2]
private def ppl_sixDemDst : Fin 2 → Fin 6 := ![1, 3]

private lemma ppl_demInc_U_eq {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (S4 : CanonSlots (P.phase3b S).shape) (p : P.Phase1Pos) :
    let d1 := ppl_demInc P S p ppl_sixDemSrc (canonPackSites P S S4 p)
    let d2 := canonPackDemU P S S4 p
    (d1.map fun x => canonPieceDem P S x.1.1 x.1.2).sum =
      (d2.map fun x => canonPieceDem P S x.1.1 x.1.2).sum ∧
    (∀ (g : (P.phase3b S).Arc → ℕ) (acc : ℕ),
      (∀ (t : ℕ) (ht : t < d1.length),
        g (canonPackArcOf P S (d1[t]'ht).1.1 (d1[t]'ht).1.2) =
          acc + ((d1.take t).map fun x => canonPieceDem P S x.1.1 x.1.2).sum) →
      (∀ (t : ℕ) (ht : t < d2.length),
        g (canonPackArcOf P S (d2[t]'ht).1.1 (d2[t]'ht).1.2) =
          acc + ((d2.take t).map fun x => canonPieceDem P S x.1.1 x.1.2).sum)) :=
  ⟨rfl, fun _ _ h => h⟩

private lemma ppl_demInc_W_eq {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (S4 : CanonSlots (P.phase3b S).shape) (p : P.Phase1Pos) :
    let d1 := ppl_demInc P S p ppl_sixDemDst (canonPackSites P S S4 p)
    let d2 := canonPackDemW P S S4 p
    (d1.map fun x => canonPieceDem P S x.1.1 x.1.2).sum =
      (d2.map fun x => canonPieceDem P S x.1.1 x.1.2).sum ∧
    (∀ (g : (P.phase3b S).Arc → ℕ) (acc : ℕ),
      (∀ (t : ℕ) (ht : t < d1.length),
        g (canonPackArcOf P S (d1[t]'ht).1.1 (d1[t]'ht).1.2) =
          acc + ((d1.take t).map fun x => canonPieceDem P S x.1.1 x.1.2).sum) →
      (∀ (t : ℕ) (ht : t < d2.length),
        g (canonPackArcOf P S (d2[t]'ht).1.1 (d2[t]'ht).1.2) =
          acc + ((d2.take t).map fun x => canonPieceDem P S x.1.1 x.1.2).sum)) :=
  ⟨rfl, fun _ _ h => h⟩

private lemma ppl_fg_nBits_lt {w : ℕ} {wm : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {sh : FGShape} {S : CanonSlots sh} {nV nA : ℕ}
    {cV : Fin nV ≃ sh.Pos} {cA : Fin nA ≃ sh.Arc} {fgPtr hpLo hp0 : ℕ}
    (hFG : FGMem wm fgPtr S cV cA hpLo hp0) (i : Fin nV) :
    S.nBits (cV i) < 2 ^ w :=
  (hFG.2.2.2.2.2.2.1 i).2.2.1.symm.trans_lt (hwm _)

private lemma ppl_pairs_cast {wm : ℕ → ℕ} {base : ℕ} {l1 l2 : List (ℕ × ℕ)}
    (h : l1 = l2) (hm : PackPlanPairsMem wm base l1) : PackPlanPairsMem wm base l2 := by
  subst h; exact hm

private lemma ppl_249_sub_hwork :
    packPlanSubB [249] (dvHeap :: packPlanWorkClobs) = true := rfl
private lemma ppl_clS_sub_hwork :
    packPlanSubB [80, 81, 88, 89, 90, 91, 95, 249] (dvHeap :: packPlanWorkClobs) = true := rfl
private lemma ppl_clS_sub_cl4B :
    packPlanSubB [80, 81, 88, 89, 90, 91, 95, 249] ppl_cl4B = true := rfl
private lemma ppl_cl4T_sub_cl4B :
    packPlanSubB [49, 80, 81, 88, 89, 90, 91, 92, 93, 94, 95, 250, 251, 252, 254, 255]
      ppl_cl4B = true := rfl
private lemma ppl_clS_lt300 :
    packPlanAllLt300B [80, 81, 88, 89, 90, 91, 95, 249] = true := rfl

/-- Steps 8–12 of `packPlanHPhase4Body` lifted to `PplVertSpec` (abstract `P` and `pt`). -/
private lemma ppl_phase4_afterScan {w R A u : ℕ} {Dc : ℕ → ℕ} {w6 w7 om : ℕ → ℕ}
    (hw : 9 ≤ w) (hw7 : ∀ a, w7 a < 2 ^ w) (pt : PackPlanPtrs)
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {hd_pos : 0 < cf.G.d} {P : LanePackSetup cf.G}
    {hpLo graphP colP phiP fgPtr vTblP aTblP slotInvP hpCur outP inP sitesP : ℕ}
    (h300 : 300 ≤ hpLo) (hlo : hpLo ≤ pt.hp0)
    (hEnd : pt.hp0 + packPlanHeapSz pt.nX pt.Lp pt.m < 2 ^ w)
    (hGEq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) =
      packPlanNumG pt.nX pt.Lp pt.m)
    (hVEq : cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2) =
      packPlanNumV pt.nX pt.Lp pt.m)
    (hEnv7 : PackPlanEnv w7 pt graphP colP phiP fgPtr vTblP aTblP slotInvP)
    (hPMp7 : PackPlanPieceMem w7 pt cf b hd_pos P (packPlanNumG pt.nX pt.Lp pt.m))
    (hFG7 :
      let S := packDummy b
      let cV1 := packPhase1PosEquiv P cf.eX
      let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1
        P.phase1Map
      FGMem w7 fgPtr (canonPackS4 P S) cV1 (packPhase3ArcEquiv P S cf.eX cA1) hpLo pt.hp0)
    (hvEq7 : w7 (fgPtr + 2) = vTblP) (haEq7 : w7 (fgPtr + 3) = aTblP)
    (pIdx : Fin (cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)))
    (hp_cur : pt.pool ≤ hpCur) (hend : hpCur + packPlanPerVertHeap pt.m < 2 ^ w)
    (hI : w7 dvI = pIdx.val) (hRow : w7 253 = vTblP + 5 * pIdx.val)
    (h243 : w7 243 = hpCur) (h245 : w7 245 = outP) (h247 : w7 247 = inP)
    (hHp : w7 dvHeap = sitesP)
    (h76_u : ∀ x, pt.uRel ≤ x → x < pt.wRel → w7 x = w6 x)
    (hdata :
      let S := packDummy b
      let S4 := canonPackS4 P S
      let p := packPhase1PosEquiv P cf.eX pIdx
      let pairs := ppl_sitePairs P cf.eX S p
      let outL := pairs.flatMap fun pr => (packPlanSupOutEIdxs pr.2).map (fun x => pr.1 * 8 + x)
      let inL := pairs.flatMap fun pr => (packPlanSupInEIdxs pr.2).map (fun x => pr.1 * 8 + x)
      let uW := ((canonPackDemU P S S4 p).map fun x => canonPieceDem P S x.1.1 x.1.2).sum
      let wW := ((canonPackDemW P S S4 p).map fun x => canonPieceDem P S x.1.1 x.1.2).sum
      let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos)
        (packPhase1PosEquiv P cf.eX) P.phase1Map
      let cA3 := packPhase3ArcEquiv P S cf.eX cA1
      let d1U := ppl_demInc P S p ppl_sixDemSrc (canonPackSites P S S4 p)
      let d1W := ppl_demInc P S p ppl_sixDemDst (canonPackSites P S S4 p)
      pairs.length ≤ canonPackSitesBound pt.m ∧
      S4.outDeg p ≤ canonPackDeg4 pt.m ∧ S4.inDeg p ≤ canonPackDeg4 pt.m ∧
      w7 244 = pairs.length ∧ w7 246 = outL.length ∧ w7 248 = inL.length ∧
      w7 249 = uW + wW ∧
      hpCur + 2 * pairs.length ≤ sitesP ∧
      hpCur ≤ outP ∧ outP + outL.length ≤ sitesP ∧
      hpCur ≤ inP ∧ inP + inL.length ≤ sitesP ∧
      sitesP ≤ hpCur + 18 * pairs.length ∧
      PackPlanPairsMem w7 hpCur (pairs.map fun pr => (pr.1, pr.2.val)) ∧
      (∀ (j : ℕ) (hj : j < outL.length), w7 (outP + j) = outL[j]'hj) ∧
      (∀ (j : ℕ) (hj : j < inL.length), w7 (inP + j) = inL[j]'hj) ∧
      (∀ (t : ℕ) (ht : t < d1U.length),
        w6 (pt.uRel + (cA3.symm (canonPackArcOf P S (d1U[t]'ht).1.1 (d1U[t]'ht).1.2)).val) =
          0 + ((d1U.take t).map fun x => canonPieceDem P S x.1.1 x.1.2).sum) ∧
      (∀ (t : ℕ) (ht : t < d1W.length),
        w7 (pt.wRel + (cA3.symm (canonPackArcOf P S (d1W[t]'ht).1.1 (d1W[t]'ht).1.2)).val) =
          uW + ((d1W.take t).map fun x => canonPieceDem P S x.1.1 x.1.2).sum)) :
    let row := pt.vertHdr + 9 * pIdx.val
    let tail := mSeqList
      [ packPlanHEmitSiteRows,
        packPlanHEmitSlotMap 0 3 packPlanRURel 251,
        packPlanHEmitSlotMap 1 4 packPlanRWRel 252,
        hAssign 95 (eAdd (eV packPlanRVertHdr) (eMul (eV dvI) (eC 9))),
        packPlanHWriteItems 95
          [.inr 246, .inr 245, .inr 248, .inr 247, .inr 249, .inr 244, .inr 250, .inr 251,
           .inr 252] ]
    packPlanRuns w R A u Dc tail w7 om
      (packPlanSiteRowsCost pt.m w + (packPlanSlotMapCost pt.m w +
        (packPlanSlotMapCost pt.m w + ((66 * w + 210) + 200 * 9))))
      (fun w' => ∃ hpNext, w' dvHeap = hpNext ∧ sitesP ≤ hpNext ∧
        hpNext ≤ hpCur + packPlanPerVertHeap pt.m ∧
        PplVertSpec P cf.eX (packDummy b) w' row hpCur hpNext
          (packPhase1PosEquiv P cf.eX pIdx) ∧
        (∀ x, 300 ≤ x → (x < row ∨ row + 9 ≤ x) → (x < sitesP ∨ hpNext ≤ x) → w' x = w7 x) ∧
        packPlanFr ppl_cl4B pt.vertHdr hpNext w7 w') := by
  intro row tail
  let S := packDummy b
  let S4 := canonPackS4 P S
  let p := packPhase1PosEquiv P cf.eX pIdx
  let pairs := ppl_sitePairs P cf.eX S p
  let outL := pairs.flatMap fun pr => (packPlanSupOutEIdxs pr.2).map (fun x => pr.1 * 8 + x)
  let inL := pairs.flatMap fun pr => (packPlanSupInEIdxs pr.2).map (fun x => pr.1 * 8 + x)
  rcases hdata with ⟨hlen_bd, ho_bd, hi_bd, h244, h246, h248, h249, hpP_le,
    ho1, ho2, hi1, hi2, hs_bd, hPM7, hOut7, hIn7, hU6, hW7⟩
  obtain ⟨hhp_gc, hgc300, hgc_v, hvh_u, hu_w, hw_p, _, _, _, _, _, h8Gw⟩ :=
    ppl_p4_pt_ord pt (le_trans h300 hlo) hEnd
  obtain ⟨hvr300, hvr_hp0, ha300, ha_hp0, hcd_lt, hgc_eq, hwd_eq, hOD, hID, _, hOS, hIS⟩ :=
    ppl_p4_fg_facts h300 hGEq hPMp7 hFG7 hvEq7 haEq7 pIdx
  have hhp0_s : pt.hp0 ≤ sitesP :=
    le_trans hhp_gc (le_trans ((Nat.le_add_right _ _).trans_eq hgc_v)
      (le_trans ((Nat.le_add_right _ _).trans_eq hvh_u)
        (le_trans ((Nat.le_add_right _ _).trans_eq hu_w)
          (le_trans ((Nat.le_add_right _ _).trans_eq hw_p)
            (le_trans hp_cur (le_trans (Nat.le_add_right _ _) hpP_le))))))
  have hpairs_g : ∀ pr ∈ pairs, pr.1 < packPlanNumG pt.nX pt.Lp pt.m := fun pr hpr => by
    simp only [pairs, ppl_sitePairs, List.mem_map] at hpr
    obtain ⟨v, _, rfl⟩ := hpr; exact (Fin.isLt _).trans_eq hGEq
  refine packPlan_mono le_rfl
    (ppl_phase4_tail hw hw7 pairs outL inL (pIdx.isLt.trans_eq hVEq)
      hlen_bd ho_bd hi_bd hpairs_g hcd_lt h8Gw
      hvr300 (lt_of_lt_of_le hvr_hp0 hhp0_s) ha300 (le_trans ha_hp0 hhp0_s)
      hgc300 (le_of_eq hgc_v) hvh_u hu_w hw_p hp_cur hpP_le ⟨ho1, ho2⟩ ⟨hi1, hi2⟩ hs_bd hend
      hI hRow h243 h244 h245 h246 h247 h248 h249 hHp
      hEnv7.rGamToCd hEnv7.rVertHdr hEnv7.rURel hEnv7.rWRel hEnv7.rATbl
      hPM7 hOut7 hIn7 hOD rfl hID rfl
      (fun hpos => let ⟨a, b, c, _⟩ := hOS hpos; ⟨a, le_trans b hhp0_s, c⟩)
      (fun hpos => let ⟨a, b, c, _⟩ := hIS hpos; ⟨a, le_trans b hhp0_s, c⟩))
    fun w' _ ⟨hpNext, hHp', hs_le, hN_bd, hraw, hfx, fT⟩ => ?_
  let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos)
    (packPhase1PosEquiv P cf.eX) P.phase1Map
  let cA3 := packPhase3ArcEquiv P S cf.eX cA1
  have hnttLen := packPlan_nonTTList_length cf b hd_pos P
  have hA3Eq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) +
      (packNonTTList P S cA1).length = 2 * packPlanNumG pt.nX pt.Lp pt.m := by
    rw [hnttLen, hGEq, two_mul]
  have hU6' := (ppl_demInc_U_eq P S S4 p).2 (fun e => w6 (pt.uRel + (cA3.symm e).val)) 0 hU6
  have hW7' := (ppl_demInc_W_eq P S S4 p).2 (fun e => w7 (pt.wRel + (cA3.symm e).val)) _ hW7
  have huFn : ∀ (t : ℕ) (ht : t < (canonPackDemU P S S4 p).length),
      w7 (pt.uRel + (cA3.symm (canonPackArcOf P S ((canonPackDemU P S S4 p)[t]'ht).1.1
          ((canonPackDemU P S S4 p)[t]'ht).1.2)).val) =
        (((canonPackDemU P S S4 p).take t).map fun x => canonPieceDem P S x.1.1 x.1.2).sum :=
    fun t ht => by
      have hlt : (cA3.symm (canonPackArcOf P S ((canonPackDemU P S S4 p)[t]'ht).1.1
          ((canonPackDemU P S S4 p)[t]'ht).1.2)).val < 2 * packPlanNumG pt.nX pt.Lp pt.m :=
        (Fin.isLt _).trans_eq hA3Eq
      exact (h76_u _ (Nat.le_add_right _ _) ((Nat.add_lt_add_left hlt pt.uRel).trans_eq hu_w)).trans
        ((hU6' t ht).trans (Nat.zero_add _))
  have hspec := ppl_raw_to_vertSpec P cf.eX S p (fun e => (cA3.symm e).val)
    hgc_eq hwd_eq
    (fun j => (hOS (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)).2.2.2 j)
    (fun j => (hIS (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)).2.2.2 j)
    huFn hW7' hraw
  exact ⟨hpNext, hHp', hs_le, hN_bd, hspec, hfx,
    packPlanFr_widen ppl_cl4T_sub_cl4B le_rfl le_rfl fT⟩

/-- Correctness of steps 5–12 of `packPlanHPhase4Body` (`scanDem` u/w + `ppl_phase4_tail`). -/
private lemma ppl_phase4_scanTail {w R A u : ℕ} {Dc : ℕ → ℕ} {w4 om : ℕ → ℕ}
    (hw : 9 ≤ w) (hw4 : ∀ a, w4 a < 2 ^ w)
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {m Lp : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + Lp} {hd_pos : 0 < cf.G.d}
    {C₀ : ℝ} (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    {hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP hpCur outP inP sitesP : ℕ}
    (C4 : PackPlanP4Ctx w w4 cf b hd hL hd_pos hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP)
    (pIdx : Fin (cf.nX * lanePackJ (2 ^ m) * 2 ^ Lp +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ Lp * lanePackQ (2 ^ m) * 2)))
    (hp_cur : PackPlanPtrs.pool ⟨hp0, cf.nX, Lp, m⟩ ≤ hpCur)
    (hend : hpCur + packPlanPerVertHeap m < 2 ^ w)
    (hI : w4 dvI = pIdx.val) (hRow : w4 253 = vTblP + 5 * pIdx.val)
    (h243 : w4 243 = hpCur) (h245 : w4 245 = outP) (h247 : w4 247 = inP)
    (hHp : w4 dvHeap = sitesP)
    (hpre :
      let P := canonPackSetup cf.G hd hL cf.eX
      let S := packDummy b
      let p := packPhase1PosEquiv P cf.eX pIdx
      let pairs := ppl_sitePairs P cf.eX S p
      let outL := pairs.flatMap fun pr => (packPlanSupOutEIdxs pr.2).map (fun x => pr.1 * 8 + x)
      let inL := pairs.flatMap fun pr => (packPlanSupInEIdxs pr.2).map (fun x => pr.1 * 8 + x)
      w4 244 = pairs.length ∧ w4 246 = outL.length ∧ w4 248 = inL.length ∧
      hpCur + 2 * pairs.length ≤ sitesP ∧
      hpCur ≤ outP ∧ outP + outL.length ≤ sitesP ∧
      hpCur ≤ inP ∧ inP + inL.length ≤ sitesP ∧
      sitesP ≤ hpCur + 18 * pairs.length ∧
      PackPlanPairsMem w4 hpCur (pairs.map fun pr => (pr.1, pr.2.val)) ∧
      (∀ (j : ℕ) (hj : j < outL.length), w4 (outP + j) = outL[j]'hj) ∧
      (∀ (j : ℕ) (hj : j < inL.length), w4 (inP + j) = inL[j]'hj)) :
    let pt : PackPlanPtrs := ⟨hp0, cf.nX, Lp, m⟩
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let row := pt.vertHdr + 9 * pIdx.val
    let stmt := mSeqList
      [ hAssign 249 (eC 0),
        packPlanHScanDem 0 2 packPlanRURel,
        packPlanHScanDem 1 3 packPlanRWRel,
        packPlanHEmitSiteRows,
        packPlanHEmitSlotMap 0 3 packPlanRURel 251,
        packPlanHEmitSlotMap 1 4 packPlanRWRel 252,
        hAssign 95 (eAdd (eV packPlanRVertHdr) (eMul (eV dvI) (eC 9))),
        packPlanHWriteItems 95
          [.inr 246, .inr 245, .inr 248, .inr 247, .inr 249, .inr 244, .inr 250, .inr 251,
           .inr 252] ]
    packPlanRuns w R A u Dc stmt w4 om
      (50 + (packPlanScanDemCost m w + (packPlanScanDemCost m w +
        (packPlanSiteRowsCost m w + (packPlanSlotMapCost m w + (packPlanSlotMapCost m w +
          ((66 * w + 210) + 200 * 9)))))))
      (fun w' => ∃ hpNext, w' dvHeap = hpNext ∧ sitesP ≤ hpNext ∧
        hpNext ≤ hpCur + packPlanPerVertHeap m ∧
        PplVertSpec P cf.eX S w' row hpCur hpNext (packPhase1PosEquiv P cf.eX pIdx) ∧
        (∀ x, 300 ≤ x → (x < row ∨ row + 9 ≤ x) → (x < pt.uRel ∨ pt.pool ≤ x) →
          (x < sitesP ∨ hpNext ≤ x) → w' x = w4 x) ∧
        packPlanFr ppl_cl4B pt.vertHdr hpNext w4 w') := by
  intro pt P S row stmt
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  let S4 := canonPackS4 P S
  let p := packPhase1PosEquiv P cf.eX pIdx
  let pairs := ppl_sitePairs P cf.eX S p
  let outL := pairs.flatMap fun pr => (packPlanSupOutEIdxs pr.2).map (fun x => pr.1 * 8 + x)
  let inL := pairs.flatMap fun pr => (packPlanSupInEIdxs pr.2).map (fun x => pr.1 * 8 + x)
  rcases hpre with ⟨h244, h246, h248, hpP_le, ho1, ho2, hi1, hi2, hs_bd, hPM4, hOut4, hIn4⟩
  obtain ⟨_, _, _, _, hGEq, hVEq⟩ := packPlan_num_eqs cf hd hL
  obtain ⟨_, _, _, hvh_u, hu_w, hw_p, _, hu300, _, _, _, _⟩ :=
    ppl_p4_pt_ord pt (le_trans C4.h300 C4.hlo) C4.hEnd
  obtain ⟨ho_bd, hi_bd, hs_len_bd⟩ := packPlan_s4_deg_bounds P b
  have hp_len : pairs.length = (canonPackSites P S S4 p).length := ppl_sitePairs_len P cf.eX S p
  have hlen_bd : pairs.length ≤ canonPackSitesBound m := hp_len.trans_le (hs_len_bd p)
  have hbud0 := (ppl_p4_head_bud (oL := 0) (iL := 0) hlen_bd (Nat.zero_le _) (Nat.zero_le _) hend).1
  have hpP_w : hpCur + 2 * (canonPackSites P S S4 p).length < 2 ^ w :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hs_len_bd p)) hpCur) hbud0
  have hvh_u_le : pt.vertHdr ≤ pt.uRel := (Nat.le_add_right _ _).trans_eq hvh_u
  have hu_w_le : pt.uRel ≤ pt.wRel := (Nat.le_add_right _ _).trans_eq hu_w
  have hw_p_le : pt.wRel ≤ pt.pool := (Nat.le_add_right _ _).trans_eq hw_p
  have hu_cur : pt.uRel + 2 * packPlanNumG cf.nX Lp m ≤ hpCur :=
    (le_of_eq hu_w).trans (le_trans hw_p_le hp_cur)
  have hw_cur : pt.wRel + 2 * packPlanNumG cf.nX Lp m ≤ hpCur := (le_of_eq hw_p).trans hp_cur
  have hnb_w : S4.nBits p < 2 ^ w := ppl_fg_nBits_lt hw4 C4.fg pIdx
  let uW := ((canonPackDemU P S S4 p).map fun x => canonPieceDem P S x.1.1 x.1.2).sum
  let wW := ((canonPackDemW P S S4 p).map fun x => canonPieceDem P S x.1.1 x.1.2).sum
  have huw_w : uW + wW < 2 ^ w := (ppl_uw_list_eq P Rz S S4 p).2.2.trans_lt hnb_w
  have hdU_s := (ppl_demInc_U_eq P S S4 p).1
  have hdW_s := (ppl_demInc_W_eq P S S4 p).1
  have hneU : ppl_sixDemSrc 0 ≠ ppl_sixDemSrc 1 := by decide
  have hneW : ppl_sixDemDst 0 ≠ ppl_sixDemDst 1 := by decide
  have hcur300 : 300 ≤ hpCur := le_trans hu300 (le_trans (Nat.le_add_right _ _) hu_cur)
  dsimp only [stmt, mSeqList]
  refine packPlan_seq hw1_le hw4 (packPlan_aC hw hw4 249 0 (Nat.two_pow_pos w))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have s45 : packPlanFr [249] 0 0 w4 w5 := packPlanFr_of_reg rfl f5
  have C5 := C4.frame ppl_249_sub_hwork (Or.inl rfl) s45
  have hPM5 : PackPlanPairsMem w5 hpCur (packPlanSitePairList P cf.eX (canonPackSites P S S4 p)) :=
    ppl_pairs_cast (ppl_sitePairs_map P cf.eX S p)
      (packPlan_pairs_frame hPM4 fun x hx _ =>
        ppl_keepH_empty s45 rfl (le_trans hcur300 hx) rfl)
  refine packPlan_seq hw1_le hw5
    (ppl_scanDem hw hw5 C5 p ppl_sixDemSrc hneU packPlanRURel (by decide) rfl
      hvh_u_le hu_cur hpP_w
      (((Nat.zero_add _).trans hdU_s).trans_lt (lt_of_le_of_lt (Nat.le_add_right uW wW) huw_w))
      C5.env.rURel (packPlan_keep f5 (by decide) (by decide) h243)
      ((packPlan_keep f5 (by decide) (by decide) h244).trans hp_len) v5 hPM5)
    fun w6 hw6 ⟨v6, hU6, f6⟩ => ?_
  have v6' : w6 249 = uW := v6.trans ((Nat.zero_add _).trans hdU_s)
  have C6 := C5.frame ppl_clS_sub_hwork (Or.inr hvh_u_le) f6
  have hPM6 : PackPlanPairsMem w6 hpCur (packPlanSitePairList P cf.eX (canonPackSites P S S4 p)) :=
    packPlan_pairs_frame hPM5 fun x hx _ =>
      packPlanFr_heap f6 ppl_clS_lt300 (le_trans hcur300 hx) (Or.inr (le_trans hu_cur hx))
  refine packPlan_seq hw1_le hw6
    (ppl_scanDem hw hw6 C6 p ppl_sixDemDst hneW packPlanRWRel (by decide) rfl
      (le_trans hvh_u_le hu_w_le) hw_cur hpP_w ((congrArg (uW + ·) hdW_s).trans_lt huw_w)
      C6.env.rWRel (ppl_keep_ge f6 hu300 (by decide) rfl
        (packPlan_keep f5 (by decide) (by decide) h243))
      (ppl_keep_ge f6 hu300 (by decide) rfl
        ((packPlan_keep f5 (by decide) (by decide) h244).trans hp_len)) v6' hPM6)
    fun w7 hw7 ⟨v7, hW7, f7⟩ => ?_
  have v7' : w7 249 = uW + wW := v7.trans (congrArg (uW + ·) hdW_s)
  have s47 : packPlanFr [80, 81, 88, 89, 90, 91, 95, 249] pt.uRel pt.pool w4 w7 :=
    packPlanFr_trans (packPlanFr_widen_empty rfl s45)
      (packPlanFr_trans (packPlanFr_widen rfl le_rfl ((le_of_eq hu_w).trans hw_p_le) f6)
        (packPlanFr_widen rfl hu_w_le (le_of_eq hw_p) f7))
  have C7 := C4.frame ppl_clS_sub_hwork (Or.inr hvh_u_le) s47
  have h74_ge : ∀ x, hpCur ≤ x → w7 x = w4 x := fun x hx =>
    packPlanFr_heap s47 ppl_clS_lt300 (le_trans hcur300 hx) (Or.inr (le_trans hp_cur hx))
  refine packPlan_mono le_rfl
    (ppl_phase4_afterScan hw hw7 pt C7.h300 C7.hlo C7.hEnd hGEq hVEq
      C7.env C7.pm C7.fg C7.hvEq C7.haEq pIdx hp_cur hend
      (ppl_keep_ge s47 hu300 (by decide) rfl hI)
      (ppl_keep_ge s47 hu300 (by decide) rfl hRow)
      (ppl_keep_ge s47 hu300 (by decide) rfl h243)
      (ppl_keep_ge s47 hu300 (by decide) rfl h245)
      (ppl_keep_ge s47 hu300 (by decide) rfl h247)
      (ppl_keep_ge s47 hu300 (by decide) rfl hHp)
      (fun x hx1 hx2 => packPlanFr_heap f7 ppl_clS_lt300 (le_trans hu300 hx1) (Or.inl hx2))
      ⟨hlen_bd, ho_bd p, hi_bd p,
       ppl_keep_ge s47 hu300 (by decide) rfl h244,
       ppl_keep_ge s47 hu300 (by decide) rfl h246,
       ppl_keep_ge s47 hu300 (by decide) rfl h248,
       v7', hpP_le, ho1, ho2, hi1, hi2, hs_bd,
       packPlan_pairs_frame hPM4 fun x hx _ => h74_ge x hx,
       fun j hj => (h74_ge _ (le_trans ho1 (Nat.le_add_right _ _))).trans (hOut4 j hj),
       fun j hj => (h74_ge _ (le_trans hi1 (Nat.le_add_right _ _))).trans (hIn4 j hj),
       hU6, hW7⟩)
    fun w' _ ⟨hpNext, hHp', hs_le, hN_bd, hspec, hfx, fT⟩ => ?_
  have hpool_next : pt.pool ≤ hpNext :=
    le_trans hp_cur (le_trans (Nat.le_add_right _ _) (le_trans hpP_le hs_le))
  exact ⟨hpNext, hHp', hs_le, hN_bd, hspec,
    fun x hx hr hu hs => (hfx x hx hr hs).trans (packPlanFr_heap s47 ppl_clS_lt300 hx hu),
    packPlanFr_trans (packPlanFr_widen ppl_clS_sub_cl4B hvh_u_le hpool_next s47) fT⟩

/-- Correctness of one full iteration of `packPlanHPhase4Body`. -/
private lemma ppl_phase4_body {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {m Lp : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + Lp} {hd_pos : 0 < cf.G.d}
    {C₀ : ℝ} (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    {hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP hpCur : ℕ}
    (C : PackPlanP4Ctx w wm cf b hd hL hd_pos hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP)
    (pIdx : Fin (cf.nX * lanePackJ (2 ^ m) * 2 ^ Lp +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ Lp * lanePackQ (2 ^ m) * 2)))
    (hp_cur : PackPlanPtrs.pool ⟨hp0, cf.nX, Lp, m⟩ ≤ hpCur)
    (hend : hpCur + packPlanPerVertHeap m < 2 ^ w)
    (hI : wm dvI = pIdx.val) (hHp : wm dvHeap = hpCur) :
    let pt : PackPlanPtrs := ⟨hp0, cf.nX, Lp, m⟩
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let row := pt.vertHdr + 9 * pIdx.val
    packPlanRuns w R A u Dc (packPlanHPhase4Body m) wm om (packPlanPhase4BodyCost m w)
      (fun w' => ∃ hpNext, w' dvHeap = hpNext ∧ hpCur ≤ hpNext ∧
        hpNext ≤ hpCur + packPlanPerVertHeap m ∧
        PplVertSpec P cf.eX S w' row hpCur hpNext (packPhase1PosEquiv P cf.eX pIdx) ∧
        (∀ x, 300 ≤ x → (x < row ∨ row + 9 ≤ x) → (x < pt.uRel ∨ pt.pool ≤ x) →
          (x < hpCur ∨ hpNext ≤ x) → w' x = wm x) ∧
        packPlanFr ppl_cl4B pt.vertHdr hpNext wm w') := by
  intro pt P S row
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  let S4 := canonPackS4 P S
  let p := packPhase1PosEquiv P cf.eX pIdx
  let pairs := ppl_sitePairs P cf.eX S p
  let outL := pairs.flatMap fun pr => (packPlanSupOutEIdxs pr.2).map (fun x => pr.1 * 8 + x)
  let inL := pairs.flatMap fun pr => (packPlanSupInEIdxs pr.2).map (fun x => pr.1 * 8 + x)
  have hGEq := (packPlan_num_eqs cf hd hL).2.2.2.2.1
  obtain ⟨_, _, _, hvh_u, hu_w, hw_p, _, _, _, hpl300, _, h8Gw⟩ :=
    ppl_p4_pt_ord pt (le_trans C.h300 C.hlo) C.hEnd
  have hvh_cur : pt.vertHdr ≤ hpCur :=
    le_trans (hvh_u ▸ Nat.le_add_right _ _)
      (le_trans (hu_w ▸ Nat.le_add_right _ _)
        (le_trans (hw_p ▸ Nat.le_add_right _ _) hp_cur))
  have hcur300 : 300 ≤ hpCur := le_trans hpl300 hp_cur
  have hfg := ppl_p4_fg_facts C.h300 hGEq C.pm C.fg C.hvEq C.haEq pIdx
  have hvr_w : vTblP + 5 * pIdx.val < 2 ^ w :=
    lt_trans (lt_of_le_of_lt (Nat.le_add_right _ 4) hfg.2.1)
      (lt_of_le_of_lt (Nat.le_add_right _ _) C.hEnd)
  have hp_len : pairs.length = (canonPackSites P S S4 p).length := ppl_sitePairs_len P cf.eX S p
  have hlen_bd : pairs.length ≤ canonPackSitesBound m :=
    hp_len.trans_le ((packPlan_s4_deg_bounds P b).2.2 p)
  have hout_le0 : outL.length ≤ 8 * pairs.length :=
    ppl_list_flatMap_len_le _ 8 (fun pr => by
      rw [List.length_map]; exact (packPlanSupOutEIdxs_props pr.2).1) pairs
  have hin_le0 : inL.length ≤ 8 * pairs.length :=
    ppl_list_flatMap_len_le _ 8 (fun pr => by
      rw [List.length_map]; exact (packPlanSupInEIdxs_props pr.2).1) pairs
  obtain ⟨hb1, hb2, hb3, hb4⟩ := ppl_p4_head_bud hlen_bd hout_le0 hin_le0 hend
  have hpairs_g : ∀ pr ∈ pairs, pr.1 < packPlanNumG cf.nX Lp m := fun pr hpr => by
    simp only [pairs, ppl_sitePairs, List.mem_map] at hpr
    obtain ⟨v, _, rfl⟩ := hpr; exact (Fin.isLt _).trans_eq hGEq
  have hmap_eq := ppl_sitePairs_map P cf.eX S p
  dsimp only [packPlanHPhase4Body, mSeqList, packPlanPhase4BodyCost]
  refine packPlan_cost
    (c1 := (66 * w + 210) + (packPlanSitePairsCost m w + (packPlanSupListCost m w +
      (packPlanSupListCost m w + (50 + (packPlanScanDemCost m w + (packPlanScanDemCost m w +
        (packPlanSiteRowsCost m w + (packPlanSlotMapCost m w + (packPlanSlotMapCost m w +
          ((66 * w + 210) + 200 * 9)))))))))))
    (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aAddMulC hw hwm 253 packPlanRVTbl dvI 5 (by decide) (by decide)
      C.env.rVTbl hI (by decide) hvr_w) fun w1 hw1 ⟨vRow1, f1⟩ => ?_
  have s01 : packPlanFr [253] 0 0 wm w1 := packPlanFr_of_reg rfl f1
  have C1 := C.frame (by rfl) (Or.inl rfl) s01
  refine packPlan_seq hw1_le hw1
    (packPlan_buildSitePairs hw hw1 C1 pIdx hvh_cur
      (packPlan_keep f1 (by decide) (by decide) hI) vRow1
      (packPlan_keep f1 (by decide) (by decide) hHp) hb1)
    fun w2 hw2 ⟨v243, v244, hHp2, hPM2, f2⟩ => ?_
  have hls_len : (packPlanSitePairList P cf.eX (canonPackSites P S S4 p)).length =
      pairs.length := by rw [← hmap_eq, List.length_map]
  rw [hls_len] at v244 hHp2 f2
  rw [← hmap_eq] at hPM2
  let outP := hpCur + 2 * pairs.length
  have hout300 : 300 ≤ outP := le_trans hcur300 (Nat.le_add_right _ _)
  refine packPlan_seq hw1_le hw2
    (ppl_emitSupList hw hw2 packPlanSupOutEIdxs 245 246 pairs packPlanSupOutEIdxs_props
      (by decide) rfl (by decide) (by decide) (by decide) hpairs_g hlen_bd h8Gw
      hcur300 le_rfl hb2 v243 v244 hHp2 hPM2)
    fun w3 hw3 ⟨v245, v246, hHp3, _, hOut3, f3⟩ => ?_
  let inP := outP + outL.length
  have hin300 : 300 ≤ inP := le_trans hout300 (Nat.le_add_right _ _)
  have hPM3 : PackPlanPairsMem w3 hpCur (pairs.map fun pr => (pr.1, pr.2.val)) :=
    packPlan_pairs_frame hPM2 fun x hx1 hx2 =>
      packPlanFr_heap f3 rfl (le_trans hcur300 hx1) (Or.inl (by
        rw [List.length_map] at hx2; exact hx2))
  refine packPlan_seq hw1_le hw3
    (ppl_emitSupList hw hw3 packPlanSupInEIdxs 247 248 pairs packPlanSupInEIdxs_props
      (by decide) rfl (by decide) (by decide) (by decide) hpairs_g hlen_bd h8Gw
      hcur300 (Nat.le_add_right _ _) hb3
      (ppl_keep_ge f3 hout300 (by decide) rfl v243)
      (ppl_keep_ge f3 hout300 (by decide) rfl v244) hHp3 hPM3)
    fun w4 hw4 ⟨v247, v248, hHp4, _, hIn4, f4⟩ => ?_
  let sitesP := inP + inL.length
  have s04 : packPlanFr ppl_cl4B hpCur sitesP wm w4 :=
    packPlanFr_trans (packPlanFr_widen_empty rfl s01)
      (packPlanFr_trans
        (packPlanFr_widen rfl le_rfl
          (le_trans (Nat.le_add_right outP _) (Nat.le_add_right inP _)) f2)
        (packPlanFr_trans
          (packPlanFr_widen rfl (Nat.le_add_right _ _) (Nat.le_add_right inP _) f3)
          (packPlanFr_widen rfl
            (le_trans (Nat.le_add_right hpCur _) (Nat.le_add_right outP _)) le_rfl f4)))
  have C4 := C.frame (by rfl) (Or.inr hvh_cur) s04
  have hPM4 : PackPlanPairsMem w4 hpCur (pairs.map fun pr => (pr.1, pr.2.val)) :=
    packPlan_pairs_frame hPM3 fun x hx1 hx2 =>
      packPlanFr_heap f4 rfl (le_trans hcur300 hx1) (Or.inl (by
        rw [List.length_map] at hx2; exact lt_of_lt_of_le hx2 (Nat.le_add_right _ _)))
  have hOut4 : ∀ (j : ℕ) (hj : j < outL.length), w4 (outP + j) = outL[j]'hj := fun j hj =>
    (packPlanFr_heap f4 rfl (le_trans hout300 (Nat.le_add_right _ _))
      (Or.inl (Nat.add_lt_add_left hj outP))).trans (hOut3 j hj)
  have hRow4 : w4 253 = vTblP + 5 * pIdx.val :=
    ppl_keep_ge f4 hin300 (by decide) rfl
      (ppl_keep_ge f3 hout300 (by decide) rfl (ppl_keep_ge f2 hcur300 (by decide) rfl vRow1))
  have h243_4 := ppl_keep_ge f4 hin300 (by decide) rfl (ppl_keep_ge f3 hout300 (by decide) rfl v243)
  have h244_4 := ppl_keep_ge f4 hin300 (by decide) rfl (ppl_keep_ge f3 hout300 (by decide) rfl v244)
  have hcur_s : hpCur ≤ sitesP :=
    le_trans (Nat.le_add_right hpCur _)
      (le_trans (Nat.le_add_right outP _) (Nat.le_add_right inP _))
  refine packPlan_mono le_rfl
    (ppl_phase4_scanTail hw hw4 Rz C4 pIdx hp_cur hend
      (ppl_keep_ge s04 hcur300 (by decide) rfl hI) hRow4 h243_4
      (ppl_keep_ge f4 hin300 (by decide) rfl v245) v247 hHp4
      ⟨h244_4, ppl_keep_ge f4 hin300 (by decide) rfl v246, v248,
       le_trans (Nat.le_add_right outP _) (Nat.le_add_right inP _),
       Nat.le_add_right _ _, Nat.le_add_right _ _,
       le_trans (Nat.le_add_right hpCur _) (Nat.le_add_right outP _), le_rfl,
       hb4, hPM4, hOut4, hIn4⟩)
    fun w' _ ⟨hpNext, hHp', hs_le, hN_bd, hspec, hfx, fST⟩ => ?_
  refine ⟨hpNext, hHp', le_trans hcur_s hs_le, hN_bd, hspec, ?_,
    packPlanFr_trans (packPlanFr_widen rfl hvh_cur hs_le s04) fST⟩
  intro x hx hr hu hc
  exact (hfx x hx hr hu (hc.imp_left fun h => lt_of_lt_of_le h hcur_s)).trans
    (packPlanFr_heap s04 rfl hx (hc.imp_right fun h => le_trans hs_le h))

private lemma ppl_p4_step_arith {pool hpCur k nV pv W : ℕ}
    (hk : k < nV) (hcur : hpCur ≤ pool + k * pv) (hend : pool + nV * pv < W) :
    hpCur + pv ≤ pool + (k + 1) * pv ∧ hpCur + pv < W := by
  have h1 : (k + 1) * pv = k * pv + pv := by ring
  have h2 : (k + 1) * pv ≤ nV * pv := Nat.mul_le_mul_right pv hk
  have h3 : hpCur + pv ≤ pool + (k + 1) * pv := by
    rw [h1, ← Nat.add_assoc]; exact Nat.add_le_add_right hcur pv
  exact ⟨h3, lt_of_le_of_lt (le_trans h3 (Nat.add_le_add_left h2 pool)) hend⟩

private lemma ppl_p4_row_disj {vh uR j k nV x : ℕ}
    (hvh : vh + 9 * nV = uR) (hjk : j < k) (hk : k < nV) (hx : x < vh + 9 * j + 9) :
    x < vh + 9 * k ∧ x < uR := by omega

/-- Correctness of Phase 4 (`packPlanHPhase4`). -/
private lemma ppl_phase4 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {m Lp : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + Lp} {hd_pos : 0 < cf.G.d}
    {C₀ : ℝ} (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    {hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP : ℕ}
    (C : PackPlanP4Ctx w wm cf b hd hL hd_pos hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP)
    (hHp : wm dvHeap = PackPlanPtrs.pool ⟨hp0, cf.nX, Lp, m⟩) :
    let pt : PackPlanPtrs := ⟨hp0, cf.nX, Lp, m⟩
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    packPlanRuns w R A u Dc (packPlanHPhase4 m) wm om (packPlanPhase4Cost cf.nX Lp m w)
      (fun w' => ∃ planEnd, w' dvHeap = planEnd ∧ pt.pool ≤ planEnd ∧
        planEnd ≤ pt.pool + packPlanNumV cf.nX Lp m * packPlanPerVertHeap m ∧
        (∀ wIdx : Fin (cf.nX * lanePackJ (2 ^ m) * 2 ^ Lp +
            (cf.nX * 2 ^ cf.G.L +
              cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ Lp * lanePackQ (2 ^ m) * 2)),
          PplVertSpec P cf.eX S w' (pt.vertHdr + 9 * wIdx.val) pt.pool planEnd
            (packPhase1PosEquiv P cf.eX wIdx)) ∧
        packPlanFr (dvHeap :: packPlanWorkClobs) pt.vertHdr planEnd wm w') := by
  intro pt P S
  have hVEq := (packPlan_num_eqs cf hd hL).2.2.2.2.2
  obtain ⟨_, _, _, hvh_u, _, _, hvh300, _, _, hpl300, hpl_end, _⟩ :=
    ppl_p4_pt_ord pt (le_trans C.h300 C.hlo) C.hEnd
  have hns := (packPlanHPhase4Body_wf (K := lanePackJ (2 ^ m)) le_rfl).2.2
  let numV0 := cf.nX * lanePackJ (2 ^ m) * 2 ^ Lp +
    (cf.nX * 2 ^ cf.G.L +
      cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ Lp * lanePackQ (2 ^ m) * 2)
  refine packPlan_mono le_rfl
    (packPlan_for0V hw dvI dvIBnd packPlanRNumV (by decide) (by decide) (by decide)
      (by decide) (by decide) (packPlanNumV cf.nX Lp m) (packPlanHPhase4Body m)
      (packPlanPhase4BodyCost m w) hns hwm C.env.rNumV
      (fun k w' => ∃ hpCur, w' dvHeap = hpCur ∧ pt.pool ≤ hpCur ∧
        hpCur ≤ pt.pool + k * packPlanPerVertHeap m ∧
        (∀ j : Fin numV0, j.val < k →
          PplVertSpec P cf.eX S w' (pt.vertHdr + 9 * j.val) pt.pool hpCur
            (packPhase1PosEquiv P cf.eX j)) ∧
        packPlanFr (dvHeap :: packPlanWorkClobs) pt.vertHdr hpCur wm w')
      (fun k wa wb heq ⟨hpC, h1, h2, h3, h4, h5⟩ =>
        ⟨hpC, (heq dvHeap (by decide) (by decide) (by decide)).symm.trans h1, h2, h3,
         fun j hj => ppl_vertSpec_frame le_rfl le_rfl (h4 j hj)
           (fun x hx _ =>
             have hx300 := le_trans hvh300 (le_trans (Nat.le_add_right _ _) hx)
             (heq x (le_trans (by decide) hx300)
               (packPlan_ne_reg hx300 (by decide)) (packPlan_ne_reg hx300 (by decide))).symm)
           (fun x hx _ =>
             have hx300 := le_trans hpl300 hx
             (heq x (le_trans (by decide) hx300)
               (packPlan_ne_reg hx300 (by decide)) (packPlan_ne_reg hx300 (by decide))).symm),
         packPlan_fr_idx_bnd rfl rfl heq h5⟩)
      ⟨pt.pool, hHp, le_rfl, by simp, fun _ h => absurd h (Nat.not_lt_zero _),
       packPlanFr_refl _ _ _ _⟩
      (fun k wa oma hk hwa hi hib ⟨hpC, hHpa, hpl_c, hc_le, hprev, hfr⟩ => ?_))
    (fun w' _ ⟨hpE, h1, h2, h3, h4, h5⟩ =>
      ⟨hpE, h1, h2, h3, fun j => h4 j (j.isLt.trans_eq hVEq), h5⟩)
  let pIdx : Fin numV0 := ⟨k, hk.trans_eq hVEq.symm⟩
  obtain ⟨hstep_le, hstep_w⟩ := ppl_p4_step_arith hk hc_le hpl_end
  have Ca := C.frame (by rfl) (Or.inr le_rfl) hfr
  refine packPlan_mono le_rfl
    (ppl_phase4_body hw hwa Rz Ca pIdx hpl_c hstep_w hi hHpa)
    fun wb _ ⟨hpN, hHpN, hc_n, hn_le, hspec, hfx, fB⟩ => ?_
  refine ⟨ppl_keep_ge fB hvh300 (by decide) rfl hi,
    ppl_keep_ge fB hvh300 (by decide) rfl hib,
    hpN, hHpN, le_trans hpl_c hc_n, le_trans hn_le hstep_le, fun j hj => ?_,
    packPlanFr_trans (packPlanFr_widen rfl le_rfl hc_n hfr)
      (packPlanFr_widen rfl le_rfl le_rfl fB)⟩
  by_cases hlt : j.val < k
  · refine ppl_vertSpec_frame le_rfl hc_n (hprev j hlt) (fun x hx1 hx2 => ?_)
      (fun x hx1 hx2 => ?_)
    · obtain ⟨hr, hu⟩ := ppl_p4_row_disj hvh_u hlt hk hx2
      have hx300 := le_trans hvh300 (le_trans (Nat.le_add_right _ _) hx1)
      have hu_pl : pt.uRel ≤ pt.pool := by
        have := ppl_p4_pt_ord pt (le_trans C.h300 C.hlo) C.hEnd
        exact le_trans (this.2.2.2.2.1 ▸ Nat.le_add_right _ _)
          (this.2.2.2.2.2.1 ▸ Nat.le_add_right _ _)
      exact hfx x hx300 (Or.inl hr) (Or.inl hu) (Or.inl (lt_of_lt_of_le hu (le_trans hu_pl hpl_c)))
    · have hx300 := le_trans hpl300 hx1
      have hrk : pt.vertHdr + 9 * k + 9 ≤ pt.pool := by
        have := ppl_p4_pt_ord pt (le_trans C.h300 C.hlo) C.hEnd
        have h9 : 9 * (k + 1) ≤ 9 * packPlanNumV cf.nX Lp m := Nat.mul_le_mul_left 9 hk
        have he : pt.vertHdr + 9 * k + 9 = pt.vertHdr + 9 * (k + 1) := by ring
        exact (he ▸ (Nat.add_le_add_left h9 pt.vertHdr).trans_eq hvh_u).trans
          (le_trans (this.2.2.2.2.1 ▸ Nat.le_add_right _ _)
            (this.2.2.2.2.2.1 ▸ Nat.le_add_right _ _))
      exact hfx x hx300 (Or.inr (le_trans hrk hx1)) (Or.inr hx1) (Or.inl hx2)
  · have heq : j = pIdx :=
      Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hj) (Nat.le_of_not_lt hlt))
    subst heq
    exact ppl_vertSpec_frame hpl_c le_rfl hspec (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end PackPlanPhase4b

/-! ### §4: Top-Level `hBuildPackPlan`, Structural Lemmas, and `evalMemStmt_hBuildPackPlan` -/

section PackPlanTop

/-- Offset of the round-`r` `slotInv` pointer word inside `CanonEquivMemOK` at `dvEqTblPtr`. -/
def packPlanSlotInvOff (kD r : ℕ) : ℕ := 8 + 2 * 2 ^ kD + 2 * r + 1

/-- Top-level `MemStmt` builder constructing `SubstPlanMem` for `canonPack` Move 5
(`canonPackSt5`). Independent of `cf`, `L''`, `w`, `b`, and `hpLo`. -/
noncomputable def hBuildPackPlan (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (bBitsS bBitsE maxDeg maxArgs : ℕ) : MemStmt :=
  let m := degExp r.val
  let s1Sz := s1FrameSize six_site_net EB.Esix.P
  hIfZero (eV dvCurNX)
    (packPlanHInitEmpty s1Sz bBitsS bBitsE maxDeg maxArgs)
    (mSeqList
      [ packPlanHPhase0 m (packPlanSlotInvOff EB.kD r.val) s1Sz bBitsS bBitsE maxDeg maxArgs,
        packPlanHPhase1a m,
        packPlanHPhase1b m,
        packPlanHPhase2 m,
        packPlanHPhase3 m,
        packPlanHPhase4 m ])

/-- Total fuel bound for `hBuildPackPlan`. -/
def packPlanCost (nX Lp m w : ℕ) : ℕ :=
  50 + (packPlanPhase0Cost w + packPlanPhase1aCost nX m + packPlanPhase1bCost nX m w +
    packPlanPhase2Cost nX Lp m w + packPlanPhase3Cost nX Lp m w + packPlanPhase4Cost nX Lp m w)

/-- Per-`(nX * 2 ^ Lp)` cost factor for `packPlanCost` (depends only on `m` and `w`). -/
def packPlanUnitCost (m w : ℕ) : ℕ :=
  let d := 2 ^ m
  let J := lanePackJ d
  let Q := lanePackQ d
  let B := 2 ^ lanePackBits m
  let vC := J + B + 2 * (d * J * Q)
  (packPlanDotXCost m + 174) + (packPlanCdXCost m w + 174) +
    B * d * (66 * w + 2854) + d * J * (packPlanPhase3BCost m w + 174) +
    vC * (packPlanPhase4BodyCost m w + 174)

/-- `packPlanCost` is linear in `nX * 2 ^ Lp` with factor depending only on `m` and `w`
(independent of wire widths `maxW`). -/
lemma packPlanCost_le_linear (nX Lp m w : ℕ) :
    packPlanCost nX Lp m w ≤ (600 * w + 7350) + nX * 2 ^ Lp * packPlanUnitCost m w := by
  have hnX_le : nX ≤ nX * 2 ^ Lp := Nat.le_mul_of_pos_right nX Nat.one_le_two_pow
  have h1a : nX * (packPlanDotXCost m + 174) ≤ nX * 2 ^ Lp * (packPlanDotXCost m + 174) :=
    Nat.mul_le_mul_right _ hnX_le
  have h1b : nX * (packPlanCdXCost m w + 174) ≤ nX * 2 ^ Lp * (packPlanCdXCost m w + 174) :=
    Nat.mul_le_mul_right _ hnX_le
  have hpow : 2 ^ (lanePackBits m + Lp) = 2 ^ lanePackBits m * 2 ^ Lp := Nat.pow_add 2 _ _
  have hA0 : packPlanNumA0 nX Lp m = nX * 2 ^ Lp * (2 ^ lanePackBits m * 2 ^ m) := by
    dsimp only [packPlanNumA0, packPlanNumPos]; rw [hpow]; ring
  have hB : packPlanNumB nX Lp m = nX * 2 ^ Lp * (2 ^ m * lanePackJ (2 ^ m)) := by
    dsimp only [packPlanNumB]; ring
  have hV : packPlanNumV nX Lp m = nX * 2 ^ Lp *
      (lanePackJ (2 ^ m) + 2 ^ lanePackBits m +
        2 * (2 ^ m * lanePackJ (2 ^ m) * lanePackQ (2 ^ m))) := by
    dsimp only [packPlanNumV, packPlanNumNP, packPlanNumPos, packPlanNumG, packPlanNumB]
    rw [hpow]; ring
  have hrhs : (600 * w + 7350) + nX * 2 ^ Lp * packPlanUnitCost m w =
      50 + ((600 * w + 6500) +
        (nX * 2 ^ Lp * (packPlanDotXCost m + 174) + 126) +
        (nX * 2 ^ Lp * (packPlanCdXCost m w + 174) + 126) +
        (packPlanNumA0 nX Lp m * (66 * w + 2854) + 296) +
        (packPlanNumB nX Lp m * (packPlanPhase3BCost m w + 174) + 126) +
        (packPlanNumV nX Lp m * (packPlanPhase4BodyCost m w + 174) + 126)) := by
    dsimp only [packPlanUnitCost]; rw [hA0, hB, hV]; ring
  rw [hrhs]
  dsimp only [packPlanCost, packPlanPhase0Cost, packPlanPhase1aCost, packPlanPhase1bCost,
    packPlanPhase2Cost, packPlanPhase3Cost, packPlanPhase4Cost]
  omega

private lemma ppl_hBuildPackPlan_wf {K : ℕ} (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (bBitsS bBitsE maxDeg maxArgs : ℕ)
    (hJ : lanePackJ (2 ^ degExp r.val) ≤ K)
    (hsi : packPlanSlotInvOff EB.kD r.val ≤ K)
    (hS1 : s1FrameSize six_site_net EB.Esix.P ≤ K)
    (hbS : bBitsS ≤ K) (hbE : bBitsE ≤ K) (hmD : maxDeg ≤ K) (hmA : maxArgs ≤ K) :
    packPlanWF K (hBuildPackPlan EB r bBitsS bBitsE maxDeg maxArgs) := by
  have h16 : 16 ≤ K := le_trans (packPlan_param_lt_J (degExp r.val)).1 hJ
  dsimp only [hBuildPackPlan, mSeqList]
  exact packPlanWF_ifZero (by simp [HExpr.depth]) rfl (Nat.zero_le K)
    (packPlanHInitEmpty_wf (by omega) hS1 hbS hbE hmD hmA)
    (packPlanWF_seq (packPlanHPhase0_wf hJ hsi hS1 hbS hbE hmD hmA)
      (packPlanWF_seq (packPlanHPhase1a_wf hJ)
        (packPlanWF_seq (packPlanHPhase1b_wf hJ)
          (packPlanWF_seq (packPlanHPhase2_wf hJ)
            (packPlanWF_seq (packPlanHPhase3_wf hJ)
              (packPlanHPhase4_wf hJ))))))

private lemma ppl_slotInvOff_lt (kD s₀ : ℕ) (r : Fin s₀) :
    packPlanSlotInvOff kD r.val < canonEquivSize kD s₀ := by
  have := r.isLt; dsimp only [packPlanSlotInvOff, canonEquivSize]; omega

/-- All scalar slots touched by `hBuildPackPlan` are strictly below `2 ^ w`. -/
lemma hBuildPackPlan_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (bBitsS bBitsE maxDeg maxArgs : ℕ) :
    (hBuildPackPlan EB r bBitsS bBitsE maxDeg maxArgs).AllSlotsLt (2 ^ w) := by
  let K := max (lanePackJ (2 ^ degExp r.val))
    (max (packPlanSlotInvOff EB.kD r.val)
      (max (s1FrameSize six_site_net EB.Esix.P)
        (max bBitsS (max bBitsE (max maxDeg maxArgs)))))
  exact (ppl_hBuildPackPlan_wf (K := K) EB r bBitsS bBitsE maxDeg maxArgs
    (by dsimp only [K]; omega) (by dsimp only [K]; omega) (by dsimp only [K]; omega)
    (by dsimp only [K]; omega) (by dsimp only [K]; omega) (by dsimp only [K]; omega)
    (by dsimp only [K]; omega)).1 w h32 h300

/-- Every immediate constant in `hBuildPackPlan` is strictly below `Bnd`. -/
lemma hBuildPackPlan_maxConst {Bnd : ℕ} (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (bBitsS bBitsE maxDeg maxArgs : ℕ)
    (hJ : lanePackJ (2 ^ degExp r.val) < Bnd)
    (hEq : canonEquivSize EB.kD EB.s₀ ≤ Bnd)
    (hS1 : s1FrameSize six_site_net EB.Esix.P < Bnd)
    (hbS : bBitsS < Bnd) (hbE : bBitsE < Bnd)
    (hmD : maxDeg < Bnd) (hmA : maxArgs < Bnd) :
    (hBuildPackPlan EB r bBitsS bBitsE maxDeg maxArgs).maxConst < Bnd := by
  have hsi : packPlanSlotInvOff EB.kD r.val < Bnd :=
    lt_of_lt_of_le (ppl_slotInvOff_lt EB.kD EB.s₀ r) hEq
  let K := max (lanePackJ (2 ^ degExp r.val))
    (max (packPlanSlotInvOff EB.kD r.val)
      (max (s1FrameSize six_site_net EB.Esix.P)
        (max bBitsS (max bBitsE (max maxDeg maxArgs)))))
  have hK : K < Bnd := by dsimp only [K]; omega
  exact lt_of_le_of_lt (ppl_hBuildPackPlan_wf (K := K) EB r bBitsS bBitsE maxDeg maxArgs
    (by dsimp only [K]; omega) (by dsimp only [K]; omega) (by dsimp only [K]; omega)
    (by dsimp only [K]; omega) (by dsimp only [K]; omega) (by dsimp only [K]; omega)
    (by dsimp only [K]; omega)).2.1 hK

/-- `hBuildPackPlan` never executes `storeOut`. -/
lemma hBuildPackPlan_noStoreOut (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (bBitsS bBitsE maxDeg maxArgs : ℕ) :
    (hBuildPackPlan EB r bBitsS bBitsE maxDeg maxArgs).NoStoreOut = true := by
  let K := max (lanePackJ (2 ^ degExp r.val))
    (max (packPlanSlotInvOff EB.kD r.val)
      (max (s1FrameSize six_site_net EB.Esix.P)
        (max bBitsS (max bBitsE (max maxDeg maxArgs)))))
  exact (ppl_hBuildPackPlan_wf (K := K) EB r bBitsS bBitsE maxDeg maxArgs
    (by dsimp only [K]; omega) (by dsimp only [K]; omega) (by dsimp only [K]; omega)
    (by dsimp only [K]; omega) (by dsimp only [K]; omega) (by dsimp only [K]; omega)
    (by dsimp only [K]; omega)).2.2

private lemma ppl_compileMemStmt_instrCount_w (w₁ w₂ : ℕ) (ms : MemStmt) :
    (compileMemStmt w₁ ms).instrCount = (compileMemStmt w₂ ms).instrCount := by
  induction ms with
  | nop => rfl
  | setConst _ _ => rfl
  | copy _ _ => rfl
  | binOp op _ _ _ => cases op <;> rfl
  | loadInd _ _ => rfl
  | storeInd _ _ => rfl
  | loadDescr _ _ => rfl
  | storeOut _ _ => rfl
  | assertNZ _ => rfl
  | ifZero _ _ _ ih1 ih2 =>
    simp only [compileMemStmt, rSeqList, RStmt.instrCount, ih1, ih2]
  | whileLt _ _ _ ih =>
    simp only [compileMemStmt, rSeqList, RStmt.instrCount, ih]
  | seq _ _ ih1 ih2 =>
    simp only [compileMemStmt, RStmt.instrCount, ih1, ih2]

/-- The compiled instruction count of `hBuildPackPlan` is independent of `w`, `bBitsS`, `bBitsE`,
`maxDeg`, and `maxArgs`. -/
lemma hBuildPackPlan_instrCount (w : ℕ) (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (bBitsS bBitsE maxDeg maxArgs : ℕ) :
    (compileMemStmt w (hBuildPackPlan EB r bBitsS bBitsE maxDeg maxArgs)).instrCount =
      (compileMemStmt 0 (hBuildPackPlan EB r 0 0 0 0)).instrCount := by
  rw [ppl_compileMemStmt_instrCount_w w 0]
  have hE : ∀ s1,
      (compileMemStmt 0 (packPlanHInitEmpty s1 bBitsS bBitsE maxDeg maxArgs)).instrCount =
        (compileMemStmt 0 (packPlanHInitEmpty s1 0 0 0 0)).instrCount := fun _ => rfl
  have hH : ∀ s1,
      (compileMemStmt 0 (packPlanHInitHdr s1 bBitsS bBitsE maxDeg maxArgs)).instrCount =
        (compileMemStmt 0 (packPlanHInitHdr s1 0 0 0 0)).instrCount := fun _ => rfl
  dsimp only [hBuildPackPlan, hIfZero, packPlanHPhase0, mSeqList, compileMemStmt, rSeqList,
    RStmt.instrCount]
  rw [hE, hH]

private lemma ppl_clobs_lt300 : packPlanAllLt300B packPlanClobs = true := rfl
private lemma ppl_work_lt300 : packPlanAllLt300B packPlanWorkClobs = true := rfl
private lemma ppl_hwork_lt300 : packPlanAllLt300B (dvHeap :: packPlanWorkClobs) = true := rfl
private lemma ppl_work_sub_clobs : packPlanSubB packPlanWorkClobs packPlanClobs = true := rfl
private lemma ppl_hwork_sub_clobs :
    packPlanSubB (dvHeap :: packPlanWorkClobs) packPlanClobs = true := rfl
private lemma ppl_work_sub_hwork :
    packPlanSubB packPlanWorkClobs (dvHeap :: packPlanWorkClobs) = true := rfl
private lemma ppl_clobs_self : packPlanSubB packPlanClobs packPlanClobs = true := rfl
private lemma ppl_work_self : packPlanSubB packPlanWorkClobs packPlanWorkClobs = true := rfl
private lemma ppl_hwork_self :
    packPlanSubB (dvHeap :: packPlanWorkClobs) (dvHeap :: packPlanWorkClobs) = true := rfl

private lemma ppl_eq_bounds {kD s₀ eqPtr hp0 : ℕ} (r : Fin s₀)
    (heq300 : 300 ≤ eqPtr) (heqHi : eqPtr + canonEquivSize kD s₀ ≤ hp0) :
    let slotInvP := (eqPtr + 8 + 2 * 2 ^ kD + 2 * s₀) + canonSlotPairOff r.val + 2 ^ degExp r.val
    eqPtr + packPlanSlotInvOff kD r.val < hp0 ∧
    300 ≤ slotInvP ∧ slotInvP + 2 ^ degExp r.val ≤ hp0 := by
  intro slotInvP
  have hlt := ppl_slotInvOff_lt kD s₀ r
  have hm := canonSlotPairOff_mono r.isLt
  rw [canonSlotPairOff] at hm
  dsimp only [slotInvP, canonEquivSize] at hlt heqHi ⊢
  exact ⟨by omega, by omega, by omega⟩

private lemma ppl_pt_top_ord (pt : PackPlanPtrs) {w : ℕ} (h300 : 300 ≤ pt.hp0)
    (hEnd : pt.hp0 + packPlanHeapSz pt.nX pt.Lp pt.m < 2 ^ w) :
    pt.hp0 + 12 = pt.dotTbl ∧
    pt.dotTbl + pt.nX * 2 ^ (pt.m + 2) = pt.cdTbl ∧
    pt.cdTbl + 3 * (pt.nX * lanePackQ (2 ^ pt.m)) = pt.oldToNtt ∧
    pt.oldToNtt + packPlanNumA0 pt.nX pt.Lp pt.m = pt.aArr ∧
    pt.aArr ≤ pt.vertHdr ∧ pt.vertHdr ≤ pt.pool ∧
    300 ≤ pt.dotTbl ∧ 300 ≤ pt.cdTbl ∧ 300 ≤ pt.oldToNtt ∧ 300 ≤ pt.aArr ∧
    300 ≤ pt.vertHdr ∧ pt.pool < 2 ^ w ∧
    pt.pool + packPlanNumV pt.nX pt.Lp pt.m * packPlanPerVertHeap pt.m =
      pt.hp0 + packPlanHeapSz pt.nX pt.Lp pt.m := by
  rcases pt.chain with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩
  have hpe := pt.pool_eq
  unfold packPlanHeapSz at hEnd ⊢
  exact ⟨c1, c2, c3, c4, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩

private lemma ppl_pt_zero (hp0 Lp m : ℕ) :
    let pt : PackPlanPtrs := ⟨hp0, 0, Lp, m⟩
    packPlanNumV 0 Lp m = 0 ∧ packPlanNumG 0 Lp m = 0 ∧
    pt.aArr = hp0 + 12 ∧ pt.supArcs = hp0 + 12 ∧
    pt.vertHdr = hp0 + 12 ∧ pt.pool = hp0 + 12 ∧
    12 ≤ packPlanHeapSz 0 Lp m := by
  intro pt
  have hG : packPlanNumG 0 Lp m = 0 := by simp [packPlanNumG, packPlanNumB]
  have hV : packPlanNumV 0 Lp m = 0 := by
    simp [packPlanNumV, packPlanNumNP, packPlanNumPos, hG]
  have hA0 : packPlanNumA0 0 Lp m = 0 := by simp [packPlanNumA0, packPlanNumPos]
  rcases pt.chain with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩
  dsimp only [pt] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⊢
  rw [hG] at c5 c6 c8 c9 c11 c12
  rw [hV] at c10
  rw [hA0] at c4 c7
  have hpe := pt.pool_eq
  dsimp only [pt] at hpe
  refine ⟨hV, hG, by omega, by omega, by omega, by omega, ?_⟩
  unfold packPlanHeapSz; omega

private lemma ppl_fg_hdr_le {wm : ℕ → ℕ} {sh : FGShape} {S : CanonSlots sh}
    {nV nA : ℕ} {cV : Fin nV ≃ sh.Pos} {cA : Fin nA ≃ sh.Arc} {fgPtr hpLo hp0 : ℕ}
    (hFG : FGMem wm fgPtr S cV cA hpLo hp0) :
    hpLo ≤ fgPtr ∧ fgPtr + 4 ≤ hp0 := by
  rcases hFG with ⟨_, _, h1, h2, h3, h4, _, _⟩
  exact ⟨h1, le_trans h2 (le_trans (Nat.le_add_right _ _)
    (le_trans h3 (le_trans (Nat.le_add_right _ _) h4)))⟩

/-- Nonempty (`1 ≤ cf.nX`) execution of Phases 0–4. -/
private lemma ppl_run_nonempty {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (cf : CanonCfg) (Lp : ℕ)
    (hd : cf.G.d = 2 ^ degExp r.val) (hL : cf.G.L = lanePackBits (degExp r.val) + Lp)
    (hd_pos : 0 < cf.G.d) (b : cf.G.Arc → ℕ)
    {hpLo hp0 graphP colP phiP fgPtr eqPtr bS bE maxDeg maxArgs : ℕ}
    (hnX : 1 ≤ cf.nX) (h300 : 300 ≤ hpLo) (hlo : hpLo ≤ hp0)
    (hEnd : hp0 + packPlanHeapSz cf.nX Lp (degExp r.val) < 2 ^ w)
    (hgLo : hpLo ≤ graphP) (hgHi : graphP + 6 * (cf.nX * 2 ^ degExp r.val) ≤ hp0)
    (hcolLo : hpLo ≤ colP) (hcolHi : colP + cf.nX ≤ hp0)
    (hphiLo : hpLo ≤ phiP) (hphiHi : phiP + cf.nX ≤ hp0)
    (heq300 : 300 ≤ eqPtr) (heqHi : eqPtr + canonEquivSize EB.kD EB.s₀ ≤ hp0)
    (hs1 : s1FrameSize six_site_net EB.Esix.P < 2 ^ w)
    (hbS : bS < 2 ^ w) (hbE : bE < 2 ^ w) (hmD : maxDeg < 2 ^ w) (hmA : maxArgs < 2 ^ w)
    (hNX : wm dvCurNX = cf.nX) (hLR : wm dvCurL = cf.G.L)
    (hPosR : wm dvCurNumPos = cf.nX * 2 ^ cf.G.L)
    (hGr : wm dvCurGraph = graphP) (hCol : wm dvColArrPtr = colP) (hPhi : wm dvPhiArrPtr = phiP)
    (hFgR : wm dvCurFg = fgPtr) (hEqR : wm dvEqTblPtr = eqPtr) (hHp : wm dvHeap = hp0)
    (hGT : PackGraphTblMem wm graphP cf)
    (hPC : PackColorMem wm colP phiP cf hd hL)
    (hEq : CanonEquivMemOK EB eqPtr wm)
    (hFG :
      let S := packDummy b
      let P := canonPackSetup cf.G hd hL cf.eX
      let cV1 := packPhase1PosEquiv P cf.eX
      let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1
        P.phase1Map
      FGMem wm fgPtr (canonPackS4 P S) cV1 (packPhase3ArcEquiv P S cf.eX cA1) hpLo hp0) :
    let m := degExp r.val
    let s1Sz := s1FrameSize six_site_net EB.Esix.P
    let pt : PackPlanPtrs := ⟨hp0, cf.nX, Lp, m⟩
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let body := mSeqList
      [ packPlanHPhase0 m (packPlanSlotInvOff EB.kD r.val) s1Sz bS bE maxDeg maxArgs,
        packPlanHPhase1a m, packPlanHPhase1b m, packPlanHPhase2 m,
        packPlanHPhase3 m, packPlanHPhase4 m ]
    let cost := packPlanPhase0Cost w + packPlanPhase1aCost cf.nX m +
      packPlanPhase1bCost cf.nX m w + packPlanPhase2Cost cf.nX Lp m w +
      packPlanPhase3Cost cf.nX Lp m w + packPlanPhase4Cost cf.nX Lp m w
    packPlanRuns w R A u Dc body wm om cost
      (fun w' => ∃ planEnd, w' dvHeap = planEnd ∧ w' dvPlanPtr = hp0 ∧
        pt.pool ≤ planEnd ∧ planEnd ≤ hp0 + packPlanHeapSz cf.nX Lp m ∧
        PackPlanHdrMem w' hp0 (packPlanNumV cf.nX Lp m) (packPlanNumG cf.nX Lp m)
          bS bE s1Sz maxDeg maxArgs pt.aArr pt.supArcs pt.vertHdr ∧
        PackPlanPieceMem w' pt cf b hd_pos P (packPlanNumG cf.nX Lp m) ∧
        (∀ wIdx : Fin (cf.nX * lanePackJ (2 ^ m) * 2 ^ Lp +
            (cf.nX * 2 ^ cf.G.L +
              cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ Lp * lanePackQ (2 ^ m) * 2)),
          PplVertSpec P cf.eX S w' (pt.vertHdr + 9 * wIdx.val) pt.pool planEnd
            (packPhase1PosEquiv P cf.eX wIdx)) ∧
        packPlanFr packPlanClobs hp0 planEnd wm w') := by
  intro m s1Sz pt P S body cost
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have hhp300 : 300 ≤ hp0 := le_trans h300 hlo
  obtain ⟨hLw, _, _, _, _, hm2w, hmw, _, hQh, _, _, h2m2w⟩ :=
    packPlan_bounds_of_heap hw hnX hEnd
  obtain ⟨hPosEq, hA0Eq, _, _, hGEq, _⟩ := packPlan_num_eqs cf hd hL
  obtain ⟨c1, c2, c3, c4, ha_v, hv_p, hdot300, hcd300, hon300, ha300, _, hpoolw, hend_eq⟩ :=
    ppl_pt_top_ord pt hhp300 hEnd
  have hhp_dot : hp0 ≤ pt.dotTbl := c1 ▸ Nat.le_add_right _ _
  have hdot_cd : pt.dotTbl ≤ pt.cdTbl := c2 ▸ Nat.le_add_right _ _
  have hcd_on : pt.cdTbl ≤ pt.oldToNtt := c3 ▸ Nat.le_add_right _ _
  have hon_a : pt.oldToNtt ≤ pt.aArr := c4 ▸ Nat.le_add_right _ _
  have hhp_w : hp0 < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hEnd
  obtain ⟨hfgLo, hfg4⟩ := ppl_fg_hdr_le hFG
  have hfg300 : 300 ≤ fgPtr := le_trans h300 hfgLo
  obtain ⟨heqOff_lt, hsi300, hsiHi⟩ := ppl_eq_bounds r heq300 heqHi
  let vTblP := wm (fgPtr + 2)
  let aTblP := wm (fgPtr + 3)
  let slotInvP := (eqPtr + 8 + 2 * 2 ^ EB.kD + 2 * EB.s₀) + canonSlotPairOff r.val + 2 ^ m
  have hmS : wm (eqPtr + packPlanSlotInvOff EB.kD r.val) = slotInvP := by
    have he : eqPtr + packPlanSlotInvOff EB.kD r.val =
        eqPtr + 8 + 2 * 2 ^ EB.kD + 2 * r.val + 1 := by dsimp only [packPlanSlotInvOff]; ring
    rw [he]; exact (hEq.slotHdr_eq r).2
  have hpre_of : ∀ {wk hi}, packPlanFr packPlanClobs hp0 hi wm wk →
      ∀ x, 300 ≤ x → x < hp0 → wk x = wm x := fun hf x hx hlt =>
    packPlanFr_heap hf ppl_clobs_lt300 hx (Or.inl hlt)
  have hGT_of : ∀ {wk hi}, packPlanFr packPlanClobs hp0 hi wm wk →
      PackGraphTblMem wk graphP cf := fun hf =>
    packGraphTblMem_frame hGT fun x hx1 hx2 => by
      rw [hd] at hx2
      exact hpre_of hf x (le_trans h300 (le_trans hgLo hx1)) (lt_of_lt_of_le hx2 hgHi)
  have hPC_of : ∀ {wk hi}, packPlanFr packPlanClobs hp0 hi wm wk →
      PackColorMem wk colP phiP cf hd hL := fun hf =>
    packColorMem_frame hPC
      (fun x hx1 hx2 => hpre_of hf x (le_trans h300 (le_trans hcolLo hx1))
        (lt_of_lt_of_le hx2 hcolHi))
      (fun x hx1 hx2 => hpre_of hf x (le_trans h300 (le_trans hphiLo hx1))
        (lt_of_lt_of_le hx2 hphiHi))
  have hfg2_lt : fgPtr + 2 < hp0 :=
    lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) fgPtr) hfg4
  have hfg3_lt : fgPtr + 3 < hp0 :=
    lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) fgPtr) hfg4
  dsimp only [body, mSeqList, cost]
  refine packPlan_cost
    (c1 := packPlanPhase0Cost w + (packPlanPhase1aCost cf.nX m +
      (packPlanPhase1bCost cf.nX m w + (packPlanPhase2Cost cf.nX Lp m w +
        (packPlanPhase3Cost cf.nX Lp m w + packPlanPhase4Cost cf.nX Lp m w)))))
    (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_phase0 hw hwm pt hnX hhp300 hEnd hfg300 (lt_of_le_of_lt hfg4 hhp_w)
      heq300 (lt_trans heqOff_lt hhp_w) hs1 hbS hbE hmD hmA
      hNX (hLR.trans hL) (hPosR.trans hPosEq) hGr hCol hPhi hFgR hEqR hHp rfl rfl hmS)
    fun w0 hw0 ⟨hEnv0, hHp0, hHdr0, f0⟩ => ?_
  have hcd_w : pt.cdTbl < 2 ^ w :=
    lt_of_le_of_lt (le_trans hcd_on (le_trans hon_a (le_trans ha_v hv_p))) hpoolw
  refine packPlan_seq hw1_le hw0
    (packPlan_phase1a hw hw0 cf hd hL hm2w h2m2w (le_trans h300 hcolLo)
      (le_trans hcolHi hhp_dot) (c2.trans_lt hcd_w)
      hEnv0.curNX hEnv0.colArr hEnv0.rDotTbl (hPC_of f0))
    fun w1 hw1 ⟨hDot1, f1⟩ => ?_
  rw [c2] at f1
  have s01 : packPlanFr packPlanClobs hp0 pt.cdTbl wm w1 :=
    packPlanFr_trans (packPlanFr_widen ppl_clobs_self le_rfl hdot_cd f0)
      (packPlanFr_widen ppl_work_sub_clobs hhp_dot le_rfl f1)
  have hEnv1 := hEnv0.frame ppl_work_sub_hwork (Or.inr hdot300) f1
  have hon_w : pt.oldToNtt < 2 ^ w :=
    lt_of_le_of_lt (le_trans hon_a (le_trans ha_v hv_p)) hpoolw
  refine packPlan_seq hw1_le hw1
    (packPlan_phase1b hw hw1 cf hd hL hmw hm2w h2m2w hQh
      (le_trans h300 hgLo) (le_trans hgHi hhp_dot) (le_of_eq c2) (c3.trans_lt hon_w)
      hEnv1.curNX hEnv1.curGraph hEnv1.rDotTbl hEnv1.rCdTbl (hGT_of s01) hDot1)
    fun w2 hw2 ⟨hCd2, f2⟩ => ?_
  rw [c3] at f2
  have s02 : packPlanFr packPlanClobs hp0 pt.oldToNtt wm w2 :=
    packPlanFr_trans (packPlanFr_widen ppl_clobs_self le_rfl hcd_on s01)
      (packPlanFr_widen ppl_work_sub_clobs (le_trans hhp_dot hdot_cd) le_rfl f2)
  have hEnv2 := hEnv1.frame ppl_work_sub_hwork (Or.inr hcd300) f2
  have hDot2 : PackPlanDotMem w2 pt.dotTbl cf P :=
    packPlanDotMem_frame hDot1 fun x hx1 hx2 =>
      packPlanFr_heap f2 ppl_work_lt300 (le_trans hdot300 hx1) (Or.inl (hx2.trans_eq c2))
  have ha_w : pt.aArr < 2 ^ w := lt_of_le_of_lt (le_trans ha_v hv_p) hpoolw
  refine packPlan_seq hw1_le hw2
    (packPlan_phase2 hw hw2 cf b hd hL hd_pos hLw hmw hm2w h2m2w
      (le_trans h300 hgLo) (le_trans hgHi hhp_dot) ((le_of_eq c2).trans hcd_on)
      (c4.trans_lt ha_w) hEnv2.curL hEnv2.rTwoL hEnv2.rNumA0 hEnv2.curGraph
      hEnv2.rDotTbl hEnv2.rOldToNtt (hGT_of s02) hDot2)
    fun w3 hw3 ⟨hNtt3, f3⟩ => ?_
  rw [c4] at f3
  have s03 : packPlanFr packPlanClobs hp0 pt.aArr wm w3 :=
    packPlanFr_trans (packPlanFr_widen ppl_clobs_self le_rfl hon_a s02)
      (packPlanFr_widen ppl_work_sub_clobs (le_trans hhp_dot (le_trans hdot_cd hcd_on)) le_rfl f3)
  have hEnv3 := hEnv2.frame ppl_work_sub_hwork (Or.inr hon300) f3
  have hCd3 : PackPlanCdMem w3 pt.cdTbl cf P :=
    packPlanCdMem_frame hCd2 fun x hx1 hx2 =>
      packPlanFr_heap f3 ppl_work_lt300 (le_trans hcd300 hx1) (Or.inl (hx2.trans_eq c3))
  have hSI3 : ∀ i : Fin (2 ^ m), w3 (slotInvP + i.val) = vecToNat ((canonSlotEquiv m).symm i) :=
    fun i => (hpre_of s03 _ (le_trans hsi300 (Nat.le_add_right _ _))
      (lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) hsiHi)).trans (hEq.slotInv_eq r i)
  have hFG3 := fgMem_frame hFG fun x hx1 hx2 =>
    hpre_of s03 x (le_trans h300 hx1) hx2
  have haEq3 : w3 (fgPtr + 3) = aTblP :=
    hpre_of s03 _ (le_trans hfg300 (Nat.le_add_right _ _)) hfg3_lt
  refine packPlan_seq hw1_le hw3
    (packPlan_phase3 hw hw3 cf b hd hL hd_pos hnX h300 hlo hEnd hgLo hgHi
      hphiLo hphiHi hsi300 hsiHi hEnv3 (hGT_of s03) (hPC_of s03) hSI3 hCd3 hNtt3 ⟨hFG3, haEq3⟩)
    fun w4 hw4 ⟨hPM4, f4⟩ => ?_
  have s04 : packPlanFr packPlanClobs hp0 pt.vertHdr wm w4 :=
    packPlanFr_trans (packPlanFr_widen ppl_clobs_self le_rfl ha_v s03)
      (packPlanFr_widen ppl_work_sub_clobs
        (le_trans hhp_dot (le_trans hdot_cd (le_trans hcd_on hon_a))) le_rfl f4)
  have s14 : packPlanFr packPlanWorkClobs pt.dotTbl pt.vertHdr w0 w4 :=
    packPlanFr_trans
      (packPlanFr_widen ppl_work_self le_rfl (le_trans hcd_on (le_trans hon_a ha_v)) f1)
      (packPlanFr_trans
        (packPlanFr_widen ppl_work_self hdot_cd (le_trans hon_a ha_v) f2)
        (packPlanFr_trans
          (packPlanFr_widen ppl_work_self (le_trans hdot_cd hcd_on) ha_v f3)
          (packPlanFr_widen ppl_work_self (le_trans hdot_cd (le_trans hcd_on hon_a)) le_rfl f4)))
  have hEnv4 := hEnv0.frame ppl_work_sub_hwork (Or.inr hdot300) s14
  have hDot4 : PackPlanDotMem w4 pt.dotTbl cf P :=
    packPlanDotMem_frame hDot2 fun x hx1 hx2 =>
      have hx300 := le_trans hdot300 hx1
      have hlt_cd := hx2.trans_eq c2
      (packPlanFr_heap f4 ppl_work_lt300 hx300
        (Or.inl (lt_of_lt_of_le hlt_cd (le_trans hcd_on hon_a)))).trans
        (packPlanFr_heap f3 ppl_work_lt300 hx300 (Or.inl (lt_of_lt_of_le hlt_cd hcd_on)))
  have hFG4 := fgMem_frame hFG fun x hx1 hx2 =>
    hpre_of s04 x (le_trans h300 hx1) hx2
  have C4 : PackPlanP4Ctx w w4 cf b hd hL hd_pos hpLo hp0 graphP colP phiP
      fgPtr vTblP aTblP slotInvP :=
    ⟨hnX, h300, hlo, hEnd, hgLo, hgHi, hEnv4, hGT_of s04, hDot4, hPM4, hFG4,
     hpre_of s04 _ (le_trans hfg300 (Nat.le_add_right _ _)) hfg2_lt,
     hpre_of s04 _ (le_trans hfg300 (Nat.le_add_right _ _)) hfg3_lt⟩
  have hHp4 : w4 dvHeap = pt.pool := ppl_keep_ge s14 hdot300 (by decide) rfl hHp0
  refine packPlan_mono le_rfl
    (ppl_phase4 hw hw4 (fun a => (EB.Esix.R a).toOuterWireRealization) C4 hHp4)
    fun w5 _ ⟨planEnd, hHp5, hpl_le, hend_le, hV5, f5⟩ => ?_
  have hdot_v : pt.dotTbl ≤ pt.vertHdr :=
    le_trans hdot_cd (le_trans hcd_on (le_trans hon_a ha_v))
  have s15 : packPlanFr (dvHeap :: packPlanWorkClobs) pt.dotTbl planEnd w0 w5 :=
    packPlanFr_trans
      (packPlanFr_widen ppl_work_sub_hwork le_rfl (le_trans hv_p hpl_le) s14)
      (packPlanFr_widen ppl_hwork_self hdot_v le_rfl f5)
  have hHdr5 : PackPlanHdrMem w5 hp0 (packPlanNumV cf.nX Lp m) (packPlanNumG cf.nX Lp m)
      bS bE s1Sz maxDeg maxArgs pt.aArr pt.supArcs pt.vertHdr :=
    packPlanHdrMem_frame hHdr0 fun x hx1 hx2 =>
      packPlanFr_heap s15 ppl_hwork_lt300 (le_trans hhp300 hx1) (Or.inl (hx2.trans_eq c1))
  have hPM5 : PackPlanPieceMem w5 pt cf b hd_pos P (packPlanNumG cf.nX Lp m) :=
    packPlanPieceMem_frame hA0Eq hGEq hPM4 fun x hx1 hx2 =>
      packPlanFr_heap f5 ppl_hwork_lt300 (le_trans ha300 hx1) (Or.inl hx2)
  have hPP5 : w5 dvPlanPtr = hp0 := ppl_keep_ge s15 hdot300 (by decide) rfl hEnv0.planPtr
  have s05 : packPlanFr packPlanClobs hp0 planEnd wm w5 :=
    packPlanFr_trans (packPlanFr_widen ppl_clobs_self le_rfl (le_trans hv_p hpl_le) s04)
      (packPlanFr_widen ppl_hwork_sub_clobs (le_trans hhp_dot hdot_v) le_rfl f5)
  exact ⟨planEnd, hHp5, hPP5, hpl_le, hend_le.trans_eq hend_eq, hHdr5, hPM5, hV5, s05⟩

/-- Functional correctness, fuel bound, heap bound, and frame of `hBuildPackPlan` for `canonPack`
Move 5 (`canonPackSt5`). Handles `cf.nX = 0` with no positivity hypothesis, and allows
`eqPtr` anywhere in `[300, hp0)` (including when `hpLo = 300`). -/
lemma evalMemStmt_hBuildPackPlan {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (cf : CanonCfg) (L'' : ℕ)
    (hd : cf.G.d = 2 ^ degExp r.val)
    (hL : cf.G.L = lanePackBits (degExp r.val) + L'')
    (hd_pos : 0 < cf.G.d) (b : cf.G.Arc → ℕ)
    {bBitsS bBitsE maxDeg maxArgs hpLo hp0 colP phiP fgPtr eqPtr : ℕ}
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (h300 : 300 ≤ hpLo) (hlo : hpLo ≤ hp0)
    (hEnd : hp0 + packPlanHeapSz cf.nX L'' (degExp r.val) < 2 ^ w)
    (hGeom : SymGraphGeomMem wm cf b hpLo hp0)
    (hPC : PackColorMem wm colP phiP cf hd hL)
    (hColR : wm dvColArrPtr = colP) (hPhiR : wm dvPhiArrPtr = phiP)
    (hColLo : hpLo ≤ colP) (hColHi : colP + cf.nX ≤ hp0)
    (hPhiLo : hpLo ≤ phiP) (hPhiHi : phiP + cf.nX ≤ hp0)
    (hFG :
      let S := packDummy b
      let P := canonPackSetup cf.G hd hL cf.eX
      let cV1 := packPhase1PosEquiv P cf.eX
      let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1
        P.phase1Map
      FGMem wm fgPtr (canonPackS4 P S) cV1 (packPhase3ArcEquiv P S cf.eX cA1) hpLo hp0)
    (hFgR : wm dvCurFg = fgPtr)
    (hEq : CanonEquivMemOK EB eqPtr wm)
    (hEqR : wm dvEqTblPtr = eqPtr)
    (hEq300 : 300 ≤ eqPtr) (hEqHi : eqPtr + canonEquivSize EB.kD EB.s₀ ≤ hp0)
    (hHp : wm dvHeap = hp0)
    (hbS : bBitsS < 2 ^ w) (hbE : bBitsE < 2 ^ w)
    (hmD : maxDeg < 2 ^ w) (hmA : maxArgs < 2 ^ w)
    (hS1 : s1FrameSize six_site_net EB.Esix.P < 2 ^ w)
    {rem : ℕ} (hrem : packPlanCost cf.nX L'' (degExp r.val) w ≤ rem) :
    let S := packDummy b
    let P := canonPackSetup cf.G hd hL cf.eX
    let Rz := fun a => (EB.Esix.R a).toOuterWireRealization
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1 P.phase1Map
    let cA3 := packPhase3ArcEquiv P S cf.eX cA1
    let cΓ := packPieceEquiv P cf.eX
    let cND := packNonDemEquiv P Rz S
    let S4 := canonPackS4 P S
    ∃ wm' rem' planPtr planEnd,
      evalMemStmt w R A u Dc (hBuildPackPlan EB r bBitsS bBitsE maxDeg maxArgs) wm om rem =
        some (wm', om, rem') ∧
      rem - packPlanCost cf.nX L'' (degExp r.val) w ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      hp0 ≤ planPtr ∧ planEnd = wm' dvHeap ∧
      planEnd ≤ hp0 + packPlanHeapSz cf.nX L'' (degExp r.val) ∧
      wm' dvPlanPtr = planPtr ∧
      SubstPlanMem wm' planPtr planEnd sixSiteRatSpec EB.Esix cΓ (canonPieceDem P S) S4
        (canonPackPlacement P Rz S).toDummy
        (canonPackSupOut P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.supSrc)
        (fun p => canonPackInc_mem P S S4 p six_site_net.supSrc)
        (canonPackSupIn P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.supDst)
        (fun p => canonPackInc_mem P S S4 p six_site_net.supDst)
        (canonPackDemU P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.demSrc)
        (fun p => canonPackInc_mem P S S4 p six_site_net.demSrc)
        (canonPackDemW P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.demDst)
        (fun p => canonPackInc_mem P S S4 p six_site_net.demDst)
        (canonPackSites P S S4) cV1 cA3 cND bBitsS bBitsE maxDeg maxArgs ∧
      (∀ x, 32 ≤ x → x ∉ packPlanClobs → (x < hp0 ∨ planEnd ≤ x) → wm' x = wm x) := by
  intro S P Rz cV1 cA1 cA3 cΓ cND S4
  let m := degExp r.val
  let graphP := wm dvCurGraph
  rcases hGeom with ⟨hNX, _, hLR, hPosR, hgLo, hgW, hwHi, hGT, _⟩
  have hgHi : graphP + 6 * (cf.nX * 2 ^ m) ≤ hp0 := by
    have h1 : graphP + 6 * (cf.nX * cf.G.d) ≤ hp0 :=
      le_trans hgW (le_trans (Nat.le_add_right _ _) hwHi)
    rwa [hd] at h1
  have hhp300 : 300 ≤ hp0 := le_trans h300 hlo
  obtain ⟨_, _, _, _, hGEq, hVEq⟩ := packPlan_num_eqs cf hd hL
  have hrun : packPlanRuns w R A u Dc
      (hBuildPackPlan EB r bBitsS bBitsE maxDeg maxArgs) wm om (packPlanCost cf.nX L'' m w)
      (fun wm' => ∃ planEnd, planEnd = wm' dvHeap ∧
        planEnd ≤ hp0 + packPlanHeapSz cf.nX L'' m ∧
        wm' dvPlanPtr = hp0 ∧
        SubstPlanMem wm' hp0 planEnd sixSiteRatSpec EB.Esix cΓ (canonPieceDem P S) S4
          (canonPackPlacement P Rz S).toDummy
          (canonPackSupOut P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.supSrc)
          (fun p => canonPackInc_mem P S S4 p six_site_net.supSrc)
          (canonPackSupIn P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.supDst)
          (fun p => canonPackInc_mem P S S4 p six_site_net.supDst)
          (canonPackDemU P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.demSrc)
          (fun p => canonPackInc_mem P S S4 p six_site_net.demSrc)
          (canonPackDemW P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.demDst)
          (fun p => canonPackInc_mem P S S4 p six_site_net.demDst)
          (canonPackSites P S S4) cV1 cA3 cND bBitsS bBitsE maxDeg maxArgs ∧
        packPlanFr packPlanClobs hp0 planEnd wm wm') := by
    dsimp only [hBuildPackPlan, packPlanCost]
    refine packPlan_ifV hw hwm (by decide) hNX
      (fun h0 wa hwa ga => ?_) (fun hn0 wa hwa ga => ?_)
    · obtain ⟨hV0, hG0, ha0, hs0, hv0, hp0_eq, h12_le⟩ := ppl_pt_zero hp0 L'' m
      have h12_sz : hp0 + 12 ≤ hp0 + packPlanHeapSz cf.nX L'' m := by
        rw [h0]; exact Nat.add_le_add_left h12_le hp0
      have hp0c : 2620 ≤ packPlanPhase0Cost w :=
        le_trans (by decide : 2620 ≤ 6500) (Nat.le_add_left _ _)
      have hc0 : 2620 ≤ packPlanPhase0Cost w + packPlanPhase1aCost cf.nX m +
          packPlanPhase1bCost cf.nX m w + packPlanPhase2Cost cf.nX L'' m w +
          packPlanPhase3Cost cf.nX L'' m w + packPlanPhase4Cost cf.nX L'' m w :=
        le_trans hp0c
          (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
            (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
              (Nat.le_add_right _ _)))))
      refine packPlan_mono hc0
        (packPlan_initEmpty hw hwa hhp300 (lt_of_le_of_lt h12_sz hEnd)
          ((ga dvHeap (by decide)).trans hHp) hS1 hbS hbE hmD hmA)
        fun w' _ ⟨hPP, hHp', hHdr, fE⟩ => ?_
      let pt0 : PackPlanPtrs := ⟨hp0, 0, L'', m⟩
      have hGEq0 : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) =
          packPlanNumG 0 L'' m := hGEq.trans (congrArg (fun n => packPlanNumG n L'' m) h0)
      have hVEq0 : cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
          (cf.nX * 2 ^ cf.G.L +
            cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2) =
          packPlanNumV 0 L'' m := hVEq.trans (congrArg (fun n => packPlanNumV n L'' m) h0)
      have hHdr0 : PackPlanHdrMem w' pt0.hp0 (packPlanNumV pt0.nX pt0.Lp pt0.m)
          (packPlanNumG pt0.nX pt0.Lp pt0.m) bBitsS bBitsE
          (s1FrameSize six_site_net EB.Esix.P) maxDeg maxArgs
          pt0.aArr pt0.supArcs pt0.vertHdr := by
        dsimp only [pt0]; rw [hV0, hG0, ha0, hs0, hv0]; exact hHdr
      have hPM0 : PackPlanPieceMem w' pt0 cf b hd_pos P (packPlanNumG 0 L'' m) :=
        fun γ hγ => absurd (hγ.trans_eq hG0) (Nat.not_lt_zero _)
      have hSP := ppl_to_substPlanMem P EB.Esix (pt := pt0) (planEnd := hp0 + 12)
        hhp300 (le_of_eq hp0_eq) hGEq0 hVEq0 hHdr0 hPM0
        (fun wIdx => absurd (wIdx.isLt.trans_eq (hVEq0.trans hV0)) (Nat.not_lt_zero _))
      exact ⟨hp0 + 12, hHp'.symm, h12_sz, hPP, hSP,
        packPlanFr_trans (packPlanFr_of_ge32 ga)
          (packPlanFr_widen rfl le_rfl le_rfl fE)⟩
    · have hnX : 1 ≤ cf.nX := Nat.pos_of_ne_zero hn0
      have h32_of : ∀ x, 300 ≤ x → wa x = wm x := fun x hx => ga x (le_trans (by decide) hx)
      have hGTa : PackGraphTblMem wa graphP cf :=
        packGraphTblMem_frame hGT fun x hx1 _ => h32_of x (le_trans h300 (le_trans hgLo hx1))
      have hPCa : PackColorMem wa colP phiP cf hd hL :=
        packColorMem_frame hPC
          (fun x hx1 _ => h32_of x (le_trans h300 (le_trans hColLo hx1)))
          (fun x hx1 _ => h32_of x (le_trans h300 (le_trans hPhiLo hx1)))
      have hEqa : CanonEquivMemOK EB eqPtr wa :=
        canonEquivMemOK_frame hEq fun x hx1 _ => h32_of x (le_trans hEq300 hx1)
      have hFGa := fgMem_frame hFG fun x hx1 _ => h32_of x (le_trans h300 hx1)
      refine packPlan_mono le_rfl
        (ppl_run_nonempty hw hwa EB r cf L'' hd hL hd_pos b hnX h300 hlo hEnd
          hgLo hgHi hColLo hColHi hPhiLo hPhiHi hEq300 hEqHi hS1 hbS hbE hmD hmA
          ((ga dvCurNX (by decide)).trans hNX) ((ga dvCurL (by decide)).trans hLR)
          ((ga dvCurNumPos (by decide)).trans hPosR) (ga dvCurGraph (by decide))
          ((ga dvColArrPtr (by decide)).trans hColR) ((ga dvPhiArrPtr (by decide)).trans hPhiR)
          ((ga dvCurFg (by decide)).trans hFgR) ((ga dvEqTblPtr (by decide)).trans hEqR)
          ((ga dvHeap (by decide)).trans hHp) hGTa hPCa hEqa hFGa)
        fun w' _ ⟨planEnd, hHp', hPP, hpl_le, hend_le, hHdr, hPM, hV, fN⟩ => ?_
      have hSP := ppl_to_substPlanMem P EB.Esix (pt := ⟨hp0, cf.nX, L'', m⟩)
        hhp300 hpl_le hGEq hVEq hHdr hPM hV
      exact ⟨planEnd, hHp'.symm, hend_le, hPP, hSP,
        packPlanFr_trans (packPlanFr_of_ge32 ga) fN⟩
  obtain ⟨wm', rem', hev, hrem', hwm', planEnd, hpe, hpe_le, hPP, hSP, hfr⟩ := hrun rem hrem
  exact ⟨wm', rem', hp0, planEnd, hev, hrem', hwm', le_rfl, hpe, hpe_le, hPP, hSP, hfr⟩

end PackPlanTop

end Superlinear.CompressionBridge
