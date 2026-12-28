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

public import Superlinear.CompressionBridge.CompressionDiagPackPreParamsPart1
public import Superlinear.CompressionBridge.CompressionDiagPackPreParamsPart2

/-!
# Compression-to-Diag Parameter Builders for `canonPack` Moves 1–4

Re-exports `CompressionDiagPackPreParamsPart1` (shared size formulas, pure lemmas, subroutines,
`hBuildPackSt4Params`, and `hBuildPackSt1Params`) and `CompressionDiagPackPreParamsPart2`
(`hBuildPackSt3Params`), and defines `hBuildPackSt2Params` (Move 2, `canonPackSt2` /
`hBuildCoarsen`). Consumers only need to import this module.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ### §8: `hBuildPackSt2Params` (`canonPackSt2` / `hBuildCoarsen`) -/

/-- Stores 5 register values into `p, p+1, p+2, p+3, p+4`. -/
def packPreHStore5 (p s0 s1 s2 s3 s4 : ℕ) : MemStmt :=
  mSeqList
    [ hStoreTriple (eV p) (eV s0) (eV s1) (eV s2),
      hStore (eAdd (eV p) (eC 3)) (eV s3),
      hStore (eAdd (eV p) (eC 4)) (eV s4) ]

private lemma ppr_r_store5 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (p s0 s1 s2 s3 s4 : ℕ) {wm : ℕ → ℕ} {a v0 v1 v2 v3 v4 : ℕ}
    (hp : decide (32 ≤ p ∧ p < 300) = true)
    (h0 : decide (32 ≤ s0 ∧ s0 < 300) = true) (h1 : decide (32 ≤ s1 ∧ s1 < 300) = true)
    (h2 : decide (32 ≤ s2 ∧ s2 < 300) = true) (h3 : decide (32 ≤ s3 ∧ s3 < 300) = true)
    (h4 : decide (32 ≤ s4 ∧ s4 < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (ha300 : 300 ≤ a) (halt : a + 4 < 2 ^ w)
    (hv0 : wm s0 = v0) (hv1 : wm s1 = v1) (hv2 : wm s2 = v2)
    (hv3 : wm s3 = v3) (hv4 : wm s4 = v4) :
    packPre_Runs w R A u Dc (packPreHStore5 p s0 s1 s2 s3 s4) wm 640
      (fun wm' =>
        wm' a = v0 ∧ wm' (a + 1) = v1 ∧ wm' (a + 2) = v2 ∧
        wm' (a + 3) = v3 ∧ wm' (a + 4) = v4 ∧
        packPre_Fr [] (fun x => a ≤ x ∧ x < a + 5) wm wm') := by
  dsimp only [packPreHStore5, mSeqList]
  refine packPre_runs_le ?_ (by decide : 360 + (140 + 140) ≤ 640)
  refine packPre_runs_seq hw hwm
    (packPre_r_triple_vvv hw p s0 s1 s2 hp h0 h1 h2 hwm ha ha300 (by omega) hv0 hv1 hv2)
    fun w1 hw1 ⟨u0, u1, u2, ft1⟩ => ?_
  have hmt : ∀ x, a ≤ x ∧ x < a + 3 → 300 ≤ x := fun _ h => le_trans ha300 h.1
  have hreg : ∀ {s v}, decide (32 ≤ s ∧ s < 300) = true → wm s = v → w1 s = v := by
    intro s v hs hv
    have hs' := of_decide_eq_true hs
    exact (ft1 s hs'.1 (List.not_mem_nil) (fun hm => by have := hmt s hm; omega)).trans hv
  have ha1 := hreg hp ha
  refine packPre_runs_seq hw hw1
    (packPre_r_s_add_c_v hw p 3 s3 hp h3 hw1 ha1 (by omega) (hreg h3 hv3))
    fun w2 hw2 ⟨u3, f3⟩ => ?_
  refine packPre_runs_post
    (packPre_r_s_add_c_v hw p 4 s4 hp h4 hw2 (packPre_keepM f3 (by omega) hp ha1) halt
      (packPre_keepM f3 (by omega) h4 (hreg h4 hv4)))
    fun w3 ⟨u4, f4⟩ => ?_
  have hk : ∀ d < 3, w3 (a + d) = w1 (a + d) := fun d hd =>
    (f4 _ (by omega) (by omega)).trans (f3 _ (by omega) (by omega))
  refine ⟨(hk 0 (by decide)).trans u0, (hk 1 (by decide)).trans u1,
    (hk 2 (by decide)).trans u2, (f4 _ (by omega) (by omega)).trans u3, u4, ?_⟩
  have g1 : packPre_Fr [] (fun x => a ≤ x ∧ x < a + 5) wm w1 :=
    packPre_fr_mono ft1 rfl (fun _ h => ⟨h.1, by omega⟩)
  exact packPre_fr_mem (packPre_fr_mem g1 f3 ⟨by omega, by omega⟩) f4 ⟨by omega, by omega⟩

/-- Prologue A of `hBuildPackSt2Params`: computes `L'', nNP, nB, maskL'` and loads `FGMem` hdr. -/
def packPreSt2PreA (m : ℕ) : MemStmt :=
  mSeqList
    [ packPre_hGeomSizes m,
      hAssign dvWorkH (eShl (eC 1) (eV dvWorkG)),
      hAssign dvWorkH (eSub (eV dvWorkH) (eC 1)),
      hAssign dvP2 (eLoad (eV dvCurFg)),
      hAssign dvAux2 (eLoad (eAdd (eV dvCurFg) (eC 1))),
      hAssign dvAux0 (eLoad (eAdd (eV dvCurFg) (eC 2))),
      hAssign dvAux1 (eLoad (eAdd (eV dvCurFg) (eC 3))) ]

/-- Prologue B of `hBuildPackSt2Params`: lays out fixed-size arrays up to `cInfo`. -/
def packPreSt2PreB : MemStmt :=
  mSeqList
    [ hAssign dvP0 (eV dvHeap),
      hAssign dvP1 (eAdd (eV dvP0) (eV dvAux2)),
      hAssign dvWorkA (eAdd (eV dvP1) (eV dvAux2)),
      hAssign dvWorkB (eAdd (eV dvWorkA) (eMul (eV dvP2) (eC 2))),
      hAssign dvP3 (eAdd (eV dvWorkB) (eMul (eV dvP2) (eC 2))),
      hAssign dvWorkC (eAdd (eV dvP3) (eV dvAux2)) ]

/-- Pass 1 of `hBuildPackSt2Params`: scans `S1` arcs into `a1ToNtt`/`nttToA1`, sets `nC`, heap. -/
def packPreSt2Pass1 : MemStmt :=
  mSeqList
    [ hAssign dvAux3 (eC 0),
      hForRange dvI dvIBnd (eC 0) (eV dvAux2)
        (mSeqList
          [ hAssign dvTmp1 (eAdd (eV dvAux1) (eMul (eV dvI) (eC 3))),
            hAssign dvTmp2 (eLoad (eV dvTmp1)),
            hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
            hAssign dvTmp2 (eUlt (eV dvTmp2) (eV dvWorkE)),
            hAssign dvTmp3 (eUlt (eV dvTmp3) (eV dvWorkE)),
            hAssign dvTmp2 (eAnd (eV dvTmp2) (eV dvTmp3)),
            hIfZero (eV dvTmp2)
              (mSeqList
                [ hStore (eAdd (eV dvP1) (eV dvAux3)) (eV dvI),
                  hAssign dvAux3 (eAdd (eV dvAux3) (eC 1)),
                  hStore (eAdd (eV dvP0) (eV dvI)) (eV dvAux3) ])
              (hStore (eAdd (eV dvP0) (eV dvI)) (eC 0)) ]),
      hAssign dvTmpD (eAdd (eV dvWorkF) (eV dvAux3)),
      hAssign dvHeap (eAdd (eV dvWorkC) (eMul (eV dvTmpD) (eC 5))) ]

/-- Pass 2 head A: decodes bundle `dvI` into `t2, h, j, g, posBase, srcA`. -/
def packPreSt2P2HeadA (m : ℕ) : MemStmt :=
  mSeqList
    [ packPreHDecodeNP m,
      hAssign dvTmpE (eV dvTmp1),
      hAssign dvTmpC (eAnd (eV dvTmp1) (eC (2 ^ m - 1))),
      hAssign dvTmp1 (eShr (eV dvTmp1) (eC m)),
      packPreHPosBase m,
      packPreHEncodeNP m,
      hAssign dvTmpA (eV dvTmp1) ]

/-- Pass 2 head B: computes `dstB` in `dvTmpB` from `t2 = dvTmpE, j = dvTmp6, g = dvTmp7`. -/
def packPreSt2P2HeadB (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmpE (eAdd (eV dvCurGraph) (eMul (eV dvTmpE) (eC 6))),
      hAssign dvTmp1 (eLoad (eV dvTmpE)),
      hAssign dvTmp2 (eLoad (eAdd (eV dvTmpE) (eC 2))),
      hAssign dvTmp3 (eShr (eV dvTmp2) (eC (2 * m + 2))),
      hAssign dvTmp3 (eAnd (eV dvTmp3) (eC (lanePackJ (2 ^ m) - 1))),
      hAssign dvTmp6 (eXor (eV dvTmp6) (eV dvTmp3)),
      hAssign dvTmp3 (eShr (eV dvTmp2) (eC (lanePackBits m))),
      hAssign dvTmp7 (eXor (eV dvTmp7) (eV dvTmp3)),
      packPreHEncodeNP m,
      hAssign dvTmpB (eV dvTmp1) ]

/-- Pass 2 inner loop: emits thick-to-thick fine arcs and sums their widths for one bundle. -/
def packPreSt2P2Inner (m : ℕ) : MemStmt :=
  hForRange dvJ dvJBnd (eC 0) (eC (2 ^ (2 * m + 2)))
    (mSeqList
      [ hAssign dvTmp1 (eShr (eV dvJ) (eC m)),
        hAssign dvTmp2 (eAnd (eV dvJ) (eC (2 ^ m - 1))),
        hAssign dvTmp2 (eShl (eV dvTmp2) (eC (m + 2))),
        hAssign dvTmp2 (eAdd (eV dvTmp4) (eV dvTmp2)),
        hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvTmp1)),
        hAssign dvTmp2 (eShl (eV dvTmp2) (eC m)),
        hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvTmpC)),
        hAssign dvTmp3 (eLoad (eAdd (eV dvP0) (eV dvTmp2))),
        hIfZero (eV dvTmp3)
          (mSeqList
            [ hStore (eAdd (eV dvTmp5) (eV dvAcc1)) (eV dvTmp2),
              hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1)),
              hAssign dvTmp3 (eAdd (eV dvAux1) (eMul (eV dvTmp2) (eC 3))),
              hAssign dvTmp3 (eLoad (eAdd (eV dvTmp3) (eC 2))),
              hAssign dvAcc2 (eAdd (eV dvAcc2) (eV dvTmp3)) ])
          .nop ])

/-- Pass 2 of `hBuildPackSt2Params`: fills `cInfo` and `finePoolB` for all `nB` bundles. -/
def packPreSt2Pass2 (m : ℕ) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvWorkF)
    (mSeqList
      [ packPreSt2P2HeadA m,
        packPreSt2P2HeadB m,
        hAssign dvTmp5 (eShl (eV dvI) (eC (2 * m + 2))),
        hAssign dvTmp5 (eAdd (eV dvP3) (eV dvTmp5)),
        hAssign dvAcc1 (eC 0),
        hAssign dvAcc2 (eC 0),
        packPreSt2P2Inner m,
        hAssign dvTmp1 (eAdd (eV dvWorkC) (eMul (eV dvI) (eC 5))),
        packPreHStore5 dvTmp1 dvTmpA dvTmpB dvAcc2 dvTmp5 dvAcc1 ])

/-- Pass 3 of `hBuildPackSt2Params`: fills `cInfo` for all `nNTT` non-thick-to-thick arcs. -/
def packPreSt2Pass3 : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvAux3)
    (mSeqList
      [ hAssign dvTmp5 (eAdd (eV dvP1) (eV dvI)),
        hAssign dvTmp1 (eLoad (eV dvTmp5)),
        hAssign dvTmp1 (eAdd (eV dvAux1) (eMul (eV dvTmp1) (eC 3))),
        hAssign dvTmp2 (eLoad (eV dvTmp1)),
        hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
        hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))),
        hAssign dvTmp6 (eAdd (eV dvWorkF) (eV dvI)),
        hAssign dvTmp6 (eAdd (eV dvWorkC) (eMul (eV dvTmp6) (eC 5))),
        hAssign dvTmp7 (eC 1),
        packPreHStore5 dvTmp6 dvTmp2 dvTmp3 dvTmp4 dvTmp5 dvTmp7 ])

/-- Appends non-TT coarse-arc indices `nB + (a1ToNtt[a] - 1)` from a `2 * deg` slot array. -/
def packPreSt2EmitNonTT : MemStmt :=
  hForRange dvJ dvJBnd (eC 0) (eV dvTmp4)
    (mSeqList
      [ hAssign dvTmp1 (eAdd (eV dvTmp5) (eMul (eV dvJ) (eC 2))),
        hAssign dvTmp1 (eLoad (eV dvTmp1)),
        hAssign dvTmp2 (eLoad (eAdd (eV dvP0) (eV dvTmp1))),
        hIfZero (eV dvTmp2)
          .nop
          (mSeqList
            [ hAssign dvTmp2 (eSub (eV dvTmp2) (eC 1)),
              hAssign dvTmp2 (eAdd (eV dvWorkF) (eV dvTmp2)),
              hStore (eV dvHeap) (eV dvTmp2),
              hAssign dvHeap (eAdd (eV dvHeap) (eC 1)) ]) ])

/-- Emits the `2 ^ m` outgoing bundle indices of packed host `dvI` onto `dvHeap`. -/
def packPreSt2EmitOutB (m : ℕ) : MemStmt :=
  mSeqList
    [ packPreHDecodeNP m,
      hAssign dvTmpA (eV dvTmp1),
      hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m))
        (mSeqList
          [ hAssign dvTmp1 (eShl (eV dvTmpA) (eC m)),
            hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvJ)),
            packPreHEncodeNP m,
            hStore (eV dvHeap) (eV dvTmp1),
            hAssign dvHeap (eAdd (eV dvHeap) (eC 1)) ]) ]

/-- Emits the `2 ^ m` incoming bundle indices of packed host `dvI` onto `dvHeap`. -/
def packPreSt2EmitInB (m : ℕ) : MemStmt :=
  mSeqList
    [ packPreHDecodeNP m,
      hAssign dvTmpA (eV dvTmp1),
      hAssign dvTmpB (eV dvTmp6),
      hAssign dvTmpC (eV dvTmp7),
      hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m))
        (mSeqList
          [ hAssign dvTmp1 (eShl (eV dvTmpA) (eC m)),
            hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvJ)),
            hAssign dvTmp2 (eAdd (eV dvCurGraph) (eMul (eV dvTmp1) (eC 6))),
            hAssign dvTmp1 (eLoad (eAdd (eV dvTmp2) (eC 3))),
            hAssign dvTmp3 (eLoad (eAdd (eV dvTmp2) (eC 4))),
            hAssign dvTmp2 (eLoad (eAdd (eV dvTmp2) (eC 5))),
            hAssign dvTmp1 (eShl (eV dvTmp1) (eC m)),
            hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvTmp3)),
            hAssign dvTmp6 (eShr (eV dvTmp2) (eC (2 * m + 2))),
            hAssign dvTmp6 (eAnd (eV dvTmp6) (eC (lanePackJ (2 ^ m) - 1))),
            hAssign dvTmp6 (eXor (eV dvTmpB) (eV dvTmp6)),
            hAssign dvTmp7 (eShr (eV dvTmp2) (eC (lanePackBits m))),
            hAssign dvTmp7 (eXor (eV dvTmpC) (eV dvTmp7)),
            packPreHEncodeNP m,
            hStore (eV dvHeap) (eV dvTmp1),
            hAssign dvHeap (eAdd (eV dvHeap) (eC 1)) ]) ]

/-- Shared outer loop building `cOutHdr` (Pass 4) or `cInHdr` (Pass 5) and dynamic arc lists. -/
def packPreSt2SidePass (hdrSlot degOff slotOff : ℕ) (emitBundles : MemStmt) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvP2)
    (mSeqList
      [ hAssign dvAux4 (eV dvHeap),
        hIfZero (eUlt (eV dvI) (eV dvWorkE)) .nop emitBundles,
        hAssign dvTmp1 (eAdd (eV dvAux0) (eMul (eV dvI) (eC 5))),
        hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC degOff))),
        hAssign dvTmp5 (eLoad (eAdd (eV dvTmp1) (eC slotOff))),
        packPreSt2EmitNonTT,
        hAssign dvTmp1 (eSub (eV dvHeap) (eV dvAux4)),
        hAssign dvTmp2 (eAdd (eV hdrSlot) (eMul (eV dvI) (eC 2))),
        hStorePair (eV dvTmp2) (eV dvAux4) (eV dvTmp1) ])

/-- Parameter builder for `canonPackSt2` (`hBuildCoarsen` along `P.bundleGroup S`).
Reads `dvCurNX`, `dvCurL`, `dvCurGraph` (`SymGraphGeomMem`), `dvCurFg` (`FGMem` of `canonPackS1`),
and `dvHeap`. Sets `dvP2 := numV1`, `dvWorkA := cOutHdrPtr`, `dvWorkB := cInHdrPtr`,
`dvWorkC := cInfoPtr`, `dvTmpD := numC`, and advances `dvHeap`. -/
def hBuildPackSt2Params (m : ℕ) : MemStmt :=
  mSeqList
    [ packPreSt2PreA m,
      packPreSt2PreB,
      packPreSt2Pass1,
      packPreSt2Pass2 m,
      packPreSt2Pass3,
      packPreSt2SidePass dvWorkA 0 3 (packPreSt2EmitOutB m),
      packPreSt2SidePass dvWorkB 1 4 (packPreSt2EmitInB m) ]

private def ppr_st2PreAClobs : List ℕ :=
  [dvWorkG, dvWorkE, dvWorkF, dvWorkH, dvP2, dvAux2, dvAux0, dvAux1]

private def ppr_st2PreBClobs : List ℕ :=
  [dvP0, dvP1, dvWorkA, dvWorkB, dvP3, dvWorkC]

private def ppr_st2P1LClobs : List ℕ := [dvI, dvIBnd, dvAux3, dvTmp1, dvTmp2, dvTmp3]

private def ppr_st2P1Clobs : List ℕ :=
  [dvI, dvIBnd, dvAux3, dvTmpD, dvHeap, dvTmp1, dvTmp2, dvTmp3]

private def ppr_st2P2IClobs : List ℕ := [dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvAcc1, dvAcc2]

private def ppr_st2P2Clobs : List ℕ :=
  [dvI, dvIBnd, dvJ, dvJBnd, dvAcc1, dvAcc2,
   dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
   dvTmpA, dvTmpB, dvTmpC, dvTmpE]

private def ppr_st2P3Clobs : List ℕ :=
  [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7]

private def ppr_st2EmitBClobs : List ℕ :=
  [dvHeap, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp6, dvTmp7, dvTmpA, dvTmpB, dvTmpC]

private def ppr_st2EmitEClobs : List ℕ := [dvHeap, dvJ, dvJBnd, dvTmp1, dvTmp2]

private def ppr_st2SideClobs : List ℕ :=
  [dvHeap, dvI, dvIBnd, dvJ, dvJBnd, dvAux4,
   dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7,
   dvTmpA, dvTmpB, dvTmpC]

/-- Scalar slots clobbered by `hBuildPackSt2Params`. -/
def packPreSt2Clobs : List ℕ :=
  [dvHeap, dvP0, dvP1, dvP2, dvP3, dvTmpD,
   dvWorkA, dvWorkB, dvWorkC, dvWorkE, dvWorkF, dvWorkG, dvWorkH,
   dvAux0, dvAux1, dvAux2, dvAux3, dvAux4,
   dvI, dvIBnd, dvJ, dvJBnd, dvAcc1, dvAcc2,
   dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
   dvTmpA, dvTmpB, dvTmpC, dvTmpE]

/-- Every slot in `packPreSt2Clobs` lies in `[32, 300)`. -/
lemma packPreSt2Clobs_bounds : ∀ x ∈ packPreSt2Clobs, 32 ≤ x ∧ x < 300 := by decide

/-- `packPreSt2Clobs` is disjoint from all persistent scalar slots. -/
lemma packPreSt2Clobs_disjoint :
    ∀ x ∈ packPreSt2Clobs, packPreIsPersistent x = false := by decide

/-- Heap-word upper bound for `hBuildPackSt2Params m`. -/
def packPreSt2HeapSz (m nX L'' : ℕ) : ℕ :=
  4 * packPreNumV1 m nX L'' + 7 * packPreNumB m nX L'' + 10 * packPreNumA0 m nX L''

/-- Microstep fuel bound for `hBuildPackSt2Params m`. -/
def packPreSt2Cost (m nX L'' w : ℕ) : ℕ :=
  packPreNumA0 m nX L'' * (300 * w + 6000) +
    packPreNumB m nX L'' * (200 * w + 5500) +
    packPreNumV1 m nX L'' * ((canonPackDeg2 m + 1) * (300 * w + 6000)) +
    (300 * w + 4000)

/-- `AllSlotsLt` for `hBuildPackSt2Params`. -/
lemma hBuildPackSt2Params_allSlotsLt (w m : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) :
    (hBuildPackSt2Params m).AllSlotsLt (2 ^ w) := by
  have hG := packPre_hGeomSizes_slt w m h32 h300
  dsimp only [hBuildPackSt2Params, packPreSt2PreA, packPreSt2PreB, packPreSt2Pass1,
    packPreSt2Pass2, packPreSt2P2HeadA, packPreSt2P2HeadB, packPreSt2P2Inner,
    packPreSt2Pass3, packPreSt2SidePass, packPreSt2EmitOutB, packPreSt2EmitInB,
    packPreSt2EmitNonTT, packPreHStore5, packPreHDecodeNP, packPreHEncodeNP,
    packPreHPosBase, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_slt
    | with_reducible exact packPre_nop_slt
    | with_reducible exact hG
    | (with_reducible apply packPre_assign_slt h32 h300) <;> rfl
    | (with_reducible apply packPre_store_slt h32 h300) <;> rfl
    | (with_reducible apply packPre_pair_slt h32 h300) <;> rfl
    | (with_reducible apply packPre_triple_slt h32 h300) <;> rfl
    | (with_reducible apply packPre_if_slt h32 h300); rfl; rfl
    | (with_reducible apply packPre_for_slt h32 h300); rfl; rfl; rfl; rfl; rfl; rfl

/-- `maxConst` bound for `hBuildPackSt2Params`. -/
lemma hBuildPackSt2Params_maxConst {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (hBuildPackSt2Params m).maxConst < Bnd := by
  have h12 : 12 < Bnd := lt_trans (packColor_twelve_lt_lanePackJ m) hJ
  have h0 : 0 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have h2 : 2 < Bnd := by omega
  have hK : 2 ^ (2 * m + 2) < Bnd := lt_trans (packColor_two_pow_shift_lt_lanePackJ m) hJ
  have hSh : 2 * m + 2 < Bnd := lt_trans (packColor_shift_lt_lanePackJ m) hJ
  have hB : lanePackBits m < Bnd := lt_trans (packPre_bits_lt_J m) hJ
  have hLJ : packPreLogJ m < Bnd := lt_trans (packPre_logJ_lt_J m) hJ
  have hm : m < Bnd := lt_trans (packPre_m_lt_J m) hJ
  have hm2 : m + 2 < Bnd := lt_trans (packPre_m2_lt_J m) hJ
  have hd : 2 ^ m < Bnd := lt_trans (packPre_d_lt_J m) hJ
  have hd1 : 2 ^ m - 1 < Bnd := lt_of_le_of_lt (Nat.sub_le _ _) hd
  have hJ1 : lanePackJ (2 ^ m) - 1 < Bnd := lt_of_le_of_lt (Nat.sub_le _ _) hJ
  have hG := packPre_hGeomSizes_mc m hJ
  dsimp only [hBuildPackSt2Params, packPreSt2PreA, packPreSt2PreB, packPreSt2Pass1,
    packPreSt2Pass2, packPreSt2P2HeadA, packPreSt2P2HeadB, packPreSt2P2Inner,
    packPreSt2Pass3, packPreSt2SidePass, packPreSt2EmitOutB, packPreSt2EmitInB,
    packPreSt2EmitNonTT, packPreHStore5, packPreHDecodeNP, packPreHEncodeNP,
    packPreHPosBase, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_mc
    | with_reducible exact packPre_nop_mc h0
    | with_reducible exact hG
    | with_reducible apply packPre_assign_mc
    | with_reducible apply packPre_store_mc
    | with_reducible apply hStorePair_maxConst h1
    | with_reducible apply hStoreTriple_maxConst h2
    | with_reducible apply packPre_if_mc
    | with_reducible apply packPre_for_mc h1
    | with_reducible apply packPre_emc_bin
    | with_reducible apply packPre_emc_load
    | with_reducible exact packPre_emc_var h0
    | with_reducible exact packPre_emc_const hK
    | with_reducible exact packPre_emc_const hSh
    | with_reducible exact packPre_emc_const hB
    | with_reducible exact packPre_emc_const hLJ
    | with_reducible exact packPre_emc_const hm
    | with_reducible exact packPre_emc_const hm2
    | with_reducible exact packPre_emc_const hd
    | with_reducible exact packPre_emc_const hd1
    | with_reducible exact packPre_emc_const hJ1
    | (with_reducible apply packPre_emc_small h12); rfl

/-- `NoStoreOut` for `hBuildPackSt2Params`. -/
lemma hBuildPackSt2Params_noStoreOut (m : ℕ) :
    (hBuildPackSt2Params m).NoStoreOut = true := by
  have hG := packPre_hGeomSizes_nso m
  dsimp only [hBuildPackSt2Params, packPreSt2PreA, packPreSt2PreB, packPreSt2Pass1,
    packPreSt2Pass2, packPreSt2P2HeadA, packPreSt2P2HeadB, packPreSt2P2Inner,
    packPreSt2Pass3, packPreSt2SidePass, packPreSt2EmitOutB, packPreSt2EmitInB,
    packPreSt2EmitNonTT, packPreHStore5, packPreHDecodeNP, packPreHEncodeNP,
    packPreHPosBase, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_nso
    | with_reducible exact hG
    | with_reducible apply hForRange_noStoreOut
    | with_reducible apply hIfZero_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hStore_noStoreOut _ _
    | with_reducible exact hStorePair_noStoreOut _ _ _
    | with_reducible exact hStoreTriple_noStoreOut _ _ _ _
    | rfl

private lemma ppr_st2_preA {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {m nX L L'' fgPtr nV1 nA0 vTbl aTbl : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (hB_w : packPreNumB m nX L'' < 2 ^ w)
    (hfg300 : 300 ≤ fgPtr) (hfg_w : fgPtr + 4 < 2 ^ w)
    (hNX : wm dvCurNX = nX) (hLm : wm dvCurL = L) (hFg : wm dvCurFg = fgPtr)
    (hf0 : wm fgPtr = nV1) (hf1 : wm (fgPtr + 1) = nA0)
    (hf2 : wm (fgPtr + 2) = vTbl) (hf3 : wm (fgPtr + 3) = aTbl) :
    packPre_Runs w R A u Dc (packPreSt2PreA m) wm 1220
      (fun wm' =>
        wm' dvWorkG = L'' ∧ wm' dvWorkE = packPreNumNP m nX L'' ∧
        wm' dvWorkF = packPreNumB m nX L'' ∧ wm' dvWorkH = 2 ^ L'' - 1 ∧
        wm' dvP2 = nV1 ∧ wm' dvAux2 = nA0 ∧ wm' dvAux0 = vTbl ∧ wm' dvAux1 = aTbl ∧
        packPre_Fr ppr_st2PreAClobs (fun _ => False) wm wm') := by
  obtain ⟨_, hL'w, _, _, _, _, _, _, _⟩ := packPre_L_bounds hL h2L
  dsimp only [packPreSt2PreA, mSeqList]
  refine packPre_runs_le ?_ (by decide : 480 + (120 + (120 + (80 + (140 + (140 + 140))))) ≤ 1220)
  refine packPre_runs_seq hw hwm (packPre_eval_hGeomSizes hw hwm hL h2L hB_w hNX hLm)
    fun w1 hw1 ⟨hG, hE, hF, fr1⟩ => ?_
  have g1 : packPre_Fr ppr_st2PreAClobs (fun _ => False) wm w1 :=
    packPre_fr_mono fr1 rfl (fun _ h => h)
  refine packPre_runs_seq hw hw1 (packPre_r_a_pow2_v hw dvWorkH dvWorkG rfl hw1 hG hL'w)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPre_runs_seq hw hw2
    (packPre_r_a_sub_c hw dvWorkH dvWorkH 1 rfl hw2 v2 Nat.one_le_two_pow)
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have g3 := packPre_fr_reg (packPre_fr_reg g1 f2 rfl) f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_load_v hw dvP2 dvCurFg rfl hw3 (packPre_fr_getR0 g3 rfl hFg) (by omega)
      ((packPre_fr_getH g3 rfl hfg300 id).trans hf0))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have g4 := packPre_fr_reg g3 f4 rfl
  refine packPre_runs_seq hw hw4
    (packPre_r_a_load_add_c hw dvAux2 dvCurFg 1 rfl hw4 (packPre_fr_getR0 g4 rfl hFg)
      (by omega) (by omega) ((packPre_fr_getH g4 rfl (by omega) id).trans hf1))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have g5 := packPre_fr_reg g4 f5 rfl
  refine packPre_runs_seq hw hw5
    (packPre_r_a_load_add_c hw dvAux0 dvCurFg 2 rfl hw5 (packPre_fr_getR0 g5 rfl hFg)
      (by omega) (by omega) ((packPre_fr_getH g5 rfl (by omega) id).trans hf2))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  have g6 := packPre_fr_reg g5 f6 rfl
  refine packPre_runs_post
    (packPre_r_a_load_add_c hw dvAux1 dvCurFg 3 rfl hw6 (packPre_fr_getR0 g6 rfl hFg)
      (by omega) (by omega) ((packPre_fr_getH g6 rfl (by omega) id).trans hf3))
    fun w7 ⟨v7, f7⟩ => ?_
  have r37 : packPre_Fr [dvP2, dvAux2, dvAux0, dvAux1] (fun _ => False) w3 w7 :=
    packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ w3) f4 rfl) f5 rfl) f6 rfl) f7 rfl
  exact ⟨packPre_fr_getR0 r37 rfl (packPre_keep f3 rfl (packPre_keep f2 rfl hG)),
    packPre_fr_getR0 r37 rfl (packPre_keep f3 rfl (packPre_keep f2 rfl hE)),
    packPre_fr_getR0 r37 rfl (packPre_keep f3 rfl (packPre_keep f2 rfl hF)),
    packPre_fr_getR0 r37 rfl v3,
    packPre_keep f7 rfl (packPre_keep f6 rfl (packPre_keep f5 rfl v4)),
    packPre_keep f7 rfl (packPre_keep f6 rfl v5),
    packPre_keep f7 rfl v6, v7, packPre_fr_reg g6 f7 rfl⟩

private lemma ppr_st2_preB {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {hp0 nA0 nV1 : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hEnd : hp0 + 3 * nA0 + 4 * nV1 < 2 ^ w)
    (hHp : wm dvHeap = hp0) (hA2 : wm dvAux2 = nA0) (hP2 : wm dvP2 = nV1) :
    let nttP := hp0 + nA0
    let cOut := nttP + nA0
    let cIn := cOut + 2 * nV1
    let fPool := cIn + 2 * nV1
    let cInfo := fPool + nA0
    packPre_Runs w R A u Dc packPreSt2PreB wm (132 * w + 830)
      (fun wm' =>
        wm' dvP0 = hp0 ∧ wm' dvP1 = nttP ∧ wm' dvWorkA = cOut ∧
        wm' dvWorkB = cIn ∧ wm' dvP3 = fPool ∧ wm' dvWorkC = cInfo ∧
        packPre_Fr ppr_st2PreBClobs (fun _ => False) wm wm') := by
  intro nttP cOut cIn fPool cInfo
  dsimp only [packPreSt2PreB, mSeqList]
  refine packPre_runs_le ?_
    (le_of_eq (by ring) : 50 + (120 + (120 + ((66 * w + 210) + ((66 * w + 210) + 120)))) ≤
      132 * w + 830)
  refine packPre_runs_seq hw hwm (packPre_r_a_v hw dvP0 dvHeap rfl hwm hHp)
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have g1 := packPre_fr_reg (packPre_fr_refl ppr_st2PreBClobs (fun _ => False) wm) f1 rfl
  refine packPre_runs_seq hw hw1
    (packPre_r_a_add_v hw dvP1 dvP0 dvAux2 rfl rfl hw1 v1
      (packPre_fr_getR0 g1 rfl hA2) (by omega))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have g2 := packPre_fr_reg g1 f2 rfl
  refine packPre_runs_seq hw hw2
    (packPre_r_a_add_v hw dvWorkA dvP1 dvAux2 rfl rfl hw2 v2
      (packPre_fr_getR0 g2 rfl hA2) (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have g3 := packPre_fr_reg g2 f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_add_mul_c hw dvWorkB dvWorkA dvP2 2 rfl rfl (by decide) hw3 v3
      (packPre_fr_getR0 g3 rfl hP2) (by omega))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have g4 := packPre_fr_reg g3 f4 rfl
  refine packPre_runs_seq hw hw4
    (packPre_r_a_add_mul_c hw dvP3 dvWorkB dvP2 2 rfl rfl (by decide) hw4 v4
      (packPre_fr_getR0 g4 rfl hP2) (by omega))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have g5 := packPre_fr_reg g4 f5 rfl
  refine packPre_runs_post
    (packPre_r_a_add_v hw dvWorkC dvP3 dvAux2 rfl rfl hw5 v5
      (packPre_fr_getR0 g5 rfl hA2) (by omega))
    fun w6 ⟨v6, f6⟩ => ?_
  exact ⟨packPre_keep f6 rfl (packPre_keep f5 rfl (packPre_keep f4 rfl
      (packPre_keep f3 rfl (packPre_keep f2 rfl v1)))),
    packPre_keep f6 rfl (packPre_keep f5 rfl (packPre_keep f4 rfl (packPre_keep f3 rfl v2))),
    packPre_keep f6 rfl (packPre_keep f5 rfl (packPre_keep f4 rfl v3)),
    packPre_keep f6 rfl (packPre_keep f5 rfl v4),
    packPre_keep f6 rfl v5, v6, packPre_fr_reg g5 f6 rfl⟩

private def ppr_st2NttFn (wm : ℕ → ℕ) (aTbl nNP nA0 : ℕ) (a : Fin nA0) : Option ℕ :=
  if wm (aTbl + 3 * a.val) < nNP ∧ wm (aTbl + 3 * a.val + 1) < nNP then none else some a.val

private lemma ppr_st2_pass1_loop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {aTbl a1P nttP nNP nA0 : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha300 : 300 ≤ aTbl) (ha_le : aTbl + 3 * nA0 ≤ a1P)
    (ha1_le : a1P + nA0 ≤ nttP) (hntt_w : nttP + nA0 < 2 ^ w)
    (hA1 : wm dvAux1 = aTbl) (hA2 : wm dvAux2 = nA0) (hA3 : wm dvAux3 = 0)
    (hWE : wm dvWorkE = nNP) (hP0 : wm dvP0 = a1P) (hP1 : wm dvP1 = nttP) :
    let nttL := (List.finRange nA0).filterMap (ppr_st2NttFn wm aTbl nNP nA0)
    packPre_Runs w R A u Dc
      (hForRange dvI dvIBnd (eC 0) (eV dvAux2)
        (mSeqList
          [ hAssign dvTmp1 (eAdd (eV dvAux1) (eMul (eV dvI) (eC 3))),
            hAssign dvTmp2 (eLoad (eV dvTmp1)),
            hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
            hAssign dvTmp2 (eUlt (eV dvTmp2) (eV dvWorkE)),
            hAssign dvTmp3 (eUlt (eV dvTmp3) (eV dvWorkE)),
            hAssign dvTmp2 (eAnd (eV dvTmp2) (eV dvTmp3)),
            hIfZero (eV dvTmp2)
              (mSeqList
                [ hStore (eAdd (eV dvP1) (eV dvAux3)) (eV dvI),
                  hAssign dvAux3 (eAdd (eV dvAux3) (eC 1)),
                  hStore (eAdd (eV dvP0) (eV dvI)) (eV dvAux3) ])
              (hStore (eAdd (eV dvP0) (eV dvI)) (eC 0)) ]))
      wm (150 + nA0 * (66 * w + 1260 + 174))
      (fun wm' =>
        wm' dvAux3 = nttL.length ∧
        (∀ k : Fin nttL.length, wm' (nttP + k.val) = nttL[k.val]'k.isLt) ∧
        (∀ a, a < nA0 →
          ((wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP) → wm' (a1P + a) = 0) ∧
          (¬ (wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP) →
            ∃ k : Fin nttL.length, nttL[k.val]'k.isLt = a ∧ wm' (a1P + a) = k.val + 1)) ∧
        packPre_Fr ppr_st2P1LClobs
          (fun x => (a1P ≤ x ∧ x < a1P + nA0) ∨ (nttP ≤ x ∧ x < nttP + nA0)) wm wm') := by
  intro nttL
  let f := ppr_st2NttFn wm aTbl nNP nA0
  let mod : ℕ → Prop := fun x => (a1P ≤ x ∧ x < a1P + nA0) ∨ (nttP ≤ x ∧ x < nttP + nA0)
  have hm300 : ∀ x, mod x → 300 ≤ x := fun _ h => by
    dsimp only [mod] at h; rcases h with h | h <;> omega
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun j wj =>
    let l := packPre_filterPref nA0 f j
    wj dvAux3 = l.length ∧
    (∀ k : Fin l.length, wj (nttP + k.val) = l[k.val]'k.isLt) ∧
    (∀ a, a < j →
      ((wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP) → wj (a1P + a) = 0) ∧
      (¬ (wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP) →
        ∃ k : Fin l.length, l[k.val]'k.isLt = a ∧ wj (a1P + a) = k.val + 1)) ∧
    packPre_Fr ppr_st2P1LClobs mod wm wj
  have hNS : (mSeqList
      [ hAssign dvTmp1 (eAdd (eV dvAux1) (eMul (eV dvI) (eC 3))),
        hAssign dvTmp2 (eLoad (eV dvTmp1)),
        hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
        hAssign dvTmp2 (eUlt (eV dvTmp2) (eV dvWorkE)),
        hAssign dvTmp3 (eUlt (eV dvTmp3) (eV dvWorkE)),
        hAssign dvTmp2 (eAnd (eV dvTmp2) (eV dvTmp3)),
        hIfZero (eV dvTmp2)
          (mSeqList
            [ hStore (eAdd (eV dvP1) (eV dvAux3)) (eV dvI),
              hAssign dvAux3 (eAdd (eV dvAux3) (eC 1)),
              hStore (eAdd (eV dvP0) (eV dvI)) (eV dvAux3) ])
          (hStore (eAdd (eV dvP0) (eV dvI)) (eC 0)) ]).NoStoreOut = true := by
    dsimp only [mSeqList]
    repeat' first
      | with_reducible apply packPre_seq_nso
      | with_reducible apply hIfZero_noStoreOut
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact hStore_noStoreOut _ _
  refine packPre_runs_post
    (packPre_r_for0_v hw dvI dvIBnd dvAux2 _ nA0 (66 * w + 1260) hwm
      rfl rfl rfl rfl rfl hA2 hNS Inv
      (fun j wa wb he ⟨h1, h2, h3, h4⟩ =>
        ⟨(he dvAux3 (by decide) (by decide) (by decide)).symm.trans h1,
          fun k => (packPre_he_heap he rfl rfl (by omega)).trans (h2 k),
          fun a ha => ⟨fun ht => (packPre_he_heap he rfl rfl (by omega)).trans ((h3 a ha).1 ht),
            fun hnt => let ⟨k, hk1, hk2⟩ := (h3 a ha).2 hnt
              ⟨k, hk1, (packPre_he_heap he rfl rfl (by omega)).trans hk2⟩⟩,
          packPre_he_fr he rfl rfl h4⟩)
      ⟨hA3, fun k => absurd k.isLt (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
      (fun a ha wk hwk hki hkb ⟨hcnt, hntt, ha1, hfr⟩ => ?_))
    (fun wm' hI => by
      dsimp only [Inv] at hI
      have hfull : packPre_filterPref nA0 f nA0 = nttL := packPre_filterPref_full nA0 f
      rw [hfull] at hI; exact hI)
  let l := packPre_filterPref nA0 f a
  have hllen : l.length ≤ a := packPre_filterPref_len_le nA0 f a
  dsimp only [mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by ring) :
    (66 * w + 210) + (80 + (140 + (120 + (120 + (120 + (50 + 420)))))) ≤ 66 * w + 1260)
  refine packPre_runs_seq hw hwk
    (packPre_r_a_add_mul_c hw dvTmp1 dvAux1 dvI 3 rfl rfl (by decide) hwk
      (packPre_fr_getR hfr hm300 rfl hA1) hki (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have hs_rd : w1 (aTbl + 3 * a) = wm (aTbl + 3 * a) :=
    (packPre_keepH f1 rfl (by omega)).trans
      (packPre_fr_getH hfr rfl (by omega) (by dsimp only [mod]; omega))
  refine packPre_runs_seq hw hw1
    (packPre_r_a_load_v hw dvTmp2 dvTmp1 rfl hw1 v1 (by omega) hs_rd)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have ht_rd : w2 (aTbl + 3 * a + 1) = wm (aTbl + 3 * a + 1) :=
    (packPre_keepH f2 rfl (by omega)).trans ((packPre_keepH f1 rfl (by omega)).trans
      (packPre_fr_getH hfr rfl (by omega) (by dsimp only [mod]; omega)))
  refine packPre_runs_seq hw hw2
    (packPre_r_a_load_add_c hw dvTmp3 dvTmp1 1 rfl hw2 (packPre_keep f2 rfl v1)
      (by omega) (by omega) ht_rd)
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have r3 : packPre_Fr [dvTmp1, dvTmp2, dvTmp3] (fun _ => False) wk w3 :=
    packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ wk) f1 rfl) f2 rfl) f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_ult_v hw dvTmp2 dvTmp2 dvWorkE rfl rfl hw3 (packPre_keep f3 rfl v2)
      (packPre_fr_getR0 r3 rfl (packPre_fr_getR hfr hm300 rfl hWE)))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have r4 := packPre_fr_reg r3 f4 rfl
  refine packPre_runs_seq hw hw4
    (packPre_r_a_ult_v hw dvTmp3 dvTmp3 dvWorkE rfl rfl hw4 (packPre_keep f4 rfl v3)
      (packPre_fr_getR0 r4 rfl (packPre_fr_getR hfr hm300 rfl hWE)))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  refine packPre_runs_seq hw hw5
    (packPre_r_a_and_v hw dvTmp2 dvTmp2 dvTmp3 rfl rfl hw5 (packPre_keep f5 rfl v4) v5)
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  have r6 := packPre_fr_reg (packPre_fr_reg r4 f5 rfl) f6 rfl
  have hand_iff : ((if wm (aTbl + 3 * a) < nNP then 1 else 0) &&&
      (if wm (aTbl + 3 * a + 1) < nNP then 1 else 0)) = 0 ↔
      ¬ (wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP) := by
    by_cases h1 : wm (aTbl + 3 * a) < nNP <;>
      by_cases h2 : wm (aTbl + 3 * a + 1) < nNP <;> simp [h1, h2]
  refine packPre_r_ifZero_v hw dvTmp2 rfl hw6 v6 ?_ ?_
  · intro hz wa hwa hfa
    have hnotTT := hand_iff.mp hz
    have ra := packPre_fr_eq32 r6 hfa
    have haCnt : wa dvAux3 = l.length := packPre_fr_getR0 ra rfl hcnt
    have haI : wa dvI = a := packPre_fr_getR0 ra rfl hki
    refine packPre_runs_le ?_ (by decide : 150 + (120 + 150) ≤ 420)
    refine packPre_runs_seq hw hwa
      (packPre_r_s_add_v_v hw dvP1 dvAux3 dvI rfl rfl rfl hwa
        (packPre_fr_getR0 ra rfl (packPre_fr_getR hfr hm300 rfl hP1)) haCnt (by omega) haI)
      fun wb hwb ⟨ub, fb⟩ => ?_
    refine packPre_runs_seq hw hwb
      (packPre_r_a_add_c hw dvAux3 dvAux3 1 rfl hwb
        (packPre_keepM fb (by omega) rfl haCnt) (by omega))
      fun wc hwc ⟨vc, fc⟩ => ?_
    refine packPre_runs_post
      (packPre_r_s_add_v_v hw dvP0 dvI dvAux3 rfl rfl rfl hwc
        (packPre_keep fc rfl (packPre_keepM fb (by omega) rfl
          (packPre_fr_getR0 ra rfl (packPre_fr_getR hfr hm300 rfl hP0))))
        (packPre_keep fc rfl (packPre_keepM fb (by omega) rfl haI)) (by omega) vc)
      fun wd ⟨ud, fd⟩ => ?_
    have hfs : f ⟨a, ha⟩ = some a := by dsimp only [f, ppr_st2NttFn]; rw [if_neg hnotTT]
    have hstep := packPre_filterPref_succ_some ha hfs
    refine ⟨packPre_keepM fd (by omega) rfl (packPre_keep fc rfl
        (packPre_keepM fb (by omega) rfl haI)),
      packPre_keepM fd (by omega) rfl (packPre_keep fc rfl
        (packPre_keepM fb (by omega) rfl (packPre_fr_getR0 ra rfl hkb))), ?_⟩
    dsimp only [Inv]; rw [hstep]
    have hfr_d := packPre_fr_mem (packPre_fr_reg (packPre_fr_mem
      (packPre_fr_trans hfr ra rfl (fun _ h => h.elim))
      fb (Or.inr ⟨by omega, by omega⟩)) fc rfl) fd (Or.inl ⟨by omega, by omega⟩)
    refine ⟨by rw [List.length_append, List.length_singleton]
               exact packPre_keepM fd (by omega) rfl vc,
      fun k => ?_, fun a' ha' => ?_, hfr_d⟩
    · by_cases hk : k.val < l.length
      · rw [List.getElem_append_left hk]
        exact (fd _ (by omega) (by omega)).trans ((packPre_keepH fc rfl (by omega)).trans
          ((fb _ (by omega) (by omega)).trans
            ((packPre_fr_getH ra rfl (by omega) id).trans (hntt ⟨k.val, hk⟩))))
      · have hlen' : (packPre_filterPref nA0 f a ++ [a]).length = l.length + 1 := by
          rw [List.length_append, List.length_singleton]
        have hke : k.val = l.length := by have := k.isLt.trans_eq hlen'; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hk)]
        simp only [List.getElem_singleton, hke]
        exact (fd _ (by omega) (by omega)).trans ((packPre_keepH fc rfl (by omega)).trans ub)
    · by_cases hlt : a' < a
      · have hda : wd (a1P + a') = wk (a1P + a') :=
          (fd _ (by omega) (by omega)).trans ((packPre_keepH fc rfl (by omega)).trans
            ((fb _ (by omega) (by omega)).trans (packPre_fr_getH ra rfl (by omega) id)))
        refine ⟨fun ht => hda.trans ((ha1 a' hlt).1 ht), fun hnt => ?_⟩
        obtain ⟨k, hk1, hk2⟩ := (ha1 a' hlt).2 hnt
        have hk_lt : k.val < (packPre_filterPref nA0 f a ++ [a]).length := by
          rw [List.length_append]; exact lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)
        refine ⟨⟨k.val, hk_lt⟩, ?_, hda.trans hk2⟩
        dsimp only; rw [List.getElem_append_left k.isLt]; exact hk1
      · have hae : a' = a := by omega
        subst hae
        refine ⟨fun ht => absurd ht hnotTT, fun _ => ?_⟩
        refine ⟨⟨l.length, by simp [l]⟩, ?_, ud⟩
        dsimp only; rw [List.getElem_append_right le_rfl]; simp
  · intro hnz wa hwa hfa
    have hTT : wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP :=
      Classical.byContradiction fun h => hnz (hand_iff.mpr h)
    have ra := packPre_fr_eq32 r6 hfa
    have haI : wa dvI = a := packPre_fr_getR0 ra rfl hki
    refine packPre_runs_le ?_ (by decide : 150 ≤ 420)
    refine packPre_runs_post
      (packPre_r_s_add_v_c hw dvP0 dvI 0 rfl rfl hwa
        (packPre_fr_getR0 ra rfl (packPre_fr_getR hfr hm300 rfl hP0)) haI (by omega)
        (Nat.two_pow_pos w))
      fun wb ⟨ub, fb⟩ => ?_
    have hfn : f ⟨a, ha⟩ = none := by dsimp only [f, ppr_st2NttFn]; rw [if_pos hTT]
    have hstep := packPre_filterPref_succ_none ha hfn
    refine ⟨packPre_keepM fb (by omega) rfl haI,
      packPre_keepM fb (by omega) rfl (packPre_fr_getR0 ra rfl hkb), ?_⟩
    dsimp only [Inv]; rw [hstep]
    refine ⟨packPre_keepM fb (by omega) rfl (packPre_fr_getR0 ra rfl hcnt),
      fun k => (fb _ (by omega) (by omega)).trans
        ((packPre_fr_getH ra rfl (by omega) id).trans (hntt k)),
      fun a' ha' => ?_,
      packPre_fr_mem (packPre_fr_trans hfr ra rfl (fun _ h => h.elim))
        fb (Or.inl ⟨by omega, by omega⟩)⟩
    by_cases hlt : a' < a
    · have hba : wb (a1P + a') = wk (a1P + a') :=
        (fb _ (by omega) (by omega)).trans (packPre_fr_getH ra rfl (by omega) id)
      exact ⟨fun ht => hba.trans ((ha1 a' hlt).1 ht),
        fun hnt => let ⟨k, hk1, hk2⟩ := (ha1 a' hlt).2 hnt; ⟨k, hk1, hba.trans hk2⟩⟩
    · have hae : a' = a := by omega
      subst hae; exact ⟨fun _ => ub, fun hnt => absurd hTT hnt⟩

private lemma ppr_st2_pass1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {aTbl a1P nttP cInfo nNP nB nA0 : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha300 : 300 ≤ aTbl) (ha_le : aTbl + 3 * nA0 ≤ a1P)
    (ha1_le : a1P + nA0 ≤ nttP) (hntt_le : nttP + nA0 ≤ cInfo)
    (hci_w : cInfo + 5 * (nB + nA0) < 2 ^ w)
    (hA1 : wm dvAux1 = aTbl) (hA2 : wm dvAux2 = nA0)
    (hWE : wm dvWorkE = nNP) (hWF : wm dvWorkF = nB)
    (hP0 : wm dvP0 = a1P) (hP1 : wm dvP1 = nttP) (hWC : wm dvWorkC = cInfo) :
    let nttL := (List.finRange nA0).filterMap (ppr_st2NttFn wm aTbl nNP nA0)
    packPre_Runs w R A u Dc packPreSt2Pass1 wm (66 * w + 530 + nA0 * (66 * w + 1434))
      (fun wm' =>
        wm' dvAux3 = nttL.length ∧
        wm' dvTmpD = nB + nttL.length ∧
        wm' dvHeap = cInfo + 5 * (nB + nttL.length) ∧
        (∀ k : Fin nttL.length, wm' (nttP + k.val) = nttL[k.val]'k.isLt) ∧
        (∀ a, a < nA0 →
          ((wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP) → wm' (a1P + a) = 0) ∧
          (¬ (wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP) →
            ∃ k : Fin nttL.length, nttL[k.val]'k.isLt = a ∧ wm' (a1P + a) = k.val + 1)) ∧
        packPre_Fr ppr_st2P1Clobs
          (fun x => (a1P ≤ x ∧ x < a1P + nA0) ∨ (nttP ≤ x ∧ x < nttP + nA0)) wm wm') := by
  intro nttL
  have hlen_le : nttL.length ≤ nA0 := (List.length_filterMap_le _ _).trans (by simp)
  dsimp only [packPreSt2Pass1, mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by ring) :
    50 + ((150 + nA0 * (66 * w + 1260 + 174)) + (120 + (66 * w + 210))) ≤
      66 * w + 530 + nA0 * (66 * w + 1434))
  refine packPre_runs_seq hw hwm (packPre_r_a_c hw dvAux3 0 hwm (Nat.two_pow_pos w))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have hfn_eq : ppr_st2NttFn w1 aTbl nNP nA0 = ppr_st2NttFn wm aTbl nNP nA0 := by
    funext a; dsimp only [ppr_st2NttFn]
    rw [packPre_keepH f1 rfl (by omega), packPre_keepH f1 rfl (by omega)]
  refine packPre_runs_seq hw hw1
    (ppr_st2_pass1_loop hw hw1 ha300 ha_le ha1_le (by omega)
      (packPre_keep f1 rfl hA1) (packPre_keep f1 rfl hA2) v1
      (packPre_keep f1 rfl hWE) (packPre_keep f1 rfl hP0) (packPre_keep f1 rfl hP1))
    fun w2 hw2 ⟨h2cnt, h2ntt, h2a1, fr2⟩ => ?_
  rw [hfn_eq] at h2cnt h2ntt h2a1
  change w2 dvAux3 = nttL.length at h2cnt
  have hm2 : ∀ x, (a1P ≤ x ∧ x < a1P + nA0) ∨ (nttP ≤ x ∧ x < nttP + nA0) → 300 ≤ x :=
    fun _ h => by rcases h with h | h <;> omega
  refine packPre_runs_seq hw hw2
    (packPre_r_a_add_v hw dvTmpD dvWorkF dvAux3 rfl rfl hw2
      (packPre_fr_getR fr2 hm2 rfl (packPre_keep f1 rfl hWF)) h2cnt (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine packPre_runs_post
    (packPre_r_a_add_mul_c hw dvHeap dvWorkC dvTmpD 5 rfl rfl (by decide) hw3
      (packPre_keep f3 rfl (packPre_fr_getR fr2 hm2 rfl (packPre_keep f1 rfl hWC))) v3 (by omega))
    fun w4 ⟨v4, f4⟩ => ?_
  have h42 : ∀ x, 300 ≤ x → w4 x = w2 x := fun x hx =>
    (packPre_keepH f4 rfl hx).trans (packPre_keepH f3 rfl hx)
  refine ⟨packPre_keep f4 rfl (packPre_keep f3 rfl h2cnt), packPre_keep f4 rfl v3, v4,
    fun k => (h42 _ (by omega)).trans (h2ntt k), fun a ha => ?_, ?_⟩
  · have h1 := h2a1 a ha
    rw [packPre_keepH f1 rfl (by omega), packPre_keepH f1 rfl (by omega)] at h1
    exact ⟨fun ht => (h42 _ (by omega)).trans (h1.1 ht),
      fun hnt => let ⟨k, hk1, hk2⟩ := h1.2 hnt; ⟨k, hk1, (h42 _ (by omega)).trans hk2⟩⟩
  · have g1 := packPre_fr_reg (packPre_fr_refl ppr_st2P1Clobs
      (fun x => (a1P ≤ x ∧ x < a1P + nA0) ∨ (nttP ≤ x ∧ x < nttP + nA0)) wm) f1 rfl
    exact packPre_fr_reg (packPre_fr_reg
      (packPre_fr_trans g1 fr2 rfl (fun _ h => h)) f3 rfl) f4 rfl

private lemma ppr_st2_pass3 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {aTbl nttP cInfo nB nA0 nNTT : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha300 : 300 ≤ aTbl) (ha_le : aTbl + 3 * nA0 ≤ nttP)
    (hntt_le : nttP + nNTT ≤ cInfo) (hci_w : cInfo + 5 * (nB + nNTT) < 2 ^ w)
    (hntt_lt : ∀ k, k < nNTT → wm (nttP + k) < nA0)
    (hA1 : wm dvAux1 = aTbl) (hA3 : wm dvAux3 = nNTT)
    (hWF : wm dvWorkF = nB) (hP1 : wm dvP1 = nttP) (hWC : wm dvWorkC = cInfo) :
    packPre_Runs w R A u Dc packPreSt2Pass3 wm (150 + nNTT * (132 * w + 1790 + 174))
      (fun wm' =>
        (∀ k, k < nNTT →
          let a := wm (nttP + k)
          let r := cInfo + 5 * (nB + k)
          wm' r = wm (aTbl + 3 * a) ∧ wm' (r + 1) = wm (aTbl + 3 * a + 1) ∧
          wm' (r + 2) = wm (aTbl + 3 * a + 2) ∧ wm' (r + 3) = nttP + k ∧ wm' (r + 4) = 1) ∧
        packPre_Fr ppr_st2P3Clobs
          (fun x => cInfo + 5 * nB ≤ x ∧ x < cInfo + 5 * (nB + nNTT)) wm wm') := by
  have h1w : 1 < 2 ^ w := by have := packPre_512 hw; omega
  let mod : ℕ → Prop := fun x => cInfo + 5 * nB ≤ x ∧ x < cInfo + 5 * (nB + nNTT)
  have hm300 : ∀ x, mod x → 300 ≤ x := fun _ h => by dsimp only [mod] at h; omega
  let RowOK : (ℕ → ℕ) → ℕ → Prop := fun wk k =>
    let a := wm (nttP + k); let r := cInfo + 5 * (nB + k)
    wk r = wm (aTbl + 3 * a) ∧ wk (r + 1) = wm (aTbl + 3 * a + 1) ∧
    wk (r + 2) = wm (aTbl + 3 * a + 2) ∧ wk (r + 3) = nttP + k ∧ wk (r + 4) = 1
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun j wj =>
    (∀ k, k < j → RowOK wj k) ∧ packPre_Fr ppr_st2P3Clobs mod wm wj
  have hNS : (mSeqList
      [ hAssign dvTmp5 (eAdd (eV dvP1) (eV dvI)),
        hAssign dvTmp1 (eLoad (eV dvTmp5)),
        hAssign dvTmp1 (eAdd (eV dvAux1) (eMul (eV dvTmp1) (eC 3))),
        hAssign dvTmp2 (eLoad (eV dvTmp1)),
        hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
        hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))),
        hAssign dvTmp6 (eAdd (eV dvWorkF) (eV dvI)),
        hAssign dvTmp6 (eAdd (eV dvWorkC) (eMul (eV dvTmp6) (eC 5))),
        hAssign dvTmp7 (eC 1),
        packPreHStore5 dvTmp6 dvTmp2 dvTmp3 dvTmp4 dvTmp5 dvTmp7 ]).NoStoreOut = true := by
    dsimp only [packPreHStore5, mSeqList]
    repeat' first
      | with_reducible apply packPre_seq_nso
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact hStore_noStoreOut _ _
      | with_reducible exact hStoreTriple_noStoreOut _ _ _ _
  refine packPre_r_for0_v hw dvI dvIBnd dvAux3 _ nNTT (132 * w + 1790) hwm
    rfl rfl rfl rfl rfl hA3 hNS Inv
    (fun j wa wb he ⟨h1, h2⟩ =>
      ⟨fun k hk => by
        obtain ⟨r0, r1, r2, r3, r4⟩ := h1 k hk
        exact ⟨(packPre_he_heap he rfl rfl (by omega)).trans r0,
          (packPre_he_heap he rfl rfl (by omega)).trans r1,
          (packPre_he_heap he rfl rfl (by omega)).trans r2,
          (packPre_he_heap he rfl rfl (by omega)).trans r3,
          (packPre_he_heap he rfl rfl (by omega)).trans r4⟩,
        packPre_he_fr he rfl rfl h2⟩)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
    (fun k hk wk hwk hki hkb ⟨hprev, hfr⟩ => ?_)
  let a := wm (nttP + k)
  have ha_lt : a < nA0 := hntt_lt k hk
  let bodyC : List ℕ := [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7]
  dsimp only [mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by ring) :
    120 + (80 + ((66 * w + 210) + (80 + (140 + (140 + (120 + ((66 * w + 210) + (50 + 640)))))))) ≤
      132 * w + 1790)
  refine packPre_runs_seq hw hwk
    (packPre_r_a_add_v hw dvTmp5 dvP1 dvI rfl rfl hwk
      (packPre_fr_getR hfr hm300 rfl hP1) hki (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have r1 := packPre_fr_reg (packPre_fr_refl bodyC (fun _ => False) wk) f1 rfl
  have hrd : ∀ (wx : ℕ → ℕ), packPre_Fr bodyC (fun _ => False) wk wx →
      ∀ x, 300 ≤ x → x < cInfo → wx x = wm x := fun wx hrx x hx hlt =>
    (packPre_fr_getH hrx rfl hx id).trans
      (packPre_fr_getH hfr rfl hx (by dsimp only [mod]; omega))
  refine packPre_runs_seq hw hw1
    (packPre_r_a_load_v hw dvTmp1 dvTmp5 rfl hw1 v1 (by omega)
      (hrd w1 r1 (nttP + k) (by omega) (by omega)))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have r2 := packPre_fr_reg r1 f2 rfl
  refine packPre_runs_seq hw hw2
    (packPre_r_a_add_mul_c hw dvTmp1 dvAux1 dvTmp1 3 rfl rfl (by decide) hw2
      (packPre_fr_getR0 r2 rfl (packPre_fr_getR hfr hm300 rfl hA1)) v2 (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have r3 := packPre_fr_reg r2 f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_load_v hw dvTmp2 dvTmp1 rfl hw3 v3 (by omega)
      (hrd w3 r3 (aTbl + 3 * a) (by omega) (by omega)))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have r4 := packPre_fr_reg r3 f4 rfl
  refine packPre_runs_seq hw hw4
    (packPre_r_a_load_add_c hw dvTmp3 dvTmp1 1 rfl hw4 (packPre_keep f4 rfl v3)
      (by omega) (by omega) (hrd w4 r4 (aTbl + 3 * a + 1) (by omega) (by omega)))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have r5 := packPre_fr_reg r4 f5 rfl
  refine packPre_runs_seq hw hw5
    (packPre_r_a_load_add_c hw dvTmp4 dvTmp1 2 rfl hw5
      (packPre_keep f5 rfl (packPre_keep f4 rfl v3))
      (by omega) (by omega) (hrd w5 r5 (aTbl + 3 * a + 2) (by omega) (by omega)))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  have r6 := packPre_fr_reg r5 f6 rfl
  refine packPre_runs_seq hw hw6
    (packPre_r_a_add_v hw dvTmp6 dvWorkF dvI rfl rfl hw6
      (packPre_fr_getR0 r6 rfl (packPre_fr_getR hfr hm300 rfl hWF))
      (packPre_fr_getR0 r6 rfl hki) (by omega))
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  have r7 := packPre_fr_reg r6 f7 rfl
  refine packPre_runs_seq hw hw7
    (packPre_r_a_add_mul_c hw dvTmp6 dvWorkC dvTmp6 5 rfl rfl (by decide) hw7
      (packPre_fr_getR0 r7 rfl (packPre_fr_getR hfr hm300 rfl hWC)) v7 (by omega))
    fun w8 hw8 ⟨v8, f8⟩ => ?_
  refine packPre_runs_seq hw hw8 (packPre_r_a_c hw dvTmp7 1 hw8 h1w)
    fun w9 hw9 ⟨v9, f9⟩ => ?_
  have r9 := packPre_fr_reg (packPre_fr_reg r7 f8 rfl) f9 rfl
  have r69 : packPre_Fr [dvTmp6, dvTmp7] (fun _ => False) w6 w9 :=
    packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ w6) f7 rfl) f8 rfl) f9 rfl
  have h6T5 : w6 dvTmp5 = nttP + k :=
    packPre_keep f6 rfl (packPre_keep f5 rfl (packPre_keep f4 rfl
      (packPre_keep f3 rfl (packPre_keep f2 rfl v1))))
  refine packPre_runs_post
    (ppr_r_store5 hw dvTmp6 dvTmp2 dvTmp3 dvTmp4 dvTmp5 dvTmp7
      rfl rfl rfl rfl rfl rfl hw9 (packPre_keep f9 rfl v8) (by omega) (by omega)
      (packPre_fr_getR0 r69 rfl (packPre_keep f6 rfl (packPre_keep f5 rfl v4)))
      (packPre_fr_getR0 r69 rfl (packPre_keep f6 rfl v5))
      (packPre_fr_getR0 r69 rfl v6) (packPre_fr_getR0 r69 rfl h6T5) v9)
    fun w10 ⟨u0, u1, u2, u3, u4, fs10⟩ => ?_
  have hms : ∀ x, cInfo + 5 * (nB + k) ≤ x ∧ x < cInfo + 5 * (nB + k) + 5 → 300 ≤ x :=
    fun _ h => by omega
  refine ⟨packPre_fr_getR fs10 hms rfl (packPre_fr_getR0 r9 rfl hki),
    packPre_fr_getR fs10 hms rfl (packPre_fr_getR0 r9 rfl hkb),
    fun j hj => ?_,
    packPre_fr_trans (packPre_fr_trans hfr r9 rfl (fun _ h => h.elim))
      fs10 rfl (fun _ h => by dsimp only [mod]; omega)⟩
  by_cases hlt : j < k
  · obtain ⟨q0, q1, q2, q3, q4⟩ := hprev j hlt
    have hkj : ∀ d < 5, w10 (cInfo + 5 * (nB + j) + d) = wk (cInfo + 5 * (nB + j) + d) :=
      fun d hd => (packPre_fr_getH fs10 rfl (by omega) (by omega)).trans
        (packPre_fr_getH r9 rfl (by omega) id)
    exact ⟨(hkj 0 (by decide)).trans q0, (hkj 1 (by decide)).trans q1,
      (hkj 2 (by decide)).trans q2, (hkj 3 (by decide)).trans q3, (hkj 4 (by decide)).trans q4⟩
  · have : j = k := by omega
    subst this; exact ⟨u0, u1, u2, u3, u4⟩

private lemma ppr_st2_decodeNP_lt {m M L'' q : ℕ} (hq : q < packPreNumNP m M L'') :
    q &&& (2 ^ L'' - 1) < 2 ^ L'' ∧
    (q >>> L'') &&& (lanePackJ (2 ^ m) - 1) < lanePackJ (2 ^ m) ∧
    (q >>> L'') >>> packPreLogJ m < M := by
  have hg : q &&& (2 ^ L'' - 1) < 2 ^ L'' := by
    rw [packPre_and_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos L'')
  have hj : (q >>> L'') &&& (lanePackJ (2 ^ m) - 1) < lanePackJ (2 ^ m) := by
    rw [packPre_and_J_eq_mod]
    exact Nat.mod_lt _ (lt_trans (by decide : 0 < 12) (packColor_twelve_lt_lanePackJ m))
  have hnb : q >>> L'' < M * lanePackJ (2 ^ m) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (hq.trans_eq (Nat.mul_comm _ _))
  have hix : (q >>> L'') >>> packPreLogJ m < M := by
    rw [Nat.shiftRight_eq_div_pow, packPre_two_pow_logJ]
    exact Nat.div_lt_of_lt_mul (hnb.trans_eq (Nat.mul_comm _ _))
  exact ⟨hg, hj, hix⟩

private lemma ppr_st2_xor_J {m j sh : ℕ} (hj : j < lanePackJ (2 ^ m)) :
    j ^^^ ((sh >>> (2 * m + 2)) &&& (lanePackJ (2 ^ m) - 1)) < lanePackJ (2 ^ m) := by
  have hdj : (sh >>> (2 * m + 2)) &&& (lanePackJ (2 ^ m) - 1) < lanePackJ (2 ^ m) := by
    rw [packPre_and_J_eq_mod]
    exact Nat.mod_lt _ (lt_trans (by decide : 0 < 12) (packColor_twelve_lt_lanePackJ m))
  rw [← packPre_two_pow_logJ] at hj hdj ⊢
  exact Nat.xor_lt_two_pow hj hdj

private lemma ppr_st2_xor_L' {m L L'' g sh : ℕ} (hL : L = lanePackBits m + L'')
    (hg : g < 2 ^ L'') (hsh : sh < 2 ^ L) :
    g ^^^ (sh >>> lanePackBits m) < 2 ^ L'' := by
  have hdg : sh >>> lanePackBits m < 2 ^ L'' := by
    rw [Nat.shiftRight_eq_div_pow]
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, ← hL]; exact hsh
  exact Nat.xor_lt_two_pow hg hdg

private def ppr_st2CandA (m base h0 t : ℕ) : ℕ :=
  packPre_candV m base t * 2 ^ m + h0

private def ppr_st2FineFn (m : ℕ) (a1Fn : ℕ → ℕ) (base h0 : ℕ)
    (t : Fin (2 ^ (2 * m + 2))) : Option ℕ :=
  let a := ppr_st2CandA m base h0 t.val
  if a1Fn a = 0 then some a else none

private def ppr_st2FineList (m L L'' : ℕ) (a1Fn : ℕ → ℕ) (bi : ℕ) : List ℕ :=
  let g := bi &&& (2 ^ L'' - 1)
  let j := (bi >>> L'') &&& (lanePackJ (2 ^ m) - 1)
  let t2 := (bi >>> L'') >>> packPreLogJ m
  let h0 := t2 &&& (2 ^ m - 1)
  let ix := t2 >>> m
  let base := ix * 2 ^ L + j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m
  (List.finRange (2 ^ (2 * m + 2))).filterMap (ppr_st2FineFn m a1Fn base h0)

private def ppr_st2SrcA (m L'' bi : ℕ) : ℕ :=
  let g := bi &&& (2 ^ L'' - 1)
  let j := (bi >>> L'') &&& (lanePackJ (2 ^ m) - 1)
  let ix := ((bi >>> L'') >>> packPreLogJ m) >>> m
  (ix * lanePackJ (2 ^ m) + j) * 2 ^ L'' + g

private def ppr_st2DstB (m L'' : ℕ) (wm : ℕ → ℕ) (graphP bi : ℕ) : ℕ :=
  let g := bi &&& (2 ^ L'' - 1)
  let j := (bi >>> L'') &&& (lanePackJ (2 ^ m) - 1)
  let t2 := (bi >>> L'') >>> packPreLogJ m
  let iy := wm (graphP + 6 * t2)
  let sh := wm (graphP + 6 * t2 + 2)
  let dj := (sh >>> (2 * m + 2)) &&& (lanePackJ (2 ^ m) - 1)
  let dg := sh >>> lanePackBits m
  (iy * lanePackJ (2 ^ m) + (j ^^^ dj)) * 2 ^ L'' + (g ^^^ dg)

private def ppr_st2P2HAClobs : List ℕ :=
  [dvTmp1, dvTmp4, dvTmp6, dvTmp7, dvTmp8, dvTmpA, dvTmpC, dvTmpE]

private def ppr_st2P2HBClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp6, dvTmp7, dvTmpB, dvTmpE]

private lemma ppr_st2_p2_headA {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {nX L L'' bi : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (hbi : bi < packPreNumB m nX L'')
    (hNP_w : packPreNumNP m nX L'' < 2 ^ w) (hV0_w : nX * 2 ^ L < 2 ^ w)
    (hI : wm dvI = bi) (hWG : wm dvWorkG = L'')
    (hWH : wm dvWorkH = 2 ^ L'' - 1) (hLm : wm dvCurL = L) :
    let g := bi &&& (2 ^ L'' - 1)
    let j := (bi >>> L'') &&& (lanePackJ (2 ^ m) - 1)
    let t2 := (bi >>> L'') >>> packPreLogJ m
    let h0 := t2 &&& (2 ^ m - 1)
    let ix := t2 >>> m
    packPre_Runs w R A u Dc (packPreSt2P2HeadA m) wm 1900
      (fun wm' =>
        wm' dvTmp7 = g ∧ wm' dvTmp6 = j ∧ wm' dvTmpE = t2 ∧ wm' dvTmpC = h0 ∧
        wm' dvTmp4 = ix * 2 ^ L + j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m ∧
        wm' dvTmpA = ppr_st2SrcA m L'' bi ∧
        packPre_Fr ppr_st2P2HAClobs (fun _ => False) wm wm') := by
  intro g j t2 h0 ix
  obtain ⟨hLw, hL'w, _, hLJw, _, _, hmw, hJh, _⟩ := packPre_L_bounds hL h2L
  have hJw : lanePackJ (2 ^ m) < 2 ^ w :=
    lt_of_lt_of_le hJh (Nat.pow_le_pow_right (by decide) (by omega))
  have hdw : 2 ^ m - 1 < 2 ^ w :=
    lt_of_le_of_lt (Nat.sub_le _ _) ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hmw)
  obtain ⟨hg, hj, ht2⟩ := ppr_st2_decodeNP_lt (M := nX * 2 ^ m) hbi
  have hix : ix < nX := by
    dsimp only [ix]; rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (ht2.trans_eq (Nat.mul_comm _ _))
  dsimp only [packPreSt2P2HeadA, mSeqList]
  refine packPre_runs_le ?_ (by decide : 480 + (50 + (120 + (120 + (600 + (480 + 50))))) ≤ 1900)
  refine packPre_runs_seq hw hwm
    (packPre_eval_decodeNP hw m hwm hL'w hLJw hJw hI hWG hWH)
    fun w1 hw1 ⟨v1g, v1j, v1t, fd1⟩ => ?_
  have g1 : packPre_Fr ppr_st2P2HAClobs (fun _ => False) wm w1 :=
    packPre_fr_monoB fd1 rfl (fun _ h => h)
  refine packPre_runs_seq hw hw1 (packPre_r_a_v hw dvTmpE dvTmp1 rfl hw1 v1t)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPre_runs_seq hw hw2
    (packPre_r_a_and_c hw dvTmpC dvTmp1 (2 ^ m - 1) rfl hw2 (packPre_keep f2 rfl v1t) hdw)
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine packPre_runs_seq hw hw3
    (packPre_r_a_shr_c hw dvTmp1 dvTmp1 m rfl hw3
      (packPre_keep f3 rfl (packPre_keep f2 rfl v1t)) hmw)
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have g4 := packPre_fr_reg (packPre_fr_reg (packPre_fr_reg g1 f2 rfl) f3 rfl) f4 rfl
  have h4j : w4 dvTmp6 = j :=
    packPre_keep f4 rfl (packPre_keep f3 rfl (packPre_keep f2 rfl v1j))
  have h4g : w4 dvTmp7 = g :=
    packPre_keep f4 rfl (packPre_keep f3 rfl (packPre_keep f2 rfl v1g))
  refine packPre_runs_seq hw hw4
    (packPre_eval_posBase hw m hw4 hL hLw hix hj hg hV0_w v4 h4j h4g
      (packPre_fr_getR0 g4 rfl hLm))
    fun w5 hw5 ⟨v5, fp5⟩ => ?_
  have g5 := packPre_fr_transB g4 fp5 rfl (fun _ h => h)
  refine packPre_runs_seq hw hw5
    (packPre_eval_encodeNP hw m hw5 hL'w hLJw hix hj hg hNP_w
      (packPre_fr_getR0 fp5 rfl v4) (packPre_fr_getR0 fp5 rfl h4j)
      (packPre_fr_getR0 fp5 rfl h4g) (packPre_fr_getR0 g5 rfl hWG))
    fun w6 hw6 ⟨v6, fe6⟩ => ?_
  refine packPre_runs_post (packPre_r_a_v hw dvTmpA dvTmp1 rfl hw6 v6)
    fun w7 ⟨v7, f7⟩ => ?_
  have r47 : packPre_Fr [dvTmp1, dvTmp4, dvTmp8, dvTmpA] (fun _ => False) w4 w7 :=
    packPre_fr_reg (packPre_fr_transB (packPre_fr_monoB fp5 rfl (fun _ h => h))
      fe6 rfl (fun _ h => h)) f7 rfl
  exact ⟨packPre_fr_getR0 r47 rfl h4g, packPre_fr_getR0 r47 rfl h4j,
    packPre_fr_getR0 r47 rfl (packPre_keep f4 rfl (packPre_keep f3 rfl v2)),
    packPre_fr_getR0 r47 rfl (packPre_keep f4 rfl v3),
    packPre_keep f7 rfl (packPre_fr_getR0 fe6 rfl v5), v7,
    packPre_fr_reg (packPre_fr_transB g5 fe6 rfl (fun _ h => h)) f7 rfl⟩

private lemma ppr_st2_p2_headB {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {nX L L'' graphP t2 j g : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (ht2 : t2 < nX * 2 ^ m) (hj : j < lanePackJ (2 ^ m)) (hg : g < 2 ^ L'')
    (hgr300 : 300 ≤ graphP) (hgr_w : graphP + 6 * (nX * 2 ^ m) < 2 ^ w)
    (hiy : wm (graphP + 6 * t2) < nX) (hsh : wm (graphP + 6 * t2 + 2) < 2 ^ L)
    (hNP_w : packPreNumNP m nX L'' < 2 ^ w)
    (hCG : wm dvCurGraph = graphP) (hWG : wm dvWorkG = L'')
    (hTE : wm dvTmpE = t2) (hT6 : wm dvTmp6 = j) (hT7 : wm dvTmp7 = g) :
    let iy := wm (graphP + 6 * t2)
    let sh := wm (graphP + 6 * t2 + 2)
    let dj := (sh >>> (2 * m + 2)) &&& (lanePackJ (2 ^ m) - 1)
    let dg := sh >>> lanePackBits m
    packPre_Runs w R A u Dc (packPreSt2P2HeadB m) wm (66 * w + 1560)
      (fun wm' =>
        wm' dvTmpB = (iy * lanePackJ (2 ^ m) + (j ^^^ dj)) * 2 ^ L'' + (g ^^^ dg) ∧
        packPre_Fr ppr_st2P2HBClobs (fun _ => False) wm wm') := by
  intro iy sh dj dg
  obtain ⟨_, hL'w, hBw, hLJw, hShw, _, _, hJh, _⟩ := packPre_L_bounds hL h2L
  have hJ1w : lanePackJ (2 ^ m) - 1 < 2 ^ w :=
    lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_lt_of_le hJh (Nat.pow_le_pow_right (by decide) (by omega)))
  have hrow_lt : graphP + 6 * t2 + 2 < 2 ^ w :=
    lt_of_lt_of_le (packPre_idx_lt ht2 (by decide : 2 < 6) le_rfl) (Nat.le_of_lt hgr_w)
  have hj' : j ^^^ dj < lanePackJ (2 ^ m) := ppr_st2_xor_J hj
  have hg' : g ^^^ dg < 2 ^ L'' := ppr_st2_xor_L' hL hg hsh
  dsimp only [packPreSt2P2HeadB, mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by ring) :
    (66 * w + 210) + (80 + (140 + (120 + (120 + (120 + (120 + (120 + (480 + 50)))))))) ≤
      66 * w + 1560)
  refine packPre_runs_seq hw hwm
    (packPre_r_a_add_mul_c hw dvTmpE dvCurGraph dvTmpE 6 rfl rfl (by decide) hwm
      hCG hTE (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine packPre_runs_seq hw hw1
    (packPre_r_a_load_v hw dvTmp1 dvTmpE rfl hw1 v1 (by omega)
      (packPre_keepH f1 rfl (by omega)))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPre_runs_seq hw hw2
    (packPre_r_a_load_add_c hw dvTmp2 dvTmpE 2 rfl hw2 (packPre_keep f2 rfl v1)
      (by omega) hrow_lt
      ((packPre_keepH f2 rfl (by omega)).trans (packPre_keepH f1 rfl (by omega))))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine packPre_runs_seq hw hw3
    (packPre_r_a_shr_c hw dvTmp3 dvTmp2 (2 * m + 2) rfl hw3 v3 hShw)
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine packPre_runs_seq hw hw4
    (packPre_r_a_and_c hw dvTmp3 dvTmp3 (lanePackJ (2 ^ m) - 1) rfl hw4 v4 hJ1w)
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have r05 : packPre_Fr [dvTmpE, dvTmp1, dvTmp2, dvTmp3] (fun _ => False) wm w5 :=
    packPre_fr_reg (packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ wm) f1 rfl) f2 rfl) f3 rfl) f4 rfl) f5 rfl
  refine packPre_runs_seq hw hw5
    (packPre_r_a_xor_v hw dvTmp6 dvTmp6 dvTmp3 rfl rfl hw5
      (packPre_fr_getR0 r05 rfl hT6) v5)
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  refine packPre_runs_seq hw hw6
    (packPre_r_a_shr_c hw dvTmp3 dvTmp2 (lanePackBits m) rfl hw6
      (packPre_keep f6 rfl (packPre_keep f5 rfl (packPre_keep f4 rfl v3))) hBw)
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  refine packPre_runs_seq hw hw7
    (packPre_r_a_xor_v hw dvTmp7 dvTmp7 dvTmp3 rfl rfl hw7
      (packPre_keep f7 rfl (packPre_keep f6 rfl (packPre_fr_getR0 r05 rfl hT7))) v7)
    fun w8 hw8 ⟨v8, f8⟩ => ?_
  have g8 : packPre_Fr ppr_st2P2HBClobs (fun _ => False) wm w8 :=
    packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
      (packPre_fr_monoB r05 rfl (fun _ h => h)) f6 rfl) f7 rfl) f8 rfl
  have r28 : packPre_Fr [dvTmp2, dvTmp3, dvTmp6, dvTmp7] (fun _ => False) w2 w8 :=
    packPre_fr_reg (packPre_fr_reg (packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ w2) f3 rfl) f4 rfl) f5 rfl) f6 rfl) f7 rfl) f8 rfl
  refine packPre_runs_seq hw hw8
    (packPre_eval_encodeNP hw m hw8 hL'w hLJw hiy hj' hg' hNP_w
      (packPre_fr_getR0 r28 rfl v2)
      (packPre_keep f8 rfl (packPre_keep f7 rfl v6)) v8
      (packPre_fr_getR0 g8 rfl hWG))
    fun w9 hw9 ⟨v9, fe9⟩ => ?_
  refine packPre_runs_post (packPre_r_a_v hw dvTmpB dvTmp1 rfl hw9 v9)
    fun w10 ⟨v10, f10⟩ => ?_
  exact ⟨v10, packPre_fr_reg (packPre_fr_transB g8 fe9 rfl (fun _ h => h)) f10 rfl⟩

private lemma ppr_st2_p2_inner {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {aTbl a1P fP base h0 nA0 : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hmw : m < w) (hm2w : m + 2 < w) (hKw : 2 ^ (2 * m + 2) < 2 ^ w)
    (ha300 : 300 ≤ aTbl) (ha_le : aTbl + 3 * nA0 ≤ a1P)
    (ha1_le : a1P + nA0 ≤ fP) (hf_w : fP + 2 ^ (2 * m + 2) < 2 ^ w)
    (hcand : ∀ t, t < 2 ^ (2 * m + 2) → ppr_st2CandA m base h0 t < nA0)
    (hsum_w : (((List.finRange (2 ^ (2 * m + 2))).filterMap
        (ppr_st2FineFn m (fun a => wm (a1P + a)) base h0)).map
        (fun a => wm (aTbl + 3 * a + 2))).sum < 2 ^ w)
    (hA1 : wm dvAux1 = aTbl) (hP0 : wm dvP0 = a1P)
    (hT4 : wm dvTmp4 = base) (hTC : wm dvTmpC = h0) (hT5 : wm dvTmp5 = fP)
    (hAc1 : wm dvAcc1 = 0) (hAc2 : wm dvAcc2 = 0) :
    let K := 2 ^ (2 * m + 2)
    let out := (List.finRange K).filterMap (ppr_st2FineFn m (fun a => wm (a1P + a)) base h0)
    packPre_Runs w R A u Dc (packPreSt2P2Inner m) wm (150 + K * (66 * w + 1780 + 174))
      (fun wm' =>
        wm' dvAcc1 = out.length ∧
        wm' dvAcc2 = (out.map (fun a => wm (aTbl + 3 * a + 2))).sum ∧
        (∀ i : Fin out.length, wm' (fP + i.val) = out[i.val]'i.isLt) ∧
        packPre_Fr ppr_st2P2IClobs (fun x => fP ≤ x ∧ x < fP + K) wm wm') := by
  intro K out
  let f := ppr_st2FineFn m (fun a => wm (a1P + a)) base h0
  let wt : ℕ → ℕ := fun a => wm (aTbl + 3 * a + 2)
  change fP + K < 2 ^ w at hf_w
  change (out.map wt).sum < 2 ^ w at hsum_w
  have hdw : 2 ^ m - 1 < 2 ^ w :=
    lt_of_le_of_lt (Nat.sub_le _ _) ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hmw)
  let mod : ℕ → Prop := fun x => fP ≤ x ∧ x < fP + K
  have hm300 : ∀ x, mod x → 300 ≤ x := fun _ h => by dsimp only [mod] at h; omega
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    let l := packPre_filterPref K f k
    wk dvAcc1 = l.length ∧
    wk dvAcc2 = (l.map wt).sum ∧
    (∀ i : Fin l.length, wk (fP + i.val) = l[i.val]'i.isLt) ∧
    packPre_Fr ppr_st2P2IClobs mod wm wk
  have hNS : (mSeqList
      [ hAssign dvTmp1 (eShr (eV dvJ) (eC m)),
        hAssign dvTmp2 (eAnd (eV dvJ) (eC (2 ^ m - 1))),
        hAssign dvTmp2 (eShl (eV dvTmp2) (eC (m + 2))),
        hAssign dvTmp2 (eAdd (eV dvTmp4) (eV dvTmp2)),
        hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvTmp1)),
        hAssign dvTmp2 (eShl (eV dvTmp2) (eC m)),
        hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvTmpC)),
        hAssign dvTmp3 (eLoad (eAdd (eV dvP0) (eV dvTmp2))),
        hIfZero (eV dvTmp3)
          (mSeqList
            [ hStore (eAdd (eV dvTmp5) (eV dvAcc1)) (eV dvTmp2),
              hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1)),
              hAssign dvTmp3 (eAdd (eV dvAux1) (eMul (eV dvTmp2) (eC 3))),
              hAssign dvTmp3 (eLoad (eAdd (eV dvTmp3) (eC 2))),
              hAssign dvAcc2 (eAdd (eV dvAcc2) (eV dvTmp3)) ])
          .nop ]).NoStoreOut = true := by
    dsimp only [mSeqList]
    repeat' first
      | with_reducible apply packPre_seq_nso
      | with_reducible apply hIfZero_noStoreOut
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact hStore_noStoreOut _ _
      | rfl
  refine packPre_runs_post
    (packPre_r_for0_c hw dvJ dvJBnd K _ (66 * w + 1780) hwm rfl rfl rfl hKw hNS Inv
      (fun k wa wb he ⟨h1, h2, h3, h4⟩ =>
        ⟨(he dvAcc1 (by decide) (by decide) (by decide)).symm.trans h1,
          (he dvAcc2 (by decide) (by decide) (by decide)).symm.trans h2,
          fun i => (packPre_he_heap he rfl rfl (by omega)).trans (h3 i),
          packPre_he_fr he rfl rfl h4⟩)
      ⟨hAc1, hAc2, fun i => absurd i.isLt (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
      (fun t ht wk hwk hkj hkb ⟨hcnt, hsum, hprev, hfr⟩ => ?_))
    (fun wm' hI => by
      dsimp only [Inv] at hI
      have hfull : packPre_filterPref K f K = out := packPre_filterPref_full K f
      rw [hfull] at hI; exact hI)
  let l := packPre_filterPref K f t
  have hllen : l.length ≤ t := packPre_filterPref_len_le K f t
  let v := packPre_candV m base t
  let a := ppr_st2CandA m base h0 t
  have ha_lt : a < nA0 := hcand t ht
  have hv_def : base + (t &&& (2 ^ m - 1)) * 2 ^ (m + 2) + (t >>> m) = v := rfl
  have ha_def : v * 2 ^ m + h0 = a := rfl
  have hv_le_vm : v ≤ v * 2 ^ m := Nat.le_mul_of_pos_right v (Nat.two_pow_pos m)
  have hfP_w : fP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hf_w
  have ha_w : a < 2 ^ w := by omega
  dsimp only [mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by ring) :
    120 + (120 + (120 + (120 + (120 + (120 + (120 + (150 + (50 + (66 * w + 740))))))))) ≤
      66 * w + 1780)
  refine packPre_runs_seq hw hwk (packPre_r_a_shr_c hw dvTmp1 dvJ m rfl hwk hkj hmw)
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine packPre_runs_seq hw hw1
    (packPre_r_a_and_c hw dvTmp2 dvJ (2 ^ m - 1) rfl hw1 (packPre_keep f1 rfl hkj) hdw)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPre_runs_seq hw hw2
    (packPre_r_a_shl_c hw dvTmp2 dvTmp2 (m + 2) rfl hw2 v2 hm2w (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have r3 : packPre_Fr [dvTmp1, dvTmp2, dvTmp3] (fun _ => False) wk w3 :=
    packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ wk) f1 rfl) f2 rfl) f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_add_v hw dvTmp2 dvTmp4 dvTmp2 rfl rfl hw3
      (packPre_fr_getR0 r3 rfl (packPre_fr_getR hfr hm300 rfl hT4)) v3 (by omega))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine packPre_runs_seq hw hw4
    (packPre_r_a_add_v hw dvTmp2 dvTmp2 dvTmp1 rfl rfl hw4 v4
      (packPre_keep f4 rfl (packPre_keep f3 rfl (packPre_keep f2 rfl v1))) (by omega))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  change w5 dvTmp2 = v at v5
  refine packPre_runs_seq hw hw5
    (packPre_r_a_shl_c hw dvTmp2 dvTmp2 m rfl hw5 v5 hmw (by omega))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  have r6 := packPre_fr_reg (packPre_fr_reg (packPre_fr_reg r3 f4 rfl) f5 rfl) f6 rfl
  refine packPre_runs_seq hw hw6
    (packPre_r_a_add_v hw dvTmp2 dvTmp2 dvTmpC rfl rfl hw6 v6
      (packPre_fr_getR0 r6 rfl (packPre_fr_getR hfr hm300 rfl hTC)) ha_w)
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  change w7 dvTmp2 = a at v7
  have r7 := packPre_fr_reg r6 f7 rfl
  have ha1_rd : w7 (a1P + a) = wm (a1P + a) :=
    (packPre_fr_getH r7 rfl (by omega) id).trans
      (packPre_fr_getH hfr rfl (by omega) (by dsimp only [mod]; omega))
  refine packPre_runs_seq hw hw7
    (packPre_r_a_load_add_v hw dvTmp3 dvP0 dvTmp2 rfl rfl hw7
      (packPre_fr_getR0 r7 rfl (packPre_fr_getR hfr hm300 rfl hP0)) v7
      (by omega) (by omega) ha1_rd)
    fun w8 hw8 ⟨v8, f8⟩ => ?_
  have r8 := packPre_fr_reg r7 f8 rfl
  refine packPre_r_ifZero_v hw dvTmp3 rfl hw8 v8 ?_ ?_
  · intro hz wa hwa hfa
    have ra := packPre_fr_eq32 r8 hfa
    have hfs : f ⟨t, ht⟩ = some a := by dsimp only [f, ppr_st2FineFn]; rw [if_pos hz]
    have hstep := packPre_filterPref_succ_some ht hfs
    have hsum_step : (l.map wt).sum + wt a < 2 ^ w := by
      have hmo := packPre_filterPref_sum_mono K f wt (Nat.succ_le_of_lt ht)
      rw [hstep, packPre_filterPref_full, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton] at hmo
      exact lt_of_le_of_lt hmo hsum_w
    have haAc1 : wa dvAcc1 = l.length := packPre_fr_getR0 ra rfl hcnt
    have haAc2 : wa dvAcc2 = (l.map wt).sum := packPre_fr_getR0 ra rfl hsum
    have haT2 : wa dvTmp2 = a := (hfa _ (by decide)).trans (packPre_keep f8 rfl v7)
    have hfPl_w : fP + l.length < 2 ^ w :=
      lt_trans (Nat.add_lt_add_left (lt_of_le_of_lt hllen ht) fP) hf_w
    refine packPre_runs_le ?_ (le_of_eq (by ring) :
      150 + (120 + ((66 * w + 210) + (140 + 120))) ≤ 66 * w + 740)
    refine packPre_runs_seq hw hwa
      (packPre_r_s_add_v_v hw dvTmp5 dvAcc1 dvTmp2 rfl rfl rfl hwa
        (packPre_fr_getR0 ra rfl (packPre_fr_getR hfr hm300 rfl hT5)) haAc1 hfPl_w haT2)
      fun wb hwb ⟨ub, fb⟩ => ?_
    refine packPre_runs_seq hw hwb
      (packPre_r_a_add_c hw dvAcc1 dvAcc1 1 rfl hwb
        (packPre_keepM fb (by omega) rfl haAc1)
        (lt_of_le_of_lt (Nat.succ_le_of_lt (lt_of_le_of_lt hllen ht)) hKw))
      fun wc hwc ⟨vc, fc⟩ => ?_
    refine packPre_runs_seq hw hwc
      (packPre_r_a_add_mul_c hw dvTmp3 dvAux1 dvTmp2 3 rfl rfl (by decide) hwc
        (packPre_keep fc rfl (packPre_keepM fb (by omega) rfl
          (packPre_fr_getR0 ra rfl (packPre_fr_getR hfr hm300 rfl hA1))))
        (packPre_keep fc rfl (packPre_keepM fb (by omega) rfl haT2)) (by omega))
      fun wd hwd ⟨vd, fd⟩ => ?_
    have hwt_rd : wd (aTbl + 3 * a + 2) = wt a :=
      (packPre_keepH fd rfl (by omega)).trans ((packPre_keepH fc rfl (by omega)).trans
        ((fb _ (by omega) (by omega)).trans
          ((packPre_fr_getH ra rfl (by omega) id).trans
            (packPre_fr_getH hfr rfl (by omega) (by dsimp only [mod]; omega)))))
    refine packPre_runs_seq hw hwd
      (packPre_r_a_load_add_c hw dvTmp3 dvTmp3 2 rfl hwd vd (by omega) (by omega) hwt_rd)
      fun we hwe ⟨ve, fe⟩ => ?_
    have heAc2 : we dvAcc2 = (l.map wt).sum :=
      packPre_keep fe rfl (packPre_keep fd rfl (packPre_keep fc rfl
        (packPre_keepM fb (by omega) rfl haAc2)))
    refine packPre_runs_post
      (packPre_r_a_add_v hw dvAcc2 dvAcc2 dvTmp3 rfl rfl hwe heAc2 ve hsum_step)
      fun wf ⟨vf, ff⟩ => ?_
    have rbf : packPre_Fr [dvAcc1, dvTmp3, dvAcc2] (fun _ => False) wb wf :=
      packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
        (packPre_fr_reg (packPre_fr_refl _ _ wb) fc rfl) fd rfl) fe rfl) ff rfl
    refine ⟨packPre_fr_getR0 rbf rfl
        (packPre_keepM fb (by omega) rfl (packPre_fr_getR0 ra rfl hkj)),
      packPre_fr_getR0 rbf rfl
        (packPre_keepM fb (by omega) rfl (packPre_fr_getR0 ra rfl hkb)), ?_⟩
    dsimp only [Inv]; rw [hstep]
    refine ⟨by rw [List.length_append, List.length_singleton]
               exact packPre_keep ff rfl (packPre_keep fe rfl (packPre_keep fd rfl vc)),
      by rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]; exact vf,
      fun i => ?_,
      packPre_fr_transB (packPre_fr_mem (packPre_fr_transB hfr ra rfl (fun _ h => h.elim))
        fb ⟨by omega, Nat.add_lt_add_left (lt_of_le_of_lt hllen ht) fP⟩)
        rbf rfl (fun _ h => h.elim)⟩
    by_cases hi : i.val < l.length
    · rw [List.getElem_append_left hi]
      exact (packPre_fr_getH rbf rfl (by omega) id).trans
        ((fb _ (by omega) (by omega)).trans
          ((packPre_fr_getH ra rfl (by omega) id).trans (hprev ⟨i.val, hi⟩)))
    · have hlen' : (packPre_filterPref K f t ++ [a]).length = l.length + 1 := by
        rw [List.length_append, List.length_singleton]
      have hie : i.val = l.length := by have := i.isLt.trans_eq hlen'; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hi)]
      simp only [List.getElem_singleton, hie]
      exact (packPre_fr_getH rbf rfl (by omega) id).trans ub
  · intro hnz wa hwa hfa
    refine packPre_runs_le (packPre_runs_post (packPre_r_nop hwa) fun wb hwb => ?_) (Nat.zero_le _)
    subst hwb
    have ra := packPre_fr_eq32 r8 hfa
    have hfn : f ⟨t, ht⟩ = none := by dsimp only [f, ppr_st2FineFn]; rw [if_neg hnz]
    have hstep := packPre_filterPref_succ_none ht hfn
    refine ⟨packPre_fr_getR0 ra rfl hkj, packPre_fr_getR0 ra rfl hkb, ?_⟩
    dsimp only [Inv]; rw [hstep]
    exact ⟨packPre_fr_getR0 ra rfl hcnt, packPre_fr_getR0 ra rfl hsum,
      fun i => (packPre_fr_getH ra rfl (by omega) id).trans (hprev i),
      packPre_fr_transB hfr ra rfl (fun _ h => h.elim)⟩

private lemma ppr_st2_pass2 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {nX L L'' graphP aTbl a1P fPool cInfo : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (hgr300 : 300 ≤ graphP) (hgr_le : graphP + 6 * (nX * 2 ^ m) ≤ fPool)
    (ha300 : 300 ≤ aTbl) (ha_le : aTbl + 3 * packPreNumA0 m nX L'' ≤ a1P)
    (ha1_le : a1P + packPreNumA0 m nX L'' ≤ fPool)
    (hfp_le : fPool + packPreNumA0 m nX L'' ≤ cInfo)
    (hci_w : cInfo + 5 * packPreNumB m nX L'' < 2 ^ w)
    (hGr : ∀ t, t < nX * 2 ^ m → wm (graphP + 6 * t) < nX ∧ wm (graphP + 6 * t + 2) < 2 ^ L)
    (hSum : ∀ bi, bi < packPreNumB m nX L'' →
      ((ppr_st2FineList m L L'' (fun a => wm (a1P + a)) bi).map
        (fun a => wm (aTbl + 3 * a + 2))).sum < 2 ^ w)
    (hLm : wm dvCurL = L) (hCG : wm dvCurGraph = graphP)
    (hWG : wm dvWorkG = L'') (hWH : wm dvWorkH = 2 ^ L'' - 1)
    (hWF : wm dvWorkF = packPreNumB m nX L'') (hA1 : wm dvAux1 = aTbl)
    (hP0 : wm dvP0 = a1P) (hP3 : wm dvP3 = fPool) (hWC : wm dvWorkC = cInfo) :
    let nB := packPreNumB m nX L''
    let nA0 := packPreNumA0 m nX L''
    let K := 2 ^ (2 * m + 2)
    let stepC := 132 * w + 4800 + K * (66 * w + 1954)
    packPre_Runs w R A u Dc (packPreSt2Pass2 m) wm (150 + nB * (stepC + 174))
      (fun wm' =>
        (∀ bi, bi < nB →
          let out := ppr_st2FineList m L L'' (fun a => wm (a1P + a)) bi
          let r := cInfo + 5 * bi
          wm' r = ppr_st2SrcA m L'' bi ∧
          wm' (r + 1) = ppr_st2DstB m L'' wm graphP bi ∧
          wm' (r + 2) = (out.map (fun a => wm (aTbl + 3 * a + 2))).sum ∧
          wm' (r + 3) = fPool + bi * K ∧
          wm' (r + 4) = out.length ∧
          ∀ i : Fin out.length, wm' (fPool + bi * K + i.val) = out[i.val]'i.isLt) ∧
        packPre_Fr ppr_st2P2Clobs
          (fun x => (fPool ≤ x ∧ x < fPool + nA0) ∨ (cInfo ≤ x ∧ x < cInfo + 5 * nB)) wm wm') := by
  intro nB nA0 K stepC
  change aTbl + 3 * nA0 ≤ a1P at ha_le
  change a1P + nA0 ≤ fPool at ha1_le
  change fPool + nA0 ≤ cInfo at hfp_le
  change cInfo + 5 * nB < 2 ^ w at hci_w
  obtain ⟨_, _, _, _, hShw, hm2w, hmw, hJh, _⟩ := packPre_L_bounds hL h2L
  have hKw : K < 2 ^ w := lt_trans (packColor_two_pow_shift_lt_lanePackJ m)
    (lt_of_lt_of_le hJh (Nat.pow_le_pow_right (by decide) (by omega)))
  have hA0_K : nB * K = nA0 := (packPre_numA0_eq m nX L'').symm
  have hA0_L : nX * 2 ^ L * 2 ^ m = nA0 := by
    dsimp only [nA0, packPreNumA0, packPreNumV0]; rw [hL]
  have hfp_w : fPool + nA0 < 2 ^ w :=
    lt_of_le_of_lt hfp_le (lt_of_le_of_lt (Nat.le_add_right _ _) hci_w)
  have hNP_w : packPreNumNP m nX L'' < 2 ^ w :=
    lt_of_le_of_lt (packPre_numNP_le_numB m nX L'') (by change nB < 2 ^ w; omega)
  have hV0_w : nX * 2 ^ L < 2 ^ w :=
    lt_of_le_of_lt ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)).trans_eq hA0_L)
      (lt_of_le_of_lt (Nat.le_add_left _ _) hfp_w)
  have hgr_w : graphP + 6 * (nX * 2 ^ m) < 2 ^ w :=
    lt_of_le_of_lt hgr_le (lt_of_le_of_lt (Nat.le_add_right _ _) hfp_w)
  have hfp300 : 300 ≤ fPool := by omega
  have hci300 : 300 ≤ cInfo := by omega
  let mod : ℕ → Prop := fun x => (fPool ≤ x ∧ x < fPool + nA0) ∨ (cInfo ≤ x ∧ x < cInfo + 5 * nB)
  have hm300 : ∀ x, mod x → 300 ≤ x := by
    rintro _ (⟨h, _⟩ | ⟨h, _⟩)
    · exact le_trans hfp300 h
    · exact le_trans hci300 h
  let outOf : ℕ → List ℕ := ppr_st2FineList m L L'' (fun a => wm (a1P + a))
  let wt : ℕ → ℕ := fun a => wm (aTbl + 3 * a + 2)
  let RowOK : (ℕ → ℕ) → ℕ → Prop := fun wk bi =>
    let r := cInfo + 5 * bi
    wk r = ppr_st2SrcA m L'' bi ∧ wk (r + 1) = ppr_st2DstB m L'' wm graphP bi ∧
    wk (r + 2) = ((outOf bi).map wt).sum ∧ wk (r + 3) = fPool + bi * K ∧
    wk (r + 4) = (outOf bi).length ∧
    ∀ i : Fin (outOf bi).length, wk (fPool + bi * K + i.val) = (outOf bi)[i.val]'i.isLt
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    (∀ bi, bi < k → RowOK wk bi) ∧ packPre_Fr ppr_st2P2Clobs mod wm wk
  have hNS : (mSeqList
      [ packPreSt2P2HeadA m, packPreSt2P2HeadB m,
        hAssign dvTmp5 (eShl (eV dvI) (eC (2 * m + 2))),
        hAssign dvTmp5 (eAdd (eV dvP3) (eV dvTmp5)),
        hAssign dvAcc1 (eC 0), hAssign dvAcc2 (eC 0),
        packPreSt2P2Inner m,
        hAssign dvTmp1 (eAdd (eV dvWorkC) (eMul (eV dvI) (eC 5))),
        packPreHStore5 dvTmp1 dvTmpA dvTmpB dvAcc2 dvTmp5 dvAcc1 ]).NoStoreOut = true := by
    dsimp only [packPreSt2P2HeadA, packPreSt2P2HeadB, packPreSt2P2Inner, packPreHStore5,
      packPreHDecodeNP, packPreHEncodeNP, packPreHPosBase, mSeqList]
    repeat' first
      | with_reducible apply packPre_seq_nso
      | with_reducible apply hForRange_noStoreOut
      | with_reducible apply hIfZero_noStoreOut
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact hStore_noStoreOut _ _
      | with_reducible exact hStoreTriple_noStoreOut _ _ _ _
      | rfl
  refine packPre_r_for0_v hw dvI dvIBnd dvWorkF _ nB stepC hwm rfl rfl rfl rfl rfl hWF hNS Inv
    (fun k wa wb he ⟨h1, h2⟩ =>
      ⟨fun bi hbi => by
        obtain ⟨r0, r1, r2, r3, r4, ri⟩ := h1 bi hbi
        exact ⟨(packPre_he_heap he rfl rfl (le_trans hci300 (Nat.le_add_right _ _))).trans r0,
          (packPre_he_heap he rfl rfl
            (le_trans hci300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))).trans r1,
          (packPre_he_heap he rfl rfl
            (le_trans hci300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))).trans r2,
          (packPre_he_heap he rfl rfl
            (le_trans hci300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))).trans r3,
          (packPre_he_heap he rfl rfl
            (le_trans hci300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))).trans r4,
          fun i => (packPre_he_heap he rfl rfl
            (le_trans hfp300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))).trans
              (ri i)⟩,
        packPre_he_fr he rfl rfl h2⟩)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
    (fun bi hbi wk hwk hki hkb ⟨hprev, hfr⟩ => ?_)
  let g := bi &&& (2 ^ L'' - 1)
  let j := (bi >>> L'') &&& (lanePackJ (2 ^ m) - 1)
  let t2 := (bi >>> L'') >>> packPreLogJ m
  let h0 := t2 &&& (2 ^ m - 1)
  let ix := t2 >>> m
  let base := ix * 2 ^ L + j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m
  obtain ⟨hg, hj, ht2⟩ := ppr_st2_decodeNP_lt (M := nX * 2 ^ m) hbi
  have hh0 : h0 < 2 ^ m := by
    dsimp only [h0]; rw [packPre_and_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos m)
  have hix : ix < nX := by
    dsimp only [ix]; rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (ht2.trans_eq (Nat.mul_comm _ _))
  have hbiK : bi * K + K ≤ nA0 := by
    rw [← hA0_K]
    calc bi * K + K = (bi + 1) * K := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ nB * K := Nat.mul_le_mul_right K hbi
  have hbiK_w : fPool + bi * K + K < 2 ^ w :=
    lt_of_le_of_lt (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hbiK fPool) hfp_w
  have hbiK_w0 : fPool + bi * K < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hbiK_w
  have hcand : ∀ t, t < K → ppr_st2CandA m base h0 t < nA0 := fun t ht =>
    (packPre_mul_add_lt (packPre_posBase_add_lt hL hix hj hg ht).2.2 hh0).trans_eq hA0_L
  let bodyC : List ℕ :=
    [dvJ, dvJBnd, dvAcc1, dvAcc2,
     dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
     dvTmpA, dvTmpB, dvTmpC, dvTmpE]
  have hwk_lo : ∀ x, 300 ≤ x → x < fPool → wk x = wm x := fun x hx hlt =>
    packPre_fr_getH hfr rfl hx (fun h => h.elim (fun a => Nat.not_le_of_lt hlt a.1)
      (fun a => Nat.not_le_of_lt (lt_of_lt_of_le hlt
        (le_trans (Nat.le_add_right _ _) hfp_le)) a.1))
  dsimp only [mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by dsimp only [stepC]; ring) :
    1900 + ((66 * w + 1560) + (120 + (120 + (50 + (50 +
      ((150 + K * (66 * w + 1780 + 174)) + ((66 * w + 210) + 640))))))) ≤ stepC)
  refine packPre_runs_seq hw hwk
    (ppr_st2_p2_headA hw m hwk hL h2L hbi hNP_w hV0_w hki
      (packPre_fr_getR hfr hm300 rfl hWG) (packPre_fr_getR hfr hm300 rfl hWH)
      (packPre_fr_getR hfr hm300 rfl hLm))
    fun w1 hw1 ⟨v1g, v1j, v1t, v1h, v1b, v1s, fa1⟩ => ?_
  have r1 : packPre_Fr bodyC (fun _ => False) wk w1 :=
    packPre_fr_monoB fa1 rfl (fun _ h => h)
  have hgr0 : w1 (graphP + 6 * t2) = wm (graphP + 6 * t2) :=
    (packPre_fr_getH fa1 rfl (le_trans hgr300 (Nat.le_add_right _ _)) id).trans
      (hwk_lo _ (le_trans hgr300 (Nat.le_add_right _ _))
        (packPre_idx_lt ht2 (by decide : 0 < 6) hgr_le))
  have hgr2 : w1 (graphP + 6 * t2 + 2) = wm (graphP + 6 * t2 + 2) :=
    (packPre_fr_getH fa1 rfl
      (le_trans hgr300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) id).trans
      (hwk_lo _ (le_trans hgr300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        (packPre_idx_lt ht2 (by decide : 2 < 6) hgr_le))
  refine packPre_runs_seq hw hw1
    (ppr_st2_p2_headB hw m hw1 hL h2L ht2 hj hg hgr300 hgr_w
      (hgr0.symm ▸ (hGr t2 ht2).1) (hgr2.symm ▸ (hGr t2 ht2).2) hNP_w
      (packPre_fr_getR0 r1 rfl (packPre_fr_getR hfr hm300 rfl hCG))
      (packPre_fr_getR0 r1 rfl (packPre_fr_getR hfr hm300 rfl hWG)) v1t v1j v1g)
    fun w2 hw2 ⟨v2d, fb2⟩ => ?_
  rw [hgr0, hgr2] at v2d
  change w2 dvTmpB = ppr_st2DstB m L'' wm graphP bi at v2d
  have r2 := packPre_fr_transB r1 fb2 rfl (fun _ h => h)
  refine packPre_runs_seq hw hw2
    (packPre_r_a_shl_c hw dvTmp5 dvI (2 * m + 2) rfl hw2
      (packPre_fr_getR0 r2 rfl hki) hShw (lt_of_le_of_lt (Nat.le_add_left _ _) hbiK_w0))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  change w3 dvTmp5 = bi * K at v3
  have r3 := packPre_fr_reg r2 f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_add_v hw dvTmp5 dvP3 dvTmp5 rfl rfl hw3
      (packPre_fr_getR0 r3 rfl (packPre_fr_getR hfr hm300 rfl hP3)) v3 hbiK_w0)
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine packPre_runs_seq hw hw4 (packPre_r_a_c hw dvAcc1 0 hw4 (Nat.two_pow_pos w))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  refine packPre_runs_seq hw hw5 (packPre_r_a_c hw dvAcc2 0 hw5 (Nat.two_pow_pos w))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  have r6 := packPre_fr_reg (packPre_fr_reg (packPre_fr_reg r3 f4 rfl) f5 rfl) f6 rfl
  have r26 : packPre_Fr [dvTmp5, dvAcc1, dvAcc2] (fun _ => False) w2 w6 :=
    packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ w2) f3 rfl) f4 rfl) f5 rfl) f6 rfl
  have hw6_lo : ∀ x, 300 ≤ x → x < fPool → w6 x = wm x := fun x hx hlt =>
    (packPre_fr_getH r6 rfl hx id).trans (hwk_lo x hx hlt)
  have hfn_eq : ppr_st2FineFn m (fun a => w6 (a1P + a)) base h0 =
      ppr_st2FineFn m (fun a => wm (a1P + a)) base h0 := by
    funext t
    have ha := hcand t.val t.isLt
    have heq := hw6_lo (a1P + ppr_st2CandA m base h0 t.val)
      (le_trans ha300 (le_trans (Nat.le_add_right _ _)
        (le_trans ha_le (Nat.le_add_right _ _))))
      (lt_of_lt_of_le (Nat.add_lt_add_left ha a1P) ha1_le)
    simp only [ppr_st2FineFn, heq]
  have hmap_eq : (outOf bi).map (fun a => w6 (aTbl + 3 * a + 2)) = (outOf bi).map wt := by
    refine List.map_congr_left fun a ha => ?_
    obtain ⟨t, _, hft⟩ := List.mem_filterMap.mp ha
    dsimp only [ppr_st2FineFn] at hft
    split_ifs at hft with hz
    have hae : ppr_st2CandA m base h0 t.val = a := Option.some.inj hft
    have ha_lt : a < nA0 := hae ▸ hcand t.val t.isLt
    exact hw6_lo _ (le_trans ha300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      (packPre_idx_lt ha_lt (by decide : 2 < 3)
        (le_trans ha_le (le_trans (Nat.le_add_right _ _) ha1_le)))
  have hsum6 : (((List.finRange K).filterMap
      (ppr_st2FineFn m (fun a => w6 (a1P + a)) base h0)).map
      (fun a => w6 (aTbl + 3 * a + 2))).sum < 2 ^ w := by
    rw [hfn_eq]; change ((outOf bi).map (fun a => w6 (aTbl + 3 * a + 2))).sum < 2 ^ w
    rw [hmap_eq]; exact hSum bi hbi
  refine packPre_runs_seq hw hw6
    (ppr_st2_p2_inner hw m hw6 hmw hm2w hKw ha300 ha_le
      (le_trans ha1_le (Nat.le_add_right _ _)) hbiK_w hcand hsum6
      (packPre_fr_getR0 r6 rfl (packPre_fr_getR hfr hm300 rfl hA1))
      (packPre_fr_getR0 r6 rfl (packPre_fr_getR hfr hm300 rfl hP0))
      (packPre_fr_getR0 r26 rfl (packPre_fr_getR0 fb2 rfl v1b))
      (packPre_fr_getR0 r26 rfl (packPre_fr_getR0 fb2 rfl v1h))
      (packPre_keep f6 rfl (packPre_keep f5 rfl v4))
      (packPre_keep f6 rfl v5) v6)
    fun w7 hw7 ⟨h7cnt, h7sum, h7el, fi7⟩ => ?_
  rw [hfn_eq] at h7cnt h7sum h7el
  change w7 dvAcc1 = (outOf bi).length at h7cnt
  change w7 dvAcc2 = ((outOf bi).map (fun a => w6 (aTbl + 3 * a + 2))).sum at h7sum
  rw [hmap_eq] at h7sum
  change ∀ i : Fin (outOf bi).length, w7 (fPool + bi * K + i.val) = (outOf bi)[i.val]'i.isLt at h7el
  have hmi7 : ∀ x, fPool + bi * K ≤ x ∧ x < fPool + bi * K + K → 300 ≤ x :=
    fun _ h => le_trans hfp300 (le_trans (Nat.le_add_right _ _) h.1)
  have hci_bi4 : cInfo + 5 * bi + 4 < 2 ^ w :=
    lt_of_lt_of_le (packPre_idx_lt hbi (by decide : 4 < 5) le_rfl) (Nat.le_of_lt hci_w)
  refine packPre_runs_seq hw hw7
    (packPre_r_a_add_mul_c hw dvTmp1 dvWorkC dvI 5 rfl rfl (by decide) hw7
      (packPre_fr_getR fi7 hmi7 rfl
        (packPre_fr_getR0 r6 rfl (packPre_fr_getR hfr hm300 rfl hWC)))
      (packPre_fr_getR fi7 hmi7 rfl (packPre_fr_getR0 r6 rfl hki))
      (lt_of_le_of_lt (Nat.le_add_right _ _) hci_bi4))
    fun w8 hw8 ⟨v8, f8⟩ => ?_
  have h8A : w8 dvTmpA = ppr_st2SrcA m L'' bi :=
    packPre_keep f8 rfl (packPre_fr_getR fi7 hmi7 rfl
      (packPre_fr_getR0 r26 rfl (packPre_fr_getR0 fb2 rfl v1s)))
  have h8B : w8 dvTmpB = ppr_st2DstB m L'' wm graphP bi :=
    packPre_keep f8 rfl (packPre_fr_getR fi7 hmi7 rfl (packPre_fr_getR0 r26 rfl v2d))
  have h8T5 : w8 dvTmp5 = fPool + bi * K :=
    packPre_keep f8 rfl (packPre_fr_getR fi7 hmi7 rfl
      (packPre_keep f6 rfl (packPre_keep f5 rfl v4)))
  refine packPre_runs_post
    (ppr_r_store5 hw dvTmp1 dvTmpA dvTmpB dvAcc2 dvTmp5 dvAcc1
      rfl rfl rfl rfl rfl rfl hw8 v8 (le_trans hci300 (Nat.le_add_right _ _)) hci_bi4
      h8A h8B (packPre_keep f8 rfl h7sum) h8T5 (packPre_keep f8 rfl h7cnt))
    fun w9 ⟨u0, u1, u2, u3, u4, fs9⟩ => ?_
  have hms9 : ∀ x, cInfo + 5 * bi ≤ x ∧ x < cInfo + 5 * bi + 5 → 300 ≤ x :=
    fun _ h => le_trans hci300 (le_trans (Nat.le_add_right _ _) h.1)
  have hbiK_ci : fPool + bi * K + K ≤ cInfo := by
    rw [Nat.add_assoc]; exact le_trans (Nat.add_le_add_left hbiK fPool) hfp_le
  have hfr9 : packPre_Fr ppr_st2P2Clobs mod wm w9 := by
    have t6 := packPre_fr_transB hfr r6 rfl (fun _ h => h.elim)
    have t7 := packPre_fr_transB t6 fi7 rfl (fun _ ⟨a, b⟩ =>
      Or.inl ⟨le_trans (Nat.le_add_right _ _) a,
        lt_of_lt_of_le b (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hbiK fPool)⟩)
    have t8 := packPre_fr_reg t7 f8 rfl
    exact packPre_fr_transB t8 fs9 rfl (fun _ ⟨a, b⟩ =>
      Or.inr ⟨le_trans (Nat.le_add_right _ _) a,
        lt_of_lt_of_le b (by
          have : 5 * bi + 5 ≤ 5 * nB := by omega
          omega)⟩)
  refine ⟨packPre_fr_getR fs9 hms9 rfl (packPre_keep f8 rfl
      (packPre_fr_getR fi7 hmi7 rfl (packPre_fr_getR0 r6 rfl hki))),
    packPre_fr_getR fs9 hms9 rfl (packPre_keep f8 rfl
      (packPre_fr_getR fi7 hmi7 rfl (packPre_fr_getR0 r6 rfl hkb))),
    fun q hq => ?_, hfr9⟩
  by_cases hlt : q < bi
  · obtain ⟨q0, q1, q2, q3, q4, qi⟩ := hprev q hlt
    have hkc : ∀ d < 5, w9 (cInfo + 5 * q + d) = wk (cInfo + 5 * q + d) := fun d hd => by
      have h3 : 300 ≤ cInfo + 5 * q + d :=
        le_trans hci300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hlt_bi : cInfo + 5 * q + d < cInfo + 5 * bi :=
        packPre_idx_lt hlt hd le_rfl
      have hge_fp : fPool + bi * K + K ≤ cInfo + 5 * q + d :=
        le_trans hbiK_ci (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      exact (packPre_fr_getH fs9 rfl h3 (fun h => Nat.not_le_of_lt hlt_bi h.1)).trans
        ((packPre_keepH f8 rfl h3).trans
          ((packPre_fr_getH fi7 rfl h3 (fun h => Nat.not_lt_of_ge hge_fp h.2)).trans
            (packPre_fr_getH r6 rfl h3 id)))
    refine ⟨(hkc 0 (by decide)).trans q0, (hkc 1 (by decide)).trans q1,
      (hkc 2 (by decide)).trans q2, (hkc 3 (by decide)).trans q3,
      (hkc 4 (by decide)).trans q4, fun i => ?_⟩
    have hilen : i.val < K :=
      lt_of_lt_of_le i.isLt ((List.length_filterMap_le _ _).trans (by simp [K]))
    have hqK : q * K + i.val < bi * K := by
      calc q * K + i.val < q * K + K := Nat.add_lt_add_left hilen _
        _ = (q + 1) * K := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ bi * K := Nat.mul_le_mul_right K hlt
    have h3 : 300 ≤ fPool + q * K + i.val :=
      le_trans hfp300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hlt_fp : fPool + q * K + i.val < fPool + bi * K := by
      rw [Nat.add_assoc]; exact Nat.add_lt_add_left hqK fPool
    have hlt_ci : fPool + q * K + i.val < cInfo + 5 * bi :=
      lt_of_lt_of_le hlt_fp (le_trans (Nat.le_add_right _ _)
        (le_trans hbiK_ci (Nat.le_add_right _ _)))
    exact (packPre_fr_getH fs9 rfl h3 (fun h => Nat.not_le_of_lt hlt_ci h.1)).trans
      ((packPre_keepH f8 rfl h3).trans
        ((packPre_fr_getH fi7 rfl h3 (fun h => Nat.not_le_of_lt hlt_fp h.1)).trans
          ((packPre_fr_getH r6 rfl h3 id).trans (qi i))))
  · have hqe : q = bi := Nat.le_antisymm (Nat.lt_succ_iff.mp hq) (Nat.le_of_not_lt hlt)
    subst hqe
    refine ⟨u0, u1, u2, u3, u4, fun i => ?_⟩
    have hilen : i.val < K :=
      lt_of_lt_of_le i.isLt ((List.length_filterMap_le _ _).trans (by simp [K]))
    have h3 : 300 ≤ fPool + q * K + i.val :=
      le_trans hfp300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hlt_ci : fPool + q * K + i.val < cInfo + 5 * q :=
      lt_of_lt_of_le (Nat.add_lt_add_left hilen _)
        (le_trans hbiK_ci (Nat.le_add_right _ _))
    exact (packPre_fr_getH fs9 rfl h3 (fun h => Nat.not_le_of_lt hlt_ci h.1)).trans
      ((packPre_keepH f8 rfl h3).trans (h7el i))

private def ppr_st2NonTTFn (a1Fn wm : ℕ → ℕ) (slotP nB deg : ℕ) (i : Fin deg) : Option ℕ :=
  let tag := a1Fn (wm (slotP + 2 * i.val))
  if tag = 0 then none else some (nB + (tag - 1))

private def ppr_st2NonTTList (a1Fn wm : ℕ → ℕ) (slotP nB deg : ℕ) : List ℕ :=
  (List.finRange deg).filterMap (ppr_st2NonTTFn a1Fn wm slotP nB deg)

private def ppr_st2OutBList (m L'' q : ℕ) : List ℕ :=
  let g := q &&& (2 ^ L'' - 1)
  let j := (q >>> L'') &&& (lanePackJ (2 ^ m) - 1)
  let ix := (q >>> L'') >>> packPreLogJ m
  (List.finRange (2 ^ m)).map fun h0 =>
    ((ix * 2 ^ m + h0.val) * lanePackJ (2 ^ m) + j) * 2 ^ L'' + g

private def ppr_st2InBEntry (m L'' : ℕ) (wm : ℕ → ℕ) (graphP ix j g h0 : ℕ) : ℕ :=
  let t := ix * 2 ^ m + h0
  let ix' := wm (graphP + 6 * t + 3)
  let h' := wm (graphP + 6 * t + 4)
  let sh := wm (graphP + 6 * t + 5)
  let dj := (sh >>> (2 * m + 2)) &&& (lanePackJ (2 ^ m) - 1)
  let dg := sh >>> lanePackBits m
  ((ix' * 2 ^ m + h') * lanePackJ (2 ^ m) + (j ^^^ dj)) * 2 ^ L'' + (g ^^^ dg)

private def ppr_st2InBList (m L'' : ℕ) (wm : ℕ → ℕ) (graphP q : ℕ) : List ℕ :=
  let g := q &&& (2 ^ L'' - 1)
  let j := (q >>> L'') &&& (lanePackJ (2 ^ m) - 1)
  let ix := (q >>> L'') >>> packPreLogJ m
  (List.finRange (2 ^ m)).map fun h0 => ppr_st2InBEntry m L'' wm graphP ix j g h0.val

private lemma ppr_st2_emitNonTT {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {a1P slotP hpS nB nA0 deg : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha1_300 : 300 ≤ a1P) (ha1_le : a1P + nA0 ≤ hpS)
    (hhp_w : hpS + deg < 2 ^ w) (hBA_w : nB + nA0 < 2 ^ w)
    (hSlot : 0 < deg → 300 ≤ slotP ∧ slotP + 2 * deg ≤ hpS ∧
      ∀ i, i < deg → wm (slotP + 2 * i) < nA0)
    (hTag : ∀ a, a < nA0 → wm (a1P + a) ≤ nA0)
    (hT4 : wm dvTmp4 = deg) (hT5 : wm dvTmp5 = slotP)
    (hP0 : wm dvP0 = a1P) (hWF : wm dvWorkF = nB) (hHp : wm dvHeap = hpS) :
    let out := ppr_st2NonTTList (fun a => wm (a1P + a)) wm slotP nB deg
    packPre_Runs w R A u Dc packPreSt2EmitNonTT wm (150 + deg * (66 * w + 930 + 174))
      (fun wm' =>
        wm' dvHeap = hpS + out.length ∧
        (∀ k : Fin out.length, wm' (hpS + k.val) = out[k.val]'k.isLt) ∧
        packPre_Fr ppr_st2EmitEClobs (fun x => hpS ≤ x ∧ x < hpS + out.length) wm wm') := by
  intro out
  let f := ppr_st2NonTTFn (fun a => wm (a1P + a)) wm slotP nB deg
  have hhp300 : 300 ≤ hpS := le_trans ha1_300 (le_trans (Nat.le_add_right _ _) ha1_le)
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun j wj =>
    let l := packPre_filterPref deg f j
    wj dvHeap = hpS + l.length ∧
    (∀ k : Fin l.length, wj (hpS + k.val) = l[k.val]'k.isLt) ∧
    packPre_Fr ppr_st2EmitEClobs (fun x => hpS ≤ x ∧ x < hpS + l.length) wm wj
  have hNS : (mSeqList
      [ hAssign dvTmp1 (eAdd (eV dvTmp5) (eMul (eV dvJ) (eC 2))),
        hAssign dvTmp1 (eLoad (eV dvTmp1)),
        hAssign dvTmp2 (eLoad (eAdd (eV dvP0) (eV dvTmp1))),
        hIfZero (eV dvTmp2)
          .nop
          (mSeqList
            [ hAssign dvTmp2 (eSub (eV dvTmp2) (eC 1)),
              hAssign dvTmp2 (eAdd (eV dvWorkF) (eV dvTmp2)),
              hStore (eV dvHeap) (eV dvTmp2),
              hAssign dvHeap (eAdd (eV dvHeap) (eC 1)) ]) ]).NoStoreOut = true := by
    dsimp only [mSeqList]
    repeat' first
      | with_reducible apply packPre_seq_nso
      | with_reducible apply hIfZero_noStoreOut
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact hStore_noStoreOut _ _
      | rfl
  refine packPre_runs_post
    (packPre_r_for0_v hw dvJ dvJBnd dvTmp4 _ deg (66 * w + 930) hwm
      rfl rfl rfl rfl rfl hT4 hNS Inv
      (fun j wa wb he ⟨h1, h2, h3⟩ =>
        ⟨(he dvHeap (by decide) (by decide) (by decide)).symm.trans h1,
          fun k => (packPre_he_heap he rfl rfl (le_trans hhp300 (Nat.le_add_right _ _))).trans
            (h2 k),
          packPre_he_fr he rfl rfl h3⟩)
      ⟨hHp, fun k => absurd k.isLt (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
      (fun i hi wk hwk hkj hkb ⟨hkhp, hprev, hfr⟩ => ?_))
    (fun wm' hI => by
      dsimp only [Inv] at hI
      have hfull : packPre_filterPref deg f deg = out := packPre_filterPref_full deg f
      rw [hfull] at hI; exact hI)
  obtain ⟨hs300, hs_le, hs_lt⟩ := hSlot (Nat.zero_lt_of_lt hi)
  let l := packPre_filterPref deg f i
  have hllen : l.length ≤ i := packPre_filterPref_len_le deg f i
  have hm300 : ∀ x, hpS ≤ x ∧ x < hpS + l.length → 300 ≤ x :=
    fun _ h => le_trans hhp300 h.1
  let a := wm (slotP + 2 * i)
  have ha_lt : a < nA0 := hs_lt i hi
  let tag := wm (a1P + a)
  have htag_le : tag ≤ nA0 := hTag a ha_lt
  dsimp only [mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by ring) :
    (66 * w + 210) + (80 + (150 + (50 + 440))) ≤ 66 * w + 930)
  refine packPre_runs_seq hw hwk
    (packPre_r_a_add_mul_c hw dvTmp1 dvTmp5 dvJ 2 rfl rfl (by decide) hwk
      (packPre_fr_getR hfr hm300 rfl hT5) hkj (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have hsl_rd : w1 (slotP + 2 * i) = a :=
    (packPre_keepH f1 rfl (by omega)).trans
      (packPre_fr_getH hfr rfl (by omega) (by omega))
  refine packPre_runs_seq hw hw1
    (packPre_r_a_load_v hw dvTmp1 dvTmp1 rfl hw1 v1 (by omega) hsl_rd)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have ha1_rd : w2 (a1P + a) = tag :=
    (packPre_keepH f2 rfl (by omega)).trans ((packPre_keepH f1 rfl (by omega)).trans
      (packPre_fr_getH hfr rfl (by omega) (by omega)))
  refine packPre_runs_seq hw hw2
    (packPre_r_a_load_add_v hw dvTmp2 dvP0 dvTmp1 rfl rfl hw2
      (packPre_keep f2 rfl (packPre_keep f1 rfl (packPre_fr_getR hfr hm300 rfl hP0))) v2
      (by omega) (by omega) ha1_rd)
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have r3 : packPre_Fr [dvTmp1, dvTmp2] (fun _ => False) wk w3 :=
    packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ wk) f1 rfl) f2 rfl) f3 rfl
  refine packPre_r_ifZero_v hw dvTmp2 rfl hw3 v3 ?_ ?_
  · intro hz wa hwa hfa
    refine packPre_runs_le (packPre_runs_post (packPre_r_nop hwa) fun wb hwb => ?_) (Nat.zero_le _)
    subst hwb
    have ra := packPre_fr_eq32 r3 hfa
    have hfn : f ⟨i, hi⟩ = none := by dsimp only [f, ppr_st2NonTTFn]; rw [if_pos hz]
    have hstep := packPre_filterPref_succ_none hi hfn
    refine ⟨packPre_fr_getR0 ra rfl hkj, packPre_fr_getR0 ra rfl hkb, ?_⟩
    dsimp only [Inv]; rw [hstep]
    exact ⟨packPre_fr_getR0 ra rfl hkhp,
      fun k => (packPre_fr_getH ra rfl (by omega) id).trans (hprev k),
      packPre_fr_transB hfr ra rfl (fun _ h => h.elim)⟩
  · intro hnz wa hwa hfa
    have ra := packPre_fr_eq32 r3 hfa
    have haT2 : wa dvTmp2 = tag := (hfa _ (by decide)).trans v3
    have haHp : wa dvHeap = hpS + l.length := packPre_fr_getR0 ra rfl hkhp
    refine packPre_runs_le ?_ (by decide : 120 + (120 + (80 + 120)) ≤ 440)
    refine packPre_runs_seq hw hwa
      (packPre_r_a_sub_c hw dvTmp2 dvTmp2 1 rfl hwa haT2 (by omega))
      fun wb hwb ⟨vb, fb⟩ => ?_
    refine packPre_runs_seq hw hwb
      (packPre_r_a_add_v hw dvTmp2 dvWorkF dvTmp2 rfl rfl hwb
        (packPre_keep fb rfl (packPre_fr_getR0 ra rfl (packPre_fr_getR hfr hm300 rfl hWF)))
        vb (by omega))
      fun wc hwc ⟨vc, fc⟩ => ?_
    have hcHp : wc dvHeap = hpS + l.length :=
      packPre_keep fc rfl (packPre_keep fb rfl haHp)
    refine packPre_runs_seq hw hwc
      (packPre_r_s_v_v hw dvHeap dvTmp2 rfl rfl hwc hcHp vc)
      fun wd hwd ⟨ud, fd⟩ => ?_
    refine packPre_runs_post
      (packPre_r_a_add_c hw dvHeap dvHeap 1 rfl hwd
        (packPre_keepM fd (by omega) rfl hcHp) (by omega))
      fun we ⟨ve, fe⟩ => ?_
    have hfs : f ⟨i, hi⟩ = some (nB + (tag - 1)) := by
      dsimp only [f, ppr_st2NonTTFn]; rw [if_neg hnz]
    have hstep := packPre_filterPref_succ_some hi hfs
    have hlen' : (packPre_filterPref deg f i ++ [nB + (tag - 1)]).length = l.length + 1 := by
      rw [List.length_append, List.length_singleton]
    refine ⟨packPre_keep fe rfl (packPre_keepM fd (by omega) rfl
        (packPre_keep fc rfl (packPre_keep fb rfl (packPre_fr_getR0 ra rfl hkj)))),
      packPre_keep fe rfl (packPre_keepM fd (by omega) rfl
        (packPre_keep fc rfl (packPre_keep fb rfl (packPre_fr_getR0 ra rfl hkb)))), ?_⟩
    dsimp only [Inv]; rw [hstep]
    have hfr_e : packPre_Fr ppr_st2EmitEClobs
        (fun x => hpS ≤ x ∧ x < hpS + (packPre_filterPref deg f i ++ [nB + (tag - 1)]).length)
        wm we := by
      have t0 : packPre_Fr ppr_st2EmitEClobs
          (fun x => hpS ≤ x ∧ x < hpS + (l.length + 1)) wm wa :=
        packPre_fr_monoB (packPre_fr_transB hfr ra rfl (fun _ h => h.elim)) rfl
          (fun _ h => ⟨h.1, lt_of_lt_of_le h.2 (Nat.add_le_add_left (Nat.le_succ _) hpS)⟩)
      have te := packPre_fr_reg (packPre_fr_mem
        (packPre_fr_reg (packPre_fr_reg t0 fb rfl) fc rfl)
        fd ⟨by omega, by omega⟩) fe rfl
      exact packPre_fr_monoB te rfl (fun _ h => ⟨h.1, by rw [hlen']; exact h.2⟩)
    refine ⟨by rw [hlen', ← Nat.add_assoc]; exact ve, fun k => ?_, hfr_e⟩
    by_cases hk : k.val < l.length
    · rw [List.getElem_append_left hk]
      exact (packPre_keepH fe rfl (by omega)).trans
        ((fd _ (by omega) (by omega)).trans
          ((packPre_keepH fc rfl (by omega)).trans
            ((packPre_keepH fb rfl (by omega)).trans
              ((packPre_fr_getH ra rfl (by omega) id).trans (hprev ⟨k.val, hk⟩)))))
    · have hke : k.val = l.length := by have := k.isLt.trans_eq hlen'; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hk)]
      simp only [List.getElem_singleton, hke]
      exact (packPre_keepH fe rfl (by omega)).trans ud

private lemma ppr_st2_emitOutB_nso (m : ℕ) : (packPreSt2EmitOutB m).NoStoreOut = true := by
  dsimp only [packPreSt2EmitOutB, packPreHDecodeNP, packPreHEncodeNP, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_nso
    | with_reducible apply hForRange_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hStore_noStoreOut _ _

private lemma ppr_st2_emitInB_nso (m : ℕ) : (packPreSt2EmitInB m).NoStoreOut = true := by
  dsimp only [packPreSt2EmitInB, packPreHDecodeNP, packPreHEncodeNP, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_nso
    | with_reducible apply hForRange_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hStore_noStoreOut _ _

private lemma ppr_st2_emitOutB {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {nX L L'' q hpS : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (hq : q < packPreNumNP m nX L'') (hB_w : packPreNumB m nX L'' < 2 ^ w)
    (hhp300 : 300 ≤ hpS) (hhp_w : hpS + 2 ^ m < 2 ^ w)
    (hI : wm dvI = q) (hWG : wm dvWorkG = L'')
    (hWH : wm dvWorkH = 2 ^ L'' - 1) (hHp : wm dvHeap = hpS) :
    let out := ppr_st2OutBList m L'' q
    packPre_Runs w R A u Dc (packPreSt2EmitOutB m) wm (680 + 2 ^ m * 1094)
      (fun wm' =>
        wm' dvHeap = hpS + out.length ∧
        (∀ k : Fin out.length, wm' (hpS + k.val) = out[k.val]'k.isLt) ∧
        packPre_Fr ppr_st2EmitBClobs (fun x => hpS ≤ x ∧ x < hpS + out.length) wm wm') := by
  intro out
  obtain ⟨_, hL'w, _, hLJw, _, _, hmw, hJh, _⟩ := packPre_L_bounds hL h2L
  have hJw : lanePackJ (2 ^ m) < 2 ^ w :=
    lt_of_lt_of_le hJh (Nat.pow_le_pow_right (by decide) (by omega))
  have hdw : 2 ^ m < 2 ^ w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hmw
  have hnXd_w : nX * 2 ^ m < 2 ^ w :=
    lt_of_le_of_lt (packPre_nX_le_numNP m (nX * 2 ^ m) L'') hB_w
  let g := q &&& (2 ^ L'' - 1)
  let j := (q >>> L'') &&& (lanePackJ (2 ^ m) - 1)
  let ix := (q >>> L'') >>> packPreLogJ m
  obtain ⟨hg, hj, hix⟩ := ppr_st2_decodeNP_lt hq
  dsimp only [packPreSt2EmitOutB, mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by ring) :
    480 + (50 + (150 + 2 ^ m * (920 + 174))) ≤ 680 + 2 ^ m * 1094)
  refine packPre_runs_seq hw hwm (packPre_eval_decodeNP hw m hwm hL'w hLJw hJw hI hWG hWH)
    fun w1 hw1 ⟨v1g, v1j, v1x, fd1⟩ => ?_
  refine packPre_runs_seq hw hw1 (packPre_r_a_v hw dvTmpA dvTmp1 rfl hw1 v1x)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have g2 : packPre_Fr ppr_st2EmitBClobs (fun x => hpS ≤ x ∧ x < hpS + 2 ^ m) wm w2 :=
    packPre_fr_reg (packPre_fr_monoB fd1 rfl (fun _ h => h.elim)) f2 rfl
  let lC : List ℕ := [dvHeap, dvJ, dvJBnd, dvTmp1]
  let mod : ℕ → Prop := fun x => hpS ≤ x ∧ x < hpS + 2 ^ m
  have hm300 : ∀ x, mod x → 300 ≤ x := fun _ h => le_trans hhp300 h.1
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    wk dvHeap = hpS + k ∧
    (∀ h0, h0 < k → wk (hpS + h0) = ((ix * 2 ^ m + h0) * lanePackJ (2 ^ m) + j) * 2 ^ L'' + g) ∧
    packPre_Fr lC mod w2 wk
  have hNS : (mSeqList
      [ hAssign dvTmp1 (eShl (eV dvTmpA) (eC m)),
        hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvJ)),
        packPreHEncodeNP m,
        hStore (eV dvHeap) (eV dvTmp1),
        hAssign dvHeap (eAdd (eV dvHeap) (eC 1)) ]).NoStoreOut = true := by
    dsimp only [packPreHEncodeNP, mSeqList]
    repeat' first
      | with_reducible apply packPre_seq_nso
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact hStore_noStoreOut _ _
  have h2WG : w2 dvWorkG = L'' := packPre_keep f2 rfl (packPre_fr_getR0 fd1 rfl hWG)
  have h2Hp : w2 dvHeap = hpS := packPre_keep f2 rfl (packPre_fr_getR0 fd1 rfl hHp)
  have h2j : w2 dvTmp6 = j := packPre_keep f2 rfl v1j
  have h2g : w2 dvTmp7 = g := packPre_keep f2 rfl v1g
  refine packPre_runs_post
    (packPre_r_for0_c hw dvJ dvJBnd (2 ^ m) _ 920 hw2 rfl rfl rfl hdw hNS Inv
      (fun k wa wb he ⟨h1, h2, h3⟩ =>
        ⟨(he dvHeap (by decide) (by decide) (by decide)).symm.trans h1,
          fun h0 hh0 => (packPre_he_heap he rfl rfl
            (le_trans hhp300 (Nat.le_add_right _ _))).trans (h2 h0 hh0),
          packPre_he_fr he rfl rfl h3⟩)
      ⟨h2Hp, fun _ h => absurd h (Nat.not_lt_zero _), packPre_fr_refl _ _ w2⟩
      (fun h0 hh0 wk hwk hkj hkb ⟨hkhp, hprev, hfr⟩ => ?_))
    (fun w3 ⟨h3hp, h3el, fr3⟩ => by
      have holen : out.length = 2 ^ m := by simp [out, ppr_st2OutBList]
      refine ⟨by rw [holen]; exact h3hp, fun k => ?_,
        by rw [holen]; exact packPre_fr_transB g2 fr3 rfl (fun _ h => h)⟩
      have hk : k.val < 2 ^ m := k.isLt.trans_eq holen
      simp only [out, ppr_st2OutBList, List.getElem_map, List.getElem_finRange]
      exact h3el k.val hk)
  have ht_lt : ix * 2 ^ m + h0 < nX * 2 ^ m := packPre_mul_add_lt hix hh0
  have ht_w : ix * 2 ^ m + h0 < 2 ^ w := lt_trans ht_lt hnXd_w
  refine packPre_runs_le ?_ (by decide : 120 + (120 + (480 + (80 + 120))) ≤ 920)
  refine packPre_runs_seq hw hwk
    (packPre_r_a_shl_c hw dvTmp1 dvTmpA m rfl hwk (packPre_fr_getR hfr hm300 rfl v2) hmw
      (lt_of_le_of_lt (Nat.le_add_right _ _) ht_w))
    fun wa hwa ⟨va, fa⟩ => ?_
  refine packPre_runs_seq hw hwa
    (packPre_r_a_add_v hw dvTmp1 dvTmp1 dvJ rfl rfl hwa va (packPre_keep fa rfl hkj) ht_w)
    fun wb hwb ⟨vb, fb⟩ => ?_
  refine packPre_runs_seq hw hwb
    (packPre_eval_encodeNP hw m (nX := nX * 2 ^ m) hwb hL'w hLJw ht_lt hj hg hB_w vb
      (packPre_keep fb rfl (packPre_keep fa rfl (packPre_fr_getR hfr hm300 rfl h2j)))
      (packPre_keep fb rfl (packPre_keep fa rfl (packPre_fr_getR hfr hm300 rfl h2g)))
      (packPre_keep fb rfl (packPre_keep fa rfl (packPre_fr_getR hfr hm300 rfl h2WG))))
    fun wc hwc ⟨vc, fec⟩ => ?_
  have rkc : packPre_Fr [dvTmp1] (fun _ => False) wk wc :=
    packPre_fr_transB (packPre_fr_reg (packPre_fr_reg
      (packPre_fr_refl _ _ wk) fa rfl) fb rfl) fec rfl (fun _ h => h)
  have hcHp : wc dvHeap = hpS + h0 := packPre_fr_getR0 rkc rfl hkhp
  refine packPre_runs_seq hw hwc
    (packPre_r_s_v_v hw dvHeap dvTmp1 rfl rfl hwc hcHp vc)
    fun wd hwd ⟨ud, fd⟩ => ?_
  have hhp0_3 : 300 ≤ hpS + h0 := le_trans hhp300 (Nat.le_add_right _ _)
  have hhp1_w : hpS + h0 + 1 < 2 ^ w :=
    lt_of_le_of_lt (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hh0 hpS) hhp_w
  refine packPre_runs_post
    (packPre_r_a_add_c hw dvHeap dvHeap 1 rfl hwd
      (packPre_keepM fd hhp0_3 rfl hcHp) hhp1_w)
    fun we ⟨ve, fe⟩ => ?_
  refine ⟨packPre_keep fe rfl (packPre_keepM fd hhp0_3 rfl (packPre_fr_getR0 rkc rfl hkj)),
    packPre_keep fe rfl (packPre_keepM fd hhp0_3 rfl (packPre_fr_getR0 rkc rfl hkb)),
    by rw [← Nat.add_assoc]; exact ve, fun i hi => ?_,
    packPre_fr_reg (packPre_fr_mem (packPre_fr_transB hfr rkc rfl (fun _ h => h.elim))
      fd ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hh0 hpS⟩) fe rfl⟩
  by_cases hlt : i < h0
  · exact (packPre_keepH fe rfl (by omega)).trans
      ((fd _ (by omega) (by omega)).trans
        ((packPre_fr_getH rkc rfl (by omega) id).trans (hprev i hlt)))
  · have : i = h0 := by omega
    subst this; exact (packPre_keepH fe rfl hhp0_3).trans ud

private lemma ppr_st2_emitInB_body {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {nX L L'' graphP ix j g h0 hpS : ℕ} {wk : ℕ → ℕ} (hwk : ∀ x, wk x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (hix : ix < nX) (hj : j < lanePackJ (2 ^ m)) (hg : g < 2 ^ L'') (hh0 : h0 < 2 ^ m)
    (hB_w : packPreNumB m nX L'' < 2 ^ w)
    (hgr300 : 300 ≤ graphP) (hgr_le : graphP + 6 * (nX * 2 ^ m) ≤ hpS)
    (hhp_w : hpS + 2 ^ m < 2 ^ w)
    (hix' : wk (graphP + 6 * (ix * 2 ^ m + h0) + 3) < nX)
    (hh' : wk (graphP + 6 * (ix * 2 ^ m + h0) + 4) < 2 ^ m)
    (hsh : wk (graphP + 6 * (ix * 2 ^ m + h0) + 5) < 2 ^ L)
    (hTA : wk dvTmpA = ix) (hTB : wk dvTmpB = j) (hTC : wk dvTmpC = g)
    (hJ : wk dvJ = h0) (hCG : wk dvCurGraph = graphP)
    (hWG : wk dvWorkG = L'') (hHp : wk dvHeap = hpS + h0) :
    packPre_Runs w R A u Dc
      (mSeqList
        [ hAssign dvTmp1 (eShl (eV dvTmpA) (eC m)),
          hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvJ)),
          hAssign dvTmp2 (eAdd (eV dvCurGraph) (eMul (eV dvTmp1) (eC 6))),
          hAssign dvTmp1 (eLoad (eAdd (eV dvTmp2) (eC 3))),
          hAssign dvTmp3 (eLoad (eAdd (eV dvTmp2) (eC 4))),
          hAssign dvTmp2 (eLoad (eAdd (eV dvTmp2) (eC 5))),
          hAssign dvTmp1 (eShl (eV dvTmp1) (eC m)),
          hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvTmp3)),
          hAssign dvTmp6 (eShr (eV dvTmp2) (eC (2 * m + 2))),
          hAssign dvTmp6 (eAnd (eV dvTmp6) (eC (lanePackJ (2 ^ m) - 1))),
          hAssign dvTmp6 (eXor (eV dvTmpB) (eV dvTmp6)),
          hAssign dvTmp7 (eShr (eV dvTmp2) (eC (lanePackBits m))),
          hAssign dvTmp7 (eXor (eV dvTmpC) (eV dvTmp7)),
          packPreHEncodeNP m,
          hStore (eV dvHeap) (eV dvTmp1),
          hAssign dvHeap (eAdd (eV dvHeap) (eC 1)) ])
      wk (66 * w + 2390)
      (fun wm' =>
        wm' dvHeap = hpS + (h0 + 1) ∧
        wm' (hpS + h0) = ppr_st2InBEntry m L'' wk graphP ix j g h0 ∧
        packPre_Fr [dvHeap, dvTmp1, dvTmp2, dvTmp3, dvTmp6, dvTmp7]
          (fun x => x = hpS + h0) wk wm') := by
  obtain ⟨_, hL'w, hBw, hLJw, hShw, _, hmw, hJh, _⟩ := packPre_L_bounds hL h2L
  have hJ1w : lanePackJ (2 ^ m) - 1 < 2 ^ w :=
    lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_lt_of_le hJh (Nat.pow_le_pow_right (by decide) (by omega)))
  have hnXd_w : nX * 2 ^ m < 2 ^ w :=
    lt_of_le_of_lt (packPre_nX_le_numNP m (nX * 2 ^ m) L'') hB_w
  let t := ix * 2 ^ m + h0
  have ht_lt : t < nX * 2 ^ m := packPre_mul_add_lt hix hh0
  have ht_w : t < 2 ^ w := lt_trans ht_lt hnXd_w
  have hhpS_w : hpS < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hhp_w
  have hrow5_w : graphP + 6 * t + 5 < 2 ^ w :=
    lt_trans (packPre_idx_lt ht_lt (by decide : 5 < 6) hgr_le) hhpS_w
  have hrow3 : 300 ≤ graphP + 6 * t := le_trans hgr300 (Nat.le_add_right _ _)
  let ix' := wk (graphP + 6 * t + 3)
  let h' := wk (graphP + 6 * t + 4)
  let sh := wk (graphP + 6 * t + 5)
  have ht'_lt : ix' * 2 ^ m + h' < nX * 2 ^ m := packPre_mul_add_lt hix' hh'
  have ht'_w : ix' * 2 ^ m + h' < 2 ^ w := lt_trans ht'_lt hnXd_w
  have hj' : j ^^^ ((sh >>> (2 * m + 2)) &&& (lanePackJ (2 ^ m) - 1)) < lanePackJ (2 ^ m) :=
    ppr_st2_xor_J hj
  have hg' : g ^^^ (sh >>> lanePackBits m) < 2 ^ L'' := ppr_st2_xor_L' hL hg hsh
  let rC : List ℕ := [dvTmp1, dvTmp2, dvTmp3, dvTmp6, dvTmp7]
  dsimp only [mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by ring) :
    120 + (120 + ((66 * w + 210) + (140 + (140 + (140 + (120 + (120 + (120 + (120 +
      (120 + (120 + (120 + (480 + (80 + 120)))))))))))))) ≤ 66 * w + 2390)
  refine packPre_runs_seq hw hwk
    (packPre_r_a_shl_c hw dvTmp1 dvTmpA m rfl hwk hTA hmw
      (lt_of_le_of_lt (Nat.le_add_right _ _) ht_w))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine packPre_runs_seq hw hw1
    (packPre_r_a_add_v hw dvTmp1 dvTmp1 dvJ rfl rfl hw1 v1 (packPre_keep f1 rfl hJ) ht_w)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  change w2 dvTmp1 = t at v2
  refine packPre_runs_seq hw hw2
    (packPre_r_a_add_mul_c hw dvTmp2 dvCurGraph dvTmp1 6 rfl rfl (by decide) hw2
      (packPre_keep f2 rfl (packPre_keep f1 rfl hCG)) v2 (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have r3 : packPre_Fr rC (fun _ => False) wk w3 :=
    packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ wk) f1 rfl) f2 rfl) f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_load_add_c hw dvTmp1 dvTmp2 3 rfl hw3 v3 (by omega) (by omega)
      (packPre_fr_getH r3 rfl (by omega) id))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have r4 := packPre_fr_reg r3 f4 rfl
  refine packPre_runs_seq hw hw4
    (packPre_r_a_load_add_c hw dvTmp3 dvTmp2 4 rfl hw4 (packPre_keep f4 rfl v3)
      (by omega) (by omega) (packPre_fr_getH r4 rfl (by omega) id))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have r5 := packPre_fr_reg r4 f5 rfl
  refine packPre_runs_seq hw hw5
    (packPre_r_a_load_add_c hw dvTmp2 dvTmp2 5 rfl hw5
      (packPre_keep f5 rfl (packPre_keep f4 rfl v3))
      (by omega) hrow5_w (packPre_fr_getH r5 rfl (by omega) id))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  refine packPre_runs_seq hw hw6
    (packPre_r_a_shl_c hw dvTmp1 dvTmp1 m rfl hw6
      (packPre_keep f6 rfl (packPre_keep f5 rfl v4)) hmw
      (lt_of_le_of_lt (Nat.le_add_right _ _) ht'_w))
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  refine packPre_runs_seq hw hw7
    (packPre_r_a_add_v hw dvTmp1 dvTmp1 dvTmp3 rfl rfl hw7 v7
      (packPre_keep f7 rfl (packPre_keep f6 rfl v5)) ht'_w)
    fun w8 hw8 ⟨v8, f8⟩ => ?_
  have h8T2 : w8 dvTmp2 = sh := packPre_keep f8 rfl (packPre_keep f7 rfl v6)
  refine packPre_runs_seq hw hw8
    (packPre_r_a_shr_c hw dvTmp6 dvTmp2 (2 * m + 2) rfl hw8 h8T2 hShw)
    fun w9 hw9 ⟨v9, f9⟩ => ?_
  refine packPre_runs_seq hw hw9
    (packPre_r_a_and_c hw dvTmp6 dvTmp6 (lanePackJ (2 ^ m) - 1) rfl hw9 v9 hJ1w)
    fun w10 hw10 ⟨v10, f10⟩ => ?_
  have r10 := packPre_fr_reg (packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
    (packPre_fr_reg r5 f6 rfl) f7 rfl) f8 rfl) f9 rfl) f10 rfl
  refine packPre_runs_seq hw hw10
    (packPre_r_a_xor_v hw dvTmp6 dvTmpB dvTmp6 rfl rfl hw10
      (packPre_fr_getR0 r10 rfl hTB) v10)
    fun w11 hw11 ⟨v11, f11⟩ => ?_
  refine packPre_runs_seq hw hw11
    (packPre_r_a_shr_c hw dvTmp7 dvTmp2 (lanePackBits m) rfl hw11
      (packPre_keep f11 rfl (packPre_keep f10 rfl (packPre_keep f9 rfl h8T2))) hBw)
    fun w12 hw12 ⟨v12, f12⟩ => ?_
  have r12 := packPre_fr_reg (packPre_fr_reg r10 f11 rfl) f12 rfl
  refine packPre_runs_seq hw hw12
    (packPre_r_a_xor_v hw dvTmp7 dvTmpC dvTmp7 rfl rfl hw12
      (packPre_fr_getR0 r12 rfl hTC) v12)
    fun w13 hw13 ⟨v13, f13⟩ => ?_
  have r13 := packPre_fr_reg r12 f13 rfl
  have r8_13 : packPre_Fr [dvTmp6, dvTmp7] (fun _ => False) w8 w13 :=
    packPre_fr_reg (packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ w8) f9 rfl) f10 rfl) f11 rfl) f12 rfl) f13 rfl
  refine packPre_runs_seq hw hw13
    (packPre_eval_encodeNP hw m (nX := nX * 2 ^ m) hw13 hL'w hLJw ht'_lt hj' hg' hB_w
      (packPre_fr_getR0 r8_13 rfl v8)
      (packPre_keep f13 rfl (packPre_keep f12 rfl v11)) v13
      (packPre_fr_getR0 r13 rfl hWG))
    fun w14 hw14 ⟨v14, fe14⟩ => ?_
  have r14 := packPre_fr_transB r13 fe14 rfl (fun _ h => h)
  have h14Hp : w14 dvHeap = hpS + h0 := packPre_fr_getR0 r14 rfl hHp
  have hhp0_3 : 300 ≤ hpS + h0 :=
    le_trans hgr300 (le_trans (Nat.le_add_right _ _) (le_trans hgr_le (Nat.le_add_right _ _)))
  have hhp1_w : hpS + h0 + 1 < 2 ^ w :=
    lt_of_le_of_lt (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hh0 hpS) hhp_w
  refine packPre_runs_seq hw hw14
    (packPre_r_s_v_v hw dvHeap dvTmp1 rfl rfl hw14 h14Hp v14)
    fun w15 hw15 ⟨u15, f15⟩ => ?_
  refine packPre_runs_post
    (packPre_r_a_add_c hw dvHeap dvHeap 1 rfl hw15
      (packPre_keepM f15 hhp0_3 rfl h14Hp) hhp1_w)
    fun w16 ⟨v16, f16⟩ => ?_
  refine ⟨by rw [← Nat.add_assoc]; exact v16, (packPre_keepH f16 rfl hhp0_3).trans u15, ?_⟩
  have g14 : packPre_Fr [dvHeap, dvTmp1, dvTmp2, dvTmp3, dvTmp6, dvTmp7]
      (fun x => x = hpS + h0) wk w14 :=
    packPre_fr_monoB r14 rfl (fun _ h => h.elim)
  exact packPre_fr_reg (packPre_fr_mem g14 f15 rfl) f16 rfl

private lemma ppr_st2_emitInB {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {nX L L'' graphP q hpS : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (hq : q < packPreNumNP m nX L'') (hB_w : packPreNumB m nX L'' < 2 ^ w)
    (hgr300 : 300 ≤ graphP) (hgr_le : graphP + 6 * (nX * 2 ^ m) ≤ hpS)
    (hhp_w : hpS + 2 ^ m < 2 ^ w)
    (hGrIn : ∀ t, t < nX * 2 ^ m →
      wm (graphP + 6 * t + 3) < nX ∧ wm (graphP + 6 * t + 4) < 2 ^ m ∧
        wm (graphP + 6 * t + 5) < 2 ^ L)
    (hI : wm dvI = q) (hCG : wm dvCurGraph = graphP)
    (hWG : wm dvWorkG = L'') (hWH : wm dvWorkH = 2 ^ L'' - 1) (hHp : wm dvHeap = hpS) :
    let out := ppr_st2InBList m L'' wm graphP q
    packPre_Runs w R A u Dc (packPreSt2EmitInB m) wm (780 + 2 ^ m * (66 * w + 2564))
      (fun wm' =>
        wm' dvHeap = hpS + out.length ∧
        (∀ k : Fin out.length, wm' (hpS + k.val) = out[k.val]'k.isLt) ∧
        packPre_Fr ppr_st2EmitBClobs (fun x => hpS ≤ x ∧ x < hpS + out.length) wm wm') := by
  intro out
  obtain ⟨_, hL'w, _, hLJw, _, _, hmw, hJh, _⟩ := packPre_L_bounds hL h2L
  have hJw : lanePackJ (2 ^ m) < 2 ^ w :=
    lt_of_lt_of_le hJh (Nat.pow_le_pow_right (by decide) (by omega))
  have hdw : 2 ^ m < 2 ^ w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hmw
  have hhp300 : 300 ≤ hpS := le_trans hgr300 (le_trans (Nat.le_add_right _ _) hgr_le)
  let g := q &&& (2 ^ L'' - 1)
  let j := (q >>> L'') &&& (lanePackJ (2 ^ m) - 1)
  let ix := (q >>> L'') >>> packPreLogJ m
  obtain ⟨hg, hj, hix⟩ := ppr_st2_decodeNP_lt hq
  dsimp only [packPreSt2EmitInB, mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by ring) :
    480 + (50 + (50 + (50 + (150 + 2 ^ m * (66 * w + 2390 + 174))))) ≤
      780 + 2 ^ m * (66 * w + 2564))
  refine packPre_runs_seq hw hwm (packPre_eval_decodeNP hw m hwm hL'w hLJw hJw hI hWG hWH)
    fun w1 hw1 ⟨v1g, v1j, v1x, fd1⟩ => ?_
  refine packPre_runs_seq hw hw1 (packPre_r_a_v hw dvTmpA dvTmp1 rfl hw1 v1x)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPre_runs_seq hw hw2
    (packPre_r_a_v hw dvTmpB dvTmp6 rfl hw2 (packPre_keep f2 rfl v1j))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine packPre_runs_seq hw hw3
    (packPre_r_a_v hw dvTmpC dvTmp7 rfl hw3 (packPre_keep f3 rfl (packPre_keep f2 rfl v1g)))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have r04 : packPre_Fr [dvTmp1, dvTmp6, dvTmp7, dvTmpA, dvTmpB, dvTmpC] (fun _ => False) wm w4 :=
    packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
      (packPre_fr_monoB fd1 rfl (fun _ h => h)) f2 rfl) f3 rfl) f4 rfl
  let lC : List ℕ := [dvHeap, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp6, dvTmp7]
  let mod : ℕ → Prop := fun x => hpS ≤ x ∧ x < hpS + 2 ^ m
  have hm300 : ∀ x, mod x → 300 ≤ x := fun _ h => le_trans hhp300 h.1
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    wk dvHeap = hpS + k ∧
    (∀ h0, h0 < k → wk (hpS + h0) = ppr_st2InBEntry m L'' wm graphP ix j g h0) ∧
    packPre_Fr lC mod w4 wk
  have hNS : (mSeqList
      [ hAssign dvTmp1 (eShl (eV dvTmpA) (eC m)),
        hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvJ)),
        hAssign dvTmp2 (eAdd (eV dvCurGraph) (eMul (eV dvTmp1) (eC 6))),
        hAssign dvTmp1 (eLoad (eAdd (eV dvTmp2) (eC 3))),
        hAssign dvTmp3 (eLoad (eAdd (eV dvTmp2) (eC 4))),
        hAssign dvTmp2 (eLoad (eAdd (eV dvTmp2) (eC 5))),
        hAssign dvTmp1 (eShl (eV dvTmp1) (eC m)),
        hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvTmp3)),
        hAssign dvTmp6 (eShr (eV dvTmp2) (eC (2 * m + 2))),
        hAssign dvTmp6 (eAnd (eV dvTmp6) (eC (lanePackJ (2 ^ m) - 1))),
        hAssign dvTmp6 (eXor (eV dvTmpB) (eV dvTmp6)),
        hAssign dvTmp7 (eShr (eV dvTmp2) (eC (lanePackBits m))),
        hAssign dvTmp7 (eXor (eV dvTmpC) (eV dvTmp7)),
        packPreHEncodeNP m,
        hStore (eV dvHeap) (eV dvTmp1),
        hAssign dvHeap (eAdd (eV dvHeap) (eC 1)) ]).NoStoreOut = true := by
    dsimp only [packPreHEncodeNP, mSeqList]
    repeat' first
      | with_reducible apply packPre_seq_nso
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact hStore_noStoreOut _ _
  have h4A : w4 dvTmpA = ix := packPre_keep f4 rfl (packPre_keep f3 rfl v2)
  have h4B : w4 dvTmpB = j := packPre_keep f4 rfl v3
  refine packPre_runs_post
    (packPre_r_for0_c hw dvJ dvJBnd (2 ^ m) _ (66 * w + 2390) hw4 rfl rfl rfl hdw hNS Inv
      (fun k wa wb he ⟨h1, h2, h3⟩ =>
        ⟨(he dvHeap (by decide) (by decide) (by decide)).symm.trans h1,
          fun h0 hh0 => (packPre_he_heap he rfl rfl
            (le_trans hhp300 (Nat.le_add_right _ _))).trans (h2 h0 hh0),
          packPre_he_fr he rfl rfl h3⟩)
      ⟨packPre_fr_getR0 r04 rfl hHp, fun _ h => absurd h (Nat.not_lt_zero _),
        packPre_fr_refl _ _ w4⟩
      (fun h0 hh0 wk hwk hkj hkb ⟨hkhp, hprev, hfr⟩ => ?_))
    (fun w5 ⟨h5hp, h5el, fr5⟩ => by
      have holen : out.length = 2 ^ m := by simp [out, ppr_st2InBList]
      refine ⟨by rw [holen]; exact h5hp, fun k => ?_, ?_⟩
      · have hk : k.val < 2 ^ m := k.isLt.trans_eq holen
        simp only [out, ppr_st2InBList, List.getElem_map, List.getElem_finRange]
        exact h5el k.val hk
      · rw [holen]
        exact packPre_fr_transB (packPre_fr_monoB r04 rfl (fun _ h => h.elim))
          fr5 rfl (fun _ h => h))
  let t := ix * 2 ^ m + h0
  have ht_lt : t < nX * 2 ^ m := packPre_mul_add_lt hix hh0
  have hrd : ∀ d < 6, wk (graphP + 6 * t + d) = wm (graphP + 6 * t + d) := fun d hd => by
    have h3 : 300 ≤ graphP + 6 * t + d :=
      le_trans hgr300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hlt : graphP + 6 * t + d < hpS := packPre_idx_lt ht_lt hd hgr_le
    exact (packPre_fr_getH hfr rfl h3 (fun h => Nat.not_le_of_lt hlt h.1)).trans
      (packPre_fr_getH r04 rfl h3 id)
  obtain ⟨gi3, gi4, gi5⟩ := hGrIn t ht_lt
  have h3e := hrd 3 (by decide); have h4e := hrd 4 (by decide); have h5e := hrd 5 (by decide)
  refine packPre_runs_post
    (ppr_st2_emitInB_body hw m hwk hL h2L hix hj hg hh0 hB_w hgr300 hgr_le hhp_w
      (h3e.symm ▸ gi3) (h4e.symm ▸ gi4) (h5e.symm ▸ gi5)
      (packPre_fr_getR hfr hm300 rfl h4A) (packPre_fr_getR hfr hm300 rfl h4B)
      (packPre_fr_getR hfr hm300 rfl v4) hkj
      (packPre_fr_getR hfr hm300 rfl (packPre_fr_getR0 r04 rfl hCG))
      (packPre_fr_getR hfr hm300 rfl (packPre_fr_getR0 r04 rfl hWG)) hkhp)
    fun wa ⟨hahp, hael, fra⟩ => ?_
  have hma : ∀ x, x = hpS + h0 → 300 ≤ x := by
    rintro _ rfl; exact le_trans hhp300 (Nat.le_add_right _ _)
  refine ⟨packPre_fr_getR fra hma rfl hkj, packPre_fr_getR fra hma rfl hkb, hahp,
    fun i hi => ?_,
    packPre_fr_transB hfr fra rfl (by
      rintro _ rfl; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hh0 hpS⟩)⟩
  by_cases hlt : i < h0
  · exact (packPre_fr_getH fra rfl (by omega) (by omega)).trans (hprev i hlt)
  · have : i = h0 := by omega
    subst this
    refine hael.trans ?_
    dsimp only [ppr_st2InBEntry]
    rw [h3e, h4e, h5e]

private lemma ppr_st2_sidePass {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (hdrSlot degOff slotOff : ℕ) (emitBundles : MemStmt) (emitCost bCap maxDeg : ℕ)
    (bList : ℕ → List ℕ)
    {vTbl a1P hdrP hpStart nNP nB nA0 nV1 : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hHdrS : decide (32 ≤ hdrSlot ∧ hdrSlot < 300 ∧ hdrSlot ∉ ppr_st2SideClobs) = true)
    (hDegOff : degOff < 5) (hSlotOff : slotOff < 5) (hEmitNS : emitBundles.NoStoreOut = true)
    (hv300 : 300 ≤ vTbl) (hv_le : vTbl + 5 * nV1 ≤ hdrP)
    (ha1_300 : 300 ≤ a1P) (ha1_le : a1P + nA0 ≤ hdrP)
    (hhdr_le : hdrP + 2 * nV1 ≤ hpStart) (hBA_w : nB + nA0 < 2 ^ w)
    (hTag : ∀ a, a < nA0 → wm (a1P + a) ≤ nA0)
    (hVert : ∀ i, i < nV1 →
      let deg := wm (vTbl + 5 * i + degOff)
      let slotP := wm (vTbl + 5 * i + slotOff)
      deg ≤ maxDeg ∧ (0 < deg → 300 ≤ slotP ∧ slotP + 2 * deg ≤ hdrP ∧
        ∀ j, j < deg → wm (slotP + 2 * j) < nA0))
    (hbLen : ∀ q, q < nNP → (bList q).length ≤ bCap)
    (hCap_w : hpStart + ∑ i : Fin nV1,
      ((if i.val < nNP then bCap else 0) + wm (vTbl + 5 * i.val + degOff)) < 2 ^ w)
    (hEmit : ∀ (q hpS : ℕ) (wa : ℕ → ℕ),
      q < nNP → (∀ x, wa x < 2 ^ w) → hpStart ≤ hpS → hpS + bCap < 2 ^ w →
      (∀ s, 32 ≤ s → s < 300 → s ∉ ppr_st2SideClobs → wa s = wm s) →
      (∀ x, 300 ≤ x → x < hdrP → wa x = wm x) →
      wa dvI = q → wa dvHeap = hpS →
      packPre_Runs w R A u Dc emitBundles wa emitCost
        (fun wb =>
          wb dvHeap = hpS + (bList q).length ∧
          (∀ k : Fin (bList q).length, wb (hpS + k.val) = (bList q)[k.val]'k.isLt) ∧
          packPre_Fr ppr_st2EmitBClobs (fun x => hpS ≤ x ∧ x < hpS + (bList q).length) wa wb))
    (hP2 : wm dvP2 = nV1) (hWE : wm dvWorkE = nNP) (hWF : wm dvWorkF = nB)
    (hA0 : wm dvAux0 = vTbl) (hP0 : wm dvP0 = a1P)
    (hHS : wm hdrSlot = hdrP) (hHp : wm dvHeap = hpStart) :
    let cap : Fin nV1 → ℕ := fun i =>
      (if i.val < nNP then bCap else 0) + wm (vTbl + 5 * i.val + degOff)
    let fullL : ℕ → List ℕ := fun i =>
      (if i < nNP then bList i else []) ++
        ppr_st2NonTTList (fun a => wm (a1P + a)) wm
          (wm (vTbl + 5 * i + slotOff)) nB (wm (vTbl + 5 * i + degOff))
    let stepC := 132 * w + 1360 + emitCost + maxDeg * (66 * w + 1104)
    packPre_Runs w R A u Dc (packPreSt2SidePass hdrSlot degOff slotOff emitBundles) wm
      (150 + nV1 * (stepC + 174))
      (fun wm' =>
        hpStart ≤ wm' dvHeap ∧ wm' dvHeap ≤ hpStart + ∑ i : Fin nV1, cap i ∧
        (∀ i, i < nV1 →
          let p := wm' (hdrP + 2 * i)
          wm' (hdrP + 2 * i + 1) = (fullL i).length ∧
          hpStart ≤ p ∧ p + (fullL i).length ≤ wm' dvHeap ∧
          ∀ k : Fin (fullL i).length, wm' (p + k.val) = (fullL i)[k.val]'k.isLt) ∧
        packPre_Fr ppr_st2SideClobs
          (fun x => (hdrP ≤ x ∧ x < hdrP + 2 * nV1) ∨ (hpStart ≤ x ∧ x < wm' dvHeap)) wm wm') := by
  intro cap fullL stepC
  have hhdr300 : 300 ≤ hdrP := le_trans hv300 (le_trans (Nat.le_add_right _ _) hv_le)
  have hhpS300 : 300 ≤ hpStart := le_trans hhdr300 (le_trans (Nat.le_add_right _ _) hhdr_le)
  have hHdrS2 : decide (32 ≤ hdrSlot ∧ hdrSlot < 300) = true :=
    decide_eq_true ⟨(of_decide_eq_true hHdrS).1, (of_decide_eq_true hHdrS).2.1⟩
  let RowOK : (ℕ → ℕ) → ℕ → Prop := fun wk i =>
    let p := wk (hdrP + 2 * i)
    wk (hdrP + 2 * i + 1) = (fullL i).length ∧
    hpStart ≤ p ∧ p + (fullL i).length ≤ wk dvHeap ∧
    ∀ k : Fin (fullL i).length, wk (p + k.val) = (fullL i)[k.val]'k.isLt
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    hpStart ≤ wk dvHeap ∧ wk dvHeap ≤ hpStart + finPrefixTake cap k ∧
    (∀ i, i < k → RowOK wk i) ∧
    packPre_Fr ppr_st2SideClobs
      (fun x => (hdrP ≤ x ∧ x < hdrP + 2 * nV1) ∨ (hpStart ≤ x ∧ x < wk dvHeap)) wm wk
  have hNS : (mSeqList
      [ hAssign dvAux4 (eV dvHeap),
        hIfZero (eUlt (eV dvI) (eV dvWorkE)) .nop emitBundles,
        hAssign dvTmp1 (eAdd (eV dvAux0) (eMul (eV dvI) (eC 5))),
        hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC degOff))),
        hAssign dvTmp5 (eLoad (eAdd (eV dvTmp1) (eC slotOff))),
        packPreSt2EmitNonTT,
        hAssign dvTmp1 (eSub (eV dvHeap) (eV dvAux4)),
        hAssign dvTmp2 (eAdd (eV hdrSlot) (eMul (eV dvI) (eC 2))),
        hStorePair (eV dvTmp2) (eV dvAux4) (eV dvTmp1) ]).NoStoreOut = true := by
    dsimp only [packPreSt2EmitNonTT, mSeqList]
    repeat' first
      | with_reducible apply packPre_seq_nso
      | with_reducible exact hEmitNS
      | with_reducible apply hForRange_noStoreOut
      | with_reducible apply hIfZero_noStoreOut
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact hStore_noStoreOut _ _
      | with_reducible exact hStorePair_noStoreOut _ _ _
      | rfl
  refine packPre_runs_post
    (packPre_r_for0_v hw dvI dvIBnd dvP2 _ nV1 stepC hwm rfl rfl rfl rfl rfl hP2 hNS Inv
      (fun k wa wb he ⟨h1, h2, h3, h4⟩ => by
        have hhe : wb dvHeap = wa dvHeap :=
          (he dvHeap (by decide) (by decide) (by decide)).symm
        refine ⟨hhe.symm ▸ h1, hhe.symm ▸ h2, fun i hi => ?_, ?_⟩
        · obtain ⟨r1, r2, r3, rk⟩ := h3 i hi
          have hp_eq : wb (hdrP + 2 * i) = wa (hdrP + 2 * i) :=
            packPre_he_heap he rfl rfl (le_trans hhdr300 (Nat.le_add_right _ _))
          have hl_eq : wb (hdrP + 2 * i + 1) = wa (hdrP + 2 * i + 1) :=
            packPre_he_heap he rfl rfl
              (le_trans hhdr300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          dsimp only [RowOK]; rw [hp_eq, hl_eq, hhe]
          exact ⟨r1, r2, r3, fun j =>
            (packPre_he_heap he rfl rfl
              (le_trans hhpS300 (le_trans r2 (Nat.le_add_right _ _)))).trans (rk j)⟩
        · rw [hhe]; exact packPre_he_fr he rfl rfl h4)
      ⟨le_of_eq hHp.symm, by rw [hHp, finPrefixTake_zero, Nat.add_zero],
        fun _ h => absurd h (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
      (fun q hq wk hwk hki hkb ⟨hlo, hhi, hprev, hfr⟩ => ?_))
    (fun wm' ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, by rwa [finPrefixTake_full] at h2, h3, h4⟩)
  let hpq := wk dvHeap
  let deg := wm (vTbl + 5 * q + degOff)
  let slotP := wm (vTbl + 5 * q + slotOff)
  let bl := if q < nNP then bList q else []
  let el := ppr_st2NonTTList (fun a => wm (a1P + a)) wm slotP nB deg
  obtain ⟨hdeg_le, hslot_ok⟩ := hVert q hq
  have hbl_le : bl.length ≤ if q < nNP then bCap else 0 := by
    dsimp only [bl]; split_ifs with h
    · exact hbLen q h
    · exact le_rfl
  have hel_le : el.length ≤ deg := (List.length_filterMap_le _ _).trans (by simp)
  have hcap_add : finPrefixTake cap q + cap ⟨q, hq⟩ ≤ ∑ i : Fin nV1, cap i :=
    finPrefixTake_add_le cap ⟨q, hq⟩
  have hcap_q : cap ⟨q, hq⟩ = (if q < nNP then bCap else 0) + deg := rfl
  have hhpq_cap_w : hpq + ((if q < nNP then bCap else 0) + deg) < 2 ^ w := by
    have h1 : hpq + cap ⟨q, hq⟩ ≤ hpStart + (finPrefixTake cap q + cap ⟨q, hq⟩) :=
      (Nat.add_le_add_right hhi (cap ⟨q, hq⟩)).trans_eq (Nat.add_assoc _ _ _)
    exact lt_of_le_of_lt (le_trans h1 (Nat.add_le_add_left hcap_add hpStart)) hCap_w
  have hmk : ∀ x, (hdrP ≤ x ∧ x < hdrP + 2 * nV1) ∨ (hpStart ≤ x ∧ x < hpq) → 300 ≤ x := by
    rintro _ (⟨h, _⟩ | ⟨h, _⟩)
    · exact le_trans hhdr300 h
    · exact le_trans hhpS300 h
  have hwk_lo : ∀ x, 300 ≤ x → x < hdrP → wk x = wm x := fun x hx hlt =>
    packPre_fr_getH hfr rfl hx (fun h => h.elim (fun a => Nat.not_le_of_lt hlt a.1)
      (fun a => Nat.not_le_of_lt (lt_of_lt_of_le hlt
        (le_trans (Nat.le_add_right _ _) hhdr_le)) a.1))
  have hhpS_w : hpStart < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hCap_w
  dsimp only [mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by dsimp only [stepC]; ring) :
    50 + ((120 + emitCost) + ((66 * w + 210) + (140 + (140 +
      ((150 + maxDeg * (66 * w + 1104)) + (120 + ((66 * w + 210) + 220))))))) ≤ stepC)
  refine packPre_runs_seq hw hwk (packPre_r_a_v hw dvAux4 dvHeap rfl hwk rfl)
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  change w1 dvAux4 = hpq at v1
  have h1_if : packPre_Runs w R A u Dc
      (hIfZero (eUlt (eV dvI) (eV dvWorkE)) .nop emitBundles) w1 (120 + emitCost)
      (fun w2 =>
        w2 dvHeap = hpq + bl.length ∧
        (∀ k : Fin bl.length, w2 (hpq + k.val) = bl[k.val]'k.isLt) ∧
        packPre_Fr ppr_st2EmitBClobs (fun x => hpq ≤ x ∧ x < hpq + bl.length) w1 w2) := by
    refine packPre_r_ifZero_ult_v hw dvI dvWorkE rfl rfl hw1
      (packPre_keep f1 rfl hki)
      (packPre_keep f1 rfl (packPre_fr_getR hfr hmk rfl hWE)) ?_ ?_
    · intro hge wa hwa hfa
      refine packPre_runs_le (packPre_runs_post (packPre_r_nop hwa) fun wb hwb => ?_)
        (Nat.zero_le _)
      subst hwb
      have hbl0 : bl = [] := if_neg hge
      rw [hbl0]
      exact ⟨(hfa _ (by decide)).trans (packPre_keep f1 rfl rfl),
        fun k => absurd k.isLt (Nat.not_lt_zero _),
        packPre_fr_eq32 (packPre_fr_refl _ _ w1) hfa⟩
    · intro hlt wa hwa hfa
      have hbl1 : bl = bList q := if_pos hlt
      have hbc_w : hpq + bCap < 2 ^ w := by
        rw [if_pos hlt] at hhpq_cap_w; exact lt_of_le_of_lt (by omega) hhpq_cap_w
      have hreg_a : ∀ s, 32 ≤ s → s < 300 → s ∉ ppr_st2SideClobs → wa s = wm s := by
        intro s hs1 hs2 hsn
        have hne : s ≠ dvAux4 := fun h => hsn (h ▸ by decide)
        exact (hfa s hs1).trans ((f1 s hs1 hne).trans
          (hfr s hs1 hsn (fun hm => by have := hmk s hm; omega)))
      have hlo_a : ∀ x, 300 ≤ x → x < hdrP → wa x = wm x := fun x hx hl =>
        (hfa x (by omega)).trans ((packPre_keepH f1 rfl hx).trans (hwk_lo x hx hl))
      refine packPre_runs_post
        (hEmit q hpq wa hlt hwa hlo hbc_w hreg_a hlo_a
          ((hfa _ (by decide)).trans (packPre_keep f1 rfl hki))
          ((hfa _ (by decide)).trans (packPre_keep f1 rfl rfl)))
        fun wb ⟨ub1, ub2, ubf⟩ => ?_
      rw [hbl1]
      exact ⟨ub1, ub2, packPre_fr_transB
        (packPre_fr_eq32 (packPre_fr_refl _ _ w1) hfa) ubf rfl (fun _ h => h)⟩
  refine packPre_runs_seq hw hw1 h1_if fun w2 hw2 ⟨h2hp, h2bl, fr2⟩ => ?_
  have hm2 : ∀ x, hpq ≤ x ∧ x < hpq + bl.length → 300 ≤ x :=
    fun _ h => le_trans hhpS300 (le_trans hlo h.1)
  have h2I : w2 dvI = q := packPre_fr_getR fr2 hm2 rfl (packPre_keep f1 rfl hki)
  have h2A0 : w2 dvAux0 = vTbl :=
    packPre_fr_getR fr2 hm2 rfl (packPre_keep f1 rfl (packPre_fr_getR hfr hmk rfl hA0))
  have hvr_w : vTbl + 5 * q + 4 < 2 ^ w :=
    lt_trans (packPre_idx_lt hq (by decide : 4 < 5)
      (le_trans hv_le (le_trans (Nat.le_add_right _ _) hhdr_le))) hhpS_w
  refine packPre_runs_seq hw hw2
    (packPre_r_a_add_mul_c hw dvTmp1 dvAux0 dvI 5 rfl rfl (by decide) hw2 h2A0 h2I (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have hw2_lo : ∀ x, 300 ≤ x → x < hdrP → w2 x = wm x := fun x hx hl =>
    (packPre_fr_getH fr2 rfl hx (fun h => Nat.not_le_of_lt
      (lt_of_lt_of_le hl (le_trans (Nat.le_add_right _ _) (le_trans hhdr_le hlo))) h.1)).trans
      ((packPre_keepH f1 rfl hx).trans (hwk_lo x hx hl))
  have hdeg_rd : w3 (vTbl + 5 * q + degOff) = deg :=
    (packPre_keepH f3 rfl (by omega)).trans
      (hw2_lo _ (by omega) (packPre_idx_lt hq hDegOff hv_le))
  refine packPre_runs_seq hw hw3
    (packPre_r_a_load_add_c hw dvTmp4 dvTmp1 degOff rfl hw3 v3
      (by omega) (by omega) hdeg_rd)
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have hsl_rd : w4 (vTbl + 5 * q + slotOff) = slotP :=
    (packPre_keepH f4 rfl (by omega)).trans ((packPre_keepH f3 rfl (by omega)).trans
      (hw2_lo _ (by omega) (packPre_idx_lt hq hSlotOff hv_le)))
  refine packPre_runs_seq hw hw4
    (packPre_r_a_load_add_c hw dvTmp5 dvTmp1 slotOff rfl hw4 (packPre_keep f4 rfl v3)
      (by omega) (by omega) hsl_rd)
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have r25 : packPre_Fr [dvTmp1, dvTmp4, dvTmp5] (fun _ => False) w2 w5 :=
    packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ w2) f3 rfl) f4 rfl) f5 rfl
  have hw5_lo : ∀ x, 300 ≤ x → x < hdrP → w5 x = wm x := fun x hx hl =>
    (packPre_fr_getH r25 rfl hx id).trans (hw2_lo x hx hl)
  have hhdr_hp2 : hdrP ≤ hpq + bl.length :=
    le_trans (Nat.le_add_right _ _) (le_trans hhdr_le (le_trans hlo (Nat.le_add_right _ _)))
  have hslot5 : 0 < deg → 300 ≤ slotP ∧ slotP + 2 * deg ≤ hpq + bl.length ∧
      ∀ j, j < deg → w5 (slotP + 2 * j) < nA0 := fun hd0 => by
    obtain ⟨a, b, c⟩ := hslot_ok hd0
    refine ⟨a, le_trans b hhdr_hp2, fun j hj => ?_⟩
    rw [hw5_lo (slotP + 2 * j) (by omega) (packPre_idx_lt hj (by decide : 0 < 2) b)]
    exact c j hj
  have htag5 : ∀ a, a < nA0 → w5 (a1P + a) ≤ nA0 := fun a ha => by
    rw [hw5_lo _ (by omega) (lt_of_lt_of_le (Nat.add_lt_add_left ha a1P) ha1_le)]
    exact hTag a ha
  have hfn_eq : ppr_st2NonTTFn (fun a => w5 (a1P + a)) w5 slotP nB deg =
      ppr_st2NonTTFn (fun a => wm (a1P + a)) wm slotP nB deg := by
    funext i
    obtain ⟨a, b, c⟩ := hslot_ok (Nat.zero_lt_of_lt i.isLt)
    have hsi := hw5_lo (slotP + 2 * i.val) (by omega)
      (packPre_idx_lt i.isLt (by decide : 0 < 2) b)
    have hai := hw5_lo (a1P + wm (slotP + 2 * i.val)) (by omega)
      (lt_of_lt_of_le (Nat.add_lt_add_left (c i.val i.isLt) a1P) ha1_le)
    simp only [ppr_st2NonTTFn, hsi, hai]
  have hhp2_deg_w : hpq + bl.length + deg < 2 ^ w := by
    refine lt_of_le_of_lt ?_ hhpq_cap_w
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add_right hbl_le deg) hpq
  have hemitE_cost : 150 + deg * (66 * w + 930 + 174) ≤ 150 + maxDeg * (66 * w + 1104) := by
    refine Nat.add_le_add_left ?_ 150
    have heq : 66 * w + 930 + 174 = 66 * w + 1104 := by ring
    rw [heq]; exact Nat.mul_le_mul_right _ hdeg_le
  refine packPre_runs_seq hw hw5
    (packPre_runs_le
      (ppr_st2_emitNonTT hw hw5 ha1_300 (le_trans ha1_le hhdr_hp2) hhp2_deg_w hBA_w hslot5 htag5
        (packPre_keep f5 rfl v4) v5
        (packPre_fr_getR0 r25 rfl (packPre_fr_getR fr2 hm2 rfl
          (packPre_keep f1 rfl (packPre_fr_getR hfr hmk rfl hP0))))
        (packPre_fr_getR0 r25 rfl (packPre_fr_getR fr2 hm2 rfl
          (packPre_keep f1 rfl (packPre_fr_getR hfr hmk rfl hWF))))
        (packPre_fr_getR0 r25 rfl h2hp)) hemitE_cost)
    fun w6 hw6 ⟨h6hp, h6el, fr6⟩ => ?_
  have hel_eq : ppr_st2NonTTList (fun a => w5 (a1P + a)) w5 slotP nB deg = el :=
    congrArg (List.filterMap · (List.finRange deg)) hfn_eq
  rw [hel_eq] at h6hp fr6
  have h6el' : ∀ k : Fin el.length, w6 (hpq + bl.length + k.val) = el[k.val]'k.isLt := by
    have htr : ∀ (L1 : List ℕ), L1 = el →
        (∀ k : Fin L1.length, w6 (hpq + bl.length + k.val) = L1[k.val]'k.isLt) →
        ∀ k : Fin el.length, w6 (hpq + bl.length + k.val) = el[k.val]'k.isLt := by
      rintro _ rfl he; exact he
    exact htr _ hel_eq h6el
  have hm6 : ∀ x, hpq + bl.length ≤ x ∧ x < hpq + bl.length + el.length → 300 ≤ x :=
    fun _ h => le_trans hhpS300 (le_trans hlo (le_trans (Nat.le_add_right _ _) h.1))
  have h6A4 : w6 dvAux4 = hpq :=
    packPre_fr_getR fr6 hm6 rfl (packPre_fr_getR0 r25 rfl (packPre_fr_getR fr2 hm2 rfl v1))
  refine packPre_runs_seq hw hw6
    (packPre_r_a_sub_v hw dvTmp1 dvHeap dvAux4 rfl rfl hw6 h6hp h6A4
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  have hsub_eq : hpq + bl.length + el.length - hpq = bl.length + el.length := by omega
  rw [hsub_eq] at v7
  have hHdrS_ne : ∀ (c : List ℕ), c.all (fun x => ppr_st2SideClobs.elem x) = true →
      decide (32 ≤ hdrSlot ∧ hdrSlot < 300 ∧ hdrSlot ∉ c) = true := fun c hc => by
    obtain ⟨a, b, hn⟩ := of_decide_eq_true hHdrS
    exact decide_eq_true ⟨a, b, fun hm =>
      hn (List.mem_of_elem_eq_true (List.all_eq_true.mp hc _ hm))⟩
  have h7HS : w7 hdrSlot = hdrP :=
    packPre_keep f7 (decide_eq_true ⟨(of_decide_eq_true hHdrS).1,
        fun h => (of_decide_eq_true hHdrS).2.2 (h ▸ by decide)⟩)
      (packPre_fr_getR fr6 hm6 (hHdrS_ne _ rfl)
        (packPre_fr_getR0 r25 (decide_eq_true ⟨(of_decide_eq_true hHdrS).1,
            (of_decide_eq_true (hHdrS_ne _ rfl)).2.2⟩)
          (packPre_fr_getR fr2 hm2 (hHdrS_ne _ rfl)
            (packPre_keep f1 (decide_eq_true ⟨(of_decide_eq_true hHdrS).1,
                fun h => (of_decide_eq_true hHdrS).2.2 (h ▸ by decide)⟩)
              (packPre_fr_getR hfr hmk hHdrS hHS)))))
  have h6I : w6 dvI = q :=
    packPre_fr_getR fr6 hm6 rfl (packPre_fr_getR0 r25 rfl h2I)
  have hhq1_w : hdrP + 2 * q + 1 < 2 ^ w :=
    lt_trans (packPre_idx_lt hq (by decide : 1 < 2) hhdr_le) hhpS_w
  refine packPre_runs_seq hw hw7
    (packPre_r_a_add_mul_c hw dvTmp2 hdrSlot dvI 2 hHdrS2 rfl (by decide) hw7
      h7HS (packPre_keep f7 rfl h6I) (lt_of_le_of_lt (Nat.le_add_right _ _) hhq1_w))
    fun w8 hw8 ⟨v8, f8⟩ => ?_
  refine packPre_runs_post
    (packPre_r_pair_vv hw dvTmp2 dvAux4 dvTmp1 rfl rfl rfl hw8 v8
      (le_trans hhdr300 (Nat.le_add_right _ _)) hhq1_w
      (packPre_keep f8 rfl (packPre_keep f7 rfl h6A4)) (packPre_keep f8 rfl v7))
    fun w9 ⟨u0, u1, fp9⟩ => ?_
  have hm9 : ∀ x, x = hdrP + 2 * q ∨ x = hdrP + 2 * q + 1 → 300 ≤ x := by
    rintro _ (rfl | rfl)
    · exact le_trans hhdr300 (Nat.le_add_right _ _)
    · exact le_trans hhdr300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have h9hp : w9 dvHeap = hpq + bl.length + el.length :=
    packPre_fr_getR fp9 hm9 rfl (packPre_keep f8 rfl (packPre_keep f7 rfl h6hp))
  have h9_hi : w9 dvHeap ≤ hpStart + finPrefixTake cap (q + 1) := by
    rw [h9hp, finPrefixTake_succ cap hq, hcap_q, ← Nat.add_assoc, Nat.add_assoc hpq]
    exact Nat.add_le_add hhi (Nat.add_le_add hbl_le hel_le)
  have h9_lo : hpStart ≤ w9 dvHeap := by
    rw [h9hp]; exact le_trans hlo (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  let mod9 : ℕ → Prop := fun x =>
    (hdrP ≤ x ∧ x < hdrP + 2 * nV1) ∨ (hpStart ≤ x ∧ x < hpq + bl.length + el.length)
  have hfr9 : packPre_Fr ppr_st2SideClobs mod9 wm w9 := by
    have t0 : packPre_Fr ppr_st2SideClobs mod9 wm wk :=
      packPre_fr_monoB hfr rfl (fun _ h => h.elim Or.inl (fun ⟨a, b⟩ =>
        Or.inr ⟨a, lt_of_lt_of_le b (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩))
    have t1 := packPre_fr_reg t0 f1 rfl
    have t2 := packPre_fr_transB t1 fr2 rfl (fun _ ⟨a, b⟩ =>
      Or.inr ⟨le_trans hlo a, lt_of_lt_of_le b (Nat.le_add_right _ _)⟩)
    have t5 := packPre_fr_transB t2 r25 rfl (fun _ h => h.elim)
    have t6 := packPre_fr_transB t5 fr6 rfl (fun _ ⟨a, b⟩ =>
      Or.inr ⟨le_trans hlo (le_trans (Nat.le_add_right _ _) a), b⟩)
    have t8 := packPre_fr_reg (packPre_fr_reg t6 f7 rfl) f8 rfl
    exact packPre_fr_transB t8 fp9 rfl (by
      rintro _ (rfl | rfl)
      · exact Or.inl ⟨Nat.le_add_right _ _, packPre_idx_lt hq (by decide : 0 < 2) le_rfl⟩
      · exact Or.inl ⟨le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
          packPre_idx_lt hq (by decide : 1 < 2) le_rfl⟩)
  have h96 : ∀ x, 300 ≤ x → x ≠ hdrP + 2 * q → x ≠ hdrP + 2 * q + 1 → w9 x = w6 x :=
    fun x hx h1 h2 => (packPre_fr_getH fp9 rfl hx (fun h => h.elim h1 h2)).trans
      ((packPre_keepH f8 rfl hx).trans (packPre_keepH f7 rfl hx))
  have h6k_lt : ∀ x, 300 ≤ x → x < hpq → w6 x = wk x := fun x hx hl =>
    (packPre_fr_getH fr6 rfl hx
      (fun h => Nat.not_le_of_lt (lt_of_lt_of_le hl (Nat.le_add_right _ _)) h.1)).trans
      ((packPre_fr_getH r25 rfl hx id).trans
        ((packPre_fr_getH fr2 rfl hx (fun h => Nat.not_le_of_lt hl h.1)).trans
          (packPre_keepH f1 rfl hx)))
  have h6IB : w6 dvIBnd = nV1 :=
    packPre_fr_getR fr6 hm6 rfl (packPre_fr_getR0 r25 rfl
      (packPre_fr_getR fr2 hm2 rfl (packPre_keep f1 rfl hkb)))
  refine ⟨packPre_fr_getR fp9 hm9 rfl (packPre_keep f8 rfl (packPre_keep f7 rfl h6I)),
    packPre_fr_getR fp9 hm9 rfl (packPre_keep f8 rfl (packPre_keep f7 rfl h6IB)),
    h9_lo, h9_hi, fun i hi => ?_, by rw [h9hp]; exact hfr9⟩
  have hhq1_lt_hpS : hdrP + 2 * q + 1 < hpStart :=
    packPre_idx_lt hq (by decide : 1 < 2) hhdr_le
  by_cases hlt : i < q
  · obtain ⟨r1, r2, r3, rk⟩ := hprev i hlt
    have hkh : ∀ d < 2, w9 (hdrP + 2 * i + d) = wk (hdrP + 2 * i + d) := fun d hd => by
      have h3 : 300 ≤ hdrP + 2 * i + d :=
        le_trans hhdr300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hli : hdrP + 2 * i + d < hdrP + 2 * q := packPre_idx_lt hlt hd le_rfl
      have hlp : hdrP + 2 * i + d < hpq :=
        lt_of_lt_of_le (lt_trans hli (lt_of_le_of_lt (Nat.le_add_right _ _) hhq1_lt_hpS)) hlo
      exact (h96 _ h3 (Nat.ne_of_lt hli)
        (Nat.ne_of_lt (lt_of_lt_of_le hli (Nat.le_add_right _ _)))).trans (h6k_lt _ h3 hlp)
    dsimp only [RowOK]
    rw [show w9 (hdrP + 2 * i) = wk (hdrP + 2 * i) from hkh 0 (by decide), hkh 1 (by decide)]
    have hhpq_le9 : hpq ≤ w9 dvHeap := by
      rw [h9hp]; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    refine ⟨r1, r2, le_trans r3 hhpq_le9, fun k => ?_⟩
    have hge : hpStart ≤ wk (hdrP + 2 * i) + k.val := le_trans r2 (Nat.le_add_right _ _)
    have h3 : 300 ≤ wk (hdrP + 2 * i) + k.val := le_trans hhpS300 hge
    have hlk : wk (hdrP + 2 * i) + k.val < hpq :=
      lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) r3
    have hgt1 : hdrP + 2 * q + 1 < wk (hdrP + 2 * i) + k.val := lt_of_lt_of_le hhq1_lt_hpS hge
    exact (h96 _ h3 (Nat.ne_of_gt (lt_of_le_of_lt (Nat.le_add_right _ _) hgt1))
      (Nat.ne_of_gt hgt1)).trans ((h6k_lt _ h3 hlk).trans (rk k))
  · have hqe : i = q := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) (Nat.le_of_not_lt hlt)
    subst hqe
    have hfl_len : (fullL i).length = bl.length + el.length := List.length_append
    dsimp only [RowOK]; rw [u0, u1, h9hp]
    refine ⟨hfl_len.symm, hlo, le_of_eq (by rw [hfl_len, Nat.add_assoc]), fun k => ?_⟩
    have hge : hpStart ≤ hpq + k.val := le_trans hlo (Nat.le_add_right _ _)
    have h3 : 300 ≤ hpq + k.val := le_trans hhpS300 hge
    have hgt1 : hdrP + 2 * i + 1 < hpq + k.val := lt_of_lt_of_le hhq1_lt_hpS hge
    refine (h96 _ h3 (Nat.ne_of_gt (lt_of_le_of_lt (Nat.le_add_right _ _) hgt1))
      (Nat.ne_of_gt hgt1)).trans ?_
    change w6 (hpq + k.val) = (bl ++ el)[k.val]'k.isLt
    by_cases hkb' : k.val < bl.length
    · rw [List.getElem_append_left hkb']
      exact (packPre_fr_getH fr6 rfl h3
        (fun h => Nat.not_le_of_lt (Nat.add_lt_add_left hkb' hpq) h.1)).trans
        ((packPre_fr_getH r25 rfl h3 id).trans (h2bl ⟨k.val, hkb'⟩))
    · have hke : k.val - bl.length < el.length := by
        have := k.isLt.trans_eq hfl_len; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hkb')]
      have haddr : hpq + k.val = hpq + bl.length + (k.val - bl.length) := by omega
      rw [haddr]; exact h6el' ⟨k.val - bl.length, hke⟩

private lemma ppr_st2_sum_ite_lt (n k c : ℕ) (hk : k ≤ n) :
    (∑ i : Fin n, if i.val < k then c else 0) = k * c := by
  change finPrefixTake (fun _ : Fin n => c) k = k * c
  induction k with
  | zero => simp [finPrefixTake_zero]
  | succ j ih =>
    rw [finPrefixTake_succ _ hk, ih (Nat.le_of_succ_le hk), Nat.add_mul, Nat.one_mul]

private lemma ppr_st2_cost_le (m nX L'' w nNTT : ℕ) (hNTT : nNTT ≤ packPreNumA0 m nX L'') :
    let nA0 := packPreNumA0 m nX L''
    let nB := packPreNumB m nX L''
    let nV1 := packPreNumV1 m nX L''
    let K := 2 ^ (2 * m + 2)
    let deg1 := canonPackDeg1 m
    1220 + ((132 * w + 830) + ((66 * w + 530 + nA0 * (66 * w + 1434)) +
      ((150 + nB * (132 * w + 4800 + K * (66 * w + 1954) + 174)) +
        ((150 + nNTT * (132 * w + 1790 + 174)) +
          ((150 + nV1 * (132 * w + 1360 + (680 + 2 ^ m * 1094) +
              deg1 * (66 * w + 1104) + 174)) +
            (150 + nV1 * (132 * w + 1360 + (780 + 2 ^ m * (66 * w + 2564)) +
              deg1 * (66 * w + 1104) + 174))))))) ≤
      packPreSt2Cost m nX L'' w := by
  intro nA0 nB nV1 K deg1
  have hK : nB * K = nA0 := (packPre_numA0_eq m nX L'').symm
  have hP3 : nNTT * (132 * w + 1790 + 174) ≤ nA0 * (132 * w + 1790 + 174) :=
    Nat.mul_le_mul_right _ hNTT
  have hP2 : nB * (132 * w + 4800 + K * (66 * w + 1954) + 174) =
      nB * (132 * w + 4974) + nA0 * (66 * w + 1954) := by
    rw [← hK]; ring
  have hstep1 :
      1220 + ((132 * w + 830) + ((66 * w + 530 + nA0 * (66 * w + 1434)) +
        ((150 + nB * (132 * w + 4800 + K * (66 * w + 1954) + 174)) +
          ((150 + nNTT * (132 * w + 1790 + 174)) +
            ((150 + nV1 * (132 * w + 1360 + (680 + 2 ^ m * 1094) +
                deg1 * (66 * w + 1104) + 174)) +
              (150 + nV1 * (132 * w + 1360 + (780 + 2 ^ m * (66 * w + 2564)) +
                deg1 * (66 * w + 1104) + 174))))))) ≤
      nA0 * (264 * w + 5352) + nB * (132 * w + 4974) +
        nV1 * (2 ^ m * (66 * w + 3658) + deg1 * (132 * w + 2208) + (264 * w + 4528)) +
        (198 * w + 3180) := by
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hP3 150) _) _) _) _) _) ?_
    rw [hP2]; exact le_of_eq (by ring)
  refine le_trans hstep1 ?_
  have hcA : 264 * w + 5352 ≤ 300 * w + 6000 :=
    Nat.add_le_add (Nat.mul_le_mul_right w (by decide)) (by decide)
  have hcB : 132 * w + 4974 ≤ 200 * w + 5500 :=
    Nat.add_le_add (Nat.mul_le_mul_right w (by decide)) (by decide)
  have hcV : 2 ^ m * (66 * w + 3658) + deg1 * (132 * w + 2208) + (264 * w + 4528) ≤
      (canonPackDeg2 m + 1) * (300 * w + 6000) := by
    have h1 : 66 * w + 3658 ≤ 300 * w + 6000 :=
      Nat.add_le_add (Nat.mul_le_mul_right w (by decide)) (by decide)
    have h2 : 132 * w + 2208 ≤ 300 * w + 6000 :=
      Nat.add_le_add (Nat.mul_le_mul_right w (by decide)) (by decide)
    have h3 : 264 * w + 4528 ≤ 300 * w + 6000 :=
      Nat.add_le_add (Nat.mul_le_mul_right w (by decide)) (by decide)
    have heq : (canonPackDeg2 m + 1) * (300 * w + 6000) =
        2 ^ m * (300 * w + 6000) + deg1 * (300 * w + 6000) + (300 * w + 6000) := by
      dsimp only [canonPackDeg2, deg1]; ring
    rw [heq]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h1)
      (Nat.mul_le_mul_left _ h2)) h3
  have hc0 : 198 * w + 3180 ≤ 300 * w + 4000 :=
    Nat.add_le_add (Nat.mul_le_mul_right w (by decide)) (by decide)
  dsimp only [packPreSt2Cost]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ hcA) (Nat.mul_le_mul_left _ hcB))
    (Nat.mul_le_mul_left _ hcV)) hc0

private def ppr_st2TTTag (wm : ℕ → ℕ) (aTbl nNP a : ℕ) : ℕ :=
  if wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP then 0 else 1

private def ppr_st2SideOK (wm : ℕ → ℕ) (hdrP hpLo hpHi : ℕ) (fullL : ℕ → List ℕ)
    (nV1 : ℕ) : Prop :=
  ∀ i, i < nV1 →
    let p := wm (hdrP + 2 * i)
    wm (hdrP + 2 * i + 1) = (fullL i).length ∧
    hpLo ≤ p ∧ p + (fullL i).length ≤ hpHi ∧
    ∀ k : Fin (fullL i).length, wm (p + k.val) = (fullL i)[k.val]'k.isLt

private lemma ppr_st2_sideRow_congr {wm : ℕ → ℕ} {p len hp1 hp2 hpHi : ℕ}
    {L1 L2 : List ℕ} (hL : L1 = L2) (hhp : hp2 ≤ hp1)
    (h : len = L1.length ∧ hp1 ≤ p ∧ p + L1.length ≤ hpHi ∧
      ∀ k : Fin L1.length, wm (p + k.val) = L1[k.val]'k.isLt) :
    len = L2.length ∧ hp2 ≤ p ∧ p + L2.length ≤ hpHi ∧
      ∀ k : Fin L2.length, wm (p + k.val) = L2[k.val]'k.isLt := by
  subst hL; exact ⟨h.1, le_trans hhp h.2.1, h.2.2.1, h.2.2.2⟩

private lemma ppr_st2_nonTTList_congr {a1 a2 w1 w2 : ℕ → ℕ} {slotP nB deg nA0 : ℕ}
    (hs : ∀ j, j < deg → w1 (slotP + 2 * j) = w2 (slotP + 2 * j) ∧ w2 (slotP + 2 * j) < nA0)
    (ha : ∀ a, a < nA0 → a1 a = a2 a) :
    ppr_st2NonTTList a1 w1 slotP nB deg = ppr_st2NonTTList a2 w2 slotP nB deg := by
  dsimp only [ppr_st2NonTTList]
  refine List.filterMap_congr fun i _ => ?_
  obtain ⟨h1, h2⟩ := hs i.val i.isLt
  dsimp only [ppr_st2NonTTFn]; rw [h1, ha _ h2]

private lemma ppr_st2_inBList_congr {m L'' nX graphP q : ℕ} {w1 w2 : ℕ → ℕ}
    (hq : q < packPreNumNP m nX L'')
    (hgr : ∀ t, t < nX * 2 ^ m → ∀ d < 6, w1 (graphP + 6 * t + d) = w2 (graphP + 6 * t + d)) :
    ppr_st2InBList m L'' w1 graphP q = ppr_st2InBList m L'' w2 graphP q := by
  obtain ⟨_, _, hix⟩ := ppr_st2_decodeNP_lt hq
  dsimp only [ppr_st2InBList]
  refine List.map_congr_left fun h0 _ => ?_
  have ht := packPre_mul_add_lt hix h0.isLt
  dsimp only [ppr_st2InBEntry]
  rw [hgr _ ht 3 (by decide), hgr _ ht 4 (by decide), hgr _ ht 5 (by decide)]

private lemma ppr_st2_run_sides {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {nX L L'' graphP vTbl a1P cOut cIn hp3 : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (hgr300 : 300 ≤ graphP) (hgr_le : graphP + 6 * (nX * 2 ^ m) ≤ cOut)
    (hv300 : 300 ≤ vTbl) (hv_le : vTbl + 5 * packPreNumV1 m nX L'' ≤ cOut)
    (ha1_300 : 300 ≤ a1P) (ha1_le : a1P + packPreNumA0 m nX L'' ≤ cOut)
    (hco_eq : cIn = cOut + 2 * packPreNumV1 m nX L'')
    (hci_le : cIn + 2 * packPreNumV1 m nX L'' ≤ hp3)
    (hhp_w : hp3 + 2 * (packPreNumB m nX L'' + packPreNumA0 m nX L'') < 2 ^ w)
    (hGrIn : ∀ t, t < nX * 2 ^ m →
      wm (graphP + 6 * t + 3) < nX ∧ wm (graphP + 6 * t + 4) < 2 ^ m ∧
        wm (graphP + 6 * t + 5) < 2 ^ L)
    (hTag : ∀ a, a < packPreNumA0 m nX L'' → wm (a1P + a) ≤ packPreNumA0 m nX L'')
    (hVOut : ∀ i, i < packPreNumV1 m nX L'' →
      let deg := wm (vTbl + 5 * i + 0); let slotP := wm (vTbl + 5 * i + 3)
      deg ≤ canonPackDeg1 m ∧ (0 < deg → 300 ≤ slotP ∧ slotP + 2 * deg ≤ cOut ∧
        ∀ j, j < deg → wm (slotP + 2 * j) < packPreNumA0 m nX L''))
    (hVIn : ∀ i, i < packPreNumV1 m nX L'' →
      let deg := wm (vTbl + 5 * i + 1); let slotP := wm (vTbl + 5 * i + 4)
      deg ≤ canonPackDeg1 m ∧ (0 < deg → 300 ≤ slotP ∧ slotP + 2 * deg ≤ cOut ∧
        ∀ j, j < deg → wm (slotP + 2 * j) < packPreNumA0 m nX L''))
    (hSumOut : ∑ i : Fin (packPreNumV1 m nX L''), wm (vTbl + 5 * i.val + 0) =
      packPreNumA0 m nX L'')
    (hSumIn : ∑ i : Fin (packPreNumV1 m nX L''), wm (vTbl + 5 * i.val + 1) =
      packPreNumA0 m nX L'')
    (hCG : wm dvCurGraph = graphP) (hWG : wm dvWorkG = L'')
    (hWH : wm dvWorkH = 2 ^ L'' - 1) (hP2 : wm dvP2 = packPreNumV1 m nX L'')
    (hWE : wm dvWorkE = packPreNumNP m nX L'') (hWF : wm dvWorkF = packPreNumB m nX L'')
    (hA0 : wm dvAux0 = vTbl) (hP0 : wm dvP0 = a1P)
    (hWA : wm dvWorkA = cOut) (hWB : wm dvWorkB = cIn) (hHp : wm dvHeap = hp3) :
    let nNP := packPreNumNP m nX L''
    let nB := packPreNumB m nX L''
    let nA0 := packPreNumA0 m nX L''
    let nV1 := packPreNumV1 m nX L''
    let deg1 := canonPackDeg1 m
    let outL : ℕ → List ℕ := fun i =>
      (if i < nNP then ppr_st2OutBList m L'' i else []) ++
        ppr_st2NonTTList (fun a => wm (a1P + a)) wm
          (wm (vTbl + 5 * i + 3)) nB (wm (vTbl + 5 * i + 0))
    let inL : ℕ → List ℕ := fun i =>
      (if i < nNP then ppr_st2InBList m L'' wm graphP i else []) ++
        ppr_st2NonTTList (fun a => wm (a1P + a)) wm
          (wm (vTbl + 5 * i + 4)) nB (wm (vTbl + 5 * i + 1))
    packPre_Runs w R A u Dc
      (.seq (packPreSt2SidePass dvWorkA 0 3 (packPreSt2EmitOutB m))
        (packPreSt2SidePass dvWorkB 1 4 (packPreSt2EmitInB m)))
      wm ((150 + nV1 * (132 * w + 1360 + (680 + 2 ^ m * 1094) +
            deg1 * (66 * w + 1104) + 174)) +
          (150 + nV1 * (132 * w + 1360 + (780 + 2 ^ m * (66 * w + 2564)) +
            deg1 * (66 * w + 1104) + 174)))
      (fun wm' =>
        hp3 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp3 + 2 * (nB + nA0) ∧
        ppr_st2SideOK wm' cOut hp3 (wm' dvHeap) outL nV1 ∧
        ppr_st2SideOK wm' cIn hp3 (wm' dvHeap) inL nV1 ∧
        packPre_Fr ppr_st2SideClobs
          (fun x => (cOut ≤ x ∧ x < cIn + 2 * nV1) ∨ (hp3 ≤ x ∧ x < wm' dvHeap)) wm wm') := by
  intro nNP nB nA0 nV1 deg1 outL inL
  have hNP_le_V1 : nNP ≤ nV1 := Nat.le_add_right _ _
  have hsumB : (∑ i : Fin nV1, if i.val < nNP then 2 ^ m else 0) = nB :=
    (ppr_st2_sum_ite_lt nV1 nNP (2 ^ m) hNP_le_V1).trans (packPre_numB_eq m nX L'').symm
  have hcapOut : (∑ i : Fin nV1,
      ((if i.val < nNP then 2 ^ m else 0) + wm (vTbl + 5 * i.val + 0))) = nB + nA0 := by
    rw [Finset.sum_add_distrib, hsumB, hSumOut]
  have hcapIn : (∑ i : Fin nV1,
      ((if i.val < nNP then 2 ^ m else 0) + wm (vTbl + 5 * i.val + 1))) = nB + nA0 := by
    rw [Finset.sum_add_distrib, hsumB, hSumIn]
  have hco_le_ci : cOut ≤ cIn := hco_eq ▸ Nat.le_add_right _ _
  have hco_le_hp3 : cOut + 2 * nV1 ≤ hp3 :=
    le_trans (le_of_eq hco_eq.symm) (le_trans (Nat.le_add_right _ _) hci_le)
  have hco300 : 300 ≤ cOut := le_trans hv300 (le_trans (Nat.le_add_right _ _) hv_le)
  have hhp3_300 : 300 ≤ hp3 := le_trans hco300 (le_trans (Nat.le_add_right _ _) hco_le_hp3)
  have hBA_w : nB + nA0 < 2 ^ w := by
    change hp3 + 2 * (nB + nA0) < 2 ^ w at hhp_w; omega
  have hB_w : nB < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hBA_w
  have hcapO_w : hp3 + ∑ i : Fin nV1,
      ((if i.val < nNP then 2 ^ m else 0) + wm (vTbl + 5 * i.val + 0)) < 2 ^ w := by
    rw [hcapOut]; change hp3 + 2 * (nB + nA0) < 2 ^ w at hhp_w; omega
  refine packPre_runs_seq hw hwm
    (ppr_st2_sidePass hw dvWorkA 0 3 (packPreSt2EmitOutB m) (680 + 2 ^ m * 1094) (2 ^ m) deg1
      (ppr_st2OutBList m L'') hwm rfl (by decide) (by decide) (ppr_st2_emitOutB_nso m)
      hv300 hv_le ha1_300 ha1_le hco_le_hp3 hBA_w hTag hVOut
      (fun q _ => by simp [ppr_st2OutBList]) hcapO_w
      (fun q hpS wa hq hwa hlo hsw hreg _ haI haHp =>
        ppr_st2_emitOutB hw m hwa hL h2L hq hB_w (le_trans hhp3_300 hlo) hsw haI
          ((hreg dvWorkG (by decide) (by decide) (by decide)).trans hWG)
          ((hreg dvWorkH (by decide) (by decide) (by decide)).trans hWH) haHp)
      hP2 hWE hWF hA0 hP0 hWA hHp)
    fun w6 hw6 ⟨h6lo, h6hi, h6ok, fr6⟩ => ?_
  rw [hcapOut] at h6hi
  let hp6 := w6 dvHeap
  have hm6 : ∀ x, (cOut ≤ x ∧ x < cOut + 2 * nV1) ∨ (hp3 ≤ x ∧ x < hp6) → 300 ≤ x := by
    rintro _ (⟨h, _⟩ | ⟨h, _⟩)
    · exact le_trans hco300 h
    · exact le_trans hhp3_300 h
  have hw6_lo : ∀ x, 300 ≤ x → x < cOut → w6 x = wm x := fun x hx hl =>
    packPre_fr_getH fr6 rfl hx (fun h => h.elim (fun a => Nat.not_le_of_lt hl a.1)
      (fun a => Nat.not_le_of_lt (lt_of_lt_of_le hl
        (le_trans (Nat.le_add_right _ _) hco_le_hp3)) a.1))
  have hTag6 : ∀ a, a < nA0 → w6 (a1P + a) ≤ nA0 := fun a ha => by
    rw [hw6_lo _ (le_trans ha1_300 (Nat.le_add_right _ _))
      (lt_of_lt_of_le (Nat.add_lt_add_left ha a1P) ha1_le)]
    exact hTag a ha
  have hV6_rd : ∀ i < nV1, ∀ d < 5, w6 (vTbl + 5 * i + d) = wm (vTbl + 5 * i + d) :=
    fun i hi d hd => hw6_lo _
      (le_trans hv300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      (packPre_idx_lt hi hd hv_le)
  have hVIn6 : ∀ i, i < nV1 →
      let deg := w6 (vTbl + 5 * i + 1); let slotP := w6 (vTbl + 5 * i + 4)
      deg ≤ deg1 ∧ (0 < deg → 300 ≤ slotP ∧ slotP + 2 * deg ≤ cIn ∧
        ∀ j, j < deg → w6 (slotP + 2 * j) < nA0) := fun i hi => by
    dsimp only; rw [hV6_rd i hi 1 (by decide), hV6_rd i hi 4 (by decide)]
    obtain ⟨hd, hs⟩ := hVIn i hi
    refine ⟨hd, fun h0 => ?_⟩
    obtain ⟨a, b, c⟩ := hs h0
    refine ⟨a, le_trans b hco_le_ci, fun j hj => ?_⟩
    rw [hw6_lo _ (le_trans a (Nat.le_add_right _ _)) (packPre_idx_lt hj (by decide : 0 < 2) b)]
    exact c j hj
  have hcapIn6 : (∑ i : Fin nV1,
      ((if i.val < nNP then 2 ^ m else 0) + w6 (vTbl + 5 * i.val + 1))) = nB + nA0 := by
    refine Eq.trans ?_ hcapIn
    exact Finset.sum_congr rfl fun i _ => by rw [hV6_rd i.val i.isLt 1 (by decide)]
  have hhp6_ba_le : hp6 + (nB + nA0) ≤ hp3 + 2 * (nB + nA0) := by
    have : hp3 + (nB + nA0) + (nB + nA0) = hp3 + 2 * (nB + nA0) := by ring
    exact (Nat.add_le_add_right h6hi _).trans_eq this
  have hcapI_w : hp6 + ∑ i : Fin nV1,
      ((if i.val < nNP then 2 ^ m else 0) + w6 (vTbl + 5 * i.val + 1)) < 2 ^ w := by
    rw [hcapIn6]; exact lt_of_le_of_lt hhp6_ba_le hhp_w
  refine packPre_runs_post
    (ppr_st2_sidePass hw dvWorkB 1 4 (packPreSt2EmitInB m)
      (780 + 2 ^ m * (66 * w + 2564)) (2 ^ m) deg1
      (ppr_st2InBList m L'' wm graphP) hw6 rfl (by decide) (by decide) (ppr_st2_emitInB_nso m)
      hv300 (le_trans hv_le hco_le_ci) ha1_300 (le_trans ha1_le hco_le_ci)
      (le_trans hci_le h6lo) hBA_w hTag6 hVIn6
      (fun q _ => by simp [ppr_st2InBList]) hcapI_w
      (fun q hpS wa hq hwa hlo hsw hreg hwa_lo haI haHp => by
        have hgr_a : ∀ t, t < nX * 2 ^ m → ∀ d < 6,
            wa (graphP + 6 * t + d) = wm (graphP + 6 * t + d) := fun t ht d hd => by
          have h3 : 300 ≤ graphP + 6 * t + d :=
            le_trans hgr300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
          have hlt := packPre_idx_lt ht hd hgr_le
          exact (hwa_lo _ h3 (lt_of_lt_of_le hlt hco_le_ci)).trans (hw6_lo _ h3 hlt)
        have hGrIn_a : ∀ t, t < nX * 2 ^ m →
            wa (graphP + 6 * t + 3) < nX ∧ wa (graphP + 6 * t + 4) < 2 ^ m ∧
              wa (graphP + 6 * t + 5) < 2 ^ L := fun t ht => by
          rw [hgr_a t ht 3 (by decide), hgr_a t ht 4 (by decide), hgr_a t ht 5 (by decide)]
          exact hGrIn t ht
        have hlist_eq := ppr_st2_inBList_congr hq hgr_a
        refine packPre_runs_post
          (ppr_st2_emitInB hw m hwa hL h2L hq hB_w hgr300
            (le_trans hgr_le (le_trans (Nat.le_add_right _ _)
              (le_trans hco_le_hp3 (le_trans h6lo hlo)))) hsw hGrIn_a haI
            ((hreg dvCurGraph (by decide) (by decide) (by decide)).trans
              (packPre_fr_getR fr6 hm6 rfl hCG))
            ((hreg dvWorkG (by decide) (by decide) (by decide)).trans
              (packPre_fr_getR fr6 hm6 rfl hWG))
            ((hreg dvWorkH (by decide) (by decide) (by decide)).trans
              (packPre_fr_getR fr6 hm6 rfl hWH)) haHp)
          fun wb hb => by rw [← hlist_eq]; exact hb)
      (packPre_fr_getR fr6 hm6 rfl hP2) (packPre_fr_getR fr6 hm6 rfl hWE)
      (packPre_fr_getR fr6 hm6 rfl hWF) (packPre_fr_getR fr6 hm6 rfl hA0)
      (packPre_fr_getR fr6 hm6 rfl hP0) (packPre_fr_getR fr6 hm6 rfl hWB) rfl)
    fun w7 ⟨h7lo, h7hi, h7ok, fr7⟩ => ?_
  rw [hcapIn6] at h7hi
  have h7_out : ppr_st2SideOK w7 cOut hp3 (w7 dvHeap) outL nV1 := by
    intro i hi
    obtain ⟨r1, r2, r3, rk⟩ := h6ok i hi
    have h76_h : ∀ d < 2, w7 (cOut + 2 * i + d) = w6 (cOut + 2 * i + d) := fun d hd => by
      have h3 : 300 ≤ cOut + 2 * i + d :=
        le_trans hco300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hlt : cOut + 2 * i + d < cIn := packPre_idx_lt hi hd (le_of_eq hco_eq.symm)
      exact packPre_fr_getH fr7 rfl h3 (fun h => h.elim (fun a => Nat.not_le_of_lt hlt a.1)
        (fun a => Nat.not_le_of_lt (lt_of_lt_of_le hlt
          (le_trans (Nat.le_add_right _ _) (le_trans hci_le h6lo))) a.1))
    dsimp only
    rw [show w7 (cOut + 2 * i) = w6 (cOut + 2 * i) from h76_h 0 (by decide), h76_h 1 (by decide)]
    refine ⟨r1, r2, le_trans r3 h7lo, fun k => ?_⟩
    have hge : hp3 ≤ w6 (cOut + 2 * i) + k.val := le_trans r2 (Nat.le_add_right _ _)
    have hlt : w6 (cOut + 2 * i) + k.val < hp6 :=
      lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) r3
    exact (packPre_fr_getH fr7 rfl (le_trans hhp3_300 hge) (fun h => h.elim
      (fun a => Nat.not_lt_of_ge (le_trans hci_le hge) a.2)
      (fun a => Nat.not_le_of_lt hlt a.1))).trans (rk k)
  have h7_in : ppr_st2SideOK w7 cIn hp3 (w7 dvHeap) inL nV1 := by
    intro i hi
    have hrow := h7ok i hi
    have hL_eq : (if i < nNP then ppr_st2InBList m L'' wm graphP i else []) ++
        ppr_st2NonTTList (fun a => w6 (a1P + a)) w6
          (w6 (vTbl + 5 * i + 4)) nB (w6 (vTbl + 5 * i + 1)) = inL i := by
      dsimp only [inL]; congr 1
      rw [hV6_rd i hi 4 (by decide), hV6_rd i hi 1 (by decide)]
      refine ppr_st2_nonTTList_congr (fun j hj => ?_) (fun a ha =>
        hw6_lo _ (le_trans ha1_300 (Nat.le_add_right _ _))
          (lt_of_lt_of_le (Nat.add_lt_add_left ha a1P) ha1_le))
      obtain ⟨sa, sb, sc⟩ := (hVIn i hi).2 (Nat.zero_lt_of_lt hj)
      exact ⟨hw6_lo _ (le_trans sa (Nat.le_add_right _ _))
        (packPre_idx_lt hj (by decide : 0 < 2) sb), sc j hj⟩
    exact ppr_st2_sideRow_congr hL_eq h6lo hrow
  refine ⟨le_trans h6lo h7lo, le_trans h7hi hhp6_ba_le, h7_out, h7_in, ?_⟩
  have t6 : packPre_Fr ppr_st2SideClobs
      (fun x => (cOut ≤ x ∧ x < cIn + 2 * nV1) ∨ (hp3 ≤ x ∧ x < w7 dvHeap)) wm w6 :=
    packPre_fr_monoB fr6 rfl (fun _ h => h.elim
      (fun ⟨a, b⟩ => Or.inl ⟨a, lt_of_lt_of_le (b.trans_eq hco_eq.symm) (Nat.le_add_right _ _)⟩)
      (fun ⟨a, b⟩ => Or.inr ⟨a, lt_of_lt_of_le b h7lo⟩))
  exact packPre_fr_transB t6 fr7 rfl (fun _ h => h.elim
    (fun ⟨a, b⟩ => Or.inl ⟨le_trans hco_le_ci a, b⟩)
    (fun ⟨a, b⟩ => Or.inr ⟨le_trans h6lo a, b⟩))

private lemma ppr_st2_run {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {nX L L'' graphP fgPtr vTbl aTbl hp0 : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (hgr300 : 300 ≤ graphP) (hgr_le : graphP + 6 * (nX * 2 ^ m) ≤ hp0)
    (hfg300 : 300 ≤ fgPtr) (hfg_le : fgPtr + 4 ≤ vTbl)
    (hv_le : vTbl + 5 * packPreNumV1 m nX L'' ≤ aTbl)
    (ha_le : aTbl + 3 * packPreNumA0 m nX L'' ≤ hp0)
    (hEnd : hp0 + packPreSt2HeapSz m nX L'' < 2 ^ w)
    (hGrOut : ∀ t, t < nX * 2 ^ m → wm (graphP + 6 * t) < nX ∧ wm (graphP + 6 * t + 2) < 2 ^ L)
    (hGrIn : ∀ t, t < nX * 2 ^ m →
      wm (graphP + 6 * t + 3) < nX ∧ wm (graphP + 6 * t + 4) < 2 ^ m ∧
        wm (graphP + 6 * t + 5) < 2 ^ L)
    (hSumB : ∀ bi, bi < packPreNumB m nX L'' →
      ((ppr_st2FineList m L L'' (ppr_st2TTTag wm aTbl (packPreNumNP m nX L'')) bi).map
        (fun a => wm (aTbl + 3 * a + 2))).sum < 2 ^ w)
    (hVOut : ∀ i, i < packPreNumV1 m nX L'' →
      let deg := wm (vTbl + 5 * i + 0); let slotP := wm (vTbl + 5 * i + 3)
      deg ≤ canonPackDeg1 m ∧ (0 < deg → 300 ≤ slotP ∧ slotP + 2 * deg ≤ hp0 ∧
        ∀ j, j < deg → wm (slotP + 2 * j) < packPreNumA0 m nX L''))
    (hVIn : ∀ i, i < packPreNumV1 m nX L'' →
      let deg := wm (vTbl + 5 * i + 1); let slotP := wm (vTbl + 5 * i + 4)
      deg ≤ canonPackDeg1 m ∧ (0 < deg → 300 ≤ slotP ∧ slotP + 2 * deg ≤ hp0 ∧
        ∀ j, j < deg → wm (slotP + 2 * j) < packPreNumA0 m nX L''))
    (hSumOut : ∑ i : Fin (packPreNumV1 m nX L''), wm (vTbl + 5 * i.val + 0) =
      packPreNumA0 m nX L'')
    (hSumIn : ∑ i : Fin (packPreNumV1 m nX L''), wm (vTbl + 5 * i.val + 1) =
      packPreNumA0 m nX L'')
    (hNX : wm dvCurNX = nX) (hLm : wm dvCurL = L) (hCG : wm dvCurGraph = graphP)
    (hFg : wm dvCurFg = fgPtr) (hHp : wm dvHeap = hp0)
    (hf0 : wm fgPtr = packPreNumV1 m nX L'') (hf1 : wm (fgPtr + 1) = packPreNumA0 m nX L'')
    (hf2 : wm (fgPtr + 2) = vTbl) (hf3 : wm (fgPtr + 3) = aTbl) :
    let nNP := packPreNumNP m nX L''
    let nB := packPreNumB m nX L''
    let nA0 := packPreNumA0 m nX L''
    let nV1 := packPreNumV1 m nX L''
    let K := 2 ^ (2 * m + 2)
    let nttP := hp0 + nA0
    let cOut := nttP + nA0
    let cIn := cOut + 2 * nV1
    let fPool := cIn + 2 * nV1
    let cInfo := fPool + nA0
    let nttL := (List.finRange nA0).filterMap (ppr_st2NttFn wm aTbl nNP nA0)
    let hp3 := cInfo + 5 * (nB + nttL.length)
    packPre_Runs w R A u Dc (hBuildPackSt2Params m) wm (packPreSt2Cost m nX L'' w)
      (fun wm' =>
        hp3 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + packPreSt2HeapSz m nX L'' ∧
        wm' dvP2 = nV1 ∧ wm' dvWorkA = cOut ∧ wm' dvWorkB = cIn ∧
        wm' dvWorkC = cInfo ∧ wm' dvTmpD = nB + nttL.length ∧
        (∀ k : Fin nttL.length, wm' (nttP + k.val) = nttL[k.val]'k.isLt) ∧
        (∀ a, a < nA0 →
          ((wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP) → wm' (hp0 + a) = 0) ∧
          (¬ (wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP) →
            ∃ k : Fin nttL.length, nttL[k.val]'k.isLt = a ∧ wm' (hp0 + a) = k.val + 1)) ∧
        (∀ bi, bi < nB →
          let out := ppr_st2FineList m L L'' (ppr_st2TTTag wm aTbl nNP) bi
          let r := cInfo + 5 * bi
          wm' r = ppr_st2SrcA m L'' bi ∧
          wm' (r + 1) = ppr_st2DstB m L'' wm graphP bi ∧
          wm' (r + 2) = (out.map (fun a => wm (aTbl + 3 * a + 2))).sum ∧
          wm' (r + 3) = fPool + bi * K ∧
          wm' (r + 4) = out.length ∧
          ∀ i : Fin out.length, wm' (fPool + bi * K + i.val) = out[i.val]'i.isLt) ∧
        (∀ k : Fin nttL.length,
          let a := nttL[k.val]'k.isLt
          let r := cInfo + 5 * (nB + k.val)
          wm' r = wm (aTbl + 3 * a) ∧ wm' (r + 1) = wm (aTbl + 3 * a + 1) ∧
          wm' (r + 2) = wm (aTbl + 3 * a + 2) ∧ wm' (r + 3) = nttP + k.val ∧ wm' (r + 4) = 1) ∧
        ppr_st2SideOK wm' cOut hp3 (wm' dvHeap) (fun i =>
          (if i < nNP then ppr_st2OutBList m L'' i else []) ++
            ppr_st2NonTTList (fun a => wm' (hp0 + a)) wm
              (wm (vTbl + 5 * i + 3)) nB (wm (vTbl + 5 * i + 0))) nV1 ∧
        ppr_st2SideOK wm' cIn hp3 (wm' dvHeap) (fun i =>
          (if i < nNP then ppr_st2InBList m L'' wm graphP i else []) ++
            ppr_st2NonTTList (fun a => wm' (hp0 + a)) wm
              (wm (vTbl + 5 * i + 4)) nB (wm (vTbl + 5 * i + 1))) nV1 ∧
        packPre_Fr packPreSt2Clobs (fun x => hp0 ≤ x ∧ x < wm' dvHeap) wm wm') := by
  intro nNP nB nA0 nV1 K nttP cOut cIn fPool cInfo nttL hp3
  have hNTT_le : nttL.length ≤ nA0 := (List.length_filterMap_le _ _).trans (by simp)
  have hEnd' : hp0 + (4 * nV1 + 7 * nB + 10 * nA0) < 2 ^ w := hEnd
  clear hEnd
  have h_ntt : nttP = hp0 + nA0 := rfl
  have h_co : cOut = nttP + nA0 := rfl
  have h_ci : cIn = cOut + 2 * nV1 := rfl
  have h_fp : fPool = cIn + 2 * nV1 := rfl
  have h_cf : cInfo = fPool + nA0 := rfl
  have h_hp3 : hp3 = cInfo + 5 * (nB + nttL.length) := rfl
  change vTbl + 5 * nV1 ≤ aTbl at hv_le
  change aTbl + 3 * nA0 ≤ hp0 at ha_le
  have hv300 : 300 ≤ vTbl := by omega
  have ha300 : 300 ≤ aTbl := by omega
  have hhp300 : 300 ≤ hp0 := by omega
  have hB_w : nB < 2 ^ w := by omega
  have hfg_w : fgPtr + 4 < 2 ^ w := by omega
  have hpreB_w : hp0 + 3 * nA0 + 4 * nV1 < 2 ^ w := by omega
  have hntt_cf : nttP + nA0 ≤ cInfo := by omega
  have hcf_ba_w : cInfo + 5 * (nB + nA0) < 2 ^ w := by omega
  have hcf_b_w : cInfo + 5 * nB < 2 ^ w := by omega
  have hcf_n_w : cInfo + 5 * (nB + nttL.length) < 2 ^ w := by omega
  have hhp3_hi : hp3 + 2 * (nB + nA0) ≤ hp0 + (4 * nV1 + 7 * nB + 10 * nA0) := by omega
  have hhp3_w : hp3 + 2 * (nB + nA0) < 2 ^ w := lt_of_le_of_lt hhp3_hi hEnd'
  have hhp0_co : hp0 ≤ cOut := by omega
  have hhp0_fp : hp0 ≤ fPool := by omega
  have hco_fp : cOut ≤ fPool := by omega
  have hfp_hp3 : fPool ≤ hp3 := by omega
  have hci_hp3 : cIn + 2 * nV1 ≤ hp3 := by omega
  have ha1_fp : hp0 + nA0 ≤ fPool := by omega
  have ha1_co : hp0 + nA0 ≤ cOut := by omega
  have ha_ntt : aTbl + 3 * nA0 ≤ nttP := by omega
  have hntt_n_cf : nttP + nttL.length ≤ cInfo := by omega
  have hv_hp0 : vTbl + 5 * nV1 ≤ hp0 := by omega
  have hA0_L : nX * 2 ^ L * 2 ^ m = nA0 := by
    dsimp only [nA0, packPreNumA0, packPreNumV0]; rw [hL]
  dsimp only [hBuildPackSt2Params, mSeqList]
  refine packPre_runs_le ?_ (ppr_st2_cost_le m nX L'' w nttL.length hNTT_le)
  refine packPre_runs_seq hw hwm
    (ppr_st2_preA hw hwm hL h2L hB_w hfg300 hfg_w hNX hLm hFg hf0 hf1 hf2 hf3)
    fun w1 hw1 ⟨rG, rE, rF, rH, rP2, rA2, rA0, rA1, fr1⟩ => ?_
  change w1 dvWorkE = nNP at rE; change w1 dvWorkF = nB at rF
  change w1 dvP2 = nV1 at rP2; change w1 dvAux2 = nA0 at rA2
  refine packPre_runs_seq hw hw1
    (ppr_st2_preB hw hw1 hpreB_w (packPre_fr_getR0 fr1 rfl hHp) rA2 rP2)
    fun w2 hw2 ⟨rP0, rP1, rWA, rWB, rP3, rWC, fr2⟩ => ?_
  change w2 dvP1 = nttP at rP1; change w2 dvWorkA = cOut at rWA
  change w2 dvWorkB = cIn at rWB; change w2 dvP3 = fPool at rP3
  change w2 dvWorkC = cInfo at rWC
  have fr12 : packPre_Fr (ppr_st2PreAClobs ++ ppr_st2PreBClobs) (fun _ => False) wm w2 :=
    packPre_fr_transB (packPre_fr_monoB fr1 rfl (fun _ h => h)) fr2 rfl (fun _ h => h)
  have hw2_h : ∀ x, 300 ≤ x → w2 x = wm x := fun x hx => packPre_fr_getH fr12 rfl hx id
  have hfn2 : ppr_st2NttFn w2 aTbl nNP nA0 = ppr_st2NttFn wm aTbl nNP nA0 := by
    funext a; dsimp only [ppr_st2NttFn]
    rw [hw2_h _ (le_trans ha300 (Nat.le_add_right _ _)),
      hw2_h _ (le_trans ha300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))]
  refine packPre_runs_seq hw hw2
    (ppr_st2_pass1 hw hw2 ha300 ha_le (le_of_eq h_ntt.symm) hntt_cf hcf_ba_w
      (packPre_fr_getR0 fr2 rfl rA1) (packPre_fr_getR0 fr2 rfl rA2)
      (packPre_fr_getR0 fr2 rfl rE) (packPre_fr_getR0 fr2 rfl rF) rP0 rP1 rWC)
    fun w3 hw3 ⟨rA3, rTD, rHp3, h3ntt, h3a1, fr3⟩ => ?_
  rw [hfn2] at rA3 rTD rHp3 h3ntt h3a1
  change w3 dvAux3 = nttL.length at rA3
  change w3 dvTmpD = nB + nttL.length at rTD
  change w3 dvHeap = hp3 at rHp3
  have hm3 : ∀ x, (hp0 ≤ x ∧ x < hp0 + nA0) ∨ (nttP ≤ x ∧ x < nttP + nA0) → 300 ≤ x := by
    rintro _ (⟨h, _⟩ | ⟨h, _⟩)
    · exact le_trans hhp300 h
    · exact le_trans hhp300 (le_trans (Nat.le_add_right _ _) h)
  have hw3_lo : ∀ x, 300 ≤ x → x < hp0 → w3 x = wm x := fun x hx hl =>
    (packPre_fr_getH fr3 rfl hx (fun h => h.elim (fun a => Nat.not_le_of_lt hl a.1)
      (fun a => Nat.not_le_of_lt (lt_of_lt_of_le hl (Nat.le_add_right _ _)) a.1))).trans
      (hw2_h x hx)
  have h3a1' : ∀ a, a < nA0 →
      ((wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP) → w3 (hp0 + a) = 0) ∧
      (¬ (wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP) →
        ∃ k : Fin nttL.length, nttL[k.val]'k.isLt = a ∧ w3 (hp0 + a) = k.val + 1) := by
    intro a ha; have h := h3a1 a ha
    rw [hw2_h _ (le_trans ha300 (Nat.le_add_right _ _)),
      hw2_h _ (le_trans ha300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))] at h
    exact h
  have h3_fine : ∀ bi, bi < nB →
      ppr_st2FineList m L L'' (fun a => w3 (hp0 + a)) bi =
        ppr_st2FineList m L L'' (ppr_st2TTTag wm aTbl nNP) bi := fun bi hbi => by
    let g := bi &&& (2 ^ L'' - 1)
    let j := (bi >>> L'') &&& (lanePackJ (2 ^ m) - 1)
    let t2 := (bi >>> L'') >>> packPreLogJ m
    let h0 := t2 &&& (2 ^ m - 1)
    let ix := t2 >>> m
    let base := ix * 2 ^ L + j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m
    obtain ⟨hg, hj, ht2⟩ := ppr_st2_decodeNP_lt (M := nX * 2 ^ m) hbi
    have hh0 : h0 < 2 ^ m := by
      dsimp only [h0]; rw [packPre_and_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos m)
    have hix : ix < nX := by
      dsimp only [ix]; rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (ht2.trans_eq (Nat.mul_comm _ _))
    dsimp only [ppr_st2FineList]
    refine List.filterMap_congr fun t _ => ?_
    let a := ppr_st2CandA m base h0 t.val
    have ha : a < nA0 :=
      (packPre_mul_add_lt (packPre_posBase_add_lt hL hix hj hg t.isLt).2.2 hh0).trans_eq hA0_L
    dsimp only [ppr_st2FineFn]
    by_cases htt : wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP
    · have h1 : w3 (hp0 + a) = 0 := (h3a1' a ha).1 htt
      have h2 : ppr_st2TTTag wm aTbl nNP a = 0 := if_pos htt
      rw [if_pos h1, if_pos h2]
    · obtain ⟨k, _, hk⟩ := (h3a1' a ha).2 htt
      have h1 : w3 (hp0 + a) ≠ 0 := by rw [hk]; exact Nat.succ_ne_zero _
      have h2 : ppr_st2TTTag wm aTbl nNP a ≠ 0 := by
        dsimp only [ppr_st2TTTag]; rw [if_neg htt]; decide
      rw [if_neg h1, if_neg h2]
  have h3_wt : ∀ bi, bi < nB →
      (ppr_st2FineList m L L'' (ppr_st2TTTag wm aTbl nNP) bi).map
        (fun a => w3 (aTbl + 3 * a + 2)) =
      (ppr_st2FineList m L L'' (ppr_st2TTTag wm aTbl nNP) bi).map
        (fun a => wm (aTbl + 3 * a + 2)) := fun bi hbi => by
    obtain ⟨hg, hj, ht2⟩ := ppr_st2_decodeNP_lt (M := nX * 2 ^ m) hbi
    have hh0 : ((bi >>> L'') >>> packPreLogJ m) &&& (2 ^ m - 1) < 2 ^ m := by
      rw [packPre_and_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos m)
    have hix : ((bi >>> L'') >>> packPreLogJ m) >>> m < nX := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (ht2.trans_eq (Nat.mul_comm _ _))
    refine List.map_congr_left fun a ha => ?_
    obtain ⟨t, _, hft⟩ := List.mem_filterMap.mp ha
    dsimp only [ppr_st2FineFn] at hft; split_ifs at hft
    have hae := Option.some.inj hft
    have ha_lt : a < nA0 := hae ▸
      (packPre_mul_add_lt (packPre_posBase_add_lt hL hix hj hg t.isLt).2.2 hh0).trans_eq hA0_L
    exact hw3_lo _ (le_trans ha300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      (packPre_idx_lt ha_lt (by decide : 2 < 3) ha_le)
  have hGr3 : ∀ t, t < nX * 2 ^ m → w3 (graphP + 6 * t) < nX ∧ w3 (graphP + 6 * t + 2) < 2 ^ L :=
    fun t ht => by
      rw [hw3_lo _ (le_trans hgr300 (Nat.le_add_right _ _))
          (packPre_idx_lt ht (by decide : 0 < 6) hgr_le),
        hw3_lo _ (le_trans hgr300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (packPre_idx_lt ht (by decide : 2 < 6) hgr_le)]
      exact hGrOut t ht
  have hSum3 : ∀ bi, bi < nB →
      ((ppr_st2FineList m L L'' (fun a => w3 (hp0 + a)) bi).map
        (fun a => w3 (aTbl + 3 * a + 2))).sum < 2 ^ w := fun bi hbi => by
    rw [h3_fine bi hbi, h3_wt bi hbi]; exact hSumB bi hbi
  refine packPre_runs_seq hw hw3
    (ppr_st2_pass2 hw m hw3 hL h2L hgr300 (le_trans hgr_le hhp0_fp) ha300 ha_le ha1_fp
      (le_of_eq h_cf.symm) hcf_b_w hGr3 hSum3
      (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr12 rfl hLm))
      (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr12 rfl hCG))
      (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rG))
      (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rH))
      (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rF))
      (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rA1))
      (packPre_fr_getR fr3 hm3 rfl rP0) (packPre_fr_getR fr3 hm3 rfl rP3)
      (packPre_fr_getR fr3 hm3 rfl rWC))
    fun w4 hw4 ⟨h4ok, fr4⟩ => ?_
  have hfp300 : 300 ≤ fPool := le_trans hhp300 hhp0_fp
  have hcf300 : 300 ≤ cInfo := le_trans hfp300 (Nat.le_add_right _ _)
  have hm4 : ∀ x, (fPool ≤ x ∧ x < fPool + nA0) ∨ (cInfo ≤ x ∧ x < cInfo + 5 * nB) → 300 ≤ x := by
    rintro _ (⟨h, _⟩ | ⟨h, _⟩)
    · exact le_trans hfp300 h
    · exact le_trans hcf300 h
  have hw4_lo : ∀ x, 300 ≤ x → x < fPool → w4 x = w3 x := fun x hx hl =>
    packPre_fr_getH fr4 rfl hx (fun h => h.elim (fun a => Nat.not_le_of_lt hl a.1)
      (fun a => Nat.not_le_of_lt (lt_of_lt_of_le hl (Nat.le_add_right _ _)) a.1))
  have hntt_mem_lt : ∀ k : Fin nttL.length, nttL[k.val]'k.isLt < nA0 := fun k => by
    obtain ⟨a, _, hfa⟩ := List.mem_filterMap.mp (List.getElem_mem k.isLt)
    dsimp only [ppr_st2NttFn] at hfa; split_ifs at hfa
    exact (Option.some.inj hfa) ▸ a.isLt
  have hntt4_lt : ∀ k, k < nttL.length → w4 (nttP + k) < nA0 := fun k hk => by
    have hlt : nttP + k < fPool := lt_of_lt_of_le
      (Nat.add_lt_add_left (lt_of_lt_of_le hk hNTT_le) nttP) (h_co ▸ hco_fp)
    rw [hw4_lo _ (le_trans hhp300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hlt,
      h3ntt ⟨k, hk⟩]
    exact hntt_mem_lt ⟨k, hk⟩
  refine packPre_runs_seq hw hw4
    (ppr_st2_pass3 hw hw4 ha300 ha_ntt hntt_n_cf hcf_n_w hntt4_lt
      (packPre_fr_getR fr4 hm4 rfl (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rA1)))
      (packPre_fr_getR fr4 hm4 rfl rA3)
      (packPre_fr_getR fr4 hm4 rfl (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rF)))
      (packPre_fr_getR fr4 hm4 rfl (packPre_fr_getR fr3 hm3 rfl rP1))
      (packPre_fr_getR fr4 hm4 rfl (packPre_fr_getR fr3 hm3 rfl rWC)))
    fun w5 hw5 ⟨h5ok, fr5⟩ => ?_
  have fr35 : packPre_Fr ppr_st2P2Clobs (fun x => fPool ≤ x ∧ x < hp3) w3 w5 :=
    packPre_fr_transB
      (packPre_fr_monoB fr4 rfl (fun _ h => h.elim
        (fun ⟨a, b⟩ => ⟨a, lt_of_lt_of_le (b.trans_eq h_cf.symm) (Nat.le_add_right _ _)⟩)
        (fun ⟨a, b⟩ => ⟨le_trans (Nat.le_add_right _ _) a,
          lt_of_lt_of_le b (Nat.add_le_add_left
            (Nat.mul_le_mul_left 5 (Nat.le_add_right _ _)) _)⟩)))
      fr5 rfl (fun _ ⟨a, b⟩ =>
        ⟨le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) a), b⟩)
  have hm35 : ∀ x, fPool ≤ x ∧ x < hp3 → 300 ≤ x := fun _ h => le_trans hfp300 h.1
  have hw5_3 : ∀ x, 300 ≤ x → x < fPool → w5 x = w3 x := fun x hx hl =>
    packPre_fr_getH fr35 rfl hx (fun h => Nat.not_le_of_lt hl h.1)
  have hw5_0 : ∀ x, 300 ≤ x → x < hp0 → w5 x = wm x := fun x hx hl =>
    (hw5_3 x hx (lt_of_lt_of_le hl hhp0_fp)).trans (hw3_lo x hx hl)
  have hGrIn5 : ∀ t, t < nX * 2 ^ m →
      w5 (graphP + 6 * t + 3) < nX ∧ w5 (graphP + 6 * t + 4) < 2 ^ m ∧
        w5 (graphP + 6 * t + 5) < 2 ^ L := fun t ht => by
    have hr : ∀ d < 6, w5 (graphP + 6 * t + d) = wm (graphP + 6 * t + d) := fun d hd =>
      hw5_0 _ (le_trans hgr300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        (packPre_idx_lt ht hd hgr_le)
    rw [hr 3 (by decide), hr 4 (by decide), hr 5 (by decide)]; exact hGrIn t ht
  have hTag5 : ∀ a, a < nA0 → w5 (hp0 + a) ≤ nA0 := fun a ha => by
    rw [hw5_3 _ (le_trans hhp300 (Nat.le_add_right _ _))
      (lt_of_lt_of_le (Nat.add_lt_add_left ha hp0) ha1_fp)]
    by_cases htt : wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP
    · rw [(h3a1' a ha).1 htt]; exact Nat.zero_le _
    · obtain ⟨k, _, hk⟩ := (h3a1' a ha).2 htt
      rw [hk]; exact le_trans k.isLt hNTT_le
  have hV5_rd : ∀ i < nV1, ∀ d < 5, w5 (vTbl + 5 * i + d) = wm (vTbl + 5 * i + d) :=
    fun i hi d hd => hw5_0 _
      (le_trans hv300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      (packPre_idx_lt hi hd hv_hp0)
  have hVOut5 : ∀ i, i < nV1 →
      let deg := w5 (vTbl + 5 * i + 0); let slotP := w5 (vTbl + 5 * i + 3)
      deg ≤ canonPackDeg1 m ∧ (0 < deg → 300 ≤ slotP ∧ slotP + 2 * deg ≤ cOut ∧
        ∀ j, j < deg → w5 (slotP + 2 * j) < nA0) := fun i hi => by
    dsimp only; rw [hV5_rd i hi 0 (by decide), hV5_rd i hi 3 (by decide)]
    obtain ⟨hd, hs⟩ := hVOut i hi
    exact ⟨hd, fun h0 => let ⟨a, b, c⟩ := hs h0; ⟨a, le_trans b hhp0_co, fun j hj => by
      rw [hw5_0 _ (le_trans a (Nat.le_add_right _ _)) (packPre_idx_lt hj (by decide : 0 < 2) b)]
      exact c j hj⟩⟩
  have hVIn5 : ∀ i, i < nV1 →
      let deg := w5 (vTbl + 5 * i + 1); let slotP := w5 (vTbl + 5 * i + 4)
      deg ≤ canonPackDeg1 m ∧ (0 < deg → 300 ≤ slotP ∧ slotP + 2 * deg ≤ cOut ∧
        ∀ j, j < deg → w5 (slotP + 2 * j) < nA0) := fun i hi => by
    dsimp only; rw [hV5_rd i hi 1 (by decide), hV5_rd i hi 4 (by decide)]
    obtain ⟨hd, hs⟩ := hVIn i hi
    exact ⟨hd, fun h0 => let ⟨a, b, c⟩ := hs h0; ⟨a, le_trans b hhp0_co, fun j hj => by
      rw [hw5_0 _ (le_trans a (Nat.le_add_right _ _)) (packPre_idx_lt hj (by decide : 0 < 2) b)]
      exact c j hj⟩⟩
  have hSO5 : ∑ i : Fin nV1, w5 (vTbl + 5 * i.val + 0) = nA0 :=
    (Finset.sum_congr rfl fun i _ => hV5_rd i.val i.isLt 0 (by decide)).trans hSumOut
  have hSI5 : ∑ i : Fin nV1, w5 (vTbl + 5 * i.val + 1) = nA0 :=
    (Finset.sum_congr rfl fun i _ => hV5_rd i.val i.isLt 1 (by decide)).trans hSumIn
  have g35 : ∀ {s v}, decide (32 ≤ s ∧ s < 300 ∧ s ∉ ppr_st2P2Clobs) = true →
      w3 s = v → w5 s = v := fun hs hv => packPre_fr_getR fr35 hm35 hs hv
  refine packPre_runs_post
    (ppr_st2_run_sides hw m hw5 hL h2L hgr300 (le_trans hgr_le hhp0_co)
      hv300 (le_trans hv_hp0 hhp0_co) hhp300 ha1_co h_ci hci_hp3 hhp3_w
      hGrIn5 hTag5 hVOut5 hVIn5 hSO5 hSI5
      (g35 rfl (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr12 rfl hCG)))
      (g35 rfl (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rG)))
      (g35 rfl (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rH)))
      (g35 rfl (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rP2)))
      (g35 rfl (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rE)))
      (g35 rfl (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rF)))
      (g35 rfl (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rA0)))
      (g35 rfl (packPre_fr_getR fr3 hm3 rfl rP0))
      (g35 rfl (packPre_fr_getR fr3 hm3 rfl rWA))
      (g35 rfl (packPre_fr_getR fr3 hm3 rfl rWB))
      (g35 rfl rHp3))
    fun w7 ⟨h7lo, h7hi, h7out, h7in, fr57⟩ => ?_
  have hm57 : ∀ x, (cOut ≤ x ∧ x < cIn + 2 * nV1) ∨ (hp3 ≤ x ∧ x < w7 dvHeap) → 300 ≤ x := by
    rintro _ (⟨h, _⟩ | ⟨h, _⟩)
    · exact le_trans hhp300 (le_trans hhp0_co h)
    · exact le_trans hfp300 (le_trans hfp_hp3 h)
  have hw7_5_lo : ∀ x, 300 ≤ x → x < cOut → w7 x = w5 x := fun x hx hl =>
    packPre_fr_getH fr57 rfl hx (fun h => h.elim (fun a => Nat.not_le_of_lt hl a.1)
      (fun a => Nat.not_le_of_lt (lt_of_lt_of_le hl (le_trans hco_fp hfp_hp3)) a.1))
  have hw7_5_mid : ∀ x, fPool ≤ x → x < hp3 → w7 x = w5 x := fun x h1 h2 =>
    packPre_fr_getH fr57 rfl (le_trans hfp300 h1) (fun h => h.elim
      (fun a => Nat.not_lt_of_ge h1 (a.2.trans_eq h_fp.symm))
      (fun a => Nat.not_le_of_lt h2 a.1))
  have hw7_3_lo : ∀ x, 300 ≤ x → x < cOut → w7 x = w3 x := fun x hx hl =>
    (hw7_5_lo x hx hl).trans (hw5_3 x hx (lt_of_lt_of_le hl hco_fp))
  have ha1_75 : ∀ a, a < nA0 → w5 (hp0 + a) = w7 (hp0 + a) := fun a ha =>
    (hw7_5_lo _ (le_trans hhp300 (Nat.le_add_right _ _))
      (lt_of_lt_of_le (Nat.add_lt_add_left ha hp0) ha1_co)).symm
  have fr_all : packPre_Fr packPreSt2Clobs (fun x => hp0 ≤ x ∧ x < w7 dvHeap) wm w7 := by
    have t2 : packPre_Fr packPreSt2Clobs (fun x => hp0 ≤ x ∧ x < w7 dvHeap) wm w2 :=
      packPre_fr_monoB fr12 rfl (fun _ h => h.elim)
    have hco_w7 : cOut ≤ w7 dvHeap := le_trans hco_fp (le_trans hfp_hp3 h7lo)
    have t3 := packPre_fr_transB t2 fr3 rfl (fun _ h => h.elim
      (fun ⟨a, b⟩ => ⟨a, lt_of_lt_of_le b (le_trans ha1_co hco_w7)⟩)
      (fun ⟨a, b⟩ => ⟨le_trans (Nat.le_add_right _ _) a,
        lt_of_lt_of_le (b.trans_eq h_co.symm) hco_w7⟩))
    have t5 := packPre_fr_transB t3 fr35 rfl (fun _ ⟨a, b⟩ =>
      ⟨le_trans hhp0_fp a, lt_of_lt_of_le b h7lo⟩)
    exact packPre_fr_transB t5 fr57 rfl (fun _ h => h.elim
      (fun ⟨a, b⟩ => ⟨le_trans hhp0_co a,
        lt_of_lt_of_le b (le_trans hci_hp3 h7lo)⟩)
      (fun ⟨a, b⟩ => ⟨le_trans hhp0_fp (le_trans hfp_hp3 a), b⟩))
  have g57 : ∀ {s v}, decide (32 ≤ s ∧ s < 300 ∧ s ∉ ppr_st2SideClobs) = true →
      w5 s = v → w7 s = v := fun hs hv => packPre_fr_getR fr57 hm57 hs hv
  refine ⟨h7lo, le_trans h7hi hhp3_hi,
    g57 rfl (g35 rfl (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rP2))),
    g57 rfl (g35 rfl (packPre_fr_getR fr3 hm3 rfl rWA)),
    g57 rfl (g35 rfl (packPre_fr_getR fr3 hm3 rfl rWB)),
    g57 rfl (g35 rfl (packPre_fr_getR fr3 hm3 rfl rWC)),
    g57 rfl (g35 rfl rTD),
    fun k => (hw7_3_lo _ (le_trans hhp300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      (Nat.add_lt_add_left (lt_of_lt_of_le k.isLt hNTT_le) nttP)).trans (h3ntt k),
    fun a ha => by
      rw [hw7_3_lo _ (le_trans hhp300 (Nat.le_add_right _ _))
        (lt_of_lt_of_le (Nat.add_lt_add_left ha hp0) ha1_co)]
      exact h3a1' a ha,
    fun bi hbi => ?_, fun k => ?_, fun i hi => ?_, fun i hi => ?_, fr_all⟩
  · have h4 := h4ok bi hbi
    dsimp only at h4 ⊢
    rw [h3_fine bi hbi, h3_wt bi hbi] at h4
    obtain ⟨u0, u1, u2, u3, u4, ui⟩ := h4
    have h74_c : ∀ d < 5, w7 (cInfo + 5 * bi + d) = w4 (cInfo + 5 * bi + d) := fun d hd => by
      have hge : fPool ≤ cInfo + 5 * bi + d :=
        le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hlt_b : cInfo + 5 * bi + d < cInfo + 5 * nB := packPre_idx_lt hbi hd le_rfl
      have hlt_3 : cInfo + 5 * bi + d < hp3 := lt_of_lt_of_le hlt_b
        (Nat.add_le_add_left (Nat.mul_le_mul_left 5 (Nat.le_add_right _ _)) _)
      exact (hw7_5_mid _ hge hlt_3).trans (packPre_fr_getH fr5 rfl (le_trans hfp300 hge)
        (fun h => Nat.not_le_of_lt hlt_b h.1))
    have hdst_eq : ppr_st2DstB m L'' w3 graphP bi = ppr_st2DstB m L'' wm graphP bi := by
      obtain ⟨_, _, ht2⟩ := ppr_st2_decodeNP_lt (M := nX * 2 ^ m) hbi
      dsimp only [ppr_st2DstB]
      rw [hw3_lo _ (le_trans hgr300 (Nat.le_add_right _ _))
          (packPre_idx_lt ht2 (by decide : 0 < 6) hgr_le),
        hw3_lo _ (le_trans hgr300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (packPre_idx_lt ht2 (by decide : 2 < 6) hgr_le)]
    refine ⟨(h74_c 0 (by decide)).trans u0, (h74_c 1 (by decide)).trans (u1.trans hdst_eq),
      (h74_c 2 (by decide)).trans u2, (h74_c 3 (by decide)).trans u3,
      (h74_c 4 (by decide)).trans u4, fun i => ?_⟩
    have hilen : i.val < K :=
      lt_of_lt_of_le i.isLt ((List.length_filterMap_le _ _).trans (by simp [K]))
    have hbiK : bi * K + i.val < nA0 :=
      (packPre_mul_add_lt hbi hilen).trans_eq (packPre_numA0_eq m nX L'').symm
    have hge : fPool ≤ fPool + bi * K + i.val :=
      le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hlt_cf : fPool + bi * K + i.val < cInfo := by
      rw [Nat.add_assoc]; exact Nat.add_lt_add_left hbiK fPool
    exact (hw7_5_mid _ hge (lt_of_lt_of_le hlt_cf (Nat.le_add_right _ _))).trans
      ((packPre_fr_getH fr5 rfl (le_trans hfp300 hge)
        (fun h => Nat.not_le_of_lt (lt_of_lt_of_le hlt_cf (Nat.le_add_right _ _)) h.1)).trans
        (ui i))
  · obtain ⟨u0, u1, u2, u3, u4⟩ := h5ok k.val k.isLt
    have hnk : w4 (nttP + k.val) = nttL[k.val]'k.isLt :=
      (hw4_lo _ (le_trans hhp300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        (lt_of_lt_of_le (Nat.add_lt_add_left (lt_of_lt_of_le k.isLt hNTT_le) nttP)
          (h_co ▸ hco_fp))).trans (h3ntt k)
    have ha_lt := hntt_mem_lt k
    have ha4 : ∀ d < 3, w4 (aTbl + 3 * (nttL[k.val]'k.isLt) + d) =
        wm (aTbl + 3 * (nttL[k.val]'k.isLt) + d) := fun d hd => by
      have h3 : 300 ≤ aTbl + 3 * (nttL[k.val]'k.isLt) + d :=
        le_trans ha300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hlt := packPre_idx_lt ha_lt hd ha_le
      exact (hw4_lo _ h3 (lt_of_lt_of_le hlt hhp0_fp)).trans (hw3_lo _ h3 hlt)
    have h75_c : ∀ d < 5, w7 (cInfo + 5 * (nB + k.val) + d) =
        w5 (cInfo + 5 * (nB + k.val) + d) := fun d hd =>
      hw7_5_mid _ (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        (packPre_idx_lt (Nat.add_lt_add_left k.isLt nB) hd le_rfl)
    rw [hnk] at u0 u1 u2
    exact ⟨(h75_c 0 (by decide)).trans (u0.trans (ha4 0 (by decide))),
      (h75_c 1 (by decide)).trans (u1.trans (ha4 1 (by decide))),
      (h75_c 2 (by decide)).trans (u2.trans (ha4 2 (by decide))),
      (h75_c 3 (by decide)).trans u3, (h75_c 4 (by decide)).trans u4⟩
  · have hr := h7out i hi
    have hLeq : ppr_st2NonTTList (fun a => w5 (hp0 + a)) w5
        (w5 (vTbl + 5 * i + 3)) nB (w5 (vTbl + 5 * i + 0)) =
        ppr_st2NonTTList (fun a => w7 (hp0 + a)) wm
          (wm (vTbl + 5 * i + 3)) nB (wm (vTbl + 5 * i + 0)) := by
      rw [hV5_rd i hi 3 (by decide), hV5_rd i hi 0 (by decide)]
      refine ppr_st2_nonTTList_congr (fun j hj => ?_) ha1_75
      obtain ⟨sa, sb, sc⟩ := (hVOut i hi).2 (Nat.zero_lt_of_lt hj)
      exact ⟨hw5_0 _ (le_trans sa (Nat.le_add_right _ _))
        (packPre_idx_lt hj (by decide : 0 < 2) sb), sc j hj⟩
    exact ppr_st2_sideRow_congr (congrArg _ hLeq) le_rfl hr
  · have hr := h7in i hi
    have hBeq : (if i < nNP then ppr_st2InBList m L'' w5 graphP i else []) =
        (if i < nNP then ppr_st2InBList m L'' wm graphP i else []) := by
      split_ifs with hq
      · exact ppr_st2_inBList_congr hq fun t ht d hd =>
          hw5_0 _ (le_trans hgr300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
            (packPre_idx_lt ht hd hgr_le)
      · rfl
    have hLeq : ppr_st2NonTTList (fun a => w5 (hp0 + a)) w5
        (w5 (vTbl + 5 * i + 4)) nB (w5 (vTbl + 5 * i + 1)) =
        ppr_st2NonTTList (fun a => w7 (hp0 + a)) wm
          (wm (vTbl + 5 * i + 4)) nB (wm (vTbl + 5 * i + 1)) := by
      rw [hV5_rd i hi 4 (by decide), hV5_rd i hi 1 (by decide)]
      refine ppr_st2_nonTTList_congr (fun j hj => ?_) ha1_75
      obtain ⟨sa, sb, sc⟩ := (hVIn i hi).2 (Nat.zero_lt_of_lt hj)
      exact ⟨hw5_0 _ (le_trans sa (Nat.le_add_right _ _))
        (packPre_idx_lt hj (by decide : 0 < 2) sb), sc j hj⟩
    exact ppr_st2_sideRow_congr (congrArg₂ (· ++ ·) hBeq hLeq) le_rfl hr

private lemma ppr_st2_tag_symm_add (m : ℕ) (a b : LaneTag (2 ^ m)) :
    ((canonTagEquiv m).symm (a + b)).val =
      ((canonTagEquiv m).symm a).val ^^^ ((canonTagEquiv m).symm b).val := by
  change (finVecEquiv (Nat.log 2 (lanePackJ (2 ^ m))) (a + b)).val = _
  exact finVecEquiv_add a b

private lemma ppr_st2_tag_symm_sub (m : ℕ) (a b : LaneTag (2 ^ m)) :
    ((canonTagEquiv m).symm (a - b)).val =
      ((canonTagEquiv m).symm a).val ^^^ ((canonTagEquiv m).symm b).val := by
  have h : a - b = a + b := packPre_zmod2_sub_eq_add a b
  rw [h]; exact ppr_st2_tag_symm_add m a b

private lemma ppr_st2_finRange_filterMap_congr {α : Type*} {n1 n2 : ℕ} (hn : n1 = n2)
    (f1 : Fin n1 → Option α) (f2 : Fin n2 → Option α)
    (hf : ∀ (i : ℕ) (h1 : i < n1) (h2 : i < n2), f1 ⟨i, h1⟩ = f2 ⟨i, h2⟩) :
    (List.finRange n1).filterMap f1 = (List.finRange n2).filterMap f2 := by
  subst hn; exact List.filterMap_congr fun i _ => hf i.val i.isLt i.isLt

private lemma ppr_st2_finRange_map_congr {α : Type*} {n1 n2 : ℕ} (hn : n1 = n2)
    (f1 : Fin n1 → α) (f2 : Fin n2 → α)
    (hf : ∀ (i : ℕ) (h1 : i < n1) (h2 : i < n2), f1 ⟨i, h1⟩ = f2 ⟨i, h2⟩) :
    (List.finRange n1).map f1 = (List.finRange n2).map f2 := by
  subst hn; exact List.map_congr_left fun i _ => hf i.val i.isLt i.isLt

private lemma ppr_st2_fin_sum_congr {n1 n2 : ℕ} (hn : n1 = n2)
    (f1 : Fin n1 → ℕ) (f2 : Fin n2 → ℕ)
    (hf : ∀ (i : ℕ) (h1 : i < n1) (h2 : i < n2), f1 ⟨i, h1⟩ = f2 ⟨i, h2⟩) :
    ∑ i : Fin n1, f1 i = ∑ i : Fin n2, f2 i := by
  subst hn; exact Finset.sum_congr rfl fun i _ => hf i.val i.isLt i.isLt

private lemma ppr_st2_list_get_of_map {α : Type*} {wm : ℕ → ℕ} {p : ℕ}
    {L1 : List ℕ} {L2 : List α} {g : α → ℕ} (h : L1 = L2.map g)
    (hel : ∀ k : Fin L1.length, wm (p + k.val) = L1[k.val]'k.isLt)
    (k : Fin L2.length) : wm (p + k.val) = g (L2[k.val]'k.isLt) := by
  subst h; simpa using hel ⟨k.val, by simp [k.isLt]⟩

private lemma ppr_st2_nttL_eq {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    {numA1 nA0 nNP aTbl : ℕ} {wm : ℕ → ℕ} (cA1 : Fin numA1 ≃ (P.phase1 S).Arc)
    (hA1 : numA1 = nA0)
    (hTT : ∀ a : Fin numA1,
      (wm (aTbl + 3 * a.val) < nNP ∧ wm (aTbl + 3 * a.val + 1) < nNP) ↔
        P.thickThick (cA1 a).1) :
    (List.finRange nA0).filterMap (ppr_st2NttFn wm aTbl nNP nA0) =
      (packNonTTList P S cA1).map (fun e => (cA1.symm e.1).val) := by
  dsimp only [packNonTTList, pureSubtypeList]
  rw [List.map_filterMap]
  refine ppr_st2_finRange_filterMap_congr hA1.symm _ _ fun i h1 h2 => ?_
  dsimp only [ppr_st2NttFn, Function.comp_def]
  have hiff := hTT ⟨i, h2⟩
  by_cases ht : P.thickThick (cA1 ⟨i, h2⟩).1
  · rw [if_pos (hiff.mpr ht), dif_neg (not_not.mpr ht)]; rfl
  · rw [if_neg (fun h => ht (hiff.mp h)), dif_pos ht]
    change some i = some (cA1.symm (cA1 ⟨i, h2⟩)).val
    rw [Equiv.symm_apply_apply]

private lemma ppr_st2_fine_inl_eq (cf : CanonCfg) {m L'' : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (hd_pos : 0 < cf.G.d) (b : cf.G.Arc → ℕ)
    {aTbl : ℕ} {wm : ℕ → ℕ}
    (bi : Fin (cf.nX * cf.G.d * lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
      2 ^ (canonPackSetup cf.G hd hL cf.eX).L'))
    (hTT : ∀ a,
      (wm (aTbl + 3 * a.val) < packPreNumNP m cf.nX L'' ∧
        wm (aTbl + 3 * a.val + 1) < packPreNumNP m cf.nX L'') ↔
      (canonPackSetup cf.G hd hL cf.eX).thickThick
        (mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos)
          (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX)
          (canonPackSetup cf.G hd hL cf.eX).phase1Map a).1) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos)
      (packPhase1PosEquiv P cf.eX) P.phase1Map
    let β := packBundleEquiv P cf.eX bi
    ppr_st2FineList m cf.G.L L'' (ppr_st2TTTag wm aTbl (packPreNumNP m cf.nX L'')) bi.val =
      (canonPhase2Fine P S (Sum.inl β)).map (fun e => (cA1.symm e.1).val) := by
  intro P S cA1 β
  obtain ⟨hg_eq, hj_eq, _, hh_eq, hix_eq⟩ := packPre_packBundle_decode P cf.eX bi
  let g := bi.val &&& (2 ^ L'' - 1)
  let j := (bi.val >>> L'') &&& (lanePackJ (2 ^ m) - 1)
  let t2 := (bi.val >>> L'') >>> packPreLogJ m
  let h0 := t2 &&& (2 ^ m - 1)
  let ix := t2 >>> m
  let base := ix * 2 ^ cf.G.L + j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m
  have hg' : (finVecEquiv P.L' β.2.2.2).val = g := hg_eq
  have hj' : ((canonTagEquiv P.m).symm β.2.2.1).val = j := hj_eq
  have hh' : β.2.1.val = h0 := hh_eq
  have hix' : (cf.eX.symm β.1).val = ix := hix_eq
  have hix_lt : ix < cf.nX := hix' ▸ (cf.eX.symm β.1).isLt
  have hj_lt : j < lanePackJ (2 ^ m) := hj' ▸ ((canonTagEquiv P.m).symm β.2.2.1).isLt
  have hg_lt : g < 2 ^ L'' := hg' ▸ (finVecEquiv P.L' β.2.2.2).isLt
  have hβ_j : canonTagEquiv P.m ⟨j, hj_lt⟩ = β.2.2.1 := by
    have h : (⟨j, hj_lt⟩ : Fin (lanePackJ (2 ^ P.m))) = (canonTagEquiv P.m).symm β.2.2.1 :=
      Fin.ext hj'.symm
    rw [h, Equiv.apply_symm_apply]
  have hβ_g : natToVec P.L' g = β.2.2.2 := by
    change (finVecEquiv P.L').symm ⟨g, hg_lt⟩ = β.2.2.2
    have h : (⟨g, hg_lt⟩ : Fin (2 ^ P.L')) = finVecEquiv P.L' β.2.2.2 := Fin.ext hg'.symm
    rw [h, Equiv.symm_apply_apply]
  dsimp only [ppr_st2FineList, canonPhase2Fine]
  have hfm : (allBoolZModVecs (P.m + 2)).flatMap (fun U =>
      (allBoolZModVecs P.m).map fun s =>
        ((β.1, β.2.1), P.laneEquiv.symm (U, s, β.2.2.1, β.2.2.2))) =
      (List.finRange (2 ^ (2 * m + 2))).map (fun t =>
        ((β.1, β.2.1), P.laneEquiv.symm (natToVec (m + 2) (t.val >>> m),
          natToVec m (t.val &&& (2 ^ m - 1)), β.2.2.1, β.2.2.2))) :=
    packPre_allBool_flatMap m (fun U s =>
      ((β.1, β.2.1), P.laneEquiv.symm (U, s, β.2.2.1, β.2.2.2)))
  rw [hfm, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun t _ => ?_
  dsimp only [Function.comp_def, ppr_st2FineFn]
  obtain ⟨hu, hs, _⟩ := packPre_posBase_add_lt hL hix_lt hj_lt hg_lt t.isLt
  let U := natToVec (m + 2) (t.val >>> m)
  let s := natToVec m (t.val &&& (2 ^ m - 1))
  let f : cf.G.Arc := ((β.1, β.2.1), P.laneEquiv.symm (U, s, β.2.2.1, β.2.2.2))
  have hne : P.phase1Map (cf.G.arcSrc f) ≠ P.phase1Map (cf.G.arcDst f) :=
    packPre_phase1Map_ne P f
  let e1 : (P.phase1 S).Arc := ⟨f, hne⟩
  have hlane : (finVecEquiv cf.G.L f.2).val =
      (t.val >>> m) + (t.val &&& (2 ^ m - 1)) * 2 ^ (m + 2) +
        j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m := by
    have h0' := packPre_laneEquiv_symm_val P hu hs hj_lt hg_lt
    change (finVecEquiv cf.G.L (P.laneEquiv.symm
      (U, s, canonTagEquiv P.m ⟨j, hj_lt⟩, natToVec P.L' g))).val = _ at h0'
    rw [hβ_j, hβ_g] at h0'; exact h0'
  have ha_idx : (cA1.symm e1).val = ppr_st2CandA m base h0 t.val := by
    have h1 := packPre_mergeExtArcEquiv_symm_val cf P b hd_pos e1
    have h2 := canonArcEquiv_symm cf hd_pos (cf.eX.symm β.1) (finVecEquiv cf.G.L f.2) β.2.1
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h2
    refine h1.trans (h2.trans ?_)
    rw [hlane, hix', hh', hd]
    dsimp only [ppr_st2CandA, packPre_candV, base]; ring
  have hiff : (wm (aTbl + 3 * ppr_st2CandA m base h0 t.val) < packPreNumNP m cf.nX L'' ∧
      wm (aTbl + 3 * ppr_st2CandA m base h0 t.val + 1) < packPreNumNP m cf.nX L'') ↔
      P.thickThick f := by
    have h0' : (wm (aTbl + 3 * (cA1.symm e1).val) < packPreNumNP m cf.nX L'' ∧
        wm (aTbl + 3 * (cA1.symm e1).val + 1) < packPreNumNP m cf.nX L'') ↔
        P.thickThick (cA1 (cA1.symm e1)).1 := hTT (cA1.symm e1)
    have hca : (cA1 (cA1.symm e1)).1 = f := congrArg Subtype.val (cA1.apply_symm_apply e1)
    rw [ha_idx] at h0'
    exact h0'.trans (iff_of_eq (congrArg P.thickThick hca))
  have hab : P.arcBundle f = β := by
    dsimp only [LanePackSetup.arcBundle, f]; rw [P.laneEquiv.apply_symm_apply]
  rw [dif_pos hne]
  by_cases ht : P.thickThick f
  · have hbg : P.bundleGroup S e1 = Sum.inl β := by
      rw [pack_bundleGroup_thickThick P S e1 ht, hab]
    have htag0 : ppr_st2TTTag wm aTbl (packPreNumNP m cf.nX L'')
        (ppr_st2CandA m base h0 t.val) = 0 := if_pos (hiff.mpr ht)
    rw [if_pos htag0, dif_pos hbg]
    exact congrArg some ha_idx.symm
  · have hbg : ¬ P.bundleGroup S e1 = Sum.inl β := by
      rw [pack_bundleGroup_nonTT P S e1 ht]; exact Sum.inr_ne_inl
    have htag1 : ppr_st2TTTag wm aTbl (packPreNumNP m cf.nX L'')
        (ppr_st2CandA m base h0 t.val) ≠ 0 := by
      dsimp only [ppr_st2TTTag]; rw [if_neg (fun h => ht (hiff.mp h))]; decide
    rw [if_neg htag1, dif_neg hbg]
    rfl

private lemma ppr_st2_src_dst_eq (cf : CanonCfg) {m L'' : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    {graphP : ℕ} {wm : ℕ → ℕ}
    (hGr : ∀ (ix : Fin cf.nX) (h : Fin cf.G.d),
      let x := cf.eX ix; let entry := graphP + 6 * (ix.val * cf.G.d + h.val)
      wm entry = (cf.eX.symm (cf.G.dst (x, h))).val ∧
      wm (entry + 2) = (finVecEquiv cf.G.L (cf.G.displ (x, h))).val)
    (bi : Fin (cf.nX * cf.G.d * lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
      2 ^ (canonPackSetup cf.G hd hL cf.eX).L')) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let cV1 := packPhase1PosEquiv P cf.eX
    let β := packBundleEquiv P cf.eX bi
    ppr_st2SrcA m L'' bi.val = (cV1.symm (Sum.inl (P.bundleA β))).val ∧
    ppr_st2DstB m L'' wm graphP bi.val = (cV1.symm (Sum.inl (P.bundleB β))).val := by
  intro P cV1 β
  obtain ⟨hg_eq, hj_eq, ht2_eq, _, hix_eq⟩ := packPre_packBundle_decode P cf.eX bi
  have hg' : (finVecEquiv P.L' β.2.2.2).val = bi.val &&& (2 ^ L'' - 1) := hg_eq
  have hj' : ((canonTagEquiv P.m).symm β.2.2.1).val =
    (bi.val >>> L'') &&& (lanePackJ (2 ^ m) - 1) := hj_eq
  have ht2' : (bi.val >>> L'') >>> packPreLogJ m =
    (cf.eX.symm β.1).val * cf.G.d + β.2.1.val := ht2_eq
  have hix' : (cf.eX.symm β.1).val = ((bi.val >>> L'') >>> packPreLogJ m) >>> m := hix_eq
  refine ⟨?_, ?_⟩
  · rw [packPhase1PosEquiv_symm_inl]
    dsimp only [LanePackSetup.bundleA, ppr_st2SrcA]
    rw [packPre_packNewPos_symm_val, hix', hj', hg']; rfl
  · obtain ⟨hdst, hdisp⟩ := hGr (cf.eX.symm β.1) β.2.1
    rw [Equiv.apply_symm_apply] at hdst hdisp
    rw [packPhase1PosEquiv_symm_inl]
    dsimp only [LanePackSetup.bundleB, LanePackSetup.displParts, ppr_st2DstB]
    rw [packPre_packNewPos_symm_val, ppr_st2_tag_symm_add, finVecEquiv_add,
      packPre_laneEquiv_j_val, packPre_laneEquiv_g_val, ht2', hdst, hdisp, hj', hg']
    rfl

private lemma ppr_st2_outB_inB_eq (cf : CanonCfg) {m L'' : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) {numA1 : ℕ}
    (cA1 : Fin numA1 ≃ ((canonPackSetup cf.G hd hL cf.eX).phase1 (packDummy b)).Arc)
    {graphP : ℕ} {wm : ℕ → ℕ}
    (hGrIn : ∀ (ix : Fin cf.nX) (h : Fin cf.G.d),
      let x := cf.eX ix; let entry := graphP + 6 * (ix.val * cf.G.d + h.val)
      let inA := cf.G.inBase x h
      wm (entry + 3) = (cf.eX.symm inA.1).val ∧
      wm (entry + 4) = inA.2.val ∧
      wm (entry + 5) = (finVecEquiv cf.G.L (cf.G.displ inA)).val)
    (q : Fin (packPreNumNP m cf.nX L'')) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let cA2 := packPhase2ArcEquiv P S cf.eX cA1
    let p := packNewPosEquiv P cf.eX q
    ppr_st2OutBList m L'' q.val =
      (List.finRange cf.G.d).map (fun h0 =>
        (cA2.symm (Sum.inl (p.1.1, h0, p.1.2, p.2))).val) ∧
    ppr_st2InBList m L'' wm graphP q.val =
      (List.finRange cf.G.d).map (fun h' =>
        let bh := cf.G.inBase p.1.1 h'
        (cA2.symm (Sum.inl (bh.1, bh.2,
          p.1.2 - (P.displParts bh).2.2.1, p.2 - (P.displParts bh).2.2.2))).val) := by
  intro P S cA2 p
  obtain ⟨hg_eq, hj_eq, hix_eq⟩ := packPre_packNewPos_decode P cf.eX q
  have hg' : (finVecEquiv P.L' p.2).val = q.val &&& (2 ^ L'' - 1) := hg_eq
  have hj' : ((canonTagEquiv P.m).symm p.1.2).val =
    (q.val >>> L'') &&& (lanePackJ (2 ^ m) - 1) := hj_eq
  have hix' : (cf.eX.symm p.1.1).val = (q.val >>> L'') >>> packPreLogJ m := hix_eq
  refine ⟨?_, ?_⟩
  · dsimp only [ppr_st2OutBList]
    refine ppr_st2_finRange_map_congr hd.symm _ _ fun i h1 h2 => ?_
    have hs := padZeroArcEquiv_symm_inl (packBundleEquiv P cf.eX) (packNonTTEquiv P S cA1)
      (p.1.1, ⟨i, h2⟩, p.1.2, p.2)
    refine Eq.trans ?_ hs.symm
    rw [packBundleEquiv_symm_val]; dsimp only; rw [hix', hj', hg', hd]; rfl
  · dsimp only [ppr_st2InBList]
    refine ppr_st2_finRange_map_congr hd.symm _ _ fun i h1 h2 => ?_
    let bh := cf.G.inBase p.1.1 ⟨i, h2⟩
    obtain ⟨g3, g4, g5⟩ := hGrIn (cf.eX.symm p.1.1) ⟨i, h2⟩
    rw [Equiv.apply_symm_apply] at g3 g4 g5
    have hs := padZeroArcEquiv_symm_inl (packBundleEquiv P cf.eX) (packNonTTEquiv P S cA1)
      (bh.1, bh.2, p.1.2 - (P.displParts bh).2.2.1, p.2 - (P.displParts bh).2.2.2)
    refine Eq.trans ?_ hs.symm
    dsimp only [ppr_st2InBEntry, LanePackSetup.displParts]
    rw [packBundleEquiv_symm_val]; dsimp only
    rw [ppr_st2_tag_symm_sub, packPre_zmod2_sub_eq_add,
      finVecEquiv_add, packPre_laneEquiv_j_val, packPre_laneEquiv_g_val]
    have ht : ((q.val >>> L'') >>> packPreLogJ m) * 2 ^ m + i =
        (cf.eX.symm p.1.1).val * cf.G.d + i := by rw [hix', hd]
    have hmd : (cf.eX.symm bh.1).val * cf.G.d = (cf.eX.symm bh.1).val * 2 ^ m :=
      congrArg ((cf.eX.symm bh.1).val * ·) hd
    rw [ht, g3, g4, g5, hj', hg', hmd]; rfl

private lemma ppr_st2_nonTT_side_eq {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    {nX numA1 nB slotP degM deg : ℕ} (eX : Fin nX ≃ G.X)
    (cA1 : Fin numA1 ≃ (P.phase1 S).Arc) {a1Fn wm : ℕ → ℕ}
    (slots : Fin deg → (P.phase1 S).Arc)
    (hB : nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' = nB)
    (hdeg : degM = deg)
    (hsl : 0 < deg → ∀ j : Fin deg, wm (slotP + 2 * j.val) = (cA1.symm (slots j)).val)
    (htag : ∀ a : Fin numA1,
      (P.thickThick (cA1 a).1 → a1Fn a.val = 0) ∧
      (∀ h : ¬ P.thickThick (cA1 a).1,
        a1Fn a.val = ((packNonTTEquiv P S cA1).symm ⟨cA1 a, h⟩).val + 1)) :
    ppr_st2NonTTList a1Fn wm slotP nB degM =
      (List.finRange deg).filterMap (fun i =>
        if h : ¬ P.thickThick (slots i).1 then
          some ((packPhase2ArcEquiv P S eX cA1).symm (Sum.inr ⟨slots i, h⟩)).val
        else none) := by
  dsimp only [ppr_st2NonTTList]
  refine ppr_st2_finRange_filterMap_congr hdeg _ _ fun i h1 h2 => ?_
  dsimp only [ppr_st2NonTTFn]
  have hs := hsl (Nat.zero_lt_of_lt h2) ⟨i, h2⟩
  rw [hs]
  have ht := htag (cA1.symm (slots ⟨i, h2⟩))
  by_cases h : P.thickThick (slots ⟨i, h2⟩).1
  · have h' : P.thickThick (cA1 (cA1.symm (slots ⟨i, h2⟩))).1 := by
      rwa [Equiv.apply_symm_apply]
    rw [ht.1 h', if_pos rfl, dif_neg (not_not.mpr h)]
  · have h' : ¬ P.thickThick (cA1 (cA1.symm (slots ⟨i, h2⟩))).1 := by
      rwa [Equiv.apply_symm_apply]
    rw [ht.2 h', if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, dif_pos h]
    have hinr := padZeroArcEquiv_symm_inr (packBundleEquiv P eX) (packNonTTEquiv P S cA1)
      ⟨slots ⟨i, h2⟩, h⟩
    have hsub : (⟨cA1 (cA1.symm (slots ⟨i, h2⟩)), h'⟩ :
        {e : (P.phase1 S).Arc // ¬ P.thickThick e.1}) = ⟨slots ⟨i, h2⟩, h⟩ :=
      Subtype.ext (cA1.apply_symm_apply _)
    rw [hsub]; exact congrArg some (by rw [← hB]; exact hinr.symm)

private lemma ppr_st2_cV1_inr {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X)
    (k : Fin (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (nX * 2 ^ G.L + nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)))
    (hlt : ¬ k.val < nX * lanePackJ (2 ^ P.m) * 2 ^ P.L') :
    ∃ z, packPhase1PosEquiv P eX k = Sum.inr z := by
  cases hck : packPhase1PosEquiv P eX k with
  | inl p =>
    have h1 := congrArg Fin.val ((packPhase1PosEquiv P eX).symm_apply_apply k)
    have h2 := packPhase1PosEquiv_symm_inl P eX p
    have hs : k.val = ((packNewPosEquiv P eX).symm p).val :=
      h1.symm.trans ((congrArg (fun x => ((packPhase1PosEquiv P eX).symm x).val) hck).trans h2)
    exact absurd (hs ▸ ((packNewPosEquiv P eX).symm p).isLt) hlt
  | inr z => exact ⟨z, rfl⟩

private lemma ppr_st2_phase2_b_inr {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (ea : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1}) :
    (P.phase2 S).b (Sum.inr ea) = (P.phase1 S).b ea.1 := by
  refine (canonPhase2_hsum P S (Sum.inr ea)).trans ?_
  refine (packPre_list_sum_eq_fin_sum (canonPhase2Fine P S (Sum.inr ea))
    (fun e => (P.phase1 S).b e.1)).symm.trans ?_
  simp [canonPhase2Fine]

private lemma ppr_st2_arcRow_of_symm {sh : FGShape} {numV numA aTbl : ℕ} {wm : ℕ → ℕ}
    (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (hf_a : ∀ a : Fin numA,
      wm (aTbl + 3 * a.val) = (cV.symm (sh.src (cA a))).val ∧
      wm (aTbl + 3 * a.val + 1) = (cV.symm (sh.dst (cA a))).val ∧
      wm (aTbl + 3 * a.val + 2) = sh.b (cA a))
    (e : sh.Arc) :
    wm (aTbl + 3 * (cA.symm e).val) = (cV.symm (sh.src e)).val ∧
    wm (aTbl + 3 * (cA.symm e).val + 1) = (cV.symm (sh.dst e)).val ∧
    wm (aTbl + 3 * (cA.symm e).val + 2) = sh.b e := by
  have h := hf_a (cA.symm e)
  rwa [cA.apply_symm_apply] at h

private lemma ppr_st2_ntt_tag {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    {numA1 nA0 nNP aTbl : ℕ} {wm a1Fn : ℕ → ℕ} (cA1 : Fin numA1 ≃ (P.phase1 S).Arc)
    (hA1 : numA1 = nA0)
    (hTT : ∀ a : Fin numA1,
      (wm (aTbl + 3 * a.val) < nNP ∧ wm (aTbl + 3 * a.val + 1) < nNP) ↔
        P.thickThick (cA1 a).1)
    (ha1 : ∀ a, a < nA0 →
      ((wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP) → a1Fn a = 0) ∧
      (¬ (wm (aTbl + 3 * a) < nNP ∧ wm (aTbl + 3 * a + 1) < nNP) →
        ∃ k : Fin ((List.finRange nA0).filterMap (ppr_st2NttFn wm aTbl nNP nA0)).length,
          ((List.finRange nA0).filterMap (ppr_st2NttFn wm aTbl nNP nA0))[k.val]'k.isLt = a ∧
            a1Fn a = k.val + 1)) :
    let nttL := (List.finRange nA0).filterMap (ppr_st2NttFn wm aTbl nNP nA0)
    ∃ hlen : nttL.length = (packNonTTList P S cA1).length,
      (∀ (k : ℕ) (hk : k < nttL.length),
        nttL[k]'hk = (cA1.symm (packNonTTEquiv P S cA1 ⟨k, hk.trans_eq hlen⟩).1).val) ∧
      (∀ a : Fin numA1,
        (P.thickThick (cA1 a).1 → a1Fn a.val = 0) ∧
        (∀ h : ¬ P.thickThick (cA1 a).1,
          a1Fn a.val = ((packNonTTEquiv P S cA1).symm ⟨cA1 a, h⟩).val + 1)) := by
  intro nttL
  have heq : nttL = (packNonTTList P S cA1).map (fun e => (cA1.symm e.1).val) :=
    ppr_st2_nttL_eq P S cA1 hA1 hTT
  have hlen : nttL.length = (packNonTTList P S cA1).length := by rw [heq, List.length_map]
  have hget : ∀ (k : ℕ) (hk : k < nttL.length),
      nttL[k]'hk = (cA1.symm (packNonTTEquiv P S cA1 ⟨k, hk.trans_eq hlen⟩).1).val := by
    intro k hk
    have htr : ∀ (L1 : List ℕ)
        (h1 : L1 = (packNonTTList P S cA1).map (fun e => (cA1.symm e.1).val))
        (hk1 : k < L1.length) (hk2 : k < (packNonTTList P S cA1).length),
        L1[k]'hk1 = (cA1.symm ((packNonTTList P S cA1)[k]'hk2).1).val := by
      rintro _ rfl _ _; simp
    exact htr nttL heq hk (hk.trans_eq hlen)
  refine ⟨hlen, hget, fun a => ?_⟩
  have h1 := ha1 a.val (a.isLt.trans_eq hA1)
  have hiff := hTT a
  refine ⟨fun ht => h1.1 (hiff.mpr ht), fun hnt => ?_⟩
  obtain ⟨k, hk1, hk2⟩ := h1.2 (fun h => hnt (hiff.mp h))
  let k' : Fin (packNonTTList P S cA1).length := ⟨k.val, k.isLt.trans_eq hlen⟩
  have hke : packNonTTEquiv P S cA1 k' = ⟨cA1 a, hnt⟩ := by
    apply Subtype.ext; apply cA1.symm.injective
    rw [Equiv.symm_apply_apply]; exact Fin.ext ((hget k.val k.isLt).symm.trans hk1)
  rw [hk2, ← hke, Equiv.symm_apply_apply]

private lemma ppr_st2_outList_eq (cf : CanonCfg) {m L'' : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {numA1 nB graphP slotP degM : ℕ} {wm a1Fn : ℕ → ℕ}
    (cA1 : Fin numA1 ≃ ((canonPackSetup cf.G hd hL cf.eX).phase1 (packDummy b)).Arc)
    (S1 : CanonSlots ((canonPackSetup cf.G hd hL cf.eX).phase1 (packDummy b)).shape)
    (hB : cf.nX * cf.G.d * lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
      2 ^ (canonPackSetup cf.G hd hL cf.eX).L' = nB)
    (hGrIn : ∀ (ix : Fin cf.nX) (h : Fin cf.G.d),
      let x := cf.eX ix; let entry := graphP + 6 * (ix.val * cf.G.d + h.val)
      let inA := cf.G.inBase x h
      wm (entry + 3) = (cf.eX.symm inA.1).val ∧
      wm (entry + 4) = inA.2.val ∧
      wm (entry + 5) = (finVecEquiv cf.G.L (cf.G.displ inA)).val)
    (htag : ∀ a : Fin numA1,
      ((canonPackSetup cf.G hd hL cf.eX).thickThick (cA1 a).1 → a1Fn a.val = 0) ∧
      (∀ h : ¬ (canonPackSetup cf.G hd hL cf.eX).thickThick (cA1 a).1,
        a1Fn a.val = ((packNonTTEquiv (canonPackSetup cf.G hd hL cf.eX)
          (packDummy b) cA1).symm ⟨cA1 a, h⟩).val + 1))
    (k : Fin (cf.nX * lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
        2 ^ (canonPackSetup cf.G hd hL cf.eX).L' +
      (cf.nX * 2 ^ cf.G.L + cf.nX * cf.G.d *
        lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
        2 ^ (canonPackSetup cf.G hd hL cf.eX).L' *
        lanePackQ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) * 2)))
    (hdeg : degM = S1.outDeg (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX k))
    (hsl : 0 < S1.outDeg (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX k) →
      ∀ (j : Fin (S1.outDeg (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX k))),
        wm (slotP + 2 * j.val) =
          (cA1.symm (S1.outSlots
            (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX k) j).1).val) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA2 := packPhase2ArcEquiv P S cf.eX cA1
    (if k.val < packPreNumNP m cf.nX L'' then ppr_st2OutBList m L'' k.val else []) ++
      ppr_st2NonTTList a1Fn wm slotP nB degM =
      (canonPhase2OutList P S S1 (cV1 k)).map (fun c => (cA2.symm c.1).val) := by
  intro P S cV1 cA2
  have hE := ppr_st2_nonTT_side_eq P S cf.eX cA1 (a1Fn := a1Fn)
    (fun i => (S1.outSlots (cV1 k) i).1) hB hdeg hsl htag
  dsimp only [canonPhase2OutList]; rw [List.map_append]; congr 1
  · by_cases hlt : k.val < packPreNumNP m cf.nX L''
    · have hk_eq : cV1 k = Sum.inl (packNewPosEquiv P cf.eX ⟨k.val, hlt⟩) :=
        padZeroArcEquiv_apply_lt (packNewPosEquiv P cf.eX) _ ⟨k.val, hlt⟩
      rw [if_pos hlt, hk_eq, List.map_map]
      exact (ppr_st2_outB_inB_eq cf hd hL b cA1 hGrIn ⟨k.val, hlt⟩).1
    · obtain ⟨z, hz⟩ := ppr_st2_cV1_inr P cf.eX k hlt
      rw [if_neg hlt, show cV1 k = Sum.inr z from hz]; rfl
  · refine hE.trans ?_
    rw [List.map_filterMap]
    refine List.filterMap_congr fun i _ => ?_
    dsimp only [Function.comp_def]
    let fM : {c : P.Phase2Arc S // P.phase2Src S c = cV1 k} → ℕ :=
      fun c => (cA2.symm c.1).val
    by_cases h : ¬ P.thickThick (S1.outSlots (cV1 k) i).1.1
    · refine (dif_pos h).trans (Eq.symm ?_)
      change Option.map fM _ =
        Option.map fM (some ⟨Sum.inr ⟨(S1.outSlots (cV1 k) i).1, h⟩, (S1.outSlots (cV1 k) i).2⟩)
      exact congrArg (Option.map fM) (dif_pos h)
    · refine (dif_neg h).trans (Eq.symm ?_)
      change Option.map fM _ = Option.map fM none
      exact congrArg (Option.map fM) (dif_neg h)

private lemma ppr_st2_inList_eq (cf : CanonCfg) {m L'' : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {numA1 nB graphP slotP degM : ℕ} {wm a1Fn : ℕ → ℕ}
    (cA1 : Fin numA1 ≃ ((canonPackSetup cf.G hd hL cf.eX).phase1 (packDummy b)).Arc)
    (S1 : CanonSlots ((canonPackSetup cf.G hd hL cf.eX).phase1 (packDummy b)).shape)
    (hB : cf.nX * cf.G.d * lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
      2 ^ (canonPackSetup cf.G hd hL cf.eX).L' = nB)
    (hGrIn : ∀ (ix : Fin cf.nX) (h : Fin cf.G.d),
      let x := cf.eX ix; let entry := graphP + 6 * (ix.val * cf.G.d + h.val)
      let inA := cf.G.inBase x h
      wm (entry + 3) = (cf.eX.symm inA.1).val ∧
      wm (entry + 4) = inA.2.val ∧
      wm (entry + 5) = (finVecEquiv cf.G.L (cf.G.displ inA)).val)
    (htag : ∀ a : Fin numA1,
      ((canonPackSetup cf.G hd hL cf.eX).thickThick (cA1 a).1 → a1Fn a.val = 0) ∧
      (∀ h : ¬ (canonPackSetup cf.G hd hL cf.eX).thickThick (cA1 a).1,
        a1Fn a.val = ((packNonTTEquiv (canonPackSetup cf.G hd hL cf.eX)
          (packDummy b) cA1).symm ⟨cA1 a, h⟩).val + 1))
    (k : Fin (cf.nX * lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
        2 ^ (canonPackSetup cf.G hd hL cf.eX).L' +
      (cf.nX * 2 ^ cf.G.L + cf.nX * cf.G.d *
        lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
        2 ^ (canonPackSetup cf.G hd hL cf.eX).L' *
        lanePackQ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) * 2)))
    (hdeg : degM = S1.inDeg (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX k))
    (hsl : 0 < S1.inDeg (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX k) →
      ∀ (j : Fin (S1.inDeg (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX k))),
        wm (slotP + 2 * j.val) =
          (cA1.symm (S1.inSlots
            (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX k) j).1).val) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA2 := packPhase2ArcEquiv P S cf.eX cA1
    (if k.val < packPreNumNP m cf.nX L'' then ppr_st2InBList m L'' wm graphP k.val else []) ++
      ppr_st2NonTTList a1Fn wm slotP nB degM =
      (canonPhase2InList P S S1 (cV1 k)).map (fun c => (cA2.symm c.1).val) := by
  intro P S cV1 cA2
  have hE := ppr_st2_nonTT_side_eq P S cf.eX cA1 (a1Fn := a1Fn)
    (fun i => (S1.inSlots (cV1 k) i).1) hB hdeg hsl htag
  dsimp only [canonPhase2InList]; rw [List.map_append]; congr 1
  · by_cases hlt : k.val < packPreNumNP m cf.nX L''
    · have hk_eq : cV1 k = Sum.inl (packNewPosEquiv P cf.eX ⟨k.val, hlt⟩) :=
        padZeroArcEquiv_apply_lt (packNewPosEquiv P cf.eX) _ ⟨k.val, hlt⟩
      rw [if_pos hlt, hk_eq, List.map_map]
      exact (ppr_st2_outB_inB_eq cf hd hL b cA1 hGrIn ⟨k.val, hlt⟩).2
    · obtain ⟨z, hz⟩ := ppr_st2_cV1_inr P cf.eX k hlt
      rw [if_neg hlt, show cV1 k = Sum.inr z from hz]; rfl
  · refine hE.trans ?_
    rw [List.map_filterMap]
    refine List.filterMap_congr fun i _ => ?_
    dsimp only [Function.comp_def]
    let fM : {c : P.Phase2Arc S // P.phase2Dst S c = cV1 k} → ℕ :=
      fun c => (cA2.symm c.1).val
    by_cases h : ¬ P.thickThick (S1.inSlots (cV1 k) i).1.1
    · refine (dif_pos h).trans (Eq.symm ?_)
      change Option.map fM _ =
        Option.map fM (some ⟨Sum.inr ⟨(S1.inSlots (cV1 k) i).1, h⟩, (S1.inSlots (cV1 k) i).2⟩)
      exact congrArg (Option.map fM) (dif_pos h)
    · refine (dif_neg h).trans (Eq.symm ?_)
      change Option.map fM _ = Option.map fM none
      exact congrArg (Option.map fM) (dif_neg h)

/-- Correctness of `hBuildPackSt2Params m` for `canonPackSt2` (`evalMemStmt_hBuildCoarsen`). -/
lemma evalMemStmt_hBuildPackSt2Params {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + L'') (hd_pos : 0 < cf.G.d) (b : cf.G.Arc → ℕ)
    {fgPtr hpLo hp0 : ℕ} {wm om : ℕ → ℕ}
    (h2L_w : 2 ^ cf.G.L < 2 ^ w) (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hGeom : SymGraphGeomMem wm cf b hpLo hp0)
    (hFG : FGMem wm fgPtr (canonPackS1 (canonPackSetup cf.G hd hL cf.eX) b)
      (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX)
      (mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos)
        (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX)
        (canonPackSetup cf.G hd hL cf.eX).phase1Map) hpLo hp0)
    (hB2_w : ∀ β : (canonPackSetup cf.G hd hL cf.eX).Bundle,
      ((canonPackSetup cf.G hd hL cf.eX).phase2 (packDummy b)).b (Sum.inl β) < 2 ^ w)
    (hEnd : hp0 + packPreSt2HeapSz m cf.nX L'' < 2 ^ w)
    (hFg : wm dvCurFg = fgPtr) (hHp : wm dvHeap = hp0)
    (hwm : ∀ a, wm a < 2 ^ w) {rem : ℕ}
    (hrem : packPreSt2Cost m cf.nX L'' w ≤ rem) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let S1 := canonPackS1 P b
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1 P.phase1Map
    let cA2 := packPhase2ArcEquiv P S cf.eX cA1
    let numV1 := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)
    let numC := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (packNonTTList P S cA1).length
    let cOutHdrPtr := hp0 + 2 * packPreNumA0 m cf.nX L''
    let cInHdrPtr := cOutHdrPtr + 2 * packPreNumV1 m cf.nX L''
    let cInfoPtr := cInHdrPtr + 2 * packPreNumV1 m cf.nX L'' + packPreNumA0 m cf.nX L''
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildPackSt2Params m) wm om rem = some (wm', om, rem') ∧
      rem - packPreSt2Cost m cf.nX L'' w ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + packPreSt2HeapSz m cf.nX L'' ∧
      wm' dvP2 = numV1 ∧ wm' dvWorkA = cOutHdrPtr ∧ wm' dvWorkB = cInHdrPtr ∧
      wm' dvWorkC = cInfoPtr ∧ wm' dvTmpD = numC ∧
      300 ≤ cOutHdrPtr ∧ cOutHdrPtr + 2 * numV1 ≤ wm' dvHeap ∧
      300 ≤ cInHdrPtr ∧ cInHdrPtr + 2 * numV1 ≤ wm' dvHeap ∧
      300 ≤ cInfoPtr ∧ cInfoPtr + 5 * numC ≤ wm' dvHeap ∧
      (∀ k : Fin numV1,
        let l := canonPhase2OutList P S S1 (cV1 k)
        let p := wm' (cOutHdrPtr + 2 * k.val)
        wm' (cOutHdrPtr + 2 * k.val + 1) = l.length ∧
        (0 < l.length → 300 ≤ p ∧ p + l.length ≤ wm' dvHeap ∧
          ∀ j : Fin l.length, wm' (p + j.val) = (cA2.symm (l[j.val]'j.isLt).1).val)) ∧
      (∀ k : Fin numV1,
        let l := canonPhase2InList P S S1 (cV1 k)
        let p := wm' (cInHdrPtr + 2 * k.val)
        wm' (cInHdrPtr + 2 * k.val + 1) = l.length ∧
        (0 < l.length → 300 ≤ p ∧ p + l.length ≤ wm' dvHeap ∧
          ∀ j : Fin l.length, wm' (p + j.val) = (cA2.symm (l[j.val]'j.isLt).1).val)) ∧
      (∀ c : Fin numC,
        let fl := canonPhase2Fine P S (cA2 c)
        let fp := wm' (cInfoPtr + 5 * c.val + 3)
        wm' (cInfoPtr + 5 * c.val) = (cV1.symm (P.phase2Src S (cA2 c))).val ∧
        wm' (cInfoPtr + 5 * c.val + 1) = (cV1.symm (P.phase2Dst S (cA2 c))).val ∧
        wm' (cInfoPtr + 5 * c.val + 2) = (P.phase2 S).b (cA2 c) ∧
        wm' (cInfoPtr + 5 * c.val + 4) = fl.length ∧
        (0 < fl.length → 300 ≤ fp ∧ fp + fl.length ≤ wm' dvHeap ∧
          ∀ k : Fin fl.length, wm' (fp + k.val) = (cA1.symm (fl[k.val]'k.isLt).1).val)) ∧
      (∀ x, 32 ≤ x → x ∉ packPreSt2Clobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro P S S1 cV1 cA1 cA2 numV1 numC cOutHdrPtr cInHdrPtr cInfoPtr
  let nNP := packPreNumNP m cf.nX L''
  let nB := packPreNumB m cf.nX L''
  let nA0 := packPreNumA0 m cf.nX L''
  let nV1 := packPreNumV1 m cf.nX L''
  let K := 2 ^ (2 * m + 2)
  let numA1 := (mergeExtArcList
    (fun e => (cV1.symm (P.phase1Map ((laneShape cf.G b).src (canonArcEquiv cf hd_pos e)))).val)
    (fun e => (cV1.symm (P.phase1Map ((laneShape cf.G b).dst (canonArcEquiv cf hd_pos e)))).val)
    (cf.nX * 2 ^ cf.G.L * cf.G.d)).length
  let numNTT := (packNonTTList P S cA1).length
  have hB_eq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' = nB := by
    dsimp only [nB, packPreNumB, P, canonPackSetup_m, canonPackSetup_L']; rw [hd]
  have hV1_eq : numV1 = nV1 := by
    dsimp only [numV1, nV1, packPreNumV1, packPreNumNP, packPreNumV0, packPreNumP,
      packPreNumB, P, canonPackSetup_m, canonPackSetup_L']
    rw [hd, hL]
  have hA1_eq : numA1 = nA0 := by
    refine (packPre_mergeExtArcList_length cf P b hd_pos).trans ?_
    dsimp only [nA0, packPreNumA0, packPreNumV0]; rw [hd, hL]
  obtain ⟨hNX, _, hLm, _, hgr_lo, hgr_wd, hwd_hi, hGr, _⟩ := hGeom
  let graphP := wm dvCurGraph
  obtain ⟨hf_nv, hf_na, hfg_lo, hfg_v, hv_a, ha_hi, hf_v, hf_a⟩ := hFG
  let vTbl := wm (fgPtr + 2)
  let aTbl := wm (fgPtr + 3)
  have hhp300 : 300 ≤ hp0 := le_trans h300 hHp0
  have hgr_le : graphP + 6 * (cf.nX * 2 ^ m) ≤ hp0 := by
    rw [← hd]; exact le_trans hgr_wd (le_trans (Nat.le_add_right _ _) hwd_hi)
  have hTT_iff : ∀ a : Fin numA1,
      (wm (aTbl + 3 * a.val) < nNP ∧ wm (aTbl + 3 * a.val + 1) < nNP) ↔
        P.thickThick (cA1 a).1 := fun a => by
    obtain ⟨hs, ht, _⟩ := hf_a a
    have h1 : (cV1.symm (P.phase1Map (cf.G.arcSrc (cA1 a).1))).val < nNP ↔
        P.thick (cf.G.arcSrc (cA1 a).1) := packPre_cV1_phase1Map_lt_iff P cf.eX _
    have h2 : (cV1.symm (P.phase1Map (cf.G.arcDst (cA1 a).1))).val < nNP ↔
        P.thick (cf.G.arcDst (cA1 a).1) := packPre_cV1_phase1Map_lt_iff P cf.eX _
    rw [hs, ht, pack_thickThick_iff]
    exact and_congr h1 h2
  have hfine_eq : ∀ (bi : ℕ) (hbi : bi < nB),
      let β := packBundleEquiv P cf.eX ⟨bi, hbi.trans_eq hB_eq.symm⟩
      ppr_st2FineList m cf.G.L L'' (ppr_st2TTTag wm aTbl nNP) bi =
        (canonPhase2Fine P S (Sum.inl β)).map (fun e => (cA1.symm e.1).val) :=
    fun bi hbi => ppr_st2_fine_inl_eq cf hd hL hd_pos b ⟨bi, hbi.trans_eq hB_eq.symm⟩ hTT_iff
  have hfine_sum : ∀ (bi : ℕ) (hbi : bi < nB),
      let β := packBundleEquiv P cf.eX ⟨bi, hbi.trans_eq hB_eq.symm⟩
      ((ppr_st2FineList m cf.G.L L'' (ppr_st2TTTag wm aTbl nNP) bi).map
        (fun a => wm (aTbl + 3 * a + 2))).sum = (P.phase2 S).b (Sum.inl β) := by
    intro bi hbi β
    rw [hfine_eq bi hbi, List.map_map, packPre_list_sum_eq_fin_sum, canonPhase2_hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [Function.comp_def]
    exact (ppr_st2_arcRow_of_symm (sh := (laneShape cf.G b).mergeShape P.phase1Map)
      cV1 cA1 hf_a ((canonPhase2Fine P S (Sum.inl β))[k.val]'k.isLt).1).2.2
  have hGrOut : ∀ t, t < cf.nX * 2 ^ m →
      wm (graphP + 6 * t) < cf.nX ∧ wm (graphP + 6 * t + 2) < 2 ^ cf.G.L := fun t ht => by
    have ht' : t < cf.nX * cf.G.d := ht.trans_eq (by rw [hd])
    let ix : Fin cf.nX := ⟨t / cf.G.d, Nat.div_lt_of_lt_mul (ht'.trans_eq (Nat.mul_comm _ _))⟩
    let h0 : Fin cf.G.d := ⟨t % cf.G.d, Nat.mod_lt _ hd_pos⟩
    have hte : ix.val * cf.G.d + h0.val = t := Nat.div_add_mod' t cf.G.d
    obtain ⟨g0, _, g2, _, _, _⟩ := hGr ix h0
    rw [hte] at g0 g2; exact ⟨g0 ▸ (cf.eX.symm _).isLt, g2 ▸ (finVecEquiv _ _).isLt⟩
  have hGrIn : ∀ t, t < cf.nX * 2 ^ m →
      wm (graphP + 6 * t + 3) < cf.nX ∧ wm (graphP + 6 * t + 4) < 2 ^ m ∧
        wm (graphP + 6 * t + 5) < 2 ^ cf.G.L := fun t ht => by
    have ht' : t < cf.nX * cf.G.d := ht.trans_eq (by rw [hd])
    let ix : Fin cf.nX := ⟨t / cf.G.d, Nat.div_lt_of_lt_mul (ht'.trans_eq (Nat.mul_comm _ _))⟩
    let h0 : Fin cf.G.d := ⟨t % cf.G.d, Nat.mod_lt _ hd_pos⟩
    have hte : ix.val * cf.G.d + h0.val = t := Nat.div_add_mod' t cf.G.d
    obtain ⟨_, _, _, g3, g4, g5⟩ := hGr ix h0
    rw [hte] at g3 g4 g5
    exact ⟨g3 ▸ (cf.eX.symm _).isLt, (g4 ▸ (cf.G.inBase _ _).2.isLt).trans_eq hd,
      g5 ▸ (finVecEquiv _ _).isLt⟩
  have hVOut : ∀ i, i < nV1 →
      let deg := wm (vTbl + 5 * i + 0); let slotP := wm (vTbl + 5 * i + 3)
      deg ≤ canonPackDeg1 m ∧ (0 < deg → 300 ≤ slotP ∧ slotP + 2 * deg ≤ hp0 ∧
        ∀ j, j < deg → wm (slotP + 2 * j) < nA0) := fun i hi => by
    let vi : Fin numV1 := ⟨i, hi.trans_eq hV1_eq.symm⟩
    obtain ⟨d0, _, _, so, _⟩ := hf_v vi
    dsimp only; rw [Nat.add_zero, d0]
    refine ⟨(packPre_canonPackS1_deg_le P b (cV1 vi)).1, fun h0 => ?_⟩
    obtain ⟨s1, s2, s3⟩ := so h0
    exact ⟨le_trans h300 s1, s2, fun j hj =>
      ((s3 ⟨j, hj⟩).1 ▸ (cA1.symm _).isLt).trans_eq hA1_eq⟩
  have hVIn : ∀ i, i < nV1 →
      let deg := wm (vTbl + 5 * i + 1); let slotP := wm (vTbl + 5 * i + 4)
      deg ≤ canonPackDeg1 m ∧ (0 < deg → 300 ≤ slotP ∧ slotP + 2 * deg ≤ hp0 ∧
        ∀ j, j < deg → wm (slotP + 2 * j) < nA0) := fun i hi => by
    let vi : Fin numV1 := ⟨i, hi.trans_eq hV1_eq.symm⟩
    obtain ⟨_, d1, _, _, si⟩ := hf_v vi
    dsimp only; rw [d1]
    refine ⟨(packPre_canonPackS1_deg_le P b (cV1 vi)).2, fun h0 => ?_⟩
    obtain ⟨s1, s2, s3⟩ := si h0
    exact ⟨le_trans h300 s1, s2, fun j hj =>
      ((s3 ⟨j, hj⟩).1 ▸ (cA1.symm _).isLt).trans_eq hA1_eq⟩
  have hSumOut : ∑ i : Fin nV1, wm (vTbl + 5 * i.val + 0) = nA0 :=
    (ppr_st2_fin_sum_congr hV1_eq.symm _ (fun i : Fin numV1 => S1.outDeg (cV1 i))
      fun i _ h2 => (hf_v ⟨i, h2⟩).1).trans ((fg_sum_outDeg_eq S1 cV1 cA1).trans hA1_eq)
  have hSumIn : ∑ i : Fin nV1, wm (vTbl + 5 * i.val + 1) = nA0 :=
    (ppr_st2_fin_sum_congr hV1_eq.symm _ (fun i : Fin numV1 => S1.inDeg (cV1 i))
      fun i _ h2 => (hf_v ⟨i, h2⟩).2.1).trans ((fg_sum_inDeg_eq S1 cV1 cA1).trans hA1_eq)
  have hrun := ppr_st2_run (R := R) (A := A) (u := u) (Dc := Dc)
    hw m hwm hL h2L_w (le_trans h300 hgr_lo) hgr_le
    (le_trans h300 hfg_lo) hfg_v
    (by change vTbl + 5 * nV1 ≤ aTbl; rw [← hV1_eq]; exact hv_a)
    (by change aTbl + 3 * nA0 ≤ hp0; rw [← hA1_eq]; exact ha_hi) hEnd
    hGrOut hGrIn (fun bi hbi => (hfine_sum bi hbi).symm ▸ hB2_w _)
    hVOut hVIn hSumOut hSumIn hNX hLm rfl hFg hHp
    (hf_nv.trans hV1_eq) (hf_na.trans hA1_eq) rfl rfl
  obtain ⟨wm', rem', hev, hrem', hwm', hhp_lo, hhp_hi, hp2', hwa', hwb', hwc', htd',
    hntt', ha1', hciB, hciN, hOutOK, hInOK, hfr⟩ := hrun om rem hrem
  let nttL := (List.finRange nA0).filterMap (ppr_st2NttFn wm aTbl nNP nA0)
  obtain ⟨hntt_len, hntt_get, htag⟩ :=
    ppr_st2_ntt_tag P S (a1Fn := fun a => wm' (hp0 + a)) cA1 hA1_eq hTT_iff ha1'
  have hC_eq : nB + nttL.length = numC := congrArg₂ (· + ·) hB_eq.symm hntt_len
  let nttP := hp0 + nA0
  let fPool := cInHdrPtr + 2 * nV1
  have hco_eq : nttP + nA0 = cOutHdrPtr := by
    dsimp only [nttP, cOutHdrPtr, nA0]; ring
  have hci_eq : nttP + nA0 + 2 * nV1 = cInHdrPtr := by rw [hco_eq]
  have hfp_eq : nttP + nA0 + 2 * nV1 + 2 * nV1 = fPool := by rw [hci_eq]
  have hcf_eq : nttP + nA0 + 2 * nV1 + 2 * nV1 + nA0 = cInfoPtr := by rw [hfp_eq]
  have hhp3_le : cInfoPtr + 5 * numC ≤ wm' dvHeap := by
    have h0 : nttP + nA0 + 2 * nV1 + 2 * nV1 + nA0 + 5 * (nB + nttL.length) ≤ wm' dvHeap := hhp_lo
    rwa [hcf_eq, hC_eq] at h0
  have hhp0_co : hp0 ≤ cOutHdrPtr := Nat.le_add_right _ _
  have hco_ci : cOutHdrPtr + 2 * nV1 ≤ cInHdrPtr := le_rfl
  have hci_fp : cInHdrPtr + 2 * nV1 ≤ fPool := le_rfl
  have hfp_cf : fPool + nA0 ≤ cInfoPtr := le_rfl
  have hcf_hp : cInfoPtr ≤ wm' dvHeap := le_trans (Nat.le_add_right _ _) hhp3_le
  have hfp_hp : fPool + nA0 ≤ wm' dvHeap := le_trans hfp_cf hcf_hp
  have hci_hp : cInHdrPtr + 2 * numV1 ≤ wm' dvHeap := by
    rw [hV1_eq]; exact le_trans hci_fp (le_trans (Nat.le_add_right _ _) hfp_hp)
  have hco_hp : cOutHdrPtr + 2 * numV1 ≤ wm' dvHeap := by
    rw [hV1_eq]; exact le_trans hco_ci (le_trans (Nat.le_add_right _ _) hci_hp)
  have hco300 : 300 ≤ cOutHdrPtr := le_trans hhp300 hhp0_co
  have hci300 : 300 ≤ cInHdrPtr := le_trans hco300 (Nat.le_add_right _ _)
  have hfp300 : 300 ≤ fPool := le_trans hci300 (Nat.le_add_right _ _)
  have hcf300 : 300 ≤ cInfoPtr := le_trans hfp300 (Nat.le_add_right _ _)
  have hhp3_300 : 300 ≤ nttP + nA0 + 2 * nV1 + 2 * nV1 + nA0 + 5 * (nB + nttL.length) := by
    rw [hcf_eq]; exact le_trans hcf300 (Nat.le_add_right _ _)
  have hGrIn' := fun ix h =>
    let g := hGr ix h; And.intro g.2.2.2.1 (And.intro g.2.2.2.2.1 g.2.2.2.2.2)
  refine ⟨wm', rem', hev, hrem', hwm',
    le_trans hhp0_co (le_trans (Nat.le_add_right _ _) hco_hp), hhp_hi,
    hp2'.trans hV1_eq.symm, hwa'.trans hco_eq, hwb'.trans hci_eq, hwc'.trans hcf_eq,
    htd'.trans hC_eq, hco300, hco_hp, hci300, hci_hp, hcf300, hhp3_le,
    fun k => ?_, fun k => ?_, fun c => ?_,
    fun x hx hn hrg => hfr x hx hn (fun ⟨a, b'⟩ =>
      hrg.elim (fun h => Nat.not_le_of_lt h a) (fun h => Nat.not_lt_of_ge h b'))⟩
  · obtain ⟨r1, r2, r3, rj⟩ := hOutOK k.val (k.isLt.trans_eq hV1_eq)
    obtain ⟨d0, _, _, so, _⟩ := hf_v k
    have hLeq := ppr_st2_outList_eq cf hd hL b (a1Fn := fun a => wm' (hp0 + a))
      cA1 S1 hB_eq hGrIn' htag k d0 (fun h0 j => ((so h0).2.2 j).1)
    have hlen := (congrArg List.length hLeq).trans (List.length_map _)
    dsimp only; rw [← hco_eq]
    exact ⟨r1.trans hlen, fun _ => ⟨le_trans hhp3_300 r2,
      le_trans (Nat.add_le_add_left (le_of_eq hlen.symm) _) r3,
      ppr_st2_list_get_of_map hLeq rj⟩⟩
  · obtain ⟨r1, r2, r3, rj⟩ := hInOK k.val (k.isLt.trans_eq hV1_eq)
    obtain ⟨_, d1, _, _, si⟩ := hf_v k
    have hLeq := ppr_st2_inList_eq cf hd hL b (a1Fn := fun a => wm' (hp0 + a))
      cA1 S1 hB_eq hGrIn' htag k d1 (fun h0 j => ((si h0).2.2 j).1)
    have hlen := (congrArg List.length hLeq).trans (List.length_map _)
    dsimp only; rw [← hci_eq]
    exact ⟨r1.trans hlen, fun _ => ⟨le_trans hhp3_300 r2,
      le_trans (Nat.add_le_add_left (le_of_eq hlen.symm) _) r3,
      ppr_st2_list_get_of_map hLeq rj⟩⟩
  · dsimp only; rw [← hcf_eq]
    by_cases hlt : c.val < nB
    · let bi : Fin (cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L') :=
        ⟨c.val, hlt.trans_eq hB_eq.symm⟩
      let β := packBundleEquiv P cf.eX bi
      have hc_eq : cA2 c = Sum.inl β :=
        padZeroArcEquiv_apply_lt (packBundleEquiv P cf.eX) (packNonTTEquiv P S cA1) bi
      obtain ⟨u0, u1, u2, u3, u4, ui⟩ := hciB c.val hlt
      obtain ⟨hs, hdt⟩ := ppr_st2_src_dst_eq cf hd hL
        (fun ix h => ⟨(hGr ix h).1, (hGr ix h).2.2.1⟩) bi
      have hfl := hfine_eq c.val hlt
      have hflen : (ppr_st2FineList m cf.G.L L'' (ppr_st2TTTag wm aTbl nNP) c.val).length =
          (canonPhase2Fine P S (Sum.inl β)).length := by rw [hfl, List.length_map]
      have hflen_le : (canonPhase2Fine P S (Sum.inl β)).length ≤ K :=
        hflen ▸ (List.length_filterMap_le _ _).trans (by simp [K])
      have hcK : c.val * K + K ≤ nA0 :=
        ((by rw [Nat.add_mul, Nat.one_mul] : c.val * K + K = (c.val + 1) * K) ▸
          Nat.mul_le_mul_right K hlt).trans_eq (packPre_numA0_eq m cf.nX L'').symm
      rw [hc_eq]
      refine ⟨u0.trans hs, u1.trans hdt, u2.trans (hfine_sum c.val hlt),
        u4.trans hflen, fun _ => ?_⟩
      have u3' : wm' (nttP + nA0 + 2 * nV1 + 2 * nV1 + nA0 + 5 * c.val + 3) =
          fPool + c.val * K := u3.trans (congrArg (· + c.val * K) hfp_eq)
      rw [u3']
      refine ⟨le_trans hfp300 (Nat.le_add_right _ _), ?_, ?_⟩
      · rw [Nat.add_assoc]
        exact le_trans (Nat.add_le_add_left
          (le_trans (Nat.add_le_add_left hflen_le _) hcK) fPool) hfp_hp
      · rw [← hfp_eq]; exact ppr_st2_list_get_of_map hfl ui
    · have hk : c.val - nB < nttL.length :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) (c.isLt.trans_eq hC_eq.symm)
      let z : Fin numNTT := ⟨c.val - nB, hk.trans_eq hntt_len⟩
      let ea := packNonTTEquiv P S cA1 z
      have hcv : nB + (c.val - nB) = c.val := Nat.add_sub_of_le (Nat.le_of_not_lt hlt)
      have hcf' : c = ⟨cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' + z.val,
          Nat.add_lt_add_left z.isLt _⟩ := Fin.ext (by dsimp only [z]; rw [hB_eq, hcv])
      have hc_eq : cA2 c = Sum.inr ea := by
        rw [hcf']; exact padZeroArcEquiv_apply_ge (packBundleEquiv P cf.eX)
          (packNonTTEquiv P S cA1) z
      obtain ⟨u0, u1, u2, u3, u4⟩ := hciN ⟨c.val - nB, hk⟩
      have hng : nttL[c.val - nB]'hk = (cA1.symm ea.1).val := hntt_get _ hk
      obtain ⟨fa0, fa1, fa2⟩ :=
        ppr_st2_arcRow_of_symm (sh := (laneShape cf.G b).mergeShape P.phase1Map) cV1 cA1 hf_a ea.1
      have hb_inr : (P.phase2 S).b (Sum.inr ea) = (P.phase1 S).b ea.1 :=
        ppr_st2_phase2_b_inr P S ea
      have hntt_le_hp : nttP + (c.val - nB) + 1 ≤ wm' dvHeap := by
        have h1 : c.val - nB + 1 ≤ nA0 :=
          le_trans hk ((List.length_filterMap_le _ _).trans (by simp))
        rw [Nat.add_assoc]
        exact le_trans (Nat.add_le_add_left h1 nttP)
          (le_trans (le_of_eq hco_eq) (le_trans (Nat.le_add_right _ _) hco_hp))
      let cf0 := nttP + nA0 + 2 * nV1 + 2 * nV1 + nA0
      change wm' (cf0 + 5 * (nB + (c.val - nB))) = wm (aTbl + 3 * (nttL[c.val - nB]'hk)) at u0
      change wm' (cf0 + 5 * (nB + (c.val - nB)) + 1) =
        wm (aTbl + 3 * (nttL[c.val - nB]'hk) + 1) at u1
      change wm' (cf0 + 5 * (nB + (c.val - nB)) + 2) =
        wm (aTbl + 3 * (nttL[c.val - nB]'hk) + 2) at u2
      change wm' (cf0 + 5 * (nB + (c.val - nB)) + 3) = nttP + (c.val - nB) at u3
      change wm' (cf0 + 5 * (nB + (c.val - nB)) + 4) = 1 at u4
      rw [hcv] at u0 u1 u2 u3 u4
      rw [hng] at u0 u1 u2
      rw [hc_eq]
      refine ⟨u0.trans fa0, u1.trans fa1, u2.trans (fa2.trans hb_inr.symm), u4, fun _ => ?_⟩
      have u3' : wm' (nttP + nA0 + 2 * nV1 + 2 * nV1 + nA0 + 5 * c.val + 3) =
          nttP + (c.val - nB) := u3
      rw [u3']
      refine ⟨le_trans hhp300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
        hntt_le_hp, fun k => ?_⟩
      have hk0 : k.val = 0 := Nat.lt_one_iff.mp k.isLt
      simp only [canonPhase2Fine, List.getElem_singleton, hk0, Nat.add_zero]
      exact (hntt' ⟨c.val - nB, hk⟩).trans hng

end MemStmtDiag

end Superlinear.CompressionBridge
