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

public import Superlinear.CompressionBridge.CompressionDiagStepHelpersPart1
public import Superlinear.CompressionBridge.CompressionDiagSubstPlanDef

/-!
# Compression-to-Diag `hBuildSubst` Definitions (`§4B.3b.3a`, Defs)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

noncomputable def hBuildSubstPass1Iter : MemStmt :=
  let nI_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))
  let nE_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))
  let nV_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNV))
  let bSE := eLoad (eAdd (eV dvPlanPtr) (eC 3))
  let bEE := eLoad (eAdd (eV dvPlanPtr) (eC 4))
  let szE := eLoad (eAdd (eV dvPlanPtr) (eC 5))
  let aArrE := eLoad (eAdd (eV dvPlanPtr) (eC 8))
  mSeqList
    [ hReadChoiceBitsLE bSE dvValS,
      hForRange dvQ dvQBnd (eC 0) nE_E (mSeqList
        [ hReadChoiceBitsLE bEE dvTmpA,
          hStore (eAdd (eV dvSubstCurOff) (eV dvQ)) (eV dvTmpA),
          hStore (eAdd (eV dvSubstWdArr) (eAdd (eMul (eV dvStageM) nE_E) (eV dvQ)))
            (eAdd (eV dvValS) (eV dvTmpA)) ]),
      hAssign dvS1ValS (eV dvValS),
      hAssign dvS1SPtr (eV dvSubstCurOff),
      hAssign dvS1APtr (eAdd aArrE (eMul (eV dvStageM) nI_E)),
      hS1CheckBoxAdmitted,
      hS1FindDetGI,
      hS1ComputeCntWidth,
      hForRange dvRoundK dvS0Flag (eC 0) nV_E (mSeqList
        [ hAssign dvS1Vert (eV dvRoundK),
          hAssign dvHeap (eV dvSubstLocPtr),
          hS1EmitProg,
          hAssign dvP0 (eAdd (eV dvSubstProgArr)
            (eMul (eC 4) (eAdd (eMul (eV dvStageM) nV_E) (eV dvRoundK)))),
          hStore (eV dvP0) (eAdd (eV dvS1NIn) (eV dvS1NHid)),
          hStore (eAdd (eV dvP0) (eC 1)) (eV dvS1NHid),
          hStore (eAdd (eV dvP0) (eC 2)) (eV dvS1OpsPtr),
          hStore (eAdd (eV dvP0) (eC 3)) (eV dvS1OpsLen),
          hAssign dvSubstLocPtr (eAdd (eV dvSubstLocPtr) szE) ]),
      hAssign dvSubstCurOff (eAdd (eV dvSubstCurOff) nE_E) ]

noncomputable def hBuildSubstPass1 : MemStmt :=
  let numG_E := eLoad (eAdd (eV dvPlanPtr) (eC 1))
  let nE_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))
  let nV_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNV))
  mSeqList
    [ hAssign dvSubstWdArr (eV dvHeap),
      hAssign dvSubstProgArr (eAdd (eV dvHeap) (eMul numG_E nE_E)),
      hAssign dvSubstCurOff (eAdd (eV dvSubstProgArr) (eMul (eC 4) (eMul numG_E nV_E))),
      hAssign dvSubstLocPtr (eAdd (eV dvSubstCurOff) (eMul numG_E nE_E)),
      hForRange dvStageM dvStageN (eC 0) numG_E hBuildSubstPass1Iter,
      hAssign dvHeap (eV dvSubstLocPtr) ]

noncomputable def hBuildSubstInitFG : MemStmt :=
  let numV_E := eLoad (eV dvPlanPtr)
  let numG_E := eLoad (eAdd (eV dvPlanPtr) (eC 1))
  let numND_E := eLoad (eAdd (eV dvPlanPtr) (eC 2))
  let ndPtr_E := eLoad (eAdd (eV dvPlanPtr) (eC 9))
  let supPtr_E := eLoad (eAdd (eV dvPlanPtr) (eC 10))
  let vhPtr_E := eLoad (eAdd (eV dvPlanPtr) (eC 11))
  let nE_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))
  let supCnt_E := eMul numG_E nE_E
  mSeqList
    [ hAssign dvS0Ptr (eV dvHeap),
      hAssign dvS1Ptr (eAdd (eV dvS0Ptr) (eMul (eC 2) numV_E)),
      hAssign dvS2Ptr (eAdd (eV dvS1Ptr) (eMul (eC 2) numV_E)),
      hAssign dvS3Ptr vhPtr_E,
      hForRange dvV dvVBnd (eC 0) numV_E (mSeqList
        [ hAssign dvTmp1 (eAdd (eV dvS3Ptr) (eMul (eC 9) (eV dvV))),
          hStore (eAdd (eV dvS0Ptr) (eMul (eC 2) (eV dvV))) (eLoad (eAdd (eV dvTmp1) (eC 1))),
          hStore (eAdd (eAdd (eV dvS0Ptr) (eMul (eC 2) (eV dvV))) (eC 1)) (eLoad (eV dvTmp1)),
          hStore (eAdd (eV dvS1Ptr) (eMul (eC 2) (eV dvV))) (eLoad (eAdd (eV dvTmp1) (eC 3))),
          hStore (eAdd (eAdd (eV dvS1Ptr) (eMul (eC 2) (eV dvV))) (eC 1))
            (eLoad (eAdd (eV dvTmp1) (eC 2))) ]),
      hAssign dvTmp1 (eLoad (eAdd (eV dvCurFg) (eC 3))),
      hForRange dvI dvIBnd (eC 0) numND_E (mSeqList
        [ hAssign dvTmp2 (eAdd ndPtr_E (eMul (eC 3) (eV dvI))),
          hAssign dvTmp3 (eLoad (eAdd (eV dvTmp2) (eC 2))),
          hStoreTriple (eAdd (eV dvS2Ptr) (eMul (eC 3) (eV dvI)))
            (eLoad (eV dvTmp2)) (eLoad (eAdd (eV dvTmp2) (eC 1)))
            (eLoad (eAdd (eV dvTmp1) (eAdd (eMul (eC 3) (eV dvTmp3)) (eC 2)))) ]),
      hForRange dvI dvIBnd (eC 0) supCnt_E (mSeqList
        [ hAssign dvTmp2 (eAdd supPtr_E (eMul (eC 2) (eV dvI))),
          hStoreTriple (eAdd (eV dvS2Ptr) (eMul (eC 3) (eAdd numND_E (eV dvI))))
            (eLoad (eV dvTmp2)) (eLoad (eAdd (eV dvTmp2) (eC 1)))
            (eLoad (eAdd (eV dvSubstWdArr) (eV dvI))) ]),
      hAssign dvHeap (eAdd (eV dvS2Ptr) (eMul (eC 3) (eAdd numND_E supCnt_E))),
      hAssign dvP2 numV_E,
      hAssign dvTmpD (eAdd numND_E supCnt_E),
      hAssign dvWorkA (eV dvS0Ptr),
      hAssign dvWorkB (eV dvS1Ptr),
      hAssign dvWorkC (eV dvS2Ptr),
      hBuildFGFromLists ]

noncomputable def hBuildSubstDesc (libEqE : HExpr) : MemStmt :=
  let numV_E := eLoad (eV dvPlanPtr)
  let vhPtr_E := eLoad (eAdd (eV dvPlanPtr) (eC 11))
  let nV_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNV))
  let nE_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))
  mSeqList
    [ hAssign dvDescPtr (eV dvHeap),
      hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 7) numV_E)),
      hAssign dvS5Ptr nV_E,
      hAssign dvS3Ptr vhPtr_E,
      hAssign dvWorkF (eLoad (eAdd (eV dvCurFg) (eC 2))),
      hAssign dvWorkG (eLoad (eAdd (eV dvCurFg) (eC 3))),
      hAssign dvWorkH nE_E,
      hForRange dvV dvVBnd (eC 0) numV_E (mSeqList
        [ hAssign dvS0Ptr (eAdd (eV dvDescPtr) (eMul (eC 7) (eV dvV))),
          hAssign dvS1Ptr (eAdd (eV dvS3Ptr) (eMul (eC 9) (eV dvV))),
          hAssign dvS2Ptr (eLoad (eAdd (eV dvWorkD) (eV dvV))),
          hAssign dvAux1 (eLoad (eAdd (eV dvS1Ptr) (eC 4))),
          hAssign dvAux2 (eLoad (eAdd (eV dvS1Ptr) (eC 5))),
          hAssign dvSubstSitePtr (eLoad (eAdd (eV dvS1Ptr) (eC 6))),
          hStore (eV dvS0Ptr) (eV dvS2Ptr),
          hStore (eAdd (eV dvS0Ptr) (eC 1)) (eV dvAux1),
          hStore (eAdd (eV dvS0Ptr) (eC 5)) (eC 1),
          hAssign dvAux0 (eC 0),
          hForRange dvI dvIBnd (eC 0) (eV dvAux2) (mSeqList
            [ hAssign dvTmp1 (eAdd (eV dvSubstSitePtr) (eMul (eC 7) (eV dvI))),
              hAssign dvTmp2 (eLoad (eV dvTmp1)),
              hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
              hAssign dvTmp4 (eLoad (eAdd (eV dvSubstProgArr)
                (eAdd (eMul (eC 4) (eAdd (eMul (eV dvTmp2) (eV dvS5Ptr)) (eV dvTmp3))) (eC 3)))),
              hAssign dvAux0 (eAdd (eV dvAux0) (eAdd (eLoad (eAdd (eV dvTmp1) (eC 2)))
                (eAdd (eLoad (eAdd (eV dvTmp1) (eC 4))) (eV dvTmp4)))) ]),
          hAssign dvNewOpPtr (eV dvHeap),
          hStore (eAdd (eV dvS0Ptr) (eC 3)) (eV dvNewOpPtr),
          hStore (eAdd (eV dvS0Ptr) (eC 4)) (eV dvAux0),
          hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 7) (eV dvAux0))),
          hAssign dvHidSum (eC 0),
          hForRange dvStageM dvStageN (eC 0) (eV dvAux2) (mSeqList
            [ hAssign dvAux3 (eAdd (eV dvSubstSitePtr) (eMul (eC 7) (eV dvStageM))),
              hAssign dvAux4 (eAdd (eAdd (eV dvS2Ptr) (eV dvAux1)) (eV dvHidSum)),
              hAssign dvRoundK (eLoad (eV dvAux3)),
              hAssign dvS0Flag (eLoad (eAdd (eV dvAux3) (eC 1))),
              hAssign dvWorkA (eLoad (eAdd (eV dvAux3) (eC 3))),
              hAssign dvWorkB (eLoad (eAdd (eV dvAux3) (eC 5))),
              hAssign dvSubstCurOff (eLoad (eAdd (eV dvAux3) (eC 6))),
              hForRange dvI dvIBnd (eC 0) (eLoad (eAdd (eV dvAux3) (eC 2))) (mSeqList
                [ hAssign dvTmp1 (eAdd (eV dvWorkA) (eMul (eC 3) (eV dvI))),
                  hAssign dvTmp5 (eAdd (eV dvAux4) (eLoad (eV dvTmp1))),
                  hAssign dvTmp6 (eAdd (eV dvS2Ptr) (eLoad (eAdd (eV dvTmp1) (eC 1)))),
                  hAssign dvTmp7 (eLoad (eAdd (eV dvTmp1) (eC 2))),
                  hEmitEqBlockOp libEqE ]),
              hForRange dvI dvIBnd (eC 0) (eLoad (eAdd (eV dvAux3) (eC 4))) (mSeqList
                [ hAssign dvTmp1 (eAdd (eV dvWorkB) (eMul (eC 3) (eV dvI))),
                  hAssign dvTmp2 (eLoad (eV dvTmp1)),
                  hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
                  hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))),
                  hAssign dvTmp7 (eLoad (eAdd (eV dvSubstWdArr)
                    (eAdd (eMul (eV dvRoundK) (eV dvWorkH)) (eV dvTmp2)))),
                  hAssign dvTmp5 (eAdd (eV dvAux4) (eV dvSubstCurOff)),
                  hAssign dvTmp6 (eLoad (eAdd (eV dvWorkE)
                    (eAdd (eMul (eC 2) (eV dvTmp3)) (eV dvTmp4)))),
                  hAssign dvSubstCurOff (eAdd (eV dvSubstCurOff) (eV dvTmp7)),
                  hEmitEqBlockOp libEqE ]),
              hAssign dvTmp1 (eAdd (eV dvSubstProgArr)
                (eMul (eC 4) (eAdd (eMul (eV dvRoundK) (eV dvS5Ptr)) (eV dvS0Flag)))),
              hAssign dvOpPtr (eLoad (eAdd (eV dvTmp1) (eC 2))),
              hAssign dvOpCnt (eLoad (eAdd (eV dvTmp1) (eC 3))),
              hAssign dvWireOff (eV dvAux4),
              hAssign dvHidSum (eAdd (eV dvHidSum) (eLoad (eV dvTmp1))),
              hCloneOpsRange ]),
          hStore (eAdd (eV dvS0Ptr) (eC 2)) (eV dvHidSum),
          hAssign dvAux3 (eAdd (eV dvWorkF) (eMul (eC 5) (eV dvV))),
          hAssign dvAux4 (eLoad (eV dvAux3)),
          hAssign dvRoundK (eLoad (eAdd (eV dvAux3) (eC 1))),
          hAssign dvWorkA (eLoad (eAdd (eV dvAux3) (eC 3))),
          hAssign dvWorkB (eLoad (eAdd (eV dvAux3) (eC 4))),
          hAssign dvSubstCopLen (eAdd (eV dvAux4) (eV dvRoundK)),
          hAssign dvWorkC (eV dvHeap),
          hAssign dvSubstLocPtr (eAdd (eV dvWorkC) (eC 3)),
          hStore (eAdd (eV dvS0Ptr) (eC 6)) (eV dvWorkC),
          hStoreTriple (eV dvWorkC) (eV dvV) (eV dvSubstLocPtr) (eV dvSubstCopLen),
          hAssign dvHeap (eAdd (eV dvSubstLocPtr) (eMul (eC 3) (eV dvSubstCopLen))),
          hForRange dvI dvIBnd (eC 0) (eV dvAux4) (mSeqList
            [ hAssign dvTmp1 (eLoad (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvI)))),
              hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvI))) (eC 1))),
              hAssign dvTmp3 (eLoad (eAdd (eV dvWorkG) (eAdd (eMul (eC 3) (eV dvTmp1)) (eC 2)))),
              hAssign dvTmp4 (eAdd (eLoad (eAdd (eV dvS1Ptr) (eC 7))) (eMul (eC 2) (eV dvI))),
              hAssign dvTmp5 (eLoad (eAdd (eV dvTmp4) (eC 1))),
              hIfZero (eLoad (eV dvTmp4))
                (hAssign dvTmp6 (eLoad (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp5)))))
                (hAssign dvTmp6 (eAdd (eV dvS2Ptr) (eV dvTmp5))),
              hStoreTriple (eAdd (eV dvSubstLocPtr) (eMul (eC 3) (eV dvI)))
                (eV dvTmp2) (eV dvTmp6) (eV dvTmp3) ]),
          hForRange dvI dvIBnd (eC 0) (eV dvRoundK) (mSeqList
            [ hAssign dvTmp1 (eLoad (eAdd (eV dvWorkB) (eMul (eC 2) (eV dvI)))),
              hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvWorkB) (eMul (eC 2) (eV dvI))) (eC 1))),
              hAssign dvTmp3 (eLoad (eAdd (eV dvWorkG) (eAdd (eMul (eC 3) (eV dvTmp1)) (eC 2)))),
              hAssign dvTmp4 (eAdd (eLoad (eAdd (eV dvS1Ptr) (eC 8))) (eMul (eC 2) (eV dvI))),
              hAssign dvTmp5 (eLoad (eAdd (eV dvTmp4) (eC 1))),
              hIfZero (eLoad (eV dvTmp4))
                (hAssign dvTmp6 (eLoad (eAdd (eV dvWorkE) (eAdd (eMul (eC 2) (eV dvTmp5)) (eC 1)))))
                (hAssign dvTmp6 (eAdd (eV dvS2Ptr) (eV dvTmp5))),
              hStoreTriple (eAdd (eV dvSubstLocPtr) (eMul (eC 3) (eAdd (eV dvAux4) (eV dvI))))
                (eV dvTmp2) (eV dvTmp6) (eV dvTmp3) ]) ]) ]

noncomputable def hBuildSubstPass2 (libEqE : HExpr) : MemStmt :=
  mSeqList
    [ hBuildSubstInitFG,
      hBuildSubstDesc libEqE,
      hAssign dvP0 (eV dvCurOpsPtr),
      hAssign dvP1 (eV dvDescPtr),
      hAssign dvP2 (eLoad (eV dvPlanPtr)),
      hAllocAndRunExecFlatStep libEqE,
      hAssign dvCurFg (eV dvTmpFg) ]

noncomputable def hBuildSubst (libEqE : HExpr) : MemStmt :=
  mSeqList [hBuildSubstPass1, hBuildSubstPass2 libEqE]

private def sdVarsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 300)
  | .bin _ e1 e2 => sdVarsInB e1 && sdVarsInB e2
  | .load e => sdVarsInB e
  | .descr e => sdVarsInB e

private lemma sd_vi {w : ℕ} (h300 : 300 ≤ 2 ^ w) :
    ∀ {e : HExpr}, sdVarsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [sdVarsInB, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h300⟩
  | .bin _ _ _, h => by
    simp only [sdVarsInB, Bool.and_eq_true] at h
    exact ⟨sd_vi h300 h.1, sd_vi h300 h.2⟩
  | .load e, h => sd_vi (e := e) h300 h
  | .descr e, h => sd_vi (e := e) h300 h

private lemma sd_assign_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {dst : ℕ} {e : HExpr} (hd : dst < 300) (hsp : e.depth ≤ 32) (hv : sdVarsInB e = true) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (lt_of_lt_of_le hd h300) h32 hsp (sd_vi h300 hv)

private lemma sd_store_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {a v : HExpr} (h1 : a.depth ≤ 32) (h2 : 1 + v.depth ≤ 32)
    (hva : sdVarsInB a = true) (hvv : sdVarsInB v = true) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w a v h32 h1 h2 (sd_vi h300 hva) (sd_vi h300 hvv)

private lemma sd_triple_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {p v0 v1 v2 : HExpr} (hp : p.depth ≤ 30) (h0 : v0.depth ≤ 31)
    (h1 : v1.depth ≤ 31) (h2 : v2.depth ≤ 31)
    (vp : sdVarsInB p = true) (v0' : sdVarsInB v0 = true)
    (v1' : sdVarsInB v1 = true) (v2' : sdVarsInB v2 = true) :
    (hStoreTriple p v0 v1 v2).AllSlotsLt (2 ^ w) :=
  hStoreTriple_allSlotsLt w p v0 v1 v2 h32 hp h0 h1 h2
    (sd_vi h300 vp) (sd_vi h300 v0') (sd_vi h300 v1') (sd_vi h300 v2')

private lemma sd_for_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {idx bnd : ℕ} {lo hi : HExpr} {body : MemStmt}
    (hi1 : 32 ≤ idx ∧ idx < 300) (hb : bnd < 300)
    (dlo : lo.depth ≤ 32) (dhi : hi.depth ≤ 32)
    (vlo : sdVarsInB lo = true) (vhi : sdVarsInB hi = true)
    (hB : body.AllSlotsLt (2 ^ w)) :
    (hForRange idx bnd lo hi body).AllSlotsLt (2 ^ w) :=
  hForRange_allSlotsLt w idx bnd lo hi body h32 ⟨hi1.1, lt_of_lt_of_le hi1.2 h300⟩
    (lt_of_lt_of_le hb h300) dlo dhi (sd_vi h300 vlo) (sd_vi h300 vhi) hB

private lemma sd_if_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {e : HExpr} {s1 s2 : MemStmt} (de : e.depth ≤ 32) (ve : sdVarsInB e = true)
    (h1 : s1.AllSlotsLt (2 ^ w)) (h2 : s2.AllSlotsLt (2 ^ w)) :
    (hIfZero e s1 s2).AllSlotsLt (2 ^ w) :=
  hIfZero_allSlotsLt w e s1 s2 h32 de (sd_vi h300 ve) h1 h2

private lemma sd_rc_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {e : HExpr} {dst : ℕ} (hd : 32 ≤ dst ∧ dst < 300)
    (de : e.depth ≤ 30) (ve : sdVarsInB e = true) :
    (hReadChoiceBitsLE e dst).AllSlotsLt (2 ^ w) :=
  hReadChoiceBitsLE_allSlotsLt w e dst h32 (by omega) ⟨hd.1, lt_of_lt_of_le hd.2 h300⟩
    de (sd_vi h300 ve)

private lemma sd_seq_slt {B : ℕ} {s1 s2 : MemStmt}
    (h1 : s1.AllSlotsLt B) (h2 : s2.AllSlotsLt B) : (MemStmt.seq s1 s2).AllSlotsLt B :=
  ⟨h1, h2⟩

private lemma sd_assign_mc {Bnd K dst : ℕ} {e : HExpr} (hK : K < Bnd) (he : e.maxConst ≤ K) :
    (hAssign dst e).maxConst < Bnd := by
  rw [hAssign_maxConst]; exact lt_of_le_of_lt he hK

private lemma sd_store_mc {Bnd K : ℕ} {a v : HExpr} (hK : K < Bnd)
    (ha : a.maxConst ≤ K) (hv : v.maxConst ≤ K) : (hStore a v).maxConst < Bnd := by
  rw [hStore_maxConst]; exact max_lt (lt_of_le_of_lt ha hK) (lt_of_le_of_lt hv hK)

private lemma sd_triple_mc {Bnd K : ℕ} {p v0 v1 v2 : HExpr} (h2 : 2 < Bnd) (hK : K < Bnd)
    (hp : p.maxConst ≤ K) (h0 : v0.maxConst ≤ K) (h1 : v1.maxConst ≤ K)
    (h2v : v2.maxConst ≤ K) : (hStoreTriple p v0 v1 v2).maxConst < Bnd :=
  hStoreTriple_maxConst h2 (lt_of_le_of_lt hp hK) (lt_of_le_of_lt h0 hK)
    (lt_of_le_of_lt h1 hK) (lt_of_le_of_lt h2v hK)

private lemma sd_for_mc {Bnd K idx bnd : ℕ} {lo hi : HExpr} {body : MemStmt}
    (h1 : 1 < Bnd) (hK : K < Bnd) (hlo : lo.maxConst ≤ K) (hhi : hi.maxConst ≤ K)
    (hB : body.maxConst < Bnd) : (hForRange idx bnd lo hi body).maxConst < Bnd := by
  rw [hForRange_maxConst]
  exact max_lt (lt_of_le_of_lt hlo hK) (max_lt (lt_of_le_of_lt hhi hK) (max_lt h1 hB))

private lemma sd_if_mc {Bnd K : ℕ} {e : HExpr} {s1 s2 : MemStmt} (hK : K < Bnd)
    (he : e.maxConst ≤ K) (h1 : s1.maxConst < Bnd) (h2 : s2.maxConst < Bnd) :
    (hIfZero e s1 s2).maxConst < Bnd := by
  rw [hIfZero_maxConst]; exact max_lt (lt_of_le_of_lt he hK) (max_lt h1 h2)

private lemma sd_seq_mc {Bnd : ℕ} {s1 s2 : MemStmt}
    (h1 : s1.maxConst < Bnd) (h2 : s2.maxConst < Bnd) : (MemStmt.seq s1 s2).maxConst < Bnd :=
  max_lt h1 h2

private lemma sd_rc_mc {Bnd K dst : ℕ} {e : HExpr} (hK : K < Bnd)
    (he : max 2 e.maxConst ≤ K) : (hReadChoiceBitsLE e dst).maxConst < Bnd :=
  (hReadChoiceBitsLE_maxConst e dst).trans_lt (lt_of_le_of_lt he hK)

lemma hBuildSubstPass1Iter_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) :
    hBuildSubstPass1Iter.AllSlotsLt (2 ^ w) := by
  have h200 : 200 ≤ 2 ^ w := by omega
  have hC := hS1CheckBoxAdmitted_allSlotsLt w h32 h200
  have hG := hS1FindDetGI_allSlotsLt w h32 h200
  have hW := hS1ComputeCntWidth_allSlotsLt w h32 h200
  have hE := hS1EmitProg_allSlotsLt w h32 h200
  dsimp only [hBuildSubstPass1Iter, mSeqList]
  repeat' first
    | with_reducible apply sd_seq_slt
    | (with_reducible apply sd_assign_slt h32 h300) <;> decide
    | (with_reducible apply sd_store_slt h32 h300) <;> decide
    | (with_reducible apply sd_rc_slt h32 h300) <;> decide
    | (with_reducible apply sd_for_slt h32 h300); decide; decide; decide; decide; decide; decide
    | with_reducible exact hC
    | with_reducible exact hG
    | with_reducible exact hW
    | with_reducible exact hE

lemma hBuildSubstPass1Iter_maxConst {Bnd : ℕ} (h60 : 60 < Bnd)
    (hs1 : s1HdrSize < Bnd) : hBuildSubstPass1Iter.maxConst < Bnd := by
  have h1 : 1 < Bnd := by omega
  have h14 : 14 < Bnd := by omega
  have hC := hS1CheckBoxAdmitted_maxConst (by omega) hs1
  have hG := hS1FindDetGI_maxConst (Bnd := Bnd) (by omega)
  have hW := hS1ComputeCntWidth_maxConst (Bnd := Bnd) (by omega)
  have hE := hS1EmitProg_maxConst h60
  dsimp only [hBuildSubstPass1Iter, mSeqList]
  repeat' first
    | with_reducible apply sd_seq_mc
    | (with_reducible apply sd_assign_mc h14); decide
    | (with_reducible apply sd_store_mc h14) <;> decide
    | (with_reducible apply sd_rc_mc h14); decide
    | (with_reducible apply sd_for_mc h1 h14); decide; decide
    | with_reducible exact hC
    | with_reducible exact hG
    | with_reducible exact hW
    | with_reducible exact hE

lemma hBuildSubstPass1_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) :
    hBuildSubstPass1.AllSlotsLt (2 ^ w) := by
  have hI := hBuildSubstPass1Iter_allSlotsLt w h32 h300
  dsimp only [hBuildSubstPass1, mSeqList]
  repeat' first
    | with_reducible apply sd_seq_slt
    | (with_reducible apply sd_assign_slt h32 h300) <;> decide
    | (with_reducible apply sd_for_slt h32 h300); decide; decide; decide; decide; decide; decide
    | with_reducible exact hI

lemma hBuildSubstPass1_maxConst {Bnd : ℕ} (h60 : 60 < Bnd)
    (hs1 : s1HdrSize < Bnd) : hBuildSubstPass1.maxConst < Bnd := by
  have h1 : 1 < Bnd := by omega
  have h14 : 14 < Bnd := by omega
  have hI := hBuildSubstPass1Iter_maxConst h60 hs1
  dsimp only [hBuildSubstPass1, mSeqList]
  repeat' first
    | with_reducible apply sd_seq_mc
    | (with_reducible apply sd_assign_mc h14); decide
    | (with_reducible apply sd_for_mc h1 h14); decide; decide
    | with_reducible exact hI

lemma hBuildSubstInitFG_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) :
    hBuildSubstInitFG.AllSlotsLt (2 ^ w) := by
  have hFG := hBuildFGFromLists_allSlotsLt w h32 (by omega)
  dsimp only [hBuildSubstInitFG, mSeqList]
  repeat' first
    | with_reducible apply sd_seq_slt
    | (with_reducible apply sd_assign_slt h32 h300) <;> decide
    | (with_reducible apply sd_store_slt h32 h300) <;> decide
    | (with_reducible apply sd_triple_slt h32 h300) <;> decide
    | (with_reducible apply sd_for_slt h32 h300); decide; decide; decide; decide; decide; decide
    | with_reducible exact hFG

lemma hBuildSubstInitFG_maxConst {Bnd : ℕ} (h15 : 15 ≤ Bnd)
    (_hs1 : s1HdrSize < Bnd) : hBuildSubstInitFG.maxConst < Bnd := by
  have h1 : 1 < Bnd := by omega
  have h2 : 2 < Bnd := by omega
  have h14 : 14 < Bnd := by omega
  have hFG := hBuildFGFromLists_maxConst (Bnd := Bnd) (by omega)
  dsimp only [hBuildSubstInitFG, mSeqList]
  repeat' first
    | with_reducible apply sd_seq_mc
    | (with_reducible apply sd_assign_mc h14); decide
    | (with_reducible apply sd_store_mc h14) <;> decide
    | (with_reducible apply sd_triple_mc h2 h14) <;> decide
    | (with_reducible apply sd_for_mc h1 h14); decide; decide
    | with_reducible exact hFG

lemma hBuildSubstDesc_allSlotsLt (w : ℕ) (libEqE : HExpr) (h32 : 32 ≤ 2 ^ w)
    (h300 : 300 ≤ 2 ^ w) (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w)) :
    (hBuildSubstDesc libEqE).AllSlotsLt (2 ^ w) := by
  have heq := hEmitEqBlockOp_allSlotsLt w libEqE h32 (by omega) hdEq hvEq
  have hcl := hCloneOpsRange_allSlotsLt w h32 (by omega)
  dsimp only [hBuildSubstDesc, mSeqList]
  repeat' first
    | with_reducible apply sd_seq_slt
    | (with_reducible apply sd_assign_slt h32 h300) <;> decide
    | (with_reducible apply sd_store_slt h32 h300) <;> decide
    | (with_reducible apply sd_triple_slt h32 h300) <;> decide
    | (with_reducible apply sd_for_slt h32 h300); decide; decide; decide; decide; decide; decide
    | (with_reducible apply sd_if_slt h32 h300); decide; decide
    | with_reducible exact heq
    | with_reducible exact hcl

lemma hBuildSubstDesc_maxConst {Bnd : ℕ} {libEqE : HExpr} (h15 : 15 ≤ Bnd)
    (_hs1 : s1HdrSize < Bnd) (hl : libEqE.maxConst < Bnd) :
    (hBuildSubstDesc libEqE).maxConst < Bnd := by
  have h1 : 1 < Bnd := by omega
  have h2 : 2 < Bnd := by omega
  have h14 : 14 < Bnd := by omega
  have heq := hEmitEqBlockOp_maxConst libEqE (by omega) hl
  have hcl := hCloneOpsRange_maxConst (Bnd := Bnd) (by omega)
  dsimp only [hBuildSubstDesc, mSeqList]
  repeat' first
    | with_reducible apply sd_seq_mc
    | (with_reducible apply sd_assign_mc h14); decide
    | (with_reducible apply sd_store_mc h14) <;> decide
    | (with_reducible apply sd_triple_mc h2 h14) <;> decide
    | (with_reducible apply sd_for_mc h1 h14); decide; decide
    | (with_reducible apply sd_if_mc h14); decide
    | with_reducible exact heq
    | with_reducible exact hcl

lemma hBuildSubst_allSlotsLt (w : ℕ) (libEqE : HExpr) (h32 : 32 ≤ 2 ^ w)
    (h300 : 300 ≤ 2 ^ w) (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w)) :
    (hBuildSubst libEqE).AllSlotsLt (2 ^ w) := by
  dsimp only [hBuildSubst, hBuildSubstPass2, mSeqList]
  refine sd_seq_slt (hBuildSubstPass1_allSlotsLt w h32 h300) ?_
  refine sd_seq_slt (hBuildSubstInitFG_allSlotsLt w h32 h300) ?_
  refine sd_seq_slt (hBuildSubstDesc_allSlotsLt w libEqE h32 h300 hdEq hvEq) ?_
  refine sd_seq_slt (sd_assign_slt h32 h300 (by decide) (by decide) (by decide)) ?_
  refine sd_seq_slt (sd_assign_slt h32 h300 (by decide) (by decide) (by decide)) ?_
  refine sd_seq_slt (sd_assign_slt h32 h300 (by decide) (by decide) (by decide)) ?_
  refine sd_seq_slt (hAllocAndRunExecFlatStep_allSlotsLt w libEqE h32 (by omega) hdEq hvEq) ?_
  exact sd_assign_slt h32 h300 (by decide) (by decide) (by decide)

lemma hBuildSubst_maxConst {Bnd : ℕ} {libEqE : HExpr} (h60 : 60 < Bnd)
    (hs1 : s1HdrSize < Bnd) (hl : libEqE.maxConst < Bnd) :
    (hBuildSubst libEqE).maxConst < Bnd := by
  have h14 : 14 < Bnd := by omega
  dsimp only [hBuildSubst, hBuildSubstPass2, mSeqList]
  refine sd_seq_mc (hBuildSubstPass1_maxConst h60 hs1) ?_
  refine sd_seq_mc (hBuildSubstInitFG_maxConst (by omega) hs1) ?_
  refine sd_seq_mc (hBuildSubstDesc_maxConst (by omega) hs1 hl) ?_
  refine sd_seq_mc (sd_assign_mc h14 (by decide)) ?_
  refine sd_seq_mc (sd_assign_mc h14 (by decide)) ?_
  refine sd_seq_mc (sd_assign_mc h14 (by decide)) ?_
  refine sd_seq_mc (hAllocAndRunExecFlatStep_maxConst (by omega) hl) ?_
  exact sd_assign_mc h14 (by decide)

lemma evalMemStmt_whileLt_forRange_sum_om {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w) (_hne : idxVar ≠ boundVar)
    (sBody : MemStmt) (stepCost : ℕ → ℕ) (hi lo : ℕ) (_hle_lh : lo ≤ hi)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ n wm₁ wm₂, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) → Inv n wm₁ → Inv n wm₂)
    (hInv_lo : ∀ n wm, Inv n wm → wm boundVar = hi ∧ wm idxVar = hi - n ∧
      (0 < n → wm idxVar < hi))
    (hhi_w : hi < 2 ^ w)
    (hStep : ∀ n wm om rem, 0 < n → n ≤ hi - lo → Inv n wm → (∀ a, wm a < 2 ^ w) →
      stepCost (hi - n) ≤ rem →
      ∃ wm1 rem1,
        evalMemStmt w R A u Dc sBody wm om rem = some (wm1, om, rem1) ∧
        rem - stepCost (hi - n) ≤ rem1 ∧
        wm1 idxVar = wm idxVar ∧ wm1 boundVar = wm boundVar ∧
        Inv (n - 1) (Function.update wm1 idxVar (wm idxVar + 1))) :
    ∀ (n : ℕ) (_hn : n ≤ hi - lo) (wm om : ℕ → ℕ) (rem : ℕ),
      Inv n wm → (∀ a, wm a < 2 ^ w) →
      (∑ k : Fin n, (stepCost (hi - n + k.val) + 174)) + 36 ≤ rem →
      ∃ wm' rem',
        evalMemStmt w R A u Dc (.whileLt idxVar boundVar
          (.seq sBody (hAssign idxVar (.bin .add (.var idxVar) (.const 1))))) wm om rem =
          some (wm', om, rem') ∧
        rem - ((∑ k : Fin n, (stepCost (hi - n + k.val) + 174)) + 36) ≤ rem' ∧
        Inv 0 wm' := by
  intro n
  induction n with
  | zero =>
    intro _ wm om rem hI _ hrem
    obtain ⟨hb, hi0, _⟩ := hInv_lo 0 wm hI
    rw [evalMemStmt, dif_neg (by omega), if_neg (by omega)]
    exact ⟨wm, rem - 36, rfl, by omega, hI⟩
  | succ n ih =>
    intro hn wm om rem hI hwm hrem
    obtain ⟨hb, _, hlt_hi⟩ := hInv_lo (n + 1) wm hI
    have hlt : wm idxVar < wm boundVar := by rw [hb]; exact hlt_hi (Nat.succ_pos n)
    have hidx1_lt : wm idxVar + 1 < 2 ^ w := by rw [hb] at hlt; omega
    have hsum_rec :
        (∑ k : Fin (n + 1), (stepCost (hi - (n + 1) + k.val) + 174)) =
          (stepCost (hi - (n + 1)) + 174) +
            (∑ k : Fin n, (stepCost (hi - n + k.val) + 174)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show hi - (n + 1) + (k.val + 1) = hi - n + k.val by omega]
    obtain ⟨wm1, rem1, hev1, hrem1, hi1, _, hInext⟩ :=
      hStep (n + 1) wm om (rem - 36) (Nat.succ_pos n) hn hI hwm (by omega)
    have hwm1_lt :=
      (evalMemStmt_props w R A u Dc hw (rem - 36) sBody wm om wm1 om rem1 hev1 hwm).2
    have heinc : evalHExpr w R A Dc wm1 (.bin .add (.var idxVar) (.const 1)) =
        some (wm idxVar + 1) := by
      have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
      simp [evalHExpr, hi1, evalMemBinOp, ramWordMask, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt hidx1_lt]
    obtain ⟨wm2, rem2, hev2, hrem2, hval2, hfr2⟩ :=
      evalMemStmt_hAssign (R := R) (A := A) (u := u) (Dc := Dc)
        (dst := idxVar) (e := .bin .add (.var idxVar) (.const 1))
        (om := om) (rem := rem1) hw (by simp [HExpr.depth]) ⟨hidx, trivial⟩ hwm1_lt
        ⟨trivial, trivial⟩ heinc (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem2
    have hI2 : Inv n wm2 := by
      refine hInv_frame n (Function.update wm1 idxVar (wm idxVar + 1)) wm2 (fun a ha => ?_) hInext
      by_cases hia : a = idxVar
      · subst hia; rw [Function.update_self, hval2]
      · rw [Function.update_of_ne hia, hfr2 a ha hia]
    have hwm2_lt :=
      (evalMemStmt_props w R A u Dc hw rem1 _ wm1 om wm2 om rem2 hev2 hwm1_lt).2
    have hseq := hMemStmt_seq_eq hw hwm hev1 hev2
    have hrem2_le : rem2 ≤ rem - 36 :=
      (evalMemStmt_props w R A u Dc hw (rem - 36) _ wm om wm2 om rem2 hseq hwm).1
    obtain ⟨wm', rem', hevRec, hremRec, hIF⟩ :=
      ih (Nat.le_of_succ_le hn) wm2 om (rem2 - 30) hI2 hwm2_lt (by omega)
    rw [evalMemStmt, dif_neg (by omega), if_pos hlt, hseq]
    dsimp only
    rw [dif_neg (by omega), hevRec]
    exact ⟨wm', rem', rfl, by omega, hIF⟩

lemma evalMemStmt_hForRange_run_sum_om {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w)
    (_hbnd : 32 ≤ boundVar ∧ boundVar < 2 ^ w) (hne : idxVar ≠ boundVar)
    (loE hiE : HExpr) (sBody : MemStmt) (stepCost : ℕ → ℕ)
    (hlo_d : loE.depth ≤ 32) (hhi_d : hiE.depth ≤ 32)
    (hlo_v : loE.VarsIn 32 (2 ^ w)) (hhi_v : hiE.VarsIn 32 (2 ^ w))
    (wm om : ℕ → ℕ) (rem lo hi : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hlo_l : loE.LoadsGe 32 w R A Dc wm) (hlo_ev : evalHExpr w R A Dc wm loE = some lo)
    (hhi_ev1 : ∀ wm1, (∀ a, 32 ≤ a → a ≠ idxVar → wm1 a = wm a) →
      hiE.LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 hiE = some hi)
    (hle_lh : lo ≤ hi) (hhi_w : hi < 2 ^ w)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ n wm₁ wm₂, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) → Inv n wm₁ → Inv n wm₂)
    (hInv_init : ∀ wm2, (∀ a, 32 ≤ a → wm2 a =
        Function.update (Function.update wm idxVar lo) boundVar hi a) →
      Inv (hi - lo) wm2)
    (hInv_lo : ∀ n wm', Inv n wm' → wm' boundVar = hi ∧ wm' idxVar = hi - n ∧
      (0 < n → wm' idxVar < hi))
    (hStep : ∀ n wm' om' rem', 0 < n → n ≤ hi - lo → Inv n wm' → (∀ a, wm' a < 2 ^ w) →
      stepCost (hi - n) ≤ rem' →
      ∃ wm1 rem1,
        evalMemStmt w R A u Dc sBody wm' om' rem' = some (wm1, om', rem1) ∧
        rem' - stepCost (hi - n) ≤ rem1 ∧
        wm1 idxVar = wm' idxVar ∧ wm1 boundVar = wm' boundVar ∧
        Inv (n - 1) (Function.update wm1 idxVar (wm' idxVar + 1)))
    (hrem : (hExprCost w loE + 24) + (hExprCost w hiE + 24) +
      ((∑ k : Fin (hi - lo), (stepCost (lo + k.val) + 174)) + 36) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange idxVar boundVar loE hiE sBody) wm om rem =
        some (wm', om, rem') ∧
      rem - ((hExprCost w loE + 24) + (hExprCost w hiE + 24) +
        ((∑ k : Fin (hi - lo), (stepCost (lo + k.val) + 174)) + 36)) ≤ rem' ∧
      Inv 0 wm' := by
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (R := R) (A := A) (u := u) (Dc := Dc)
      (dst := idxVar) (e := loE) (om := om) (rem := rem)
      hw hlo_d hlo_v hwm hlo_l hlo_ev (by omega)
  have hwm1_lt :=
    (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
  obtain ⟨hhi_l, hhi_ev⟩ := hhi_ev1 wm1 hfr1
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hAssign (R := R) (A := A) (u := u) (Dc := Dc)
      (dst := boundVar) (e := hiE) (om := om) (rem := rem1)
      hw hhi_d hhi_v hwm1_lt hhi_l hhi_ev (by omega)
  have hwm2_lt :=
    (evalMemStmt_props w R A u Dc hw rem1 _ wm1 om wm2 om rem2 hev2 hwm1_lt).2
  have hI2 : Inv (hi - lo) wm2 := hInv_init wm2 fun a ha => by
    by_cases hab : a = boundVar
    · subst hab; rw [Function.update_self, hv2]
    · by_cases hai : a = idxVar
      · rw [hai, Function.update_of_ne hne, Function.update_self,
          hfr2 idxVar hidx.1 hne, hv1]
      · rw [Function.update_of_ne hab, Function.update_of_ne hai, hfr2 a ha hab, hfr1 a ha hai]
  have hsum_eq :
      ∑ k : Fin (hi - lo), (stepCost (hi - (hi - lo) + k.val) + 174) =
        ∑ k : Fin (hi - lo), (stepCost (lo + k.val) + 174) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show hi - (hi - lo) = lo by omega]
  obtain ⟨wm', rem', hevW, hremW, hIF⟩ :=
    evalMemStmt_whileLt_forRange_sum_om hw idxVar boundVar hidx hne sBody stepCost hi lo hle_lh
      Inv hInv_frame hInv_lo hhi_w hStep (hi - lo) le_rfl wm2 om rem2 hI2 hwm2_lt (by omega)
  exact ⟨wm', rem', hMemStmt_seq_eq hw hwm hev1 (hMemStmt_seq_eq hw hwm1_lt hev2 hevW),
    by omega, hIF⟩

lemma evalMemStmt_hForRange_run_om {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w)
    (hbnd : 32 ≤ boundVar ∧ boundVar < 2 ^ w) (hne : idxVar ≠ boundVar)
    (loE hiE : HExpr) (sBody : MemStmt) (stepCost : ℕ)
    (hlo_d : loE.depth ≤ 32) (hhi_d : hiE.depth ≤ 32)
    (hlo_v : loE.VarsIn 32 (2 ^ w)) (hhi_v : hiE.VarsIn 32 (2 ^ w))
    (wm om : ℕ → ℕ) (rem lo hi : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hlo_l : loE.LoadsGe 32 w R A Dc wm) (hlo_ev : evalHExpr w R A Dc wm loE = some lo)
    (hhi_ev1 : ∀ wm1, (∀ a, 32 ≤ a → a ≠ idxVar → wm1 a = wm a) →
      hiE.LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 hiE = some hi)
    (hle_lh : lo ≤ hi) (hhi_w : hi < 2 ^ w)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ n wm₁ wm₂, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) → Inv n wm₁ → Inv n wm₂)
    (hInv_init : ∀ wm2, (∀ a, 32 ≤ a → wm2 a =
        Function.update (Function.update wm idxVar lo) boundVar hi a) →
      Inv (hi - lo) wm2)
    (hInv_lo : ∀ n wm', Inv n wm' → wm' boundVar = hi ∧ wm' idxVar = hi - n ∧
      (0 < n → wm' idxVar < hi))
    (hStep : ∀ n wm' om' rem', 0 < n → Inv n wm' → (∀ a, wm' a < 2 ^ w) → stepCost ≤ rem' →
      ∃ wm1 rem1,
        evalMemStmt w R A u Dc sBody wm' om' rem' = some (wm1, om', rem1) ∧
        rem' - stepCost ≤ rem1 ∧
        wm1 idxVar = wm' idxVar ∧ wm1 boundVar = wm' boundVar ∧
        Inv (n - 1) (Function.update wm1 idxVar (wm' idxVar + 1)))
    (hrem : (hExprCost w loE + 24) + (hExprCost w hiE + 24) +
      ((hi - lo) * (stepCost + 174) + 36) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange idxVar boundVar loE hiE sBody) wm om rem =
        some (wm', om, rem') ∧
      rem - ((hExprCost w loE + 24) + (hExprCost w hiE + 24) +
        ((hi - lo) * (stepCost + 174) + 36)) ≤ rem' ∧
      Inv 0 wm' := by
  have hsum : ∑ _ : Fin (hi - lo), (stepCost + 174) = (hi - lo) * (stepCost + 174) := by
    simp
  rw [← hsum] at hrem ⊢
  exact evalMemStmt_hForRange_run_sum_om hw idxVar boundVar hidx hbnd hne loE hiE sBody
    (fun _ => stepCost) hlo_d hhi_d hlo_v hhi_v wm om rem lo hi hwm hlo_l hlo_ev hhi_ev1
    hle_lh hhi_w Inv hInv_frame hInv_init hInv_lo
    (fun n wm' om' rem' hn _ => hStep n wm' om' rem' hn) hrem

lemma subst_sum_sites_length {sh : FGShape} {Γ : Type} [Fintype Γ]
    {N : WireNetworkSpec} {numV : ℕ} (cV : Fin numV ≃ sh.Pos)
    (site : (Σ _ : Γ, N.V) → sh.Pos)
    (sites : ∀ p, List {v : Σ _ : Γ, N.V // site v = p})
    (sites_nd : ∀ p, (sites p).Nodup) (sites_mem : ∀ p v, v ∈ sites p) :
    ∑ wIdx : Fin numV, (sites (cV wIdx)).length = Fintype.card Γ * Fintype.card N.V := by
  classical
  have hcard : ∀ p, (sites p).length = Fintype.card {v : Σ _ : Γ, N.V // site v = p} :=
    fun p => by
      rw [← List.toFinset_card_of_nodup (sites_nd p), ← Finset.card_univ]
      congr 1; ext v; simp [sites_mem p v]
  simp_rw [hcard]
  have heq : (∑ wIdx : Fin numV, Fintype.card {v : Σ _ : Γ, N.V // site v = cV wIdx}) =
      ∑ p : sh.Pos, Fintype.card {v : Σ _ : Γ, N.V // site v = p} :=
    Equiv.sum_comp cV (fun p => Fintype.card {v : Σ _ : Γ, N.V // site v = p})
  rw [heq]
  have hsigma : (Σ p : sh.Pos, {v : Σ _ : Γ, N.V // site v = p}) ≃ Σ _ : Γ, N.V :=
    Equiv.sigmaFiberEquiv site
  rw [← Fintype.card_sigma, Fintype.card_congr hsigma, Fintype.card_sigma, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

noncomputable def buildSubstPass1IterCost {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    (bBitsS bBitsE w : ℕ) : ℕ :=
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let eStepCost := readChoiceCost 114 bBitsE + 100 * w + 900
  let eLoopCost := 350 + nE * (eStepCost + 174)
  let vStepCost := s1EmitProgCost nI nE (E.P.W.arity nE nI) E.P.W.bs E.P.W.sm
    E.P.W.bS E.P.W.Sm (pickCS (pickConstsOf E.T E.P.W.ib)) (nE * E.P.W.ib) w + 200 * w + 1800
  let vLoopCost := 350 + nV * (vStepCost + 174)
  readChoiceCost 114 bBitsS + eLoopCost + (600 + 100 * w) +
    s1CheckCost nI nE w + s1FindGICost nI (gIList N E.T.KI).length w + s1CntWidthCost w +
    vLoopCost + 500

noncomputable def buildSubstPass1Cost {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    (numΓ bBitsS bBitsE w : ℕ) : ℕ :=
  2200 + 400 * w + numΓ * (buildSubstPass1IterCost S_rn E bBitsS bBitsE w + 174)

def buildSubstInitFGCost (numV numND numΓ nE maxDeg w : ℕ) : ℕ :=
  4500 + 600 * w + numV * (400 * w + 2400) + numND * (400 * w + 2400) +
    numΓ * nE * (350 * w + 2600) + buildFGFromListsCost numV (numND + numΓ * nE) maxDeg w

noncomputable def buildSubstDescVertexCost (w : ℕ) (libEqE : HExpr)
    (nS sumDemSeg sumSupSeg sumS1Ops maxArgs oldOutD oldInD : ℕ) : ℕ :=
  let preCnt := 300 + nS * (250 * w + 1800)
  let siteBaseC := 3800 + 450 * w
  let demLoops := sumDemSeg * (emitEqBlockOpCost w libEqE + 100 * w + 1100)
  let supLoops := sumSupSeg * (emitEqBlockOpCost w libEqE + 250 * w + 2000)
  let cloneLoops := sumS1Ops * (cloneOpStepCost maxArgs w + 200)
  let cloneBase := nS * (70 * w + 400)
  let copyLoops := 2800 + 200 * w + (oldOutD + oldInD) * (600 * w + 3400)
  2600 + 250 * w + preCnt + nS * siteBaseC + demLoops + supLoops + cloneBase + cloneLoops +
    copyLoops

noncomputable def buildSubstDescCost (numV numΓ nI nE nV maxOldDeg maxS1Ops maxArgs w : ℕ)
    (libEqE : HExpr) : ℕ :=
  let totS := numΓ * nV
  let demSup := 2 * nI + 2 * nE
  2400 + 200 * w +
    numV * (6200 + 450 * w + 2 * maxOldDeg * (600 * w + 3400)) +
    totS * (6400 + 800 * w + demSup * (emitEqBlockOpCost w libEqE + 250 * w + 2000) +
      maxS1Ops * (cloneOpStepCost maxArgs w + 200))

noncomputable def buildSubstCost {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    (numV numND numΓ maxOldDeg maxDeg maxArgs sumOldOps bBitsS bBitsE w : ℕ)
    (libEqE : HExpr) : ℕ :=
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let s1Ops := s1MaxOps N E.P
  let sumCh := numV
  let sumNextOps := sumOldOps + numΓ * nV * (2 * nI + 2 * nE + s1Ops) + 2 * numV * maxOldDeg
  buildSubstPass1Cost S_rn E numΓ bBitsS bBitsE w +
    buildSubstInitFGCost numV numND numΓ nE maxDeg w +
    buildSubstDescCost numV numΓ nI nE nV maxOldDeg s1Ops maxArgs w libEqE +
    allocAndExecFlatStepCost numV sumCh sumNextOps maxArgs w libEqE + 1000

noncomputable def buildSubstPass1HeapSz {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    (numΓ : ℕ) : ℕ :=
  2 * numΓ * Fintype.card N.E + 4 * numΓ * Fintype.card N.V +
    numΓ * Fintype.card N.V * s1FrameSize N E.P

noncomputable def buildSubstHeapSz {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    (numV numND numΓ maxOldDeg maxDeg maxArgs sumOldOps : ℕ) : ℕ :=
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let numA' := numND + numΓ * nE
  let s1Ops := s1MaxOps N E.P
  let pass1Sz := buildSubstPass1HeapSz S_rn E numΓ
  let fgSz := 4 * numV + 3 * numA' + (4 + 6 * numV + 5 * numA' + 4 * numV * maxDeg)
  let descSz := 7 * numV + numV * (3 + 6 * maxOldDeg) +
    numΓ * nV * ((2 * nI + 2 * nE) * 11 + s1Ops * (7 + 2 * maxArgs))
  let execSz := 4 * numV +
    (sumOldOps + numΓ * nV * (2 * nI + 2 * nE + s1Ops) + 2 * numV * maxOldDeg) *
      (7 + 2 * maxArgs)
  pass1Sz + fgSz + descSz + execSz + 64

def buildSubstPass1IterClobs : List ℕ :=
  [dvQ, dvQBnd, dvTmpA, dvValS, dvChoicePtr, dvI, dvIBnd, dvTmpB, dvS1ValS, dvS1SPtr, dvS1APtr,
    dvE, dvEBnd, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
    dvAcc1, dvAcc2, dvScore0, dvS1Depth, dvS1GI, dvS1Wc, dvS1Vert, dvHeap, dvRoundK, dvS0Flag,
    dvP0, dvS1NIn, dvS1NHid, dvS1OpsPtr, dvS1OpsLen, dvSubstLocPtr, dvSubstCurOff, dvGTagOff,
    dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs,
    dvGLoop, dvGLoopBnd, dvGJ, dvGJBnd, dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
    dvSrInOff, dvSrInStr, dvSrCs, dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK,
    dvSrKBnd, dvSrNArgs, dvPayI, dvPayIBnd]

def buildSubstPass1Clobs : List ℕ :=
  [dvSubstWdArr, dvSubstProgArr, dvStageM, dvStageN] ++ buildSubstPass1IterClobs

def buildSubstInitFGClobs : List ℕ :=
  [dvS0Ptr, dvS1Ptr, dvS2Ptr, dvS3Ptr, dvV, dvVBnd, dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3,
    dvP2, dvTmpD, dvWorkA, dvWorkB, dvWorkC] ++ buildFGFromListsClobs

def buildSubstDescClobs : List ℕ :=
  [dvDescPtr, dvS5Ptr, dvS3Ptr, dvWorkF, dvWorkG, dvWorkH, dvV, dvVBnd, dvS0Ptr, dvS1Ptr,
    dvS2Ptr, dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvSubstSitePtr, dvI, dvIBnd, dvTmp1,
    dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvNewOpPtr, dvHeap, dvHidSum, dvStageM,
    dvStageN, dvRoundK, dvS0Flag, dvWorkA, dvWorkB, dvWorkC, dvSubstCurOff, dvOpPtr, dvOpCnt,
    dvWireOff, dvSubstCopLen, dvSubstLocPtr] ++ emitEqBlockClobbers ++ cloneOpsRangeClobbers

def buildSubstClobs : List ℕ :=
  [dvP0, dvP1, dvP2, dvCurFg] ++ buildSubstPass1Clobs ++ buildSubstInitFGClobs ++
    buildSubstDescClobs ++ allocAndExecFlatStepClobs

def substIterGood {N : WireNetworkSpec} {H' : ℝ} (S_rn : ExactRatNormSpec N H')
    (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ) (a : (γ : Γ) → N.I → ℕ)
    (wm : ℕ → ℕ) (cp ce bBitsS bBitsE : ℕ) (γ : Fin numΓ) : Prop :=
  let nE := Fintype.card N.E
  let stepBits := bBitsS + nE * bBitsE
  cp + (γ.val + 1) * stepBits ≤ ce ∧
  (∀ k : Fin stepBits, wm (cp + γ.val * stepBits + k.val) < 2) ∧
  (let (valS, valSep) := decodeSubstChoice wm cp bBitsS bBitsE nE γ.val
   let valSepN := fun e => valSep (eIdx N e)
   valS ≤ detDepth E.T (a (cΓ γ)) * E.P.W.sm ∧
   (∀ e, valSepN e ≤ detDepth E.T (a (cΓ γ)) * E.P.W.Sm) ∧
   S_rn.natEnergyOK E.C0_nat (a (cΓ γ)) (valS, valSepN) = true)

lemma substIterGood_all_iff {N : WireNetworkSpec} {H' : ℝ} (S_rn : ExactRatNormSpec N H')
    (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ) (a : (γ : Γ) → N.I → ℕ)
    (wm : ℕ → ℕ) (cp ce bBitsS bBitsE : ℕ) (hcp_le : cp ≤ ce) :
    (∀ γ : Fin numΓ, substIterGood S_rn E cΓ a wm cp ce bBitsS bBitsE γ) ↔
      (cp + numΓ * (bBitsS + Fintype.card N.E * bBitsE) ≤ ce ∧
       (∀ k : Fin (numΓ * (bBitsS + Fintype.card N.E * bBitsE)), wm (cp + k.val) < 2) ∧
       ∀ γ : Fin numΓ,
         let (valS, valSep) := decodeSubstChoice wm cp bBitsS bBitsE (Fintype.card N.E) γ.val
         let valSepN := fun e => valSep (eIdx N e)
         valS ≤ detDepth E.T (a (cΓ γ)) * E.P.W.sm ∧
         (∀ e, valSepN e ≤ detDepth E.T (a (cΓ γ)) * E.P.W.Sm) ∧
         S_rn.natEnergyOK E.C0_nat (a (cΓ γ)) (valS, valSepN) = true) := by
  let stepBits := bBitsS + Fintype.card N.E * bBitsE
  constructor
  · intro hAll
    refine ⟨?_, ?_, fun γ => (hAll γ).2.2⟩
    · cases numΓ with
      | zero => simpa using hcp_le
      | succ m =>
        have h := (hAll ⟨m, Nat.lt_succ_self m⟩).1
        simpa [stepBits] using h
    · intro k
      have hpos : 0 < stepBits := Nat.pos_of_ne_zero fun h => by
        have h0 : numΓ * stepBits = 0 := by rw [h, Nat.mul_zero]
        have hk : k.val < numΓ * stepBits := k.isLt
        omega
      have hq : k.val / stepBits < numΓ :=
        Nat.div_lt_of_lt_mul (k.isLt.trans_eq (Nat.mul_comm numΓ stepBits))
      have hr : k.val % stepBits < stepBits := Nat.mod_lt _ hpos
      have hbit := (hAll ⟨k.val / stepBits, hq⟩).2.1 ⟨k.val % stepBits, hr⟩
      rwa [show cp + k.val / stepBits * stepBits + k.val % stepBits = cp + k.val by
        rw [Nat.add_assoc, Nat.div_add_mod']] at hbit
  · intro ⟨hfit, hbits, hadm⟩ γ
    refine ⟨?_, fun k => ?_, hadm γ⟩
    · have hmul : (γ.val + 1) * stepBits ≤ numΓ * stepBits := Nat.mul_le_mul_right _ γ.isLt
      change cp + (γ.val + 1) * stepBits ≤ ce
      change cp + numΓ * stepBits ≤ ce at hfit
      omega
    · have hk_lt : γ.val * stepBits + k.val < numΓ * stepBits := by
        calc γ.val * stepBits + k.val < γ.val * stepBits + stepBits := Nat.add_lt_add_left k.isLt _
          _ = (γ.val + 1) * stepBits := by ring
          _ ≤ numΓ * stepBits := Nat.mul_le_mul_right _ γ.isLt
      have hb := hbits ⟨γ.val * stepBits + k.val, hk_lt⟩
      simpa only [Nat.add_assoc] using hb

lemma substArcEquiv_apply_lt {sh : FGShape} {L : LocalRealization}
    {P : FGState.DemandPlacement sh.dummy L}
    {Γ : Type} {N : WireNetworkSpec} {numND numΓ : ℕ}
    (cND : Fin numND ≃ P.NonDem) (cΓ : Fin numΓ ≃ Γ)
    (k : Fin (numND + numΓ * Fintype.card N.E)) (hk : k.val < numND) :
    substArcEquiv (N := N) cND cΓ k = .inl (cND ⟨k.val, hk⟩) := by
  apply (substArcEquiv (N := N) cND cΓ).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  rw [substArcEquiv_symm_inl, Equiv.symm_apply_apply]

lemma substArcEquiv_apply_ge {sh : FGShape} {L : LocalRealization}
    {P : FGState.DemandPlacement sh.dummy L}
    {Γ : Type} {N : WireNetworkSpec} {numND numΓ : ℕ}
    (cND : Fin numND ≃ P.NonDem) (cΓ : Fin numΓ ≃ Γ)
    (k : Fin (numND + numΓ * Fintype.card N.E)) (hk : numND ≤ k.val) :
    have hnE : 0 < Fintype.card N.E := Nat.pos_of_ne_zero fun h => by
      have h0 : numΓ * Fintype.card N.E = 0 := by rw [h, Nat.mul_zero]
      have := k.isLt; omega
    substArcEquiv (N := N) cND cΓ k =
      .inr ⟨cΓ ⟨(k.val - numND) / Fintype.card N.E,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (by have := k.isLt; omega)
            (Nat.mul_comm numΓ (Fintype.card N.E)))⟩,
        (eIdx N).symm ⟨(k.val - numND) % Fintype.card N.E, Nat.mod_lt _ hnE⟩⟩ := by
  intro hnE
  apply (substArcEquiv (N := N) cND cΓ).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  rw [substArcEquiv_symm_inr, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  dsimp only
  rw [Nat.add_assoc, Nat.div_add_mod']
  omega

lemma segSliceMap_getElem_eq {α : Type*} [DecidableEq α]
    (base : ℕ) (w : α → ℕ) (dst : α → ℕ) :
    ∀ (ls : List α) (_ : ls.Nodup) (k : ℕ) (hk : k < ls.length),
      (segSliceMap base w dst ls)[k]'(by rw [segSliceMap_length]; exact hk) =
        ⟨base + segOff w ls (ls[k]'hk), dst (ls[k]'hk), w (ls[k]'hk)⟩
  | [], _, _, hk => by simp at hk
  | x :: xs, _, 0, _ => by simp [segSliceMap, segOff]
  | x :: xs, hnd, k + 1, hk => by
    have hnd' := List.nodup_cons.mp hnd
    have hx_ne : xs[k]'(Nat.lt_of_succ_lt_succ hk) ≠ x := fun heq =>
      hnd'.1 (heq ▸ List.getElem_mem _)
    have ih := segSliceMap_getElem_eq (base + w x) w dst xs hnd'.2 k (Nat.lt_of_succ_lt_succ hk)
    simpa [segSliceMap, segOff, hx_ne, Nat.add_assoc] using ih

lemma segOff_take_sum {α : Type*} [DecidableEq α] (w : α → ℕ) :
    ∀ (ls : List α) (_ : ls.Nodup) (k : ℕ) (hk : k < ls.length),
      ((ls.take k).map w).sum = segOff w ls (ls[k]'hk)
  | [], _, _, hk => by simp at hk
  | _ :: _, _, 0, _ => by simp [segOff]
  | x :: xs, hnd, k + 1, hk => by
    have hnd' := List.nodup_cons.mp hnd
    have hx_ne : xs[k]'(Nat.lt_of_succ_lt_succ hk) ≠ x := fun heq =>
      hnd'.1 (heq ▸ List.getElem_mem _)
    have ih := segOff_take_sum w xs hnd'.2 k (Nat.lt_of_succ_lt_succ hk)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ,
      segOff, if_neg hx_ne]
    rw [ih]

lemma list_take_succ_sum {α : Type*} (w : α → ℕ) :
    ∀ (ls : List α) (k : ℕ) (hk : k < ls.length),
      ((ls.take (k + 1)).map w).sum = ((ls.take k).map w).sum + w (ls[k]'hk)
  | [], _, hk => by simp at hk
  | _ :: _, 0, _ => by simp
  | _ :: xs, k + 1, hk => by
    have ih := list_take_succ_sum w xs k (Nat.lt_of_succ_lt_succ hk)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ, ih]
    omega

end MemStmtDiag

end Superlinear.CompressionBridge
