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

public import Superlinear.CompressionBridge.CompressionDiagEmitPart2
public import Superlinear.CompressionBridge.CompressionDiagEmitPart3

/-!
# Compression-to-Diag Shared `SymOp` Emitters (Part 4: PayGrids & Prog, `§4B.2b`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

private lemma dvLt {w s : ℕ} (h : 200 ≤ 2 ^ w) (hs : s < 200 := by decide) : s < 2 ^ w :=
  Nat.lt_of_lt_of_le hs h

private lemma dv200 {w s : ℕ} (h : 200 ≤ 2 ^ w) (h1 : 32 ≤ s := by decide)
    (h2 : s < 200 := by decide) : 32 ≤ s ∧ s < 2 ^ w :=
  ⟨h1, Nat.lt_of_lt_of_le h2 h⟩

private lemma dvNeB {s b : ℕ} (hb : 200 ≤ b) (hs : s < 200 := by decide) : s ≠ b := by
  omega

private lemma emit_eV {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr, h]

private lemma emit_eC {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {c : ℕ} (hc : c < 2 ^ w) :
    evalHExpr w R A Dc wm (eC c) = some c := by
  simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt hc]

private lemma mem_sub_all {l₁ l₂ : List ℕ} {x : ℕ} (hx : x ∈ l₁)
    (h : l₁.all (fun a => decide (a ∈ l₂)) = true := by decide) : x ∈ l₂ :=
  of_decide_eq_true (List.all_eq_true.mp h x hx)

private lemma eNotMem200 {l : List ℕ} {x : ℕ} (hx : 200 ≤ x)
    (h : l.all (fun a => decide (a < 200)) = true := by decide) : x ∉ l :=
  fun hm => by have := of_decide_eq_true (List.all_eq_true.mp h x hm); omega

private lemma rem_sub2 {r a r1 b r2 c : ℕ} (h1 : r - a ≤ r1) (h2 : r1 - b ≤ r2)
    (hle : a + b ≤ c) : r - c ≤ r2 := by omega

private lemma rem_sub3 {r a r1 b r2 c r3 d : ℕ} (h1 : r - a ≤ r1) (h2 : r1 - b ≤ r2)
    (h3 : r2 - c ≤ r3) (hle : a + b + c ≤ d) : r - d ≤ r3 := by omega

private lemma rem_step_ok {r a r1 c need : ℕ} (hr : c ≤ r) (h1 : r - a ≤ r1)
    (hle : a + need ≤ c) : need ≤ r1 := by omega

private lemma dvNeAdd {s b k : ℕ} (hb : 200 ≤ b) (hs : s < 200 := by decide) : s ≠ b + k := by
  omega

private lemma segOff_le_segTotal {α : Type*} [DecidableEq α] (w : α → ℕ) (ls : List α) (x : α) :
    segOff w ls x ≤ segTotal w ls := by
  induction ls with
  | nil => simp [segOff, segTotal]
  | cons y ys ih =>
    simp only [segOff, segTotal, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs <;> omega

lemma supEndOff_le_nIn {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (I : S1Inst T) (ep : N.E × Bool) :
    supEndOff N I.v I.a I.ι ep ≤ I.nIn := by
  rcases ep with ⟨e, b⟩
  cases b
  · simp only [supEndOff, Bool.false_eq_true, ↓reduceIte, supSrcOff, S1Inst.nIn, incNumIn]
    have h := segOff_le_segTotal (fun e' => I.ι.1 + I.ι.2 e') (incSupSrc N I.v) e
    omega
  · simp only [supEndOff, ↓reduceIte, supDstOff, S1Inst.nIn, incNumIn]
    have h := segOff_le_segTotal (fun e' => I.ι.1 + I.ι.2 e') (incSupDst N I.v) e
    omega

lemma gridLib_length_ge (sb smax : ℕ) : smax + 7 ≤ (gridLib sb smax).length := by
  simp only [gridLib, gridBaseLib, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range]
  omega

/-- Static upper bound on total argument words pushed by `hS1EmitProg`. -/
noncomputable def s1MaxArgWords (N : WireNetworkSpec) {H' : ℝ} {T : RatS1Template N H'}
    (P : SymS1Params T) : ℕ :=
  let nI := Fintype.card N.I; let nE := Fintype.card N.E
  let CS := pickCS (pickConstsOf T P.W.ib)
  2 * P.W.arity nE nI + (4 + 10 * nE + 12 * nI) +
    (26 + 10 * P.W.bs + 2 * (P.W.sm + 1) * (P.W.bs + 4)) +
    2 * nE * (26 + 10 * P.W.bS + 2 * (P.W.Sm + 1) * (P.W.bS + 4)) +
    serialArgsCap CS (nE * P.W.ib)

/-- Emit all `2 * nE` payload-grid constraints of an `S1Inst`. -/
def hS1EmitPayGrids : MemStmt :=
  hForRange dvPayI dvPayIBnd (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayGrdLen)))
    (mSeqList
      [ hAssign dvTmp5 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayGrdPtr)))
          (eMul (eC 2) (eV dvPayI)))),
        hAssign dvTmp6 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayGrdPtr)))
          (eAdd (eMul (eC 2) (eV dvPayI)) (eC 1)))),
        hAssign dvTmp4 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffSupIncPtr)))
          (eAdd (eMul (eC 2) (eAdd (eMul (eV dvS1Vert) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))))
            (eV dvTmp5))) (eV dvTmp6)))),
        hIfZero (eV dvTmp4)
          (hAssign dvTmp4 (eLoad (eAdd (eV dvScore0) (eC s1LocZOff))))
          (hIfZero (eV dvTmp6)
            (hAssign dvTmp4 (eAdd (eLoad (eAdd (eLoad (eAdd (eV dvScore0)
              (eC s1LocSupSrcOffPtr))) (eV dvTmp5))) (eV dvS1ValS)))
            (hAssign dvTmp4 (eAdd (eLoad (eAdd (eLoad (eAdd (eV dvScore0)
              (eC s1LocSupDstOffPtr))) (eV dvTmp5))) (eV dvS1ValS)))),
        hS1EmitGrid
          (eLoad (eAdd (eV dvTblPtr) (eC s1OffTagPay)))
          (eV dvTmp4)
          (eLoad (eAdd (eV dvS1SPtr) (eV dvTmp5)))
          (eAdd (eV dvS1Depth) (eC 1))
          (eLoad (eAdd (eV dvScore0) (eC s1LocSpay)))
          (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocPOff)))
            (eMul (eAdd (eMul (eC 2) (eV dvTmp5)) (eV dvTmp6))
              (eLoad (eAdd (eV dvScore0) (eC s1LocPaySize)))))
          (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocNIn)))
            (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocRSS)))
              (eMul (eV dvTmp5) (eLoad (eAdd (eV dvTblPtr) (eC s1OffBS))))))
          (eLoad (eAdd (eV dvScore0) (eC s1LocRecSize)))
          (eLoad (eAdd (eV dvTblPtr) (eC s1OffBS)))
          (eLoad (eAdd (eV dvTblPtr) (eC s1OffSM))) ])

/-- Compile a complete `(E.R a).Kprog ι v` kernel program on the heap. -/
def hS1EmitProg : MemStmt :=
  mSeqList
    [ hS1CompOffsetsCore,
      hIfZero (eV dvS1Depth)
        (mSeqList
          [ hAssign dvS1NHid (eC 0),
            hAssign dvS1OpsPtr (eV dvHeap),
            hAssign dvS1OpsLen (eC 0) ])
        (mSeqList
          [ hS1CompLayout,
            hS1EmitRecCon,
            hS1EmitFixedCons,
            hS1EmitGrid
              (eLoad (eAdd (eV dvTblPtr) (eC s1OffTagSel)))
              (eLoad (eAdd (eV dvScore0) (eC s1LocRefOff)))
              (eV dvS1ValS)
              (eAdd (eV dvS1Depth) (eC 1))
              (eLoad (eAdd (eV dvScore0) (eC s1LocSelS)))
              (eLoad (eAdd (eV dvScore0) (eC s1LocSOff)))
              (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocNIn)))
                (eLoad (eAdd (eV dvTblPtr) (eC s1OffBj))))
              (eLoad (eAdd (eV dvScore0) (eC s1LocRecSize)))
              (eLoad (eAdd (eV dvTblPtr) (eC s1OffBs)))
              (eLoad (eAdd (eV dvTblPtr) (eC s1OffSm))),
            hS1EmitPayGrids,
            hS1EmitSerial
              (eLoad (eAdd (eV dvTblPtr) (eC s1OffTagCnt)))
              (eLoad (eAdd (eV dvTblPtr) (eC s1OffCS)))
              (eMul (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))
                (eLoad (eAdd (eV dvTblPtr) (eC s1OffIb))))
              (eV dvS1Depth)
              (eV dvS1Wc)
              (eLoad (eAdd (eV dvScore0) (eC s1LocCOff)))
              (eAdd (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocNIn)))
                  (eLoad (eAdd (eV dvScore0) (eC s1LocRecSize))))
                (eLoad (eAdd (eV dvScore0) (eC s1LocRInc))))
              (eLoad (eAdd (eV dvScore0) (eC s1LocRecSize))) ]) ]

lemma hS1EmitPayGrids_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hS1EmitPayGrids.AllSlotsLt (2 ^ w) := by
  dsimp only [hS1EmitPayGrids]
  refine hForRange_allSlotsLt w dvPayI dvPayIBnd _ _ _ h32
    (dv200 h200) (by dsimp [dvPayIBnd]; omega)
    (by decide) (by decide) trivial ⟨(dv200 h200), trivial⟩ ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvTmp5 _ (by dsimp [dvTmp5]; omega) h32 (by decide)
      ⟨⟨(dv200 h200), trivial⟩,
        ⟨trivial, (dv200 h200)⟩⟩
  · exact hAssign_allSlotsLt w dvTmp6 _ (by dsimp [dvTmp6]; omega) h32 (by decide)
      ⟨⟨(dv200 h200), trivial⟩,
        ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩
  · exact hAssign_allSlotsLt w dvTmp4 _ (by dsimp [dvTmp4]; omega) h32 (by decide)
      ⟨⟨(dv200 h200), trivial⟩,
        ⟨⟨trivial, ⟨⟨(dv200 h200),
            ⟨(dv200 h200), trivial⟩⟩,
          (dv200 h200)⟩⟩,
        (dv200 h200)⟩⟩
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
    · exact hAssign_allSlotsLt w dvTmp4 _ (by dsimp [dvTmp4]; omega) h32 (by decide)
        ⟨(dv200 h200), trivial⟩
    · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
      · exact hAssign_allSlotsLt w dvTmp4 _ (by dsimp [dvTmp4]; omega) h32 (by decide)
          ⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
            (dv200 h200)⟩
      · exact hAssign_allSlotsLt w dvTmp4 _ (by dsimp [dvTmp4]; omega) h32 (by decide)
          ⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
            (dv200 h200)⟩
  · exact hS1EmitGrid_allSlotsLt w h32 h200
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      ⟨(dv200 h200), trivial⟩
      (dv200 h200)
      ⟨(dv200 h200), (dv200 h200)⟩
      ⟨(dv200 h200), trivial⟩
      ⟨(dv200 h200), trivial⟩
      ⟨⟨(dv200 h200), trivial⟩,
        ⟨⟨⟨trivial, (dv200 h200)⟩, (dv200 h200)⟩,
          ⟨(dv200 h200), trivial⟩⟩⟩
      ⟨⟨(dv200 h200), trivial⟩,
        ⟨⟨(dv200 h200), trivial⟩,
          ⟨(dv200 h200),
            ⟨(dv200 h200), trivial⟩⟩⟩⟩
      ⟨(dv200 h200), trivial⟩
      ⟨(dv200 h200), trivial⟩
      ⟨(dv200 h200), trivial⟩

lemma hS1EmitProg_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hS1EmitProg.AllSlotsLt (2 ^ w) := by
  dsimp only [hS1EmitProg]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hS1CompOffsetsCore_allSlotsLt w h32 h200
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
    · refine hAllSlotsLt_mSeqList _ fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hAssign_allSlotsLt w dvS1NHid _ (by dsimp [dvS1NHid]; omega) h32 (by decide) trivial
      · exact hAssign_allSlotsLt w dvS1OpsPtr _ (by dsimp [dvS1OpsPtr]; omega) h32 (by decide)
          (dv200 h200)
      · exact hAssign_allSlotsLt w dvS1OpsLen _ (by dsimp [dvS1OpsLen]; omega) h32
          (by decide) trivial
    · refine hAllSlotsLt_mSeqList _ fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hS1CompLayout_allSlotsLt w h32 h200
      · exact hS1EmitRecCon_allSlotsLt w h32 h200
      · exact hS1EmitFixedCons_allSlotsLt w h32 h200
      · exact hS1EmitGrid_allSlotsLt w h32 h200
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
          ⟨(dv200 h200), trivial⟩
          ⟨(dv200 h200), trivial⟩
          (dv200 h200)
          ⟨(dv200 h200), trivial⟩
          ⟨(dv200 h200), trivial⟩
          ⟨(dv200 h200), trivial⟩
          ⟨⟨(dv200 h200), trivial⟩,
            ⟨(dv200 h200), trivial⟩⟩
          ⟨(dv200 h200), trivial⟩
          ⟨(dv200 h200), trivial⟩
          ⟨(dv200 h200), trivial⟩
      · exact hS1EmitPayGrids_allSlotsLt w h32 h200
      · exact hS1EmitSerial_allSlotsLt w h32 h200
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)
          ⟨(dv200 h200), trivial⟩
          ⟨(dv200 h200), trivial⟩
          ⟨⟨(dv200 h200), trivial⟩,
            ⟨(dv200 h200), trivial⟩⟩
          (dv200 h200)
          (dv200 h200)
          ⟨(dv200 h200), trivial⟩
          ⟨⟨⟨(dv200 h200), trivial⟩,
              ⟨(dv200 h200), trivial⟩⟩,
            ⟨(dv200 h200), trivial⟩⟩
          ⟨(dv200 h200), trivial⟩

lemma hS1EmitPayGrids_maxConst {Bnd : ℕ} (h60 : 60 < Bnd) :
    hS1EmitPayGrids.maxConst < Bnd := by
  dsimp only [hS1EmitPayGrids]
  rw [hForRange_maxConst]
  refine max_lt (by simp [HExpr.maxConst]; omega)
    (max_lt (by simp [HExpr.maxConst, s1OffPayGrdLen]; omega) (max_lt (by omega) ?_))
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · simp [hAssign_maxConst, HExpr.maxConst, s1OffPayGrdPtr]; omega
  · simp [hAssign_maxConst, HExpr.maxConst, s1OffPayGrdPtr]; omega
  · simp [hAssign_maxConst, HExpr.maxConst, s1OffSupIncPtr, s1OffNE]; omega
  · simp [hIfZero_maxConst, hAssign_maxConst, HExpr.maxConst, s1LocZOff, s1LocSupSrcOffPtr,
      s1LocSupDstOffPtr]; omega
  · exact hS1EmitGrid_maxConst (by omega)
      (by simp [HExpr.maxConst, s1OffTagPay]; omega)
      (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst, s1LocSpay]; omega)
      (by simp [HExpr.maxConst, s1LocPOff, s1LocPaySize]; omega)
      (by simp [HExpr.maxConst, s1LocNIn, s1LocRSS, s1OffBS]; omega)
      (by simp [HExpr.maxConst, s1LocRecSize]; omega)
      (by simp [HExpr.maxConst, s1OffBS]; omega)
      (by simp [HExpr.maxConst, s1OffSM]; omega)

lemma hS1EmitProg_maxConst {Bnd : ℕ} (h60 : 60 < Bnd) :
    hS1EmitProg.maxConst < Bnd := by
  have hOff := hS1CompOffsets_maxConst h60
  dsimp only [hS1CompOffsets, MemStmt.maxConst] at hOff
  have hCore : hS1CompOffsetsCore.maxConst < Bnd := by omega
  have hLay : hS1CompLayout.maxConst < Bnd := by omega
  dsimp only [hS1EmitProg]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hCore
  · rw [hIfZero_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega) (max_lt ?_ ?_)
    · refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> simp [hAssign_maxConst, HExpr.maxConst]; all_goals omega
    · refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hLay
      · exact hS1EmitRecCon_maxConst h60
      · exact hS1EmitFixedCons_maxConst h60
      · exact hS1EmitGrid_maxConst (by omega)
          (by simp [HExpr.maxConst, s1OffTagSel]; omega)
          (by simp [HExpr.maxConst, s1LocRefOff]; omega)
          (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst, s1LocSelS]; omega)
          (by simp [HExpr.maxConst, s1LocSOff]; omega)
          (by simp [HExpr.maxConst, s1LocNIn, s1OffBj]; omega)
          (by simp [HExpr.maxConst, s1LocRecSize]; omega)
          (by simp [HExpr.maxConst, s1OffBs]; omega)
          (by simp [HExpr.maxConst, s1OffSm]; omega)
      · exact hS1EmitPayGrids_maxConst h60
      · exact hS1EmitSerial_maxConst (by omega)
          (by simp [HExpr.maxConst, s1OffTagCnt]; omega)
          (by simp [HExpr.maxConst, s1OffCS]; omega)
          (by simp [HExpr.maxConst, s1OffNE, s1OffIb]; omega)
          (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst, s1LocCOff]; omega)
          (by simp [HExpr.maxConst, s1LocNIn, s1LocRecSize, s1LocRInc]; omega)
          (by simp [HExpr.maxConst, s1LocRecSize]; omega)

lemma hS1EmitGridBaseFixed_noStoreOut : hS1EmitGridBaseFixed.NoStoreOut = true := by rfl
lemma hS1EmitGridShiftCopy_noStoreOut : hS1EmitGridShiftCopy.NoStoreOut = true := by rfl
lemma hS1EmitGridSc_noStoreOut : hS1EmitGridSc.NoStoreOut = true := by rfl

lemma hS1EmitGridCore_noStoreOut : hS1EmitGridCore.NoStoreOut = true :=
  MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact hS1EmitGridBaseFixed_noStoreOut
    · exact hS1EmitGridShiftCopy_noStoreOut
    · exact hS1EmitGridSc_noStoreOut

lemma hS1EmitGrid_noStoreOut (tE sOE sLE rE sE gOE shOE shSE sbE smE : HExpr) :
    (hS1EmitGrid tE sOE sLE rE sE gOE shOE shSE sbE smE).NoStoreOut = true :=
  MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact hAssign_noStoreOut _ _
    exact hS1EmitGridCore_noStoreOut

lemma hS1EmitPayGrids_noStoreOut : hS1EmitPayGrids.NoStoreOut = true := by
  refine hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s hs => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _)
      (hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _))
  · exact hS1EmitGrid_noStoreOut _ _ _ _ _ _ _ _ _ _

def s1EmitPayGridsCost (nE bS Sm w : ℕ) : ℕ :=
  200 * w + 500 + 2 * nE * (s1EmitGridCost bS Sm w + 800 * w + 4000)

def s1EmitProgCost (nI nE arity bs sm bS Sm CS q w : ℕ) : ℕ :=
  s1CompOffsetsCoreCost nI nE w + 500 + s1CompLayoutCost w +
    s1EmitRecConCost arity w + s1EmitFixedConsCost nI nE w +
    (s1EmitGridCost bs sm w + 500 * w + 1000) +
    s1EmitPayGridsCost nE bS Sm w +
    (s1EmitSerialCost CS q w + 600 * w + 2000)

private abbrev payStepRegs : List ℕ :=
  [dvPayI, dvPayIBnd, dvTmp4, dvTmp5, dvTmp6, dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS,
   dvGGOff, dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs, dvGLoop, dvGLoopBnd, dvGJ, dvGJBnd,
   dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap]

private abbrev gridHdrRegs : List ℕ :=
  [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff, dvGShStr, dvGSb, dvGSmax,
   dvGCs]

private abbrev gridAllRegs : List ℕ :=
  [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff, dvGShStr, dvGSb, dvGSmax,
   dvGCs, dvGLoop, dvGLoopBnd, dvGJ, dvGJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
   dvS1OpsLen, dvHeap]

private abbrev serialHdrRegs : List ℕ :=
  [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr, dvSrCs]

private abbrev progRegs : List ℕ :=
  [dvScore0, dvHeap, dvAcc1, dvAcc2, dvI, dvIBnd, dvE, dvEBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4,
   dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvS1NIn, dvS1NHid, dvS1OpsPtr, dvS1OpsLen, dvGTagOff,
   dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs,
   dvGLoop, dvGLoopBnd, dvGJ, dvGJBnd, dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
   dvSrInOff, dvSrInStr, dvSrCs, dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK,
   dvSrKBnd, dvSrNArgs, dvPayI, dvPayIBnd]

private noncomputable abbrev mkS1 {N : WireNetworkSpec} {H' : ℝ} {S : ExactRatNormSpec N H'}
    (E : ExplicitS1Realization N H' S) (a : N.I → ℕ) (valS : ℕ) (valSep : N.E → ℕ)
    (v : Fin (Fintype.card N.V)) : S1Inst E.T :=
  { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
    ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
    Wc := S1Inst.cntWidth E.P (detDepth E.T a) }

private def payBodyS1 : MemStmt :=
  hAssign dvTmp5 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayGrdPtr)))
    (eMul (eC 2) (eV dvPayI))))

private def payBodyS2 : MemStmt :=
  hAssign dvTmp6 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayGrdPtr)))
    (eAdd (eMul (eC 2) (eV dvPayI)) (eC 1))))

private def payBodyS3 : MemStmt :=
  hAssign dvTmp4 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffSupIncPtr)))
    (eAdd (eMul (eC 2) (eAdd (eMul (eV dvS1Vert) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))))
      (eV dvTmp5))) (eV dvTmp6))))

private def payBodyS4 : MemStmt :=
  hIfZero (eV dvTmp4)
    (hAssign dvTmp4 (eLoad (eAdd (eV dvScore0) (eC s1LocZOff))))
    (hIfZero (eV dvTmp6)
      (hAssign dvTmp4 (eAdd (eLoad (eAdd (eLoad (eAdd (eV dvScore0)
        (eC s1LocSupSrcOffPtr))) (eV dvTmp5))) (eV dvS1ValS)))
      (hAssign dvTmp4 (eAdd (eLoad (eAdd (eLoad (eAdd (eV dvScore0)
        (eC s1LocSupDstOffPtr))) (eV dvTmp5))) (eV dvS1ValS))))

private def payBodyS5 : MemStmt :=
  hS1EmitGrid
    (eLoad (eAdd (eV dvTblPtr) (eC s1OffTagPay)))
    (eV dvTmp4)
    (eLoad (eAdd (eV dvS1SPtr) (eV dvTmp5)))
    (eAdd (eV dvS1Depth) (eC 1))
    (eLoad (eAdd (eV dvScore0) (eC s1LocSpay)))
    (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocPOff)))
      (eMul (eAdd (eMul (eC 2) (eV dvTmp5)) (eV dvTmp6))
        (eLoad (eAdd (eV dvScore0) (eC s1LocPaySize)))))
    (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocNIn)))
      (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocRSS)))
        (eMul (eV dvTmp5) (eLoad (eAdd (eV dvTblPtr) (eC s1OffBS))))))
    (eLoad (eAdd (eV dvScore0) (eC s1LocRecSize)))
    (eLoad (eAdd (eV dvTblPtr) (eC s1OffBS)))
    (eLoad (eAdd (eV dvTblPtr) (eC s1OffSM)))

private def progSelGridStmt : MemStmt :=
  hS1EmitGrid
    (eLoad (eAdd (eV dvTblPtr) (eC s1OffTagSel)))
    (eLoad (eAdd (eV dvScore0) (eC s1LocRefOff)))
    (eV dvS1ValS)
    (eAdd (eV dvS1Depth) (eC 1))
    (eLoad (eAdd (eV dvScore0) (eC s1LocSelS)))
    (eLoad (eAdd (eV dvScore0) (eC s1LocSOff)))
    (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocNIn)))
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffBj))))
    (eLoad (eAdd (eV dvScore0) (eC s1LocRecSize)))
    (eLoad (eAdd (eV dvTblPtr) (eC s1OffBs)))
    (eLoad (eAdd (eV dvTblPtr) (eC s1OffSm)))

private def progSerialStmt : MemStmt :=
  hS1EmitSerial
    (eLoad (eAdd (eV dvTblPtr) (eC s1OffTagCnt)))
    (eLoad (eAdd (eV dvTblPtr) (eC s1OffCS)))
    (eMul (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffIb))))
    (eV dvS1Depth)
    (eV dvS1Wc)
    (eLoad (eAdd (eV dvScore0) (eC s1LocCOff)))
    (eAdd (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocNIn)))
        (eLoad (eAdd (eV dvScore0) (eC s1LocRecSize))))
      (eLoad (eAdd (eV dvScore0) (eC s1LocRInc))))
    (eLoad (eAdd (eV dvScore0) (eC s1LocRecSize)))

private lemma supEndOff_add_valS_le {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (I : S1Inst T) (e : N.E) (b : Bool) (hInc : I.supInc e b) :
    supEndOff N I.v I.a I.ι (e, b) + I.ι.1 ≤ I.nIn := by
  by_cases hz : I.ι.1 = 0
  · simpa [hz] using supEndOff_le_nIn I (e, b)
  · have hk' : I.ι.1 - 1 < I.ι.1 + I.ι.2 e := by omega
    have h := supEndOff_lt (a := I.a) ((I.supInc_iff_mem_incSupEnds e b).mp hInc) hk'
    change supEndOff N I.v I.a I.ι (e, b) + (I.ι.1 - 1) < I.nIn at h
    omega

private lemma s1Inst_nIn_le_total {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (I : S1Inst T) : I.nIn ≤ I.total := by
  dsimp [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff, S1Inst.cOff]
  omega

private lemma s1Inst_depth_succ_lt {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (I : S1Inst T) {w : ℕ} (hCap : I.total < 2 ^ (w - 1)) : I.depth + 1 < 2 ^ w := by
  have h1 : I.depth + 1 ≤ (I.depth + 1) * I.selGrid.S :=
    Nat.le_mul_of_pos_right _ (by dsimp [S1Inst.selGrid]; omega)
  have h2 : (I.depth + 1) * I.selGrid.S ≤ I.selGrid.size := by
    dsimp [GridParams.size, GridParams.cs, S1Inst.selGrid]
    calc (I.depth + 1) * (I.ι.1 + I.P.W.sm + 1)
        ≤ (I.depth + 1) * (I.ι.1 + I.P.W.sm + 1) + I.P.W.sm := by omega
      _ ≤ _ * (I.P.W.bs + 3) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : I.selGrid.size ≤ I.total := by
    have hp : I.sOff + I.selGrid.size = I.pOff := rfl
    dsimp [S1Inst.total, S1Inst.zOff, S1Inst.dOff]; omega
  have h4 : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma s1Inst_recSize_add_le {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (I : S1Inst T) (hDep : 1 ≤ I.depth) : I.nIn + I.recSize ≤ I.total := by
  have h1 : I.recSize ≤ I.depth * I.recSize := Nat.le_mul_of_pos_left _ hDep
  dsimp [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff, S1Inst.cOff]
  omega

private lemma s1Inst_tbl_load {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {w R A libOff basePtr : ℕ} {Dc : ℕ → ℕ} {wm' : ℕ → ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w)
    (hHdrLen : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length)
    (hTbl : wm' dvTblPtr = basePtr) (off : ℕ) (hoff : off < s1HdrSize) :
    (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
    evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some (wm' (basePtr + off)) := by
  have heA : evalHExpr w R A Dc wm' (eAdd (eV dvTblPtr) (eC off)) = some (basePtr + off) :=
    evalHExpr_add (emit_eV hTbl) (evalHExpr_const (by omega)) (by omega)
  exact ⟨⟨⟨trivial, trivial⟩, basePtr + off, heA, by omega⟩, evalHExpr_load heA⟩

private lemma s1Inst_loc_load {w R A locPtr : ℕ} {Dc wm' : ℕ → ℕ}
    (hLoc200 : 200 ≤ locPtr) (hLocW : locPtr + s1LocSize < 2 ^ w)
    (hSc : wm' dvScore0 = locPtr) (off : ℕ) (hoff : off < s1LocSize) :
    (eLoad (eAdd (eV dvScore0) (eC off))).LoadsGe 32 w R A Dc wm' ∧
    evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvScore0) (eC off))) = some (wm' (locPtr + off)) := by
  have heA : evalHExpr w R A Dc wm' (eAdd (eV dvScore0) (eC off)) = some (locPtr + off) :=
    evalHExpr_add (emit_eV hSc) (evalHExpr_const (by omega)) (by omega)
  exact ⟨⟨⟨trivial, trivial⟩, locPtr + off, heA, by omega⟩, evalHExpr_load heA⟩

private lemma payGrids_step_srcOff {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {w R A u locPtr : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    (hLoc200 : 200 ≤ locPtr)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E < 2 ^ w)
    (I : S1Inst E.T) (hCap : I.total < 2 ^ (w - 1)) (ep : N.E × Bool)
    {wc omc : ℕ → ℕ} {rc : ℕ} (hwc : ∀ x, wc x < 2 ^ w) (hrc : 600 ≤ rc)
    (hLoc : S1LocMemOK I locPtr wc) (hVS : wc dvS1ValS = I.ι.1)
    (hT5 : wc dvTmp5 = (eIdx N ep.1 : ℕ)) (hT6 : wc dvTmp6 = ep.2.toNat)
    (hT4 : wc dvTmp4 = if I.supInc ep.1 ep.2 then 1 else 0) :
    ∃ wD rD,
      evalMemStmt w R A u Dc payBodyS4 wc omc rc = some (wD, omc, rD) ∧
      rc - 600 ≤ rD ∧ wD dvTmp4 = (I.payGrid ep.1 ep.2).srcOff ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp4 → wD x = wc x) := by
  let nI := Fintype.card N.I; let nE := Fintype.card N.E
  have heIdx_lt : (eIdx N ep.1 : ℕ) < nE := (eIdx N ep.1).isLt
  have heIdx_symm : (eIdx N).symm ⟨(eIdx N ep.1 : ℕ), heIdx_lt⟩ = ep.1 :=
    (eIdx N).symm_apply_apply ep.1
  have hHalf_w : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  dsimp only [payBodyS4]
  refine evalMemStmt_hIfZero_ex (R := R) (A := A) (u := u) (Dc := Dc)
    (e := eV dvTmp4) (om := omc) (rem := rc)
    (sThen := hAssign dvTmp4 (eLoad (eAdd (eV dvScore0) (eC s1LocZOff))))
    (sElse := hIfZero (eV dvTmp6)
      (hAssign dvTmp4 (eAdd (eLoad (eAdd (eLoad (eAdd (eV dvScore0)
        (eC s1LocSupSrcOffPtr))) (eV dvTmp5))) (eV dvS1ValS)))
      (hAssign dvTmp4 (eAdd (eLoad (eAdd (eLoad (eAdd (eV dvScore0)
        (eC s1LocSupDstOffPtr))) (eV dvTmp5))) (eV dvS1ValS))))
    (by omega) (by decide) (dv200 h200) hwc trivial (emit_eV hT4)
    (P := fun wf rf => rc - 600 ≤ rf ∧ wf dvTmp4 = (I.payGrid ep.1 ep.2).srcOff ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp4 → wf x = wc x))
    (by dsimp only [hExprCost]; omega)
    (fun hif0 w1 r1 hge1 hlt1 hr1 => ?_) (fun hif0 w1 r1 hge1 hlt1 hr1 => ?_)
  · have hnotInc : ¬ I.supInc ep.1 ep.2 := fun h => by rw [if_pos h] at hif0; omega
    have hL := s1Inst_loc_load (w := w) (R := R) (A := A) (Dc := Dc) hLoc200 (by omega)
      ((hge1 _ (by decide)).trans hLoc.loc_ptr) s1LocZOff (by decide)
    rw [(hge1 _ (by omega)).trans hLoc.zOff_eq] at hL
    obtain ⟨wf, rf, ef, hrf, vf, frf⟩ := evalMemStmt_hAssign (dst := dvTmp4)
      (e := eLoad (eAdd (eV dvScore0) (eC s1LocZOff))) (om := omc) (rem := r1)
      (by omega) (by decide) ⟨dv200 h200, trivial⟩ hlt1 hL.1 hL.2
      (rem_step_ok hrc hr1 (by dsimp only [hExprCost]; omega))
    exact ⟨wf, rf, ef, rem_sub2 hr1 hrf (by dsimp only [hExprCost]; omega),
      by simp [S1Inst.payGrid, hnotInc, vf],
      fun x hx hne => (frf x hx hne).trans (hge1 x hx)⟩
  · have hInc : I.supInc ep.1 ep.2 := by by_contra h; exact hif0 (if_neg h)
    refine evalMemStmt_hIfZero_ex (R := R) (A := A) (u := u) (Dc := Dc)
      (e := eV dvTmp6) (om := omc) (rem := r1) (by omega) (by decide) (dv200 h200)
      hlt1 trivial (emit_eV ((hge1 _ (by decide)).trans hT6))
      (rem_step_ok hrc hr1 (by dsimp only [hExprCost]; omega))
      (fun hs0 w2 r2 hge2 hlt2 hr2 => ?_) (fun hs0 w2 r2 hge2 hlt2 hr2 => ?_)
    · have hbF : ep.2 = false := by
        cases h2 : ep.2 with | false => rfl | true => simp [h2] at hs0
      have hk2 : ∀ x, 32 ≤ x → w2 x = wc x := fun x hx => (hge2 x hx).trans (hge1 x hx)
      have hP := s1Inst_loc_load (w := w) (R := R) (A := A) (Dc := Dc) hLoc200 (by omega)
        ((hk2 _ (by decide)).trans hLoc.loc_ptr) s1LocSupSrcOffPtr (by decide)
      rw [(hk2 _ (by omega)).trans hLoc.supSrcOffP] at hP
      have hS_a : evalHExpr w R A Dc w2
          (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupSrcOffPtr))) (eV dvTmp5)) =
          some (locPtr + s1LocSize + 2 * nI + (eIdx N ep.1 : ℕ)) :=
        evalHExpr_add hP.2 (emit_eV ((hk2 _ (by decide)).trans hT5)) (by omega)
      have hsv : w2 (locPtr + s1LocSize + 2 * nI + (eIdx N ep.1 : ℕ)) =
          supSrcOff N I.v I.a I.ι ep.1 := by
        simpa [heIdx_symm] using (hk2 _ (by omega)).trans
          (hLoc.supSrcOff_eq ⟨(eIdx N ep.1 : ℕ), heIdx_lt⟩)
      have hsup_le := supEndOff_add_valS_le I ep.1 false (hbF ▸ hInc)
      simp only [supEndOff, Bool.false_eq_true, ↓reduceIte] at hsup_le
      have hsup_w : supSrcOff N I.v I.a I.ι ep.1 + I.ι.1 < 2 ^ w := by
        have := s1Inst_nIn_le_total I; omega
      have heV := evalHExpr_add ((evalHExpr_load hS_a).trans (congrArg some hsv))
        (emit_eV ((hk2 _ (by decide)).trans hVS)) hsup_w
      have hlg : (eAdd (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupSrcOffPtr)))
          (eV dvTmp5))) (eV dvS1ValS)).LoadsGe 32 w R A Dc w2 :=
        ⟨⟨⟨hP.1, trivial⟩, _, hS_a, by omega⟩, trivial⟩
      obtain ⟨wf, rf, ef, hrf, vf, frf⟩ := evalMemStmt_hAssign (dst := dvTmp4)
        (e := eAdd (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupSrcOffPtr)))
          (eV dvTmp5))) (eV dvS1ValS)) (om := omc) (rem := r2) (by omega) (by decide)
        ⟨⟨⟨dv200 h200, trivial⟩, dv200 h200⟩, dv200 h200⟩ hlt2 hlg heV
        (rem_step_ok hrc (rem_sub2 hr1 hr2 le_rfl) (by dsimp only [hExprCost]; omega))
      exact ⟨wf, rf, ef, rem_sub3 hr1 hr2 hrf (by dsimp only [hExprCost]; omega),
        by have hI' : I.supInc ep.1 false := hbF ▸ hInc
           simp [S1Inst.payGrid, hbF, hI', supEndOff, vf],
        fun x hx hne => (frf x hx hne).trans (hk2 x hx)⟩
    · have hbT : ep.2 = true := by
        cases h2 : ep.2 with | false => simp [h2] at hs0 | true => rfl
      have hk2 : ∀ x, 32 ≤ x → w2 x = wc x := fun x hx => (hge2 x hx).trans (hge1 x hx)
      have hP := s1Inst_loc_load (w := w) (R := R) (A := A) (Dc := Dc) hLoc200 (by omega)
        ((hk2 _ (by decide)).trans hLoc.loc_ptr) s1LocSupDstOffPtr (by decide)
      rw [(hk2 _ (by omega)).trans hLoc.supDstOffP] at hP
      have hS_a : evalHExpr w R A Dc w2
          (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupDstOffPtr))) (eV dvTmp5)) =
          some (locPtr + s1LocSize + 2 * nI + nE + (eIdx N ep.1 : ℕ)) :=
        evalHExpr_add hP.2 (emit_eV ((hk2 _ (by decide)).trans hT5)) (by omega)
      have hdv : w2 (locPtr + s1LocSize + 2 * nI + nE + (eIdx N ep.1 : ℕ)) =
          supDstOff N I.v I.a I.ι ep.1 := by
        simpa [heIdx_symm] using (hk2 _ (by omega)).trans
          (hLoc.supDstOff_eq ⟨(eIdx N ep.1 : ℕ), heIdx_lt⟩)
      have hsup_le := supEndOff_add_valS_le I ep.1 true (hbT ▸ hInc)
      simp only [supEndOff, ↓reduceIte] at hsup_le
      have hsup_w : supDstOff N I.v I.a I.ι ep.1 + I.ι.1 < 2 ^ w := by
        have := s1Inst_nIn_le_total I; omega
      have heV := evalHExpr_add ((evalHExpr_load hS_a).trans (congrArg some hdv))
        (emit_eV ((hk2 _ (by decide)).trans hVS)) hsup_w
      have hlg : (eAdd (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupDstOffPtr)))
          (eV dvTmp5))) (eV dvS1ValS)).LoadsGe 32 w R A Dc w2 :=
        ⟨⟨⟨hP.1, trivial⟩, _, hS_a, by omega⟩, trivial⟩
      obtain ⟨wf, rf, ef, hrf, vf, frf⟩ := evalMemStmt_hAssign (dst := dvTmp4)
        (e := eAdd (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupDstOffPtr)))
          (eV dvTmp5))) (eV dvS1ValS)) (om := omc) (rem := r2) (by omega) (by decide)
        ⟨⟨⟨dv200 h200, trivial⟩, dv200 h200⟩, dv200 h200⟩ hlt2 hlg heV
        (rem_step_ok hrc (rem_sub2 hr1 hr2 le_rfl) (by dsimp only [hExprCost]; omega))
      exact ⟨wf, rf, ef, rem_sub3 hr1 hr2 hrf (by dsimp only [hExprCost]; omega),
        by have hI' : I.supInc ep.1 true := hbT ▸ hInc
           simp [S1Inst.payGrid, hbT, hI', supEndOff, vf],
        fun x hx hne => (frf x hx hne).trans (hk2 x hx)⟩

private lemma payGrids_step_setup {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u libOff basePtr locPtr k : ℕ} {Dc : ℕ → ℕ}
    (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w) (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E < 2 ^ w)
    (hHdrLen : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length)
    (I : S1Inst E.T) (hCap : I.total < 2 ^ (w - 1))
    (v : Fin (Fintype.card N.V)) (hIv : I.v = (Fintype.equivFin N.V).symm v)
    (hk_lt : k < 2 * Fintype.card N.E)
    (hPayLen : (Finset.univ : Finset (N.E × Bool)).toList.length = 2 * Fintype.card N.E)
    {wc omc : ℕ → ℕ} {rc : ℕ} (hwc : ∀ x, wc x < 2 ^ w) (hrc : 300 * w + 2200 ≤ rc)
    (hS1 : S1MemOK S E libOff basePtr wc) (hTbl : wc dvTblPtr = basePtr)
    (hLoc : S1LocMemOK I locPtr wc) (hVt : wc dvS1Vert = v.val) (hVS : wc dvS1ValS = I.ι.1)
    (hPayI : wc dvPayI = k) :
    let ep := (Finset.univ : Finset (N.E × Bool)).toList[k]'(by rw [hPayLen]; exact hk_lt)
    ∃ wD rD,
      (∀ rest wf rf, evalMemStmt w R A u Dc rest wD omc rD = some (wf, omc, rf) →
        evalMemStmt w R A u Dc (mSeqList [payBodyS1, payBodyS2, payBodyS3, payBodyS4, rest])
          wc omc rc = some (wf, omc, rf)) ∧
      rc - (300 * w + 2200) ≤ rD ∧ (∀ x, wD x < 2 ^ w) ∧
      wD dvTmp5 = (eIdx N ep.1 : ℕ) ∧ wD dvTmp6 = ep.2.toNat ∧
      wD dvTmp4 = (I.payGrid ep.1 ep.2).srcOff ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp4, dvTmp5, dvTmp6] → wD x = wc x) := by
  intro ep
  let nE := Fintype.card N.E; let nV := Fintype.card N.V
  have hBody := s1BodyMemOK_of hS1
  have hPow2 : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
  have h1_w : 1 < 2 ^ w := by omega
  have h2_w : 2 < 2 ^ w := by omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have h2nE_half : 2 * nE < 2 ^ (w - 1) := by
    have := hBody.payGrd_le; have := hBody.payGrd_ge; omega
  have hnE_half : nE < 2 ^ (w - 1) := by omega
  have hk_half : k < 2 ^ (w - 1) := lt_trans hk_lt h2nE_half
  have hnVnE_half : nV * nE < 2 ^ (w - 1) := by
    have := hBody.supInc_le; have := hBody.supInc_ge; dsimp only [nV, nE]; omega
  have hGrd_val := hBody.payGrd_val ⟨k, hk_lt⟩; dsimp only at hGrd_val
  have heIdx_lt : (eIdx N ep.1 : ℕ) < nE := (eIdx N ep.1).isLt
  have heIdx_symm : (eIdx N).symm ⟨(eIdx N ep.1 : ℕ), heIdx_lt⟩ = ep.1 :=
    (eIdx N).symm_apply_apply ep.1
  have hpg_bnd : wc (basePtr + s1OffPayGrdPtr) + 2 * k + 1 < 2 ^ w := by
    have := hBody.payGrd_le; omega
  have hPG := s1Inst_tbl_load (S := S) (E := E) (w := w) (R := R) (A := A) (Dc := Dc)
    hBase200 hBaseW hHdrLen hTbl s1OffPayGrdPtr (by decide)
  have heT5_a := evalHExpr_add hPG.2
    (evalHExpr_mul (evalHExpr_const h2_w) (emit_eV hPayI) (by omega) hk_half) (by omega)
  have heT5 := (evalHExpr_load heT5_a).trans (congrArg some hGrd_val.1)
  have heT5_lg : (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayGrdPtr)))
      (eMul (eC 2) (eV dvPayI)))).LoadsGe 32 w R A Dc wc :=
    ⟨⟨hPG.1, ⟨trivial, trivial⟩⟩, _, heT5_a, by have := hBody.payGrd_ge; omega⟩
  obtain ⟨wA, rA, eA, hrA, vA, frA⟩ := evalMemStmt_hAssign (dst := dvTmp5)
    (e := eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayGrdPtr)))
      (eMul (eC 2) (eV dvPayI)))) (om := omc) (rem := rc) (by omega) (by decide)
    ⟨⟨dv200 h200, trivial⟩, ⟨trivial, dv200 h200⟩⟩ hwc heT5_lg heT5
    (by dsimp only [hExprCost]; omega)
  have hwA_lt := (evalMemStmt_props w R A u Dc (by omega) rc _ wc omc wA omc rA eA hwc).2
  have hA_PG := s1Inst_tbl_load (S := S) (E := E) (w := w) (R := R) (A := A) (Dc := Dc)
    hBase200 hBaseW hHdrLen ((frA _ (by decide) (by decide)).trans hTbl) s1OffPayGrdPtr (by decide)
  rw [frA (basePtr + s1OffPayGrdPtr) (by omega) (dvNeAdd (s := dvTmp5) hBase200).symm] at hA_PG
  have heT6_a := evalHExpr_add hA_PG.2 (evalHExpr_add (evalHExpr_mul (evalHExpr_const h2_w)
    (emit_eV ((frA _ (by decide) (by decide)).trans hPayI)) (by omega) hk_half)
    (evalHExpr_const h1_w) (by omega)) (by omega)
  have hA_pgv : wA (wc (basePtr + s1OffPayGrdPtr) + (2 * k + 1)) = ep.2.toNat := by
    have hge := hBody.payGrd_ge
    simpa [Nat.add_assoc] using (frA _ (by omega) (by dsimp [dvTmp5]; omega)).trans hGrd_val.2
  have heT6_lg : (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayGrdPtr)))
      (eAdd (eMul (eC 2) (eV dvPayI)) (eC 1)))).LoadsGe 32 w R A Dc wA :=
    ⟨⟨hA_PG.1, ⟨⟨trivial, trivial⟩, trivial⟩⟩, _, heT6_a, by have := hBody.payGrd_ge; omega⟩
  obtain ⟨wB, rB, eB, hrB, vB, frB⟩ := evalMemStmt_hAssign (dst := dvTmp6)
    (e := eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayGrdPtr)))
      (eAdd (eMul (eC 2) (eV dvPayI)) (eC 1)))) (om := omc) (rem := rA) (by omega) (by decide)
    ⟨⟨dv200 h200, trivial⟩, ⟨⟨trivial, dv200 h200⟩, trivial⟩⟩ hwA_lt heT6_lg
    ((evalHExpr_load heT6_a).trans (congrArg some hA_pgv))
    (rem_step_ok hrc hrA (by dsimp only [hExprCost]; omega))
  have hwB_lt := (evalMemStmt_props w R A u Dc (by omega) rA _ wA omc wB omc rB eB hwA_lt).2
  have hB_eq : ∀ x, 32 ≤ x → x ∉ [dvTmp5, dvTmp6] → wB x = wc x := fun x hx hn =>
    (frB x hx (fun h => hn (by simp [h]))).trans (frA x hx (fun h => hn (by simp [h])))
  have hB_t5 : wB dvTmp5 = (eIdx N ep.1 : ℕ) := (frB _ (by decide) (by decide)).trans vA
  have hB_SI := s1Inst_tbl_load (S := S) (E := E) (w := w) (R := R) (A := A) (Dc := Dc)
    hBase200 hBaseW hHdrLen ((hB_eq _ (by decide) (by decide)).trans hTbl)
    s1OffSupIncPtr (by decide)
  rw [hB_eq _ (by omega) (eNotMem200 (by omega))] at hB_SI
  have hB_NE := s1Inst_tbl_load (S := S) (E := E) (w := w) (R := R) (A := A) (Dc := Dc)
    hBase200 hBaseW hHdrLen ((hB_eq _ (by decide) (by decide)).trans hTbl) s1OffNE (by decide)
  rw [(hB_eq _ (by omega) (eNotMem200 (by omega))).trans hS1.hdr_nE] at hB_NE
  change _ ∧ evalHExpr w R A Dc wB _ = some nE at hB_NE
  have hve_lt : v.val * nE + (eIdx N ep.1 : ℕ) < nV * nE := by
    calc v.val * nE + (eIdx N ep.1 : ℕ) < v.val * nE + nE := by omega
      _ = (v.val + 1) * nE := by rw [Nat.add_one_mul]
      _ ≤ nV * nE := Nat.mul_le_mul_right _ v.isLt
  have hB_si_bnd : wc (basePtr + s1OffSupIncPtr) + 2 * (v.val * nE + (eIdx N ep.1 : ℕ)) +
      ep.2.toNat < 2 ^ w := by
    have := hBody.supInc_le; have : ep.2.toNat ≤ 1 := by cases ep.2 <;> decide
    dsimp only [nV, nE] at hve_lt ⊢; omega
  have heT4_a := evalHExpr_add hB_SI.2 (evalHExpr_add (evalHExpr_mul (evalHExpr_const h2_w)
    (evalHExpr_add (evalHExpr_mul (emit_eV ((hB_eq _ (by decide) (by decide)).trans hVt))
      hB_NE.2 (by omega) hnE_half) (emit_eV hB_t5) (by omega))
    (by omega) (lt_trans hve_lt hnVnE_half)) (emit_eV vB) (by omega)) (by omega)
  have hsi_val := hBody.supInc_val v ⟨(eIdx N ep.1 : ℕ), heIdx_lt⟩; dsimp only at hsi_val
  have hinc_mem : wB (wc (basePtr + s1OffSupIncPtr) +
      (2 * (v.val * nE + (eIdx N ep.1 : ℕ)) + ep.2.toNat)) =
      if I.supInc ep.1 ep.2 then 1 else 0 := by
    have hsg := hBody.supInc_ge
    rw [hB_eq _ (by omega) (eNotMem200 (by omega))]
    cases hb' : ep.2
    · simp only [Bool.toNat_false, add_zero]
      simpa [S1Inst.supInc, hb', heIdx_symm, hIv] using hsi_val.1
    · simp only [Bool.toNat_true]
      simpa [S1Inst.supInc, hb', heIdx_symm, hIv, Nat.add_assoc] using hsi_val.2
  have heT4_lg : (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffSupIncPtr)))
      (eAdd (eMul (eC 2) (eAdd (eMul (eV dvS1Vert)
        (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))) (eV dvTmp5))) (eV dvTmp6)))).LoadsGe
      32 w R A Dc wB :=
    ⟨⟨hB_SI.1, ⟨⟨trivial, ⟨⟨trivial, hB_NE.1⟩, trivial⟩⟩, trivial⟩⟩,
      _, heT4_a, by have := hBody.supInc_ge; omega⟩
  obtain ⟨wC, rC, eC_, hrC, vC, frC⟩ := evalMemStmt_hAssign (dst := dvTmp4)
    (e := eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffSupIncPtr)))
      (eAdd (eMul (eC 2) (eAdd (eMul (eV dvS1Vert)
        (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))) (eV dvTmp5))) (eV dvTmp6))))
    (om := omc) (rem := rB) (by omega) (by decide)
    ⟨⟨dv200 h200, trivial⟩,
      ⟨⟨trivial, ⟨⟨dv200 h200, ⟨dv200 h200, trivial⟩⟩, dv200 h200⟩⟩, dv200 h200⟩⟩
    hwB_lt heT4_lg ((evalHExpr_load heT4_a).trans (congrArg some hinc_mem))
    (rem_step_ok hrc (rem_sub2 hrA hrB le_rfl) (by dsimp only [hExprCost]; omega))
  have hwC_lt := (evalMemStmt_props w R A u Dc (by omega) rB _ wB omc wC omc rC eC_ hwB_lt).2
  have hC_eq : ∀ x, 32 ≤ x → x ∉ [dvTmp4, dvTmp5, dvTmp6] → wC x = wc x := fun x hx hn =>
    (frC x hx (fun h => hn (by simp [h]))).trans (hB_eq x hx (fun h => hn (by simp [h])))
  have hC_loc : S1LocMemOK I locPtr wC :=
    s1LocMemOK_of_frame hLoc (hC_eq _ (by decide) (by decide))
      fun x hx1 _ => hC_eq x (by omega) (eNotMem200 (by omega))
  have hrC_lo : rc - (300 * w + 1600) ≤ rC :=
    rem_sub3 hrA hrB hrC (by dsimp only [hExprCost]; omega)
  obtain ⟨wD, rD, eD, hrD, vD_t4, hD_fr⟩ :=
    payGrids_step_srcOff (S := S) hw h200 (by omega) hLocW I hCap ep hwC_lt
      (by omega : 600 ≤ rC) hC_loc ((hC_eq _ (by decide) (by decide)).trans hVS)
      ((frC _ (by decide) (by decide)).trans hB_t5)
      ((frC _ (by decide) (by decide)).trans vB) vC
  have hwD_lt := (evalMemStmt_props w R A u Dc (by omega) rC _ wC omc wD omc rD eD hwC_lt).2
  refine ⟨wD, rD, fun rest wf rf eR =>
      hMemStmt_seq_eq (by omega) hwc eA (hMemStmt_seq_eq (by omega) hwA_lt eB
        (hMemStmt_seq_eq (by omega) hwB_lt eC_ (hMemStmt_seq_eq (by omega) hwC_lt eD eR))),
    rem_sub2 hrC_lo hrD (by omega), hwD_lt,
    (hD_fr _ (by decide) (by decide)).trans ((frC _ (by decide) (by decide)).trans hB_t5),
    (hD_fr _ (by decide) (by decide)).trans ((frC _ (by decide) (by decide)).trans vB),
    vD_t4, fun x hx hn => (hD_fr x hx (fun h => hn (by simp [h]))).trans (hC_eq x hx hn)⟩

private lemma payGrids_step {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u libOff basePtr sPtr locPtr opsPtr opsBase hpBase maxA maxWc k : ℕ}
    {Dc : ℕ → ℕ} (hw : 4 ≤ w) (hBase200 : 200 ≤ basePtr) (hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocOps : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ opsPtr)
    (hOps200 : 200 ≤ opsPtr) (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsBase + 2 * Fintype.card N.E * gridNumOps E.P.W.Sm) ≤ hpBase)
    (hHpW : hpBase + 2 * Fintype.card N.E *
      (26 + 10 * E.P.W.bS + 2 * (E.P.W.Sm + 1) * (E.P.W.bS + 4)) < 2 ^ w)
    (hOpsHalf : opsBase + 2 * Fintype.card N.E * gridNumOps E.P.W.Sm < 2 ^ (w - 1))
    (hsDisj : sPtr + Fintype.card N.E ≤ locPtr ∨
      hpBase + 2 * Fintype.card N.E *
        (26 + 10 * E.P.W.bS + 2 * (E.P.W.Sm + 1) * (E.P.W.bS + 4)) ≤ sPtr)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    (a : N.I → ℕ) (valS : ℕ) (valSep : N.E → ℕ) (v : Fin (Fintype.card N.V))
    (hCap : (mkS1 E a valS valSep v).total < 2 ^ (w - 1)) (hDepPos : 1 ≤ detDepth E.T a)
    (hPaySize_half : (mkS1 E a valS valSep v).paySize < 2 ^ (w - 1))
    (hTagPayW : libOff + S1Inst.tagPay E.P + E.P.W.Sm + 9 < 2 ^ w)
    (hk_lt : k < 2 * Fintype.card N.E)
    (hPayLen : (Finset.univ : Finset (N.E × Bool)).toList.length = 2 * Fintype.card N.E)
    {wm wc omc : ℕ → ℕ} {rc : ℕ}
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hSP : wm dvS1SPtr = sPtr) (hVt : wm dvS1Vert = v.val) (hVS : wm dvS1ValS = valS)
    (hDep : wm dvS1Depth = detDepth E.T a) (hLoc : S1LocMemOK (mkS1 E a valS valSep v) locPtr wm)
    (hwc_lt : ∀ x, wc x < 2 ^ w)
    (hrc : s1EmitGridCost E.P.W.bS E.P.W.Sm w + 550 * w + 4200 ≤ rc)
    (hk : wc dvPayI = k) (hop : wc dvS1OpsPtr = opsPtr)
    {prefOps : List SymOp} (hol : wc dvS1OpsLen = opsBase + prefOps.length)
    (hlen : prefOps.length ≤ k * gridNumOps E.P.W.Sm)
    (hlo : hpBase ≤ wc dvHeap)
    (hhi : wc dvHeap ≤ hpBase + k * (26 + 10 * E.P.W.bS + 2 * (E.P.W.Sm + 1) * (E.P.W.bS + 4)))
    (hsym : SymOpsMem wc (opsPtr + 7 * opsBase) hpBase (wc dvHeap) prefOps)
    (hfr : ∀ x, 32 ≤ x → x ∉ payStepRegs →
      (x < opsPtr + 7 * opsBase ∨
        opsPtr + 7 * (opsBase + 2 * Fintype.card N.E * gridNumOps E.P.W.Sm) ≤ x) →
      (x < hpBase ∨ hpBase + 2 * Fintype.card N.E *
        (26 + 10 * E.P.W.bS + 2 * (E.P.W.Sm + 1) * (E.P.W.bS + 4)) ≤ x) → wc x = wm x) :
    let ep := (Finset.univ : Finset (N.E × Bool)).toList[k]'(by rw [hPayLen]; exact hk_lt)
    let epOps := (gridCons ((mkS1 E a valS valSep v).payGrid ep.1 ep.2)).map
      fun C => (C.shiftTag (libOff + S1Inst.tagPay E.P)).toSymOp
    let payCap := 26 + 10 * E.P.W.bS + 2 * (E.P.W.Sm + 1) * (E.P.W.bS + 4)
    ∃ wG rG,
      evalMemStmt w R A u Dc (mSeqList [payBodyS1, payBodyS2, payBodyS3, payBodyS4, payBodyS5])
        wc omc rc = some (wG, omc, rG) ∧
      rc - (s1EmitGridCost E.P.W.bS E.P.W.Sm w + 550 * w + 4200) ≤ rG ∧
      epOps.length ≤ gridNumOps E.P.W.Sm ∧
      wG dvS1OpsLen = opsBase + (prefOps ++ epOps).length ∧
      wc dvHeap ≤ wG dvHeap ∧ wG dvHeap ≤ wc dvHeap + payCap ∧
      SymOpsMem wG (opsPtr + 7 * opsBase) hpBase (wG dvHeap) (prefOps ++ epOps) ∧
      (∀ x, 32 ≤ x → x ∉ payStepRegs →
        (x < opsPtr + 7 * opsBase ∨
          opsPtr + 7 * (opsBase + 2 * Fintype.card N.E * gridNumOps E.P.W.Sm) ≤ x) →
        (x < hpBase ∨ hpBase + 2 * Fintype.card N.E * payCap ≤ x) → wG x = wc x) ∧
      wG dvPayI = wc dvPayI ∧ wG dvPayIBnd = wc dvPayIBnd := by
  intro ep epOps payCap
  let I := mkS1 E a valS valSep v
  let nI := Fintype.card N.I; let nE := Fintype.card N.E
  let PG := I.payGrid ep.1 ep.2
  change I.total < 2 ^ (w - 1) at hCap
  change S1LocMemOK I locPtr wm at hLoc
  change I.paySize < 2 ^ (w - 1) at hPaySize_half
  change k < 2 * nE at hk_lt
  change sPtr + nE < 2 ^ w at hsW
  change locPtr + s1LocSize + 2 * nI + 2 * nE ≤ opsPtr at hLocOps
  change opsPtr + 7 * (opsBase + 2 * nE * gridNumOps E.P.W.Sm) ≤ hpBase at hOpsDisj
  change hpBase + 2 * nE * payCap < 2 ^ w at hHpW
  change opsBase + 2 * nE * gridNumOps E.P.W.Sm < 2 ^ (w - 1) at hOpsHalf
  change sPtr + nE ≤ locPtr ∨ hpBase + 2 * nE * payCap ≤ sPtr at hsDisj
  change wc dvHeap ≤ hpBase + k * payCap at hhi
  change ∀ x, 32 ≤ x → x ∉ payStepRegs →
    (x < opsPtr + 7 * opsBase ∨ opsPtr + 7 * (opsBase + 2 * nE * gridNumOps E.P.W.Sm) ≤ x) →
    (x < hpBase ∨ hpBase + 2 * nE * payCap ≤ x) → wc x = wm x at hfr
  have h200 : 200 ≤ 2 ^ w := by omega
  have hPow2 : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
  have hHdrLen : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hLocW : locPtr + s1LocSize + 2 * nI + 2 * nE < 2 ^ w := by omega
  have hkeepPre : ∀ x, x < opsPtr + 7 * opsBase → 200 ≤ x → wc x = wm x := fun x hx h2 =>
    hfr x (by omega) (eNotMem200 h2) (Or.inl hx) (Or.inl (by omega))
  have hwc_tbl : wc dvTblPtr = basePtr :=
    (hfr _ (by decide) (by decide) (Or.inl (by dsimp [dvTblPtr]; omega))
      (Or.inl (by dsimp [dvTblPtr]; omega))).trans hTbl
  have hwc_sc0 : wc dvScore0 = locPtr :=
    (hfr _ (by decide) (by decide) (Or.inl (by dsimp [dvScore0]; omega))
      (Or.inl (by dsimp [dvScore0]; omega))).trans hLoc.loc_ptr
  have hwc_S1 : S1MemOK S E libOff basePtr wc :=
    s1MemOK_of_eq_words S E libOff basePtr (by omega) wc fun i =>
      (hkeepPre (basePtr + i.val) (by omega) (by omega)).trans (hS1.mem_range_ge32 i.val i.isLt)
  have hwc_loc : S1LocMemOK I locPtr wc :=
    s1LocMemOK_of_frame hLoc (hwc_sc0.trans hLoc.loc_ptr.symm)
      fun x hx1 hx2 => hkeepPre x (by omega) (by omega)
  obtain ⟨wD, rD, e14, hrD, hwD_lt, hD_t5, hD_t6, vD_t4, hD_eq⟩ :=
    payGrids_step_setup S E hw h200 hBase200 hLoc200 hLocW hHdrLen I hCap v rfl hk_lt hPayLen
      hwc_lt (by omega : 300 * w + 2200 ≤ rc) hwc_S1 hwc_tbl hwc_loc
      ((hfr _ (by decide) (by decide) (Or.inl (by dsimp [dvS1Vert]; omega))
        (Or.inl (by dsimp [dvS1Vert]; omega))).trans hVt)
      ((hfr _ (by decide) (by decide) (Or.inl (by dsimp [dvS1ValS]; omega))
        (Or.inl (by dsimp [dvS1ValS]; omega))).trans hVS) hk
  change wD dvTmp5 = (eIdx N ep.1 : ℕ) at hD_t5
  change wD dvTmp6 = ep.2.toNat at hD_t6
  have heIdx_lt : (eIdx N ep.1 : ℕ) < nE := (eIdx N ep.1).isLt
  have heIdx_symm : (eIdx N).symm ⟨(eIdx N ep.1 : ℕ), heIdx_lt⟩ = ep.1 :=
    (eIdx N).symm_apply_apply ep.1
  have h2nE_half : 2 * nE < 2 ^ (w - 1) := by
    have := (s1BodyMemOK_of hS1).payGrd_le; have := (s1BodyMemOK_of hS1).payGrd_ge
    dsimp only [nE]; omega
  have hPG_sizeW : PG.gOff + PG.size < 2 ^ (w - 1) := by
    have hidx2 : 2 * (eIdx N ep.1 : ℕ) + ep.2.toNat + 1 ≤ 2 * nE := by
      cases ep.2 <;> simp <;> omega
    have h1 : PG.gOff + PG.size = I.pOff + (2 * (eIdx N ep.1 : ℕ) + ep.2.toNat + 1) * I.paySize :=
      by simp only [PG, S1Inst.payGrid, GridParams.size, GridParams.cs, S1Inst.paySize,
          Nat.add_one_mul, I, mkS1]; ring
    have h2 := Nat.mul_le_mul_right I.paySize hidx2
    have h3 : I.pOff + 2 * nE * I.paySize = I.dOff := rfl
    have h4 : I.dOff ≤ I.total := by dsimp [S1Inst.total, S1Inst.zOff]; omega
    omega
  have hPG_srcW : PG.srcOff < 2 ^ (w - 1) := by
    by_cases hinc : I.supInc ep.1 ep.2
    · have := (supEndOff_add_valS_le I ep.1 ep.2 hinc).trans (s1Inst_nIn_le_total I)
      simpa [PG, S1Inst.payGrid, hinc] using lt_of_le_of_lt this hCap
    · have : I.zOff ≤ I.total := by dsimp [S1Inst.total]; omega
      simpa [PG, S1Inst.payGrid, hinc] using lt_of_le_of_lt this hCap
  have hPG_srcLenW : PG.srcLen < 2 ^ (w - 1) := by
    have hle : I.ι.2 ep.1 ≤ I.payMax := Finset.le_sup (Finset.mem_univ _)
    have htot : I.payMax ≤ I.total := by dsimp [S1Inst.total]; omega
    simpa [PG, S1Inst.payGrid] using lt_of_le_of_lt (hle.trans htot) hCap
  have hrss_le : I.rSS + (eIdx N ep.1 : ℕ) * E.P.W.bS + E.P.W.bS ≤ I.recSize := by
    have h1 := Nat.mul_le_mul_right E.P.W.bS (show (eIdx N ep.1 : ℕ) + 1 ≤ nE from heIdx_lt)
    rw [Nat.add_one_mul] at h1
    dsimp [S1Inst.recSize, S1Inst.rInc, S1Inst.rSS, S1Inst.rS, S1Inst.nE, nE, I, mkS1] at h1 ⊢
    omega
  have hrec_tot := s1Inst_recSize_add_le I hDepPos
  have hPG_shW : 0 < PG.sb → 0 < PG.S → 1 < PG.R →
      PG.shOff + PG.sb < 2 ^ (w - 1) ∧ PG.shStr < 2 ^ (w - 1) := fun _ _ _ =>
    ⟨by change I.nIn + I.rSS + (eIdx N ep.1 : ℕ) * E.P.W.bS + E.P.W.bS < 2 ^ (w - 1); omega,
     by change I.recSize < 2 ^ (w - 1); omega⟩
  have hk_ops : prefOps.length + gridNumOps E.P.W.Sm ≤ 2 * nE * gridNumOps E.P.W.Sm := by
    calc prefOps.length + gridNumOps E.P.W.Sm
        ≤ k * gridNumOps E.P.W.Sm + gridNumOps E.P.W.Sm := by omega
      _ = (k + 1) * gridNumOps E.P.W.Sm := by rw [Nat.add_one_mul]
      _ ≤ 2 * nE * gridNumOps E.P.W.Sm := Nat.mul_le_mul_right _ hk_lt
  have hk_cap : wc dvHeap + payCap ≤ hpBase + 2 * nE * payCap := by
    have := Nat.mul_le_mul_right payCap (show k + 1 ≤ 2 * nE from hk_lt)
    rw [Nat.add_one_mul] at this; omega
  have hD_keep : ∀ (wm' : ℕ → ℕ), (∀ x, 32 ≤ x → x ∉ gridHdrRegs → wm' x = wD x) →
      ∀ x, 32 ≤ x → x ∉ payStepRegs →
      (x < opsPtr + 7 * opsBase ∨ opsPtr + 7 * (opsBase + 2 * nE * gridNumOps E.P.W.Sm) ≤ x) →
      (x < hpBase ∨ hpBase + 2 * nE * payCap ≤ x) → wm' x = wm x := fun wm' hgm x hx hn ho hh =>
    (hgm x hx fun h => hn (mem_sub_all h)).trans
      ((hD_eq x hx fun h => hn (mem_sub_all h)).trans (hfr x hx hn ho hh))
  have hD_keepL : ∀ (wm' : ℕ → ℕ), (∀ x, 32 ≤ x → x ∉ gridHdrRegs → wm' x = wD x) →
      ∀ x, 32 ≤ x → x ∉ payStepRegs → x < opsPtr + 7 * opsBase → wm' x = wm x :=
    fun wm' hgm x hx hn hl => hD_keep wm' hgm x hx hn (Or.inl hl) (Or.inl (by omega))
  have hD_tbl : ∀ (wm' : ℕ → ℕ), (∀ x, 32 ≤ x → x ∉ gridHdrRegs → wm' x = wD x) →
      ∀ off < s1HdrSize, (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
        evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some (wm (basePtr + off)) :=
    fun wm' hgm off hoff => by
      have h := s1Inst_tbl_load (S := S) (E := E) (w := w) (R := R) (A := A) (Dc := Dc)
        hBase200 hBaseW hHdrLen
        ((hD_keepL wm' hgm _ (by decide) (by decide) (by dsimp [dvTblPtr]; omega)).trans hTbl)
        off hoff
      rwa [hD_keepL wm' hgm _ (by omega) (eNotMem200 (by omega)) (by omega)] at h
  have hD_loc : ∀ (wm' : ℕ → ℕ), (∀ x, 32 ≤ x → x ∉ gridHdrRegs → wm' x = wD x) →
      ∀ off < s1LocSize, (eLoad (eAdd (eV dvScore0) (eC off))).LoadsGe 32 w R A Dc wm' ∧
        evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvScore0) (eC off))) = some (wm (locPtr + off)) :=
    fun wm' hgm off hoff => by
      have h := s1Inst_loc_load (w := w) (R := R) (A := A) (Dc := Dc) (by omega) (by omega)
        ((hD_keepL wm' hgm _ (by decide) (by decide) (by dsimp [dvScore0]; omega)).trans
          hLoc.loc_ptr) off hoff
      rwa [hD_keepL wm' hgm _ (by omega) (eNotMem200 (by omega)) (by omega)] at h
  let tE := eLoad (eAdd (eV dvTblPtr) (eC s1OffTagPay))
  let sOE := eV dvTmp4
  let sLE := eLoad (eAdd (eV dvS1SPtr) (eV dvTmp5))
  let rE := eAdd (eV dvS1Depth) (eC 1)
  let sE := eLoad (eAdd (eV dvScore0) (eC s1LocSpay))
  let gOE := eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocPOff)))
    (eMul (eAdd (eMul (eC 2) (eV dvTmp5)) (eV dvTmp6))
      (eLoad (eAdd (eV dvScore0) (eC s1LocPaySize))))
  let shOE := eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocNIn)))
    (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocRSS)))
      (eMul (eV dvTmp5) (eLoad (eAdd (eV dvTblPtr) (eC s1OffBS)))))
  let shSE := eLoad (eAdd (eV dvScore0) (eC s1LocRecSize))
  let sbE := eLoad (eAdd (eV dvTblPtr) (eC s1OffBS))
  let smE := eLoad (eAdd (eV dvTblPtr) (eC s1OffSM))
  have hGridCost : s1EmitGridCost PG.sb PG.smax w +
      hExprCost w tE + hExprCost w sOE + hExprCost w sLE + hExprCost w rE + hExprCost w sE +
      hExprCost w gOE + hExprCost w shOE + hExprCost w shSE + hExprCost w sbE +
      hExprCost w smE ≤ s1EmitGridCost E.P.W.bS E.P.W.Sm w + 250 * w + 2000 := by
    dsimp only [PG, S1Inst.payGrid, I, mkS1, tE, sOE, sLE, rE, sE, gOE, shOE, shSE, sbE, smE,
      hExprCost]
    omega
  obtain ⟨wG, rG, eG, hrG, hGLen, vG_ol, vG_hp_lo, vG_hp_hi, hG_sym, frG⟩ :=
    evalMemStmt_hS1EmitGrid (R := R) (A := A) (u := u) (Dc := Dc) hw
      (tagOff := libOff + S1Inst.tagPay E.P) PG
      (opsPtr := opsPtr) (opsLen := opsBase + prefOps.length) (hp0 := wc dvHeap)
      (by simp [PG, S1Inst.payGrid])
      (by have := hEO.small_lt; dsimp [PG, S1Inst.payGrid, GridParams.cs, I, mkS1]; omega)
      (by have := hEO.small_lt; dsimp [PG, S1Inst.payGrid, I, mkS1]; omega)
      (by have := hEO.small_lt; dsimp [PG, S1Inst.payGrid, I, mkS1]; omega)
      hPG_sizeW hPG_srcW hPG_srcLenW hPG_shW hTagPayW
      (by change opsPtr + 7 * (opsBase + prefOps.length + gridNumOps E.P.W.Sm) ≤ wc dvHeap; omega)
      hOps200
      (show wc dvHeap + payCap < 2 ^ w by omega)
      (by change opsBase + prefOps.length + gridNumOps E.P.W.Sm < 2 ^ (w - 1); omega)
      (om := omc) (rem := rD) hwD_lt
      ((hD_eq _ (by decide) (by decide)).trans hop)
      ((hD_eq _ (by decide) (by decide)).trans hol)
      (hD_eq _ (by decide) (by decide))
      (tE := tE) (sOE := sOE) (sLE := sLE) (rE := rE) (sE := sE)
      (gOE := gOE) (shOE := shOE) (shSE := shSE) (sbE := sbE) (smE := smE)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨dv200 h200, trivial⟩ (dv200 h200) ⟨dv200 h200, dv200 h200⟩ ⟨dv200 h200, trivial⟩
      ⟨dv200 h200, trivial⟩
      ⟨⟨dv200 h200, trivial⟩, ⟨⟨⟨trivial, dv200 h200⟩, dv200 h200⟩, ⟨dv200 h200, trivial⟩⟩⟩
      ⟨⟨dv200 h200, trivial⟩, ⟨⟨dv200 h200, trivial⟩, ⟨dv200 h200, ⟨dv200 h200, trivial⟩⟩⟩⟩
      ⟨dv200 h200, trivial⟩ ⟨dv200 h200, trivial⟩ ⟨dv200 h200, trivial⟩
      (fun wm' hgm => by
        have := hD_tbl wm' hgm s1OffTagPay (by decide); rwa [hS1.hdr_tagPay] at this)
      (fun wm' hgm => ⟨trivial, emit_eV ((hgm _ (by decide) (by decide)).trans vD_t4)⟩)
      (fun wm' hgm => by
        have hsp := (hD_keepL wm' hgm _ (by decide) (by decide)
          (by dsimp [dvS1SPtr]; omega)).trans hSP
        have hks := hD_keep wm' hgm (sPtr + (eIdx N ep.1 : ℕ)) (by omega)
          (eNotMem200 (by omega))
          (hsDisj.imp (fun h => by omega) (fun h => by omega))
          (hsDisj.imp (fun h => by omega) (fun h => by omega))
        have hsv : wm' (sPtr + (eIdx N ep.1 : ℕ)) = valSep ep.1 := by
          simpa [heIdx_symm] using hks.trans (hs ⟨(eIdx N ep.1 : ℕ), heIdx_lt⟩)
        have heA := evalHExpr_add (w := w) (R := R) (A := A) (Dc := Dc) (emit_eV hsp)
          (emit_eV ((hgm dvTmp5 (by decide) (by decide)).trans hD_t5)) (by omega)
        exact ⟨⟨⟨trivial, trivial⟩, _, heA, by omega⟩,
          (evalHExpr_load heA).trans (congrArg some hsv)⟩)
      (fun wm' hgm => ⟨⟨trivial, trivial⟩, evalHExpr_add
        (emit_eV ((hD_keepL wm' hgm _ (by decide) (by decide)
          (by dsimp [dvS1Depth]; omega)).trans hDep))
        (evalHExpr_const (by omega)) (s1Inst_depth_succ_lt I hCap)⟩)
      (fun wm' hgm => by have := hD_loc wm' hgm s1LocSpay (by decide); rwa [hLoc.Spay_eq] at this)
      (fun wm' hgm => by
        have hp0 := hD_loc wm' hgm s1LocPOff (by decide); rw [hLoc.pOff_eq] at hp0
        have hps := hD_loc wm' hgm s1LocPaySize (by decide); rw [hLoc.paySize_eq] at hps
        have h2e : 2 * (eIdx N ep.1 : ℕ) + ep.2.toNat < 2 ^ w := by cases ep.2 <;> simp <;> omega
        have hgo : I.pOff + (2 * (eIdx N ep.1 : ℕ) + ep.2.toNat) * I.paySize < 2 ^ (w - 1) := by
          have : PG.gOff = I.pOff + (2 * (eIdx N ep.1 : ℕ) + ep.2.toNat) * I.paySize := rfl; omega
        have hm := evalHExpr_mul (evalHExpr_add (evalHExpr_mul (evalHExpr_const (by omega))
          (emit_eV ((hgm dvTmp5 (by decide) (by decide)).trans hD_t5)) (by omega) (by omega))
          (emit_eV ((hgm dvTmp6 (by decide) (by decide)).trans hD_t6)) h2e) hps.2
          (by omega) hPaySize_half
        exact ⟨⟨hp0.1, ⟨⟨⟨trivial, trivial⟩, trivial⟩, hps.1⟩⟩,
          evalHExpr_add hp0.2 hm (by omega)⟩)
      (fun wm' hgm => by
        have hni := hD_loc wm' hgm s1LocNIn (by decide); rw [hLoc.nIn_eq] at hni
        have hrs := hD_loc wm' hgm s1LocRSS (by decide); rw [hLoc.rSS_eq] at hrs
        have hbs := hD_tbl wm' hgm s1OffBS (by decide); rw [hS1.hdr_bS] at hbs
        have hbs_h : E.P.W.bS < 2 ^ (w - 1) := by have := hEO.small_lt; omega
        have heSh := evalHExpr_add hrs.2
          (evalHExpr_mul (emit_eV ((hgm dvTmp5 (by decide) (by decide)).trans hD_t5))
            hbs.2 (by omega) hbs_h) (by omega)
        exact ⟨⟨hni.1, ⟨hrs.1, ⟨trivial, hbs.1⟩⟩⟩,
          by simpa [PG, S1Inst.payGrid, Nat.add_assoc] using evalHExpr_add hni.2 heSh (by omega)⟩)
      (fun wm' hgm => by
        have := hD_loc wm' hgm s1LocRecSize (by decide); rwa [hLoc.recSize_eq] at this)
      (fun wm' hgm => by have := hD_tbl wm' hgm s1OffBS (by decide); rwa [hS1.hdr_bS] at this)
      (fun wm' hgm => by have := hD_tbl wm' hgm s1OffSM (by decide); rwa [hS1.hdr_SM] at this)
      (rem_step_ok hrc hrD (by omega))
  have hKeepG : ∀ x, 32 ≤ x → x ∉ payStepRegs →
      (x < opsPtr + 7 * (opsBase + prefOps.length) ∨
        opsPtr + 7 * (opsBase + prefOps.length + gridNumOps E.P.W.Sm) ≤ x) →
      (x < wc dvHeap ∨ wc dvHeap + payCap ≤ x) → wG x = wc x := fun x hx hn ho hh =>
    (frG x hx (fun h => hn (mem_sub_all h)) ho hh).trans (hD_eq x hx fun h => hn (mem_sub_all h))
  have hpreG : SymOpsMem wG (opsPtr + 7 * opsBase) hpBase (wc dvHeap) prefOps :=
    symOpsMem_frame hsym
      (fun x hx1 hx2 => hKeepG x (by omega) (eNotMem200 (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)))
      (fun x hx1 hx2 => hKeepG x (by omega) (eNotMem200 (by omega))
        (Or.inr (by omega)) (Or.inl hx2))
  change wG dvS1OpsLen = opsBase + prefOps.length + epOps.length at vG_ol
  refine ⟨wG, rG, e14 _ _ _ eG, rem_sub2 hrD hrG (by omega), hGLen,
    by rw [vG_ol, List.length_append]; omega, vG_hp_lo, vG_hp_hi,
    symOpsMem_append hpreG
      (by rwa [show opsPtr + 7 * opsBase + 7 * prefOps.length =
        opsPtr + 7 * (opsBase + prefOps.length) by omega]) hlo vG_hp_lo,
    fun x hx hn ho hh => hKeepG x hx hn
      (ho.imp (fun h => by omega) (fun h => by dsimp only [nE] at hk_ops; omega))
      (hh.imp (fun h => by omega) (fun h => by dsimp only [nE] at hk_cap; omega)),
    (frG _ (by decide) (by decide) (Or.inl (by dsimp [dvPayI]; omega))
      (Or.inl (by dsimp [dvPayI]; omega))).trans (hD_eq _ (by decide) (by decide)),
    (frG _ (by decide) (by decide) (Or.inl (by dsimp [dvPayIBnd]; omega))
      (Or.inl (by dsimp [dvPayIBnd]; omega))).trans (hD_eq _ (by decide) (by decide))⟩
lemma evalMemStmt_hS1EmitPayGrids {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr sPtr locPtr opsPtr opsBase hpBase maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr) (hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocOps : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ opsPtr)
    (hOps200 : 200 ≤ opsPtr)
    (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsBase + 2 * Fintype.card N.E * gridNumOps E.P.W.Sm) ≤ hpBase)
    (hHpW : hpBase + 2 * Fintype.card N.E *
      (26 + 10 * E.P.W.bS + 2 * (E.P.W.Sm + 1) * (E.P.W.bS + 4)) < 2 ^ w)
    (hOpsHalf : opsBase + 2 * Fintype.card N.E * gridNumOps E.P.W.Sm < 2 ^ (w - 1))
    (hsDisj : sPtr + Fintype.card N.E ≤ locPtr ∨
      hpBase + 2 * Fintype.card N.E *
        (26 + 10 * E.P.W.bS + 2 * (E.P.W.Sm + 1) * (E.P.W.bS + 4)) ≤ sPtr)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hSP : wm dvS1SPtr = sPtr)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V)) (hVt : wm dvS1Vert = v.val) (hVS : wm dvS1ValS = valS)
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsBase) (hHp : wm dvHeap = hpBase)
    (hLoc : S1LocMemOK
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) } locPtr wm)
    {rem : ℕ}
    (hrem : s1EmitPayGridsCost (Fintype.card N.E) E.P.W.bS E.P.W.Sm w ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let payOrd := (Finset.univ : Finset (N.E × Bool)).toList
    let ops := (payOrd.flatMap fun ep => gridCons (I.payGrid ep.1 ep.2)).map
      fun C => (C.shiftTag (libOff + S1Inst.tagPay E.P)).toSymOp
    let payCap := 26 + 10 * E.P.W.bS + 2 * (E.P.W.Sm + 1) * (E.P.W.bS + 4)
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1EmitPayGrids wm om rem = some (wm', om, rem') ∧
      rem - s1EmitPayGridsCost (Fintype.card N.E) E.P.W.bS E.P.W.Sm w ≤ rem' ∧
      ops.length ≤ 2 * Fintype.card N.E * gridNumOps E.P.W.Sm ∧
      wm' dvS1OpsLen = opsBase + ops.length ∧
      hpBase ≤ wm' dvHeap ∧ wm' dvHeap ≤ hpBase + 2 * Fintype.card N.E * payCap ∧
      SymOpsMem wm' (opsPtr + 7 * opsBase) hpBase (wm' dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvPayI, dvPayIBnd, dvTmp4, dvTmp5, dvTmp6, dvGTagOff, dvGSrcOff,
          dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs, dvGLoop,
          dvGLoopBnd, dvGJ, dvGJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
          dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsBase ∨
          opsPtr + 7 * (opsBase + 2 * Fintype.card N.E * gridNumOps E.P.W.Sm) ≤ x) →
        (x < hpBase ∨ hpBase + 2 * Fintype.card N.E * payCap ≤ x) → wm' x = wm x) := by
  intro I payOrd ops payCap
  let nE := Fintype.card N.E
  have hBody := s1BodyMemOK_of hS1
  have h200 : 200 ≤ 2 ^ w := by omega
  have hPow2 : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
  have hHdrLen : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hnE_pos : 1 ≤ nE := Fintype.card_pos_iff.mpr
    ⟨(N.every_vertex_has_edge ((Fintype.equivFin N.V).symm v)).choose⟩
  have h2nE_w : 2 * nE < 2 ^ w := by have := hBody.payGrd_le; have := hBody.payGrd_ge; omega
  have hCap : I.total < 2 ^ (w - 1) := by
    have : I.total + 64 < 2 ^ (w - 1) :=
      (s1Inst_total_le_cap S E a haLe valS valSep hAdm
        ((Fintype.equivFin N.V).symm v) hwc).trans_lt hEO.tot_half
    omega
  have hPayLen : payOrd.length = 2 * nE := (s1StaticBody_lengths_and_ptrs S E basePtr).2.1
  have hPaySize_half : I.paySize < 2 ^ (w - 1) := by
    have h1 := Nat.mul_le_mul_right I.paySize (show 2 ≤ 2 * nE by omega)
    have h2 : 2 * nE * I.paySize ≤ I.total := by
      dsimp [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.nE, nE, I]; omega
    omega
  have hTagPayW : libOff + S1Inst.tagPay E.P + E.P.W.Sm + 9 < 2 ^ w := by
    have h1 := gridLib_length_ge E.P.W.bS E.P.W.Sm
    have h2 : S1Inst.tagPay E.P + (gridLib E.P.W.bS E.P.W.Sm).length = S1Inst.tagCnt E.P := rfl
    have h3 : S1Inst.tagCnt E.P + 7 = S1Inst.tagRec E.P := by simp [S1Inst.tagRec, serialLib]
    have := hEO.libOff_lt; omega
  let prefOpsFn : ℕ → List SymOp := fun k =>
    ((payOrd.take k).flatMap fun ep => gridCons (I.payGrid ep.1 ep.2)).map
      fun C => (C.shiftTag (libOff + S1Inst.tagPay E.P)).toSymOp
  let stepCost := s1EmitGridCost E.P.W.bS E.P.W.Sm w + 550 * w + 4200
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wc =>
    let k := 2 * nE - n
    n ≤ 2 * nE ∧ wc dvPayIBnd = 2 * nE ∧ wc dvPayI = k ∧ wc dvS1OpsPtr = opsPtr ∧
    wc dvS1OpsLen = opsBase + (prefOpsFn k).length ∧
    (prefOpsFn k).length ≤ k * gridNumOps E.P.W.Sm ∧
    hpBase ≤ wc dvHeap ∧ wc dvHeap ≤ hpBase + k * payCap ∧
    SymOpsMem wc (opsPtr + 7 * opsBase) hpBase (wc dvHeap) (prefOpsFn k) ∧
    (∀ x, 32 ≤ x → x ∉ payStepRegs →
      (x < opsPtr + 7 * opsBase ∨
        opsPtr + 7 * (opsBase + 2 * nE * gridNumOps E.P.W.Sm) ≤ x) →
      (x < hpBase ∨ hpBase + 2 * nE * payCap ≤ x) → wc x = wm x)
  have hmul : 2 * nE * (stepCost + 174) ≤
      2 * nE * (s1EmitGridCost E.P.W.bS E.P.W.Sm w + 800 * w + 4000) :=
    Nat.mul_le_mul_left _ (by dsimp only [stepCost]; omega)
  have hloop : ∃ wf omf rf,
      evalMemStmt w R A u Dc hS1EmitPayGrids wm om rem = some (wf, omf, rf) ∧
      rem - ((hExprCost w (eC 0) + 24) +
        (hExprCost w (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayGrdLen))) + 24) +
        ((2 * nE - 0) * (stepCost + 174) + 36)) ≤ rf ∧ Inv 0 wf := by
    refine evalMemStmt_hForRange_run (by omega) dvPayI dvPayIBnd
      (dv200 h200) (dv200 h200) (by decide)
      (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayGrdLen)))
      (mSeqList [payBodyS1, payBodyS2, payBodyS3, payBodyS4, payBodyS5]) stepCost
      (by decide) (by decide) trivial ⟨dv200 h200, trivial⟩
      wm om rem 0 (2 * nE) hwm trivial (emit_eC (Nat.two_pow_pos w))
      (fun wm1 hge => by
        have h := s1Inst_tbl_load (S := S) (E := E) (w := w) (R := R) (A := A) (Dc := Dc)
          hBase200 (by omega) hHdrLen
          ((hge _ (by decide) (by decide)).trans hTbl) s1OffPayGrdLen (by decide)
        rwa [(hge (basePtr + s1OffPayGrdLen) (by omega) (dvNeAdd (s := dvPayI) hBase200).symm).trans
          hBody.payGrdLen] at h)
      (Nat.zero_le _) h2nE_w Inv ?_ ?_ ?_ ?_
      (by dsimp only [s1EmitPayGridsCost, hExprCost, nE] at hrem hmul ⊢
          rw [Nat.sub_zero]; omega)
    · intro n x1 x2 heq ⟨hle, hb, hk, hop, hol, hlen, hlo, hhi, hsym, hfr⟩
      exact ⟨hle, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hk,
        (heq _ (by decide)).symm.trans hop, (heq _ (by decide)).symm.trans hol, hlen,
        by rwa [← heq dvHeap (by decide)], by rwa [← heq dvHeap (by decide)],
        by rw [← heq dvHeap (by decide)]
           exact symOpsMem_frame hsym (fun x _ _ => (heq x (by omega)).symm)
             (fun x _ _ => (heq x (by omega)).symm),
        fun x hx hn ho hh => (heq x hx).symm.trans (hfr x hx hn ho hh)⟩
    · intro w2 hup
      have hw2_h : w2 dvHeap = hpBase := by
        rw [hup _ (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hHp]
      refine ⟨by omega, by rw [hup _ (by decide), Function.update_self],
        by rw [hup _ (by decide), Function.update_of_ne (by decide), Function.update_self]; simp,
        by rw [hup _ (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hOP],
        by rw [hup _ (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hOL]; simp [prefOpsFn],
        by simp [prefOpsFn], by rw [hw2_h], by rw [hw2_h]; simp,
        fun k => Fin.elim0 (k.cast (by simp [prefOpsFn])),
        fun x hx hn _ _ => by
          rw [hup x hx, Function.update_of_ne fun h => hn (by simp [h]),
            Function.update_of_ne fun h => hn (by simp [h])]⟩
    · intro n wc ⟨_, hb, hk, _⟩; exact ⟨hb, hk, fun _ => by omega⟩
    · intro n wc omc rc hn ⟨hle, hb, hk, hop, hol, hlen, hlo, hhi, hsym, hfr⟩ hwc_lt hrc
      let k := 2 * nE - n
      have hk_lt : k < 2 * nE := by omega
      obtain ⟨wG, rG, eG, hrG, hGLen, vG_ol, vG_lo, vG_hi, hG_sym, frG, hG_i, hG_b⟩ :=
        payGrids_step S E hw hBase200 hs200 hLoc200 hLocOps hOps200 hsW hOpsDisj hHpW hOpsHalf
          hsDisj hEO a valS valSep v hCap hDepPos hPaySize_half hTagPayW hk_lt hPayLen
          hS1 hTbl hs hSP hVt hVS hDep hLoc hwc_lt hrc hk hop hol hlen hlo hhi hsym hfr
      let ep := payOrd[k]'(by rw [hPayLen]; exact hk_lt)
      have hpref_eq : prefOpsFn (k + 1) = prefOpsFn k ++
          ((gridCons (I.payGrid ep.1 ep.2)).map fun C =>
            (C.shiftTag (libOff + S1Inst.tagPay E.P)).toSymOp) := by
        have ht : payOrd.take (k + 1) = payOrd.take k ++ [ep] := by
          simp [List.take_add_one, ep]
        simp [prefOpsFn, ht, List.flatMap_append, List.map_append]
      rw [← hpref_eq] at vG_ol hG_sym
      refine ⟨wG, omc, rG, eG, hrG, hG_i, hG_b, ?_⟩
      have hwN : ∀ x, x ≠ dvPayI → Function.update wG dvPayI (wc dvPayI + 1) x = wG x :=
        fun _ h => Function.update_of_ne h _ wG
      have hk1 : 2 * nE - (n - 1) = k + 1 := by dsimp only [k]; omega
      change wc dvHeap ≤ hpBase + k * payCap at hhi
      refine ⟨by omega, by rw [hwN _ (by decide), hG_b, hb],
        by simp [hk, hk1, k],
        by rw [hwN _ (by decide)]
           exact (frG _ (by decide) (by decide) (Or.inl (by dsimp [dvS1OpsPtr]; omega))
             (Or.inl (by dsimp [dvS1OpsPtr]; omega))).trans hop,
        by rw [hwN _ (by decide), hk1, vG_ol],
        by rw [hk1, hpref_eq, List.length_append]
           rw [Nat.add_one_mul]; exact Nat.add_le_add hlen hGLen,
        by rw [hwN _ (by decide)]; exact le_trans hlo vG_lo,
        by rw [hwN _ (by decide), hk1, Nat.add_one_mul]; omega,
        by rw [hwN _ (by decide), hk1]
           exact symOpsMem_frame hG_sym (fun x _ _ => hwN x (by dsimp [dvPayI]; omega))
             (fun x _ _ => hwN x (by dsimp [dvPayI]; omega)),
        fun x hx hxn ho hh =>
          (hwN x fun h => hxn (by simp [h])).trans
            ((frG x hx hxn ho hh).trans (hfr x hx hxn ho hh))⟩
  obtain ⟨wf, omf, rf, hevf, hrf, _, _, _, _, vF_ol, vF_len, vF_lo, vF_hi, hF_sym, hF_fr⟩ :=
    hloop
  rw [evalMemStmt_om_eq (by omega) rem _ wm om wf omf rf hS1EmitPayGrids_noStoreOut hevf] at hevf
  have hpref_full : prefOpsFn (2 * nE - 0) = ops := by
    simp [prefOpsFn, List.take_of_length_le (le_of_eq hPayLen), ops, payOrd]
  rw [hpref_full] at vF_ol vF_len hF_sym
  exact ⟨wf, rf, hevf,
    by dsimp only [s1EmitPayGridsCost, hExprCost, nE] at hrem hrf hmul ⊢
       rw [Nat.sub_zero] at hrf; omega,
    by simpa [nE] using vF_len, vF_ol, vF_lo, vF_hi, hF_sym, hF_fr⟩

private lemma emitProg_ops_split {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (I : S1Inst T) (libOff : ℕ) :
    let nE := Fintype.card N.E
    let fc := [I.selFinal, I.zeroCon] ++ I.payFinals ++ I.agreeCons ++ I.padConsAll
    let recOp := ((I.recCon (S1Inst.tagRec I.P)).shiftTag libOff).toSymOp
    let fcOps := fc.map fun C => (C.shiftTag libOff).toSymOp
    let selOps := (gridCons I.selGrid).map fun C => (C.shiftTag (libOff + S1Inst.tagSel)).toSymOp
    let payOps := ((Finset.univ : Finset (N.E × Bool)).toList.flatMap
      fun ep => gridCons (I.payGrid ep.1 ep.2)).map
      fun C => (C.shiftTag (libOff + S1Inst.tagPay I.P)).toSymOp
    let serOps := (serialCons I.CS (nE * I.P.W.ib) (pickRule I.cc) I.cntLayout).map
      fun C => (C.shiftTag (libOff + S1Inst.tagCnt I.P)).toSymOp
    (I.prog.ops.map fun op => match op with
      | .repeatBlock c x t args => .repeatBlock c x (t + libOff) args
      | .s1Repeat c r x t a => .s1Repeat c r x t a) =
    (([recOp] ++ fcOps) ++ selOps ++ payOps) ++ serOps := by
  have hsh : ∀ k l (xs : List FCon),
      ((xs.map (FCon.shiftTag k)).map fun C => (C.shiftTag l).toSymOp) =
      xs.map fun C => (C.shiftTag (l + k)).toSymOp := by
    intro k l xs; simp only [List.map_map]; congr 1; funext C
    cases C; simp [FCon.shiftTag, FCon.toSymOp]; omega
  have htop : (I.prog.ops.map fun op => match op with
      | .repeatBlock c x t args => .repeatBlock c x (t + libOff) args
      | .s1Repeat c r x t a => .s1Repeat c r x t a) =
      I.s1Cons.map fun C => (C.shiftTag libOff).toSymOp := by
    simp only [S1Inst.prog, progOfFCons, List.map_map]
    exact List.map_congr_left fun C _ => by cases C; rfl
  rw [htop, S1Inst.s1Cons]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [hsh S1Inst.tagSel libOff (gridCons I.selGrid),
    hsh (S1Inst.tagPay I.P) libOff _,
    hsh (S1Inst.tagCnt I.P) libOff _]
  simp only [List.append_assoc, List.cons_append, List.nil_append, S1Inst.nE]

private lemma emitProg_zero {w R A u arrEnd : ℕ} {Dc : ℕ → ℕ}
    (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w) {w0 w1a om : ℕ → ℕ} {r1a : ℕ}
    (hlt1 : ∀ x, w1a x < 2 ^ w) (hge1 : ∀ x, 32 ≤ x → w1a x = w0 x)
    (hv0_hp : w0 dvHeap = arrEnd) (hr1a : 300 ≤ r1a) :
    ∃ w1d r1d,
      evalMemStmt w R A u Dc
        (mSeqList [hAssign dvS1NHid (eC 0), hAssign dvS1OpsPtr (eV dvHeap),
          hAssign dvS1OpsLen (eC 0)]) w1a om r1a = some (w1d, om, r1d) ∧
      r1a - 300 ≤ r1d ∧ w1d dvS1NHid = 0 ∧ w1d dvS1OpsPtr = arrEnd ∧ w1d dvS1OpsLen = 0 ∧
      (∀ x, 32 ≤ x → x ∉ [dvS1NHid, dvS1OpsPtr, dvS1OpsLen] → w1d x = w0 x) := by
  obtain ⟨w1b, r1b, e1b, hrb, v1b, fr1b⟩ := evalMemStmt_hAssign (dst := dvS1NHid)
    (e := eC 0) (om := om) (rem := r1a) (by omega) (by decide) trivial
    hlt1 trivial (emit_eC (Nat.two_pow_pos w)) (by dsimp only [hExprCost]; omega)
  have hlt1b := (evalMemStmt_props w R A u Dc (by omega) r1a _ w1a om w1b om r1b e1b hlt1).2
  have h1b_hp := (fr1b _ (by decide) (by decide)).trans ((hge1 _ (by decide)).trans hv0_hp)
  obtain ⟨w1c, r1c, e1c, hrc, v1c, fr1c⟩ := evalMemStmt_hAssign (dst := dvS1OpsPtr)
    (e := eV dvHeap) (om := om) (rem := r1b) (by omega) (by decide) (dv200 h200)
    hlt1b trivial (emit_eV h1b_hp) (rem_step_ok hr1a hrb (by dsimp only [hExprCost]; omega))
  have hlt1c := (evalMemStmt_props w R A u Dc (by omega) r1b _ w1b om w1c om r1c e1c hlt1b).2
  obtain ⟨w1d, r1d, e1d, hrd, v1d, fr1d⟩ := evalMemStmt_hAssign (dst := dvS1OpsLen)
    (e := eC 0) (om := om) (rem := r1c) (by omega) (by decide) trivial
    hlt1c trivial (emit_eC (Nat.two_pow_pos w))
    (rem_step_ok hr1a (rem_sub2 hrb hrc le_rfl) (by dsimp only [hExprCost]; omega))
  exact ⟨w1d, r1d, hMemStmt_seq_eq (by omega) hlt1 e1b (hMemStmt_seq_eq (by omega) hlt1b e1c e1d),
    rem_sub3 hrb hrc hrd (by dsimp only [hExprCost]; omega),
    ((fr1d _ (by decide) (by decide)).trans (fr1c _ (by decide) (by decide))).trans v1b,
    (fr1d _ (by decide) (by decide)).trans v1c, v1d,
    fun x hx hn => ((fr1d x hx fun h => hn (by simp [h])).trans
      (fr1c x hx fun h => hn (by simp [h]))).trans
      ((fr1b x hx fun h => hn (by simp [h])).trans (hge1 x hx))⟩

private lemma emitProg_stage1 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u libOff basePtr locPtr maxA maxWc : ℕ} {Dc : ℕ → ℕ}
    (hw : 4 ≤ w) (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P + s1MaxArgWords N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm w0 w1a om : ℕ → ℕ}
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V)) (hVS : wm dvS1ValS = valS)
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (h0_keep : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvS1NIn, dvAcc1, dvI, dvIBnd, dvE, dvEBnd,
      dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] →
      (x < locPtr ∨ locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ x) →
      w0 x = wm x)
    (h1_keep : ∀ x, 32 ≤ x → w1a x = w0 x) (hlt1 : ∀ x, w1a x < 2 ^ w)
    (hv0_sc0 : w0 dvScore0 = locPtr)
    (hv0_hp : w0 dvHeap = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
    (hv0_nin : w0 dvS1NIn = (mkS1 E a valS valSep v).nIn)
    (hCore :
      let I := mkS1 E a valS valSep v
      w0 (locPtr + s1LocNIn) = I.nIn ∧ w0 (locPtr + s1LocPayMax) = I.payMax ∧
      w0 (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
      w0 (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I ∧
      w0 (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I ∧
      w0 (locPtr + s1LocSupDstOffPtr) =
        locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ∧
      w0 (locPtr + s1LocRefOff) = supEndOff N I.v I.a I.ι (S1Inst.refEnd N I.v) ∧
      w0 (locPtr + s1LocAgrPtr) =
        w0 (locPtr + s1LocDSrcPtr) + w0 (locPtr + s1LocDSrcLen) +
          w0 (locPtr + s1LocDDstLen) + w0 (locPtr + s1LocSSrcLen) + w0 (locPtr + s1LocSDstLen) ∧
      w0 (locPtr + s1LocAgrPtr) =
        wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) ∧
      w0 (locPtr + s1LocAgrLen) =
        ((Finset.univ : Finset (N.E × Bool)).toList.filter fun ep =>
          if ep.2 then N.supDst ep.1 = I.v else N.supSrc ep.1 = I.v).length ∧
      (∀ i : Fin (Fintype.card N.I),
        w0 (locPtr + s1LocSize + i.val) = demSrcOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ i : Fin (Fintype.card N.I),
        w0 (locPtr + s1LocSize + Fintype.card N.I + i.val) =
          demDstOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ e : Fin (Fintype.card N.E),
        w0 (locPtr + s1LocSize + 2 * Fintype.card N.I + e.val) =
          supSrcOff N I.v I.a I.ι ((eIdx N).symm e)) ∧
      (∀ e : Fin (Fintype.card N.E),
        w0 (locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E + e.val) =
          supDstOff N I.v I.a I.ι ((eIdx N).symm e)))
    {r1a : ℕ} (hr1a : s1CompLayoutCost w ≤ r1a) :
    let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
    let I := mkS1 E a valS valSep v
    ∃ w2 r2,
      evalMemStmt w R A u Dc hS1CompLayout w1a om r1a = some (w2, om, r2) ∧
      r1a - s1CompLayoutCost w ≤ r2 ∧ (∀ x, w2 x < 2 ^ w) ∧
      S1MemOK S E libOff basePtr w2 ∧ S1LocMemOK I locPtr w2 ∧
      w2 (locPtr + s1LocAgrPtr) = wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) ∧
      w2 dvS1NIn = I.nIn ∧ w2 dvS1NHid = I.numHid ∧ w2 dvS1OpsPtr = arrEnd ∧
      w2 dvS1OpsLen = 0 ∧ w2 dvHeap = arrEnd + 7 * s1MaxOps N E.P ∧
      (∀ x, 32 ≤ x → x ∉ progRegs → (x < locPtr ∨ arrEnd ≤ x) → w2 x = wm x) := by
  intro arrEnd I
  have hBody := s1BodyMemOK_of hS1
  have hHdrLen : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hsoVH : s1OffVertHdrPtr < s1HdrSize := by decide
  have hvg := hBody.vertHdr_ge; have hvl := hBody.vertHdr_le; have hv_lt := v.isLt
  have h1_S1 : S1MemOK S E libOff basePtr w1a :=
    s1MemOK_of_eq_words S E libOff basePtr (by omega) w1a fun i =>
      (h1_keep _ (by omega)).trans
        ((h0_keep _ (by omega) (eNotMem200 (by omega)) (Or.inl (by omega))).trans
          (hS1.mem_range_ge32 i.val i.isLt))
  have h1_vh : w1a (basePtr + s1OffVertHdrPtr) = wm (basePtr + s1OffVertHdrPtr) :=
    (h1_keep _ (by omega)).trans (h0_keep _ (by omega) (eNotMem200 (by omega)) (Or.inl (by omega)))
  let vSlot := wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8
  have h1_sl : w1a vSlot = wm vSlot :=
    (h1_keep vSlot (by omega)).trans
      (h0_keep vSlot (by omega) (eNotMem200 (by omega)) (Or.inl (by omega)))
  rcases hCore with ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14⟩
  have h1_agrPV : w1a (locPtr + s1LocAgrPtr) =
      w1a (w1a (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) := by
    rw [h1_vh, show wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8 = vSlot from rfl, h1_sl,
      h1_keep (locPtr + s1LocAgrPtr) (by omega)]
    exact hc9
  obtain ⟨w2, r2, e2, hr2, h2_loc, h2_agrP, v2_nh, v2_op, v2_ol, v2_hp, fr2⟩ :=
    evalMemStmt_hS1CompLayout S E hw hBase200 hLoc200 (by omega) hEO (om := om) (rem := r1a)
      hlt1 h1_S1
      ((h1_keep _ (by decide)).trans ((h0_keep _ (by decide) (by decide)
        (Or.inl (by dsimp [dvTblPtr]; omega))).trans hTbl))
      a haLe hDepPos valS valSep hAdm hwc v
      ((h1_keep _ (by decide)).trans ((h0_keep _ (by decide) (by decide)
        (Or.inl (by dsimp [dvS1Depth]; omega))).trans hDep))
      ((h1_keep _ (by decide)).trans ((h0_keep _ (by decide) (by decide)
        (Or.inl (by dsimp [dvS1Wc]; omega))).trans hWc))
      ((h1_keep _ (by decide)).trans ((h0_keep _ (by decide) (by decide)
        (Or.inl (by dsimp [dvS1ValS]; omega))).trans hVS))
      ((h1_keep _ (by decide)).trans hv0_sc0) ((h1_keep _ (by decide)).trans hv0_hp)
      ⟨(h1_keep _ (by omega)).trans hc1, (h1_keep _ (by omega)).trans hc2,
       (h1_keep _ (by omega)).trans hc3, (h1_keep _ (by omega)).trans hc4,
       (h1_keep _ (by omega)).trans hc5, (h1_keep _ (by omega)).trans hc6,
       (h1_keep _ (by omega)).trans hc7,
       by rw [h1_keep (locPtr + s1LocAgrPtr) (by omega), h1_keep (locPtr + s1LocDSrcPtr) (by omega),
              h1_keep (locPtr + s1LocDSrcLen) (by omega),
              h1_keep (locPtr + s1LocDDstLen) (by omega),
              h1_keep (locPtr + s1LocSSrcLen) (by omega),
              h1_keep (locPtr + s1LocSDstLen) (by omega)]; exact hc8,
       h1_agrPV, (h1_keep _ (by omega)).trans hc10,
       fun i => (h1_keep _ (by omega)).trans (hc11 i),
       fun i => (h1_keep _ (by omega)).trans (hc12 i),
       fun e => (h1_keep _ (by omega)).trans (hc13 e),
       fun e => (h1_keep _ (by omega)).trans (hc14 e)⟩ hr1a
  have h2_keep : ∀ x, 32 ≤ x → x ∉ progRegs → (x < locPtr ∨ arrEnd ≤ x) → w2 x = wm x :=
    fun x hx hn hdl =>
      (fr2 x hx (fun h => hn (mem_sub_all h))
        (hdl.imp id fun h => by dsimp only [arrEnd] at h; omega)).trans
        ((h1_keep x hx).trans (h0_keep x hx (fun h => hn (mem_sub_all h)) hdl))
  have h2_agr : w2 (locPtr + s1LocAgrPtr) = wm vSlot := by
    rw [h2_agrP, h1_vh]; exact h1_sl
  exact ⟨w2, r2, e2, hr2,
    (evalMemStmt_props w R A u Dc (by omega) r1a _ w1a om w2 om r2 e2 hlt1).2,
    s1MemOK_of_eq_words S E libOff basePtr (by omega) w2 (fun i =>
      (h2_keep _ (by omega) (eNotMem200 (by omega)) (Or.inl (by omega))).trans
        (hS1.mem_range_ge32 i.val i.isLt)),
    h2_loc, h2_agr,
    (fr2 _ (by decide) (by decide) (Or.inl (by dsimp [dvS1NIn]; omega))).trans
      ((h1_keep _ (by decide)).trans hv0_nin),
    v2_nh, v2_op, v2_ol, v2_hp, h2_keep⟩

private lemma emitProg_stage2 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u libOff basePtr locPtr maxA maxWc : ℕ} {Dc : ℕ → ℕ}
    (hw : 4 ≤ w) (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P + s1MaxArgWords N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm w2 om : ℕ → ℕ} {r2 : ℕ}
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V)) (hVt : wm dvS1Vert = v.val)
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (gIdx : Fin (gIList N E.T.KI).length)
    (hgIdx : (gIList N E.T.KI)[gIdx.val] = detGI E.T a) (hGI : wm dvS1GI = gIdx.val)
    (hw2_lt : ∀ x, w2 x < 2 ^ w) (h2_S1 : S1MemOK S E libOff basePtr w2)
    (h2_loc : S1LocMemOK (mkS1 E a valS valSep v) locPtr w2)
    (h2_agr : w2 (locPtr + s1LocAgrPtr) = wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8))
    (v2_nin : w2 dvS1NIn = (mkS1 E a valS valSep v).nIn)
    (v2_nh : w2 dvS1NHid = (mkS1 E a valS valSep v).numHid)
    (v2_op : w2 dvS1OpsPtr = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
    (v2_ol : w2 dvS1OpsLen = 0)
    (v2_hp : w2 dvHeap = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P)
    (h2_keep : ∀ x, 32 ≤ x → x ∉ progRegs →
      (x < locPtr ∨ locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ x) →
      w2 x = wm x)
    (hr2 : s1EmitRecConCost (E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)) w ≤ r2) :
    let nI := Fintype.card N.I; let nE := Fintype.card N.E
    let arrEnd := locPtr + s1LocSize + 2 * nI + 2 * nE
    let hp0 := arrEnd + 7 * s1MaxOps N E.P
    let arity := E.P.W.arity nE nI
    let I := mkS1 E a valS valSep v
    let recOp := ((I.recCon (S1Inst.tagRec E.P)).shiftTag libOff).toSymOp
    ∃ w3 r3,
      evalMemStmt w R A u Dc hS1EmitRecCon w2 om r2 = some (w3, om, r3) ∧
      r2 - s1EmitRecConCost arity w ≤ r3 ∧
      (∀ x, w3 x < 2 ^ w) ∧ S1MemOK S E libOff basePtr w3 ∧ S1LocMemOK I locPtr w3 ∧
      w3 (locPtr + s1LocAgrPtr) = w3 (w3 (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) ∧
      w3 dvS1NIn = I.nIn ∧ w3 dvS1NHid = I.numHid ∧ w3 dvS1OpsPtr = arrEnd ∧
      w3 dvS1OpsLen = 1 ∧ w3 dvHeap = hp0 + 2 * arity ∧
      SymOpMem w3 arrEnd recOp hp0 (hp0 + 2 * arity) ∧
      (∀ x, 32 ≤ x → x ∉ progRegs →
        (x < locPtr ∨ hp0 + s1MaxArgWords N E.P ≤ x) → w3 x = wm x) := by
  intro nI nE arrEnd hp0 arity I recOp
  have hBody := s1BodyMemOK_of hS1
  have hHdrLen : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hsoVH : s1OffVertHdrPtr < s1HdrSize := by decide
  have hsoAg : s1LocAgrPtr < s1LocSize := by decide
  have hvg := hBody.vertHdr_ge; have hvl := hBody.vertHdr_le; have hv_lt := v.isLt
  have harity_hp : 2 * arity ≤ s1MaxArgWords N E.P := by
    dsimp only [arity, nE, nI, s1MaxArgWords]; omega
  change hp0 + s1MaxArgWords N E.P < 2 ^ w at hLocW
  obtain ⟨w3, r3, e3, hr3, v3_ol, v3_hp, op3_mem, fr3⟩ :=
    evalMemStmt_hS1EmitRecCon (R := R) (A := A) (u := u) (Dc := Dc) S E hw
      (opsPtr := arrEnd) (opsLen := 0) (hp0 := hp0) hBase200 hLoc200
      (by dsimp only [hp0, s1MaxOps]; omega) (by dsimp only [arrEnd]; omega)
      le_rfl (by dsimp only [arity, nE, nI] at harity_hp; omega)
      (Nat.two_pow_pos (w - 1)) hEO (om := om) (rem := r2) hw2_lt h2_S1
      ((h2_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvTblPtr]; omega))).trans hTbl)
      a haLe hDepPos valS valSep hAdm hwc v
      ((h2_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvS1Vert]; omega))).trans hVt)
      gIdx hgIdx
      ((h2_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvS1GI]; omega))).trans hGI)
      ((h2_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvS1Depth]; omega))).trans hDep)
      ((h2_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvS1Wc]; omega))).trans hWc)
      v2_op v2_ol v2_hp h2_loc hr2
  have h3_keepL : ∀ x, 32 ≤ x → x < arrEnd →
      x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvAcc2, dvI,
        dvIBnd, dvS1OpsLen, dvHeap] → w3 x = w2 x := fun x hx hxa hn =>
    fr3 x hx hn (Or.inl (by omega)) (Or.inl (by dsimp only [hp0]; omega))
  have h3_keep : ∀ x, 32 ≤ x → x ∉ progRegs →
      (x < locPtr ∨ hp0 + s1MaxArgWords N E.P ≤ x) → w3 x = wm x := fun x hx hn hdl =>
    (fr3 x hx (fun h => hn (mem_sub_all h))
      (hdl.imp (fun h => by dsimp only [arrEnd]; omega)
        (fun h => by dsimp only [hp0, s1MaxOps] at h ⊢; omega))
      (hdl.imp (fun h => by dsimp only [hp0, arrEnd]; omega)
        (fun h => by dsimp only [arity, nE, nI] at harity_hp; omega))).trans
      (h2_keep x hx hn (hdl.imp id fun h => by dsimp only [hp0, arrEnd] at h; omega))
  have h3_agrP : w3 (locPtr + s1LocAgrPtr) =
      w3 (w3 (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) := by
    have h3_vh := h3_keep (basePtr + s1OffVertHdrPtr) (by omega) (eNotMem200 (by omega))
      (Or.inl (by omega))
    have h3_sl := h3_keep (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) (by omega)
      (eNotMem200 (by omega)) (Or.inl (by omega))
    rw [h3_keepL (locPtr + s1LocAgrPtr) (by omega) (by dsimp only [arrEnd]; omega)
      (eNotMem200 (by omega)), h2_agr, h3_vh, h3_sl]
  exact ⟨w3, r3, e3, hr3,
    (evalMemStmt_props w R A u Dc (by omega) r2 _ w2 om w3 om r3 e3 hw2_lt).2,
    s1MemOK_of_eq_words S E libOff basePtr (by omega) w3 (fun i =>
      (h3_keep _ (by omega) (eNotMem200 (by omega)) (Or.inl (by omega))).trans
        (hS1.mem_range_ge32 i.val i.isLt)),
    s1LocMemOK_of_frame h2_loc
      (h3_keepL _ (by decide) (by dsimp only [arrEnd, dvScore0]; omega) (by decide))
      (fun x _ hx2 => h3_keepL x (by omega) (by dsimp only [arrEnd]; omega)
        (eNotMem200 (by omega))),
    h3_agrP,
    (h3_keepL _ (by decide) (by dsimp only [arrEnd, dvS1NIn]; omega) (by decide)).trans v2_nin,
    (h3_keepL _ (by decide) (by dsimp only [arrEnd, dvS1NHid]; omega) (by decide)).trans v2_nh,
    (h3_keepL _ (by decide) (by dsimp only [arrEnd, dvS1OpsPtr]; omega) (by decide)).trans v2_op,
    v3_ol, v3_hp, by simpa using op3_mem, h3_keep⟩
private lemma emitProg_stage3 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u libOff basePtr aPtr locPtr maxA maxWc : ℕ} {Dc : ℕ → ℕ}
    (hw : 4 ≤ w) (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (haDisj : aPtr + Fintype.card N.I ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
        7 * s1MaxOps N E.P + s1MaxArgWords N E.P ≤ aPtr)
    (haW : aPtr + Fintype.card N.I < 2 ^ w)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P + s1MaxArgWords N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm w3 om : ℕ → ℕ} {r3 : ℕ}
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hAP : wm dvS1APtr = aPtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V)) (hVt : wm dvS1Vert = v.val) (hVS : wm dvS1ValS = valS)
    (hw3_lt : ∀ x, w3 x < 2 ^ w) (h3_S1 : S1MemOK S E libOff basePtr w3)
    (h3_loc : S1LocMemOK (mkS1 E a valS valSep v) locPtr w3)
    (h3_agrP : w3 (locPtr + s1LocAgrPtr) = w3 (w3 (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8))
    (v3_nin : w3 dvS1NIn = (mkS1 E a valS valSep v).nIn)
    (v3_nh : w3 dvS1NHid = (mkS1 E a valS valSep v).numHid)
    (v3_op : w3 dvS1OpsPtr = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
    (v3_ol : w3 dvS1OpsLen = 1)
    (v3_hp : w3 dvHeap = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P + 2 * E.P.W.arity (Fintype.card N.E) (Fintype.card N.I))
    (op3_mem : SymOpMem w3
      (locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
      (((mkS1 E a valS valSep v).recCon (S1Inst.tagRec E.P)).shiftTag libOff).toSymOp
      (locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E + 7 * s1MaxOps N E.P)
      (locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E + 7 * s1MaxOps N E.P +
        2 * E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)))
    (h3_keep : ∀ x, 32 ≤ x → x ∉ progRegs →
      (x < locPtr ∨ locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
        7 * s1MaxOps N E.P + s1MaxArgWords N E.P ≤ x) → w3 x = wm x)
    (hr3 : s1EmitFixedConsCost (Fintype.card N.I) (Fintype.card N.E) w ≤ r3) :
    let nI := Fintype.card N.I; let nE := Fintype.card N.E
    let arrEnd := locPtr + s1LocSize + 2 * nI + 2 * nE
    let hp0 := arrEnd + 7 * s1MaxOps N E.P
    let arity := E.P.W.arity nE nI
    let I := mkS1 E a valS valSep v
    let fc := [I.selFinal, I.zeroCon] ++ I.payFinals ++ I.agreeCons ++ I.padConsAll
    let recOp := ((I.recCon (S1Inst.tagRec E.P)).shiftTag libOff).toSymOp
    let fcOps := fc.map fun C => (C.shiftTag libOff).toSymOp
    ∃ w4 r4,
      evalMemStmt w R A u Dc hS1EmitFixedCons w3 om r3 = some (w4, om, r4) ∧
      r3 - s1EmitFixedConsCost nI nE w ≤ r4 ∧
      (∀ x, w4 x < 2 ^ w) ∧ S1LocMemOK I locPtr w4 ∧
      w4 dvS1NIn = I.nIn ∧ w4 dvS1NHid = I.numHid ∧ w4 dvS1OpsPtr = arrEnd ∧
      w4 dvS1OpsLen = 1 + fc.length ∧ fc.length ≤ 2 + 3 * nE + 4 * nI ∧
      hp0 ≤ w4 dvHeap ∧ w4 dvHeap ≤ hp0 + 2 * arity + (4 + 10 * nE + 12 * nI) ∧
      SymOpsMem w4 arrEnd hp0 (w4 dvHeap) ([recOp] ++ fcOps) ∧
      (∀ x, 32 ≤ x → x ∉ progRegs →
        (x < locPtr ∨ hp0 + s1MaxArgWords N E.P ≤ x) → w4 x = wm x) := by
  intro nI nE arrEnd hp0 arity I fc recOp fcOps
  have hBody := s1BodyMemOK_of hS1
  have hPow2 : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
  have h2Half : 2 * nI < 2 ^ (w - 1) ∧ 2 * nE < 2 ^ (w - 1) := by
    have := hBody.padOrd_le; have := hBody.padOrd_ge
    have := hBody.payGrd_le; have := hBody.payGrd_ge
    exact ⟨by omega, by omega⟩
  have harity_hp : 2 * arity + (4 + 10 * nE + 12 * nI) ≤ s1MaxArgWords N E.P := by
    dsimp only [arity, nE, nI, s1MaxArgWords]; omega
  have hagr_le : I.agreeCons.length ≤ 2 * nE := by
    have := (s1StaticBody_lengths_and_ptrs S E basePtr).2.1
    calc I.agreeCons.length ≤ (Finset.univ : Finset (N.E × Bool)).toList.length := by
          simp only [S1Inst.agreeCons, List.length_map]; exact List.length_filter_le _ _
      _ = 2 * nE := this
  have hfc_len : fc.length ≤ 2 + 3 * nE + 4 * nI := by
    have hpf : I.payFinals.length = nE := by
      simp [S1Inst.payFinals, Finset.length_toList, Finset.card_univ, nE]
    have hpd : I.padConsAll.length = 4 * nI := by
      have := (s1StaticBody_lengths_and_ptrs S E basePtr).2.2
      calc I.padConsAll.length = ((Finset.univ : Finset (N.I × Bool)).toList.map
            fun p => (I.padCons p.1 p.2).length).sum := by
              simp [S1Inst.padConsAll, List.length_flatMap]
        _ = ((Finset.univ : Finset (N.I × Bool)).toList.map fun _ => 2).sum :=
              congrArg List.sum (List.map_congr_left fun p _ => by
                simp [S1Inst.padCons, copyPadCons])
        _ = 4 * nI := by simp [List.map_const', this, List.sum_replicate, smul_eq_mul]; omega
    simp [fc, hpf, hpd]; omega
  have hMaxOps_half : s1MaxOps N E.P < 2 ^ (w - 1) := by omega
  have hDisjA : aPtr + nI ≤ locPtr ∨ hp0 + s1MaxArgWords N E.P ≤ aPtr := haDisj
  obtain ⟨w4, r4, e4, hr4, v4_ol, v4_hp, h4_sym, fr4⟩ :=
    evalMemStmt_hS1EmitFixedCons (R := R) (A := A) (u := u) (Dc := Dc) S E hw
      (opsPtr := arrEnd) (opsLen := 1) (hp0 := hp0 + 2 * arity) hBase200 ha200 hLoc200 le_rfl
      (by dsimp only [hp0, s1MaxOps]; omega) (by dsimp only [arrEnd]; omega)
      (by dsimp only [hp0, arrEnd, arity, nE, nI] at harity_hp ⊢; omega)
      (by dsimp only [s1MaxOps] at hMaxOps_half; omega) h2Half haW
      (hDisjA.imp (fun h => by omega) (fun h => by omega))
      hEO (om := om) (rem := r3) hw3_lt h3_S1
      ((h3_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvTblPtr]; omega))).trans hTbl)
      a haLe hDepPos
      (fun i => (h3_keep _ (by omega) (eNotMem200 (by omega))
        (hDisjA.imp (fun h => by omega) (fun h => by omega))).trans (ha i))
      ((h3_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvS1APtr]; omega))).trans hAP)
      valS valSep hAdm hwc v
      ((h3_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvS1Vert]; omega))).trans hVt)
      ((h3_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvS1ValS]; omega))).trans hVS)
      v3_op v3_ol v3_hp h3_loc h3_agrP hr3
  have hw4_lt := (evalMemStmt_props w R A u Dc (by omega) r3 _ w3 om w4 om r4 e4 hw3_lt).2
  have h4_keepL : ∀ x, 32 ≤ x → x < arrEnd →
      x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
        dvAcc2, dvS1OpsLen, dvHeap] → w4 x = w3 x := fun x hx hxa hn =>
    fr4 x hx hn (Or.inl (by omega)) (Or.inl (by dsimp only [hp0]; omega))
  change w4 dvHeap = hp0 + 2 * arity + 4 + 2 * nE + 4 * I.agreeCons.length + 12 * nI at v4_hp
  change ∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6,
      dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
    (x < arrEnd + 7 * 1 ∨ arrEnd + 7 * 1 + 7 * fc.length ≤ x) →
    (x < hp0 + 2 * arity ∨
      hp0 + 2 * arity + 4 + 2 * nE + 4 * I.agreeCons.length + 12 * nI ≤ x) →
    w4 x = w3 x at fr4
  have hop3_w4 : SymOpMem w4 arrEnd recOp hp0 (hp0 + 2 * arity) :=
    symOpMem_frame op3_mem
      (fun x hx1 hx2 => fr4 x (by dsimp only [arrEnd] at hx1; omega)
        (eNotMem200 (by dsimp only [arrEnd] at hx1; omega))
        (Or.inl (by omega)) (Or.inl (by dsimp only [hp0, s1MaxOps]; omega)))
      (fun x hx1 hx2 => fr4 x (by dsimp only [hp0, arrEnd] at hx1; omega)
        (eNotMem200 (by dsimp only [hp0, arrEnd] at hx1; omega))
        (Or.inr (by dsimp only [hp0, s1MaxOps] at hx1; dsimp only [nE, nI] at hfc_len; omega))
        (Or.inl hx2))
  have h34_sym : SymOpsMem w4 arrEnd hp0 (w4 dvHeap) ([recOp] ++ fcOps) := by
    have h4' : SymOpsMem w4 (arrEnd + 7 * 1) (hp0 + 2 * arity) (w4 dvHeap) fcOps := by
      rwa [show hp0 + 2 * arity + 4 + 2 * Fintype.card N.E + 4 * I.agreeCons.length +
        12 * Fintype.card N.I = w4 dvHeap from v4_hp.symm] at h4_sym
    exact symOpsMem_append
      (fun k => by have hk0 := Nat.lt_one_iff.mp k.isLt; simpa [hk0] using hop3_w4)
      h4' (by omega) (by omega)
  exact ⟨w4, r4, e4, hr4, hw4_lt,
    s1LocMemOK_of_frame h3_loc
      (h4_keepL _ (by decide) (by dsimp only [arrEnd, dvScore0]; omega) (by decide))
      (fun x hx1 hx2 => h4_keepL x (by omega) (by dsimp only [arrEnd]; omega)
        (eNotMem200 (by omega))),
    (h4_keepL _ (by decide) (by dsimp only [arrEnd, dvS1NIn]; omega) (by decide)).trans v3_nin,
    (h4_keepL _ (by decide) (by dsimp only [arrEnd, dvS1NHid]; omega) (by decide)).trans v3_nh,
    (h4_keepL _ (by decide) (by dsimp only [arrEnd, dvS1OpsPtr]; omega) (by decide)).trans v3_op,
    v4_ol, hfc_len, by omega, by omega, h34_sym,
    fun x hx hn hdl =>
      (fr4 x hx (fun h => hn (mem_sub_all h))
        (hdl.imp (fun h => by dsimp only [arrEnd]; omega)
          (fun h => by dsimp only [hp0, s1MaxOps] at h; dsimp only [nE, nI] at hfc_len; omega))
        (hdl.imp (fun h => by dsimp only [hp0, arrEnd]; omega)
          (fun h => by omega))).trans
        (h3_keep x hx hn hdl)⟩
private lemma emitProg_stage4 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u libOff basePtr locPtr maxA maxWc : ℕ} {Dc : ℕ → ℕ}
    (hw : 4 ≤ w) (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P + s1MaxArgWords N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    (a : N.I → ℕ) (valS : ℕ) (valSep : N.E → ℕ) (v : Fin (Fintype.card N.V))
    (hCap : (mkS1 E a valS valSep v).total < 2 ^ (w - 1)) (hDepPos : 1 ≤ detDepth E.T a)
    {wm w4 om : ℕ → ℕ} {r4 : ℕ} {preOps : List SymOp}
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hVS : wm dvS1ValS = valS) (hDep : wm dvS1Depth = detDepth E.T a)
    (hw4_lt : ∀ x, w4 x < 2 ^ w) (h4_loc : S1LocMemOK (mkS1 E a valS valSep v) locPtr w4)
    (h4_op : w4 dvS1OpsPtr = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
    (h4_ol : w4 dvS1OpsLen = preOps.length)
    (hPre_le : preOps.length ≤ 3 + 3 * Fintype.card N.E + 4 * Fintype.card N.I)
    (h4_hp_lo : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P ≤ w4 dvHeap)
    (h4_hp_hi : w4 dvHeap + gridArgsCap (mkS1 E a valS valSep v).selGrid < 2 ^ w)
    (h4_sym : SymOpsMem w4
      (locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
      (locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E + 7 * s1MaxOps N E.P)
      (w4 dvHeap) preOps)
    (h4_keep : ∀ x, 32 ≤ x → x ∉ progRegs → x < locPtr → w4 x = wm x)
    (hr4 : s1EmitGridCost E.P.W.bs E.P.W.sm w + 500 * w + 1000 ≤ r4) :
    let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
    let hp0 := arrEnd + 7 * s1MaxOps N E.P
    let selOps := (gridCons (mkS1 E a valS valSep v).selGrid).map
      fun C => (C.shiftTag (libOff + S1Inst.tagSel)).toSymOp
    ∃ w5 r5,
      evalMemStmt w R A u Dc progSelGridStmt w4 om r4 = some (w5, om, r5) ∧
      r4 - (s1EmitGridCost E.P.W.bs E.P.W.sm w + 500 * w + 1000) ≤ r5 ∧
      (∀ x, w5 x < 2 ^ w) ∧ selOps.length ≤ gridNumOps E.P.W.sm ∧
      w5 dvS1OpsLen = (preOps ++ selOps).length ∧
      w4 dvHeap ≤ w5 dvHeap ∧ w5 dvHeap ≤ w4 dvHeap + gridArgsCap (mkS1 E a valS valSep v).selGrid ∧
      SymOpsMem w5 arrEnd hp0 (w5 dvHeap) (preOps ++ selOps) ∧
      (∀ x, 32 ≤ x → x ∉ gridAllRegs →
        (x < arrEnd + 7 * preOps.length ∨
          arrEnd + 7 * (preOps.length + gridNumOps E.P.W.sm) ≤ x) →
        (x < w4 dvHeap ∨ w4 dvHeap + gridArgsCap (mkS1 E a valS valSep v).selGrid ≤ x) →
        w5 x = w4 x) := by
  intro arrEnd hp0 selOps
  let I := mkS1 E a valS valSep v
  let SG := I.selGrid
  change I.total < 2 ^ (w - 1) at hCap
  change S1LocMemOK I locPtr w4 at h4_loc
  change hp0 ≤ w4 dvHeap at h4_hp_lo
  change hp0 + s1MaxArgWords N E.P < 2 ^ w at hLocW
  have h200 : 200 ≤ 2 ^ w := by omega
  have hPow2 : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
  have hHdrLen : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hMaxOps_half : s1MaxOps N E.P < 2 ^ (w - 1) := by omega
  have hSG_sizeW : SG.gOff + SG.size < 2 ^ (w - 1) := by
    have : I.sOff + SG.size = I.pOff := rfl
    have : I.pOff ≤ I.total := by dsimp [S1Inst.total, S1Inst.zOff, S1Inst.dOff]; omega
    dsimp [SG, S1Inst.selGrid] at *; omega
  have hSG_srcW : SG.srcOff < 2 ^ (w - 1) := by
    have := (supEndOff_le_nIn I (S1Inst.refEnd N I.v)).trans (s1Inst_nIn_le_total I)
    simpa [SG, S1Inst.selGrid] using lt_of_le_of_lt this hCap
  have hSG_srcLenW : SG.srcLen < 2 ^ (w - 1) := by
    have h1 : I.ι.1 ≤ SG.S := by dsimp [SG, S1Inst.selGrid]; omega
    have h2 := Nat.le_mul_of_pos_left SG.S (show 0 < SG.R by dsimp [SG, S1Inst.selGrid]; omega)
    have h3 : SG.R * SG.S ≤ SG.size := by
      dsimp [GridParams.size, GridParams.cs]
      calc SG.R * SG.S ≤ SG.R * SG.S + SG.smax := by omega
        _ ≤ _ * (SG.sb + 3) := Nat.le_mul_of_pos_right _ (by omega)
    have h4 : SG.srcLen = I.ι.1 := rfl; omega
  have hrec_tot := s1Inst_recSize_add_le I hDepPos
  have hSG_shW : 0 < SG.sb → 0 < SG.S → 1 < SG.R →
      SG.shOff + SG.sb < 2 ^ (w - 1) ∧ SG.shStr < 2 ^ (w - 1) := fun _ _ _ => by
    have : E.P.W.bj + E.P.W.bs ≤ I.recSize := by
      have h : I.recSize = E.P.W.bj + E.P.W.bs + Fintype.card N.E * E.P.W.bS +
        Fintype.card N.E * E.P.W.ib := rfl; omega
    exact ⟨by change I.nIn + E.P.W.bj + E.P.W.bs < 2 ^ (w - 1); omega,
      by change I.recSize < 2 ^ (w - 1); omega⟩
  have hTagSelW : libOff + S1Inst.tagSel + SG.smax + 9 < 2 ^ w := by
    have h1 := gridLib_length_ge E.P.W.bs E.P.W.sm
    have h2 : S1Inst.tagSel + (gridLib E.P.W.bs E.P.W.sm).length = S1Inst.tagPay E.P := rfl
    have h3 := gridLib_length_ge E.P.W.bS E.P.W.Sm
    have h4 : S1Inst.tagPay E.P + (gridLib E.P.W.bS E.P.W.Sm).length = S1Inst.tagCnt E.P := rfl
    have h5 : S1Inst.tagCnt E.P + 7 = S1Inst.tagRec E.P := by simp [S1Inst.tagRec, serialLib]
    have := hEO.libOff_lt; dsimp [SG, S1Inst.selGrid, I, mkS1]; omega
  have hK : ∀ (wm' : ℕ → ℕ), (∀ x, 32 ≤ x → x ∉ gridHdrRegs → wm' x = w4 x) →
      ∀ x, 32 ≤ x → x ∉ progRegs → x < locPtr → wm' x = wm x := fun wm' hgm x hx hn hl =>
    (hgm x hx fun h => hn (mem_sub_all h)).trans (h4_keep x hx hn hl)
  have hTblL : ∀ (wm' : ℕ → ℕ), (∀ x, 32 ≤ x → x ∉ gridHdrRegs → wm' x = w4 x) →
      ∀ off < s1HdrSize, (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
        evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some (wm (basePtr + off)) :=
    fun wm' hgm off hoff => by
      have h := s1Inst_tbl_load (S := S) (E := E) (w := w) (R := R) (A := A) (Dc := Dc)
        hBase200 hBaseW hHdrLen
        ((hK wm' hgm _ (by decide) (by decide) (by dsimp [dvTblPtr]; omega)).trans hTbl) off hoff
      rwa [hK wm' hgm _ (by omega) (eNotMem200 (by omega)) (by omega)] at h
  have hLocL : ∀ (wm' : ℕ → ℕ), (∀ x, 32 ≤ x → x ∉ gridHdrRegs → wm' x = w4 x) →
      ∀ off < s1LocSize, (eLoad (eAdd (eV dvScore0) (eC off))).LoadsGe 32 w R A Dc wm' ∧
        evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvScore0) (eC off))) = some (w4 (locPtr + off)) :=
    fun wm' hgm off hoff => by
      have h := s1Inst_loc_load (w := w) (R := R) (A := A) (Dc := Dc) (by omega) (by omega)
        ((hgm _ (by decide) (by decide)).trans h4_loc.loc_ptr) off hoff
      rwa [hgm _ (by omega) (eNotMem200 (by omega))] at h
  let tE := eLoad (eAdd (eV dvTblPtr) (eC s1OffTagSel))
  let sOE := eLoad (eAdd (eV dvScore0) (eC s1LocRefOff))
  let sLE := eV dvS1ValS
  let rE := eAdd (eV dvS1Depth) (eC 1)
  let sE := eLoad (eAdd (eV dvScore0) (eC s1LocSelS))
  let gOE := eLoad (eAdd (eV dvScore0) (eC s1LocSOff))
  let shOE := eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocNIn)))
    (eLoad (eAdd (eV dvTblPtr) (eC s1OffBj)))
  let shSE := eLoad (eAdd (eV dvScore0) (eC s1LocRecSize))
  let sbE := eLoad (eAdd (eV dvTblPtr) (eC s1OffBs))
  let smE := eLoad (eAdd (eV dvTblPtr) (eC s1OffSm))
  have hCost : s1EmitGridCost SG.sb SG.smax w +
      hExprCost w tE + hExprCost w sOE + hExprCost w sLE + hExprCost w rE + hExprCost w sE +
      hExprCost w gOE + hExprCost w shOE + hExprCost w shSE + hExprCost w sbE +
      hExprCost w smE ≤ s1EmitGridCost E.P.W.bs E.P.W.sm w + 500 * w + 1000 := by
    dsimp only [SG, S1Inst.selGrid, I, mkS1, tE, sOE, sLE, rE, sE, gOE, shOE, shSE, sbE, smE,
      hExprCost]
    omega
  obtain ⟨w5, r5, e5, hr5, h5_len, v5_ol, v5_lo, v5_hi, h5_sym, fr5⟩ :=
    evalMemStmt_hS1EmitGrid (R := R) (A := A) (u := u) (Dc := Dc) hw
      (tagOff := libOff + S1Inst.tagSel) SG
      (opsPtr := arrEnd) (opsLen := preOps.length) (hp0 := w4 dvHeap)
      (by simp [SG, S1Inst.selGrid])
      (by have := hEO.small_lt; dsimp [SG, S1Inst.selGrid, GridParams.cs, I, mkS1]; omega)
      (by have := hEO.small_lt; dsimp [SG, S1Inst.selGrid, I, mkS1]; omega)
      (by have := hEO.small_lt; dsimp [SG, S1Inst.selGrid, I, mkS1]; omega)
      hSG_sizeW hSG_srcW hSG_srcLenW hSG_shW hTagSelW
      (by change arrEnd + 7 * (preOps.length + (E.P.W.sm + 11)) ≤ w4 dvHeap
          dsimp only [hp0, s1MaxOps] at h4_hp_lo; omega)
      (by dsimp only [arrEnd]; omega) h4_hp_hi
      (by dsimp only [SG, S1Inst.selGrid, I, mkS1, gridNumOps, s1MaxOps] at hPre_le hMaxOps_half ⊢
          omega)
      (om := om) (rem := r4) hw4_lt h4_op h4_ol rfl
      (tE := tE) (sOE := sOE) (sLE := sLE) (rE := rE) (sE := sE)
      (gOE := gOE) (shOE := shOE) (shSE := shSE) (sbE := sbE) (smE := smE)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨dv200 h200, trivial⟩ ⟨dv200 h200, trivial⟩ (dv200 h200) ⟨dv200 h200, trivial⟩
      ⟨dv200 h200, trivial⟩ ⟨dv200 h200, trivial⟩
      ⟨⟨dv200 h200, trivial⟩, ⟨dv200 h200, trivial⟩⟩
      ⟨dv200 h200, trivial⟩ ⟨dv200 h200, trivial⟩ ⟨dv200 h200, trivial⟩
      (fun wm' hgm => by
        have := hTblL wm' hgm s1OffTagSel (by decide); rwa [hS1.hdr_tagSel] at this)
      (fun wm' hgm => by
        have := hLocL wm' hgm s1LocRefOff (by decide); rwa [h4_loc.refOff_eq] at this)
      (fun wm' hgm => ⟨trivial,
        emit_eV ((hK wm' hgm _ (by decide) (by decide) (by dsimp [dvS1ValS]; omega)).trans hVS)⟩)
      (fun wm' hgm => ⟨⟨trivial, trivial⟩, evalHExpr_add
        (emit_eV ((hK wm' hgm _ (by decide) (by decide) (by dsimp [dvS1Depth]; omega)).trans hDep))
        (evalHExpr_const (by omega)) (s1Inst_depth_succ_lt I hCap)⟩)
      (fun wm' hgm => by have := hLocL wm' hgm s1LocSelS (by decide); rwa [h4_loc.selS_eq] at this)
      (fun wm' hgm => by have := hLocL wm' hgm s1LocSOff (by decide); rwa [h4_loc.sOff_eq] at this)
      (fun wm' hgm => by
        have hni := hLocL wm' hgm s1LocNIn (by decide); rw [h4_loc.nIn_eq] at hni
        have hbj := hTblL wm' hgm s1OffBj (by decide); rw [hS1.hdr_bj] at hbj
        have : E.P.W.bj ≤ I.recSize := by
          have h : I.recSize = E.P.W.bj + E.P.W.bs + Fintype.card N.E * E.P.W.bS +
            Fintype.card N.E * E.P.W.ib := rfl; omega
        have : I.rS = E.P.W.bj := rfl
        exact ⟨⟨hni.1, hbj.1⟩, evalHExpr_add hni.2 hbj.2 (by omega)⟩)
      (fun wm' hgm => by
        have := hLocL wm' hgm s1LocRecSize (by decide); rwa [h4_loc.recSize_eq] at this)
      (fun wm' hgm => by have := hTblL wm' hgm s1OffBs (by decide); rwa [hS1.hdr_bs] at this)
      (fun wm' hgm => by have := hTblL wm' hgm s1OffSm (by decide); rwa [hS1.hdr_sm] at this)
      (by omega)
  have hw5_lt := (evalMemStmt_props w R A u Dc (by omega) r4 _ w4 om w5 om r5 e5 hw4_lt).2
  have hpre5 : SymOpsMem w5 arrEnd hp0 (w4 dvHeap) preOps :=
    symOpsMem_frame h4_sym
      (fun x hx1 hx2 => fr5 x (by dsimp only [arrEnd] at hx1; omega)
        (eNotMem200 (by dsimp only [arrEnd] at hx1; omega))
        (Or.inl (by omega)) (Or.inl (by dsimp only [hp0, s1MaxOps] at h4_hp_lo; omega)))
      (fun x hx1 hx2 => fr5 x (by dsimp only [hp0, arrEnd] at hx1; omega)
        (eNotMem200 (by dsimp only [hp0, arrEnd] at hx1; omega))
        (Or.inr (by
          dsimp only [SG, S1Inst.selGrid, I, mkS1, gridNumOps, hp0, s1MaxOps] at hPre_le hx1 ⊢
          omega))
        (Or.inl hx2))
  exact ⟨w5, r5, e5, by omega, hw5_lt, h5_len, by rw [v5_ol, List.length_append], v5_lo, v5_hi,
    symOpsMem_append hpre5 h5_sym h4_hp_lo v5_lo, fr5⟩

private lemma emitProg_stage6 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u libOff basePtr locPtr maxA maxWc : ℕ} {Dc : ℕ → ℕ}
    (hw : 4 ≤ w) (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P + s1MaxArgWords N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    (a : N.I → ℕ) (valS : ℕ) (valSep : N.E → ℕ) (v : Fin (Fintype.card N.V))
    (hCap : (mkS1 E a valS valSep v).total < 2 ^ (w - 1)) (hDepPos : 1 ≤ detDepth E.T a)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    {wm w6 om : ℕ → ℕ} {r6 : ℕ} {preOps : List SymOp}
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (hw6_lt : ∀ x, w6 x < 2 ^ w) (h6_loc : S1LocMemOK (mkS1 E a valS valSep v) locPtr w6)
    (h6_op : w6 dvS1OpsPtr = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
    (h6_ol : w6 dvS1OpsLen = preOps.length)
    (hPre_le : preOps.length + serialNumOps ≤ s1MaxOps N E.P)
    (h6_hp_lo : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P ≤ w6 dvHeap)
    (h6_hp_hi : w6 dvHeap + serialArgsCap (mkS1 E a valS valSep v).CS
        (Fintype.card N.E * E.P.W.ib) ≤
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
        7 * s1MaxOps N E.P + s1MaxArgWords N E.P)
    (h6_sym : SymOpsMem w6
      (locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
      (locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E + 7 * s1MaxOps N E.P)
      (w6 dvHeap) preOps)
    (h6_keep : ∀ x, 32 ≤ x → x ∉ progRegs → x < locPtr → w6 x = wm x)
    (hr6 : s1EmitSerialCost (mkS1 E a valS valSep v).CS (Fintype.card N.E * E.P.W.ib) w +
      600 * w + 2000 ≤ r6) :
    let I := mkS1 E a valS valSep v
    let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
    let hp0 := arrEnd + 7 * s1MaxOps N E.P
    let serOps := (serialCons I.CS (Fintype.card N.E * E.P.W.ib) (pickRule I.cc) I.cntLayout).map
      fun C => (C.shiftTag (libOff + S1Inst.tagCnt E.P)).toSymOp
    ∃ w7 r7,
      evalMemStmt w R A u Dc progSerialStmt w6 om r6 = some (w7, om, r7) ∧
      r6 - (s1EmitSerialCost I.CS (Fintype.card N.E * E.P.W.ib) w + 600 * w + 2000) ≤ r7 ∧
      w7 dvS1OpsLen = (preOps ++ serOps).length ∧
      (preOps ++ serOps).length ≤ s1MaxOps N E.P ∧
      hp0 ≤ w7 dvHeap ∧ w7 dvHeap ≤ hp0 + s1MaxArgWords N E.P ∧
      SymOpsMem w7 arrEnd hp0 (w7 dvHeap) (preOps ++ serOps) ∧
      (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff, dvSrInOff,
          dvSrInStr, dvSrCs, dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvSrA0, dvSrA1,
          dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs, dvS1OpsLen, dvHeap] →
        (x < arrEnd ∨ hp0 + s1MaxArgWords N E.P ≤ x) → w7 x = w6 x) := by
  intro I arrEnd hp0 serOps
  let nE := Fintype.card N.E; let CS := I.CS; let q := nE * E.P.W.ib
  change I.total < 2 ^ (w - 1) at hCap
  change 1 ≤ I.depth at hDepPos
  change S1LocMemOK I locPtr w6 at h6_loc
  change hp0 ≤ w6 dvHeap at h6_hp_lo
  change w6 dvHeap + serialArgsCap CS q ≤ hp0 + s1MaxArgWords N E.P at h6_hp_hi
  change hp0 + s1MaxArgWords N E.P < 2 ^ w at hLocW
  change s1EmitSerialCost CS q w + 600 * w + 2000 ≤ r6 at hr6
  have h200 : 200 ≤ 2 ^ w := by omega
  have hPow2 : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
  have hHdrLen : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hTagCntW : libOff + S1Inst.tagCnt E.P + 6 < 2 ^ w := by
    have h1 : S1Inst.tagCnt E.P + 7 = S1Inst.tagRec E.P := by simp [S1Inst.tagRec, serialLib]
    have := hEO.libOff_lt; omega
  have hCS_half : 1 + 3 * CS + q < 2 ^ (w - 1) := by
    have := hEO.small_lt; dsimp only [CS, S1Inst.CS, S1Inst.cc, I, mkS1, q, nE]; omega
  have hWc_half : I.cntLayout.W < 2 ^ (w - 1) := by
    have := hEO.small_lt; dsimp only [S1Inst.cntLayout, I, mkS1]; omega
  have hLayout_w : I.cntLayout.gOff + I.cntLayout.R * I.cntLayout.W * (CS + 2) < 2 ^ w := by
    have : I.cntLayout.gOff + I.cntLayout.R * I.cntLayout.W * (CS + 2) ≤ I.total := by
      dsimp [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff, S1Inst.cntSize,
        S1Inst.cntLayout, CS]; omega
    omega
  have hRW_w : I.cntLayout.R * I.cntLayout.W < 2 ^ w := by
    have := Nat.le_mul_of_pos_right (I.cntLayout.R * I.cntLayout.W) (show 0 < CS + 2 by omega)
    omega
  have hIn_eq : I.cntLayout.inOff + (I.cntLayout.R - 1) * I.cntLayout.inStr + q =
      I.nIn + I.depth * I.recSize + I.recSize := by
    have hd : 1 + (I.depth - 1) = I.depth := by omega
    have hmul := Nat.add_mul 1 (I.depth - 1) I.recSize
    rw [Nat.one_mul, hd] at hmul
    have hr : E.P.W.bj + E.P.W.bs + nE * E.P.W.bS + q = I.recSize := rfl
    change I.nIn + 1 * I.recSize + (E.P.W.bj + E.P.W.bs + nE * E.P.W.bS) +
      (I.depth - 1) * I.recSize + q = I.nIn + I.depth * I.recSize + I.recSize
    rw [Nat.one_mul]; omega
  have hIn_w : I.cntLayout.inOff + (I.cntLayout.R - 1) * I.cntLayout.inStr + q < 2 ^ w := by
    have h2 : I.nIn + I.depth * I.recSize ≤ I.total := by
      dsimp [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff, S1Inst.cOff]; omega
    have h3 : I.recSize ≤ I.depth * I.recSize := Nat.le_mul_of_pos_left _ hDepPos
    omega
  have hK : ∀ (wm' : ℕ → ℕ), (∀ x, 32 ≤ x → x ∉ serialHdrRegs → wm' x = w6 x) →
      ∀ x, 32 ≤ x → x ∉ progRegs → x < locPtr → wm' x = wm x := fun wm' hsm x hx hn hl =>
    (hsm x hx fun h => hn (mem_sub_all h)).trans (h6_keep x hx hn hl)
  have hTblL : ∀ (wm' : ℕ → ℕ), (∀ x, 32 ≤ x → x ∉ serialHdrRegs → wm' x = w6 x) →
      ∀ off < s1HdrSize, (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
        evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some (wm (basePtr + off)) :=
    fun wm' hsm off hoff => by
      have h := s1Inst_tbl_load (S := S) (E := E) (w := w) (R := R) (A := A) (Dc := Dc)
        hBase200 hBaseW hHdrLen
        ((hK wm' hsm _ (by decide) (by decide) (by dsimp [dvTblPtr]; omega)).trans hTbl) off hoff
      rwa [hK wm' hsm _ (by omega) (eNotMem200 (by omega)) (by omega)] at h
  have hLocL : ∀ (wm' : ℕ → ℕ), (∀ x, 32 ≤ x → x ∉ serialHdrRegs → wm' x = w6 x) →
      ∀ off < s1LocSize, (eLoad (eAdd (eV dvScore0) (eC off))).LoadsGe 32 w R A Dc wm' ∧
        evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvScore0) (eC off))) = some (w6 (locPtr + off)) :=
    fun wm' hsm off hoff => by
      have h := s1Inst_loc_load (w := w) (R := R) (A := A) (Dc := Dc) (by omega) (by omega)
        ((hsm _ (by decide) (by decide)).trans h6_loc.loc_ptr) off hoff
      rwa [hsm _ (by omega) (eNotMem200 (by omega))] at h
  let tE := eLoad (eAdd (eV dvTblPtr) (eC s1OffTagCnt))
  let csE := eLoad (eAdd (eV dvTblPtr) (eC s1OffCS))
  let qE := eMul (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))
    (eLoad (eAdd (eV dvTblPtr) (eC s1OffIb)))
  let rE := eV dvS1Depth
  let wE := eV dvS1Wc
  let gOE := eLoad (eAdd (eV dvScore0) (eC s1LocCOff))
  let inOE := eAdd (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocNIn)))
      (eLoad (eAdd (eV dvScore0) (eC s1LocRecSize))))
    (eLoad (eAdd (eV dvScore0) (eC s1LocRInc)))
  let inSE := eLoad (eAdd (eV dvScore0) (eC s1LocRecSize))
  have hCost : s1EmitSerialCost CS q w +
      hExprCost w tE + hExprCost w csE + hExprCost w qE + hExprCost w rE + hExprCost w wE +
      hExprCost w gOE + hExprCost w inOE + hExprCost w inSE ≤
      s1EmitSerialCost CS q w + 600 * w + 2000 := by
    dsimp only [tE, csE, qE, rE, wE, gOE, inOE, inSE, hExprCost]; omega
  obtain ⟨w7, r7, e7, hr7, v7_ol, v7_hp, h7_sym, fr7⟩ :=
    evalMemStmt_hS1EmitSerial (R := R) (A := A) (u := u) (Dc := Dc) hw
      (tagOff := libOff + S1Inst.tagCnt E.P) (CS := CS) (q := q)
      (opsPtr := arrEnd) (opsLen := preOps.length) (hp0 := w6 dvHeap)
      (pickRule I.cc) I.cntLayout hTagCntW hCS_half (by omega) hWc_half
      hRW_w hLayout_w hIn_w (by dsimp only [hp0] at h6_hp_lo; omega)
      (by dsimp only [arrEnd]; omega)
      (by omega) (by dsimp only [hp0] at hLocW; omega)
      (om := om) (rem := r6) hw6_lt h6_op h6_ol rfl
      (tE := tE) (csE := csE) (qE := qE) (rE := rE) (wE := wE)
      (gOE := gOE) (inOE := inOE) (inSE := inSE)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ⟨dv200 h200, trivial⟩ ⟨dv200 h200, trivial⟩
      ⟨⟨dv200 h200, trivial⟩, ⟨dv200 h200, trivial⟩⟩
      (dv200 h200) (dv200 h200) ⟨dv200 h200, trivial⟩
      ⟨⟨⟨dv200 h200, trivial⟩, ⟨dv200 h200, trivial⟩⟩, ⟨dv200 h200, trivial⟩⟩
      ⟨dv200 h200, trivial⟩
      (fun wm' hsm => by
        have := hTblL wm' hsm s1OffTagCnt (by decide); rwa [hS1.hdr_tagCnt] at this)
      (fun wm' hsm => by have := hTblL wm' hsm s1OffCS (by decide); rwa [hS1.hdr_CS] at this)
      (fun wm' hsm => by
        have hn := hTblL wm' hsm s1OffNE (by decide); rw [hS1.hdr_nE] at hn
        have hi := hTblL wm' hsm s1OffIb (by decide); rw [hS1.hdr_ib] at hi
        have hib_h : E.P.W.ib < 2 ^ (w - 1) := by
          have := hEO.arith.ib2_lt
          have := Nat.lt_two_pow_self (n := E.P.W.ib)
          have := Nat.pow_le_pow_right (n := 2) (by decide) (show E.P.W.ib ≤ w - 1 by omega)
          omega
        exact ⟨⟨hn.1, hi.1⟩, evalHExpr_mul hn.2 hi.2 (by omega) hib_h⟩)
      (fun wm' hsm => ⟨trivial,
        emit_eV ((hK wm' hsm _ (by decide) (by decide) (by dsimp [dvS1Depth]; omega)).trans hDep)⟩)
      (fun wm' hsm => ⟨trivial,
        emit_eV ((hK wm' hsm _ (by decide) (by decide) (by dsimp [dvS1Wc]; omega)).trans hWc)⟩)
      (fun wm' hsm => by have := hLocL wm' hsm s1LocCOff (by decide); rwa [h6_loc.cOff_eq] at this)
      (fun wm' hsm => by
        have hni := hLocL wm' hsm s1LocNIn (by decide); rw [h6_loc.nIn_eq] at hni
        have hrc := hLocL wm' hsm s1LocRecSize (by decide); rw [h6_loc.recSize_eq] at hrc
        have hri := hLocL wm' hsm s1LocRInc (by decide); rw [h6_loc.rInc_eq] at hri
        have hr_le := s1Inst_recSize_add_le I hDepPos
        have : I.rInc ≤ I.recSize := by dsimp [S1Inst.recSize, S1Inst.rInc]; omega
        have hb : I.nIn + I.recSize + I.rInc < 2 ^ w := by omega
        exact ⟨⟨⟨hni.1, hrc.1⟩, hri.1⟩,
          by simpa [S1Inst.cntLayout, S1Inst.recOff, Nat.one_mul] using
            evalHExpr_add (evalHExpr_add hni.2 hrc.2 (by omega)) hri.2 hb⟩)
      (fun wm' hsm => by
        have := hLocL wm' hsm s1LocRecSize (by decide); rwa [h6_loc.recSize_eq] at this)
      (by omega)
  have hpre7 : SymOpsMem w7 arrEnd hp0 (w6 dvHeap) preOps :=
    symOpsMem_frame h6_sym
      (fun x hx1 hx2 => fr7 x (by dsimp only [arrEnd] at hx1; omega)
        (eNotMem200 (by dsimp only [arrEnd] at hx1; omega))
        (Or.inl (by omega)) (Or.inl (by dsimp only [hp0] at h6_hp_lo; omega)))
      (fun x hx1 hx2 => fr7 x (by dsimp only [hp0, arrEnd] at hx1; omega)
        (eNotMem200 (by dsimp only [hp0, arrEnd] at hx1; omega))
        (Or.inr (by dsimp only [hp0] at hx1; omega)) (Or.inl hx2))
  have hserLen : serOps.length = serialNumOps := by simp [serOps, serialCons, serialNumOps]
  exact ⟨w7, r7, e7,
    by change r6 - (s1EmitSerialCost CS q w + 600 * w + 2000) ≤ r7; omega,
    by rw [v7_ol, List.length_append, hserLen],
    by rw [List.length_append, hserLen]; exact hPre_le,
    by rw [v7_hp]; omega, by rw [v7_hp]; exact h6_hp_hi,
    by rw [v7_hp]; exact symOpsMem_append hpre7 h7_sym h6_hp_lo (by omega),
    fun x hx hn hdl => fr7 x hx hn
      (hdl.imp (fun h => by omega) (fun h => by dsimp only [hp0] at h; omega))
      (hdl.imp (fun h => by dsimp only [hp0] at h6_hp_lo; omega) (fun h => by omega))⟩
private lemma emitProg_stage5 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u libOff basePtr sPtr locPtr maxA maxWc : ℕ} {Dc : ℕ → ℕ}
    (hw : 4 ≤ w) (hBase200 : 200 ≤ basePtr) (hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hsDisj : sPtr + Fintype.card N.E ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
        7 * s1MaxOps N E.P + s1MaxArgWords N E.P ≤ sPtr)
    (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P + s1MaxArgWords N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V))
    {wm w5 om : ℕ → ℕ} {r5 : ℕ} {preOps : List SymOp}
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hSP : wm dvS1SPtr = sPtr) (hVt : wm dvS1Vert = v.val) (hVS : wm dvS1ValS = valS)
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hw5_lt : ∀ x, w5 x < 2 ^ w) (h5_loc : S1LocMemOK (mkS1 E a valS valSep v) locPtr w5)
    (h5_op : w5 dvS1OpsPtr = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
    (h5_ol : w5 dvS1OpsLen = preOps.length)
    (hPre_le : preOps.length + 2 * Fintype.card N.E * gridNumOps E.P.W.Sm ≤ s1MaxOps N E.P)
    (h5_hp_lo : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P ≤ w5 dvHeap)
    (h5_hp_hi : w5 dvHeap + 2 * Fintype.card N.E *
        (26 + 10 * E.P.W.bS + 2 * (E.P.W.Sm + 1) * (E.P.W.bS + 4)) +
        serialArgsCap (mkS1 E a valS valSep v).CS (Fintype.card N.E * E.P.W.ib) ≤
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
        7 * s1MaxOps N E.P + s1MaxArgWords N E.P)
    (h5_sym : SymOpsMem w5
      (locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
      (locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E + 7 * s1MaxOps N E.P)
      (w5 dvHeap) preOps)
    (h5_keep : ∀ x, 32 ≤ x → x ∉ progRegs →
      (x < locPtr ∨ locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
        7 * s1MaxOps N E.P + s1MaxArgWords N E.P ≤ x) → w5 x = wm x)
    (hr5 : s1EmitPayGridsCost (Fintype.card N.E) E.P.W.bS E.P.W.Sm w ≤ r5) :
    let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
    let hp0 := arrEnd + 7 * s1MaxOps N E.P
    let payOps := ((Finset.univ : Finset (N.E × Bool)).toList.flatMap
      fun ep => gridCons ((mkS1 E a valS valSep v).payGrid ep.1 ep.2)).map
      fun C => (C.shiftTag (libOff + S1Inst.tagPay E.P)).toSymOp
    ∃ w6 r6,
      evalMemStmt w R A u Dc hS1EmitPayGrids w5 om r5 = some (w6, om, r6) ∧
      r5 - s1EmitPayGridsCost (Fintype.card N.E) E.P.W.bS E.P.W.Sm w ≤ r6 ∧
      (∀ x, w6 x < 2 ^ w) ∧ S1LocMemOK (mkS1 E a valS valSep v) locPtr w6 ∧
      w6 dvS1OpsPtr = arrEnd ∧ w6 dvS1OpsLen = (preOps ++ payOps).length ∧
      payOps.length ≤ 2 * Fintype.card N.E * gridNumOps E.P.W.Sm ∧
      hp0 ≤ w6 dvHeap ∧
      w6 dvHeap + serialArgsCap (mkS1 E a valS valSep v).CS (Fintype.card N.E * E.P.W.ib) ≤
        hp0 + s1MaxArgWords N E.P ∧
      SymOpsMem w6 arrEnd hp0 (w6 dvHeap) (preOps ++ payOps) ∧
      (∀ x, 32 ≤ x → x ∉ progRegs →
        (x < locPtr ∨ hp0 + s1MaxArgWords N E.P ≤ x) → w6 x = wm x) ∧
      (∀ x, 32 ≤ x → x ∉ payStepRegs → x < arrEnd → w6 x = w5 x) := by
  intro arrEnd hp0 payOps
  have hPow2 : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
  have hHdrLen : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  change hp0 ≤ w5 dvHeap at h5_hp_lo
  change hp0 + s1MaxArgWords N E.P < 2 ^ w at hLocW
  let payCap := 26 + 10 * E.P.W.bS + 2 * (E.P.W.Sm + 1) * (E.P.W.bS + 4)
  change w5 dvHeap + 2 * Fintype.card N.E * payCap +
    serialArgsCap (mkS1 E a valS valSep v).CS (Fintype.card N.E * E.P.W.ib) ≤
    hp0 + s1MaxArgWords N E.P at h5_hp_hi
  have h5_S1 : S1MemOK S E libOff basePtr w5 :=
    s1MemOK_of_eq_words S E libOff basePtr (by omega) w5 fun i =>
      (h5_keep _ (by omega) (eNotMem200 (by omega)) (Or.inl (by omega))).trans
        (hS1.mem_range_ge32 i.val i.isLt)
  obtain ⟨w6, r6, e6, hr6, h6_len, v6_ol, v6_lo, v6_hi, h6_sym, fr6⟩ :=
    evalMemStmt_hS1EmitPayGrids (R := R) (A := A) (u := u) (Dc := Dc) S E hw
      (opsPtr := arrEnd) (opsBase := preOps.length) (hpBase := w5 dvHeap)
      hBase200 hs200 hLoc200 le_rfl (by dsimp only [arrEnd]; omega) hsW
      (by dsimp only [hp0] at h5_hp_lo; omega) (by change w5 dvHeap + 2 * _ * payCap < _; omega)
      (by dsimp only [hp0] at hLocW; omega)
      (hsDisj.imp id fun h => by
        change hp0 + s1MaxArgWords N E.P ≤ sPtr at h
        change w5 dvHeap + 2 * Fintype.card N.E * payCap ≤ sPtr; omega)
      hEO (om := om) (rem := r5) hw5_lt h5_S1
      ((h5_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvTblPtr]; omega))).trans hTbl)
      a haLe hDepPos valS valSep
      (fun e => (h5_keep _ (by omega) (eNotMem200 (by omega))
        (hsDisj.imp (fun h => by omega) (fun h => by omega))).trans (hs e))
      ((h5_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvS1SPtr]; omega))).trans hSP)
      hAdm hwc v
      ((h5_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvS1Vert]; omega))).trans hVt)
      ((h5_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvS1ValS]; omega))).trans hVS)
      ((h5_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvS1Depth]; omega))).trans hDep)
      h5_op h5_ol rfl h5_loc hr5
  change w6 dvHeap ≤ w5 dvHeap + 2 * Fintype.card N.E * payCap at v6_hi
  have h6_kL : ∀ x, 32 ≤ x → x ∉ payStepRegs → x < arrEnd → w6 x = w5 x := fun x hx hn hl =>
    fr6 x hx hn (Or.inl (by omega)) (Or.inl (by dsimp only [hp0] at h5_hp_lo; omega))
  have hpre6 : SymOpsMem w6 arrEnd hp0 (w5 dvHeap) preOps :=
    symOpsMem_frame h5_sym
      (fun x hx1 hx2 => fr6 x (by dsimp only [arrEnd] at hx1; omega)
        (eNotMem200 (by dsimp only [arrEnd] at hx1; omega))
        (Or.inl (by omega)) (Or.inl (by dsimp only [hp0] at h5_hp_lo; omega)))
      (fun x hx1 hx2 => fr6 x (by dsimp only [hp0, arrEnd] at hx1; omega)
        (eNotMem200 (by dsimp only [hp0, arrEnd] at hx1; omega))
        (Or.inr (by dsimp only [hp0] at hx1; omega)) (Or.inl hx2))
  exact ⟨w6, r6, e6, hr6,
    (evalMemStmt_props w R A u Dc (by omega) r5 _ w5 om w6 om r6 e6 hw5_lt).2,
    s1LocMemOK_of_frame h5_loc
      (h6_kL _ (by decide) (by decide) (by dsimp only [arrEnd, dvScore0]; omega))
      (fun x hx1 hx2 => h6_kL x (by omega) (eNotMem200 (by omega)) (by dsimp only [arrEnd]; omega)),
    (h6_kL _ (by decide) (by decide) (by dsimp only [arrEnd, dvS1OpsPtr]; omega)).trans h5_op,
    by rw [v6_ol, List.length_append], h6_len, by omega, by omega,
    symOpsMem_append hpre6 h6_sym h5_hp_lo v6_lo,
    fun x hx hn hdl =>
      (fr6 x hx (fun h => hn (mem_sub_all h))
        (hdl.imp (fun h => by dsimp only [arrEnd]; omega)
          (fun h => by dsimp only [hp0] at h; omega))
        (hdl.imp (fun h => by dsimp only [hp0, arrEnd] at h5_hp_lo; omega)
          (fun h => by change w5 dvHeap + 2 * Fintype.card N.E * payCap ≤ x; omega))).trans
        (h5_keep x hx hn hdl),
    h6_kL⟩

private lemma emitProg_pos46 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u libOff basePtr sPtr locPtr maxA maxWc : ℕ} {Dc : ℕ → ℕ}
    (hw : 4 ≤ w) (hBase200 : 200 ≤ basePtr) (hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hsDisj : sPtr + Fintype.card N.E ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
        7 * s1MaxOps N E.P + s1MaxArgWords N E.P ≤ sPtr)
    (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P + s1MaxArgWords N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V))
    (hCap : (mkS1 E a valS valSep v).total < 2 ^ (w - 1))
    {wm w4 om : ℕ → ℕ} {r4 : ℕ}
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hSP : wm dvS1SPtr = sPtr) (hVt : wm dvS1Vert = v.val) (hVS : wm dvS1ValS = valS)
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (hw4_lt : ∀ x, w4 x < 2 ^ w) (h4_loc : S1LocMemOK (mkS1 E a valS valSep v) locPtr w4)
    (v4_op : w4 dvS1OpsPtr = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
    (v4_ol : let I := mkS1 E a valS valSep v
      w4 dvS1OpsLen = 1 + ([I.selFinal, I.zeroCon] ++ I.payFinals ++ I.agreeCons ++
        I.padConsAll).length)
    (hfc_le : let I := mkS1 E a valS valSep v
      ([I.selFinal, I.zeroCon] ++ I.payFinals ++ I.agreeCons ++ I.padConsAll).length ≤
        2 + 3 * Fintype.card N.E + 4 * Fintype.card N.I)
    (v4_hp_lo : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P ≤ w4 dvHeap)
    (v4_hp_hi : w4 dvHeap ≤ locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P + 2 * E.P.W.arity (Fintype.card N.E) (Fintype.card N.I) +
      (4 + 10 * Fintype.card N.E + 12 * Fintype.card N.I))
    (h4_sym : let I := mkS1 E a valS valSep v
      SymOpsMem w4
        (locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
        (locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E + 7 * s1MaxOps N E.P)
        (w4 dvHeap)
        ([((I.recCon (S1Inst.tagRec E.P)).shiftTag libOff).toSymOp] ++
          ([I.selFinal, I.zeroCon] ++ I.payFinals ++ I.agreeCons ++ I.padConsAll).map
            fun C => (C.shiftTag libOff).toSymOp))
    (h4_keep : ∀ x, 32 ≤ x → x ∉ progRegs →
      (x < locPtr ∨ locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
        7 * s1MaxOps N E.P + s1MaxArgWords N E.P ≤ x) → w4 x = wm x)
    (hr4 : (s1EmitGridCost E.P.W.bs E.P.W.sm w + 500 * w + 1000) +
      s1EmitPayGridsCost (Fintype.card N.E) E.P.W.bS E.P.W.Sm w +
      (s1EmitSerialCost (pickCS (pickConstsOf E.T E.P.W.ib)) (Fintype.card N.E * E.P.W.ib) w +
        600 * w + 2000) ≤ r4) :
    let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
    let hp0 := arrEnd + 7 * s1MaxOps N E.P
    let ops := (mkS1 E a valS valSep v).prog.ops.map fun op => match op with
      | .repeatBlock c x t args => .repeatBlock c x (t + libOff) args
      | .s1Repeat c r x t a => .s1Repeat c r x t a
    let c46 := (s1EmitGridCost E.P.W.bs E.P.W.sm w + 500 * w + 1000) +
      s1EmitPayGridsCost (Fintype.card N.E) E.P.W.bS E.P.W.Sm w +
      (s1EmitSerialCost (pickCS (pickConstsOf E.T E.P.W.ib)) (Fintype.card N.E * E.P.W.ib) w +
        600 * w + 2000)
    ∃ w7 r7,
      evalMemStmt w R A u Dc (mSeqList [progSelGridStmt, hS1EmitPayGrids, progSerialStmt])
        w4 om r4 = some (w7, om, r7) ∧
      r4 - c46 ≤ r7 ∧ w7 dvS1NIn = w4 dvS1NIn ∧ w7 dvS1NHid = w4 dvS1NHid ∧
      w7 dvS1OpsPtr = arrEnd ∧ w7 dvS1OpsLen = ops.length ∧ ops.length ≤ s1MaxOps N E.P ∧
      hp0 ≤ w7 dvHeap ∧ w7 dvHeap ≤ hp0 + s1MaxArgWords N E.P ∧
      SymOpsMem w7 arrEnd hp0 (w7 dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ progRegs →
        (x < locPtr ∨ hp0 + s1MaxArgWords N E.P ≤ x) → w7 x = wm x) := by
  intro arrEnd hp0 ops c46
  let nI := Fintype.card N.I; let nE := Fintype.card N.E
  let I := mkS1 E a valS valSep v
  let c4 := s1EmitGridCost E.P.W.bs E.P.W.sm w + 500 * w + 1000
  let c5 := s1EmitPayGridsCost nE E.P.W.bS E.P.W.Sm w
  let c6 := s1EmitSerialCost I.CS (nE * E.P.W.ib) w + 600 * w + 2000
  have hc46 : c4 + c5 + c6 = c46 := rfl
  change c46 ≤ r4 at hr4
  change hp0 + s1MaxArgWords N E.P < 2 ^ w at hLocW
  change hp0 ≤ w4 dvHeap at v4_hp_lo
  change w4 dvHeap ≤ hp0 + 2 * E.P.W.arity nE nI + (4 + 10 * nE + 12 * nI) at v4_hp_hi
  let fc := [I.selFinal, I.zeroCon] ++ I.payFinals ++ I.agreeCons ++ I.padConsAll
  let pre4 := [((I.recCon (S1Inst.tagRec E.P)).shiftTag libOff).toSymOp] ++
    fc.map fun C => (C.shiftTag libOff).toSymOp
  have hpre4_len : pre4.length = 1 + fc.length := by simp [pre4, Nat.add_comm]
  change w4 dvS1OpsLen = 1 + fc.length at v4_ol
  change fc.length ≤ 2 + 3 * nE + 4 * nI at hfc_le
  let payCap := 26 + 10 * E.P.W.bS + 2 * (E.P.W.Sm + 1) * (E.P.W.bS + 4)
  have hArgSum : 2 * E.P.W.arity nE nI + (4 + 10 * nE + 12 * nI) + gridArgsCap I.selGrid +
      2 * nE * payCap + serialArgsCap I.CS (nE * E.P.W.ib) = s1MaxArgWords N E.P := rfl
  obtain ⟨w5, r5, e5, hr5, hw5_lt, h5_len, v5_ol, v5_lo, v5_hi, h5_sym, fr5⟩ :=
    emitProg_stage4 S E hw hBase200 hLoc200 hLocW hEO a valS valSep v hCap hDepPos
      hS1 hTbl hVS hDep (preOps := pre4) hw4_lt h4_loc v4_op (by omega)
      (by dsimp only [nE, nI] at hfc_le; omega) v4_hp_lo
      (by change w4 dvHeap + gridArgsCap I.selGrid < 2 ^ w; omega) h4_sym
      (fun x hx hn hl => h4_keep x hx hn (Or.inl hl))
      (by change c4 ≤ r4; linarith only [hr4, hc46, Nat.zero_le c5, Nat.zero_le c6])
  change r4 - c4 ≤ r5 at hr5
  change w5 dvHeap ≤ w4 dvHeap + gridArgsCap I.selGrid at v5_hi
  have h5_kL : ∀ x, 32 ≤ x → x ∉ gridAllRegs → x < arrEnd → w5 x = w4 x := fun x hx hn hl =>
    fr5 x hx hn (Or.inl (by omega)) (Or.inl (by dsimp only [hp0] at v4_hp_lo; omega))
  have h5_keep : ∀ x, 32 ≤ x → x ∉ progRegs →
      (x < locPtr ∨ hp0 + s1MaxArgWords N E.P ≤ x) → w5 x = wm x := fun x hx hn hdl =>
    (fr5 x hx (fun h => hn (mem_sub_all h))
      (hdl.imp (fun h => by omega)
        (fun h => by dsimp only [hp0, s1MaxOps] at h; dsimp only [gridNumOps]
                     dsimp only [nE, nI] at hfc_le; omega))
      (hdl.imp (fun h => by dsimp only [hp0, arrEnd] at v4_hp_lo; omega)
        (fun h => by change w4 dvHeap + gridArgsCap I.selGrid ≤ x; omega))).trans
      (h4_keep x hx hn hdl)
  have h5_loc : S1LocMemOK I locPtr w5 :=
    s1LocMemOK_of_frame h4_loc
      (h5_kL _ (by decide) (by decide) (by dsimp only [arrEnd, dvScore0]; omega))
      (fun x hx1 hx2 => h5_kL x (by omega) (eNotMem200 (by omega)) (by dsimp only [arrEnd]; omega))
  have h5_op : w5 dvS1OpsPtr = arrEnd :=
    (h5_kL _ (by decide) (by decide) (by dsimp only [arrEnd, dvS1OpsPtr]; omega)).trans v4_op
  let selOps := (gridCons I.selGrid).map fun C => (C.shiftTag (libOff + S1Inst.tagSel)).toSymOp
  change selOps.length ≤ gridNumOps E.P.W.sm at h5_len
  have h5_ops_le : (pre4 ++ selOps).length + 2 * nE * gridNumOps E.P.W.Sm + serialNumOps ≤
      s1MaxOps N E.P := by
    rw [List.length_append]
    dsimp only [gridNumOps, serialNumOps, s1MaxOps] at h5_len ⊢
    dsimp only [nE, nI] at hfc_le ⊢; omega
  obtain ⟨w6, r6, e6, hr6, hw6_lt, h6_loc, h6_op, v6_ol, h6_len, v6_lo, v6_hi, h6_sym,
      h6_keep, h6_kL⟩ :=
    emitProg_stage5 S E hw hBase200 hs200 hLoc200 hsDisj hsW hLocW hEO a haLe hDepPos
      valS valSep hAdm hwc v (preOps := pre4 ++ selOps) hS1 hTbl hs hSP hVt hVS hDep
      hw5_lt h5_loc h5_op v5_ol
      (by change (pre4 ++ selOps).length + 2 * nE * gridNumOps E.P.W.Sm ≤ s1MaxOps N E.P; omega)
      (by omega)
      (by change w5 dvHeap + 2 * nE * payCap + serialArgsCap I.CS (nE * E.P.W.ib) ≤
            hp0 + s1MaxArgWords N E.P; omega)
      h5_sym h5_keep (rem_step_ok hr4 hr5 (by linarith only [hc46, Nat.zero_le c6]))
  change r5 - c5 ≤ r6 at hr6
  change _ ≤ 2 * nE * gridNumOps E.P.W.Sm at h6_len
  obtain ⟨w7, r7, e7, hr7, v7_ol, h7_len, v7_lo, v7_hi, h7_sym, fr7⟩ :=
    emitProg_stage6 S E hw hBase200 hLoc200 hLocW hEO a valS valSep v hCap hDepPos hwc
      hS1 hTbl hDep hWc hw6_lt h6_loc h6_op v6_ol
      (by rw [List.length_append]; omega) v6_lo v6_hi h6_sym
      (fun x hx hn hl => h6_keep x hx hn (Or.inl hl))
      (by change c6 ≤ r6; exact rem_step_ok hr4 (rem_sub2 hr5 hr6 le_rfl) (le_of_eq hc46))
  change r6 - c6 ≤ r7 at hr7
  have hKeepReg : ∀ s : ℕ, s < 200 → 32 ≤ s → s ∉ gridAllRegs → s ∉ payStepRegs →
      s ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr, dvSrCs,
        dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvSrA0, dvSrA1, dvSrA2, dvSrA3,
        dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs, dvS1OpsLen, dvHeap] → w7 s = w4 s :=
    fun s hs2 h32 hg hp hsr =>
      (fr7 s h32 hsr (Or.inl (by omega))).trans
        ((h6_kL s h32 hp (by omega)).trans
          (h5_kL s h32 hg (by dsimp only [arrEnd]; omega)))
  have hops_eq : ops =
      ((pre4 ++ selOps) ++
        ((Finset.univ : Finset (N.E × Bool)).toList.flatMap
          fun ep => gridCons (I.payGrid ep.1 ep.2)).map
          fun C => (C.shiftTag (libOff + S1Inst.tagPay E.P)).toSymOp) ++
      (serialCons I.CS (nE * E.P.W.ib) (pickRule I.cc) I.cntLayout).map
        fun C => (C.shiftTag (libOff + S1Inst.tagCnt E.P)).toSymOp := emitProg_ops_split I libOff
  exact ⟨w7, r7,
    hMemStmt_seq_eq (by omega) hw4_lt e5 (hMemStmt_seq_eq (by omega) hw5_lt e6 e7),
    rem_sub3 hr5 hr6 hr7 (le_of_eq hc46),
    hKeepReg dvS1NIn (by decide) (by decide) (by decide) (by decide) (by decide),
    hKeepReg dvS1NHid (by decide) (by decide) (by decide) (by decide) (by decide),
    (hKeepReg dvS1OpsPtr (by decide) (by decide) (by decide) (by decide) (by decide)).trans v4_op,
    by rw [hops_eq]; exact v7_ol, by rw [hops_eq]; exact h7_len, v7_lo, v7_hi,
    by rw [hops_eq]; exact h7_sym,
    fun x hx hn hdl => (fr7 x hx (fun h => hn (mem_sub_all h))
      (hdl.imp (fun h => by omega) id)).trans (h6_keep x hx hn hdl)⟩

private lemma emitProg_pos {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u libOff basePtr aPtr sPtr locPtr maxA maxWc : ℕ} {Dc : ℕ → ℕ}
    (hw : 4 ≤ w) (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr) (hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (haDisj : aPtr + Fintype.card N.I ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
        7 * s1MaxOps N E.P + s1MaxArgWords N E.P ≤ aPtr)
    (hsDisj : sPtr + Fintype.card N.E ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
        7 * s1MaxOps N E.P + s1MaxArgWords N E.P ≤ sPtr)
    (haW : aPtr + Fintype.card N.I < 2 ^ w) (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P + s1MaxArgWords N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm w0 w1a om : ℕ → ℕ}
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hAP : wm dvS1APtr = aPtr) (hSP : wm dvS1SPtr = sPtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (valS : ℕ) (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V)) (hVt : wm dvS1Vert = v.val) (hVS : wm dvS1ValS = valS)
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (gIdx : Fin (gIList N E.T.KI).length)
    (hgIdx : (gIList N E.T.KI)[gIdx.val] = detGI E.T a) (hGI : wm dvS1GI = gIdx.val)
    (h0_keep : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvS1NIn, dvAcc1, dvI, dvIBnd, dvE, dvEBnd,
      dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] →
      (x < locPtr ∨ locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ x) →
      w0 x = wm x)
    (h1_keep : ∀ x, 32 ≤ x → w1a x = w0 x) (hlt1 : ∀ x, w1a x < 2 ^ w)
    (hv0_sc0 : w0 dvScore0 = locPtr)
    (hv0_hp : w0 dvHeap = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
    (hv0_nin : w0 dvS1NIn = (mkS1 E a valS valSep v).nIn)
    (hCore :
      let I := mkS1 E a valS valSep v
      w0 (locPtr + s1LocNIn) = I.nIn ∧ w0 (locPtr + s1LocPayMax) = I.payMax ∧
      w0 (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
      w0 (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I ∧
      w0 (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I ∧
      w0 (locPtr + s1LocSupDstOffPtr) =
        locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ∧
      w0 (locPtr + s1LocRefOff) = supEndOff N I.v I.a I.ι (S1Inst.refEnd N I.v) ∧
      w0 (locPtr + s1LocAgrPtr) =
        w0 (locPtr + s1LocDSrcPtr) + w0 (locPtr + s1LocDSrcLen) +
          w0 (locPtr + s1LocDDstLen) + w0 (locPtr + s1LocSSrcLen) + w0 (locPtr + s1LocSDstLen) ∧
      w0 (locPtr + s1LocAgrPtr) =
        wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) ∧
      w0 (locPtr + s1LocAgrLen) =
        ((Finset.univ : Finset (N.E × Bool)).toList.filter fun ep =>
          if ep.2 then N.supDst ep.1 = I.v else N.supSrc ep.1 = I.v).length ∧
      (∀ i : Fin (Fintype.card N.I),
        w0 (locPtr + s1LocSize + i.val) = demSrcOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ i : Fin (Fintype.card N.I),
        w0 (locPtr + s1LocSize + Fintype.card N.I + i.val) =
          demDstOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ e : Fin (Fintype.card N.E),
        w0 (locPtr + s1LocSize + 2 * Fintype.card N.I + e.val) =
          supSrcOff N I.v I.a I.ι ((eIdx N).symm e)) ∧
      (∀ e : Fin (Fintype.card N.E),
        w0 (locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E + e.val) =
          supDstOff N I.v I.a I.ι ((eIdx N).symm e)))
    {r1a : ℕ}
    (hr1a : s1CompLayoutCost w +
      s1EmitRecConCost (E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)) w +
      s1EmitFixedConsCost (Fintype.card N.I) (Fintype.card N.E) w +
      (s1EmitGridCost E.P.W.bs E.P.W.sm w + 500 * w + 1000) +
      s1EmitPayGridsCost (Fintype.card N.E) E.P.W.bS E.P.W.Sm w +
      (s1EmitSerialCost (pickCS (pickConstsOf E.T E.P.W.ib)) (Fintype.card N.E * E.P.W.ib) w +
        600 * w + 2000) ≤ r1a) :
    let nI := Fintype.card N.I; let nE := Fintype.card N.E
    let arrEnd := locPtr + s1LocSize + 2 * nI + 2 * nE
    let hp0 := arrEnd + 7 * s1MaxOps N E.P
    let I := mkS1 E a valS valSep v
    let ops := I.prog.ops.map fun op => match op with
      | .repeatBlock c x t args => .repeatBlock c x (t + libOff) args
      | .s1Repeat c r x t a => .s1Repeat c r x t a
    let cPos := s1CompLayoutCost w + s1EmitRecConCost (E.P.W.arity nE nI) w +
      s1EmitFixedConsCost nI nE w + (s1EmitGridCost E.P.W.bs E.P.W.sm w + 500 * w + 1000) +
      s1EmitPayGridsCost nE E.P.W.bS E.P.W.Sm w +
      (s1EmitSerialCost (pickCS (pickConstsOf E.T E.P.W.ib)) (nE * E.P.W.ib) w + 600 * w + 2000)
    ∃ w7 r7,
      evalMemStmt w R A u Dc
        (mSeqList [hS1CompLayout, hS1EmitRecCon, hS1EmitFixedCons,
          progSelGridStmt, hS1EmitPayGrids, progSerialStmt]) w1a om r1a = some (w7, om, r7) ∧
      r1a - cPos ≤ r7 ∧ w7 dvS1NIn = I.prog.numIn ∧ w7 dvS1NHid = I.prog.numHid ∧
      w7 dvS1OpsPtr = arrEnd ∧ w7 dvS1OpsLen = ops.length ∧ ops.length ≤ s1MaxOps N E.P ∧
      hp0 ≤ w7 dvHeap ∧ w7 dvHeap ≤ hp0 + s1MaxArgWords N E.P ∧
      SymOpsMem w7 arrEnd hp0 (w7 dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ progRegs →
        (x < locPtr ∨ hp0 + s1MaxArgWords N E.P ≤ x) → w7 x = wm x) := by
  intro nI nE arrEnd hp0 I ops cPos
  have hCap : I.total < 2 ^ (w - 1) := by
    have : I.total + 64 < 2 ^ (w - 1) :=
      (s1Inst_total_le_cap S E a haLe valS valSep hAdm
        ((Fintype.equivFin N.V).symm v) hwc).trans_lt hEO.tot_half
    omega
  change hp0 + s1MaxArgWords N E.P < 2 ^ w at hLocW
  let c1 := s1CompLayoutCost w
  let c2 := s1EmitRecConCost (E.P.W.arity nE nI) w
  let c3 := s1EmitFixedConsCost nI nE w
  let c46 := (s1EmitGridCost E.P.W.bs E.P.W.sm w + 500 * w + 1000) +
    s1EmitPayGridsCost nE E.P.W.bS E.P.W.Sm w +
    (s1EmitSerialCost I.CS (nE * E.P.W.ib) w + 600 * w + 2000)
  have hcPos : c1 + c2 + c3 + c46 = cPos := by
    dsimp only [c1, c2, c3, c46, cPos, S1Inst.CS, S1Inst.cc, I, mkS1]; omega
  change cPos ≤ r1a at hr1a
  obtain ⟨w2, r2, e2, hr2, hw2_lt, h2_S1, h2_loc, h2_agr, v2_nin, v2_nh, v2_op, v2_ol,
      v2_hp, h2_keep⟩ :=
    emitProg_stage1 S E hw hBase200 hLoc200 hLocW hEO hS1 hTbl a haLe hDepPos valS valSep hAdm hwc
      v hVS hDep hWc h0_keep h1_keep hlt1 hv0_sc0 hv0_hp hv0_nin hCore
      (by change c1 ≤ r1a; linarith only [hr1a, hcPos, Nat.zero_le c2, Nat.zero_le c3,
            Nat.zero_le c46])
  change r1a - c1 ≤ r2 at hr2
  obtain ⟨w3, r3, e3a, hr3, hw3_lt, h3_S1, h3_loc, h3_agrP, v3_nin, v3_nh, v3_op, v3_ol,
      v3_hp, op3_mem, h3_keep⟩ :=
    emitProg_stage2 S E hw hBase200 hLoc200 hLocW hEO hS1 hTbl a haLe hDepPos valS valSep hAdm hwc
      v hVt hDep hWc gIdx hgIdx hGI hw2_lt h2_S1 h2_loc h2_agr v2_nin v2_nh v2_op v2_ol v2_hp
      h2_keep (rem_step_ok hr1a hr2 (by linarith only [hcPos, Nat.zero_le c3, Nat.zero_le c46]))
  change r2 - c2 ≤ r3 at hr3
  obtain ⟨w4, r4, e3, hr4, hw4_lt, h4_loc, v4_nin, v4_nh, v4_op, v4_ol, hfc_le,
      v4_hp_lo, v4_hp_hi, h4_sym, h4_keep⟩ :=
    emitProg_stage3 S E hw hBase200 ha200 hLoc200 haDisj haW hLocW hEO hS1 hTbl hAP
      a haLe hDepPos ha valS valSep hAdm hwc v hVt hVS hw3_lt h3_S1 h3_loc h3_agrP
      v3_nin v3_nh v3_op v3_ol v3_hp op3_mem h3_keep
      (rem_step_ok hr1a (rem_sub2 hr2 hr3 le_rfl) (by linarith only [hcPos, Nat.zero_le c46]))
  change r3 - c3 ≤ r4 at hr4
  obtain ⟨w7, r7, e46, hr7, v7_nin, v7_nh, v7_op, v7_ol, h7_len, v7_lo, v7_hi, h7_sym, h7_fr⟩ :=
    emitProg_pos46 S E hw hBase200 hs200 hLoc200 hsDisj hsW hLocW hEO a haLe hDepPos
      valS valSep hAdm hwc v hCap hS1 hTbl hs hSP hVt hVS hDep hWc
      hw4_lt h4_loc v4_op v4_ol hfc_le v4_hp_lo v4_hp_hi h4_sym h4_keep
      (rem_step_ok hr1a (rem_sub3 hr2 hr3 hr4 le_rfl) (le_of_eq hcPos))
  change r4 - c46 ≤ r7 at hr7
  exact ⟨w7, r7,
    hMemStmt_seq_eq (by omega) hlt1 e2
      (hMemStmt_seq_eq (by omega) hw2_lt e3a (hMemStmt_seq_eq (by omega) hw3_lt e3 e46)),
    rem_sub2 (rem_sub3 hr2 hr3 hr4 le_rfl) hr7 (le_of_eq hcPos),
    v7_nin.trans v4_nin, v7_nh.trans v4_nh, v7_op, v7_ol, h7_len, v7_lo, v7_hi, h7_sym, h7_fr⟩

lemma evalMemStmt_hS1EmitProg {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr aPtr sPtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr) (hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (haDisj : aPtr + Fintype.card N.I ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
        7 * s1MaxOps N E.P + s1MaxArgWords N E.P ≤ aPtr)
    (hsDisj : sPtr + Fintype.card N.E ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
        7 * s1MaxOps N E.P + s1MaxArgWords N E.P ≤ sPtr)
    (haW : aPtr + Fintype.card N.I < 2 ^ w) (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P + s1MaxArgWords N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hHp : wm dvHeap = locPtr) (hAP : wm dvS1APtr = aPtr) (hSP : wm dvS1SPtr = sPtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (valS : ℕ) (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V)) (hVt : wm dvS1Vert = v.val)
    (hVS : wm dvS1ValS = valS) (hDep : wm dvS1Depth = detDepth E.T a)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (gIdx : Fin (gIList N E.T.KI).length)
    (hgIdx : (gIList N E.T.KI)[gIdx.val] = detGI E.T a) (hGI : wm dvS1GI = gIdx.val)
    {rem : ℕ}
    (hrem : s1EmitProgCost (Fintype.card N.I) (Fintype.card N.E)
      (E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)) E.P.W.bs E.P.W.sm
      E.P.W.bS E.P.W.Sm (pickCS (pickConstsOf E.T E.P.W.ib))
      (Fintype.card N.E * E.P.W.ib) w ≤ rem) :
    let nI := Fintype.card N.I; let nE := Fintype.card N.E
    let arrEnd := locPtr + s1LocSize + 2 * nI + 2 * nE
    let hpStart := if detDepth E.T a = 0 then arrEnd else arrEnd + 7 * s1MaxOps N E.P
    let K := (E.R a).Kprog (valS, valSep) ((Fintype.equivFin N.V).symm v)
    let ops := K.ops.map fun op => match op with
      | .repeatBlock c x t args => .repeatBlock c x (t + libOff) args
      | .s1Repeat c r x t a => .s1Repeat c r x t a
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1EmitProg wm om rem = some (wm', om, rem') ∧
      rem - s1EmitProgCost nI nE (E.P.W.arity nE nI) E.P.W.bs E.P.W.sm E.P.W.bS E.P.W.Sm
        (pickCS (pickConstsOf E.T E.P.W.ib)) (nE * E.P.W.ib) w ≤ rem' ∧
      wm' dvS1NIn = K.numIn ∧ wm' dvS1NHid = K.numHid ∧
      wm' dvS1OpsPtr = arrEnd ∧ wm' dvS1OpsLen = ops.length ∧
      ops.length ≤ s1MaxOps N E.P ∧
      hpStart ≤ wm' dvHeap ∧ wm' dvHeap ≤ hpStart + s1MaxArgWords N E.P ∧
      SymOpsMem wm' arrEnd hpStart (wm' dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvAcc1, dvAcc2, dvI, dvIBnd, dvE, dvEBnd,
          dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvS1NIn, dvS1NHid,
          dvS1OpsPtr, dvS1OpsLen, dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff,
          dvGShStr, dvGSb, dvGSmax, dvGCs, dvGLoop, dvGLoopBnd, dvGJ, dvGJBnd, dvSrTagOff, dvSrCS,
          dvSrQ, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr, dvSrCs, dvSrA0, dvSrA1, dvSrA2,
          dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs, dvPayI, dvPayIBnd] →
        (x < locPtr ∨ arrEnd + 7 * s1MaxOps N E.P + s1MaxArgWords N E.P ≤ x) →
        wm' x = wm x) := by
  intro nI nE arrEnd hpStart K ops
  let c0 := s1CompOffsetsCoreCost nI nE w
  let cPos := s1CompLayoutCost w + s1EmitRecConCost (E.P.W.arity nE nI) w +
    s1EmitFixedConsCost nI nE w + (s1EmitGridCost E.P.W.bs E.P.W.sm w + 500 * w + 1000) +
    s1EmitPayGridsCost nE E.P.W.bS E.P.W.Sm w +
    (s1EmitSerialCost (pickCS (pickConstsOf E.T E.P.W.ib)) (nE * E.P.W.ib) w + 600 * w + 2000)
  let cAll := s1EmitProgCost nI nE (E.P.W.arity nE nI) E.P.W.bs E.P.W.sm E.P.W.bS E.P.W.Sm
    (pickCS (pickConstsOf E.T E.P.W.ib)) (nE * E.P.W.ib) w
  have hcAll : c0 + 500 + cPos = cAll := by dsimp only [c0, cPos, cAll, s1EmitProgCost]; omega
  change cAll ≤ rem at hrem
  have h200 : 200 ≤ 2 ^ w := by omega
  obtain ⟨w0, r0, e0, hr0, hv0_sc0, hv0_hp, hv0_nin, hv0_nIn, hv0_pm, hv0_dsP, hv0_ddP, hv0_ssP,
      hv0_sdP, hv0_ref, hv0_agrP, hv0_agrPV, hv0_agrL, hv0_ds, hv0_dd, hv0_ss, hv0_sd, fr0⟩ :=
    evalMemStmt_hS1CompOffsetsCore S E hw hBase200 ha200 hs200 hLoc200
      (haDisj.imp id fun h => by omega) (hsDisj.imp id fun h => by omega) haW hsW
      (by omega) hEO (om := om) (rem := rem) hwm hS1 hTbl hHp hAP hSP valS hVS v hVt a haLe ha
      valSep hs hAdm hwc (by change c0 ≤ rem; omega)
  change rem - c0 ≤ r0 at hr0
  have hw0_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om w0 om r0 e0 hwm).2
  have h0_dep : w0 dvS1Depth = detDepth E.T a :=
    (fr0 _ (by decide) (by decide) (Or.inl (by dsimp [dvS1Depth]; omega))).trans hDep
  obtain ⟨wF, rF, eF, hres⟩ : ∃ wF rF,
      evalMemStmt w R A u Dc
        (hIfZero (eV dvS1Depth)
          (mSeqList [hAssign dvS1NHid (eC 0), hAssign dvS1OpsPtr (eV dvHeap),
            hAssign dvS1OpsLen (eC 0)])
          (mSeqList [hS1CompLayout, hS1EmitRecCon, hS1EmitFixedCons,
            progSelGridStmt, hS1EmitPayGrids, progSerialStmt]))
        w0 om r0 = some (wF, om, rF) ∧
      rem - cAll ≤ rF ∧ wF dvS1NIn = K.numIn ∧ wF dvS1NHid = K.numHid ∧
      wF dvS1OpsPtr = arrEnd ∧ wF dvS1OpsLen = ops.length ∧ ops.length ≤ s1MaxOps N E.P ∧
      hpStart ≤ wF dvHeap ∧ wF dvHeap ≤ hpStart + s1MaxArgWords N E.P ∧
      SymOpsMem wF arrEnd hpStart (wF dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ progRegs →
        (x < locPtr ∨ arrEnd + 7 * s1MaxOps N E.P + s1MaxArgWords N E.P ≤ x) → wF x = wm x) := by
    refine evalMemStmt_hIfZero_ex (R := R) (A := A) (u := u) (Dc := Dc)
      (e := eV dvS1Depth) (om := om) (rem := r0)
      (sThen := mSeqList [hAssign dvS1NHid (eC 0), hAssign dvS1OpsPtr (eV dvHeap),
        hAssign dvS1OpsLen (eC 0)])
      (sElse := mSeqList [hS1CompLayout, hS1EmitRecCon, hS1EmitFixedCons,
        progSelGridStmt, hS1EmitPayGrids, progSerialStmt])
      (by omega) (by decide) (dv200 h200) hw0_lt trivial (emit_eV h0_dep)
      (P := fun wf rf =>
        rem - cAll ≤ rf ∧ wf dvS1NIn = K.numIn ∧ wf dvS1NHid = K.numHid ∧
        wf dvS1OpsPtr = arrEnd ∧ wf dvS1OpsLen = ops.length ∧ ops.length ≤ s1MaxOps N E.P ∧
        hpStart ≤ wf dvHeap ∧ wf dvHeap ≤ hpStart + s1MaxArgWords N E.P ∧
        SymOpsMem wf arrEnd hpStart (wf dvHeap) ops ∧
        (∀ x, 32 ≤ x → x ∉ progRegs →
          (x < locPtr ∨ arrEnd + 7 * s1MaxOps N E.P + s1MaxArgWords N E.P ≤ x) → wf x = wm x))
      (rem_step_ok hrem hr0 (by dsimp only [hExprCost]; omega))
      (fun hD0 w1a r1a hge1 hlt1 hr1a => ?_) (fun hD0 w1a r1a hge1 hlt1 hr1a => ?_)
    · have hK0 : K = progOfFCons (incNumIn N a (valS, valSep) ((Fintype.equivFin N.V).symm v)) 0
          (S1Inst.s1Lib E.P) [] := by simp [K, E.hR_Kprog, hD0]
      have hops0 : ops = [] := by simp [ops, hK0, progOfFCons]
      have hp0_eq : hpStart = arrEnd := by simp [hpStart, hD0]
      obtain ⟨w1d, r1d, e1d, hr1d, v_nh, v_op, v_ol, hkeepD⟩ :=
        emitProg_zero hw h200 hlt1 hge1 hv0_hp
          (rem_step_ok hrem (rem_sub2 hr0 hr1a le_rfl) (by dsimp only [hExprCost]; omega))
      exact ⟨w1d, r1d, e1d, rem_sub3 hr0 hr1a hr1d (by dsimp only [hExprCost]; omega),
        (hkeepD _ (by decide) (by decide)).trans
          (hv0_nin.trans (by simp [S1Inst.nIn, hK0, progOfFCons])),
        v_nh.trans (by simp [hK0, progOfFCons]), v_op,
        by simp [hops0, v_ol], by simp [hops0],
        by rw [hp0_eq, hkeepD dvHeap (by decide) (by decide), hv0_hp],
        by rw [hp0_eq, hkeepD dvHeap (by decide) (by decide), hv0_hp]; omega,
        by simp only [hops0]; exact symOpsMem_nil _ _ _ _,
        fun x hx hn hdo => (hkeepD x hx fun h => hn (mem_sub_all h)).trans
          (fr0 x hx (fun h => hn (mem_sub_all h)) (hdo.imp id fun h => by omega))⟩
    · have hKI : K = (mkS1 E a valS valSep v).prog := by simp [K, E.hR_Kprog, hD0, mkS1]
      have hp0_eq : hpStart = arrEnd + 7 * s1MaxOps N E.P := by simp [hpStart, hD0]
      obtain ⟨w7, r7, e7, hr7, v_nin, v_nh, v_op, v_ol, h_len, v_lo, v_hi, h_sym, h_fr⟩ :=
        emitProg_pos S E hw hBase200 ha200 hs200 hLoc200 haDisj hsDisj haW hsW hLocW hEO
          hS1 hTbl hAP hSP a haLe (by omega) ha valS valSep hs hAdm hwc v hVt hVS hDep hWc
          gIdx hgIdx hGI fr0 hge1 hlt1 hv0_sc0 hv0_hp hv0_nin
          ⟨hv0_nIn, hv0_pm, hv0_dsP, hv0_ddP, hv0_ssP, hv0_sdP, hv0_ref,
           hv0_agrP, hv0_agrPV, hv0_agrL, hv0_ds, hv0_dd, hv0_ss, hv0_sd⟩
          (rem_step_ok hrem (rem_sub2 hr0 hr1a le_rfl)
            (by dsimp only [hExprCost]; change c0 + _ + cPos ≤ cAll; omega))
      exact ⟨w7, r7, e7,
        by change r1a - cPos ≤ r7 at hr7
           exact rem_sub3 hr0 hr1a hr7 (by dsimp only [hExprCost]; omega),
        by rw [hKI]; exact v_nin, by rw [hKI]; exact v_nh, v_op,
        by dsimp only [ops]; rw [hKI]; exact v_ol, by dsimp only [ops]; rw [hKI]; exact h_len,
        by rw [hp0_eq]; exact v_lo, by rw [hp0_eq]; exact v_hi,
        by dsimp only [ops]; rw [hp0_eq, hKI]; exact h_sym, h_fr⟩
  exact ⟨wF, rF, hMemStmt_seq_eq (by omega) hwm e0 eF, hres⟩

end MemStmtDiag

end Superlinear.CompressionBridge
