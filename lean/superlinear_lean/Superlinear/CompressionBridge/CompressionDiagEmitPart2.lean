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

public import Superlinear.CompressionBridge.CompressionDiagEmitPart1

/-!
# Compression-to-Diag Shared `SymOp` Emitters (Part 2: Grid, `§4B.2b`)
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


private lemma evalMemStmt_nop {w R A u : ℕ} {Dc wm om : ℕ → ℕ} {rem : ℕ} :
    evalMemStmt w R A u Dc .nop wm om rem = some (wm, om, rem) := by
  simp [evalMemStmt]

def dvGTagOff : ℕ := 165
def dvGSrcOff : ℕ := 166
def dvGSrcLen : ℕ := 167
def dvGR : ℕ := 168
def dvGS : ℕ := 169
def dvGGOff : ℕ := 170
def dvGShOff : ℕ := 171
def dvGShStr : ℕ := 172
def dvGSb : ℕ := 173
def dvGSmax : ℕ := 174
def dvGCs : ℕ := 175
def dvGLoop : ℕ := 185
def dvGLoopBnd : ℕ := 186
def dvGJ : ℕ := 187
def dvGJBnd : ℕ := 188

private lemma dvG_bounds {x : ℕ} (hx : x ∈ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS,
    dvGGOff, dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs]) : 165 ≤ x ∧ x ≤ 175 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma dvG_ge32 {x : ℕ} (hx : x ∈ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS,
    dvGGOff, dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs]) : 32 ≤ x := by
  have := dvG_bounds hx; omega

private lemma dvG_lt200 {x : ℕ} (hx : x ∈ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS,
    dvGGOff, dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs]) : x < 200 := by
  have := dvG_bounds hx; omega

private lemma dvG_ne {x d : ℕ} (hx : x ∈ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS,
    dvGGOff, dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs])
    (hd : d < 165 ∨ 175 < d := by decide) : x ≠ d := by
  have := dvG_bounds hx; omega

private lemma dvG_not_mem {x : ℕ} {l : List ℕ}
    (hx : x ∈ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff, dvGShStr,
      dvGSb, dvGSmax, dvGCs])
    (hl : ∀ y ∈ l, y < 165 ∨ 175 < y := by decide) : x ∉ l := fun h => by
  have := dvG_bounds hx; have := hl x h; omega

private lemma mem_sub_all {l₁ l₂ : List ℕ} {x : ℕ} (hx : x ∈ l₁)
    (h : l₁.all (fun a => decide (a ∈ l₂)) = true := by decide) : x ∈ l₂ :=
  of_decide_eq_true (List.all_eq_true.mp h x hx)

private lemma rem_sub1 {r a r1 c : ℕ} (h : r - a ≤ r1) (hle : a ≤ c) : r - c ≤ r1 :=
  le_trans (Nat.sub_le_sub_left hle r) h

private lemma rem_sub2 {r a r1 b r2 c : ℕ} (h1 : r - a ≤ r1) (h2 : r1 - b ≤ r2)
    (hle : a + b ≤ c) : r - c ≤ r2 := by omega

private lemma rem_sub3 {r a r1 b r2 c r3 d : ℕ} (h1 : r - a ≤ r1) (h2 : r1 - b ≤ r2)
    (h3 : r2 - c ≤ r3) (hle : a + b + c ≤ d) : r - d ≤ r3 := by omega

private lemma rem_step_ok {r a r1 c need : ℕ} (hr : c ≤ r) (h1 : r - a ≤ r1)
    (hle : a + need ≤ c) : need ≤ r1 := by omega

private lemma rem_le_of_add {a b r : ℕ} (h : a + b ≤ r) : a ≤ r :=
  Nat.le_trans (Nat.le_add_right a b) h

private lemma dvNeAdd {s b k : ℕ} (hb : 200 ≤ b) (hs : s < 200 := by decide) : s ≠ b + k := by
  omega

private lemma dvNeAdd2 {s b k l : ℕ} (hb : 200 ≤ b) (hs : s < 200 := by decide) :
    s ≠ b + k + l := by
  omega

private lemma ne_of_not_mem {x d : ℕ} {l : List ℕ}
    (hd : d ∈ l := by decide) (hn : x ∉ l) : x ≠ d :=
  fun h => hn (h ▸ hd)

structure GridRegsOK (tagOff : ℕ) (P : GridParams) (wm : ℕ → ℕ) : Prop where
  tagOff_eq : wm dvGTagOff = tagOff
  srcOff_eq : wm dvGSrcOff = P.srcOff
  srcLen_eq : wm dvGSrcLen = P.srcLen
  R_eq : wm dvGR = P.R
  S_eq : wm dvGS = P.S
  gOff_eq : wm dvGGOff = P.gOff
  shOff_eq : wm dvGShOff = P.shOff
  shStr_eq : wm dvGShStr = P.shStr
  sb_eq : wm dvGSb = P.sb
  smax_eq : wm dvGSmax = P.smax
  cs_eq : wm dvGCs = P.cs

lemma gridRegsOK_of_frame {tagOff : ℕ} {P : GridParams} {wm wm' : ℕ → ℕ}
    (hG : GridRegsOK tagOff P wm)
    (hfr : ∀ x ∈ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff, dvGShStr,
      dvGSb, dvGSmax, dvGCs], wm' x = wm x) : GridRegsOK tagOff P wm' :=
  { tagOff_eq := (hfr _ (by decide)).trans hG.tagOff_eq
    srcOff_eq := (hfr _ (by decide)).trans hG.srcOff_eq
    srcLen_eq := (hfr _ (by decide)).trans hG.srcLen_eq
    R_eq := (hfr _ (by decide)).trans hG.R_eq
    S_eq := (hfr _ (by decide)).trans hG.S_eq
    gOff_eq := (hfr _ (by decide)).trans hG.gOff_eq
    shOff_eq := (hfr _ (by decide)).trans hG.shOff_eq
    shStr_eq := (hfr _ (by decide)).trans hG.shStr_eq
    sb_eq := (hfr _ (by decide)).trans hG.sb_eq
    smax_eq := (hfr _ (by decide)).trans hG.smax_eq
    cs_eq := (hfr _ (by decide)).trans hG.cs_eq }

def gridArgsCap (P : GridParams) : ℕ :=
  26 + 10 * P.sb + 2 * (P.smax + 1) * (P.sb + 4)

def hS1EmitGridBaseFixed : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eUlt (eC 0) (eV dvGS)),
      hIfZero (eV dvTmp1) .nop
        (hPushOp1 (eV dvTmp1) (eV dvGTagOff) (eAdd (eV dvGGOff) (eC 2)) (eC 0)),
      hIfZero (eV dvGS) (hAssign dvTmp1 (eC 0)) (hAssign dvTmp1 (eSub (eV dvGS) (eC 1))),
      hIfZero (eV dvTmp1) .nop
        (hPushOp1 (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 1))
          (eAdd (eV dvGGOff) (eAdd (eV dvGCs) (eC 2))) (eV dvGCs)),
      hAssign dvTmp1 (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)),
      hIfZero (eV dvTmp1) .nop
        (hPushOp2 (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 2))
          (eAdd (eV dvGGOff) (eC 2)) (eV dvGCs)
          (eAdd (eV dvGGOff) (eAdd (eMul (eV dvGS) (eV dvGCs)) (eC 2))) (eV dvGCs)),
      hIfZero (eV dvGSmax) .nop
        (hPushOp1 (eV dvGSmax) (eAdd (eV dvGTagOff) (eC 1))
          (eAdd (eV dvGGOff) (eAdd (eMul (eMul (eV dvGR) (eV dvGS)) (eV dvGCs)) (eC 2)))
          (eV dvGCs)),
      hAssign dvTmp2 (eAdd (eV dvGS) (eV dvGSmax)),
      hIfZero (eUlt (eV dvGSrcLen) (eV dvTmp2))
        (hAssign dvTmp1 (eV dvTmp2)) (hAssign dvTmp1 (eV dvGSrcLen)),
      hIfZero (eV dvTmp1) .nop
        (mSeqList
          [ hPushOpHdr (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 3)) (eC 3),
            hAssign dvTmp3
              (eAdd (eV dvGGOff) (eMul (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) (eV dvGCs))),
            hStore (eV dvAcc2) (eV dvTmp3),
            hStore (eAdd (eV dvAcc2) (eC 1)) (eV dvGCs),
            hStore (eAdd (eV dvAcc2) (eC 2)) (eAdd (eV dvTmp3) (eC 1)),
            hStore (eAdd (eV dvAcc2) (eC 3)) (eV dvGCs),
            hStore (eAdd (eV dvAcc2) (eC 4)) (eV dvGSrcOff),
            hStore (eAdd (eV dvAcc2) (eC 5)) (eC 1) ]),
      hAssign dvTmp1 (eUlt (eV dvGSrcLen) (eV dvTmp2)),
      hIfZero (eV dvTmp1) .nop
        (mSeqList
          [ hAssign dvTmp3
              (eAdd (eV dvGGOff)
                (eMul (eAdd (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) (eV dvGSrcLen)) (eV dvGCs))),
            hPushOp2 (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 4))
              (eV dvTmp3) (eC 0) (eAdd (eV dvTmp3) (eC 1)) (eC 0) ]),
      hIfZero (eUlt (eAdd (eV dvGSrcLen) (eC 1)) (eV dvTmp2))
        (hAssign dvTmp1 (eC 0))
        (hAssign dvTmp1 (eSub (eV dvTmp2) (eAdd (eV dvGSrcLen) (eC 1)))),
      hIfZero (eV dvTmp1) .nop
        (mSeqList
          [ hAssign dvTmp3
              (eAdd (eV dvGGOff)
                (eMul (eAdd (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS))
                    (eAdd (eV dvGSrcLen) (eC 1))) (eV dvGCs))),
            hPushOp2 (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 5))
              (eV dvTmp3) (eV dvGCs) (eAdd (eV dvTmp3) (eC 1)) (eV dvGCs) ]) ]

def hS1EmitGridShiftCopy : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)),
      hIfZero (eV dvTmp1) .nop
        (hForRange dvGLoop dvGLoopBnd (eC 0) (eAdd (eV dvGSmax) (eC 1))
          (mSeqList
            [ hAssign dvTmp2
                (eAdd (eV dvGGOff) (eMul (eAdd (eV dvGS) (eV dvGLoop)) (eV dvGCs))),
              hPushOpHdr (eV dvTmp1)
                (eAdd (eV dvGTagOff) (eAdd (eC 6) (eV dvGLoop)))
                (eAdd (eV dvGSb) (eC 4)),
              hStore (eV dvAcc2) (eV dvGGOff),
              hStore (eAdd (eV dvAcc2) (eC 1)) (eV dvGCs),
              hStore (eAdd (eV dvAcc2) (eC 2)) (eAdd (eV dvGGOff) (eC 1)),
              hStore (eAdd (eV dvAcc2) (eC 3)) (eV dvGCs),
              hStore (eAdd (eV dvAcc2) (eC 4)) (eV dvTmp2),
              hStore (eAdd (eV dvAcc2) (eC 5)) (eV dvGCs),
              hStore (eAdd (eV dvAcc2) (eC 6)) (eAdd (eV dvTmp2) (eC 1)),
              hStore (eAdd (eV dvAcc2) (eC 7)) (eV dvGCs),
              hForRange dvGJ dvGJBnd (eC 0) (eV dvGSb)
                (mSeqList
                  [ hStore (eAdd (eV dvAcc2) (eAdd (eC 8) (eMul (eC 2) (eV dvGJ))))
                      (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
                    hStore (eAdd (eV dvAcc2) (eAdd (eC 9) (eMul (eC 2) (eV dvGJ))))
                      (eV dvGCs) ]) ])) ]

def hS1EmitGridSc : MemStmt :=
  let scTag := eAdd (eV dvGTagOff) (eAdd (eV dvGSmax) (eC 7))
  hIfZero (eV dvGSb) .nop
    (mSeqList
      [ hIfZero (eV dvGS) (hAssign dvTmp1 (eC 0)) (hAssign dvTmp1 (eSub (eV dvGR) (eC 1))),
        hIfZero (eV dvTmp1) .nop
          (mSeqList
            [ hPushOpHdr (eV dvTmp1) scTag (eMul (eC 2) (eV dvGSb)),
              hAssign dvTmp2 (eMul (eV dvGS) (eV dvGCs)),
              hForRange dvGJ dvGJBnd (eC 0) (eV dvGSb)
                (mSeqList
                  [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvGJ)))
                      (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
                    hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvGJ)) (eC 1)))
                      (eV dvTmp2),
                    hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eV dvGSb) (eV dvGJ))))
                      (eAdd (eV dvGShOff) (eV dvGJ)),
                    hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eV dvGSb) (eV dvGJ)))
                        (eC 1))) (eV dvGShStr) ]) ]),
        hAssign dvTmp1 (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)),
        hIfZero (eV dvTmp1) .nop
          (mSeqList
            [ hPushOpHdr (eV dvTmp1) (eAdd scTag (eC 1))
                (eAdd (eMul (eC 2) (eV dvGSb)) (eC 1)),
              hStore (eV dvAcc2) (eAdd (eV dvGGOff) (eAdd (eV dvGCs) (eC 2))),
              hStore (eAdd (eV dvAcc2) (eC 1)) (eV dvGCs),
              hForRange dvGJ dvGJBnd (eC 0) (eV dvGSb)
                (mSeqList
                  [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eC 1) (eV dvGJ))))
                      (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
                    hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eC 1) (eV dvGJ))) (eC 1)))
                      (eV dvGCs),
                    hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eC 1) (eAdd (eV dvGSb)
                        (eV dvGJ)))))
                      (eAdd (eV dvGGOff) (eAdd (eV dvGCs) (eAdd (eC 3) (eV dvGJ)))),
                    hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eC 1) (eAdd (eV dvGSb)
                        (eV dvGJ)))) (eC 1)))
                      (eV dvGCs) ]) ]),
        hAssign dvTmp1 (eAdd (eV dvGS) (eV dvGSmax)),
        hIfZero (eV dvTmp1) .nop
          (mSeqList
            [ hPushOpHdr (eV dvTmp1) (eAdd scTag (eC 2)) (eV dvGSb),
              hAssign dvTmp2
                (eAdd (eV dvGGOff) (eMul (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) (eV dvGCs))),
              hForRange dvGJ dvGJBnd (eC 0) (eV dvGSb)
                (mSeqList
                  [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvGJ)))
                      (eAdd (eV dvTmp2) (eAdd (eC 3) (eV dvGJ))),
                    hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvGJ)) (eC 1)))
                      (eV dvGCs) ]) ]) ])

def hS1EmitGridCore : MemStmt :=
  mSeqList [hS1EmitGridBaseFixed, hS1EmitGridShiftCopy, hS1EmitGridSc]

def hS1EmitGrid (tagOffE srcOffE srcLenE RE SE gOffE shOffE shStrE sbE smaxE : HExpr) :
    MemStmt :=
  mSeqList
    [ hAssign dvGTagOff tagOffE,
      hAssign dvGSrcOff srcOffE,
      hAssign dvGSrcLen srcLenE,
      hAssign dvGR RE,
      hAssign dvGS SE,
      hAssign dvGGOff gOffE,
      hAssign dvGShOff shOffE,
      hAssign dvGShStr shStrE,
      hAssign dvGSb sbE,
      hAssign dvGSmax smaxE,
      hAssign dvGCs (eAdd (eV dvGSb) (eC 3)),
      hS1EmitGridCore ]

lemma hS1EmitGridBaseFixed_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hS1EmitGridBaseFixed.AllSlotsLt (2 ^ w) := by
  dsimp only [hS1EmitGridBaseFixed]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide) ⟨trivial, (dv200 h200)⟩
  · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) trivial
      (hPushOp1_allSlotsLt w h32 h200 (by decide) (by decide) (by decide) (by decide)
        (dv200 h200) (dv200 h200) ⟨(dv200 h200), trivial⟩ trivial)
  · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200)
      (hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide) trivial)
      (hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide) ⟨(dv200 h200), trivial⟩)
  · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) trivial
      (hPushOp1_allSlotsLt w h32 h200 (by decide) (by decide) (by decide) (by decide)
        (dv200 h200) ⟨(dv200 h200), trivial⟩
        ⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩ (dv200 h200))
  · exact hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide)
      ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩
  · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) trivial
      (hPushOp2_allSlotsLt w h32 h200 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (dv200 h200) ⟨(dv200 h200), trivial⟩
        ⟨(dv200 h200), trivial⟩ (dv200 h200)
        ⟨(dv200 h200), ⟨⟨(dv200 h200), (dv200 h200)⟩, trivial⟩⟩
        (dv200 h200))
  · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) trivial
      (hPushOp1_allSlotsLt w h32 h200 (by decide) (by decide) (by decide) (by decide)
        (dv200 h200) ⟨(dv200 h200), trivial⟩
        ⟨(dv200 h200), ⟨⟨⟨(dv200 h200), (dv200 h200)⟩,
          (dv200 h200)⟩, trivial⟩⟩ (dv200 h200))
  · exact hAssign_allSlotsLt w dvTmp2 _ (dvLt h200) h32 (by decide)
      ⟨(dv200 h200), (dv200 h200)⟩
  · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide)
      ⟨(dv200 h200), (dv200 h200)⟩
      (hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide) (dv200 h200))
      (hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide) (dv200 h200))
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) trivial ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hPushOpHdr_allSlotsLt w h32 h200 (by decide) (by decide) (by decide)
        (dv200 h200) ⟨(dv200 h200), trivial⟩ trivial
    · exact hAssign_allSlotsLt w dvTmp3 _ (dvLt h200) h32 (by decide)
        ⟨(dv200 h200), ⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
          (dv200 h200)⟩⟩
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) (dv200 h200)
        (dv200 h200)
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
        (dv200 h200)
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
        ⟨(dv200 h200), trivial⟩
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
        (dv200 h200)
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
        (dv200 h200)
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
        trivial
  · exact hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide)
      ⟨(dv200 h200), (dv200 h200)⟩
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) trivial ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp3 _ (dvLt h200) h32 (by decide)
        ⟨(dv200 h200), ⟨⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
          (dv200 h200)⟩, (dv200 h200)⟩⟩
    · exact hPushOp2_allSlotsLt w h32 h200 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (dv200 h200) ⟨(dv200 h200), trivial⟩
        (dv200 h200) trivial ⟨(dv200 h200), trivial⟩ trivial
  · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide)
      ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩
      (hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide) trivial)
      (hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide)
        ⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩)
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) trivial ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp3 _ (dvLt h200) h32 (by decide)
        ⟨(dv200 h200), ⟨⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
          ⟨(dv200 h200), trivial⟩⟩, (dv200 h200)⟩⟩
    · exact hPushOp2_allSlotsLt w h32 h200 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (dv200 h200) ⟨(dv200 h200), trivial⟩
        (dv200 h200) (dv200 h200) ⟨(dv200 h200), trivial⟩
        (dv200 h200)

lemma hS1EmitGridShiftCopy_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hS1EmitGridShiftCopy.AllSlotsLt (2 ^ w) := by
  dsimp only [hS1EmitGridShiftCopy]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide)
      ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) trivial ?_
    refine hForRange_allSlotsLt w dvGLoop dvGLoopBnd _ _ _ h32 (dv200 h200) (dvLt h200)
      (by decide) (by decide) trivial ⟨(dv200 h200), trivial⟩ ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp2 _ (dvLt h200) h32 (by decide)
        ⟨(dv200 h200), ⟨⟨(dv200 h200), (dv200 h200)⟩,
          (dv200 h200)⟩⟩
    · exact hPushOpHdr_allSlotsLt w h32 h200 (by decide) (by decide) (by decide)
        (dv200 h200) ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩
        ⟨(dv200 h200), trivial⟩
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) (dv200 h200)
        (dv200 h200)
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
        (dv200 h200)
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
        ⟨(dv200 h200), trivial⟩
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
        (dv200 h200)
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
        (dv200 h200)
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
        (dv200 h200)
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
        ⟨(dv200 h200), trivial⟩
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
        (dv200 h200)
    · refine hForRange_allSlotsLt w dvGJ dvGJBnd _ _ _ h32 (dv200 h200) (dvLt h200)
        (by decide) (by decide) trivial (dv200 h200) ?_
      refine hAllSlotsLt_mSeqList _ fun b hb => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
          ⟨(dv200 h200), ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩⟩
          ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩
      · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
          ⟨(dv200 h200), ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩⟩
          (dv200 h200)

lemma hS1EmitGridSc_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hS1EmitGridSc.AllSlotsLt (2 ^ w) := by
  dsimp only [hS1EmitGridSc]
  refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) trivial ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200)
      (hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide) trivial)
      (hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide) ⟨(dv200 h200), trivial⟩)
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) trivial ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact hPushOpHdr_allSlotsLt w h32 h200 (by decide) (by decide) (by decide)
        (dv200 h200) ⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩
        ⟨trivial, (dv200 h200)⟩
    · exact hAssign_allSlotsLt w dvTmp2 _ (dvLt h200) h32 (by decide)
        ⟨(dv200 h200), (dv200 h200)⟩
    · refine hForRange_allSlotsLt w dvGJ dvGJBnd _ _ _ h32 (dv200 h200) (dvLt h200)
        (by decide) (by decide) trivial (dv200 h200) ?_
      refine hAllSlotsLt_mSeqList _ fun b hb => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
          ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩
          ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩
      · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
          ⟨(dv200 h200), ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩
          (dv200 h200)
      · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
          ⟨(dv200 h200), ⟨trivial, ⟨(dv200 h200), (dv200 h200)⟩⟩⟩
          ⟨(dv200 h200), (dv200 h200)⟩
      · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
          ⟨(dv200 h200), ⟨⟨trivial, ⟨(dv200 h200), (dv200 h200)⟩⟩,
            trivial⟩⟩
          (dv200 h200)
  · exact hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide)
      ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) trivial ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl
    · exact hPushOpHdr_allSlotsLt w h32 h200 (by decide) (by decide) (by decide)
        (dv200 h200) ⟨⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩,
        trivial⟩ ⟨⟨trivial, (dv200 h200)⟩, trivial⟩
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) (dv200 h200)
        ⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
        (dv200 h200)
    · refine hForRange_allSlotsLt w dvGJ dvGJBnd _ _ _ h32 (dv200 h200) (dvLt h200)
        (by decide) (by decide) trivial (dv200 h200) ?_
      refine hAllSlotsLt_mSeqList _ fun b hb => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
          ⟨(dv200 h200), ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩⟩
          ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩
      · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
          ⟨(dv200 h200), ⟨⟨trivial, ⟨trivial, (dv200 h200)⟩⟩, trivial⟩⟩
          (dv200 h200)
      · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
          ⟨(dv200 h200), ⟨trivial, ⟨trivial, ⟨(dv200 h200),
            (dv200 h200)⟩⟩⟩⟩
          ⟨(dv200 h200), ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩⟩
      · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
          ⟨(dv200 h200), ⟨⟨trivial, ⟨trivial, ⟨(dv200 h200),
            (dv200 h200)⟩⟩⟩, trivial⟩⟩
          (dv200 h200)
  · exact hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide)
      ⟨(dv200 h200), (dv200 h200)⟩
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) trivial ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact hPushOpHdr_allSlotsLt w h32 h200 (by decide) (by decide) (by decide)
        (dv200 h200) ⟨⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩,
        trivial⟩ (dv200 h200)
    · exact hAssign_allSlotsLt w dvTmp2 _ (dvLt h200) h32 (by decide)
        ⟨(dv200 h200), ⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
          (dv200 h200)⟩⟩
    · refine hForRange_allSlotsLt w dvGJ dvGJBnd _ _ _ h32 (dv200 h200) (dvLt h200)
        (by decide) (by decide) trivial (dv200 h200) ?_
      refine hAllSlotsLt_mSeqList _ fun b hb => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
          ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩
          ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩
      · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
          ⟨(dv200 h200), ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩
          (dv200 h200)

lemma hS1EmitGridCore_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hS1EmitGridCore.AllSlotsLt (2 ^ w) := by
  dsimp only [hS1EmitGridCore]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hS1EmitGridBaseFixed_allSlotsLt w h32 h200
  · exact hS1EmitGridShiftCopy_allSlotsLt w h32 h200
  · exact hS1EmitGridSc_allSlotsLt w h32 h200

lemma hS1EmitGrid_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w)
    {tE sOE sLE rE sE gOE shOE shSE sbE smE : HExpr}
    (htD : tE.depth ≤ 32) (hsOD : sOE.depth ≤ 32) (hsLD : sLE.depth ≤ 32)
    (hrD : rE.depth ≤ 32) (hsD : sE.depth ≤ 32) (hgD : gOE.depth ≤ 32)
    (hshOD : shOE.depth ≤ 32) (hshSD : shSE.depth ≤ 32) (hsbD : sbE.depth ≤ 32)
    (hsmD : smE.depth ≤ 32)
    (ht : tE.VarsIn 32 (2 ^ w)) (hsO : sOE.VarsIn 32 (2 ^ w)) (hsL : sLE.VarsIn 32 (2 ^ w))
    (hr : rE.VarsIn 32 (2 ^ w)) (hs : sE.VarsIn 32 (2 ^ w)) (hg : gOE.VarsIn 32 (2 ^ w))
    (hshO : shOE.VarsIn 32 (2 ^ w)) (hshS : shSE.VarsIn 32 (2 ^ w))
    (hsb : sbE.VarsIn 32 (2 ^ w)) (hsm : smE.VarsIn 32 (2 ^ w)) :
    (hS1EmitGrid tE sOE sLE rE sE gOE shOE shSE sbE smE).AllSlotsLt (2 ^ w) := by
  dsimp only [hS1EmitGrid]
  refine hAllSlotsLt_mSeqList _ fun s hs' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvGTagOff _ (dvLt h200) h32 htD ht
  · exact hAssign_allSlotsLt w dvGSrcOff _ (dvLt h200) h32 hsOD hsO
  · exact hAssign_allSlotsLt w dvGSrcLen _ (dvLt h200) h32 hsLD hsL
  · exact hAssign_allSlotsLt w dvGR _ (dvLt h200) h32 hrD hr
  · exact hAssign_allSlotsLt w dvGS _ (dvLt h200) h32 hsD hs
  · exact hAssign_allSlotsLt w dvGGOff _ (dvLt h200) h32 hgD hg
  · exact hAssign_allSlotsLt w dvGShOff _ (dvLt h200) h32 hshOD hshO
  · exact hAssign_allSlotsLt w dvGShStr _ (dvLt h200) h32 hshSD hshS
  · exact hAssign_allSlotsLt w dvGSb _ (dvLt h200) h32 hsbD hsb
  · exact hAssign_allSlotsLt w dvGSmax _ (dvLt h200) h32 hsmD hsm
  · exact hAssign_allSlotsLt w dvGCs _ (dvLt h200) h32 (by decide) ⟨(dv200 h200), trivial⟩
  · exact hS1EmitGridCore_allSlotsLt w h32 h200

lemma hS1EmitGridBaseFixed_maxConst {Bnd : ℕ} (h12 : 12 < Bnd) :
    hS1EmitGridBaseFixed.maxConst < Bnd := by
  dsimp only [hS1EmitGridBaseFixed]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hIfZero_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega)
      (max_lt (by simp [MemStmt.maxConst]; omega)
        (hPushOp1_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega)))
  · rw [hIfZero_maxConst]; simp [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hIfZero_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega)
      (max_lt (by simp [MemStmt.maxConst]; omega)
        (hPushOp1_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega)))
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hIfZero_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega)
      (max_lt (by simp [MemStmt.maxConst]; omega)
        (hPushOp2_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega)))
  · rw [hIfZero_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega)
      (max_lt (by simp [MemStmt.maxConst]; omega)
        (hPushOp1_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega)))
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hIfZero_maxConst]; simp [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hIfZero_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega)
      (max_lt (by simp [MemStmt.maxConst]; omega) ?_)
    refine mSeqList_maxConst_lt _ (by omega) fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hPushOpHdr_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · simp [hStore_maxConst, HExpr.maxConst]; omega
    · simp [hStore_maxConst, HExpr.maxConst]; omega
    · simp [hStore_maxConst, HExpr.maxConst]; omega
    · simp [hStore_maxConst, HExpr.maxConst]; omega
    · simp [hStore_maxConst, HExpr.maxConst]; omega
    · simp [hStore_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hIfZero_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega)
      (max_lt (by simp [MemStmt.maxConst]; omega) ?_)
    refine mSeqList_maxConst_lt _ (by omega) fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · exact hPushOp2_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega)
  · rw [hIfZero_maxConst]; simp [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hIfZero_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega)
      (max_lt (by simp [MemStmt.maxConst]; omega) ?_)
    refine mSeqList_maxConst_lt _ (by omega) fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · exact hPushOp2_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega)

lemma hS1EmitGridCore_maxConst {Bnd : ℕ} (h12 : 12 < Bnd) :
    hS1EmitGridCore.maxConst < Bnd := by
  dsimp only [hS1EmitGridCore]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hS1EmitGridBaseFixed_maxConst h12
  · dsimp only [hS1EmitGridShiftCopy]
    refine mSeqList_maxConst_lt _ (by omega) fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · rw [hIfZero_maxConst]
      refine max_lt (by simp [HExpr.maxConst]; omega)
        (max_lt (by simp [MemStmt.maxConst]; omega) ?_)
      rw [hForRange_maxConst]
      refine max_lt (by simp [HExpr.maxConst]; omega)
        (max_lt (by simp [HExpr.maxConst]; omega) (max_lt (by omega) ?_))
      refine mSeqList_maxConst_lt _ (by omega) fun s2 hs2 => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
      rcases hs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hAssign_maxConst, HExpr.maxConst]; omega
      · exact hPushOpHdr_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      · simp [hStore_maxConst, HExpr.maxConst]; omega
      · simp [hStore_maxConst, HExpr.maxConst]; omega
      · simp [hStore_maxConst, HExpr.maxConst]; omega
      · simp [hStore_maxConst, HExpr.maxConst]; omega
      · simp [hStore_maxConst, HExpr.maxConst]; omega
      · simp [hStore_maxConst, HExpr.maxConst]; omega
      · simp [hStore_maxConst, HExpr.maxConst]; omega
      · simp [hStore_maxConst, HExpr.maxConst]; omega
      · rw [hForRange_maxConst]
        refine max_lt (by simp [HExpr.maxConst]; omega)
          (max_lt (by simp [HExpr.maxConst]; omega) (max_lt (by omega) ?_))
        refine mSeqList_maxConst_lt _ (by omega) fun b hb => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> simp [hStore_maxConst, HExpr.maxConst] <;> omega
  · dsimp only [hS1EmitGridSc]
    rw [hIfZero_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega)
      (max_lt (by simp [MemStmt.maxConst]; omega) ?_)
    refine mSeqList_maxConst_lt _ (by omega) fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hIfZero_maxConst]; simp [hAssign_maxConst, HExpr.maxConst]; omega
    · rw [hIfZero_maxConst]
      refine max_lt (by simp [HExpr.maxConst]; omega)
        (max_lt (by simp [MemStmt.maxConst]; omega) ?_)
      refine mSeqList_maxConst_lt _ (by omega) fun s2 hs2 => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
      rcases hs2 with rfl | rfl | rfl
      · exact hPushOpHdr_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      · simp [hAssign_maxConst, HExpr.maxConst]; omega
      · rw [hForRange_maxConst]
        refine max_lt (by simp [HExpr.maxConst]; omega)
          (max_lt (by simp [HExpr.maxConst]; omega) (max_lt (by omega) ?_))
        refine mSeqList_maxConst_lt _ (by omega) fun b hb' => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl | rfl | rfl <;> simp [hStore_maxConst, HExpr.maxConst] <;> omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · rw [hIfZero_maxConst]
      refine max_lt (by simp [HExpr.maxConst]; omega)
        (max_lt (by simp [MemStmt.maxConst]; omega) ?_)
      refine mSeqList_maxConst_lt _ (by omega) fun s2 hs2 => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
      rcases hs2 with rfl | rfl | rfl | rfl
      · exact hPushOpHdr_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      · simp [hStore_maxConst, HExpr.maxConst]; omega
      · simp [hStore_maxConst, HExpr.maxConst]; omega
      · rw [hForRange_maxConst]
        refine max_lt (by simp [HExpr.maxConst]; omega)
          (max_lt (by simp [HExpr.maxConst]; omega) (max_lt (by omega) ?_))
        refine mSeqList_maxConst_lt _ (by omega) fun b hb' => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl | rfl | rfl <;> simp [hStore_maxConst, HExpr.maxConst] <;> omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · rw [hIfZero_maxConst]
      refine max_lt (by simp [HExpr.maxConst]; omega)
        (max_lt (by simp [MemStmt.maxConst]; omega) ?_)
      refine mSeqList_maxConst_lt _ (by omega) fun s2 hs2 => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
      rcases hs2 with rfl | rfl | rfl
      · exact hPushOpHdr_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      · simp [hAssign_maxConst, HExpr.maxConst]; omega
      · rw [hForRange_maxConst]
        refine max_lt (by simp [HExpr.maxConst]; omega)
          (max_lt (by simp [HExpr.maxConst]; omega) (max_lt (by omega) ?_))
        refine mSeqList_maxConst_lt _ (by omega) fun b hb' => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl <;> simp [hStore_maxConst, HExpr.maxConst] <;> omega

lemma hS1EmitGrid_maxConst {Bnd : ℕ} (h12 : 12 < Bnd)
    {tE sOE sLE rE sE gOE shOE shSE sbE smE : HExpr}
    (ht : tE.maxConst < Bnd) (hsO : sOE.maxConst < Bnd) (hsL : sLE.maxConst < Bnd)
    (hr : rE.maxConst < Bnd) (hs : sE.maxConst < Bnd) (hg : gOE.maxConst < Bnd)
    (hshO : shOE.maxConst < Bnd) (hshS : shSE.maxConst < Bnd)
    (hsb : sbE.maxConst < Bnd) (hsm : smE.maxConst < Bnd) :
    (hS1EmitGrid tE sOE sLE rE sE gOE shOE shSE sbE smE).maxConst < Bnd := by
  dsimp only [hS1EmitGrid]
  refine mSeqList_maxConst_lt _ (by omega) fun s' hs' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp only [hAssign_maxConst, HExpr.maxConst]; omega)
  exact hS1EmitGridCore_maxConst h12

def s1EmitGridBaseCost (w : ℕ) : ℕ := 7 * pushOpHdrCost w + 1200 * w + 10500
def s1EmitGridShiftCopyCost (sb smax w : ℕ) : ℕ :=
  200 * w + 600 + (smax + 1) * (pushOpHdrCost w + 200 * w + 2500 + sb * (200 * w + 1200))
def s1EmitGridScCost (sb w : ℕ) : ℕ :=
  3 * pushOpHdrCost w + 600 * w + 4200 + sb * (900 * w + 5000)
def s1EmitGridCoreCost (sb smax w : ℕ) : ℕ :=
  s1EmitGridBaseCost w + s1EmitGridShiftCopyCost sb smax w + s1EmitGridScCost sb w
def s1EmitGridCost (sb smax w : ℕ) : ℕ :=
  300 * w + 1000 + s1EmitGridCoreCost sb smax w

lemma gridSize_mono_cell {P : GridParams} (_hR : 1 ≤ P.R) {m c : ℕ}
    (hm : m < P.R * P.S + P.smax) (hc : c < P.cs) : m * P.cs + c < P.size := by
  have h1 : m * P.cs + c < (m + 1) * P.cs := by rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hm)

lemma evalMemStmt_hIfZero_ex {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {e : HExpr} {sThen sElse : MemStmt} {wm om : ℕ → ℕ} {rem val : ℕ}
    {P : (ℕ → ℕ) → ℕ → Prop}
    (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w)) (hwm : ∀ a, wm a < 2 ^ w)
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some val)
    (hrem_e : hExprCost w e + 48 ≤ rem)
    (hThen : val = 0 → ∀ wm1 rem1, (∀ a, 32 ≤ a → wm1 a = wm a) → (∀ a, wm1 a < 2 ^ w) →
      rem - (hExprCost w e + 42) ≤ rem1 →
      ∃ wm' rem', evalMemStmt w R A u Dc sThen wm1 om rem1 = some (wm', om, rem') ∧ P wm' rem')
    (hElse : val ≠ 0 → ∀ wm1 rem1, (∀ a, 32 ≤ a → wm1 a = wm a) → (∀ a, wm1 a < 2 ^ w) →
      rem - (hExprCost w e + 48) ≤ rem1 →
      ∃ wm' rem', evalMemStmt w R A u Dc sElse wm1 om rem1 = some (wm', om, rem') ∧ P wm' rem') :
    ∃ wm' rem', evalMemStmt w R A u Dc (hIfZero e sThen sElse) wm om rem =
      some (wm', om, rem') ∧ P wm' rem' := by
  obtain ⟨wm1, rem1, hev1, hrem1, hsp1, hframe1⟩ :=
    evalMemStmt_compileHExpr w R A u Dc hw e 0 wm om rem val (by omega) hv hwm hl hev (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
  have hge32 : ∀ a, 32 ≤ a → wm1 a = wm a := fun a ha => hframe1 a (Or.inr (by omega))
  by_cases hv0 : val = 0
  · obtain ⟨wm', rem', hev2, hp⟩ := hThen hv0 wm1 (rem1 - 18) hge32 hwm1_lt (by omega)
    refine ⟨wm', rem', hMemStmt_seq_eq hw hwm hev1 ?_, hp⟩
    rw [evalMemStmt, if_neg (by omega), hsp1, if_pos hv0, hev2]
  · obtain ⟨wm', rem', hev2, hp⟩ := hElse hv0 wm1 (rem1 - 24) hge32 hwm1_lt (by omega)
    refine ⟨wm', rem', hMemStmt_seq_eq hw hwm hev1 ?_, hp⟩
    rw [evalMemStmt, if_neg (by omega), hsp1, if_neg hv0, hev2]

private lemma baseTail_fc1_stores {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {hp0 addr3 cs srcOff : ℕ} (hHp200 : 200 ≤ hp0) (hHpW : hp0 + 6 < 2 ^ w)
    (hAddr1W : addr3 + 1 < 2 ^ w) {w3b om : ℕ → ℕ} (w3b_lt : ∀ x, w3b x < 2 ^ w)
    (h3b_a2 : w3b dvAcc2 = hp0) (v3b_t3 : w3b dvTmp3 = addr3)
    (h3b_cs : w3b dvGCs = cs) (h3b_src : w3b dvGSrcOff = srcOff)
    {r3b : ℕ} (hr3b_ok : 850 ≤ r3b) :
    ∃ (w3h : ℕ → ℕ) (r3h : ℕ),
      evalMemStmt w R A u Dc
        (mSeqList
          [ hStore (eV dvAcc2) (eV dvTmp3),
            hStore (eAdd (eV dvAcc2) (eC 1)) (eV dvGCs),
            hStore (eAdd (eV dvAcc2) (eC 2)) (eAdd (eV dvTmp3) (eC 1)),
            hStore (eAdd (eV dvAcc2) (eC 3)) (eV dvGCs),
            hStore (eAdd (eV dvAcc2) (eC 4)) (eV dvGSrcOff),
            hStore (eAdd (eV dvAcc2) (eC 5)) (eC 1) ])
        w3b om r3b = some (w3h, om, r3h) ∧
      r3b - 850 ≤ r3h ∧ w3h hp0 = addr3 ∧ w3h (hp0 + 1) = cs ∧ w3h (hp0 + 2) = addr3 + 1 ∧
      w3h (hp0 + 3) = cs ∧ w3h (hp0 + 4) = srcOff ∧ w3h (hp0 + 5) = 1 ∧
      (∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 6 ≤ x) → w3h x = w3b x) := by
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨w3c, r3c, e3c, hr3c, v3c, fr3c⟩ :=
    evalMemStmt_hStore (addrE := eV dvAcc2) (valE := eV dvTmp3) (om := om) (rem := r3b)
      (by omega) (by decide) (by decide) (dv200 h200) (dv200 h200) w3b_lt trivial trivial
      (emit_eV h3b_a2) (emit_eV v3b_t3) (by dsimp only [hExprCost]; omega)
  have w3c_lt := (evalMemStmt_props w R A u Dc (by omega) r3b _ w3b om w3c om r3c e3c w3b_lt).2
  have h3c_a2 : w3c dvAcc2 = hp0 := (fr3c dvAcc2 (by decide) (dvNeB hHp200)).trans h3b_a2
  have h3c_cs : w3c dvGCs = cs := (fr3c dvGCs (by decide) (dvNeB hHp200)).trans h3b_cs
  have h3c_t3 : w3c dvTmp3 = addr3 := (fr3c dvTmp3 (by decide) (dvNeB hHp200)).trans v3b_t3
  have h3c_src : w3c dvGSrcOff = srcOff := (fr3c dvGSrcOff (by decide) (dvNeB hHp200)).trans h3b_src
  obtain ⟨w3d, r3d, e3d, hr3d, v3d, fr3d⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eC 1)) (valE := eV dvGCs)
      (om := om) (rem := r3c) (by omega) (by decide) (by decide) ⟨dv200 h200, trivial⟩
      (dv200 h200) w3c_lt ⟨trivial, trivial⟩ trivial
      (evalHExpr_add (emit_eV h3c_a2) (emit_eC h1_w) (by omega)) (emit_eV h3c_cs)
      (rem_step_ok hr3b_ok hr3c (by dsimp only [hExprCost]; decide))
  have w3d_lt := (evalMemStmt_props w R A u Dc (by omega) r3c _ w3c om w3d om r3d e3d w3c_lt).2
  have h3d_a2 : w3d dvAcc2 = hp0 := (fr3d dvAcc2 (by decide) (dvNeAdd hHp200)).trans h3c_a2
  have h3d_cs : w3d dvGCs = cs := (fr3d dvGCs (by decide) (dvNeAdd hHp200)).trans h3c_cs
  have h3d_t3 : w3d dvTmp3 = addr3 := (fr3d dvTmp3 (by decide) (dvNeAdd hHp200)).trans h3c_t3
  have h3d_src : w3d dvGSrcOff = srcOff :=
    (fr3d dvGSrcOff (by decide) (dvNeAdd hHp200)).trans h3c_src
  have hb_cd := rem_sub2 hr3c hr3d (le_refl _)
  obtain ⟨w3e, r3e, e3e, hr3e, v3e, fr3e⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eC 2)) (valE := eAdd (eV dvTmp3) (eC 1))
      (om := om) (rem := r3d) (by omega) (by decide) (by decide) ⟨dv200 h200, trivial⟩
      ⟨dv200 h200, trivial⟩ w3d_lt ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      (evalHExpr_add (emit_eV h3d_a2) (emit_eC (dvLt h200)) (by omega))
      (evalHExpr_add (emit_eV h3d_t3) (emit_eC h1_w) hAddr1W)
      (rem_step_ok hr3b_ok hb_cd (by dsimp only [hExprCost]; decide))
  have w3e_lt := (evalMemStmt_props w R A u Dc (by omega) r3d _ w3d om w3e om r3e e3e w3d_lt).2
  have h3e_a2 : w3e dvAcc2 = hp0 := (fr3e dvAcc2 (by decide) (dvNeAdd hHp200)).trans h3d_a2
  have h3e_cs : w3e dvGCs = cs := (fr3e dvGCs (by decide) (dvNeAdd hHp200)).trans h3d_cs
  have h3e_src : w3e dvGSrcOff = srcOff :=
    (fr3e dvGSrcOff (by decide) (dvNeAdd hHp200)).trans h3d_src
  have hb_ce := rem_sub2 hb_cd hr3e (le_refl _)
  obtain ⟨w3f, r3f, e3f, hr3f, v3f, fr3f⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eC 3)) (valE := eV dvGCs)
      (om := om) (rem := r3e) (by omega) (by decide) (by decide) ⟨dv200 h200, trivial⟩
      (dv200 h200) w3e_lt ⟨trivial, trivial⟩ trivial
      (evalHExpr_add (emit_eV h3e_a2) (emit_eC (dvLt h200)) (by omega)) (emit_eV h3e_cs)
      (rem_step_ok hr3b_ok hb_ce (by dsimp only [hExprCost]; decide))
  have w3f_lt := (evalMemStmt_props w R A u Dc (by omega) r3e _ w3e om w3f om r3f e3f w3e_lt).2
  have h3f_a2 : w3f dvAcc2 = hp0 := (fr3f dvAcc2 (by decide) (dvNeAdd hHp200)).trans h3e_a2
  have h3f_src : w3f dvGSrcOff = srcOff :=
    (fr3f dvGSrcOff (by decide) (dvNeAdd hHp200)).trans h3e_src
  have hb_cf := rem_sub2 hb_ce hr3f (le_refl _)
  obtain ⟨w3g, r3g, e3g, hr3g, v3g, fr3g⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eC 4)) (valE := eV dvGSrcOff)
      (om := om) (rem := r3f) (by omega) (by decide) (by decide) ⟨dv200 h200, trivial⟩
      (dv200 h200) w3f_lt ⟨trivial, trivial⟩ trivial
      (evalHExpr_add (emit_eV h3f_a2) (emit_eC (dvLt h200)) (by omega)) (emit_eV h3f_src)
      (rem_step_ok hr3b_ok hb_cf (by dsimp only [hExprCost]; decide))
  have w3g_lt := (evalMemStmt_props w R A u Dc (by omega) r3f _ w3f om w3g om r3g e3g w3f_lt).2
  have h3g_a2 : w3g dvAcc2 = hp0 := (fr3g dvAcc2 (by decide) (dvNeAdd hHp200)).trans h3f_a2
  have hb_cg := rem_sub2 hb_cf hr3g (le_refl _)
  obtain ⟨w3h, r3h, e3h, hr3h, v3h, fr3h⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eC 5)) (valE := eC 1)
      (om := om) (rem := r3g) (by omega) (by decide) (by decide) ⟨dv200 h200, trivial⟩
      trivial w3g_lt ⟨trivial, trivial⟩ trivial
      (evalHExpr_add (emit_eV h3g_a2) (emit_eC (dvLt h200)) (by omega)) (emit_eC h1_w)
      (rem_step_ok hr3b_ok hb_cg (by dsimp only [hExprCost]; decide))
  have hke_h : ∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 6 ≤ x) → w3h x = w3b x := fun x hx hhp =>
    (fr3h x hx (by omega)).trans ((fr3g x hx (by omega)).trans ((fr3f x hx (by omega)).trans
      ((fr3e x hx (by omega)).trans ((fr3d x hx (by omega)).trans (fr3c x hx (by omega))))))
  refine ⟨w3h, r3h,
    hMemStmt_seq_eq (by omega) w3b_lt e3c (hMemStmt_seq_eq (by omega) w3c_lt e3d
      (hMemStmt_seq_eq (by omega) w3d_lt e3e (hMemStmt_seq_eq (by omega) w3e_lt e3f
        (hMemStmt_seq_eq (by omega) w3f_lt e3g e3h)))),
    rem_sub2 hb_cg hr3h (by dsimp only [hExprCost]; decide),
    (fr3h _ (by omega) (by omega)).trans ((fr3g _ (by omega) (by omega)).trans
      ((fr3f _ (by omega) (by omega)).trans ((fr3e _ (by omega) (by omega)).trans
        ((fr3d _ (by omega) (by omega)).trans v3c)))),
    (fr3h _ (by omega) (by omega)).trans ((fr3g _ (by omega) (by omega)).trans
      ((fr3f _ (by omega) (by omega)).trans ((fr3e _ (by omega) (by omega)).trans v3d))),
    (fr3h _ (by omega) (by omega)).trans ((fr3g _ (by omega) (by omega)).trans
      ((fr3f _ (by omega) (by omega)).trans v3e)),
    (fr3h _ (by omega) (by omega)).trans ((fr3g _ (by omega) (by omega)).trans v3f),
    (fr3h _ (by omega) (by omega)).trans v3g, v3h, hke_h⟩

private lemma baseTail_fc1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp0 : ℕ}
    (hR : 1 ≤ P.R) (hCsHalf : P.cs < 2 ^ (w - 1)) (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (_hSrcW : P.srcOff < 2 ^ (w - 1)) (hSrcLenW : P.srcLen < 2 ^ (w - 1))
    (hTagW : tagOff + 5 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 3) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 14 < 2 ^ w) (hOpsHalf : opsLen + 3 < 2 ^ (w - 1))
    {wm2 om : ℕ → ℕ} (hwm2_lt : ∀ x, wm2 x < 2 ^ w) (hG2 : GridRegsOK tagOff P wm2)
    (hOP2 : wm2 dvS1OpsPtr = opsPtr) (hOL2 : wm2 dvS1OpsLen = opsLen) (hHp2 : wm2 dvHeap = hp0)
    (hv2_t1 : wm2 dvTmp1 = min P.srcLen (P.S + P.smax))
    {rem2 : ℕ} (hrem2 : pushOpHdrCost w + 200 * w + 1500 ≤ rem2) :
    let fc1 := [srcPrefixFCon P].filter fun C => decide (0 < C.count)
    let ops1 := fc1.map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm3 rem3,
    evalMemStmt w R A u Dc
      (hIfZero (eV dvTmp1) .nop
        (mSeqList
          [ hPushOpHdr (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 3)) (eC 3),
            hAssign dvTmp3
              (eAdd (eV dvGGOff) (eMul (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) (eV dvGCs))),
            hStore (eV dvAcc2) (eV dvTmp3),
            hStore (eAdd (eV dvAcc2) (eC 1)) (eV dvGCs),
            hStore (eAdd (eV dvAcc2) (eC 2)) (eAdd (eV dvTmp3) (eC 1)),
            hStore (eAdd (eV dvAcc2) (eC 3)) (eV dvGCs),
            hStore (eAdd (eV dvAcc2) (eC 4)) (eV dvGSrcOff),
            hStore (eAdd (eV dvAcc2) (eC 5)) (eC 1) ]))
      wm2 om rem2 = some (wm3, om, rem3) ∧
    rem2 - (pushOpHdrCost w + 200 * w + 1500) ≤ rem3 ∧
    wm3 dvS1OpsLen = opsLen + fc1.length ∧
    hp0 ≤ wm3 dvHeap ∧ wm3 dvHeap ≤ hp0 + 6 ∧
    SymOpsMem wm3 (opsPtr + 7 * opsLen) hp0 (wm3 dvHeap) ops1 ∧
    (∀ x, 32 ≤ x → x ∉ [dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 * fc1.length ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm3 x = wm2 x) := by
  intro fc1 ops1
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHp200 : 200 ≤ hp0 := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h5_w : 5 < 2 ^ w := by calc 5 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h3_half : 3 < 2 ^ (w - 1) := by calc 3 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  have hS_half : P.S < 2 ^ (w - 1) := by
    have : P.S ≤ P.R * P.S := Nat.le_mul_of_pos_left _ hR
    have : P.R * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hR_w : P.R < 2 ^ w := by rw [← hG2.R_eq]; exact hwm2_lt dvGR
  refine evalMemStmt_hIfZero_ex (by omega) (by decide) (dv200 h200) hwm2_lt trivial
    (emit_eV hv2_t1) (by dsimp only [hExprCost] at hrem2 ⊢; omega)
    (fun h0 wm2a rem2a hfa hlt2a hre2a => ?_) (fun hne wm2a rem2a hfa hlt2a hre2a => ?_)
  · have hfc : fc1 = [] := by simp [fc1, srcPrefixFCon]; omega
    have hops_e : ops1 = [] := by simp [ops1, hfc]
    refine ⟨wm2a, rem2a, evalMemStmt_nop,
      rem_sub1 hre2a (by dsimp only [hExprCost]; exact Nat.le_add_left_of_le (by decide)),
      (hfa dvS1OpsLen (by decide)).trans (by simp [hOL2, hfc]),
      le_of_eq ((hfa dvHeap (by decide)).trans hHp2).symm,
      by rw [(hfa dvHeap (by decide)).trans hHp2]; omega,
      by rw [hops_e]; exact symOpsMem_nil _ _ _ _,
      fun x hx _ _ _ => hfa x hx⟩
  · have hpos : 0 < (srcPrefixFCon P).count := by simp [srcPrefixFCon]; omega
    have hfc : fc1 = [srcPrefixFCon P] := by simp [fc1, hpos]
    have hG2a : GridRegsOK tagOff P wm2a :=
      gridRegsOK_of_frame hG2 fun x hx => hfa x (dvG_ge32 hx)
    have hOP2a : wm2a dvS1OpsPtr = opsPtr := (hfa dvS1OpsPtr (by decide)).trans hOP2
    have hOL2a : wm2a dvS1OpsLen = opsLen := (hfa dvS1OpsLen (by decide)).trans hOL2
    have hHp2a : wm2a dvHeap = hp0 := (hfa dvHeap (by decide)).trans hHp2
    have ht1_2a : wm2a dvTmp1 = min P.srcLen (P.S + P.smax) :=
      (hfa dvTmp1 (by decide)).trans hv2_t1
    have hm_lt : (P.R - 1) * P.S < P.R * P.S + P.smax := by
      have : 0 < P.S + P.smax := by omega
      have : (P.R - 1) * P.S + P.S = P.R * P.S := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    have hcell : (P.R - 1) * P.S * P.cs + 1 < P.size :=
      gridSize_mono_cell hR hm_lt (by omega)
    have hRS_half : (P.R - 1) * P.S < 2 ^ (w - 1) := by
      have hle : (P.R - 1) * P.S ≤ (P.R - 1) * P.S * P.cs := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hAddr1_w : P.gOff + (P.R - 1) * P.S * P.cs + 1 < 2 ^ (w - 1) := by omega
    obtain ⟨w3a, r3a, e3a, hr3a, v3a_ol, v3a_hp, v3a_a2, v3a_0, v3a_1, v3a_2, v3a_3, v3a_4,
        v3a_5, v3a_6, fr3a⟩ :=
      evalMemStmt_hPushOpHdr hw hOps200 (by omega) (by omega) (by omega) h3_half
        (om := om) (rem := rem2a) hlt2a hOP2a hOL2a hHp2a
        (cE := eV dvTmp1) (tE := eAdd (eV dvGTagOff) (eC 3)) (nE :=
          eC 3) (by decide) (by decide) (by decide) (dv200 h200)
        ⟨(dv200 h200), trivial⟩ trivial
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvTmp1 (by decide) (by decide)).trans ht1_2a)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          evalHExpr_add (emit_eV ((h' dvGTagOff (by decide)
          (by decide) (by dsimp only [dvGTagOff]; omega)).trans
              hG2a.tagOff_eq))
          (emit_eC (dvLt h200)) (by omega)⟩)
        (fun _ _ => ⟨trivial, evalHExpr_const (hHalf_w 3 h3_half)⟩)
        (hHalf_w _ (by omega)) (by omega) (hHalf_w 3 h3_half)
        (rem_step_ok hrem2 hre2a (by dsimp only [hExprCost]; linarith only []))
    have w3a_lt := (evalMemStmt_props w R A u Dc (by omega) rem2a _ wm2a om w3a om r3a e3a
      hlt2a).2
    have hfr3a' : ∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → w3a x = wm2a x := fr3a
    have hG3a : GridRegsOK tagOff P w3a :=
      gridRegsOK_of_frame hG2a fun x hx => hfr3a' x (dvG_ge32 hx)
        (dvG_not_mem hx) (Or.inl (by have := dvG_lt200 hx; omega))
    let addr3 := P.gOff + (P.R - 1) * P.S * P.cs
    have he3b : evalHExpr w R A Dc w3a
        (eAdd (eV dvGGOff) (eMul (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) (eV dvGCs))) =
        some addr3 := by
      refine evalHExpr_add (emit_eV hG3a.gOff_eq) (evalHExpr_mul
        (evalHExpr_mul (hExpr_sub_eq (emit_eV hG3a.R_eq) (evalHExpr_const h1_w) hR
          (by omega)) (emit_eV hG3a.S_eq) (hHalf_w _ hRS_half) hS_half)
        (emit_eV hG3a.cs_eq) (hHalf_w _ (by omega)) hCsHalf) ?_
      exact hHalf_w _ (by omega)
    obtain ⟨w3b, r3b, e3b, hr3b, v3b_t3, fr3b⟩ :=
      evalMemStmt_hAssign (dst := dvTmp3)
        (e := eAdd (eV dvGGOff) (eMul (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) (eV dvGCs)))
        (om := om) (rem := r3a) (by omega) (by decide) ⟨(dv200 h200), ⟨⟨⟨(dv200 h200), trivial⟩,
        (dv200 h200)⟩, (dv200 h200)⟩⟩ w3a_lt
        (by repeat first | exact trivial | constructor) he3b
        (rem_step_ok hrem2 (rem_sub2 hre2a hr3a (le_refl _))
          (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]))
    have w3b_lt := (evalMemStmt_props w R A u Dc (by omega) r3a _ w3a om w3b om r3b e3b w3a_lt).2
    have h3b_a2 : w3b dvAcc2 = hp0 := (fr3b dvAcc2 (by decide) (by decide)).trans v3a_a2
    have h3b_cs : w3b dvGCs = P.cs := (fr3b dvGCs (by decide) (by decide)).trans hG3a.cs_eq
    have h3b_src : w3b dvGSrcOff = P.srcOff :=
      (fr3b dvGSrcOff (by decide) (by decide)).trans hG3a.srcOff_eq
    obtain ⟨w3h, r3h, e3ch, hr3ch, hv3_0, hv3_1, hv3_2, hv3_3, hv3_4, hv3_5, fr3ch⟩ :=
      baseTail_fc1_stores (R := R) (A := A) (u := u) (Dc := Dc) hw h200 hHp200 (by omega)
        (hHalf_w _ (by dsimp only [addr3]; omega)) (om := om)
        w3b_lt h3b_a2 v3b_t3 h3b_cs h3b_src (r3b := r3b)
        (rem_step_ok hrem2 (rem_sub3 hre2a hr3a hr3b (le_refl _))
          (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]))
    have hkeep_3bh : ∀ x, 32 ≤ x → x ≠ dvTmp3 → (x < hp0 ∨ hp0 + 6 ≤ x) → w3h x = w3a x :=
      fun x hx hnt hhp => (fr3ch x hx hhp).trans (fr3b x hx hnt)
    have hev_all : evalMemStmt w R A u Dc
      (mSeqList
        [ hPushOpHdr (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 3)) (eC 3),
          hAssign dvTmp3
            (eAdd (eV dvGGOff) (eMul (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) (eV dvGCs))),
          hStore (eV dvAcc2) (eV dvTmp3),
          hStore (eAdd (eV dvAcc2) (eC 1)) (eV dvGCs),
          hStore (eAdd (eV dvAcc2) (eC 2)) (eAdd (eV dvTmp3) (eC 1)),
          hStore (eAdd (eV dvAcc2) (eC 3)) (eV dvGCs),
          hStore (eAdd (eV dvAcc2) (eC 4)) (eV dvGSrcOff),
          hStore (eAdd (eV dvAcc2) (eC 5)) (eC 1) ]) wm2a om rem2a = some (w3h, om, r3h) :=
      hMemStmt_seq_eq (by omega) hlt2a e3a (hMemStmt_seq_eq (by omega) w3a_lt e3b e3ch)
    have hsym_op : SymOpMem w3h (opsPtr + 7 * opsLen)
        (((srcPrefixFCon P).shiftTag tagOff).toSymOp) hp0 (hp0 + 6) := by
      have hk3 : ∀ x, 200 ≤ x → (x < hp0 ∨ hp0 + 6 ≤ x) → w3h x = w3a x :=
        fun x hx hhp => hkeep_3bh x (by omega) (by dsimp only [dvTmp3]; omega) hhp
      have hk_op : ∀ x, opsPtr + 7 * opsLen ≤ x → x < opsPtr + 7 * opsLen + 7 →
          w3h x = w3a x := fun x hx1 hx2 => hk3 x (by omega) (Or.inl (by omega))
      dsimp only [FCon.toSymOp, FCon.shiftTag, srcPrefixFCon, SymOpMem]
      refine ⟨rfl, (hk_op _ (by omega) (by omega)).trans v3a_0,
        (hk_op _ (by omega) (by omega)).trans v3a_1,
        (hk_op _ (by omega) (by omega)).trans v3a_2,
        (hk_op _ (by omega) (by omega)).trans (by simpa [Nat.add_comm] using v3a_3),
        (hk_op _ (by omega) (by omega)).trans v3a_4,
        (hk_op _ (by omega) (by omega)).trans (by simpa using v3a_5),
        (hk_op _ (by omega) (by omega)).trans v3a_6 |>.symm ▸ le_rfl, ?_, fun j => ?_⟩
      · rw [(hk_op _ (by omega) (by omega)).trans v3a_6]; simp
      · rw [(hk_op _ (by omega) (by omega)).trans v3a_6]
        obtain ⟨j, hj⟩ := j
        simp only [List.length_ofFn] at hj
        simp only [List.getElem_ofFn]
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact ⟨by simpa using hv3_0, hv3_1⟩
        · exact ⟨by simpa using hv3_2, hv3_3⟩
        · exact ⟨by simpa using hv3_4, hv3_5⟩
    have hops_mem : SymOpsMem w3h (opsPtr + 7 * opsLen) hp0 (w3h dvHeap) ops1 := by
      have hhp3h : w3h dvHeap = hp0 + 6 :=
        (hkeep_3bh dvHeap (by decide) (by decide) (by dsimp only [dvHeap]; omega)).trans
          (by simpa using v3a_hp)
      rw [hhp3h, show ops1 = [((srcPrefixFCon P).shiftTag tagOff).toSymOp] by simp [ops1, hfc]]
      intro k
      have hk0 : k.val = 0 := Nat.lt_one_iff.mp (by simp)
      simpa [hk0] using hsym_op
    have hhp3h : w3h dvHeap = hp0 + 6 :=
      (hkeep_3bh dvHeap (by decide) (by decide) (by dsimp only [dvHeap]; omega)).trans
        (by simpa using v3a_hp)
    have hol3h : w3h dvS1OpsLen = opsLen + 1 :=
      (hkeep_3bh dvS1OpsLen (by decide) (by decide)
        (by dsimp only [dvS1OpsLen]; omega)).trans v3a_ol
    refine ⟨w3h, r3h, hev_all, ?_, by rw [hfc]; exact hol3h,
      by rw [hhp3h]; omega, le_of_eq hhp3h, hops_mem, fun x hx hnot hdo hdh => ?_⟩
    · exact rem_sub2 (rem_sub3 hre2a hr3a hr3b (le_refl _)) hr3ch
        (by dsimp only [hExprCost]; linarith only [Nat.zero_le w])
    · exact (hkeep_3bh x hx (fun h => hnot (by simp [h])) hdh).trans
        ((hfr3a' x hx (fun h => hnot (mem_sub_all h))
          (by rw [hfc, List.length_singleton] at hdo; exact hdo.imp id (fun h => by omega))).trans
          (hfa x hx))

private lemma baseTail_fc2 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp1 : ℕ}
    (hR : 1 ≤ P.R) (hCsHalf : P.cs < 2 ^ (w - 1)) (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (_hSrcLenW : P.srcLen < 2 ^ (w - 1)) (hTagW : tagOff + 5 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 3) ≤ hp1) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp1 + 4 < 2 ^ w) (hOpsHalf : opsLen + 3 < 2 ^ (w - 1))
    {wm4 om : ℕ → ℕ} (hwm4_lt : ∀ x, wm4 x < 2 ^ w) (hG4 : GridRegsOK tagOff P wm4)
    (hOP4 : wm4 dvS1OpsPtr = opsPtr)
    (hOL4 : wm4 dvS1OpsLen = opsLen + ([srcPrefixFCon P].filter fun C => decide
      (0 < C.count)).length)
    (hHp4 : wm4 dvHeap = hp1)
    (hv4 : wm4 dvTmp1 = if P.srcLen < P.S + P.smax then 1 else 0)
    {rem4 : ℕ} (hrem4 : pushOpHdrCost w + 250 * w + 1500 ≤ rem4) :
    let fc1 := [srcPrefixFCon P].filter fun C => decide (0 < C.count)
    let fc2 := [srcMarkFCon P].filter fun C => decide (0 < C.count)
    let ops2 := fc2.map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm5 rem5,
    evalMemStmt w R A u Dc
      (hIfZero (eV dvTmp1) .nop
        (mSeqList
          [ hAssign dvTmp3
              (eAdd (eV dvGGOff)
                (eMul (eAdd (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) (eV dvGSrcLen))
                  (eV dvGCs))),
            hPushOp2 (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 4))
              (eV dvTmp3) (eC 0) (eAdd (eV dvTmp3) (eC 1)) (eC 0) ]))
      wm4 om rem4 = some (wm5, om, rem5) ∧
    rem4 - (pushOpHdrCost w + 250 * w + 1500) ≤ rem5 ∧
    wm5 dvS1OpsLen = opsLen + fc1.length + fc2.length ∧
    hp1 ≤ wm5 dvHeap ∧ wm5 dvHeap ≤ hp1 + 4 ∧
    SymOpsMem wm5 (opsPtr + 7 * (opsLen + fc1.length)) hp1 (wm5 dvHeap) ops2 ∧
    (∀ x, 32 ≤ x → x ∉ [dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * (opsLen + fc1.length) ∨
        opsPtr + 7 * (opsLen + fc1.length) + 7 * fc2.length ≤ x) →
      (x < hp1 ∨ hp1 + 4 ≤ x) → wm5 x = wm4 x) := by
  intro fc1 fc2 ops2
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h5_w : 5 < 2 ^ w := by calc 5 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  have hfc1_le : fc1.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  have hS_half : P.S < 2 ^ (w - 1) := by
    have : P.S ≤ P.R * P.S := Nat.le_mul_of_pos_left _ hR
    have : P.R * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hR_w : P.R < 2 ^ w := by rw [← hG4.R_eq]; exact hwm4_lt dvGR
  have hSmax_half : P.smax < 2 ^ (w - 1) := by
    have : P.smax ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hSSmax_w : P.S + P.smax < 2 ^ w := by
    have : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
    omega
  refine evalMemStmt_hIfZero_ex (by omega) (by decide) (dv200 h200) hwm4_lt trivial
    (emit_eV hv4) (by dsimp only [hExprCost] at hrem4 ⊢; omega)
    (fun h0 wm4a rem4a hfa hlt4a hre4a => ?_) (fun hne wm4a rem4a hfa hlt4a hre4a => ?_)
  · have hnot : ¬ P.srcLen < P.S + P.smax := fun h => by simp [h] at h0
    have hfc : fc2 = [] := by simp [fc2, srcMarkFCon, hnot]
    have hops_e : ops2 = [] := by simp [ops2, hfc]
    refine ⟨wm4a, rem4a, evalMemStmt_nop,
      rem_sub1 hre4a (by dsimp only [hExprCost]; exact Nat.le_add_left_of_le (by decide)),
      (hfa dvS1OpsLen (by decide)).trans (by simp [hOL4, hfc, fc1]),
      le_of_eq ((hfa dvHeap (by decide)).trans hHp4).symm,
      by rw [(hfa dvHeap (by decide)).trans hHp4]; omega,
      by rw [hops_e]; exact symOpsMem_nil _ _ _ _,
      fun x hx _ _ _ => hfa x hx⟩
  · have hlt : P.srcLen < P.S + P.smax := by split_ifs at hne <;> simp_all
    have hfc : fc2 = [srcMarkFCon P] := by simp [fc2, srcMarkFCon, hlt]
    have hG4a : GridRegsOK tagOff P wm4a :=
      gridRegsOK_of_frame hG4 fun x hx => hfa x (dvG_ge32 hx)
    have hOP4a : wm4a dvS1OpsPtr = opsPtr := (hfa dvS1OpsPtr (by decide)).trans hOP4
    have hOL4a : wm4a dvS1OpsLen = opsLen + fc1.length := (hfa dvS1OpsLen (by decide)).trans hOL4
    have hHp4a : wm4a dvHeap = hp1 := (hfa dvHeap (by decide)).trans hHp4
    have ht1_4a : wm4a dvTmp1 = 1 := by
      rw [hfa dvTmp1 (by decide), hv4, if_pos hlt]
    have hm_lt : (P.R - 1) * P.S + P.srcLen < P.R * P.S + P.smax := by
      have : (P.R - 1) * P.S + P.S = P.R * P.S := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    have hcell : ((P.R - 1) * P.S + P.srcLen) * P.cs + 1 < P.size :=
      gridSize_mono_cell hR hm_lt (by omega)
    have hRS_half : (P.R - 1) * P.S < 2 ^ (w - 1) := by
      have h1 : (P.R - 1) * P.S ≤ ((P.R - 1) * P.S + P.srcLen) * P.cs :=
        le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
      omega
    let addr := P.gOff + ((P.R - 1) * P.S + P.srcLen) * P.cs
    have hAddr1_w : addr + 1 < 2 ^ (w - 1) := by dsimp only [addr]; omega
    have he12a : evalHExpr w R A Dc wm4a
        (eAdd (eV dvGGOff)
          (eMul (eAdd (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) (eV dvGSrcLen)) (eV dvGCs))) =
        some addr := by
      refine evalHExpr_add (emit_eV hG4a.gOff_eq) (evalHExpr_mul
        (evalHExpr_add (evalHExpr_mul (hExpr_sub_eq (emit_eV hG4a.R_eq)
          (evalHExpr_const h1_w) hR (by omega)) (emit_eV hG4a.S_eq)
          (hHalf_w _ hRS_half) hS_half) (emit_eV hG4a.srcLen_eq)
          (hHalf_w _ (by
            have := Nat.le_mul_of_pos_right ((P.R - 1) * P.S + P.srcLen) (by omega : 0 < P.cs)
            omega)))
        (emit_eV hG4a.cs_eq) (hHalf_w _ (by omega)) hCsHalf) ?_
      exact hHalf_w _ (by omega)
    obtain ⟨w5a, r5a, e5a, hr5a, v5a_t3, fr5a⟩ :=
      evalMemStmt_hAssign (dst := dvTmp3)
        (e := eAdd (eV dvGGOff) (eMul (eAdd (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS))
          (eV dvGSrcLen)) (eV dvGCs)))
        (om := om) (rem := rem4a) (by omega) (by decide) ⟨(dv200 h200),
        ⟨⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩, (dv200 h200)⟩,
          (dv200 h200)⟩⟩ hlt4a
        (by repeat first | exact trivial | constructor) he12a
        (by dsimp only [hExprCost] at hrem4 hre4a ⊢; omega)
    have w5a_lt := (evalMemStmt_props w R A u Dc (by omega) rem4a _ wm4a om w5a om r5a e5a
      hlt4a).2
    have hG5a : GridRegsOK tagOff P w5a :=
      gridRegsOK_of_frame hG4a fun x hx => fr5a x (dvG_ge32 hx)
        (dvG_ne hx)
    have hOP5a : w5a dvS1OpsPtr = opsPtr := (fr5a dvS1OpsPtr (by decide) (by decide)).trans hOP4a
    have hOL5a : w5a dvS1OpsLen = opsLen + fc1.length :=
      (fr5a dvS1OpsLen (by decide) (by decide)).trans hOL4a
    have hHp5a : w5a dvHeap = hp1 := (fr5a dvHeap (by decide) (by decide)).trans hHp4a
    have ht1_5a : w5a dvTmp1 = 1 := (fr5a dvTmp1 (by decide) (by decide)).trans ht1_4a
    obtain ⟨w5b, r5b, e5b, hr5b, v5b_ol, v5b_hp, v5b_0, v5b_1, v5b_2, v5b_3, v5b_4, v5b_5,
        v5b_6, v5b_o0, v5b_s0, v5b_o1, v5b_s1, fr5b⟩ :=
      evalMemStmt_hPushOp2 hw hOps200 (by omega) (by omega) (by omega)
        (om := om) (rem := r5a) w5a_lt hOP5a hOL5a hHp5a
        (cE := eV dvTmp1) (tE := eAdd (eV dvGTagOff) (eC 4))
        (o0E := eV dvTmp3) (s0E := eC 0) (o1E := eAdd (eV dvTmp3) (eC 1)) (s1E := eC 0) 
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (dv200 h200) ⟨(dv200 h200), trivial⟩
        (dv200 h200) trivial ⟨(dv200 h200), trivial⟩ trivial
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvTmp1 (by decide) (by decide)).trans ht1_5a)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          evalHExpr_add (emit_eV ((h' dvGTagOff (by decide)
          (by decide) (by dsimp only [dvGTagOff]; omega)).trans
              hG5a.tagOff_eq))
          (emit_eC (by omega)) (by omega)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvTmp3 (by decide) (by decide)
          (by dsimp only [dvTmp3]; omega) (by dsimp only [dvTmp3]; omega)).trans
              v5a_t3)⟩)
        (fun _ _ => ⟨trivial, evalHExpr_const (by omega)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          evalHExpr_add (emit_eV ((h' dvTmp3 (by decide)
          (by decide) (by dsimp only [dvTmp3]; omega) (by dsimp only [dvTmp3]; omega)).trans
              v5a_t3))
          (evalHExpr_const h1_w) (hHalf_w _ hAddr1_w)⟩)
        (fun _ _ => ⟨trivial, evalHExpr_const (by omega)⟩)
        (by omega) (by omega) 
        (by
          dsimp only [hExprCost] at hrem4 hre4a hr5a ⊢
          omega)
    have hops_mem : SymOpsMem w5b (opsPtr + 7 * (opsLen + fc1.length)) hp1 (w5b dvHeap)
        ops2 := by
      rw [v5b_hp, show ops2 = [((srcMarkFCon P).shiftTag tagOff).toSymOp] by simp [ops2, hfc]]
      rintro ⟨k, hk⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      dsimp only [FCon.toSymOp, FCon.shiftTag, srcMarkFCon, SymOpMem]
      refine ⟨rfl, v5b_0,
        by simpa [hlt] using v5b_1, v5b_2, by simpa [Nat.add_comm] using v5b_3, v5b_4,
        by simpa using v5b_5, v5b_6.symm ▸ le_rfl, by rw [v5b_6]; simp, fun j => ?_⟩
      obtain ⟨j, hj⟩ := j
      simp only [List.length_ofFn] at hj
      simp only [List.getElem_ofFn]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rw [v5b_6]; exact ⟨by simpa using v5b_o0, v5b_s0⟩
      · rw [v5b_6]; exact ⟨v5b_o1, v5b_s1⟩
    refine ⟨w5b, r5b, hMemStmt_seq_eq (by omega) hlt4a e5a e5b,
      rem_sub3 hre4a hr5a hr5b (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]),
      by rw [hfc]; exact v5b_ol,
      by rw [v5b_hp]; omega, le_of_eq v5b_hp, hops_mem, fun x hx hnot hdo hdh => ?_⟩
    exact (fr5b x hx (fun h => hnot (mem_sub_all h))
      (by rw [hfc, List.length_singleton] at hdo; exact hdo.imp id (fun h => by omega))
      hdh).trans ((fr5a x hx (fun h => hnot (by simp [h]))).trans (hfa x hx))

private lemma baseTail_fc3 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp2 : ℕ}
    (hR : 1 ≤ P.R) (hCsHalf : P.cs < 2 ^ (w - 1)) (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (hSrcLenW : P.srcLen < 2 ^ (w - 1)) (hTagW : tagOff + 5 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 3) ≤ hp2) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp2 + 4 < 2 ^ w) (hOpsHalf : opsLen + 3 < 2 ^ (w - 1))
    {wm6 om : ℕ → ℕ} (hwm6_lt : ∀ x, wm6 x < 2 ^ w) (hG6 : GridRegsOK tagOff P wm6)
    (hOP6 : wm6 dvS1OpsPtr = opsPtr)
    (hOL6 : wm6 dvS1OpsLen = opsLen +
      ([srcPrefixFCon P].filter fun C => decide (0 < C.count)).length +
      ([srcMarkFCon P].filter fun C => decide (0 < C.count)).length)
    (hHp6 : wm6 dvHeap = hp2)
    (hv6 : wm6 dvTmp1 = (P.S + P.smax) - (P.srcLen + 1))
    {rem6 : ℕ} (hrem6 : pushOpHdrCost w + 250 * w + 1500 ≤ rem6) :
    let fc1 := [srcPrefixFCon P].filter fun C => decide (0 < C.count)
    let fc2 := [srcMarkFCon P].filter fun C => decide (0 < C.count)
    let fc3 := [srcTailFCon P].filter fun C => decide (0 < C.count)
    let ops3 := fc3.map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm7 rem7,
    evalMemStmt w R A u Dc
      (hIfZero (eV dvTmp1) .nop
        (mSeqList
          [ hAssign dvTmp3
              (eAdd (eV dvGGOff)
                (eMul (eAdd (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS))
                    (eAdd (eV dvGSrcLen) (eC 1))) (eV dvGCs))),
            hPushOp2 (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 5))
              (eV dvTmp3) (eV dvGCs) (eAdd (eV dvTmp3) (eC 1)) (eV dvGCs) ]))
      wm6 om rem6 = some (wm7, om, rem7) ∧
    rem6 - (pushOpHdrCost w + 250 * w + 1500) ≤ rem7 ∧
    wm7 dvS1OpsLen = opsLen + fc1.length + fc2.length + fc3.length ∧
    hp2 ≤ wm7 dvHeap ∧ wm7 dvHeap ≤ hp2 + 4 ∧
    SymOpsMem wm7 (opsPtr + 7 * (opsLen + fc1.length + fc2.length)) hp2 (wm7 dvHeap) ops3 ∧
    (∀ x, 32 ≤ x → x ∉ [dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * (opsLen + fc1.length + fc2.length) ∨
        opsPtr + 7 * (opsLen + fc1.length + fc2.length) + 7 * fc3.length ≤ x) →
      (x < hp2 ∨ hp2 + 4 ≤ x) → wm7 x = wm6 x) := by
  intro fc1 fc2 fc3 ops3
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h5_w : 5 < 2 ^ w := by calc 5 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  have hfc1_le : fc1.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  have hfc2_le : fc2.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  have hSrc1_w : P.srcLen + 1 < 2 ^ w := by
    have : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
    omega
  have hS_half : P.S < 2 ^ (w - 1) := by
    have : P.S ≤ P.R * P.S := Nat.le_mul_of_pos_left _ hR
    have : P.R * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hSSmax_w : P.S + P.smax < 2 ^ w := by
    have hSmax_half : P.smax < 2 ^ (w - 1) := by
      have : P.smax ≤ (P.R * P.S + P.smax) * P.cs :=
        le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
      dsimp only [GridParams.size] at hSizeW; omega
    have : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
    omega
  have hR_w : P.R < 2 ^ w := by rw [← hG6.R_eq]; exact hwm6_lt dvGR
  refine evalMemStmt_hIfZero_ex (by omega) (by decide) (dv200 h200) hwm6_lt trivial
    (emit_eV hv6) (by dsimp only [hExprCost] at hrem6 ⊢; omega)
    (fun h0 wm6a rem6a hfa hlt6a hre6a => ?_) (fun hne wm6a rem6a hfa hlt6a hre6a => ?_)
  · have hfc : fc3 = [] := by simp [fc3, srcTailFCon]; omega
    have hops_e : ops3 = [] := by simp [ops3, hfc]
    refine ⟨wm6a, rem6a, evalMemStmt_nop,
      rem_sub1 hre6a (by dsimp only [hExprCost]; exact Nat.le_add_left_of_le (by decide)),
      (hfa dvS1OpsLen (by decide)).trans (by simp [hOL6, hfc, fc1, fc2]),
      le_of_eq ((hfa dvHeap (by decide)).trans hHp6).symm,
      by rw [(hfa dvHeap (by decide)).trans hHp6]; omega,
      by rw [hops_e]; exact symOpsMem_nil _ _ _ _,
      fun x hx _ _ _ => hfa x hx⟩
  · have hlt : P.srcLen + 1 < P.S + P.smax := by omega
    have hfc : fc3 = [srcTailFCon P] := by simp [fc3, srcTailFCon]; omega
    have hG6a : GridRegsOK tagOff P wm6a :=
      gridRegsOK_of_frame hG6 fun x hx => hfa x (dvG_ge32 hx)
    have hOP6a : wm6a dvS1OpsPtr = opsPtr := (hfa dvS1OpsPtr (by decide)).trans hOP6
    have hOL6a : wm6a dvS1OpsLen = opsLen + fc1.length + fc2.length :=
      (hfa dvS1OpsLen (by decide)).trans hOL6
    have hHp6a : wm6a dvHeap = hp2 := (hfa dvHeap (by decide)).trans hHp6
    have ht1_6a : wm6a dvTmp1 = (P.S + P.smax) - (P.srcLen + 1) :=
      (hfa dvTmp1 (by decide)).trans hv6
    have hm_lt : (P.R - 1) * P.S + (P.srcLen + 1) < P.R * P.S + P.smax := by
      have : (P.R - 1) * P.S + P.S = P.R * P.S := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    have hcell : ((P.R - 1) * P.S + (P.srcLen + 1)) * P.cs + 1 < P.size :=
      gridSize_mono_cell hR hm_lt (by omega)
    have hRS_half : (P.R - 1) * P.S < 2 ^ (w - 1) := by
      have h1 : (P.R - 1) * P.S ≤ ((P.R - 1) * P.S + (P.srcLen + 1)) * P.cs :=
        le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
      omega
    let addr := P.gOff + ((P.R - 1) * P.S + (P.srcLen + 1)) * P.cs
    have hAddr1_w : addr + 1 < 2 ^ (w - 1) := by dsimp only [addr]; omega
    have he14a : evalHExpr w R A Dc wm6a
        (eAdd (eV dvGGOff)
          (eMul (eAdd (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS))
              (eAdd (eV dvGSrcLen) (eC 1))) (eV dvGCs))) = some addr := by
      refine evalHExpr_add (emit_eV hG6a.gOff_eq) (evalHExpr_mul
        (evalHExpr_add (evalHExpr_mul (hExpr_sub_eq (emit_eV hG6a.R_eq)
          (evalHExpr_const h1_w) hR (by omega)) (emit_eV hG6a.S_eq)
          (hHalf_w _ hRS_half) hS_half)
          (evalHExpr_add (emit_eV hG6a.srcLen_eq) (evalHExpr_const h1_w) hSrc1_w)
          (hHalf_w _ (by
            have := Nat.le_mul_of_pos_right ((P.R - 1) * P.S + (P.srcLen + 1)) (by omega : 0 < P.cs)
            omega)))
        (emit_eV hG6a.cs_eq) (hHalf_w _ (by omega)) hCsHalf) ?_
      exact hHalf_w _ (by omega)
    obtain ⟨w7a, r7a, e7a, hr7a, v7a_t3, fr7a⟩ :=
      evalMemStmt_hAssign (dst := dvTmp3)
        (e := eAdd (eV dvGGOff) (eMul (eAdd (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS))
          (eAdd (eV dvGSrcLen) (eC 1))) (eV dvGCs)))
        (om := om) (rem := rem6a) (by omega) (by decide) ⟨(dv200 h200),
        ⟨⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
          ⟨(dv200 h200), trivial⟩⟩, (dv200 h200)⟩⟩ hlt6a
        (by repeat first | exact trivial | constructor) he14a
        (by dsimp only [hExprCost] at hrem6 hre6a ⊢; omega)
    have w7a_lt := (evalMemStmt_props w R A u Dc (by omega) rem6a _ wm6a om w7a om r7a e7a
      hlt6a).2
    have hG7a : GridRegsOK tagOff P w7a :=
      gridRegsOK_of_frame hG6a fun x hx => fr7a x (dvG_ge32 hx)
        (dvG_ne hx)
    have hOP7a : w7a dvS1OpsPtr = opsPtr := (fr7a dvS1OpsPtr (by decide) (by decide)).trans hOP6a
    have hOL7a : w7a dvS1OpsLen = opsLen + fc1.length + fc2.length :=
      (fr7a dvS1OpsLen (by decide) (by decide)).trans hOL6a
    have hHp7a : w7a dvHeap = hp2 := (fr7a dvHeap (by decide) (by decide)).trans hHp6a
    have ht1_7a : w7a dvTmp1 = (P.S + P.smax) - (P.srcLen + 1) :=
      (fr7a dvTmp1 (by decide) (by decide)).trans ht1_6a
    obtain ⟨w7b, r7b, e7b, hr7b, v7b_ol, v7b_hp, v7b_0, v7b_1, v7b_2, v7b_3, v7b_4, v7b_5,
        v7b_6, v7b_o0, v7b_s0, v7b_o1, v7b_s1, fr7b⟩ :=
      evalMemStmt_hPushOp2 hw hOps200 (by omega) (by omega) (by omega)
        (om := om) (rem := r7a) w7a_lt hOP7a hOL7a hHp7a
        (cE := eV dvTmp1) (tE := eAdd (eV dvGTagOff) (eC 5))
        (o0E := eV dvTmp3) (s0E := eV dvGCs) (o1E := eAdd (eV dvTmp3) (eC 1)) (s1E := eV dvGCs) 
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (dv200 h200) ⟨(dv200 h200), trivial⟩
        (dv200 h200) (dv200 h200) ⟨(dv200 h200), trivial⟩
        (dv200 h200)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvTmp1 (by decide) (by decide)).trans ht1_7a)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          evalHExpr_add (emit_eV ((h' dvGTagOff (by decide)
          (by decide) (by dsimp only [dvGTagOff]; omega)).trans
              hG7a.tagOff_eq))
          (emit_eC (by omega)) (by omega)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvTmp3 (by decide) (by decide)
          (by dsimp only [dvTmp3]; omega) (by dsimp only [dvTmp3]; omega)).trans
              v7a_t3)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvGCs (by decide) (by decide)
          (by dsimp only [dvGCs]; omega) (by dsimp only [dvGCs]; omega)).trans
              hG7a.cs_eq)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          evalHExpr_add (emit_eV ((h' dvTmp3 (by decide)
          (by decide) (by dsimp only [dvTmp3]; omega) (by dsimp only [dvTmp3]; omega)).trans
              v7a_t3))
          (evalHExpr_const h1_w) (hHalf_w _ hAddr1_w)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvGCs (by decide) (by decide)
          (by dsimp only [dvGCs]; omega) (by dsimp only [dvGCs]; omega)).trans
              hG7a.cs_eq)⟩)
        (by omega) (by omega) 
        (by
          dsimp only [hExprCost] at hrem6 hre6a hr7a ⊢
          omega)
    have hops_mem : SymOpsMem w7b (opsPtr + 7 * (opsLen + fc1.length + fc2.length)) hp2
        (w7b dvHeap) ops3 := by
      rw [v7b_hp, show ops3 = [((srcTailFCon P).shiftTag tagOff).toSymOp] by simp [ops3, hfc]]
      rintro ⟨k, hk⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      dsimp only [FCon.toSymOp, FCon.shiftTag, srcTailFCon, SymOpMem]
      refine ⟨rfl, v7b_0, by simpa using v7b_1, v7b_2, by simpa [Nat.add_comm] using v7b_3, v7b_4,
        by simpa using v7b_5, v7b_6.symm ▸ le_rfl, by rw [v7b_6]; simp, fun j => ?_⟩
      obtain ⟨j, hj⟩ := j
      simp only [List.length_ofFn] at hj
      simp only [List.getElem_ofFn]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rw [v7b_6]; exact ⟨by simpa using v7b_o0, v7b_s0⟩
      · rw [v7b_6]; exact ⟨v7b_o1, v7b_s1⟩
    refine ⟨w7b, r7b, hMemStmt_seq_eq (by omega) hlt6a e7a e7b,
      rem_sub3 hre6a hr7a hr7b (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]),
      by rw [hfc]; exact v7b_ol,
      by rw [v7b_hp]; omega, le_of_eq v7b_hp, hops_mem, fun x hx hnot hdo hdh => ?_⟩
    exact (fr7b x hx (fun h => hnot (mem_sub_all h))
      (by rw [hfc, List.length_singleton] at hdo; exact hdo.imp id (fun h => by omega))
      hdh).trans ((fr7a x hx (fun h => hnot (by simp [h]))).trans (hfa x hx))

lemma evalMemStmt_hS1EmitGridBaseTail {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp0 : ℕ}
    (hR : 1 ≤ P.R) (hCsHalf : P.cs < 2 ^ (w - 1)) (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (hSrcW : P.srcOff < 2 ^ (w - 1)) (hSrcLenW : P.srcLen < 2 ^ (w - 1))
    (hTagW : tagOff + 5 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 3) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 14 < 2 ^ w) (hOpsHalf : opsLen + 3 < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hG : GridRegsOK tagOff P wm)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : 3 * pushOpHdrCost w + 700 * w + 5500 ≤ rem) :
    let tailFc :=
      ([srcPrefixFCon P, srcMarkFCon P, srcTailFCon P].filter fun C => decide (0 < C.count))
    let ops := tailFc.map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mSeqList
          [ hAssign dvTmp2 (eAdd (eV dvGS) (eV dvGSmax)),
            hIfZero (eUlt (eV dvGSrcLen) (eV dvTmp2))
              (hAssign dvTmp1 (eV dvTmp2)) (hAssign dvTmp1 (eV dvGSrcLen)),
            hIfZero (eV dvTmp1) .nop
              (mSeqList
                [ hPushOpHdr (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 3)) (eC 3),
                  hAssign dvTmp3
                    (eAdd (eV dvGGOff)
                      (eMul (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) (eV dvGCs))),
                  hStore (eV dvAcc2) (eV dvTmp3),
                  hStore (eAdd (eV dvAcc2) (eC 1)) (eV dvGCs),
                  hStore (eAdd (eV dvAcc2) (eC 2)) (eAdd (eV dvTmp3) (eC 1)),
                  hStore (eAdd (eV dvAcc2) (eC 3)) (eV dvGCs),
                  hStore (eAdd (eV dvAcc2) (eC 4)) (eV dvGSrcOff),
                  hStore (eAdd (eV dvAcc2) (eC 5)) (eC 1) ]),
            hAssign dvTmp1 (eUlt (eV dvGSrcLen) (eV dvTmp2)),
            hIfZero (eV dvTmp1) .nop
              (mSeqList
                [ hAssign dvTmp3
                    (eAdd (eV dvGGOff)
                      (eMul (eAdd (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) (eV dvGSrcLen))
                        (eV dvGCs))),
                  hPushOp2 (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 4))
                    (eV dvTmp3) (eC 0) (eAdd (eV dvTmp3) (eC 1)) (eC 0) ]),
            hIfZero (eUlt (eAdd (eV dvGSrcLen) (eC 1)) (eV dvTmp2))
              (hAssign dvTmp1 (eC 0))
              (hAssign dvTmp1 (eSub (eV dvTmp2) (eAdd (eV dvGSrcLen) (eC 1)))),
            hIfZero (eV dvTmp1) .nop
              (mSeqList
                [ hAssign dvTmp3
                    (eAdd (eV dvGGOff)
                      (eMul (eAdd (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS))
                          (eAdd (eV dvGSrcLen) (eC 1))) (eV dvGCs))),
                  hPushOp2 (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 5))
                    (eV dvTmp3) (eV dvGCs) (eAdd (eV dvTmp3) (eC 1)) (eV dvGCs) ]) ])
        wm om rem = some (wm', om, rem') ∧
      rem - (3 * pushOpHdrCost w + 700 * w + 5500) ≤ rem' ∧
      ops.length ≤ 3 ∧ wm' dvS1OpsLen = opsLen + ops.length ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + 14 ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (wm' dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 21 ≤ x) →
        (x < hp0 ∨ hp0 + 14 ≤ x) → wm' x = wm x) := by
  intro tailFc ops
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h5_w : 5 < 2 ^ w := by calc 5 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h3_half : 3 < 2 ^ (w - 1) := by calc 3 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  have hS_half : P.S < 2 ^ (w - 1) := by
    have : P.S ≤ P.R * P.S := Nat.le_mul_of_pos_left _ hR
    have : P.R * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hSmax_half : P.smax < 2 ^ (w - 1) := by
    have : P.smax ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hSSmax_w : P.S + P.smax < 2 ^ w := by
    have : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
    omega
  have hSrc1_w : P.srcLen + 1 < 2 ^ w := by
    have : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
    omega
  have hR_w : P.R < 2 ^ w := by rw [← hG.R_eq]; exact hwm dvGR
  have he8 : evalHExpr w R A Dc wm (eAdd (eV dvGS) (eV dvGSmax)) = some (P.S + P.smax) :=
    evalHExpr_add (emit_eV hG.S_eq) (emit_eV hG.smax_eq) hSSmax_w
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (dst := dvTmp2) (e := eAdd (eV dvGS) (eV dvGSmax))
      (om := om) (rem := rem) (by omega) (by decide) ⟨(dv200 h200), (dv200 h200)⟩
      hwm (by repeat first | exact trivial | constructor) he8
        (by dsimp only [hExprCost] at hrem ⊢; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hG1 : GridRegsOK tagOff P wm1 :=
    gridRegsOK_of_frame hG fun x hx => hfr1 x (dvG_ge32 hx)
      (dvG_ne hx)
  have he9_c : evalHExpr w R A Dc wm1 (eUlt (eV dvGSrcLen) (eV dvTmp2)) =
      some (if P.srcLen < P.S + P.smax then 1 else 0) :=
    hExpr_ult_eq (emit_eV hG1.srcLen_eq) (emit_eV hv1)
  obtain ⟨wm2, rem2, hev2, hrem2, hv2_t1, hv2_t2, hfr2⟩ : ∃ wm2 rem2,
      evalMemStmt w R A u Dc
        (hIfZero (eUlt (eV dvGSrcLen) (eV dvTmp2))
          (hAssign dvTmp1 (eV dvTmp2)) (hAssign dvTmp1 (eV dvGSrcLen)))
        wm1 om rem1 = some (wm2, om, rem2) ∧
      rem1 - 250 ≤ rem2 ∧ wm2 dvTmp1 = min P.srcLen (P.S + P.smax) ∧
      wm2 dvTmp2 = P.S + P.smax ∧ (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm2 x = wm1 x) := by
    refine evalMemStmt_hIfZero_ex (om := om) (rem := rem1) (by omega) (by decide)
      ⟨(dv200 h200), (dv200 h200)⟩ hwm1_lt (by repeat first | exact trivial | constructor) he9_c
      (by dsimp only [hExprCost] at hrem hrem1 ⊢; omega)
      (fun h0 wm1a rem1a hfa hlt1a hre1a => ?_) (fun hne wm1a rem1a hfa hlt1a hre1a => ?_)
    · have hv1a_t2 : wm1a dvTmp2 = P.S + P.smax := (hfa dvTmp2 (by decide)).trans hv1
      obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
        evalMemStmt_hAssign (dst := dvTmp1) (e := eV dvTmp2) (om := om) (rem := rem1a)
          (by omega) (by decide) (dv200 h200) hlt1a trivial
          (emit_eV hv1a_t2) (by dsimp only [hExprCost] at hrem hrem1 hre1a ⊢; omega)
      have hmin : P.S + P.smax = min P.srcLen (P.S + P.smax) := by
        by_cases h : P.srcLen < P.S + P.smax; · rw [if_pos h] at h0; omega
        exact (min_eq_right (le_of_not_gt h)).symm
      exact ⟨wm2, rem2, hev2,
        rem_sub2 hre1a hrem2 (by dsimp only [hExprCost]; linarith only []),
        hv2.trans hmin,
        (hfr2 dvTmp2 (by decide) (by decide)).trans hv1a_t2,
        fun x hx hne => (hfr2 x hx hne).trans (hfa x hx)⟩
    · have hG1a : GridRegsOK tagOff P wm1a :=
        gridRegsOK_of_frame hG1 fun x hx => hfa x (dvG_ge32 hx)
      have hv1a_t2 : wm1a dvTmp2 = P.S + P.smax := (hfa dvTmp2 (by decide)).trans hv1
      obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
        evalMemStmt_hAssign (dst := dvTmp1) (e := eV dvGSrcLen) (om := om) (rem := rem1a)
          (by omega) (by decide) (dv200 h200) hlt1a trivial
          (emit_eV hG1a.srcLen_eq) (by dsimp only [hExprCost] at hrem hrem1 hre1a ⊢; omega)
      have hmin : P.srcLen = min P.srcLen (P.S + P.smax) := by
        by_cases h : P.srcLen < P.S + P.smax; · exact (min_eq_left (le_of_lt h)).symm
        rw [if_neg h] at hne; exact absurd rfl hne
      exact ⟨wm2, rem2, hev2,
        rem_sub2 hre1a hrem2 (by dsimp only [hExprCost]; linarith only []),
        hv2.trans hmin,
        (hfr2 dvTmp2 (by decide) (by decide)).trans hv1a_t2,
        fun x hx hne' => (hfr2 x hx hne').trans (hfa x hx)⟩
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have hkeep12 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2] → wm2 x = wm x := fun x hx hnot =>
    (hfr2 x hx (fun h => hnot (by simp [h]))).trans (hfr1 x hx (fun h => hnot (by simp [h])))
  have hG2 : GridRegsOK tagOff P wm2 :=
    gridRegsOK_of_frame hG fun x hx => hkeep12 x (dvG_ge32 hx)
      (dvG_not_mem hx)
  have hOP2 : wm2 dvS1OpsPtr = opsPtr :=
    (hkeep12 dvS1OpsPtr (by decide) (by decide)).trans hOP
  have hOL2 : wm2 dvS1OpsLen = opsLen :=
    (hkeep12 dvS1OpsLen (by decide) (by decide)).trans hOL
  have hHp2 : wm2 dvHeap = hp0 := (hkeep12 dvHeap (by decide) (by decide)).trans hHp
  let fc1 := [srcPrefixFCon P].filter fun C => decide (0 < C.count)
  let ops1 := fc1.map fun C => (C.shiftTag tagOff).toSymOp
  obtain ⟨wm3, rem3, hev3, hrem3, hv3_ol, hv3_hp_lo, hv3_hp_hi, hops3, hfr3⟩ :=
    baseTail_fc1 hw P hR hCsHalf hSizeW hSrcW hSrcLenW hTagW hOpsDisj hOps200 hHpW hOpsHalf
      (om := om) (rem2 := rem2) hwm2_lt hG2 hOP2 hOL2 hHp2 hv2_t1
      (rem_step_ok hrem (rem_sub2 hrem1 hrem2 (le_refl _))
        (by dsimp only [hExprCost]; linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w]))
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3
    hwm2_lt).2
  let hp1 := wm3 dvHeap
  have hkeep13 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen,
      dvHeap] → (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + fc1.length) ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm3 x = wm x := fun x hx hnot hdo hdh =>
    (hfr3 x hx (fun h => hnot (mem_sub_all h))
      (hdo.imp id (fun h => by dsimp only [fc1] at h ⊢; omega)) hdh).trans
      (hkeep12 x hx (fun h => hnot (mem_sub_all h)))
  have hG3 : GridRegsOK tagOff P wm3 :=
    gridRegsOK_of_frame hG fun x hx => hkeep13 x (dvG_ge32 hx)
      (dvG_not_mem hx) (Or.inl (by have := dvG_lt200 hx; omega))
        (Or.inl (by have := dvG_lt200 hx; omega))
  have hOP3 : wm3 dvS1OpsPtr = opsPtr :=
    (hkeep13 dvS1OpsPtr (by decide) (by decide) (by dsimp only [dvS1OpsPtr]; omega)
      (by dsimp only [dvS1OpsPtr]; omega)).trans hOP
  have hv3_t2 : wm3 dvTmp2 = P.S + P.smax :=
    (hfr3 dvTmp2 (by decide) (by decide) (by dsimp only [dvTmp2]; omega)
      (by dsimp only [dvTmp2]; omega)).trans hv2_t2
  have he11 : evalHExpr w R A Dc wm3 (eUlt (eV dvGSrcLen) (eV dvTmp2)) =
      some (if P.srcLen < P.S + P.smax then 1 else 0) :=
    hExpr_ult_eq (emit_eV hG3.srcLen_eq) (emit_eV hv3_t2)
  obtain ⟨wm4, rem4, hev4, hrem4, hv4, hfr4⟩ :=
    evalMemStmt_hAssign (dst := dvTmp1) (e := eUlt (eV dvGSrcLen) (eV dvTmp2))
      (om := om) (rem := rem3) (by omega) (by decide) ⟨(dv200 h200), (dv200 h200)⟩
      hwm3_lt (by repeat first | exact trivial | constructor) he11
      (rem_step_ok hrem (rem_sub3 hrem1 hrem2 hrem3 (le_refl _))
        (by dsimp only [hExprCost]; linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w]))
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem3 _ wm3 om wm4 om rem4 hev4
    hwm3_lt).2
  have hG4 : GridRegsOK tagOff P wm4 :=
    gridRegsOK_of_frame hG3 fun x hx => hfr4 x (dvG_ge32 hx)
      (dvG_ne hx)
  have hOP4 : wm4 dvS1OpsPtr = opsPtr := (hfr4 dvS1OpsPtr (by decide) (by decide)).trans hOP3
  have hOL4 : wm4 dvS1OpsLen = opsLen + fc1.length :=
    (hfr4 dvS1OpsLen (by decide) (by decide)).trans hv3_ol
  have hHp4 : wm4 dvHeap = hp1 := (hfr4 dvHeap (by decide) (by decide)).trans rfl
  have hv4_t2 : wm4 dvTmp2 = P.S + P.smax := (hfr4 dvTmp2 (by decide) (by decide)).trans hv3_t2
  let fc2 := [srcMarkFCon P].filter fun C => decide (0 < C.count)
  let ops2 := fc2.map fun C => (C.shiftTag tagOff).toSymOp
  have hfc1_le : fc1.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  obtain ⟨wm5, rem5, hev5, hrem5, hv5_ol, hv5_hp_lo, hv5_hp_hi, hops5, hfr5⟩ :=
    baseTail_fc2 hw P hR hCsHalf hSizeW hSrcLenW hTagW (by omega) hOps200 (by omega) hOpsHalf
      (om := om) (rem4 := rem4) hwm4_lt hG4 hOP4 hOL4 hHp4 hv4
      (rem_step_ok hrem (rem_sub2 (rem_sub3 hrem1 hrem2 hrem3 (le_refl _)) hrem4 (le_refl _))
        (by dsimp only [hExprCost]; linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w]))
  have hwm5_lt := (evalMemStmt_props w R A u Dc (by omega) rem4 _ wm4 om wm5 om rem5 hev5
    hwm4_lt).2
  let hp2 := wm5 dvHeap
  have hkeep45 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * (opsLen + fc1.length) ∨
        opsPtr + 7 * (opsLen + fc1.length) + 7 * fc2.length ≤ x) →
      (x < hp1 ∨ hp1 + 4 ≤ x) → wm5 x = wm3 x := fun x hx hnot hdo hdh =>
    (hfr5 x hx (fun h => hnot (mem_sub_all h))
      (hdo.imp id (fun h => by dsimp only [fc1, fc2] at h ⊢; omega)) hdh).trans
      (hfr4 x hx (fun h => hnot (by simp [h])))
  have hG5 : GridRegsOK tagOff P wm5 :=
    gridRegsOK_of_frame hG3 fun x hx => hkeep45 x (dvG_ge32 hx)
      (dvG_not_mem hx) (Or.inl (by have := dvG_lt200 hx; omega))
        (Or.inl (by have := dvG_lt200 hx; omega))
  have hOP5 : wm5 dvS1OpsPtr = opsPtr :=
    (hkeep45 dvS1OpsPtr (by decide) (by decide) (by dsimp only [dvS1OpsPtr]; omega)
      (by dsimp only [dvS1OpsPtr]; omega)).trans hOP3
  have hv5_t2 : wm5 dvTmp2 = P.S + P.smax :=
    (hkeep45 dvTmp2 (by decide) (by decide) (by dsimp only [dvTmp2]; omega)
      (by dsimp only [dvTmp2]; omega)).trans hv3_t2
  have he13_c : evalHExpr w R A Dc wm5 (eUlt (eAdd (eV dvGSrcLen) (eC 1)) (eV dvTmp2)) =
      some (if P.srcLen + 1 < P.S + P.smax then 1 else 0) :=
    hExpr_ult_eq (evalHExpr_add (emit_eV hG5.srcLen_eq) (evalHExpr_const h1_w)
      hSrc1_w) (emit_eV hv5_t2)
  obtain ⟨wm6, rem6, hev6, hrem6, hv6, hfr6⟩ : ∃ wm6 rem6,
      evalMemStmt w R A u Dc
        (hIfZero (eUlt (eAdd (eV dvGSrcLen) (eC 1)) (eV dvTmp2))
          (hAssign dvTmp1 (eC 0))
          (hAssign dvTmp1 (eSub (eV dvTmp2) (eAdd (eV dvGSrcLen) (eC 1)))))
        wm5 om rem5 = some (wm6, om, rem6) ∧
      rem5 - 400 ≤ rem6 ∧ wm6 dvTmp1 = (P.S + P.smax) - (P.srcLen + 1) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm6 x = wm5 x) := by
    have hb5 := rem_sub3 (rem_sub3 hrem1 hrem2 hrem3 (le_refl _)) hrem4 hrem5 (le_refl _)
    refine evalMemStmt_hIfZero_ex (by omega) (by decide) ⟨⟨(dv200 h200), trivial⟩,
      (dv200 h200)⟩ hwm5_lt (by repeat first | exact trivial | constructor) he13_c
      (rem_step_ok hrem hb5
        (by dsimp only [hExprCost]; linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w]))
      (fun h0 wm5a rem5a hfa hlt5a hre5a => ?_) (fun hne wm5a rem5a hfa hlt5a hre5a => ?_)
    · have hnot : ¬ P.srcLen + 1 < P.S + P.smax := fun h => by rw [if_pos h] at h0; omega
      obtain ⟨wm6, rem6, hev6, hrem6, hv6, hfr6⟩ :=
        evalMemStmt_hAssign (dst := dvTmp1) (e := eC 0) (om := om) (rem := rem5a)
          (by omega) (by decide) trivial hlt5a trivial (emit_eC (Nat.two_pow_pos w))
          (rem_step_ok hrem (rem_sub2 hb5 hre5a (le_refl _))
            (by
              dsimp only [hExprCost]
              linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w]))
      exact ⟨wm6, rem6, hev6, rem_sub2 hre5a hrem6 (by dsimp only [hExprCost]; decide),
        hv6.trans (by omega), fun x hx hne' => (hfr6 x hx hne').trans (hfa x hx)⟩
    · have hlt : P.srcLen + 1 < P.S + P.smax :=
        by_contra fun h => hne (if_neg h)
      have hG5a : GridRegsOK tagOff P wm5a :=
        gridRegsOK_of_frame hG5 fun x hx => hfa x (dvG_ge32 hx)
      have hv5a_t2 : wm5a dvTmp2 = P.S + P.smax := (hfa dvTmp2 (by decide)).trans hv5_t2
      obtain ⟨wm6, rem6, hev6, hrem6, hv6, hfr6⟩ :=
        evalMemStmt_hAssign (dst := dvTmp1)
          (e := eSub (eV dvTmp2) (eAdd (eV dvGSrcLen) (eC 1))) (om := om) (rem := rem5a)
          (by omega) (by decide) ⟨(dv200 h200),
          ⟨(dv200 h200), trivial⟩⟩ hlt5a ⟨trivial, ⟨trivial, trivial⟩⟩
          (hExpr_sub_eq (emit_eV hv5a_t2) (evalHExpr_add
            (emit_eV hG5a.srcLen_eq) (evalHExpr_const h1_w) hSrc1_w)
            (by omega) hSSmax_w)
          (rem_step_ok hrem (rem_sub2 hb5 hre5a (le_refl _))
            (by
              dsimp only [hExprCost]
              linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w]))
      exact ⟨wm6, rem6, hev6, rem_sub2 hre5a hrem6 (by dsimp only [hExprCost]; decide), hv6,
        fun x hx hne' => (hfr6 x hx hne').trans (hfa x hx)⟩
  have hwm6_lt := (evalMemStmt_props w R A u Dc (by omega) rem5 _ wm5 om wm6 om rem6 hev6
    hwm5_lt).2
  have hG6 : GridRegsOK tagOff P wm6 :=
    gridRegsOK_of_frame hG5 fun x hx => hfr6 x (dvG_ge32 hx)
      (dvG_ne hx)
  have hOP6 : wm6 dvS1OpsPtr = opsPtr := (hfr6 dvS1OpsPtr (by decide) (by decide)).trans hOP5
  have hOL6 : wm6 dvS1OpsLen = opsLen + fc1.length + fc2.length :=
    (hfr6 dvS1OpsLen (by decide) (by decide)).trans hv5_ol
  have hHp6 : wm6 dvHeap = hp2 := (hfr6 dvHeap (by decide) (by decide)).trans rfl
  let fc3 := [srcTailFCon P].filter fun C => decide (0 < C.count)
  let ops3 := fc3.map fun C => (C.shiftTag tagOff).toSymOp
  have hfc2_le : fc2.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  obtain ⟨wm7, rem7, hev7, hrem7, hv7_ol, hv7_hp_lo, hv7_hp_hi, hops7, hfr7⟩ :=
    baseTail_fc3 hw P hR hCsHalf hSizeW hSrcLenW hTagW (by omega) hOps200 (by omega) hOpsHalf
      (om := om) (rem6 := rem6) hwm6_lt hG6 hOP6 hOL6 hHp6 hv6
      (rem_step_ok hrem
        (rem_sub2 (rem_sub3 (rem_sub3 hrem1 hrem2 hrem3 (le_refl _)) hrem4 hrem5 (le_refl _))
          hrem6 (le_refl _))
        (by dsimp only [hExprCost]; linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w]))
  have hev57 := hMemStmt_seq_eq (by omega) hwm5_lt hev6 hev7
  have hev37 := hMemStmt_seq_eq (by omega) hwm3_lt hev4 (hMemStmt_seq_eq (by
    omega) hwm4_lt hev5 hev57)
  have hevAll := hMemStmt_seq_eq (by omega) hwm hev1 (hMemStmt_seq_eq (by omega) hwm1_lt hev2
    (hMemStmt_seq_eq (by omega) hwm2_lt hev3 hev37))
  have hkeep57 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * (opsLen + fc1.length + fc2.length) ∨
        opsPtr + 7 * (opsLen + fc1.length + fc2.length) + 7 * fc3.length ≤ x) →
      (x < hp2 ∨ hp2 + 4 ≤ x) → wm7 x = wm5 x := fun x hx hnot hdo hdh =>
    (hfr7 x hx (fun h => hnot (mem_sub_all h))
      (hdo.imp id (fun h => by dsimp only [fc1, fc2, fc3] at h ⊢; omega)) hdh).trans
      (hfr6 x hx (fun h => hnot (by simp [h])))
  have hfc3_le : fc3.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  have htail_eq : tailFc = fc1 ++ fc2 ++ fc3 := by
    simp only [tailFc, fc1, fc2, fc3, ← List.filter_append]
    rfl
  have hops_eq : ops = ops1 ++ ops2 ++ ops3 := by
    dsimp only [ops, ops1, ops2, ops3]; rw [htail_eq, List.map_append, List.map_append]
  have ho1_l : ops1.length = fc1.length := by simp [ops1]
  have ho2_l : ops2.length = fc2.length := by simp [ops2]
  have hhp1_d : hp1 = wm3 dvHeap := rfl
  have hhp2_d : hp2 = wm5 dvHeap := rfl
  have hops1_f : SymOpsMem wm7 (opsPtr + 7 * opsLen) hp0 hp1 ops1 :=
    symOpsMem_frame hops3
      (fun x hx1 hx2 => (hkeep57 x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by simp [ops1] at hx2; omega)) (Or.inl (by omega))).trans
        (hkeep45 x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inl (by simp [ops1] at hx2; omega)) (Or.inl (by omega))))
      (fun x hx1 hx2 => (hkeep57 x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inr (by omega)) (Or.inl (by omega))).trans
        (hkeep45 x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inr (by omega)) (Or.inl (by omega))))
  have hops2_f : SymOpsMem wm7 (opsPtr + 7 * opsLen + 7 * ops1.length) hp1 hp2 ops2 := by
    rw [show opsPtr + 7 * opsLen + 7 * ops1.length = opsPtr + 7 * (opsLen + fc1.length) by
      simp [ops1]; omega]
    exact symOpsMem_frame hops5
      (fun x hx1 hx2 => hkeep57 x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by simp [ops2] at hx2; omega)) (Or.inl (by omega)))
      (fun x hx1 hx2 => hkeep57 x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inr (by omega)) (Or.inl (by omega)))
  have hops12 := symOpsMem_append hops1_f hops2_f (by omega) (by omega)
  have hops123 := symOpsMem_append hops12 (by
    rw [show opsPtr + 7 * opsLen + 7 * (ops1 ++ ops2).length =
      opsPtr + 7 * (opsLen + fc1.length + fc2.length) by simp [ops1, ops2]; omega]
    exact hops7) (by omega) (by omega)
  rw [← hops_eq] at hops123
  refine ⟨wm7, rem7, hevAll,
    rem_sub3 (rem_sub3 (rem_sub3 hrem1 hrem2 hrem3 (le_refl _)) hrem4 hrem5 (le_refl _))
      hrem6 hrem7 (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]),
    by simp [ops, htail_eq]; omega,
    by dsimp only [ops, fc1, fc2, fc3] at htail_eq ⊢; rw [hv7_ol, htail_eq]; simp; omega,
    by omega, by omega, hops123, fun x hx hnot hdo hdh => ?_⟩
  exact (hkeep57 x hx (fun h => hnot (mem_sub_all h)) (by omega) (by omega)).trans
    ((hkeep45 x hx (fun h => hnot (mem_sub_all h)) (by omega) (by omega)).trans
      (hkeep13 x hx hnot (by omega) (by omega)))

private lemma baseFixed_fc2 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp2 : ℕ}
    (hR : 1 ≤ P.R) (hCsHalf : P.cs < 2 ^ (w - 1)) (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (hTagW : tagOff + 5 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 7) ≤ hp2) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp2 + 4 < 2 ^ w) (hOpsHalf : opsLen + 7 < 2 ^ (w - 1))
    {wm5 om : ℕ → ℕ} (hwm5_lt : ∀ x, wm5 x < 2 ^ w) (hG5 : GridRegsOK tagOff P wm5)
    (hOP5 : wm5 dvS1OpsPtr = opsPtr)
    (hOL5 : wm5 dvS1OpsLen = opsLen +
      ([bitTrueFCon (if 0 < P.S then 1 else 0) (P.gOff + 2) 0].filter
        fun C => decide (0 < C.count)).length +
      ([bitFalseFCon (P.S - 1) (P.gOff + P.cs + 2) P.cs].filter
        fun C => decide (0 < C.count)).length)
    (hHp5 : wm5 dvHeap = hp2) (hv5_t1 : wm5 dvTmp1 = (P.R - 1) * P.S)
    {rem5 : ℕ} (hrem5 : pushOpHdrCost w + 66 * w + 1200 ≤ rem5) :
    let fc0 := [bitTrueFCon (if 0 < P.S then 1 else 0) (P.gOff + 2) 0].filter
      fun C => decide (0 < C.count)
    let fc1 := [bitFalseFCon (P.S - 1) (P.gOff + P.cs + 2) P.cs].filter
      fun C => decide (0 < C.count)
    let fc2 := [bitsEq2FCon ((P.R - 1) * P.S) (P.gOff + 2) P.cs
      (P.gOff + P.S * P.cs + 2) P.cs].filter fun C => decide (0 < C.count)
    let ops2 := fc2.map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm6 rem6,
    evalMemStmt w R A u Dc
      (hIfZero (eV dvTmp1) .nop
        (hPushOp2 (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 2))
          (eAdd (eV dvGGOff) (eC 2)) (eV dvGCs)
          (eAdd (eV dvGGOff) (eAdd (eMul (eV dvGS) (eV dvGCs)) (eC 2))) (eV dvGCs)))
      wm5 om rem5 = some (wm6, om, rem6) ∧
    rem5 - (pushOpHdrCost w + 66 * w + 1200) ≤ rem6 ∧
    wm6 dvS1OpsLen = opsLen + fc0.length + fc1.length + fc2.length ∧
    hp2 ≤ wm6 dvHeap ∧ wm6 dvHeap ≤ hp2 + 4 ∧
    SymOpsMem wm6 (opsPtr + 7 * (opsLen + fc0.length + fc1.length)) hp2 (wm6 dvHeap) ops2 ∧
    (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * (opsLen + fc0.length + fc1.length) ∨
        opsPtr + 7 * (opsLen + fc0.length + fc1.length) + 7 * fc2.length ≤ x) →
      (x < hp2 ∨ hp2 + 4 ≤ x) → wm6 x = wm5 x) := by
  intro fc0 fc1 fc2 ops2
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h5_w : 5 < 2 ^ w := by calc 5 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  have hfc0_le : fc0.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  have hfc1_le : fc1.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  have hS_half : P.S < 2 ^ (w - 1) := by
    have : P.S ≤ P.R * P.S := Nat.le_mul_of_pos_left _ hR
    have : P.R * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hR_w : P.R < 2 ^ w := by rw [← hG5.R_eq]; exact hwm5_lt dvGR
  refine evalMemStmt_hIfZero_ex (by omega) (by decide) (dv200 h200) hwm5_lt trivial
    (emit_eV hv5_t1) (by dsimp only [hExprCost] at hrem5 ⊢; omega)
    (fun h0 wm5a rem5a hfa hlt5a hr_b => ?_) (fun hne wm5a rem5a hfa hlt5a hr_b => ?_)
  · have hfc : fc2 = [] := by simp [fc2, bitsEq2FCon, h0]
    have hops_e : ops2 = [] := by simp [ops2, hfc]
    refine ⟨wm5a, rem5a, evalMemStmt_nop,
      rem_sub1 hr_b (by dsimp only [hExprCost]; exact Nat.le_add_left_of_le (by decide)),
      (hfa dvS1OpsLen (by decide)).trans (by simp [hOL5, hfc, fc0, fc1]),
      le_of_eq ((hfa dvHeap (by decide)).trans hHp5).symm,
      by rw [(hfa dvHeap (by decide)).trans hHp5]; omega,
      by rw [hops_e]; exact symOpsMem_nil _ _ _ _, fun x hx _ _ _ => hfa x hx⟩
  · have hR2 : 2 ≤ P.R := by by_cases h : P.R = 1 <;> [simp [h] at hne; omega]
    have hS1 : 1 ≤ P.S := by by_cases h : P.S = 0 <;> [simp [h] at hne; omega]
    have hfc : fc2 = [bitsEq2FCon ((P.R - 1) * P.S) (P.gOff + 2) P.cs
        (P.gOff + P.S * P.cs + 2) P.cs] := by simp [fc2, bitsEq2FCon]; omega
    have hG5a : GridRegsOK tagOff P wm5a :=
      gridRegsOK_of_frame hG5 fun x hx => hfa x (dvG_ge32 hx)
    have hOP5a : wm5a dvS1OpsPtr = opsPtr := (hfa dvS1OpsPtr (by decide)).trans hOP5
    have hOL5a : wm5a dvS1OpsLen = opsLen + fc0.length + fc1.length :=
      (hfa dvS1OpsLen (by decide)).trans hOL5
    have hHp5a : wm5a dvHeap = hp2 := (hfa dvHeap (by decide)).trans hHp5
    have ht1_5a : wm5a dvTmp1 = (P.R - 1) * P.S := (hfa dvTmp1 (by decide)).trans hv5_t1
    have hS_lt : P.S < P.R * P.S + P.smax := by
      have : 2 * P.S ≤ P.R * P.S := Nat.mul_le_mul_right _ hR2
      omega
    have hcell0 : 0 * P.cs + 2 < P.size := gridSize_mono_cell hR (by omega) (by omega)
    have hcellS : P.S * P.cs + 2 < P.size := gridSize_mono_cell hR hS_lt (by omega)
    have hSCs_w : P.S * P.cs < 2 ^ w := hHalf_w _ (by omega)
    have hSCs2_w : P.S * P.cs + 2 < 2 ^ w := hHalf_w _ (by omega)
    have hAddr0_w : P.gOff + 2 < 2 ^ w := hHalf_w _ (by simp at hcell0; omega)
    have hAddr1_w : P.gOff + (P.S * P.cs + 2) < 2 ^ w := hHalf_w _ (by omega)
    obtain ⟨w6, r6, e6, hr6, v6_ol, v6_hp, v6_0, v6_1, v6_2, v6_3, v6_4, v6_5, v6_6, v6_o0,
        v6_s0, v6_o1, v6_s1, fr6⟩ :=
      evalMemStmt_hPushOp2 hw hOps200 (by omega) (by omega) (by omega)
        (om := om) (rem := rem5a) hlt5a hOP5a hOL5a hHp5a
        (cE := eV dvTmp1) (tE := eAdd (eV dvGTagOff) (eC 2))
        (o0E := eAdd (eV dvGGOff) (eC 2)) (s0E := eV dvGCs)
        (o1E := eAdd (eV dvGGOff) (eAdd (eMul (eV dvGS) (eV dvGCs)) (eC 2))) (s1E := eV dvGCs) 
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (dv200 h200) ⟨(dv200 h200), trivial⟩ ⟨(dv200 h200), trivial⟩
        (dv200 h200)
        ⟨(dv200 h200), ⟨⟨(dv200 h200), (dv200 h200)⟩, trivial⟩⟩
        (dv200 h200)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvTmp1 (by decide) (by decide)).trans ht1_5a)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          evalHExpr_add (emit_eV ((h' dvGTagOff (by decide)
          (by decide) (by dsimp only [dvGTagOff]; omega)).trans
              hG5a.tagOff_eq))
          (evalHExpr_const h2_w) (by omega)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          evalHExpr_add (emit_eV ((h' dvGGOff (by decide)
          (by decide) (by dsimp only [dvGGOff]; omega) (by dsimp only [dvGGOff]; omega)).trans
              hG5a.gOff_eq)) (evalHExpr_const h2_w) hAddr0_w⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvGCs (by decide) (by decide)
          (by dsimp only [dvGCs]; omega) (by dsimp only [dvGCs]; omega)).trans
              hG5a.cs_eq)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          evalHExpr_add (emit_eV ((h' dvGGOff (by decide)
          (by decide) (by dsimp only [dvGGOff]; omega) (by dsimp only [dvGGOff]; omega)).trans
              hG5a.gOff_eq)) (evalHExpr_add (evalHExpr_mul (emit_eV ((h' dvGS (by decide)
          (by decide) (by dsimp only [dvGS]; omega) (by dsimp only [dvGS]; omega)).trans
              hG5a.S_eq))
          (emit_eV ((h' dvGCs (by decide) (by decide)
          (by dsimp only [dvGCs]; omega) (by dsimp only [dvGCs]; omega)).trans
              hG5a.cs_eq))
          hSCs_w hCsHalf) (evalHExpr_const h2_w) hSCs2_w) hAddr1_w⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvGCs (by decide) (by decide)
          (by dsimp only [dvGCs]; omega) (by dsimp only [dvGCs]; omega)).trans
              hG5a.cs_eq)⟩)
        (hHalf_w _ (by
          have h1 : (P.R - 1) * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
            le_trans (Nat.mul_le_mul_right _ (by omega))
              (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega)))
          dsimp only [GridParams.size] at hSizeW; omega))
        (by omega) (by dsimp only [hExprCost] at hrem5 hr_b ⊢; omega)
    have hops_mem : SymOpsMem w6 (opsPtr + 7 * (opsLen + fc0.length + fc1.length)) hp2
        (w6 dvHeap) ops2 := by
      rw [v6_hp, show ops2 = [((bitsEq2FCon ((P.R - 1) * P.S) (P.gOff + 2) P.cs
        (P.gOff + P.S * P.cs + 2) P.cs).shiftTag tagOff).toSymOp] by simp [ops2, hfc]]
      rintro ⟨k, hk⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      dsimp only [FCon.toSymOp, FCon.shiftTag, bitsEq2FCon, SymOpMem]
      refine ⟨rfl, v6_0,
        by simpa using v6_1, v6_2, by simpa [Nat.add_comm] using v6_3, v6_4, by simpa using v6_5,
        v6_6.symm ▸ le_rfl, by rw [v6_6]; simp, fun j => ?_⟩
      obtain ⟨j, hj⟩ := j
      simp only [List.length_ofFn] at hj
      simp only [List.getElem_ofFn]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rw [v6_6]; exact ⟨by simpa using v6_o0, v6_s0⟩
      · rw [v6_6]; exact ⟨by simpa [add_assoc] using v6_o1, v6_s1⟩
    refine ⟨w6, r6, e6,
      rem_sub2 hr_b hr6 (by dsimp only [hExprCost]; linarith only []),
      by rw [hfc]; exact v6_ol,
      by rw [v6_hp]; omega, le_of_eq v6_hp, hops_mem, fun x hx hnot hdo hdh => ?_⟩
    exact (fr6 x hx hnot
      (by rw [hfc, List.length_singleton] at hdo; exact hdo.imp id (fun h => by omega))
      hdh).trans (hfa x hx)

private lemma baseFixed_fc3 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp3 : ℕ}
    (hR : 1 ≤ P.R) (hCsHalf : P.cs < 2 ^ (w - 1)) (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (hTagW : tagOff + 5 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 7) ≤ hp3) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp3 + 2 < 2 ^ w) (hOpsHalf : opsLen + 7 < 2 ^ (w - 1))
    {wm6 om : ℕ → ℕ} (hwm6_lt : ∀ x, wm6 x < 2 ^ w) (hG6 : GridRegsOK tagOff P wm6)
    (hOP6 : wm6 dvS1OpsPtr = opsPtr)
    (hOL6 : wm6 dvS1OpsLen = opsLen +
      ([bitTrueFCon (if 0 < P.S then 1 else 0) (P.gOff + 2) 0].filter
        fun C => decide (0 < C.count)).length +
      ([bitFalseFCon (P.S - 1) (P.gOff + P.cs + 2) P.cs].filter
        fun C => decide (0 < C.count)).length +
      ([bitsEq2FCon ((P.R - 1) * P.S) (P.gOff + 2) P.cs
        (P.gOff + P.S * P.cs + 2) P.cs].filter fun C => decide (0 < C.count)).length)
    (hHp6 : wm6 dvHeap = hp3)
    {rem6 : ℕ} (hrem6 : pushOpHdrCost w + 132 * w + 1000 ≤ rem6) :
    let fc0 := [bitTrueFCon (if 0 < P.S then 1 else 0) (P.gOff + 2) 0].filter
      fun C => decide (0 < C.count)
    let fc1 := [bitFalseFCon (P.S - 1) (P.gOff + P.cs + 2) P.cs].filter
      fun C => decide (0 < C.count)
    let fc2 := [bitsEq2FCon ((P.R - 1) * P.S) (P.gOff + 2) P.cs
      (P.gOff + P.S * P.cs + 2) P.cs].filter fun C => decide (0 < C.count)
    let fc3 := [bitFalseFCon P.smax (P.gOff + P.R * P.S * P.cs + 2) P.cs].filter
      fun C => decide (0 < C.count)
    let ops3 := fc3.map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm7 rem7,
    evalMemStmt w R A u Dc
      (hIfZero (eV dvGSmax) .nop
        (hPushOp1 (eV dvGSmax) (eAdd (eV dvGTagOff) (eC 1))
          (eAdd (eV dvGGOff)
            (eAdd (eMul (eMul (eV dvGR) (eV dvGS)) (eV dvGCs)) (eC 2))) (eV dvGCs)))
      wm6 om rem6 = some (wm7, om, rem7) ∧
    rem6 - (pushOpHdrCost w + 132 * w + 1000) ≤ rem7 ∧
    wm7 dvS1OpsLen = opsLen + fc0.length + fc1.length + fc2.length + fc3.length ∧
    hp3 ≤ wm7 dvHeap ∧ wm7 dvHeap ≤ hp3 + 2 ∧
    SymOpsMem wm7 (opsPtr + 7 * (opsLen + fc0.length + fc1.length + fc2.length))
      hp3 (wm7 dvHeap) ops3 ∧
    (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * (opsLen + fc0.length + fc1.length + fc2.length) ∨
        opsPtr + 7 * (opsLen + fc0.length + fc1.length + fc2.length + fc3.length) ≤ x) →
      (x < hp3 ∨ hp3 + 2 ≤ x) → wm7 x = wm6 x) := by
  intro fc0 fc1 fc2 fc3 ops3
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h5_w : 5 < 2 ^ w := by calc 5 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  have hfc0_le : fc0.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  have hfc1_le : fc1.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  have hfc2_le : fc2.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  have hS_half : P.S < 2 ^ (w - 1) := by
    have : P.S ≤ P.R * P.S := Nat.le_mul_of_pos_left _ hR
    have : P.R * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hSmax_half : P.smax < 2 ^ (w - 1) := by
    have : P.smax ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hR_w : P.R < 2 ^ w := by rw [← hG6.R_eq]; exact hwm6_lt dvGR
  refine evalMemStmt_hIfZero_ex (by omega) (by decide) (dv200 h200) hwm6_lt trivial
    (emit_eV hG6.smax_eq) (by dsimp only [hExprCost] at hrem6 ⊢; omega)
    (fun h0 wm6a rem6a hfa hlt6a hr_b => ?_) (fun hne wm6a rem6a hfa hlt6a hr_b => ?_)
  · have hfc : fc3 = [] := by simp [fc3, bitFalseFCon, h0]
    have hops_e : ops3 = [] := by simp [ops3, hfc]
    refine ⟨wm6a, rem6a, evalMemStmt_nop,
      rem_sub1 hr_b (by dsimp only [hExprCost]; exact Nat.le_add_left_of_le (by decide)),
      (hfa dvS1OpsLen (by decide)).trans (by simp [hOL6, hfc, fc0, fc1, fc2]),
      le_of_eq ((hfa dvHeap (by decide)).trans hHp6).symm,
      by rw [(hfa dvHeap (by decide)).trans hHp6]; omega,
      by rw [hops_e]; exact symOpsMem_nil _ _ _ _, fun x hx _ _ _ => hfa x hx⟩
  · have hsm_pos : 0 < P.smax := by omega
    have hfc : fc3 = [bitFalseFCon P.smax (P.gOff + P.R * P.S * P.cs + 2) P.cs] := by
      simp [fc3, bitFalseFCon, hsm_pos]
    have hG6a : GridRegsOK tagOff P wm6a :=
      gridRegsOK_of_frame hG6 fun x hx => hfa x (dvG_ge32 hx)
    have hOP6a : wm6a dvS1OpsPtr = opsPtr := (hfa dvS1OpsPtr (by decide)).trans hOP6
    have hOL6a : wm6a dvS1OpsLen = opsLen + fc0.length + fc1.length + fc2.length :=
      (hfa dvS1OpsLen (by decide)).trans hOL6
    have hHp6a : wm6a dvHeap = hp3 := (hfa dvHeap (by decide)).trans hHp6
    have hcell : P.R * P.S * P.cs + 2 < P.size :=
      gridSize_mono_cell hR (by omega) (by omega)
    have hRS_w : P.R * P.S < 2 ^ w := hHalf_w _ (by
      have : P.R * P.S ≤ P.R * P.S * P.cs := Nat.le_mul_of_pos_right _ (by omega)
      omega)
    have hRSCs_w : P.R * P.S * P.cs < 2 ^ w := hHalf_w _ (by omega)
    have hRSCs2_w : P.R * P.S * P.cs + 2 < 2 ^ w := hHalf_w _ (by omega)
    have hAddr_w : P.gOff + (P.R * P.S * P.cs + 2) < 2 ^ w := hHalf_w _ (by omega)
    obtain ⟨w7, r7, e7, hr7, v7_ol, v7_hp, v7_0, v7_1, v7_2, v7_3, v7_4, v7_5, v7_6, v7_o0,
        v7_s0, fr7⟩ :=
      evalMemStmt_hPushOp1 hw hOps200 (by omega) (by omega) (by omega)
        (om := om) (rem := rem6a) hlt6a hOP6a hOL6a hHp6a
        (cE := eV dvGSmax) (tE := eAdd (eV dvGTagOff) (eC 1))
        (o0E := eAdd (eV dvGGOff) (eAdd (eMul (eMul (eV dvGR) (eV dvGS)) (eV dvGCs)) (eC 2)))
        (s0E := eV dvGCs) (by decide) (by decide) (by decide) (by decide)
        (dv200 h200) ⟨(dv200 h200), trivial⟩
        ⟨(dv200 h200), ⟨⟨⟨(dv200 h200), (dv200 h200)⟩,
          (dv200 h200)⟩, trivial⟩⟩ (dv200 h200)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvGSmax (by decide) (by decide)).trans hG6a.smax_eq)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          evalHExpr_add (emit_eV ((h' dvGTagOff (by decide)
          (by decide) (by dsimp only [dvGTagOff]; omega)).trans
              hG6a.tagOff_eq))
          (emit_eC (dvLt h200)) (by omega)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          evalHExpr_add (emit_eV ((h' dvGGOff (by decide)
          (by decide) (by dsimp only [dvGGOff]; omega) (by dsimp only [dvGGOff]; omega)).trans
              hG6a.gOff_eq)) (evalHExpr_add (evalHExpr_mul (evalHExpr_mul
          (emit_eV ((h' dvGR (by decide) (by decide) (by dsimp only [dvGR]; omega)
          (by dsimp only [dvGR]; omega)).trans
              hG6a.R_eq)) (emit_eV ((h' dvGS (by decide)
          (by decide) (by dsimp only [dvGS]; omega) (by dsimp only [dvGS]; omega)).trans
              hG6a.S_eq))
          hRS_w hS_half) (emit_eV ((h' dvGCs (by decide) (by decide)
          (by dsimp only [dvGCs]; omega) (by dsimp only [dvGCs]; omega)).trans
              hG6a.cs_eq))
          hRSCs_w hCsHalf) (evalHExpr_const h2_w) hRSCs2_w) hAddr_w⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvGCs (by decide) (by decide)
          (by dsimp only [dvGCs]; omega) (by dsimp only [dvGCs]; omega)).trans
              hG6a.cs_eq)⟩)
        (hHalf_w _ hSmax_half) (by omega) (by dsimp only [hExprCost] at hrem6 hr_b ⊢; omega)
    have hops_mem : SymOpsMem w7 (opsPtr + 7 * (opsLen + fc0.length + fc1.length + fc2.length))
        hp3 (w7 dvHeap) ops3 := by
      rw [v7_hp, show ops3 = [((bitFalseFCon P.smax (P.gOff + P.R * P.S * P.cs + 2)
        P.cs).shiftTag tagOff).toSymOp] by simp [ops3, hfc]]
      rintro ⟨k, hk⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      dsimp only [FCon.toSymOp, FCon.shiftTag, bitFalseFCon, SymOpMem]
      refine ⟨rfl, v7_0,
        by simpa using v7_1, v7_2, by simpa [Nat.add_comm] using v7_3, v7_4, by simpa using v7_5,
        v7_6.symm ▸ le_rfl, by rw [v7_6]; simp, fun ⟨j, hj⟩ => ?_⟩
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; rw [v7_6]; exact ⟨by simpa [add_assoc] using v7_o0, v7_s0⟩
    refine ⟨w7, r7, e7,
      rem_sub2 hr_b hr7 (by dsimp only [hExprCost]; linarith only []),
      by rw [hfc]; exact v7_ol,
      by rw [v7_hp]; omega, le_of_eq v7_hp, hops_mem, fun x hx hnot hdo hdh => ?_⟩
    exact (fr7 x hx hnot
      (by rw [hfc, List.length_singleton] at hdo; exact hdo.imp id (fun h => by omega))
      hdh).trans (hfa x hx)

private lemma baseFixed_fc0 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp0 : ℕ}
    (hR : 1 ≤ P.R) (hSizeW : P.gOff + P.size < 2 ^ (w - 1)) (hTagW : tagOff + 5 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 7) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 2 < 2 ^ w) (hOpsHalf : opsLen + 7 < 2 ^ (w - 1))
    {wm1 om : ℕ → ℕ} (hwm1_lt : ∀ x, wm1 x < 2 ^ w) (hG1 : GridRegsOK tagOff P wm1)
    (hOP1 : wm1 dvS1OpsPtr = opsPtr) (hOL1 : wm1 dvS1OpsLen = opsLen) (hHp1 : wm1 dvHeap = hp0)
    (hv1_t1 : wm1 dvTmp1 = if 0 < P.S then 1 else 0)
    {rem1 : ℕ} (hrem1 : pushOpHdrCost w + 700 ≤ rem1) :
    let fc0 := [bitTrueFCon (if 0 < P.S then 1 else 0) (P.gOff + 2) 0].filter
      fun C => decide (0 < C.count)
    let ops0 := fc0.map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm2 rem2,
      evalMemStmt w R A u Dc
        (hIfZero (eV dvTmp1) .nop
          (hPushOp1 (eV dvTmp1) (eV dvGTagOff) (eAdd (eV dvGGOff) (eC 2)) (eC 0)))
        wm1 om rem1 = some (wm2, om, rem2) ∧
      rem1 - (pushOpHdrCost w + 700) ≤ rem2 ∧ wm2 dvS1OpsLen = opsLen + fc0.length ∧
      hp0 ≤ wm2 dvHeap ∧ wm2 dvHeap ≤ hp0 + 2 ∧
      SymOpsMem wm2 (opsPtr + 7 * opsLen) hp0 (wm2 dvHeap) ops0 ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 * fc0.length ≤ x) →
        (x < hp0 ∨ hp0 + 2 ≤ x) → wm2 x = wm1 x) := by
  intro fc0 ops0
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  refine evalMemStmt_hIfZero_ex (e := eV dvTmp1) (om := om) (rem := rem1)
    (by omega) (by decide) (dv200 h200) hwm1_lt trivial
    (emit_eV hv1_t1)
    (by dsimp only [hExprCost] at hrem1 ⊢; omega)
    (fun h0 wm1a rem1a hfa hlt1a hr_b => ?_) (fun hne wm1a rem1a hfa hlt1a hr_b => ?_)
  · have hS0 : ¬ 0 < P.S := fun h => by rw [if_pos h] at h0; omega
    have hfc : fc0 = [] := by simp [fc0, bitTrueFCon, hS0]
    have hops_e : ops0 = [] := by simp [ops0, hfc]
    refine ⟨wm1a, rem1a, evalMemStmt_nop,
      rem_sub1 hr_b (by dsimp only [hExprCost]; exact Nat.le_add_left_of_le (by decide)),
      (hfa dvS1OpsLen (by decide)).trans (by simp [hOL1, hfc]),
      le_of_eq ((hfa dvHeap (by decide)).trans hHp1).symm,
      by rw [(hfa dvHeap (by decide)).trans hHp1]; omega,
      by rw [hops_e]; exact symOpsMem_nil _ _ _ _, fun x hx _ _ _ => hfa x hx⟩
  · have hSpos : 0 < P.S := by_contra fun h => hne (if_neg h)
    have hfc : fc0 = [bitTrueFCon 1 (P.gOff + 2) 0] := by simp [fc0, bitTrueFCon, hSpos]
    have hG1a : GridRegsOK tagOff P wm1a :=
      gridRegsOK_of_frame hG1 fun x hx => hfa x (dvG_ge32 hx)
    have hOP1a : wm1a dvS1OpsPtr = opsPtr := (hfa dvS1OpsPtr (by decide)).trans hOP1
    have hOL1a : wm1a dvS1OpsLen = opsLen := (hfa dvS1OpsLen (by decide)).trans hOL1
    have hHp1a : wm1a dvHeap = hp0 := (hfa dvHeap (by decide)).trans hHp1
    have ht1_1a : wm1a dvTmp1 = 1 := by rw [hfa dvTmp1 (by decide), hv1_t1, if_pos hSpos]
    have hcell : 0 * P.cs + 2 < P.size :=
      gridSize_mono_cell hR (lt_of_lt_of_le (Nat.mul_pos hR hSpos) (Nat.le_add_right _ _))
        (by omega)
    have hAddr_w : P.gOff + 2 < 2 ^ w := hHalf_w _ (by simp at hcell; omega)
    obtain ⟨w2, r2, e2, hr2, v2_ol, v2_hp, v2_0, v2_1, v2_2, v2_3, v2_4, v2_5, v2_6, v2_o0,
        v2_s0, fr2⟩ :=
      evalMemStmt_hPushOp1 hw hOps200 (by omega) (by omega) (by omega)
        (om := om) (rem := rem1a) hlt1a hOP1a hOL1a hHp1a
        (cE := eV dvTmp1) (tE := eV dvGTagOff) (o0E := eAdd (eV dvGGOff) (eC 2)) (s0E := eC 0)
        (by decide) (by decide) (by decide) (by decide) (dv200 h200)
        (dv200 h200) ⟨(dv200 h200), trivial⟩ trivial
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvTmp1 (by decide) (by decide)).trans ht1_1a)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvGTagOff (by decide) (by decide) (by dsimp only [dvGTagOff]; omega)).trans
                hG1a.tagOff_eq)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          evalHExpr_add (emit_eV ((h' dvGGOff (by decide)
          (by decide) (by dsimp only [dvGGOff]; omega) (by dsimp only [dvGGOff]; omega)).trans
              hG1a.gOff_eq)) (evalHExpr_const h2_w) hAddr_w⟩)
        (fun _ _ => ⟨trivial, evalHExpr_const (by omega)⟩)
        (by omega) (by omega) (by dsimp only [hExprCost] at *; omega)
    have hops_mem : SymOpsMem w2 (opsPtr + 7 * opsLen) hp0 (w2 dvHeap) ops0 := by
      rw [v2_hp, show ops0 = [((bitTrueFCon 1 (P.gOff + 2) 0).shiftTag tagOff).toSymOp] by
        simp [ops0, hfc]]
      rintro ⟨k, hk⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      dsimp only [FCon.toSymOp, FCon.shiftTag, bitTrueFCon, SymOpMem]
      refine ⟨rfl, v2_0, v2_1, v2_2, by simpa using v2_3, v2_4, by simpa using v2_5,
        v2_6.symm ▸ le_rfl,
        by rw [v2_6]; simp, fun ⟨j, hj⟩ => ?_⟩
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; rw [v2_6]; exact ⟨v2_o0, v2_s0⟩
    refine ⟨w2, r2, e2,
      rem_sub2 hr_b hr2 (by dsimp only [hExprCost]; linarith only []),
      by rw [hfc]; exact v2_ol,
      by rw [v2_hp]; omega, le_of_eq v2_hp, hops_mem, fun x hx hnot hdo hdh => ?_⟩
    exact (fr2 x hx hnot
      (by rw [hfc, List.length_singleton] at hdo; exact hdo.imp id (fun h => by omega))
      hdh).trans (hfa x hx)

private lemma baseFixed_fc1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp1 : ℕ}
    (hR : 1 ≤ P.R) (hSizeW : P.gOff + P.size < 2 ^ (w - 1)) (hTagW : tagOff + 5 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 7) ≤ hp1) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp1 + 2 < 2 ^ w) (hOpsHalf : opsLen + 7 < 2 ^ (w - 1))
    {wm3 om : ℕ → ℕ} (hwm3_lt : ∀ x, wm3 x < 2 ^ w) (hG3 : GridRegsOK tagOff P wm3)
    (hOP3 : wm3 dvS1OpsPtr = opsPtr)
    (hOL3 : wm3 dvS1OpsLen = opsLen +
      ([bitTrueFCon (if 0 < P.S then 1 else 0) (P.gOff + 2) 0].filter
        fun C => decide (0 < C.count)).length)
    (hHp3 : wm3 dvHeap = hp1) (hv3_t1 : wm3 dvTmp1 = P.S - 1)
    {rem3 : ℕ} (hrem3 : pushOpHdrCost w + 700 ≤ rem3) :
    let fc0 := [bitTrueFCon (if 0 < P.S then 1 else 0) (P.gOff + 2) 0].filter
      fun C => decide (0 < C.count)
    let fc1 := [bitFalseFCon (P.S - 1) (P.gOff + P.cs + 2) P.cs].filter
      fun C => decide (0 < C.count)
    let ops1 := fc1.map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm4 rem4,
      evalMemStmt w R A u Dc
        (hIfZero (eV dvTmp1) .nop
          (hPushOp1 (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 1))
            (eAdd (eV dvGGOff) (eAdd (eV dvGCs) (eC 2))) (eV dvGCs)))
        wm3 om rem3 = some (wm4, om, rem4) ∧
      rem3 - (pushOpHdrCost w + 700) ≤ rem4 ∧
      wm4 dvS1OpsLen = opsLen + fc0.length + fc1.length ∧
      hp1 ≤ wm4 dvHeap ∧ wm4 dvHeap ≤ hp1 + 2 ∧
      SymOpsMem wm4 (opsPtr + 7 * (opsLen + fc0.length)) hp1 (wm4 dvHeap) ops1 ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * (opsLen + fc0.length) ∨
          opsPtr + 7 * (opsLen + fc0.length) + 7 * fc1.length ≤ x) →
        (x < hp1 ∨ hp1 + 2 ≤ x) → wm4 x = wm3 x) := by
  intro fc0 fc1 ops1
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  refine evalMemStmt_hIfZero_ex (by omega) (by decide) (dv200 h200) hwm3_lt trivial
    (emit_eV hv3_t1) (by dsimp only [hExprCost] at *; omega)
    (fun h0 wm3a rem3a hfa hlt3a hr_b => ?_) (fun hne wm3a rem3a hfa hlt3a hr_b => ?_)
  · have hfc : fc1 = [] := by simp [fc1, bitFalseFCon]; omega
    have hops_e : ops1 = [] := by simp [ops1, hfc]
    refine ⟨wm3a, rem3a, evalMemStmt_nop,
      rem_sub1 hr_b (by dsimp only [hExprCost]; exact Nat.le_add_left_of_le (by decide)),
      (hfa dvS1OpsLen (by decide)).trans (by dsimp only [fc0]; rw [hOL3, hfc]; simp),
      le_of_eq ((hfa dvHeap (by decide)).trans hHp3).symm,
      by rw [(hfa dvHeap (by decide)).trans hHp3]; omega,
      by rw [hops_e]; exact symOpsMem_nil _ _ _ _, fun x hx _ _ _ => hfa x hx⟩
  · have hS2 : 2 ≤ P.S := by omega
    have hfc : fc1 = [bitFalseFCon (P.S - 1) (P.gOff + P.cs + 2) P.cs] := by
      simp [fc1, bitFalseFCon]; omega
    have hG3a : GridRegsOK tagOff P wm3a :=
      gridRegsOK_of_frame hG3 fun x hx => hfa x (dvG_ge32 hx)
    have hOP3a : wm3a dvS1OpsPtr = opsPtr := (hfa dvS1OpsPtr (by decide)).trans hOP3
    have hOL3a : wm3a dvS1OpsLen = opsLen + fc0.length := (hfa dvS1OpsLen (by decide)).trans hOL3
    have hHp3a : wm3a dvHeap = hp1 := (hfa dvHeap (by decide)).trans hHp3
    have ht1_3a : wm3a dvTmp1 = P.S - 1 := (hfa dvTmp1 (by decide)).trans hv3_t1
    have h1_lt : 1 < P.R * P.S + P.smax := by
      have : 2 ≤ P.R * P.S := le_trans hS2 (Nat.le_mul_of_pos_left _ hR)
      omega
    have hcell : 1 * P.cs + 2 < P.size := gridSize_mono_cell hR h1_lt (by omega)
    have hCs2_w : P.cs + 2 < 2 ^ w := hHalf_w _ (by simp at hcell; omega)
    have hAddr_w : P.gOff + (P.cs + 2) < 2 ^ w := hHalf_w _ (by simp at hcell; omega)
    have hfc0_le : fc0.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
    have hS_half : P.S < 2 ^ (w - 1) := by
      have : P.S ≤ (P.R * P.S + P.smax) * P.cs :=
        le_trans (Nat.le_mul_of_pos_left _ hR)
          (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega)))
      dsimp only [GridParams.size] at hSizeW; omega
    obtain ⟨w4, r4, e4, hr4, v4_ol, v4_hp, v4_0, v4_1, v4_2, v4_3, v4_4, v4_5, v4_6, v4_o0,
        v4_s0, fr4⟩ :=
      evalMemStmt_hPushOp1 hw hOps200 (by omega) hHpW (by omega)
        (om := om) (rem := rem3a) hlt3a hOP3a hOL3a hHp3a
        (cE := eV dvTmp1) (tE := eAdd (eV dvGTagOff) (eC 1))
        (o0E := eAdd (eV dvGGOff) (eAdd (eV dvGCs) (eC 2))) (s0E :=
          eV dvGCs) (by decide) (by decide) (by decide) (by decide)
        (dv200 h200) ⟨(dv200 h200), trivial⟩
        ⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩ (dv200 h200)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvTmp1 (by decide) (by decide)).trans ht1_3a)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          evalHExpr_add (emit_eV ((h' dvGTagOff (by decide)
          (by decide) (by dsimp only [dvGTagOff]; omega)).trans
              hG3a.tagOff_eq))
          (evalHExpr_const h1_w) (by omega)⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          evalHExpr_add (emit_eV ((h' dvGGOff (by decide)
          (by decide) (by dsimp only [dvGGOff]; omega) (by dsimp only [dvGGOff]; omega)).trans
              hG3a.gOff_eq)) (evalHExpr_add (emit_eV ((h' dvGCs (by decide) (by decide)
          (by dsimp only [dvGCs]; omega) (by dsimp only [dvGCs]; omega)).trans
              hG3a.cs_eq))
          (evalHExpr_const h2_w) hCs2_w) hAddr_w⟩)
        (fun w' h' => ⟨by repeat first | exact trivial | constructor,
          emit_eV ((h' dvGCs (by decide) (by decide)
          (by dsimp only [dvGCs]; omega) (by dsimp only [dvGCs]; omega)).trans
              hG3a.cs_eq)⟩)
        (hHalf_w _ (by omega)) (by omega) (by dsimp only [hExprCost] at *; omega)
    have hops_mem : SymOpsMem w4 (opsPtr + 7 * (opsLen + fc0.length)) hp1 (w4 dvHeap)
        ops1 := by
      rw [v4_hp, show ops1 = [((bitFalseFCon (P.S - 1) (P.gOff + P.cs + 2) P.cs).shiftTag
        tagOff).toSymOp] by simp [ops1, hfc]]
      rintro ⟨k, hk⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      dsimp only [FCon.toSymOp, FCon.shiftTag, bitFalseFCon, SymOpMem]
      refine ⟨rfl, v4_0, by simpa using v4_1, v4_2, by simpa [Nat.add_comm] using v4_3,
        v4_4, by simpa using v4_5,
        v4_6.symm ▸ le_rfl, by rw [v4_6]; simp, fun ⟨j, hj⟩ => ?_⟩
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; rw [v4_6]; exact ⟨v4_o0, by simpa [add_assoc] using v4_s0⟩
    refine ⟨w4, r4, e4,
      rem_sub2 hr_b hr4 (by dsimp only [hExprCost]; linarith only []),
      by rw [hfc]; exact v4_ol,
      by rw [v4_hp]; omega, le_of_eq v4_hp, hops_mem, fun x hx hnot hdo hdh => ?_⟩
    exact (fr4 x hx hnot
      (by rw [hfc, List.length_singleton] at hdo; exact hdo.imp id (fun h => by omega))
      hdh).trans (hfa x hx)

private lemma baseFixed_hops {wm2 wm4 wm6 wm7 wm8 : ℕ → ℕ}
    {opsPtr opsLen hp0 hp1 hp2 hp3 hp4 : ℕ} {ops0 ops1 ops2 ops3 opsT : List SymOp}
    (hOps200 : 200 ≤ opsPtr) (hOpsDisj : opsPtr + 7 * (opsLen + 7) ≤ hp0)
    (hl0 : ops0.length ≤ 1) (hl1 : ops1.length ≤ 1) (hl2 : ops2.length ≤ 1) (hl3 : ops3.length ≤ 1)
    (hh1 : hp0 ≤ hp1 ∧ hp1 ≤ hp0 + 2) (hh2 : hp1 ≤ hp2 ∧ hp2 ≤ hp1 + 2)
    (hh3 : hp2 ≤ hp3 ∧ hp3 ≤ hp2 + 4) (hh4 : hp3 ≤ hp4 ∧ hp4 ≤ hp3 + 2)
    (h4e : hp4 ≤ wm8 dvHeap)
    (h2 : SymOpsMem wm2 (opsPtr + 7 * opsLen) hp0 hp1 ops0)
    (h4 : SymOpsMem wm4 (opsPtr + 7 * (opsLen + ops0.length)) hp1 hp2 ops1)
    (h6 : SymOpsMem wm6 (opsPtr + 7 * (opsLen + ops0.length + ops1.length)) hp2 hp3 ops2)
    (h7 : SymOpsMem wm7 (opsPtr + 7 * (opsLen + ops0.length + ops1.length + ops2.length))
      hp3 hp4 ops3)
    (h8 : SymOpsMem wm8
      (opsPtr + 7 * (opsLen + (ops0.length + ops1.length + ops2.length + ops3.length)))
      hp4 (wm8 dvHeap) opsT)
    (hk34 : ∀ x, 200 ≤ x → (x < opsPtr + 7 * (opsLen + ops0.length) ∨
      opsPtr + 7 * (opsLen + ops0.length + ops1.length) ≤ x) → (x < hp1 ∨ hp1 + 2 ≤ x) →
      wm4 x = wm2 x)
    (hk56 : ∀ x, 200 ≤ x → (x < opsPtr + 7 * (opsLen + ops0.length + ops1.length) ∨
      opsPtr + 7 * (opsLen + ops0.length + ops1.length + ops2.length) ≤ x) →
      (x < hp2 ∨ hp2 + 4 ≤ x) → wm6 x = wm4 x)
    (hk7 : ∀ x, 200 ≤ x → (x < opsPtr + 7 * (opsLen + ops0.length + ops1.length + ops2.length) ∨
      opsPtr + 7 * (opsLen + ops0.length + ops1.length + ops2.length) + 7 * ops3.length ≤ x) →
      (x < hp3 ∨ hp3 + 2 ≤ x) → wm7 x = wm6 x)
    (hk78 : ∀ x, 200 ≤ x →
      (x < opsPtr + 7 * (opsLen + (ops0.length + ops1.length + ops2.length + ops3.length)) ∨
        opsPtr + 7 * (opsLen + (ops0.length + ops1.length + ops2.length + ops3.length)) + 21 ≤ x) →
      (x < hp4 ∨ hp4 + 14 ≤ x) → wm8 x = wm7 x) :
    SymOpsMem wm8 (opsPtr + 7 * opsLen) hp0 (wm8 dvHeap)
      (((ops0 ++ ops1) ++ ops2 ++ ops3) ++ opsT) := by
  have f0 : SymOpsMem wm8 (opsPtr + 7 * opsLen) hp0 hp1 ops0 :=
    symOpsMem_frame h2
      (fun x _ _ => (hk78 x (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans
        ((hk7 x (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans
          ((hk56 x (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans
            (hk34 x (by omega) (Or.inl (by omega)) (Or.inl (by omega))))))
      (fun x _ _ => (hk78 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans
        ((hk7 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans
          ((hk56 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans
            (hk34 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))))))
  have f1 : SymOpsMem wm8 (opsPtr + 7 * opsLen + 7 * ops0.length) hp1 hp2 ops1 := by
    rw [show opsPtr + 7 * opsLen + 7 * ops0.length = opsPtr + 7 * (opsLen + ops0.length) by omega]
    exact symOpsMem_frame h4
      (fun x _ _ => (hk78 x (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans
        ((hk7 x (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans
          (hk56 x (by omega) (Or.inl (by omega)) (Or.inl (by omega)))))
      (fun x _ _ => (hk78 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans
        ((hk7 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans
          (hk56 x (by omega) (Or.inr (by omega)) (Or.inl (by omega)))))
  have f2 : SymOpsMem wm8 (opsPtr + 7 * opsLen + 7 * (ops0 ++ ops1).length) hp2 hp3 ops2 := by
    rw [List.length_append, show opsPtr + 7 * opsLen + 7 * (ops0.length + ops1.length) =
      opsPtr + 7 * (opsLen + ops0.length + ops1.length) by omega]
    exact symOpsMem_frame h6
      (fun x _ _ => (hk78 x (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans
        (hk7 x (by omega) (Or.inl (by omega)) (Or.inl (by omega))))
      (fun x _ _ => (hk78 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans
        (hk7 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))))
  have f3 : SymOpsMem wm8
      (opsPtr + 7 * opsLen + 7 * ((ops0 ++ ops1) ++ ops2).length) hp3 hp4 ops3 := by
    simp only [List.length_append]
    rw [show opsPtr + 7 * opsLen + 7 * (ops0.length + ops1.length + ops2.length) =
      opsPtr + 7 * (opsLen + ops0.length + ops1.length + ops2.length) by omega]
    exact symOpsMem_frame h7
      (fun x _ _ => hk78 x (by omega) (Or.inl (by omega)) (Or.inl (by omega)))
      (fun x _ _ => hk78 x (by omega) (Or.inr (by omega)) (Or.inl (by omega)))
  have h01 := symOpsMem_append f0 f1 hh1.1 hh2.1
  have h012 := symOpsMem_append h01 f2 (le_trans hh1.1 hh2.1) hh3.1
  have h0123 := symOpsMem_append h012 f3 (by omega) hh4.1
  refine symOpsMem_append h0123 ?_ (by omega) h4e
  simp only [List.length_append]
  rwa [show opsPtr + 7 * opsLen + 7 * (ops0.length + ops1.length + ops2.length + ops3.length) =
    opsPtr + 7 * (opsLen + (ops0.length + ops1.length + ops2.length + ops3.length)) by omega]

private lemma baseFixed_head {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp0 : ℕ}
    (hR : 1 ≤ P.R) (hCsHalf : P.cs < 2 ^ (w - 1)) (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (hTagW : tagOff + 5 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 7) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 24 < 2 ^ w) (hOpsHalf : opsLen + 7 < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hG : GridRegsOK tagOff P wm)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : 4 * pushOpHdrCost w + 500 * w + 5000 ≤ rem) :
    let fc0 := [bitTrueFCon (if 0 < P.S then 1 else 0) (P.gOff + 2) 0].filter
      fun C => decide (0 < C.count)
    let fc1 := [bitFalseFCon (P.S - 1) (P.gOff + P.cs + 2) P.cs].filter
      fun C => decide (0 < C.count)
    let fc2 := [bitsEq2FCon ((P.R - 1) * P.S) (P.gOff + 2) P.cs
      (P.gOff + P.S * P.cs + 2) P.cs].filter fun C => decide (0 < C.count)
    let fc3 := [bitFalseFCon P.smax (P.gOff + P.R * P.S * P.cs + 2) P.cs].filter
      fun C => decide (0 < C.count)
    let ops0 := fc0.map fun C => (C.shiftTag tagOff).toSymOp
    let ops1 := fc1.map fun C => (C.shiftTag tagOff).toSymOp
    let ops2 := fc2.map fun C => (C.shiftTag tagOff).toSymOp
    let ops3 := fc3.map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm7 rem7,
      (∀ (sTail : MemStmt) (wF : ℕ → ℕ) (rF : ℕ),
        evalMemStmt w R A u Dc sTail wm7 om rem7 = some (wF, om, rF) →
        evalMemStmt w R A u Dc
          (.seq (hAssign dvTmp1 (eUlt (eC 0) (eV dvGS)))
            (.seq (hIfZero (eV dvTmp1) .nop
              (hPushOp1 (eV dvTmp1) (eV dvGTagOff) (eAdd (eV dvGGOff) (eC 2)) (eC 0)))
            (.seq (hIfZero (eV dvGS) (hAssign dvTmp1 (eC 0))
              (hAssign dvTmp1 (eSub (eV dvGS) (eC 1))))
            (.seq (hIfZero (eV dvTmp1) .nop
              (hPushOp1 (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 1))
                (eAdd (eV dvGGOff) (eAdd (eV dvGCs) (eC 2))) (eV dvGCs)))
            (.seq (hAssign dvTmp1 (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)))
            (.seq (hIfZero (eV dvTmp1) .nop
              (hPushOp2 (eV dvTmp1) (eAdd (eV dvGTagOff) (eC 2))
                (eAdd (eV dvGGOff) (eC 2)) (eV dvGCs)
                (eAdd (eV dvGGOff) (eAdd (eMul (eV dvGS) (eV dvGCs)) (eC 2))) (eV dvGCs)))
            (.seq (hIfZero (eV dvGSmax) .nop
              (hPushOp1 (eV dvGSmax) (eAdd (eV dvGTagOff) (eC 1))
                (eAdd (eV dvGGOff) (eAdd (eMul (eMul (eV dvGR) (eV dvGS)) (eV dvGCs)) (eC 2)))
                (eV dvGCs))) sTail))))))) wm om rem = some (wF, om, rF)) ∧
      rem - (4 * pushOpHdrCost w + 500 * w + 5000) ≤ rem7 ∧
      (∀ x, wm7 x < 2 ^ w) ∧ GridRegsOK tagOff P wm7 ∧ wm7 dvS1OpsPtr = opsPtr ∧
      wm7 dvS1OpsLen = opsLen + fc0.length + fc1.length + fc2.length + fc3.length ∧
      hp0 ≤ wm7 dvHeap ∧ wm7 dvHeap ≤ hp0 + 10 ∧
      SymOpsMem wm7 (opsPtr + 7 * opsLen) hp0 (wm7 dvHeap) ((ops0 ++ ops1) ++ ops2 ++ ops3) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨
          opsPtr + 7 * (opsLen + (fc0.length + fc1.length + fc2.length + fc3.length)) ≤ x) →
        (x < hp0 ∨ hp0 + 10 ≤ x) → wm7 x = wm x) := by
  intro fc0_t fc1_t fc2_t fc3_t ops0_t ops1_t ops2_t ops3_t
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h5_w : 5 < 2 ^ w := by calc 5 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  have hS_half : P.S < 2 ^ (w - 1) := by
    have : P.S ≤ P.R * P.S := Nat.le_mul_of_pos_left _ hR
    have : P.R * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hSmax_half : P.smax < 2 ^ (w - 1) := by
    have : P.smax ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hR_w : P.R < 2 ^ w := by rw [← hG.R_eq]; exact hwm dvGR
  have he1 : evalHExpr w R A Dc wm (eUlt (eC 0) (eV dvGS)) =
      some (if 0 < P.S then 1 else 0) :=
    hExpr_ult_eq (emit_eC (by omega)) (emit_eV hG.S_eq)
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_t1, hfr1⟩ :=
    evalMemStmt_hAssign (dst := dvTmp1) (e := eUlt (eC 0) (eV dvGS))
      (om := om) (rem := rem) (by omega) (by decide) ⟨trivial, (dv200 h200)⟩ hwm
      (by repeat first | exact trivial | constructor) he1
      (by dsimp only [hExprCost] at hrem ⊢; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hG1 : GridRegsOK tagOff P wm1 :=
    gridRegsOK_of_frame hG fun x hx => hfr1 x (dvG_ge32 hx) (dvG_ne hx)
  have hOP1 : wm1 dvS1OpsPtr = opsPtr := (hfr1 dvS1OpsPtr (by decide) (by decide)).trans hOP
  have hOL1 : wm1 dvS1OpsLen = opsLen := (hfr1 dvS1OpsLen (by decide) (by decide)).trans hOL
  have hHp1 : wm1 dvHeap = hp0 := (hfr1 dvHeap (by decide) (by decide)).trans hHp
  let fc0 := [bitTrueFCon (if 0 < P.S then 1 else 0) (P.gOff + 2) 0].filter
    fun C => decide (0 < C.count)
  let ops0 := fc0.map fun C => (C.shiftTag tagOff).toSymOp
  have hfc0_le : fc0.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  obtain ⟨wm2, rem2, hev2, hrem2, hv2_ol, hv2_hp_lo, hv2_hp_hi, hops2, hfr2⟩ :=
    baseFixed_fc0 (R := R) (A := A) (u := u) (Dc := Dc) hw P hR hSizeW hTagW
      hOpsDisj hOps200 (by omega) hOpsHalf (om := om) (rem1 := rem1)
      hwm1_lt hG1 hOP1 hOL1 hHp1 hv1_t1
      (rem_step_ok hrem hrem1
        (by
          dsimp only [hExprCost]
          linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w]))
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  let hp1 := wm2 dvHeap
  have hkeep12 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + fc0.length) ≤ x) →
      (x < hp0 ∨ hp0 + 2 ≤ x) → wm2 x = wm x := fun x hx hnot hdo hdh =>
    (hfr2 x hx (fun h => hnot (mem_sub_all h))
      (hdo.imp id (fun h => by dsimp only [fc0] at h ⊢; omega)) hdh).trans
      (hfr1 x hx (fun h => hnot (by simp [h])))
  have hG2 : GridRegsOK tagOff P wm2 :=
    gridRegsOK_of_frame hG fun x hx => hkeep12 x (dvG_ge32 hx)
      (dvG_not_mem hx) (Or.inl (by have := dvG_lt200 hx; omega))
        (Or.inl (by have := dvG_lt200 hx; omega))
  have hOP2 : wm2 dvS1OpsPtr = opsPtr :=
    (hkeep12 dvS1OpsPtr (by decide) (by decide) (by dsimp only [dvS1OpsPtr]; omega)
      (by dsimp only [dvS1OpsPtr]; omega)).trans hOP
  obtain ⟨wm3, rem3, hev3, hrem3, hv3_t1, hfr3⟩ : ∃ wm3 rem3,
      evalMemStmt w R A u Dc
        (hIfZero (eV dvGS) (hAssign dvTmp1 (eC 0)) (hAssign dvTmp1 (eSub (eV dvGS) (eC 1))))
        wm2 om rem2 = some (wm3, om, rem3) ∧
      rem2 - 250 ≤ rem3 ∧ wm3 dvTmp1 = P.S - 1 ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm3 x = wm2 x) := by
    refine evalMemStmt_hIfZero_ex (by omega) (by decide) (dv200 h200) hwm2_lt trivial
      (emit_eV hG2.S_eq) (by dsimp only [hExprCost] at *; omega)
      (fun h0 wm2a rem2a hfa hlt2a hr_b => ?_) (fun hne wm2a rem2a hfa hlt2a hr_b => ?_)
    · obtain ⟨w3, r3, e3, hr3, v3, fr3⟩ :=
        evalMemStmt_hAssign (dst := dvTmp1) (e := eC 0) (om := om) (rem := rem2a)
          (by omega) (by decide) trivial hlt2a trivial (emit_eC (Nat.two_pow_pos w))
          (by dsimp only [hExprCost] at *; omega)
      exact ⟨w3, r3, e3,
        rem_sub2 hr_b hr3 (by dsimp only [hExprCost]; decide), v3.trans (by omega),
        fun x hx hne' => (fr3 x hx hne').trans (hfa x hx)⟩
    · have hG2a : GridRegsOK tagOff P wm2a :=
        gridRegsOK_of_frame hG2 fun x hx => hfa x (dvG_ge32 hx)
      obtain ⟨w3, r3, e3, hr3, v3, fr3⟩ :=
        evalMemStmt_hAssign (dst := dvTmp1) (e := eSub (eV dvGS) (eC 1)) (om := om) (rem := rem2a)
          (by omega) (by decide) ⟨(dv200 h200), trivial⟩ hlt2a
          ⟨trivial, trivial⟩ (hExpr_sub_eq (emit_eV hG2a.S_eq)
            (evalHExpr_const h1_w) (by omega) (hHalf_w _ hS_half))
          (by dsimp only [hExprCost] at *; omega)
      exact ⟨w3, r3, e3,
        rem_sub2 hr_b hr3 (by dsimp only [hExprCost]; decide), v3,
        fun x hx hne' => (fr3 x hx hne').trans (hfa x hx)⟩
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3
    hwm2_lt).2
  have hG3 : GridRegsOK tagOff P wm3 :=
    gridRegsOK_of_frame hG2 fun x hx => hfr3 x (dvG_ge32 hx) (dvG_ne hx)
  have hOP3 : wm3 dvS1OpsPtr = opsPtr := (hfr3 dvS1OpsPtr (by decide) (by decide)).trans hOP2
  have hOL3 : wm3 dvS1OpsLen = opsLen + fc0.length :=
    (hfr3 dvS1OpsLen (by decide) (by decide)).trans hv2_ol
  have hHp3 : wm3 dvHeap = hp1 := (hfr3 dvHeap (by decide) (by decide)).trans rfl
  let fc1 := [bitFalseFCon (P.S - 1) (P.gOff + P.cs + 2) P.cs].filter
    fun C => decide (0 < C.count)
  let ops1 := fc1.map fun C => (C.shiftTag tagOff).toSymOp
  have hfc1_le : fc1.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  obtain ⟨wm4, rem4, hev4, hrem4, hv4_ol, hv4_hp_lo, hv4_hp_hi, hops4, hfr4⟩ :=
    baseFixed_fc1 (R := R) (A := A) (u := u) (Dc := Dc) hw P hR hSizeW hTagW
      (by omega) hOps200 (by omega) hOpsHalf (om := om) (rem3 := rem3)
      hwm3_lt hG3 hOP3 hOL3 hHp3 hv3_t1
      (rem_step_ok hrem (rem_sub3 hrem1 hrem2 hrem3 (le_refl _))
        (by
          dsimp only [hExprCost]
          linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w]))
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem3 _ wm3 om wm4 om rem4 hev4
    hwm3_lt).2
  let hp2 := wm4 dvHeap
  have hkeep34 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * (opsLen + fc0.length) ∨
        opsPtr + 7 * (opsLen + fc0.length + fc1.length) ≤ x) →
      (x < hp1 ∨ hp1 + 2 ≤ x) → wm4 x = wm2 x := fun x hx hnot hdo hdh =>
    (hfr4 x hx (fun h => hnot (mem_sub_all h))
      (hdo.imp id (fun h => by dsimp only [fc0, fc1] at h ⊢; omega)) hdh).trans
      (hfr3 x hx (fun h => hnot (by simp [h])))
  have hG4 : GridRegsOK tagOff P wm4 :=
    gridRegsOK_of_frame hG2 fun x hx => hkeep34 x (dvG_ge32 hx)
      (dvG_not_mem hx) (Or.inl (by have := dvG_lt200 hx; omega))
        (Or.inl (by have := dvG_lt200 hx; omega))
  have hOP4 : wm4 dvS1OpsPtr = opsPtr :=
    (hkeep34 dvS1OpsPtr (by decide) (by decide) (by dsimp only [dvS1OpsPtr]; omega)
      (by dsimp only [dvS1OpsPtr]; omega)).trans hOP2
  have hRS_w : (P.R - 1) * P.S < 2 ^ w := by
    by_cases hs0 : P.S = 0
    · simp [hs0]
    · have h1 : (P.R - 1) * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
        le_trans (Nat.mul_le_mul_right _ (by omega)) (le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_right _ (by omega)))
      exact hHalf_w _ (by dsimp only [GridParams.size] at hSizeW; omega)
  have he5 : evalHExpr w R A Dc wm4 (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) =
      some ((P.R - 1) * P.S) :=
    evalHExpr_mul (hExpr_sub_eq (emit_eV hG4.R_eq) (evalHExpr_const h1_w) hR hR_w)
      (emit_eV hG4.S_eq) hRS_w hS_half
  obtain ⟨wm5, rem5, hev5, hrem5, hv5_t1, hfr5⟩ :=
    evalMemStmt_hAssign (dst := dvTmp1) (e := eMul (eSub (eV dvGR) (eC 1)) (eV dvGS))
      (om := om) (rem := rem4) (by omega) (by decide)
      ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩ hwm4_lt
      (by repeat first | exact trivial | constructor) he5
      (rem_step_ok hrem (rem_sub2 (rem_sub3 hrem1 hrem2 hrem3 (le_refl _)) hrem4 (le_refl _))
        (by
          dsimp only [hExprCost]
          linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w]))
  have hwm5_lt := (evalMemStmt_props w R A u Dc (by omega) rem4 _ wm4 om wm5 om rem5 hev5
    hwm4_lt).2
  have hG5 : GridRegsOK tagOff P wm5 :=
    gridRegsOK_of_frame hG4 fun x hx => hfr5 x (dvG_ge32 hx) (dvG_ne hx)
  have hOP5 : wm5 dvS1OpsPtr = opsPtr := (hfr5 dvS1OpsPtr (by decide) (by decide)).trans hOP4
  have hOL5 : wm5 dvS1OpsLen = opsLen + fc0.length + fc1.length :=
    (hfr5 dvS1OpsLen (by decide) (by decide)).trans hv4_ol
  have hHp5 : wm5 dvHeap = hp2 := (hfr5 dvHeap (by decide) (by decide)).trans rfl
  let fc2 := [bitsEq2FCon ((P.R - 1) * P.S) (P.gOff + 2) P.cs
    (P.gOff + P.S * P.cs + 2) P.cs].filter fun C => decide (0 < C.count)
  let ops2 := fc2.map fun C => (C.shiftTag tagOff).toSymOp
  have hfc2_le : fc2.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  obtain ⟨wm6, rem6, hev6, hrem6, hv6_ol, hv6_hp_lo, hv6_hp_hi, hops6, hfr6⟩ :=
    baseFixed_fc2 hw P hR hCsHalf hSizeW hTagW (by omega) hOps200 (by omega) hOpsHalf
      (om := om) (rem5 := rem5) hwm5_lt hG5 hOP5 hOL5 hHp5 hv5_t1
      (rem_step_ok hrem
        (rem_sub3 (rem_sub3 hrem1 hrem2 hrem3 (le_refl _)) hrem4 hrem5 (le_refl _))
        (by
          dsimp only [hExprCost]
          linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w]))
  have hwm6_lt := (evalMemStmt_props w R A u Dc (by omega) rem5 _ wm5 om wm6 om rem6 hev6
    hwm5_lt).2
  let hp3 := wm6 dvHeap
  have hkeep56 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * (opsLen + fc0.length + fc1.length) ∨
        opsPtr + 7 * (opsLen + fc0.length + fc1.length + fc2.length) ≤ x) →
      (x < hp2 ∨ hp2 + 4 ≤ x) → wm6 x = wm4 x := fun x hx hnot hdo hdh =>
    (hfr6 x hx (fun h => hnot (mem_sub_all h))
      (hdo.imp id (fun h => by dsimp only [fc0, fc1, fc2] at h ⊢; omega)) hdh).trans
      (hfr5 x hx (fun h => hnot (by simp [h])))
  have hG6 : GridRegsOK tagOff P wm6 :=
    gridRegsOK_of_frame hG4 fun x hx => hkeep56 x (dvG_ge32 hx)
      (dvG_not_mem hx) (Or.inl (by have := dvG_lt200 hx; omega))
        (Or.inl (by have := dvG_lt200 hx; omega))
  have hOP6 : wm6 dvS1OpsPtr = opsPtr :=
    (hkeep56 dvS1OpsPtr (by decide) (by decide) (by dsimp only [dvS1OpsPtr]; omega)
      (by dsimp only [dvS1OpsPtr]; omega)).trans hOP4
  have hOL6 : wm6 dvS1OpsLen = opsLen + fc0.length + fc1.length + fc2.length := hv6_ol
  have hHp6 : wm6 dvHeap = hp3 := rfl
  let fc3 := [bitFalseFCon P.smax (P.gOff + P.R * P.S * P.cs + 2) P.cs].filter
    fun C => decide (0 < C.count)
  let ops3 := fc3.map fun C => (C.shiftTag tagOff).toSymOp
  have hfc3_le : fc3.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  obtain ⟨wm7, rem7, hev7, hrem7, hv7_ol, hv7_hp_lo, hv7_hp_hi, hops7, hfr7⟩ :=
    baseFixed_fc3 hw P hR hCsHalf hSizeW hTagW (by omega) hOps200 (by omega) hOpsHalf
      (om := om) (rem6 := rem6) hwm6_lt hG6 hOP6 hOL6 hHp6
      (rem_step_ok hrem
        (rem_sub2 (rem_sub3 (rem_sub3 hrem1 hrem2 hrem3 (le_refl _)) hrem4 hrem5 (le_refl _))
          hrem6 (le_refl _))
        (by
          dsimp only [hExprCost]
          linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w]))
  have hwm7_lt := (evalMemStmt_props w R A u Dc (by omega) rem6 _ wm6 om wm7 om rem7 hev7
    hwm6_lt).2
  let hp4 := wm7 dvHeap
  let headLen := fc0.length + fc1.length + fc2.length + fc3.length
  have hhp1_d : hp0 ≤ hp1 ∧ hp1 ≤ hp0 + 2 := ⟨hv2_hp_lo, hv2_hp_hi⟩
  have hhp2_d : hp1 ≤ hp2 ∧ hp2 ≤ hp1 + 2 := ⟨hv4_hp_lo, hv4_hp_hi⟩
  have hhp3_d : hp2 ≤ hp3 ∧ hp3 ≤ hp2 + 4 := ⟨hv6_hp_lo, hv6_hp_hi⟩
  have hhp4_d : hp3 ≤ hp4 ∧ hp4 ≤ hp3 + 2 := ⟨hv7_hp_lo, hv7_hp_hi⟩
  have hkeep67 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + headLen) ≤ x) →
      (x < hp0 ∨ hp0 + 10 ≤ x) → wm7 x = wm x := fun x hx hnot hdo hdh =>
    (hfr7 x hx (fun h => hnot (mem_sub_all h)) (by
      dsimp only [headLen, fc0, fc1, fc2, fc3] at hdo ⊢; omega)
      (by omega)).trans ((hkeep56 x hx hnot (by dsimp only [headLen] at hdo; omega) (by
        omega)).trans
      ((hkeep34 x hx hnot (by dsimp only [headLen] at hdo; omega) (by omega)).trans
        (hkeep12 x hx hnot (by dsimp only [headLen] at hdo; omega) (by omega))))
  have hG7 : GridRegsOK tagOff P wm7 :=
    gridRegsOK_of_frame hG fun x hx => hkeep67 x (dvG_ge32 hx)
      (dvG_not_mem hx) (Or.inl (by have := dvG_lt200 hx; omega))
        (Or.inl (by have := dvG_lt200 hx; omega))
  have hOP7 : wm7 dvS1OpsPtr = opsPtr :=
    (hkeep67 dvS1OpsPtr (by decide) (by decide) (by dsimp only [dvS1OpsPtr]; omega)
      (by dsimp only [dvS1OpsPtr]; omega)).trans hOP
  have ho0_l : ops0.length = fc0.length := by simp [ops0]
  have ho1_l : ops1.length = fc1.length := by simp [ops1]
  have ho2_l : ops2.length = fc2.length := by simp [ops2]
  have ho3_l : ops3.length = fc3.length := by simp [ops3]
  have hnil : SymOpsMem wm7
      (opsPtr + 7 * (opsLen + (ops0.length + ops1.length + ops2.length + ops3.length)))
      hp4 (wm7 dvHeap) [] := symOpsMem_nil _ _ _ _
  have hops0123 := baseFixed_hops (ops0 := ops0) (ops1 := ops1) (ops2 := ops2) (ops3 := ops3)
    hOps200 hOpsDisj (by omega) (by omega) (by omega) (by omega)
    hhp1_d hhp2_d hhp3_d hhp4_d le_rfl hops2
    (by rwa [ho0_l]) (by rwa [ho0_l, ho1_l]) (by rwa [ho0_l, ho1_l, ho2_l]) hnil
    (fun x hx ho hh => hkeep34 x (by omega) (not_mem_of_200 (by decide) hx)
      (by rwa [← ho0_l, ← ho1_l]) hh)
    (fun x hx ho hh => hkeep56 x (by omega) (not_mem_of_200 (by decide) hx)
      (by rwa [← ho0_l, ← ho1_l, ← ho2_l]) hh)
    (fun x hx ho hh => hfr7 x (by omega) (not_mem_of_200 (by decide) hx)
      (by rw [ho0_l, ho1_l, ho2_l, ho3_l] at ho
          dsimp only [fc0, fc1, fc2, fc3] at ho; omega) hh)
    (fun _ _ _ _ => rfl)
  simp only [List.append_nil] at hops0123
  refine ⟨wm7, rem7, fun sTail wF rF hs =>
      hMemStmt_seq_eq (by omega) hwm hev1 (hMemStmt_seq_eq (by omega) hwm1_lt hev2
        (hMemStmt_seq_eq (by omega) hwm2_lt hev3 (hMemStmt_seq_eq (by omega) hwm3_lt hev4
          (hMemStmt_seq_eq (by omega) hwm4_lt hev5 (hMemStmt_seq_eq (by omega) hwm5_lt hev6
            (hMemStmt_seq_eq (by omega) hwm6_lt hev7 hs)))))),
    rem_sub3 (rem_sub3 (rem_sub3 hrem1 hrem2 hrem3 (le_refl _)) hrem4 hrem5 (le_refl _))
      hrem6 hrem7 (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]),
    hwm7_lt, hG7, hOP7, hv7_ol, by omega, by omega, hops0123, hkeep67⟩

lemma evalMemStmt_hS1EmitGridBaseFixed {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp0 : ℕ}
    (hR : 1 ≤ P.R) (hCsHalf : P.cs < 2 ^ (w - 1)) (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (hSrcW : P.srcOff < 2 ^ (w - 1)) (hSrcLenW : P.srcLen < 2 ^ (w - 1))
    (hTagW : tagOff + 5 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 7) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 24 < 2 ^ w) (hOpsHalf : opsLen + 7 < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hG : GridRegsOK tagOff P wm)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : s1EmitGridBaseCost w ≤ rem) :
    let baseFc :=
      ([ bitTrueFCon (if 0 < P.S then 1 else 0) (P.gOff + 2) 0,
         bitFalseFCon (P.S - 1) (P.gOff + P.cs + 2) P.cs,
         bitsEq2FCon ((P.R - 1) * P.S) (P.gOff + 2) P.cs (P.gOff + P.S * P.cs + 2) P.cs,
         bitFalseFCon P.smax (P.gOff + P.R * P.S * P.cs + 2) P.cs,
         srcPrefixFCon P, srcMarkFCon P, srcTailFCon P ].filter fun C => decide (0 < C.count))
    let ops := baseFc.map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1EmitGridBaseFixed wm om rem = some (wm', om, rem') ∧
      rem - s1EmitGridBaseCost w ≤ rem' ∧
      ops.length ≤ 7 ∧
      wm' dvS1OpsLen = opsLen + ops.length ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + 24 ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (wm' dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 49 ≤ x) →
        (x < hp0 ∨ hp0 + 24 ≤ x) → wm' x = wm x) := by
  intro baseFc ops
  let fc0 := [bitTrueFCon (if 0 < P.S then 1 else 0) (P.gOff + 2) 0].filter
    fun C => decide (0 < C.count)
  let fc1 := [bitFalseFCon (P.S - 1) (P.gOff + P.cs + 2) P.cs].filter
    fun C => decide (0 < C.count)
  let fc2 := [bitsEq2FCon ((P.R - 1) * P.S) (P.gOff + 2) P.cs
    (P.gOff + P.S * P.cs + 2) P.cs].filter fun C => decide (0 < C.count)
  let fc3 := [bitFalseFCon P.smax (P.gOff + P.R * P.S * P.cs + 2) P.cs].filter
    fun C => decide (0 < C.count)
  let ops0 := fc0.map fun C => (C.shiftTag tagOff).toSymOp
  let ops1 := fc1.map fun C => (C.shiftTag tagOff).toSymOp
  let ops2 := fc2.map fun C => (C.shiftTag tagOff).toSymOp
  let ops3 := fc3.map fun C => (C.shiftTag tagOff).toSymOp
  have hfc0_le : fc0.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  have hfc1_le : fc1.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  have hfc2_le : fc2.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  have hfc3_le : fc3.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  let headLen := fc0.length + fc1.length + fc2.length + fc3.length
  obtain ⟨wm7, rem7, hev07, hr07, hwm7_lt, hG7, hOP7, hv7_ol, hhp4_lo, hhp4_hi,
      hops0123, hkeep67⟩ :=
    baseFixed_head (R := R) (A := A) (u := u) (Dc := Dc) hw P hR hCsHalf hSizeW hTagW
      hOpsDisj hOps200 hHpW hOpsHalf (om := om) hwm hG hOP hOL hHp (rem := rem)
      (by dsimp only [s1EmitGridBaseCost] at hrem; omega)
  change wm7 dvS1OpsLen = opsLen + fc0.length + fc1.length + fc2.length + fc3.length at hv7_ol
  change SymOpsMem wm7 (opsPtr + 7 * opsLen) hp0 (wm7 dvHeap)
    ((ops0 ++ ops1) ++ ops2 ++ ops3) at hops0123
  change ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
    (x < opsPtr + 7 * opsLen ∨
      opsPtr + 7 * (opsLen + (fc0.length + fc1.length + fc2.length + fc3.length)) ≤ x) →
    (x < hp0 ∨ hp0 + 10 ≤ x) → wm7 x = wm x at hkeep67
  let hp4 := wm7 dvHeap
  obtain ⟨wm8, rem8, hev8, hrem8, htail_le, hv8_ol, hv8_hp_lo, hv8_hp_hi, hops8, hfr8⟩ :=
    evalMemStmt_hS1EmitGridBaseTail hw P hR hCsHalf hSizeW hSrcW hSrcLenW hTagW
      (by omega) hOps200 (by omega) (by omega) hwm7_lt hG7 hOP7 hv7_ol rfl
      (rem := rem7) (rem_step_ok hrem hr07 (by dsimp only [s1EmitGridBaseCost]; omega))
  have hBase_eq : baseFc = (fc0 ++ fc1 ++ fc2 ++ fc3) ++
      ([srcPrefixFCon P, srcMarkFCon P, srcTailFCon P].filter fun C => decide (0 < C.count)) := by
    simp only [baseFc, fc0, fc1, fc2, fc3, ← List.filter_append]
    rfl
  have hops_eq : ops = ((ops0 ++ ops1) ++ ops2 ++ ops3) ++
      (([srcPrefixFCon P, srcMarkFCon P, srcTailFCon P].filter fun C => decide (0 < C.count)).map
        fun C => (C.shiftTag tagOff).toSymOp) := by
    dsimp only [ops, ops0, ops1, ops2, ops3]; rw [hBase_eq]
    simp [List.map_append, List.append_assoc]
  have h0123_len : ((ops0 ++ ops1) ++ ops2 ++ ops3).length = headLen := by
    dsimp only [headLen, ops0, ops1, ops2, ops3]; simp [Nat.add_assoc]
  have h0123_f : SymOpsMem wm8 (opsPtr + 7 * opsLen) hp0 hp4 ((ops0 ++ ops1) ++ ops2 ++ ops3) :=
    symOpsMem_frame hops0123
      (fun x _ hx2 => hfr8 x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by dsimp only [headLen] at h0123_len; omega)) (Or.inl (by omega)))
      (fun x _ hx2 => hfr8 x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inr (by dsimp only [headLen] at h0123_len; omega)) (Or.inl hx2))
  have hops0123t : SymOpsMem wm8 (opsPtr + 7 * opsLen) hp0 (wm8 dvHeap) ops := by
    rw [hops_eq]
    refine symOpsMem_append h0123_f ?_ hhp4_lo hv8_hp_lo
    rwa [h0123_len, show opsPtr + 7 * opsLen + 7 * headLen =
      opsPtr + 7 * (opsLen + fc0.length + fc1.length + fc2.length + fc3.length) by
      dsimp only [headLen]; omega]
  have hops_len_eq : ops.length = headLen + ([srcPrefixFCon P, srcMarkFCon P, srcTailFCon P].filter
      fun C => decide (0 < C.count)).length := by
    rw [hops_eq, List.length_append, h0123_len, List.length_map]
  refine ⟨wm8, rem8, hev07 _ wm8 rem8 hev8,
    rem_sub2 hr07 hrem8 (by dsimp only [s1EmitGridBaseCost]; omega),
    by rw [hops_len_eq]; simp only [List.length_map] at htail_le; dsimp only [headLen]; omega,
    by rw [hv8_ol, hops_len_eq]; simp [headLen, add_assoc],
    by omega, by omega, hops0123t, fun x hx hnot hdo hdh => ?_⟩
  exact (hfr8 x hx hnot (by omega) (by omega)).trans
    (hkeep67 x hx (fun h => hnot (mem_sub_all h)) (by omega) (by omega))

private lemma shiftCopy_jStep {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    (P : GridParams) {hpC : ℕ} (wJ : ℕ → ℕ)
    (hR : 1 ≤ P.R) (_hR2 : 2 ≤ P.R) (hS1 : 1 ≤ P.S)
    (_hCsHalf : P.cs < 2 ^ (w - 1)) (hSbArg : P.sb + 4 < 2 ^ (w - 1))
    (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (hHpC200 : 200 ≤ hpC) (hHpC_w : hpC + 2 * (P.sb + 4) < 2 ^ w) :
    let InvJ : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
      m ≤ P.sb ∧ w' dvGJBnd = P.sb ∧ w' dvGJ = P.sb - m ∧
      w' dvAcc2 = hpC ∧ w' dvGGOff = P.gOff ∧ w' dvGCs = P.cs ∧
      (∀ j < P.sb - m, w' (hpC + 8 + 2 * j) = P.gOff + 3 + j ∧
        w' (hpC + 9 + 2 * j) = P.cs) ∧
      (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] →
        (x < hpC + 8 ∨ hpC + 8 + 2 * (P.sb - m) ≤ x) → w' x = wJ x)
    let innerCost := 200 * w + 1000
    ∀ m w' omJ remJ, 0 < m → InvJ m w' → (∀ x, w' x < 2 ^ w) → innerCost ≤ remJ →
      ∃ wJ' omJ' remJ',
        evalMemStmt w R A u Dc
          (mSeqList
            [ hStore (eAdd (eV dvAcc2) (eAdd (eC 8) (eMul (eC 2) (eV dvGJ))))
                (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
              hStore (eAdd (eV dvAcc2) (eAdd (eC 9) (eMul (eC 2) (eV dvGJ)))) (eV dvGCs) ])
          w' omJ remJ = some (wJ', omJ', remJ') ∧
        remJ - innerCost ≤ remJ' ∧ wJ' dvGJ = w' dvGJ ∧ wJ' dvGJBnd = w' dvGJBnd ∧
        InvJ (m - 1) (Function.update wJ' dvGJ (w' dvGJ + 1)) := by
  intro InvJ innerCost
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h9_w : 9 < 2 ^ w := by calc 9 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  intro m w' omJ remJ hm ⟨hm_le, hjb, hji, hja2, hjg, hjcs, hjargs, hjoth⟩ hw' hremJ
  let j := P.sb - m
  have hj_lt : j < P.sb := by omega
  have h2j_w : 2 * j < 2 ^ w := by calc 2 * j < 2 * (P.sb + 4) := by omega
    _ < 2 ^ w := by omega
  have h82j_w : 8 + 2 * j < 2 ^ w := by calc 8 + 2 * j < 2 * (P.sb + 4) := by omega
    _ < 2 ^ w := by omega
  have h92j_w : 9 + 2 * j < 2 ^ w := by calc 9 + 2 * j ≤ 2 * (P.sb + 4) := by omega
    _ < 2 ^ w := by omega
  have hhp_8 : hpC + (8 + 2 * j) < 2 ^ w := by
    have : 8 + 2 * j < 2 * (P.sb + 4) := by omega
    omega
  have hhp_9 : hpC + (9 + 2 * j) < 2 ^ w := by
    have : 9 + 2 * j < 2 * (P.sb + 4) := by omega
    omega
  have h3j_w : 3 + j < 2 ^ w := hHalf_w _ (by omega)
  have hG3j_w : P.gOff + (3 + j) < 2 ^ w := by
    have : 3 + j < P.cs := by dsimp only [GridParams.cs]; omega
    have h0_lt : 0 < P.R * P.S + P.smax := by
      have : 1 ≤ P.R * P.S := Nat.mul_pos hR hS1; omega
    have hcs_sz : P.cs ≤ P.size := by
      dsimp only [GridParams.size]; exact Nat.le_mul_of_pos_left _ h0_lt
    exact hHalf_w _ (by omega)
  have heJ1a : evalHExpr w R A Dc w'
      (eAdd (eV dvAcc2) (eAdd (eC 8) (eMul (eC 2) (eV dvGJ)))) = some (hpC + (8 + 2 * j)) :=
    evalHExpr_add (emit_eV hja2) (evalHExpr_add (emit_eC (by omega))
      (evalHExpr_mul (evalHExpr_const h2_w) (emit_eV hji) h2j_w
        (by calc j < P.sb + 4 := by omega
          _ < 2 ^ (w - 1) := hSbArg)) h82j_w) hhp_8
  have heJ1b : evalHExpr w R A Dc w' (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))) =
      some (P.gOff + (3 + j)) :=
    evalHExpr_add (emit_eV hjg) (evalHExpr_add (emit_eC (by omega))
      (emit_eV hji) h3j_w) hG3j_w
  obtain ⟨wJ1, rJ1, eJ1, hrJ1, vJ1, frJ1⟩ :=
    evalMemStmt_hStore
      (addrE := eAdd (eV dvAcc2) (eAdd (eC 8) (eMul (eC 2) (eV dvGJ))))
      (valE := eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ)))
      (om := omJ) (rem := remJ) (by omega) (by decide) (by decide)
      ⟨(dv200 h200), ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩⟩
      ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩ hw'
      ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ ⟨trivial, ⟨trivial, trivial⟩⟩ heJ1a heJ1b
      (by dsimp only [hExprCost, innerCost] at *; omega)
  have wJ1_lt := (evalMemStmt_props w R A u Dc (by omega) remJ _ w' omJ wJ1 omJ rJ1 eJ1
    hw').2
  have hJ1_a2 : wJ1 dvAcc2 = hpC :=
    (frJ1 dvAcc2 (by decide) (dvNeAdd hHpC200)).trans hja2
  have hJ1_j : wJ1 dvGJ = j :=
    (frJ1 dvGJ (by decide) (dvNeAdd hHpC200)).trans hji
  have hJ1_jb : wJ1 dvGJBnd = P.sb :=
    (frJ1 dvGJBnd (by decide) (dvNeAdd hHpC200)).trans hjb
  have hJ1_g : wJ1 dvGGOff = P.gOff :=
    (frJ1 dvGGOff (by decide) (dvNeAdd hHpC200)).trans hjg
  have hJ1_cs : wJ1 dvGCs = P.cs :=
    (frJ1 dvGCs (by decide) (dvNeAdd hHpC200)).trans hjcs
  have heJ2a : evalHExpr w R A Dc wJ1
      (eAdd (eV dvAcc2) (eAdd (eC 9) (eMul (eC 2) (eV dvGJ)))) = some (hpC + (9 + 2 * j)) :=
    evalHExpr_add (emit_eV hJ1_a2) (evalHExpr_add (evalHExpr_const h9_w)
      (evalHExpr_mul (evalHExpr_const h2_w) (emit_eV hJ1_j) h2j_w
        (by calc j < P.sb + 4 := by omega
          _ < 2 ^ (w - 1) := hSbArg)) h92j_w) hhp_9
  obtain ⟨wJ2, rJ2, eJ2, hrJ2, vJ2, frJ2⟩ :=
    evalMemStmt_hStore
      (addrE := eAdd (eV dvAcc2) (eAdd (eC 9) (eMul (eC 2) (eV dvGJ))))
      (valE := eV dvGCs)
      (om := omJ) (rem := rJ1) (by omega) (by decide) (by decide)
      ⟨(dv200 h200), ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩⟩
      (dv200 h200) wJ1_lt ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ trivial heJ2a
      (emit_eV hJ1_cs) (by dsimp only [hExprCost, innerCost] at *; omega)
  have hkeep_J12 : ∀ x, 32 ≤ x → x ≠ hpC + (8 + 2 * j) → x ≠ hpC + (9 + 2 * j) →
      wJ2 x = w' x := fun x hx h1 h2 => (frJ2 x hx h2).trans (frJ1 x hx h1)
  refine ⟨wJ2, omJ, rJ2, hMemStmt_seq_eq (by omega) hw' eJ1 eJ2,
    rem_sub2 hrJ1 hrJ2 (by
          dsimp only [hExprCost, innerCost]
          linarith only [Nat.zero_le w]),
    ((frJ2 dvGJ (by decide) (dvNeAdd hHpC200)).trans hJ1_j).trans hji.symm,
    ((frJ2 dvGJBnd (by decide) (dvNeAdd hHpC200)).trans hJ1_jb).trans hjb.symm,
    by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by decide)]
    exact (frJ2 dvGJBnd (by decide) (dvNeAdd hHpC200)).trans hJ1_jb
  · rw [Function.update_self]; exact by omega
  · rw [Function.update_of_ne (by decide)]
    exact (frJ2 dvAcc2 (by decide) (dvNeAdd hHpC200)).trans hJ1_a2
  · rw [Function.update_of_ne (by decide)]
    exact (frJ2 dvGGOff (by decide) (dvNeAdd hHpC200)).trans hJ1_g
  · rw [Function.update_of_ne (by decide)]
    exact (frJ2 dvGCs (by decide) (dvNeAdd hHpC200)).trans hJ1_cs
  · intro j' hj'
    have hj'_le : j' ≤ j := by omega
    rcases eq_or_lt_of_le hj'_le with rfl | hj'_lt
    · rw [Function.update_of_ne (dvNeAdd2 hHpC200).symm,
        Function.update_of_ne (dvNeAdd2 hHpC200).symm]
      refine ⟨(frJ2 _ (by omega) (by omega)).trans
          (by rw [show hpC + 8 + 2 * j = hpC + (8 + 2 * j) by omega, vJ1, Nat.add_assoc]),
        by rw [show hpC + 9 + 2 * j = hpC + (9 + 2 * j) by omega, vJ2]⟩
    · rw [Function.update_of_ne (dvNeAdd2 hHpC200).symm,
        Function.update_of_ne (dvNeAdd2 hHpC200).symm,
        hkeep_J12 _ (by omega) (by omega) (by omega),
        hkeep_J12 _ (by omega) (by omega) (by omega)]
      exact hjargs j' (by omega)
  · intro x hx hnot hdh
    have hni : x ≠ dvGJ := fun h => hnot (by simp [h])
    rw [Function.update_of_ne hni]
    exact (hkeep_J12 x hx (by omega) (by omega)).trans (hjoth x hx hnot (by omega))

private lemma shiftCopy_stores {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {hpC gOff cs t2 : ℕ} (hHpC200 : 200 ≤ hpC) (hHpC_8_w : hpC + 8 < 2 ^ w)
    (hAddr0_w : gOff + 1 < 2 ^ w) (hT2_1_w : t2 + 1 < 2 ^ w)
    {wB om' : ℕ → ℕ} (wB_lt : ∀ x, wB x < 2 ^ w)
    (vB_a2 : wB dvAcc2 = hpC) (hB_g : wB dvGGOff = gOff)
    (hB_cs : wB dvGCs = cs) (ht2_B : wB dvTmp2 = t2)
    {rB : ℕ} (hrB_ok : 1200 ≤ rB) :
    ∃ (wJ : ℕ → ℕ) (rJ : ℕ),
      (∀ (sTail : MemStmt) (wF omF : ℕ → ℕ) (rF : ℕ),
        evalMemStmt w R A u Dc sTail wJ om' rJ = some (wF, omF, rF) →
        evalMemStmt w R A u Dc
          (mSeqList
            [ hStore (eV dvAcc2) (eV dvGGOff),
              hStore (eAdd (eV dvAcc2) (eC 1)) (eV dvGCs),
              hStore (eAdd (eV dvAcc2) (eC 2)) (eAdd (eV dvGGOff) (eC 1)),
              hStore (eAdd (eV dvAcc2) (eC 3)) (eV dvGCs),
              hStore (eAdd (eV dvAcc2) (eC 4)) (eV dvTmp2),
              hStore (eAdd (eV dvAcc2) (eC 5)) (eV dvGCs),
              hStore (eAdd (eV dvAcc2) (eC 6)) (eAdd (eV dvTmp2) (eC 1)),
              hStore (eAdd (eV dvAcc2) (eC 7)) (eV dvGCs), sTail ])
          wB om' rB = some (wF, omF, rF)) ∧
      rB - 1200 ≤ rJ ∧ (∀ x, wJ x < 2 ^ w) ∧
      wJ hpC = gOff ∧ wJ (hpC + 1) = cs ∧ wJ (hpC + 2) = gOff + 1 ∧ wJ (hpC + 3) = cs ∧
      wJ (hpC + 4) = t2 ∧ wJ (hpC + 5) = cs ∧ wJ (hpC + 6) = t2 + 1 ∧ wJ (hpC + 7) = cs ∧
      (∀ x, 32 ≤ x → (x < hpC ∨ hpC + 8 ≤ x) → wJ x = wB x) := by
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨wC, rC, eC1, hrC, vC, frC⟩ :=
    evalMemStmt_hStore (addrE := eV dvAcc2) (valE := eV dvGGOff) (om := om') (rem := rB)
      (by omega) (by decide) (by decide) (dv200 h200) (dv200 h200) wB_lt trivial trivial
      (emit_eV vB_a2) (emit_eV hB_g) (by dsimp only [hExprCost]; omega)
  have wC_lt := (evalMemStmt_props w R A u Dc (by omega) rB _ wB om' wC om' rC eC1 wB_lt).2
  have hC_a2 : wC dvAcc2 = hpC := (frC dvAcc2 (by decide) (dvNeB hHpC200)).trans vB_a2
  have hC_cs : wC dvGCs = cs := (frC dvGCs (by decide) (dvNeB hHpC200)).trans hB_cs
  have hC_g : wC dvGGOff = gOff := (frC dvGGOff (by decide) (dvNeB hHpC200)).trans hB_g
  have hC_t2 : wC dvTmp2 = t2 := (frC dvTmp2 (by decide) (dvNeB hHpC200)).trans ht2_B
  obtain ⟨wD, rD, eD, hrD, vD, frD⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eC 1)) (valE := eV dvGCs)
      (om := om') (rem := rC) (by omega) (by decide) (by decide) ⟨dv200 h200, trivial⟩
      (dv200 h200) wC_lt ⟨trivial, trivial⟩ trivial
      (evalHExpr_add (emit_eV hC_a2) (emit_eC h1_w) (by omega)) (emit_eV hC_cs)
      (rem_step_ok hrB_ok hrC (by dsimp only [hExprCost]; decide))
  have wD_lt := (evalMemStmt_props w R A u Dc (by omega) rC _ wC om' wD om' rD eD wC_lt).2
  have hD_a2 : wD dvAcc2 = hpC := (frD dvAcc2 (by decide) (dvNeAdd hHpC200)).trans hC_a2
  have hD_cs : wD dvGCs = cs := (frD dvGCs (by decide) (dvNeAdd hHpC200)).trans hC_cs
  have hD_g : wD dvGGOff = gOff := (frD dvGGOff (by decide) (dvNeAdd hHpC200)).trans hC_g
  have hD_t2 : wD dvTmp2 = t2 := (frD dvTmp2 (by decide) (dvNeAdd hHpC200)).trans hC_t2
  have hb_cd := rem_sub2 hrC hrD (le_refl _)
  obtain ⟨wE, rE, eE, hrE, vE, frE⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eC 2)) (valE := eAdd (eV dvGGOff) (eC 1))
      (om := om') (rem := rD) (by omega) (by decide) (by decide) ⟨dv200 h200, trivial⟩
      ⟨dv200 h200, trivial⟩ wD_lt ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      (evalHExpr_add (emit_eV hD_a2) (emit_eC (dvLt h200)) (by omega))
      (evalHExpr_add (emit_eV hD_g) (emit_eC h1_w) hAddr0_w)
      (rem_step_ok hrB_ok hb_cd (by dsimp only [hExprCost]; decide))
  have wE_lt := (evalMemStmt_props w R A u Dc (by omega) rD _ wD om' wE om' rE eE wD_lt).2
  have hE_a2 : wE dvAcc2 = hpC := (frE dvAcc2 (by decide) (dvNeAdd hHpC200)).trans hD_a2
  have hE_cs : wE dvGCs = cs := (frE dvGCs (by decide) (dvNeAdd hHpC200)).trans hD_cs
  have hE_t2 : wE dvTmp2 = t2 := (frE dvTmp2 (by decide) (dvNeAdd hHpC200)).trans hD_t2
  have hb_ce := rem_sub2 hb_cd hrE (le_refl _)
  obtain ⟨wF, rF, eF, hrF, vF, frF⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eC 3)) (valE := eV dvGCs)
      (om := om') (rem := rE) (by omega) (by decide) (by decide) ⟨dv200 h200, trivial⟩
      (dv200 h200) wE_lt ⟨trivial, trivial⟩ trivial
      (evalHExpr_add (emit_eV hE_a2) (emit_eC (dvLt h200)) (by omega)) (emit_eV hE_cs)
      (rem_step_ok hrB_ok hb_ce (by dsimp only [hExprCost]; decide))
  have wF_lt := (evalMemStmt_props w R A u Dc (by omega) rE _ wE om' wF om' rF eF wE_lt).2
  have hF_a2 : wF dvAcc2 = hpC := (frF dvAcc2 (by decide) (dvNeAdd hHpC200)).trans hE_a2
  have hF_cs : wF dvGCs = cs := (frF dvGCs (by decide) (dvNeAdd hHpC200)).trans hE_cs
  have hF_t2 : wF dvTmp2 = t2 := (frF dvTmp2 (by decide) (dvNeAdd hHpC200)).trans hE_t2
  have hb_cf := rem_sub2 hb_ce hrF (le_refl _)
  obtain ⟨wG, rG, eG, hrG, vG, frG⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eC 4)) (valE := eV dvTmp2)
      (om := om') (rem := rF) (by omega) (by decide) (by decide) ⟨dv200 h200, trivial⟩
      (dv200 h200) wF_lt ⟨trivial, trivial⟩ trivial
      (evalHExpr_add (emit_eV hF_a2) (emit_eC (dvLt h200)) (by omega)) (emit_eV hF_t2)
      (rem_step_ok hrB_ok hb_cf (by dsimp only [hExprCost]; decide))
  have wG_lt := (evalMemStmt_props w R A u Dc (by omega) rF _ wF om' wG om' rG eG wF_lt).2
  have hG_a2 : wG dvAcc2 = hpC := (frG dvAcc2 (by decide) (dvNeAdd hHpC200)).trans hF_a2
  have hG_cs : wG dvGCs = cs := (frG dvGCs (by decide) (dvNeAdd hHpC200)).trans hF_cs
  have hG_t2 : wG dvTmp2 = t2 := (frG dvTmp2 (by decide) (dvNeAdd hHpC200)).trans hF_t2
  have hb_cg := rem_sub2 hb_cf hrG (le_refl _)
  obtain ⟨wH, rH, eH, hrH, vH, frH⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eC 5)) (valE := eV dvGCs)
      (om := om') (rem := rG) (by omega) (by decide) (by decide) ⟨dv200 h200, trivial⟩
      (dv200 h200) wG_lt ⟨trivial, trivial⟩ trivial
      (evalHExpr_add (emit_eV hG_a2) (emit_eC (dvLt h200)) (by omega)) (emit_eV hG_cs)
      (rem_step_ok hrB_ok hb_cg (by dsimp only [hExprCost]; decide))
  have wH_lt := (evalMemStmt_props w R A u Dc (by omega) rG _ wG om' wH om' rH eH wG_lt).2
  have hH_a2 : wH dvAcc2 = hpC := (frH dvAcc2 (by decide) (dvNeAdd hHpC200)).trans hG_a2
  have hH_cs : wH dvGCs = cs := (frH dvGCs (by decide) (dvNeAdd hHpC200)).trans hG_cs
  have hH_t2 : wH dvTmp2 = t2 := (frH dvTmp2 (by decide) (dvNeAdd hHpC200)).trans hG_t2
  have hb_ch := rem_sub2 hb_cg hrH (le_refl _)
  obtain ⟨wI, rI, eI, hrI, vI, frI⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eC 6)) (valE := eAdd (eV dvTmp2) (eC 1))
      (om := om') (rem := rH) (by omega) (by decide) (by decide) ⟨dv200 h200, trivial⟩
      ⟨dv200 h200, trivial⟩ wH_lt ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      (evalHExpr_add (emit_eV hH_a2) (emit_eC (dvLt h200)) (by omega))
      (evalHExpr_add (emit_eV hH_t2) (emit_eC h1_w) hT2_1_w)
      (rem_step_ok hrB_ok hb_ch (by dsimp only [hExprCost]; decide))
  have wI_lt := (evalMemStmt_props w R A u Dc (by omega) rH _ wH om' wI om' rI eI wH_lt).2
  have hI_a2 : wI dvAcc2 = hpC := (frI dvAcc2 (by decide) (dvNeAdd hHpC200)).trans hH_a2
  have hI_cs : wI dvGCs = cs := (frI dvGCs (by decide) (dvNeAdd hHpC200)).trans hH_cs
  have hb_ci := rem_sub2 hb_ch hrI (le_refl _)
  obtain ⟨wJ, rJ, eJ, hrJ, vJ, frJ⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eC 7)) (valE := eV dvGCs)
      (om := om') (rem := rI) (by omega) (by decide) (by decide) ⟨dv200 h200, trivial⟩
      (dv200 h200) wI_lt ⟨trivial, trivial⟩ trivial
      (evalHExpr_add (emit_eV hI_a2) (emit_eC (dvLt h200)) (by omega)) (emit_eV hI_cs)
      (rem_step_ok hrB_ok hb_ci (by dsimp only [hExprCost]; decide))
  have wJ_lt := (evalMemStmt_props w R A u Dc (by omega) rI _ wI om' wJ om' rJ eJ wI_lt).2
  have hGJ : ∀ x, 32 ≤ x → (x < hpC + 4 ∨ hpC + 8 ≤ x) → wJ x = wF x := fun x hx h =>
    (frJ x hx (by omega)).trans ((frI x hx (by omega)).trans
      ((frH x hx (by omega)).trans (frG x hx (by omega))))
  have hBF : ∀ x, 32 ≤ x → (x < hpC ∨ hpC + 4 ≤ x) → wF x = wB x := fun x hx h =>
    (frF x hx (by omega)).trans ((frE x hx (by omega)).trans
      ((frD x hx (by omega)).trans (frC x hx (by omega))))
  refine ⟨wJ, rJ, fun sTail wZ omZ rZ hs =>
    hMemStmt_seq_eq (by omega) wB_lt eC1 (hMemStmt_seq_eq (by omega) wC_lt eD
      (hMemStmt_seq_eq (by omega) wD_lt eE (hMemStmt_seq_eq (by omega) wE_lt eF
        (hMemStmt_seq_eq (by omega) wF_lt eG (hMemStmt_seq_eq (by omega) wG_lt eH
          (hMemStmt_seq_eq (by omega) wH_lt eI (hMemStmt_seq_eq (by omega) wI_lt eJ hs))))))),
    rem_sub2 hb_ci hrJ (by dsimp only [hExprCost]; decide), wJ_lt,
    (hGJ _ (by omega) (Or.inl (by omega))).trans ((frF _ (by omega) (by omega)).trans
      ((frE _ (by omega) (by omega)).trans ((frD _ (by omega) (by omega)).trans vC))),
    (hGJ _ (by omega) (Or.inl (by omega))).trans ((frF _ (by omega) (by omega)).trans
      ((frE _ (by omega) (by omega)).trans vD)),
    (hGJ _ (by omega) (Or.inl (by omega))).trans ((frF _ (by omega) (by omega)).trans vE),
    (hGJ _ (by omega) (Or.inl (by omega))).trans vF,
    (frJ _ (by omega) (by omega)).trans ((frI _ (by omega) (by omega)).trans
      ((frH _ (by omega) (by omega)).trans vG)),
    (frJ _ (by omega) (by omega)).trans ((frI _ (by omega) (by omega)).trans vH),
    (frJ _ (by omega) (by omega)).trans vI, vJ,
    fun x hx h => (hGJ x hx (by omega)).trans (hBF x hx (by omega))⟩

private lemma shiftCopy_opMem {tagOff opsPtr opsLen hpC c : ℕ} (P : GridParams)
    {wK wB wJ : ℕ → ℕ}
    (hkH : ∀ x, opsPtr + 7 * (opsLen + c) ≤ x → x < opsPtr + 7 * (opsLen + c) + 7 →
      wK x = wB x)
    (hkJ8 : ∀ x, hpC ≤ x → x < hpC + 8 → wK x = wJ x)
    (vB_0 : wB (opsPtr + 7 * (opsLen + c)) = 0)
    (vB_1 : wB (opsPtr + 7 * (opsLen + c) + 1) = (P.R - 1) * P.S)
    (vB_2 : wB (opsPtr + 7 * (opsLen + c) + 2) = 0)
    (vB_3 : wB (opsPtr + 7 * (opsLen + c) + 3) = tagOff + (6 + c))
    (vB_4 : wB (opsPtr + 7 * (opsLen + c) + 4) = 0)
    (vB_5 : wB (opsPtr + 7 * (opsLen + c) + 5) = P.sb + 4)
    (vB_6 : wB (opsPtr + 7 * (opsLen + c) + 6) = hpC)
    (hs0 : wJ hpC = P.gOff) (hs1 : wJ (hpC + 1) = P.cs)
    (hs2 : wJ (hpC + 2) = P.gOff + 1) (hs3 : wJ (hpC + 3) = P.cs)
    (hs4 : wJ (hpC + 4) = P.gOff + (P.S + c) * P.cs) (hs5 : wJ (hpC + 5) = P.cs)
    (hs6 : wJ (hpC + 6) = P.gOff + (P.S + c) * P.cs + 1) (hs7 : wJ (hpC + 7) = P.cs)
    (hK_args : ∀ j < P.sb - 0, wK (hpC + 8 + 2 * j) = P.gOff + 3 + j ∧
      wK (hpC + 9 + 2 * j) = P.cs) :
    SymOpMem wK (opsPtr + 7 * (opsLen + c)) (((shiftCopyFCon P c).shiftTag tagOff).toSymOp)
      hpC (hpC + 2 * (P.sb + 4)) := by
  dsimp only [FCon.toSymOp, FCon.shiftTag, shiftCopyFCon, SymOpMem]
  refine ⟨rfl, (hkH _ (by omega) (by omega)).trans vB_0,
    (hkH _ (by omega) (by omega)).trans vB_1,
    (hkH _ (by omega) (by omega)).trans vB_2,
    (hkH _ (by omega) (by omega)).trans (by rw [vB_3, Nat.add_comm]),
    (hkH _ (by omega) (by omega)).trans vB_4,
    (hkH _ (by omega) (by omega)).trans (by rw [vB_5]; simp only [List.length_ofFn]),
    ((hkH _ (by omega) (by omega)).trans vB_6).symm ▸ le_rfl,
    by rw [(hkH _ (by omega) (by omega)).trans vB_6]; simp, fun j => ?_⟩
  rw [(hkH _ (by omega) (by omega)).trans vB_6]
  obtain ⟨j, hj⟩ := j
  simp only [List.length_ofFn] at hj
  simp only [List.getElem_ofFn]
  by_cases hj4 : j < 4
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact ⟨(hkJ8 _ (by omega) (by omega)).trans hs0,
        (hkJ8 _ (by omega) (by omega)).trans hs1⟩
    · exact ⟨(hkJ8 _ (by omega) (by omega)).trans hs2,
        (hkJ8 _ (by omega) (by omega)).trans hs3⟩
    · exact ⟨(hkJ8 _ (by omega) (by omega)).trans hs4,
        (hkJ8 _ (by omega) (by omega)).trans hs5⟩
    · exact ⟨(hkJ8 _ (by omega) (by omega)).trans hs6,
        (hkJ8 _ (by omega) (by omega)).trans hs7⟩
  · have hsub := hK_args (j - 4) (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [show hpC + 2 * j = hpC + 8 + 2 * (j - 4) by omega,
        show hpC + 8 + 2 * (j - 4) + 1 = hpC + 9 + 2 * (j - 4) by omega]
    exact hsub

private lemma shiftCopy_jLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    (P : GridParams) {hpC : ℕ} (wJ om' : ℕ → ℕ)
    (hR : 1 ≤ P.R) (hR2 : 2 ≤ P.R) (hS1 : 1 ≤ P.S)
    (hCsHalf : P.cs < 2 ^ (w - 1)) (hSbArg : P.sb + 4 < 2 ^ (w - 1))
    (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (hHpC200 : 200 ≤ hpC) (hHpC_w : hpC + 2 * (P.sb + 4) < 2 ^ w)
    (wJ_lt : ∀ x, wJ x < 2 ^ w) (hJ_a2 : wJ dvAcc2 = hpC) (hJ_sb : wJ dvGSb = P.sb)
    (hJ_g : wJ dvGGOff = P.gOff) (hJ_cs : wJ dvGCs = P.cs)
    (rJ : ℕ) (hremJ : 18 + 24 + (24 + 24) + ((P.sb - 0) * ((200 * w + 1000) + 174) + 36) ≤ rJ) :
    ∃ wK omK rK,
      evalMemStmt w R A u Dc
        (hForRange dvGJ dvGJBnd (eC 0) (eV dvGSb)
          (mSeqList
            [ hStore (eAdd (eV dvAcc2) (eAdd (eC 8) (eMul (eC 2) (eV dvGJ))))
                (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
              hStore (eAdd (eV dvAcc2) (eAdd (eC 9) (eMul (eC 2) (eV dvGJ)))) (eV dvGCs) ]))
        wJ om' rJ = some (wK, omK, rK) ∧
      rJ - (18 + 24 + (24 + 24) + ((P.sb - 0) * ((200 * w + 1000) + 174) + 36)) ≤ rK ∧
      (∀ j < P.sb - 0, wK (hpC + 8 + 2 * j) = P.gOff + 3 + j ∧
        wK (hpC + 9 + 2 * j) = P.cs) ∧
      (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] →
        (x < hpC + 8 ∨ hpC + 8 + 2 * (P.sb - 0) ≤ x) → wK x = wJ x) := by
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  let InvJ : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
    m ≤ P.sb ∧ w' dvGJBnd = P.sb ∧ w' dvGJ = P.sb - m ∧
    w' dvAcc2 = hpC ∧ w' dvGGOff = P.gOff ∧ w' dvGCs = P.cs ∧
    (∀ j < P.sb - m, w' (hpC + 8 + 2 * j) = P.gOff + 3 + j ∧
      w' (hpC + 9 + 2 * j) = P.cs) ∧
    (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] →
      (x < hpC + 8 ∨ hpC + 8 + 2 * (P.sb - m) ≤ x) → w' x = wJ x)
  let innerCost := 200 * w + 1000
  have hInvJ_fr : ∀ m w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvJ m w1 → InvJ m w2 := by
    intro m w1 w2 heq ⟨hm, hb, hj, ha2, hg, hcs, hargs, hoth⟩
    refine ⟨hm, (heq dvGJBnd (by decide)).symm.trans hb,
      (heq dvGJ (by decide)).symm.trans hj, (heq dvAcc2 (by decide)).symm.trans ha2,
      (heq dvGGOff (by decide)).symm.trans hg, (heq dvGCs (by decide)).symm.trans hcs,
      fun j hj' => ⟨(heq _ (by omega)).symm.trans (hargs j hj').1,
        (heq _ (by omega)).symm.trans (hargs j hj').2⟩,
      fun x hx hnot hdh => (heq x hx).symm.trans (hoth x hx hnot hdh)⟩
  have hInvJ_init : ∀ w1, (∀ x, 32 ≤ x → w1 x =
      Function.update (Function.update wJ dvGJ 0) dvGJBnd P.sb x) →
      InvJ (P.sb - 0) w1 := by
    intro w1 h1
    have hup : ∀ x, x ∉ [dvGJ, dvGJBnd] → 32 ≤ x → w1 x = wJ x := by
      intro x hnot hx
      rw [h1 x hx, Function.update_of_ne (fun h => hnot (by simp [h])),
        Function.update_of_ne (fun h => hnot (by simp [h]))]
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, fun j hj => by omega,
      fun x hx hnot _ => hup x hnot hx⟩
    · rw [h1 dvGJBnd (by decide), Function.update_self]
    · rw [h1 dvGJ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [hup dvAcc2 (by decide) (by decide)]; exact hJ_a2
    · rw [hup dvGGOff (by decide) (by decide)]; exact hJ_g
    · rw [hup dvGCs (by decide) (by decide)]; exact hJ_cs
  have hInvJ_lo : ∀ m w', InvJ m w' → w' dvGJBnd = P.sb ∧ w' dvGJ = P.sb - m ∧
      (0 < m → w' dvGJ < P.sb) := fun m w' ⟨hm, hb, hj, _, _, _, _, _⟩ =>
    ⟨hb, hj, fun h0 => by omega⟩
  have hStepJ := shiftCopy_jStep (R := R) (A := A) (u := u) (Dc := Dc) hw h200 P wJ
    hR hR2 hS1 hCsHalf hSbArg hSizeW hHpC200 hHpC_w
  obtain ⟨wK, omK, rK, eK, hrK, hInvK⟩ :=
    evalMemStmt_hForRange_run (by omega) dvGJ dvGJBnd (dv200 h200)
      (dv200 h200) (by decide) (eC 0) (eV dvGSb)
      (mSeqList
        [ hStore (eAdd (eV dvAcc2) (eAdd (eC 8) (eMul (eC 2) (eV dvGJ))))
            (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
          hStore (eAdd (eV dvAcc2) (eAdd (eC 9) (eMul (eC 2) (eV dvGJ)))) (eV dvGCs) ])
      innerCost (by decide) (by decide) trivial (dv200 h200)
      wJ om' rJ 0 P.sb wJ_lt trivial (emit_eC (by omega))
      (fun w1 h1 => ⟨trivial, emit_eV ((h1 dvGSb (by decide) (by decide)).trans hJ_sb)⟩)
      (by omega) (hHalf_w _ (by omega)) InvJ hInvJ_fr hInvJ_init hInvJ_lo hStepJ
      (by dsimp only [hExprCost, innerCost] at hremJ ⊢; exact hremJ)
  obtain ⟨_, _, _, _, _, _, hK_args, hK_oth⟩ := hInvK
  exact ⟨wK, omK, rK, eK, by dsimp only [hExprCost, innerCost] at hrK ⊢; exact hrK, hK_args, hK_oth⟩

private lemma shiftCopy_setup {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp0 c : ℕ}
    (hR : 1 ≤ P.R) (hR2 : 2 ≤ P.R) (hS1 : 1 ≤ P.S)
    (hCsHalf : P.cs < 2 ^ (w - 1)) (hSbArg : P.sb + 4 < 2 ^ (w - 1))
    (hSizeW : P.gOff + P.size < 2 ^ (w - 1)) (hTagW : tagOff + 6 + P.smax < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + (P.smax + 1)) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 2 * (P.smax + 1) * (P.sb + 4) < 2 ^ w)
    (hOpsHalf : opsLen + (P.smax + 1) < 2 ^ (w - 1)) (hc_in : c < P.smax + 1)
    {wm' om' : ℕ → ℕ} (hwm' : ∀ x, wm' x < 2 ^ w)
    (hb' : wm' dvGLoopBnd = P.smax + 1) (hi' : wm' dvGLoop = c)
    (ht1' : wm' dvTmp1 = (P.R - 1) * P.S) (hG' : GridRegsOK tagOff P wm')
    (hOP' : wm' dvS1OpsPtr = opsPtr) (hOL' : wm' dvS1OpsLen = opsLen + c)
    (hHp' : wm' dvHeap = hp0 + 2 * c * (P.sb + 4))
    (rem' : ℕ) (hrem' : pushOpHdrCost w + 200 * w + 2100 ≤ rem') :
    let hpC := hp0 + 2 * c * (P.sb + 4)
    ∃ (wB wJ : ℕ → ℕ) (rJ : ℕ),
      (∀ (sTail : MemStmt) (wK omK : ℕ → ℕ) (rK : ℕ),
        evalMemStmt w R A u Dc sTail wJ om' rJ = some (wK, omK, rK) →
        evalMemStmt w R A u Dc
          (.seq (hAssign dvTmp2
              (eAdd (eV dvGGOff) (eMul (eAdd (eV dvGS) (eV dvGLoop)) (eV dvGCs))))
          (.seq (hPushOpHdr (eV dvTmp1) (eAdd (eV dvGTagOff) (eAdd (eC 6) (eV dvGLoop)))
              (eAdd (eV dvGSb) (eC 4)))
          (.seq (hStore (eV dvAcc2) (eV dvGGOff))
          (.seq (hStore (eAdd (eV dvAcc2) (eC 1)) (eV dvGCs))
          (.seq (hStore (eAdd (eV dvAcc2) (eC 2)) (eAdd (eV dvGGOff) (eC 1)))
          (.seq (hStore (eAdd (eV dvAcc2) (eC 3)) (eV dvGCs))
          (.seq (hStore (eAdd (eV dvAcc2) (eC 4)) (eV dvTmp2))
          (.seq (hStore (eAdd (eV dvAcc2) (eC 5)) (eV dvGCs))
          (.seq (hStore (eAdd (eV dvAcc2) (eC 6)) (eAdd (eV dvTmp2) (eC 1)))
          (.seq (hStore (eAdd (eV dvAcc2) (eC 7)) (eV dvGCs)) sTail))))))))))
          wm' om' rem' = some (wK, omK, rK)) ∧
      rem' - (pushOpHdrCost w + 200 * w + 2100) ≤ rJ ∧
      hpC + 2 * (P.sb + 4) < 2 ^ w ∧ 200 ≤ hpC ∧
      (∀ x, wJ x < 2 ^ w) ∧ wJ dvAcc2 = hpC ∧ wJ dvGSb = P.sb ∧
      wJ dvGGOff = P.gOff ∧ wJ dvGCs = P.cs ∧
      wB dvS1OpsLen = opsLen + c + 1 ∧ wB dvHeap = hpC + 2 * (P.sb + 4) ∧
      wB dvTmp1 = (P.R - 1) * P.S ∧ wB dvGLoop = c ∧ wB dvGLoopBnd = P.smax + 1 ∧
      wB (opsPtr + 7 * (opsLen + c)) = 0 ∧
      wB (opsPtr + 7 * (opsLen + c) + 1) = (P.R - 1) * P.S ∧
      wB (opsPtr + 7 * (opsLen + c) + 2) = 0 ∧
      wB (opsPtr + 7 * (opsLen + c) + 3) = tagOff + (6 + c) ∧
      wB (opsPtr + 7 * (opsLen + c) + 4) = 0 ∧
      wB (opsPtr + 7 * (opsLen + c) + 5) = P.sb + 4 ∧
      wB (opsPtr + 7 * (opsLen + c) + 6) = hpC ∧
      wJ hpC = P.gOff ∧ wJ (hpC + 1) = P.cs ∧
      wJ (hpC + 2) = P.gOff + 1 ∧ wJ (hpC + 3) = P.cs ∧
      wJ (hpC + 4) = P.gOff + (P.S + c) * P.cs ∧ wJ (hpC + 5) = P.cs ∧
      wJ (hpC + 6) = P.gOff + (P.S + c) * P.cs + 1 ∧ wJ (hpC + 7) = P.cs ∧
      (∀ x, 32 ≤ x → (x < hpC ∨ hpC + 8 ≤ x) → wJ x = wB x) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * (opsLen + c) ∨ opsPtr + 7 * (opsLen + c + 1) ≤ x) → wB x = wm' x) := by
  intro hpC_t
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h9_w : 9 < 2 ^ w := by calc 9 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  have hRS_w : (P.R - 1) * P.S < 2 ^ w := by
    have h1 : (P.R - 1) * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.mul_le_mul_right _ (by omega))
        (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega)))
    dsimp only [GridParams.size] at hSizeW; exact hHalf_w _ (by omega)
  have hSmax1_w : P.smax + 1 < 2 ^ w := by
    have h1 : P.smax < P.R * P.S + P.smax := by
      have : 1 ≤ P.R * P.S := Nat.mul_pos hR hS1; omega
    have h2 : P.R * P.S + P.smax ≤ P.size := by
      dsimp only [GridParams.size]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact hHalf_w _ (by omega)
  have hc_lt : c < P.smax + 1 := by omega
  have hSc_lt : P.S + c < P.R * P.S + P.smax := by
    have : 2 * P.S ≤ P.R * P.S := Nat.mul_le_mul_right _ hR2
    omega
  have hcell_0 : 0 * P.cs + 3 + P.sb ≤ P.size := by
    have : 0 * P.cs + (3 + P.sb) ≤ P.cs := by dsimp only [GridParams.cs]; omega
    have h0_lt : 0 < P.R * P.S + P.smax := by omega
    exact le_trans (by omega) (le_trans (Nat.le_mul_of_pos_left P.cs h0_lt) le_rfl)
  have hcell_Sc : (P.S + c) * P.cs + 1 < P.size :=
    gridSize_mono_cell hR hSc_lt (by omega)
  have hSCcs_w : (P.S + c) * P.cs < 2 ^ w := hHalf_w _ (by omega)
  have hAddr_Sc : P.gOff + (P.S + c) * P.cs + 1 < 2 ^ (w - 1) := by omega
  have heA : evalHExpr w R A Dc wm'
      (eAdd (eV dvGGOff) (eMul (eAdd (eV dvGS) (eV dvGLoop)) (eV dvGCs))) =
      some (P.gOff + (P.S + c) * P.cs) :=
    evalHExpr_add (emit_eV hG'.gOff_eq) (evalHExpr_mul
      (evalHExpr_add (emit_eV hG'.S_eq) (emit_eV hi')
        (hHalf_w _ (by
          have := Nat.le_mul_of_pos_right (P.S + c) (show 0 < P.cs by omega)
          omega)))
      (emit_eV hG'.cs_eq) hSCcs_w hCsHalf) (hHalf_w _ (by omega))
  obtain ⟨wA, rA, eA, hrA, vA_t2, frA⟩ :=
    evalMemStmt_hAssign (dst := dvTmp2)
      (e := eAdd (eV dvGGOff) (eMul (eAdd (eV dvGS) (eV dvGLoop)) (eV dvGCs)))
      (om := om') (rem := rem') (by omega) (by decide) ⟨(dv200 h200),
      ⟨⟨(dv200 h200), (dv200 h200)⟩, (dv200 h200)⟩⟩ hwm'
      ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩ heA (by
        dsimp only [hExprCost]
        linarith only [hrem', Nat.zero_le (pushOpHdrCost w), Nat.zero_le w])
  have wA_lt := (evalMemStmt_props w R A u Dc (by omega) rem' _ wm' om' wA om' rA eA
    hwm').2
  have hGA : GridRegsOK tagOff P wA :=
    gridRegsOK_of_frame hG' fun x hx => frA x (dvG_ge32 hx) (dvG_ne hx)
  have hOPA : wA dvS1OpsPtr = opsPtr := (frA dvS1OpsPtr (by decide) (by decide)).trans hOP'
  have hOLA : wA dvS1OpsLen = opsLen + c :=
    (frA dvS1OpsLen (by decide) (by decide)).trans hOL'
  let hpC := hp0 + 2 * c * (P.sb + 4)
  have hHpC200 : 200 ≤ hpC := by dsimp only [hpC]; omega
  have hHpA : wA dvHeap = hpC := (frA dvHeap (by decide) (by decide)).trans hHp'
  have ht1_A : wA dvTmp1 = (P.R - 1) * P.S := (frA dvTmp1 (by decide) (by decide)).trans ht1'
  have hloop_A : wA dvGLoop = c := (frA dvGLoop (by decide) (by decide)).trans hi'
  have hHpC_le : hpC + 2 * (P.sb + 4) ≤ hp0 + 2 * (P.smax + 1) * (P.sb + 4) := by
    dsimp only [hpC]
    calc hp0 + 2 * c * (P.sb + 4) + 2 * (P.sb + 4)
        = hp0 + (2 * c + 2) * (P.sb + 4) := by rw [Nat.add_assoc, ← Nat.add_mul]
      _ ≤ hp0 + 2 * (P.smax + 1) * (P.sb + 4) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) hp0
  have hDisjA : opsPtr + 7 * (opsLen + c + 1) ≤ hpC := by
    have : opsLen + c + 1 ≤ opsLen + (P.smax + 1) := by omega
    have : hp0 ≤ hpC := by dsimp only [hpC]; omega
    omega
  obtain ⟨wB, rB, eB, hrB, vB_ol, vB_hp, vB_a2, vB_0, vB_1, vB_2, vB_3, vB_4, vB_5, vB_6,
      frB⟩ :=
    evalMemStmt_hPushOpHdr hw hOps200 hDisjA (by omega) (by omega) hSbArg
      (om := om') (rem := rA) wA_lt hOPA hOLA hHpA (cE := eV dvTmp1)
      (tE := eAdd (eV dvGTagOff) (eAdd (eC 6) (eV dvGLoop))) (nE :=
        eAdd (eV dvGSb) (eC 4)) (by decide) (by decide) (by decide) (dv200 h200)
      ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩ ⟨(dv200 h200),
        trivial⟩
      (fun w' h' => ⟨by repeat first | exact trivial | constructor,
      emit_eV ((h' dvTmp1 (by decide) (by decide)).trans ht1_A)⟩)
      (fun w' h' => ⟨by repeat first | exact trivial | constructor,
      evalHExpr_add (emit_eV ((h' dvGTagOff (by decide)
        (by decide) (by dsimp only [dvGTagOff]; omega)).trans
          hGA.tagOff_eq))
        (evalHExpr_add (evalHExpr_const (h9_w.trans' (by omega)))
          (emit_eV ((h' dvGLoop (by decide) (by decide)
            (by dsimp only [dvGLoop]; omega)).trans
                hloop_A)) (by omega)) (by omega)⟩)
      (fun w' h' => ⟨by repeat first | exact trivial | constructor,
      evalHExpr_add (emit_eV ((h' dvGSb (by decide)
        (by decide) (by dsimp only [dvGSb]; omega)).trans
          hGA.sb_eq))
        (emit_eC (by omega)) (hHalf_w _ hSbArg)⟩)
      (by omega) (by omega) (hHalf_w _ hSbArg)
      (rem_step_ok hrem'
        (hrA)
        (by
          dsimp only [hExprCost]
          linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w]))
  have wB_lt := (evalMemStmt_props w R A u Dc (by omega) rA _ wA om' wB om' rB eB wA_lt).2
  have hGB : GridRegsOK tagOff P wB :=
    gridRegsOK_of_frame hGA fun x hx => frB x (dvG_ge32 hx)
      (dvG_not_mem hx) (Or.inl (by have := dvG_lt200 hx; omega))
  have ht2_B : wB dvTmp2 = P.gOff + (P.S + c) * P.cs :=
    (frB dvTmp2 (by decide) (by decide) (by dsimp only [dvTmp2]; omega)).trans vA_t2
  have hAddr0_w : P.gOff + 1 < 2 ^ w := hHalf_w _ (by simp at hcell_0; omega)
  have hHpC_8_w : hpC + 8 < 2 ^ w := by
    have : 8 ≤ 2 * (P.sb + 4) := by omega
    omega
  obtain ⟨wJ, rJ, hevCJ, hrCJ, wJ_lt, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hkeep_BJ⟩ :=
    shiftCopy_stores (R := R) (A := A) (u := u) (Dc := Dc) hw h200 hHpC200 hHpC_8_w hAddr0_w
      (hHalf_w _ hAddr_Sc) (om' := om') wB_lt vB_a2 hGB.gOff_eq hGB.cs_eq ht2_B (rB := rB)
      (rem_step_ok hrem' (rem_sub2 hrA hrB (le_refl _))
        (by
          dsimp only [hExprCost]
          linarith only [Nat.zero_le w]))
  have hJ_a2 : wJ dvAcc2 = hpC :=
    (hkeep_BJ dvAcc2 (by decide) (by dsimp only [dvAcc2]; omega)).trans vB_a2
  have hJ_sb : wJ dvGSb = P.sb :=
    (hkeep_BJ dvGSb (by decide) (by dsimp only [dvGSb]; omega)).trans hGB.sb_eq
  have hJ_g : wJ dvGGOff = P.gOff :=
    (hkeep_BJ dvGGOff (by decide) (by dsimp only [dvGGOff]; omega)).trans hGB.gOff_eq
  have hJ_cs : wJ dvGCs = P.cs :=
    (hkeep_BJ dvGCs (by decide) (by dsimp only [dvGCs]; omega)).trans hGB.cs_eq
  have hkeep_wmB : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * (opsLen + c) ∨ opsPtr + 7 * (opsLen + c + 1) ≤ x) → wB x = wm' x :=
    fun x hx hnot hdo => (frB x hx (fun h => hnot (mem_sub_all h)) (by omega)).trans
      (frA x hx (fun h => hnot (by simp [h])))
  refine ⟨wB, wJ, rJ, fun sTail wK omK rK hs =>
      hMemStmt_seq_eq (by omega) hwm' eA
        (hMemStmt_seq_eq (by omega) wA_lt eB (hevCJ _ wK omK rK hs)),
    rem_sub3 hrA hrB hrCJ (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]),
    by omega, hHpC200, wJ_lt, hJ_a2, hJ_sb, hJ_g, hJ_cs, vB_ol, vB_hp,
    (frB dvTmp1 (by decide) (by decide) (by dsimp only [dvTmp1]; omega)).trans ht1_A,
    (frB dvGLoop (by decide) (by decide) (by dsimp only [dvGLoop]; omega)).trans hloop_A,
    (frB dvGLoopBnd (by decide) (by decide) (by dsimp only [dvGLoopBnd]; omega)).trans
      ((frA dvGLoopBnd (by decide) (by decide)).trans hb'),
    vB_0, vB_1, vB_2, vB_3, vB_4, vB_5, vB_6, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7,
    hkeep_BJ, hkeep_wmB⟩

private lemma shiftCopy_step {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp0 : ℕ} (wm1a : ℕ → ℕ)
    (hR : 1 ≤ P.R) (hR2 : 2 ≤ P.R) (hS1 : 1 ≤ P.S)
    (hCsHalf : P.cs < 2 ^ (w - 1)) (hSbArg : P.sb + 4 < 2 ^ (w - 1))
    (hSizeW : P.gOff + P.size < 2 ^ (w - 1)) (hTagW : tagOff + 6 + P.smax < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + (P.smax + 1)) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 2 * (P.smax + 1) * (P.sb + 4) < 2 ^ w)
    (hOpsHalf : opsLen + (P.smax + 1) < 2 ^ (w - 1)) :
    let keptSC : List ℕ := [dvGLoop, dvGLoopBnd, dvGJ, dvGJBnd, dvTmp1, dvTmp2, dvTmp7,
      dvTmp8, dvAcc2, dvS1OpsLen, dvHeap]
    let prefOps : ℕ → List SymOp := fun c =>
      ((List.range c).map (shiftCopyFCon P)).map fun C => (C.shiftTag tagOff).toSymOp
    let InvSC : ℕ → (ℕ → ℕ) → Prop := fun k w' =>
      k ≤ P.smax + 1 ∧ w' dvGLoopBnd = P.smax + 1 ∧ w' dvGLoop = (P.smax + 1) - k ∧
      w' dvTmp1 = (P.R - 1) * P.S ∧
      GridRegsOK tagOff P w' ∧ w' dvS1OpsPtr = opsPtr ∧
      w' dvS1OpsLen = opsLen + ((P.smax + 1) - k) ∧
      w' dvHeap = hp0 + 2 * ((P.smax + 1) - k) * (P.sb + 4) ∧
      SymOpsMem w' (opsPtr + 7 * opsLen) hp0 (w' dvHeap) (prefOps ((P.smax + 1) - k)) ∧
      (∀ x, 32 ≤ x → x ∉ keptSC →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + ((P.smax + 1) - k)) ≤ x) →
        (x < hp0 ∨ hp0 + 2 * ((P.smax + 1) - k) * (P.sb + 4) ≤ x) → w' x = wm1a x)
    let stepCost := pushOpHdrCost w + 200 * w + 2300 + P.sb * (200 * w + 1200)
    let scBody := mSeqList
      [ hAssign dvTmp2 (eAdd (eV dvGGOff) (eMul (eAdd (eV dvGS) (eV dvGLoop)) (eV dvGCs))),
        hPushOpHdr (eV dvTmp1) (eAdd (eV dvGTagOff) (eAdd (eC 6) (eV dvGLoop)))
          (eAdd (eV dvGSb) (eC 4)),
        hStore (eV dvAcc2) (eV dvGGOff),
        hStore (eAdd (eV dvAcc2) (eC 1)) (eV dvGCs),
        hStore (eAdd (eV dvAcc2) (eC 2)) (eAdd (eV dvGGOff) (eC 1)),
        hStore (eAdd (eV dvAcc2) (eC 3)) (eV dvGCs),
        hStore (eAdd (eV dvAcc2) (eC 4)) (eV dvTmp2),
        hStore (eAdd (eV dvAcc2) (eC 5)) (eV dvGCs),
        hStore (eAdd (eV dvAcc2) (eC 6)) (eAdd (eV dvTmp2) (eC 1)),
        hStore (eAdd (eV dvAcc2) (eC 7)) (eV dvGCs),
        hForRange dvGJ dvGJBnd (eC 0) (eV dvGSb)
          (mSeqList
            [ hStore (eAdd (eV dvAcc2) (eAdd (eC 8) (eMul (eC 2) (eV dvGJ))))
                (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
              hStore (eAdd (eV dvAcc2) (eAdd (eC 9) (eMul (eC 2) (eV dvGJ)))) (eV dvGCs) ]) ]
    ∀ n wm' om' rem', 0 < n → InvSC n wm' → (∀ x, wm' x < 2 ^ w) → stepCost ≤ rem' →
      ∃ wmB omB remB,
        evalMemStmt w R A u Dc scBody wm' om' rem' = some (wmB, omB, remB) ∧
        rem' - stepCost ≤ remB ∧ wmB dvGLoop = wm' dvGLoop ∧
        wmB dvGLoopBnd = wm' dvGLoopBnd ∧
        InvSC (n - 1) (Function.update wmB dvGLoop (wm' dvGLoop + 1)) := by
  intro keptSC prefOps InvSC stepCost scBody
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h9_w : 9 < 2 ^ w := by calc 9 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  have hRS_w : (P.R - 1) * P.S < 2 ^ w := by
    have h1 : (P.R - 1) * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.mul_le_mul_right _ (by omega))
        (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega)))
    dsimp only [GridParams.size] at hSizeW; exact hHalf_w _ (by omega)
  have hSmax1_w : P.smax + 1 < 2 ^ w := by
    have h1 : P.smax < P.R * P.S + P.smax := by
      have : 1 ≤ P.R * P.S := Nat.mul_pos hR hS1; omega
    have h2 : P.R * P.S + P.smax ≤ P.size := by
      dsimp only [GridParams.size]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact hHalf_w _ (by omega)
  intro n wm' om' rem' hn ⟨hn_le, hb', hi', ht1', hG', hOP', hOL', hHp', hops', hoth'⟩
    hwm' hrem'
  let c := (P.smax + 1) - n
  have hc_lt : c < P.smax + 1 := by omega
  let hpC := hp0 + 2 * c * (P.sb + 4)
  have hDisjA : opsPtr + 7 * (opsLen + c + 1) ≤ hpC := by
    have : hp0 ≤ hpC := by dsimp only [hpC]; omega
    omega
  obtain ⟨wB, wJ, rJ, hevAJ, hrAJ, hHpC_w, hHpC200, wJ_lt, hJ_a2, hJ_sb, hJ_g, hJ_cs,
      vB_ol, vB_hp, ht1_B, hloop_B, hlb_B, vB_0, vB_1, vB_2, vB_3, vB_4, vB_5, vB_6,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hkeep_BJ, hkeep_wmB⟩ :=
    shiftCopy_setup (R := R) (A := A) (u := u) (Dc := Dc) hw h200 P hR hR2 hS1 hCsHalf hSbArg
      hSizeW hTagW hOpsDisj hOps200 hHpW hOpsHalf (by omega) (om' := om') hwm' hb' hi' ht1' hG'
      hOP' hOL' hHp' rem' (by
        dsimp only [stepCost] at hrem'
        linarith only [hrem', Nat.zero_le (P.sb * (200 * w + 1200))])
  change hpC + 2 * (P.sb + 4) < 2 ^ w at hHpC_w
  change 200 ≤ hpC at hHpC200
  change wJ dvAcc2 = hpC at hJ_a2
  change ∀ x, 32 ≤ x → (x < hpC ∨ hpC + 8 ≤ x) → wJ x = wB x at hkeep_BJ
  change wB dvHeap = hpC + 2 * (P.sb + 4) at vB_hp
  let innerCost := 200 * w + 1000
  obtain ⟨wK, omK, rK, eK, hrK, hK_args, hK_oth⟩ :=
    shiftCopy_jLoop (R := R) (A := A) (u := u) (Dc := Dc) hw h200 P wJ om'
      hR hR2 hS1 hCsHalf hSbArg hSizeW hHpC200 hHpC_w wJ_lt hJ_a2 hJ_sb hJ_g hJ_cs rJ
      (rem_step_ok hrem' hrAJ
        (by
          have hmulJ : (P.sb - 0) * ((200 * w + 1000) + 174) ≤ P.sb * (200 * w + 1200) := by
            rw [Nat.sub_zero]; exact Nat.mul_le_mul_left _ (by omega)
          dsimp only [stepCost]
          linarith only [hmulJ, Nat.zero_le w]))
  have hkeep_JK : ∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] →
    (x < hpC + 8 ∨ hpC + 2 * (P.sb + 4) ≤ x) →
      wK x = wJ x := fun x hx hnot hdh => hK_oth x hx hnot (by omega)
  have hkeep_BK : ∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] → (x < hpC ∨ hpC + 2 * (P.sb + 4) ≤ x) →
      wK x = wB x := fun x hx hnot hdh =>
    (hkeep_JK x hx hnot (by omega)).trans (hkeep_BJ x hx (by omega))
  have hkeep_wmK : ∀ x, 32 ≤ x → x ∉ keptSC →
      (x < opsPtr + 7 * (opsLen + c) ∨ opsPtr + 7 * (opsLen + c + 1) ≤ x) →
      (x < hpC ∨ hpC + 2 * (P.sb + 4) ≤ x) → wK x = wm' x := fun x hx hnot hdo hdh =>
    (hkeep_BK x hx (fun h => hnot (by dsimp only [keptSC]; exact mem_sub_all h)) (by omega)).trans
      (hkeep_wmB x hx (fun h => hnot (by dsimp only [keptSC]; exact mem_sub_all h)) hdo)
  have hev_all : evalMemStmt w R A u Dc scBody wm' om' rem' = some (wK, omK, rK) :=
    hevAJ _ wK omK rK eK
  have hK_ol : wK dvS1OpsLen = opsLen + (c + 1) :=
    (hkeep_BK dvS1OpsLen (by decide) (by decide) (by dsimp only [dvS1OpsLen]; omega)).trans vB_ol
  have hK_hp : wK dvHeap = hp0 + 2 * (c + 1) * (P.sb + 4) := by
    rw [hkeep_BK dvHeap (by decide) (by decide) (by dsimp only [dvHeap]; omega), vB_hp]
    dsimp only [hpC]; ring
  have hK_loop : wK dvGLoop = c :=
    (hkeep_BK dvGLoop (by decide) (by decide) (by dsimp only [dvGLoop]; omega)).trans hloop_B
  have hK_lb : wK dvGLoopBnd = P.smax + 1 :=
    (hkeep_BK dvGLoopBnd (by decide) (by decide) (by dsimp only [dvGLoopBnd]; omega)).trans hlb_B
  let opC := ((shiftCopyFCon P c).shiftTag tagOff).toSymOp
  have hOpC_mem : SymOpMem wK (opsPtr + 7 * (opsLen + c)) opC hpC (hpC + 2 * (P.sb + 4)) :=
    shiftCopy_opMem P
      (fun x hx1 hx2 => hkeep_BK x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)))
      (fun x hx1 hx2 => hkeep_JK x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)))
      vB_0 vB_1 vB_2 vB_3 vB_4 vB_5 vB_6 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hK_args
  have hPref_eq : prefOps (c + 1) = prefOps c ++ [opC] := by
    dsimp only [prefOps, opC]; rw [List.range_succ, List.map_append, List.map_append]
    rfl
  have hPre_f : SymOpsMem wK (opsPtr + 7 * opsLen) hp0 hpC (prefOps c) := by
    rw [hHp'] at hops'
    refine symOpsMem_frame hops' ?_ ?_
    · intro x hx1 hx2
      have hlen : (prefOps c).length = c := by simp [prefOps]
      rw [hlen] at hx2
      exact hkeep_wmK x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))
    · intro x hx1 hx2
      exact hkeep_wmK x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inr (by omega)) (Or.inl hx2)
  have hAll_ops : SymOpsMem wK (opsPtr + 7 * opsLen) hp0 (wK dvHeap) (prefOps (c + 1)) := by
    rw [hPref_eq, hK_hp]
    refine symOpsMem_snoc hPre_f ?_ (by dsimp only [hpC]; omega)
      (by
        dsimp only [hpC]
        have : 2 * (c + 1) * (P.sb + 4) = 2 * c * (P.sb + 4) + 2 * (P.sb + 4) := by ring
        omega)
    have hlen : (prefOps c).length = c := by simp [prefOps]
    rw [hlen, show opsPtr + 7 * opsLen + 7 * c = opsPtr + 7 * (opsLen + c) by omega]
    exact symOpMem_mono le_rfl (by
      dsimp only [hpC]
      have : 2 * (c + 1) * (P.sb + 4) = 2 * c * (P.sb + 4) + 2 * (P.sb + 4) := by ring
      omega) hOpC_mem
  have heq_sub : (P.smax + 1) - (n - 1) = c + 1 := by omega
  have hmulJ : (P.sb - 0) * (innerCost + 174) ≤ P.sb * (200 * w + 1200) := by
    rw [Nat.sub_zero]; exact Nat.mul_le_mul_left _ (by dsimp only [innerCost]; omega)
  refine ⟨wK, omK, rK, hev_all,
    rem_sub2 hrAJ hrK
      (by
        dsimp only [innerCost] at hmulJ
        dsimp only [stepCost]; linarith only [hmulJ, Nat.zero_le w]),
    hK_loop.trans hi'.symm, hK_lb.trans hb'.symm, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by decide)]; exact hK_lb
  · rw [Function.update_self, hi']; exact heq_sub.symm
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep_BK dvTmp1 (by decide) (by decide) (by dsimp only [dvTmp1]; omega)).trans ht1_B
  · exact gridRegsOK_of_frame hG' fun x hx => by
      rw [Function.update_of_ne (dvG_ne hx)]
      have hxl := dvG_lt200 hx
      exact hkeep_wmK x (dvG_ge32 hx) (dvG_not_mem hx) (Or.inl (by omega))
        (Or.inl (by omega))
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep_wmK dvS1OpsPtr (by decide) (by decide) (by dsimp only [dvS1OpsPtr]; omega)
      (by dsimp only [dvS1OpsPtr]; omega)).trans hOP'
  · rw [Function.update_of_ne (by decide), heq_sub]; exact hK_ol
  · rw [Function.update_of_ne (by decide), heq_sub]; exact hK_hp
  · rw [Function.update_of_ne (by decide), heq_sub]
    refine symOpsMem_frame hAll_ops ?_ ?_
    · intro x hx1 hx2; rw [Function.update_of_ne (by dsimp only [dvGLoop]; omega)]
    · intro x hx1 hx2; rw [Function.update_of_ne (by dsimp only [dvGLoop]; omega)]
  · intro x hx hnot hdo hdh
    have hnl : x ≠ dvGLoop := fun h => hnot (by simp [keptSC, h])
    rw [Function.update_of_ne hnl]
    have h1 := hkeep_wmK x hx hnot
      (by rcases hdo with hdo | hdo
          · exact Or.inl (by linarith only [hdo, Nat.zero_le c])
          · exact Or.inr (by rw [heq_sub, Nat.mul_add] at hdo; omega))
      (by rcases hdh with hdh | hdh
          · exact Or.inl (by dsimp only [hpC]; omega)
          · exact Or.inr (by
              dsimp only [hpC]; rw [heq_sub] at hdh
              have : 2 * (c + 1) * (P.sb + 4) =
                2 * c * (P.sb + 4) + 2 * (P.sb + 4) := by
                ring
              omega))
    exact h1.trans (hoth' x hx hnot
      (by rcases hdo with hdo | hdo
          · exact Or.inl hdo
          · exact Or.inr (by rw [heq_sub, Nat.mul_add] at hdo; omega))
      (by rcases hdh with hdh | hdh
          · exact Or.inl hdh
          · exact Or.inr (by
              rw [heq_sub] at hdh
              have hmul : 2 * (c + 1) * (P.sb + 4) =
                2 * c * (P.sb + 4) + 2 * (P.sb + 4) := by
                ring
              dsimp only [c] at hdh hmul
              omega)))

lemma evalMemStmt_hS1EmitGridShiftCopy {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp0 : ℕ}
    (hR : 1 ≤ P.R) (hCsHalf : P.cs < 2 ^ (w - 1)) (hSbArg : P.sb + 4 < 2 ^ (w - 1))
    (hSizeW : P.gOff + P.size < 2 ^ (w - 1)) (hTagW : tagOff + 6 + P.smax < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + (P.smax + 1)) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 2 * (P.smax + 1) * (P.sb + 4) < 2 ^ w)
    (hOpsHalf : opsLen + (P.smax + 1) < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hG : GridRegsOK tagOff P wm)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : s1EmitGridShiftCopyCost P.sb P.smax w ≤ rem) :
    let scFc := ((List.range (P.smax + 1)).map (shiftCopyFCon P)).filter
      fun C => decide (0 < C.count)
    let ops := scFc.map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1EmitGridShiftCopy wm om rem = some (wm', om, rem') ∧
      rem - s1EmitGridShiftCopyCost P.sb P.smax w ≤ rem' ∧
      ops.length ≤ P.smax + 1 ∧ wm' dvS1OpsLen = opsLen + ops.length ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + 2 * (P.smax + 1) * (P.sb + 4) ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (wm' dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvGLoop, dvGLoopBnd, dvGJ, dvGJBnd, dvTmp1, dvTmp2, dvTmp7, dvTmp8,
        dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + (P.smax + 1)) ≤ x) →
        (x < hp0 ∨ hp0 + 2 * (P.smax + 1) * (P.sb + 4) ≤ x) → wm' x = wm x) := by
  intro scFc ops
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h9_w : 9 < 2 ^ w := by calc 9 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  have hS_half : P.S < 2 ^ (w - 1) := by
    have : P.S ≤ P.R * P.S := Nat.le_mul_of_pos_left _ hR
    have : P.R * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hSmax_half : P.smax < 2 ^ (w - 1) := by
    have : P.smax ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hSmax1_w : P.smax + 1 < 2 ^ w := by
    have : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
    omega
  have hR_w : P.R < 2 ^ w := by rw [← hG.R_eq]; exact hwm dvGR
  have hRS_w : (P.R - 1) * P.S < 2 ^ w := by
    by_cases hs0 : P.S = 0
    · simp [hs0]
    · have h1 : (P.R - 1) * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
        le_trans (Nat.mul_le_mul_right _ (by omega)) (le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_right _ (by omega)))
      exact hHalf_w _ (by dsimp only [GridParams.size] at hSizeW; omega)
  have he1 : evalHExpr w R A Dc wm (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) =
      some ((P.R - 1) * P.S) :=
    evalHExpr_mul (hExpr_sub_eq (emit_eV hG.R_eq) (evalHExpr_const h1_w) hR hR_w)
      (emit_eV hG.S_eq) hRS_w hS_half
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_t1, hfr1⟩ :=
    evalMemStmt_hAssign (dst := dvTmp1) (e := eMul (eSub (eV dvGR) (eC 1)) (eV dvGS))
      (om := om) (rem := rem) (by omega) (by decide) ⟨⟨(dv200 h200), trivial⟩,
      (dv200 h200)⟩ hwm (by repeat first | exact trivial | constructor) he1
      (by dsimp only [hExprCost, s1EmitGridShiftCopyCost] at *; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hG1 : GridRegsOK tagOff P wm1 :=
    gridRegsOK_of_frame hG fun x hx => hfr1 x (dvG_ge32 hx) (dvG_ne hx)
  have hOP1 : wm1 dvS1OpsPtr = opsPtr := (hfr1 dvS1OpsPtr (by decide) (by decide)).trans hOP
  have hOL1 : wm1 dvS1OpsLen = opsLen := (hfr1 dvS1OpsLen (by decide) (by decide)).trans hOL
  have hHp1 : wm1 dvHeap = hp0 := (hfr1 dvHeap (by decide) (by decide)).trans hHp
  obtain ⟨wm2, rem2, hev2, hrem2, hv2_len, hv2_ol, hv2_hp_lo, hv2_hp_hi, hops2, hfr2⟩ :
      ∃ wm2 rem2,
        evalMemStmt w R A u Dc
          (hIfZero (eV dvTmp1) .nop
            (hForRange dvGLoop dvGLoopBnd (eC 0) (eAdd (eV dvGSmax) (eC 1))
              (mSeqList
                [ hAssign dvTmp2
                    (eAdd (eV dvGGOff) (eMul (eAdd (eV dvGS) (eV dvGLoop)) (eV dvGCs))),
                  hPushOpHdr (eV dvTmp1)
                    (eAdd (eV dvGTagOff) (eAdd (eC 6) (eV dvGLoop)))
                    (eAdd (eV dvGSb) (eC 4)),
                  hStore (eV dvAcc2) (eV dvGGOff),
                  hStore (eAdd (eV dvAcc2) (eC 1)) (eV dvGCs),
                  hStore (eAdd (eV dvAcc2) (eC 2)) (eAdd (eV dvGGOff) (eC 1)),
                  hStore (eAdd (eV dvAcc2) (eC 3)) (eV dvGCs),
                  hStore (eAdd (eV dvAcc2) (eC 4)) (eV dvTmp2),
                  hStore (eAdd (eV dvAcc2) (eC 5)) (eV dvGCs),
                  hStore (eAdd (eV dvAcc2) (eC 6)) (eAdd (eV dvTmp2) (eC 1)),
                  hStore (eAdd (eV dvAcc2) (eC 7)) (eV dvGCs),
                  hForRange dvGJ dvGJBnd (eC 0) (eV dvGSb)
                    (mSeqList
                      [ hStore (eAdd (eV dvAcc2) (eAdd (eC 8) (eMul (eC 2) (eV dvGJ))))
                          (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
                        hStore (eAdd (eV dvAcc2) (eAdd (eC 9) (eMul (eC 2) (eV dvGJ))))
                          (eV dvGCs) ]) ])))
          wm1 om rem1 = some (wm2, om, rem2) ∧
        rem1 - (300 + (P.smax + 1) * (pushOpHdrCost w + 200 * w + 2500 +
          P.sb * (200 * w + 1200))) ≤ rem2 ∧
        ops.length ≤ P.smax + 1 ∧ wm2 dvS1OpsLen = opsLen + ops.length ∧
        hp0 ≤ wm2 dvHeap ∧ wm2 dvHeap ≤ hp0 + 2 * (P.smax + 1) * (P.sb + 4) ∧
        SymOpsMem wm2 (opsPtr + 7 * opsLen) hp0 (wm2 dvHeap) ops ∧
        (∀ x, 32 ≤ x → x ∉ [dvGLoop, dvGLoopBnd, dvGJ, dvGJBnd, dvTmp1, dvTmp2, dvTmp7,
          dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
          (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + (P.smax + 1)) ≤ x) →
          (x < hp0 ∨ hp0 + 2 * (P.smax + 1) * (P.sb + 4) ≤ x) → wm2 x = wm1 x) := by
    refine evalMemStmt_hIfZero_ex (e := eV dvTmp1) (om := om) (rem := rem1)
      (by omega) (by decide) (dv200 h200) hwm1_lt trivial
      (emit_eV hv1_t1)
      (by dsimp only [hExprCost, s1EmitGridShiftCopyCost] at *; omega)
      (fun h0 wm1a rem1a hfa hlt1a hr_b => ?_) (fun hne wm1a rem1a hfa hlt1a hr_b => ?_)
    · have hzero : (P.R - 1) * P.S = 0 := by omega
      have hfilt : scFc = [] := by
        dsimp only [scFc]; rw [List.filter_eq_nil_iff]
        intro C hC; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hC
        simp [shiftCopyFCon, hzero]
      have hops_e : ops = [] := by simp [ops, hfilt]
      refine ⟨wm1a, rem1a, evalMemStmt_nop, by dsimp only [hExprCost] at *; omega, by simp [hops_e],
        (hfa dvS1OpsLen (by decide)).trans (by simp [hOL1, hops_e]),
        le_of_eq ((hfa dvHeap (by decide)).trans hHp1).symm,
        by rw [(hfa dvHeap (by decide)).trans hHp1]; omega,
        by rw [hops_e]; exact symOpsMem_nil _ _ _ _, fun x hx _ _ _ => hfa x hx⟩
    · have hR2 : 2 ≤ P.R := by by_cases h : P.R = 1 <;> [simp [h] at hne; omega]
      have hS1 : 1 ≤ P.S := by by_cases h : P.S = 0 <;> [simp [h] at hne; omega]
      have hfilt : scFc = (List.range (P.smax + 1)).map (shiftCopyFCon P) := by
        dsimp only [scFc]; rw [List.filter_eq_self]
        intro C hC; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hC
        simp [shiftCopyFCon]; omega
      have hops_eq : ops = ((List.range (P.smax + 1)).map (shiftCopyFCon P)).map
          fun C => (C.shiftTag tagOff).toSymOp := by simp [ops, hfilt]
      have hG1a : GridRegsOK tagOff P wm1a :=
        gridRegsOK_of_frame hG1 fun x hx => hfa x (dvG_ge32 hx)
      have hOP1a : wm1a dvS1OpsPtr = opsPtr := (hfa dvS1OpsPtr (by decide)).trans hOP1
      have hOL1a : wm1a dvS1OpsLen = opsLen := (hfa dvS1OpsLen (by decide)).trans hOL1
      have hHp1a : wm1a dvHeap = hp0 := (hfa dvHeap (by decide)).trans hHp1
      have ht1_1a : wm1a dvTmp1 = (P.R - 1) * P.S := (hfa dvTmp1 (by decide)).trans hv1_t1
      let keptSC : List ℕ := [dvGLoop, dvGLoopBnd, dvGJ, dvGJBnd, dvTmp1, dvTmp2, dvTmp7,
        dvTmp8, dvAcc2, dvS1OpsLen, dvHeap]
      let prefOps : ℕ → List SymOp := fun c =>
        ((List.range c).map (shiftCopyFCon P)).map fun C => (C.shiftTag tagOff).toSymOp
      let InvSC : ℕ → (ℕ → ℕ) → Prop := fun k w' =>
        k ≤ P.smax + 1 ∧ w' dvGLoopBnd = P.smax + 1 ∧ w' dvGLoop = (P.smax + 1) - k ∧
        w' dvTmp1 = (P.R - 1) * P.S ∧
        GridRegsOK tagOff P w' ∧ w' dvS1OpsPtr = opsPtr ∧
        w' dvS1OpsLen = opsLen + ((P.smax + 1) - k) ∧
        w' dvHeap = hp0 + 2 * ((P.smax + 1) - k) * (P.sb + 4) ∧
        SymOpsMem w' (opsPtr + 7 * opsLen) hp0 (w' dvHeap) (prefOps ((P.smax + 1) - k)) ∧
        (∀ x, 32 ≤ x → x ∉ keptSC →
          (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + ((P.smax + 1) - k)) ≤ x) →
          (x < hp0 ∨ hp0 + 2 * ((P.smax + 1) - k) * (P.sb + 4) ≤ x) → w' x = wm1a x)
      let stepCost := pushOpHdrCost w + 200 * w + 2300 + P.sb * (200 * w + 1200)
      have hInv_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvSC n w1 → InvSC n w2 := by
        intro n w1 w2 heq ⟨hn, hb, hi, ht1, hg, hop, hol, hhp, hops_m, hoth⟩
        refine ⟨hn, (heq dvGLoopBnd (by decide)).symm.trans hb,
          (heq dvGLoop (by decide)).symm.trans hi, (heq dvTmp1 (by decide)).symm.trans ht1,
          gridRegsOK_of_frame hg (fun x hx => (heq x (dvG_ge32 hx)).symm),
          (heq dvS1OpsPtr (by decide)).symm.trans hop, (heq dvS1OpsLen (by decide)).symm.trans hol,
          (heq dvHeap (by decide)).symm.trans hhp, ?_,
          fun x hx hnot hdo hdh => (heq x hx).symm.trans (hoth x hx hnot hdo hdh)⟩
        rw [← heq dvHeap (by decide)]
        exact symOpsMem_frame hops_m (fun x _ _ => (heq x (by omega)).symm)
          (fun x _ _ => (heq x (by omega)).symm)
      have hInv_init : ∀ w1, (∀ x, 32 ≤ x → w1 x =
          Function.update (Function.update wm1a dvGLoop 0) dvGLoopBnd (P.smax + 1) x) →
          InvSC (P.smax + 1 - 0) w1 := by
        intro w1 h1
        have hup : ∀ x, x ∉ [dvGLoop, dvGLoopBnd] → 32 ≤ x → w1 x = wm1a x := by
          intro x hnot hx
          have hnb : x ≠ dvGLoopBnd := fun h => hnot (by simp [h])
          have hni : x ≠ dvGLoop := fun h => hnot (by simp [h])
          rw [h1 x hx, Function.update_of_ne hnb, Function.update_of_ne hni]
        refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx hnot _ _ => hup x (fun h =>
            hnot (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with h | h <;> simp [keptSC, h])) hx⟩
        · rw [h1 dvGLoopBnd (by decide), Function.update_self]
        · rw [h1 dvGLoop (by decide), Function.update_of_ne (by decide), Function.update_self]
          omega
        · rw [hup dvTmp1 (by decide) (by decide)]; exact ht1_1a
        · exact gridRegsOK_of_frame hG1a fun x hx => hup x (dvG_not_mem hx) (dvG_ge32 hx)
        · rw [hup dvS1OpsPtr (by decide) (by decide)]; exact hOP1a
        · rw [hup dvS1OpsLen (by decide) (by decide), hOL1a]; simp
        · rw [hup dvHeap (by decide) (by decide), hHp1a]; simp
        · have h0eq : P.smax + 1 - (P.smax + 1 - 0) = 0 := by omega
          rw [h0eq]; simpa [prefOps] using symOpsMem_nil w1 _ _ _
      have hInv_lo : ∀ n w', InvSC n w' → w' dvGLoopBnd = P.smax + 1 ∧
          w' dvGLoop = (P.smax + 1) - n ∧ (0 < n → w' dvGLoop < P.smax + 1) :=
        fun n w' ⟨hn, hb, hi, _, _, _, _, _, _, _⟩ => ⟨hb, hi, fun h0 => by omega⟩
      let scBody := mSeqList
        [ hAssign dvTmp2 (eAdd (eV dvGGOff) (eMul (eAdd (eV dvGS) (eV dvGLoop)) (eV dvGCs))),
          hPushOpHdr (eV dvTmp1) (eAdd (eV dvGTagOff) (eAdd (eC 6) (eV dvGLoop)))
            (eAdd (eV dvGSb) (eC 4)),
          hStore (eV dvAcc2) (eV dvGGOff),
          hStore (eAdd (eV dvAcc2) (eC 1)) (eV dvGCs),
          hStore (eAdd (eV dvAcc2) (eC 2)) (eAdd (eV dvGGOff) (eC 1)),
          hStore (eAdd (eV dvAcc2) (eC 3)) (eV dvGCs),
          hStore (eAdd (eV dvAcc2) (eC 4)) (eV dvTmp2),
          hStore (eAdd (eV dvAcc2) (eC 5)) (eV dvGCs),
          hStore (eAdd (eV dvAcc2) (eC 6)) (eAdd (eV dvTmp2) (eC 1)),
          hStore (eAdd (eV dvAcc2) (eC 7)) (eV dvGCs),
          hForRange dvGJ dvGJBnd (eC 0) (eV dvGSb)
            (mSeqList
              [ hStore (eAdd (eV dvAcc2) (eAdd (eC 8) (eMul (eC 2) (eV dvGJ))))
                  (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
                hStore (eAdd (eV dvAcc2) (eAdd (eC 9) (eMul (eC 2) (eV dvGJ)))) (eV dvGCs) ]) ]
      have hStep := shiftCopy_step (R := R) (A := A) (u := u) (Dc := Dc) hw P wm1a
        hR hR2 hS1 hCsHalf hSbArg hSizeW hTagW hOpsDisj hOps200 hHpW hOpsHalf
      have hmulSC : (P.smax + 1 - 0) * (stepCost + 174) ≤
          (P.smax + 1) * (pushOpHdrCost w + 200 * w + 2500 + P.sb * (200 * w + 1200)) := by
        rw [Nat.sub_zero]; exact Nat.mul_le_mul_left _ (by dsimp only [stepCost]; omega)
      obtain ⟨wF, omF, rF, eF, hrF, hInvF⟩ :=
        evalMemStmt_hForRange_run (by omega) dvGLoop dvGLoopBnd (dv200 h200)
          (dv200 h200) (by decide) (eC 0) (eAdd (eV dvGSmax) (eC 1)) scBody stepCost
          (by decide) (by decide) trivial ⟨(dv200 h200), trivial⟩ wm1a om rem1a
          0 (P.smax + 1) hlt1a trivial (emit_eC (by omega))
          (fun w1 h1 => ⟨⟨trivial, trivial⟩,
            evalHExpr_add (emit_eV ((h1 dvGSmax (by decide) (by decide)).trans
            hG1a.smax_eq)) (evalHExpr_const h1_w) hSmax1_w⟩)
          (by omega) hSmax1_w InvSC hInv_fr hInv_init hInv_lo hStep
          (rem_step_ok hrem (rem_sub2 hrem1 hr_b (le_refl _))
            (by
              dsimp only [s1EmitGridShiftCopyCost, hExprCost]
              linarith only [hmulSC, Nat.zero_le w]))
      have homF : omF = om := evalMemStmt_om_eq (by omega) rem1a _ wm1a om wF omF rF rfl eF
      rw [homF] at eF
      rcases hInvF with ⟨_, _, _, _, _, _, hF_ol, hF_hp, hF_ops, hF_oth⟩
      rw [Nat.sub_zero] at hF_ol hF_hp hF_ops hF_oth
      have hops_len : ops.length = P.smax + 1 := by simp [hops_eq]
      refine ⟨wF, rF, eF,
        rem_sub2 hr_b hrF (by dsimp only [hExprCost]; linarith only [hmulSC]), by omega,
        by rw [hops_len]; exact hF_ol, by rw [hF_hp]; omega, by rw [hF_hp],
        by simpa [prefOps, hops_eq] using hF_ops, fun x hx hnot hdo hdh => ?_⟩
      exact (hF_oth x hx (fun h => hnot (by dsimp only [keptSC] at h; exact h))
        (by rcases hdo with h | h <;> simp [h]) (by rcases hdh with h | h <;>
        simp [h])).trans (hfa x hx)
  refine ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm hev1 hev2,
    rem_sub2 hrem1 hrem2
      (by dsimp only [hExprCost, s1EmitGridShiftCopyCost]; linarith only [Nat.zero_le w]),
    hv2_len, hv2_ol, hv2_hp_lo, hv2_hp_hi, hops2, fun x hx hnot hdo hdh => ?_⟩
  exact (hfr2 x hx hnot hdo hdh).trans (hfr1 x hx (fun h => hnot (by simp [h])))

private lemma scSeed_jStep {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    (P : GridParams) {hp0 : ℕ} (wB : ℕ → ℕ)
    (hCsHalf : P.cs < 2 ^ (w - 1)) (hScArgs : 2 * P.sb + 1 < 2 ^ (w - 1))
    (hSizeW : P.gOff + P.size < 2 ^ (w - 1)) (hG3sb : P.gOff + P.cs ≤ P.gOff + P.size)
    (hShOff_w : P.shOff + P.sb < 2 ^ (w - 1))
    (hHp200 : 200 ≤ hp0) (hHpW : hp0 + 4 * P.sb < 2 ^ w) :
    let InvJ : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
      m ≤ P.sb ∧ w' dvGJBnd = P.sb ∧ w' dvGJ = P.sb - m ∧
      w' dvAcc2 = hp0 ∧ w' dvGGOff = P.gOff ∧ w' dvTmp2 = P.S * P.cs ∧
      w' dvGSb = P.sb ∧ w' dvGShOff = P.shOff ∧ w' dvGShStr = P.shStr ∧
      (∀ j < P.sb - m,
        w' (hp0 + 2 * j) = P.gOff + 3 + j ∧ w' (hp0 + 2 * j + 1) = P.S * P.cs ∧
        w' (hp0 + 2 * (P.sb + j)) = P.shOff + j ∧ w' (hp0 + 2 * (P.sb + j) + 1) = P.shStr) ∧
      (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] → (x < hp0 ∨ hp0 + 4 * P.sb ≤ x) → w' x = wB x)
    let innerCost := 300 * w + 1450
    let jBody := mSeqList
      [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvGJ)))
          (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
        hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvGJ)) (eC 1))) (eV dvTmp2),
        hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eV dvGSb) (eV dvGJ))))
          (eAdd (eV dvGShOff) (eV dvGJ)),
        hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eV dvGSb) (eV dvGJ))) (eC 1)))
          (eV dvGShStr) ]
    ∀ m w' omJ remJ, 0 < m → InvJ m w' → (∀ x, w' x < 2 ^ w) → innerCost ≤ remJ →
      ∃ wJ' omJ' remJ',
        evalMemStmt w R A u Dc jBody w' omJ remJ = some (wJ', omJ', remJ') ∧
        remJ - innerCost ≤ remJ' ∧ wJ' dvGJ = w' dvGJ ∧ wJ' dvGJBnd = w' dvGJBnd ∧
        InvJ (m - 1) (Function.update wJ' dvGJ (w' dvGJ + 1)) := by
  intro InvJ innerCost jBody
  have h200 : 200 ≤ 2 ^ w := by omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  intro m w' omJ remJ hm ⟨hm_le, hjb, hji, hja2, hjg, hjt2, hjsb, hjsho, hjshs, hjargs,
    hjoth⟩ hw' hremJ
  let j := P.sb - m
  have hj_lt : j < P.sb := by omega
  have hj_half : j < 2 ^ (w - 1) := by omega
  have h2j_w : 2 * j < 2 ^ w := by omega
  have hsbj_half : P.sb + j < 2 ^ (w - 1) := by omega
  have h2sbj_w : 2 * (P.sb + j) < 2 ^ w := by omega
  have he1a : evalHExpr w R A Dc w' (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvGJ))) =
      some (hp0 + 2 * j) :=
    evalHExpr_add (emit_eV hja2) (evalHExpr_mul (evalHExpr_const h2_w)
      (emit_eV hji) h2j_w hj_half) (by omega)
  have he1b : evalHExpr w R A Dc w' (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))) =
      some (P.gOff + (3 + j)) :=
    evalHExpr_add (emit_eV hjg) (evalHExpr_add (emit_eC (by omega))
      (emit_eV hji) (hHalf_w _ (by dsimp only [GridParams.cs] at hCsHalf; omega)))
      (hHalf_w _ (by dsimp only [GridParams.cs] at hCsHalf hG3sb ⊢; omega))
  obtain ⟨w1, r1, e1, hr1, v1, fr1⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eMul (eC 2) (eV dvGJ)))
      (valE := eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ)))
      (om := omJ) (rem := remJ) (by omega) (by decide) (by decide)
      ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩
      ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩ hw'
      (by repeat first | exact trivial | constructor)
      (by repeat first | exact trivial | constructor) he1a he1b
      (by dsimp only [hExprCost, innerCost] at hremJ ⊢; linarith only [hremJ, Nat.zero_le w])
  have w1_lt := (evalMemStmt_props w R A u Dc (by omega) remJ _ w' omJ w1 omJ r1 e1 hw').2
  have fr1' : ∀ x, 32 ≤ x → x ≠ hp0 + 2 * j → w1 x = w' x := fr1
  have he2a : evalHExpr w R A Dc w1
      (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvGJ)) (eC 1))) =
      some (hp0 + (2 * j + 1)) :=
    evalHExpr_add (emit_eV ((fr1' dvAcc2 (by decide) (dvNeAdd hHp200)).trans
          hja2)) (evalHExpr_add (evalHExpr_mul (evalHExpr_const h2_w) (emit_eV
          ((fr1' dvGJ (by decide) (dvNeAdd hHp200)).trans
          hji)) h2j_w hj_half)
      (evalHExpr_const h1_w) (by omega)) (by omega)
  obtain ⟨w2, r2, e2, hr2, v2, fr2⟩ :=
    evalMemStmt_hStore
      (addrE := eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvGJ)) (eC 1)))
      (valE := eV dvTmp2) (om := omJ) (rem := r1) (by omega) (by decide) (by decide)
      ⟨(dv200 h200), ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩
      (dv200 h200) w1_lt ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩ trivial he2a
      (emit_eV ((fr1' dvTmp2 (by decide) (dvNeAdd hHp200)).trans hjt2))
      (rem_step_ok hremJ hr1 (by
          dsimp only [hExprCost, innerCost]
          linarith only [Nat.zero_le w]))
  have w2_lt := (evalMemStmt_props w R A u Dc (by omega) r1 _ w1 omJ w2 omJ r2 e2 w1_lt).2
  have hkeep12 : ∀ x, 32 ≤ x → x ≠ hp0 + 2 * j → x ≠ hp0 + (2 * j + 1) → w2 x = w' x :=
    fun x hx h1 h2 => (fr2 x hx h2).trans (fr1' x hx h1)
  have he3a : evalHExpr w R A Dc w2
      (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eV dvGSb) (eV dvGJ)))) =
      some (hp0 + 2 * (P.sb + j)) :=
    evalHExpr_add (emit_eV ((hkeep12 dvAcc2 (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)).trans
      hja2)) (evalHExpr_mul (evalHExpr_const h2_w) (evalHExpr_add
      (emit_eV ((hkeep12 dvGSb (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)).trans
      hjsb)) (emit_eV ((hkeep12 dvGJ (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)).trans
      hji)) (hHalf_w _ hsbj_half))
      h2sbj_w hsbj_half) (by omega)
  have he3b : evalHExpr w R A Dc w2 (eAdd (eV dvGShOff) (eV dvGJ)) = some (P.shOff + j) :=
    evalHExpr_add (emit_eV ((hkeep12 dvGShOff (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)).trans
      hjsho)) (emit_eV ((hkeep12 dvGJ (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hji))
      (hHalf_w _ (by omega))
  obtain ⟨w3, r3, e3, hr3, v3, fr3⟩ :=
    evalMemStmt_hStore
      (addrE := eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eV dvGSb) (eV dvGJ))))
      (valE := eAdd (eV dvGShOff) (eV dvGJ)) (om := omJ) (rem := r2)
      (by omega) (by decide) (by decide)
      ⟨(dv200 h200), ⟨trivial, ⟨(dv200 h200), (dv200 h200)⟩⟩⟩
      ⟨(dv200 h200), (dv200 h200)⟩ w2_lt
      (by repeat first | exact trivial | constructor)
      (by repeat first | exact trivial | constructor) he3a he3b
      (rem_step_ok hremJ (rem_sub2 hr1 hr2 (le_refl _))
      (by
          dsimp only [hExprCost, innerCost]
          linarith only [Nat.zero_le w]))
  have w3_lt := (evalMemStmt_props w R A u Dc (by omega) r2 _ w2 omJ w3 omJ r3 e3 w2_lt).2
  have hkeep13 : ∀ x, 32 ≤ x → x ≠ hp0 + 2 * j → x ≠ hp0 + (2 * j + 1) →
      x ≠ hp0 + 2 * (P.sb + j) → w3 x = w' x :=
    fun x hx h1 h2 h3 => (fr3 x hx h3).trans (hkeep12 x hx h1 h2)
  have he4a : evalHExpr w R A Dc w3
      (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eV dvGSb) (eV dvGJ))) (eC 1))) =
      some (hp0 + (2 * (P.sb + j) + 1)) :=
    evalHExpr_add
      (emit_eV ((hkeep13 dvAcc2 (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
        (dvNeAdd hHp200)).trans
      hja2)) (evalHExpr_add (evalHExpr_mul (evalHExpr_const h2_w)
      (evalHExpr_add
        (emit_eV ((hkeep13 dvGSb (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
        (dvNeAdd hHp200)).trans
        hjsb)) (emit_eV ((hkeep13 dvGJ (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
        (dvNeAdd hHp200)).trans
        hji)) (hHalf_w _ hsbj_half)) h2sbj_w hsbj_half)
      (evalHExpr_const h1_w) (by omega)) (by omega)
  obtain ⟨w4, r4, e4, hr4, v4, fr4⟩ :=
    evalMemStmt_hStore
      (addrE := eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eV dvGSb) (eV dvGJ))) (eC 1)))
      (valE := eV dvGShStr) (om := omJ) (rem := r3) (by omega) (by decide) (by decide)
      ⟨(dv200 h200), ⟨⟨trivial, ⟨(dv200 h200),
        (dv200 h200)⟩⟩, trivial⟩⟩ (dv200 h200) w3_lt
      ⟨trivial, ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩⟩ trivial he4a
      (emit_eV ((hkeep13 dvGShStr (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
        (dvNeAdd hHp200)).trans
        hjshs)) (rem_step_ok hremJ (rem_sub3 hr1 hr2 hr3 (le_refl _))
      (by
          dsimp only [hExprCost, innerCost]
          linarith only [Nat.zero_le w]))
  have hkeep14 : ∀ x, 32 ≤ x → x ≠ hp0 + 2 * j → x ≠ hp0 + (2 * j + 1) →
      x ≠ hp0 + 2 * (P.sb + j) → x ≠ hp0 + (2 * (P.sb + j) + 1) → w4 x = w' x :=
    fun x hx h1 h2 h3 h4 => (fr4 x hx h4).trans (hkeep13 x hx h1 h2 h3)
  have hev_j := hMemStmt_seq_eq (by omega) hw' e1 (hMemStmt_seq_eq (by omega) w1_lt e2
    (hMemStmt_seq_eq (by omega) w2_lt e3 e4))
  refine ⟨w4, omJ, r4, hev_j, rem_sub2 (rem_sub3 hr1 hr2 hr3 (le_refl _)) hr4
      (by
        dsimp only [hExprCost, innerCost]
        linarith only [Nat.zero_le w]),
    (hkeep14 dvGJ (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)),
    (hkeep14 dvGJBnd (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)),
    by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep14 dvGJBnd (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hjb
  · rw [Function.update_self]; exact by omega
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep14 dvAcc2 (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hja2
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep14 dvGGOff (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hjg
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep14 dvTmp2 (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hjt2
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep14 dvGSb (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hjsb
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep14 dvGShOff (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)).trans
      hjsho
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep14 dvGShStr (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)).trans
      hjshs
  · intro j' hj'
    have hj'_le : j' ≤ j := by omega
    rcases eq_or_lt_of_le hj'_le with rfl | hj'_lt
    · rw [Function.update_of_ne (dvNeAdd hHp200).symm, Function.update_of_ne (dvNeAdd hHp200).symm,
        Function.update_of_ne (dvNeAdd2 hHp200).symm,
        Function.update_of_ne (dvNeAdd2 hHp200).symm]
      refine ⟨(fr4 _ (by omega) (by omega)).trans ((fr3 _ (by omega) (by omega)).trans
        ((fr2 _ (by omega) (by omega)).trans (by simpa [Nat.add_assoc] using v1))),
        (fr4 _ (by omega) (by omega)).trans ((fr3 _ (by omega) (by omega)).trans
          (by simpa [Nat.add_assoc] using v2)),
        (fr4 _ (by omega) (by omega)).trans v3, by simpa [Nat.add_assoc] using v4⟩
    · rw [Function.update_of_ne (dvNeAdd hHp200).symm, Function.update_of_ne (dvNeAdd hHp200).symm,
        Function.update_of_ne (dvNeAdd2 hHp200).symm,
        Function.update_of_ne (dvNeAdd2 hHp200).symm,
        hkeep14 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hkeep14 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hkeep14 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hkeep14 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hjargs j' (by omega)
  · intro x hx hnot hdh
    rw [Function.update_of_ne (fun h => hnot (by simp [h]))]
    exact (hkeep14 x hx (by omega) (by omega) (by omega) (by omega)).trans
      (hjoth x hx hnot (by omega))

lemma evalMemStmt_hS1EmitGridScSeed {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp0 : ℕ}
    (hR : 1 ≤ P.R) (hSbPos : 0 < P.sb) (hCsHalf : P.cs < 2 ^ (w - 1))
    (hScArgs : 2 * P.sb + 1 < 2 ^ (w - 1)) (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (hShW : 0 < P.sb → 0 < P.S → 1 < P.R → P.shOff + P.sb < 2 ^ (w - 1) ∧ P.shStr < 2 ^ (w - 1))
    (hTagW : tagOff + P.smax + 9 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 1) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 4 * P.sb < 2 ^ w) (hOpsHalf : opsLen + 1 < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hG : GridRegsOK tagOff P wm)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : pushOpHdrCost w + 200 * w + 1300 + P.sb * (300 * w + 1700) ≤ rem) :
    let scTag := eAdd (eV dvGTagOff) (eAdd (eV dvGSmax) (eC 7))
    let fc := [scSeedFCon P].filter fun C => decide (0 < C.count)
    let ops := fc.map fun C =>
      ((C.shiftTag (gridBaseLib P.sb P.smax).length).shiftTag tagOff).toSymOp
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mSeqList
          [ hIfZero (eV dvGS) (hAssign dvTmp1 (eC 0)) (hAssign dvTmp1 (eSub (eV dvGR) (eC 1))),
            hIfZero (eV dvTmp1) .nop
              (mSeqList
                [ hPushOpHdr (eV dvTmp1) scTag (eMul (eC 2) (eV dvGSb)),
                  hAssign dvTmp2 (eMul (eV dvGS) (eV dvGCs)),
                  hForRange dvGJ dvGJBnd (eC 0) (eV dvGSb)
                    (mSeqList
                      [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvGJ)))
                          (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
                        hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvGJ)) (eC 1)))
                          (eV dvTmp2),
                        hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eV dvGSb) (eV dvGJ))))
                          (eAdd (eV dvGShOff) (eV dvGJ)),
                        hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eV dvGSb) (eV dvGJ)))
                            (eC 1))) (eV dvGShStr) ]) ]) ])
        wm om rem = some (wm', om, rem') ∧
      rem - (pushOpHdrCost w + 200 * w + 1300 + P.sb * (300 * w + 1700)) ≤ rem' ∧
      fc.length ≤ 1 ∧ wm' dvS1OpsLen = opsLen + fc.length ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + 4 * P.sb ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (wm' dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd, dvTmp1, dvTmp2, dvTmp7, dvTmp8, dvAcc2,
        dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + 1) ≤ x) →
        (x < hp0 ∨ hp0 + 4 * P.sb ≤ x) → wm' x = wm x) := by
  intro scTag fc ops
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h7_w : 7 < 2 ^ w := by calc 7 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  have hSmax_half : P.smax < 2 ^ (w - 1) := by
    have : P.smax ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hR_w : P.R < 2 ^ w := by rw [← hG.R_eq]; exact hwm dvGR
  have hfc_le : fc.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_t1, hfr1⟩ : ∃ wm1 rem1,
      evalMemStmt w R A u Dc
        (hIfZero (eV dvGS) (hAssign dvTmp1 (eC 0)) (hAssign dvTmp1 (eSub (eV dvGR) (eC 1))))
        wm om rem = some (wm1, om, rem1) ∧
      rem - 250 ≤ rem1 ∧ wm1 dvTmp1 = (if 0 < P.S then P.R - 1 else 0) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm1 x = wm x) := by
    refine evalMemStmt_hIfZero_ex (by omega) (by decide) (dv200 h200) hwm trivial
      (emit_eV hG.S_eq) (by dsimp only [hExprCost] at *; omega)
      (fun h0 w1a r1a hfa hlt1a hr_b => ?_) (fun hne w1a r1a hfa hlt1a hr_b => ?_)
    · obtain ⟨w1, r1, e1, hr1, v1, fr1⟩ :=
        evalMemStmt_hAssign (dst := dvTmp1) (e := eC 0) (om := om) (rem := r1a)
          (by omega) (by decide) trivial hlt1a trivial (emit_eC (Nat.two_pow_pos w))
          (by dsimp only [hExprCost] at *; omega)
      exact ⟨w1, r1, e1, by dsimp only [hExprCost] at *; omega, by rw [v1, if_neg (by omega)],
        fun x hx hne => (fr1 x hx hne).trans (hfa x hx)⟩
    · have hGa : GridRegsOK tagOff P w1a :=
        gridRegsOK_of_frame hG fun x hx => hfa x (dvG_ge32 hx)
      obtain ⟨w1, r1, e1, hr1, v1, fr1⟩ :=
        evalMemStmt_hAssign (dst := dvTmp1) (e := eSub (eV dvGR) (eC 1)) (om := om) (rem := r1a)
          (by omega) (by decide) ⟨(dv200 h200), trivial⟩ hlt1a
          ⟨trivial, trivial⟩ (hExpr_sub_eq (emit_eV hGa.R_eq)
            (evalHExpr_const h1_w) hR hR_w) (by dsimp only [hExprCost] at *; omega)
      exact ⟨w1, r1, e1, by dsimp only [hExprCost] at *; omega,
        by rw [v1, if_pos (Nat.pos_of_ne_zero hne)],
        fun x hx hne' => (fr1 x hx hne').trans (hfa x hx)⟩
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hG1 : GridRegsOK tagOff P wm1 :=
    gridRegsOK_of_frame hG fun x hx => hfr1 x (dvG_ge32 hx) (dvG_ne hx)
  have hOP1 : wm1 dvS1OpsPtr = opsPtr := (hfr1 dvS1OpsPtr (by decide) (by decide)).trans hOP
  have hOL1 : wm1 dvS1OpsLen = opsLen := (hfr1 dvS1OpsLen (by decide) (by decide)).trans hOL
  have hHp1 : wm1 dvHeap = hp0 := (hfr1 dvHeap (by decide) (by decide)).trans hHp
  let body := hIfZero (eV dvTmp1) .nop
    (mSeqList
      [ hPushOpHdr (eV dvTmp1) scTag (eMul (eC 2) (eV dvGSb)),
        hAssign dvTmp2 (eMul (eV dvGS) (eV dvGCs)),
        hForRange dvGJ dvGJBnd (eC 0) (eV dvGSb)
          (mSeqList
            [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvGJ)))
                (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
              hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvGJ)) (eC 1))) (eV dvTmp2),
              hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eV dvGSb) (eV dvGJ))))
                (eAdd (eV dvGShOff) (eV dvGJ)),
              hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eV dvGSb) (eV dvGJ))) (eC 1)))
                (eV dvGShStr) ]) ])
  obtain ⟨wm2, rem2, hev2, hrem2, hv2_ol, hv2_hp_lo, hv2_hp_hi, hops2, hfr2⟩ : ∃ wm2 rem2,
      evalMemStmt w R A u Dc body wm1 om rem1 = some (wm2, om, rem2) ∧
      rem1 - (pushOpHdrCost w + 200 * w + 1000 + P.sb * (300 * w + 1700)) ≤ rem2 ∧
      wm2 dvS1OpsLen = opsLen + fc.length ∧
      hp0 ≤ wm2 dvHeap ∧ wm2 dvHeap ≤ hp0 + 4 * P.sb ∧
      SymOpsMem wm2 (opsPtr + 7 * opsLen) hp0 (wm2 dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd, dvTmp2, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + 1) ≤ x) →
        (x < hp0 ∨ hp0 + 4 * P.sb ≤ x) → wm2 x = wm1 x) := by
    refine evalMemStmt_hIfZero_ex (e := eV dvTmp1) (om := om) (rem := rem1)
      (by omega) (by decide) (dv200 h200) hwm1_lt trivial
      (emit_eV hv1_t1) (by dsimp only [hExprCost] at *; omega)
      (fun h0 w1a r1a hfa hlt1a hr_b => ?_) (fun hne w1a r1a hfa hlt1a hr_b => ?_)
    · have hfc : fc = [] := by simp [fc, scSeedFCon]; split_ifs at h0 ⊢ <;> simp_all
      have hops_e : ops = [] := by simp [ops, hfc]
      refine ⟨w1a, r1a, evalMemStmt_nop, by dsimp only [hExprCost] at *; omega,
        (hfa dvS1OpsLen (by decide)).trans (by simp [hOL1, hfc]),
        le_of_eq ((hfa dvHeap (by decide)).trans hHp1).symm,
        by rw [(hfa dvHeap (by decide)).trans hHp1]; omega,
        by rw [hops_e]; exact symOpsMem_nil _ _ _ _, fun x hx _ _ _ => hfa x hx⟩
    · have hSpos : 0 < P.S := by
        split_ifs at hne with h
        · exact h
        · exact absurd rfl hne
      have hR2 : 1 < P.R := by rw [if_pos hSpos] at hne; omega
      have hfc : fc = [scSeedFCon P] := by simp [fc, scSeedFCon, hSpos]; omega
      have hG1a : GridRegsOK tagOff P w1a :=
        gridRegsOK_of_frame hG1 fun x hx => hfa x (dvG_ge32 hx)
      have hOP1a : w1a dvS1OpsPtr = opsPtr := (hfa dvS1OpsPtr (by decide)).trans hOP1
      have hOL1a : w1a dvS1OpsLen = opsLen := (hfa dvS1OpsLen (by decide)).trans hOL1
      have hHp1a : w1a dvHeap = hp0 := (hfa dvHeap (by decide)).trans hHp1
      have ht1_1a : w1a dvTmp1 = P.R - 1 := by rw [hfa dvTmp1 (by decide), hv1_t1, if_pos hSpos]
      obtain ⟨hShOff_w, hShStr_w⟩ := hShW hSbPos hSpos hR2
      have h2sb_w : 2 * P.sb < 2 ^ w := hHalf_w _ (by omega)
      have hS_lt : P.S < P.R * P.S + P.smax := by
        have : 2 * P.S ≤ P.R * P.S := Nat.mul_le_mul_right _ hR2
        omega
      have hSCs_lt : P.S * P.cs < P.size := by
        dsimp only [GridParams.size]
        exact Nat.mul_lt_mul_of_pos_right hS_lt (by omega)
      have hSCs_w : P.S * P.cs < 2 ^ w := hHalf_w _ (by omega)
      have hG3sb : P.gOff + P.cs ≤ P.gOff + P.size := by
        have : P.cs ≤ P.size := by
          dsimp only [GridParams.size]; exact Nat.le_mul_of_pos_left _ (by omega)
        omega
      obtain ⟨wA, rA, eA, hrA, vA_ol, vA_hp, vA_a2, vA_0, vA_1, vA_2, vA_3, vA_4, vA_5, vA_6,
          frA⟩ :=
        evalMemStmt_hPushOpHdr hw hOps200 (by omega) (by omega) (by omega) (by omega)
          (om := om) (rem := r1a) hlt1a hOP1a hOL1a hHp1a (cE := eV dvTmp1)
          (tE := eAdd (eV dvGTagOff) (eAdd (eV dvGSmax) (eC 7))) (nE :=
            eMul (eC 2) (eV dvGSb)) (by decide) (by decide) (by decide) (dv200 h200)
          ⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩ ⟨trivial, (dv200 h200)⟩
          (fun w' h' => ⟨by repeat first | exact trivial | constructor,
            emit_eV ((h' dvTmp1 (by decide) (by decide)).trans ht1_1a)⟩)
          (fun w' h' => ⟨by repeat first | exact trivial | constructor,
            evalHExpr_add (emit_eV ((h' dvGTagOff (by decide)
            (by decide) (by dsimp only [dvGTagOff]; omega)).trans
                hG1a.tagOff_eq))
            (evalHExpr_add (emit_eV ((h' dvGSmax (by decide) (by decide)
              (by dsimp only [dvGSmax]; omega)).trans
                hG1a.smax_eq)) (emit_eC (by omega)) (by omega))
            (by omega)⟩)
          (fun w' h' => ⟨by repeat first | exact trivial | constructor,
            evalHExpr_mul (evalHExpr_const h2_w) (emit_eV ((h' dvGSb (by decide) (by decide)
              (by dsimp only [dvGSb]; omega)).trans
                hG1a.sb_eq))
            h2sb_w (by omega)⟩)
          (by omega) (by omega) (hHalf_w _ (by omega))
          (by dsimp only [hExprCost] at *; omega)
      have wA_lt := (evalMemStmt_props w R A u Dc (by omega) r1a _ w1a om wA om rA eA hlt1a).2
      have hGA : GridRegsOK tagOff P wA :=
        gridRegsOK_of_frame hG1a fun x hx => frA x (dvG_ge32 hx)
          (dvG_not_mem hx) (Or.inl (by have := dvG_lt200 hx; omega))
      have heB : evalHExpr w R A Dc wA (eMul (eV dvGS) (eV dvGCs)) = some (P.S * P.cs) :=
        evalHExpr_mul (emit_eV hGA.S_eq) (emit_eV hGA.cs_eq) hSCs_w
          hCsHalf
      obtain ⟨wB, rB, eB, hrB, vB_t2, frB⟩ :=
        evalMemStmt_hAssign (dst := dvTmp2) (e := eMul (eV dvGS) (eV dvGCs))
          (om := om) (rem := rA) (by omega) (by decide) ⟨(dv200 h200), (dv200 h200)⟩
          wA_lt ⟨trivial, trivial⟩ heB (by dsimp only [hExprCost] at *; omega)
      have wB_lt := (evalMemStmt_props w R A u Dc (by omega) rA _ wA om wB om rB eB wA_lt).2
      have hB_a2 : wB dvAcc2 = hp0 := (frB dvAcc2 (by decide) (by decide)).trans vA_a2
      have hB_g : wB dvGGOff = P.gOff := (frB dvGGOff (by decide) (by decide)).trans hGA.gOff_eq
      have hB_shO : wB dvGShOff = P.shOff :=
        (frB dvGShOff (by decide) (by decide)).trans hGA.shOff_eq
      have hB_shS : wB dvGShStr = P.shStr :=
        (frB dvGShStr (by decide) (by decide)).trans hGA.shStr_eq
      have hB_sb : wB dvGSb = P.sb := (frB dvGSb (by decide) (by decide)).trans hGA.sb_eq
      let InvJ : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
        m ≤ P.sb ∧ w' dvGJBnd = P.sb ∧ w' dvGJ = P.sb - m ∧
        w' dvAcc2 = hp0 ∧ w' dvGGOff = P.gOff ∧ w' dvTmp2 = P.S * P.cs ∧
        w' dvGSb = P.sb ∧ w' dvGShOff = P.shOff ∧ w' dvGShStr = P.shStr ∧
        (∀ j < P.sb - m,
          w' (hp0 + 2 * j) = P.gOff + 3 + j ∧ w' (hp0 + 2 * j + 1) = P.S * P.cs ∧
          w' (hp0 + 2 * (P.sb + j)) = P.shOff + j ∧ w' (hp0 + 2 * (P.sb + j) + 1) = P.shStr) ∧
        (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] → (x < hp0 ∨ hp0 + 4 * P.sb ≤ x) → w' x = wB x)
      let innerCost := 300 * w + 1450
      have hInvJ_fr : ∀ m w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvJ m w1 → InvJ m w2 := by
        intro m w1 w2 heq ⟨hm, hb, hj, ha2, hg, ht2, hsb, hsho, hshs, hargs, hoth⟩
        refine ⟨hm, (heq dvGJBnd (by decide)).symm.trans hb, (heq dvGJ (by decide)).symm.trans hj,
          (heq dvAcc2 (by decide)).symm.trans ha2, (heq dvGGOff (by decide)).symm.trans hg,
          (heq dvTmp2 (by decide)).symm.trans ht2, (heq dvGSb (by decide)).symm.trans hsb,
          (heq dvGShOff (by decide)).symm.trans hsho, (heq dvGShStr (by decide)).symm.trans hshs,
          fun j hj' => ⟨(heq _ (by omega)).symm.trans (hargs j hj').1,
            (heq _ (by omega)).symm.trans (hargs j hj').2.1,
            (heq _ (by omega)).symm.trans (hargs j hj').2.2.1,
            (heq _ (by omega)).symm.trans (hargs j hj').2.2.2⟩,
          fun x hx hnot hdh => (heq x hx).symm.trans (hoth x hx hnot hdh)⟩
      have hInvJ_init : ∀ w1, (∀ x, 32 ≤ x → w1 x =
          Function.update (Function.update wB dvGJ 0) dvGJBnd P.sb x) → InvJ (P.sb - 0) w1 := by
        intro w1 h1
        have hup : ∀ x, x ∉ [dvGJ, dvGJBnd] → 32 ≤ x → w1 x = wB x := by
          intro x hnot hx
          rw [h1 x hx, Function.update_of_ne (fun h => hnot (by simp [h])),
            Function.update_of_ne (fun h => hnot (by simp [h]))]
        refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => by omega,
          fun x hx hnot _ => hup x hnot hx⟩
        · rw [h1 dvGJBnd (by decide), Function.update_self]
        · rw [h1 dvGJ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
        · rw [hup dvAcc2 (by decide) (by decide)]; exact hB_a2
        · rw [hup dvGGOff (by decide) (by decide)]; exact hB_g
        · rw [hup dvTmp2 (by decide) (by decide)]; exact vB_t2
        · rw [hup dvGSb (by decide) (by decide)]; exact hB_sb
        · rw [hup dvGShOff (by decide) (by decide)]; exact hB_shO
        · rw [hup dvGShStr (by decide) (by decide)]; exact hB_shS
      have hInvJ_lo : ∀ m w', InvJ m w' → w' dvGJBnd = P.sb ∧ w' dvGJ = P.sb - m ∧
          (0 < m → w' dvGJ < P.sb) := fun m w' ⟨hm, hb, hj, _, _, _, _, _, _, _, _⟩ =>
        ⟨hb, hj, fun h0 => by omega⟩
      let jBody := mSeqList
        [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvGJ)))
            (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
          hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvGJ)) (eC 1))) (eV dvTmp2),
          hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eV dvGSb) (eV dvGJ))))
            (eAdd (eV dvGShOff) (eV dvGJ)),
          hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eV dvGSb) (eV dvGJ))) (eC 1)))
            (eV dvGShStr) ]
      have hStepJ := scSeed_jStep (R := R) (A := A) (u := u) (Dc := Dc) hw P wB
        hCsHalf hScArgs hSizeW hG3sb hShOff_w (by omega) hHpW
      obtain ⟨wJ, omJ, rJ, eJ, hrJ, hInvJ⟩ :=
        evalMemStmt_hForRange_run (by omega) dvGJ dvGJBnd (dv200 h200)
          (dv200 h200) (by decide) (eC 0) (eV dvGSb) jBody innerCost (by decide) (by decide)
          trivial (dv200 h200) wB om rB 0 P.sb wB_lt trivial (emit_eC (by omega))
          (fun w1 h1 => ⟨trivial, emit_eV ((h1 dvGSb (by decide) (by decide)).trans hB_sb)⟩)
          (by omega) (hHalf_w _ (by omega)) InvJ hInvJ_fr hInvJ_init hInvJ_lo hStepJ
          (rem_step_ok hrem (rem_sub2 (rem_sub3 hrem1 hr_b hrA (le_refl _)) hrB (le_refl _))
            (by
              have hmulJ : (P.sb - 0) * (innerCost + 174) ≤ P.sb * (300 * w + 1700) := by
                rw [Nat.sub_zero]; exact Nat.mul_le_mul_left _ (by dsimp only [innerCost]; omega)
              dsimp only [hExprCost]; linarith only [hmulJ, Nat.zero_le w]))
      have homJ : omJ = om :=
        evalMemStmt_om_eq (by omega) rB _ wB om wJ omJ rJ rfl eJ
      rw [homJ] at eJ
      rcases hInvJ with ⟨_, _, _, _, _, _, _, _, _, hJ_args, hJ_oth⟩
      rw [Nat.sub_zero] at hJ_args
      have hkeep_BJ : ∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] → (x < hp0 ∨ hp0 + 4 * P.sb ≤ x) →
          wJ x = wB x := fun x hx hnot hdh => hJ_oth x hx hnot hdh
      have hkeep_AJ : ∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd, dvTmp2] →
          (x < hp0 ∨ hp0 + 4 * P.sb ≤ x) → wJ x = wA x := fun x hx hnot hdh =>
        (hkeep_BJ x hx (fun h => hnot (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h;
            rcases h with h | h <;> simp [h])) hdh).trans
          (frB x hx (fun h => hnot (by simp [h])))
      have hops_mem : SymOpsMem wJ (opsPtr + 7 * opsLen) hp0 (wJ dvHeap) ops := by
        have hJ_hp : wJ dvHeap = hp0 + 4 * P.sb := by
          rw [hkeep_AJ dvHeap (by decide) (by decide) (by dsimp only [dvHeap]; omega), vA_hp]
          ring
        have hkH : ∀ x, opsPtr + 7 * opsLen ≤ x → x < opsPtr + 7 * opsLen + 7 → wJ x = wA x :=
          fun x hx1 hx2 => hkeep_AJ x (by omega) (not_mem_of_200 (by decide) (by omega))
            (Or.inl (by omega))
        rw [hJ_hp, show ops = [((scSeedFCon P).shiftTag (tagOff + (P.smax + 7))).toSymOp] by
          simp [ops, hfc, gridBaseLib, FCon.shiftTag, FCon.toSymOp]; omega]
        rintro ⟨k, hk⟩
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        dsimp only [FCon.toSymOp, FCon.shiftTag, scSeedFCon, SymOpMem]
        refine ⟨rfl, (hkH _ (by omega) (by omega)).trans vA_0,
          (hkH _ (by omega) (by omega)).trans (by simpa [hSpos] using vA_1),
          (hkH _ (by omega) (by omega)).trans vA_2,
          (hkH _ (by omega) (by omega)).trans (by simpa [Nat.add_assoc, Nat.add_comm] using vA_3),
          (hkH _ (by omega) (by omega)).trans vA_4,
          (hkH _ (by omega) (by omega)).trans (by simpa using vA_5),
          (hkH _ (by omega) (by omega)).trans vA_6 |>.symm ▸ le_rfl,
          by rw [(hkH _ (by omega) (by omega)).trans vA_6]; simp; omega, fun j => ?_⟩
        rw [(hkH _ (by omega) (by omega)).trans vA_6]
        obtain ⟨j, hj⟩ := j
        simp only [List.length_ofFn] at hj
        simp only [List.getElem_ofFn]
        by_cases hjsb : j < P.sb
        · rw [if_pos hjsb, if_pos hjsb]
          exact ⟨(hJ_args j hjsb).1, (hJ_args j hjsb).2.1⟩
        · rw [if_neg hjsb, if_neg hjsb]
          have hsub := hJ_args (j - P.sb) (by omega)
          have heq1 : P.sb + (j - P.sb) = j := by omega
          rw [heq1] at hsub
          exact ⟨hsub.2.2.1, hsub.2.2.2⟩
      have hev_all := hMemStmt_seq_eq (by omega) hlt1a eA (hMemStmt_seq_eq (by omega) wA_lt eB eJ)
      have hJ_ol : wJ dvS1OpsLen = opsLen + 1 :=
        (hkeep_AJ dvS1OpsLen (by decide) (by decide) (by
          dsimp only [dvS1OpsLen]; omega)).trans vA_ol
      have hJ_hp : wJ dvHeap = hp0 + 4 * P.sb := by
        rw [hkeep_AJ dvHeap (by decide) (by decide) (by dsimp only [dvHeap]; omega), vA_hp]
        ring
      refine ⟨wJ, rJ, hev_all,
        rem_sub2 (rem_sub3 hr_b hrA hrB (le_refl _)) hrJ
          (by
            have hmulJ : (P.sb - 0) * (innerCost + 174) ≤ P.sb * (300 * w + 1700) := by
              rw [Nat.sub_zero]; exact Nat.mul_le_mul_left _ (by dsimp only [innerCost]; omega)
            dsimp only [hExprCost]; linarith only [hmulJ, Nat.zero_le w]),
        by rw [hfc]; exact hJ_ol, by rw [hJ_hp]; omega, by rw [hJ_hp], hops_mem,
        fun x hx hnot hdo hdh => ?_⟩
      exact (hkeep_AJ x hx (fun h => hnot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h <;> simp [h])) hdh).trans
        ((frA x hx (fun h => hnot (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h | h <;> simp [h])) hdo).trans (hfa x hx))
  refine ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm hev1 hev2,
    by omega,
    hfc_le, hv2_ol, hv2_hp_lo, hv2_hp_hi, hops2, fun x hx hnot hdo hdh => ?_⟩
  exact (hfr2 x hx (fun h => hnot (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h <;> simp [h])) hdo hdh).trans
    (hfr1 x hx (fun h => hnot (by simp [h])))

private lemma scProp_jStep {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    (P : GridParams) {hp0 : ℕ} (wC : ℕ → ℕ)
    (_hCsHalf : P.cs < 2 ^ (w - 1)) (hScArgs : 2 * P.sb + 1 < 2 ^ (w - 1))
    (hSizeW : P.gOff + P.size < 2 ^ (w - 1)) (h2cs_sz : 2 * P.cs ≤ P.size)
    (hHp200 : 200 ≤ hp0) (hHpW : hp0 + (4 * P.sb + 2) < 2 ^ w) :
    let InvJ : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
      m ≤ P.sb ∧ w' dvGJBnd = P.sb ∧ w' dvGJ = P.sb - m ∧
      w' dvAcc2 = hp0 ∧ w' dvGGOff = P.gOff ∧ w' dvGCs = P.cs ∧ w' dvGSb = P.sb ∧
      (∀ j < P.sb - m,
        w' (hp0 + 2 * (1 + j)) = P.gOff + 3 + j ∧
        w' (hp0 + 2 * (1 + j) + 1) = P.cs ∧
        w' (hp0 + 2 * (1 + P.sb + j)) = P.gOff + P.cs + 3 + j ∧
        w' (hp0 + 2 * (1 + P.sb + j) + 1) = P.cs) ∧
      (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] → (x < hp0 + 2 ∨ hp0 + (4 * P.sb + 2) ≤ x) →
        w' x = wC x)
    let innerCost := 300 * w + 1800
    let jBody := mSeqList
      [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eC 1) (eV dvGJ))))
          (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
        hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eC 1) (eV dvGJ))) (eC 1))) (eV dvGCs),
        hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eC 1) (eAdd (eV dvGSb) (eV dvGJ)))))
          (eAdd (eV dvGGOff) (eAdd (eV dvGCs) (eAdd (eC 3) (eV dvGJ)))),
        hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eC 1) (eAdd (eV dvGSb) (eV dvGJ))))
          (eC 1))) (eV dvGCs) ]
    ∀ m w' omJ remJ, 0 < m → InvJ m w' → (∀ x, w' x < 2 ^ w) → innerCost ≤ remJ →
      ∃ wJ' omJ' remJ',
        evalMemStmt w R A u Dc jBody w' omJ remJ = some (wJ', omJ', remJ') ∧
        remJ - innerCost ≤ remJ' ∧ wJ' dvGJ = w' dvGJ ∧ wJ' dvGJBnd = w' dvGJBnd ∧
        InvJ (m - 1) (Function.update wJ' dvGJ (w' dvGJ + 1)) := by
  intro InvJ innerCost jBody
  have h200 : 200 ≤ 2 ^ w := by omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  intro m w' omJ remJ hm ⟨hm_le, hjb, hji, hja2, hjg, hjcs, hjsb, hjargs, hjoth⟩ hw' hremJ
  let j := P.sb - m
  have hj_lt : j < P.sb := by omega
  have h1j_half : 1 + j < 2 ^ (w - 1) := by omega
  have h2_1j_w : 2 * (1 + j) < 2 ^ w := by omega
  have h1sbj_half : 1 + (P.sb + j) < 2 ^ (w - 1) := by omega
  have h2_1sbj_w : 2 * (1 + (P.sb + j)) < 2 ^ w := by omega
  have h3j_w : 3 + j < 2 ^ w := hHalf_w _ (by omega)
  have hCs_def : P.cs = P.sb + 3 := rfl
  have hCs3j_w : P.cs + (3 + j) < 2 ^ w := hHalf_w _ (by omega)
  have hG3j_w : P.gOff + (3 + j) < 2 ^ w := hHalf_w _ (by omega)
  have hGCs3j_w : P.gOff + (P.cs + (3 + j)) < 2 ^ w := hHalf_w _ (by omega)
  have he1a : evalHExpr w R A Dc w' (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eC 1) (eV dvGJ)))) =
      some (hp0 + 2 * (1 + j)) :=
    evalHExpr_add (emit_eV hja2) (evalHExpr_mul (evalHExpr_const h2_w)
      (evalHExpr_add (evalHExpr_const h1_w) (emit_eV hji) (hHalf_w _ h1j_half))
      h2_1j_w h1j_half) (by omega)
  have he1b : evalHExpr w R A Dc w' (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))) =
      some (P.gOff + (3 + j)) :=
    evalHExpr_add (emit_eV hjg) (evalHExpr_add (emit_eC (by omega))
      (emit_eV hji) h3j_w) hG3j_w
  obtain ⟨w1, r1, e1, hr1, v1, fr1⟩ :=
    evalMemStmt_hStore
      (addrE := eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eC 1) (eV dvGJ))))
      (valE := eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))) (om := omJ) (rem := remJ)
      (by omega) (by decide) (by decide)
      ⟨(dv200 h200), ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩⟩
      ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩ hw'
      (by repeat first | exact trivial | constructor)
      (by repeat first | exact trivial | constructor) he1a he1b
      (by dsimp only [hExprCost, innerCost] at hremJ ⊢; linarith only [hremJ, Nat.zero_le w])
  have w1_lt := (evalMemStmt_props w R A u Dc (by omega) remJ _ w' omJ w1 omJ r1 e1 hw').2
  have fr1' : ∀ x, 32 ≤ x → x ≠ hp0 + 2 * (1 + j) → w1 x = w' x := fr1
  have he2a : evalHExpr w R A Dc w1
      (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eC 1) (eV dvGJ))) (eC 1))) =
      some (hp0 + (2 * (1 + j) + 1)) :=
    evalHExpr_add (emit_eV ((fr1' dvAcc2 (by decide) (dvNeAdd hHp200)).trans
          hja2)) (evalHExpr_add (evalHExpr_mul (evalHExpr_const h2_w) (evalHExpr_add
      (evalHExpr_const h1_w) (emit_eV ((fr1' dvGJ (by decide)
        (by dsimp only [dvGJ]; omega)).trans
          hji))
      (hHalf_w _ h1j_half)) h2_1j_w h1j_half) (evalHExpr_const h1_w)
      (by omega)) (by omega)
  obtain ⟨w2, r2, e2, hr2, v2, fr2⟩ :=
    evalMemStmt_hStore
      (addrE := eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eC 1) (eV dvGJ))) (eC 1)))
      (valE := eV dvGCs) (om := omJ) (rem := r1) (by omega) (by decide) (by decide)
      ⟨(dv200 h200), ⟨⟨trivial, ⟨trivial, (dv200 h200)⟩⟩, trivial⟩⟩
      (dv200 h200) w1_lt ⟨trivial, ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩⟩ trivial
      he2a (emit_eV ((fr1' dvGCs (by decide) (dvNeAdd hHp200)).trans hjcs))
      (rem_step_ok hremJ hr1 (by
          dsimp only [hExprCost, innerCost]
          linarith only [Nat.zero_le w]))
  have w2_lt := (evalMemStmt_props w R A u Dc (by omega) r1 _ w1 omJ w2 omJ r2 e2 w1_lt).2
  have hkeep12 : ∀ x, 32 ≤ x → x ≠ hp0 + 2 * (1 + j) → x ≠ hp0 + (2 * (1 + j) + 1) →
      w2 x = w' x := fun x hx h1 h2 => (fr2 x hx h2).trans (fr1' x hx h1)
  have he3a : evalHExpr w R A Dc w2
      (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eC 1) (eAdd (eV dvGSb) (eV dvGJ))))) =
      some (hp0 + 2 * (1 + (P.sb + j))) :=
    evalHExpr_add (emit_eV ((hkeep12 dvAcc2 (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)).trans
      hja2)) (evalHExpr_mul (evalHExpr_const h2_w) (evalHExpr_add (evalHExpr_const h1_w)
      (evalHExpr_add (emit_eV ((hkeep12 dvGSb (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)).trans
        hjsb)) (emit_eV ((hkeep12 dvGJ (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hji))
        (hHalf_w _ (by omega))) (hHalf_w _ h1sbj_half)) h2_1sbj_w h1sbj_half) (by omega)
  have he3b : evalHExpr w R A Dc w2
      (eAdd (eV dvGGOff) (eAdd (eV dvGCs) (eAdd (eC 3) (eV dvGJ)))) =
      some (P.gOff + (P.cs + (3 + j))) :=
    evalHExpr_add (emit_eV ((hkeep12 dvGGOff (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)).trans
      hjg)) (evalHExpr_add (emit_eV ((hkeep12 dvGCs (by decide) (dvNeAdd hHp200)
          (dvNeAdd hHp200)).trans
      hjcs)) (evalHExpr_add (emit_eC (by omega))
      (emit_eV ((hkeep12 dvGJ (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hji)) h3j_w)
      hCs3j_w) hGCs3j_w
  obtain ⟨w3, r3, e3, hr3, v3, fr3⟩ :=
    evalMemStmt_hStore
      (addrE := eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eC 1) (eAdd (eV dvGSb) (eV dvGJ)))))
      (valE := eAdd (eV dvGGOff) (eAdd (eV dvGCs) (eAdd (eC 3) (eV dvGJ))))
      (om := omJ) (rem := r2) (by omega) (by decide) (by decide)
      ⟨(dv200 h200), ⟨trivial, ⟨trivial, ⟨(dv200 h200), (dv200 h200)⟩⟩⟩⟩
      ⟨(dv200 h200), ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩⟩ w2_lt
      (by repeat first | exact trivial | constructor)
      (by repeat first | exact trivial | constructor) he3a he3b
      (rem_step_ok hremJ (rem_sub2 hr1 hr2 (le_refl _))
      (by
          dsimp only [hExprCost, innerCost]
          linarith only [Nat.zero_le w]))
  have w3_lt := (evalMemStmt_props w R A u Dc (by omega) r2 _ w2 omJ w3 omJ r3 e3 w2_lt).2
  have hkeep13 : ∀ x, 32 ≤ x → x ≠ hp0 + 2 * (1 + j) → x ≠ hp0 + (2 * (1 + j) + 1) →
      x ≠ hp0 + 2 * (1 + (P.sb + j)) → w3 x = w' x :=
    fun x hx h1 h2 h3 => (fr3 x hx h3).trans (hkeep12 x hx h1 h2)
  have he4a : evalHExpr w R A Dc w3 (eAdd (eV dvAcc2) (eAdd (eMul (eC 2)
      (eAdd (eC 1) (eAdd (eV dvGSb) (eV dvGJ)))) (eC 1))) =
      some (hp0 + (2 * (1 + (P.sb + j)) + 1)) :=
    evalHExpr_add
      (emit_eV ((hkeep13 dvAcc2 (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
        (dvNeAdd hHp200)).trans
      hja2)) (evalHExpr_add (evalHExpr_mul (evalHExpr_const h2_w)
      (evalHExpr_add (evalHExpr_const h1_w) (evalHExpr_add
        (emit_eV ((hkeep13 dvGSb (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
        (dvNeAdd hHp200)).trans hjsb))
        (emit_eV ((hkeep13 dvGJ (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
        (dvNeAdd hHp200)).trans hji))
        (hHalf_w _ (by omega))) (hHalf_w _ h1sbj_half)) h2_1sbj_w h1sbj_half)
      (evalHExpr_const h1_w) (by omega)) (by omega)
  obtain ⟨w4, r4, e4, hr4, v4, fr4⟩ :=
    evalMemStmt_hStore
      (addrE := eAdd (eV dvAcc2) (eAdd (eMul (eC 2)
        (eAdd (eC 1) (eAdd (eV dvGSb) (eV dvGJ)))) (eC 1)))
      (valE := eV dvGCs) (om := omJ) (rem := r3) (by omega) (by decide) (by decide)
      ⟨(dv200 h200), ⟨⟨trivial, ⟨trivial, ⟨(dv200 h200),
        (dv200 h200)⟩⟩⟩, trivial⟩⟩ (dv200 h200) w3_lt
      ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, trivial⟩⟩ trivial he4a
      (emit_eV ((hkeep13 dvGCs (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
        (dvNeAdd hHp200)).trans hjcs))
      (rem_step_ok hremJ (rem_sub3 hr1 hr2 hr3 (le_refl _))
      (by
          dsimp only [hExprCost, innerCost]
          linarith only [Nat.zero_le w]))
  have hkeep14 : ∀ x, 32 ≤ x → x ≠ hp0 + 2 * (1 + j) → x ≠ hp0 + (2 * (1 + j) + 1) →
      x ≠ hp0 + 2 * (1 + (P.sb + j)) → x ≠ hp0 + (2 * (1 + (P.sb + j)) + 1) →
      w4 x = w' x :=
    fun x hx h1 h2 h3 h4 => (fr4 x hx h4).trans (hkeep13 x hx h1 h2 h3)
  have hev_j := hMemStmt_seq_eq (by omega) hw' e1 (hMemStmt_seq_eq (by omega) w1_lt e2
    (hMemStmt_seq_eq (by omega) w2_lt e3 e4))
  refine ⟨w4, omJ, r4, hev_j, rem_sub2 (rem_sub3 hr1 hr2 hr3 (le_refl _)) hr4
      (by
        dsimp only [hExprCost, innerCost]
        linarith only [Nat.zero_le w]),
    (hkeep14 dvGJ (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)),
    (hkeep14 dvGJBnd (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)),
    by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep14 dvGJBnd (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hjb
  · rw [Function.update_self]; exact by omega
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep14 dvAcc2 (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hja2
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep14 dvGGOff (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hjg
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep14 dvGCs (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hjcs
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep14 dvGSb (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)
      (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hjsb
  · intro j' hj'
    have hj'_le : j' ≤ j := by omega
    rcases eq_or_lt_of_le hj'_le with rfl | hj'_lt
    · rw [Function.update_of_ne (dvNeAdd hHp200).symm, Function.update_of_ne (dvNeAdd hHp200).symm,
        Function.update_of_ne (dvNeAdd2 hHp200).symm,
        Function.update_of_ne (dvNeAdd2 hHp200).symm]
      refine ⟨(fr4 _ (by omega) (by omega)).trans ((fr3 _ (by omega) (by omega)).trans
        ((fr2 _ (by omega) (by omega)).trans (by simpa [Nat.add_assoc] using v1))),
        (fr4 _ (by omega) (by omega)).trans ((fr3 _ (by omega) (by omega)).trans
          (by simpa [Nat.add_assoc] using v2)),
        (fr4 _ (by omega) (by omega)).trans (by simpa [Nat.add_assoc] using v3),
        by simpa [Nat.add_assoc] using v4⟩
    · rw [Function.update_of_ne (dvNeAdd hHp200).symm, Function.update_of_ne (dvNeAdd hHp200).symm,
        Function.update_of_ne (dvNeAdd2 hHp200).symm,
        Function.update_of_ne (dvNeAdd2 hHp200).symm,
        hkeep14 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hkeep14 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hkeep14 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hkeep14 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hjargs j' (by omega)
  · intro x hx hnot hdh
    rw [Function.update_of_ne (fun h => hnot (by simp [h]))]
    exact (hkeep14 x hx (by omega) (by omega) (by omega) (by omega)).trans
      (hjoth x hx hnot (by omega))

private lemma scProp_hops {tagOff opsPtr opsLen hp0 : ℕ} (P : GridParams)
    {wJ wA wB wC : ℕ → ℕ}
    (hkH : ∀ x, opsPtr + 7 * opsLen ≤ x → x < opsPtr + 7 * opsLen + 7 → wJ x = wA x)
    (hkeep_CJ : ∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] →
      (x < hp0 + 2 ∨ hp0 + (4 * P.sb + 2) ≤ x) → wJ x = wC x)
    (frC : ∀ x, 32 ≤ x → x ≠ hp0 + 1 → wC x = wB x) (hHp200 : 200 ≤ hp0)
    (vA_0 : wA (opsPtr + 7 * opsLen) = 0)
    (vA_1 : wA (opsPtr + 7 * opsLen + 1) = (P.R - 1) * P.S)
    (vA_2 : wA (opsPtr + 7 * opsLen + 2) = 0)
    (vA_3 : wA (opsPtr + 7 * opsLen + 3) = tagOff + (P.smax + 7) + 1)
    (vA_4 : wA (opsPtr + 7 * opsLen + 4) = 0)
    (vA_5 : wA (opsPtr + 7 * opsLen + 5) = 2 * P.sb + 1)
    (vA_6 : wA (opsPtr + 7 * opsLen + 6) = hp0)
    (hJ_hp : wJ dvHeap = hp0 + (4 * P.sb + 2))
    (vB : wB hp0 = P.gOff + (P.cs + 2)) (vC : wC (hp0 + 1) = P.cs)
    (hJ_args : ∀ j < P.sb, wJ (hp0 + 2 * (1 + j)) = P.gOff + 3 + j ∧
      wJ (hp0 + 2 * (1 + j) + 1) = P.cs ∧
      wJ (hp0 + 2 * (1 + P.sb + j)) = P.gOff + P.cs + 3 + j ∧
      wJ (hp0 + 2 * (1 + P.sb + j) + 1) = P.cs) :
    let fc := [scPropFCon P].filter fun C => decide (0 < C.count)
    let ops := fc.map fun C =>
      ((C.shiftTag (gridBaseLib P.sb P.smax).length).shiftTag tagOff).toSymOp
    fc = [scPropFCon P] →
    SymOpsMem wJ (opsPtr + 7 * opsLen) hp0 (wJ dvHeap) ops := by
  intro fc ops hfc
  rw [hJ_hp, show ops = [((scPropFCon P).shiftTag (tagOff + (P.smax + 7))).toSymOp] by
    simp [ops, hfc, gridBaseLib, FCon.shiftTag, FCon.toSymOp]; omega]
  rintro ⟨k, hk⟩
  have hk0 : k = 0 := by simp at hk; omega
  subst hk0
  dsimp only [FCon.toSymOp, FCon.shiftTag, scPropFCon, SymOpMem]
  refine ⟨rfl, (hkH _ (by omega) (by omega)).trans vA_0,
    (hkH _ (by omega) (by omega)).trans vA_1,
    (hkH _ (by omega) (by omega)).trans vA_2,
    (hkH _ (by omega) (by omega)).trans (by rw [vA_3]; omega),
    (hkH _ (by omega) (by omega)).trans vA_4,
    (hkH _ (by omega) (by omega)).trans (by rw [vA_5]; simp [List.length_ofFn]),
    ((hkH _ (by omega) (by omega)).trans vA_6).symm ▸ le_rfl,
    by rw [(hkH _ (by omega) (by omega)).trans vA_6]; simp [List.length_ofFn]; omega, fun j => ?_⟩
  rw [(hkH _ (by omega) (by omega)).trans vA_6]
  obtain ⟨j, hj⟩ := j
  simp only [List.length_ofFn] at hj
  simp only [List.getElem_ofFn]
  by_cases hj0 : j = 0
  · subst hj0
    refine ⟨(hkeep_CJ _ (by omega) (not_mem_of_200 (by decide) (by omega)) (by omega)).trans
      ((frC _ (by omega) (by omega)).trans (by simpa [Nat.add_assoc] using vB)),
      (hkeep_CJ _ (by omega) (not_mem_of_200 (by decide) (by omega)) (by omega)).trans vC⟩
  · by_cases hj1 : j < 1 + P.sb
    · have hsub := hJ_args (j - 1) (by omega)
      have heq1 : 1 + (j - 1) = j := by omega
      rw [if_neg hj0, if_pos hj1]
      exact ⟨by simpa [heq1] using hsub.1, by simpa [heq1] using hsub.2.1⟩
    · have hsub := hJ_args (j - (1 + P.sb)) (by omega)
      have heq1 : 1 + P.sb + (j - (1 + P.sb)) = j := by omega
      rw [if_neg hj0, if_neg hj1]
      exact ⟨by simpa [heq1] using hsub.2.2.1, by simpa [heq1] using hsub.2.2.2⟩

private lemma scProp_jLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    (P : GridParams) {hp0 : ℕ} (wC om : ℕ → ℕ)
    (hCsHalf : P.cs < 2 ^ (w - 1)) (hScArgs : 2 * P.sb + 1 < 2 ^ (w - 1))
    (hSizeW : P.gOff + P.size < 2 ^ (w - 1)) (h2cs_sz : 2 * P.cs ≤ P.size)
    (hHp200 : 200 ≤ hp0) (hHpW : hp0 + (4 * P.sb + 2) < 2 ^ w)
    (wC_lt : ∀ x, wC x < 2 ^ w) (hC_a2 : wC dvAcc2 = hp0) (hC_g : wC dvGGOff = P.gOff)
    (hC_cs : wC dvGCs = P.cs) (hC_sb : wC dvGSb = P.sb)
    (rC : ℕ) (hremC : 18 + 24 + (24 + 24) + ((P.sb - 0) * ((300 * w + 1800) + 174) + 36) ≤ rC) :
    let jBody := mSeqList
      [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eC 1) (eV dvGJ))))
          (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
        hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eC 1) (eV dvGJ))) (eC 1))) (eV dvGCs),
        hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eC 1) (eAdd (eV dvGSb) (eV dvGJ)))))
          (eAdd (eV dvGGOff) (eAdd (eV dvGCs) (eAdd (eC 3) (eV dvGJ)))),
        hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eC 1) (eAdd (eV dvGSb) (eV dvGJ))))
          (eC 1))) (eV dvGCs) ]
    ∃ wJ rJ,
      evalMemStmt w R A u Dc (hForRange dvGJ dvGJBnd (eC 0) (eV dvGSb) jBody) wC om rC =
        some (wJ, om, rJ) ∧
      rC - (18 + 24 + (24 + 24) + ((P.sb - 0) * ((300 * w + 1800) + 174) + 36)) ≤ rJ ∧
      (∀ j < P.sb,
        wJ (hp0 + 2 * (1 + j)) = P.gOff + 3 + j ∧
        wJ (hp0 + 2 * (1 + j) + 1) = P.cs ∧
        wJ (hp0 + 2 * (1 + P.sb + j)) = P.gOff + P.cs + 3 + j ∧
        wJ (hp0 + 2 * (1 + P.sb + j) + 1) = P.cs) ∧
      (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] → (x < hp0 + 2 ∨ hp0 + (4 * P.sb + 2) ≤ x) →
        wJ x = wC x) := by
  intro jBody
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  let InvJ : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
    m ≤ P.sb ∧ w' dvGJBnd = P.sb ∧ w' dvGJ = P.sb - m ∧
    w' dvAcc2 = hp0 ∧ w' dvGGOff = P.gOff ∧ w' dvGCs = P.cs ∧ w' dvGSb = P.sb ∧
    (∀ j < P.sb - m,
      w' (hp0 + 2 * (1 + j)) = P.gOff + 3 + j ∧
      w' (hp0 + 2 * (1 + j) + 1) = P.cs ∧
      w' (hp0 + 2 * (1 + P.sb + j)) = P.gOff + P.cs + 3 + j ∧
      w' (hp0 + 2 * (1 + P.sb + j) + 1) = P.cs) ∧
    (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] → (x < hp0 + 2 ∨ hp0 + (4 * P.sb + 2) ≤ x) →
      w' x = wC x)
  let innerCost := 300 * w + 1800
  have hInvJ_fr : ∀ m w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvJ m w1 → InvJ m w2 := by
    intro m w1 w2 heq ⟨hm, hb, hj, ha2, hg, hcs, hsb, hargs, hoth⟩
    refine ⟨hm, (heq dvGJBnd (by decide)).symm.trans hb, (heq dvGJ (by decide)).symm.trans hj,
      (heq dvAcc2 (by decide)).symm.trans ha2, (heq dvGGOff (by decide)).symm.trans hg,
      (heq dvGCs (by decide)).symm.trans hcs, (heq dvGSb (by decide)).symm.trans hsb,
      fun j hj' => ⟨(heq _ (by omega)).symm.trans (hargs j hj').1,
        (heq _ (by omega)).symm.trans (hargs j hj').2.1,
        (heq _ (by omega)).symm.trans (hargs j hj').2.2.1,
        (heq _ (by omega)).symm.trans (hargs j hj').2.2.2⟩,
      fun x hx hnot hdh => (heq x hx).symm.trans (hoth x hx hnot hdh)⟩
  have hInvJ_init : ∀ w1, (∀ x, 32 ≤ x → w1 x =
      Function.update (Function.update wC dvGJ 0) dvGJBnd P.sb x) → InvJ (P.sb - 0) w1 := by
    intro w1 h1
    have hup : ∀ x, x ∉ [dvGJ, dvGJBnd] → 32 ≤ x → w1 x = wC x := by
      intro x hnot hx
      rw [h1 x hx, Function.update_of_ne (fun h => hnot (by simp [h])),
        Function.update_of_ne (fun h => hnot (by simp [h]))]
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => by omega,
      fun x hx hnot _ => hup x hnot hx⟩
    · rw [h1 dvGJBnd (by decide), Function.update_self]
    · rw [h1 dvGJ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [hup dvAcc2 (by decide) (by decide)]; exact hC_a2
    · rw [hup dvGGOff (by decide) (by decide)]; exact hC_g
    · rw [hup dvGCs (by decide) (by decide)]; exact hC_cs
    · rw [hup dvGSb (by decide) (by decide)]; exact hC_sb
  have hInvJ_lo : ∀ m w', InvJ m w' → w' dvGJBnd = P.sb ∧ w' dvGJ = P.sb - m ∧
      (0 < m → w' dvGJ < P.sb) := fun m w' ⟨hm, hb, hj, _, _, _, _, _, _⟩ =>
    ⟨hb, hj, fun h0 => by omega⟩
  have hStepJ := scProp_jStep (R := R) (A := A) (u := u) (Dc := Dc) hw P wC
    hCsHalf hScArgs hSizeW h2cs_sz hHp200 hHpW
  obtain ⟨wJ, omJ, rJ, eJ, hrJ, hInvJ⟩ :=
    evalMemStmt_hForRange_run (by omega) dvGJ dvGJBnd (dv200 h200)
      (dv200 h200) (by decide) (eC 0) (eV dvGSb) jBody innerCost (by decide) (by decide)
      trivial (dv200 h200) wC om rC 0 P.sb wC_lt trivial (emit_eC (by omega))
      (fun w1 h1 => ⟨trivial, emit_eV ((h1 dvGSb (by decide) (by decide)).trans hC_sb)⟩)
      (by omega) (hHalf_w _ (by omega)) InvJ hInvJ_fr hInvJ_init hInvJ_lo hStepJ
      (by dsimp only [hExprCost, innerCost] at hremC ⊢; exact hremC)
  have homJ : omJ = om := evalMemStmt_om_eq (by omega) rC _ wC om wJ omJ rJ rfl eJ
  rw [homJ] at eJ
  rcases hInvJ with ⟨_, _, _, _, _, _, _, hJ_args, hJ_oth⟩
  rw [Nat.sub_zero] at hJ_args
  exact ⟨wJ, rJ, eJ, by dsimp only [hExprCost, innerCost] at hrJ ⊢; exact hrJ, hJ_args, hJ_oth⟩

lemma evalMemStmt_hS1EmitGridScProp {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp0 : ℕ}
    (hR : 1 ≤ P.R) (hSbPos : 0 < P.sb) (hCsHalf : P.cs < 2 ^ (w - 1))
    (hScArgs : 2 * P.sb + 1 < 2 ^ (w - 1)) (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (hTagW : tagOff + P.smax + 9 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 1) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + (4 * P.sb + 2) < 2 ^ w) (hOpsHalf : opsLen + 1 < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hG : GridRegsOK tagOff P wm)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : pushOpHdrCost w + 200 * w + 1300 + P.sb * (300 * w + 2000) ≤ rem) :
    let scTag := eAdd (eV dvGTagOff) (eAdd (eV dvGSmax) (eC 7))
    let fc := [scPropFCon P].filter fun C => decide (0 < C.count)
    let ops := fc.map fun C =>
      ((C.shiftTag (gridBaseLib P.sb P.smax).length).shiftTag tagOff).toSymOp
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mSeqList
          [ hAssign dvTmp1 (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)),
            hIfZero (eV dvTmp1) .nop
              (mSeqList
                [ hPushOpHdr (eV dvTmp1) (eAdd scTag (eC 1))
                    (eAdd (eMul (eC 2) (eV dvGSb)) (eC 1)),
                  hStore (eV dvAcc2) (eAdd (eV dvGGOff) (eAdd (eV dvGCs) (eC 2))),
                  hStore (eAdd (eV dvAcc2) (eC 1)) (eV dvGCs),
                  hForRange dvGJ dvGJBnd (eC 0) (eV dvGSb)
                    (mSeqList
                      [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eC 1) (eV dvGJ))))
                          (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
                        hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eC 1) (eV dvGJ)))
                            (eC 1))) (eV dvGCs),
                        hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eC 1) (eAdd (eV dvGSb)
                            (eV dvGJ)))))
                          (eAdd (eV dvGGOff) (eAdd (eV dvGCs) (eAdd (eC 3) (eV dvGJ)))),
                        hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eC 1) (eAdd (eV dvGSb)
                            (eV dvGJ)))) (eC 1))) (eV dvGCs) ]) ]) ])
        wm om rem = some (wm', om, rem') ∧
      rem - (pushOpHdrCost w + 200 * w + 1300 + P.sb * (300 * w + 2000)) ≤ rem' ∧
      fc.length ≤ 1 ∧ wm' dvS1OpsLen = opsLen + fc.length ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + (4 * P.sb + 2) ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (wm' dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd, dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + 1) ≤ x) →
        (x < hp0 ∨ hp0 + (4 * P.sb + 2) ≤ x) → wm' x = wm x) := by
  intro scTag fc ops
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHp200 : 200 ≤ hp0 := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h7_w : 7 < 2 ^ w := by calc 7 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  have hS_half : P.S < 2 ^ (w - 1) := by
    have : P.S ≤ P.R * P.S := Nat.le_mul_of_pos_left _ hR
    have : P.R * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hSmax_half : P.smax < 2 ^ (w - 1) := by
    have : P.smax ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hR_w : P.R < 2 ^ w := by rw [← hG.R_eq]; exact hwm dvGR
  have hRS_w : (P.R - 1) * P.S < 2 ^ w := by
    by_cases hs0 : P.S = 0
    · simp [hs0]
    · have h1 : (P.R - 1) * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
        le_trans (Nat.mul_le_mul_right _ (by omega)) (le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_right _ (by omega)))
      exact hHalf_w _ (by dsimp only [GridParams.size] at hSizeW; omega)
  have hfc_le : fc.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  have he1 : evalHExpr w R A Dc wm (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) =
      some ((P.R - 1) * P.S) :=
    evalHExpr_mul (hExpr_sub_eq (emit_eV hG.R_eq) (evalHExpr_const h1_w) hR hR_w)
      (emit_eV hG.S_eq) hRS_w hS_half
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_t1, hfr1⟩ :=
    evalMemStmt_hAssign (dst := dvTmp1) (e := eMul (eSub (eV dvGR) (eC 1)) (eV dvGS))
      (om := om) (rem := rem) (by omega) (by decide) ⟨⟨(dv200 h200), trivial⟩,
      (dv200 h200)⟩ hwm (by repeat first | exact trivial | constructor) he1
      (by dsimp only [hExprCost] at *; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hG1 : GridRegsOK tagOff P wm1 :=
    gridRegsOK_of_frame hG fun x hx => hfr1 x (dvG_ge32 hx) (dvG_ne hx)
  have hOP1 : wm1 dvS1OpsPtr = opsPtr := (hfr1 dvS1OpsPtr (by decide) (by decide)).trans hOP
  have hOL1 : wm1 dvS1OpsLen = opsLen := (hfr1 dvS1OpsLen (by decide) (by decide)).trans hOL
  have hHp1 : wm1 dvHeap = hp0 := (hfr1 dvHeap (by decide) (by decide)).trans hHp
  let body := hIfZero (eV dvTmp1) .nop
    (mSeqList
      [ hPushOpHdr (eV dvTmp1) (eAdd scTag (eC 1)) (eAdd (eMul (eC 2) (eV dvGSb)) (eC 1)),
        hStore (eV dvAcc2) (eAdd (eV dvGGOff) (eAdd (eV dvGCs) (eC 2))),
        hStore (eAdd (eV dvAcc2) (eC 1)) (eV dvGCs),
        hForRange dvGJ dvGJBnd (eC 0) (eV dvGSb)
          (mSeqList
            [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eC 1) (eV dvGJ))))
                (eAdd (eV dvGGOff) (eAdd (eC 3) (eV dvGJ))),
              hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eC 1) (eV dvGJ))) (eC 1)))
                (eV dvGCs),
              hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eAdd (eC 1) (eAdd (eV dvGSb) (eV dvGJ)))))
                (eAdd (eV dvGGOff) (eAdd (eV dvGCs) (eAdd (eC 3) (eV dvGJ)))),
              hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eAdd (eC 1) (eAdd (eV dvGSb)
                (eV dvGJ)))) (eC 1))) (eV dvGCs) ]) ])
  obtain ⟨wm2, rem2, hev2, hrem2, hv2_ol, hv2_hp_lo, hv2_hp_hi, hops2, hfr2⟩ : ∃ wm2 rem2,
      evalMemStmt w R A u Dc body wm1 om rem1 = some (wm2, om, rem2) ∧
      rem1 - (pushOpHdrCost w + 130 * w + 1050 + P.sb * (300 * w + 2000)) ≤ rem2 ∧
      wm2 dvS1OpsLen = opsLen + fc.length ∧
      hp0 ≤ wm2 dvHeap ∧ wm2 dvHeap ≤ hp0 + (4 * P.sb + 2) ∧
      SymOpsMem wm2 (opsPtr + 7 * opsLen) hp0 (wm2 dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + 1) ≤ x) →
        (x < hp0 ∨ hp0 + (4 * P.sb + 2) ≤ x) → wm2 x = wm1 x) := by
    refine evalMemStmt_hIfZero_ex (e := eV dvTmp1) (om := om) (rem := rem1)
      (by omega) (by decide) (dv200 h200) hwm1_lt trivial
      (emit_eV hv1_t1) (by dsimp only [hExprCost] at *; omega)
      (fun h0 w1a r1a hfa hlt1a hr_b => ?_) (fun hne w1a r1a hfa hlt1a hr_b => ?_)
    · have hfc : fc = [] := by simp [fc, scPropFCon, h0]
      have hops_e : ops = [] := by simp [ops, hfc]
      refine ⟨w1a, r1a, evalMemStmt_nop, by dsimp only [hExprCost] at *; omega,
        (hfa dvS1OpsLen (by decide)).trans (by simp [hOL1, hfc]),
        le_of_eq ((hfa dvHeap (by decide)).trans hHp1).symm,
        by rw [(hfa dvHeap (by decide)).trans hHp1]; omega,
        by rw [hops_e]; exact symOpsMem_nil _ _ _ _, fun x hx _ _ _ => hfa x hx⟩
    · have hR2 : 2 ≤ P.R := by by_cases h : P.R = 1 <;> [simp [h] at hne; omega]
      have hS1 : 1 ≤ P.S := by by_cases h : P.S = 0 <;> [simp [h] at hne; omega]
      have hfc : fc = [scPropFCon P] := by simp [fc, scPropFCon]; omega
      have hG1a : GridRegsOK tagOff P w1a :=
        gridRegsOK_of_frame hG1 fun x hx => hfa x (dvG_ge32 hx)
      have hOP1a : w1a dvS1OpsPtr = opsPtr := (hfa dvS1OpsPtr (by decide)).trans hOP1
      have hOL1a : w1a dvS1OpsLen = opsLen := (hfa dvS1OpsLen (by decide)).trans hOL1
      have hHp1a : w1a dvHeap = hp0 := (hfa dvHeap (by decide)).trans hHp1
      have ht1_1a : w1a dvTmp1 = (P.R - 1) * P.S := (hfa dvTmp1 (by decide)).trans hv1_t1
      have h2sb_w : 2 * P.sb < 2 ^ w := hHalf_w _ (by omega)
      have h1_lt : 1 < P.R * P.S + P.smax := by
        have : 2 ≤ P.R * P.S := le_trans (by omega) (Nat.mul_le_mul hR2 hS1)
        omega
      have h2cs_sz : 2 * P.cs ≤ P.size := by
        dsimp only [GridParams.size]
        exact Nat.mul_le_mul_right _ h1_lt
      have hCs2_w : P.cs + 2 < 2 ^ w := hHalf_w _ (by omega)
      have hGCs2_w : P.gOff + (P.cs + 2) < 2 ^ w := hHalf_w _ (by omega)
      obtain ⟨wA, rA, eA, hrA, vA_ol, vA_hp, vA_a2, vA_0, vA_1, vA_2, vA_3, vA_4, vA_5, vA_6,
          frA⟩ :=
        evalMemStmt_hPushOpHdr hw hOps200 (by omega) (by omega) (by omega) hScArgs
          (om := om) (rem := r1a) hlt1a hOP1a hOL1a hHp1a (cE := eV dvTmp1)
          (tE := eAdd (eAdd (eV dvGTagOff) (eAdd (eV dvGSmax) (eC 7))) (eC 1))
          (nE := eAdd (eMul (eC 2) (eV dvGSb)) (eC 1)) (by decide) (by decide)
            (by decide) (dv200 h200)
          ⟨⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩, trivial⟩
          ⟨⟨trivial, (dv200 h200)⟩, trivial⟩
          (fun w' h' => ⟨by repeat first | exact trivial | constructor,
            emit_eV ((h' dvTmp1 (by decide) (by decide)).trans ht1_1a)⟩)
          (fun w' h' => ⟨by repeat first | exact trivial | constructor,
            evalHExpr_add (evalHExpr_add (emit_eV ((h' dvGTagOff
            (by decide) (by decide) (by dsimp only [dvGTagOff]; omega)).trans
                hG1a.tagOff_eq))
            (evalHExpr_add (emit_eV ((h' dvGSmax (by decide) (by decide)
              (by dsimp only [dvGSmax]; omega)).trans
                hG1a.smax_eq)) (emit_eC (by omega)) (by omega))
            (by omega)) (evalHExpr_const h1_w) (by omega)⟩)
          (fun w' h' => ⟨by repeat first | exact trivial | constructor,
            evalHExpr_add (evalHExpr_mul (evalHExpr_const h2_w)
            (emit_eV ((h' dvGSb (by decide) (by decide) (by dsimp only [dvGSb]; omega)).trans
                  hG1a.sb_eq)) h2sb_w (by omega)) (evalHExpr_const h1_w) (hHalf_w _ hScArgs)⟩)
          (by omega) (by omega) (hHalf_w _ hScArgs)
          (rem_step_ok hrem (rem_sub2 hrem1 hr_b (le_refl _))
            (by
              dsimp only [hExprCost]
              linarith only [Nat.zero_le w, Nat.zero_le (P.sb * (300 * w + 2000))]))
      have wA_lt := (evalMemStmt_props w R A u Dc (by omega) r1a _ w1a om wA om rA eA hlt1a).2
      have hGA : GridRegsOK tagOff P wA :=
        gridRegsOK_of_frame hG1a fun x hx => frA x (dvG_ge32 hx)
          (dvG_not_mem hx) (Or.inl (by have := dvG_lt200 hx; omega))
      obtain ⟨wB, rB, eB, hrB, vB, frB⟩ :=
        evalMemStmt_hStore (addrE := eV dvAcc2)
          (valE := eAdd (eV dvGGOff) (eAdd (eV dvGCs) (eC 2))) (om := om) (rem := rA)
          (by omega) (by decide) (by decide) (dv200 h200)
          ⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩ wA_lt trivial
          ⟨trivial, ⟨trivial, trivial⟩⟩ (emit_eV vA_a2)
          (evalHExpr_add (emit_eV hGA.gOff_eq) (evalHExpr_add
            (emit_eV hGA.cs_eq) (evalHExpr_const h2_w) hCs2_w) hGCs2_w)
          (rem_step_ok hrem (rem_sub3 hrem1 hr_b hrA (le_refl _))
            (by
              dsimp only [hExprCost]
              linarith only [Nat.zero_le w, Nat.zero_le (P.sb * (300 * w + 2000))]))
      have wB_lt := (evalMemStmt_props w R A u Dc (by omega) rA _ wA om wB om rB eB wA_lt).2
      have hB_a2 : wB dvAcc2 = hp0 := (frB dvAcc2 (by decide) (by dsimp only [dvAcc2]; omega)).trans
        vA_a2
      have hB_cs : wB dvGCs = P.cs := (frB dvGCs (by decide) (by dsimp only [dvGCs]; omega)).trans
        hGA.cs_eq
      have hB_g : wB dvGGOff = P.gOff := (frB dvGGOff (by decide) (by
        dsimp only [dvGGOff]
        omega)).trans hGA.gOff_eq
      have hB_sb : wB dvGSb = P.sb := (frB dvGSb (by decide) (by dsimp only [dvGSb]; omega)).trans
        hGA.sb_eq
      obtain ⟨wC, rC, eC1, hrC, vC, frC⟩ :=
        evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eC 1))
          (valE := eV dvGCs) (om := om) (rem := rB)
          (by omega) (by decide) (by decide) ⟨(dv200 h200), trivial⟩
          (dv200 h200) wB_lt ⟨trivial, trivial⟩ trivial
          (evalHExpr_add (emit_eV hB_a2) (evalHExpr_const h1_w) (by omega))
          (emit_eV hB_cs)
          (rem_step_ok hrem (rem_sub2 (rem_sub3 hrem1 hr_b hrA (le_refl _)) hrB (le_refl _))
            (by
              dsimp only [hExprCost]
              linarith only [Nat.zero_le w, Nat.zero_le (P.sb * (300 * w + 2000))]))
      have wC_lt := (evalMemStmt_props w R A u Dc (by omega) rB _ wB om wC om rC eC1 wB_lt).2
      have hC_a2 : wC dvAcc2 = hp0 := (frC dvAcc2 (by decide) (dvNeAdd hHp200)).trans
        hB_a2
      have hC_cs : wC dvGCs = P.cs := (frC dvGCs (by decide) (dvNeAdd hHp200)).trans
        hB_cs
      have hC_g : wC dvGGOff = P.gOff := (frC dvGGOff (by decide) (by
        dsimp only [dvGGOff]
        omega)).trans hB_g
      have hC_sb : wC dvGSb = P.sb := (frC dvGSb (by decide) (dvNeAdd hHp200)).trans
        hB_sb
      obtain ⟨wJ, rJ, eJ, hrJ, hJ_args, hJ_oth⟩ :=
        scProp_jLoop (R := R) (A := A) (u := u) (Dc := Dc) hw h200 P wC om
          hCsHalf hScArgs hSizeW h2cs_sz hHp200 hHpW wC_lt hC_a2 hC_g hC_cs hC_sb rC
          (rem_step_ok hrem (rem_sub3 (rem_sub3 hrem1 hr_b hrA (le_refl _)) hrB hrC (le_refl _))
            (by
              have hmulJ : (P.sb - 0) * ((300 * w + 1800) + 174) ≤ P.sb * (300 * w + 2000) := by
                rw [Nat.sub_zero]; exact Nat.mul_le_mul_left _ (by omega)
              dsimp only [hExprCost]; linarith only [hmulJ, Nat.zero_le w]))
      have hkeep_CJ : ∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] →
          (x < hp0 + 2 ∨ hp0 + (4 * P.sb + 2) ≤ x) → wJ x = wC x :=
        fun x hx hnot hdh => hJ_oth x hx hnot hdh
      have hkeep_AJ : ∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] →
          (x < hp0 ∨ hp0 + (4 * P.sb + 2) ≤ x) → wJ x = wA x := fun x hx hnot hdh =>
        (hkeep_CJ x hx hnot (by omega)).trans
          ((frC x hx (by omega)).trans (frB x hx (by omega)))
      have hJ_hp : wJ dvHeap = hp0 + (4 * P.sb + 2) := by
        rw [hkeep_AJ dvHeap (by decide) (by decide) (by dsimp only [dvHeap]; omega), vA_hp]; ring
      have hops_mem : SymOpsMem wJ (opsPtr + 7 * opsLen) hp0 (wJ dvHeap) ops :=
        scProp_hops P
          (fun x hx1 hx2 => hkeep_AJ x (by omega) (not_mem_of_200 (by decide) (by omega))
            (Or.inl (by omega)))
          hkeep_CJ frC hHp200 vA_0 vA_1 vA_2 vA_3 vA_4 vA_5 vA_6 hJ_hp vB vC hJ_args hfc
      have hev_all := hMemStmt_seq_eq (by omega) hlt1a eA (hMemStmt_seq_eq (by omega) wA_lt eB
        (hMemStmt_seq_eq (by omega) wB_lt eC1 eJ))
      have hJ_ol : wJ dvS1OpsLen = opsLen + 1 :=
        (hkeep_AJ dvS1OpsLen (by decide) (by decide) (by
          dsimp only [dvS1OpsLen]; omega)).trans vA_ol
      refine ⟨wJ, rJ, hev_all,
        rem_sub3 (rem_sub3 hr_b hrA hrB (le_refl _)) hrC hrJ
          (by
            have hmulJ : (P.sb - 0) * ((300 * w + 1800) + 174) ≤ P.sb * (300 * w + 2000) := by
              rw [Nat.sub_zero]; exact Nat.mul_le_mul_left _ (by omega)
            dsimp only [hExprCost]; linarith only [hmulJ, Nat.zero_le w]),
        by rw [hfc]; exact hJ_ol, by rw [hJ_hp]; omega, by rw [hJ_hp], hops_mem,
        fun x hx hnot hdo hdh => ?_⟩
      exact (hkeep_AJ x hx (fun h => hnot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h <;> simp [h])) hdh).trans
        ((frA x hx (fun h => hnot (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h | h <;> simp [h])) hdo).trans (hfa x hx))
  refine ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm hev1 hev2,
    by dsimp only [hExprCost] at hrem hrem1 hrem2 ⊢; omega,
    hfc_le, hv2_ol, hv2_hp_lo, hv2_hp_hi, hops2, fun x hx hnot hdo hdh => ?_⟩
  exact (hfr2 x hx (fun h => hnot (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h <;> simp [h])) hdo hdh).trans
    (hfr1 x hx (fun h => hnot (by simp [h])))

lemma evalMemStmt_seq_of_pair {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {s₁ s₂ s₃ : MemStmt} {wm om wm1 om1 wm2 om2 : ℕ → ℕ} {rem rem1 rem2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w)
    (h12 : evalMemStmt w R A u Dc (.seq s₁ s₂) wm om rem = some (wm1, om1, rem1))
    (h3 : evalMemStmt w R A u Dc s₃ wm1 om1 rem1 = some (wm2, om2, rem2)) :
    evalMemStmt w R A u Dc (.seq s₁ (.seq s₂ s₃)) wm om rem = some (wm2, om2, rem2) := by
  rw [evalMemStmt] at h12
  cases ha : evalMemStmt w R A u Dc s₁ wm om rem with
  | none => rw [ha] at h12; cases h12
  | some res =>
    rcases res with ⟨wa, oa, ra⟩
    rw [ha] at h12
    dsimp only at h12
    split_ifs at h12 with hle
    have hwa_lt := (evalMemStmt_props w R A u Dc hw rem _ wm om wa oa ra ha hwm).2
    exact hMemStmt_seq_eq hw hwm ha (hMemStmt_seq_eq hw hwa_lt h12 h3)

private lemma scZero_jStep {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    (P : GridParams) {hp0 : ℕ} (wB : ℕ → ℕ)
    (_hCsHalf : P.cs < 2 ^ (w - 1)) (hScArgs : 2 * P.sb + 1 < 2 ^ (w - 1))
    (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (hcell_hi : (P.R - 1) * P.S * P.cs + P.cs ≤ P.size)
    (hHp200 : 200 ≤ hp0) (hHpW : hp0 + 2 * P.sb < 2 ^ w) :
    let InvJ : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
      m ≤ P.sb ∧ w' dvGJBnd = P.sb ∧ w' dvGJ = P.sb - m ∧
      w' dvAcc2 = hp0 ∧ w' dvTmp2 = P.gOff + (P.R - 1) * P.S * P.cs ∧ w' dvGCs = P.cs ∧
      (∀ j < P.sb - m,
        w' (hp0 + 2 * j) = P.gOff + (P.R - 1) * P.S * P.cs + 3 + j ∧
        w' (hp0 + 2 * j + 1) = P.cs) ∧
      (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] → (x < hp0 ∨ hp0 + 2 * P.sb ≤ x) → w' x = wB x)
    let innerCost := 300 * w + 950
    let jBody := mSeqList
      [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvGJ)))
          (eAdd (eV dvTmp2) (eAdd (eC 3) (eV dvGJ))),
        hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvGJ)) (eC 1))) (eV dvGCs) ]
    ∀ m w' omJ remJ, 0 < m → InvJ m w' → (∀ x, w' x < 2 ^ w) → innerCost ≤ remJ →
      ∃ wJ' omJ' remJ',
        evalMemStmt w R A u Dc jBody w' omJ remJ = some (wJ', omJ', remJ') ∧
        remJ - innerCost ≤ remJ' ∧ wJ' dvGJ = w' dvGJ ∧ wJ' dvGJBnd = w' dvGJBnd ∧
        InvJ (m - 1) (Function.update wJ' dvGJ (w' dvGJ + 1)) := by
  intro InvJ innerCost jBody
  have h200 : 200 ≤ 2 ^ w := by omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  intro m w' omJ remJ hm ⟨hm_le, hjb, hji, hja2, hjt2, hjcs, hjargs, hjoth⟩ hw' hremJ
  let j := P.sb - m
  have hj_lt : j < P.sb := by omega
  have hj_half : j < 2 ^ (w - 1) := by omega
  have h2j_w : 2 * j < 2 ^ w := by omega
  have h3j_w : 3 + j < 2 ^ w := hHalf_w _ (by omega)
  have hCs_def : P.cs = P.sb + 3 := rfl
  have hAddr_w : P.gOff + (P.R - 1) * P.S * P.cs + (3 + j) < 2 ^ w := hHalf_w _ (by omega)
  have he1a : evalHExpr w R A Dc w' (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvGJ))) =
      some (hp0 + 2 * j) :=
    evalHExpr_add (emit_eV hja2) (evalHExpr_mul (evalHExpr_const h2_w)
      (emit_eV hji) h2j_w hj_half) (by omega)
  have he1b : evalHExpr w R A Dc w' (eAdd (eV dvTmp2) (eAdd (eC 3) (eV dvGJ))) =
      some (P.gOff + (P.R - 1) * P.S * P.cs + (3 + j)) :=
    evalHExpr_add (emit_eV hjt2) (evalHExpr_add (emit_eC (by omega))
      (emit_eV hji) h3j_w) hAddr_w
  obtain ⟨w1, r1, e1, hr1, v1, fr1⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eMul (eC 2) (eV dvGJ)))
      (valE := eAdd (eV dvTmp2) (eAdd (eC 3) (eV dvGJ)))
      (om := omJ) (rem := remJ) (by omega) (by decide) (by decide)
      ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩
      ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩ hw'
      (by repeat first | exact trivial | constructor)
      (by repeat first | exact trivial | constructor) he1a he1b
      (by dsimp only [hExprCost, innerCost] at hremJ ⊢; linarith only [hremJ, Nat.zero_le w])
  have w1_lt := (evalMemStmt_props w R A u Dc (by omega) remJ _ w' omJ w1 omJ r1 e1 hw').2
  have fr1' : ∀ x, 32 ≤ x → x ≠ hp0 + 2 * j → w1 x = w' x := fr1
  have he2a : evalHExpr w R A Dc w1
      (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvGJ)) (eC 1))) =
      some (hp0 + (2 * j + 1)) :=
    evalHExpr_add (emit_eV ((fr1' dvAcc2 (by decide) (dvNeAdd hHp200)).trans
          hja2)) (evalHExpr_add (evalHExpr_mul (evalHExpr_const h2_w) (emit_eV
          ((fr1' dvGJ (by decide) (dvNeAdd hHp200)).trans
          hji)) h2j_w hj_half)
      (evalHExpr_const h1_w) (by omega)) (by omega)
  obtain ⟨w2, r2, e2, hr2, v2, fr2⟩ :=
    evalMemStmt_hStore
      (addrE := eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvGJ)) (eC 1)))
      (valE := eV dvGCs) (om := omJ) (rem := r1) (by omega) (by decide) (by decide)
      ⟨(dv200 h200), ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩
      (dv200 h200) w1_lt ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩ trivial he2a
      (emit_eV ((fr1' dvGCs (by decide) (dvNeAdd hHp200)).trans hjcs))
      (rem_step_ok hremJ hr1 (by
          dsimp only [hExprCost, innerCost]
          linarith only [Nat.zero_le w]))
  have hkeep12 : ∀ x, 32 ≤ x → x ≠ hp0 + 2 * j → x ≠ hp0 + (2 * j + 1) → w2 x = w' x :=
    fun x hx h1 h2 => (fr2 x hx h2).trans (fr1' x hx h1)
  refine ⟨w2, omJ, r2, hMemStmt_seq_eq (by omega) hw' e1 e2,
    rem_sub2 hr1 hr2 (by
          dsimp only [hExprCost, innerCost]
          linarith only [Nat.zero_le w]),
    (hkeep12 dvGJ (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)),
    (hkeep12 dvGJBnd (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)),
    by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep12 dvGJBnd (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hjb
  · rw [Function.update_self]; exact by omega
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep12 dvAcc2 (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hja2
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep12 dvTmp2 (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hjt2
  · rw [Function.update_of_ne (by decide)]
    exact (hkeep12 dvGCs (by decide) (dvNeAdd hHp200) (dvNeAdd hHp200)).trans hjcs
  · intro j' hj'
    have hj'_le : j' ≤ j := by omega
    rcases eq_or_lt_of_le hj'_le with rfl | hj'_lt
    · rw [Function.update_of_ne (dvNeAdd hHp200).symm,
        Function.update_of_ne (dvNeAdd2 hHp200).symm]
      refine ⟨(fr2 _ (by omega) (by omega)).trans (by simpa [Nat.add_assoc] using v1),
        by simpa [Nat.add_assoc] using v2⟩
    · rw [Function.update_of_ne (dvNeAdd hHp200).symm,
        Function.update_of_ne (dvNeAdd2 hHp200).symm,
        hkeep12 _ (by omega) (by omega) (by omega),
        hkeep12 _ (by omega) (by omega) (by omega)]
      exact hjargs j' (by omega)
  · intro x hx hnot hdh
    rw [Function.update_of_ne (fun h => hnot (by simp [h]))]
    exact (hkeep12 x hx (by omega) (by omega)).trans (hjoth x hx hnot (by omega))

lemma evalMemStmt_hS1EmitGridScZero {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp0 : ℕ}
    (hR : 1 ≤ P.R) (hSbPos : 0 < P.sb) (hCsHalf : P.cs < 2 ^ (w - 1))
    (hScArgs : 2 * P.sb + 1 < 2 ^ (w - 1)) (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (hTagW : tagOff + P.smax + 9 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 1) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 2 * P.sb < 2 ^ w) (hOpsHalf : opsLen + 1 < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hG : GridRegsOK tagOff P wm)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : pushOpHdrCost w + 200 * w + 1350 + P.sb * (300 * w + 1150) ≤ rem) :
    let scTag := eAdd (eV dvGTagOff) (eAdd (eV dvGSmax) (eC 7))
    let fc := [scZeroFCon P].filter fun C => decide (0 < C.count)
    let ops := fc.map fun C =>
      ((C.shiftTag (gridBaseLib P.sb P.smax).length).shiftTag tagOff).toSymOp
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mSeqList
          [ hAssign dvTmp1 (eAdd (eV dvGS) (eV dvGSmax)),
            hIfZero (eV dvTmp1) .nop
              (mSeqList
                [ hPushOpHdr (eV dvTmp1) (eAdd scTag (eC 2)) (eV dvGSb),
                  hAssign dvTmp2
                    (eAdd (eV dvGGOff)
                      (eMul (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) (eV dvGCs))),
                  hForRange dvGJ dvGJBnd (eC 0) (eV dvGSb)
                    (mSeqList
                      [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvGJ)))
                          (eAdd (eV dvTmp2) (eAdd (eC 3) (eV dvGJ))),
                        hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvGJ)) (eC 1)))
                          (eV dvGCs) ]) ]) ])
        wm om rem = some (wm', om, rem') ∧
      rem - (pushOpHdrCost w + 200 * w + 1350 + P.sb * (300 * w + 1150)) ≤ rem' ∧
      fc.length ≤ 1 ∧ wm' dvS1OpsLen = opsLen + fc.length ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + 2 * P.sb ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (wm' dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd, dvTmp1, dvTmp2, dvTmp7, dvTmp8, dvAcc2,
        dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + 1) ≤ x) →
        (x < hp0 ∨ hp0 + 2 * P.sb ≤ x) → wm' x = wm x) := by
  intro scTag fc ops
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h7_w : 7 < 2 ^ w := by calc 7 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hCs_ge3 : 3 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  have hS_half : P.S < 2 ^ (w - 1) := by
    have : P.S ≤ P.R * P.S := Nat.le_mul_of_pos_left _ hR
    have : P.R * P.S ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hSmax_half : P.smax < 2 ^ (w - 1) := by
    have : P.smax ≤ (P.R * P.S + P.smax) * P.cs :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [GridParams.size] at hSizeW; omega
  have hSSmax_w : P.S + P.smax < 2 ^ w := by
    have : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
    omega
  have hR_w : P.R < 2 ^ w := by rw [← hG.R_eq]; exact hwm dvGR
  have hfc_le : fc.length ≤ 1 := List.length_filter_le _ _ |>.trans (by simp)
  have he1 : evalHExpr w R A Dc wm (eAdd (eV dvGS) (eV dvGSmax)) = some (P.S + P.smax) :=
    evalHExpr_add (emit_eV hG.S_eq) (emit_eV hG.smax_eq) hSSmax_w
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_t1, hfr1⟩ :=
    evalMemStmt_hAssign (dst := dvTmp1) (e := eAdd (eV dvGS) (eV dvGSmax))
      (om := om) (rem := rem) (by omega) (by decide) ⟨(dv200 h200), (dv200 h200)⟩
      hwm (by repeat first | exact trivial | constructor) he1
        (by dsimp only [hExprCost] at *; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hG1 : GridRegsOK tagOff P wm1 :=
    gridRegsOK_of_frame hG fun x hx => hfr1 x (dvG_ge32 hx) (dvG_ne hx)
  have hOP1 : wm1 dvS1OpsPtr = opsPtr := (hfr1 dvS1OpsPtr (by decide) (by decide)).trans hOP
  have hOL1 : wm1 dvS1OpsLen = opsLen := (hfr1 dvS1OpsLen (by decide) (by decide)).trans hOL
  have hHp1 : wm1 dvHeap = hp0 := (hfr1 dvHeap (by decide) (by decide)).trans hHp
  let body := hIfZero (eV dvTmp1) .nop
    (mSeqList
      [ hPushOpHdr (eV dvTmp1) (eAdd scTag (eC 2)) (eV dvGSb),
        hAssign dvTmp2
          (eAdd (eV dvGGOff) (eMul (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) (eV dvGCs))),
        hForRange dvGJ dvGJBnd (eC 0) (eV dvGSb)
          (mSeqList
            [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvGJ)))
                (eAdd (eV dvTmp2) (eAdd (eC 3) (eV dvGJ))),
              hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvGJ)) (eC 1))) (eV dvGCs) ]) ])
  obtain ⟨wm2, rem2, hev2, hrem2, hv2_ol, hv2_hp_lo, hv2_hp_hi, hops2, hfr2⟩ : ∃ wm2 rem2,
      evalMemStmt w R A u Dc body wm1 om rem1 = some (wm2, om, rem2) ∧
      rem1 - (pushOpHdrCost w + 200 * w + 1200 + P.sb * (300 * w + 1150)) ≤ rem2 ∧
      wm2 dvS1OpsLen = opsLen + fc.length ∧
      hp0 ≤ wm2 dvHeap ∧ wm2 dvHeap ≤ hp0 + 2 * P.sb ∧
      SymOpsMem wm2 (opsPtr + 7 * opsLen) hp0 (wm2 dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd, dvTmp2, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + 1) ≤ x) →
        (x < hp0 ∨ hp0 + 2 * P.sb ≤ x) → wm2 x = wm1 x) := by
    refine evalMemStmt_hIfZero_ex (e := eV dvTmp1) (om := om) (rem := rem1)
      (by omega) (by decide) (dv200 h200) hwm1_lt trivial
      (emit_eV hv1_t1) (by dsimp only [hExprCost] at *; omega)
      (fun h0 w1a r1a hfa hlt1a hr_b => ?_) (fun hne w1a r1a hfa hlt1a hr_b => ?_)
    · have hfc : fc = [] := by simp [fc, scZeroFCon, h0]
      have hops_e : ops = [] := by simp [ops, hfc]
      refine ⟨w1a, r1a, evalMemStmt_nop, by dsimp only [hExprCost] at *; omega,
        (hfa dvS1OpsLen (by decide)).trans (by simp [hOL1, hfc]),
        le_of_eq ((hfa dvHeap (by decide)).trans hHp1).symm,
        by rw [(hfa dvHeap (by decide)).trans hHp1]; omega,
        by rw [hops_e]; exact symOpsMem_nil _ _ _ _, fun x hx _ _ _ => hfa x hx⟩
    · have hSS_pos : 0 < P.S + P.smax := by omega
      have hfc : fc = [scZeroFCon P] := by simp [fc, scZeroFCon, hSS_pos]
      have hG1a : GridRegsOK tagOff P w1a :=
        gridRegsOK_of_frame hG1 fun x hx => hfa x (dvG_ge32 hx)
      have hOP1a : w1a dvS1OpsPtr = opsPtr := (hfa dvS1OpsPtr (by decide)).trans hOP1
      have hOL1a : w1a dvS1OpsLen = opsLen := (hfa dvS1OpsLen (by decide)).trans hOL1
      have hHp1a : w1a dvHeap = hp0 := (hfa dvHeap (by decide)).trans hHp1
      have ht1_1a : w1a dvTmp1 = P.S + P.smax := (hfa dvTmp1 (by decide)).trans hv1_t1
      have hm_lt : (P.R - 1) * P.S < P.R * P.S + P.smax := by
        have : (P.R - 1) * P.S + P.S = P.R * P.S := by rw [← Nat.succ_mul]; congr 1; omega
        omega
      have hRS_half : (P.R - 1) * P.S < 2 ^ (w - 1) := by
        have h1 : (P.R - 1) * P.S ≤ (P.R - 1) * P.S * P.cs := Nat.le_mul_of_pos_right _ (by omega)
        have h2 : (P.R - 1) * P.S * P.cs ≤ P.size := by
          dsimp only [GridParams.size]; exact Nat.mul_le_mul_right _ (le_of_lt hm_lt)
        omega
      have hcell_hi : (P.R - 1) * P.S * P.cs + P.cs ≤ P.size := by
        dsimp only [GridParams.size]; rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hm_lt
      have hRSCs_w : (P.R - 1) * P.S * P.cs < 2 ^ w := hHalf_w _ (by omega)
      have hGRSCs_w : P.gOff + (P.R - 1) * P.S * P.cs < 2 ^ w := hHalf_w _ (by omega)
      obtain ⟨wA, rA, eA, hrA, vA_ol, vA_hp, vA_a2, vA_0, vA_1, vA_2, vA_3, vA_4, vA_5, vA_6,
          frA⟩ :=
        evalMemStmt_hPushOpHdr hw hOps200 (by omega) (by omega) (by omega) (by omega)
          (om := om) (rem := r1a) hlt1a hOP1a hOL1a hHp1a (cE := eV dvTmp1)
          (tE := eAdd (eAdd (eV dvGTagOff) (eAdd (eV dvGSmax) (eC 7))) (eC 2)) (nE :=
            eV dvGSb) (by decide) (by decide) (by decide) (dv200 h200)
          ⟨⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩, trivial⟩ (dv200 h200)
          (fun w' h' => ⟨by repeat first | exact trivial | constructor,
            emit_eV ((h' dvTmp1 (by decide) (by decide)).trans ht1_1a)⟩)
          (fun w' h' => ⟨by repeat first | exact trivial | constructor,
            evalHExpr_add (evalHExpr_add (emit_eV ((h' dvGTagOff
            (by decide) (by decide) (by dsimp only [dvGTagOff]; omega)).trans
                hG1a.tagOff_eq))
            (evalHExpr_add (emit_eV ((h' dvGSmax (by decide) (by decide)
              (by dsimp only [dvGSmax]; omega)).trans
                hG1a.smax_eq)) (emit_eC (by omega)) (by omega))
            (by omega)) (evalHExpr_const h2_w) (by omega)⟩)
          (fun w' h' => ⟨by repeat first | exact trivial | constructor,
            emit_eV ((h' dvGSb (by decide) (by decide) (by dsimp only [dvGSb]; omega)).trans
                  hG1a.sb_eq)⟩)
          (by omega) (by omega) (hHalf_w _ (by omega)) (by dsimp only [hExprCost] at *; omega)
      have wA_lt := (evalMemStmt_props w R A u Dc (by omega) r1a _ w1a om wA om rA eA hlt1a).2
      have hGA : GridRegsOK tagOff P wA :=
        gridRegsOK_of_frame hG1a fun x hx => frA x (dvG_ge32 hx)
          (dvG_not_mem hx) (Or.inl (by have := dvG_lt200 hx; omega))
      have heB : evalHExpr w R A Dc wA (eAdd (eV dvGGOff)
          (eMul (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) (eV dvGCs))) =
          some (P.gOff + (P.R - 1) * P.S * P.cs) :=
        evalHExpr_add (emit_eV hGA.gOff_eq) (evalHExpr_mul (evalHExpr_mul
          (hExpr_sub_eq (emit_eV hGA.R_eq) (evalHExpr_const h1_w) hR hR_w)
          (emit_eV hGA.S_eq) (hHalf_w _ hRS_half) hS_half)
          (emit_eV hGA.cs_eq) hRSCs_w hCsHalf) hGRSCs_w
      obtain ⟨wB, rB, eB, hrB, vB_t2, frB⟩ :=
        evalMemStmt_hAssign (dst := dvTmp2)
          (e := eAdd (eV dvGGOff) (eMul (eMul (eSub (eV dvGR) (eC 1)) (eV dvGS)) (eV dvGCs)))
          (om := om) (rem := rA) (by omega) (by decide) ⟨(dv200 h200), ⟨⟨⟨(dv200 h200), trivial⟩,
          (dv200 h200)⟩, (dv200 h200)⟩⟩ wA_lt
          ⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩ heB
          (rem_step_ok hrem (rem_sub3 hrem1 hr_b hrA (le_refl _))
            (by
              dsimp only [hExprCost]
              linarith only [Nat.zero_le w, Nat.zero_le (P.sb * (300 * w + 1150))]))
      have wB_lt := (evalMemStmt_props w R A u Dc (by omega) rA _ wA om wB om rB eB wA_lt).2
      have hB_a2 : wB dvAcc2 = hp0 := (frB dvAcc2 (by decide) (by decide)).trans vA_a2
      have hB_cs : wB dvGCs = P.cs := (frB dvGCs (by decide) (by decide)).trans hGA.cs_eq
      have hB_sb : wB dvGSb = P.sb := (frB dvGSb (by decide) (by decide)).trans hGA.sb_eq
      let InvJ : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
        m ≤ P.sb ∧ w' dvGJBnd = P.sb ∧ w' dvGJ = P.sb - m ∧
        w' dvAcc2 = hp0 ∧ w' dvTmp2 = P.gOff + (P.R - 1) * P.S * P.cs ∧ w' dvGCs = P.cs ∧
        (∀ j < P.sb - m,
          w' (hp0 + 2 * j) = P.gOff + (P.R - 1) * P.S * P.cs + 3 + j ∧
          w' (hp0 + 2 * j + 1) = P.cs) ∧
        (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] → (x < hp0 ∨ hp0 + 2 * P.sb ≤ x) → w' x = wB x)
      let innerCost := 300 * w + 950
      have hInvJ_fr : ∀ m w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvJ m w1 → InvJ m w2 := by
        intro m w1 w2 heq ⟨hm, hb, hj, ha2, ht2, hcs, hargs, hoth⟩
        refine ⟨hm, (heq dvGJBnd (by decide)).symm.trans hb, (heq dvGJ (by decide)).symm.trans hj,
          (heq dvAcc2 (by decide)).symm.trans ha2, (heq dvTmp2 (by decide)).symm.trans ht2,
          (heq dvGCs (by decide)).symm.trans hcs,
          fun j hj' => ⟨(heq _ (by omega)).symm.trans (hargs j hj').1,
            (heq _ (by omega)).symm.trans (hargs j hj').2⟩,
          fun x hx hnot hdh => (heq x hx).symm.trans (hoth x hx hnot hdh)⟩
      have hInvJ_init : ∀ w1, (∀ x, 32 ≤ x → w1 x =
          Function.update (Function.update wB dvGJ 0) dvGJBnd P.sb x) → InvJ (P.sb - 0) w1 := by
        intro w1 h1
        have hup : ∀ x, x ∉ [dvGJ, dvGJBnd] → 32 ≤ x → w1 x = wB x := by
          intro x hnot hx
          rw [h1 x hx, Function.update_of_ne (fun h => hnot (by simp [h])),
            Function.update_of_ne (fun h => hnot (by simp [h]))]
        refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, fun j hj => by omega,
          fun x hx hnot _ => hup x hnot hx⟩
        · rw [h1 dvGJBnd (by decide), Function.update_self]
        · rw [h1 dvGJ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
        · rw [hup dvAcc2 (by decide) (by decide)]; exact hB_a2
        · rw [hup dvTmp2 (by decide) (by decide)]; exact vB_t2
        · rw [hup dvGCs (by decide) (by decide)]; exact hB_cs
      have hInvJ_lo : ∀ m w', InvJ m w' → w' dvGJBnd = P.sb ∧ w' dvGJ = P.sb - m ∧
          (0 < m → w' dvGJ < P.sb) := fun m w' ⟨hm, hb, hj, _, _, _, _, _⟩ =>
        ⟨hb, hj, fun h0 => by omega⟩
      let jBody := mSeqList
        [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvGJ)))
            (eAdd (eV dvTmp2) (eAdd (eC 3) (eV dvGJ))),
          hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvGJ)) (eC 1))) (eV dvGCs) ]
      have hStepJ := scZero_jStep (R := R) (A := A) (u := u) (Dc := Dc) hw P wB
        hCsHalf hScArgs hSizeW hcell_hi (by omega) hHpW
      obtain ⟨wJ, omJ, rJ, eJ, hrJ, hInvJ⟩ :=
        evalMemStmt_hForRange_run (by omega) dvGJ dvGJBnd (dv200 h200)
          (dv200 h200) (by decide) (eC 0) (eV dvGSb) jBody innerCost (by decide) (by decide)
          trivial (dv200 h200) wB om rB 0 P.sb wB_lt trivial (emit_eC (by omega))
          (fun w1 h1 => ⟨trivial, emit_eV ((h1 dvGSb (by decide) (by decide)).trans hB_sb)⟩)
          (by omega) (hHalf_w _ (by omega)) InvJ hInvJ_fr hInvJ_init hInvJ_lo hStepJ
          (rem_step_ok hrem (rem_sub2 (rem_sub3 hrem1 hr_b hrA (le_refl _)) hrB (le_refl _))
            (by
              have hmulJ : (P.sb - 0) * (innerCost + 174) ≤ P.sb * (300 * w + 1150) := by
                rw [Nat.sub_zero]; exact Nat.mul_le_mul_left _ (by dsimp only [innerCost]; omega)
              dsimp only [hExprCost]; linarith only [hmulJ, Nat.zero_le w]))
      have homJ : omJ = om :=
        evalMemStmt_om_eq (by omega) rB _ wB om wJ omJ rJ rfl eJ
      rw [homJ] at eJ
      rcases hInvJ with ⟨_, _, _, _, _, _, hJ_args, hJ_oth⟩
      rw [Nat.sub_zero] at hJ_args
      have hkeep_BJ : ∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd] → (x < hp0 ∨ hp0 + 2 * P.sb ≤ x) →
          wJ x = wB x := fun x hx hnot hdh => hJ_oth x hx hnot hdh
      have hkeep_AJ : ∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd, dvTmp2] →
          (x < hp0 ∨ hp0 + 2 * P.sb ≤ x) → wJ x = wA x := fun x hx hnot hdh =>
        (hkeep_BJ x hx (fun h => hnot (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h;
            rcases h with h | h <;> simp [h])) hdh).trans
          (frB x hx (fun h => hnot (by simp [h])))
      have hops_mem : SymOpsMem wJ (opsPtr + 7 * opsLen) hp0 (wJ dvHeap) ops := by
        have hJ_hp : wJ dvHeap = hp0 + 2 * P.sb := by
          rw [hkeep_AJ dvHeap (by decide) (by decide) (by dsimp only [dvHeap]; omega), vA_hp]
        have hkH : ∀ x, opsPtr + 7 * opsLen ≤ x → x < opsPtr + 7 * opsLen + 7 → wJ x = wA x :=
          fun x hx1 hx2 => hkeep_AJ x (by omega) (not_mem_of_200 (by decide) (by omega))
            (Or.inl (by omega))
        rw [hJ_hp, show ops = [((scZeroFCon P).shiftTag (tagOff + (P.smax + 7))).toSymOp] by
          simp [ops, hfc, gridBaseLib, FCon.shiftTag, FCon.toSymOp]; omega]
        rintro ⟨k, hk⟩
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        dsimp only [FCon.toSymOp, FCon.shiftTag, scZeroFCon, SymOpMem]
        refine ⟨rfl, (hkH _ (by omega) (by omega)).trans vA_0,
          (hkH _ (by omega) (by omega)).trans (by simpa using vA_1),
          (hkH _ (by omega) (by omega)).trans vA_2,
          (hkH _ (by omega) (by omega)).trans (by simpa [Nat.add_assoc, Nat.add_comm] using vA_3),
          (hkH _ (by omega) (by omega)).trans vA_4,
          (hkH _ (by omega) (by omega)).trans (by simpa using vA_5),
          (hkH _ (by omega) (by omega)).trans vA_6 |>.symm ▸ le_rfl,
          by rw [(hkH _ (by omega) (by omega)).trans vA_6]; simp, fun j => ?_⟩
        rw [(hkH _ (by omega) (by omega)).trans vA_6]
        have hsub := hJ_args j.val (by simpa [List.length_ofFn] using j.isLt)
        simp only [List.getElem_ofFn]
        exact hsub
      have hev_all := hMemStmt_seq_eq (by omega) hlt1a eA (hMemStmt_seq_eq (by omega) wA_lt eB eJ)
      have hJ_ol : wJ dvS1OpsLen = opsLen + 1 :=
        (hkeep_AJ dvS1OpsLen (by decide) (by decide) (by
          dsimp only [dvS1OpsLen]; omega)).trans vA_ol
      have hJ_hp : wJ dvHeap = hp0 + 2 * P.sb := by
        rw [hkeep_AJ dvHeap (by decide) (by decide) (by dsimp only [dvHeap]; omega), vA_hp]
      refine ⟨wJ, rJ, hev_all,
        rem_sub2 (rem_sub3 hr_b hrA hrB (le_refl _)) hrJ
          (by
            have hmulJ : (P.sb - 0) * (innerCost + 174) ≤ P.sb * (300 * w + 1150) := by
              rw [Nat.sub_zero]; exact Nat.mul_le_mul_left _ (by dsimp only [innerCost]; omega)
            dsimp only [hExprCost]; linarith only [hmulJ, Nat.zero_le w]),
        by rw [hfc]; exact hJ_ol, by rw [hJ_hp]; omega, by rw [hJ_hp], hops_mem,
        fun x hx hnot hdo hdh => ?_⟩
      exact (hkeep_AJ x hx (fun h => hnot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h <;> simp [h])) hdh).trans
        ((frA x hx (fun h => hnot (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h | h <;> simp [h])) hdo).trans (hfa x hx))
  refine ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm hev1 hev2,
    by dsimp only [hExprCost] at hrem hrem1 hrem2 ⊢; omega,
    hfc_le, hv2_ol, hv2_hp_lo, hv2_hp_hi, hops2, fun x hx hnot hdo hdh => ?_⟩
  exact (hfr2 x hx (fun h => hnot (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h <;> simp [h])) hdo hdh).trans
    (hfr1 x hx (fun h => hnot (by simp [h])))

lemma evalMemStmt_hS1EmitGridSc {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp0 : ℕ}
    (hR : 1 ≤ P.R) (hCsHalf : P.cs < 2 ^ (w - 1)) (hScArgs : 2 * P.sb + 1 < 2 ^ (w - 1))
    (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (hShW : 0 < P.sb → 0 < P.S → 1 < P.R → P.shOff + P.sb < 2 ^ (w - 1) ∧ P.shStr < 2 ^ (w - 1))
    (hTagW : tagOff + P.smax + 9 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 3) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + (10 * P.sb + 2) < 2 ^ w) (hOpsHalf : opsLen + 3 < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hG : GridRegsOK tagOff P wm)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : s1EmitGridScCost P.sb w ≤ rem) :
    let scFc := ((gridScCons P).map (FCon.shiftTag (gridBaseLib P.sb P.smax).length)).filter
      fun C => decide (0 < C.count)
    let ops := scFc.map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1EmitGridSc wm om rem = some (wm', om, rem') ∧
      rem - s1EmitGridScCost P.sb w ≤ rem' ∧
      ops.length ≤ 3 ∧ wm' dvS1OpsLen = opsLen + ops.length ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + (10 * P.sb + 2) ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (wm' dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvGJ, dvGJBnd, dvTmp1, dvTmp2, dvTmp7, dvTmp8, dvAcc2,
        dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + 3) ≤ x) →
        (x < hp0 ∨ hp0 + (10 * P.sb + 2) ≤ x) → wm' x = wm x) := by
  intro scFc ops
  have h200 : 200 ≤ 2 ^ w := by omega
  dsimp only [hS1EmitGridSc]
  refine evalMemStmt_hIfZero_ex (by omega) (by decide) (dv200 h200) hwm trivial
    (emit_eV hG.sb_eq) (by dsimp only [hExprCost, s1EmitGridScCost] at *; omega)
    (fun h0 wm1 rem1 hfa hlt1 hr_b => ?_) (fun hne wm1 rem1 hfa hlt1 hr_b => ?_)
  · have hsb0 : P.sb = 0 := h0
    have hsc : scFc = [] := by simp [scFc, gridScCons, hsb0]
    have hops_e : ops = [] := by simp [ops, hsc]
    refine ⟨wm1, rem1, evalMemStmt_nop, by dsimp only [hExprCost, s1EmitGridScCost] at *; omega,
      by simp [hops_e], (hfa dvS1OpsLen (by decide)).trans (by simp [hOL, hops_e]),
      le_of_eq ((hfa dvHeap (by decide)).trans hHp).symm,
      by rw [(hfa dvHeap (by decide)).trans hHp]; omega,
      by rw [hops_e]; exact symOpsMem_nil _ _ _ _, fun x hx _ _ _ => hfa x hx⟩
  · have hSbPos : 0 < P.sb := by omega
    have hG1 : GridRegsOK tagOff P wm1 :=
      gridRegsOK_of_frame hG fun x hx => hfa x (dvG_ge32 hx)
    have hOP1 : wm1 dvS1OpsPtr = opsPtr := (hfa dvS1OpsPtr (by decide)).trans hOP
    have hOL1 : wm1 dvS1OpsLen = opsLen := (hfa dvS1OpsLen (by decide)).trans hOL
    have hHp1 : wm1 dvHeap = hp0 := (hfa dvHeap (by decide)).trans hHp
    let fc0 := [scSeedFCon P].filter fun C => decide (0 < C.count)
    let fc1 := [scPropFCon P].filter fun C => decide (0 < C.count)
    let fc2 := [scZeroFCon P].filter fun C => decide (0 < C.count)
    let ops0 := fc0.map fun C =>
      ((C.shiftTag (gridBaseLib P.sb P.smax).length).shiftTag tagOff).toSymOp
    let ops1 := fc1.map fun C =>
      ((C.shiftTag (gridBaseLib P.sb P.smax).length).shiftTag tagOff).toSymOp
    let ops2 := fc2.map fun C =>
      ((C.shiftTag (gridBaseLib P.sb P.smax).length).shiftTag tagOff).toSymOp
    have hsb_le : P.sb * (300 * w + 1700) + P.sb * (300 * w + 2000) +
        P.sb * (300 * w + 1150) ≤ P.sb * (900 * w + 5000) := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact Nat.mul_le_mul_left P.sb (by omega)
    have hrem1' : (pushOpHdrCost w + 200 * w + 1300 + P.sb * (300 * w + 1700)) +
        (pushOpHdrCost w + 200 * w + 1300 + P.sb * (300 * w + 2000)) +
        (pushOpHdrCost w + 200 * w + 1350 + P.sb * (300 * w + 1150)) ≤ rem1 := by
      dsimp only [hExprCost, s1EmitGridScCost] at hrem hr_b ⊢; omega
    obtain ⟨w1, r1, e1, hr1, hfc0_le, v1_ol, v1_hp_lo, v1_hp_hi, hops1, fr1⟩ :=
      evalMemStmt_hS1EmitGridScSeed hw P hR hSbPos hCsHalf hScArgs hSizeW hShW hTagW
        (by omega) hOps200 (by omega) (by omega) (om := om) (rem := rem1) hlt1 hG1 hOP1 hOL1 hHp1
        (by omega)
    have w1_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om w1 om r1 e1 hlt1).2
    let hp1 := w1 dvHeap
    have hG2 : GridRegsOK tagOff P w1 :=
      gridRegsOK_of_frame hG1 fun x hx => fr1 x (dvG_ge32 hx)
        (dvG_not_mem hx) (Or.inl (by have := dvG_lt200 hx; omega))
        (Or.inl (by have := dvG_lt200 hx; omega))
    have hOP2 : w1 dvS1OpsPtr = opsPtr :=
      (fr1 dvS1OpsPtr (by decide) (by decide) (by dsimp only [dvS1OpsPtr]; omega)
        (by dsimp only [dvS1OpsPtr]; omega)).trans hOP1
    obtain ⟨w2, r2, e2, hr2, hfc1_le, v2_ol, v2_hp_lo, v2_hp_hi, hops2, fr2⟩ :=
      evalMemStmt_hS1EmitGridScProp hw P hR hSbPos hCsHalf hScArgs hSizeW hTagW
        (by omega) hOps200 (by omega) (by omega) (om := om) (rem := r1) w1_lt hG2 hOP2 v1_ol rfl
        (by omega)
    have w2_lt := (evalMemStmt_props w R A u Dc (by omega) r1 _ w1 om w2 om r2 e2 w1_lt).2
    let hp2 := w2 dvHeap
    have hG3 : GridRegsOK tagOff P w2 :=
      gridRegsOK_of_frame hG2 fun x hx => fr2 x (dvG_ge32 hx)
        (dvG_not_mem hx) (Or.inl (by have := dvG_lt200 hx; omega))
        (Or.inl (by have := dvG_lt200 hx; omega))
    have hOP3 : w2 dvS1OpsPtr = opsPtr :=
      (fr2 dvS1OpsPtr (by decide) (by decide) (by dsimp only [dvS1OpsPtr]; omega)
        (by dsimp only [dvS1OpsPtr]; omega)).trans hOP2
    obtain ⟨w3, r3, e3, hr3, hfc2_le, v3_ol, v3_hp_lo, v3_hp_hi, hops3, fr3⟩ :=
      evalMemStmt_hS1EmitGridScZero hw P hR hSbPos hCsHalf hScArgs hSizeW hTagW
        (by omega) hOps200 (by omega) (by omega) (om := om) (rem := r2) w2_lt hG3 hOP3 v2_ol rfl
        (by omega)
    have hev23 := evalMemStmt_seq_of_pair (by omega) w1_lt e2 e3
    have hev13 := evalMemStmt_seq_of_pair (by omega) hlt1 e1 hev23
    have hsc_eq : scFc = ((fc0 ++ fc1 ++ fc2).map (FCon.shiftTag (gridBaseLib P.sb P.smax).length))
      := by
      dsimp only [scFc, gridScCons, fc0, fc1, fc2]
      rw [if_pos hSbPos]
      simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, List.map_append,
        List.append_assoc]
      have hcnt : ∀ (C : FCon) (k : ℕ), (C.shiftTag k).count = C.count := fun _ _ => rfl
      simp only [hcnt]
      split_ifs <;> simp
    have hops_eq : ops = ops0 ++ ops1 ++ ops2 := by
      dsimp only [ops, ops0, ops1, ops2]
      rw [hsc_eq]; simp [List.map_map, List.map_append, Function.comp_def, List.append_assoc]
    have hfc0_l : fc0.length ≤ 1 := hfc0_le
    have hfc1_l : fc1.length ≤ 1 := hfc1_le
    have hfc2_l : fc2.length ≤ 1 := hfc2_le
    have ho0_l : ops0.length = fc0.length := by simp [ops0]
    have ho1_l : ops1.length = fc1.length := by simp [ops1]
    have hv1_o : w1 dvS1OpsLen = opsLen + fc0.length := v1_ol
    have hv2_o : w2 dvS1OpsLen = opsLen + fc0.length + fc1.length := v2_ol
    have hhp1_d : hp1 = w1 dvHeap := rfl
    have hhp2_d : hp2 = w2 dvHeap := rfl
    have hops1_f : SymOpsMem w3 (opsPtr + 7 * opsLen) hp0 hp1 ops0 :=
      symOpsMem_frame hops1
        (fun x hx1 hx2 => (fr3 x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inl (by simp [ops0] at hx2; omega)) (Or.inl (by omega))).trans
          (fr2 x (by omega) (not_mem_of_200 (by decide) (by omega))
            (Or.inl (by simp [ops0] at hx2; omega)) (Or.inl (by omega))))
        (fun x hx1 hx2 => (fr3 x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inr (by omega)) (Or.inl (by omega))).trans
          (fr2 x (by omega) (not_mem_of_200 (by decide) (by omega))
            (Or.inr (by omega)) (Or.inl (by omega))))
    have hops2_f : SymOpsMem w3 (opsPtr + 7 * opsLen + 7 * ops0.length) hp1 hp2 ops1 := by
      rw [show opsPtr + 7 * opsLen + 7 * ops0.length = opsPtr + 7 * (opsLen + fc0.length) by
        simp [ops0]; omega]
      exact symOpsMem_frame hops2
        (fun x hx1 hx2 => fr3 x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inl (by simp [ops1] at hx2; omega)) (Or.inl (by omega)))
        (fun x hx1 hx2 => fr3 x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inr (by omega)) (Or.inl (by omega)))
    have hops12 := symOpsMem_append hops1_f hops2_f (by omega) (by omega)
    have hops123 := symOpsMem_append hops12 (by
      rw [show opsPtr + 7 * opsLen + 7 * (ops0 ++ ops1).length =
        opsPtr + 7 * (opsLen + fc0.length + fc1.length) by simp [ops0, ops1]; omega]
      exact hops3) (by omega) (by omega)
    rw [← hops_eq] at hops123
    have hops_len_eq : ops.length = fc0.length + fc1.length + fc2.length := by
      rw [hops_eq]; simp [ops0, ops1, ops2, Nat.add_assoc]
    refine ⟨w3, r3, hev13, by dsimp only [hExprCost, s1EmitGridScCost] at *; omega,
      by omega, by rw [v3_ol, hops_len_eq]; ring, by omega, by omega, hops123,
      fun x hx hnot hdo hdh => ?_⟩
    exact (fr3 x hx (fun h => hnot (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h | h | h | h | h | h <;> simp [h])) (by omega) (by omega)).trans
      ((fr2 x hx (fun h => hnot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h | h | h | h | h <;> simp [h])) (by omega) (by omega)).trans
        ((fr1 x hx hnot (by omega) (by omega)).trans (hfa x hx)))

lemma evalMemStmt_hS1EmitGridCore {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp0 : ℕ}
    (hR : 1 ≤ P.R) (hCsHalf : P.cs < 2 ^ (w - 1))
    (hSbArg : P.sb + 4 < 2 ^ (w - 1)) (hScArgs : 2 * P.sb + 1 < 2 ^ (w - 1))
    (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (hSrcW : P.srcOff < 2 ^ (w - 1)) (hSrcLenW : P.srcLen < 2 ^ (w - 1))
    (hShW : 0 < P.sb → 0 < P.S → 1 < P.R → P.shOff + P.sb < 2 ^ (w - 1) ∧ P.shStr < 2 ^ (w - 1))
    (hTagW : tagOff + P.smax + 9 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + gridNumOps P.smax) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + gridArgsCap P < 2 ^ w) (hOpsHalf : opsLen + gridNumOps P.smax < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hG : GridRegsOK tagOff P wm)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : s1EmitGridCoreCost P.sb P.smax w ≤ rem) :
    let ops := (gridCons P).map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1EmitGridCore wm om rem = some (wm', om, rem') ∧
      rem - s1EmitGridCoreCost P.sb P.smax w ≤ rem' ∧
      ops.length ≤ gridNumOps P.smax ∧ wm' dvS1OpsLen = opsLen + ops.length ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + gridArgsCap P ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (wm' dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvGLoop, dvGLoopBnd, dvGJ, dvGJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp7,
        dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + gridNumOps P.smax) ≤ x) →
        (x < hp0 ∨ hp0 + gridArgsCap P ≤ x) → wm' x = wm x) := by
  intro ops
  dsimp only [gridNumOps, gridArgsCap] at hOpsDisj hHpW hOpsHalf ⊢
  obtain ⟨wm1, rem1, hev1, hrem1, hlen1, hv1_ol, hv1_hp_lo, hv1_hp_hi, hops1, hfr1⟩ :=
    evalMemStmt_hS1EmitGridBaseFixed hw P hR hCsHalf hSizeW hSrcW hSrcLenW (by omega)
      (by omega) hOps200 (by omega) (by omega) (om := om) (rem := rem) hwm hG hOP hOL hHp
      (by dsimp only [s1EmitGridCoreCost] at hrem; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  let hp1 := wm1 dvHeap
  let opsB := ([ bitTrueFCon (if 0 < P.S then 1 else 0) (P.gOff + 2) 0,
     bitFalseFCon (P.S - 1) (P.gOff + P.cs + 2) P.cs,
     bitsEq2FCon ((P.R - 1) * P.S) (P.gOff + 2) P.cs (P.gOff + P.S * P.cs + 2) P.cs,
     bitFalseFCon P.smax (P.gOff + P.R * P.S * P.cs + 2) P.cs,
     srcPrefixFCon P, srcMarkFCon P, srcTailFCon P ].filter fun C => decide (0 < C.count)).map
    fun C => (C.shiftTag tagOff).toSymOp
  have hG1 : GridRegsOK tagOff P wm1 :=
    gridRegsOK_of_frame hG fun x hx => hfr1 x (dvG_ge32 hx)
      (dvG_not_mem hx) (Or.inl (by have := dvG_lt200 hx; omega))
        (Or.inl (by have := dvG_lt200 hx; omega))
  have hOP1 : wm1 dvS1OpsPtr = opsPtr :=
    (hfr1 dvS1OpsPtr (by decide) (by decide) (by dsimp only [dvS1OpsPtr]; omega)
      (by dsimp only [dvS1OpsPtr]; omega)).trans hOP
  obtain ⟨wm2, rem2, hev2, hrem2, hlen2, hv2_ol, hv2_hp_lo, hv2_hp_hi, hops2, hfr2⟩ :=
    evalMemStmt_hS1EmitGridShiftCopy hw P hR hCsHalf hSbArg hSizeW (by omega)
      (by omega) hOps200 (by omega) (by omega) (om := om) (rem := rem1)
      hwm1_lt hG1 hOP1 hv1_ol rfl
      (by dsimp only [s1EmitGridCoreCost] at hrem hrem1 ⊢; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  let hp2 := wm2 dvHeap
  let opsSC := (((List.range (P.smax + 1)).map (shiftCopyFCon P)).filter
    fun C => decide (0 < C.count)).map fun C => (C.shiftTag tagOff).toSymOp
  have hG2 : GridRegsOK tagOff P wm2 :=
    gridRegsOK_of_frame hG1 fun x hx => hfr2 x (dvG_ge32 hx)
      (dvG_not_mem hx) (Or.inl (by have := dvG_lt200 hx; omega))
        (Or.inl (by have := dvG_lt200 hx; omega))
  have hOP2 : wm2 dvS1OpsPtr = opsPtr :=
    (hfr2 dvS1OpsPtr (by decide) (by decide) (by dsimp only [dvS1OpsPtr]; omega)
      (by dsimp only [dvS1OpsPtr]; omega)).trans hOP1
  obtain ⟨wm3, rem3, hev3, hrem3, hlen3, hv3_ol, hv3_hp_lo, hv3_hp_hi, hops3, hfr3⟩ :=
    evalMemStmt_hS1EmitGridSc hw P hR hCsHalf hScArgs hSizeW hShW hTagW
      (by omega) hOps200 (by omega) (by omega) (om := om) (rem := rem2)
      hwm2_lt hG2 hOP2 hv2_ol rfl
      (by dsimp only [s1EmitGridCoreCost] at hrem hrem1 hrem2 ⊢; omega)
  let opsSc := (((gridScCons P).map (FCon.shiftTag (gridBaseLib P.sb P.smax).length)).filter
    fun C => decide (0 < C.count)).map fun C => (C.shiftTag tagOff).toSymOp
  have hgrid_eq : ops = opsB ++ opsSC ++ opsSc := by
    dsimp only [ops, opsB, opsSC, opsSc, gridCons, gridRawCons, gridBaseCons]
    simp only [List.filter_append, List.map_append, List.append_assoc]
  have hB_l : opsB.length ≤ 7 := hlen1
  have hSC_l : opsSC.length ≤ P.smax + 1 := hlen2
  have hSc_l : opsSc.length ≤ 3 := hlen3
  have hv1_o : wm1 dvS1OpsLen = opsLen + opsB.length := hv1_ol
  have hv2_o : wm2 dvS1OpsLen = opsLen + opsB.length + opsSC.length := hv2_ol
  have hhp1_d : hp1 = wm1 dvHeap := rfl
  have hhp2_d : hp2 = wm2 dvHeap := rfl
  have hops1_f : SymOpsMem wm3 (opsPtr + 7 * opsLen) hp0 hp1 opsB :=
    symOpsMem_frame hops1
      (fun x hx1 hx2 => (hfr3 x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))).trans
        (hfr2 x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inl (by omega)) (Or.inl (by omega))))
      (fun x hx1 hx2 => (hfr3 x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inr (by omega)) (Or.inl (by omega))).trans
        (hfr2 x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inr (by omega)) (Or.inl (by omega))))
  have hops2_f : SymOpsMem wm3 (opsPtr + 7 * opsLen + 7 * opsB.length) hp1 hp2 opsSC := by
    rw [show opsPtr + 7 * opsLen + 7 * opsB.length = opsPtr + 7 * (opsLen + opsB.length) by omega]
    exact symOpsMem_frame hops2
      (fun x hx1 hx2 => hfr3 x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)))
      (fun x hx1 hx2 => hfr3 x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inr (by omega)) (Or.inl (by omega)))
  have hops12 := symOpsMem_append hops1_f hops2_f (by omega) (by omega)
  have hops123 := symOpsMem_append hops12 (by
    rw [show opsPtr + 7 * opsLen + 7 * (opsB ++ opsSC).length =
      opsPtr + 7 * (opsLen + opsB.length + opsSC.length) by simp; omega]
    exact hops3) (by omega) (by omega)
  rw [← hgrid_eq] at hops123
  have hops_len_eq : ops.length = opsB.length + opsSC.length + opsSc.length := by
    rw [hgrid_eq]; simp [Nat.add_assoc]
  refine ⟨wm3, rem3, hMemStmt_seq_eq (by omega) hwm hev1
      (hMemStmt_seq_eq (by omega) hwm1_lt hev2 hev3),
    by dsimp only [s1EmitGridCoreCost] at hrem hrem1 hrem2 hrem3 ⊢; omega,
    by rw [hops_len_eq]; omega, by rw [hv3_ol, hops_len_eq]; ring,
    by omega, by omega, hops123, fun x hx hnot hdo hdh => ?_⟩
  exact (hfr3 x hx (fun h => hnot (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h | h | h | h | h | h | h <;> simp [h])) (by omega) (by omega)).trans
    ((hfr2 x hx (fun h => hnot (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h | h | h | h | h | h | h | h <;> simp [h])) (by omega)
      (by omega)).trans (hfr1 x hx (fun h => hnot (by
    simp only [List.mem_cons, List.not_mem_nil,
      or_false] at h ⊢; rcases h with h | h | h | h | h | h | h | h <;> simp [h]))
      (by omega) (by omega)))

private lemma grid_load_1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    {tE sOE sLE rE sE gOE : HExpr}
    (htD : tE.depth ≤ 32) (hsOD : sOE.depth ≤ 32) (hsLD : sLE.depth ≤ 32)
    (hrD : rE.depth ≤ 32) (hsD : sE.depth ≤ 32) (hgD : gOE.depth ≤ 32)
    (htV : tE.VarsIn 32 (2 ^ w)) (hsOV : sOE.VarsIn 32 (2 ^ w)) (hsLV : sLE.VarsIn 32 (2 ^ w))
    (hrV : rE.VarsIn 32 (2 ^ w)) (hsV : sE.VarsIn 32 (2 ^ w)) (hgV : gOE.VarsIn 32 (2 ^ w))
    (htE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      tE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' tE = some tagOff)
    (hsOE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      sOE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' sOE = some P.srcOff)
    (hsLE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      sLE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' sLE = some P.srcLen)
    (hrE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      rE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' rE = some P.R)
    (hsE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      sE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' sE = some P.S)
    (hgOE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      gOE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' gOE = some P.gOff)
    {rem : ℕ} (hrem : 200 +
      hExprCost w tE + hExprCost w sOE + hExprCost w sLE + hExprCost w rE + hExprCost w sE +
      hExprCost w gOE ≤ rem) :
    ∃ (w6 : ℕ → ℕ) (r6 : ℕ),
      (∀ (sTail : MemStmt) (wF : ℕ → ℕ) (rF : ℕ),
        evalMemStmt w R A u Dc sTail w6 om r6 = some (wF, om, rF) →
        evalMemStmt w R A u Dc
          (mSeqList [hAssign dvGTagOff tE, hAssign dvGSrcOff sOE, hAssign dvGSrcLen sLE,
            hAssign dvGR rE, hAssign dvGS sE, hAssign dvGGOff gOE, sTail])
          wm om rem = some (wF, om, rF)) ∧
      rem - (200 + hExprCost w tE + hExprCost w sOE + hExprCost w sLE + hExprCost w rE +
        hExprCost w sE + hExprCost w gOE) ≤ r6 ∧
      (∀ a, w6 a < 2 ^ w) ∧ w6 dvGTagOff = tagOff ∧ w6 dvGSrcOff = P.srcOff ∧
      w6 dvGSrcLen = P.srcLen ∧ w6 dvGR = P.R ∧ w6 dvGS = P.S ∧ w6 dvGGOff = P.gOff ∧
      (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff] →
        w6 x = wm x) := by
  have ht0 := htE wm (fun _ _ _ => rfl)
  obtain ⟨w1, r1, e1, hr1, v1, fr1⟩ :=
    evalMemStmt_hAssign (dst := dvGTagOff) (om := om) (rem := rem)
      (by omega) htD htV hwm ht0.1 ht0.2
      (by omega)
  have w1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om w1 om r1 e1 hwm).2
  have hsO1 := hsOE w1 (fun x hx hnot => fr1 x hx (ne_of_not_mem (hn := hnot)))
  obtain ⟨w2, r2, e2, hr2, v2, fr2⟩ :=
    evalMemStmt_hAssign (dst := dvGSrcOff) (om := om) (rem := r1)
      (by omega) hsOD hsOV w1_lt hsO1.1 hsO1.2
      (by omega)
  have w2_lt := (evalMemStmt_props w R A u Dc (by omega) r1 _ w1 om w2 om r2 e2 w1_lt).2
  have hk2 : ∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff] → w2 x = wm x := fun x hx hnot =>
    (fr2 x hx (ne_of_not_mem (hn := hnot))).trans (fr1 x hx (ne_of_not_mem (hn := hnot)))
  have hsL2 := hsLE w2 (fun x hx hnot => hk2 x hx (fun h => hnot (mem_sub_all h)))
  obtain ⟨w3, r3, e3, hr3, v3, fr3⟩ :=
    evalMemStmt_hAssign (dst := dvGSrcLen) (om := om) (rem := r2)
      (by omega) hsLD hsLV w2_lt hsL2.1 hsL2.2
      (by omega)
  have w3_lt := (evalMemStmt_props w R A u Dc (by omega) r2 _ w2 om w3 om r3 e3 w2_lt).2
  have hk3 : ∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen] → w3 x = wm x := fun x hx hnot =>
    (fr3 x hx (ne_of_not_mem (hn := hnot))).trans (hk2 x hx (fun h => hnot (mem_sub_all h)))
  have hr3' := hrE w3 (fun x hx hnot => hk3 x hx (fun h => hnot (mem_sub_all h)))
  obtain ⟨w4, r4, e4, hr4, v4, fr4⟩ :=
    evalMemStmt_hAssign (dst := dvGR) (om := om) (rem := r3)
      (by omega) hrD hrV w3_lt hr3'.1 hr3'.2
      (by omega)
  have w4_lt := (evalMemStmt_props w R A u Dc (by omega) r3 _ w3 om w4 om r4 e4 w3_lt).2
  have hk4 : ∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR] → w4 x = wm x :=
    fun x hx hnot => (fr4 x hx (ne_of_not_mem (hn := hnot))).trans
      (hk3 x hx (fun h => hnot (mem_sub_all h)))
  have hs4 := hsE w4 (fun x hx hnot => hk4 x hx (fun h => hnot (mem_sub_all h)))
  obtain ⟨w5, r5, e5, hr5, v5, fr5⟩ :=
    evalMemStmt_hAssign (dst := dvGS) (om := om) (rem := r4)
      (by omega) hsD hsV w4_lt hs4.1 hs4.2
      (by omega)
  have w5_lt := (evalMemStmt_props w R A u Dc (by omega) r4 _ w4 om w5 om r5 e5 w4_lt).2
  have hk5 : ∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS] → w5 x = wm x :=
    fun x hx hnot => (fr5 x hx (ne_of_not_mem (hn := hnot))).trans
      (hk4 x hx (fun h => hnot (mem_sub_all h)))
  have hg5 := hgOE w5 (fun x hx hnot => hk5 x hx (fun h => hnot (mem_sub_all h)))
  obtain ⟨w6, r6, e6, hr6, v6, fr6⟩ :=
    evalMemStmt_hAssign (dst := dvGGOff) (om := om) (rem := r5)
      (by omega) hgD hgV w5_lt hg5.1 hg5.2
      (by omega)
  have w6_lt := (evalMemStmt_props w R A u Dc (by omega) r5 _ w5 om w6 om r6 e6 w5_lt).2
  have hk6 : ∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff] →
      w6 x = wm x := fun x hx hnot => (fr6 x hx (ne_of_not_mem (hn := hnot))).trans
    (hk5 x hx (fun h => hnot (mem_sub_all h)))
  refine ⟨w6, r6, fun sTail wF rF hs =>
      hMemStmt_seq_eq (by omega) hwm e1 (hMemStmt_seq_eq (by omega) w1_lt e2
        (hMemStmt_seq_eq (by omega) w2_lt e3 (hMemStmt_seq_eq (by omega) w3_lt e4
          (hMemStmt_seq_eq (by omega) w4_lt e5 (hMemStmt_seq_eq (by omega) w5_lt e6 hs))))),
    by omega, w6_lt,
    (fr6 _ (by decide) (by decide)).trans ((fr5 _ (by decide) (by decide)).trans
      ((fr4 _ (by decide) (by decide)).trans ((fr3 _ (by decide) (by decide)).trans
        ((fr2 _ (by decide) (by decide)).trans v1)))),
    (fr6 _ (by decide) (by decide)).trans ((fr5 _ (by decide) (by decide)).trans
      ((fr4 _ (by decide) (by decide)).trans ((fr3 _ (by decide) (by decide)).trans v2))),
    (fr6 _ (by decide) (by decide)).trans ((fr5 _ (by decide) (by decide)).trans
      ((fr4 _ (by decide) (by decide)).trans v3)),
    (fr6 _ (by decide) (by decide)).trans ((fr5 _ (by decide) (by decide)).trans v4),
    (fr6 _ (by decide) (by decide)).trans v5, v6, hk6⟩

private lemma grid_load_regs {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {tagOff : ℕ} (P : GridParams) (hCsHalf : P.cs < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    {tE sOE sLE rE sE gOE shOE shSE sbE smE : HExpr}
    (htD : tE.depth ≤ 32) (hsOD : sOE.depth ≤ 32) (hsLD : sLE.depth ≤ 32)
    (hrD : rE.depth ≤ 32) (hsD : sE.depth ≤ 32) (hgD : gOE.depth ≤ 32)
    (hshOD : shOE.depth ≤ 32) (hshSD : shSE.depth ≤ 32) (hsbD : sbE.depth ≤ 32)
    (hsmD : smE.depth ≤ 32)
    (htV : tE.VarsIn 32 (2 ^ w)) (hsOV : sOE.VarsIn 32 (2 ^ w)) (hsLV : sLE.VarsIn 32 (2 ^ w))
    (hrV : rE.VarsIn 32 (2 ^ w)) (hsV : sE.VarsIn 32 (2 ^ w)) (hgV : gOE.VarsIn 32 (2 ^ w))
    (hshOV : shOE.VarsIn 32 (2 ^ w)) (hshSV : shSE.VarsIn 32 (2 ^ w))
    (hsbV : sbE.VarsIn 32 (2 ^ w)) (hsmV : smE.VarsIn 32 (2 ^ w))
    (htE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      tE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' tE = some tagOff)
    (hsOE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      sOE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' sOE = some P.srcOff)
    (hsLE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      sLE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' sLE = some P.srcLen)
    (hrE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      rE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' rE = some P.R)
    (hsE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      sE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' sE = some P.S)
    (hgOE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      gOE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' gOE = some P.gOff)
    (hshOE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      shOE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' shOE = some P.shOff)
    (hshSE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      shSE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' shSE = some P.shStr)
    (hsbE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      sbE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' sbE = some P.sb)
    (hsmE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      smE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' smE = some P.smax)
    {rem : ℕ} (hrem : 300 * w + 1000 +
      hExprCost w tE + hExprCost w sOE + hExprCost w sLE + hExprCost w rE + hExprCost w sE +
      hExprCost w gOE + hExprCost w shOE + hExprCost w shSE + hExprCost w sbE +
      hExprCost w smE ≤ rem) :
    ∃ (w11 : ℕ → ℕ) (r11 : ℕ),
      (∀ (sTail : MemStmt) (wF : ℕ → ℕ) (rF : ℕ),
        evalMemStmt w R A u Dc sTail w11 om r11 = some (wF, om, rF) →
        evalMemStmt w R A u Dc
          (mSeqList
            [ hAssign dvGTagOff tE, hAssign dvGSrcOff sOE, hAssign dvGSrcLen sLE,
              hAssign dvGR rE, hAssign dvGS sE, hAssign dvGGOff gOE, hAssign dvGShOff shOE,
              hAssign dvGShStr shSE, hAssign dvGSb sbE, hAssign dvGSmax smE,
              hAssign dvGCs (eAdd (eV dvGSb) (eC 3)), sTail ])
          wm om rem = some (wF, om, rF)) ∧
      rem - (300 * w + 1000 +
        hExprCost w tE + hExprCost w sOE + hExprCost w sLE + hExprCost w rE + hExprCost w sE +
        hExprCost w gOE + hExprCost w shOE + hExprCost w shSE + hExprCost w sbE +
        hExprCost w smE) ≤ r11 ∧
      (∀ a, w11 a < 2 ^ w) ∧ GridRegsOK tagOff P w11 ∧
      (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff,
        dvGShStr, dvGSb, dvGSmax, dvGCs] → w11 x = wm x) := by
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h3_w : 3 < 2 ^ w := by calc 3 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  obtain ⟨w6, r6, hev16, hr6, w6_lt, u1, u2, u3, u4, u5, u6, hk6⟩ :=
    grid_load_1 hw P hwm htD hsOD hsLD hrD hsD hgD htV hsOV hsLV hrV hsV hgV
      htE hsOE hsLE hrE hsE hgOE (om := om) (rem := rem) (by omega)
  have hshO6 := hshOE w6 (fun x hx hnot => hk6 x hx (fun h => hnot (mem_sub_all h)))
  obtain ⟨w7, r7, e7, hr7, v7, fr7⟩ :=
    evalMemStmt_hAssign (dst := dvGShOff) (om := om) (rem := r6)
      (by omega) hshOD hshOV w6_lt hshO6.1 hshO6.2
      (by omega)
  have w7_lt := (evalMemStmt_props w R A u Dc (by omega) r6 _ w6 om w7 om r7 e7 w6_lt).2
  have hk7 : ∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff] →
      w7 x = wm x := fun x hx hnot => (fr7 x hx (ne_of_not_mem (hn := hnot))).trans
    (hk6 x hx (fun h => hnot (mem_sub_all h)))
  have hshS7 := hshSE w7 (fun x hx hnot => hk7 x hx (fun h => hnot (mem_sub_all h)))
  obtain ⟨w8, r8, e8, hr8, v8, fr8⟩ :=
    evalMemStmt_hAssign (dst := dvGShStr) (om := om) (rem := r7)
      (by omega) hshSD hshSV w7_lt hshS7.1 hshS7.2
      (by omega)
  have w8_lt := (evalMemStmt_props w R A u Dc (by omega) r7 _ w7 om w8 om r8 e8 w7_lt).2
  have hk8 : ∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff,
      dvGShStr] → w8 x = wm x := fun x hx hnot => (fr8 x hx (ne_of_not_mem (hn := hnot))).trans
    (hk7 x hx (fun h => hnot (mem_sub_all h)))
  have hsb8 := hsbE w8 (fun x hx hnot => hk8 x hx (fun h => hnot (mem_sub_all h)))
  obtain ⟨w9, r9, e9, hr9, v9, fr9⟩ :=
    evalMemStmt_hAssign (dst := dvGSb) (om := om) (rem := r8)
      (by omega) hsbD hsbV w8_lt hsb8.1 hsb8.2
      (by omega)
  have w9_lt := (evalMemStmt_props w R A u Dc (by omega) r8 _ w8 om w9 om r9 e9 w8_lt).2
  have hk9 : ∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff,
      dvGShStr, dvGSb] → w9 x = wm x := fun x hx hnot =>
    (fr9 x hx (ne_of_not_mem (hn := hnot))).trans (hk8 x hx (fun h => hnot (mem_sub_all h)))
  have hsm9 := hsmE w9 (fun x hx hnot => hk9 x hx (fun h => hnot (mem_sub_all h)))
  obtain ⟨w10, r10, e10, hr10, v10, fr10⟩ :=
    evalMemStmt_hAssign (dst := dvGSmax) (om := om) (rem := r9)
      (by omega) hsmD hsmV w9_lt hsm9.1 hsm9.2
      (by omega)
  have w10_lt := (evalMemStmt_props w R A u Dc (by omega) r9 _ w9 om w10 om r10 e10 w9_lt).2
  have hk10 : ∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff,
      dvGShStr, dvGSb, dvGSmax] → w10 x = wm x := fun x hx hnot =>
    (fr10 x hx (ne_of_not_mem (hn := hnot))).trans (hk9 x hx (fun h => hnot (mem_sub_all h)))
  have w10_sb : w10 dvGSb = P.sb := (fr10 dvGSb (by decide) (by decide)).trans v9
  obtain ⟨w11, r11, e11, hr11, v11, fr11⟩ :=
    evalMemStmt_hAssign (dst := dvGCs) (e := eAdd (eV dvGSb) (eC 3)) (om := om) (rem := r10)
      (by omega) (by decide) ⟨(dv200 h200), trivial⟩ w10_lt ⟨trivial, trivial⟩
      (evalHExpr_add (emit_eV w10_sb) (evalHExpr_const h3_w) (hHalf_w _ hCsHalf))
      (by
        dsimp only [hExprCost] at ⊢; omega)
  have w11_lt := (evalMemStmt_props w R A u Dc (by omega) r10 _ w10 om w11 om r11 e11 w10_lt).2
  have hk11 : ∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff,
      dvGShStr, dvGSb, dvGSmax, dvGCs] → w11 x = wm x := fun x hx hnot =>
    (fr11 x hx (ne_of_not_mem (hn := hnot))).trans (hk10 x hx (fun h => hnot (mem_sub_all h)))
  have hk6_11 : ∀ x, 32 ≤ x → x ∉ [dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] →
      w11 x = w6 x := fun x hx hnot =>
    (fr11 x hx (ne_of_not_mem (hn := hnot))).trans
      ((fr10 x hx (ne_of_not_mem (hn := hnot))).trans
        ((fr9 x hx (ne_of_not_mem (hn := hnot))).trans
          ((fr8 x hx (ne_of_not_mem (hn := hnot))).trans
            (fr7 x hx (ne_of_not_mem (hn := hnot))))))
  have hG11 : GridRegsOK tagOff P w11 :=
    { tagOff_eq := (hk6_11 _ (by decide) (by decide)).trans u1
      srcOff_eq := (hk6_11 _ (by decide) (by decide)).trans u2
      srcLen_eq := (hk6_11 _ (by decide) (by decide)).trans u3
      R_eq := (hk6_11 _ (by decide) (by decide)).trans u4
      S_eq := (hk6_11 _ (by decide) (by decide)).trans u5
      gOff_eq := (hk6_11 _ (by decide) (by decide)).trans u6
      shOff_eq := (fr11 _ (by decide) (by decide)).trans ((fr10 _ (by decide) (by decide)).trans
        ((fr9 _ (by decide) (by decide)).trans ((fr8 _ (by decide) (by decide)).trans v7)))
      shStr_eq := (fr11 _ (by decide) (by decide)).trans ((fr10 _ (by decide) (by decide)).trans
        ((fr9 _ (by decide) (by decide)).trans v8))
      sb_eq := (fr11 _ (by decide) (by decide)).trans ((fr10 _ (by decide) (by decide)).trans v9)
      smax_eq := (fr11 _ (by decide) (by decide)).trans v10
      cs_eq := v11 }
  refine ⟨w11, r11, fun sTail wF rF hs => hev16 _ wF rF
      (hMemStmt_seq_eq (by omega) w6_lt e7 (hMemStmt_seq_eq (by omega) w7_lt e8
        (hMemStmt_seq_eq (by omega) w8_lt e9 (hMemStmt_seq_eq (by omega) w9_lt e10
          (hMemStmt_seq_eq (by omega) w10_lt e11 hs))))),
    by dsimp only [hExprCost] at hr11 ⊢; omega, w11_lt, hG11, hk11⟩

lemma evalMemStmt_hS1EmitGrid {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff : ℕ} (P : GridParams) {opsPtr opsLen hp0 : ℕ}
    (hR : 1 ≤ P.R) (hCsHalf : P.cs < 2 ^ (w - 1))
    (hSbArg : P.sb + 4 < 2 ^ (w - 1)) (hScArgs : 2 * P.sb + 1 < 2 ^ (w - 1))
    (hSizeW : P.gOff + P.size < 2 ^ (w - 1))
    (hSrcW : P.srcOff < 2 ^ (w - 1)) (hSrcLenW : P.srcLen < 2 ^ (w - 1))
    (hShW : 0 < P.sb → 0 < P.S → 1 < P.R → P.shOff + P.sb < 2 ^ (w - 1) ∧ P.shStr < 2 ^ (w - 1))
    (hTagW : tagOff + P.smax + 9 < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + gridNumOps P.smax) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + gridArgsCap P < 2 ^ w) (hOpsHalf : opsLen + gridNumOps P.smax < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {tE sOE sLE rE sE gOE shOE shSE sbE smE : HExpr}
    (htD : tE.depth ≤ 32) (hsOD : sOE.depth ≤ 32) (hsLD : sLE.depth ≤ 32)
    (hrD : rE.depth ≤ 32) (hsD : sE.depth ≤ 32) (hgD : gOE.depth ≤ 32)
    (hshOD : shOE.depth ≤ 32) (hshSD : shSE.depth ≤ 32) (hsbD : sbE.depth ≤ 32)
    (hsmD : smE.depth ≤ 32)
    (htV : tE.VarsIn 32 (2 ^ w)) (hsOV : sOE.VarsIn 32 (2 ^ w)) (hsLV : sLE.VarsIn 32 (2 ^ w))
    (hrV : rE.VarsIn 32 (2 ^ w)) (hsV : sE.VarsIn 32 (2 ^ w)) (hgV : gOE.VarsIn 32 (2 ^ w))
    (hshOV : shOE.VarsIn 32 (2 ^ w)) (hshSV : shSE.VarsIn 32 (2 ^ w))
    (hsbV : sbE.VarsIn 32 (2 ^ w)) (hsmV : smE.VarsIn 32 (2 ^ w))
    (htE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      tE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' tE = some tagOff)
    (hsOE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      sOE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' sOE = some P.srcOff)
    (hsLE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      sLE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' sLE = some P.srcLen)
    (hrE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      rE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' rE = some P.R)
    (hsE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      sE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' sE = some P.S)
    (hgOE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      gOE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' gOE = some P.gOff)
    (hshOE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      shOE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' shOE = some P.shOff)
    (hshSE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      shSE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' shSE = some P.shStr)
    (hsbE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      sbE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' sbE = some P.sb)
    (hsmE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff,
      dvGShOff, dvGShStr, dvGSb, dvGSmax, dvGCs] → wm' x = wm x) →
      smE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' smE = some P.smax)
    {rem : ℕ} (hrem : s1EmitGridCost P.sb P.smax w +
      hExprCost w tE + hExprCost w sOE + hExprCost w sLE + hExprCost w rE + hExprCost w sE +
      hExprCost w gOE + hExprCost w shOE + hExprCost w shSE + hExprCost w sbE +
      hExprCost w smE ≤ rem) :
    let ops := (gridCons P).map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hS1EmitGrid tE sOE sLE rE sE gOE shOE shSE sbE smE) wm om rem =
        some (wm', om, rem') ∧
      rem - (s1EmitGridCost P.sb P.smax w +
        hExprCost w tE + hExprCost w sOE + hExprCost w sLE + hExprCost w rE + hExprCost w sE +
        hExprCost w gOE + hExprCost w shOE + hExprCost w shSE + hExprCost w sbE +
        hExprCost w smE) ≤ rem' ∧
      ops.length ≤ gridNumOps P.smax ∧ wm' dvS1OpsLen = opsLen + ops.length ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + gridArgsCap P ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (wm' dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff,
        dvGShStr, dvGSb, dvGSmax, dvGCs, dvGLoop, dvGLoopBnd, dvGJ, dvGJBnd, dvTmp1, dvTmp2,
        dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + gridNumOps P.smax) ≤ x) →
        (x < hp0 ∨ hp0 + gridArgsCap P ≤ x) → wm' x = wm x) := by
  intro ops
  obtain ⟨w11, r11, hevPre, hr11, w11_lt, hG11, hk11⟩ :=
    grid_load_regs hw (by omega) P hCsHalf hwm htD hsOD hsLD hrD hsD hgD hshOD hshSD hsbD hsmD
      htV hsOV hsLV hrV hsV hgV hshOV hshSV hsbV hsmV
      htE hsOE hsLE hrE hsE hgOE hshOE hshSE hsbE hsmE (om := om) (rem := rem)
      (by dsimp only [s1EmitGridCost] at hrem; omega)
  have hOP11 : w11 dvS1OpsPtr = opsPtr := (hk11 dvS1OpsPtr (by decide) (by decide)).trans hOP
  have hOL11 : w11 dvS1OpsLen = opsLen := (hk11 dvS1OpsLen (by decide) (by decide)).trans hOL
  have hHp11 : w11 dvHeap = hp0 := (hk11 dvHeap (by decide) (by decide)).trans hHp
  obtain ⟨wmF, remF, hevF, hremF, hlenF, hvF_ol, hvF_hp_lo, hvF_hp_hi, hopsF, hfrF⟩ :=
    evalMemStmt_hS1EmitGridCore hw P hR hCsHalf hSbArg hScArgs hSizeW hSrcW hSrcLenW hShW hTagW
      hOpsDisj hOps200 hHpW hOpsHalf (om := om) (rem := r11) w11_lt hG11 hOP11 hOL11 hHp11
      (by dsimp only [s1EmitGridCost] at hrem; omega)
  refine ⟨wmF, remF, hevPre hS1EmitGridCore wmF remF hevF,
    by dsimp only [s1EmitGridCost] at hrem ⊢; omega,
    hlenF, hvF_ol, hvF_hp_lo, hvF_hp_hi, hopsF, fun x hx hnot hdo hdh =>
      (hfrF x hx (fun h => hnot (mem_sub_all h)) hdo hdh).trans
        (hk11 x hx (fun h => hnot (mem_sub_all h)))⟩

end MemStmtDiag

end Superlinear.CompressionBridge
