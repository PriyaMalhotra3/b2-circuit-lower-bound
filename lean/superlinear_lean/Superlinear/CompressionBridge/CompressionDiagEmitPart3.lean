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
# Compression-to-Diag Shared `SymOp` Emitters (Part 3: Serial, `§4B.2b`)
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

private lemma hIfZero_ex_s {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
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

def dvSrTagOff : ℕ := 176
def dvSrR : ℕ := 177
def dvSrW : ℕ := 178
def dvSrGOff : ℕ := 179
def dvSrInOff : ℕ := 180
def dvSrInStr : ℕ := 181
def dvSrCS : ℕ := 182
def dvSrQ : ℕ := 183
def dvSrCs : ℕ := 184
def dvSrA0 : ℕ := 189
def dvSrA1 : ℕ := 190
def dvSrA2 : ℕ := 191
def dvSrA3 : ℕ := 192
def dvSrS0 : ℕ := 193
def dvSrS3 : ℕ := 194
def dvSrK : ℕ := 195
def dvSrKBnd : ℕ := 196
def dvSrNArgs : ℕ := 197
def dvPayI : ℕ := 198
def dvPayIBnd : ℕ := 199

private lemma dvSr_bounds {x : ℕ} (hx : x ∈ [dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff,
    dvSrInStr, dvSrCS, dvSrQ, dvSrCs]) : 176 ≤ x ∧ x ≤ 184 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma dvSr_not_mem {x : ℕ} {l : List ℕ}
    (hx : x ∈ [dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr, dvSrCS, dvSrQ, dvSrCs])
    (hl : l.all (fun a => decide (a < 176 ∨ 184 < a)) = true := by decide) : x ∉ l := fun h => by
  have hb := dvSr_bounds hx
  have ha := of_decide_eq_true (List.all_eq_true.mp hl x h); omega

private lemma mem_sub_all {l₁ l₂ : List ℕ} {x : ℕ} (hx : x ∈ l₁)
    (h : l₁.all (fun a => decide (a ∈ l₂)) = true := by decide) : x ∈ l₂ :=
  of_decide_eq_true (List.all_eq_true.mp h x hx)

private lemma rem_sub2 {r a r1 b r2 c : ℕ} (h1 : r - a ≤ r1) (h2 : r1 - b ≤ r2)
    (hle : a + b ≤ c) : r - c ≤ r2 := by omega

private lemma rem_sub3 {r a r1 b r2 c r3 d : ℕ} (h1 : r - a ≤ r1) (h2 : r1 - b ≤ r2)
    (h3 : r2 - c ≤ r3) (hle : a + b + c ≤ d) : r - d ≤ r3 := by omega

private lemma rem_sub4 {r a r1 b r2 c r3 d r4 e : ℕ} (h1 : r - a ≤ r1) (h2 : r1 - b ≤ r2)
    (h3 : r2 - c ≤ r3) (h4 : r3 - d ≤ r4) (hle : a + b + c + d ≤ e) : r - e ≤ r4 := by omega

private lemma rem_sub5 {r a r1 b r2 c r3 d r4 e r5 f : ℕ} (h1 : r - a ≤ r1) (h2 : r1 - b ≤ r2)
    (h3 : r2 - c ≤ r3) (h4 : r3 - d ≤ r4) (h5 : r4 - e ≤ r5)
    (hle : a + b + c + d + e ≤ f) : r - f ≤ r5 := by omega

private lemma rem_sub6 {r a r1 b r2 c r3 d r4 e r5 f r6 g : ℕ} (h1 : r - a ≤ r1)
    (h2 : r1 - b ≤ r2) (h3 : r2 - c ≤ r3) (h4 : r3 - d ≤ r4) (h5 : r4 - e ≤ r5)
    (h6 : r5 - f ≤ r6) (hle : a + b + c + d + e + f ≤ g) : r - g ≤ r6 := by omega

private lemma rem_step_ok {r a r1 c need : ℕ} (hr : c ≤ r) (h1 : r - a ≤ r1)
    (hle : a + need ≤ c) : need ≤ r1 := by omega

private lemma ne_of_not_mem {x d : ℕ} {l : List ℕ}
    (hd : d ∈ l := by decide) (hn : x ∉ l) : x ≠ d :=
  fun h => hn (h ▸ hd)

structure SerialRegsOK (tagOff CS q : ℕ) (L : SerialLayout) (wm : ℕ → ℕ) : Prop where
  tagOff_eq : wm dvSrTagOff = tagOff
  R_eq : wm dvSrR = L.R
  W_eq : wm dvSrW = L.W
  gOff_eq : wm dvSrGOff = L.gOff
  inOff_eq : wm dvSrInOff = L.inOff
  inStr_eq : wm dvSrInStr = L.inStr
  CS_eq : wm dvSrCS = CS
  q_eq : wm dvSrQ = q
  cs_eq : wm dvSrCs = CS + 2

lemma serialRegsOK_of_frame {tagOff CS q : ℕ} {L : SerialLayout} {wm wm' : ℕ → ℕ}
    (hS : SerialRegsOK tagOff CS q L wm)
    (hfr : ∀ x ∈ [dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr, dvSrCS, dvSrQ,
      dvSrCs], wm' x = wm x) : SerialRegsOK tagOff CS q L wm' :=
  { tagOff_eq := (hfr _ (by decide)).trans hS.tagOff_eq
    R_eq := (hfr _ (by decide)).trans hS.R_eq
    W_eq := (hfr _ (by decide)).trans hS.W_eq
    gOff_eq := (hfr _ (by decide)).trans hS.gOff_eq
    inOff_eq := (hfr _ (by decide)).trans hS.inOff_eq
    inStr_eq := (hfr _ (by decide)).trans hS.inStr_eq
    CS_eq := (hfr _ (by decide)).trans hS.CS_eq
    q_eq := (hfr _ (by decide)).trans hS.q_eq
    cs_eq := (hfr _ (by decide)).trans hS.cs_eq }

def serialArgsCap (CS q : ℕ) : ℕ := 20 + 16 * CS + 2 * q

def hSrCntRSub1W : MemStmt :=
  hIfZero (eV dvSrR) (hAssign dvTmp1 (eC 0))
    (hAssign dvTmp1 (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)))

def hSrCntRPosW : MemStmt :=
  hIfZero (eV dvSrR) (hAssign dvTmp1 (eC 0)) (hAssign dvTmp1 (eV dvSrW))

def hSrCntRWPos : MemStmt :=
  hIfZero (eV dvSrR) (hAssign dvTmp1 (eC 0))
    (hIfZero (eV dvSrW) (hAssign dvTmp1 (eC 0)) (hAssign dvTmp1 (eC 1)))

def hSrCntRPosWSub1 : MemStmt :=
  hIfZero (eV dvSrR) (hAssign dvTmp1 (eC 0))
    (hIfZero (eV dvSrW) (hAssign dvTmp1 (eC 0))
      (hAssign dvTmp1 (eSub (eV dvSrW) (eC 1))))

def hSrCntWPosRSub1 : MemStmt :=
  hIfZero (eV dvSrW) (hAssign dvTmp1 (eC 0))
    (hIfZero (eV dvSrR) (hAssign dvTmp1 (eC 0))
      (hAssign dvTmp1 (eSub (eV dvSrR) (eC 1))))

def hSrCntRWSub1 : MemStmt :=
  hIfZero (eV dvSrR) (hAssign dvTmp1 (eC 0))
    (mSeqList
      [ hAssign dvTmp1 (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)),
        hIfZero (eV dvTmp1) (hAssign dvTmp1 (eC 0))
          (hAssign dvTmp1 (eSub (eV dvTmp1) (eC 1))) ])

def hPushSerial1Core (tagRel : ℕ) (countStmt : MemStmt) (a0E s0E : HExpr) : MemStmt :=
  mSeqList
    [ countStmt,
      hIfZero (eV dvTmp1)
        (mSeqList [hAssign dvSrA0 (eC 0), hAssign dvSrS0 (eC 0)])
        (mSeqList
          [ hAssign dvSrA0 a0E,
            hIfZero (eUlt (eC 1) (eV dvTmp1))
              (hAssign dvSrS0 (eC 0)) (hAssign dvSrS0 s0E) ]),
      hPushOp1 (eV dvTmp1) (eAdd (eV dvSrTagOff) (eC tagRel)) (eV dvSrA0) (eV dvSrS0) ]

def hPushSerial2Core (tagRel : ℕ) (countStmt : MemStmt) (a0E a1E s0E : HExpr) : MemStmt :=
  mSeqList
    [ countStmt,
      hIfZero (eV dvTmp1)
        (mSeqList [hAssign dvSrA0 (eC 0), hAssign dvSrA1 (eC 0), hAssign dvSrS0 (eC 0)])
        (mSeqList
          [ hAssign dvSrA0 a0E,
            hAssign dvSrA1 a1E,
            hIfZero (eUlt (eC 1) (eV dvTmp1))
              (hAssign dvSrS0 (eC 0)) (hAssign dvSrS0 s0E) ]),
      hPushOp2 (eV dvTmp1) (eAdd (eV dvSrTagOff) (eC tagRel))
        (eV dvSrA0) (eV dvSrS0) (eV dvSrA1) (eV dvSrS0) ]

def hPushSerialSeg4Core (tagRel : ℕ) (nArgsE : HExpr) (countStmt : MemStmt)
    (a0E a1E a2E a3E s0E s3E : HExpr) : MemStmt :=
  mSeqList
    [ countStmt,
      hAssign dvSrNArgs nArgsE,
      hPushOpHdr (eV dvTmp1) (eAdd (eV dvSrTagOff) (eC tagRel)) (eV dvSrNArgs),
      hIfZero (eV dvTmp1)
        (hForRange dvSrK dvSrKBnd (eC 0) (eV dvSrNArgs)
          (mSeqList
            [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvSrK))) (eC 0),
              hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvSrK)) (eC 1))) (eC 0) ]))
        (mSeqList
          [ hAssign dvSrA0 a0E,
            hAssign dvSrA1 a1E,
            hAssign dvSrA2 a2E,
            hAssign dvSrA3 a3E,
            hIfZero (eUlt (eC 1) (eV dvTmp1))
              (mSeqList [hAssign dvSrS0 (eC 0), hAssign dvSrS3 (eC 0)])
              (mSeqList [hAssign dvSrS0 s0E, hAssign dvSrS3 s3E]),
            hForRange dvSrK dvSrKBnd (eC 0) (eV dvSrNArgs)
              (mSeqList
                [ hIfZero (eV dvSrK)
                    (hAssign dvTmp2 (eV dvSrA0))
                    (hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eV dvSrCS)))
                      (hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))
                        (hAssign dvTmp2 (eAdd (eV dvSrA3)
                          (eSub (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))))
                        (hAssign dvTmp2 (eAdd (eV dvSrA2)
                          (eSub (eV dvSrK) (eAdd (eC 1) (eV dvSrCS))))))
                      (hAssign dvTmp2 (eAdd (eV dvSrA1) (eSub (eV dvSrK) (eC 1))))),
                  hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))
                    (hAssign dvTmp3 (eV dvSrS3))
                    (hAssign dvTmp3 (eV dvSrS0)),
                  hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvSrK))) (eV dvTmp2),
                  hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvSrK)) (eC 1)))
                    (eV dvTmp3) ]) ]) ]

def hS1EmitSerialCore : MemStmt :=
  let baseR1 :=
    eAdd (eV dvSrGOff) (eMul (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) (eV dvSrCs))
  let curR1 := eAdd (eV dvSrGOff)
    (eMul (eAdd (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) (eC 1)) (eV dvSrCs))
  mSeqList
    [ hPushSerial1Core 0 hSrCntRSub1W
        (eAdd (eV dvSrGOff) (eAdd (eV dvSrCS) (eC 1))) (eV dvSrCs),
      hPushSerial1Core 1 hSrCntRPosW
        (eAdd baseR1 (eAdd (eV dvSrCS) (eC 1))) (eV dvSrCs),
      hPushSerial1Core 1 hSrCntRWPos
        (eAdd (eV dvSrGOff) (eV dvSrCS)) (eC 0),
      hPushSerial1Core 0 hSrCntRPosWSub1
        (eAdd (eV dvSrGOff) (eAdd (eV dvSrCs) (eV dvSrCS))) (eV dvSrCs),
      hPushSerial2Core 2 hSrCntRSub1W
        (eAdd (eV dvSrGOff) (eV dvSrCS))
        (eAdd (eV dvSrGOff) (eAdd (eMul (eV dvSrW) (eV dvSrCs)) (eV dvSrCS)))
        (eV dvSrCs),
      hPushSerialSeg4Core 3 (eAdd (eC 1) (eV dvSrCS)) hSrCntRWPos
        (eAdd baseR1 (eAdd (eV dvSrCS) (eC 1))) baseR1 (eC 0) (eC 0) (eC 0) (eC 0),
      hPushSerialSeg4Core 4 (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))) hSrCntRPosWSub1
        (eAdd curR1 (eAdd (eV dvSrCS) (eC 1))) curR1 baseR1 (eC 0)
        (eV dvSrCs) (eV dvSrCs),
      hPushSerialSeg4Core 5 (eAdd (eC 1) (eAdd (eMul (eC 2) (eV dvSrCS)) (eV dvSrQ)))
        hSrCntWPosRSub1
        (eAdd (eV dvSrGOff) (eV dvSrCS))
        (eV dvSrGOff)
        (eAdd (eV dvSrGOff) (eMul (eV dvSrW) (eV dvSrCs)))
        (eV dvSrInOff)
        (eMul (eV dvSrW) (eV dvSrCs))
        (eV dvSrInStr),
      hPushSerialSeg4Core 6 (eAdd (eC 1) (eMul (eC 3) (eV dvSrCS))) hSrCntRWSub1
        (eAdd (eV dvSrGOff) (eAdd (eV dvSrCs) (eV dvSrCS)))
        (eAdd (eV dvSrGOff) (eV dvSrCs))
        (eV dvSrGOff)
        (eAdd (eV dvSrGOff) (eMul (eAdd (eV dvSrW) (eC 1)) (eV dvSrCs)))
        (eV dvSrCs) (eV dvSrCs) ]

def hS1EmitSerial (tagOffE csE qE rE wE gOffE inOffE inStrE : HExpr) : MemStmt :=
  mSeqList
    [ hAssign dvSrTagOff tagOffE,
      hAssign dvSrCS csE,
      hAssign dvSrQ qE,
      hAssign dvSrR rE,
      hAssign dvSrW wE,
      hAssign dvSrGOff gOffE,
      hAssign dvSrInOff inOffE,
      hAssign dvSrInStr inStrE,
      hAssign dvSrCs (eAdd (eV dvSrCS) (eC 2)),
      hS1EmitSerialCore ]

def s1SrCntCost (w : ℕ) : ℕ := 200 * w + 600
def s1PushSerial1Cost (w : ℕ) : ℕ := pushOpHdrCost w + 600 * w + 1500
def s1PushSerial2Cost (w : ℕ) : ℕ := pushOpHdrCost w + 600 * w + 2000
def s1PushSerialSeg4Cost (nArgs w : ℕ) : ℕ :=
  pushOpHdrCost w + 800 * w + 2000 + nArgs * (600 * w + 2500)
def s1EmitSerialCoreCost (CS q w : ℕ) : ℕ :=
  9 * pushOpHdrCost w + 12000 * w + 35000 + (4 + 8 * CS + q) * (600 * w + 2500)
def s1EmitSerialCost (CS q w : ℕ) : ℕ :=
  500 * w + 1000 + s1EmitSerialCoreCost CS q w

lemma hSrCntRSub1W_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hSrCntRSub1W.AllSlotsLt (2 ^ w) := by
  refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
  · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide) trivial
  · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide)
      ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩

lemma hSrCntRPosW_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hSrCntRPosW.AllSlotsLt (2 ^ w) := by
  refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
  · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide) trivial
  · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide)
      (dv200 h200)

lemma hSrCntRWPos_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hSrCntRWPos.AllSlotsLt (2 ^ w) := by
  refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
  · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide) trivial
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
    · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide) trivial
    · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide) trivial

lemma hSrCntRPosWSub1_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hSrCntRPosWSub1.AllSlotsLt (2 ^ w) := by
  refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
  · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide) trivial
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
    · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide) trivial
    · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide)
        ⟨(dv200 h200), trivial⟩

lemma hSrCntWPosRSub1_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hSrCntWPosRSub1.AllSlotsLt (2 ^ w) := by
  refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
  · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide) trivial
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
    · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide) trivial
    · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide)
        ⟨(dv200 h200), trivial⟩

lemma hSrCntRWSub1_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hSrCntRWSub1.AllSlotsLt (2 ^ w) := by
  refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
  · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide) trivial
  · refine hAllSlotsLt_mSeqList _ fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide)
        ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩
    · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
      · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide) trivial
      · exact hAssign_allSlotsLt w dvTmp1 _ (by dsimp [dvTmp1]; omega) h32 (by decide)
          ⟨(dv200 h200), trivial⟩

lemma hPushSerial1Core_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w)
    (tagRel : ℕ) {countStmt : MemStmt} {a0E s0E : HExpr}
    (hcS : countStmt.AllSlotsLt (2 ^ w))
    (ha0D : a0E.depth ≤ 32) (hs0D : s0E.depth ≤ 32)
    (ha0V : a0E.VarsIn 32 (2 ^ w)) (hs0V : s0E.VarsIn 32 (2 ^ w)) :
    (hPushSerial1Core tagRel countStmt a0E s0E).AllSlotsLt (2 ^ w) := by
  dsimp only [hPushSerial1Core]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hcS
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
    · refine hAllSlotsLt_mSeqList _ fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hAssign_allSlotsLt w dvSrA0 _ (by dsimp [dvSrA0]; omega) h32 (by decide) trivial
      · exact hAssign_allSlotsLt w dvSrS0 _ (by dsimp [dvSrS0]; omega) h32 (by decide) trivial
    · refine hAllSlotsLt_mSeqList _ fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hAssign_allSlotsLt w dvSrA0 _ (by dsimp [dvSrA0]; omega) h32 ha0D ha0V
      · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide)
          ⟨trivial, (dv200 h200)⟩ ?_ ?_
        · exact hAssign_allSlotsLt w dvSrS0 _ (by dsimp [dvSrS0]; omega) h32 (by decide) trivial
        · exact hAssign_allSlotsLt w dvSrS0 _ (by dsimp [dvSrS0]; omega) h32 hs0D hs0V
  · exact hPushOp1_allSlotsLt w h32 h200 (by decide) (by simp [HExpr.depth]) (by decide) (by decide)
      (dv200 h200) ⟨(dv200 h200), trivial⟩
      (dv200 h200) (dv200 h200)

lemma hPushSerial2Core_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w)
    (tagRel : ℕ) {countStmt : MemStmt} {a0E a1E s0E : HExpr}
    (hcS : countStmt.AllSlotsLt (2 ^ w))
    (ha0D : a0E.depth ≤ 32) (ha1D : a1E.depth ≤ 32) (hs0D : s0E.depth ≤ 32)
    (ha0V : a0E.VarsIn 32 (2 ^ w)) (ha1V : a1E.VarsIn 32 (2 ^ w))
    (hs0V : s0E.VarsIn 32 (2 ^ w)) :
    (hPushSerial2Core tagRel countStmt a0E a1E s0E).AllSlotsLt (2 ^ w) := by
  dsimp only [hPushSerial2Core]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hcS
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
    · refine hAllSlotsLt_mSeqList _ fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hAssign_allSlotsLt w dvSrA0 _ (by dsimp [dvSrA0]; omega) h32 (by decide) trivial
      · exact hAssign_allSlotsLt w dvSrA1 _ (by dsimp [dvSrA1]; omega) h32 (by decide) trivial
      · exact hAssign_allSlotsLt w dvSrS0 _ (by dsimp [dvSrS0]; omega) h32 (by decide) trivial
    · refine hAllSlotsLt_mSeqList _ fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hAssign_allSlotsLt w dvSrA0 _ (by dsimp [dvSrA0]; omega) h32 ha0D ha0V
      · exact hAssign_allSlotsLt w dvSrA1 _ (by dsimp [dvSrA1]; omega) h32 ha1D ha1V
      · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide)
          ⟨trivial, (dv200 h200)⟩ ?_ ?_
        · exact hAssign_allSlotsLt w dvSrS0 _ (by dsimp [dvSrS0]; omega) h32 (by decide) trivial
        · exact hAssign_allSlotsLt w dvSrS0 _ (by dsimp [dvSrS0]; omega) h32 hs0D hs0V
  · exact hPushOp2_allSlotsLt w h32 h200 (by decide) (by simp [HExpr.depth]) (by decide) (by decide)
      (by decide) (by decide) (dv200 h200)
      ⟨(dv200 h200), trivial⟩
      (dv200 h200) (dv200 h200)
      (dv200 h200) (dv200 h200)

lemma hPushSerialSeg4Core_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w)
    (tagRel : ℕ) {nArgsE : HExpr} {countStmt : MemStmt} {a0E a1E a2E a3E s0E s3E : HExpr}
    (hcS : countStmt.AllSlotsLt (2 ^ w)) (hnD : nArgsE.depth ≤ 32)
    (ha0D : a0E.depth ≤ 32) (ha1D : a1E.depth ≤ 32) (ha2D : a2E.depth ≤ 32)
    (ha3D : a3E.depth ≤ 32) (hs0D : s0E.depth ≤ 32) (hs3D : s3E.depth ≤ 32)
    (hnV : nArgsE.VarsIn 32 (2 ^ w)) (ha0V : a0E.VarsIn 32 (2 ^ w))
    (ha1V : a1E.VarsIn 32 (2 ^ w)) (ha2V : a2E.VarsIn 32 (2 ^ w))
    (ha3V : a3E.VarsIn 32 (2 ^ w)) (hs0V : s0E.VarsIn 32 (2 ^ w))
    (hs3V : s3E.VarsIn 32 (2 ^ w)) :
    (hPushSerialSeg4Core tagRel nArgsE countStmt a0E a1E a2E a3E s0E s3E).AllSlotsLt (2 ^ w) := by
  dsimp only [hPushSerialSeg4Core]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hcS
  · exact hAssign_allSlotsLt w dvSrNArgs _ (by dsimp [dvSrNArgs]; omega) h32 hnD hnV
  · exact hPushOpHdr_allSlotsLt w h32 h200 (by decide) (by simp [HExpr.depth]) (by decide)
      (dv200 h200) ⟨(dv200 h200), trivial⟩
      (dv200 h200)
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
    · refine hForRange_allSlotsLt w dvSrK dvSrKBnd _ _ _ h32
        (dv200 h200) (by dsimp [dvSrKBnd]; omega)
        (by decide) (by decide) trivial (dv200 h200) ?_
      refine hAllSlotsLt_mSeqList _ fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
          ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩
          trivial
      · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
          ⟨(dv200 h200),
            ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩ trivial
    · refine hAllSlotsLt_mSeqList _ fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hAssign_allSlotsLt w dvSrA0 _ (by dsimp [dvSrA0]; omega) h32 ha0D ha0V
      · exact hAssign_allSlotsLt w dvSrA1 _ (by dsimp [dvSrA1]; omega) h32 ha1D ha1V
      · exact hAssign_allSlotsLt w dvSrA2 _ (by dsimp [dvSrA2]; omega) h32 ha2D ha2V
      · exact hAssign_allSlotsLt w dvSrA3 _ (by dsimp [dvSrA3]; omega) h32 ha3D ha3V
      · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide)
          ⟨trivial, (dv200 h200)⟩ ?_ ?_
        · refine hAllSlotsLt_mSeqList _ fun u hu => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hAssign_allSlotsLt w dvSrS0 _ (by dsimp [dvSrS0]; omega) h32 (by decide) trivial
          · exact hAssign_allSlotsLt w dvSrS3 _ (by dsimp [dvSrS3]; omega) h32 (by decide) trivial
        · refine hAllSlotsLt_mSeqList _ fun u hu => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hAssign_allSlotsLt w dvSrS0 _ (by dsimp [dvSrS0]; omega) h32 hs0D hs0V
          · exact hAssign_allSlotsLt w dvSrS3 _ (by dsimp [dvSrS3]; omega) h32 hs3D hs3V
      · refine hForRange_allSlotsLt w dvSrK dvSrKBnd _ _ _ h32
          (dv200 h200) (by dsimp [dvSrKBnd]; omega)
          (by decide) (by decide) trivial (dv200 h200) ?_
        refine hAllSlotsLt_mSeqList _ fun u hu => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide)
            (dv200 h200) ?_ ?_
          · exact hAssign_allSlotsLt w dvTmp2 _ (by dsimp [dvTmp2]; omega) h32 (by decide)
              (dv200 h200)
          · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide)
              ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩
              ?_ ?_
            · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide)
                ⟨(dv200 h200),
                  ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩⟩ ?_ ?_
              · exact hAssign_allSlotsLt w dvTmp2 _ (by dsimp [dvTmp2]; omega) h32 (by decide)
                  ⟨(dv200 h200),
                    ⟨(dv200 h200),
                      ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩⟩⟩
              · exact hAssign_allSlotsLt w dvTmp2 _ (by dsimp [dvTmp2]; omega) h32 (by decide)
                  ⟨(dv200 h200),
                    ⟨(dv200 h200),
                      ⟨trivial, (dv200 h200)⟩⟩⟩
            · exact hAssign_allSlotsLt w dvTmp2 _ (by dsimp [dvTmp2]; omega) h32 (by decide)
                ⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩
        · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide)
            ⟨(dv200 h200),
              ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩⟩ ?_ ?_
          · exact hAssign_allSlotsLt w dvTmp3 _ (by dsimp [dvTmp3]; omega) h32 (by decide)
              (dv200 h200)
          · exact hAssign_allSlotsLt w dvTmp3 _ (by dsimp [dvTmp3]; omega) h32 (by decide)
              (dv200 h200)
        · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
            ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩
            (dv200 h200)
        · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
            ⟨(dv200 h200),
              ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩
            (dv200 h200)

lemma hS1EmitSerialCore_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hS1EmitSerialCore.AllSlotsLt (2 ^ w) := by
  dsimp only [hS1EmitSerialCore]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hPushSerial1Core_allSlotsLt w h32 h200 0 (hSrCntRSub1W_allSlotsLt w h32 h200)
      (by decide) (by decide)
      ⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩
      (dv200 h200)
  · exact hPushSerial1Core_allSlotsLt w h32 h200 1 (hSrCntRPosW_allSlotsLt w h32 h200)
      (by decide) (by decide)
      ⟨⟨(dv200 h200),
          ⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
            (dv200 h200)⟩⟩,
        ⟨(dv200 h200), trivial⟩⟩
      (dv200 h200)
  · exact hPushSerial1Core_allSlotsLt w h32 h200 1 (hSrCntRWPos_allSlotsLt w h32 h200)
      (by decide) (by decide)
      ⟨(dv200 h200), (dv200 h200)⟩ trivial
  · exact hPushSerial1Core_allSlotsLt w h32 h200 0 (hSrCntRPosWSub1_allSlotsLt w h32 h200)
      (by decide) (by decide)
      ⟨(dv200 h200),
        ⟨(dv200 h200), (dv200 h200)⟩⟩
      (dv200 h200)
  · exact hPushSerial2Core_allSlotsLt w h32 h200 2 (hSrCntRSub1W_allSlotsLt w h32 h200)
      (by decide) (by decide) (by decide)
      ⟨(dv200 h200), (dv200 h200)⟩
      ⟨(dv200 h200),
        ⟨⟨(dv200 h200), (dv200 h200)⟩,
          (dv200 h200)⟩⟩
      (dv200 h200)
  · refine hPushSerialSeg4Core_allSlotsLt w h32 h200 3 (hSrCntRWPos_allSlotsLt w h32 h200)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨trivial, (dv200 h200)⟩
      ⟨⟨(dv200 h200),
          ⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
            (dv200 h200)⟩⟩,
        ⟨(dv200 h200), trivial⟩⟩
      ⟨(dv200 h200),
        ⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
          (dv200 h200)⟩⟩
      trivial trivial trivial trivial
  · refine hPushSerialSeg4Core_allSlotsLt w h32 h200 4 (hSrCntRPosWSub1_allSlotsLt w h32 h200)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩
      ⟨⟨(dv200 h200),
          ⟨⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
              trivial⟩,
            (dv200 h200)⟩⟩,
        ⟨(dv200 h200), trivial⟩⟩
      ⟨(dv200 h200),
        ⟨⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
            trivial⟩,
          (dv200 h200)⟩⟩
      ⟨(dv200 h200),
        ⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
          (dv200 h200)⟩⟩
      trivial (dv200 h200) (dv200 h200)
  · refine hPushSerialSeg4Core_allSlotsLt w h32 h200 5 (hSrCntWPosRSub1_allSlotsLt w h32 h200)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨trivial, ⟨⟨trivial, (dv200 h200)⟩,
        (dv200 h200)⟩⟩
      ⟨(dv200 h200), (dv200 h200)⟩
      (dv200 h200)
      ⟨(dv200 h200),
        ⟨(dv200 h200), (dv200 h200)⟩⟩
      (dv200 h200)
      ⟨(dv200 h200), (dv200 h200)⟩
      (dv200 h200)
  · refine hPushSerialSeg4Core_allSlotsLt w h32 h200 6 (hSrCntRWSub1_allSlotsLt w h32 h200)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩
      ⟨(dv200 h200),
        ⟨(dv200 h200), (dv200 h200)⟩⟩
      ⟨(dv200 h200), (dv200 h200)⟩
      (dv200 h200)
      ⟨(dv200 h200),
        ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩⟩
      (dv200 h200) (dv200 h200)

lemma hS1EmitSerial_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w)
    {tE csE qE rE wE gOE inOE inSE : HExpr}
    (htD : tE.depth ≤ 32) (hcsD : csE.depth ≤ 32) (hqD : qE.depth ≤ 32)
    (hrD : rE.depth ≤ 32) (hwD : wE.depth ≤ 32) (hgD : gOE.depth ≤ 32)
    (hiOD : inOE.depth ≤ 32) (hiSD : inSE.depth ≤ 32)
    (htV : tE.VarsIn 32 (2 ^ w)) (hcsV : csE.VarsIn 32 (2 ^ w)) (hqV : qE.VarsIn 32 (2 ^ w))
    (hrV : rE.VarsIn 32 (2 ^ w)) (hwV : wE.VarsIn 32 (2 ^ w)) (hgV : gOE.VarsIn 32 (2 ^ w))
    (hiOV : inOE.VarsIn 32 (2 ^ w)) (hiSV : inSE.VarsIn 32 (2 ^ w)) :
    (hS1EmitSerial tE csE qE rE wE gOE inOE inSE).AllSlotsLt (2 ^ w) := by
  dsimp only [hS1EmitSerial]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvSrTagOff _ (by dsimp [dvSrTagOff]; omega) h32 htD htV
  · exact hAssign_allSlotsLt w dvSrCS _ (by dsimp [dvSrCS]; omega) h32 hcsD hcsV
  · exact hAssign_allSlotsLt w dvSrQ _ (by dsimp [dvSrQ]; omega) h32 hqD hqV
  · exact hAssign_allSlotsLt w dvSrR _ (by dsimp [dvSrR]; omega) h32 hrD hrV
  · exact hAssign_allSlotsLt w dvSrW _ (by dsimp [dvSrW]; omega) h32 hwD hwV
  · exact hAssign_allSlotsLt w dvSrGOff _ (by dsimp [dvSrGOff]; omega) h32 hgD hgV
  · exact hAssign_allSlotsLt w dvSrInOff _ (by dsimp [dvSrInOff]; omega) h32 hiOD hiOV
  · exact hAssign_allSlotsLt w dvSrInStr _ (by dsimp [dvSrInStr]; omega) h32 hiSD hiSV
  · exact hAssign_allSlotsLt w dvSrCs _ (by dsimp [dvSrCs]; omega) h32 (by decide)
      ⟨(dv200 h200), trivial⟩
  · exact hS1EmitSerialCore_allSlotsLt w h32 h200

lemma hSrCntRSub1W_maxConst {Bnd : ℕ} (h1 : 1 < Bnd) :
    hSrCntRSub1W.maxConst < Bnd := by
  simp [hSrCntRSub1W, hIfZero_maxConst, hAssign_maxConst, HExpr.maxConst]; omega

lemma hSrCntRPosW_maxConst {Bnd : ℕ} (h0 : 0 < Bnd) :
    hSrCntRPosW.maxConst < Bnd := by
  simp [hSrCntRPosW, hIfZero_maxConst, hAssign_maxConst, HExpr.maxConst]; omega

lemma hSrCntRWPos_maxConst {Bnd : ℕ} (h1 : 1 < Bnd) :
    hSrCntRWPos.maxConst < Bnd := by
  simp [hSrCntRWPos, hIfZero_maxConst, hAssign_maxConst, HExpr.maxConst]; omega

lemma hSrCntRPosWSub1_maxConst {Bnd : ℕ} (h1 : 1 < Bnd) :
    hSrCntRPosWSub1.maxConst < Bnd := by
  simp [hSrCntRPosWSub1, hIfZero_maxConst, hAssign_maxConst, HExpr.maxConst]; omega

lemma hSrCntWPosRSub1_maxConst {Bnd : ℕ} (h1 : 1 < Bnd) :
    hSrCntWPosRSub1.maxConst < Bnd := by
  simp [hSrCntWPosRSub1, hIfZero_maxConst, hAssign_maxConst, HExpr.maxConst]; omega

lemma hSrCntRWSub1_maxConst {Bnd : ℕ} (h1 : 1 < Bnd) :
    hSrCntRWSub1.maxConst < Bnd := by
  dsimp only [hSrCntRWSub1]
  rw [hIfZero_maxConst]
  simp only [HExpr.maxConst, hAssign_maxConst]
  refine max_lt (by omega) (max_lt (by omega) (mSeqList_maxConst_lt _ (by omega) fun s hs => ?_))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hIfZero_maxConst, hAssign_maxConst, HExpr.maxConst]; omega

lemma hPushSerial1Core_maxConst {Bnd : ℕ} (h7 : 7 < Bnd) (tagRel : ℕ)
    (htag : tagRel < Bnd) {countStmt : MemStmt} (hc : countStmt.maxConst < Bnd)
    {a0E s0E : HExpr} (ha0 : a0E.maxConst < Bnd) (hs0 : s0E.maxConst < Bnd) :
    (hPushSerial1Core tagRel countStmt a0E s0E).maxConst < Bnd := by
  dsimp only [hPushSerial1Core]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hc
  · rw [hIfZero_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega) (max_lt ?_ ?_)
    · refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp [hAssign_maxConst, HExpr.maxConst]; all_goals omega
    · refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simpa [hAssign_maxConst] using ha0
      · simp [hIfZero_maxConst, hAssign_maxConst, HExpr.maxConst]; omega
  · exact hPushOp1_maxConst h7 (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)

lemma hPushSerial2Core_maxConst {Bnd : ℕ} (h7 : 7 < Bnd) (tagRel : ℕ)
    (htag : tagRel < Bnd) {countStmt : MemStmt} (hc : countStmt.maxConst < Bnd)
    {a0E a1E s0E : HExpr} (ha0 : a0E.maxConst < Bnd) (ha1 : a1E.maxConst < Bnd)
    (hs0 : s0E.maxConst < Bnd) :
    (hPushSerial2Core tagRel countStmt a0E a1E s0E).maxConst < Bnd := by
  dsimp only [hPushSerial2Core]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hc
  · rw [hIfZero_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega) (max_lt ?_ ?_)
    · refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> simp [hAssign_maxConst, HExpr.maxConst]; all_goals omega
    · refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · simpa [hAssign_maxConst] using ha0
      · simpa [hAssign_maxConst] using ha1
      · simp [hIfZero_maxConst, hAssign_maxConst, HExpr.maxConst]; omega
  · exact hPushOp2_maxConst h7 (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)

lemma hPushSerialSeg4Core_maxConst {Bnd : ℕ} (h7 : 7 < Bnd) (tagRel : ℕ)
    (htag : tagRel < Bnd) {nArgsE : HExpr} (hn : nArgsE.maxConst < Bnd)
    {countStmt : MemStmt} (hc : countStmt.maxConst < Bnd)
    {a0E a1E a2E a3E s0E s3E : HExpr} (ha0 : a0E.maxConst < Bnd) (ha1 : a1E.maxConst < Bnd)
    (ha2 : a2E.maxConst < Bnd) (ha3 : a3E.maxConst < Bnd)
    (hs0 : s0E.maxConst < Bnd) (hs3 : s3E.maxConst < Bnd) :
    (hPushSerialSeg4Core tagRel nArgsE countStmt a0E a1E a2E a3E s0E s3E).maxConst < Bnd := by
  dsimp only [hPushSerialSeg4Core]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hc
  · simpa [hAssign_maxConst] using hn
  · exact hPushOpHdr_maxConst h7 (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
  · rw [hIfZero_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega) (max_lt ?_ ?_)
    · rw [hForRange_maxConst]
      refine max_lt (by simp [HExpr.maxConst]; omega)
        (max_lt (by simp [HExpr.maxConst]; omega) (max_lt (by omega) ?_))
      refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp [hStore_maxConst, HExpr.maxConst]; all_goals omega
    · refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [hAssign_maxConst] using ha0
      · simpa [hAssign_maxConst] using ha1
      · simpa [hAssign_maxConst] using ha2
      · simpa [hAssign_maxConst] using ha3
      · rw [hIfZero_maxConst]
        refine max_lt (by simp [HExpr.maxConst]; omega) (max_lt ?_ ?_)
        · refine mSeqList_maxConst_lt _ (by omega) fun u hu => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> simp [hAssign_maxConst, HExpr.maxConst]; all_goals omega
        · refine mSeqList_maxConst_lt _ (by omega) fun u hu => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · simpa [hAssign_maxConst] using hs0
          · simpa [hAssign_maxConst] using hs3
      · rw [hForRange_maxConst]
        refine max_lt (by simp [HExpr.maxConst]; omega)
          (max_lt (by simp [HExpr.maxConst]; omega) (max_lt (by omega) ?_))
        refine mSeqList_maxConst_lt _ (by omega) fun u hu => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · simp [hIfZero_maxConst, hAssign_maxConst, HExpr.maxConst]; omega
        · simp [hIfZero_maxConst, hAssign_maxConst, HExpr.maxConst]; omega
        · simp [hStore_maxConst, HExpr.maxConst]; omega
        · simp [hStore_maxConst, HExpr.maxConst]; omega

lemma hS1EmitSerialCore_maxConst {Bnd : ℕ} (h7 : 7 < Bnd) :
    hS1EmitSerialCore.maxConst < Bnd := by
  dsimp only [hS1EmitSerialCore]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hPushSerial1Core_maxConst h7 0 (by omega) (hSrCntRSub1W_maxConst (by omega))
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
  · exact hPushSerial1Core_maxConst h7 1 (by omega) (hSrCntRPosW_maxConst (by omega))
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
  · exact hPushSerial1Core_maxConst h7 1 (by omega) (hSrCntRWPos_maxConst (by omega))
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
  · exact hPushSerial1Core_maxConst h7 0 (by omega) (hSrCntRPosWSub1_maxConst (by omega))
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
  · exact hPushSerial2Core_maxConst h7 2 (by omega) (hSrCntRSub1W_maxConst (by omega))
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)
  · exact hPushSerialSeg4Core_maxConst h7 3 (by omega) (by simp [HExpr.maxConst]; omega)
      (hSrCntRWPos_maxConst (by omega)) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)
  · exact hPushSerialSeg4Core_maxConst h7 4 (by omega) (by simp [HExpr.maxConst]; omega)
      (hSrCntRPosWSub1_maxConst (by omega)) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)
  · exact hPushSerialSeg4Core_maxConst h7 5 (by omega) (by simp [HExpr.maxConst]; omega)
      (hSrCntWPosRSub1_maxConst (by omega)) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)
  · exact hPushSerialSeg4Core_maxConst h7 6 (by omega) (by simp [HExpr.maxConst]; omega)
      (hSrCntRWSub1_maxConst (by omega)) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)

lemma hS1EmitSerial_maxConst {Bnd : ℕ} (h7 : 7 < Bnd)
    {tE csE qE rE wE gOE inOE inSE : HExpr}
    (ht : tE.maxConst < Bnd) (hcs : csE.maxConst < Bnd) (hq : qE.maxConst < Bnd)
    (hr : rE.maxConst < Bnd) (hw : wE.maxConst < Bnd) (hg : gOE.maxConst < Bnd)
    (hiO : inOE.maxConst < Bnd) (hiS : inSE.maxConst < Bnd) :
    (hS1EmitSerial tE csE qE rE wE gOE inOE inSE).maxConst < Bnd := by
  dsimp only [hS1EmitSerial]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [hAssign_maxConst] using ht
  · simpa [hAssign_maxConst] using hcs
  · simpa [hAssign_maxConst] using hq
  · simpa [hAssign_maxConst] using hr
  · simpa [hAssign_maxConst] using hw
  · simpa [hAssign_maxConst] using hg
  · simpa [hAssign_maxConst] using hiO
  · simpa [hAssign_maxConst] using hiS
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · exact hS1EmitSerialCore_maxConst h7

lemma hPushSerialSeg4Core_noStoreOut (tagRel : ℕ) (nArgsE : HExpr)
    {countStmt : MemStmt} (hc : countStmt.NoStoreOut = true)
    (a0E a1E a2E a3E s0E s3E : HExpr) :
    (hPushSerialSeg4Core tagRel nArgsE countStmt a0E a1E a2E a3E s0E s3E).NoStoreOut = true := by
  dsimp only [hPushSerialSeg4Core]
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hc
  · exact hAssign_noStoreOut _ _
  · exact hPushOpHdr_noStoreOut _ _ _
  · refine hIfZero_noStoreOut _ ?_ ?_
    · refine hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun t ht => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact hStore_noStoreOut _ _
    · refine MemStmt.noStoreOut_mSeqList _ fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · refine hIfZero_noStoreOut _ (MemStmt.noStoreOut_mSeqList _ fun u hu => ?_)
          (MemStmt.noStoreOut_mSeqList _ fun u hu => ?_)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> exact hAssign_noStoreOut _ _
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> exact hAssign_noStoreOut _ _
      · refine hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun u hu => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _)
            (hIfZero_noStoreOut _
              (hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _))
              (hAssign_noStoreOut _ _))
        · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
        · exact hStore_noStoreOut _ _
        · exact hStore_noStoreOut _ _

lemma evalMemStmt_hSrCntRSub1W {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w)
    {tagOff CS q : ℕ} {L : SerialLayout} {wm om : ℕ → ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (hS : SerialRegsOK tagOff CS q L wm)
    (hW_half : L.W < 2 ^ (w - 1)) (hRW_w : (L.R - 1) * L.W < 2 ^ w)
    {rem : ℕ} (hrem : s1SrCntCost w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hSrCntRSub1W wm om rem = some (wm', om, rem') ∧
      rem - s1SrCntCost w ≤ rem' ∧ wm' dvTmp1 = (L.R - 1) * L.W ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm' x = wm x) := by
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  refine hIfZero_ex_s (by omega) (by decide) (dv200 h200)
    hwm trivial (emit_eV rfl) (by dsimp [s1SrCntCost, hExprCost] at hrem ⊢; omega)
    (fun hR0 wm1 rem1 hge1 hlt1 hrem1 => ?_) (fun hR0 wm1 rem1 hge1 hlt1 hrem1 => ?_)
  · obtain ⟨wm', rem', hev, hr', hv, hfr⟩ := evalMemStmt_hAssign (dst := dvTmp1) (e := eC 0)
      (om := om) (rem := rem1) (by omega) (by decide) trivial hlt1 trivial (emit_eC h0_w)
      (by dsimp [s1SrCntCost, hExprCost] at *; omega)
    rw [hS.R_eq] at hR0
    exact ⟨wm', rem', hev, by dsimp [s1SrCntCost, hExprCost] at *; omega,
      by rw [hR0]; simpa using hv, fun x hx hne => (hfr x hx hne).trans (hge1 x hx)⟩
  · have hmR : wm1 dvSrR = L.R := (hge1 dvSrR (by decide)).trans hS.R_eq
    have hmW : wm1 dvSrW = L.W := (hge1 dvSrW (by decide)).trans hS.W_eq
    rw [hS.R_eq] at hR0
    have heMul : evalHExpr w R A Dc wm1 (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) =
        some ((L.R - 1) * L.W) :=
      evalHExpr_mul (hExpr_sub_eq (emit_eV hmR) (emit_eC h1_w) (by omega)
        (by rw [← hmR]; exact hlt1 _))
        (emit_eV hmW) hRW_w hW_half
    obtain ⟨wm', rem', hev, hr', hv, hfr⟩ := evalMemStmt_hAssign (dst := dvTmp1)
      (e := eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) (om := om) (rem := rem1)
      (by omega) (by decide) ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩
      hlt1 ⟨⟨trivial, trivial⟩, trivial⟩ heMul
      (by dsimp [s1SrCntCost, hExprCost] at *; omega)
    exact ⟨wm', rem', hev, by dsimp [s1SrCntCost, hExprCost] at *; omega, hv,
      fun x hx hne => (hfr x hx hne).trans (hge1 x hx)⟩

lemma evalMemStmt_hSrCntRPosW {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w)
    {tagOff CS q : ℕ} {L : SerialLayout} {wm om : ℕ → ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (hS : SerialRegsOK tagOff CS q L wm)
    {rem : ℕ} (hrem : s1SrCntCost w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hSrCntRPosW wm om rem = some (wm', om, rem') ∧
      rem - s1SrCntCost w ≤ rem' ∧ wm' dvTmp1 = (if L.R = 0 then 0 else L.W) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm' x = wm x) := by
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  refine hIfZero_ex_s (by omega) (by decide) (dv200 h200)
    hwm trivial (emit_eV rfl) (by dsimp [s1SrCntCost, hExprCost] at hrem ⊢; omega)
    (fun hR0 wm1 rem1 hge1 hlt1 hrem1 => ?_) (fun hR0 wm1 rem1 hge1 hlt1 hrem1 => ?_)
  · obtain ⟨wm', rem', hev, hr', hv, hfr⟩ := evalMemStmt_hAssign (dst := dvTmp1) (e := eC 0)
      (om := om) (rem := rem1) (by omega) (by decide) trivial hlt1 trivial (emit_eC h0_w)
      (by dsimp [s1SrCntCost, hExprCost] at *; omega)
    rw [hS.R_eq] at hR0
    exact ⟨wm', rem', hev, by dsimp [s1SrCntCost, hExprCost] at *; omega,
      by simp [hR0, hv], fun x hx hne => (hfr x hx hne).trans (hge1 x hx)⟩
  · have hmW : wm1 dvSrW = L.W := (hge1 dvSrW (by decide)).trans hS.W_eq
    rw [hS.R_eq] at hR0
    obtain ⟨wm', rem', hev, hr', hv, hfr⟩ := evalMemStmt_hAssign (dst := dvTmp1) (e := eV dvSrW)
      (om := om) (rem := rem1) (by omega) (by decide) (dv200 h200) hlt1 trivial (emit_eV hmW)
      (by dsimp [s1SrCntCost, hExprCost] at *; omega)
    exact ⟨wm', rem', hev, by dsimp [s1SrCntCost, hExprCost] at *; omega,
      by simp [hR0, hv], fun x hx hne => (hfr x hx hne).trans (hge1 x hx)⟩

lemma evalMemStmt_hSrCntRWPos {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w)
    {tagOff CS q : ℕ} {L : SerialLayout} {wm om : ℕ → ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (hS : SerialRegsOK tagOff CS q L wm)
    {rem : ℕ} (hrem : s1SrCntCost w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hSrCntRWPos wm om rem = some (wm', om, rem') ∧
      rem - s1SrCntCost w ≤ rem' ∧ wm' dvTmp1 = (if L.R = 0 ∨ L.W = 0 then 0 else 1) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm' x = wm x) := by
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  refine hIfZero_ex_s (by omega) (by decide) (dv200 h200)
    hwm trivial (emit_eV rfl) (by dsimp [s1SrCntCost, hExprCost] at hrem ⊢; omega)
    (fun hR0 wm1 rem1 hge1 hlt1 hrem1 => ?_) (fun hR0 wm1 rem1 hge1 hlt1 hrem1 => ?_)
  · obtain ⟨wm', rem', hev, hr', hv, hfr⟩ := evalMemStmt_hAssign (dst := dvTmp1) (e := eC 0)
      (om := om) (rem := rem1) (by omega) (by decide) trivial hlt1 trivial (emit_eC h0_w)
      (by dsimp [s1SrCntCost, hExprCost] at *; omega)
    rw [hS.R_eq] at hR0
    exact ⟨wm', rem', hev, by dsimp [s1SrCntCost, hExprCost] at *; omega,
      by simp [hR0, hv], fun x hx hne => (hfr x hx hne).trans (hge1 x hx)⟩
  · have hmW : wm1 dvSrW = L.W := (hge1 dvSrW (by decide)).trans hS.W_eq
    rw [hS.R_eq] at hR0
    refine hIfZero_ex_s (by omega) (by decide) (dv200 h200)
      hlt1 trivial (emit_eV rfl) (by dsimp [s1SrCntCost, hExprCost] at *; omega)
      (fun hW0 wm2 rem2 hge2 hlt2 hrem2 => ?_) (fun hW0 wm2 rem2 hge2 hlt2 hrem2 => ?_)
    · obtain ⟨wm', rem', hev, hr', hv, hfr⟩ := evalMemStmt_hAssign (dst := dvTmp1) (e := eC 0)
        (om := om) (rem := rem2) (by omega) (by decide) trivial hlt2 trivial (emit_eC h0_w)
        (by dsimp [s1SrCntCost, hExprCost] at *; omega)
      rw [hmW] at hW0
      exact ⟨wm', rem', hev, by dsimp [s1SrCntCost, hExprCost] at *; omega,
        by simp [hR0, hW0, hv],
        fun x hx hne => ((hfr x hx hne).trans (hge2 x hx)).trans (hge1 x hx)⟩
    · obtain ⟨wm', rem', hev, hr', hv, hfr⟩ := evalMemStmt_hAssign (dst := dvTmp1) (e := eC 1)
        (om := om) (rem := rem2) (by omega) (by decide) trivial hlt2 trivial (emit_eC h1_w)
        (by dsimp [s1SrCntCost, hExprCost] at *; omega)
      rw [hmW] at hW0
      exact ⟨wm', rem', hev, by dsimp [s1SrCntCost, hExprCost] at *; omega,
        by simp [hR0, hW0, hv],
        fun x hx hne => ((hfr x hx hne).trans (hge2 x hx)).trans (hge1 x hx)⟩

lemma evalMemStmt_hSrCntRPosWSub1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w)
    {tagOff CS q : ℕ} {L : SerialLayout} {wm om : ℕ → ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (hS : SerialRegsOK tagOff CS q L wm)
    {rem : ℕ} (hrem : s1SrCntCost w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hSrCntRPosWSub1 wm om rem = some (wm', om, rem') ∧
      rem - s1SrCntCost w ≤ rem' ∧ wm' dvTmp1 = (if L.R = 0 then 0 else L.W - 1) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm' x = wm x) := by
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  refine hIfZero_ex_s (by omega) (by decide) (dv200 h200)
    hwm trivial (emit_eV rfl) (by dsimp [s1SrCntCost, hExprCost] at hrem ⊢; omega)
    (fun hR0 wm1 rem1 hge1 hlt1 hrem1 => ?_) (fun hR0 wm1 rem1 hge1 hlt1 hrem1 => ?_)
  · obtain ⟨wm', rem', hev, hr', hv, hfr⟩ := evalMemStmt_hAssign (dst := dvTmp1) (e := eC 0)
      (om := om) (rem := rem1) (by omega) (by decide) trivial hlt1 trivial (emit_eC h0_w)
      (by dsimp [s1SrCntCost, hExprCost] at *; omega)
    rw [hS.R_eq] at hR0
    exact ⟨wm', rem', hev, by dsimp [s1SrCntCost, hExprCost] at *; omega,
      by simp [hR0, hv], fun x hx hne => (hfr x hx hne).trans (hge1 x hx)⟩
  · have hmW : wm1 dvSrW = L.W := (hge1 dvSrW (by decide)).trans hS.W_eq
    rw [hS.R_eq] at hR0
    refine hIfZero_ex_s (by omega) (by decide) (dv200 h200)
      hlt1 trivial (emit_eV rfl) (by dsimp [s1SrCntCost, hExprCost] at *; omega)
      (fun hW0 wm2 rem2 hge2 hlt2 hrem2 => ?_) (fun hW0 wm2 rem2 hge2 hlt2 hrem2 => ?_)
    · obtain ⟨wm', rem', hev, hr', hv, hfr⟩ := evalMemStmt_hAssign (dst := dvTmp1) (e := eC 0)
        (om := om) (rem := rem2) (by omega) (by decide) trivial hlt2 trivial (emit_eC h0_w)
        (by dsimp [s1SrCntCost, hExprCost] at *; omega)
      rw [hmW] at hW0
      exact ⟨wm', rem', hev, by dsimp [s1SrCntCost, hExprCost] at *; omega,
        by simp [hR0, hW0, hv],
        fun x hx hne => ((hfr x hx hne).trans (hge2 x hx)).trans (hge1 x hx)⟩
    · have hmW2 : wm2 dvSrW = L.W := (hge2 dvSrW (by decide)).trans hmW
      rw [hmW] at hW0
      have heSub : evalHExpr w R A Dc wm2 (eSub (eV dvSrW) (eC 1)) = some (L.W - 1) :=
        hExpr_sub_eq (emit_eV hmW2) (emit_eC h1_w) (by omega) (by rw [← hmW2]; exact hlt2 _)
      obtain ⟨wm', rem', hev, hr', hv, hfr⟩ := evalMemStmt_hAssign (dst := dvTmp1)
        (e := eSub (eV dvSrW) (eC 1)) (om := om) (rem := rem2) (by omega) (by decide)
        ⟨(dv200 h200), trivial⟩ hlt2 ⟨trivial, trivial⟩ heSub
        (by dsimp [s1SrCntCost, hExprCost] at *; omega)
      exact ⟨wm', rem', hev, by dsimp [s1SrCntCost, hExprCost] at *; omega,
        by simp [hR0, hv], fun x hx hne => ((hfr x hx hne).trans (hge2 x hx)).trans (hge1 x hx)⟩

lemma evalMemStmt_hSrCntWPosRSub1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w)
    {tagOff CS q : ℕ} {L : SerialLayout} {wm om : ℕ → ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (hS : SerialRegsOK tagOff CS q L wm)
    {rem : ℕ} (hrem : s1SrCntCost w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hSrCntWPosRSub1 wm om rem = some (wm', om, rem') ∧
      rem - s1SrCntCost w ≤ rem' ∧ wm' dvTmp1 = (if L.W = 0 then 0 else L.R - 1) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm' x = wm x) := by
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  refine hIfZero_ex_s (by omega) (by decide) (dv200 h200)
    hwm trivial (emit_eV rfl) (by dsimp [s1SrCntCost, hExprCost] at hrem ⊢; omega)
    (fun hW0 wm1 rem1 hge1 hlt1 hrem1 => ?_) (fun hW0 wm1 rem1 hge1 hlt1 hrem1 => ?_)
  · obtain ⟨wm', rem', hev, hr', hv, hfr⟩ := evalMemStmt_hAssign (dst := dvTmp1) (e := eC 0)
      (om := om) (rem := rem1) (by omega) (by decide) trivial hlt1 trivial (emit_eC h0_w)
      (by dsimp [s1SrCntCost, hExprCost] at *; omega)
    rw [hS.W_eq] at hW0
    exact ⟨wm', rem', hev, by dsimp [s1SrCntCost, hExprCost] at *; omega,
      by simp [hW0, hv], fun x hx hne => (hfr x hx hne).trans (hge1 x hx)⟩
  · have hmR : wm1 dvSrR = L.R := (hge1 dvSrR (by decide)).trans hS.R_eq
    rw [hS.W_eq] at hW0
    refine hIfZero_ex_s (by omega) (by decide) (dv200 h200)
      hlt1 trivial (emit_eV rfl) (by dsimp [s1SrCntCost, hExprCost] at *; omega)
      (fun hR0 wm2 rem2 hge2 hlt2 hrem2 => ?_) (fun hR0 wm2 rem2 hge2 hlt2 hrem2 => ?_)
    · obtain ⟨wm', rem', hev, hr', hv, hfr⟩ := evalMemStmt_hAssign (dst := dvTmp1) (e := eC 0)
        (om := om) (rem := rem2) (by omega) (by decide) trivial hlt2 trivial (emit_eC h0_w)
        (by dsimp [s1SrCntCost, hExprCost] at *; omega)
      rw [hmR] at hR0
      exact ⟨wm', rem', hev, by dsimp [s1SrCntCost, hExprCost] at *; omega,
        by simp [hW0, hR0, hv],
        fun x hx hne => ((hfr x hx hne).trans (hge2 x hx)).trans (hge1 x hx)⟩
    · have hmR2 : wm2 dvSrR = L.R := (hge2 dvSrR (by decide)).trans hmR
      rw [hmR] at hR0
      have heSub : evalHExpr w R A Dc wm2 (eSub (eV dvSrR) (eC 1)) = some (L.R - 1) :=
        hExpr_sub_eq (emit_eV hmR2) (emit_eC h1_w) (by omega) (by rw [← hmR2]; exact hlt2 _)
      obtain ⟨wm', rem', hev, hr', hv, hfr⟩ := evalMemStmt_hAssign (dst := dvTmp1)
        (e := eSub (eV dvSrR) (eC 1)) (om := om) (rem := rem2) (by omega) (by decide)
        ⟨(dv200 h200), trivial⟩ hlt2 ⟨trivial, trivial⟩ heSub
        (by dsimp [s1SrCntCost, hExprCost] at *; omega)
      exact ⟨wm', rem', hev, by dsimp [s1SrCntCost, hExprCost] at *; omega,
        by simp [hW0, hv], fun x hx hne => ((hfr x hx hne).trans (hge2 x hx)).trans (hge1 x hx)⟩

lemma evalMemStmt_hSrCntRWSub1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w)
    {tagOff CS q : ℕ} {L : SerialLayout} {wm om : ℕ → ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (hS : SerialRegsOK tagOff CS q L wm)
    (hW_half : L.W < 2 ^ (w - 1)) (hRW_w : (L.R - 1) * L.W < 2 ^ w)
    {rem : ℕ} (hrem : s1SrCntCost w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hSrCntRWSub1 wm om rem = some (wm', om, rem') ∧
      rem - s1SrCntCost w ≤ rem' ∧ wm' dvTmp1 = (L.R - 1) * L.W - 1 ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm' x = wm x) := by
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  refine hIfZero_ex_s (by omega) (by decide) (dv200 h200)
    hwm trivial (emit_eV rfl) (by dsimp [s1SrCntCost, hExprCost] at hrem ⊢; omega)
    (fun hR0 wm1 rem1 hge1 hlt1 hrem1 => ?_) (fun hR0 wm1 rem1 hge1 hlt1 hrem1 => ?_)
  · obtain ⟨wm', rem', hev, hr', hv, hfr⟩ := evalMemStmt_hAssign (dst := dvTmp1) (e := eC 0)
      (om := om) (rem := rem1) (by omega) (by decide) trivial hlt1 trivial (emit_eC h0_w)
      (by dsimp [s1SrCntCost, hExprCost] at *; omega)
    rw [hS.R_eq] at hR0
    exact ⟨wm', rem', hev, by dsimp [s1SrCntCost, hExprCost] at *; omega,
      by simp [hR0, hv], fun x hx hne => (hfr x hx hne).trans (hge1 x hx)⟩
  · have hmR : wm1 dvSrR = L.R := (hge1 dvSrR (by decide)).trans hS.R_eq
    have hmW : wm1 dvSrW = L.W := (hge1 dvSrW (by decide)).trans hS.W_eq
    rw [hS.R_eq] at hR0
    have heMul : evalHExpr w R A Dc wm1 (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) =
        some ((L.R - 1) * L.W) :=
      evalHExpr_mul (hExpr_sub_eq (emit_eV hmR) (emit_eC h1_w) (by omega)
        (by rw [← hmR]; exact hlt1 _))
        (emit_eV hmW) hRW_w hW_half
    obtain ⟨wm2, rem2, hev2, hr2, hv2, hfr2⟩ := evalMemStmt_hAssign (dst := dvTmp1)
      (e := eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) (om := om) (rem := rem1)
      (by omega) (by decide) ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩
      hlt1 ⟨⟨trivial, trivial⟩, trivial⟩ heMul
      (by dsimp [s1SrCntCost, hExprCost] at *; omega)
    have hlt2 := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2 hlt1).2
    obtain ⟨wm3, rem3, hev3, hr3⟩ :=
      hIfZero_ex_s (R := R) (A := A) (u := u) (Dc := Dc) (e := eV dvTmp1)
      (om := om) (rem := rem2) (by omega) (by decide)
      (dv200 h200) hlt2 trivial (emit_eV rfl)
      (by dsimp [s1SrCntCost, hExprCost] at *; omega)
      (P := fun wf rf => rem - s1SrCntCost w ≤ rf ∧ wf dvTmp1 = (L.R - 1) * L.W - 1 ∧
        (∀ x, 32 ≤ x → x ≠ dvTmp1 → wf x = wm x))
      (fun hc0 wm4 rem4 hge4 hlt4 hrem4 => by
        obtain ⟨wm', rem', hev', hr', hv', hfr'⟩ := evalMemStmt_hAssign (dst := dvTmp1) (e := eC 0)
          (om := om) (rem := rem4) (by omega) (by decide) trivial hlt4 trivial (emit_eC h0_w)
          (by dsimp [s1SrCntCost, hExprCost] at *; omega)
        rw [hv2] at hc0
        exact ⟨wm', rem', hev', by dsimp [s1SrCntCost, hExprCost] at *; omega,
          by simp [hc0, hv'], fun x hx hne =>
            (((hfr' x hx hne).trans (hge4 x hx)).trans (hfr2 x hx hne)).trans (hge1 x hx)⟩)
      (fun hc0 wm4 rem4 hge4 hlt4 hrem4 => by
        have hmT : wm4 dvTmp1 = (L.R - 1) * L.W := (hge4 dvTmp1 (by decide)).trans hv2
        rw [hv2] at hc0
        have heSub : evalHExpr w R A Dc wm4 (eSub (eV dvTmp1) (eC 1)) =
            some ((L.R - 1) * L.W - 1) :=
          hExpr_sub_eq (emit_eV hmT) (emit_eC h1_w) (by omega) (by rw [← hmT]; exact hlt4 _)
        obtain ⟨wm', rem', hev', hr', hv', hfr'⟩ := evalMemStmt_hAssign (dst := dvTmp1)
          (e := eSub (eV dvTmp1) (eC 1)) (om := om) (rem := rem4) (by omega) (by decide)
          ⟨(dv200 h200), trivial⟩ hlt4 ⟨trivial, trivial⟩ heSub
          (by dsimp [s1SrCntCost, hExprCost] at *; omega)
        exact ⟨wm', rem', hev', by dsimp [s1SrCntCost, hExprCost] at *; omega, hv',
          fun x hx hne =>
            (((hfr' x hx hne).trans (hge4 x hx)).trans (hfr2 x hx hne)).trans (hge1 x hx)⟩)
    exact ⟨wm3, rem3, hMemStmt_seq_eq (by omega) hlt1 hev2 hev3, hr3⟩

lemma evalMemStmt_hPushSerial1Core {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    (tagRel : ℕ) {countStmt : MemStmt} {a0E s0E : HExpr}
    {tagOff opsPtr opsLen hp0 countVal a0Val s0Val : ℕ}
    (hTagW : tagOff + tagRel < 2 ^ w) (htagRelW : tagRel < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 1) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 2 < 2 ^ w) (hOpsHalf : opsLen < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hTagOff : wm dvSrTagOff = tagOff)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    (ha0D : a0E.depth ≤ 32) (hs0D : s0E.depth ≤ 32)
    (ha0V : a0E.VarsIn 32 (2 ^ w)) (hs0V : s0E.VarsIn 32 (2 ^ w))
    (hcVal : countVal < 2 ^ w)
    (hcnt : ∀ rem1, s1SrCntCost w ≤ rem1 → ∃ wm1 rem',
      evalMemStmt w R A u Dc countStmt wm om rem1 = some (wm1, om, rem') ∧
      rem1 - s1SrCntCost w ≤ rem' ∧ wm1 dvTmp1 = countVal ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm1 x = wm x))
    (ha0e : countVal ≠ 0 → ∀ wm', (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm' x = wm x) →
      a0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' a0E = some a0Val)
    (hs0e : countVal ≠ 0 → ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvSrA0] → wm' x = wm x) →
      s0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s0E = some s0Val)
    {rem : ℕ} (hrem : s1PushSerial1Cost w + hExprCost w a0E + hExprCost w s0E ≤ rem) :
    let op : SymOp := .repeatBlock countVal false (tagOff + tagRel)
      [(if countVal = 0 then 0 else a0Val, if countVal ≤ 1 then 0 else s0Val)]
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPushSerial1Core tagRel countStmt a0E s0E) wm om rem =
        some (wm', om, rem') ∧
      rem - (s1PushSerial1Cost w + hExprCost w a0E + hExprCost w s0E) ≤ rem' ∧
      wm' dvS1OpsLen = opsLen + 1 ∧ wm' dvHeap = hp0 + 2 ∧
      SymOpMem wm' (opsPtr + 7 * opsLen) op hp0 (hp0 + 2) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvSrA0, dvSrS0, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
        (x < hp0 ∨ hp0 + 2 ≤ x) → wm' x = wm x) := by
  intro op
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h200 : 200 ≤ 2 ^ w := by omega
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_t, hfr1⟩ :=
    hcnt rem (by dsimp [s1PushSerial1Cost, s1SrCntCost] at *; omega)
  dsimp only [s1PushSerial1Cost, s1SrCntCost] at hrem
  dsimp only [s1SrCntCost] at hrem1
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  obtain ⟨wm2, rem2, hev2, hrem2, hv2_t, hv2_a, hv2_s, hfr2⟩ :=
    hIfZero_ex_s (R := R) (A := A) (u := u) (Dc := Dc)
      (e := eV dvTmp1) (om := om) (rem := rem1) (by omega) (by decide) (dv200 h200)
      hwm1_lt trivial (emit_eV hv1_t)
      (P := fun wf rf => rem - (hExprCost w a0E + hExprCost w s0E + 400 + s1SrCntCost w) ≤ rf ∧
        wf dvTmp1 = countVal ∧
        wf dvSrA0 = (if countVal = 0 then 0 else a0Val) ∧
        wf dvSrS0 = (if countVal ≤ 1 then 0 else s0Val) ∧
        (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvSrA0, dvSrS0] → wf x = wm x))
      (by dsimp [s1PushSerial1Cost, s1SrCntCost, hExprCost] at *; omega)
    (fun hc0 w1a r1a hge1 hlt1 hr1a => by
      obtain ⟨w1b, r1b, e1b, hrb, v1b, fr1b⟩ := evalMemStmt_hAssign (dst := dvSrA0) (e := eC 0)
        (om := om) (rem := r1a) (by omega) (by decide) trivial
        hlt1 trivial (emit_eC h0_w) (by dsimp [hExprCost, s1SrCntCost] at *; omega)
      have hlt1b := (evalMemStmt_props w R A u Dc (by omega) r1a _ w1a om w1b om r1b e1b hlt1).2
      obtain ⟨w1c, r1c, e1c, hrc, v1c, fr1c⟩ := evalMemStmt_hAssign (dst := dvSrS0) (e := eC 0)
        (om := om) (rem := r1b) (by omega) (by decide) trivial
        hlt1b trivial (emit_eC h0_w) (by dsimp [hExprCost, s1SrCntCost] at *; omega)
      have hkeep : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvSrA0, dvSrS0] → w1c x = wm x := fun x hx hn =>
        ((fr1c x hx (fun h => hn (by simp [h]))).trans
          (fr1b x hx (fun h => hn (by simp [h])))).trans
          ((hge1 x hx).trans (hfr1 x hx (fun h => hn (by simp [h]))))
      exact ⟨w1c, r1c, hMemStmt_seq_eq (by omega) hlt1 e1b e1c,
        rem_sub4 hrem1 hr1a hrb hrc (by dsimp only [hExprCost, s1SrCntCost]; omega),
        ((fr1c _ (by decide) (by decide)).trans
          (fr1b _ (by decide) (by decide))).trans
          ((hge1 dvTmp1 (by decide)).trans hv1_t),
        by simp [hc0, (fr1c _ (by decide) (by decide)).trans v1b],
        by simp [hc0, v1c], hkeep⟩)
    (fun hc0 w1a r1a hge1 hlt1 hr1a => by
      have ha0 := ha0e hc0 w1a fun x hx hne => (hge1 x hx).trans (hfr1 x hx hne)
      obtain ⟨w1b, r1b, e1b, hrb, v1b, fr1b⟩ := evalMemStmt_hAssign (dst := dvSrA0) (om := om)
        (rem := r1a) (by omega) ha0D ha0V hlt1 ha0.1 ha0.2
        (by dsimp only [hExprCost, s1SrCntCost] at hrem hrem1 hr1a ⊢; omega)
      have hlt1b := (evalMemStmt_props w R A u Dc (by omega) r1a _ w1a om w1b om r1b e1b hlt1).2
      have hm1b_t : w1b dvTmp1 = countVal :=
        (fr1b _ (by decide) (by decide)).trans
          ((hge1 dvTmp1 (by decide)).trans hv1_t)
      have heUlt : evalHExpr w R A Dc w1b (eUlt (eC 1) (eV dvTmp1)) =
          some (if 1 < countVal then 1 else 0) :=
        evalHExpr_ult (evalHExpr_const h1_w) (emit_eV hm1b_t)
      obtain ⟨w1c, r1c, e1c, hrc, v1c, fr1c⟩ :=
        hIfZero_ex_s (R := R) (A := A) (u := u) (Dc := Dc)
          (e := eUlt (eC 1) (eV dvTmp1)) (om := om) (rem := r1b) (by omega) (by decide)
        ⟨trivial, (dv200 h200)⟩ hlt1b ⟨trivial, trivial⟩ heUlt
        (P := fun wf rf => rem - (hExprCost w a0E + hExprCost w s0E + 400 + s1SrCntCost w) ≤ rf ∧
          wf dvSrS0 = (if countVal ≤ 1 then 0 else s0Val) ∧
          (∀ x, 32 ≤ x → x ≠ dvSrS0 → wf x = w1b x))
        (by dsimp [hExprCost, s1SrCntCost] at *; omega)
        (fun hu0 w2a r2a hge2 hlt2 hr2a => by
          obtain ⟨wm', rem', hev', hr', hv', hfr'⟩ := evalMemStmt_hAssign (dst := dvSrS0) (e :=
            eC 0)
            (om := om) (rem := r2a) (by omega) (by decide)
            trivial hlt2 trivial (emit_eC h0_w) (by dsimp [hExprCost, s1SrCntCost] at *; omega)
          have hcLe : countVal ≤ 1 := by split_ifs at hu0 with h; omega
          exact ⟨wm', rem', hev',
            rem_sub5 hrem1 hr1a hrb hr2a hr'
              (by dsimp only [hExprCost, s1SrCntCost]; linarith only []),
            by simp [hcLe, hv'],
            fun x hx hne => (hfr' x hx hne).trans (hge2 x hx)⟩)
        (fun hu0 w2a r2a hge2 hlt2 hr2a => by
          have hs0 := hs0e hc0 w2a fun x hx hn =>
            ((hge2 x hx).trans (fr1b x hx (fun h => hn (by simp [h])))).trans
              ((hge1 x hx).trans (hfr1 x hx (fun h => hn (by simp [h]))))
          obtain ⟨wm', rem', hev', hr', hv', hfr'⟩ := evalMemStmt_hAssign (dst := dvSrS0) (om := om)
            (rem := r2a) (by omega) hs0D hs0V hlt2 hs0.1 hs0.2
            (by dsimp [hExprCost, s1SrCntCost] at *; omega)
          have hcGt : ¬ countVal ≤ 1 := by split_ifs at hu0 with h <;> omega
          exact ⟨wm', rem', hev',
            rem_sub5 hrem1 hr1a hrb hr2a hr'
              (by dsimp only [hExprCost, s1SrCntCost]; linarith only []),
            by simp [hcGt, hv'],
            fun x hx hne => (hfr' x hx hne).trans (hge2 x hx)⟩)
      have hkeep : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvSrA0, dvSrS0] → w1c x = wm x := fun x hx hn =>
        ((fr1c x hx (fun h => hn (by simp [h]))).trans
          (fr1b x hx (fun h => hn (by simp [h])))).trans
          ((hge1 x hx).trans (hfr1 x hx (fun h => hn (by simp [h]))))
      exact ⟨w1c, r1c, hMemStmt_seq_eq (by omega) hlt1 e1b e1c, hrc,
        (fr1c _ (by decide) (by decide)).trans hm1b_t,
        by simp [hc0, (fr1c _ (by decide) (by decide)).trans v1b],
        v1c, hkeep⟩)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2 hwm1_lt).2
  have hm2_tag : wm2 dvSrTagOff = tagOff :=
    (hfr2 _ (by decide) (by decide)).trans hTagOff
  have hm2_op : wm2 dvS1OpsPtr = opsPtr :=
    (hfr2 _ (by decide) (by decide)).trans hOP
  have hm2_ol : wm2 dvS1OpsLen = opsLen :=
    (hfr2 _ (by decide) (by decide)).trans hOL
  have hm2_hp : wm2 dvHeap = hp0 :=
    (hfr2 _ (by decide) (by decide)).trans hHp
  obtain ⟨wm3, rem3, hev3, hrem3, v3_ol, v3_hp, v3_0, v3_1, v3_2, v3_3, v3_4, v3_5, v3_6,
      v3_a0, v3_s0, hfr3⟩ :=
    evalMemStmt_hPushOp1 (R := R) (A := A) (u := u) (Dc := Dc)
      hw hOps200 hOpsDisj hHpW hOpsHalf (om := om) (rem := rem2)
      hwm2_lt hm2_op hm2_ol hm2_hp
      (cE := eV dvTmp1) (tE := eAdd (eV dvSrTagOff) (eC tagRel))
      (o0E := eV dvSrA0) (s0E := eV dvSrS0)
      (by decide) (by simp [HExpr.depth]) (by decide) (by decide)
      (dv200 h200) ⟨(dv200 h200), trivial⟩
      (dv200 h200) (dv200 h200)
      (fun wm' hge => ⟨trivial, emit_eV ((hge dvTmp1 (by decide) (by decide)).trans hv2_t)⟩)
      (fun wm' hge => ⟨⟨trivial, trivial⟩, by
        refine (evalHExpr_add (evalHExpr_var _) (evalHExpr_const htagRelW) ?_).trans ?_
        · rw [hge dvSrTagOff (by decide) (by decide)
            (Or.inl (by dsimp [dvSrTagOff]; omega)), hm2_tag]; exact hTagW
        · rw [hge dvSrTagOff (by decide) (by decide)
            (Or.inl (by dsimp [dvSrTagOff]; omega)), hm2_tag]⟩)
      (fun wm' hge => ⟨trivial, emit_eV ((hge dvSrA0 (by decide) (by decide) 
          (Or.inl (by dsimp only [dvSrA0]; omega))
          (by dsimp [dvSrA0]; omega)).trans
          hv2_a)⟩)
      (fun wm' hge => ⟨trivial, emit_eV ((hge dvSrS0 (by decide) (by decide) 
          (Or.inl (by dsimp only [dvSrS0]; omega))
          (by dsimp [dvSrS0]; omega)).trans
          hv2_s)⟩)
      hcVal hTagW (by dsimp [s1PushSerial1Cost, s1SrCntCost, hExprCost] at *; omega)
  refine ⟨wm3, rem3, hMemStmt_seq_eq (by
    omega) hwm hev1 (hMemStmt_seq_eq (by omega) hwm1_lt hev2 hev3),
    by dsimp [s1PushSerial1Cost, s1SrCntCost, hExprCost] at *; omega, v3_ol, v3_hp, ?_, ?_⟩
  · refine ⟨rfl, v3_0, v3_1, v3_2, v3_3, v3_4, by simpa [op] using v3_5, le_of_eq v3_6.symm,
      by simp [v3_6], fun j => ?_⟩
    have hj : j.val = 0 := Nat.lt_one_iff.mp (by simp)
    simp only [hj, v3_6]
    exact ⟨v3_a0, v3_s0⟩
  · intro x hx hnot hdo hdh
    exact (hfr3 x hx (fun h => hnot (mem_sub_all h))
      hdo hdh).trans (hfr2 x hx (fun h =>
        hnot (mem_sub_all h)))

lemma evalMemStmt_hPushSerial2Core {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    (tagRel : ℕ) {countStmt : MemStmt} {a0E a1E s0E : HExpr}
    {tagOff opsPtr opsLen hp0 countVal a0Val a1Val s0Val : ℕ}
    (hTagW : tagOff + tagRel < 2 ^ w) (htagRelW : tagRel < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + 1) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 4 < 2 ^ w) (hOpsHalf : opsLen < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hTagOff : wm dvSrTagOff = tagOff)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    (ha0D : a0E.depth ≤ 32) (ha1D : a1E.depth ≤ 32) (hs0D : s0E.depth ≤ 32)
    (ha0V : a0E.VarsIn 32 (2 ^ w)) (ha1V : a1E.VarsIn 32 (2 ^ w)) (hs0V : s0E.VarsIn 32 (2 ^ w))
    (hcVal : countVal < 2 ^ w)
    (hcnt : ∀ rem1, s1SrCntCost w ≤ rem1 → ∃ wm1 rem',
      evalMemStmt w R A u Dc countStmt wm om rem1 = some (wm1, om, rem') ∧
      rem1 - s1SrCntCost w ≤ rem' ∧ wm1 dvTmp1 = countVal ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm1 x = wm x))
    (ha0e : countVal ≠ 0 → ∀ wm', (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm' x = wm x) →
      a0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' a0E = some a0Val)
    (ha1e : countVal ≠ 0 → ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvSrA0] → wm' x = wm x) →
      a1E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' a1E = some a1Val)
    (hs0e : countVal ≠ 0 → ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvSrA0, dvSrA1] → wm' x = wm x) →
      s0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s0E = some s0Val)
    {rem : ℕ}
    (hrem : s1PushSerial2Cost w + hExprCost w a0E + hExprCost w a1E + hExprCost w s0E ≤ rem) :
    let op : SymOp := .repeatBlock countVal false (tagOff + tagRel)
      [(if countVal = 0 then 0 else a0Val, if countVal ≤ 1 then 0 else s0Val),
       (if countVal = 0 then 0 else a1Val, if countVal ≤ 1 then 0 else s0Val)]
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPushSerial2Core tagRel countStmt a0E a1E s0E) wm om rem =
        some (wm', om, rem') ∧
      rem - (s1PushSerial2Cost w + hExprCost w a0E + hExprCost w a1E + hExprCost w s0E) ≤ rem' ∧
      wm' dvS1OpsLen = opsLen + 1 ∧ wm' dvHeap = hp0 + 4 ∧
      SymOpMem wm' (opsPtr + 7 * opsLen) op hp0 (hp0 + 4) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvSrA0, dvSrA1, dvSrS0, dvS1OpsLen,
        dvHeap] → (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
        (x < hp0 ∨ hp0 + 4 ≤ x) → wm' x = wm x) := by
  intro op
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h200 : 200 ≤ 2 ^ w := by omega
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_t, hfr1⟩ :=
    hcnt rem (by dsimp [s1PushSerial2Cost, s1SrCntCost] at *; omega)
  dsimp only [s1PushSerial2Cost, s1SrCntCost] at hrem
  dsimp only [s1SrCntCost] at hrem1
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  obtain ⟨wm2, rem2, hev2, hrem2, hv2_t, hv2_a0, hv2_a1, hv2_s, hfr2⟩ :=
    hIfZero_ex_s (R := R) (A := A) (u := u) (Dc := Dc)
      (e := eV dvTmp1) (om := om) (rem := rem1) (by omega) (by decide) (dv200 h200)
      hwm1_lt trivial (emit_eV hv1_t)
      (P := fun wf rf =>
        rem - (hExprCost w a0E + hExprCost w a1E + hExprCost w s0E + 450 + s1SrCntCost w) ≤ rf ∧
        wf dvTmp1 = countVal ∧
        wf dvSrA0 = (if countVal = 0 then 0 else a0Val) ∧
        wf dvSrA1 = (if countVal = 0 then 0 else a1Val) ∧
        wf dvSrS0 = (if countVal ≤ 1 then 0 else s0Val) ∧
        (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvSrA0, dvSrA1, dvSrS0] → wf x = wm x))
      (by dsimp [s1PushSerial2Cost, s1SrCntCost, hExprCost] at *; omega)
    (fun hc0 w1a r1a hge1 hlt1 hr1a => by
      obtain ⟨w1b, r1b, e1b, hrb, v1b, fr1b⟩ := evalMemStmt_hAssign (dst := dvSrA0) (e := eC 0)
        (om := om) (rem := r1a) (by omega) (by decide) trivial
        hlt1 trivial (emit_eC h0_w) (by dsimp [hExprCost, s1SrCntCost] at *; omega)
      have hlt1b := (evalMemStmt_props w R A u Dc (by omega) r1a _ w1a om w1b om r1b e1b hlt1).2
      obtain ⟨w1c, r1c, e1c, hrc, v1c, fr1c⟩ := evalMemStmt_hAssign (dst := dvSrA1) (e := eC 0)
        (om := om) (rem := r1b) (by omega) (by decide) trivial
        hlt1b trivial (emit_eC h0_w) (by dsimp [hExprCost, s1SrCntCost] at *; omega)
      have hlt1c := (evalMemStmt_props w R A u Dc (by omega) r1b _ w1b om w1c om r1c e1c hlt1b).2
      obtain ⟨w1d, r1d, e1d, hrd, v1d, fr1d⟩ := evalMemStmt_hAssign (dst := dvSrS0) (e := eC 0)
        (om := om) (rem := r1c) (by omega) (by decide) trivial
        hlt1c trivial (emit_eC h0_w) (by dsimp [hExprCost, s1SrCntCost] at *; omega)
      have hkeep : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvSrA0, dvSrA1, dvSrS0] → w1d x = wm x :=
        fun x hx hn =>
        (((fr1d x hx (fun h => hn (by simp [h]))).trans
          (fr1c x hx (fun h => hn (by simp [h])))).trans
          (fr1b x hx (fun h => hn (by simp [h])))).trans
          ((hge1 x hx).trans (hfr1 x hx (fun h => hn (by simp [h]))))
      exact ⟨w1d, r1d,
        hMemStmt_seq_eq (by omega) hlt1 e1b (hMemStmt_seq_eq (by omega) hlt1b e1c e1d),
        by
          have h4 : rem - (200 * w + 800) ≤ r1c :=
            rem_sub4 hrem1 hr1a hrb hrc (by dsimp only [hExprCost]; omega)
          exact rem_sub2 h4 hrd (by dsimp only [hExprCost, s1SrCntCost]; omega),
        (((fr1d _ (by decide) (by decide)).trans
          (fr1c _ (by decide) (by decide))).trans
          (fr1b _ (by decide) (by decide))).trans
          ((hge1 dvTmp1 (by decide)).trans hv1_t),
        by
        simp [hc0, ((fr1d _ (by decide) (by decide)).trans
          (fr1c _ (by decide) (by decide))).trans v1b],
        by simp [hc0, (fr1d _ (by decide) (by decide)).trans v1c],
        by simp [hc0, v1d], hkeep⟩)
    (fun hc0 w1a r1a hge1 hlt1 hr1a => by
      have ha0 := ha0e hc0 w1a fun x hx hne => (hge1 x hx).trans (hfr1 x hx hne)
      obtain ⟨w1b, r1b, e1b, hrb, v1b, fr1b⟩ := evalMemStmt_hAssign (dst := dvSrA0) (om := om)
        (rem := r1a) (by omega) ha0D ha0V hlt1 ha0.1 ha0.2
        (by dsimp only [hExprCost, s1SrCntCost] at hrem hrem1 hr1a ⊢; omega)
      have hlt1b := (evalMemStmt_props w R A u Dc (by omega) r1a _ w1a om w1b om r1b e1b hlt1).2
      have ha1 := ha1e hc0 w1b fun x hx hn =>
        (fr1b x hx (fun h => hn (by simp [h]))).trans ((hge1 x hx).trans (hfr1 x hx (fun h =>
          hn (by simp [h]))))
      obtain ⟨w1c, r1c, e1c, hrc, v1c, fr1c⟩ := evalMemStmt_hAssign (dst := dvSrA1) (om := om)
        (rem := r1b) (by omega) ha1D ha1V hlt1b ha1.1 ha1.2
        (by dsimp only [hExprCost, s1SrCntCost] at hrem hrem1 hr1a hrb ⊢; omega)
      have hlt1c := (evalMemStmt_props w R A u Dc (by omega) r1b _ w1b om w1c om r1c e1c hlt1b).2
      have hm1c_t : w1c dvTmp1 = countVal :=
        ((fr1c _ (by decide) (by decide)).trans
          (fr1b _ (by decide) (by decide))).trans
          ((hge1 dvTmp1 (by decide)).trans hv1_t)
      have heUlt : evalHExpr w R A Dc w1c (eUlt (eC 1) (eV dvTmp1)) =
          some (if 1 < countVal then 1 else 0) :=
        evalHExpr_ult (evalHExpr_const h1_w) (emit_eV hm1c_t)
      obtain ⟨w1d, r1d, e1d, hrd, v1d, fr1d⟩ :=
        hIfZero_ex_s (R := R) (A := A) (u := u) (Dc := Dc)
          (e := eUlt (eC 1) (eV dvTmp1)) (om := om) (rem := r1c) (by omega) (by decide)
        ⟨trivial, (dv200 h200)⟩ hlt1c ⟨trivial, trivial⟩ heUlt
        (P := fun wf rf =>
          rem - (hExprCost w a0E + hExprCost w a1E + hExprCost w s0E + 450 + s1SrCntCost w) ≤ rf ∧
          wf dvSrS0 = (if countVal ≤ 1 then 0 else s0Val) ∧
          (∀ x, 32 ≤ x → x ≠ dvSrS0 → wf x = w1c x))
        (by dsimp [hExprCost, s1SrCntCost] at *; omega)
        (fun hu0 w2a r2a hge2 hlt2 hr2a => by
          obtain ⟨wm', rem', hev', hr', hv', hfr'⟩ := evalMemStmt_hAssign (dst := dvSrS0) (e :=
            eC 0)
            (om := om) (rem := r2a) (by omega) (by decide)
            trivial hlt2 trivial (emit_eC h0_w) (by dsimp [hExprCost, s1SrCntCost] at *; omega)
          have hcLe : countVal ≤ 1 := by split_ifs at hu0 with h; omega
          exact ⟨wm', rem', hev',
            rem_sub6 hrem1 hr1a hrb hrc hr2a hr'
              (by dsimp only [hExprCost, s1SrCntCost]; linarith only []),
            by simp [hcLe, hv'],
            fun x hx hne => (hfr' x hx hne).trans (hge2 x hx)⟩)
        (fun hu0 w2a r2a hge2 hlt2 hr2a => by
          have hs0 := hs0e hc0 w2a fun x hx hn =>
            (((hge2 x hx).trans (fr1c x hx (fun h => hn (by simp [h])))).trans
              (fr1b x hx (fun h => hn (by simp [h])))).trans
              ((hge1 x hx).trans (hfr1 x hx (fun h => hn (by simp [h]))))
          obtain ⟨wm', rem', hev', hr', hv', hfr'⟩ := evalMemStmt_hAssign (dst := dvSrS0) (om := om)
            (rem := r2a) (by omega) hs0D hs0V hlt2 hs0.1 hs0.2
            (by dsimp [hExprCost, s1SrCntCost] at *; omega)
          have hcGt : ¬ countVal ≤ 1 := by split_ifs at hu0 with h <;> omega
          exact ⟨wm', rem', hev',
            rem_sub6 hrem1 hr1a hrb hrc hr2a hr'
              (by dsimp only [hExprCost, s1SrCntCost]; linarith only []),
            by simp [hcGt, hv'],
            fun x hx hne => (hfr' x hx hne).trans (hge2 x hx)⟩)
      have hkeep : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvSrA0, dvSrA1, dvSrS0] → w1d x = wm x :=
        fun x hx hn =>
        (((fr1d x hx (fun h => hn (by simp [h]))).trans
          (fr1c x hx (fun h => hn (by simp [h])))).trans
          (fr1b x hx (fun h => hn (by simp [h])))).trans
          ((hge1 x hx).trans (hfr1 x hx (fun h => hn (by simp [h]))))
      exact ⟨w1d, r1d,
        hMemStmt_seq_eq (by omega) hlt1 e1b (hMemStmt_seq_eq (by omega) hlt1b e1c e1d),
        hrd, (fr1d _ (by decide) (by decide)).trans hm1c_t,
        by
        simp [hc0, ((fr1d _ (by decide) (by decide)).trans
          (fr1c _ (by decide) (by decide))).trans v1b],
        by simp [hc0, (fr1d _ (by decide) (by decide)).trans v1c],
        v1d, hkeep⟩)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2 hwm1_lt).2
  have hm2_tag : wm2 dvSrTagOff = tagOff :=
    (hfr2 _ (by decide) (by decide)).trans
      hTagOff
  have hm2_op : wm2 dvS1OpsPtr = opsPtr :=
    (hfr2 _ (by decide) (by decide)).trans hOP
  have hm2_ol : wm2 dvS1OpsLen = opsLen :=
    (hfr2 _ (by decide) (by decide)).trans hOL
  have hm2_hp : wm2 dvHeap = hp0 :=
    (hfr2 _ (by decide) (by decide)).trans hHp
  obtain ⟨wm3, rem3, hev3, hrem3, v3_ol, v3_hp, v3_0, v3_1, v3_2, v3_3, v3_4, v3_5, v3_6,
      v3_a0, v3_s0, v3_a1, v3_s1, hfr3⟩ :=
    evalMemStmt_hPushOp2 (R := R) (A := A) (u := u) (Dc := Dc)
      hw hOps200 hOpsDisj hHpW hOpsHalf (om := om) (rem := rem2)
      hwm2_lt hm2_op hm2_ol hm2_hp
      (cE := eV dvTmp1) (tE := eAdd (eV dvSrTagOff) (eC tagRel))
      (o0E := eV dvSrA0) (s0E := eV dvSrS0) (o1E := eV dvSrA1) (s1E := eV dvSrS0)
      (by decide) (by simp [HExpr.depth]) (by decide) (by decide) (by decide) (by decide)
      (dv200 h200) ⟨(dv200 h200), trivial⟩
      (dv200 h200) (dv200 h200)
      (dv200 h200) (dv200 h200)
      (fun wm' hge => ⟨trivial, emit_eV ((hge dvTmp1 (by decide) (by decide)).trans hv2_t)⟩)
      (fun wm' hge => ⟨⟨trivial, trivial⟩, by
        refine (evalHExpr_add (evalHExpr_var _) (evalHExpr_const htagRelW) ?_).trans ?_
        · rw [hge dvSrTagOff (by decide) (by decide)
            (Or.inl (by dsimp [dvSrTagOff]; omega)), hm2_tag]; exact hTagW
        · rw [hge dvSrTagOff (by decide) (by decide)
            (Or.inl (by dsimp [dvSrTagOff]; omega)), hm2_tag]⟩)
      (fun wm' hge => ⟨trivial, emit_eV ((hge dvSrA0 (by decide) (by decide) 
          (Or.inl (by dsimp only [dvSrA0]; omega))
          (Or.inl (by dsimp [dvSrA0]; omega))).trans
          hv2_a0)⟩)
      (fun wm' hge => ⟨trivial, emit_eV ((hge dvSrS0 (by decide) (by decide) 
          (Or.inl (by dsimp only [dvSrS0]; omega))
          (Or.inl (by dsimp [dvSrS0]; omega))).trans
          hv2_s)⟩)
      (fun wm' hge => ⟨trivial, emit_eV ((hge dvSrA1 (by decide) (by decide) 
          (Or.inl (by dsimp only [dvSrA1]; omega))
          (Or.inl (by dsimp [dvSrA1]; omega))).trans
          hv2_a1)⟩)
      (fun wm' hge => ⟨trivial, emit_eV ((hge dvSrS0 (by decide) (by decide) 
          (Or.inl (by dsimp only [dvSrS0]; omega))
          (Or.inl (by dsimp [dvSrS0]; omega))).trans
          hv2_s)⟩)
      hcVal hTagW (by dsimp [s1PushSerial2Cost, s1SrCntCost, hExprCost] at *; omega)
  refine ⟨wm3, rem3, hMemStmt_seq_eq (by
    omega) hwm hev1 (hMemStmt_seq_eq (by omega) hwm1_lt hev2 hev3),
    by dsimp [s1PushSerial2Cost, s1SrCntCost, hExprCost] at *; omega, v3_ol, v3_hp, ?_, ?_⟩
  · refine ⟨rfl, v3_0, v3_1, v3_2, v3_3, v3_4, by simpa [op] using v3_5, le_of_eq v3_6.symm,
      by simp [v3_6], fun j => ?_⟩
    have hj : j.val = 0 ∨ j.val = 1 := by have := j.isLt; simp at this; omega
    rcases hj with hj | hj <;> simp only [hj, v3_6]
    · exact ⟨v3_a0, v3_s0⟩
    · exact ⟨v3_a1, v3_s1⟩
  · intro x hx hnot hdo hdh
    exact (hfr3 x hx (fun h => hnot (mem_sub_all h))
      hdo hdh).trans (hfr2 x hx (fun h =>
        hnot (mem_sub_all h)))

private lemma seg4_zero_loop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {nArgsVal hp0 : ℕ} (hnArgsHalf : nArgsVal < 2 ^ (w - 1))
    (hHp200 : 200 ≤ hp0) (hHpW : hp0 + 2 * nArgsVal < 2 ^ w)
    {w1a om : ℕ → ℕ} (hlt1 : ∀ a, w1a a < 2 ^ w)
    (h1a_na : w1a dvSrNArgs = nArgsVal) (h1a_a2 : w1a dvAcc2 = hp0)
    {r1a : ℕ} (hrem_t : 18 + 24 + (24 + 24) + (nArgsVal * (600 * w + 2500) + 36) ≤ r1a) :
    ∃ (wf omf : ℕ → ℕ) (rf : ℕ),
      evalMemStmt w R A u Dc (hForRange dvSrK dvSrKBnd (eC 0) (eV dvSrNArgs)
        (mSeqList
          [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvSrK))) (eC 0),
            hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvSrK)) (eC 1))) (eC 0) ]))
        w1a om r1a = some (wf, omf, rf) ∧
      r1a - (18 + 24 + (24 + 24) + ((nArgsVal - 0) * (200 * w + 700 + 174) + 36)) ≤ rf ∧
      (∀ k, k < nArgsVal - 0 → wf (hp0 + 2 * k) = 0 ∧ wf (hp0 + 2 * k + 1) = 0) ∧
      (∀ x, 32 ≤ x → x ∉ [dvSrK, dvSrKBnd] → (x < hp0 ∨ hp0 + 2 * nArgsVal ≤ x) →
        wf x = w1a x) := by
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hnW : nArgsVal < 2 ^ w := hHalf_w _ hnArgsHalf
  let InvT : ℕ → (ℕ → ℕ) → Prop := fun n wc =>
    n ≤ nArgsVal ∧ wc dvSrKBnd = nArgsVal ∧ wc dvSrK = nArgsVal - n ∧ wc dvAcc2 = hp0 ∧
    (∀ k, k < nArgsVal - n → wc (hp0 + 2 * k) = 0 ∧ wc (hp0 + 2 * k + 1) = 0) ∧
    (∀ x, 32 ≤ x → x ∉ [dvSrK, dvSrKBnd] → (x < hp0 ∨ hp0 + 2 * nArgsVal ≤ x) →
      wc x = w1a x)
  have hmulT : (nArgsVal - 0) * (200 * w + 700 + 174) ≤ nArgsVal * (600 * w + 2500) := by
    simpa using Nat.mul_le_mul_left nArgsVal (by omega : 200 * w + 700 + 174 ≤ 600 * w + 2500)
  have hloopT : ∃ wf omf rf,
      evalMemStmt w R A u Dc (hForRange dvSrK dvSrKBnd (eC 0) (eV dvSrNArgs)
        (mSeqList
          [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvSrK))) (eC 0),
            hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvSrK)) (eC 1))) (eC 0) ]))
        w1a om r1a = some (wf, omf, rf) ∧
      r1a - ((hExprCost w (eC 0) + 24) + (hExprCost w (eV dvSrNArgs) + 24) +
        ((nArgsVal - 0) * (200 * w + 700 + 174) + 36)) ≤ rf ∧ InvT 0 wf := by
    refine evalMemStmt_hForRange_run (by omega) dvSrK dvSrKBnd (dv200 h200)
      (dv200 h200) (by decide) (eC 0) (eV dvSrNArgs)
      (mSeqList
        [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvSrK))) (eC 0),
          hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvSrK)) (eC 1))) (eC 0) ])
      (200 * w + 700) (by decide) (by decide) trivial (dv200 h200)
      w1a om r1a 0 nArgsVal hlt1 trivial (emit_eC h0_w)
      (fun wm' hge => ⟨trivial, emit_eV ((hge dvSrNArgs (by decide) (by decide)).trans
        h1a_na)⟩)
      (Nat.zero_le _) hnW InvT ?_ ?_ ?_ ?_
      (by dsimp only [hExprCost]; linarith only [hrem_t, hmulT])
    · intro n x1 x2 heq ⟨hle, hb, hk, ha2, hks, hfr⟩
      exact ⟨hle, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hk,
        (heq _ (by decide)).symm.trans ha2, fun k hk' =>
          ⟨(heq _ (by omega)).symm.trans (hks k hk').1,
           (heq _ (by omega)).symm.trans (hks k hk').2⟩,
        fun x hx hn hdh => (heq x hx).symm.trans (hfr x hx hn hdh)⟩
    · intro w2 hup
      exact ⟨by omega, by rw [hup _ (by decide), Function.update_self],
        by rw [hup _ (by decide), Function.update_of_ne (by decide),
          Function.update_self]; omega,
        by rw [hup _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by
           decide),
          h1a_a2],
        fun k hk => by omega,
        fun x hx hn hdh => by
          rw [hup x hx, Function.update_of_ne (fun h => hn (by simp [h])),
            Function.update_of_ne (fun h => hn (by simp [h]))]⟩
    · intro n wc ⟨hle, hb, hk, _⟩
      exact ⟨hb, hk, fun hn => by omega⟩
    · intro n wc omc rc hn ⟨hle, hb, hk, ha2, hks, hfr⟩ hwc_lt hrc
      let k := nArgsVal - n
      have hk_eq : wc dvSrK = k := hk
      have hk_lt : k < nArgsVal := by omega
      have hk_half : k < 2 ^ (w - 1) := lt_trans hk_lt hnArgsHalf
      have heA1 : evalHExpr w R A Dc wc (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvSrK))) =
          some (hp0 + 2 * k) := by
        refine evalHExpr_add (emit_eV ha2)
          (evalHExpr_mul (evalHExpr_const h2_w) (emit_eV hk_eq)
            (by omega) hk_half) (by omega)
      obtain ⟨wS1, rS1, eS1, hrS1, vS1, frS1⟩ :=
        evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eMul (eC 2) (eV dvSrK)))
          (valE := eC 0) (om := omc) (rem := rc) (by omega) (by decide) (by decide)
          ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩ trivial hwc_lt
          (by repeat first | exact trivial | constructor) trivial heA1 (emit_eC h0_w) 
            (by dsimp only [hExprCost] at *; omega)
      have hltS1 := (evalMemStmt_props w R A u Dc
        (by omega) rc _ wc omc wS1 omc rS1 eS1 hwc_lt).2
      have hS1_a2 : wS1 dvAcc2 = hp0 :=
        (frS1 dvAcc2 (by decide) (by dsimp [dvAcc2]; omega)).trans ha2
      have hS1_k : wS1 dvSrK = k :=
        (frS1 dvSrK (by decide) (by dsimp [dvSrK]; omega)).trans hk_eq
      have heA2 : evalHExpr w R A Dc wS1
          (eAdd (eV dvAcc2)
            (eAdd (eMul (eC 2) (eV dvSrK)) (eC 1))) = some (hp0 + (2 * k + 1)) :=
            by
        refine evalHExpr_add (emit_eV hS1_a2)
          (evalHExpr_add (evalHExpr_mul (evalHExpr_const h2_w) (emit_eV hS1_k)
            (by omega) hk_half) (evalHExpr_const h1_w) (by omega))
          (by omega)
      obtain ⟨wS2, rS2, eS2, hrS2, vS2, frS2⟩ :=
        evalMemStmt_hStore
          (addrE := eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvSrK)) (eC 1)))
          (valE := eC 0) (om := omc) (rem := rS1) (by omega) (by decide) (by decide)
          ⟨(dv200 h200), ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩ trivial hltS1
          (by repeat first | exact trivial | constructor) trivial heA2 (emit_eC h0_w) 
            (by dsimp only [hExprCost] at *; omega)
      have hkeep : ∀ x, 32 ≤ x → x ≠ hp0 + 2 * k → x ≠ hp0 + (2 * k + 1) → wS2 x = wc x :=
        fun x hx hne1 hne2 => (frS2 x hx hne2).trans (frS1 x hx hne1)
      refine ⟨wS2, omc, rS2, hMemStmt_seq_eq (by omega) hwc_lt eS1 eS2,
        rem_sub2 hrS1 hrS2 (by dsimp only [hExprCost]; linarith only []),
        hkeep _ (by decide) (by dsimp [dvSrK]; omega) (by dsimp [dvSrK]; omega),
        hkeep _ (by decide) (by dsimp [dvSrKBnd]; omega) (by dsimp [dvSrKBnd]; omega), ?_⟩
      refine ⟨by omega, by rw [Function.update_of_ne (by decide)]; exact
          (hkeep _ (by decide) (by dsimp [dvSrKBnd]; omega) (by
            dsimp [dvSrKBnd]; omega)).trans hb,
        by rw [Function.update_self]; omega,
        by rw [Function.update_of_ne (by decide)]; exact
          (hkeep _ (by decide) (by dsimp [dvAcc2]; omega) (by dsimp [dvAcc2]; omega)).trans ha2,
        fun j hj => ?_, fun x hx hn hdh => ?_⟩
      · have hj' : j ≤ k := by omega
        rcases Nat.lt_or_eq_of_le hj' with hltj | rfl
        · rw [Function.update_of_ne (by dsimp [dvSrK]; omega),
            Function.update_of_ne (by dsimp [dvSrK]; omega)]
          exact ⟨(hkeep _ (by omega) (by omega) (by omega)).trans (hks j hltj).1,
            (hkeep _ (by omega) (by omega) (by omega)).trans (hks j hltj).2⟩
        · rw [Function.update_of_ne (by dsimp [dvSrK]; omega),
            Function.update_of_ne (by dsimp [dvSrK]; omega)]
          refine ⟨(frS2 _ (by omega) (by omega)).trans vS1, ?_⟩
          simpa [Nat.add_assoc] using vS2
      · rw [Function.update_of_ne (fun h => hn (by simp [h]))]
        exact (hkeep x hx (by omega) (by omega)).trans (hfr x hx hn hdh)
  obtain ⟨wf, omf, rf, hevf, hrfT, _, _, _, _, hksf, hfrf⟩ := hloopT
  exact ⟨wf, omf, rf, hevf, hrfT, hksf, hfrf⟩

private lemma seg4_else_off {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {CS nArgsVal k a0Val a1Val a2Val a3Val : ℕ}
    (hk_lt : k < nArgsVal) (hCS_half : 1 + 2 * CS < 2 ^ (w - 1))
    (hnArgsHalf : nArgsVal < 2 ^ (w - 1))
    (hSegk : seg4Off a0Val a1Val a2Val a3Val CS k < 2 ^ w)
    {wc omc : ℕ → ℕ} (hwc_lt : ∀ x, wc x < 2 ^ w)
    (hk : wc dvSrK = k) (hcs' : wc dvSrCS = CS)
    (h0 : wc dvSrA0 = a0Val) (h1 : wc dvSrA1 = a1Val)
    (h2 : wc dvSrA2 = a2Val) (h3 : wc dvSrA3 = a3Val)
    {rc : ℕ} (hrc : 150 * w + 1000 ≤ rc) :
    ∃ (wB1 : ℕ → ℕ) (rB1 : ℕ),
      evalMemStmt w R A u Dc
        (hIfZero (eV dvSrK)
          (hAssign dvTmp2 (eV dvSrA0))
          (hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eV dvSrCS)))
            (hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))
              (hAssign dvTmp2 (eAdd (eV dvSrA3)
                (eSub (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))))
              (hAssign dvTmp2 (eAdd (eV dvSrA2)
                (eSub (eV dvSrK) (eAdd (eC 1) (eV dvSrCS))))))
            (hAssign dvTmp2 (eAdd (eV dvSrA1) (eSub (eV dvSrK) (eC 1))))))
        wc omc rc = some (wB1, omc, rB1) ∧
      rc - (150 * w + 1000) ≤ rB1 ∧
      wB1 dvTmp2 = seg4Off a0Val a1Val a2Val a3Val CS k ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp2 → wB1 x = wc x) := by
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hnW : nArgsVal < 2 ^ w := hHalf_w _ hnArgsHalf
  have hCS_w : CS < 2 ^ (w - 1) := by omega
  have hCS2_w : 1 + 2 * CS < 2 ^ w := hHalf_w _ hCS_half
  have hCS1_w : 1 + CS < 2 ^ w := by omega
  exact
    hIfZero_ex_s (R := R) (A := A) (u := u) (Dc := Dc) (e := eV dvSrK)
      (sThen := hAssign dvTmp2 (eV dvSrA0))
      (sElse := hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eV dvSrCS)))
        (hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))
          (hAssign dvTmp2 (eAdd (eV dvSrA3)
            (eSub (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))))
          (hAssign dvTmp2 (eAdd (eV dvSrA2)
            (eSub (eV dvSrK) (eAdd (eC 1) (eV dvSrCS))))))
        (hAssign dvTmp2 (eAdd (eV dvSrA1) (eSub (eV dvSrK) (eC 1)))))
      (om := omc) (rem := rc) (by omega) (by decide) (dv200 h200)
      hwc_lt trivial (emit_eV hk)
      (P := fun wf rf => rc - (150 * w + 1000) ≤ rf ∧
        wf dvTmp2 = seg4Off a0Val a1Val a2Val a3Val CS k ∧
        (∀ x, 32 ≤ x → x ≠ dvTmp2 → wf x = wc x))
      (by dsimp [hExprCost]; omega)
    (fun hk0 wb1 rb1 hgeb1 hltb1 hrb1 => by
      obtain ⟨wf', rf', ef', hrf', vf', frf'⟩ :=
        evalMemStmt_hAssign (dst := dvTmp2) (e := eV dvSrA0) (om := omc) (rem := rb1)
          (by omega) (by decide) (dv200 h200) hltb1 trivial
          (emit_eV ((hgeb1 _ (by decide)).trans h0))
          (by dsimp [hExprCost] at *; omega)
      have hk0' : k = 0 := by omega
      exact ⟨wf', rf', ef', rem_sub2 hrb1 hrf'
          (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]),
          by simp [hk0', vf'],
        fun x hx hne => (frf' x hx hne).trans (hgeb1 x hx)⟩)
    (fun hk0 wb1 rb1 hgeb1 hltb1 hrb1 => by
      have hk0' : k ≠ 0 := by omega
      have heUlt1 : evalHExpr w R A Dc wb1 (eUlt (eV dvSrK) (eAdd (eC 1) (eV dvSrCS))) =
          some (if k < 1 + CS then 1 else 0) := by
        refine evalHExpr_ult (emit_eV ((hgeb1 _ (by decide)).trans hk)) ?_
        exact evalHExpr_add (evalHExpr_const h1_w)
          (emit_eV ((hgeb1 _ (by decide)).trans hcs')) hCS1_w
      refine hIfZero_ex_s (by omega) (by decide)
        ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩
        hltb1 ⟨trivial, ⟨trivial, trivial⟩⟩ heUlt1 (by dsimp [hExprCost] at *; omega)
        (fun hu1 wb2 rb2 hgeb2 hltb2 hrb2 => ?_) (fun hu1 wb2 rb2 hgeb2 hltb2 hrb2 => ?_)
      · have hge_k : ¬ k < 1 + CS := by split_ifs at hu1 with h; omega
        have heUlt2 : evalHExpr w R A Dc wb2
            (eUlt (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS)))) =
            some (if k < 1 + 2 * CS then 1 else 0) := by
          refine evalHExpr_ult (emit_eV ((hgeb2 _ (by decide)).trans
            ((hgeb1 _ (by decide)).trans hk))) ?_
          exact evalHExpr_add (evalHExpr_const h1_w)
            (evalHExpr_mul (evalHExpr_const h2_w)
              (emit_eV ((hgeb2 _ (by decide)).trans
                ((hgeb1 _ (by decide)).trans hcs')))
              (by omega) hCS_w) hCS2_w
        refine hIfZero_ex_s (by omega) (by decide)
          ⟨(dv200 h200),
            ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩⟩
          hltb2 ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ heUlt2
          (by dsimp [hExprCost] at *; omega)
          (fun hu2 wb3 rb3 hgeb3 hltb3 hrb3 => ?_) (fun hu2 wb3 rb3 hgeb3 hltb3 hrb3 => ?_)
        · have hge_2k : ¬ k < 1 + 2 * CS := by split_ifs at hu2 with h; omega
          have hkeep3 : ∀ x, 32 ≤ x → wb3 x = wc x := fun x hx =>
            ((hgeb3 x hx).trans (hgeb2 x hx)).trans (hgeb1 x hx)
          have heSub : evalHExpr w R A Dc wb3
              (eSub (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS)))) =
              some (k - (1 + 2 * CS)) := by
            refine evalHExpr_sub (emit_eV ((hkeep3 _ (by decide)).trans hk))
              (evalHExpr_add (evalHExpr_const h1_w)
                (evalHExpr_mul (evalHExpr_const h2_w)
                  (emit_eV ((hkeep3 _ (by decide)).trans hcs'))
                  (by omega) hCS_w) hCS2_w)
              (hk_lt.trans hnW) hCS2_w (by omega)
          have heVal : evalHExpr w R A Dc wb3
              (eAdd (eV dvSrA3) (eSub (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))) =
              some (seg4Off a0Val a1Val a2Val a3Val CS k) := by
            have hseg : seg4Off a0Val a1Val a2Val a3Val CS k = a3Val + (k - (1 + 2 * CS))
              := by
              unfold seg4Off; split_ifs <;> omega
            rw [hseg]
            exact evalHExpr_add
              (emit_eV ((hkeep3 _ (by decide)).trans h3)) heSub
              (hseg ▸ hSegk)
          obtain ⟨wf', rf', ef', hrf', vf', frf'⟩ :=
            evalMemStmt_hAssign (dst := dvTmp2)
              (e := eAdd (eV dvSrA3) (eSub (eV dvSrK)
                (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS)))))
              (om := omc) (rem := rb3) (by omega) (by decide)
              ⟨(dv200 h200), ⟨(dv200 h200),
                ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩⟩⟩
              hltb3 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩ heVal
              (by dsimp [hExprCost] at *; omega)
          exact ⟨wf', rf', ef', rem_sub2 (rem_sub3 hrb1 hrb2 hrb3 (le_refl _)) hrf'
            (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]), vf',
            fun x hx hne => (frf' x hx hne).trans (hkeep3 x hx)⟩
        · have hlt_2k : k < 1 + 2 * CS := by split_ifs at hu2 with h <;> omega
          have hkeep3 : ∀ x, 32 ≤ x → wb3 x = wc x := fun x hx =>
            ((hgeb3 x hx).trans (hgeb2 x hx)).trans (hgeb1 x hx)
          have heSub : evalHExpr w R A Dc wb3
              (eSub (eV dvSrK) (eAdd (eC 1) (eV dvSrCS))) = some (k - (1 + CS)) := by
            refine evalHExpr_sub (emit_eV ((hkeep3 _ (by decide)).trans hk))
              (evalHExpr_add (evalHExpr_const h1_w)
                (emit_eV ((hkeep3 _ (by decide)).trans hcs')) hCS1_w)
              (hk_lt.trans hnW) hCS1_w (by omega)
          have heVal : evalHExpr w R A Dc wb3
              (eAdd (eV dvSrA2) (eSub (eV dvSrK) (eAdd (eC 1) (eV dvSrCS)))) =
              some (seg4Off a0Val a1Val a2Val a3Val CS k) := by
            have hseg : seg4Off a0Val a1Val a2Val a3Val CS k = a2Val + (k - (1 + CS)) := by
              unfold seg4Off; split_ifs <;> omega
            rw [hseg]
            exact evalHExpr_add
              (emit_eV ((hkeep3 _ (by decide)).trans h2)) heSub
              (hseg ▸ hSegk)
          obtain ⟨wf', rf', ef', hrf', vf', frf'⟩ :=
            evalMemStmt_hAssign (dst := dvTmp2)
              (e := eAdd (eV dvSrA2) (eSub (eV dvSrK) (eAdd (eC 1) (eV dvSrCS))))
              (om := omc) (rem := rb3) (by omega) (by decide)
              ⟨(dv200 h200), ⟨(dv200 h200),
                ⟨trivial, (dv200 h200)⟩⟩⟩
              hltb3 ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ heVal
              (by dsimp [hExprCost] at *; omega)
          exact ⟨wf', rf', ef', rem_sub2 (rem_sub3 hrb1 hrb2 hrb3 (le_refl _)) hrf'
            (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]), vf',
            fun x hx hne => (frf' x hx hne).trans (hkeep3 x hx)⟩
      · have hlt_k : k < 1 + CS := by split_ifs at hu1 with h <;> omega
        have hkeep2 : ∀ x, 32 ≤ x → wb2 x = wc x := fun x hx =>
          (hgeb2 x hx).trans (hgeb1 x hx)
        have heSub : evalHExpr w R A Dc wb2 (eSub (eV dvSrK) (eC 1)) = some (k - 1) := by
          refine evalHExpr_sub (emit_eV ((hkeep2 _ (by decide)).trans hk))
            (evalHExpr_const h1_w) (hk_lt.trans hnW)
            h1_w (by omega)
        have heVal : evalHExpr w R A Dc wb2 (eAdd (eV dvSrA1) (eSub (eV dvSrK) (eC 1))) =
            some (seg4Off a0Val a1Val a2Val a3Val CS k) := by
          have hseg : seg4Off a0Val a1Val a2Val a3Val CS k = a1Val + (k - 1) := by
            unfold seg4Off; split_ifs <;> omega
          rw [hseg]
          exact evalHExpr_add
            (emit_eV ((hkeep2 _ (by decide)).trans h1)) heSub
            (hseg ▸ hSegk)
        obtain ⟨wf', rf', ef', hrf', vf', frf'⟩ :=
          evalMemStmt_hAssign (dst := dvTmp2)
            (e := eAdd (eV dvSrA1) (eSub (eV dvSrK) (eC 1)))
            (om := omc) (rem := rb2) (by omega) (by decide)
            ⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩
            hltb2 ⟨trivial, ⟨trivial, trivial⟩⟩ heVal (by dsimp [hExprCost] at *; omega)
        exact ⟨wf', rf', ef', rem_sub3 hrb1 hrb2 hrf'
          (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]), vf',
          fun x hx hne => (frf' x hx hne).trans (hkeep2 x hx)⟩)

private lemma seg4_else_loop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {CS nArgsVal hp0 a0Val a1Val a2Val a3Val s0V s3V : ℕ}
    (hCS_half : 1 + 2 * CS < 2 ^ (w - 1)) (hnArgsHalf : nArgsVal < 2 ^ (w - 1))
    (hHp200 : 200 ≤ hp0) (hHpW : hp0 + 2 * nArgsVal < 2 ^ w)
    (hSeg4W : ∀ k < nArgsVal, seg4Off a0Val a1Val a2Val a3Val CS k < 2 ^ w)
    {w1f om : ℕ → ℕ} (hlt1f : ∀ a, w1f a < 2 ^ w)
    (h1f_cs : w1f dvSrCS = CS) (h1f_na : w1f dvSrNArgs = nArgsVal) (h1f_a2 : w1f dvAcc2 = hp0)
    (h1f_a0 : w1f dvSrA0 = a0Val) (h1f_a1 : w1f dvSrA1 = a1Val)
    (h1f_a2v : w1f dvSrA2 = a2Val) (h1f_a3 : w1f dvSrA3 = a3Val)
    (v1f_s0 : w1f dvSrS0 = s0V) (v1f_s3 : w1f dvSrS3 = s3V)
    {r1f : ℕ} (hrem_e : 18 + 24 + (24 + 24) + (nArgsVal * (600 * w + 2500) + 36) ≤ r1f) :
    ∃ (wf omf : ℕ → ℕ) (rf : ℕ),
      evalMemStmt w R A u Dc (hForRange dvSrK dvSrKBnd (eC 0) (eV dvSrNArgs)
        (mSeqList
          [ hIfZero (eV dvSrK)
              (hAssign dvTmp2 (eV dvSrA0))
              (hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eV dvSrCS)))
                (hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))
                  (hAssign dvTmp2 (eAdd (eV dvSrA3)
                    (eSub (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))))
                  (hAssign dvTmp2 (eAdd (eV dvSrA2)
                    (eSub (eV dvSrK) (eAdd (eC 1) (eV dvSrCS))))))
                (hAssign dvTmp2 (eAdd (eV dvSrA1) (eSub (eV dvSrK) (eC 1))))),
            hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))
              (hAssign dvTmp3 (eV dvSrS3)) (hAssign dvTmp3 (eV dvSrS0)),
            hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvSrK))) (eV dvTmp2),
            hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvSrK)) (eC 1))) (eV dvTmp3) ]))
        w1f om r1f = some (wf, omf, rf) ∧
      r1f - (18 + 24 + (24 + 24) + ((nArgsVal - 0) * (450 * w + 2200 + 174) + 36)) ≤ rf ∧
      (∀ k, k < nArgsVal - 0 →
        wf (hp0 + 2 * k) = seg4Off a0Val a1Val a2Val a3Val CS k ∧
        wf (hp0 + 2 * k + 1) = (if k < 1 + 2 * CS then s0V else s3V)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvSrK, dvSrKBnd, dvTmp2, dvTmp3] →
        (x < hp0 ∨ hp0 + 2 * nArgsVal ≤ x) → wf x = w1f x) := by
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hnW : nArgsVal < 2 ^ w := hHalf_w _ hnArgsHalf
  let InvE : ℕ → (ℕ → ℕ) → Prop := fun n wc =>
    n ≤ nArgsVal ∧ wc dvSrKBnd = nArgsVal ∧ wc dvSrK = nArgsVal - n ∧ wc dvAcc2 = hp0 ∧
    wc dvSrCS = CS ∧ wc dvSrA0 = a0Val ∧ wc dvSrA1 = a1Val ∧ wc dvSrA2 = a2Val ∧
    wc dvSrA3 = a3Val ∧ wc dvSrS0 = s0V ∧ wc dvSrS3 = s3V ∧
    (∀ k, k < nArgsVal - n →
      wc (hp0 + 2 * k) = seg4Off a0Val a1Val a2Val a3Val CS k ∧
      wc (hp0 + 2 * k + 1) = (if k < 1 + 2 * CS then s0V else s3V)) ∧
    (∀ x, 32 ≤ x → x ∉ [dvSrK, dvSrKBnd, dvTmp2, dvTmp3] →
      (x < hp0 ∨ hp0 + 2 * nArgsVal ≤ x) → wc x = w1f x)
  have hmulE : (nArgsVal - 0) * (450 * w + 2200 + 174) ≤ nArgsVal * (600 * w + 2500) := by
    simpa using Nat.mul_le_mul_left nArgsVal (by omega : 450 * w + 2200 + 174 ≤ 600 * w + 2500)
  suffices h : ∃ wf omf rf,
      evalMemStmt w R A u Dc (hForRange dvSrK dvSrKBnd (eC 0) (eV dvSrNArgs)
        (mSeqList
          [ hIfZero (eV dvSrK)
              (hAssign dvTmp2 (eV dvSrA0))
              (hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eV dvSrCS)))
                (hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))
                  (hAssign dvTmp2 (eAdd (eV dvSrA3)
                    (eSub (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))))
                  (hAssign dvTmp2 (eAdd (eV dvSrA2)
                    (eSub (eV dvSrK) (eAdd (eC 1) (eV dvSrCS))))))
                (hAssign dvTmp2 (eAdd (eV dvSrA1) (eSub (eV dvSrK) (eC 1))))),
            hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))
              (hAssign dvTmp3 (eV dvSrS3)) (hAssign dvTmp3 (eV dvSrS0)),
            hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvSrK))) (eV dvTmp2),
            hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvSrK)) (eC 1))) (eV dvTmp3) ]))
        w1f om r1f = some (wf, omf, rf) ∧
      r1f - ((hExprCost w (eC 0) + 24) + (hExprCost w (eV dvSrNArgs) + 24) +
        ((nArgsVal - 0) * (450 * w + 2200 + 174) + 36)) ≤ rf ∧ InvE 0 wf by
    obtain ⟨wf, omf, rf, hevf, hrfE, _, _, _, _, _, _, _, _, _, _, _, hksf, hfrf⟩ := h
    exact ⟨wf, omf, rf, hevf, by dsimp only [hExprCost] at hrfE; exact hrfE, hksf, hfrf⟩
  let bodyE := mSeqList
    [ hIfZero (eV dvSrK)
        (hAssign dvTmp2 (eV dvSrA0))
        (hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eV dvSrCS)))
          (hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))
            (hAssign dvTmp2 (eAdd (eV dvSrA3)
              (eSub (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))))
            (hAssign dvTmp2 (eAdd (eV dvSrA2)
              (eSub (eV dvSrK) (eAdd (eC 1) (eV dvSrCS))))))
          (hAssign dvTmp2 (eAdd (eV dvSrA1) (eSub (eV dvSrK) (eC 1))))),
      hIfZero (eUlt (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))
        (hAssign dvTmp3 (eV dvSrS3)) (hAssign dvTmp3 (eV dvSrS0)),
      hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvSrK))) (eV dvTmp2),
      hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvSrK)) (eC 1))) (eV dvTmp3) ]
  refine evalMemStmt_hForRange_run (by omega) dvSrK dvSrKBnd (dv200 h200)
    (dv200 h200) (by decide) (eC 0) (eV dvSrNArgs) bodyE (450 * w + 2200)
    (by decide) (by decide) trivial (dv200 h200)
    w1f om r1f 0 nArgsVal hlt1f trivial (emit_eC h0_w)
    (fun wm' hge => ⟨trivial, emit_eV ((hge dvSrNArgs (by decide) (by decide)).trans
          h1f_na)⟩)
    (Nat.zero_le _) hnW InvE ?_ ?_ ?_ ?_
    (by dsimp only [hExprCost]; linarith only [hrem_e, hmulE])
  · intro n x1 x2 heq ⟨hle, hb, hk, ha2, hcs', h0, h1, h2, h3, hs0, hs3, hks, hfr⟩
    exact ⟨hle, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hk,
      (heq _ (by decide)).symm.trans ha2, (heq _ (by decide)).symm.trans hcs',
      (heq _ (by decide)).symm.trans h0, (heq _ (by decide)).symm.trans h1,
      (heq _ (by decide)).symm.trans h2, (heq _ (by decide)).symm.trans h3,
      (heq _ (by decide)).symm.trans hs0, (heq _ (by decide)).symm.trans hs3,
      fun k hk' => ⟨(heq _ (by omega)).symm.trans (hks k hk').1,
        (heq _ (by omega)).symm.trans (hks k hk').2⟩,
      fun x hx hn hdh => (heq x hx).symm.trans (hfr x hx hn hdh)⟩
  · intro w2 hup
    exact ⟨by omega, by rw [hup _ (by decide), Function.update_self],
      by rw [hup _ (by decide), Function.update_of_ne (by decide),
        Function.update_self]; omega,
      by rw [hup _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by
         decide),
        h1f_a2],
      by rw [hup _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by
         decide),
        h1f_cs],
      by rw [hup _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by
         decide),
        h1f_a0],
      by rw [hup _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by
         decide),
        h1f_a1],
      by rw [hup _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by
         decide),
        h1f_a2v],
      by rw [hup _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by
         decide),
        h1f_a3],
      by rw [hup _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by
         decide),
        v1f_s0],
      by rw [hup _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by
         decide),
        v1f_s3],
      fun k hk => by omega,
      fun x hx hn hdh => by
        rw [hup x hx, Function.update_of_ne (fun h => hn (by simp [h])),
          Function.update_of_ne (fun h => hn (by simp [h]))]⟩
  · intro n wc ⟨hle, hb, hk, _⟩
    exact ⟨hb, hk, fun hn => by omega⟩
  · intro n wc omc rc hn ⟨hle, hb, hk, ha2, hcs', h0, h1, h2, h3, hs0, hs3, hks, hfr⟩
      hwc_lt hrc
    let k := nArgsVal - n
    have hk_lt : k < nArgsVal := by omega
    have hk_half : k < 2 ^ (w - 1) := lt_trans hk_lt hnArgsHalf
    have hCS_w : CS < 2 ^ (w - 1) := by omega
    have hSegk : seg4Off a0Val a1Val a2Val a3Val CS k < 2 ^ w := hSeg4W k hk_lt
    have hCS2_w : 1 + 2 * CS < 2 ^ w := hHalf_w _ hCS_half
    have hCS1_w : 1 + CS < 2 ^ w := by omega
    obtain ⟨wB1, rB1, eB1, hrB1, vB1, frB1⟩ :=
      seg4_else_off (R := R) (A := A) (u := u) (Dc := Dc) hw h200 hk_lt hCS_half hnArgsHalf hSegk
        (omc := omc) hwc_lt hk hcs' h0 h1 h2 h3 (rc := rc) (by omega)
    have hltB1 := (evalMemStmt_props w R A u Dc
      (by omega) rc _ wc omc wB1 omc rB1 eB1 hwc_lt).2
    have hB1_k : wB1 dvSrK = k :=
      (frB1 _ (by decide) (by decide)).trans hk
    have hB1_cs : wB1 dvSrCS = CS :=
      (frB1 _ (by decide) (by decide)).trans hcs'
    have heUlt3 : evalHExpr w R A Dc wB1
        (eUlt (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS)))) =
        some (if k < 1 + 2 * CS then 1 else 0) :=
      evalHExpr_ult (emit_eV hB1_k)
        (evalHExpr_add (evalHExpr_const h1_w)
          (evalHExpr_mul (evalHExpr_const h2_w) (emit_eV hB1_cs)
            (by omega) hCS_w) hCS2_w)
    obtain ⟨wB2, rB2, eB2, hrB2, vB2, frB2⟩ :=
      hIfZero_ex_s (R := R) (A := A) (u := u) (Dc := Dc)
        (e := eUlt (eV dvSrK) (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))))
        (om := omc) (rem := rB1) (by omega) (by decide)
        ⟨(dv200 h200),
          ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩⟩
        hltB1 ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ heUlt3
        (P := fun wf rf => rB1 - (100 * w + 400) ≤ rf ∧
          wf dvTmp3 = (if k < 1 + 2 * CS then s0V else s3V) ∧
          (∀ x, 32 ≤ x → x ≠ dvTmp3 → wf x = wB1 x))
        (by dsimp [hExprCost] at *; omega)
      (fun hu3 wb1 rb1 hgeb1 hltb1 hrb1 => by
        have hge_2k : ¬ k < 1 + 2 * CS := by split_ifs at hu3 with h; omega
        obtain ⟨wf', rf', ef', hrf', vf', frf'⟩ :=
          evalMemStmt_hAssign (dst := dvTmp3) (e := eV dvSrS3) (om := omc) (rem := rb1)
            (by omega) (by decide) (dv200 h200) hltb1 trivial
            (emit_eV ((hgeb1 _ (by decide)).trans
              ((frB1 _ (by decide) (by decide)).trans hs3))) 
              (rem_step_ok hrc (rem_sub2 hrB1 hrb1 (le_refl _))
                (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]))
        exact ⟨wf', rf', ef', rem_sub2 hrb1 hrf'
          (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]),
          by simp [hge_2k, vf'],
          fun x hx hne => (frf' x hx hne).trans (hgeb1 x hx)⟩)
      (fun hu3 wb1 rb1 hgeb1 hltb1 hrb1 => by
        have hlt_2k : k < 1 + 2 * CS := by split_ifs at hu3 with h <;> omega
        obtain ⟨wf', rf', ef', hrf', vf', frf'⟩ :=
          evalMemStmt_hAssign (dst := dvTmp3) (e := eV dvSrS0) (om := omc) (rem := rb1)
            (by omega) (by decide) (dv200 h200) hltb1 trivial
            (emit_eV ((hgeb1 _ (by decide)).trans
              ((frB1 _ (by decide) (by decide)).trans hs0))) 
              (rem_step_ok hrc (rem_sub2 hrB1 hrb1 (le_refl _))
                (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]))
        exact ⟨wf', rf', ef', rem_sub2 hrb1 hrf'
          (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]),
          by simp [hlt_2k, vf'],
          fun x hx hne => (frf' x hx hne).trans (hgeb1 x hx)⟩)
    have hltB2 :=
      (evalMemStmt_props w R A u Dc (by omega) rB1 _ wB1 omc wB2 omc rB2 eB2 hltB1).2
    have hkeepB : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3] → wB2 x = wc x := fun x hx hn =>
      (frB2 x hx (fun h => hn (by simp [h]))).trans (frB1 x hx (fun h => hn (by simp [h])))
    have hB2_a2 : wB2 dvAcc2 = hp0 :=
      (hkeepB _ (by decide) (by decide)).trans ha2
    have hB2_k : wB2 dvSrK = k :=
      (hkeepB _ (by decide) (by decide)).trans hk
    have hB2_t2 : wB2 dvTmp2 = seg4Off a0Val a1Val a2Val a3Val CS k :=
      (frB2 _ (by decide) (by decide)).trans vB1
    have heA1 : evalHExpr w R A Dc wB2 (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvSrK))) =
        some (hp0 + 2 * k) :=
      evalHExpr_add (emit_eV hB2_a2)
        (evalHExpr_mul (evalHExpr_const h2_w) (emit_eV hB2_k)
          (by omega) hk_half) (by omega)
    obtain ⟨wS1, rS1, eS1, hrS1, vS1, frS1⟩ :=
      evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eMul (eC 2) (eV dvSrK)))
        (valE := eV dvTmp2) (om := omc) (rem := rB2) (by omega) (by decide) (by decide)
        ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩ (dv200 h200) hltB2
        (by repeat first | exact trivial | constructor) trivial heA1 (emit_eV hB2_t2)
          (by dsimp [hExprCost] at *; omega)
    have hltS1 :=
      (evalMemStmt_props w R A u Dc (by omega) rB2 _ wB2 omc wS1 omc rS1 eS1 hltB2).2
    have hS1_a2 : wS1 dvAcc2 = hp0 :=
      (frS1 dvAcc2 (by decide) (by dsimp [dvAcc2]; omega)).trans hB2_a2
    have hS1_k : wS1 dvSrK = k :=
      (frS1 dvSrK (by decide) (by dsimp [dvSrK]; omega)).trans hB2_k
    have hS1_t3 : wS1 dvTmp3 = (if k < 1 + 2 * CS then s0V else s3V) :=
      (frS1 dvTmp3 (by decide) (by dsimp [dvTmp3]; omega)).trans vB2
    have heA2 : evalHExpr w R A Dc wS1
        (eAdd (eV dvAcc2)
          (eAdd (eMul (eC 2) (eV dvSrK)) (eC 1))) = some (hp0 + (2 * k + 1)) :=
      evalHExpr_add (emit_eV hS1_a2)
        (evalHExpr_add (evalHExpr_mul (evalHExpr_const h2_w) (emit_eV hS1_k)
          (by omega) hk_half) (evalHExpr_const h1_w) (by omega))
        (by omega)
    obtain ⟨wS2, rS2, eS2, hrS2, vS2, frS2⟩ :=
      evalMemStmt_hStore
        (addrE := eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvSrK)) (eC 1)))
        (valE := eV dvTmp3) (om := omc) (rem := rS1) (by omega) (by decide) (by decide)
        ⟨(dv200 h200), ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩ (dv200 h200) hltS1
        (by repeat first | exact trivial | constructor) trivial heA2 (emit_eV hS1_t3)
          (rem_step_ok hrc (rem_sub3 hrB1 hrB2 hrS1 (le_refl _))
            (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]))
    have hkeepAll : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3] → x ≠ hp0 + 2 * k →
        x ≠ hp0 + (2 * k + 1) → wS2 x = wc x := fun x hx hn h1' h2' =>
      ((frS2 x hx h2').trans (frS1 x hx h1')).trans (hkeepB x hx hn)
    have hhev := hMemStmt_seq_eq (by omega) hwc_lt eB1
      (hMemStmt_seq_eq (by omega) hltB1 eB2 (hMemStmt_seq_eq (by omega) hltB2 eS1 eS2))
    refine ⟨wS2, omc, rS2, hhev, rem_sub2 (rem_sub3 hrB1 hrB2 hrS1 (le_refl _)) hrS2
      (by dsimp only [hExprCost]; linarith only [Nat.zero_le w]),
      hkeepAll _ (by decide) (by decide)
        (by dsimp [dvSrK]; omega) (by dsimp [dvSrK]; omega),
      hkeepAll _ (by decide) (by decide)
        (by dsimp [dvSrKBnd]; omega) (by dsimp [dvSrKBnd]; omega), ?_⟩
    refine ⟨by omega, by rw [Function.update_of_ne (by decide)]; exact
        (hkeepAll _ (by decide) (by decide)
          (by dsimp [dvSrKBnd]; omega) (by dsimp [dvSrKBnd]; omega)).trans hb,
      by rw [Function.update_self]; omega,
      by rw [Function.update_of_ne (by decide)]; exact
        (hkeepAll _ (by decide) (by decide)
          (by dsimp [dvAcc2]; omega) (by dsimp [dvAcc2]; omega)).trans ha2,
      by rw [Function.update_of_ne (by decide)]; exact
        (hkeepAll _ (by decide) (by decide)
          (by dsimp [dvSrCS]; omega) (by dsimp [dvSrCS]; omega)).trans hcs',
      by rw [Function.update_of_ne (by decide)]; exact
        (hkeepAll _ (by decide) (by decide)
          (by dsimp [dvSrA0]; omega) (by dsimp [dvSrA0]; omega)).trans h0,
      by rw [Function.update_of_ne (by decide)]; exact
        (hkeepAll _ (by decide) (by decide)
          (by dsimp [dvSrA1]; omega) (by dsimp [dvSrA1]; omega)).trans h1,
      by rw [Function.update_of_ne (by decide)]; exact
        (hkeepAll _ (by decide) (by decide)
          (by dsimp [dvSrA2]; omega) (by dsimp [dvSrA2]; omega)).trans h2,
      by rw [Function.update_of_ne (by decide)]; exact
        (hkeepAll _ (by decide) (by decide)
          (by dsimp [dvSrA3]; omega) (by dsimp [dvSrA3]; omega)).trans h3,
      by rw [Function.update_of_ne (by decide)]; exact
        (hkeepAll _ (by decide) (by decide)
          (by dsimp [dvSrS0]; omega) (by dsimp [dvSrS0]; omega)).trans hs0,
      by rw [Function.update_of_ne (by decide)]; exact
        (hkeepAll _ (by decide) (by decide)
          (by dsimp [dvSrS3]; omega) (by dsimp [dvSrS3]; omega)).trans hs3,
      fun j hj => ?_, fun x hx hn hdh => ?_⟩
    · have hj' : j ≤ k := by omega
      rcases Nat.lt_or_eq_of_le hj' with hltj | rfl
      · rw [Function.update_of_ne (by dsimp [dvSrK]; omega),
          Function.update_of_ne (by dsimp [dvSrK]; omega)]
        exact ⟨(hkeepAll _ (by omega) (not_mem_of_200 (by decide) (by omega))
            (by omega) (by omega)).trans (hks j hltj).1,
          (hkeepAll _ (by omega) (not_mem_of_200 (by decide) (by omega))
            (by omega) (by omega)).trans (hks j hltj).2⟩
      · rw [Function.update_of_ne (by dsimp [dvSrK]; omega),
          Function.update_of_ne (by dsimp [dvSrK]; omega)]
        refine ⟨(frS2 _ (by omega) (by omega)).trans vS1, ?_⟩
        simpa [Nat.add_assoc] using vS2
    · rw [Function.update_of_ne (fun h => hn (by simp [h]))]
      exact (hkeepAll x hx (fun h => hn (by simp [h])) (by omega) (by omega)).trans
        (hfr x hx hn hdh)

private lemma seg4_else_setup {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {a0E a1E a2E a3E s0E s3E : HExpr}
    {opsPtr opsLen countVal a0Val a1Val a2Val a3Val s0Val s3Val : ℕ}
    {wm w1a om : ℕ → ℕ} (hlt1 : ∀ a, w1a a < 2 ^ w) (h1a_t : w1a dvTmp1 = countVal)
    (hstep0 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvSrA0, dvSrA1, dvSrA2,
      dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → w1a x = wm x)
    (ha0D : a0E.depth ≤ 32) (ha1D : a1E.depth ≤ 32) (ha2D : a2E.depth ≤ 32)
    (ha3D : a3E.depth ≤ 32) (hs0D : s0E.depth ≤ 32) (hs3D : s3E.depth ≤ 32)
    (ha0V : a0E.VarsIn 32 (2 ^ w)) (ha1V : a1E.VarsIn 32 (2 ^ w))
    (ha2V : a2E.VarsIn 32 (2 ^ w)) (ha3V : a3E.VarsIn 32 (2 ^ w))
    (hs0V : s0E.VarsIn 32 (2 ^ w)) (hs3V : s3E.VarsIn 32 (2 ^ w))
    (ha0e : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2,
      dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      a0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' a0E = some a0Val)
    (ha1e : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2,
      dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      a1E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' a1E = some a1Val)
    (ha2e : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2,
      dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      a2E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' a2E = some a2Val)
    (ha3e : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2,
      dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      a3E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' a3E = some a3Val)
    (hs0e : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2,
      dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      s0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s0E = some s0Val)
    (hs3e : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2,
      dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      s3E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s3E = some s3Val)
    {r1a : ℕ} (hrem_s : hExprCost w a0E + hExprCost w a1E + hExprCost w a2E + hExprCost w a3E +
      hExprCost w s0E + hExprCost w s3E + 500 ≤ r1a) :
    let s0V := if countVal ≤ 1 then 0 else s0Val
    let s3V := if countVal ≤ 1 then 0 else s3Val
    ∃ (w1f : ℕ → ℕ) (r1f : ℕ),
      (∀ (sTail : MemStmt) (wF : ℕ → ℕ) (rF : ℕ),
        evalMemStmt w R A u Dc sTail w1f om r1f = some (wF, om, rF) →
        evalMemStmt w R A u Dc
          (mSeqList
            [ hAssign dvSrA0 a0E, hAssign dvSrA1 a1E, hAssign dvSrA2 a2E, hAssign dvSrA3 a3E,
              hIfZero (eUlt (eC 1) (eV dvTmp1))
                (mSeqList [hAssign dvSrS0 (eC 0), hAssign dvSrS3 (eC 0)])
                (mSeqList [hAssign dvSrS0 s0E, hAssign dvSrS3 s3E]),
              sTail ])
          w1a om r1a = some (wF, om, rF)) ∧
      r1a - (hExprCost w a0E + hExprCost w a1E + hExprCost w a2E + hExprCost w a3E +
        hExprCost w s0E + hExprCost w s3E + 500) ≤ r1f ∧
      (∀ a, w1f a < 2 ^ w) ∧ w1f dvSrA0 = a0Val ∧ w1f dvSrA1 = a1Val ∧
      w1f dvSrA2 = a2Val ∧ w1f dvSrA3 = a3Val ∧ w1f dvSrS0 = s0V ∧ w1f dvSrS3 = s3V ∧
      (∀ x, 32 ≤ x → x ∉ [dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3] →
        w1f x = w1a x) := by
  intro s0V s3V
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have ha0 := ha0e w1a hstep0
  obtain ⟨w1b, r1b, e1b, hrb, v1b, fr1b⟩ :=
    evalMemStmt_hAssign (dst := dvSrA0) (e := a0E) (om := om) (rem := r1a)
      (by omega) ha0D ha0V hlt1 ha0.1 ha0.2
      (by omega)
  have hlt1b := (evalMemStmt_props w R A u Dc (by omega) r1a _ w1a om w1b om r1b e1b hlt1).2
  have hstep1 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvSrA0, dvSrA1, dvSrA2,
      dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → w1b x = wm x :=
    fun x hx hn hdo => (fr1b x hx (fun h => hn (by simp [h]))).trans (hstep0 x hx hn hdo)
  have ha1 := ha1e w1b hstep1
  obtain ⟨w1c, r1c, e1c, hrc, v1c, fr1c⟩ :=
    evalMemStmt_hAssign (dst := dvSrA1) (e := a1E) (om := om) (rem := r1b)
      (by omega) ha1D ha1V hlt1b ha1.1 ha1.2
      (by omega)
  have hlt1c := (evalMemStmt_props w R A u Dc (by omega) r1b _ w1b om w1c om r1c e1c hlt1b).2
  have hstep2 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvSrA0, dvSrA1, dvSrA2,
      dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → w1c x = wm x :=
    fun x hx hn hdo => (fr1c x hx (fun h => hn (by simp [h]))).trans (hstep1 x hx hn hdo)
  have ha2 := ha2e w1c hstep2
  obtain ⟨w1d, r1d, e1d, hrd, v1d, fr1d⟩ :=
    evalMemStmt_hAssign (dst := dvSrA2) (e := a2E) (om := om) (rem := r1c)
      (by omega) ha2D ha2V hlt1c ha2.1 ha2.2
      (by omega)
  have hlt1d := (evalMemStmt_props w R A u Dc (by omega) r1c _ w1c om w1d om r1d e1d hlt1c).2
  have hstep3 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvSrA0, dvSrA1, dvSrA2,
      dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → w1d x = wm x :=
    fun x hx hn hdo => (fr1d x hx (fun h => hn (by simp [h]))).trans (hstep2 x hx hn hdo)
  have ha3 := ha3e w1d hstep3
  obtain ⟨w1e, r1e, e1e, hre, v1e, fr1e⟩ :=
    evalMemStmt_hAssign (dst := dvSrA3) (e := a3E) (om := om) (rem := r1d)
      (by omega) ha3D ha3V hlt1d ha3.1 ha3.2
      (by omega)
  have hlt1e := (evalMemStmt_props w R A u Dc (by omega) r1d _ w1d om w1e om r1e e1e hlt1d).2
  have hstep4 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvSrA0, dvSrA1, dvSrA2,
      dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → w1e x = wm x :=
    fun x hx hn hdo => (fr1e x hx (fun h => hn (by simp [h]))).trans (hstep3 x hx hn hdo)
  have hm1e_t : w1e dvTmp1 = countVal :=
    (fr1e _ (by decide) (by decide)).trans
      ((fr1d _ (by decide) (by decide)).trans
        ((fr1c _ (by decide) (by decide)).trans
          ((fr1b _ (by decide) (by decide)).trans
            (h1a_t))))
  have heUlt : evalHExpr w R A Dc w1e (eUlt (eC 1) (eV dvTmp1)) =
      some (if 1 < countVal then 1 else 0) :=
    evalHExpr_ult (evalHExpr_const h1_w) (emit_eV hm1e_t)
  obtain ⟨w1f, r1f, e1f, hr1f, v1f_s0, v1f_s3, fr1f⟩ :=
    hIfZero_ex_s (R := R) (A := A) (u := u) (Dc := Dc)
      (e := eUlt (eC 1) (eV dvTmp1)) (om := om) (rem := r1e)
      (by omega) (by decide) ⟨trivial, (dv200 h200)⟩
      hlt1e ⟨trivial, trivial⟩ heUlt
      (P := fun wf rf =>
        r1e - (hExprCost w s0E + hExprCost w s3E + 250) ≤ rf ∧
        wf dvSrS0 = s0V ∧ wf dvSrS3 = s3V ∧
        (∀ x, 32 ≤ x → x ∉ [dvSrS0, dvSrS3] → wf x = w1e x))
      (by dsimp only [hExprCost] at *; omega)
    (fun hu0 w2a r2a hge2 hlt2 hr2a => by
      obtain ⟨w2b, r2b, e2b, hr2b, v2b, fr2b⟩ :=
        evalMemStmt_hAssign (dst := dvSrS0) (e := eC 0) (om := om) (rem := r2a)
          (by omega) (by decide) trivial hlt2 trivial (emit_eC h0_w) 
                (by dsimp only [hExprCost] at *; omega)
      have hlt2b := (evalMemStmt_props w R A u Dc (by omega) r2a _ w2a om w2b om r2b e2b hlt2).2
      obtain ⟨w2c, r2c, e2c, hr2c, v2c, fr2c⟩ :=
        evalMemStmt_hAssign (dst := dvSrS3) (e := eC 0) (om := om) (rem := r2b)
          (by omega) (by decide) trivial hlt2b trivial (emit_eC h0_w) 
                (by dsimp only [hExprCost] at *; omega)
      have hcLe : countVal ≤ 1 := by split_ifs at hu0 with h; omega
      exact ⟨w2c, r2c, hMemStmt_seq_eq (by omega) hlt2 e2b e2c,
        by dsimp [hExprCost] at *; omega,
        by simp [s0V, hcLe, (fr2c _ (by decide) (by decide)).trans v2b],
        by simp [s3V, hcLe, v2c],
        fun x hx hn => ((fr2c x hx (fun h => hn (by simp [h]))).trans
          (fr2b x hx (fun h => hn (by simp [h])))).trans (hge2 x hx)⟩)
    (fun hu0 w2a r2a hge2 hlt2 hr2a => by
      have hs0 := hs0e w2a fun x hx hn hdo => (hge2 x hx).trans (hstep4 x hx hn hdo)
      obtain ⟨w2b, r2b, e2b, hr2b, v2b, fr2b⟩ :=
        evalMemStmt_hAssign (dst := dvSrS0) (e := s0E) (om := om) (rem := r2a)
          (by omega) hs0D hs0V
        hlt2 hs0.1 hs0.2 (by dsimp [hExprCost] at *; omega)
      have hlt2b := (evalMemStmt_props w R A u Dc (by omega) r2a _ w2a om w2b om r2b e2b hlt2).2
      have hs3 := hs3e w2b fun x hx hn hdo =>
        (fr2b x hx (fun h => hn (by simp [h]))).trans ((hge2 x hx).trans (hstep4 x hx hn hdo))
      obtain ⟨w2c, r2c, e2c, hr2c, v2c, fr2c⟩ :=
        evalMemStmt_hAssign (dst := dvSrS3) (e := s3E) (om := om) (rem := r2b)
          (by omega) hs3D hs3V
        hlt2b hs3.1 hs3.2 (by dsimp [hExprCost] at *; omega)
      have hcGt : ¬ countVal ≤ 1 := by split_ifs at hu0 with h <;> omega
      exact ⟨w2c, r2c, hMemStmt_seq_eq (by omega) hlt2 e2b e2c,
        by dsimp [hExprCost] at *; omega,
        by simp [s0V, hcGt, (fr2c _ (by decide) (by decide)).trans v2b],
        by simp [s3V, hcGt, v2c],
        fun x hx hn => ((fr2c x hx (fun h => hn (by simp [h]))).trans
          (fr2b x hx (fun h => hn (by simp [h])))).trans (hge2 x hx)⟩)
  have hlt1f := (evalMemStmt_props w R A u Dc (by omega) r1e _ w1e om w1f om r1f e1f hlt1e).2
  have hkeep1f : ∀ x, 32 ≤ x → x ∉ [dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3] →
      w1f x = w1a x := fun x hx hn =>
    ((fr1f x hx (fun h => hn (by simp [h]))).trans
      ((fr1e x hx (fun h => hn (by simp [h]))).trans
        ((fr1d x hx (fun h => hn (by simp [h]))).trans
          ((fr1c x hx (fun h => hn (by simp [h]))).trans
            (fr1b x hx (fun h => hn (by simp [h])))))))
  have h1f_a0 : w1f dvSrA0 = a0Val :=
    (fr1f _ (by decide) (by decide)).trans
      ((fr1e _ (by decide) (by decide)).trans
        ((fr1d _ (by decide) (by decide)).trans
          ((fr1c _ (by decide) (by decide)).trans v1b)))
  have h1f_a1 : w1f dvSrA1 = a1Val :=
    (fr1f _ (by decide) (by decide)).trans
      ((fr1e _ (by decide) (by decide)).trans
        ((fr1d _ (by decide) (by decide)).trans v1c))
  have h1f_a2v : w1f dvSrA2 = a2Val :=
    (fr1f _ (by decide) (by decide)).trans
      ((fr1e _ (by decide) (by decide)).trans v1d)
  have h1f_a3 : w1f dvSrA3 = a3Val :=
    (fr1f _ (by decide) (by decide)).trans v1e
  refine ⟨w1f, r1f, fun sTail wF rF hs =>
    hMemStmt_seq_eq (by omega) hlt1 e1b (hMemStmt_seq_eq (by omega) hlt1b e1c
      (hMemStmt_seq_eq (by omega) hlt1c e1d (hMemStmt_seq_eq (by omega) hlt1d e1e
        (hMemStmt_seq_eq (by omega) hlt1e e1f hs)))),
    rem_sub5 hrb hrc hrd hre hr1f (by linarith only []),
    hlt1f, h1f_a0, h1f_a1, h1f_a2v, h1f_a3, v1f_s0, v1f_s3, hkeep1f⟩

lemma evalMemStmt_hPushSerialSeg4Core {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    (tagRel : ℕ) {nArgsE : HExpr} {countStmt : MemStmt}
    {a0E a1E a2E a3E s0E s3E : HExpr}
    {tagOff CS nArgsVal opsPtr opsLen hp0 countVal a0Val a1Val a2Val a3Val s0Val s3Val : ℕ}
    (hTagW : tagOff + tagRel < 2 ^ w) (htagRelW : tagRel < 2 ^ w)
    (hCS_half : 1 + 2 * CS < 2 ^ (w - 1)) (hnArgsHalf : nArgsVal < 2 ^ (w - 1))
    (hOpsDisj : opsPtr + 7 * (opsLen + 1) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 2 * nArgsVal < 2 ^ w) (hOpsHalf : opsLen < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hTagOff : wm dvSrTagOff = tagOff) (hCS : wm dvSrCS = CS)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    (hnD : nArgsE.depth ≤ 32)
    (ha0D : a0E.depth ≤ 32) (ha1D : a1E.depth ≤ 32) (ha2D : a2E.depth ≤ 32)
    (ha3D : a3E.depth ≤ 32) (hs0D : s0E.depth ≤ 32) (hs3D : s3E.depth ≤ 32)
    (hnV : nArgsE.VarsIn 32 (2 ^ w))
    (ha0V : a0E.VarsIn 32 (2 ^ w)) (ha1V : a1E.VarsIn 32 (2 ^ w))
    (ha2V : a2E.VarsIn 32 (2 ^ w)) (ha3V : a3E.VarsIn 32 (2 ^ w))
    (hs0V : s0E.VarsIn 32 (2 ^ w)) (hs3V : s3E.VarsIn 32 (2 ^ w))
    (hcVal : countVal < 2 ^ w)
    (hSeg4W : countVal ≠ 0 → ∀ k < nArgsVal, seg4Off a0Val a1Val a2Val a3Val CS k < 2 ^ w)
    (hcnt : ∀ rem1, s1SrCntCost w ≤ rem1 → ∃ wm1 rem',
      evalMemStmt w R A u Dc countStmt wm om rem1 = some (wm1, om, rem') ∧
      rem1 - s1SrCntCost w ≤ rem' ∧ wm1 dvTmp1 = countVal ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm1 x = wm x))
    (hne : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm' x = wm x) →
      nArgsE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' nArgsE = some nArgsVal)
    (ha0e : countVal ≠ 0 → ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2,
        dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      a0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' a0E = some a0Val)
    (ha1e : countVal ≠ 0 → ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2,
        dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      a1E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' a1E = some a1Val)
    (ha2e : countVal ≠ 0 → ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2,
        dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      a2E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' a2E = some a2Val)
    (ha3e : countVal ≠ 0 → ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2,
        dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      a3E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' a3E = some a3Val)
    (hs0e : countVal ≠ 0 → ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2,
        dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      s0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s0E = some s0Val)
    (hs3e : countVal ≠ 0 → ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2,
        dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      s3E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s3E = some s3Val)
    {rem : ℕ} (hrem : s1PushSerialSeg4Cost nArgsVal w + hExprCost w nArgsE +
      hExprCost w a0E + hExprCost w a1E + hExprCost w a2E + hExprCost w a3E +
      hExprCost w s0E + hExprCost w s3E ≤ rem) :
    let args : List (ℕ × ℕ) := List.ofFn fun j : Fin nArgsVal =>
      (if countVal = 0 then 0 else seg4Off a0Val a1Val a2Val a3Val CS j.val,
       if countVal ≤ 1 then 0 else if j.val < 1 + 2 * CS then s0Val else s3Val)
    let op : SymOp := .repeatBlock countVal false (tagOff + tagRel) args
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPushSerialSeg4Core tagRel nArgsE countStmt a0E a1E a2E a3E s0E s3E)
        wm om rem = some (wm', om, rem') ∧
      rem - (s1PushSerialSeg4Cost nArgsVal w + hExprCost w nArgsE +
        hExprCost w a0E + hExprCost w a1E + hExprCost w a2E + hExprCost w a3E +
        hExprCost w s0E + hExprCost w s3E) ≤ rem' ∧
      wm' dvS1OpsLen = opsLen + 1 ∧ wm' dvHeap = hp0 + 2 * nArgsVal ∧
      SymOpMem wm' (opsPtr + 7 * opsLen) op hp0 (hp0 + 2 * nArgsVal) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
          dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs,
          dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
        (x < hp0 ∨ hp0 + 2 * nArgsVal ≤ x) → wm' x = wm x) := by
  intro args op
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hnW : nArgsVal < 2 ^ w := hHalf_w _ hnArgsHalf
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_t, hfr1⟩ :=
    hcnt rem (by dsimp [s1PushSerialSeg4Cost, s1SrCntCost] at *; omega)
  dsimp only [s1PushSerialSeg4Cost, s1SrCntCost] at hrem
  dsimp only [s1SrCntCost] at hrem1
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hne1 := hne wm1 (hfr1)
  obtain ⟨wm2, rem2, hev2, hrem2, hv2_na, hfr2⟩ :=
    evalMemStmt_hAssign (dst := dvSrNArgs) (om := om) (rem := rem1)
      (by omega) hnD hnV hwm1_lt hne1.1 hne1.2 (by dsimp [s1PushSerialSeg4Cost] at *; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2 hwm1_lt).2
  have hm2_t : wm2 dvTmp1 = countVal :=
    (hfr2 _ (by decide) (by decide)).trans hv1_t
  have hm2_tag : wm2 dvSrTagOff = tagOff :=
    (hfr2 _ (by decide) (by decide)).trans
      ((hfr1 _ (by decide) (by decide)).trans hTagOff)
  have hm2_cs : wm2 dvSrCS = CS :=
    (hfr2 _ (by decide) (by decide)).trans
      ((hfr1 _ (by decide) (by decide)).trans hCS)
  have hm2_op : wm2 dvS1OpsPtr = opsPtr :=
    (hfr2 _ (by decide) (by decide)).trans
      ((hfr1 _ (by decide) (by decide)).trans hOP)
  have hm2_ol : wm2 dvS1OpsLen = opsLen :=
    (hfr2 _ (by decide) (by decide)).trans
      ((hfr1 _ (by decide) (by decide)).trans hOL)
  have hm2_hp : wm2 dvHeap = hp0 :=
    (hfr2 _ (by decide) (by decide)).trans
      ((hfr1 _ (by decide) (by decide)).trans hHp)
  obtain ⟨wm3, rem3, hev3, hrem3, v3_ol, v3_hp, v3_a2, v3_0, v3_1, v3_2, v3_3, v3_4, v3_5, v3_6,
      hfr3⟩ :=
    evalMemStmt_hPushOpHdr (R := R) (A := A) (u := u) (Dc := Dc)
      hw hOps200 hOpsDisj hHpW hOpsHalf hnArgsHalf (om := om) (rem := rem2)
      hwm2_lt hm2_op hm2_ol hm2_hp
      (cE := eV dvTmp1) (tE := eAdd (eV dvSrTagOff) (eC tagRel)) (nE := eV dvSrNArgs)
      (by decide) (by simp [HExpr.depth]) (by decide)
      (dv200 h200) ⟨(dv200 h200), trivial⟩
      (dv200 h200)
      (fun wm' hge => ⟨trivial, emit_eV ((hge dvTmp1 (by decide) (by decide)).trans hm2_t)⟩)
      (fun wm' hge => ⟨⟨trivial, trivial⟩, by
        refine (evalHExpr_add (evalHExpr_var _) (evalHExpr_const htagRelW) ?_).trans ?_
        · rw [hge dvSrTagOff (by decide) (by decide)
            (Or.inl (by dsimp [dvSrTagOff]; omega)), hm2_tag]; exact hTagW
        · rw [hge dvSrTagOff (by decide) (by decide)
            (Or.inl (by dsimp [dvSrTagOff]; omega)), hm2_tag]⟩)
      (fun wm' hge => ⟨trivial, emit_eV ((hge dvSrNArgs (by decide) (by decide)
          (Or.inl (by dsimp [dvSrNArgs]; omega))).trans
          hv2_na)⟩)
      hcVal hTagW hnW (by dsimp [s1PushSerialSeg4Cost, hExprCost] at *; omega)
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3 hwm2_lt).2
  have hk3 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvSrNArgs, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm3 x = wm x := fun x hx hn hdo =>
    ((hfr3 x hx (fun h => hn (mem_sub_all h))
      hdo).trans (hfr2 x hx (fun h => hn (by simp [h])))).trans
      (hfr1 x hx (fun h => hn (by simp [h])))
  have hm3_t : wm3 dvTmp1 = countVal :=
    (hfr3 dvTmp1 (by decide) (by decide) (Or.inl (by dsimp [dvTmp1]; omega))).trans hm2_t
  have hm3_na : wm3 dvSrNArgs = nArgsVal :=
    (hfr3 dvSrNArgs (by decide) (by decide) (Or.inl (by dsimp [dvSrNArgs]; omega))).trans hv2_na
  have hm3_cs : wm3 dvSrCS = CS :=
    (hk3 dvSrCS (by decide) (by decide) (Or.inl (by dsimp [dvSrCS]; omega))).trans hCS
  obtain ⟨wm4, rem4, hev4, hrem4, hres⟩ :=
    hIfZero_ex_s (R := R) (A := A) (u := u) (Dc := Dc)
      (e := eV dvTmp1) (om := om) (rem := rem3) (by omega) (by decide)
    (dv200 h200) hwm3_lt trivial (emit_eV hm3_t)
    (P := fun wf rf =>
      rem - (s1PushSerialSeg4Cost nArgsVal w + hExprCost w nArgsE + hExprCost w a0E +
        hExprCost w a1E + hExprCost w a2E + hExprCost w a3E + hExprCost w s0E +
        hExprCost w s3E) ≤ rf ∧
      (∀ k : Fin nArgsVal,
        wf (hp0 + 2 * k.val) = (if countVal = 0 then
          0 else seg4Off a0Val a1Val a2Val a3Val CS k.val) ∧
        wf (hp0 + 2 * k.val + 1) =
          (if countVal ≤ 1 then 0 else if k.val < 1 + 2 * CS then s0Val else s3Val)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
          dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs] →
        (x < hp0 ∨ hp0 + 2 * nArgsVal ≤ x) → wf x = wm3 x))
    (by dsimp [s1PushSerialSeg4Cost, hExprCost] at *; omega)
    (fun hc0 w1a r1a hge1 hlt1 hr1a => by
      have hmulT : (nArgsVal - 0) * (200 * w + 700 + 174) ≤ nArgsVal * (600 * w + 2500) := by
        simpa using Nat.mul_le_mul_left nArgsVal (by omega : 200 * w + 700 + 174 ≤ 600 * w + 2500)
      obtain ⟨wf, omf, rf, hevf, hrfT, hksf, hfrf⟩ :=
        seg4_zero_loop (R := R) (A := A) (u := u) (Dc := Dc) hw hnArgsHalf (by omega) hHpW
          (om := om) hlt1
          ((hge1 dvSrNArgs (by decide)).trans hm3_na) ((hge1 dvAcc2 (by decide)).trans v3_a2)
          (r1a := r1a)
          (by
            dsimp only [s1PushSerialSeg4Cost, hExprCost] at hrem hrem1 hrem2 hrem3 hr1a ⊢
            omega)
      have homf : omf = om := evalMemStmt_om_eq (by omega) r1a _ w1a om wf omf rf rfl hevf
      rw [homf] at hevf
      refine ⟨wf, rf, hevf,
        by
          dsimp only [s1PushSerialSeg4Cost, hExprCost] at hrem hrem1 hrem2 hrem3 hr1a hrfT hmulT ⊢
          omega,
        fun j => ?_, fun x hx hn hdh => ?_⟩
      · have := hksf j.val (by omega)
        simp [hc0, this.1, this.2]
      · exact (hfrf x hx (fun h => hn (mem_sub_all h)) hdh).trans (hge1 x hx))
    (fun hc0 w1a r1a hge1 hlt1 hr1a => by
      have hstep0 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvSrA0, dvSrA1, dvSrA2,
          dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] →
          (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → w1a x = wm x :=
        fun x hx hn hdo => (hge1 x hx).trans (hk3 x hx (fun h => hn (mem_sub_all h)) hdo)
      let s0V := if countVal ≤ 1 then 0 else s0Val
      let s3V := if countVal ≤ 1 then 0 else s3Val
      obtain ⟨w1f, r1f, hevPre, hr1f, hlt1f, h1f_a0, h1f_a1, h1f_a2v, h1f_a3, v1f_s0, v1f_s3,
          hkeep1f⟩ :=
        seg4_else_setup (R := R) (A := A) (u := u) (Dc := Dc) hw h200 (om := om) hlt1
          ((hge1 dvTmp1 (by decide)).trans hm3_t) hstep0 ha0D ha1D ha2D ha3D hs0D hs3D
          ha0V ha1V ha2V ha3V hs0V hs3V (ha0e hc0) (ha1e hc0) (ha2e hc0) (ha3e hc0)
          (hs0e hc0) (hs3e hc0) (r1a := r1a)
          (rem_step_ok hrem (rem_sub4 hrem1 hrem2 hrem3 hr1a (le_refl _))
            (by
              dsimp only [s1PushSerialSeg4Cost, hExprCost]
              linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w,
                Nat.zero_le (nArgsVal * (600 * w + 2500))]))
      have h1f_cs : w1f dvSrCS = CS :=
        (hkeep1f dvSrCS (by decide) (by decide)).trans ((hge1 dvSrCS (by decide)).trans hm3_cs)
      have h1f_na : w1f dvSrNArgs = nArgsVal :=
        (hkeep1f dvSrNArgs (by decide) (by decide)).trans
          ((hge1 dvSrNArgs (by decide)).trans hm3_na)
      have h1f_a2 : w1f dvAcc2 = hp0 :=
        (hkeep1f dvAcc2 (by decide) (by decide)).trans ((hge1 dvAcc2 (by decide)).trans v3_a2)
      have hmulE : (nArgsVal - 0) * (450 * w + 2200 + 174) ≤ nArgsVal * (600 * w + 2500) := by
        simpa using Nat.mul_le_mul_left nArgsVal (by omega : 450 * w + 2200 + 174 ≤ 600 * w + 2500)
      obtain ⟨wf, omf, rf, hevf, hrfE, hksf, hfrf⟩ :=
        seg4_else_loop (R := R) (A := A) (u := u) (Dc := Dc) hw hCS_half hnArgsHalf
          (by omega) hHpW (hSeg4W hc0) (om := om) hlt1f
          h1f_cs h1f_na h1f_a2 h1f_a0 h1f_a1 h1f_a2v h1f_a3 v1f_s0 v1f_s3 (r1f := r1f)
          (rem_step_ok hrem (rem_sub5 hrem1 hrem2 hrem3 hr1a hr1f (le_refl _))
            (by
              dsimp only [s1PushSerialSeg4Cost, hExprCost]
              linarith only [Nat.zero_le w]))
      have homf : omf = om := evalMemStmt_om_eq (by omega) r1f _ w1f om wf omf rf rfl hevf
      rw [homf] at hevf
      refine ⟨wf, rf, hevPre _ wf rf hevf,
        rem_sub6 hrem1 hrem2 hrem3 hr1a hr1f hrfE
          (by dsimp only [s1PushSerialSeg4Cost, hExprCost]; linarith only [hmulE, Nat.zero_le w]),
        fun j => ?_, fun x hx hn hdh => ?_⟩
      · have := hksf j.val (by omega)
        simp only [hc0, ↓reduceIte]
        exact ⟨this.1, by rw [this.2]; split_ifs <;> rfl⟩
      · exact (hfrf x hx (fun h => hn (mem_sub_all h))
          hdh).trans ((hkeep1f x hx (fun h => hn (mem_sub_all h))).trans (hge1 x hx)))
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem3 _ wm3 om wm4 om rem4 hev4 hwm3_lt).2
  have hkeep4H : ∀ x, opsPtr + 7 * opsLen ≤ x → x < opsPtr + 7 * opsLen + 7 → wm4 x = wm3 x :=
    fun x hx1 hx2 => hres.2 x (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by omega))
  have hv4_ol : wm4 dvS1OpsLen = opsLen + 1 :=
    (hres.2 _ (by decide) (by decide) (Or.inl (by dsimp [dvS1OpsLen]; omega))).trans v3_ol
  have hv4_hp : wm4 dvHeap = hp0 + 2 * nArgsVal :=
    (hres.2 _ (by decide) (by decide) (Or.inl (by dsimp [dvHeap]; omega))).trans v3_hp
  refine ⟨wm4, rem4, hMemStmt_seq_eq (by omega) hwm hev1 (hMemStmt_seq_eq (by omega) hwm1_lt hev2
      (hMemStmt_seq_eq (by omega) hwm2_lt hev3 hev4)), hrem4, hv4_ol, hv4_hp, ?_,
    fun x hx hn hdo hdh => (hres.2 x hx (fun h => hn (mem_sub_all h)) hdh).trans
      (hk3 x hx (fun h => hn (mem_sub_all h)) hdo)⟩
  refine ⟨rfl,
    (hkeep4H _ (by omega) (by omega)).trans v3_0,
    (hkeep4H _ (by omega) (by omega)).trans v3_1,
    (hkeep4H _ (by omega) (by omega)).trans v3_2,
    (hkeep4H _ (by omega) (by omega)).trans v3_3,
    (hkeep4H _ (by omega) (by omega)).trans v3_4,
    by simpa [op, args] using (hkeep4H _ (by omega) (by omega)).trans v3_5,
    by rw [(hkeep4H _ (by omega) (by omega)).trans v3_6],
    by rw [(hkeep4H _ (by omega) (by omega)).trans v3_6]; simp [args], fun j => ?_⟩
  rw [(hkeep4H _ (by omega) (by omega)).trans v3_6]
  have hj : j.val < nArgsVal := by simpa [op, args] using j.isLt
  simpa [op, args, hj] using hres.1 ⟨j.val, hj⟩

lemma list_ofFn_eq_of_eq {α : Type*} {n m : ℕ} (h : n = m)
    {f : Fin n → α} {g : Fin m → α}
    (hfg : ∀ i (hi : i < n), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) :
    List.ofFn f = List.ofFn g := by
  subst h
  congr 1
  funext ⟨i, hi⟩
  exact hfg i hi

private abbrev srBaseR1E : HExpr :=
  eAdd (eV dvSrGOff) (eMul (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) (eV dvSrCs))

private abbrev srCurR1E : HExpr :=
  eAdd (eV dvSrGOff)
    (eMul (eAdd (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) (eC 1)) (eV dvSrCs))

private lemma srSeg4S_of {tagOff CS q : ℕ} {L : SerialLayout}
    (wmA : ℕ → ℕ) (hSA : SerialRegsOK tagOff CS q L wmA) {cP : Prop} (_ : cP)
    (wm' : ℕ → ℕ) (opI : ℕ)
    (hfr : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvSrA0, dvSrA1, dvSrA2,
      dvSrA3, dvSrS0, dvSrNArgs, dvS1OpsLen, dvHeap] → (x < opI ∨ opI + 7 ≤ x) →
      wm' x = wmA x) (hop : 200 ≤ opI) : SerialRegsOK tagOff CS q L wm' :=
  serialRegsOK_of_frame hSA fun x hx =>
    hfr x (by have := dvSr_bounds hx; omega) (dvSr_not_mem hx)
      (Or.inl (by have := dvSr_bounds hx; omega))

private lemma srHs_of {tagOff CS q : ℕ} {L : SerialLayout}
    (wA : ℕ → ℕ) (hSA : SerialRegsOK tagOff CS q L wA) wm'
    (hfr : ∀ x, 32 ≤ x → x ≠ dvTmp1 → wm' x = wA x) : SerialRegsOK tagOff CS q L wm' :=
  serialRegsOK_of_frame hSA fun x hx =>
    hfr x (by have := dvSr_bounds hx; omega)
      (by have := dvSr_bounds hx; dsimp only [dvTmp1]; omega)

private lemma srBase_le_prod (CS : ℕ) (L : SerialLayout) (m : ℕ) (hm : m < L.R * L.W) :
    m * (CS + 2) + (CS + 2) ≤ L.R * L.W * (CS + 2) := by
  calc m * (CS + 2) + (CS + 2) = (m + 1) * (CS + 2) := by rw [Nat.add_one_mul]
    _ ≤ L.R * L.W * (CS + 2) := Nat.mul_le_mul_right _ hm

private lemma serial_core_op5 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {tagOff CS q opsPtr opsLen hp0 : ℕ} (L : SerialLayout)
    (hTagW : tagOff + 6 < 2 ^ w) (hCS_half : 1 + 3 * CS + q < 2 ^ (w - 1))
    (hCs_half : CS + 2 < 2 ^ (w - 1)) (hW_half : L.W < 2 ^ (w - 1))
    (hRW_w : L.R * L.W < 2 ^ w) (hLayout_w : L.gOff + L.R * L.W * (CS + 2) < 2 ^ w)
    (_hIn_w : L.inOff + (L.R - 1) * L.inStr + q < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + serialNumOps) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + serialArgsCap CS q < 2 ^ w) (hOpsHalf : opsLen + serialNumOps < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hw_lt : ∀ x, wm x < 2 ^ w) (hS : SerialRegsOK tagOff CS q L wm)
    (hw_op : wm dvS1OpsPtr = opsPtr) (v_ol : wm dvS1OpsLen = opsLen + 4 + 1)
    (v_hp : wm dvHeap = hp0 + 12)
    {rem : ℕ} (hrem_k : s1PushSerialSeg4Cost (1 + CS) w +
      hExprCost w (eAdd (eC 1) (eV dvSrCS)) +
      hExprCost w (eAdd srBaseR1E (eAdd (eV dvSrCS) (eC 1))) +
      hExprCost w (srBaseR1E) +
      hExprCost w (eC 0) +
      hExprCost w (eC 0) +
      hExprCost w (eC 0) +
      hExprCost w (eC 0) ≤ rem) :
    let baseR1v := L.gOff + (L.R - 1) * L.W * (CS + 2)
    let op : SymOp := .repeatBlock (if L.R = 0 ∨ L.W = 0 then 0 else 1) false (tagOff + 3)
      (List.ofFn fun j : Fin (1 + CS) =>
        (if (if L.R = 0 ∨ L.W = 0 then 0 else 1) = 0 then 0 else
          seg4Off (baseR1v + CS + 1) (baseR1v) (0) (0) CS j.val,
         if (if L.R = 0 ∨ L.W = 0 then 0 else 1) ≤ 1 then 0 else if j.val < 1 + 2 * CS
          then (0) else (0)))
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hPushSerialSeg4Core 3 (eAdd (eC 1) (eV dvSrCS)) hSrCntRWPos
          (eAdd srBaseR1E (eAdd (eV dvSrCS) (eC 1))) (srBaseR1E)
          (eC 0) (eC 0)
          (eC 0) (eC 0))
          wm om rem = some (wm', om, rem') ∧
      rem - (s1PushSerialSeg4Cost (1 + CS) w +
        hExprCost w (eAdd (eC 1) (eV dvSrCS)) +
        hExprCost w (eAdd srBaseR1E (eAdd (eV dvSrCS) (eC 1))) +
        hExprCost w (srBaseR1E) +
        hExprCost w (eC 0) +
        hExprCost w (eC 0) +
        hExprCost w (eC 0) +
        hExprCost w (eC 0)) ≤ rem' ∧
      wm' dvS1OpsLen = (opsLen + 4 + 1) + 1 ∧ wm' dvHeap = (hp0 + 12) + 2 * (1 + CS) ∧
      SymOpMem wm' (opsPtr + 7 * (opsLen + 4 + 1)) op (hp0 + 12) ((hp0 + 12) + 2 * (1 + CS)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
          dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs,
          dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * (opsLen + 4 + 1) ∨ opsPtr + 7 * (opsLen + 4 + 1) + 7 ≤ x) →
        (x < (hp0 + 12) ∨ (hp0 + 12) + 2 * (1 + CS) ≤ x) → wm' x = wm x) := by
  intro baseR1v _
  dsimp only [serialNumOps, serialArgsCap] at hOpsDisj hHpW hOpsHalf
  have hHalf_le : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hCs_w : CS + 2 < 2 ^ w := hHalf_w _ hCs_half
  have hRW1_w : (L.R - 1) * L.W < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hRW_w
  exact
  evalMemStmt_hPushSerialSeg4Core (R := R) (A := A) (Dc := Dc) hw 3 (nArgsE :=
    eAdd (eC 1) (eV dvSrCS))
    (a0E := eAdd
      (eAdd (eV dvSrGOff) (eMul (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) (eV dvSrCs)))
      (eAdd (eV dvSrCS) (eC 1)))
    (a1E := eAdd (eV dvSrGOff) (eMul (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) (eV dvSrCs)))
      (a2E := eC 0) (a3E := eC 0) (s0E := eC 0) (s3E := eC 0)
    (om := om) (rem := rem) (nArgsVal := 1 + CS) (countVal :=
    if L.R = 0 ∨ L.W = 0 then 0 else 1)
    (a0Val := baseR1v + CS + 1) (a1Val := baseR1v) (a2Val := 0) (a3Val := 0) (s0Val :=
      0) (s3Val := 0)
    (hTagW := by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega)
    hw_lt hS.tagOff_eq hS.CS_eq hw_op v_ol v_hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨trivial, (dv200 h200)⟩
    ⟨⟨(dv200 h200),
        ⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
          (dv200 h200)⟩⟩,
      ⟨(dv200 h200), trivial⟩⟩
    ⟨(dv200 h200),
      ⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
        (dv200 h200)⟩⟩
    trivial trivial trivial trivial (by split_ifs <;> omega)
    (fun hc0 k hk => by
      have h1RW : 1 ≤ L.R ∧ 1 ≤ L.W := by split_ifs at hc0 <;> omega
      have hlt_rw : (L.R - 1) * L.W < L.R * L.W := by
        have : (L.R - 1) * L.W + L.W = L.R * L.W := by rw [← Nat.succ_mul]; congr 1; omega
        omega
      have := srBase_le_prod CS L _ hlt_rw
      dsimp only [baseR1v, seg4Off]; split_ifs <;> omega)
    (fun rem1 hrem1 => evalMemStmt_hSrCntRWPos hw h200 hw_lt hS hrem1)
    (fun wm' hfr => ⟨⟨trivial, trivial⟩, evalHExpr_add (evalHExpr_const h1_w)
      (emit_eV (srHs_of wm hS wm' hfr).CS_eq) (by omega)⟩)
    (fun hc0 wm' hfr => by
      have hS' := srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 5)) hfr (by omega)
      have h1RW : 1 ≤ L.R ∧ 1 ≤ L.W := by split_ifs at hc0 <;> omega
      have hlt_rw : (L.R - 1) * L.W < L.R * L.W := by
        have : (L.R - 1) * L.W + L.W = L.R * L.W := by rw [← Nat.succ_mul]; congr 1; omega
        omega
      have := srBase_le_prod CS L _ hlt_rw
      have heB : evalHExpr w R A Dc wm'
          (eAdd (eV dvSrGOff) (eMul (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) (eV dvSrCs))) =
          some baseR1v :=
        evalHExpr_add (emit_eV hS'.gOff_eq)
          (evalHExpr_mul (evalHExpr_mul (evalHExpr_sub (emit_eV hS'.R_eq)
            (evalHExpr_const h1_w)
            (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right L.R h1RW.2) hRW_w) h1_w h1RW.1)
            (emit_eV hS'.W_eq) hRW1_w hW_half)
            (emit_eV hS'.cs_eq) (by omega) hCs_half) (by omega)
      have heOut := evalHExpr_add heB
        (evalHExpr_add (emit_eV hS'.CS_eq) (evalHExpr_const h1_w) (by omega))
        (by omega)
      refine ⟨⟨⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩, ⟨trivial, trivial⟩⟩, ?_⟩
      simpa [baseR1v, Nat.add_assoc] using heOut)
    (fun hc0 wm' hfr => by
      have hS' := srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 5)) hfr (by omega)
      have h1RW : 1 ≤ L.R ∧ 1 ≤ L.W := by split_ifs at hc0 <;> omega
      have hlt_rw : (L.R - 1) * L.W < L.R * L.W := by
        have : (L.R - 1) * L.W + L.W = L.R * L.W := by rw [← Nat.succ_mul]; congr 1; omega
        omega
      have := srBase_le_prod CS L _ hlt_rw
      exact ⟨⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩,
        evalHExpr_add (emit_eV hS'.gOff_eq)
          (evalHExpr_mul (evalHExpr_mul (evalHExpr_sub (emit_eV hS'.R_eq)
            (evalHExpr_const h1_w)
            (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right L.R
              (by omega : 0 < L.W)) hRW_w) h1_w h1RW.1)
            (emit_eV hS'.W_eq) hRW1_w hW_half)
            (emit_eV hS'.cs_eq) (by omega) hCs_half) (by omega)⟩)
    (fun _ _ _ => ⟨trivial, emit_eC (dvLt h200)⟩)
    (fun _ _ _ => ⟨trivial, emit_eC (dvLt h200)⟩)
    (fun _ _ _ => ⟨trivial, emit_eC (dvLt h200)⟩)
    (fun _ _ _ => ⟨trivial, emit_eC (dvLt h200)⟩)
    hrem_k

private lemma serial_core_op6 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {tagOff CS q opsPtr opsLen hp0 : ℕ} (L : SerialLayout)
    (hTagW : tagOff + 6 < 2 ^ w) (hCS_half : 1 + 3 * CS + q < 2 ^ (w - 1))
    (hCs_half : CS + 2 < 2 ^ (w - 1)) (hW_half : L.W < 2 ^ (w - 1))
    (hRW_w : L.R * L.W < 2 ^ w) (hLayout_w : L.gOff + L.R * L.W * (CS + 2) < 2 ^ w)
    (_hIn_w : L.inOff + (L.R - 1) * L.inStr + q < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + serialNumOps) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + serialArgsCap CS q < 2 ^ w) (hOpsHalf : opsLen + serialNumOps < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hw_lt : ∀ x, wm x < 2 ^ w) (hS : SerialRegsOK tagOff CS q L wm)
    (hw_op : wm dvS1OpsPtr = opsPtr) (v_ol : wm dvS1OpsLen = opsLen + 4 + 1 + 1)
    (v_hp : wm dvHeap = hp0 + 12 + 2 * (1 + CS))
    {rem : ℕ} (hrem_k : s1PushSerialSeg4Cost (1 + 2 * CS) w +
      hExprCost w (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))) +
      hExprCost w (eAdd srCurR1E (eAdd (eV dvSrCS) (eC 1))) +
      hExprCost w (srCurR1E) +
      hExprCost w (srBaseR1E) +
      hExprCost w (eC 0) +
      hExprCost w (eV dvSrCs) +
      hExprCost w (eV dvSrCs) ≤ rem) :
    let baseR1v := L.gOff + (L.R - 1) * L.W * (CS + 2)
    let curR1v := L.gOff + ((L.R - 1) * L.W + 1) * (CS + 2)
    let op : SymOp := .repeatBlock (if L.R = 0 then 0 else L.W - 1) false (tagOff + 4)
      (List.ofFn fun j : Fin (1 + 2 * CS) =>
        (if (if L.R = 0 then 0 else L.W - 1) = 0 then 0 else
          seg4Off (curR1v + CS + 1) (curR1v) (baseR1v) (0) CS j.val,
         if (if L.R = 0 then 0 else L.W - 1) ≤ 1 then 0 else if j.val < 1 + 2 * CS
          then (CS + 2) else (CS + 2)))
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hPushSerialSeg4Core 4 (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))) hSrCntRPosWSub1
          (eAdd srCurR1E (eAdd (eV dvSrCS) (eC 1))) (srCurR1E)
          (srBaseR1E) (eC 0)
          (eV dvSrCs) (eV dvSrCs))
          wm om rem = some (wm', om, rem') ∧
      rem - (s1PushSerialSeg4Cost (1 + 2 * CS) w +
        hExprCost w (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))) +
        hExprCost w (eAdd srCurR1E (eAdd (eV dvSrCS) (eC 1))) +
        hExprCost w (srCurR1E) +
        hExprCost w (srBaseR1E) +
        hExprCost w (eC 0) +
        hExprCost w (eV dvSrCs) +
        hExprCost w (eV dvSrCs)) ≤ rem' ∧
      wm' dvS1OpsLen = (opsLen + 4 + 1 + 1) + 1 ∧
      wm' dvHeap = (hp0 + 12 + 2 * (1 + CS)) + 2 * (1 + 2 * CS) ∧
      SymOpMem wm' (opsPtr + 7 * (opsLen + 4 + 1 + 1)) op
        (hp0 + 12 + 2 * (1 + CS)) ((hp0 + 12 + 2 * (1 + CS)) + 2 * (1 + 2 * CS)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
          dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs,
          dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * (opsLen + 4 + 1 + 1) ∨ opsPtr + 7 * (opsLen + 4 + 1 + 1) + 7 ≤ x) →
        (x < (hp0 + 12 + 2 * (1 + CS)) ∨
          (hp0 + 12 + 2 * (1 + CS)) + 2 * (1 + 2 * CS) ≤ x) → wm' x = wm x) := by
  intro baseR1v curR1v _
  dsimp only [serialNumOps, serialArgsCap] at hOpsDisj hHpW hOpsHalf
  have hHalf_le : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hCs_w : CS + 2 < 2 ^ w := hHalf_w _ hCs_half
  have hW_w : L.W < 2 ^ w := hHalf_w _ hW_half
  have hRW1_w : (L.R - 1) * L.W < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hRW_w
  exact
  evalMemStmt_hPushSerialSeg4Core (R := R) (A := A) (Dc := Dc) hw 4 (nArgsE :=
    eAdd (eC 1) (eMul (eC 2) (eV dvSrCS)))
    (a0E := eAdd (eAdd (eV dvSrGOff) (eMul
      (eAdd (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) (eC 1)) (eV dvSrCs)))
      (eAdd (eV dvSrCS) (eC 1)))
    (a1E := eAdd (eV dvSrGOff) (eMul
      (eAdd (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) (eC 1)) (eV dvSrCs)))
    (a2E := eAdd (eV dvSrGOff) (eMul (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) (eV dvSrCs)))
      (a3E := eC 0) (s0E := eV dvSrCs) (s3E := eV dvSrCs)
    (om := om) (rem := rem) (nArgsVal := 1 + 2 * CS)
    (countVal := if L.R = 0 then 0 else L.W - 1)
    (a0Val := curR1v + CS + 1) (a1Val := curR1v) (a2Val := baseR1v) (a3Val := 0)
    (s0Val := CS + 2) (s3Val := CS + 2)
    (hTagW := by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega)
    hw_lt hS.tagOff_eq hS.CS_eq hw_op v_ol v_hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩
    ⟨⟨(dv200 h200),
        ⟨⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
            trivial⟩,
          (dv200 h200)⟩⟩,
      ⟨(dv200 h200), trivial⟩⟩
    ⟨(dv200 h200),
      ⟨⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
          trivial⟩,
        (dv200 h200)⟩⟩
    ⟨(dv200 h200),
      ⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
        (dv200 h200)⟩⟩
    trivial (dv200 h200) (dv200 h200)
    (by split_ifs <;> omega)
    (fun hc0 k hk => by
      have h1RW : 1 ≤ L.R ∧ 2 ≤ L.W := by split_ifs at hc0 <;> omega
      have hlt_cur : (L.R - 1) * L.W + 1 < L.R * L.W := by
        have : (L.R - 1) * L.W + L.W = L.R * L.W := by rw [← Nat.succ_mul]; congr 1; omega
        omega
      have hbl1 := srBase_le_prod CS L _ hlt_cur
      have hbl2 := srBase_le_prod CS L _ (by omega : (L.R - 1) * L.W < L.R * L.W)
      dsimp only [baseR1v, curR1v, seg4Off]; split_ifs <;> omega)
    (fun rem1 hrem1 => evalMemStmt_hSrCntRPosWSub1 hw h200 hw_lt hS hrem1)
    (fun wm' hfr => by
      have hS' := srHs_of wm hS wm' hfr
      exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, evalHExpr_add (evalHExpr_const h1_w)
        (evalHExpr_mul (evalHExpr_const h2_w) (emit_eV hS'.CS_eq) (by omega)
          (by omega)) (by omega)⟩)
    (fun hc0 wm' hfr => by
      have hS' := srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 6)) hfr (by omega)
      have h1RW : 1 ≤ L.R ∧ 2 ≤ L.W := by split_ifs at hc0 <;> omega
      have hlt_cur : (L.R - 1) * L.W + 1 < L.R * L.W := by
        have : (L.R - 1) * L.W + L.W = L.R * L.W := by rw [← Nat.succ_mul]; congr 1; omega
        omega
      have := srBase_le_prod CS L _ hlt_cur
      have heC : evalHExpr w R A Dc wm'
          (eAdd (eV dvSrGOff)
            (eMul (eAdd (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) (eC 1)) (eV dvSrCs))) =
          some curR1v :=
        evalHExpr_add (emit_eV hS'.gOff_eq)
          (evalHExpr_mul (evalHExpr_add (evalHExpr_mul (evalHExpr_sub
            (emit_eV hS'.R_eq) (evalHExpr_const h1_w)
              (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right L.R (by omega)) hRW_w) h1_w h1RW.1)
            (emit_eV hS'.W_eq) hRW1_w hW_half) (evalHExpr_const h1_w) (by omega))
            (emit_eV hS'.cs_eq) (by omega) hCs_half) (by omega)
      have heOut := evalHExpr_add heC
        (evalHExpr_add (emit_eV hS'.CS_eq) (evalHExpr_const h1_w) (by omega))
        (by omega)
      refine ⟨⟨⟨trivial, ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩,
        ⟨trivial, trivial⟩⟩,
        ?_⟩
      simpa [curR1v, Nat.add_assoc] using heOut)
    (fun hc0 wm' hfr => by
      have hS' := srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 6)) hfr (by omega)
      have h1RW : 1 ≤ L.R ∧ 2 ≤ L.W := by split_ifs at hc0 <;> omega
      have hlt_cur : (L.R - 1) * L.W + 1 < L.R * L.W := by
        have : (L.R - 1) * L.W + L.W = L.R * L.W := by rw [← Nat.succ_mul]; congr 1; omega
        omega
      have := srBase_le_prod CS L _ hlt_cur
      exact ⟨⟨trivial, ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩,
        evalHExpr_add (emit_eV hS'.gOff_eq)
          (evalHExpr_mul (evalHExpr_add (evalHExpr_mul (evalHExpr_sub
            (emit_eV hS'.R_eq) (evalHExpr_const h1_w)
              (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right L.R (by omega)) hRW_w) h1_w h1RW.1)
            (emit_eV hS'.W_eq) hRW1_w hW_half) (evalHExpr_const h1_w) (by omega))
            (emit_eV hS'.cs_eq) (by omega) hCs_half) (by omega)⟩)
    (fun hc0 wm' hfr => by
      have hS' := srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 6)) hfr (by omega)
      have h1RW : 1 ≤ L.R ∧ 2 ≤ L.W := by split_ifs at hc0 <;> omega
      have hlt_rw : (L.R - 1) * L.W < L.R * L.W := by
        have : (L.R - 1) * L.W + L.W = L.R * L.W := by rw [← Nat.succ_mul]; congr 1; omega
        omega
      have := srBase_le_prod CS L _ hlt_rw
      exact ⟨⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩,
        evalHExpr_add (emit_eV hS'.gOff_eq)
          (evalHExpr_mul (evalHExpr_mul (evalHExpr_sub (emit_eV hS'.R_eq)
            (evalHExpr_const h1_w)
            (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right L.R
              (by omega : 0 < L.W)) hRW_w) h1_w h1RW.1)
            (emit_eV hS'.W_eq) hRW1_w hW_half)
            (emit_eV hS'.cs_eq) (by omega) hCs_half) (by omega)⟩)
    (fun _ _ _ => ⟨trivial, emit_eC (dvLt h200)⟩)
    (fun hc0 wm' hfr => ⟨trivial, emit_eV (srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 6))
      hfr (by omega)).cs_eq⟩)
    (fun hc0 wm' hfr => ⟨trivial, emit_eV (srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 6))
      hfr (by omega)).cs_eq⟩)
    hrem_k

private lemma serial_core_op7 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {tagOff CS q opsPtr opsLen hp0 : ℕ} (L : SerialLayout)
    (hTagW : tagOff + 6 < 2 ^ w) (hCS_half : 1 + 3 * CS + q < 2 ^ (w - 1))
    (hCs_half : CS + 2 < 2 ^ (w - 1)) (hW_half : L.W < 2 ^ (w - 1))
    (hRW_w : L.R * L.W < 2 ^ w) (hLayout_w : L.gOff + L.R * L.W * (CS + 2) < 2 ^ w)
    (hIn_w : L.inOff + (L.R - 1) * L.inStr + q < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + serialNumOps) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + serialArgsCap CS q < 2 ^ w) (hOpsHalf : opsLen + serialNumOps < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hw_lt : ∀ x, wm x < 2 ^ w) (hS : SerialRegsOK tagOff CS q L wm)
    (hw_op : wm dvS1OpsPtr = opsPtr) (v_ol : wm dvS1OpsLen = opsLen + 4 + 1 + 1 + 1)
    (v_hp : wm dvHeap = hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS))
    {rem : ℕ} (hrem_k : s1PushSerialSeg4Cost (1 + 2 * CS + q) w +
      hExprCost w (eAdd (eC 1) (eAdd (eMul (eC 2) (eV dvSrCS)) (eV dvSrQ))) +
      hExprCost w (eAdd (eV dvSrGOff) (eV dvSrCS)) +
      hExprCost w (eV dvSrGOff) +
      hExprCost w (eAdd (eV dvSrGOff) (eMul (eV dvSrW) (eV dvSrCs))) +
      hExprCost w (eV dvSrInOff) +
      hExprCost w (eMul (eV dvSrW) (eV dvSrCs)) +
      hExprCost w (eV dvSrInStr) ≤ rem) :
    let op : SymOp := .repeatBlock (if L.W = 0 then 0 else L.R - 1) false (tagOff + 5)
      (List.ofFn fun j : Fin (1 + 2 * CS + q) =>
        (if (if L.W = 0 then 0 else L.R - 1) = 0 then 0 else
          seg4Off (L.gOff + CS) (L.gOff) (L.gOff + L.W * (CS + 2)) (L.inOff) CS j.val,
         if (if L.W = 0 then 0 else L.R - 1) ≤ 1 then 0 else if j.val < 1 + 2 * CS
          then (L.W * (CS + 2)) else (L.inStr)))
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hPushSerialSeg4Core 5 (eAdd (eC 1) (eAdd (eMul (eC 2) (eV dvSrCS))
          (eV dvSrQ))) hSrCntWPosRSub1
          (eAdd (eV dvSrGOff) (eV dvSrCS)) (eV dvSrGOff)
          (eAdd (eV dvSrGOff) (eMul (eV dvSrW) (eV dvSrCs))) (eV dvSrInOff)
          (eMul (eV dvSrW) (eV dvSrCs)) (eV dvSrInStr))
          wm om rem = some (wm', om, rem') ∧
      rem - (s1PushSerialSeg4Cost (1 + 2 * CS + q) w +
        hExprCost w (eAdd (eC 1) (eAdd (eMul (eC 2) (eV dvSrCS)) (eV dvSrQ))) +
        hExprCost w (eAdd (eV dvSrGOff) (eV dvSrCS)) +
        hExprCost w (eV dvSrGOff) +
        hExprCost w (eAdd (eV dvSrGOff) (eMul (eV dvSrW) (eV dvSrCs))) +
        hExprCost w (eV dvSrInOff) +
        hExprCost w (eMul (eV dvSrW) (eV dvSrCs)) +
        hExprCost w (eV dvSrInStr)) ≤ rem' ∧
      wm' dvS1OpsLen = (opsLen + 4 + 1 + 1 + 1) + 1 ∧
      wm' dvHeap = (hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS)) + 2 * (1 + 2 * CS + q) ∧
      SymOpMem wm' (opsPtr + 7 * (opsLen + 4 + 1 + 1 + 1)) op
        (hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS))
        ((hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS)) + 2 * (1 + 2 * CS + q)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
          dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs,
          dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * (opsLen + 4 + 1 + 1 + 1) ∨ opsPtr + 7 *
          (opsLen + 4 + 1 + 1 + 1) + 7 ≤ x) →
        (x < (hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS)) ∨
          (hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS)) + 2 *
          (1 + 2 * CS + q) ≤ x) → wm' x = wm x) := by
  intro _
  dsimp only [serialNumOps, serialArgsCap] at hOpsDisj hHpW hOpsHalf
  have hHalf_le : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hCs_w : CS + 2 < 2 ^ w := hHalf_w _ hCs_half
  have hW_w : L.W < 2 ^ w := hHalf_w _ hW_half
  exact
  evalMemStmt_hPushSerialSeg4Core (R := R) (A := A) (Dc := Dc) hw 5
    (nArgsE := eAdd (eC 1) (eAdd (eMul (eC 2) (eV dvSrCS)) (eV dvSrQ)))
    (a0E := eAdd (eV dvSrGOff) (eV dvSrCS)) (a1E := eV dvSrGOff)
    (a2E := eAdd (eV dvSrGOff) (eMul (eV dvSrW) (eV dvSrCs))) (a3E := eV dvSrInOff)
    (s0E := eMul (eV dvSrW) (eV dvSrCs)) (s3E := eV dvSrInStr)
    (om := om) (rem := rem) (nArgsVal := 1 + 2 * CS + q)
    (countVal := if L.W = 0 then 0 else L.R - 1)
    (a0Val := L.gOff + CS) (a1Val := L.gOff) (a2Val := L.gOff + L.W * (CS + 2))
    (a3Val := L.inOff) (s0Val := L.W * (CS + 2)) (s3Val := L.inStr)
    (hTagW := by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega)
    hw_lt hS.tagOff_eq hS.CS_eq hw_op v_ol v_hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨trivial, ⟨⟨trivial, (dv200 h200)⟩,
      (dv200 h200)⟩⟩
    ⟨(dv200 h200), (dv200 h200)⟩
    (dv200 h200)
    ⟨(dv200 h200),
      ⟨(dv200 h200), (dv200 h200)⟩⟩
    (dv200 h200)
    ⟨(dv200 h200), (dv200 h200)⟩
    (dv200 h200) (by
      split_ifs with hw0
      · omega
      · have : L.R ≤ L.R * L.W := Nat.le_mul_of_pos_right L.R (Nat.pos_of_ne_zero hw0); omega)
    (fun hc0 k hk => by
      have h1RW : 2 ≤ L.R ∧ 1 ≤ L.W := by split_ifs at hc0 <;> omega
      have hW_lt : L.W < L.R * L.W := by
        calc L.W = 1 * L.W := (Nat.one_mul _).symm
          _ < 2 * L.W := by omega
          _ ≤ L.R * L.W := Nat.mul_le_mul_right _ h1RW.1
      have := srBase_le_prod CS L L.W hW_lt
      unfold seg4Off; split_ifs <;> omega)
    (fun rem1 hrem1 => evalMemStmt_hSrCntWPosRSub1 hw h200 hw_lt hS hrem1)
    (fun wm' hfr => by
      have hS' := srHs_of wm hS wm' hfr
      exact ⟨⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩, by
        simpa [Nat.add_assoc] using evalHExpr_add (evalHExpr_const h1_w)
          (evalHExpr_add (evalHExpr_mul (evalHExpr_const h2_w) (emit_eV hS'.CS_eq)
            (by omega) (by omega)) (emit_eV hS'.q_eq) (by omega)) (by omega)⟩)
    (fun hc0 wm' hfr => by
      have hS' := srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 7)) hfr (by omega)
      have h1RW : 2 ≤ L.R ∧ 1 ≤ L.W := by split_ifs at hc0 <;> omega
      have hbl := srBase_le_prod CS L 0 (Nat.mul_pos (by omega) h1RW.2)
      simp only [Nat.zero_mul, Nat.zero_add] at hbl
      exact ⟨⟨trivial, trivial⟩, evalHExpr_add (emit_eV hS'.gOff_eq)
        (emit_eV hS'.CS_eq) (by omega)⟩)
    (fun hc0 wm' hfr => ⟨trivial, emit_eV (srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 7))
      hfr (by omega)).gOff_eq⟩)
    (fun hc0 wm' hfr => by
      have hS' := srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 7)) hfr (by omega)
      have h1RW : 2 ≤ L.R ∧ 1 ≤ L.W := by split_ifs at hc0 <;> omega
      have hW_lt : L.W < L.R * L.W := by
        calc L.W = 1 * L.W := (Nat.one_mul _).symm
          _ < 2 * L.W := by omega
          _ ≤ L.R * L.W := Nat.mul_le_mul_right _ h1RW.1
      have := srBase_le_prod CS L L.W hW_lt
      exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
        evalHExpr_add (emit_eV hS'.gOff_eq)
          (evalHExpr_mul (emit_eV hS'.W_eq) (emit_eV hS'.cs_eq)
            (by omega) hCs_half) (by omega)⟩)
    (fun hc0 wm' hfr => ⟨trivial, emit_eV (srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 7))
      hfr (by omega)).inOff_eq⟩)
    (fun hc0 wm' hfr => by
      have hS' := srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 7)) hfr (by omega)
      have h1RW : 2 ≤ L.R ∧ 1 ≤ L.W := by split_ifs at hc0 <;> omega
      have hW_lt : L.W < L.R * L.W := by
        calc L.W = 1 * L.W := (Nat.one_mul _).symm
          _ < 2 * L.W := by omega
          _ ≤ L.R * L.W := Nat.mul_le_mul_right _ h1RW.1
      have := srBase_le_prod CS L L.W hW_lt
      exact ⟨⟨trivial, trivial⟩, evalHExpr_mul (emit_eV hS'.W_eq)
        (emit_eV hS'.cs_eq) (by omega) hCs_half⟩)
    (fun hc0 wm' hfr => ⟨trivial, emit_eV (srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 7))
      hfr (by omega)).inStr_eq⟩)
    hrem_k

private lemma serial_core_op8 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {tagOff CS q opsPtr opsLen hp0 : ℕ} (L : SerialLayout)
    (hTagW : tagOff + 6 < 2 ^ w) (hCS_half : 1 + 3 * CS + q < 2 ^ (w - 1))
    (hCs_half : CS + 2 < 2 ^ (w - 1)) (hW_half : L.W < 2 ^ (w - 1))
    (hRW_w : L.R * L.W < 2 ^ w) (hLayout_w : L.gOff + L.R * L.W * (CS + 2) < 2 ^ w)
    (_hIn_w : L.inOff + (L.R - 1) * L.inStr + q < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + serialNumOps) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + serialArgsCap CS q < 2 ^ w) (hOpsHalf : opsLen + serialNumOps < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hw_lt : ∀ x, wm x < 2 ^ w) (hS : SerialRegsOK tagOff CS q L wm)
    (hw_op : wm dvS1OpsPtr = opsPtr) (v_ol : wm dvS1OpsLen = opsLen + 4 + 1 + 1 + 1 + 1)
    (v_hp : wm dvHeap = hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS) + 2 * (1 + 2 * CS + q))
    {rem : ℕ} (hrem_k : s1PushSerialSeg4Cost (1 + 3 * CS) w +
      hExprCost w (eAdd (eC 1) (eMul (eC 3) (eV dvSrCS))) +
      hExprCost w (eAdd (eV dvSrGOff) (eAdd (eV dvSrCs) (eV dvSrCS))) +
      hExprCost w (eAdd (eV dvSrGOff) (eV dvSrCs)) +
      hExprCost w (eV dvSrGOff) +
      hExprCost w (eAdd (eV dvSrGOff) (eMul (eAdd (eV dvSrW) (eC 1)) (eV dvSrCs))) +
      hExprCost w (eV dvSrCs) +
      hExprCost w (eV dvSrCs) ≤ rem) :
    let op : SymOp := .repeatBlock ((L.R - 1) * L.W - 1) false (tagOff + 6)
      (List.ofFn fun j : Fin (1 + 3 * CS) =>
        (if ((L.R - 1) * L.W - 1) = 0 then 0 else
          seg4Off (L.gOff + (CS + 2) + CS) (L.gOff + (CS + 2)) (L.gOff) (L.gOff + (L.W + 1) *
          (CS + 2)) CS j.val,
         if ((L.R - 1) * L.W - 1) ≤ 1 then 0 else if j.val < 1 + 2 * CS
          then (CS + 2) else (CS + 2)))
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hPushSerialSeg4Core 6 (eAdd (eC 1) (eMul (eC 3) (eV dvSrCS))) hSrCntRWSub1
          (eAdd (eV dvSrGOff) (eAdd (eV dvSrCs) (eV dvSrCS))) (eAdd (eV dvSrGOff) (eV dvSrCs))
          (eV dvSrGOff) (eAdd (eV dvSrGOff) (eMul (eAdd (eV dvSrW) (eC 1)) (eV dvSrCs)))
          (eV dvSrCs) (eV dvSrCs))
          wm om rem = some (wm', om, rem') ∧
      rem - (s1PushSerialSeg4Cost (1 + 3 * CS) w +
        hExprCost w (eAdd (eC 1) (eMul (eC 3) (eV dvSrCS))) +
        hExprCost w (eAdd (eV dvSrGOff) (eAdd (eV dvSrCs) (eV dvSrCS))) +
        hExprCost w (eAdd (eV dvSrGOff) (eV dvSrCs)) +
        hExprCost w (eV dvSrGOff) +
        hExprCost w (eAdd (eV dvSrGOff) (eMul (eAdd (eV dvSrW) (eC 1)) (eV dvSrCs))) +
        hExprCost w (eV dvSrCs) +
        hExprCost w (eV dvSrCs)) ≤ rem' ∧
      wm' dvS1OpsLen = (opsLen + 4 + 1 + 1 + 1 + 1) + 1 ∧
      wm' dvHeap = (hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS) + 2 * (1 + 2 * CS + q)) + 2 *
          (1 + 3 * CS) ∧
      SymOpMem wm' (opsPtr + 7 * (opsLen + 4 + 1 + 1 + 1 + 1)) op
        (hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS) + 2 * (1 + 2 * CS + q))
        ((hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS) + 2 * (1 + 2 * CS + q)) + 2 * (1 + 3 * CS)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
          dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs,
          dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * (opsLen + 4 + 1 + 1 + 1 + 1) ∨ opsPtr + 7 *
          (opsLen + 4 + 1 + 1 + 1 + 1) + 7 ≤ x) →
        (x < (hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS) + 2 * (1 + 2 * CS + q)) ∨
          (hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS) + 2 * (1 + 2 * CS + q)) + 2 *
          (1 + 3 * CS) ≤ x) → wm' x = wm x) := by
  intro _
  dsimp only [serialNumOps, serialArgsCap] at hOpsDisj hHpW hOpsHalf
  have hHalf_le : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h3_w : 3 < 2 ^ w := by calc 3 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hCs_w : CS + 2 < 2 ^ w := hHalf_w _ hCs_half
  have hW_w : L.W < 2 ^ w := hHalf_w _ hW_half
  have hRW1_w : (L.R - 1) * L.W < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hRW_w
  exact
  evalMemStmt_hPushSerialSeg4Core (R := R) (A := A) (Dc := Dc) hw 6 (nArgsE :=
    eAdd (eC 1) (eMul (eC 3) (eV dvSrCS)))
    (a0E := eAdd (eV dvSrGOff) (eAdd (eV dvSrCs) (eV dvSrCS)))
    (a1E := eAdd (eV dvSrGOff) (eV dvSrCs)) (a2E := eV dvSrGOff)
    (a3E := eAdd (eV dvSrGOff) (eMul (eAdd (eV dvSrW) (eC 1)) (eV dvSrCs)))
    (s0E := eV dvSrCs) (s3E := eV dvSrCs)
    (om := om) (rem := rem) (nArgsVal := 1 + 3 * CS)
    (countVal := (L.R - 1) * L.W - 1)
    (a0Val := L.gOff + (CS + 2) + CS) (a1Val := L.gOff + (CS + 2)) (a2Val := L.gOff)
    (a3Val := L.gOff + (L.W + 1) * (CS + 2))
    (s0Val := CS + 2) (s3Val := CS + 2)
    (hTagW := by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega)
    hw_lt hS.tagOff_eq hS.CS_eq hw_op v_ol v_hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨trivial, ⟨trivial, (dv200 h200)⟩⟩
    ⟨(dv200 h200),
      ⟨(dv200 h200), (dv200 h200)⟩⟩
    ⟨(dv200 h200), (dv200 h200)⟩
    (dv200 h200)
    ⟨(dv200 h200),
      ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩⟩
    (dv200 h200) (dv200 h200) (by omega)
    (fun hc0 k hk => by
      have hRW2 : 2 ≤ (L.R - 1) * L.W := by omega
      have h1RW : 2 ≤ L.R ∧ 1 ≤ L.W := by
        rcases Nat.eq_zero_or_pos (L.R - 1) with hr | hr
        · simp [hr] at hRW2
        · rcases Nat.eq_zero_or_pos L.W with hw0 | hw0
          · simp [hw0] at hRW2
          · omega
      have hW2_le : L.W + 2 ≤ L.R * L.W := by
        by_cases hR2 : L.R = 2
        · rw [hR2] at hRW2 ⊢; simp at hRW2; omega
        · have hR3 : 3 ≤ L.R := by omega
          calc L.W + 2 ≤ L.W + 2 * L.W := by nlinarith [h1RW.2]
            _ = 3 * L.W := by omega
            _ ≤ L.R * L.W := Nat.mul_le_mul_right _ hR3
      have hbl := srBase_le_prod CS L (L.W + 1) (by omega)
      have h2cs : 2 * (CS + 2) ≤ (L.W + 1) * (CS + 2) := Nat.mul_le_mul_right _ (by omega)
      unfold seg4Off; split_ifs <;> omega)
    (fun rem1 hrem1 => evalMemStmt_hSrCntRWSub1 hw h200 hw_lt hS hW_half hRW1_w hrem1)
    (fun wm' hfr => by
      have hS' := srHs_of wm hS wm' hfr
      exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
        evalHExpr_add (evalHExpr_const h1_w)
          (evalHExpr_mul (evalHExpr_const h3_w) (emit_eV hS'.CS_eq)
            (by omega) (by omega)) (by omega)⟩)
    (fun hc0 wm' hfr => by
      have hS' := srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 8)) hfr (by omega)
      have hRW2 : 2 ≤ (L.R - 1) * L.W := by omega
      have h1RW : 2 ≤ L.R ∧ 1 ≤ L.W := by
        rcases Nat.eq_zero_or_pos (L.R - 1) with hr | hr
        · simp [hr] at hRW2
        · rcases Nat.eq_zero_or_pos L.W with hw0 | hw0
          · simp [hw0] at hRW2
          · omega
      have : 2 ≤ L.R * L.W := by
        calc 2 ≤ 2 * 1 := by decide
          _ ≤ L.R * L.W := Nat.mul_le_mul h1RW.1 h1RW.2
      have hbl := srBase_le_prod CS L 1 (by omega)
      simp only [Nat.one_mul] at hbl
      exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, by
        simpa [Nat.add_assoc] using evalHExpr_add (emit_eV hS'.gOff_eq)
          (evalHExpr_add (emit_eV hS'.cs_eq) (emit_eV hS'.CS_eq) (by omega))
          (by omega)⟩)
    (fun hc0 wm' hfr => by
      have hS' := srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 8)) hfr (by omega)
      have hRW2 : 2 ≤ (L.R - 1) * L.W := by omega
      have h1RW : 2 ≤ L.R ∧ 1 ≤ L.W := by
        rcases Nat.eq_zero_or_pos (L.R - 1) with hr | hr
        · simp [hr] at hRW2
        · rcases Nat.eq_zero_or_pos L.W with hw0 | hw0
          · simp [hw0] at hRW2
          · omega
      have : 2 ≤ L.R * L.W := by
        calc 2 ≤ 2 * 1 := by decide
          _ ≤ L.R * L.W := Nat.mul_le_mul h1RW.1 h1RW.2
      have hbl := srBase_le_prod CS L 1 (by omega)
      simp only [Nat.one_mul] at hbl
      exact ⟨⟨trivial, trivial⟩, evalHExpr_add (emit_eV hS'.gOff_eq)
        (emit_eV hS'.cs_eq) (by omega)⟩)
    (fun hc0 wm' hfr => ⟨trivial, emit_eV (srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 8))
      hfr (by omega)).gOff_eq⟩)
    (fun hc0 wm' hfr => by
      have hS' := srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 8)) hfr (by omega)
      have hRW2 : 2 ≤ (L.R - 1) * L.W := by omega
      have h1RW : 2 ≤ L.R ∧ 1 ≤ L.W := by
        rcases Nat.eq_zero_or_pos (L.R - 1) with hr | hr
        · simp [hr] at hRW2
        · rcases Nat.eq_zero_or_pos L.W with hw0 | hw0
          · simp [hw0] at hRW2
          · omega
      have hW2_le : L.W + 2 ≤ L.R * L.W := by
        by_cases hR2 : L.R = 2
        · rw [hR2] at hRW2 ⊢; simp at hRW2; omega
        · have hR3 : 3 ≤ L.R := by omega
          calc L.W + 2 ≤ L.W + 2 * L.W := by nlinarith [h1RW.2]
            _ = 3 * L.W := by omega
            _ ≤ L.R * L.W := Nat.mul_le_mul_right _ hR3
      have := srBase_le_prod CS L (L.W + 1) (by omega)
      exact ⟨⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩,
        evalHExpr_add (emit_eV hS'.gOff_eq)
          (evalHExpr_mul (evalHExpr_add (emit_eV hS'.W_eq) (evalHExpr_const h1_w)
            (by omega)) (emit_eV hS'.cs_eq) (by omega) hCs_half) (by omega)⟩)
    (fun hc0 wm' hfr => ⟨trivial, emit_eV (srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 8))
      hfr (by omega)).cs_eq⟩)
    (fun hc0 wm' hfr => ⟨trivial, emit_eV (srSeg4S_of wm hS hc0 wm' (opsPtr + 7 * (opsLen + 8))
      hfr (by omega)).cs_eq⟩)
    hrem_k

private lemma serial_core_ops02 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff CS q opsPtr opsLen hp0 : ℕ} (L : SerialLayout)
    (hTagW : tagOff + 6 < 2 ^ w) (_hCS_half : 1 + 3 * CS + q < 2 ^ (w - 1))
    (hCs_half : CS + 2 < 2 ^ (w - 1)) (hW_half : L.W < 2 ^ (w - 1))
    (hRW_w : L.R * L.W < 2 ^ w) (hLayout_w : L.gOff + L.R * L.W * (CS + 2) < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + serialNumOps) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + serialArgsCap CS q < 2 ^ w) (hOpsHalf : opsLen + serialNumOps < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hS : SerialRegsOK tagOff CS q L wm)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : 3 * pushOpHdrCost w + 3000 * w + 7000 ≤ rem) :
    let baseR1v := L.gOff + (L.R - 1) * L.W * (CS + 2)
    let op0 : SymOp := .repeatBlock ((L.R - 1) * L.W) false (tagOff + 0)
      [(if (L.R - 1) * L.W = 0 then 0 else L.gOff + (CS + 1),
        if (L.R - 1) * L.W ≤ 1 then 0 else CS + 2)]
    let op1 : SymOp := .repeatBlock (if L.R = 0 then 0 else L.W) false (tagOff + 1)
      [(if (if L.R = 0 then 0 else L.W) = 0 then 0 else baseR1v + CS + 1,
        if (if L.R = 0 then 0 else L.W) ≤ 1 then 0 else CS + 2)]
    let op2 : SymOp := .repeatBlock (if L.R = 0 ∨ L.W = 0 then 0 else 1) false (tagOff + 1)
      [(if (if L.R = 0 ∨ L.W = 0 then 0 else 1) = 0 then 0 else L.gOff + CS,
        if (if L.R = 0 ∨ L.W = 0 then 0 else 1) ≤ 1 then 0 else 0)]
    ∃ w2 r2,
      (∀ (sTail : MemStmt) (wF : ℕ → ℕ) (rF : ℕ),
        evalMemStmt w R A u Dc sTail w2 om r2 = some (wF, om, rF) →
        evalMemStmt w R A u Dc
          (.seq (hPushSerial1Core 0 hSrCntRSub1W
              (eAdd (eV dvSrGOff) (eAdd (eV dvSrCS) (eC 1))) (eV dvSrCs))
          (.seq (hPushSerial1Core 1 hSrCntRPosW
              (eAdd srBaseR1E (eAdd (eV dvSrCS) (eC 1))) (eV dvSrCs))
          (.seq (hPushSerial1Core 1 hSrCntRWPos
              (eAdd (eV dvSrGOff) (eV dvSrCS)) (eC 0)) sTail))) wm om rem = some (wF, om, rF)) ∧
      rem - (3 * pushOpHdrCost w + 3000 * w + 7000) ≤ r2 ∧
      (∀ x, w2 x < 2 ^ w) ∧ SerialRegsOK tagOff CS q L w2 ∧ w2 dvS1OpsPtr = opsPtr ∧
      w2 dvS1OpsLen = opsLen + 3 ∧ w2 dvHeap = hp0 + 6 ∧
      SymOpMem w2 (opsPtr + 7 * (opsLen + 0)) op0 hp0 (hp0 + 6) ∧
      SymOpMem w2 (opsPtr + 7 * (opsLen + 1)) op1 hp0 (hp0 + 6) ∧
      SymOpMem w2 (opsPtr + 7 * (opsLen + 2)) op2 hp0 (hp0 + 6) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
          dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs,
          dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + 3) ≤ x) →
        (x < hp0 ∨ hp0 + 6 ≤ x) → w2 x = wm x) := by
  intro baseR1v op0 op1 op2
  dsimp only [serialNumOps, serialArgsCap] at hOpsDisj hHpW hOpsHalf
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h3_w : 3 < 2 ^ w := by calc 3 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h6_w : 6 < 2 ^ w := by calc 6 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hCS_w : CS < 2 ^ w := hHalf_w _ (by omega)
  have hCs_w : CS + 2 < 2 ^ w := hHalf_w _ hCs_half
  have hW_w : L.W < 2 ^ w := hHalf_w _ hW_half
  have hRW1_w : (L.R - 1) * L.W < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hRW_w
  have hCs_pos : 1 ≤ CS + 2 := by omega
  have hbase_le_prod : ∀ m, m < L.R * L.W →
      m * (CS + 2) + (CS + 2) ≤ L.R * L.W * (CS + 2) := fun m hm => by
    calc m * (CS + 2) + (CS + 2) = (m + 1) * (CS + 2) := by rw [Nat.add_one_mul]
      _ ≤ L.R * L.W * (CS + 2) := Nat.mul_le_mul_right _ hm
  have hs0 : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm' x = wm x) →
      SerialRegsOK tagOff CS q L wm' := fun wm' hfr =>
    serialRegsOK_of_frame hS fun x hx => hfr x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [dvTmp1, dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr, dvSrCS,
              dvSrQ, dvSrCs])
  -- Op 0: serialLbFalseCon
  obtain ⟨w0, r0, e0, hr0, v0_ol, v0_hp, op0_mem, fr0⟩ :=
    evalMemStmt_hPushSerial1Core (R := R) (A := A) (Dc := Dc) hw 0
      (a0E := eAdd (eV dvSrGOff) (eAdd (eV dvSrCS) (eC 1))) (s0E := eV dvSrCs)
      (hTagW := by omega) (by omega) (om := om) (rem := rem)
      (by omega) hOps200 (by omega) (by omega)
      hwm hS.tagOff_eq hOP hOL hHp (by decide) (by decide)
      ⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩
      (dv200 h200) hRW1_w
      (fun rem1 hrem1 => evalMemStmt_hSrCntRSub1W hw h200 hwm hS hW_half hRW1_w hrem1)
      (fun hc0 wm' hfr => by
        have hS' := hs0 wm' hfr
        have h1R : 2 ≤ L.R ∧ 1 ≤ L.W := by
          rcases Nat.eq_zero_or_pos (L.R - 1) with hr | hr
          · simp [hr] at hc0
          · rcases Nat.eq_zero_or_pos L.W with hw0 | hw0
            · simp [hw0] at hc0
            · omega
        have hlt_all : L.gOff + (CS + 1) < L.gOff + L.R * L.W * (CS + 2) := by
          have : 1 ≤ L.R * L.W := Nat.mul_pos (by omega) h1R.2
          have := hbase_le_prod 0 this; omega
        refine ⟨⟨trivial, ⟨trivial, trivial⟩⟩, evalHExpr_add (emit_eV hS'.gOff_eq)
          (evalHExpr_add (emit_eV hS'.CS_eq) (evalHExpr_const h1_w) (by omega))
          (by omega)⟩)
      (fun _ wm' hfr => by
        have hS' := serialRegsOK_of_frame hS fun x hx => hfr x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [dvTmp1, dvSrA0, dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr,
                  dvSrCS, dvSrQ, dvSrCs])
        exact ⟨trivial, emit_eV hS'.cs_eq⟩)
      (by dsimp only [s1PushSerial1Cost, hExprCost] at hrem ⊢; omega)
  have hw0_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om w0 om r0 e0 hwm).2
  have hkeep0 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
      dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs,
      dvS1OpsLen, dvHeap] → (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + 1) ≤ x) →
      (x < hp0 ∨ hp0 + 2 ≤ x) → w0 x = wm x := fun x hx hn hdo hdh =>
    fr0 x hx (fun h =>
      hn (mem_sub_all h))
      (hdo.imp id fun h => by omega) hdh
  have hS0 : SerialRegsOK tagOff CS q L w0 := serialRegsOK_of_frame hS fun x hx =>
    hkeep0 x (by have := dvSr_bounds hx; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvSrA0, dvSrA1, dvSrA2,
              dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs, dvS1OpsLen, dvHeap,
              dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr, dvSrCS, dvSrQ, dvSrCs])
      (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    dsimp [dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr, dvSrCS,
                      dvSrQ, dvSrCs] <;> omega))
      (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    dsimp [dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr, dvSrCS,
                      dvSrQ, dvSrCs] <;> omega))
  -- Simplify helper for SerialRegsOK after push steps
  have hSerFrame : ∀ (wmA wmB : ℕ → ℕ) (opI hpLo hpHi : ℕ),
      SerialRegsOK tagOff CS q L wmA → 200 ≤ opI → opI ≤ hpLo →
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
          dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs,
          dvS1OpsLen, dvHeap] → (x < opI ∨ opI + 7 ≤ x) → (x < hpLo ∨ hpHi ≤ x) →
        wmB x = wmA x) →
      SerialRegsOK tagOff CS q L wmB := by
    intro wmA wmB opI hpLo hpHi hSA hop hle hfr
    exact serialRegsOK_of_frame hSA fun x hx =>
      hfr x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvSrA0, dvSrA1, dvSrA2,
                dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs, dvS1OpsLen, dvHeap,
                dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr, dvSrCS, dvSrQ, dvSrCs])
        (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      dsimp [dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr, dvSrCS,
                        dvSrQ, dvSrCs] <;> omega))
        (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      dsimp [dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr, dvSrCS,
                        dvSrQ, dvSrCs] <;> omega))
  have hOpPtr_of : ∀ (wmA : ℕ → ℕ), wmA dvS1OpsPtr = opsPtr →
      ∀ (wmB : ℕ → ℕ) (opI hpLo hpHi : ℕ), 200 ≤ opI → opI ≤ hpLo →
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
          dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs,
          dvS1OpsLen, dvHeap] → (x < opI ∨ opI + 7 ≤ x) → (x < hpLo ∨ hpHi ≤ x) →
        wmB x = wmA x) →
      wmB dvS1OpsPtr = opsPtr := fun wmA hA wmB opI hpLo hpHi hop hle hfr =>
    (hfr dvS1OpsPtr (by decide) (by decide) (Or.inl (by dsimp [dvS1OpsPtr]; omega))
      (Or.inl (by dsimp [dvS1OpsPtr]; omega))).trans hA
  have hw0_op : w0 dvS1OpsPtr = opsPtr :=
    hOpPtr_of wm hOP w0 (opsPtr + 7 * opsLen) hp0 (hp0 + 2) (by omega)
      (by omega) (fun x hx hn hdo hdh =>
      fr0 x hx (fun h =>
        hn (mem_sub_all h)) hdo hdh)
  -- Op 1: serialLbTrueCon
  obtain ⟨w1, r1, e1, hr1, v1_ol, v1_hp, op1_mem, fr1⟩ :=
    evalMemStmt_hPushSerial1Core (R := R) (A := A) (Dc := Dc) hw 1
      (a0E := eAdd
        (eAdd (eV dvSrGOff) (eMul (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) (eV dvSrCs)))
        (eAdd (eV dvSrCS) (eC 1))) (s0E := eV dvSrCs)
      (hTagW := by omega) (by omega) (om := om) (rem := r0)
      (by omega) (by omega) (by omega)
      (by omega)
      hw0_lt hS0.tagOff_eq hw0_op v0_ol v0_hp (by decide) (by decide)
      ⟨⟨(dv200 h200),
          ⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
            (dv200 h200)⟩⟩,
        ⟨(dv200 h200), trivial⟩⟩
      (dv200 h200) (by split_ifs <;> omega)
      (fun rem1 hrem1 => evalMemStmt_hSrCntRPosW hw h200 hw0_lt hS0 hrem1)
      (fun hc0 wm' hfr => by
        have hS' := serialRegsOK_of_frame hS0 fun x hx =>
          hfr x (by have := dvSr_bounds hx; omega)
            (by have := dvSr_bounds hx; dsimp [dvTmp1]; omega)
        have h1RW : 1 ≤ L.R ∧ 1 ≤ L.W := by split_ifs at hc0 with hr <;> omega
        have hlt_rw : (L.R - 1) * L.W < L.R * L.W := by
          have : (L.R - 1) * L.W + L.W = L.R * L.W := by
            rw [← Nat.succ_mul]; congr 1; omega
          omega
        have hlt_all := hbase_le_prod _ hlt_rw
        have hb1 : (L.R - 1) * L.W * (CS + 2) < L.R * L.W * (CS + 2) := by omega
        have heB : evalHExpr w R A Dc wm'
            (eAdd (eV dvSrGOff) (eMul (eMul (eSub (eV dvSrR) (eC 1)) (eV dvSrW)) (eV dvSrCs))) =
            some (L.gOff + (L.R - 1) * L.W * (CS + 2)) :=
          evalHExpr_add (emit_eV hS'.gOff_eq)
            (evalHExpr_mul (evalHExpr_mul (evalHExpr_sub (emit_eV hS'.R_eq)
              (evalHExpr_const h1_w)
              (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right L.R h1RW.2) hRW_w) h1_w h1RW.1)
              (emit_eV hS'.W_eq) hRW1_w hW_half)
              (emit_eV hS'.cs_eq) (by omega) hCs_half) (by omega)
        refine ⟨⟨⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩, ⟨trivial, trivial⟩⟩,
          evalHExpr_add heB (evalHExpr_add (emit_eV hS'.CS_eq) (evalHExpr_const h1_w)
            (by omega)) (by omega)⟩)
      (fun _ wm' hfr => by
        have hS' := serialRegsOK_of_frame hS0 fun x hx => hfr x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [dvTmp1, dvSrA0, dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr,
                  dvSrCS, dvSrQ, dvSrCs])
        exact ⟨trivial, emit_eV hS'.cs_eq⟩)
      (rem_step_ok hrem hr0
        (by
          dsimp only [s1PushSerial1Cost, hExprCost]
          linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w,
            Nat.zero_le w]))
  have hw1_lt := (evalMemStmt_props w R A u Dc (by omega) r0 _ w0 om w1 om r1 e1 hw0_lt).2
  have hS1 := hSerFrame w0 w1 (opsPtr + 7 * (opsLen + 1)) (hp0 + 2) (hp0 + 4) hS0
    (by omega) (by omega) (fun x hx hn hdo hdh =>
      fr1 x hx (fun h =>
        hn (mem_sub_all h)) hdo hdh)
  have hw1_op := hOpPtr_of w0 hw0_op w1 (opsPtr + 7 * (opsLen + 1)) (hp0 + 2) (hp0 + 4)
    (by omega) (by omega) (fun x hx hn hdo hdh =>
      fr1 x hx (fun h =>
        hn (mem_sub_all h)) hdo hdh)
  -- Op 2: serialFcHeadCon
  obtain ⟨w2, r2, e2, hr2, v2_ol, v2_hp, op2_mem, fr2⟩ :=
    evalMemStmt_hPushSerial1Core (R := R) (A := A) (Dc := Dc) hw 1 (a0E :=
      eAdd (eV dvSrGOff) (eV dvSrCS)) (s0E := eC 0)
      (hTagW := by omega) (by omega) (om := om) (rem := r1)
      (by omega) (by omega) (by omega)
      (by omega)
      hw1_lt hS1.tagOff_eq hw1_op v1_ol v1_hp (by decide) (by decide)
      ⟨(dv200 h200), (dv200 h200)⟩ trivial
      (by split_ifs <;> omega)
      (fun rem1 hrem1 => evalMemStmt_hSrCntRWPos hw h200 hw1_lt hS1 hrem1)
      (fun hc0 wm' hfr => by
        have hS' := serialRegsOK_of_frame hS1 fun x hx => hfr x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [dvTmp1, dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr,
                  dvSrCS, dvSrQ, dvSrCs])
        have h1RW : 1 ≤ L.R ∧ 1 ≤ L.W := by split_ifs at hc0 <;> omega
        have : 1 ≤ L.R * L.W := Nat.mul_pos h1RW.1 h1RW.2
        have := hbase_le_prod 0 this
        exact ⟨⟨trivial, trivial⟩, evalHExpr_add (emit_eV hS'.gOff_eq)
          (emit_eV hS'.CS_eq) (by omega)⟩)
      (fun _ _ _ => ⟨trivial, emit_eC (dvLt h200)⟩)
      (by dsimp only [s1PushSerial1Cost, hExprCost] at hrem hr0 hr1 ⊢; omega)
  have hw2_lt := (evalMemStmt_props w R A u Dc (by omega) r1 _ w1 om w2 om r2 e2 hw1_lt).2
  have hS2 := hSerFrame w1 w2 (opsPtr + 7 * (opsLen + 2)) (hp0 + 4) (hp0 + 6) hS1
    (by omega) (by omega) (fun x hx hn hdo hdh =>
      fr2 x hx (fun h =>
        hn (mem_sub_all h)) hdo hdh)
  have hw2_op := hOpPtr_of w1 hw1_op w2 (opsPtr + 7 * (opsLen + 2)) (hp0 + 4) (hp0 + 6)
    (by omega) (by omega) (fun x hx hn hdo hdh =>
      fr2 x hx (fun h =>
        hn (mem_sub_all h)) hdo hdh)
  have hk12 : ∀ x, 200 ≤ x → (x < opsPtr + 7 * (opsLen + 2) ∨
      opsPtr + 7 * (opsLen + 2) + 7 ≤ x) → (x < hp0 + 4 ∨ hp0 + 6 ≤ x) → w2 x = w1 x :=
    fun x hx ho hh => fr2 x (by omega) (not_mem_of_200 (by decide) hx) ho hh
  have hk02 : ∀ x, 200 ≤ x → (x < opsPtr + 7 * (opsLen + 1) ∨
      opsPtr + 7 * (opsLen + 3) ≤ x) → (x < hp0 + 2 ∨ hp0 + 6 ≤ x) → w2 x = w0 x :=
    fun x hx ho hh => (hk12 x hx (by omega) (by omega)).trans
      (fr1 x (by omega) (not_mem_of_200 (by decide) hx) (by omega) (by omega))
  have hm0_0 : SymOpMem w0 (opsPtr + 7 * (opsLen + 0)) op0 hp0 (hp0 + 2) := by
    simpa [op0] using op0_mem
  have hm0 : SymOpMem w2 (opsPtr + 7 * (opsLen + 0)) op0 hp0 (hp0 + 6) :=
    symOpMem_mono le_rfl (by omega) (symOpMem_frame hm0_0
      (fun x _ _ => hk02 x (by omega) (Or.inl (by omega)) (Or.inl (by omega)))
      (fun x _ _ => hk02 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))))
  have hm1_1 : SymOpMem w1 (opsPtr + 7 * (opsLen + 1)) op1 (hp0 + 2) (hp0 + 4) := by
    simpa [op1, baseR1v, Nat.add_assoc] using op1_mem
  have hm1 : SymOpMem w2 (opsPtr + 7 * (opsLen + 1)) op1 hp0 (hp0 + 6) :=
    symOpMem_mono (by omega) (by omega) (symOpMem_frame hm1_1
      (fun x _ _ => hk12 x (by omega) (Or.inl (by omega)) (Or.inl (by omega)))
      (fun x _ _ => hk12 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))))
  have hm2_2 : SymOpMem w2 (opsPtr + 7 * (opsLen + 2)) op2 (hp0 + 4) (hp0 + 6) := by
    simpa [op2] using op2_mem
  have hm2 : SymOpMem w2 (opsPtr + 7 * (opsLen + 2)) op2 hp0 (hp0 + 6) :=
    symOpMem_mono (by omega) le_rfl hm2_2
  refine ⟨w2, r2, fun sTail wF rF hs =>
      hMemStmt_seq_eq (by omega) hwm e0 (hMemStmt_seq_eq (by omega) hw0_lt e1
        (hMemStmt_seq_eq (by omega) hw1_lt e2 hs)),
    rem_sub3 hr0 hr1 hr2
      (by dsimp only [s1PushSerial1Cost, hExprCost]; linarith only [Nat.zero_le w]),
    hw2_lt, hS2, hw2_op, by omega, by omega, hm0, hm1, hm2, fun x hx hn hdo hdh => ?_⟩
  exact (fr2 x hx (fun h => hn (mem_sub_all h)) (by omega) (by omega)).trans
    ((fr1 x hx (fun h => hn (mem_sub_all h)) (by omega) (by omega)).trans
      (hkeep0 x hx hn (by omega) (by omega)))

private lemma serial_core_ops34 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff CS q opsPtr opsLen hp0 : ℕ} (L : SerialLayout)
    (hTagW : tagOff + 6 < 2 ^ w) (_hCS_half : 1 + 3 * CS + q < 2 ^ (w - 1))
    (hCs_half : CS + 2 < 2 ^ (w - 1)) (hW_half : L.W < 2 ^ (w - 1))
    (hRW_w : L.R * L.W < 2 ^ w) (hLayout_w : L.gOff + L.R * L.W * (CS + 2) < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + serialNumOps) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + serialArgsCap CS q < 2 ^ w) (hOpsHalf : opsLen + serialNumOps < 2 ^ (w - 1))
    {w2 om : ℕ → ℕ} (hw2_lt : ∀ x, w2 x < 2 ^ w) (hS2 : SerialRegsOK tagOff CS q L w2)
    (hw2_op : w2 dvS1OpsPtr = opsPtr) (v2_ol : w2 dvS1OpsLen = opsLen + 3)
    (v2_hp : w2 dvHeap = hp0 + 6)
    {r2 : ℕ} (hrem : 2 * pushOpHdrCost w + 2000 * w + 5000 ≤ r2) :
    let op3 : SymOp := .repeatBlock (if L.R = 0 then 0 else L.W - 1) false (tagOff + 0)
      [(if (if L.R = 0 then 0 else L.W - 1) = 0 then 0 else L.gOff + (CS + 2) + CS,
        if (if L.R = 0 then 0 else L.W - 1) ≤ 1 then 0 else CS + 2)]
    let op4 : SymOp := .repeatBlock ((L.R - 1) * L.W) false (tagOff + 2)
      [(if (L.R - 1) * L.W = 0 then 0 else L.gOff + CS,
        if (L.R - 1) * L.W ≤ 1 then 0 else CS + 2),
       (if (L.R - 1) * L.W = 0 then 0 else L.gOff + L.W * (CS + 2) + CS,
        if (L.R - 1) * L.W ≤ 1 then 0 else CS + 2)]
    ∃ w4 r4,
      (∀ (sTail : MemStmt) (wF : ℕ → ℕ) (rF : ℕ),
        evalMemStmt w R A u Dc sTail w4 om r4 = some (wF, om, rF) →
        evalMemStmt w R A u Dc
          (.seq (hPushSerial1Core 0 hSrCntRPosWSub1
              (eAdd (eV dvSrGOff) (eAdd (eV dvSrCs) (eV dvSrCS))) (eV dvSrCs))
          (.seq (hPushSerial2Core 2 hSrCntRSub1W
              (eAdd (eV dvSrGOff) (eV dvSrCS))
              (eAdd (eV dvSrGOff) (eAdd (eMul (eV dvSrW) (eV dvSrCs)) (eV dvSrCS)))
              (eV dvSrCs)) sTail)) w2 om r2 = some (wF, om, rF)) ∧
      r2 - (2 * pushOpHdrCost w + 2000 * w + 5000) ≤ r4 ∧
      (∀ x, w4 x < 2 ^ w) ∧ SerialRegsOK tagOff CS q L w4 ∧ w4 dvS1OpsPtr = opsPtr ∧
      w4 dvS1OpsLen = opsLen + 4 + 1 ∧ w4 dvHeap = hp0 + 12 ∧
      SymOpMem w4 (opsPtr + 7 * (opsLen + 3)) op3 hp0 (hp0 + 12) ∧
      SymOpMem w4 (opsPtr + 7 * (opsLen + 4)) op4 hp0 (hp0 + 12) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
          dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs,
          dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * (opsLen + 3) ∨ opsPtr + 7 * (opsLen + 5) ≤ x) →
        (x < hp0 + 6 ∨ hp0 + 12 ≤ x) → w4 x = w2 x) := by
  intro op3 op4
  dsimp only [serialNumOps, serialArgsCap] at hOpsDisj hHpW hOpsHalf
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hCS_w : CS < 2 ^ w := hHalf_w _ (by omega)
  have hCs_w : CS + 2 < 2 ^ w := hHalf_w _ hCs_half
  have hW_w : L.W < 2 ^ w := hHalf_w _ hW_half
  have hRW1_w : (L.R - 1) * L.W < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hRW_w
  -- Op 3: serialFcRow0Con
  obtain ⟨w3, r3, e3, hr3, v3_ol, v3_hp, op3_mem, fr3⟩ :=
    evalMemStmt_hPushSerial1Core (R := R) (A := A) (Dc := Dc) hw 0
      (a0E := eAdd (eV dvSrGOff) (eAdd (eV dvSrCs) (eV dvSrCS))) (s0E := eV dvSrCs)
      (hTagW := by omega) (by omega) (om := om) (rem := r2)
      (by omega) (by omega) (by omega)
      (by omega)
      hw2_lt hS2.tagOff_eq hw2_op v2_ol v2_hp (by decide) (by decide)
      ⟨(dv200 h200),
        ⟨(dv200 h200), (dv200 h200)⟩⟩
      (dv200 h200) (by split_ifs <;> omega)
      (fun rem1 hrem1 => evalMemStmt_hSrCntRPosWSub1 hw h200 hw2_lt hS2 hrem1)
      (fun hc0 wm' hfr => by
        have hS' := serialRegsOK_of_frame hS2 fun x hx => hfr x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [dvTmp1, dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr,
                  dvSrCS, dvSrQ, dvSrCs])
        have h1RW : 1 ≤ L.R ∧ 2 ≤ L.W := by split_ifs at hc0 <;> omega
        have : 2 ≤ L.R * L.W := by
          calc 2 ≤ 1 * 2 := by decide
            _ ≤ L.R * L.W := Nat.mul_le_mul h1RW.1 h1RW.2
        have := srBase_le_prod CS L 1 (by omega)
        exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, evalHExpr_add (emit_eV hS'.gOff_eq)
          (evalHExpr_add (emit_eV hS'.cs_eq) (emit_eV hS'.CS_eq) (by omega))
          (by omega)⟩)
      (fun _ wm' hfr => by
        have hS' := serialRegsOK_of_frame hS2 fun x hx => hfr x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [dvTmp1, dvSrA0, dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr,
                  dvSrCS, dvSrQ, dvSrCs])
        exact ⟨trivial, emit_eV hS'.cs_eq⟩)
      (by dsimp only [s1PushSerial1Cost, hExprCost] at hrem ⊢; omega)
  have hw3_lt := (evalMemStmt_props w R A u Dc (by omega) r2 _ w2 om w3 om r3 e3 hw2_lt).2
  have hS3 : SerialRegsOK tagOff CS q L w3 := serialRegsOK_of_frame hS2 fun x hx =>
    fr3 x (by have := dvSr_bounds hx; omega) (dvSr_not_mem hx)
      (Or.inl (by have := dvSr_bounds hx; omega)) (Or.inl (by have := dvSr_bounds hx; omega))
  have hw3_op : w3 dvS1OpsPtr = opsPtr :=
    (fr3 _ (by decide) (by decide) (Or.inl (by dsimp [dvS1OpsPtr]; omega))
      (Or.inl (by dsimp [dvS1OpsPtr]; omega))).trans hw2_op
  -- Op 4: serialFcPropCon
  obtain ⟨w4, r4, e4, hr4, v4_ol, v4_hp, op4_mem, fr4⟩ :=
    evalMemStmt_hPushSerial2Core (R := R) (A := A) (Dc := Dc) hw 2 (a0E :=
      eAdd (eV dvSrGOff) (eV dvSrCS))
      (a1E := eAdd (eV dvSrGOff) (eAdd (eMul (eV dvSrW) (eV dvSrCs)) (eV dvSrCS)))
      (s0E := eV dvSrCs) (hTagW := by omega) (by omega) (om := om) (rem := r3)
      (by omega) (by omega) (by omega)
      (by omega)
      hw3_lt hS3.tagOff_eq hw3_op v3_ol v3_hp (by decide) (by decide) (by decide)
      ⟨(dv200 h200), (dv200 h200)⟩
      ⟨(dv200 h200),
        ⟨⟨(dv200 h200), (dv200 h200)⟩,
          (dv200 h200)⟩⟩
      (dv200 h200) hRW1_w
      (fun rem1 hrem1 => evalMemStmt_hSrCntRSub1W hw h200 hw3_lt hS3 hW_half hRW1_w hrem1)
      (fun hc0 wm' hfr => by
        have hS' := serialRegsOK_of_frame hS3 fun x hx => hfr x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [dvTmp1, dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr,
                  dvSrCS, dvSrQ, dvSrCs])
        have h1R : 2 ≤ L.R ∧ 1 ≤ L.W := by
          rcases Nat.eq_zero_or_pos (L.R - 1) with hr | hr
          · simp [hr] at hc0
          · rcases Nat.eq_zero_or_pos L.W with hw0 | hw0
            · simp [hw0] at hc0
            · omega
        have := srBase_le_prod CS L 0 (Nat.mul_pos (by omega) h1R.2)
        exact ⟨⟨trivial, trivial⟩, evalHExpr_add (emit_eV hS'.gOff_eq)
          (emit_eV hS'.CS_eq) (by omega)⟩)
      (fun hc0 wm' hfr => by
        have hS' := serialRegsOK_of_frame hS3 fun x hx => hfr x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [dvTmp1, dvSrA0, dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr,
                  dvSrCS, dvSrQ, dvSrCs])
        have h1R : 2 ≤ L.R ∧ 1 ≤ L.W := by
          rcases Nat.eq_zero_or_pos (L.R - 1) with hr | hr
          · simp [hr] at hc0
          · rcases Nat.eq_zero_or_pos L.W with hw0 | hw0
            · simp [hw0] at hc0
            · omega
        have hW_lt : L.W < L.R * L.W := by
          calc L.W = 1 * L.W := (Nat.one_mul _).symm
            _ < 2 * L.W := by omega
            _ ≤ L.R * L.W := Nat.mul_le_mul_right _ h1R.1
        have := srBase_le_prod CS L L.W hW_lt
        exact ⟨⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩,
          evalHExpr_add (emit_eV hS'.gOff_eq)
            (evalHExpr_add (evalHExpr_mul (emit_eV hS'.W_eq)
              (emit_eV hS'.cs_eq) (by omega) hCs_half)
              (emit_eV hS'.CS_eq) (by omega)) (by omega)⟩)
      (fun _ wm' hfr => by
        have hS' := serialRegsOK_of_frame hS3 fun x hx => hfr x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [dvTmp1, dvSrA0, dvSrA1, dvSrTagOff, dvSrR, dvSrW, dvSrGOff, dvSrInOff,
                  dvSrInStr, dvSrCS, dvSrQ, dvSrCs])
        exact ⟨trivial, emit_eV hS'.cs_eq⟩)
      (by
        dsimp only [s1PushSerial1Cost, s1PushSerial2Cost, hExprCost]
          at hrem hr3 ⊢
        omega)
  have hw4_lt := (evalMemStmt_props w R A u Dc (by omega) r3 _ w3 om w4 om r4 e4 hw3_lt).2
  have hS4 : SerialRegsOK tagOff CS q L w4 := serialRegsOK_of_frame hS3 fun x hx =>
    fr4 x (by have := dvSr_bounds hx; omega) (dvSr_not_mem hx)
      (Or.inl (by have := dvSr_bounds hx; omega)) (Or.inl (by have := dvSr_bounds hx; omega))
  have hw4_op : w4 dvS1OpsPtr = opsPtr :=
    (fr4 _ (by decide) (by decide) (Or.inl (by dsimp [dvS1OpsPtr]; omega))
      (Or.inl (by dsimp [dvS1OpsPtr]; omega))).trans hw3_op
  have hk34 : ∀ x, 200 ≤ x → (x < opsPtr + 7 * (opsLen + 4) ∨
      opsPtr + 7 * (opsLen + 4) + 7 ≤ x) → (x < hp0 + 8 ∨ hp0 + 12 ≤ x) → w4 x = w3 x :=
    fun x hx ho hh => fr4 x (by omega) (not_mem_of_200 (by decide) hx) ho hh
  have hm3_3 : SymOpMem w3 (opsPtr + 7 * (opsLen + 3)) op3 (hp0 + 6) (hp0 + 8) := by
    simpa [op3, Nat.add_assoc] using op3_mem
  have hm3 : SymOpMem w4 (opsPtr + 7 * (opsLen + 3)) op3 hp0 (hp0 + 12) :=
    symOpMem_mono (by omega) (by omega) (symOpMem_frame hm3_3
      (fun x _ _ => hk34 x (by omega) (Or.inl (by omega)) (Or.inl (by omega)))
      (fun x _ _ => hk34 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))))
  have hm4_4 : SymOpMem w4 (opsPtr + 7 * (opsLen + 4)) op4 (hp0 + 8) (hp0 + 12) := by
    simpa [op4, Nat.add_assoc] using op4_mem
  have hm4 : SymOpMem w4 (opsPtr + 7 * (opsLen + 4)) op4 hp0 (hp0 + 12) :=
    symOpMem_mono (by omega) le_rfl hm4_4
  refine ⟨w4, r4, fun sTail wF rF hs =>
      hMemStmt_seq_eq (by omega) hw2_lt e3 (hMemStmt_seq_eq (by omega) hw3_lt e4 hs),
    rem_sub2 hr3 hr4
      (by
        dsimp only [s1PushSerial1Cost, s1PushSerial2Cost, hExprCost]
        linarith only [Nat.zero_le w]),
    hw4_lt, hS4, hw4_op, by omega, by omega, hm3, hm4, fun x hx hn hdo hdh => ?_⟩
  exact (fr4 x hx (fun h => hn (mem_sub_all h)) (by omega) (by omega)).trans
    (fr3 x hx (fun h => hn (mem_sub_all h)) (by omega) (by omega))

private lemma serial_core_hops {tagOff CS q opsPtr opsLen hp0 : ℕ}
    (F : SerialRule CS q) (L : SerialLayout)
    (hOps200 : 200 ≤ opsPtr) (hOpsDisj : opsPtr + 7 * (opsLen + serialNumOps) ≤ hp0)
    {w4 w5 w6 w7 w8 : ℕ → ℕ}
    (hm0 : SymOpMem w4 (opsPtr + 7 * (opsLen + 0))
      (.repeatBlock ((L.R - 1) * L.W) false (tagOff + 0)
        [(if (L.R - 1) * L.W = 0 then 0 else L.gOff + (CS + 1),
          if (L.R - 1) * L.W ≤ 1 then 0 else CS + 2)]) hp0 (hp0 + 12))
    (hm1 : SymOpMem w4 (opsPtr + 7 * (opsLen + 1))
      (.repeatBlock (if L.R = 0 then 0 else L.W) false (tagOff + 1)
        [(if (if L.R = 0 then 0 else L.W) = 0 then 0 else
            L.gOff + (L.R - 1) * L.W * (CS + 2) + CS + 1,
          if (if L.R = 0 then 0 else L.W) ≤ 1 then 0 else CS + 2)]) hp0 (hp0 + 12))
    (hm2 : SymOpMem w4 (opsPtr + 7 * (opsLen + 2))
      (.repeatBlock (if L.R = 0 ∨ L.W = 0 then 0 else 1) false (tagOff + 1)
        [(if (if L.R = 0 ∨ L.W = 0 then 0 else 1) = 0 then 0 else L.gOff + CS,
          if (if L.R = 0 ∨ L.W = 0 then 0 else 1) ≤ 1 then 0 else 0)]) hp0 (hp0 + 12))
    (hm3 : SymOpMem w4 (opsPtr + 7 * (opsLen + 3))
      (.repeatBlock (if L.R = 0 then 0 else L.W - 1) false (tagOff + 0)
        [(if (if L.R = 0 then 0 else L.W - 1) = 0 then 0 else L.gOff + (CS + 2) + CS,
          if (if L.R = 0 then 0 else L.W - 1) ≤ 1 then 0 else CS + 2)]) hp0 (hp0 + 12))
    (hm4 : SymOpMem w4 (opsPtr + 7 * (opsLen + 4))
      (.repeatBlock ((L.R - 1) * L.W) false (tagOff + 2)
        [(if (L.R - 1) * L.W = 0 then 0 else L.gOff + CS,
          if (L.R - 1) * L.W ≤ 1 then 0 else CS + 2),
         (if (L.R - 1) * L.W = 0 then 0 else L.gOff + L.W * (CS + 2) + CS,
          if (L.R - 1) * L.W ≤ 1 then 0 else CS + 2)]) hp0 (hp0 + 12))
    (op5_mem : SymOpMem w5 (opsPtr + 7 * (opsLen + 5))
      (.repeatBlock (if L.R = 0 ∨ L.W = 0 then 0 else 1) false (tagOff + 3)
        (List.ofFn fun j : Fin (1 + CS) =>
          (if (if L.R = 0 ∨ L.W = 0 then 0 else 1) = 0 then 0 else
            seg4Off (L.gOff + (L.R - 1) * L.W * (CS + 2) + CS + 1)
              (L.gOff + (L.R - 1) * L.W * (CS + 2)) 0 0 CS j.val,
           if (if L.R = 0 ∨ L.W = 0 then 0 else 1) ≤ 1 then 0 else
            if j.val < 1 + 2 * CS then 0 else 0)))
      (hp0 + 12) (hp0 + 12 + 2 * (1 + CS)))
    (op6_mem : SymOpMem w6 (opsPtr + 7 * (opsLen + 6))
      (.repeatBlock (if L.R = 0 then 0 else L.W - 1) false (tagOff + 4)
        (List.ofFn fun j : Fin (1 + 2 * CS) =>
          (if (if L.R = 0 then 0 else L.W - 1) = 0 then 0 else
            seg4Off (L.gOff + ((L.R - 1) * L.W + 1) * (CS + 2) + CS + 1)
              (L.gOff + ((L.R - 1) * L.W + 1) * (CS + 2))
              (L.gOff + (L.R - 1) * L.W * (CS + 2)) 0 CS j.val,
           if (if L.R = 0 then 0 else L.W - 1) ≤ 1 then 0 else
            if j.val < 1 + 2 * CS then CS + 2 else CS + 2)))
      (hp0 + 12 + 2 * (1 + CS)) (hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS)))
    (op7_mem : SymOpMem w7 (opsPtr + 7 * (opsLen + 7))
      (.repeatBlock (if L.W = 0 then 0 else L.R - 1) false (tagOff + 5)
        (List.ofFn fun j : Fin (1 + 2 * CS + q) =>
          (if (if L.W = 0 then 0 else L.R - 1) = 0 then 0 else
            seg4Off (L.gOff + CS) L.gOff (L.gOff + L.W * (CS + 2)) L.inOff CS j.val,
           if (if L.W = 0 then 0 else L.R - 1) ≤ 1 then 0 else
            if j.val < 1 + 2 * CS then L.W * (CS + 2) else L.inStr)))
      (hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS))
      (hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS) + 2 * (1 + 2 * CS + q)))
    (op8_mem : SymOpMem w8 (opsPtr + 7 * (opsLen + 8))
      (.repeatBlock ((L.R - 1) * L.W - 1) false (tagOff + 6)
        (List.ofFn fun j : Fin (1 + 3 * CS) =>
          (if (L.R - 1) * L.W - 1 = 0 then 0 else
            seg4Off (L.gOff + (CS + 2) + CS) (L.gOff + (CS + 2)) L.gOff
              (L.gOff + (L.W + 1) * (CS + 2)) CS j.val,
           if (L.R - 1) * L.W - 1 ≤ 1 then 0 else
            if j.val < 1 + 2 * CS then CS + 2 else CS + 2)))
      (hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS) + 2 * (1 + 2 * CS + q))
      (hp0 + serialArgsCap CS q))
    (hk5 : ∀ x, 200 ≤ x → (x < opsPtr + 7 * (opsLen + 5) ∨ opsPtr + 7 * (opsLen + 6) ≤ x) →
      (x < hp0 + 12 ∨ hp0 + 12 + 2 * (1 + CS) ≤ x) → w5 x = w4 x)
    (hk6 : ∀ x, 200 ≤ x → (x < opsPtr + 7 * (opsLen + 6) ∨ opsPtr + 7 * (opsLen + 7) ≤ x) →
      (x < hp0 + 12 + 2 * (1 + CS) ∨ hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS) ≤ x) →
      w6 x = w5 x)
    (hk7 : ∀ x, 200 ≤ x → (x < opsPtr + 7 * (opsLen + 7) ∨ opsPtr + 7 * (opsLen + 8) ≤ x) →
      (x < hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS) ∨
        hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS) + 2 * (1 + 2 * CS + q) ≤ x) → w7 x = w6 x)
    (hk8 : ∀ x, 200 ≤ x → (x < opsPtr + 7 * (opsLen + 8) ∨ opsPtr + 7 * (opsLen + 9) ≤ x) →
      (x < hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS) + 2 * (1 + 2 * CS + q) ∨
        hp0 + serialArgsCap CS q ≤ x) → w8 x = w7 x) :
    let ops := (serialCons CS q F L).map fun C => (C.shiftTag tagOff).toSymOp
    SymOpsMem w8 (opsPtr + 7 * opsLen) hp0 (hp0 + serialArgsCap CS q) ops := by
  intro ops
  dsimp only [serialNumOps] at hOpsDisj
  let p6 := hp0 + 12 + 2 * (1 + CS)
  let p7 := p6 + 2 * (1 + 2 * CS)
  let p8 := p7 + 2 * (1 + 2 * CS + q)
  let hpEnd := hp0 + serialArgsCap CS q
  have hpe : hpEnd = hp0 + 20 + 16 * CS + 2 * q := by dsimp only [hpEnd, serialArgsCap]; omega
  have hk78 : ∀ x, 200 ≤ x → (x < opsPtr + 7 * (opsLen + 8) ∨ hp0 ≤ x) → x < p8 →
      w8 x = w7 x := fun x hx h1 h2 => hk8 x hx (by rcases h1 with h | h <;> omega) (Or.inl h2)
  have hk68 : ∀ x, 200 ≤ x → (x < opsPtr + 7 * (opsLen + 7) ∨ hp0 ≤ x) → x < p7 →
      w8 x = w6 x := fun x hx h1 h2 => (hk78 x hx (by omega) (by dsimp only [p8]; omega)).trans
    (hk7 x hx (by rcases h1 with h | h <;> omega) (Or.inl h2))
  have hk58 : ∀ x, 200 ≤ x → (x < opsPtr + 7 * (opsLen + 6) ∨ hp0 ≤ x) → x < p6 →
      w8 x = w5 x := fun x hx h1 h2 => (hk68 x hx (by omega) (by dsimp only [p7]; omega)).trans
    (hk6 x hx (by rcases h1 with h | h <;> omega) (Or.inl h2))
  have hk48 : ∀ x, 200 ≤ x → (x < opsPtr + 7 * (opsLen + 5) ∨ hp0 ≤ x) → x < hp0 + 12 →
      w8 x = w4 x := fun x hx h1 h2 => (hk58 x hx (by omega) (by dsimp only [p6]; omega)).trans
    (hk5 x hx (by rcases h1 with h | h <;> omega) (Or.inl h2))
  rintro ⟨kv, hk⟩
  have hkl : ops.length = 9 := by simp [ops, serialCons]
  have hia : ∀ {α : Type} (p : Prop) [Decidable p] (f g : α → ℕ) (x : α),
      (if p then f else g) x = if p then f x else g x := fun _ _ _ _ _ => by split_ifs <;> rfl
  rw [show opsPtr + 7 * opsLen + 7 * kv = opsPtr + 7 * (opsLen + kv) by omega]
  change SymOpMem w8 (opsPtr + 7 * (opsLen + kv)) _ hp0 hpEnd
  rcases (by omega : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨
      kv = 5 ∨ kv = 6 ∨ kv = 7 ∨ kv = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 : SymOpMem w4 (opsPtr + 7 * (opsLen + 0)) (ops[0]'(by omega)) hp0 (hp0 + 12) := by
      simpa [ops, serialCons, serialLbFalseCon, mkSerialCon, FCon.shiftTag, FCon.toSymOp,
        serialNotCheck, serialCellSize, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, hia]
        using hm0
    exact symOpMem_mono le_rfl (by omega) (symOpMem_frame h0
      (fun x _ _ => hk48 x (by omega) (Or.inl (by omega)) (by omega))
      (fun x _ _ => hk48 x (by omega) (Or.inr (by omega)) (by omega)))
  · have h1 : SymOpMem w4 (opsPtr + 7 * (opsLen + 1)) (ops[1]'(by omega)) hp0 (hp0 + 12) := by
      simpa [ops, serialCons, serialLbTrueCon, mkSerialCon, FCon.shiftTag, FCon.toSymOp,
        serialIdCheck, serialCellSize, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, hia]
        using hm1
    exact symOpMem_mono le_rfl (by omega) (symOpMem_frame h1
      (fun x _ _ => hk48 x (by omega) (Or.inl (by omega)) (by omega))
      (fun x _ _ => hk48 x (by omega) (Or.inr (by omega)) (by omega)))
  · have h2 : SymOpMem w4 (opsPtr + 7 * (opsLen + 2)) (ops[2]'(by omega)) hp0 (hp0 + 12) := by
      simpa [ops, serialCons, serialFcHeadCon, mkSerialCon, FCon.shiftTag, FCon.toSymOp,
        serialIdCheck, Nat.add_comm, hia] using hm2
    exact symOpMem_mono le_rfl (by omega) (symOpMem_frame h2
      (fun x _ _ => hk48 x (by omega) (Or.inl (by omega)) (by omega))
      (fun x _ _ => hk48 x (by omega) (Or.inr (by omega)) (by omega)))
  · have h3 : SymOpMem w4 (opsPtr + 7 * (opsLen + 3)) (ops[3]'(by omega)) hp0 (hp0 + 12) := by
      simpa [ops, serialCons, serialFcRow0Con, mkSerialCon, FCon.shiftTag, FCon.toSymOp,
        serialNotCheck, serialCellSize, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, hia]
        using hm3
    exact symOpMem_mono le_rfl (by omega) (symOpMem_frame h3
      (fun x _ _ => hk48 x (by omega) (Or.inl (by omega)) (by omega))
      (fun x _ _ => hk48 x (by omega) (Or.inr (by omega)) (by omega)))
  · have h4 : SymOpMem w4 (opsPtr + 7 * (opsLen + 4)) (ops[4]'(by omega)) hp0 (hp0 + 12) := by
      simpa [ops, serialCons, serialFcPropCon, mkSerialCon, FCon.shiftTag, FCon.toSymOp,
        serialEqCheck, serialCellSize, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
        hia] using hm4
    exact symOpMem_mono le_rfl (by omega) (symOpMem_frame h4
      (fun x _ _ => hk48 x (by omega) (Or.inl (by omega)) (by omega))
      (fun x _ _ => hk48 x (by omega) (Or.inr (by omega)) (by omega)))
  · have hop5 : ops[5]'(by omega) =
        .repeatBlock (if L.R = 0 ∨ L.W = 0 then 0 else 1) false (tagOff + 3)
          (List.ofFn fun j : Fin (1 + CS) =>
            (if (if L.R = 0 ∨ L.W = 0 then 0 else 1) = 0 then 0 else
              seg4Off (L.gOff + (L.R - 1) * L.W * (CS + 2) + CS + 1)
                (L.gOff + (L.R - 1) * L.W * (CS + 2)) 0 0 CS j.val,
             if (if L.R = 0 ∨ L.W = 0 then 0 else 1) ≤ 1 then 0 else
              if j.val < 1 + 2 * CS then 0 else 0)) := by
      simp only [ops, serialCons, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero,
        serialLastCol0Con, mkSerialCon, FCon.shiftTag, FCon.toSymOp, serialLastCol0Check,
        serialCellSize]
      congr 1; · omega
      refine list_ofFn_eq_of_eq rfl fun i hi => ?_
      split_ifs <;> simp [Nat.add_comm, Nat.add_left_comm]
    have h5 : SymOpMem w8 (opsPtr + 7 * (opsLen + 5)) (ops[5]'(by omega)) (hp0 + 12) p6 :=
      symOpMem_frame (hop5.symm ▸ op5_mem)
        (fun x _ _ => hk58 x (by omega) (Or.inl (by omega)) (by dsimp only [p6]; omega))
        (fun x _ _ => hk58 x (by omega) (Or.inr (by omega)) (by omega))
    exact symOpMem_mono (by omega) (by dsimp only [p6]; omega) h5
  · have hop6 : ops[6]'(by omega) =
        .repeatBlock (if L.R = 0 then 0 else L.W - 1) false (tagOff + 4)
          (List.ofFn fun j : Fin (1 + 2 * CS) =>
            (if (if L.R = 0 then 0 else L.W - 1) = 0 then 0 else
              seg4Off (L.gOff + ((L.R - 1) * L.W + 1) * (CS + 2) + CS + 1)
                (L.gOff + ((L.R - 1) * L.W + 1) * (CS + 2))
                (L.gOff + (L.R - 1) * L.W * (CS + 2)) 0 CS j.val,
             if (if L.R = 0 then 0 else L.W - 1) ≤ 1 then 0 else
              if j.val < 1 + 2 * CS then CS + 2 else CS + 2)) := by
      simp only [ops, serialCons, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero,
        serialLastRestCon, mkSerialCon, FCon.shiftTag, FCon.toSymOp, serialLastRestCheck,
        serialCellSize]
      congr 1; · omega
      refine list_ofFn_eq_of_eq (by omega) fun i hi => ?_
      split_ifs <;> simp [Nat.add_comm, Nat.add_left_comm]
    have h6 : SymOpMem w8 (opsPtr + 7 * (opsLen + 6)) (ops[6]'(by omega)) p6 p7 :=
      symOpMem_frame (hop6.symm ▸ op6_mem)
        (fun x _ _ => hk68 x (by omega) (Or.inl (by omega)) (by dsimp only [p7, p6]; omega))
        (fun x _ _ => hk68 x (by omega) (Or.inr (by dsimp only [p6] at *; omega)) (by omega))
    exact symOpMem_mono (by dsimp only [p6]; omega) (by dsimp only [p7, p6]; omega) h6
  · have hop7 : ops[7]'(by omega) =
        .repeatBlock (if L.W = 0 then 0 else L.R - 1) false (tagOff + 5)
          (List.ofFn fun j : Fin (1 + 2 * CS + q) =>
            (if (if L.W = 0 then 0 else L.R - 1) = 0 then 0 else
              seg4Off (L.gOff + CS) L.gOff (L.gOff + L.W * (CS + 2)) L.inOff CS j.val,
             if (if L.W = 0 then 0 else L.R - 1) ≤ 1 then 0 else
              if j.val < 1 + 2 * CS then L.W * (CS + 2) else L.inStr)) := by
      simp only [ops, serialCons, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero,
        serialCol0Con, mkSerialCon, FCon.shiftTag, FCon.toSymOp, serialCol0Check, serialCellSize]
      congr 1; · omega
      refine list_ofFn_eq_of_eq (by omega) fun i hi => ?_
      split_ifs <;> first
        | (simp only [Prod.mk.injEq, ite_eq_left_iff, not_lt, true_and]
           intro h; simp only at *; omega)
        | (simp only [Prod.mk.injEq, ite_eq_right_iff, true_and]
           intro h; simp only at *; omega)
        | simp
    have h7 : SymOpMem w8 (opsPtr + 7 * (opsLen + 7)) (ops[7]'(by omega)) p7 p8 :=
      symOpMem_frame (hop7.symm ▸ op7_mem)
        (fun x _ _ => hk78 x (by omega) (Or.inl (by omega)) (by dsimp only [p8, p7, p6]; omega))
        (fun x _ _ => hk78 x (by omega) (Or.inr (by dsimp only [p7, p6] at *; omega)) (by omega))
    exact symOpMem_mono (by dsimp only [p7, p6]; omega) (by dsimp only [p8, p7, p6]; omega) h7
  · have hop8 : ops[8]'(by omega) =
        .repeatBlock ((L.R - 1) * L.W - 1) false (tagOff + 6)
          (List.ofFn fun j : Fin (1 + 3 * CS) =>
            (if (L.R - 1) * L.W - 1 = 0 then 0 else
              seg4Off (L.gOff + (CS + 2) + CS) (L.gOff + (CS + 2)) L.gOff
                (L.gOff + (L.W + 1) * (CS + 2)) CS j.val,
             if (L.R - 1) * L.W - 1 ≤ 1 then 0 else
              if j.val < 1 + 2 * CS then CS + 2 else CS + 2)) := by
      simp only [ops, serialCons, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero,
        serialGenericCon, mkSerialCon, FCon.shiftTag, FCon.toSymOp, serialGenericCheck,
        serialCellSize]
      congr 1; · omega
      refine list_ofFn_eq_of_eq (by omega) fun i hi => ?_
      split_ifs <;> simp [Nat.add_comm, Nat.add_left_comm]
    have h8 : SymOpMem w8 (opsPtr + 7 * (opsLen + 8)) (ops[8]'(by omega)) p8 hpEnd :=
      hop8.symm ▸ op8_mem
    exact symOpMem_mono (by dsimp only [p8, p7, p6]; omega) le_rfl h8

private lemma serial_core_ops58 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {tagOff CS q opsPtr opsLen hp0 : ℕ} (F : SerialRule CS q) (L : SerialLayout)
    (hTagW : tagOff + 6 < 2 ^ w) (hCS_half : 1 + 3 * CS + q < 2 ^ (w - 1))
    (hCs_half : CS + 2 < 2 ^ (w - 1)) (hW_half : L.W < 2 ^ (w - 1))
    (hRW_w : L.R * L.W < 2 ^ w) (hLayout_w : L.gOff + L.R * L.W * (CS + 2) < 2 ^ w)
    (hIn_w : L.inOff + (L.R - 1) * L.inStr + q < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + serialNumOps) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + serialArgsCap CS q < 2 ^ w) (hOpsHalf : opsLen + serialNumOps < 2 ^ (w - 1))
    {w4 om : ℕ → ℕ} (hw4_lt : ∀ x, w4 x < 2 ^ w) (hS4 : SerialRegsOK tagOff CS q L w4)
    (hw4_op : w4 dvS1OpsPtr = opsPtr) (v4_ol : w4 dvS1OpsLen = opsLen + 4 + 1)
    (v4_hp : w4 dvHeap = hp0 + 12)
    (hm0 : SymOpMem w4 (opsPtr + 7 * (opsLen + 0))
      (.repeatBlock ((L.R - 1) * L.W) false (tagOff + 0)
        [(if (L.R - 1) * L.W = 0 then 0 else L.gOff + (CS + 1),
          if (L.R - 1) * L.W ≤ 1 then 0 else CS + 2)]) hp0 (hp0 + 12))
    (hm1 : SymOpMem w4 (opsPtr + 7 * (opsLen + 1))
      (.repeatBlock (if L.R = 0 then 0 else L.W) false (tagOff + 1)
        [(if (if L.R = 0 then 0 else L.W) = 0 then 0 else
            L.gOff + (L.R - 1) * L.W * (CS + 2) + CS + 1,
          if (if L.R = 0 then 0 else L.W) ≤ 1 then 0 else CS + 2)]) hp0 (hp0 + 12))
    (hm2 : SymOpMem w4 (opsPtr + 7 * (opsLen + 2))
      (.repeatBlock (if L.R = 0 ∨ L.W = 0 then 0 else 1) false (tagOff + 1)
        [(if (if L.R = 0 ∨ L.W = 0 then 0 else 1) = 0 then 0 else L.gOff + CS,
          if (if L.R = 0 ∨ L.W = 0 then 0 else 1) ≤ 1 then 0 else 0)]) hp0 (hp0 + 12))
    (hm3 : SymOpMem w4 (opsPtr + 7 * (opsLen + 3))
      (.repeatBlock (if L.R = 0 then 0 else L.W - 1) false (tagOff + 0)
        [(if (if L.R = 0 then 0 else L.W - 1) = 0 then 0 else L.gOff + (CS + 2) + CS,
          if (if L.R = 0 then 0 else L.W - 1) ≤ 1 then 0 else CS + 2)]) hp0 (hp0 + 12))
    (hm4 : SymOpMem w4 (opsPtr + 7 * (opsLen + 4))
      (.repeatBlock ((L.R - 1) * L.W) false (tagOff + 2)
        [(if (L.R - 1) * L.W = 0 then 0 else L.gOff + CS,
          if (L.R - 1) * L.W ≤ 1 then 0 else CS + 2),
         (if (L.R - 1) * L.W = 0 then 0 else L.gOff + L.W * (CS + 2) + CS,
          if (L.R - 1) * L.W ≤ 1 then 0 else CS + 2)]) hp0 (hp0 + 12))
    (r4 : ℕ) (hrem4 : 4 * pushOpHdrCost w + 7000 * w + 23000 +
      (4 + 8 * CS + q) * (600 * w + 2500) ≤ r4) :
    let ops := (serialCons CS q F L).map fun C => (C.shiftTag tagOff).toSymOp
    ∃ w8 r8,
      evalMemStmt w R A u Dc
        (mSeqList
          [ hPushSerialSeg4Core 3 (eAdd (eC 1) (eV dvSrCS)) hSrCntRWPos
              (eAdd srBaseR1E (eAdd (eV dvSrCS) (eC 1))) srBaseR1E (eC 0) (eC 0) (eC 0) (eC 0),
            hPushSerialSeg4Core 4 (eAdd (eC 1) (eMul (eC 2) (eV dvSrCS))) hSrCntRPosWSub1
              (eAdd srCurR1E (eAdd (eV dvSrCS) (eC 1))) srCurR1E srBaseR1E (eC 0)
              (eV dvSrCs) (eV dvSrCs),
            hPushSerialSeg4Core 5 (eAdd (eC 1) (eAdd (eMul (eC 2) (eV dvSrCS)) (eV dvSrQ)))
              hSrCntWPosRSub1 (eAdd (eV dvSrGOff) (eV dvSrCS)) (eV dvSrGOff)
              (eAdd (eV dvSrGOff) (eMul (eV dvSrW) (eV dvSrCs))) (eV dvSrInOff)
              (eMul (eV dvSrW) (eV dvSrCs)) (eV dvSrInStr),
            hPushSerialSeg4Core 6 (eAdd (eC 1) (eMul (eC 3) (eV dvSrCS))) hSrCntRWSub1
              (eAdd (eV dvSrGOff) (eAdd (eV dvSrCs) (eV dvSrCS)))
              (eAdd (eV dvSrGOff) (eV dvSrCs)) (eV dvSrGOff)
              (eAdd (eV dvSrGOff) (eMul (eAdd (eV dvSrW) (eC 1)) (eV dvSrCs)))
              (eV dvSrCs) (eV dvSrCs) ]) w4 om r4 = some (w8, om, r8) ∧
      r4 - (4 * pushOpHdrCost w + 7000 * w + 23000 +
        (4 + 8 * CS + q) * (600 * w + 2500)) ≤ r8 ∧
      w8 dvS1OpsLen = opsLen + serialNumOps ∧
      w8 dvHeap = hp0 + serialArgsCap CS q ∧
      SymOpsMem w8 (opsPtr + 7 * opsLen) hp0 (hp0 + serialArgsCap CS q) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
          dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs,
          dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * (opsLen + 5) ∨ opsPtr + 7 * (opsLen + serialNumOps) ≤ x) →
        (x < hp0 + 12 ∨ hp0 + serialArgsCap CS q ≤ x) → w8 x = w4 x) := by
  intro _
  dsimp only [serialNumOps, serialArgsCap] at hOpsDisj hHpW hOpsHalf
  have hSeg4CostEq :
      (1 + CS) * (600 * w + 2500) + (1 + 2 * CS) * (600 * w + 2500) +
        (1 + 2 * CS + q) * (600 * w + 2500) + (1 + 3 * CS) * (600 * w + 2500) =
      (4 + 8 * CS + q) * (600 * w + 2500) := by ring
  obtain ⟨w5, r5, e5, hr5, v5_ol, v5_hp, op5_mem, fr5⟩ :=
    serial_core_op5 (R := R) (A := A) (u := u) (Dc := Dc) hw h200 L hTagW hCS_half hCs_half
      hW_half hRW_w hLayout_w hIn_w hOpsDisj hOps200 hHpW hOpsHalf (om := om)
      hw4_lt hS4 hw4_op v4_ol v4_hp (rem := r4)
      (by
        dsimp only [s1PushSerialSeg4Cost, hExprCost]
        linarith only [hrem4, hSeg4CostEq, Nat.zero_le (pushOpHdrCost w), Nat.zero_le w,
          Nat.zero_le ((1 + 2 * CS) * (600 * w + 2500)),
          Nat.zero_le ((1 + 2 * CS + q) * (600 * w + 2500)),
          Nat.zero_le ((1 + 3 * CS) * (600 * w + 2500))])
  have hw5_lt := (evalMemStmt_props w R A u Dc (by omega) r4 _ w4 om w5 om r5 e5 hw4_lt).2
  have hS5 : SerialRegsOK tagOff CS q L w5 := serialRegsOK_of_frame hS4 fun x hx =>
    fr5 x (by have := dvSr_bounds hx; omega) (dvSr_not_mem hx)
      (Or.inl (by have := dvSr_bounds hx; omega)) (Or.inl (by have := dvSr_bounds hx; omega))
  have hw5_op : w5 dvS1OpsPtr = opsPtr :=
    (fr5 _ (by decide) (by decide) (Or.inl (by dsimp [dvS1OpsPtr]; omega))
      (Or.inl (by dsimp [dvS1OpsPtr]; omega))).trans hw4_op
  obtain ⟨w6, r6, e6, hr6, v6_ol, v6_hp, op6_mem, fr6⟩ :=
    serial_core_op6 (R := R) (A := A) (u := u) (Dc := Dc) hw h200 L hTagW hCS_half hCs_half
      hW_half hRW_w hLayout_w hIn_w hOpsDisj hOps200 hHpW hOpsHalf (om := om)
      hw5_lt hS5 hw5_op v5_ol v5_hp (rem := r5)
      (rem_step_ok hrem4 hr5
        (by
          dsimp only [s1PushSerialSeg4Cost, hExprCost]
          linarith only [hSeg4CostEq, Nat.zero_le (pushOpHdrCost w), Nat.zero_le w,
            Nat.zero_le ((1 + 2 * CS + q) * (600 * w + 2500)),
            Nat.zero_le ((1 + 3 * CS) * (600 * w + 2500))]))
  have hw6_lt := (evalMemStmt_props w R A u Dc (by omega) r5 _ w5 om w6 om r6 e6 hw5_lt).2
  have hS6 : SerialRegsOK tagOff CS q L w6 := serialRegsOK_of_frame hS5 fun x hx =>
    fr6 x (by have := dvSr_bounds hx; omega) (dvSr_not_mem hx)
      (Or.inl (by have := dvSr_bounds hx; omega)) (Or.inl (by have := dvSr_bounds hx; omega))
  have hw6_op : w6 dvS1OpsPtr = opsPtr :=
    (fr6 _ (by decide) (by decide) (Or.inl (by dsimp [dvS1OpsPtr]; omega))
      (Or.inl (by dsimp [dvS1OpsPtr]; omega))).trans hw5_op
  obtain ⟨w7, r7, e7, hr7, v7_ol, v7_hp, op7_mem, fr7⟩ :=
    serial_core_op7 (R := R) (A := A) (u := u) (Dc := Dc) hw h200 L hTagW hCS_half hCs_half
      hW_half hRW_w hLayout_w hIn_w hOpsDisj hOps200 hHpW hOpsHalf (om := om)
      hw6_lt hS6 hw6_op v6_ol v6_hp (rem := r6)
      (rem_step_ok hrem4 (rem_sub2 hr5 hr6 (le_refl _))
        (by
          dsimp only [s1PushSerialSeg4Cost, hExprCost]
          linarith only [hSeg4CostEq, Nat.zero_le (pushOpHdrCost w), Nat.zero_le w,
            Nat.zero_le ((1 + 3 * CS) * (600 * w + 2500))]))
  have hw7_lt := (evalMemStmt_props w R A u Dc (by omega) r6 _ w6 om w7 om r7 e7 hw6_lt).2
  have hS7 : SerialRegsOK tagOff CS q L w7 := serialRegsOK_of_frame hS6 fun x hx =>
    fr7 x (by have := dvSr_bounds hx; omega) (dvSr_not_mem hx)
      (Or.inl (by have := dvSr_bounds hx; omega)) (Or.inl (by have := dvSr_bounds hx; omega))
  have hw7_op : w7 dvS1OpsPtr = opsPtr :=
    (fr7 _ (by decide) (by decide) (Or.inl (by dsimp [dvS1OpsPtr]; omega))
      (Or.inl (by dsimp [dvS1OpsPtr]; omega))).trans hw6_op
  obtain ⟨w8, r8, e8, hr8, v8_ol, v8_hp, op8_mem, fr8⟩ :=
    serial_core_op8 (R := R) (A := A) (u := u) (Dc := Dc) hw h200 L hTagW hCS_half hCs_half
      hW_half hRW_w hLayout_w hIn_w hOpsDisj hOps200 hHpW hOpsHalf (om := om)
      hw7_lt hS7 hw7_op v7_ol v7_hp (rem := r7)
      (rem_step_ok hrem4 (rem_sub3 hr5 hr6 hr7 (le_refl _))
        (by
          dsimp only [s1PushSerialSeg4Cost, hExprCost]
          linarith only [hSeg4CostEq, Nat.zero_le w]))
  have hcap_eq : hp0 + 12 + 2 * (1 + CS) + 2 * (1 + 2 * CS) + 2 * (1 + 2 * CS + q) +
      2 * (1 + 3 * CS) = hp0 + serialArgsCap CS q := by dsimp only [serialArgsCap]; omega
  refine ⟨w8, r8, hMemStmt_seq_eq (by omega) hw4_lt e5
      (hMemStmt_seq_eq (by omega) hw5_lt e6 (hMemStmt_seq_eq (by omega) hw6_lt e7 e8)),
    rem_sub4 hr5 hr6 hr7 hr8
      (by
        dsimp only [s1PushSerialSeg4Cost, hExprCost]
        linarith only [hSeg4CostEq, Nat.zero_le w]),
    by dsimp only [serialNumOps]; omega, by dsimp only [serialArgsCap]; omega,
    serial_core_hops F L hOps200 hOpsDisj hm0 hm1 hm2 hm3 hm4
      op5_mem op6_mem op7_mem (hcap_eq ▸ op8_mem)
      (fun x hx ho hh => fr5 x (by omega) (not_mem_of_200 (by decide) hx) (by omega) hh)
      (fun x hx ho hh => fr6 x (by omega) (not_mem_of_200 (by decide) hx) (by omega) hh)
      (fun x hx ho hh => fr7 x (by omega) (not_mem_of_200 (by decide) hx) (by omega) hh)
      (fun x hx ho hh => fr8 x (by omega) (not_mem_of_200 (by decide) hx) (by omega)
        (by dsimp only [serialArgsCap] at hh; omega)),
    fun x hx hn hdo hdh => ?_⟩
  dsimp only [serialNumOps] at hdo
  dsimp only [serialArgsCap] at hdh
  exact (fr8 x hx hn (by omega) (by omega)).trans
    ((fr7 x hx hn (by omega) (by omega)).trans
      ((fr6 x hx hn (by omega) (by omega)).trans
        (fr5 x hx hn (by omega) (by omega))))

lemma evalMemStmt_hS1EmitSerialCore {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff CS q opsPtr opsLen hp0 : ℕ} (F : SerialRule CS q) (L : SerialLayout)
    (hTagW : tagOff + 6 < 2 ^ w)
    (hCS_half : 1 + 3 * CS + q < 2 ^ (w - 1))
    (hCs_half : CS + 2 < 2 ^ (w - 1))
    (hW_half : L.W < 2 ^ (w - 1))
    (hRW_w : L.R * L.W < 2 ^ w)
    (hLayout_w : L.gOff + L.R * L.W * (CS + 2) < 2 ^ w)
    (hIn_w : L.inOff + (L.R - 1) * L.inStr + q < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + serialNumOps) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + serialArgsCap CS q < 2 ^ w)
    (hOpsHalf : opsLen + serialNumOps < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS : SerialRegsOK tagOff CS q L wm)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : s1EmitSerialCoreCost CS q w ≤ rem) :
    let ops := (serialCons CS q F L).map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1EmitSerialCore wm om rem = some (wm', om, rem') ∧
      rem - s1EmitSerialCoreCost CS q w ≤ rem' ∧
      wm' dvS1OpsLen = opsLen + serialNumOps ∧
      wm' dvHeap = hp0 + serialArgsCap CS q ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (hp0 + serialArgsCap CS q) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
          dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs,
          dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + serialNumOps) ≤ x) →
        (x < hp0 ∨ hp0 + serialArgsCap CS q ≤ x) → wm' x = wm x) := by
  intro ops
  have h200 : 200 ≤ 2 ^ w := by omega
  obtain ⟨w2, r2, hev02, hr02, hw2_lt, hS2, hw2_op, v2_ol, v2_hp, hm0', hm1', hm2', fr02⟩ :=
    serial_core_ops02 (R := R) (A := A) (u := u) (Dc := Dc) hw L hTagW hCS_half hCs_half
      hW_half hRW_w hLayout_w hOpsDisj hOps200 hHpW hOpsHalf (om := om) hwm hS hOP hOL hHp
      (rem := rem) (by
        dsimp only [s1EmitSerialCoreCost] at hrem
        linarith only [hrem, Nat.zero_le (pushOpHdrCost w), Nat.zero_le w,
          Nat.zero_le ((4 + 8 * CS + q) * (600 * w + 2500))])
  obtain ⟨w4, r4, hev34, hr34, hw4_lt, hS4, hw4_op, v4_ol, v4_hp, hm3, hm4, fr34⟩ :=
    serial_core_ops34 (R := R) (A := A) (u := u) (Dc := Dc) hw L hTagW hCS_half hCs_half
      hW_half hRW_w hLayout_w hOpsDisj hOps200 hHpW hOpsHalf (om := om) hw2_lt hS2 hw2_op
      v2_ol v2_hp (r2 := r2) (rem_step_ok hrem hr02 (by
        dsimp only [s1EmitSerialCoreCost]
        linarith only [Nat.zero_le (pushOpHdrCost w), Nat.zero_le w,
          Nat.zero_le ((4 + 8 * CS + q) * (600 * w + 2500))]))
  have hr04 : rem - (5 * pushOpHdrCost w + 5000 * w + 12000) ≤ r4 :=
    rem_sub2 hr02 hr34 (by omega)
  have hev04 : ∀ (sTail : MemStmt) (wF : ℕ → ℕ) (rF : ℕ),
      evalMemStmt w R A u Dc sTail w4 om r4 = some (wF, om, rF) →
      evalMemStmt w R A u Dc
        (.seq (hPushSerial1Core 0 hSrCntRSub1W
            (eAdd (eV dvSrGOff) (eAdd (eV dvSrCS) (eC 1))) (eV dvSrCs))
        (.seq (hPushSerial1Core 1 hSrCntRPosW
            (eAdd srBaseR1E (eAdd (eV dvSrCS) (eC 1))) (eV dvSrCs))
        (.seq (hPushSerial1Core 1 hSrCntRWPos
            (eAdd (eV dvSrGOff) (eV dvSrCS)) (eC 0))
        (.seq (hPushSerial1Core 0 hSrCntRPosWSub1
            (eAdd (eV dvSrGOff) (eAdd (eV dvSrCs) (eV dvSrCS))) (eV dvSrCs))
        (.seq (hPushSerial2Core 2 hSrCntRSub1W
            (eAdd (eV dvSrGOff) (eV dvSrCS))
            (eAdd (eV dvSrGOff) (eAdd (eMul (eV dvSrW) (eV dvSrCs)) (eV dvSrCS)))
            (eV dvSrCs)) sTail))))) wm om rem = some (wF, om, rF) :=
    fun sTail wF rF hs => hev02 _ wF rF (hev34 sTail wF rF hs)
  dsimp only [serialNumOps, serialArgsCap] at hOpsDisj hHpW hOpsHalf
  have hk24 : ∀ x, 200 ≤ x → (x < opsPtr + 7 * (opsLen + 3) ∨ opsPtr + 7 * (opsLen + 5) ≤ x) →
      (x < hp0 + 6 ∨ hp0 + 12 ≤ x) → w4 x = w2 x :=
    fun x hx ho hh => fr34 x (by omega) (not_mem_of_200 (by decide) hx) ho hh
  have hm0 := symOpMem_mono le_rfl (by omega : hp0 + 6 ≤ hp0 + 12) (symOpMem_frame hm0'
    (fun x _ _ => hk24 x (by omega) (Or.inl (by omega)) (Or.inl (by omega)))
    (fun x _ _ => hk24 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))))
  have hm1 := symOpMem_mono le_rfl (by omega : hp0 + 6 ≤ hp0 + 12) (symOpMem_frame hm1'
    (fun x _ _ => hk24 x (by omega) (Or.inl (by omega)) (Or.inl (by omega)))
    (fun x _ _ => hk24 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))))
  have hm2 := symOpMem_mono le_rfl (by omega : hp0 + 6 ≤ hp0 + 12) (symOpMem_frame hm2'
    (fun x _ _ => hk24 x (by omega) (Or.inl (by omega)) (Or.inl (by omega)))
    (fun x _ _ => hk24 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))))
  have fr04 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
      dvSrA0, dvSrA1, dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs,
      dvS1OpsLen, dvHeap] → (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + 5) ≤ x) →
      (x < hp0 ∨ hp0 + 12 ≤ x) → w4 x = wm x := fun x hx hn hdo hdh =>
    (fr34 x hx hn (by omega) (by omega)).trans (fr02 x hx hn (by omega) (by omega))
  obtain ⟨w8, r8, hev58, hr58, v8_ol, v8_hp, hops8, fr58⟩ :=
    serial_core_ops58 (R := R) (A := A) (u := u) (Dc := Dc) hw h200 F L hTagW hCS_half hCs_half
      hW_half hRW_w hLayout_w hIn_w hOpsDisj hOps200 hHpW hOpsHalf (om := om) hw4_lt hS4 hw4_op
      v4_ol v4_hp hm0 hm1 hm2 hm3 hm4 r4
      (rem_step_ok hrem hr04 (by dsimp only [s1EmitSerialCoreCost]; omega))
  exact ⟨w8, r8, hev04 _ w8 r8 hev58,
    rem_sub2 hr04 hr58 (by dsimp only [s1EmitSerialCoreCost]; omega),
    v8_ol, v8_hp, hops8, fun x hx hn hdo hdh =>
      (fr58 x hx hn (by dsimp only [serialNumOps] at hdo ⊢; omega)
        (by dsimp only [serialArgsCap] at hdh ⊢; omega)).trans
        (fr04 x hx hn (by dsimp only [serialNumOps] at hdo; omega)
          (by dsimp only [serialArgsCap] at hdh; omega))⟩

private lemma serial_load_1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff CS q rVal wVal : ℕ} {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    {tE csE qE rE wE : HExpr}
    (htD : tE.depth ≤ 32) (hcsD : csE.depth ≤ 32) (hqD : qE.depth ≤ 32)
    (hrD : rE.depth ≤ 32) (hwD : wE.depth ≤ 32)
    (htV : tE.VarsIn 32 (2 ^ w)) (hcsV : csE.VarsIn 32 (2 ^ w)) (hqV : qE.VarsIn 32 (2 ^ w))
    (hrV : rE.VarsIn 32 (2 ^ w)) (hwV : wE.VarsIn 32 (2 ^ w))
    (htE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      tE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' tE = some tagOff)
    (hcsE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      csE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' csE = some CS)
    (hqE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      qE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' qE = some q)
    (hrE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      rE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' rE = some rVal)
    (hwE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      wE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' wE = some wVal)
    {rem : ℕ} (hrem : 200 +
      hExprCost w tE + hExprCost w csE + hExprCost w qE + hExprCost w rE + hExprCost w wE ≤ rem) :
    ∃ (w5 : ℕ → ℕ) (r5 : ℕ),
      (∀ (sTail : MemStmt) (wF : ℕ → ℕ) (rF : ℕ),
        evalMemStmt w R A u Dc sTail w5 om r5 = some (wF, om, rF) →
        evalMemStmt w R A u Dc
          (mSeqList [hAssign dvSrTagOff tE, hAssign dvSrCS csE, hAssign dvSrQ qE,
            hAssign dvSrR rE, hAssign dvSrW wE, sTail])
          wm om rem = some (wF, om, rF)) ∧
      rem - (200 +
        hExprCost w tE + hExprCost w csE + hExprCost w qE + hExprCost w rE + hExprCost w wE) ≤ r5 ∧
      (∀ a, w5 a < 2 ^ w) ∧ w5 dvSrTagOff = tagOff ∧ w5 dvSrCS = CS ∧ w5 dvSrQ = q ∧
      w5 dvSrR = rVal ∧ w5 dvSrW = wVal ∧
      (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW] → w5 x = wm x) := by
  have ht0 := htE wm (fun _ _ _ => rfl)
  obtain ⟨w1, r1, e1, hr1, v1, fr1⟩ :=
    evalMemStmt_hAssign (dst := dvSrTagOff) (om := om) (rem := rem)
      (by omega) htD htV hwm ht0.1 ht0.2 (by omega)
  have w1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om w1 om r1 e1 hwm).2
  have hcs1 := hcsE w1 fun x hx hn => fr1 x hx (ne_of_not_mem (hn := hn))
  obtain ⟨w2, r2, e2, hr2, v2, fr2⟩ :=
    evalMemStmt_hAssign (dst := dvSrCS) (om := om) (rem := r1)
      (by omega) hcsD hcsV w1_lt hcs1.1 hcs1.2 (by omega)
  have w2_lt := (evalMemStmt_props w R A u Dc (by omega) r1 _ w1 om w2 om r2 e2 w1_lt).2
  have hk2 : ∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS] → w2 x = wm x := fun x hx hn =>
    (fr2 x hx (ne_of_not_mem (hn := hn))).trans (fr1 x hx (ne_of_not_mem (hn := hn)))
  have hq2 := hqE w2 fun x hx hn => hk2 x hx (fun h => hn (mem_sub_all h))
  obtain ⟨w3, r3, e3, hr3, v3, fr3⟩ :=
    evalMemStmt_hAssign (dst := dvSrQ) (om := om) (rem := r2)
      (by omega) hqD hqV w2_lt hq2.1 hq2.2 (by omega)
  have w3_lt := (evalMemStmt_props w R A u Dc (by omega) r2 _ w2 om w3 om r3 e3 w2_lt).2
  have hk3 : ∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ] → w3 x = wm x := fun x hx hn =>
    (fr3 x hx (ne_of_not_mem (hn := hn))).trans (hk2 x hx (fun h => hn (mem_sub_all h)))
  have hr3' := hrE w3 fun x hx hn => hk3 x hx (fun h => hn (mem_sub_all h))
  obtain ⟨w4, r4, e4, hr4, v4, fr4⟩ :=
    evalMemStmt_hAssign (dst := dvSrR) (om := om) (rem := r3)
      (by omega) hrD hrV w3_lt hr3'.1 hr3'.2 (by omega)
  have w4_lt := (evalMemStmt_props w R A u Dc (by omega) r3 _ w3 om w4 om r4 e4 w3_lt).2
  have hk4 : ∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR] → w4 x = wm x := fun x hx hn =>
    (fr4 x hx (ne_of_not_mem (hn := hn))).trans (hk3 x hx (fun h => hn (mem_sub_all h)))
  have hw4 := hwE w4 fun x hx hn => hk4 x hx (fun h => hn (mem_sub_all h))
  obtain ⟨w5, r5, e5, hr5, v5, fr5⟩ :=
    evalMemStmt_hAssign (dst := dvSrW) (om := om) (rem := r4)
      (by omega) hwD hwV w4_lt hw4.1 hw4.2 (by omega)
  have w5_lt := (evalMemStmt_props w R A u Dc (by omega) r4 _ w4 om w5 om r5 e5 w4_lt).2
  have hk5 : ∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW] → w5 x = wm x :=
    fun x hx hn =>
      (fr5 x hx (ne_of_not_mem (hn := hn))).trans (hk4 x hx (fun h => hn (mem_sub_all h)))
  refine ⟨w5, r5, fun sTail wF rF hs =>
    hMemStmt_seq_eq (by omega) hwm e1 (hMemStmt_seq_eq (by omega) w1_lt e2
      (hMemStmt_seq_eq (by omega) w2_lt e3 (hMemStmt_seq_eq (by omega) w3_lt e4
        (hMemStmt_seq_eq (by omega) w4_lt e5 hs)))),
    by omega, w5_lt,
    (fr5 _ (by decide) (by decide)).trans ((fr4 _ (by decide) (by decide)).trans
      ((fr3 _ (by decide) (by decide)).trans ((fr2 _ (by decide) (by decide)).trans v1))),
    (fr5 _ (by decide) (by decide)).trans ((fr4 _ (by decide) (by decide)).trans
      ((fr3 _ (by decide) (by decide)).trans v2)),
    (fr5 _ (by decide) (by decide)).trans ((fr4 _ (by decide) (by decide)).trans v3),
    (fr5 _ (by decide) (by decide)).trans v4, v5, hk5⟩

private lemma serial_load_regs {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {tagOff CS q : ℕ} (L : SerialLayout) (hCs_half : CS + 2 < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    {tE csE qE rE wE gOE inOE inSE : HExpr}
    (htD : tE.depth ≤ 32) (hcsD : csE.depth ≤ 32) (hqD : qE.depth ≤ 32)
    (hrD : rE.depth ≤ 32) (hwD : wE.depth ≤ 32) (hgD : gOE.depth ≤ 32)
    (hiOD : inOE.depth ≤ 32) (hiSD : inSE.depth ≤ 32)
    (htV : tE.VarsIn 32 (2 ^ w)) (hcsV : csE.VarsIn 32 (2 ^ w)) (hqV : qE.VarsIn 32 (2 ^ w))
    (hrV : rE.VarsIn 32 (2 ^ w)) (hwV : wE.VarsIn 32 (2 ^ w)) (hgV : gOE.VarsIn 32 (2 ^ w))
    (hiOV : inOE.VarsIn 32 (2 ^ w)) (hiSV : inSE.VarsIn 32 (2 ^ w))
    (htE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      tE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' tE = some tagOff)
    (hcsE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      csE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' csE = some CS)
    (hqE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      qE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' qE = some q)
    (hrE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      rE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' rE = some L.R)
    (hwE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      wE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' wE = some L.W)
    (hgOE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      gOE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' gOE = some L.gOff)
    (hiOE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      inOE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' inOE = some L.inOff)
    (hiSE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      inSE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' inSE = some L.inStr)
    {rem : ℕ} (hrem : 500 * w + 1000 +
      hExprCost w tE + hExprCost w csE + hExprCost w qE + hExprCost w rE + hExprCost w wE +
      hExprCost w gOE + hExprCost w inOE + hExprCost w inSE ≤ rem) :
    ∃ (w9 : ℕ → ℕ) (r9 : ℕ),
      (∀ (sTail : MemStmt) (wF : ℕ → ℕ) (rF : ℕ),
        evalMemStmt w R A u Dc sTail w9 om r9 = some (wF, om, rF) →
        evalMemStmt w R A u Dc
          (mSeqList
            [ hAssign dvSrTagOff tE, hAssign dvSrCS csE, hAssign dvSrQ qE,
              hAssign dvSrR rE, hAssign dvSrW wE, hAssign dvSrGOff gOE,
              hAssign dvSrInOff inOE, hAssign dvSrInStr inSE,
              hAssign dvSrCs (eAdd (eV dvSrCS) (eC 2)), sTail ])
          wm om rem = some (wF, om, rF)) ∧
      rem - (500 * w + 1000 +
        hExprCost w tE + hExprCost w csE + hExprCost w qE + hExprCost w rE + hExprCost w wE +
        hExprCost w gOE + hExprCost w inOE + hExprCost w inSE) ≤ r9 ∧
      (∀ a, w9 a < 2 ^ w) ∧ SerialRegsOK tagOff CS q L w9 ∧
      (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff, dvSrInOff,
        dvSrInStr, dvSrCs] → w9 x = wm x) := by
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  obtain ⟨w5, r5, hev5, hr5, w5_lt, h5_t, h5_cs, h5_q, h5_r, h5_w, hk5⟩ :=
    serial_load_1 (R := R) (A := A) (u := u) (Dc := Dc) hw hwm htD hcsD hqD hrD hwD
      htV hcsV hqV hrV hwV htE hcsE hqE hrE hwE
      (om := om) (rem := rem) (by omega)
  have hg5 := hgOE w5 fun x hx hn => hk5 x hx (fun h => hn (mem_sub_all h))
  obtain ⟨w6, r6, e6, hr6, v6, fr6⟩ :=
    evalMemStmt_hAssign (dst := dvSrGOff) (om := om) (rem := r5)
      (by omega) hgD hgV w5_lt hg5.1 hg5.2 (by omega)
  have w6_lt := (evalMemStmt_props w R A u Dc (by omega) r5 _ w5 om w6 om r6 e6 w5_lt).2
  have hk6 : ∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff] → w6 x = wm x :=
    fun x hx hn =>
      (fr6 x hx (ne_of_not_mem (hn := hn))).trans (hk5 x hx (fun h => hn (mem_sub_all h)))
  have hiO6 := hiOE w6 fun x hx hn => hk6 x hx (fun h => hn (mem_sub_all h))
  obtain ⟨w7, r7, e7, hr7, v7, fr7⟩ :=
    evalMemStmt_hAssign (dst := dvSrInOff) (om := om) (rem := r6)
      (by omega) hiOD hiOV w6_lt hiO6.1 hiO6.2 (by omega)
  have w7_lt := (evalMemStmt_props w R A u Dc (by omega) r6 _ w6 om w7 om r7 e7 w6_lt).2
  have hk7 : ∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff, dvSrInOff] →
      w7 x = wm x := fun x hx hn =>
    (fr7 x hx (ne_of_not_mem (hn := hn))).trans (hk6 x hx (fun h => hn (mem_sub_all h)))
  have hiS7 := hiSE w7 fun x hx hn => hk7 x hx (fun h => hn (mem_sub_all h))
  obtain ⟨w8, r8, e8, hr8, v8, fr8⟩ :=
    evalMemStmt_hAssign (dst := dvSrInStr) (om := om) (rem := r7)
      (by omega) hiSD hiSV w7_lt hiS7.1 hiS7.2 (by omega)
  have w8_lt := (evalMemStmt_props w R A u Dc (by omega) r7 _ w7 om w8 om r8 e8 w7_lt).2
  have hk58 : ∀ x, 32 ≤ x → x ∉ [dvSrGOff, dvSrInOff, dvSrInStr] → w8 x = w5 x := fun x hx hn =>
    (fr8 x hx (ne_of_not_mem (hn := hn))).trans
      ((fr7 x hx (ne_of_not_mem (hn := hn))).trans (fr6 x hx (ne_of_not_mem (hn := hn))))
  have hk8 : ∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff, dvSrInOff,
      dvSrInStr] → w8 x = wm x := fun x hx hn =>
    (hk58 x hx (fun h => hn (mem_sub_all h))).trans (hk5 x hx (fun h => hn (mem_sub_all h)))
  have h8_cs : w8 dvSrCS = CS := (hk58 _ (by decide) (by decide)).trans h5_cs
  obtain ⟨w9, r9, e9, hr9, v9, fr9⟩ :=
    evalMemStmt_hAssign (dst := dvSrCs) (e := eAdd (eV dvSrCS) (eC 2)) (om := om) (rem := r8)
      (by omega) (by decide) ⟨(dv200 h200), trivial⟩ w8_lt ⟨trivial, trivial⟩
      (evalHExpr_add (emit_eV h8_cs) (evalHExpr_const h2_w) (hHalf_w _ hCs_half))
      (by dsimp only [hExprCost] at ⊢; omega)
  have w9_lt := (evalMemStmt_props w R A u Dc (by omega) r8 _ w8 om w9 om r9 e9 w8_lt).2
  have hk9 : ∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff, dvSrInOff,
      dvSrInStr, dvSrCs] → w9 x = wm x := fun x hx hn =>
    (fr9 x hx (ne_of_not_mem (hn := hn))).trans (hk8 x hx (fun h => hn (mem_sub_all h)))
  refine ⟨w9, r9, fun sTail wF rF hs => hev5 _ wF rF
    (hMemStmt_seq_eq (by omega) w5_lt e6 (hMemStmt_seq_eq (by omega) w6_lt e7
      (hMemStmt_seq_eq (by omega) w7_lt e8 (hMemStmt_seq_eq (by omega) w8_lt e9 hs)))),
    by dsimp only [hExprCost] at hr9 ⊢; omega, w9_lt,
    { tagOff_eq := (fr9 _ (by decide) (by decide)).trans
        ((hk58 _ (by decide) (by decide)).trans h5_t)
      R_eq := (fr9 _ (by decide) (by decide)).trans ((hk58 _ (by decide) (by decide)).trans h5_r)
      W_eq := (fr9 _ (by decide) (by decide)).trans ((hk58 _ (by decide) (by decide)).trans h5_w)
      gOff_eq := (fr9 _ (by decide) (by decide)).trans ((fr8 _ (by decide) (by decide)).trans
        ((fr7 _ (by decide) (by decide)).trans v6))
      inOff_eq := (fr9 _ (by decide) (by decide)).trans ((fr8 _ (by decide) (by decide)).trans v7)
      inStr_eq := (fr9 _ (by decide) (by decide)).trans v8
      CS_eq := (fr9 _ (by decide) (by decide)).trans h8_cs
      q_eq := (fr9 _ (by decide) (by decide)).trans ((hk58 _ (by decide) (by decide)).trans h5_q)
      cs_eq := v9 }, hk9⟩

lemma evalMemStmt_hS1EmitSerial {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {tagOff CS q opsPtr opsLen hp0 : ℕ} (F : SerialRule CS q) (L : SerialLayout)
    (hTagW : tagOff + 6 < 2 ^ w)
    (hCS_half : 1 + 3 * CS + q < 2 ^ (w - 1))
    (hCs_half : CS + 2 < 2 ^ (w - 1))
    (hW_half : L.W < 2 ^ (w - 1))
    (hRW_w : L.R * L.W < 2 ^ w)
    (hLayout_w : L.gOff + L.R * L.W * (CS + 2) < 2 ^ w)
    (hIn_w : L.inOff + (L.R - 1) * L.inStr + q < 2 ^ w)
    (hOpsDisj : opsPtr + 7 * (opsLen + serialNumOps) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + serialArgsCap CS q < 2 ^ w)
    (hOpsHalf : opsLen + serialNumOps < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {tE csE qE rE wE gOE inOE inSE : HExpr}
    (htD : tE.depth ≤ 32) (hcsD : csE.depth ≤ 32) (hqD : qE.depth ≤ 32)
    (hrD : rE.depth ≤ 32) (hwD : wE.depth ≤ 32) (hgD : gOE.depth ≤ 32)
    (hiOD : inOE.depth ≤ 32) (hiSD : inSE.depth ≤ 32)
    (htV : tE.VarsIn 32 (2 ^ w)) (hcsV : csE.VarsIn 32 (2 ^ w)) (hqV : qE.VarsIn 32 (2 ^ w))
    (hrV : rE.VarsIn 32 (2 ^ w)) (hwV : wE.VarsIn 32 (2 ^ w)) (hgV : gOE.VarsIn 32 (2 ^ w))
    (hiOV : inOE.VarsIn 32 (2 ^ w)) (hiSV : inSE.VarsIn 32 (2 ^ w))
    (htE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      tE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' tE = some tagOff)
    (hcsE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      csE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' csE = some CS)
    (hqE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      qE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' qE = some q)
    (hrE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      rE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' rE = some L.R)
    (hwE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      wE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' wE = some L.W)
    (hgOE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      gOE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' gOE = some L.gOff)
    (hiOE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      inOE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' inOE = some L.inOff)
    (hiSE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff,
      dvSrInOff, dvSrInStr, dvSrCs] → wm' x = wm x) →
      inSE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' inSE = some L.inStr)
    {rem : ℕ} (hrem : s1EmitSerialCost CS q w +
      hExprCost w tE + hExprCost w csE + hExprCost w qE + hExprCost w rE + hExprCost w wE +
      hExprCost w gOE + hExprCost w inOE + hExprCost w inSE ≤ rem) :
    let ops := (serialCons CS q F L).map fun C => (C.shiftTag tagOff).toSymOp
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hS1EmitSerial tE csE qE rE wE gOE inOE inSE) wm om rem =
        some (wm', om, rem') ∧
      rem - (s1EmitSerialCost CS q w +
        hExprCost w tE + hExprCost w csE + hExprCost w qE + hExprCost w rE + hExprCost w wE +
        hExprCost w gOE + hExprCost w inOE + hExprCost w inSE) ≤ rem' ∧
      wm' dvS1OpsLen = opsLen + serialNumOps ∧
      wm' dvHeap = hp0 + serialArgsCap CS q ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (hp0 + serialArgsCap CS q) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvSrTagOff, dvSrCS, dvSrQ, dvSrR, dvSrW, dvSrGOff, dvSrInOff,
          dvSrInStr, dvSrCs, dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvSrA0, dvSrA1,
          dvSrA2, dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * (opsLen + serialNumOps) ≤ x) →
        (x < hp0 ∨ hp0 + serialArgsCap CS q ≤ x) → wm' x = wm x) := by
  intro ops
  obtain ⟨w9, r9, hevPre, hr9, w9_lt, hS9, hk9⟩ :=
    serial_load_regs hw (by omega) L hCs_half hwm htD hcsD hqD hrD hwD hgD hiOD hiSD
      htV hcsV hqV hrV hwV hgV hiOV hiSV htE hcsE hqE hrE hwE hgOE hiOE hiSE
      (om := om) (rem := rem) (by dsimp only [s1EmitSerialCost] at hrem; omega)
  have h9_op : w9 dvS1OpsPtr = opsPtr := (hk9 dvS1OpsPtr (by decide) (by decide)).trans hOP
  have h9_ol : w9 dvS1OpsLen = opsLen := (hk9 dvS1OpsLen (by decide) (by decide)).trans hOL
  have h9_hp : w9 dvHeap = hp0 := (hk9 dvHeap (by decide) (by decide)).trans hHp
  obtain ⟨wF, rF, eF, hrF, vF_ol, vF_hp, hmemF, hfrF⟩ :=
    evalMemStmt_hS1EmitSerialCore hw F L hTagW hCS_half hCs_half hW_half hRW_w hLayout_w hIn_w
      hOpsDisj hOps200 hHpW hOpsHalf (om := om) (rem := r9) w9_lt hS9 h9_op h9_ol h9_hp
      (by dsimp only [s1EmitSerialCost] at hrem; omega)
  refine ⟨wF, rF, hevPre hS1EmitSerialCore wF rF eF,
    by dsimp only [s1EmitSerialCost] at hrem ⊢; omega,
    vF_ol, vF_hp, hmemF, fun x hx hnot hdo hdh =>
      (hfrF x hx (fun h => hnot (mem_sub_all h)) hdo hdh).trans
        (hk9 x hx (fun h => hnot (mem_sub_all h)))⟩

end MemStmtDiag

end Superlinear.CompressionBridge
