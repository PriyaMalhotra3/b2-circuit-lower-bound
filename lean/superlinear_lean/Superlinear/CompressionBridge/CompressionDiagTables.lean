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

public import Superlinear.CompressionBridge.CompressionDiagEmit
public import Superlinear.CompressionBridge.CompressionDiagCanonPure

/-!
# Compression-to-Diag Extra Scalar Slots, Static Tables, and Constructive Init Graph
(`§4B.2c.0–§4B.2c.3a`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### §4B.2c–§4B.5: `MemStmt` Graph Compilation and `closedVal = 1 + Z_comp` -/

section MemStmtDiag

/-! #### §4B.2c.0: Extra Scalar Slots (`201..269`), Rejection & Choice Helpers -/

def dvDeg4Ptr : ℕ := 201
def dvSixIdxPtr : ℕ := 202
def dvDIdxPtr : ℕ := 203
def dvChoicePtr : ℕ := 204
def dvChoiceEnd : ℕ := 205
def dvCurStep : ℕ := 206
def dvBBits : ℕ := 207
def dvStepK : ℕ := 208
def dvInBasePtr : ℕ := 209
def dvColArrPtr : ℕ := 210
def dvPhiArrPtr : ℕ := 211
def dvS0Ptr : ℕ := 212
def dvS1Ptr : ℕ := 213
def dvS2Ptr : ℕ := 214
def dvS3Ptr : ℕ := 215
def dvS4Ptr : ℕ := 216
def dvS5Ptr : ℕ := 217
def dvStepTbl : ℕ := 218
def dvLayoutL : ℕ := 219
def dvChildV : ℕ := 220
def dvChildBase : ℕ := 221
def dvOpsDst : ℕ := 222
def dvCopPtr : ℕ := 223
def dvCopLen : ℕ := 224
def dvChCnt : ℕ := 225
def dvChArrPtr : ℕ := 226
def dvRunPref : ℕ := 227
def dvHidSum : ℕ := 228
def dvOpPtr : ℕ := 229
def dvOpCnt : ℕ := 230
def dvOpX : ℕ := 231
def dvOpCkt : ℕ := 232
def dvOpNArgs : ℕ := 233
def dvOpArgs : ℕ := 234
def dvNewArgs : ℕ := 235
def dvNewOpPtr : ℕ := 236
def dvTmpA : ℕ := 237
def dvTmpB : ℕ := 238
def dvTmpC : ℕ := 239
def dvTmpD : ℕ := 240
def dvTmpE : ℕ := 241
def dvTmpF : ℕ := 242
def dvAux0 : ℕ := 243
def dvAux1 : ℕ := 244
def dvAux2 : ℕ := 245
def dvAux3 : ℕ := 246
def dvAux4 : ℕ := 247
def dvP0 : ℕ := 248
def dvP1 : ℕ := 249
def dvP2 : ℕ := 250
def dvP3 : ℕ := 251
def dvWireOff : ℕ := 252
def dvValS : ℕ := 253
def dvS1VertIdx : ℕ := 254
def dvTermBase : ℕ := 255
def dvScoreT : ℕ := 256
def dvScoreF : ℕ := 257
def dvWUMaskPtr : ℕ := 258
def dvWUOffPtr : ℕ := 259
def dvWUCnt : ℕ := 260
def dvWUTot : ℕ := 261
def dvArcPtr : ℕ := 262
def dvJobOutPtr : ℕ := 263
def dvTermSPtr : ℕ := 264
def dvLibOff : ℕ := 265
def dvNetPtr : ℕ := 266
def dvS1Tot : ℕ := 267
def dvS1MaxA : ℕ := 268
def dvS1MaxWc : ℕ := 269

def diagChoiceBase : ℕ := 300

private lemma hEvalHExpr_band {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e₁ = some a) (h2 : evalHExpr w R A Dc wm e₂ = some b) :
    evalHExpr w R A Dc wm (.bin .band e₁ e₂) = some (a &&& b) := by
  simp only [evalHExpr, h1, h2, evalMemBinOp]

lemma hEvalHExpr_shl {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e₁ = some a) (h2 : evalHExpr w R A Dc wm e₂ = some b)
    (hb : b < w) (hlt : a * 2 ^ b < 2 ^ w) :
    evalHExpr w R A Dc wm (.bin .shl e₁ e₂) = some (a * 2 ^ b) := by
  simp only [evalHExpr, h1, h2, evalMemBinOp, if_pos hb, Nat.shiftLeft_eq, ramWordMask,
    Nat.mod_eq_of_lt hlt]

private lemma hEvalHExpr_shr {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e₁ = some a) (h2 : evalHExpr w R A Dc wm e₂ = some b)
    (hb : b < w) (hlt : a / 2 ^ b < 2 ^ w) :
    evalHExpr w R A Dc wm (.bin .shr e₁ e₂) = some (a / 2 ^ b) := by
  simp only [evalHExpr, h1, h2, evalMemBinOp, if_pos hb, Nat.shiftRight_eq_div_pow, ramWordMask,
    Nat.mod_eq_of_lt hlt]

private def hFail : MemStmt := hAssertZero (eC 1)

def hAssertLt (e₁ e₂ : HExpr) : MemStmt :=
  hAssertZero (.bin .sub (eC 1) (.bin .ult e₁ e₂))

private lemma hFail_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) : hFail.AllSlotsLt (2 ^ w) :=
  hAssertZero_allSlotsLt w (eC 1) h32 (by decide) trivial

private lemma hFail_maxConst {Bnd : ℕ} (h1 : 1 < Bnd) : hFail.maxConst < Bnd := by
  dsimp only [hFail, hAssertZero]
  refine (mSeqList_maxConst _).trans_lt ?_
  simp [compileHExpr_maxConst, HExpr.maxConst, MemStmt.maxConst]; omega

private lemma hFail_noStoreOut : hFail.NoStoreOut = true := by
  dsimp only [hFail, hAssertZero]
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact MemStmt.noStoreOut_compileHExpr _ _
  · simp [MemStmt.NoStoreOut]
  · simp [MemStmt.NoStoreOut]

lemma hAssertLt_allSlotsLt (w : ℕ) (e₁ e₂ : HExpr) (h32 : 32 ≤ 2 ^ w)
    (hd : max e₁.depth e₂.depth + 2 ≤ 32)
    (hv : e₁.VarsIn 32 (2 ^ w) ∧ e₂.VarsIn 32 (2 ^ w)) :
    (hAssertLt e₁ e₂).AllSlotsLt (2 ^ w) :=
  hAssertZero_allSlotsLt w _ h32 (by dsimp only [HExpr.depth]; omega) ⟨trivial, hv⟩

lemma hAssertLt_noStoreOut (e₁ e₂ : HExpr) :
    (hAssertLt e₁ e₂).NoStoreOut = true := by
  dsimp only [hAssertLt, hAssertZero]
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact MemStmt.noStoreOut_compileHExpr _ _
  · simp [MemStmt.NoStoreOut]
  · simp [MemStmt.NoStoreOut]

lemma hAssertLt_maxConst (e₁ e₂ : HExpr) :
    (hAssertLt e₁ e₂).maxConst ≤ max 1 (max e₁.maxConst e₂.maxConst) := by
  dsimp only [hAssertLt, hAssertZero]
  refine (mSeqList_maxConst _).trans ?_
  simp [compileHExpr_maxConst, HExpr.maxConst, MemStmt.maxConst]

private lemma hReject_hFail {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 2 ≤ w)
    (m : SeqMachine) (r rem : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0) (hrem : 84 ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w hFail).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w hFail) m r rem = none :=
  hReject_hAssertZero hw (e := eC 1) (val := 1) (by decide) trivial m r rem hwm hp hh hz
    trivial (evalHExpr_const (Nat.one_lt_two_pow (by omega))) (by decide)
    (by dsimp only [hExprCost]; omega) hpc

lemma hRun_hAssertLt {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 2 ≤ w)
    {e₁ e₂ : HExpr} {wm om : ℕ → ℕ} {rem v₁ v₂ : ℕ}
    (hd : max e₁.depth e₂.depth + 2 ≤ 32)
    (hv : e₁.VarsIn 32 (2 ^ w) ∧ e₂.VarsIn 32 (2 ^ w)) (hwm : ∀ a, wm a < 2 ^ w)
    (hl : e₁.LoadsGe 32 w R A Dc wm ∧ e₂.LoadsGe 32 w R A Dc wm)
    (he1 : evalHExpr w R A Dc wm e₁ = some v₁) (he2 : evalHExpr w R A Dc wm e₂ = some v₂)
    (hlt : v₁ < v₂) (hrem : hExprCost w e₁ + hExprCost w e₂ + 168 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssertLt e₁ e₂) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w e₁ + hExprCost w e₂ + 168) ≤ rem' ∧
      (∀ a, 32 ≤ a → wm' a = wm a) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hult : evalHExpr w R A Dc wm (eUlt e₁ e₂) = some 1 := by
    rw [evalHExpr_ult he1 he2, if_pos hlt]
  have hev : evalHExpr w R A Dc wm (.bin .sub (eC 1) (.bin .ult e₁ e₂)) = some 0 :=
    evalHExpr_sub (evalHExpr_const h1) hult h1 h1 le_rfl
  have hcost : hExprCost w (.bin .sub (eC 1) (.bin .ult e₁ e₂)) + 66 =
      hExprCost w e₁ + hExprCost w e₂ + 168 := by
    dsimp only [hExprCost]; omega
  rw [← hcost]
  exact hRun_hAssertZero (by omega) (by dsimp only [HExpr.depth]; omega) ⟨trivial, hv⟩ hwm
    ⟨trivial, hl⟩ hev (by omega)

lemma hReject_hAssertLt {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 2 ≤ w)
    {e₁ e₂ : HExpr} (hd : max e₁.depth e₂.depth + 2 ≤ 32)
    (hv : e₁.VarsIn 32 (2 ^ w) ∧ e₂.VarsIn 32 (2 ^ w))
    (m : SeqMachine) (r rem v₁ v₂ : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0)
    (hl : e₁.LoadsGe 32 w R A Dc m.workMem ∧ e₂.LoadsGe 32 w R A Dc m.workMem)
    (he1 : evalHExpr w R A Dc m.workMem e₁ = some v₁)
    (he2 : evalHExpr w R A Dc m.workMem e₂ = some v₂)
    (hle : v₂ ≤ v₁) (hrem : hExprCost w e₁ + hExprCost w e₂ + 168 ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hAssertLt e₁ e₂)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (hAssertLt e₁ e₂)) m r rem =
      none := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hult : evalHExpr w R A Dc m.workMem (eUlt e₁ e₂) = some 0 := by
    rw [evalHExpr_ult he1 he2, if_neg (by omega)]
  have hev : evalHExpr w R A Dc m.workMem (.bin .sub (eC 1) (.bin .ult e₁ e₂)) = some 1 :=
    evalHExpr_sub (evalHExpr_const h1) hult h1 (Nat.two_pow_pos w) (Nat.zero_le 1)
  have hcost : hExprCost w (.bin .sub (eC 1) (.bin .ult e₁ e₂)) + 66 =
      hExprCost w e₁ + hExprCost w e₂ + 168 := by
    dsimp only [hExprCost]; omega
  exact hReject_hAssertZero hw (e := .bin .sub (eC 1) (.bin .ult e₁ e₂)) (val := 1)
    (by dsimp only [HExpr.depth]; omega) ⟨trivial, hv⟩ m r rem hwm hp hh hz ⟨trivial, hl⟩
    hev (by decide) (by omega) hpc

/-- Cost upper bound for `hReadChoiceBitsLE`. -/
def readChoiceCost (costE bBits : ℕ) : ℕ :=
  2 * costE + bBits * 750 + 500

private lemma readChoice_run_arith {cE b rem rem1 rem2 remF : ℕ}
    (_h0 : 2 * cE + b * 750 + 500 ≤ rem)
    (h1 : rem - (cE + 150 + 168) ≤ rem1)
    (h2 : rem1 - (18 + 24) ≤ rem2)
    (hF : rem2 - ((18 + 24) + (cE + 24) + ((b - 0) * (576 + 174) + 36)) ≤ remF) :
    rem - (2 * cE + b * 750 + 500) ≤ remF := by
  rw [Nat.sub_zero] at hF
  rw [Nat.sub_le_iff_le_add] at h1 h2 hF ⊢
  linarith

private lemma readChoice_rej_arith {cE b k0 rem rem1 rem1' rem2 rem2' : ℕ}
    (hk : k0 + 1 ≤ b)
    (h0 : 2 * cE + b * 750 + 500 ≤ rem)
    (h1 : rem - (cE + 150 + 168) ≤ rem1) (h1' : rem1 ≤ rem1')
    (h2 : rem1' - (18 + 24) ≤ rem2) (h2' : rem2 ≤ rem2') :
    (18 + 24) + (cE + 24) + (k0 * (576 + 150) + (24 + 12 + 300)) ≤ rem2' := by
  rw [Nat.sub_le_iff_le_add] at h1 h2
  linarith

/-- Read `bBits` little-endian choice bits from `[dvChoicePtr .. dvChoicePtr + bBits)` into
`dstSlot`, rejecting if `dvChoiceEnd < dvChoicePtr + bBits` or any bit `≥ 2`. -/
def hReadChoiceBitsLE (bBitsE : HExpr) (dstSlot : ℕ) : MemStmt :=
  mSeqList [
    hAssertLt bBitsE (.bin .sub (.bin .add (eV dvChoiceEnd) (eC 1)) (eV dvChoicePtr)),
    hAssign dstSlot (eC 0),
    hForRange dvI dvIBnd (eC 0) bBitsE (mSeqList [
      hAssign dvTmpB (eLoad (eV dvChoicePtr)),
      hAssertLt (eV dvTmpB) (eC 2),
      hAssign dstSlot (.bin .add (eV dstSlot) (.bin .shl (eV dvTmpB) (eV dvI))),
      hAssign dvChoicePtr (.bin .add (eV dvChoicePtr) (eC 1))
    ])
  ]

lemma hReadChoiceBitsLE_allSlotsLt (w : ℕ) (bBitsE : HExpr) (dstSlot : ℕ)
    (h32 : 32 ≤ 2 ^ w) (h240 : 240 ≤ 2 ^ w) (hdst : 32 ≤ dstSlot ∧ dstSlot < 2 ^ w)
    (hd : bBitsE.depth ≤ 30) (hv : bBitsE.VarsIn 32 (2 ^ w)) :
    (hReadChoiceBitsLE bBitsE dstSlot).AllSlotsLt (2 ^ w) := by
  dsimp only [hReadChoiceBitsLE]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssertLt_allSlotsLt w _ _ h32 (by dsimp only [HExpr.depth]; omega)
      ⟨hv, ⟨⟨⟨by dsimp only [dvChoiceEnd]; omega, by dsimp only [dvChoiceEnd]; omega⟩, trivial⟩,
        ⟨by dsimp only [dvChoicePtr]; omega, by dsimp only [dvChoicePtr]; omega⟩⟩⟩
  · exact hAssign_allSlotsLt w dstSlot _ hdst.2 h32 (by decide) trivial
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32
      ⟨by dsimp only [dvI]; omega, by dsimp only [dvI]; omega⟩ (by dsimp only [dvIBnd]; omega)
      (by decide) (by omega) trivial hv ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl
    · exact hAssign_allSlotsLt w dvTmpB _ (by dsimp only [dvTmpB]; omega) h32 (by decide)
        ⟨by dsimp only [dvChoicePtr]; omega, by dsimp only [dvChoicePtr]; omega⟩
    · exact hAssertLt_allSlotsLt w _ _ h32 (by decide)
        ⟨⟨by dsimp only [dvTmpB]; omega, by dsimp only [dvTmpB]; omega⟩, trivial⟩
    · exact hAssign_allSlotsLt w dstSlot _ hdst.2 h32 (by simp [HExpr.depth])
        ⟨hdst,
          ⟨⟨by dsimp only [dvTmpB]; omega, by dsimp only [dvTmpB]; omega⟩,
           ⟨by dsimp only [dvI]; omega, by dsimp only [dvI]; omega⟩⟩⟩
    · exact hAssign_allSlotsLt w dvChoicePtr _ (by dsimp only [dvChoicePtr]; omega) h32
        (by decide) ⟨⟨by dsimp only [dvChoicePtr]; omega, by dsimp only [dvChoicePtr]; omega⟩,
          trivial⟩

lemma hReadChoiceBitsLE_maxConst (bBitsE : HExpr) (dstSlot : ℕ) :
    (hReadChoiceBitsLE bBitsE dstSlot).maxConst ≤ max 2 bBitsE.maxConst := by
  dsimp only [hReadChoiceBitsLE]
  refine (mSeqList_maxConst _).trans ?_
  simp only [List.foldl, hAssign_maxConst, hForRange_maxConst, HExpr.maxConst]
  have h1 := hAssertLt_maxConst bBitsE
    (.bin .sub (.bin .add (eV dvChoiceEnd) (eC 1)) (eV dvChoicePtr))
  have h2 := hAssertLt_maxConst (eV dvTmpB) (eC 2)
  simp only [HExpr.maxConst] at h1 h2
  have hmc : (mSeqList [
      hAssign dvTmpB (eLoad (eV dvChoicePtr)),
      hAssertLt (eV dvTmpB) (eC 2),
      hAssign dstSlot (.bin .add (eV dstSlot) (.bin .shl (eV dvTmpB) (eV dvI))),
      hAssign dvChoicePtr (.bin .add (eV dvChoicePtr) (eC 1))]).maxConst ≤ 2 := by
    refine (mSeqList_maxConst _).trans ?_
    simp only [List.foldl, hAssign_maxConst, HExpr.maxConst]
    omega
  omega

lemma hReadChoiceBitsLE_noStoreOut (bBitsE : HExpr) (dstSlot : ℕ) :
    (hReadChoiceBitsLE bBitsE dstSlot).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssertLt_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · refine hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s' hs' => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl
    · exact hAssign_noStoreOut _ _
    · exact hAssertLt_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _

/-- Shared single-step body lemma for `hReadChoiceBitsLE` when the next bit `< 2`. -/
lemma evalMemStmt_hReadChoiceStep {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 9 ≤ w) (dstSlot : ℕ) (hdst : 32 ≤ dstSlot ∧ dstSlot < 300)
    (hne_dst : dstSlot ∉ [dvChoicePtr, dvChoiceEnd, dvI, dvIBnd, dvTmpB])
    {cp ce bBits k acc : ℕ} (hcp300 : 300 ≤ cp) (hk_lt : k < bBits) (hb_w : bBits ≤ w)
    (hfit : cp + bBits ≤ ce) (hce_w : ce + 1 < 2 ^ w)
    (w' om : ℕ → ℕ) (rem' : ℕ) (hw'lt : ∀ a, w' a < 2 ^ w)
    (hwb : w' dvIBnd = bBits) (hwi : w' dvI = k) (hwc : w' dvChoiceEnd = ce)
    (hwp : w' dvChoicePtr = cp + k) (hws : w' dstSlot = acc) (hw_acc : acc < 2 ^ k)
    (hbit_lt : w' (cp + k) < 2) (hrem' : 576 ≤ rem') :
    let body := mSeqList [
      hAssign dvTmpB (eLoad (eV dvChoicePtr)),
      hAssertLt (eV dvTmpB) (eC 2),
      hAssign dstSlot (.bin .add (eV dstSlot) (.bin .shl (eV dvTmpB) (eV dvI))),
      hAssign dvChoicePtr (.bin .add (eV dvChoicePtr) (eC 1))
    ]
    ∃ wm' rem1,
      evalMemStmt w R A u Dc body w' om rem' = some (wm', om, rem1) ∧
      rem' - 576 ≤ rem1 ∧
      wm' dvIBnd = bBits ∧ wm' dvI = k ∧ wm' dvChoiceEnd = ce ∧
      wm' dvChoicePtr = cp + (k + 1) ∧
      wm' dstSlot = acc + w' (cp + k) * 2 ^ k ∧
      wm' dstSlot < 2 ^ (k + 1) ∧
      (∀ x, 32 ≤ x → x ∉ [dstSlot, dvChoicePtr, dvTmpB] → wm' x = w' x) := by
  intro body
  have h512 : 512 ≤ 2 ^ w := by
    calc 512 = 2 ^ 9 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by omega
  have hk_w : k < w := lt_of_lt_of_le hk_lt hb_w
  have hcpk_32 : 32 ≤ cp + k := by omega
  have hcpk1_w : cp + (k + 1) < 2 ^ w := by omega
  have h2k1_w : 2 ^ (k + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ := evalMemStmt_hAssign
    (R := R) (A := A) (u := u) (Dc := Dc) (dst := dvTmpB) (e := eLoad (eV dvChoicePtr))
    (om := om) (rem := rem') (val := w' (cp + k)) (by omega) (by decide)
    ⟨by dsimp [dvChoicePtr]; omega, by dsimp [dvChoicePtr]; omega⟩ hw'lt
    ⟨trivial, cp + k, by simp [evalHExpr, hwp], hcpk_32⟩
    (by simp [evalHExpr, hwp])
    (by dsimp only [hExprCost]; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem' _ w' om wm1 om rem1 hev1
    hw'lt).2
  have htb1 : wm1 dvTmpB = w' (cp + k) := hv1
  have hb_lt1 : wm1 dvTmpB < 2 := by rw [htb1]; exact hbit_lt
  obtain ⟨wm2, rem2, hev2, hrem2, hfr2⟩ := hRun_hAssertLt
    (R := R) (A := A) (u := u) (Dc := Dc) (e₁ := eV dvTmpB) (e₂ := eC 2)
    (om := om) (rem := rem1) (by omega) (by decide)
    ⟨⟨by dsimp [dvTmpB]; omega, by dsimp [dvTmpB]; omega⟩, trivial⟩ hwm1_lt ⟨trivial, trivial⟩
    (evalHExpr_var dvTmpB) (evalHExpr_const h2_w) hb_lt1
    (by dsimp only [hExprCost] at hrem1 ⊢; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have hkeep2 : ∀ x, 32 ≤ x → x ≠ dvTmpB → wm2 x = w' x := fun x hx hne =>
    (hfr2 x hx).trans (hfr1 x hx hne)
  have hm2_dst : wm2 dstSlot = acc :=
    (hkeep2 dstSlot hdst.1 (fun h => hne_dst (by simp [h]))).trans hws
  have hm2_tb : wm2 dvTmpB = w' (cp + k) := (hfr2 dvTmpB (by dsimp [dvTmpB]; omega)).trans htb1
  have hm2_i : wm2 dvI = k := (hkeep2 dvI (by dsimp [dvI]; omega) (by decide)).trans hwi
  have hshl_bd : wm2 dvTmpB * 2 ^ k < 2 ^ w := by
    rw [hm2_tb]
    have hpowk : 2 ^ k < 2 ^ (k + 1) :=
      Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
    have : w' (cp + k) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    omega
  have hsum_bd : acc + w' (cp + k) * 2 ^ k < 2 ^ (k + 1) := by
    have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    have : w' (cp + k) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    omega
  have he_shl := hEvalHExpr_shl (w := w) (R := R) (A := A) (Dc := Dc) (wm := wm2)
    (evalHExpr_var dvTmpB) (evalHExpr_var dvI)
    (by rw [hm2_i]; exact hk_w) (by rw [hm2_i]; exact hshl_bd)
  have he_add := evalHExpr_add (evalHExpr_var dstSlot) he_shl
    (by rw [hm2_dst, hm2_tb, hm2_i]; exact lt_of_lt_of_le hsum_bd h2k1_w)
  obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ := evalMemStmt_hAssign
    (R := R) (A := A) (u := u) (Dc := Dc) (dst := dstSlot)
    (e := .bin .add (eV dstSlot) (.bin .shl (eV dvTmpB) (eV dvI)))
    (om := om) (rem := rem2) (by omega) (by simp [HExpr.depth])
    ⟨⟨hdst.1, by omega⟩, ⟨⟨by dsimp [dvTmpB]; omega, by dsimp [dvTmpB]; omega⟩,
      ⟨by dsimp [dvI]; omega, by dsimp [dvI]; omega⟩⟩⟩
    hwm2_lt ⟨trivial, ⟨trivial, trivial⟩⟩ he_add
    (by dsimp only [hExprCost] at hrem1 hrem2 ⊢; omega)
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3
    hwm2_lt).2
  have hm3_dst : wm3 dstSlot = acc + w' (cp + k) * 2 ^ k := by
    rw [hv3, hm2_dst, hm2_tb, hm2_i]
  have hm3_cp : wm3 dvChoicePtr = cp + k :=
    (hfr3 dvChoicePtr (by dsimp [dvChoicePtr]; omega)
      (fun h => hne_dst (by simp [h]))).trans
      ((hkeep2 dvChoicePtr (by dsimp [dvChoicePtr]; omega) (by decide)).trans hwp)
  have he_cp := evalHExpr_add (w := w) (R := R) (A := A) (Dc := Dc) (wm := wm3)
    (evalHExpr_var dvChoicePtr) (evalHExpr_const h1_w)
    (by rw [hm3_cp, Nat.add_assoc]; exact hcpk1_w)
  obtain ⟨wm4, rem4, hev4, hrem4, hv4, hfr4⟩ := evalMemStmt_hAssign
    (R := R) (A := A) (u := u) (Dc := Dc) (dst := dvChoicePtr)
    (e := .bin .add (eV dvChoicePtr) (eC 1)) (om := om) (rem := rem3)
    (by omega) (by decide)
    ⟨⟨by dsimp [dvChoicePtr]; omega, by dsimp [dvChoicePtr]; omega⟩, trivial⟩
    hwm3_lt ⟨trivial, trivial⟩ he_cp
    (by dsimp only [hExprCost] at hrem1 hrem2 hrem3 ⊢; omega)
  have hkeep4 : ∀ x, 32 ≤ x → x ∉ [dstSlot, dvChoicePtr, dvTmpB] → wm4 x = w' x := by
    intro x hx hnot
    have hx1 : x ≠ dvChoicePtr := fun h => hnot (by simp [h])
    have hx2 : x ≠ dstSlot := fun h => hnot (by simp [h])
    have hx3 : x ≠ dvTmpB := fun h => hnot (by simp [h])
    exact (hfr4 x hx hx1).trans ((hfr3 x hx hx2).trans (hkeep2 x hx hx3))
  have hev_all : evalMemStmt w R A u Dc body w' om rem' = some (wm4, om, rem4) :=
    hMemStmt_seq_eq (by omega) hw'lt hev1
      (hMemStmt_seq_eq (by omega) hwm1_lt hev2
        (hMemStmt_seq_eq (by omega) hwm2_lt hev3 hev4))
  have hnot_ib : dvIBnd ∉ [dstSlot, dvChoicePtr, dvTmpB] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h)
    · exact hne_dst (by simp [h])
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hnot_i : dvI ∉ [dstSlot, dvChoicePtr, dvTmpB] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h)
    · exact hne_dst (by simp [h])
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hnot_ce : dvChoiceEnd ∉ [dstSlot, dvChoicePtr, dvTmpB] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h)
    · exact hne_dst (by simp [h])
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  refine ⟨wm4, rem4, hev_all, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hkeep4⟩
  · dsimp only [hExprCost] at hrem1 hrem2 hrem3 hrem4; omega
  · exact (hkeep4 dvIBnd (by dsimp [dvIBnd]; omega) hnot_ib).trans hwb
  · exact (hkeep4 dvI (by dsimp [dvI]; omega) hnot_i).trans hwi
  · exact (hkeep4 dvChoiceEnd (by dsimp [dvChoiceEnd]; omega) hnot_ce).trans hwc
  · rw [hv4, hm3_cp, Nat.add_assoc]
  · exact (hfr4 dstSlot hdst.1 (fun h => hne_dst (by simp [h]))).trans hm3_dst
  · rw [(hfr4 dstSlot hdst.1 (fun h => hne_dst (by simp [h]))).trans hm3_dst]; exact hsum_bd

lemma evalMemStmt_hReadChoiceBitsLE {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 9 ≤ w) (bBitsE : HExpr) (dstSlot : ℕ)
    (hdst : 32 ≤ dstSlot ∧ dstSlot < 300)
    (hne_dst : dstSlot ∉ [dvChoicePtr, dvChoiceEnd, dvI, dvIBnd, dvTmpB])
    (hd : bBitsE.depth ≤ 30) (hv : bBitsE.VarsIn 32 (2 ^ w))
    (wm om : ℕ → ℕ) (rem cp ce bBits : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hcp : wm dvChoicePtr = cp) (hce : wm dvChoiceEnd = ce)
    (hcp300 : 300 ≤ cp) (hce_w : ce + 1 < 2 ^ w) (hcp_le : cp ≤ ce)
    (hb_w : bBits ≤ w) (hfit : cp + bBits ≤ ce)
    (hbE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dstSlot, dvI] → wm' x = wm x) →
      bBitsE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' bBitsE = some bBits)
    (hbits : ∀ j : Fin bBits, wm (cp + j.val) < 2)
    (hrem : readChoiceCost (hExprCost w bBitsE) bBits ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hReadChoiceBitsLE bBitsE dstSlot) wm om rem = some (wm', om, rem') ∧
      rem - readChoiceCost (hExprCost w bBitsE) bBits ≤ rem' ∧
      wm' dvChoicePtr = cp + bBits ∧
      wm' dstSlot = ∑ j : Fin bBits, wm (cp + j.val) * 2 ^ j.val ∧
      (∀ x, 32 ≤ x → x ∉ [dstSlot, dvChoicePtr, dvI, dvIBnd, dvTmpB] → wm' x = wm x) := by
  have h512 : 512 ≤ 2 ^ w := by
    calc 512 = 2 ^ 9 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hbw_lt : bBits < 2 ^ w := lt_of_le_of_lt hb_w Nat.lt_two_pow_self
  have hb0 := hbE wm (fun _ _ _ => rfl)
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  let limE : HExpr := .bin .sub (.bin .add (eV dvChoiceEnd) (eC 1)) (eV dvChoicePtr)
  have hlim_ev : evalHExpr w R A Dc wm limE = some (ce + 1 - cp) :=
    evalHExpr_sub (evalHExpr_add (by simp [evalHExpr, hce]) (evalHExpr_const h1_w) hce_w)
      (by simp [evalHExpr, hcp]) hce_w (by omega) (by omega)
  have hcost_lim : hExprCost w limE = 150 := by simp [limE, hExprCost]
  obtain ⟨wm1, rem1, hev1, hrem1, hfr1⟩ := hRun_hAssertLt
    (R := R) (A := A) (u := u) (Dc := Dc) (e₁ := bBitsE) (e₂ := limE) (om := om) (rem := rem)
    (by omega) (by dsimp only [limE, HExpr.depth]; omega)
    ⟨hv, ⟨⟨⟨by dsimp only [dvChoiceEnd]; omega, by dsimp only [dvChoiceEnd]; omega⟩, trivial⟩,
      ⟨by dsimp only [dvChoicePtr]; omega, by dsimp only [dvChoicePtr]; omega⟩⟩⟩
    hwm ⟨hb0.1, ⟨⟨trivial, trivial⟩, trivial⟩⟩
    hb0.2 hlim_ev (by omega) (by dsimp only [readChoiceCost] at hrem; rw [hcost_lim]; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have h0_ev : evalHExpr w R A Dc wm1 (eC 0) = some 0 :=
    evalHExpr_const (Nat.two_pow_pos w)
  obtain ⟨wm2, rem2, hev2, hrem2, hdst2, hfr2⟩ := evalMemStmt_hAssign
    (R := R) (A := A) (u := u) (Dc := Dc) (dst := dstSlot) (e := eC 0) (om := om) (rem := rem1)
    (by omega) (by decide) trivial hwm1_lt trivial h0_ev
    (by rw [hcost_lim] at hrem1; dsimp only [hExprCost, readChoiceCost] at hrem hrem1 ⊢; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have hkeep2 : ∀ x, 32 ≤ x → x ≠ dstSlot → wm2 x = wm x := fun x hx hxne =>
    (hfr2 x hx hxne).trans (hfr1 x hx)
  have hcp_not : dvChoicePtr ≠ dstSlot := fun h => hne_dst (by simp [h])
  have hce_not : dvChoiceEnd ≠ dstSlot := fun h => hne_dst (by simp [h])
  have hb_not : dvIBnd ≠ dstSlot := fun h => hne_dst (by simp [h])
  have hi_not : dvI ≠ dstSlot := fun h => hne_dst (by simp [h])
  let body := mSeqList [
    hAssign dvTmpB (eLoad (eV dvChoicePtr)),
    hAssertLt (eV dvTmpB) (eC 2),
    hAssign dstSlot (.bin .add (eV dstSlot) (.bin .shl (eV dvTmpB) (eV dvI))),
    hAssign dvChoicePtr (.bin .add (eV dvChoicePtr) (eC 1))
  ]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w' =>
    n ≤ bBits ∧ w' dvIBnd = bBits ∧ w' dvI = bBits - n ∧ w' dvChoiceEnd = ce ∧
    w' dvChoicePtr = cp + (bBits - n) ∧
    w' dstSlot = ∑ j : Fin (bBits - n), wm (cp + j.val) * 2 ^ j.val ∧
    w' dstSlot < 2 ^ (bBits - n) ∧
    (∀ x, 32 ≤ x → x ∉ [dstSlot, dvChoicePtr, dvI, dvIBnd, dvTmpB] → w' x = wm x)
  have hInv_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, hec, hp, hs, hlt, hfr⟩
    exact ⟨hn, (heq dvIBnd (by dsimp [dvIBnd]; omega)).symm.trans hb,
      (heq dvI (by dsimp [dvI]; omega)).symm.trans hi,
      (heq dvChoiceEnd (by dsimp [dvChoiceEnd]; omega)).symm.trans hec,
      (heq dvChoicePtr (by dsimp [dvChoicePtr]; omega)).symm.trans hp,
      (heq dstSlot hdst.1).symm.trans hs, (heq dstSlot hdst.1) ▸ hlt,
      fun x hx hnot => (heq x hx).symm.trans (hfr x hx hnot)⟩
  have hInv_init : ∀ wm3, (∀ a, 32 ≤ a → wm3 a =
      Function.update (Function.update wm2 dvI 0) dvIBnd bBits a) →
      Inv (bBits - 0) wm3 := by
    intro wm3 hw3
    refine ⟨Nat.sub_le _ _, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx hnot => ?_⟩
    · rw [hw3 dvIBnd (by dsimp [dvIBnd]; omega), Function.update_self]
    · rw [hw3 dvI (by dsimp [dvI]; omega), Function.update_of_ne (by decide), Function.update_self,
        Nat.sub_zero, Nat.sub_self]
    · rw [hw3 dvChoiceEnd (by dsimp [dvChoiceEnd]; omega), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hkeep2 dvChoiceEnd (by dsimp [dvChoiceEnd]; omega)
        hce_not, hce]
    · rw [hw3 dvChoicePtr (by dsimp [dvChoicePtr]; omega), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hkeep2 dvChoicePtr (by dsimp [dvChoicePtr]; omega)
        hcp_not, hcp, Nat.sub_zero, Nat.sub_self, Nat.add_zero]
    · rw [hw3 dstSlot hdst.1, Function.update_of_ne hb_not.symm, Function.update_of_ne hi_not.symm,
        hdst2, Nat.sub_zero, Nat.sub_self]; simp
    · rw [hw3 dstSlot hdst.1, Function.update_of_ne hb_not.symm, Function.update_of_ne hi_not.symm,
        hdst2, Nat.sub_zero, Nat.sub_self]; decide
    · rw [hw3 x hx, Function.update_of_ne (fun h => hnot (by simp [h])),
        Function.update_of_ne (fun h => hnot (by simp [h]))]
      exact hkeep2 x hx (fun h => hnot (by simp [h]))
  have hInv_lo : ∀ n w', Inv n w' → w' dvIBnd = bBits ∧ w' dvI = bBits - n ∧
      (0 < n → w' dvI < bBits) := fun n w' ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun hn0 => by omega⟩
  have hStep : ∀ n w' o' rem', 0 < n → Inv n w' → (∀ a, w' a < 2 ^ w) → 576 ≤ rem' →
      ∃ wm' om' rm',
        evalMemStmt w R A u Dc body w' o' rem' = some (wm', om', rm') ∧
        rem' - 576 ≤ rm' ∧ wm' dvI = w' dvI ∧ wm' dvIBnd = w' dvIBnd ∧
        Inv (n - 1) (Function.update wm' dvI (w' dvI + 1)) := by
    intro n w' o' rem' hn0 ⟨hn, hwb, hwi, hwc, hwp, hws, hwlt, hwfr⟩ hw'lt hrem'
    let k := bBits - n
    have hk_lt : k < bBits := by dsimp only [k]; omega
    have hcpk_not : cp + k ∉ [dstSlot, dvChoicePtr, dvI, dvIBnd, dvTmpB] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h) <;> (try dsimp [dvChoicePtr, dvI, dvIBnd, dvTmpB] at h) <;> omega
    have hbit_eq : w' (cp + k) = wm (cp + k) := hwfr (cp + k) (by omega) hcpk_not
    have hbit_lt : w' (cp + k) < 2 := by rw [hbit_eq]; exact hbits ⟨k, hk_lt⟩
    obtain ⟨wm4, rem4, hev4, hrem4, hm4_b, hm4_i, hm4_ce, hm4_cp, hm4_dst, hm4_lt, hkeep4⟩ :=
      evalMemStmt_hReadChoiceStep hw dstSlot hdst hne_dst hcp300 hk_lt hb_w hfit hce_w w' o' rem'
        hw'lt hwb hwi hwc hwp hws (by rwa [← hws]) hbit_lt hrem'
    refine ⟨wm4, o', rem4, hev4, hrem4, by rw [hm4_i, hwi], by rw [hm4_b, hwb], ?_⟩
    have hnext_eq : bBits - (n - 1) = k + 1 := by omega
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by decide), hm4_b]
    · rw [Function.update_self, hwi, hnext_eq]
    · rw [Function.update_of_ne (by decide), hm4_ce]
    · rw [Function.update_of_ne (by decide), hm4_cp, hnext_eq]
    · rw [Function.update_of_ne hi_not.symm, hm4_dst, hbit_eq, hnext_eq, Fin.sum_univ_castSucc]
      simp [k]
    · rw [Function.update_of_ne hi_not.symm, hnext_eq]; exact hm4_lt
    · intro x hx hnot
      rw [Function.update_of_ne (fun h => hnot (by simp [h]))]
      exact (hkeep4 x hx (fun h => hnot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h <;> simp [h]))).trans
        (hwfr x hx hnot)
  have hbE2 : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvI → wm' a = wm2 a) →
      bBitsE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' bBitsE = some bBits := by
    intro wm' hwm'
    refine hbE wm' fun x hx hxnot => ?_
    exact (hwm' x hx (fun h => hxnot (by simp [h]))).trans
      (hkeep2 x hx (fun h => hxnot (by simp [h])))
  obtain ⟨wmF, omF, remF, hevF, hremF, hInvF⟩ :=
    evalMemStmt_hForRange_run (by omega) dvI dvIBnd ⟨by dsimp [dvI]; omega, by
      dsimp [dvI]; omega⟩ ⟨by dsimp [dvIBnd]; omega, by dsimp [dvIBnd]; omega⟩ (by decide)
      (eC 0) bBitsE body 576 (by decide) (by omega) trivial hv wm2 om rem2 0 bBits hwm2_lt trivial
      (evalHExpr_const (Nat.two_pow_pos w)) hbE2 (Nat.zero_le _) hbw_lt Inv hInv_fr hInv_init
      hInv_lo hStep (by
        rw [hcost_lim] at hrem1
        dsimp only [hExprCost, readChoiceCost] at hrem hrem1 hrem2 ⊢; omega)
  have homF : omF = om := evalMemStmt_om_eq (by omega) rem2 _ wm2 om wmF omF remF
    (hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact hAssign_noStoreOut _ _
      · exact hAssertLt_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _)) hevF
  rw [homF] at hevF
  rcases hInvF with ⟨_, _, _, _, hF_cp, hF_dst, _, hF_fr⟩
  rw [Nat.sub_zero] at hF_cp hF_dst
  have hev_all : evalMemStmt w R A u Dc (hReadChoiceBitsLE bBitsE dstSlot) wm om rem =
      some (wmF, om, remF) :=
    hMemStmt_seq_eq (by omega) hwm hev1 (hMemStmt_seq_eq (by omega) hwm1_lt hev2 hevF)
  refine ⟨wmF, remF, hev_all, ?_, hF_cp, hF_dst, hF_fr⟩
  rw [hcost_lim] at hrem1
  dsimp only [hExprCost, readChoiceCost] at hrem hrem1 hrem2 hremF ⊢
  exact readChoice_run_arith hrem hrem1 hrem2 hremF

lemma hReject_hReadChoiceBitsLE_oob {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 9 ≤ w) (bBitsE : HExpr) (dstSlot : ℕ)
    (hd : bBitsE.depth ≤ 30) (hv : bBitsE.VarsIn 32 (2 ^ w))
    (m : SeqMachine) (r rem cp ce bBits : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0)
    (hcp : m.workMem dvChoicePtr = cp) (hce : m.workMem dvChoiceEnd = ce)
    (hce_w : ce + 1 < 2 ^ w) (hcp_le : cp ≤ ce)
    (hbL : bBitsE.LoadsGe 32 w R A Dc m.workMem)
    (hbE : evalHExpr w R A Dc m.workMem bBitsE = some bBits)
    (hoob : ce < cp + bBits) (hrem : readChoiceCost (hExprCost w bBitsE) bBits ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hReadChoiceBitsLE bBitsE dstSlot)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false)
      (compileMemStmt w (hReadChoiceBitsLE bBitsE dstSlot)) m r rem = none := by
  have h512 : 512 ≤ 2 ^ w := by
    calc 512 = 2 ^ 9 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  let limE : HExpr := .bin .sub (.bin .add (eV dvChoiceEnd) (eC 1)) (eV dvChoicePtr)
  have hlim_ev : evalHExpr w R A Dc m.workMem limE = some (ce + 1 - cp) :=
    evalHExpr_sub (evalHExpr_add (by simp [evalHExpr, hce]) (evalHExpr_const h1_w) hce_w)
      (by simp [evalHExpr, hcp]) hce_w (by omega) (by omega)
  have hcost_lim : hExprCost w limE = 150 := by simp [limE, hExprCost]
  have hpc0 : m.pc + 5 * (compileMemStmt w (hAssertLt bBitsE limE)).instrCount < 2 ^ w := by
    dsimp only [hReadChoiceBitsLE, limE, mSeqList, compileMemStmt, RStmt.instrCount] at hpc ⊢
    omega
  have hrej := hReject_hAssertLt (R := R) (A := A) (u := u) (Dc := Dc)
    (e₁ := bBitsE) (e₂ := limE) (by omega) (by dsimp only [limE, HExpr.depth]; omega)
    ⟨hv, ⟨⟨⟨by dsimp only [dvChoiceEnd]; omega, by dsimp only [dvChoiceEnd]; omega⟩, trivial⟩,
      ⟨by dsimp only [dvChoicePtr]; omega, by dsimp only [dvChoicePtr]; omega⟩⟩⟩
    m r rem bBits (ce + 1 - cp) hwm hp hh hz ⟨hbL, ⟨⟨trivial, trivial⟩, trivial⟩⟩
    hbE hlim_ev (by omega) (by dsimp only [readChoiceCost] at hrem; rw [hcost_lim]; omega) hpc0
  dsimp only [hReadChoiceBitsLE, mSeqList]
  rw [compileMemStmt, evalRStmt_seq, hrej]

lemma hReject_hReadChoiceBitsLE_badBit {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 9 ≤ w) (bBitsE : HExpr) (dstSlot : ℕ)
    (hdst : 32 ≤ dstSlot ∧ dstSlot < 300)
    (hne_dst : dstSlot ∉ [dvChoicePtr, dvChoiceEnd, dvI, dvIBnd, dvTmpB])
    (hd : bBitsE.depth ≤ 30) (hv : bBitsE.VarsIn 32 (2 ^ w))
    (m : SeqMachine) (r rem cp ce bBits : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0)
    (hcp : m.workMem dvChoicePtr = cp) (hce : m.workMem dvChoiceEnd = ce)
    (hcp300 : 300 ≤ cp) (hce_w : ce + 1 < 2 ^ w) (hcp_le : cp ≤ ce)
    (hb_w : bBits ≤ w) (hfit : cp + bBits ≤ ce)
    (hbE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dstSlot, dvI] → wm' x = m.workMem x) →
      bBitsE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' bBitsE = some bBits)
    (hbad : ∃ j : Fin bBits, 2 ≤ m.workMem (cp + j.val))
    (hrem : readChoiceCost (hExprCost w bBitsE) bBits ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hReadChoiceBitsLE bBitsE dstSlot)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false)
      (compileMemStmt w (hReadChoiceBitsLE bBitsE dstSlot)) m r rem = none := by
  classical
  have h512 : 512 ≤ 2 ^ w := by
    calc 512 = 2 ^ 9 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hbw_lt : bBits < 2 ^ w := lt_of_le_of_lt hb_w Nat.lt_two_pow_self
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by omega
  have hex : ∃ k, k < bBits ∧ 2 ≤ m.workMem (cp + k) :=
    ⟨hbad.choose.val, hbad.choose.isLt, hbad.choose_spec⟩
  let k0 := Nat.find hex
  have hk0_spec : k0 < bBits ∧ 2 ≤ m.workMem (cp + k0) := Nat.find_spec hex
  have hk0_min : ∀ j < k0, m.workMem (cp + j) < 2 := by
    intro j hj
    by_contra hge
    exact Nat.find_min hex hj ⟨lt_trans hj hk0_spec.1, by omega⟩
  have hb0 := hbE m.workMem (fun _ _ _ => rfl)
  let limE : HExpr := .bin .sub (.bin .add (eV dvChoiceEnd) (eC 1)) (eV dvChoicePtr)
  have hlim_ev : evalHExpr w R A Dc m.workMem limE = some (ce + 1 - cp) :=
    evalHExpr_sub (evalHExpr_add (by simp [evalHExpr, hce]) (evalHExpr_const h1_w) hce_w)
      (by simp [evalHExpr, hcp]) hce_w (by omega) (by omega)
  have hcost_lim : hExprCost w limE = 150 := by simp [limE, hExprCost]
  let s0 := hAssertLt bBitsE limE
  let s1 := hAssign dstSlot (eC 0)
  let body := mSeqList [
    hAssign dvTmpB (eLoad (eV dvChoicePtr)),
    hAssertLt (eV dvTmpB) (eC 2),
    hAssign dstSlot (.bin .add (eV dstSlot) (.bin .shl (eV dvTmpB) (eV dvI))),
    hAssign dvChoicePtr (.bin .add (eV dvChoicePtr) (eC 1))
  ]
  let sLoop := hForRange dvI dvIBnd (eC 0) bBitsE body
  have hlimV : limE.VarsIn 32 (2 ^ w) :=
    ⟨⟨⟨by dsimp only [dvChoiceEnd]; omega, by dsimp only [dvChoiceEnd]; omega⟩, trivial⟩,
      ⟨by dsimp only [dvChoicePtr]; omega, by dsimp only [dvChoicePtr]; omega⟩⟩
  obtain ⟨wm1, rem1, hev1, hrem1, hfr1⟩ := hRun_hAssertLt
    (R := R) (A := A) (u := u) (Dc := Dc) (e₁ := bBitsE) (e₂ := limE)
    (om := m.outMem) (rem := rem) (by omega) (by dsimp only [limE, HExpr.depth]; omega)
    ⟨hv, hlimV⟩ hwm ⟨hb0.1, ⟨⟨trivial, trivial⟩, trivial⟩⟩
    hb0.2 hlim_ev (by omega) (by dsimp only [readChoiceCost] at hrem; rw [hcost_lim]; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ m.workMem m.outMem wm1
    m.outMem rem1 hev1 hwm).2
  have hs0 : s0.AllSlotsLt (2 ^ w) :=
    hAssertLt_allSlotsLt w _ _ (by omega) (by dsimp only [limE, HExpr.depth]; omega) ⟨hv, hlimV⟩
  have hs1 : s1.AllSlotsLt (2 ^ w) := hAssign_allSlotsLt w dstSlot _ (by omega) (by omega)
    (by decide) trivial
  have hsBody : body.AllSlotsLt (2 ^ w) := by
    refine hAllSlotsLt_mSeqList _ fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hAssign_allSlotsLt w dvTmpB _ (by dsimp [dvTmpB]; omega) (by omega) (by decide)
        ⟨by dsimp [dvChoicePtr]; omega, by dsimp [dvChoicePtr]; omega⟩
    · exact hAssertLt_allSlotsLt w _ _ (by omega) (by decide)
        ⟨⟨by dsimp [dvTmpB]; omega, by dsimp [dvTmpB]; omega⟩, trivial⟩
    · exact hAssign_allSlotsLt w dstSlot _ (by omega) (by omega) (by simp [HExpr.depth])
        ⟨⟨hdst.1, by omega⟩, ⟨⟨by dsimp [dvTmpB]; omega, by dsimp [dvTmpB]; omega⟩,
          ⟨by dsimp [dvI]; omega, by dsimp [dvI]; omega⟩⟩⟩
    · exact hAssign_allSlotsLt w dvChoicePtr _ (by dsimp [dvChoicePtr]; omega) (by omega)
        (by decide) ⟨⟨by dsimp [dvChoicePtr]; omega, by dsimp [dvChoicePtr]; omega⟩, trivial⟩
  change evalRStmt w R A u Dc (fun _ => false)
    (compileMemStmt w (.seq s0 (.seq s1 sLoop))) m r rem = none
  refine hReject_seq_right (by omega) s0 (.seq s1 sLoop) hs0 m r rem hwm hp hh hz hpc hev1 ?_
  intro m1 r1 rem1' hp1 hh1 hz1 hpc1 hwm1 _ hrem1' _
  have hm1_lt : ∀ a, m1.workMem a < 2 ^ w := by rw [hwm1]; exact hwm1_lt
  obtain ⟨wm2, rem2, hev2, hrem2, hdst2, hfr2⟩ := evalMemStmt_hAssign
    (R := R) (A := A) (u := u) (Dc := Dc) (dst := dstSlot) (e := eC 0)
    (om := m1.outMem) (rem := rem1') (by omega) (by decide)
    trivial hm1_lt trivial (evalHExpr_const (Nat.two_pow_pos w))
    (by rw [hcost_lim] at hrem1; dsimp only [hExprCost, readChoiceCost] at hrem hrem1 ⊢; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1' _ m1.workMem m1.outMem wm2
    m1.outMem rem2 hev2 hm1_lt).2
  have hpc12 : m1.pc + 5 * (compileMemStmt w (.seq s1 sLoop)).instrCount < 2 ^ w := by
    rw [hpc1]
    dsimp only [hReadChoiceBitsLE, s0, s1, sLoop, limE, body, mSeqList, compileMemStmt,
      RStmt.instrCount] at hpc ⊢
    omega
  refine hReject_seq_right (by omega) s1 sLoop hs1 m1 r1 rem1' hm1_lt hp1 hh1 hz1 hpc12 hev2 ?_
  intro m2 r2 rem2' hp2 hh2 hz2 hpc2 hwm2 _ hrem2' _
  have hm2_lt : ∀ a, m2.workMem a < 2 ^ w := by rw [hwm2]; exact hwm2_lt
  have hkeep2 : ∀ x, 32 ≤ x → x ≠ dstSlot → wm2 x = m.workMem x := fun x hx hxne =>
    (hfr2 x hx hxne).trans (by rw [hwm1]; exact hfr1 x hx)
  have hcp_not : dvChoicePtr ≠ dstSlot := fun h => hne_dst (by simp [h])
  have hce_not : dvChoiceEnd ≠ dstSlot := fun h => hne_dst (by simp [h])
  have hb_not : dvIBnd ≠ dstSlot := fun h => hne_dst (by simp [h])
  have hi_not : dvI ≠ dstSlot := fun h => hne_dst (by simp [h])
  have hpcL : m2.pc + 5 * (compileMemStmt w sLoop).instrCount < 2 ^ w := by
    rw [hpc2]
    dsimp only [compileMemStmt, RStmt.instrCount] at hpc12 ⊢
    omega
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w' =>
    n ≤ bBits ∧ w' dvIBnd = bBits ∧ w' dvI = bBits - n ∧ w' dvChoiceEnd = ce ∧
    w' dvChoicePtr = cp + (bBits - n) ∧
    w' dstSlot = ∑ j : Fin (bBits - n), m.workMem (cp + j.val) * 2 ^ j.val ∧
    w' dstSlot < 2 ^ (bBits - n) ∧
    (∀ x, 32 ≤ x → x ∉ [dstSlot, dvChoicePtr, dvI, dvIBnd, dvTmpB] → w' x = m.workMem x)
  have hInv_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, hec, hp', hs, hlt, hfr⟩
    exact ⟨hn, (heq dvIBnd (by dsimp [dvIBnd]; omega)).symm.trans hb,
      (heq dvI (by dsimp [dvI]; omega)).symm.trans hi,
      (heq dvChoiceEnd (by dsimp [dvChoiceEnd]; omega)).symm.trans hec,
      (heq dvChoicePtr (by dsimp [dvChoicePtr]; omega)).symm.trans hp',
      (heq dstSlot hdst.1).symm.trans hs, (heq dstSlot hdst.1) ▸ hlt,
      fun x hx hnot => (heq x hx).symm.trans (hfr x hx hnot)⟩
  have hInv_init : ∀ wm3, (∀ a, 32 ≤ a → wm3 a =
      Function.update (Function.update m2.workMem dvI 0) dvIBnd bBits a) →
      Inv (bBits - 0) wm3 := by
    intro wm3 hw3
    refine ⟨Nat.sub_le _ _, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx hnot => ?_⟩
    · rw [hw3 dvIBnd (by dsimp [dvIBnd]; omega), Function.update_self]
    · rw [hw3 dvI (by dsimp [dvI]; omega), Function.update_of_ne (by decide), Function.update_self,
        Nat.sub_zero, Nat.sub_self]
    · rw [hw3 dvChoiceEnd (by dsimp [dvChoiceEnd]; omega), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hwm2, hkeep2 dvChoiceEnd
        (by dsimp [dvChoiceEnd]; omega) hce_not, hce]
    · rw [hw3 dvChoicePtr (by dsimp [dvChoicePtr]; omega), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hwm2, hkeep2 dvChoicePtr
        (by dsimp [dvChoicePtr]; omega) hcp_not, hcp, Nat.sub_zero, Nat.sub_self, Nat.add_zero]
    · rw [hw3 dstSlot hdst.1, Function.update_of_ne hb_not.symm, Function.update_of_ne hi_not.symm,
        hwm2, hdst2, Nat.sub_zero, Nat.sub_self]; simp
    · rw [hw3 dstSlot hdst.1, Function.update_of_ne hb_not.symm, Function.update_of_ne hi_not.symm,
        hwm2, hdst2, Nat.sub_zero, Nat.sub_self]; decide
    · rw [hw3 x hx, Function.update_of_ne (fun h => hnot (by simp [h])),
        Function.update_of_ne (fun h => hnot (by simp [h])), hwm2]
      exact hkeep2 x hx (fun h => hnot (by simp [h]))
  have hInv_lo : ∀ n w', Inv n w' → w' dvIBnd = bBits ∧ w' dvI = bBits - n ∧
      (0 < n → w' dvI < bBits) := fun n w' ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun _ => by omega⟩
  have hStep : ∀ n w' o' rem', bBits - 0 - k0 < n → Inv n w' → (∀ a, w' a < 2 ^ w) →
      576 ≤ rem' → ∃ wm' om' rm',
        evalMemStmt w R A u Dc body w' o' rem' = some (wm', om', rm') ∧
        rem' - 576 ≤ rm' ∧ wm' dvI = w' dvI ∧ wm' dvIBnd = w' dvIBnd ∧
        Inv (n - 1) (Function.update wm' dvI (w' dvI + 1)) := by
    intro n w' o' rem' hgt ⟨hn, hwb, hwi, hwc, hwp, hws, hwlt, hwfr⟩ hw'lt hrem'
    let k := bBits - n
    have hk_lt_k0 : k < k0 := by dsimp only [k]; omega
    have hk_lt : k < bBits := lt_trans hk_lt_k0 hk0_spec.1
    have hcpk_not : cp + k ∉ [dstSlot, dvChoicePtr, dvI, dvIBnd, dvTmpB] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h) <;> (try dsimp [dvChoicePtr, dvI, dvIBnd, dvTmpB] at h) <;> omega
    have hbit_eq : w' (cp + k) = m.workMem (cp + k) := hwfr (cp + k) (by omega) hcpk_not
    have hbit_lt : w' (cp + k) < 2 := by rw [hbit_eq]; exact hk0_min k hk_lt_k0
    obtain ⟨wm4, rem4, hev4, hrem4, hm4_b, hm4_i, hm4_ce, hm4_cp, hm4_dst, hm4_lt, hkeep4⟩ :=
      evalMemStmt_hReadChoiceStep hw dstSlot hdst hne_dst hcp300 hk_lt hb_w hfit hce_w w' o' rem'
        hw'lt hwb hwi hwc hwp hws (by rwa [← hws]) hbit_lt hrem'
    refine ⟨wm4, o', rem4, hev4, hrem4, by rw [hm4_i, hwi], by rw [hm4_b, hwb], ?_⟩
    have hnext_eq : bBits - (n - 1) = k + 1 := by omega
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by decide), hm4_b]
    · rw [Function.update_self, hwi, hnext_eq]
    · rw [Function.update_of_ne (by decide), hm4_ce]
    · rw [Function.update_of_ne (by decide), hm4_cp, hnext_eq]
    · rw [Function.update_of_ne hi_not.symm, hm4_dst, hbit_eq, hnext_eq,
        Fin.sum_univ_castSucc]
      simp [k]
    · rw [Function.update_of_ne hi_not.symm, hnext_eq]; exact hm4_lt
    · intro x hx hnot
      rw [Function.update_of_ne (fun h => hnot (by simp [h]))]
      exact (hkeep4 x hx (fun h => hnot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h <;> simp [h]))).trans
        (hwfr x hx hnot)
  have hbE2 : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvI → wm' a = m2.workMem a) →
      bBitsE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' bBitsE = some bBits := by
    intro wm' hwm'
    refine hbE wm' fun x hx hxnot => ?_
    exact (hwm' x hx (fun h => hxnot (by simp [h]))).trans
      (by rw [hwm2]; exact hkeep2 x hx (fun h => hxnot (by simp [h])))
  refine hReject_hForRange_at (by omega) (by omega) dvI dvIBnd
    ⟨by dsimp [dvI]; omega, by dsimp [dvI]; omega⟩
    ⟨by dsimp [dvIBnd]; omega, by dsimp [dvIBnd]; omega⟩ (by decide)
    (eC 0) bBitsE body hsBody 576 300 (by decide) (by omega) trivial hv m2 r2 rem2' k0 0 bBits
    hm2_lt hp2 hh2 hz2 trivial (evalHExpr_const (Nat.two_pow_pos w)) hbE2
    (by omega) hbw_lt Inv hInv_fr hInv_init hInv_lo hStep ?_ ?_ hpcL
  · intro mB rB remB hpB hhB hzB hmBlt ⟨_, _, _, _, hBp, _, _, hBfr⟩ hremB hpcB
    have hBp' : mB.workMem dvChoicePtr = cp + k0 := by
      rw [hBp, Nat.sub_zero, Nat.sub_sub_self (le_of_lt hk0_spec.1)]
    have hcpk_not : cp + k0 ∉ [dstSlot, dvChoicePtr, dvI, dvIBnd, dvTmpB] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h) <;> (try dsimp [dvChoicePtr, dvI, dvIBnd, dvTmpB] at h) <;> omega
    have hcpk0_eq : mB.workMem (cp + k0) = m.workMem (cp + k0) :=
      hBfr (cp + k0) (by omega) hcpk_not
    obtain ⟨wmA, remA, hevA, hremA, hvA, _⟩ := evalMemStmt_hAssign
      (R := R) (A := A) (u := u) (Dc := Dc) (dst := dvTmpB) (e := eLoad (eV dvChoicePtr))
      (om := mB.outMem) (rem := remB) (val := mB.workMem (cp + k0)) (by omega) (by decide)
      ⟨by dsimp [dvChoicePtr]; omega, by dsimp [dvChoicePtr]; omega⟩ hmBlt
      ⟨trivial, cp + k0, by simp [evalHExpr, hBp'], by omega⟩
      (by simp [evalHExpr, hBp'])
      (by dsimp only [hExprCost]; omega)
    have hwmA_lt := (evalMemStmt_props w R A u Dc (by omega) remB _ mB.workMem mB.outMem wmA
      mB.outMem remA hevA hmBlt).2
    have hbadA : 2 ≤ wmA dvTmpB := by rw [hvA, hcpk0_eq]; exact hk0_spec.2
    have hsB0 : (hAssign dvTmpB (eLoad (eV dvChoicePtr))).AllSlotsLt (2 ^ w) :=
      hAssign_allSlotsLt w dvTmpB _ (by dsimp [dvTmpB]; omega) (by omega) (by decide)
        ⟨by dsimp [dvChoicePtr]; omega, by dsimp [dvChoicePtr]; omega⟩
    let bTail : MemStmt := .seq (hAssertLt (eV dvTmpB) (eC 2))
      (.seq (hAssign dstSlot (.bin .add (eV dstSlot) (.bin .shl (eV dvTmpB) (eV dvI))))
        (hAssign dvChoicePtr (.bin .add (eV dvChoicePtr) (eC 1))))
    change evalRStmt w R A u Dc (fun _ => false)
      (compileMemStmt w (.seq (hAssign dvTmpB (eLoad (eV dvChoicePtr))) bTail))
      mB rB remB = none
    refine hReject_seq_right (by omega) _ bTail hsB0 mB rB remB hmBlt hpB hhB hzB hpcB hevA ?_
    intro mC rC remC hpC hhC hzC hpcC hwmC _ hremC _
    have hpcC0 : mC.pc + 5 * (compileMemStmt w (hAssertLt (eV dvTmpB) (eC 2))).instrCount <
        2 ^ w := by
      rw [hpcC]
      dsimp only [body, mSeqList, compileMemStmt, RStmt.instrCount] at hpcB ⊢
      omega
    have hrejC := hReject_hAssertLt (R := R) (A := A) (u := u) (Dc := Dc)
      (e₁ := eV dvTmpB) (e₂ := eC 2) (by omega) (by decide)
      ⟨⟨by dsimp [dvTmpB]; omega, by dsimp [dvTmpB]; omega⟩, trivial⟩ mC rC remC
      (mC.workMem dvTmpB) 2 (by rw [hwmC]; exact hwmA_lt) hpC hhC hzC ⟨trivial, trivial⟩
      (evalHExpr_var dvTmpB) (evalHExpr_const h2_w) (by rw [hwmC]; exact hbadA)
      (by dsimp only [hExprCost] at hremA ⊢; omega) hpcC0
    dsimp only [bTail]
    rw [compileMemStmt, evalRStmt_seq, hrejC]
  · rw [hcost_lim] at hrem1
    dsimp only [hExprCost, readChoiceCost] at hrem hrem1 hrem2 ⊢
    exact readChoice_rej_arith hk0_spec.1 hrem hrem1 hrem1' hrem2 hrem2'

lemma hReject_hReadChoiceBitsLE {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 9 ≤ w) (bBitsE : HExpr) (dstSlot : ℕ)
    (hdst : 32 ≤ dstSlot ∧ dstSlot < 300)
    (hne_dst : dstSlot ∉ [dvChoicePtr, dvChoiceEnd, dvI, dvIBnd, dvTmpB])
    (hd : bBitsE.depth ≤ 30) (hv : bBitsE.VarsIn 32 (2 ^ w))
    (m : SeqMachine) (r rem cp ce bBits : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0)
    (hcp : m.workMem dvChoicePtr = cp) (hce : m.workMem dvChoiceEnd = ce)
    (hcp300 : 300 ≤ cp) (hce_w : ce + 1 < 2 ^ w) (hcp_le : cp ≤ ce) (hb_w : bBits ≤ w)
    (hbE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dstSlot, dvI] → wm' x = m.workMem x) →
      bBitsE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' bBitsE = some bBits)
    (hbad : ce < cp + bBits ∨ ∃ j : Fin bBits, 2 ≤ m.workMem (cp + j.val))
    (hrem : readChoiceCost (hExprCost w bBitsE) bBits ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hReadChoiceBitsLE bBitsE dstSlot)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false)
      (compileMemStmt w (hReadChoiceBitsLE bBitsE dstSlot)) m r rem = none := by
  rcases hbad with hoob | hbit
  · have hb0 := hbE m.workMem (fun _ _ _ => rfl)
    exact hReject_hReadChoiceBitsLE_oob hw bBitsE dstSlot hd hv m r rem cp ce bBits hwm hp hh hz
      hcp hce hce_w hcp_le hb0.1 hb0.2 hoob hrem hpc
  · by_cases hoob : ce < cp + bBits
    · have hb0 := hbE m.workMem (fun _ _ _ => rfl)
      exact hReject_hReadChoiceBitsLE_oob hw bBitsE dstSlot hd hv m r rem cp ce bBits hwm hp hh hz
        hcp hce hce_w hcp_le hb0.1 hb0.2 hoob hrem hpc
    · exact hReject_hReadChoiceBitsLE_badBit hw bBitsE dstSlot hdst hne_dst hd hv m r rem cp ce
        bBits hwm hp hh hz hcp hce hcp300 hce_w hcp_le hb_w (by omega) hbE hbit hrem hpc

/-! #### §4B.2c.1: `FlatLibMemOK` & Static `combLib` + `S1` + `Net/Deg4` Tables -/

structure FlatLibMemOK (lib : List TermCircuit) (lib0 : ℕ) (wm : ℕ → ℕ) : Prop where
  words_eq : ∀ i : Fin (flatLibWords lib lib0).length,
    wm (lib0 + i.val) = (flatLibWords lib lib0)[i.val]'i.isLt

lemma flatLibMemOK_toEmit {w : ℕ} (lib : List TermCircuit) (lib0 : ℕ) {C_w : ℕ}
    (hlibW : ∀ c ∈ lib, c.numIn + c.gates.length ≤ C_w)
    (hwf : ∀ c ∈ lib, c.WellFormed ∧ c.numHid = 0)
    (hlt_w : max 2 (lib0 + (flatLibWords lib lib0).length + C_w) < 2 ^ w)
    {wm : ℕ → ℕ} (hF : FlatLibMemOK lib lib0 wm) :
    (lib0 + 2 * lib.length < 2 ^ w) ∧
    (∀ i : Fin lib.length,
      flatLibGS0 lib lib0 i + 6 * lib[i.val].gates.length < 2 ^ w) ∧
    (∀ (i : Fin lib.length) (j : Fin lib[i.val].gates.length),
      let g := symLibGates ⟨0, 0, lib, [], []⟩ i j
      g.1 < 2 ^ w ∧ g.2.1 < 2 ^ w) ∧
    (∀ i : Fin lib.length,
      wm (lib0 + 2 * i.val) = lib[i.val].gates.length ∧
      wm (lib0 + 2 * i.val + 1) = flatLibGS0 lib lib0 i) ∧
    (∀ (i : Fin lib.length) (j : Fin lib[i.val].gates.length),
      let gs0 := flatLibGS0 lib lib0 i
      let g := symLibGates ⟨0, 0, lib, [], []⟩ i j
      wm (gs0 + 6 * j.val) = g.1 ∧
      wm (gs0 + 6 * j.val + 1) = g.2.1 ∧
      wm (gs0 + 6 * j.val + 2) = (if g.2.2.1 then 1 else 0) ∧
      wm (gs0 + 6 * j.val + 3) = (if g.2.2.2.1 then 1 else 0) ∧
      wm (gs0 + 6 * j.val + 4) = (if g.2.2.2.2.1 then 1 else 0) ∧
      wm (gs0 + 6 * j.val + 5) = (if g.2.2.2.2.2 then 1 else 0)) := by
  have hlen : (flatLibWords lib lib0).length =
      2 * lib.length + (lib.map fun c => 6 * c.gates.length).sum :=
    flatLibWords_length lib lib0
  have hgs_sum : ∀ i : Fin lib.length,
      flatLibGS0 lib lib0 i + 6 * lib[i.val].gates.length ≤
        lib0 + (flatLibWords lib lib0).length := by
    intro i
    have hsplit := list_flatMap_split_prefix lib.length
      (fun r => flatLibCktGateWords ⟨0, 0, lib, [], []⟩ r) i
    have hlen1 := congrArg List.length hsplit
    change (flatLibAllGateWords lib).length = _ at hlen1
    rw [flatLibAllGateWords_length] at hlen1
    simp only [List.length_append, List.length_flatMap, flatLibCktGateWords_length,
      symLibNG, Fin.getElem_fin] at hlen1
    dsimp only [flatLibGS0]
    rw [hlen]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : 2 * lib.length ≤ (flatLibWords lib lib0).length := by rw [hlen]; omega
    omega
  · intro i
    have := hgs_sum i
    omega
  · intro i j
    have hcwf := hwf lib[i.val] (List.getElem_mem i.isLt)
    have hg := hcwf.1.2 j.val j.isLt
    rw [hcwf.2] at hg
    have hcw := hlibW lib[i.val] (List.getElem_mem i.isLt)
    have hj : j.val < lib[i.val].gates.length := j.isLt
    exact ⟨lt_of_lt_of_le hg.1 (by omega), lt_of_lt_of_le hg.2 (by omega)⟩
  · intro i
    obtain ⟨heq1, heq2⟩ := flatLibWords_header lib lib0 i
    have h1 := hF.words_eq ⟨2 * i.val, by rw [hlen]; omega⟩
    have h2 := hF.words_eq ⟨2 * i.val + 1, by rw [hlen]; omega⟩
    simpa [heq1, heq2, Nat.add_assoc] using And.intro h1 h2
  · intro i j
    obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, heq0, heq1, heq2, heq3, heq4, heq5⟩ :=
      flatLibWords_gate ⟨0, 0, lib, [], []⟩ lib0 i j
    set base := flatLibGS0 lib lib0 i - lib0 + 6 * j.val
    have hbase : lib0 + base = flatLibGS0 lib lib0 i + 6 * j.val := by
      dsimp only [base, flatLibGS0]; omega
    have h0 := hF.words_eq ⟨base + 0, hb0⟩
    have h1 := hF.words_eq ⟨base + 1, hb1⟩
    have h2 := hF.words_eq ⟨base + 2, hb2⟩
    have h3 := hF.words_eq ⟨base + 3, hb3⟩
    have h4 := hF.words_eq ⟨base + 4, hb4⟩
    have h5 := hF.words_eq ⟨base + 5, hb5⟩
    simp only [Nat.add_zero] at h0
    rw [hbase] at h0
    rw [← Nat.add_assoc, hbase] at h1 h2 h3 h4 h5
    exact ⟨h0.trans heq0, h1.trans heq1, h2.trans heq2, h3.trans heq3, h4.trans heq4, h5.trans heq5⟩

lemma hWriteStaticList_noStoreOut (sPtr : ℕ) :
    ∀ xs : List ℕ, (hWriteStaticList sPtr xs).NoStoreOut = true
  | [] => by simp [hWriteStaticList, MemStmt.NoStoreOut]
  | _ :: xs => by
    simp only [hWriteStaticList, MemStmt.NoStoreOut, Bool.and_eq_true]
    exact ⟨⟨hStore_noStoreOut _ _, hAssign_noStoreOut _ _⟩,
      hWriteStaticList_noStoreOut sPtr xs⟩

def listMax (xs : List ℕ) : ℕ := xs.foldl max 0

lemma le_foldl_max :
    ∀ (xs : List ℕ) (acc : ℕ), acc ≤ xs.foldl max acc ∧ ∀ x ∈ xs, x ≤ xs.foldl max acc
  | [], acc => ⟨le_rfl, fun _ h => by cases h⟩
  | y :: xs, acc => by
    obtain ⟨hacc, hmem⟩ := le_foldl_max xs (max acc y)
    refine ⟨le_trans (le_max_left _ _) hacc, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_trans (le_max_right _ _) hacc
    · exact hmem x hx'

lemma le_listMax {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) : x ≤ listMax xs :=
  (le_foldl_max xs 0).2 x hx

lemma flatLibWords_length_eq (lib : List TermCircuit) (lib0 : ℕ) :
    (flatLibWords lib lib0).length = (flatLibWords lib 0).length := by
  simp only [flatLibWords_length]

lemma flatLibWords_mem_le (lib : List TermCircuit) (lib0 : ℕ) :
    ∀ v ∈ flatLibWords lib lib0, v ≤ lib0 + listMax (flatLibWords lib 0) := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · simp only [flatLibHeaderWords, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ⟨i, rfl | rfl⟩
    · have hm : lib[i.val].gates.length ∈ flatLibWords lib 0 := by
        refine List.mem_append_left _ ?_
        simp only [flatLibHeaderWords, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons]
        exact ⟨i, Or.inl rfl⟩
      exact le_trans (le_listMax hm) (Nat.le_add_left _ _)
    · have h0 : flatLibGS0 lib 0 i ∈ flatLibWords lib 0 := by
        refine List.mem_append_left _ ?_
        simp only [flatLibHeaderWords, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons]
        exact ⟨i, Or.inr (Or.inl rfl)⟩
      have heq : flatLibGS0 lib lib0 i = lib0 + flatLibGS0 lib 0 i := by
        dsimp only [flatLibGS0]; omega
      rw [heq]
      exact Nat.add_le_add_left (le_listMax h0) lib0
  · have hm : v ∈ flatLibWords lib 0 := List.mem_append_right _ hv
    exact le_trans (le_listMax hm) (Nat.le_add_left _ _)

lemma s1StaticBody_length_eq {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S) (basePtr : ℕ) :
    (s1StaticBody S E basePtr).length = (s1StaticBody S E 0).length := by
  dsimp only [s1StaticBody]
  simp only [List.length_append, List.length_flatMap, List.length_map, List.length_finRange,
    List.length_cons, List.length_nil]

lemma s1StaticWords_length_eq {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S) (libOff basePtr : ℕ) :
    (s1StaticWords S E libOff basePtr).length = (s1StaticWords S E libOff 0).length := by
  simp only [s1StaticWords, List.length_append, s1StaticHdr_length, s1StaticBody_length_eq]

private lemma list_forall2_le_add_mem {b : ℕ} :
    ∀ {xs ys : List ℕ}, List.Forall₂ (fun x y => x ≤ b + y) xs ys →
      ∀ v ∈ xs, v ≤ b + listMax ys := by
  intro xs ys h v hv
  induction h with
  | nil => cases hv
  | @cons x y xs' ys' hxy _ ih =>
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact le_trans hxy (Nat.add_le_add_left (le_listMax List.mem_cons_self) b)
    · have hle : listMax ys' ≤ listMax (y :: ys') := by
        have hstep : ∀ (l : List ℕ) (a₁ a₂ : ℕ), a₁ ≤ a₂ → l.foldl max a₁ ≤ l.foldl max a₂ := by
          intro l; induction l with
          | nil => intro _ _ ha; exact ha
          | cons z zs ihz => intro a₁ a₂ ha; exact ihz _ _ (max_le_max_right z ha)
        exact hstep ys' 0 (max 0 y) (Nat.zero_le _)
      exact le_trans (ih hv') (Nat.add_le_add_left hle b)

private lemma list_forall2_le_add_refl (b : ℕ) (xs : List ℕ) :
    List.Forall₂ (fun x y => x ≤ b + y) xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (Nat.le_add_left x b) ih

private lemma list_forall2_append {R : ℕ → ℕ → Prop} {xs₁ ys₁ xs₂ ys₂ : List ℕ}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons hxy _ ih => exact .cons hxy ih

private lemma list_forall2_flatMap_same {α : Type*} {R : ℕ → ℕ → Prop}
    (f g : α → List ℕ) (h : ∀ a, List.Forall₂ R (f a) (g a)) :
    ∀ l : List α, List.Forall₂ R (l.flatMap f) (l.flatMap g)
  | [] => .nil
  | a :: l => list_forall2_append (h a) (list_forall2_flatMap_same f g h l)

private lemma s1StaticHdr_forall2 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S) (libOff basePtr : ℕ) :
    List.Forall₂ (fun x y => x ≤ basePtr + y)
      (s1StaticHdr S E libOff basePtr) (s1StaticHdr S E libOff 0) := by
  dsimp only [s1StaticHdr]
  repeat' (refine List.Forall₂.cons ?_ ?_; (first | exact Nat.le_add_left _ _ | omega))
  exact .nil

private lemma s1StaticBody_forall2 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S) (basePtr : ℕ) :
    List.Forall₂ (fun x y => x ≤ basePtr + y)
      (s1StaticBody S E basePtr) (s1StaticBody S E 0) := by
  dsimp only [s1StaticBody]
  refine list_forall2_append (list_forall2_append (list_forall2_le_add_refl _ _) ?_)
    (list_forall2_le_add_refl _ _)
  refine list_forall2_flatMap_same _ _ (fun _ => ?_) _
  repeat' (refine List.Forall₂.cons ?_ ?_; (first | exact Nat.le_add_left _ _ | omega))
  exact .nil

lemma s1StaticWords_mem_le {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S) (libOff basePtr : ℕ) :
    ∀ v ∈ s1StaticWords S E libOff basePtr,
      v ≤ basePtr + listMax (s1StaticWords S E libOff 0) :=
  list_forall2_le_add_mem
    (list_forall2_append (s1StaticHdr_forall2 S E libOff basePtr)
      (s1StaticBody_forall2 S E basePtr))

/-- Explicit finite network index/incidence word table for a fixed `WireNetworkSpec`. -/
noncomputable def netStaticWords (N : WireNetworkSpec) {nV nI nE : ℕ}
    (cV : Fin nV ≃ N.V) (cI : Fin nI ≃ N.I) (cE : Fin nE ≃ N.E) (ptr0 : ℕ) : List ℕ :=
  let dsP := ptr0 + 13
  let ddP := dsP + nI
  let ssP := ddP + nI
  let sdP := ssP + nE
  let cIP := sdP + nE
  let iCP := cIP + nI
  let cEP := iCP + nI
  let eCP := cEP + nE
  let cVP := eCP + nE
  let vCP := cVP + nV
  let incHdrP := vCP + nV
  let incBodyP := incHdrP + 8 * nV
  let incLists : Fin nV → List ℕ × List ℕ × List ℕ × List ℕ := fun v =>
    let vv := cV v
    ((incDemSrc N vv).map fun i => (cI.symm i).val,
     (incDemDst N vv).map fun i => (cI.symm i).val,
     (incSupSrc N vv).map fun e => (cE.symm e).val,
     (incSupDst N vv).map fun e => (cE.symm e).val)
  let prefLen : Fin nV → ℕ := fun v =>
    ((List.finRange v.val).map fun j =>
      let t := incLists ⟨j.val, lt_trans j.isLt v.isLt⟩
      t.1.length + t.2.1.length + t.2.2.1.length + t.2.2.2.length).sum
  let hdr := [nV, nI, nE, dsP, ddP, ssP, sdP, cIP, iCP, cEP, eCP, cVP, vCP]
  let demSrcL := (List.finRange nI).map fun i => (cV.symm (N.demSrc (cI i))).val
  let demDstL := (List.finRange nI).map fun i => (cV.symm (N.demDst (cI i))).val
  let supSrcL := (List.finRange nE).map fun e => (cV.symm (N.supSrc (cE e))).val
  let supDstL := (List.finRange nE).map fun e => (cV.symm (N.supDst (cE e))).val
  let cToIL := (List.finRange nI).map fun i => (iIdx N (cI i)).val
  let hI : nI = Fintype.card N.I := (Fintype.card_fin nI).symm.trans (Fintype.card_congr cI)
  let hE : nE = Fintype.card N.E := (Fintype.card_fin nE).symm.trans (Fintype.card_congr cE)
  let hV : nV = Fintype.card N.V := (Fintype.card_fin nV).symm.trans (Fintype.card_congr cV)
  let iToCL := (List.finRange nI).map fun i => (cI.symm ((iIdx N).symm (Fin.cast hI i))).val
  let cToEL := (List.finRange nE).map fun e => (eIdx N (cE e)).val
  let eToCL := (List.finRange nE).map fun e => (cE.symm ((eIdx N).symm (Fin.cast hE e))).val
  let cToVL := (List.finRange nV).map fun v => (Fintype.equivFin N.V (cV v)).val
  let vToCL := (List.finRange nV).map fun v =>
    (cV.symm ((Fintype.equivFin N.V).symm (Fin.cast hV v))).val
  let incHdrL := (List.finRange nV).flatMap fun v =>
    let t := incLists v
    let b := incBodyP + prefLen v
    let p1 := b + t.1.length
    let p2 := p1 + t.2.1.length
    let p3 := p2 + t.2.2.1.length
    [b, t.1.length, p1, t.2.1.length, p2, t.2.2.1.length, p3, t.2.2.2.length]
  let incBodyL := (List.finRange nV).flatMap fun v =>
    let t := incLists v
    t.1 ++ t.2.1 ++ t.2.2.1 ++ t.2.2.2
  hdr ++ demSrcL ++ demDstL ++ supSrcL ++ supDstL ++
    cToIL ++ iToCL ++ cToEL ++ eToCL ++ cToVL ++ vToCL ++ incHdrL ++ incBodyL

lemma netStaticWords_length_eq (N : WireNetworkSpec) {nV nI nE : ℕ}
    (cV : Fin nV ≃ N.V) (cI : Fin nI ≃ N.I) (cE : Fin nE ≃ N.E) (ptr0 : ℕ) :
    (netStaticWords N cV cI cE ptr0).length = (netStaticWords N cV cI cE 0).length := by
  dsimp only [netStaticWords]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange, List.length_flatMap]

lemma netStaticWords_mem_le (N : WireNetworkSpec) {nV nI nE : ℕ}
    (cV : Fin nV ≃ N.V) (cI : Fin nI ≃ N.I) (cE : Fin nE ≃ N.E) (ptr0 : ℕ) :
    ∀ v ∈ netStaticWords N cV cI cE ptr0, v ≤ ptr0 + listMax (netStaticWords N cV cI cE 0) := by
  refine list_forall2_le_add_mem ?_
  dsimp only [netStaticWords]
  refine list_forall2_append (list_forall2_append ?_ ?_) (list_forall2_le_add_refl _ _)
  · repeat' (refine list_forall2_append ?_ (list_forall2_le_add_refl _ _))
    repeat' (refine List.Forall₂.cons ?_ ?_; (first | exact Nat.le_add_left _ _ | omega))
    exact .nil
  · refine list_forall2_flatMap_same _ _ (fun _ => ?_) _
    repeat' (refine List.Forall₂.cons ?_ ?_; (first | exact Nat.le_add_left _ _ | omega))
    exact .nil

/-- Static table for `refRestData kD _ Dg` (`padDef`, `padList`, `allRefIntEdges`, `intRev`). -/
noncomputable def deg4RefWords (kD : ℕ) (hk : 2 ≤ kD) (Dg : Deg4Graph (2 ^ kD))
    (ptr0 : ℕ) : List ℕ :=
  let D := 2 ^ kD
  let refR := refRestData kD hk Dg
  let ints := allRefIntEdges kD hk Dg
  let padDefP := ptr0 + 7
  let padListP := padDefP + D
  let intP := padListP + 2 * refR.padM
  let intRevP := intP + 3 * ints.length
  let adjP := intRevP + ints.length
  let hdr := [D, refR.padM, ints.length, padDefP, padListP, intP, intRevP]
  let padDefL := (List.finRange D).map fun v => refR.padDef v
  let padListL := (List.finRange (2 * refR.padM)).map fun idx =>
    (refR.padList[idx.val]'(by rw [refR.padList_length]; exact idx.isLt)).val
  let intL := ints.flatMap fun e => [e.1.1.val, e.1.2.1.val, e.1.2.2.val]
  let intRevL := ints.map fun e => ints.idxOf (refR.intRev e)
  let adjL := (List.finRange D).flatMap fun u =>
    (List.finRange D).map fun v => Dg.adjCount u v
  hdr ++ padDefL ++ padListL ++ intL ++ intRevL ++ adjL

lemma deg4RefWords_length_eq (kD : ℕ) (hk : 2 ≤ kD) (Dg : Deg4Graph (2 ^ kD))
    (ptr0 : ℕ) :
    (deg4RefWords kD hk Dg ptr0).length = (deg4RefWords kD hk Dg 0).length := by
  dsimp only [deg4RefWords]
  simp only [List.length_append, List.length_cons, List.length_nil]

lemma deg4RefWords_mem_le (kD : ℕ) (hk : 2 ≤ kD) (Dg : Deg4Graph (2 ^ kD))
    (ptr0 : ℕ) :
    ∀ v ∈ deg4RefWords kD hk Dg ptr0, v ≤ ptr0 + listMax (deg4RefWords kD hk Dg 0) := by
  refine list_forall2_le_add_mem ?_
  dsimp only [deg4RefWords]
  repeat' (refine list_forall2_append ?_ (list_forall2_le_add_refl _ _))
  repeat' (refine List.Forall₂.cons ?_ ?_; (first | exact Nat.le_add_left _ _ | omega))
  exact .nil

/-- Explicit demand index equivalence for `deg4_matrix_net`. -/
def deg4ProdEquiv (D : ℕ) : Fin (D * D) ≃ Fin D × Fin D :=
  finProdFinEquiv.symm

/-- Constructive duplicate-free enumeration of supply edges `(i, j, k)` of a `Deg4Graph D`. -/
def deg4SupEdgesList {D : ℕ} (G : Deg4Graph D) : List (Fin D × Fin D × Fin 4) :=
  (List.finRange D).flatMap fun i =>
    (List.finRange D).flatMap fun j =>
      ((List.finRange 4).filter fun k => decide (k.val < G.adjCount i j)).map
        fun k => (i, j, k)

lemma deg4SupEdgesList_mem {D : ℕ} (G : Deg4Graph D) (a : Fin D × Fin D × Fin 4) :
    a ∈ deg4SupEdgesList G ↔ a.2.2.val < G.adjCount a.1 a.2.1 := by
  simp only [deg4SupEdgesList, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, k, hlt, rfl⟩; exact hlt
  · intro hlt; exact ⟨a.1, a.2.1, a.2.2, hlt, by cases a; rfl⟩

lemma deg4SupEdgesList_nodup {D : ℕ} (G : Deg4Graph D) : (deg4SupEdgesList G).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun j _ => ?_, ?_⟩
    · refine ((List.nodup_finRange 4).filter _).map ?_
      intro k₁ k₂ heq; injection heq with _ heq2; injection heq2
    · exact (List.nodup_finRange D).imp fun {j₁ j₂} hne a ha1 ha2 => by
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at ha1 ha2
        rcases ha1 with ⟨k₁, _, rfl⟩
        rcases ha2 with ⟨k₂, _, heq⟩
        exact hne (by injection heq with _ heq2; injection heq2 with hj _; exact hj.symm)
  · exact (List.nodup_finRange D).imp fun {i₁ i₂} hne a ha1 ha2 => by
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.mem_filter, decide_eq_true_eq] at ha1 ha2
      rcases ha1 with ⟨j₁, k₁, _, rfl⟩
      rcases ha2 with ⟨j₂, k₂, _, heq⟩
      exact hne (by injection heq with hi _; exact hi.symm)

/-- Explicit supply-edge equivalence for `deg4_matrix_net`. -/
noncomputable def deg4EdgeEquiv {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) :
    Fin (deg4SupEdgesList G).length ≃ (deg4_matrix_net G hD).E where
  toFun idx :=
    ⟨(deg4SupEdgesList G)[idx.val]'idx.isLt,
      (deg4SupEdgesList_mem G _).mp (List.getElem_mem idx.isLt)⟩
  invFun e :=
    ⟨(deg4SupEdgesList G).idxOf e.1,
      List.idxOf_lt_length_iff.mpr ((deg4SupEdgesList_mem G _).mpr e.2)⟩
  left_inv idx := by
    apply Fin.ext
    dsimp only
    exact (deg4SupEdgesList_nodup G).idxOf_getElem idx.val idx.isLt
  right_inv e := by
    apply Subtype.ext
    dsimp only
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((deg4SupEdgesList_mem G _).mpr e.2))

structure StaticPackMemOK (EB : ExplicitLaneSymBlockParams)
    (lib0 base6 baseD sixIdxP dIdxP deg4P : ℕ) (wm : ℕ → ℕ) : Prop where
  combLibOK : FlatLibMemOK (EB.toLaneSymBlockParams.combLibOf initLib) lib0 wm
  s1SixOK : S1MemOK sixSiteRatSpec EB.Esix (initLib.length + basicLibLen) base6 wm
  s1DOK : S1MemOK (deg4RatSpec EB.Dg (two_pow_pos_nat EB.kD) EB.H_nat) EB.ED
    (initLib.length + basicLibLen + EB.lib₆.length) baseD wm
  sixIdx_eq : ∀ i : Fin (netStaticWords six_site_net (Equiv.refl _) (Equiv.refl _)
      (Equiv.refl _) sixIdxP).length,
    wm (sixIdxP + i.val) = (netStaticWords six_site_net (Equiv.refl _) (Equiv.refl _)
      (Equiv.refl _) sixIdxP)[i.val]'i.isLt
  dIdx_eq : ∀ i : Fin (netStaticWords (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD))
      (Equiv.refl _) (deg4ProdEquiv (2 ^ EB.kD))
      (deg4EdgeEquiv EB.Dg (two_pow_pos_nat EB.kD)) dIdxP).length,
    wm (dIdxP + i.val) = (netStaticWords (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD))
      (Equiv.refl _) (deg4ProdEquiv (2 ^ EB.kD))
      (deg4EdgeEquiv EB.Dg (two_pow_pos_nat EB.kD)) dIdxP)[i.val]'i.isLt
  deg4_eq : ∀ i : Fin (deg4RefWords EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD)
      EB.Dg deg4P).length,
    wm (deg4P + i.val) = (deg4RefWords EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD)
      EB.Dg deg4P)[i.val]'i.isLt

/-! #### §4B.2c.2: Static Contiguous Layout and `hBuildStaticTables` -/

noncomputable def diagLibWords (EB : ExplicitLaneSymBlockParams) (lib0 : ℕ) : List ℕ :=
  flatLibWords (EB.toLaneSymBlockParams.combLibOf initLib) lib0

noncomputable def diagBase6 (EB : ExplicitLaneSymBlockParams) (lib0 : ℕ) : ℕ :=
  lib0 + (diagLibWords EB 0).length

noncomputable def diagS1SixWords (EB : ExplicitLaneSymBlockParams) (base6 : ℕ) :
    List ℕ :=
  s1StaticWords sixSiteRatSpec EB.Esix (initLib.length + basicLibLen) base6

noncomputable def diagBaseD (EB : ExplicitLaneSymBlockParams) (lib0 : ℕ) : ℕ :=
  diagBase6 EB lib0 + (diagS1SixWords EB 0).length

noncomputable def diagS1DWords (EB : ExplicitLaneSymBlockParams) (baseD : ℕ) : List ℕ :=
  s1StaticWords (deg4RatSpec EB.Dg (two_pow_pos_nat EB.kD) EB.H_nat) EB.ED
    (initLib.length + basicLibLen + EB.lib₆.length) baseD

noncomputable def diagSixIdxP (EB : ExplicitLaneSymBlockParams) (lib0 : ℕ) : ℕ :=
  diagBaseD EB lib0 + (diagS1DWords EB 0).length

noncomputable def diagSixIdxWords (sixIdxP : ℕ) : List ℕ :=
  netStaticWords six_site_net (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) sixIdxP

noncomputable def diagDIdxP (EB : ExplicitLaneSymBlockParams) (lib0 : ℕ) : ℕ :=
  diagSixIdxP EB lib0 + (diagSixIdxWords 0).length

noncomputable def diagDIdxWords (EB : ExplicitLaneSymBlockParams) (dIdxP : ℕ) :
    List ℕ :=
  netStaticWords (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)) (Equiv.refl _)
    (deg4ProdEquiv (2 ^ EB.kD)) (deg4EdgeEquiv EB.Dg (two_pow_pos_nat EB.kD)) dIdxP

noncomputable def diagDeg4P (EB : ExplicitLaneSymBlockParams) (lib0 : ℕ) : ℕ :=
  diagDIdxP EB lib0 + (diagDIdxWords EB 0).length

noncomputable def diagDeg4Words (EB : ExplicitLaneSymBlockParams) (deg4P : ℕ) :
    List ℕ :=
  deg4RefWords EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg deg4P

noncomputable def diagStaticSize (EB : ExplicitLaneSymBlockParams) : ℕ :=
  (diagLibWords EB 0).length + (diagS1SixWords EB 0).length + (diagS1DWords EB 0).length +
    (diagSixIdxWords 0).length + (diagDIdxWords EB 0).length + (diagDeg4Words EB 0).length

noncomputable def diagStaticEnd (EB : ExplicitLaneSymBlockParams) (lib0 : ℕ) : ℕ :=
  lib0 + diagStaticSize EB

noncomputable def diagStaticConstMax (EB : ExplicitLaneSymBlockParams) : ℕ :=
  max (listMax (diagLibWords EB 0))
    (max (listMax (diagS1SixWords EB 0))
      (max (listMax (diagS1DWords EB 0))
        (max (listMax (diagSixIdxWords 0))
          (max (listMax (diagDIdxWords EB 0)) (listMax (diagDeg4Words EB 0))))))

noncomputable def allStaticWords (EB : ExplicitLaneSymBlockParams) (lib0 : ℕ) :
    List ℕ :=
  diagLibWords EB lib0 ++ diagS1SixWords EB (diagBase6 EB lib0) ++
    diagS1DWords EB (diagBaseD EB lib0) ++ diagSixIdxWords (diagSixIdxP EB lib0) ++
    diagDIdxWords EB (diagDIdxP EB lib0) ++ diagDeg4Words EB (diagDeg4P EB lib0)

lemma allStaticWords_length (EB : ExplicitLaneSymBlockParams) (lib0 : ℕ) :
    (allStaticWords EB lib0).length = diagStaticSize EB := by
  dsimp only [allStaticWords, diagStaticSize, diagLibWords, diagS1SixWords, diagS1DWords,
    diagSixIdxWords, diagDIdxWords, diagDeg4Words]
  have h6 : (netStaticWords six_site_net (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      (diagSixIdxP EB lib0)).length =
      (netStaticWords six_site_net (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) 0).length :=
    netStaticWords_length_eq _ _ _ _ _
  have hD : (netStaticWords (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)) (Equiv.refl _)
      (deg4ProdEquiv (2 ^ EB.kD)) (deg4EdgeEquiv EB.Dg (two_pow_pos_nat EB.kD))
      (diagDIdxP EB lib0)).length =
      (netStaticWords (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)) (Equiv.refl _)
      (deg4ProdEquiv (2 ^ EB.kD)) (deg4EdgeEquiv EB.Dg (two_pow_pos_nat EB.kD)) 0).length :=
    netStaticWords_length_eq _ _ _ _ _
  simp only [List.length_append, flatLibWords_length_eq, s1StaticWords_length_eq,
    deg4RefWords_length_eq, h6, hD]

lemma allStaticWords_mem_le (EB : ExplicitLaneSymBlockParams) (lib0 : ℕ) :
    ∀ v ∈ allStaticWords EB lib0, v ≤ diagStaticEnd EB lib0 + diagStaticConstMax EB := by
  intro v hv
  dsimp only [allStaticWords] at hv
  simp only [List.mem_append] at hv
  have hb6 : diagBase6 EB lib0 ≤ diagStaticEnd EB lib0 := by
    dsimp [diagBase6, diagStaticEnd, diagStaticSize]; omega
  have hbD : diagBaseD EB lib0 ≤ diagStaticEnd EB lib0 := by
    dsimp [diagBaseD, diagBase6, diagStaticEnd, diagStaticSize]; omega
  have hsx : diagSixIdxP EB lib0 ≤ diagStaticEnd EB lib0 := by
    dsimp [diagSixIdxP, diagBaseD, diagBase6, diagStaticEnd, diagStaticSize]; omega
  have hdI : diagDIdxP EB lib0 ≤ diagStaticEnd EB lib0 := by
    dsimp [diagDIdxP, diagSixIdxP, diagBaseD, diagBase6, diagStaticEnd, diagStaticSize]; omega
  have hd4 : diagDeg4P EB lib0 ≤ diagStaticEnd EB lib0 := by
    dsimp [diagDeg4P, diagDIdxP, diagSixIdxP, diagBaseD, diagBase6, diagStaticEnd,
      diagStaticSize]
    omega
  have hc0 : listMax (diagLibWords EB 0) ≤ diagStaticConstMax EB := by
    dsimp [diagStaticConstMax]; omega
  have hc1 : listMax (diagS1SixWords EB 0) ≤ diagStaticConstMax EB := by
    dsimp [diagStaticConstMax]; omega
  have hc2 : listMax (diagS1DWords EB 0) ≤ diagStaticConstMax EB := by
    dsimp [diagStaticConstMax]; omega
  have hc3 : listMax (diagSixIdxWords 0) ≤ diagStaticConstMax EB := by
    dsimp [diagStaticConstMax]; omega
  have hc4 : listMax (diagDIdxWords EB 0) ≤ diagStaticConstMax EB := by
    dsimp [diagStaticConstMax]; omega
  have hc5 : listMax (diagDeg4Words EB 0) ≤ diagStaticConstMax EB := by
    dsimp [diagStaticConstMax]; omega
  rcases hv with ((((h | h) | h) | h) | h) | h
  · have hle := flatLibWords_mem_le (EB.toLaneSymBlockParams.combLibOf initLib) lib0 v h
    have hlib : lib0 ≤ diagStaticEnd EB lib0 := by dsimp [diagStaticEnd]; omega
    exact le_trans hle (Nat.add_le_add hlib hc0)
  · have hle := s1StaticWords_mem_le sixSiteRatSpec EB.Esix _ (diagBase6 EB lib0) v h
    exact le_trans hle (Nat.add_le_add hb6 hc1)
  · have hle := s1StaticWords_mem_le _ EB.ED _ (diagBaseD EB lib0) v h
    exact le_trans hle (Nat.add_le_add hbD hc2)
  · have hle := netStaticWords_mem_le six_site_net _ _ _ (diagSixIdxP EB lib0) v h
    exact le_trans hle (Nat.add_le_add hsx hc3)
  · have hle := netStaticWords_mem_le _ _ _ _ (diagDIdxP EB lib0) v h
    exact le_trans hle (Nat.add_le_add hdI hc4)
  · have hle := deg4RefWords_mem_le _ _ EB.Dg (diagDeg4P EB lib0) v h
    exact le_trans hle (Nat.add_le_add hd4 hc5)

lemma staticPackMemOK_frame (EB : ExplicitLaneSymBlockParams) (lib0 : ℕ)
    (h32 : 32 ≤ lib0) {wm wm' : ℕ → ℕ}
    (hS : StaticPackMemOK EB lib0 (diagBase6 EB lib0) (diagBaseD EB lib0)
      (diagSixIdxP EB lib0) (diagDIdxP EB lib0) (diagDeg4P EB lib0) wm)
    (heq : ∀ x, lib0 ≤ x → x < diagStaticEnd EB lib0 → wm' x = wm x) :
    StaticPackMemOK EB lib0 (diagBase6 EB lib0) (diagBaseD EB lib0)
      (diagSixIdxP EB lib0) (diagDIdxP EB lib0) (diagDeg4P EB lib0) wm' := by
  have hb6 : lib0 ≤ diagBase6 EB lib0 := by dsimp [diagBase6]; omega
  have hbD : lib0 ≤ diagBaseD EB lib0 := by dsimp [diagBaseD, diagBase6]; omega
  have h1 : diagBase6 EB lib0 + (diagS1SixWords EB (diagBase6 EB lib0)).length ≤
      diagStaticEnd EB lib0 := by
    dsimp [diagBase6, diagS1SixWords, diagStaticEnd, diagStaticSize]
    rw [s1StaticWords_length_eq]; omega
  have h2 : diagBaseD EB lib0 + (diagS1DWords EB (diagBaseD EB lib0)).length ≤
      diagStaticEnd EB lib0 := by
    dsimp [diagBaseD, diagBase6, diagS1DWords, diagStaticEnd, diagStaticSize]
    rw [s1StaticWords_length_eq]; omega
  refine ⟨⟨fun i => ?_⟩, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have hi : lib0 + i.val < diagStaticEnd EB lib0 := by
      have ilt : i.val < (diagLibWords EB 0).length :=
        i.isLt.trans_eq (flatLibWords_length_eq _ lib0)
      dsimp [diagStaticEnd, diagStaticSize]; omega
    exact (heq (lib0 + i.val) (by omega) hi).trans (hS.combLibOK.words_eq i)
  · refine s1MemOK_of_eq_words sixSiteRatSpec EB.Esix _ (diagBase6 EB lib0) (by omega) wm'
      fun i => (heq _ (by omega) (by
        have ilt : i.val < (diagS1SixWords EB (diagBase6 EB lib0)).length := i.isLt
        omega)).trans (hS.s1SixOK.mem_range_ge32 i.val i.isLt)
  · refine s1MemOK_of_eq_words _ EB.ED _ (diagBaseD EB lib0) (by omega) wm' fun i =>
      (heq _ (by omega) (by
        have ilt : i.val < (diagS1DWords EB (diagBaseD EB lib0)).length := i.isLt
        omega)).trans (hS.s1DOK.mem_range_ge32 i.val i.isLt)
  · have hi : diagSixIdxP EB lib0 + i.val < diagStaticEnd EB lib0 := by
      have ilt : i.val < (diagSixIdxWords 0).length :=
        i.isLt.trans_eq (netStaticWords_length_eq _ _ _ _ _)
      dsimp [diagSixIdxP, diagBaseD, diagBase6, diagStaticEnd, diagStaticSize]; omega
    exact (heq _ (by dsimp [diagSixIdxP, diagBaseD, diagBase6]; omega) hi).trans (hS.sixIdx_eq i)
  · have hi : diagDIdxP EB lib0 + i.val < diagStaticEnd EB lib0 := by
      have ilt : i.val < (diagDIdxWords EB 0).length :=
        i.isLt.trans_eq (netStaticWords_length_eq _ _ _ _ _)
      dsimp [diagDIdxP, diagSixIdxP, diagBaseD, diagBase6, diagStaticEnd, diagStaticSize]; omega
    exact (heq _ (by dsimp [diagDIdxP, diagSixIdxP, diagBaseD, diagBase6]; omega) hi).trans
      (hS.dIdx_eq i)
  · have hi : diagDeg4P EB lib0 + i.val < diagStaticEnd EB lib0 := by
      have ilt : i.val < (diagDeg4Words EB 0).length :=
        i.isLt.trans_eq (deg4RefWords_length_eq _ _ _ _)
      dsimp [diagDeg4P, diagDIdxP, diagSixIdxP, diagBaseD, diagBase6, diagStaticEnd,
        diagStaticSize]
      omega
    exact (heq _ (by dsimp [diagDeg4P, diagDIdxP, diagSixIdxP, diagBaseD, diagBase6]; omega)
      hi).trans (hS.deg4_eq i)

/-- Build and initialize all static packing tables `[lib0 .. diagStaticEnd EB lib0)` and scalar
pointers in `workMem`. -/
noncomputable def hBuildStaticTables (EB : ExplicitLaneSymBlockParams) (lib0 : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvHeap (eC lib0),
    hWriteStaticList dvHeap (allStaticWords EB lib0),
    hAssign dvLibOff (eC lib0),
    hAssign dvSixTbl (eC (diagBase6 EB lib0)),
    hAssign dvDTbl (eC (diagBaseD EB lib0)),
    hAssign dvSixIdxPtr (eC (diagSixIdxP EB lib0)),
    hAssign dvDIdxPtr (eC (diagDIdxP EB lib0)),
    hAssign dvDeg4Ptr (eC (diagDeg4P EB lib0))
  ]

lemma hBuildStaticTables_allSlotsLt (EB : ExplicitLaneSymBlockParams) (lib0 w : ℕ)
    (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    (hBuildStaticTables EB lib0).AllSlotsLt (2 ^ w) := by
  have hd : ∀ c : ℕ, (eC c).depth ≤ 32 := fun _ => by simp [HExpr.depth]
  dsimp only [hBuildStaticTables]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvHeap _ (by dsimp [dvHeap]; omega) h32 (hd _) trivial
  · exact hWriteStaticList_allSlotsLt w dvHeap h32 (by dsimp [dvHeap]; omega) _
  · exact hAssign_allSlotsLt w dvLibOff _ (by dsimp [dvLibOff]; omega) h32 (hd _) trivial
  · exact hAssign_allSlotsLt w dvSixTbl _ (by dsimp [dvSixTbl]; omega) h32 (hd _) trivial
  · exact hAssign_allSlotsLt w dvDTbl _ (by dsimp [dvDTbl]; omega) h32 (hd _) trivial
  · exact hAssign_allSlotsLt w dvSixIdxPtr _ (by dsimp [dvSixIdxPtr]; omega) h32 (hd _) trivial
  · exact hAssign_allSlotsLt w dvDIdxPtr _ (by dsimp [dvDIdxPtr]; omega) h32 (hd _) trivial
  · exact hAssign_allSlotsLt w dvDeg4Ptr _ (by dsimp [dvDeg4Ptr]; omega) h32 (hd _) trivial

lemma hBuildStaticTables_maxConst (EB : ExplicitLaneSymBlockParams) (lib0 Bnd : ℕ)
    (h1 : 1 < Bnd) (hEnd : diagStaticEnd EB lib0 + diagStaticConstMax EB < Bnd) :
    (hBuildStaticTables EB lib0).maxConst < Bnd := by
  have hlib : lib0 < Bnd := by dsimp [diagStaticEnd] at hEnd; omega
  have hb6 : diagBase6 EB lib0 < Bnd := by
    dsimp [diagBase6, diagStaticEnd, diagStaticSize, diagLibWords] at hEnd ⊢; omega
  have hbD : diagBaseD EB lib0 < Bnd := by
    dsimp [diagBaseD, diagBase6, diagStaticEnd, diagStaticSize, diagLibWords,
      diagS1SixWords] at hEnd ⊢
    omega
  have hsx : diagSixIdxP EB lib0 < Bnd := by
    dsimp [diagSixIdxP, diagBaseD, diagBase6, diagStaticEnd, diagStaticSize, diagLibWords,
      diagS1SixWords, diagS1DWords] at hEnd ⊢
    omega
  have hdI : diagDIdxP EB lib0 < Bnd := by
    dsimp [diagDIdxP, diagSixIdxP, diagBaseD, diagBase6, diagStaticEnd, diagStaticSize,
      diagLibWords, diagS1SixWords, diagS1DWords, diagSixIdxWords] at hEnd ⊢
    omega
  have hd4 : diagDeg4P EB lib0 < Bnd := by
    dsimp [diagDeg4P, diagDIdxP, diagSixIdxP, diagBaseD, diagBase6, diagStaticEnd,
      diagStaticSize, diagLibWords, diagS1SixWords, diagS1DWords, diagSixIdxWords,
      diagDIdxWords] at hEnd ⊢
    omega
  dsimp only [hBuildStaticTables]
  refine (mSeqList_maxConst _).trans_lt ?_
  simp only [List.foldl, hAssign_maxConst, HExpr.maxConst]
  have hw := hWriteStaticList_maxConst Bnd dvHeap (allStaticWords EB lib0)
    (fun v hv => lt_of_le_of_lt (allStaticWords_mem_le EB lib0 v hv) hEnd) h1
  omega

lemma hBuildStaticTables_noStoreOut (EB : ExplicitLaneSymBlockParams) (lib0 : ℕ) :
    (hBuildStaticTables EB lib0).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hWriteStaticList_noStoreOut _ _
  all_goals exact hAssign_noStoreOut _ _

noncomputable def buildStaticCost (EB : ExplicitLaneSymBlockParams) : ℕ :=
  180 * diagStaticSize EB + 400

lemma list_getElem_append_slice {α : Type*} (xs ys : List α) {k : ℕ}
    (hk : k < ys.length) :
    (xs ++ ys)[xs.length + k]'(by rw [List.length_append]; omega) = ys[k]'hk := by
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp

private lemma staticPackMemOK_of_words (EB : ExplicitLaneSymBlockParams) (lib0 : ℕ)
    (hlib300 : 300 ≤ lib0) (wm2 : ℕ → ℕ)
    (hv2_mem : ∀ i : Fin (allStaticWords EB lib0).length,
      wm2 (lib0 + i.val) = (allStaticWords EB lib0)[i.val]) :
    StaticPackMemOK EB lib0 (diagBase6 EB lib0) (diagBaseD EB lib0)
      (diagSixIdxP EB lib0) (diagDIdxP EB lib0) (diagDeg4P EB lib0) wm2 := by
  let p0 := diagLibWords EB lib0
  let p1 := diagS1SixWords EB (diagBase6 EB lib0)
  let p2 := diagS1DWords EB (diagBaseD EB lib0)
  let p3 := diagSixIdxWords (diagSixIdxP EB lib0)
  let p4 := diagDIdxWords EB (diagDIdxP EB lib0)
  let p5 := diagDeg4Words EB (diagDeg4P EB lib0)
  have lp0 : p0.length = (diagLibWords EB 0).length := flatLibWords_length_eq _ lib0
  have lp1 : p1.length = (diagS1SixWords EB 0).length := s1StaticWords_length_eq _ _ _ _
  have lp2 : p2.length = (diagS1DWords EB 0).length := s1StaticWords_length_eq _ _ _ _
  have lp3 : p3.length = (diagSixIdxWords 0).length := netStaticWords_length_eq _ _ _ _ _
  have lp4 : p4.length = (diagDIdxWords EB 0).length := netStaticWords_length_eq _ _ _ _ _
  have hslice : ∀ (xs ys zs : List ℕ) (k : ℕ) (hk : k < ys.length)
      (hall : allStaticWords EB lib0 = (xs ++ ys) ++ zs),
      wm2 (lib0 + xs.length + k) = ys[k]'hk := by
    intro xs ys zs k hk hall
    have hlt : xs.length + k < (allStaticWords EB lib0).length := by
      rw [hall, List.length_append, List.length_append]; omega
    have hm := hv2_mem ⟨xs.length + k, hlt⟩
    have hget : ∀ (L : List ℕ) (hL : L = (xs ++ ys) ++ zs) (h1 : xs.length + k < L.length),
        L[xs.length + k]'h1 = ys[k]'hk := by
      rintro _ rfl _
      rw [List.getElem_append_left (by rw [List.length_append]; omega)]
      exact list_getElem_append_slice xs ys hk
    rw [show lib0 + xs.length + k = lib0 + (xs.length + k) by omega, hm]
    exact hget _ hall hlt
  have hall_eq : allStaticWords EB lib0 = p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 := rfl
  refine ⟨⟨fun i => ?_⟩, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have h := hslice [] p0 (p1 ++ p2 ++ p3 ++ p4 ++ p5) i.val i.isLt
      (by rw [hall_eq]; simp only [List.nil_append, List.append_assoc])
    rw [List.length_nil, Nat.add_zero] at h; exact h
  · refine s1MemOK_of_eq_words sixSiteRatSpec EB.Esix _ (diagBase6 EB lib0)
      (by dsimp [diagBase6]; omega) wm2 fun i => ?_
    have h := hslice p0 p1 (p2 ++ p3 ++ p4 ++ p5) i.val i.isLt
      (by rw [hall_eq]; simp only [List.append_assoc])
    rwa [lp0] at h
  · refine s1MemOK_of_eq_words _ EB.ED _ (diagBaseD EB lib0)
      (by dsimp [diagBaseD, diagBase6]; omega) wm2 fun i => ?_
    have h := hslice (p0 ++ p1) p2 (p3 ++ p4 ++ p5) i.val i.isLt
      (by rw [hall_eq]; simp only [List.append_assoc])
    rw [List.length_append, lp0, lp1, ← Nat.add_assoc] at h
    exact h
  · have h := hslice (p0 ++ p1 ++ p2) p3 (p4 ++ p5) i.val i.isLt
      (by rw [hall_eq]; simp only [List.append_assoc])
    simp only [List.length_append, lp0, lp1, lp2, ← Nat.add_assoc] at h
    exact h
  · have h := hslice (p0 ++ p1 ++ p2 ++ p3) p4 p5 i.val i.isLt hall_eq
    simp only [List.length_append, lp0, lp1, lp2, lp3, ← Nat.add_assoc] at h
    exact h
  · have h := hslice (p0 ++ p1 ++ p2 ++ p3 ++ p4) p5 [] i.val i.isLt
      (by rw [hall_eq, List.append_nil])
    simp only [List.length_append, lp0, lp1, lp2, lp3, lp4, ← Nat.add_assoc] at h
    exact h

lemma evalMemStmt_hBuildStaticTables {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 9 ≤ w) (EB : ExplicitLaneSymBlockParams) (lib0 : ℕ)
    (hlib300 : 300 ≤ lib0)
    (hEnd_w : diagStaticEnd EB lib0 + diagStaticConstMax EB < 2 ^ w)
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hrem : buildStaticCost EB ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildStaticTables EB lib0) wm om rem = some (wm', om, rem') ∧
      rem - buildStaticCost EB ≤ rem' ∧
      wm' dvHeap = diagStaticEnd EB lib0 ∧
      wm' dvLibOff = lib0 ∧
      wm' dvSixTbl = diagBase6 EB lib0 ∧
      wm' dvDTbl = diagBaseD EB lib0 ∧
      wm' dvSixIdxPtr = diagSixIdxP EB lib0 ∧
      wm' dvDIdxPtr = diagDIdxP EB lib0 ∧
      wm' dvDeg4Ptr = diagDeg4P EB lib0 ∧
      StaticPackMemOK EB lib0 (diagBase6 EB lib0) (diagBaseD EB lib0)
        (diagSixIdxP EB lib0) (diagDIdxP EB lib0) (diagDeg4P EB lib0) wm' ∧
      (∀ x, 32 ≤ x → x ∉ [dvHeap, dvLibOff, dvSixTbl, dvDTbl, dvSixIdxPtr, dvDIdxPtr, dvDeg4Ptr] →
        (x < lib0 ∨ diagStaticEnd EB lib0 ≤ x) → wm' x = wm x) := by
  have h512 : 512 ≤ 2 ^ w := by
    calc 512 = 2 ^ 9 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hlen_all : (allStaticWords EB lib0).length = diagStaticSize EB :=
    allStaticWords_length EB lib0
  have hlib_w : lib0 < 2 ^ w := by dsimp [diagStaticEnd] at hEnd_w; omega
  have hend_only_w : lib0 + (allStaticWords EB lib0).length < 2 ^ w := by
    rw [hlen_all]; dsimp [diagStaticEnd] at hEnd_w; omega
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ := evalMemStmt_hAssign
    (R := R) (A := A) (u := u) (Dc := Dc) (dst := dvHeap) (e := eC lib0) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) trivial hwm trivial (evalHExpr_const hlib_w)
    (by dsimp [hExprCost, buildStaticCost] at hrem ⊢; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  obtain ⟨wm2, rem2, hev2, hrem2, hv2_hp, hv2_mem, hfr2⟩ :=
    evalMemStmt_hWriteStaticList (by omega) dvHeap (by dsimp [dvHeap]; omega)
      (allStaticWords EB lib0) wm1 om lib0 rem1 hwm1_lt hv1 (by omega) hend_only_w
      (Or.inl (by dsimp [dvHeap]; omega))
      (fun v hv => lt_of_le_of_lt (allStaticWords_mem_le EB lib0 v hv) hEnd_w)
      (by rw [hlen_all]; dsimp [buildStaticCost, hExprCost] at hrem hrem1 ⊢; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have hseqAssign := fun (slot c : ℕ) (hc : c < 2 ^ w) (w0 : ℕ → ℕ) (rm0 : ℕ)
      (hw0 : ∀ a, w0 a < 2 ^ w) (hr0 : 42 ≤ rm0) =>
    evalMemStmt_hAssign (R := R) (A := A) (u := u) (Dc := Dc) (dst := slot) (e := eC c)
      (om := om) (rem := rm0) (by omega) (by simp [HExpr.depth]) trivial hw0 trivial
      (evalHExpr_const hc) (by dsimp [hExprCost]; omega)
  have hbc : ∀ c, c ≤ diagStaticEnd EB lib0 → c < 2 ^ w := fun c hc => by omega
  have hb6_w : diagBase6 EB lib0 < 2 ^ w :=
    hbc _ (by dsimp [diagBase6, diagStaticEnd, diagStaticSize, diagLibWords]; omega)
  have hbD_w : diagBaseD EB lib0 < 2 ^ w :=
    hbc _ (by dsimp [diagBaseD, diagBase6, diagStaticEnd, diagStaticSize, diagLibWords,
      diagS1SixWords]; omega)
  have hsx_w : diagSixIdxP EB lib0 < 2 ^ w :=
    hbc _ (by dsimp [diagSixIdxP, diagBaseD, diagBase6, diagStaticEnd, diagStaticSize,
      diagLibWords, diagS1SixWords, diagS1DWords]; omega)
  have hdI_w : diagDIdxP EB lib0 < 2 ^ w :=
    hbc _ (by dsimp [diagDIdxP, diagSixIdxP, diagBaseD, diagBase6, diagStaticEnd, diagStaticSize,
      diagLibWords, diagS1SixWords, diagS1DWords, diagSixIdxWords]; omega)
  have hd4_w : diagDeg4P EB lib0 < 2 ^ w :=
    hbc _ (by dsimp [diagDeg4P, diagDIdxP, diagSixIdxP, diagBaseD, diagBase6, diagStaticEnd,
      diagStaticSize, diagLibWords, diagS1SixWords, diagS1DWords, diagSixIdxWords,
      diagDIdxWords]; omega)
  rw [hlen_all] at hrem2
  dsimp only [buildStaticCost] at hrem
  dsimp only [hExprCost] at hrem1
  obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
    hseqAssign dvLibOff lib0 hlib_w wm2 rem2 hwm2_lt (by omega)
  dsimp only [hExprCost] at hrem3
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3
    hwm2_lt).2
  obtain ⟨wm4, rem4, hev4, hrem4, hv4, hfr4⟩ :=
    hseqAssign dvSixTbl (diagBase6 EB lib0) hb6_w wm3 rem3 hwm3_lt (by omega)
  dsimp only [hExprCost] at hrem4
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem3 _ wm3 om wm4 om rem4 hev4
    hwm3_lt).2
  obtain ⟨wm5, rem5, hev5, hrem5, hv5, hfr5⟩ :=
    hseqAssign dvDTbl (diagBaseD EB lib0) hbD_w wm4 rem4 hwm4_lt (by omega)
  dsimp only [hExprCost] at hrem5
  have hwm5_lt := (evalMemStmt_props w R A u Dc (by omega) rem4 _ wm4 om wm5 om rem5 hev5
    hwm4_lt).2
  obtain ⟨wm6, rem6, hev6, hrem6, hv6, hfr6⟩ :=
    hseqAssign dvSixIdxPtr (diagSixIdxP EB lib0) hsx_w wm5 rem5 hwm5_lt (by omega)
  dsimp only [hExprCost] at hrem6
  have hwm6_lt := (evalMemStmt_props w R A u Dc (by omega) rem5 _ wm5 om wm6 om rem6 hev6
    hwm5_lt).2
  obtain ⟨wm7, rem7, hev7, hrem7, hv7, hfr7⟩ :=
    hseqAssign dvDIdxPtr (diagDIdxP EB lib0) hdI_w wm6 rem6 hwm6_lt (by omega)
  dsimp only [hExprCost] at hrem7
  have hwm7_lt := (evalMemStmt_props w R A u Dc (by omega) rem6 _ wm6 om wm7 om rem7 hev7
    hwm6_lt).2
  obtain ⟨wm8, rem8, hev8, hrem8, hv8, hfr8⟩ :=
    hseqAssign dvDeg4Ptr (diagDeg4P EB lib0) hd4_w wm7 rem7 hwm7_lt (by omega)
  dsimp only [hExprCost] at hrem8
  have hmem_range : ∀ x, lib0 ≤ x → x < diagStaticEnd EB lib0 → wm8 x = wm2 x := by
    intro x hx1 hx2
    have hlt300 : ∀ s ∈ [dvDeg4Ptr, dvDIdxPtr, dvSixIdxPtr, dvDTbl, dvSixTbl, dvLibOff],
        s < 300 := fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | dsimp [dvDeg4Ptr]; decide | dsimp [dvDIdxPtr]; decide |
          dsimp [dvSixIdxPtr]; decide | dsimp [dvDTbl]; decide |
          dsimp [dvSixTbl]; decide | dsimp [dvLibOff]; decide
    have hne : ∀ s ∈ [dvDeg4Ptr, dvDIdxPtr, dvSixIdxPtr, dvDTbl, dvSixTbl, dvLibOff], x ≠ s :=
      fun s hs => by have := hlt300 s hs; omega
    exact (hfr8 x (by omega) (hne _ (by simp))).trans
      ((hfr7 x (by omega) (hne _ (by simp))).trans
        ((hfr6 x (by omega) (hne _ (by simp))).trans
          ((hfr5 x (by omega) (hne _ (by simp))).trans
            ((hfr4 x (by omega) (hne _ (by simp))).trans
              (hfr3 x (by omega) (hne _ (by simp)))))))
  have hstat2 := staticPackMemOK_of_words EB lib0 hlib300 wm2 hv2_mem
  have hstat8 := staticPackMemOK_frame EB lib0 (by omega) hstat2 hmem_range
  have hev_all : evalMemStmt w R A u Dc (hBuildStaticTables EB lib0) wm om rem =
      some (wm8, om, rem8) := by
    refine hMemStmt_mSeqList_cons (by omega) _ _ wm om wm1 om wm8 om rem rem1 rem8 hwm hev1 ?_
    refine hMemStmt_mSeqList_cons (by omega) _ _ wm1 om wm2 om wm8 om rem1 rem2 rem8
      hwm1_lt hev2 ?_
    refine hMemStmt_mSeqList_cons (by omega) _ _ wm2 om wm3 om wm8 om rem2 rem3 rem8
      hwm2_lt hev3 ?_
    refine hMemStmt_mSeqList_cons (by omega) _ _ wm3 om wm4 om wm8 om rem3 rem4 rem8
      hwm3_lt hev4 ?_
    refine hMemStmt_mSeqList_cons (by omega) _ _ wm4 om wm5 om wm8 om rem4 rem5 rem8
      hwm4_lt hev5 ?_
    refine hMemStmt_mSeqList_cons (by omega) _ _ wm5 om wm6 om wm8 om rem5 rem6 rem8
      hwm5_lt hev6 ?_
    exact hMemStmt_seq_eq (by omega) hwm6_lt hev7 hev8
  have hnot_rest : ∀ x, x ∉ [dvHeap, dvLibOff, dvSixTbl, dvDTbl, dvSixIdxPtr, dvDIdxPtr,
      dvDeg4Ptr] →
      x ≠ dvDeg4Ptr ∧ x ≠ dvDIdxPtr ∧ x ≠ dvSixIdxPtr ∧ x ≠ dvDTbl ∧ x ≠ dvSixTbl ∧
        x ≠ dvLibOff ∧ x ≠ dvHeap := by
    intro x hx
    exact ⟨fun h => hx (by simp [h]), fun h => hx (by simp [h]), fun h => hx (by simp [h]),
      fun h => hx (by simp [h]), fun h => hx (by simp [h]), fun h => hx (by simp [h]),
      fun h => hx (by simp [h])⟩
  refine ⟨wm8, rem8, hev_all, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hstat8, fun x hx hnot hrange => ?_⟩
  · dsimp only [buildStaticCost]; omega
  · have hhp2 : wm2 dvHeap = diagStaticEnd EB lib0 := by
      rw [hv2_hp, hlen_all]; rfl
    exact (hfr8 _ (by decide) (by decide)).trans
      ((hfr7 _ (by decide) (by decide)).trans
        ((hfr6 _ (by decide) (by decide)).trans
          ((hfr5 _ (by decide) (by decide)).trans
            ((hfr4 _ (by decide) (by decide)).trans
              ((hfr3 _ (by decide) (by decide)).trans hhp2)))))
  · exact (hfr8 _ (by decide) (by decide)).trans
      ((hfr7 _ (by decide) (by decide)).trans
        ((hfr6 _ (by decide) (by decide)).trans
          ((hfr5 _ (by decide) (by decide)).trans
            ((hfr4 _ (by decide) (by decide)).trans hv3))))
  · exact (hfr8 _ (by decide) (by decide)).trans
      ((hfr7 _ (by decide) (by decide)).trans
        ((hfr6 _ (by decide) (by decide)).trans
          ((hfr5 _ (by decide) (by decide)).trans hv4)))
  · exact (hfr8 _ (by decide) (by decide)).trans
      ((hfr7 _ (by decide) (by decide)).trans
        ((hfr6 _ (by decide) (by decide)).trans hv5))
  · exact (hfr8 _ (by decide) (by decide)).trans
      ((hfr7 _ (by decide) (by decide)).trans hv6)
  · exact (hfr8 _ (by decide) (by decide)).trans hv7
  · exact hv8
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hnot_rest x hnot
    have hrg2 : x < lib0 ∨ lib0 + (allStaticWords EB lib0).length ≤ x := by
      rw [hlen_all]; exact hrange
    exact (hfr8 x hx h1).trans ((hfr7 x hx h2).trans ((hfr6 x hx h3).trans
      ((hfr5 x hx h4).trans ((hfr4 x hx h5).trans ((hfr3 x hx h6).trans
        ((hfr2 x hx h7 hrg2).trans (hfr1 x hx h7)))))))

/-! #### §4B.2c.3a: `SymGraphMem` and Constructive Paired Initial `CanonCfg` Bridge -/

lemma canonCfg_numPos (cf : CanonCfg) : cf.G.numPos = cf.nX * 2 ^ cf.G.L := by
  unfold LaneBaseGraph.numPos
  rw [Fintype.card_congr cf.eX.symm, Fintype.card_fin]

/-- Memory layout invariant representing an entire `CanonCfg` (`G`, `b`, and per-position
`CanonSymFactors` ops) inside `workMem`. -/
def SymGraphMem (wm : ℕ → ℕ) (cf : CanonCfg) (b : cf.G.Arc → ℕ)
    {F : LaneFactors cf.G b} {lib : List TermCircuit}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib) (hpLo : ℕ) : Prop :=
  let G := cf.G
  let d := G.d
  let L := G.L
  let nX := cf.nX
  let numPos := nX * 2 ^ L
  let graphP := wm dvCurGraph
  let widthsP := wm dvCurWidths
  let opsP := wm dvCurOpsPtr
  let hpHi := wm dvHeap
  wm dvCurNX = nX ∧
  wm dvCurD = d ∧
  wm dvCurL = L ∧
  wm dvCurNumPos = numPos ∧
  hpLo ≤ graphP ∧
  graphP + 6 * (nX * d) ≤ widthsP ∧
  widthsP + numPos * d ≤ opsP ∧
  opsP + 4 * numPos ≤ hpHi ∧
  (∀ (ix : Fin nX) (h : Fin d),
    let x := cf.eX ix
    let entry := graphP + 6 * (ix.val * d + h.val)
    let inA := G.inBase x h
    wm entry = (cf.eX.symm (G.dst (x, h))).val ∧
    wm (entry + 1) = (G.inSlot (x, h)).val ∧
    wm (entry + 2) = (finVecEquiv L (G.displ (x, h))).val ∧
    wm (entry + 3) = (cf.eX.symm inA.1).val ∧
    wm (entry + 4) = inA.2.val ∧
    wm (entry + 5) = (finVecEquiv L (G.displ inA)).val) ∧
  (∀ (ix : Fin nX) (ig : Fin (2 ^ L)) (h : Fin d),
    let posIdx := ix.val * 2 ^ L + ig.val
    let g := (finVecEquiv L).symm ig
    wm (widthsP + posIdx * d + h.val) = b ((cf.eX ix, h), g)) ∧
  (∀ (ix : Fin nX) (ig : Fin (2 ^ L)),
    let posIdx := ix.val * 2 ^ L + ig.val
    let pos : G.Pos := (cf.eX ix, (finVecEquiv L).symm ig)
    let p := C.p pos
    let row := opsP + 4 * posIdx
    wm row = p.numIn ∧
    wm (row + 1) = p.numHid ∧
    opsP + 4 * numPos ≤ wm (row + 2) ∧
    wm (row + 2) + 7 * p.ops.length ≤ hpHi ∧
    SymOpsMem wm (wm (row + 2)) (opsP + 4 * numPos) hpHi p.ops ∧
    wm (row + 3) = p.ops.length)

lemma symGraphMem_frame {wm wm' : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {F : LaneFactors cf.G b} {lib : List TermCircuit}
    {C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib} {hpLo : ℕ}
    (hS : SymGraphMem wm cf b C hpLo)
    (hHp : wm dvHeap ≤ wm' dvHeap)
    (hSc : wm' dvCurNX = wm dvCurNX ∧ wm' dvCurD = wm dvCurD ∧ wm' dvCurL = wm dvCurL ∧
      wm' dvCurNumPos = wm dvCurNumPos ∧ wm' dvCurGraph = wm dvCurGraph ∧
      wm' dvCurWidths = wm dvCurWidths ∧ wm' dvCurOpsPtr = wm dvCurOpsPtr)
    (hMem : ∀ x, hpLo ≤ x → x < wm dvHeap → wm' x = wm x) :
    SymGraphMem wm' cf b C hpLo := by
  obtain ⟨hnx, hd, hl, hnp, hgp, hgw, hwo, hoh, hG, hW, hO⟩ := hS
  refine ⟨hSc.1.trans hnx, hSc.2.1.trans hd, hSc.2.2.1.trans hl, hSc.2.2.2.1.trans hnp,
    by rw [hSc.2.2.2.2.1]; exact hgp,
    by rw [hSc.2.2.2.2.1, hSc.2.2.2.2.2.1]; exact hgw,
    by rw [hSc.2.2.2.2.2.1, hSc.2.2.2.2.2.2]; exact hwo,
    by rw [hSc.2.2.2.2.2.2]; exact le_trans hoh hHp,
    fun ix h => ?_, fun ix ig h => ?_, fun ix ig => ?_⟩
  · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hG ix h
    have hb : ∀ r < 6, hpLo ≤ wm dvCurGraph + 6 * (ix.val * cf.G.d + h.val) + r ∧
        wm dvCurGraph + 6 * (ix.val * cf.G.d + h.val) + r < wm dvHeap := fun r hr => by
      have hil : ix.val * cf.G.d + h.val + 1 ≤ cf.nX * cf.G.d := by
        have := Nat.mul_le_mul_right cf.G.d (Nat.succ_le_of_lt ix.isLt)
        rw [Nat.succ_mul] at this
        have := h.isLt
        omega
      omega
    rw [hSc.2.2.2.2.1]
    exact ⟨(hMem _ (hb 0 (by omega)).1 (hb 0 (by omega)).2).trans e0,
      (hMem _ (hb 1 (by omega)).1 (hb 1 (by omega)).2).trans e1,
      (hMem _ (hb 2 (by omega)).1 (hb 2 (by omega)).2).trans e2,
      (hMem _ (hb 3 (by omega)).1 (hb 3 (by omega)).2).trans e3,
      (hMem _ (hb 4 (by omega)).1 (hb 4 (by omega)).2).trans e4,
      (hMem _ (hb 5 (by omega)).1 (hb 5 (by omega)).2).trans e5⟩
  · have hw0 : hpLo ≤ wm dvCurWidths + (ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val ∧
        wm dvCurWidths + (ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val < wm dvHeap := by
      have hil : ix.val * 2 ^ cf.G.L + ig.val + 1 ≤ cf.nX * 2 ^ cf.G.L := by
        have := Nat.mul_le_mul_right (2 ^ cf.G.L) (Nat.succ_le_of_lt ix.isLt)
        rw [Nat.succ_mul] at this
        have := ig.isLt
        omega
      have hmul := Nat.mul_le_mul_right cf.G.d hil
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have := h.isLt
      omega
    rw [hSc.2.2.2.2.2.1]
    exact (hMem _ hw0.1 hw0.2).trans (hW ix ig h)
  · obtain ⟨r0, r1, r2lo, r2hi, rmem, r3⟩ := hO ix ig
    have hrow : ∀ r < 4, hpLo ≤ wm dvCurOpsPtr + 4 * (ix.val * 2 ^ cf.G.L + ig.val) + r ∧
        wm dvCurOpsPtr + 4 * (ix.val * 2 ^ cf.G.L + ig.val) + r < wm dvHeap := fun r hr => by
      have hil : ix.val * 2 ^ cf.G.L + ig.val + 1 ≤ cf.nX * 2 ^ cf.G.L := by
        have := Nat.mul_le_mul_right (2 ^ cf.G.L) (Nat.succ_le_of_lt ix.isLt)
        rw [Nat.succ_mul] at this
        have := ig.isLt
        omega
      omega
    have hr2eq : wm' (wm dvCurOpsPtr + 4 * (ix.val * 2 ^ cf.G.L + ig.val) + 2) =
        wm (wm dvCurOpsPtr + 4 * (ix.val * 2 ^ cf.G.L + ig.val) + 2) :=
      hMem _ (hrow 2 (by omega)).1 (hrow 2 (by omega)).2
    dsimp only
    rw [hSc.2.2.2.2.2.2, hr2eq]
    refine ⟨(hMem _ (hrow 0 (by omega)).1 (hrow 0 (by omega)).2).trans r0,
      (hMem _ (hrow 1 (by omega)).1 (hrow 1 (by omega)).2).trans r1,
      r2lo, le_trans r2hi hHp, ?_,
      (hMem _ (hrow 3 (by omega)).1 (hrow 3 (by omega)).2).trans r3⟩
    exact symOpsMem_mono le_rfl hHp
      (symOpsMem_frame rmem
        (fun x hx1 hx2 => hMem x (by omega) (by omega))
        (fun x hx1 hx2 => hMem x (by omega) hx2))

/-- Explicit bijection `Fin (n + 3 * numGates + 2) ≃ CircuitSite n numGates`. -/
def siteFinEquiv (n numGates : ℕ) : Fin (n + 3 * numGates + 2) ≃ CircuitSite n numGates where
  toFun i :=
    if h1 : i.val < n then .inPin ⟨i.val, h1⟩
    else if h2 : i.val < n + numGates then .gateSite ⟨i.val - n, by omega⟩
    else if h3 : i.val < n + 2 * numGates then
      .chainSite (.gateIn1 ⟨i.val - (n + numGates), by omega⟩)
    else if h4 : i.val < n + 3 * numGates then
      .chainSite (.gateIn2 ⟨i.val - (n + 2 * numGates), by omega⟩)
    else if _h5 : i.val = n + 3 * numGates then .chainSite .circOut
    else .outSite
  invFun s := match s with
    | .inPin k => ⟨k.val, by omega⟩
    | .gateSite g => ⟨n + g.val, by omega⟩
    | .chainSite (.gateIn1 g) => ⟨n + numGates + g.val, by omega⟩
    | .chainSite (.gateIn2 g) => ⟨n + 2 * numGates + g.val, by omega⟩
    | .chainSite .circOut => ⟨n + 3 * numGates, by omega⟩
    | .outSite => ⟨n + 3 * numGates + 1, by omega⟩
  left_inv i := by
    ext; dsimp only
    by_cases h1 : i.val < n
    · rw [dif_pos h1]
    · rw [dif_neg h1]
      by_cases h2 : i.val < n + numGates
      · rw [dif_pos h2]; dsimp only; omega
      · rw [dif_neg h2]
        by_cases h3 : i.val < n + 2 * numGates
        · rw [dif_pos h3]; dsimp only; omega
        · rw [dif_neg h3]
          by_cases h4 : i.val < n + 3 * numGates
          · rw [dif_pos h4]; dsimp only; omega
          · rw [dif_neg h4]
            by_cases h5 : i.val = n + 3 * numGates
            · rw [dif_pos h5]; exact h5.symm
            · rw [dif_neg h5]; dsimp only; omega
  right_inv s := by
    cases s with
    | inPin k => simp [k.isLt]
    | gateSite g =>
      dsimp only
      rw [dif_neg (by omega), dif_pos (by omega)]
      simp
    | chainSite c =>
      cases c with
      | gateIn1 g =>
        dsimp only
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        simp
      | gateIn2 g =>
        dsimp only
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        simp
      | circOut =>
        dsimp only
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
          dif_pos rfl]
    | outSite =>
      dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega)]

/-- Explicit vertex bijection `Fin ((n + 3 * numGates + 2) * 2) ≃ CircuitSite n numGates × Fin 2`.
-/
def baseXEquiv (n numGates : ℕ) :
    Fin ((n + 3 * numGates + 2) * 2) ≃ CircuitSite n numGates × Fin 2 :=
  (canonFinMulEquiv (n + 3 * numGates + 2) 2 (by omega)).trans
    (Equiv.prodCongr (siteFinEquiv n numGates) (Equiv.refl _))

section ConstructiveInitGraph

lemma baseArcIncidentCover_inj {n eBeta eHigh eu w A L : ℕ} (_hL : 1 ≤ L)
    (_hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates)
    {i j : Fin 3} {e : BaseCircuitArc n C.numGates eu w L C}
    (hi : baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (w := w) (A := A)
      C site i = some e)
    (hj : baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (w := w) (A := A)
      C site j = some e) :
    i = j := by
  have hchain01 : ∀ (c : WireConsumer n C.numGates),
      baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (w := w) (A := A)
        C (.chainSite c) 0 = some e →
      baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (w := w) (A := A)
        C (.chainSite c) 1 = some e → False := by
    intro c h0 h1
    dsimp only [baseArcIncidentCover] at h0 h1
    by_cases hc : consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length
    · rw [dif_pos hc] at h1
      by_cases hz : consumerChainIdx C c = 0
      · rw [dif_pos hz] at h0
        by_cases hk : wireUses C (consumerWire C c) ≠ []
        · rw [dif_pos hk, ← h1] at h0; cases h0
        · rw [dif_neg hk] at h0; cases h0
      · rw [dif_neg hz] at h0
        split_ifs at h0 with hp
        have heq := BaseCircuitArc.chain.inj (Option.some.inj (h0.trans h1.symm))
        have hval := congrArg Subtype.val heq
        have hidx := congrArg (fun x => (wireUses C (consumerWire C c)).idxOf x) hval
        dsimp only at hidx
        rw [(wireUses_nodup C _).idxOf_getElem _
          (by have := consumerChainIdx_lt C c; omega)] at hidx
        change consumerChainIdx C c - 1 = consumerChainIdx C c at hidx
        omega
    · rw [dif_neg hc] at h1; cases h1
  cases site with
  | inPin k =>
    fin_cases i <;> fin_cases j <;> dsimp only [baseArcIncidentCover] at hi hj
    · rfl
    · split_ifs at hi; cases hi
      cases h : traceBitSlotInfo w A (2 ^ eu) L k.val with
      | none => rw [h] at hj; cases hj
      | some kind => cases kind <;> rw [h] at hj <;> cases hj
    · cases hj
    · split_ifs at hj; cases hj
      cases h : traceBitSlotInfo w A (2 ^ eu) L k.val with
      | none => rw [h] at hi; cases hi
      | some kind => cases kind <;> rw [h] at hi <;> cases hi
    · rfl
    · cases hj
    · cases hi
    · cases hi
    · rfl
  | gateSite g =>
    fin_cases i <;> fin_cases j <;> dsimp only [baseArcIncidentCover] at hi hj
    · rfl
    · split_ifs at hi; cases hi; cases hj
    · split_ifs at hi; cases hi; cases hj
    · split_ifs at hj; cases hj; cases hi
    · rfl
    · rw [← hi] at hj; cases hj
    · split_ifs at hj; cases hj; cases hi
    · rw [← hi] at hj; cases hj
    · rfl
  | chainSite c =>
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hchain01 c hi hj)
    · dsimp only [baseArcIncidentCover] at hi hj
      split_ifs at hi <;> rw [← hj] at hi <;> cases hi
    · exact False.elim (hchain01 c hj hi)
    · rfl
    · dsimp only [baseArcIncidentCover] at hi hj
      split_ifs at hi; rw [← hj] at hi; cases hi
    · dsimp only [baseArcIncidentCover] at hi hj
      split_ifs at hj <;> rw [← hi] at hj <;> cases hj
    · dsimp only [baseArcIncidentCover] at hi hj
      split_ifs at hj; rw [← hi] at hj; cases hj
    · rfl
  | outSite =>
    fin_cases i <;> fin_cases j <;> dsimp only [baseArcIncidentCover] at hi hj
    · rfl
    · cases hj
    · cases hj
    · cases hi
    · rfl
    · cases hj
    · cases hi
    · cases hi
    · rfl

lemma baseArcIncidentCover_mem {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates)
    (e : BaseCircuitArc n C.numGates eu w L C)
    (he : baseArcSrc hL hfit C e = site ∨
      baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = site) :
    ∃ r : Fin 3,
      baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (w := w) (A := A)
        C site r = some e := by
  cases e with
  | src k =>
    rcases k with ⟨⟨kv, hkv⟩, hk⟩
    rcases he with hs | hd
    · dsimp only [baseArcSrc, wireSourceSite] at hs
      split_ifs at hs with hkn
      · subst hs; exact ⟨0, by dsimp only [baseArcIncidentCover]; simp [hk]⟩
      · subst hs
        have hkeq : (⟨n + (kv - n), by omega⟩ : Fin (n + C.numGates)) = ⟨kv, hkv⟩ := by
          ext; dsimp only; omega
        exact ⟨0, by dsimp only [baseArcIncidentCover]; simp [hkeq, hk]⟩
    · dsimp only [baseArcDst] at hd
      subst hd
      set c := (wireUses C ⟨kv, hkv⟩).head hk
      have hhead : (wireUses C ⟨kv, hkv⟩)[0]'(List.length_pos_of_ne_nil hk) = c := by
        simp [c, List.head_eq_getElem]
      have hkw : consumerWire C c = ⟨kv, hkv⟩ := (mem_wireUses_iff C _ c).mp (List.head_mem _)
      have hidx0 : consumerChainIdx C c = 0 := by
        unfold consumerChainIdx
        rw [hkw, ← hhead]
        exact (wireUses_nodup C _).idxOf_getElem 0 (List.length_pos_of_ne_nil hk)
      refine ⟨0, ?_⟩
      dsimp only [baseArcIncidentCover]
      rw [dif_pos hidx0]
      simp only [hkw, dif_pos hk]
  | chain c =>
    rcases c with ⟨c, hc⟩
    rcases he with hs | hd
    · dsimp only [baseArcSrc] at hs; subst hs
      exact ⟨1, by dsimp only [baseArcIncidentCover]; simp [hc]⟩
    · dsimp only [baseArcDst] at hd; subst hd
      set c2 := (wireUses C (consumerWire C c))[consumerChainIdx C c + 1]'hc
      have hkw2 : consumerWire C c2 = consumerWire C c :=
        (mem_wireUses_iff C _ _).mp (List.getElem_mem _)
      have hidx2 : consumerChainIdx C c2 = consumerChainIdx C c + 1 := by
        unfold consumerChainIdx; rw [hkw2]
        exact (wireUses_nodup C _).idxOf_getElem _ hc
      have hne0 : consumerChainIdx C c2 ≠ 0 := by omega
      have hcPrev_eq : (wireUses C (consumerWire C c2))[consumerChainIdx C c2 - 1]'(by
          have := consumerChainIdx_lt C c2; omega) = c := by
        have hlt := consumerChainIdx_lt C c
        have heq_sub : consumerChainIdx C c2 - 1 = consumerChainIdx C c := by omega
        simp only [hkw2, heq_sub]
        exact List.getElem_idxOf hlt
      refine ⟨0, ?_⟩
      dsimp only [baseArcIncidentCover]
      rw [dif_neg hne0]
      split_ifs with hp
      · congr 2; ext; exact hcPrev_eq
      · exfalso; apply hp; simpa [hcPrev_eq] using hc
  | tap c =>
    rcases he with hs | hd
    · dsimp only [baseArcSrc] at hs; subst hs; exact ⟨2, rfl⟩
    · dsimp only [baseArcDst] at hd
      cases c with
      | gateIn1 g => subst hd; exact ⟨1, rfl⟩
      | gateIn2 g => subst hd; exact ⟨2, rfl⟩
      | circOut => subst hd; exact ⟨0, rfl⟩
  | localTrace j d b =>
    have hw_pos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
    rcases he with hs | hd
    · dsimp only [baseArcSrc] at hs; subst hs
      have hslot := traceBitSlotInfo_traceInputBitIdx (A := A) (L := L) hw_pos hL j 0
        (by omega) d b
      simp only [↓reduceIte] at hslot
      exact ⟨1, by dsimp only [baseArcIncidentCover]; simp [hslot]⟩
    · dsimp only [baseArcDst] at hd; subst hd
      have hslot := traceBitSlotInfo_traceInputBitIdx (A := A) (L := L) hw_pos hL j 1
        (by omega) d b
      simp only [Nat.one_ne_zero, ↓reduceIte] at hslot
      exact ⟨1, by dsimp only [baseArcIncidentCover]; simp [hslot]⟩
  | commTrace j m d b =>
    have hw_pos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
    rcases he with hs | hd
    · dsimp only [baseArcSrc] at hs; subst hs
      have hslot := traceBitSlotInfo_traceInputBitIdx (A := A) (L := L) hw_pos hL j
        (2 + 2 * m.val) (by omega) d b
      have hne0 : 2 + 2 * m.val ≠ 0 := by omega
      have hne1 : 2 + 2 * m.val ≠ 1 := by omega
      have hm_eq : (2 + 2 * m.val - 2) / 2 = m.val := by omega
      have hev : (2 + 2 * m.val) % 2 = 0 := by omega
      simp only [hne0, ↓reduceIte, hne1, hm_eq, m.isLt, ↓reduceDIte, hev] at hslot
      exact ⟨1, by dsimp only [baseArcIncidentCover]; simp [hslot]⟩
    · dsimp only [baseArcDst] at hd; subst hd
      set mask := (diagMaskList L).getD m.val 0
      set mJ := (mask / 2 ^ (eBeta + eHigh)) % 2 ^ eu
      set j' : Fin (2 ^ eu) :=
        ⟨j.val ^^^ mJ, Nat.xor_lt_two_pow j.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
      have hslot := traceBitSlotInfo_traceInputBitIdx (A := A) (L := L) hw_pos hL j'
        (3 + 2 * m.val) (by omega) d b
      have hne0 : 3 + 2 * m.val ≠ 0 := by omega
      have hne1 : 3 + 2 * m.val ≠ 1 := by omega
      have hm_eq : (3 + 2 * m.val - 2) / 2 = m.val := by omega
      have hodd : (3 + 2 * m.val) % 2 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, hne1, hm_eq, m.isLt, ↓reduceDIte, hodd] at hslot
      refine ⟨1, ?_⟩
      dsimp only [j', mJ, mask] at hslot
      dsimp only [baseArcIncidentCover]
      simp only [hslot]
      congr 2
      have hinv : j'.val ^^^ mJ = j.val := by
        dsimp only [j']; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      exact Fin.ext hinv

/-- Constructive ordered list of real outgoing `BaseCircuitArc`s at `site`. -/
def baseArcOutList {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates) :
    List {e : BaseCircuitArc n C.numGates eu w L C // baseArcSrc hL hfit C e = site} :=
  (List.finRange 3).filterMap fun i =>
    match baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (w := w) (A := A) C site i with
    | some e => if h : baseArcSrc hL hfit C e = site then some ⟨e, h⟩ else none
    | none => none

/-- Constructive ordered list of real incoming `BaseCircuitArc`s at `site`. -/
def baseArcInList {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates) :
    List {e : BaseCircuitArc n C.numGates eu w L C //
      baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = site} :=
  (List.finRange 3).filterMap fun i =>
    match baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (w := w) (A := A) C site i with
    | some e =>
      if h : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = site
      then some ⟨e, h⟩ else none
    | none => none

lemma baseArcOutList_nodup {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates) :
    (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).Nodup := by
  refine canonPtwFilterMap_nodup (List.nodup_finRange 3) _ fun i j x hi hj => ?_
  cases hci : baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (w := w) (A := A) C site i with
  | none => rw [hci] at hi; cases hi
  | some ei =>
    cases hcj : baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (w := w) (A := A)
        C site j with
    | none => rw [hcj] at hj; cases hj
    | some ej =>
      rw [hci] at hi; rw [hcj] at hj; dsimp only at hi hj
      split_ifs at hi; split_ifs at hj
      have heq : ei = ej :=
        congrArg Subtype.val ((Option.some.inj hi).trans (Option.some.inj hj).symm)
      subst heq
      exact baseArcIncidentCover_inj hL hfit C site hci hcj

lemma baseArcInList_nodup {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates) :
    (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).Nodup := by
  refine canonPtwFilterMap_nodup (List.nodup_finRange 3) _ fun i j x hi hj => ?_
  cases hci : baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (w := w) (A := A) C site i with
  | none => rw [hci] at hi; cases hi
  | some ei =>
    cases hcj : baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (w := w) (A := A)
        C site j with
    | none => rw [hcj] at hj; cases hj
    | some ej =>
      rw [hci] at hi; rw [hcj] at hj; dsimp only at hi hj
      split_ifs at hi; split_ifs at hj
      have heq : ei = ej :=
        congrArg Subtype.val ((Option.some.inj hi).trans (Option.some.inj hj).symm)
      subst heq
      exact baseArcIncidentCover_inj hL hfit C site hci hcj

lemma baseArcOutList_mem {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates)
    (e : {e : BaseCircuitArc n C.numGates eu w L C // baseArcSrc hL hfit C e = site}) :
    e ∈ baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site := by
  rw [baseArcOutList, List.mem_filterMap]
  obtain ⟨r, hr⟩ := baseArcIncidentCover_mem (eBeta := eBeta) (eHigh := eHigh) hL hfit C site e.1
    (.inl e.2)
  refine ⟨r, List.mem_finRange r, ?_⟩
  rw [hr]; dsimp only; rw [dif_pos e.2]

lemma baseArcInList_mem {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates)
    (e : {e : BaseCircuitArc n C.numGates eu w L C //
      baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = site}) :
    e ∈ baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site := by
  rw [baseArcInList, List.mem_filterMap]
  obtain ⟨r, hr⟩ := baseArcIncidentCover_mem (eBeta := eBeta) (eHigh := eHigh) hL hfit C site e.1
    (.inr e.2)
  refine ⟨r, List.mem_finRange r, ?_⟩
  rw [hr]; dsimp only; rw [dif_pos e.2]

lemma baseArcOutIn_length_add {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates) :
    (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length +
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length =
      baseArcSiteDeg (eBeta := eBeta) (eHigh := eHigh) hL hfit C site := by
  classical
  let eOut := listMemEquiv (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site)
    (baseArcOutList_nodup hL hfit C site) (baseArcOutList_mem hL hfit C site)
  let eIn := listMemEquiv (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site)
    (baseArcInList_nodup hL hfit C site) (baseArcInList_mem hL hfit C site)
  have hcOut : Fintype.card {e : BaseCircuitArc n C.numGates eu w L C //
      baseArcSrc hL hfit C e = site} =
      (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length := by
    simpa using (Fintype.card_congr eOut).symm
  have hcIn : Fintype.card {e : BaseCircuitArc n C.numGates eu w L C //
      baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = site} =
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length := by
    simpa using (Fintype.card_congr eIn).symm
  let eFiber : {a : BaseArc64 eBeta eHigh eu w A L hL hfit C //
      baseArc64Src (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C) a =
        (site, 0)} ≃
      {e : BaseCircuitArc n C.numGates eu w L C // baseArcSrc hL hfit C e = site} ⊕
      {e : BaseCircuitArc n C.numGates eu w L C //
        baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = site} ⊕
      Fin (64 - baseArcSiteDeg (eBeta := eBeta) (eHigh := eHigh) hL hfit C site) :=
    { toFun := fun a => match h : a.1 with
        | .real e => Sum.inl ⟨e, congrArg Prod.fst (h ▸ a.2)⟩
        | .shadow e => Sum.inr (Sum.inl ⟨e, congrArg Prod.fst (h ▸ a.2)⟩)
        | .mirrorOut e => False.elim (by have := a.2; rw [h] at this; simp [baseArc64Src] at this)
        | .mirrorIn e => False.elim (by have := a.2; rw [h] at this; simp [baseArc64Src] at this)
        | .bridge01 s r => Sum.inr (Sum.inr (Fin.cast (by
            have : s = site := congrArg Prod.fst (h ▸ a.2)
            rw [this]) r))
        | .bridge10 s r => False.elim (by have := a.2; rw [h] at this; simp [baseArc64Src] at this)
      invFun := fun
        | Sum.inl ⟨e, he⟩ => ⟨.real e, Prod.ext he rfl⟩
        | Sum.inr (Sum.inl ⟨e, he⟩) => ⟨.shadow e, Prod.ext he rfl⟩
        | Sum.inr (Sum.inr r) => ⟨.bridge01 site r, rfl⟩
      left_inv := fun ⟨a, ha⟩ => by
        cases a with
        | real e => rfl
        | shadow e => rfl
        | mirrorOut e => simp [baseArc64Src] at ha
        | mirrorIn e => simp [baseArc64Src] at ha
        | bridge01 s r =>
          obtain rfl : s = site := congrArg Prod.fst ha
          rfl
        | bridge10 s r => simp [baseArc64Src] at ha
      right_inv := fun x => by
        rcases x with ⟨e, he⟩ | (⟨e, he⟩ | r) <;> rfl }
  have hc64 := (Fintype.card_congr eFiber).symm.trans
    (baseArc64_hout (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0))
  simp only [Fintype.card_sum, Fintype.card_fin, hcOut, hcIn] at hc64
  have hdeg3 := baseArcSiteDeg_le_three (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
  omega

/-- Constructive 64-element outgoing fiber list for `BaseArc64` at `(site, side)`. -/
def baseArc64OutList {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (v : CircuitSite n C.numGates × Fin 2) :
    List {a : BaseArc64 eBeta eHigh eu w A L hL hfit C //
      baseArc64Src (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C) a = v} :=
  let site := v.1
  let outL := baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
  let inL := baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
  let bridge := List.finRange (64 - baseArcSiteDeg (eBeta := eBeta) (eHigh := eHigh) hL hfit C site)
  match hv : v.2 with
  | 0 =>
    (outL.map fun e => ⟨.real e.1, Prod.ext e.2 hv.symm⟩) ++
    (inL.map fun e => ⟨.shadow e.1, Prod.ext e.2 hv.symm⟩) ++
    (bridge.map fun r => ⟨.bridge01 site r, Prod.ext rfl hv.symm⟩)
  | 1 =>
    (outL.map fun e => ⟨.mirrorOut e.1, Prod.ext e.2 hv.symm⟩) ++
    (inL.map fun e => ⟨.mirrorIn e.1, Prod.ext e.2 hv.symm⟩) ++
    (bridge.map fun r => ⟨.bridge10 site r, Prod.ext rfl hv.symm⟩)

/-- Constructive 64-element incoming fiber list for `BaseArc64` at `(site, side)`. -/
def baseArc64InList {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (v : CircuitSite n C.numGates × Fin 2) :
    List {a : BaseArc64 eBeta eHigh eu w A L hL hfit C //
      baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C) a = v} :=
  let site := v.1
  let outL := baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
  let inL := baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
  let bridge := List.finRange (64 - baseArcSiteDeg (eBeta := eBeta) (eHigh := eHigh) hL hfit C site)
  match hv : v.2 with
  | 0 =>
    (inL.map fun e => ⟨.real e.1, Prod.ext e.2 hv.symm⟩) ++
    (outL.map fun e => ⟨.shadow e.1, Prod.ext e.2 hv.symm⟩) ++
    (bridge.map fun r => ⟨.bridge10 site r, Prod.ext rfl hv.symm⟩)
  | 1 =>
    (inL.map fun e => ⟨.mirrorOut e.1, Prod.ext e.2 hv.symm⟩) ++
    (outL.map fun e => ⟨.mirrorIn e.1, Prod.ext e.2 hv.symm⟩) ++
    (bridge.map fun r => ⟨.bridge01 site r, Prod.ext rfl hv.symm⟩)

lemma baseArc64OutList_nodup {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (v : CircuitSite n C.numGates × Fin 2) :
    (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v).Nodup := by
  have nd1 : (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v.1).Nodup :=
    baseArcOutList_nodup hL hfit C v.1
  have nd2 : (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v.1).Nodup :=
    baseArcInList_nodup hL hfit C v.1
  have nd3 : (List.finRange (64 - baseArcSiteDeg (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      v.1)).Nodup := List.nodup_finRange _
  dsimp only [baseArc64OutList]
  rcases v with ⟨site, s⟩
  fin_cases s <;> dsimp only
  · refine List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_
    · exact nd1.map fun _ _ h => Subtype.ext (BaseArc64.real.inj (congrArg Subtype.val h))
    · exact nd2.map fun _ _ h => Subtype.ext (BaseArc64.shadow.inj (congrArg Subtype.val h))
    · intro x hx hy
      simp only [List.mem_map] at hx hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; cases h
    · exact nd3.map fun _ _ h => by
        obtain ⟨_, hr⟩ := BaseArc64.bridge01.inj (congrArg Subtype.val h)
        exact eq_of_heq hr
    · intro x hx hy
      simp only [List.mem_append, List.mem_map] at hx hy
      rcases hy with ⟨_, _, rfl⟩
      rcases hx with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · refine List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_
    · exact nd1.map fun _ _ h => Subtype.ext (BaseArc64.mirrorOut.inj (congrArg Subtype.val h))
    · exact nd2.map fun _ _ h => Subtype.ext (BaseArc64.mirrorIn.inj (congrArg Subtype.val h))
    · intro x hx hy
      simp only [List.mem_map] at hx hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; cases h
    · exact nd3.map fun _ _ h => by
        obtain ⟨_, hr⟩ := BaseArc64.bridge10.inj (congrArg Subtype.val h)
        exact eq_of_heq hr
    · intro x hx hy
      simp only [List.mem_append, List.mem_map] at hx hy
      rcases hy with ⟨_, _, rfl⟩
      rcases hx with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

lemma baseArc64InList_nodup {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (v : CircuitSite n C.numGates × Fin 2) :
    (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v).Nodup := by
  have nd1 : (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v.1).Nodup :=
    baseArcOutList_nodup hL hfit C v.1
  have nd2 : (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v.1).Nodup :=
    baseArcInList_nodup hL hfit C v.1
  have nd3 : (List.finRange (64 - baseArcSiteDeg (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      v.1)).Nodup := List.nodup_finRange _
  dsimp only [baseArc64InList]
  rcases v with ⟨site, s⟩
  fin_cases s <;> dsimp only
  · refine List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_
    · exact nd2.map fun _ _ h => Subtype.ext (BaseArc64.real.inj (congrArg Subtype.val h))
    · exact nd1.map fun _ _ h => Subtype.ext (BaseArc64.shadow.inj (congrArg Subtype.val h))
    · intro x hx hy
      simp only [List.mem_map] at hx hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; cases h
    · exact nd3.map fun _ _ h => by
        obtain ⟨_, hr⟩ := BaseArc64.bridge10.inj (congrArg Subtype.val h)
        exact eq_of_heq hr
    · intro x hx hy
      simp only [List.mem_append, List.mem_map] at hx hy
      rcases hy with ⟨_, _, rfl⟩
      rcases hx with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · refine List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_
    · exact nd2.map fun _ _ h => Subtype.ext (BaseArc64.mirrorOut.inj (congrArg Subtype.val h))
    · exact nd1.map fun _ _ h => Subtype.ext (BaseArc64.mirrorIn.inj (congrArg Subtype.val h))
    · intro x hx hy
      simp only [List.mem_map] at hx hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; cases h
    · exact nd3.map fun _ _ h => by
        obtain ⟨_, hr⟩ := BaseArc64.bridge01.inj (congrArg Subtype.val h)
        exact eq_of_heq hr
    · intro x hx hy
      simp only [List.mem_append, List.mem_map] at hx hy
      rcases hy with ⟨_, _, rfl⟩
      rcases hx with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

lemma baseArc64OutList_mem {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (v : CircuitSite n C.numGates × Fin 2)
    (a : {a : BaseArc64 eBeta eHigh eu w A L hL hfit C //
      baseArc64Src (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C) a = v}) :
    a ∈ baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v := by
  rcases v with ⟨site, s⟩
  rcases a with ⟨a, ha⟩
  dsimp only [baseArc64OutList]
  fin_cases s <;> dsimp only
  · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
    cases a with
    | real e =>
      left; left
      have he : baseArcSrc hL hfit C e = site := congrArg Prod.fst ha
      exact ⟨⟨e, he⟩, baseArcOutList_mem hL hfit C site ⟨e, he⟩, rfl⟩
    | shadow e =>
      left; right
      have he : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = site :=
        congrArg Prod.fst ha
      exact ⟨⟨e, he⟩, baseArcInList_mem hL hfit C site ⟨e, he⟩, rfl⟩
    | mirrorOut e => simp [baseArc64Src] at ha
    | mirrorIn e => simp [baseArc64Src] at ha
    | bridge01 s0 r =>
      right
      obtain rfl : s0 = site := congrArg Prod.fst ha
      exact ⟨r, rfl⟩
    | bridge10 s0 r => simp [baseArc64Src] at ha
  · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
    cases a with
    | real e => simp [baseArc64Src] at ha
    | shadow e => simp [baseArc64Src] at ha
    | mirrorOut e =>
      left; left
      have he : baseArcSrc hL hfit C e = site := congrArg Prod.fst ha
      exact ⟨⟨e, he⟩, baseArcOutList_mem hL hfit C site ⟨e, he⟩, rfl⟩
    | mirrorIn e =>
      left; right
      have he : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = site :=
        congrArg Prod.fst ha
      exact ⟨⟨e, he⟩, baseArcInList_mem hL hfit C site ⟨e, he⟩, rfl⟩
    | bridge01 s0 r => simp [baseArc64Src] at ha
    | bridge10 s0 r =>
      right
      obtain rfl : s0 = site := congrArg Prod.fst ha
      exact ⟨r, rfl⟩

lemma baseArc64InList_mem {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (v : CircuitSite n C.numGates × Fin 2)
    (a : {a : BaseArc64 eBeta eHigh eu w A L hL hfit C //
      baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C) a = v}) :
    a ∈ baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v := by
  rcases v with ⟨site, s⟩
  rcases a with ⟨a, ha⟩
  dsimp only [baseArc64InList]
  fin_cases s <;> dsimp only
  · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
    cases a with
    | real e =>
      left; left
      have he : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = site :=
        congrArg Prod.fst ha
      exact ⟨⟨e, he⟩, baseArcInList_mem hL hfit C site ⟨e, he⟩, rfl⟩
    | shadow e =>
      left; right
      have he : baseArcSrc hL hfit C e = site := congrArg Prod.fst ha
      exact ⟨⟨e, he⟩, baseArcOutList_mem hL hfit C site ⟨e, he⟩, rfl⟩
    | mirrorOut e => simp [baseArc64Dst] at ha
    | mirrorIn e => simp [baseArc64Dst] at ha
    | bridge01 s0 r => simp [baseArc64Dst] at ha
    | bridge10 s0 r =>
      right
      obtain rfl : s0 = site := congrArg Prod.fst ha
      exact ⟨r, rfl⟩
  · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
    cases a with
    | real e => simp [baseArc64Dst] at ha
    | shadow e => simp [baseArc64Dst] at ha
    | mirrorOut e =>
      left; left
      have he : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = site :=
        congrArg Prod.fst ha
      exact ⟨⟨e, he⟩, baseArcInList_mem hL hfit C site ⟨e, he⟩, rfl⟩
    | mirrorIn e =>
      left; right
      have he : baseArcSrc hL hfit C e = site := congrArg Prod.fst ha
      exact ⟨⟨e, he⟩, baseArcOutList_mem hL hfit C site ⟨e, he⟩, rfl⟩
    | bridge01 s0 r =>
      right
      obtain rfl : s0 = site := congrArg Prod.fst ha
      exact ⟨r, rfl⟩
    | bridge10 s0 r => simp [baseArc64Dst] at ha

lemma baseArc64OutList_length {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (v : CircuitSite n C.numGates × Fin 2) :
    (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v).length = 64 := by
  rcases v with ⟨site, s⟩
  have hsum := baseArcOutIn_length_add (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
  have hdeg3 := baseArcSiteDeg_le_three (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
  fin_cases s <;> simp [baseArc64OutList] <;> omega

lemma baseArc64InList_length {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (v : CircuitSite n C.numGates × Fin 2) :
    (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v).length = 64 := by
  rcases v with ⟨site, s⟩
  have hsum := baseArcOutIn_length_add (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
  have hdeg3 := baseArcSiteDeg_le_three (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
  fin_cases s <;> simp [baseArc64InList] <;> omega

/-- Constructive outgoing slot numbering `{a : BaseArc64 // src a = v} ≃ Fin 64`. -/
def baseArc64OutNum {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (v : CircuitSite n C.numGates × Fin 2) :
    {a : BaseArc64 eBeta eHigh eu w A L hL hfit C //
      baseArc64Src (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C) a = v} ≃
      Fin 64 :=
  (listMemEquiv (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v)
    (baseArc64OutList_nodup hL hfit C v) (baseArc64OutList_mem hL hfit C v)).symm.trans
    (finCastEquiv (baseArc64OutList_length hL hfit C v))

/-- Constructive incoming slot numbering `{a : BaseArc64 // dst a = v} ≃ Fin 64`. -/
def baseArc64InNum {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (v : CircuitSite n C.numGates × Fin 2) :
    {a : BaseArc64 eBeta eHigh eu w A L hL hfit C //
      baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C) a = v} ≃
      Fin 64 :=
  (listMemEquiv (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v)
    (baseArc64InList_nodup hL hfit C v) (baseArc64InList_mem hL hfit C v)).symm.trans
    (finCastEquiv (baseArc64InList_length hL hfit C v))

/-- Constructive initial degree-64 `LaneBaseGraph` avoiding `Fintype.equivFin`. -/
def pairedInitGraphWith {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) : LaneBaseGraph :=
  LaneBaseGraph.ofArcsWith
    (baseArc64Src (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C))
    (baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C))
    64 eHigh
    (baseArc64Displ (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C))
    (baseArc64OutNum hL hfit C) (baseArc64InNum hL hfit C)
    (fun a => (baseArc64_hloop hL hfit C a).symm)

/-- Initial constructive `CanonCfg` over `pairedInitGraphWith`. -/
def pairedInitCanonCfgWith {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) : CanonCfg where
  G := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
  nX := (n + 3 * C.numGates + 2) * 2
  eX := baseXEquiv n C.numGates

/-- Arc bijection between `BaseArc64 × (Fin eHigh → ZMod 2)` and `pairedInitGraphWith.Arc`. -/
def pairedInitArcEquiv {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) :
    BaseArc64 eBeta eHigh eu w A L hL hfit C × (Fin eHigh → ZMod 2) ≃
      (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Arc :=
  ofArcsWithArcEquiv
    (baseArc64Src (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C))
    (baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C))
    64 eHigh
    (baseArc64Displ (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C))
    (baseArc64OutNum hL hfit C) (baseArc64InNum hL hfit C)
    (fun a => (baseArc64_hloop hL hfit C a).symm)

/-- Direct bijection between constructive `pairedInitGraphWith.Arc` and `pairedLaneBaseGraph.Arc`.
-/
noncomputable def pairedInitToFlatArc {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) :
    (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Arc ≃
      (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).Arc :=
  (pairedInitArcEquiv eBeta eHigh eu w A L hL hfit C).symm.trans
    (pairedArcEquiv eBeta eHigh eu w A L hL hfit C)

lemma pairedInitToFlatArc_arcSrc {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (a : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Arc) :
    (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcSrc
        (pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C a) =
      (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).arcSrc a := by
  let eW := pairedInitArcEquiv eBeta eHigh eu w A L hL hfit C
  obtain ⟨ag, rfl⟩ := eW.surjective a
  have h1 : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).arcSrc (eW ag) =
      (baseArc64Src ag.1, ag.2) := ofArcsWith_arcSrc _ _ _ _ _ _ _ _ ag.1 ag.2
  have h2 : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcSrc
      (pairedArcEquiv eBeta eHigh eu w A L hL hfit C ag) = (baseArc64Src ag.1, ag.2) := by
    dsimp only [pairedLaneBaseGraph, pairedArcEquiv]
    exact ofArcs_arcSrc _ _ _ _ _ _ _ _ ag.1 ag.2
  dsimp only [pairedInitToFlatArc, Equiv.trans_apply]
  change (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcSrc
    (pairedArcEquiv eBeta eHigh eu w A L hL hfit C (eW.symm (eW ag))) = _
  rw [eW.symm_apply_apply, h2, h1]

lemma pairedInitToFlatArc_arcDst {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (a : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Arc) :
    (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcDst
        (pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C a) =
      (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).arcDst a := by
  let eW := pairedInitArcEquiv eBeta eHigh eu w A L hL hfit C
  obtain ⟨ag, rfl⟩ := eW.surjective a
  have h1 : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).arcDst (eW ag) =
      (baseArc64Dst ag.1, ag.2 + baseArc64Displ ag.1) :=
    ofArcsWith_arcDst _ _ _ _ _ _ _ _ ag.1 ag.2
  have h2 : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcDst
      (pairedArcEquiv eBeta eHigh eu w A L hL hfit C ag) =
      (baseArc64Dst ag.1, ag.2 + baseArc64Displ ag.1) := by
    dsimp only [pairedLaneBaseGraph, pairedArcEquiv]
    exact ofArcs_arcDst _ _ _ _ _ _ _ _ ag.1 ag.2
  dsimp only [pairedInitToFlatArc, Equiv.trans_apply]
  change (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcDst
    (pairedArcEquiv eBeta eHigh eu w A L hL hfit C (eW.symm (eW ag))) = _
  rw [eW.symm_apply_apply, h2, h1]

/-- Outgoing slot permutation from `pairedInitGraphWith` to `pairedLaneBaseGraph` at `pos`. -/
noncomputable def pairedInitOutSlotPerm {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos) : Fin 64 ≃ Fin 64 where
  toFun h :=
    ((pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C)
      ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).outArc pos h)).1.2
  invFun h' :=
    ((pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C).symm
      ((pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).outArc pos h')).1.2
  left_inv h := by
    let G0 := pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let φ := pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C
    have hsrc : G0.arcSrc (φ (G0w.outArc pos h)) = pos :=
      (pairedInitToFlatArc_arcSrc eBeta eHigh eu w A L hL hfit C (G0w.outArc pos h)).trans
        (G0w.arcSrc_outArc pos h)
    have hout : G0.outArc pos (φ (G0w.outArc pos h)).1.2 = φ (G0w.outArc pos h) :=
      G0.outArc_eq_of_arcSrc hsrc
    change (φ.symm (G0.outArc pos (φ (G0w.outArc pos h)).1.2)).1.2 = h
    rw [hout, φ.symm_apply_apply]
    rfl
  right_inv h' := by
    let G0 := pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let φ := pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C
    have hsrc : G0w.arcSrc (φ.symm (G0.outArc pos h')) = pos := by
      have h1 := pairedInitToFlatArc_arcSrc eBeta eHigh eu w A L hL hfit C
        (φ.symm (G0.outArc pos h'))
      rw [φ.apply_symm_apply] at h1
      exact h1.symm.trans (G0.arcSrc_outArc pos h')
    have hout : G0w.outArc pos (φ.symm (G0.outArc pos h')).1.2 = φ.symm (G0.outArc pos h') :=
      G0w.outArc_eq_of_arcSrc hsrc
    change (φ (G0w.outArc pos (φ.symm (G0.outArc pos h')).1.2)).1.2 = h'
    rw [hout, φ.apply_symm_apply]
    rfl

/-- Incoming slot permutation from `pairedInitGraphWith` to `pairedLaneBaseGraph` at `pos`. -/
noncomputable def pairedInitInSlotPerm {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos) : Fin 64 ≃ Fin 64 where
  toFun h :=
    (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).inSlot
      ((pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C)
        ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).inArc pos h)).1
  invFun h' :=
    (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).inSlot
      ((pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C).symm
        ((pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).inArc pos h')).1
  left_inv h := by
    let G0 := pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let φ := pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C
    have hdst : G0.arcDst (φ (G0w.inArc pos h)) = pos :=
      (pairedInitToFlatArc_arcDst eBeta eHigh eu w A L hL hfit C (G0w.inArc pos h)).trans
        (G0w.arcDst_inArc pos h)
    have hin : G0.inArc pos (G0.inSlot (φ (G0w.inArc pos h)).1) = φ (G0w.inArc pos h) :=
      G0.inArc_eq_of_arcDst hdst
    change G0w.inSlot (φ.symm (G0.inArc pos (G0.inSlot (φ (G0w.inArc pos h)).1))).1 = h
    rw [hin, φ.symm_apply_apply]
    exact G0w.inSlot_inBase pos.1 h
  right_inv h' := by
    let G0 := pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let φ := pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C
    have hdst : G0w.arcDst (φ.symm (G0.inArc pos h')) = pos := by
      have h1 := pairedInitToFlatArc_arcDst eBeta eHigh eu w A L hL hfit C
        (φ.symm (G0.inArc pos h'))
      rw [φ.apply_symm_apply] at h1
      exact h1.symm.trans (G0.arcDst_inArc pos h')
    have hin : G0w.inArc pos (G0w.inSlot (φ.symm (G0.inArc pos h')).1) =
        φ.symm (G0.inArc pos h') := G0w.inArc_eq_of_arcDst hdst
    change G0.inSlot (φ (G0w.inArc pos (G0w.inSlot (φ.symm (G0.inArc pos h')).1))).1 = h'
    rw [hin, φ.apply_symm_apply]
    exact G0.inSlot_inBase pos.1 h'

lemma pairedInitOutSlotPerm_arc {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos) (h' : Fin 64) :
    pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C
        ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).outArc pos
          ((pairedInitOutSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm h')) =
      (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).outArc pos h' := by
  let G0 := pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C
  let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
  let φ := pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C
  change φ (G0w.outArc pos (φ.symm (G0.outArc pos h')).1.2) = G0.outArc pos h'
  have hsrc : G0w.arcSrc (φ.symm (G0.outArc pos h')) = pos := by
    have h1 := pairedInitToFlatArc_arcSrc eBeta eHigh eu w A L hL hfit C
      (φ.symm (G0.outArc pos h'))
    rw [φ.apply_symm_apply] at h1
    exact h1.symm.trans (G0.arcSrc_outArc pos h')
  rw [G0w.outArc_eq_of_arcSrc hsrc, φ.apply_symm_apply]

lemma pairedInitInSlotPerm_arc {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos) (h' : Fin 64) :
    pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C
        ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).inArc pos
          ((pairedInitInSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm h')) =
      (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).inArc pos h' := by
  let G0 := pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C
  let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
  let φ := pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C
  change φ (G0w.inArc pos (G0w.inSlot (φ.symm (G0.inArc pos h')).1)) = G0.inArc pos h'
  have hdst : G0w.arcDst (φ.symm (G0.inArc pos h')) = pos := by
    have h1 := pairedInitToFlatArc_arcDst eBeta eHigh eu w A L hL hfit C
      (φ.symm (G0.inArc pos h'))
    rw [φ.apply_symm_apply] at h1
    exact h1.symm.trans (G0.arcDst_inArc pos h')
  rw [G0w.inArc_eq_of_arcDst hdst, φ.apply_symm_apply]

/-- Initial widths on `pairedInitGraphWith`, matching `pairedInitWidths` via `pairedInitToFlatArc`.
-/
noncomputable def pairedInitWidthsWith {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (f : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Arc) : ℕ :=
  pairedInitWidths eBeta eHigh eu w A L hL hfit C
    (pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C f)

lemma pairedInitWidthsWith_le {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (f : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Arc) :
    pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C f ≤ 2 ^ eBeta :=
  pairedInitWidths_le eBeta eHigh eu w A L hL hfit C _

/-- Initial `LaneFactors` on `pairedInitGraphWith`. -/
noncomputable def pairedInitFactorsWith (M w eBeta eHigh eu A L : ℕ) (hL : 1 ≤ L)
    (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ) :
    LaneFactors (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C)
      (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C) :=
  let σOut := pairedInitOutSlotPerm eBeta eHigh eu w A L hL hfit C
  let σIn := pairedInitInSlotPerm eBeta eHigh eu w A L hL hfit C
  fun pos outL inL =>
    pairedInitFactors M w eBeta eHigh eu A L hL hRu hfit C Dc pos
      (fun h' => outL ((σOut pos).symm h') ∘
        Fin.cast (congrArg (pairedInitWidths eBeta eHigh eu w A L hL hfit C)
          (pairedInitOutSlotPerm_arc eBeta eHigh eu w A L hL hfit C pos h').symm))
      (fun h' => inL ((σIn pos).symm h') ∘
        Fin.cast (congrArg (pairedInitWidths eBeta eHigh eu w A L hL hfit C)
          (pairedInitInSlotPerm_arc eBeta eHigh eu w A L hL hfit C pos h').symm))

theorem pairedInitClosedValWith_eq (M w eBeta eHigh eu A L : ℕ) (hL : 1 ≤ L)
    (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ) :
    (⟨pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C,
        pairedInitFactorsWith M w eBeta eHigh eu A L hL hRu hfit C Dc⟩ :
      LaneState (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C)).closedValue =
    (⟨pairedInitWidths eBeta eHigh eu w A L hL hfit C,
        pairedInitFactors M w eBeta eHigh eu A L hL hRu hfit C Dc⟩ :
      LaneState (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C)).closedValue := by
  let G0 := pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C
  let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
  let b0 := pairedInitWidths eBeta eHigh eu w A L hL hfit C
  let b0w := pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
  let φ := pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C
  let eSum : ((f : G0w.Arc) → Fin (b0w f) → ZMod 2) ≃ ((f : G0.Arc) → Fin (b0 f) → ZMod 2) :=
    { toFun := fun x f => x (φ.symm f) ∘ Fin.cast (by
        dsimp only [b0w, b0, φ, pairedInitWidthsWith]; rw [Equiv.apply_symm_apply])
      invFun := fun y g => y (φ g)
      left_inv := fun x => by
        funext f i
        have hs : ∀ {a : G0w.Arc} (ha : a = f) (h1 : b0w f = b0w a),
            x a (Fin.cast h1 i) = x f i := fun ha _ => by subst ha; rfl
        exact hs (φ.symm_apply_apply f) _
      right_inv := fun y => by
        funext g i
        have hs : ∀ {a : G0.Arc} (ha : a = g) (h1 : b0 g = b0 a),
            y a (Fin.cast h1 i) = y g i := fun ha _ => by subst ha; rfl
        exact hs (φ.apply_symm_apply g) _ }
  refine Fintype.sum_equiv eSum _ _ fun x => ?_
  refine Fintype.prod_congr _ _ fun pos => ?_
  dsimp only [pairedInitFactorsWith]
  have hcast : ∀ {a₁ a₂ : G0w.Arc} (ha : a₁ = a₂) {k : ℕ} (i : Fin k)
      (h1 : k = b0w a₁) (h2 : k = b0w a₂),
      x a₁ (Fin.cast h1 i) = x a₂ (Fin.cast h2 i) := by
    intro a₁ a₂ ha k i h1 h2; subst ha; rfl
  congr 1
  · funext h' i
    have hinv : G0w.outArc pos
        ((pairedInitOutSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm h') =
        φ.symm (G0.outArc pos h') :=
      (φ.symm_apply_eq.mpr
        (pairedInitOutSlotPerm_arc eBeta eHigh eu w A L hL hfit C pos h').symm).symm
    exact hcast hinv i _ _
  · funext h' i
    have hinv : G0w.inArc pos
        ((pairedInitInSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm h') =
        φ.symm (G0.inArc pos h') :=
      (φ.symm_apply_eq.mpr
        (pairedInitInSlotPerm_arc eBeta eHigh eu w A L hL hfit C pos h').symm).symm
    exact hcast hinv i _ _

theorem pairedInitClosedValWith_eq_Zeval (M w eBeta eHigh eu A L : ℕ)
    (hw : 0 < w) (hL : 1 ≤ L)
    (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L) (h4w : 4 * w ≤ M / 2)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ) :
    (⟨pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C,
        pairedInitFactorsWith M w eBeta eHigh eu A L hL hRu hfit C Dc⟩ :
      LaneState (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C)).closedValue =
    ∑ x : PairedTraceVars w (2 ^ (eBeta + eHigh)) (2 ^ eu) L,
      ∏ i : Fin (2 ^ (eBeta + eHigh)),
        if C.eval (pairedInput M w (2 ^ (eBeta + eHigh)) A (2 ^ eu) L Dc x i)
        then (1 : ZMod 2) else 0 :=
  (pairedInitClosedValWith_eq M w eBeta eHigh eu A L hL hRu hfit C Dc).trans
    (pairedInitClosedVal_eq_Zeval M w eBeta eHigh eu A L hw hL hRu h4w hfit C Dc)

/-- Pull back any `SlotOffsets` on `pairedInitGraphWith` onto `pairedLaneBaseGraph`. -/
noncomputable def pullSlotOffsetsOf {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (pos : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).Pos)
    (offW : SlotOffsets (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C)
      (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C) pos) :
    SlotOffsets (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C)
      (pairedInitWidths eBeta eHigh eu w A L hL hfit C) pos :=
  let G0 := pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C
  let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
  let b0 := pairedInitWidths eBeta eHigh eu w A L hL hfit C
  let b0w := pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
  let σOut := pairedInitOutSlotPerm eBeta eHigh eu w A L hL hfit C pos
  let σIn := pairedInitInSlotPerm eBeta eHigh eu w A L hL hfit C pos
  { nIn := offW.nIn
    outOff := fun h' => offW.outOff (σOut.symm h')
    inOff := fun h' => offW.inOff (σIn.symm h')
    out_le := fun h' => by
      have hw : b0 (G0.outArc pos h') = b0w (G0w.outArc pos (σOut.symm h')) := by
        dsimp only [b0w, pairedInitWidthsWith]
        exact congrArg b0 (pairedInitOutSlotPerm_arc eBeta eHigh eu w A L hL hfit C pos h').symm
      exact (Nat.add_le_add_left hw.le _).trans (offW.out_le (σOut.symm h'))
    in_le := fun h' => by
      have hw : b0 (G0.inArc pos h') = b0w (G0w.inArc pos (σIn.symm h')) := by
        dsimp only [b0w, pairedInitWidthsWith]
        exact congrArg b0 (pairedInitInSlotPerm_arc eBeta eHigh eu w A L hL hfit C pos h').symm
      exact (Nat.add_le_add_left hw.le _).trans (offW.in_le (σIn.symm h')) }

/-- Pull back constructive `canonSlotOffsets G0w b0w pos` onto `pairedLaneBaseGraph`. -/
noncomputable def pullSlotOffsets {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (pos : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).Pos) :
    SlotOffsets (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C)
      (pairedInitWidths eBeta eHigh eu w A L hL hfit C) pos :=
  pullSlotOffsetsOf eBeta eHigh eu w A L hL hfit C pos
    (canonSlotOffsets (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C)
      (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C) pos)

/-- Map `PairedCircuitEdge` onto real arcs of `pairedInitGraphWith`. -/
noncomputable def realArcOfEdgeWith {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (e : PairedCircuitEdge n C.numGates eHigh eu w L C) :
    (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Arc :=
  (pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C).symm
    (realArcOfEdge eBeta eHigh eu w A L hL hfit C e)

/-- Initial `SymbolicTermProg` at `pos` on `pairedInitGraphWith` with library `lib`. -/
noncomputable def pairedInitProgAtWith (M w eBeta eHigh eu A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ) (lib : List TermCircuit)
    (pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos) : SymbolicTermProg :=
  let p0 := pairedInitProgAt M w eBeta eHigh eu A L hL hfit C Dc pos
    (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)
  ⟨p0.numIn, p0.numHid, lib, [], p0.ops⟩

private lemma symProg_parity_liftLib (p0 : SymbolicTermProg) (lib : List TermCircuit)
    (hwf0 : p0.WellFormed) (hlib : p0.lib = initLib) (htrie : p0.trie = [])
    (hLibPref : ∀ i < initLib.length, lib[i]? = initLib[i]?)
    (xIn : Fin p0.numIn → Bool) :
    (⟨p0.numIn, p0.numHid, lib, [], p0.ops⟩ : SymbolicTermProg).parity xIn = p0.parity xIn := by
  have hfold_congr : ∀ (ops : List SymOp) (f g : SymOp → Bool) (acc : Bool),
      (∀ op ∈ ops, f op = g op) →
      ops.foldl (fun a op => a && f op) acc = ops.foldl (fun a op => a && g op) acc := by
    intro ops f g acc hfg
    induction ops generalizing acc with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.foldl_cons, hfg hd List.mem_cons_self]
      exact ih _ fun op hop => hfg op (List.mem_cons_of_mem _ hop)
  unfold SymbolicTermProg.parity
  refine Finset.sum_congr rfl fun zHid _ => ?_
  have hev : (⟨p0.numIn, p0.numHid, lib, [], p0.ops⟩ : SymbolicTermProg).eval xIn zHid =
      p0.eval xIn zHid := by
    dsimp only [SymbolicTermProg.eval]
    refine hfold_congr p0.ops _ _ true fun op hop => ?_
    have hs := shiftSymOp_eval 0 0 lib hwf0 htrie
      (fun i hi => by
        rw [Nat.zero_add]
        have hf : ∀ (l : List TermCircuit) (hl : l = initLib) (hi' : i < l.length),
            lib[i]? = some (l[i]'hi') := by
          rintro _ rfl hi'; rw [hLibPref i hi', List.getElem?_eq_getElem hi']
        exact hf p0.lib hlib hi) hop
      (List.ofFn xIn ++ List.ofFn zHid) (List.ofFn xIn ++ List.ofFn zHid)
      (by simp) (fun _ _ => by simp)
    rw [shiftSymOp_zero] at hs
    exact hs
  rw [hev]

private lemma symProg_wf_liftLib (p0 : SymbolicTermProg) (lib : List TermCircuit)
    (hwf0 : p0.WellFormed) (hlib : p0.lib = initLib) (htrie : p0.trie = [])
    (hLibPref : ∀ i < initLib.length, lib[i]? = initLib[i]?)
    (hLibOK : LibTrieOK lib []) :
    (⟨p0.numIn, p0.numHid, lib, [], p0.ops⟩ : SymbolicTermProg).WellFormed := by
  refine ⟨hLibOK.1, hLibOK.2, fun op hop => ?_⟩
  have hop' := shiftSymOp_wf 0 0 p0.numIn p0.numHid lib hwf0 htrie
    (fun i hi => by
      rw [Nat.zero_add]
      have hf : ∀ (l : List TermCircuit) (hl : l = initLib) (hi' : i < l.length),
          lib[i]? = some (l[i]'hi') := by
        rintro _ rfl hi'; rw [hLibPref i hi', List.getElem?_eq_getElem hi']
      exact hf p0.lib hlib hi)
    (by rw [Nat.zero_add]) hop
  rw [shiftSymOp_zero] at hop'
  exact hop'

private lemma symProg_parity_liftLib_of_and (p0 : SymbolicTermProg) (lib : List TermCircuit)
    {nIn : ℕ} (hnum : p0.numIn = nIn) (xIn : Fin nIn → Bool) {rhs : ZMod 2}
    (hwf0 : p0.WellFormed) (hlib : p0.lib = initLib) (htrie : p0.trie = [])
    (hLibPref : ∀ i < initLib.length, lib[i]? = initLib[i]?)
    (hand : p0.parityAnd (fun j => xIn (Fin.cast hnum j)) = rhs) :
    (⟨p0.numIn, p0.numHid, lib, [], p0.ops⟩ : SymbolicTermProg).parity
      (xIn ∘ Fin.cast hnum) = rhs :=
  (symProg_parity_liftLib p0 lib hwf0 hlib htrie hLibPref (xIn ∘ Fin.cast hnum)).trans
    ((SymbolicTermProg.parity_eq_parityAnd p0 (xIn ∘ Fin.cast hnum)).trans hand)

lemma pairedInitProgAtWith_numIn (M w eBeta eHigh eu A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ) (lib : List TermCircuit)
    (pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos) :
    (pairedInitProgAtWith M w eBeta eHigh eu A L hL hfit C Dc lib pos).numIn =
      (laneCanonSlots (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C)
        (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C)).nBits pos :=
  (pairedInitProgAt_fields M w eBeta eHigh eu A L hL hfit C Dc pos
    (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)).2.2

lemma pairedInitProgAtWith_wf (M w eBeta eHigh eu A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ) (lib : List TermCircuit)
    (hLibPref : ∀ i < initLib.length, lib[i]? = initLib[i]?)
    (hLibOK : LibTrieOK lib [])
    (pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos) :
    (pairedInitProgAtWith M w eBeta eHigh eu A L hL hfit C Dc lib pos).WellFormed := by
  have hf := pairedInitProgAt_fields M w eBeta eHigh eu A L hL hfit C Dc pos
    (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)
  have hw0 := (pairedInitProgAt_wf_ok M w eBeta eHigh eu A L hL hfit C Dc pos
    (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)).1
  exact symProg_wf_liftLib _ lib hw0 hf.1 hf.2.1 hLibPref hLibOK

private lemma apply_canonSlotOffsets_enc {G : LaneBaseGraph} {b : G.Arc → ℕ}
    (F : LaneFactors G b) (pos : G.Pos)
    (x : (laneShape G b).OutLab pos) (y : (laneShape G b).InLab pos)
    (lhs : (Fin (canonSlotOffsets G b pos).nIn → Bool) → ZMod 2)
    (h : ∀ (outL0 : (h : Fin G.d) → Fin (b (G.outArc pos h)) → ZMod 2)
        (inL0 : (h : Fin G.d) → Fin (b (G.inArc pos h)) → ZMod 2)
        (xIn : Fin (canonSlotOffsets G b pos).nIn → Bool),
        (∀ h (i : Fin (b (G.outArc pos h))),
          xIn ⟨(canonSlotOffsets G b pos).outOff h + i.val,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _)
              ((canonSlotOffsets G b pos).out_le h)⟩ = zmod2EquivBool (outL0 h i)) →
        (∀ h (i : Fin (b (G.inArc pos h))),
          xIn ⟨(canonSlotOffsets G b pos).inOff h + i.val,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _)
              ((canonSlotOffsets G b pos).in_le h)⟩ = zmod2EquivBool (inL0 h i)) →
        lhs xIn = F pos outL0 inL0) :
    lhs ((laneCanonSlots G b).enc pos (x, y)) = laneToFG F pos x y :=
  let henc := canonSlotOffsets_enc_eq G b pos x y
  h (fun h => x (G.outSlotEquiv pos h)) (fun h => y (G.inSlotEquiv pos h))
    ((laneCanonSlots G b).enc pos (x, y)) henc.1 henc.2

private lemma pairedInitProgAtWith_parity_eq_and (M w eBeta eHigh eu A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ) (lib : List TermCircuit)
    (hLibPref : ∀ i < initLib.length, lib[i]? = initLib[i]?)
    (pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos)
    (xIn : Fin (canonSlotOffsets (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C)
      (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C) pos).nIn → Bool) :
    (pairedInitProgAtWith M w eBeta eHigh eu A L hL hfit C Dc lib pos).parity
        (xIn ∘ Fin.cast (pairedInitProgAtWith_numIn M w eBeta eHigh eu A L hL hfit C Dc lib pos)) =
      (pairedInitProgAt M w eBeta eHigh eu A L hL hfit C Dc pos
          (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)).parityAnd
        (fun j => xIn (Fin.cast (pairedInitProgAt_fields
          M w eBeta eHigh eu A L hL hfit C Dc pos
          (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)).2.2 j)) :=
  let hf := pairedInitProgAt_fields M w eBeta eHigh eu A L hL hfit C Dc pos
    (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)
  let hwf0 := (pairedInitProgAt_wf_ok M w eBeta eHigh eu A L hL hfit C Dc pos
    (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)).1
  symProg_parity_liftLib_of_and
    (pairedInitProgAt M w eBeta eHigh eu A L hL hfit C Dc pos
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos))
    lib hf.2.2 xIn hwf0 hf.1 hf.2.1 hLibPref rfl

private lemma pairedInit_pull_out_bit {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos)
    (offW : SlotOffsets (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C)
      (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C) pos)
    (outL0 : (h : Fin 64) →
      Fin (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
        ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).outArc pos h)) → ZMod 2)
    (xIn : Fin offW.nIn → Bool)
    (hOut0 : ∀ (h : Fin 64) (i : Fin (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
        ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).outArc pos h))),
      xIn ⟨offW.outOff h + i.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (offW.out_le h)⟩ =
        zmod2EquivBool (outL0 h i))
    (h' : Fin 64)
    (l : Fin (pairedInitWidths eBeta eHigh eu w A L hL hfit C
      ((pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).outArc pos h'))) :
    xIn ⟨(pullSlotOffsetsOf eBeta eHigh eu w A L hL hfit C pos offW).outOff h' + l.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left l.isLt _)
        ((pullSlotOffsetsOf eBeta eHigh eu w A L hL hfit C pos offW).out_le h')⟩ =
      zmod2EquivBool
        ((outL0 ((pairedInitOutSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm h') ∘
          Fin.cast (congrArg (pairedInitWidths eBeta eHigh eu w A L hL hfit C)
            (pairedInitOutSlotPerm_arc eBeta eHigh eu w A L hL hfit C pos h').symm)) l) :=
  hOut0 ((pairedInitOutSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm h')
    (Fin.cast (congrArg (pairedInitWidths eBeta eHigh eu w A L hL hfit C)
      (pairedInitOutSlotPerm_arc eBeta eHigh eu w A L hL hfit C pos h').symm) l)

private lemma pairedInit_pull_in_bit {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos)
    (offW : SlotOffsets (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C)
      (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C) pos)
    (inL0 : (h : Fin 64) →
      Fin (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
        ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).inArc pos h)) → ZMod 2)
    (xIn : Fin offW.nIn → Bool)
    (hIn0 : ∀ (h : Fin 64) (i : Fin (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
        ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).inArc pos h))),
      xIn ⟨offW.inOff h + i.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (offW.in_le h)⟩ =
        zmod2EquivBool (inL0 h i))
    (h' : Fin 64)
    (l : Fin (pairedInitWidths eBeta eHigh eu w A L hL hfit C
      ((pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).inArc pos h'))) :
    xIn ⟨(pullSlotOffsetsOf eBeta eHigh eu w A L hL hfit C pos offW).inOff h' + l.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left l.isLt _)
        ((pullSlotOffsetsOf eBeta eHigh eu w A L hL hfit C pos offW).in_le h')⟩ =
      zmod2EquivBool
        ((inL0 ((pairedInitInSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm h') ∘
          Fin.cast (congrArg (pairedInitWidths eBeta eHigh eu w A L hL hfit C)
            (pairedInitInSlotPerm_arc eBeta eHigh eu w A L hL hfit C pos h').symm)) l) :=
  hIn0 ((pairedInitInSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm h')
    (Fin.cast (congrArg (pairedInitWidths eBeta eHigh eu w A L hL hfit C)
      (pairedInitInSlotPerm_arc eBeta eHigh eu w A L hL hfit C pos h').symm) l)

private lemma pairedInit_pull_parity (M w eBeta eHigh eu A L : ℕ) (hL : 1 ≤ L)
    (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos)
    (offW : SlotOffsets (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C)
      (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C) pos)
    (outL0 : (h : Fin 64) →
      Fin (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
        ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).outArc pos h)) → ZMod 2)
    (inL0 : (h : Fin 64) →
      Fin (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
        ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).inArc pos h)) → ZMod 2)
    (xIn : Fin offW.nIn → Bool)
    (hOut0 : ∀ (h : Fin 64) (i : Fin (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
        ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).outArc pos h))),
      xIn ⟨offW.outOff h + i.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (offW.out_le h)⟩ =
        zmod2EquivBool (outL0 h i))
    (hIn0 : ∀ (h : Fin 64) (i : Fin (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
        ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).inArc pos h))),
      xIn ⟨offW.inOff h + i.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (offW.in_le h)⟩ =
        zmod2EquivBool (inL0 h i)) :
    (pairedInitProgAt M w eBeta eHigh eu A L hL hfit C Dc pos
        (pullSlotOffsetsOf eBeta eHigh eu w A L hL hfit C pos offW)).parityAnd
      (fun j => xIn (Fin.cast (pairedInitProgAt_fields
        M w eBeta eHigh eu A L hL hfit C Dc pos
        (pullSlotOffsetsOf eBeta eHigh eu w A L hL hfit C pos offW)).2.2 j)) =
      pairedInitFactorsWith M w eBeta eHigh eu A L hL hRu hfit C Dc pos outL0 inL0 :=
  pairedInitProgAt_parity M w eBeta eHigh eu A L hL hRu hfit C Dc pos
    (pullSlotOffsetsOf eBeta eHigh eu w A L hL hfit C pos offW)
    (fun h' => outL0 ((pairedInitOutSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm h') ∘
      Fin.cast (congrArg (pairedInitWidths eBeta eHigh eu w A L hL hfit C)
        (pairedInitOutSlotPerm_arc eBeta eHigh eu w A L hL hfit C pos h').symm))
    (fun h' => inL0 ((pairedInitInSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm h') ∘
      Fin.cast (congrArg (pairedInitWidths eBeta eHigh eu w A L hL hfit C)
        (pairedInitInSlotPerm_arc eBeta eHigh eu w A L hL hfit C pos h').symm))
    xIn
    (pairedInit_pull_out_bit eBeta eHigh eu w A L hL hfit C pos offW outL0 xIn hOut0)
    (pairedInit_pull_in_bit eBeta eHigh eu w A L hL hfit C pos offW inL0 xIn hIn0)

lemma pairedInitProgAtWith_parity (M w eBeta eHigh eu A L : ℕ) (hL : 1 ≤ L)
    (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ) (lib : List TermCircuit)
    (hLibPref : ∀ i < initLib.length, lib[i]? = initLib[i]?)
    (pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos)
    (x : (laneShape (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C)
      (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C)).OutLab pos)
    (y : (laneShape (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C)
      (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C)).InLab pos) :
    (pairedInitProgAtWith M w eBeta eHigh eu A L hL hfit C Dc lib pos).parity
        ((laneCanonSlots (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C)
          (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C)).enc pos (x, y) ∘
          Fin.cast (pairedInitProgAtWith_numIn M w eBeta eHigh eu A L hL hfit C Dc lib pos)) =
      laneToFG (pairedInitFactorsWith M w eBeta eHigh eu A L hL hRu hfit C Dc) pos x y :=
  apply_canonSlotOffsets_enc
    (pairedInitFactorsWith M w eBeta eHigh eu A L hL hRu hfit C Dc) pos x y
    (fun xIn => (pairedInitProgAtWith M w eBeta eHigh eu A L hL hfit C Dc lib pos).parity
      (xIn ∘ Fin.cast (pairedInitProgAtWith_numIn M w eBeta eHigh eu A L hL hfit C Dc lib pos)))
    (fun outL0 inL0 xIn hOut0 hIn0 =>
      (pairedInitProgAtWith_parity_eq_and M w eBeta eHigh eu A L hL hfit C Dc lib hLibPref
        pos xIn).trans
      (pairedInit_pull_parity M w eBeta eHigh eu A L hL hRu hfit C Dc pos
        (canonSlotOffsets (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C)
          (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C) pos)
        outL0 inL0 xIn hOut0 hIn0))

/-- Initial `CanonSymFactors` over `pairedInitGraphWith` and any `lib` extending `initLib`. -/
noncomputable def pairedInitCanonSymFactorsWith (M w eBeta eHigh eu A L : ℕ) (hL : 1 ≤ L)
    (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (lib : List TermCircuit)
    (hLibPref : ∀ i < initLib.length, lib[i]? = initLib[i]?)
    (hLibOK : LibTrieOK lib []) :
    CanonSymFactors
      (laneCanonSlots (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C)
        (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C))
      (laneToFG (pairedInitFactorsWith M w eBeta eHigh eu A L hL hRu hfit C Dc)) lib where
  p := pairedInitProgAtWith M w eBeta eHigh eu A L hL hfit C Dc lib
  lib_eq _ := rfl
  trie_eq _ := rfl
  wf := pairedInitProgAtWith_wf M w eBeta eHigh eu A L hL hfit C Dc lib hLibPref hLibOK
  isAnd pos op hop :=
    ((pairedInitProgAt_wf_ok M w eBeta eHigh eu A L hL hfit C Dc pos
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)).2.1 op hop).1
  numIn := pairedInitProgAtWith_numIn M w eBeta eHigh eu A L hL hfit C Dc lib
  parity := pairedInitProgAtWith_parity M w eBeta eHigh eu A L hL hRu hfit C Dc lib hLibPref

lemma pairedInitCanonSymFactorsWith_bounds (M w eBeta eHigh eu A L : ℕ)
    (hw : 0 < w) (hL : 1 ≤ L)
    (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (lib : List TermCircuit)
    (hLibPref : ∀ i < initLib.length, lib[i]? = initLib[i]?)
    (hLibOK : LibTrieOK lib []) :
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let Cinit := pairedInitCanonSymFactorsWith M w eBeta eHigh eu A L hL hRu hfit C Dc
      lib hLibPref hLibOK
    (∑ pos : G0w.Pos, (Cinit.p pos).ops.length ≤
      (Finset.univ.filter fun a : Fin (2 ^ (eBeta + eHigh) * A) => Dc a ≠ 0).card *
        w * 2 ^ eBeta + eBeta * 2 ^ eBeta * 2 ^ eHigh + G0w.numPos * (2 * eBeta + 2)) ∧
    (∀ pos op, op ∈ (Cinit.p pos).ops → op.argsLen ≤ 3) ∧
    (∀ pos, (Cinit.p pos).numIn + (Cinit.p pos).numHid ≤ 384 * 2 ^ eBeta + eBeta * 2 ^ eBeta) ∧
    (∀ pos, (Cinit.p pos).maxCount ≤ 2 ^ eBeta) := by
  intro G0w Cinit
  have hsum := pairedInitProgAt_ops_length_sum_le M w eBeta eHigh eu A L hL hw hfit C Dc
    (fun pos => pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)
  have hpos_eq : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).numPos = G0w.numPos := by
    unfold LaneBaseGraph.numPos; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hpos_eq]
    have heq : (∑ pos : G0w.Pos, (Cinit.p pos).ops.length) =
        ∑ pos : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).Pos,
          (pairedInitProgAt M w eBeta eHigh eu A L hL hfit C Dc pos
            (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)).ops.length :=
      Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl
    exact heq.le.trans hsum
  · intro pos op hop
    exact (pairedInitProgAt_wf_ok M w eBeta eHigh eu A L hL hfit C Dc pos _).2.2.1 op hop
  · intro pos
    have hnIn := (pairedInitProgAt_fields M w eBeta eHigh eu A L hL hfit C Dc pos
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)).2.2
    have hnb := laneCanonSlots_nBits_le G0w (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C)
      pos
    have hm : maxWidth (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C) ≤ 2 ^ eBeta :=
      Finset.sup_le fun f _ => pairedInitWidthsWith_le eBeta eHigh eu w A L hL hfit C f
    have hhid := (pairedInitProgAt_wf_ok M w eBeta eHigh eu A L hL hfit C Dc pos
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)).2.2.2.1
    dsimp only [Cinit, pairedInitCanonSymFactorsWith, pairedInitProgAtWith]
    have h1 : (pairedInitProgAt M w eBeta eHigh eu A L hL hfit C Dc pos
        (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)).numIn ≤
        384 * 2 ^ eBeta := by
      rw [hnIn]
      calc (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos).nIn
          = (laneCanonSlots G0w (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C)).nBits pos :=
            rfl
        _ ≤ 2 * 64 * maxWidth (pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C) := hnb
        _ ≤ 2 * 64 * 2 ^ eBeta := Nat.mul_le_mul_left _ hm
        _ ≤ 384 * 2 ^ eBeta := by omega
    omega
  · intro pos
    exact (pairedInitProgAt_wf_ok M w eBeta eHigh eu A L hL hfit C Dc pos _).2.2.2.2.1

private lemma list_getElem_append3_val {α β : Type*} (f : α → β)
    (l₁ l₂ l₃ L : List α) (hL : L = l₁ ++ l₂ ++ l₃)
    (k : ℕ) (hk : k < L.length) (v₁ v₂ : β)
    (h1 : ∀ x ∈ l₁, f x = v₁) (h2 : ∀ x ∈ l₂, f x = v₂) (h3 : ∀ x ∈ l₃, f x = v₂) :
    f (L[k]'hk) = if k < l₁.length then v₁ else v₂ := by
  subst hL
  by_cases hk1 : k < l₁.length
  · rw [if_pos hk1, List.getElem_append_left (by rw [List.length_append]; omega),
      List.getElem_append_left hk1]
    exact h1 _ (List.getElem_mem hk1)
  · rw [if_neg hk1]
    by_cases hk2 : k < l₁.length + l₂.length
    · rw [List.getElem_append_left (by rw [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      exact h2 _ (List.getElem_mem _)
    · rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      exact h3 _ (List.getElem_mem _)

lemma pairedInitWidthsWith_out_val {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (site : CircuitSite n C.numGates) (side : Fin 2) (g : Fin eHigh → ZMod 2) (h : Fin 64) :
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let b0w := pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
    let dOut := (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length
    b0w (G0w.outArc ((site, side), g) h) =
      if side = 0 ∧ h.val < dOut then 2 ^ eBeta else 0 := by
  intro G0w b0w dOut
  have hsymm : ((pairedArcEquiv eBeta eHigh eu w A L hL hfit C).symm
      (pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C
        (G0w.outArc ((site, side), g) h))).1 =
      ((baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (site, side))[h.val]'(by rw [baseArc64OutList_length]; exact h.isLt)).1 := by
    dsimp only [pairedInitToFlatArc, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    rfl
  dsimp only [b0w, pairedInitWidthsWith, pairedInitWidths]
  rw [hsymm]
  let f : BaseArc64 eBeta eHigh eu w A L hL hfit C → ℕ :=
    fun a => match a with | .real _ => 2 ^ eBeta | _ => 0
  fin_cases side
  · have hv := list_getElem_append3_val (fun x => f x.1) _ _ _
      (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)) rfl
      h.val (by rw [baseArc64OutList_length]; exact h.isLt) (2 ^ eBeta) 0
      (by rintro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl)
      (by rintro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl)
      (by rintro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl)
    rw [List.length_map] at hv
    exact hv.trans (by simp [dOut])
  · have hv := list_getElem_append3_val (fun x => f x.1) _ _ _
      (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)) rfl
      h.val (by rw [baseArc64OutList_length]; exact h.isLt) 0 0
      (by rintro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl)
      (by rintro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl)
      (by rintro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl)
    exact hv.trans (by simp)

lemma pairedInitWidthsWith_in_val {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (site : CircuitSite n C.numGates) (side : Fin 2) (g : Fin eHigh → ZMod 2) (h : Fin 64) :
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let b0w := pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
    let dIn := (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length
    b0w (G0w.inArc ((site, side), g) h) =
      if side = 0 ∧ h.val < dIn then 2 ^ eBeta else 0 := by
  intro G0w b0w dIn
  have hsymm : ((pairedArcEquiv eBeta eHigh eu w A L hL hfit C).symm
      (pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C
        (G0w.inArc ((site, side), g) h))).1 =
      ((baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (site, side))[h.val]'(by rw [baseArc64InList_length]; exact h.isLt)).1 := by
    dsimp only [pairedInitToFlatArc, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    change (arcSlotEquiv _ (baseArc64OutNum hL hfit C)).symm (G0w.inBase (site, side) h) = _
    have hib := ofArcsWith_inBase
      (baseArc64Src (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C))
      (baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C))
      64 eHigh
      (baseArc64Displ (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C))
      (baseArc64OutNum hL hfit C) (baseArc64InNum hL hfit C)
      (fun a => (baseArc64_hloop hL hfit C a).symm)
      (site, side) h
    change G0w.inBase (site, side) h = _ at hib
    rw [hib, Equiv.symm_apply_apply]
    rfl
  dsimp only [b0w, pairedInitWidthsWith, pairedInitWidths]
  rw [hsymm]
  let f : BaseArc64 eBeta eHigh eu w A L hL hfit C → ℕ :=
    fun a => match a with | .real _ => 2 ^ eBeta | _ => 0
  fin_cases side
  · have hv := list_getElem_append3_val (fun x => f x.1) _ _ _
      (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)) rfl
      h.val (by rw [baseArc64InList_length]; exact h.isLt) (2 ^ eBeta) 0
      (by rintro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl)
      (by rintro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl)
      (by rintro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl)
    rw [List.length_map] at hv
    exact hv.trans (by simp [dIn])
  · have hv := list_getElem_append3_val (fun x => f x.1) _ _ _
      (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)) rfl
      h.val (by rw [baseArc64InList_length]; exact h.isLt) 0 0
      (by rintro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl)
      (by rintro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl)
      (by rintro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl)
    exact hv.trans (by simp)

private lemma card_fin64_filter_lt {m : ℕ} (hm : m ≤ 64) :
    (Finset.univ.filter (fun j : Fin 64 => j.val < m)).card = m := by
  have hbij : Finset.univ.filter (fun j : Fin 64 => j.val < m) =
      (Finset.range m).attach.map ⟨fun k => ⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) hm⟩,
        fun a b hab => Subtype.ext (congrArg Fin.val hab)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hj => ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨k, hk, he⟩ => by rw [← he]; exact hk⟩
  rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]

lemma laneCanonSlots_outOff_real {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (site : CircuitSite n C.numGates) (g : Fin eHigh → ZMod 2) (h : Fin 64)
    (hlt : h.val < (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length) :
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let b0w := pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
    (laneCanonSlots G0w b0w).outOff ((site, 0), g) h = h.val * 2 ^ eBeta := by
  intro G0w b0w
  change finPrefixOff (fun i' : Fin 64 => b0w (G0w.outArc ((site, 0), g) i')) ⟨h.val, h.isLt⟩ =
    h.val * 2 ^ eBeta
  rw [finPrefixOff_eq_sum_lt, ← Finset.sum_filter]
  have hsum : ∀ i' ∈ Finset.univ.filter (fun j : Fin 64 => j.val < h.val),
      b0w (G0w.outArc ((site, 0), g) i') = 2 ^ eBeta := by
    intro i' hi'
    have hii : i'.val < h.val := (Finset.mem_filter.mp hi').2
    exact (pairedInitWidthsWith_out_val hL hfit C site 0 g i').trans
      (if_pos ⟨rfl, lt_trans hii hlt⟩)
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul,
    card_fin64_filter_lt (le_of_lt h.isLt)]

lemma laneCanonSlots_outTotal_zero {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (site : CircuitSite n C.numGates) (g : Fin eHigh → ZMod 2) :
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let b0w := pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
    (laneCanonSlots G0w b0w).outTotal ((site, 0), g) =
      (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length * 2 ^ eBeta := by
  intro G0w b0w
  let dOut := (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length
  have hd3 : dOut ≤ 64 := by
    have := baseArcOutIn_length_add (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
    have := baseArcSiteDeg_le_three (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
    omega
  change ∑ i' : Fin 64, b0w (G0w.outArc ((site, 0), g) i') = dOut * 2 ^ eBeta
  have hcongr : ∀ i' ∈ (Finset.univ : Finset (Fin 64)),
      b0w (G0w.outArc ((site, 0), g) i') = if i'.val < dOut then 2 ^ eBeta else 0 := fun i' _ => by
    simpa [dOut] using pairedInitWidthsWith_out_val hL hfit C site 0 g i'
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    card_fin64_filter_lt hd3]

lemma laneCanonSlots_inOff_real {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (site : CircuitSite n C.numGates) (g : Fin eHigh → ZMod 2) (h : Fin 64)
    (hlt : h.val < (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length) :
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let b0w := pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
    let dOut := (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length
    (laneCanonSlots G0w b0w).inOff ((site, 0), g) h = (dOut + h.val) * 2 ^ eBeta := by
  intro G0w b0w dOut
  change (laneCanonSlots G0w b0w).outTotal ((site, 0), g) +
      finPrefixOff (fun i' : Fin 64 => b0w (G0w.inArc ((site, 0), g) i')) ⟨h.val, h.isLt⟩ =
    (dOut + h.val) * 2 ^ eBeta
  rw [show (laneCanonSlots G0w b0w).outTotal ((site, 0), g) = dOut * 2 ^ eBeta from
      laneCanonSlots_outTotal_zero hL hfit C site g,
    finPrefixOff_eq_sum_lt, ← Finset.sum_filter]
  have hsum : ∀ i' ∈ Finset.univ.filter (fun j : Fin 64 => j.val < h.val),
      b0w (G0w.inArc ((site, 0), g) i') = 2 ^ eBeta := by
    intro i' hi'
    have hii : i'.val < h.val := (Finset.mem_filter.mp hi').2
    exact (pairedInitWidthsWith_in_val hL hfit C site 0 g i').trans
      (if_pos ⟨rfl, lt_trans hii hlt⟩)
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul,
    card_fin64_filter_lt (le_of_lt h.isLt), Nat.add_mul]

lemma laneCanonSlots_nBits_zero {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (site : CircuitSite n C.numGates) (g : Fin eHigh → ZMod 2) :
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let b0w := pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
    let dOut := (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length
    let dIn := (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length
    (laneCanonSlots G0w b0w).nBits ((site, 0), g) = (dOut + dIn) * 2 ^ eBeta := by
  intro G0w b0w dOut dIn
  have hd3 : dIn ≤ 64 := by
    have := baseArcOutIn_length_add (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
    have := baseArcSiteDeg_le_three (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
    omega
  change (laneCanonSlots G0w b0w).outTotal ((site, 0), g) +
      ∑ i' : Fin 64, b0w (G0w.inArc ((site, 0), g) i') = (dOut + dIn) * 2 ^ eBeta
  have hcongr : ∀ i' ∈ (Finset.univ : Finset (Fin 64)),
      b0w (G0w.inArc ((site, 0), g) i') = if i'.val < dIn then 2 ^ eBeta else 0 := fun i' _ => by
    simpa [dIn] using pairedInitWidthsWith_in_val hL hfit C site 0 g i'
  rw [show (laneCanonSlots G0w b0w).outTotal ((site, 0), g) = dOut * 2 ^ eBeta from
      laneCanonSlots_outTotal_zero hL hfit C site g,
    Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    card_fin64_filter_lt hd3, Nat.add_mul]

lemma laneCanonSlots_nBits_one {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (site : CircuitSite n C.numGates) (g : Fin eHigh → ZMod 2) :
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let b0w := pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
    (laneCanonSlots G0w b0w).nBits ((site, 1), g) = 0 := by
  intro G0w b0w
  change (∑ i' : Fin 64, b0w (G0w.outArc ((site, 1), g) i')) +
      ∑ i' : Fin 64, b0w (G0w.inArc ((site, 1), g) i') = 0
  have h1 : ∀ i' : Fin 64, b0w (G0w.outArc ((site, 1), g) i') = 0 := fun i' =>
    (pairedInitWidthsWith_out_val hL hfit C site 1 g i').trans
      (if_neg (by intro ⟨h, _⟩; exact absurd h (by decide)))
  have h2 : ∀ i' : Fin 64, b0w (G0w.inArc ((site, 1), g) i') = 0 := fun i' =>
    (pairedInitWidthsWith_in_val hL hfit C site 1 g i').trans
      (if_neg (by intro ⟨h, _⟩; exact absurd h (by decide)))
  simp [h1, h2]

end ConstructiveInitGraph

end MemStmtDiag

end Superlinear.CompressionBridge
