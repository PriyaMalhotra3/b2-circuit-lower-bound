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

public import Superlinear.CompressionBridge.CompressionDiagRaiseParams
public import Superlinear.CompressionBridge.CompressionDiagRefine
public import Superlinear.CompressionBridge.CompressionDiagStepHelpers

/-!
# Compression-to-Diag RAM (Random Access Memory) Driver for `canonRaise`

Composes `hFG_fromSymGraph`, `hBuildRaiseRefineParams`, `hBuildRefine`,
`hBuildRaiseToLaneParams`, and `hBuildToLane` into `hRunCanonRaise m n hpLo`,
executing `canonRaiseCompile` (`canonRaiseSymStep.compile`) on a `SymGraphMem`
configuration at `libEq = 2`.

Note on step 6 (`dvWorkD`): `evalMemStmt_hBuildRefine` exports `300 ≤ wm' dvCurOpsPtr`
rather than `hpLo ≤ wm' dvCurOpsPtr`. Step 6 therefore loads `min hpLo 300` (which equals
`300` whenever `300 ≤ hpLo`, while keeping `maxConst < Bnd` from `8 ≤ Bnd`, `n < Bnd`, and
`hpLo < Bnd`), runs `hBuildToLane` with lower bound `300`, and restores `hpLo ≤ wm' dvCurGraph`
in the final `SymGraphMem` using `hBuildRaiseToLaneParams`'s `wm' dvCurGraph = hp4 ≥ hpLo`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ### Program, clobbers, heap size, and cost -/

/-- RAM (Random Access Memory) driver executing `canonRaiseCompile` from degree `2 ^ m` to
degree `2 ^ n` with `SymGraphMem` lower bound `hpLo`. -/
def hRunCanonRaise (m n hpLo : ℕ) : MemStmt :=
  mSeqList [
    hFG_fromSymGraph,
    hBuildRaiseRefineParams m n,
    hAssign dvWorkD (eC hpLo),
    hBuildRefine,
    hBuildRaiseToLaneParams m n,
    hAssign dvWorkD (eC (min hpLo 300)),
    hBuildToLane ]

/-- Register slots in `[32, 294)` that `hRunCanonRaise` may modify. -/
def runCanonRaiseClobs : List ℕ :=
  fgFromSymGraphClobs ++ raiseRefineParamsClobs ++ [dvWorkD] ++ buildRefineClobs ++
    raiseToLaneParamsClobs ++ buildToLaneClobs

/-- Upper bound on heap words allocated by `hRunCanonRaise m n hpLo`. -/
def runCanonRaiseHeapSz (numPos sumOps maxArgs m n : ℕ) : ℕ :=
  let nA := numPos * 2 ^ m
  let nA' := numPos * 2 ^ n
  let a1 := max maxArgs 2
  12 + 50 * numPos + 9 * nA + 47 * nA' + (7 + 2 * a1) * (2 * sumOps + 6 * nA')

/-- Upper bound on `evalMemStmt` fuel consumed by `hRunCanonRaise m n hpLo`. -/
def runCanonRaiseCost (numPos sumOps maxArgs m n w : ℕ) : ℕ :=
  let nA' := numPos * 2 ^ n
  100 +
    fgFromSymGraphCost numPos numPos (2 ^ m) w +
    raiseRefineParamsCost numPos n w +
    buildRefineCost numPos nA' (2 ^ m) (2 ^ (n - m)) (2 ^ n) (sumOps + 2 * nA') maxArgs w +
    raiseToLaneParamsCost numPos n w +
    buildToLaneCost nA' numPos numPos (2 ^ n) (2 ^ n) (sumOps + 4 * nA') (max maxArgs 2) w

/-! ### Syntactic and instruction-count properties -/

lemma hRunCanonRaise_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (m n hpLo : ℕ) : (hRunCanonRaise m n hpLo).AllSlotsLt (2 ^ w) := by
  have hwd : dvWorkD < 2 ^ w := Nat.lt_of_lt_of_le (by decide : dvWorkD < 294) h294
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hFG_fromSymGraph_allSlotsLt w h32 (by omega)
  · exact hBuildRaiseRefineParams_allSlotsLt w h32 h294 m n
  · exact hAssign_allSlotsLt w dvWorkD (eC hpLo) hwd h32 (by simp [HExpr.depth]) trivial
  · exact hBuildRefine_allSlotsLt w h32 h294
  · exact hBuildRaiseToLaneParams_allSlotsLt w h32 h294 m n
  · exact hAssign_allSlotsLt w dvWorkD (eC (min hpLo 300)) hwd h32
      (by simp [HExpr.depth]) trivial
  · exact hBuildToLane_allSlotsLt w h32 h294

lemma hRunCanonRaise_maxConst {Bnd : ℕ} (m n hpLo : ℕ) (h8 : 8 ≤ Bnd) (hn : n < Bnd)
    (hhpLo : hpLo < Bnd) : (hRunCanonRaise m n hpLo).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hFG_fromSymGraph_maxConst (by omega)
  · exact hBuildRaiseRefineParams_maxConst m n h8 hn
  · rw [hAssign_maxConst]; exact hhpLo
  · exact hBuildRefine_maxConst h8
  · exact hBuildRaiseToLaneParams_maxConst m n h8 hn
  · rw [hAssign_maxConst]; exact Nat.lt_of_le_of_lt (Nat.min_le_left hpLo 300) hhpLo
  · exact hBuildToLane_maxConst h8

lemma hRunCanonRaise_noStoreOut (m n hpLo : ℕ) :
    (hRunCanonRaise m n hpLo).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hFG_fromSymGraph_noStoreOut
  · exact hBuildRaiseRefineParams_noStoreOut m n
  · exact hAssign_noStoreOut _ _
  · exact hBuildRefine_noStoreOut
  · exact hBuildRaiseToLaneParams_noStoreOut m n
  · exact hAssign_noStoreOut _ _
  · exact hBuildToLane_noStoreOut

private lemma rd_compileMemStmt_instrCount_w (w₁ w₂ : ℕ) (ms : MemStmt) :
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

private lemma rd_mSeqList_instrCount (w : ℕ) :
    ∀ ss : List MemStmt,
      (compileMemStmt w (mSeqList ss)).instrCount =
        (ss.map fun s => (compileMemStmt w s).instrCount).sum
  | [] => rfl
  | [s] => by simp [mSeqList]
  | s :: t :: rest => by
    have ih := rd_mSeqList_instrCount w (t :: rest)
    change (compileMemStmt w s).instrCount +
      (compileMemStmt w (mSeqList (t :: rest))).instrCount = _
    rw [ih]
    simp

private lemma rd_hAssign_const_instrCount (w d v₁ v₂ : ℕ) :
    (compileMemStmt w (hAssign d (eC v₁))).instrCount =
      (compileMemStmt w (hAssign d (eC v₂))).instrCount := rfl

private lemma rd_hRunCanonRaise_eq (m n hpLo : ℕ) :
    hRunCanonRaise m n hpLo =
      mSeqList [hFG_fromSymGraph, hBuildRaiseRefineParams m n, hAssign dvWorkD (eC hpLo),
        hBuildRefine, hBuildRaiseToLaneParams m n, hAssign dvWorkD (eC (min hpLo 300)),
        hBuildToLane] := rfl

private lemma rd_mSeq7_instrCount (w : ℕ) (s1 s2 s4 s5 s7 : MemStmt) (d a1 a2 b1 b2 : ℕ) :
    (compileMemStmt w (mSeqList [s1, s2, hAssign d (eC a1), s4, s5, hAssign d (eC b1),
        s7])).instrCount =
      (compileMemStmt 0 (mSeqList [s1, s2, hAssign d (eC a2), s4, s5, hAssign d (eC b2),
        s7])).instrCount := by
  rw [rd_compileMemStmt_instrCount_w w 0, rd_mSeqList_instrCount, rd_mSeqList_instrCount]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [rd_hAssign_const_instrCount 0 d a1 a2, rd_hAssign_const_instrCount 0 d b1 b2]

lemma hRunCanonRaise_instrCount (w m n hpLo : ℕ) :
    (compileMemStmt w (hRunCanonRaise m n hpLo)).instrCount =
      (compileMemStmt 0 (hRunCanonRaise m n 0)).instrCount :=
  ((congrArg (fun s => (compileMemStmt w s).instrCount) (rd_hRunCanonRaise_eq m n hpLo)).trans
    (rd_mSeq7_instrCount w hFG_fromSymGraph (hBuildRaiseRefineParams m n) hBuildRefine
      (hBuildRaiseToLaneParams m n) hBuildToLane dvWorkD hpLo 0 (min hpLo 300) (min 0 300))).trans
    (congrArg (fun s => (compileMemStmt 0 s).instrCount) (rd_hRunCanonRaise_eq m n 0).symm)

/-! ### Clobber-list safety and framing micro-lemmas -/

private def rdClobOkB (x : ℕ) : Bool :=
  decide (32 ≤ x) && decide (x < 294) &&
  !((decide (32 ≤ x) && decide (x ≤ 48)) || (decide (50 ≤ x) && decide (x ≤ 53)) ||
    (decide (63 ≤ x) && decide (x ≤ 75)) || decide (x = 164) ||
    (decide (200 ≤ x) && decide (x ≤ 211)) || decide (x = 218) || decide (x = 219) ||
    decide (x = 265) || decide (x = 276))

private lemma rd_clobs_all_ok : runCanonRaiseClobs.all rdClobOkB = true := by
  dsimp only [runCanonRaiseClobs, buildRefineClobs, buildToLaneClobs]
  simp only [List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide

lemma runCanonRaiseClobs_ok :
    ∀ x ∈ runCanonRaiseClobs,
      32 ≤ x ∧ x < 294 ∧
      ¬ (32 ≤ x ∧ x ≤ 48) ∧ ¬ (50 ≤ x ∧ x ≤ 53) ∧ ¬ (63 ≤ x ∧ x ≤ 75) ∧
      x ≠ 164 ∧ ¬ (200 ≤ x ∧ x ≤ 211) ∧ x ≠ 218 ∧ x ≠ 219 ∧ x ≠ 265 ∧ x ≠ 276 := by
  intro x hx
  have h := List.all_eq_true.mp rd_clobs_all_ok x hx
  simp only [rdClobOkB, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at h
  omega

private def rdStage1Clobs : List ℕ :=
  fgFromSymGraphClobs ++ raiseRefineParamsClobs ++ [dvWorkD] ++ buildRefineClobs

private def rdStage2Clobs : List ℕ :=
  raiseToLaneParamsClobs ++ [dvWorkD] ++ buildToLaneClobs

private def rdAllLt300B (l : List ℕ) : Bool := l.all fun z => decide (z < 300)
private def rdNotInB (s : ℕ) (l : List ℕ) : Bool := l.all fun z => decide (s ≠ z)

private lemma rd_notMem_300 {l : List ℕ} {x : ℕ} (hl : rdAllLt300B l = true)
    (hx : 300 ≤ x) : x ∉ l := fun hm =>
  Nat.not_lt_of_ge hx (of_decide_eq_true (List.all_eq_true.mp hl x hm))

private lemma rd_notIn_ok {s : ℕ} {l : List ℕ} (h : rdNotInB s l = true) : s ∉ l :=
  fun hm => of_decide_eq_true (List.all_eq_true.mp h s hm) rfl

private lemma rd_fg_lt300 : rdAllLt300B fgFromSymGraphClobs = true := by decide
private lemma rd_rr_lt300 : rdAllLt300B raiseRefineParamsClobs = true := by decide
private lemma rd_rf_lt300 : rdAllLt300B buildRefineClobs = true := by decide
private lemma rd_rtl_lt300 : rdAllLt300B raiseToLaneParamsClobs = true := by decide

private lemma rd_fg_keep_geom :
    dvCurNX ∉ fgFromSymGraphClobs ∧ dvCurD ∉ fgFromSymGraphClobs ∧
    dvCurL ∉ fgFromSymGraphClobs ∧ dvCurNumPos ∉ fgFromSymGraphClobs ∧
    dvCurGraph ∉ fgFromSymGraphClobs ∧ dvCurWidths ∉ fgFromSymGraphClobs ∧
    dvCurOpsPtr ∉ fgFromSymGraphClobs :=
  ⟨rd_notIn_ok (by decide), rd_notIn_ok (by decide), rd_notIn_ok (by decide),
    rd_notIn_ok (by decide), rd_notIn_ok (by decide), rd_notIn_ok (by decide),
    rd_notIn_ok (by decide)⟩

private lemma rd_rr_keep :
    dvCurNX ∉ raiseRefineParamsClobs ∧ dvCurD ∉ raiseRefineParamsClobs ∧
    dvCurL ∉ raiseRefineParamsClobs ∧ dvCurNumPos ∉ raiseRefineParamsClobs ∧
    dvCurGraph ∉ raiseRefineParamsClobs ∧ dvCurWidths ∉ raiseRefineParamsClobs ∧
    dvCurFg ∉ raiseRefineParamsClobs ∧ dvCurOpsPtr ∉ raiseRefineParamsClobs :=
  ⟨rd_notIn_ok (by decide), rd_notIn_ok (by decide), rd_notIn_ok (by decide),
    rd_notIn_ok (by decide), rd_notIn_ok (by decide), rd_notIn_ok (by decide),
    rd_notIn_ok (by decide), rd_notIn_ok (by decide)⟩

private lemma rd_rf_keep_geom :
    dvCurNX ∉ buildRefineClobs ∧ dvCurD ∉ buildRefineClobs ∧
    dvCurL ∉ buildRefineClobs ∧ dvCurNumPos ∉ buildRefineClobs ∧
    dvCurGraph ∉ buildRefineClobs ∧ dvCurWidths ∉ buildRefineClobs :=
  ⟨rd_notIn_ok (by decide), rd_notIn_ok (by decide), rd_notIn_ok (by decide),
    rd_notIn_ok (by decide), rd_notIn_ok (by decide), rd_notIn_ok (by decide)⟩

private lemma rd_rtl_keep :
    dvCurFg ∉ raiseToLaneParamsClobs ∧ dvCurOpsPtr ∉ raiseToLaneParamsClobs :=
  ⟨rd_notIn_ok (by decide), rd_notIn_ok (by decide)⟩

private lemma rd_btl_keep_graph : dvCurGraph ∉ buildToLaneClobs :=
  rd_notIn_ok (by decide)

private lemma rd_notMem_s1 {x : ℕ} (h : x ∉ rdStage1Clobs) :
    x ∉ fgFromSymGraphClobs ∧ x ∉ raiseRefineParamsClobs ∧ x ≠ dvWorkD ∧
      x ∉ buildRefineClobs := by
  simp only [rdStage1Clobs, List.mem_append, List.mem_singleton, not_or] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private lemma rd_notMem_s2 {x : ℕ} (h : x ∉ rdStage2Clobs) :
    x ∉ raiseToLaneParamsClobs ∧ x ≠ dvWorkD ∧ x ∉ buildToLaneClobs := by
  simp only [rdStage2Clobs, List.mem_append, List.mem_singleton, not_or] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma rd_notMem_all {x : ℕ} (h : x ∉ runCanonRaiseClobs) :
    x ∉ rdStage1Clobs ∧ x ∉ rdStage2Clobs := by
  simp only [runCanonRaiseClobs, rdStage1Clobs, rdStage2Clobs, List.mem_append,
    List.mem_singleton, not_or] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, ⟨⟨h.1.2, h.1.1.1.2⟩, h.2⟩⟩

private lemma rd_ge32 {x : ℕ} (h : 300 ≤ x) : 32 ≤ x := Nat.le_trans (by decide) h
private lemma rd_ne_wd {x : ℕ} (h : 300 ≤ x) : x ≠ dvWorkD := by
  have : dvWorkD < 300 := by decide
  omega
private lemma rd_lt300 {s hp : ℕ} (hs : s < 300) (hhp : 300 ≤ hp) : s < hp :=
  Nat.lt_of_lt_of_le hs hhp
private lemma rd_rg_widen {x a b c d : ℕ} (h : x < a ∨ d ≤ x) (h1 : a ≤ b) (h2 : c ≤ d) :
    x < b ∨ c ≤ x :=
  h.elim (fun hl => Or.inl (Nat.lt_of_lt_of_le hl h1))
    (fun hr => Or.inr (Nat.le_trans h2 hr))

private lemma rd_rem_use {base c rest r : ℕ} (h : base + (c + rest) ≤ r) : c ≤ r := by omega
private lemma rd_rem_adv {base c rest r r' : ℕ} (h : base + (c + rest) ≤ r)
    (hs : r - c ≤ r') : base + rest ≤ r' := by omega
private lemma rd_rem_use1 {base c r : ℕ} (h : base + c ≤ r) : c ≤ r := by omega
private lemma rd_rem_adv1 {base c r r' : ℕ} (h : base + c ≤ r)
    (hs : r - c ≤ r') : base ≤ r' := by omega
private lemma rd_rem_init {tot r : ℕ} (h : tot ≤ r) : (r - tot) + tot ≤ r := by omega
private lemma rd_rem_mono {c1 c2 r r' : ℕ} (hc : c1 ≤ c2) (hs : r - c1 ≤ r') :
    r - c2 ≤ r' := by omega

private lemma rd_half_of_two_mul {w x : ℕ} (hw : 1 ≤ w) (h : 2 * x < 2 ^ w) :
    x < 2 ^ (w - 1) := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hw, pow_succ']
  omega

private lemma rd_lt_pow_of_half {w x : ℕ} (hw : 1 ≤ w) (h : x < 2 ^ (w - 1)) :
    x < 2 ^ w := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hw, pow_succ']
  omega

private lemma rd_two_lt_half {w : ℕ} (hw : 9 ≤ w) : 2 < 2 ^ (w - 1) := by
  have h : 2 ^ 8 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h8 : 2 < 2 ^ 8 := by decide
  exact Nat.lt_of_lt_of_le h8 h

private lemma rd_assign_wd {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {wm om : ℕ → ℕ} {rem val : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hval : val < 2 ^ w) (hrem : 42 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dvWorkD (eC val)) wm om rem = some (wm', om, rem') ∧
      rem - 42 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dvWorkD = val ∧
      (∀ a, 32 ≤ a → a ≠ dvWorkD → wm' a = wm a) :=
  hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
    (by simp [HExpr.depth]) trivial hwm trivial (evalHExpr_const hval) hrem

private lemma rd_geom_frame_clobs {wm wm' : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {hpLo hp0 hpA hpB : ℕ} {cl : List ℕ}
    (hS : RaiseGeomMem wm cf b hpLo hp0) (h300 : 300 ≤ hpLo) (h0A : hp0 ≤ hpA)
    (hLo0 : hpLo ≤ hp0) (hlt : rdAllLt300B cl = true)
    (hk : dvCurNX ∉ cl ∧ dvCurD ∉ cl ∧ dvCurL ∉ cl ∧ dvCurNumPos ∉ cl ∧
      dvCurGraph ∉ cl ∧ dvCurWidths ∉ cl)
    (hfr : ∀ x, 32 ≤ x → x ∉ cl → (x < hpA ∨ hpB ≤ x) → wm' x = wm x) :
    RaiseGeomMem wm' cf b hpLo hp0 := by
  have hA300 : 300 ≤ hpA := Nat.le_trans h300 (Nat.le_trans hLo0 h0A)
  refine raiseGeomMem_frame hS
    ⟨hfr _ (by decide) hk.1 (Or.inl (rd_lt300 (by decide) hA300)),
      hfr _ (by decide) hk.2.1 (Or.inl (rd_lt300 (by decide) hA300)),
      hfr _ (by decide) hk.2.2.1 (Or.inl (rd_lt300 (by decide) hA300)),
      hfr _ (by decide) hk.2.2.2.1 (Or.inl (rd_lt300 (by decide) hA300)),
      hfr _ (by decide) hk.2.2.2.2.1 (Or.inl (rd_lt300 (by decide) hA300)),
      hfr _ (by decide) hk.2.2.2.2.2 (Or.inl (rd_lt300 (by decide) hA300))⟩
    fun x hlo hhi =>
      have hx3 : 300 ≤ x := Nat.le_trans h300 hlo
      hfr x (rd_ge32 hx3) (rd_notMem_300 hlt hx3) (Or.inl (Nat.lt_of_lt_of_le hhi h0A))

private lemma rd_geom_frame_wd {wm wm' : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {hpLo hp0 : ℕ} (hS : RaiseGeomMem wm cf b hpLo hp0) (h300 : 300 ≤ hpLo)
    (hfr : ∀ a, 32 ≤ a → a ≠ dvWorkD → wm' a = wm a) :
    RaiseGeomMem wm' cf b hpLo hp0 :=
  raiseGeomMem_frame hS
    ⟨hfr _ (by decide) (by decide), hfr _ (by decide) (by decide),
      hfr _ (by decide) (by decide), hfr _ (by decide) (by decide),
      hfr _ (by decide) (by decide), hfr _ (by decide) (by decide)⟩
    fun x hlo _ =>
      have hx3 : 300 ≤ x := Nat.le_trans h300 hlo
      hfr x (rd_ge32 hx3) (rd_ne_wd hx3)

/-! ### Explicit linear heap and cost bounds and monotonicity -/

private def rdRefHeapSz (numPos sumOps maxArgs n : ℕ) : ℕ :=
  let nA' := numPos * 2 ^ n
  4 + 24 * numPos + 17 * nA' + (7 + 2 * max maxArgs 2) * (sumOps + 2 * nA')

private def rdTLHeapSz (numPos sumOps maxArgs n : ℕ) : ℕ :=
  let nA' := numPos * 2 ^ n
  4 + 20 * numPos + 15 * nA' + (7 + 2 * max maxArgs 2) * (sumOps + 4 * nA')

private def rdStage1HeapSz (numPos sumOps maxArgs m n : ℕ) : ℕ :=
  fgFromSymGraphHeapSz numPos (2 ^ m) + raiseRefineParamsHeapSz numPos m n +
    rdRefHeapSz numPos sumOps maxArgs n

private def rdStage2HeapSz (numPos sumOps maxArgs n : ℕ) : ℕ :=
  raiseToLaneParamsHeapSz numPos numPos n + rdTLHeapSz numPos sumOps maxArgs n

private lemma rd_heap_split (numPos sumOps maxArgs m n : ℕ) :
    rdStage1HeapSz numPos sumOps maxArgs m n + rdStage2HeapSz numPos sumOps maxArgs n =
      runCanonRaiseHeapSz numPos sumOps maxArgs m n := by
  dsimp only [rdStage1HeapSz, rdStage2HeapSz, fgFromSymGraphHeapSz, raiseRefineParamsHeapSz,
    rdRefHeapSz, raiseToLaneParamsHeapSz, rdTLHeapSz, runCanonRaiseHeapSz]
  ring

private lemma rd_heap_halves {w hp0 numPos sumOps maxArgs m n : ℕ} (hw : 1 ≤ w)
    (hEnd : hp0 + runCanonRaiseHeapSz numPos sumOps maxArgs m n < 2 ^ w) :
    numPos < 2 ^ (w - 1) ∧ numPos * 2 ^ m < 2 ^ (w - 1) ∧ numPos * 2 ^ n < 2 ^ (w - 1) := by
  dsimp only [runCanonRaiseHeapSz] at hEnd
  exact ⟨rd_half_of_two_mul hw (by omega), rd_half_of_two_mul hw (by omega),
    rd_half_of_two_mul hw (by omega)⟩

private lemma rd_rtl_heap_mono {nX numPos n : ℕ} (h : nX ≤ numPos) :
    raiseToLaneParamsHeapSz nX numPos n ≤ raiseToLaneParamsHeapSz numPos numPos n := by
  dsimp only [raiseToLaneParamsHeapSz]
  have h1 : 6 * (nX * 2 ^ n) ≤ 6 * (numPos * 2 ^ n) :=
    Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right (2 ^ n) h)
  omega

private lemma rd_fg_cost_mono {nX1 nX2 numPos d w : ℕ} (h : nX1 ≤ nX2) :
    fgFromSymGraphCost nX1 numPos d w ≤ fgFromSymGraphCost nX2 numPos d w := by
  dsimp only [fgFromSymGraphCost]
  have h1 : nX1 * 500 ≤ nX2 * 500 := Nat.mul_le_mul_right 500 h
  omega

private lemma rd_exec_cost_mono {numW sumCh s1 s2 maxArgs w : ℕ} {e : HExpr} (h : s1 ≤ s2) :
    execFlatStepCost numW sumCh s1 maxArgs w e ≤ execFlatStepCost numW sumCh s2 maxArgs w e := by
  dsimp only [execFlatStepCost]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

private lemma rd_ref_cost_mono {numV numA' mo mf mn s1 s2 maxArgs w : ℕ} (h : s1 ≤ s2) :
    buildRefineCost numV numA' mo mf mn s1 maxArgs w ≤
      buildRefineCost numV numA' mo mf mn s2 maxArgs w := by
  dsimp only [buildRefineCost, allocAndExecFlatStepCost]
  exact Nat.add_le_add_left (Nat.add_le_add_left (rd_exec_cost_mono h) _) _

private lemma rd_btl_cost_mono {numA nX1 nX2 numPos d mo s1 s2 maxArgs w : ℕ}
    (hnX : nX1 ≤ nX2) (hs : s1 ≤ s2) :
    buildToLaneCost numA nX1 numPos d mo s1 maxArgs w ≤
      buildToLaneCost numA nX2 numPos d mo s2 maxArgs w := by
  dsimp only [buildToLaneCost, runUnitArcStepAndExecCost, runExecFlatStepCost]
  have h1 := rd_fg_cost_mono (numPos := numPos) (d := d) (w := w) hnX
  have h2 := rd_exec_cost_mono (numW := numPos) (sumCh := numPos) (maxArgs := maxArgs)
    (w := w) (e := eC 2) hs
  omega

private def rdStage1Cost (numPos sumOps maxArgs m n w : ℕ) : ℕ :=
  fgFromSymGraphCost numPos numPos (2 ^ m) w +
    (raiseRefineParamsCost numPos n w +
      (42 + buildRefineCost numPos (numPos * 2 ^ n) (2 ^ m) (2 ^ (n - m)) (2 ^ n)
        (sumOps + 2 * (numPos * 2 ^ n)) maxArgs w))

private def rdStage2Cost (numPos sumOps maxArgs n w : ℕ) : ℕ :=
  raiseToLaneParamsCost numPos n w +
    (42 + buildToLaneCost (numPos * 2 ^ n) numPos numPos (2 ^ n) (2 ^ n)
      (sumOps + 4 * (numPos * 2 ^ n)) (max maxArgs 2) w)

private lemma rd_cost_split (numPos sumOps maxArgs m n w : ℕ) :
    rdStage1Cost numPos sumOps maxArgs m n w + rdStage2Cost numPos sumOps maxArgs n w ≤
      runCanonRaiseCost numPos sumOps maxArgs m n w := by
  dsimp only [rdStage1Cost, rdStage2Cost, runCanonRaiseCost]
  omega

/-- Closed-form `O((numPos + sumOps + 1) * (maxArgs + 1) * 2 ^ n)` bound on
`runCanonRaiseHeapSz` (independent of `maxW` and `B0`). -/
lemma runCanonRaiseHeapSz_le (numPos sumOps maxArgs m n : ℕ) (hmn : m ≤ n) :
    runCanonRaiseHeapSz numPos sumOps maxArgs m n ≤
      200 * (numPos + sumOps + 1) * (maxArgs + 1) * 2 ^ n := by
  set D := 2 ^ n
  have hD1 : 1 ≤ D := Nat.one_le_two_pow
  have hDm : 2 ^ m ≤ D := Nat.pow_le_pow_right (by decide) hmn
  have hnA : numPos * 2 ^ m ≤ numPos * D := Nat.mul_le_mul_left numPos hDm
  have hnpD : numPos ≤ numPos * D := Nat.le_mul_of_pos_right numPos hD1
  have hsoD : sumOps ≤ sumOps * D := Nat.le_mul_of_pos_right sumOps hD1
  have ha1 : 7 + 2 * max maxArgs 2 ≤ 11 * (maxArgs + 1) := by omega
  have h1 : 12 + 50 * numPos + 9 * (numPos * 2 ^ m) + 47 * (numPos * D) ≤
      106 * (numPos + sumOps + 1) * D := by
    have hD12 : 12 ≤ 12 * D := Nat.le_mul_of_pos_right 12 hD1
    nlinarith
  have h1' : 106 * (numPos + sumOps + 1) * D ≤
      106 * (numPos + sumOps + 1) * (maxArgs + 1) * D := by
    have : 106 * (numPos + sumOps + 1) ≤ 106 * (numPos + sumOps + 1) * (maxArgs + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact Nat.mul_le_mul_right D this
  have h2a : 2 * sumOps + 6 * (numPos * D) ≤ 6 * (numPos + sumOps + 1) * D := by nlinarith
  have h2 : (7 + 2 * max maxArgs 2) * (2 * sumOps + 6 * (numPos * D)) ≤
      66 * (numPos + sumOps + 1) * (maxArgs + 1) * D :=
    (Nat.mul_le_mul ha1 h2a).trans (le_of_eq (by ring))
  dsimp only [runCanonRaiseHeapSz]
  calc 12 + 50 * numPos + 9 * (numPos * 2 ^ m) + 47 * (numPos * D) +
        (7 + 2 * max maxArgs 2) * (2 * sumOps + 6 * (numPos * D))
      ≤ 106 * (numPos + sumOps + 1) * (maxArgs + 1) * D +
          66 * (numPos + sumOps + 1) * (maxArgs + 1) * D := Nat.add_le_add (h1.trans h1') h2
    _ = 172 * ((numPos + sumOps + 1) * (maxArgs + 1) * D) := by ring
    _ ≤ 200 * ((numPos + sumOps + 1) * (maxArgs + 1) * D) :=
        Nat.mul_le_mul_right _ (by decide)
    _ = 200 * (numPos + sumOps + 1) * (maxArgs + 1) * D := by ring

private lemma rd_fg_cost_le (np d D w : ℕ) (hD : 1 ≤ D) (hd : d ≤ D) :
    fgFromSymGraphCost np np d w ≤ 8200 * (np + 1) * D * (w + 1) := by
  dsimp only [fgFromSymGraphCost, fgFromSymGraphStepOutCost, fgFromSymGraphStepInCost]
  have hs : 460 * w + 2700 + (350 * w + 2000) + 400 ≤ 5100 * (w + 1) := by omega
  have hds : d * (460 * w + 2700 + (350 * w + 2000) + 400) ≤ D * (5100 * (w + 1)) :=
    Nat.mul_le_mul hd hs
  have hv : 280 * w + 2600 + d * (460 * w + 2700 + (350 * w + 2000) + 400) ≤
      7700 * D * (w + 1) := by nlinarith
  have hnp : np * (280 * w + 2600 + d * (460 * w + 2700 + (350 * w + 2000) + 400)) ≤
      np * (7700 * D * (w + 1)) := Nat.mul_le_mul_left np hv
  have hDw : w + 1 ≤ D * (w + 1) := Nat.le_mul_of_pos_left _ hD
  nlinarith

private lemma rd_exec_cost_le (np sops ma A1 w : ℕ) (hma : ma ≤ 2 * A1) (hA : 1 ≤ A1) :
    execFlatStepCost np np sops ma w (eC 2) ≤
      7500 * (np + 1) * (w + 1) + 7700 * sops * A1 * (w + 1) := by
  dsimp only [execFlatStepCost, cloneOpStepCost, flatCopyStepCost, emitEqBlockOpCost, hExprCost]
  have hcl : ma * (140 * w + 1000) ≤ 2 * A1 * (1000 * (w + 1)) :=
    Nat.mul_le_mul hma (by omega)
  have hAw : w + 1 ≤ A1 * (w + 1) := Nat.le_mul_of_pos_left _ hA
  have hop : 200 * w + 2800 + ma * (140 * w + 1000) + (1900 + 18 + 66 * w + 750) + 200 ≤
      7700 * A1 * (w + 1) := by nlinarith
  have hs : sops * (200 * w + 2800 + ma * (140 * w + 1000) +
      (1900 + 18 + 66 * w + 750) + 200) ≤ sops * (7700 * A1 * (w + 1)) :=
    Nat.mul_le_mul_left sops hop
  nlinarith

private lemma rd_lift_PDW {c np so ma D w : ℕ} :
    c * (np + 1) * D * (w + 1) ≤ c * ((np + so + 1) * (ma + 1) * D * (w + 1)) := by
  have h1 : np + 1 ≤ (np + so + 1) * (ma + 1) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  calc c * (np + 1) * D * (w + 1) = c * ((np + 1) * D * (w + 1)) := by ring
    _ ≤ c * ((np + so + 1) * (ma + 1) * D * (w + 1)) :=
      Nat.mul_le_mul_left c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1))

private lemma rd_ref_cost_le (np so ma m n w : ℕ) (hmn : m ≤ n) :
    buildRefineCost np (np * 2 ^ n) (2 ^ m) (2 ^ (n - m)) (2 ^ n)
        (so + 2 * (np * 2 ^ n)) ma w ≤
      47000 * ((np + so + 1) * (ma + 1) * 2 ^ n * (w + 1)) := by
  set D := 2 ^ n; set P := np + so + 1; set A1 := ma + 1; set W := w + 1
  have hD : 1 ≤ D := Nat.one_le_two_pow
  have hDm : 2 ^ m ≤ D := Nat.pow_le_pow_right (by decide) hmn
  have hmr : 2 ^ m * 2 ^ (n - m) = D := by
    dsimp only [D]; rw [← pow_add, Nat.add_sub_cancel' hmn]
  have hside : 2 * buildRefineSideCost np (2 ^ m) (2 ^ (n - m)) w ≤ 5000 * (np + 1) * D * W := by
    dsimp only [buildRefineSideCost, buildRefineSideVCost, buildRefineSideICost,
      buildRefineSideJCost]
    have hi : 600 + 250 * w + 2 ^ (n - m) * (180 * w + 700) ≤ (600 + 700 * 2 ^ (n - m)) * W := by
      have h1 : 2 ^ (n - m) * (180 * w + 700) ≤ 2 ^ (n - m) * (700 * (w + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      dsimp only [W]; nlinarith
    have hmi : 2 ^ m * (600 + 250 * w + 2 ^ (n - m) * (180 * w + 700)) ≤ 1300 * D * W := by
      calc _ ≤ 2 ^ m * ((600 + 700 * 2 ^ (n - m)) * W) := Nat.mul_le_mul_left _ hi
        _ = (600 * 2 ^ m + 700 * (2 ^ m * 2 ^ (n - m))) * W := by ring
        _ = (600 * 2 ^ m + 700 * D) * W := by rw [hmr]
        _ ≤ 1300 * D * W := Nat.mul_le_mul_right W (by omega)
    have hv : 1200 + 400 * w + 2 ^ m * (600 + 250 * w + 2 ^ (n - m) * (180 * w + 700)) ≤
        2500 * D * W := by
      have : 1200 + 400 * w ≤ 1200 * D * W := by
        have h1 : 1200 + 400 * w ≤ 1200 * W := by dsimp only [W]; omega
        exact h1.trans (by nlinarith)
      nlinarith
    have hnp := Nat.mul_le_mul_left np hv
    have hDW : 1 ≤ D * W := Nat.mul_pos hD (Nat.succ_pos _)
    nlinarith
  have hbfg : buildFGFromListsCost np (np * D) D w ≤ 6700 * (np + 1) * D * W := by
    dsimp only [buildFGFromListsCost, buildFGFromListsVertCost, buildFGVertSlotsStepCost,
      copyWordStepCost]
    have hv : 2200 + 800 * w + 2 * D * (500 * w + 1600) ≤ 5400 * D * W := by
      have h1 : 2 * D * (500 * w + 1600) ≤ 2 * D * (1600 * W) :=
        Nat.mul_le_mul_left _ (by dsimp only [W]; omega)
      have h2 : 2200 + 800 * w ≤ 2200 * D * W := by
        have : 2200 + 800 * w ≤ 2200 * W := by dsimp only [W]; omega
        exact this.trans (by nlinarith)
      nlinarith
    have hnp := Nat.mul_le_mul_left np hv
    have h3 : 3 * (np * D) * 414 ≤ 1242 * np * D * W := by
      have : np * D ≤ np * D * W := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      nlinarith
    have h0 : 2000 + 300 * w ≤ 2000 * D * W := by
      have : 2000 + 300 * w ≤ 2000 * W := by dsimp only [W]; omega
      exact this.trans (by nlinarith)
    nlinarith
  have hcp : np * (1800 + 400 * w + 2 * buildRefineCopySideCost (2 ^ m) (2 ^ (n - m)) w) ≤
      8600 * (np + 1) * D * W := by
    dsimp only [buildRefineCopySideCost, buildRefineCopyICost, buildRefineCopyJCost]
    have hi : 1400 + 300 * w + 2 ^ (n - m) * (400 * w + 1500) ≤
        (1400 + 1500 * 2 ^ (n - m)) * W := by
      have h1 : 2 ^ (n - m) * (400 * w + 1500) ≤ 2 ^ (n - m) * (1500 * (w + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      dsimp only [W]; nlinarith
    have hmi : 2 ^ m * (1400 + 300 * w + 2 ^ (n - m) * (400 * w + 1500)) ≤ 2900 * D * W := by
      calc _ ≤ 2 ^ m * ((1400 + 1500 * 2 ^ (n - m)) * W) := Nat.mul_le_mul_left _ hi
        _ = (1400 * 2 ^ m + 1500 * (2 ^ m * 2 ^ (n - m))) * W := by ring
        _ = (1400 * 2 ^ m + 1500 * D) * W := by rw [hmr]
        _ ≤ 2900 * D * W := Nat.mul_le_mul_right W (by omega)
    have h0 : 1800 + 400 * w + 2 * (500 + 200 * w) ≤ 2800 * D * W := by
      have : 1800 + 400 * w + 2 * (500 + 200 * w) ≤ 2800 * W := by dsimp only [W]; omega
      exact this.trans (by nlinarith)
    have hv : 1800 + 400 * w + 2 * (500 + 200 * w +
        2 ^ m * (1400 + 300 * w + 2 ^ (n - m) * (400 * w + 1500))) ≤ 8600 * D * W := by nlinarith
    exact (Nat.mul_le_mul_left np hv).trans (by nlinarith)
  set U := P * A1 * D * W
  have hex : execFlatStepCost np np (so + 2 * (np * D)) ma w (eC 2) ≤
      7500 * (np + 1) * W + 7700 * (so + 2 * (np * D)) * A1 * W :=
    rd_exec_cost_le np (so + 2 * (np * D)) ma A1 w (by dsimp only [A1]; omega) (Nat.succ_pos _)
  have hsops : so + 2 * (np * D) ≤ 2 * (P * D) := by
    have : so ≤ so * D := Nat.le_mul_of_pos_right so hD
    dsimp only [P]; nlinarith
  have hex2 : 7700 * (so + 2 * (np * D)) * A1 * W ≤ 15400 * U := by
    calc _ ≤ 7700 * (2 * (P * D)) * A1 * W :=
          Nat.mul_le_mul_right W (Nat.mul_le_mul_right A1 (Nat.mul_le_mul_left 7700 hsops))
      _ = 15400 * U := by dsimp only [U]; ring
  have hex1 : 7500 * (np + 1) * W ≤ 7500 * U :=
    (show 7500 * (np + 1) * W ≤ 7500 * (np + 1) * D * W from
      Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right _ hD)).trans rd_lift_PDW
  have hpre : 3000 + 500 * w + (400 + 200 * w) ≤ 3400 * U := by
    have h1 : 3000 + 500 * w + (400 + 200 * w) ≤ 3400 * (np + 1) * D * W := by
      have : 3000 + 500 * w + (400 + 200 * w) ≤ 3400 * W := by dsimp only [W]; omega
      have h2 : 1 ≤ (np + 1) * D := Nat.mul_pos (Nat.succ_pos _) hD
      nlinarith
    exact h1.trans rd_lift_PDW
  have hside' : 2 * buildRefineSideCost np (2 ^ m) (2 ^ (n - m)) w ≤ 5000 * U :=
    hside.trans (rd_lift_PDW (so := so) (ma := ma))
  have hbfg' : buildFGFromListsCost np (np * D) D w ≤ 6700 * U :=
    hbfg.trans (rd_lift_PDW (so := so) (ma := ma))
  have hcp' : np * (1800 + 400 * w + 2 * buildRefineCopySideCost (2 ^ m) (2 ^ (n - m)) w) ≤
      8600 * U := hcp.trans (rd_lift_PDW (so := so) (ma := ma))
  dsimp only [buildRefineCost, allocAndExecFlatStepCost]
  omega

private lemma rd_btl_cost_le (np so ma n w : ℕ) :
    buildToLaneCost (np * 2 ^ n) np np (2 ^ n) (2 ^ n)
        (so + 4 * (np * 2 ^ n)) (max ma 2) w ≤
      60000 * ((np + so + 1) * (ma + 1) * 2 ^ n * (w + 1)) := by
  set D := 2 ^ n; set P := np + so + 1; set A1 := ma + 1; set W := w + 1
  have hD : 1 ≤ D := Nat.one_le_two_pow
  have hfg : fgFromSymGraphCost np np D w ≤ 8200 * (P * A1 * D * W) :=
    (rd_fg_cost_le np D D w hD le_rfl).trans (rd_lift_PDW (so := so) (ma := ma))
  have hnb : np * toLaneNBitsStepCost w ≤ 700 * (P * A1 * D * W) := by
    dsimp only [toLaneNBitsStepCost]
    have h1 : np * (200 * w + 700) ≤ 700 * (np + 1) * D * W := by
      have : np * (200 * w + 700) ≤ 700 * (np + 1) * W := by dsimp only [W]; nlinarith
      exact this.trans (Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right _ hD))
    exact h1.trans rd_lift_PDW
  have htgt : np * D * toLaneTgtStepCost w ≤ 2500 * (P * A1 * D * W) := by
    dsimp only [toLaneTgtStepCost]
    have h1 : np * D * (600 * w + 2500) ≤ 2500 * (np + 1) * D * W :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right D (show np ≤ np + 1 from Nat.le_succ np))
        (show 600 * w + 2500 ≤ 2500 * W by dsimp only [W]; omega)).trans (le_of_eq (by ring))
    exact h1.trans rd_lift_PDW
  have hdesc : buildUnitArcStepDescCost np D w ≤ 6500 * (P * A1 * D * W) := by
    dsimp only [buildUnitArcStepDescCost, buildUnitArcVertCost, copySideSlotsStepCost]
    have hv : 2500 + 800 * w + 2 * D * (700 * w + 2000) ≤ 6500 * D * W := by
      have h1 : 2 * D * (700 * w + 2000) ≤ 2 * D * (2000 * W) :=
        Nat.mul_le_mul_left _ (by dsimp only [W]; omega)
      have h2 : 2500 + 800 * w ≤ 2500 * D * W := by
        have : 2500 + 800 * w ≤ 2500 * W := by dsimp only [W]; omega
        exact this.trans (by nlinarith)
      nlinarith
    have hnp := Nat.mul_le_mul_left np hv
    have h0 : 1000 + 100 * w ≤ 1000 * D * W := by
      have : 1000 + 100 * w ≤ 1000 * W := by dsimp only [W]; omega
      exact this.trans (by nlinarith)
    exact (show _ ≤ 6500 * (np + 1) * D * W by nlinarith).trans rd_lift_PDW
  have hex : execFlatStepCost np np (so + 4 * (np * D)) (max ma 2) w (eC 2) ≤
      7500 * (np + 1) * W + 7700 * (so + 4 * (np * D)) * A1 * W :=
    rd_exec_cost_le np (so + 4 * (np * D)) (max ma 2) A1 w
      (by dsimp only [A1]; omega) (Nat.succ_pos _)
  have hsops : so + 4 * (np * D) ≤ 4 * (P * D) := by
    have : so ≤ so * D := Nat.le_mul_of_pos_right so hD
    dsimp only [P]; nlinarith
  have hex2 : 7700 * (so + 4 * (np * D)) * A1 * W ≤ 30800 * (P * A1 * D * W) := by
    calc _ ≤ 7700 * (4 * (P * D)) * A1 * W :=
          Nat.mul_le_mul_right W (Nat.mul_le_mul_right A1 (Nat.mul_le_mul_left 7700 hsops))
      _ = 30800 * (P * A1 * D * W) := by ring
  have hex1 : 7500 * (np + 1) * W ≤ 7500 * (P * A1 * D * W) :=
    (show 7500 * (np + 1) * W ≤ 7500 * (np + 1) * D * W from
      Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right _ hD)).trans rd_lift_PDW
  have hpre : 2500 + 300 * w + (450 + 100 * w) ≤ 2950 * (P * A1 * D * W) := by
    have h1 : 2500 + 300 * w + (450 + 100 * w) ≤ 2950 * (np + 1) * D * W := by
      have : 2500 + 300 * w + (450 + 100 * w) ≤ 2950 * W := by dsimp only [W]; omega
      have h2 : 1 ≤ (np + 1) * D := Nat.mul_pos (Nat.succ_pos _) hD
      nlinarith
    exact h1.trans rd_lift_PDW
  dsimp only [buildToLaneCost, runUnitArcStepAndExecCost, runExecFlatStepCost]
  omega

/-- Closed-form `O((numPos + sumOps + 1) * (maxArgs + 1) * 2 ^ n * (w + 1))` bound on
`runCanonRaiseCost` (independent of `maxW` and `B0`). -/
lemma runCanonRaiseCost_le (numPos sumOps maxArgs m n w : ℕ) (hmn : m ≤ n) :
    runCanonRaiseCost numPos sumOps maxArgs m n w ≤
      150000 * (numPos + sumOps + 1) * (maxArgs + 1) * 2 ^ n * (w + 1) := by
  set D := 2 ^ n
  set U := (numPos + sumOps + 1) * (maxArgs + 1) * D * (w + 1)
  have hD : 1 ≤ D := Nat.one_le_two_pow
  have hDm : 2 ^ m ≤ D := Nat.pow_le_pow_right (by decide) hmn
  have hU : 1 ≤ U :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hD) (Nat.succ_pos _)
  have hfg : fgFromSymGraphCost numPos numPos (2 ^ m) w ≤ 8200 * U :=
    (rd_fg_cost_le numPos (2 ^ m) D w hD hDm).trans rd_lift_PDW
  have hrr : raiseRefineParamsCost numPos n w ≤ 4500 * U := by
    dsimp only [raiseRefineParamsCost]
    have h1 : (numPos * D + 1) * (200 * w + 4500) ≤ 4500 * (numPos + 1) * D * (w + 1) := by
      have ha : numPos * D + 1 ≤ (numPos + 1) * D := by nlinarith
      have hb : 200 * w + 4500 ≤ 4500 * (w + 1) := by omega
      exact (Nat.mul_le_mul ha hb).trans (le_of_eq (by ring))
    exact h1.trans rd_lift_PDW
  have hrtl : raiseToLaneParamsCost numPos n w ≤ 7500 * U := by
    dsimp only [raiseToLaneParamsCost]
    have h1 : (numPos * D + 1) * (350 * w + 7500) ≤ 7500 * (numPos + 1) * D * (w + 1) := by
      have ha : numPos * D + 1 ≤ (numPos + 1) * D := by nlinarith
      have hb : 350 * w + 7500 ≤ 7500 * (w + 1) := by omega
      exact (Nat.mul_le_mul ha hb).trans (le_of_eq (by ring))
    exact h1.trans rd_lift_PDW
  have hrf : buildRefineCost numPos (numPos * D) (2 ^ m) (2 ^ (n - m)) D
      (sumOps + 2 * (numPos * D)) maxArgs w ≤ 47000 * U :=
    rd_ref_cost_le numPos sumOps maxArgs m n w hmn
  have hbtl : buildToLaneCost (numPos * D) numPos numPos D D
      (sumOps + 4 * (numPos * D)) (max maxArgs 2) w ≤ 60000 * U :=
    rd_btl_cost_le numPos sumOps maxArgs n w
  have hrhs : 150000 * (numPos + sumOps + 1) * (maxArgs + 1) * D * (w + 1) = 150000 * U := by
    dsimp only [U]; ring
  rw [hrhs]
  change 100 + fgFromSymGraphCost numPos numPos (2 ^ m) w +
      raiseRefineParamsCost numPos n w +
      buildRefineCost numPos (numPos * D) (2 ^ m) (2 ^ (n - m)) D
        (sumOps + 2 * (numPos * D)) maxArgs w +
      raiseToLaneParamsCost numPos n w +
      buildToLaneCost (numPos * D) numPos numPos D D
        (sumOps + 4 * (numPos * D)) (max maxArgs 2) w ≤ 150000 * U
  omega

/-! ### Pure `canonRaise` size and wire bounds -/

private lemma rd_list_map_sum_le {α : Type*} (f : α → ℕ) (B : ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ B) → (xs.map f).sum ≤ xs.length * B
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := h x (List.mem_cons_self ..)
    have hxs := rd_list_map_sum_le f B xs fun y hy => h y (List.mem_cons_of_mem x hy)
    omega

private lemma rd_ops_words_le {ι : Type*} [Fintype ι] (ps : ι → SymbolicTermProg)
    (A1 S : ℕ) (hA : ∀ i, ∀ op ∈ (ps i).ops, op.argsLen ≤ A1)
    (hS : ∑ i, (ps i).ops.length ≤ S) :
    ∑ i, (7 * (ps i).ops.length + 2 * ((ps i).ops.map (·.argsLen)).sum) ≤ (7 + 2 * A1) * S := by
  calc ∑ i, (7 * (ps i).ops.length + 2 * ((ps i).ops.map (·.argsLen)).sum)
      ≤ ∑ i, (7 + 2 * A1) * (ps i).ops.length := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := rd_list_map_sum_le (·.argsLen) A1 (ps i).ops (hA i)
        calc 7 * (ps i).ops.length + 2 * ((ps i).ops.map (·.argsLen)).sum
            ≤ 7 * (ps i).ops.length + 2 * ((ps i).ops.length * A1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) _
          _ = (7 + 2 * A1) * (ps i).ops.length := by ring
    _ = (7 + 2 * A1) * ∑ i, (ps i).ops.length := (Finset.mul_sum _ _ _).symm
    _ ≤ (7 + 2 * A1) * S := Nat.mul_le_mul_left _ hS

private lemma rd_c1_bounds (m n L : ℕ) (hmn : m ≤ n)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (cf : CanonCfg) (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L)
    (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {sumOps maxArgs : ℕ}
    (hSumOps : ∑ v : cf.G.Pos, (C.p v).ops.length ≤ sumOps)
    (hArgs : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs) :
    let S0 := laneCanonSlots cf.G b
    let St1 := flatStep_refine S0 (canonRaiseOld cf m n L hmn hd hL)
      (canonRaiseWidth cf m n L hmn hd hL b) (canonRaiseFine cf m n L hmn hd hL)
      (canonRaiseFine_nodup cf m n L hmn hd hL) (canonRaiseFine_mem cf m n L hmn hd hL)
      (canonRaise_hsum cf m n L hmn hd hL b) lib 2 hLibOK
    let C1 := applyFlatStep St1 heqLib hLibOK C
    let cV := canonPosEquiv cf
    (∑ vIdx : Fin (cf.nX * 2 ^ cf.G.L), (C1.p (cV vIdx)).ops.length ≤
        sumOps + 2 * (cf.G.numPos * 2 ^ n)) ∧
    (∀ v, ∀ op ∈ (C1.p v).ops, op.argsLen ≤ max maxArgs 2) ∧
    (∀ v, (C1.p v).numIn + (C1.p v).numHid = 2 * S0.nBits v + (C.p v).numHid) := by
  intro S0 St1 C1 cV
  have hdr : cf.G.d * 2 ^ (n - m) = 2 ^ n := by
    rw [hd, ← pow_add, Nat.add_sub_cancel' hmn]
  have hcp_len : ∀ v : cf.G.Pos,
      (St1.copies v ⟨0, Nat.zero_lt_one⟩).length = 2 * 2 ^ n := fun v => by
    dsimp only [St1]
    rw [flatStep_refine_copies]
    simp only [List.length_append, List.length_flatMap, List.length_map, List.length_finRange]
    rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
    simp only [canonRaiseFine_length, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    change cf.G.d * 2 ^ (n - m) + cf.G.d * 2 ^ (n - m) = 2 * 2 ^ n
    rw [hdr]; omega
  refine ⟨?_, ?_, ?_⟩
  · have hv : ∀ v : cf.G.Pos, (C1.p v).ops.length = 2 * 2 ^ n + (C.p v).ops.length := fun v => by
      have h0 := applyFlatStep_ops_length St1 heqLib hLibOK C v
      change (C1.p v).ops.length = 0 + ∑ i : Fin 1,
        ((St1.copies v i).length + (C.p ((St1.children v)[i.val]'i.isLt).1).ops.length) at h0
      rw [h0, Nat.zero_add, Fin.sum_univ_one]
      exact congrArg (· + (C.p v).ops.length) (hcp_len v)
    have hsumC : ∑ vIdx : Fin (cf.nX * 2 ^ cf.G.L), (C.p (cV vIdx)).ops.length =
        ∑ v : cf.G.Pos, (C.p v).ops.length :=
      Fintype.sum_equiv cV _ _ fun _ => rfl
    simp_rw [hv]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, hsumC,
      ← canonCfg_numPos cf]
    have hcomm : cf.G.numPos * (2 * 2 ^ n) = 2 * (cf.G.numPos * 2 ^ n) := by ring
    omega
  · intro v op hop
    exact applyFlatStep_argsLen_le St1 heqLib hLibOK C v (max maxArgs 2) (le_max_right _ _)
      (fun _ h => absurd h List.not_mem_nil)
      (fun _ op' h' => (hArgs _ op' h').trans (le_max_left _ _)) op hop
  · intro v
    have hin : (C1.p v).numIn = S0.nBits v :=
      (C1.numIn v).trans (canonRaise_refSlots_nBits_eq cf m n L hmn hd hL b v)
    have hhid : (C1.p v).numHid = (C.p v).numIn + (C.p v).numHid := by
      have h0 := applyFlatStep_numHid St1 heqLib hLibOK C v
      change (C1.p v).numHid = 0 + ∑ i : Fin 1,
        ((C.p ((St1.children v)[i.val]'i.isLt).1).numIn +
          (C.p ((St1.children v)[i.val]'i.isLt).1).numHid) at h0
      rw [h0, Nat.zero_add, Fin.sum_univ_one]; rfl
    rw [hin, hhid, C.numIn v]
    change S0.nBits v + (S0.nBits v + (C.p v).numHid) = 2 * S0.nBits v + (C.p v).numHid
    omega

private lemma rd_c2_bounds (m n L : ℕ) (hmn : m ≤ n)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (cf : CanonCfg) (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L)
    (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {sumOps maxArgs : ℕ}
    (hSumOps : ∑ v : cf.G.Pos, (C.p v).ops.length ≤ sumOps)
    (hArgs : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs) :
    let cf' := canonRaiseCfg cf m n L hmn hd hL
    let S0 := laneCanonSlots cf.G b
    let S1 := canonRaiseRefSlots cf m n L hmn hd hL b
    let St1 := flatStep_refine S0 (canonRaiseOld cf m n L hmn hd hL)
      (canonRaiseWidth cf m n L hmn hd hL b) (canonRaiseFine cf m n L hmn hd hL)
      (canonRaiseFine_nodup cf m n L hmn hd hL) (canonRaiseFine_mem cf m n L hmn hd hL)
      (canonRaise_hsum cf m n L hmn hd hL b) lib 2 hLibOK
    let C1 := applyFlatStep St1 heqLib hLibOK C
    let ePos := canonRaisePosEquiv cf m n L hmn hd hL
    let St2 := flatStep_toLane S1 cf'.G ePos (Equiv.refl cf'.G.Arc)
      (fun e => canonRaise_hsrc cf m n L hmn hd hL b e)
      (fun e => canonRaise_hdst cf m n L hmn hd hL b e) lib 2 hLibOK
    let C2 := applyFlatStep St2 heqLib hLibOK C1
    (∑ k : Fin (cf'.nX * 2 ^ cf'.G.L), (C2.p (canonPosEquiv cf' k)).ops.length ≤
        sumOps + 4 * (cf.G.numPos * 2 ^ n)) ∧
    (∀ p, ∀ op ∈ (C2.p p).ops, op.argsLen ≤ max maxArgs 2) ∧
    (∀ p, (C2.p p).numIn + (C2.p p).numHid =
        3 * S0.nBits (ePos.symm p) + (C.p (ePos.symm p)).numHid) := by
  intro cf' S0 S1 St1 C1 ePos St2 C2
  have hcb := canonRaiseCompile_bounds m n L hmn lib 2 heqLib hLibOK cf ⟨hd, hL⟩ b C
  have hc1w := (rd_c1_bounds m n L hmn heqLib hLibOK cf hd hL b C hSumOps hArgs).2.2
  refine ⟨?_, fun p op hop => hcb.2.2.2 hArgs p op hop, fun p => ?_⟩
  · have heq : ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L), (C2.p (canonPosEquiv cf' k)).ops.length =
        ∑ p : cf'.G.Pos, (C2.p p).ops.length :=
      Fintype.sum_equiv (canonPosEquiv cf') _ _ fun _ => rfl
    have h1 : ∑ p : cf'.G.Pos, (C2.p p).ops.length ≤
        4 * 2 ^ n * cf.G.numPos + ∑ v : cf.G.Pos, (C.p v).ops.length := hcb.1
    have hcomm : 4 * 2 ^ n * cf.G.numPos = 4 * (cf.G.numPos * 2 ^ n) := by ring
    rw [heq]
    exact h1.trans (by
      rw [hcomm, Nat.add_comm]
      exact Nat.add_le_add_right hSumOps _)
  · have hin : (C2.p p).numIn = S0.nBits (ePos.symm p) :=
      (C2.numIn p).trans (canonRaise_newSlots_nBits_eq cf m n L hmn hd hL b p)
    have hhid : (C2.p p).numHid = (C1.p (ePos.symm p)).numIn + (C1.p (ePos.symm p)).numHid := by
      have h0 := applyFlatStep_numHid St2 heqLib hLibOK C1 p
      change (C2.p p).numHid = 0 + ∑ i : Fin 1,
        ((C1.p ((St2.children p)[i.val]'i.isLt).1).numIn +
          (C1.p ((St2.children p)[i.val]'i.isLt).1).numHid) at h0
      rw [h0, Nat.zero_add, Fin.sum_univ_one]; rfl
    have hc1 : (C1.p (ePos.symm p)).numIn + (C1.p (ePos.symm p)).numHid =
        2 * S0.nBits (ePos.symm p) + (C.p (ePos.symm p)).numHid := hc1w (ePos.symm p)
    rw [hin, hhid, hc1]; omega

private lemma rd_ref_hp_le {hp2 numV numA' numPos sumOps maxArgs n sOps : ℕ}
    (hV : numV = numPos) (hA' : numA' = numPos * 2 ^ n)
    (hs : sOps ≤ (7 + 2 * max maxArgs 2) * (sumOps + 2 * (numPos * 2 ^ n))) :
    hp2 + (4 * numV + numV * (2 ^ n + 2 ^ n)) +
      (4 + 5 * numV + 3 * numA' + numV + 2 * numA' + numV * (2 * (2 ^ n + 2 ^ n))) +
      (7 * numV + numV * (3 + 3 * (2 ^ n + 2 ^ n))) +
      (4 * numV + sOps) ≤ hp2 + rdRefHeapSz numPos sumOps maxArgs n := by
  rw [hV, hA']
  dsimp only [rdRefHeapSz]
  have heq : hp2 + (4 * numPos + numPos * (2 ^ n + 2 ^ n)) +
      (4 + 5 * numPos + 3 * (numPos * 2 ^ n) + numPos + 2 * (numPos * 2 ^ n) +
        numPos * (2 * (2 ^ n + 2 ^ n))) +
      (7 * numPos + numPos * (3 + 3 * (2 ^ n + 2 ^ n))) + 4 * numPos =
      hp2 + (4 + 24 * numPos + 17 * (numPos * 2 ^ n)) := by ring
  omega

private lemma rd_tl_hp_le {hp5 numP' numV' numA' numPos sumOps maxArgs n sOps : ℕ}
    (hP : numP' = numPos) (hV : numV' = numPos) (hA' : numA' = numPos * 2 ^ n)
    (hs : sOps ≤ (7 + 2 * max maxArgs 2) * (sumOps + 4 * (numPos * 2 ^ n))) :
    hp5 + (fgFromSymGraphHeapSz numP' (2 ^ n) + numP' + 2 * numA') +
      (7 * numP' + numV' * (3 * (2 ^ n + 2 ^ n) + 3)) +
      (4 * numP' + sOps) ≤ hp5 + rdTLHeapSz numPos sumOps maxArgs n := by
  rw [hP, hV, hA']
  dsimp only [fgFromSymGraphHeapSz, rdTLHeapSz]
  have heq : hp5 + (4 + 5 * numPos + 7 * (numPos * 2 ^ n) + numPos + 2 * (numPos * 2 ^ n)) +
      (7 * numPos + numPos * (3 * (2 ^ n + 2 ^ n) + 3)) + 4 * numPos =
      hp5 + (4 + 20 * numPos + 15 * (numPos * 2 ^ n)) := by ring
  omega

private lemma rd_wire_lt {m maxW maxHid nb hid M : ℕ}
    (hnb : nb ≤ 2 * 2 ^ m * maxW) (hhid : hid ≤ maxHid)
    (hM : 6 * 2 ^ m * maxW + maxHid < M) :
    nb < M ∧ 2 * nb + hid < M ∧ 3 * nb + hid < M := by
  have h6 : 3 * (2 * 2 ^ m * maxW) = 6 * 2 ^ m * maxW := by ring
  omega

/-! ### Stage 1 (steps 1-4) and Stage 2 (steps 5-7) execution lemmas -/

private lemma rd_stage1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m n L : ℕ) (hmn : m ≤ n)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (cf : CanonCfg) (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L)
    (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hpLo hp0 sumOps maxArgs maxW maxHid : ℕ)
    (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hS : SymGraphMem wm cf b C hpLo) (hHp : wm dvHeap = hp0)
    (hSumOps : ∑ v : cf.G.Pos, (C.p v).ops.length ≤ sumOps)
    (hArgs : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hMaxW : ∀ e, b e ≤ maxW) (hMaxHid : ∀ v, (C.p v).numHid ≤ maxHid)
    (h2n_half : 2 ^ n < 2 ^ (w - 1)) (h2L_half : 2 ^ L < 2 ^ (w - 1))
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (hWires_w : 6 * 2 ^ m * maxW + maxHid < 2 ^ w)
    (hV_half : cf.G.numPos < 2 ^ (w - 1))
    (hA_half : cf.G.numPos * 2 ^ m < 2 ^ (w - 1))
    (hA'_half : cf.G.numPos * 2 ^ n < 2 ^ (w - 1))
    (hEnd1 : hp0 + rdStage1HeapSz cf.G.numPos sumOps maxArgs m n < 2 ^ w)
    {rem : ℕ} (hrem : rdStage1Cost cf.G.numPos sumOps maxArgs m n w ≤ rem) :
    let cf' := canonRaiseCfg cf m n L hmn hd hL
    let hd'_pos : 0 < cf'.G.d := Nat.two_pow_pos n
    let S1 := canonRaiseRefSlots cf m n L hmn hd hL b
    let St1 := flatStep_refine (laneCanonSlots cf.G b) (canonRaiseOld cf m n L hmn hd hL)
      (canonRaiseWidth cf m n L hmn hd hL b) (canonRaiseFine cf m n L hmn hd hL)
      (canonRaiseFine_nodup cf m n L hmn hd hL) (canonRaiseFine_mem cf m n L hmn hd hL)
      (canonRaise_hsum cf m n L hmn hd hL b) lib 2 hLibOK
    let C1 := applyFlatStep St1 heqLib hLibOK C
    let numV := cf.nX * 2 ^ cf.G.L
    ∃ w4 r4,
      (∀ (tail : MemStmt) (wf : ℕ → ℕ) (rf : ℕ),
        evalMemStmt w R A u Dc tail w4 om r4 = some (wf, om, rf) →
        evalMemStmt w R A u Dc
          (.seq hFG_fromSymGraph (.seq (hBuildRaiseRefineParams m n)
            (.seq (hAssign dvWorkD (eC hpLo)) (.seq hBuildRefine tail))))
          wm om rem = some (wf, om, rf)) ∧
      rem - rdStage1Cost cf.G.numPos sumOps maxArgs m n w ≤ r4 ∧
      (∀ a, w4 a < 2 ^ w) ∧
      hp0 ≤ w4 dvHeap ∧
      w4 dvHeap ≤ hp0 + rdStage1HeapSz cf.G.numPos sumOps maxArgs m n ∧
      RaiseGeomMem w4 cf b hpLo (w4 dvHeap) ∧
      FGMem w4 (w4 dvCurFg) S1 (canonPosEquiv cf) (canonArcEquiv cf' hd'_pos) hpLo (w4 dvHeap) ∧
      300 ≤ w4 dvCurOpsPtr ∧ w4 dvCurOpsPtr + 4 * numV ≤ w4 dvHeap ∧
      OpsArrMem w4 (w4 dvCurOpsPtr) numV (canonPosEquiv cf) C1
        (w4 dvCurOpsPtr + 4 * numV) (w4 dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ rdStage1Clobs → (x < hp0 ∨ w4 dvHeap ≤ x) → w4 x = wm x) := by
  intro cf' hd'_pos S1 St1 C1 numV
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have hnp : cf.G.numPos = cf.nX * 2 ^ cf.G.L := canonCfg_numPos cf
  have hd_pos : 0 < cf.G.d := hd ▸ Nat.two_pow_pos m
  have h2m_le : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hmn
  have h2r_le : 2 ^ (n - m) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n m)
  have h2m_half : 2 ^ m < 2 ^ (w - 1) := Nat.lt_of_le_of_lt h2m_le h2n_half
  have h2r_half : 2 ^ (n - m) < 2 ^ (w - 1) := Nat.lt_of_le_of_lt h2r_le h2n_half
  have h2n_w : 2 ^ n < 2 ^ w := rd_lt_pow_of_half hw1 h2n_half
  have h2L_w : 2 ^ L < 2 ^ w := rd_lt_pow_of_half hw1 h2L_half
  have hnX_le : cf.nX ≤ cf.G.numPos :=
    hnp.symm ▸ Nat.le_mul_of_pos_right cf.nX (Nat.two_pow_pos cf.G.L)
  have hA'_eq : cf'.nX * 2 ^ cf'.G.L * cf'.G.d = cf.G.numPos * 2 ^ n := by
    change cf.nX * 2 ^ L * 2 ^ n = cf.G.numPos * 2 ^ n; rw [← hL, ← hnp]
  have hnb0 : ∀ v : cf.G.Pos, (laneCanonSlots cf.G b).nBits v ≤ 2 * 2 ^ m * maxW := fun v =>
    (laneCanonSlots cf.G b).nBits_le_of (fun _ => le_of_eq hd) (fun _ => le_of_eq hd) hMaxW v
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have hgeom0 : RaiseGeomMem wm cf b hpLo hp0 := hHp ▸ raiseGeomMem_of_symGraphMem hS
  let ops0 := wm dvCurOpsPtr
  have hLo_ops0 : hpLo ≤ ops0 :=
    Nat.le_trans hS.2.2.2.2.1 (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
      hS.2.2.2.2.2.1) (Nat.le_trans (Nat.le_add_right _ _) hS.2.2.2.2.2.2.1))
  have hops0_300 : 300 ≤ ops0 := Nat.le_trans h300 hLo_ops0
  have hops0_end : ops0 + 4 * numV ≤ hp0 := hHp ▸ hS.2.2.2.2.2.2.2.1
  have hopsArr0 : OpsArrMem wm ops0 numV (canonPosEquiv cf) C (ops0 + 4 * numV) hp0 :=
    hHp ▸ symGraphMem_to_opsArrMem hS
  let hp1 := hp0 + fgFromSymGraphHeapSz cf.G.numPos (2 ^ m)
  let hp2 := hp1 + raiseRefineParamsHeapSz cf.G.numPos m n
  have hEnd_eq : hp2 + rdRefHeapSz cf.G.numPos sumOps maxArgs n =
      hp0 + rdStage1HeapSz cf.G.numPos sumOps maxArgs m n := by
    dsimp only [hp2, hp1, rdStage1HeapSz]; simp only [Nat.add_assoc]
  have hhp2_ref_w : hp2 + rdRefHeapSz cf.G.numPos sumOps maxArgs n < 2 ^ w :=
    hEnd_eq.symm ▸ hEnd1
  have h01 : hp0 ≤ hp1 := Nat.le_add_right _ _
  have h12 : hp1 ≤ hp2 := Nat.le_add_right _ _
  have h02 : hp0 ≤ hp2 := Nat.le_trans h01 h12
  have hhp2_w : hp2 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hhp2_ref_w
  have hhp1_w : hp1 < 2 ^ w := Nat.lt_of_le_of_lt h12 hhp2_w
  have h1_300 : 300 ≤ hp1 := Nat.le_trans h0_300 h01
  have hb0 := rd_rem_init hrem
  dsimp only [rdStage1Cost] at hb0
  -- Step 1: hFG_fromSymGraph
  have hfg_c : fgFromSymGraphCost cf.nX cf.G.numPos cf.G.d w ≤
      fgFromSymGraphCost cf.G.numPos cf.G.numPos (2 ^ m) w := by
    rw [hd]; exact rd_fg_cost_mono hnX_le
  obtain ⟨w1, r1, ev1, hr1, h1_fg, h1_fg_eq, h1_hp, hf1⟩ :=
    evalMemStmt_hFG_fromSymGraph (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf b hd_pos (hd.symm ▸ h2m_half) (hL.symm ▸ h2L_half) h300 hHp0 hS
      (by rw [hd]; exact hhp1_w)
      (fun v => (rd_wire_lt (hnb0 v) (hMaxHid v) hWires_w).1)
      hwm hHp (Nat.le_trans hfg_c (rd_rem_use hb0))
  have hw1_lt := (evalMemStmt_props w R A u Dc hw1 rem _ wm om w1 om r1 ev1 hwm).2
  have hb1 := rd_rem_adv hb0 (rd_rem_mono hfg_c hr1)
  have h1_hp' : w1 dvHeap = hp1 := by rw [h1_hp, hd]
  rw [h1_fg_eq, h1_hp'] at h1_fg
  rw [h1_hp'] at hf1
  have hgeom1 : RaiseGeomMem w1 cf b hpLo hp0 :=
    rd_geom_frame_clobs hgeom0 h300 le_rfl hHp0 rd_fg_lt300
      ⟨rd_fg_keep_geom.1, rd_fg_keep_geom.2.1, rd_fg_keep_geom.2.2.1,
        rd_fg_keep_geom.2.2.2.1, rd_fg_keep_geom.2.2.2.2.1, rd_fg_keep_geom.2.2.2.2.2.1⟩ hf1
  have h1_ops : w1 dvCurOpsPtr = ops0 :=
    hf1 _ (by decide) rd_fg_keep_geom.2.2.2.2.2.2 (Or.inl (rd_lt300 (by decide) h0_300))
  -- Step 2: hBuildRaiseRefineParams m n
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, h2_p2, h2_td, h2_hp, h2_wa3, h2_wae, h2_wc3, h2_wce,
      h2_fine, h2_arc, hf2⟩ :=
    evalMemStmt_hBuildRaiseRefineParams (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      (rem := r1) hw cf m n L hmn hd hL b hw1_lt hpLo hp1 h300 h2n_w h2L_w
      (raiseGeomMem_mono le_rfl h01 hgeom1) h1_hp'
      (by rw [← hnp]; exact hhp2_w)
      (by rw [← hnp]; exact rd_rem_use hb1)
  have hr2' : r1 - raiseRefineParamsCost cf.G.numPos n w ≤ r2 := by rw [hnp]; exact hr2
  have hb2 := rd_rem_adv hb1 hr2'
  have h2_hp' : w2 dvHeap = hp2 := by rw [h2_hp, ← hnp]
  rw [h2_hp'] at h2_wae h2_wce h2_fine hf2
  have hgeom2 : RaiseGeomMem w2 cf b hpLo hp0 :=
    rd_geom_frame_clobs hgeom1 h300 h01 hHp0 rd_rr_lt300
      ⟨rd_rr_keep.1, rd_rr_keep.2.1, rd_rr_keep.2.2.1, rd_rr_keep.2.2.2.1,
        rd_rr_keep.2.2.2.2.1, rd_rr_keep.2.2.2.2.2.1⟩ hf2
  have h2_fg : w2 dvCurFg = hp0 :=
    (hf2 _ (by decide) rd_rr_keep.2.2.2.2.2.2.1 (Or.inl (rd_lt300 (by decide) h1_300))).trans
      h1_fg_eq
  have h2_ops : w2 dvCurOpsPtr = ops0 :=
    (hf2 _ (by decide) rd_rr_keep.2.2.2.2.2.2.2 (Or.inl (rd_lt300 (by decide) h1_300))).trans
      h1_ops
  -- Step 3: hAssign dvWorkD (eC hpLo)
  have hLo_w : hpLo < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_trans hHp0 h01) hhp1_w
  obtain ⟨w3, r3, ev3, hr3, hw3_lt, h3_wd, hf3⟩ :=
    rd_assign_wd (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw1 hw2_lt hLo_w
      (rd_rem_use hb2)
  have hb3 := rd_rem_adv hb2 hr3
  have h3_hi : ∀ x, 300 ≤ x → w3 x = w2 x := fun x hx => hf3 x (rd_ge32 hx) (rd_ne_wd hx)
  have h3_lt1 : ∀ x, 300 ≤ x → x < hp1 → w3 x = w1 x := fun x hx hlt =>
    (h3_hi x hx).trans (hf2 x (rd_ge32 hx) (rd_notMem_300 rd_rr_lt300 hx) (Or.inl hlt))
  have h3_lt0 : ∀ x, 300 ≤ x → x < hp0 → w3 x = wm x := fun x hx hlt =>
    (h3_lt1 x hx (Nat.lt_of_lt_of_le hlt h01)).trans
      (hf1 x (rd_ge32 hx) (rd_notMem_300 rd_fg_lt300 hx) (Or.inl hlt))
  have hgeom3 : RaiseGeomMem w3 cf b hpLo hp0 := rd_geom_frame_wd hgeom2 h300 hf3
  have h3_fgm : FGMem w3 hp0 (laneCanonSlots cf.G b) (canonPosEquiv cf)
      (canonArcEquiv cf hd_pos) hpLo hp1 :=
    fgMem_mono hHp0 le_rfl (fgMem_frame h1_fg fun x hlo hhi =>
      h3_lt1 x (Nat.le_trans h0_300 hlo) hhi)
  have h3_opsArr : OpsArrMem w3 ops0 numV (canonPosEquiv cf) C hpLo hp1 := by
    have hf : OpsArrMem w3 ops0 numV (canonPosEquiv cf) C (ops0 + 4 * numV) hp0 :=
      opsArrMem_frame (sh := laneShape cf.G b) (canonPosEquiv cf) hopsArr0
        (fun x hlo hhi => h3_lt0 x (Nat.le_trans hops0_300 hlo) (Nat.lt_of_lt_of_le hhi hops0_end))
        (fun x hlo hhi => h3_lt0 x (Nat.le_trans hops0_300
          (Nat.le_trans (Nat.le_add_right ops0 (4 * numV)) hlo)) hhi)
    exact opsArrMem_mono (sh := laneShape cf.G b) (canonPosEquiv cf)
      (Nat.le_trans hLo_ops0 (Nat.le_add_right ops0 (4 * numV))) h01 hf
  let fhP := w2 dvWorkA
  let aiP := w2 dvWorkC
  let cV := canonPosEquiv cf
  let cA := canonArcEquiv cf hd_pos
  let cA' := canonArcEquiv cf' hd'_pos
  let fineList := refineFineList (sh := laneShape cf.G b)
    (canonRaiseFine cf m n L hmn hd hL) cA cA'
  have h3_fine : ∀ c, let fP := w3 (fhP + 2 * c.val)
      w3 (fhP + 2 * c.val + 1) = (fineList c).length ∧
      (0 < (fineList c).length → 300 ≤ fP ∧ fP + (fineList c).length ≤ hp2) ∧
      ∀ k : Fin (fineList c).length, w3 (fP + k.val) = ((fineList c)[k.val]'k.isLt).val := by
    intro c
    obtain ⟨hl, hrg, hk⟩ := h2_fine c
    have hc0 : w3 (fhP + 2 * c.val) = w2 (fhP + 2 * c.val) :=
      h3_hi _ (Nat.le_trans h2_wa3 (Nat.le_add_right _ _))
    have hc1 : w3 (fhP + 2 * c.val + 1) = w2 (fhP + 2 * c.val + 1) :=
      h3_hi _ (Nat.le_trans h2_wa3 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    dsimp only; rw [hc0, hc1]
    refine ⟨hl, hrg, fun k => ?_⟩
    have hfp3 : 300 ≤ w2 (fhP + 2 * c.val) := (hrg (Nat.zero_lt_of_lt k.isLt)).1
    exact (h3_hi _ (Nat.le_trans hfp3 (Nat.le_add_right _ _))).trans (hk k)
  let sh' := (laneShape cf.G b).refineShape (canonRaiseOld cf m n L hmn hd hL)
    (canonRaiseWidth cf m n L hmn hd hL b)
  have h3_arc : ∀ e, w3 (aiP + 3 * e.val) = (cV.symm (sh'.src (cA' e))).val ∧
      w3 (aiP + 3 * e.val + 1) = (cV.symm (sh'.dst (cA' e))).val ∧
      w3 (aiP + 3 * e.val + 2) = sh'.b (cA' e) := fun e => by
    obtain ⟨a0, a1, a2⟩ := h2_arc e
    have hb : 300 ≤ aiP + 3 * e.val := Nat.le_trans h2_wc3 (Nat.le_add_right _ _)
    exact ⟨(h3_hi _ hb).trans a0,
      (h3_hi _ (Nat.le_trans hb (Nat.le_add_right _ _))).trans a1,
      (h3_hi _ (Nat.le_trans hb (Nat.le_add_right _ _))).trans a2⟩
  -- Step 4: hBuildRefine
  obtain ⟨hOutL, hInL, hFSum⟩ := canonRaise_refine_obligations cf m n L hmn hd hL b cV cA cA'
  obtain ⟨hc1_ops, hc1_args, hc1_wires⟩ :=
    rd_c1_bounds m n L hmn heqLib hLibOK cf hd hL b C hSumOps hArgs
  have hdeg1 : ∀ v, S1.outDeg v = 2 ^ n ∧ S1.inDeg v = 2 ^ n :=
    canonRaise_refSlots_deg cf m n L hmn hd hL b
  have hdeg_sum1 : ∑ k : Fin numV, (S1.outDeg (cV k) + S1.inDeg (cV k)) =
      numV * (2 ^ n + 2 ^ n) := by
    simp_rw [fun k => (hdeg1 (cV k)).1, fun k => (hdeg1 (cV k)).2]
    simp [Finset.sum_const, smul_eq_mul]
  have hdeg_sum2 : ∑ k : Fin numV, 2 * (S1.outDeg (cV k) + S1.inDeg (cV k)) =
      numV * (2 * (2 ^ n + 2 ^ n)) := by
    simp_rw [fun k => (hdeg1 (cV k)).1, fun k => (hdeg1 (cV k)).2]
    simp [Finset.sum_const, smul_eq_mul]
  have hdeg_sum3 : ∑ k : Fin numV, (3 + 3 * (S1.outDeg (cV k) + S1.inDeg (cV k))) =
      numV * (3 + 3 * (2 ^ n + 2 ^ n)) := by
    simp_rw [fun k => (hdeg1 (cV k)).1, fun k => (hdeg1 (cV k)).2]
    simp [Finset.sum_const, smul_eq_mul]
  have hops1_words := rd_ops_words_le (fun k : Fin numV => C1.p (cV k)) (max maxArgs 2)
    (sumOps + 2 * (cf.G.numPos * 2 ^ n)) (fun k => hc1_args (cV k)) hc1_ops
  have hrf_hp_le : hp2 + (4 * numV + ∑ k : Fin numV, (S1.outDeg (cV k) + S1.inDeg (cV k))) +
      (4 + 5 * numV + 3 * (cf'.nX * 2 ^ cf'.G.L * cf'.G.d) + numV +
        2 * (cf'.nX * 2 ^ cf'.G.L * cf'.G.d) +
        ∑ k : Fin numV, 2 * (S1.outDeg (cV k) + S1.inDeg (cV k))) +
      (7 * numV + ∑ k : Fin numV, (3 + 3 * (S1.outDeg (cV k) + S1.inDeg (cV k)))) +
      (4 * numV + ∑ k : Fin numV,
        (7 * (C1.p (cV k)).ops.length + 2 * ((C1.p (cV k)).ops.map (·.argsLen)).sum)) ≤
      hp2 + rdRefHeapSz cf.G.numPos sumOps maxArgs n := by
    rw [hdeg_sum1, hdeg_sum2, hdeg_sum3]
    exact rd_ref_hp_le hnp.symm hA'_eq hops1_words
  have hrf_c : buildRefineCost numV (cf'.nX * 2 ^ cf'.G.L * cf'.G.d) (2 ^ m) (2 ^ (n - m))
      (2 ^ n) (∑ k : Fin numV, (C1.p (cV k)).ops.length) maxArgs w ≤
      buildRefineCost cf.G.numPos (cf.G.numPos * 2 ^ n) (2 ^ m) (2 ^ (n - m)) (2 ^ n)
        (sumOps + 2 * (cf.G.numPos * 2 ^ n)) maxArgs w := by
    refine (rd_ref_cost_mono hc1_ops).trans (le_of_eq ?_)
    dsimp only [numV]; rw [← hnp, hA'_eq]
  obtain ⟨w4, r4, ev4, hr4, h4_fgm, h4_ops3, h4_opse, h4_opsArr, h4_hplo, h4_hphi, hf4⟩ :=
    evalMemStmt_hBuildRefine (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw heqLib hLibOK C St1 cV cA cV cA' fineList (fun _ => rfl)
      hOutL hInL hFSum (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩)
      (fun vIdx => flatStep_refine_hCp (laneCanonSlots cf.G b)
        (canonRaiseOld cf m n L hmn hd hL) (canonRaiseWidth cf m n L hmn hd hL b)
        (canonRaiseFine cf m n L hmn hd hL) (canonRaiseFine_nodup cf m n L hmn hd hL)
        (canonRaiseFine_mem cf m n L hmn hd hL) (canonRaise_hsum cf m n L hmn hd hL b)
        lib 2 hLibOK cA cA' (cV vIdx) _)
      hw3_lt hp0 ops0 fhP aiP hpLo hp1 hp2 (2 ^ m) (2 ^ (n - m)) (2 ^ n) maxArgs
      hArgs hArgs_half h300 (Nat.le_trans hHp0 h01) h12
      hops0_300 (Nat.le_trans hops0_end h01)
      (fun _ => h2_wa3) h2_wae (fun _ => h2_wc3) h2_wce
      h3_fgm h3_opsArr h3_fine h3_arc
      (fun _ => ⟨le_of_eq hd, le_of_eq hd⟩)
      (fun c => le_of_eq (canonRaise_refineFineList_length cf m n L hmn hd hL b cA cA' c))
      (fun v => ⟨le_of_eq (hdeg1 v).1, le_of_eq (hdeg1 v).2⟩)
      h2m_half h2r_half h2n_half (hnp ▸ hV_half) (by rw [← hnp, hd]; exact hA_half)
      (hA'_eq.symm ▸ hA'_half)
      (fun v => Nat.lt_of_le_of_lt
        (le_of_eq (canonRaise_refSlots_nBits_eq cf m n L hmn hd hL b v))
        (rd_wire_lt (hnb0 v) (hMaxHid v) hWires_w).1)
      (fun v => Nat.lt_of_le_of_lt (le_of_eq (hc1_wires v))
        (rd_wire_lt (hnb0 v) (hMaxHid v) hWires_w).2.1)
      (Nat.lt_of_le_of_lt hrf_hp_le hhp2_ref_w)
      ((hf3 _ (by decide) (by decide)).trans h2_fg)
      ((hf3 _ (by decide) (by decide)).trans h2_ops)
      ((hf3 _ (by decide) (by decide)).trans h2_p2)
      ((hf3 _ (by decide) (by decide)).trans h2_td)
      (hf3 _ (by decide) (by decide))
      (hf3 _ (by decide) (by decide))
      h3_wd
      ((hf3 _ (by decide) (by decide)).trans h2_hp')
      (Nat.le_trans hrf_c (rd_rem_use1 hb3))
  have hw4_lt := (evalMemStmt_props w R A u Dc hw1 r3 _ w3 om w4 om r4 ev4 hw3_lt).2
  have h04 : hp0 ≤ w4 dvHeap := Nat.le_trans h02 h4_hplo
  have h14 : hp1 ≤ w4 dvHeap := Nat.le_trans h12 h4_hplo
  have hgeom4 : RaiseGeomMem w4 cf b hpLo (w4 dvHeap) :=
    raiseGeomMem_mono le_rfl h04
      (rd_geom_frame_clobs hgeom3 h300 h02 hHp0 rd_rf_lt300 rd_rf_keep_geom hf4)
  refine ⟨w4, r4,
    fun tail wf rf htail =>
      hMemStmt_seq_eq hw1 hwm ev1 (hMemStmt_seq_eq hw1 hw1_lt ev2
        (hMemStmt_seq_eq hw1 hw2_lt ev3 (hMemStmt_seq_eq hw1 hw3_lt ev4 htail))),
    rd_rem_adv1 hb3 (rd_rem_mono hrf_c hr4), hw4_lt, h04,
    hEnd_eq ▸ Nat.le_trans h4_hphi hrf_hp_le,
    hgeom4, h4_fgm, h4_ops3, h4_opse, h4_opsArr, fun x hx hnot hrg => ?_⟩
  obtain ⟨hn1, hn2, hn3, hn4⟩ := rd_notMem_s1 hnot
  exact (hf4 x hx hn4 (rd_rg_widen hrg h02 le_rfl)).trans
    ((hf3 x hx hn3).trans
      ((hf2 x hx hn2 (rd_rg_widen hrg h01 h4_hplo)).trans
        (hf1 x hx hn1 (rd_rg_widen hrg le_rfl h14))))

private lemma rd_stage2 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m n L : ℕ) (hmn : m ≤ n)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (cf : CanonCfg) (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L)
    (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {w4 om : ℕ → ℕ} (hw4 : ∀ a, w4 a < 2 ^ w)
    (hpLo hp4 sumOps maxArgs maxW maxHid : ℕ)
    (h300 : 300 ≤ hpLo) (hLo4 : hpLo ≤ hp4) (hHp4 : w4 dvHeap = hp4)
    (hGeom4 : RaiseGeomMem w4 cf b hpLo hp4)
    (hFG4 : FGMem w4 (w4 dvCurFg) (canonRaiseRefSlots cf m n L hmn hd hL b)
      (canonPosEquiv cf)
      (canonArcEquiv (canonRaiseCfg cf m n L hmn hd hL) (Nat.two_pow_pos n)) hpLo hp4)
    (hOps4_300 : 300 ≤ w4 dvCurOpsPtr)
    (hOps4_end : w4 dvCurOpsPtr + 4 * (cf.nX * 2 ^ cf.G.L) ≤ hp4)
    (hOpsArr4 : OpsArrMem w4 (w4 dvCurOpsPtr) (cf.nX * 2 ^ cf.G.L) (canonPosEquiv cf)
      (applyFlatStep
        (flatStep_refine (laneCanonSlots cf.G b) (canonRaiseOld cf m n L hmn hd hL)
          (canonRaiseWidth cf m n L hmn hd hL b) (canonRaiseFine cf m n L hmn hd hL)
          (canonRaiseFine_nodup cf m n L hmn hd hL) (canonRaiseFine_mem cf m n L hmn hd hL)
          (canonRaise_hsum cf m n L hmn hd hL b) lib 2 hLibOK) heqLib hLibOK C)
      (w4 dvCurOpsPtr + 4 * (cf.nX * 2 ^ cf.G.L)) hp4)
    (hSumOps : ∑ v : cf.G.Pos, (C.p v).ops.length ≤ sumOps)
    (hArgs : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hMaxW : ∀ e, b e ≤ maxW) (hMaxHid : ∀ v, (C.p v).numHid ≤ maxHid)
    (h2n_half : 2 ^ n < 2 ^ (w - 1)) (h2L_half : 2 ^ L < 2 ^ (w - 1))
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (hWires_w : 6 * 2 ^ m * maxW + maxHid < 2 ^ w)
    (hV_half : cf.G.numPos < 2 ^ (w - 1))
    (hA'_half : cf.G.numPos * 2 ^ n < 2 ^ (w - 1))
    (hEnd2 : hp4 + rdStage2HeapSz cf.G.numPos sumOps maxArgs n < 2 ^ w)
    {r4 : ℕ} (hrem : rdStage2Cost cf.G.numPos sumOps maxArgs n w ≤ r4) :
    let cf' := canonRaiseCfg cf m n L hmn hd hL
    let b' := canonRaiseWidth cf m n L hmn hd hL b
    ∃ w7 r7,
      evalMemStmt w R A u Dc
        (mSeqList [hBuildRaiseToLaneParams m n, hAssign dvWorkD (eC (min hpLo 300)),
          hBuildToLane]) w4 om r4 = some (w7, om, r7) ∧
      r4 - rdStage2Cost cf.G.numPos sumOps maxArgs n w ≤ r7 ∧
      (∀ a, w7 a < 2 ^ w) ∧
      hp4 ≤ w7 dvHeap ∧
      w7 dvHeap ≤ hp4 + rdStage2HeapSz cf.G.numPos sumOps maxArgs n ∧
      SymGraphMem w7 cf' b'
        (canonRaiseCompile m n L hmn lib 2 heqLib hLibOK cf ⟨hd, hL⟩ b C) hpLo ∧
      (∀ x, 32 ≤ x → x ∉ rdStage2Clobs → (x < hp4 ∨ w7 dvHeap ≤ x) → w7 x = w4 x) := by
  intro cf' b'
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  let numV := cf.nX * 2 ^ cf.G.L
  have hnp : cf.G.numPos = cf.nX * 2 ^ cf.G.L := canonCfg_numPos cf
  have hnp' : cf'.G.numPos = cf.G.numPos := canonRaiseGraph_numPos cf m n L hmn hd hL
  have hV'_eq : cf'.nX * 2 ^ cf'.G.L = cf.G.numPos := (canonCfg_numPos cf').symm.trans hnp'
  have hA'_eq : cf'.nX * 2 ^ cf'.G.L * cf'.G.d = cf.G.numPos * 2 ^ n := by
    change cf'.nX * 2 ^ cf'.G.L * 2 ^ n = cf.G.numPos * 2 ^ n; rw [hV'_eq]
  have hnX_le : cf.nX ≤ cf.G.numPos :=
    hnp.symm ▸ Nat.le_mul_of_pos_right cf.nX (Nat.two_pow_pos cf.G.L)
  have h2n_w : 2 ^ n < 2 ^ w := rd_lt_pow_of_half hw1 h2n_half
  have h2L_w : 2 ^ L < 2 ^ w := rd_lt_pow_of_half hw1 h2L_half
  have h4_300 : 300 ≤ hp4 := Nat.le_trans h300 hLo4
  have hnb0 : ∀ v : cf.G.Pos, (laneCanonSlots cf.G b).nBits v ≤ 2 * 2 ^ m * maxW := fun v =>
    (laneCanonSlots cf.G b).nBits_le_of (fun _ => le_of_eq hd) (fun _ => le_of_eq hd) hMaxW v
  let fg4 := w4 dvCurFg
  let ops4 := w4 dvCurOpsPtr
  let hp5 := hp4 + raiseToLaneParamsHeapSz cf.nX cf.G.numPos n
  have h45 : hp4 ≤ hp5 := Nat.le_add_right _ _
  have h5_300 : 300 ≤ hp5 := Nat.le_trans h4_300 h45
  have hhp5_tl_le : hp5 + rdTLHeapSz cf.G.numPos sumOps maxArgs n ≤
      hp4 + rdStage2HeapSz cf.G.numPos sumOps maxArgs n := by
    dsimp only [hp5, rdStage2HeapSz]
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add_right (rd_rtl_heap_mono hnX_le) _) hp4
  have hhp5_tl_w : hp5 + rdTLHeapSz cf.G.numPos sumOps maxArgs n < 2 ^ w :=
    Nat.lt_of_le_of_lt hhp5_tl_le hEnd2
  have hhp5_w : hp5 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hhp5_tl_w
  have hb4 := rd_rem_init hrem
  dsimp only [rdStage2Cost] at hb4
  -- Step 5: hBuildRaiseToLaneParams m n
  obtain ⟨w5, r5, ev5, hr5, hw5_lt, _, _, _, _, h5_gr, _, h5_hp, h5_geom,
      h5_wa3, h5_wae, h5_wb3, h5_wbe, h5_ov, h5_atl, hf5⟩ :=
    evalMemStmt_hBuildRaiseToLaneParams (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      (rem := r4) hw cf m n L hmn hd hL b hw4 hpLo hp4 h300 h2n_w h2L_w hGeom4 hHp4
      (by rw [← hnp]; exact hhp5_w)
      (by rw [← hnp]; exact rd_rem_use hb4)
  have hr5' : r4 - raiseToLaneParamsCost cf.G.numPos n w ≤ r5 := by rw [hnp]; exact hr5
  have hb5 := rd_rem_adv hb4 hr5'
  have h5_hp' : w5 dvHeap = hp5 := by rw [h5_hp, ← hnp]
  rw [h5_hp'] at h5_geom h5_wae h5_wbe hf5
  have h5_fg : w5 dvCurFg = fg4 :=
    hf5 _ (by decide) rd_rtl_keep.1 (Or.inl (rd_lt300 (by decide) h4_300))
  have h5_ops : w5 dvCurOpsPtr = ops4 :=
    hf5 _ (by decide) rd_rtl_keep.2 (Or.inl (rd_lt300 (by decide) h4_300))
  -- Step 6: hAssign dvWorkD (eC (min hpLo 300))
  have hmin_eq : min hpLo 300 = 300 := Nat.min_eq_right h300
  have hmin_w : min hpLo 300 < 2 ^ w := by
    rw [hmin_eq]; exact Nat.lt_of_le_of_lt h5_300 hhp5_w
  obtain ⟨w6, r6, ev6, hr6, hw6_lt, h6_wd, hf6⟩ :=
    rd_assign_wd (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw1 hw5_lt hmin_w
      (rd_rem_use hb5)
  have hb6 := rd_rem_adv hb5 hr6
  have h6_hi : ∀ x, 300 ≤ x → w6 x = w5 x := fun x hx => hf6 x (rd_ge32 hx) (rd_ne_wd hx)
  have h6_lt4 : ∀ x, 300 ≤ x → x < hp4 → w6 x = w4 x := fun x hx hlt =>
    (h6_hi x hx).trans (hf5 x (rd_ge32 hx) (rd_notMem_300 rd_rtl_lt300 hx) (Or.inl hlt))
  have h6_geom : RaiseGeomMem w6 cf' b' 300 hp5 :=
    raiseGeomMem_mono h300 le_rfl (rd_geom_frame_wd h5_geom h300 hf6)
  let S1 := canonRaiseRefSlots cf m n L hmn hd hL b
  let cV := canonPosEquiv cf
  let hd'_pos : 0 < cf'.G.d := Nat.two_pow_pos n
  let cA' := canonArcEquiv cf' hd'_pos
  let ePos := canonRaisePosEquiv cf m n L hmn hd hL
  let St1 := flatStep_refine (laneCanonSlots cf.G b) (canonRaiseOld cf m n L hmn hd hL)
    b' (canonRaiseFine cf m n L hmn hd hL) (canonRaiseFine_nodup cf m n L hmn hd hL)
    (canonRaiseFine_mem cf m n L hmn hd hL) (canonRaise_hsum cf m n L hmn hd hL b) lib 2 hLibOK
  let C1 := applyFlatStep St1 heqLib hLibOK C
  let St2 := flatStep_toLane S1 cf'.G ePos (Equiv.refl cf'.G.Arc)
    (fun e => canonRaise_hsrc cf m n L hmn hd hL b e)
    (fun e => canonRaise_hdst cf m n L hmn hd hL b e) lib 2 hLibOK
  let C2 := applyFlatStep St2 heqLib hLibOK C1
  have h6_fgm : FGMem w6 fg4 S1 cV cA' 300 hp4 :=
    fgMem_mono h300 le_rfl (fgMem_frame hFG4 fun x hlo hhi =>
      h6_lt4 x (Nat.le_trans h300 hlo) hhi)
  let sh' := (laneShape cf.G b).refineShape (canonRaiseOld cf m n L hmn hd hL) b'
  have h6_opsArr : OpsArrMem w6 ops4 numV cV C1 300 hp4 := by
    have hf : OpsArrMem w6 ops4 numV cV C1 (ops4 + 4 * numV) hp4 :=
      opsArrMem_frame (sh := sh') cV hOpsArr4
        (fun x hlo hhi => h6_lt4 x (Nat.le_trans hOps4_300 hlo)
          (Nat.lt_of_lt_of_le hhi hOps4_end))
        (fun x hlo hhi => h6_lt4 x (Nat.le_trans hOps4_300
          (Nat.le_trans (Nat.le_add_right ops4 (4 * numV)) hlo)) hhi)
    exact opsArrMem_mono (sh := sh') cV
      (Nat.le_trans hOps4_300 (Nat.le_add_right ops4 (4 * numV))) le_rfl hf
  let ovP := w5 dvWorkA
  let atlP := w5 dvWorkB
  have h6_ov : ∀ k : Fin (cf'.nX * 2 ^ cf'.G.L),
      w6 (ovP + k.val) = (cV.symm (ePos.symm (canonPosEquiv cf' k))).val := fun k =>
    (h6_hi _ (Nat.le_trans h5_wa3 (Nat.le_add_right _ _))).trans (h5_ov k)
  have h6_atl : ∀ e, let f := (Equiv.refl cf'.G.Arc) (cA' e)
      w6 (atlP + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc f)).val ∧
      w6 (atlP + 4 * e.val + 1) = f.1.2.val ∧
      w6 (atlP + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst f)).val ∧
      w6 (atlP + 4 * e.val + 3) = (cf'.G.inSlot f.1).val := fun e => by
    obtain ⟨a0, a1, a2, a3⟩ := h5_atl e
    have hb : 300 ≤ atlP + 4 * e.val := Nat.le_trans h5_wb3 (Nat.le_add_right _ _)
    exact ⟨(h6_hi _ hb).trans a0,
      (h6_hi _ (Nat.le_trans hb (Nat.le_add_right _ _))).trans a1,
      (h6_hi _ (Nat.le_trans hb (Nat.le_add_right _ _))).trans a2,
      (h6_hi _ (Nat.le_trans hb (Nat.le_add_right _ _))).trans a3⟩
  -- Step 7: hBuildToLane (with lower bound 300, then restore hpLo ≤ dvCurGraph)
  have hc1_args := (rd_c1_bounds m n L hmn heqLib hLibOK cf hd hL b C hSumOps hArgs).2.1
  obtain ⟨hc2_ops, hc2_args, hc2_wires⟩ :=
    rd_c2_bounds m n L hmn heqLib hLibOK cf hd hL b C hSumOps hArgs
  have hdeg1 : ∀ v, S1.outDeg v = 2 ^ n ∧ S1.inDeg v = 2 ^ n :=
    canonRaise_refSlots_deg cf m n L hmn hd hL b
  have hdeg_sum : ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
      (3 * (S1.outDeg (ePos.symm (canonPosEquiv cf' k)) +
        S1.inDeg (ePos.symm (canonPosEquiv cf' k))) + 3) =
      (cf'.nX * 2 ^ cf'.G.L) * (3 * (2 ^ n + 2 ^ n) + 3) := by
    simp_rw [fun k => (hdeg1 (ePos.symm (canonPosEquiv cf' k))).1,
      fun k => (hdeg1 (ePos.symm (canonPosEquiv cf' k))).2]
    simp [Finset.sum_const, smul_eq_mul]
  have hops2_words := rd_ops_words_le
    (fun k : Fin (cf'.nX * 2 ^ cf'.G.L) => C2.p (canonPosEquiv cf' k)) (max maxArgs 2)
    (sumOps + 4 * (cf.G.numPos * 2 ^ n)) (fun k => hc2_args (canonPosEquiv cf' k)) hc2_ops
  have htl_hp_le : hp5 +
      (fgFromSymGraphHeapSz cf'.G.numPos cf'.G.d + cf'.G.numPos +
        2 * (cf'.nX * 2 ^ cf'.G.L * cf'.G.d)) +
      (7 * cf'.G.numPos + ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
        (3 * (S1.outDeg (ePos.symm (canonPosEquiv cf' k)) +
          S1.inDeg (ePos.symm (canonPosEquiv cf' k))) + 3)) +
      (4 * cf'.G.numPos + ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
        (7 * (C2.p (canonPosEquiv cf' k)).ops.length +
          2 * ((C2.p (canonPosEquiv cf' k)).ops.map (·.argsLen)).sum)) ≤
      hp5 + rdTLHeapSz cf.G.numPos sumOps maxArgs n := by
    rw [hdeg_sum]
    exact rd_tl_hp_le hnp' hV'_eq hA'_eq hops2_words
  have hbtl_c : buildToLaneCost (cf'.nX * 2 ^ cf'.G.L * cf'.G.d) cf'.nX cf'.G.numPos cf'.G.d
      (2 ^ n) (∑ k : Fin (cf'.nX * 2 ^ cf'.G.L), (C2.p (canonPosEquiv cf' k)).ops.length)
      (max maxArgs 2) w ≤
      buildToLaneCost (cf.G.numPos * 2 ^ n) cf.G.numPos cf.G.numPos (2 ^ n) (2 ^ n)
        (sumOps + 4 * (cf.G.numPos * 2 ^ n)) (max maxArgs 2) w := by
    change buildToLaneCost _ cf.nX cf'.G.numPos (2 ^ n) _ _ _ _ ≤ _
    rw [hA'_eq, hnp']
    exact rd_btl_cost_mono hnX_le hc2_ops
  have hF' := canonRaise_hF' cf m n L hmn hd hL b F
  obtain ⟨w7, r7, ev7, hr7, h7_sym, _, _, h7_hplo, h7_hphi, hf7⟩ :=
    evalMemStmt_hBuildToLane (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf' hd'_pos S1 ePos (Equiv.refl cf'.G.Arc)
      (fun e => canonRaise_hsrc cf m n L hmn hd hL b e)
      (fun e => canonRaise_hdst cf m n L hmn hd hL b e)
      heqLib hLibOK C1 hF' cV cA' hw6_lt
      fg4 ops4 ovP atlP 300 hp4 hp5 (2 ^ n) (max maxArgs 2)
      hc1_args (max_lt hArgs_half (rd_two_lt_half hw))
      le_rfl h4_300 h45 hOps4_300 hOps4_end h5_wa3 h5_wae (fun _ => h5_wb3) h5_wbe
      h6_geom h6_fgm h6_opsArr h6_ov h6_atl
      (fun v => ⟨le_of_eq (hdeg1 v).1, le_of_eq (hdeg1 v).2⟩)
      h2n_half (hnp ▸ hV_half) (hA'_eq.symm ▸ hA'_half)
      h2n_half h2L_half (hnp'.symm ▸ hV_half)
      (fun p => Nat.lt_of_le_of_lt
        (le_of_eq (canonRaise_newSlots_nBits_eq cf m n L hmn hd hL b p))
        (rd_wire_lt (hnb0 (ePos.symm p)) (hMaxHid (ePos.symm p)) hWires_w).1)
      (fun p => Nat.lt_of_le_of_lt (le_of_eq (hc2_wires p))
        (rd_wire_lt (hnb0 (ePos.symm p)) (hMaxHid (ePos.symm p)) hWires_w).2.2)
      (Nat.lt_of_le_of_lt htl_hp_le hhp5_tl_w)
      ((hf6 _ (by decide) (by decide)).trans h5_fg)
      ((hf6 _ (by decide) (by decide)).trans h5_ops)
      (hf6 _ (by decide) (by decide))
      (hf6 _ (by decide) (by decide))
      (h6_wd.trans hmin_eq)
      ((hf6 _ (by decide) (by decide)).trans h5_hp')
      (Nat.le_trans hbtl_c (rd_rem_use1 hb6))
  have hw7_lt := (evalMemStmt_props w R A u Dc hw1 r6 _ w6 om w7 om r7 ev7 hw6_lt).2
  have h7_gr : w7 dvCurGraph = hp4 :=
    (hf7 _ (by decide) rd_btl_keep_graph (Or.inl (rd_lt300 (by decide) h5_300))).trans
      ((hf6 _ (by decide) (by decide)).trans h5_gr)
  rcases h7_sym with ⟨s1, s2, s3, s4, _, s6, s7, s8, s9, s10, s11⟩
  have h7_sym' : SymGraphMem w7 cf' b'
      (canonRaiseCompile m n L hmn lib 2 heqLib hLibOK cf ⟨hd, hL⟩ b C) hpLo :=
    ⟨s1, s2, s3, s4, h7_gr.symm ▸ hLo4, s6, s7, s8, s9, s10, s11⟩
  refine ⟨w7, r7,
    hMemStmt_seq_eq hw1 hw4 ev5 (hMemStmt_seq_eq hw1 hw5_lt ev6 ev7),
    rd_rem_adv1 hb6 (rd_rem_mono hbtl_c hr7), hw7_lt,
    Nat.le_trans h45 h7_hplo,
    Nat.le_trans (Nat.le_trans h7_hphi htl_hp_le) hhp5_tl_le,
    h7_sym', fun x hx hnot hrg => ?_⟩
  obtain ⟨hn5, hn6, hn7⟩ := rd_notMem_s2 hnot
  exact (hf7 x hx hn7 (rd_rg_widen hrg h45 le_rfl)).trans
    ((hf6 x hx hn6).trans (hf5 x hx hn5 (rd_rg_widen hrg le_rfl h7_hplo)))

/-! ### Main correctness theorem -/

/-- Correctness, fuel bound, heap bound, and frame theorem for `hRunCanonRaise m n hpLo`,
producing `SymGraphMem` for `canonRaiseCompile` (matching `canonRaiseSymStep.compile` at
`libEq = 2`). -/
lemma evalMemStmt_hRunCanonRaise {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m n L : ℕ) (hmn : m ≤ n)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (cf : CanonCfg) (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L)
    (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hpLo hp0 sumOps maxArgs maxW maxHid : ℕ)
    (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hS : SymGraphMem wm cf b C hpLo) (hHp : wm dvHeap = hp0)
    (hSumOps : ∑ v : cf.G.Pos, (C.p v).ops.length ≤ sumOps)
    (hArgs : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hMaxW : ∀ e, b e ≤ maxW)
    (hMaxHid : ∀ v, (C.p v).numHid ≤ maxHid)
    (h2n_half : 2 ^ n < 2 ^ (w - 1))
    (h2L_half : 2 ^ L < 2 ^ (w - 1))
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (hWires_w : 6 * 2 ^ m * maxW + maxHid < 2 ^ w)
    (hEnd : hp0 + runCanonRaiseHeapSz cf.G.numPos sumOps maxArgs m n < 2 ^ w)
    {rem : ℕ}
    (hrem : runCanonRaiseCost cf.G.numPos sumOps maxArgs m n w ≤ rem) :
    let cf' := canonRaiseCfg cf m n L hmn hd hL
    let b' := canonRaiseWidth cf m n L hmn hd hL b
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hRunCanonRaise m n hpLo) wm om rem = some (wm', om, rem') ∧
      rem - runCanonRaiseCost cf.G.numPos sumOps maxArgs m n w ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      hp0 ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hp0 + runCanonRaiseHeapSz cf.G.numPos sumOps maxArgs m n ∧
      SymGraphMem wm' cf' b'
        (canonRaiseCompile m n L hmn lib 2 heqLib hLibOK cf ⟨hd, hL⟩ b C) hpLo ∧
      (∀ x, 32 ≤ x → x ∉ runCanonRaiseClobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro cf' b'
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  obtain ⟨hV_half, hA_half, hA'_half⟩ := rd_heap_halves hw1 hEnd
  have hsplit := rd_heap_split cf.G.numPos sumOps maxArgs m n
  have hEnd12 : hp0 + rdStage1HeapSz cf.G.numPos sumOps maxArgs m n +
      rdStage2HeapSz cf.G.numPos sumOps maxArgs n =
      hp0 + runCanonRaiseHeapSz cf.G.numPos sumOps maxArgs m n := by
    rw [Nat.add_assoc, hsplit]
  have hEnd1 : hp0 + rdStage1HeapSz cf.G.numPos sumOps maxArgs m n < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hEnd12.symm ▸ hEnd)
  have hcs := rd_cost_split cf.G.numPos sumOps maxArgs m n w
  have hb0 : (rem - runCanonRaiseCost cf.G.numPos sumOps maxArgs m n w) +
      (rdStage1Cost cf.G.numPos sumOps maxArgs m n w +
        rdStage2Cost cf.G.numPos sumOps maxArgs n w) ≤ rem :=
    Nat.le_trans (Nat.add_le_add_left hcs _) (rd_rem_init hrem)
  obtain ⟨w4, r4, ev14, hr14, hw4, h04, h4_hi, hGeom4, hFG4, hOps4_3, hOps4_e, hOpsArr4, hf14⟩ :=
    rd_stage1 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw m n L hmn heqLib hLibOK cf hd hL b C hwm hpLo hp0 sumOps maxArgs maxW maxHid
      h300 hHp0 hS hHp hSumOps hArgs hMaxW hMaxHid h2n_half h2L_half hArgs_half hWires_w
      hV_half hA_half hA'_half hEnd1 (rd_rem_use hb0)
  have hb4 := rd_rem_adv hb0 hr14
  have hEnd2_le : w4 dvHeap + rdStage2HeapSz cf.G.numPos sumOps maxArgs n ≤
      hp0 + runCanonRaiseHeapSz cf.G.numPos sumOps maxArgs m n :=
    hEnd12 ▸ Nat.add_le_add_right h4_hi _
  obtain ⟨w7, r7, ev57, hr57, hw7, h47, h7_hi, hSym7, hf57⟩ :=
    rd_stage2 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw m n L hmn heqLib hLibOK cf hd hL b C hw4 hpLo (w4 dvHeap) sumOps maxArgs maxW maxHid
      h300 (Nat.le_trans hHp0 h04) rfl hGeom4 hFG4 hOps4_3 hOps4_e hOpsArr4
      hSumOps hArgs hMaxW hMaxHid h2n_half h2L_half hArgs_half hWires_w
      hV_half hA'_half (Nat.lt_of_le_of_lt hEnd2_le hEnd) (rd_rem_use1 hb4)
  refine ⟨w7, r7, ev14 _ w7 r7 ev57, rd_rem_adv1 hb4 hr57, hw7,
    Nat.le_trans h04 h47, Nat.le_trans h7_hi hEnd2_le, hSym7, fun x hx hnot hrg => ?_⟩
  obtain ⟨hs1, hs2⟩ := rd_notMem_all hnot
  exact (hf57 x hx hs2 (rd_rg_widen hrg h04 le_rfl)).trans
    (hf14 x hx hs1 (rd_rg_widen hrg le_rfl h47))

end MemStmtDiag

end Superlinear.CompressionBridge
