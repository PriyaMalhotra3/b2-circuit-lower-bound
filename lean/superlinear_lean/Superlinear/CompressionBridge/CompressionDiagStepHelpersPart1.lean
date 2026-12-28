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

public import Superlinear.CompressionBridge.CompressionDiagExecPart1
public import Superlinear.CompressionBridge.CompressionDiagStepHelpersBase

/-!
# Compression-to-Diag `hRunExecFlatStep` and `hAllocAndRunExecFlatStep` (`§4B.3b.1b`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

private lemma shp1_ev_var {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [← h]; rfl

private lemma shp1_sub_le {a b c : ℕ} (h : a - b ≤ c) : a ≤ c + b :=
  Nat.sub_le_iff_le_add.mp h

private lemma shp1_sub_of_le {a b c : ℕ} (h : a ≤ c + b) : a - b ≤ c :=
  Nat.sub_le_iff_le_add.mpr h

private lemma shp1_not_mem_300 {l : List ℕ} {x : ℕ} (hl : ∀ y ∈ l, y < 300) (hx : 300 ≤ x) :
    x ∉ l := fun h => by have := hl x h; omega

private lemma shp1_not_mem_sub {l1 l2 : List ℕ} {x : ℕ} (hs : ∀ y ∈ l1, y ∈ l2) (hx : x ∉ l2) :
    x ∉ l1 := fun h => hx (hs x h)

private lemma shp1_ne_of_not_mem {l : List ℕ} {x s : ℕ} (hs : s ∈ l) (hx : x ∉ l) :
    x ≠ s := fun h => hx (h ▸ hs)

def hRunExecFlatStep : MemStmt :=
  mSeqList
    [ hAssign dvP0 (eV dvCurOpsPtr),
      hAssign dvP1 (eV dvDescPtr),
      hAssign dvP3 (eV dvHeap),
      hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 4) (eV dvP2))),
      hExecFlatStep (eC 2),
      hAssign dvCurOpsPtr (eV dvP3) ]

lemma hRunExecFlatStep_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    hRunExecFlatStep.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvP0 _ (by dsimp [dvP0]; omega) h32 (by decide)
      (by dsimp [HExpr.VarsIn, dvCurOpsPtr]; omega)
  · exact hAssign_allSlotsLt w dvP1 _ (by dsimp [dvP1]; omega) h32 (by decide)
      (by dsimp [HExpr.VarsIn, dvDescPtr]; omega)
  · exact hAssign_allSlotsLt w dvP3 _ (by dsimp [dvP3]; omega) h32 (by decide)
      (by dsimp [HExpr.VarsIn, dvHeap]; omega)
  · exact hAssign_allSlotsLt w dvHeap _ (by dsimp [dvHeap]; omega) h32 (by decide)
      ⟨by dsimp [HExpr.VarsIn, dvHeap]; omega, ⟨trivial, by dsimp [HExpr.VarsIn, dvP2]; omega⟩⟩
  · exact hExecFlatStep_allSlotsLt w (eC 2) h32 (by omega) (by decide) trivial
  · exact hAssign_allSlotsLt w dvCurOpsPtr _ (by dsimp [dvCurOpsPtr]; omega) h32 (by decide)
      (by dsimp [HExpr.VarsIn, dvP3]; omega)

lemma hRunExecFlatStep_maxConst {Bnd : ℕ} (h8 : 8 ≤ Bnd) :
    hRunExecFlatStep.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · exact hExecFlatStep_maxConst (eC 2) (by omega) (by simp [HExpr.maxConst]; omega)
  · simp [hAssign_maxConst, HExpr.maxConst]; omega

lemma hRunExecFlatStep_noStoreOut : hRunExecFlatStep.NoStoreOut = true := by
  dsimp only [hRunExecFlatStep, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut,
    hExecFlatStep_noStoreOut, and_self]

def runExecFlatStepCost (numW sumCh sumNextOps maxArgs w : ℕ) : ℕ :=
  450 + 100 * w + execFlatStepCost numW sumCh sumNextOps maxArgs w (eC 2)

lemma evalMemStmt_hRunExecFlatStep {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F : sh.Factors} (C : CanonSymFactors S F lib)
    (St : FlatStep D S S' lib 2)
    {numV numW : ℕ} (oldCV : Fin numV ≃ sh.Pos) (cW : Fin numW ≃ sh'.Pos)
    (srcOpsPtr descPtr hpLo midHp maxArgs : ℕ)
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hArgsK : ∀ w', ∀ op ∈ (St.pK w').ops, op.argsLen ≤ maxArgs)
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (h32_lo : 300 ≤ hpLo) (hLoMid : hpLo ≤ midHp)
    (h32_src : 300 ≤ srcOpsPtr) (hSrcEnd : srcOpsPtr + 4 * numV ≤ midHp)
    (h32_desc : 300 ≤ descPtr) (hDescEnd : descPtr + 7 * numW ≤ midHp)
    {wm om : ℕ → ℕ}
    (hOpsArr : OpsArrMem wm srcOpsPtr numV oldCV C hpLo midHp)
    (hDesc : StepDescMem wm descPtr numW St oldCV cW hpLo midHp)
    (hNumW_w : numW < 2 ^ w)
    (hWires : ∀ w', ((applyFlatStep St heqLib hLibOK C).p w').numIn +
      ((applyFlatStep St heqLib hLibOK C).p w').numHid < 2 ^ w)
    (hHpEnd : midHp + 4 * numW + ∑ wIdx : Fin numW,
      (7 * ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.length +
        2 * (((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.map (·.argsLen)).sum) < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hSrc : wm dvCurOpsPtr = srcOpsPtr) (hDescP : wm dvDescPtr = descPtr)
    (hP2 : wm dvP2 = numW) (hHp : wm dvHeap = midHp)
    {rem : ℕ} (hrem : runExecFlatStepCost numW
      (∑ wIdx : Fin numW, (St.children (cW wIdx)).length)
      (∑ wIdx : Fin numW, ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.length)
      maxArgs w ≤ rem) :
    let Cnext := applyFlatStep St heqLib hLibOK C
    ∃ wm' rem',
      evalMemStmt w R A u Dc hRunExecFlatStep wm om rem = some (wm', om, rem') ∧
      rem - runExecFlatStepCost numW (∑ wIdx : Fin numW, (St.children (cW wIdx)).length)
        (∑ wIdx : Fin numW, (Cnext.p (cW wIdx)).ops.length) maxArgs w ≤ rem' ∧
      wm' dvCurOpsPtr = midHp ∧
      midHp + 4 * numW ≤ wm' dvHeap ∧
      wm' dvHeap ≤ midHp + 4 * numW + ∑ wIdx : Fin numW,
        (7 * (Cnext.p (cW wIdx)).ops.length + 2 * ((Cnext.p (cW wIdx)).ops.map (·.argsLen)).sum) ∧
      OpsArrMem wm' (wm' dvCurOpsPtr) numW cW Cnext (midHp + 4 * numW) (wm' dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ [dvP0, dvP1, dvP3, dvCurOpsPtr] → x ∉ execFlatStepClobs →
        (x < midHp ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro Cnext
  have h512 : 512 ≤ 2 ^ w := by
    calc 512 = 2 ^ 9 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h2_w : 2 < 2 ^ w := by omega
  have h4_w : 4 < 2 ^ w := by omega
  have hhpStart_w : midHp + 4 * numW < 2 ^ w := by omega
  let ec := execFlatStepCost numW (∑ wIdx : Fin numW, (St.children (cW wIdx)).length)
    (∑ wIdx : Fin numW, (Cnext.p (cW wIdx)).ops.length) maxArgs w (eC 2)
  have hrem0 : 450 + 100 * w + ec ≤ rem := hrem
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1_lt, hv1, hfr1⟩ := hDoAssign
    (R := R) (A := A) (u := u) (Dc := Dc) (dst := dvP0) (e := eV dvCurOpsPtr)
    (om := om) (rem := rem) (by omega) (by decide)
    (by dsimp [HExpr.VarsIn, dvCurOpsPtr]; omega) hwm trivial (shp1_ev_var hSrc)
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem1; have a1 := shp1_sub_le hrem1
  have h1_d : wm1 dvDescPtr = descPtr := (hfr1 _ (by decide) (by decide)).trans hDescP
  have h1_hp : wm1 dvHeap = midHp := (hfr1 _ (by decide) (by decide)).trans hHp
  have h1_p2 : wm1 dvP2 = numW := (hfr1 _ (by decide) (by decide)).trans hP2
  obtain ⟨wm2, rem2, hev2, hrem2, hwm2_lt, hv2, hfr2⟩ := hDoAssign
    (R := R) (A := A) (u := u) (Dc := Dc) (dst := dvP1) (e := eV dvDescPtr)
    (om := om) (rem := rem1) (by omega) (by decide)
    (by dsimp [HExpr.VarsIn, dvDescPtr]; omega) hwm1_lt trivial (shp1_ev_var h1_d)
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem2; have a2 := shp1_sub_le hrem2
  have h2_hp : wm2 dvHeap = midHp := (hfr2 _ (by decide) (by decide)).trans h1_hp
  have h2_p2 : wm2 dvP2 = numW := (hfr2 _ (by decide) (by decide)).trans h1_p2
  have h2_p0 : wm2 dvP0 = srcOpsPtr := (hfr2 _ (by decide) (by decide)).trans hv1
  obtain ⟨wm3, rem3, hev3, hrem3, hwm3_lt, hv3, hfr3⟩ := hDoAssign
    (R := R) (A := A) (u := u) (Dc := Dc) (dst := dvP3) (e := eV dvHeap)
    (om := om) (rem := rem2) (by omega) (by decide)
    (by dsimp [HExpr.VarsIn, dvHeap]; omega) hwm2_lt trivial (shp1_ev_var h2_hp)
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem3; have a3 := shp1_sub_le hrem3
  have h3_hp : wm3 dvHeap = midHp := (hfr3 _ (by decide) (by decide)).trans h2_hp
  have h3_p2 : wm3 dvP2 = numW := (hfr3 _ (by decide) (by decide)).trans h2_p2
  have h3_p0 : wm3 dvP0 = srcOpsPtr := (hfr3 _ (by decide) (by decide)).trans h2_p0
  have h3_p1 : wm3 dvP1 = descPtr := (hfr3 _ (by decide) (by decide)).trans hv2
  have he_hp4 : evalHExpr w R A Dc wm3 (eAdd (eV dvHeap) (eMul (eC 4) (eV dvP2))) =
      some (midHp + 4 * numW) := by
    have hnw_half : numW < 2 ^ (w - 1) := by
      have hp2 : 2 ^ w = 2 * 2 ^ (w - 1) := by
        calc 2 ^ w = 2 ^ ((w - 1) + 1) := by congr 1; omega
          _ = 2 * 2 ^ (w - 1) := by rw [pow_succ']
      omega
    have hm := evalHExpr_mul (evalHExpr_const h4_w)
      (shp1_ev_var (w := w) (R := R) (A := A) (Dc := Dc) h3_p2) (by omega) hnw_half
    exact evalHExpr_add (shp1_ev_var h3_hp) hm hhpStart_w
  obtain ⟨wm4, rem4, hev4, hrem4, hwm4_lt, hv4, hfr4⟩ := hDoAssign
    (R := R) (A := A) (u := u) (Dc := Dc) (dst := dvHeap)
    (e := eAdd (eV dvHeap) (eMul (eC 4) (eV dvP2)))
    (om := om) (rem := rem3) (by omega) (by decide)
    ⟨by dsimp [HExpr.VarsIn, dvHeap]; omega, ⟨trivial, by dsimp [HExpr.VarsIn, dvP2]; omega⟩⟩
    hwm3_lt ⟨trivial, ⟨trivial, trivial⟩⟩ he_hp4
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem4; have a4 := shp1_sub_le hrem4
  have hfr04 : ∀ x, 32 ≤ x → x ∉ [dvP0, dvP1, dvP3, dvHeap] → wm4 x = wm x := fun x hx hnot =>
    (hfr4 x hx (shp1_ne_of_not_mem (by decide) hnot)).trans
      ((hfr3 x hx (shp1_ne_of_not_mem (by decide) hnot)).trans
        ((hfr2 x hx (shp1_ne_of_not_mem (by decide) hnot)).trans
          (hfr1 x hx (shp1_ne_of_not_mem (by decide) hnot))))
  have hhi_eq : ∀ x, 300 ≤ x → wm4 x = wm x := fun x hx =>
    hfr04 x (by omega) (shp1_not_mem_300 (by decide) hx)
  have hOps4 : OpsArrMem wm4 srcOpsPtr numV oldCV C hpLo midHp :=
    opsArrMem_frame oldCV hOpsArr (fun x hx _ => hhi_eq x (le_trans h32_src hx))
      (fun x hx _ => hhi_eq x (le_trans h32_lo hx))
  have hDesc4 : StepDescMem wm4 descPtr numW St oldCV cW hpLo midHp :=
    stepDescMem_frame oldCV cW hDesc (fun x hx _ => hhi_eq x (le_trans h32_desc hx))
      (fun x hx _ => hhi_eq x (le_trans h32_lo hx))
  have h4_p0 : wm4 dvP0 = srcOpsPtr := (hfr4 _ (by decide) (by decide)).trans h3_p0
  have h4_p1 : wm4 dvP1 = descPtr := (hfr4 _ (by decide) (by decide)).trans h3_p1
  have h4_p2 : wm4 dvP2 = numW := (hfr4 _ (by decide) (by decide)).trans h3_p2
  have h4_p3 : wm4 dvP3 = midHp := (hfr4 _ (by decide) (by decide)).trans hv3
  obtain ⟨wm5, rem5, hev5, hrem5, h5_lo, h5_hi, h5_ops, h5_fr⟩ :=
    evalMemStmt_hExecFlatStep (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem4)
      hw (eC 2) 2 heqLib hLibOK C St oldCV cW srcOpsPtr descPtr midHp
      hpLo midHp (midHp + 4 * numW) maxArgs (by decide) trivial hArgsC hArgsK hArgs_half
      h32_lo hLoMid (by omega) h32_src (by omega) h32_desc (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl le_rfl) hOps4 hDesc4 hNumW_w hWires
      hHpEnd hwm4_lt h4_p0 h4_p1 h4_p2 h4_p3 hv4
      (fun _ _ => ⟨trivial, evalHExpr_const h2_w⟩)
      (by change ec ≤ rem4; omega)
  have a5 : rem4 ≤ rem5 + ec := shp1_sub_le hrem5
  have hwm5_lt := (evalMemStmt_props w R A u Dc (by omega) rem4 _ wm4 om wm5 om rem5 hev5
    hwm4_lt).2
  have h5_p3 : wm5 dvP3 = midHp :=
    (h5_fr dvP3 (by decide) (by decide)
      (Or.inl (by dsimp [dvP3]; omega)) (Or.inl (by dsimp [dvP3]; omega))).trans h4_p3
  obtain ⟨wm6, rem6, hev6, hrem6, _, hv6, hfr6⟩ := hDoAssign
    (R := R) (A := A) (u := u) (Dc := Dc) (dst := dvCurOpsPtr) (e := eV dvP3)
    (om := om) (rem := rem5) (by omega) (by decide)
    (by dsimp [HExpr.VarsIn, dvP3]; omega) hwm5_lt trivial (shp1_ev_var h5_p3)
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem6; have a6 := shp1_sub_le hrem6
  have hev16 : evalMemStmt w R A u Dc hRunExecFlatStep wm om rem = some (wm6, om, rem6) :=
    hMemStmt_seq_eq (by omega) hwm hev1 (hMemStmt_seq_eq (by omega) hwm1_lt hev2
      (hMemStmt_seq_eq (by omega) hwm2_lt hev3 (hMemStmt_seq_eq (by omega) hwm3_lt hev4
        (hMemStmt_seq_eq (by omega) hwm4_lt hev5 hev6))))
  have h6_hp : wm6 dvHeap = wm5 dvHeap := hfr6 _ (by decide) (by decide)
  have h6_ops : OpsArrMem wm6 (wm6 dvCurOpsPtr) numW cW Cnext (midHp + 4 * numW) (wm6 dvHeap) := by
    rw [hv6, h6_hp]
    exact opsArrMem_frame cW h5_ops
      (fun x _ _ => hfr6 x (by omega) (by dsimp [dvCurOpsPtr]; omega))
      (fun x _ _ => hfr6 x (by omega) (by dsimp [dvCurOpsPtr]; omega))
  refine ⟨wm6, rem6, hev16,
    shp1_sub_of_le (by
      change rem ≤ rem6 + (450 + 100 * w + ec)
      omega),
    hv6, h6_hp ▸ h5_lo, h6_hp ▸ h5_hi, h6_ops, ?_⟩
  intro x hx hn1 hn2 hrg
  have h6 := hfr6 x hx (shp1_ne_of_not_mem (by decide) hn1)
  have h5 := h5_fr x hx hn2
    (by rcases hrg with h | h
        · exact Or.inl h
        · exact Or.inr (by omega))
    (by rw [← h6_hp]; rcases hrg with h | h
        · exact Or.inl (by omega)
        · exact Or.inr h)
  have h04 := hfr04 x hx (fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact hn1 (by decide)
    · exact hn1 (by decide)
    · exact hn1 (by decide)
    · exact hn2 (by decide))
  rw [h6, h5, h04]


/-! #### §4B.3b.1b: Shared `UnitArc` Driver and Generic `flip` / `padZero` / `coarsen` / `toLane` -/

def hRunUnitArcStepAndExec : MemStmt :=
  mSeqList [buildUnitArcStepDesc, hRunExecFlatStep]

lemma hRunUnitArcStepAndExec_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w)
    (h294 : 294 ≤ 2 ^ w) : hRunUnitArcStepAndExec.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact buildUnitArcStepDesc_allSlotsLt w h32 h294
  · exact hRunExecFlatStep_allSlotsLt w h32 h294

lemma hRunUnitArcStepAndExec_maxConst {Bnd : ℕ} (h8 : 8 ≤ Bnd) :
    hRunUnitArcStepAndExec.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact buildUnitArcStepDesc_maxConst h8
  · exact hRunExecFlatStep_maxConst h8

lemma hRunUnitArcStepAndExec_noStoreOut :
    hRunUnitArcStepAndExec.NoStoreOut = true := by
  dsimp only [hRunUnitArcStepAndExec, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, buildUnitArcStepDesc_noStoreOut,
    hRunExecFlatStep_noStoreOut, and_self]

def runUnitArcStepAndExecCost (numW maxDeg sumNextOps maxArgs w : ℕ) : ℕ :=
  buildUnitArcStepDescCost numW maxDeg w +
    runExecFlatStepCost numW numW sumNextOps maxArgs w

def runUnitArcStepAndExecClobs : List ℕ :=
  buildUnitArcStepDescClobs ++ [dvP0, dvP1, dvP3, dvCurOpsPtr] ++ execFlatStepClobs

lemma evalMemStmt_hRunUnitArcStepAndExec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F : sh.Factors} (C : CanonSymFactors S F lib)
    (St : FlatStep D S S' lib 2)
    {numV numA numW : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cW : Fin numW ≃ sh'.Pos)
    (child : sh'.Pos → sh.Pos) (hπ : ∀ w', D.π (child w') = w')
    (tgtOut tgtIn : Fin numA → ℕ)
    (hCh : ∀ w', St.children w' = [⟨child w', hπ w'⟩])
    (hTau : ∀ w', St.τ w' = 0)
    (hPK : ∀ w', (St.pK w').numHid = 0 ∧ (St.pK w').ops = [])
    (hCp : ∀ w', St.copies w' ⟨0, by rw [hCh w']; simp⟩ =
      ((List.finRange (S.outDeg (child w'))).map fun i =>
        (S.outOff (child w') i, tgtOut (cA.symm (S.outSlots (child w') i).1),
          sh.b (S.outSlots (child w') i).1)) ++
      ((List.finRange (S.inDeg (child w'))).map fun i =>
        (S.inOff (child w') i, tgtIn (cA.symm (S.inSlots (child w') i).1),
          sh.b (S.inSlots (child w') i).1)))
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (oldFg opsPtr nBitsPtr oldVPtr tgtPtr hpLo mid1 hpInit maxDeg maxArgs : ℕ)
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (h32_lo : 300 ≤ hpLo) (hLoMid : hpLo ≤ mid1) (hMidInit : mid1 ≤ hpInit)
    (h32_src : 300 ≤ opsPtr) (hSrcEnd : opsPtr + 4 * numV ≤ mid1)
    (h32_nB : 300 ≤ nBitsPtr) (hnBEnd : nBitsPtr + numW ≤ hpInit)
    (h32_ov : 300 ≤ oldVPtr) (hovEnd : oldVPtr + numW ≤ hpInit)
    (h32_tgt : 300 ≤ tgtPtr) (htgtEnd : tgtPtr + 2 * numA ≤ hpInit)
    (hFG : FGMem wm oldFg S cV cA hpLo mid1)
    (hOpsArr : OpsArrMem wm opsPtr numV cV C hpLo mid1)
    (hnBits : ∀ k : Fin numW, wm (nBitsPtr + k.val) = S'.nBits (cW k))
    (hOldV : ∀ k : Fin numW, wm (oldVPtr + k.val) = (cV.symm (child (cW k))).val)
    (hTgt : ∀ e : Fin numA, wm (tgtPtr + 2 * e.val) = tgtOut e ∧
      wm (tgtPtr + 2 * e.val + 1) = tgtIn e)
    (hMaxDeg : ∀ v, S.outDeg v ≤ maxDeg ∧ S.inDeg v ≤ maxDeg)
    (hMaxDeg_half : maxDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hNumW_half : numW < 2 ^ (w - 1))
    (hWires : ∀ w', ((applyFlatStep St heqLib hLibOK C).p w').numIn +
      ((applyFlatStep St heqLib hLibOK C).p w').numHid < 2 ^ w)
    (hHpEnd : hpInit + (7 * numW +
        ∑ k : Fin numW, (3 * (S.outDeg (child (cW k)) + S.inDeg (child (cW k))) + 3)) +
      (4 * numW + ∑ wIdx : Fin numW,
        (7 * ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.length +
          2 * (((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.map (·.argsLen)).sum)) < 2 ^ w)
    (hFg : wm dvCurFg = oldFg) (hOps : wm dvCurOpsPtr = opsPtr) (hP2 : wm dvP2 = numW)
    (hWA : wm dvWorkA = nBitsPtr) (hWB : wm dvWorkB = oldVPtr)
    (hWC : wm dvWorkC = tgtPtr) (hWD : wm dvWorkD = hpLo) (hHp : wm dvHeap = hpInit)
    {rem : ℕ}
    (hrem : runUnitArcStepAndExecCost numW maxDeg
      (∑ wIdx : Fin numW, ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.length)
      maxArgs w ≤ rem) :
    let Cnext := applyFlatStep St heqLib hLibOK C
    let descSz := 7 * numW +
      ∑ k : Fin numW, (3 * (S.outDeg (child (cW k)) + S.inDeg (child (cW k))) + 3)
    ∃ wm' rem',
      evalMemStmt w R A u Dc hRunUnitArcStepAndExec wm om rem = some (wm', om, rem') ∧
      rem - runUnitArcStepAndExecCost numW maxDeg
        (∑ wIdx : Fin numW, (Cnext.p (cW wIdx)).ops.length) maxArgs w ≤ rem' ∧
      hpInit + 7 * numW ≤ wm' dvCurOpsPtr ∧
      wm' dvCurOpsPtr ≤ hpInit + descSz ∧
      wm' dvCurOpsPtr + 4 * numW ≤ wm' dvHeap ∧
      wm' dvHeap ≤ wm' dvCurOpsPtr + 4 * numW + ∑ wIdx : Fin numW,
        (7 * (Cnext.p (cW wIdx)).ops.length +
          2 * ((Cnext.p (cW wIdx)).ops.map (·.argsLen)).sum) ∧
      OpsArrMem wm' (wm' dvCurOpsPtr) numW cW Cnext (wm' dvCurOpsPtr + 4 * numW) (wm' dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ runUnitArcStepAndExecClobs →
        (x < hpInit ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro Cnext descSz
  have hnumW_w : numW < 2 ^ w :=
    lt_of_lt_of_le hNumW_half (Nat.pow_le_pow_right (by decide) (by omega))
  let rc := runExecFlatStepCost numW numW
    (∑ wIdx : Fin numW, (Cnext.p (cW wIdx)).ops.length) maxArgs w
  have hrem0 : buildUnitArcStepDescCost numW maxDeg w + rc ≤ rem := hrem
  obtain ⟨wm1, rem1, hev1, hrem1, h1_dp, h1_hp_lo, h1_hp_hi, h1_desc, hfr1⟩ :=
    evalMemStmt_buildUnitArcStepDesc (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := rem) hw cV cA cW child hπ tgtOut tgtIn hCh hTau hPK hCp hwm
      oldFg nBitsPtr oldVPtr tgtPtr hpLo mid1 hpInit maxDeg h32_lo hLoMid hMidInit h32_nB hnBEnd
      h32_ov hovEnd h32_tgt htgtEnd hFG hnBits hOldV hTgt hMaxDeg hMaxDeg_half hNumV_half
      hNumA_half hNumW_half (by omega) hFg hP2 hWA hWB hWC hWD hHp
      (by omega)
  have a1 := shp1_sub_le hrem1
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  set midHp := wm1 dvHeap
  have hfr1_lt : ∀ x, 32 ≤ x → x ∉ buildUnitArcStepDescClobs → x < hpInit → wm1 x = wm x :=
    fun x hx hn hlt => hfr1 x hx hn (Or.inl hlt)
  have h1_ops_reg : wm1 dvCurOpsPtr = opsPtr :=
    (hfr1_lt dvCurOpsPtr (by decide) (by decide) (by dsimp [dvCurOpsPtr]; omega)).trans hOps
  have h1_p2 : wm1 dvP2 = numW :=
    (hfr1_lt dvP2 (by decide) (by decide) (by dsimp [dvP2]; omega)).trans hP2
  have h1_ops_arr : OpsArrMem wm1 opsPtr numV cV C hpLo midHp := by
    refine opsArrMem_mono cV le_rfl (le_trans hMidInit (le_trans (Nat.le_add_right hpInit _)
      h1_hp_lo)) ?_
    exact opsArrMem_frame cV hOpsArr
      (fun x hlo hhi => hfr1_lt x (by omega)
        (shp1_not_mem_300 (by decide) (le_trans h32_src hlo)) (by omega))
      (fun x hlo hhi => hfr1_lt x (by omega)
        (shp1_not_mem_300 (by decide) (le_trans h32_lo hlo)) (by omega))
  have h1_sum_ch : ∑ wIdx : Fin numW, (St.children (cW wIdx)).length = numW := by
    simp [hCh]
  have hArgsK : ∀ w', ∀ op ∈ (St.pK w').ops, op.argsLen ≤ maxArgs := by
    intro w' op hop; simp [(hPK w').2] at hop
  obtain ⟨wm2, rem2, hev2, hrem2, h2_ops, h2_hp_lo, h2_hp_hi, h2_opsArr, hfr2⟩ :=
    evalMemStmt_hRunExecFlatStep (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := rem1) hw heqLib hLibOK C St cV cW opsPtr hpInit hpLo midHp maxArgs
      hArgsC hArgsK hArgs_half h32_lo (le_trans hLoMid (le_trans hMidInit
        (le_trans (Nat.le_add_right hpInit _) h1_hp_lo))) h32_src (by omega)
      (by omega) (by omega) h1_ops_arr h1_desc hnumW_w hWires
      (by omega) hwm1_lt h1_ops_reg
      h1_dp h1_p2 rfl (by rw [h1_sum_ch]; change rc ≤ rem1; omega)
  rw [h1_sum_ch] at hrem2
  have a2 : rem1 ≤ rem2 + rc := shp1_sub_le hrem2
  have hev_all : evalMemStmt w R A u Dc hRunUnitArcStepAndExec wm om rem = some (wm2, om, rem2) :=
    hMemStmt_seq_eq (by omega) hwm hev1 hev2
  refine ⟨wm2, rem2, hev_all,
    shp1_sub_of_le (by
      change rem ≤ rem2 + (buildUnitArcStepDescCost numW maxDeg w + rc)
      omega),
    by rw [h2_ops]; exact h1_hp_lo,
    by rw [h2_ops]; dsimp only [descSz]; rw [← Nat.add_assoc]; exact h1_hp_hi,
    by rw [h2_ops]; exact h2_hp_lo,
    by rw [h2_ops]; exact h2_hp_hi,
    by rw [h2_ops] at h2_opsArr ⊢; exact h2_opsArr, ?_⟩
  intro x hx hnot hrg
  have hx_not1 : x ∉ buildUnitArcStepDescClobs := shp1_not_mem_sub (by decide) hnot
  have hx_not2a : x ∉ [dvP0, dvP1, dvP3, dvCurOpsPtr] := shp1_not_mem_sub (by decide) hnot
  have hx_not2b : x ∉ execFlatStepClobs := shp1_not_mem_sub (by decide) hnot
  have hrg2 : x < midHp ∨ wm2 dvHeap ≤ x := by
    rcases hrg with h | h
    · exact Or.inl (lt_of_lt_of_le h (le_trans (Nat.le_add_right hpInit _) h1_hp_lo))
    · exact Or.inr h
  have hrg1 : x < hpInit ∨ midHp ≤ x := by
    rcases hrg with h | h
    · exact Or.inl h
    · exact Or.inr (le_trans (le_trans (Nat.le_add_right midHp _) h2_hp_lo) h)
  exact (hfr2 x hx hx_not2a hx_not2b hrg2).trans (hfr1 x hx hx_not1 hrg1)


def hAllocAndRunExecFlatStep (libEqE : HExpr) : MemStmt :=
  mSeqList
    [ hAssign dvP3 (eV dvHeap),
      hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 4) (eV dvP2))),
      hExecFlatStep libEqE,
      hAssign dvCurOpsPtr (eV dvP3) ]

lemma hAllocAndRunExecFlatStep_allSlotsLt (w : ℕ) (libEqE : HExpr)
    (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w)) :
    (hAllocAndRunExecFlatStep libEqE).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvP3 _ (by dsimp [dvP3]; omega) h32 (by decide)
      (by dsimp [HExpr.VarsIn, dvHeap]; omega)
  · exact hAssign_allSlotsLt w dvHeap _ (by dsimp [dvHeap]; omega) h32 (by decide)
      ⟨by dsimp [HExpr.VarsIn, dvHeap]; omega, ⟨trivial, by dsimp [HExpr.VarsIn, dvP2]; omega⟩⟩
  · exact hExecFlatStep_allSlotsLt w libEqE h32 (by omega) hdEq hvEq
  · exact hAssign_allSlotsLt w dvCurOpsPtr _ (by dsimp [dvCurOpsPtr]; omega) h32 (by decide)
      (by dsimp [HExpr.VarsIn, dvP3]; omega)

lemma hAllocAndRunExecFlatStep_maxConst {Bnd : ℕ} {libEqE : HExpr}
    (h8 : 8 ≤ Bnd) (hm : libEqE.maxConst < Bnd) :
    (hAllocAndRunExecFlatStep libEqE).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · exact hExecFlatStep_maxConst libEqE h8 hm
  · simp [hAssign_maxConst, HExpr.maxConst]; omega

lemma hAllocAndRunExecFlatStep_noStoreOut (libEqE : HExpr) :
    (hAllocAndRunExecFlatStep libEqE).NoStoreOut = true := by
  dsimp only [hAllocAndRunExecFlatStep, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut,
    hExecFlatStep_noStoreOut, and_self]

def allocAndExecFlatStepCost (numW sumCh sumNextOps maxArgs w : ℕ) (libEqE : HExpr) :
    ℕ :=
  400 + 200 * w + execFlatStepCost numW sumCh sumNextOps maxArgs w libEqE

def allocAndExecFlatStepClobs : List ℕ :=
  [dvP3, dvHeap, dvCurOpsPtr] ++ execFlatStepClobs

lemma evalMemStmt_hAllocAndRunExecFlatStep {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (libEqE : HExpr) (libEq : ℕ)
    {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {lib : List TermCircuit} (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F : sh.Factors} (C : CanonSymFactors S F lib)
    (St : FlatStep D S S' lib libEq)
    {numV numW : ℕ} (oldCV : Fin numV ≃ sh.Pos) (cW : Fin numW ≃ sh'.Pos)
    (srcOpsPtr descPtr hpLo srcHpHi hpInit maxArgs : ℕ)
    (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hArgsK : ∀ w', ∀ op ∈ (St.pK w').ops, op.argsLen ≤ maxArgs)
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (h32_lo : 300 ≤ hpLo) (hLoSrcHp : hpLo ≤ srcHpHi) (hSrcDisj : srcHpHi ≤ hpInit)
    (h32_src : 300 ≤ srcOpsPtr) (hSrcEnd : srcOpsPtr + 4 * numV ≤ hpInit)
    (h32_desc : 300 ≤ descPtr) (hDescEnd : descPtr + 7 * numW ≤ hpInit)
    (h32_init : 300 ≤ hpInit)
    {wm om : ℕ → ℕ}
    (hOpsArr : OpsArrMem wm srcOpsPtr numV oldCV C hpLo srcHpHi)
    (hDesc : StepDescMem wm descPtr numW St oldCV cW hpLo srcHpHi)
    (hNumW_half : numW < 2 ^ (w - 1))
    (hWires : ∀ w', ((applyFlatStep St heqLib hLibOK C).p w').numIn +
      ((applyFlatStep St heqLib hLibOK C).p w').numHid < 2 ^ w)
    (hHpEnd : hpInit + 4 * numW + ∑ wIdx : Fin numW,
      (7 * ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.length +
        2 * (((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.map (·.argsLen)).sum) < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hP0 : wm dvP0 = srcOpsPtr) (hP1 : wm dvP1 = descPtr)
    (hP2 : wm dvP2 = numW) (hHp : wm dvHeap = hpInit)
    (hLibEq : ∀ wm', (∀ x, 32 ≤ x → x ∉ allocAndExecFlatStepClobs →
        (x < hpInit ∨ hpInit + 4 * numW ≤ x) → (x < hpInit + 4 * numW ∨ 2 ^ w ≤ x) →
        wm' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' libEqE = some libEq)
    {rem : ℕ} (hrem : allocAndExecFlatStepCost numW
      (∑ wIdx : Fin numW, (St.children (cW wIdx)).length)
      (∑ wIdx : Fin numW, ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.length)
      maxArgs w libEqE ≤ rem) :
    let Cnext := applyFlatStep St heqLib hLibOK C
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAllocAndRunExecFlatStep libEqE) wm om rem =
        some (wm', om, rem') ∧
      rem - allocAndExecFlatStepCost numW (∑ wIdx : Fin numW, (St.children (cW wIdx)).length)
        (∑ wIdx : Fin numW, (Cnext.p (cW wIdx)).ops.length) maxArgs w libEqE ≤ rem' ∧
      wm' dvCurOpsPtr = hpInit ∧
      hpInit + 4 * numW ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hpInit + 4 * numW + ∑ wIdx : Fin numW,
        (7 * (Cnext.p (cW wIdx)).ops.length + 2 * ((Cnext.p (cW wIdx)).ops.map (·.argsLen)).sum) ∧
      OpsArrMem wm' (wm' dvCurOpsPtr) numW cW Cnext (hpInit + 4 * numW) (wm' dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ allocAndExecFlatStepClobs →
        (x < hpInit ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro Cnext
  have h512 : 512 ≤ 2 ^ w := by
    calc 512 = 2 ^ 9 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hp_pow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    calc 2 ^ w = 2 ^ ((w - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (w - 1) := by rw [pow_succ']
  have h4_w : 4 < 2 ^ w := by omega
  have hnumW_w : numW < 2 ^ w := by omega
  let hpStart := hpInit + 4 * numW
  let ec := execFlatStepCost numW (∑ wIdx : Fin numW, (St.children (cW wIdx)).length)
    (∑ wIdx : Fin numW, (Cnext.p (cW wIdx)).ops.length) maxArgs w libEqE
  have hrem0 : 400 + 200 * w + ec ≤ rem := hrem
  obtain ⟨w1, r1, he1, hr1, hw1_lt, hv1, hf1⟩ := hDoAssign
    (R := R) (A := A) (u := u) (Dc := Dc) (dst := dvP3) (e := eV dvHeap)
    (om := om) (rem := rem) (by omega) (by decide)
    (by dsimp [HExpr.VarsIn, dvHeap]; omega) hwm trivial (shp1_ev_var hHp)
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr1; have a1 := shp1_sub_le hr1
  have h1_hp : w1 dvHeap = hpInit := (hf1 _ (by decide) (by decide)).trans hHp
  have h1_p2 : w1 dvP2 = numW := (hf1 _ (by decide) (by decide)).trans hP2
  have he_hp2 : evalHExpr w R A Dc w1 (eAdd (eV dvHeap) (eMul (eC 4) (eV dvP2))) =
      some hpStart := by
    have hm := evalHExpr_mul (evalHExpr_const h4_w)
      (shp1_ev_var (w := w) (R := R) (A := A) (Dc := Dc) h1_p2) (by omega) hNumW_half
    exact evalHExpr_add (shp1_ev_var h1_hp) hm (by omega)
  obtain ⟨w2, r2, he2, hr2, hw2_lt, hv2, hf2⟩ := hDoAssign
    (R := R) (A := A) (u := u) (Dc := Dc) (dst := dvHeap)
    (e := eAdd (eV dvHeap) (eMul (eC 4) (eV dvP2)))
    (om := om) (rem := r1) (by omega) (by decide)
    ⟨by dsimp [HExpr.VarsIn, dvHeap]; omega, ⟨trivial, by dsimp [HExpr.VarsIn, dvP2]; omega⟩⟩
    hw1_lt ⟨trivial, ⟨trivial, trivial⟩⟩ he_hp2
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr2; have a2 := shp1_sub_le hr2
  have hfr02 : ∀ a, 32 ≤ a → a ∉ [dvP3, dvHeap] → w2 a = wm a := fun a ha hn =>
    (hf2 a ha (shp1_ne_of_not_mem (by decide) hn)).trans
      (hf1 a ha (shp1_ne_of_not_mem (by decide) hn))
  have hhi02 : ∀ x, 300 ≤ x → w2 x = wm x := fun x hx =>
    hfr02 x (by omega) (shp1_not_mem_300 (by decide) hx)
  have h2_ops : OpsArrMem w2 srcOpsPtr numV oldCV C hpLo srcHpHi :=
    opsArrMem_frame oldCV hOpsArr
      (fun x hlo _ => hhi02 x (le_trans h32_src hlo))
      (fun x hlo _ => hhi02 x (le_trans h32_lo hlo))
  have h2_desc : StepDescMem w2 descPtr numW St oldCV cW hpLo srcHpHi :=
    stepDescMem_frame oldCV cW hDesc
      (fun x hlo _ => hhi02 x (le_trans h32_desc hlo))
      (fun x hlo _ => hhi02 x (le_trans h32_lo hlo))
  obtain ⟨w3, r3, he3, hr3, h3_lo, h3_hi, h3_ops, hf3⟩ := evalMemStmt_hExecFlatStep
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r2) hw libEqE
    libEq heqLib hLibOK C St oldCV cW srcOpsPtr descPtr hpInit hpLo srcHpHi hpStart maxArgs
    hdEq hvEq hArgsC hArgsK hArgs_half h32_lo hLoSrcHp (by dsimp only [hpStart]; omega) h32_src
    (by dsimp only [hpStart]; omega) h32_desc (by dsimp only [hpStart]; omega) h32_init le_rfl
    (Or.inl hSrcEnd) (Or.inl hDescEnd) (Or.inl hSrcDisj) h2_ops h2_desc hnumW_w hWires hHpEnd
    hw2_lt
    ((hfr02 _ (by decide) (by decide)).trans hP0)
    ((hfr02 _ (by decide) (by decide)).trans hP1)
    ((hfr02 _ (by decide) (by decide)).trans hP2)
    ((hf2 _ (by decide) (by decide)).trans hv1) hv2
    (fun wm' hfr' => hLibEq wm' (fun x hx hnt h1 h2 =>
      (hfr' x hx (shp1_not_mem_sub (by decide) hnt) h1 h2).trans
        (hfr02 x hx (shp1_not_mem_sub (by decide) hnt))))
    (by change ec ≤ r2; omega)
  have a3 : r2 ≤ r3 + ec := shp1_sub_le hr3
  have hw3_lt := (evalMemStmt_props w R A u Dc (by omega) r2 _ w2 om w3 om r3 he3 hw2_lt).2
  have h3_p3 : w3 dvP3 = hpInit :=
    (hf3 dvP3 (by decide) (by decide) (Or.inl (by dsimp [dvP3]; omega))
      (Or.inl (by dsimp [dvP3, hpStart]; omega))).trans
      ((hf2 _ (by decide) (by decide)).trans hv1)
  obtain ⟨w4, r4, he4, hr4, _, hv4, hf4⟩ := hDoAssign
    (R := R) (A := A) (u := u) (Dc := Dc) (dst := dvCurOpsPtr) (e := eV dvP3)
    (om := om) (rem := r3) (by omega) (by decide)
    (by dsimp [HExpr.VarsIn, dvP3]; omega) hw3_lt trivial (shp1_ev_var h3_p3)
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr4; have a4 := shp1_sub_le hr4
  have hev_all : evalMemStmt w R A u Dc (hAllocAndRunExecFlatStep libEqE) wm om rem =
      some (w4, om, r4) :=
    hMemStmt_seq_eq (by omega) hwm he1 (hMemStmt_seq_eq (by omega) hw1_lt he2
      (hMemStmt_seq_eq (by omega) hw2_lt he3 he4))
  have h4_hp : w4 dvHeap = w3 dvHeap := hf4 _ (by decide) (by decide)
  have h4_ops : OpsArrMem w4 (w4 dvCurOpsPtr) numW cW Cnext hpStart (w4 dvHeap) := by
    rw [hv4, h4_hp]
    exact opsArrMem_frame cW h3_ops
      (fun x _ _ => hf4 x (by omega) (by dsimp [dvCurOpsPtr]; omega))
      (fun x _ _ => hf4 x (by dsimp only [hpStart] at *; omega) (by dsimp [dvCurOpsPtr]; omega))
  refine ⟨w4, r4, hev_all,
    shp1_sub_of_le (by
      change rem ≤ r4 + (400 + 200 * w + ec)
      omega),
    hv4, by rw [h4_hp]; exact h3_lo, by rw [h4_hp]; exact h3_hi, h4_ops, fun x hx hnt hrg => ?_⟩
  have f4 := hf4 x hx (shp1_ne_of_not_mem (by decide) hnt)
  have f3 := hf3 x hx (shp1_not_mem_sub (by decide) hnt)
    (by rcases hrg with h | h
        · exact Or.inl h
        · exact Or.inr (by dsimp only [hpStart] at *; omega))
    (by rcases hrg with h | h; · exact Or.inl (by dsimp only [hpStart]; omega)
        · exact Or.inr (by omega))
  have f02 := hfr02 x hx (shp1_not_mem_sub (by decide) hnt)
  exact f4.trans (f3.trans f02)

end MemStmtDiag

end Superlinear.CompressionBridge
