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

public import Superlinear.CompressionBridge.CompressionDiagExecDefs

/-!
# Compression-to-Diag `hFG_fromSymGraph` Builder (`§4B.3b`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

def hFG_fromSymGraph : MemStmt :=
  mSeqList [
    hAssign dvTmpA (eShl (eC 1) (eV dvCurL)),
    hAssign dvK275 (eMul (eV dvCurNumPos) (eV dvCurD)),
    hAssign dvAux1 (eV dvHeap),
    hAssign dvCurFg (eV dvHeap),
    hAssign dvAux2 (eAdd (eV dvHeap) (eC 4)),
    hAssign dvAux3 (eAdd (eV dvAux2) (eMul (eV dvCurNumPos) (eC 5))),
    hAssign dvHeap (eAdd (eV dvAux3) (eMul (eV dvK275) (eC 3))),
    hStore (eV dvAux1) (eV dvCurNumPos),
    hStore (eAdd (eV dvAux1) (eC 1)) (eV dvK275),
    hStore (eAdd (eV dvAux1) (eC 2)) (eV dvAux2),
    hStore (eAdd (eV dvAux1) (eC 3)) (eV dvAux3),
    hForRange dvI dvIBnd (eC 0) (eV dvCurNX) (
      hForRange dvJ dvJBnd (eC 0) (eV dvTmpA) (mSeqList [
        hAssign dvV (eAdd (eMul (eV dvI) (eV dvTmpA)) (eV dvJ)),
        hAssign dvTmp1 (eV dvHeap),
        hAssign dvTmp2 (eAdd (eV dvHeap) (eMul (eV dvCurD) (eC 2))),
        hAssign dvHeap (eAdd (eV dvHeap) (eMul (eV dvCurD) (eC 4))),
        hAssign dvAux0 (eC 0),
        hForRange dvQ dvQBnd (eC 0) (eV dvCurD) (mSeqList [
          hAssign dvTmpB (eAdd (eMul (eV dvV) (eV dvCurD)) (eV dvQ)),
          hAssign dvTmpC (eAdd (eV dvCurGraph)
            (eMul (eAdd (eMul (eV dvI) (eV dvCurD)) (eV dvQ)) (eC 6))),
          hAssign dvTmpD (eAdd (eMul (eLoad (eV dvTmpC)) (eV dvTmpA))
            (eXor (eV dvJ) (eLoad (eAdd (eV dvTmpC) (eC 2))))),
          hAssign dvTmpE (eLoad (eAdd (eV dvCurWidths) (eV dvTmpB))),
          hAssign dvTmpF (eAdd (eV dvAux3) (eMul (eV dvTmpB) (eC 3))),
          hStore (eV dvTmpF) (eV dvV),
          hStore (eAdd (eV dvTmpF) (eC 1)) (eV dvTmpD),
          hStore (eAdd (eV dvTmpF) (eC 2)) (eV dvTmpE),
          hAssign dvTmp3 (eAdd (eV dvTmp1) (eMul (eV dvQ) (eC 2))),
          hStore (eV dvTmp3) (eV dvTmpB),
          hStore (eAdd (eV dvTmp3) (eC 1)) (eV dvAux0),
          hAssign dvAux0 (eAdd (eV dvAux0) (eV dvTmpE))
        ]),
        hForRange dvQ dvQBnd (eC 0) (eV dvCurD) (mSeqList [
          hAssign dvTmpC (eAdd (eV dvCurGraph)
            (eMul (eAdd (eMul (eV dvI) (eV dvCurD)) (eV dvQ)) (eC 6))),
          hAssign dvTmp4 (eAdd (eMul (eLoad (eAdd (eV dvTmpC) (eC 3))) (eV dvTmpA))
            (eXor (eV dvJ) (eLoad (eAdd (eV dvTmpC) (eC 5))))),
          hAssign dvTmpD (eAdd (eMul (eV dvTmp4) (eV dvCurD))
            (eLoad (eAdd (eV dvTmpC) (eC 4)))),
          hAssign dvTmpE (eLoad (eAdd (eV dvCurWidths) (eV dvTmpD))),
          hAssign dvTmp3 (eAdd (eV dvTmp2) (eMul (eV dvQ) (eC 2))),
          hStore (eV dvTmp3) (eV dvTmpD),
          hStore (eAdd (eV dvTmp3) (eC 1)) (eV dvAux0),
          hAssign dvAux0 (eAdd (eV dvAux0) (eV dvTmpE))
        ]),
        hAssign dvTmp3 (eAdd (eV dvAux2) (eMul (eV dvV) (eC 5))),
        hStore (eV dvTmp3) (eV dvCurD),
        hStore (eAdd (eV dvTmp3) (eC 1)) (eV dvCurD),
        hStore (eAdd (eV dvTmp3) (eC 2)) (eV dvAux0),
        hStore (eAdd (eV dvTmp3) (eC 3)) (eV dvTmp1),
        hStore (eAdd (eV dvTmp3) (eC 4)) (eV dvTmp2)
      ])
    )
  ]

private def fgVarsIn276 : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 276)
  | .bin _ e₁ e₂ => fgVarsIn276 e₁ && fgVarsIn276 e₂
  | .load e => fgVarsIn276 e
  | .descr e => fgVarsIn276 e

private lemma fgVarsIn276_ok {w : ℕ} (h276 : 276 ≤ 2 ^ w) {e : HExpr}
    (h : fgVarsIn276 e = true) : e.VarsIn 32 (2 ^ w) := by
  induction e with
  | const _ => trivial
  | var _ =>
    simp only [fgVarsIn276, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h276⟩
  | bin _ _ _ ih1 ih2 =>
    simp only [fgVarsIn276, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | load _ ih => exact ih h
  | descr _ ih => exact ih h

private def fgNoLoad : HExpr → Bool
  | .const _ => true
  | .var _ => true
  | .bin _ e₁ e₂ => fgNoLoad e₁ && fgNoLoad e₂
  | .load _ => false
  | .descr e => fgNoLoad e

private lemma fgNoLoad_ok {lo w R A : ℕ} {Dc wm : ℕ → ℕ} {e : HExpr}
    (h : fgNoLoad e = true) : e.LoadsGe lo w R A Dc wm := by
  induction e with
  | const _ => trivial
  | var _ => trivial
  | bin _ _ _ ih1 ih2 =>
    simp only [fgNoLoad, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | load _ _ => simp [fgNoLoad] at h
  | descr _ ih => exact ih h

private lemma fgAssign_allSlotsLt {w dst : ℕ} {e : HExpr} (h32 : 32 ≤ 2 ^ w)
    (h276 : 276 ≤ 2 ^ w) (hdst : dst < 276) (hd : e.depth ≤ 32)
    (hv : fgVarsIn276 e = true) : (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (lt_of_lt_of_le hdst h276) h32 hd (fgVarsIn276_ok h276 hv)

private lemma fgStore_allSlotsLt {w : ℕ} {a v : HExpr} (h32 : 32 ≤ 2 ^ w)
    (h276 : 276 ≤ 2 ^ w) (h1 : a.depth ≤ 32) (h2 : 1 + v.depth ≤ 32)
    (hv1 : fgVarsIn276 a = true) (hv2 : fgVarsIn276 v = true) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w a v h32 h1 h2 (fgVarsIn276_ok h276 hv1) (fgVarsIn276_ok h276 hv2)

lemma hFG_fromSymGraph_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h276 : 276 ≤ 2 ^ w) :
    hFG_fromSymGraph.AllSlotsLt (2 ^ w) := by
  dsimp only [hFG_fromSymGraph]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact fgAssign_allSlotsLt h32 h276 (by decide) (by decide) rfl
  all_goals try exact fgStore_allSlotsLt h32 h276 (by decide) (by decide) rfl rfl
  refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32
    ⟨by decide, lt_of_lt_of_le (by decide : dvI < 276) h276⟩
    (lt_of_lt_of_le (by decide : dvIBnd < 276) h276) (by decide) (by decide)
    trivial (fgVarsIn276_ok h276 rfl) ?_
  refine hForRange_allSlotsLt w dvJ dvJBnd _ _ _ h32
    ⟨by decide, lt_of_lt_of_le (by decide : dvJ < 276) h276⟩
    (lt_of_lt_of_le (by decide : dvJBnd < 276) h276) (by decide) (by decide)
    trivial (fgVarsIn276_ok h276 rfl) ?_
  refine hAllSlotsLt_mSeqList _ fun s2 hs2 => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
  rcases hs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact fgAssign_allSlotsLt h32 h276 (by decide) (by decide) rfl
  all_goals try exact fgStore_allSlotsLt h32 h276 (by decide) (by decide) rfl rfl
  · refine hForRange_allSlotsLt w dvQ dvQBnd _ _ _ h32
      ⟨by decide, lt_of_lt_of_le (by decide : dvQ < 276) h276⟩
      (lt_of_lt_of_le (by decide : dvQBnd < 276) h276) (by decide) (by decide)
      trivial (fgVarsIn276_ok h276 rfl) ?_
    refine hAllSlotsLt_mSeqList _ fun v hv => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact fgAssign_allSlotsLt h32 h276 (by decide) (by decide) rfl
      | exact fgStore_allSlotsLt h32 h276 (by decide) (by decide) rfl rfl
  · refine hForRange_allSlotsLt w dvQ dvQBnd _ _ _ h32
      ⟨by decide, lt_of_lt_of_le (by decide : dvQ < 276) h276⟩
      (lt_of_lt_of_le (by decide : dvQBnd < 276) h276) (by decide) (by decide)
      trivial (fgVarsIn276_ok h276 rfl) ?_
    refine hAllSlotsLt_mSeqList _ fun v hv => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact fgAssign_allSlotsLt h32 h276 (by decide) (by decide) rfl
      | exact fgStore_allSlotsLt h32 h276 (by decide) (by decide) rfl rfl

lemma hFG_fromSymGraph_maxConst {Bnd : ℕ} (h7 : 7 ≤ Bnd) :
    hFG_fromSymGraph.maxConst < Bnd := by
  have h6 : hFG_fromSymGraph.maxConst ≤ 6 := by
    simp only [hFG_fromSymGraph, mSeqList, MemStmt.maxConst, hAssign_maxConst, hStore_maxConst,
      hForRange_maxConst, HExpr.maxConst]
    decide
  omega

lemma hFG_fromSymGraph_noStoreOut : hFG_fromSymGraph.NoStoreOut = true := by
  dsimp only [hFG_fromSymGraph]
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  all_goals try exact hStore_noStoreOut _ _
  refine hForRange_noStoreOut _ _ _ _ (hForRange_noStoreOut _ _ _ _
    (MemStmt.noStoreOut_mSeqList _ fun s2 hs2 => ?_))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
  rcases hs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  all_goals try exact hStore_noStoreOut _ _
  · refine hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun v hv => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hAssign_noStoreOut _ _ | exact hStore_noStoreOut _ _
  · refine hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun v hv => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hAssign_noStoreOut _ _ | exact hStore_noStoreOut _ _

def fgFromSymGraphClobs : List ℕ :=
  [dvTmpA, dvK275, dvAux1, dvCurFg, dvAux2, dvAux3, dvHeap, dvI, dvIBnd, dvJ, dvJBnd, dvV, dvTmp1,
    dvTmp2, dvAux0, dvQ, dvQBnd, dvTmpB, dvTmpC, dvTmpD, dvTmpE, dvTmpF, dvTmp3, dvTmp4]

def fgFromSymGraphStepInCost (w : ℕ) : ℕ := 350 * w + 2000
def fgFromSymGraphStepOutCost (w : ℕ) : ℕ := 460 * w + 2700

def fgFromSymGraphCost (nX numPos d w : ℕ) : ℕ :=
  260 * w + 2200 + nX * 500 + numPos * (280 * w + 2600 + d * (fgFromSymGraphStepOutCost w +
    fgFromSymGraphStepInCost w + 400))

/-! ##### Fast Boolean, Arithmetic, Budget, and Step Helpers -/

private def fgSlotB (s : ℕ) : Bool := decide (32 ≤ s ∧ s < 276)
private def fgFrB (s dst : ℕ) : Bool := decide (32 ≤ s ∧ s ≠ dst)
private def fgLeB (a b : ℕ) : Bool := decide (a ≤ b)
private def fgLtB (a b : ℕ) : Bool := decide (a < b)
private def fgNeB (a b : ℕ) : Bool := decide (a ≠ b)
private def fgNotInB (s : ℕ) (l : List ℕ) : Bool := l.all fun z => decide (s ≠ z)
private def fgInB (s : ℕ) (l : List ℕ) : Bool := l.any fun z => decide (s = z)
private def fgAllLt300B (l : List ℕ) : Bool := l.all fun z => decide (z < 300)
private def fgSubB (l1 l2 : List ℕ) : Bool :=
  l1.all fun z => l2.any fun y => decide (z = y)

private lemma fgSlot_ok {s : ℕ} (h : fgSlotB s = true) : 32 ≤ s ∧ s < 276 := of_decide_eq_true h
private lemma fgSlot_ge32 {s : ℕ} (h : fgSlotB s = true) : 32 ≤ s := (of_decide_eq_true h).1
private lemma fgSlot_lt300 {s : ℕ} (h : fgSlotB s = true) : s < 300 :=
  Nat.lt_trans (of_decide_eq_true h).2 (by decide)
private lemma fgSlot_ltW {w s : ℕ} (h276 : 276 ≤ 2 ^ w) (h : fgSlotB s = true) :
    32 ≤ s ∧ s < 2 ^ w :=
  ⟨(of_decide_eq_true h).1, Nat.lt_of_lt_of_le (of_decide_eq_true h).2 h276⟩
private lemma fgNe_ok {a b : ℕ} (h : fgNeB a b = true) : a ≠ b := of_decide_eq_true h
private lemma fgLe_ok {a b : ℕ} (h : fgLeB a b = true) : a ≤ b := of_decide_eq_true h
private lemma fgLt_ok {a b : ℕ} (h : fgLtB a b = true) : a < b := of_decide_eq_true h

private lemma fgNotIn_ok {s : ℕ} {l : List ℕ} (h : fgNotInB s l = true) : s ∉ l :=
  fun hm => of_decide_eq_true (List.all_eq_true.mp h s hm) rfl

private lemma fgNe_of_notMem {x s : ℕ} {l : List ℕ} (hx : x ∉ l) (hs : fgInB s l = true) :
    x ≠ s := fun heq => by
  obtain ⟨y, hy, hsy⟩ := List.any_eq_true.mp hs
  exact hx (heq ▸ of_decide_eq_true hsy ▸ hy)

private lemma fgNotMem_of_ge {l : List ℕ} {x : ℕ} (hl : fgAllLt300B l = true) (hx : 300 ≤ x) :
    x ∉ l := fun hm =>
  Nat.not_lt_of_ge hx (of_decide_eq_true (List.all_eq_true.mp hl x hm))

private lemma fgNotMem_sub {l1 l2 : List ℕ} {x : ℕ} (hx : x ∉ l2) (hs : fgSubB l1 l2 = true) :
    x ∉ l1 := fun hm => by
  obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hs x hm)
  exact hx (of_decide_eq_true heq ▸ hy)

private lemma fgFr {wm wm' : ℕ → ℕ} {dst s v : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) (hv : wm s = v)
    (h : fgFrB s dst = true) : wm' s = v :=
  let ⟨h1, h2⟩ := of_decide_eq_true h
  (hf s h1 h2).trans hv

private lemma fgFrS {wm wm' : ℕ → ℕ} {s v : ℕ}
    (hf : ∀ a, fgSlotB a = true → wm' a = wm a) (hv : wm s = v)
    (h : fgSlotB s = true) : wm' s = v :=
  (hf s h).trans hv

private lemma fgFrHeap {wm wm' : ℕ → ℕ} {dst x : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) (hd : fgLtB dst 300 = true)
    (hx : 300 ≤ x) : wm' x = wm x :=
  hf x (Nat.le_trans (by decide) hx)
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le (of_decide_eq_true hd) hx))

private lemma fgUpdHeap {f : ℕ → ℕ} {s y v : ℕ} (hs : fgLtB s 300 = true) (hy : 300 ≤ y) :
    Function.update f s v y = f y :=
  Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (of_decide_eq_true hs) hy)) v f

private lemma fgGe32 {a : ℕ} (h : 300 ≤ a) : 32 ≤ a := Nat.le_trans (by decide) h
private lemma fgGeAdd {k a : ℕ} (h : k ≤ a) (b : ℕ) : k ≤ a + b :=
  Nat.le_trans h (Nat.le_add_right a b)
private lemma fgLt300 {s p : ℕ} (hs : fgSlotB s = true) (hp : 300 ≤ p) : s < p :=
  Nat.lt_of_lt_of_le (fgSlot_lt300 hs) hp
private lemma fgAddLt {a b c m : ℕ} (h : a + c < m) (hbc : fgLeB b c = true) : a + b < m :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (fgLe_ok hbc) a) h
private lemma fgSubLt {d n : ℕ} (hpos : 0 < n) (hle : n ≤ d) : d - n < d := by omega
private lemma fgSubSucc {d n : ℕ} (hpos : 0 < n) (hle : n ≤ d) : d - (n - 1) = d - n + 1 := by
  omega
private lemma fgSubLe {d n : ℕ} (hle : n ≤ d) : n - 1 ≤ d := by omega
private lemma fgLtOfLtSuccNe {a q : ℕ} (h : a < q + 1) (hne : a ≠ q) : a < q := by omega
private lemma fgW1 {w : ℕ} (hw : 9 ≤ w) : 1 ≤ w := Nat.le_trans (by decide) hw

private lemma fgPowBounds {w : ℕ} (hw : 9 ≤ w) :
    276 ≤ 2 ^ w ∧ 512 ≤ 2 ^ w ∧ 256 ≤ 2 ^ (w - 1) ∧ 2 ^ (w - 1) < 2 ^ w := by
  have h512 : 512 ≤ 2 ^ w :=
    calc 512 = 2 ^ 9 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h256 : 256 ≤ 2 ^ (w - 1) :=
    calc 256 = 2 ^ 8 := by decide
      _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨by omega, h512, h256, Nat.pow_lt_pow_right (by decide) (by omega)⟩

private lemma fgMulAddLt {a b m n : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb (a * n))
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n ha)

private lemma fgEntryBd {hpLo graphP hp0 i nd : ℕ} (h300 : 300 ≤ hpLo) (hGp : hpLo ≤ graphP)
    (hDisj : graphP + 6 * nd ≤ hp0) (hi : i < nd) :
    300 ≤ graphP + 6 * i ∧ graphP + 6 * i + 5 < hp0 := by omega

private lemma fgWidthBd {hpLo widthsP hp0 i na : ℕ} (h300 : 300 ≤ hpLo) (hWp : hpLo ≤ widthsP)
    (hDisj : widthsP + na ≤ hp0) (hi : i < na) :
    300 ≤ widthsP + i ∧ widthsP + i < hp0 := by omega

private lemma fgArcSlotBd {aTbl outP m aIdx na q d : ℕ}
    (haDisj : aTbl + 3 * na ≤ outP) (hEnd : outP + 2 * d < m)
    (ha : aIdx < na) (hq : q < d) :
    aTbl + 3 * aIdx + 3 ≤ outP ∧ aTbl + 3 * aIdx + 2 < m ∧ outP + 2 * q + 1 < m := by omega

private lemma fgSlot2Lt {p m q d : ℕ} (hEnd : p + 2 * d < m) (hq : q < d) :
    p + 2 * q + 1 < m := by omega

private lemma fgRange2Step {x p q : ℕ} (h : x < p ∨ p + 2 * (q + 1) ≤ x) :
    (x < p + 2 * q ∨ p + 2 * q + 2 ≤ x) ∧ (x < p ∨ p + 2 * q ≤ x) := by omega

private lemma fgRange3Step {x a p q : ℕ} (h : x < a + 3 * p ∨ a + 3 * (p + (q + 1)) ≤ x) :
    (x < a + 3 * (p + q) ∨ a + 3 * (p + q) + 3 ≤ x) ∧
    (x < a + 3 * p ∨ a + 3 * (p + q) ≤ x) := by omega

private lemma fgOld2Lt {p h q : ℕ} (hh : h < q) :
    p + 2 * h < p + 2 * q ∧ p + 2 * h + 1 < p + 2 * q := by omega

private lemma fgOld3Lt {a p h q : ℕ} (hh : h < q) :
    a + 3 * (p + h) < a + 3 * (p + q) ∧
    a + 3 * (p + h) + 1 < a + 3 * (p + q) ∧
    a + 3 * (p + h) + 2 < a + 3 * (p + q) := by omega

private lemma fgRemInit {rem tot : ℕ} (h : tot ≤ rem) : (rem - tot) + tot ≤ rem := by omega
private lemma fgRemDone {k r x : ℕ} (h : k + x ≤ r) : k ≤ r := by omega
private lemma fgRemUse {k r c rest : ℕ} (h : k + (c + rest) ≤ r) : c ≤ r := by omega
private lemma fgRemAdv {k r r' c rest : ℕ} (h : k + (c + rest) ≤ r) (hr : r - c ≤ r') :
    k + rest ≤ r' := by omega
private lemma fgRemUse1 {k r c : ℕ} (h : k + c ≤ r) : c ≤ r := by omega
private lemma fgRemAdv1 {k r r' c : ℕ} (h : k + c ≤ r) (hr : r - c ≤ r') : k ≤ r' := by omega
private lemma fgSubTrans {r r1 r2 c1 c2 c3 : ℕ} (h1 : r - c1 ≤ r1) (h2 : r1 - c2 ≤ r2)
    (hc : c1 + c2 = c3) : r - c3 ≤ r2 := by omega

private lemma fgRemUseW {w k r a b c d : ℕ} (h : k + (a * w + b) ≤ r)
    (ha : fgLeB c a = true) (hb : fgLeB d b = true) : c * w + d ≤ r := by
  have := Nat.mul_le_mul_right w (fgLe_ok ha); have := fgLe_ok hb; omega

private lemma fgRemAdvW {w k r r' a b c d : ℕ} (h : k + (a * w + b) ≤ r)
    (hr : r - (c * w + d) ≤ r') (ha : fgLeB c a = true) (hb : fgLeB d b = true) :
    k + ((a - c) * w + (b - d)) ≤ r' := by
  have ha' := fgLe_ok ha; have hb' := fgLe_ok hb
  have h1 : (c + (a - c)) * w = a * w := by rw [Nat.add_sub_of_le ha']
  rw [Nat.add_mul] at h1; omega

private lemma fgRemUseC {w k r a b d : ℕ} (h : k + (a * w + b) ≤ r)
    (hb : fgLeB d b = true) : d ≤ r := by
  have := fgLe_ok hb; omega

private lemma fgRemAdvC {w k r r' a b d : ℕ} (h : k + (a * w + b) ≤ r)
    (hr : r - d ≤ r') (hb : fgLeB d b = true) : k + (a * w + (b - d)) ≤ r' := by
  have := fgLe_ok hb; omega

private lemma fgForRem {rem d c : ℕ} (h : 160 + d * (c + 174) ≤ rem) :
    (18 + 24) + (24 + 24) + ((d - 0) * (c + 174) + 36) ≤ rem := by
  rw [Nat.sub_zero]; omega

private lemma fgForRemOut {rem rem' d c : ℕ}
    (h : rem - ((18 + 24) + (24 + 24) + ((d - 0) * (c + 174) + 36)) ≤ rem') :
    rem - (160 + d * (c + 174)) ≤ rem' := by
  rw [Nat.sub_zero] at h; omega

private lemma fgSeqCons {w R A u : ℕ} {Dc : ℕ → ℕ} (hw1 : 1 ≤ w)
    {s : MemStmt} {xs : List MemStmt} {wm om wm1 om1 wm2 om2 : ℕ → ℕ} {rem rem1 rem2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc s wm om rem = some (wm1, om1, rem1))
    (h2 : evalMemStmt w R A u Dc (mSeqList xs) wm1 om1 rem1 = some (wm2, om2, rem2)) :
    evalMemStmt w R A u Dc (mSeqList (s :: xs)) wm om rem = some (wm2, om2, rem2) :=
  hMemStmt_mSeqList_cons hw1 s xs wm om wm1 om1 wm2 om2 rem rem1 rem2 hwm h1 h2

private lemma fgSeqApp {w R A u : ℕ} {Dc : ℕ → ℕ} (hw1 : 1 ≤ w)
    {xs ys : List MemStmt} {wm om wm1 om1 wm2 om2 : ℕ → ℕ} {rem rem1 rem2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc (mSeqList xs) wm om rem = some (wm1, om1, rem1))
    (h2 : evalMemStmt w R A u Dc (mSeqList ys) wm1 om1 rem1 = some (wm2, om2, rem2))
    (hxs : xs ≠ []) (hys : ys ≠ []) :
    evalMemStmt w R A u Dc (mSeqList (xs ++ ys)) wm om rem = some (wm2, om2, rem2) :=
  evalMemStmt_mSeqList_append hw1 xs ys hxs hys wm om wm1 om1 wm2 om2 rem rem1 rem2 hwm h1 h2

private lemma fgSeqApp1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw1 : 1 ≤ w)
    {xs : List MemStmt} {s : MemStmt} {wm om wm1 om1 wm2 om2 : ℕ → ℕ} {rem rem1 rem2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc (mSeqList xs) wm om rem = some (wm1, om1, rem1))
    (h2 : evalMemStmt w R A u Dc s wm1 om1 rem1 = some (wm2, om2, rem2))
    (hxs : xs ≠ []) :
    evalMemStmt w R A u Dc (mSeqList (xs ++ [s])) wm om rem = some (wm2, om2, rem2) :=
  evalMemStmt_mSeqList_append hw1 xs [s] hxs (List.cons_ne_nil _ _)
    wm om wm1 om1 wm2 om2 rem rem1 rem2 hwm h1 h2

private lemma fgEvalVar {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr_var, h]

private lemma fgAssign {w R A : ℕ} (u : ℕ) {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst : ℕ) {e : HExpr} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w)
    (hev : evalHExpr w R A Dc wm e = some val)
    (hsp : e.depth ≤ 32) (hv : fgVarsIn276 e = true)
    (hl : e.LoadsGe 32 w R A Dc wm)
    (hrem : hExprCost w e + 24 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst e) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w e + 24) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  hDoAssign (fgW1 hw) hsp (fgVarsIn276_ok (fgPowBounds hw).1 hv) hwm hl hev hrem

private lemma fgAssignNL {w R A : ℕ} (u : ℕ) {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst : ℕ) {e : HExpr} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w)
    (hev : evalHExpr w R A Dc wm e = some val)
    (hsp : e.depth ≤ 32) (hv : fgVarsIn276 e = true) (hnl : fgNoLoad e = true)
    (hrem : hExprCost w e + 24 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst e) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w e + 24) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  fgAssign u hw dst om rem hwm hev hsp hv (fgNoLoad_ok hnl) hrem

private lemma fgAssignV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst src : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hs : fgSlotB src = true) (hv : wm src = val)
    (hrem : 48 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eV src)) wm om rem = some (wm', om, rem') ∧
      rem - 48 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  fgAssignNL u hw dst om rem hwm (fgEvalVar hv) (by simp [HExpr.depth]) hs rfl hrem

private lemma fgAssignC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst c : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hc : fgLtB c 512 = true) (hrem : 42 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eC c)) wm om rem = some (wm', om, rem') ∧
      rem - 42 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = c ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  fgAssignNL u hw dst om rem hwm
    (evalHExpr_const (lt_of_lt_of_le (fgLt_ok hc) (fgPowBounds hw).2.1))
    (by simp [HExpr.depth]) rfl rfl hrem

private lemma fgAssignAddVC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s1 c : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hs1 : fgSlotB s1 = true) (hc : fgLtB c 512 = true)
    (hv1 : wm s1 = v1) (hlt : v1 + c < 2 ^ w) (hrem : 108 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s1) (eC c))) wm om rem =
        some (wm', om, rem') ∧
      rem - 108 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = v1 + c ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  fgAssignNL u hw dst om rem hwm
    (evalHExpr_add (fgEvalVar hv1)
      (evalHExpr_const (lt_of_lt_of_le (fgLt_ok hc) (fgPowBounds hw).2.1)) hlt)
    (by simp [HExpr.depth]) (by simp [fgVarsIn276, fgSlot_ok hs1]) rfl hrem

private lemma fgAssignAddVV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hs1 : fgSlotB s1 = true) (hs2 : fgSlotB s2 = true)
    (hv1 : wm s1 = v1) (hv2 : wm s2 = v2) (hlt : v1 + v2 < 2 ^ w) (hrem : 114 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 114 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = v1 + v2 ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  fgAssignNL u hw dst om rem hwm (evalHExpr_add (fgEvalVar hv1) (fgEvalVar hv2) hlt)
    (by simp [HExpr.depth]) (by simp [fgVarsIn276, fgSlot_ok hs1, fgSlot_ok hs2]) rfl hrem

private lemma fgAssignMulVV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hs1 : fgSlotB s1 = true) (hs2 : fgSlotB s2 = true)
    (hv1 : wm s1 = v1) (hv2 : wm s2 = v2) (hv2h : v2 < 2 ^ (w - 1))
    (hlt : v1 * v2 < 2 ^ w) (hrem : 66 * w + 144 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eMul (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 144) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = v1 * v2 ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  have hev := evalHExpr_mul (R := R) (A := A) (Dc := Dc)
    (fgEvalVar hv1) (fgEvalVar hv2) hlt hv2h
  obtain ⟨wm', rem', h1, h2, h3, h4, h5⟩ := fgAssignNL u hw dst om rem hwm hev
    (by simp [HExpr.depth]) (by simp [fgVarsIn276, fgSlot_ok hs1, fgSlot_ok hs2]) rfl
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', h1, by dsimp only [hExprCost] at h2; omega, h3, h4, h5⟩

private lemma fgAssignShl1 {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {L : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hs : fgSlotB s = true) (hv : wm s = L)
    (h2L : 2 ^ L < 2 ^ (w - 1)) (hrem : 108 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eShl (eC 1) (eV s))) wm om rem =
        some (wm', om, rem') ∧
      rem - 108 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = 2 ^ L ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  have ⟨_, h512, _, hhalf⟩ := fgPowBounds hw
  have hL : L < w := by
    by_contra hge
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w - 1 ≤ L)
    omega
  have hev : evalHExpr w R A Dc wm (eShl (eC 1) (eV s)) = some (2 ^ L) :=
    (hEvalHExpr_shl (evalHExpr_const (by omega)) (fgEvalVar hv) hL
      (by rw [Nat.one_mul]; exact lt_trans h2L hhalf)).trans (by rw [Nat.one_mul])
  exact fgAssignNL u hw dst om rem hwm hev (by simp [HExpr.depth])
    (by simp [fgVarsIn276, fgSlot_ok hs]) rfl hrem

private lemma fgAssignMulAddVVV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s1 s2 s3 : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 v3 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hs1 : fgSlotB s1 = true) (hs2 : fgSlotB s2 = true)
    (hs3 : fgSlotB s3 = true) (hv1 : wm s1 = v1) (hv2 : wm s2 = v2) (hv3 : wm s3 = v3)
    (hv2h : v2 < 2 ^ (w - 1)) (hlt : v1 * v2 + v3 < 2 ^ w) (hrem : 66 * w + 210 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eMul (eV s1) (eV s2)) (eV s3))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 210) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = v1 * v2 + v3 ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  have hev : evalHExpr w R A Dc wm (eAdd (eMul (eV s1) (eV s2)) (eV s3)) =
      some (v1 * v2 + v3) :=
    evalHExpr_add (evalHExpr_mul (fgEvalVar hv1) (fgEvalVar hv2) (by omega) hv2h)
      (fgEvalVar hv3) hlt
  obtain ⟨wm', rem', h1, h2, h3, h4, h5⟩ := fgAssignNL u hw dst om rem hwm hev
    (by simp [HExpr.depth])
    (by simp [fgVarsIn276, fgSlot_ok hs1, fgSlot_ok hs2, fgSlot_ok hs3]) rfl
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', h1, by dsimp only [hExprCost] at h2; omega, h3, h4, h5⟩

private lemma fgAssignAddMulC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s1 s2 c : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hs1 : fgSlotB s1 = true) (hs2 : fgSlotB s2 = true)
    (hc : fgLtB c 256 = true) (hv1 : wm s1 = v1) (hv2 : wm s2 = v2)
    (hlt : v1 + c * v2 < 2 ^ w) (hrem : 66 * w + 204 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s1) (eMul (eV s2) (eC c)))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 204) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = v1 + c * v2 ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  have ⟨_, h512, h256, _⟩ := fgPowBounds hw
  have hc' := fgLt_ok hc
  have hm : evalHExpr w R A Dc wm (eMul (eV s2) (eC c)) = some (c * v2) :=
    (evalHExpr_mul (fgEvalVar hv2) (evalHExpr_const (by omega))
      (by rw [Nat.mul_comm]; omega) (by omega)).trans (by rw [Nat.mul_comm])
  have hev := evalHExpr_add (fgEvalVar hv1) hm hlt
  obtain ⟨wm', rem', h1, h2, h3, h4, h5⟩ := fgAssignNL u hw dst om rem hwm hev
    (by simp [HExpr.depth]) (by simp [fgVarsIn276, fgSlot_ok hs1, fgSlot_ok hs2]) rfl
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', h1, by dsimp only [hExprCost] at h2; omega, h3, h4, h5⟩

private lemma fgAssignLoadAddVV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hs1 : fgSlotB s1 = true) (hs2 : fgSlotB s2 = true)
    (hv1 : wm s1 = v1) (hv2 : wm s2 = v2) (hge : 32 ≤ v1 + v2) (hlt : v1 + v2 < 2 ^ w)
    (hval : wm (v1 + v2) = val) (hrem : 144 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV s1) (eV s2)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 144 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  have ha : evalHExpr w R A Dc wm (eAdd (eV s1) (eV s2)) = some (v1 + v2) :=
    evalHExpr_add (fgEvalVar hv1) (fgEvalVar hv2) hlt
  have hev : evalHExpr w R A Dc wm (eLoad (eAdd (eV s1) (eV s2))) = some val :=
    (evalHExpr_load ha).trans (congrArg some hval)
  exact fgAssign u hw dst om rem hwm hev (by simp [HExpr.depth])
    (by simp [fgVarsIn276, fgSlot_ok hs1, fgSlot_ok hs2])
    ⟨⟨trivial, trivial⟩, v1 + v2, ha, hge⟩ hrem

private lemma fgAssignGraphEntry {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {graphP iv d q : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hcg : wm dvCurGraph = graphP) (hi : wm dvI = iv)
    (hd : wm dvCurD = d) (hq : wm dvQ = q) (hdh : d < 2 ^ (w - 1))
    (hlt : graphP + 6 * (iv * d + q) < 2 ^ w) (hrem : 132 * w + 366 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dvTmpC (eAdd (eV dvCurGraph)
        (eMul (eAdd (eMul (eV dvI) (eV dvCurD)) (eV dvQ)) (eC 6)))) wm om rem =
        some (wm', om, rem') ∧
      rem - (132 * w + 366) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' dvTmpC = graphP + 6 * (iv * d + q) ∧
      (∀ a, 32 ≤ a → a ≠ dvTmpC → wm' a = wm a) := by
  have ⟨_, h512, h256, _⟩ := fgPowBounds hw
  have h1 := evalHExpr_mul (R := R) (A := A) (Dc := Dc) (fgEvalVar hi) (fgEvalVar hd)
    (by omega) hdh
  have h2 := evalHExpr_add h1 (fgEvalVar hq) (by omega)
  have h3 : evalHExpr w R A Dc wm
      (eMul (eAdd (eMul (eV dvI) (eV dvCurD)) (eV dvQ)) (eC 6)) =
      some (6 * (iv * d + q)) :=
    (evalHExpr_mul h2 (evalHExpr_const (by omega)) (by omega) (by omega)).trans
      (by rw [Nat.mul_comm])
  have hev := evalHExpr_add (fgEvalVar hcg) h3 hlt
  obtain ⟨wm', rem', e, hr, hlt', hv, hf⟩ := fgAssignNL u hw dvTmpC om rem hwm hev
    (by decide) rfl rfl (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr
  refine ⟨wm', rem', e, ?_, hlt', hv, hf⟩
  rw [Nat.sub_le_iff_le_add] at hr ⊢
  linarith only [hr]

private lemma fgAssignOutDst {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {entry p2L jv dx disp : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (htc : wm dvTmpC = entry) (hta : wm dvTmpA = p2L)
    (hj : wm dvJ = jv) (hg0 : wm entry = dx) (hg2 : wm (entry + 2) = disp)
    (he_ge : 32 ≤ entry) (he_lt : entry + 2 < 2 ^ w) (hp2L : p2L < 2 ^ (w - 1))
    (hlt : dx * p2L + (jv ^^^ disp) < 2 ^ w) (hrem : 66 * w + 396 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dvTmpD (eAdd (eMul (eLoad (eV dvTmpC)) (eV dvTmpA))
        (eXor (eV dvJ) (eLoad (eAdd (eV dvTmpC) (eC 2)))))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 396) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' dvTmpD = dx * p2L + (jv ^^^ disp) ∧
      (∀ a, 32 ≤ a → a ≠ dvTmpD → wm' a = wm a) := by
  have h512 := (fgPowBounds hw).2.1
  have ha2 : evalHExpr w R A Dc wm (eAdd (eV dvTmpC) (eC 2)) = some (entry + 2) :=
    evalHExpr_add (fgEvalVar htc) (evalHExpr_const (by omega)) he_lt
  have hl0 : evalHExpr w R A Dc wm (eLoad (eV dvTmpC)) = some dx :=
    (evalHExpr_load (fgEvalVar htc)).trans (congrArg some hg0)
  have hl2 : evalHExpr w R A Dc wm (eLoad (eAdd (eV dvTmpC) (eC 2))) = some disp :=
    (evalHExpr_load ha2).trans (congrArg some hg2)
  have hm := evalHExpr_mul hl0 (fgEvalVar hta) (by omega) hp2L
  have hx := evalHExpr_xor (fgEvalVar hj) hl2
  have hev := evalHExpr_add hm hx hlt
  obtain ⟨wm', rem', e, hr, hlt', hv, hf⟩ := fgAssign u hw dvTmpD om rem hwm hev
    (by decide) rfl
    ⟨⟨⟨trivial, entry, fgEvalVar htc, he_ge⟩, trivial⟩,
      ⟨trivial, ⟨⟨trivial, trivial⟩, entry + 2, ha2, by omega⟩⟩⟩
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr
  refine ⟨wm', rem', e, ?_, hlt', hv, hf⟩
  rw [Nat.sub_le_iff_le_add] at hr ⊢
  linarith only [hr]

private lemma fgAssignInPos {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {entry p2L jv bx disp : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (htc : wm dvTmpC = entry) (hta : wm dvTmpA = p2L)
    (hj : wm dvJ = jv) (hg3 : wm (entry + 3) = bx) (hg5 : wm (entry + 5) = disp)
    (he_ge : 32 ≤ entry) (he_lt : entry + 5 < 2 ^ w) (hp2L : p2L < 2 ^ (w - 1))
    (hlt : bx * p2L + (jv ^^^ disp) < 2 ^ w) (hrem : 66 * w + 456 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dvTmp4 (eAdd (eMul (eLoad (eAdd (eV dvTmpC) (eC 3)))
        (eV dvTmpA)) (eXor (eV dvJ) (eLoad (eAdd (eV dvTmpC) (eC 5)))))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 456) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' dvTmp4 = bx * p2L + (jv ^^^ disp) ∧
      (∀ a, 32 ≤ a → a ≠ dvTmp4 → wm' a = wm a) := by
  have h512 := (fgPowBounds hw).2.1
  have ha3 : evalHExpr w R A Dc wm (eAdd (eV dvTmpC) (eC 3)) = some (entry + 3) :=
    evalHExpr_add (fgEvalVar htc) (evalHExpr_const (by omega)) (by omega)
  have ha5 : evalHExpr w R A Dc wm (eAdd (eV dvTmpC) (eC 5)) = some (entry + 5) :=
    evalHExpr_add (fgEvalVar htc) (evalHExpr_const (by omega)) he_lt
  have hl3 := (evalHExpr_load ha3).trans (congrArg some hg3)
  have hl5 := (evalHExpr_load ha5).trans (congrArg some hg5)
  have hm := evalHExpr_mul hl3 (fgEvalVar hta) (by omega) hp2L
  have hx := evalHExpr_xor (fgEvalVar hj) hl5
  have hev := evalHExpr_add hm hx hlt
  obtain ⟨wm', rem', e, hr, hlt', hv, hf⟩ := fgAssign u hw dvTmp4 om rem hwm hev
    (by decide) rfl
    ⟨⟨⟨⟨trivial, trivial⟩, entry + 3, ha3, by omega⟩, trivial⟩,
      ⟨trivial, ⟨⟨trivial, trivial⟩, entry + 5, ha5, by omega⟩⟩⟩
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr
  refine ⟨wm', rem', e, ?_, hlt', hv, hf⟩
  rw [Nat.sub_le_iff_le_add] at hr ⊢
  linarith only [hr]

private lemma fgAssignInArc {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {entry inPos d bs : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (ht4 : wm dvTmp4 = inPos) (hd : wm dvCurD = d)
    (htc : wm dvTmpC = entry) (hg4 : wm (entry + 4) = bs)
    (he_ge : 32 ≤ entry) (he_lt : entry + 4 < 2 ^ w) (hdh : d < 2 ^ (w - 1))
    (hlt : inPos * d + bs < 2 ^ w) (hrem : 66 * w + 300 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dvTmpD (eAdd (eMul (eV dvTmp4) (eV dvCurD))
        (eLoad (eAdd (eV dvTmpC) (eC 4))))) wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 300) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' dvTmpD = inPos * d + bs ∧
      (∀ a, 32 ≤ a → a ≠ dvTmpD → wm' a = wm a) := by
  have h512 := (fgPowBounds hw).2.1
  have ha4 : evalHExpr w R A Dc wm (eAdd (eV dvTmpC) (eC 4)) = some (entry + 4) :=
    evalHExpr_add (fgEvalVar htc) (evalHExpr_const (by omega)) he_lt
  have hl4 := (evalHExpr_load ha4).trans (congrArg some hg4)
  have hm := evalHExpr_mul (R := R) (A := A) (Dc := Dc)
    (fgEvalVar ht4) (fgEvalVar hd) (by omega) hdh
  have hev := evalHExpr_add hm hl4 hlt
  obtain ⟨wm', rem', e, hr, hlt', hv, hf⟩ := fgAssign u hw dvTmpD om rem hwm hev
    (by decide) rfl
    ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, entry + 4, ha4, by omega⟩⟩
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr
  refine ⟨wm', rem', e, ?_, hlt', hv, hf⟩
  rw [Nat.sub_le_iff_le_add] at hr ⊢
  linarith only [hr]

private lemma fgStoreVV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (sA sV : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hsA : fgSlotB sA = true) (hsV : fgSlotB sV = true)
    (hA : wm sA = addr) (hV : wm sV = val) (hrem : 78 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eV sA) (eV sV)) wm om rem = some (wm', om, rem') ∧
      rem - 78 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' addr = val ∧
      (∀ a, 32 ≤ a → a ≠ addr → wm' a = wm a) :=
  hDoStore (fgW1 hw) (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (fgSlot_ltW (fgPowBounds hw).1 hsA) (fgSlot_ltW (fgPowBounds hw).1 hsV)
    hwm trivial trivial (fgEvalVar hA) (fgEvalVar hV) hrem

private lemma fgStoreAddCV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (sA k sV : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {base val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hsA : fgSlotB sA = true) (hsV : fgSlotB sV = true)
    (hk : fgLtB k 512 = true) (hA : wm sA = base) (hV : wm sV = val) (hlt : base + k < 2 ^ w)
    (hrem : 138 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV sA) (eC k)) (eV sV)) wm om rem =
        some (wm', om, rem') ∧
      rem - 138 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' (base + k) = val ∧
      (∀ a, 32 ≤ a → a ≠ base + k → wm' a = wm a) :=
  hDoStore (fgW1 hw) (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨fgSlot_ltW (fgPowBounds hw).1 hsA, trivial⟩ (fgSlot_ltW (fgPowBounds hw).1 hsV)
    hwm ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (fgEvalVar hA)
      (evalHExpr_const (lt_of_lt_of_le (fgLt_ok hk) (fgPowBounds hw).2.1)) hlt)
    (fgEvalVar hV) hrem

private lemma fgStore2 {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (sA s0 s1 : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {base v0 v1 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hsA : fgSlotB sA = true) (hs0 : fgSlotB s0 = true)
    (hs1 : fgSlotB s1 = true) (hge : 300 ≤ base) (hlt : base + 1 < 2 ^ w)
    (hA : wm sA = base) (h0 : wm s0 = v0) (h1 : wm s1 = v1) (hrem : 216 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [hStore (eV sA) (eV s0),
        hStore (eAdd (eV sA) (eC 1)) (eV s1)]) wm om rem = some (wm', om, rem') ∧
      rem - 216 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' base = v0 ∧ wm' (base + 1) = v1 ∧
      (∀ x, 32 ≤ x → (x < base ∨ base + 2 ≤ x) → wm' x = wm x) ∧
      (∀ s, fgSlotB s = true → wm' s = wm s) := by
  obtain ⟨w1, r1, e1, hr1, hw1, hv0, hf1⟩ :=
    fgStoreVV R A u Dc hw sA s0 om rem hwm hsA hs0 hA h0 (by omega)
  have hA1 : w1 sA = base :=
    (hf1 sA (fgSlot_ge32 hsA) (Nat.ne_of_lt (fgLt300 hsA hge))).trans hA
  have h1' : w1 s1 = v1 :=
    (hf1 s1 (fgSlot_ge32 hs1) (Nat.ne_of_lt (fgLt300 hs1 hge))).trans h1
  obtain ⟨w2, r2, e2, hr2, hw2, hv1, hf2⟩ :=
    fgStoreAddCV R A u Dc hw sA 1 s1 om r1 hw1 hsA hs1 rfl hA1 h1' hlt (by omega)
  have hfr : ∀ x, 32 ≤ x → (x < base ∨ base + 2 ≤ x) → w2 x = wm x := fun x hx hrg =>
    (hf2 x hx (by omega)).trans (hf1 x hx (by omega))
  exact ⟨w2, r2, hMemStmt_seq_eq (fgW1 hw) hwm e1 e2, by omega, hw2,
    (hf2 base (fgGe32 hge) (by omega)).trans hv0, hv1, hfr,
    fun s hs => hfr s (fgSlot_ge32 hs) (Or.inl (fgLt300 hs hge))⟩

private lemma fgStore3 {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (sA s0 s1 s2 : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {base v0 v1 v2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hsA : fgSlotB sA = true) (hs0 : fgSlotB s0 = true)
    (hs1 : fgSlotB s1 = true) (hs2 : fgSlotB s2 = true)
    (hge : 300 ≤ base) (hlt : base + 2 < 2 ^ w)
    (hA : wm sA = base) (h0 : wm s0 = v0) (h1 : wm s1 = v1) (h2 : wm s2 = v2)
    (hrem : 354 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [hStore (eV sA) (eV s0),
        hStore (eAdd (eV sA) (eC 1)) (eV s1),
        hStore (eAdd (eV sA) (eC 2)) (eV s2)]) wm om rem = some (wm', om, rem') ∧
      rem - 354 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' base = v0 ∧ wm' (base + 1) = v1 ∧ wm' (base + 2) = v2 ∧
      (∀ x, 32 ≤ x → (x < base ∨ base + 3 ≤ x) → wm' x = wm x) ∧
      (∀ s, fgSlotB s = true → wm' s = wm s) := by
  obtain ⟨w1, r1, e1, hr1, hw1, hv0, hv1, hf1, hs1'⟩ :=
    fgStore2 R A u Dc hw sA s0 s1 om rem hwm hsA hs0 hs1 hge (by omega) hA h0 h1 (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, hv2, hf2⟩ :=
    fgStoreAddCV R A u Dc hw sA 2 s2 om r1 hw1 hsA hs2 rfl
      ((hs1' sA hsA).trans hA) ((hs1' s2 hs2).trans h2) hlt (by omega)
  have hfr : ∀ x, 32 ≤ x → (x < base ∨ base + 3 ≤ x) → w2 x = wm x := fun x hx hrg =>
    (hf2 x hx (by omega)).trans (hf1 x hx (by omega))
  exact ⟨w2, r2, fgSeqApp1 (fgW1 hw) hwm e1 e2 (List.cons_ne_nil _ _),
    fgSubTrans (c3 := 354) hr1 hr2 rfl, hw2,
    (hf2 base (fgGe32 hge) (by omega)).trans hv0,
    (hf2 (base + 1) (fgGeAdd (fgGe32 hge) 1) (by omega)).trans hv1, hv2, hfr,
    fun s hs => hfr s (fgSlot_ge32 hs) (Or.inl (fgLt300 hs hge))⟩

private lemma fgStore4 {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (sA s0 s1 s2 s3 : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {base v0 v1 v2 v3 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hsA : fgSlotB sA = true) (hs0 : fgSlotB s0 = true)
    (hs1 : fgSlotB s1 = true) (hs2 : fgSlotB s2 = true) (hs3 : fgSlotB s3 = true)
    (hge : 300 ≤ base) (hlt : base + 3 < 2 ^ w)
    (hA : wm sA = base) (h0 : wm s0 = v0) (h1 : wm s1 = v1) (h2 : wm s2 = v2)
    (h3 : wm s3 = v3) (hrem : 492 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [hStore (eV sA) (eV s0),
        hStore (eAdd (eV sA) (eC 1)) (eV s1), hStore (eAdd (eV sA) (eC 2)) (eV s2),
        hStore (eAdd (eV sA) (eC 3)) (eV s3)]) wm om rem = some (wm', om, rem') ∧
      rem - 492 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      (wm' base = v0 ∧ wm' (base + 1) = v1 ∧ wm' (base + 2) = v2 ∧ wm' (base + 3) = v3) ∧
      (∀ x, 32 ≤ x → (x < base ∨ base + 4 ≤ x) → wm' x = wm x) ∧
      (∀ s, fgSlotB s = true → wm' s = wm s) := by
  obtain ⟨w1, r1, e1, hr1, hw1, hv0, hv1, hv2, hf1, hs1'⟩ :=
    fgStore3 R A u Dc hw sA s0 s1 s2 om rem hwm hsA hs0 hs1 hs2 hge (by omega)
      hA h0 h1 h2 (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, hv3, hf2⟩ :=
    fgStoreAddCV R A u Dc hw sA 3 s3 om r1 hw1 hsA hs3 rfl
      ((hs1' sA hsA).trans hA) ((hs1' s3 hs3).trans h3) hlt (by omega)
  have hfr : ∀ x, 32 ≤ x → (x < base ∨ base + 4 ≤ x) → w2 x = wm x := fun x hx hrg =>
    (hf2 x hx (by omega)).trans (hf1 x hx (by omega))
  have hb32 := fgGe32 hge
  exact ⟨w2, r2, fgSeqApp1 (fgW1 hw) hwm e1 e2 (List.cons_ne_nil _ _),
    fgSubTrans (c3 := 492) hr1 hr2 rfl, hw2,
    ⟨(hf2 base hb32 (by omega)).trans hv0,
     (hf2 (base + 1) (fgGeAdd hb32 1) (by omega)).trans hv1,
     (hf2 (base + 2) (fgGeAdd hb32 2) (by omega)).trans hv2, hv3⟩, hfr,
    fun s hs => hfr s (fgSlot_ge32 hs) (Or.inl (fgLt300 hs hge))⟩

private lemma fgStore5 {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (sA s0 s1 s2 s3 s4 : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {base v0 v1 v2 v3 v4 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hsA : fgSlotB sA = true) (hs0 : fgSlotB s0 = true)
    (hs1 : fgSlotB s1 = true) (hs2 : fgSlotB s2 = true) (hs3 : fgSlotB s3 = true)
    (hs4 : fgSlotB s4 = true) (hge : 300 ≤ base) (hlt : base + 4 < 2 ^ w)
    (hA : wm sA = base) (h0 : wm s0 = v0) (h1 : wm s1 = v1) (h2 : wm s2 = v2)
    (h3 : wm s3 = v3) (h4 : wm s4 = v4) (hrem : 630 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [hStore (eV sA) (eV s0),
        hStore (eAdd (eV sA) (eC 1)) (eV s1), hStore (eAdd (eV sA) (eC 2)) (eV s2),
        hStore (eAdd (eV sA) (eC 3)) (eV s3),
        hStore (eAdd (eV sA) (eC 4)) (eV s4)]) wm om rem = some (wm', om, rem') ∧
      rem - 630 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      (wm' base = v0 ∧ wm' (base + 1) = v1 ∧ wm' (base + 2) = v2 ∧
        wm' (base + 3) = v3 ∧ wm' (base + 4) = v4) ∧
      (∀ x, 32 ≤ x → (x < base ∨ base + 5 ≤ x) → wm' x = wm x) ∧
      (∀ s, fgSlotB s = true → wm' s = wm s) := by
  obtain ⟨w1, r1, e1, hr1, hw1, ⟨hv0, hv1, hv2, hv3⟩, hf1, hs1'⟩ :=
    fgStore4 R A u Dc hw sA s0 s1 s2 s3 om rem hwm hsA hs0 hs1 hs2 hs3 hge (by omega)
      hA h0 h1 h2 h3 (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, hv4, hf2⟩ :=
    fgStoreAddCV R A u Dc hw sA 4 s4 om r1 hw1 hsA hs4 rfl
      ((hs1' sA hsA).trans hA) ((hs1' s4 hs4).trans h4) hlt (by omega)
  have hfr : ∀ x, 32 ≤ x → (x < base ∨ base + 5 ≤ x) → w2 x = wm x := fun x hx hrg =>
    (hf2 x hx (by omega)).trans (hf1 x hx (by omega))
  have hb32 := fgGe32 hge
  exact ⟨w2, r2, fgSeqApp1 (fgW1 hw) hwm e1 e2 (List.cons_ne_nil _ _),
    fgSubTrans (c3 := 630) hr1 hr2 rfl, hw2,
    ⟨(hf2 base hb32 (by omega)).trans hv0,
     (hf2 (base + 1) (fgGeAdd hb32 1) (by omega)).trans hv1,
     (hf2 (base + 2) (fgGeAdd hb32 2) (by omega)).trans hv2,
     (hf2 (base + 3) (fgGeAdd hb32 3) (by omega)).trans hv3, hv4⟩, hfr,
    fun s hs => hfr s (fgSlot_ge32 hs) (Or.inl (fgLt300 hs hge))⟩

/-! ##### Outgoing-Slot Loop (`outLoop`) -/

private def fgOutBody : MemStmt := mSeqList [
  hAssign dvTmpB (eAdd (eMul (eV dvV) (eV dvCurD)) (eV dvQ)),
  hAssign dvTmpC (eAdd (eV dvCurGraph)
    (eMul (eAdd (eMul (eV dvI) (eV dvCurD)) (eV dvQ)) (eC 6))),
  hAssign dvTmpD (eAdd (eMul (eLoad (eV dvTmpC)) (eV dvTmpA))
    (eXor (eV dvJ) (eLoad (eAdd (eV dvTmpC) (eC 2))))),
  hAssign dvTmpE (eLoad (eAdd (eV dvCurWidths) (eV dvTmpB))),
  hAssign dvTmpF (eAdd (eV dvAux3) (eMul (eV dvTmpB) (eC 3))),
  hStore (eV dvTmpF) (eV dvV),
  hStore (eAdd (eV dvTmpF) (eC 1)) (eV dvTmpD),
  hStore (eAdd (eV dvTmpF) (eC 2)) (eV dvTmpE),
  hAssign dvTmp3 (eAdd (eV dvTmp1) (eMul (eV dvQ) (eC 2))),
  hStore (eV dvTmp3) (eV dvTmpB),
  hStore (eAdd (eV dvTmp3) (eC 1)) (eV dvAux0),
  hAssign dvAux0 (eAdd (eV dvAux0) (eV dvTmpE))
]

private def fgOutBodyClobs : List ℕ :=
  [dvTmpB, dvTmpC, dvTmpD, dvTmpE, dvTmpF, dvTmp3, dvAux0]

private lemma fgOutBody_noStoreOut : fgOutBody.NoStoreOut = true := by
  dsimp only [fgOutBody]
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact hAssign_noStoreOut _ _ | exact hStore_noStoreOut _ _

private lemma fgOutStep {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm' : ℕ → ℕ} (om' : ℕ → ℕ) (rem' : ℕ)
    {graphP widthsP aTblPtr outP posIdx iv jv d p2L q dx disp wv acc : ℕ}
    (hwm' : ∀ a, wm' a < 2 ^ w)
    (hd_half : d < 2 ^ (w - 1)) (hp2L_half : p2L < 2 ^ (w - 1))
    (h_v : wm' dvV = posIdx) (h_d : wm' dvCurD = d) (h_i : wm' dvI = iv)
    (h_j : wm' dvJ = jv) (h_ta : wm' dvTmpA = p2L) (h_cg : wm' dvCurGraph = graphP)
    (h_cw : wm' dvCurWidths = widthsP) (h_a3 : wm' dvAux3 = aTblPtr)
    (h_t1 : wm' dvTmp1 = outP) (h_q : wm' dvQ = q) (h_a0 : wm' dvAux0 = acc)
    (he_ge : 300 ≤ graphP + 6 * (iv * d + q))
    (he_lt : graphP + 6 * (iv * d + q) + 2 < 2 ^ w)
    (hw_ge : 300 ≤ widthsP + (posIdx * d + q))
    (hw_lt : widthsP + (posIdx * d + q) < 2 ^ w)
    (ha_ge : 300 ≤ aTblPtr) (ho_ge : 300 ≤ outP)
    (ha_disj : aTblPtr + 3 * (posIdx * d + q) + 3 ≤ outP)
    (ha_lt : aTblPtr + 3 * (posIdx * d + q) + 2 < 2 ^ w)
    (ho_lt : outP + 2 * q + 1 < 2 ^ w)
    (hdst_lt : dx * p2L + (jv ^^^ disp) < 2 ^ w)
    (hacc_lt : acc + wv < 2 ^ w)
    (hg0 : wm' (graphP + 6 * (iv * d + q)) = dx)
    (hg2 : wm' (graphP + 6 * (iv * d + q) + 2) = disp)
    (hwv : wm' (widthsP + (posIdx * d + q)) = wv)
    (hrem' : fgFromSymGraphStepOutCost w ≤ rem') :
    let aIdx := posIdx * d + q
    let ar := aTblPtr + 3 * aIdx
    ∃ wm1 rem1,
      evalMemStmt w R A u Dc fgOutBody wm' om' rem' = some (wm1, om', rem1) ∧
      rem' - fgFromSymGraphStepOutCost w ≤ rem1 ∧
      wm1 dvAux0 = acc + wv ∧
      wm1 ar = posIdx ∧ wm1 (ar + 1) = dx * p2L + (jv ^^^ disp) ∧ wm1 (ar + 2) = wv ∧
      wm1 (outP + 2 * q) = aIdx ∧ wm1 (outP + 2 * q + 1) = acc ∧
      (∀ x, 32 ≤ x → x ∉ fgOutBodyClobs →
        (x < ar ∨ ar + 3 ≤ x) → (x < outP + 2 * q ∨ outP + 2 * q + 2 ≤ x) →
        wm1 x = wm' x) := by
  intro aIdx ar
  have hw1 := fgW1 hw
  let k := rem' - (460 * w + 2700)
  have hb0 : k + (460 * w + 2700) ≤ rem' := fgRemInit hrem'
  have haIdx_w : posIdx * d + q < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_left _ widthsP) hw_lt
  obtain ⟨w1, r1, e1, hr1, hw1', hv1, hf1⟩ := fgAssignMulAddVVV R A u Dc hw dvTmpB dvV dvCurD dvQ
    om' rem' hwm' rfl rfl rfl h_v h_d h_q hd_half haIdx_w (fgRemUseW hb0 rfl rfl)
  have hb1 : k + (394 * w + 2490) ≤ r1 := fgRemAdvW hb0 hr1 rfl rfl
  obtain ⟨w2, r2, e2, hr2, hw2', hv2, hf2⟩ := fgAssignGraphEntry R A u Dc hw om' r1 hw1'
    (fgFr hf1 h_cg rfl) (fgFr hf1 h_i rfl) (fgFr hf1 h_d rfl) (fgFr hf1 h_q rfl) hd_half
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) he_lt) (fgRemUseW hb1 rfl rfl)
  have hb2 : k + (262 * w + 2124) ≤ r2 := fgRemAdvW hb1 hr2 rfl rfl
  have h2_g0 := (fgFrHeap hf2 rfl he_ge).trans ((fgFrHeap hf1 rfl he_ge).trans hg0)
  have he2_ge := fgGeAdd he_ge 2
  have h2_g2 := (fgFrHeap hf2 rfl he2_ge).trans ((fgFrHeap hf1 rfl he2_ge).trans hg2)
  obtain ⟨w3, r3, e3, hr3, hw3', hv3, hf3⟩ := fgAssignOutDst R A u Dc hw om' r2 hw2' hv2
    (fgFr hf2 (fgFr hf1 h_ta rfl) rfl) (fgFr hf2 (fgFr hf1 h_j rfl) rfl) h2_g0 h2_g2
    (fgGe32 he_ge) he_lt hp2L_half hdst_lt (fgRemUseW hb2 rfl rfl)
  have hb3 : k + (196 * w + 1728) ≤ r3 := fgRemAdvW hb2 hr3 rfl rfl
  have h3_w := (fgFrHeap hf3 rfl hw_ge).trans
    ((fgFrHeap hf2 rfl hw_ge).trans ((fgFrHeap hf1 rfl hw_ge).trans hwv))
  have h3_tb := fgFr hf3 (fgFr hf2 hv1 rfl) rfl
  obtain ⟨w4, r4, e4, hr4, hw4', hv4, hf4⟩ := fgAssignLoadAddVV R A u Dc hw dvTmpE dvCurWidths
    dvTmpB om' r3 hw3' rfl rfl (fgFr hf3 (fgFr hf2 (fgFr hf1 h_cw rfl) rfl) rfl) h3_tb
    (fgGe32 hw_ge) hw_lt h3_w (fgRemUseC hb3 rfl)
  have hb4 : k + (196 * w + 1584) ≤ r4 := fgRemAdvC hb3 hr4 rfl
  have h4_tb := fgFr hf4 h3_tb rfl
  obtain ⟨w5, r5, e5, hr5, hw5', hv5, hf5⟩ := fgAssignAddMulC R A u Dc hw dvTmpF dvAux3 dvTmpB 3
    om' r4 hw4' rfl rfl rfl (fgFr hf4 (fgFr hf3 (fgFr hf2 (fgFr hf1 h_a3 rfl) rfl) rfl) rfl) h4_tb
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) ha_lt) (fgRemUseW hb4 rfl rfl)
  have hb5 : k + (130 * w + 1380) ≤ r5 := fgRemAdvW hb4 hr5 rfl rfl
  have har_ge : 300 ≤ ar := fgGeAdd ha_ge (3 * aIdx)
  have h5_v := fgFr hf5 (fgFr hf4 (fgFr hf3 (fgFr hf2 (fgFr hf1 h_v rfl) rfl) rfl) rfl) rfl
  have h5_td := fgFr hf5 (fgFr hf4 hv3 rfl) rfl
  have h5_te := fgFr hf5 hv4 rfl
  obtain ⟨w8, r8, e678, hr678, hw8', hv6, hv7, hv8, hf678, hs678⟩ :=
    fgStore3 R A u Dc hw dvTmpF dvV dvTmpD dvTmpE om' r5 hw5' rfl rfl rfl rfl har_ge ha_lt
      hv5 h5_v h5_td h5_te (fgRemUseC hb5 rfl)
  have hb8 : k + (130 * w + 1026) ≤ r8 := fgRemAdvC hb5 hr678 rfl
  have h5_t1 := fgFr hf5 (fgFr hf4 (fgFr hf3 (fgFr hf2 (fgFr hf1 h_t1 rfl) rfl) rfl) rfl) rfl
  have h5_q := fgFr hf5 (fgFr hf4 (fgFr hf3 (fgFr hf2 (fgFr hf1 h_q rfl) rfl) rfl) rfl) rfl
  have h5_a0 := fgFr hf5 (fgFr hf4 (fgFr hf3 (fgFr hf2 (fgFr hf1 h_a0 rfl) rfl) rfl) rfl) rfl
  obtain ⟨w9, r9, e9, hr9, hw9', hv9, hf9⟩ := fgAssignAddMulC R A u Dc hw dvTmp3 dvTmp1 dvQ 2
    om' r8 hw8' rfl rfl rfl (fgFrS hs678 h5_t1 rfl) (fgFrS hs678 h5_q rfl)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ 1) ho_lt) (fgRemUseW hb8 rfl rfl)
  have hb9 : k + (64 * w + 822) ≤ r9 := fgRemAdvW hb8 hr9 rfl rfl
  have hoq_ge : 300 ≤ outP + 2 * q := fgGeAdd ho_ge (2 * q)
  have h9_tb := fgFr hf9 (fgFrS hs678 (fgFr hf5 h4_tb rfl) rfl) rfl
  have h9_a0 := fgFr hf9 (fgFrS hs678 h5_a0 rfl) rfl
  obtain ⟨w11, r11, e1011, hr1011, hw11', hv10, hv11, hf1011, hs1011⟩ :=
    fgStore2 R A u Dc hw dvTmp3 dvTmpB dvAux0 om' r9 hw9' rfl rfl rfl hoq_ge ho_lt
      hv9 h9_tb h9_a0 (fgRemUseC hb9 rfl)
  have hb11 : k + (64 * w + 606) ≤ r11 := fgRemAdvC hb9 hr1011 rfl
  have h11_te := fgFrS hs1011 (fgFr hf9 (fgFrS hs678 h5_te rfl) rfl) rfl
  obtain ⟨w12, r12, e12, hr12, _, hv12, hf12⟩ := fgAssignAddVV R A u Dc hw dvAux0 dvAux0 dvTmpE
    om' r11 hw11' rfl rfl (fgFrS hs1011 h9_a0 rfl) h11_te hacc_lt (fgRemUseC hb11 rfl)
  have hb12 : k + (64 * w + 492) ≤ r12 := fgRemAdvC hb11 hr12 rfl
  have htail := fgSeqCons hw1 hw8' e9 (fgSeqApp1 hw1 hw9' e1011 e12 (List.cons_ne_nil _ _))
  have hev : evalMemStmt w R A u Dc fgOutBody wm' om' rem' = some (w12, om', r12) :=
    fgSeqCons hw1 hwm' e1 (fgSeqCons hw1 hw1' e2 (fgSeqCons hw1 hw2' e3
      (fgSeqCons hw1 hw3' e4 (fgSeqCons hw1 hw4' e5
        (fgSeqApp hw1 hw5' e678 htail (List.cons_ne_nil _ _) (List.cons_ne_nil _ _))))))
  have har_pres : ∀ y, 300 ≤ y → y < ar + 3 → w12 y = w8 y := fun y hy hlt =>
    (fgFrHeap hf12 rfl hy).trans
      ((hf1011 y (fgGe32 hy) (Or.inl (Nat.lt_of_lt_of_le hlt
        (Nat.le_trans ha_disj (Nat.le_add_right outP _))))).trans
      (fgFrHeap hf9 rfl hy))
  have hfr : ∀ x, 32 ≤ x → x ∉ fgOutBodyClobs →
      (x < ar ∨ ar + 3 ≤ x) → (x < outP + 2 * q ∨ outP + 2 * q + 2 ≤ x) →
      w12 x = wm' x := fun x hx hnt hrA hrO =>
    (hf12 x hx (fgNe_of_notMem hnt rfl)).trans
      ((hf1011 x hx hrO).trans
      ((hf9 x hx (fgNe_of_notMem hnt rfl)).trans
      ((hf678 x hx hrA).trans
      ((hf5 x hx (fgNe_of_notMem hnt rfl)).trans
      ((hf4 x hx (fgNe_of_notMem hnt rfl)).trans
      ((hf3 x hx (fgNe_of_notMem hnt rfl)).trans
      ((hf2 x hx (fgNe_of_notMem hnt rfl)).trans
      (hf1 x hx (fgNe_of_notMem hnt rfl)))))))))
  exact ⟨w12, r12, hev, fgRemDone hb12, hv12,
    (har_pres ar har_ge (Nat.lt_add_of_pos_right (by decide))).trans hv6,
    (har_pres (ar + 1) (fgGeAdd har_ge 1) (Nat.add_lt_add_left (by decide) ar)).trans hv7,
    (har_pres (ar + 2) (fgGeAdd har_ge 2) (Nat.add_lt_add_left (by decide) ar)).trans hv8,
    (fgFrHeap hf12 rfl hoq_ge).trans hv10,
    (fgFrHeap hf12 rfl (fgGeAdd hoq_ge 1)).trans hv11, hfr⟩

private lemma fgOutDst_eq (cf : CanonCfg) (b : cf.G.Arc → ℕ)
    (ix : Fin cf.nX) (ig : Fin (2 ^ cf.G.L)) (hFin : Fin cf.G.d) :
    let pos := canonPosEquiv cf ⟨ix.val * 2 ^ cf.G.L + ig.val, fgMulAddLt ix.isLt ig.isLt⟩
    let e := ((laneCanonSlots cf.G b).outSlots pos hFin).1
    let dstX := cf.eX.symm (cf.G.dst (cf.eX ix, hFin))
    let displOut := finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, hFin))
    e = ((cf.eX ix, hFin), (finVecEquiv cf.G.L).symm ig) ∧
    ((canonPosEquiv cf).symm (cf.G.arcDst e)).val =
      dstX.val * 2 ^ cf.G.L + (ig.val ^^^ displOut.val) := by
  intro pos e dstX displOut
  have he_eq : e = ((cf.eX ix, hFin), (finVecEquiv cf.G.L).symm ig) := by
    change cf.G.outArc pos hFin = _
    dsimp only [pos]; rw [canonPosEquiv_apply]; rfl
  refine ⟨he_eq, ?_⟩
  let igDst : Fin (2 ^ cf.G.L) :=
    ⟨ig.val ^^^ displOut.val, Nat.xor_lt_two_pow ig.isLt displOut.isLt⟩
  have harc : cf.G.arcDst e = (cf.eX dstX, (finVecEquiv cf.G.L).symm igDst) := by
    rw [he_eq]
    refine Prod.ext (by simp [LaneBaseGraph.arcDst, dstX]) ?_
    apply (finVecEquiv cf.G.L).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change (finVecEquiv cf.G.L ((finVecEquiv cf.G.L).symm ig +
      cf.G.displ (cf.eX ix, hFin))).val = ig.val ^^^ displOut.val
    rw [finVecEquiv_add, Equiv.apply_symm_apply]
  rw [harc, canonPosEquiv_symm]

private lemma fgPrefixTake_le_sum {d : ℕ} (wfn : Fin d → ℕ) (k : ℕ) :
    finPrefixTake wfn k ≤ ∑ j : Fin d, wfn j := by
  dsimp only [finPrefixTake]
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> omega

lemma evalMemStmt_hFG_fromSymGraph_outLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (b : cf.G.Arc → ℕ) {hpLo : ℕ}
    (hd_pos : 0 < cf.G.d) (hd_half : cf.G.d < 2 ^ (w - 1))
    (h2L_half : 2 ^ cf.G.L < 2 ^ (w - 1))
    (h300 : 300 ≤ hpLo)
    (graphP widthsP aTblPtr outP hp0 : ℕ) (ix : Fin cf.nX) (ig : Fin (2 ^ cf.G.L))
    (hGp : hpLo ≤ graphP) (hWp : hpLo ≤ widthsP) (hAT : hp0 ≤ aTblPtr)
    (hOP : hp0 ≤ outP)
    (haDisj : aTblPtr + 3 * (cf.nX * 2 ^ cf.G.L * cf.G.d) ≤ outP)
    (hEnd : outP + 2 * cf.G.d < 2 ^ w)
    (hNB_w : (laneCanonSlots cf.G b).outTotal (canonPosEquiv cf ⟨ix.val * 2 ^ cf.G.L + ig.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left ig.isLt (ix.val * 2 ^ cf.G.L))
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ix.isLt)⟩) < 2 ^ w)
    {wm om : ℕ → ℕ}
    (hGraph : ∀ h : Fin cf.G.d,
      let x := cf.eX ix
      let entry := graphP + 6 * (ix.val * cf.G.d + h.val)
      wm entry = (cf.eX.symm (cf.G.dst (x, h))).val ∧
      wm (entry + 2) = (finVecEquiv cf.G.L (cf.G.displ (x, h))).val)
    (hWidths : ∀ h : Fin cf.G.d,
      let aIdx := (ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val
      wm (widthsP + aIdx) = b ((cf.eX ix, h), (finVecEquiv cf.G.L).symm ig))
    (hDisjG : graphP + 6 * (cf.nX * cf.G.d) ≤ hp0)
    (hDisjW : widthsP + cf.nX * 2 ^ cf.G.L * cf.G.d ≤ hp0)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hG : wm dvCurGraph = graphP) (hW : wm dvCurWidths = widthsP)
    (hD : wm dvCurD = cf.G.d) (hTA : wm dvTmpA = 2 ^ cf.G.L)
    (hA3 : wm dvAux3 = aTblPtr) (hT1 : wm dvTmp1 = outP)
    (hI : wm dvI = ix.val) (hJ : wm dvJ = ig.val)
    (hV : wm dvV = ix.val * 2 ^ cf.G.L + ig.val) (hA0 : wm dvAux0 = 0)
    {rem : ℕ} (hrem : 160 + cf.G.d * (fgFromSymGraphStepOutCost w + 174) ≤ rem) :
    let posIdx := ix.val * 2 ^ cf.G.L + ig.val
    let pos := canonPosEquiv cf ⟨posIdx,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left ig.isLt (ix.val * 2 ^ cf.G.L))
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ix.isLt)⟩
    let S := laneCanonSlots cf.G b
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvQ dvQBnd (eC 0) (eV dvCurD) (mSeqList [
        hAssign dvTmpB (eAdd (eMul (eV dvV) (eV dvCurD)) (eV dvQ)),
        hAssign dvTmpC (eAdd (eV dvCurGraph)
          (eMul (eAdd (eMul (eV dvI) (eV dvCurD)) (eV dvQ)) (eC 6))),
        hAssign dvTmpD (eAdd (eMul (eLoad (eV dvTmpC)) (eV dvTmpA))
          (eXor (eV dvJ) (eLoad (eAdd (eV dvTmpC) (eC 2))))),
        hAssign dvTmpE (eLoad (eAdd (eV dvCurWidths) (eV dvTmpB))),
        hAssign dvTmpF (eAdd (eV dvAux3) (eMul (eV dvTmpB) (eC 3))),
        hStore (eV dvTmpF) (eV dvV),
        hStore (eAdd (eV dvTmpF) (eC 1)) (eV dvTmpD),
        hStore (eAdd (eV dvTmpF) (eC 2)) (eV dvTmpE),
        hAssign dvTmp3 (eAdd (eV dvTmp1) (eMul (eV dvQ) (eC 2))),
        hStore (eV dvTmp3) (eV dvTmpB),
        hStore (eAdd (eV dvTmp3) (eC 1)) (eV dvAux0),
        hAssign dvAux0 (eAdd (eV dvAux0) (eV dvTmpE))
      ])) wm om rem = some (wm', om, rem') ∧
      rem - (160 + cf.G.d * (fgFromSymGraphStepOutCost w + 174)) ≤ rem' ∧
      wm' dvAux0 = S.outTotal pos ∧
      (∀ h : Fin cf.G.d,
        let aIdx := posIdx * cf.G.d + h.val
        let ar := aTblPtr + 3 * aIdx
        let e := (S.outSlots pos h).1
        wm' ar = posIdx ∧
        wm' (ar + 1) = ((canonPosEquiv cf).symm (cf.G.arcDst e)).val ∧
        wm' (ar + 2) = b e ∧
        wm' (outP + 2 * h.val) = aIdx ∧
        wm' (outP + 2 * h.val + 1) = S.outOff pos h) ∧
      (∀ x, 32 ≤ x → x ∉ [dvQ, dvQBnd, dvTmpB, dvTmpC, dvTmpD, dvTmpE, dvTmpF, dvTmp3, dvAux0] →
        (x < aTblPtr + 3 * (posIdx * cf.G.d) ∨
          aTblPtr + 3 * ((posIdx + 1) * cf.G.d) ≤ x) →
        (x < outP ∨ outP + 2 * cf.G.d ≤ x) → wm' x = wm x) := by
  intro posIdx pos S
  have hpow := fgPowBounds hw
  have h300_hp0 : 300 ≤ hp0 := Nat.le_trans (Nat.le_trans h300 hGp)
    (Nat.le_trans (Nat.le_add_right _ _) hDisjG)
  have ha_ge : 300 ≤ aTblPtr := Nat.le_trans h300_hp0 hAT
  have ho_ge : 300 ≤ outP := Nat.le_trans h300_hp0 hOP
  have hhp0_w : hp0 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_trans hOP (Nat.le_add_right _ _)) hEnd
  have hnp_w : cf.nX * 2 ^ cf.G.L < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right _ hd_pos)
      (Nat.le_trans (Nat.le_add_left _ widthsP) hDisjW)) hhp0_w
  have hpos_lt : posIdx < cf.nX * 2 ^ cf.G.L := fgMulAddLt ix.isLt ig.isLt
  have hNB_w' : S.outTotal pos < 2 ^ w := hNB_w
  let d := cf.G.d
  let clobs : List ℕ := [dvQ, dvQBnd, dvTmpB, dvTmpC, dvTmpD, dvTmpE, dvTmpF, dvTmp3, dvAux0]
  let wfn : Fin d → ℕ := fun h => b (S.outSlots pos h).1
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ d ∧ wm' dvQBnd = d ∧ wm' dvQ = d - n ∧
    wm' dvAux0 = finPrefixTake wfn (d - n) ∧
    (∀ h : Fin d, h.val < d - n →
      let aIdx := posIdx * d + h.val
      let ar := aTblPtr + 3 * aIdx
      let e := (S.outSlots pos h).1
      wm' ar = posIdx ∧
      wm' (ar + 1) = ((canonPosEquiv cf).symm (cf.G.arcDst e)).val ∧
      wm' (ar + 2) = b e ∧
      wm' (outP + 2 * h.val) = aIdx ∧
      wm' (outP + 2 * h.val + 1) = S.outOff pos h) ∧
    (∀ x, 32 ≤ x → x ∉ clobs →
      (x < aTblPtr + 3 * (posIdx * d) ∨ aTblPtr + 3 * (posIdx * d + (d - n)) ≤ x) →
      (x < outP ∨ outP + 2 * (d - n) ≤ x) → wm' x = wm x)
  have hfr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hq, ha0, hrows, hkeep⟩
    refine ⟨hn, (heq dvQBnd (fgSlot_ge32 rfl)).symm.trans hb,
      (heq dvQ (fgSlot_ge32 rfl)).symm.trans hq,
      (heq dvAux0 (fgSlot_ge32 rfl)).symm.trans ha0, fun h hh => ?_,
      fun x hx hnt hr1 hr2 => (heq x hx).symm.trans (hkeep x hx hnt hr1 hr2)⟩
    obtain ⟨r0, r1, r2, r3, r4⟩ := hrows h hh
    have ha32 := fgGeAdd (fgGe32 ha_ge) (3 * (posIdx * d + h.val))
    have ho32 := fgGeAdd (fgGe32 ho_ge) (2 * h.val)
    exact ⟨(heq _ ha32).symm.trans r0, (heq _ (fgGeAdd ha32 1)).symm.trans r1,
      (heq _ (fgGeAdd ha32 2)).symm.trans r2, (heq _ ho32).symm.trans r3,
      (heq _ (fgGeAdd ho32 1)).symm.trans r4⟩
  have hinit : ∀ w2, (∀ x, 32 ≤ x → w2 x =
      Function.update (Function.update wm dvQ 0) dvQBnd d x) → Inv (d - 0) w2 := by
    intro w2 h2
    refine ⟨Nat.sub_le d 0, ?_, ?_, ?_,
      fun _ hh => absurd hh (by rw [Nat.sub_zero, Nat.sub_self]; exact Nat.not_lt_zero _),
      fun x hx hnt _ _ => ?_⟩
    · rw [h2 dvQBnd (fgSlot_ge32 rfl), Function.update_self]
    · rw [h2 dvQ (fgSlot_ge32 rfl), Function.update_of_ne (fgNe_ok rfl), Function.update_self,
        Nat.sub_zero, Nat.sub_self]
    · rw [h2 dvAux0 (fgSlot_ge32 rfl), Function.update_of_ne (fgNe_ok rfl),
        Function.update_of_ne (fgNe_ok rfl), hA0, Nat.sub_zero, Nat.sub_self, finPrefixTake_zero]
    · rw [h2 x hx, Function.update_of_ne (fgNe_of_notMem hnt rfl),
        Function.update_of_ne (fgNe_of_notMem hnt rfl)]
  have hlo : ∀ n wm', Inv n wm' → wm' dvQBnd = d ∧ wm' dvQ = d - n ∧
      (0 < n → wm' dvQ < d) :=
    fun _ _ ⟨hn, hb, hq, _⟩ => ⟨hb, hq, fun hp => hq ▸ fgSubLt hp hn⟩
  have hstep : ∀ n wm' om' rem', 0 < n → Inv n wm' → (∀ a, wm' a < 2 ^ w) →
      fgFromSymGraphStepOutCost w ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc fgOutBody wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - fgFromSymGraphStepOutCost w ≤ rem1 ∧
        wm1 dvQ = wm' dvQ ∧ wm1 dvQBnd = wm' dvQBnd ∧
        Inv (n - 1) (Function.update wm1 dvQ (wm' dvQ + 1)) := by
    intro n wm' om' rem' hn_pos ⟨hn_le, hwb, hwq, hwa0, hrows, hkeep⟩ hwm' hrem'
    let q := d - n
    have hq_lt : q < d := fgSubLt hn_pos hn_le
    let hFin : Fin d := ⟨q, hq_lt⟩
    have hlow : ∀ x, 300 ≤ x → x < hp0 → wm' x = wm x := fun x hx1 hx2 =>
      hkeep x (fgGe32 hx1) (fgNotMem_of_ge rfl hx1)
        (Or.inl (Nat.lt_of_lt_of_le hx2 (fgGeAdd hAT _)))
        (Or.inl (Nat.lt_of_lt_of_le hx2 hOP))
    have hreg : ∀ s, fgSlotB s = true → fgNotInB s clobs = true → wm' s = wm s :=
      fun s hs hnt => hkeep s (fgSlot_ge32 hs) (fgNotIn_ok hnt)
        (Or.inl (fgLt300 hs (fgGeAdd ha_ge _))) (Or.inl (fgLt300 hs ho_ge))
    have he_bd := fgEntryBd h300 hGp hDisjG (fgMulAddLt ix.isLt hq_lt)
    have haIdx_lt : posIdx * d + q < cf.nX * 2 ^ cf.G.L * d := fgMulAddLt hpos_lt hq_lt
    have hw_bd := fgWidthBd h300 hWp hDisjW haIdx_lt
    have hslot := fgArcSlotBd haDisj hEnd haIdx_lt hq_lt
    have hdst_eq := fgOutDst_eq cf b ix ig hFin
    let dstX := cf.eX.symm (cf.G.dst (cf.eX ix, hFin))
    let displOut := finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, hFin))
    have hdst_lt : dstX.val * 2 ^ cf.G.L + (ig.val ^^^ displOut.val) < 2 ^ w :=
      Nat.lt_trans (fgMulAddLt dstX.isLt (Nat.xor_lt_two_pow ig.isLt displOut.isLt)) hnp_w
    have hsucc : finPrefixTake wfn (q + 1) = finPrefixTake wfn q + wfn hFin :=
      finPrefixTake_succ wfn hq_lt
    have hacc_lt : finPrefixTake wfn q + wfn hFin < 2 ^ w :=
      hsucc ▸ Nat.lt_of_le_of_lt (fgPrefixTake_le_sum wfn (q + 1)) hNB_w'
    have hg0 := (hlow _ he_bd.1 (fgAddLt he_bd.2 (b := 0) rfl)).trans (hGraph hFin).1
    have hg2 := (hlow _ (fgGeAdd he_bd.1 2) (fgAddLt he_bd.2 rfl)).trans (hGraph hFin).2
    have hwv : wm' (widthsP + (posIdx * d + q)) = wfn hFin :=
      (hlow _ hw_bd.1 hw_bd.2).trans ((hWidths hFin).trans (congrArg b hdst_eq.1).symm)
    obtain ⟨w12, r12, hev, hr12, hv12, har0, har1, har2, ho0, ho1, hstep_fr⟩ :=
      fgOutStep R A u Dc hw om' rem' hwm' hd_half h2L_half
        ((hreg dvV rfl rfl).trans hV) ((hreg dvCurD rfl rfl).trans hD)
        ((hreg dvI rfl rfl).trans hI) ((hreg dvJ rfl rfl).trans hJ)
        ((hreg dvTmpA rfl rfl).trans hTA) ((hreg dvCurGraph rfl rfl).trans hG)
        ((hreg dvCurWidths rfl rfl).trans hW) ((hreg dvAux3 rfl rfl).trans hA3)
        ((hreg dvTmp1 rfl rfl).trans hT1) hwq hwa0
        he_bd.1 (Nat.lt_trans (fgAddLt he_bd.2 rfl) hhp0_w)
        hw_bd.1 (Nat.lt_trans hw_bd.2 hhp0_w) ha_ge ho_ge
        hslot.1 hslot.2.1 hslot.2.2 hdst_lt hacc_lt hg0 hg2 hwv hrem'
    have h12_q : w12 dvQ = wm' dvQ := hstep_fr dvQ (fgSlot_ge32 rfl) (fgNotIn_ok rfl)
      (Or.inl (fgLt300 rfl (fgGeAdd ha_ge _))) (Or.inl (fgLt300 rfl (fgGeAdd ho_ge _)))
    have h12_qb : w12 dvQBnd = wm' dvQBnd := hstep_fr dvQBnd (fgSlot_ge32 rfl) (fgNotIn_ok rfl)
      (Or.inl (fgLt300 rfl (fgGeAdd ha_ge _))) (Or.inl (fgLt300 rfl (fgGeAdd ho_ge _)))
    have hq_succ : d - (n - 1) = q + 1 := fgSubSucc hn_pos hn_le
    refine ⟨w12, om', r12, hev, hr12, h12_q, h12_qb,
      ⟨fgSubLe hn_le, ?_, ?_, ?_, fun h hh => ?_, fun x hx hnt hrA hrO => ?_⟩⟩
    · rw [Function.update_of_ne (fgNe_ok rfl), h12_qb, hwb]
    · rw [Function.update_self, hwq, hq_succ]
    · rw [Function.update_of_ne (fgNe_ok rfl), hv12, ← hsucc, hq_succ]
    · rw [hq_succ] at hh
      dsimp only
      by_cases hhq : h.val = q
      · have hfe : h = hFin := Fin.ext hhq
        subst hfe
        have har_g := fgGeAdd ha_ge (3 * (posIdx * d + q))
        have hoq_g := fgGeAdd ho_ge (2 * q)
        exact ⟨(fgUpdHeap rfl har_g).trans har0,
          (fgUpdHeap rfl (fgGeAdd har_g 1)).trans (har1.trans hdst_eq.2.symm),
          (fgUpdHeap rfl (fgGeAdd har_g 2)).trans har2,
          (fgUpdHeap rfl hoq_g).trans ho0,
          (fgUpdHeap rfl (fgGeAdd hoq_g 1)).trans
            (ho1.trans (finPrefixOff_eq_finPrefixTake wfn hFin).symm)⟩
      · have hh' := fgLtOfLtSuccNe hh hhq
        obtain ⟨r0, r1, r2, r3, r4⟩ := hrows h hh'
        have hup : ∀ y, 300 ≤ y →
            (y < aTblPtr + 3 * (posIdx * d + q) ∨ aTblPtr + 3 * (posIdx * d + q) + 3 ≤ y) →
            (y < outP + 2 * q ∨ outP + 2 * q + 2 ≤ y) →
            Function.update w12 dvQ (wm' dvQ + 1) y = wm' y := fun y hy hya hyo =>
          (fgUpdHeap rfl hy).trans (hstep_fr y (fgGe32 hy) (fgNotMem_of_ge rfl hy) hya hyo)
        have ha_le_oq : aTblPtr + 3 * (posIdx * d + q) ≤ outP + 2 * q :=
          Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_trans hslot.1 (Nat.le_add_right _ _))
        have ⟨o30, o31, o32⟩ := fgOld3Lt (a := aTblPtr) (p := posIdx * d) hh'
        have ⟨o20, o21⟩ := fgOld2Lt (p := outP) hh'
        have har_g := fgGeAdd ha_ge (3 * (posIdx * d + h.val))
        have hoh_g := fgGeAdd ho_ge (2 * h.val)
        exact ⟨(hup _ har_g (Or.inl o30) (Or.inl (Nat.lt_of_lt_of_le o30 ha_le_oq))).trans r0,
          (hup _ (fgGeAdd har_g 1) (Or.inl o31)
            (Or.inl (Nat.lt_of_lt_of_le o31 ha_le_oq))).trans r1,
          (hup _ (fgGeAdd har_g 2) (Or.inl o32)
            (Or.inl (Nat.lt_of_lt_of_le o32 ha_le_oq))).trans r2,
          (hup _ hoh_g (Or.inr (fgGeAdd hslot.1 _)) (Or.inl o20)).trans r3,
          (hup _ (fgGeAdd hoh_g 1) (Or.inr (fgGeAdd (fgGeAdd hslot.1 _) 1)) (Or.inl o21)).trans r4⟩
    · rw [Function.update_of_ne (fgNe_of_notMem hnt rfl)]
      rw [hq_succ] at hrA hrO
      have ⟨hA1, hA2⟩ := fgRange3Step hrA
      have ⟨hO1, hO2⟩ := fgRange2Step hrO
      exact (hstep_fr x hx (fgNotMem_sub hnt rfl) hA1 hO1).trans (hkeep x hx hnt hA2 hO2)
  have he_lo : evalHExpr w R A Dc wm (eC 0) = some 0 := evalHExpr_const (Nat.two_pow_pos w)
  have he_hi : ∀ wm1, (∀ a, 32 ≤ a → a ≠ dvQ → wm1 a = wm a) →
      (eV dvCurD).LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 (eV dvCurD) = some d :=
    fun _ h1 => ⟨trivial, fgEvalVar (fgFr h1 hD rfl)⟩
  obtain ⟨wm', om', rem', hev, hrem', hI0⟩ := evalMemStmt_hForRange_run (fgW1 hw) dvQ dvQBnd
    (fgSlot_ltW hpow.1 rfl) (fgSlot_ltW hpow.1 rfl) (fgNe_ok rfl)
    (eC 0) (eV dvCurD) fgOutBody (fgFromSymGraphStepOutCost w) (by decide) (by decide) trivial
    (fgVarsIn276_ok hpow.1 rfl) wm om rem 0 d hwm trivial he_lo he_hi (Nat.zero_le _)
    (lt_trans hd_half hpow.2.2.2) Inv hfr hinit hlo hstep (fgForRem hrem)
  have hom_eq : om' = om := evalMemStmt_hForRange_om_eq (fgW1 hw) fgOutBody_noStoreOut hev
  subst hom_eq
  refine ⟨wm', rem', hev, fgForRemOut hrem', ?_,
    fun h => hI0.2.2.2.2.1 h (by rw [Nat.sub_zero]; exact h.isLt),
    fun x hx hnt hrA hrO => hI0.2.2.2.2.2 x hx hnt
      (by rwa [Nat.sub_zero, ← Nat.succ_mul]) (by rwa [Nat.sub_zero])⟩
  rw [hI0.2.2.2.1, Nat.sub_zero, finPrefixTake_full]; rfl

/-! ##### Incoming-Slot Loop (`inLoop`) -/

private def fgInBody : MemStmt := mSeqList [
  hAssign dvTmpC (eAdd (eV dvCurGraph)
    (eMul (eAdd (eMul (eV dvI) (eV dvCurD)) (eV dvQ)) (eC 6))),
  hAssign dvTmp4 (eAdd (eMul (eLoad (eAdd (eV dvTmpC) (eC 3))) (eV dvTmpA))
    (eXor (eV dvJ) (eLoad (eAdd (eV dvTmpC) (eC 5))))),
  hAssign dvTmpD (eAdd (eMul (eV dvTmp4) (eV dvCurD))
    (eLoad (eAdd (eV dvTmpC) (eC 4)))),
  hAssign dvTmpE (eLoad (eAdd (eV dvCurWidths) (eV dvTmpD))),
  hAssign dvTmp3 (eAdd (eV dvTmp2) (eMul (eV dvQ) (eC 2))),
  hStore (eV dvTmp3) (eV dvTmpD),
  hStore (eAdd (eV dvTmp3) (eC 1)) (eV dvAux0),
  hAssign dvAux0 (eAdd (eV dvAux0) (eV dvTmpE))
]

private def fgInBodyClobs : List ℕ :=
  [dvTmpC, dvTmp4, dvTmpD, dvTmpE, dvTmp3, dvAux0]

private lemma fgInBody_noStoreOut : fgInBody.NoStoreOut = true := by
  dsimp only [fgInBody]
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact hAssign_noStoreOut _ _ | exact hStore_noStoreOut _ _

private lemma fgInStep {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm' : ℕ → ℕ} (om' : ℕ → ℕ) (rem' : ℕ)
    {graphP widthsP inP iv jv d p2L q bx bs disp wv acc : ℕ}
    (hwm' : ∀ a, wm' a < 2 ^ w)
    (hd_half : d < 2 ^ (w - 1)) (hp2L_half : p2L < 2 ^ (w - 1))
    (h_i : wm' dvI = iv) (h_j : wm' dvJ = jv) (h_d : wm' dvCurD = d)
    (h_ta : wm' dvTmpA = p2L) (h_cg : wm' dvCurGraph = graphP)
    (h_cw : wm' dvCurWidths = widthsP) (h_t2 : wm' dvTmp2 = inP)
    (h_q : wm' dvQ = q) (h_a0 : wm' dvAux0 = acc)
    (he_ge : 300 ≤ graphP + 6 * (iv * d + q))
    (he_lt : graphP + 6 * (iv * d + q) + 5 < 2 ^ w)
    (hinPos_lt : bx * p2L + (jv ^^^ disp) < 2 ^ w)
    (hw_ge : 300 ≤ widthsP + ((bx * p2L + (jv ^^^ disp)) * d + bs))
    (hw_lt : widthsP + ((bx * p2L + (jv ^^^ disp)) * d + bs) < 2 ^ w)
    (hi_ge : 300 ≤ inP) (hi_lt : inP + 2 * q + 1 < 2 ^ w)
    (hacc_lt : acc + wv < 2 ^ w)
    (hg3 : wm' (graphP + 6 * (iv * d + q) + 3) = bx)
    (hg4 : wm' (graphP + 6 * (iv * d + q) + 4) = bs)
    (hg5 : wm' (graphP + 6 * (iv * d + q) + 5) = disp)
    (hwv : wm' (widthsP + ((bx * p2L + (jv ^^^ disp)) * d + bs)) = wv)
    (hrem' : fgFromSymGraphStepInCost w ≤ rem') :
    let inArcIdx := (bx * p2L + (jv ^^^ disp)) * d + bs
    ∃ wm1 rem1,
      evalMemStmt w R A u Dc fgInBody wm' om' rem' = some (wm1, om', rem1) ∧
      rem' - fgFromSymGraphStepInCost w ≤ rem1 ∧
      wm1 dvAux0 = acc + wv ∧
      wm1 (inP + 2 * q) = inArcIdx ∧ wm1 (inP + 2 * q + 1) = acc ∧
      (∀ x, 32 ≤ x → x ∉ fgInBodyClobs →
        (x < inP + 2 * q ∨ inP + 2 * q + 2 ≤ x) → wm1 x = wm' x) := by
  intro inArcIdx
  have hw1 := fgW1 hw
  let k := rem' - (350 * w + 2000)
  have hb0 : k + (350 * w + 2000) ≤ rem' := fgRemInit hrem'
  obtain ⟨w1, r1, e1, hr1, hw1', hv1, hf1⟩ := fgAssignGraphEntry R A u Dc hw om' rem' hwm'
    h_cg h_i h_d h_q hd_half (Nat.lt_of_le_of_lt (Nat.le_add_right _ 5) he_lt)
    (fgRemUseW hb0 rfl rfl)
  have hb1 : k + (218 * w + 1634) ≤ r1 := fgRemAdvW hb0 hr1 rfl rfl
  obtain ⟨w2, r2, e2, hr2, hw2', hv2, hf2⟩ := fgAssignInPos R A u Dc hw om' r1 hw1' hv1
    (fgFr hf1 h_ta rfl) (fgFr hf1 h_j rfl)
    ((fgFrHeap hf1 rfl (fgGeAdd he_ge 3)).trans hg3)
    ((fgFrHeap hf1 rfl (fgGeAdd he_ge 5)).trans hg5)
    (fgGe32 he_ge) he_lt hp2L_half hinPos_lt (fgRemUseW hb1 rfl rfl)
  have hb2 : k + (152 * w + 1178) ≤ r2 := fgRemAdvW hb1 hr2 rfl rfl
  have he4_ge := fgGeAdd he_ge 4
  have h2_g4 := (fgFrHeap hf2 rfl he4_ge).trans ((fgFrHeap hf1 rfl he4_ge).trans hg4)
  have hinArc_w : inArcIdx < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_left _ widthsP) hw_lt
  obtain ⟨w3, r3, e3, hr3, hw3', hv3, hf3⟩ := fgAssignInArc R A u Dc hw om' r2 hw2' hv2
    (fgFr hf2 (fgFr hf1 h_d rfl) rfl) (fgFr hf2 hv1 rfl) h2_g4
    (fgGe32 he_ge) (fgAddLt he_lt rfl) hd_half hinArc_w (fgRemUseW hb2 rfl rfl)
  have hb3 : k + (86 * w + 878) ≤ r3 := fgRemAdvW hb2 hr3 rfl rfl
  have h3_w := (fgFrHeap hf3 rfl hw_ge).trans
    ((fgFrHeap hf2 rfl hw_ge).trans ((fgFrHeap hf1 rfl hw_ge).trans hwv))
  obtain ⟨w4, r4, e4, hr4, hw4', hv4, hf4⟩ := fgAssignLoadAddVV R A u Dc hw dvTmpE dvCurWidths
    dvTmpD om' r3 hw3' rfl rfl (fgFr hf3 (fgFr hf2 (fgFr hf1 h_cw rfl) rfl) rfl) hv3
    (fgGe32 hw_ge) hw_lt h3_w (fgRemUseC hb3 rfl)
  have hb4 : k + (86 * w + 734) ≤ r4 := fgRemAdvC hb3 hr4 rfl
  obtain ⟨w5, r5, e5, hr5, hw5', hv5, hf5⟩ := fgAssignAddMulC R A u Dc hw dvTmp3 dvTmp2 dvQ 2
    om' r4 hw4' rfl rfl rfl
    (fgFr hf4 (fgFr hf3 (fgFr hf2 (fgFr hf1 h_t2 rfl) rfl) rfl) rfl)
    (fgFr hf4 (fgFr hf3 (fgFr hf2 (fgFr hf1 h_q rfl) rfl) rfl) rfl)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ 1) hi_lt) (fgRemUseW hb4 rfl rfl)
  have hb5 : k + (20 * w + 530) ≤ r5 := fgRemAdvW hb4 hr5 rfl rfl
  have hiq_ge := fgGeAdd hi_ge (2 * q)
  have h5_a0 := fgFr hf5 (fgFr hf4 (fgFr hf3 (fgFr hf2 (fgFr hf1 h_a0 rfl) rfl) rfl) rfl) rfl
  obtain ⟨w7, r7, e67, hr67, hw7', hv6, hv7, hf67, hs67⟩ :=
    fgStore2 R A u Dc hw dvTmp3 dvTmpD dvAux0 om' r5 hw5' rfl rfl rfl hiq_ge hi_lt
      hv5 (fgFr hf5 (fgFr hf4 hv3 rfl) rfl) h5_a0 (fgRemUseC hb5 rfl)
  have hb7 : k + (20 * w + 314) ≤ r7 := fgRemAdvC hb5 hr67 rfl
  obtain ⟨w8, r8, e8, hr8, _, hv8, hf8⟩ := fgAssignAddVV R A u Dc hw dvAux0 dvAux0 dvTmpE
    om' r7 hw7' rfl rfl (fgFrS hs67 h5_a0 rfl) (fgFrS hs67 (fgFr hf5 hv4 rfl) rfl)
    hacc_lt (fgRemUseC hb7 rfl)
  have hb8 : k + (20 * w + 200) ≤ r8 := fgRemAdvC hb7 hr8 rfl
  have hev : evalMemStmt w R A u Dc fgInBody wm' om' rem' = some (w8, om', r8) :=
    fgSeqCons hw1 hwm' e1 (fgSeqCons hw1 hw1' e2 (fgSeqCons hw1 hw2' e3
      (fgSeqCons hw1 hw3' e4 (fgSeqCons hw1 hw4' e5
        (fgSeqApp1 hw1 hw5' e67 e8 (List.cons_ne_nil _ _))))))
  have hfr : ∀ x, 32 ≤ x → x ∉ fgInBodyClobs →
      (x < inP + 2 * q ∨ inP + 2 * q + 2 ≤ x) → w8 x = wm' x := fun x hx hnt hr =>
    (hf8 x hx (fgNe_of_notMem hnt rfl)).trans
      ((hf67 x hx hr).trans
      ((hf5 x hx (fgNe_of_notMem hnt rfl)).trans
      ((hf4 x hx (fgNe_of_notMem hnt rfl)).trans
      ((hf3 x hx (fgNe_of_notMem hnt rfl)).trans
      ((hf2 x hx (fgNe_of_notMem hnt rfl)).trans
      (hf1 x hx (fgNe_of_notMem hnt rfl)))))))
  exact ⟨w8, r8, hev, fgRemDone hb8, hv8,
    (fgFrHeap hf8 rfl hiq_ge).trans hv6,
    (fgFrHeap hf8 rfl (fgGeAdd hiq_ge 1)).trans hv7, hfr⟩

private lemma fgInArc_eq (cf : CanonCfg) (b : cf.G.Arc → ℕ) (hd_pos : 0 < cf.G.d)
    (ix : Fin cf.nX) (ig : Fin (2 ^ cf.G.L)) (hFin : Fin cf.G.d) :
    let pos := canonPosEquiv cf ⟨ix.val * 2 ^ cf.G.L + ig.val, fgMulAddLt ix.isLt ig.isLt⟩
    let inA := cf.G.inBase (cf.eX ix) hFin
    let inBX := cf.eX.symm inA.1
    let displIn := finVecEquiv cf.G.L (cf.G.displ inA)
    let igIn : Fin (2 ^ cf.G.L) :=
      ⟨ig.val ^^^ displIn.val, Nat.xor_lt_two_pow ig.isLt displIn.isLt⟩
    ((laneCanonSlots cf.G b).inSlots pos hFin).1 =
      ((cf.eX inBX, inA.2), (finVecEquiv cf.G.L).symm igIn) ∧
    ((canonArcEquiv cf hd_pos).symm ((laneCanonSlots cf.G b).inSlots pos hFin).1).val =
      (inBX.val * 2 ^ cf.G.L + igIn.val) * cf.G.d + inA.2.val := by
  intro pos inA inBX displIn igIn
  have harc : ((laneCanonSlots cf.G b).inSlots pos hFin).1 =
      ((cf.eX inBX, inA.2), (finVecEquiv cf.G.L).symm igIn) := by
    change cf.G.inArc pos hFin = _
    dsimp only [pos]; rw [canonPosEquiv_apply]
    dsimp only [LaneBaseGraph.inArc]
    refine Prod.ext (Prod.ext (cf.eX.apply_symm_apply inA.1).symm rfl) ?_
    apply (finVecEquiv cf.G.L).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change (finVecEquiv cf.G.L ((finVecEquiv cf.G.L).symm ig + cf.G.displ inA)).val =
      ig.val ^^^ displIn.val
    rw [finVecEquiv_add, Equiv.apply_symm_apply]
  exact ⟨harc, by rw [harc, canonArcEquiv_symm]⟩

lemma evalMemStmt_hFG_fromSymGraph_inLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (b : cf.G.Arc → ℕ) {hpLo : ℕ}
    (hd_pos : 0 < cf.G.d) (hd_half : cf.G.d < 2 ^ (w - 1))
    (h2L_half : 2 ^ cf.G.L < 2 ^ (w - 1))
    (h300 : 300 ≤ hpLo)
    (graphP widthsP inP hp0 : ℕ) (ix : Fin cf.nX) (ig : Fin (2 ^ cf.G.L))
    (hGp : hpLo ≤ graphP) (hWp : hpLo ≤ widthsP) (hIP : hp0 ≤ inP)
    (hEnd : inP + 2 * cf.G.d < 2 ^ w)
    (hDisjG : graphP + 6 * (cf.nX * cf.G.d) ≤ hp0)
    (hDisjW : widthsP + cf.nX * 2 ^ cf.G.L * cf.G.d ≤ hp0)
    (hNB_w : (laneCanonSlots cf.G b).nBits (canonPosEquiv cf ⟨ix.val * 2 ^ cf.G.L + ig.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left ig.isLt (ix.val * 2 ^ cf.G.L))
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ix.isLt)⟩) < 2 ^ w)
    {wm om : ℕ → ℕ}
    (hGraph : ∀ h : Fin cf.G.d,
      let x := cf.eX ix
      let entry := graphP + 6 * (ix.val * cf.G.d + h.val)
      let inA := cf.G.inBase x h
      wm entry = (cf.eX.symm (cf.G.dst (x, h))).val ∧
      wm (entry + 2) = (finVecEquiv cf.G.L (cf.G.displ (x, h))).val ∧
      wm (entry + 3) = (cf.eX.symm inA.1).val ∧
      wm (entry + 4) = inA.2.val ∧
      wm (entry + 5) = (finVecEquiv cf.G.L (cf.G.displ inA)).val)
    (hWidths : ∀ (ix' : Fin cf.nX) (ig' : Fin (2 ^ cf.G.L)) (h : Fin cf.G.d),
      let aIdx := (ix'.val * 2 ^ cf.G.L + ig'.val) * cf.G.d + h.val
      wm (widthsP + aIdx) = b ((cf.eX ix', h), (finVecEquiv cf.G.L).symm ig'))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hG : wm dvCurGraph = graphP) (hW : wm dvCurWidths = widthsP)
    (hD : wm dvCurD = cf.G.d) (hTA : wm dvTmpA = 2 ^ cf.G.L)
    (hT2 : wm dvTmp2 = inP) (hI : wm dvI = ix.val) (hJ : wm dvJ = ig.val)
    (hA0 : wm dvAux0 = (laneCanonSlots cf.G b).outTotal (canonPosEquiv cf
      ⟨ix.val * 2 ^ cf.G.L + ig.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left ig.isLt (ix.val * 2 ^ cf.G.L))
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ix.isLt)⟩))
    {rem : ℕ} (hrem : 160 + cf.G.d * (fgFromSymGraphStepInCost w + 174) ≤ rem) :
    let posIdx := ix.val * 2 ^ cf.G.L + ig.val
    let pos := canonPosEquiv cf ⟨posIdx,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left ig.isLt (ix.val * 2 ^ cf.G.L))
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ix.isLt)⟩
    let S := laneCanonSlots cf.G b
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvQ dvQBnd (eC 0) (eV dvCurD) (mSeqList [
        hAssign dvTmpC (eAdd (eV dvCurGraph)
          (eMul (eAdd (eMul (eV dvI) (eV dvCurD)) (eV dvQ)) (eC 6))),
        hAssign dvTmp4 (eAdd (eMul (eLoad (eAdd (eV dvTmpC) (eC 3))) (eV dvTmpA))
          (eXor (eV dvJ) (eLoad (eAdd (eV dvTmpC) (eC 5))))),
        hAssign dvTmpD (eAdd (eMul (eV dvTmp4) (eV dvCurD))
          (eLoad (eAdd (eV dvTmpC) (eC 4)))),
        hAssign dvTmpE (eLoad (eAdd (eV dvCurWidths) (eV dvTmpD))),
        hAssign dvTmp3 (eAdd (eV dvTmp2) (eMul (eV dvQ) (eC 2))),
        hStore (eV dvTmp3) (eV dvTmpD),
        hStore (eAdd (eV dvTmp3) (eC 1)) (eV dvAux0),
        hAssign dvAux0 (eAdd (eV dvAux0) (eV dvTmpE))
      ])) wm om rem = some (wm', om, rem') ∧
      rem - (160 + cf.G.d * (fgFromSymGraphStepInCost w + 174)) ≤ rem' ∧
      wm' dvAux0 = S.nBits pos ∧
      (∀ h : Fin cf.G.d,
        wm' (inP + 2 * h.val) = ((canonArcEquiv cf hd_pos).symm (S.inSlots pos h).1).val ∧
        wm' (inP + 2 * h.val + 1) = S.inOff pos h) ∧
      (∀ x, 32 ≤ x → x ∉ [dvQ, dvQBnd, dvTmpC, dvTmp4, dvTmpD, dvTmpE, dvTmp3, dvAux0] →
        (x < inP ∨ inP + 2 * cf.G.d ≤ x) → wm' x = wm x) := by
  intro posIdx pos S
  have hpow := fgPowBounds hw
  have h300_hp0 : 300 ≤ hp0 := Nat.le_trans (Nat.le_trans h300 hGp)
    (Nat.le_trans (Nat.le_add_right _ _) hDisjG)
  have hi_ge : 300 ≤ inP := Nat.le_trans h300_hp0 hIP
  have hhp0_w : hp0 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_trans hIP (Nat.le_add_right _ _)) hEnd
  have hnp_w : cf.nX * 2 ^ cf.G.L < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right _ hd_pos)
      (Nat.le_trans (Nat.le_add_left _ widthsP) hDisjW)) hhp0_w
  have hNB_w' : S.outTotal pos + S.inTotal pos < 2 ^ w := hNB_w
  let d := cf.G.d
  let clobs : List ℕ := [dvQ, dvQBnd, dvTmpC, dvTmp4, dvTmpD, dvTmpE, dvTmp3, dvAux0]
  let wfn : Fin d → ℕ := fun h => b (S.inSlots pos h).1
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ d ∧ wm' dvQBnd = d ∧ wm' dvQ = d - n ∧
    wm' dvAux0 = S.outTotal pos + finPrefixTake wfn (d - n) ∧
    (∀ h : Fin d, h.val < d - n →
      wm' (inP + 2 * h.val) = ((canonArcEquiv cf hd_pos).symm (S.inSlots pos h).1).val ∧
      wm' (inP + 2 * h.val + 1) = S.inOff pos h) ∧
    (∀ x, 32 ≤ x → x ∉ clobs → (x < inP ∨ inP + 2 * (d - n) ≤ x) → wm' x = wm x)
  have hfr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hq, ha0, hrows, hkeep⟩
    refine ⟨hn, (heq dvQBnd (fgSlot_ge32 rfl)).symm.trans hb,
      (heq dvQ (fgSlot_ge32 rfl)).symm.trans hq,
      (heq dvAux0 (fgSlot_ge32 rfl)).symm.trans ha0, fun h hh => ?_,
      fun x hx hnt hrg => (heq x hx).symm.trans (hkeep x hx hnt hrg)⟩
    have hi32 := fgGeAdd (fgGe32 hi_ge) (2 * h.val)
    exact ⟨(heq _ hi32).symm.trans (hrows h hh).1,
      (heq _ (fgGeAdd hi32 1)).symm.trans (hrows h hh).2⟩
  have hinit : ∀ w2, (∀ x, 32 ≤ x → w2 x =
      Function.update (Function.update wm dvQ 0) dvQBnd d x) → Inv (d - 0) w2 := by
    intro w2 h2
    refine ⟨Nat.sub_le d 0, ?_, ?_, ?_,
      fun _ hh => absurd hh (by rw [Nat.sub_zero, Nat.sub_self]; exact Nat.not_lt_zero _),
      fun x hx hnt _ => ?_⟩
    · rw [h2 dvQBnd (fgSlot_ge32 rfl), Function.update_self]
    · rw [h2 dvQ (fgSlot_ge32 rfl), Function.update_of_ne (fgNe_ok rfl), Function.update_self,
        Nat.sub_zero, Nat.sub_self]
    · rw [h2 dvAux0 (fgSlot_ge32 rfl), Function.update_of_ne (fgNe_ok rfl),
        Function.update_of_ne (fgNe_ok rfl), hA0, Nat.sub_zero, Nat.sub_self, finPrefixTake_zero,
        Nat.add_zero]
    · rw [h2 x hx, Function.update_of_ne (fgNe_of_notMem hnt rfl),
        Function.update_of_ne (fgNe_of_notMem hnt rfl)]
  have hlo : ∀ n wm', Inv n wm' → wm' dvQBnd = d ∧ wm' dvQ = d - n ∧
      (0 < n → wm' dvQ < d) :=
    fun _ _ ⟨hn, hb, hq, _⟩ => ⟨hb, hq, fun hp => hq ▸ fgSubLt hp hn⟩
  have hstep : ∀ n wm' om' rem', 0 < n → Inv n wm' → (∀ a, wm' a < 2 ^ w) →
      fgFromSymGraphStepInCost w ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc fgInBody wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - fgFromSymGraphStepInCost w ≤ rem1 ∧
        wm1 dvQ = wm' dvQ ∧ wm1 dvQBnd = wm' dvQBnd ∧
        Inv (n - 1) (Function.update wm1 dvQ (wm' dvQ + 1)) := by
    intro n wm' om' rem' hn_pos ⟨hn_le, hwb, hwq, hwa0, hrows, hkeep⟩ hwm' hrem'
    let q := d - n
    have hq_lt : q < d := fgSubLt hn_pos hn_le
    let hFin : Fin d := ⟨q, hq_lt⟩
    let inA := cf.G.inBase (cf.eX ix) hFin
    let inBX := cf.eX.symm inA.1
    let displIn := finVecEquiv cf.G.L (cf.G.displ inA)
    let igIn : Fin (2 ^ cf.G.L) :=
      ⟨ig.val ^^^ displIn.val, Nat.xor_lt_two_pow ig.isLt displIn.isLt⟩
    have harc := fgInArc_eq cf b hd_pos ix ig hFin
    have hlow : ∀ x, 300 ≤ x → x < hp0 → wm' x = wm x := fun x hx1 hx2 =>
      hkeep x (fgGe32 hx1) (fgNotMem_of_ge rfl hx1) (Or.inl (Nat.lt_of_lt_of_le hx2 hIP))
    have hreg : ∀ s, fgSlotB s = true → fgNotInB s clobs = true → wm' s = wm s :=
      fun s hs hnt => hkeep s (fgSlot_ge32 hs) (fgNotIn_ok hnt) (Or.inl (fgLt300 hs hi_ge))
    have he_bd := fgEntryBd h300 hGp hDisjG (fgMulAddLt ix.isLt hq_lt)
    have hinPos_lt : inBX.val * 2 ^ cf.G.L + igIn.val < cf.nX * 2 ^ cf.G.L :=
      fgMulAddLt inBX.isLt igIn.isLt
    have hw_bd := fgWidthBd h300 hWp hDisjW (fgMulAddLt hinPos_lt inA.2.isLt)
    have hsucc : finPrefixTake wfn (q + 1) = finPrefixTake wfn q + wfn hFin :=
      finPrefixTake_succ wfn hq_lt
    have hacc_lt : S.outTotal pos + finPrefixTake wfn q + wfn hFin < 2 ^ w := by
      rw [Nat.add_assoc, ← hsucc]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (fgPrefixTake_le_sum wfn (q + 1)) _) hNB_w'
    have hg3 := (hlow _ (fgGeAdd he_bd.1 3) (fgAddLt he_bd.2 rfl)).trans (hGraph hFin).2.2.1
    have hg4 := (hlow _ (fgGeAdd he_bd.1 4) (fgAddLt he_bd.2 rfl)).trans (hGraph hFin).2.2.2.1
    have hg5 := (hlow _ (fgGeAdd he_bd.1 5) he_bd.2).trans (hGraph hFin).2.2.2.2
    have hwv : wm' (widthsP + ((inBX.val * 2 ^ cf.G.L + igIn.val) * d + inA.2.val)) = wfn hFin :=
      (hlow _ hw_bd.1 hw_bd.2).trans
        ((hWidths inBX igIn inA.2).trans (congrArg b harc.1).symm)
    obtain ⟨w8, r8, hev, hr8, hv8, hi0, hi1, hstep_fr⟩ :=
      fgInStep R A u Dc hw om' rem' hwm' hd_half h2L_half
        ((hreg dvI rfl rfl).trans hI) ((hreg dvJ rfl rfl).trans hJ)
        ((hreg dvCurD rfl rfl).trans hD) ((hreg dvTmpA rfl rfl).trans hTA)
        ((hreg dvCurGraph rfl rfl).trans hG) ((hreg dvCurWidths rfl rfl).trans hW)
        ((hreg dvTmp2 rfl rfl).trans hT2) hwq hwa0
        he_bd.1 (Nat.lt_trans he_bd.2 hhp0_w) (Nat.lt_trans hinPos_lt hnp_w)
        hw_bd.1 (Nat.lt_trans hw_bd.2 hhp0_w) hi_ge (fgSlot2Lt hEnd hq_lt) hacc_lt
        hg3 hg4 hg5 hwv hrem'
    have h8_q : w8 dvQ = wm' dvQ := hstep_fr dvQ (fgSlot_ge32 rfl) (fgNotIn_ok rfl)
      (Or.inl (fgLt300 rfl (fgGeAdd hi_ge _)))
    have h8_qb : w8 dvQBnd = wm' dvQBnd := hstep_fr dvQBnd (fgSlot_ge32 rfl) (fgNotIn_ok rfl)
      (Or.inl (fgLt300 rfl (fgGeAdd hi_ge _)))
    have hq_succ : d - (n - 1) = q + 1 := fgSubSucc hn_pos hn_le
    refine ⟨w8, om', r8, hev, hr8, h8_q, h8_qb,
      ⟨fgSubLe hn_le, ?_, ?_, ?_, fun h hh => ?_, fun x hx hnt hrg => ?_⟩⟩
    · rw [Function.update_of_ne (fgNe_ok rfl), h8_qb, hwb]
    · rw [Function.update_self, hwq, hq_succ]
    · rw [Function.update_of_ne (fgNe_ok rfl), hv8, Nat.add_assoc, ← hsucc, hq_succ]
    · rw [hq_succ] at hh
      by_cases hhq : h.val = q
      · have hfe : h = hFin := Fin.ext hhq
        subst hfe
        have hiq_g := fgGeAdd hi_ge (2 * q)
        have hsio : S.inOff pos hFin = S.outTotal pos + finPrefixTake wfn q :=
          congrArg (S.outTotal pos + ·) (finPrefixOff_eq_finPrefixTake wfn hFin)
        exact ⟨(fgUpdHeap rfl hiq_g).trans (hi0.trans harc.2.symm),
          (fgUpdHeap rfl (fgGeAdd hiq_g 1)).trans (hi1.trans hsio.symm)⟩
      · have hh' := fgLtOfLtSuccNe hh hhq
        obtain ⟨r0, r1⟩ := hrows h hh'
        have ⟨o20, o21⟩ := fgOld2Lt (p := inP) hh'
        have hih_g := fgGeAdd hi_ge (2 * h.val)
        exact ⟨(fgUpdHeap rfl hih_g).trans
            ((hstep_fr _ (fgGe32 hih_g) (fgNotMem_of_ge rfl hih_g) (Or.inl o20)).trans r0),
          (fgUpdHeap rfl (fgGeAdd hih_g 1)).trans
            ((hstep_fr _ (fgGe32 (fgGeAdd hih_g 1))
              (fgNotMem_of_ge rfl (fgGeAdd hih_g 1)) (Or.inl o21)).trans r1)⟩
    · rw [Function.update_of_ne (fgNe_of_notMem hnt rfl)]
      rw [hq_succ] at hrg
      have ⟨h1, h2⟩ := fgRange2Step hrg
      exact (hstep_fr x hx (fgNotMem_sub hnt rfl) h1).trans (hkeep x hx hnt h2)
  have he_lo : evalHExpr w R A Dc wm (eC 0) = some 0 := evalHExpr_const (Nat.two_pow_pos w)
  have he_hi : ∀ wm1, (∀ a, 32 ≤ a → a ≠ dvQ → wm1 a = wm a) →
      (eV dvCurD).LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 (eV dvCurD) = some d :=
    fun _ h1 => ⟨trivial, fgEvalVar (fgFr h1 hD rfl)⟩
  obtain ⟨wm', om', rem', hev, hrem', hI0⟩ := evalMemStmt_hForRange_run (fgW1 hw) dvQ dvQBnd
    (fgSlot_ltW hpow.1 rfl) (fgSlot_ltW hpow.1 rfl) (fgNe_ok rfl)
    (eC 0) (eV dvCurD) fgInBody (fgFromSymGraphStepInCost w) (by decide) (by decide) trivial
    (fgVarsIn276_ok hpow.1 rfl) wm om rem 0 d hwm trivial he_lo he_hi (Nat.zero_le _)
    (lt_trans hd_half hpow.2.2.2) Inv hfr hinit hlo hstep (fgForRem hrem)
  have hom_eq : om' = om := evalMemStmt_hForRange_om_eq (fgW1 hw) fgInBody_noStoreOut hev
  subst hom_eq
  refine ⟨wm', rem', hev, fgForRemOut hrem', ?_,
    fun h => hI0.2.2.2.2.1 h (by rw [Nat.sub_zero]; exact h.isLt),
    fun x hx hnt hrg => hI0.2.2.2.2.2 x hx hnt (by rwa [Nat.sub_zero])⟩
  rw [hI0.2.2.2.1, Nat.sub_zero, finPrefixTake_full]; rfl

/-! ##### Heap Size, `SymGraphGeomMem`, and `jLoop` -/

def fgFromSymGraphHeapSz (numPos d : ℕ) : ℕ :=
  4 + 5 * numPos + 7 * (numPos * d)

def fgFromSymGraphJCost (d w : ℕ) : ℕ :=
  280 * w + 2200 + d * (fgFromSymGraphStepOutCost w + fgFromSymGraphStepInCost w + 400)

def SymGraphGeomMem (wm : ℕ → ℕ) (cf : CanonCfg) (b : cf.G.Arc → ℕ)
    (hpLo hp0 : ℕ) : Prop :=
  let G := cf.G
  let d := G.d
  let L := G.L
  let nX := cf.nX
  let numPos := nX * 2 ^ L
  let graphP := wm dvCurGraph
  let widthsP := wm dvCurWidths
  wm dvCurNX = nX ∧
  wm dvCurD = d ∧
  wm dvCurL = L ∧
  wm dvCurNumPos = numPos ∧
  hpLo ≤ graphP ∧
  graphP + 6 * (nX * d) ≤ widthsP ∧
  widthsP + numPos * d ≤ hp0 ∧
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
    wm (widthsP + posIdx * d + h.val) = b ((cf.eX ix, h), g))

private def FGRowOK (cf : CanonCfg) (b : cf.G.Arc → ℕ) (hd_pos : 0 < cf.G.d)
    (vTbl aTbl hpBase : ℕ) (wm' : ℕ → ℕ) (hpHi : ℕ)
    (ix : Fin cf.nX) (ig : Fin (2 ^ cf.G.L)) : Prop :=
  let d := cf.G.d
  let posIdx := ix.val * 2 ^ cf.G.L + ig.val
  let pos := canonPosEquiv cf ⟨posIdx, fgMulAddLt ix.isLt ig.isLt⟩
  let row := vTbl + 5 * posIdx
  let outP := wm' (row + 3)
  let inP := wm' (row + 4)
  let S := laneCanonSlots cf.G b
  wm' row = d ∧ wm' (row + 1) = d ∧ wm' (row + 2) = S.nBits pos ∧
  hpBase ≤ outP ∧ outP + 2 * d ≤ hpHi ∧
  (∀ h : Fin d,
    let aIdx := posIdx * d + h.val
    let ar := aTbl + 3 * aIdx
    let e := (S.outSlots pos h).1
    wm' ar = posIdx ∧
    wm' (ar + 1) = ((canonPosEquiv cf).symm (cf.G.arcDst e)).val ∧
    wm' (ar + 2) = b e ∧
    wm' (outP + 2 * h.val) = aIdx ∧
    wm' (outP + 2 * h.val + 1) = S.outOff pos h) ∧
  hpBase ≤ inP ∧ inP + 2 * d ≤ hpHi ∧
  (∀ h : Fin d,
    wm' (inP + 2 * h.val) = ((canonArcEquiv cf hd_pos).symm (S.inSlots pos h).1).val ∧
    wm' (inP + 2 * h.val + 1) = S.inOff pos h)

private lemma fgRowOK_frame {cf : CanonCfg} {b : cf.G.Arc → ℕ} {hd_pos : 0 < cf.G.d}
    {vTbl aTbl hpBase hpHi1 hpHi2 : ℕ} {w1 w2 : ℕ → ℕ}
    {ix : Fin cf.nX} {ig : Fin (2 ^ cf.G.L)}
    (hR : FGRowOK cf b hd_pos vTbl aTbl hpBase w1 hpHi1 ix ig)
    (hhp : hpHi1 ≤ hpHi2)
    (hrow : ∀ k < 5, w2 (vTbl + 5 * (ix.val * 2 ^ cf.G.L + ig.val) + k) =
      w1 (vTbl + 5 * (ix.val * 2 ^ cf.G.L + ig.val) + k))
    (harc : ∀ (h : Fin cf.G.d) k, k < 3 →
      w2 (aTbl + 3 * ((ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val) + k) =
      w1 (aTbl + 3 * ((ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val) + k))
    (hpool : ∀ x, hpBase ≤ x → x < hpHi1 → w2 x = w1 x) :
    FGRowOK cf b hd_pos vTbl aTbl hpBase w2 hpHi2 ix ig := by
  obtain ⟨r0, r1, r2, o1, o2, ho, i1, i2, hi⟩ := hR
  dsimp only [FGRowOK]
  rw [hrow 3 (by decide), hrow 4 (by decide)]
  refine ⟨(hrow 0 (by decide)).trans r0, (hrow 1 (by decide)).trans r1,
    (hrow 2 (by decide)).trans r2, o1, le_trans o2 hhp, fun h => ?_,
    i1, le_trans i2 hhp, fun h => ?_⟩
  · obtain ⟨a0, a1, a2, o3, o4⟩ := ho h
    have hh := h.isLt
    exact ⟨(harc h 0 (by decide)).trans a0, (harc h 1 (by decide)).trans a1,
      (harc h 2 (by decide)).trans a2,
      (hpool _ (by omega) (by omega)).trans o3,
      (hpool _ (by omega) (by omega)).trans o4⟩
  · obtain ⟨i3, i4⟩ := hi h
    have hh := h.isLt
    exact ⟨(hpool _ (by omega) (by omega)).trans i3,
      (hpool _ (by omega) (by omega)).trans i4⟩

private lemma fgRowOK_congr_ge32 {cf : CanonCfg} {b : cf.G.Arc → ℕ} {hd_pos : 0 < cf.G.d}
    {vTbl aTbl hpBase hpHi1 hpHi2 : ℕ} {w1 w2 : ℕ → ℕ}
    {ix : Fin cf.nX} {ig : Fin (2 ^ cf.G.L)}
    (hv : 300 ≤ vTbl) (ha : 300 ≤ aTbl) (hp : 300 ≤ hpBase)
    (heq : ∀ x, 32 ≤ x → w1 x = w2 x) (hhp : hpHi1 ≤ hpHi2)
    (hR : FGRowOK cf b hd_pos vTbl aTbl hpBase w1 hpHi1 ix ig) :
    FGRowOK cf b hd_pos vTbl aTbl hpBase w2 hpHi2 ix ig :=
  fgRowOK_frame hR hhp
    (fun _ _ => (heq _ (fgGeAdd (fgGeAdd (fgGe32 hv) _) _)).symm)
    (fun _ _ _ => (heq _ (fgGeAdd (fgGeAdd (fgGe32 ha) _) _)).symm)
    (fun _ hx _ => (heq _ (Nat.le_trans (fgGe32 hp) hx)).symm)

private lemma fgRowOK_update_reg {cf : CanonCfg} {b : cf.G.Arc → ℕ} {hd_pos : 0 < cf.G.d}
    {vTbl aTbl hpBase hpHi s val : ℕ} {w1 : ℕ → ℕ}
    {ix : Fin cf.nX} {ig : Fin (2 ^ cf.G.L)}
    (hs : fgLtB s 300 = true) (hv : 300 ≤ vTbl) (ha : 300 ≤ aTbl) (hp : 300 ≤ hpBase)
    (hR : FGRowOK cf b hd_pos vTbl aTbl hpBase w1 hpHi ix ig) :
    FGRowOK cf b hd_pos vTbl aTbl hpBase (Function.update w1 s val) hpHi ix ig :=
  fgRowOK_frame hR le_rfl
    (fun _ _ => fgUpdHeap hs (fgGeAdd (fgGeAdd hv _) _))
    (fun _ _ _ => fgUpdHeap hs (fgGeAdd (fgGeAdd ha _) _))
    (fun _ hx _ => fgUpdHeap hs (Nat.le_trans hp hx))

private lemma fgRowOK_pres_before {cf : CanonCfg} {b : cf.G.Arc → ℕ} {hd_pos : 0 < cf.G.d}
    {vTbl aTbl hpBase numPos lo hi hpHi1 hpHi2 : ℕ} {w1 w2 : ℕ → ℕ}
    {ix : Fin cf.nX} {ig : Fin (2 ^ cf.G.L)}
    (hv : 300 ≤ vTbl) (hva : vTbl + 5 * numPos = aTbl)
    (hap : aTbl + 3 * (numPos * cf.G.d) = hpBase)
    (hlo : ix.val * 2 ^ cf.G.L + ig.val < lo) (hhi : hi ≤ numPos) (hlh : lo ≤ hi)
    (hhp1 : hpHi1 ≤ hpBase + lo * (4 * cf.G.d)) (hhp12 : hpHi1 ≤ hpHi2)
    (hfr : ∀ x, 300 ≤ x →
      (x < vTbl + 5 * lo ∨ vTbl + 5 * hi ≤ x) →
      (x < aTbl + 3 * (lo * cf.G.d) ∨ aTbl + 3 * (hi * cf.G.d) ≤ x) →
      (x < hpBase + lo * (4 * cf.G.d) ∨ hpHi2 ≤ x) → w2 x = w1 x)
    (hR : FGRowOK cf b hd_pos vTbl aTbl hpBase w1 hpHi1 ix ig) :
    FGRowOK cf b hd_pos vTbl aTbl hpBase w2 hpHi2 ix ig := by
  have hhi_d : hi * cf.G.d ≤ numPos * cf.G.d := Nat.mul_le_mul_right _ hhi
  have hlo_d : lo * cf.G.d ≤ hi * cf.G.d := Nat.mul_le_mul_right _ hlh
  refine fgRowOK_frame hR hhp12
    (fun k hk => hfr _ (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    (fun h k hk => by
      have ha : (ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val < lo * cf.G.d :=
        fgMulAddLt hlo h.isLt
      exact hfr _ (by omega) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    (fun x hx1 hx2 => hfr x (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)))

private def fgJPreList : List MemStmt := [
  hAssign dvV (eAdd (eMul (eV dvI) (eV dvTmpA)) (eV dvJ)),
  hAssign dvTmp1 (eV dvHeap),
  hAssign dvTmp2 (eAdd (eV dvHeap) (eMul (eV dvCurD) (eC 2))),
  hAssign dvHeap (eAdd (eV dvHeap) (eMul (eV dvCurD) (eC 4))),
  hAssign dvAux0 (eC 0)
]

private def fgJPostList : List MemStmt := [
  hAssign dvTmp3 (eAdd (eV dvAux2) (eMul (eV dvV) (eC 5))),
  hStore (eV dvTmp3) (eV dvCurD),
  hStore (eAdd (eV dvTmp3) (eC 1)) (eV dvCurD),
  hStore (eAdd (eV dvTmp3) (eC 2)) (eV dvAux0),
  hStore (eAdd (eV dvTmp3) (eC 3)) (eV dvTmp1),
  hStore (eAdd (eV dvTmp3) (eC 4)) (eV dvTmp2)
]

private def fgJBody : MemStmt := mSeqList (fgJPreList ++
  [hForRange dvQ dvQBnd (eC 0) (eV dvCurD) fgOutBody,
   hForRange dvQ dvQBnd (eC 0) (eV dvCurD) fgInBody] ++ fgJPostList)

private def fgJClobs : List ℕ :=
  [dvJ, dvJBnd, dvV, dvTmp1, dvTmp2, dvHeap, dvAux0, dvQ, dvQBnd, dvTmpB, dvTmpC, dvTmpD,
    dvTmpE, dvTmpF, dvTmp3, dvTmp4]

private def fgJBodyClobs : List ℕ :=
  [dvV, dvTmp1, dvTmp2, dvHeap, dvAux0, dvQ, dvQBnd, dvTmpB, dvTmpC, dvTmpD,
    dvTmpE, dvTmpF, dvTmp3, dvTmp4]

private lemma fgJBody_noStoreOut : fgJBody.NoStoreOut = true := by
  dsimp only [fgJBody, fgJPreList, fgJPostList]
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  all_goals try exact hStore_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ fgOutBody_noStoreOut
  · exact hForRange_noStoreOut _ _ _ _ fgInBody_noStoreOut

private lemma fgJPre {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm' : ℕ → ℕ} (om' : ℕ → ℕ) (rem' : ℕ) {iv p2L q d outP : ℕ}
    (hwm' : ∀ a, wm' a < 2 ^ w) (hp2L : p2L < 2 ^ (w - 1))
    (h_i : wm' dvI = iv) (h_ta : wm' dvTmpA = p2L) (h_j : wm' dvJ = q)
    (h_d : wm' dvCurD = d) (h_hp : wm' dvHeap = outP)
    (hpos_w : iv * p2L + q < 2 ^ w) (hout4_w : outP + 4 * d < 2 ^ w)
    (hrem' : 198 * w + 708 ≤ rem') :
    ∃ w5 r5,
      evalMemStmt w R A u Dc (mSeqList fgJPreList) wm' om' rem' = some (w5, om', r5) ∧
      rem' - (198 * w + 708) ≤ r5 ∧ (∀ a, w5 a < 2 ^ w) ∧
      w5 dvV = iv * p2L + q ∧ w5 dvTmp1 = outP ∧ w5 dvTmp2 = outP + 2 * d ∧
      w5 dvHeap = outP + 4 * d ∧ w5 dvAux0 = 0 ∧
      (∀ x, 32 ≤ x → x ∉ [dvV, dvTmp1, dvTmp2, dvHeap, dvAux0] → w5 x = wm' x) := by
  have hw1 := fgW1 hw
  let k := rem' - (198 * w + 708)
  have hb0 : k + (198 * w + 708) ≤ rem' := fgRemInit hrem'
  obtain ⟨w1, r1, e1, hr1, hw1', hv1, hf1⟩ := fgAssignMulAddVVV R A u Dc hw dvV dvI dvTmpA dvJ
    om' rem' hwm' rfl rfl rfl h_i h_ta h_j hp2L hpos_w (fgRemUseW hb0 rfl rfl)
  have hb1 : k + (132 * w + 498) ≤ r1 := fgRemAdvW hb0 hr1 rfl rfl
  have h1_hp := fgFr hf1 h_hp rfl
  obtain ⟨w2, r2, e2, hr2, hw2', hv2, hf2⟩ := fgAssignV R A u Dc hw dvTmp1 dvHeap om' r1 hw1'
    rfl h1_hp (fgRemUseC hb1 rfl)
  have hb2 : k + (132 * w + 450) ≤ r2 := fgRemAdvC hb1 hr2 rfl
  have h2_hp := fgFr hf2 h1_hp rfl
  have h2_d := fgFr hf2 (fgFr hf1 h_d rfl) rfl
  have hout2_w : outP + 2 * d < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d (by decide)) outP) hout4_w
  obtain ⟨w3, r3, e3, hr3, hw3', hv3, hf3⟩ := fgAssignAddMulC R A u Dc hw dvTmp2 dvHeap dvCurD 2
    om' r2 hw2' rfl rfl rfl h2_hp h2_d hout2_w (fgRemUseW hb2 rfl rfl)
  have hb3 : k + (66 * w + 246) ≤ r3 := fgRemAdvW hb2 hr3 rfl rfl
  obtain ⟨w4, r4, e4, hr4, hw4', hv4, hf4⟩ := fgAssignAddMulC R A u Dc hw dvHeap dvHeap dvCurD 4
    om' r3 hw3' rfl rfl rfl (fgFr hf3 h2_hp rfl) (fgFr hf3 h2_d rfl) hout4_w
    (fgRemUseW hb3 rfl rfl)
  have hb4 : k + (0 * w + 42) ≤ r4 := fgRemAdvW hb3 hr4 rfl rfl
  obtain ⟨w5, r5, e5, hr5, hw5', hv5, hf5⟩ := fgAssignC R A u Dc hw dvAux0 0 om' r4 hw4' rfl
    (fgRemUseC hb4 rfl)
  have hb5 : k + (0 * w + 0) ≤ r5 := fgRemAdvC hb4 hr5 rfl
  have hev : evalMemStmt w R A u Dc (mSeqList fgJPreList) wm' om' rem' = some (w5, om', r5) :=
    fgSeqCons hw1 hwm' e1 (fgSeqCons hw1 hw1' e2 (fgSeqCons hw1 hw2' e3
      (hMemStmt_seq_eq hw1 hw3' e4 e5)))
  exact ⟨w5, r5, hev, fgRemDone hb5, hw5',
    fgFr hf5 (fgFr hf4 (fgFr hf3 (fgFr hf2 hv1 rfl) rfl) rfl) rfl,
    fgFr hf5 (fgFr hf4 (fgFr hf3 hv2 rfl) rfl) rfl,
    fgFr hf5 (fgFr hf4 hv3 rfl) rfl, fgFr hf5 hv4 rfl, hv5,
    fun x hx hnt =>
      (hf5 x hx (fgNe_of_notMem hnt rfl)).trans
        ((hf4 x hx (fgNe_of_notMem hnt rfl)).trans
        ((hf3 x hx (fgNe_of_notMem hnt rfl)).trans
        ((hf2 x hx (fgNe_of_notMem hnt rfl)).trans
        (hf1 x hx (fgNe_of_notMem hnt rfl)))))⟩

private lemma fgJPost {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {w7 : ℕ → ℕ} (om' : ℕ → ℕ) (r7 : ℕ) {vTbl posIdx d nb outP inP : ℕ}
    (hw7 : ∀ a, w7 a < 2 ^ w) (hv_ge : 300 ≤ vTbl) (hrow_lt : vTbl + 5 * posIdx + 4 < 2 ^ w)
    (h_a2 : w7 dvAux2 = vTbl) (h_v : w7 dvV = posIdx) (h_d : w7 dvCurD = d)
    (h_a0 : w7 dvAux0 = nb) (h_t1 : w7 dvTmp1 = outP) (h_t2 : w7 dvTmp2 = inP)
    (hrem : 66 * w + 834 ≤ r7) :
    let row := vTbl + 5 * posIdx
    ∃ w13 r13,
      evalMemStmt w R A u Dc (mSeqList fgJPostList) w7 om' r7 = some (w13, om', r13) ∧
      r7 - (66 * w + 834) ≤ r13 ∧
      (w13 row = d ∧ w13 (row + 1) = d ∧ w13 (row + 2) = nb ∧
        w13 (row + 3) = outP ∧ w13 (row + 4) = inP) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp3 → (x < row ∨ row + 5 ≤ x) → w13 x = w7 x) := by
  intro row
  let k := r7 - (66 * w + 834)
  have hb0 : k + (66 * w + 834) ≤ r7 := fgRemInit hrem
  obtain ⟨w8, r8, e8, hr8, hw8, hv8, hf8⟩ := fgAssignAddMulC R A u Dc hw dvTmp3 dvAux2 dvV 5
    om' r7 hw7 rfl rfl rfl h_a2 h_v
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ 4) hrow_lt) (fgRemUseW hb0 rfl rfl)
  have hb1 : k + (0 * w + 630) ≤ r8 := fgRemAdvW hb0 hr8 rfl rfl
  obtain ⟨w13, r13, e9, hr9, _, hvals, hf9, _⟩ :=
    fgStore5 R A u Dc hw dvTmp3 dvCurD dvCurD dvAux0 dvTmp1 dvTmp2 om' r8 hw8
      rfl rfl rfl rfl rfl rfl (fgGeAdd hv_ge (5 * posIdx)) hrow_lt hv8
      (fgFr hf8 h_d rfl) (fgFr hf8 h_d rfl) (fgFr hf8 h_a0 rfl)
      (fgFr hf8 h_t1 rfl) (fgFr hf8 h_t2 rfl) (fgRemUseC hb1 rfl)
  have hb2 : k + (0 * w + 0) ≤ r13 := fgRemAdvC hb1 hr9 rfl
  exact ⟨w13, r13, fgSeqCons (fgW1 hw) hw7 e8 e9, fgRemDone hb2, hvals,
    fun x hx hne hrg => (hf9 x hx hrg).trans (hf8 x hx hne)⟩

private lemma fgJRemSplit {w d rem : ℕ} (h : fgFromSymGraphJCost d w - 174 ≤ rem) :
    (rem - (fgFromSymGraphJCost d w - 174)) +
      ((198 * w + 708) +
        ((160 + d * (fgFromSymGraphStepOutCost w + 174)) +
          ((160 + d * (fgFromSymGraphStepInCost w + 174)) + (66 * w + 834)))) ≤ rem := by
  have hd : d * (fgFromSymGraphStepOutCost w + 174) +
      d * (fgFromSymGraphStepInCost w + 174) ≤
      d * (fgFromSymGraphStepOutCost w + fgFromSymGraphStepInCost w + 400) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left d (by omega)
  dsimp only [fgFromSymGraphJCost] at h ⊢
  omega

private lemma fgJLayout {hp0 numPos d posIdx m : ℕ}
    (hEnd : hp0 + (4 + 5 * numPos + 7 * (numPos * d)) < m) (hpos : posIdx < numPos) :
    let vTbl := hp0 + 4
    let aTbl := vTbl + 5 * numPos
    let hpBase := aTbl + 3 * (numPos * d)
    let outP := hpBase + posIdx * (4 * d)
    posIdx < m ∧ vTbl + 5 * posIdx + 4 < m ∧ vTbl + 5 * posIdx + 5 ≤ aTbl ∧
    aTbl + 3 * (numPos * d) ≤ outP ∧ outP + 4 * d < m ∧
    outP + 2 * d < m ∧ outP + 2 * d + 2 * d < m ∧
    (posIdx + 1) * d ≤ numPos * d ∧
    outP + 4 * d = hpBase + (posIdx + 1) * (4 * d) := by
  have h1 : (posIdx + 1) * (4 * d) ≤ numPos * (4 * d) := Nat.mul_le_mul_right _ hpos
  have h2 : numPos * (4 * d) = 4 * (numPos * d) := by ring
  have h3 : (posIdx + 1) * (4 * d) = posIdx * (4 * d) + 4 * d := by rw [Nat.succ_mul]
  have h4 : (posIdx + 1) * d ≤ numPos * d := Nat.mul_le_mul_right d hpos
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, h4, by omega⟩

private lemma fgJRangeSplit {x vTbl aTbl hpBase base q d : ℕ}
    (hrV : x < vTbl + 5 * base ∨ vTbl + 5 * (base + (q + 1)) ≤ x)
    (hrA : x < aTbl + 3 * (base * d) ∨ aTbl + 3 * ((base + (q + 1)) * d) ≤ x)
    (hrP : x < hpBase + base * (4 * d) ∨ hpBase + (base + q) * (4 * d) + 4 * d ≤ x) :
    let p := base + q
    (x < vTbl + 5 * p ∨ vTbl + 5 * (p + 1) ≤ x) ∧
    (x < aTbl + 3 * (p * d) ∨ aTbl + 3 * ((p + 1) * d) ≤ x) ∧
    (x < hpBase + p * (4 * d) ∨ hpBase + p * (4 * d) + 4 * d ≤ x) ∧
    (x < vTbl + 5 * base ∨ vTbl + 5 * p ≤ x) ∧
    (x < aTbl + 3 * (base * d) ∨ aTbl + 3 * (p * d) ≤ x) ∧
    (x < hpBase + base * (4 * d) ∨ hpBase + p * (4 * d) ≤ x) := by
  have hbd : base * d ≤ (base + q) * d := Nat.mul_le_mul_right d (Nat.le_add_right _ _)
  have hb4 : base * (4 * d) ≤ (base + q) * (4 * d) :=
    Nat.mul_le_mul_right (4 * d) (Nat.le_add_right _ _)
  have hpd : (base + q) * d ≤ (base + q + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ _)
  rw [← Nat.add_assoc] at hrV hrA
  dsimp only
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma fgJPoolSplit {x outP d : ℕ} (h : x < outP ∨ outP + 4 * d ≤ x) :
    (x < outP ∨ outP + 2 * d ≤ x) ∧ (x < outP + 2 * d ∨ outP + 2 * d + 2 * d ≤ x) := by omega

private lemma fgHpStep_eq (hpBase a q d : ℕ) :
    hpBase + (a + q) * (4 * d) + 4 * d = hpBase + (a + (q + 1)) * (4 * d) := by ring

private lemma fgJStep {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (cf : CanonCfg) (b : cf.G.Arc → ℕ) {hpLo hp0 : ℕ} {wm wm' : ℕ → ℕ}
    (om' : ℕ → ℕ) (rem' : ℕ)
    (hd_pos : 0 < cf.G.d) (hd_half : cf.G.d < 2 ^ (w - 1))
    (h2L_half : 2 ^ cf.G.L < 2 ^ (w - 1)) (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hS : SymGraphGeomMem wm cf b hpLo hp0)
    (hEnd : hp0 + fgFromSymGraphHeapSz cf.G.numPos cf.G.d < 2 ^ w)
    (hNB_w : ∀ pos, (laneCanonSlots cf.G b).nBits pos < 2 ^ w)
    (ix : Fin cf.nX) (ig : Fin (2 ^ cf.G.L))
    (hwm' : ∀ a, wm' a < 2 ^ w)
    (hLow : ∀ x, 300 ≤ x → x < hp0 → wm' x = wm x)
    (h_i : wm' dvI = ix.val) (h_j : wm' dvJ = ig.val) (h_ta : wm' dvTmpA = 2 ^ cf.G.L)
    (h_d : wm' dvCurD = cf.G.d) (h_cg : wm' dvCurGraph = wm dvCurGraph)
    (h_cw : wm' dvCurWidths = wm dvCurWidths)
    (h_a2 : wm' dvAux2 = hp0 + 4) (h_a3 : wm' dvAux3 = hp0 + 4 + 5 * cf.G.numPos)
    (h_hp : wm' dvHeap = hp0 + 4 + 5 * cf.G.numPos + 3 * (cf.G.numPos * cf.G.d) +
      (ix.val * 2 ^ cf.G.L + ig.val) * (4 * cf.G.d))
    (hrem' : fgFromSymGraphJCost cf.G.d w - 174 ≤ rem') :
    let d := cf.G.d
    let numPos := cf.G.numPos
    let vTbl := hp0 + 4
    let aTbl := vTbl + 5 * numPos
    let hpBase := aTbl + 3 * (numPos * d)
    let posIdx := ix.val * 2 ^ cf.G.L + ig.val
    let outP := hpBase + posIdx * (4 * d)
    ∃ w13 r13,
      evalMemStmt w R A u Dc fgJBody wm' om' rem' = some (w13, om', r13) ∧
      rem' - (fgFromSymGraphJCost d w - 174) ≤ r13 ∧
      w13 dvHeap = outP + 4 * d ∧
      FGRowOK cf b hd_pos vTbl aTbl hpBase w13 (outP + 4 * d) ix ig ∧
      (∀ x, 32 ≤ x → x ∉ fgJBodyClobs →
        (x < vTbl + 5 * posIdx ∨ vTbl + 5 * (posIdx + 1) ≤ x) →
        (x < aTbl + 3 * (posIdx * d) ∨ aTbl + 3 * ((posIdx + 1) * d) ≤ x) →
        (x < outP ∨ outP + 4 * d ≤ x) → w13 x = wm' x) := by
  intro d numPos vTbl aTbl hpBase posIdx outP
  have hw1 := fgW1 hw
  have h300_hp0 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have hv_ge : 300 ≤ vTbl := fgGeAdd h300_hp0 4
  have ha_ge : 300 ≤ aTbl := fgGeAdd hv_ge _
  have hp_ge : 300 ≤ hpBase := fgGeAdd ha_ge _
  have ho_ge : 300 ≤ outP := fgGeAdd hp_ge _
  let inP := outP + 2 * d
  have hi_ge : 300 ≤ inP := fgGeAdd ho_ge _
  have hhp_le_a : hp0 ≤ aTbl := Nat.le_trans (Nat.le_add_right hp0 4) (Nat.le_add_right _ _)
  have hhp_le_o : hp0 ≤ outP := Nat.le_trans hhp_le_a
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hhp_le_i : hp0 ≤ inP := Nat.le_trans hhp_le_o (Nat.le_add_right _ _)
  have hnp_eq : numPos = cf.nX * 2 ^ cf.G.L := canonCfg_numPos cf
  have hpos_raw : posIdx < cf.nX * 2 ^ cf.G.L := fgMulAddLt ix.isLt ig.isLt
  have hpos_lt : posIdx < numPos := hnp_eq ▸ hpos_raw
  let pos := canonPosEquiv cf ⟨posIdx, hpos_raw⟩
  let S := laneCanonSlots cf.G b
  obtain ⟨hpos_w, hrow_w, hrow_le_a, ha_le_o, hout4_w, hout2_w, hin2_w, hpd_le, _⟩ :=
    fgJLayout (m := 2 ^ w) hEnd hpos_lt
  obtain ⟨_, _, _, _, hgp_m, hgw_m, hwp_m, hG_m, hW_m⟩ := hS
  have hwp_ge : hpLo ≤ wm dvCurWidths :=
    Nat.le_trans hgp_m (Nat.le_trans (Nat.le_add_right _ _) hgw_m)
  have hdisjG : wm dvCurGraph + 6 * (cf.nX * d) ≤ hp0 :=
    Nat.le_trans hgw_m (Nat.le_trans (Nat.le_add_right _ _) hwp_m)
  have hb0 := fgJRemSplit hrem'
  obtain ⟨w5, r5, ePre, hrPre, hw5, h5_v, h5_t1, h5_t2, h5_hp, h5_a0, hf5⟩ :=
    fgJPre R A u Dc hw om' rem' hwm' h2L_half h_i h_ta h_j h_d h_hp hpos_w hout4_w (fgRemUse hb0)
  have hb1 := fgRemAdv hb0 hrPre
  have h5_low : ∀ x, 300 ≤ x → x < hp0 → w5 x = wm x := fun x hx1 hx2 =>
    (hf5 x (fgGe32 hx1) (fgNotMem_of_ge rfl hx1)).trans (hLow x hx1 hx2)
  have h5_r : ∀ s, fgSlotB s = true → fgNotInB s [dvV, dvTmp1, dvTmp2, dvHeap, dvAux0] = true →
      w5 s = wm' s := fun s hs hnt => hf5 s (fgSlot_ge32 hs) (fgNotIn_ok hnt)
  have h5_cg := (h5_r dvCurGraph rfl rfl).trans h_cg
  have h5_cw := (h5_r dvCurWidths rfl rfl).trans h_cw
  have h5_d := (h5_r dvCurD rfl rfl).trans h_d
  have h5_ta := (h5_r dvTmpA rfl rfl).trans h_ta
  have h5_i := (h5_r dvI rfl rfl).trans h_i
  have h5_j := (h5_r dvJ rfl rfl).trans h_j
  have hGraph5 : ∀ h : Fin d,
      w5 (wm dvCurGraph + 6 * (ix.val * d + h.val)) =
        (cf.eX.symm (cf.G.dst (cf.eX ix, h))).val ∧
      w5 (wm dvCurGraph + 6 * (ix.val * d + h.val) + 2) =
        (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h))).val := fun h => by
    have hb := fgEntryBd h300 hgp_m hdisjG (fgMulAddLt ix.isLt h.isLt)
    exact ⟨(h5_low _ hb.1 (fgAddLt hb.2 (b := 0) rfl)).trans (hG_m ix h).1,
      (h5_low _ (fgGeAdd hb.1 2) (fgAddLt hb.2 rfl)).trans (hG_m ix h).2.2.1⟩
  have hW5 : ∀ h : Fin d,
      w5 (wm dvCurWidths + (posIdx * d + h.val)) =
        b ((cf.eX ix, h), (finVecEquiv cf.G.L).symm ig) := fun h => by
    have hb := fgWidthBd h300 hwp_ge hwp_m (fgMulAddLt hpos_raw h.isLt)
    exact (h5_low _ hb.1 hb.2).trans (by rw [← Nat.add_assoc]; exact hW_m ix ig h)
  have hNB_out : S.outTotal pos < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ (S.inTotal pos)) (hNB_w pos)
  have ha_disj_raw : aTbl + 3 * (cf.nX * 2 ^ cf.G.L * d) ≤ outP := by
    rw [← hnp_eq]; exact ha_le_o
  obtain ⟨w6, r6, e6, hr6, ha0_6, h6_out, h6_fr⟩ :=
    evalMemStmt_hFG_fromSymGraph_outLoop (R := R) (A := A) (u := u) (Dc := Dc) (om := om')
      hw cf b hd_pos hd_half h2L_half h300 (wm dvCurGraph) (wm dvCurWidths) aTbl outP hp0 ix ig
      hgp_m hwp_ge hhp_le_a hhp_le_o ha_disj_raw hout2_w hNB_out hGraph5 hW5 hdisjG hwp_m
      hw5 h5_cg h5_cw h5_d h5_ta ((h5_r dvAux3 rfl rfl).trans h_a3) h5_t1 h5_i h5_j h5_v h5_a0
      (fgRemUse hb1)
  have hb2 := fgRemAdv hb1 hr6
  have hw6 := (evalMemStmt_props w R A u Dc hw1 r5 _ w5 om' w6 om' r6 e6 hw5).2
  have h6_r : ∀ s, fgSlotB s = true →
      fgNotInB s [dvQ, dvQBnd, dvTmpB, dvTmpC, dvTmpD, dvTmpE, dvTmpF, dvTmp3, dvAux0] = true →
      w6 s = w5 s := fun s hs hnt =>
    h6_fr s (fgSlot_ge32 hs) (fgNotIn_ok hnt)
      (Or.inl (fgLt300 hs (fgGeAdd ha_ge _))) (Or.inl (fgLt300 hs ho_ge))
  have h6_low : ∀ x, 300 ≤ x → x < hp0 → w6 x = wm x := fun x hx1 hx2 =>
    (h6_fr x (fgGe32 hx1) (fgNotMem_of_ge rfl hx1)
      (Or.inl (Nat.lt_of_lt_of_le hx2 (fgGeAdd hhp_le_a _)))
      (Or.inl (Nat.lt_of_lt_of_le hx2 hhp_le_o))).trans (h5_low x hx1 hx2)
  have hGraph6 : ∀ h : Fin d,
      let x := cf.eX ix; let entry := wm dvCurGraph + 6 * (ix.val * d + h.val)
      let inA := cf.G.inBase x h
      w6 entry = (cf.eX.symm (cf.G.dst (x, h))).val ∧
      w6 (entry + 2) = (finVecEquiv cf.G.L (cf.G.displ (x, h))).val ∧
      w6 (entry + 3) = (cf.eX.symm inA.1).val ∧
      w6 (entry + 4) = inA.2.val ∧
      w6 (entry + 5) = (finVecEquiv cf.G.L (cf.G.displ inA)).val := fun h => by
    have hb := fgEntryBd h300 hgp_m hdisjG (fgMulAddLt ix.isLt h.isLt)
    exact ⟨(h6_low _ hb.1 (fgAddLt hb.2 (b := 0) rfl)).trans (hG_m ix h).1,
      (h6_low _ (fgGeAdd hb.1 2) (fgAddLt hb.2 rfl)).trans (hG_m ix h).2.2.1,
      (h6_low _ (fgGeAdd hb.1 3) (fgAddLt hb.2 rfl)).trans (hG_m ix h).2.2.2.1,
      (h6_low _ (fgGeAdd hb.1 4) (fgAddLt hb.2 rfl)).trans (hG_m ix h).2.2.2.2.1,
      (h6_low _ (fgGeAdd hb.1 5) hb.2).trans (hG_m ix h).2.2.2.2.2⟩
  have hW6 : ∀ (ix' : Fin cf.nX) (ig' : Fin (2 ^ cf.G.L)) (h : Fin d),
      w6 (wm dvCurWidths + ((ix'.val * 2 ^ cf.G.L + ig'.val) * d + h.val)) =
        b ((cf.eX ix', h), (finVecEquiv cf.G.L).symm ig') := fun ix' ig' h => by
    have hb := fgWidthBd h300 hwp_ge hwp_m (fgMulAddLt (fgMulAddLt ix'.isLt ig'.isLt) h.isLt)
    exact (h6_low _ hb.1 hb.2).trans (by rw [← Nat.add_assoc]; exact hW_m ix' ig' h)
  have h6_d := (h6_r dvCurD rfl rfl).trans h5_d
  have h6_t2 := (h6_r dvTmp2 rfl rfl).trans h5_t2
  obtain ⟨w7, r7, e7, hr7, ha0_7, h7_in, h7_fr⟩ :=
    evalMemStmt_hFG_fromSymGraph_inLoop (R := R) (A := A) (u := u) (Dc := Dc) (om := om')
      hw cf b hd_pos hd_half h2L_half h300 (wm dvCurGraph) (wm dvCurWidths) inP hp0 ix ig
      hgp_m hwp_ge hhp_le_i hin2_w hdisjG hwp_m (hNB_w pos) hGraph6 hW6 hw6
      ((h6_r dvCurGraph rfl rfl).trans h5_cg) ((h6_r dvCurWidths rfl rfl).trans h5_cw)
      h6_d ((h6_r dvTmpA rfl rfl).trans h5_ta) h6_t2
      ((h6_r dvI rfl rfl).trans h5_i) ((h6_r dvJ rfl rfl).trans h5_j) ha0_6 (fgRemUse hb2)
  have hb3 := fgRemAdv hb2 hr7
  have hw7 := (evalMemStmt_props w R A u Dc hw1 r6 _ w6 om' w7 om' r7 e7 hw6).2
  have h7_r : ∀ s, fgSlotB s = true →
      fgNotInB s [dvQ, dvQBnd, dvTmpC, dvTmp4, dvTmpD, dvTmpE, dvTmp3, dvAux0] = true →
      w7 s = w6 s := fun s hs hnt =>
    h7_fr s (fgSlot_ge32 hs) (fgNotIn_ok hnt) (Or.inl (fgLt300 hs hi_ge))
  obtain ⟨w13, r13, ePost, hrPost, ⟨hr0', hr1', hr2', hr3', hr4'⟩, hpost_v⟩ :=
    fgJPost R A u Dc hw om' r7 hw7 hv_ge hrow_w
      ((h7_r dvAux2 rfl rfl).trans ((h6_r dvAux2 rfl rfl).trans ((h5_r dvAux2 rfl rfl).trans h_a2)))
      ((h7_r dvV rfl rfl).trans ((h6_r dvV rfl rfl).trans h5_v))
      ((h7_r dvCurD rfl rfl).trans h6_d) ha0_7
      ((h7_r dvTmp1 rfl rfl).trans ((h6_r dvTmp1 rfl rfl).trans h5_t1))
      ((h7_r dvTmp2 rfl rfl).trans h6_t2) (fgRemUse1 hb3)
  have hrem_end := fgRemAdv1 hb3 hrPost
  have hev_mid : evalMemStmt w R A u Dc
      (mSeqList [hForRange dvQ dvQBnd (eC 0) (eV dvCurD) fgOutBody,
        hForRange dvQ dvQBnd (eC 0) (eV dvCurD) fgInBody]) w5 om' r5 = some (w7, om', r7) :=
    hMemStmt_seq_eq hw1 hw5 e6 e7
  have hev : evalMemStmt w R A u Dc fgJBody wm' om' rem' = some (w13, om', r13) :=
    fgSeqApp hw1 hwm'
      (fgSeqApp hw1 hwm' ePre hev_mid (List.cons_ne_nil _ _) (List.cons_ne_nil _ _))
      ePost (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
  have h13_hp : w13 dvHeap = outP + 4 * d :=
    (hpost_v dvHeap (fgSlot_ge32 rfl) (fgNe_ok rfl)
      (Or.inl (fgLt300 rfl (fgGeAdd hv_ge _)))).trans
      ((h7_r dvHeap rfl rfl).trans ((h6_r dvHeap rfl rfl).trans h5_hp))
  have hpost_ge_a : ∀ y, aTbl ≤ y → w13 y = w7 y := fun y hy =>
    hpost_v y (fgGe32 (Nat.le_trans ha_ge hy))
      (Nat.ne_of_gt (fgLt300 rfl (Nat.le_trans ha_ge hy)))
      (Or.inr (Nat.le_trans hrow_le_a hy))
  have hpost_w6 : ∀ y, aTbl ≤ y → y < inP → w13 y = w6 y := fun y hy1 hy2 =>
    (hpost_ge_a y hy1).trans
      (h7_fr y (fgGe32 (Nat.le_trans ha_ge hy1))
        (fgNotMem_of_ge rfl (Nat.le_trans ha_ge hy1)) (Or.inl hy2))
  have ha_le_out : aTbl ≤ outP := Nat.le_trans (Nat.le_add_right _ _) ha_le_o
  have hrow_ok : FGRowOK cf b hd_pos vTbl aTbl hpBase w13 (outP + 4 * d) ix ig := by
    dsimp only [FGRowOK]
    change w13 (vTbl + 5 * posIdx) = d ∧ w13 (vTbl + 5 * posIdx + 1) = d ∧
      w13 (vTbl + 5 * posIdx + 2) = S.nBits pos ∧
      hpBase ≤ w13 (vTbl + 5 * posIdx + 3) ∧
      w13 (vTbl + 5 * posIdx + 3) + 2 * d ≤ outP + 4 * d ∧
      (∀ h : Fin d,
        w13 (aTbl + 3 * (posIdx * d + h.val)) = posIdx ∧
        w13 (aTbl + 3 * (posIdx * d + h.val) + 1) =
          ((canonPosEquiv cf).symm (cf.G.arcDst (S.outSlots pos h).1)).val ∧
        w13 (aTbl + 3 * (posIdx * d + h.val) + 2) = b (S.outSlots pos h).1 ∧
        w13 (w13 (vTbl + 5 * posIdx + 3) + 2 * h.val) = posIdx * d + h.val ∧
        w13 (w13 (vTbl + 5 * posIdx + 3) + 2 * h.val + 1) = S.outOff pos h) ∧
      hpBase ≤ w13 (vTbl + 5 * posIdx + 4) ∧
      w13 (vTbl + 5 * posIdx + 4) + 2 * d ≤ outP + 4 * d ∧
      (∀ h : Fin d,
        w13 (w13 (vTbl + 5 * posIdx + 4) + 2 * h.val) =
          ((canonArcEquiv cf hd_pos).symm (S.inSlots pos h).1).val ∧
        w13 (w13 (vTbl + 5 * posIdx + 4) + 2 * h.val + 1) = S.inOff pos h)
    rw [hr3', hr4']
    have h24 : 2 * d ≤ 4 * d := Nat.mul_le_mul_right d (by decide)
    have hin_le : inP + 2 * d ≤ outP + 4 * d := by
      dsimp only [inP]; rw [Nat.add_assoc, ← Nat.add_mul]
    refine ⟨hr0', hr1', hr2', Nat.le_add_right _ _, Nat.add_le_add_left h24 outP,
      fun h => ?_, Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), hin_le,
      fun h => ?_⟩
    · have ha_lt_np : posIdx * d + h.val < numPos * d :=
        Nat.lt_of_lt_of_le (fgMulAddLt (Nat.lt_succ_self posIdx) h.isLt) hpd_le
      have ha3 : aTbl + 3 * (posIdx * d + h.val) + 3 ≤ inP :=
        Nat.le_trans (fgArcSlotBd ha_le_o hout2_w ha_lt_np h.isLt).1 (Nat.le_add_right _ _)
      have ha_lt_in : ∀ k, fgLtB k 3 = true → aTbl + 3 * (posIdx * d + h.val) + k < inP :=
        fun k hk => Nat.lt_of_lt_of_le (Nat.add_lt_add_left (fgLt_ok hk) _) ha3
      have ⟨ho0, ho1⟩ := fgOld2Lt (p := outP) h.isLt
      obtain ⟨a0, a1, a2, o3, o4⟩ := h6_out h
      exact ⟨(hpost_w6 _ (Nat.le_add_right _ _) (ha_lt_in 0 rfl)).trans a0,
        (hpost_w6 _ (fgGeAdd (Nat.le_add_right _ _) 1) (ha_lt_in 1 rfl)).trans a1,
        (hpost_w6 _ (fgGeAdd (Nat.le_add_right _ _) 2) (ha_lt_in 2 rfl)).trans a2,
        (hpost_w6 _ (fgGeAdd ha_le_out _) ho0).trans o3,
        (hpost_w6 _ (fgGeAdd (fgGeAdd ha_le_out _) 1) ho1).trans o4⟩
    · have ha_le_in : aTbl ≤ inP := Nat.le_trans ha_le_out (Nat.le_add_right _ _)
      exact ⟨(hpost_ge_a _ (fgGeAdd ha_le_in _)).trans (h7_in h).1,
        (hpost_ge_a _ (fgGeAdd (fgGeAdd ha_le_in _) 1)).trans (h7_in h).2⟩
  have hkeep : ∀ x, 32 ≤ x → x ∉ fgJBodyClobs →
      (x < vTbl + 5 * posIdx ∨ vTbl + 5 * (posIdx + 1) ≤ x) →
      (x < aTbl + 3 * (posIdx * d) ∨ aTbl + 3 * ((posIdx + 1) * d) ≤ x) →
      (x < outP ∨ outP + 4 * d ≤ x) → w13 x = wm' x := fun x hx hnt hrV hrA hrP => by
    have ⟨hp1, hp2⟩ := fgJPoolSplit hrP
    rw [Nat.mul_succ, ← Nat.add_assoc] at hrV
    exact (hpost_v x hx (fgNe_of_notMem hnt rfl) hrV).trans
      ((h7_fr x hx (fgNotMem_sub hnt rfl) hp2).trans
      ((h6_fr x hx (fgNotMem_sub hnt rfl) hrA hp1).trans
      (hf5 x hx (fgNotMem_sub hnt rfl))))
  exact ⟨w13, r13, hev, hrem_end, h13_hp, hrow_ok, hkeep⟩

lemma evalMemStmt_hFG_fromSymGraph_jLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (b : cf.G.Arc → ℕ) {hpLo : ℕ} {wm : ℕ → ℕ}
    (hd_pos : 0 < cf.G.d) (hd_half : cf.G.d < 2 ^ (w - 1))
    (h2L_half : 2 ^ cf.G.L < 2 ^ (w - 1)) (h300 : 300 ≤ hpLo)
    (hp0 : ℕ) (hHp0 : hpLo ≤ hp0)
    (hS : SymGraphGeomMem wm cf b hpLo hp0)
    (hEnd : hp0 + fgFromSymGraphHeapSz cf.G.numPos cf.G.d < 2 ^ w)
    (hNB_w : ∀ pos, (laneCanonSlots cf.G b).nBits pos < 2 ^ w)
    (ix : Fin cf.nX)
    {wm0 om : ℕ → ℕ} (hwm0 : ∀ a, wm0 a < 2 ^ w)
    (hLow : ∀ x, 300 ≤ x → x < hp0 → wm0 x = wm x)
    (hG : wm0 dvCurGraph = wm dvCurGraph) (hW : wm0 dvCurWidths = wm dvCurWidths)
    (hD : wm0 dvCurD = cf.G.d) (hTA : wm0 dvTmpA = 2 ^ cf.G.L)
    (hA2 : wm0 dvAux2 = hp0 + 4)
    (hA3 : wm0 dvAux3 = hp0 + 4 + 5 * cf.G.numPos)
    (hI : wm0 dvI = ix.val)
    (hHp : wm0 dvHeap = hp0 + 4 + 5 * cf.G.numPos + 3 * (cf.G.numPos * cf.G.d) +
      ix.val * 2 ^ cf.G.L * (4 * cf.G.d))
    {rem : ℕ} (hrem : 160 + 2 ^ cf.G.L * fgFromSymGraphJCost cf.G.d w ≤ rem) :
    let d := cf.G.d
    let numPos := cf.G.numPos
    let vTbl := hp0 + 4
    let aTbl := vTbl + 5 * numPos
    let hpBase := aTbl + 3 * (numPos * d)
    let jBody := mSeqList [
      hAssign dvV (eAdd (eMul (eV dvI) (eV dvTmpA)) (eV dvJ)),
      hAssign dvTmp1 (eV dvHeap),
      hAssign dvTmp2 (eAdd (eV dvHeap) (eMul (eV dvCurD) (eC 2))),
      hAssign dvHeap (eAdd (eV dvHeap) (eMul (eV dvCurD) (eC 4))),
      hAssign dvAux0 (eC 0),
      hForRange dvQ dvQBnd (eC 0) (eV dvCurD) (mSeqList [
        hAssign dvTmpB (eAdd (eMul (eV dvV) (eV dvCurD)) (eV dvQ)),
        hAssign dvTmpC (eAdd (eV dvCurGraph)
          (eMul (eAdd (eMul (eV dvI) (eV dvCurD)) (eV dvQ)) (eC 6))),
        hAssign dvTmpD (eAdd (eMul (eLoad (eV dvTmpC)) (eV dvTmpA))
          (eXor (eV dvJ) (eLoad (eAdd (eV dvTmpC) (eC 2))))),
        hAssign dvTmpE (eLoad (eAdd (eV dvCurWidths) (eV dvTmpB))),
        hAssign dvTmpF (eAdd (eV dvAux3) (eMul (eV dvTmpB) (eC 3))),
        hStore (eV dvTmpF) (eV dvV),
        hStore (eAdd (eV dvTmpF) (eC 1)) (eV dvTmpD),
        hStore (eAdd (eV dvTmpF) (eC 2)) (eV dvTmpE),
        hAssign dvTmp3 (eAdd (eV dvTmp1) (eMul (eV dvQ) (eC 2))),
        hStore (eV dvTmp3) (eV dvTmpB),
        hStore (eAdd (eV dvTmp3) (eC 1)) (eV dvAux0),
        hAssign dvAux0 (eAdd (eV dvAux0) (eV dvTmpE))
      ]),
      hForRange dvQ dvQBnd (eC 0) (eV dvCurD) (mSeqList [
        hAssign dvTmpC (eAdd (eV dvCurGraph)
          (eMul (eAdd (eMul (eV dvI) (eV dvCurD)) (eV dvQ)) (eC 6))),
        hAssign dvTmp4 (eAdd (eMul (eLoad (eAdd (eV dvTmpC) (eC 3))) (eV dvTmpA))
          (eXor (eV dvJ) (eLoad (eAdd (eV dvTmpC) (eC 5))))),
        hAssign dvTmpD (eAdd (eMul (eV dvTmp4) (eV dvCurD))
          (eLoad (eAdd (eV dvTmpC) (eC 4)))),
        hAssign dvTmpE (eLoad (eAdd (eV dvCurWidths) (eV dvTmpD))),
        hAssign dvTmp3 (eAdd (eV dvTmp2) (eMul (eV dvQ) (eC 2))),
        hStore (eV dvTmp3) (eV dvTmpD),
        hStore (eAdd (eV dvTmp3) (eC 1)) (eV dvAux0),
        hAssign dvAux0 (eAdd (eV dvAux0) (eV dvTmpE))
      ]),
      hAssign dvTmp3 (eAdd (eV dvAux2) (eMul (eV dvV) (eC 5))),
      hStore (eV dvTmp3) (eV dvCurD),
      hStore (eAdd (eV dvTmp3) (eC 1)) (eV dvCurD),
      hStore (eAdd (eV dvTmp3) (eC 2)) (eV dvAux0),
      hStore (eAdd (eV dvTmp3) (eC 3)) (eV dvTmp1),
      hStore (eAdd (eV dvTmp3) (eC 4)) (eV dvTmp2)
    ]
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvJ dvJBnd (eC 0) (eV dvTmpA) jBody)
        wm0 om rem = some (wm', om, rem') ∧
      rem - (160 + 2 ^ cf.G.L * fgFromSymGraphJCost d w) ≤ rem' ∧
      wm' dvHeap = hpBase + ((ix.val + 1) * 2 ^ cf.G.L) * (4 * d) ∧
      (∀ ig : Fin (2 ^ cf.G.L),
        let posIdx := ix.val * 2 ^ cf.G.L + ig.val
        let pos := canonPosEquiv cf ⟨posIdx,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left ig.isLt (ix.val * 2 ^ cf.G.L))
            (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ix.isLt)⟩
        let row := vTbl + 5 * posIdx
        let outP := wm' (row + 3)
        let inP := wm' (row + 4)
        let S := laneCanonSlots cf.G b
        wm' row = d ∧ wm' (row + 1) = d ∧ wm' (row + 2) = S.nBits pos ∧
        hpBase ≤ outP ∧ outP + 2 * d ≤ wm' dvHeap ∧
        (∀ h : Fin d,
          let aIdx := posIdx * d + h.val
          let ar := aTbl + 3 * aIdx
          let e := (S.outSlots pos h).1
          wm' ar = posIdx ∧
          wm' (ar + 1) = ((canonPosEquiv cf).symm (cf.G.arcDst e)).val ∧
          wm' (ar + 2) = b e ∧
          wm' (outP + 2 * h.val) = aIdx ∧
          wm' (outP + 2 * h.val + 1) = S.outOff pos h) ∧
        hpBase ≤ inP ∧ inP + 2 * d ≤ wm' dvHeap ∧
        (∀ h : Fin d,
          wm' (inP + 2 * h.val) = ((canonArcEquiv cf hd_pos).symm (S.inSlots pos h).1).val ∧
          wm' (inP + 2 * h.val + 1) = S.inOff pos h)) ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvJ, dvJBnd, dvV, dvTmp1, dvTmp2, dvHeap, dvAux0, dvQ, dvQBnd, dvTmpB, dvTmpC,
          dvTmpD, dvTmpE, dvTmpF, dvTmp3, dvTmp4] →
        (x < vTbl + 5 * (ix.val * 2 ^ cf.G.L) ∨
          vTbl + 5 * ((ix.val + 1) * 2 ^ cf.G.L) ≤ x) →
        (x < aTbl + 3 * (ix.val * 2 ^ cf.G.L * d) ∨
          aTbl + 3 * ((ix.val + 1) * 2 ^ cf.G.L * d) ≤ x) →
        (x < hpBase + ix.val * 2 ^ cf.G.L * (4 * d) ∨ wm' dvHeap ≤ x) →
        wm' x = wm0 x) := by
  intro d numPos vTbl aTbl hpBase jBody
  have hpow := fgPowBounds hw
  have h300_hp0 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have hv_ge : 300 ≤ vTbl := fgGeAdd h300_hp0 4
  have ha_ge : 300 ≤ aTbl := fgGeAdd hv_ge _
  have hp_ge : 300 ≤ hpBase := fgGeAdd ha_ge _
  have hhp_v : hp0 ≤ vTbl := Nat.le_add_right hp0 4
  have hhp_a : hp0 ≤ aTbl := fgGeAdd hhp_v _
  have hhp_p : hp0 ≤ hpBase := fgGeAdd hhp_a _
  have hnp_eq : numPos = cf.nX * 2 ^ cf.G.L := canonCfg_numPos cf
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ 2 ^ cf.G.L ∧ wm' dvJBnd = 2 ^ cf.G.L ∧ wm' dvJ = 2 ^ cf.G.L - n ∧
    wm' dvHeap = hpBase + (ix.val * 2 ^ cf.G.L + (2 ^ cf.G.L - n)) * (4 * d) ∧
    (∀ ig : Fin (2 ^ cf.G.L), ig.val < 2 ^ cf.G.L - n →
      FGRowOK cf b hd_pos vTbl aTbl hpBase wm' (wm' dvHeap) ix ig) ∧
    (∀ x, 32 ≤ x → x ∉ fgJClobs →
      (x < vTbl + 5 * (ix.val * 2 ^ cf.G.L) ∨
        vTbl + 5 * (ix.val * 2 ^ cf.G.L + (2 ^ cf.G.L - n)) ≤ x) →
      (x < aTbl + 3 * (ix.val * 2 ^ cf.G.L * d) ∨
        aTbl + 3 * ((ix.val * 2 ^ cf.G.L + (2 ^ cf.G.L - n)) * d) ≤ x) →
      (x < hpBase + ix.val * 2 ^ cf.G.L * (4 * d) ∨ wm' dvHeap ≤ x) →
      wm' x = wm0 x)
  have hfr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hj, hhp, hrows, hkeep⟩
    have hhp_eq : w2 dvHeap = w1 dvHeap := (heq dvHeap (fgSlot_ge32 rfl)).symm
    exact ⟨hn, (heq dvJBnd (fgSlot_ge32 rfl)).symm.trans hb,
      (heq dvJ (fgSlot_ge32 rfl)).symm.trans hj, hhp_eq.trans hhp,
      fun ig hig => fgRowOK_congr_ge32 hv_ge ha_ge hp_ge heq (le_of_eq hhp_eq.symm) (hrows ig hig),
      fun x hx hnt hr1 hr2 hr3 =>
        (heq x hx).symm.trans (hkeep x hx hnt hr1 hr2 (hhp_eq ▸ hr3))⟩
  have hinit : ∀ w2, (∀ x, 32 ≤ x → w2 x =
      Function.update (Function.update wm0 dvJ 0) dvJBnd (2 ^ cf.G.L) x) →
      Inv (2 ^ cf.G.L - 0) w2 := by
    intro w2 h2
    refine ⟨Nat.sub_le _ 0, ?_, ?_, ?_,
      fun _ h => absurd h (by rw [Nat.sub_zero, Nat.sub_self]; exact Nat.not_lt_zero _),
      fun x hx hnt _ _ _ => ?_⟩
    · rw [h2 dvJBnd (fgSlot_ge32 rfl), Function.update_self]
    · rw [h2 dvJ (fgSlot_ge32 rfl), Function.update_of_ne (fgNe_ok rfl), Function.update_self,
        Nat.sub_zero, Nat.sub_self]
    · rw [h2 dvHeap (fgSlot_ge32 rfl), Function.update_of_ne (fgNe_ok rfl),
        Function.update_of_ne (fgNe_ok rfl), hHp, Nat.sub_zero, Nat.sub_self]
      exact congrArg (fun t => hpBase + t * (4 * d)) (Nat.add_zero _).symm
    · rw [h2 x hx, Function.update_of_ne (fgNe_of_notMem hnt rfl),
        Function.update_of_ne (fgNe_of_notMem hnt rfl)]
  have hlo : ∀ n wm', Inv n wm' → wm' dvJBnd = 2 ^ cf.G.L ∧ wm' dvJ = 2 ^ cf.G.L - n ∧
      (0 < n → wm' dvJ < 2 ^ cf.G.L) :=
    fun _ _ ⟨hn, hb, hj, _⟩ => ⟨hb, hj, fun hp => hj ▸ fgSubLt hp hn⟩
  have hstep : ∀ n wm' om' rem', 0 < n → Inv n wm' → (∀ a, wm' a < 2 ^ w) →
      fgFromSymGraphJCost d w - 174 ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc fgJBody wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - (fgFromSymGraphJCost d w - 174) ≤ rem1 ∧
        wm1 dvJ = wm' dvJ ∧ wm1 dvJBnd = wm' dvJBnd ∧
        Inv (n - 1) (Function.update wm1 dvJ (wm' dvJ + 1)) := by
    intro n wm' om' rem' hn_pos ⟨hn_le, hwb, hwj, hwhp, hrows, hkeep⟩ hwm' hrem'
    let q := 2 ^ cf.G.L - n
    have hq_lt : q < 2 ^ cf.G.L := fgSubLt hn_pos hn_le
    let ig : Fin (2 ^ cf.G.L) := ⟨q, hq_lt⟩
    let posIdx := ix.val * 2 ^ cf.G.L + q
    have hpos_lt : posIdx < numPos := hnp_eq ▸ fgMulAddLt ix.isLt hq_lt
    have hlow : ∀ x, 300 ≤ x → x < hp0 → wm' x = wm x := fun x hx1 hx2 =>
      (hkeep x (fgGe32 hx1) (fgNotMem_of_ge rfl hx1)
        (Or.inl (Nat.lt_of_lt_of_le hx2 (fgGeAdd hhp_v _)))
        (Or.inl (Nat.lt_of_lt_of_le hx2 (fgGeAdd hhp_a _)))
        (Or.inl (Nat.lt_of_lt_of_le hx2 (fgGeAdd hhp_p _)))).trans (hLow x hx1 hx2)
    have hreg : ∀ s, fgSlotB s = true → fgNotInB s fgJClobs = true → wm' s = wm0 s :=
      fun s hs hnt => hkeep s (fgSlot_ge32 hs) (fgNotIn_ok hnt)
        (Or.inl (fgLt300 hs (fgGeAdd hv_ge _)))
        (Or.inl (fgLt300 hs (fgGeAdd ha_ge _)))
        (Or.inl (fgLt300 hs (fgGeAdd hp_ge _)))
    obtain ⟨w13, r13, hev, hr13, h13_hp0, hrow_cur, hkeep_all⟩ :=
      fgJStep R A u Dc hw cf b om' rem' hd_pos hd_half h2L_half h300 hHp0 hS hEnd hNB_w ix ig
        hwm' hlow ((hreg dvI rfl rfl).trans hI) hwj ((hreg dvTmpA rfl rfl).trans hTA)
        ((hreg dvCurD rfl rfl).trans hD) ((hreg dvCurGraph rfl rfl).trans hG)
        ((hreg dvCurWidths rfl rfl).trans hW) ((hreg dvAux2 rfl rfl).trans hA2)
        ((hreg dvAux3 rfl rfl).trans hA3) hwhp hrem'
    have h13_hp : w13 dvHeap = hpBase + posIdx * (4 * d) + 4 * d := h13_hp0
    have h13_j : w13 dvJ = wm' dvJ := hkeep_all dvJ (fgSlot_ge32 rfl) (fgNotIn_ok rfl)
      (Or.inl (fgLt300 rfl (fgGeAdd hv_ge _)))
      (Or.inl (fgLt300 rfl (fgGeAdd ha_ge _)))
      (Or.inl (fgLt300 rfl (fgGeAdd hp_ge _)))
    have h13_jb : w13 dvJBnd = wm' dvJBnd := hkeep_all dvJBnd (fgSlot_ge32 rfl) (fgNotIn_ok rfl)
      (Or.inl (fgLt300 rfl (fgGeAdd hv_ge _)))
      (Or.inl (fgLt300 rfl (fgGeAdd ha_ge _)))
      (Or.inl (fgLt300 rfl (fgGeAdd hp_ge _)))
    have hq_succ : 2 ^ cf.G.L - (n - 1) = q + 1 := fgSubSucc hn_pos hn_le
    refine ⟨w13, om', r13, hev, hr13, h13_j, h13_jb,
      ⟨fgSubLe hn_le, ?_, ?_, ?_, fun ig' hig' => ?_, fun x hx hnt hrV hrA hrP => ?_⟩⟩
    · rw [Function.update_of_ne (fgNe_ok rfl), h13_jb, hwb]
    · rw [Function.update_self, hwj, hq_succ]
    · rw [Function.update_of_ne (fgNe_ok rfl), h13_hp, hq_succ]
      exact fgHpStep_eq hpBase (ix.val * 2 ^ cf.G.L) q d
    · rw [hq_succ] at hig'
      rw [Function.update_of_ne (fgNe_ok (a := dvHeap) (b := dvJ) rfl), h13_hp]
      refine fgRowOK_update_reg rfl hv_ge ha_ge hp_ge ?_
      by_cases hcur : ig'.val = q
      · have hig_eq : ig' = ig := Fin.ext hcur
        subst hig_eq; exact hrow_cur
      · have hig_old := fgLtOfLtSuccNe hig' hcur
        have hwhp' : wm' dvHeap = hpBase + posIdx * (4 * d) := hwhp
        exact fgRowOK_pres_before hv_ge rfl rfl
          (Nat.add_lt_add_left hig_old (ix.val * 2 ^ cf.G.L)) hpos_lt (Nat.le_succ posIdx)
          (le_of_eq hwhp') (hwhp' ▸ Nat.le_add_right _ (4 * d))
          (fun x hx => hkeep_all x (fgGe32 hx) (fgNotMem_of_ge rfl hx))
          (hrows ig' hig_old)
    · rw [hq_succ] at hrV hrA
      rw [Function.update_of_ne (fgNe_ok (a := dvHeap) (b := dvJ) rfl), h13_hp] at hrP
      rw [Function.update_of_ne (fgNe_of_notMem hnt rfl)]
      obtain ⟨v1, a1, p1, v2, a2, p2⟩ := fgJRangeSplit hrV hrA hrP
      exact (hkeep_all x hx (fgNotMem_sub hnt rfl) v1 a1 p1).trans
        (hkeep x hx hnt v2 a2 (hwhp ▸ p2))
  have he_lo : evalHExpr w R A Dc wm0 (eC 0) = some 0 := evalHExpr_const (Nat.two_pow_pos w)
  have he_hi : ∀ wm1, (∀ a, 32 ≤ a → a ≠ dvJ → wm1 a = wm0 a) →
      (eV dvTmpA).LoadsGe 32 w R A Dc wm1 ∧
      evalHExpr w R A Dc wm1 (eV dvTmpA) = some (2 ^ cf.G.L) :=
    fun _ h1 => ⟨trivial, fgEvalVar (fgFr h1 hTA rfl)⟩
  have hJ_cancel : fgFromSymGraphJCost d w - 174 + 174 = fgFromSymGraphJCost d w :=
    Nat.sub_add_cancel (Nat.le_trans (Nat.le_trans (by decide : 174 ≤ 2200)
      (Nat.le_add_left _ _)) (Nat.le_add_right _ _))
  have hrem_in : 160 + 2 ^ cf.G.L * (fgFromSymGraphJCost d w - 174 + 174) ≤ rem := by
    rw [hJ_cancel]; exact hrem
  obtain ⟨wm', om', rem', hev, hrem', hI0⟩ := evalMemStmt_hForRange_run (fgW1 hw) dvJ dvJBnd
    (fgSlot_ltW hpow.1 rfl) (fgSlot_ltW hpow.1 rfl) (fgNe_ok rfl)
    (eC 0) (eV dvTmpA) fgJBody (fgFromSymGraphJCost d w - 174) (by decide) (by decide) trivial
    (fgVarsIn276_ok hpow.1 rfl) wm0 om rem 0 (2 ^ cf.G.L) hwm0 trivial he_lo he_hi
    (Nat.zero_le _) (lt_trans h2L_half hpow.2.2.2) Inv hfr hinit hlo hstep (fgForRem hrem_in)
  have hom_eq : om' = om := evalMemStmt_hForRange_om_eq (fgW1 hw) fgJBody_noStoreOut hev
  subst hom_eq
  have hrem_out : rem - (160 + 2 ^ cf.G.L * fgFromSymGraphJCost d w) ≤ rem' := by
    have h := fgForRemOut hrem'; rwa [hJ_cancel] at h
  have hix_add : ix.val * 2 ^ cf.G.L + 2 ^ cf.G.L = (ix.val + 1) * 2 ^ cf.G.L :=
    (Nat.succ_mul _ _).symm
  refine ⟨wm', rem', hev, hrem_out, ?_,
    fun ig => hI0.2.2.2.2.1 ig (by rw [Nat.sub_zero]; exact ig.isLt),
    fun x hx hnt hr1 hr2 hr3 => hI0.2.2.2.2.2 x hx hnt
      (by rwa [Nat.sub_zero, hix_add]) (by rwa [Nat.sub_zero, hix_add]) hr3⟩
  rw [hI0.2.2.2.1, Nat.sub_zero, hix_add]

/-! ##### Prologue, `FGMem` Assembly, and Top-Level `hFG_fromSymGraph` -/

private def fgPrologue : List MemStmt := [
  hAssign dvTmpA (eShl (eC 1) (eV dvCurL)),
  hAssign dvK275 (eMul (eV dvCurNumPos) (eV dvCurD)),
  hAssign dvAux1 (eV dvHeap),
  hAssign dvCurFg (eV dvHeap),
  hAssign dvAux2 (eAdd (eV dvHeap) (eC 4)),
  hAssign dvAux3 (eAdd (eV dvAux2) (eMul (eV dvCurNumPos) (eC 5))),
  hAssign dvHeap (eAdd (eV dvAux3) (eMul (eV dvK275) (eC 3))),
  hStore (eV dvAux1) (eV dvCurNumPos),
  hStore (eAdd (eV dvAux1) (eC 1)) (eV dvK275),
  hStore (eAdd (eV dvAux1) (eC 2)) (eV dvAux2),
  hStore (eAdd (eV dvAux1) (eC 3)) (eV dvAux3)
]

private lemma fgPrologueBd {hp0 numPos d m : ℕ}
    (h : hp0 + (4 + 5 * numPos + 7 * (numPos * d)) < m) :
    numPos * d < m ∧ hp0 + 4 < m ∧ hp0 + 4 + 5 * numPos < m ∧
    hp0 + 4 + 5 * numPos + 3 * (numPos * d) < m ∧ hp0 + 3 < m ∧ numPos < m := by omega

private lemma fgGeom_prologue {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {hp0 numPos d L : ℕ}
    (h300_hp0 : 300 ≤ hp0) (hd_half : d < 2 ^ (w - 1)) (h2L_half : 2 ^ L < 2 ^ (w - 1))
    (hEnd' : hp0 + (4 + 5 * numPos + 7 * (numPos * d)) < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w) (hl_m : wm dvCurL = L) (hd_m : wm dvCurD = d)
    (hnp_m' : wm dvCurNumPos = numPos) (hHp : wm dvHeap = hp0)
    (hrem : 200 * w + 1500 ≤ rem) :
    let vTbl := hp0 + 4
    let aTbl := vTbl + 5 * numPos
    let hpBase := aTbl + 3 * (numPos * d)
    ∃ w11 r11,
      evalMemStmt w R A u Dc (mSeqList fgPrologue) wm om rem = some (w11, om, r11) ∧
      rem - (200 * w + 1500) ≤ r11 ∧ (∀ a, w11 a < 2 ^ w) ∧
      w11 dvTmpA = 2 ^ L ∧ w11 dvCurFg = hp0 ∧ w11 dvAux2 = vTbl ∧
      w11 dvAux3 = aTbl ∧ w11 dvHeap = hpBase ∧
      (w11 hp0 = numPos ∧ w11 (hp0 + 1) = numPos * d ∧ w11 (hp0 + 2) = vTbl ∧
        w11 (hp0 + 3) = aTbl) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmpA, dvK275, dvAux1, dvCurFg, dvAux2, dvAux3, dvHeap] →
        (x < hp0 ∨ hp0 + 4 ≤ x) → w11 x = wm x) := by
  intro vTbl aTbl hpBase
  have hw1 := fgW1 hw
  obtain ⟨hnd_w, hv_w, ha_w, hp_w, h3_w, _⟩ := fgPrologueBd hEnd'
  let k := rem - (200 * w + 1500)
  have hb0 : k + (200 * w + 1500) ≤ rem := fgRemInit hrem
  obtain ⟨w1, r1, e1, hr1, hw1', hv1, hf1⟩ := fgAssignShl1 R A u Dc hw dvTmpA dvCurL om rem hwm
    rfl hl_m h2L_half (fgRemUseC hb0 rfl)
  have hb1 : k + (200 * w + 1392) ≤ r1 := fgRemAdvC hb0 hr1 rfl
  have h1_np := fgFr hf1 hnp_m' rfl
  obtain ⟨w2, r2, e2, hr2, hw2', hv2, hf2⟩ := fgAssignMulVV R A u Dc hw dvK275 dvCurNumPos dvCurD
    om r1 hw1' rfl rfl h1_np (fgFr hf1 hd_m rfl) hd_half hnd_w (fgRemUseW hb1 rfl rfl)
  have hb2 : k + (134 * w + 1248) ≤ r2 := fgRemAdvW hb1 hr2 rfl rfl
  have h2_hp := fgFr hf2 (fgFr hf1 hHp rfl) rfl
  obtain ⟨w3, r3, e3, hr3, hw3', hv3, hf3⟩ := fgAssignV R A u Dc hw dvAux1 dvHeap om r2 hw2'
    rfl h2_hp (fgRemUseC hb2 rfl)
  have hb3 : k + (134 * w + 1200) ≤ r3 := fgRemAdvC hb2 hr3 rfl
  have h3_hp := fgFr hf3 h2_hp rfl
  obtain ⟨w4, r4, e4, hr4, hw4', hv4, hf4⟩ := fgAssignV R A u Dc hw dvCurFg dvHeap om r3 hw3'
    rfl h3_hp (fgRemUseC hb3 rfl)
  have hb4 : k + (134 * w + 1152) ≤ r4 := fgRemAdvC hb3 hr4 rfl
  obtain ⟨w5, r5, e5, hr5, hw5', hv5, hf5⟩ := fgAssignAddVC R A u Dc hw dvAux2 dvHeap 4 om r4 hw4'
    rfl rfl (fgFr hf4 h3_hp rfl) hv_w (fgRemUseC hb4 rfl)
  have hb5 : k + (134 * w + 1044) ≤ r5 := fgRemAdvC hb4 hr5 rfl
  have h5_np := fgFr hf5 (fgFr hf4 (fgFr hf3 (fgFr hf2 h1_np rfl) rfl) rfl) rfl
  obtain ⟨w6, r6, e6, hr6, hw6', hv6, hf6⟩ := fgAssignAddMulC R A u Dc hw dvAux3 dvAux2 dvCurNumPos
    5 om r5 hw5' rfl rfl rfl hv5 h5_np ha_w (fgRemUseW hb5 rfl rfl)
  have hb6 : k + (68 * w + 840) ≤ r6 := fgRemAdvW hb5 hr6 rfl rfl
  have h6_k := fgFr hf6 (fgFr hf5 (fgFr hf4 (fgFr hf3 hv2 rfl) rfl) rfl) rfl
  obtain ⟨w7, r7, e7, hr7, hw7', hv7, hf7⟩ := fgAssignAddMulC R A u Dc hw dvHeap dvAux3 dvK275 3
    om r6 hw6' rfl rfl rfl hv6 h6_k hp_w (fgRemUseW hb6 rfl rfl)
  have hb7 : k + (2 * w + 636) ≤ r7 := fgRemAdvW hb6 hr7 rfl rfl
  have h7_a1 := fgFr hf7 (fgFr hf6 (fgFr hf5 (fgFr hf4 hv3 rfl) rfl) rfl) rfl
  have h7_np := fgFr hf7 (fgFr hf6 h5_np rfl) rfl
  have h7_a2 := fgFr hf7 (fgFr hf6 hv5 rfl) rfl
  have h7_a3 := fgFr hf7 hv6 rfl
  obtain ⟨w11, r11, e8, hr8, hw11', hhdr, hf8, hs8⟩ :=
    fgStore4 R A u Dc hw dvAux1 dvCurNumPos dvK275 dvAux2 dvAux3 om r7 hw7'
      rfl rfl rfl rfl rfl h300_hp0 h3_w h7_a1 h7_np (fgFr hf7 h6_k rfl) h7_a2 h7_a3
      (fgRemUseC hb7 rfl)
  have hb8 : k + (2 * w + 144) ≤ r11 := fgRemAdvC hb7 hr8 rfl
  have hev : evalMemStmt w R A u Dc (mSeqList fgPrologue) wm om rem = some (w11, om, r11) :=
    fgSeqCons hw1 hwm e1 (fgSeqCons hw1 hw1' e2 (fgSeqCons hw1 hw2' e3
      (fgSeqCons hw1 hw3' e4 (fgSeqCons hw1 hw4' e5 (fgSeqCons hw1 hw5' e6
        (fgSeqCons hw1 hw6' e7 e8))))))
  have h7_ta := fgFr hf7 (fgFr hf6 (fgFr hf5 (fgFr hf4 (fgFr hf3 (fgFr hf2 hv1 rfl) rfl) rfl)
    rfl) rfl) rfl
  have h7_cf := fgFr hf7 (fgFr hf6 (fgFr hf5 hv4 rfl) rfl) rfl
  exact ⟨w11, r11, hev, fgRemDone hb8, hw11',
    fgFrS hs8 h7_ta rfl, fgFrS hs8 h7_cf rfl, fgFrS hs8 h7_a2 rfl,
    fgFrS hs8 h7_a3 rfl, fgFrS hs8 hv7 rfl, hhdr,
    fun x hx hnt hrg =>
      (hf8 x hx hrg).trans
        ((hf7 x hx (fgNe_of_notMem hnt rfl)).trans
        ((hf6 x hx (fgNe_of_notMem hnt rfl)).trans
        ((hf5 x hx (fgNe_of_notMem hnt rfl)).trans
        ((hf4 x hx (fgNe_of_notMem hnt rfl)).trans
        ((hf3 x hx (fgNe_of_notMem hnt rfl)).trans
        ((hf2 x hx (fgNe_of_notMem hnt rfl)).trans
        (hf1 x hx (fgNe_of_notMem hnt rfl))))))))⟩

private lemma fgGeomRemSplit {w nX L numPos d rem : ℕ} (hnp : numPos = nX * 2 ^ L)
    (h : fgFromSymGraphCost nX numPos d w ≤ rem) :
    (rem - fgFromSymGraphCost nX numPos d w) +
      ((200 * w + 1500) +
        (160 + nX * (160 + 2 ^ L * fgFromSymGraphJCost d w + 174))) ≤ rem := by
  have h1 : nX * (160 + 2 ^ L * fgFromSymGraphJCost d w + 174) =
      nX * 334 + numPos * fgFromSymGraphJCost d w := by rw [hnp]; ring
  have h2 : nX * 334 ≤ nX * 500 := Nat.mul_le_mul_left _ (by decide)
  have h3 : numPos * fgFromSymGraphJCost d w ≤
      numPos * (280 * w + 2600 +
        d * (fgFromSymGraphStepOutCost w + fgFromSymGraphStepInCost w + 400)) :=
    Nat.mul_le_mul_left _ (by dsimp only [fgFromSymGraphJCost]; omega)
  dsimp only [fgFromSymGraphCost] at h ⊢
  omega

private lemma fgIRangeSplit {x hp0 numPos d lo hi : ℕ} (hlh : lo ≤ hi) (hhi : hi ≤ numPos)
    (hrg : x < hp0 ∨ hp0 + 4 + 5 * numPos + 3 * (numPos * d) + hi * (4 * d) ≤ x) :
    let vTbl := hp0 + 4
    let aTbl := vTbl + 5 * numPos
    let hpBase := aTbl + 3 * (numPos * d)
    (x < vTbl + 5 * lo ∨ vTbl + 5 * hi ≤ x) ∧
    (x < aTbl + 3 * (lo * d) ∨ aTbl + 3 * (hi * d) ≤ x) ∧
    (x < hpBase + lo * (4 * d) ∨ hpBase + hi * (4 * d) ≤ x) ∧
    (x < hp0 ∨ hpBase + lo * (4 * d) ≤ x) := by
  have hhi_d : hi * d ≤ numPos * d := Nat.mul_le_mul_right d hhi
  have h4 : lo * (4 * d) ≤ hi * (4 * d) := Nat.mul_le_mul_right (4 * d) hlh
  dsimp only
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma fgGeom_toFGMem (cf : CanonCfg) (b : cf.G.Arc → ℕ) (hd_pos : 0 < cf.G.d)
    {wm' : ℕ → ℕ} {hp0 : ℕ}
    (hcf' : wm' dvCurFg = hp0)
    (hh0 : wm' hp0 = cf.G.numPos)
    (hh1 : wm' (hp0 + 1) = cf.G.numPos * cf.G.d)
    (hh2 : wm' (hp0 + 2) = hp0 + 4)
    (hh3 : wm' (hp0 + 3) = hp0 + 4 + 5 * cf.G.numPos)
    (hhp : wm' dvHeap = hp0 + fgFromSymGraphHeapSz cf.G.numPos cf.G.d)
    (hrows : ∀ (ix : Fin cf.nX) (ig : Fin (2 ^ cf.G.L)),
      FGRowOK cf b hd_pos (hp0 + 4) (hp0 + 4 + 5 * cf.G.numPos)
        (hp0 + 4 + 5 * cf.G.numPos + 3 * (cf.G.numPos * cf.G.d)) wm' (wm' dvHeap) ix ig) :
    FGMem wm' (wm' dvCurFg) (laneCanonSlots cf.G b) (canonPosEquiv cf)
      (canonArcEquiv cf hd_pos) hp0 (wm' dvHeap) := by
  have hnp_eq : cf.G.numPos = cf.nX * 2 ^ cf.G.L := canonCfg_numPos cf
  have hnp_d : cf.G.numPos * cf.G.d = cf.nX * 2 ^ cf.G.L * cf.G.d := by rw [hnp_eq]
  have hhp_le_base : hp0 ≤ hp0 + 4 + 5 * cf.G.numPos + 3 * (cf.G.numPos * cf.G.d) := by omega
  dsimp only [FGMem]
  rw [hcf', hh2, hh3, hhp]
  refine ⟨hh0.trans hnp_eq, hh1.trans hnp_d, le_rfl, le_rfl,
    by rw [← hnp_eq],
    by rw [← hnp_d]; dsimp only [fgFromSymGraphHeapSz]; omega,
    fun i => ?_, fun a => ?_⟩
  · let p := canonFinMulEquiv cf.nX (2 ^ cf.G.L) (Nat.two_pow_pos _) i
    have hval_eq : p.1.val * 2 ^ cf.G.L + p.2.val = i.val :=
      congrArg Fin.val ((canonFinMulEquiv cf.nX (2 ^ cf.G.L)
        (Nat.two_pow_pos _)).symm_apply_apply i)
    have hlt_p : p.1.val * 2 ^ cf.G.L + p.2.val < cf.nX * 2 ^ cf.G.L := hval_eq ▸ i.isLt
    have hfin_eq : (⟨p.1.val * 2 ^ cf.G.L + p.2.val, hlt_p⟩ :
        Fin (cf.nX * 2 ^ cf.G.L)) = i := Fin.ext hval_eq
    have hpos_eq : canonPosEquiv cf i = (cf.eX p.1, (finVecEquiv cf.G.L).symm p.2) := rfl
    have hrow_i := hrows p.1 p.2
    dsimp only [FGRowOK] at hrow_i
    rw [hfin_eq, hval_eq, hhp] at hrow_i
    obtain ⟨r0, r1, r2, o1, o2, ho, i1, i2, hi'⟩ := hrow_i
    refine ⟨r0, r1, r2,
      fun _ => ⟨Nat.le_trans hhp_le_base o1, o2, fun j => ?_⟩,
      fun _ => ⟨Nat.le_trans hhp_le_base i1, i2, fun j => hi' j⟩⟩
    obtain ⟨_, _, _, o3, o4⟩ := ho j
    refine ⟨?_, o4⟩
    have he_arc : ((laneCanonSlots cf.G b).outSlots (canonPosEquiv cf i) j).1 =
        ((cf.eX p.1, j), (finVecEquiv cf.G.L).symm p.2) := by
      change cf.G.outArc (canonPosEquiv cf i) j = _
      rw [hpos_eq]; rfl
    rw [he_arc]
    exact o3.trans (by rw [← hval_eq]; exact (canonArcEquiv_symm cf hd_pos p.1 p.2 j).symm)
  · let q := canonFinMulEquiv (cf.nX * 2 ^ cf.G.L) cf.G.d hd_pos a
    have ha_eq : q.1.val * cf.G.d + q.2.val = a.val :=
      congrArg Fin.val ((canonFinMulEquiv (cf.nX * 2 ^ cf.G.L) cf.G.d
        hd_pos).symm_apply_apply a)
    let p := canonFinMulEquiv cf.nX (2 ^ cf.G.L) (Nat.two_pow_pos _) q.1
    have hq_eq : p.1.val * 2 ^ cf.G.L + p.2.val = q.1.val :=
      congrArg Fin.val ((canonFinMulEquiv cf.nX (2 ^ cf.G.L)
        (Nat.two_pow_pos _)).symm_apply_apply q.1)
    have harc_val : (p.1.val * 2 ^ cf.G.L + p.2.val) * cf.G.d + q.2.val = a.val := by
      rw [hq_eq, ha_eq]
    have hca : canonArcEquiv cf hd_pos a =
        ((cf.eX p.1, q.2), (finVecEquiv cf.G.L).symm p.2) := rfl
    have hrow_p := hrows p.1 p.2
    dsimp only [FGRowOK] at hrow_p
    obtain ⟨_, _, _, _, _, ho, _, _, _⟩ := hrow_p
    obtain ⟨a0, a1, a2, _, _⟩ := ho q.2
    have hlt_p : p.1.val * 2 ^ cf.G.L + p.2.val < cf.nX * 2 ^ cf.G.L := hq_eq ▸ q.1.isLt
    have hout_s : ((laneCanonSlots cf.G b).outSlots
        (canonPosEquiv cf ⟨p.1.val * 2 ^ cf.G.L + p.2.val, hlt_p⟩) q.2).1 =
        canonArcEquiv cf hd_pos a := by
      change cf.G.outArc _ q.2 = _
      rw [canonPosEquiv_apply, hca]; rfl
    rw [harc_val] at a0 a1 a2
    rw [hout_s] at a1 a2
    have hsrc_eq : ((canonPosEquiv cf).symm
        ((laneShape cf.G b).src (canonArcEquiv cf hd_pos a))).val =
        p.1.val * 2 ^ cf.G.L + p.2.val := by
      change ((canonPosEquiv cf).symm (cf.G.arcSrc (canonArcEquiv cf hd_pos a))).val = _
      rw [hca]
      exact canonPosEquiv_symm cf p.1 p.2
    exact ⟨a0.trans hsrc_eq.symm, a1, a2⟩

private lemma fgHeapFinal_eq (hp0 numPos d : ℕ) :
    hp0 + 4 + 5 * numPos + 3 * (numPos * d) + numPos * (4 * d) =
      hp0 + fgFromSymGraphHeapSz numPos d := by
  dsimp only [fgFromSymGraphHeapSz]; ring

lemma evalMemStmt_hFG_fromSymGraph_geom {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (b : cf.G.Arc → ℕ) {hpLo hp0 : ℕ} {wm om : ℕ → ℕ}
    (hd_pos : 0 < cf.G.d) (hd_half : cf.G.d < 2 ^ (w - 1))
    (h2L_half : 2 ^ cf.G.L < 2 ^ (w - 1)) (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hS : SymGraphGeomMem wm cf b hpLo hp0)
    (hEnd : hp0 + fgFromSymGraphHeapSz cf.G.numPos cf.G.d < 2 ^ w)
    (hNB_w : ∀ pos, (laneCanonSlots cf.G b).nBits pos < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : fgFromSymGraphCost cf.nX cf.G.numPos cf.G.d w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hFG_fromSymGraph wm om rem = some (wm', om, rem') ∧
      rem - fgFromSymGraphCost cf.nX cf.G.numPos cf.G.d w ≤ rem' ∧
      FGMem wm' (wm' dvCurFg) (laneCanonSlots cf.G b) (canonPosEquiv cf)
        (canonArcEquiv cf hd_pos) hp0 (wm' dvHeap) ∧
      wm' dvCurFg = hp0 ∧
      wm' dvHeap = hp0 + fgFromSymGraphHeapSz cf.G.numPos cf.G.d ∧
      (∀ x, 32 ≤ x → x ∉ fgFromSymGraphClobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  have h276 := (fgPowBounds hw).1
  have h300_hp0 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have h32_hp0 : 32 ≤ hp0 := fgGe32 h300_hp0
  let d := cf.G.d
  let numPos := cf.G.numPos
  have hnp_eq : numPos = cf.nX * 2 ^ cf.G.L := canonCfg_numPos cf
  have hnx_m : wm dvCurNX = cf.nX := hS.1
  have hd_m : wm dvCurD = d := hS.2.1
  have hl_m : wm dvCurL = cf.G.L := hS.2.2.1
  have hnp_m' : wm dvCurNumPos = numPos := hS.2.2.2.1.trans hnp_eq.symm
  let vTbl := hp0 + 4
  let aTbl := vTbl + 5 * numPos
  let hpBase := aTbl + 3 * (numPos * d)
  have hv_ge : 300 ≤ vTbl := fgGeAdd h300_hp0 4
  have ha_ge : 300 ≤ aTbl := fgGeAdd hv_ge _
  have hp_ge : 300 ≤ hpBase := fgGeAdd ha_ge _
  have hv_le_p : vTbl ≤ hpBase := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  let iStepCost := 160 + 2 ^ cf.G.L * fgFromSymGraphJCost d w
  have hb0 := fgGeomRemSplit hnp_eq (show fgFromSymGraphCost cf.nX numPos d w ≤ rem from hrem)
  obtain ⟨w11, r11, hev_pre, hr_pre, hw11_lt, h11_ta, h11_cf, h11_a2, h11_a3, h11_hp, h11_hdr,
      hkeep11⟩ :=
    fgGeom_prologue R A u Dc hw om rem h300_hp0 hd_half h2L_half hEnd hwm hl_m hd_m hnp_m' hHp
      (fgRemUse hb0)
  have hb1 := fgRemAdv hb0 hr_pre
  let jLoop := hForRange dvJ dvJBnd (eC 0) (eV dvTmpA) fgJBody
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ cf.nX ∧ wm' dvIBnd = cf.nX ∧ wm' dvI = cf.nX - n ∧
    wm' dvHeap = hpBase + (cf.nX - n) * 2 ^ cf.G.L * (4 * d) ∧
    wm' dvTmpA = 2 ^ cf.G.L ∧ wm' dvCurFg = hp0 ∧ wm' dvAux2 = vTbl ∧ wm' dvAux3 = aTbl ∧
    wm' hp0 = numPos ∧ wm' (hp0 + 1) = numPos * d ∧ wm' (hp0 + 2) = vTbl ∧
    wm' (hp0 + 3) = aTbl ∧
    (∀ (ix : Fin cf.nX), ix.val < cf.nX - n → ∀ (ig : Fin (2 ^ cf.G.L)),
      FGRowOK cf b hd_pos vTbl aTbl hpBase wm' (wm' dvHeap) ix ig) ∧
    (∀ x, 32 ≤ x → x ∉ fgFromSymGraphClobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x)
  have hfr : ∀ n ua ub, (∀ x, 32 ≤ x → ua x = ub x) → Inv n ua → Inv n ub := by
    intro n ua ub heq ⟨hn, hb, hi, hhp, hta, hcf', ha2, ha3, h0, h1, h2, h3, hrows, hkeep⟩
    have hhp_eq : ub dvHeap = ua dvHeap := (heq dvHeap (fgSlot_ge32 rfl)).symm
    exact ⟨hn, (heq dvIBnd (fgSlot_ge32 rfl)).symm.trans hb,
      (heq dvI (fgSlot_ge32 rfl)).symm.trans hi, hhp_eq.trans hhp,
      (heq dvTmpA (fgSlot_ge32 rfl)).symm.trans hta,
      (heq dvCurFg (fgSlot_ge32 rfl)).symm.trans hcf',
      (heq dvAux2 (fgSlot_ge32 rfl)).symm.trans ha2,
      (heq dvAux3 (fgSlot_ge32 rfl)).symm.trans ha3,
      (heq hp0 h32_hp0).symm.trans h0, (heq (hp0 + 1) (fgGeAdd h32_hp0 1)).symm.trans h1,
      (heq (hp0 + 2) (fgGeAdd h32_hp0 2)).symm.trans h2,
      (heq (hp0 + 3) (fgGeAdd h32_hp0 3)).symm.trans h3,
      fun ix hix ig =>
        fgRowOK_congr_ge32 hv_ge ha_ge hp_ge heq (le_of_eq hhp_eq.symm) (hrows ix hix ig),
      fun x hx hnt hrg => (heq x hx).symm.trans (hkeep x hx hnt (hhp_eq ▸ hrg))⟩
  have hinit : ∀ ua, (∀ x, 32 ≤ x → ua x =
      Function.update (Function.update w11 dvI 0) dvIBnd cf.nX x) → Inv (cf.nX - 0) ua := by
    intro ua ha
    have hkr : ∀ z, fgSlotB z = true → fgNeB z dvIBnd = true → fgNeB z dvI = true →
        ua z = w11 z := fun z hz hb' hi' => by
      rw [ha z (fgSlot_ge32 hz), Function.update_of_ne (fgNe_ok hb'),
        Function.update_of_ne (fgNe_ok hi')]
    have hkh : ∀ y, 300 ≤ y → ua y = w11 y := fun y hy => by
      rw [ha y (fgGe32 hy), fgUpdHeap rfl hy, fgUpdHeap rfl hy]
    have hua_hp : ua dvHeap = hpBase := (hkr dvHeap rfl rfl rfl).trans h11_hp
    refine ⟨Nat.sub_le _ 0, ?_, ?_, ?_,
      (hkr dvTmpA rfl rfl rfl).trans h11_ta, (hkr dvCurFg rfl rfl rfl).trans h11_cf,
      (hkr dvAux2 rfl rfl rfl).trans h11_a2, (hkr dvAux3 rfl rfl rfl).trans h11_a3,
      (hkh hp0 h300_hp0).trans h11_hdr.1,
      (hkh (hp0 + 1) (fgGeAdd h300_hp0 1)).trans h11_hdr.2.1,
      (hkh (hp0 + 2) (fgGeAdd h300_hp0 2)).trans h11_hdr.2.2.1,
      (hkh (hp0 + 3) (fgGeAdd h300_hp0 3)).trans h11_hdr.2.2.2,
      fun _ h => absurd h (by rw [Nat.sub_zero, Nat.sub_self]; exact Nat.not_lt_zero _),
      fun x hx hnt hrg => ?_⟩
    · rw [ha dvIBnd (fgSlot_ge32 rfl), Function.update_self]
    · rw [ha dvI (fgSlot_ge32 rfl), Function.update_of_ne (fgNe_ok rfl), Function.update_self,
        Nat.sub_zero, Nat.sub_self]
    · rw [hua_hp, Nat.sub_zero, Nat.sub_self, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
    · rw [ha x hx, Function.update_of_ne (fgNe_of_notMem hnt rfl),
        Function.update_of_ne (fgNe_of_notMem hnt rfl)]
      rw [hua_hp] at hrg
      exact hkeep11 x hx (fgNotMem_sub hnt rfl)
        (hrg.imp id (Nat.le_trans hv_le_p))
  have hlo : ∀ n ua, Inv n ua → ua dvIBnd = cf.nX ∧ ua dvI = cf.nX - n ∧
      (0 < n → ua dvI < cf.nX) :=
    fun _ _ ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun hp => hi ▸ fgSubLt hp hn⟩
  have hstep : ∀ n ua om' rem', 0 < n → Inv n ua → (∀ a, ua a < 2 ^ w) → iStepCost ≤ rem' →
      ∃ ub ob rb,
        evalMemStmt w R A u Dc jLoop ua om' rem' = some (ub, ob, rb) ∧
        rem' - iStepCost ≤ rb ∧ ub dvI = ua dvI ∧ ub dvIBnd = ua dvIBnd ∧
        Inv (n - 1) (Function.update ub dvI (ua dvI + 1)) := by
    intro n ua om' rem' hn_pos ⟨hn_le, hwb, hwi, hwhp, hta, hcf', ha2, ha3, h0, h1, h2, h3,
      hrows, hkeep⟩ hua hrem'
    let ixv := cf.nX - n
    have hix_lt : ixv < cf.nX := fgSubLt hn_pos hn_le
    let ix : Fin cf.nX := ⟨ixv, hix_lt⟩
    have hreg : ∀ s, fgSlotB s = true → fgNotInB s fgFromSymGraphClobs = true → ua s = wm s :=
      fun s hs hnt => hkeep s (fgSlot_ge32 hs) (fgNotIn_ok hnt) (Or.inl (fgLt300 hs h300_hp0))
    have hlow_ua : ∀ x, 300 ≤ x → x < hp0 → ua x = wm x := fun x hx1 hx2 =>
      hkeep x (fgGe32 hx1) (fgNotMem_of_ge rfl hx1) (Or.inl hx2)
    obtain ⟨ub, rb, evb, hrb, hb_hp0, hb_rows, hb_fr0⟩ :=
      evalMemStmt_hFG_fromSymGraph_jLoop (R := R) (A := A) (u := u) (Dc := Dc) (om := om')
        hw cf b hd_pos hd_half h2L_half h300 hp0 hHp0 hS hEnd hNB_w ix hua hlow_ua
        (hreg dvCurGraph rfl rfl) (hreg dvCurWidths rfl rfl)
        ((hreg dvCurD rfl rfl).trans hd_m) hta ha2 ha3 hwi hwhp hrem'
    have hb_hp : ub dvHeap = hpBase + (ixv + 1) * 2 ^ cf.G.L * (4 * d) := hb_hp0
    have hwhp' : ua dvHeap = hpBase + ixv * 2 ^ cf.G.L * (4 * d) := hwhp
    have hb_fr : ∀ x, 32 ≤ x → x ∉ fgJClobs →
        (x < vTbl + 5 * (ixv * 2 ^ cf.G.L) ∨ vTbl + 5 * ((ixv + 1) * 2 ^ cf.G.L) ≤ x) →
        (x < aTbl + 3 * (ixv * 2 ^ cf.G.L * d) ∨ aTbl + 3 * ((ixv + 1) * 2 ^ cf.G.L * d) ≤ x) →
        (x < hpBase + ixv * 2 ^ cf.G.L * (4 * d) ∨
          hpBase + (ixv + 1) * 2 ^ cf.G.L * (4 * d) ≤ x) → ub x = ua x :=
      fun x hx hnt r1 r2 r3 => hb_fr0 x hx hnt r1 r2 (hb_hp ▸ r3)
    have hix_succ : cf.nX - (n - 1) = ixv + 1 := fgSubSucc hn_pos hn_le
    have hix1_le_np : (ixv + 1) * 2 ^ cf.G.L ≤ numPos :=
      hnp_eq ▸ Nat.mul_le_mul_right _ hix_lt
    have hix_le_ix1 : ixv * 2 ^ cf.G.L ≤ (ixv + 1) * 2 ^ cf.G.L :=
      Nat.mul_le_mul_right _ (Nat.le_succ ixv)
    have hub_reg : ∀ z, fgSlotB z = true → fgNotInB z fgJClobs = true → ub z = ua z :=
      fun z hz hnt => hb_fr z (fgSlot_ge32 hz) (fgNotIn_ok hnt)
        (Or.inl (fgLt300 hz (fgGeAdd hv_ge _)))
        (Or.inl (fgLt300 hz (fgGeAdd ha_ge _)))
        (Or.inl (fgLt300 hz (fgGeAdd hp_ge _)))
    have hub_hdr : ∀ k, fgLtB k 4 = true → ub (hp0 + k) = ua (hp0 + k) := fun k hk => by
      have hlt_v : hp0 + k < vTbl := Nat.add_lt_add_left (fgLt_ok hk) hp0
      have hge := fgGeAdd h300_hp0 k
      exact hb_fr (hp0 + k) (fgGe32 hge) (fgNotMem_of_ge rfl hge)
        (Or.inl (Nat.lt_of_lt_of_le hlt_v (Nat.le_add_right _ _)))
        (Or.inl (Nat.lt_of_lt_of_le hlt_v (fgGeAdd (Nat.le_add_right _ _) _)))
        (Or.inl (Nat.lt_of_lt_of_le hlt_v (fgGeAdd hv_le_p _)))
    have hub_i := hub_reg dvI rfl rfl
    have hub_ib := hub_reg dvIBnd rfl rfl
    refine ⟨ub, om', rb, evb, hrb, hub_i, hub_ib,
      ⟨fgSubLe hn_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun ix' hix' ig => ?_,
        fun x hx hnt hrg => ?_⟩⟩
    · rw [Function.update_of_ne (fgNe_ok rfl), hub_ib, hwb]
    · rw [Function.update_self, hwi, hix_succ]
    · rw [Function.update_of_ne (fgNe_ok rfl), hb_hp, hix_succ]
    · rw [Function.update_of_ne (fgNe_ok rfl)]; exact (hub_reg dvTmpA rfl rfl).trans hta
    · rw [Function.update_of_ne (fgNe_ok rfl)]; exact (hub_reg dvCurFg rfl rfl).trans hcf'
    · rw [Function.update_of_ne (fgNe_ok rfl)]; exact (hub_reg dvAux2 rfl rfl).trans ha2
    · rw [Function.update_of_ne (fgNe_ok rfl)]; exact (hub_reg dvAux3 rfl rfl).trans ha3
    · exact (fgUpdHeap rfl h300_hp0).trans ((hub_hdr 0 rfl).trans h0)
    · exact (fgUpdHeap rfl (fgGeAdd h300_hp0 1)).trans ((hub_hdr 1 rfl).trans h1)
    · exact (fgUpdHeap rfl (fgGeAdd h300_hp0 2)).trans ((hub_hdr 2 rfl).trans h2)
    · exact (fgUpdHeap rfl (fgGeAdd h300_hp0 3)).trans ((hub_hdr 3 rfl).trans h3)
    · rw [hix_succ] at hix'
      rw [Function.update_of_ne (fgNe_ok (a := dvHeap) (b := dvI) rfl), hb_hp]
      refine fgRowOK_update_reg rfl hv_ge ha_ge hp_ge ?_
      by_cases heq : ix'.val = ixv
      · have hix_eq : ix' = ix := Fin.ext heq
        subst hix_eq; exact hb_hp ▸ hb_rows ig
      · have hix_old := fgLtOfLtSuccNe hix' heq
        have hhp_le : ua dvHeap ≤ hpBase + (ixv + 1) * 2 ^ cf.G.L * (4 * d) :=
          hwhp' ▸ Nat.add_le_add_left (Nat.mul_le_mul_right (4 * d) hix_le_ix1) hpBase
        exact fgRowOK_pres_before hv_ge rfl rfl (fgMulAddLt hix_old ig.isLt)
          hix1_le_np hix_le_ix1 (le_of_eq hwhp') hhp_le
          (fun x hx => hb_fr x (fgGe32 hx) (fgNotMem_of_ge rfl hx))
          (hrows ix' hix_old ig)
    · rw [Function.update_of_ne (fgNe_ok (a := dvHeap) (b := dvI) rfl), hb_hp] at hrg
      rw [Function.update_of_ne (fgNe_of_notMem hnt rfl)]
      obtain ⟨rV, rA, rP, rOld⟩ := fgIRangeSplit hix_le_ix1 hix1_le_np hrg
      exact (hb_fr x hx (fgNotMem_sub hnt rfl) rV rA rP).trans
        (hkeep x hx hnt (hwhp' ▸ rOld))
  have he_lo : evalHExpr w R A Dc w11 (eC 0) = some 0 := evalHExpr_const (Nat.two_pow_pos w)
  have he_hi : ∀ wm1, (∀ a, 32 ≤ a → a ≠ dvI → wm1 a = w11 a) →
      (eV dvCurNX).LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 (eV dvCurNX) = some cf.nX :=
    fun _ h1 => ⟨trivial, fgEvalVar (fgFr h1
      ((hkeep11 dvCurNX (fgSlot_ge32 rfl) (fgNotIn_ok rfl)
        (Or.inl (fgLt300 rfl h300_hp0))).trans hnx_m) rfl)⟩
  have hnx_lt : cf.nX < 2 ^ w :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_mul_of_pos_right cf.nX (Nat.two_pow_pos cf.G.L)) (le_of_eq hnp_eq.symm))
      (fgPrologueBd hEnd).2.2.2.2.2
  obtain ⟨wm', om', rem', hev_loop, hrem_loop, hI0⟩ :=
    evalMemStmt_hForRange_run (fgW1 hw) dvI dvIBnd
      (fgSlot_ltW h276 rfl) (fgSlot_ltW h276 rfl) (fgNe_ok rfl)
      (eC 0) (eV dvCurNX) jLoop iStepCost (by decide) (by decide) trivial
      (fgVarsIn276_ok h276 rfl) w11 om r11 0 cf.nX hw11_lt trivial he_lo he_hi
      (Nat.zero_le _) hnx_lt Inv hfr hinit hlo hstep (fgForRem (fgRemUse1 hb1))
  have hev_full : evalMemStmt w R A u Dc hFG_fromSymGraph wm om rem = some (wm', om', rem') :=
    fgSeqApp1 (fgW1 hw) hwm hev_pre hev_loop (List.cons_ne_nil _ _)
  have hom_eq : om' = om :=
    evalMemStmt_om_eq (fgW1 hw) rem hFG_fromSymGraph wm om wm' om' rem'
      hFG_fromSymGraph_noStoreOut hev_full
  subst hom_eq
  rcases hI0 with ⟨_, _, _, hhp_i0, _, hcf', _, _, hh0, hh1, hh2, hh3, hrows, hkeep_f⟩
  have hhp_final : wm' dvHeap = hp0 + fgFromSymGraphHeapSz numPos d := by
    rw [hhp_i0, Nat.sub_zero, ← hnp_eq]
    exact fgHeapFinal_eq hp0 numPos d
  have hrem_final : rem - fgFromSymGraphCost cf.nX numPos d w ≤ rem' :=
    fgRemAdv1 hb1 (fgForRemOut hrem_loop)
  exact ⟨wm', rem', hev_full, hrem_final,
    fgGeom_toFGMem cf b hd_pos hcf' hh0 hh1 hh2 hh3 hhp_final
      (fun ix ig => hrows ix (by rw [Nat.sub_zero]; exact ix.isLt) ig),
    hcf', hhp_final, hkeep_f⟩

lemma evalMemStmt_hFG_fromSymGraph {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (b : cf.G.Arc → ℕ)
    {F : LaneFactors cf.G b} {lib : List TermCircuit}
    {C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib} {hpLo hp0 : ℕ}
    {wm om : ℕ → ℕ}
    (hd_pos : 0 < cf.G.d) (hd_half : cf.G.d < 2 ^ (w - 1))
    (h2L_half : 2 ^ cf.G.L < 2 ^ (w - 1)) (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hS : SymGraphMem wm cf b C hpLo)
    (hEnd : hp0 + fgFromSymGraphHeapSz cf.G.numPos cf.G.d < 2 ^ w)
    (hNB_w : ∀ pos, (laneCanonSlots cf.G b).nBits pos < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : fgFromSymGraphCost cf.nX cf.G.numPos cf.G.d w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hFG_fromSymGraph wm om rem = some (wm', om, rem') ∧
      rem - fgFromSymGraphCost cf.nX cf.G.numPos cf.G.d w ≤ rem' ∧
      FGMem wm' (wm' dvCurFg) (laneCanonSlots cf.G b) (canonPosEquiv cf)
        (canonArcEquiv cf hd_pos) hp0 (wm' dvHeap) ∧
      wm' dvCurFg = hp0 ∧
      wm' dvHeap = hp0 + fgFromSymGraphHeapSz cf.G.numPos cf.G.d ∧
      (∀ x, 32 ≤ x → x ∉ fgFromSymGraphClobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) :=
  evalMemStmt_hFG_fromSymGraph_geom hw cf b hd_pos hd_half h2L_half h300 hHp0
    ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, by
      have h7 := hS.2.2.2.2.2.2.1
      have h8 := hS.2.2.2.2.2.2.2.1
      rw [hHp] at h8
      exact Nat.le_trans h7 (Nat.le_trans (Nat.le_add_right _ _) h8),
      hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1⟩ hEnd hNB_w hwm hHp hrem

end MemStmtDiag

end Superlinear.CompressionBridge
