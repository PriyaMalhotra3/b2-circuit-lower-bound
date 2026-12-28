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

public import Superlinear.CompressionBridge.CompressionDiagSubstDefs
public import Superlinear.CompressionBridge.CompressionDiagMergePart1
public import Superlinear.CompressionBridge.CompressionDiagRefine
public import Superlinear.CompressionBridge.CompressionDiagStepHelpers
public import Superlinear.CompressionBridge.CompressionDiagStepHelpersFlip

/-!
# Closed-Form Cost and Heap Bounds for Generic `MemStmt` Builders

Provides closed-form upper bounds of the shape `K * (size + 1) * (w + 1)` (and
`K * (size + 1) * (w + 1) ^ 2` for `buildSubstCost`) and `K * (size + 1)` for
`buildSubstHeapSz`, where `K` is independent of graph size, operation counts, and
word width `w`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ### Elementary `ℕ` helpers -/

private lemma cb_lin {a b c : ℕ} (w : ℕ) (ha : a ≤ c) (hb : b ≤ c) :
    a * w + b ≤ c * (w + 1) :=
  (Nat.add_le_add (Nat.mul_le_mul_right w ha) hb).trans_eq (by ring)

private lemma cb_lin' {a b c : ℕ} (w : ℕ) (ha : a ≤ c) (hb : b ≤ c) :
    b + a * w ≤ c * (w + 1) :=
  (Nat.add_le_add hb (Nat.mul_le_mul_right w ha)).trans_eq (by ring)

private lemma cb_const_w (c w : ℕ) : c ≤ c * (w + 1) :=
  Nat.le_mul_of_pos_right c (Nat.succ_pos w)

private lemma cb_w_le_sq (c w : ℕ) : c * (w + 1) ≤ c * (w + 1) ^ 2 := by
  rw [sq, ← Nat.mul_assoc]
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)

private lemma cb_mul_w {x a b w : ℕ} (h : a ≤ b * (w + 1)) :
    x * a ≤ (x * b) * (w + 1) :=
  (Nat.mul_le_mul_left x h).trans_eq (Nat.mul_assoc x b (w + 1)).symm

private lemma cb_mul_w' {x a b w : ℕ} (h : a ≤ b * (w + 1)) :
    x * a ≤ (b * x) * (w + 1) :=
  (cb_mul_w h).trans_eq (by rw [Nat.mul_comm x b])

private lemma cb_add_w {a b c d w : ℕ} (h1 : a ≤ c * (w + 1)) (h2 : b ≤ d * (w + 1)) :
    a + b ≤ (c + d) * (w + 1) :=
  (Nat.add_le_add h1 h2).trans_eq (Nat.add_mul c d (w + 1)).symm

private lemma cb_add_w2 {a b c d w : ℕ}
    (h1 : a ≤ c * (w + 1) ^ 2) (h2 : b ≤ d * (w + 1) ^ 2) :
    a + b ≤ (c + d) * (w + 1) ^ 2 :=
  (Nat.add_le_add h1 h2).trans_eq (Nat.add_mul c d ((w + 1) ^ 2)).symm

private lemma cb_scale_S {k x S : ℕ} (hx : x ≤ S) : k * x ≤ k * S :=
  Nat.mul_le_mul_left k hx

private lemma cb_aff_succ {b k x : ℕ} (hb : b ≤ k) : b + x * k ≤ k * (x + 1) :=
  (Nat.add_le_add_right hb _).trans_eq (by ring)

private lemma cb_aff_succ_mul {b k x y : ℕ} (hb : b ≤ k) (hy : 1 ≤ y) :
    b + x * (k * y) ≤ k * (x + 1) * y := by
  have h1 : b ≤ k * y := hb.trans (Nat.le_mul_of_pos_right k hy)
  exact (Nat.add_le_add_right h1 _).trans_eq (by ring)

/-! ### Shared execution and FG (Factor Graph) builder costs -/

lemma costBd_pushOpHdrCost_le (w : ℕ) : pushOpHdrCost w ≤ 1500 * (w + 1) :=
  cb_lin w (by decide) le_rfl

lemma costBd_emitEqBlockOpCost_le (w c : ℕ) :
    emitEqBlockOpCost w (eC c) ≤ 2000 * (w + 1) := by
  dsimp only [emitEqBlockOpCost, eC, hExprCost]
  exact (by decide : 1900 + 18 ≤ 2000).trans (cb_const_w 2000 w)

lemma costBd_flatCopyStepCost_le (w c : ℕ) :
    flatCopyStepCost w (eC c) ≤ 2700 * (w + 1) := by
  dsimp only [flatCopyStepCost, emitEqBlockOpCost, eC, hExprCost]
  have h : 1900 + 18 + 66 * w + 750 = 66 * w + 2668 := by ring
  rw [h]
  exact cb_lin w (by decide) (by decide)

lemma costBd_cloneOpStepCost_le (maxArgs w : ℕ) :
    cloneOpStepCost maxArgs w ≤ 2800 * (maxArgs + 1) * (w + 1) := by
  dsimp only [cloneOpStepCost]
  have h1 : 200 * w + 2800 ≤ 2800 * (w + 1) := cb_lin w (by decide) le_rfl
  have h2 : maxArgs * (140 * w + 1000) ≤ (maxArgs * 2800) * (w + 1) :=
    cb_mul_w (cb_lin w (by decide) (by decide))
  exact (cb_add_w h1 h2).trans (Nat.mul_le_mul_right _ (cb_aff_succ le_rfl))

lemma costBd_execFlatStepCost_le (numW sumCh sumNextOps maxArgs w c : ℕ) :
    execFlatStepCost numW sumCh sumNextOps maxArgs w (eC c) ≤
      6000 * (maxArgs + 1) * (numW + sumCh + sumNextOps + 1) * (w + 1) := by
  dsimp only [execFlatStepCost]
  let A1 := maxArgs + 1
  have hA1 : 1 ≤ A1 := Nat.succ_pos _
  have hop : cloneOpStepCost maxArgs w + flatCopyStepCost w (eC c) + 200 ≤
      (5700 * A1) * (w + 1) := by
    have h := cb_add_w (cb_add_w (costBd_cloneOpStepCost_le maxArgs w)
      (costBd_flatCopyStepCost_le w c)) (cb_const_w 200 w)
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have h29 : 2900 ≤ 2900 * A1 := Nat.le_mul_of_pos_right 2900 hA1
    omega
  have h := cb_add_w (cb_add_w (cb_add_w (cb_const_w 180 w)
    (cb_mul_w' (x := numW)
      (cb_lin w (by decide) (by decide) : 280 * w + 3774 ≤ 3800 * (w + 1))))
    (cb_mul_w' (x := sumCh) (cb_lin w (by decide) le_rfl : 360 * w + 3700 ≤ 3700 * (w + 1))))
    (cb_mul_w' (x := sumNextOps) hop)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  have h1 : 180 ≤ 6000 * A1 := (by decide : 180 ≤ 6000).trans (Nat.le_mul_of_pos_right _ hA1)
  have h2 : 3800 * numW ≤ 6000 * A1 * numW :=
    Nat.mul_le_mul_right _ ((by decide : 3800 ≤ 6000).trans (Nat.le_mul_of_pos_right _ hA1))
  have h3 : 3700 * sumCh ≤ 6000 * A1 * sumCh :=
    Nat.mul_le_mul_right _ ((by decide : 3700 ≤ 6000).trans (Nat.le_mul_of_pos_right _ hA1))
  have h4 : 5700 * A1 * sumNextOps ≤ 6000 * A1 * sumNextOps :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  calc 180 + 3800 * numW + 3700 * sumCh + 5700 * A1 * sumNextOps
      ≤ 6000 * A1 + 6000 * A1 * numW + 6000 * A1 * sumCh + 6000 * A1 * sumNextOps :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4
    _ = 6000 * A1 * (numW + sumCh + sumNextOps + 1) := by ring

lemma costBd_allocAndExecFlatStepCost_le (numW sumCh sumNextOps maxArgs w c : ℕ) :
    allocAndExecFlatStepCost numW sumCh sumNextOps maxArgs w (eC c) ≤
      6400 * (maxArgs + 1) * (numW + sumCh + sumNextOps + 1) * (w + 1) := by
  dsimp only [allocAndExecFlatStepCost]
  have h := cb_add_w (cb_lin' w (by decide) le_rfl : 400 + 200 * w ≤ 400 * (w + 1))
    (costBd_execFlatStepCost_le numW sumCh sumNextOps maxArgs w c)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  have hp : 1 ≤ (maxArgs + 1) * (numW + sumCh + sumNextOps + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h1 : 400 ≤ 400 * ((maxArgs + 1) * (numW + sumCh + sumNextOps + 1)) :=
    Nat.le_mul_of_pos_right 400 hp
  exact (Nat.add_le_add_right h1 _).trans_eq (by ring)

lemma costBd_runExecFlatStepCost_le (numW sumCh sumNextOps maxArgs w : ℕ) :
    runExecFlatStepCost numW sumCh sumNextOps maxArgs w ≤
      6500 * (maxArgs + 1) * (numW + sumCh + sumNextOps + 1) * (w + 1) := by
  dsimp only [runExecFlatStepCost]
  have h := cb_add_w (cb_lin' w (by decide) (by decide) : 450 + 100 * w ≤ 500 * (w + 1))
    (costBd_execFlatStepCost_le numW sumCh sumNextOps maxArgs w 2)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  have hp : 1 ≤ (maxArgs + 1) * (numW + sumCh + sumNextOps + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h1 : 500 ≤ 500 * ((maxArgs + 1) * (numW + sumCh + sumNextOps + 1)) :=
    Nat.le_mul_of_pos_right 500 hp
  exact (Nat.add_le_add_right h1 _).trans_eq (by ring)

lemma costBd_buildFGFromListsCost_le (numW numA' maxDeg w : ℕ) :
    buildFGFromListsCost numW numA' maxDeg w ≤
      3200 * (maxDeg + 1) * (numW + numA' + 1) * (w + 1) := by
  dsimp only [buildFGFromListsCost, buildFGFromListsVertCost, buildFGVertSlotsStepCost,
    copyWordStepCost]
  let D1 := maxDeg + 1
  have hD1 : 1 ≤ D1 := Nat.succ_pos _
  have hv : 2200 + 800 * w + 2 * maxDeg * (500 * w + 1600) ≤ (3200 * D1) * (w + 1) := by
    have h := cb_add_w (cb_lin' w (by decide) le_rfl : 2200 + 800 * w ≤ 2200 * (w + 1))
      (cb_mul_w (x := 2 * maxDeg) (cb_lin w (by decide) le_rfl : 500 * w + 1600 ≤ 1600 * (w + 1)))
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    dsimp only [D1]; omega
  have h := cb_add_w (cb_add_w (cb_lin' w (by decide) le_rfl : 2000 + 300 * w ≤ 2000 * (w + 1))
    (cb_const_w (3 * numA' * 414) w)) (cb_mul_w' (x := numW) hv)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  have h1 : 2000 ≤ 3200 * D1 := (by decide : 2000 ≤ 3200).trans (Nat.le_mul_of_pos_right _ hD1)
  have h2 : 3 * numA' * 414 ≤ 3200 * D1 * numA' := by
    have : 3 * numA' * 414 = 1242 * numA' := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ ((by decide : 1242 ≤ 3200).trans (Nat.le_mul_of_pos_right _ hD1))
  exact (Nat.add_le_add_right (Nat.add_le_add h1 h2) _).trans_eq (by ring)

lemma costBd_runUnitArcStepAndExecCost_le (numW maxDeg sumNextOps maxArgs w : ℕ) :
    runUnitArcStepAndExecCost numW maxDeg sumNextOps maxArgs w ≤
      (4000 * (maxDeg + 1) + 13000 * (maxArgs + 1)) * (numW + sumNextOps + 1) * (w + 1) := by
  dsimp only [runUnitArcStepAndExecCost, buildUnitArcStepDescCost, buildUnitArcVertCost,
    copySideSlotsStepCost]
  have hv : 2500 + 800 * w + 2 * maxDeg * (700 * w + 2000) ≤
      (4000 * (maxDeg + 1)) * (w + 1) := by
    have h := cb_add_w (cb_lin' w (by decide) le_rfl : 2500 + 800 * w ≤ 2500 * (w + 1))
      (cb_mul_w (x := 2 * maxDeg) (cb_lin w (by decide) le_rfl : 700 * w + 2000 ≤ 2000 * (w + 1)))
    refine h.trans (Nat.mul_le_mul_right _ ?_); omega
  have hd : 1000 + 100 * w + numW * (2500 + 800 * w + 2 * maxDeg * (700 * w + 2000)) ≤
      (4000 * (maxDeg + 1) * (numW + 1)) * (w + 1) := by
    have h := cb_add_w (cb_lin' w (by decide) le_rfl : 1000 + 100 * w ≤ 1000 * (w + 1))
      (cb_mul_w' (x := numW) hv)
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have h1 : 1000 ≤ 4000 * (maxDeg + 1) :=
      (by decide : 1000 ≤ 4000).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    exact (Nat.add_le_add_right h1 _).trans_eq (by ring)
  have h := cb_add_w hd (costBd_runExecFlatStepCost_le numW numW sumNextOps maxArgs w)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  have h1 : 4000 * (maxDeg + 1) * (numW + 1) ≤
      4000 * (maxDeg + 1) * (numW + sumNextOps + 1) := cb_scale_S (by omega)
  have h2 : 6500 * (maxArgs + 1) * (numW + numW + sumNextOps + 1) ≤
      13000 * (maxArgs + 1) * (numW + sumNextOps + 1) := by
    have hs : numW + numW + sumNextOps + 1 ≤ 2 * (numW + sumNextOps + 1) := by omega
    exact (cb_scale_S hs).trans_eq (by ring)
  exact (Nat.add_le_add h1 h2).trans_eq (by ring)

lemma costBd_fgFromSymGraphCost_le (nX numPos d w : ℕ) :
    fgFromSymGraphCost nX numPos d w ≤
      5100 * (d + 1) * (nX + numPos + 1) * (w + 1) := by
  dsimp only [fgFromSymGraphCost, fgFromSymGraphStepOutCost, fgFromSymGraphStepInCost]
  have hs : 460 * w + 2700 + (350 * w + 2000) + 400 ≤ 5100 * (w + 1) := by
    have he : 460 * w + 2700 + (350 * w + 2000) + 400 = 810 * w + 5100 := by ring
    rw [he]; exact cb_lin w (by decide) le_rfl
  have hp : 280 * w + 2600 + d * (460 * w + 2700 + (350 * w + 2000) + 400) ≤
      (5100 * (d + 1)) * (w + 1) := by
    have h := cb_add_w (cb_lin w (by decide) le_rfl : 280 * w + 2600 ≤ 2600 * (w + 1))
      (cb_mul_w (x := d) hs)
    exact h.trans (Nat.mul_le_mul_right _ (cb_aff_succ (by decide)))
  have h := cb_add_w (cb_add_w (cb_lin w (by decide) le_rfl : 260 * w + 2200 ≤ 2200 * (w + 1))
    (cb_const_w (nX * 500) w)) (cb_mul_w' (x := numPos) hp)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  have hD : 1 ≤ d + 1 := Nat.succ_pos _
  have h1 : 2200 ≤ 5100 * (d + 1) :=
    (by decide : 2200 ≤ 5100).trans (Nat.le_mul_of_pos_right _ hD)
  have h2 : nX * 500 ≤ 5100 * (d + 1) * nX := by
    rw [Nat.mul_comm nX 500]
    exact Nat.mul_le_mul_right _ ((by decide : 500 ≤ 5100).trans (Nat.le_mul_of_pos_right _ hD))
  exact (Nat.add_le_add_right (Nat.add_le_add h1 h2) _).trans_eq (by ring)

/-! ### Graph-move builder costs -/

def costBdMergeConst (maxChLen maxOldDeg maxNewDeg maxArgs : ℕ) : ℕ :=
  11000 * (maxChLen + 1) * (maxOldDeg + 1) + 3200 * (maxNewDeg + 1) +
    6400 * (maxArgs + 1) + 6500

lemma costBd_buildMergeCost_le (numA numA' numW maxChLen maxOldDeg maxNewDeg sumCh sumNextOps
    maxArgs w : ℕ) :
    buildMergeCost numA numA' numW maxChLen maxOldDeg maxNewDeg sumCh sumNextOps maxArgs w ≤
      costBdMergeConst maxChLen maxOldDeg maxNewDeg maxArgs *
        (numA + numA' + numW + sumCh + sumNextOps + 1) * (w + 1) := by
  dsimp only [buildMergeCost, buildMergeArcsCost, buildMergeArcStepCost,
    buildMergeFilterSideCost, buildMergeFilterICost, buildMergeFilterJCost,
    buildMergeIntCost, buildMergeIntICost, buildMergeIntJCost,
    buildMergeCopySideCost, buildMergeCopyJCost]
  let C1 := maxChLen + 1; let O1 := maxOldDeg + 1
  let S := numA + numA' + numW + sumCh + sumNextOps + 1
  have hCO : 1 ≤ C1 * O1 := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hA : 300 + numA * (700 * w + 2500) ≤ (2500 * (numA + 1)) * (w + 1) :=
    (cb_add_w (cb_const_w 300 w) (cb_mul_w (cb_lin w (by decide) le_rfl))).trans
      (Nat.mul_le_mul_right _ (cb_aff_succ (by decide)))
  have hFI : 600 + 250 * w + maxOldDeg * (450 * w + 1500) ≤ (1500 * O1) * (w + 1) :=
    (cb_add_w (cb_lin' w (by decide) le_rfl) (cb_mul_w (cb_lin w (by decide) le_rfl))).trans
      (Nat.mul_le_mul_right _ (cb_aff_succ (by decide)))
  have hFS : 500 + 200 * w + maxChLen * (600 + 250 * w + maxOldDeg * (450 * w + 1500)) ≤
      (1500 * C1 * O1) * (w + 1) :=
    (cb_add_w (cb_lin' w (by decide) le_rfl) (cb_mul_w hFI)).trans
      (Nat.mul_le_mul_right _ (cb_aff_succ_mul (by decide) (Nat.succ_pos _)))
  have hII : 600 + 250 * w + maxOldDeg * (450 * w + 1400) ≤ (1400 * O1) * (w + 1) :=
    (cb_add_w (cb_lin' w (by decide) le_rfl) (cb_mul_w (cb_lin w (by decide) le_rfl))).trans
      (Nat.mul_le_mul_right _ (cb_aff_succ (by decide)))
  have hIC : 400 + maxChLen * (600 + 250 * w + maxOldDeg * (450 * w + 1400)) ≤
      (1400 * C1 * O1) * (w + 1) :=
    (cb_add_w (cb_const_w 400 w) (cb_mul_w hII)).trans
      (Nat.mul_le_mul_right _ (cb_aff_succ_mul (by decide) (Nat.succ_pos _)))
  have hP1 : 1000 + 300 * w +
      2 * (500 + 200 * w + maxChLen * (600 + 250 * w + maxOldDeg * (450 * w + 1500))) +
      (400 + maxChLen * (600 + 250 * w + maxOldDeg * (450 * w + 1400))) ≤
      (5400 * C1 * O1) * (w + 1) := by
    have h := cb_add_w (cb_add_w (cb_lin' w (by decide) le_rfl : 1000 + 300 * w ≤ 1000 * (w + 1))
      (cb_mul_w (x := 2) hFS)) hIC
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have h1 : 1000 ≤ 1000 * (C1 * O1) := Nat.le_mul_of_pos_right _ hCO
    exact (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _).trans_eq (by ring)
  have hCS : 450 + 200 * w + maxOldDeg * (600 * w + 2200) ≤ (2200 * O1) * (w + 1) :=
    (cb_add_w (cb_lin' w (by decide) le_rfl) (cb_mul_w (cb_lin w (by decide) le_rfl))).trans
      (Nat.mul_le_mul_right _ (cb_aff_succ (by decide)))
  have hP2i : 1200 + 300 * w + 2 * (450 + 200 * w + maxOldDeg * (600 * w + 2200)) ≤
      (5600 * O1) * (w + 1) := by
    have h := cb_add_w (cb_lin' w (by decide) le_rfl : 1200 + 300 * w ≤ 1200 * (w + 1))
      (cb_mul_w (x := 2) hCS)
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have h1 : 1200 ≤ 1200 * O1 := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact (Nat.add_le_add_right h1 _).trans_eq (by ring)
  have hP2 : 2500 + 400 * w +
      maxChLen * (1200 + 300 * w + 2 * (450 + 200 * w + maxOldDeg * (600 * w + 2200))) ≤
      (5600 * C1 * O1) * (w + 1) :=
    (cb_add_w (cb_lin' w (by decide) le_rfl) (cb_mul_w hP2i)).trans
      (Nat.mul_le_mul_right _ (cb_aff_succ_mul (by decide) (Nat.succ_pos _)))
  have h := cb_add_w (cb_add_w (cb_add_w (cb_add_w (cb_add_w
    (cb_lin' w (by decide) le_rfl : 4000 + 600 * w ≤ 4000 * (w + 1)) hA)
    (cb_mul_w' (x := numW) hP1)) (costBd_buildFGFromListsCost_le numW numA' maxNewDeg w))
    (cb_mul_w' (x := numW) hP2))
    (costBd_allocAndExecFlatStepCost_le numW sumCh sumNextOps maxArgs w 2)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  have t0 : 4000 ≤ 4000 * S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have t1 : 2500 * (numA + 1) ≤ 2500 * S := cb_scale_S (by dsimp only [S]; omega)
  have t2 : 5400 * C1 * O1 * numW ≤ 5400 * C1 * O1 * S := cb_scale_S (by dsimp only [S]; omega)
  have t3 : 3200 * (maxNewDeg + 1) * (numW + numA' + 1) ≤ 3200 * (maxNewDeg + 1) * S :=
    cb_scale_S (by dsimp only [S]; omega)
  have t4 : 5600 * C1 * O1 * numW ≤ 5600 * C1 * O1 * S := cb_scale_S (by dsimp only [S]; omega)
  have t5 : 6400 * (maxArgs + 1) * (numW + sumCh + sumNextOps + 1) ≤ 6400 * (maxArgs + 1) * S :=
    cb_scale_S (by dsimp only [S]; omega)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add t0 t1) t2) t3) t4) t5).trans_eq ?_
  dsimp only [costBdMergeConst, C1, O1]; ring

def costBdRefineConst (maxOldDeg maxFineLen maxNewDeg maxArgs : ℕ) : ℕ :=
  7200 * (maxOldDeg + 1) * (maxFineLen + 1) + 3200 * (maxNewDeg + 1) +
    12800 * (maxArgs + 1) + 3000

lemma costBd_buildRefineCost_le (numV numA' maxOldDeg maxFineLen maxNewDeg sumNextOps
    maxArgs w : ℕ) :
    buildRefineCost numV numA' maxOldDeg maxFineLen maxNewDeg sumNextOps maxArgs w ≤
      costBdRefineConst maxOldDeg maxFineLen maxNewDeg maxArgs *
        (numV + numA' + sumNextOps + 1) * (w + 1) := by
  dsimp only [buildRefineCost, buildRefineSideCost, buildRefineSideVCost, buildRefineSideICost,
    buildRefineSideJCost, buildRefineCopySideCost, buildRefineCopyICost, buildRefineCopyJCost]
  let O1 := maxOldDeg + 1; let F1 := maxFineLen + 1
  let S := numV + numA' + sumNextOps + 1
  have hOF : 1 ≤ O1 * F1 := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hSI : 600 + 250 * w + maxFineLen * (180 * w + 700) ≤ (700 * F1) * (w + 1) :=
    (cb_add_w (cb_lin' w (by decide) le_rfl) (cb_mul_w (cb_lin w (by decide) le_rfl))).trans
      (Nat.mul_le_mul_right _ (cb_aff_succ (by decide)))
  have hSV : 1200 + 400 * w + maxOldDeg * (600 + 250 * w + maxFineLen * (180 * w + 700)) ≤
      (1200 * O1 * F1) * (w + 1) := by
    have hSI' : 600 + 250 * w + maxFineLen * (180 * w + 700) ≤ (1200 * F1) * (w + 1) :=
      hSI.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    exact (cb_add_w (cb_lin' w (by decide) le_rfl) (cb_mul_w hSI')).trans
      (Nat.mul_le_mul_right _ (cb_aff_succ_mul le_rfl (Nat.succ_pos _)))
  have hS : 300 + numV * (1200 + 400 * w +
      maxOldDeg * (600 + 250 * w + maxFineLen * (180 * w + 700))) ≤
      (1200 * O1 * F1 * (numV + 1)) * (w + 1) := by
    have h := cb_add_w (cb_const_w 300 w) (cb_mul_w' (x := numV) hSV)
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have h1 : 300 ≤ 1200 * (O1 * F1) :=
      (by decide : 300 ≤ 1200).trans (Nat.le_mul_of_pos_right _ hOF)
    exact (Nat.add_le_add_right h1 _).trans_eq (by ring)
  have hCI : 1400 + 300 * w + maxFineLen * (400 * w + 1500) ≤ (1500 * F1) * (w + 1) :=
    (cb_add_w (cb_lin' w (by decide) le_rfl) (cb_mul_w (cb_lin w (by decide) le_rfl))).trans
      (Nat.mul_le_mul_right _ (cb_aff_succ (by decide)))
  have hCS : 500 + 200 * w + maxOldDeg * (1400 + 300 * w + maxFineLen * (400 * w + 1500)) ≤
      (1500 * O1 * F1) * (w + 1) :=
    (cb_add_w (cb_lin' w (by decide) le_rfl) (cb_mul_w hCI)).trans
      (Nat.mul_le_mul_right _ (cb_aff_succ_mul (by decide) (Nat.succ_pos _)))
  have hCV : 1800 + 400 * w +
      2 * (500 + 200 * w + maxOldDeg * (1400 + 300 * w + maxFineLen * (400 * w + 1500))) ≤
      (4800 * O1 * F1) * (w + 1) := by
    have h := cb_add_w (cb_lin' w (by decide) le_rfl : 1800 + 400 * w ≤ 1800 * (w + 1))
      (cb_mul_w (x := 2) hCS)
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have h1 : 1800 ≤ 1800 * (O1 * F1) := Nat.le_mul_of_pos_right _ hOF
    exact (Nat.add_le_add_right h1 _).trans_eq (by ring)
  have h := cb_add_w (cb_add_w (cb_add_w (cb_add_w
    (cb_lin' w (by decide) le_rfl : 3000 + 500 * w ≤ 3000 * (w + 1))
    (cb_mul_w (x := 2) hS)) (costBd_buildFGFromListsCost_le numV numA' maxNewDeg w))
    (cb_mul_w' (x := numV) hCV))
    (costBd_allocAndExecFlatStepCost_le numV numV sumNextOps maxArgs w 2)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  have t0 : 3000 ≤ 3000 * S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have t1 : 2 * (1200 * O1 * F1 * (numV + 1)) ≤ 2400 * O1 * F1 * S := by
    have : numV + 1 ≤ S := by dsimp only [S]; omega
    exact (Nat.mul_le_mul_left 2 (cb_scale_S this)).trans_eq (by ring)
  have t2 : 3200 * (maxNewDeg + 1) * (numV + numA' + 1) ≤ 3200 * (maxNewDeg + 1) * S :=
    cb_scale_S (by dsimp only [S]; omega)
  have t3 : 4800 * O1 * F1 * numV ≤ 4800 * O1 * F1 * S := cb_scale_S (by dsimp only [S]; omega)
  have t4 : 6400 * (maxArgs + 1) * (numV + numV + sumNextOps + 1) ≤
      12800 * (maxArgs + 1) * S :=
    (cb_scale_S (by dsimp only [S]; omega : numV + numV + sumNextOps + 1 ≤ 2 * S)).trans_eq
      (by ring)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add t0 t1) t2) t3) t4).trans_eq ?_
  dsimp only [costBdRefineConst, O1, F1]; ring

def costBdPadZeroConst (maxOldDeg maxZDeg maxArgs : ℕ) : ℕ :=
  11700 * (maxOldDeg + maxZDeg + 1) + 13000 * (maxArgs + 1) + 5600

lemma costBd_buildPadZeroCost_le (numV numA numZ maxOldDeg maxZDeg sumNextOps maxArgs w : ℕ) :
    buildPadZeroCost numV numA numZ maxOldDeg maxZDeg sumNextOps maxArgs w ≤
      costBdPadZeroConst maxOldDeg maxZDeg maxArgs *
        (numV + numA + numZ + sumNextOps + 1) * (w + 1) := by
  dsimp only [buildPadZeroCost, padZeroSideCost, copyWordStepCost, fillIdStepCost]
  let D1 := maxOldDeg + maxZDeg + 1
  let S := numV + numA + numZ + sumNextOps + 1
  have hPS : 1800 + 300 * w + maxOldDeg * (100 * w + 700) + maxZDeg * (100 * w + 700) ≤
      (1800 * D1) * (w + 1) := by
    have h := cb_add_w (cb_add_w (cb_lin' w (by decide) le_rfl : 1800 + 300 * w ≤ 1800 * (w + 1))
      (cb_mul_w (x := maxOldDeg) (cb_lin w (by decide) le_rfl : 100 * w + 700 ≤ 700 * (w + 1))))
      (cb_mul_w (x := maxZDeg) (cb_lin w (by decide) le_rfl : 100 * w + 700 ≤ 700 * (w + 1)))
    refine h.trans (Nat.mul_le_mul_right _ ?_); dsimp only [D1]; omega
  have hPV : 900 + 200 * w +
      2 * (1800 + 300 * w + maxOldDeg * (100 * w + 700) + maxZDeg * (100 * w + 700)) ≤
      (4500 * D1) * (w + 1) := by
    have h := cb_add_w (cb_lin' w (by decide) le_rfl : 900 + 200 * w ≤ 900 * (w + 1))
      (cb_mul_w (x := 2) hPS)
    refine h.trans (Nat.mul_le_mul_right _ ?_); dsimp only [D1]; omega
  have h := cb_add_w (cb_add_w (cb_add_w (cb_add_w (cb_add_w
    (cb_lin' w (by decide) le_rfl : 4000 + 600 * w ≤ 4000 * (w + 1))
    (cb_const_w ((3 * numA + 3 * numZ) * 414) w))
    (cb_mul_w' (x := numV) hPV))
    (costBd_buildFGFromListsCost_le numV (numA + numZ) (maxOldDeg + maxZDeg) w))
    (cb_const_w (numV * 318) w))
    (costBd_runUnitArcStepAndExecCost_le numV maxOldDeg sumNextOps maxArgs w)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  have t0 : 4000 ≤ 4000 * S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have t1 : (3 * numA + 3 * numZ) * 414 ≤ 1242 * S := by
    have he : (3 * numA + 3 * numZ) * 414 = 1242 * (numA + numZ) := by ring
    have hs : numA + numZ ≤ S := by
      dsimp only [S]
      exact (Nat.le_add_left (numA + numZ) numV).trans
        (by rw [← Nat.add_assoc]; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    rw [he]; exact cb_scale_S hs
  have t2 : 4500 * D1 * numV ≤ 4500 * D1 * S := cb_scale_S (by dsimp only [S]; omega)
  have t3 : 3200 * D1 * (numV + (numA + numZ) + 1) ≤ 3200 * D1 * S :=
    cb_scale_S (by dsimp only [S]; omega)
  have t4 : numV * 318 ≤ 358 * S := by
    have hs : numV ≤ S := by
      dsimp only [S]
      exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by decide) hs
  have t5 : (4000 * (maxOldDeg + 1) + 13000 * (maxArgs + 1)) * (numV + sumNextOps + 1) ≤
      (4000 * D1 + 13000 * (maxArgs + 1)) * S :=
    Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4000
        (Nat.add_le_add_right (Nat.le_add_right maxOldDeg maxZDeg) 1)) _)
      (Nat.add_le_add_right (Nat.add_le_add_right
        ((Nat.le_add_right numV numA).trans (Nat.le_add_right _ numZ)) sumNextOps) 1)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add t0 t1) t2) t3) t4) t5).trans_eq ?_
  dsimp only [costBdPadZeroConst, D1]; ring

def costBdCoarsenConst (maxOldDeg maxCoDeg maxArgs : ℕ) : ℕ :=
  4000 * (maxOldDeg + 1) + 3200 * (maxCoDeg + 1) + 13000 * (maxArgs + 1) + 8000

lemma costBd_buildCoarsenCost_le (numV numA numC maxOldDeg maxCoDeg sumNextOps maxArgs w : ℕ) :
    buildCoarsenCost numV numA numC maxOldDeg maxCoDeg sumNextOps maxArgs w ≤
      costBdCoarsenConst maxOldDeg maxCoDeg maxArgs *
        (numV + numA + numC + sumNextOps + 1) * (w + 1) := by
  dsimp only [buildCoarsenCost, coarsenArcsStepCost, coarsenTgtOuterBaseCost,
    coarsenTgtInnerStepCost, fillIdStepCost]
  let S := numV + numA + numC + sumNextOps + 1
  have h := cb_add_w (cb_add_w (cb_add_w (cb_add_w (cb_add_w (cb_add_w
    (cb_lin' w (by decide) le_rfl : 2500 + 300 * w ≤ 2500 * (w + 1))
    (cb_mul_w' (x := numC) (cb_lin w (by decide) le_rfl : 200 * w + 1600 ≤ 1600 * (w + 1))))
    (costBd_buildFGFromListsCost_le numV numC maxCoDeg w))
    (cb_const_w (numV * 318) w))
    (cb_mul_w' (x := numC) (cb_lin w (by decide) le_rfl : 200 * w + 2000 ≤ 2000 * (w + 1))))
    (cb_mul_w' (x := numA) (cb_lin w (by decide) le_rfl : 200 * w + 1500 ≤ 1500 * (w + 1))))
    (costBd_runUnitArcStepAndExecCost_le numV maxOldDeg sumNextOps maxArgs w)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  have t0 : 2500 ≤ 2500 * S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have t1 : 1600 * numC ≤ 1600 * S := cb_scale_S (by dsimp only [S]; omega)
  have t2 : 3200 * (maxCoDeg + 1) * (numV + numC + 1) ≤ 3200 * (maxCoDeg + 1) * S :=
    cb_scale_S (by dsimp only [S]; omega)
  have t3 : numV * 318 ≤ 400 * S := by dsimp only [S]; omega
  have t4 : 2000 * numC ≤ 2000 * S := cb_scale_S (by dsimp only [S]; omega)
  have t5 : 1500 * numA ≤ 1500 * S := cb_scale_S (by dsimp only [S]; omega)
  have t6 : (4000 * (maxOldDeg + 1) + 13000 * (maxArgs + 1)) * (numV + sumNextOps + 1) ≤
      (4000 * (maxOldDeg + 1) + 13000 * (maxArgs + 1)) * S :=
    cb_scale_S (by dsimp only [S]; omega)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add t0 t1) t2) t3) t4) t5) t6).trans_eq ?_
  dsimp only [costBdCoarsenConst]; ring

def costBdFlipConst (maxDeg maxArgs : ℕ) : ℕ :=
  15300 * (maxDeg + 1) + 13000 * (maxArgs + 1) + 6000

lemma costBd_buildFlipCost_le (numV numA maxDeg sumNextOps maxArgs w : ℕ) :
    buildFlipCost numV numA maxDeg sumNextOps maxArgs w ≤
      costBdFlipConst maxDeg maxArgs * (numV + numA + sumNextOps + 1) * (w + 1) := by
  dsimp only [buildFlipCost, buildFlipSideCost, flipFilterStepCost, fillIdStepCost]
  let D1 := maxDeg + 1; let S := numV + numA + sumNextOps + 1
  have hFS : 1400 + 200 * w + 2 * maxDeg * (100 * w + 1000) ≤ (2000 * D1) * (w + 1) := by
    have h := cb_add_w (cb_lin' w (by decide) le_rfl : 1400 + 200 * w ≤ 1400 * (w + 1))
      (cb_mul_w (x := 2 * maxDeg) (cb_lin w (by decide) le_rfl : 100 * w + 1000 ≤ 1000 * (w + 1)))
    refine h.trans (Nat.mul_le_mul_right _ ?_); dsimp only [D1]; omega
  have hFV : 900 + 200 * w + 2 * (1400 + 200 * w + 2 * maxDeg * (100 * w + 1000)) ≤
      (4900 * D1) * (w + 1) := by
    have h := cb_add_w (cb_lin' w (by decide) le_rfl : 900 + 200 * w ≤ 900 * (w + 1))
      (cb_mul_w (x := 2) hFS)
    refine h.trans (Nat.mul_le_mul_right _ ?_); dsimp only [D1]; omega
  have h := cb_add_w (cb_add_w (cb_add_w (cb_add_w (cb_add_w
    (cb_lin' w (by decide) le_rfl : 3000 + 400 * w ≤ 3000 * (w + 1))
    (cb_mul_w' (x := numV) hFV))
    (cb_mul_w' (x := numA) (cb_lin' w (by decide) le_rfl : 2600 + 300 * w ≤ 2600 * (w + 1))))
    (costBd_buildFGFromListsCost_le numV numA (2 * maxDeg) w))
    (cb_const_w (numV * 318) w))
    (costBd_runUnitArcStepAndExecCost_le numV maxDeg sumNextOps maxArgs w)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  have t0 : 3000 ≤ 3000 * S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have t1 : 4900 * D1 * numV ≤ 4900 * D1 * S := cb_scale_S (by dsimp only [S]; omega)
  have t2 : 2600 * numA ≤ 2600 * S := cb_scale_S (by dsimp only [S]; omega)
  have t3 : 3200 * (2 * maxDeg + 1) * (numV + numA + 1) ≤ 6400 * D1 * S :=
    Nat.mul_le_mul (by dsimp only [D1]; omega) (by dsimp only [S]; omega)
  have t4 : numV * 318 ≤ 400 * S := by dsimp only [S]; omega
  have t5 : (4000 * D1 + 13000 * (maxArgs + 1)) * (numV + sumNextOps + 1) ≤
      (4000 * D1 + 13000 * (maxArgs + 1)) * S := cb_scale_S (by dsimp only [S]; omega)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add t0 t1) t2) t3) t4) t5).trans_eq ?_
  dsimp only [costBdFlipConst, D1]; ring

def costBdToLaneConst (d' maxOldDeg maxArgs : ℕ) : ℕ :=
  5100 * (d' + 1) + 4000 * (maxOldDeg + 1) + 13000 * (maxArgs + 1) + 5700

lemma costBd_buildToLaneCost_le (numA nX' numPos' d' maxOldDeg sumNextOps maxArgs w : ℕ) :
    buildToLaneCost numA nX' numPos' d' maxOldDeg sumNextOps maxArgs w ≤
      costBdToLaneConst d' maxOldDeg maxArgs *
        (numA + nX' + numPos' + sumNextOps + 1) * (w + 1) := by
  dsimp only [buildToLaneCost, toLaneNBitsStepCost, toLaneTgtStepCost]
  let S := numA + nX' + numPos' + sumNextOps + 1
  have h := cb_add_w (cb_add_w (cb_add_w (cb_add_w
    (cb_lin' w (by decide) le_rfl : 2500 + 300 * w ≤ 2500 * (w + 1))
    (costBd_fgFromSymGraphCost_le nX' numPos' d' w))
    (cb_mul_w' (x := numPos') (cb_lin w (by decide) le_rfl : 200 * w + 700 ≤ 700 * (w + 1))))
    (cb_mul_w' (x := numA) (cb_lin w (by decide) le_rfl : 600 * w + 2500 ≤ 2500 * (w + 1))))
    (costBd_runUnitArcStepAndExecCost_le numPos' maxOldDeg sumNextOps maxArgs w)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  have t0 : 2500 ≤ 2500 * S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have t1 : 5100 * (d' + 1) * (nX' + numPos' + 1) ≤ 5100 * (d' + 1) * S :=
    cb_scale_S (by dsimp only [S]; omega)
  have t2 : 700 * numPos' ≤ 700 * S := cb_scale_S (by dsimp only [S]; omega)
  have t3 : 2500 * numA ≤ 2500 * S := cb_scale_S (by dsimp only [S]; omega)
  have t4 : (4000 * (maxOldDeg + 1) + 13000 * (maxArgs + 1)) * (numPos' + sumNextOps + 1) ≤
      (4000 * (maxOldDeg + 1) + 13000 * (maxArgs + 1)) * S :=
    cb_scale_S (by dsimp only [S]; omega)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add t0 t1) t2) t3) t4).trans_eq ?_
  dsimp only [costBdToLaneConst]; ring

/-! ### S1 emission and `hBuildSubst` cost and heap bounds -/

private lemma cb_s1EmitGridCost_le (sb smax w : ℕ) :
    s1EmitGridCost sb smax w ≤ 35300 * (smax + 1) * (sb + 1) * (w + 1) := by
  dsimp only [s1EmitGridCost, s1EmitGridCoreCost, s1EmitGridBaseCost,
    s1EmitGridShiftCopyCost, s1EmitGridScCost, pushOpHdrCost]
  have hB : 7 * (132 * w + 1500) + 1200 * w + 10500 ≤ 21000 * (w + 1) := by
    have he : 7 * (132 * w + 1500) + 1200 * w + 10500 = 2124 * w + 21000 := by ring
    rw [he]; exact cb_lin w (by decide) le_rfl
  have hSCi : 132 * w + 1500 + 200 * w + 2500 + sb * (200 * w + 1200) ≤
      (4000 * (sb + 1)) * (w + 1) := by
    have he : 132 * w + 1500 + 200 * w + 2500 = 332 * w + 4000 := by ring
    rw [he]
    have h := cb_add_w (cb_lin w (by decide) le_rfl : 332 * w + 4000 ≤ 4000 * (w + 1))
      (cb_mul_w (x := sb) (cb_lin w (by decide) le_rfl : 200 * w + 1200 ≤ 1200 * (w + 1)))
    refine h.trans (Nat.mul_le_mul_right _ ?_); omega
  have hSC : 200 * w + 600 + (smax + 1) *
      (132 * w + 1500 + 200 * w + 2500 + sb * (200 * w + 1200)) ≤
      (4600 * (smax + 1) * (sb + 1)) * (w + 1) := by
    have h := cb_add_w (cb_lin w (by decide) le_rfl : 200 * w + 600 ≤ 600 * (w + 1))
      (cb_mul_w (x := smax + 1) hSCi)
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have h1 : 600 ≤ 600 * ((smax + 1) * (sb + 1)) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    exact (Nat.add_le_add_right h1 _).trans_eq (by ring)
  have hSc : 3 * (132 * w + 1500) + 600 * w + 4200 + sb * (900 * w + 5000) ≤
      (8700 * (sb + 1)) * (w + 1) := by
    have he : 3 * (132 * w + 1500) + 600 * w + 4200 = 996 * w + 8700 := by ring
    rw [he]
    have h := cb_add_w (cb_lin w (by decide) le_rfl : 996 * w + 8700 ≤ 8700 * (w + 1))
      (cb_mul_w (x := sb) (cb_lin w (by decide) le_rfl : 900 * w + 5000 ≤ 5000 * (w + 1)))
    refine h.trans (Nat.mul_le_mul_right _ ?_); omega
  have h := cb_add_w (cb_lin w (by decide) le_rfl : 300 * w + 1000 ≤ 1000 * (w + 1))
    (cb_add_w (cb_add_w hB hSC) hSc)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  have hp : 1 ≤ (smax + 1) * (sb + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have t0 : 1000 ≤ 1000 * ((smax + 1) * (sb + 1)) := Nat.le_mul_of_pos_right _ hp
  have t1 : 21000 ≤ 21000 * ((smax + 1) * (sb + 1)) := Nat.le_mul_of_pos_right _ hp
  have t2 : 8700 * (sb + 1) ≤ 8700 * ((smax + 1) * (sb + 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  exact (Nat.add_le_add t0 (Nat.add_le_add (Nat.add_le_add_right t1 _) t2)).trans_eq (by ring)

def costBdS1EmitProgConst (nI nE arity bs sm bS Sm CS q : ℕ) : ℕ :=
  109700 + 23000 * nI + 17700 * nE + 5500 * arity +
    35300 * (sm + 1) * (bs + 1) + 78600 * nE * (Sm + 1) * (bS + 1) +
    20000 * CS + 2500 * q

lemma costBd_s1EmitProgCost_le (nI nE arity bs sm bS Sm CS q w : ℕ) :
    s1EmitProgCost nI nE arity bs sm bS Sm CS q w ≤
      costBdS1EmitProgConst nI nE arity bs sm bS Sm CS q * (w + 1) := by
  dsimp only [s1EmitProgCost, s1CompOffsetsCoreCost, s1CompLayoutCost, s1EmitRecConCost,
    s1EmitFixedConsCost, s1EmitSelZeroCost, s1EmitPayFinalsCost, s1EmitAgreeConsCost,
    s1EmitPadConsCost, s1EmitPayGridsCost, s1EmitSerialCost, s1EmitSerialCoreCost, pushOpHdrCost]
  have h1 : 2000 * w + 24000 + (nI + nE) * (264 * w + 4000) ≤
      (24000 + 4000 * (nI + nE)) * (w + 1) :=
    cb_add_w (cb_lin w (by decide) le_rfl) (cb_mul_w' (cb_lin w (by decide) le_rfl))
  have h2 : 1600 * w + 13000 ≤ 13000 * (w + 1) := cb_lin w (by decide) le_rfl
  have h3 : 132 * w + 1500 + 150 * w + 1500 + arity * (900 * w + 5500) ≤
      (3000 + 5500 * arity) * (w + 1) := by
    have he : 132 * w + 1500 + 150 * w + 1500 = 282 * w + 3000 := by ring
    rw [he]
    exact cb_add_w (cb_lin w (by decide) le_rfl) (cb_mul_w' (cb_lin w (by decide) le_rfl))
  have h4a : 2 * (132 * w + 1500) + 2000 ≤ 5000 * (w + 1) := by
    have he : 2 * (132 * w + 1500) + 2000 = 264 * w + 5000 := by ring
    rw [he]; exact cb_lin w (by decide) le_rfl
  have h4b : 16 * w + 400 + nE * (132 * w + 1500 + 200 * w + 2400) ≤
      (400 + 3900 * nE) * (w + 1) := by
    have he : 132 * w + 1500 + 200 * w + 2400 = 332 * w + 3900 := by ring
    rw [he]
    exact cb_add_w (cb_lin w (by decide) le_rfl) (cb_mul_w' (cb_lin w (by decide) le_rfl))
  have h4c : 16 * w + 400 + 2 * nE * (132 * w + 1500 + 200 * w + 3400) ≤
      (400 + 4900 * (2 * nE)) * (w + 1) := by
    have he : 132 * w + 1500 + 200 * w + 3400 = 332 * w + 4900 := by ring
    rw [he]
    exact cb_add_w (cb_lin w (by decide) le_rfl) (cb_mul_w' (cb_lin w (by decide) le_rfl))
  have h4d : 16 * w + 400 + 2 * nI * (2 * (132 * w + 1500) + 600 * w + 6500) ≤
      (400 + 9500 * (2 * nI)) * (w + 1) := by
    have he : 2 * (132 * w + 1500) + 600 * w + 6500 = 864 * w + 9500 := by ring
    rw [he]
    exact cb_add_w (cb_lin w (by decide) le_rfl) (cb_mul_w' (cb_lin w (by decide) le_rfl))
  have h5 : s1EmitGridCost bs sm w + 500 * w + 1000 ≤
      (35300 * (sm + 1) * (bs + 1) + 1000) * (w + 1) := by
    rw [Nat.add_assoc]
    exact cb_add_w (cb_s1EmitGridCost_le bs sm w) (cb_lin w (by decide) le_rfl)
  have h6i : s1EmitGridCost bS Sm w + 800 * w + 4000 ≤
      (39300 * (Sm + 1) * (bS + 1)) * (w + 1) := by
    rw [Nat.add_assoc]
    have h := cb_add_w (cb_s1EmitGridCost_le bS Sm w)
      (cb_lin w (by decide) le_rfl : 800 * w + 4000 ≤ 4000 * (w + 1))
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have hp : 4000 ≤ 4000 * ((Sm + 1) * (bS + 1)) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    exact (Nat.add_le_add_left hp _).trans_eq (by ring)
  have h6 : 200 * w + 500 + 2 * nE * (s1EmitGridCost bS Sm w + 800 * w + 4000) ≤
      (500 + 2 * nE * (39300 * (Sm + 1) * (bS + 1))) * (w + 1) :=
    cb_add_w (cb_lin w (by decide) le_rfl) (cb_mul_w h6i)
  have h7 : 500 * w + 1000 +
      (9 * (132 * w + 1500) + 12000 * w + 35000 + (4 + 8 * CS + q) * (600 * w + 2500)) +
      600 * w + 2000 ≤ (61500 + 20000 * CS + 2500 * q) * (w + 1) := by
    have he : 500 * w + 1000 +
        (9 * (132 * w + 1500) + 12000 * w + 35000 + (4 + 8 * CS + q) * (600 * w + 2500)) +
        600 * w + 2000 =
        (14288 * w + 51500) + (4 + 8 * CS + q) * (600 * w + 2500) := by ring
    rw [he]
    have h := cb_add_w (cb_lin w (by decide) le_rfl : 14288 * w + 51500 ≤ 51500 * (w + 1))
      (cb_mul_w' (x := 4 + 8 * CS + q)
        (cb_lin w (by decide) le_rfl : 600 * w + 2500 ≤ 2500 * (w + 1)))
    exact h.trans_eq (by ring)
  have h := cb_add_w (cb_add_w (cb_add_w (cb_add_w (cb_add_w (cb_add_w (cb_add_w
    h1 (cb_const_w 500 w)) h2) h3)
    (cb_add_w (cb_add_w (cb_add_w h4a h4b) h4c) h4d)) h5) h6) h7
  refine h.trans_eq ?_
  dsimp only [costBdS1EmitProgConst]; ring

private lemma cb_readChoice114_le {bBits w : ℕ} (hb : bBits ≤ w) :
    readChoiceCost 114 bBits ≤ 750 * (w + 1) := by
  dsimp only [readChoiceCost]; omega

private lemma cb_s1CheckCost_le (nI nE w : ℕ) :
    s1CheckCost nI nE w ≤ (3000 + 1600 * nI + 1200 * nE) * (w + 1) ^ 2 := by
  dsimp only [s1CheckCost]
  have h0 : 3000 + 450 * w + w * (240 * w + 1150) ≤ 3000 * (w + 1) ^ 2 := by
    have he : 3000 * (w + 1) ^ 2 = 3000 + 6000 * w + 3000 * (w * w) := by ring
    have hl : 3000 + 450 * w + w * (240 * w + 1150) = 3000 + 1600 * w + 240 * (w * w) := by ring
    rw [he, hl]
    exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right w (by decide)))
      (Nat.mul_le_mul_right (w * w) (by decide))
  have h1 : nI * (1600 + 420 * w) ≤ (1600 * nI) * (w + 1) ^ 2 :=
    (cb_mul_w' (cb_lin' w (by decide) le_rfl)).trans (cb_w_le_sq _ w)
  have h2 : nE * (132 * w + 1200) ≤ (1200 * nE) * (w + 1) ^ 2 :=
    (cb_mul_w' (cb_lin w (by decide) le_rfl)).trans (cb_w_le_sq _ w)
  exact cb_add_w2 (cb_add_w2 h0 h1) h2

private lemma cb_s1FindGICost_le (nI gICnt w : ℕ) :
    s1FindGICost nI gICnt w ≤ (700 + 400 * nI + gICnt * (850 + 1110 * nI)) * (w + 1) := by
  dsimp only [s1FindGICost]
  have hi : 850 + nI * (132 * w + 1110) ≤ (850 + 1110 * nI) * (w + 1) :=
    cb_add_w (cb_const_w 850 w) (cb_mul_w' (cb_lin w (by decide) le_rfl))
  have h := cb_add_w (cb_add_w (cb_const_w 700 w) (cb_const_w (nI * 400) w))
    (cb_mul_w (x := gICnt) hi)
  exact h.trans_eq (by rw [Nat.mul_comm nI 400])

private lemma cb_s1CntWidthCost_le (w : ℕ) :
    s1CntWidthCost w ≤ 1600 * (w + 1) ^ 2 := by
  dsimp only [s1CntWidthCost]
  have he : 1600 * (w + 1) ^ 2 = 1600 + 3200 * w + 1600 * (w * w) := by ring
  have hl : 1600 + 350 * w + w * (66 * w + 550) = 1600 + 900 * w + 66 * (w * w) := by ring
  rw [he, hl]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right w (by decide)))
    (Nat.mul_le_mul_right (w * w) (by decide))

noncomputable def costBdSubstIterConst {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn) : ℕ :=
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let gI := (gIList N E.T.KI).length
  let ep := costBdS1EmitProgConst nI nE (E.P.W.arity nE nI) E.P.W.bs E.P.W.sm
    E.P.W.bS E.P.W.Sm (pickCS (pickConstsOf E.T E.P.W.ib)) (nE * E.P.W.ib)
  7850 + 2000 * nI + 3024 * nE + gI * (850 + 1110 * nI) + nV * (ep + 1974)

lemma costBd_buildSubstPass1IterCost_le {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {bBitsS bBitsE w : ℕ} (hbS : bBitsS ≤ w) (hbE : bBitsE ≤ w) :
    buildSubstPass1IterCost S_rn E bBitsS bBitsE w ≤
      costBdSubstIterConst S_rn E * (w + 1) ^ 2 := by
  dsimp only [buildSubstPass1IterCost]
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let ep := costBdS1EmitProgConst nI nE (E.P.W.arity nE nI) E.P.W.bs E.P.W.sm
    E.P.W.bS E.P.W.Sm (pickCS (pickConstsOf E.T E.P.W.ib)) (nE * E.P.W.ib)
  have heS : readChoiceCost 114 bBitsE + 100 * w + 900 + 174 ≤ 1824 * (w + 1) := by
    have h := cb_add_w (cb_readChoice114_le hbE)
      (cb_lin w (by decide) le_rfl : 100 * w + 1074 ≤ 1074 * (w + 1))
    have hr : readChoiceCost 114 bBitsE + 100 * w + 900 + 174 =
        readChoiceCost 114 bBitsE + (100 * w + 1074) := by ring
    rw [hr]; exact h
  have heL : 350 + nE * (readChoiceCost 114 bBitsE + 100 * w + 900 + 174) ≤
      (350 + nE * 1824) * (w + 1) ^ 2 :=
    (cb_add_w (cb_const_w 350 w) (cb_mul_w heS)).trans (cb_w_le_sq _ w)
  have hvS : s1EmitProgCost nI nE (E.P.W.arity nE nI) E.P.W.bs E.P.W.sm
      E.P.W.bS E.P.W.Sm (pickCS (pickConstsOf E.T E.P.W.ib)) (nE * E.P.W.ib) w +
      200 * w + 1800 + 174 ≤ (ep + 1974) * (w + 1) := by
    have hr : ∀ x : ℕ, x + 200 * w + 1800 + 174 = x + (200 * w + 1974) := fun _ => by ring
    rw [hr]
    exact cb_add_w (costBd_s1EmitProgCost_le _ _ _ _ _ _ _ _ _ w) (cb_lin w (by decide) le_rfl)
  have hvL : 350 + nV * (s1EmitProgCost nI nE (E.P.W.arity nE nI) E.P.W.bs E.P.W.sm
      E.P.W.bS E.P.W.Sm (pickCS (pickConstsOf E.T E.P.W.ib)) (nE * E.P.W.ib) w +
      200 * w + 1800 + 174) ≤ (350 + nV * (ep + 1974)) * (w + 1) ^ 2 :=
    (cb_add_w (cb_const_w 350 w) (cb_mul_w hvS)).trans (cb_w_le_sq _ w)
  have h := cb_add_w2 (cb_add_w2 (cb_add_w2 (cb_add_w2 (cb_add_w2 (cb_add_w2 (cb_add_w2
    ((cb_readChoice114_le hbS).trans (cb_w_le_sq _ w)) heL)
    ((cb_lin' w (by decide) le_rfl : 600 + 100 * w ≤ 600 * (w + 1)).trans (cb_w_le_sq _ w)))
    (cb_s1CheckCost_le nI nE w))
    ((cb_s1FindGICost_le nI (gIList N E.T.KI).length w).trans (cb_w_le_sq _ w)))
    (cb_s1CntWidthCost_le w)) hvL)
    ((cb_const_w 500 w).trans (cb_w_le_sq _ w))
  refine h.trans_eq ?_
  dsimp only [costBdSubstIterConst, nI, nE, nV, ep]; ring

private lemma cb_substInitFG_le (numV numND numΓ nE maxDeg w : ℕ) :
    buildSubstInitFGCost numV numND numΓ nE maxDeg w ≤
      (9300 + 2600 * nE + 3200 * (maxDeg + 1) * (nE + 1)) *
        (numV + numND + numΓ + 1) * (w + 1) := by
  dsimp only [buildSubstInitFGCost]
  let S := numV + numND + numΓ + 1
  have h := cb_add_w (cb_add_w (cb_add_w (cb_add_w
    (cb_lin' w (by decide) le_rfl : 4500 + 600 * w ≤ 4500 * (w + 1))
    (cb_mul_w' (x := numV) (cb_lin w (by decide) le_rfl : 400 * w + 2400 ≤ 2400 * (w + 1))))
    (cb_mul_w' (x := numND) (cb_lin w (by decide) le_rfl : 400 * w + 2400 ≤ 2400 * (w + 1))))
    (cb_mul_w' (x := numΓ * nE) (cb_lin w (by decide) le_rfl : 350 * w + 2600 ≤ 2600 * (w + 1))))
    (costBd_buildFGFromListsCost_le numV (numND + numΓ * nE) maxDeg w)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  have t0 : 4500 ≤ 4500 * S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have t1 : 2400 * numV ≤ 2400 * S := cb_scale_S (by dsimp only [S]; omega)
  have t2 : 2400 * numND ≤ 2400 * S := cb_scale_S (by dsimp only [S]; omega)
  have t3 : 2600 * (numΓ * nE) ≤ 2600 * nE * S := by
    have : numΓ ≤ S := by dsimp only [S]; omega
    calc 2600 * (numΓ * nE) = 2600 * nE * numΓ := by ring
      _ ≤ 2600 * nE * S := cb_scale_S this
  have hsz : numV + (numND + numΓ * nE) + 1 ≤ (nE + 1) * S := by
    have h1 : numV + numND + 1 ≤ S := by dsimp only [S]; omega
    have h2 : numΓ * nE ≤ nE * S := by
      rw [Nat.mul_comm]; exact cb_scale_S (by dsimp only [S]; omega)
    calc numV + (numND + numΓ * nE) + 1 = (numV + numND + 1) + numΓ * nE := by ring
      _ ≤ S + nE * S := Nat.add_le_add h1 h2
      _ = (nE + 1) * S := by ring
  have t4 : 3200 * (maxDeg + 1) * (numV + (numND + numΓ * nE) + 1) ≤
      3200 * (maxDeg + 1) * (nE + 1) * S :=
    (cb_scale_S hsz).trans_eq (by ring)
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add t0 t1) t2) t3) t4).trans_eq (by ring)

private lemma cb_substDesc_le (numV numΓ nI nE nV maxOldDeg maxS1Ops maxArgs w c : ℕ) :
    buildSubstDescCost numV numΓ nI nE nV maxOldDeg maxS1Ops maxArgs w (eC c) ≤
      (8600 + 6800 * maxOldDeg +
        nV * (6400 + (2 * nI + 2 * nE) * 4000 + maxS1Ops * (2800 * (maxArgs + 1) + 200))) *
        (numV + numΓ + 1) * (w + 1) := by
  dsimp only [buildSubstDescCost]
  let S := numV + numΓ + 1
  have hV : 6200 + 450 * w + 2 * maxOldDeg * (600 * w + 3400) ≤
      (6200 + 6800 * maxOldDeg) * (w + 1) := by
    have h := cb_add_w (cb_lin' w (by decide) le_rfl : 6200 + 450 * w ≤ 6200 * (w + 1))
      (cb_mul_w (x := 2 * maxOldDeg)
        (cb_lin w (by decide) le_rfl : 600 * w + 3400 ≤ 3400 * (w + 1)))
    exact h.trans_eq (by ring)
  have hDS : emitEqBlockOpCost w (eC c) + 250 * w + 2000 ≤ 4000 * (w + 1) := by
    rw [Nat.add_assoc]
    exact cb_add_w (costBd_emitEqBlockOpCost_le w c) (cb_lin w (by decide) le_rfl)
  have hCl : cloneOpStepCost maxArgs w + 200 ≤ (2800 * (maxArgs + 1) + 200) * (w + 1) :=
    cb_add_w (costBd_cloneOpStepCost_le maxArgs w) (cb_const_w 200 w)
  have hT : 6400 + 800 * w + (2 * nI + 2 * nE) * (emitEqBlockOpCost w (eC c) + 250 * w + 2000) +
      maxS1Ops * (cloneOpStepCost maxArgs w + 200) ≤
      (6400 + (2 * nI + 2 * nE) * 4000 + maxS1Ops * (2800 * (maxArgs + 1) + 200)) * (w + 1) :=
    cb_add_w (cb_add_w (cb_lin' w (by decide) le_rfl) (cb_mul_w hDS)) (cb_mul_w hCl)
  have h := cb_add_w (cb_add_w (cb_lin' w (by decide) le_rfl : 2400 + 200 * w ≤ 2400 * (w + 1))
    (cb_mul_w' (x := numV) hV)) (cb_mul_w' (x := numΓ * nV) hT)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  let K := 6400 + (2 * nI + 2 * nE) * 4000 + maxS1Ops * (2800 * (maxArgs + 1) + 200)
  have t0 : 2400 ≤ 2400 * S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have t1 : (6200 + 6800 * maxOldDeg) * numV ≤ (6200 + 6800 * maxOldDeg) * S :=
    cb_scale_S (by dsimp only [S]; omega)
  have t2 : K * (numΓ * nV) ≤ nV * K * S := by
    calc K * (numΓ * nV) = nV * K * numΓ := by ring
      _ ≤ nV * K * S := cb_scale_S (by dsimp only [S]; omega)
  exact (Nat.add_le_add (Nat.add_le_add t0 t1) t2).trans_eq (by dsimp only [K]; ring)

noncomputable def costBdSubstCostConst {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    (maxOldDeg maxDeg maxArgs : ℕ) : ℕ :=
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let s1Ops := s1MaxOps N E.P
  let siteK := nV * (2 * nI + 2 * nE + s1Ops)
  (2374 + costBdSubstIterConst S_rn E) +
    (9300 + 2600 * nE + 3200 * (maxDeg + 1) * (nE + 1)) +
    (8600 + 6800 * maxOldDeg +
      nV * (6400 + (2 * nI + 2 * nE) * 4000 + s1Ops * (2800 * (maxArgs + 1) + 200))) +
    6400 * (maxArgs + 1) * (3 + siteK + 2 * maxOldDeg) + 1000

lemma costBd_buildSubstCost_le {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    (numV numND numΓ maxOldDeg maxDeg maxArgs sumOldOps : ℕ)
    {bBitsS bBitsE w : ℕ} (c : ℕ) (hbS : bBitsS ≤ w) (hbE : bBitsE ≤ w) :
    buildSubstCost S_rn E numV numND numΓ maxOldDeg maxDeg maxArgs sumOldOps
        bBitsS bBitsE w (eC c) ≤
      costBdSubstCostConst S_rn E maxOldDeg maxDeg maxArgs *
        (numV + numND + numΓ + sumOldOps + 1) * (w + 1) ^ 2 := by
  dsimp only [buildSubstCost, buildSubstPass1Cost]
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let s1Ops := s1MaxOps N E.P
  let S := numV + numND + numΓ + sumOldOps + 1
  have hP1i : buildSubstPass1IterCost S_rn E bBitsS bBitsE w + 174 ≤
      (costBdSubstIterConst S_rn E + 174) * (w + 1) ^ 2 :=
    cb_add_w2 (costBd_buildSubstPass1IterCost_le S_rn E hbS hbE)
      ((cb_const_w 174 w).trans (cb_w_le_sq _ w))
  have hP1 : 2200 + 400 * w + numΓ * (buildSubstPass1IterCost S_rn E bBitsS bBitsE w + 174) ≤
      ((2374 + costBdSubstIterConst S_rn E) * S) * (w + 1) ^ 2 := by
    have hm : numΓ * (buildSubstPass1IterCost S_rn E bBitsS bBitsE w + 174) ≤
        ((costBdSubstIterConst S_rn E + 174) * numΓ) * (w + 1) ^ 2 :=
      (Nat.mul_le_mul_left numΓ hP1i).trans_eq (by ring)
    have h := cb_add_w2
      ((cb_lin' w (by decide) le_rfl : 2200 + 400 * w ≤ 2200 * (w + 1)).trans (cb_w_le_sq _ w)) hm
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have t0 : 2200 ≤ 2200 * S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have t1 : (costBdSubstIterConst S_rn E + 174) * numΓ ≤
        (costBdSubstIterConst S_rn E + 174) * S := cb_scale_S (by dsimp only [S]; omega)
    exact (Nat.add_le_add t0 t1).trans_eq (by ring)
  have hFG : buildSubstInitFGCost numV numND numΓ nE maxDeg w ≤
      ((9300 + 2600 * nE + 3200 * (maxDeg + 1) * (nE + 1)) * S) * (w + 1) ^ 2 :=
    ((cb_substInitFG_le numV numND numΓ nE maxDeg w).trans
      (Nat.mul_le_mul_right _ (cb_scale_S (by dsimp only [S]; omega)))).trans (cb_w_le_sq _ w)
  have hD : buildSubstDescCost numV numΓ nI nE nV maxOldDeg s1Ops maxArgs w (eC c) ≤
      ((8600 + 6800 * maxOldDeg +
        nV * (6400 + (2 * nI + 2 * nE) * 4000 + s1Ops * (2800 * (maxArgs + 1) + 200))) * S) *
        (w + 1) ^ 2 :=
    ((cb_substDesc_le numV numΓ nI nE nV maxOldDeg s1Ops maxArgs w c).trans
      (Nat.mul_le_mul_right _ (cb_scale_S (by dsimp only [S]; omega)))).trans (cb_w_le_sq _ w)
  let siteK := nV * (2 * nI + 2 * nE + s1Ops)
  have hEx : allocAndExecFlatStepCost numV numV
      (sumOldOps + numΓ * nV * (2 * nI + 2 * nE + s1Ops) + 2 * numV * maxOldDeg)
      maxArgs w (eC c) ≤
      (6400 * (maxArgs + 1) * (3 + siteK + 2 * maxOldDeg) * S) * (w + 1) ^ 2 := by
    have hsz : numV + numV +
        (sumOldOps + numΓ * nV * (2 * nI + 2 * nE + s1Ops) + 2 * numV * maxOldDeg) + 1 ≤
        (3 + siteK + 2 * maxOldDeg) * S := by
      have a1 : numV + numV + sumOldOps + 1 ≤ 3 * S := by dsimp only [S]; omega
      have a2 : numΓ * nV * (2 * nI + 2 * nE + s1Ops) ≤ siteK * S := by
        calc numΓ * nV * (2 * nI + 2 * nE + s1Ops) = siteK * numΓ := by dsimp only [siteK]; ring
          _ ≤ siteK * S := cb_scale_S (by dsimp only [S]; omega)
      have a3 : 2 * numV * maxOldDeg ≤ 2 * maxOldDeg * S := by
        calc 2 * numV * maxOldDeg = 2 * maxOldDeg * numV := by ring
          _ ≤ 2 * maxOldDeg * S := cb_scale_S (by dsimp only [S]; omega)
      calc numV + numV +
            (sumOldOps + numΓ * nV * (2 * nI + 2 * nE + s1Ops) + 2 * numV * maxOldDeg) + 1
          = (numV + numV + sumOldOps + 1) + numΓ * nV * (2 * nI + 2 * nE + s1Ops) +
              2 * numV * maxOldDeg := by ring
        _ ≤ 3 * S + siteK * S + 2 * maxOldDeg * S := Nat.add_le_add (Nat.add_le_add a1 a2) a3
        _ = (3 + siteK + 2 * maxOldDeg) * S := by ring
    exact ((costBd_allocAndExecFlatStepCost_le _ _ _ _ _ c).trans
      (Nat.mul_le_mul_right _ ((cb_scale_S hsz).trans_eq (by ring)))).trans (cb_w_le_sq _ w)
  have h1000 : 1000 ≤ (1000 * S) * (w + 1) ^ 2 :=
    ((cb_const_w 1000 w).trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))).trans
      (cb_w_le_sq _ w)
  have h := cb_add_w2 (cb_add_w2 (cb_add_w2 (cb_add_w2 hP1 hFG) hD) hEx) h1000
  refine h.trans_eq ?_
  dsimp only [costBdSubstCostConst, nI, nE, nV, s1Ops, siteK]; ring

noncomputable def costBdSubstHeapConst {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    (maxOldDeg maxDeg maxArgs : ℕ) : ℕ :=
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let s1Ops := s1MaxOps N E.P
  let aK := 7 + 2 * maxArgs
  100 + 10 * nE + nV * (4 + s1FrameSize N E.P) + 4 * maxDeg + 6 * maxOldDeg +
    nV * ((2 * nI + 2 * nE) * 11 + s1Ops * aK) +
    (1 + nV * (2 * nI + 2 * nE + s1Ops) + 2 * maxOldDeg) * aK

private lemma cb_substHeap_arith (numV numND numΓ sumOldOps nI nE nV s1Ops fSz
    maxOldDeg maxDeg maxArgs : ℕ) :
    let numA' := numND + numΓ * nE
    let aK := 7 + 2 * maxArgs
    let S := numV + numND + numΓ + sumOldOps + 1
    (2 * numΓ * nE + 4 * numΓ * nV + numΓ * nV * fSz) +
      (4 * numV + 3 * numA' + (4 + 6 * numV + 5 * numA' + 4 * numV * maxDeg)) +
      (7 * numV + numV * (3 + 6 * maxOldDeg) +
        numΓ * nV * ((2 * nI + 2 * nE) * 11 + s1Ops * aK)) +
      (4 * numV + (sumOldOps + numΓ * nV * (2 * nI + 2 * nE + s1Ops) + 2 * numV * maxOldDeg) *
        aK) + 64 ≤
      (100 + 10 * nE + nV * (4 + fSz) + 4 * maxDeg + 6 * maxOldDeg +
        nV * ((2 * nI + 2 * nE) * 11 + s1Ops * aK) +
        (1 + nV * (2 * nI + 2 * nE + s1Ops) + 2 * maxOldDeg) * aK) * S := by
  intro numA' aK S
  have hV : numV ≤ S := by dsimp only [S]; omega
  have hND : numND ≤ S := by dsimp only [S]; omega
  have hG : numΓ ≤ S := by dsimp only [S]; omega
  have hO : sumOldOps ≤ S := by dsimp only [S]; omega
  have h1 : 1 ≤ S := Nat.succ_pos _
  have b0 : 24 * numV + 8 * numND + 68 ≤ 100 * S := by omega
  have b1 : 10 * nE * numΓ ≤ 10 * nE * S := cb_scale_S hG
  have b2 : nV * (4 + fSz) * numΓ ≤ nV * (4 + fSz) * S := cb_scale_S hG
  have b3 : 4 * maxDeg * numV ≤ 4 * maxDeg * S := cb_scale_S hV
  have b4 : 6 * maxOldDeg * numV ≤ 6 * maxOldDeg * S := cb_scale_S hV
  have b5 : nV * ((2 * nI + 2 * nE) * 11 + s1Ops * aK) * numΓ ≤
      nV * ((2 * nI + 2 * nE) * 11 + s1Ops * aK) * S := cb_scale_S hG
  have b6 : (sumOldOps + numΓ * nV * (2 * nI + 2 * nE + s1Ops) + 2 * numV * maxOldDeg) * aK ≤
      (1 + nV * (2 * nI + 2 * nE + s1Ops) + 2 * maxOldDeg) * aK * S := by
    have c1 : nV * (2 * nI + 2 * nE + s1Ops) * numΓ ≤ nV * (2 * nI + 2 * nE + s1Ops) * S :=
      cb_scale_S hG
    have c2 : 2 * maxOldDeg * numV ≤ 2 * maxOldDeg * S := cb_scale_S hV
    have cs : sumOldOps + numΓ * nV * (2 * nI + 2 * nE + s1Ops) + 2 * numV * maxOldDeg ≤
        (1 + nV * (2 * nI + 2 * nE + s1Ops) + 2 * maxOldDeg) * S := by
      calc sumOldOps + numΓ * nV * (2 * nI + 2 * nE + s1Ops) + 2 * numV * maxOldDeg
          = sumOldOps + nV * (2 * nI + 2 * nE + s1Ops) * numΓ + 2 * maxOldDeg * numV := by ring
        _ ≤ S + nV * (2 * nI + 2 * nE + s1Ops) * S + 2 * maxOldDeg * S :=
            Nat.add_le_add (Nat.add_le_add hO c1) c2
        _ = (1 + nV * (2 * nI + 2 * nE + s1Ops) + 2 * maxOldDeg) * S := by ring
    exact (Nat.mul_le_mul_right aK cs).trans_eq (by ring)
  calc (2 * numΓ * nE + 4 * numΓ * nV + numΓ * nV * fSz) +
        (4 * numV + 3 * numA' + (4 + 6 * numV + 5 * numA' + 4 * numV * maxDeg)) +
        (7 * numV + numV * (3 + 6 * maxOldDeg) +
          numΓ * nV * ((2 * nI + 2 * nE) * 11 + s1Ops * aK)) +
        (4 * numV + (sumOldOps + numΓ * nV * (2 * nI + 2 * nE + s1Ops) + 2 * numV * maxOldDeg) *
          aK) + 64
      = (24 * numV + 8 * numND + 68) + 10 * nE * numΓ + nV * (4 + fSz) * numΓ +
          4 * maxDeg * numV + 6 * maxOldDeg * numV +
          nV * ((2 * nI + 2 * nE) * 11 + s1Ops * aK) * numΓ +
          (sumOldOps + numΓ * nV * (2 * nI + 2 * nE + s1Ops) + 2 * numV * maxOldDeg) * aK := by
        dsimp only [numA']; ring
    _ ≤ 100 * S + 10 * nE * S + nV * (4 + fSz) * S + 4 * maxDeg * S + 6 * maxOldDeg * S +
          nV * ((2 * nI + 2 * nE) * 11 + s1Ops * aK) * S +
          (1 + nV * (2 * nI + 2 * nE + s1Ops) + 2 * maxOldDeg) * aK * S :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add b0 b1) b2) b3) b4) b5) b6
    _ = _ := by ring

lemma costBd_buildSubstHeapSz_le {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    (numV numND numΓ maxOldDeg maxDeg maxArgs sumOldOps : ℕ) :
    buildSubstHeapSz S_rn E numV numND numΓ maxOldDeg maxDeg maxArgs sumOldOps ≤
      costBdSubstHeapConst S_rn E maxOldDeg maxDeg maxArgs *
        (numV + numND + numΓ + sumOldOps + 1) :=
  cb_substHeap_arith numV numND numΓ sumOldOps (Fintype.card N.I) (Fintype.card N.E)
    (Fintype.card N.V) (s1MaxOps N E.P) (s1FrameSize N E.P) maxOldDeg maxDeg maxArgs

lemma costBd_buildSubstPass1HeapSz_le {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    (numV numND numΓ maxOldDeg maxDeg maxArgs sumOldOps : ℕ) :
    buildSubstPass1HeapSz S_rn E numΓ ≤
      buildSubstHeapSz S_rn E numV numND numΓ maxOldDeg maxDeg maxArgs sumOldOps := by
  dsimp only [buildSubstHeapSz]
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

/-! ### Shared `applyFlatStep` monotonicity, op-word sum, and choice-tape framing -/

lemma costBd_applyFlatStep_wires_le {sh sh' : FGShape} {D : LocalData sh sh'}
    {S : CanonSlots sh} {S' : CanonSlots sh'} {lib : List TermCircuit} {libEq : ℕ}
    (St : FlatStep D S S' lib libEq)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib []) {F : sh.Factors} (C : CanonSymFactors S F lib)
    (v : sh.Pos) :
    (C.p v).numIn + (C.p v).numHid ≤
      ((applyFlatStep St heqLib hLibOK C).p (D.π v)).numHid := by
  rw [applyFlatStep_numHid]
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (St.children_mem (D.π v) ⟨v, rfl⟩)
  have hv : ((St.children (D.π v))[i]'hi).1 = v := congrArg Subtype.val heq
  have hle := Finset.single_le_sum
    (f := fun j : Fin (St.children (D.π v)).length =>
      (C.p (((St.children (D.π v))[j.val]'j.isLt).1)).numIn +
        (C.p (((St.children (D.π v))[j.val]'j.isLt).1)).numHid)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i, hi⟩ : Fin (St.children (D.π v)).length))
  dsimp only at hle
  rw [hv] at hle
  exact hle.trans (Nat.le_add_left _ _)

lemma costBd_applyFlatStep_sum_ops_le {sh sh' : FGShape} {D : LocalData sh sh'}
    {S : CanonSlots sh} {S' : CanonSlots sh'} {lib : List TermCircuit} {libEq : ℕ}
    (St : FlatStep D S S' lib libEq)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib []) {F : sh.Factors} (C : CanonSymFactors S F lib) :
    ∑ v : sh.Pos, (C.p v).ops.length ≤
      ∑ w : sh'.Pos, ((applyFlatStep St heqLib hLibOK C).p w).ops.length := by
  let eSig : (Σ w : sh'.Pos, {v : sh.Pos // D.π v = w}) ≃ sh.Pos :=
    { toFun := fun x => x.2.1
      invFun := fun v => ⟨D.π v, ⟨v, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, h⟩⟩ => by cases h; rfl
      right_inv := fun _ => rfl }
  have h1 : ∑ v : sh.Pos, (C.p v).ops.length =
      ∑ w : sh'.Pos, ∑ v : {v : sh.Pos // D.π v = w}, (C.p v.1).ops.length := by
    rw [← Fintype.sum_equiv eSig (fun x => (C.p x.2.1).ops.length) _ (fun _ => rfl),
      Fintype.sum_sigma]
  rw [h1]
  refine Finset.sum_le_sum fun w _ => ?_
  let eCh : Fin (St.children w).length ≃ {v : sh.Pos // D.π v = w} :=
    Equiv.ofBijective (fun i => (St.children w)[i.val]'i.isLt)
      ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff (St.children_nodup w)).mp hij),
       fun v => by
         obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (St.children_mem w v)
         exact ⟨⟨i, hi⟩, heq⟩⟩
  rw [← Fintype.sum_equiv eCh (fun i => (C.p ((St.children w)[i.val]'i.isLt).1).ops.length)
    _ (fun _ => rfl), applyFlatStep_ops_length]
  exact (Finset.sum_le_sum fun i _ => Nat.le_add_left _ _).trans (Nat.le_add_left _ _)

private lemma cb_list_map_sum_le {α : Type*} (f : α → ℕ) {M : ℕ} :
    ∀ l : List α, (∀ x ∈ l, f x ≤ M) → (l.map f).sum ≤ M * l.length
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := h x (by simp)
    have hxs := cb_list_map_sum_le f xs (fun y hy => h y (by simp [hy]))
    exact (Nat.add_le_add hx hxs).trans_eq (by ring)

lemma costBd_sum_op_words_le {n maxArgs : ℕ} (p : Fin n → SymbolicTermProg)
    (hA : ∀ k, ∀ op ∈ (p k).ops, op.argsLen ≤ maxArgs) :
    ∑ k : Fin n, (7 * (p k).ops.length + 2 * ((p k).ops.map (·.argsLen)).sum) ≤
      (7 + 2 * maxArgs) * ∑ k : Fin n, (p k).ops.length := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := cb_list_map_sum_le (·.argsLen) (p k).ops (hA k)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hk) _).trans_eq (by ring)

lemma costBd_decodeLEBits_congr {wm wm' : ℕ → ℕ} {ptr len : ℕ}
    (h : ∀ x, ptr ≤ x → x < ptr + len → wm' x = wm x) :
    decodeLEBits wm' ptr len = decodeLEBits wm ptr len := by
  dsimp only [decodeLEBits]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h (ptr + j.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left j.isLt _)]

lemma costBd_decodeSubstChoice_congr {wm wm' : ℕ → ℕ} {cp ce bBitsS bBitsE nE γ : ℕ}
    (hfit : cp + (γ + 1) * (bBitsS + nE * bBitsE) ≤ ce)
    (h : ∀ x, cp ≤ x → x < ce → wm' x = wm x) :
    decodeSubstChoice wm' cp bBitsS bBitsE nE γ =
      decodeSubstChoice wm cp bBitsS bBitsE nE γ := by
  dsimp only [decodeSubstChoice]
  have hstep : (γ + 1) * (bBitsS + nE * bBitsE) =
      γ * (bBitsS + nE * bBitsE) + (bBitsS + nE * bBitsE) := Nat.add_one_mul _ _
  congr 1
  · exact costBd_decodeLEBits_congr fun x h1 h2 => h x (by omega) (by omega)
  · funext e
    have he : e.val * bBitsE + bBitsE ≤ nE * bBitsE := by
      rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right bBitsE e.isLt
    exact costBd_decodeLEBits_congr fun x h1 h2 => h x (by omega) (by omega)

lemma costBd_substIterGood_iff {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ) (a : (γ : Γ) → N.I → ℕ)
    {wm wm' : ℕ → ℕ} {cp ce bBitsS bBitsE : ℕ} (γ : Fin numΓ)
    (h : ∀ x, cp ≤ x → x < ce → wm' x = wm x) :
    substIterGood S_rn E cΓ a wm' cp ce bBitsS bBitsE γ ↔
      substIterGood S_rn E cΓ a wm cp ce bBitsS bBitsE γ := by
  dsimp only [substIterGood]
  refine and_congr_right fun hfit => ?_
  have hstep : (γ.val + 1) * (bBitsS + Fintype.card N.E * bBitsE) =
      γ.val * (bBitsS + Fintype.card N.E * bBitsE) + (bBitsS + Fintype.card N.E * bBitsE) :=
    Nat.add_one_mul _ _
  refine and_congr ?_ ?_
  · refine forall_congr' fun k => ?_
    rw [h _ (by omega) (by have := k.isLt; omega)]
  · rw [costBd_decodeSubstChoice_congr hfit h]

end MemStmtDiag

end Superlinear.CompressionBridge
