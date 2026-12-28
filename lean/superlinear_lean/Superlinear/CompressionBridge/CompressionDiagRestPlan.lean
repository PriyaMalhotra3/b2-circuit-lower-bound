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

public import Superlinear.CompressionBridge.CompressionDiagRestPlanPart1

/-!
# Compression-to-Diag `hBuildRestPlan` (`SubstPlanMem` Builder for `canonRestPtwSt2`)

Per-vertex execution proofs and `evalMemStmt_hBuildRestPlan` producing `SubstPlanMem` for Move 2
of `canonRest` (`canonRestPtwSt2`). Re-exports `CompressionDiagRestPlanPart1` (`hBuildRestPlan`,
`restPlanCost`, `restPlanHeapSz`, `restPlanClobs`,
`hBuildRestPlan_{allSlotsLt,maxConst,noStoreOut}`, and `restTransport*`).
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge
open RestPlanAux

/-! ### Part 2c: Per-vertex execution proofs and `evalMemStmt_hBuildRestPlan` -/

section RestPlanVertRun

private def rpArcWd (wm0 : ℕ → ℕ) (aTblP numV D g i h : ℕ) : ℕ :=
  wm0 (aTblP + 3 * (numV + g * (D * D) + (i * D + h)) + 2)

private lemma rp_arc_le {aTblP numV numG D g i h lim : ℕ}
    (hg : g < numG) (hi : i < D) (hh : h < D)
    (hlim : aTblP + 3 * (numV + numG * (D * D)) ≤ lim) :
    aTblP + 3 * (numV + g * (D * D) + (i * D + h)) + 3 ≤ lim := by
  have h1 : i * D + h < D * D := by
    have := Nat.mul_le_mul_right D hi; rw [Nat.succ_mul] at this; omega
  have h2 : g * (D * D) + D * D ≤ numG * (D * D) := by
    have := Nat.mul_le_mul_right (D * D) hg; rwa [Nat.succ_mul] at this
  omega

private structure rpSiteMem (wm : ℕ → ℕ) (D sRow dsP ssP gIdx vEqV supB : ℕ)
    (uRel wRel : Fin D → ℕ) (idxS idxD : Fin D → Fin D) (fS fD : Fin D → ℕ)
    (ssE sdE : Fin 4 → ℕ) : Prop where
  hdr : wm sRow = gIdx ∧ wm (sRow + 1) = vEqV ∧ wm (sRow + 2) = 2 * D ∧
    wm (sRow + 3) = dsP ∧ wm (sRow + 4) = 8 ∧ wm (sRow + 5) = ssP ∧
    wm (sRow + 6) = (∑ k, fS k) + (∑ k, fD k)
  ds0 : ∀ k : Fin D, wm (dsP + 3 * k.val) = finPrefixTake fS k.val ∧
    wm (dsP + 3 * k.val + 1) = uRel (idxS k) ∧ wm (dsP + 3 * k.val + 2) = fS k
  ds1 : ∀ k : Fin D, wm (dsP + 3 * D + 3 * k.val) = (∑ j, fS j) + finPrefixTake fD k.val ∧
    wm (dsP + 3 * D + 3 * k.val + 1) = wRel (idxD k) ∧ wm (dsP + 3 * D + 3 * k.val + 2) = fD k
  ss0 : ∀ k : Fin 4, wm (ssP + 3 * k.val) = ssE k ∧
    wm (ssP + 3 * k.val + 1) = supB + ssE k ∧ wm (ssP + 3 * k.val + 2) = 0
  ss1 : ∀ k : Fin 4, wm (ssP + 12 + 3 * k.val) = sdE k ∧
    wm (ssP + 12 + 3 * k.val + 1) = supB + sdE k ∧ wm (ssP + 12 + 3 * k.val + 2) = 1

private lemma rpSiteMem.frame {wm wm' : ℕ → ℕ} {D sRow dsP ssP gIdx vEqV supB : ℕ}
    {uRel wRel : Fin D → ℕ} {idxS idxD : Fin D → Fin D} {fS fD : Fin D → ℕ}
    {ssE sdE : Fin 4 → ℕ}
    (h : rpSiteMem wm D sRow dsP ssP gIdx vEqV supB uRel wRel idxS idxD fS fD ssE sdE)
    (hr : ∀ x, sRow ≤ x → x < sRow + 7 → wm' x = wm x)
    (hd : ∀ x, dsP ≤ x → x < dsP + 6 * D → wm' x = wm x)
    (hs : ∀ x, ssP ≤ x → x < ssP + 24 → wm' x = wm x) :
    rpSiteMem wm' D sRow dsP ssP gIdx vEqV supB uRel wRel idxS idxD fS fD ssE sdE := by
  refine ⟨⟨(hr _ (by omega) (by omega)).trans h.hdr.1,
    (hr _ (by omega) (by omega)).trans h.hdr.2.1,
    (hr _ (by omega) (by omega)).trans h.hdr.2.2.1,
    (hr _ (by omega) (by omega)).trans h.hdr.2.2.2.1,
    (hr _ (by omega) (by omega)).trans h.hdr.2.2.2.2.1,
    (hr _ (by omega) (by omega)).trans h.hdr.2.2.2.2.2.1,
    (hr _ (by omega) (by omega)).trans h.hdr.2.2.2.2.2.2⟩,
    fun k => by have := k.isLt; exact ⟨(hd _ (by omega) (by omega)).trans (h.ds0 k).1,
      (hd _ (by omega) (by omega)).trans (h.ds0 k).2.1,
      (hd _ (by omega) (by omega)).trans (h.ds0 k).2.2⟩,
    fun k => by have := k.isLt; exact ⟨(hd _ (by omega) (by omega)).trans (h.ds1 k).1,
      (hd _ (by omega) (by omega)).trans (h.ds1 k).2.1,
      (hd _ (by omega) (by omega)).trans (h.ds1 k).2.2⟩,
    fun k => by have := k.isLt; exact ⟨(hs _ (by omega) (by omega)).trans (h.ss0 k).1,
      (hs _ (by omega) (by omega)).trans (h.ss0 k).2.1,
      (hs _ (by omega) (by omega)).trans (h.ss0 k).2.2⟩,
    fun k => by have := k.isLt; exact ⟨(hs _ (by omega) (by omega)).trans (h.ss1 k).1,
      (hs _ (by omega) (by omega)).trans (h.ss1 k).2.1,
      (hs _ (by omega) (by omega)).trans (h.ss1 k).2.2⟩⟩

private structure rpVertMem (wm : ℕ → ℕ) (D row vb wIdx inExt g0 supB0 vEqV : ℕ)
    (soE siE ssE sdE : Fin 4 → ℕ) (idxS idxD : Fin D → Fin D)
    (uF uT wF wT : Fin D → ℕ) : Prop where
  hdr :
    let omP := vb + 18; let imP := omP + (4 * D + 2); let srP := imP + (4 * D + 2)
    wm row = 9 ∧ wm (row + 1) = vb ∧ wm (row + 2) = 9 ∧ wm (row + 3) = vb + 9 ∧
    wm (row + 4) = (∑ k, uF k) + (∑ k, uT k) + (∑ k, wF k) + (∑ k, wT k) ∧
    wm (row + 5) = 2 ∧ wm (row + 6) = srP ∧ wm (row + 7) = omP ∧ wm (row + 8) = imP
  outS : wm vb = wIdx ∧ ∀ r : Fin 4,
    wm (vb + 1 + r.val) = supB0 + soE r ∧ wm (vb + 5 + r.val) = supB0 + 4 * D + soE r
  inS : wm (vb + 9) = inExt ∧ ∀ r : Fin 4,
    wm (vb + 10 + r.val) = supB0 + siE r ∧ wm (vb + 14 + r.val) = supB0 + 4 * D + siE r
  outM :
    let omP := vb + 18
    wm omP = 0 ∧ wm (omP + 1) = wIdx ∧
    (∀ k : Fin D, wm (omP + (2 * D + 2) + 2 * k.val) = 1 ∧
      wm (omP + (2 * D + 2) + 2 * k.val + 1) = finPrefixTake uF k.val) ∧
    (∀ k : Fin D, wm (omP + 2 + 2 * k.val) = 1 ∧
      wm (omP + 2 + 2 * k.val + 1) = (∑ j, uF j) + finPrefixTake uT k.val)
  inM :
    let imP := vb + 18 + (4 * D + 2); let uW := (∑ j, uF j) + (∑ j, uT j)
    wm imP = 0 ∧ wm (imP + 1) = inExt ∧
    (∀ k : Fin D, wm (imP + (2 * D + 2) + 2 * k.val) = 1 ∧
      wm (imP + (2 * D + 2) + 2 * k.val + 1) = uW + finPrefixTake wF k.val) ∧
    (∀ k : Fin D, wm (imP + 2 + 2 * k.val) = 1 ∧
      wm (imP + 2 + 2 * k.val + 1) = uW + (∑ j, wF j) + finPrefixTake wT k.val)
  site0 :
    let srP := vb + 18 + (4 * D + 2) + (4 * D + 2)
    let ds0 := srP + 14; let ss0 := ds0 + 6 * D + 6 * D
    let uW := (∑ j, uF j) + (∑ j, uT j)
    rpSiteMem wm D srP ds0 ss0 g0 vEqV supB0
      (fun h => finPrefixTake uF h.val) (fun i => uW + finPrefixTake wF i.val)
      idxS idxD (fun k => uF (idxS k)) (fun k => wF (idxD k)) ssE sdE
  site1 :
    let srP := vb + 18 + (4 * D + 2) + (4 * D + 2)
    let ds1 := srP + 14 + 6 * D; let ss1 := ds1 + 6 * D + 24
    let uW := (∑ j, uF j) + (∑ j, uT j)
    rpSiteMem wm D (srP + 7) ds1 ss1 (g0 + 1) vEqV (supB0 + 4 * D)
      (fun h => (∑ j, uF j) + finPrefixTake uT h.val)
      (fun i => uW + (∑ j, wF j) + finPrefixTake wT i.val)
      idxS idxD (fun k => uT (idxS k)) (fun k => wT (idxD k)) ssE sdE

private lemma rpVertMem.frame {wm wm' : ℕ → ℕ} {D row vb wIdx inExt g0 supB0 vEqV : ℕ}
    {soE siE ssE sdE : Fin 4 → ℕ} {idxS idxD : Fin D → Fin D} {uF uT wF wT : Fin D → ℕ}
    (h : rpVertMem wm D row vb wIdx inExt g0 supB0 vEqV soE siE ssE sdE idxS idxD uF uT wF wT)
    (hr : ∀ x, row ≤ x → x < row + 9 → wm' x = wm x)
    (hb : ∀ x, vb ≤ x → x < vb + (84 + D * 20) → wm' x = wm x) :
    rpVertMem wm' D row vb wIdx inExt g0 supB0 vEqV soE siE ssE sdE idxS idxD uF uT wF wT := by
  rcases h with ⟨hh, hoS, hiS, hoM, hiM, hs0, hs1⟩
  refine ⟨⟨(hr _ (by omega) (by omega)).trans hh.1,
    (hr _ (by omega) (by omega)).trans hh.2.1,
    (hr _ (by omega) (by omega)).trans hh.2.2.1,
    (hr _ (by omega) (by omega)).trans hh.2.2.2.1,
    (hr _ (by omega) (by omega)).trans hh.2.2.2.2.1,
    (hr _ (by omega) (by omega)).trans hh.2.2.2.2.2.1,
    (hr _ (by omega) (by omega)).trans hh.2.2.2.2.2.2.1,
    (hr _ (by omega) (by omega)).trans hh.2.2.2.2.2.2.2.1,
    (hr _ (by omega) (by omega)).trans hh.2.2.2.2.2.2.2.2⟩,
    ⟨(hb _ (by omega) (by omega)).trans hoS.1, fun r => by
      have := r.isLt
      exact ⟨(hb _ (by omega) (by omega)).trans (hoS.2 r).1,
        (hb _ (by omega) (by omega)).trans (hoS.2 r).2⟩⟩,
    ⟨(hb _ (by omega) (by omega)).trans hiS.1, fun r => by
      have := r.isLt
      exact ⟨(hb _ (by omega) (by omega)).trans (hiS.2 r).1,
        (hb _ (by omega) (by omega)).trans (hiS.2 r).2⟩⟩,
    ⟨(hb _ (by omega) (by omega)).trans hoM.1, (hb _ (by omega) (by omega)).trans hoM.2.1,
      fun k => by have := k.isLt; exact ⟨(hb _ (by omega) (by omega)).trans (hoM.2.2.1 k).1,
        (hb _ (by omega) (by omega)).trans (hoM.2.2.1 k).2⟩,
      fun k => by have := k.isLt; exact ⟨(hb _ (by omega) (by omega)).trans (hoM.2.2.2 k).1,
        (hb _ (by omega) (by omega)).trans (hoM.2.2.2 k).2⟩⟩,
    ⟨(hb _ (by omega) (by omega)).trans hiM.1, (hb _ (by omega) (by omega)).trans hiM.2.1,
      fun k => by have := k.isLt; exact ⟨(hb _ (by omega) (by omega)).trans (hiM.2.2.1 k).1,
        (hb _ (by omega) (by omega)).trans (hiM.2.2.1 k).2⟩,
      fun k => by have := k.isLt; exact ⟨(hb _ (by omega) (by omega)).trans (hiM.2.2.2 k).1,
        (hb _ (by omega) (by omega)).trans (hiM.2.2.2 k).2⟩⟩,
    hs0.frame (fun x a b => hb x (by omega) (by omega))
      (fun x a b => hb x (by omega) (by omega)) (fun x a b => hb x (by omega) (by omega)),
    hs1.frame (fun x a b => hb x (by omega) (by omega))
      (fun x a b => hb x (by omega) (by omega)) (fun x a b => hb x (by omega) (by omega))⟩

private lemma rp_fillSiteDem_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w)
    {D numV numG gIdx iv dsP uMapP wMapP dsTP ddTP aTblP : ℕ}
    (idxS idxD : Fin D → Fin D) (uRel wRel fS fD : Fin D → ℕ)
    (h87 : wm 87 = gIdx) (h88 : wm 88 = dsP) (h90 : wm 90 = uMapP) (h91 : wm 91 = wMapP)
    (h220 : wm 220 = dsTP) (h221 : wm 221 = ddTP) (h226 : wm 226 = numV)
    (h229 : wm 229 = aTblP) (h238 : wm 238 = iv)
    (hg : gIdx < numG) (hiv : iv < D)
    (hDh : D < 2 ^ (w - 1)) (hDDh : D * D < 2 ^ (w - 1))
    (hDS : 300 ≤ dsTP ∧ dsTP + D * D ≤ dsP) (hDD : 300 ≤ ddTP ∧ ddTP + D * D ≤ dsP)
    (hUM : 300 ≤ uMapP ∧ uMapP + 2 * D ≤ dsP) (hWM : 300 ≤ wMapP ∧ wMapP + 2 * D ≤ dsP)
    (hAT : 300 ≤ aTblP ∧ aTblP + 3 * (numV + numG * (D * D)) ≤ dsP)
    (hDsW : dsP + 6 * D < 2 ^ w)
    (hIS : ∀ k : Fin D, wm (dsTP + iv * D + k.val) = (idxS k).val)
    (hID : ∀ k : Fin D, wm (ddTP + iv * D + k.val) = (idxD k).val)
    (hUR : ∀ h : Fin D, wm (uMapP + 2 * h.val + 1) = uRel h)
    (hWR : ∀ i : Fin D, wm (wMapP + 2 * i.val + 1) = wRel i)
    (hfS : ∀ k : Fin D, rpArcWd wm aTblP numV D gIdx iv (idxS k).val = fS k)
    (hfD : ∀ k : Fin D, rpArcWd wm aTblP numV D gIdx (idxD k).val iv = fD k)
    (hSum : (∑ k, fS k) + (∑ k, fD k) < 2 ^ w) :
    rpRun w R A u Dc (restPlanFillSiteDem D) (15 + 24 * D) wm
      (fun wm' =>
        wm' 93 = (∑ k, fS k) + (∑ k, fD k) ∧
        (∀ k : Fin D, wm' (dsP + 3 * k.val) = finPrefixTake fS k.val ∧
          wm' (dsP + 3 * k.val + 1) = uRel (idxS k) ∧ wm' (dsP + 3 * k.val + 2) = fS k) ∧
        (∀ k : Fin D, wm' (dsP + 3 * D + 3 * k.val) = (∑ j, fS j) + finPrefixTake fD k.val ∧
          wm' (dsP + 3 * D + 3 * k.val + 1) = wRel (idxD k) ∧
          wm' (dsP + 3 * D + 3 * k.val + 2) = fD k) ∧
        (∀ x, 32 ≤ x → ¬ ((80 ≤ x ∧ x ≤ 86) ∨ (93 ≤ x ∧ x ≤ 99)) →
          (x < dsP ∨ dsP + 6 * D ≤ x) → wm' x = wm x)) := by
  have h512 := rp_512 hw; have hh := rp_half_eq hw
  have h1h : 1 < 2 ^ (w - 1) := by omega
  have hivD : iv * D + D ≤ D * D := by
    have := Nat.mul_le_mul_right D hiv; rwa [Nat.succ_mul] at this
  have hgDD : gIdx * (D * D) + D * D ≤ numG * (D * D) := by
    have := Nat.mul_le_mul_right (D * D) hg; rwa [Nat.succ_mul] at this
  dsimp only [restPlanFillSiteDem, mSeqList]
  refine rp_seq hw hwm (k1 := 1) (k2 := 14 + 24 * D) (by omega)
    (rp_a_c hw hwm 93 0 (by omega)) fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine rp_seq hw hw1 (k1 := 1) (k2 := 13 + 24 * D) (by omega)
    (rp_a_v hw hw1 82 88 (by decide) ((f1 88 (by decide) (by decide)).trans h88))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine rp_seq hw hw2 (k1 := 1) (k2 := 12 + 24 * D) (by omega)
    (rp_a_add_mul_c hw hw2 83 220 238 D (by decide) (by decide)
      (show w2 220 = dsTP by simp [f2, f1, h220])
      (show w2 238 = iv by simp [f2, f1, h238]) hDh (by omega)) fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine rp_seq hw hw3 (k1 := 1) (k2 := 11 + 24 * D) (by omega)
    (rp_a_v hw hw3 84 90 (by decide) (show w3 90 = uMapP by simp [f3, f2, f1, h90]))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine rp_seq hw hw4 (k1 := 1) (k2 := 10 + 24 * D) (by omega)
    (rp_a_add_mul_c hw hw4 94 226 87 (D * D) (by decide) (by decide)
      (show w4 226 = numV by simp [f4, f3, f2, f1, h226])
      (show w4 87 = gIdx by simp [f4, f3, f2, f1, h87]) hDDh (by omega)) fun w5 hw5 ⟨v5, f5⟩ => ?_
  refine rp_seq hw hw5 (k1 := 1) (k2 := 9 + 24 * D) (by omega)
    (rp_a_add_mul_c hw hw5 85 94 238 D (by decide) (by decide) v5
      (show w5 238 = iv by simp [f5, f4, f3, f2, f1, h238]) hDh (by omega))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  refine rp_seq hw hw6 (k1 := 1) (k2 := 8 + 24 * D) (by omega)
    (rp_a_c hw hw6 86 1 (by omega)) fun w7 hw7 ⟨v7, f7⟩ => ?_
  have hfr7 : ∀ x, 32 ≤ x → ¬ ((82 ≤ x ∧ x ≤ 86) ∨ x = 93 ∨ x = 94) → w7 x = wm x :=
    fun x hx hs => by
      rw [f7 x hx (by omega), f6 x hx (by omega), f5 x hx (by omega), f4 x hx (by omega),
        f3 x hx (by omega), f2 x hx (by omega), f1 x hx (by omega)]
  refine rp_seq hw hw7 (k1 := 1 + D * 12) (k2 := 7 + 12 * D) (by omega)
    (rp_fillDemSlices_run hw hw7 idxS fS
      (show w7 82 = dsP by simp [f7, f6, f5, f4, f3, v2])
      (show w7 83 = dsTP + iv * D by simp [f7, f6, f5, f4, v3])
      (show w7 84 = uMapP by simp [f7, f6, f5, v4])
      ((f7 85 (by decide) (by decide)).trans v6) v7
      (show w7 93 = 0 by simp [f7, f6, f5, f4, f3, f2, v1])
      ((hfr7 229 (by decide) (by omega)).trans h229) (by omega) h1h
      (by omega) (by omega) hUM.1 hUM.2 hAT.1 (by omega)
      (fun k => (hfr7 _ (by omega) (by omega)).trans (hIS k))
      (fun h hlt => by
        have := rp_arc_le hg hiv hlt hAT.2; rw [Nat.mul_one]; omega)
      (fun k => by
        rw [hfr7 _ (by omega) (by omega), Nat.mul_one,
          show numV + gIdx * (D * D) + iv * D + (idxS k).val =
            numV + gIdx * (D * D) + (iv * D + (idxS k).val) by omega]; exact hfS k)
      (by omega)) fun w8 hw8 ⟨ha8, hA8, f8⟩ => ?_
  rw [Nat.zero_add] at ha8
  have hfr8 : ∀ x, 32 ≤ x → ¬ ((80 ≤ x ∧ x ≤ 86) ∨ (93 ≤ x ∧ x ≤ 99)) →
      (x < dsP ∨ dsP + 3 * D ≤ x) → w8 x = wm x := fun x hx hs hrg =>
    (f8 x hx (by omega) hrg).trans (hfr7 x hx (by omega))
  refine rp_seq hw hw8 (k1 := 1) (k2 := 6 + 12 * D) (by omega)
    (rp_a_add_c hw hw8 82 88 (3 * D) (by decide)
      ((hfr8 88 (by decide) (by omega) (Or.inl (by omega))).trans h88) (by omega))
    fun w9 hw9 ⟨v9, f9⟩ => ?_
  refine rp_seq hw hw9 (k1 := 1) (k2 := 5 + 12 * D) (by omega)
    (rp_a_add_mul_c hw hw9 83 221 238 D (by decide) (by decide)
      ((f9 221 (by decide) (by decide)).trans
        ((hfr8 221 (by decide) (by omega) (Or.inl (by omega))).trans h221))
      ((f9 238 (by decide) (by decide)).trans
        ((hfr8 238 (by decide) (by omega) (Or.inl (by omega))).trans h238))
      hDh (by omega)) fun w10 hw10 ⟨v10, f10⟩ => ?_
  refine rp_seq hw hw10 (k1 := 1) (k2 := 4 + 12 * D) (by omega)
    (rp_a_v hw hw10 84 91 (by decide)
      (show w10 91 = wMapP by
        rw [f10 91 (by decide) (by decide), f9 91 (by decide) (by decide)]
        exact (hfr8 91 (by decide) (by omega) (Or.inl (by omega))).trans h91))
    fun w11 hw11 ⟨v11, f11⟩ => ?_
  refine rp_seq hw hw11 (k1 := 1) (k2 := 3 + 12 * D) (by omega)
    (rp_a_add_mul_c hw hw11 94 226 87 (D * D) (by decide) (by decide)
      (show w11 226 = numV by
        rw [f11 226 (by decide) (by decide), f10 226 (by decide) (by decide),
          f9 226 (by decide) (by decide)]
        exact (hfr8 226 (by decide) (by omega) (Or.inl (by omega))).trans h226)
      (show w11 87 = gIdx by
        rw [f11 87 (by decide) (by decide), f10 87 (by decide) (by decide),
          f9 87 (by decide) (by decide)]
        exact (hfr8 87 (by decide) (by omega) (Or.inl (by omega))).trans h87)
      hDDh (by omega)) fun w12 hw12 ⟨v12, f12⟩ => ?_
  refine rp_seq hw hw12 (k1 := 1) (k2 := 2 + 12 * D) (by omega)
    (rp_a_add_v hw hw12 85 94 238 (by decide) (by decide) v12
      (show w12 238 = iv by
        rw [f12 238 (by decide) (by decide), f11 238 (by decide) (by decide),
          f10 238 (by decide) (by decide), f9 238 (by decide) (by decide)]
        exact (hfr8 238 (by decide) (by omega) (Or.inl (by omega))).trans h238)
      (by omega)) fun w13 hw13 ⟨v13, f13⟩ => ?_
  refine rp_seq hw hw13 (k1 := 1) (k2 := 1 + 12 * D) (by omega)
    (rp_a_c hw hw13 86 D (by omega)) fun w14 hw14 ⟨v14, f14⟩ => ?_
  have hfr14 : ∀ x, 32 ≤ x → ¬ ((82 ≤ x ∧ x ≤ 86) ∨ x = 94) → w14 x = w8 x :=
    fun x hx hs => by
      rw [f14 x hx (by omega), f13 x hx (by omega), f12 x hx (by omega),
        f11 x hx (by omega), f10 x hx (by omega), f9 x hx (by omega)]
  refine rp_mono (rp_fillDemSlices_run hw hw14 idxD fD
    (show w14 82 = dsP + 3 * D by simp [f14, f13, f12, f11, f10, v9])
    (show w14 83 = ddTP + iv * D by simp [f14, f13, f12, f11, v10])
    (show w14 84 = wMapP by simp [f14, f13, f12, v11])
    ((f14 85 (by decide) (by decide)).trans v13) v14
    ((hfr14 93 (by decide) (by omega)).trans ha8)
    ((hfr14 229 (by decide) (by omega)).trans
      ((hfr8 229 (by decide) (by omega) (Or.inl (by omega))).trans h229))
    (by omega) hDh (by omega) (by omega) hWM.1 (by omega) hAT.1 (by omega)
    (fun k => by
      have := k.isLt
      rw [hfr14 _ (by omega) (by omega), hfr8 _ (by omega) (by omega) (Or.inl (by omega))]
      exact hID k)
    (fun i ilt => by
      have := rp_arc_le hg ilt hiv hAT.2
      rw [show numV + gIdx * (D * D) + iv + i * D =
        numV + gIdx * (D * D) + (i * D + iv) by omega]; omega)
    (fun k => by
      have hle := rp_arc_le hg (idxD k).isLt hiv hAT.2
      rw [show numV + gIdx * (D * D) + iv + (idxD k).val * D =
        numV + gIdx * (D * D) + ((idxD k).val * D + iv) by omega,
        hfr14 _ (by omega) (by omega), hfr8 _ (by omega) (by omega) (Or.inl (by omega))]
      exact hfD k)
    hSum) (by omega) ?_
  intro w15 _ ⟨ha15, hA15, f15⟩
  refine ⟨ha15, fun k => ?_, fun k => ?_, fun x hx hs hrg => ?_⟩
  · have hk := k.isLt
    have hfr : ∀ d < 3, w15 (dsP + 3 * k.val + d) = w8 (dsP + 3 * k.val + d) := fun d hd =>
      (f15 _ (by omega) (by omega) (Or.inl (by omega))).trans (hfr14 _ (by omega) (by omega))
    obtain ⟨a, b, c⟩ := hA8 k
    exact ⟨(hfr 0 (by decide)).trans (by simpa using a),
      (hfr 1 (by decide)).trans (b.trans ((hfr7 _ (by omega) (by omega)).trans (hUR (idxS k)))),
      (hfr 2 (by decide)).trans c⟩
  · obtain ⟨a, b, c⟩ := hA15 k
    have hi := (idxD k).isLt
    exact ⟨a, b.trans ((hfr14 _ (by omega) (by omega)).trans
      ((hfr8 _ (by omega) (by omega) (Or.inl (by omega))).trans (hWR (idxD k)))), c⟩
  · exact (f15 x hx (by omega) (by omega)).trans
      ((hfr14 x hx (by omega)).trans (hfr8 x hx hs (by omega)))

private lemma rp_fillSiteSup_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w)
    {D sOff gIdx iv dsP ssP srP supB b2 vEqP ssTP sdTP : ℕ}
    (ssE sdE : Fin 4 → ℕ) (vEqV : ℕ)
    (h87 : wm 87 = gIdx) (h88 : wm 88 = dsP) (h89 : wm 89 = ssP)
    (h92 : wm 92 = supB) (h93 : wm 93 = b2)
    (h215 : wm 215 = vEqP) (h222 : wm 222 = ssTP) (h223 : wm 223 = sdTP)
    (h238 : wm 238 = iv) (h245 : wm 245 = srP)
    (hiv : iv < D) (h2Dw : 2 * D < 2 ^ w)
    (hVE : 300 ≤ vEqP ∧ vEqP + D ≤ srP)
    (hSS : 300 ≤ ssTP ∧ ssTP + 4 * D ≤ srP) (hSD : 300 ≤ sdTP ∧ sdTP + 4 * D ≤ srP)
    (hSR : srP + sOff + 7 ≤ ssP) (hSsW : ssP + 24 < 2 ^ w)
    (hVEq : wm (vEqP + iv) = vEqV)
    (hSSE : ∀ k : Fin 4, wm (ssTP + iv * 4 + k.val) = ssE k)
    (hSDE : ∀ k : Fin 4, wm (sdTP + iv * 4 + k.val) = sdE k)
    (hSB : ∀ k : Fin 4, supB + ssE k < 2 ^ w ∧ supB + sdE k < 2 ^ w) :
    rpRun w R A u Dc (restPlanFillSiteSup D sOff) 70 wm
      (fun wm' =>
        (wm' (srP + sOff) = gIdx ∧ wm' (srP + sOff + 1) = vEqV ∧
          wm' (srP + sOff + 2) = 2 * D ∧ wm' (srP + sOff + 3) = dsP ∧
          wm' (srP + sOff + 4) = 8 ∧ wm' (srP + sOff + 5) = ssP ∧
          wm' (srP + sOff + 6) = b2) ∧
        (∀ k : Fin 4, wm' (ssP + 3 * k.val) = ssE k ∧
          wm' (ssP + 3 * k.val + 1) = supB + ssE k ∧ wm' (ssP + 3 * k.val + 2) = 0) ∧
        (∀ k : Fin 4, wm' (ssP + 12 + 3 * k.val) = sdE k ∧
          wm' (ssP + 12 + 3 * k.val + 1) = supB + sdE k ∧ wm' (ssP + 12 + 3 * k.val + 2) = 1) ∧
        (∀ x, 32 ≤ x → ¬ ((80 ≤ x ∧ x ≤ 83) ∨ (94 ≤ x ∧ x ≤ 96)) →
          (x < srP + sOff ∨ srP + sOff + 7 ≤ x) →
          (x < ssP ∨ ssP + 24 ≤ x) → wm' x = wm x)) := by
  have h512 := rp_512 hw
  have h4h : 4 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  dsimp only [restPlanFillSiteSup, mSeqList]
  refine rp_seq hw hwm (k1 := 1) (k2 := 69) le_rfl
    (rp_a_v hw hwm 82 89 (by decide) h89) fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine rp_seq hw hw1 (k1 := 1) (k2 := 68) le_rfl
    (rp_a_add_mul_c hw hw1 83 222 238 4 (by decide) (by decide)
      ((f1 222 (by decide) (by decide)).trans h222)
      ((f1 238 (by decide) (by decide)).trans h238) h4h (by omega)) fun w2 hw2 ⟨v2, f2⟩ => ?_
  have hfr2 : ∀ x, 32 ≤ x → x ≠ 82 → x ≠ 83 → w2 x = wm x :=
    fun x hx a b => (f2 x hx b).trans (f1 x hx a)
  refine rp_seq hw hw2 (k1 := 29) (k2 := 39) le_rfl
    (rp_fillSupSegs_run hw hw2 ((f2 82 (by decide) (by decide)).trans v1) v2
      ((hfr2 92 (by decide) (by decide) (by decide)).trans h92) (by omega)
      (by omega) (by omega) (by omega) (fun k hk => by
        rw [hfr2 _ (by omega) (by omega) (by omega), hSSE ⟨k, hk⟩]; exact (hSB ⟨k, hk⟩).1))
    fun w3 hw3 ⟨hA3, f3⟩ => ?_
  have hfr3 : ∀ x, 32 ≤ x → ¬ ((80 ≤ x ∧ x ≤ 83) ∨ (94 ≤ x ∧ x ≤ 96)) →
      (x < ssP ∨ ssP + 12 ≤ x) → w3 x = wm x := fun x hx hs hrg =>
    (f3 x hx (by omega) hrg).trans (hfr2 x hx (by omega) (by omega))
  refine rp_seq hw hw3 (k1 := 1) (k2 := 38) le_rfl
    (rp_a_add_c hw hw3 82 89 12 (by decide)
      ((hfr3 89 (by decide) (by omega) (Or.inl (by omega))).trans h89) (by omega))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine rp_seq hw hw4 (k1 := 1) (k2 := 37) le_rfl
    (rp_a_add_mul_c hw hw4 83 223 238 4 (by decide) (by decide)
      ((f4 223 (by decide) (by decide)).trans
        ((hfr3 223 (by decide) (by omega) (Or.inl (by omega))).trans h223))
      ((f4 238 (by decide) (by decide)).trans
        ((hfr3 238 (by decide) (by omega) (Or.inl (by omega))).trans h238)) h4h (by omega))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have hfr5 : ∀ x, 32 ≤ x → x ≠ 82 → x ≠ 83 → w5 x = w3 x :=
    fun x hx a b => (f5 x hx b).trans (f4 x hx a)
  refine rp_seq hw hw5 (k1 := 29) (k2 := 8) le_rfl
    (rp_fillSupSegs_run hw hw5 ((f5 82 (by decide) (by decide)).trans v4) v5
      ((hfr5 92 (by decide) (by decide) (by decide)).trans
        ((hfr3 92 (by decide) (by omega) (Or.inl (by omega))).trans h92)) (by omega)
      (by omega) (by omega) (by omega) (fun k hk => by
        rw [hfr5 _ (by omega) (by omega) (by omega),
          hfr3 _ (by omega) (by omega) (Or.inl (by omega)), hSDE ⟨k, hk⟩]; exact (hSB ⟨k, hk⟩).2))
    fun w6 hw6 ⟨hA6, f6⟩ => ?_
  have hfr6 : ∀ x, 32 ≤ x → ¬ ((80 ≤ x ∧ x ≤ 83) ∨ (94 ≤ x ∧ x ≤ 96)) →
      (x < ssP ∨ ssP + 24 ≤ x) → w6 x = wm x := fun x hx hs hrg =>
    (f6 x hx (by omega) (by omega)).trans
      ((hfr5 x hx (by omega) (by omega)).trans (hfr3 x hx hs (by omega)))
  refine rp_seq hw hw6 (k1 := 1) (k2 := 7) le_rfl
    (rp_a_load_add_v hw hw6 94 215 238 (by decide) (by decide)
      ((hfr6 215 (by decide) (by omega) (Or.inl (by omega))).trans h215)
      ((hfr6 238 (by decide) (by omega) (Or.inl (by omega))).trans h238)
      (by omega) (by omega)
      ((hfr6 _ (by omega) (by omega) (Or.inl (by omega))).trans hVEq))
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  have hs7 : ∀ s, 32 ≤ s → s < 294 → ¬ ((80 ≤ s ∧ s ≤ 83) ∨ (94 ≤ s ∧ s ≤ 96)) →
      w7 s = wm s := fun s a b c =>
    (f7 s a (by omega)).trans (hfr6 s a c (Or.inl (by omega)))
  refine rp_mono (rp_storeRow_run hw 245 (by decide)
    [.inl 87, .inl 94, .inr (2 * D), .inl 88, .inr 8, .inl 89, .inl 93] sOff srP w7 hw7
    ((hs7 245 (by decide) (by decide) (by omega)).trans h245) (by omega) (by simp; omega) rfl
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact trivial | (dsimp only; omega))) le_rfl ?_
  intro w8 _ ⟨hv8, f8⟩
  have hr : ∀ j (hj : j < 7), w8 (srP + sOff + j) = rpAtomVal w7
      ([.inl 87, .inl 94, .inr (2 * D), .inl 88, .inr 8, .inl 89, .inl 93][j]'(by simpa)) :=
    fun j hj => hv8 j (by simpa)
  refine ⟨⟨(hr 0 (by decide)).trans ((hs7 87 (by decide) (by decide) (by omega)).trans h87),
    (hr 1 (by decide)).trans v7, hr 2 (by decide),
    (hr 3 (by decide)).trans ((hs7 88 (by decide) (by decide) (by omega)).trans h88),
    hr 4 (by decide),
    (hr 5 (by decide)).trans ((hs7 89 (by decide) (by decide) (by omega)).trans h89),
    (hr 6 (by decide)).trans ((hs7 93 (by decide) (by decide) (by omega)).trans h93)⟩,
    fun k => ?_, fun k => ?_, fun x hx hs hrg1 hrg2 => ?_⟩
  · have hk := k.isLt
    have hf : ∀ d < 3, w8 (ssP + 3 * k.val + d) = w3 (ssP + 3 * k.val + d) := fun d hd => by
      rw [f8 _ (by omega) (Or.inr (by simp; omega)), f7 _ (by omega) (by omega),
        f6 _ (by omega) (by omega) (Or.inl (by omega)), hfr5 _ (by omega) (by omega) (by omega)]
    have he := (hfr2 (ssTP + iv * 4 + k.val) (by omega) (by omega) (by omega)).trans (hSSE k)
    obtain ⟨a, b, c⟩ := hA3 k.val hk
    exact ⟨(hf 0 (by decide)).trans (a.trans he),
      (hf 1 (by decide)).trans (b.trans (congrArg _ he)), (hf 2 (by decide)).trans c⟩
  · have hk := k.isLt
    have hf : ∀ d < 3, w8 (ssP + 12 + 3 * k.val + d) = w6 (ssP + 12 + 3 * k.val + d) :=
      fun d hd => by rw [f8 _ (by omega) (Or.inr (by simp; omega)), f7 _ (by omega) (by omega)]
    have he := (hfr5 (sdTP + iv * 4 + k.val) (by omega) (by omega) (by omega)).trans
      ((hfr3 _ (by omega) (by omega) (Or.inl (by omega))).trans (hSDE k))
    obtain ⟨a, b, c⟩ := hA6 k.val hk
    exact ⟨(hf 0 (by decide)).trans (a.trans he),
      (hf 1 (by decide)).trans (b.trans (congrArg _ he)), (hf 2 (by decide)).trans c⟩
  · exact (f8 x hx (by simp; omega)).trans ((f7 x hx (by omega)).trans (hfr6 x hx hs hrg2))

private lemma rp_callSite_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w)
    {D sOff sG sDs sSs mapOff sSupB numV numG gIdx iv omP imP srP dsP ssP supB
      vEqP dsTP ddTP ssTP sdTP aTblP vEqV : ℕ}
    (idxS idxD : Fin D → Fin D) (uRel wRel fS fD : Fin D → ℕ) (ssE sdE : Fin 4 → ℕ)
    (hsG : 200 ≤ sG ∧ sG < 294) (hsDs : 200 ≤ sDs ∧ sDs < 294)
    (hsSs : 200 ≤ sSs ∧ sSs < 294) (hsSB : 200 ≤ sSupB ∧ sSupB < 294)
    (hvG : wm sG = gIdx) (hvDs : wm sDs = dsP) (hvSs : wm sSs = ssP) (hvSB : wm sSupB = supB)
    (h215 : wm 215 = vEqP) (h220 : wm 220 = dsTP) (h221 : wm 221 = ddTP)
    (h222 : wm 222 = ssTP) (h223 : wm 223 = sdTP) (h226 : wm 226 = numV)
    (h229 : wm 229 = aTblP) (h238 : wm 238 = iv) (h243 : wm 243 = omP)
    (h244 : wm 244 = imP) (h245 : wm 245 = srP)
    (hg : gIdx < numG) (hiv : iv < D)
    (hDh : D < 2 ^ (w - 1)) (hDDh : D * D < 2 ^ (w - 1))
    (hVE : 300 ≤ vEqP ∧ vEqP + D ≤ srP)
    (hDS : 300 ≤ dsTP ∧ dsTP + D * D ≤ srP) (hDD : 300 ≤ ddTP ∧ ddTP + D * D ≤ srP)
    (hSS : 300 ≤ ssTP ∧ ssTP + 4 * D ≤ srP) (hSD : 300 ≤ sdTP ∧ sdTP + 4 * D ≤ srP)
    (hAT : 300 ≤ aTblP ∧ aTblP + 3 * (numV + numG * (D * D)) ≤ srP)
    (hOM : 300 ≤ omP ∧ omP + mapOff + 2 * D ≤ srP)
    (hIM : 300 ≤ imP ∧ imP + mapOff + 2 * D ≤ srP)
    (hSR : srP + sOff + 7 ≤ dsP) (hDsSs : dsP + 6 * D ≤ ssP) (hSsW : ssP + 24 < 2 ^ w)
    (hVEq : wm (vEqP + iv) = vEqV)
    (hIS : ∀ k : Fin D, wm (dsTP + iv * D + k.val) = (idxS k).val)
    (hID : ∀ k : Fin D, wm (ddTP + iv * D + k.val) = (idxD k).val)
    (hSSE : ∀ k : Fin 4, wm (ssTP + iv * 4 + k.val) = ssE k)
    (hSDE : ∀ k : Fin 4, wm (sdTP + iv * 4 + k.val) = sdE k)
    (hUR : ∀ h : Fin D, wm (omP + mapOff + 2 * h.val + 1) = uRel h)
    (hWR : ∀ i : Fin D, wm (imP + mapOff + 2 * i.val + 1) = wRel i)
    (hfS : ∀ k : Fin D, rpArcWd wm aTblP numV D gIdx iv (idxS k).val = fS k)
    (hfD : ∀ k : Fin D, rpArcWd wm aTblP numV D gIdx (idxD k).val iv = fD k)
    (hSum : (∑ k, fS k) + (∑ k, fD k) < 2 ^ w)
    (hSB : ∀ k : Fin 4, supB + ssE k < 2 ^ w ∧ supB + sdE k < 2 ^ w) :
    rpRun w R A u Dc (restPlanCallSite D sOff sG sDs sSs mapOff sSupB) (91 + 24 * D) wm
      (fun wm' =>
        rpSiteMem wm' D (srP + sOff) dsP ssP gIdx vEqV supB uRel wRel idxS idxD fS fD ssE sdE ∧
        (∀ x, 32 ≤ x → ¬ (80 ≤ x ∧ x ≤ 99) →
          (x < srP + sOff ∨ srP + sOff + 7 ≤ x) →
          (x < dsP ∨ dsP + 6 * D ≤ x) →
          (x < ssP ∨ ssP + 24 ≤ x) → wm' x = wm x)) := by
  dsimp only [restPlanCallSite, mSeqList]
  refine rp_seq hw hwm (k1 := 1) (k2 := 90 + 24 * D) (by omega)
    (rp_a_v hw hwm 87 sG ⟨by omega, hsG.2⟩ hvG) fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine rp_seq hw hw1 (k1 := 1) (k2 := 89 + 24 * D) (by omega)
    (rp_a_v hw hw1 88 sDs ⟨by omega, hsDs.2⟩ ((f1 _ (by omega) (by omega)).trans hvDs))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine rp_seq hw hw2 (k1 := 1) (k2 := 88 + 24 * D) (by omega)
    (rp_a_v hw hw2 89 sSs ⟨by omega, hsSs.2⟩
      ((f2 _ (by omega) (by omega)).trans ((f1 _ (by omega) (by omega)).trans hvSs)))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine rp_seq hw hw3 (k1 := 1) (k2 := 87 + 24 * D) (by omega)
    (rp_a_add_c hw hw3 90 243 mapOff (by decide)
      (show w3 243 = omP by simp [f3, f2, f1, h243]) (by omega)) fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine rp_seq hw hw4 (k1 := 1) (k2 := 86 + 24 * D) (by omega)
    (rp_a_add_c hw hw4 91 244 mapOff (by decide)
      (show w4 244 = imP by simp [f4, f3, f2, f1, h244]) (by omega)) fun w5 hw5 ⟨v5, f5⟩ => ?_
  refine rp_seq hw hw5 (k1 := 1) (k2 := 85 + 24 * D) (by omega)
    (rp_a_v hw hw5 92 sSupB ⟨by omega, hsSB.2⟩
      (show w5 sSupB = supB by
        rw [f5 _ (by omega) (by omega), f4 _ (by omega) (by omega), f3 _ (by omega) (by omega),
          f2 _ (by omega) (by omega), f1 _ (by omega) (by omega), hvSB]))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  have hfr6 : ∀ x, 32 ≤ x → ¬ (87 ≤ x ∧ x ≤ 92) → w6 x = wm x := fun x hx hs => by
    rw [f6 x hx (by omega), f5 x hx (by omega), f4 x hx (by omega), f3 x hx (by omega),
      f2 x hx (by omega), f1 x hx (by omega)]
  have h87 : w6 87 = gIdx := by simp [f6, f5, f4, f3, f2, v1]
  have h88 : w6 88 = dsP := by simp [f6, f5, f4, f3, v2]
  have h89 : w6 89 = ssP := by simp [f6, f5, f4, v3]
  refine rp_seq hw hw6 (k1 := 15 + 24 * D) (k2 := 70) (by omega)
    (rp_fillSiteDem_run hw hw6 idxS idxD uRel wRel fS fD h87 h88
      (show w6 90 = omP + mapOff by simp [f6, f5, v4])
      ((f6 91 (by decide) (by decide)).trans v5)
      ((hfr6 220 (by decide) (by omega)).trans h220)
      ((hfr6 221 (by decide) (by omega)).trans h221)
      ((hfr6 226 (by decide) (by omega)).trans h226)
      ((hfr6 229 (by decide) (by omega)).trans h229)
      ((hfr6 238 (by decide) (by omega)).trans h238)
      hg hiv hDh hDDh ⟨hDS.1, by omega⟩ ⟨hDD.1, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨hAT.1, by omega⟩ (by omega)
      (fun k => (hfr6 _ (by omega) (by omega)).trans (hIS k))
      (fun k => (hfr6 _ (by omega) (by omega)).trans (hID k))
      (fun h => (hfr6 _ (by omega) (by omega)).trans (hUR h))
      (fun i => (hfr6 _ (by omega) (by omega)).trans (hWR i))
      (fun k => (hfr6 _ (by omega) (by omega)).trans (hfS k))
      (fun k => (hfr6 _ (by omega) (by omega)).trans (hfD k)) hSum)
    fun w7 hw7 ⟨ha7, hd0, hd1, f7⟩ => ?_
  have hfr7 : ∀ x, 32 ≤ x → ¬ (80 ≤ x ∧ x ≤ 99) → x < dsP → w7 x = wm x :=
    fun x hx hs hlt => (f7 x hx (by omega) (Or.inl hlt)).trans (hfr6 x hx (by omega))
  refine rp_mono (rp_fillSiteSup_run hw hw7 ssE sdE vEqV
    ((f7 87 (by decide) (by omega) (Or.inl (by omega))).trans h87)
    ((f7 88 (by decide) (by omega) (Or.inl (by omega))).trans h88)
    ((f7 89 (by decide) (by omega) (Or.inl (by omega))).trans h89)
    ((f7 92 (by decide) (by omega) (Or.inl (by omega))).trans v6) ha7
    ((hfr7 215 (by decide) (by omega) (by omega)).trans h215)
    ((hfr7 222 (by decide) (by omega) (by omega)).trans h222)
    ((hfr7 223 (by decide) (by omega) (by omega)).trans h223)
    ((hfr7 238 (by decide) (by omega) (by omega)).trans h238)
    ((hfr7 245 (by decide) (by omega) (by omega)).trans h245)
    hiv (by omega) hVE hSS hSD (by omega) hSsW
    ((hfr7 _ (by omega) (by omega) (by omega)).trans hVEq)
    (fun k => by have := k.isLt; exact (hfr7 _ (by omega) (by omega) (by omega)).trans (hSSE k))
    (fun k => by have := k.isLt; exact (hfr7 _ (by omega) (by omega) (by omega)).trans (hSDE k))
    hSB) le_rfl ?_
  intro w8 _ ⟨hh8, hs0, hs1, f8⟩
  have hfd : ∀ x, dsP ≤ x → x < dsP + 6 * D → w8 x = w7 x := fun x a b =>
    f8 x (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
  refine ⟨⟨hh8,
    fun k => by have := k.isLt; exact ⟨(hfd _ (by omega) (by omega)).trans (hd0 k).1,
      (hfd _ (by omega) (by omega)).trans (hd0 k).2.1,
      (hfd _ (by omega) (by omega)).trans (hd0 k).2.2⟩,
    fun k => by have := k.isLt; exact ⟨(hfd _ (by omega) (by omega)).trans (hd1 k).1,
      (hfd _ (by omega) (by omega)).trans (hd1 k).2.1,
      (hfd _ (by omega) (by omega)).trans (hd1 k).2.2⟩,
    hs0, hs1⟩, fun x hx hs r1 r2 r3 =>
      (f8 x hx (by omega) r1 r3).trans ((f7 x hx (by omega) r2).trans (hfr6 x hx (by omega)))⟩

private lemma rp_callDemMap_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w)
    {D sMap off sG mapP gIdx iv numV numG aTblP acc0 : ℕ} (isCol : Bool) (f : Fin D → ℕ)
    (hsM : 200 ≤ sMap ∧ sMap < 294) (hsG : 200 ≤ sG ∧ sG < 294)
    (hvM : wm sMap = mapP) (hvG : wm sG = gIdx)
    (h93 : wm 93 = acc0) (h226 : wm 226 = numV) (h229 : wm 229 = aTblP) (h238 : wm 238 = iv)
    (hg : gIdx < numG) (hiv : iv < D)
    (hDh : D < 2 ^ (w - 1)) (hDDh : D * D < 2 ^ (w - 1))
    (hAT : 300 ≤ aTblP ∧ aTblP + 3 * (numV + numG * (D * D)) ≤ mapP + off)
    (hDstW : mapP + off + 2 * D < 2 ^ w)
    (hf : ∀ k : Fin D, (if isCol then rpArcWd wm aTblP numV D gIdx k.val iv
      else rpArcWd wm aTblP numV D gIdx iv k.val) = f k)
    (hSum : acc0 + ∑ k, f k < 2 ^ w) :
    rpRun w R A u Dc (restPlanCallDemMap D sMap off sG isCol) (5 + 8 * D) wm
      (fun wm' =>
        wm' 93 = acc0 + ∑ k, f k ∧
        (∀ k : Fin D, wm' (mapP + off + 2 * k.val) = 1 ∧
          wm' (mapP + off + 2 * k.val + 1) = acc0 + finPrefixTake f k.val) ∧
        (∀ x, 32 ≤ x → ¬ (80 ≤ x ∧ x ≤ 99) →
          (x < mapP + off ∨ mapP + off + 2 * D ≤ x) → wm' x = wm x)) := by
  have h512 := rp_512 hw; have hh := rp_half_eq hw
  have hivD : iv * D + D ≤ D * D := by
    have := Nat.mul_le_mul_right D hiv; rwa [Nat.succ_mul] at this
  have hgDD : gIdx * (D * D) + D * D ≤ numG * (D * D) := by
    have := Nat.mul_le_mul_right (D * D) hg; rwa [Nat.succ_mul] at this
  dsimp only [restPlanCallDemMap, mSeqList]
  refine rp_seq hw hwm (k1 := 1) (k2 := 4 + 8 * D) (by omega)
    (rp_a_add_c hw hwm 82 sMap off ⟨by omega, hsM.2⟩ hvM (by omega)) fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine rp_seq hw hw1 (k1 := 1) (k2 := 3 + 8 * D) (by omega)
    (rp_a_add_mul_c hw hw1 94 226 sG (D * D) (by decide) ⟨by omega, hsG.2⟩
      ((f1 226 (by decide) (by decide)).trans h226)
      ((f1 sG (by omega) (by omega)).trans hvG) hDDh (by omega)) fun w2 hw2 ⟨v2, f2⟩ => ?_
  have h238_2 : w2 238 = iv := by simp [f2, f1, h238]
  set ab := if isCol then numV + gIdx * (D * D) + iv else numV + gIdx * (D * D) + iv * D
  set st := if isCol then D else 1
  have hstep3 : rpRun w R A u Dc
      (if isCol then hAssign 83 (eAdd (eV 94) (eV 238))
        else hAssign 83 (eAdd (eV 94) (eMul (eV 238) (eC D)))) 1 w2
      (fun w3 => w3 83 = ab ∧ ∀ x, 32 ≤ x → x ≠ 83 → w3 x = w2 x) := by
    cases isCol
    · exact rp_a_add_mul_c hw hw2 83 94 238 D (by decide) (by decide) v2 h238_2 hDh (by omega)
    · exact rp_a_add_v hw hw2 83 94 238 (by decide) (by decide) v2 h238_2 (by omega)
  refine rp_seq hw hw2 (k1 := 1) (k2 := 2 + 8 * D) (by omega) hstep3 fun w3 hw3 ⟨v3, f3⟩ => ?_
  have hsth : st < 2 ^ (w - 1) := by cases isCol <;> simp only [st, Bool.false_eq_true, ↓reduceIte]
    <;> omega
  refine rp_seq hw hw3 (k1 := 1) (k2 := 1 + 8 * D) (by omega)
    (rp_a_c hw hw3 84 st (by omega)) fun w4 hw4 ⟨v4, f4⟩ => ?_
  have hfr4 : ∀ x, 32 ≤ x → ¬ (x = 82 ∨ x = 83 ∨ x = 84 ∨ x = 94) → w4 x = wm x :=
    fun x hx hs => by
      rw [f4 x hx (by omega), f3 x hx (by omega), f2 x hx (by omega), f1 x hx (by omega)]
  refine rp_mono (rp_fillDemMap_run hw hw4 f
    (show w4 82 = mapP + off by simp [f4, f3, f2, v1])
    ((f4 83 (by decide) (by decide)).trans v3) v4
    ((hfr4 93 (by decide) (by omega)).trans h93)
    ((hfr4 229 (by decide) (by omega)).trans h229)
    (by omega) hsth hAT.1 (by omega) hDstW
    (fun k hk => by
      cases isCol
      · have := rp_arc_le hg hiv hk hAT.2
        simp only [ab, st, Bool.false_eq_true, ↓reduceIte, Nat.mul_one, Nat.add_assoc]; omega
      · have := rp_arc_le hg hk hiv hAT.2
        simp only [ab, st, ↓reduceIte]
        rw [show numV + gIdx * (D * D) + iv + k * D =
          numV + gIdx * (D * D) + (k * D + iv) by omega]; omega)
    (fun k => by
      rw [hfr4 _ (by omega) (by omega)]
      have hfk := hf k
      cases isCol
      · simp only [ab, st, Bool.false_eq_true, ↓reduceIte, Nat.mul_one] at hfk ⊢
        rw [show numV + gIdx * (D * D) + iv * D + k.val =
          numV + gIdx * (D * D) + (iv * D + k.val) by omega]; exact hfk
      · simp only [ab, st, ↓reduceIte] at hfk ⊢
        rw [show numV + gIdx * (D * D) + iv + k.val * D =
          numV + gIdx * (D * D) + (k.val * D + iv) by omega]; exact hfk)
    hSum) (by omega) ?_
  intro w5 _ ⟨ha5, hA5, f5⟩
  exact ⟨ha5, fun k => hA5 k.val k.isLt, fun x hx hs hrg =>
    (f5 x hx (by omega) hrg).trans (hfr4 x hx (by omega))⟩

private lemma rp_vertSetupA_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) {D nX P2 wIdx vTblP inP inExt : ℕ}
    (h78 : wm 78 = wIdx) (h224 : wm 224 = P2) (h226 : wm 226 = nX * D * P2)
    (h228 : wm 228 = vTblP) (hwI : wIdx < nX * D * P2)
    (hDpos : 0 < D) (hP2pos : 0 < P2) (hDh : D < 2 ^ (w - 1)) (h4Dh : 4 * D < 2 ^ (w - 1))
    (hnVh : nX * D * P2 < 2 ^ (w - 1)) (hnGh : nX * P2 * 2 < 2 ^ (w - 1))
    (hSupW : nX * D * P2 + nX * P2 * 2 * (4 * D) < 2 ^ w)
    (hVT300 : 300 ≤ vTblP) (hVTw : vTblP + 5 * (nX * D * P2) < 2 ^ w)
    (hInP : wm (vTblP + 5 * wIdx + 4) = inP) (hInP300 : 300 ≤ inP) (hInE : wm inP = inExt) :
    let iv := (wIdx / P2) % D
    let g0 := ((wIdx / P2) / D * P2 + wIdx % P2) * 2
    let supB0 := nX * D * P2 + g0 * (4 * D)
    rpRun w R A u Dc (restPlanVertSetupA D) 12 wm
      (fun wm' =>
        wm' 238 = iv ∧ wm' 239 = g0 ∧ wm' 240 = g0 + 1 ∧ wm' 241 = inExt ∧
        wm' 251 = supB0 ∧ wm' 252 = supB0 + 4 * D ∧
        ∀ x, 32 ≤ x → ¬ ((94 ≤ x ∧ x ≤ 97) ∨ (238 ≤ x ∧ x ≤ 241) ∨ x = 251 ∨ x = 252) →
          wm' x = wm x) := by
  have h512 := rp_512 hw; have hh := rp_half_eq hw
  have h2h : 2 < 2 ^ (w - 1) := by omega
  have h5h : 5 < 2 ^ (w - 1) := by omega
  have hnXpos : 0 < nX := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hwI
  have hP2h : P2 < 2 ^ (w - 1) := by
    have := Nat.le_mul_of_pos_left P2 hnXpos; omega
  set site := wIdx / P2; set ig := wIdx % P2; set ix := site / D
  have hsite_lt : site < nX * D := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hsite_le : site ≤ wIdx := Nat.div_le_self _ _
  have hix_lt : ix < nX := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hig_lt : ig < P2 := Nat.mod_lt _ hP2pos
  have hgrp_lt : ix * P2 + ig < nX * P2 := by
    have := Nat.mul_le_mul_right P2 hix_lt; rw [Nat.succ_mul] at this; omega
  have hg_le : ((ix * P2 + ig) * 2 + 2) * (4 * D) ≤ nX * P2 * 2 * (4 * D) :=
    Nat.mul_le_mul_right (4 * D) (by omega)
  have hg_le' : (ix * P2 + ig) * 2 * (4 * D) + 4 * D + 4 * D ≤ nX * P2 * 2 * (4 * D) := by
    rw [Nat.add_mul] at hg_le; omega
  dsimp only [restPlanVertSetupA, mSeqList]
  refine rp_seq hw hwm (k1 := 1) (k2 := 11) le_rfl
    (rp_a_div_v hw hwm 94 78 224 (by decide) (by decide) h78 h224 (by omega) hP2pos (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine rp_seq hw hw1 (k1 := 1) (k2 := 10) le_rfl
    (rp_a_mod_v hw hw1 95 78 224 (by decide) (by decide)
      ((f1 78 (by decide) (by decide)).trans h78)
      ((f1 224 (by decide) (by decide)).trans h224) (by omega) hP2pos (by omega))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine rp_seq hw hw2 (k1 := 1) (k2 := 9) le_rfl
    (rp_a_mod_c hw hw2 238 94 D (by decide) ((f2 94 (by decide) (by decide)).trans v1)
      (by omega) hDpos (by omega)) fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine rp_seq hw hw3 (k1 := 1) (k2 := 8) le_rfl
    (rp_a_div_c hw hw3 96 94 D (by decide) (show w3 94 = site by simp [f3, f2, v1, site])
      (by omega) hDpos (by omega)) fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine rp_seq hw hw4 (k1 := 1) (k2 := 7) le_rfl
    (rp_a_add_mul_v hw hw4 97 95 96 224 (by decide) (by decide) (by decide)
      (show w4 95 = ig by simp [f4, f3, v2, ig]) (show w4 96 = ix from v4)
      (show w4 224 = P2 by simp [f4, f3, f2, f1, h224]) hP2h (by omega))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  rw [Nat.add_comm ig (ix * P2)] at v5
  refine rp_seq hw hw5 (k1 := 1) (k2 := 6) le_rfl
    (rp_a_mul_c hw hw5 239 97 2 (by decide) v5 h2h (by omega)) fun w6 hw6 ⟨v6, f6⟩ => ?_
  refine rp_seq hw hw6 (k1 := 1) (k2 := 5) le_rfl
    (rp_a_add_c hw hw6 240 239 1 (by decide) v6 (by omega)) fun w7 hw7 ⟨v7, f7⟩ => ?_
  refine rp_seq hw hw7 (k1 := 1) (k2 := 4) le_rfl
    (rp_a_add_mul_c hw hw7 251 226 239 (4 * D) (by decide) (by decide)
      (show w7 226 = nX * D * P2 by simp [f7, f6, f5, f4, f3, f2, f1, h226])
      ((f7 239 (by decide) (by decide)).trans v6) h4Dh (by omega)) fun w8 hw8 ⟨v8, f8⟩ => ?_
  refine rp_seq hw hw8 (k1 := 1) (k2 := 3) le_rfl
    (rp_a_add_c hw hw8 252 251 (4 * D) (by decide) v8 (by omega)) fun w9 hw9 ⟨v9, f9⟩ => ?_
  have hfr9 : ∀ x, 32 ≤ x →
      ¬ ((94 ≤ x ∧ x ≤ 97) ∨ (238 ≤ x ∧ x ≤ 240) ∨ x = 251 ∨ x = 252) → w9 x = wm x :=
    fun x hx hs => by
      rw [f9 x hx (by omega), f8 x hx (by omega), f7 x hx (by omega), f6 x hx (by omega),
        f5 x hx (by omega), f4 x hx (by omega), f3 x hx (by omega), f2 x hx (by omega),
        f1 x hx (by omega)]
  refine rp_seq hw hw9 (k1 := 1) (k2 := 2) le_rfl
    (rp_a_add_mul_c hw hw9 94 228 78 5 (by decide) (by decide)
      ((hfr9 228 (by decide) (by omega)).trans h228)
      ((hfr9 78 (by decide) (by omega)).trans h78) h5h (by omega)) fun w10 hw10 ⟨v10, f10⟩ => ?_
  rw [Nat.mul_comm wIdx 5] at v10
  refine rp_seq hw hw10 (k1 := 1) (k2 := 1) le_rfl
    (rp_a_load_add_c hw hw10 95 94 4 (by decide) v10 (by omega) (by omega)
      ((f10 _ (by omega) (by omega)).trans ((hfr9 _ (by omega) (by omega)).trans hInP)))
    fun w11 hw11 ⟨v11, f11⟩ => ?_
  refine rp_mono (rp_a_load_v hw hw11 241 95 (by decide) v11 (by omega)
    ((f11 _ (by omega) (by omega)).trans ((f10 _ (by omega) (by omega)).trans
      ((hfr9 _ (by omega) (by omega)).trans hInE)))) le_rfl ?_
  intro w12 _ ⟨v12, f12⟩
  refine ⟨by simp [f12, f11, f10, f9, f8, f7, f6, f5, f4, v3, site],
    by simp [f12, f11, f10, f9, f8, f7, v6, ix, site, ig],
    by simp [f12, f11, f10, f9, f8, v7, ix, site, ig], v12,
    by simp [f12, f11, f10, f9, v8, ix, site, ig],
    by simp [f12, f11, f10, v9, ix, site, ig],
    fun x hx hs => by
      rw [f12 x hx (by omega), f11 x hx (by omega), f10 x hx (by omega), hfr9 x hx (by omega)]⟩

private lemma rp_vertSetupB_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) {D wIdx vbP : ℕ}
    (h78 : wm 78 = wIdx) (h234 : wm 234 = vbP) (h235 : wm 235 = 4 * D + 2)
    (h236 : wm 236 = 6 * D) (h237 : wm 237 = 84 + D * 20)
    (hvbh : 84 + D * 20 < 2 ^ (w - 1))
    (hvbW : vbP + wIdx * (84 + D * 20) + (84 + D * 20) < 2 ^ w) :
    let vb := vbP + wIdx * (84 + D * 20)
    let omP := vb + 18; let imP := omP + (4 * D + 2); let srP := imP + (4 * D + 2)
    let ds0 := srP + 14; let ds1 := ds0 + 6 * D; let ss0 := ds1 + 6 * D
    rpRun w R A u Dc restPlanVertSetupB 8 wm
      (fun wm' =>
        wm' 242 = vb ∧ wm' 243 = omP ∧ wm' 244 = imP ∧ wm' 245 = srP ∧
        wm' 246 = ds0 ∧ wm' 247 = ds1 ∧ wm' 248 = ss0 ∧ wm' 249 = ss0 + 24 ∧
        ∀ x, 32 ≤ x → ¬ (242 ≤ x ∧ x ≤ 249) → wm' x = wm x) := by
  dsimp only [restPlanVertSetupB, mSeqList]
  refine rp_seq hw hwm (k1 := 1) (k2 := 7) le_rfl
    (rp_a_add_mul_v hw hwm 242 234 78 237 (by decide) (by decide) (by decide)
      h234 h78 h237 hvbh (by omega)) fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine rp_seq hw hw1 (k1 := 1) (k2 := 6) le_rfl
    (rp_a_add_c hw hw1 243 242 18 (by decide) v1 (by omega)) fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine rp_seq hw hw2 (k1 := 1) (k2 := 5) le_rfl
    (rp_a_add_v hw hw2 244 243 235 (by decide) (by decide) v2
      (show w2 235 = 4 * D + 2 by simp [f2, f1, h235]) (by omega)) fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine rp_seq hw hw3 (k1 := 1) (k2 := 4) le_rfl
    (rp_a_add_v hw hw3 245 244 235 (by decide) (by decide) v3
      (show w3 235 = 4 * D + 2 by simp [f3, f2, f1, h235]) (by omega)) fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine rp_seq hw hw4 (k1 := 1) (k2 := 3) le_rfl
    (rp_a_add_c hw hw4 246 245 14 (by decide) v4 (by omega)) fun w5 hw5 ⟨v5, f5⟩ => ?_
  refine rp_seq hw hw5 (k1 := 1) (k2 := 2) le_rfl
    (rp_a_add_v hw hw5 247 246 236 (by decide) (by decide) v5
      (show w5 236 = 6 * D by simp [f5, f4, f3, f2, f1, h236]) (by omega))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  refine rp_seq hw hw6 (k1 := 1) (k2 := 1) le_rfl
    (rp_a_add_v hw hw6 248 247 236 (by decide) (by decide) v6
      (show w6 236 = 6 * D by simp [f6, f5, f4, f3, f2, f1, h236]) (by omega))
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  refine rp_mono (rp_a_add_c hw hw7 249 248 24 (by decide) v7 (by omega)) le_rfl ?_
  intro w8 _ ⟨v8, f8⟩
  refine ⟨by simp [f8, f7, f6, f5, f4, f3, f2, v1],
    by simp [f8, f7, f6, f5, f4, f3, v2], by simp [f8, f7, f6, f5, f4, v3],
    by simp [f8, f7, f6, f5, v4], by simp [f8, f7, f6, v5],
    by simp [f8, f7, v6], by simp [f8, v7], v8, fun x hx hs => by
      rw [f8 x hx (by omega), f7 x hx (by omega), f6 x hx (by omega), f5 x hx (by omega),
        f4 x hx (by omega), f3 x hx (by omega), f2 x hx (by omega), f1 x hx (by omega)]⟩

private lemma rp_vertSlots_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) {D wIdx iv inExt vb supB0 soP siP : ℕ}
    (soE siE : Fin 4 → ℕ)
    (h78 : wm 78 = wIdx) (h216 : wm 216 = soP) (h217 : wm 217 = siP)
    (h238 : wm 238 = iv) (h241 : wm 241 = inExt) (h242 : wm 242 = vb)
    (h251 : wm 251 = supB0) (h252 : wm 252 = supB0 + 4 * D)
    (hiv : iv < D) (hSO : 300 ≤ soP ∧ soP + 4 * D ≤ vb) (hSI : 300 ≤ siP ∧ siP + 4 * D ≤ vb)
    (hvbW : vb + 18 < 2 ^ w)
    (hSOE : ∀ r : Fin 4, wm (soP + iv * 4 + r.val) = soE r)
    (hSIE : ∀ r : Fin 4, wm (siP + iv * 4 + r.val) = siE r)
    (hSB : ∀ r : Fin 4, supB0 + 4 * D + soE r < 2 ^ w ∧ supB0 + 4 * D + siE r < 2 ^ w) :
    rpRun w R A u Dc restPlanVertSlots 66 wm
      (fun wm' =>
        (wm' vb = wIdx ∧ ∀ r : Fin 4,
          wm' (vb + 1 + r.val) = supB0 + soE r ∧
          wm' (vb + 5 + r.val) = supB0 + 4 * D + soE r) ∧
        (wm' (vb + 9) = inExt ∧ ∀ r : Fin 4,
          wm' (vb + 10 + r.val) = supB0 + siE r ∧
          wm' (vb + 14 + r.val) = supB0 + 4 * D + siE r) ∧
        (∀ x, 32 ≤ x → ¬ (80 ≤ x ∧ x ≤ 99) → (x < vb ∨ vb + 18 ≤ x) → wm' x = wm x)) := by
  have h512 := rp_512 hw
  have h4h : 4 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  dsimp only [restPlanVertSlots, mSeqList]
  refine rp_seq hw hwm (k1 := 1) (k2 := 65) le_rfl
    (rp_a_v hw hwm 82 242 (by decide) h242) fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine rp_seq hw hw1 (k1 := 1) (k2 := 64) le_rfl
    (rp_a_v hw hw1 83 78 (by decide) ((f1 78 (by decide) (by decide)).trans h78))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine rp_seq hw hw2 (k1 := 1) (k2 := 63) le_rfl
    (rp_a_add_mul_c hw hw2 84 216 238 4 (by decide) (by decide)
      (show w2 216 = soP by simp [f2, f1, h216])
      (show w2 238 = iv by simp [f2, f1, h238]) h4h (by omega)) fun w3 hw3 ⟨v3, f3⟩ => ?_
  have hfr3 : ∀ x, 32 ≤ x → ¬ (82 ≤ x ∧ x ≤ 84) → w3 x = wm x := fun x hx hs => by
    rw [f3 x hx (by omega), f2 x hx (by omega), f1 x hx (by omega)]
  refine rp_seq hw hw3 (k1 := 30) (k2 := 33) le_rfl
    (rp_fillSlotList_run hw hw3 (show w3 82 = vb by simp [f3, f2, v1])
      ((f3 83 (by decide) (by decide)).trans v2) v3
      ((hfr3 251 (by decide) (by omega)).trans h251)
      ((hfr3 252 (by decide) (by omega)).trans h252) (by omega) (by omega) (by omega)
      (fun r hr => by
        have := (hSB ⟨r, hr⟩).1
        rw [hfr3 _ (by omega) (by omega), hSOE ⟨r, hr⟩]; omega))
    fun w4 hw4 ⟨ho0, hoA, f4⟩ => ?_
  have hfr4 : ∀ x, 32 ≤ x → ¬ (80 ≤ x ∧ x ≤ 99) → (x < vb ∨ vb + 9 ≤ x) → w4 x = wm x :=
    fun x hx hs hrg => (f4 x hx (by omega) hrg).trans (hfr3 x hx (by omega))
  refine rp_seq hw hw4 (k1 := 1) (k2 := 32) le_rfl
    (rp_a_add_c hw hw4 82 242 9 (by decide)
      ((hfr4 242 (by decide) (by omega) (Or.inl (by omega))).trans h242) (by omega))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  refine rp_seq hw hw5 (k1 := 1) (k2 := 31) le_rfl
    (rp_a_v hw hw5 83 241 (by decide)
      ((f5 241 (by decide) (by decide)).trans
        ((hfr4 241 (by decide) (by omega) (Or.inl (by omega))).trans h241)))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  refine rp_seq hw hw6 (k1 := 1) (k2 := 30) le_rfl
    (rp_a_add_mul_c hw hw6 84 217 238 4 (by decide) (by decide)
      (show w6 217 = siP by
        rw [f6 217 (by decide) (by decide), f5 217 (by decide) (by decide)]
        exact (hfr4 217 (by decide) (by omega) (Or.inl (by omega))).trans h217)
      (show w6 238 = iv by
        rw [f6 238 (by decide) (by decide), f5 238 (by decide) (by decide)]
        exact (hfr4 238 (by decide) (by omega) (Or.inl (by omega))).trans h238)
      h4h (by omega)) fun w7 hw7 ⟨v7, f7⟩ => ?_
  have hfr7 : ∀ x, 32 ≤ x → ¬ (82 ≤ x ∧ x ≤ 84) → w7 x = w4 x := fun x hx hs => by
    rw [f7 x hx (by omega), f6 x hx (by omega), f5 x hx (by omega)]
  refine rp_mono (rp_fillSlotList_run hw hw7 (show w7 82 = vb + 9 by simp [f7, f6, v5])
    ((f7 83 (by decide) (by decide)).trans v6) v7
    ((hfr7 251 (by decide) (by omega)).trans
      ((hfr4 251 (by decide) (by omega) (Or.inl (by omega))).trans h251))
    ((hfr7 252 (by decide) (by omega)).trans
      ((hfr4 252 (by decide) (by omega) (Or.inl (by omega))).trans h252))
    (by omega) (by omega) (by omega) (fun r hr => by
      have := (hSB ⟨r, hr⟩).2
      rw [hfr7 _ (by omega) (by omega), hfr4 _ (by omega) (by omega) (Or.inl (by omega)),
        hSIE ⟨r, hr⟩]; omega)) le_rfl ?_
  intro w8 _ ⟨hi0, hiA, f8⟩
  have hfo : ∀ x, vb ≤ x → x < vb + 9 → w8 x = w4 x := fun x a b =>
    (f8 x (by omega) (by omega) (Or.inl b)).trans (hfr7 x (by omega) (by omega))
  refine ⟨⟨(hfo _ (by omega) (by omega)).trans ho0, fun r => ?_⟩,
    ⟨hi0, fun r => ?_⟩, fun x hx hs hrg =>
      (f8 x hx (by omega) (by omega)).trans
        ((hfr7 x hx (by omega)).trans (hfr4 x hx hs (by omega)))⟩
  · have hr := r.isLt
    have he := (hfr3 (soP + iv * 4 + r.val) (by omega) (by omega)).trans (hSOE r)
    exact ⟨(hfo _ (by omega) (by omega)).trans ((hoA r.val hr).1.trans (congrArg _ he)),
      (hfo _ (by omega) (by omega)).trans ((hoA r.val hr).2.trans (congrArg _ he))⟩
  · have hr := r.isLt
    have he := (hfr7 (siP + iv * 4 + r.val) (by omega) (by omega)).trans
      ((hfr4 _ (by omega) (by omega) (Or.inl (by omega))).trans (hSIE r))
    refine ⟨?_, ?_⟩
    · rw [show vb + 10 + r.val = vb + 9 + 1 + r.val by omega]
      exact (hiA r.val hr).1.trans (congrArg _ he)
    · rw [show vb + 14 + r.val = vb + 9 + 5 + r.val by omega]
      exact (hiA r.val hr).2.trans (congrArg _ he)

private lemma rp_vertMaps_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) {D wIdx iv g0 inExt numV numG aTblP omP : ℕ}
    (uF uT wF wT : Fin D → ℕ)
    (h78 : wm 78 = wIdx) (h226 : wm 226 = numV) (h229 : wm 229 = aTblP)
    (h238 : wm 238 = iv) (h239 : wm 239 = g0) (h240 : wm 240 = g0 + 1)
    (h241 : wm 241 = inExt) (h243 : wm 243 = omP) (h244 : wm 244 = omP + (4 * D + 2))
    (hg1 : g0 + 1 < numG) (hiv : iv < D)
    (hDh : D < 2 ^ (w - 1)) (hDDh : D * D < 2 ^ (w - 1))
    (hAT : 300 ≤ aTblP ∧ aTblP + 3 * (numV + numG * (D * D)) ≤ omP)
    (hMW : omP + (4 * D + 2) + (4 * D + 2) < 2 ^ w)
    (huF : ∀ k : Fin D, rpArcWd wm aTblP numV D g0 iv k.val = uF k)
    (huT : ∀ k : Fin D, rpArcWd wm aTblP numV D (g0 + 1) iv k.val = uT k)
    (hwF : ∀ k : Fin D, rpArcWd wm aTblP numV D g0 k.val iv = wF k)
    (hwT : ∀ k : Fin D, rpArcWd wm aTblP numV D (g0 + 1) k.val iv = wT k)
    (hSum : (∑ k, uF k) + (∑ k, uT k) + (∑ k, wF k) + (∑ k, wT k) < 2 ^ w) :
    let imP := omP + (4 * D + 2); let uW := (∑ k, uF k) + (∑ k, uT k)
    rpRun w R A u Dc (restPlanVertMaps D) (26 + 32 * D) wm
      (fun wm' =>
        wm' 250 = uW + (∑ k, wF k) + (∑ k, wT k) ∧
        (wm' omP = 0 ∧ wm' (omP + 1) = wIdx ∧
          (∀ k : Fin D, wm' (omP + (2 * D + 2) + 2 * k.val) = 1 ∧
            wm' (omP + (2 * D + 2) + 2 * k.val + 1) = finPrefixTake uF k.val) ∧
          (∀ k : Fin D, wm' (omP + 2 + 2 * k.val) = 1 ∧
            wm' (omP + 2 + 2 * k.val + 1) = (∑ j, uF j) + finPrefixTake uT k.val)) ∧
        (wm' imP = 0 ∧ wm' (imP + 1) = inExt ∧
          (∀ k : Fin D, wm' (imP + (2 * D + 2) + 2 * k.val) = 1 ∧
            wm' (imP + (2 * D + 2) + 2 * k.val + 1) = uW + finPrefixTake wF k.val) ∧
          (∀ k : Fin D, wm' (imP + 2 + 2 * k.val) = 1 ∧
            wm' (imP + 2 + 2 * k.val + 1) = uW + (∑ j, wF j) + finPrefixTake wT k.val)) ∧
        (∀ x, 32 ≤ x → ¬ ((80 ≤ x ∧ x ≤ 99) ∨ x = 250) →
          (x < omP ∨ imP + (4 * D + 2) ≤ x) → wm' x = wm x)) := by
  have h512 := rp_512 hw
  set imP := omP + (4 * D + 2)
  set srP := imP + (4 * D + 2)
  have h0ok : ∀ s, ∀ a ∈ ([.inr 0, .inl s] : List (ℕ ⊕ ℕ)),
      match a with | .inl _ => True | .inr c => c < 2 ^ w := fun _ a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> first | exact trivial | (dsimp only; omega)
  dsimp only [restPlanVertMaps, mSeqList]
  refine rp_seq hw hwm (k1 := 2) (k2 := 24 + 32 * D) (by omega)
    (rp_storeRow_run hw 243 (by decide) [.inr 0, .inl 78] 0 omP wm hwm h243
      (by omega) (by simp; omega) rfl (h0ok 78)) fun w1 hw1 ⟨ho, f1⟩ => ?_
  refine rp_seq hw hw1 (k1 := 2) (k2 := 22 + 32 * D) (by omega)
    (rp_storeRow_run hw 244 (by decide) [.inr 0, .inl 241] 0 imP w1 hw1
      ((f1 244 (by decide) (Or.inl (by omega))).trans h244)
      (by omega) (by simp; omega) rfl (h0ok 241)) fun w2 hw2 ⟨hi, f2⟩ => ?_
  refine rp_seq hw hw2 (k1 := 1) (k2 := 21 + 32 * D) (by omega)
    (rp_a_c hw hw2 93 0 (by omega)) fun w3 hw3 ⟨v3, f3⟩ => ?_
  have hpre3 : ∀ x, 32 ≤ x → x ≠ 93 → x < omP → w3 x = wm x := fun x hx h93 hlt =>
    (f3 x hx h93).trans ((f2 x hx (Or.inl (by omega))).trans (f1 x hx (Or.inl (by omega))))
  refine rp_seq hw hw3 (k1 := 5 + 8 * D) (k2 := 16 + 24 * D) (by omega)
    (rp_callDemMap_run (numG := numG) hw hw3 false uF (by decide) (by decide)
      ((hpre3 243 (by decide) (by decide) (by omega)).trans h243)
      ((hpre3 239 (by decide) (by decide) (by omega)).trans h239) v3
      ((hpre3 226 (by decide) (by decide) (by omega)).trans h226)
      ((hpre3 229 (by decide) (by decide) (by omega)).trans h229)
      ((hpre3 238 (by decide) (by decide) (by omega)).trans h238)
      (by omega) hiv hDh hDDh ⟨hAT.1, by omega⟩ (by omega)
      (fun k => by
        have := rp_arc_le (show g0 < numG by omega) hiv k.isLt hAT.2
        exact (hpre3 _ (by omega) (by omega) (by omega)).trans (huF k)) (by omega))
    fun w4 hw4 ⟨ha4, hm4, f4⟩ => ?_
  rw [Nat.zero_add] at ha4
  have hpre4 : ∀ x, 32 ≤ x → ¬ (80 ≤ x ∧ x ≤ 99) → x < omP → w4 x = wm x := fun x hx hs hlt =>
    (f4 x hx hs (Or.inl (by omega))).trans (hpre3 x hx (by omega) hlt)
  refine rp_seq hw hw4 (k1 := 5 + 8 * D) (k2 := 11 + 16 * D) (by omega)
    (rp_callDemMap_run hw hw4 false uT (by decide) (by decide)
      ((hpre4 243 (by decide) (by omega) (by omega)).trans h243)
      ((hpre4 240 (by decide) (by omega) (by omega)).trans h240) ha4
      ((hpre4 226 (by decide) (by omega) (by omega)).trans h226)
      ((hpre4 229 (by decide) (by omega) (by omega)).trans h229)
      ((hpre4 238 (by decide) (by omega) (by omega)).trans h238)
      hg1 hiv hDh hDDh ⟨hAT.1, by omega⟩ (by omega)
      (fun k => by
        have := rp_arc_le hg1 hiv k.isLt hAT.2
        exact (hpre4 _ (by omega) (by omega) (by omega)).trans (huT k)) (by omega))
    fun w5 hw5 ⟨ha5, hm5, f5⟩ => ?_
  have hpre5 : ∀ x, 32 ≤ x → ¬ (80 ≤ x ∧ x ≤ 99) → x < omP → w5 x = wm x := fun x hx hs hlt =>
    (f5 x hx hs (Or.inl (by omega))).trans (hpre4 x hx hs hlt)
  refine rp_seq hw hw5 (k1 := 5 + 8 * D) (k2 := 6 + 8 * D) (by omega)
    (rp_callDemMap_run (numG := numG) hw hw5 true wF (by decide) (by decide)
      ((hpre5 244 (by decide) (by omega) (by omega)).trans h244)
      ((hpre5 239 (by decide) (by omega) (by omega)).trans h239) ha5
      ((hpre5 226 (by decide) (by omega) (by omega)).trans h226)
      ((hpre5 229 (by decide) (by omega) (by omega)).trans h229)
      ((hpre5 238 (by decide) (by omega) (by omega)).trans h238)
      (by omega) hiv hDh hDDh ⟨hAT.1, by omega⟩ (by omega)
      (fun k => by
        have := rp_arc_le (show g0 < numG by omega) k.isLt hiv hAT.2
        exact (hpre5 _ (by omega) (by omega) (by omega)).trans (hwF k)) (by omega))
    fun w6 hw6 ⟨ha6, hm6, f6⟩ => ?_
  have hpre6 : ∀ x, 32 ≤ x → ¬ (80 ≤ x ∧ x ≤ 99) → x < omP → w6 x = wm x := fun x hx hs hlt =>
    (f6 x hx hs (Or.inl (by omega))).trans (hpre5 x hx hs hlt)
  refine rp_seq hw hw6 (k1 := 5 + 8 * D) (k2 := 1) (by omega)
    (rp_callDemMap_run hw hw6 true wT (by decide) (by decide)
      ((hpre6 244 (by decide) (by omega) (by omega)).trans h244)
      ((hpre6 240 (by decide) (by omega) (by omega)).trans h240) ha6
      ((hpre6 226 (by decide) (by omega) (by omega)).trans h226)
      ((hpre6 229 (by decide) (by omega) (by omega)).trans h229)
      ((hpre6 238 (by decide) (by omega) (by omega)).trans h238)
      hg1 hiv hDh hDDh ⟨hAT.1, by omega⟩ (by omega)
      (fun k => by
        have := rp_arc_le hg1 k.isLt hiv hAT.2
        exact (hpre6 _ (by omega) (by omega) (by omega)).trans (hwT k)) hSum)
    fun w7 hw7 ⟨ha7, hm7, f7⟩ => ?_
  refine rp_mono (rp_a_v hw hw7 250 93 (by decide) ha7) le_rfl ?_
  intro w8 _ ⟨v8, f8⟩
  have hf86 : ∀ x, 300 ≤ x → (x < imP + 2 ∨ imP + 2 + 2 * D ≤ x) → w8 x = w6 x :=
    fun x hx hrg => (f8 x (by omega) (by omega)).trans (f7 x (by omega) (by omega) hrg)
  have hf85 : ∀ x, 300 ≤ x → x < imP + 2 → w8 x = w5 x := fun x hx hlt =>
    (hf86 x hx (Or.inl hlt)).trans (f6 x (by omega) (by omega) (Or.inl (by omega)))
  have hf84 : ∀ x, 300 ≤ x → x < imP + 2 → (x < omP + 2 ∨ omP + 2 + 2 * D ≤ x) → w8 x = w4 x :=
    fun x hx hlt hrg => (hf85 x hx hlt).trans (f5 x (by omega) (by omega) hrg)
  have hf82 : ∀ x, 300 ≤ x → (x < omP + 2 ∨ (imP ≤ x ∧ x < imP + 2)) → w8 x = w2 x :=
    fun x hx hrg => (hf84 x hx (by omega) (by omega)).trans
      ((f4 x (by omega) (by omega) (by omega)).trans (f3 x (by omega) (by omega)))
  have ho0 : w1 omP = 0 := ho 0 (by decide)
  have ho1 : w1 (omP + 1) = wIdx := (ho 1 (by decide)).trans h78
  have hi0 : w2 imP = 0 := hi 0 (by decide)
  have hi1 : w2 (imP + 1) = inExt :=
    (hi 1 (by decide)).trans ((f1 241 (by decide) (Or.inl (by omega))).trans h241)
  refine ⟨v8,
    ⟨(hf82 _ (by omega) (Or.inl (by omega))).trans
        ((f2 _ (by omega) (Or.inl (by omega))).trans ho0),
      (hf82 _ (by omega) (Or.inl (by omega))).trans
        ((f2 _ (by omega) (Or.inl (by omega))).trans ho1),
      fun k => by
        have := k.isLt
        exact ⟨(hf84 _ (by omega) (by omega) (Or.inr (by omega))).trans (hm4 k).1,
          (hf84 _ (by omega) (by omega) (Or.inr (by omega))).trans (by simpa using (hm4 k).2)⟩,
      fun k => by
        have := k.isLt
        exact ⟨(hf85 _ (by omega) (by omega)).trans (hm5 k).1,
          (hf85 _ (by omega) (by omega)).trans (hm5 k).2⟩⟩,
    ⟨(hf82 _ (by omega) (Or.inr ⟨le_rfl, by omega⟩)).trans hi0,
      (hf82 _ (by omega) (Or.inr ⟨by omega, by omega⟩)).trans hi1,
      fun k => by
        have := k.isLt
        exact ⟨(hf86 _ (by omega) (Or.inr (by omega))).trans (hm6 k).1,
          (hf86 _ (by omega) (Or.inr (by omega))).trans (hm6 k).2⟩,
      fun k => ⟨(f8 _ (by omega) (by omega)).trans (hm7 k).1,
        (f8 _ (by omega) (by omega)).trans (hm7 k).2⟩⟩,
    fun x hx hs hrg => by
      rw [f8 x hx (by omega), f7 x hx (by omega) (by omega), f6 x hx (by omega) (by omega),
        f5 x hx (by omega) (by omega), f4 x hx (by omega) (by omega), f3 x hx (by omega),
        f2 x hx (by simp; omega), f1 x hx (by simp; omega)]⟩

private structure rpGlob (w D nX P2 : ℕ) (wm0 : ℕ → ℕ)
    (vEqP soP siP dsTP ddTP ssTP sdTP vTblP aTblP vhP vbP : ℕ) : Prop where
  Dpos : 0 < D
  P2pos : 0 < P2
  Dh : D < 2 ^ (w - 1)
  D4h : 4 * D < 2 ^ (w - 1)
  DDh : D * D < 2 ^ (w - 1)
  vbh : 84 + D * 20 < 2 ^ (w - 1)
  nVh : nX * D * P2 < 2 ^ (w - 1)
  nGh : nX * P2 * 2 < 2 ^ (w - 1)
  vEq_rg : 300 ≤ vEqP ∧ vEqP + D ≤ vhP
  so_rg : 300 ≤ soP ∧ soP + 4 * D ≤ vhP
  si_rg : 300 ≤ siP ∧ siP + 4 * D ≤ vhP
  ds_rg : 300 ≤ dsTP ∧ dsTP + D * D ≤ vhP
  dd_rg : 300 ≤ ddTP ∧ ddTP + D * D ≤ vhP
  ss_rg : 300 ≤ ssTP ∧ ssTP + 4 * D ≤ vhP
  sd_rg : 300 ≤ sdTP ∧ sdTP + 4 * D ≤ vhP
  vt_rg : 300 ≤ vTblP ∧ vTblP + 5 * (nX * D * P2) ≤ vhP
  at_rg : 300 ≤ aTblP ∧ aTblP + 3 * (nX * D * P2 + nX * P2 * 2 * (D * D)) ≤ vhP
  vh_le : vhP + 9 * (nX * D * P2) ≤ vbP
  vb_w : vbP + nX * D * P2 * (84 + D * 20) < 2 ^ w
  sup_w : nX * D * P2 + nX * P2 * 2 * (4 * D) < 2 ^ w
  so_lt : ∀ i < 4 * D, wm0 (soP + i) < 4 * D
  si_lt : ∀ i < 4 * D, wm0 (siP + i) < 4 * D
  ds_lt : ∀ i < D * D, wm0 (dsTP + i) < D
  dd_lt : ∀ i < D * D, wm0 (ddTP + i) < D
  ss_lt : ∀ i < 4 * D, wm0 (ssTP + i) < 4 * D
  sd_lt : ∀ i < 4 * D, wm0 (sdTP + i) < 4 * D
  inP_rg : ∀ k < nX * D * P2, 300 ≤ wm0 (vTblP + 5 * k + 4) ∧ wm0 (vTblP + 5 * k + 4) < vhP
  slots : wm0 215 = vEqP ∧ wm0 216 = soP ∧ wm0 217 = siP ∧ wm0 220 = dsTP ∧ wm0 221 = ddTP ∧
    wm0 222 = ssTP ∧ wm0 223 = sdTP ∧ wm0 224 = P2 ∧ wm0 226 = nX * D * P2 ∧
    wm0 228 = vTblP ∧ wm0 229 = aTblP ∧ wm0 233 = vhP ∧ wm0 234 = vbP ∧
    wm0 235 = 4 * D + 2 ∧ wm0 236 = 6 * D ∧ wm0 237 = 84 + D * 20

private def rpVertSpec {w D nX P2 : ℕ} {wm0 : ℕ → ℕ}
    {vEqP soP siP dsTP ddTP ssTP sdTP vTblP aTblP vhP vbP : ℕ}
    (G : rpGlob w D nX P2 wm0 vEqP soP siP dsTP ddTP ssTP sdTP vTblP aTblP vhP vbP)
    (wm : ℕ → ℕ) (k : ℕ) : Prop :=
  let numV := nX * D * P2
  let iv := (k / P2) % D
  let g0 := ((k / P2) / D * P2 + k % P2) * 2
  have hiv : iv < D := Nat.mod_lt _ G.Dpos
  have hivD : ∀ j : Fin D, iv * D + j.val < D * D := fun j => by
    have := Nat.mul_le_mul_right D hiv; rw [Nat.succ_mul] at this; have := j.isLt; omega
  let idxS : Fin D → Fin D := fun j => ⟨wm0 (dsTP + iv * D + j.val),
    by rw [Nat.add_assoc]; exact G.ds_lt _ (hivD j)⟩
  let idxD : Fin D → Fin D := fun j => ⟨wm0 (ddTP + iv * D + j.val),
    by rw [Nat.add_assoc]; exact G.dd_lt _ (hivD j)⟩
  rpVertMem wm D (vhP + 9 * k) (vbP + k * (84 + D * 20)) k
    (wm0 (wm0 (vTblP + 5 * k + 4))) g0 (numV + g0 * (4 * D)) (wm0 (vEqP + iv))
    (fun r => wm0 (soP + iv * 4 + r.val)) (fun r => wm0 (siP + iv * 4 + r.val))
    (fun r => wm0 (ssTP + iv * 4 + r.val)) (fun r => wm0 (sdTP + iv * 4 + r.val))
    idxS idxD
    (fun h => rpArcWd wm0 aTblP numV D g0 iv h.val)
    (fun h => rpArcWd wm0 aTblP numV D (g0 + 1) iv h.val)
    (fun i => rpArcWd wm0 aTblP numV D g0 i.val iv)
    (fun i => rpArcWd wm0 aTblP numV D (g0 + 1) i.val iv)

private lemma rp_300_32 {x : ℕ} (h : 300 ≤ x) : 32 ≤ x := by omega
private lemma rp_300_n80 {x : ℕ} (h : 300 ≤ x) : ¬ (80 ≤ x ∧ x ≤ 99) := by omega
private lemma rp_300_n78 {x : ℕ} (h : 300 ≤ x) : ¬ (78 ≤ x ∧ x ≤ 99) := by omega
private lemma rp_300_nv {x : ℕ} (h : 300 ≤ x) :
    ¬ ((78 ≤ x ∧ x ≤ 99) ∨ (238 ≤ x ∧ x ≤ 252)) := by omega
private lemma rp_300_ne {x c : ℕ} (h : 300 ≤ x) (hc : c < 300) : x ≠ c := by omega
private lemma rp_slot_lt {s lim : ℕ} (hs : s < 300) (hl : 300 ≤ lim) : s < lim :=
  lt_of_lt_of_le hs hl
private lemma rp_rg_1d {p L i lim : ℕ} (h : 300 ≤ p ∧ p + L ≤ lim) (hi : i < L) :
    300 ≤ p + i ∧ p + i < lim := by omega
private lemma rp_rg_2d {p M K i j lim : ℕ} (h : 300 ≤ p ∧ p + M ≤ lim)
    (hi : i * K + K ≤ M) (hj : j < K) : 300 ≤ p + i * K + j ∧ p + i * K + j < lim := by omega
private lemma rp_rg_arc {aTblP numV numG D g i h lim : ℕ}
    (hat : 300 ≤ aTblP ∧ aTblP + 3 * (numV + numG * (D * D)) ≤ lim)
    (hg : g < numG) (hi : i < D) (hh : h < D) :
    300 ≤ aTblP + 3 * (numV + g * (D * D) + (i * D + h)) + 2 ∧
      aTblP + 3 * (numV + g * (D * D) + (i * D + h)) + 2 < lim := by
  have := rp_arc_le hg hi hh hat.2; omega
private lemma rp_vb_layout {vhP numV wIdx vb D W : ℕ}
    (h300 : 300 ≤ vhP) (hvh : vhP + 9 * numV ≤ vb) (hwI : wIdx < numV)
    (hW : vb + (84 + D * 20) < W) :
    let omP := vb + 18; let imP := omP + (4 * D + 2); let srP := imP + (4 * D + 2)
    let ds0 := srP + 14; let ds1 := ds0 + 6 * D; let ss0 := ds1 + 6 * D
    let row := vhP + 9 * wIdx
    vhP ≤ srP ∧ 300 ≤ srP ∧ 300 ≤ omP ∧ omP + (2 * D + 2) + 2 * D ≤ srP ∧
    omP + 2 + 2 * D ≤ srP ∧ 300 ≤ imP ∧ imP + (2 * D + 2) + 2 * D ≤ srP ∧
    imP + 2 + 2 * D ≤ srP ∧ srP + 0 + 7 ≤ ds0 ∧ ds0 + 6 * D ≤ ss0 ∧ ss0 + 24 < W ∧
    srP + 7 + 7 ≤ ds1 ∧ ds1 + 6 * D ≤ ss0 + 24 ∧ ss0 + 24 + 24 < W ∧
    300 ≤ row ∧ row + 9 ≤ srP ∧ vhP + wIdx * 9 < W ∧ vb + 9 < W ∧ row + 0 + 9 ≤ W ∧
    ss0 + 24 + 24 = vb + (84 + D * 20) := by
  dsimp only; omega

private lemma rp_vertSitesAndRow_run {w R A u : ℕ} {Dc wm wm0 : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w)
    {D nX P2 vEqP soP siP dsTP ddTP ssTP sdTP vTblP aTblP vhP vbP wIdx : ℕ}
    (G : rpGlob w D nX P2 wm0 vEqP soP siP dsTP ddTP ssTP sdTP vTblP aTblP vhP vbP)
    (hwI : wIdx < nX * D * P2)
    (hpre : ∀ x, 32 ≤ x → ¬ ((78 ≤ x ∧ x ≤ 99) ∨ (238 ≤ x ∧ x ≤ 252)) → x < vhP → wm x = wm0 x)
    (h78 : wm 78 = wIdx)
    (uF uT wF wT : Fin D → ℕ) (idxS idxD : Fin D → Fin D)
    (hvs :
      let iv := (wIdx / P2) % D; let g0 := ((wIdx / P2) / D * P2 + wIdx % P2) * 2
      let supB0 := nX * D * P2 + g0 * (4 * D); let vb := vbP + wIdx * (84 + D * 20)
      let omP := vb + 18; let imP := omP + (4 * D + 2); let srP := imP + (4 * D + 2)
      let ds0 := srP + 14; let ds1 := ds0 + 6 * D; let ss0 := ds1 + 6 * D
      wm 238 = iv ∧ wm 239 = g0 ∧ wm 240 = g0 + 1 ∧ wm 242 = vb ∧ wm 243 = omP ∧
      wm 244 = imP ∧ wm 245 = srP ∧ wm 246 = ds0 ∧ wm 247 = ds1 ∧ wm 248 = ss0 ∧
      wm 249 = ss0 + 24 ∧ wm 250 = (∑ k, uF k) + (∑ k, uT k) + (∑ k, wF k) + (∑ k, wT k) ∧
      wm 251 = supB0 ∧ wm 252 = supB0 + 4 * D)
    (hIS : ∀ k : Fin D, wm0 (dsTP + ((wIdx / P2) % D) * D + k.val) = (idxS k).val)
    (hID : ∀ k : Fin D, wm0 (ddTP + ((wIdx / P2) % D) * D + k.val) = (idxD k).val)
    (huF : ∀ k : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D
      (((wIdx / P2) / D * P2 + wIdx % P2) * 2) ((wIdx / P2) % D) k.val = uF k)
    (huT : ∀ k : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D
      (((wIdx / P2) / D * P2 + wIdx % P2) * 2 + 1) ((wIdx / P2) % D) k.val = uT k)
    (hwF : ∀ k : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D
      (((wIdx / P2) / D * P2 + wIdx % P2) * 2) k.val ((wIdx / P2) % D) = wF k)
    (hwT : ∀ k : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D
      (((wIdx / P2) / D * P2 + wIdx % P2) * 2 + 1) k.val ((wIdx / P2) % D) = wT k)
    (hMaps :
      let omP := vbP + wIdx * (84 + D * 20) + 18; let imP := omP + (4 * D + 2)
      let uW := (∑ k, uF k) + (∑ k, uT k)
      (∀ k : Fin D, wm (omP + (2 * D + 2) + 2 * k.val + 1) = finPrefixTake uF k.val) ∧
      (∀ k : Fin D, wm (omP + 2 + 2 * k.val + 1) = (∑ j, uF j) + finPrefixTake uT k.val) ∧
      (∀ k : Fin D, wm (imP + (2 * D + 2) + 2 * k.val + 1) = uW + finPrefixTake wF k.val) ∧
      (∀ k : Fin D, wm (imP + 2 + 2 * k.val + 1) =
        uW + (∑ j, wF j) + finPrefixTake wT k.val))
    (hB2F : (∑ k, uF (idxS k)) + (∑ k, wF (idxD k)) < 2 ^ w)
    (hB2T : (∑ k, uT (idxS k)) + (∑ k, wT (idxD k)) < 2 ^ w) :
    let iv := (wIdx / P2) % D; let g0 := ((wIdx / P2) / D * P2 + wIdx % P2) * 2
    let supB0 := nX * D * P2 + g0 * (4 * D); let vb := vbP + wIdx * (84 + D * 20)
    let omP := vb + 18; let imP := omP + (4 * D + 2); let srP := imP + (4 * D + 2)
    let ds0 := srP + 14; let ds1 := ds0 + 6 * D; let ss0 := ds1 + 6 * D
    let row := vhP + 9 * wIdx; let uW := (∑ k, uF k) + (∑ k, uT k)
    let ssE : Fin 4 → ℕ := fun r => wm0 (ssTP + iv * 4 + r.val)
    let sdE : Fin 4 → ℕ := fun r => wm0 (sdTP + iv * 4 + r.val)
    rpRun w R A u Dc (restPlanVertSitesAndRow D) (193 + 48 * D) wm
      (fun wm' =>
        (wm' row = 9 ∧ wm' (row + 1) = vb ∧ wm' (row + 2) = 9 ∧ wm' (row + 3) = vb + 9 ∧
          wm' (row + 4) = uW + (∑ k, wF k) + (∑ k, wT k) ∧ wm' (row + 5) = 2 ∧
          wm' (row + 6) = srP ∧ wm' (row + 7) = omP ∧ wm' (row + 8) = imP) ∧
        rpSiteMem wm' D srP ds0 ss0 g0 (wm0 (vEqP + iv)) supB0
          (fun h => finPrefixTake uF h.val) (fun i => uW + finPrefixTake wF i.val)
          idxS idxD (fun k => uF (idxS k)) (fun k => wF (idxD k)) ssE sdE ∧
        rpSiteMem wm' D (srP + 7) ds1 (ss0 + 24) (g0 + 1) (wm0 (vEqP + iv)) (supB0 + 4 * D)
          (fun h => (∑ j, uF j) + finPrefixTake uT h.val)
          (fun i => uW + (∑ j, wF j) + finPrefixTake wT i.val)
          idxS idxD (fun k => uT (idxS k)) (fun k => wT (idxD k)) ssE sdE ∧
        (∀ x, 32 ≤ x → ¬ (80 ≤ x ∧ x ≤ 99) → (x < row ∨ row + 9 ≤ x) →
          (x < srP ∨ vb + (84 + D * 20) ≤ x) → wm' x = wm x)) := by
  have h512 := rp_512 hw
  have h9h : 9 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  let numV := nX * D * P2; let numG := nX * P2 * 2
  let iv := (wIdx / P2) % D; let g0 := ((wIdx / P2) / D * P2 + wIdx % P2) * 2
  let supB0 := numV + g0 * (4 * D); let vb := vbP + wIdx * (84 + D * 20)
  let omP := vb + 18; let imP := omP + (4 * D + 2); let srP := imP + (4 * D + 2)
  let ds0 := srP + 14; let ds1 := ds0 + 6 * D; let ss0 := ds1 + 6 * D
  let row := vhP + 9 * wIdx
  let ssE : Fin 4 → ℕ := fun r => wm0 (ssTP + iv * 4 + r.val)
  let sdE : Fin 4 → ℕ := fun r => wm0 (sdTP + iv * 4 + r.val)
  have hiv : iv < D := Nat.mod_lt _ G.Dpos
  have hivD : iv * D + D ≤ D * D := by
    have := Nat.mul_le_mul_right D hiv; rwa [Nat.succ_mul] at this
  have hiv4 : iv * 4 + 4 ≤ 4 * D := by
    have := Nat.mul_le_mul_right 4 hiv; rw [Nat.succ_mul, Nat.mul_comm D 4] at this; exact this
  have hix : (wIdx / P2) / D < nX := Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hwI))
  have hig : wIdx % P2 < P2 := Nat.mod_lt _ G.P2pos
  have hg1 : g0 + 1 < numG := by
    have h1 : (wIdx / P2) / D * P2 + P2 ≤ nX * P2 := by
      have := Nat.mul_le_mul_right P2 hix; rwa [Nat.succ_mul] at this
    have h2 : (wIdx / P2) / D * P2 + wIdx % P2 < nX * P2 :=
      lt_of_lt_of_le (Nat.add_lt_add_left hig _) h1
    change _ * 2 + 1 < _ * 2; omega
  have hg0 : g0 < numG := Nat.lt_of_succ_lt hg1
  have hvb_end : vb + (84 + D * 20) ≤ vbP + numV * (84 + D * 20) := by
    have h1 : wIdx * (84 + D * 20) + (84 + D * 20) ≤ numV * (84 + D * 20) := by
      have := Nat.mul_le_mul_right (84 + D * 20) hwI; rwa [Nat.succ_mul] at this
    exact (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left h1 vbP)
  have hvh300 : 300 ≤ vhP := le_trans G.vEq_rg.1 (le_trans (Nat.le_add_right _ _) G.vEq_rg.2)
  have hvh_vb : vhP + 9 * numV ≤ vb := le_trans G.vh_le (Nat.le_add_right _ _)
  have hvbW : vb + (84 + D * 20) < 2 ^ w := lt_of_le_of_lt hvb_end G.vb_w
  obtain ⟨hvh_sr, hsr300, hom300, hom0, hom1, him300, him0, him1, hsr0, hds0, hss0w,
    hsr1, hds1, hss1w, hrow300, hrow_sr, hrow_mul_w, hvb9w, hrow9w, hss_end⟩ :=
    rp_vb_layout hvh300 hvh_vb hwI hvbW
  have hSB_le : supB0 + 4 * D + 4 * D < 2 ^ w := by
    have h1 := Nat.mul_le_mul_right (4 * D) (show g0 + 2 ≤ numG from hg1)
    rw [Nat.add_mul, Nat.two_mul] at h1
    have hsw : numV + numG * (4 * D) < 2 ^ w := G.sup_w
    exact lt_of_le_of_lt (by
      change numV + g0 * (4 * D) + 4 * D + 4 * D ≤ _
      rw [Nat.add_assoc numV, Nat.add_assoc numV, Nat.add_assoc (g0 * (4 * D))]
      exact Nat.add_le_add_left h1 numV) hsw
  have hSB_ok : ∀ k : Fin 4, supB0 + 4 * D + ssE k < 2 ^ w ∧ supB0 + 4 * D + sdE k < 2 ^ w :=
    fun k => by
      have hk4 : iv * 4 + k.val < 4 * D :=
        lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) hiv4
      have h1 : ssE k < 4 * D := by
        change wm0 (ssTP + iv * 4 + k.val) < 4 * D; rw [Nat.add_assoc]; exact G.ss_lt _ hk4
      have h2 : sdE k < 4 * D := by
        change wm0 (sdTP + iv * 4 + k.val) < 4 * D; rw [Nat.add_assoc]; exact G.sd_lt _ hk4
      exact ⟨lt_trans (Nat.add_lt_add_left h1 _) hSB_le,
        lt_trans (Nat.add_lt_add_left h2 _) hSB_le⟩
  have hSB_ok0 : ∀ k : Fin 4, supB0 + ssE k < 2 ^ w ∧ supB0 + sdE k < 2 ^ w := fun k =>
    ⟨lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right _ _) _) (hSB_ok k).1,
     lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right _ _) _) (hSB_ok k).2⟩
  rcases G.slots with ⟨s215, _, _, s220, s221, s222, s223, _, s226, _, s229, s233, _, _, _, _⟩
  rcases hvs with ⟨h238, h239, h240, h242, h243, h244, h245, h246, h247, h248, h249, h250,
    h251, h252⟩
  have hgs : ∀ s, 215 ≤ s → s ≤ 237 → wm s = wm0 s := fun s a b =>
    hpre s (le_trans (by decide) a)
      (fun h => by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega)
      (rp_slot_lt (lt_of_le_of_lt b (by decide)) hvh300)
  have hhm : ∀ x, 300 ≤ x → x < vhP → wm x = wm0 x := fun x a b =>
    hpre x (rp_300_32 a) (rp_300_nv a) b
  have hve_r := rp_rg_1d G.vEq_rg hiv
  dsimp only [restPlanVertSitesAndRow, mSeqList]
  refine rp_seq hw hwm (k1 := 91 + 24 * D) (k2 := 102 + 24 * D) (by
      rw [show 91 + 24 * D + (102 + 24 * D) = 193 + 48 * D by ring])
    (rp_callSite_run (numG := numG) hw hwm idxS idxD
      (fun h => finPrefixTake uF h.val)
      (fun i => (∑ k, uF k) + (∑ k, uT k) + finPrefixTake wF i.val)
      (fun k => uF (idxS k)) (fun k => wF (idxD k)) ssE sdE
      (by decide) (by decide) (by decide) (by decide) h239 h246 h248 h251
      ((hgs 215 (by decide) (by decide)).trans s215)
      ((hgs 220 (by decide) (by decide)).trans s220)
      ((hgs 221 (by decide) (by decide)).trans s221)
      ((hgs 222 (by decide) (by decide)).trans s222)
      ((hgs 223 (by decide) (by decide)).trans s223)
      ((hgs 226 (by decide) (by decide)).trans s226)
      ((hgs 229 (by decide) (by decide)).trans s229)
      h238 h243 h244 h245 hg0 hiv G.Dh G.DDh
      ⟨G.vEq_rg.1, le_trans G.vEq_rg.2 hvh_sr⟩
      ⟨G.ds_rg.1, le_trans G.ds_rg.2 hvh_sr⟩
      ⟨G.dd_rg.1, le_trans G.dd_rg.2 hvh_sr⟩
      ⟨G.ss_rg.1, le_trans G.ss_rg.2 hvh_sr⟩
      ⟨G.sd_rg.1, le_trans G.sd_rg.2 hvh_sr⟩
      ⟨G.at_rg.1, le_trans G.at_rg.2 hvh_sr⟩
      ⟨hom300, hom0⟩ ⟨him300, him0⟩ hsr0 hds0 hss0w
      (hhm _ hve_r.1 hve_r.2)
      (fun k => let r := rp_rg_2d G.ds_rg hivD k.isLt; (hhm _ r.1 r.2).trans (hIS k))
      (fun k => let r := rp_rg_2d G.dd_rg hivD k.isLt; (hhm _ r.1 r.2).trans (hID k))
      (fun k => let r := rp_rg_2d G.ss_rg hiv4 k.isLt; hhm _ r.1 r.2)
      (fun k => let r := rp_rg_2d G.sd_rg hiv4 k.isLt; hhm _ r.1 r.2)
      hMaps.1 hMaps.2.2.1
      (fun k => let r := rp_rg_arc G.at_rg hg0 hiv (idxS k).isLt
                (hhm _ r.1 r.2).trans (huF (idxS k)))
      (fun k => let r := rp_rg_arc G.at_rg hg0 (idxD k).isLt hiv
                (hhm _ r.1 r.2).trans (hwF (idxD k)))
      hB2F hSB_ok0)
    fun w1 hw1 ⟨hs0, f1⟩ => ?_
  have hsr_ds0 : srP ≤ ds0 := Nat.le_add_right _ _
  have hsr_ss0 : srP ≤ ss0 := le_trans hsr_ds0 (le_trans (Nat.le_add_right _ _) hds0)
  have hf1_lt : ∀ x, 32 ≤ x → ¬ (80 ≤ x ∧ x ≤ 99) → x < srP → w1 x = wm x :=
    fun x hx hs hlt => f1 x hx hs (Or.inl hlt)
      (Or.inl (lt_of_lt_of_le hlt hsr_ds0)) (Or.inl (lt_of_lt_of_le hlt hsr_ss0))
  have hhm1 : ∀ x, 300 ≤ x → x < vhP → w1 x = wm0 x := fun x a b =>
    (hf1_lt x (rp_300_32 a) (rp_300_n80 a) (lt_of_lt_of_le b hvh_sr)).trans (hhm x a b)
  have hgs1 : ∀ s, 215 ≤ s → s ≤ 252 → w1 s = wm s := fun s a b =>
    hf1_lt s (le_trans (by decide) a)
      (fun h => absurd (le_trans a h.2) (by decide))
      (rp_slot_lt (lt_of_le_of_lt b (by decide)) hsr300)
  have hmap_lt : ∀ {base : ℕ}, 300 ≤ base → base + 2 + 2 * D ≤ srP → ∀ k : Fin D,
      w1 (base + 2 + 2 * k.val + 1) = wm (base + 2 + 2 * k.val + 1) := fun {base} hb hle k => by
    have h3 : 300 ≤ base + 2 + 2 * k.val + 1 := le_trans hb (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    have h2 : 2 * k.val + 1 < 2 * D := by
      have := Nat.mul_le_mul_left 2 k.isLt; rw [Nat.mul_succ] at this; exact this
    refine hf1_lt _ (rp_300_32 h3) (rp_300_n80 h3) ?_
    rw [Nat.add_assoc (base + 2)]; exact lt_of_lt_of_le (Nat.add_lt_add_left h2 _) hle
  refine rp_seq hw hw1 (k1 := 91 + 24 * D) (k2 := 11) (by
      rw [show 91 + 24 * D + 11 = 102 + 24 * D by ring])
    (rp_callSite_run (numG := numG) hw hw1 idxS idxD
      (fun h => (∑ j, uF j) + finPrefixTake uT h.val)
      (fun i => (∑ k, uF k) + (∑ k, uT k) + (∑ j, wF j) + finPrefixTake wT i.val)
      (fun k => uT (idxS k)) (fun k => wT (idxD k)) ssE sdE
      (by decide) (by decide) (by decide) (by decide)
      ((hgs1 240 (by decide) (by decide)).trans h240)
      ((hgs1 247 (by decide) (by decide)).trans h247)
      ((hgs1 249 (by decide) (by decide)).trans h249)
      ((hgs1 252 (by decide) (by decide)).trans h252)
      ((hgs1 215 (by decide) (by decide)).trans ((hgs 215 (by decide) (by decide)).trans s215))
      ((hgs1 220 (by decide) (by decide)).trans ((hgs 220 (by decide) (by decide)).trans s220))
      ((hgs1 221 (by decide) (by decide)).trans ((hgs 221 (by decide) (by decide)).trans s221))
      ((hgs1 222 (by decide) (by decide)).trans ((hgs 222 (by decide) (by decide)).trans s222))
      ((hgs1 223 (by decide) (by decide)).trans ((hgs 223 (by decide) (by decide)).trans s223))
      ((hgs1 226 (by decide) (by decide)).trans ((hgs 226 (by decide) (by decide)).trans s226))
      ((hgs1 229 (by decide) (by decide)).trans ((hgs 229 (by decide) (by decide)).trans s229))
      ((hgs1 238 (by decide) (by decide)).trans h238)
      ((hgs1 243 (by decide) (by decide)).trans h243)
      ((hgs1 244 (by decide) (by decide)).trans h244)
      ((hgs1 245 (by decide) (by decide)).trans h245)
      hg1 hiv G.Dh G.DDh
      ⟨G.vEq_rg.1, le_trans G.vEq_rg.2 hvh_sr⟩
      ⟨G.ds_rg.1, le_trans G.ds_rg.2 hvh_sr⟩
      ⟨G.dd_rg.1, le_trans G.dd_rg.2 hvh_sr⟩
      ⟨G.ss_rg.1, le_trans G.ss_rg.2 hvh_sr⟩
      ⟨G.sd_rg.1, le_trans G.sd_rg.2 hvh_sr⟩
      ⟨G.at_rg.1, le_trans G.at_rg.2 hvh_sr⟩
      ⟨hom300, hom1⟩ ⟨him300, him1⟩ hsr1 hds1 hss1w
      (hhm1 _ hve_r.1 hve_r.2)
      (fun k => let r := rp_rg_2d G.ds_rg hivD k.isLt; (hhm1 _ r.1 r.2).trans (hIS k))
      (fun k => let r := rp_rg_2d G.dd_rg hivD k.isLt; (hhm1 _ r.1 r.2).trans (hID k))
      (fun k => let r := rp_rg_2d G.ss_rg hiv4 k.isLt; hhm1 _ r.1 r.2)
      (fun k => let r := rp_rg_2d G.sd_rg hiv4 k.isLt; hhm1 _ r.1 r.2)
      (fun k => (hmap_lt hom300 hom1 k).trans (hMaps.2.1 k))
      (fun k => (hmap_lt him300 him1 k).trans (hMaps.2.2.2 k))
      (fun k => let r := rp_rg_arc G.at_rg hg1 hiv (idxS k).isLt
                (hhm1 _ r.1 r.2).trans (huT (idxS k)))
      (fun k => let r := rp_rg_arc G.at_rg hg1 (idxD k).isLt hiv
                (hhm1 _ r.1 r.2).trans (hwT (idxD k)))
      hB2T hSB_ok)
    fun w2 hw2 ⟨hs1, f2⟩ => ?_
  have hsr_ds1 : srP ≤ ds1 := le_trans hsr_ds0 (Nat.le_add_right _ _)
  have hsr_ss1 : srP ≤ ss0 + 24 := le_trans hsr_ss0 (Nat.le_add_right _ _)
  have hs2 : ∀ s, 32 ≤ s → s < 294 → ¬ (80 ≤ s ∧ s ≤ 99) → w2 s = wm s := fun s a b c =>
    let hl : s < srP := rp_slot_lt (lt_trans b (by decide)) hsr300
    (f2 s a c (Or.inl (lt_of_lt_of_le hl (Nat.le_add_right _ _)))
      (Or.inl (lt_of_lt_of_le hl hsr_ds1)) (Or.inl (lt_of_lt_of_le hl hsr_ss1))).trans
      (hf1_lt s a c hl)
  refine rp_seq hw hw2 (k1 := 1) (k2 := 10) le_rfl
    (rp_a_add_mul_c hw hw2 94 233 78 9 (by decide) (by decide)
      ((hs2 233 (by decide) (by decide) (by decide)).trans
        ((hgs 233 (by decide) (by decide)).trans s233))
      ((hs2 78 (by decide) (by decide) (by decide)).trans h78) h9h hrow_mul_w)
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  rw [Nat.mul_comm wIdx 9] at v3
  refine rp_seq hw hw3 (k1 := 1) (k2 := 9) le_rfl
    (rp_a_add_c hw hw3 95 242 9 (by decide)
      ((f3 242 (by decide) (by decide)).trans
        ((hs2 242 (by decide) (by decide) (by decide)).trans h242)) hvb9w)
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have hs4 : ∀ s, 200 ≤ s → s < 294 → w4 s = wm s := fun s a b =>
    have h32 : 32 ≤ s := le_trans (by decide) a
    have h95 : s ≠ 95 := fun h => absurd (h ▸ a) (by decide)
    have h94 : s ≠ 94 := fun h => absurd (h ▸ a) (by decide)
    have hn80 : ¬ (80 ≤ s ∧ s ≤ 99) := fun h => absurd (le_trans a h.2) (by decide)
    (f4 s h32 h95).trans ((f3 s h32 h94).trans (hs2 s h32 b hn80))
  refine rp_mono (rp_storeRow_run hw 94 (by decide)
    [.inr 9, .inl 242, .inr 9, .inl 95, .inl 250, .inr 2, .inl 245, .inl 243, .inl 244]
    0 row w4 hw4 ((f4 94 (by decide) (by decide)).trans v3) hrow300 hrow9w rfl
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact trivial | exact lt_of_lt_of_le (by decide) h512)) le_rfl ?_
  intro w5 _ ⟨hv5, f5⟩
  have hf52 : ∀ x, srP ≤ x → w5 x = w2 x := fun x hx =>
    have h3 : 300 ≤ x := le_trans hsr300 hx
    (f5 x (rp_300_32 h3) (Or.inr (le_trans hrow_sr hx))).trans
      ((f4 x (rp_300_32 h3) (rp_300_ne h3 (by decide))).trans
        (f3 x (rp_300_32 h3) (rp_300_ne h3 (by decide))))
  have hds0_ds1 : ds0 + 6 * D = ds1 := rfl
  have hds1_ss0 : ds1 + 6 * D = ss0 := rfl
  refine ⟨⟨hv5 0 (by decide),
      (hv5 1 (by decide)).trans ((hs4 242 (by decide) (by decide)).trans h242),
      hv5 2 (by decide), (hv5 3 (by decide)).trans v4,
      (hv5 4 (by decide)).trans ((hs4 250 (by decide) (by decide)).trans h250),
      hv5 5 (by decide),
      (hv5 6 (by decide)).trans ((hs4 245 (by decide) (by decide)).trans h245),
      (hv5 7 (by decide)).trans ((hs4 243 (by decide) (by decide)).trans h243),
      (hv5 8 (by decide)).trans ((hs4 244 (by decide) (by decide)).trans h244)⟩,
    hs0.frame
      (fun x a b =>
        have h3 := le_trans hsr300 a
        (hf52 x a).trans (f2 x (rp_300_32 h3) (rp_300_n80 h3) (Or.inl b)
          (Or.inl (lt_of_lt_of_le b (le_trans hsr0 (Nat.le_add_right _ _))))
          (Or.inl (lt_of_lt_of_le b (le_trans hsr0
            (le_trans (Nat.le_add_right _ _) (le_trans hds0 (Nat.le_add_right _ _))))))))
      (fun x a b =>
        have h3 := le_trans hsr300 (le_trans hsr_ds0 a)
        (hf52 x (le_trans hsr_ds0 a)).trans (f2 x (rp_300_32 h3) (rp_300_n80 h3)
          (Or.inr a) (Or.inl (hds0_ds1 ▸ b))
          (Or.inl (lt_of_lt_of_le b (le_trans hds0 (Nat.le_add_right _ _))))))
      (fun x a b =>
        have h3 := le_trans hsr300 (le_trans hsr_ss0 a)
        (hf52 x (le_trans hsr_ss0 a)).trans (f2 x (rp_300_32 h3) (rp_300_n80 h3)
          (Or.inr (le_trans (Nat.le_add_right _ _) (le_trans hds0 a)))
          (Or.inr (hds1_ss0 ▸ a)) (Or.inl b))),
    hs1.frame (fun x a _ => hf52 x (le_trans (Nat.le_add_right _ _) a))
      (fun x a _ => hf52 x (le_trans hsr_ds1 a))
      (fun x a _ => hf52 x (le_trans hsr_ss1 a)),
    fun x hx hs hr hb => by
      have h95 : x ≠ 95 := fun h => hs (h ▸ by decide)
      have h94 : x ≠ 94 := fun h => hs (h ▸ by decide)
      have hf2x : w2 x = w1 x := by
        rcases hb with hlt | hge
        · exact f2 x hx hs (Or.inl (lt_of_lt_of_le hlt (Nat.le_add_right _ _)))
            (Or.inl (lt_of_lt_of_le hlt hsr_ds1)) (Or.inl (lt_of_lt_of_le hlt hsr_ss1))
        · have hge' : ss0 + 24 + 24 ≤ x := hss_end.le.trans hge
          exact f2 x hx hs
            (Or.inr (le_trans hsr1 (le_trans (Nat.le_add_right _ _)
              (le_trans hds1 (le_trans (Nat.le_add_right _ _) hge')))))
            (Or.inr (le_trans hds1 (le_trans (Nat.le_add_right _ _) hge')))
            (Or.inr hge')
      have hf1x : w1 x = wm x := by
        rcases hb with hlt | hge
        · exact hf1_lt x hx hs hlt
        · have hge' : ss0 + 24 ≤ x := le_trans (Nat.le_add_right _ _) (hss_end.le.trans hge)
          exact f1 x hx hs
            (Or.inr (le_trans hsr0 (le_trans (Nat.le_add_right _ _)
              (le_trans hds0 (le_trans (Nat.le_add_right _ _) hge')))))
            (Or.inr (le_trans hds0 (le_trans (Nat.le_add_right _ _) hge')))
            (Or.inr hge')
      exact (f5 x hx hr).trans ((f4 x hx h95).trans ((f3 x hx h94).trans (hf2x.trans hf1x)))⟩

private lemma rp_vertBody_run {w R A u : ℕ} {Dc wk wm0 : ℕ → ℕ} (hw : 9 ≤ w)
    (hwk : ∀ x, wk x < 2 ^ w)
    {D nX P2 vEqP soP siP dsTP ddTP ssTP sdTP vTblP aTblP vhP vbP k : ℕ}
    (G : rpGlob w D nX P2 wm0 vEqP soP siP dsTP ddTP ssTP sdTP vTblP aTblP vhP vbP)
    (hk : k < nX * D * P2) (hki : wk 78 = k)
    (hpre0 : ∀ x, 32 ≤ x → ¬ ((78 ≤ x ∧ x ≤ 99) ∨ (238 ≤ x ∧ x ≤ 252)) → x < vhP →
      wk x = wm0 x)
    (hUWk :
      let iv := (k / P2) % D; let g0 := ((k / P2) / D * P2 + k % P2) * 2
      (∑ h : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D g0 iv h.val) +
      (∑ h : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D (g0 + 1) iv h.val) +
      (∑ i : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D g0 i.val iv) +
      (∑ i : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D (g0 + 1) i.val iv) < 2 ^ w)
    (hB2k :
      let iv := (k / P2) % D; let g0 := ((k / P2) / D * P2 + k % P2) * 2
      (∑ j : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D g0 iv (wm0 (dsTP + iv * D + j.val))) +
      (∑ j : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D g0 (wm0 (ddTP + iv * D + j.val)) iv) <
        2 ^ w ∧
      (∑ j : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D (g0 + 1) iv
        (wm0 (dsTP + iv * D + j.val))) +
      (∑ j : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D (g0 + 1)
        (wm0 (ddTP + iv * D + j.val)) iv) < 2 ^ w) :
    rpRun w R A u Dc (restPlanVertBody D) (305 + 80 * D) wk
      (fun w5 =>
        rpVertSpec G w5 k ∧
        (∀ x, 32 ≤ x → ¬ ((80 ≤ x ∧ x ≤ 99) ∨ (238 ≤ x ∧ x ≤ 252)) →
          (x < vhP + 9 * k ∨ vhP + 9 * k + 9 ≤ x) →
          (x < vbP + k * (84 + D * 20) ∨ vbP + k * (84 + D * 20) + (84 + D * 20) ≤ x) →
          w5 x = wk x)) := by
  let numV := nX * D * P2; let numG := nX * P2 * 2; let vbS := 84 + D * 20
  let iv := (k / P2) % D; let g0 := ((k / P2) / D * P2 + k % P2) * 2
  let supB0 := numV + g0 * (4 * D); let vb := vbP + k * vbS
  let srP := vb + 18 + (4 * D + 2) + (4 * D + 2)
  have hvh300 : 300 ≤ vhP := le_trans G.vEq_rg.1 (le_trans (Nat.le_add_right _ _) G.vEq_rg.2)
  have hvh_vb : vhP + 9 * numV ≤ vb := le_trans G.vh_le (Nat.le_add_right _ _)
  have hvh_le_vb : vhP ≤ vb := le_trans (Nat.le_add_right _ _) hvh_vb
  have hvb300 : 300 ≤ vb := le_trans hvh300 hvh_le_vb
  have hvb_end : vb + vbS ≤ vbP + numV * vbS := by
    have h1 : k * vbS + vbS ≤ numV * vbS := by
      have := Nat.mul_le_mul_right vbS hk; rwa [Nat.succ_mul] at this
    exact (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left h1 vbP)
  have hvbW : vb + vbS < 2 ^ w := lt_of_le_of_lt hvb_end G.vb_w
  have hsr_le : srP ≤ vb + vbS := by
    change vb + 18 + (4 * D + 2) + (4 * D + 2) ≤ vb + (84 + D * 20)
    exact (by intro a d; omega :
      ∀ a d : ℕ, a + 18 + (4 * d + 2) + (4 * d + 2) ≤ a + (84 + d * 20)) vb D
  have hvb18_w : vb + 18 < 2 ^ w := lt_of_le_of_lt
    (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hsr_le) hvbW
  have hsr_w : srP < 2 ^ w := lt_of_le_of_lt hsr_le hvbW
  have hvh_w : vhP < 2 ^ w := lt_of_le_of_lt (le_trans hvh_le_vb (Nat.le_add_right _ _)) hvbW
  have hrow_vb : vhP + 9 * k + 9 ≤ vb := by
    have h1 : 9 * k + 9 ≤ 9 * numV := by
      have := Nat.mul_le_mul_left 9 hk; rwa [Nat.mul_succ] at this
    exact ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left h1 vhP)).trans hvh_vb
  obtain ⟨hin300, hinLt⟩ := G.inP_rg k hk
  have hiv : iv < D := Nat.mod_lt _ G.Dpos
  have hiv4 : iv * 4 + 4 ≤ 4 * D := by
    have := Nat.mul_le_mul_right 4 hiv; rw [Nat.succ_mul, Nat.mul_comm D 4] at this; exact this
  have hix : (k / P2) / D < nX := Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk))
  have hig : k % P2 < P2 := Nat.mod_lt _ G.P2pos
  have hg1 : g0 + 1 < numG := by
    have h1 : (k / P2) / D * P2 + P2 ≤ nX * P2 := by
      have := Nat.mul_le_mul_right P2 hix; rwa [Nat.succ_mul] at this
    have h2 : (k / P2) / D * P2 + k % P2 < nX * P2 :=
      lt_of_lt_of_le (Nat.add_lt_add_left hig _) h1
    exact (by intro a b h; omega : ∀ a b : ℕ, a < b → a * 2 + 1 < b * 2) _ _ h2
  have hg0 : g0 < numG := Nat.lt_of_succ_lt hg1
  have hSB_le : supB0 + 4 * D + 4 * D < 2 ^ w := by
    have h1 := Nat.mul_le_mul_right (4 * D) (show g0 + 2 ≤ numG from hg1)
    rw [Nat.add_mul, Nat.two_mul] at h1
    refine lt_of_le_of_lt ?_ G.sup_w
    change numV + g0 * (4 * D) + 4 * D + 4 * D ≤ numV + numG * (4 * D)
    rw [Nat.add_assoc numV, Nat.add_assoc numV, Nat.add_assoc (g0 * (4 * D))]
    exact Nat.add_le_add_left h1 numV
  have hvt_k : 300 ≤ vTblP + 5 * k + 4 ∧ vTblP + 5 * k + 4 < vhP := by
    have h1 : 5 * k + 4 < 5 * numV := by
      have := Nat.mul_le_mul_left 5 hk; rw [Nat.mul_succ] at this; exact this
    have r := rp_rg_1d G.vt_rg h1
    rwa [← Nat.add_assoc] at r
  rcases G.slots with ⟨_, s216, s217, _, _, _, _, s224, s226, s228, s229, _, s234, s235,
    s236, s237⟩
  have hsl0 : ∀ s, 32 ≤ s → s < 300 → ¬ ((78 ≤ s ∧ s ≤ 99) ∨ (238 ≤ s ∧ s ≤ 252)) →
      wk s = wm0 s := fun s a b c => hpre0 s a c (rp_slot_lt b hvh300)
  dsimp only [restPlanVertBody, mSeqList]
  refine rp_seq hw hwk (k1 := 12) (k2 := 293 + 80 * D)
    (by rw [show 12 + (293 + 80 * D) = 305 + 80 * D by ring])
    (rp_vertSetupA_run hw hwk hki
      ((hsl0 224 (by decide) (by decide) (by decide)).trans s224)
      ((hsl0 226 (by decide) (by decide) (by decide)).trans s226)
      ((hsl0 228 (by decide) (by decide) (by decide)).trans s228)
      hk G.Dpos G.P2pos G.Dh G.D4h G.nVh G.nGh G.sup_w G.vt_rg.1
      (lt_of_le_of_lt G.vt_rg.2 hvh_w)
      (hpre0 _ (rp_300_32 hvt_k.1) (rp_300_nv hvt_k.1) hvt_k.2)
      hin300 (hpre0 _ (rp_300_32 hin300) (rp_300_nv hin300) hinLt))
    fun w1 hw1 ⟨a238, a239, a240, a241, a251, a252, f1⟩ => ?_
  change w1 238 = iv at a238; change w1 239 = g0 at a239; change w1 240 = g0 + 1 at a240
  change w1 251 = supB0 at a251; change w1 252 = supB0 + 4 * D at a252
  refine rp_seq hw hw1 (k1 := 8) (k2 := 285 + 80 * D)
    (by rw [show 8 + (285 + 80 * D) = 293 + 80 * D by ring])
    (rp_vertSetupB_run hw hw1
      ((f1 78 (by decide) (by decide)).trans hki)
      ((f1 234 (by decide) (by decide)).trans
        ((hsl0 234 (by decide) (by decide) (by decide)).trans s234))
      ((f1 235 (by decide) (by decide)).trans
        ((hsl0 235 (by decide) (by decide) (by decide)).trans s235))
      ((f1 236 (by decide) (by decide)).trans
        ((hsl0 236 (by decide) (by decide) (by decide)).trans s236))
      ((f1 237 (by decide) (by decide)).trans
        ((hsl0 237 (by decide) (by decide) (by decide)).trans s237)) G.vbh hvbW)
    fun w2 hw2 ⟨b242, b243, b244, b245, b246, b247, b248, b249, f2⟩ => ?_
  change w2 242 = vb at b242; change w2 243 = vb + 18 at b243
  change w2 244 = vb + 18 + (4 * D + 2) at b244; change w2 245 = srP at b245
  have hnf1 : ∀ {x}, ¬ ((80 ≤ x ∧ x ≤ 99) ∨ (238 ≤ x ∧ x ≤ 252)) →
      ¬ ((94 ≤ x ∧ x ≤ 97) ∨ (238 ≤ x ∧ x ≤ 241) ∨ x = 251 ∨ x = 252) :=
    fun hs h => hs (by rcases h with ⟨a, b⟩ | ⟨a, b⟩ | rfl | rfl <;>
      first | exact Or.inl ⟨le_trans (by decide) a, le_trans b (by decide)⟩
            | exact Or.inr ⟨a, le_trans b (by decide)⟩
            | exact Or.inr (by decide))
  have hnf2 : ∀ {x}, ¬ ((80 ≤ x ∧ x ≤ 99) ∨ (238 ≤ x ∧ x ≤ 252)) →
      ¬ (242 ≤ x ∧ x ≤ 249) :=
    fun hs h => hs (Or.inr ⟨le_trans (by decide) h.1, le_trans h.2 (by decide)⟩)
  have hnv_80 : ∀ {x}, ¬ ((78 ≤ x ∧ x ≤ 99) ∨ (238 ≤ x ∧ x ≤ 252)) →
      ¬ ((80 ≤ x ∧ x ≤ 99) ∨ (238 ≤ x ∧ x ≤ 252)) :=
    fun hs h => hs (h.imp (fun p => ⟨le_trans (by decide) p.1, p.2⟩) id)
  have hpre2 : ∀ x, 32 ≤ x → ¬ ((78 ≤ x ∧ x ≤ 99) ∨ (238 ≤ x ∧ x ≤ 252)) → x < vhP →
      w2 x = wm0 x := fun x hx hs hlt =>
    (f2 x hx (hnf2 (hnv_80 hs))).trans ((f1 x hx (hnf1 (hnv_80 hs))).trans (hpre0 x hx hs hlt))
  have h78_2 : w2 78 = k := (f2 78 (by decide) (by decide)).trans
    ((f1 78 (by decide) (by decide)).trans hki)
  refine rp_seq hw hw2 (k1 := 66) (k2 := 219 + 80 * D)
    (by rw [show 66 + (219 + 80 * D) = 285 + 80 * D by ring])
    (rp_vertSlots_run hw hw2
      (fun r => wm0 (soP + iv * 4 + r.val)) (fun r => wm0 (siP + iv * 4 + r.val))
      h78_2 ((hpre2 216 (by decide) (by decide) (rp_slot_lt (by decide) hvh300)).trans s216)
      ((hpre2 217 (by decide) (by decide) (rp_slot_lt (by decide) hvh300)).trans s217)
      ((f2 238 (by decide) (by decide)).trans a238)
      ((f2 241 (by decide) (by decide)).trans a241) b242
      ((f2 251 (by decide) (by decide)).trans a251)
      ((f2 252 (by decide) (by decide)).trans a252)
      hiv ⟨G.so_rg.1, le_trans G.so_rg.2 hvh_le_vb⟩
      ⟨G.si_rg.1, le_trans G.si_rg.2 hvh_le_vb⟩ hvb18_w
      (fun r => let q := rp_rg_2d G.so_rg hiv4 r.isLt
                hpre2 _ (rp_300_32 q.1) (rp_300_nv q.1) q.2)
      (fun r => let q := rp_rg_2d G.si_rg hiv4 r.isLt
                hpre2 _ (rp_300_32 q.1) (rp_300_nv q.1) q.2)
      (fun r => by
        have hr4 : iv * 4 + r.val < 4 * D :=
          lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _) hiv4
        have h1 : wm0 (soP + iv * 4 + r.val) < 4 * D := by
          rw [Nat.add_assoc]; exact G.so_lt _ hr4
        have h2 : wm0 (siP + iv * 4 + r.val) < 4 * D := by
          rw [Nat.add_assoc]; exact G.si_lt _ hr4
        exact ⟨lt_trans (Nat.add_lt_add_left h1 _) hSB_le,
          lt_trans (Nat.add_lt_add_left h2 _) hSB_le⟩))
    fun w3 hw3 ⟨hoS, hiS, f3⟩ => ?_
  have hpre3 : ∀ x, 32 ≤ x → ¬ ((78 ≤ x ∧ x ≤ 99) ∨ (238 ≤ x ∧ x ≤ 252)) → x < vhP →
      w3 x = wm0 x := fun x hx hs hlt =>
    (f3 x hx (fun h => hnv_80 hs (Or.inl h))
      (Or.inl (lt_of_lt_of_le hlt hvh_le_vb))).trans (hpre2 x hx hs hlt)
  have hs3 : ∀ s, 238 ≤ s → s ≤ 252 → w3 s = w2 s := fun s a b =>
    f3 s (le_trans (by decide) a)
      (fun h => absurd (le_trans a h.2) (by decide))
      (Or.inl (rp_slot_lt (lt_of_le_of_lt b (by decide)) hvb300))
  let uF : Fin D → ℕ := fun h => rpArcWd wm0 aTblP numV D g0 iv h.val
  let uT : Fin D → ℕ := fun h => rpArcWd wm0 aTblP numV D (g0 + 1) iv h.val
  let wF : Fin D → ℕ := fun i => rpArcWd wm0 aTblP numV D g0 i.val iv
  let wT : Fin D → ℕ := fun i => rpArcWd wm0 aTblP numV D (g0 + 1) i.val iv
  have h78_3 : w3 78 = k :=
    (f3 78 (by decide) (by decide) (Or.inl (rp_slot_lt (by decide) hvb300))).trans h78_2
  refine rp_seq hw hw3 (k1 := 26 + 32 * D) (k2 := 193 + 48 * D)
    (by rw [show 26 + 32 * D + (193 + 48 * D) = 219 + 80 * D by ring])
    (rp_vertMaps_run hw hw3 uF uT wF wT h78_3
      ((hpre3 226 (by decide) (by decide) (rp_slot_lt (by decide) hvh300)).trans s226)
      ((hpre3 229 (by decide) (by decide) (rp_slot_lt (by decide) hvh300)).trans s229)
      ((hs3 238 (by decide) (by decide)).trans ((f2 238 (by decide) (by decide)).trans a238))
      ((hs3 239 (by decide) (by decide)).trans ((f2 239 (by decide) (by decide)).trans a239))
      ((hs3 240 (by decide) (by decide)).trans ((f2 240 (by decide) (by decide)).trans a240))
      ((hs3 241 (by decide) (by decide)).trans ((f2 241 (by decide) (by decide)).trans a241))
      ((hs3 243 (by decide) (by decide)).trans b243)
      ((hs3 244 (by decide) (by decide)).trans b244)
      hg1 hiv G.Dh G.DDh
      ⟨G.at_rg.1, le_trans G.at_rg.2 (le_trans hvh_le_vb (Nat.le_add_right _ _))⟩ hsr_w
      (fun h => let q := rp_rg_arc G.at_rg hg0 hiv h.isLt
                hpre3 _ (rp_300_32 q.1) (rp_300_nv q.1) q.2)
      (fun h => let q := rp_rg_arc G.at_rg hg1 hiv h.isLt
                hpre3 _ (rp_300_32 q.1) (rp_300_nv q.1) q.2)
      (fun i => let q := rp_rg_arc G.at_rg hg0 i.isLt hiv
                hpre3 _ (rp_300_32 q.1) (rp_300_nv q.1) q.2)
      (fun i => let q := rp_rg_arc G.at_rg hg1 i.isLt hiv
                hpre3 _ (rp_300_32 q.1) (rp_300_nv q.1) q.2)
      hUWk)
    fun w4 hw4 ⟨c250, hoM, hiM, f4⟩ => ?_
  have hvb18_300 : 300 ≤ vb + 18 := le_trans hvb300 (Nat.le_add_right _ _)
  have hs4 : ∀ s, 238 ≤ s → s ≤ 252 → s ≠ 250 → w4 s = w2 s := fun s a b c =>
    (f4 s (le_trans (by decide) a)
      (fun h => h.elim (fun p => absurd (le_trans a p.2) (by decide)) c)
      (Or.inl (rp_slot_lt (lt_of_le_of_lt b (by decide)) hvb18_300))).trans (hs3 s a b)
  have hivD : ∀ j : Fin D, iv * D + j.val < D * D := fun j =>
    lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
      (by have := Nat.mul_le_mul_right D hiv; rwa [Nat.succ_mul] at this)
  let idxS : Fin D → Fin D := fun j => ⟨wm0 (dsTP + iv * D + j.val),
    by rw [Nat.add_assoc]; exact G.ds_lt _ (hivD j)⟩
  let idxD : Fin D → Fin D := fun j => ⟨wm0 (ddTP + iv * D + j.val),
    by rw [Nat.add_assoc]; exact G.dd_lt _ (hivD j)⟩
  refine rp_mono (rp_vertSitesAndRow_run hw hw4 G hk
    (fun x hx hs hlt => (f4 x hx
      (fun h => hnv_80 hs (h.imp id (fun (he : x = 250) => by subst he; decide)))
      (Or.inl (lt_of_lt_of_le hlt (le_trans hvh_le_vb (Nat.le_add_right _ _))))).trans
      (hpre3 x hx hs hlt))
    ((f4 78 (by decide) (by decide) (Or.inl (rp_slot_lt (by decide) hvb18_300))).trans h78_3)
    uF uT wF wT idxS idxD
    ⟨(hs4 238 (by decide) (by decide) (by decide)).trans
        ((f2 238 (by decide) (by decide)).trans a238),
      (hs4 239 (by decide) (by decide) (by decide)).trans
        ((f2 239 (by decide) (by decide)).trans a239),
      (hs4 240 (by decide) (by decide) (by decide)).trans
        ((f2 240 (by decide) (by decide)).trans a240),
      (hs4 242 (by decide) (by decide) (by decide)).trans b242,
      (hs4 243 (by decide) (by decide) (by decide)).trans b243,
      (hs4 244 (by decide) (by decide) (by decide)).trans b244,
      (hs4 245 (by decide) (by decide) (by decide)).trans b245,
      (hs4 246 (by decide) (by decide) (by decide)).trans b246,
      (hs4 247 (by decide) (by decide) (by decide)).trans b247,
      (hs4 248 (by decide) (by decide) (by decide)).trans b248,
      (hs4 249 (by decide) (by decide) (by decide)).trans b249, c250,
      (hs4 251 (by decide) (by decide) (by decide)).trans
        ((f2 251 (by decide) (by decide)).trans a251),
      (hs4 252 (by decide) (by decide) (by decide)).trans
        ((f2 252 (by decide) (by decide)).trans a252)⟩
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    ⟨fun j => (hoM.2.2.1 j).2, fun j => (hoM.2.2.2 j).2,
      fun j => (hiM.2.2.1 j).2, fun j => (hiM.2.2.2 j).2⟩
    hB2k.1 hB2k.2) le_rfl ?_
  intro w5 _ ⟨hhdr, hs0, hs1, f5⟩
  have hvb_sr : vb ≤ srP :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hvb18_sr : vb + 18 ≤ srP := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hf54 : ∀ x, vb ≤ x → x < srP → w5 x = w4 x := fun x a b =>
    have h3 := le_trans hvb300 a
    f5 x (rp_300_32 h3) (rp_300_n80 h3) (Or.inr (le_trans hrow_vb a)) (Or.inl b)
  have hf53 : ∀ x, vb ≤ x → x < vb + 18 → w5 x = w3 x := fun x a b =>
    have h3 := le_trans hvb300 a
    (hf54 x a (lt_of_lt_of_le b hvb18_sr)).trans
      (f4 x (rp_300_32 h3)
        (fun h => h.elim (rp_300_n80 h3) (rp_300_ne h3 (by decide))) (Or.inl b))
  have hslot : ∀ (off : ℕ) (r : Fin 4), off + 4 ≤ 18 →
      w5 (vb + off + r.val) = w3 (vb + off + r.val) := fun off r ho =>
    hf53 _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (by
        rw [Nat.add_assoc]
        exact Nat.add_lt_add_left (lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _) ho) vb)
  have hmp : ∀ (base off : ℕ), vb ≤ base → base + off + 2 * D ≤ srP → ∀ j : Fin D,
      w5 (base + off + 2 * j.val) = w4 (base + off + 2 * j.val) ∧
      w5 (base + off + 2 * j.val + 1) = w4 (base + off + 2 * j.val + 1) :=
    fun base off hb hle j => by
      have h2 : 2 * j.val + 1 < 2 * D := by
        have := Nat.mul_le_mul_left 2 j.isLt; rw [Nat.mul_succ] at this; exact this
      have hlo : vb ≤ base + off + 2 * j.val :=
        le_trans hb (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hhi : base + off + 2 * j.val + 1 < srP := by
        rw [Nat.add_assoc (base + off)]; exact lt_of_lt_of_le (Nat.add_lt_add_left h2 _) hle
      exact ⟨hf54 _ hlo (Nat.lt_of_succ_lt hhi),
        hf54 _ (le_trans hlo (Nat.le_add_right _ _)) hhi⟩
  have hmb : ∀ base, vb ≤ base → base + (4 * D + 2) ≤ srP →
      base + (2 * D + 2) + 2 * D ≤ srP ∧ base + 2 + 2 * D ≤ srP ∧ base + 1 < srP :=
    fun base _ h => (by intro b d s hs; omega : ∀ b d s : ℕ, b + (4 * d + 2) ≤ s →
      b + (2 * d + 2) + 2 * d ≤ s ∧ b + 2 + 2 * d ≤ s ∧ b + 1 < s) base D srP h
  have hom_b := hmb (vb + 18) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have him_b := hmb (vb + 18 + (4 * D + 2))
    (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) le_rfl
  refine ⟨⟨hhdr,
      ⟨(hf53 _ le_rfl (Nat.lt_add_of_pos_right (by decide))).trans hoS.1, fun r =>
        ⟨(hslot 1 r (by decide)).trans (hoS.2 r).1, (hslot 5 r (by decide)).trans (hoS.2 r).2⟩⟩,
      ⟨(hf53 _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (by decide) vb)).trans hiS.1, fun r =>
        ⟨(hslot 10 r (by decide)).trans (hiS.2 r).1, (hslot 14 r (by decide)).trans (hiS.2 r).2⟩⟩,
      ⟨(hf54 _ (Nat.le_add_right _ _) (Nat.lt_of_succ_lt hom_b.2.2)).trans hoM.1,
        (hf54 _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hom_b.2.2).trans hoM.2.1,
        fun j => let q := hmp _ _ (Nat.le_add_right _ _) hom_b.1 j
                 ⟨q.1.trans (hoM.2.2.1 j).1, q.2.trans (hoM.2.2.1 j).2⟩,
        fun j => let q := hmp _ _ (Nat.le_add_right _ _) hom_b.2.1 j
                 ⟨q.1.trans (hoM.2.2.2 j).1, q.2.trans (hoM.2.2.2 j).2⟩⟩,
      ⟨(hf54 _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
          (Nat.lt_of_succ_lt him_b.2.2)).trans hiM.1,
        (hf54 _ (le_trans (Nat.le_add_right _ _)
          (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) him_b.2.2).trans hiM.2.1,
        fun j => let q := hmp _ _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
                   him_b.1 j
                 ⟨q.1.trans (hiM.2.2.1 j).1, q.2.trans (hiM.2.2.1 j).2⟩,
        fun j => let q := hmp _ _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
                   him_b.2.1 j
                 ⟨q.1.trans (hiM.2.2.2 j).1, q.2.trans (hiM.2.2.2 j).2⟩⟩,
      hs0, hs1⟩,
    fun x hx hs hr hb =>
      (f5 x hx (fun h => hs (Or.inl h)) hr
        (hb.imp (fun h => lt_of_lt_of_le h hvb_sr) id)).trans <|
      (f4 x hx (fun h => hs (h.imp id (fun (he : x = 250) => by subst he; decide)))
        (hb.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right vb 18))
          (fun h => le_trans hsr_le h))).trans <|
      (f3 x hx (fun h => hs (Or.inl h))
        (hb.imp id (fun h => le_trans (le_trans hvb18_sr hsr_le) h))).trans <|
      (f2 x hx (hnf2 hs)).trans (f1 x hx (hnf1 hs))⟩

private lemma rp_buildVerts_run {w R A u : ℕ} {Dc wm0 : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm0 x < 2 ^ w)
    {D nX P2 vEqP soP siP dsTP ddTP ssTP sdTP vTblP aTblP vhP vbP : ℕ}
    (G : rpGlob w D nX P2 wm0 vEqP soP siP dsTP ddTP ssTP sdTP vTblP aTblP vhP vbP)
    (hUW : ∀ k < nX * D * P2,
      let iv := (k / P2) % D; let g0 := ((k / P2) / D * P2 + k % P2) * 2
      (∑ h : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D g0 iv h.val) +
      (∑ h : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D (g0 + 1) iv h.val) +
      (∑ i : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D g0 i.val iv) +
      (∑ i : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D (g0 + 1) i.val iv) < 2 ^ w)
    (hB2 : ∀ k < nX * D * P2,
      let iv := (k / P2) % D; let g0 := ((k / P2) / D * P2 + k % P2) * 2
      (∑ j : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D g0 iv (wm0 (dsTP + iv * D + j.val))) +
      (∑ j : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D g0 (wm0 (ddTP + iv * D + j.val)) iv) <
        2 ^ w ∧
      (∑ j : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D (g0 + 1) iv
        (wm0 (dsTP + iv * D + j.val))) +
      (∑ j : Fin D, rpArcWd wm0 aTblP (nX * D * P2) D (g0 + 1)
        (wm0 (ddTP + iv * D + j.val)) iv) < 2 ^ w) :
    rpRun w R A u Dc (restPlanBuildVerts D) (1 + nX * D * P2 * (306 + 80 * D)) wm0
      (fun wm' =>
        (∀ k < nX * D * P2, rpVertSpec G wm' k) ∧
        (∀ x, 32 ≤ x → ¬ ((78 ≤ x ∧ x ≤ 99) ∨ (238 ≤ x ∧ x ≤ 252)) →
          (x < vhP ∨ vhP + 9 * (nX * D * P2) ≤ x) →
          (x < vbP ∨ vbP + nX * D * P2 * (84 + D * 20) ≤ x) → wm' x = wm0 x)) := by
  let numV := nX * D * P2; let vbS := 84 + D * 20
  have hvh300 : 300 ≤ vhP := le_trans G.vEq_rg.1 (le_trans (Nat.le_add_right _ _) G.vEq_rg.2)
  have hvb300 : 300 ≤ vbP := le_trans hvh300 (le_trans (Nat.le_add_right _ _) G.vh_le)
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k w' =>
    (∀ k' < k, rpVertSpec G w' k') ∧
    (∀ x, 32 ≤ x → ¬ ((78 ≤ x ∧ x ≤ 99) ∨ (238 ≤ x ∧ x ≤ 252)) →
      (x < vhP ∨ vhP + 9 * k ≤ x) → (x < vbP ∨ vbP + k * vbS ≤ x) → w' x = wm0 x)
  have h226_0 : wm0 226 = numV := G.slots.2.2.2.2.2.2.2.2.1
  refine rp_mono (rp_for_v hw hwm 78 79 226 numV (by decide) (by decide) (by decide)
    (by decide) (by decide) h226_0 (restPlanVertBody D) (rp_vertBody_nso D) (305 + 80 * D)
    Inv ?_ ?_ ?_)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1) (fun _ _ h => h)
  · intro k u1 u2 heq ⟨hA, hF⟩
    refine ⟨fun k' hk' => (hA k' hk').frame
        (fun x a _ => (heq x (by omega) (by omega) (by omega)).symm)
        (fun x a _ => (heq x (by omega) (by omega) (by omega)).symm),
      fun x hx hs r1 r2 => (heq x hx (by omega) (by omega)).symm.trans (hF x hx hs r1 r2)⟩
  · exact ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
  · intro k wk hk hwk hki hkb ⟨hAk, hFk⟩
    have hpre0 : ∀ x, 32 ≤ x → ¬ ((78 ≤ x ∧ x ≤ 99) ∨ (238 ≤ x ∧ x ≤ 252)) → x < vhP →
        wk x = wm0 x := fun x hx hs hlt => hFk x hx hs (Or.inl hlt)
      (Or.inl (lt_of_lt_of_le hlt (le_trans (Nat.le_add_right _ _) G.vh_le)))
    refine rp_mono (rp_vertBody_run hw hwk G hk hki hpre0 (hUW k hk) (hB2 k hk)) le_rfl ?_
    intro w5 _ ⟨hspec, hf5k⟩
    have hvh_le : vhP + 9 * numV ≤ vbP := G.vh_le
    refine ⟨(hf5k 78 (by decide) (by decide) (Or.inl (by omega)) (Or.inl (by omega))).trans hki,
      (hf5k 79 (by decide) (by decide) (Or.inl (by omega)) (Or.inl (by omega))).trans hkb,
      fun k' hk' => ?_, fun x hx hs r1 r2 => ?_⟩
    · by_cases heq : k' = k
      · exact heq ▸ hspec
      · have hlt_vb : k' * (84 + D * 20) + (84 + D * 20) ≤ k * (84 + D * 20) := by
          have := Nat.mul_le_mul_right (84 + D * 20) (show k' + 1 ≤ k by omega)
          rwa [Nat.add_mul, Nat.one_mul] at this
        exact (hAk k' (by omega)).frame
          (fun x a b => hf5k x (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)))
          (fun x a b => hf5k x (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega)))
    · change x < vbP ∨ vbP + (k + 1) * (84 + D * 20) ≤ x at r2
      rw [Nat.add_mul, Nat.one_mul] at r2
      exact (hf5k x hx (by omega) (by omega) (by omega)).trans
        (hFk x hx hs (by omega) (by change x < vbP ∨ vbP + k * (84 + D * 20) ≤ x; omega))

end RestPlanVertRun

/-! ### Part 2d: Bridging `rpVertMem` to `SubstPlanMem` and `evalMemStmt_hBuildRestPlan` -/

section RestPlanMain

private lemma rp_sum_incDemSrc_eq {D : ℕ} (Dg : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D)
    (f : Fin D → ℕ) :
    ∑ j : Fin D, f ((incDemSrc (deg4_matrix_net Dg hD) v₀)[j.val]'(by
      rw [rp_incDemSrc_len Dg hD v₀]; exact j.isLt)).2 = ∑ h : Fin D, f h := by
  let N := deg4_matrix_net Dg hD
  have hl : (incDemSrc N v₀).length = D := rp_incDemSrc_len Dg hD v₀
  have hpref := rp_take_sum_eq_finPrefixTake (fun i : N.I => f i.2) (incDemSrc N v₀) hl
    (fun j => f ((incDemSrc N v₀)[j.val]'(j.isLt.trans_eq hl.symm)).2) (fun _ _ => rfl) D le_rfl
  have htk : (incDemSrc N v₀).take D = incDemSrc N v₀ := List.take_of_length_le (le_of_eq hl)
  exact (finPrefixTake_full _).symm.trans (hpref.symm.trans
    ((congrArg (fun l => (l.map fun i : N.I => f i.2).sum) htk).trans
      (rp_segTotal_incDemSrc Dg hD v₀ (fun i => f i.2))))

private lemma rp_sum_incDemDst_eq {D : ℕ} (Dg : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D)
    (f : Fin D → ℕ) :
    ∑ j : Fin D, f ((incDemDst (deg4_matrix_net Dg hD) v₀)[j.val]'(by
      rw [rp_incDemDst_len Dg hD v₀]; exact j.isLt)).1 = ∑ i : Fin D, f i := by
  let N := deg4_matrix_net Dg hD
  have hl : (incDemDst N v₀).length = D := rp_incDemDst_len Dg hD v₀
  have hpref := rp_take_sum_eq_finPrefixTake (fun i : N.I => f i.1) (incDemDst N v₀) hl
    (fun j => f ((incDemDst N v₀)[j.val]'(j.isLt.trans_eq hl.symm)).1) (fun _ _ => rfl) D le_rfl
  have htk : (incDemDst N v₀).take D = incDemDst N v₀ := List.take_of_length_le (le_of_eq hl)
  exact (finPrefixTake_full _).symm.trans (hpref.symm.trans
    ((congrArg (fun l => (l.map fun i : N.I => f i.1).sum) htk).trans
      (rp_segTotal_incDemDst Dg hD v₀ (fun i => f i.1))))

private lemma rp_slotList_ok {wm : ℕ → ℕ} {m base first supB0 D : ℕ}
    {α : Type*} (L : List (Fin m)) (es : List α) (ef : α → ℕ) (eArr : Fin 4 → ℕ)
    (hes : es.length = 4)
    (hmap : L.map Fin.val = [first] ++
      (es.map (fun e => supB0 + ef e) ++ es.map (fun e => supB0 + 4 * D + ef e)))
    (he : ∀ r : Fin 4, eArr r = ef (es[r.val]'(r.isLt.trans_eq hes.symm)))
    (h0 : wm base = first)
    (hr : ∀ r : Fin 4, wm (base + 1 + r.val) = supB0 + eArr r ∧
      wm (base + 5 + r.val) = supB0 + 4 * D + eArr r) :
    L.length = 9 ∧ ∀ j : Fin L.length, wm (base + j.val) = L[j.val].val := by
  have hlen : L.length = 9 := by
    have h := congrArg List.length hmap
    simp only [List.length_map, List.length_append, List.length_singleton, hes] at h
    omega
  refine ⟨hlen, fun j => ?_⟩
  have hj : j.val < 9 := j.isLt.trans_eq hlen
  have hget : L[j.val].val = ([first] ++
      (es.map (fun e => supB0 + ef e) ++ es.map (fun e => supB0 + 4 * D + ef e)))[j.val]'(by
        simp only [List.length_append, List.length_singleton, List.length_map, hes]; omega) := by
    have h1 : (L.map Fin.val)[j.val]'(by rw [List.length_map]; exact j.isLt) = L[j.val].val :=
      List.getElem_map _
    exact h1.symm.trans (by simp only [hmap])
  rw [hget]
  by_cases hj0 : j.val = 0
  · simp only [hj0, Nat.add_zero, List.singleton_append, List.getElem_cons_zero]
    exact h0
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_singleton]
    by_cases hj5 : j.val < 5
    · let r : Fin 4 := ⟨j.val - 1, by omega⟩
      rw [List.getElem_append_left (by simp [hes]; omega), List.getElem_map]
      rw [show base + j.val = base + 1 + r.val by dsimp only [r]; omega, (hr r).1, he r]
    · let r : Fin 4 := ⟨j.val - 5, by omega⟩
      rw [List.getElem_append_right (by simp [hes]; omega)]
      simp only [List.length_map, hes, List.getElem_map]
      rw [show base + j.val = base + 5 + r.val by dsimp only [r]; omega, (hr r).2, he r]
      exact congrArg (fun x => supB0 + 4 * D + ef x) (by congr 1)

private lemma rp_site_ok_of_mem {wm : ℕ → ℕ} {D : ℕ} (Dg : Deg4Graph D) (hD : 0 < D)
    (v₀ : Fin D) {sRow dsP ssP planEnd gIdx gVal vEqV supB : ℕ}
    {uRel wRel fS fD : Fin D → ℕ} {idxS idxD : Fin D → Fin D} {ssE sdE : Fin 4 → ℕ}
    (aγ demSrcTgt demDstTgt : (deg4_matrix_net Dg hD).I → ℕ)
    (supArcVal : (deg4_matrix_net Dg hD).E → ℕ)
    (hS : rpSiteMem wm D sRow dsP ssP gIdx vEqV supB uRel wRel idxS idxD fS fD ssE sdE)
    (hds : 300 ≤ dsP ∧ dsP + 6 * D ≤ planEnd)
    (hss : 300 ≤ ssP ∧ ssP + 24 ≤ planEnd)
    (hg : gIdx = gVal)
    (hvEq : vEqV = (Fintype.equivFin (deg4_matrix_net Dg hD).V v₀).val)
    (hIS : ∀ k : Fin D,
      idxS k = ((incDemSrc (deg4_matrix_net Dg hD) v₀)[k.val]'(by
        rw [rp_incDemSrc_len Dg hD v₀]; exact k.isLt)).2)
    (hID : ∀ k : Fin D,
      idxD k = ((incDemDst (deg4_matrix_net Dg hD) v₀)[k.val]'(by
        rw [rp_incDemDst_len Dg hD v₀]; exact k.isLt)).1)
    (hfS : ∀ k : Fin D,
      aγ ((incDemSrc (deg4_matrix_net Dg hD) v₀)[k.val]'(by
        rw [rp_incDemSrc_len Dg hD v₀]; exact k.isLt)) = fS k)
    (hfD : ∀ k : Fin D,
      aγ ((incDemDst (deg4_matrix_net Dg hD) v₀)[k.val]'(by
        rw [rp_incDemDst_len Dg hD v₀]; exact k.isLt)) = fD k)
    (hTgtS : ∀ i : (deg4_matrix_net Dg hD).I,
      (deg4_matrix_net Dg hD).demSrc i = v₀ → demSrcTgt i = uRel i.2)
    (hTgtD : ∀ i : (deg4_matrix_net Dg hD).I,
      (deg4_matrix_net Dg hD).demDst i = v₀ → demDstTgt i = wRel i.1)
    (hSS : ∀ r : Fin 4,
      ssE r = (eIdx (deg4_matrix_net Dg hD)
        ((incSupSrc (deg4_matrix_net Dg hD) v₀)[r.val]'(by
          rw [rp_incSupSrc_len Dg hD v₀]; exact r.isLt))).val)
    (hSD : ∀ r : Fin 4,
      sdE r = (eIdx (deg4_matrix_net Dg hD)
        ((incSupDst (deg4_matrix_net Dg hD) v₀)[r.val]'(by
          rw [rp_incSupDst_len Dg hD v₀]; exact r.isLt))).val)
    (hSA : ∀ e : (deg4_matrix_net Dg hD).E,
      supArcVal e = supB + (eIdx (deg4_matrix_net Dg hD) e).val) :
    let N := deg4_matrix_net Dg hD
    let b1 := segTotal aγ (incDemSrc N v₀)
    let b2 := b1 + segTotal aγ (incDemDst N v₀)
    let demSlices :=
      segSliceMap 0 aγ demSrcTgt (incDemSrc N v₀) ++
      segSliceMap b1 aγ demDstTgt (incDemDst N v₀)
    let supSegList :=
      (incSupSrc N v₀).map (fun e => ((eIdx N e).val, supArcVal e, 0)) ++
      (incSupDst N v₀).map (fun e => ((eIdx N e).val, supArcVal e, 1))
    wm sRow = gVal ∧
    wm (sRow + 1) = (Fintype.equivFin N.V v₀).val ∧
    wm (sRow + 2) = demSlices.length ∧
    300 ≤ wm (sRow + 3) ∧ wm (sRow + 3) + 3 * demSlices.length ≤ planEnd ∧
    (∀ k : Fin demSlices.length,
      let s := demSlices[k.val]'k.isLt
      let q := wm (sRow + 3) + 3 * k.val
      wm q = s.srcOff ∧ wm (q + 1) = s.dstOff ∧ wm (q + 2) = s.len) ∧
    wm (sRow + 4) = supSegList.length ∧
    300 ≤ wm (sRow + 5) ∧ wm (sRow + 5) + 3 * supSegList.length ≤ planEnd ∧
    (∀ k : Fin supSegList.length,
      let t := supSegList[k.val]'k.isLt
      let q := wm (sRow + 5) + 3 * k.val
      wm q = t.1 ∧ wm (q + 1) = t.2.1 ∧ wm (q + 2) = t.2.2) ∧
    wm (sRow + 6) = b2 := by
  intro N b1 b2 demSlices supSegList
  rcases hS.hdr with ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩
  have hlDS : (incDemSrc N v₀).length = D := rp_incDemSrc_len Dg hD v₀
  have hlDD : (incDemDst N v₀).length = D := rp_incDemDst_len Dg hD v₀
  have hlSS : (incSupSrc N v₀).length = 4 := rp_incSupSrc_len Dg hD v₀
  have hlSD : (incSupDst N v₀).length = 4 := rp_incSupDst_len Dg hD v₀
  have hL1 : (segSliceMap 0 aγ demSrcTgt (incDemSrc N v₀)).length = D :=
    (segSliceMap_length _ _ _ _).trans hlDS
  have hL2 : (segSliceMap b1 aγ demDstTgt (incDemDst N v₀)).length = D :=
    (segSliceMap_length _ _ _ _).trans hlDD
  have hDL : demSlices.length = 2 * D := by
    dsimp only [demSlices]; rw [List.length_append, hL1, hL2]; omega
  have hM1 : ((incSupSrc N v₀).map fun e => ((eIdx N e).val, supArcVal e, 0)).length = 4 :=
    (List.length_map _).trans hlSS
  have hM2 : ((incSupDst N v₀).map fun e => ((eIdx N e).val, supArcVal e, 1)).length = 4 :=
    (List.length_map _).trans hlSD
  have hSL : supSegList.length = 8 := by
    dsimp only [supSegList]; rw [List.length_append, hM1, hM2]
  have hprefS := rp_take_sum_eq_finPrefixTake aγ (incDemSrc N v₀) hlDS fS
    (fun k hk => hfS ⟨k, hk⟩)
  have hprefD := rp_take_sum_eq_finPrefixTake aγ (incDemDst N v₀) hlDD fD
    (fun k hk => hfD ⟨k, hk⟩)
  have hb1 : b1 = ∑ k : Fin D, fS k :=
    (congrArg (fun l => (l.map aγ).sum)
      (List.take_of_length_le (le_of_eq hlDS)).symm).trans
      ((hprefS D le_rfl).trans (finPrefixTake_full fS))
  have hbD : segTotal aγ (incDemDst N v₀) = ∑ k : Fin D, fD k :=
    (congrArg (fun l => (l.map aγ).sum)
      (List.take_of_length_le (le_of_eq hlDD)).symm).trans
      ((hprefD D le_rfl).trans (finPrefixTake_full fD))
  refine ⟨hr0.trans hg, hr1.trans hvEq, hr2.trans hDL.symm,
    by rw [hr3]; exact hds.1, by rw [hr3, hDL]; omega, ?_,
    hr4.trans hSL.symm, by rw [hr5]; exact hss.1, by rw [hr5, hSL]; omega, ?_,
    by rw [hr6]; change _ = b1 + segTotal aγ (incDemDst N v₀); rw [hb1, hbD]⟩
  · intro k
    have hk2 : k.val < 2 * D := k.isLt.trans_eq hDL
    dsimp only [demSlices]
    rw [hr3]
    by_cases hk : k.val < D
    · have hk' : k.val < (incDemSrc N v₀).length := hk.trans_eq hlDS.symm
      have hs : (segSliceMap 0 aγ demSrcTgt (incDemSrc N v₀) ++
          segSliceMap b1 aγ demDstTgt (incDemDst N v₀))[k.val]'k.isLt =
          ⟨0 + (((incDemSrc N v₀).take k.val).map aγ).sum,
            demSrcTgt ((incDemSrc N v₀)[k.val]'hk'), aγ ((incDemSrc N v₀)[k.val]'hk')⟩ :=
        (List.getElem_append_left (by omega)).trans
          (rp_segSliceMap_getElem aγ demSrcTgt (incDemSrc N v₀) 0 k.val hk')
      rw [hs]
      dsimp only
      obtain ⟨d0, d1, d2⟩ := hS.ds0 ⟨k.val, hk⟩
      have hmem := (mem_incDemSrc N v₀ _).mp (List.getElem_mem hk')
      exact ⟨d0.trans ((hprefS k.val (Nat.le_of_lt hk)).symm.trans (Nat.zero_add _).symm),
        d1.trans ((congrArg uRel (hIS ⟨k.val, hk⟩)).trans (hTgtS _ hmem).symm),
        d2.trans (hfS ⟨k.val, hk⟩).symm⟩
    · let j : Fin D := ⟨k.val - D, by omega⟩
      have hj' : j.val < (incDemDst N v₀).length := j.isLt.trans_eq hlDD.symm
      have hs : (segSliceMap 0 aγ demSrcTgt (incDemSrc N v₀) ++
          segSliceMap b1 aγ demDstTgt (incDemDst N v₀))[k.val]'k.isLt =
          ⟨b1 + (((incDemDst N v₀).take j.val).map aγ).sum,
            demDstTgt ((incDemDst N v₀)[j.val]'hj'), aγ ((incDemDst N v₀)[j.val]'hj')⟩ := by
        refine (List.getElem_append_right (by omega)).trans ?_
        simp only [hL1]
        exact rp_segSliceMap_getElem aγ demDstTgt (incDemDst N v₀) b1 j.val hj'
      rw [hs, show dsP + 3 * k.val = dsP + 3 * D + 3 * j.val by dsimp only [j]; omega]
      dsimp only
      obtain ⟨d0, d1, d2⟩ := hS.ds1 j
      have hmem := (mem_incDemDst N v₀ _).mp (List.getElem_mem hj')
      exact ⟨d0.trans (by rw [hb1, hprefD j.val (Nat.le_of_lt j.isLt)]),
        d1.trans ((congrArg wRel (hID j)).trans (hTgtD _ hmem).symm),
        d2.trans (hfD j).symm⟩
  · intro k
    have hk8 : k.val < 8 := k.isLt.trans_eq hSL
    dsimp only [supSegList]
    rw [hr5]
    by_cases hk : k.val < 4
    · have hk' : k.val < (incSupSrc N v₀).length := hk.trans_eq hlSS.symm
      have ht : (((incSupSrc N v₀).map fun e => ((eIdx N e).val, supArcVal e, 0)) ++
          ((incSupDst N v₀).map fun e => ((eIdx N e).val, supArcVal e, 1)))[k.val]'k.isLt =
          ((eIdx N ((incSupSrc N v₀)[k.val]'hk')).val,
            supArcVal ((incSupSrc N v₀)[k.val]'hk'), 0) :=
        (List.getElem_append_left (by omega)).trans (List.getElem_map _)
      rw [ht]
      obtain ⟨s0, s1, s2⟩ := hS.ss0 ⟨k.val, hk⟩
      exact ⟨s0.trans (hSS ⟨k.val, hk⟩),
        s1.trans ((congrArg (supB + ·) (hSS ⟨k.val, hk⟩)).trans (hSA _).symm), s2⟩
    · let r : Fin 4 := ⟨k.val - 4, by omega⟩
      have hr' : r.val < (incSupDst N v₀).length := r.isLt.trans_eq hlSD.symm
      have ht : (((incSupSrc N v₀).map fun e => ((eIdx N e).val, supArcVal e, 0)) ++
          ((incSupDst N v₀).map fun e => ((eIdx N e).val, supArcVal e, 1)))[k.val]'k.isLt =
          ((eIdx N ((incSupDst N v₀)[r.val]'hr')).val,
            supArcVal ((incSupDst N v₀)[r.val]'hr'), 1) := by
        refine (List.getElem_append_right (by omega)).trans ?_
        simp only [hM1]
        exact List.getElem_map _
      rw [ht, show ssP + 3 * k.val = ssP + 12 + 3 * r.val by dsimp only [r]; omega]
      obtain ⟨s0, s1, s2⟩ := hS.ss1 r
      exact ⟨s0.trans (hSD r),
        s1.trans ((congrArg (supB + ·) (hSD r)).trans (hSA _).symm), s2⟩

private lemma rp_vert_ok_of_mem (Rd : RestorationData) (b : Rd.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net Rd.Dg Rd.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Rd.Dg Rd.d_pos) a H' C₀)
    {nX : ℕ} (eX : Fin nX ≃ Rd.G.X)
    {wm : ℕ → ℕ} {row vb planEnd inExt g0 supB0 vEqV : ℕ}
    {soE siE ssE sdE : Fin 4 → ℕ} {idxS idxD : Fin Rd.G.d → Fin Rd.G.d}
    {uF uT wF wT : Fin Rd.G.d → ℕ}
    (wIdx : Fin (nX * Rd.G.d * 2 ^ Rd.L'))
    (hV : rpVertMem wm Rd.G.d row vb wIdx.val inExt g0 supB0 vEqV
      soE siE ssE sdE idxS idxD uF uT wF wT)
    (hvb : 300 ≤ vb ∧ vb + (84 + Rd.G.d * 20) ≤ planEnd)
    (hg0 : g0 = ((eX.symm (restNPosEquiv Rd eX wIdx).1.1).val * 2 ^ Rd.L' +
      (finVecEquiv Rd.L' (restNPosEquiv Rd eX wIdx).2).val) * 2)
    (hsupB0 : supB0 = nX * Rd.G.d * 2 ^ Rd.L' + g0 * (4 * Rd.G.d))
    (hinExt : inExt = ((restNPosEquiv Rd eX).symm (Rd.inExt (restNPosEquiv Rd eX wIdx))).val)
    (hvEq : vEqV = (Fintype.equivFin (deg4_matrix_net Rd.Dg Rd.d_pos).V
      (restNPosEquiv Rd eX wIdx).1.2).val)
    (hSO : ∀ r : Fin 4, soE r = (eIdx (deg4_matrix_net Rd.Dg Rd.d_pos)
      ((restPlanSupOutEdges Rd.Dg Rd.d_pos (restNPosEquiv Rd eX wIdx).1.2)[r.val]'(by
        rw [rp_supOutEdges_len]; exact r.isLt))).val)
    (hSI : ∀ r : Fin 4, siE r = (eIdx (deg4_matrix_net Rd.Dg Rd.d_pos)
      ((restPlanSupInEdges Rd.Dg Rd.d_pos (restNPosEquiv Rd eX wIdx).1.2)[r.val]'(by
        rw [rp_supInEdges_len]; exact r.isLt))).val)
    (hSS : ∀ r : Fin 4, ssE r = (eIdx (deg4_matrix_net Rd.Dg Rd.d_pos)
      ((incSupSrc (deg4_matrix_net Rd.Dg Rd.d_pos) (restNPosEquiv Rd eX wIdx).1.2)[r.val]'(by
        rw [rp_incSupSrc_len]; exact r.isLt))).val)
    (hSD : ∀ r : Fin 4, sdE r = (eIdx (deg4_matrix_net Rd.Dg Rd.d_pos)
      ((incSupDst (deg4_matrix_net Rd.Dg Rd.d_pos) (restNPosEquiv Rd eX wIdx).1.2)[r.val]'(by
        rw [rp_incSupDst_len]; exact r.isLt))).val)
    (hIS : ∀ k : Fin Rd.G.d, idxS k =
      ((incDemSrc (deg4_matrix_net Rd.Dg Rd.d_pos) (restNPosEquiv Rd eX wIdx).1.2)[k.val]'(by
        rw [rp_incDemSrc_len]; exact k.isLt)).2)
    (hID : ∀ k : Fin Rd.G.d, idxD k =
      ((incDemDst (deg4_matrix_net Rd.Dg Rd.d_pos) (restNPosEquiv Rd eX wIdx).1.2)[k.val]'(by
        rw [rp_incDemDst_len]; exact k.isLt)).1)
    (huF : ∀ h : Fin Rd.G.d,
      let p := restNPosEquiv Rd eX wIdx
      uF h = Rd.tieWd (Rd.zeroSt b) (false, (p.1.1, p.2)) p.1.2 h)
    (huT : ∀ h : Fin Rd.G.d,
      let p := restNPosEquiv Rd eX wIdx
      uT h = Rd.tieWd (Rd.zeroSt b) (true, (p.1.1, p.2)) p.1.2 h)
    (hwF : ∀ i : Fin Rd.G.d,
      let p := restNPosEquiv Rd eX wIdx
      wF i = Rd.tieWd (Rd.zeroSt b) (false, (p.1.1, p.2)) i p.1.2)
    (hwT : ∀ i : Fin Rd.G.d,
      let p := restNPosEquiv Rd eX wIdx
      wT i = Rd.tieWd (Rd.zeroSt b) (true, (p.1.1, p.2)) i p.1.2) :
    let N := deg4_matrix_net Rd.Dg Rd.d_pos
    let a : Rd.TieGrp → N.I → ℕ := fun γ ih => Rd.tieWd (Rd.zeroSt b) γ ih.1 ih.2
    let L := familyLocal fun γ => Rz' (a γ)
    let S := canonTieSlots Rd b
    let P := Rd.tiePl b Rz'
    let cND := restTieNonDemEquiv Rd b Rz' eX
    let cΓ := restTieGrpEquiv' Rd eX
    let p := restNPosEquiv Rd eX wIdx
    let cA' := substArcEquiv (N := N) cND cΓ
    let supOut := canonRestSupOut Rd b Rz'
    let supIn := canonRestSupIn Rd b Rz'
    let demU := canonRestDemU Rd b Rz'
    let demW := canonRestDemW Rd b Rz'
    let sites := canonRestSites Rd b Rz'
    let outSlotsL :=
      (substNonDemOutList S P p).map (fun e => cA'.symm (.inl e.1)) ++
      (supOut p).map (fun e => cA'.symm (.inr e.1))
    let inSlotsL :=
      (substNonDemInList S P p).map (fun e => cA'.symm (.inl e.1)) ++
      (supIn p).map (fun e => cA'.symm (.inr e.1))
    let uW_p := ∑ k : Fin (demU p).length, L.a ((demU p)[k.val]'k.isLt).1
    let wW_p := ∑ k : Fin (demW p).length, L.a ((demW p)[k.val]'k.isLt).1
    let uEquiv := listMemEquiv (demU p) (canonRestDemU_nodup Rd b Rz' p)
      (canonRestDemU_mem Rd b Rz' p)
    let wEquiv := listMemEquiv (demW p) (canonRestDemW_nodup Rd b Rz' p)
      (canonRestDemW_mem Rd b Rz' p)
    let uRel : {i : L.I // P.site (L.demSrc i) = p} → ℕ := fun i =>
      finPrefixOff (fun k : Fin (demU p).length => L.a ((demU p)[k.val]'k.isLt).1)
        (uEquiv.symm i)
    let wRel : {i : L.I // P.site (L.demDst i) = p} → ℕ := fun i =>
      uW_p + finPrefixOff (fun k : Fin (demW p).length => L.a ((demW p)[k.val]'k.isLt).1)
        (wEquiv.symm i)
    wm row = outSlotsL.length ∧
    300 ≤ wm (row + 1) ∧ wm (row + 1) + outSlotsL.length ≤ planEnd ∧
    (∀ j : Fin outSlotsL.length, wm (wm (row + 1) + j.val) = outSlotsL[j.val].val) ∧
    wm (row + 2) = inSlotsL.length ∧
    300 ≤ wm (row + 3) ∧ wm (row + 3) + inSlotsL.length ≤ planEnd ∧
    (∀ j : Fin inSlotsL.length, wm (wm (row + 3) + j.val) = inSlotsL[j.val].val) ∧
    wm (row + 4) = uW_p + wW_p ∧
    wm (row + 5) = (sites p).length ∧
    300 ≤ wm (row + 6) ∧ wm (row + 6) + 7 * (sites p).length ≤ planEnd ∧
    (∀ sIdx : Fin (sites p).length,
      let v := (sites p)[sIdx.val]'sIdx.isLt
      let γ := v.1.1; let v₀ := v.1.2
      let sRow := wm (row + 6) + 7 * sIdx.val
      let demSrcTgt : N.I → ℕ := fun i =>
        if h : N.demSrc i = v₀ then
          uRel ⟨⟨γ, i⟩, (congrArg P.site (congrArg (Sigma.mk γ) h)).trans v.2⟩
        else 0
      let demDstTgt : N.I → ℕ := fun i =>
        if h : N.demDst i = v₀ then
          wRel ⟨⟨γ, i⟩, (congrArg P.site (congrArg (Sigma.mk γ) h)).trans v.2⟩
        else 0
      let b1 := segTotal (a γ) (incDemSrc N v₀)
      let b2 := b1 + segTotal (a γ) (incDemDst N v₀)
      let demSlices :=
        segSliceMap 0 (a γ) demSrcTgt (incDemSrc N v₀) ++
        segSliceMap b1 (a γ) demDstTgt (incDemDst N v₀)
      let supSegList :=
        (incSupSrc N v₀).map (fun e =>
          ((eIdx N e).val, (cA'.symm (.inr ⟨γ, e⟩)).val, 0)) ++
        (incSupDst N v₀).map (fun e =>
          ((eIdx N e).val, (cA'.symm (.inr ⟨γ, e⟩)).val, 1))
      wm sRow = (cΓ.symm γ).val ∧
      wm (sRow + 1) = (Fintype.equivFin N.V v₀).val ∧
      wm (sRow + 2) = demSlices.length ∧
      300 ≤ wm (sRow + 3) ∧ wm (sRow + 3) + 3 * demSlices.length ≤ planEnd ∧
      (∀ k : Fin demSlices.length,
        let s := demSlices[k.val]'k.isLt
        let q := wm (sRow + 3) + 3 * k.val
        wm q = s.srcOff ∧ wm (q + 1) = s.dstOff ∧ wm (q + 2) = s.len) ∧
      wm (sRow + 4) = supSegList.length ∧
      300 ≤ wm (sRow + 5) ∧ wm (sRow + 5) + 3 * supSegList.length ≤ planEnd ∧
      (∀ k : Fin supSegList.length,
        let t := supSegList[k.val]'k.isLt
        let q := wm (sRow + 5) + 3 * k.val
        wm q = t.1 ∧ wm (q + 1) = t.2.1 ∧ wm (q + 2) = t.2.2) ∧
      wm (sRow + 6) = b2) ∧
    300 ≤ wm (row + 7) ∧ wm (row + 7) + 2 * S.outDeg p ≤ planEnd ∧
    (∀ j : Fin (S.outDeg p),
      let e := S.outSlots p j
      let q := wm (row + 7) + 2 * j.val
      if h : ∃ i : L.I, P.arcOf i = e.1 then
        let i := h.choose
        let hsite : P.site (L.demSrc i) = p :=
          (P.site_demSrc i).trans (by
            change (Rd.tieShape b).src (P.arcOf i) = p; rw [h.choose_spec]; exact e.2)
        wm q = 1 ∧ wm (q + 1) = uRel ⟨i, hsite⟩
      else
        wm q = 0 ∧ wm (q + 1) = (cA'.symm (.inl ⟨e.1, h⟩)).val) ∧
    300 ≤ wm (row + 8) ∧ wm (row + 8) + 2 * S.inDeg p ≤ planEnd ∧
    (∀ j : Fin (S.inDeg p),
      let e := S.inSlots p j
      let q := wm (row + 8) + 2 * j.val
      if h : ∃ i : L.I, P.arcOf i = e.1 then
        let i := h.choose
        let hsite : P.site (L.demDst i) = p :=
          (P.site_demDst i).trans (by
            change (Rd.tieShape b).dst (P.arcOf i) = p; rw [h.choose_spec]; exact e.2)
        wm q = 1 ∧ wm (q + 1) = wRel ⟨i, hsite⟩
      else
        wm q = 0 ∧ wm (q + 1) = (cA'.symm (.inl ⟨e.1, h⟩)).val) := by
  intro N a L S P cND cΓ p cA' supOut supIn demU demW sites outSlotsL inSlotsL
    uW_p wW_p uEquiv wEquiv uRel wRel
  let D := Rd.G.d
  let cV := restNPosEquiv Rd eX
  let omP := vb + 18; let imP := omP + (4 * D + 2); let srP := imP + (4 * D + 2)
  rcases hV with ⟨⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8⟩, hoS, hiS, hoM, hiM, hs0, hs1⟩
  change wm (row + 6) = srP at hr6
  change wm (row + 7) = omP at hr7
  change wm (row + 8) = imP at hr8
  have hvb' : 300 ≤ vb ∧ vb + (84 + D * 20) ≤ planEnd := hvb
  have hg0' : g0 = ((eX.symm p.1.1).val * 2 ^ Rd.L' + (finVecEquiv Rd.L' p.2).val) * 2 := hg0
  have hsupB0' : supB0 = nX * D * 2 ^ Rd.L' + g0 * (4 * D) := hsupB0
  have hcE : Fintype.card N.E = 4 * D := restPlan_card_E Rd.Dg Rd.d_pos
  have hsupB1 : nX * D * 2 ^ Rd.L' + (g0 + 1) * (4 * D) = supB0 + 4 * D := by
    rw [Nat.add_mul, Nat.one_mul, hsupB0', Nat.add_assoc]
  have hbase0 : nX * D * 2 ^ Rd.L' + g0 * Fintype.card N.E = supB0 := by
    rw [hcE, hsupB0']
  have hbase1 : nX * D * 2 ^ Rd.L' + (g0 + 1) * Fintype.card N.E = supB0 + 4 * D := by
    rw [hcE, hsupB1]
  have hinl_val : ∀ (q : Rd.NPos) (hq : ¬ ∃ i, P.arcOf i = Sum.inl q),
      (cA'.symm (.inl ⟨Sum.inl q, hq⟩)).val = (cV.symm q).val := fun q hq =>
    substArcEquiv_symm_inl (N := N) cND cΓ ⟨Sum.inl q, hq⟩
  have hcVp : (cV.symm p).val = wIdx.val := congrArg Fin.val (cV.symm_apply_apply wIdx)
  obtain ⟨houtLen, houtOk⟩ := rp_slotList_ok outSlotsL
    (restPlanSupOutEdges Rd.Dg Rd.d_pos p.1.2) (fun e => (eIdx N e).val) soE
    (rp_supOutEdges_len Rd.Dg Rd.d_pos p.1.2) (by
      dsimp only [outSlotsL, supOut, S, P]
      rw [List.map_append, List.map_map, List.map_map, rp_substNonDemOut_eq Rd b Rz' p]
      refine congrArg₂ List.append ?_ ?_
      · exact congrArg (· :: []) ((hinl_val p _).trans hcVp)
      · have hm := rp_supOut_map_val Rd b Rz' eX p
        dsimp only at hm
        refine hm.trans (congrArg₂ List.append (List.map_congr_left fun e _ => ?_)
          (List.map_congr_left fun e _ => ?_))
        · exact congrArg (· + (eIdx N e).val)
            ((congrArg (fun g => nX * D * 2 ^ Rd.L' + g * Fintype.card N.E) hg0'.symm).trans
              hbase0)
        · exact congrArg (· + (eIdx N e).val)
            ((congrArg (fun g => nX * D * 2 ^ Rd.L' + (g + 1) * Fintype.card N.E) hg0'.symm).trans
              hbase1))
    hSO hoS.1 hoS.2
  obtain ⟨hinLen, hinOk⟩ := rp_slotList_ok inSlotsL
    (restPlanSupInEdges Rd.Dg Rd.d_pos p.1.2) (fun e => (eIdx N e).val) siE
    (rp_supInEdges_len Rd.Dg Rd.d_pos p.1.2) (by
      dsimp only [inSlotsL, supIn, S, P]
      rw [List.map_append, List.map_map, List.map_map, rp_substNonDemIn_eq Rd b Rz' p]
      refine congrArg₂ List.append ?_ ?_
      · exact congrArg (· :: []) ((hinl_val (Rd.inExt p) _).trans hinExt.symm)
      · have hm := rp_supIn_map_val Rd b Rz' eX p
        dsimp only at hm
        refine hm.trans (congrArg₂ List.append (List.map_congr_left fun e _ => ?_)
          (List.map_congr_left fun e _ => ?_))
        · exact congrArg (· + (eIdx N e).val)
            ((congrArg (fun g => nX * D * 2 ^ Rd.L' + g * Fintype.card N.E) hg0'.symm).trans
              hbase0)
        · exact congrArg (· + (eIdx N e).val)
            ((congrArg (fun g => nX * D * 2 ^ Rd.L' + (g + 1) * Fintype.card N.E) hg0'.symm).trans
              hbase1))
    hSI hiS.1 hiS.2
  have huLen : (demU p).length = 2 * D := canonRestDemU_length Rd b Rz' p
  have hwLen : (demW p).length = 2 * D := canonRestDemW_length Rd b Rz' p
  obtain ⟨huP0, huP1, huSum⟩ := rp_finPrefixTake_two huLen
    (fun k => L.a ((demU p)[k.val]'k.isLt).1) uF uT
    (fun k hk => (congrArg L.a (congrArg Subtype.val
      (rp_demU_get_false Rd b Rz' p ⟨k, hk⟩
        ((show k < 2 * D by omega).trans_eq huLen.symm)))).trans (huF ⟨k, hk⟩).symm)
    (fun k hk => (congrArg L.a (congrArg Subtype.val
      (rp_demU_get_true Rd b Rz' p ⟨k, hk⟩
        ((show D + k < 2 * D by omega).trans_eq huLen.symm)))).trans (huT ⟨k, hk⟩).symm)
  obtain ⟨hwP0, hwP1, hwSum⟩ := rp_finPrefixTake_two hwLen
    (fun k => L.a ((demW p)[k.val]'k.isLt).1) wF wT
    (fun k hk => (congrArg L.a (congrArg Subtype.val
      (rp_demW_get_false Rd b Rz' p ⟨k, hk⟩
        ((show k < 2 * D by omega).trans_eq hwLen.symm)))).trans (hwF ⟨k, hk⟩).symm)
    (fun k hk => (congrArg L.a (congrArg Subtype.val
      (rp_demW_get_true Rd b Rz' p ⟨k, hk⟩
        ((show D + k < 2 * D by omega).trans_eq hwLen.symm)))).trans (hwT ⟨k, hk⟩).symm)
  have huRelF : ∀ h : Fin D,
      uRel ⟨⟨(false, (p.1.1, p.2)), (p.1.2, h)⟩, rfl⟩ = finPrefixTake uF h.val := fun h => by
    have hlt : h.val < (demU p).length := by have := h.isLt; omega
    have hsym : uEquiv.symm ⟨⟨(false, (p.1.1, p.2)), (p.1.2, h)⟩, rfl⟩ = ⟨h.val, hlt⟩ :=
      (congrArg uEquiv.symm (rp_demU_get_false Rd b Rz' p h hlt).symm).trans
        (uEquiv.left_inv ⟨h.val, hlt⟩)
    exact (finPrefixOff_eq_finPrefixTake _ _).trans
      ((congrArg (finPrefixTake _) (congrArg Fin.val hsym)).trans
        (huP0 h.val (Nat.le_of_lt h.isLt)))
  have huRelT : ∀ h : Fin D,
      uRel ⟨⟨(true, (p.1.1, p.2)), (p.1.2, h)⟩, rfl⟩ =
        (∑ j, uF j) + finPrefixTake uT h.val := fun h => by
    have hlt : D + h.val < (demU p).length := by have := h.isLt; omega
    have hsym : uEquiv.symm ⟨⟨(true, (p.1.1, p.2)), (p.1.2, h)⟩, rfl⟩ = ⟨D + h.val, hlt⟩ :=
      (congrArg uEquiv.symm (rp_demU_get_true Rd b Rz' p h hlt).symm).trans
        (uEquiv.left_inv ⟨D + h.val, hlt⟩)
    exact (finPrefixOff_eq_finPrefixTake _ _).trans
      ((congrArg (finPrefixTake _) (congrArg Fin.val hsym)).trans
        (huP1 h.val (Nat.le_of_lt h.isLt)))
  have hwRelF : ∀ i : Fin D,
      wRel ⟨⟨(false, (p.1.1, p.2)), (i, p.1.2)⟩, rfl⟩ =
        (∑ j, uF j) + (∑ j, uT j) + finPrefixTake wF i.val := fun i => by
    have hlt : i.val < (demW p).length := by have := i.isLt; omega
    have hsym : wEquiv.symm ⟨⟨(false, (p.1.1, p.2)), (i, p.1.2)⟩, rfl⟩ = ⟨i.val, hlt⟩ :=
      (congrArg wEquiv.symm (rp_demW_get_false Rd b Rz' p i hlt).symm).trans
        (wEquiv.left_inv ⟨i.val, hlt⟩)
    have hp := (finPrefixOff_eq_finPrefixTake
      (fun k : Fin (demW p).length => L.a ((demW p)[k.val]'k.isLt).1) _).trans
      ((congrArg (finPrefixTake _) (congrArg Fin.val hsym)).trans
        (hwP0 i.val (Nat.le_of_lt i.isLt)))
    exact congrArg₂ HAdd.hAdd huSum hp
  have hwRelT : ∀ i : Fin D,
      wRel ⟨⟨(true, (p.1.1, p.2)), (i, p.1.2)⟩, rfl⟩ =
        (∑ j, uF j) + (∑ j, uT j) + (∑ j, wF j) + finPrefixTake wT i.val := fun i => by
    have hlt : D + i.val < (demW p).length := by have := i.isLt; omega
    have hsym : wEquiv.symm ⟨⟨(true, (p.1.1, p.2)), (i, p.1.2)⟩, rfl⟩ = ⟨D + i.val, hlt⟩ :=
      (congrArg wEquiv.symm (rp_demW_get_true Rd b Rz' p i hlt).symm).trans
        (wEquiv.left_inv ⟨D + i.val, hlt⟩)
    have hp := (finPrefixOff_eq_finPrefixTake
      (fun k : Fin (demW p).length => L.a ((demW p)[k.val]'k.isLt).1) _).trans
      ((congrArg (finPrefixTake _) (congrArg Fin.val hsym)).trans
        (hwP1 i.val (Nat.le_of_lt i.isLt)))
    exact (congrArg₂ HAdd.hAdd huSum hp).trans (Nat.add_assoc _ _ _).symm
  have hgF : (cΓ.symm (false, (p.1.1, p.2))).val = g0 :=
    (canonRest_tieGrp_val Rd eX false p.1.1 p.2).trans (by
      rw [if_neg Bool.false_ne_true, Nat.add_zero]; exact hg0'.symm)
  have hgT : (cΓ.symm (true, (p.1.1, p.2))).val = g0 + 1 :=
    (canonRest_tieGrp_val Rd eX true p.1.1 p.2).trans (by
      rw [if_pos rfl]; exact congrArg (· + 1) hg0'.symm)
  have hsitesLen : (sites p).length = 2 := rfl
  have hoDeg : S.outDeg p = 1 + 2 * D := canonTieSlots_outDeg_eq Rd b p
  have hiDeg : S.inDeg p = 1 + 2 * D := canonTieSlots_inDeg_eq Rd b p
  have huW_eq : uW_p = (∑ j, uF j) + (∑ j, uT j) := huSum
  have hwW_eq : wW_p = (∑ j, wF j) + (∑ j, wT j) := hwSum
  refine ⟨hr0.trans houtLen.symm, by rw [hr1]; exact hvb'.1,
    by rw [hr1, houtLen]; omega, fun j => by rw [hr1]; exact houtOk j,
    hr2.trans hinLen.symm, by rw [hr3]; omega,
    by rw [hr3, hinLen]; omega, fun j => by rw [hr3]; exact hinOk j,
    hr4.trans (by rw [huW_eq, hwW_eq]; exact Nat.add_assoc _ _ _),
    hr5.trans hsitesLen.symm, by rw [hr6]; omega, by rw [hr6, hsitesLen]; omega,
    ?_, by rw [hr7]; omega, by rw [hr7, hoDeg]; omega, ?_,
    by rw [hr8]; omega, by rw [hr8, hiDeg]; omega, ?_⟩
  · rintro ⟨s, hs⟩
    have hs2 : s < 2 := hs
    match s, hs2 with
    | 0, _ =>
      have hs0' : rpSiteMem wm D (wm (row + 6) + 7 * 0) (srP + 14) (srP + 14 + 6 * D + 6 * D)
          g0 vEqV supB0 (fun h => finPrefixTake uF h.val)
          (fun i => (∑ j, uF j) + (∑ j, uT j) + finPrefixTake wF i.val)
          idxS idxD (fun k => uF (idxS k)) (fun k => wF (idxD k)) ssE sdE := by
        rw [hr6, Nat.mul_zero, Nat.add_zero]; exact hs0
      refine rp_site_ok_of_mem Rd.Dg Rd.d_pos p.1.2 _ _ _ _ hs0'
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hgF.symm hvEq hIS hID
        (fun k => by
          have hk' : k.val < (incDemSrc N p.1.2).length :=
            k.isLt.trans_eq (rp_incDemSrc_len Rd.Dg Rd.d_pos p.1.2).symm
          have h1 : ((incDemSrc N p.1.2)[k.val]'hk').1 = p.1.2 :=
            (mem_incDemSrc N p.1.2 _).mp (List.getElem_mem hk')
          exact (congrArg₂ (Rd.tieWd (Rd.zeroSt b) (false, (p.1.1, p.2)))
            h1 (hIS k).symm).trans (huF (idxS k)).symm)
        (fun k => by
          have hk' : k.val < (incDemDst N p.1.2).length :=
            k.isLt.trans_eq (rp_incDemDst_len Rd.Dg Rd.d_pos p.1.2).symm
          have h2 : ((incDemDst N p.1.2)[k.val]'hk').2 = p.1.2 :=
            (mem_incDemDst N p.1.2 _).mp (List.getElem_mem hk')
          exact (congrArg₂ (Rd.tieWd (Rd.zeroSt b) (false, (p.1.1, p.2)))
            (hID k).symm h2).trans (hwF (idxD k)).symm)
        (fun i hi => by
          have hi' : N.demSrc i = ((sites p)[0]'hs).1.2 := hi
          refine (dif_pos hi').trans (Eq.trans ?_ (huRelF i.2))
          exact congrArg uRel (Subtype.ext
            (congrArg (Sigma.mk (false, (p.1.1, p.2))) (Prod.ext hi rfl))))
        (fun i hi => by
          have hi' : N.demDst i = ((sites p)[0]'hs).1.2 := hi
          refine (dif_pos hi').trans (Eq.trans ?_ (hwRelF i.1))
          exact congrArg wRel (Subtype.ext
            (congrArg (Sigma.mk (false, (p.1.1, p.2))) (Prod.ext rfl hi))))
        hSS hSD (fun e => (substArcEquiv_symm_inr (N := N) cND cΓ _ e).trans
          (congrArg (· + (eIdx N e).val)
            ((congrArg (fun g => nX * D * 2 ^ Rd.L' + g * Fintype.card N.E) hgF).trans hbase0)))
    | 1, _ =>
      have hs1' : rpSiteMem wm D (wm (row + 6) + 7 * 1) (srP + 14 + 6 * D)
          (srP + 14 + 6 * D + 6 * D + 24) (g0 + 1) vEqV (supB0 + 4 * D)
          (fun h => (∑ j, uF j) + finPrefixTake uT h.val)
          (fun i => (∑ j, uF j) + (∑ j, uT j) + (∑ j, wF j) + finPrefixTake wT i.val)
          idxS idxD (fun k => uT (idxS k)) (fun k => wT (idxD k)) ssE sdE := by
        rw [hr6, Nat.mul_one]; exact hs1
      refine rp_site_ok_of_mem Rd.Dg Rd.d_pos p.1.2 _ _ _ _ hs1'
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hgT.symm hvEq hIS hID
        (fun k => by
          have hk' : k.val < (incDemSrc N p.1.2).length :=
            k.isLt.trans_eq (rp_incDemSrc_len Rd.Dg Rd.d_pos p.1.2).symm
          have h1 : ((incDemSrc N p.1.2)[k.val]'hk').1 = p.1.2 :=
            (mem_incDemSrc N p.1.2 _).mp (List.getElem_mem hk')
          exact (congrArg₂ (Rd.tieWd (Rd.zeroSt b) (true, (p.1.1, p.2)))
            h1 (hIS k).symm).trans (huT (idxS k)).symm)
        (fun k => by
          have hk' : k.val < (incDemDst N p.1.2).length :=
            k.isLt.trans_eq (rp_incDemDst_len Rd.Dg Rd.d_pos p.1.2).symm
          have h2 : ((incDemDst N p.1.2)[k.val]'hk').2 = p.1.2 :=
            (mem_incDemDst N p.1.2 _).mp (List.getElem_mem hk')
          exact (congrArg₂ (Rd.tieWd (Rd.zeroSt b) (true, (p.1.1, p.2)))
            (hID k).symm h2).trans (hwT (idxD k)).symm)
        (fun i hi => by
          have hi' : N.demSrc i = ((sites p)[1]'hs).1.2 := hi
          refine (dif_pos hi').trans (Eq.trans ?_ (huRelT i.2))
          exact congrArg uRel (Subtype.ext
            (congrArg (Sigma.mk (true, (p.1.1, p.2))) (Prod.ext hi rfl))))
        (fun i hi => by
          have hi' : N.demDst i = ((sites p)[1]'hs).1.2 := hi
          refine (dif_pos hi').trans (Eq.trans ?_ (hwRelT i.1))
          exact congrArg wRel (Subtype.ext
            (congrArg (Sigma.mk (true, (p.1.1, p.2))) (Prod.ext rfl hi))))
        hSS hSD (fun e => (substArcEquiv_symm_inr (N := N) cND cΓ _ e).trans
          (congrArg (· + (eIdx N e).val)
            ((congrArg (fun g => nX * D * 2 ^ Rd.L' + g * Fintype.card N.E) hgT).trans hbase1)))
  · intro j
    have hjlt : j.val < 1 + 2 * D := j.isLt.trans_eq hoDeg
    dsimp only
    by_cases hj0 : j.val = 0
    · have hje : j = ⟨0, by dsimp [S, canonTieSlots]; omega⟩ := Fin.ext hj0
      have hz : (S.outSlots p j).1 = Sum.inl p := congrArg Subtype.val
        ((congrArg (S.outSlots p) hje).trans (canonTieSlots_outSlot_zero Rd b p))
      have hnd : ¬ ∃ i : L.I, P.arcOf i = (S.outSlots p j).1 := by
        rw [hz]; exact rp_tiePl_not_inl Rd b Rz' p
      rw [dif_neg hnd, hr7, hj0, Nat.mul_zero, Nat.add_zero]
      refine ⟨hoM.1, hoM.2.1.trans ?_⟩
      have hsub : (⟨(S.outSlots p j).1, hnd⟩ : P.NonDem) =
          ⟨Sum.inl p, rp_tiePl_not_inl Rd b Rz' p⟩ := Subtype.ext hz
      exact (hcVp.symm.trans (hinl_val p _).symm).trans
        (congrArg (fun z => (cA'.symm (.inl z)).val) hsub.symm)
    · by_cases hj1 : j.val < 1 + D
      · let k : Fin D := ⟨j.val - 1, by omega⟩
        have hje : j = ⟨1 + k.val, by dsimp [S, canonTieSlots, k]; omega⟩ :=
          Fin.ext (by dsimp only [k]; omega)
        have hz : (S.outSlots p j).1 = Sum.inr ((true, (p.1.1, p.2)), (p.1.2, k)) :=
          congrArg Subtype.val
            ((congrArg (S.outSlots p) hje).trans (canonTieSlots_outSlot_true Rd b p k))
        have hex : ∃ i : L.I, P.arcOf i = (S.outSlots p j).1 :=
          ⟨⟨(true, (p.1.1, p.2)), (p.1.2, k)⟩, hz.symm⟩
        rw [dif_pos hex]
        have hch : hex.choose = ⟨(true, (p.1.1, p.2)), (p.1.2, k)⟩ :=
          P.inj (hex.choose_spec.trans hz)
        have hq : wm (row + 7) + 2 * j.val = omP + 2 + 2 * k.val := by
          rw [hr7]; dsimp only [k]; omega
        rw [hq]
        refine ⟨(hoM.2.2.2 k).1, (hoM.2.2.2 k).2.trans ((huRelT k).symm.trans ?_)⟩
        exact congrArg uRel (Subtype.ext hch.symm)
      · let k : Fin D := ⟨j.val - (1 + D), by omega⟩
        have hje : j = ⟨1 + D + k.val, by dsimp [S, canonTieSlots, k]; omega⟩ :=
          Fin.ext (by dsimp only [k]; omega)
        have hz : (S.outSlots p j).1 = Sum.inr ((false, (p.1.1, p.2)), (p.1.2, k)) :=
          congrArg Subtype.val
            ((congrArg (S.outSlots p) hje).trans (canonTieSlots_outSlot_false Rd b p k))
        have hex : ∃ i : L.I, P.arcOf i = (S.outSlots p j).1 :=
          ⟨⟨(false, (p.1.1, p.2)), (p.1.2, k)⟩, hz.symm⟩
        rw [dif_pos hex]
        have hch : hex.choose = ⟨(false, (p.1.1, p.2)), (p.1.2, k)⟩ :=
          P.inj (hex.choose_spec.trans hz)
        have hq : wm (row + 7) + 2 * j.val = omP + (2 * D + 2) + 2 * k.val := by
          rw [hr7]; dsimp only [k]; omega
        rw [hq]
        refine ⟨(hoM.2.2.1 k).1, (hoM.2.2.1 k).2.trans ((huRelF k).symm.trans ?_)⟩
        exact congrArg uRel (Subtype.ext hch.symm)
  · intro j
    have hjlt : j.val < 1 + 2 * D := j.isLt.trans_eq hiDeg
    dsimp only
    by_cases hj0 : j.val = 0
    · have hje : j = ⟨0, by dsimp [S, canonTieSlots]; omega⟩ := Fin.ext hj0
      have hz : (S.inSlots p j).1 = Sum.inl (Rd.inExt p) := congrArg Subtype.val
        ((congrArg (S.inSlots p) hje).trans (canonTieSlots_inSlot_zero Rd b p))
      have hnd : ¬ ∃ i : L.I, P.arcOf i = (S.inSlots p j).1 := by
        rw [hz]; exact rp_tiePl_not_inl Rd b Rz' (Rd.inExt p)
      rw [dif_neg hnd, hr8, hj0, Nat.mul_zero, Nat.add_zero]
      refine ⟨hiM.1, hiM.2.1.trans ?_⟩
      have hsub : (⟨(S.inSlots p j).1, hnd⟩ : P.NonDem) =
          ⟨Sum.inl (Rd.inExt p), rp_tiePl_not_inl Rd b Rz' (Rd.inExt p)⟩ := Subtype.ext hz
      exact (hinExt.trans (hinl_val (Rd.inExt p) _).symm).trans
        (congrArg (fun z => (cA'.symm (.inl z)).val) hsub.symm)
    · by_cases hj1 : j.val < 1 + D
      · let k : Fin D := ⟨j.val - 1, by omega⟩
        have hje : j = ⟨1 + k.val, by dsimp [S, canonTieSlots, k]; omega⟩ :=
          Fin.ext (by dsimp only [k]; omega)
        have hz : (S.inSlots p j).1 = Sum.inr ((true, (p.1.1, p.2)), (k, p.1.2)) :=
          congrArg Subtype.val
            ((congrArg (S.inSlots p) hje).trans (canonTieSlots_inSlot_true Rd b p k))
        have hex : ∃ i : L.I, P.arcOf i = (S.inSlots p j).1 :=
          ⟨⟨(true, (p.1.1, p.2)), (k, p.1.2)⟩, hz.symm⟩
        rw [dif_pos hex]
        have hch : hex.choose = ⟨(true, (p.1.1, p.2)), (k, p.1.2)⟩ :=
          P.inj (hex.choose_spec.trans hz)
        have hq : wm (row + 8) + 2 * j.val = imP + 2 + 2 * k.val := by
          rw [hr8]; dsimp only [k]; omega
        rw [hq]
        refine ⟨(hiM.2.2.2 k).1, (hiM.2.2.2 k).2.trans ((hwRelT k).symm.trans ?_)⟩
        exact congrArg wRel (Subtype.ext hch.symm)
      · let k : Fin D := ⟨j.val - (1 + D), by omega⟩
        have hje : j = ⟨1 + D + k.val, by dsimp [S, canonTieSlots, k]; omega⟩ :=
          Fin.ext (by dsimp only [k]; omega)
        have hz : (S.inSlots p j).1 = Sum.inr ((false, (p.1.1, p.2)), (k, p.1.2)) :=
          congrArg Subtype.val
            ((congrArg (S.inSlots p) hje).trans (canonTieSlots_inSlot_false Rd b p k))
        have hex : ∃ i : L.I, P.arcOf i = (S.inSlots p j).1 :=
          ⟨⟨(false, (p.1.1, p.2)), (k, p.1.2)⟩, hz.symm⟩
        rw [dif_pos hex]
        have hch : hex.choose = ⟨(false, (p.1.1, p.2)), (k, p.1.2)⟩ :=
          P.inj (hex.choose_spec.trans hz)
        have hq : wm (row + 8) + 2 * j.val = imP + (2 * D + 2) + 2 * k.val := by
          rw [hr8]; dsimp only [k]; omega
        rw [hq]
        refine ⟨(hiM.2.2.1 k).1, (hiM.2.2.1 k).2.trans ((hwRelF k).symm.trans ?_)⟩
        exact congrArg wRel (Subtype.ext hch.symm)

private lemma rp_tbl_get (EB : ExplicitLaneSymBlockParams) :
    let D := 2 ^ EB.kD
    let hD := two_pow_pos_nat EB.kD
    let N := deg4_matrix_net EB.Dg hD
    (∀ (i : Fin (D * D)) (hi : i.val < (restPlanIToC EB).length),
      (restPlanIToC EB)[i.val]'hi =
        let ih := (iIdx N).symm (Fin.cast (restPlan_card_I EB.Dg hD).symm i)
        ih.1.val * D + ih.2.val) ∧
    (∀ (e : Fin (4 * D)) (he : e.val < (restPlanESrc EB).length),
      (restPlanESrc EB)[e.val]'he =
        (N.supSrc ((eIdx N).symm (Fin.cast (restPlan_card_E EB.Dg hD).symm e))).val) ∧
    (∀ (e : Fin (4 * D)) (he : e.val < (restPlanEDst EB).length),
      (restPlanEDst EB)[e.val]'he =
        (N.supDst ((eIdx N).symm (Fin.cast (restPlan_card_E EB.Dg hD).symm e))).val) ∧
    (∀ (v : Fin D) (hv : v.val < (restPlanVEq EB).length),
      (restPlanVEq EB)[v.val]'hv = (Fintype.equivFin N.V v).val) ∧
    (∀ (v : Fin D) (r : Fin 4) (h : v.val * 4 + r.val < (restPlanSupOutTbl EB).length),
      (restPlanSupOutTbl EB)[v.val * 4 + r.val]'h =
        (eIdx N ((restPlanSupOutEdges EB.Dg hD v)[r.val]'(by
          rw [rp_supOutEdges_len]; exact r.isLt))).val) ∧
    (∀ (v : Fin D) (r : Fin 4) (h : v.val * 4 + r.val < (restPlanSupInTbl EB).length),
      (restPlanSupInTbl EB)[v.val * 4 + r.val]'h =
        (eIdx N ((restPlanSupInEdges EB.Dg hD v)[r.val]'(by
          rw [rp_supInEdges_len]; exact r.isLt))).val) ∧
    (∀ (v j : Fin D) (h : v.val * D + j.val < (restPlanIncDSTbl EB).length),
      (restPlanIncDSTbl EB)[v.val * D + j.val]'h =
        ((incDemSrc N v)[j.val]'(by rw [rp_incDemSrc_len]; exact j.isLt)).2.val) ∧
    (∀ (v j : Fin D) (h : v.val * D + j.val < (restPlanIncDDTbl EB).length),
      (restPlanIncDDTbl EB)[v.val * D + j.val]'h =
        ((incDemDst N v)[j.val]'(by rw [rp_incDemDst_len]; exact j.isLt)).1.val) ∧
    (∀ (v : Fin D) (r : Fin 4) (h : v.val * 4 + r.val < (restPlanIncSSTbl EB).length),
      (restPlanIncSSTbl EB)[v.val * 4 + r.val]'h =
        (eIdx N ((incSupSrc N v)[r.val]'(by rw [rp_incSupSrc_len]; exact r.isLt))).val) ∧
    (∀ (v : Fin D) (r : Fin 4) (h : v.val * 4 + r.val < (restPlanIncSDTbl EB).length),
      (restPlanIncSDTbl EB)[v.val * 4 + r.val]'h =
        (eIdx N ((incSupDst N v)[r.val]'(by rw [rp_incSupDst_len]; exact r.isLt))).val) := by
  intro D hD N
  refine ⟨fun i _ => (List.getElem_map _).trans
      (congrArg (fun x : Fin (D * D) =>
        let ih := (iIdx N).symm (Fin.cast (restPlan_card_I EB.Dg hD).symm x)
        ih.1.val * D + ih.2.val) (List.getElem_finRange _)),
    fun e _ => (List.getElem_map _).trans
      (congrArg (fun x : Fin (4 * D) =>
        (N.supSrc ((eIdx N).symm (Fin.cast (restPlan_card_E EB.Dg hD).symm x))).val)
        (List.getElem_finRange _)),
    fun e _ => (List.getElem_map _).trans
      (congrArg (fun x : Fin (4 * D) =>
        (N.supDst ((eIdx N).symm (Fin.cast (restPlan_card_E EB.Dg hD).symm x))).val)
        (List.getElem_finRange _)),
    fun v _ => (List.getElem_map _).trans
      (congrArg (fun x : Fin D => (Fintype.equivFin N.V x).val) (List.getElem_finRange _)),
    fun v r h => (rp_flatMap_const_getElem (K := 4) _
      (fun u => (List.length_map _).trans (rp_supOutEdges_len EB.Dg hD u))
      v r.val r.isLt h).trans (List.getElem_map _),
    fun v r h => (rp_flatMap_const_getElem (K := 4) _
      (fun u => (List.length_map _).trans (rp_supInEdges_len EB.Dg hD u))
      v r.val r.isLt h).trans (List.getElem_map _),
    fun v j h => (rp_flatMap_const_getElem (K := D) _
      (fun u => (List.length_map _).trans (rp_incDemSrc_len EB.Dg hD u))
      v j.val j.isLt h).trans (List.getElem_map _),
    fun v j h => (rp_flatMap_const_getElem (K := D) _
      (fun u => (List.length_map _).trans (rp_incDemDst_len EB.Dg hD u))
      v j.val j.isLt h).trans (List.getElem_map _),
    fun v r h => (rp_flatMap_const_getElem (K := 4) _
      (fun u => (List.length_map _).trans (rp_incSupSrc_len EB.Dg hD u))
      v r.val r.isLt h).trans (List.getElem_map _),
    fun v r h => (rp_flatMap_const_getElem (K := 4) _
      (fun u => (List.length_map _).trans (rp_incSupDst_len EB.Dg hD u))
      v r.val r.isLt h).trans (List.getElem_map _)⟩

private lemma rp_300_nclob {x : ℕ} (h : 300 ≤ x) : x ∉ restPlanClobs :=
  fun hm => Nat.not_lt.mpr h (restPlanClobs_lt_300 x hm)

private lemma rp_nclob_split {x : ℕ} (h : x ∉ restPlanClobs) :
    x ≠ 49 ∧ x ≠ 274 ∧ ¬ (78 ≤ x ∧ x ≤ 99) ∧ ¬ (212 ≤ x ∧ x ≤ 217) ∧
    ¬ (220 ≤ x ∧ x ≤ 223) ∧ ¬ (224 ≤ x ∧ x ≤ 229) ∧ ¬ (230 ≤ x ∧ x ≤ 234) ∧
    ¬ (235 ≤ x ∧ x ≤ 237) ∧ ¬ ((78 ≤ x ∧ x ≤ 99) ∨ (238 ≤ x ∧ x ≤ 252)) ∧
    x ≠ 94 ∧ x ≠ 95 := by
  rw [restPlanClobs_mem_iff] at h; omega

private structure rpBounds (w : ℕ) (EB : ExplicitLaneSymBlockParams) (nX L' hp0 : ℕ) : Prop where
  hp300 : 300 ≤ hp0
  Dpos : 0 < 2 ^ EB.kD
  P2pos : 0 < 2 ^ L'
  Dh : 2 ^ EB.kD < 2 ^ (w - 1)
  D4h : 4 * 2 ^ EB.kD < 2 ^ (w - 1)
  DDh : 2 ^ EB.kD * 2 ^ EB.kD < 2 ^ (w - 1)
  vbh : 84 + 2 ^ EB.kD * 20 < 2 ^ (w - 1)
  nVh : nX * 2 ^ EB.kD * 2 ^ L' < 2 ^ (w - 1)
  nGh : nX * 2 ^ L' * 2 < 2 ^ (w - 1)
  DD_le_w : 2 ^ EB.kD * 2 ^ EB.kD ≤ 2 ^ w
  nG_w : nX * 2 ^ L' < 2 ^ w
  nGD_w : nX * 2 ^ L' * 2 ^ EB.kD < 2 ^ w
  nGr_w : nX * 2 ^ L' * 2 < 2 ^ w
  nV_w : nX * 2 ^ EB.kD * 2 ^ L' < 2 ^ w
  vb_w : 84 + 2 ^ EB.kD * 20 < 2 ^ w
  sup_w : nX * 2 ^ EB.kD * 2 ^ L' + nX * 2 ^ L' * 2 * (4 * 2 ^ EB.kD) < 2 ^ w
  numV_eq : nX * 2 ^ L' * 2 ^ EB.kD = nX * 2 ^ EB.kD * 2 ^ L'
  end_eq :
    let D := 2 ^ EB.kD; let P2 := 2 ^ L'; let numV := nX * D * P2; let numG := nX * P2 * 2
    hp0 + restPlanTblSz D + 12 + numG * (D * D) + numV * 3 + numG * (4 * D) * 2 +
      numV * 9 + numV * (84 + D * 20) = hp0 + restPlanHeapSz EB (nX * P2)
  end_w :
    let D := 2 ^ EB.kD; let P2 := 2 ^ L'; let numV := nX * D * P2; let numG := nX * P2 * 2
    hp0 + restPlanTblSz D + 12 + numG * (D * D) + numV * 3 + numG * (4 * D) * 2 +
      numV * 9 + numV * (84 + D * 20) < 2 ^ w
  cost_le :
    let D := 2 ^ EB.kD; let P2 := 2 ^ L'; let nG := nX * P2
    let numV := nX * D * P2; let numG := nG * 2
    (10 + restPlanTblSz D) + (12 + (8 + (12 +
      ((1 + numG * (5 + D * D * 6)) + ((1 + numV * 8) +
        ((1 + numG * (7 + 4 * D * 11)) + (1 + numV * (306 + 80 * D)))))))) ≤
      (50 + 25 * D + 3 * (D * D)) + nG * (30 + 410 * D + 100 * (D * D))

private lemma rp_mk_bounds {w : ℕ} (hw : 9 ≤ w) (EB : ExplicitLaneSymBlockParams)
    (nX L' hp0 : ℕ) (h300 : 300 ≤ hp0)
    (hHpEnd : hp0 + restPlanHeapSz EB (nX * 2 ^ L') < 2 ^ w) :
    rpBounds w EB nX L' hp0 := by
  let D := 2 ^ EB.kD; let P2 := 2 ^ L'; let nG := nX * P2
  let numV := nX * D * P2; let numG := nG * 2; let vbS := 84 + D * 20
  have hD4 : 4 ≤ D := rp_four_le_D EB
  have hh := rp_half_eq hw
  have hnumV : nG * D = numV := by dsimp only [nG, numV]; ring
  have hEndEq : hp0 + restPlanTblSz D + 12 + numG * (D * D) + numV * 3 + numG * (4 * D) * 2 +
      numV * 9 + numV * vbS = hp0 + restPlanHeapSz EB nG := by
    dsimp only [restPlanTblSz, restPlanHeapSz, vbS, numV, numG, nG, D]; ring
  have hEndW : hp0 + restPlanTblSz D + 12 + numG * (D * D) + numV * 3 + numG * (4 * D) * 2 +
      numV * 9 + numV * vbS < 2 ^ w := hEndEq.trans_lt hHpEnd
  have hTS : restPlanTblSz D = 3 * (D * D) + 25 * D := rfl
  have hDDh : D * D < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  have h4Dh : 4 * D < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  have hVbh : vbS < 2 ^ (w - 1) := by
    refine rp_lt_half hw ?_
    by_cases h5 : 5 ≤ D
    · have := Nat.mul_le_mul_right D h5; omega
    · omega
  have hNVh : numV < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  have h4nG : nG * 4 ≤ numV := hnumV ▸ Nat.mul_le_mul_left nG hD4
  have hNGh : numG < 2 ^ (w - 1) := by omega
  have hcost : (10 + restPlanTblSz D) + (12 + (8 + (12 +
      ((1 + numG * (5 + D * D * 6)) + ((1 + numV * 8) +
        ((1 + numG * (7 + 4 * D * 11)) + (1 + numV * (306 + 80 * D)))))))) ≤
      (50 + 25 * D + 3 * (D * D)) + nG * (30 + 410 * D + 100 * (D * D)) := by
    have heq : (10 + restPlanTblSz D) + (12 + (8 + (12 +
        ((1 + numG * (5 + D * D * 6)) + ((1 + numV * 8) +
          ((1 + numG * (7 + 4 * D * 11)) + (1 + numV * (306 + 80 * D)))))))) =
        (46 + 25 * D + 3 * (D * D)) + nG * (24 + 402 * D + 92 * (D * D)) := by
      dsimp only [restPlanTblSz, numV, numG, nG]; ring
    rw [heq]; exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left nG (by omega))
  exact ⟨h300, by omega, Nat.two_pow_pos L', by omega, h4Dh, hDDh, hVbh, hNVh, hNGh,
    show D * D ≤ 2 ^ w by omega, show nG < 2 ^ w by omega,
    show nG * D < 2 ^ w by rw [hnumV]; omega,
    show numG < 2 ^ w by omega, show numV < 2 ^ w by omega,
    show vbS < 2 ^ w by omega, show numV + numG * (4 * D) < 2 ^ w by omega,
    hnumV, hEndEq, hEndW, hcost⟩

private structure rpInitOK (EB : ExplicitLaneSymBlockParams)
    (nX L' bS bE mD mA vTblP aTblP hp0 : ℕ) (wm w4 : ℕ → ℕ) : Prop where
  tbls : ∀ p ∈ restPlanTblSpec EB,
    hp0 ≤ w4 p.1 ∧ w4 p.1 + p.2.length ≤ hp0 + restPlanTblSz (2 ^ EB.kD) ∧
      ∀ i (hi : i < p.2.length), w4 (w4 p.1 + i) = p.2[i]
  slots :
    let D := 2 ^ EB.kD; let P2 := 2 ^ L'; let numV := nX * D * P2; let numG := nX * P2 * 2
    let planPtr := hp0 + restPlanTblSz D; let aP := planPtr + 12
    let ndP := aP + numG * (D * D); let supP := ndP + numV * 3
    let vhP := supP + numG * (4 * D) * 2; let vbP := vhP + numV * 9
    w4 224 = P2 ∧ w4 226 = numV ∧ w4 227 = numG ∧ w4 228 = vTblP ∧ w4 229 = aTblP ∧
    w4 230 = aP ∧ w4 231 = ndP ∧ w4 232 = supP ∧ w4 233 = vhP ∧ w4 234 = vbP ∧
    w4 235 = 4 * D + 2 ∧ w4 236 = 6 * D ∧ w4 237 = 84 + D * 20 ∧
    w4 dvPlanPtr = planPtr ∧ w4 dvHeap = hp0 + restPlanHeapSz EB (nX * P2)
  hdr :
    let D := 2 ^ EB.kD; let P2 := 2 ^ L'; let numV := nX * D * P2; let numG := nX * P2 * 2
    let planPtr := hp0 + restPlanTblSz D; let aP := planPtr + 12
    let ndP := aP + numG * (D * D); let supP := ndP + numV * 3
    let vhP := supP + numG * (4 * D) * 2
    w4 planPtr = numV ∧ w4 (planPtr + 1) = numG ∧ w4 (planPtr + 2) = numV ∧
    w4 (planPtr + 3) = bS ∧ w4 (planPtr + 4) = bE ∧
    w4 (planPtr + 5) =
      s1FrameSize (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)) EB.ED.P ∧
    w4 (planPtr + 6) = mD ∧ w4 (planPtr + 7) = mA ∧
    w4 (planPtr + 8) = aP ∧ w4 (planPtr + 9) = ndP ∧
    w4 (planPtr + 10) = supP ∧ w4 (planPtr + 11) = vhP
  fr : ∀ x, 32 ≤ x → x ∉ restPlanClobs →
    (x < hp0 ∨ hp0 + restPlanTblSz (2 ^ EB.kD) + 12 ≤ x) → w4 x = wm x

private lemma rp_exec_init {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) (EB : ExplicitLaneSymBlockParams)
    {nX L' bS bE mD mA oldFg vTblP aTblP hp0 kt : ℕ}
    (B : rpBounds w EB nX L' hp0) (hLp : L' < w)
    (hFg : 300 ≤ oldFg ∧ oldFg + 4 ≤ hp0)
    (hVT : wm (oldFg + 2) = vTblP) (hAT : wm (oldFg + 3) = aTblP)
    (hs1 : s1FrameSize (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)) EB.ED.P < 2 ^ w)
    (hbS : bS < 2 ^ w) (hbE : bE < 2 ^ w) (hmD : mD < 2 ^ w) (hmA : mA < 2 ^ w)
    (hNX : wm dvCurNX = nX) (hCurL : wm dvCurL = EB.kD + L')
    (hCF : wm dvCurFg = oldFg) (hHp : wm dvHeap = hp0)
    {tail : MemStmt} {P : (ℕ → ℕ) → Prop}
    (hcont : ∀ w4, (∀ x, w4 x < 2 ^ w) →
      rpInitOK EB nX L' bS bE mD mA vTblP aTblP hp0 wm w4 →
      rpRun w R A u Dc tail kt w4 P) :
    let D := 2 ^ EB.kD
    rpRun w R A u Dc
      (.seq (restPlanWriteTbls (restPlanTblSpec EB))
        (.seq (restPlanInitDims EB.kD D)
          (.seq (restPlanInitPtrs D)
            (.seq (restPlanWriteHdr EB bS bE mD mA) tail))))
      ((10 + restPlanTblSz D) + (12 + (8 + (12 + kt)))) wm P := by
  let D := 2 ^ EB.kD; let planPtr := hp0 + restPlanTblSz D
  have hpp300 : 300 ≤ planPtr := le_trans B.hp300 (Nat.le_add_right _ _)
  have ha_w : planPtr + 12 < 2 ^ w := lt_of_le_of_lt
    (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
        (Nat.le_add_right _ _))))) B.end_w
  have hpp_w : planPtr < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) ha_w
  have htblLen : ((restPlanTblSpec EB).map fun p => p.2.length).sum = restPlanTblSz D :=
    rp_tblSpec_totalLen EB
  have htblSlots : (restPlanTblSpec EB).map Prod.fst =
      [212, 213, 214, 215, 216, 217, 220, 221, 222, 223] := rfl
  have htblRg : ∀ p ∈ restPlanTblSpec EB, 212 ≤ p.1 ∧ p.1 ≤ 223 := fun p hp => by
    simp only [restPlanTblSpec, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only; decide)
  refine rp_seq hw hwm
    (k1 := (restPlanTblSpec EB).length + ((restPlanTblSpec EB).map fun p => p.2.length).sum)
    (k2 := 12 + (8 + (12 + kt)))
    (by
      have hl10 : (restPlanTblSpec EB).length = 10 := rfl
      rw [hl10, htblLen])
    (rp_writeTbls_run hw (restPlanTblSpec EB) hp0 wm hwm hHp B.hp300
      (by rw [htblLen]; exact hpp_w) (by rw [htblSlots]; decide)
      (fun p hp => by
        obtain ⟨a, b⟩ := htblRg p hp
        exact ⟨le_trans (by decide) a, lt_of_le_of_lt b (by decide),
          fun h => absurd (h ▸ a) (by decide)⟩)
      (fun p hp v hv => lt_of_lt_of_le (rp_tblSpec_vals_lt EB p hp v hv) B.DD_le_w))
    fun w1 hw1 ⟨hp1, htbl, f1⟩ => ?_
  rw [htblLen] at hp1 htbl f1
  have f1' : ∀ x, 32 ≤ x → x ≠ 49 → ¬ (212 ≤ x ∧ x ≤ 217) → ¬ (220 ≤ x ∧ x ≤ 223) →
      (x < hp0 ∨ planPtr ≤ x) → w1 x = wm x := fun x hx h49 ha hb hr =>
    f1 x hx h49 (by
      rw [htblSlots]; simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact ha (by decide) | exact hb (by decide)) hr
  have h10_fg : ∀ j < 4, w1 (oldFg + j) = wm (oldFg + j) := fun j hj =>
    let r := rp_rg_1d hFg hj
    f1' _ (rp_300_32 r.1) (rp_300_ne r.1 (by decide))
      (fun h => absurd (le_trans r.1 h.2) (by decide))
      (fun h => absurd (le_trans r.1 h.2) (by decide)) (Or.inl r.2)
  refine rp_seq hw hw1 (k1 := 12) (k2 := 8 + (12 + kt)) le_rfl
    (rp_initDims_run hw hw1
      ((f1' 54 (by decide) (by decide) (by decide) (by decide)
        (Or.inl (rp_slot_lt (by decide) B.hp300))).trans hNX)
      ((f1' 56 (by decide) (by decide) (by decide) (by decide)
        (Or.inl (rp_slot_lt (by decide) B.hp300))).trans hCurL)
      ((f1' 270 (by decide) (by decide) (by decide) (by decide)
        (Or.inl (rp_slot_lt (by decide) B.hp300))).trans hCF)
      hFg.1 (le_trans hFg.2 (le_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hpp_w)))
      ((h10_fg 2 (by decide)).trans hVT) ((h10_fg 3 (by decide)).trans hAT)
      hLp B.Dh B.nG_w B.nGD_w B.nGr_w B.vb_w)
    fun w2 hw2 ⟨d224, _, d226, d227, d228, d229, d235, d236, d237, f2⟩ => ?_
  have d226' : w2 226 = nX * D * 2 ^ L' := d226.trans B.numV_eq
  refine rp_seq hw hw2 (k1 := 8) (k2 := 12 + kt) le_rfl
    (rp_initPtrs_run hw hw2
      ((f2 49 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp1)
      d226' d227 d237 B.DDh B.D4h B.vbh B.end_w)
    fun w3 hw3 ⟨p274, p230, p231, p232, p233, p234, p49, f3⟩ => ?_
  have f3' : ∀ x, 32 ≤ x → x ≠ 49 → x ≠ 274 → x ≠ 94 → ¬ (230 ≤ x ∧ x ≤ 234) →
      w3 x = w2 x := f3
  refine rp_seq hw hw3 (k1 := 12) (k2 := kt) le_rfl
    (rp_storeRow_run hw dvPlanPtr (by decide)
      [ .inl 226, .inl 227, .inl 226, .inr bS, .inr bE,
        .inr (s1FrameSize (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)) EB.ED.P),
        .inr mD, .inr mA, .inl 230, .inl 231, .inl 232, .inl 233 ]
      0 planPtr w3 hw3 p274 hpp300 (le_of_lt ha_w) rfl
      (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact trivial | assumption))
    fun w4 hw4 ⟨hh4, f4⟩ => ?_
  have h43_s : ∀ s, 32 ≤ s → s < 300 → w4 s = w3 s := fun s a b =>
    f4 s a (Or.inl (rp_slot_lt b hpp300))
  have h32_d : ∀ s, 32 ≤ s → s ≠ 49 → s ≠ 274 → s ≠ 94 → ¬ (230 ≤ s ∧ s ≤ 234) →
      w3 s = w2 s := f3'
  have h42_d : ∀ s, 32 ≤ s → s < 300 → s ≠ 49 → s ≠ 274 → s ≠ 94 →
      ¬ (230 ≤ s ∧ s ≤ 234) → w4 s = w2 s := fun s a b c d e f =>
    (h43_s s a b).trans (h32_d s a c d e f)
  have h31_hp : ∀ x, 300 ≤ x → w3 x = w1 x := fun x hx =>
    (f3' x (rp_300_32 hx) (rp_300_ne hx (by decide)) (rp_300_ne hx (by decide))
      (rp_300_ne hx (by decide)) (fun h => absurd (le_trans hx h.2) (by decide))).trans
      (f2 x (rp_300_32 hx) (rp_300_ne hx (by decide)) (rp_300_ne hx (by decide))
        (fun h => absurd (le_trans hx h.2) (by decide))
        (fun h => absurd (le_trans hx h.2) (by decide)))
  have h41_t : ∀ s, 212 ≤ s → s ≤ 223 → w4 s = w1 s := fun s a b =>
    have h32 : 32 ≤ s := le_trans (by decide) a
    have h94 : s ≠ 94 := fun h => absurd (h ▸ a) (by decide)
    (h42_d s h32 (lt_of_le_of_lt b (by decide)) (fun h => absurd (h ▸ a) (by decide))
      (fun h => absurd (h ▸ b) (by decide)) h94
      (fun h => absurd (le_trans h.1 b) (by decide))).trans
      (f2 s h32 h94 (fun h => absurd (h ▸ a) (by decide))
        (fun h => absurd (le_trans h.1 b) (by decide))
        (fun h => absurd (le_trans h.1 b) (by decide)))
  have w3_226 := (h32_d 226 (by decide) (by decide) (by decide) (by decide) (by decide)).trans d226'
  have w3_227 := (h32_d 227 (by decide) (by decide) (by decide) (by decide) (by decide)).trans d227
  refine hcont w4 hw4
    { tbls := fun p hp => by
        obtain ⟨lo, hi, hv⟩ := htbl p hp
        obtain ⟨pa, pb⟩ := htblRg p hp
        have heq := h41_t p.1 pa pb
        rw [heq]
        refine ⟨lo, hi, fun i hi' => ?_⟩
        have r := rp_rg_1d ⟨le_trans B.hp300 lo, hi⟩ hi'
        exact (f4 _ (rp_300_32 r.1) (Or.inl r.2)).trans ((h31_hp _ r.1).trans (hv i hi'))
      slots :=
        ⟨(h42_d 224 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans d224,
         (h43_s 226 (by decide) (by decide)).trans w3_226,
         (h43_s 227 (by decide) (by decide)).trans w3_227,
         (h42_d 228 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans d228,
         (h42_d 229 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans d229,
         (h43_s 230 (by decide) (by decide)).trans p230,
         (h43_s 231 (by decide) (by decide)).trans p231,
         (h43_s 232 (by decide) (by decide)).trans p232,
         (h43_s 233 (by decide) (by decide)).trans p233,
         (h43_s 234 (by decide) (by decide)).trans p234,
         (h42_d 235 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans d235,
         (h42_d 236 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans d236,
         (h42_d 237 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans d237,
         (h43_s 274 (by decide) (by decide)).trans p274,
         (h43_s 49 (by decide) (by decide)).trans (p49.trans B.end_eq)⟩
      hdr :=
        ⟨(hh4 0 (show 0 < 12 by decide)).trans w3_226,
         (hh4 1 (show 1 < 12 by decide)).trans w3_227,
         (hh4 2 (show 2 < 12 by decide)).trans w3_226,
         hh4 3 (show 3 < 12 by decide), hh4 4 (show 4 < 12 by decide),
         hh4 5 (show 5 < 12 by decide), hh4 6 (show 6 < 12 by decide),
         hh4 7 (show 7 < 12 by decide),
         (hh4 8 (show 8 < 12 by decide)).trans p230,
         (hh4 9 (show 9 < 12 by decide)).trans p231,
         (hh4 10 (show 10 < 12 by decide)).trans p232,
         (hh4 11 (show 11 < 12 by decide)).trans p233⟩
      fr := fun x hx hnc hr => by
        obtain ⟨h49, h274, _, h212, h220, h224, h230, h235, _, h94, h95⟩ := rp_nclob_split hnc
        have hr4 : x < planPtr ∨ planPtr + 12 ≤ x :=
          hr.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right hp0 _)) id
        have hr1 : x < hp0 ∨ planPtr ≤ x :=
          hr.imp id (fun h => le_trans (Nat.le_add_right planPtr 12) h)
        exact (f4 x hx hr4).trans <|
          (f3' x hx h49 h274 h94 h230).trans <|
          (f2 x hx h94 h95 h224 h235).trans (f1' x hx h49 h212 h220 hr1) }

private lemma rp_exec_arrs {w R A u : ℕ} {Dc wm w4 : ℕ → ℕ} (hw : 9 ≤ w)
    (hw4 : ∀ x, w4 x < 2 ^ w) (EB : ExplicitLaneSymBlockParams)
    {nX L' bS bE mD mA vTblP aTblP hp0 kt : ℕ}
    (B : rpBounds w EB nX L' hp0)
    (h4 : rpInitOK EB nX L' bS bE mD mA vTblP aTblP hp0 wm w4)
    (hAT_rg : 300 ≤ aTblP ∧
      aTblP + 3 * (nX * 2 ^ EB.kD * 2 ^ L' +
        nX * 2 ^ L' * 2 * (2 ^ EB.kD * 2 ^ EB.kD)) ≤ hp0)
    {tail : MemStmt} {P : (ℕ → ℕ) → Prop}
    (hcont :
      let D := 2 ^ EB.kD; let N := deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)
      let P2 := 2 ^ L'; let numV := nX * D * P2; let numG := nX * P2 * 2
      let aP := hp0 + restPlanTblSz D + 12; let ndP := aP + numG * (D * D)
      let supP := ndP + numV * 3; let vhP := supP + numG * (4 * D) * 2
      ∀ w7, (∀ x, w7 x < 2 ^ w) →
        (∀ g < numG, ∀ i : Fin (Fintype.card N.I),
          let ih := (iIdx N).symm i
          w7 (aP + g * (D * D) + i.val) = rpArcWd wm aTblP numV D g ih.1.val ih.2.val) →
        (∀ k < numV, w7 (ndP + 3 * k) = wm (aTblP + 3 * k) ∧
          w7 (ndP + 3 * k + 1) = wm (aTblP + 3 * k + 1) ∧ w7 (ndP + 3 * k + 2) = k) →
        (∀ g < numG, ∀ e : Fin (Fintype.card N.E),
          let e₀ := (eIdx N).symm e
          let r := supP + 2 * (g * (4 * D) + e.val)
          w7 r = ((g / 2) / P2 * D + (N.supSrc e₀).val) * P2 + (g / 2) % P2 ∧
          w7 (r + 1) = ((g / 2) / P2 * D + (N.supDst e₀).val) * P2 + (g / 2) % P2) →
        (∀ x, 32 ≤ x → ¬ (78 ≤ x ∧ x ≤ 99) → (x < aP ∨ vhP ≤ x) → w7 x = w4 x) →
        rpRun w R A u Dc tail kt w7 P) :
    let D := 2 ^ EB.kD; let P2 := 2 ^ L'; let numV := nX * D * P2; let numG := nX * P2 * 2
    rpRun w R A u Dc
      (.seq (restPlanBuildAArr D)
        (.seq restPlanBuildNdArcs (.seq (restPlanBuildSupArcs D) tail)))
      ((1 + numG * (5 + D * D * 6)) + ((1 + numV * 8) +
        ((1 + numG * (7 + 4 * D * 11)) + kt))) w4 P := by
  let D := 2 ^ EB.kD; let hD := two_pow_pos_nat EB.kD; let N := deg4_matrix_net EB.Dg hD
  let P2 := 2 ^ L'; let numV := nX * D * P2; let numG := nX * P2 * 2
  let planPtr := hp0 + restPlanTblSz D; let aP := planPtr + 12
  let ndP := aP + numG * (D * D); let supP := ndP + numV * 3
  let vhP := supP + numG * (4 * D) * 2
  have hhp_pp : hp0 ≤ planPtr := Nat.le_add_right _ _
  have hpp_a : planPtr ≤ aP := Nat.le_add_right _ _
  have ha_nd : aP ≤ ndP := Nat.le_add_right _ _
  have hnd_sup : ndP ≤ supP := Nat.le_add_right _ _
  have hsup_vh : supP ≤ vhP := Nat.le_add_right _ _
  have ha300 : 300 ≤ aP := le_trans B.hp300 (le_trans hhp_pp hpp_a)
  have hnd300 : 300 ≤ ndP := le_trans ha300 ha_nd
  have hsup300 : 300 ≤ supP := le_trans hnd300 hnd_sup
  have hvh_w : vhP < 2 ^ w := lt_of_le_of_lt
    (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) B.end_w
  have hsup_eq : supP + 2 * (numG * (4 * D)) = vhP := by
    change supP + 2 * (numG * (4 * D)) = supP + numG * (4 * D) * 2; rw [Nat.mul_comm 2]
  have hnd_eq : ndP + 3 * numV = supP := by
    change ndP + 3 * numV = ndP + numV * 3; rw [Nat.mul_comm 3]
  have h40_hp : ∀ x, 300 ≤ x → x < hp0 → w4 x = wm x := fun x a b =>
    h4.fr x (rp_300_32 a) (rp_300_nclob a) (Or.inl b)
  obtain ⟨lIT, lES, lED, _⟩ := rp_tbl_lens EB
  obtain ⟨gIT, gES, gED, _⟩ := rp_tbl_get EB
  have tIT := h4.tbls (212, restPlanIToC EB) (by simp [restPlanTblSpec])
  have tES := h4.tbls (213, restPlanESrc EB) (by simp [restPlanTblSpec])
  have tED := h4.tbls (214, restPlanEDst EB) (by simp [restPlanTblSpec])
  dsimp only at tIT tES tED
  rcases h4.slots with ⟨s224, s226, s227, _, s229, s230, s231, s232, _⟩
  have hcI : Fintype.card N.I = D * D := restPlan_card_I EB.Dg hD
  have hcE : Fintype.card N.E = 4 * D := restPlan_card_E EB.Dg hD
  refine rp_seq hw hw4 (k1 := 1 + numG * (5 + D * D * 6))
    (k2 := (1 + numV * 8) + ((1 + numG * (7 + 4 * D * 11)) + kt)) le_rfl
    (rp_buildAArr_run hw hw4 rfl s226 s227 s229 s230
      (le_trans B.hp300 tIT.1)
      (le_trans (lIT ▸ tIT.2.1) hpp_a)
      hAT_rg.1 (le_trans hAT_rg.2 (le_trans hhp_pp hpp_a))
      (lt_of_le_of_lt (le_trans hnd_sup hsup_vh) hvh_w) B.DDh
      (fun i hi => by
        have hi' : i < (restPlanIToC EB).length := hi.trans_eq lIT.symm
        rw [tIT.2.2 i hi']
        exact rp_tblSpec_vals_lt EB (212, restPlanIToC EB) (by simp [restPlanTblSpec]) _
          (List.getElem_mem hi')))
    fun w5 hw5 ⟨ha5, f5⟩ => ?_
  have h54_lt : ∀ x, 32 ≤ x → ¬ (78 ≤ x ∧ x ≤ 99) → x < aP → w5 x = w4 x :=
    fun x a b c => f5 x a b (Or.inl c)
  have hAT_nd : aTblP + 3 * numV ≤ ndP := le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)) aTblP)
    (le_trans hAT_rg.2 (le_trans hhp_pp (le_trans hpp_a ha_nd)))
  refine rp_seq hw hw5 (k1 := 1 + numV * 8)
    (k2 := (1 + numG * (7 + 4 * D * 11)) + kt) le_rfl
    (rp_buildNdArcs_run hw hw5
      ((h54_lt 226 (by decide) (by decide) (rp_slot_lt (by decide) ha300)).trans s226)
      ((h54_lt 229 (by decide) (by decide) (rp_slot_lt (by decide) ha300)).trans s229)
      ((h54_lt 231 (by decide) (by decide) (rp_slot_lt (by decide) ha300)).trans s231)
      hAT_rg.1 hAT_nd (hnd_eq.trans_lt (lt_of_le_of_lt hsup_vh hvh_w)))
    fun w6 hw6 ⟨hnd6, f6⟩ => ?_
  have h64_lt : ∀ x, 32 ≤ x → ¬ (78 ≤ x ∧ x ≤ 99) → x < aP → w6 x = w4 x :=
    fun x a b c => (f6 x a b (Or.inl (lt_of_lt_of_le c ha_nd))).trans (h54_lt x a b c)
  have h64_hp : ∀ x, 300 ≤ x → x < planPtr → w6 x = w4 x := fun x a b =>
    h64_lt x (rp_300_32 a) (rp_300_n78 a) (lt_of_lt_of_le b hpp_a)
  have hpp_sup : planPtr ≤ supP := le_trans hpp_a (le_trans ha_nd hnd_sup)
  refine rp_seq hw hw6 (k1 := 1 + numG * (7 + 4 * D * 11)) (k2 := kt) le_rfl
    (rp_buildSupArcs_run hw hw6
      (h64_lt 213 (by decide) (by decide) (rp_slot_lt (by decide) ha300))
      (h64_lt 214 (by decide) (by decide) (rp_slot_lt (by decide) ha300))
      ((h64_lt 224 (by decide) (by decide) (rp_slot_lt (by decide) ha300)).trans s224)
      ((h64_lt 227 (by decide) (by decide) (rp_slot_lt (by decide) ha300)).trans s227)
      ((h64_lt 232 (by decide) (by decide) (rp_slot_lt (by decide) ha300)).trans s232)
      B.P2pos B.Dh B.D4h
      (le_trans B.hp300 tES.1) (le_trans (lES ▸ tES.2.1) hpp_sup)
      (le_trans B.hp300 tED.1) (le_trans (lED ▸ tED.2.1) hpp_sup)
      (hsup_eq.trans_lt hvh_w) B.nV_w B.nGh
      (fun e he => by
        have he' : e < (restPlanESrc EB).length := he.trans_eq lES.symm
        have r := rp_rg_1d ⟨le_trans B.hp300 tES.1, tES.2.1⟩ he'
        rw [h64_hp _ r.1 r.2, tES.2.2 e he', gES ⟨e, he⟩ he']
        exact (N.supSrc _).isLt)
      (fun e he => by
        have he' : e < (restPlanEDst EB).length := he.trans_eq lED.symm
        have r := rp_rg_1d ⟨le_trans B.hp300 tED.1, tED.2.1⟩ he'
        rw [h64_hp _ r.1 r.2, tED.2.2 e he', gED ⟨e, he⟩ he']
        exact (N.supDst _).isLt))
    fun w7 hw7 ⟨hsup7, f7⟩ => ?_
  have h76_lt : ∀ x, 300 ≤ x → x < supP → w7 x = w6 x := fun x a b =>
    f7 x (rp_300_32 a) (rp_300_n78 a) (Or.inl b)
  have h75_lt : ∀ x, 300 ≤ x → x < ndP → w7 x = w5 x := fun x a b =>
    (h76_lt x a (lt_of_lt_of_le b hnd_sup)).trans
      (f6 x (rp_300_32 a) (rp_300_n78 a) (Or.inl b))
  refine hcont w7 hw7 ?_ ?_ ?_ ?_
  · intro g hg i
    have hi : i.val < D * D := i.isLt.trans_eq hcI
    have hi' : i.val < (restPlanIToC EB).length := hi.trans_eq lIT.symm
    have hgDD : g * (D * D) + D * D ≤ numG * (D * D) := by
      have := Nat.mul_le_mul_right (D * D) hg; rwa [Nat.succ_mul] at this
    have ra := rp_rg_2d ⟨ha300, le_rfl⟩ hgDD hi
    have hcast : Fin.cast hcI.symm ⟨i.val, hi⟩ = i := Fin.ext rfl
    have hit : w4 (w4 212 + i.val) =
        ((iIdx N).symm i).1.val * D + ((iIdx N).symm i).2.val :=
      (tIT.2.2 i.val hi').trans ((gIT ⟨i.val, hi⟩ hi').trans
        (congrArg (fun x => ((iIdx N).symm x).1.val * D + ((iIdx N).symm x).2.val) hcast))
    have rarc := rp_rg_arc hAT_rg hg ((iIdx N).symm i).1.isLt ((iIdx N).symm i).2.isLt
    rw [h75_lt _ ra.1 ra.2, ha5 g hg i.val hi, hit]
    exact h40_hp _ rarc.1 rarc.2
  · intro k hk
    obtain ⟨n0, n1, n2⟩ := hnd6 k hk
    have h3k : 3 * k + 2 < 3 * numV := by
      have := Nat.mul_le_mul_left 3 hk; rw [Nat.mul_succ] at this; exact this
    have hnd_r : ∀ j ≤ 2, 300 ≤ ndP + 3 * k + j ∧ ndP + 3 * k + j < supP := fun j hj => by
      have r := rp_rg_1d ⟨hnd300, hnd_eq.le⟩
        (lt_of_le_of_lt (Nat.add_le_add_left hj _) h3k)
      rwa [← Nat.add_assoc] at r
    have hAT3 : 300 ≤ aTblP ∧ aTblP + 3 * numV ≤ hp0 :=
      ⟨hAT_rg.1, le_trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)) aTblP) hAT_rg.2⟩
    have h50 : ∀ j ≤ 1, w5 (aTblP + 3 * k + j) = wm (aTblP + 3 * k + j) := fun j hj => by
      have r := rp_rg_1d hAT3
        (lt_of_le_of_lt (Nat.add_le_add_left (le_trans hj (by decide)) _) h3k)
      rw [← Nat.add_assoc] at r
      exact (h54_lt _ (rp_300_32 r.1) (rp_300_n78 r.1)
        (lt_of_lt_of_le r.2 (le_trans hhp_pp hpp_a))).trans (h40_hp _ r.1 r.2)
    exact ⟨(h76_lt _ (hnd_r 0 (by decide)).1 (hnd_r 0 (by decide)).2).trans
        (n0.trans (h50 0 (by decide))),
      (h76_lt _ (hnd_r 1 (by decide)).1 (hnd_r 1 (by decide)).2).trans
        (n1.trans (h50 1 (by decide))),
      (h76_lt _ (hnd_r 2 (by decide)).1 (hnd_r 2 (by decide)).2).trans n2⟩
  · intro g hg e
    have he : e.val < 4 * D := e.isLt.trans_eq hcE
    have heS : e.val < (restPlanESrc EB).length := he.trans_eq lES.symm
    have heD : e.val < (restPlanEDst EB).length := he.trans_eq lED.symm
    have rS := rp_rg_1d ⟨le_trans B.hp300 tES.1, tES.2.1⟩ heS
    have rD := rp_rg_1d ⟨le_trans B.hp300 tED.1, tED.2.1⟩ heD
    have hcast : Fin.cast hcE.symm ⟨e.val, he⟩ = e := Fin.ext rfl
    have hESe : w6 (w4 213 + e.val) = (N.supSrc ((eIdx N).symm e)).val :=
      (h64_hp _ rS.1 rS.2).trans ((tES.2.2 e.val heS).trans ((gES ⟨e.val, he⟩ heS).trans
        (congrArg (fun x => (N.supSrc ((eIdx N).symm x)).val) hcast)))
    have hEDe : w6 (w4 214 + e.val) = (N.supDst ((eIdx N).symm e)).val :=
      (h64_hp _ rD.1 rD.2).trans ((tED.2.2 e.val heD).trans ((gED ⟨e.val, he⟩ heD).trans
        (congrArg (fun x => (N.supDst ((eIdx N).symm x)).val) hcast)))
    obtain ⟨s0, s1⟩ := hsup7 g hg e.val he
    exact ⟨s0.trans (by rw [hESe]), s1.trans (by rw [hEDe])⟩
  · intro x hx hs hr
    exact (f7 x hx hs (hr.imp (fun h => lt_of_lt_of_le h (le_trans ha_nd hnd_sup))
        (fun h => hsup_eq.le.trans h))).trans <|
      (f6 x hx hs (hr.imp (fun h => lt_of_lt_of_le h ha_nd)
        (fun h => le_trans hnd_eq.le (le_trans hsup_vh h)))).trans <|
      f5 x hx hs (hr.imp id (fun h => le_trans (le_trans hnd_sup hsup_vh) h))

private lemma rp_mk_glob {w : ℕ} (EB : ExplicitLaneSymBlockParams)
    {nX L' bS bE mD mA vTblP aTblP hp0 : ℕ} {wm w4 w7 : ℕ → ℕ}
    (B : rpBounds w EB nX L' hp0)
    (h4 : rpInitOK EB nX L' bS bE mD mA vTblP aTblP hp0 wm w4)
    (hVT_rg : 300 ≤ vTblP ∧ vTblP + 5 * (nX * 2 ^ EB.kD * 2 ^ L') ≤ hp0)
    (hAT_rg : 300 ≤ aTblP ∧
      aTblP + 3 * (nX * 2 ^ EB.kD * 2 ^ L' +
        nX * 2 ^ L' * 2 * (2 ^ EB.kD * 2 ^ EB.kD)) ≤ hp0)
    (hInP : ∀ k < nX * 2 ^ EB.kD * 2 ^ L',
      300 ≤ wm (vTblP + 5 * k + 4) ∧ wm (vTblP + 5 * k + 4) < hp0)
    (h74 : ∀ x, 32 ≤ x → ¬ (78 ≤ x ∧ x ≤ 99) →
      x < hp0 + restPlanTblSz (2 ^ EB.kD) + 12 → w7 x = w4 x) :
    let D := 2 ^ EB.kD; let hD := two_pow_pos_nat EB.kD; let N := deg4_matrix_net EB.Dg hD
    let P2 := 2 ^ L'; let numV := nX * D * P2; let numG := nX * P2 * 2
    let vhP := hp0 + restPlanTblSz D + 12 + numG * (D * D) + numV * 3 + numG * (4 * D) * 2
    let vbP := vhP + numV * 9
    rpGlob w D nX P2 w7 (w4 215) (w4 216) (w4 217) (w4 220) (w4 221) (w4 222) (w4 223)
      vTblP aTblP vhP vbP ∧
    (∀ v : Fin D, w7 (w4 215 + v.val) = (Fintype.equivFin N.V v).val) ∧
    (∀ (v : Fin D) (r : Fin 4), w7 (w4 216 + v.val * 4 + r.val) =
      (eIdx N ((restPlanSupOutEdges EB.Dg hD v)[r.val]'(by
        rw [rp_supOutEdges_len]; exact r.isLt))).val) ∧
    (∀ (v : Fin D) (r : Fin 4), w7 (w4 217 + v.val * 4 + r.val) =
      (eIdx N ((restPlanSupInEdges EB.Dg hD v)[r.val]'(by
        rw [rp_supInEdges_len]; exact r.isLt))).val) ∧
    (∀ (v j : Fin D), w7 (w4 220 + v.val * D + j.val) =
      ((incDemSrc N v)[j.val]'(by rw [rp_incDemSrc_len]; exact j.isLt)).2.val) ∧
    (∀ (v j : Fin D), w7 (w4 221 + v.val * D + j.val) =
      ((incDemDst N v)[j.val]'(by rw [rp_incDemDst_len]; exact j.isLt)).1.val) ∧
    (∀ (v : Fin D) (r : Fin 4), w7 (w4 222 + v.val * 4 + r.val) =
      (eIdx N ((incSupSrc N v)[r.val]'(by rw [rp_incSupSrc_len]; exact r.isLt))).val) ∧
    (∀ (v : Fin D) (r : Fin 4), w7 (w4 223 + v.val * 4 + r.val) =
      (eIdx N ((incSupDst N v)[r.val]'(by rw [rp_incSupDst_len]; exact r.isLt))).val) := by
  let D := 2 ^ EB.kD; let hD := two_pow_pos_nat EB.kD; let N := deg4_matrix_net EB.Dg hD
  let P2 := 2 ^ L'; let numV := nX * D * P2; let numG := nX * P2 * 2
  let planPtr := hp0 + restPlanTblSz D; let aP := planPtr + 12
  let vhP := aP + numG * (D * D) + numV * 3 + numG * (4 * D) * 2
  have hpp_vh : planPtr ≤ vhP := le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have hhp_vh : hp0 ≤ vhP := le_trans (Nat.le_add_right _ _) hpp_vh
  have ha300 : 300 ≤ aP := le_trans B.hp300
    (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have h74_hp : ∀ x, 300 ≤ x → x < planPtr → w7 x = w4 x := fun x a b =>
    h74 x (rp_300_32 a) (rp_300_n78 a) (lt_of_lt_of_le b (Nat.le_add_right _ _))
  have h74_s : ∀ s, 32 ≤ s → s < 300 → ¬ (78 ≤ s ∧ s ≤ 99) → w7 s = w4 s := fun s a b c =>
    h74 s a c (rp_slot_lt b ha300)
  have h70_hp : ∀ x, 300 ≤ x → x < hp0 → w7 x = wm x := fun x a b =>
    (h74_hp x a (lt_of_lt_of_le b (Nat.le_add_right _ _))).trans
      (h4.fr x (rp_300_32 a) (rp_300_nclob a) (Or.inl b))
  obtain ⟨_, _, _, lVE, lSO, lSI, lDS, lDD, lSS, lSD⟩ := rp_tbl_lens EB
  obtain ⟨_, _, _, gVE, gSO, gSI, gDS, gDD, gSS, gSD⟩ := rp_tbl_get EB
  have tVE := h4.tbls (215, restPlanVEq EB) (by simp [restPlanTblSpec])
  have tSO := h4.tbls (216, restPlanSupOutTbl EB) (by simp [restPlanTblSpec])
  have tSI := h4.tbls (217, restPlanSupInTbl EB) (by simp [restPlanTblSpec])
  have tDS := h4.tbls (220, restPlanIncDSTbl EB) (by simp [restPlanTblSpec])
  have tDD := h4.tbls (221, restPlanIncDDTbl EB) (by simp [restPlanTblSpec])
  have tSS := h4.tbls (222, restPlanIncSSTbl EB) (by simp [restPlanTblSpec])
  have tSD := h4.tbls (223, restPlanIncSDTbl EB) (by simp [restPlanTblSpec])
  dsimp only at tVE tSO tSI tDS tDD tSS tSD
  have hread : ∀ {s : ℕ} {xs : List ℕ}
      (ht : hp0 ≤ w4 s ∧ w4 s + xs.length ≤ planPtr ∧
        ∀ i (hi : i < xs.length), w4 (w4 s + i) = xs[i])
      (i : ℕ) (hi : i < xs.length), w7 (w4 s + i) = xs[i] := fun ht i hi =>
    let r := rp_rg_1d ⟨le_trans B.hp300 ht.1, ht.2.1⟩ hi
    (h74_hp _ r.1 r.2).trans (ht.2.2 i hi)
  have hv4 : ∀ (v : Fin D) (r : Fin 4), v.val * 4 + r.val < 4 * D := fun v r => by
    have h1 := Nat.mul_le_mul_right 4 v.isLt; rw [Nat.succ_mul, Nat.mul_comm D 4] at h1
    exact lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _) h1
  have hvD : ∀ (v j : Fin D), v.val * D + j.val < D * D := fun v j => by
    have h1 := Nat.mul_le_mul_right D v.isLt; rw [Nat.succ_mul] at h1
    exact lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) h1
  have hVE : ∀ v : Fin D, w7 (w4 215 + v.val) = (Fintype.equivFin N.V v).val := fun v =>
    let hi := v.isLt.trans_eq lVE.symm; (hread tVE _ hi).trans (gVE v hi)
  have hSO : ∀ (v : Fin D) (r : Fin 4), w7 (w4 216 + v.val * 4 + r.val) =
      (eIdx N ((restPlanSupOutEdges EB.Dg hD v)[r.val]'(by
        rw [rp_supOutEdges_len]; exact r.isLt))).val := fun v r => by
    have hi := (hv4 v r).trans_eq lSO.symm
    rw [Nat.add_assoc]; exact (hread tSO _ hi).trans (gSO v r hi)
  have hSI : ∀ (v : Fin D) (r : Fin 4), w7 (w4 217 + v.val * 4 + r.val) =
      (eIdx N ((restPlanSupInEdges EB.Dg hD v)[r.val]'(by
        rw [rp_supInEdges_len]; exact r.isLt))).val := fun v r => by
    have hi := (hv4 v r).trans_eq lSI.symm
    rw [Nat.add_assoc]; exact (hread tSI _ hi).trans (gSI v r hi)
  have hDS : ∀ (v j : Fin D), w7 (w4 220 + v.val * D + j.val) =
      ((incDemSrc N v)[j.val]'(by rw [rp_incDemSrc_len]; exact j.isLt)).2.val := fun v j => by
    have hi := (hvD v j).trans_eq lDS.symm
    rw [Nat.add_assoc]; exact (hread tDS _ hi).trans (gDS v j hi)
  have hDD : ∀ (v j : Fin D), w7 (w4 221 + v.val * D + j.val) =
      ((incDemDst N v)[j.val]'(by rw [rp_incDemDst_len]; exact j.isLt)).1.val := fun v j => by
    have hi := (hvD v j).trans_eq lDD.symm
    rw [Nat.add_assoc]; exact (hread tDD _ hi).trans (gDD v j hi)
  have hSS : ∀ (v : Fin D) (r : Fin 4), w7 (w4 222 + v.val * 4 + r.val) =
      (eIdx N ((incSupSrc N v)[r.val]'(by rw [rp_incSupSrc_len]; exact r.isLt))).val :=
    fun v r => by
      have hi := (hv4 v r).trans_eq lSS.symm
      rw [Nat.add_assoc]; exact (hread tSS _ hi).trans (gSS v r hi)
  have hSD : ∀ (v : Fin D) (r : Fin 4), w7 (w4 223 + v.val * 4 + r.val) =
      (eIdx N ((incSupDst N v)[r.val]'(by rw [rp_incSupDst_len]; exact r.isLt))).val :=
    fun v r => by
      have hi := (hv4 v r).trans_eq lSD.symm
      rw [Nat.add_assoc]; exact (hread tSD _ hi).trans (gSD v r hi)
  have hcE : Fintype.card N.E = 4 * D := restPlan_card_E EB.Dg hD
  have hlt4 : ∀ {p : ℕ}, (∀ (v : Fin D) (r : Fin 4), w7 (p + v.val * 4 + r.val) < 4 * D) →
      ∀ i < 4 * D, w7 (p + i) < 4 * D := fun hf i hi => by
    have h := hf ⟨i / 4, Nat.div_lt_of_lt_mul hi⟩ ⟨i % 4, Nat.mod_lt _ (by decide)⟩
    rwa [Nat.add_assoc, Nat.div_add_mod' i 4] at h
  have hltD : ∀ {p : ℕ}, (∀ (v j : Fin D), w7 (p + v.val * D + j.val) < D) →
      ∀ i < D * D, w7 (p + i) < D := fun hf i hi => by
    have h := hf ⟨i / D, Nat.div_lt_of_lt_mul hi⟩ ⟨i % D, Nat.mod_lt _ B.Dpos⟩
    rwa [Nat.add_assoc, Nat.div_add_mod' i D] at h
  rcases h4.slots with ⟨s224, s226, _, s228, s229, _, _, _, s233, s234, s235, s236, s237, _, _⟩
  refine ⟨{ Dpos := B.Dpos, P2pos := B.P2pos, Dh := B.Dh, D4h := B.D4h, DDh := B.DDh
            vbh := B.vbh, nVh := B.nVh, nGh := B.nGh
            vEq_rg := ⟨le_trans B.hp300 tVE.1, le_trans (lVE ▸ tVE.2.1) hpp_vh⟩
            so_rg := ⟨le_trans B.hp300 tSO.1, le_trans (lSO ▸ tSO.2.1) hpp_vh⟩
            si_rg := ⟨le_trans B.hp300 tSI.1, le_trans (lSI ▸ tSI.2.1) hpp_vh⟩
            ds_rg := ⟨le_trans B.hp300 tDS.1, le_trans (lDS ▸ tDS.2.1) hpp_vh⟩
            dd_rg := ⟨le_trans B.hp300 tDD.1, le_trans (lDD ▸ tDD.2.1) hpp_vh⟩
            ss_rg := ⟨le_trans B.hp300 tSS.1, le_trans (lSS ▸ tSS.2.1) hpp_vh⟩
            sd_rg := ⟨le_trans B.hp300 tSD.1, le_trans (lSD ▸ tSD.2.1) hpp_vh⟩
            vt_rg := ⟨hVT_rg.1, le_trans hVT_rg.2 hhp_vh⟩
            at_rg := ⟨hAT_rg.1, le_trans hAT_rg.2 hhp_vh⟩
            vh_le := by rw [Nat.mul_comm 9]
            vb_w := B.end_w, sup_w := B.sup_w
            so_lt := hlt4 fun v r => (hSO v r).trans_lt ((eIdx N _).isLt.trans_eq hcE)
            si_lt := hlt4 fun v r => (hSI v r).trans_lt ((eIdx N _).isLt.trans_eq hcE)
            ds_lt := hltD fun v j => (hDS v j).trans_lt (Fin.isLt _)
            dd_lt := hltD fun v j => (hDD v j).trans_lt (Fin.isLt _)
            ss_lt := hlt4 fun v r => (hSS v r).trans_lt ((eIdx N _).isLt.trans_eq hcE)
            sd_lt := hlt4 fun v r => (hSD v r).trans_lt ((eIdx N _).isLt.trans_eq hcE)
            inP_rg := fun k hk => by
              have h5 : 5 * k + 4 < 5 * numV := by
                have := Nat.mul_le_mul_left 5 hk; rw [Nat.mul_succ] at this; exact this
              have r := rp_rg_1d hVT_rg h5; rw [← Nat.add_assoc] at r
              rw [h70_hp _ r.1 r.2]
              exact ⟨(hInP k hk).1, lt_of_lt_of_le (hInP k hk).2 hhp_vh⟩
            slots :=
              ⟨h74_s 215 (by decide) (by decide) (by decide),
               h74_s 216 (by decide) (by decide) (by decide),
               h74_s 217 (by decide) (by decide) (by decide),
               h74_s 220 (by decide) (by decide) (by decide),
               h74_s 221 (by decide) (by decide) (by decide),
               h74_s 222 (by decide) (by decide) (by decide),
               h74_s 223 (by decide) (by decide) (by decide),
               (h74_s 224 (by decide) (by decide) (by decide)).trans s224,
               (h74_s 226 (by decide) (by decide) (by decide)).trans s226,
               (h74_s 228 (by decide) (by decide) (by decide)).trans s228,
               (h74_s 229 (by decide) (by decide) (by decide)).trans s229,
               (h74_s 233 (by decide) (by decide) (by decide)).trans s233,
               (h74_s 234 (by decide) (by decide) (by decide)).trans s234,
               (h74_s 235 (by decide) (by decide) (by decide)).trans s235,
               (h74_s 236 (by decide) (by decide) (by decide)).trans s236,
               (h74_s 237 (by decide) (by decide) (by decide)).trans s237⟩ },
    hVE, hSO, hSI, hDS, hDD, hSS, hSD⟩

private lemma rp_buildRestPlan_exec {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) (EB : ExplicitLaneSymBlockParams)
    {nX L' bS bE mD mA oldFg vTblP aTblP hp0 : ℕ}
    (hLp : L' < w)
    (hFg : 300 ≤ oldFg ∧ oldFg + 4 ≤ vTblP ∧
      vTblP + 5 * (nX * 2 ^ EB.kD * 2 ^ L') ≤ aTblP ∧
      aTblP + 3 * (nX * 2 ^ EB.kD * 2 ^ L' +
        nX * 2 ^ L' * 2 * (2 ^ EB.kD * 2 ^ EB.kD)) ≤ hp0)
    (hVT : wm (oldFg + 2) = vTblP) (hAT : wm (oldFg + 3) = aTblP)
    (hInP : ∀ k < nX * 2 ^ EB.kD * 2 ^ L',
      300 ≤ wm (vTblP + 5 * k + 4) ∧ wm (vTblP + 5 * k + 4) < hp0)
    (hUW : ∀ k < nX * 2 ^ EB.kD * 2 ^ L',
      let D := 2 ^ EB.kD; let P2 := 2 ^ L'; let numV := nX * D * P2
      let iv := (k / P2) % D; let g0 := ((k / P2) / D * P2 + k % P2) * 2
      (∑ h : Fin D, rpArcWd wm aTblP numV D g0 iv h.val) +
      (∑ h : Fin D, rpArcWd wm aTblP numV D (g0 + 1) iv h.val) +
      (∑ i : Fin D, rpArcWd wm aTblP numV D g0 i.val iv) +
      (∑ i : Fin D, rpArcWd wm aTblP numV D (g0 + 1) i.val iv) < 2 ^ w)
    (hHpEnd : hp0 + restPlanHeapSz EB (nX * 2 ^ L') < 2 ^ w)
    (hs1 : s1FrameSize (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)) EB.ED.P < 2 ^ w)
    (hbS : bS < 2 ^ w) (hbE : bE < 2 ^ w) (hmD : mD < 2 ^ w) (hmA : mA < 2 ^ w)
    (hNX : wm dvCurNX = nX) (hCurL : wm dvCurL = EB.kD + L')
    (hCF : wm dvCurFg = oldFg) (hHp : wm dvHeap = hp0) :
    let D := 2 ^ EB.kD; let hD := two_pow_pos_nat EB.kD
    let N := deg4_matrix_net EB.Dg hD
    let P2 := 2 ^ L'; let nG := nX * P2; let numV := nX * D * P2; let numG := nG * 2
    let planPtr := hp0 + restPlanTblSz D; let aP := planPtr + 12
    let ndP := aP + numG * (D * D); let supP := ndP + numV * 3
    let vhP := supP + numG * (4 * D) * 2; let vbP := vhP + numV * 9
    let planEnd := hp0 + restPlanHeapSz EB nG
    rpRun w R A u Dc (hBuildRestPlan EB bS bE mD mA)
      ((50 + 25 * D + 3 * (D * D)) + nG * (30 + 410 * D + 100 * (D * D))) wm
      (fun wm' =>
        wm' dvPlanPtr = planPtr ∧ wm' dvHeap = planEnd ∧
        vbP + numV * (84 + D * 20) = planEnd ∧
        (wm' planPtr = numV ∧ wm' (planPtr + 1) = numG ∧ wm' (planPtr + 2) = numV ∧
          wm' (planPtr + 3) = bS ∧ wm' (planPtr + 4) = bE ∧
          wm' (planPtr + 5) = s1FrameSize N EB.ED.P ∧
          wm' (planPtr + 6) = mD ∧ wm' (planPtr + 7) = mA ∧
          wm' (planPtr + 8) = aP ∧ wm' (planPtr + 9) = ndP ∧
          wm' (planPtr + 10) = supP ∧ wm' (planPtr + 11) = vhP) ∧
        (∀ g < numG, ∀ i : Fin (Fintype.card N.I),
          let ih := (iIdx N).symm i
          wm' (aP + g * (D * D) + i.val) =
            rpArcWd wm aTblP numV D g ih.1.val ih.2.val) ∧
        (∀ k < numV, wm' (ndP + 3 * k) = wm (aTblP + 3 * k) ∧
          wm' (ndP + 3 * k + 1) = wm (aTblP + 3 * k + 1) ∧ wm' (ndP + 3 * k + 2) = k) ∧
        (∀ g < numG, ∀ e : Fin (Fintype.card N.E),
          let e₀ := (eIdx N).symm e
          let r := supP + 2 * (g * (4 * D) + e.val)
          wm' r = ((g / 2) / P2 * D + (N.supSrc e₀).val) * P2 + (g / 2) % P2 ∧
          wm' (r + 1) = ((g / 2) / P2 * D + (N.supDst e₀).val) * P2 + (g / 2) % P2) ∧
        (∀ k < numV,
          let iv : Fin D := ⟨(k / P2) % D, Nat.mod_lt _ hD⟩
          let g0 := ((k / P2) / D * P2 + k % P2) * 2
          ∃ (inExt vEqV : ℕ) (soE siE ssE sdE : Fin 4 → ℕ) (idxS idxD : Fin D → Fin D)
            (uF uT wF wT : Fin D → ℕ),
            rpVertMem wm' D (vhP + 9 * k) (vbP + k * (84 + D * 20)) k inExt g0
              (numV + g0 * (4 * D)) vEqV soE siE ssE sdE idxS idxD uF uT wF wT ∧
            inExt = wm (wm (vTblP + 5 * k + 4)) ∧
            vEqV = (Fintype.equivFin N.V iv).val ∧
            (∀ r : Fin 4, soE r = (eIdx N ((restPlanSupOutEdges EB.Dg hD iv)[r.val]'(by
              rw [rp_supOutEdges_len]; exact r.isLt))).val) ∧
            (∀ r : Fin 4, siE r = (eIdx N ((restPlanSupInEdges EB.Dg hD iv)[r.val]'(by
              rw [rp_supInEdges_len]; exact r.isLt))).val) ∧
            (∀ r : Fin 4, ssE r = (eIdx N ((incSupSrc N iv)[r.val]'(by
              rw [rp_incSupSrc_len]; exact r.isLt))).val) ∧
            (∀ r : Fin 4, sdE r = (eIdx N ((incSupDst N iv)[r.val]'(by
              rw [rp_incSupDst_len]; exact r.isLt))).val) ∧
            (∀ j : Fin D, idxS j =
              ((incDemSrc N iv)[j.val]'(by rw [rp_incDemSrc_len]; exact j.isLt)).2) ∧
            (∀ j : Fin D, idxD j =
              ((incDemDst N iv)[j.val]'(by rw [rp_incDemDst_len]; exact j.isLt)).1) ∧
            (∀ h : Fin D, uF h = rpArcWd wm aTblP numV D g0 iv.val h.val) ∧
            (∀ h : Fin D, uT h = rpArcWd wm aTblP numV D (g0 + 1) iv.val h.val) ∧
            (∀ i : Fin D, wF i = rpArcWd wm aTblP numV D g0 i.val iv.val) ∧
            (∀ i : Fin D, wT i = rpArcWd wm aTblP numV D (g0 + 1) i.val iv.val)) ∧
        (∀ x, 32 ≤ x → x ∉ restPlanClobs → (x < hp0 ∨ planEnd ≤ x) → wm' x = wm x)) := by
  let D := 2 ^ EB.kD; let hD := two_pow_pos_nat EB.kD
  let P2 := 2 ^ L'; let numV := nX * D * P2; let numG := nX * P2 * 2
  let planPtr := hp0 + restPlanTblSz D; let aP := planPtr + 12
  let ndP := aP + numG * (D * D); let supP := ndP + numV * 3
  let vhP := supP + numG * (4 * D) * 2; let vbP := vhP + numV * 9
  have hVT_rg : 300 ≤ vTblP ∧ vTblP + 5 * numV ≤ hp0 :=
    ⟨le_trans hFg.1 (le_trans (Nat.le_add_right _ _) hFg.2.1),
     le_trans hFg.2.2.1 (le_trans (Nat.le_add_right _ _) hFg.2.2.2)⟩
  have hAT_rg : 300 ≤ aTblP ∧ aTblP + 3 * (numV + numG * (D * D)) ≤ hp0 :=
    ⟨le_trans hVT_rg.1 (le_trans (Nat.le_add_right _ _) hFg.2.2.1), hFg.2.2.2⟩
  have hFg_hp : 300 ≤ oldFg ∧ oldFg + 4 ≤ hp0 :=
    ⟨hFg.1, le_trans hFg.2.1 (le_trans (Nat.le_add_right _ _) hVT_rg.2)⟩
  have h300_hp : 300 ≤ hp0 := le_trans hFg_hp.1 (le_trans (Nat.le_add_right _ _) hFg_hp.2)
  have B := rp_mk_bounds hw EB nX L' hp0 h300_hp hHpEnd
  have hpp300 : 300 ≤ planPtr := le_trans h300_hp (Nat.le_add_right _ _)
  have ha300 : 300 ≤ aP := le_trans hpp300 (Nat.le_add_right _ _)
  have hnd300 : 300 ≤ ndP := le_trans ha300 (Nat.le_add_right _ _)
  have hsup300 : 300 ≤ supP := le_trans hnd300 (Nat.le_add_right _ _)
  have hvh300 : 300 ≤ vhP := le_trans hsup300 (Nat.le_add_right _ _)
  have hnd_vh : ndP ≤ vhP := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have ha_vh : aP ≤ vhP := le_trans (Nat.le_add_right _ _) hnd_vh
  have hsup_vh : supP ≤ vhP := Nat.le_add_right _ _
  have hvh_vb : vhP ≤ vbP := Nat.le_add_right _ _
  dsimp only [hBuildRestPlan, mSeqList]
  refine rp_mono ?_ B.cost_le (fun _ _ h => h)
  refine rp_exec_init hw hwm EB B hLp hFg_hp hVT hAT hs1 hbS hbE hmD hmA
    hNX hCurL hCF hHp fun w4 hw4 h4 => ?_
  refine rp_exec_arrs hw hw4 EB B h4 hAT_rg fun w7 hw7 ha7 hnd7 hsup7 fr74 => ?_
  obtain ⟨hG, hVE, hSO, hSI, hDS, hDD, hSS, hSD⟩ :=
    rp_mk_glob EB B h4 hVT_rg hAT_rg hInP (fun x a b c => fr74 x a b (Or.inl c))
  have h70_hp : ∀ x, 300 ≤ x → x < hp0 → w7 x = wm x := fun x a b =>
    (fr74 x (rp_300_32 a) (rp_300_n78 a)
      (Or.inl (lt_of_lt_of_le b
        (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))).trans
      (h4.fr x (rp_300_32 a) (rp_300_nclob a) (Or.inl b))
  have h7_arc : ∀ g < numG, ∀ i < D, ∀ h < D,
      rpArcWd w7 aTblP numV D g i h = rpArcWd wm aTblP numV D g i h := fun g hg i hi h hh' =>
    let r := rp_rg_arc hAT_rg hg hi hh'; h70_hp _ r.1 r.2
  have hg1_of : ∀ k < numV, ((k / P2) / D * P2 + k % P2) * 2 + 1 < numG := fun k hk => by
    have hix : (k / P2) / D < nX := Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk))
    have hig : k % P2 < P2 := Nat.mod_lt _ B.P2pos
    have h1 : (k / P2) / D * P2 + P2 ≤ nX * P2 := by
      have := Nat.mul_le_mul_right P2 hix; rwa [Nat.succ_mul] at this
    have h2 : (k / P2) / D * P2 + k % P2 < nX * P2 :=
      lt_of_lt_of_le (Nat.add_lt_add_left hig _) h1
    exact (by intro a b h; omega : ∀ a b : ℕ, a < b → a * 2 + 1 < b * 2) _ _ h2
  refine rp_mono (rp_buildVerts_run hw hw7 hG
    (fun k hk => by
      have hiv : (k / P2) % D < D := Nat.mod_lt _ B.Dpos
      have hg1 := hg1_of k hk
      have hg0 := Nat.lt_of_succ_lt hg1
      have hs : ∀ g < numG,
          (∑ h : Fin D, rpArcWd w7 aTblP numV D g ((k / P2) % D) h.val) =
            ∑ h : Fin D, rpArcWd wm aTblP numV D g ((k / P2) % D) h.val := fun g hg =>
        Finset.sum_congr rfl fun h _ => h7_arc g hg _ hiv h.val h.isLt
      have hd' : ∀ g < numG,
          (∑ i : Fin D, rpArcWd w7 aTblP numV D g i.val ((k / P2) % D)) =
            ∑ i : Fin D, rpArcWd wm aTblP numV D g i.val ((k / P2) % D) := fun g hg =>
        Finset.sum_congr rfl fun i _ => h7_arc g hg i.val i.isLt _ hiv
      dsimp only
      rw [hs _ hg0, hs _ hg1, hd' _ hg0, hd' _ hg1]
      exact hUW k hk)
    (fun k hk => by
      let iv : Fin D := ⟨(k / P2) % D, Nat.mod_lt _ B.Dpos⟩
      have hg1 := hg1_of k hk
      have hg0 := Nat.lt_of_succ_lt hg1
      have hs : ∀ g < numG,
          (∑ j : Fin D, rpArcWd w7 aTblP numV D g iv.val (w7 (w4 220 + iv.val * D + j.val))) =
            ∑ h : Fin D, rpArcWd wm aTblP numV D g iv.val h.val := fun g hg =>
        (Finset.sum_congr rfl fun j _ => by
          rw [hDS iv j]; exact h7_arc g hg iv.val iv.isLt _ (Fin.isLt _)).trans
          (rp_sum_incDemSrc_eq EB.Dg hD iv (fun h => rpArcWd wm aTblP numV D g iv.val h.val))
      have hd' : ∀ g < numG,
          (∑ j : Fin D, rpArcWd w7 aTblP numV D g (w7 (w4 221 + iv.val * D + j.val)) iv.val) =
            ∑ i : Fin D, rpArcWd wm aTblP numV D g i.val iv.val := fun g hg =>
        (Finset.sum_congr rfl fun j _ => by
          rw [hDD iv j]; exact h7_arc g hg _ (Fin.isLt _) iv.val iv.isLt).trans
          (rp_sum_incDemDst_eq EB.Dg hD iv (fun i => rpArcWd wm aTblP numV D g i.val iv.val))
      have hsub : ∀ a b c d W : ℕ, a + b + c + d < W → a + c < W ∧ b + d < W := by
        intro a b c d W h; omega
      have huw := hsub _ _ _ _ _ (hUW k hk)
      exact ⟨by
          change (∑ j : Fin D, rpArcWd w7 aTblP numV D _ iv.val
              (w7 (w4 220 + iv.val * D + j.val))) +
            (∑ j : Fin D, rpArcWd w7 aTblP numV D _
              (w7 (w4 221 + iv.val * D + j.val)) iv.val) < _
          rw [hs _ hg0, hd' _ hg0]; exact huw.1,
        by
          change (∑ j : Fin D, rpArcWd w7 aTblP numV D _ iv.val
              (w7 (w4 220 + iv.val * D + j.val))) +
            (∑ j : Fin D, rpArcWd w7 aTblP numV D _
              (w7 (w4 221 + iv.val * D + j.val)) iv.val) < _
          rw [hs _ hg1, hd' _ hg1]; exact huw.2⟩)) le_rfl ?_
  intro w8 _ ⟨hv8, f8⟩
  have h87_hp : ∀ x, 300 ≤ x → x < vhP → w8 x = w7 x := fun x a b =>
    f8 x (rp_300_32 a) (rp_300_nv a) (Or.inl b) (Or.inl (lt_of_lt_of_le b hvh_vb))
  have h84_hdr : ∀ j < 12, w8 (planPtr + j) = w4 (planPtr + j) := fun j hj =>
    let r := rp_rg_1d ⟨hpp300, le_rfl⟩ hj
    (h87_hp _ r.1 (lt_of_lt_of_le r.2 ha_vh)).trans
      (fr74 _ (rp_300_32 r.1) (rp_300_n78 r.1) (Or.inl r.2))
  have h84_s : ∀ s, 32 ≤ s → s < 300 → ¬ ((78 ≤ s ∧ s ≤ 99) ∨ (238 ≤ s ∧ s ≤ 252)) →
      w8 s = w4 s := fun s a b c =>
    (f8 s a c (Or.inl (rp_slot_lt b hvh300))
      (Or.inl (lt_of_lt_of_le (rp_slot_lt b hvh300) hvh_vb))).trans
      (fr74 s a (fun h => c (Or.inl h)) (Or.inl (rp_slot_lt b ha300)))
  rcases h4.hdr with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩
  rcases h4.slots with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, s274, s49⟩
  have hcI : Fintype.card (deg4_matrix_net EB.Dg hD).I = D * D := restPlan_card_I EB.Dg hD
  have hcE : Fintype.card (deg4_matrix_net EB.Dg hD).E = 4 * D := restPlan_card_E EB.Dg hD
  refine ⟨(h84_s 274 (by decide) (by decide) (by decide)).trans s274,
    (h84_s 49 (by decide) (by decide) (by decide)).trans s49, B.end_eq,
    ⟨(h84_hdr 0 (by decide)).trans c0, (h84_hdr 1 (by decide)).trans c1,
     (h84_hdr 2 (by decide)).trans c2, (h84_hdr 3 (by decide)).trans c3,
     (h84_hdr 4 (by decide)).trans c4, (h84_hdr 5 (by decide)).trans c5,
     (h84_hdr 6 (by decide)).trans c6, (h84_hdr 7 (by decide)).trans c7,
     (h84_hdr 8 (by decide)).trans c8, (h84_hdr 9 (by decide)).trans c9,
     (h84_hdr 10 (by decide)).trans c10, (h84_hdr 11 (by decide)).trans c11⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg i
    have hgDD : g * (D * D) + D * D ≤ numG * (D * D) := by
      have := Nat.mul_le_mul_right (D * D) hg; rwa [Nat.succ_mul] at this
    have r := rp_rg_2d ⟨ha300, hnd_vh⟩ hgDD (i.isLt.trans_eq hcI)
    exact (h87_hp _ r.1 r.2).trans (ha7 g hg i)
  · intro k hk
    obtain ⟨n0, n1, n2⟩ := hnd7 k hk
    have h3k : 3 * k + 2 < 3 * numV := by
      have := Nat.mul_le_mul_left 3 hk; rw [Nat.mul_succ] at this; exact this
    have hnd_le : ndP + 3 * numV ≤ vhP := by rw [Nat.mul_comm 3]; exact hsup_vh
    have hr : ∀ j ≤ 2, w8 (ndP + 3 * k + j) = w7 (ndP + 3 * k + j) := fun j hj => by
      have r := rp_rg_1d ⟨hnd300, hnd_le⟩
        (lt_of_le_of_lt (Nat.add_le_add_left hj _) h3k)
      rw [← Nat.add_assoc] at r; exact h87_hp _ r.1 r.2
    exact ⟨(hr 0 (by decide)).trans n0, (hr 1 (by decide)).trans n1, (hr 2 (by decide)).trans n2⟩
  · intro g hg e
    obtain ⟨s0, s1⟩ := hsup7 g hg e
    have hge : g * (4 * D) + e.val < numG * (4 * D) := by
      have h1 := Nat.mul_le_mul_right (4 * D) hg; rw [Nat.succ_mul] at h1
      exact lt_of_lt_of_le (Nat.add_lt_add_left (e.isLt.trans_eq hcE) _) h1
    have h2 : 2 * (g * (4 * D) + e.val) + 1 < 2 * (numG * (4 * D)) := by
      have := Nat.mul_le_mul_left 2 hge; rw [Nat.mul_succ] at this; exact this
    have hsup_le : supP + 2 * (numG * (4 * D)) ≤ vhP := by rw [Nat.mul_comm 2]
    have r1 := rp_rg_1d ⟨hsup300, hsup_le⟩ h2; rw [← Nat.add_assoc] at r1
    have r0 := rp_rg_1d ⟨hsup300, hsup_le⟩ (Nat.lt_of_succ_lt h2)
    exact ⟨(h87_hp _ r0.1 r0.2).trans s0, (h87_hp _ r1.1 r1.2).trans s1⟩
  · intro k hk
    let iv : Fin D := ⟨(k / P2) % D, Nat.mod_lt _ hD⟩
    have hg1 := hg1_of k hk
    have hg0 := Nat.lt_of_succ_lt hg1
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, hv8 k hk, ?_, hVE iv,
      hSO iv, hSI iv, hSS iv, hSD iv,
      fun j => Fin.ext (hDS iv j), fun j => Fin.ext (hDD iv j),
      fun h => h7_arc _ hg0 iv.val iv.isLt h.val h.isLt,
      fun h => h7_arc _ hg1 iv.val iv.isLt h.val h.isLt,
      fun i => h7_arc _ hg0 i.val i.isLt iv.val iv.isLt,
      fun i => h7_arc _ hg1 i.val i.isLt iv.val iv.isLt⟩
    have h5 : 5 * k + 4 < 5 * numV := by
      have := Nat.mul_le_mul_left 5 hk; rw [Nat.mul_succ] at this; exact this
    have r := rp_rg_1d hVT_rg h5; rw [← Nat.add_assoc] at r
    rw [h70_hp _ r.1 r.2]
    exact h70_hp _ (hInP k hk).1 (hInP k hk).2
  · intro x hx hnc hr
    obtain ⟨_, _, h78, _, _, _, _, _, hnv, _, _⟩ := rp_nclob_split hnc
    have hhp_a : hp0 ≤ aP := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hvh9_vb : vhP + 9 * numV ≤ vbP := by rw [Nat.mul_comm 9]
    have hvb_end : vbP ≤ hp0 + restPlanHeapSz EB (nX * P2) :=
      le_trans (Nat.le_add_right _ _) B.end_eq.le
    exact (f8 x hx hnv
        (hr.imp (fun h => lt_of_lt_of_le h (le_trans hhp_a ha_vh))
          (fun h => le_trans hvh9_vb (le_trans hvb_end h)))
        (hr.imp (fun h => lt_of_lt_of_le h (le_trans hhp_a (le_trans ha_vh hvh_vb)))
          (fun h => B.end_eq.le.trans h))).trans <|
      (fr74 x hx h78
        (hr.imp (fun h => lt_of_lt_of_le h hhp_a)
          (fun h => le_trans hvh_vb (le_trans hvb_end h)))).trans <|
      h4.fr x hx hnc
        (hr.imp id (fun h => le_trans ha_vh (le_trans hvh_vb (le_trans hvb_end h))))

/-- Compiled instruction count of `hBuildRestPlan` depends only on `EB`, not on the header
constants `bBitsS`, `bBitsE`, `maxDeg`, `maxArgs`. -/
lemma hBuildRestPlan_instrCount (w : ℕ) (EB : ExplicitLaneSymBlockParams)
    (bBitsS bBitsE maxDeg maxArgs : ℕ) :
    (compileMemStmt w (hBuildRestPlan EB bBitsS bBitsE maxDeg maxArgs)).instrCount =
      (compileMemStmt w (hBuildRestPlan EB 0 0 0 0)).instrCount := by
  have hh : (compileMemStmt w (restPlanWriteHdr EB bBitsS bBitsE maxDeg maxArgs)).instrCount =
      (compileMemStmt w (restPlanWriteHdr EB 0 0 0 0)).instrCount := rfl
  dsimp only [hBuildRestPlan, mSeqList, compileMemStmt, RStmt.instrCount]
  rw [hh]

private lemma rp_fg_facts {w : ℕ} (Rd : RestorationData) (b : Rd.G.Arc → ℕ)
    {nX : ℕ} (eX : Fin nX ≃ Rd.G.X) {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    {oldFg hpLo mid1 hp0 : ℕ} (h300 : 300 ≤ hpLo) (hMid : mid1 ≤ hp0)
    (hFG : FGMem wm oldFg (canonTieSlots Rd b) (restNPosEquiv Rd eX) (restTArcEquiv Rd eX)
      hpLo mid1) :
    let D := Rd.G.d; let P2 := 2 ^ Rd.L'; let numV := nX * D * P2; let numG := nX * P2 * 2
    let vTblP := wm (oldFg + 2); let aTblP := wm (oldFg + 3)
    let cV := restNPosEquiv Rd eX; let cA := restTArcEquiv Rd eX
    let cΓ := restTieGrpEquiv' Rd eX
    (300 ≤ oldFg ∧ oldFg + 4 ≤ vTblP ∧ vTblP + 5 * numV ≤ aTblP ∧
      aTblP + 3 * (numV + numG * (D * D)) ≤ hp0) ∧
    (∀ (γ : Rd.TieGrp) (i h : Fin D),
      rpArcWd wm aTblP numV D (cΓ.symm γ).val i.val h.val =
        Rd.tieWd (Rd.zeroSt b) γ i h) ∧
    (∀ k < numV, 300 ≤ wm (vTblP + 5 * k + 4) ∧ wm (vTblP + 5 * k + 4) < hp0) ∧
    (∀ k < numV,
      let iv := (k / P2) % D; let g0 := ((k / P2) / D * P2 + k % P2) * 2
      (∑ h : Fin D, rpArcWd wm aTblP numV D g0 iv h.val) +
      (∑ h : Fin D, rpArcWd wm aTblP numV D (g0 + 1) iv h.val) +
      (∑ i : Fin D, rpArcWd wm aTblP numV D g0 i.val iv) +
      (∑ i : Fin D, rpArcWd wm aTblP numV D (g0 + 1) i.val iv) < 2 ^ w) ∧
    (∀ k : Fin numV,
      wm (aTblP + 3 * k.val) = (cV.symm ((Rd.tieShape b).src (Sum.inl (cV k)))).val ∧
      wm (aTblP + 3 * k.val + 1) = (cV.symm ((Rd.tieShape b).dst (Sum.inl (cV k)))).val ∧
      (cA.symm (Sum.inl (cV k))).val = k.val) ∧
    (∀ k : Fin numV,
      wm (wm (vTblP + 5 * k.val + 4)) = (cV.symm (Rd.inExt (cV k))).val) := by
  intro D P2 numV numG vTblP aTblP cV cA cΓ
  rcases hFG with ⟨_, _, hlo_fg, hfg_vt, hvt_at, hat_mid, hFG_v, hFG_a⟩
  have harcWd : ∀ (γ : Rd.TieGrp) (i h : Fin D),
      rpArcWd wm aTblP numV D (cΓ.symm γ).val i.val h.val =
        Rd.tieWd (Rd.zeroSt b) γ i h := fun γ i h => by
    have ha := (hFG_a (cA.symm (.inr (γ, (i, h))))).2.2
    have hv : (cA.symm (.inr (γ, (i, h)))).val =
        numV + (cΓ.symm γ).val * (D * D) + (i.val * D + h.val) :=
      rp_tArc_symm_inr Rd eX γ i h
    exact (congrArg (fun idx => wm (aTblP + 3 * idx + 2)) hv.symm).trans
      (ha.trans (congrArg (Rd.tieShape b).b (cA.apply_symm_apply _)))
  refine ⟨⟨le_trans h300 hlo_fg, hfg_vt, hvt_at, le_trans hat_mid hMid⟩, harcWd,
    fun k hk => ?_, fun k hk => ?_, fun k => ?_, fun k => ?_⟩
  · have hdeg : (canonTieSlots Rd b).inDeg (cV ⟨k, hk⟩) = 1 + 2 * D :=
      canonTieSlots_inDeg_eq Rd b _
    have hpos : 0 < (canonTieSlots Rd b).inDeg (cV ⟨k, hk⟩) :=
      (Nat.add_pos_left Nat.one_pos (2 * D)).trans_eq hdeg.symm
    obtain ⟨h1, h2, _⟩ := (hFG_v ⟨k, hk⟩).2.2.2.2 hpos
    exact ⟨le_trans h300 h1, lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) hpos)) (le_trans h2 hMid)⟩
  · let p := cV ⟨k, hk⟩
    obtain ⟨hix, _, hig⟩ := rp_nPos_coords Rd eX ⟨k, hk⟩
    let g0 := ((k / P2) / D * P2 + k % P2) * 2
    have hg0 : ((eX.symm p.1.1).val * P2 + (finVecEquiv Rd.L' p.2).val) * 2 = g0 :=
      congrArg (· * 2) (congrArg₂ (fun ix ig => ix * P2 + ig) hix hig)
    have hgF : (cΓ.symm (false, (p.1.1, p.2))).val = g0 :=
      (canonRest_tieGrp_val Rd eX false p.1.1 p.2).trans
        (by rw [if_neg Bool.false_ne_true, Nat.add_zero]; exact hg0)
    have hgT : (cΓ.symm (true, (p.1.1, p.2))).val = g0 + 1 :=
      (canonRest_tieGrp_val Rd eX true p.1.1 p.2).trans
        (by rw [if_pos rfl]; exact congrArg (· + 1) hg0)
    have hnb : (canonTieSlots Rd b).nBits p < 2 ^ w :=
      (hFG_v ⟨k, hk⟩).2.2.1.symm.trans_lt (hwm (vTblP + 5 * k + 2))
    have e1 : (∑ h : Fin D, rpArcWd wm aTblP numV D g0 ((k / P2) % D) h.val) =
        ∑ h : Fin D, Rd.tieWd (Rd.zeroSt b) (false, (p.1.1, p.2)) p.1.2 h :=
      Finset.sum_congr rfl fun h _ =>
        (congrArg (fun g => rpArcWd wm aTblP numV D g p.1.2.val h.val) hgF.symm).trans
          (harcWd _ p.1.2 h)
    have e2 : (∑ h : Fin D, rpArcWd wm aTblP numV D (g0 + 1) ((k / P2) % D) h.val) =
        ∑ h : Fin D, Rd.tieWd (Rd.zeroSt b) (true, (p.1.1, p.2)) p.1.2 h :=
      Finset.sum_congr rfl fun h _ =>
        (congrArg (fun g => rpArcWd wm aTblP numV D g p.1.2.val h.val) hgT.symm).trans
          (harcWd _ p.1.2 h)
    have e3 : (∑ i : Fin D, rpArcWd wm aTblP numV D g0 i.val ((k / P2) % D)) =
        ∑ i : Fin D, Rd.tieWd (Rd.zeroSt b) (false, (p.1.1, p.2)) i p.1.2 :=
      Finset.sum_congr rfl fun i _ =>
        (congrArg (fun g => rpArcWd wm aTblP numV D g i.val p.1.2.val) hgF.symm).trans
          (harcWd _ i p.1.2)
    have e4 : (∑ i : Fin D, rpArcWd wm aTblP numV D (g0 + 1) i.val ((k / P2) % D)) =
        ∑ i : Fin D, Rd.tieWd (Rd.zeroSt b) (true, (p.1.1, p.2)) i p.1.2 :=
      Finset.sum_congr rfl fun i _ =>
        (congrArg (fun g => rpArcWd wm aTblP numV D g i.val p.1.2.val) hgT.symm).trans
          (harcWd _ i p.1.2)
    have hsum := congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd e1 e2) e3) e4
    exact (hsum.trans (Nat.add_assoc _ _ _)).trans_lt
      (lt_of_le_of_lt (rp_uw_le_nBits Rd b p) hnb)
  · let ak : Fin (numV + numG * (D * D)) :=
      ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩
    have hak : cA ak = Sum.inl (cV k) := padZeroArcEquiv_apply_lt cV _ k
    have ha := hFG_a ak
    exact ⟨ha.1.trans (congrArg (fun e : Rd.TArc => (cV.symm ((Rd.tieShape b).src e)).val) hak),
      ha.2.1.trans (congrArg (fun e : Rd.TArc => (cV.symm ((Rd.tieShape b).dst e)).val) hak),
      (padZeroArcEquiv_symm_inl cV _ (cV k)).trans (congrArg Fin.val (cV.symm_apply_apply k))⟩
  · have hdeg : (canonTieSlots Rd b).inDeg (cV k) = 1 + 2 * D := canonTieSlots_inDeg_eq Rd b _
    have hpos : 0 < (canonTieSlots Rd b).inDeg (cV k) :=
      (Nat.add_pos_left Nat.one_pos (2 * D)).trans_eq hdeg.symm
    have hin0 := ((hFG_v k).2.2.2.2 hpos).2.2 ⟨0, hpos⟩
    exact hin0.1.trans ((congrArg (fun e : Rd.TArc => (cA.symm e).val)
      (congrArg Subtype.val (canonTieSlots_inSlot_zero Rd b (cV k)))).trans
      (padZeroArcEquiv_symm_inl cV _ (Rd.inExt (cV k))))

private lemma rp_mk_plan (Rd : RestorationData) (b : Rd.G.Arc → ℕ) {H' : ℝ}
    (S_rn : ExactRatNormSpec (deg4_matrix_net Rd.Dg Rd.d_pos) H')
    (E : ExplicitS1Realization (deg4_matrix_net Rd.Dg Rd.d_pos) H' S_rn)
    {nX : ℕ} (eX : Fin nX ≃ Rd.G.X)
    {wm wm' : ℕ → ℕ} {vTblP aTblP planPtr planEnd bS bE mD mA : ℕ}
    (h300_pp : 300 ≤ planPtr)
    (hEnd :
      let D := Rd.G.d; let P2 := 2 ^ Rd.L'; let numV := nX * D * P2; let numG := nX * P2 * 2
      planPtr + 12 + numG * (D * D) + numV * 3 + numG * (4 * D) * 2 +
        numV * 9 + numV * (84 + D * 20) = planEnd)
    (hhdr :
      let D := Rd.G.d; let P2 := 2 ^ Rd.L'; let numV := nX * D * P2; let numG := nX * P2 * 2
      let aP := planPtr + 12; let ndP := aP + numG * (D * D)
      let supP := ndP + numV * 3; let vhP := supP + numG * (4 * D) * 2
      wm' planPtr = numV ∧ wm' (planPtr + 1) = numG ∧ wm' (planPtr + 2) = numV ∧
      wm' (planPtr + 3) = bS ∧ wm' (planPtr + 4) = bE ∧
      wm' (planPtr + 5) = s1FrameSize (deg4_matrix_net Rd.Dg Rd.d_pos) E.P ∧
      wm' (planPtr + 6) = mD ∧ wm' (planPtr + 7) = mA ∧
      wm' (planPtr + 8) = aP ∧ wm' (planPtr + 9) = ndP ∧
      wm' (planPtr + 10) = supP ∧ wm' (planPtr + 11) = vhP)
    (haArr :
      let D := Rd.G.d; let P2 := 2 ^ Rd.L'; let numV := nX * D * P2; let numG := nX * P2 * 2
      let N := deg4_matrix_net Rd.Dg Rd.d_pos
      ∀ g < numG, ∀ i : Fin (Fintype.card N.I),
        let ih := (iIdx N).symm i
        wm' (planPtr + 12 + g * (D * D) + i.val) =
          rpArcWd wm aTblP numV D g ih.1.val ih.2.val)
    (hnd :
      let D := Rd.G.d; let P2 := 2 ^ Rd.L'; let numV := nX * D * P2; let numG := nX * P2 * 2
      let ndP := planPtr + 12 + numG * (D * D)
      ∀ k < numV, wm' (ndP + 3 * k) = wm (aTblP + 3 * k) ∧
        wm' (ndP + 3 * k + 1) = wm (aTblP + 3 * k + 1) ∧ wm' (ndP + 3 * k + 2) = k)
    (hsup :
      let D := Rd.G.d; let P2 := 2 ^ Rd.L'; let numV := nX * D * P2; let numG := nX * P2 * 2
      let N := deg4_matrix_net Rd.Dg Rd.d_pos
      let supP := planPtr + 12 + numG * (D * D) + numV * 3
      ∀ g < numG, ∀ e : Fin (Fintype.card N.E),
        let e₀ := (eIdx N).symm e
        let r := supP + 2 * (g * (4 * D) + e.val)
        wm' r = ((g / 2) / P2 * D + (N.supSrc e₀).val) * P2 + (g / 2) % P2 ∧
        wm' (r + 1) = ((g / 2) / P2 * D + (N.supDst e₀).val) * P2 + (g / 2) % P2)
    (hverts :
      let D := Rd.G.d; let P2 := 2 ^ Rd.L'; let numV := nX * D * P2; let numG := nX * P2 * 2
      let N := deg4_matrix_net Rd.Dg Rd.d_pos
      let vhP := planPtr + 12 + numG * (D * D) + numV * 3 + numG * (4 * D) * 2
      let vbP := vhP + numV * 9
      ∀ k < numV,
        let iv : Fin D := ⟨(k / P2) % D, Nat.mod_lt _ Rd.d_pos⟩
        let g0 := ((k / P2) / D * P2 + k % P2) * 2
        ∃ (inExt vEqV : ℕ) (soE siE ssE sdE : Fin 4 → ℕ) (idxS idxD : Fin D → Fin D)
          (uF uT wF wT : Fin D → ℕ),
          rpVertMem wm' D (vhP + 9 * k) (vbP + k * (84 + D * 20)) k inExt g0
            (numV + g0 * (4 * D)) vEqV soE siE ssE sdE idxS idxD uF uT wF wT ∧
          inExt = wm (wm (vTblP + 5 * k + 4)) ∧
          vEqV = (Fintype.equivFin N.V iv).val ∧
          (∀ r : Fin 4, soE r = (eIdx N ((restPlanSupOutEdges Rd.Dg Rd.d_pos iv)[r.val]'(by
            rw [rp_supOutEdges_len]; exact r.isLt))).val) ∧
          (∀ r : Fin 4, siE r = (eIdx N ((restPlanSupInEdges Rd.Dg Rd.d_pos iv)[r.val]'(by
            rw [rp_supInEdges_len]; exact r.isLt))).val) ∧
          (∀ r : Fin 4, ssE r = (eIdx N ((incSupSrc N iv)[r.val]'(by
            rw [rp_incSupSrc_len]; exact r.isLt))).val) ∧
          (∀ r : Fin 4, sdE r = (eIdx N ((incSupDst N iv)[r.val]'(by
            rw [rp_incSupDst_len]; exact r.isLt))).val) ∧
          (∀ j : Fin D, idxS j =
            ((incDemSrc N iv)[j.val]'(by rw [rp_incDemSrc_len]; exact j.isLt)).2) ∧
          (∀ j : Fin D, idxD j =
            ((incDemDst N iv)[j.val]'(by rw [rp_incDemDst_len]; exact j.isLt)).1) ∧
          (∀ h : Fin D, uF h = rpArcWd wm aTblP numV D g0 iv.val h.val) ∧
          (∀ h : Fin D, uT h = rpArcWd wm aTblP numV D (g0 + 1) iv.val h.val) ∧
          (∀ i : Fin D, wF i = rpArcWd wm aTblP numV D g0 i.val iv.val) ∧
          (∀ i : Fin D, wT i = rpArcWd wm aTblP numV D (g0 + 1) i.val iv.val))
    (harcWd : ∀ (γ : Rd.TieGrp) (i h : Fin Rd.G.d),
      rpArcWd wm aTblP (nX * Rd.G.d * 2 ^ Rd.L') Rd.G.d
        ((restTieGrpEquiv' Rd eX).symm γ).val i.val h.val = Rd.tieWd (Rd.zeroSt b) γ i h)
    (hnd_fg : ∀ k : Fin (nX * Rd.G.d * 2 ^ Rd.L'),
      let cV := restNPosEquiv Rd eX; let cA := restTArcEquiv Rd eX
      wm (aTblP + 3 * k.val) = (cV.symm ((Rd.tieShape b).src (Sum.inl (cV k)))).val ∧
      wm (aTblP + 3 * k.val + 1) = (cV.symm ((Rd.tieShape b).dst (Sum.inl (cV k)))).val ∧
      (cA.symm (Sum.inl (cV k))).val = k.val)
    (hinExt_fg : ∀ k : Fin (nX * Rd.G.d * 2 ^ Rd.L'),
      wm (wm (vTblP + 5 * k.val + 4)) =
        ((restNPosEquiv Rd eX).symm (Rd.inExt (restNPosEquiv Rd eX k))).val) :
    let Rz' := fun a => (E.R a).toOuterWireRealization
    let a : Rd.TieGrp → (deg4_matrix_net Rd.Dg Rd.d_pos).I → ℕ :=
      fun γ ih => Rd.tieWd (Rd.zeroSt b) γ ih.1 ih.2
    SubstPlanMem wm' planPtr planEnd S_rn E (restTieGrpEquiv' Rd eX) a
      (canonTieSlots Rd b) (Rd.tiePl b Rz')
      (canonRestSupOut Rd b Rz') (canonRestSupOut_nodup Rd b Rz') (canonRestSupOut_mem Rd b Rz')
      (canonRestSupIn Rd b Rz') (canonRestSupIn_nodup Rd b Rz') (canonRestSupIn_mem Rd b Rz')
      (canonRestDemU Rd b Rz') (canonRestDemU_nodup Rd b Rz') (canonRestDemU_mem Rd b Rz')
      (canonRestDemW Rd b Rz') (canonRestDemW_nodup Rd b Rz') (canonRestDemW_mem Rd b Rz')
      (canonRestSites Rd b Rz') (restNPosEquiv Rd eX) (restTArcEquiv Rd eX)
      (restTieNonDemEquiv Rd b Rz' eX) bS bE mD mA := by
  let D := Rd.G.d; let P2 := 2 ^ Rd.L'; let numV := nX * D * P2; let numG := nX * P2 * 2
  let N := deg4_matrix_net Rd.Dg Rd.d_pos
  let cV := restNPosEquiv Rd eX; let cΓ := restTieGrpEquiv' Rd eX
  let aP := planPtr + 12; let ndP := aP + numG * (D * D)
  let supP := ndP + numV * 3; let vhP := supP + numG * (4 * D) * 2
  let vbP := vhP + numV * 9
  rcases hhdr with ⟨hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7, hh8, hh9, hh10, hh11⟩
  have hvb_end : vbP ≤ planEnd := le_trans (Nat.le_add_right _ _) hEnd.le
  have hvh_end : vhP + 9 * numV ≤ planEnd := by rw [Nat.mul_comm 9]; exact hvb_end
  have hsup_end : supP + 2 * (numG * (4 * D)) ≤ planEnd := by
    rw [Nat.mul_comm 2]; exact le_trans (Nat.le_add_right _ _) hvb_end
  have hnd_end : ndP + 3 * numV ≤ planEnd := by
    rw [Nat.mul_comm 3]; exact le_trans (Nat.le_add_right _ _) hsup_end
  have ha_end : aP + numG * (D * D) ≤ planEnd := le_trans (Nat.le_add_right _ _) hnd_end
  have hpp_end : planPtr + 12 ≤ planEnd := le_trans (Nat.le_add_right _ _) ha_end
  have h300_a : 300 ≤ aP := le_trans h300_pp (Nat.le_add_right _ _)
  have h300_nd : 300 ≤ ndP := le_trans h300_a (Nat.le_add_right _ _)
  have h300_sup : 300 ≤ supP := le_trans h300_nd (Nat.le_add_right _ _)
  have h300_vh : 300 ≤ vhP := le_trans h300_sup (Nat.le_add_right _ _)
  have h300_vb : 300 ≤ vbP := le_trans h300_vh (Nat.le_add_right _ _)
  have hcI : Fintype.card N.I = D * D := restPlan_card_I Rd.Dg Rd.d_pos
  have hcE : Fintype.card N.E = 4 * D := restPlan_card_E Rd.Dg Rd.d_pos
  refine
    { hdr_numV := hh0, hdr_numG := hh1, hdr_numND := hh2, hdr_bS := hh3, hdr_bE := hh4
      hdr_s1Sz := hh5, hdr_maxDeg := hh6, hdr_maxArgs := hh7
      range_hdr := ⟨h300_pp, hpp_end⟩
      range_aArr := by rw [hh8, hcI]; exact ⟨h300_a, ha_end⟩
      range_ndArcs := by rw [hh9]; exact ⟨h300_nd, hnd_end⟩
      range_supArcs := by rw [hh10, hcE]; exact ⟨h300_sup, hsup_end⟩
      range_vertHdr := by rw [hh11]; exact ⟨h300_vh, hvh_end⟩
      aArr_eq := fun γ i => by
        have hγ : (cΓ.symm (cΓ γ)).val = γ.val := congrArg Fin.val (cΓ.symm_apply_apply γ)
        have haddr : wm' (planPtr + 8) + γ.val * Fintype.card N.I + i.val =
            aP + γ.val * (D * D) + i.val :=
          congrArg (· + i.val) (congrArg₂ HAdd.hAdd hh8 (congrArg (γ.val * ·) hcI))
        exact (congrArg wm' haddr).trans ((haArr γ.val γ.isLt i).trans
          ((congrArg (fun g => rpArcWd wm aTblP numV D g
            ((iIdx N).symm i).1.val ((iIdx N).symm i).2.val) hγ.symm).trans
            (harcWd (cΓ γ) _ _)))
      ndArcs_eq := fun k => by
        obtain ⟨n0, n1, n2⟩ := hnd k.val k.isLt
        obtain ⟨f0, f1, f2⟩ := hnd_fg k
        have haddr : wm' (planPtr + 9) + 3 * k.val = ndP + 3 * k.val :=
          congrArg (· + 3 * k.val) hh9
        exact ⟨(congrArg wm' haddr).trans (n0.trans f0),
          (congrArg (fun r => wm' (r + 1)) haddr).trans (n1.trans f1),
          (congrArg (fun r => wm' (r + 2)) haddr).trans (n2.trans f2.symm)⟩
      supArcs_eq := fun γ e => by
        obtain ⟨s0, s1⟩ := hsup γ.val γ.isLt e
        obtain ⟨hix, hig⟩ := rp_tieGrp_coords Rd eX γ
        have haddr : wm' (planPtr + 10) + 2 * (γ.val * Fintype.card N.E + e.val) =
            supP + 2 * (γ.val * (4 * D) + e.val) :=
          congrArg₂ HAdd.hAdd hh10
            (congrArg (fun t => 2 * (t + e.val)) (congrArg (γ.val * ·) hcE))
        exact ⟨(congrArg wm' haddr).trans (s0.trans
            (congrArg₂ (fun ix ig => (ix * D + (N.supSrc ((eIdx N).symm e)).val) * P2 + ig)
              hix.symm hig.symm)),
          (congrArg (fun r => wm' (r + 1)) haddr).trans (s1.trans
            (congrArg₂ (fun ix ig => (ix * D + (N.supDst ((eIdx N).symm e)).val) * P2 + ig)
              hix.symm hig.symm))⟩
      vert_ok := fun wIdx => by
        obtain ⟨inExt, vEqV, soE, siE, ssE, sdE, idxS, idxD, uF, uT, wF, wT,
          hVm, hinE, hvE, hSO, hSI, hSS, hSD, hIS, hID, huF, huT, hwF, hwT⟩ :=
          hverts wIdx.val wIdx.isLt
        let p := cV wIdx
        let g0 := ((wIdx.val / P2) / D * P2 + wIdx.val % P2) * 2
        obtain ⟨hix, _, hig⟩ := rp_nPos_coords Rd eX wIdx
        have hg0 : g0 = ((eX.symm p.1.1).val * P2 + (finVecEquiv Rd.L' p.2).val) * 2 :=
          congrArg (· * 2) (congrArg₂ (fun ix ig => ix * P2 + ig) hix.symm hig.symm)
        have hgF : (cΓ.symm (false, (p.1.1, p.2))).val = g0 :=
          (canonRest_tieGrp_val Rd eX false p.1.1 p.2).trans
            (by rw [if_neg Bool.false_ne_true, Nat.add_zero]; exact hg0.symm)
        have hgT : (cΓ.symm (true, (p.1.1, p.2))).val = g0 + 1 :=
          (canonRest_tieGrp_val Rd eX true p.1.1 p.2).trans
            (by rw [if_pos rfl]; exact congrArg (· + 1) hg0.symm)
        have hvb_le : vbP + wIdx.val * (84 + D * 20) + (84 + D * 20) ≤ planEnd := by
          have h1 : wIdx.val * (84 + D * 20) + (84 + D * 20) ≤ numV * (84 + D * 20) := by
            have := Nat.mul_le_mul_right (84 + D * 20) wIdx.isLt
            rwa [Nat.succ_mul] at this
          exact ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left h1 vbP)).trans hEnd.le
        have hVm' : rpVertMem wm' D (wm' (planPtr + 11) + 9 * wIdx.val)
            (vbP + wIdx.val * (84 + D * 20)) wIdx.val inExt g0 (numV + g0 * (4 * D)) vEqV
            soE siE ssE sdE idxS idxD uF uT wF wT := by
          rw [hh11]; exact hVm
        exact rp_vert_ok_of_mem Rd b (fun a => (E.R a).toOuterWireRealization) eX wIdx
          hVm' ⟨le_trans h300_vb (Nat.le_add_right _ _), hvb_le⟩ hg0 rfl
          (hinE.trans (hinExt_fg wIdx)) hvE hSO hSI hSS hSD hIS hID
          (fun h => (huF h).trans
            ((congrArg (fun g => rpArcWd wm aTblP numV D g p.1.2.val h.val) hgF.symm).trans
              (harcWd _ p.1.2 h)))
          (fun h => (huT h).trans
            ((congrArg (fun g => rpArcWd wm aTblP numV D g p.1.2.val h.val) hgT.symm).trans
              (harcWd _ p.1.2 h)))
          (fun i => (hwF i).trans
            ((congrArg (fun g => rpArcWd wm aTblP numV D g i.val p.1.2.val) hgF.symm).trans
              (harcWd _ i p.1.2)))
          (fun i => (hwT i).trans
            ((congrArg (fun g => rpArcWd wm aTblP numV D g i.val p.1.2.val) hgT.symm).trans
              (harcWd _ i p.1.2))) }

/-- Correctness, heap bound, cost bound, and frame of `hBuildRestPlan` for `canonRestPtwSt2`. -/
lemma evalMemStmt_hBuildRestPlan {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams) (cf : CanonCfg) (L' : ℕ) (hn : 2 ≤ EB.kD)
    (hd : cf.G.d = 2 ^ EB.kD) (hL : cf.G.L = EB.kD + L') (b : cf.G.Arc → ℕ)
    (bBitsS bBitsE maxDeg maxArgs : ℕ)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (oldFg hpLo mid1 hp0 : ℕ)
    (h300 : 300 ≤ hpLo) (hMid : mid1 ≤ hp0) (hLp : L' < w)
    (hHpEnd : hp0 + restPlanHeapSz EB (cf.nX * 2 ^ L') < 2 ^ w)
    (hs1 : s1FrameSize (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)) EB.ED.P < 2 ^ w)
    (hbS : bBitsS < 2 ^ w) (hbE : bBitsE < 2 ^ w)
    (hmD : maxDeg < 2 ^ w) (hmA : maxArgs < 2 ^ w)
    (hNX : wm dvCurNX = cf.nX) (hCurL : wm dvCurL = cf.G.L)
    (hCF : wm dvCurFg = oldFg) (hHp : wm dvHeap = hp0)
    (hFG : FGMem wm oldFg
      (canonTieSlots (restData EB.kD L' hn EB.Dg cf.G ⟨hd, hL⟩) b)
      (restNPosEquiv (restData EB.kD L' hn EB.Dg cf.G ⟨hd, hL⟩) cf.eX)
      (restTArcEquiv (restData EB.kD L' hn EB.Dg cf.G ⟨hd, hL⟩) cf.eX) hpLo mid1)
    {rem : ℕ} (hrem : restPlanCost EB (cf.nX * 2 ^ L') w ≤ rem) :
    let Rd := restData EB.kD L' hn EB.Dg cf.G ⟨hd, hL⟩
    let S_rn' := restTransportRatSpec hd.symm EB.Dg (two_pow_pos_nat EB.kD) Rd.d_pos
      (deg4RatSpec EB.Dg (two_pow_pos_nat EB.kD) EB.H_nat)
    let ED' := restTransportED hd.symm EB.Dg (two_pow_pos_nat EB.kD) Rd.d_pos EB.ED
    let Rz' := fun a => (ED'.R a).toOuterWireRealization
    let a : Rd.TieGrp → (deg4_matrix_net Rd.Dg Rd.d_pos).I → ℕ :=
      fun γ ih => Rd.tieWd (Rd.zeroSt b) γ ih.1 ih.2
    let cV := restNPosEquiv Rd cf.eX
    let cA := restTArcEquiv Rd cf.eX
    let cND := restTieNonDemEquiv Rd b Rz' cf.eX
    let cΓ := restTieGrpEquiv' Rd cf.eX
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildRestPlan EB bBitsS bBitsE maxDeg maxArgs) wm om rem =
        some (wm', om, rem') ∧
      rem - restPlanCost EB (cf.nX * 2 ^ L') w ≤ rem' ∧
      (∀ x, wm' x < 2 ^ w) ∧
      hp0 ≤ wm' dvPlanPtr ∧
      wm' dvHeap = hp0 + restPlanHeapSz EB (cf.nX * 2 ^ L') ∧
      SubstPlanMem wm' (wm' dvPlanPtr) (wm' dvHeap) S_rn' ED' cΓ a
        (canonTieSlots Rd b) (Rd.tiePl b Rz')
        (canonRestSupOut Rd b Rz') (canonRestSupOut_nodup Rd b Rz')
          (canonRestSupOut_mem Rd b Rz')
        (canonRestSupIn Rd b Rz') (canonRestSupIn_nodup Rd b Rz')
          (canonRestSupIn_mem Rd b Rz')
        (canonRestDemU Rd b Rz') (canonRestDemU_nodup Rd b Rz')
          (canonRestDemU_mem Rd b Rz')
        (canonRestDemW Rd b Rz') (canonRestDemW_nodup Rd b Rz')
          (canonRestDemW_mem Rd b Rz')
        (canonRestSites Rd b Rz') cV cA cND bBitsS bBitsE maxDeg maxArgs ∧
      (∀ x, 32 ≤ x → x ∉ restPlanClobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  cases cf with
  | mk G nX eX =>
    cases G with
    | mk X d L dst inSlot displ loopless inBij =>
      dsimp only at hd
      subst hd
      intro Rd S_rn' ED' _ _ _ _ _ _
      obtain ⟨hfg_rg, harcWd, hInP, hUW, hnd_fg, hinExt_fg⟩ :=
        rp_fg_facts Rd b eX hwm h300 hMid hFG
      have h300_hp : 300 ≤ hp0 := le_trans hfg_rg.1 (le_trans (Nat.le_add_right _ _)
        (le_trans hfg_rg.2.1 (le_trans (Nat.le_add_right _ _)
          (le_trans hfg_rg.2.2.1 (le_trans (Nat.le_add_right _ _) hfg_rg.2.2.2)))))
      obtain ⟨wm', rem', hev, hrem', hwm', hPP, hHE, hEndEq, hhdr,
        haArr, hnd, hsup, hverts, hfr⟩ :=
        rp_buildRestPlan_exec (R := R) (A := A) (u := u) (Dc := Dc) hw hwm EB hLp
          hfg_rg rfl rfl hInP hUW hHpEnd hs1 hbS hbE hmD hmA hNX (hCurL.trans hL) hCF hHp
          om rem hrem
      refine ⟨wm', rem', hev, hrem', hwm', by rw [hPP]; exact Nat.le_add_right _ _, hHE, ?_,
        fun x hx hnc hr => hfr x hx hnc (by rwa [hHE] at hr)⟩
      rw [hPP, hHE]
      exact rp_mk_plan Rd b S_rn' ED' eX (le_trans h300_hp (Nat.le_add_right _ _))
        hEndEq hhdr haArr hnd hsup hverts harcWd hnd_fg hinExt_fg

end RestPlanMain

end Superlinear.CompressionBridge
