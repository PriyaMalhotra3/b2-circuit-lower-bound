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

public import Superlinear.CompressionBridge.LaneLocalSteps

/-!
# The Restoration Step in Factor-Generic `(18)` Local Form (`compression.md §6`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge


/-! ### Factor congruence and placements with replaced factors -/

lemma LocalData.apply_comp5 {sh₁ sh₂ sh₃ sh₄ sh₅ sh₆ : FGShape} (D₁ : LocalData sh₁ sh₂)
    (D₂ : LocalData sh₂ sh₃) (D₃ : LocalData sh₃ sh₄) (D₄ : LocalData sh₄ sh₅)
    (D₅ : LocalData sh₅ sh₆) (F : sh₁.Factors) :
    (D₁.comp (D₂.comp (D₃.comp (D₄.comp D₅)))).apply F =
      D₅.apply (D₄.apply (D₃.apply (D₂.apply (D₁.apply F)))) := by
  rw [LocalData.apply_comp, LocalData.apply_comp, LocalData.apply_comp, LocalData.apply_comp]

/-- Replacing the factors of a factor graph by pointwise-equal ones preserves the closed value. -/
lemma FGState.closedValue_congr_F (S : FGState) (Φ : S.shape.Factors)
    (h : ∀ w x y, S.F w x y = Φ w x y) : S.closedValue = (S.shape.withF Φ).closedValue :=
  Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun w _ => h w _ _

/-- A demand placement on `sh.withF Φ` transported to `sh.withF Φ'` (placements read only the
shape). -/
def FGState.DemandPlacement.reF {sh : FGShape} {Φ : sh.Factors} {L : LocalRealization}
    (P : FGState.DemandPlacement (sh.withF Φ) L) (Φ' : sh.Factors) :
    FGState.DemandPlacement (sh.withF Φ') L where
  arcOf := P.arcOf
  inj := P.inj
  width := P.width
  site := P.site
  site_demSrc := P.site_demSrc
  site_demDst := P.site_demDst

namespace RestorationData

variable (R : RestorationData) (b : R.G.Arc → ℕ)

/-- Lane state with widths `b` and zero factors (all width data are read from it). -/
abbrev zeroSt : LaneState R.G := ⟨b, fun _ _ _ => 0⟩

/-! ### The tie state in `(18)` local form -/

/-- Kernel of the tie state at `p`: the equality ties of all ties arriving at `p`. -/
noncomputable def tieK (p : R.NPos) (xo : (R.tieState (R.zeroSt b)).shape.OutLab p)
    (yi : (R.tieState (R.zeroSt b)).shape.InLab p) (_ : Unit) : ZMod 2 :=
  (∏ i : Fin R.G.d,
    eqBit (yi ⟨.inr ((true, (p.1.1, p.2)), (i, p.1.2)), rfl⟩)
      (FGState.concatLabelEquiv (R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2) rfl
        (xo ⟨.inl ((p.1.1, p.1.2), p.2), rfl⟩) i)) *
  (∏ i : Fin R.G.d,
    eqBit (yi ⟨.inr ((false, (p.1.1, p.2)), (i, p.1.2)), rfl⟩)
      (labelCast b (R.inArc_eq_inExt p i)
        (FGState.concatLabelEquiv (R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2) rfl
          (yi ⟨.inl (R.inExt p), R.tDst_inExt p⟩) (R.idxShift (R.inExt p).1 i))))

/-- Old outgoing arguments of the tie state: the outgoing ties of `p`. -/
noncomputable def tieOut (p : R.NPos) (xo : (R.tieState (R.zeroSt b)).shape.OutLab p)
    (_ : (R.tieState (R.zeroSt b)).shape.InLab p) (_ : Unit) :
    (laneShape R.G b).OutLab (R.oldPosEquiv.symm.symm p) :=
  fun e => labelCast b (R.G.outArc_eq_of_arcSrc e.2)
    (xo ⟨.inr ((true, (p.1.1, p.2)), (p.1.2, e.1.1.2)), rfl⟩)

/-- Old incoming arguments of the tie state: the incoming-slot ties leaving `p`. -/
noncomputable def tieIn (p : R.NPos) (xo : (R.tieState (R.zeroSt b)).shape.OutLab p)
    (_ : (R.tieState (R.zeroSt b)).shape.InLab p) (_ : Unit) :
    (laneShape R.G b).InLab (R.oldPosEquiv.symm.symm p) :=
  fun e => labelCast b (R.G.inArc_eq_of_arcDst e.2)
    (xo ⟨.inr ((false, (p.1.1, p.2)), (p.1.2, R.G.inSlot e.1.1)), rfl⟩)

/-- `(18)` local data of the tie state (positions re-indexed by `oldPosEquiv`). -/
noncomputable def tieLocal : LocalData (laneShape R.G b) (R.tieState (R.zeroSt b)).shape :=
  @LocalData.ofEquivT (laneShape R.G b) (R.tieState (R.zeroSt b)).shape R.oldPosEquiv.symm
    (fun _ => Unit) (fun _ => inferInstance) (R.tieK b) (R.tieOut b) (R.tieIn b)

theorem tie_F_eq (F : LaneFactors R.G b) (p : R.NPos)
    (xo : (R.tieState (R.zeroSt b)).shape.OutLab p)
    (yi : (R.tieState (R.zeroSt b)).shape.InLab p) :
    (R.tieState ⟨b, F⟩).F p xo yi = (R.tieLocal b).apply (laneToFG F) p xo yi := by
  have hA : F (p.1.1, R.oldLane p.1.2 p.2)
      (fun h => xo ⟨.inr ((true, (p.1.1, p.2)), (p.1.2, h)), rfl⟩)
      (fun h => xo ⟨.inr ((false, (p.1.1, p.2)), (p.1.2, h)), rfl⟩) =
      laneToFG F (R.oldPosEquiv.symm.symm p) (R.tieOut b p xo yi ()) (R.tieIn b p xo yi ()) := by
    refine congrArg₂ (F _) (funext fun h => rfl) (funext fun h => ?_)
    exact (labelCast_congr (fun h' => R.G.inArc (p.1.1, R.oldLane p.1.2 p.2) h') b
      (fun h' => xo ⟨.inr ((false, (p.1.1, p.2)), (p.1.2, h')), rfl⟩)
      (R.G.inSlot_inBase _ h) _ rfl).symm
  have hR : (R.tieLocal b).apply (laneToFG F) p xo yi = R.tieK b p xo yi () *
      laneToFG F (R.oldPosEquiv.symm.symm p) (R.tieOut b p xo yi ()) (R.tieIn b p xo yi ()) :=
    (LocalData.apply_ofEquivT (sh := laneShape R.G b) (sh' := (R.tieState (R.zeroSt b)).shape)
      R.oldPosEquiv.symm (fun _ => Unit) (R.tieK b) (R.tieOut b) (R.tieIn b) (laneToFG F) p xo
      yi).trans (Fintype.sum_unique _)
  rw [hR, ← hA]
  exact (mul_assoc _ _ _).trans (mul_comm _ _)

/-! ### The restoration step in `(18)` local form -/

variable {H' C₀ : ℝ} (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
  OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)

/-- The tie placement read on the dummy state of the tie shape. -/
noncomputable abbrev tiePl : FGState.DemandPlacement (R.tieState (R.zeroSt b)).shape.dummy
    (familyLocal fun γ : R.TieGrp => Rz (fun ih => R.tieWd (R.zeroSt b) γ ih.1 ih.2)) :=
  (R.tiePlacement (R.zeroSt b) Rz).toDummy

/-- Shape after the substitution. -/
noncomputable abbrev shSubst (ι : R.TieIdx (R.zeroSt b) Rz) : FGShape :=
  (R.tieState (R.zeroSt b)).shape.substShape (R.tiePl b Rz) ι

/-- Shape after the merge along `id`. -/
noncomputable abbrev shMerge (ι : R.TieIdx (R.zeroSt b) Rz) : FGShape :=
  (R.shSubst b Rz ι).mergeShape (id : R.NPos → R.NPos)

/-- Shape after the zero-width padding. -/
noncomputable abbrev shPad (ι : R.TieIdx (R.zeroSt b) Rz) : FGShape :=
  (R.shMerge b Rz ι).padZeroShape R.PadArc R.padSrc R.padDst

/-- Composite `(18)` local data of the restoration step for family index `ι`. -/
noncomputable def restLoc (ι : R.TieIdx (R.zeroSt b) Rz) :
    LocalData (laneShape R.G b)
      (laneShape R.newGraph (R.restoredState (R.zeroSt b) Rz ι).b) :=
  (R.tieLocal b).comp (((R.tieState (R.zeroSt b)).shape.substLocal (R.tiePl b Rz) ι).comp
    (((R.shSubst b Rz ι).mergeLocal (id : R.NPos → R.NPos)).comp
      (((R.shMerge b Rz ι).padZeroLocal R.PadArc R.padSrc R.padDst).comp
        ((R.shPad b Rz ι).toLaneLocal R.newGraph R.restPosEquiv
          (R.restArcEquiv (R.zeroSt b) Rz ι) (R.restArcEquiv_src (R.zeroSt b) Rz ι)
          (R.restArcEquiv_dst (R.zeroSt b) Rz ι)))))

/-- Exactness of the restoration step for every family of old factors. -/
lemma rest_e1 (F : LaneFactors R.G b) (Φ₁ : (R.tieState (R.zeroSt b)).shape.Factors)
    (hΦ₁ : (R.tieLocal b).apply (laneToFG F) = Φ₁) :
    (⟨b, F⟩ : LaneState R.G).closedValue =
      ((R.tieState (R.zeroSt b)).shape.withF Φ₁).closedValue := by
  rw [← R.closedValue_tieState ⟨b, F⟩]
  exact FGState.closedValue_congr_F (R.tieState ⟨b, F⟩) Φ₁ fun w x y =>
    (R.tie_F_eq b F w x y).trans (congrFun (congrFun (congrFun hΦ₁ w) x) y)

lemma rest_e2 (Φ₁ : (R.tieState (R.zeroSt b)).shape.Factors) (ι : R.TieIdx (R.zeroSt b) Rz)
    (Φ₂ : (R.shSubst b Rz ι).Factors)
    (hΦ₂ : ((R.tieState (R.zeroSt b)).shape.substLocal (R.tiePl b Rz) ι).apply Φ₁ = Φ₂) :
    (((R.tiePl b Rz).reF Φ₁).substState ι).closedValue =
      ((R.shSubst b Rz ι).withF Φ₂).closedValue :=
  FGState.closedValue_congr_F (((R.tiePl b Rz).reF Φ₁).substState ι) Φ₂ fun w x y =>
    (FGState.substState_F_eq ((R.tieState (R.zeroSt b)).shape.withF Φ₁)
      ((R.tiePl b Rz).reF Φ₁) ι w x y).trans
      (congrFun (congrFun (congrFun hΦ₂ w) x) y)

lemma rest_e3 (ι : R.TieIdx (R.zeroSt b) Rz) (Φ₂ : (R.shSubst b Rz ι).Factors)
    (Φ₃ : (R.shMerge b Rz ι).Factors)
    (hΦ₃ : ((R.shSubst b Rz ι).mergeLocal (id : R.NPos → R.NPos)).apply Φ₂ = Φ₃) :
    ((R.shSubst b Rz ι).withF Φ₂).closedValue = ((R.shMerge b Rz ι).withF Φ₃).closedValue := by
  rw [← FGState.closedValue_merge ((R.shSubst b Rz ι).withF Φ₂) (id : R.NPos → R.NPos)]
  exact FGState.closedValue_congr_F (((R.shSubst b Rz ι).withF Φ₂).merge (id : R.NPos → R.NPos))
    Φ₃ fun w x y => (FGState.merge_F_eq ((R.shSubst b Rz ι).withF Φ₂) (id : R.NPos → R.NPos) w x
      y).trans (congrFun (congrFun (congrFun hΦ₃ w) x) y)

lemma rest_e4 (ι : R.TieIdx (R.zeroSt b) Rz) (Φ₃ : (R.shMerge b Rz ι).Factors)
    (Φ₄ : (R.shPad b Rz ι).Factors)
    (hΦ₄ : ((R.shMerge b Rz ι).padZeroLocal R.PadArc R.padSrc R.padDst).apply Φ₃ = Φ₄) :
    ((R.shMerge b Rz ι).withF Φ₃).closedValue = ((R.shPad b Rz ι).withF Φ₄).closedValue := by
  rw [← FGState.closedValue_padZero ((R.shMerge b Rz ι).withF Φ₃) R.PadArc R.padSrc R.padDst]
  exact FGState.closedValue_congr_F
    (((R.shMerge b Rz ι).withF Φ₃).padZero R.PadArc R.padSrc R.padDst) Φ₄ fun w x y =>
      (FGState.padZero_F_eq ((R.shMerge b Rz ι).withF Φ₃) R.PadArc R.padSrc R.padDst w x
        y).trans (congrFun (congrFun (congrFun hΦ₄ w) x) y)

lemma rest_e5 (ι : R.TieIdx (R.zeroSt b) Rz) (Φ₄ : (R.shPad b Rz ι).Factors)
    (Φ₅ : (laneShape R.newGraph (R.restoredState (R.zeroSt b) Rz ι).b).Factors)
    (hΦ₅ : ((R.shPad b Rz ι).toLaneLocal R.newGraph R.restPosEquiv
      (R.restArcEquiv (R.zeroSt b) Rz ι) (R.restArcEquiv_src (R.zeroSt b) Rz ι)
      (R.restArcEquiv_dst (R.zeroSt b) Rz ι)).apply Φ₄ = Φ₅) :
    ((R.shPad b Rz ι).withF Φ₄).closedValue =
      ((laneShape R.newGraph (R.restoredState (R.zeroSt b) Rz ι).b).withF Φ₅).closedValue := by
  rw [← FGState.closedValue_toLane ((R.shPad b Rz ι).withF Φ₄) R.newGraph R.restPosEquiv
    (R.restArcEquiv (R.zeroSt b) Rz ι) (R.restArcEquiv_src (R.zeroSt b) Rz ι)
    (R.restArcEquiv_dst (R.zeroSt b) Rz ι), ← LaneState.closedValue_toFG]
  exact FGState.closedValue_congr_F (((R.shPad b Rz ι).withF Φ₄).toLane R.newGraph
    R.restPosEquiv (R.restArcEquiv (R.zeroSt b) Rz ι) (R.restArcEquiv_src (R.zeroSt b) Rz ι)
    (R.restArcEquiv_dst (R.zeroSt b) Rz ι)).toFG Φ₅ fun w x y =>
      (FGState.toLane_toFG_F_eq ((R.shPad b Rz ι).withF Φ₄) R.newGraph R.restPosEquiv
        (R.restArcEquiv (R.zeroSt b) Rz ι) (R.restArcEquiv_src (R.zeroSt b) Rz ι)
        (R.restArcEquiv_dst (R.zeroSt b) Rz ι) w x y).trans
        (congrFun (congrFun (congrFun hΦ₅ w) x) y)

theorem restLoc_exact (F : LaneFactors R.G b) :
    (⟨b, F⟩ : LaneState R.G).closedValue = ∑ ι : R.TieIdx (R.zeroSt b) Rz,
      (⟨(R.restoredState (R.zeroSt b) Rz ι).b,
        laneOfFG ((R.restLoc b Rz ι).apply (laneToFG F))⟩ : LaneState R.newGraph).closedValue := by
  rw [R.rest_e1 b F _ rfl,
    FGState.closedValue_eq_sum_family ((R.tiePl b Rz).reF ((R.tieLocal b).apply (laneToFG F)))]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [R.rest_e2 b Rz _ ι _ rfl, R.rest_e3 b Rz ι _ _ rfl, R.rest_e4 b Rz ι _ _ rfl,
    R.rest_e5 b Rz ι _ _ rfl, closedValue_ofFG]
  exact congrArg (fun Φ => ((laneShape R.newGraph (R.restoredState (R.zeroSt b) Rz ι).b).withF
    Φ).closedValue) (LocalData.apply_comp5 _ _ _ _ _ _).symm

end RestorationData

/-! ### The restoration width step -/

/-- The `§6` restoration as a width step, with the same indices, graphs, widths and constants as
`restShapedStep`. -/
noncomputable def restWidthStep (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n)) {H' C₀ : ℝ}
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀) :
    WidthStep (fun G => G.d = 2 ^ n ∧ G.L = n + L') (fun G => G.d = 64 ∧ G.L = L') where
  Idx G hG b := (restData n L' hn Dg G hG).TieIdx (RestorationData.zeroSt _ b)
    (transportRz hG.1.symm Dg (two_pow_pos_nat n) (restData n L' hn Dg G hG).d_pos Rz)
  graph G hG _ _ := (restData n L' hn Dg G hG).newGraph
  b' G hG b ι := ((restData n L' hn Dg G hG).restoredState (RestorationData.zeroSt _ b)
    (transportRz hG.1.symm Dg (two_pow_pos_nat n) (restData n L' hn Dg G hG).d_pos Rz) ι).b
  loc G hG b ι := (restData n L' hn Dg G hG).restLoc b
    (transportRz hG.1.symm Dg (two_pow_pos_nat n) (restData n L' hn Dg G hG).d_pos Rz) ι
  next _ _ _ _ := ⟨rfl, rfl⟩
  exact G hG b F := (restData n L' hn Dg G hG).restLoc_exact b
    (transportRz hG.1.symm Dg (two_pow_pos_nat n) (restData n L' hn Dg G hG).d_pos Rz) F
  ρ := 64 * (1 + 2 * H' / 2 ^ n)
  c := 128 * C₀ / 2 ^ n
  κ := 1
  energy G hG b ι := (restShapedStep n L' hn Dg Rz).energy G ⟨hG⟩ ⟨b, fun _ _ _ => 0⟩ ι
  pos G hG b ι := (restShapedStep n L' hn Dg Rz).pos G ⟨hG⟩ ⟨b, fun _ _ _ => 0⟩ ι

end Superlinear.CompressionBridge
