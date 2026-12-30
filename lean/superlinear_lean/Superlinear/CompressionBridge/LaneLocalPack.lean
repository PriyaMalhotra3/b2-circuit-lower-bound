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
public import Superlinear.CompressionBridge.LanePackingStep

/-!
# The Packing Step in Factor-Generic `(18)` Local Form (`compression.md §§4–5`)

* `LaneLocalPack.*_withF`: every move applied to a factor graph `sh.withF F` with arbitrary
  factors `F` on a fixed shape is the target shape with factors `D.apply F`.
* `LanePackSetup.packLoc`: composite `(18)` local data of the whole packing pipeline (phase-1
  merge, bundling, piece split, `CD` flip, six-site substitution, layout merge, padding, part
  split, lane reindexing), depending only on the widths of the lane state.
* `LanePackSetup.closedValue_packChain`: for arbitrary factors `F` on the widths of `S`,
  `closedValue = ∑ ι, closedValue ⟨packed widths, laneOfFG (packLoc.apply F)⟩`.
* `packWidthStep m L'' R_fn`: the packing step as a width step, with the same outer indices,
  graphs, widths and constants as `packShapedStep m L'' R_fn` at the zero-factor state.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

namespace LaneLocalPack

/-! ### Moves on factor graphs with arbitrary factors on a fixed shape -/

theorem eq_withF (X : FGState) {G' : X.shape.Factors} (h : X.F = G') : X = X.shape.withF G' := by
  subst h
  rfl

theorem merge_F_eq (S : FGState) {P' : Type} [Fintype P'] [DecidableEq P'] (π : S.Pos → P') :
    (S.merge π).F = (S.shape.mergeLocal π).apply S.F := by
  funext w x y
  exact S.merge_F_eq π w x y

theorem merge_withF (S : FGState) {P' : Type} [Fintype P'] [DecidableEq P'] (π : S.Pos → P')
    (F' : S.shape.Factors) :
    (S.shape.withF F').merge π = (S.merge π).shape.withF ((S.shape.mergeLocal π).apply F') :=
  eq_withF _ (merge_F_eq (S.shape.withF F') π)

section Concat

variable (S : FGState) {C : Type} [Fintype C] [DecidableEq C] (g : S.Arc → C)
  (csrc cdst : C → S.Pos) (hsrc : ∀ e, S.src e = csrc (g e)) (hdst : ∀ e, S.dst e = cdst (g e))

/-- Local data of `coarsenConcat`. -/
noncomputable def concatLocal : LocalData S.shape (S.coarsenConcat g csrc cdst hsrc hdst).shape :=
  S.shape.coarsenLocal g csrc cdst hsrc hdst (fun c => ∑ e : {e : S.Arc // g e = c}, S.b e.1)
    (fun c => FGState.concatLabelEquiv (fun e : {e : S.Arc // g e = c} => S.b e.1) rfl)

theorem concat_F_eq :
    (S.coarsenConcat g csrc cdst hsrc hdst).F =
      (concatLocal S g csrc cdst hsrc hdst).apply S.F := by
  funext w x y
  exact S.coarsen_F_eq g csrc cdst hsrc hdst (fun c => ∑ e : {e : S.Arc // g e = c}, S.b e.1)
    (fun c => FGState.concatLabelEquiv (fun e : {e : S.Arc // g e = c} => S.b e.1) rfl) w x y

theorem concat_withF (F' : S.shape.Factors) :
    (S.shape.withF F').coarsenConcat g csrc cdst hsrc hdst =
      (S.coarsenConcat g csrc cdst hsrc hdst).shape.withF
        ((concatLocal S g csrc cdst hsrc hdst).apply F') :=
  eq_withF _ (concat_F_eq (S.shape.withF F') g csrc cdst hsrc hdst)

end Concat

section Split

variable (S : FGState) {A : Type} [Fintype A] [DecidableEq A] (g : A → S.Arc) (bA : A → ℕ)
  (hsum : ∀ c, S.b c = ∑ e : {e : A // g e = c}, bA e.1)

/-- Local data of `refineSplit`. -/
noncomputable def splitLocal : LocalData S.shape (S.refineSplit g bA hsum).shape :=
  S.shape.refineLocal g bA fun c =>
    FGState.concatLabelEquiv (fun e : {e : A // g e = c} => bA e.1) (hsum c)

theorem split_F_eq : (S.refineSplit g bA hsum).F = (splitLocal S g bA hsum).apply S.F := by
  funext w x y
  exact S.refine_F_eq g bA
    (fun c => FGState.concatLabelEquiv (fun e : {e : A // g e = c} => bA e.1) (hsum c)) w x y

theorem split_withF (F' : S.shape.Factors) :
    (S.shape.withF F').refineSplit g bA hsum =
      (S.refineSplit g bA hsum).shape.withF ((splitLocal S g bA hsum).apply F') :=
  eq_withF _ (split_F_eq (S.shape.withF F') g bA hsum)

end Split

theorem flip_withF (S : FGState) (rev : S.Arc → Prop) [DecidablePred rev]
    (F' : S.shape.Factors) :
    (S.shape.withF F').flip rev = (S.flip rev).shape.withF ((S.shape.flipLocal rev).apply F') :=
  eq_withF _ (by
    funext w x y
    exact FGState.flip_F_eq (S.shape.withF F') rev w x y)

theorem padZero_withF (S : FGState) (Z : Type) [Fintype Z] [DecidableEq Z] (zsrc zdst : Z → S.Pos)
    (F' : S.shape.Factors) :
    (S.shape.withF F').padZero Z zsrc zdst =
      (S.padZero Z zsrc zdst).shape.withF ((S.shape.padZeroLocal Z zsrc zdst).apply F') :=
  eq_withF _ (by
    funext w x y
    exact FGState.padZero_F_eq (S.shape.withF F') Z zsrc zdst w x y)

/-- A demand placement viewed on the same shape with arbitrary factors. -/
def placeWithF {S : FGState} {L : LocalRealization} (Pl : FGState.DemandPlacement S L)
    (F' : S.shape.Factors) : FGState.DemandPlacement (S.shape.withF F') L where
  arcOf := Pl.arcOf
  inj := Pl.inj
  width := Pl.width
  site := Pl.site
  site_demSrc := Pl.site_demSrc
  site_demDst := Pl.site_demDst

theorem subst_withF (S : FGState) {L : LocalRealization} (Pl : FGState.DemandPlacement S L)
    (ι : L.Idx) (F' : S.shape.Factors) :
    (placeWithF Pl F').substState ι =
      (Pl.substState ι).shape.withF ((S.shape.substLocal Pl.toDummy ι).apply F') :=
  eq_withF _ (by
    funext w x y
    exact FGState.substState_F_eq (S.shape.withF F') (placeWithF Pl F') ι w x y)

theorem toLane_withF (S : FGState) (G : LaneBaseGraph) (ePos : S.Pos ≃ G.Pos)
    (eArc : S.Arc ≃ G.Arc) (hsrc : ∀ e, G.arcSrc (eArc e) = ePos (S.src e))
    (hdst : ∀ e, G.arcDst (eArc e) = ePos (S.dst e)) (F' : S.shape.Factors) :
    (S.shape.withF F').toLane G ePos eArc hsrc hdst = ⟨(S.toLane G ePos eArc hsrc hdst).b,
      laneOfFG ((S.shape.toLaneLocal G ePos eArc hsrc hdst).apply F')⟩ := by
  have h : ((S.shape.withF F').toLane G ePos eArc hsrc hdst).toFG.F =
      (S.shape.toLaneLocal G ePos eArc hsrc hdst).apply F' := by
    funext w x y
    exact FGState.toLane_toFG_F_eq (S.shape.withF F') G ePos eArc hsrc hdst w x y
  have h2 : @laneOfFG G ((S.shape.withF F').toLane G ePos eArc hsrc hdst).b
      ((S.shape.withF F').toLane G ePos eArc hsrc hdst).toFG.F =
      ((S.shape.withF F').toLane G ePos eArc hsrc hdst).F :=
    laneOfFG_laneToFG ((S.shape.withF F').toLane G ePos eArc hsrc hdst).F
  exact (congrArg (fun F'' => (⟨((S.shape.withF F').toLane G ePos eArc hsrc hdst).b, F''⟩ :
    LaneState G)) h2.symm).trans (congrArg (fun F'' =>
      (⟨((S.shape.withF F').toLane G ePos eArc hsrc hdst).b, laneOfFG F''⟩ : LaneState G)) h)

end LaneLocalPack

/-! ### Local data of the packing pipeline -/

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

/-- Phase 3a splits every bundle into pieces whose widths sum to the bundle width. -/
theorem phase3a_hsum (S : LaneState G) (c : (P.phase2 S).Arc) :
    (P.phase2 S).b c = ∑ e : {e : P.Phase3Arc S // P.pieceGroup S e = c}, P.pieceWidth S e.1 := by
  obtain ⟨h, -⟩ : ∃ h, P.phase3a S =
      (P.phase2 S).refineSplit (P.pieceGroup S) (P.pieceWidth S) h := ⟨_, rfl⟩
  exact h c

/-- Phase-1 local data (merge of thick positions into their packed hosts). -/
noncomputable def packLoc1 (S : LaneState G) : LocalData (laneShape G S.b) (P.phase1 S).shape :=
  S.toFG.shape.mergeLocal P.phase1Map

/-- Phase-2 local data (bundle concatenation). -/
noncomputable def packLoc2 (S : LaneState G) : LocalData (P.phase1 S).shape (P.phase2 S).shape :=
  LaneLocalPack.concatLocal (P.phase1 S) (P.bundleGroup S) (P.phase2Src S) (P.phase2Dst S)
    (P.phase2_src_compat S) (P.phase2_dst_compat S)

/-- Phase-3a local data (split of every bundle into `Q` pieces). -/
noncomputable def packLoc3 (S : LaneState G) : LocalData (P.phase2 S).shape (P.phase3a S).shape :=
  LaneLocalPack.splitLocal (P.phase2 S) (P.pieceGroup S) (P.pieceWidth S) (P.phase3a_hsum S)

/-- Phase-3b local data (orientation of the `CD` wires). -/
noncomputable def packLoc4 (S : LaneState G) : LocalData (P.phase3a S).shape (P.phase3b S).shape :=
  @FGShape.flipLocal (P.phase3a S).shape (P.cdRev S) (P.decCdRev S)

theorem phase1_withF (S : LaneState G) (F' : (laneShape G S.b).Factors) :
    ((laneShape G S.b).withF F').merge P.phase1Map =
      (P.phase1 S).shape.withF ((P.packLoc1 S).apply F') :=
  LaneLocalPack.merge_withF S.toFG P.phase1Map F'

theorem phase2_withF (S : LaneState G) (F' : (P.phase1 S).shape.Factors) :
    ((P.phase1 S).shape.withF F').coarsenConcat (P.bundleGroup S) (P.phase2Src S)
        (P.phase2Dst S) (P.phase2_src_compat S) (P.phase2_dst_compat S) =
      (P.phase2 S).shape.withF ((P.packLoc2 S).apply F') :=
  LaneLocalPack.concat_withF (P.phase1 S) (P.bundleGroup S) (P.phase2Src S) (P.phase2Dst S)
    (P.phase2_src_compat S) (P.phase2_dst_compat S) F'

theorem phase3a_withF (S : LaneState G) (F' : (P.phase2 S).shape.Factors) :
    ((P.phase2 S).shape.withF F').refineSplit (P.pieceGroup S) (P.pieceWidth S)
        (P.phase3a_hsum S) = (P.phase3a S).shape.withF ((P.packLoc3 S).apply F') :=
  LaneLocalPack.split_withF (P.phase2 S) (P.pieceGroup S) (P.pieceWidth S) (P.phase3a_hsum S) F'

theorem phase3b_withF (S : LaneState G) (F' : (P.phase3a S).shape.Factors) :
    @FGState.flip ((P.phase3a S).shape.withF F') (P.cdRev S) (P.decCdRev S) =
      (P.phase3b S).shape.withF ((P.packLoc4 S).apply F') :=
  @LaneLocalPack.flip_withF (P.phase3a S) (P.cdRev S) (P.decCdRev S) F'

theorem closedValue_pack1 (S : LaneState G) (F' : (laneShape G S.b).Factors) :
    ((laneShape G S.b).withF F').closedValue =
      ((P.phase1 S).shape.withF ((P.packLoc1 S).apply F')).closedValue := by
  rw [← P.phase1_withF S F']
  exact (FGState.closedValue_merge _ _).symm

theorem closedValue_pack2 (S : LaneState G) (F' : (P.phase1 S).shape.Factors) :
    ((P.phase1 S).shape.withF F').closedValue =
      ((P.phase2 S).shape.withF ((P.packLoc2 S).apply F')).closedValue := by
  rw [← P.phase2_withF S F']
  exact (FGState.closedValue_coarsenConcat _ _ _ _ _ _).symm

theorem closedValue_pack3 (S : LaneState G) (F' : (P.phase2 S).shape.Factors) :
    ((P.phase2 S).shape.withF F').closedValue =
      ((P.phase3a S).shape.withF ((P.packLoc3 S).apply F')).closedValue := by
  rw [← P.phase3a_withF S F']
  exact (FGState.closedValue_refineSplit _ _ _ _).symm

theorem closedValue_pack4 (S : LaneState G) (F' : (P.phase3a S).shape.Factors) :
    ((P.phase3a S).shape.withF F').closedValue =
      ((P.phase3b S).shape.withF ((P.packLoc4 S).apply F')).closedValue := by
  rw [← P.phase3b_withF S F']
  exact (@FGState.closedValue_flip ((P.phase3a S).shape.withF F') (P.cdRev S)
    (P.decCdRev S)).symm

variable {C₀ : ℝ}
  (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)

/-- Phase-3 local data (six-site substitution of all pieces for outer-tuple history `ι`). -/
noncomputable def packLoc5 (S : LaneState G) (ι : P.PackIdx R_fn S) :
    LocalData (P.phase3b S).shape (P.phase3 R_fn S ι).shape :=
  (P.phase3b S).shape.substLocal (P.packPlacement R_fn S).toDummy ι

/-- Phase-4 local data (layout merge in layout `ℓ`). -/
noncomputable def packLoc6 (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool) :
    LocalData (P.phase3 R_fn S ι).shape (P.phase4 R_fn S ι ℓ).shape :=
  (P.phase3 R_fn S ι).shape.mergeLocal (P.layoutHost S ℓ)

/-- Padding local data (zero-width padding arcs). -/
noncomputable def packLoc7 (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool) :
    LocalData (P.phase4 R_fn S ι ℓ).shape (P.phase4Pad R_fn S ι ℓ).shape :=
  (P.phase4 R_fn S ι ℓ).shape.padZeroLocal (P.PadZ ℓ) (fun z => ((z.1.1, z.2) : P.NewPos))
    (fun z => ((P.tagShift z.1.1, z.2) : P.NewPos))

/-- Phase-5 local data (split of surviving supplies into parallel parts). -/
noncomputable def packLoc8 (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) :
    LocalData (P.phase4Pad R_fn S ι ℓ).shape (P.phase5 R_fn hφ hc S ι ℓ).shape :=
  LaneLocalPack.splitLocal (P.phase4Pad R_fn S ι ℓ) (P.packArc R_fn hφ hc S ι ℓ)
    (P.packWidth R_fn hφ hc S ι ℓ) (P.sum_fiber_packWidth R_fn hφ hc S ι ℓ)

/-- Final local data (reindexing onto the packed lane graph). -/
noncomputable def packLoc9 (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) :
    LocalData (P.phase5 R_fn hφ hc S ι ℓ).shape
      (laneShape (P.packedGraphOf hφ hc ℓ) (P.packedLaneAt R_fn hφ hc S ι ℓ).b) :=
  (P.phase5 R_fn hφ hc S ι ℓ).shape.toLaneLocal (P.packedGraphOf hφ hc ℓ) (Equiv.refl _)
    (Equiv.refl _) (P.phase5_src R_fn hφ hc S ι ℓ) (P.phase5_dst R_fn hφ hc S ι ℓ)

/-- Composite `(18)` local data of the packing step for outer-tuple history `ι` in layout `ℓ`. -/
noncomputable def packLoc (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) :
    LocalData (laneShape G S.b)
      (laneShape (P.packedGraphOf hφ hc ℓ) (P.packedLaneAt R_fn hφ hc S ι ℓ).b) :=
  (P.packLoc1 S).comp ((P.packLoc2 S).comp ((P.packLoc3 S).comp ((P.packLoc4 S).comp
    ((P.packLoc5 R_fn S ι).comp ((P.packLoc6 R_fn S ι ℓ).comp ((P.packLoc7 R_fn S ι ℓ).comp
      ((P.packLoc8 R_fn hφ hc S ι ℓ).comp (P.packLoc9 R_fn hφ hc S ι ℓ))))))))

theorem packLoc_apply (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) (F' : (laneShape G S.b).Factors) :
    (P.packLoc R_fn hφ hc S ι ℓ).apply F' =
      (P.packLoc9 R_fn hφ hc S ι ℓ).apply ((P.packLoc8 R_fn hφ hc S ι ℓ).apply
        ((P.packLoc7 R_fn S ι ℓ).apply ((P.packLoc6 R_fn S ι ℓ).apply
          ((P.packLoc5 R_fn S ι).apply ((P.packLoc4 S).apply ((P.packLoc3 S).apply
            ((P.packLoc2 S).apply ((P.packLoc1 S).apply F')))))))) := by
  simp only [packLoc, LocalData.apply_comp]

theorem phase3_withF (S : LaneState G) (ι : P.PackIdx R_fn S) (F' : (P.phase3b S).shape.Factors) :
    (LaneLocalPack.placeWithF (P.packPlacement R_fn S) F').substState ι =
      (P.phase3 R_fn S ι).shape.withF ((P.packLoc5 R_fn S ι).apply F') :=
  LaneLocalPack.subst_withF (P.phase3b S) (P.packPlacement R_fn S) ι F'

theorem phase4_withF (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool)
    (F' : (P.phase3 R_fn S ι).shape.Factors) :
    ((P.phase3 R_fn S ι).shape.withF F').merge (P.layoutHost S ℓ) =
      (P.phase4 R_fn S ι ℓ).shape.withF ((P.packLoc6 R_fn S ι ℓ).apply F') :=
  LaneLocalPack.merge_withF (P.phase3 R_fn S ι) (P.layoutHost S ℓ) F'

theorem phase4Pad_withF (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool)
    (F' : (P.phase4 R_fn S ι ℓ).shape.Factors) :
    ((P.phase4 R_fn S ι ℓ).shape.withF F').padZero (P.PadZ ℓ)
        (fun z => ((z.1.1, z.2) : P.NewPos)) (fun z => ((P.tagShift z.1.1, z.2) : P.NewPos)) =
      (P.phase4Pad R_fn S ι ℓ).shape.withF ((P.packLoc7 R_fn S ι ℓ).apply F') :=
  LaneLocalPack.padZero_withF (P.phase4 R_fn S ι ℓ) (P.PadZ ℓ)
    (fun z => ((z.1.1, z.2) : P.NewPos)) (fun z => ((P.tagShift z.1.1, z.2) : P.NewPos)) F'

theorem phase5_withF (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) (F' : (P.phase4Pad R_fn S ι ℓ).shape.Factors) :
    ((P.phase4Pad R_fn S ι ℓ).shape.withF F').refineSplit (P.packArc R_fn hφ hc S ι ℓ)
        (P.packWidth R_fn hφ hc S ι ℓ) (P.sum_fiber_packWidth R_fn hφ hc S ι ℓ) =
      (P.phase5 R_fn hφ hc S ι ℓ).shape.withF ((P.packLoc8 R_fn hφ hc S ι ℓ).apply F') :=
  LaneLocalPack.split_withF (P.phase4Pad R_fn S ι ℓ) (P.packArc R_fn hφ hc S ι ℓ)
    (P.packWidth R_fn hφ hc S ι ℓ) (P.sum_fiber_packWidth R_fn hφ hc S ι ℓ) F'

theorem lane_withF (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) (F' : (P.phase5 R_fn hφ hc S ι ℓ).shape.Factors) :
    ((P.phase5 R_fn hφ hc S ι ℓ).shape.withF F').toLane (P.packedGraphOf hφ hc ℓ)
        (Equiv.refl _) (Equiv.refl _) (P.phase5_src R_fn hφ hc S ι ℓ)
        (P.phase5_dst R_fn hφ hc S ι ℓ) =
      ⟨(P.packedLaneAt R_fn hφ hc S ι ℓ).b, laneOfFG ((P.packLoc9 R_fn hφ hc S ι ℓ).apply F')⟩ :=
  LaneLocalPack.toLane_withF (P.phase5 R_fn hφ hc S ι ℓ) (P.packedGraphOf hφ hc ℓ)
    (Equiv.refl _) (Equiv.refl _) (P.phase5_src R_fn hφ hc S ι ℓ)
    (P.phase5_dst R_fn hφ hc S ι ℓ) F'

theorem closedValue_pack5 (S : LaneState G) (F' : (P.phase3b S).shape.Factors) :
    ((P.phase3b S).shape.withF F').closedValue = ∑ ι : P.PackIdx R_fn S,
      ((P.phase3 R_fn S ι).shape.withF ((P.packLoc5 R_fn S ι).apply F')).closedValue := by
  rw [FGState.closedValue_eq_sum_family (LaneLocalPack.placeWithF (P.packPlacement R_fn S) F')]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [P.phase3_withF R_fn S ι F']

theorem closedValue_pack6 (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool)
    (F' : (P.phase3 R_fn S ι).shape.Factors) :
    ((P.phase3 R_fn S ι).shape.withF F').closedValue =
      ((P.phase4 R_fn S ι ℓ).shape.withF ((P.packLoc6 R_fn S ι ℓ).apply F')).closedValue := by
  rw [← P.phase4_withF R_fn S ι ℓ F']
  exact (FGState.closedValue_merge _ _).symm

theorem closedValue_pack7 (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool)
    (F' : (P.phase4 R_fn S ι ℓ).shape.Factors) :
    ((P.phase4 R_fn S ι ℓ).shape.withF F').closedValue =
      ((P.phase4Pad R_fn S ι ℓ).shape.withF ((P.packLoc7 R_fn S ι ℓ).apply F')).closedValue := by
  rw [← P.phase4Pad_withF R_fn S ι ℓ F']
  exact (FGState.closedValue_padZero _ _ _ _).symm

theorem closedValue_pack8 (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S)
    (ℓ : Bool) (F' : (P.phase4Pad R_fn S ι ℓ).shape.Factors) :
    ((P.phase4Pad R_fn S ι ℓ).shape.withF F').closedValue =
      ((P.phase5 R_fn hφ hc S ι ℓ).shape.withF
        ((P.packLoc8 R_fn hφ hc S ι ℓ).apply F')).closedValue := by
  rw [← P.phase5_withF R_fn hφ hc S ι ℓ F']
  exact (FGState.closedValue_refineSplit _ _ _ _).symm

theorem closedValue_pack9 (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S)
    (ℓ : Bool) (F' : (P.phase5 R_fn hφ hc S ι ℓ).shape.Factors) :
    ((P.phase5 R_fn hφ hc S ι ℓ).shape.withF F').closedValue =
      (⟨(P.packedLaneAt R_fn hφ hc S ι ℓ).b, laneOfFG ((P.packLoc9 R_fn hφ hc S ι ℓ).apply F')⟩ :
        LaneState (P.packedGraphOf hφ hc ℓ)).closedValue := by
  rw [← P.lane_withF R_fn hφ hc S ι ℓ F']
  exact (FGState.closedValue_toLane _ _ _ _ _ _).symm

/-- `compression.md §§4–5 (18)` for arbitrary factors `F'` on the widths of `S`: the closed value
is the sum over outer-tuple histories of the packed lane states with factors `packLoc.apply F'`
(outer indices, packed graphs and widths are those of the packing step at `S`). -/
theorem closedValue_packChain (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (F' : (laneShape G S.b).Factors) :
    ((laneShape G S.b).withF F').closedValue = ∑ ι : P.PackIdx R_fn S,
      (⟨(P.packedLaneAt R_fn hφ hc S ι (P.chooseLayout R_fn S ι)).b,
        laneOfFG ((P.packLoc R_fn hφ hc S ι (P.chooseLayout R_fn S ι)).apply F')⟩ :
        LaneState (P.packedGraphOf hφ hc (P.chooseLayout R_fn S ι))).closedValue := by
  rw [P.closedValue_pack1 S F', P.closedValue_pack2 S _, P.closedValue_pack3 S _,
    P.closedValue_pack4 S _, P.closedValue_pack5 R_fn S _]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [P.closedValue_pack6 R_fn S ι (P.chooseLayout R_fn S ι) _, P.closedValue_pack7 R_fn S ι _ _,
    P.closedValue_pack8 R_fn hφ hc S ι _ _, P.closedValue_pack9 R_fn hφ hc S ι _ _,
    P.packLoc_apply R_fn hφ hc S ι _ F']

end LanePackSetup

/-! ### The packing step as a width step -/

/-- Lane state with widths `b` and zero factors (evaluates factor-free constructions). -/
def packDummy {G : LaneBaseGraph} (b : G.Arc → ℕ) : LaneState G := ⟨b, fun _ _ _ => 0⟩

/-- The lane packing step as a width step: same outer indices, graphs, widths and constants as
`packShapedStep m L'' R_fn` (evaluated at the zero-factor state with the same widths). -/
noncomputable def packWidthStep (m L'' : ℕ) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀) :
    WidthStep (fun G => G.d = 2 ^ m ∧ G.L = lanePackBits m + L'')
      (fun G => G.d = lanePackDPrime m ∧ G.L = L'') where
  Idx G hG b := ((packShapedStep m L'' R_fn).step G ⟨hG⟩ (packDummy b)).Idx
  fintypeIdx G hG b := ((packShapedStep m L'' R_fn).step G ⟨hG⟩ (packDummy b)).fintypeIdx
  graph G hG b := ((packShapedStep m L'' R_fn).step G ⟨hG⟩ (packDummy b)).graph
  b' G hG b ι := (((packShapedStep m L'' R_fn).step G ⟨hG⟩ (packDummy b)).state ι).b
  loc G hG b ι := (LanePackSetup.ofShape G hG.1 hG.2).packLoc R_fn
    (LanePackSetup.phiGood_ofShape G hG.1 hG.2) (LanePackSetup.ofShape G hG.1 hG.2).roleCounts
    (packDummy b) ι ((LanePackSetup.ofShape G hG.1 hG.2).chooseLayout R_fn (packDummy b) ι)
  next G hG b ι := ((packShapedStep m L'' R_fn).next G ⟨hG⟩ (packDummy b) ι).down
  exact G hG b F := (closedValue_eq_fg F).trans
    ((LanePackSetup.ofShape G hG.1 hG.2).closedValue_packChain R_fn
      (LanePackSetup.phiGood_ofShape G hG.1 hG.2) (LanePackSetup.ofShape G hG.1 hG.2).roleCounts
      (packDummy b) (laneToFG F))
  ρ := (packShapedStep m L'' R_fn).ρ
  c := (packShapedStep m L'' R_fn).c
  κ := (packShapedStep m L'' R_fn).κ
  energy G hG b ι := (packShapedStep m L'' R_fn).energy G ⟨hG⟩ (packDummy b) ι
  pos G hG b ι := (packShapedStep m L'' R_fn).pos G ⟨hG⟩ (packDummy b) ι

lemma packWidthStep_ρ (m L'' : ℕ) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀) :
    (packWidthStep m L'' R_fn).toShapedStep.ρ = (packShapedStep m L'' R_fn).ρ := rfl

lemma packWidthStep_c (m L'' : ℕ) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀) :
    (packWidthStep m L'' R_fn).toShapedStep.c = (packShapedStep m L'' R_fn).c := rfl

lemma packWidthStep_κ (m L'' : ℕ) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀) :
    (packWidthStep m L'' R_fn).toShapedStep.κ = (packShapedStep m L'' R_fn).κ := rfl

end Superlinear.CompressionBridge
