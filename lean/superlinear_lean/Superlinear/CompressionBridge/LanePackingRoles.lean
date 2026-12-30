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

public import Superlinear.CompressionBridge.LanePackingSubst

/-!
# Role Hosts of the Six-Site Substitutions (`compression.md §§4–5`)

S-free descriptions of the hosts of the six sites `A, B, C, D, M, N` of every piece in both
layouts, their new bases, lane translation invariance in the remaining lane `r`, piece keys
`(x, h₀, j₀, q)`, and the tag-offset condition `PhiGood` (bases of `A`, `B`, `D^*` pairwise
distinct for every piece in both layouts).
-/

@[expose] public section

namespace Superlinear.CompressionBridge

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

/-! ### The `C` and `D` endpoints of the `CD` wire of a piece -/

/-- Old arc of the `CD` demand paired with piece `γ`. -/
noncomputable def cdOld (γ : P.Piece) : G.Arc := P.cdArc γ.1 (P.pieceCD γ.1 γ.2)

/-- `U`-coordinate of the thin endpoint `C` of the `CD` wire of piece `γ`. -/
noncomputable def cdU (γ : P.Piece) : Fin (P.m + 2) → ZMod 2 :=
  Sum.elim (fun p => p.1.1) (fun p => p.2.1) (P.pieceCD γ.1 γ.2)

/-- Old position of the thin endpoint `C`. -/
noncomputable def cOld (γ : P.Piece) : G.Pos :=
  if P.thick (G.arcSrc (P.cdOld γ)) then G.arcDst (P.cdOld γ) else G.arcSrc (P.cdOld γ)

/-- Old position of the other endpoint `D`. -/
noncomputable def dOld (γ : P.Piece) : G.Pos :=
  if P.thick (G.arcSrc (P.cdOld γ)) then G.arcSrc (P.cdOld γ) else G.arcDst (P.cdOld γ)

lemma cdU_thin (γ : P.Piece) : dot (P.col γ.1.1) (P.cdU γ) = 0 := by
  unfold cdU
  generalize P.pieceCD γ.1 γ.2 = i
  rcases i with p | p
  · exact p.1.2
  · exact p.2.2.1

lemma cOld_eq (γ : P.Piece) : P.cOld γ = P.cPos γ.1 (P.cdU γ) := by
  unfold cOld cdOld cdU
  generalize P.pieceCD γ.1 γ.2 = i
  rcases i with p | p
  · have h : ¬ P.thick (G.arcSrc (P.cdArc γ.1 (Sum.inl p))) :=
      P.not_thick_cPos γ.1 p.1.1 p.1.2
    rw [if_neg h]
    rfl
  · rw [if_pos (P.thick_cdArc_inr γ.1 p)]
    exact P.cdArc_inr_dst γ.1 p

lemma dOld_of_inl (γ : P.Piece) (p : P.ThinU γ.1.1 × Fin G.d)
    (h : P.pieceCD γ.1 γ.2 = Sum.inl p) :
    P.dOld γ = G.arcDst (G.outArc (P.cPos γ.1 p.1.1) p.2) := by
  unfold dOld cdOld
  rw [h]
  have h' : ¬ P.thick (G.arcSrc (P.cdArc γ.1 (Sum.inl p))) :=
    P.not_thick_cPos γ.1 p.1.1 p.1.2
  rw [if_neg h']
  rfl

lemma dOld_of_inr (γ : P.Piece) (p : Σ h' : Fin G.d, P.InU γ.1.1 h')
    (h : P.pieceCD γ.1 γ.2 = Sum.inr p) :
    P.dOld γ = G.arcSrc (G.inArc (P.cPos γ.1 p.2.1) p.1) := by
  unfold dOld cdOld
  rw [h, if_pos (P.thick_cdArc_inr γ.1 p)]
  rfl

lemma not_thick_cOld (γ : P.Piece) : ¬ P.thick (P.cOld γ) := by
  rw [P.cOld_eq]
  exact P.not_thick_cPos γ.1 _ (P.cdU_thin γ)

/-- The bundle of a position `C(U)` is the bundle it was built from. -/
lemma thinBundle_cPos (β : P.Bundle) (U : Fin (P.m + 2) → ZMod 2) :
    P.thinBundle (P.cPos β U) = β :=
  (P.cPos_inj (P.cPos_thinBundle (P.cPos β U))).1

/-! ### Sites of the substitution as phase-1 positions -/

lemma packSite_zero (S : LaneState G) (γ : P.Piece) :
    P.packSite S γ 0 = Sum.inl (P.bundleA γ.1) :=
  rfl

lemma packSite_one (S : LaneState G) (γ : P.Piece) :
    P.packSite S γ 1 = Sum.inl (P.bundleB γ.1) :=
  rfl

lemma packSite_two (S : LaneState G) (γ : P.Piece) :
    P.packSite S γ 2 = P.phase1Map (P.cOld γ) := by
  unfold cOld
  change (if P.cdRev S (Sum.inr (P.cdSub S γ)) then
      (P.phase3a S).dst (Sum.inr (P.cdSub S γ)) else
      (P.phase3a S).src (Sum.inr (P.cdSub S γ))) = _
  by_cases h : P.thick (G.arcSrc (P.cdOld γ))
  · rw [if_pos (show P.cdRev S (Sum.inr (P.cdSub S γ)) from h), if_pos h]
    rfl
  · rw [if_neg (show ¬ P.cdRev S (Sum.inr (P.cdSub S γ)) from h), if_neg h]
    rfl

lemma packSite_three (S : LaneState G) (γ : P.Piece) :
    P.packSite S γ 3 = P.phase1Map (P.dOld γ) := by
  unfold dOld
  change (if P.cdRev S (Sum.inr (P.cdSub S γ)) then
      (P.phase3a S).src (Sum.inr (P.cdSub S γ)) else
      (P.phase3a S).dst (Sum.inr (P.cdSub S γ))) = _
  by_cases h : P.thick (G.arcSrc (P.cdOld γ))
  · rw [if_pos (show P.cdRev S (Sum.inr (P.cdSub S γ)) from h), if_pos h]
    rfl
  · rw [if_neg (show ¬ P.cdRev S (Sum.inr (P.cdSub S γ)) from h), if_neg h]
    rfl

lemma packSite_four (S : LaneState G) (γ : P.Piece) :
    P.packSite S γ 4 = Sum.inr (Sum.inr (γ, 0)) :=
  rfl

lemma packSite_five (S : LaneState G) (γ : P.Piece) :
    P.packSite S γ 5 = Sum.inr (Sum.inr (γ, 1)) :=
  rfl

/-! ### Role hosts -/

/-- Host `D^*` of the `D` site of piece `γ` in layout `ℓ` (S-free). -/
noncomputable def dHost (ℓ : Bool) (γ : P.Piece) : P.NewPos :=
  P.baseHost ℓ (P.phase1Map (P.dOld γ))

lemma hostD_eq (S : LaneState G) (ℓ : Bool) (γ : P.Piece) : P.hostD S ℓ γ = P.dHost ℓ γ := by
  unfold hostD dHost
  rw [P.packSite_three]

lemma dHost_eq (ℓ : Bool) (γ : P.Piece) :
    P.dHost ℓ γ = if P.thick (P.dOld γ) then P.thickHost (P.dOld γ)
      else if ℓ then P.bundleB (P.thinBundle (P.dOld γ))
      else P.bundleA (P.thinBundle (P.dOld γ)) := by
  unfold dHost phase1Map
  by_cases h : P.thick (P.dOld γ)
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]
    change (if P.thick (P.dOld γ) then _ else _) = _
    rw [if_neg h]

/-- Host of the thin site `C` in layout `ℓ`: `A` (layout 1) or `B` (layout 2). -/
lemma baseHost_cOld (ℓ : Bool) (γ : P.Piece) :
    P.baseHost ℓ (P.phase1Map (P.cOld γ)) = if ℓ then P.bundleB γ.1 else P.bundleA γ.1 := by
  have h := P.not_thick_cOld γ
  have hb : P.thinBundle (P.cOld γ) = γ.1 := by
    rw [P.cOld_eq]
    exact P.thinBundle_cPos _ _
  unfold phase1Map
  rw [if_neg h]
  change (if P.thick (P.cOld γ) then _ else _) = _
  rw [if_neg h, hb]

/-- Hosts of the six sites `A, B, C, D, M, N` of piece `γ` in layout `ℓ`. -/
noncomputable def roleHost (ℓ : Bool) (γ : P.Piece) : Fin 6 → P.NewPos :=
  ![P.bundleA γ.1, P.bundleB γ.1, if ℓ then P.bundleB γ.1 else P.bundleA γ.1, P.dHost ℓ γ,
    if ℓ then P.dHost ℓ γ else P.bundleA γ.1, if ℓ then P.bundleB γ.1 else P.dHost ℓ γ]

lemma layoutHost_packSite (S : LaneState G) (ℓ : Bool) (γ : P.Piece) (v : Fin 6) :
    P.layoutHost S ℓ (P.packSite S γ v) = P.roleHost ℓ γ v := by
  fin_cases v
  · rfl
  · rfl
  · change P.layoutHost S ℓ (P.packSite S γ 2) = _
    rw [P.packSite_two]
    have h := P.not_thick_cOld γ
    have hb := P.baseHost_cOld ℓ γ
    unfold phase1Map at hb ⊢
    rw [if_neg h] at hb ⊢
    exact hb
  · change P.layoutHost S ℓ (P.packSite S γ 3) = P.dHost ℓ γ
    rw [P.packSite_three]
    unfold dHost phase1Map
    by_cases h : P.thick (P.dOld γ)
    · rw [if_pos h]
      rfl
    · rw [if_neg h]
      rfl
  · change P.layoutHost S ℓ (Sum.inr (Sum.inr (γ, 0))) = _
    cases ℓ
    · rfl
    · change P.hostD S true γ = P.dHost true γ
      exact P.hostD_eq S true γ
  · change P.layoutHost S ℓ (Sum.inr (Sum.inr (γ, 1))) = _
    cases ℓ
    · change P.hostD S false γ = P.dHost false γ
      exact P.hostD_eq S false γ
    · rfl

/-! ### New bases of the role hosts and the tag-offset condition -/

/-- New base of `A`. -/
def aBase (γ : P.Piece) : P.NewBase := (P.bundleA γ.1).1

/-- New base of `B`. -/
def bBase (γ : P.Piece) : P.NewBase := (P.bundleB γ.1).1

/-- New base of `D^*` in layout `ℓ`. -/
noncomputable def dBase (ℓ : Bool) (γ : P.Piece) : P.NewBase := (P.dHost ℓ γ).1

lemma aBase_ne_bBase (γ : P.Piece) : P.aBase γ ≠ P.bBase γ := fun h =>
  G.loopless (γ.1.1, γ.1.2.1) (congrArg Prod.fst h).symm

/-- Tag offsets are good: for every piece and both layouts, the new bases of `A`, `B`, `D^*`
are pairwise distinct (`A ≠ B` always holds, `aBase_ne_bBase`). -/
def PhiGood : Prop :=
  ∀ (ℓ : Bool) (γ : P.Piece), P.aBase γ ≠ P.dBase ℓ γ ∧ P.bBase γ ≠ P.dBase ℓ γ

/-! ### Translation invariance in the remaining lane -/

/-- Translate a bundle in the remaining lane. -/
def shiftB (β : P.Bundle) (s : Fin P.L' → ZMod 2) : P.Bundle :=
  (β.1, β.2.1, β.2.2.1, β.2.2.2 + s)

/-- Translate a piece in the remaining lane. -/
def shiftPiece (γ : P.Piece) (s : Fin P.L' → ZMod 2) : P.Piece := (P.shiftB γ.1 s, γ.2)

/-- Old lane vector of a remaining-lane translation. -/
noncomputable def laneShift (s : Fin P.L' → ZMod 2) : G.Lane := P.laneEquiv.symm (0, 0, 0, s)

lemma laneEquiv_laneShift (s : Fin P.L' → ZMod 2) :
    P.laneEquiv (P.laneShift s) = (0, 0, 0, s) :=
  P.laneEquiv.apply_symm_apply _

lemma laneEquiv_symm_add
    (a b : (Fin (P.m + 2) → ZMod 2) × (Fin P.m → ZMod 2) × LaneTag (2 ^ P.m) ×
      (Fin P.L' → ZMod 2)) :
    P.laneEquiv.symm (a + b) = P.laneEquiv.symm a + P.laneEquiv.symm b := by
  apply P.laneEquiv.injective
  rw [P.laneEquiv_add]
  simp

lemma cLane_shift (β : P.Bundle) (s : Fin P.L' → ZMod 2) (U : Fin (P.m + 2) → ZMod 2) :
    P.cLane (P.shiftB β s) U = P.cLane β U + P.laneShift s := by
  unfold cLane laneShift
  rw [← P.laneEquiv_symm_add]
  congr 1
  simp [shiftB]

lemma cPos_shift (β : P.Bundle) (s : Fin P.L' → ZMod 2) (U : Fin (P.m + 2) → ZMod 2) :
    P.cPos (P.shiftB β s) U = ((P.cPos β U).1, (P.cPos β U).2 + P.laneShift s) :=
  Prod.ext rfl (P.cLane_shift β s U)

lemma pieceCD_shift (β : P.Bundle) (s : Fin P.L' → ZMod 2) (q : Fin (lanePackQ (2 ^ P.m))) :
    P.pieceCD (P.shiftB β s) q = P.pieceCD β q :=
  rfl

lemma cdArc_shift (β : P.Bundle) (s : Fin P.L' → ZMod 2) (i : P.CDIdx β) :
    P.cdArc (P.shiftB β s) i = ((P.cdArc β i).1, (P.cdArc β i).2 + P.laneShift s) := by
  rcases i with p | p
  · exact Prod.ext rfl (P.cLane_shift β s p.1.1)
  · change (G.inBase β.1 p.1, P.cLane (P.shiftB β s) p.2.1 + G.displ (G.inBase β.1 p.1)) =
      (G.inBase β.1 p.1, P.cLane β p.2.1 + G.displ (G.inBase β.1 p.1) + P.laneShift s)
    rw [P.cLane_shift, add_right_comm]

lemma cdOld_shift (γ : P.Piece) (s : Fin P.L' → ZMod 2) :
    P.cdOld (P.shiftPiece γ s) = ((P.cdOld γ).1, (P.cdOld γ).2 + P.laneShift s) :=
  P.cdArc_shift γ.1 s (P.pieceCD γ.1 γ.2)

lemma thick_shift (w : G.Pos) (s : Fin P.L' → ZMod 2) :
    P.thick (w.1, w.2 + P.laneShift s) ↔ P.thick w := by
  unfold thick
  rw [P.laneEquiv_add, P.laneEquiv_laneShift]
  simp

lemma dOld_shift (γ : P.Piece) (s : Fin P.L' → ZMod 2) :
    P.dOld (P.shiftPiece γ s) = ((P.dOld γ).1, (P.dOld γ).2 + P.laneShift s) := by
  unfold dOld
  rw [P.cdOld_shift]
  by_cases h : P.thick (G.arcSrc (P.cdOld γ))
  · have h' : P.thick (G.arcSrc ((P.cdOld γ).1, (P.cdOld γ).2 + P.laneShift s)) :=
      (P.thick_shift (G.arcSrc (P.cdOld γ)) s).mpr h
    rw [if_pos h', if_pos h]
    rfl
  · have h' : ¬ P.thick (G.arcSrc ((P.cdOld γ).1, (P.cdOld γ).2 + P.laneShift s)) :=
      fun h' => h ((P.thick_shift (G.arcSrc (P.cdOld γ)) s).mp h')
    rw [if_neg h', if_neg h]
    exact Prod.ext rfl (add_right_comm _ _ _)

lemma thickHost_shift (w : G.Pos) (s : Fin P.L' → ZMod 2) :
    P.thickHost (w.1, w.2 + P.laneShift s) = ((P.thickHost w).1, (P.thickHost w).2 + s) := by
  unfold thickHost
  rw [P.laneEquiv_add, P.laneEquiv_laneShift]
  simp

lemma thinBundle_shift (w : G.Pos) (s : Fin P.L' → ZMod 2) :
    P.thinBundle (w.1, w.2 + P.laneShift s) = P.shiftB (P.thinBundle w) s := by
  unfold thinBundle shiftB
  rw [P.laneEquiv_add, P.laneEquiv_laneShift]
  simp

lemma bundleA_shift (β : P.Bundle) (s : Fin P.L' → ZMod 2) :
    P.bundleA (P.shiftB β s) = ((P.bundleA β).1, (P.bundleA β).2 + s) :=
  rfl

lemma bundleB_shift (β : P.Bundle) (s : Fin P.L' → ZMod 2) :
    P.bundleB (P.shiftB β s) = ((P.bundleB β).1, (P.bundleB β).2 + s) :=
  Prod.ext rfl (add_right_comm _ _ _)

lemma dHost_shift (ℓ : Bool) (γ : P.Piece) (s : Fin P.L' → ZMod 2) :
    P.dHost ℓ (P.shiftPiece γ s) = ((P.dHost ℓ γ).1, (P.dHost ℓ γ).2 + s) := by
  rw [P.dHost_eq, P.dHost_eq, P.dOld_shift]
  by_cases h : P.thick (P.dOld γ)
  · rw [if_pos ((P.thick_shift _ s).mpr h), if_pos h, P.thickHost_shift]
  · rw [if_neg (fun h' => h ((P.thick_shift _ s).mp h')), if_neg h, P.thinBundle_shift]
    cases ℓ
    · exact P.bundleA_shift _ s
    · exact P.bundleB_shift _ s

lemma aBase_shift (γ : P.Piece) (s : Fin P.L' → ZMod 2) :
    P.aBase (P.shiftPiece γ s) = P.aBase γ :=
  rfl

lemma bBase_shift (γ : P.Piece) (s : Fin P.L' → ZMod 2) :
    P.bBase (P.shiftPiece γ s) = P.bBase γ :=
  rfl

lemma dBase_shift (ℓ : Bool) (γ : P.Piece) (s : Fin P.L' → ZMod 2) :
    P.dBase ℓ (P.shiftPiece γ s) = P.dBase ℓ γ := by
  unfold dBase
  rw [P.dHost_shift]

lemma roleHost_shift (ℓ : Bool) (γ : P.Piece) (s : Fin P.L' → ZMod 2) (v : Fin 6) :
    P.roleHost ℓ (P.shiftPiece γ s) v = ((P.roleHost ℓ γ v).1, (P.roleHost ℓ γ v).2 + s) := by
  fin_cases v
  · exact P.bundleA_shift γ.1 s
  · exact P.bundleB_shift γ.1 s
  · cases ℓ
    · exact P.bundleA_shift γ.1 s
    · exact P.bundleB_shift γ.1 s
  · exact P.dHost_shift ℓ γ s
  · cases ℓ
    · exact P.bundleA_shift γ.1 s
    · exact P.dHost_shift true γ s
  · cases ℓ
    · exact P.dHost_shift false γ s
    · exact P.bundleB_shift γ.1 s

/-! ### Piece keys -/

/-- Piece keys `(x, h₀, j₀, q)` (pieces up to the remaining lane). -/
abbrev Key : Type := G.X × Fin G.d × LaneTag (2 ^ P.m) × Fin (lanePackQ (2 ^ P.m))

/-- Piece with key `k` at remaining lane `r`. -/
def pieceOf (k : P.Key) (r : Fin P.L' → ZMod 2) : P.Piece :=
  ((k.1, k.2.1, k.2.2.1, r), k.2.2.2)

/-- Key of a piece. -/
def keyOf (γ : P.Piece) : P.Key := (γ.1.1, γ.1.2.1, γ.1.2.2.1, γ.2)

lemma pieceOf_keyOf (γ : P.Piece) : P.pieceOf (P.keyOf γ) γ.1.2.2.2 = γ :=
  rfl

lemma keyOf_pieceOf (k : P.Key) (r : Fin P.L' → ZMod 2) : P.keyOf (P.pieceOf k r) = k :=
  rfl

lemma shiftPiece_pieceOf (k : P.Key) (r s : Fin P.L' → ZMod 2) :
    P.shiftPiece (P.pieceOf k r) s = P.pieceOf k (r + s) :=
  rfl

lemma pieceOf_eq_shift (k : P.Key) (r : Fin P.L' → ZMod 2) :
    P.pieceOf k r = P.shiftPiece (P.pieceOf k 0) r := by
  rw [P.shiftPiece_pieceOf, zero_add]

/-- Pieces ↔ keys × remaining lanes. -/
def pieceKeyEquiv : P.Piece ≃ P.Key × (Fin P.L' → ZMod 2) where
  toFun γ := (P.keyOf γ, γ.1.2.2.2)
  invFun p := P.pieceOf p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Role host of key `k` at remaining lane `r` = translate of its host at `r = 0`. -/
lemma roleHost_pieceOf (ℓ : Bool) (k : P.Key) (r : Fin P.L' → ZMod 2) (v : Fin 6) :
    P.roleHost ℓ (P.pieceOf k r) v =
      ((P.roleHost ℓ (P.pieceOf k 0) v).1, (P.roleHost ℓ (P.pieceOf k 0) v).2 + r) := by
  rw [P.pieceOf_eq_shift k r, P.roleHost_shift]

end LanePackSetup

end Superlinear.CompressionBridge
