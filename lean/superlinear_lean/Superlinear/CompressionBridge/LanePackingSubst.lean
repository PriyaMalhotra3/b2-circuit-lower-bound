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

public import Superlinear.CompressionBridge.LanePackingCD

/-!
# Six-Site Substitution, Layout Choice, and Packed Lane State (`compression.md §5`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Phase 3b: orient `CD` wires from `C`, six-site substitution of all bundle pieces -/

section LanePackSubstSection

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

noncomputable instance decEqBundle : DecidableEq P.Bundle := Classical.decEq _

noncomputable instance decEqPiece : DecidableEq P.Piece := Classical.decEq _

lemma phase1_ext_of_nonTT (f : G.Arc) (hf : ¬ P.thickThick f) :
    ¬ P.phase1Map (G.arcSrc f) = P.phase1Map (G.arcDst f) := by
  intro h
  unfold phase1Map at h
  by_cases hs : P.thick (G.arcSrc f) <;> by_cases hd : P.thick (G.arcDst f)
  · exact hf ⟨hs, hd⟩
  · rw [if_pos hs, if_neg hd] at h
    exact Sum.inl_ne_inr h
  · rw [if_neg hs, if_pos hd] at h
    exact Sum.inr_ne_inl h
  · rw [if_neg hs, if_neg hd] at h
    have h2 : G.arcSrc f = G.arcDst f := Sum.inl_injective (Sum.inr_injective h)
    exact G.loopless f.1 (congrArg Prod.fst h2).symm

/-- Phase-1 arc of the `CD` demand paired with piece `γ`. -/
noncomputable def cdSub (S : LaneState G) (γ : P.Piece) :
    {e : (P.phase1 S).Arc // ¬ P.thickThick e.1} :=
  ⟨⟨P.cdArc γ.1 (P.pieceCD γ.1 γ.2),
      P.phase1_ext_of_nonTT _ (P.cdArc_not_thickThick γ.1 (P.pieceCD γ.1 γ.2))⟩,
    P.cdArc_not_thickThick γ.1 (P.pieceCD γ.1 γ.2)⟩

/-- Arcs to reverse so that every `CD` wire runs from its thin endpoint `C`. -/
def cdRev (S : LaneState G) : P.Phase3Arc S → Prop
  | Sum.inl _ => False
  | Sum.inr e => P.thick (G.arcSrc e.1.1)

instance decCdRev (S : LaneState G) : DecidablePred (P.cdRev S) := fun e => by
  cases e <;> unfold cdRev <;> infer_instance

/-- Phase 3b: orient every `CD` wire from `C` (`compression.md §4`). -/
noncomputable def phase3b (S : LaneState G) : FGState :=
  @FGState.flip (P.phase3a S) (P.cdRev S) (P.decCdRev S)

theorem closedValue_phase3b (S : LaneState G) : (P.phase3b S).closedValue = S.closedValue :=
  (@FGState.closedValue_flip (P.phase3a S) (P.cdRev S) (P.decCdRev S)).trans
    (P.closedValue_phase3a S)

/-- Demand arcs `(AB, CD)` of the six-site substitution for piece `γ`. -/
noncomputable def packArcOf (S : LaneState G) (γ : P.Piece) : Fin 2 → (P.phase3b S).Arc :=
  ![(Sum.inl γ : P.Phase3Arc S), (Sum.inr (P.cdSub S γ) : P.Phase3Arc S)]

/-- Demand widths `(|AB piece|, |CD wire|)` of the substitution for piece `γ`. -/
noncomputable def pieceDem (S : LaneState G) (γ : P.Piece) : Fin 2 → ℕ :=
  fun i => (P.phase3b S).b (P.packArcOf S γ i)

/-- Site placement of the six sites `A, B, C, D, M, N` for piece `γ`. -/
noncomputable def packSite (S : LaneState G) (γ : P.Piece) : Fin 6 → (P.phase3b S).Pos :=
  ![(Sum.inl (P.bundleA γ.1) : P.Phase1Pos), (Sum.inl (P.bundleB γ.1) : P.Phase1Pos),
    (P.phase3b S).src (P.packArcOf S γ 1), (P.phase3b S).dst (P.packArcOf S γ 1),
    (Sum.inr (Sum.inr (γ, 0)) : P.Phase1Pos), (Sum.inr (Sum.inr (γ, 1)) : P.Phase1Pos)]

lemma packArcOf_inj_aux (S : LaneState G) (γ γ' : P.Piece) (i i' : Fin 2)
    (h : P.packArcOf S γ i = P.packArcOf S γ' i') : γ = γ' ∧ i = i' := by
  fin_cases i <;> fin_cases i'
  · exact ⟨Sum.inl_injective h, rfl⟩
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · have h1 : P.cdSub S γ = P.cdSub S γ' := Sum.inr_injective h
    have h2 : P.cdArc γ.1 (P.pieceCD γ.1 γ.2) = P.cdArc γ'.1 (P.pieceCD γ'.1 γ'.2) :=
      congrArg (fun e => e.1.1) h1
    have h3 := P.cdArc_inj h2
    rcases γ with ⟨β, q⟩
    rcases γ' with ⟨β', q'⟩
    simp only [Sigma.mk.inj_iff] at h3
    obtain ⟨hb, hq⟩ := h3
    subst hb
    have hq' : q = q' := (P.pieceCD β).injective (eq_of_heq hq)
    subst hq'
    exact ⟨rfl, rfl⟩

variable {C₀ : ℝ}
  (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)

/-- Six-site realizations of all pieces (`H' = 63/32`, `compression.md §§2, 5`). -/
noncomputable def pieceReal (S : LaneState G) (γ : P.Piece) :
    OuterWireRealization six_site_net (P.pieceDem S γ) (63 / 32) C₀ :=
  R_fn (P.pieceDem S γ)

/-- Simultaneous six-site demand placement of every `(AB piece, CD wire)` pair. -/
noncomputable def packPlacement (S : LaneState G) :
    FGState.DemandPlacement (P.phase3b S) (familyLocal (P.pieceReal R_fn S)) :=
  FGState.DemandPlacement.ofFamily (P.pieceReal R_fn S) (P.packArcOf S)
    (fun x y h => by
      obtain ⟨hγ, hi⟩ := P.packArcOf_inj_aux S x.1 y.1 x.2 y.2 h
      rcases x with ⟨γ, i⟩
      rcases y with ⟨γ', i'⟩
      simp only at hγ hi
      subst hγ
      subst hi
      rfl)
    (fun _ _ => rfl) (P.packSite S)
    (fun γ i => by fin_cases i <;> rfl)
    (fun γ i => by fin_cases i <;> rfl)

/-- Outer-tuple histories of the packing step: one admitted tuple per piece. -/
abbrev PackIdx (S : LaneState G) : Type :=
  (γ : P.Piece) → {ι // ι ∈ (P.pieceReal R_fn S γ).admitted}

/-- Phase 3: the substituted state for outer-tuple history `ι`. -/
noncomputable def phase3 (S : LaneState G) (ι : P.PackIdx R_fn S) : FGState :=
  (P.packPlacement R_fn S).substState ι

/-- Exact `(18)`: the old closed value is the sum over outer-tuple histories. -/
theorem closedValue_eq_sum_phase3 (S : LaneState G) :
    S.closedValue = ∑ ι : P.PackIdx R_fn S, (P.phase3 R_fn S ι).closedValue :=
  (P.closedValue_phase3b S).symm.trans
    (FGState.closedValue_eq_sum_family (P.packPlacement R_fn S))

end LanePackSetup

end LanePackSubstSection

/-! ### Phase 4: layout choice and the second host merge (`compression.md §5`) -/

section LanePackLayoutSection

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

/-- Host of a phase-1 position other than the fresh `M/N` sites in layout `ℓ`
(`false` = layout 1: thin `C` at `A`; `true` = layout 2: thin `C` at `B`). -/
noncomputable def baseHost (ℓ : Bool) : P.Phase1Pos → P.NewPos
  | Sum.inl h => h
  | Sum.inr (Sum.inl w) =>
      if P.thick w then P.thickHost w
      else if ℓ then P.bundleB (P.thinBundle w) else P.bundleA (P.thinBundle w)
  | Sum.inr (Sum.inr (γ, _)) => P.bundleA γ.1

/-- Host `D^*` of the `D` site of piece `γ` in layout `ℓ`. -/
noncomputable def hostD (S : LaneState G) (ℓ : Bool) (γ : P.Piece) : P.NewPos :=
  P.baseHost ℓ (P.packSite S γ 3)

/-- Phase-4 host map: layout 1 puts `M` at `A`, `N` at `D^*`; layout 2 puts `N` at `B`,
`M` at `D^*` (`compression.md §5`). -/
noncomputable def layoutHost (S : LaneState G) (ℓ : Bool) : P.Phase1Pos → P.NewPos
  | Sum.inr (Sum.inr (γ, k)) =>
      if ℓ then (if k = 0 then P.hostD S ℓ γ else P.bundleB γ.1)
      else (if k = 0 then P.bundleA γ.1 else P.hostD S ℓ γ)
  | p => P.baseHost ℓ p

variable {C₀ : ℝ}
  (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)

noncomputable instance decEqNewPos : DecidableEq P.NewPos := Classical.decEq _

/-- Phase 4 in layout `ℓ`: group all positions into the packed hosts; supplies internal to a
host become local sums (`compression.md §5`). -/
noncomputable def phase4 (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool) : FGState :=
  (P.phase3 R_fn S ι).merge (P.layoutHost S ℓ)

theorem closedValue_phase4 (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool) :
    (P.phase4 R_fn S ι ℓ).closedValue = (P.phase3 R_fn S ι).closedValue :=
  (P.phase3 R_fn S ι).closedValue_merge _

/-- Mass weight `1 / q_e` of a phase-3 arc (six-site supply masses; `1` on old arcs). -/
noncomputable def arcInvMass (S : LaneState G) (ι : P.PackIdx R_fn S) :
    (P.phase3 R_fn S ι).Arc → ℝ :=
  Sum.elim (fun _ => 1) (fun e => 1 / six_site_net.q e.2)

/-- Surviving supply score `∑_{surviving e} b_e^2 / q_e` of layout `ℓ` (`compression.md §5`). -/
noncomputable def survScore (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool) : ℝ :=
  ∑ e : (P.phase3 R_fn S ι).Arc,
    if P.layoutHost S ℓ ((P.phase3 R_fn S ι).src e) =
        P.layoutHost S ℓ ((P.phase3 R_fn S ι).dst e) then 0
    else ((P.phase3 R_fn S ι).b e : ℝ) ^ 2 * P.arcInvMass R_fn S ι e

/-- Global layout choice minimizing the surviving score (ties → layout 1). -/
noncomputable def chooseLayout (S : LaneState G) (ι : P.PackIdx R_fn S) : Bool :=
  decide (P.survScore R_fn S ι true < P.survScore R_fn S ι false)

lemma survScore_choose_le (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool) :
    P.survScore R_fn S ι (P.chooseLayout R_fn S ι) ≤ P.survScore R_fn S ι ℓ := by
  unfold chooseLayout
  by_cases h : P.survScore R_fn S ι true < P.survScore R_fn S ι false
  · rw [decide_eq_true h]
    cases ℓ
    · exact le_of_lt h
    · exact le_rfl
  · rw [decide_eq_false h]
    push Not at h
    cases ℓ
    · exact le_rfl
    · exact h

/-- Packed factor graph of outer-tuple history `ι` in the chosen layout. -/
noncomputable def packedFG (S : LaneState G) (ι : P.PackIdx R_fn S) : FGState :=
  P.phase4 R_fn S ι (P.chooseLayout R_fn S ι)

/-- Exact `(18)` for the packing step up to the final layout grouping. -/
theorem closedValue_eq_sum_packedFG (S : LaneState G) :
    S.closedValue = ∑ ι : P.PackIdx R_fn S, (P.packedFG R_fn S ι).closedValue := by
  refine (P.closedValue_eq_sum_phase3 R_fn S).trans ?_
  exact Finset.sum_congr rfl fun ι _ => (P.closedValue_phase4 R_fn S ι _).symm

end LanePackSetup

end LanePackLayoutSection

end Superlinear.CompressionBridge
