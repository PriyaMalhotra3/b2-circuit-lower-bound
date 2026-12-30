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

public import Superlinear.CompressionBridge.LanePacking

/-!
# `CD` Demand Partition for the Lane Packing Step (`compression.md §4`)

Every non-thick-to-thick old wire is exactly one `CD` demand of exactly one bundle.

* `cdArc_not_thickThick`: `CD` demands are never thick-to-thick.
* `cdArc_inj`: distinct `CD` demands (over all bundles) are distinct old arcs.
* `cdArc_surj`: every non-thick-to-thick old arc is a `CD` demand (thin sources go to the
  outgoing bundle `(x, h, j + φ_x, g)` of their own slot label `h`; thick-to-thin arcs are
  incoming demands of the bundle of their thin destination).
* Orientation: `cdArc_inl_src`, `cdArc_inr_dst`, `not_thick_cPos`, `thick_cdArc_inr`.
* `cdEquiv : (Σ β, P.CDIdx β) ≃ {f : G.Arc // ¬ P.thickThick f}`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

private lemma two_pow_add_self {n : ℕ} (t : Fin n → ZMod 2) : t + t = 0 := by
  have hz : ∀ z : ZMod 2, z + z = 0 := by decide
  exact funext fun i => hz (t i)

/-- Source of an outgoing `CD` demand: the thin position `C(U)`. -/
lemma cdArc_inl_src (β : P.Bundle) (p : P.ThinU β.1 × Fin G.d) :
    G.arcSrc (P.cdArc β (Sum.inl p)) = P.cPos β p.1.1 :=
  rfl

/-- Destination of an incoming `CD` demand: the thin position `C(U)`. -/
lemma cdArc_inr_dst (β : P.Bundle) (p : Σ h' : Fin G.d, P.InU β.1 h') :
    G.arcDst (P.cdArc β (Sum.inr p)) = P.cPos β p.2.1 :=
  G.arcDst_inArc _ _

/-- Positions `C(U)` with thin `U` are thin. -/
lemma not_thick_cPos (β : P.Bundle) (U : Fin (P.m + 2) → ZMod 2)
    (hU : dot (P.col β.1) U = 0) : ¬ P.thick (P.cPos β U) := by
  rw [P.thick_cPos_iff, hU]
  decide

/-- The source of an incoming `CD` demand is thick. -/
lemma thick_cdArc_inr (β : P.Bundle) (p : Σ h' : Fin G.d, P.InU β.1 h') :
    P.thick (G.arcSrc (P.cdArc β (Sum.inr p))) := by
  obtain ⟨h', U, _, hU1⟩ := p
  change dot (P.col (G.inBase β.1 h').1)
    (P.laneEquiv (P.cLane β U + G.displ (G.inBase β.1 h'))).1 = 1
  rw [P.laneEquiv_add, Prod.fst_add, P.laneEquiv_cLane]
  exact hU1

/-- `CD` demands are never thick-to-thick. -/
theorem cdArc_not_thickThick (β : P.Bundle) (i : P.CDIdx β) :
    ¬ P.thickThick (P.cdArc β i) := by
  rintro ⟨hs, hd⟩
  rcases i with ⟨U, h'⟩ | p
  · exact P.not_thick_cPos β U.1 U.2 hs
  · rw [P.cdArc_inr_dst] at hd
    exact P.not_thick_cPos β p.2.1 p.2.2.1 hd

/-- `C(U)` determines its bundle and `U`. -/
lemma cPos_inj {β β' : P.Bundle} {U U' : Fin (P.m + 2) → ZMod 2}
    (h : P.cPos β U = P.cPos β' U') : β = β' ∧ U = U' := by
  have hx : β.1 = β'.1 := congrArg (fun w : G.Pos => w.1) h
  have hc : P.cLane β U = P.cLane β' U' := congrArg (fun w : G.Pos => w.2) h
  have hl := congrArg P.laneEquiv hc
  rw [P.laneEquiv_cLane, P.laneEquiv_cLane] at hl
  simp only [Prod.mk.injEq] at hl
  obtain ⟨hU, hs, hj, hg⟩ := hl
  rw [hx] at hj
  have hj' : β.2.2.1 = β'.2.2.1 := add_right_cancel hj
  exact ⟨Prod.ext hx (Prod.ext (P.slotEquiv.symm.injective hs) (Prod.ext hj' hg)), hU⟩

/-- Distinct `CD` demands (over all bundles) are distinct old arcs. -/
theorem cdArc_inj {β β' : P.Bundle} {i : P.CDIdx β} {i' : P.CDIdx β'}
    (h : P.cdArc β i = P.cdArc β' i') : (⟨β, i⟩ : Σ β, P.CDIdx β) = ⟨β', i'⟩ := by
  rcases i with ⟨U, h₁⟩ | ⟨h₁, U⟩ <;> rcases i' with ⟨U', h₂⟩ | ⟨h₂, U'⟩
  · have hs : P.cPos β U.1 = P.cPos β' U'.1 := congrArg G.arcSrc h
    obtain ⟨rfl, hU⟩ := P.cPos_inj hs
    have hh : h₁ = h₂ := congrArg (fun f : G.Arc => f.1.2) h
    subst hh
    obtain rfl : U = U' := Subtype.ext hU
    rfl
  · have h1 := P.thick_cdArc_inr β' ⟨h₂, U'⟩
    rw [← h] at h1
    exact absurd h1 (P.not_thick_cPos β U.1 U.2)
  · have h1 := P.thick_cdArc_inr β ⟨h₁, U⟩
    rw [h] at h1
    exact absurd h1 (P.not_thick_cPos β' U'.1 U'.2)
  · have hd := congrArg G.arcDst h
    rw [P.cdArc_inr_dst, P.cdArc_inr_dst] at hd
    obtain ⟨rfl, hU⟩ := P.cPos_inj hd
    have hh := congrArg (fun f : G.Arc => G.inSlot f.1) h
    change G.inSlot (G.inBase (P.cPos β U.1).1 h₁) =
      G.inSlot (G.inBase (P.cPos β U'.1).1 h₂) at hh
    rw [G.inSlot_inBase, G.inSlot_inBase] at hh
    subst hh
    obtain rfl : U = U' := Subtype.ext hU
    rfl

/-- The bundle a thin position `(x, U, h, j, g)` is assigned to: `(x, h, j + φ_x, g)`. -/
noncomputable def thinBundle (w : G.Pos) : P.Bundle :=
  (w.1, P.slotEquiv (P.laneEquiv w.2).2.1, (P.laneEquiv w.2).2.2.1 + P.phi w.1,
    (P.laneEquiv w.2).2.2.2)

/-- Every position is the position `C(U)` of its assigned bundle. -/
lemma cPos_thinBundle (w : G.Pos) : P.cPos (P.thinBundle w) (P.laneEquiv w.2).1 = w := by
  unfold cPos cLane thinBundle
  rw [Equiv.symm_apply_apply, add_assoc, two_pow_add_self, add_zero]
  exact Prod.ext rfl (P.laneEquiv.symm_apply_apply w.2)

/-- Every non-thick-to-thick old arc is a `CD` demand of some bundle. -/
theorem cdArc_surj {f : G.Arc} (hf : ¬ P.thickThick f) : ∃ β i, P.cdArc β i = f := by
  have h01 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
  by_cases hs : P.thick (G.arcSrc f)
  · have hd : ¬ P.thick (G.arcDst f) := fun hd => hf ⟨hs, hd⟩
    have hin : dot (P.col (G.inBase (G.arcDst f).1 (G.inSlot f.1)).1)
        ((P.laneEquiv (G.arcDst f).2).1 +
          (P.displParts (G.inBase (G.arcDst f).1 (G.inSlot f.1))).1) = 1 := by
      change dot (P.col (G.inBase (G.dst f.1) (G.inSlot f.1)).1)
        ((P.laneEquiv (f.2 + G.displ f.1)).1 +
          (P.laneEquiv (G.displ (G.inBase (G.dst f.1) (G.inSlot f.1)))).1) = 1
      rw [G.inBase_dst, P.laneEquiv_add, Prod.fst_add, add_assoc, two_pow_add_self, add_zero]
      exact hs
    refine ⟨P.thinBundle (G.arcDst f),
      Sum.inr ⟨G.inSlot f.1, ⟨(P.laneEquiv (G.arcDst f).2).1, h01 _ hd, hin⟩⟩, ?_⟩
    change G.inArc (P.cPos (P.thinBundle (G.arcDst f)) (P.laneEquiv (G.arcDst f).2).1)
      (G.inSlot f.1) = f
    rw [P.cPos_thinBundle]
    exact G.inArc_eq_of_arcDst rfl
  · refine ⟨P.thinBundle (G.arcSrc f),
      Sum.inl (⟨(P.laneEquiv (G.arcSrc f).2).1, h01 _ hs⟩, f.1.2), ?_⟩
    change G.outArc (P.cPos (P.thinBundle (G.arcSrc f)) (P.laneEquiv (G.arcSrc f).2).1)
      f.1.2 = f
    rw [P.cPos_thinBundle]
    exact G.outArc_eq_of_arcSrc rfl

/-- `CD` demands of all bundles ↔ non-thick-to-thick old arcs (`compression.md §4`). -/
noncomputable def cdEquiv : (Σ β, P.CDIdx β) ≃ {f : G.Arc // ¬ P.thickThick f} :=
  Equiv.ofBijective (fun x => ⟨P.cdArc x.1 x.2, P.cdArc_not_thickThick x.1 x.2⟩)
    ⟨fun x y h => by
      rcases x with ⟨β, i⟩
      rcases y with ⟨β', i'⟩
      exact P.cdArc_inj (congrArg Subtype.val h),
     fun f => by
      obtain ⟨β, i, h⟩ := P.cdArc_surj f.2
      exact ⟨⟨β, i⟩, Subtype.ext h⟩⟩

lemma cdEquiv_apply (x : Σ β, P.CDIdx β) : (P.cdEquiv x).1 = P.cdArc x.1 x.2 :=
  rfl

end LanePackSetup

end Superlinear.CompressionBridge
