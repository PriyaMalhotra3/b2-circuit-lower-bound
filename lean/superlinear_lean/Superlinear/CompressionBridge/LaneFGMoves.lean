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

public import Superlinear.CompressionBridge.LaneBaseAndPacking

/-!
# Exact `(18)` Factor-Graph Moves (`compression.md §3`)

Conversions between `LaneState` and `FGState`, and exact arc regrouping (concatenation /
splitting / zero-width padding) moves.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Slot bijections of a lane base graph -/

namespace LaneBaseGraph

variable (G : LaneBaseGraph)

lemma inArc_arcDst (f : G.Arc) : G.inArc (G.arcDst f) (G.inSlot f.1) = f := by
  have h2 : ∀ y : ZMod 2, y + y = 0 := by decide
  have hb : G.inBase (G.dst f.1) (G.inSlot f.1) = f.1 := G.inBase_dst f.1
  refine Prod.ext hb (funext fun i => ?_)
  change f.2 i + G.displ f.1 i + G.displ (G.inBase (G.dst f.1) (G.inSlot f.1)) i = f.2 i
  rw [hb, add_assoc, h2, add_zero]

lemma outArc_eq_of_arcSrc {f : G.Arc} {w : G.Pos} (h : G.arcSrc f = w) :
    G.outArc w f.1.2 = f := by
  subst h
  rfl

lemma inArc_eq_of_arcDst {f : G.Arc} {w : G.Pos} (h : G.arcDst f = w) :
    G.inArc w (G.inSlot f.1) = f := by
  subst h
  exact G.inArc_arcDst f

/-- Outgoing slots at `w` ↔ actual arcs leaving `w`. -/
def outSlotEquiv (w : G.Pos) : Fin G.d ≃ {e : G.Arc // G.arcSrc e = w} where
  toFun h := ⟨G.outArc w h, G.arcSrc_outArc w h⟩
  invFun e := e.1.1.2
  left_inv _ := rfl
  right_inv e := Subtype.ext (G.outArc_eq_of_arcSrc e.2)

/-- Incoming slots at `w` ↔ actual arcs entering `w`. -/
noncomputable def inSlotEquiv (w : G.Pos) : Fin G.d ≃ {e : G.Arc // G.arcDst e = w} where
  toFun h := ⟨G.inArc w h, G.arcDst_inArc w h⟩
  invFun e := G.inSlot e.1.1
  left_inv h := G.inSlot_inBase w.1 h
  right_inv e := Subtype.ext (G.inArc_eq_of_arcDst e.2)

end LaneBaseGraph

/-! ### (M1) Lane states as factor graphs -/

namespace LaneState

variable {G : LaneBaseGraph} (S : LaneState G)

/-- A lane state viewed as a general factor graph: factor arguments are transported along the
slot bijections `outSlotEquiv` / `inSlotEquiv`. -/
noncomputable def toFG : FGState where
  Pos := G.Pos
  Arc := G.Arc
  src := G.arcSrc
  dst := G.arcDst
  b := S.b
  F w x y := S.F w (fun h => x (G.outSlotEquiv w h)) (fun h => y (G.inSlotEquiv w h))

theorem closedValue_toFG : S.toFG.closedValue = S.closedValue := rfl

end LaneState

/-! ### Label casts -/

/-- Transport of a label string along an equality of arcs. -/
def labelCast {α : Type} (b : α → ℕ) {a a' : α} (h : a = a') (x : Fin (b a) → ZMod 2) :
    Fin (b a') → ZMod 2 :=
  fun i => x (Fin.cast (congrArg b h).symm i)

lemma labelCast_rfl {α : Type} (b : α → ℕ) {a : α} (x : Fin (b a) → ZMod 2) :
    labelCast b rfl x = x := rfl

lemma labelCast_congr {ι α : Type} (φ : ι → α) (b : α → ℕ) (s : ∀ i, Fin (b (φ i)) → ZMod 2)
    {i j : ι} {a : α} (hij : i = j) (h : φ i = a) (h' : φ j = a) :
    labelCast b h (s i) = labelCast b h' (s j) := by
  subst hij
  rfl

lemma labelCast_self {α : Type} (b : α → ℕ) (s : ∀ a, Fin (b a) → ZMod 2) {a a' : α}
    (h : a = a') : labelCast b h (s a) = s a' := by
  subst h
  rfl

/-! ### (M1') Factor graphs with lane structure as lane states -/

namespace FGState

section ToLane

variable (S : FGState) (G : LaneBaseGraph) (ePos : S.Pos ≃ G.Pos) (eArc : S.Arc ≃ G.Arc)

lemma toLane_src_eq (hsrc : ∀ e, G.arcSrc (eArc e) = ePos (S.src e)) {w : G.Pos}
    (e : {e : S.Arc // S.src e = ePos.symm w}) : G.arcSrc (eArc e.1) = w := by
  rw [hsrc, e.2, Equiv.apply_symm_apply]

lemma toLane_dst_eq (hdst : ∀ e, G.arcDst (eArc e) = ePos (S.dst e)) {w : G.Pos}
    (e : {e : S.Arc // S.dst e = ePos.symm w}) : G.arcDst (eArc e.1) = w := by
  rw [hdst, e.2, Equiv.apply_symm_apply]

lemma toLane_out_eq (hsrc : ∀ e, G.arcSrc (eArc e) = ePos (S.src e)) {w : G.Pos}
    (e : {e : S.Arc // S.src e = ePos.symm w}) : eArc.symm (G.outArc w (eArc e.1).1.2) = e.1 := by
  rw [G.outArc_eq_of_arcSrc (S.toLane_src_eq G ePos eArc hsrc e), Equiv.symm_apply_apply]

lemma toLane_in_eq (hdst : ∀ e, G.arcDst (eArc e) = ePos (S.dst e)) {w : G.Pos}
    (e : {e : S.Arc // S.dst e = ePos.symm w}) :
    eArc.symm (G.inArc w (G.inSlot (eArc e.1).1)) = e.1 := by
  rw [G.inArc_eq_of_arcDst (S.toLane_dst_eq G ePos eArc hdst e), Equiv.symm_apply_apply]

/-- A factor graph isomorphic (positions and arcs, commuting with endpoints) to the positions and
actual arcs of a lane base graph `G` gives a lane state over `G`. -/
noncomputable def toLane (hsrc : ∀ e, G.arcSrc (eArc e) = ePos (S.src e))
    (hdst : ∀ e, G.arcDst (eArc e) = ePos (S.dst e)) : LaneState G where
  b f := S.b (eArc.symm f)
  F w x y := S.F (ePos.symm w)
    (fun e => labelCast S.b (S.toLane_out_eq G ePos eArc hsrc e) (x (eArc e.1).1.2))
    (fun e => labelCast S.b (S.toLane_in_eq G ePos eArc hdst e) (y (G.inSlot (eArc e.1).1)))

/-- Reindexing of labels along `eArc`. -/
def toLaneLabelEquiv :
    ((a : S.Arc) → Fin (S.b a) → ZMod 2) ≃ ((f : G.Arc) → Fin (S.b (eArc.symm f)) → ZMod 2) where
  toFun t f := t (eArc.symm f)
  invFun s a := labelCast S.b (eArc.symm_apply_apply a) (s (eArc a))
  left_inv t := funext fun _ => labelCast_self S.b t _
  right_inv s := funext fun f =>
    labelCast_congr (fun f => eArc.symm f) S.b s (eArc.apply_symm_apply f) _ rfl

theorem closedValue_toLane (hsrc : ∀ e, G.arcSrc (eArc e) = ePos (S.src e))
    (hdst : ∀ e, G.arcDst (eArc e) = ePos (S.dst e)) :
    (S.toLane G ePos eArc hsrc hdst).closedValue = S.closedValue := by
  unfold LaneState.closedValue FGState.closedValue
  refine Fintype.sum_equiv (S.toLaneLabelEquiv G eArc).symm _ _ fun s => ?_
  refine Fintype.prod_equiv ePos.symm _ _ fun w => ?_
  change S.F (ePos.symm w) _ _ = S.F (ePos.symm w) _ _
  congr 1
  · funext e
    exact labelCast_congr (fun f => eArc.symm f) S.b s
      (G.outArc_eq_of_arcSrc (S.toLane_src_eq G ePos eArc hsrc e)) _
      (eArc.symm_apply_apply _)
  · funext e
    exact labelCast_congr (fun f => eArc.symm f) S.b s
      (G.inArc_eq_of_arcDst (S.toLane_dst_eq G ePos eArc hdst e)) _
      (eArc.symm_apply_apply _)

end ToLane

/-! ### (M2) Exact arc regrouping -/

section Regroup

/-- Coarse labels ↔ fine labels, given per-coarse-arc label equivalences `enc c`. -/
def regroupLabelEquiv {A C : Type} (g : A → C) (bA : A → ℕ) (bC : C → ℕ)
    (enc : (c : C) → (Fin (bC c) → ZMod 2) ≃ ((e : {e : A // g e = c}) → Fin (bA e.1) → ZMod 2)) :
    ((c : C) → Fin (bC c) → ZMod 2) ≃ ((e : A) → Fin (bA e) → ZMod 2) where
  toFun u e := enc (g e) (u (g e)) ⟨e, rfl⟩
  invFun s c := (enc c).symm (fun e => s e.1)
  left_inv u := by
    funext c
    have h : (fun e : {e : A // g e = c} => enc (g e.1) (u (g e.1)) ⟨e.1, rfl⟩) = enc c (u c) := by
      funext e
      obtain ⟨e, rfl⟩ := e
      rfl
    change (enc c).symm (fun e => enc (g e.1) (u (g e.1)) ⟨e.1, rfl⟩) = u c
    rw [h, Equiv.symm_apply_apply]
  right_inv s := by
    funext e
    change enc (g e) ((enc (g e)).symm (fun e' => s e'.1)) ⟨e, rfl⟩ = s e
    rw [Equiv.apply_symm_apply]

/-- Reindex a sigma type along an equivalence with `Fin m`. -/
def labelSigmaReindex {α : Type} {m : ℕ} (e : α ≃ Fin m) (b : α → ℕ) :
    (Σ a, Fin (b a)) ≃ (Σ i : Fin m, Fin (b (e.symm i))) where
  toFun p := ⟨e p.1, Fin.cast (by rw [e.symm_apply_apply]) p.2⟩
  invFun q := ⟨e.symm q.1, q.2⟩
  left_inv p := Sigma.ext (e.symm_apply_apply p.1)
    ((Fin.heq_ext_iff (congrArg b (e.symm_apply_apply p.1))).2 rfl)
  right_inv q := Sigma.ext (e.apply_symm_apply q.1)
    ((Fin.heq_ext_iff (congrArg (fun i => b (e.symm i)) (e.apply_symm_apply q.1))).2 rfl)

/-- Contiguous block numbering of `Σ i, Fin (w i)` (blocks in `Fintype.equivFin` order). -/
noncomputable def labelBlockEquiv {ι : Type} [Fintype ι] (w : ι → ℕ) :
    (Σ i, Fin (w i)) ≃ Fin (∑ i, w i) :=
  ((labelSigmaReindex (Fintype.equivFin ι) w).trans finSigmaFinEquiv).trans
    (finCongr (Equiv.sum_comp (Fintype.equivFin ι).symm w))

/-- Canonical concatenation: a string of length `N = ∑ i, w i` ↔ one string of length `w i` per
`i` (contiguous blocks, `labelBlockEquiv`). -/
noncomputable def concatLabelEquiv {ι : Type} [Fintype ι] (w : ι → ℕ) {N : ℕ}
    (h : N = ∑ i, w i) : (Fin N → ZMod 2) ≃ ((i : ι) → Fin (w i) → ZMod 2) :=
  (((labelBlockEquiv w).trans (finCongr h.symm)).symm.arrowCongr (Equiv.refl (ZMod 2))).trans
    (Equiv.piCurry fun i (_ : Fin (w i)) => ZMod 2)

variable (S : FGState)

/-- Coarsening along an endpoint-compatible arc map `g`: coarse factors decode coarse labels into
fine labels via `enc`. -/
def coarsen {C : Type} [Fintype C] [DecidableEq C] (g : S.Arc → C) (csrc cdst : C → S.Pos)
    (hsrc : ∀ e, S.src e = csrc (g e)) (hdst : ∀ e, S.dst e = cdst (g e)) (bC : C → ℕ)
    (enc : (c : C) → (Fin (bC c) → ZMod 2) ≃
      ((e : {e : S.Arc // g e = c}) → Fin (S.b e.1) → ZMod 2)) : FGState where
  Pos := S.Pos
  Arc := C
  src := csrc
  dst := cdst
  b := bC
  F w x y := S.F w
    (fun e => enc (g e.1) (x ⟨g e.1, (hsrc e.1).symm.trans e.2⟩) ⟨e.1, rfl⟩)
    (fun e => enc (g e.1) (y ⟨g e.1, (hdst e.1).symm.trans e.2⟩) ⟨e.1, rfl⟩)

theorem closedValue_coarsen {C : Type} [Fintype C] [DecidableEq C] (g : S.Arc → C)
    (csrc cdst : C → S.Pos) (hsrc : ∀ e, S.src e = csrc (g e)) (hdst : ∀ e, S.dst e = cdst (g e))
    (bC : C → ℕ) (enc : (c : C) → (Fin (bC c) → ZMod 2) ≃
      ((e : {e : S.Arc // g e = c}) → Fin (S.b e.1) → ZMod 2)) :
    (S.coarsen g csrc cdst hsrc hdst bC enc).closedValue = S.closedValue :=
  Fintype.sum_equiv (regroupLabelEquiv g S.b bC enc) _ _ fun _ => rfl

/-- Refinement along `g : A → S.Arc`: fine factors encode fine labels into coarse labels via
`enc`. -/
def refine {A : Type} [Fintype A] [DecidableEq A] (g : A → S.Arc) (bA : A → ℕ)
    (enc : (c : S.Arc) → (Fin (S.b c) → ZMod 2) ≃
      ((e : {e : A // g e = c}) → Fin (bA e.1) → ZMod 2)) : FGState where
  Pos := S.Pos
  Arc := A
  src e := S.src (g e)
  dst e := S.dst (g e)
  b := bA
  F w x y := S.F w
    (fun c => (enc c.1).symm (fun e => x ⟨e.1, (congrArg S.src e.2).trans c.2⟩))
    (fun c => (enc c.1).symm (fun e => y ⟨e.1, (congrArg S.dst e.2).trans c.2⟩))

theorem closedValue_refine {A : Type} [Fintype A] [DecidableEq A] (g : A → S.Arc) (bA : A → ℕ)
    (enc : (c : S.Arc) → (Fin (S.b c) → ZMod 2) ≃
      ((e : {e : A // g e = c}) → Fin (bA e.1) → ZMod 2)) :
    (S.refine g bA enc).closedValue = S.closedValue :=
  Fintype.sum_equiv (regroupLabelEquiv g bA S.b enc).symm _ _ fun _ => rfl

/-- Concatenation: coarse arc `c` has width `∑_{e ∈ g⁻¹ c} b_e`. -/
noncomputable def coarsenConcat {C : Type} [Fintype C] [DecidableEq C] (g : S.Arc → C)
    (csrc cdst : C → S.Pos) (hsrc : ∀ e, S.src e = csrc (g e))
    (hdst : ∀ e, S.dst e = cdst (g e)) : FGState :=
  S.coarsen g csrc cdst hsrc hdst (fun c => ∑ e : {e : S.Arc // g e = c}, S.b e.1)
    (fun c => concatLabelEquiv (fun e : {e : S.Arc // g e = c} => S.b e.1) rfl)

theorem closedValue_coarsenConcat {C : Type} [Fintype C] [DecidableEq C] (g : S.Arc → C)
    (csrc cdst : C → S.Pos) (hsrc : ∀ e, S.src e = csrc (g e))
    (hdst : ∀ e, S.dst e = cdst (g e)) :
    (S.coarsenConcat g csrc cdst hsrc hdst).closedValue = S.closedValue :=
  S.closedValue_coarsen _ _ _ _ _ _ _

/-- Splitting: each arc `c` splits into the fiber `g⁻¹ c` with widths summing to `b_c`. -/
noncomputable def refineSplit {A : Type} [Fintype A] [DecidableEq A] (g : A → S.Arc)
    (bA : A → ℕ) (hsum : ∀ c, S.b c = ∑ e : {e : A // g e = c}, bA e.1) : FGState :=
  S.refine g bA fun c => concatLabelEquiv (fun e : {e : A // g e = c} => bA e.1) (hsum c)

theorem closedValue_refineSplit {A : Type} [Fintype A] [DecidableEq A] (g : A → S.Arc)
    (bA : A → ℕ) (hsum : ∀ c, S.b c = ∑ e : {e : A // g e = c}, bA e.1) :
    (S.refineSplit g bA hsum).closedValue = S.closedValue :=
  S.closedValue_refine _ _ _

/-! #### Zero-width padding -/

/-- Add arcs `Z` of width `0` (ignored by every factor). -/
def padZero (Z : Type) [Fintype Z] [DecidableEq Z] (zsrc zdst : Z → S.Pos) : FGState where
  Pos := S.Pos
  Arc := S.Arc ⊕ Z
  src := Sum.elim S.src zsrc
  dst := Sum.elim S.dst zdst
  b := Sum.elim S.b fun _ => 0
  F w x y := S.F w (fun e => x ⟨Sum.inl e.1, e.2⟩) (fun e => y ⟨Sum.inl e.1, e.2⟩)

/-- Labels of `padZero` ↔ labels of `S`. -/
def padZeroLabelEquiv (Z : Type) :
    ((a : S.Arc ⊕ Z) → Fin (Sum.elim S.b (fun _ => 0) a) → ZMod 2) ≃
      ((e : S.Arc) → Fin (S.b e) → ZMod 2) where
  toFun s e := s (Sum.inl e)
  invFun u a := match a with
    | .inl e => u e
    | .inr _ => fun i => i.elim0
  left_inv s := by
    funext a
    cases a with
    | inl e => rfl
    | inr z => funext i; exact i.elim0
  right_inv _ := rfl

theorem closedValue_padZero (Z : Type) [Fintype Z] [DecidableEq Z] (zsrc zdst : Z → S.Pos) :
    (S.padZero Z zsrc zdst).closedValue = S.closedValue :=
  Fintype.sum_equiv (S.padZeroLabelEquiv Z) _ _ fun _ => rfl

/-- Remove the arcs failing `keep`, all of which have width `0`. -/
def dropZero (keep : S.Arc → Prop) [DecidablePred keep] (hz : ∀ e, ¬ keep e → S.b e = 0) :
    FGState where
  Pos := S.Pos
  Arc := {e : S.Arc // keep e}
  src e := S.src e.1
  dst e := S.dst e.1
  b e := S.b e.1
  F w x y := S.F w
    (fun e => if h : keep e.1 then x ⟨⟨e.1, h⟩, e.2⟩ else fun i => (Fin.cast (hz e.1 h) i).elim0)
    (fun e => if h : keep e.1 then y ⟨⟨e.1, h⟩, e.2⟩ else fun i => (Fin.cast (hz e.1 h) i).elim0)

/-- Labels of `dropZero` ↔ labels of `S`. -/
def dropZeroLabelEquiv (keep : S.Arc → Prop) [DecidablePred keep]
    (hz : ∀ e, ¬ keep e → S.b e = 0) :
    ((e : {e : S.Arc // keep e}) → Fin (S.b e.1) → ZMod 2) ≃
      ((e : S.Arc) → Fin (S.b e) → ZMod 2) where
  toFun u e := if h : keep e then u ⟨e, h⟩ else fun i => (Fin.cast (hz e h) i).elim0
  invFun s e := s e.1
  left_inv u := by
    funext e
    change (if h : keep e.1 then u ⟨e.1, h⟩ else _) = u e
    rw [dif_pos e.2]
  right_inv s := by
    funext e
    by_cases h : keep e
    · change (if h : keep e then s e else _) = s e
      rw [dif_pos h]
    · funext i
      exact (Fin.cast (hz e h) i).elim0

theorem closedValue_dropZero (keep : S.Arc → Prop) [DecidablePred keep]
    (hz : ∀ e, ¬ keep e → S.b e = 0) : (S.dropZero keep hz).closedValue = S.closedValue :=
  Fintype.sum_equiv (S.dropZeroLabelEquiv keep hz) _ _ fun _ => rfl

end Regroup

end FGState

/-! ### Arc reversal -/

private lemma dite_eq_of_forall {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α}
    {v : α} (ha : ∀ h, a h = v) (hb : ∀ h, b h = v) : dite c a b = v := by
  by_cases h : c
  · rw [dif_pos h, ha]
  · rw [dif_neg h, hb]

namespace FGState

variable (S : FGState)

/-- Reverse the orientation of the arcs with `rev e` (endpoints swapped, factor arguments moved
between the outgoing and incoming argument families). -/
def flip (rev : S.Arc → Prop) [DecidablePred rev] : FGState where
  Pos := S.Pos
  Arc := S.Arc
  src e := if rev e then S.dst e else S.src e
  dst e := if rev e then S.src e else S.dst e
  b := S.b
  F w x y := S.F w
    (fun e => if h : rev e.1 then y ⟨e.1, by rw [if_pos h]; exact e.2⟩
      else x ⟨e.1, by rw [if_neg h]; exact e.2⟩)
    (fun e => if h : rev e.1 then x ⟨e.1, by rw [if_pos h]; exact e.2⟩
      else y ⟨e.1, by rw [if_neg h]; exact e.2⟩)

theorem closedValue_flip (rev : S.Arc → Prop) [DecidablePred rev] :
    (S.flip rev).closedValue = S.closedValue := by
  unfold closedValue
  refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun w _ => ?_
  change S.F w _ _ = S.F w _ _
  congr 1 <;> funext e <;> exact dite_eq_of_forall (fun _ => rfl) (fun _ => rfl)

end FGState

/-! ### Lane base graphs from uniform-degree arc data -/

section OfArcs

/-- Arcs ↔ (endpoint, slot) along per-vertex numberings `num v : {a // f a = v} ≃ Fin d`. -/
def arcSlotEquiv {V A : Type} (f : A → V) {d : ℕ} (num : ∀ v, {a // f a = v} ≃ Fin d) :
    A ≃ V × Fin d where
  toFun a := (f a, num (f a) ⟨a, rfl⟩)
  invFun p := ((num p.1).symm p.2).1
  left_inv a := by
    change ((num (f a)).symm (num (f a) ⟨a, rfl⟩)).1 = a
    rw [Equiv.symm_apply_apply]
  right_inv p := by
    have key : ∀ (v : V) (y : {a // f a = v}), (f y.1, num (f y.1) ⟨y.1, rfl⟩) = (v, num v y) := by
      rintro v ⟨a, rfl⟩
      rfl
    change (f ((num p.1).symm p.2).1, num (f ((num p.1).symm p.2).1) ⟨_, rfl⟩) = p
    rw [key, Equiv.apply_symm_apply]

lemma arcSlotEquiv_fst {V A : Type} (f : A → V) {d : ℕ} (num : ∀ v, {a // f a = v} ≃ Fin d)
    (a : A) : (arcSlotEquiv f num a).1 = f a := rfl

lemma arcSlotEquiv_symm_apply {V A : Type} (f : A → V) {d : ℕ}
    (num : ∀ v, {a // f a = v} ≃ Fin d) (p : V × Fin d) : f ((arcSlotEquiv f num).symm p) = p.1 :=
  ((num p.1).symm p.2).2

/-- Outgoing (or incoming, with `f := dst`) numbering at `v`. -/
noncomputable def arcNumbering {V A : Type} [Fintype A] [DecidableEq V] (f : A → V) (d : ℕ)
    (hdeg : ∀ v, Fintype.card {a // f a = v} = d) (v : V) : {a // f a = v} ≃ Fin d :=
  Fintype.equivFinOfCardEq (hdeg v)

/-- Arcs of `A` ↔ `(source, outgoing slot)`. -/
noncomputable def ofArcsSlotEquiv {V A : Type} [Fintype A] [DecidableEq V] (src : A → V) (d : ℕ)
    (hout : ∀ v, Fintype.card {a // src a = v} = d) : A ≃ V × Fin d :=
  arcSlotEquiv src (arcNumbering src d hout)

/-- Lane base graph with base vertices `V`, base arcs `A` (uniform in/out degree `d`, no loops)
and lane displacements `displ`; slots are numbered by fixed (noncomputable) numberings. -/
noncomputable def LaneBaseGraph.ofArcs {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]
    (src dst : A → V) (d L : ℕ) (displ : A → Fin L → ZMod 2)
    (hout : ∀ v, Fintype.card {a // src a = v} = d) (hin : ∀ v, Fintype.card {a // dst a = v} = d)
    (hloop : ∀ a, dst a ≠ src a) : LaneBaseGraph where
  X := V
  d := d
  L := L
  dst p := dst ((ofArcsSlotEquiv src d hout).symm p)
  inSlot p := (arcSlotEquiv dst (arcNumbering dst d hin) ((ofArcsSlotEquiv src d hout).symm p)).2
  displ p := displ ((ofArcsSlotEquiv src d hout).symm p)
  loopless p := by
    intro h
    apply hloop ((ofArcsSlotEquiv src d hout).symm p)
    rw [h]
    exact (arcSlotEquiv_symm_apply src (arcNumbering src d hout) p).symm
  inBij :=
    ((ofArcsSlotEquiv src d hout).symm.trans (arcSlotEquiv dst (arcNumbering dst d hin))).bijective

/-- Actual arcs of `ofArcs` ↔ `A × lanes`. -/
noncomputable def ofArcsArcEquiv {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]
    (src dst : A → V) (d L : ℕ) (displ : A → Fin L → ZMod 2)
    (hout : ∀ v, Fintype.card {a // src a = v} = d) (hin : ∀ v, Fintype.card {a // dst a = v} = d)
    (hloop : ∀ a, dst a ≠ src a) :
    A × (Fin L → ZMod 2) ≃ (LaneBaseGraph.ofArcs src dst d L displ hout hin hloop).Arc :=
  (ofArcsSlotEquiv src d hout).prodCongr (Equiv.refl _)

lemma ofArcs_arcSrc {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]
    (src dst : A → V) (d L : ℕ) (displ : A → Fin L → ZMod 2)
    (hout : ∀ v, Fintype.card {a // src a = v} = d) (hin : ∀ v, Fintype.card {a // dst a = v} = d)
    (hloop : ∀ a, dst a ≠ src a) (a : A) (g : Fin L → ZMod 2) :
    (LaneBaseGraph.ofArcs src dst d L displ hout hin hloop).arcSrc
      (ofArcsArcEquiv src dst d L displ hout hin hloop (a, g)) = (src a, g) := rfl

lemma ofArcs_arcDst {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]
    (src dst : A → V) (d L : ℕ) (displ : A → Fin L → ZMod 2)
    (hout : ∀ v, Fintype.card {a // src a = v} = d) (hin : ∀ v, Fintype.card {a // dst a = v} = d)
    (hloop : ∀ a, dst a ≠ src a) (a : A) (g : Fin L → ZMod 2) :
    (LaneBaseGraph.ofArcs src dst d L displ hout hin hloop).arcDst
      (ofArcsArcEquiv src dst d L displ hout hin hloop (a, g)) = (dst a, g + displ a) := by
  change (dst ((ofArcsSlotEquiv src d hout).symm (ofArcsSlotEquiv src d hout a)),
    g + displ ((ofArcsSlotEquiv src d hout).symm (ofArcsSlotEquiv src d hout a))) = _
  rw [Equiv.symm_apply_apply]

lemma ofArcs_numPos {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]
    (src dst : A → V) (d L : ℕ) (displ : A → Fin L → ZMod 2)
    (hout : ∀ v, Fintype.card {a // src a = v} = d) (hin : ∀ v, Fintype.card {a // dst a = v} = d)
    (hloop : ∀ a, dst a ≠ src a) :
    (LaneBaseGraph.ofArcs src dst d L displ hout hin hloop).numPos = Fintype.card V * 2 ^ L :=
  rfl

end OfArcs

/-! ### `§6` energy of concatenated external wires -/

/-- `compression.md §6`: concatenating `D` old wires costs `(∑ b_i)^2 / p' ≤ d₀ ∑ b_i^2 / p` with
`p = 1/(P D)`, `p' = 1/(P d₀)`, i.e. `(∑ b_i)^2 (P d₀) ≤ d₀ (∑ b_i^2) (P D)`. -/
lemma concat_energy_le {ι : Type} [Fintype ι] (b : ι → ℕ) (P d₀ : ℝ) (hP : 0 ≤ P)
    (hd₀ : 0 ≤ d₀) :
    ((∑ i, b i : ℕ) : ℝ) ^ 2 * (P * d₀) ≤
      d₀ * ((∑ i, ((b i : ℝ)) ^ 2) * (P * Fintype.card ι)) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) (fun i => (b i : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  push_cast
  have hPd : 0 ≤ P * d₀ := mul_nonneg hP hd₀
  nlinarith [mul_le_mul_of_nonneg_right h hPd]

end Superlinear.CompressionBridge
