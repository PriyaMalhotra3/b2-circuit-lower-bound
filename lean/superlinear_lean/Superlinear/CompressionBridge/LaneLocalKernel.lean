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

public import Superlinear.CompressionBridge.LaneRealizationSubst
public import Superlinear.CompressionBridge.LaneFGMoves

/-!
# Local Kernel Form of Factor-Graph Moves (`compression.md §3, (18)`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Factor-free shapes of factor graphs -/

/-- Factor-free shape of a factor graph: positions, arcs with endpoints, and widths. -/
structure FGShape where
  Pos : Type
  [fintypePos : Fintype Pos]
  [decEqPos : DecidableEq Pos]
  Arc : Type
  [fintypeArc : Fintype Arc]
  [decEqArc : DecidableEq Arc]
  src : Arc → Pos
  dst : Arc → Pos
  b : Arc → ℕ

attribute [instance] FGShape.fintypePos FGShape.decEqPos FGShape.fintypeArc FGShape.decEqArc

namespace FGShape

variable (sh : FGShape)

/-- Outgoing argument family at `w`. -/
abbrev OutLab (w : sh.Pos) : Type := (e : {e : sh.Arc // sh.src e = w}) → Fin (sh.b e.1) → ZMod 2

/-- Incoming argument family at `w`. -/
abbrev InLab (w : sh.Pos) : Type := (e : {e : sh.Arc // sh.dst e = w}) → Fin (sh.b e.1) → ZMod 2

/-- Local factor families on the shape. -/
abbrev Factors : Type := (w : sh.Pos) → sh.OutLab w → sh.InLab w → ZMod 2

/-- The factor graph with shape `sh` and factors `F`. -/
abbrev withF (F : sh.Factors) : FGState where
  Pos := sh.Pos
  Arc := sh.Arc
  src := sh.src
  dst := sh.dst
  b := sh.b
  F := F

/-- Factor graph with zero factors, used to evaluate factor-free constructions on a shape. -/
abbrev dummy : FGState := sh.withF fun _ _ _ => 0

/-- Transport of outgoing arguments along an equality of positions. -/
def castOut {a c : sh.Pos} (h : a = c) (f : sh.OutLab a) : sh.OutLab c :=
  fun e => f ⟨e.1, e.2.trans h.symm⟩

/-- Transport of incoming arguments along an equality of positions. -/
def castIn {a c : sh.Pos} (h : a = c) (f : sh.InLab a) : sh.InLab c :=
  fun e => f ⟨e.1, e.2.trans h.symm⟩

end FGShape

/-- Factor-free shape of a factor graph. -/
abbrev FGState.shape (S : FGState) : FGShape where
  Pos := S.Pos
  Arc := S.Arc
  src := S.src
  dst := S.dst
  b := S.b

lemma FGState.shape_withF (S : FGState) : S.shape.withF S.F = S := rfl

lemma FGShape.withF_shape (sh : FGShape) (F : sh.Factors) : (sh.withF F).shape = sh := rfl

/-! ### Local kernel data (`(18)` form) -/

/-- `(18)` local form of a move from shape `sh` to shape `sh'`: every new position `w` hosts the
old positions `π⁻¹ w`, sums over a local finite type `T w`, and multiplies a kernel `K` with the
old factors evaluated at arguments computed from the new arguments and `t`. All data depend only
on the shapes. -/
structure LocalData (sh sh' : FGShape) where
  π : sh.Pos → sh'.Pos
  T : sh'.Pos → Type
  [fintypeT : ∀ w, Fintype (T w)]
  argOut : (w : sh'.Pos) → (v : {v : sh.Pos // π v = w}) → sh'.OutLab w → sh'.InLab w → T w →
    sh.OutLab v.1
  argIn : (w : sh'.Pos) → (v : {v : sh.Pos // π v = w}) → sh'.OutLab w → sh'.InLab w → T w →
    sh.InLab v.1
  K : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → T w → ZMod 2

attribute [instance] LocalData.fintypeT

namespace LocalData

variable {sh sh' sh'' : FGShape}

/-- New factors `F'_w(x, y) = ∑_t K_w(x, y, t) ∏_{π v = w} F_v(argOut, argIn)`. -/
noncomputable def apply (D : LocalData sh sh') (F : sh.Factors) : sh'.Factors :=
  fun w x y => ∑ t : D.T w, D.K w x y t *
    ∏ v : {v : sh.Pos // D.π v = w}, F v.1 (D.argOut w v x y t) (D.argIn w v x y t)

/-- Local data along a bijection of positions with local sums `T` and kernel `K`. -/
def ofEquivT (e : sh.Pos ≃ sh'.Pos) (T : sh'.Pos → Type) [∀ w, Fintype (T w)]
    (K : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → T w → ZMod 2)
    (aOut : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → T w → sh.OutLab (e.symm w))
    (aIn : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → T w → sh.InLab (e.symm w)) :
    LocalData sh sh' where
  π := e
  T := T
  argOut w v x y t := sh.castOut (e.symm_apply_eq.mpr v.2.symm) (aOut w x y t)
  argIn w v x y t := sh.castIn (e.symm_apply_eq.mpr v.2.symm) (aIn w x y t)
  K := K

lemma apply_ofEquivT (e : sh.Pos ≃ sh'.Pos) (T : sh'.Pos → Type) [∀ w, Fintype (T w)]
    (K : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → T w → ZMod 2)
    (aOut : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → T w → sh.OutLab (e.symm w))
    (aIn : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → T w → sh.InLab (e.symm w))
    (F : sh.Factors) (w : sh'.Pos) (x : sh'.OutLab w) (y : sh'.InLab w) :
    (ofEquivT e T K aOut aIn).apply F w x y =
      ∑ t : T w, K w x y t * F (e.symm w) (aOut w x y t) (aIn w x y t) := by
  have : Subsingleton {v : sh.Pos // (ofEquivT e T K aOut aIn).π v = w} :=
    ⟨fun a c => Subtype.ext (e.injective (a.2.trans c.2.symm))⟩
  unfold apply
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  exact Fintype.prod_subsingleton _
    (⟨e.symm w, e.apply_symm_apply w⟩ : {v : sh.Pos // (ofEquivT e T K aOut aIn).π v = w})

/-- Pure reindexing along a bijection of positions (`T = Unit`, `K = 1`). -/
def ofEquiv (e : sh.Pos ≃ sh'.Pos)
    (aOut : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.OutLab (e.symm w))
    (aIn : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.InLab (e.symm w)) :
    LocalData sh sh' :=
  ofEquivT e (fun _ => Unit) (fun _ _ _ _ => 1) (fun w x y _ => aOut w x y)
    (fun w x y _ => aIn w x y)

lemma apply_ofEquiv (e : sh.Pos ≃ sh'.Pos)
    (aOut : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.OutLab (e.symm w))
    (aIn : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.InLab (e.symm w))
    (F : sh.Factors) (w : sh'.Pos) (x : sh'.OutLab w) (y : sh'.InLab w) :
    (ofEquiv e aOut aIn).apply F w x y = F (e.symm w) (aOut w x y) (aIn w x y) := by
  unfold ofEquiv
  rw [apply_ofEquivT]
  exact (Fintype.sum_unique _).trans (one_mul _)

/-- Identity local data. -/
def id (sh : FGShape) : LocalData sh sh :=
  ofEquiv (Equiv.refl sh.Pos) (fun _ x _ => x) (fun _ _ y => y)

lemma apply_id (F : sh.Factors) : (LocalData.id sh).apply F = F := by
  funext w x y
  exact apply_ofEquiv _ _ _ F w x y

lemma compFiber_left_inv (D₁ : LocalData sh sh') (D₂ : LocalData sh' sh'') (w : sh''.Pos)
    (u : sh'.Pos) (hu : D₂.π u = w) (v : sh.Pos) (hv : D₁.π v = u) :
    (⟨⟨D₁.π v, (congrArg D₂.π hv).trans hu⟩, ⟨v, rfl⟩⟩ :
      Σ u : {u : sh'.Pos // D₂.π u = w}, {v : sh.Pos // D₁.π v = u.1}) = ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := by
  subst hv
  rfl

/-- Old positions over `w` for composed data ↔ pairs (intermediate position, old position). -/
def compFiberEquiv (D₁ : LocalData sh sh') (D₂ : LocalData sh' sh'') (w : sh''.Pos) :
    (Σ u : {u : sh'.Pos // D₂.π u = w}, {v : sh.Pos // D₁.π v = u.1}) ≃
      {v : sh.Pos // D₂.π (D₁.π v) = w} where
  toFun s := ⟨s.2.1, by rw [s.2.2]; exact s.1.2⟩
  invFun v := ⟨⟨D₁.π v.1, v.2⟩, ⟨v.1, rfl⟩⟩
  left_inv s := compFiber_left_inv D₁ D₂ w s.1.1 s.1.2 s.2.1 s.2.2
  right_inv _ := rfl

/-- Composition of local data (first `D₁`, then `D₂`). -/
def comp (D₁ : LocalData sh sh') (D₂ : LocalData sh' sh'') : LocalData sh sh'' where
  π v := D₂.π (D₁.π v)
  T w := D₂.T w × ((u : {u : sh'.Pos // D₂.π u = w}) → D₁.T u.1)
  argOut w v x y t := D₁.argOut (D₁.π v.1) ⟨v.1, rfl⟩ (D₂.argOut w ⟨D₁.π v.1, v.2⟩ x y t.1)
    (D₂.argIn w ⟨D₁.π v.1, v.2⟩ x y t.1) (t.2 ⟨D₁.π v.1, v.2⟩)
  argIn w v x y t := D₁.argIn (D₁.π v.1) ⟨v.1, rfl⟩ (D₂.argOut w ⟨D₁.π v.1, v.2⟩ x y t.1)
    (D₂.argIn w ⟨D₁.π v.1, v.2⟩ x y t.1) (t.2 ⟨D₁.π v.1, v.2⟩)
  K w x y t := D₂.K w x y t.1 * ∏ u : {u : sh'.Pos // D₂.π u = w},
    D₁.K u.1 (D₂.argOut w u x y t.1) (D₂.argIn w u x y t.1) (t.2 u)

/-- Composition is compatible with `apply` (distributivity of finite products over sums). -/
theorem apply_comp (D₁ : LocalData sh sh') (D₂ : LocalData sh' sh'') (F : sh.Factors) :
    (D₁.comp D₂).apply F = D₂.apply (D₁.apply F) := by
  funext w x y
  have hre : ∀ (t₂ : D₂.T w) (f : (u : {u : sh'.Pos // D₂.π u = w}) → D₁.T u.1),
      ∏ v : {v : sh.Pos // (D₁.comp D₂).π v = w},
        F v.1 ((D₁.comp D₂).argOut w v x y (t₂, f)) ((D₁.comp D₂).argIn w v x y (t₂, f)) =
      ∏ u : {u : sh'.Pos // D₂.π u = w}, ∏ v : {v : sh.Pos // D₁.π v = u.1},
        F v.1 (D₁.argOut u.1 v (D₂.argOut w u x y t₂) (D₂.argIn w u x y t₂) (f u))
          (D₁.argIn u.1 v (D₂.argOut w u x y t₂) (D₂.argIn w u x y t₂) (f u)) := by
    intro t₂ f
    let Gs : (Σ u : {u : sh'.Pos // D₂.π u = w}, {v : sh.Pos // D₁.π v = u.1}) → ZMod 2 :=
      fun s => F s.2.1 (D₁.argOut s.1.1 s.2 (D₂.argOut w s.1 x y t₂) (D₂.argIn w s.1 x y t₂)
        (f s.1)) (D₁.argIn s.1.1 s.2 (D₂.argOut w s.1 x y t₂) (D₂.argIn w s.1 x y t₂) (f s.1))
    have key : ∀ (u : sh'.Pos) (hu : D₂.π u = w) (v : sh.Pos) (hv : D₁.π v = u),
        Gs ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ = F v ((D₁.comp D₂).argOut w ⟨v, (congrArg D₂.π hv).trans hu⟩ x y
          (t₂, f)) ((D₁.comp D₂).argIn w ⟨v, (congrArg D₂.π hv).trans hu⟩ x y (t₂, f)) := by
      intro u hu v hv
      subst hv
      rfl
    refine Eq.trans ?_ (Fintype.prod_sigma Gs)
    exact (Fintype.prod_equiv (compFiberEquiv D₁ D₂ w) Gs _
      (fun s => key s.1.1 s.1.2 s.2.1 s.2.2)).symm
  unfold apply
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun t₂ _ => ?_)
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hre, Finset.prod_mul_distrib]
  change (D₂.K w x y t₂ * ∏ u : {u : sh'.Pos // D₂.π u = w},
    D₁.K u.1 (D₂.argOut w u x y t₂) (D₂.argIn w u x y t₂) (f u)) * _ = _
  ring

end LocalData

/-! ### Local forms of the factor-graph moves -/

namespace FGShape

variable (sh : FGShape)

/-- Finiteness of host-local labels (stated over `P'`). -/
noncomputable abbrev hostLabelsFintype {P' : Type} [Fintype P'] [DecidableEq P'] (π : sh.Pos → P')
    (w : P') : Fintype (sh.dummy.HostLabels π w) := inferInstance

/-- Shape of the host merge along `π`. -/
abbrev mergeShape {P' : Type} [Fintype P'] [DecidableEq P'] (π : sh.Pos → P') : FGShape where
  Pos := P'
  Arc := {e : sh.Arc // ¬ π (sh.src e) = π (sh.dst e)}
  src e := π (sh.src e.1)
  dst e := π (sh.dst e.1)
  b e := sh.b e.1

/-- Local data of the host merge along `π` (`T` = host-local internal labels, `K = 1`). -/
noncomputable def mergeLocal {P' : Type} [Fintype P'] [DecidableEq P'] (π : sh.Pos → P') :
    LocalData sh (sh.mergeShape π) where
  π := π
  T w := sh.dummy.HostLabels π w
  fintypeT w := sh.hostLabelsFintype π w
  argOut _ v x _ t := sh.dummy.mergeOutArg π v x t
  argIn _ v _ y t := sh.dummy.mergeInArg π v y t
  K _ _ _ _ := 1

/-- Shape of `coarsen`. -/
abbrev coarsenShape {C : Type} [Fintype C] [DecidableEq C] (csrc cdst : C → sh.Pos) (bC : C → ℕ) :
    FGShape where
  Pos := sh.Pos
  Arc := C
  src := csrc
  dst := cdst
  b := bC

section CoarsenArgs

variable {C : Type} [Fintype C] [DecidableEq C] (g : sh.Arc → C) (csrc cdst : C → sh.Pos)
  (hsrc : ∀ e, sh.src e = csrc (g e)) (hdst : ∀ e, sh.dst e = cdst (g e)) (bC : C → ℕ)
  (enc : (c : C) → (Fin (bC c) → ZMod 2) ≃
    ((e : {e : sh.Arc // g e = c}) → Fin (sh.b e.1) → ZMod 2))

/-- Old outgoing arguments of `coarsen` (decoded coarse labels). -/
def coarsenOut (w : sh.Pos) (x : (sh.coarsenShape csrc cdst bC).OutLab w)
    (_ : (sh.coarsenShape csrc cdst bC).InLab w) : sh.OutLab ((Equiv.refl sh.Pos).symm w) :=
  fun e => enc (g e.1) (x ⟨g e.1, (hsrc e.1).symm.trans e.2⟩) ⟨e.1, rfl⟩

/-- Old incoming arguments of `coarsen`. -/
def coarsenIn (w : sh.Pos) (_ : (sh.coarsenShape csrc cdst bC).OutLab w)
    (y : (sh.coarsenShape csrc cdst bC).InLab w) : sh.InLab ((Equiv.refl sh.Pos).symm w) :=
  fun e => enc (g e.1) (y ⟨g e.1, (hdst e.1).symm.trans e.2⟩) ⟨e.1, rfl⟩

/-- Local data of `coarsen` (reindexing, `T = Unit`, `K = 1`). -/
def coarsenLocal : LocalData sh (sh.coarsenShape csrc cdst bC) :=
  LocalData.ofEquiv (Equiv.refl sh.Pos) (sh.coarsenOut g csrc cdst hsrc bC enc)
    (sh.coarsenIn g csrc cdst hdst bC enc)

end CoarsenArgs

/-- Shape of `refine`. -/
abbrev refineShape {A : Type} [Fintype A] [DecidableEq A] (g : A → sh.Arc) (bA : A → ℕ) :
    FGShape where
  Pos := sh.Pos
  Arc := A
  src e := sh.src (g e)
  dst e := sh.dst (g e)
  b := bA

section RefineArgs

variable {A : Type} [Fintype A] [DecidableEq A] (g : A → sh.Arc) (bA : A → ℕ)
  (enc : (c : sh.Arc) → (Fin (sh.b c) → ZMod 2) ≃
    ((e : {e : A // g e = c}) → Fin (bA e.1) → ZMod 2))

/-- Old outgoing arguments of `refine` (encoded fine labels). -/
def refineOut (w : sh.Pos) (x : (sh.refineShape g bA).OutLab w)
    (_ : (sh.refineShape g bA).InLab w) : sh.OutLab ((Equiv.refl sh.Pos).symm w) :=
  fun c => (enc c.1).symm (fun e => x ⟨e.1, (congrArg sh.src e.2).trans c.2⟩)

/-- Old incoming arguments of `refine`. -/
def refineIn (w : sh.Pos) (_ : (sh.refineShape g bA).OutLab w)
    (y : (sh.refineShape g bA).InLab w) : sh.InLab ((Equiv.refl sh.Pos).symm w) :=
  fun c => (enc c.1).symm (fun e => y ⟨e.1, (congrArg sh.dst e.2).trans c.2⟩)

/-- Local data of `refine`. -/
def refineLocal : LocalData sh (sh.refineShape g bA) :=
  LocalData.ofEquiv (Equiv.refl sh.Pos) (sh.refineOut g bA enc) (sh.refineIn g bA enc)

end RefineArgs

/-- Shape of `flip`. -/
abbrev flipShape (rev : sh.Arc → Prop) [DecidablePred rev] : FGShape where
  Pos := sh.Pos
  Arc := sh.Arc
  src e := if rev e then sh.dst e else sh.src e
  dst e := if rev e then sh.src e else sh.dst e
  b := sh.b

section FlipArgs

variable (rev : sh.Arc → Prop) [DecidablePred rev]

/-- Old outgoing arguments of `flip`. -/
def flipOut (w : sh.Pos) (x : (sh.flipShape rev).OutLab w) (y : (sh.flipShape rev).InLab w) :
    sh.OutLab ((Equiv.refl sh.Pos).symm w) :=
  fun e => if h : rev e.1 then y ⟨e.1, by
      change (if rev e.1 then sh.src e.1 else sh.dst e.1) = w; rw [if_pos h]; exact e.2⟩
    else x ⟨e.1, by
      change (if rev e.1 then sh.dst e.1 else sh.src e.1) = w; rw [if_neg h]; exact e.2⟩

/-- Old incoming arguments of `flip`. -/
def flipIn (w : sh.Pos) (x : (sh.flipShape rev).OutLab w) (y : (sh.flipShape rev).InLab w) :
    sh.InLab ((Equiv.refl sh.Pos).symm w) :=
  fun e => if h : rev e.1 then x ⟨e.1, by
      change (if rev e.1 then sh.dst e.1 else sh.src e.1) = w; rw [if_pos h]; exact e.2⟩
    else y ⟨e.1, by
      change (if rev e.1 then sh.src e.1 else sh.dst e.1) = w; rw [if_neg h]; exact e.2⟩

/-- Local data of `flip`. -/
def flipLocal : LocalData sh (sh.flipShape rev) :=
  LocalData.ofEquiv (Equiv.refl sh.Pos) (sh.flipOut rev) (sh.flipIn rev)

end FlipArgs

/-- Shape of `padZero`. -/
abbrev padZeroShape (Z : Type) [Fintype Z] [DecidableEq Z] (zsrc zdst : Z → sh.Pos) :
    FGShape where
  Pos := sh.Pos
  Arc := sh.Arc ⊕ Z
  src := Sum.elim sh.src zsrc
  dst := Sum.elim sh.dst zdst
  b := Sum.elim sh.b fun _ => 0

section PadArgs

variable (Z : Type) [Fintype Z] [DecidableEq Z] (zsrc zdst : Z → sh.Pos)

/-- Old outgoing arguments of `padZero`. -/
def padZeroOut (w : sh.Pos) (x : (sh.padZeroShape Z zsrc zdst).OutLab w)
    (_ : (sh.padZeroShape Z zsrc zdst).InLab w) : sh.OutLab ((Equiv.refl sh.Pos).symm w) :=
  fun e => x ⟨Sum.inl e.1, e.2⟩

/-- Old incoming arguments of `padZero`. -/
def padZeroIn (w : sh.Pos) (_ : (sh.padZeroShape Z zsrc zdst).OutLab w)
    (y : (sh.padZeroShape Z zsrc zdst).InLab w) : sh.InLab ((Equiv.refl sh.Pos).symm w) :=
  fun e => y ⟨Sum.inl e.1, e.2⟩

/-- Local data of `padZero`. -/
def padZeroLocal : LocalData sh (sh.padZeroShape Z zsrc zdst) :=
  LocalData.ofEquiv (Equiv.refl sh.Pos) (sh.padZeroOut Z zsrc zdst) (sh.padZeroIn Z zsrc zdst)

end PadArgs

/-- Shape of `dropZero`. -/
abbrev dropZeroShape (keep : sh.Arc → Prop) [DecidablePred keep] : FGShape where
  Pos := sh.Pos
  Arc := {e : sh.Arc // keep e}
  src e := sh.src e.1
  dst e := sh.dst e.1
  b e := sh.b e.1

section DropArgs

variable (keep : sh.Arc → Prop) [DecidablePred keep] (hz : ∀ e, ¬ keep e → sh.b e = 0)

/-- Old outgoing arguments of `dropZero` (empty labels on dropped arcs). -/
def dropZeroOut (w : sh.Pos) (x : (sh.dropZeroShape keep).OutLab w)
    (_ : (sh.dropZeroShape keep).InLab w) : sh.OutLab ((Equiv.refl sh.Pos).symm w) :=
  fun e => if h : keep e.1 then x ⟨⟨e.1, h⟩, e.2⟩ else fun i => (Fin.cast (hz e.1 h) i).elim0

/-- Old incoming arguments of `dropZero`. -/
def dropZeroIn (w : sh.Pos) (_ : (sh.dropZeroShape keep).OutLab w)
    (y : (sh.dropZeroShape keep).InLab w) : sh.InLab ((Equiv.refl sh.Pos).symm w) :=
  fun e => if h : keep e.1 then y ⟨⟨e.1, h⟩, e.2⟩ else fun i => (Fin.cast (hz e.1 h) i).elim0

/-- Local data of `dropZero`. -/
def dropZeroLocal : LocalData sh (sh.dropZeroShape keep) :=
  LocalData.ofEquiv (Equiv.refl sh.Pos) (sh.dropZeroOut keep hz) (sh.dropZeroIn keep hz)

end DropArgs

/-- Shape of `(toLane …).toFG`. -/
abbrev toLaneShape (G : LaneBaseGraph) (eArc : sh.Arc ≃ G.Arc) : FGShape where
  Pos := G.Pos
  Arc := G.Arc
  src := G.arcSrc
  dst := G.arcDst
  b f := sh.b (eArc.symm f)

section ToLaneArgs

variable (G : LaneBaseGraph) (ePos : sh.Pos ≃ G.Pos) (eArc : sh.Arc ≃ G.Arc)
  (hsrc : ∀ e, G.arcSrc (eArc e) = ePos (sh.src e))
  (hdst : ∀ e, G.arcDst (eArc e) = ePos (sh.dst e))

/-- Old outgoing arguments of `(toLane …).toFG`. -/
noncomputable def toLaneOut (w : G.Pos) (x : (sh.toLaneShape G eArc).OutLab w)
    (_ : (sh.toLaneShape G eArc).InLab w) : sh.OutLab (ePos.symm w) :=
  fun e => labelCast sh.b (sh.dummy.toLane_out_eq G ePos eArc hsrc e)
    (x (G.outSlotEquiv w (eArc e.1).1.2))

/-- Old incoming arguments of `(toLane …).toFG`. -/
noncomputable def toLaneIn (w : G.Pos) (_ : (sh.toLaneShape G eArc).OutLab w)
    (y : (sh.toLaneShape G eArc).InLab w) : sh.InLab (ePos.symm w) :=
  fun e => labelCast sh.b (sh.dummy.toLane_in_eq G ePos eArc hdst e)
    (y (G.inSlotEquiv w (G.inSlot (eArc e.1).1)))

/-- Local data of `toLane` followed by `toFG` (positions and arcs reindexed by `ePos`, `eArc`). -/
noncomputable def toLaneLocal : LocalData sh (sh.toLaneShape G eArc) :=
  LocalData.ofEquiv ePos (sh.toLaneOut G ePos eArc hsrc) (sh.toLaneIn G ePos eArc hdst)

end ToLaneArgs

end FGShape

namespace FGState

variable (S : FGState)

theorem merge_F_eq {P' : Type} [Fintype P'] [DecidableEq P'] (π : S.Pos → P') (w : P')
    (x : (S.shape.mergeShape π).OutLab w) (y : (S.shape.mergeShape π).InLab w) :
    (S.merge π).F w x y = (S.shape.mergeLocal π).apply S.F w x y :=
  Finset.sum_congr rfl fun _ _ => (one_mul _).symm

lemma coarsen_shape {C : Type} [Fintype C] [DecidableEq C] (g : S.Arc → C)
    (csrc cdst : C → S.Pos) (hsrc : ∀ e, S.src e = csrc (g e)) (hdst : ∀ e, S.dst e = cdst (g e))
    (bC : C → ℕ) (enc : (c : C) → (Fin (bC c) → ZMod 2) ≃
      ((e : {e : S.Arc // g e = c}) → Fin (S.b e.1) → ZMod 2)) :
    (S.coarsen g csrc cdst hsrc hdst bC enc).shape = S.shape.coarsenShape csrc cdst bC := rfl

theorem coarsen_F_eq {C : Type} [Fintype C] [DecidableEq C] (g : S.Arc → C)
    (csrc cdst : C → S.Pos) (hsrc : ∀ e, S.src e = csrc (g e)) (hdst : ∀ e, S.dst e = cdst (g e))
    (bC : C → ℕ) (enc : (c : C) → (Fin (bC c) → ZMod 2) ≃
      ((e : {e : S.Arc // g e = c}) → Fin (S.b e.1) → ZMod 2))
    (w : S.Pos) (x : (S.shape.coarsenShape csrc cdst bC).OutLab w)
    (y : (S.shape.coarsenShape csrc cdst bC).InLab w) :
    (S.coarsen g csrc cdst hsrc hdst bC enc).F w x y =
      (S.shape.coarsenLocal g csrc cdst hsrc hdst bC enc).apply S.F w x y :=
  (LocalData.apply_ofEquiv (sh := S.shape) (sh' := S.shape.coarsenShape csrc cdst bC)
    (Equiv.refl S.shape.Pos) (S.shape.coarsenOut g csrc cdst hsrc bC enc)
    (S.shape.coarsenIn g csrc cdst hdst bC enc) S.F w x y).symm

lemma refine_shape {A : Type} [Fintype A] [DecidableEq A] (g : A → S.Arc) (bA : A → ℕ)
    (enc : (c : S.Arc) → (Fin (S.b c) → ZMod 2) ≃
      ((e : {e : A // g e = c}) → Fin (bA e.1) → ZMod 2)) :
    (S.refine g bA enc).shape = S.shape.refineShape g bA := rfl

theorem refine_F_eq {A : Type} [Fintype A] [DecidableEq A] (g : A → S.Arc) (bA : A → ℕ)
    (enc : (c : S.Arc) → (Fin (S.b c) → ZMod 2) ≃
      ((e : {e : A // g e = c}) → Fin (bA e.1) → ZMod 2))
    (w : S.Pos) (x : (S.shape.refineShape g bA).OutLab w)
    (y : (S.shape.refineShape g bA).InLab w) :
    (S.refine g bA enc).F w x y = (S.shape.refineLocal g bA enc).apply S.F w x y :=
  (LocalData.apply_ofEquiv (sh := S.shape) (sh' := S.shape.refineShape g bA)
    (Equiv.refl S.shape.Pos) (S.shape.refineOut g bA enc)
    (S.shape.refineIn g bA enc) S.F w x y).symm

lemma flip_shape (rev : S.Arc → Prop) [DecidablePred rev] :
    (S.flip rev).shape = S.shape.flipShape rev := rfl

theorem flip_F_eq (rev : S.Arc → Prop) [DecidablePred rev] (w : S.Pos)
    (x : (S.shape.flipShape rev).OutLab w) (y : (S.shape.flipShape rev).InLab w) :
    (S.flip rev).F w x y = (S.shape.flipLocal rev).apply S.F w x y :=
  (LocalData.apply_ofEquiv (sh := S.shape) (sh' := S.shape.flipShape rev)
    (Equiv.refl S.shape.Pos) (S.shape.flipOut rev) (S.shape.flipIn rev)
    S.F w x y).symm

lemma padZero_shape (Z : Type) [Fintype Z] [DecidableEq Z] (zsrc zdst : Z → S.Pos) :
    (S.padZero Z zsrc zdst).shape = S.shape.padZeroShape Z zsrc zdst := rfl

theorem padZero_F_eq (Z : Type) [Fintype Z] [DecidableEq Z] (zsrc zdst : Z → S.Pos) (w : S.Pos)
    (x : (S.shape.padZeroShape Z zsrc zdst).OutLab w)
    (y : (S.shape.padZeroShape Z zsrc zdst).InLab w) :
    (S.padZero Z zsrc zdst).F w x y = (S.shape.padZeroLocal Z zsrc zdst).apply S.F w x y :=
  (LocalData.apply_ofEquiv (sh := S.shape) (sh' := S.shape.padZeroShape Z zsrc zdst)
    (Equiv.refl S.shape.Pos) (S.shape.padZeroOut Z zsrc zdst)
    (S.shape.padZeroIn Z zsrc zdst) S.F w x y).symm

lemma dropZero_shape (keep : S.Arc → Prop) [DecidablePred keep]
    (hz : ∀ e, ¬ keep e → S.b e = 0) : (S.dropZero keep hz).shape = S.shape.dropZeroShape keep :=
  rfl

theorem dropZero_F_eq (keep : S.Arc → Prop) [DecidablePred keep]
    (hz : ∀ e, ¬ keep e → S.b e = 0) (w : S.Pos) (x : (S.shape.dropZeroShape keep).OutLab w)
    (y : (S.shape.dropZeroShape keep).InLab w) :
    (S.dropZero keep hz).F w x y = (S.shape.dropZeroLocal keep hz).apply S.F w x y :=
  (LocalData.apply_ofEquiv (sh := S.shape) (sh' := S.shape.dropZeroShape keep)
    (Equiv.refl S.shape.Pos) (S.shape.dropZeroOut keep hz)
    (S.shape.dropZeroIn keep hz) S.F w x y).symm

lemma toLane_toFG_shape (G : LaneBaseGraph) (ePos : S.Pos ≃ G.Pos) (eArc : S.Arc ≃ G.Arc)
    (hsrc : ∀ e, G.arcSrc (eArc e) = ePos (S.src e))
    (hdst : ∀ e, G.arcDst (eArc e) = ePos (S.dst e)) :
    (S.toLane G ePos eArc hsrc hdst).toFG.shape = S.shape.toLaneShape G eArc := rfl

theorem toLane_toFG_F_eq (G : LaneBaseGraph) (ePos : S.Pos ≃ G.Pos) (eArc : S.Arc ≃ G.Arc)
    (hsrc : ∀ e, G.arcSrc (eArc e) = ePos (S.src e))
    (hdst : ∀ e, G.arcDst (eArc e) = ePos (S.dst e)) (w : G.Pos)
    (x : (S.shape.toLaneShape G eArc).OutLab w) (y : (S.shape.toLaneShape G eArc).InLab w) :
    (S.toLane G ePos eArc hsrc hdst).toFG.F w x y =
      (S.shape.toLaneLocal G ePos eArc hsrc hdst).apply S.F w x y :=
  (LocalData.apply_ofEquiv (sh := S.shape) (sh' := S.shape.toLaneShape G eArc)
    ePos (S.shape.toLaneOut G ePos eArc hsrc)
    (S.shape.toLaneIn G ePos eArc hdst) S.F w x y).symm

/-! #### Realization substitution -/

/-- A demand placement on `S` viewed on the dummy state of its shape. -/
def DemandPlacement.toDummy {L : LocalRealization} (P : DemandPlacement S L) :
    DemandPlacement S.shape.dummy L where
  arcOf := P.arcOf
  inj := P.inj
  width := P.width
  site := P.site
  site_demSrc := P.site_demSrc
  site_demDst := P.site_demDst

end FGState

namespace FGShape

variable (sh : FGShape)

/-- Finiteness of local demand strings (stated over `sh.Pos`). -/
noncomputable abbrev locFintype {L : LocalRealization} (P : FGState.DemandPlacement sh.dummy L)
    (p : sh.Pos) : Fintype (P.LocU p × P.LocW p) := inferInstance

/-- Shape of the realization substitution. -/
abbrev substShape {L : LocalRealization} (P : FGState.DemandPlacement sh.dummy L) (ι : L.Idx) :
    FGShape where
  Pos := sh.Pos
  Arc := P.NewArc ι
  src := Sum.elim (fun e => sh.src e.1) (fun e => P.site (L.supSrc ι e))
  dst := Sum.elim (fun e => sh.dst e.1) (fun e => P.site (L.supDst ι e))
  b := Sum.elim (fun e => sh.b e.1) (fun e => L.wd ι e)

/-- Kernel of the realization substitution at `p`: product of the realization factors of the
sites placed at `p`. -/
noncomputable def substK {L : LocalRealization} (P : FGState.DemandPlacement sh.dummy L)
    (ι : L.Idx) (p : sh.Pos) (x : (sh.substShape P ι).OutLab p)
    (y : (sh.substShape P ι).InLab p) (t : P.LocU p × P.LocW p) : ZMod 2 :=
  ∏ v : {v : L.V // P.site v = p},
    L.K ι v.1 (P.extU p t.1) (P.extW p t.2) (P.supArgs ι p v x y)

/-- Local data of the realization substitution `P.substState ι` (`π = id`, `T` = local demand
strings, `K` = product of the realization kernels of the sites placed at the position). -/
noncomputable def substLocal {L : LocalRealization} (P : FGState.DemandPlacement sh.dummy L)
    (ι : L.Idx) : LocalData sh (sh.substShape P ι) :=
  @LocalData.ofEquivT sh (sh.substShape P ι) (Equiv.refl sh.Pos)
    (fun p => P.LocU p × P.LocW p) (fun p => sh.locFintype P p)
    (fun p x y t => sh.substK P ι p x y t)
    (fun p x _ t e => P.readOld (P.tOut ι p x) (P.extU p t.1) e.1)
    (fun p _ y t e => P.readOld (P.tIn ι p y) (P.extW p t.2) e.1)

end FGShape

namespace FGState

variable (S : FGState)

theorem substState_F_eq {L : LocalRealization} (P : DemandPlacement S L) (ι : L.Idx)
    (p : S.Pos) (x : (S.shape.substShape P.toDummy ι).OutLab p)
    (y : (S.shape.substShape P.toDummy ι).InLab p) :
    (P.substState ι).F p x y = (S.shape.substLocal P.toDummy ι).apply S.F p x y := by
  have h := @LocalData.apply_ofEquivT S.shape (S.shape.substShape P.toDummy ι)
    (Equiv.refl S.Pos)
    (fun p => P.toDummy.LocU p × P.toDummy.LocW p) (fun p => S.shape.locFintype P.toDummy p)
    (fun p x y t => S.shape.substK P.toDummy ι p x y t)
    (fun p x _ t e => P.toDummy.readOld (P.toDummy.tOut ι p x) (P.toDummy.extU p t.1) e.1)
    (fun p _ y t e => P.toDummy.readOld (P.toDummy.tIn ι p y) (P.toDummy.extW p t.2) e.1)
    S.F p x y
  refine Eq.trans ?_ h.symm
  refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

end FGState

end Superlinear.CompressionBridge
