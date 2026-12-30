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
# Exact `(18)` Realization Substitution on Factor Graphs (`compression.md §§1, 3, 5, 6`)

Replacing a family of demand arcs of an `FGState` by a `CircuitOuterWireRealization`
(local vertex factors at the placed sites plus supply arcs), summed over admitted outer tuples.

* `LocalRealization`: abstract exact local realization of the demanded equality indicator
  `∏ i, [u i = w i] = ∑ ι, ∑ s, ∏ v, K ι v u w (s, s)` with local vertex factors.
* `FGState.DemandPlacement S L`: demands of `L` placed injectively on arcs of `S` (matching
  widths) and sites of `L` placed on positions of `S` (matching demand endpoints). Sites need not
  be placed injectively; demands with equal endpoints and arcs of `S` with `src = dst` are allowed.
* `FGState.DemandPlacement.substState ι`: non-demand arcs of `S` plus the supply edges `L.E ι`
  (width `L.wd ι e`, endpoints `site (supSrc ι e)`, `site (supDst ι e)`); the factor at `p`
  is the local sum over the demand-end strings at `p` of the old factor times the realization
  factors `L.K ι v` of all sites `v` placed at `p`.
* `FGState.DemandPlacement.closedValue_eq_sum_substState`:
  `S.closedValue = ∑ ι : L.Idx, (P.substState ι).closedValue`.
* Adapters: `OuterWireRealization.toLocal` (one network, `Idx = R.admitted`) and `familyLocal`
  (a finite family of networks substituted simultaneously, `Idx = (γ : Γ) → (R γ).admitted`),
  with `FGState.DemandPlacement.ofFamily` and `FGState.closedValue_eq_sum_family`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-- Indicator `∏ i, [u i = w i]` over `ZMod 2`. -/
def eqInd {I : Type} [Fintype I] {β : I → Type} [∀ i, DecidableEq (β i)]
    (u w : (i : I) → β i) : ZMod 2 :=
  ∏ i : I, if u i = w i then 1 else 0

lemma eqInd_eq_ite {I : Type} [Fintype I] {β : I → Type} [∀ i, DecidableEq (β i)]
    (u w : (i : I) → β i) : eqInd u w = if u = w then 1 else 0 := by
  unfold eqInd
  by_cases h : u = w
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Abstract exact local realization of the demanded equality indicator: demands `I` of widths
`a` between sites `V`, an index type `Idx`, supply edges `E ι` of widths `wd ι` between sites,
and vertex factors `K ι v` depending only on the demand and supply ends at `v`. -/
structure LocalRealization where
  I : Type
  [fintypeI : Fintype I]
  [decEqI : DecidableEq I]
  a : I → ℕ
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  demSrc : I → V
  demDst : I → V
  Idx : Type
  [fintypeIdx : Fintype Idx]
  E : Idx → Type
  [fintypeE : ∀ ι, Fintype (E ι)]
  [decEqE : ∀ ι, DecidableEq (E ι)]
  supSrc : (ι : Idx) → E ι → V
  supDst : (ι : Idx) → E ι → V
  wd : (ι : Idx) → E ι → ℕ
  K : (ι : Idx) → V → ((i : I) → Fin (a i) → ZMod 2) → ((i : I) → Fin (a i) → ZMod 2) →
    ((e : E ι) → (Fin (wd ι e) → ZMod 2) × (Fin (wd ι e) → ZMod 2)) → ZMod 2
  localDem : ∀ ι v u₁ w₁ u₂ w₂ s,
    (∀ i, demSrc i = v → u₁ i = u₂ i) →
    (∀ i, demDst i = v → w₁ i = w₂ i) →
    K ι v u₁ w₁ s = K ι v u₂ w₂ s
  localSup : ∀ ι v u w s₁ s₂,
    (∀ e, supSrc ι e = v → (s₁ e).1 = (s₂ e).1) →
    (∀ e, supDst ι e = v → (s₁ e).2 = (s₂ e).2) →
    K ι v u w s₁ = K ι v u w s₂
  exact : ∀ u w : (i : I) → Fin (a i) → ZMod 2,
    eqInd u w = ∑ ι : Idx, ∑ s : ((e : E ι) → Fin (wd ι e) → ZMod 2),
      ∏ v : V, K ι v u w (fun e => (s e, s e))

attribute [instance] LocalRealization.fintypeI LocalRealization.decEqI
attribute [instance] LocalRealization.fintypeV LocalRealization.decEqV
attribute [instance] LocalRealization.fintypeIdx LocalRealization.fintypeE
attribute [instance] LocalRealization.decEqE

namespace LocalRealization

variable (L : LocalRealization)

/-- Demand strings. -/
abbrev DemLab : Type := (i : L.I) → Fin (L.a i) → ZMod 2

/-- Shared supply labels at index `ι`. -/
abbrev SupLab (ι : L.Idx) : Type := (e : L.E ι) → Fin (L.wd ι e) → ZMod 2

/-- Product of the vertex factors at index `ι` on shared supply labels `sup`. -/
def kProd (ι : L.Idx) (u w : L.DemLab) (sup : L.SupLab ι) : ZMod 2 :=
  ∏ v : L.V, L.K ι v u w (fun e => (sup e, sup e))

end LocalRealization

/-- A single outer realization as a `LocalRealization` indexed by its admitted tuples. -/
def OuterWireRealization.toLocal {N : WireNetworkSpec} {a : N.I → ℕ} {H' C₀ : ℝ}
    (R : OuterWireRealization N a H' C₀) : LocalRealization where
  I := N.I
  a := a
  V := N.V
  demSrc := N.demSrc
  demDst := N.demDst
  Idx := {ι // ι ∈ R.admitted}
  E _ := N.E
  supSrc _ := N.supSrc
  supDst _ := N.supDst
  wd ι e := ι.1.1 + ι.1.2 e
  K ι v u w s := R.K ι.1 v (u, w) s
  localDem ι v u₁ w₁ u₂ w₂ s hu hw := R.localDem ι.1 v u₁ w₁ u₂ w₂ s hu hw
  localSup ι v u w s₁ s₂ h₁ h₂ := R.localSup ι.1 v (u, w) s₁ s₂ h₁ h₂
  exact u w := (R.exact u w).trans (Finset.sum_coe_sort R.admitted _).symm

/-- A finite family of outer realizations substituted simultaneously, as one
`LocalRealization` indexed by families of admitted tuples. -/
def familyLocal {Γ : Type} [Fintype Γ] [DecidableEq Γ] {N : Γ → WireNetworkSpec}
    {a : (γ : Γ) → (N γ).I → ℕ} {H' C₀ : ℝ}
    (R : (γ : Γ) → OuterWireRealization (N γ) (a γ) H' C₀) : LocalRealization where
  I := Σ γ, (N γ).I
  a i := a i.1 i.2
  V := Σ γ, (N γ).V
  demSrc i := ⟨i.1, (N i.1).demSrc i.2⟩
  demDst i := ⟨i.1, (N i.1).demDst i.2⟩
  Idx := (γ : Γ) → {ι // ι ∈ (R γ).admitted}
  E _ := Σ γ, (N γ).E
  supSrc _ e := ⟨e.1, (N e.1).supSrc e.2⟩
  supDst _ e := ⟨e.1, (N e.1).supDst e.2⟩
  wd ι e := (ι e.1).1.1 + (ι e.1).1.2 e.2
  K ι v u w s :=
    (R v.1).K (ι v.1).1 v.2 (fun i => u ⟨v.1, i⟩, fun i => w ⟨v.1, i⟩) (fun e => s ⟨v.1, e⟩)
  localDem ι v u₁ w₁ u₂ w₂ s hu hw := by
    rcases v with ⟨γ, v⟩
    exact (R γ).localDem (ι γ).1 v _ _ _ _ _
      (fun i hi => hu ⟨γ, i⟩ (congrArg (Sigma.mk γ) hi))
      (fun i hi => hw ⟨γ, i⟩ (congrArg (Sigma.mk γ) hi))
  localSup ι v u w s₁ s₂ h₁ h₂ := by
    rcases v with ⟨γ, v⟩
    exact (R γ).localSup (ι γ).1 v _ _ _
      (fun e he => h₁ ⟨γ, e⟩ (congrArg (Sigma.mk γ) he))
      (fun e he => h₂ ⟨γ, e⟩ (congrArg (Sigma.mk γ) he))
  exact u w := by
    refine (Fintype.prod_sigma _).trans ?_
    refine (Finset.prod_congr rfl fun γ _ => ((R γ).exact (fun i => u ⟨γ, i⟩)
      (fun i => w ⟨γ, i⟩)).trans (Finset.sum_coe_sort _ _).symm).trans ?_
    refine (Fintype.prod_sum _).trans (Finset.sum_congr rfl fun ι _ => ?_)
    refine (Fintype.prod_sum _).trans ?_
    refine (Equiv.sum_comp (Equiv.piCurry _) _).symm.trans
      (Finset.sum_congr rfl fun s _ => ?_)
    rw [Fintype.prod_sigma]
    rfl

namespace FGState

/-- Recast a bit string along a width equality. -/
def castStr {n m : ℕ} (h : n = m) (f : Fin n → ZMod 2) : Fin m → ZMod 2 :=
  fun k => f (Fin.cast h.symm k)

lemma castStr_castStr {n m : ℕ} (h : n = m) (h' : m = n) (f : Fin n → ZMod 2) :
    castStr h' (castStr h f) = f := by
  funext k
  rfl

/-- Functions on the fibres of `f` reassemble into functions on the domain. -/
def fiberPiEquiv {I P : Type} (f : I → P) (X : I → Type) :
    ((p : P) → (i : {i : I // f i = p}) → X i.1) ≃ ((i : I) → X i) where
  toFun g i := g (f i) ⟨i, rfl⟩
  invFun u _ i := u i.1
  left_inv g := by
    funext p i
    rcases i with ⟨i, rfl⟩
    rfl
  right_inv _ := rfl

/-- Placement of the demands of `L` on arcs of `S`: demand `i` is the arc `arcOf i` (width
`L.a i`), and sites of `L` sit at positions `site v` compatibly with demand endpoints. -/
structure DemandPlacement (S : FGState) (L : LocalRealization) where
  arcOf : L.I → S.Arc
  inj : Function.Injective arcOf
  width : ∀ i, S.b (arcOf i) = L.a i
  site : L.V → S.Pos
  site_demSrc : ∀ i, site (L.demSrc i) = S.src (arcOf i)
  site_demDst : ∀ i, site (L.demDst i) = S.dst (arcOf i)

namespace DemandPlacement

section Subst

variable {S : FGState} {L : LocalRealization} (P : DemandPlacement S L)

/-- Non-demand arcs of `S`. -/
abbrev NonDem : Type := {e : S.Arc // ¬ ∃ i, P.arcOf i = e}

/-- Labels of the non-demand arcs. -/
abbrev NonDemLab : Type := (e : P.NonDem) → Fin (S.b e.1) → ZMod 2

/-- Old arc labels read from non-demand labels `t` and demand strings `u`. -/
noncomputable def readOld (t : P.NonDemLab) (u : L.DemLab) (e : S.Arc) :
    Fin (S.b e) → ZMod 2 :=
  if h : ∃ i, P.arcOf i = e then
    castStr ((P.width h.choose).symm.trans (congrArg S.b h.choose_spec)) (u h.choose)
  else t ⟨e, h⟩

lemma readOld_arcOf (t : P.NonDemLab) (u : L.DemLab) (i : L.I) :
    P.readOld t u (P.arcOf i) = castStr (P.width i).symm (u i) := by
  have key : ∀ (j : L.I) (_ : P.arcOf j = P.arcOf i) (h : L.a j = S.b (P.arcOf i)),
      castStr h (u j) = castStr (P.width i).symm (u i) := by
    intro j hj h
    obtain rfl := P.inj hj
    rfl
  have hex : ∃ j, P.arcOf j = P.arcOf i := ⟨i, rfl⟩
  unfold readOld
  rw [dif_pos hex]
  exact key _ (Exists.choose_spec hex) _

lemma readOld_of_not (t : P.NonDemLab) (u : L.DemLab) {e : S.Arc}
    (h : ¬ ∃ i, P.arcOf i = e) : P.readOld t u e = t ⟨e, h⟩ := by
  unfold readOld
  rw [dif_neg h]

lemma readOld_congr {t₁ t₂ : P.NonDemLab} {u₁ u₂ : L.DemLab} {e : S.Arc}
    (ht : ∀ h : ¬ ∃ i, P.arcOf i = e, t₁ ⟨e, h⟩ = t₂ ⟨e, h⟩)
    (hu : ∀ i, P.arcOf i = e → u₁ i = u₂ i) :
    P.readOld t₁ u₁ e = P.readOld t₂ u₂ e := by
  by_cases hd : ∃ i, P.arcOf i = e
  · obtain ⟨i, rfl⟩ := hd
    rw [P.readOld_arcOf, P.readOld_arcOf, hu i rfl]
  · rw [P.readOld_of_not _ _ hd, P.readOld_of_not _ _ hd]
    exact ht hd

/-- Splitting a labelling of `S` into non-demand labels and demand strings. -/
noncomputable def labelSplitDem :
    ((e : S.Arc) → Fin (S.b e) → ZMod 2) ≃ P.NonDemLab × L.DemLab where
  toFun s := (fun e => s e.1, fun i => castStr (P.width i) (s (P.arcOf i)))
  invFun q := P.readOld q.1 q.2
  left_inv s := by
    funext e
    by_cases hd : ∃ i, P.arcOf i = e
    · obtain ⟨i, rfl⟩ := hd
      exact (P.readOld_arcOf _ _ i).trans (castStr_castStr (P.width i) _ _)
    · exact P.readOld_of_not _ _ hd
  right_inv q := by
    refine Prod.ext (funext fun e => ?_) (funext fun i => ?_)
    · exact P.readOld_of_not _ _ e.2
    · change castStr (P.width i) (P.readOld q.1 q.2 (P.arcOf i)) = q.2 i
      rw [P.readOld_arcOf]
      exact castStr_castStr (P.width i).symm _ _

/-- Product of the old factors with demand ends read from `u` (sources) and `w` (targets). -/
noncomputable def oldProd (t : P.NonDemLab) (u w : L.DemLab) : ZMod 2 :=
  ∏ p : S.Pos, S.F p (fun e => P.readOld t u e.1) (fun e => P.readOld t w e.1)

section Tuple

variable (ι : L.Idx)

/-- Arcs of the substituted state: non-demand arcs of `S` and supply edges `L.E ι`. -/
abbrev NewArc : Type := P.NonDem ⊕ L.E ι

/-- Sources of the substituted arcs. -/
def newSrc : P.NewArc ι → S.Pos :=
  Sum.elim (fun e => S.src e.1) (fun e => P.site (L.supSrc ι e))

/-- Targets of the substituted arcs. -/
def newDst : P.NewArc ι → S.Pos :=
  Sum.elim (fun e => S.dst e.1) (fun e => P.site (L.supDst ι e))

/-- Widths of the substituted arcs: old widths, and `L.wd ι e` on supply edges. -/
def newB : P.NewArc ι → ℕ :=
  Sum.elim (fun e => S.b e.1) (fun e => L.wd ι e)

/-- Outgoing arguments of a substituted factor at `p`. -/
abbrev OutLab (p : S.Pos) : Type :=
  (e : {e : P.NewArc ι // P.newSrc ι e = p}) → Fin (P.newB ι e.1) → ZMod 2

/-- Incoming arguments of a substituted factor at `p`. -/
abbrev InLab (p : S.Pos) : Type :=
  (e : {e : P.NewArc ι // P.newDst ι e = p}) → Fin (P.newB ι e.1) → ZMod 2

/-- Local demand source strings at `p`. -/
abbrev LocU (p : S.Pos) : Type :=
  (i : {i : L.I // P.site (L.demSrc i) = p}) → Fin (L.a i.1) → ZMod 2

/-- Local demand target strings at `p`. -/
abbrev LocW (p : S.Pos) : Type :=
  (i : {i : L.I // P.site (L.demDst i) = p}) → Fin (L.a i.1) → ZMod 2

/-- Zero extension of local demand source strings. -/
def extU (p : S.Pos) (uL : P.LocU p) (i : L.I) : Fin (L.a i) → ZMod 2 :=
  if h : P.site (L.demSrc i) = p then uL ⟨i, h⟩ else 0

/-- Zero extension of local demand target strings. -/
def extW (p : S.Pos) (wL : P.LocW p) (i : L.I) : Fin (L.a i) → ZMod 2 :=
  if h : P.site (L.demDst i) = p then wL ⟨i, h⟩ else 0

/-- Non-demand labels read from the outgoing arguments at `p` (zero elsewhere). -/
def tOut (p : S.Pos) (x : P.OutLab ι p) (e : P.NonDem) : Fin (S.b e.1) → ZMod 2 :=
  if h : S.src e.1 = p then x ⟨Sum.inl e, h⟩ else 0

/-- Non-demand labels read from the incoming arguments at `p` (zero elsewhere). -/
def tIn (p : S.Pos) (y : P.InLab ι p) (e : P.NonDem) : Fin (S.b e.1) → ZMod 2 :=
  if h : S.dst e.1 = p then y ⟨Sum.inl e, h⟩ else 0

/-- Supply assignment seen by site `v` placed at `p` (zero away from `v`). -/
def supArgs (p : S.Pos) (v : {v : L.V // P.site v = p}) (x : P.OutLab ι p)
    (y : P.InLab ι p) : (e : L.E ι) → (Fin (L.wd ι e) → ZMod 2) × (Fin (L.wd ι e) → ZMod 2) :=
  fun e =>
    (if h : L.supSrc ι e = v.1 then x ⟨Sum.inr e, (congrArg P.site h).trans v.2⟩ else 0,
     if h : L.supDst ι e = v.1 then y ⟨Sum.inr e, (congrArg P.site h).trans v.2⟩ else 0)

/-- Substituted factor at `p`: local sum over the demand-end strings at `p` of the old factor
times the realization factors of all sites placed at `p`. -/
noncomputable def substF (p : S.Pos) (x : P.OutLab ι p) (y : P.InLab ι p) : ZMod 2 :=
  ∑ uL : P.LocU p, ∑ wL : P.LocW p,
    S.F p (fun e => P.readOld (P.tOut ι p x) (P.extU p uL) e.1)
        (fun e => P.readOld (P.tIn ι p y) (P.extW p wL) e.1) *
      ∏ v : {v : L.V // P.site v = p},
        L.K ι v.1 (P.extU p uL) (P.extW p wL) (P.supArgs ι p v x y)

/-- The substituted factor graph for index `ι`. -/
noncomputable def substState : FGState where
  Pos := S.Pos
  Arc := P.NewArc ι
  src := P.newSrc ι
  dst := P.newDst ι
  b := P.newB ι
  F := P.substF ι

/-- Labels of the substituted state split into non-demand labels and supply labels. -/
def joinEquiv : ((e : P.NewArc ι) → Fin (P.newB ι e) → ZMod 2) ≃
    P.NonDemLab × L.SupLab ι where
  toFun s := (fun e => s (Sum.inl e), fun e => s (Sum.inr e))
  invFun q e := match e with
    | Sum.inl e => q.1 e
    | Sum.inr e => q.2 e
  left_inv s := by
    funext e
    cases e <;> rfl
  right_inv _ := rfl

lemma extU_apply_of (p : S.Pos) (uL : P.LocU p) (i : L.I) (h : P.site (L.demSrc i) = p) :
    P.extU p uL i = uL ⟨i, h⟩ := by
  unfold extU
  exact dif_pos h

lemma extW_apply_of (p : S.Pos) (wL : P.LocW p) (i : L.I) (h : P.site (L.demDst i) = p) :
    P.extW p wL i = wL ⟨i, h⟩ := by
  unfold extW
  exact dif_pos h

lemma tOut_apply_of (p : S.Pos) (x : P.OutLab ι p) (e : P.NonDem) (h : S.src e.1 = p) :
    P.tOut ι p x e = x ⟨Sum.inl e, h⟩ := by
  unfold tOut
  exact dif_pos h

lemma tIn_apply_of (p : S.Pos) (y : P.InLab ι p) (e : P.NonDem) (h : S.dst e.1 = p) :
    P.tIn ι p y e = y ⟨Sum.inl e, h⟩ := by
  unfold tIn
  exact dif_pos h

lemma supArgs_fst_of (p : S.Pos) (v : {v : L.V // P.site v = p}) (x : P.OutLab ι p)
    (y : P.InLab ι p) (e : L.E ι) (h : L.supSrc ι e = v.1) :
    (P.supArgs ι p v x y e).1 = x ⟨Sum.inr e, (congrArg P.site h).trans v.2⟩ := by
  unfold supArgs
  exact dif_pos h

lemma supArgs_snd_of (p : S.Pos) (v : {v : L.V // P.site v = p}) (x : P.OutLab ι p)
    (y : P.InLab ι p) (e : L.E ι) (h : L.supDst ι e = v.1) :
    (P.supArgs ι p v x y e).2 = y ⟨Sum.inr e, (congrArg P.site h).trans v.2⟩ := by
  unfold supArgs
  exact dif_pos h

/-- For fixed non-demand and supply labels, the product of the substituted factors expands
into the sum over demand strings of realization factors times old factors. -/
theorem prod_substF_eq (t : P.NonDemLab) (sup : L.SupLab ι) :
    ∏ p : S.Pos, P.substF ι p (fun e => (P.joinEquiv ι).symm (t, sup) e.1)
        (fun e => (P.joinEquiv ι).symm (t, sup) e.1) =
      ∑ u : L.DemLab, ∑ w : L.DemLab, L.kProd ι u w sup * P.oldProd t u w := by
  unfold substF
  rw [Fintype.prod_sum]
  refine (Finset.sum_congr rfl fun U _ => Fintype.prod_sum _).trans ?_
  refine (Equiv.sum_comp (fiberPiEquiv (fun i => P.site (L.demSrc i))
    (fun i => Fin (L.a i) → ZMod 2)).symm _).symm.trans ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  refine (Equiv.sum_comp (fiberPiEquiv (fun i => P.site (L.demDst i))
    (fun i => Fin (L.a i) → ZMod 2)).symm _).symm.trans ?_
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]
  refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_comm _ _)
  · unfold oldProd
    refine Finset.prod_congr rfl fun p _ => congrArg₂ (S.F p) (funext fun e => ?_)
      (funext fun e => ?_)
    · refine P.readOld_congr (fun h => ?_) (fun i hi => ?_)
      · exact (P.tOut_apply_of ι p _ ⟨e.1, h⟩ e.2).trans rfl
      · exact P.extU_apply_of p _ i
          ((P.site_demSrc i).trans ((congrArg S.src hi).trans e.2))
    · refine P.readOld_congr (fun h => ?_) (fun i hi => ?_)
      · exact (P.tIn_apply_of ι p _ ⟨e.1, h⟩ e.2).trans rfl
      · exact P.extW_apply_of p _ i
          ((P.site_demDst i).trans ((congrArg S.dst hi).trans e.2))
  · unfold LocalRealization.kProd
    rw [← Equiv.prod_comp (Equiv.sigmaFiberEquiv P.site)
      (fun v => L.K ι v u w (fun e => (sup e, sup e))), Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun v _ => ?_
    refine (L.localDem ι v.1 _ _ u w _ (fun i hi => ?_) (fun i hi => ?_)).trans
      (L.localSup ι v.1 u w _ _ (fun e he => ?_) (fun e he => ?_))
    · exact P.extU_apply_of p _ i ((congrArg P.site hi).trans v.2)
    · exact P.extW_apply_of p _ i ((congrArg P.site hi).trans v.2)
    · exact (P.supArgs_fst_of ι p v _ _ e he).trans rfl
    · exact (P.supArgs_snd_of ι p v _ _ e he).trans rfl

/-- Closed value of the substituted state as a sum over non-demand labels, demand strings and
supply labels. -/
theorem closedValue_substState :
    (P.substState ι).closedValue =
      ∑ t : P.NonDemLab, ∑ u : L.DemLab, ∑ w : L.DemLab, ∑ sup : L.SupLab ι,
        L.kProd ι u w sup * P.oldProd t u w := by
  unfold FGState.closedValue
  refine (Equiv.sum_comp (P.joinEquiv ι).symm _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine (Finset.sum_congr rfl fun sup _ => P.prod_substF_eq ι t sup).trans ?_
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

end Tuple

/-- Inserting the demanded equality indicator: the closed value of `S` as a sum over
non-demand labels and independent source/target demand strings. -/
theorem closedValue_eq_eqInd :
    S.closedValue =
      ∑ t : P.NonDemLab, ∑ u : L.DemLab, ∑ w : L.DemLab, eqInd u w * P.oldProd t u w := by
  unfold FGState.closedValue
  rw [← Equiv.sum_comp P.labelSplitDem.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
  simp only [eqInd_eq_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rfl

/-- Exact `(18)` realization substitution: replacing the demand arcs of `S` by the local
realization `L` (vertex factors at the placed sites plus supply arcs) preserves the closed
value, summed over the realization index. -/
theorem closedValue_eq_sum_substState :
    S.closedValue = ∑ ι : L.Idx, (P.substState ι).closedValue := by
  rw [P.closedValue_eq_eqInd]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun ι _ => (P.closedValue_substState ι).symm)
  have h1 : ∀ (t : P.NonDemLab) (u w : L.DemLab),
      eqInd u w * P.oldProd t u w =
        ∑ ι : L.Idx, ∑ sup : L.SupLab ι, L.kProd ι u w sup * P.oldProd t u w := by
    intro t u w
    rw [L.exact u w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [Finset.sum_mul]
    rfl
  refine (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun w _ => h1 t u w).trans ?_
  refine (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun t _ => Finset.sum_comm).trans ?_
  exact Finset.sum_comm

end Subst

/-- Placement of a finite family of networks: demand `i` of network `γ` is the arc
`arcOf γ i` (jointly injective), and vertex `v` of network `γ` sits at `site γ v`. -/
def ofFamily {S : FGState} {Γ : Type} [Fintype Γ] [DecidableEq Γ] {N : Γ → WireNetworkSpec}
    {a : (γ : Γ) → (N γ).I → ℕ} {H' C₀ : ℝ}
    (R : (γ : Γ) → OuterWireRealization (N γ) (a γ) H' C₀)
    (arcOf : (γ : Γ) → (N γ).I → S.Arc)
    (inj : Function.Injective (fun x : Σ γ, (N γ).I => arcOf x.1 x.2))
    (width : ∀ γ i, S.b (arcOf γ i) = a γ i) (site : (γ : Γ) → (N γ).V → S.Pos)
    (site_demSrc : ∀ γ i, site γ ((N γ).demSrc i) = S.src (arcOf γ i))
    (site_demDst : ∀ γ i, site γ ((N γ).demDst i) = S.dst (arcOf γ i)) :
    DemandPlacement S (familyLocal R) where
  arcOf x := arcOf x.1 x.2
  inj := inj
  width x := width x.1 x.2
  site v := site v.1 v.2
  site_demSrc x := site_demSrc x.1 x.2
  site_demDst x := site_demDst x.1 x.2

end DemandPlacement

/-- Single-network realization substitution, summed over the admitted outer tuples. -/
theorem closedValue_eq_sum_single {S : FGState} {N : WireNetworkSpec} {a : N.I → ℕ}
    {H' C₀ : ℝ} {R : OuterWireRealization N a H' C₀} (P : DemandPlacement S R.toLocal) :
    S.closedValue = ∑ ι : {ι // ι ∈ R.admitted}, (P.substState ι).closedValue :=
  P.closedValue_eq_sum_substState

/-- Simultaneous realization substitution for a finite family of networks, summed over all
families of admitted outer tuples. -/
theorem closedValue_eq_sum_family {S : FGState} {Γ : Type} [Fintype Γ] [DecidableEq Γ]
    {N : Γ → WireNetworkSpec} {a : (γ : Γ) → (N γ).I → ℕ} {H' C₀ : ℝ}
    {R : (γ : Γ) → OuterWireRealization (N γ) (a γ) H' C₀}
    (P : DemandPlacement S (familyLocal R)) :
    S.closedValue =
      ∑ ι : (γ : Γ) → {ι // ι ∈ (R γ).admitted}, (P.substState ι).closedValue :=
  P.closedValue_eq_sum_substState

end FGState

end Superlinear.CompressionBridge
