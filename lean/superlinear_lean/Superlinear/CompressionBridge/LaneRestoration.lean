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
public import Superlinear.CompressionBridge.LaneRestorationTopology

/-!
# Lane Degree-`D` Restoration (`compression.md §6`)

Starting from the tie state `R.tieState S` (same closed value as `S`), every tie matrix (one per
kind and group) is replaced by an outer realization on the degree-4 comparison network
`deg4_matrix_net R.Dg R.d_pos` (`tiePlacement`, simultaneous family substitution). For every
family index `ι` the substituted factor graph is turned into a lane state over the degree-64
restored graph `R.newGraph` (`restoredState ι`) by exact moves:

* host merge along `id` (hides the self-loop supply edges of the comparison graph),
* zero-width padding along the stub pairing (`R.PadArc`),
* `FGState.toLane` along `ofArcsArcEquiv`.

Results: `laneRestoration : LaneStepResult S` and the energy bound `restoredState_Lc_le`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Sum helpers -/

/-- Subtype sums are bounded by full sums of a nonnegative dominating function. -/
lemma restSum_subtype_le {α : Type} [Fintype α] (p : α → Prop) {F : Fintype {x // p x}}
    (f g : α → ℝ) (hfg : ∀ x, p x → f x ≤ g x) (hg : ∀ x, 0 ≤ g x) :
    ∑ x : {x // p x}, f x.1 ≤ ∑ x, g x := by
  classical
  calc ∑ x : {x // p x}, f x.1 ≤ ∑ x : {x // p x}, g x.1 :=
        Finset.sum_le_sum fun x _ => hfg x.1 x.2
    _ = ∑ x ∈ Finset.univ.filter p, g x := (Finset.sum_subtype _ (by simp) g).symm
    _ ≤ ∑ x, g x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hg x

/-- Zero-width padding does not change sums of `F (width)` when `F 0 = 0`. -/
lemma restSum_padZero (X : FGState) (Z : Type) [Fintype Z] [DecidableEq Z] (zs zd : Z → X.Pos)
    (F : ℕ → ℝ) (hF : F 0 = 0) :
    ∑ e : (X.padZero Z zs zd).Arc, F ((X.padZero Z zs zd).b e) = ∑ e : X.Arc, F (X.b e) :=
  (Fintype.sum_sum_type _).trans
    ((congrArg (fun t => ∑ e : X.Arc, F (X.b e) + t) (Finset.sum_eq_zero fun _ _ => hF)).trans
      (add_zero _))

/-- A host merge only drops arcs. -/
lemma restSum_merge_le (X : FGState) {P' : Type} [Fintype P'] [DecidableEq P'] (π : X.Pos → P')
    (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) :
    ∑ e : (X.merge π).Arc, F ((X.merge π).b e) ≤ ∑ e : X.Arc, F (X.b e) :=
  restSum_subtype_le (fun e => ¬ π (X.src e) = π (X.dst e)) (fun e => F (X.b e))
    (fun e => F (X.b e)) (fun _ _ => le_rfl) fun _ => hF _

namespace RestorationData

variable (R : RestorationData)

/-! ### Reindexing old wires -/

/-- `((a, g'), i) ↦ (a, oldLane i g')`. -/
noncomputable def extPartEquiv : (R.G.BaseArc × R.Lane') × Fin R.G.d ≃ R.G.Arc where
  toFun q := (q.1.1, R.oldLane q.2 q.1.2)
  invFun f := ((f.1, (R.laneSplit f.2).2), R.idxEquiv (R.laneSplit f.2).1)
  left_inv q := by
    obtain ⟨⟨a, g'⟩, i⟩ := q
    have h := R.split_oldLane i g'
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext rfl h.2) h.1
  right_inv f := by
    obtain ⟨a, ℓ⟩ := f
    exact Prod.ext rfl (R.oldLane_split ℓ)

/-- `((x, g'), (i, h)) ↦ (((x, i), g'), h)`. -/
def tieSlotEquiv : R.Grp × (Fin R.G.d × Fin R.G.d) ≃ R.NPos × Fin R.G.d where
  toFun q := (((q.1.1, q.2.1), q.1.2), q.2.2)
  invFun q := ((q.1.1.1, q.1.2), (q.1.1.2, q.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(w, h) ↦ outArc w h`. -/
def outPairEquiv : R.G.Pos × Fin R.G.d ≃ R.G.Arc where
  toFun q := R.G.outArc q.1 q.2
  invFun f := ((f.1.1, f.2), f.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(w, h) ↦ inArc w h`. -/
noncomputable def inPairEquiv : R.G.Pos × Fin R.G.d ≃ R.G.Arc :=
  (Equiv.sigmaEquivProd _ _).symm.trans
    ((Equiv.sigmaCongrRight fun w => R.G.inSlotEquiv w).trans
      (Equiv.sigmaFiberEquiv R.G.arcDst))

variable (S : LaneState R.G)

lemma sum_extParts_sq :
    ∑ ag : R.G.BaseArc × R.Lane', ∑ i : Fin R.G.d, ((R.extParts S ag.1 ag.2 i : ℕ) : ℝ) ^ 2 =
      ∑ f : R.G.Arc, ((S.b f : ℕ) : ℝ) ^ 2 := by
  rw [← Fintype.sum_prod_type' (fun (ag : R.G.BaseArc × R.Lane') (i : Fin R.G.d) =>
    ((R.extParts S ag.1 ag.2 i : ℕ) : ℝ) ^ 2)]
  exact Fintype.sum_equiv R.extPartEquiv _ (fun f => ((S.b f : ℕ) : ℝ) ^ 2) fun _ => rfl

lemma sum_tieWd_sq :
    ∑ γ : R.TieGrp, ∑ ih : (deg4_matrix_net R.Dg R.d_pos).I,
        ((R.tieWd S γ ih.1 ih.2 : ℕ) : ℝ) ^ 2 =
      2 * ∑ f : R.G.Arc, ((S.b f : ℕ) : ℝ) ^ 2 := by
  have hc : ∀ c : Bool, ∑ p : R.Grp, ∑ ih : (deg4_matrix_net R.Dg R.d_pos).I,
      ((R.tieWd S (c, p) ih.1 ih.2 : ℕ) : ℝ) ^ 2 = ∑ f : R.G.Arc, ((S.b f : ℕ) : ℝ) ^ 2 := by
    intro c
    refine (Fintype.sum_prod_type' (fun (p : R.Grp) (ih : Fin R.G.d × Fin R.G.d) =>
      ((R.tieWd S (c, p) ih.1 ih.2 : ℕ) : ℝ) ^ 2)).symm.trans ?_
    cases c
    · exact Fintype.sum_equiv (R.tieSlotEquiv.trans
        ((R.oldPosEquiv.prodCongr (Equiv.refl _)).trans R.inPairEquiv)) _ _ fun _ => rfl
    · exact Fintype.sum_equiv (R.tieSlotEquiv.trans
        ((R.oldPosEquiv.prodCongr (Equiv.refl _)).trans R.outPairEquiv)) _ _ fun _ => rfl
  calc _ = ∑ c : Bool, ∑ p : R.Grp, ∑ ih : (deg4_matrix_net R.Dg R.d_pos).I,
        ((R.tieWd S (c, p) ih.1 ih.2 : ℕ) : ℝ) ^ 2 :=
        Fintype.sum_prod_type (fun γ : R.TieGrp => ∑ ih : (deg4_matrix_net R.Dg R.d_pos).I,
          ((R.tieWd S γ ih.1 ih.2 : ℕ) : ℝ) ^ 2)
    _ = ∑ _c : Bool, ∑ f : R.G.Arc, ((S.b f : ℕ) : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun c _ => hc c
    _ = 2 * ∑ f : R.G.Arc, ((S.b f : ℕ) : ℝ) ^ 2 := by rw [Fintype.sum_bool]; ring

end RestorationData

namespace RestorationData

variable (R : RestorationData)

/-! ### Padding arcs -/

/-- Padding arcs `(x, k, b, g')`: padding pair `(k, b)` of group `(x, g')`. -/
abbrev PadArc : Type := R.G.X × Fin R.padM × Bool × R.Lane'

/-- Source of a padding arc. -/
noncomputable def padSrc (z : R.PadArc) : R.NPos :=
  (R.rSrc (.inr (.inr (z.1, z.2.1, z.2.2.1))), z.2.2.2)

/-- Target of a padding arc. -/
noncomputable def padDst (z : R.PadArc) : R.NPos :=
  (R.rDst (.inr (.inr (z.1, z.2.1, z.2.2.1))), z.2.2.2)

/-- Copy index of a tie kind. -/
def copyIdx (c : Bool) : Fin 2 := if c then 1 else 0

/-- Tie kind of a copy index. -/
def copyKind (c : Fin 2) : Bool := decide (c = 1)

/-- New positions are the positions of the restored graph. -/
def restPosEquiv : R.NPos ≃ R.newGraph.Pos := Equiv.refl _

/-! ### Tie placement and the restored states -/

variable (S : LaneState R.G) {H' C₀ : ℝ}
  (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
    OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)

/-- Placement of all tie matrices: demand `(i, h)` of tie group `γ` is the tie arc `(γ, (i, h))`,
vertex `v` of the comparison network of `γ = (c, (x, g'))` sits at `((x, v), g')`. -/
noncomputable def tiePlacement :
    FGState.DemandPlacement (R.tieState S)
      (familyLocal fun γ : R.TieGrp => Rz (fun ih => R.tieWd S γ ih.1 ih.2)) :=
  FGState.DemandPlacement.ofFamily (fun γ : R.TieGrp => Rz (fun ih => R.tieWd S γ ih.1 ih.2))
    (fun γ ih => (Sum.inr (γ, ih) : R.TArc))
    (by
      rintro ⟨γ₁, i₁⟩ ⟨γ₂, i₂⟩ h
      cases h
      rfl)
    (fun _ _ => rfl) (fun γ v => ((γ.2.1, v), γ.2.2)) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Family indices of the tie substitution. -/
abbrev TieIdx : Type :=
  (familyLocal fun γ : R.TieGrp => Rz (fun ih => R.tieWd S γ ih.1 ih.2)).Idx

/-- Merge along `id` (drops self-loop supply edges into local sums), then zero-width padding. -/
noncomputable def paddedState (ι : R.TieIdx S Rz) : FGState :=
  (((R.tiePlacement S Rz).substState ι).merge (id : R.NPos → R.NPos)).padZero R.PadArc
    R.padSrc R.padDst

/-- Arcs of `paddedState ι` (unfolded). -/
abbrev PArc (ι : R.TieIdx S Rz) : Type :=
  {e : (R.tiePlacement S Rz).NewArc ι //
    ¬ (R.tiePlacement S Rz).newSrc ι e = (R.tiePlacement S Rz).newDst ι e} ⊕ R.PadArc

/-- Arcs of `paddedState ι` → new base arcs × remaining lanes. -/
noncomputable def restArcFwd (ι : R.TieIdx S Rz) : R.PArc S Rz ι → R.RArc × R.Lane'
  | Sum.inl ⟨Sum.inl ⟨Sum.inl ag, _⟩, _⟩ => (Sum.inl ag.1, ag.2)
  | Sum.inl ⟨Sum.inl ⟨Sum.inr t, h⟩, _⟩ => absurd ⟨⟨t.1, t.2⟩, rfl⟩ h
  | Sum.inl ⟨Sum.inr e, hne⟩ =>
    (Sum.inr (Sum.inl (e.1.2.1, copyIdx e.1.1, ⟨e.2.1, e.2.2, fun h => hne
      (congrArg (fun v : Fin R.G.d => (((e.1.2.1, v), e.1.2.2) : R.NPos)) h)⟩)), e.1.2.2)
  | Sum.inr z => (Sum.inr (Sum.inr (z.1, z.2.1, z.2.2.1)), z.2.2.2)

/-- New base arcs × remaining lanes → arcs of `paddedState ι`. -/
noncomputable def restArcBwd (ι : R.TieIdx S Rz) : R.RArc × R.Lane' → R.PArc S Rz ι
  | (Sum.inl a, g') => Sum.inl ⟨Sum.inl ⟨Sum.inl (a, g'), fun ⟨_, h⟩ => Sum.inr_ne_inl h⟩,
      fun h => R.G.loopless a (congrArg (fun p : R.NPos => p.1.1) h).symm⟩
  | (Sum.inr (Sum.inl (x, c, e)), g') =>
    Sum.inl ⟨Sum.inr ⟨(copyKind c, (x, g')), ⟨e.1, e.2.1⟩⟩,
      fun h => e.2.2 (congrArg (fun p : R.NPos => p.1.2) h)⟩
  | (Sum.inr (Sum.inr (x, k, b)), g') => Sum.inr (x, k, b, g')

/-- Arcs of `paddedState ι` ↔ new base arcs × remaining lanes. -/
noncomputable def restArcPairEquiv (ι : R.TieIdx S Rz) : R.PArc S Rz ι ≃ R.RArc × R.Lane' where
  toFun := R.restArcFwd S Rz ι
  invFun := R.restArcBwd S Rz ι
  left_inv x := by
    rcases x with ⟨⟨⟨a, g'⟩ | t, hd⟩ | ⟨⟨c, x, g'⟩, e⟩, hne⟩ | z
    · rfl
    · exact absurd ⟨⟨t.1, t.2⟩, rfl⟩ hd
    · cases c <;> rfl
    · rfl
  right_inv y := by
    rcases y with ⟨a | ⟨x, c, e⟩ | ⟨x, k, b⟩, g'⟩
    · rfl
    · fin_cases c <;> rfl
    · rfl

/-- Arcs of `paddedState ι` ↔ actual arcs of the restored graph. -/
noncomputable def restArcEquiv (ι : R.TieIdx S Rz) :
    (R.paddedState S Rz ι).Arc ≃ R.newGraph.Arc :=
  (R.restArcPairEquiv S Rz ι).trans
    (ofArcsArcEquiv R.rSrc R.rDst 64 R.L' R.rDispl R.card_rSrc R.card_rDst R.rLoopless)

lemma restArcEquiv_src (ι : R.TieIdx S Rz) (e : (R.paddedState S Rz ι).Arc) :
    R.newGraph.arcSrc (R.restArcEquiv S Rz ι e) =
      R.restPosEquiv ((R.paddedState S Rz ι).src e) := by
  rcases e with ⟨⟨⟨a, g'⟩ | t, hd⟩ | e, hne⟩ | z
  · rfl
  · exact absurd ⟨⟨t.1, t.2⟩, rfl⟩ hd
  · rfl
  · rfl

lemma restArcEquiv_dst (ι : R.TieIdx S Rz) (e : (R.paddedState S Rz ι).Arc) :
    R.newGraph.arcDst (R.restArcEquiv S Rz ι e) =
      R.restPosEquiv ((R.paddedState S Rz ι).dst e) := by
  refine (ofArcs_arcDst R.rSrc R.rDst 64 R.L' R.rDispl R.card_rSrc R.card_rDst R.rLoopless
    (R.restArcFwd S Rz ι e).1 (R.restArcFwd S Rz ι e).2).trans ?_
  rcases e with ⟨⟨⟨a, g'⟩ | t, hd⟩ | e, hne⟩ | z
  · rfl
  · exact absurd ⟨⟨t.1, t.2⟩, rfl⟩ hd
  · exact Prod.ext rfl (add_zero _)
  · exact Prod.ext rfl (add_zero _)

/-- `compression.md §6`: the restored lane state of family index `ι` over the degree-64 graph. -/
noncomputable def restoredState (ι : R.TieIdx S Rz) : LaneState R.newGraph :=
  (R.paddedState S Rz ι).toLane R.newGraph R.restPosEquiv (R.restArcEquiv S Rz ι)
    (R.restArcEquiv_src S Rz ι) (R.restArcEquiv_dst S Rz ι)

theorem closedValue_restoredState (ι : R.TieIdx S Rz) :
    (R.restoredState S Rz ι).closedValue =
      ((R.tiePlacement S Rz).substState ι).closedValue :=
  ((R.paddedState S Rz ι).closedValue_toLane _ _ _ _ _).trans
    ((FGState.closedValue_padZero _ _ _ _).trans (FGState.closedValue_merge _ _))

/-- `compression.md §6`: the exact `(18)` degree-`D` restoration step. -/
noncomputable def laneRestoration : LaneStepResult S where
  Idx := R.TieIdx S Rz
  fintypeIdx :=
    (familyLocal fun γ : R.TieGrp => Rz (fun ih => R.tieWd S γ ih.1 ih.2)).fintypeIdx
  graph _ := R.newGraph
  state := R.restoredState S Rz
  exact := by
    rw [← R.closedValue_tieState S, (R.tiePlacement S Rz).closedValue_eq_sum_substState]
    exact Finset.sum_congr rfl fun ι _ => (R.closedValue_restoredState S Rz ι).symm

/-! ### Energy of the restored states -/

/-- Squared widths of the padded state. -/
noncomputable def padSq (ι : R.TieIdx S Rz) : ℝ :=
  ∑ e : (R.paddedState S Rz ι).Arc, (((R.paddedState S Rz ι).b e : ℕ) : ℝ) ^ 2

/-- Squared widths of the concatenated external wires. -/
noncomputable def extSq : ℝ :=
  ∑ ag : R.G.BaseArc × R.Lane', ((∑ i, R.extParts S ag.1 ag.2 i : ℕ) : ℝ) ^ 2

/-- Squared widths of all supply edges of the substituted comparison networks. -/
noncomputable def supSq (ι : R.TieIdx S Rz) : ℝ :=
  ∑ γ : R.TieGrp, ∑ e : (deg4_matrix_net R.Dg R.d_pos).E,
    (((ι γ).1.1 + (ι γ).1.2 e : ℕ) : ℝ) ^ 2

lemma Lc_restoredState (ι : R.TieIdx S Rz) :
    (R.restoredState S Rz ι).Lc = R.padSq S Rz ι * ((R.G.numPos : ℝ) * 64) := by
  have hK : ((R.newGraph.numPos * R.newGraph.d : ℕ) : ℝ) = (R.G.numPos : ℝ) * 64 := by
    rw [R.newGraph_numPos, R.newGraph_d, Nat.cast_mul]
    norm_num
  unfold LaneState.Lc padSq
  rw [hK, ← Finset.sum_mul]
  congr 1
  exact Equiv.sum_comp (R.restArcEquiv S Rz ι).symm
    (fun e => (((R.paddedState S Rz ι).b e : ℕ) : ℝ) ^ 2)

lemma padSq_le (ι : R.TieIdx S Rz) : R.padSq S Rz ι ≤ R.extSq S + R.supSq S Rz ι := by
  have hF : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) ^ 2 := fun n => sq_nonneg _
  have h1 := restSum_padZero (((R.tiePlacement S Rz).substState ι).merge
    (id : R.NPos → R.NPos)) R.PadArc R.padSrc R.padDst (fun n : ℕ => (n : ℝ) ^ 2) (by norm_num)
  have h2 := restSum_merge_le ((R.tiePlacement S Rz).substState ι) (id : R.NPos → R.NPos)
    (fun n : ℕ => (n : ℝ) ^ 2) hF
  have h3 : ∑ e : ((R.tiePlacement S Rz).substState ι).Arc,
      ((((R.tiePlacement S Rz).substState ι).b e : ℕ) : ℝ) ^ 2 ≤
      R.extSq S + R.supSq S Rz ι := by
    refine (Fintype.sum_sum_type _).trans_le (add_le_add ?_ (Fintype.sum_sigma _).le)
    refine (restSum_subtype_le _ (fun u => ((R.tB S u : ℕ) : ℝ) ^ 2)
      (Sum.elim (fun ag => ((∑ i, R.extParts S ag.1 ag.2 i : ℕ) : ℝ) ^ 2) fun _ => 0)
      ?_ ?_).trans (le_of_eq ?_)
    · rintro (ag | t) h
      · exact le_rfl
      · exact absurd ⟨⟨t.1, t.2⟩, rfl⟩ h
    · rintro (ag | t)
      · exact sq_nonneg _
      · exact le_rfl
    · rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]
      rfl
  exact (h1.trans_le h2).trans h3

lemma supSq_le (ι : R.TieIdx S Rz) :
    R.supSq S Rz ι ≤ H' * (2 * ∑ f : R.G.Arc, ((S.b f : ℕ) : ℝ) ^ 2) +
      (Fintype.card R.TieGrp : ℝ) * C₀ := by
  have hγ : ∀ γ : R.TieGrp, ∑ e : (deg4_matrix_net R.Dg R.d_pos).E,
      (((ι γ).1.1 + (ι γ).1.2 e : ℕ) : ℝ) ^ 2 ≤
      H' * ∑ ih : (deg4_matrix_net R.Dg R.d_pos).I, ((R.tieWd S γ ih.1 ih.2 : ℕ) : ℝ) ^ 2 +
        C₀ := by
    intro γ
    have hE := (Rz fun ih => R.tieWd S γ ih.1 ih.2).energy_bound (ι γ).1 (ι γ).2
    have hq : ∀ e, (deg4_matrix_net R.Dg R.d_pos).q e = 1 := fun _ => rfl
    have hp : ∀ i, (deg4_matrix_net R.Dg R.d_pos).p i = 1 := fun _ => rfl
    simp only [Compression.weightedNormSq, hq, hp, div_one] at hE
    push_cast
    exact hE
  unfold supSq
  refine (Finset.sum_le_sum fun γ _ => hγ γ).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, R.sum_tieWd_sq S, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

lemma Lc_eq_sum : S.Lc = (∑ f : R.G.Arc, ((S.b f : ℕ) : ℝ) ^ 2) *
    ((R.G.numPos : ℝ) * R.G.d) := by
  unfold LaneState.Lc
  rw [Finset.sum_mul, Nat.cast_mul]

lemma extSq_le : R.extSq S * ((R.G.numPos : ℝ) * 64) ≤ 64 * S.Lc := by
  rw [R.Lc_eq_sum S]
  unfold extSq
  rw [Finset.sum_mul]
  calc ∑ ag : R.G.BaseArc × R.Lane',
        ((∑ i, R.extParts S ag.1 ag.2 i : ℕ) : ℝ) ^ 2 * ((R.G.numPos : ℝ) * 64)
      ≤ ∑ ag : R.G.BaseArc × R.Lane', 64 * ((∑ i, ((R.extParts S ag.1 ag.2 i : ℕ) : ℝ) ^ 2) *
          ((R.G.numPos : ℝ) * (Fintype.card (Fin R.G.d) : ℝ))) :=
        Finset.sum_le_sum fun ag _ =>
          concat_energy_le (R.extParts S ag.1 ag.2) _ 64 (Nat.cast_nonneg _) (by norm_num)
    _ = 64 * ((∑ ag : R.G.BaseArc × R.Lane', ∑ i, ((R.extParts S ag.1 ag.2 i : ℕ) : ℝ) ^ 2) *
          ((R.G.numPos : ℝ) * R.G.d)) := by
        rw [Fintype.card_fin, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by rw [R.sum_extParts_sq S]

lemma card_tieGrp_mul : Fintype.card R.TieGrp * R.G.d = 2 * R.G.numPos := by
  unfold LaneBaseGraph.numPos
  rw [R.hD, R.hL]
  simp only [TieGrp, Grp, Lane', Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, pow_add]
  ring

/-- `compression.md §6` energy bound: concatenated external wires cost at most `64 Lc`, the
substituted comparison networks cost `(16)` per tie matrix, padding is free. -/
theorem restoredState_Lc_le (ι : R.TieIdx S Rz) :
    (R.restoredState S Rz ι).Lc ≤
      64 * (1 + 2 * H' / R.G.d) * S.Lc + 128 * C₀ * (R.G.numPos : ℝ) ^ 2 / R.G.d := by
  have hD : (0 : ℝ) < R.G.d := by exact_mod_cast R.d_pos
  have hP : (0 : ℝ) ≤ (R.G.numPos : ℝ) * 64 := by positivity
  have hcard : (Fintype.card R.TieGrp : ℝ) = 2 * R.G.numPos / R.G.d := by
    rw [eq_div_iff hD.ne']
    exact_mod_cast R.card_tieGrp_mul
  rw [R.Lc_restoredState S Rz ι]
  calc R.padSq S Rz ι * ((R.G.numPos : ℝ) * 64)
      ≤ (R.extSq S + R.supSq S Rz ι) * ((R.G.numPos : ℝ) * 64) :=
        mul_le_mul_of_nonneg_right (R.padSq_le S Rz ι) hP
    _ = R.extSq S * ((R.G.numPos : ℝ) * 64) + R.supSq S Rz ι * ((R.G.numPos : ℝ) * 64) :=
        add_mul _ _ _
    _ ≤ 64 * S.Lc + (H' * (2 * ∑ f : R.G.Arc, ((S.b f : ℕ) : ℝ) ^ 2) +
          (Fintype.card R.TieGrp : ℝ) * C₀) * ((R.G.numPos : ℝ) * 64) :=
        add_le_add (R.extSq_le S) (mul_le_mul_of_nonneg_right (R.supSq_le S Rz ι) hP)
    _ = _ := by
        rw [hcard, R.Lc_eq_sum S]
        field_simp
        ring

end RestorationData

end Superlinear.CompressionBridge
