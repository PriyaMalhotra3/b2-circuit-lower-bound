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
# Packing Scores: Layout Halving and the Six-Site Supply Energy (`compression.md §5`)

* `survScore_choose_le_half`: every six-site supply edge is internal in at least one of the two
  layouts (`S₁ = {AC, AM, CM, DN}` in layout 1, `S₂ = {BC, BN, CN, DM}` in layout 2), so the
  chosen layout keeps at most half of the total supply score `∑_γ ∑_e b_e^2 / q_e`.
* `supplyEnergy_le_Lc`: by `(16)` (`H' = 63/32`, demand masses `(1/3, 1)`), the equal bundle
  split (`Q r = K/4`, `r = 1/3`), and the `CD` partition, the total supply score obeys
  `(P d) ∑_γ ∑_e b_e^2 / q_e ≤ (63/32) (Lc + (P d) |bundles| 3Q/4) + (P d) |pieces| C₀`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

/-! ### Thin endpoints `C` and the hosts of the six sites -/

private lemma tag_add_self {n : ℕ} (t : Fin n → ZMod 2) : t + t = 0 := by
  have hz : ∀ z : ZMod 2, z + z = 0 := by decide
  exact funext fun i => hz (t i)

/-- The bundle assigned to a position `C(U)` of bundle `β` is `β`. -/
lemma thinBundle_cPos_eq (β : P.Bundle) (U : Fin (P.m + 2) → ZMod 2) :
    P.thinBundle (P.cPos β U) = β := by
  unfold thinBundle
  change (β.1, P.slotEquiv (P.laneEquiv (P.cLane β U)).2.1,
    (P.laneEquiv (P.cLane β U)).2.2.1 + P.phi β.1, (P.laneEquiv (P.cLane β U)).2.2.2) = β
  rw [P.laneEquiv_cLane]
  simp only [Equiv.apply_symm_apply, add_assoc, tag_add_self, add_zero]

/-- `U`-coordinate of the thin endpoint `C` of a `CD` demand. -/
def cdUIdx {β : P.Bundle} : P.CDIdx β → (Fin (P.m + 2) → ZMod 2)
  | Sum.inl p => p.1.1
  | Sum.inr p => p.2.1

lemma cdUIdx_thin {β : P.Bundle} (i : P.CDIdx β) : dot (P.col β.1) (P.cdUIdx i) = 0 := by
  rcases i with p | p
  · exact p.1.2
  · exact p.2.2.1

/-- After orienting a `CD` wire from its thin endpoint, its source is `C(U)`. -/
lemma orientedSrc_cd (β : P.Bundle) (i : P.CDIdx β) :
    (if P.thick (G.arcSrc (P.cdArc β i)) then P.phase1Map (G.arcDst (P.cdArc β i))
      else P.phase1Map (G.arcSrc (P.cdArc β i))) =
      Sum.inr (Sum.inl (P.cPos β (P.cdUIdx i))) := by
  rcases i with p | p
  · have hn := P.not_thick_cPos β p.1.1 p.1.2
    rw [P.cdArc_inl_src, if_neg hn]
    unfold phase1Map
    rw [if_neg hn]
    rfl
  · rw [if_pos (P.thick_cdArc_inr β p), P.cdArc_inr_dst]
    unfold phase1Map
    rw [if_neg (P.not_thick_cPos β p.2.1 p.2.2.1)]
    rfl

lemma orientedDst_cd (β : P.Bundle) (i : P.CDIdx β) :
    (if P.thick (G.arcSrc (P.cdArc β i)) then P.phase1Map (G.arcSrc (P.cdArc β i))
      else P.phase1Map (G.arcDst (P.cdArc β i))) ∈ Set.range P.phase1Map := by
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The `C` site of piece `γ` is the thin position `C(U)` of its `CD` demand. -/
lemma packSite_two_eq (S : LaneState G) (γ : P.Piece) :
    P.packSite S γ 2 = Sum.inr (Sum.inl (P.cPos γ.1 (P.cdUIdx (P.pieceCD γ.1 γ.2)))) :=
  P.orientedSrc_cd γ.1 (P.pieceCD γ.1 γ.2)

/-- The `D` site of piece `γ` is an (unfresh) phase-1 position. -/
lemma packSite_three_mem (S : LaneState G) (γ : P.Piece) :
    P.packSite S γ 3 ∈ Set.range P.phase1Map :=
  P.orientedDst_cd γ.1 (P.pieceCD γ.1 γ.2)

lemma layoutHost_phase1Map (S : LaneState G) (ℓ : Bool) (w : G.Pos) :
    P.layoutHost S ℓ (P.phase1Map w) = P.baseHost ℓ (P.phase1Map w) := by
  unfold phase1Map
  split_ifs
  · rfl
  · rfl

lemma layoutHost_packSite_three (S : LaneState G) (ℓ : Bool) (γ : P.Piece) :
    P.layoutHost S ℓ (P.packSite S γ 3) = P.hostD S ℓ γ := by
  obtain ⟨w, hw⟩ := P.packSite_three_mem S γ
  unfold hostD
  rw [← hw]
  exact P.layoutHost_phase1Map S ℓ w

lemma baseHost_C_false (γ : P.Piece) :
    P.baseHost false (Sum.inr (Sum.inl (P.cPos γ.1 (P.cdUIdx (P.pieceCD γ.1 γ.2))))) =
      P.bundleA γ.1 := by
  change (if P.thick (P.cPos γ.1 (P.cdUIdx (P.pieceCD γ.1 γ.2))) then _ else
    if false = true then _ else _) = _
  rw [if_neg (P.not_thick_cPos _ _ (P.cdUIdx_thin _)), if_neg Bool.false_ne_true,
    P.thinBundle_cPos_eq]

lemma baseHost_C_true (γ : P.Piece) :
    P.baseHost true (Sum.inr (Sum.inl (P.cPos γ.1 (P.cdUIdx (P.pieceCD γ.1 γ.2))))) =
      P.bundleB γ.1 := by
  change (if P.thick (P.cPos γ.1 (P.cdUIdx (P.pieceCD γ.1 γ.2))) then _ else
    if true = true then _ else _) = _
  rw [if_neg (P.not_thick_cPos _ _ (P.cdUIdx_thin _)), if_pos rfl, P.thinBundle_cPos_eq]

/-- Layout in which six-site supply edge `e` is internal: `S₁ = {AC, AM, CM, DN}` in layout 1
(`false`), `S₂ = {BC, BN, CN, DM}` in layout 2 (`true`) (`compression.md §5`). -/
def intLayout : Fin 8 → Bool := ![false, true, false, true, false, true, true, false]

/-- Every six-site supply edge is internal (both endpoints at one host) in layout
`intLayout e`. -/
lemma internal_intLayout (S : LaneState G) (γ : P.Piece) (e : Fin 8) :
    P.layoutHost S (intLayout e) (P.packSite S γ (six_site_net.supSrc e)) =
      P.layoutHost S (intLayout e) (P.packSite S γ (six_site_net.supDst e)) := by
  have hC := P.packSite_two_eq S γ
  have hD := P.layoutHost_packSite_three S
  fin_cases e
  · change P.bundleA γ.1 = P.layoutHost S false (P.packSite S γ 2)
    rw [hC]
    exact (P.baseHost_C_false γ).symm
  · change P.bundleB γ.1 = P.layoutHost S true (P.packSite S γ 2)
    rw [hC]
    exact (P.baseHost_C_true γ).symm
  · rfl
  · rfl
  · change P.layoutHost S false (P.packSite S γ 2) = P.bundleA γ.1
    rw [hC]
    exact P.baseHost_C_false γ
  · change P.layoutHost S true (P.packSite S γ 2) = P.bundleB γ.1
    rw [hC]
    exact P.baseHost_C_true γ
  · change P.layoutHost S true (P.packSite S γ 3) = P.hostD S true γ
    exact hD true γ
  · change P.layoutHost S false (P.packSite S γ 3) = P.hostD S false γ
    exact hD false γ

/-! ### Layout halving -/

variable {C₀ : ℝ}
  (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)

/-- Every phase-3b arc (bundle piece or `CD` wire) is a demand of the six-site placement. -/
lemma isEmpty_nonDem (S : LaneState G) : IsEmpty (P.packPlacement R_fn S).NonDem := by
  refine ⟨fun ⟨e, he⟩ => he ?_⟩
  rcases e with γ | e
  · exact ⟨⟨γ, (0 : Fin 2)⟩, rfl⟩
  · obtain ⟨β, i, hi⟩ := P.cdArc_surj e.2
    refine ⟨⟨(β, (P.pieceCD β).symm i), (1 : Fin 2)⟩, ?_⟩
    change (Sum.inr (P.cdSub S (β, (P.pieceCD β).symm i)) : P.Phase3Arc S) = Sum.inr e
    refine congrArg Sum.inr (Subtype.ext (Subtype.ext ?_))
    change P.cdArc β (P.pieceCD β ((P.pieceCD β).symm i)) = e.1.1
    rw [Equiv.apply_symm_apply]
    exact hi

/-- Sums over the arcs of phase 3 are sums over the six-site supply edges of all pieces. -/
lemma sum_phase3_arc (S : LaneState G) (ι : P.PackIdx R_fn S)
    (f : (P.phase3 R_fn S ι).Arc → ℝ) :
    ∑ a, f a = ∑ x : (Σ _ : P.Piece, six_site_net.E), f (Sum.inr x) := by
  have := P.isEmpty_nonDem R_fn S
  refine (Fintype.sum_sum_type (α₁ := (P.packPlacement R_fn S).NonDem)
    (α₂ := Σ _ : P.Piece, six_site_net.E) f).trans ?_
  rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  rfl

/-- Total six-site supply score `∑_γ ∑_e b_e^2 / q_e` of an outer-tuple history. -/
noncomputable def supplyEnergy (S : LaneState G) (ι : P.PackIdx R_fn S) : ℝ :=
  ∑ γ : P.Piece,
    Compression.weightedNormSq six_site_net.q (fun e => ((ι γ).1.1 + (ι γ).1.2 e : ℝ))

private lemma ite_add_ite_le {p q : Prop} [Decidable p] [Decidable q] (h : p ∨ q) {V : ℝ}
    (hV : 0 ≤ V) : (if p then 0 else V) + (if q then 0 else V) ≤ V := by
  rcases h with h | h
  · rw [if_pos h]
    split_ifs <;> linarith
  · rw [if_pos h]
    split_ifs <;> linarith

lemma survScore_add_le (S : LaneState G) (ι : P.PackIdx R_fn S) :
    P.survScore R_fn S ι false + P.survScore R_fn S ι true ≤ P.supplyEnergy R_fn S ι := by
  unfold survScore supplyEnergy
  rw [P.sum_phase3_arc R_fn S ι, P.sum_phase3_arc R_fn S ι, ← Finset.sum_add_distrib,
    Fintype.sum_sigma]
  refine Finset.sum_le_sum fun γ _ => ?_
  unfold Compression.weightedNormSq
  refine Finset.sum_le_sum fun e _ => ?_
  have hq : 0 < six_site_net.q e := six_site_net.hq e
  have hV : ((((ι γ).1.1 + (ι γ).1.2 e : ℕ) : ℝ)) ^ 2 * (1 / six_site_net.q e) =
      ((ι γ).1.1 + (ι γ).1.2 e : ℝ) ^ 2 / six_site_net.q e := by
    push_cast
    ring
  have hdisj : P.layoutHost S false (P.packSite S γ (six_site_net.supSrc e)) =
        P.layoutHost S false (P.packSite S γ (six_site_net.supDst e)) ∨
      P.layoutHost S true (P.packSite S γ (six_site_net.supSrc e)) =
        P.layoutHost S true (P.packSite S γ (six_site_net.supDst e)) := by
    have h := P.internal_intLayout S γ e
    cases hl : intLayout e
    · rw [hl] at h
      exact Or.inl h
    · rw [hl] at h
      exact Or.inr h
  rw [← hV]
  exact ite_add_ite_le hdisj (mul_nonneg (sq_nonneg _) (le_of_lt (one_div_pos.mpr hq)))

/-- The chosen layout keeps at most half of the total supply score (`compression.md §5`). -/
theorem survScore_choose_le_half (S : LaneState G) (ι : P.PackIdx R_fn S) :
    P.survScore R_fn S ι (P.chooseLayout R_fn S ι) ≤ P.supplyEnergy R_fn S ι / 2 := by
  have h1 := P.survScore_choose_le R_fn S ι false
  have h2 := P.survScore_choose_le R_fn S ι true
  have h3 := P.survScore_add_le R_fn S ι
  linarith

/-! ### Demand widths of the six-site substitutions -/

/-- `(16)` per piece with demand masses `(1/3, 1)` and `H' = 63/32`. -/
lemma supplyEnergy_le (S : LaneState G) (ι : P.PackIdx R_fn S) :
    P.supplyEnergy R_fn S ι ≤ ∑ γ : P.Piece,
      ((63 / 32) * (3 * (P.pieceDem S γ 0 : ℝ) ^ 2 + (P.pieceDem S γ 1 : ℝ) ^ 2) + C₀) := by
  unfold supplyEnergy
  refine Finset.sum_le_sum fun γ _ => ?_
  have h := (P.pieceReal R_fn S γ).energy_bound (ι γ).1 (ι γ).2
  have hp : ∑ i : six_site_net.I, (P.pieceDem S γ i : ℝ) ^ 2 / six_site_net.p i =
      3 * (P.pieceDem S γ 0 : ℝ) ^ 2 + (P.pieceDem S γ 1 : ℝ) ^ 2 := by
    change ∑ i : Fin 2, (P.pieceDem S γ i : ℝ) ^ 2 / (![1 / 3, 1] : Fin 2 → ℝ) i = _
    rw [Fin.sum_univ_two]
    change (P.pieceDem S γ 0 : ℝ) ^ 2 / (1 / 3) + (P.pieceDem S γ 1 : ℝ) ^ 2 / 1 = _
    ring
  rw [hp] at h
  exact h

/-- Each bundle-group fiber over a non-bundle coarse arc is that single arc. -/
lemma sum_fiber_inr {M : Type} [AddCommMonoid M] (S : LaneState G)
    (e : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1}) (h : (P.phase1 S).Arc → M) :
    ∑ e' : {e' : (P.phase1 S).Arc // P.bundleGroup S e' = Sum.inr e}, h e'.1 = h e.1 := by
  have hmem : P.bundleGroup S e.1 = Sum.inr e := by
    unfold bundleGroup
    rw [dif_neg e.2]
  have huniq : ∀ x : {e' : (P.phase1 S).Arc // P.bundleGroup S e' = Sum.inr e},
      x = ⟨e.1, hmem⟩ := by
    intro x
    apply Subtype.ext
    have hx2 := x.2
    unfold bundleGroup at hx2
    split_ifs at hx2 with hTT
    have h3 : (⟨x.1, hTT⟩ : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1}) = e :=
      Sum.inr_injective hx2
    have h4 : x.1 = e.1 := congrArg (fun y : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1} =>
      y.1) h3
    exact h4
  exact Fintype.sum_eq_single (f := fun e' : {e' : (P.phase1 S).Arc //
    P.bundleGroup S e' = Sum.inr e} => h e'.1) ⟨e.1, hmem⟩ fun x hx => absurd (huniq x) hx

lemma phase2_b_inr (S : LaneState G) (e : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1}) :
    (P.phase2 S).b (Sum.inr e) = S.b e.1.1 :=
  P.sum_fiber_inr S e (fun e' => S.b e'.1)

/-- The `CD` demand width of piece `γ` is the width of its old wire. -/
lemma pieceDem_one (S : LaneState G) (γ : P.Piece) :
    P.pieceDem S γ 1 = S.b (P.cdArc γ.1 (P.pieceCD γ.1 γ.2)) :=
  P.phase2_b_inr S (P.cdSub S γ)

/-- The `AB` demand width of piece `(β, q)` is the `q`-th nearly equal part of bundle `β`. -/
lemma pieceDem_zero (S : LaneState G) (γ : P.Piece) :
    P.pieceDem S γ 0 = Compression.nearlyEqualSplit ((P.phase2 S).b (Sum.inl γ.1))
      (lanePackQ (2 ^ P.m)) γ.2 :=
  rfl

lemma cdSub_injective (S : LaneState G) : Function.Injective (P.cdSub S) := fun γ γ' h =>
  (P.packArcOf_inj_aux S γ γ' 1 1 (congrArg (fun e => (Sum.inr e : P.Phase3Arc S)) h)).1

lemma cdSub_surjective (S : LaneState G) : Function.Surjective (P.cdSub S) := by
  intro e
  obtain ⟨β, i, hi⟩ := P.cdArc_surj e.2
  refine ⟨(β, (P.pieceCD β).symm i), Subtype.ext (Subtype.ext ?_)⟩
  change P.cdArc β (P.pieceCD β ((P.pieceCD β).symm i)) = e.1.1
  rw [Equiv.apply_symm_apply]
  exact hi

/-- Pieces ↔ non-thick-to-thick wires (their `CD` demands). -/
noncomputable def cdSubEquiv (S : LaneState G) :
    P.Piece ≃ {e : (P.phase1 S).Arc // ¬ P.thickThick e.1} :=
  Equiv.ofBijective (P.cdSub S) ⟨P.cdSub_injective S, P.cdSub_surjective S⟩

/-! ### Bundles carry at most `K/4 = d^2` thick-to-thick wires -/

lemma mem_fiber_inl (S : LaneState G) (β : P.Bundle) (e : (P.phase1 S).Arc)
    (h : P.bundleGroup S e = Sum.inl β) : P.thickThick e.1 ∧ P.arcBundle e.1 = β := by
  unfold bundleGroup at h
  split_ifs at h with hTT
  exact ⟨hTT, Sum.inl_injective h⟩

/-- `U`-vectors with thick source and thick target on the base arc of bundle `β`. -/
def ttU (β : P.Bundle) : Finset (Fin (P.m + 2) → ZMod 2) :=
  Finset.univ.filter (fun u => dot (P.col β.1) u = 1 ∧
    dot (P.col (G.dst (β.1, β.2.1))) (u + (P.displParts (β.1, β.2.1)).1) = 1)

lemma card_ttU (β : P.Bundle) : (P.ttU β).card = 2 ^ P.m := by
  have h := lane_type_pair_count (P.col β.1) (P.col (G.dst (β.1, β.2.1)))
    (P.displParts (β.1, β.2.1)).1 (P.col_ne _) (P.col_ne _) (P.col_adj (β.1, β.2.1)).symm 1 1
  rw [Nat.add_sub_cancel] at h
  exact h

lemma fiber_inl_mem (S : LaneState G) (β : P.Bundle)
    (e : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β}) :
    (P.laneEquiv e.1.1.2).1 ∈ P.ttU β := by
  obtain ⟨⟨hs, hd⟩, hb⟩ := P.mem_fiber_inl S β e.1 e.2
  have hbase : e.1.1.1 = (β.1, β.2.1) :=
    congrArg (fun b : P.Bundle => (b.1, b.2.1)) hb
  rw [ttU, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · change dot (P.col e.1.1.1.1) (P.laneEquiv e.1.1.2).1 = 1 at hs
    rw [show e.1.1.1.1 = β.1 from congrArg Prod.fst hbase] at hs
    exact hs
  · change dot (P.col (G.dst e.1.1.1)) (P.laneEquiv (e.1.1.2 + G.displ e.1.1.1)).1 = 1 at hd
    rw [P.laneEquiv_add, Prod.fst_add, hbase] at hd
    exact hd

lemma card_fiber_inl_le (S : LaneState G) (β : P.Bundle) :
    Fintype.card {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β} ≤ G.d * G.d := by
  let φ : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β} →
      P.ttU β × (Fin P.m → ZMod 2) :=
    fun e => (⟨(P.laneEquiv e.1.1.2).1, P.fiber_inl_mem S β e⟩, (P.laneEquiv e.1.1.2).2.1)
  have hφ : Function.Injective φ := by
    intro e e' h
    have h1 : (P.laneEquiv e.1.1.2).1 = (P.laneEquiv e'.1.1.2).1 :=
      congrArg (fun x => x.1.1) h
    have h2 : (P.laneEquiv e.1.1.2).2.1 = (P.laneEquiv e'.1.1.2).2.1 :=
      congrArg (fun x => x.2) h
    obtain ⟨_, hb⟩ := P.mem_fiber_inl S β e.1 e.2
    obtain ⟨_, hb'⟩ := P.mem_fiber_inl S β e'.1 e'.2
    have hb2 := hb.trans hb'.symm
    unfold arcBundle at hb2
    simp only [Prod.mk.injEq] at hb2
    obtain ⟨hx, hh, hj, hg⟩ := hb2
    have hl : P.laneEquiv e.1.1.2 = P.laneEquiv e'.1.1.2 :=
      Prod.ext h1 (Prod.ext h2 (Prod.ext hj hg))
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Prod.ext hx hh) (P.laneEquiv.injective hl)
  have hc := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_prod, Fintype.card_coe, P.card_ttU] at hc
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hc
  rw [P.hd]
  exact hc

/-- Cauchy over the at most `d^2` thick-to-thick wires of a bundle: `3 W_β^2 / Q ≤ ∑ b_f^2`
(`Q r = K/4`, `compression.md §5`). -/
lemma bundle_sq_le (S : LaneState G) (β : P.Bundle) :
    3 * ((P.phase2 S).b (Sum.inl β) : ℝ) ^ 2 / (lanePackQ (2 ^ P.m) : ℝ) ≤
      ∑ e : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β}, (S.b e.1.1 : ℝ) ^ 2 := by
  have hW : ((P.phase2 S).b (Sum.inl β) : ℝ) =
      ∑ e : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β}, (S.b e.1.1 : ℝ) := by
    change ((∑ e : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β}, S.b e.1.1 : ℕ) :
      ℝ) = _
    push_cast
    rfl
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β} => (1 : ℝ))
    (fun e => (S.b e.1.1 : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    at hCS
  have hcard : (Fintype.card {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β} : ℝ) ≤
      (G.d : ℝ) * G.d := by
    exact_mod_cast P.card_fiber_inl_le S β
  have hQ : (lanePackQ (2 ^ P.m) : ℝ) = 3 * ((G.d : ℝ) * G.d) := by
    rw [lanePackQ_eq, ← P.hd]
    push_cast
    ring
  have hd0 : (0 : ℝ) < (G.d : ℝ) * G.d := by
    have : 0 < G.d := by
      rw [P.hd]
      positivity
    positivity
  have hs0 : (0 : ℝ) ≤
      ∑ e : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β}, (S.b e.1.1 : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW2 := hCS.trans (mul_le_mul_of_nonneg_right hcard hs0)
  rw [hW, hQ, div_le_iff₀ (by positivity)]
  nlinarith

private lemma sum_subtype_le_univ {α : Type} [Fintype α] {p : α → Prop}
    {_ : Fintype (Subtype p)} (h : α → ℝ) (hh : ∀ a, 0 ≤ h a) :
    ∑ x : Subtype p, h x.1 ≤ ∑ a, h a := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := h)
    (Finset.subset_univ (Finset.univ.map (Function.Embedding.subtype p))) fun a _ _ => hh a
  rw [Finset.sum_map] at this
  exact this

/-- Total demand energy of the six-site substitutions (`compression.md §5`):
`∑_γ (3 a_AB^2 + a_CD^2) ≤ ∑_f b_f^2 + |bundles| · 3Q/4`. -/
theorem demand_energy_le (S : LaneState G) :
    ∑ γ : P.Piece, (3 * (P.pieceDem S γ 0 : ℝ) ^ 2 + (P.pieceDem S γ 1 : ℝ) ^ 2) ≤
      ∑ f : G.Arc, (S.b f : ℝ) ^ 2 +
        (Fintype.card P.Bundle : ℝ) * (3 * (lanePackQ (2 ^ P.m) : ℝ) / 4) := by
  rw [Finset.sum_add_distrib]
  have hA : ∑ γ : P.Piece, 3 * (P.pieceDem S γ 0 : ℝ) ^ 2 ≤
      ∑ β : P.Bundle,
        (∑ e : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β}, (S.b e.1.1 : ℝ) ^ 2 +
          3 * (lanePackQ (2 ^ P.m) : ℝ) / 4) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun β _ => ?_
    have hsplit :=
      (nearly_equal_split_energy ((P.phase2 S).b (Sum.inl β)) _ P.lanePackQ_pos).2
    have hb := P.bundle_sq_le S β
    rw [← Finset.mul_sum]
    change 3 * ∑ q : Fin (lanePackQ (2 ^ P.m)), ((Compression.nearlyEqualSplit
      ((P.phase2 S).b (Sum.inl β)) (lanePackQ (2 ^ P.m)) q : ℕ) : ℝ) ^ 2 ≤ _
    have h3 := mul_le_mul_of_nonneg_left hsplit (by norm_num : (0 : ℝ) ≤ 3)
    have he : 3 * (((P.phase2 S).b (Sum.inl β) : ℝ) ^ 2 / (lanePackQ (2 ^ P.m) : ℝ) +
        (lanePackQ (2 ^ P.m) : ℝ) / 4) =
        3 * ((P.phase2 S).b (Sum.inl β) : ℝ) ^ 2 / (lanePackQ (2 ^ P.m) : ℝ) +
          3 * (lanePackQ (2 ^ P.m) : ℝ) / 4 := by
      ring
    linarith
  have hB : ∑ γ : P.Piece, (P.pieceDem S γ 1 : ℝ) ^ 2 =
      ∑ e : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1}, (S.b e.1.1 : ℝ) ^ 2 := by
    rw [← Equiv.sum_comp (P.cdSubEquiv S)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [P.pieceDem_one]
    rfl
  have hC : ∑ β : P.Bundle,
        ∑ e : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β}, (S.b e.1.1 : ℝ) ^ 2 +
      ∑ e : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1}, (S.b e.1.1 : ℝ) ^ 2 =
      ∑ e : (P.phase1 S).Arc, (S.b e.1 : ℝ) ^ 2 := by
    have h1 := Fintype.sum_fiberwise (P.bundleGroup S)
      (fun e : (P.phase1 S).Arc => (S.b e.1 : ℝ) ^ 2)
    rw [Fintype.sum_sum_type] at h1
    refine Eq.trans ?_ h1
    congr 1
    exact Finset.sum_congr rfl fun e _ =>
      (P.sum_fiber_inr S e (fun e' => (S.b e'.1 : ℝ) ^ 2)).symm
  have hD : ∑ e : (P.phase1 S).Arc, (S.b e.1 : ℝ) ^ 2 ≤ ∑ f : G.Arc, (S.b f : ℝ) ^ 2 :=
    sum_subtype_le_univ (fun f : G.Arc => (S.b f : ℝ) ^ 2) (fun _ => sq_nonneg _)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hA
  linarith

/-- `compression.md §5`: `(P d) ∑_γ ∑_e b_e^2 / q_e ≤ (63/32) (Lc + O(P^2)) + O(P^2)`. -/
theorem supplyEnergy_le_Lc (S : LaneState G) (ι : P.PackIdx R_fn S) :
    ((G.numPos * G.d : ℕ) : ℝ) * P.supplyEnergy R_fn S ι ≤
      (63 / 32) * (S.Lc + ((G.numPos * G.d : ℕ) : ℝ) * (Fintype.card P.Bundle : ℝ) *
        (3 * (lanePackQ (2 ^ P.m) : ℝ) / 4)) +
      ((G.numPos * G.d : ℕ) : ℝ) * (Fintype.card P.Piece : ℝ) * C₀ := by
  have hN : (0 : ℝ) ≤ ((G.numPos * G.d : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 := P.supplyEnergy_le R_fn S ι
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h1
  have h2 := P.demand_energy_le S
  have hLc : S.Lc = (∑ f : G.Arc, (S.b f : ℝ) ^ 2) * ((G.numPos * G.d : ℕ) : ℝ) := by
    unfold LaneState.Lc
    rw [Finset.sum_mul]
  have h3 : P.supplyEnergy R_fn S ι ≤ 63 / 32 * (∑ f : G.Arc, (S.b f : ℝ) ^ 2 +
      (Fintype.card P.Bundle : ℝ) * (3 * (lanePackQ (2 ^ P.m) : ℝ) / 4)) +
      (Fintype.card P.Piece : ℝ) * C₀ := by
    have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 63 / 32)
    linarith
  rw [hLc]
  exact (mul_le_mul_of_nonneg_left h3 hN).trans_eq (by ring)

/-- `compression.md §5`: the chosen layout keeps supply score
`(P d) · survScore ≤ (63/64) (Lc + O(P^2)) + O(P^2)`. -/
theorem survScore_choose_le_Lc (S : LaneState G) (ι : P.PackIdx R_fn S) :
    ((G.numPos * G.d : ℕ) : ℝ) * P.survScore R_fn S ι (P.chooseLayout R_fn S ι) ≤
      (63 / 64) * (S.Lc + ((G.numPos * G.d : ℕ) : ℝ) * (Fintype.card P.Bundle : ℝ) *
        (3 * (lanePackQ (2 ^ P.m) : ℝ) / 4)) +
      ((G.numPos * G.d : ℕ) : ℝ) * (Fintype.card P.Piece : ℝ) * C₀ / 2 := by
  have hN : (0 : ℝ) ≤ ((G.numPos * G.d : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left (P.survScore_choose_le_half R_fn S ι) hN
  have h2 := P.supplyEnergy_le_Lc R_fn S ι
  have he : ((G.numPos * G.d : ℕ) : ℝ) * (P.supplyEnergy R_fn S ι / 2) =
      ((G.numPos * G.d : ℕ) : ℝ) * P.supplyEnergy R_fn S ι / 2 := by
    ring
  linarith

end LanePackSetup

end Superlinear.CompressionBridge
