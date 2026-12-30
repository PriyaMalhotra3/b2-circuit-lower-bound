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
public import Superlinear.CompressionBridge.LaneCombinatorics

/-!
# Lane Packing Step (`compression.md §§4–5`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Phase 0: packing setup, lane coordinate split, thick/thin positions -/

section LanePackSetupSection

/-- `splitFinAdd` / `joinFinAdd` as an equivalence of bit vectors. -/
def laneAppendEquiv (m n : ℕ) :
    (Fin (m + n) → ZMod 2) ≃ (Fin m → ZMod 2) × (Fin n → ZMod 2) where
  toFun := splitFinAdd
  invFun p := joinFinAdd p.1 p.2
  left_inv := joinFinAdd_split
  right_inv p := splitFinAdd_join p.1 p.2

/-- Packing data (`compression.md §4`) for a lane base graph of degree `d = 2^m`: lane
coordinates `(U, h, j, g)` with `U ∈ F₂^k` (`k = m + 2`), slot label `h ∈ F₂^m`, tag
`j ∈ LaneTag d`, remaining lane `g ∈ F₂^{L'}`; nonzero base colors distinct along every base
arc; tag offsets `φ`. -/
structure LanePackSetup (G : LaneBaseGraph) where
  m : ℕ
  hd : G.d = 2 ^ m
  L' : ℕ
  hL : G.L = ((m + 2) + m + Nat.log 2 (lanePackJ (2 ^ m))) + L'
  col : G.X → (Fin (m + 2) → ZMod 2)
  col_ne : ∀ x, col x ≠ 0
  col_adj : ∀ a : G.BaseArc, col (G.dst a) ≠ col a.1
  phi : G.X → LaneTag (2 ^ m)

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

/-- Lane coordinates `(U, h, j, g)` of a position lane vector. -/
def laneEquiv : G.Lane ≃
    (Fin (P.m + 2) → ZMod 2) × (Fin P.m → ZMod 2) × LaneTag (2 ^ P.m) × (Fin P.L' → ZMod 2) :=
  (Equiv.arrowCongr (finCongr P.hL) (Equiv.refl (ZMod 2))).trans
    ((laneAppendEquiv _ _).trans
      ((Equiv.prodCongr ((laneAppendEquiv _ _).trans
          (Equiv.prodCongr (laneAppendEquiv _ _) (Equiv.refl _))) (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans (Equiv.prodAssoc _ _ _))))

/-- `F₂` dot product. -/
def dot {k : ℕ} (a u : Fin k → ZMod 2) : ZMod 2 := ∑ i : Fin k, a i * u i

/-- Thick positions: `a_{c(x)} · U = 1` (`compression.md §4`). -/
def thick (w : G.Pos) : Prop := dot (P.col w.1) (P.laneEquiv w.2).1 = 1

instance (w : G.Pos) : Decidable (P.thick w) := by
  unfold thick
  infer_instance

/-- New packed base `X × LaneTag d`. -/
abbrev NewBase : Type := G.X × LaneTag (2 ^ P.m)

/-- New positions `(x, j, g)` with remaining lane `g ∈ F₂^{L'}`. -/
abbrev NewPos : Type := P.NewBase × (Fin P.L' → ZMod 2)

/-- Host of a thick position: `(x, U, h, j, g) ↦ ((x, j), g)`. -/
def thickHost (w : G.Pos) : P.NewPos :=
  ((w.1, (P.laneEquiv w.2).2.2.1), (P.laneEquiv w.2).2.2.2)

/-- Phase-1 grouping: thick positions go to their packed host, thin positions stay. -/
def phase1Host (w : G.Pos) : P.NewPos ⊕ G.Pos :=
  if P.thick w then Sum.inl (P.thickHost w) else Sum.inr w

/-- Number of new positions `P' = |X| * J * 2^{L'}`. -/
lemma card_newPos :
    Fintype.card P.NewPos = Fintype.card G.X * lanePackJ (2 ^ P.m) * 2 ^ P.L' := by
  simp only [NewPos, NewBase, Fintype.card_prod]
  rw [laneTag_card]
  simp

/-- `P = K * P'` with `K = 2^k * d = 4 d^2` (`compression.md §4`). -/
lemma numPos_eq : G.numPos = lanePackBigK (2 ^ P.m) * Fintype.card P.NewPos := by
  rw [card_newPos, LaneBaseGraph.numPos, P.hL, lanePackBigK, lanePackK_eq]
  obtain ⟨j, hj⟩ := lanePackJ_isPow (2 ^ P.m)
  have hlog : Nat.log 2 (lanePackJ (2 ^ P.m)) = j := by
    rw [hj, Nat.log_pow (by norm_num)]
  rw [hlog, hj, pow_add, pow_add, pow_add]
  ring

end LanePackSetup

end LanePackSetupSection

/-! ### Phase 1 combinatorics: `F₂` counts, lane additivity, bundles -/

section LanePackBundles

/-- Exactly half of `F₂^k` has `a · U = 1` for nonzero `a`. -/
theorem f2_dot_one_card {k : ℕ} (a : Fin k → ZMod 2) (ha : a ≠ 0) :
    2 * (Finset.univ.filter fun U : Fin k → ZMod 2 => LanePackSetup.dot a U = 1).card =
      2 ^ k := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  have hai : a i = 1 := by
    have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact this _ hi
  let flip : (Fin k → ZMod 2) → (Fin k → ZMod 2) := fun U => U + Pi.single i (1 : ZMod 2)
  have hflip : ∀ U, flip (flip U) = U := by
    intro U
    funext l
    simp only [flip, Pi.add_apply]
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    rw [add_assoc, h2, add_zero]
  have hdot : ∀ U, LanePackSetup.dot a (flip U) = LanePackSetup.dot a U + 1 := by
    intro U
    simp only [LanePackSetup.dot, flip, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [hai]
    · intro l _ hl
      simp [hl]
    · simp
  let S1 := Finset.univ.filter fun U : Fin k → ZMod 2 => LanePackSetup.dot a U = 1
  let S0 := Finset.univ.filter fun U : Fin k → ZMod 2 => LanePackSetup.dot a U = 0
  have hcard01 : S0.card = S1.card := by
    refine Finset.card_bij (fun U _ => flip U) (fun U hU => ?_) (fun U₁ _ U₂ _ h => ?_)
      (fun V hV => ⟨flip V, ?_, hflip V⟩)
    · simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
      rw [hdot, hU, zero_add]
    · rw [← hflip U₁, ← hflip U₂, h]
    · simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hV ⊢
      rw [hdot, hV]
      decide
  have hsplit : S0.card + S1.card = 2 ^ k := by
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_filter]
      intro U _ h0 h1
      rw [h0] at h1
      exact absurd h1 (by decide)
    rw [← Finset.card_union_of_disjoint hdisj]
    have hall : S0 ∪ S1 = Finset.univ := by
      ext U
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact this _
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  change 2 * S1.card = 2 ^ k
  omega

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

lemma laneEquiv_add (g g' : G.Lane) :
    P.laneEquiv (g + g') = P.laneEquiv g + P.laneEquiv g' := by
  rfl

/-- Slot labels `F₂^m ≃ Fin d`. -/
noncomputable def slotEquiv : (Fin P.m → ZMod 2) ≃ Fin G.d :=
  (finFunctionFinEquiv (m := 2) (n := P.m)).trans (finCongr (by rw [P.hd]))

/-- Bundles: source vertex, outgoing slot, source tag, remaining lane (`compression.md §4`). -/
abbrev Bundle : Type := G.X × Fin G.d × LaneTag (2 ^ P.m) × (Fin P.L' → ZMod 2)

/-- Lane-coordinate displacement of a base arc. -/
def displParts (a : G.BaseArc) :
    (Fin (P.m + 2) → ZMod 2) × (Fin P.m → ZMod 2) × LaneTag (2 ^ P.m) × (Fin P.L' → ZMod 2) :=
  P.laneEquiv (G.displ a)

/-- Source host `A` of a bundle. -/
def bundleA (β : P.Bundle) : P.NewPos := ((β.1, β.2.2.1), β.2.2.2)

/-- Destination host `B` of a bundle. -/
def bundleB (β : P.Bundle) : P.NewPos :=
  ((G.dst (β.1, β.2.1), β.2.2.1 + (P.displParts (β.1, β.2.1)).2.2.1),
    β.2.2.2 + (P.displParts (β.1, β.2.1)).2.2.2)

/-- Bundle of an old arc leaving from a position, by its source tag and lane. -/
def arcBundle (f : G.Arc) : P.Bundle :=
  (f.1.1, f.1.2, (P.laneEquiv f.2).2.2.1, (P.laneEquiv f.2).2.2.2)

/-- Thick-to-thick old arcs are carried by bundles. -/
def thickThick (f : G.Arc) : Prop := P.thick (G.arcSrc f) ∧ P.thick (G.arcDst f)

instance decThickThick (f : G.Arc) : Decidable (P.thickThick f) := by
  unfold thickThick
  infer_instance

lemma thickHost_src (f : G.Arc) :
    P.thickHost (G.arcSrc f) = P.bundleA (P.arcBundle f) := by
  rfl

lemma thickHost_dst (f : G.Arc) :
    P.thickHost (G.arcDst f) = P.bundleB (P.arcBundle f) := by
  rfl

end LanePackSetup

end LanePackBundles

/-! ### Phases 1–2: packed hosts, thick-to-thick bundles, `Q` bundle pieces -/

section LanePackPhases

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

/-- Bundle pieces `(β, q)`, `q < Q` (`compression.md §4`). -/
abbrev Piece : Type := P.Bundle × Fin (lanePackQ (2 ^ P.m))

/-- Phase-1 positions: packed hosts, unpacked thin positions, fresh six-site `M/N` sites. -/
abbrev Phase1Pos : Type := P.NewPos ⊕ G.Pos ⊕ (P.Piece × Fin 2)

/-- Phase-1 grouping: thick positions go to their packed host; thin positions stay. -/
def phase1Map (w : G.Pos) : P.Phase1Pos :=
  if P.thick w then Sum.inl (P.thickHost w) else Sum.inr (Sum.inl w)

noncomputable instance decEqPhase1Pos : DecidableEq P.Phase1Pos := Classical.decEq _

/-- Phase 1: merge every thick position into its packed host (`(18)` grouping). -/
noncomputable def phase1 (S : LaneState G) : FGState := S.toFG.merge P.phase1Map

theorem closedValue_phase1 (S : LaneState G) : (P.phase1 S).closedValue = S.closedValue :=
  (S.toFG.closedValue_merge P.phase1Map).trans S.closedValue_toFG

instance decThickThickPhase1 (S : LaneState G) (e : (P.phase1 S).Arc) :
    Decidable (P.thickThick e.1) :=
  P.decThickThick e.1

/-- Coarse arcs after bundling: bundles and all non-thick-to-thick arcs. -/
abbrev Phase2Arc (S : LaneState G) : Type :=
  P.Bundle ⊕ {e : (P.phase1 S).Arc // ¬ P.thickThick e.1}

noncomputable instance decEqPhase2Arc (S : LaneState G) : DecidableEq (P.Phase2Arc S) :=
  Classical.decEq _

/-- Bundle grouping of phase-1 arcs. -/
noncomputable def bundleGroup (S : LaneState G) (e : (P.phase1 S).Arc) : P.Phase2Arc S :=
  if h : P.thickThick e.1 then Sum.inl (P.arcBundle e.1) else Sum.inr ⟨e, h⟩

/-- Source of a coarse arc. -/
noncomputable def phase2Src (S : LaneState G) : P.Phase2Arc S → P.Phase1Pos
  | Sum.inl β => Sum.inl (P.bundleA β)
  | Sum.inr e => (P.phase1 S).src e.1

/-- Destination of a coarse arc. -/
noncomputable def phase2Dst (S : LaneState G) : P.Phase2Arc S → P.Phase1Pos
  | Sum.inl β => Sum.inl (P.bundleB β)
  | Sum.inr e => (P.phase1 S).dst e.1

lemma phase2_src_compat (S : LaneState G) (e : (P.phase1 S).Arc) :
    (P.phase1 S).src e = P.phase2Src S (P.bundleGroup S e) := by
  unfold bundleGroup
  split_ifs with h
  · change P.phase1Map (G.arcSrc e.1) = Sum.inl (P.bundleA (P.arcBundle e.1))
    unfold phase1Map
    rw [if_pos h.1]
    rfl
  · rfl

lemma phase2_dst_compat (S : LaneState G) (e : (P.phase1 S).Arc) :
    (P.phase1 S).dst e = P.phase2Dst S (P.bundleGroup S e) := by
  unfold bundleGroup
  split_ifs with h
  · change P.phase1Map (G.arcDst e.1) = Sum.inl (P.bundleB (P.arcBundle e.1))
    unfold phase1Map
    rw [if_pos h.2]
    rfl
  · rfl

/-- Phase 2: concatenate the thick-to-thick wires of every bundle (`compression.md §4`). -/
noncomputable def phase2 (S : LaneState G) : FGState :=
  (P.phase1 S).coarsenConcat (P.bundleGroup S) (P.phase2Src S) (P.phase2Dst S)
    (P.phase2_src_compat S) (P.phase2_dst_compat S)

theorem closedValue_phase2 (S : LaneState G) : (P.phase2 S).closedValue = S.closedValue :=
  ((P.phase1 S).closedValue_coarsenConcat _ _ _ _ _).trans (P.closedValue_phase1 S)

/-- Fine arcs after splitting each bundle into `Q` pieces. -/
abbrev Phase3Arc (S : LaneState G) : Type :=
  P.Piece ⊕ {e : (P.phase1 S).Arc // ¬ P.thickThick e.1}

noncomputable instance decEqPhase3Arc (S : LaneState G) : DecidableEq (P.Phase3Arc S) :=
  Classical.decEq _

/-- Piece-to-bundle map. -/
noncomputable def pieceGroup (S : LaneState G) : P.Phase3Arc S → (P.phase2 S).Arc
  | Sum.inl pq => Sum.inl pq.1
  | Sum.inr e => Sum.inr e

/-- Widths of the pieces: nearly equal split of each bundle into `Q` parts. -/
noncomputable def pieceWidth (S : LaneState G) : P.Phase3Arc S → ℕ
  | Sum.inl pq => Compression.nearlyEqualSplit ((P.phase2 S).b (Sum.inl pq.1))
      (lanePackQ (2 ^ P.m)) pq.2
  | Sum.inr e => (P.phase2 S).b (Sum.inr e)

lemma lanePackQ_pos : 1 ≤ lanePackQ (2 ^ P.m) := by
  rw [lanePackQ_eq]
  have : 1 ≤ (2 ^ P.m) ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_two_pow)
  omega

/-- Phase 3a: split every bundle into `Q` nearly equal pieces (`compression.md §4`). -/
noncomputable def phase3a (S : LaneState G) : FGState :=
  (P.phase2 S).refineSplit (P.pieceGroup S) (P.pieceWidth S) (fun c => by
    rcases c with β | e
    · let eqv : Fin (lanePackQ (2 ^ P.m)) ≃
          {e : P.Phase3Arc S // P.pieceGroup S e = Sum.inl β} :=
        { toFun := fun q => ⟨Sum.inl (β, q), rfl⟩
          invFun := fun e => match e with
            | ⟨Sum.inl pq, _⟩ => pq.2
            | ⟨Sum.inr _, h⟩ => absurd h (by simp [pieceGroup])
          left_inv := fun q => rfl
          right_inv := fun e => by
            rcases e with ⟨⟨β', q⟩ | e', h⟩
            · have hb : β' = β := Sum.inl_injective h
              subst hb
              rfl
            · exact absurd h (by simp [pieceGroup]) }
      have : Fintype {e : P.Phase3Arc S // P.pieceGroup S e = Sum.inl β} := Fintype.ofFinite _
      have h1 := Fintype.sum_equiv eqv (fun q => Compression.nearlyEqualSplit
        ((P.phase2 S).b (Sum.inl β)) (lanePackQ (2 ^ P.m)) q)
        (fun e => P.pieceWidth S e.1) (fun _ => rfl)
      have h2 := (nearly_equal_split_energy ((P.phase2 S).b (Sum.inl β)) _ P.lanePackQ_pos).1
      convert h2.symm.trans h1 using 2
      exact congrArg (fun i => @Finset.univ _ i) (Subsingleton.elim _ _)
    · have hsub : Subsingleton {e' : P.Phase3Arc S // P.pieceGroup S e' = Sum.inr e} := by
        constructor
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        rcases a with pa | a <;> rcases b with pb | b
        · exact absurd ha (by simp [pieceGroup])
        · exact absurd ha (by simp [pieceGroup])
        · exact absurd hb (by simp [pieceGroup])
        · exact Subtype.ext (congrArg Sum.inr (Sum.inr_injective (ha.trans hb.symm)))
      have : Fintype {e' : P.Phase3Arc S // P.pieceGroup S e' = Sum.inr e} :=
        Fintype.ofFinite _
      have h1 := Fintype.sum_subsingleton (fun e' : {e' : P.Phase3Arc S //
        P.pieceGroup S e' = Sum.inr e} => P.pieceWidth S e'.1) ⟨Sum.inr e, rfl⟩
      convert h1.symm using 2
      · rfl
      · exact congrArg (fun i => @Finset.univ _ i) (Subsingleton.elim _ _))

theorem closedValue_phase3a (S : LaneState G) : (P.phase3a S).closedValue = S.closedValue :=
  ((P.phase2 S).closedValue_refineSplit _ _ _).trans (P.closedValue_phase2 S)

end LanePackSetup

end LanePackPhases

/-! ### Phase 3 combinatorics: `CD` demands of every bundle (`compression.md §4`) -/

section LanePackCD

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

/-- Thin `U`-vectors at base `x`: `a_{c(x)} · U = 0`. -/
abbrev ThinU (x : G.X) : Type := {U : Fin (P.m + 2) → ZMod 2 // dot (P.col x) U = 0}

/-- Incoming thick-to-thin `U`-vectors at base `x`, incoming slot `h'`. -/
abbrev InU (x : G.X) (h' : Fin G.d) : Type :=
  {U : Fin (P.m + 2) → ZMod 2 // dot (P.col x) U = 0 ∧
    dot (P.col (G.inBase x h').1) (U + (P.displParts (G.inBase x h')).1) = 1}

/-- `CD` demands of bundle `β`: outgoing wires of its thin positions and incoming wires from
thick sources (`K/2 + K/4 = Q` of them). -/
abbrev CDIdx (β : P.Bundle) : Type := (P.ThinU β.1 × Fin G.d) ⊕ (Σ h' : Fin G.d, P.InU β.1 h')

/-- Lane of the thin position `C(U)` assigned to bundle `β = (x, h₀, j₀, g)`:
`(U, h₀, j₀ + φ_x, g)`. -/
noncomputable def cLane (β : P.Bundle) (U : Fin (P.m + 2) → ZMod 2) : G.Lane :=
  P.laneEquiv.symm (U, P.slotEquiv.symm β.2.1, β.2.2.1 + P.phi β.1, β.2.2.2)

/-- Thin position `C(U)` assigned to bundle `β`. -/
noncomputable def cPos (β : P.Bundle) (U : Fin (P.m + 2) → ZMod 2) : G.Pos := (β.1, P.cLane β U)

/-- Old arc of a `CD` demand of bundle `β`. -/
noncomputable def cdArc (β : P.Bundle) : P.CDIdx β → G.Arc
  | Sum.inl p => G.outArc (P.cPos β p.1.1) p.2
  | Sum.inr p => G.inArc (P.cPos β p.2.1) p.1

lemma laneEquiv_cLane (β : P.Bundle) (U : Fin (P.m + 2) → ZMod 2) :
    P.laneEquiv (P.cLane β U) = (U, P.slotEquiv.symm β.2.1, β.2.2.1 + P.phi β.1, β.2.2.2) :=
  P.laneEquiv.apply_symm_apply _

lemma thick_cPos_iff (β : P.Bundle) (U : Fin (P.m + 2) → ZMod 2) :
    P.thick (P.cPos β U) ↔ dot (P.col β.1) U = 1 := by
  simp only [thick, cPos, laneEquiv_cLane]

lemma card_thinU (x : G.X) : 2 * Fintype.card (P.ThinU x) = 2 ^ (P.m + 2) := by
  classical
  have h1 := f2_dot_one_card (P.col x) (P.col_ne x)
  have hsplit : Fintype.card (P.ThinU x) +
      (Finset.univ.filter fun U : Fin (P.m + 2) → ZMod 2 => dot (P.col x) U = 1).card =
      2 ^ (P.m + 2) := by
    rw [Fintype.card_subtype]
    have hdisj : Disjoint (Finset.univ.filter fun U : Fin (P.m + 2) → ZMod 2 =>
        dot (P.col x) U = 0) (Finset.univ.filter fun U => dot (P.col x) U = 1) := by
      rw [Finset.disjoint_filter]
      intro U _ h0 h1
      rw [h0] at h1
      exact absurd h1 (by decide)
    rw [← Finset.card_union_of_disjoint hdisj]
    have hall : (Finset.univ.filter fun U : Fin (P.m + 2) → ZMod 2 => dot (P.col x) U = 0) ∪
        (Finset.univ.filter fun U => dot (P.col x) U = 1) = Finset.univ := by
      ext U
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact this _
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  omega

lemma card_inU (x : G.X) (h' : Fin G.d) : Fintype.card (P.InU x h') = 2 ^ P.m := by
  classical
  rw [Fintype.card_subtype]
  have hne : P.col x ≠ P.col (G.inBase x h').1 := by
    have := P.col_adj (G.inBase x h')
    rw [G.dst_inBase] at this
    exact this
  have h := lane_type_pair_count (P.col x) (P.col (G.inBase x h').1)
    (P.displParts (G.inBase x h')).1 (P.col_ne _) (P.col_ne _) hne 0 1
  have hk : P.m + 2 - 2 = P.m := by omega
  rw [hk] at h
  exact h

/-- Every bundle carries exactly `Q` `CD` demands (`compression.md §4`). -/
theorem card_cdIdx (β : P.Bundle) : Fintype.card (P.CDIdx β) = lanePackQ (2 ^ P.m) := by
  have hthin := P.card_thinU β.1
  have hin := P.card_inU β.1
  have hthin' : Fintype.card (P.ThinU β.1) = 2 ^ (P.m + 1) := by
    rw [pow_succ] at hthin
    omega
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Finset.sum_congr rfl (fun h' _ => hin h')]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hQ := lanePack_bundle_domains P.m
  rw [lanePackK_eq, show P.m + 2 - 1 = P.m + 1 by omega,
    show P.m + 2 - 2 = P.m by omega] at hQ
  rw [hthin', P.hd, ← hQ]
  ring

/-- Pairing of the `Q` pieces of a bundle with its `Q` `CD` demands. -/
noncomputable def pieceCD (β : P.Bundle) : Fin (lanePackQ (2 ^ P.m)) ≃ P.CDIdx β :=
  (Fintype.equivFinOfCardEq (P.card_cdIdx β)).symm

end LanePackSetup

end LanePackCD

end Superlinear.CompressionBridge
