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

public import Superlinear.CompressionBridge.LanePackingRoles

/-!
# Existence of Good Tag Offsets `φ` (`compression.md §4`)

Write `τ(a)` for the tag displacement of a base arc `a`. Tag offsets `φ` are good
(`PhiTagGood`) when

* (self) `φ x ≠ τ e + τ f` for every arc `e` incident to `x` and every arc `f` leaving `x`;
* (pair) `φ x + φ y ∉ τ e + L x + L y` for every base arc `e : x → y`, where
  `L z = {0} ∪ {τ f : f leaves z}`.

A weighted greedy over the vertices (counting per incidence, so parallel arcs are allowed)
produces such `φ`, since at most `2d·d + 2d (d+1)^2 ≤ 2d((d+1) + (d+1)^2) < J` values are
forbidden at each vertex (`exists_phiTagGood`). Good offsets make the bases of `A`, `B`, `D^*`
pairwise distinct (`phiGood_of_phiTagGood`), giving `exists_phiGood`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

/-! ### Forbidden tag sets -/

/-- Tag displacement `τ(a)` of a base arc. -/
def phiTag (a : G.BaseArc) : LaneTag (2 ^ P.m) := (P.displParts a).2.2.1

/-- Tag displacement of an arc incident to `x`: outgoing slot (`inl`) or incoming slot
(`inr`). -/
noncomputable def phiIncTag (x : G.X) : Fin G.d ⊕ Fin G.d → LaneTag (2 ^ P.m)
  | Sum.inl h => P.phiTag (x, h)
  | Sum.inr h => P.phiTag (G.inBase x h)

/-- Element of `L x`: `0` (`none`) or the tag displacement of an outgoing arc. -/
def phiOptTag (x : G.X) : Option (Fin G.d) → LaneTag (2 ^ P.m)
  | none => 0
  | some h => P.phiTag (x, h)

/-- Self-forbidden offsets at `x`: `τ e + τ f`, `e` incident to `x`, `f` leaving `x`. -/
noncomputable def phiSelfForb (x : G.X) : Finset (LaneTag (2 ^ P.m)) :=
  (Finset.univ : Finset ((Fin G.d ⊕ Fin G.d) × Fin G.d)).image fun p =>
    P.phiIncTag x p.1 + P.phiTag (x, p.2)

/-- Pair-forbidden sums at the base arc `e : x → y`: `τ e + L x + L y`. -/
def phiPairForb (e : G.BaseArc) : Finset (LaneTag (2 ^ P.m)) :=
  (Finset.univ : Finset (Option (Fin G.d) × Option (Fin G.d))).image fun p =>
    P.phiTag e + P.phiOptTag e.1 p.1 + P.phiOptTag (G.dst e) p.2

/-- Good tag offsets: the self and pair conditions. -/
def PhiTagGood (φ : G.X → LaneTag (2 ^ P.m)) : Prop :=
  (∀ x, φ x ∉ P.phiSelfForb x) ∧ (∀ e : G.BaseArc, φ e.1 + φ (G.dst e) ∉ P.phiPairForb e)

lemma mem_phiSelfForb_out (x : G.X) (h' h : Fin G.d) :
    P.phiTag (x, h') + P.phiTag (x, h) ∈ P.phiSelfForb x :=
  Finset.mem_image.mpr ⟨(Sum.inl h', h), Finset.mem_univ _, rfl⟩

lemma mem_phiSelfForb_in (x : G.X) (h' h : Fin G.d) :
    P.phiTag (G.inBase x h') + P.phiTag (x, h) ∈ P.phiSelfForb x :=
  Finset.mem_image.mpr ⟨(Sum.inr h', h), Finset.mem_univ _, rfl⟩

lemma mem_phiPairForb (x : G.X) (h' : Fin G.d) (a b : Option (Fin G.d)) :
    P.phiTag (x, h') + P.phiOptTag x a + P.phiOptTag (G.dst (x, h')) b ∈
      P.phiPairForb (x, h') :=
  Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩

lemma card_phiSelfForb (x : G.X) : (P.phiSelfForb x).card ≤ (G.d + G.d) * G.d := by
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_sum]

lemma card_phiPairForb (e : G.BaseArc) :
    (P.phiPairForb e).card ≤ (G.d + 1) * (G.d + 1) := by
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_option]

/-! ### The greedy choice -/

/-- Offsets forbidden at `x` given the current offsets `φ` of the other vertices. -/
noncomputable def phiGreedyForb (φ : G.X → LaneTag (2 ^ P.m)) (x : G.X) :
    Finset (LaneTag (2 ^ P.m)) :=
  P.phiSelfForb x ∪
      ((Finset.univ : Finset (Fin G.d)).biUnion fun h =>
        (P.phiPairForb (x, h)).image fun t => t - φ (G.dst (x, h))) ∪
    ((Finset.univ : Finset (Fin G.d)).biUnion fun h =>
      (P.phiPairForb (G.inBase x h)).image fun t => t - φ (G.inBase x h).1)

lemma card_phiGreedyForb_aux (f : Fin G.d → Finset (LaneTag (2 ^ P.m)))
    (hf : ∀ h, (f h).card ≤ (G.d + 1) * (G.d + 1)) :
    ((Finset.univ : Finset (Fin G.d)).biUnion f).card ≤ G.d * ((G.d + 1) * (G.d + 1)) := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun h _ => hf h).trans ?_
  simp

lemma card_phiGreedyForb (φ : G.X → LaneTag (2 ^ P.m)) (x : G.X) :
    (P.phiGreedyForb φ x).card ≤ lanePackTagBound G.d := by
  have h1 := P.card_phiSelfForb x
  have h2 := P.card_phiGreedyForb_aux
    (fun h : Fin G.d => (P.phiPairForb (x, h)).image fun t => t - φ (G.dst (x, h)))
    (fun h => Finset.card_image_le.trans (P.card_phiPairForb (x, h)))
  have h3 := P.card_phiGreedyForb_aux
    (fun h : Fin G.d => (P.phiPairForb (G.inBase x h)).image fun t => t - φ (G.inBase x h).1)
    (fun h => Finset.card_image_le.trans (P.card_phiPairForb (G.inBase x h)))
  have hb : (G.d + G.d) * G.d + G.d * ((G.d + 1) * (G.d + 1)) +
      G.d * ((G.d + 1) * (G.d + 1)) ≤ lanePackTagBound G.d := by
    unfold lanePackTagBound
    nlinarith [Nat.zero_le G.d]
  unfold phiGreedyForb
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  omega

lemma lanePackTagBound_lt_card : lanePackTagBound G.d < Fintype.card (LaneTag (2 ^ P.m)) := by
  rw [laneTag_card, P.hd]
  exact lanePackJ_gt _

lemma exists_notMem_phiGreedyForb (φ : G.X → LaneTag (2 ^ P.m)) (x : G.X) :
    ∃ c, c ∉ P.phiGreedyForb φ x := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  have hsub : (Finset.univ : Finset (LaneTag (2 ^ P.m))) ⊆ P.phiGreedyForb φ x :=
    fun c _ => hall c
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ] at h1
  have h2 := P.card_phiGreedyForb φ x
  have h3 := P.lanePackTagBound_lt_card
  omega

/-- `compression.md §4`: good tag offsets exist (weighted greedy over the vertices). -/
theorem exists_phiTagGood : ∃ φ : G.X → LaneTag (2 ^ P.m), P.PhiTagGood φ := by
  have hS : ∀ S : Finset G.X, ∃ φ : G.X → LaneTag (2 ^ P.m),
      (∀ x ∈ S, φ x ∉ P.phiSelfForb x) ∧
      (∀ e : G.BaseArc, e.1 ∈ S → G.dst e ∈ S → φ e.1 + φ (G.dst e) ∉ P.phiPairForb e) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert x S hx ih =>
      obtain ⟨φ, hs, hp⟩ := ih
      obtain ⟨c, hc⟩ := P.exists_notMem_phiGreedyForb φ x
      have hupd : ∀ z, z ≠ x → Function.update φ x c z = φ z :=
        fun z hz => Function.update_of_ne hz _ _
      refine ⟨Function.update φ x c, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with hzx | hzS
        · subst hzx
          rw [Function.update_self]
          exact fun hm => hc (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
        · rw [hupd z (fun h => hx (h ▸ hzS))]
          exact hs z hzS
      · rintro ⟨z, h⟩ hz hy
        have hloop : G.dst (z, h) ≠ z := G.loopless (z, h)
        change z ∈ insert x S at hz
        change Function.update φ x c z + Function.update φ x c (G.dst (z, h)) ∉
          P.phiPairForb (z, h)
        rcases Finset.mem_insert.mp hz with hzx | hzS <;>
          rcases Finset.mem_insert.mp hy with hyx | hyS
        · exact absurd (hyx.trans hzx.symm) hloop
        · subst hzx
          rw [Function.update_self, hupd _ (fun e => hloop e)]
          intro hm
          apply hc
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨_, hm, by simp⟩⟩
        · have hzx : z ≠ x := fun e => hloop (hyx.trans e.symm)
          have he : G.inBase x (G.inSlot (z, h)) = (z, h) := by
            rw [← hyx]
            exact G.inBase_dst _
          rw [hupd z hzx, hyx, Function.update_self]
          intro hm
          apply hc
          refine Finset.mem_union_right _ ?_
          exact Finset.mem_biUnion.mpr ⟨G.inSlot (z, h), Finset.mem_univ _,
            Finset.mem_image.mpr ⟨φ z + c, by rw [he]; exact hm, by rw [he]; simp⟩⟩
        · rw [hupd z (fun e => hx (e ▸ hzS)), hupd _ (fun e => hx (e ▸ hyS))]
          exact hp (z, h) hzS hyS
  obtain ⟨φ, hs, hp⟩ := hS Finset.univ
  exact ⟨φ, fun x => hs x (Finset.mem_univ _),
    fun e => hp e (Finset.mem_univ _) (Finset.mem_univ _)⟩

/-! ### Good tag offsets separate the bases of `A`, `B`, `D^*` -/

lemma phiTag_k1 {n : ℕ} {a b c d : Fin n → ZMod 2} (h : a + b + c = a + d) : b = c + d := by
  have key : ∀ a b c d : ZMod 2, a + b + c = a + d → b = c + d := by decide
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply] at hi ⊢
  exact key _ _ _ _ hi

lemma phiTag_k2 {n : ℕ} {a b c d f : Fin n → ZMod 2} (h : a + b + c + d + f = a) :
    b + d = c + 0 + f := by
  have key : ∀ a b c d f : ZMod 2, a + b + c + d + f = a → b + d = c + 0 + f := by decide
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
  exact key _ _ _ _ _ hi

lemma phiTag_k3 {n : ℕ} {a b c d f g : Fin n → ZMod 2} (h : a + b + c + d + f = a + g) :
    b + d = c + g + f := by
  have key : ∀ a b c d f g : ZMod 2, a + b + c + d + f = a + g → b + d = c + g + f := by
    decide
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply] at hi ⊢
  exact key _ _ _ _ _ _ hi

lemma phiTag_k4 {n : ℕ} {a b c d g : Fin n → ZMod 2} (h : a + b + c + d = a + g) :
    b + d = c + g + 0 := by
  have key : ∀ a b c d g : ZMod 2, a + b + c + d = a + g → b + d = c + g + 0 := by decide
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
  exact key _ _ _ _ _ hi

lemma phiSelf_false_out {φ : G.X → LaneTag (2 ^ P.m)} (hself : ∀ x, φ x ∉ P.phiSelfForb x)
    {x : G.X} (h' h : Fin G.d) (heq : φ x = P.phiTag (x, h') + P.phiTag (x, h)) : False :=
  hself x ((congrArg (· ∈ P.phiSelfForb x) heq).mpr (P.mem_phiSelfForb_out x h' h))

lemma phiSelf_false_in {φ : G.X → LaneTag (2 ^ P.m)} (hself : ∀ x, φ x ∉ P.phiSelfForb x)
    {x : G.X} (h' h : Fin G.d) (heq : φ x = P.phiTag (G.inBase x h') + P.phiTag (x, h)) :
    False :=
  hself x ((congrArg (· ∈ P.phiSelfForb x) heq).mpr (P.mem_phiSelfForb_in x h' h))

lemma phiPair_false {φ : G.X → LaneTag (2 ^ P.m)}
    (hpair : ∀ e : G.BaseArc, φ e.1 + φ (G.dst e) ∉ P.phiPairForb e)
    {x : G.X} {h' : Fin G.d} (a b : Option (Fin G.d))
    (heq : φ x + φ (G.dst (x, h')) =
      P.phiTag (x, h') + P.phiOptTag x a + P.phiOptTag (G.dst (x, h')) b) : False :=
  hpair (x, h') ((congrArg (· ∈ P.phiPairForb (x, h')) heq).mpr (P.mem_phiPairForb x h' a b))

/-- The base of `D^*` in terms of the old position of `D`. -/
lemma dBase_eq (ℓ : Bool) (γ : P.Piece) :
    P.dBase ℓ γ = if P.thick (P.dOld γ) then
        ((P.dOld γ).1, (P.laneEquiv (P.dOld γ).2).2.2.1)
      else if ℓ then
        (G.dst ((P.dOld γ).1, P.slotEquiv (P.laneEquiv (P.dOld γ).2).2.1),
          (P.laneEquiv (P.dOld γ).2).2.2.1 + P.phi (P.dOld γ).1 +
            P.phiTag ((P.dOld γ).1, P.slotEquiv (P.laneEquiv (P.dOld γ).2).2.1))
      else ((P.dOld γ).1, (P.laneEquiv (P.dOld γ).2).2.2.1 + P.phi (P.dOld γ).1) := by
  unfold dBase
  rw [P.dHost_eq]
  split_ifs <;> rfl

/-- Good tag offsets make the bases of `A`, `B`, `D^*` pairwise distinct. -/
theorem phiGood_of_phiTagGood (hφ : P.PhiTagGood P.phi) : P.PhiGood := by
  obtain ⟨hself, hpair⟩ := hφ
  intro ℓ γ
  obtain ⟨⟨x, h₀, j₀, r⟩, q⟩ := γ
  rcases hi : P.pieceCD (x, h₀, j₀, r) q with ⟨⟨U, hU⟩, h'⟩ | ⟨h', U, hU⟩
  · have hw : P.dOld ((x, h₀, j₀, r), q) = (G.dst (x, h'), P.laneEquiv.symm
        ((U, P.slotEquiv.symm h₀, j₀ + P.phi x, r) + P.displParts (x, h'))) := by
      rw [P.dOld_of_inl ((x, h₀, j₀, r), q) (⟨U, hU⟩, h') hi]
      refine Prod.ext rfl (P.laneEquiv.injective ?_)
      rw [Equiv.apply_symm_apply]
      change P.laneEquiv (P.cLane (x, h₀, j₀, r) U + G.displ (x, h')) = _
      rw [P.laneEquiv_add, P.laneEquiv_cLane]
      rfl
    rw [P.dBase_eq]
    split_ifs with hth hℓ <;> rw [hw] <;>
      simp only [Equiv.apply_symm_apply, Prod.fst_add, Prod.snd_add]
    · refine ⟨fun h => G.loopless (x, h') (congrArg Prod.fst h).symm, fun h => ?_⟩
      have ht : j₀ + P.phiTag (x, h₀) = j₀ + P.phi x + P.phiTag (x, h') :=
        congrArg Prod.snd h
      exact P.phiSelf_false_out hself h' h₀ (phiTag_k1 ht.symm)
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · have ht : j₀ = j₀ + P.phi x + P.phiTag (x, h') + P.phi (G.dst (x, h')) +
            P.phiTag (G.dst (x, h'),
              P.slotEquiv (P.slotEquiv.symm h₀ + (P.displParts (x, h')).2.1)) :=
          congrArg Prod.snd h
        exact P.phiPair_false hpair none (some _) (phiTag_k2 ht.symm)
      · have ht : j₀ + P.phiTag (x, h₀) =
            j₀ + P.phi x + P.phiTag (x, h') + P.phi (G.dst (x, h')) +
            P.phiTag (G.dst (x, h'),
              P.slotEquiv (P.slotEquiv.symm h₀ + (P.displParts (x, h')).2.1)) :=
          congrArg Prod.snd h
        exact P.phiPair_false hpair (some h₀) (some _) (phiTag_k3 ht.symm)
    · refine ⟨fun h => G.loopless (x, h') (congrArg Prod.fst h).symm, fun h => ?_⟩
      have ht : j₀ + P.phiTag (x, h₀) =
          j₀ + P.phi x + P.phiTag (x, h') + P.phi (G.dst (x, h')) :=
        congrArg Prod.snd h
      exact P.phiPair_false hpair (some h₀) none (phiTag_k4 ht.symm)
  · have hth : P.thick (P.dOld ((x, h₀, j₀, r), q)) := by
      rw [P.dOld_of_inr ((x, h₀, j₀, r), q) ⟨h', U, hU⟩ hi]
      exact P.thick_cdArc_inr (x, h₀, j₀, r) ⟨h', U, hU⟩
    have hw : P.dOld ((x, h₀, j₀, r), q) = ((G.inBase x h').1, P.laneEquiv.symm
        ((U, P.slotEquiv.symm h₀, j₀ + P.phi x, r) + P.displParts (G.inBase x h'))) := by
      rw [P.dOld_of_inr ((x, h₀, j₀, r), q) ⟨h', U, hU⟩ hi]
      refine Prod.ext rfl (P.laneEquiv.injective ?_)
      rw [Equiv.apply_symm_apply]
      change P.laneEquiv (P.cLane (x, h₀, j₀, r) U + G.displ (G.inBase x h')) = _
      rw [P.laneEquiv_add, P.laneEquiv_cLane]
      rfl
    rw [P.dBase_eq, if_pos hth, hw]
    simp only [Equiv.apply_symm_apply, Prod.fst_add, Prod.snd_add]
    refine ⟨fun h => G.loopless (G.inBase x h') ?_, fun h => ?_⟩
    · exact (G.dst_inBase x h').trans (congrArg Prod.fst h)
    · have ht : j₀ + P.phiTag (x, h₀) = j₀ + P.phi x + P.phiTag (G.inBase x h') :=
        congrArg Prod.snd h
      exact P.phiSelf_false_in hself h' h₀ (phiTag_k1 ht.symm)

/-! ### Existence of good `φ` -/

/-- `compression.md §4` "Pick offsets": tag offsets `φ` with `PhiGood` exist. -/
theorem exists_phiGood : ∃ φ : G.X → LaneTag (2 ^ P.m), PhiGood { P with phi := φ } := by
  obtain ⟨φ, hφ⟩ := P.exists_phiTagGood
  exact ⟨φ, phiGood_of_phiTagGood { P with phi := φ } hφ⟩

/-- A choice of good tag offsets. -/
noncomputable def goodPhi : G.X → LaneTag (2 ^ P.m) := P.exists_phiGood.choose

theorem phiGood_goodPhi : PhiGood { P with phi := P.goodPhi } := P.exists_phiGood.choose_spec

/-! ### Base colorings by nonzero `(m + 2)`-bit vectors -/

/-- `compression.md §4`: greedy coloring of the base vertices of a lane base graph of degree
`d = 2^m` by nonzero `(m + 2)`-bit vectors, distinct along every base arc. -/
theorem exists_laneCol (G : LaneBaseGraph) {m : ℕ} (hd : G.d = 2 ^ m) :
    ∃ col : G.X → (Fin (m + 2) → ZMod 2),
      (∀ x, col x ≠ 0) ∧ ∀ a : G.BaseArc, col (G.dst a) ≠ col a.1 := by
  classical
  let e := Fintype.equivFin G.X
  let adj : Fin (Fintype.card G.X) → Finset (Fin (Fintype.card G.X)) := fun x =>
    (Finset.univ.image fun h : Fin G.d => e (G.dst (e.symm x, h))) ∪
      (Finset.univ.image fun h : Fin G.d => e (G.inBase (e.symm x) h).1)
  have hmem1 : ∀ (a : G.BaseArc), e (G.dst a) ∈ adj (e a.1) := fun a =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a.2, Finset.mem_univ _, by simp⟩)
  have hmem2 : ∀ (a : G.BaseArc), e a.1 ∈ adj (e (G.dst a)) := fun a =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨G.inSlot a, Finset.mem_univ _, by
      simp only [Equiv.symm_apply_apply]
      rw [G.inBase_dst]⟩)
  have hcases : ∀ x y, y ∈ adj x →
      ∃ a : G.BaseArc, (a.1 = e.symm x ∧ G.dst a = e.symm y) ∨
        (a.1 = e.symm y ∧ G.dst a = e.symm x) := by
    intro x y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hy
      refine ⟨(e.symm x, h), Or.inl ⟨rfl, ?_⟩⟩
      rw [← hh, Equiv.symm_apply_apply]
    · obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hy
      refine ⟨G.inBase (e.symm x) h, Or.inr ⟨?_, G.dst_inBase _ _⟩⟩
      rw [← hh, Equiv.symm_apply_apply]
  have hirr : ∀ x, x ∉ adj x := by
    intro x hx
    obtain ⟨a, h | h⟩ := hcases x x hx
    · exact G.loopless a (h.2.trans h.1.symm)
    · exact G.loopless a (h.2.trans h.1.symm)
  have hsym : ∀ x y, y ∈ adj x → x ∈ adj y := by
    intro x y hy
    obtain ⟨a, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hcases x y hy
    · have := hmem2 a
      rwa [h1, h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    · have := hmem1 a
      rwa [h1, h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  have hdeg : ∀ x, (adj x).card ≤ 2 * 2 ^ m := by
    intro x
    calc (adj x).card ≤ (Finset.univ.image fun h : Fin G.d => e (G.dst (e.symm x, h))).card +
          (Finset.univ.image fun h : Fin G.d => e (G.inBase (e.symm x) h).1).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin G.d)).card + (Finset.univ : Finset (Fin G.d)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * 2 ^ m := by
          rw [Finset.card_univ, Fintype.card_fin, hd]
          ring
  have hk : 2 * 2 ^ m + 1 < 2 ^ (m + 2) := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : 2 ^ (m + 2) = 2 ^ m * 4 := by rw [pow_add]; norm_num
    omega
  obtain ⟨col, hnz, hcol⟩ := lane_greedy_color_vectors adj hirr hsym hdeg hk
  exact ⟨fun x => col (e x), fun x => hnz _, fun a => (hcol _ _ (hmem1 a)).symm⟩

end LanePackSetup

end Superlinear.CompressionBridge
