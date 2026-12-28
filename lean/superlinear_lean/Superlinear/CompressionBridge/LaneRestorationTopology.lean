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

public import Superlinear.CompressionBridge.LaneFGMoves

/-!
# Lane Degree-`D` Restoration Topology (`compression.md §6`)

Base `X × Fin d`, external wires, two internal `Deg4Graph` copies, and stub-pairing padding to
uniform degree `d₀ = 64`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Small counting helpers -/

section CountHelpers

lemma list_count_eq_card {α : Type} [DecidableEq α] (l : List α) (v : α) :
    Fintype.card {i : Fin l.length // l[i.1] = v} = l.count v := by
  rw [Fintype.card_subtype, Finset.card_filter,
    Fin.sum_univ_fun_getElem l (fun a => if a = v then 1 else 0)]
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases h : a = v
    · subst h
      simp only [if_true, beq_self_eq_true]
      omega
    · simp only [h, if_false, beq_iff_eq]
      omega

/-- `{(x', y) // (x', f y) = (x, v)} ≃ {y // f y = v}`. -/
def fiberProdEquiv {X β V : Type} (f : β → V) (x : X) (v : V) :
    {t : X × β // (t.1, f t.2) = (x, v)} ≃ {y : β // f y = v} where
  toFun t := ⟨t.1.2, (Prod.mk.inj t.2).2⟩
  invFun y := ⟨(x, y.1), by rw [y.2]⟩
  left_inv t := by
    obtain ⟨⟨x', y⟩, h⟩ := t
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    rfl
  right_inv _ := rfl

/-- `{y : α × β // p y.2} ≃ α × {b // p b}`. -/
def prodSubtypeSndEquiv {α β : Type} (p : β → Prop) :
    {y : α × β // p y.2} ≃ α × {b // p b} where
  toFun y := (y.1.1, ⟨y.1.2, y.2⟩)
  invFun z := ⟨(z.1, z.2.1), z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_subtype_sum {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop)
    [DecidablePred p] :
    Fintype.card {x // p x} = Fintype.card {a // p (.inl a)} + Fintype.card {b // p (.inr b)} := by
  simp only [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type]

end CountHelpers

/-! ### `§6` restoration data and the degree-64 topology -/

/-- Input data of the `§6` degree-`D` restoration: a lane base graph of degree `D = 2^n ≥ 4`,
a lane split `L = n + L'`, and a degree-4 comparison graph on `D` vertices. -/
structure RestorationData where
  G : LaneBaseGraph
  n : ℕ
  L' : ℕ
  hn : 2 ≤ n
  hD : G.d = 2 ^ n
  hL : G.L = n + L'
  Dg : Deg4Graph G.d

namespace RestorationData

variable (R : RestorationData)

lemma four_le_d : 4 ≤ R.G.d := by
  rw [R.hD]
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ R.n := Nat.pow_le_pow_right (by norm_num) R.hn

lemma d_pos : 0 < R.G.d := by have := R.four_le_d; omega

lemma two_dvd_d : 2 ∣ R.G.d := by
  rw [R.hD]
  exact dvd_pow_self 2 (by have := R.hn; omega)

/-- New base vertices (sites) `X × Fin D`. -/
abbrev Site : Type := R.G.X × Fin R.G.d

/-- Remaining lane vectors `F₂^{L'}`. -/
abbrev Lane' : Type := Fin R.L' → ZMod 2

/-- Non-loop supply edges of one copy of the degree-4 comparison graph. -/
abbrev IntEdge : Type :=
  {a : Fin R.G.d × Fin R.G.d × Fin 4 // a.2.2.val < R.Dg.adjCount a.1 a.2.1 ∧ a.1 ≠ a.2.1}

/-- Internal out-degree of one copy at site index `v`. -/
noncomputable def intOut (v : Fin R.G.d) : ℕ := Fintype.card {e : R.IntEdge // e.1.1 = v}

lemma intOut_le (v : Fin R.G.d) : R.intOut v ≤ 4 := by
  have h1 : R.intOut v ≤
      Fintype.card {jk : Fin R.G.d × Fin 4 // jk.2.val < R.Dg.adjCount v jk.1} := by
    refine Fintype.card_le_of_injective
      (fun e => ⟨(e.1.1.2.1, e.1.1.2.2), by have h := e.1.2.1; rw [e.2] at h; exact h⟩)
      fun e₁ e₂ h => ?_
    have hj := congrArg (fun z => z.1.1) h
    have hk := congrArg (fun z => z.1.2) h
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (e₁.2.trans e₂.2.symm) (Prod.ext hj hk)
  have h2 : Fintype.card {jk : Fin R.G.d × Fin 4 // jk.2.val < R.Dg.adjCount v jk.1} ≤
      ∑ j, R.Dg.adjCount v j := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.card_filter]
    calc (Finset.univ.filter fun k : Fin 4 => k.val < R.Dg.adjCount v j).card
        ≤ (Finset.range (R.Dg.adjCount v j)).card :=
          Finset.card_le_card_of_injOn Fin.val
            (by intro k hk; simpa using (Finset.mem_filter.mp hk).2)
            (by intro a _ b _ h; exact Fin.ext h)
      _ = R.Dg.adjCount v j := Finset.card_range _
  have h3 := R.Dg.row_sum_four v
  omega

/-- Reversal of internal edges (uses the symmetry of `adjCount`). -/
def intRev : R.IntEdge ≃ R.IntEdge where
  toFun e := ⟨(e.1.2.1, e.1.1, e.1.2.2), by
    rw [R.Dg.symm]; exact ⟨e.2.1, fun h => e.2.2 h.symm⟩⟩
  invFun e := ⟨(e.1.2.1, e.1.1, e.1.2.2), by
    rw [R.Dg.symm]; exact ⟨e.2.1, fun h => e.2.2 h.symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_intIn (v : Fin R.G.d) :
    Fintype.card {e : R.IntEdge // e.1.2.1 = v} = R.intOut v :=
  Fintype.card_congr (Equiv.subtypeEquiv R.intRev fun _ => Iff.rfl)

/-- Padding deficit at site index `v` (undirected, both orientations used). -/
noncomputable def padDef (v : Fin R.G.d) : ℕ := 63 - 2 * R.intOut v

lemma padDef_bounds (v : Fin R.G.d) : 47 ≤ R.padDef v ∧ R.padDef v ≤ 63 := by
  have := R.intOut_le v
  unfold padDef
  omega

/-- Half the total padding deficit. -/
noncomputable def padM : ℕ := (∑ v, R.padDef v) / 2

lemma padDef_sum : ∑ v, R.padDef v = 2 * R.padM := by
  have hodd : ∀ v, R.padDef v = 2 * (31 - R.intOut v) + 1 := by
    intro v
    have := R.intOut_le v
    unfold padDef
    omega
  have hsum : ∑ v, R.padDef v = 2 * ∑ v, (31 - R.intOut v) + R.G.d := by
    rw [Finset.sum_congr rfl fun v _ => hodd v, Finset.sum_add_distrib, Finset.mul_sum]
    simp
  obtain ⟨k, hk⟩ := R.two_dvd_d
  unfold padM
  rw [hsum]
  omega

lemma exists_padList :
    ∃ L : List (Fin R.G.d), L.length = 2 * R.padM ∧ (∀ v, L.count v = R.padDef v) ∧
      ∀ i : ℕ, (hi : i + R.padM < L.length) → L[i]'(by omega) ≠ L[i + R.padM]'hi :=
  deg4_two_copies_padded_63 R.four_le_d R.padDef R.padDef_bounds R.padDef_sum

/-- Stub pairing list (`deg4_two_copies_padded_63`). -/
noncomputable def padList : List (Fin R.G.d) := Classical.choose R.exists_padList

lemma padList_length : R.padList.length = 2 * R.padM :=
  (Classical.choose_spec R.exists_padList).1

lemma padList_count (v : Fin R.G.d) : R.padList.count v = R.padDef v :=
  (Classical.choose_spec R.exists_padList).2.1 v

/-- Stub index of padding pair `k` (`true`: first end `k`, `false`: second end `k + m`). -/
noncomputable def stubIdx (kb : Fin R.padM × Bool) : Fin R.padList.length :=
  ⟨if kb.2 then kb.1.val else kb.1.val + R.padM, by
    have := R.padList_length; have := kb.1.2; split <;> omega⟩

lemma stubIdx_bijective : Function.Bijective R.stubIdx := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => ?_, by simp [R.padList_length, mul_comm]⟩
  obtain ⟨⟨k₁, hk₁⟩, b₁⟩ := a
  obtain ⟨⟨k₂, hk₂⟩, b₂⟩ := b
  have h' := congrArg Fin.val h
  simp only [stubIdx] at h'
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, if_false, if_true] at h' <;>
    simp only [Prod.mk.injEq, Fin.mk.injEq, and_true, and_false, Bool.false_eq_true,
      Bool.true_eq_false] <;> omega

/-- End `b` of padding pair `k`. -/
noncomputable def padEnd (k : Fin R.padM) (b : Bool) : Fin R.G.d := R.padList[(R.stubIdx (k, b)).1]

lemma padEnd_ne (k : Fin R.padM) (b : Bool) : R.padEnd k (!b) ≠ R.padEnd k b := by
  have h := (Classical.choose_spec R.exists_padList).2.2 k.val
    (by have := R.padList_length; have := k.2; change k.val + R.padM < R.padList.length; omega)
  cases b
  · exact h
  · exact fun e => h e.symm

lemma card_padEnd (v : Fin R.G.d) :
    Fintype.card {kb : Fin R.padM × Bool // R.padEnd kb.1 kb.2 = v} = R.padDef v := by
  rw [← R.padList_count, ← list_count_eq_card]
  exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ R.stubIdx_bijective)
    fun _ => Iff.rfl)

/-- `(k, b) ↦ (k, !b)`. -/
noncomputable def padFlip : Fin R.padM × Bool ≃ Fin R.padM × Bool where
  toFun kb := (kb.1, !kb.2)
  invFun kb := (kb.1, !kb.2)
  left_inv kb := by simp
  right_inv kb := by simp

lemma card_padEnd_not (v : Fin R.G.d) :
    Fintype.card {kb : Fin R.padM × Bool // R.padEnd kb.1 (!kb.2) = v} = R.padDef v := by
  rw [← R.card_padEnd v]
  exact Fintype.card_congr (Equiv.subtypeEquiv R.padFlip fun _ => Iff.rfl)

/-- New base arcs: external wires (one per old base arc), two internal copies of the non-loop
supply edges in every group, and double-oriented padding pairs in every group. -/
abbrev RArc : Type := R.G.BaseArc ⊕ (R.G.X × Fin 2 × R.IntEdge) ⊕ (R.G.X × Fin R.padM × Bool)

/-- Source site of a new base arc. -/
noncomputable def rSrc : R.RArc → R.Site
  | .inl a => a
  | .inr (.inl t) => (t.1, t.2.2.1.1)
  | .inr (.inr t) => (t.1, R.padEnd t.2.1 t.2.2)

/-- Destination site of a new base arc. -/
noncomputable def rDst : R.RArc → R.Site
  | .inl a => (R.G.dst a, R.G.inSlot a)
  | .inr (.inl t) => (t.1, t.2.2.1.2.1)
  | .inr (.inr t) => (t.1, R.padEnd t.2.1 (!t.2.2))

lemma rLoopless : ∀ a, R.rDst a ≠ R.rSrc a
  | .inl a => fun h => R.G.loopless a (congrArg Prod.fst h)
  | .inr (.inl t) => fun h => t.2.2.2.2 (congrArg Prod.snd h).symm
  | .inr (.inr t) => fun h => R.padEnd_ne t.2.1 t.2.2 (congrArg Prod.snd h)

lemma card_rSrc (w : R.Site) : Fintype.card {a : R.RArc // R.rSrc a = w} = 64 := by
  obtain ⟨x, v⟩ := w
  have hsplit : Fintype.card {a : R.RArc // R.rSrc a = (x, v)} =
      Fintype.card {a : R.G.BaseArc // R.rSrc (.inl a) = (x, v)} +
        (Fintype.card {t : R.G.X × Fin 2 × R.IntEdge // R.rSrc (.inr (.inl t)) = (x, v)} +
          Fintype.card {t : R.G.X × Fin R.padM × Bool // R.rSrc (.inr (.inr t)) = (x, v)}) := by
    rw [card_subtype_sum, card_subtype_sum]
  have h1 : Fintype.card {a : R.G.BaseArc // R.rSrc (.inl a) = (x, v)} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨(x, v), rfl⟩, fun a => Subtype.ext a.2⟩
  have h2 : Fintype.card {t : R.G.X × Fin 2 × R.IntEdge // R.rSrc (.inr (.inl t)) = (x, v)} =
      2 * R.intOut v :=
    calc _ = Fintype.card {y : Fin 2 × R.IntEdge // y.2.1.1 = v} :=
          Fintype.card_congr (fiberProdEquiv (fun y : Fin 2 × R.IntEdge => y.2.1.1) x v)
      _ = Fintype.card (Fin 2 × {e : R.IntEdge // e.1.1 = v}) :=
          Fintype.card_congr (prodSubtypeSndEquiv (fun e : R.IntEdge => e.1.1 = v))
      _ = 2 * R.intOut v := by rw [Fintype.card_prod, Fintype.card_fin]; rfl
  have h3 : Fintype.card {t : R.G.X × Fin R.padM × Bool // R.rSrc (.inr (.inr t)) = (x, v)} =
      R.padDef v :=
    (Fintype.card_congr (fiberProdEquiv (fun kb : Fin R.padM × Bool => R.padEnd kb.1 kb.2)
      x v)).trans (R.card_padEnd v)
  rw [hsplit, h1, h2, h3]
  have := R.intOut_le v
  unfold padDef
  omega

lemma card_rDst (w : R.Site) : Fintype.card {a : R.RArc // R.rDst a = w} = 64 := by
  obtain ⟨x, v⟩ := w
  have hsplit : Fintype.card {a : R.RArc // R.rDst a = (x, v)} =
      Fintype.card {a : R.G.BaseArc // R.rDst (.inl a) = (x, v)} +
        (Fintype.card {t : R.G.X × Fin 2 × R.IntEdge // R.rDst (.inr (.inl t)) = (x, v)} +
          Fintype.card {t : R.G.X × Fin R.padM × Bool // R.rDst (.inr (.inr t)) = (x, v)}) := by
    rw [card_subtype_sum, card_subtype_sum]
  have h1 : Fintype.card {a : R.G.BaseArc // R.rDst (.inl a) = (x, v)} = 1 :=
    (Fintype.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ R.G.inBij)
      (q := fun p => p = (x, v)) fun _ => Iff.rfl)).trans (by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨(x, v), rfl⟩, fun a => Subtype.ext a.2⟩)
  have h2 : Fintype.card {t : R.G.X × Fin 2 × R.IntEdge // R.rDst (.inr (.inl t)) = (x, v)} =
      2 * R.intOut v :=
    calc _ = Fintype.card {y : Fin 2 × R.IntEdge // y.2.1.2.1 = v} :=
          Fintype.card_congr (fiberProdEquiv (fun y : Fin 2 × R.IntEdge => y.2.1.2.1) x v)
      _ = Fintype.card (Fin 2 × {e : R.IntEdge // e.1.2.1 = v}) :=
          Fintype.card_congr (prodSubtypeSndEquiv (fun e : R.IntEdge => e.1.2.1 = v))
      _ = 2 * R.intOut v := by rw [Fintype.card_prod, Fintype.card_fin, R.card_intIn]
  have h3 : Fintype.card {t : R.G.X × Fin R.padM × Bool // R.rDst (.inr (.inr t)) = (x, v)} =
      R.padDef v :=
    (Fintype.card_congr (fiberProdEquiv (fun kb : Fin R.padM × Bool => R.padEnd kb.1 (!kb.2))
      x v)).trans (R.card_padEnd_not v)
  rw [hsplit, h1, h2, h3]
  have := R.intOut_le v
  unfold padDef
  omega

/-- Lane split `F₂^L ≃ F₂^n × F₂^{L'}` (first `n` bits become the site index). -/
def laneSplit : R.G.Lane ≃ (Fin R.n → ZMod 2) × R.Lane' :=
  (Equiv.arrowCongr ((finCongr R.hL).trans finSumFinEquiv.symm) (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

lemma laneSplit_add (g τ : R.G.Lane) :
    R.laneSplit (g + τ) = R.laneSplit g + R.laneSplit τ := rfl

/-- Site index of the first `n` lane bits. -/
noncomputable def idxEquiv : (Fin R.n → ZMod 2) ≃ Fin R.G.d :=
  Fintype.equivFinOfCardEq (by simp [R.hD])

/-- Lane displacement of a new base arc (internal and padding arcs have displacement `0`). -/
def rDispl : R.RArc → R.Lane'
  | .inl a => (R.laneSplit (R.G.displ a)).2
  | .inr _ => 0

/-- The restored degree-64 lane base graph (base `X × Fin D`, lanes `F₂^{L'}`). -/
noncomputable def newGraph : LaneBaseGraph :=
  LaneBaseGraph.ofArcs R.rSrc R.rDst 64 R.L' R.rDispl R.card_rSrc R.card_rDst R.rLoopless

lemma newGraph_d : R.newGraph.d = 64 := rfl

lemma newGraph_numPos : R.newGraph.numPos = R.G.numPos := by
  rw [newGraph, ofArcs_numPos]
  unfold LaneBaseGraph.numPos
  rw [Fintype.card_prod, Fintype.card_fin, R.hD, R.hL, pow_add]
  ring

/-- Old positions ↔ new positions `((x, site index), remaining lane)`. -/
noncomputable def posEquiv : R.G.Pos ≃ R.Site × R.Lane' :=
  ((Equiv.refl R.G.X).prodCongr R.laneSplit).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      (((Equiv.refl R.G.X).prodCongr R.idxEquiv).prodCongr (Equiv.refl _)))

end RestorationData

/-! ### `§6` tie state: sites, concatenated external wires, and tie arcs -/

namespace RestorationData

variable (R : RestorationData)

/-- Groups `(x, g')`: all `D` sites at the same old base and remaining lane. -/
abbrev Grp : Type := R.G.X × R.Lane'

/-- New positions `((x, v), g')` (= positions of `R.newGraph`). -/
abbrev NPos : Type := R.Site × R.Lane'

/-- Old lane of site index `i` with remaining lane `g'`. -/
noncomputable def oldLane (i : Fin R.G.d) (g' : R.Lane') : R.G.Lane :=
  R.laneSplit.symm (R.idxEquiv.symm i, g')

/-- Remaining-lane displacement of an old base arc. -/
def displ' (a : R.G.BaseArc) : R.Lane' := (R.laneSplit (R.G.displ a)).2

/-- Translation of site indices along an old base arc. -/
noncomputable def idxShift (a : R.G.BaseArc) (i : Fin R.G.d) : Fin R.G.d :=
  R.idxEquiv (R.idxEquiv.symm i + (R.laneSplit (R.G.displ a)).1)

lemma laneSplit_symm_add (p q : (Fin R.n → ZMod 2) × R.Lane') :
    R.laneSplit.symm (p + q) = R.laneSplit.symm p + R.laneSplit.symm q := by
  apply R.laneSplit.injective
  rw [R.laneSplit_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma oldLane_add (a : R.G.BaseArc) (i : Fin R.G.d) (g' : R.Lane') :
    R.oldLane i g' + R.G.displ a = R.oldLane (R.idxShift a i) (g' + R.displ' a) := by
  unfold oldLane idxShift displ'
  rw [Equiv.symm_apply_apply]
  conv_lhs => rw [← R.laneSplit.symm_apply_apply (R.G.displ a)]
  rw [← R.laneSplit_symm_add]
  rfl

lemma lane'_add_add (g τ : R.Lane') : g + τ + τ = g := by
  have h2 : ∀ y : ZMod 2, y + y = 0 := by decide
  funext k
  change g k + τ k + τ k = g k
  rw [add_assoc, h2, add_zero]

open Classical in
/-- `[a = b]` as an element of `ZMod 2`. -/
noncomputable def eqBit {α : Sort*} (a b : α) : ZMod 2 := if a = b then 1 else 0

/-- Tie kinds: `true` = outgoing-slot ties, `false` = incoming-slot ties. One tie matrix per
kind and group. -/
abbrev TieGrp : Type := Bool × R.Grp

/-- Arcs of the tie state: concatenated external wires `(old base arc, g')` and tie arcs
`((kind, group), (i, h))` from site `i` to site `h` of the group. -/
abbrev TArc : Type := (R.G.BaseArc × R.Lane') ⊕ (R.TieGrp × (Fin R.G.d × Fin R.G.d))

/-- Sources of tie-state arcs. -/
def tSrc : R.TArc → R.NPos
  | .inl e => e
  | .inr t => ((t.1.2.1, t.2.1), t.1.2.2)

/-- Targets of tie-state arcs. -/
def tDst : R.TArc → R.NPos
  | .inl e => ((R.G.dst e.1, R.G.inSlot e.1), e.2 + R.displ' e.1)
  | .inr t => ((t.1.2.1, t.2.2), t.1.2.2)

variable (S : LaneState R.G)

/-- Widths of the `D` old wires concatenated into external wire `(a, g')` (source-index order). -/
noncomputable def extParts (a : R.G.BaseArc) (g' : R.Lane') (i : Fin R.G.d) : ℕ :=
  S.b (a, R.oldLane i g')

/-- Widths of tie arcs: old outgoing / incoming arc of old position `(x, oldLane i g')` at slot
`h`. -/
noncomputable def tieWd : R.TieGrp → Fin R.G.d → Fin R.G.d → ℕ
  | (true, γ), i, h => S.b (R.G.outArc (γ.1, R.oldLane i γ.2) h)
  | (false, γ), i, h => S.b (R.G.inArc (γ.1, R.oldLane i γ.2) h)

/-- Widths of tie-state arcs. -/
noncomputable def tB : R.TArc → ℕ
  | .inl e => ∑ i, R.extParts S e.1 e.2 i
  | .inr t => R.tieWd S t.1 t.2.1 t.2.2

/-- Incoming external wire at new position `p = ((x, v), g')`: old base arc `inBase x v` from
remaining lane `g' + displ'`. -/
noncomputable def inExt (p : R.NPos) : R.G.BaseArc × R.Lane' :=
  (R.G.inBase p.1.1 p.1.2, p.2 + R.displ' (R.G.inBase p.1.1 p.1.2))

lemma tDst_inExt (p : R.NPos) : R.tDst (.inl (R.inExt p)) = p := by
  obtain ⟨⟨x, v⟩, g'⟩ := p
  change ((R.G.dst (R.G.inBase x v), R.G.inSlot (R.G.inBase x v)),
    g' + R.displ' (R.G.inBase x v) + R.displ' (R.G.inBase x v)) = ((x, v), g')
  rw [R.G.dst_inBase, R.G.inSlot_inBase, R.lane'_add_add]

lemma inArc_eq_inExt (p : R.NPos) (i : Fin R.G.d) :
    ((R.inExt p).1, R.oldLane (R.idxShift (R.inExt p).1 i) (R.inExt p).2) =
      R.G.inArc (p.1.1, R.oldLane i p.2) p.1.2 := by
  change (R.G.inBase p.1.1 p.1.2, R.oldLane (R.idxShift (R.G.inBase p.1.1 p.1.2) i)
      (p.2 + R.displ' (R.G.inBase p.1.1 p.1.2))) =
    (R.G.inBase p.1.1 p.1.2, R.oldLane i p.2 + R.G.displ (R.G.inBase p.1.1 p.1.2))
  rw [R.oldLane_add]

/-- Tie-state factor at `p = ((x, v), g')`: the old factor of `(x, oldLane v g')` reading its
arguments from the outgoing ties `(v, h)`, times the equality ties forcing every tie arriving at
`p` to equal the proper segment of the external wire held at `p`. -/
noncomputable def tieF (p : R.NPos)
    (xo : (e : {e : R.TArc // R.tSrc e = p}) → Fin (R.tB S e.1) → ZMod 2)
    (yi : (e : {e : R.TArc // R.tDst e = p}) → Fin (R.tB S e.1) → ZMod 2) : ZMod 2 :=
  S.F (p.1.1, R.oldLane p.1.2 p.2)
      (fun h => xo ⟨.inr ((true, (p.1.1, p.2)), (p.1.2, h)), rfl⟩)
      (fun h => xo ⟨.inr ((false, (p.1.1, p.2)), (p.1.2, h)), rfl⟩) *
    (∏ i : Fin R.G.d,
      eqBit (yi ⟨.inr ((true, (p.1.1, p.2)), (i, p.1.2)), rfl⟩)
        (FGState.concatLabelEquiv (R.extParts S (p.1.1, p.1.2) p.2) rfl
          (xo ⟨.inl ((p.1.1, p.1.2), p.2), rfl⟩) i)) *
    (∏ i : Fin R.G.d,
      eqBit (yi ⟨.inr ((false, (p.1.1, p.2)), (i, p.1.2)), rfl⟩)
        (labelCast S.b (R.inArc_eq_inExt p i)
          (FGState.concatLabelEquiv (R.extParts S (R.inExt p).1 (R.inExt p).2) rfl
            (yi ⟨.inl (R.inExt p), R.tDst_inExt p⟩) (R.idxShift (R.inExt p).1 i))))

/-- The `§6` tie state over the new positions. -/
noncomputable def tieState : FGState where
  Pos := R.NPos
  Arc := R.TArc
  src := R.tSrc
  dst := R.tDst
  b := R.tB S
  F := R.tieF S

end RestorationData

/-! ### `§6` tie collapse: the tie state has the old closed value -/

namespace RestorationData

variable (R : RestorationData) (S : LaneState R.G)

/-- Labels of the external wires. -/
abbrev ExtLab : Type :=
  (e : R.G.BaseArc × R.Lane') → Fin (∑ i, R.extParts S e.1 e.2 i) → ZMod 2

/-- Labels of the tie arcs. -/
abbrev TieLab : Type :=
  (t : R.TieGrp × (Fin R.G.d × Fin R.G.d)) → Fin (R.tieWd S t.1 t.2.1 t.2.2) → ZMod 2

/-- Tie-state labels ↔ external labels × tie labels. -/
def tieLabelSplit :
    ((e : (R.tieState S).Arc) → Fin ((R.tieState S).b e) → ZMod 2) ≃
      R.ExtLab S × R.TieLab S where
  toFun s := (fun e => s (.inl e), fun t => s (.inr t))
  invFun q e := match e with
    | .inl e => q.1 e
    | .inr t => q.2 t
  left_inv s := by
    funext e
    cases e <;> rfl
  right_inv _ := rfl

/-- Segments of an external wire (concatenation in source-index order). -/
noncomputable def segs (a : R.G.BaseArc) (g' : R.Lane') :
    (Fin (∑ i, R.extParts S a g' i) → ZMod 2) ≃
      ((i : Fin R.G.d) → Fin (R.extParts S a g' i) → ZMod 2) :=
  FGState.concatLabelEquiv (R.extParts S a g') rfl

/-- The unique tie labels consistent with external labels `E`. -/
noncomputable def tStar (E : R.ExtLab S) : R.TieLab S
  | ((true, γ), (i, h)) => R.segs S (γ.1, h) γ.2 (E ((γ.1, h), γ.2)) i
  | ((false, γ), (i, h)) => labelCast S.b (R.inArc_eq_inExt ((γ.1, h), γ.2) i)
      (R.segs S (R.inExt ((γ.1, h), γ.2)).1 (R.inExt ((γ.1, h), γ.2)).2
        (E (R.inExt ((γ.1, h), γ.2))) (R.idxShift (R.inExt ((γ.1, h), γ.2)).1 i))

/-- Old factor at the old position of `p`, reading its arguments from tie labels `t`. -/
noncomputable def oldF (t : R.TieLab S) (p : R.NPos) : ZMod 2 :=
  S.F (p.1.1, R.oldLane p.1.2 p.2) (fun h => t ((true, (p.1.1, p.2)), (p.1.2, h)))
    (fun h => t ((false, (p.1.1, p.2)), (p.1.2, h)))

/-- Equality indicator of the tie `((c, group of p), (i, site index of p))`. -/
noncomputable def tieInd (E : R.ExtLab S) (t : R.TieLab S) (c : Bool) (p : R.NPos)
    (i : Fin R.G.d) : ZMod 2 :=
  eqBit (t ((c, (p.1.1, p.2)), (i, p.1.2))) (R.tStar S E ((c, (p.1.1, p.2)), (i, p.1.2)))


lemma tieF_split (E : R.ExtLab S) (t : R.TieLab S) (p : R.NPos) :
    R.tieF S p (fun e => (R.tieLabelSplit S).symm (E, t) e.1)
        (fun e => (R.tieLabelSplit S).symm (E, t) e.1) =
      R.oldF S t p * (∏ i, R.tieInd S E t true p i) * ∏ i, R.tieInd S E t false p i := rfl

/-- `(p, i) ↦ (group of p, (i, site index of p))`. -/
def tieHolderEquiv : R.NPos × Fin R.G.d ≃ R.Grp × (Fin R.G.d × Fin R.G.d) where
  toFun q := ((q.1.1.1, q.1.2), (q.2, q.1.1.2))
  invFun q := (((q.1.1, q.2.2), q.1.2), q.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma prod_eqBit {Q : Type} [Fintype Q] {β : Q → Type} (f g : (q : Q) → β q) :
    ∏ q, eqBit (f q) (g q) = eqBit f g := by
  classical
  by_cases h : f = g
  · subst h
    simp [eqBit]
  · rw [eqBit, if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, f q ≠ g q := by
      by_contra hc
      exact h (funext fun q => by by_contra hq; exact hc ⟨q, hq⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)

lemma prod_tieInd (E : R.ExtLab S) (t : R.TieLab S) :
    ∏ p, ((∏ i, R.tieInd S E t true p i) * ∏ i, R.tieInd S E t false p i) =
      eqBit t (R.tStar S E) := by
  rw [Finset.prod_mul_distrib]
  have hc : ∀ c : Bool, ∏ p, ∏ i, R.tieInd S E t c p i =
      ∏ q : R.Grp × (Fin R.G.d × Fin R.G.d),
        eqBit (t ((c, q.1), q.2)) (R.tStar S E ((c, q.1), q.2)) := by
    intro c
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv R.tieHolderEquiv _ _ fun _ => rfl
  rw [hc true, hc false, ← prod_eqBit t (R.tStar S E)]
  have hassoc : ∏ T : R.TieGrp × (Fin R.G.d × Fin R.G.d), eqBit (t T) (R.tStar S E T) =
      ∏ c : Bool, ∏ q : R.Grp × (Fin R.G.d × Fin R.G.d),
        eqBit (t ((c, q.1), q.2)) (R.tStar S E ((c, q.1), q.2)) := by
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv (Equiv.prodAssoc _ _ _) _ _ fun _ => rfl
  rw [hassoc, Fintype.prod_bool]

lemma sum_tie (E : R.ExtLab S) :
    ∑ t : R.TieLab S, ∏ p, R.tieF S p (fun e => (R.tieLabelSplit S).symm (E, t) e.1)
        (fun e => (R.tieLabelSplit S).symm (E, t) e.1) =
      ∏ p, R.oldF S (R.tStar S E) p := by
  have h : ∀ t : R.TieLab S, ∏ p, R.tieF S p (fun e => (R.tieLabelSplit S).symm (E, t) e.1)
      (fun e => (R.tieLabelSplit S).symm (E, t) e.1) =
      (∏ p, R.oldF S t p) * eqBit t (R.tStar S E) := by
    intro t
    rw [← R.prod_tieInd S E t, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by rw [R.tieF_split, mul_assoc]
  rw [Finset.sum_congr rfl fun t _ => h t]
  classical
  simp only [eqBit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma oldLane_split (ℓ : R.G.Lane) :
    R.oldLane (R.idxEquiv (R.laneSplit ℓ).1) (R.laneSplit ℓ).2 = ℓ := by
  simp [oldLane]

lemma split_oldLane (i : Fin R.G.d) (g' : R.Lane') :
    (R.idxEquiv (R.laneSplit (R.oldLane i g')).1, (R.laneSplit (R.oldLane i g')).2) = (i, g') := by
  simp [oldLane]

/-- External labels ↔ old labels (each old wire is one segment of its external wire). -/
noncomputable def oldLabelEquiv :
    R.ExtLab S ≃ ((f : R.G.Arc) → Fin (S.b f) → ZMod 2) where
  toFun E f := labelCast S.b (congrArg (Prod.mk f.1) (R.oldLane_split f.2))
    (R.segs S f.1 (R.laneSplit f.2).2 (E (f.1, (R.laneSplit f.2).2))
      (R.idxEquiv (R.laneSplit f.2).1))
  invFun s ag := (R.segs S ag.1 ag.2).symm (fun i => s (ag.1, R.oldLane i ag.2))
  left_inv E := by
    funext ag
    have hfun : (fun i => labelCast S.b
        (congrArg (Prod.mk ag.1) (R.oldLane_split (R.oldLane i ag.2)))
        (R.segs S ag.1 (R.laneSplit (R.oldLane i ag.2)).2
          (E (ag.1, (R.laneSplit (R.oldLane i ag.2)).2))
          (R.idxEquiv (R.laneSplit (R.oldLane i ag.2)).1))) = R.segs S ag.1 ag.2 (E ag) := by
      funext i
      exact labelCast_congr (fun q : Fin R.G.d × R.Lane' => (ag.1, R.oldLane q.1 q.2)) S.b
        (fun q => R.segs S ag.1 q.2 (E (ag.1, q.2)) q.1) (R.split_oldLane i ag.2) _ rfl
    exact (congrArg (R.segs S ag.1 ag.2).symm hfun).trans
      ((R.segs S ag.1 ag.2).symm_apply_apply (E ag))
  right_inv s := by
    funext f
    exact (congrArg (fun X => labelCast S.b (congrArg (Prod.mk f.1) (R.oldLane_split f.2))
      (X (R.idxEquiv (R.laneSplit f.2).1)))
      ((R.segs S f.1 (R.laneSplit f.2).2).apply_symm_apply
        (fun i => s (f.1, R.oldLane i (R.laneSplit f.2).2)))).trans (labelCast_self S.b s _)

/-- New positions ↔ old positions. -/
noncomputable def oldPosEquiv : R.NPos ≃ R.G.Pos where
  toFun p := (p.1.1, R.oldLane p.1.2 p.2)
  invFun w := ((w.1, R.idxEquiv (R.laneSplit w.2).1), (R.laneSplit w.2).2)
  left_inv p := by
    obtain ⟨⟨x, v⟩, g'⟩ := p
    have h := R.split_oldLane v g'
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext rfl h.1) h.2
  right_inv w := by
    obtain ⟨x, ℓ⟩ := w
    exact Prod.ext rfl (R.oldLane_split ℓ)

lemma oldF_tStar (E : R.ExtLab S) (p : R.NPos) :
    R.oldF S (R.tStar S E) p =
      S.F (R.oldPosEquiv p)
        (fun h => R.oldLabelEquiv S E (R.G.outArc (R.oldPosEquiv p) h))
        (fun h => R.oldLabelEquiv S E (R.G.inArc (R.oldPosEquiv p) h)) := by
  obtain ⟨⟨x, v⟩, g'⟩ := p
  unfold oldF
  congr 1
  · funext h
    exact (labelCast_congr (fun q : Fin R.G.d × R.Lane' => ((x, h), R.oldLane q.1 q.2)) S.b
      (fun q => R.segs S (x, h) q.2 (E ((x, h), q.2)) q.1) (R.split_oldLane v g')
      (congrArg (Prod.mk (x, h)) (R.oldLane_split (R.oldLane v g'))) rfl).symm
  · funext h
    have hij : (R.idxShift (R.G.inBase x h) v, g' + R.displ' (R.G.inBase x h)) =
        (R.idxEquiv (R.laneSplit (R.oldLane v g' + R.G.displ (R.G.inBase x h))).1,
          (R.laneSplit (R.oldLane v g' + R.G.displ (R.G.inBase x h))).2) := by
      rw [R.oldLane_add, R.split_oldLane]
    exact labelCast_congr
      (fun q : Fin R.G.d × R.Lane' => (R.G.inBase x h, R.oldLane q.1 q.2)) S.b
      (fun q => R.segs S (R.G.inBase x h) q.2 (E (R.G.inBase x h, q.2)) q.1) hij
      (R.inArc_eq_inExt ((x, h), g') v)
      (congrArg (Prod.mk (R.G.inBase x h)) (R.oldLane_split _))

/-- `compression.md §6`: the tie state has the same closed value as the old lane state. -/
theorem closedValue_tieState : (R.tieState S).closedValue = S.closedValue := by
  unfold FGState.closedValue LaneState.closedValue
  rw [← Equiv.sum_comp (R.tieLabelSplit S).symm]
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun E _ => R.sum_tie S E).trans ?_
  refine Fintype.sum_equiv (R.oldLabelEquiv S) _ _ fun E => ?_
  exact Fintype.prod_equiv R.oldPosEquiv _ _ fun p => R.oldF_tStar S E p

end RestorationData

end Superlinear.CompressionBridge
