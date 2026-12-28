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
# Role Counts: Every Host Occurs `d·Q` Times as `D^*` (`compression.md §4`)

For every new base `v = (w, s)`, exactly `d·Q` piece keys `(x, h₀, j₀, q)` have their `A`
host (`card_aBase`), their `B` host (`card_bBase`), resp. their `D^*` host in layout `ℓ`
(`card_dBase`) at base `v`.

Keys are re-indexed as `(x, h₀, j₀, i)` with `i` a `CD` demand at `x` (`keyCDEquiv`). The base
of `D^*` is `(Y(x, h₀, i), j₀ + T(x, h₀, i))` (`dBase_keyCD`), so the tag `j₀` is determined
and the count is the number of `(x, h₀, i)` with `Y = w` (`count_yCD`): thick `D` (`d³`),
thin `D` (`d³`, via `h₀ ↦ h''` in layout `2`), and incoming demands (`d³`).
-/

@[expose] public section

namespace Superlinear.CompressionBridge

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

/-! ### Keys as `(x, h₀, j₀, i)` with a `CD` demand `i` -/

/-- `CD` demands at base vertex `x` (`CDIdx β` depends only on `β.1`). -/
abbrev CDAt (x : G.X) : Type := (P.ThinU x × Fin G.d) ⊕ (Σ h' : Fin G.d, P.InU x h')

/-- Keys `(x, h₀, j₀, q)` ↔ `(x, h₀, j₀, i)` through the pairing `pieceCD`. -/
noncomputable def keyCDEquiv :
    P.Key ≃ Σ x : G.X, Fin G.d × LaneTag (2 ^ P.m) × P.CDAt x where
  toFun k := ⟨k.1, k.2.1, k.2.2.1, P.pieceCD (P.pieceOf k 0).1 k.2.2.2⟩
  invFun t := (t.1, t.2.1, t.2.2.1, (P.pieceCD (t.1, t.2.1, t.2.2.1, 0)).symm t.2.2.2)
  left_inv k := by
    obtain ⟨x, h, j, q⟩ := k
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
      ((P.pieceCD (x, h, j, 0)).symm_apply_apply q)))
  right_inv t := by
    obtain ⟨x, h, j, i⟩ := t
    exact congrArg (fun i : P.CDAt x =>
        (⟨x, h, j, i⟩ : Σ x : G.X, Fin G.d × LaneTag (2 ^ P.m) × P.CDAt x))
      ((P.pieceCD (x, h, j, 0)).apply_symm_apply i)

/-! ### The base of `D^*` -/

/-- Base vertex of `D^*` for an outgoing demand `(U, h')` of a bundle `(x, h₀, ·, ·)`. -/
noncomputable def yInl (ℓ : Bool) (x : G.X) (h₀ : Fin G.d) (U : Fin (P.m + 2) → ZMod 2)
    (h' : Fin G.d) : G.X :=
  if dot (P.col (G.dst (x, h'))) (U + (P.displParts (x, h')).1) = 1 then G.dst (x, h')
  else if ℓ then
    G.dst (G.dst (x, h'), P.slotEquiv (P.slotEquiv.symm h₀ + (P.displParts (x, h')).2.1))
  else G.dst (x, h')

/-- Tag offset of `D^*` for an outgoing demand `(U, h')` of a bundle `(x, h₀, ·, ·)`. -/
noncomputable def tInl (ℓ : Bool) (x : G.X) (h₀ : Fin G.d) (U : Fin (P.m + 2) → ZMod 2)
    (h' : Fin G.d) : LaneTag (2 ^ P.m) :=
  if dot (P.col (G.dst (x, h'))) (U + (P.displParts (x, h')).1) = 1 then
    P.phi x + (P.displParts (x, h')).2.2.1
  else if ℓ then
    P.phi x + (P.displParts (x, h')).2.2.1 + P.phi (G.dst (x, h')) +
      (P.displParts (G.dst (x, h'),
        P.slotEquiv (P.slotEquiv.symm h₀ + (P.displParts (x, h')).2.1))).2.2.1
  else P.phi x + (P.displParts (x, h')).2.2.1 + P.phi (G.dst (x, h'))

/-- Base vertex of `D^*` for an incoming demand at slot `h'` of a bundle at `x`. -/
noncomputable def yInr (x : G.X) (h' : Fin G.d) : G.X := (G.inBase x h').1

/-- Tag offset of `D^*` for an incoming demand at slot `h'` of a bundle at `x`. -/
noncomputable def tInr (x : G.X) (h' : Fin G.d) : LaneTag (2 ^ P.m) :=
  P.phi x + (P.displParts (G.inBase x h')).2.2.1

lemma dOld_inl_parts (γ : P.Piece) (p : P.ThinU γ.1.1 × Fin G.d)
    (h : P.pieceCD γ.1 γ.2 = Sum.inl p) :
    (P.dOld γ).1 = G.dst (γ.1.1, p.2) ∧
      P.laneEquiv (P.dOld γ).2 = (p.1.1, P.slotEquiv.symm γ.1.2.1, γ.1.2.2.1 + P.phi γ.1.1,
        γ.1.2.2.2) + P.displParts (γ.1.1, p.2) := by
  rw [P.dOld_of_inl γ p h]
  refine ⟨rfl, ?_⟩
  change P.laneEquiv (P.cLane γ.1 p.1.1 + G.displ (γ.1.1, p.2)) = _
  rw [P.laneEquiv_add, P.laneEquiv_cLane]
  rfl

lemma dBase_inl (ℓ : Bool) (γ : P.Piece) (p : P.ThinU γ.1.1 × Fin G.d)
    (h : P.pieceCD γ.1 γ.2 = Sum.inl p) :
    P.dBase ℓ γ = (P.yInl ℓ γ.1.1 γ.1.2.1 p.1.1 p.2,
      γ.1.2.2.1 + P.tInl ℓ γ.1.1 γ.1.2.1 p.1.1 p.2) := by
  obtain ⟨h1, h2⟩ := P.dOld_inl_parts γ p h
  have hth : P.thick (P.dOld γ) ↔
      dot (P.col (G.dst (γ.1.1, p.2))) (p.1.1 + (P.displParts (γ.1.1, p.2)).1) = 1 := by
    unfold thick
    rw [h1, h2]
    rfl
  unfold dBase yInl tInl
  rw [P.dHost_eq]
  by_cases ht : dot (P.col (G.dst (γ.1.1, p.2))) (p.1.1 + (P.displParts (γ.1.1, p.2)).1) = 1
  · rw [if_pos (hth.mpr ht), if_pos ht, if_pos ht]
    simp only [thickHost, h1, h2, Prod.fst_add, Prod.snd_add, add_assoc]
  · rw [if_neg (mt hth.mp ht), if_neg ht, if_neg ht]
    cases ℓ
    · simp only [Bool.false_eq_true, ↓reduceIte, bundleA, thinBundle, h1, h2, Prod.fst_add,
        Prod.snd_add, add_assoc]
    · simp only [↓reduceIte, bundleB, thinBundle, h1, h2, Prod.fst_add, Prod.snd_add,
        add_assoc]

lemma dBase_inr (ℓ : Bool) (γ : P.Piece) (p : Σ h' : Fin G.d, P.InU γ.1.1 h')
    (h : P.pieceCD γ.1 γ.2 = Sum.inr p) :
    P.dBase ℓ γ = (yInr γ.1.1 p.1, γ.1.2.2.1 + P.tInr γ.1.1 p.1) := by
  have hd := P.dOld_of_inr γ p h
  have ht : P.thick (P.dOld γ) := by
    rw [hd]
    exact P.thick_cdArc_inr γ.1 p
  unfold dBase
  rw [P.dHost_eq, if_pos ht, hd]
  change ((G.inBase γ.1.1 p.1).1,
    (P.laneEquiv (P.cLane γ.1 p.2.1 + G.displ (G.inBase γ.1.1 p.1))).2.2.1) = _
  rw [P.laneEquiv_add, P.laneEquiv_cLane]
  simp only [yInr, tInr, displParts, Prod.fst_add, Prod.snd_add, add_assoc]

/-- Base vertex of `D^*` for `(x, h₀, ·, i)`. -/
noncomputable def yCD (ℓ : Bool) (x : G.X) (h₀ : Fin G.d) : P.CDAt x → G.X :=
  Sum.elim (fun p => P.yInl ℓ x h₀ p.1.1 p.2) (fun p => yInr x p.1)

/-- Tag offset of `D^*` for `(x, h₀, ·, i)`. -/
noncomputable def tCD (ℓ : Bool) (x : G.X) (h₀ : Fin G.d) : P.CDAt x → LaneTag (2 ^ P.m) :=
  Sum.elim (fun p => P.tInl ℓ x h₀ p.1.1 p.2) (fun p => P.tInr x p.1)

lemma dBase_keyCD (ℓ : Bool) (x : G.X) (h₀ : Fin G.d) (j₀ : LaneTag (2 ^ P.m))
    (i : P.CDAt x) :
    P.dBase ℓ (P.pieceOf (P.keyCDEquiv.symm ⟨x, h₀, j₀, i⟩) 0) =
      (P.yCD ℓ x h₀ i, j₀ + P.tCD ℓ x h₀ i) := by
  rcases i with p | p
  · exact P.dBase_inl ℓ (P.pieceOf (P.keyCDEquiv.symm ⟨x, h₀, j₀, Sum.inl p⟩) 0) p
      ((P.pieceCD (x, h₀, j₀, 0)).apply_symm_apply _)
  · exact P.dBase_inr ℓ (P.pieceOf (P.keyCDEquiv.symm ⟨x, h₀, j₀, Sum.inr p⟩) 0) p
      ((P.pieceCD (x, h₀, j₀, 0)).apply_symm_apply _)

/-! ### Counting lemmas -/

lemma sum_tag {y w : G.X} {t : LaneTag (2 ^ P.m)} (s : LaneTag (2 ^ P.m))
    (g : LaneTag (2 ^ P.m) → P.NewBase) (hg : ∀ j, g j = (y, j + t)) :
    ∑ j : LaneTag (2 ^ P.m), (if g j = (w, s) then 1 else 0 : ℕ) = if y = w then 1 else 0 := by
  by_cases hy : y = w
  · rw [if_pos hy]
    have h0 : ∀ j ∈ (Finset.univ : Finset (LaneTag (2 ^ P.m))), j ≠ s - t →
        (if g j = (w, s) then 1 else 0 : ℕ) = 0 := by
      intro j _ hj
      rw [if_neg]
      intro h
      rw [hg] at h
      exact hj (eq_sub_of_add_eq (congrArg Prod.snd h))
    rw [Finset.sum_eq_single (s - t) h0 (fun h => absurd (Finset.mem_univ _) h), if_pos]
    rw [hg, hy, sub_add_cancel]
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro h
    rw [hg] at h
    exact hy (congrArg Prod.fst h)

lemma sum_ind (w : G.X) : ∑ y : G.X, (if y = w then 1 else 0 : ℕ) = 1 := by
  simp

lemma sum_dst_pair (F : G.X → ℕ) :
    ∑ x : G.X, ∑ h' : Fin G.d, F (G.dst (x, h')) = G.d * ∑ y, F y := by
  refine (Fintype.sum_prod_type' (fun x h' => F (G.dst (x, h')))).symm.trans ?_
  refine (Equiv.sum_comp (Equiv.ofBijective _ G.inBij) (fun b : G.X × Fin G.d => F b.1)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.mul_sum]

lemma sum_inBase_pair (F : G.BaseArc → ℕ) :
    ∑ x : G.X, ∑ h' : Fin G.d, F (G.inBase x h') = ∑ a, F a :=
  (Fintype.sum_prod_type' (fun x h' => F (G.inBase x h'))).symm.trans
    (Equiv.sum_comp (Equiv.ofBijective _ G.inBij).symm F)

lemma sum_dst_ind (w : G.X) :
    ∑ x : G.X, ∑ h' : Fin G.d, (if G.dst (x, h') = w then 1 else 0 : ℕ) = G.d := by
  refine (sum_dst_pair (fun y => if y = w then 1 else 0)).trans ?_
  rw [sum_ind w, mul_one]

lemma sum_dst_dst (w : G.X) :
    ∑ x : G.X, ∑ h' : Fin G.d, ∑ h'' : Fin G.d,
      (if G.dst (G.dst (x, h'), h'') = w then 1 else 0 : ℕ) = G.d * G.d := by
  refine (sum_dst_pair (fun y => ∑ h'' : Fin G.d, if G.dst (y, h'') = w then 1 else 0)).trans
    ?_
  rw [sum_dst_ind w]

lemma sum_src_ind (w : G.X) :
    ∑ x : G.X, ∑ h' : Fin G.d, (if (G.inBase x h').1 = w then 1 else 0 : ℕ) = G.d := by
  refine (sum_inBase_pair (fun a => if a.1 = w then 1 else 0)).trans ?_
  refine (Fintype.sum_prod_type' (fun (x : G.X) (_ : Fin G.d) => if x = w then 1 else 0)).trans
    ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
  rw [sum_ind w, mul_one]

lemma card_thinU' (x : G.X) : Fintype.card (P.ThinU x) = 2 * 2 ^ P.m := by
  have h := P.card_thinU x
  rw [show (2 : ℕ) ^ (P.m + 2) = 4 * 2 ^ P.m by ring] at h
  omega

lemma sum_thinU_ite (x y : G.X) (hxy : P.col x ≠ P.col y) (c : Fin (P.m + 2) → ZMod 2)
    (a b : ℕ) :
    ∑ U : P.ThinU x, (if dot (P.col y) (U.1 + c) = 1 then a else b) =
      2 ^ P.m * a + 2 ^ P.m * b := by
  classical
  have h1 : (Finset.univ.filter fun U : P.ThinU x => dot (P.col y) (U.1 + c) = 1).card =
      2 ^ P.m := by
    have h := lane_type_pair_count (P.col x) (P.col y) c (P.col_ne x) (P.col_ne y) hxy 0 1
    rw [show P.m + 2 - 2 = P.m by omega] at h
    rw [← h]
    refine Finset.card_bij (fun U _ => U.1) (fun U hU => ?_)
      (fun U₁ _ U₂ _ h => Subtype.ext h) (fun u hu => ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.2, (Finset.mem_filter.mp hU).2⟩
    · obtain ⟨_, hu0, hu1⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u, hu0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩, rfl⟩
  have h2 : (Finset.univ.filter fun U : P.ThinU x => ¬ dot (P.col y) (U.1 + c) = 1).card =
      2 ^ P.m := by
    have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun U : P.ThinU x => dot (P.col y) (U.1 + c) = 1)
    rw [Finset.card_univ, h1, P.card_thinU'] at hs
    omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, h1, h2]

lemma yInl_false (x : G.X) (h₀ : Fin G.d) (U : Fin (P.m + 2) → ZMod 2) (h' : Fin G.d) :
    P.yInl false x h₀ U h' = G.dst (x, h') := by
  unfold yInl
  split_ifs <;> first | rfl | contradiction

lemma sum_h0_yInl (x : G.X) (h' : Fin G.d) (U : Fin (P.m + 2) → ZMod 2) (w : G.X) :
    ∑ h₀ : Fin G.d, (if P.yInl true x h₀ U h' = w then 1 else 0 : ℕ) =
      if dot (P.col (G.dst (x, h'))) (U + (P.displParts (x, h')).1) = 1 then
        G.d * (if G.dst (x, h') = w then 1 else 0)
      else ∑ h'' : Fin G.d, if G.dst (G.dst (x, h'), h'') = w then 1 else 0 := by
  by_cases ht : dot (P.col (G.dst (x, h'))) (U + (P.displParts (x, h')).1) = 1
  · simp only [yInl, if_pos ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  · simp only [yInl, if_neg ht, ↓reduceIte]
    exact Equiv.sum_comp ((P.slotEquiv.symm.trans
        (Equiv.addRight (P.displParts (x, h')).2.1)).trans P.slotEquiv)
      (fun h'' => if G.dst (G.dst (x, h'), h'') = w then 1 else 0)

lemma count_inl (ℓ : Bool) (w : G.X) :
    ∑ x : G.X, ∑ h₀ : Fin G.d, ∑ p : P.ThinU x × Fin G.d,
      (if P.yInl ℓ x h₀ p.1.1 p.2 = w then 1 else 0 : ℕ) = 2 * (G.d * (G.d * 2 ^ P.m)) := by
  cases ℓ
  · have hx : ∀ x : G.X, ∑ h₀ : Fin G.d, ∑ p : P.ThinU x × Fin G.d,
        (if P.yInl false x h₀ p.1.1 p.2 = w then 1 else 0 : ℕ) =
          G.d * (2 * 2 ^ P.m * ∑ h' : Fin G.d, if G.dst (x, h') = w then 1 else 0) := by
      intro x
      have hU : ∀ h₀ : Fin G.d, ∑ p : P.ThinU x × Fin G.d,
          (if P.yInl false x h₀ p.1.1 p.2 = w then 1 else 0 : ℕ) =
            2 * 2 ^ P.m * ∑ h' : Fin G.d, if G.dst (x, h') = w then 1 else 0 := by
        intro h₀
        rw [Fintype.sum_prod_type_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [Finset.sum_const_nat (m := if G.dst (x, h') = w then 1 else 0)
          fun U _ => by rw [P.yInl_false], Finset.card_univ, P.card_thinU']
      rw [Finset.sum_const_nat fun h₀ _ => hU h₀, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun x _ => hx x, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_dst_ind w]
    ring
  · have hx : ∀ x : G.X, ∑ h₀ : Fin G.d, ∑ p : P.ThinU x × Fin G.d,
        (if P.yInl true x h₀ p.1.1 p.2 = w then 1 else 0 : ℕ) =
          ∑ h' : Fin G.d, (2 ^ P.m * (G.d * if G.dst (x, h') = w then 1 else 0) +
            2 ^ P.m * ∑ h'' : Fin G.d, if G.dst (G.dst (x, h'), h'') = w then 1 else 0) := by
      intro x
      rw [Finset.sum_comm, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun h' _ => ?_
      rw [← P.sum_thinU_ite x (G.dst (x, h')) (P.col_adj (x, h')).symm
        (P.displParts (x, h')).1]
      exact Finset.sum_congr rfl fun U _ => P.sum_h0_yInl x h' U.1 w
    rw [Finset.sum_congr rfl fun x _ => hx x]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_dst_ind w, sum_dst_dst w]
    ring

lemma count_inr (w : G.X) :
    ∑ x : G.X, ∑ _h₀ : Fin G.d, ∑ p : (Σ h' : Fin G.d, P.InU x h'),
      (if yInr x p.1 = w then 1 else 0 : ℕ) = G.d * (G.d * 2 ^ P.m) := by
  have hx : ∀ x : G.X, ∑ p : (Σ h' : Fin G.d, P.InU x h'),
      (if yInr x p.1 = w then 1 else 0 : ℕ) =
        ∑ h' : Fin G.d, 2 ^ P.m * (if (G.inBase x h').1 = w then 1 else 0) := by
    intro x
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun h' _ => ?_
    refine (Finset.sum_const_nat (m := if (G.inBase x h').1 = w then 1 else 0)
      fun U _ => rfl).trans ?_
    rw [Finset.card_univ, P.card_inU]
  simp only [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum]
  rw [sum_src_ind w]
  ring

/-- Number of `(x, h₀, i)` with `D^*` at base vertex `w`: `d·Q`. -/
lemma count_yCD (ℓ : Bool) (w : G.X) :
    ∑ x : G.X, ∑ h₀ : Fin G.d, ∑ i : P.CDAt x, (if P.yCD ℓ x h₀ i = w then 1 else 0 : ℕ) =
      G.d * lanePackQ (2 ^ P.m) := by
  have hsplit : ∀ (x : G.X) (h₀ : Fin G.d),
      ∑ i : P.CDAt x, (if P.yCD ℓ x h₀ i = w then 1 else 0 : ℕ) =
        ∑ p : P.ThinU x × Fin G.d, (if P.yInl ℓ x h₀ p.1.1 p.2 = w then 1 else 0) +
        ∑ p : (Σ h' : Fin G.d, P.InU x h'), (if yInr x p.1 = w then 1 else 0) :=
    fun x h₀ => Fintype.sum_sum_type _
  simp only [hsplit, Finset.sum_add_distrib, P.count_inl, P.count_inr]
  rw [lanePackQ_eq, ← P.hd]
  ring

/-! ### Role counts -/

lemma aBase_pieceOf (k : P.Key) (r : Fin P.L' → ZMod 2) :
    P.aBase (P.pieceOf k r) = (k.1, k.2.2.1) :=
  rfl

lemma bBase_pieceOf (k : P.Key) (r : Fin P.L' → ZMod 2) :
    P.bBase (P.pieceOf k r) =
      (G.dst (k.1, k.2.1), k.2.2.1 + (P.displParts (k.1, k.2.1)).2.2.1) :=
  rfl

/-- Exactly `d·Q` keys have `A` at new base `v`. -/
theorem card_aBase (v : P.NewBase) :
    Fintype.card {k : P.Key // P.aBase (P.pieceOf k 0) = v} = G.d * lanePackQ (2 ^ P.m) := by
  obtain ⟨w, s⟩ := v
  rw [Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  have hj : ∀ (x : G.X) (h₀ : Fin G.d) (q : Fin (lanePackQ (2 ^ P.m))),
      ∑ j : LaneTag (2 ^ P.m),
        (if P.aBase (P.pieceOf (x, h₀, j, q) 0) = (w, s) then 1 else 0 : ℕ) =
          if x = w then 1 else 0 := fun x h₀ q =>
    P.sum_tag s (fun j => P.aBase (P.pieceOf (x, h₀, j, q) 0))
      fun j => congrArg (Prod.mk x) (add_zero j).symm
  have hjq : ∀ (x : G.X) (h₀ : Fin G.d), ∑ j : LaneTag (2 ^ P.m),
      ∑ q : Fin (lanePackQ (2 ^ P.m)),
        (if P.aBase (P.pieceOf (x, h₀, j, q) 0) = (w, s) then 1 else 0 : ℕ) =
          lanePackQ (2 ^ P.m) * if x = w then 1 else 0 := fun x h₀ => by
    rw [Finset.sum_comm]
    simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [hjq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum]
  rw [sum_ind w]
  ring

/-- Exactly `d·Q` keys have `B` at new base `v`. -/
theorem card_bBase (v : P.NewBase) :
    Fintype.card {k : P.Key // P.bBase (P.pieceOf k 0) = v} = G.d * lanePackQ (2 ^ P.m) := by
  obtain ⟨w, s⟩ := v
  rw [Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  have hj : ∀ (x : G.X) (h₀ : Fin G.d) (q : Fin (lanePackQ (2 ^ P.m))),
      ∑ j : LaneTag (2 ^ P.m),
        (if P.bBase (P.pieceOf (x, h₀, j, q) 0) = (w, s) then 1 else 0 : ℕ) =
          if G.dst (x, h₀) = w then 1 else 0 := fun x h₀ q =>
    P.sum_tag (t := (P.displParts (x, h₀)).2.2.1) s
      (fun j => P.bBase (P.pieceOf (x, h₀, j, q) 0)) fun j => P.bBase_pieceOf (x, h₀, j, q) 0
  have hjq : ∀ (x : G.X) (h₀ : Fin G.d), ∑ j : LaneTag (2 ^ P.m),
      ∑ q : Fin (lanePackQ (2 ^ P.m)),
        (if P.bBase (P.pieceOf (x, h₀, j, q) 0) = (w, s) then 1 else 0 : ℕ) =
          lanePackQ (2 ^ P.m) * if G.dst (x, h₀) = w then 1 else 0 := fun x h₀ => by
    rw [Finset.sum_comm]
    simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [hjq, ← Finset.mul_sum]
  rw [sum_dst_ind w]
  ring

/-- Exactly `d·Q` keys have `D^*` (layout `ℓ`) at new base `v` (`compression.md §4`). -/
theorem card_dBase (ℓ : Bool) (v : P.NewBase) :
    Fintype.card {k : P.Key // P.dBase ℓ (P.pieceOf k 0) = v} =
      G.d * lanePackQ (2 ^ P.m) := by
  obtain ⟨w, s⟩ := v
  rw [Fintype.card_subtype, Finset.card_filter, ← Equiv.sum_comp P.keyCDEquiv.symm,
    Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  rw [← P.count_yCD ℓ w]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₀ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => P.sum_tag s _ fun j => P.dBase_keyCD ℓ x h₀ j i

end LanePackSetup

end Superlinear.CompressionBridge
