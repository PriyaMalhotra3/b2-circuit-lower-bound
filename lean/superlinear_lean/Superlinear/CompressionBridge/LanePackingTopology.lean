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

public import Superlinear.CompressionBridge.LanePackingPhi
public import Superlinear.CompressionBridge.LanePackingRoleCount

/-!
# Packed Lane Graph: Parallel Arcs, Padding, Tag Offsets, Role Counts (`compression.md §§4–5`)

* `(3)`: the new degree `lanePackDPrime m` (least power of `2` with `992 K d ≤ d'`), survivor
  types `survSet ℓ`, parallel-arc counts `lPar m e = ⌊q_e d'/(K d)⌋` with
  `1 ≤ l_e`, `(1 - 1/128) q_e d'/(K d) ≤ l_e ≤ q_e d'/(K d)`, `d Q ∑_{surv} l_e ≤ d'`, and the
  padding count `padCount ℓ = d' - d Q ∑_{surv} l_e`.
* `(4)`: the packed lane base graph `packedGraphOf hφ hc ℓ` (base `NewBase`, lanes `F₂^{L'}`,
  degree `d'`): one base arc per (piece key, survivor type, part) between the role-host bases,
  with displacement the difference of role-host lanes, plus `padCount ℓ` zero-displacement
  padding arcs per base `(x, j) → (x, j + tagStep)`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### (3) New degree and parallel-arc counts -/

/-- New degree `d'`: least power of `2` with `992 K d ≤ d'` (`ζ = 1/128`, `min q_e = 4/31`). -/
def lanePackDPrime (m : ℕ) : ℕ := 2 ^ Nat.clog 2 (992 * lanePackBigK (2 ^ m) * 2 ^ m)

lemma lanePackDPrime_ge (m : ℕ) : 992 * lanePackBigK (2 ^ m) * 2 ^ m ≤ lanePackDPrime m :=
  Nat.le_pow_clog (by norm_num) _

lemma lanePackDPrime_isPow (m : ℕ) : ∃ j : ℕ, lanePackDPrime m = 2 ^ j :=
  ⟨_, rfl⟩

/-- Surviving six-site supply types: layout 1 (`false`) keeps `S₂ = {BC, BN, CN, DM}`, layout 2
(`true`) keeps `S₁ = {AC, AM, CM, DN}` (`compression.md §5`). -/
def survSet (ℓ : Bool) : Finset (Fin 8) := if ℓ then {0, 2, 4, 7} else {1, 3, 5, 6}

/-- Ratio `p / p' = d' / (K d)`. -/
noncomputable def lanePackRatio (m : ℕ) : ℝ :=
  (lanePackDPrime m : ℝ) / ((lanePackBigK (2 ^ m) * 2 ^ m : ℕ) : ℝ)

/-- Parallel arcs per surviving occurrence of type `e`: `l_e = ⌊q_e d' / (K d)⌋`. -/
noncomputable def lPar (m : ℕ) (e : Fin 8) : ℕ := ⌊six_site_net.q e * lanePackRatio m⌋₊

lemma lanePackKd_pos (m : ℕ) : (0 : ℝ) < ((lanePackBigK (2 ^ m) * 2 ^ m : ℕ) : ℝ) := by
  have : 0 < lanePackBigK (2 ^ m) * 2 ^ m := by
    rw [lanePackBigK_eq]
    positivity
  exact_mod_cast this

lemma lanePackRatio_ge (m : ℕ) : 992 ≤ lanePackRatio m := by
  unfold lanePackRatio
  rw [le_div_iff₀ (lanePackKd_pos m)]
  have h : ((992 * lanePackBigK (2 ^ m) * 2 ^ m : ℕ) : ℝ) ≤ lanePackDPrime m := by
    exact_mod_cast lanePackDPrime_ge m
  push_cast at h ⊢
  linarith

/-- Six-site supply masses as a vector on `Fin 8`. -/
noncomputable def sixQ : Fin 8 → ℝ :=
  ![(16 / 31) * (1 / 2), (16 / 31) * (1 / 2), (16 / 31) * (1 / 4), (16 / 31) * (1 / 4),
    (16 / 31) * (5 / 6), (16 / 31) * (5 / 6), (16 / 31) * 1, (16 / 31) * 1]

lemma six_q (e : Fin 8) : six_site_net.q e = sixQ e :=
  rfl

lemma six_site_q_ge (e : Fin 8) : (4 / 31 : ℝ) ≤ six_site_net.q e := by
  rw [six_q]
  fin_cases e <;> norm_num [sixQ]

lemma lPar_arg_ge (m : ℕ) (e : Fin 8) : 128 ≤ six_site_net.q e * lanePackRatio m := by
  have h1 := six_site_q_ge e
  have h2 := lanePackRatio_ge m
  nlinarith

lemma lPar_pos (m : ℕ) (e : Fin 8) : 1 ≤ lPar m e :=
  Nat.le_floor (by have := lPar_arg_ge m e; push_cast; linarith)

lemma lPar_le (m : ℕ) (e : Fin 8) : (lPar m e : ℝ) ≤ six_site_net.q e * lanePackRatio m :=
  Nat.floor_le (by have := lPar_arg_ge m e; linarith)

/-- `l_e p' ≥ (1 - ζ) p q_e` with `ζ = 1/128`. -/
lemma lPar_ge (m : ℕ) (e : Fin 8) :
    (1 - 1 / 128 : ℝ) * (six_site_net.q e * lanePackRatio m) ≤ lPar m e := by
  have h1 := Nat.lt_floor_add_one (six_site_net.q e * lanePackRatio m)
  have h2 := lPar_arg_ge m e
  unfold lPar
  linarith

lemma sum_q_survSet (ℓ : Bool) : ∑ e ∈ survSet ℓ, six_site_net.q e = 4 / 3 := by
  rw [Finset.sum_congr rfl fun e _ => six_q e]
  cases ℓ <;> simp [survSet, sixQ, Finset.sum_insert] <;> norm_num

/-- Surviving parallel arcs fit: `d Q ∑_{e surv} l_e ≤ d'` (`compression.md §5`). -/
lemma sum_lPar_le (m : ℕ) (ℓ : Bool) :
    2 ^ m * lanePackQ (2 ^ m) * ∑ e ∈ survSet ℓ, lPar m e ≤ lanePackDPrime m := by
  have hsum : (∑ e ∈ survSet ℓ, (lPar m e : ℝ)) ≤ 4 / 3 * lanePackRatio m := by
    calc (∑ e ∈ survSet ℓ, (lPar m e : ℝ))
        ≤ ∑ e ∈ survSet ℓ, six_site_net.q e * lanePackRatio m :=
          Finset.sum_le_sum fun e _ => lPar_le m e
      _ = (∑ e ∈ survSet ℓ, six_site_net.q e) * lanePackRatio m := (Finset.sum_mul _ _ _).symm
      _ = 4 / 3 * lanePackRatio m := by rw [sum_q_survSet]
  have hD : (0 : ℝ) < 2 ^ m := by positivity
  have key : (2 : ℝ) ^ m * (lanePackQ (2 ^ m) : ℝ) * (4 / 3 * lanePackRatio m) =
      lanePackDPrime m := by
    unfold lanePackRatio
    rw [lanePackQ_eq, lanePackBigK_eq]
    push_cast
    field_simp
  have hQ : (0 : ℝ) ≤ (2 : ℝ) ^ m * (lanePackQ (2 ^ m) : ℝ) := by positivity
  have h : ((2 ^ m * lanePackQ (2 ^ m) * ∑ e ∈ survSet ℓ, lPar m e : ℕ) : ℝ) ≤
      lanePackDPrime m := by
    push_cast
    calc (2 : ℝ) ^ m * (lanePackQ (2 ^ m) : ℝ) * ∑ e ∈ survSet ℓ, (lPar m e : ℝ)
        ≤ (2 : ℝ) ^ m * (lanePackQ (2 ^ m) : ℝ) * (4 / 3 * lanePackRatio m) :=
          mul_le_mul_of_nonneg_left hsum hQ
      _ = lanePackDPrime m := key
  exact_mod_cast h

/-! ### Counting lemma for keyed parallel families plus padding -/

/-- Fibres of `Sum.elim`. -/
def subtypeSumElimEquiv {A₁ A₂ V : Type} (f₁ : A₁ → V) (f₂ : A₂ → V) (v : V) :
    {a : A₁ ⊕ A₂ // Sum.elim f₁ f₂ a = v} ≃ {x // f₁ x = v} ⊕ {z // f₂ z = v} where
  toFun a := match a with
    | ⟨Sum.inl x, h⟩ => Sum.inl ⟨x, h⟩
    | ⟨Sum.inr z, h⟩ => Sum.inr ⟨z, h⟩
  invFun b := match b with
    | Sum.inl x => ⟨Sum.inl x.1, x.2⟩
    | Sum.inr z => ⟨Sum.inr z.1, z.2⟩
  left_inv a := by
    rcases a with ⟨x | z, h⟩ <;> rfl
  right_inv b := by
    rcases b with x | z <;> rfl

/-- Fibres of a keyed family `(k, t, j) ↦ rb k t`. -/
def keyedFiberEquiv {K X V : Type} {Y : X → Type} (rb : K → X → V) (v : V) :
    {x : K × Σ t : X, Y t // rb x.1 x.2.1 = v} ≃ Σ t : X, {k : K // rb k t = v} × Y t where
  toFun x := ⟨x.1.2.1, (⟨x.1.1, x.2⟩, x.1.2.2)⟩
  invFun y := ⟨(y.2.1.1, ⟨y.1, y.2.2⟩), y.2.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Fibres of the padding arcs under a bijection of bases. -/
def padFiberEquiv {V : Type} (pad : ℕ) (pf : V ≃ V) (v : V) :
    {z : V × Fin pad // pf z.1 = v} ≃ Fin pad where
  toFun z := z.1.2
  invFun n := ⟨(pf.symm v, n), pf.apply_symm_apply v⟩
  left_inv z := by
    rcases z with ⟨⟨w, n⟩, h⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    change pf.symm v = w
    rw [← h, Equiv.symm_apply_apply]
  right_inv _ := rfl

lemma card_keyed_arcs {K V : Type} [Fintype K] [Fintype V] [DecidableEq V]
    {T : Finset (Fin 8)} (l : Fin 8 → ℕ) (pad c : ℕ) (rb : K → Fin 8 → V) (pf : V ≃ V)
    (hc : ∀ t ∈ T, ∀ v, Fintype.card {k : K // rb k t = v} = c) (v : V) :
    Fintype.card {a : (K × Σ t : {t // t ∈ T}, Fin (l t.1)) ⊕ (V × Fin pad) //
      Sum.elim (fun x => rb x.1 x.2.1.1) (fun z => pf z.1) a = v} =
      c * ∑ t ∈ T, l t + pad := by
  classical
  rw [Fintype.card_congr (subtypeSumElimEquiv _ _ v), Fintype.card_sum,
    Fintype.card_congr (padFiberEquiv pad pf v), Fintype.card_fin]
  congr 1
  rw [Fintype.card_congr (keyedFiberEquiv (Y := fun t : {t // t ∈ T} => Fin (l t.1))
    (fun k t => rb k t.1) v), Fintype.card_sigma]
  have h : ∀ t : {t // t ∈ T},
      Fintype.card ({k : K // rb k t.1 = v} × Fin (l t.1)) = c * l t.1 := fun t => by
    rw [Fintype.card_prod, Fintype.card_fin, hc t.1 t.2 v]
  simp only [h]
  rw [Finset.sum_coe_sort T (fun t => c * l t), Finset.mul_sum]

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

/-! ### (4) The packed lane base graph -/

/-- Source site of six-site supply edge `t` (`= six_site_net.supSrc t`). -/
def sSrc : Fin 8 → Fin 6 := ![0, 1, 0, 1, 2, 2, 3, 3]

/-- Destination site of six-site supply edge `t` (`= six_site_net.supDst t`). -/
def sDst : Fin 8 → Fin 6 := ![2, 2, 4, 5, 4, 5, 4, 5]

lemma six_supSrc (t : Fin 8) : six_site_net.supSrc t = sSrc t :=
  rfl

lemma six_supDst (t : Fin 8) : six_site_net.supDst t = sDst t :=
  rfl

/-- Surviving supply types of layout `ℓ`. -/
abbrev SurvType (ℓ : Bool) : Type := {e : Fin 8 // e ∈ survSet ℓ}

/-- Padding arcs per new base: `d' - d Q ∑_{surv} l_e`. -/
noncomputable def padCount (ℓ : Bool) : ℕ :=
  lanePackDPrime P.m - G.d * lanePackQ (2 ^ P.m) * ∑ e ∈ survSet ℓ, lPar P.m e

lemma sum_lPar_add_padCount (ℓ : Bool) :
    G.d * lanePackQ (2 ^ P.m) * ∑ e ∈ survSet ℓ, lPar P.m e + P.padCount ℓ =
      lanePackDPrime P.m := by
  have h := sum_lPar_le P.m ℓ
  have e1 : G.d * lanePackQ (2 ^ P.m) = 2 ^ P.m * lanePackQ (2 ^ P.m) := by rw [P.hd]
  unfold padCount
  rw [e1]
  omega

/-- Base arcs of the packed graph: (piece key, survivor type, part) and padding. -/
abbrev PackBaseArc (ℓ : Bool) : Type :=
  (P.Key × Σ e : SurvType ℓ, Fin (lPar P.m e.1)) ⊕ (P.NewBase × Fin (P.padCount ℓ))

/-- New base of site `v` of the piece with key `k` (any remaining lane) in layout `ℓ`. -/
noncomputable def roleBase (ℓ : Bool) (k : P.Key) (v : Fin 6) : P.NewBase :=
  (P.roleHost ℓ (P.pieceOf k 0) v).1

/-- Remaining-lane offset of site `v` of the piece with key `k` in layout `ℓ`. -/
noncomputable def roleOff (ℓ : Bool) (k : P.Key) (v : Fin 6) : Fin P.L' → ZMod 2 :=
  (P.roleHost ℓ (P.pieceOf k 0) v).2

lemma roleHost_eq_roleBase (ℓ : Bool) (k : P.Key) (r : Fin P.L' → ZMod 2) (v : Fin 6) :
    P.roleHost ℓ (P.pieceOf k r) v = (P.roleBase ℓ k v, P.roleOff ℓ k v + r) :=
  P.roleHost_pieceOf ℓ k r v

/-- Every role base is hit by exactly `d Q` keys (from `card_aBase/bBase/dBase`). -/
def RoleCounts : Prop :=
  ∀ (ℓ : Bool) (s : Fin 6) (v : P.NewBase),
    Fintype.card {k : P.Key // P.roleBase ℓ k s = v} = G.d * lanePackQ (2 ^ P.m)

/-- Each entry of the role-host vector is uniformly `a`, `b` or `c`. -/
lemma roleVec_choice (ℓ : Bool) (s : Fin 6) :
    (∀ (α : Type) (a b c : α), (![a, b, if ℓ then b else a, c, if ℓ then c else a,
      if ℓ then b else c] : Fin 6 → α) s = a) ∨
    (∀ (α : Type) (a b c : α), (![a, b, if ℓ then b else a, c, if ℓ then c else a,
      if ℓ then b else c] : Fin 6 → α) s = b) ∨
    (∀ (α : Type) (a b c : α), (![a, b, if ℓ then b else a, c, if ℓ then c else a,
      if ℓ then b else c] : Fin 6 → α) s = c) := by
  cases ℓ <;> fin_cases s <;>
    first
    | exact Or.inl fun _ _ _ _ => rfl
    | exact Or.inr (Or.inl fun _ _ _ _ => rfl)
    | exact Or.inr (Or.inr fun _ _ _ _ => rfl)

/-- Role counts hold for every packing setup (`card_aBase`, `card_bBase`, `card_dBase`). -/
theorem roleCounts : P.RoleCounts := by
  intro ℓ s v
  have hv : ∀ k : P.Key, P.roleBase ℓ k s =
      ((![P.bundleA (P.pieceOf k 0).1, P.bundleB (P.pieceOf k 0).1,
        if ℓ then P.bundleB (P.pieceOf k 0).1 else P.bundleA (P.pieceOf k 0).1,
        P.dHost ℓ (P.pieceOf k 0),
        if ℓ then P.dHost ℓ (P.pieceOf k 0) else P.bundleA (P.pieceOf k 0).1,
        if ℓ then P.bundleB (P.pieceOf k 0).1 else P.dHost ℓ (P.pieceOf k 0)] :
          Fin 6 → P.NewPos) s).1 := fun _ => rfl
  rcases roleVec_choice ℓ s with h | h | h
  · rw [← P.card_aBase v]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun k => ?_)
    have e1 : P.roleBase ℓ k s = P.aBase (P.pieceOf k 0) :=
      (hv k).trans (congrArg (fun w : P.NewPos => w.1) (h _ _ _ _))
    rw [e1]
  · rw [← P.card_bBase v]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun k => ?_)
    have e1 : P.roleBase ℓ k s = P.bBase (P.pieceOf k 0) :=
      (hv k).trans (congrArg (fun w : P.NewPos => w.1) (h _ _ _ _))
    rw [e1]
  · rw [← P.card_dBase ℓ v]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun k => ?_)
    have e1 : P.roleBase ℓ k s = P.dBase ℓ (P.pieceOf k 0) :=
      (hv k).trans (congrArg (fun w : P.NewPos => w.1) (h _ _ _ _))
    rw [e1]

lemma one_lt_lanePackJ : 1 < lanePackJ (2 ^ P.m) := by
  have h := lanePackJ_gt (2 ^ P.m)
  have h1 : 1 ≤ 2 ^ P.m := Nat.one_le_two_pow
  have h2 : 1 ≤ lanePackTagBound (2 ^ P.m) := by
    unfold lanePackTagBound
    have : 1 ≤ (2 ^ P.m + 1) + (2 ^ P.m + 1) ^ 2 := by omega
    have h3 : 1 ≤ 2 * 2 ^ P.m := by omega
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  omega

/-- A fixed nonzero tag: padding arcs go from tag `j` to `j + tagStep`. -/
noncomputable def tagStep : LaneTag (2 ^ P.m) :=
  Classical.choose (Fintype.exists_ne_of_one_lt_card
    (by rw [laneTag_card]; exact P.one_lt_lanePackJ) (0 : LaneTag (2 ^ P.m)))

lemma tagStep_ne : P.tagStep ≠ 0 :=
  Classical.choose_spec (Fintype.exists_ne_of_one_lt_card
    (by rw [laneTag_card]; exact P.one_lt_lanePackJ) (0 : LaneTag (2 ^ P.m)))

/-- Padding target map `(x, j) ↦ (x, j + tagStep)`. -/
noncomputable def tagShift : P.NewBase ≃ P.NewBase :=
  (Equiv.refl G.X).prodCongr (Equiv.addRight P.tagStep)

/-- Source base of a packed base arc. -/
noncomputable def packSrc (ℓ : Bool) : P.PackBaseArc ℓ → P.NewBase :=
  Sum.elim (fun x => P.roleBase ℓ x.1 (sSrc x.2.1.1)) (fun z => (Equiv.refl _) z.1)

/-- Destination base of a packed base arc. -/
noncomputable def packDst (ℓ : Bool) : P.PackBaseArc ℓ → P.NewBase :=
  Sum.elim (fun x => P.roleBase ℓ x.1 (sDst x.2.1.1)) (fun z => P.tagShift z.1)

/-- Lane displacement of a packed base arc (difference of role-host lanes; `0` on padding). -/
noncomputable def packDispl (ℓ : Bool) : P.PackBaseArc ℓ → Fin P.L' → ZMod 2 :=
  Sum.elim (fun x => P.roleOff ℓ x.1 (sDst x.2.1.1) - P.roleOff ℓ x.1 (sSrc x.2.1.1))
    (fun _ => 0)

lemma card_packSrc (hc : P.RoleCounts) (ℓ : Bool) (v : P.NewBase) :
    Fintype.card {a : P.PackBaseArc ℓ // P.packSrc ℓ a = v} = lanePackDPrime P.m := by
  rw [← P.sum_lPar_add_padCount ℓ]
  exact card_keyed_arcs (lPar P.m) (P.padCount ℓ) _ (fun k t => P.roleBase ℓ k (sSrc t))
    (Equiv.refl _) (fun t _ v => hc ℓ (sSrc t) v) v

lemma card_packDst (hc : P.RoleCounts) (ℓ : Bool) (v : P.NewBase) :
    Fintype.card {a : P.PackBaseArc ℓ // P.packDst ℓ a = v} = lanePackDPrime P.m := by
  rw [← P.sum_lPar_add_padCount ℓ]
  exact card_keyed_arcs (lPar P.m) (P.padCount ℓ) _ (fun k t => P.roleBase ℓ k (sDst t))
    P.tagShift (fun t _ v => hc ℓ (sDst t) v) v

/-- Under `PhiGood`, the two role hosts of every surviving supply type have distinct bases. -/
lemma roleHost_surv_base_ne (hφ : P.PhiGood) (ℓ : Bool) (γ : P.Piece) (t : Fin 8)
    (ht : t ∈ survSet ℓ) : (P.roleHost ℓ γ (sDst t)).1 ≠ (P.roleHost ℓ γ (sSrc t)).1 := by
  have hA := P.aBase_ne_bBase γ
  obtain ⟨hAD, hBD⟩ := hφ ℓ γ
  cases ℓ <;> fin_cases t <;> simp only [survSet] at ht <;>
    first
    | exact absurd ht (by decide)
    | exact hA
    | exact fun h => hA h.symm
    | exact hAD
    | exact fun h => hAD h.symm
    | exact hBD
    | exact fun h => hBD h.symm

lemma packDst_ne_packSrc (hφ : P.PhiGood) (ℓ : Bool) (a : P.PackBaseArc ℓ) :
    P.packDst ℓ a ≠ P.packSrc ℓ a := by
  rcases a with ⟨k, ⟨t, ht⟩, j⟩ | ⟨v, n⟩
  · exact P.roleHost_surv_base_ne hφ ℓ (P.pieceOf k 0) t ht
  · intro h
    have h2 : v.2 + P.tagStep = v.2 := congrArg Prod.snd h
    exact P.tagStep_ne (by simpa using h2)

/-- The packed lane base graph in layout `ℓ` (`compression.md §5`): base `X × Tag`, lanes
`F₂^{L'}`, degree `d'`. -/
noncomputable def packedGraphOf (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) :
    LaneBaseGraph :=
  LaneBaseGraph.ofArcs (P.packSrc ℓ) (P.packDst ℓ) (lanePackDPrime P.m) P.L' (P.packDispl ℓ)
    (P.card_packSrc hc ℓ) (P.card_packDst hc ℓ) (P.packDst_ne_packSrc hφ ℓ)

/-- Actual arcs of the packed graph ↔ base arcs × remaining lanes. -/
noncomputable def packedArcEquiv (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) :
    P.PackBaseArc ℓ × (Fin P.L' → ZMod 2) ≃ (P.packedGraphOf hφ hc ℓ).Arc :=
  ofArcsArcEquiv (P.packSrc ℓ) (P.packDst ℓ) (lanePackDPrime P.m) P.L' (P.packDispl ℓ)
    (P.card_packSrc hc ℓ) (P.card_packDst hc ℓ) (P.packDst_ne_packSrc hφ ℓ)

lemma packed_arcSrc (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) (a : P.PackBaseArc ℓ)
    (g : Fin P.L' → ZMod 2) :
    (P.packedGraphOf hφ hc ℓ).arcSrc (P.packedArcEquiv hφ hc ℓ (a, g)) = (P.packSrc ℓ a, g) :=
  rfl

lemma packed_arcDst (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) (a : P.PackBaseArc ℓ)
    (g : Fin P.L' → ZMod 2) :
    (P.packedGraphOf hφ hc ℓ).arcDst (P.packedArcEquiv hφ hc ℓ (a, g)) =
      (P.packDst ℓ a, g + P.packDispl ℓ a) :=
  ofArcs_arcDst _ _ _ _ _ _ _ _ a g

lemma packedGraphOf_d (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) :
    (P.packedGraphOf hφ hc ℓ).d = lanePackDPrime P.m :=
  rfl

lemma packedGraphOf_L (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) :
    (P.packedGraphOf hφ hc ℓ).L = P.L' :=
  rfl

/-- `P' = P / K`: the packed graph has `|NewPos|` positions. -/
lemma packedGraphOf_numPos (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) :
    (P.packedGraphOf hφ hc ℓ).numPos = Fintype.card P.NewPos := by
  change Fintype.card P.NewBase * 2 ^ P.L' = Fintype.card (P.NewBase × (Fin P.L' → ZMod 2))
  rw [Fintype.card_prod]
  simp

lemma numPos_eq_packed (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) :
    G.numPos = lanePackBigK (2 ^ P.m) * (P.packedGraphOf hφ hc ℓ).numPos := by
  rw [P.packedGraphOf_numPos, P.numPos_eq]

/-- The packed lane base graph with the role counts discharged. -/
noncomputable abbrev packedGraph (hφ : P.PhiGood) (ℓ : Bool) : LaneBaseGraph :=
  P.packedGraphOf hφ P.roleCounts ℓ

/-! ### (5) The packed lane state -/

/-- Role index (`0 = A`, `1 = B`, `2 = D^*`) of the host of each site in layout `ℓ`. -/
def hostIdx (ℓ : Bool) : Fin 6 → Fin 3 := if ℓ then ![0, 1, 1, 2, 2, 1] else ![0, 1, 0, 2, 0, 2]

lemma hostIdx_internal (ℓ : Bool) : ∀ t : Fin 8, t ∉ survSet ℓ →
    hostIdx ℓ (sSrc t) = hostIdx ℓ (sDst t) := by
  cases ℓ <;> decide

/-- The role-host vector factors through `hostIdx`. -/
lemma roleVec_eq {α : Type} (ℓ : Bool) (a b c : α) (s : Fin 6) :
    (![a, b, if ℓ then b else a, c, if ℓ then c else a, if ℓ then b else c] : Fin 6 → α) s =
      (![a, b, c] : Fin 3 → α) (hostIdx ℓ s) := by
  cases ℓ <;> fin_cases s <;> rfl

/-- Internal supply types of layout `ℓ` join sites with the same host. -/
lemma roleHost_internal (ℓ : Bool) (γ : P.Piece) (t : Fin 8) (ht : t ∉ survSet ℓ) :
    P.roleHost ℓ γ (sSrc t) = P.roleHost ℓ γ (sDst t) := by
  have h1 := roleVec_eq ℓ (P.bundleA γ.1) (P.bundleB γ.1) (P.dHost ℓ γ) (sSrc t)
  have h2 := roleVec_eq ℓ (P.bundleA γ.1) (P.bundleB γ.1) (P.dHost ℓ γ) (sDst t)
  change _ = _ at h1 h2
  unfold roleHost
  rw [h1, h2, hostIdx_internal ℓ t ht]

section PackedLane

variable {C₀ : ℝ}
  (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)

/-- Every `phase3b` arc is a demand arc of the six-site placement (no non-demand arcs). -/
lemma packPlacement_nonDem_elim (S : LaneState G) (e : (P.packPlacement R_fn S).NonDem) :
    False := by
  rcases e with ⟨e, he⟩
  apply he
  rcases e with γ | e'
  · exact ⟨⟨γ, (0 : Fin 2)⟩, rfl⟩
  · obtain ⟨⟨β, i⟩, hβ⟩ := P.cdEquiv.surjective ⟨e'.1.1, e'.2⟩
    have h1 : P.cdArc β i = e'.1.1 := congrArg Subtype.val hβ
    refine ⟨⟨(β, (P.pieceCD β).symm i), (1 : Fin 2)⟩, ?_⟩
    change (Sum.inr (P.cdSub S (β, (P.pieceCD β).symm i)) : P.Phase3Arc S) = Sum.inr e'
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    change P.cdArc β (P.pieceCD β ((P.pieceCD β).symm i)) = e'.1.1
    rw [Equiv.apply_symm_apply]
    exact h1

/-- Phase-3 supply arc of type `t` of piece `γ`. -/
def supArc (S : LaneState G) (ι : P.PackIdx R_fn S) (γ : P.Piece) (t : Fin 8) :
    (P.phase3 R_fn S ι).Arc :=
  Sum.inr ⟨γ, t⟩

lemma supArc_inj (S : LaneState G) (ι : P.PackIdx R_fn S) {γ γ' : P.Piece} {t t' : Fin 8}
    (h : P.supArc R_fn S ι γ t = P.supArc R_fn S ι γ' t') : γ = γ' ∧ t = t' := by
  have h2 := Sigma.mk.inj_iff.mp (Sum.inr_injective h)
  exact ⟨h2.1, eq_of_heq h2.2⟩

lemma phase3_b_supArc (S : LaneState G) (ι : P.PackIdx R_fn S) (γ : P.Piece) (t : Fin 8) :
    (P.phase3 R_fn S ι).b (P.supArc R_fn S ι γ t) = (ι γ).1.1 + (ι γ).1.2 t :=
  rfl

lemma phase3_host_src (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool) (γ : P.Piece)
    (t : Fin 8) :
    P.layoutHost S ℓ ((P.phase3 R_fn S ι).src (P.supArc R_fn S ι γ t)) =
      P.roleHost ℓ γ (sSrc t) := by
  rw [← six_supSrc]
  exact P.layoutHost_packSite S ℓ γ _

lemma phase3_host_dst (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool) (γ : P.Piece)
    (t : Fin 8) :
    P.layoutHost S ℓ ((P.phase3 R_fn S ι).dst (P.supArc R_fn S ι γ t)) =
      P.roleHost ℓ γ (sDst t) := by
  rw [← six_supDst]
  exact P.layoutHost_packSite S ℓ γ _

/-- Under `PhiGood`, a phase-3 supply arc survives the layout merge iff its type survives. -/
lemma phase3_ext_iff (hφ : P.PhiGood) (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool)
    (γ : P.Piece) (t : Fin 8) :
    ¬ P.layoutHost S ℓ ((P.phase3 R_fn S ι).src (P.supArc R_fn S ι γ t)) =
        P.layoutHost S ℓ ((P.phase3 R_fn S ι).dst (P.supArc R_fn S ι γ t)) ↔
      t ∈ survSet ℓ := by
  rw [P.phase3_host_src, P.phase3_host_dst]
  constructor
  · intro h
    by_contra ht
    exact h (P.roleHost_internal ℓ γ t ht)
  · intro ht h
    exact P.roleHost_surv_base_ne hφ ℓ γ t ht (congrArg Prod.fst h).symm

/-- Padding arcs: (base, index) × remaining lane. -/
abbrev PadZ (ℓ : Bool) : Type := (P.NewBase × Fin (P.padCount ℓ)) × (Fin P.L' → ZMod 2)

/-- Phase 4 with zero-width padding arcs `(v, g) → (tagShift v, g)`. -/
noncomputable def phase4Pad (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool) : FGState :=
  (P.phase4 R_fn S ι ℓ).padZero (P.PadZ ℓ) (fun z => ((z.1.1, z.2) : P.NewPos))
    (fun z => ((P.tagShift z.1.1, z.2) : P.NewPos))

theorem closedValue_phase4Pad (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool) :
    (P.phase4Pad R_fn S ι ℓ).closedValue = (P.phase4 R_fn S ι ℓ).closedValue :=
  (P.phase4 R_fn S ι ℓ).closedValue_padZero _ _ _

/-- Padded phase-4 arc of a surviving supply arc. -/
def supPadArc (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool) (γ : P.Piece) (t : Fin 8)
    (he : ¬ P.layoutHost S ℓ ((P.phase3 R_fn S ι).src (P.supArc R_fn S ι γ t)) =
        P.layoutHost S ℓ ((P.phase3 R_fn S ι).dst (P.supArc R_fn S ι γ t))) :
    (P.phase4Pad R_fn S ι ℓ).Arc :=
  Sum.inl (Subtype.mk (P.supArc R_fn S ι γ t) he)

lemma supPadArc_inj (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool) {γ γ' : P.Piece}
    {t t' : Fin 8} {he he'}
    (h : P.supPadArc R_fn S ι ℓ γ t he = P.supPadArc R_fn S ι ℓ γ' t' he') :
    γ = γ' ∧ t = t' :=
  P.supArc_inj R_fn S ι (congrArg Subtype.val (Sum.inl_injective h))

/-- Packed part base arc `(k, t, j)`. -/
def partArc (ℓ : Bool) (k : P.Key) (t : Fin 8) (ht : t ∈ survSet ℓ) (j : Fin (lPar P.m t)) :
    P.PackBaseArc ℓ :=
  Sum.inl (k, ⟨⟨t, ht⟩, j⟩)

/-- Piece of a packed part arc `((k, t, j), g)`: key `k`, remaining lane `g - roleOff`. -/
noncomputable def partPiece (ℓ : Bool) (x : P.Key × Σ e : SurvType ℓ, Fin (lPar P.m e.1))
    (g : Fin P.L' → ZMod 2) : P.Piece :=
  P.pieceOf x.1 (g - P.roleOff ℓ x.1 (sSrc x.2.1.1))

lemma partPiece_keyOf (ℓ : Bool) (γ : P.Piece) (t : SurvType ℓ) (j : Fin (lPar P.m t.1)) :
    P.partPiece ℓ (P.keyOf γ, ⟨t, j⟩)
      (γ.1.2.2.2 + P.roleOff ℓ (P.keyOf γ) (sSrc t.1)) = γ := by
  unfold partPiece
  rw [add_sub_cancel_right]
  rfl

/-- Padded phase-4 arc of a packed arc. -/
noncomputable def packArcAux (hφ : P.PhiGood) (S : LaneState G) (ι : P.PackIdx R_fn S)
    (ℓ : Bool) : P.PackBaseArc ℓ × (Fin P.L' → ZMod 2) → (P.phase4Pad R_fn S ι ℓ).Arc
  | (Sum.inl x, g) => P.supPadArc R_fn S ι ℓ (P.partPiece ℓ x g) x.2.1.1
      ((P.phase3_ext_iff R_fn hφ S ι ℓ _ _).mpr x.2.1.2)
  | (Sum.inr z, g) => Sum.inr (z, g)

/-- Width of a packed arc: nearly equal split of the surviving supply width into `l_e` parts;
`0` on padding. -/
noncomputable def packWidthAux (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool) :
    P.PackBaseArc ℓ × (Fin P.L' → ZMod 2) → ℕ
  | (Sum.inl x, g) => Compression.nearlyEqualSplit
      ((P.phase3 R_fn S ι).b (P.supArc R_fn S ι (P.partPiece ℓ x g) x.2.1.1))
      (lPar P.m x.2.1.1) x.2.2
  | (Sum.inr _, _) => 0

lemma sum_fiber_supPadArc (hφ : P.PhiGood) (S : LaneState G) (ι : P.PackIdx R_fn S)
    (ℓ : Bool) (γ : P.Piece) (t : Fin 8)
    (he : ¬ P.layoutHost S ℓ ((P.phase3 R_fn S ι).src (P.supArc R_fn S ι γ t)) =
        P.layoutHost S ℓ ((P.phase3 R_fn S ι).dst (P.supArc R_fn S ι γ t))) :
    (P.phase4Pad R_fn S ι ℓ).b (P.supPadArc R_fn S ι ℓ γ t he) =
      ∑ x : {x : P.PackBaseArc ℓ × (Fin P.L' → ZMod 2) //
          P.packArcAux R_fn hφ S ι ℓ x = P.supPadArc R_fn S ι ℓ γ t he},
        P.packWidthAux R_fn S ι ℓ x.1 := by
  have ht : t ∈ survSet ℓ := (P.phase3_ext_iff R_fn hφ S ι ℓ γ t).mp he
  have hmem : ∀ j : Fin (lPar P.m t), P.packArcAux R_fn hφ S ι ℓ
      (P.partArc ℓ (P.keyOf γ) t ht j, γ.1.2.2.2 + P.roleOff ℓ (P.keyOf γ) (sSrc t)) =
        P.supPadArc R_fn S ι ℓ γ t he := by
    intro j
    change P.supPadArc R_fn S ι ℓ (P.partPiece ℓ (P.keyOf γ, ⟨⟨t, ht⟩, j⟩)
      (γ.1.2.2.2 + P.roleOff ℓ (P.keyOf γ) (sSrc t))) t _ = _
    simp only [P.partPiece_keyOf ℓ γ ⟨t, ht⟩ j]
  let φ : Fin (lPar P.m t) →
      {x : P.PackBaseArc ℓ × (Fin P.L' → ZMod 2) //
        P.packArcAux R_fn hφ S ι ℓ x = P.supPadArc R_fn S ι ℓ γ t he} := fun j =>
    ⟨(P.partArc ℓ (P.keyOf γ) t ht j, γ.1.2.2.2 + P.roleOff ℓ (P.keyOf γ) (sSrc t)),
      hmem j⟩
  have hφbij : Function.Bijective φ := by
    constructor
    · intro j j' h
      have h1 := congrArg Subtype.val h
      simpa [φ, partArc] using h1
    · rintro ⟨⟨⟨k, ⟨t', ht'⟩, j⟩ | z, g⟩, hx⟩
      · have hx' : P.supPadArc R_fn S ι ℓ (P.partPiece ℓ (k, ⟨⟨t', ht'⟩, j⟩) g) t' _ =
            P.supPadArc R_fn S ι ℓ γ t he := hx
        obtain ⟨hγ, htt⟩ := P.supPadArc_inj R_fn S ι ℓ hx'
        subst htt
        subst hγ
        refine ⟨j, Subtype.ext ?_⟩
        change (P.partArc ℓ k t' ht j, g - P.roleOff ℓ k (sSrc t') +
          P.roleOff ℓ k (sSrc t')) = (P.partArc ℓ k t' ht' j, g)
        rw [sub_add_cancel]
      · exact absurd hx (fun h => Sum.inr_ne_inl h)
  rw [← hφbij.sum_comp]
  change (P.phase3 R_fn S ι).b (P.supArc R_fn S ι γ t) = ∑ j : Fin (lPar P.m t),
    Compression.nearlyEqualSplit ((P.phase3 R_fn S ι).b (P.supArc R_fn S ι
      (P.partPiece ℓ (P.keyOf γ, ⟨⟨t, ht⟩, j⟩)
        (γ.1.2.2.2 + P.roleOff ℓ (P.keyOf γ) (sSrc t))) t)) (lPar P.m t) j
  simp only [P.partPiece_keyOf ℓ γ ⟨t, ht⟩]
  exact ((nearly_equal_split_energy _ _ (lPar_pos P.m t)).1).symm

lemma sum_fiber_packWidthAux (hφ : P.PhiGood) (S : LaneState G) (ι : P.PackIdx R_fn S)
    (ℓ : Bool) (c : (P.phase4Pad R_fn S ι ℓ).Arc) :
    (P.phase4Pad R_fn S ι ℓ).b c =
      ∑ x : {x : P.PackBaseArc ℓ × (Fin P.L' → ZMod 2) // P.packArcAux R_fn hφ S ι ℓ x = c},
        P.packWidthAux R_fn S ι ℓ x.1 := by
  rcases c with ⟨e, he⟩ | z
  · rcases e with nd | ⟨γ, t⟩
    · exact (P.packPlacement_nonDem_elim R_fn S nd).elim
    · exact P.sum_fiber_supPadArc R_fn hφ S ι ℓ γ t he
  · refine (Finset.sum_eq_zero fun x _ => ?_).symm
    rcases x with ⟨⟨⟨k, s, j⟩ | z', g⟩, hx⟩
    · exact absurd hx (fun h => Sum.inl_ne_inr h)
    · rfl

end PackedLane

section PackedLaneState

variable {C₀ : ℝ}
  (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)

/-- Padded phase-4 arc of an actual packed arc. -/
noncomputable def packArc (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) (f : (P.packedGraphOf hφ hc ℓ).Arc) :
    (P.phase4Pad R_fn S ι ℓ).Arc :=
  P.packArcAux R_fn hφ S ι ℓ ((P.packedArcEquiv hφ hc ℓ).symm f)

/-- Width of an actual packed arc. -/
noncomputable def packWidth (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) (f : (P.packedGraphOf hφ hc ℓ).Arc) : ℕ :=
  P.packWidthAux R_fn S ι ℓ ((P.packedArcEquiv hφ hc ℓ).symm f)

lemma sum_fiber_packWidth (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) (c : (P.phase4Pad R_fn S ι ℓ).Arc) :
    (P.phase4Pad R_fn S ι ℓ).b c =
      ∑ f : {f : (P.packedGraphOf hφ hc ℓ).Arc // P.packArc R_fn hφ hc S ι ℓ f = c},
        P.packWidth R_fn hφ hc S ι ℓ f.1 := by
  have h1 : ∀ x, P.packArcAux R_fn hφ S ι ℓ x = c ↔
      P.packArc R_fn hφ hc S ι ℓ (P.packedArcEquiv hφ hc ℓ x) = c := fun x => by
    unfold packArc
    rw [Equiv.symm_apply_apply]
  have h2 : ∀ x : {x : P.PackBaseArc ℓ × (Fin P.L' → ZMod 2) //
      P.packArcAux R_fn hφ S ι ℓ x = c}, P.packWidthAux R_fn S ι ℓ x.1 =
        P.packWidth R_fn hφ hc S ι ℓ ((P.packedArcEquiv hφ hc ℓ).subtypeEquiv
          (p := fun x => P.packArcAux R_fn hφ S ι ℓ x = c)
          (q := fun f => P.packArc R_fn hφ hc S ι ℓ f = c) h1 x).1 :=
    fun x => by
      change _ = P.packWidthAux R_fn S ι ℓ
        ((P.packedArcEquiv hφ hc ℓ).symm (P.packedArcEquiv hφ hc ℓ x.1))
      rw [Equiv.symm_apply_apply]
  exact (P.sum_fiber_packWidthAux R_fn hφ S ι ℓ c).trans
    (Fintype.sum_equiv ((P.packedArcEquiv hφ hc ℓ).subtypeEquiv
      (p := fun x => P.packArcAux R_fn hφ S ι ℓ x = c)
      (q := fun f => P.packArc R_fn hφ hc S ι ℓ f = c) h1) _ _ h2)

/-- Phase 5: split every surviving supply arc into `l_e` parallel arcs (and keep the padding);
arcs are the actual arcs of the packed graph. -/
noncomputable def phase5 (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) : FGState :=
  (P.phase4Pad R_fn S ι ℓ).refineSplit (P.packArc R_fn hφ hc S ι ℓ)
    (P.packWidth R_fn hφ hc S ι ℓ) (P.sum_fiber_packWidth R_fn hφ hc S ι ℓ)

theorem closedValue_phase5 (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) :
    (P.phase5 R_fn hφ hc S ι ℓ).closedValue = (P.phase4 R_fn S ι ℓ).closedValue :=
  ((P.phase4Pad R_fn S ι ℓ).closedValue_refineSplit _ _ _).trans
    (P.closedValue_phase4Pad R_fn S ι ℓ)

lemma phase5_src (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) (f : (P.packedGraphOf hφ hc ℓ).Arc) :
    (P.packedGraphOf hφ hc ℓ).arcSrc f = (P.phase5 R_fn hφ hc S ι ℓ).src f := by
  obtain ⟨x, rfl⟩ := (P.packedArcEquiv hφ hc ℓ).surjective f
  change _ = (P.phase4Pad R_fn S ι ℓ).src (P.packArcAux R_fn hφ S ι ℓ
    ((P.packedArcEquiv hφ hc ℓ).symm (P.packedArcEquiv hφ hc ℓ x)))
  rw [Equiv.symm_apply_apply]
  rcases x with ⟨x | z, g⟩
  · rw [P.packed_arcSrc]
    change (P.roleBase ℓ x.1 (sSrc x.2.1.1), g) = P.layoutHost S ℓ
      ((P.phase3 R_fn S ι).src (P.supArc R_fn S ι (P.partPiece ℓ x g) x.2.1.1))
    rw [P.phase3_host_src]
    unfold partPiece
    rw [P.roleHost_eq_roleBase]
    exact congrArg (Prod.mk _) (by abel)
  · rfl

lemma phase5_dst (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) (f : (P.packedGraphOf hφ hc ℓ).Arc) :
    (P.packedGraphOf hφ hc ℓ).arcDst f = (P.phase5 R_fn hφ hc S ι ℓ).dst f := by
  obtain ⟨x, rfl⟩ := (P.packedArcEquiv hφ hc ℓ).surjective f
  change _ = (P.phase4Pad R_fn S ι ℓ).dst (P.packArcAux R_fn hφ S ι ℓ
    ((P.packedArcEquiv hφ hc ℓ).symm (P.packedArcEquiv hφ hc ℓ x)))
  rw [Equiv.symm_apply_apply]
  rcases x with ⟨x | z, g⟩
  · rw [P.packed_arcDst]
    change (P.roleBase ℓ x.1 (sDst x.2.1.1),
        g + (P.roleOff ℓ x.1 (sDst x.2.1.1) - P.roleOff ℓ x.1 (sSrc x.2.1.1))) =
      P.layoutHost S ℓ
        ((P.phase3 R_fn S ι).dst (P.supArc R_fn S ι (P.partPiece ℓ x g) x.2.1.1))
    rw [P.phase3_host_dst]
    unfold partPiece
    rw [P.roleHost_eq_roleBase]
    exact congrArg (Prod.mk _) (by abel)
  · rw [P.packed_arcDst]
    change (P.tagShift z.1, g + 0) = (P.tagShift z.1, g)
    rw [add_zero]

/-- The packed lane state of outer-tuple history `ι` in layout `ℓ` (`compression.md §5`). -/
noncomputable def packedLaneAt (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) : LaneState (P.packedGraphOf hφ hc ℓ) :=
  (P.phase5 R_fn hφ hc S ι ℓ).toLane (P.packedGraphOf hφ hc ℓ) (Equiv.refl _) (Equiv.refl _)
    (P.phase5_src R_fn hφ hc S ι ℓ) (P.phase5_dst R_fn hφ hc S ι ℓ)

theorem closedValue_packedLaneAt (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) :
    (P.packedLaneAt R_fn hφ hc S ι ℓ).closedValue = (P.phase4 R_fn S ι ℓ).closedValue :=
  ((P.phase5 R_fn hφ hc S ι ℓ).closedValue_toLane _ _ _ _ _).trans
    (P.closedValue_phase5 R_fn hφ hc S ι ℓ)

/-- The packed lane state in the chosen layout. -/
noncomputable def packedLane (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) : LaneState (P.packedGraphOf hφ hc (P.chooseLayout R_fn S ι)) :=
  P.packedLaneAt R_fn hφ hc S ι (P.chooseLayout R_fn S ι)

theorem closedValue_packedLane (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) :
    (P.packedLane R_fn hφ hc S ι).closedValue = (P.packedFG R_fn S ι).closedValue :=
  P.closedValue_packedLaneAt R_fn hφ hc S ι _

/-- Widths of the packed lane state: `packWidth`. -/
lemma packedLaneAt_b (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) (f : (P.packedGraphOf hφ hc ℓ).Arc) :
    (P.packedLaneAt R_fn hφ hc S ι ℓ).b f = P.packWidth R_fn hφ hc S ι ℓ f :=
  rfl

/-- Width of part `j` of surviving type `t` of piece `γ = partPiece ℓ x g`:
`nearlyEqualSplit (w_{γ,t}) l_t j` with `w_{γ,t} = (ι γ).1.1 + (ι γ).1.2 t`. -/
lemma packedLaneAt_b_part (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) (x : P.Key × Σ e : SurvType ℓ, Fin (lPar P.m e.1))
    (g : Fin P.L' → ZMod 2) :
    (P.packedLaneAt R_fn hφ hc S ι ℓ).b (P.packedArcEquiv hφ hc ℓ (Sum.inl x, g)) =
      Compression.nearlyEqualSplit
        ((ι (P.partPiece ℓ x g)).1.1 + (ι (P.partPiece ℓ x g)).1.2 x.2.1.1)
        (lPar P.m x.2.1.1) x.2.2 := by
  change P.packWidthAux R_fn S ι ℓ
    ((P.packedArcEquiv hφ hc ℓ).symm (P.packedArcEquiv hφ hc ℓ (Sum.inl x, g))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Padding arcs have width `0`. -/
lemma packedLaneAt_b_pad (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) (z : P.NewBase × Fin (P.padCount ℓ))
    (g : Fin P.L' → ZMod 2) :
    (P.packedLaneAt R_fn hφ hc S ι ℓ).b (P.packedArcEquiv hφ hc ℓ (Sum.inr z, g)) = 0 := by
  change P.packWidthAux R_fn S ι ℓ
    ((P.packedArcEquiv hφ hc ℓ).symm (P.packedArcEquiv hφ hc ℓ (Sum.inr z, g))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end PackedLaneState

section PackedLaneEnergy

variable {C₀ : ℝ}
  (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)

/-- Squared widths of the packed lane state: parts of surviving supplies only. -/
theorem sum_sq_packedLaneAt (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) :
    ∑ f, ((P.packedLaneAt R_fn hφ hc S ι ℓ).b f : ℝ) ^ 2 =
      ∑ γ : P.Piece, ∑ s : (Σ e : SurvType ℓ, Fin (lPar P.m e.1)),
        ((Compression.nearlyEqualSplit ((ι γ).1.1 + (ι γ).1.2 s.1.1) (lPar P.m s.1.1) s.2 :
          ℕ) : ℝ) ^ 2 := by
  rw [← (P.packedArcEquiv hφ hc ℓ).sum_comp, Fintype.sum_prod_type, Fintype.sum_sum_type]
  have hpad : ∀ (z : P.NewBase × Fin (P.padCount ℓ)) (g : Fin P.L' → ZMod 2),
      ((P.packedLaneAt R_fn hφ hc S ι ℓ).b (P.packedArcEquiv hφ hc ℓ (Sum.inr z, g)) : ℝ) ^ 2 =
        0 := by
    intro z g
    rw [P.packedLaneAt_b_pad]
    simp
  have hpart : ∀ (x : P.Key × Σ e : SurvType ℓ, Fin (lPar P.m e.1)) (g : Fin P.L' → ZMod 2),
      ((P.packedLaneAt R_fn hφ hc S ι ℓ).b (P.packedArcEquiv hφ hc ℓ (Sum.inl x, g)) : ℝ) ^ 2 =
        ((Compression.nearlyEqualSplit ((ι (P.partPiece ℓ x g)).1.1 +
          (ι (P.partPiece ℓ x g)).1.2 x.2.1.1) (lPar P.m x.2.1.1) x.2.2 : ℕ) : ℝ) ^ 2 := by
    intro x g
    rw [P.packedLaneAt_b_part]
  simp only [hpad, hpart, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hshift : ∀ k : P.Key,
      ∑ g : Fin P.L' → ZMod 2,
        ((Compression.nearlyEqualSplit ((ι (P.partPiece ℓ (k, s) g)).1.1 +
          (ι (P.partPiece ℓ (k, s) g)).1.2 s.1.1) (lPar P.m s.1.1) s.2 : ℕ) : ℝ) ^ 2 =
      ∑ r : Fin P.L' → ZMod 2,
        ((Compression.nearlyEqualSplit ((ι (P.pieceOf k r)).1.1 +
          (ι (P.pieceOf k r)).1.2 s.1.1) (lPar P.m s.1.1) s.2 : ℕ) : ℝ) ^ 2 := fun k =>
    Fintype.sum_equiv (Equiv.subRight (P.roleOff ℓ k (sSrc s.1.1))) _ _ fun _ => rfl
  simp only [hshift]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv P.pieceKeyEquiv.symm _ _ fun _ => rfl

/-- Wire energy of the packed lane state: `Lc = P' d' ∑_γ ∑_{e surv} ∑_{k < l_e}
nearlyEqualSplit(w_{γ,e}, l_e, k)^2` with `w_{γ,e} = (ι γ).1.1 + (ι γ).1.2 e`. -/
theorem Lc_packedLaneAt (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) :
    (P.packedLaneAt R_fn hφ hc S ι ℓ).Lc =
      ((Fintype.card P.NewPos * lanePackDPrime P.m : ℕ) : ℝ) *
        ∑ γ : P.Piece, ∑ s : (Σ e : SurvType ℓ, Fin (lPar P.m e.1)),
          ((Compression.nearlyEqualSplit ((ι γ).1.1 + (ι γ).1.2 s.1.1) (lPar P.m s.1.1) s.2 :
            ℕ) : ℝ) ^ 2 := by
  unfold LaneState.Lc
  rw [← Finset.sum_mul, P.sum_sq_packedLaneAt, mul_comm, P.packedGraphOf_numPos,
    P.packedGraphOf_d]

end PackedLaneEnergy

end LanePackSetup

end Superlinear.CompressionBridge
