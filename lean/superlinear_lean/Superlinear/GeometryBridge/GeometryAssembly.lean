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

public import Superlinear.GeometryBridge.S1S2AdmissibleMidpoints
public import Superlinear.GeometryBridge.S5TensorPrices
public import Superlinear.CompressionBridge.S1S7TensorCompression

/-!
# Geometry Bridge Assembly: `S1S2Hypotheses`, `GeometryBridgeProp`, and `WireGeometryAssumptions`

Assembles the verified pieces from `S1S2AdmissibleMidpoints`, `S3S5FermionCat0Tensor`, and
`S5TensorPrices` into:
1. `s1s2Hypotheses_proved : S1S2Hypotheses`
2. `geometryBridgeProp_proved : Superlinear.GeometryBridgeProp`
3. `wireGeometryAssumptions_proved (N) : Superlinear.CompressionBridge.WireGeometryAssumptions N`
-/

@[expose] public section

namespace Superlinear.GeometryBridge

open Finset
open scoped BigOperators

/-! ### Section 1: `homog3_of_wireAdmissible` -/

/-- Symmetrized pair distance on `WirePair V` induced by `d : AdmissibleWireMetric V`. -/
noncomputable def metricPairCost {V : Type} [Fintype V] [DecidableEq V]
    (d : AdmissibleWireMetric V) (p : WirePair V) : ℝ :=
  Sym2.lift ⟨d.distMat, fun x y => d.symm x y⟩ p.1

lemma metricPairCost_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (d : AdmissibleWireMetric V) (p : WirePair V) : 0 ≤ metricPairCost d p := by
  rcases wirePair_exists_endpoints p with ⟨u, v, _, hp⟩
  rw [metricPairCost, hp]
  exact d.nonneg u v

lemma metricPairCost_mk {V : Type} [Fintype V] [DecidableEq V]
    (d : AdmissibleWireMetric V) {u v : V} (huv : u ≠ v) :
    metricPairCost d (mkWirePair huv) = d.distMat u v :=
  rfl

lemma sym2Dist_pairDist_eq {V : Type} [DecidableEq V] (d : V → V → ℝ)
    (hsym : ∀ x y, d x y = d y x) (hdiag : ∀ x, d x x = 0) (u v : V) :
    sym2Dist (pairDist d hsym) s(u, v) = d u v := by
  by_cases huv : u = v
  · subst huv
    rw [sym2Dist_diag, hdiag]
  · change sym2Dist (pairDist d hsym) (mkWirePair huv).1 = d u v
    rw [sym2Dist_wirePair]
    exact pairDist_mkWirePair d hsym huv

private lemma sum_ordered_eq {V : Type} [Fintype V] [DecidableEq V]
    (eV : V ≃ Fin (Fintype.card V)) (f : WirePair V → ℝ) :
    (∑ u : V, ∑ v : V, if huv : eV u < eV v then
      f (wirePairOrderedEquiv eV ⟨(u, v), huv⟩) else 0) =
    ∑ p : WirePair V, f p := by
  have hexp : ∀ u v : V,
      (if huv : eV u < eV v then f (wirePairOrderedEquiv eV ⟨(u, v), huv⟩) else 0) =
        ∑ p : WirePair V,
          if huv : eV u < eV v then
            if wirePairOrderedEquiv eV ⟨(u, v), huv⟩ = p then f p else 0
          else 0 := by
    intro u v
    by_cases huv : eV u < eV v
    · rw [dif_pos huv]
      symm
      rw [Finset.sum_eq_single (wirePairOrderedEquiv eV ⟨(u, v), huv⟩)]
      · rw [dif_pos huv, if_pos rfl]
      · intro p _ hne; rw [dif_pos huv, if_neg hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg huv]
      symm
      refine Finset.sum_eq_zero fun p _ => dif_neg huv
  simp_rw [hexp]
  have hswap1 : ∀ u : V, (∑ v : V, ∑ p : WirePair V,
      if huv : eV u < eV v then
        if wirePairOrderedEquiv eV ⟨(u, v), huv⟩ = p then f p else 0
      else 0) =
      ∑ p : WirePair V, ∑ v : V,
        if huv : eV u < eV v then
          if wirePairOrderedEquiv eV ⟨(u, v), huv⟩ = p then f p else 0
        else 0 := fun _ => Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  let uv0 := (wirePairOrderedEquiv eV).symm p
  have huv0_eq : wirePairOrderedEquiv eV uv0 = p := (wirePairOrderedEquiv eV).apply_symm_apply p
  rw [Finset.sum_eq_single uv0.1.1]
  · rw [Finset.sum_eq_single uv0.1.2]
    · rw [dif_pos uv0.2, if_pos huv0_eq]
    · intro v _ hne
      by_cases huv : eV uv0.1.1 < eV v
      · rw [dif_pos huv, if_neg]
        intro heq
        have hinj := congrArg (fun q => (wirePairOrderedEquiv eV).symm q) (heq.trans huv0_eq.symm)
        simp only [Equiv.symm_apply_apply] at hinj
        exact hne (congrArg (fun x : { xy : V × V // eV xy.1 < eV xy.2 } => x.1.2) hinj)
      · rw [dif_neg huv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hne
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases huv : eV u < eV v
    · rw [dif_pos huv, if_neg]
      intro heq
      have hinj := congrArg (fun q => (wirePairOrderedEquiv eV).symm q) (heq.trans huv0_eq.symm)
      simp only [Equiv.symm_apply_apply] at hinj
      exact hne (congrArg (fun x : { xy : V × V // eV xy.1 < eV xy.2 } => x.1.1) hinj)
    · rw [dif_neg huv]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma wireDot_orientCap_gen {V : Type} [Fintype V] [DecidableEq V]
    (eV : V ≃ Fin (Fintype.card V)) (d : V → V → ℝ)
    (hsym : ∀ x y, d x y = d y x) (W : WirePair V → ℕ) :
    wireDot d (orientCap eV W) = ∑ p : WirePair V, pairDist d hsym p * (W p : ℝ) := by
  unfold wireDot orientCap
  have hpt : ∀ u v : V,
      d u v * ((if huv : eV u < eV v then W (wirePairOrderedEquiv eV ⟨(u, v), huv⟩) else 0 : ℕ) :
        ℝ) =
      if huv : eV u < eV v then
        pairDist d hsym (wirePairOrderedEquiv eV ⟨(u, v), huv⟩) *
          (W (wirePairOrderedEquiv eV ⟨(u, v), huv⟩) : ℝ)
      else 0 := by
    intro u v
    by_cases huv : eV u < eV v
    · rw [dif_pos huv, dif_pos huv]
      have hne : u ≠ v := fun h => Nat.lt_irrefl (eV u) (h ▸ huv)
      have hp : wirePairOrderedEquiv eV ⟨(u, v), huv⟩ = mkWirePair hne := rfl
      rw [hp, pairDist_mkWirePair]
    · rw [dif_neg huv, dif_neg huv, Nat.cast_zero, mul_zero]
  simp_rw [hpt]
  exact sum_ordered_eq eV (fun p => pairDist d hsym p * (W p : ℝ))

lemma wireDot_symmCap_gen {V : Type} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (hsym : ∀ x y, d x y = d y x) (hdiag : ∀ x, d x x = 0)
    (W : V → V → ℕ) :
    wireDot d W = ∑ p : WirePair V, pairDist d hsym p * (symmCap W p : ℝ) := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  unfold wireDot
  have hsplit : ∀ u v : V,
      d u v * (W u v : ℝ) =
        (if h : eV u < eV v then d u v * (W u v : ℝ) else 0) +
        (if h : eV v < eV u then d v u * (W u v : ℝ) else 0) := by
    intro u v
    rcases lt_trichotomy (eV u) (eV v) with h1 | h2 | h3
    · rw [dif_pos h1, dif_neg (not_lt_of_gt h1), add_zero]
    · have huv : u = v := eV.injective h2
      subst huv
      rw [hdiag u, zero_mul, dif_neg (lt_irrefl _), add_zero]
    · rw [dif_neg (not_lt_of_gt h3), dif_pos h3, zero_add, hsym u v]
  have hsplit_sum : (∑ u : V, ∑ v : V, d u v * (W u v : ℝ)) =
      (∑ u : V, ∑ v : V, if h : eV u < eV v then d u v * (W u v : ℝ) else 0) +
      (∑ u : V, ∑ v : V, if h : eV v < eV u then d v u * (W u v : ℝ) else 0) := by
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hsplit u v]
    simp only [Finset.sum_add_distrib]
  rw [hsplit_sum]
  have hswap : (∑ u : V, ∑ v : V, if h : eV v < eV u then d v u * (W u v : ℝ) else 0) =
      ∑ u : V, ∑ v : V, if h : eV u < eV v then d u v * (W v u : ℝ) else 0 := by
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  have hmerge : (∑ u : V, ((∑ v : V, if h : eV u < eV v then d u v * (W u v : ℝ) else 0) +
      ∑ v : V, if h : eV u < eV v then d u v * (W v u : ℝ) else 0)) =
      ∑ u : V, ∑ v : V,
        if huv : eV u < eV v then
          pairDist d hsym (wirePairOrderedEquiv eV ⟨(u, v), huv⟩) *
            (symmCap W (wirePairOrderedEquiv eV ⟨(u, v), huv⟩) : ℝ)
        else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : eV u < eV v
    · rw [dif_pos h, dif_pos h, dif_pos h]
      have hne : u ≠ v := fun heq => Nat.lt_irrefl (eV u) (heq ▸ h)
      have hp : wirePairOrderedEquiv eV ⟨(u, v), h⟩ = mkWirePair hne := rfl
      have hsymm : symmCap W (mkWirePair hne) = W u v + W v u := by
        unfold symmCap
        let x1 : { uv : V × V // s(uv.1, uv.2) = (mkWirePair hne).1 } :=
          ⟨(u, v), rfl⟩
        let x2 : { uv : V × V // s(uv.1, uv.2) = (mkWirePair hne).1 } :=
          ⟨(v, u), Sym2.eq_swap⟩
        have hx12 : x1 ≠ x2 := fun hc => hne (congrArg (fun z => z.1.1) hc)
        have hsub : (Finset.univ :
              Finset { uv : V × V // s(uv.1, uv.2) = (mkWirePair hne).1 }) =
            {x1, x2} := by
          ext x
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          rcases Sym2.eq_iff.mp x.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact Subtype.ext (Prod.ext h1 h2)
          · right; exact Subtype.ext (Prod.ext h1 h2)
        change (Finset.univ :
            Finset { uv : V × V // s(uv.1, uv.2) = (mkWirePair hne).1 }).sum
              (fun uv => W uv.1.1 uv.1.2) = W u v + W v u
        rw [hsub, Finset.sum_pair hx12]
      rw [hp, pairDist_mkWirePair, hsymm]
      push_cast; ring
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  rw [hmerge]
  exact sum_ordered_eq eV (fun p => pairDist d hsym p * (symmCap W p : ℝ))

private lemma spanningTree_edge_inj {V : Type} [Fintype V]
    (T : SpanningTree V) {v w : V} (hv : v ≠ T.root) (hw : w ≠ T.root)
    (heq : s(v, T.parent v) = s(w, T.parent w)) : v = w := by
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · have hlt1 : T.level (T.parent v) < T.level v := T.parent_level v hv
    have hlt2 : T.level (T.parent w) < T.level w := T.parent_level w hw
    rw [h2] at hlt1
    rw [h1] at hlt1
    omega

private lemma spanningTree_parent_ne {V : Type} [Fintype V]
    (T : SpanningTree V) {v : V} (hv : v ≠ T.root) : v ≠ T.parent v := by
  intro h
  have hlt := T.parent_level v hv
  rw [← h] at hlt
  exact Nat.lt_irrefl _ hlt

private lemma spanningTree_root_has_child {V : Type} [Fintype V]
    [Nontrivial V] (T : SpanningTree V) :
    ∃ y : V, y ≠ T.root ∧ T.parent y = T.root := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hne_s : (Finset.univ.erase T.root).Nonempty := by
    by_cases hu : u = T.root
    · exact ⟨v, Finset.mem_erase.mpr ⟨fun hv => huv (hu.trans hv.symm), Finset.mem_univ v⟩⟩
    · exact ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩⟩
  obtain ⟨y, hy_mem, hy_min⟩ := Finset.exists_min_image (Finset.univ.erase T.root) T.level hne_s
  have hy_ne : y ≠ T.root := (Finset.mem_erase.mp hy_mem).1
  refine ⟨y, hy_ne, ?_⟩
  by_contra hp_ne
  have hp_mem : T.parent y ∈ Finset.univ.erase T.root :=
    Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_univ _⟩
  have hle := hy_min (T.parent y) hp_mem
  have hlt := T.parent_level y hy_ne
  omega

private abbrev TreeTypeVec (k n : ℕ) : Type :=
  { ν : Fin k → Fin (n + 1) // (∑ j : Fin k, (ν j).val) = n }

private noncomputable instance instDecEqTreeTypeVec (k n : ℕ) :
    DecidableEq (TreeTypeVec k n) :=
  Classical.decEq _

private def treeWordType (k n : ℕ) (w : Fin n → Fin k) : TreeTypeVec k n :=
  ⟨fun j => ⟨(Finset.univ.filter fun i : Fin n => w i = j).card,
      Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩,
    by
      have hcard : ∀ j : Fin k,
          (Finset.univ.filter fun i : Fin n => w i = j).card =
            ∑ i : Fin n, if w i = j then 1 else 0 := fun j => by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      simp_rw [hcard]
      rw [Finset.sum_comm]
      simp⟩

private noncomputable def treeSlotEquiv {k n : ℕ} (w : Fin n → Fin k)
    {ν : TreeTypeVec k n} (hw : treeWordType k n w = ν) (j : Fin k) :
    { i : Fin n // w i = j } ≃ Fin (ν.1 j).val :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype]
    exact congrArg (fun tv : TreeTypeVec k n => (tv.1 j).val) hw)

private noncomputable def treeDataEquiv {V : Type} [Fintype V] [DecidableEq V]
    {k n : ℕ} (Isup : Fin k → WirePair V → ℕ) (w : Fin n → Fin k)
    {ν : TreeTypeVec k n} (hw : treeWordType k n w = ν) (p : WirePair V) :
    Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * Isup j p) ≃ ((i : Fin n) → Fin (2 ^ Isup (w i) p)) :=
  (finPowSumEquiv (fun j : Fin k => (ν.1 j).val * Isup j p)).trans
    ((Equiv.piCongrRight fun j => finPowMulEquiv (ν.1 j).val (Isup j p)).trans
      { toFun := fun g i => g (w i) (treeSlotEquiv w hw (w i) ⟨i, rfl⟩)
        invFun := fun h j t =>
          let idx := (treeSlotEquiv w hw j).symm t
          Fin.cast (congrArg (fun j' => 2 ^ Isup j' p) idx.2) (h idx.1)
        left_inv := fun g => by
          funext j t
          dsimp only
          have hidx : treeSlotEquiv w hw j ((treeSlotEquiv w hw j).symm t) = t :=
            (treeSlotEquiv w hw j).apply_symm_apply t
          generalize (treeSlotEquiv w hw j).symm t = idx at hidx ⊢
          rcases idx with ⟨i, hi⟩
          have inv_eq : ∀ (j' : Fin k) (hi' : w i = j') (t' : Fin (ν.1 j').val),
              treeSlotEquiv w hw j' ⟨i, hi'⟩ = t' →
              Fin.cast (congrArg (fun j'' => 2 ^ Isup j'' p) hi')
                (g (w i) (treeSlotEquiv w hw (w i) ⟨i, rfl⟩)) = g j' t' := by
            rintro j' rfl t' ht'
            rw [ht']
            rfl
          exact inv_eq j hi t hidx
        right_inv := fun h => by
          funext i
          dsimp only
          have hidx :
              (treeSlotEquiv w hw (w i)).symm (treeSlotEquiv w hw (w i) ⟨i, rfl⟩) = ⟨i, rfl⟩ :=
            (treeSlotEquiv w hw (w i)).symm_apply_apply ⟨i, rfl⟩
          have right_eq : ∀ (idx : { i' : Fin n // w i' = w i }),
              idx = ⟨i, rfl⟩ →
              Fin.cast (congrArg (fun j' => 2 ^ Isup j' p) idx.2) (h idx.1) = h i := by
            intro idx heq
            rcases idx with ⟨i', hi'⟩
            simp only [Subtype.mk.injEq] at heq
            subst heq
            rfl
          exact right_eq _ hidx })

private noncomputable def treeSplitDem {V : Type} [Fintype V] [DecidableEq V]
    (D : WirePair V → ℕ) (n : ℕ) (v : V) (xdem : LocalDem V (n • D) v) (i : Fin n) :
    LocalDem V D v :=
  fun p hv => ((finPowMulEquiv n (D p))
    (Fin.cast (congrArg (2 ^ ·) (by simp [Pi.smul_apply, smul_eq_mul])) (xdem p hv))) i

private noncomputable def treeSplitAssign {V : Type} [Fintype V] [DecidableEq V]
    (D : WirePair V → ℕ) (n : ℕ) (x : DemAssign V (n • D)) (i : Fin n) :
    DemAssign V D :=
  fun p v hv => treeSplitDem D n v (fun q hq => x q v hq) i p hv

private def treeBEdge {V : Type} (tFlag : WirePair V → Bool) (b : ℕ) (p : WirePair V) : ℕ :=
  if tFlag p then b else 0

private def treeToB {V : Type} (tFlag : WirePair V → Bool) (b : ℕ) {p : WirePair V}
    (ht : tFlag p = true) : Fin (2 ^ treeBEdge tFlag b p) → Fin (2 ^ b) :=
  Fin.cast (by simp [treeBEdge, ht])

private def treeIsup {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {D : WirePair V → ℕ}
    (I : WireImpl (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)) D)
    (hIk : I.k = k) (j : Fin k) (p : WirePair V) : ℕ :=
  (I.terms (Fin.cast hIk.symm j)).sup p

private noncomputable def treeTermNu {V : Type} [Fintype V] [DecidableEq V]
    {k n b : ℕ}
    (tFlag : WirePair V → Bool)
    (hexEdge : ∀ v : V, ∃ p : WirePair V, v ∈ p.1 ∧ tFlag p = true)
    {D : WirePair V → ℕ}
    (I : WireImpl (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)) D)
    (hIk : I.k = k)
    (decodeSel : Fin (2 ^ b) → Option (Fin n → Fin k))
    (ν : TreeTypeVec k n) :
    WireTerm (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)) (n • D) :=
  { sup := fun p => treeBEdge tFlag b p + ∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p
    localMap := fun v xdem zsup =>
      let splitZ (p : WirePair V) (hp : v ∈ p.1) :=
        finPowAddEquiv (treeBEdge tFlag b p)
          (∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p) (zsup p hp)
      let p0 := (hexEdge v).choose
      let hp0 := (hexEdge v).choose_spec
      let c0 : Fin (2 ^ b) := treeToB tFlag b hp0.2 (splitZ p0 hp0.1).1
      if _ : ∀ (p : WirePair V) (hp : v ∈ p.1) (ht : tFlag p = true),
          treeToB tFlag b ht (splitZ p hp).1 = c0 then
        match decodeSel c0 with
        | some w =>
          if hw : treeWordType k n w = ν then
            ∏ i : Fin n, (I.terms (Fin.cast hIk.symm (w i))).localMap v
              (treeSplitDem D n v xdem i)
              (fun p hp => treeDataEquiv (treeIsup I hIk) w hw p (splitZ p hp).2 i)
          else 0
        | none => 0
      else 0 }

private lemma treeTermNu_eval {V : Type} [Fintype V] [DecidableEq V]
    (T : SpanningTree V) {k n b : ℕ} (hk_pos : 0 < k)
    (tFlag : WirePair V → Bool)
    (htFlag_edge : ∀ (v : V) (hv : v ≠ T.root),
      tFlag ⟨s(v, T.parent v),
        Sym2.mk_isDiag_iff.not.mpr (spanningTree_parent_ne T hv)⟩ = true)
    (hexEdge : ∀ v : V, ∃ p : WirePair V, v ∈ p.1 ∧ tFlag p = true)
    {D : WirePair V → ℕ}
    (I : WireImpl (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)) D)
    (hIk : I.k = k)
    (encodeSel : (Fin n → Fin k) ↪ Fin (2 ^ b))
    (decodeSel : Fin (2 ^ b) → Option (Fin n → Fin k))
    (hdecode_encode : ∀ w : Fin n → Fin k, decodeSel (encodeSel w) = some w)
    (hdecode_some_eq : ∀ c w, decodeSel c = some w → encodeSel w = c)
    (ν : TreeTypeVec k n) (x : DemAssign V (n • D)) :
    (treeTermNu tFlag hexEdge I hIk decodeSel ν).eval x =
      ∑ w : Fin n → Fin k, if treeWordType k n w = ν then
        ∏ i : Fin n, (I.terms (Fin.cast hIk.symm (w i))).eval (treeSplitAssign D n x i)
      else 0 := by
  classical
  let eZ : ((p : WirePair V) →
        Fin (2 ^ (treeBEdge tFlag b p + ∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p))) ≃
      ((p : WirePair V) → Fin (2 ^ treeBEdge tFlag b p)) ×
        ((p : WirePair V) → Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p)) :=
    (Equiv.piCongrRight fun p =>
      finPowAddEquiv (treeBEdge tFlag b p)
        (∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p)).trans
      (piProdEquiv (fun p => Fin (2 ^ treeBEdge tFlag b p))
        (fun p => Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p)))
  conv_lhs => unfold WireTerm.eval
  change (∑ z : (p : WirePair V) →
      Fin (2 ^ (treeBEdge tFlag b p + ∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p)),
      ∏ v : V, (treeTermNu tFlag hexEdge I hIk decodeSel ν).localMap v
        (fun p hv => x p v hv) (fun p _ => z p)) = _
  rw [Fintype.sum_equiv eZ
    (fun z => ∏ v : V, (treeTermNu tFlag hexEdge I hIk decodeSel ν).localMap v
      (fun p hv => x p v hv) (fun p _ => z p))
    (fun pr => ∏ v : V, (treeTermNu tFlag hexEdge I hIk decodeSel ν).localMap v
      (fun p hv => x p v hv) (fun p _ => eZ.symm pr p))
    (fun z => Finset.prod_congr rfl fun v _ => congrArg _ (funext fun p => funext fun _ =>
      (congrFun (eZ.symm_apply_apply z) p).symm))]
  rw [Fintype.sum_prod_type]
  have hsel_split : ∀ (sel : (p : WirePair V) → Fin (2 ^ treeBEdge tFlag b p))
      (data : (p : WirePair V) → Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p))
      (p : WirePair V),
      finPowAddEquiv (treeBEdge tFlag b p) (∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p)
        (eZ.symm (sel, data) p) = (sel p, data p) := fun sel data p => by
    have h1 := eZ.apply_symm_apply (sel, data)
    have h2 : (eZ (eZ.symm (sel, data))).1 p = sel p := congrFun (congrArg Prod.fst h1) p
    have h3 : (eZ (eZ.symm (sel, data))).2 p = data p := congrFun (congrArg Prod.snd h1) p
    exact Prod.ext (Fin.ext (congrArg Fin.val h2)) (Fin.ext (congrArg Fin.val h3))
  let constSel (c : Fin (2 ^ b)) : (p : WirePair V) → Fin (2 ^ treeBEdge tFlag b p) :=
    fun p => if ht : tFlag p = true then Fin.cast (by simp [treeBEdge, ht]) c
      else ⟨0, by simp [treeBEdge, ht]⟩
  have hsel_zero : ∀ (sel : (p : WirePair V) → Fin (2 ^ treeBEdge tFlag b p))
      (data : (p : WirePair V) → Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p)),
      (∏ v : V, (treeTermNu tFlag hexEdge I hIk decodeSel ν).localMap v
          (fun q hq => x q v hq) (fun p _ => eZ.symm (sel, data) p)) ≠ 0 →
        ∃ w : Fin n → Fin k, treeWordType k n w = ν ∧ sel = constSel (encodeSel w) := by
    intro sel data hne0
    have hv_ne0 : ∀ v : V,
        (treeTermNu tFlag hexEdge I hIk decodeSel ν).localMap v
          (fun q hq => x q v hq) (fun p _ => eZ.symm (sel, data) p) ≠ 0 :=
      fun v hv0 => hne0 (Finset.prod_eq_zero (Finset.mem_univ v) hv0)
    have hv_agree : ∀ (v : V) (p : WirePair V) (hp : v ∈ p.1) (ht : tFlag p = true),
        treeToB tFlag b ht (sel p) =
          treeToB tFlag b (hexEdge v).choose_spec.2 (sel (hexEdge v).choose) := by
      intro v p hp ht
      have hloc := hv_ne0 v
      dsimp only [treeTermNu] at hloc
      have h1fst : ∀ q : WirePair V,
          (finPowAddEquiv (treeBEdge tFlag b q)
            (∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j q)
            (eZ.symm (sel, data) q)).1 = sel q :=
        fun q => congrArg Prod.fst (hsel_split sel data q)
      by_cases h1 : ∀ (p : WirePair V) (hp : v ∈ p.1) (ht : tFlag p = true),
          treeToB tFlag b ht (finPowAddEquiv (treeBEdge tFlag b p)
            (∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p)
            (eZ.symm (sel, data) p)).1 =
            treeToB tFlag b (hexEdge v).choose_spec.2
              (finPowAddEquiv (treeBEdge tFlag b (hexEdge v).choose)
                (∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j (hexEdge v).choose)
                (eZ.symm (sel, data) (hexEdge v).choose)).1
      · have h1p := h1 p hp ht
        rwa [h1fst p, h1fst (hexEdge v).choose] at h1p
      · rw [dif_neg h1] at hloc
        exact absurd rfl hloc
    let cOf (v : V) : Fin (2 ^ b) :=
      treeToB tFlag b (hexEdge v).choose_spec.2 (sel (hexEdge v).choose)
    have hcOf_edge : ∀ (p : WirePair V) (ht : tFlag p = true) (v : V) (hv : v ∈ p.1),
        treeToB tFlag b ht (sel p) = cOf v := fun p ht v hv => hv_agree v p hv ht
    have hcOf_root : ∀ v : V, cOf v = cOf T.root := by
      intro v
      induction hv_lev : T.level v using Nat.strong_induction_on generalizing v with
      | h l ih =>
        by_cases hvr : v = T.root
        · subst hvr; rfl
        · let pv : WirePair V := ⟨s(v, T.parent v),
            Sym2.mk_isDiag_iff.not.mpr (spanningTree_parent_ne T hvr)⟩
          have htpv : tFlag pv = true := htFlag_edge v hvr
          have h1 : treeToB tFlag b htpv (sel pv) = cOf v :=
            hcOf_edge pv htpv v (Sym2.mem_mk_left v (T.parent v))
          have h2 : treeToB tFlag b htpv (sel pv) = cOf (T.parent v) :=
            hcOf_edge pv htpv (T.parent v) (Sym2.mem_mk_right v (T.parent v))
          have hpar := ih (T.level (T.parent v)) (hv_lev ▸ T.parent_level v hvr)
            (T.parent v) rfl
          exact h1.symm.trans (h2.trans hpar)
    have hloc_root := hv_ne0 T.root
    dsimp only [treeTermNu] at hloc_root
    have h1fst_root :
        (finPowAddEquiv (treeBEdge tFlag b (hexEdge T.root).choose)
          (∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j (hexEdge T.root).choose)
          (eZ.symm (sel, data) (hexEdge T.root).choose)).1 = sel (hexEdge T.root).choose :=
      congrArg Prod.fst (hsel_split sel data (hexEdge T.root).choose)
    by_cases h1 : ∀ (p : WirePair V) (hp : T.root ∈ p.1) (ht : tFlag p = true),
        treeToB tFlag b ht (finPowAddEquiv (treeBEdge tFlag b p)
          (∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p)
          (eZ.symm (sel, data) p)).1 =
          treeToB tFlag b (hexEdge T.root).choose_spec.2
            (finPowAddEquiv (treeBEdge tFlag b (hexEdge T.root).choose)
              (∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j (hexEdge T.root).choose)
              (eZ.symm (sel, data) (hexEdge T.root).choose)).1
    · rw [dif_pos h1] at hloc_root
      have hc_eq : treeToB tFlag b (hexEdge T.root).choose_spec.2
          (finPowAddEquiv (treeBEdge tFlag b (hexEdge T.root).choose)
            (∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j (hexEdge T.root).choose)
            (eZ.symm (sel, data) (hexEdge T.root).choose)).1 = cOf T.root :=
        congrArg (treeToB tFlag b (hexEdge T.root).choose_spec.2) h1fst_root
      rw [hc_eq] at hloc_root
      cases hdec : decodeSel (cOf T.root) with
      | none =>
        exfalso
        rw [hdec] at hloc_root
        exact absurd rfl hloc_root
      | some w =>
        rw [hdec] at hloc_root
        dsimp only at hloc_root
        by_cases hw : treeWordType k n w = ν
        · rw [dif_pos hw] at hloc_root
          refine ⟨w, hw, ?_⟩
          have henc : encodeSel w = cOf T.root := hdecode_some_eq (cOf T.root) w hdec
          funext p
          dsimp only [constSel]
          by_cases ht : tFlag p = true
          · rw [dif_pos ht]
            rcases wirePair_exists_endpoints p with ⟨u, _, _, hpu⟩
            have hu : u ∈ p.1 := hpu ▸ Sym2.mem_mk_left _ _
            have hsel_u : treeToB tFlag b ht (sel p) = cOf T.root :=
              (hcOf_edge p ht u hu).trans (hcOf_root u)
            exact Fin.ext (by simpa [treeToB] using congrArg Fin.val (hsel_u.trans henc.symm))
          · rw [dif_neg ht]
            have h0 : treeBEdge tFlag b p = 0 := by simp [treeBEdge, ht]
            have hlt : (sel p).val < 2 ^ 0 := h0 ▸ (sel p).isLt
            ext
            change (sel p).val = 0
            omega
        · rw [dif_neg hw] at hloc_root
          exact absurd rfl hloc_root
    · rw [dif_neg h1] at hloc_root
      exact absurd rfl hloc_root
  have hsel_match : (∑ sel : (p : WirePair V) → Fin (2 ^ treeBEdge tFlag b p),
      ∑ data : (p : WirePair V) → Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p),
        ∏ v : V, (treeTermNu tFlag hexEdge I hIk decodeSel ν).localMap v
          (fun q hq => x q v hq) (fun p _ => eZ.symm (sel, data) p)) =
      ∑ w : Fin n → Fin k, if hw : treeWordType k n w = ν then
        ∑ data : (p : WirePair V) → Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p),
          ∏ v : V, ∏ i : Fin n,
            (I.terms (Fin.cast hIk.symm (w i))).localMap v
              (treeSplitDem D n v (fun q hq => x q v hq) i)
              (fun p _ => treeDataEquiv (treeIsup I hIk) w hw p (data p) i) else 0 := by
    have hdrop : (∑ sel : (p : WirePair V) → Fin (2 ^ treeBEdge tFlag b p),
        ∑ data : (p : WirePair V) → Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p),
          ∏ v : V, (treeTermNu tFlag hexEdge I hIk decodeSel ν).localMap v
            (fun q hq => x q v hq) (fun p _ => eZ.symm (sel, data) p)) =
        ∑ sel ∈ Finset.univ.filter (fun sel =>
            ∃ w : Fin n → Fin k, treeWordType k n w = ν ∧ sel = constSel (encodeSel w)),
          ∑ data : (p : WirePair V) → Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p),
            ∏ v : V, (treeTermNu tFlag hexEdge I hIk decodeSel ν).localMap v
              (fun q hq => x q v hq) (fun p _ => eZ.symm (sel, data) p) := by
      rw [← Finset.sum_filter_of_ne
        (p := fun sel => ∃ w : Fin n → Fin k,
          treeWordType k n w = ν ∧ sel = constSel (encodeSel w))]
      intro sel _ hsum_ne
      contrapose! hsum_ne
      refine Finset.sum_eq_zero fun data _ => ?_
      by_contra hprod_ne
      rcases hsel_zero sel data hprod_ne with ⟨w, hw, hsel⟩
      exact hsum_ne w hw hsel
    have hinj : ∀ (w₁ w₂ : Fin n → Fin k),
        constSel (encodeSel w₁) = constSel (encodeSel w₂) → w₁ = w₂ := by
      intro w₁ w₂ heq
      apply encodeSel.injective
      obtain ⟨p0, _, ht0⟩ := hexEdge T.root
      have hp0 := congrFun heq p0
      dsimp only [constSel] at hp0
      rw [dif_pos ht0, dif_pos ht0] at hp0
      exact Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val hp0)
    have hsum_w : (∑ sel ∈ Finset.univ.filter (fun sel =>
            ∃ w : Fin n → Fin k, treeWordType k n w = ν ∧ sel = constSel (encodeSel w)),
          ∑ data : (p : WirePair V) → Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p),
            ∏ v : V, (treeTermNu tFlag hexEdge I hIk decodeSel ν).localMap v
              (fun q hq => x q v hq) (fun p _ => eZ.symm (sel, data) p)) =
        ∑ w : Fin n → Fin k, if treeWordType k n w = ν then
          ∑ data : (p : WirePair V) → Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p),
            ∏ v : V, (treeTermNu tFlag hexEdge I hIk decodeSel ν).localMap v
              (fun q hq => x q v hq)
              (fun p _ => eZ.symm (constSel (encodeSel w), data) p) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun sel =>
          if h : ∃ w, treeWordType k n w = ν ∧ sel = constSel (encodeSel w) then h.choose
          else fun _ => ⟨0, hk_pos⟩)
        (fun w => constSel (encodeSel w)) ?_ ?_ ?_ ?_ ?_
      · intro sel hsel
        rw [Finset.mem_filter] at hsel
        rw [dif_pos hsel.2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsel.2.choose_spec.1⟩
      · intro w hw
        rw [Finset.mem_filter] at hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, hw.2, rfl⟩⟩
      · intro sel hsel
        rw [Finset.mem_filter] at hsel
        rw [dif_pos hsel.2]
        exact hsel.2.choose_spec.2.symm
      · intro w hw
        rw [Finset.mem_filter] at hw
        have hexw : ∃ w', treeWordType k n w' = ν ∧
            constSel (encodeSel w) = constSel (encodeSel w') := ⟨w, hw.2, rfl⟩
        rw [dif_pos hexw]
        exact hinj _ _ hexw.choose_spec.2.symm
      · intro sel hsel
        rw [Finset.mem_filter] at hsel
        rw [dif_pos hsel.2]
        exact congrArg (fun s => ∑ data : (p : WirePair V) →
            Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p),
          ∏ v : V, (treeTermNu tFlag hexEdge I hIk decodeSel ν).localMap v
            (fun q hq => x q v hq) (fun p _ => eZ.symm (s, data) p))
          hsel.2.choose_spec.2
    refine hdrop.trans (hsum_w.trans ?_)
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : treeWordType k n w = ν
    · rw [if_pos hw, dif_pos hw]
      refine Finset.sum_congr rfl fun data _ => ?_
      refine Finset.prod_congr rfl fun v _ => ?_
      dsimp only [treeTermNu]
      have h1fst : ∀ p : WirePair V,
          (finPowAddEquiv (treeBEdge tFlag b p)
            (∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p)
            (eZ.symm (constSel (encodeSel w), data) p)).1 = constSel (encodeSel w) p :=
        fun p => congrArg Prod.fst (hsel_split (constSel (encodeSel w)) data p)
      have h2snd : ∀ p : WirePair V,
          (finPowAddEquiv (treeBEdge tFlag b p)
            (∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p)
            (eZ.symm (constSel (encodeSel w), data) p)).2 = data p :=
        fun p => congrArg Prod.snd (hsel_split (constSel (encodeSel w)) data p)
      have hcond : ∀ (p : WirePair V) (hp : v ∈ p.1) (ht : tFlag p = true),
          treeToB tFlag b ht (finPowAddEquiv (treeBEdge tFlag b p)
            (∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p)
            (eZ.symm (constSel (encodeSel w), data) p)).1 =
            treeToB tFlag b (hexEdge v).choose_spec.2
              (finPowAddEquiv (treeBEdge tFlag b (hexEdge v).choose)
                (∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j (hexEdge v).choose)
                (eZ.symm (constSel (encodeSel w), data) (hexEdge v).choose)).1 := by
        intro p _ ht
        rw [h1fst p, h1fst (hexEdge v).choose]
        ext
        dsimp only [treeToB, constSel]
        rw [dif_pos ht, dif_pos (hexEdge v).choose_spec.2]
        rfl
      rw [dif_pos hcond]
      have hc0 : treeToB tFlag b (hexEdge v).choose_spec.2
          (finPowAddEquiv (treeBEdge tFlag b (hexEdge v).choose)
            (∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j (hexEdge v).choose)
            (eZ.symm (constSel (encodeSel w), data) (hexEdge v).choose)).1 =
          encodeSel w := by
        rw [h1fst (hexEdge v).choose]
        ext; dsimp only [treeToB, constSel]; rw [dif_pos (hexEdge v).choose_spec.2]; rfl
      rw [hc0, hdecode_encode w]
      dsimp only
      rw [dif_pos hw]
      refine Finset.prod_congr rfl fun i _ => congrArg _ (funext fun p => funext fun _ => ?_)
      exact congrArg (fun t => treeDataEquiv (treeIsup I hIk) w hw p t i) (h2snd p)
    · rw [if_neg hw, dif_neg hw]
  rw [hsel_match]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : treeWordType k n w = ν
  · rw [if_pos hw, dif_pos hw]
    let eData : ((p : WirePair V) →
          Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * treeIsup I hIk j p)) ≃
        ((i : Fin n) → (p : WirePair V) → Fin (2 ^ treeIsup I hIk (w i) p)) :=
      (Equiv.piCongrRight (treeDataEquiv (treeIsup I hIk) w hw)).trans (Equiv.piComm _)
    rw [Fintype.sum_equiv eData
      (fun data => ∏ v : V, ∏ i : Fin n,
        (I.terms (Fin.cast hIk.symm (w i))).localMap v
          (treeSplitDem D n v (fun q hq => x q v hq) i)
          (fun p _ => treeDataEquiv (treeIsup I hIk) w hw p (data p) i))
      (fun z => ∏ i : Fin n, ∏ v : V,
        (I.terms (Fin.cast hIk.symm (w i))).localMap v
          (treeSplitDem D n v (fun q hq => x q v hq) i)
          (fun p _ => z i p))
      (fun data => by
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => rfl)]
    rw [← Fintype.prod_sum (fun (i : Fin n) (zi : (p : WirePair V) →
          Fin (2 ^ treeIsup I hIk (w i) p)) =>
        ∏ v : V, (I.terms (Fin.cast hIk.symm (w i))).localMap v
          (treeSplitDem D n v (fun q hq => x q v hq) i)
          (fun p _ => zi p))]
    rfl
  · rw [if_neg hw, dif_neg hw]

/-- Homogeneous inequality `(3)` for `AdmissibleWireMetric` and any `SpanningTree V`. -/
theorem homog3_of_wireAdmissible {V : Type} [Fintype V] [DecidableEq V]
    (d : AdmissibleWireMetric V) : SatisfiesEq3 d.distMat := by
  classical
  intro D k S T himpl M hM
  have hk_pos : 0 < k := himpl.1
  have hM_nn : 0 ≤ M := by
    have hj0 : Fin k := ⟨0, hk_pos⟩
    have h0 : 0 ≤ wireDot d.distMat (S hj0) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (d.nonneg u v) (Nat.cast_nonneg _)
    exact le_trans h0 (hM hj0)
  have hL_nn : 0 ≤ treeLength d.distMat T :=
    Finset.sum_nonneg fun v _ => d.nonneg v (T.parent v)
  have hlogk_nn : 0 ≤ Real.logb 2 (k : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hk_pos)
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hD0 : wireDot d.distMat D = 0 := by
      unfold wireDot
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      rw [Subsingleton.elim u v, d.diag_zero, zero_mul]
    rw [hD0]
    nlinarith
  by_cases hk1 : k = 1
  · have hadm := d.wire_admissible D k S himpl
    have hj0 : ∀ j : Fin k, j = ⟨0, hk_pos⟩ := fun j =>
      Fin.ext (by have := j.isLt; omega)
    have hsum1 : (∑ j : Fin k, (2 : ℝ) ^ wireDot d.distMat (S j)) =
        (2 : ℝ) ^ wireDot d.distMat (S ⟨0, hk_pos⟩) := by
      rw [Finset.sum_eq_single ⟨0, hk_pos⟩]
      · intro j _ hne; exact absurd (hj0 j) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, Real.logb_rpow (by norm_num) (by norm_num)] at hadm
    have hlog1 : Real.logb 2 (k : ℝ) = 0 := by rw [hk1, Nat.cast_one, Real.logb_one]
    rw [hlog1, mul_zero, add_zero]
    exact le_trans hadm (hM ⟨0, hk_pos⟩)
  have hk2 : 2 ≤ k := by omega
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let d' := metricPairCost d
  have hd'_nn : ∀ p : WirePair V, 0 ≤ d' p := metricPairCost_nonneg d
  let Gc := completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)
  obtain ⟨I, hIk, hIS⟩ := isWireImpl_to_isCompleteWireImpl himpl
  let tFlag : WirePair V → Bool := fun p =>
    decide (∃ v : V, ∃ _ : v ≠ T.root, s(v, T.parent v) = p.1)
  have htFlag_edge : ∀ (v : V) (hv : v ≠ T.root),
      tFlag ⟨s(v, T.parent v),
        Sym2.mk_isDiag_iff.not.mpr (spanningTree_parent_ne T hv)⟩ = true :=
    fun v hv => decide_eq_true ⟨v, hv, rfl⟩
  have htFlag_sum : (∑ p : WirePair V, if tFlag p then d' p else 0) =
      treeLength d.distMat T := by
    unfold treeLength
    have hex : ∀ p : WirePair V,
        (if tFlag p then d' p else 0) =
          ∑ v ∈ Finset.univ.erase T.root, if s(v, T.parent v) = p.1 then d' p else 0 := by
      intro p
      by_cases hp : tFlag p = true
      · rw [if_pos hp]
        have hp' : ∃ v : V, v ≠ T.root ∧ s(v, T.parent v) = p.1 := by
          simpa [tFlag] using hp
        rcases hp' with ⟨v0, hv0, hve⟩
        rw [Finset.sum_eq_single v0]
        · rw [if_pos hve]
        · intro w hw hne
          have hw' : w ≠ T.root := (Finset.mem_erase.mp hw).1
          rw [if_neg]
          intro hwe
          exact hne (spanningTree_edge_inj T hw' hv0 (hwe.trans hve.symm))
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ v0⟩) h
      · rw [if_neg hp]
        symm
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [if_neg]
        intro hve
        apply hp
        exact decide_eq_true ⟨v, (Finset.mem_erase.mp hv).1, hve⟩
    simp_rw [hex]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_ne : v ≠ T.root := (Finset.mem_erase.mp hv).1
    let pv : WirePair V := ⟨s(v, T.parent v),
      Sym2.mk_isDiag_iff.not.mpr (spanningTree_parent_ne T hv_ne)⟩
    rw [Finset.sum_eq_single pv]
    · rw [if_pos rfl]
      exact metricPairCost_mk d (spanningTree_parent_ne T hv_ne)
    · intro p _ hne
      rw [if_neg fun h => hne (Subtype.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ pv) h
  have hexEdge : ∀ v : V, ∃ p : WirePair V, v ∈ p.1 ∧ tFlag p = true := by
    intro v
    by_cases hv : v = T.root
    · subst hv
      obtain ⟨y, hy_ne, hy_par⟩ := spanningTree_root_has_child T
      let py : WirePair V := ⟨s(y, T.parent y),
        Sym2.mk_isDiag_iff.not.mpr (spanningTree_parent_ne T hy_ne)⟩
      refine ⟨py, ?_, htFlag_edge y hy_ne⟩
      rw [← hy_par]
      exact Sym2.mem_mk_right y (T.parent y)
    · let pv : WirePair V := ⟨s(v, T.parent v),
        Sym2.mk_isDiag_iff.not.mpr (spanningTree_parent_ne T hv)⟩
      exact ⟨pv, Sym2.mem_mk_left v (T.parent v), htFlag_edge v hv⟩
  have hstep_m : ∀ m : ℕ, 1 ≤ m →
      wireDot d.distMat D ≤ M + treeLength d.distMat T * Real.logb 2 (k : ℝ) +
        (k * Real.logb 2 (((m * m : ℕ) : ℝ) + 1) + treeLength d.distMat T) /
          ((m * m : ℕ) : ℝ) := by
    intro m hm1
    let n : ℕ := m * m
    have hn_pos : 0 < n := Nat.mul_pos hm1 hm1
    have hTV_card : Fintype.card (TreeTypeVec k n) ≤ (n + 1) ^ k := by
      calc Fintype.card (TreeTypeVec k n)
          ≤ Fintype.card (Fin k → Fin (n + 1)) :=
            Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        _ = (n + 1) ^ k := by simp
    have hTV_ne : Nonempty (TreeTypeVec k n) := by
      let ν0 : Fin k → Fin (n + 1) := fun j =>
        if j.val = 0 then ⟨n, Nat.lt_succ_self n⟩ else ⟨0, Nat.zero_lt_succ n⟩
      refine ⟨⟨ν0, ?_⟩⟩
      rw [Finset.sum_eq_single ⟨0, hk_pos⟩]
      · simp [ν0]
      · intro j _ hj; simp [ν0, Fin.ext_iff.not.mp hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    let b : ℕ := Nat.clog 2 (Fintype.card (Fin n → Fin k))
    have hb_le : (b : ℝ) ≤ (n : ℝ) * Real.logb 2 (k : ℝ) + 1 := by
      have hcard_pos : 0 < Fintype.card (Fin n → Fin k) :=
        Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hk_pos⟩⟩
      have hcard_fn : Fintype.card (Fin n → Fin k) = k ^ n := by simp
      have hclog := nat_clog_two_le_logb_add_one hcard_pos
      have hpow :
          Real.logb 2 (Fintype.card (Fin n → Fin k) : ℝ) = (n : ℝ) * Real.logb 2 (k : ℝ) := by
        rw [hcard_fn, Nat.cast_pow, ← Real.rpow_natCast,
          Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
      linarith
    have hcard_le_pow : Fintype.card (Fin n → Fin k) ≤ 2 ^ b := Nat.le_pow_clog (by norm_num) _
    let eSel := Fintype.equivFin (Fin n → Fin k)
    let encodeSel : (Fin n → Fin k) ↪ Fin (2 ^ b) :=
      eSel.toEmbedding.trans (Fin.castLEEmb hcard_le_pow)
    let decodeSel (c : Fin (2 ^ b)) : Option (Fin n → Fin k) :=
      if hc : c.val < Fintype.card (Fin n → Fin k) then
        some (eSel.symm ⟨c.val, hc⟩)
      else none
    have hdecode_encode : ∀ w : Fin n → Fin k, decodeSel (encodeSel w) = some w := by
      intro w
      have hlt : (encodeSel w).val < Fintype.card (Fin n → Fin k) := (eSel w).isLt
      dsimp only [decodeSel]
      rw [dif_pos hlt]
      congr 1
      have hval : (⟨(encodeSel w).val, hlt⟩ : Fin (Fintype.card (Fin n → Fin k))) = eSel w := by
        ext; rfl
      rw [hval]
      exact eSel.symm_apply_apply w
    have hdecode_some_eq : ∀ c w, decodeSel c = some w → encodeSel w = c := by
      intro c w hc
      dsimp only [decodeSel] at hc
      split_ifs at hc with hlt
      · simp only [Option.some.injEq] at hc
        subst hc
        ext
        dsimp only [encodeSel, Equiv.toEmbedding_apply, Fin.castLEEmb_apply,
          Function.Embedding.trans_apply, Fin.val_castLE]
        simp
    let bEdge (p : WirePair V) : ℕ := if tFlag p then b else 0
    let Isup (j : Fin k) (p : WirePair V) : ℕ := (I.terms (Fin.cast hIk.symm j)).sup p
    let supNu (ν : TreeTypeVec k n) (p : WirePair V) : ℕ :=
      bEdge p + ∑ j : Fin k, (ν.1 j).val * Isup j p
    let eTV := Fintype.equivFin (TreeTypeVec k n)
    let Ic : WireImpl Gc (n • symmCap D) :=
      { k := Fintype.card (TreeTypeVec k n)
        k_pos := Fintype.card_pos
        terms := fun idx =>
          treeTermNu tFlag hexEdge I hIk decodeSel (eTV.symm idx)
        correct := fun x => by
          rw [Fintype.sum_equiv eTV.symm
            (fun idx =>
              (treeTermNu tFlag hexEdge I hIk decodeSel (eTV.symm idx)).eval x)
            (fun ν => (treeTermNu tFlag hexEdge I hIk decodeSel ν).eval x)
            (fun _ => rfl)]
          simp_rw [treeTermNu_eval T hk_pos tFlag htFlag_edge hexEdge I hIk encodeSel
            decodeSel hdecode_encode hdecode_some_eq]
          have hswap : (∑ ν : TreeTypeVec k n, ∑ w : Fin n → Fin k,
                if treeWordType k n w = ν then
                  ∏ i : Fin n,
                    (I.terms (Fin.cast hIk.symm (w i))).eval (treeSplitAssign (symmCap D) n x i)
                else 0) =
              ∑ w : Fin n → Fin k,
                ∏ i : Fin n,
                  (I.terms (Fin.cast hIk.symm (w i))).eval (treeSplitAssign (symmCap D) n x i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_eq_single (treeWordType k n w)]
            · rw [if_pos rfl]
            · intro ν' _ hne; rw [if_neg hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hswap]
          have hprod : (∑ w : Fin n → Fin k, ∏ i : Fin n,
                (I.terms (Fin.cast hIk.symm (w i))).eval (treeSplitAssign (symmCap D) n x i)) =
              ∏ i : Fin n, ∑ j : Fin k,
                (I.terms (Fin.cast hIk.symm j)).eval (treeSplitAssign (symmCap D) n x i) := by
            rw [Fintype.prod_sum]
          rw [hprod]
          have hfactor : ∀ i : Fin n,
              (∑ j : Fin k,
                  (I.terms (Fin.cast hIk.symm j)).eval (treeSplitAssign (symmCap D) n x i)) =
                wireArray V (symmCap D) (treeSplitAssign (symmCap D) n x i) := by
            intro i
            rw [Fintype.sum_equiv (finCongr hIk.symm)
              (fun j =>
                (I.terms (Fin.cast hIk.symm j)).eval (treeSplitAssign (symmCap D) n x i))
              (fun j => (I.terms j).eval (treeSplitAssign (symmCap D) n x i)) (fun _ => rfl)]
            exact I.correct (treeSplitAssign (symmCap D) n x i)
          simp_rw [hfactor]
          unfold wireArray
          by_cases hmatch : ∀ (p : WirePair V) (u v : V) (hu : u ∈ p.1) (hv : v ∈ p.1),
              x p u hu = x p v hv
          · rw [if_pos hmatch]
            refine Finset.prod_eq_one fun i _ => ?_
            rw [if_pos]
            intro p u v hu hv
            dsimp only [treeSplitAssign, treeSplitDem]
            exact congrArg (fun a => (finPowMulEquiv n (symmCap D p)
              (Fin.cast (congrArg (2 ^ ·) (by simp [Pi.smul_apply, smul_eq_mul])) a)) i)
              (hmatch p u v hu hv)
          · rw [if_neg hmatch]
            push Not at hmatch
            rcases hmatch with ⟨p₀, u₀, v₀, hu₀, hv₀, hne⟩
            have hne' :
                (Fin.cast (congrArg (2 ^ ·) (by simp [Pi.smul_apply, smul_eq_mul]))
                  (x p₀ u₀ hu₀) : Fin (2 ^ (n * symmCap D p₀))) ≠
                Fin.cast (congrArg (2 ^ ·) (by simp [Pi.smul_apply, smul_eq_mul]))
                  (x p₀ v₀ hv₀) :=
              fun hc => hne (Fin.ext (congrArg Fin.val hc))
            have hne_fin : (finPowMulEquiv n (symmCap D p₀))
                  (Fin.cast (congrArg (2 ^ ·) (by simp [Pi.smul_apply, smul_eq_mul]))
                    (x p₀ u₀ hu₀)) ≠
                (finPowMulEquiv n (symmCap D p₀))
                  (Fin.cast (congrArg (2 ^ ·) (by simp [Pi.smul_apply, smul_eq_mul]))
                    (x p₀ v₀ hv₀)) :=
              (finPowMulEquiv n (symmCap D p₀)).injective.ne hne'
            have hex_i : ∃ i0 : Fin n,
                treeSplitAssign (symmCap D) n x i0 p₀ u₀ hu₀ ≠
                  treeSplitAssign (symmCap D) n x i0 p₀ v₀ hv₀ := by
              by_contra hall
              push Not at hall
              apply hne_fin
              funext i0
              exact hall i0
            rcases hex_i with ⟨i0, hi0⟩
            refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
            exact if_neg fun h => hi0 (h p₀ u₀ v₀ hu₀ hv₀) }
    have hc_isComp : IsCompleteWireImpl V (n • symmCap D) (fun idx => (Ic.terms idx).sup) :=
      ⟨Ic, rfl, fun _ => rfl⟩
    have himpl_n := isCompleteWireImpl_to_isWireImpl eV hc_isComp
    have hadm_n := d.wire_admissible _ Ic.k _ himpl_n
    have hp_pair : ∀ p : WirePair V, pairDist d.distMat d.symm p = d' p := by
      intro p
      rcases wirePair_exists_endpoints p with ⟨u, v, huv, hp⟩
      have hp' : p = mkWirePair huv := Subtype.ext hp
      subst hp'
      exact (pairDist_mkWirePair d.distMat d.symm huv).trans (metricPairCost_mk d huv).symm
    have hLHS_n : wireDot d.distMat (orientCap eV (n • symmCap D)) =
        (n : ℝ) * wireDot d.distMat D := by
      rw [wireDot_orientCap_gen eV d.distMat d.symm,
        wireDot_symmCap_gen d.distMat d.symm d.diag_zero]
      simp_rw [hp_pair]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      change d' p * ((n * symmCap D p : ℕ) : ℝ) = _
      push_cast
      ring
    have hM' : ∀ j : Fin k,
        (∑ p : WirePair V, d' p * (Isup j p : ℝ)) ≤ M := by
      intro j
      have hj' := hM j
      have hsupj : Isup j = symmCap (S j) :=
        funext fun p => congrFun (hIS j) p
      rw [wireDot_symmCap_gen d.distMat d.symm d.diag_zero] at hj'
      simp_rw [hp_pair] at hj'
      rwa [hsupj]
    have hsup_idx : ∀ idx : Fin Ic.k,
        wireDot d.distMat (orientCap eV (Ic.terms idx).sup) ≤
          (n : ℝ) * M + (n : ℝ) * treeLength d.distMat T * Real.logb 2 (k : ℝ) +
            treeLength d.distMat T := by
      intro idx
      change wireDot d.distMat (orientCap eV (fun p : WirePair V => (Ic.terms idx).sup p)) ≤ _
      rw [wireDot_orientCap_gen eV d.distMat d.symm]
      simp_rw [hp_pair]
      let ν : TreeTypeVec k n := eTV.symm idx
      change (∑ p : WirePair V, d' p * (supNu ν p : ℝ)) ≤ _
      have hsplit_sum : (∑ p : WirePair V, d' p * (supNu ν p : ℝ)) =
          (b : ℝ) * (∑ p : WirePair V, if tFlag p then d' p else 0) +
            ∑ j : Fin k, ((ν.1 j).val : ℝ) *
              (∑ p : WirePair V, d' p * (Isup j p : ℝ)) := by
        have hpt : ∀ p : WirePair V, d' p * (supNu ν p : ℝ) =
            (b : ℝ) * (if tFlag p then d' p else 0) +
              ∑ j : Fin k, ((ν.1 j).val : ℝ) *
                (d' p * (Isup j p : ℝ)) := by
          intro p
          dsimp only [supNu, bEdge]
          by_cases ht : tFlag p = true
          · rw [if_pos ht, if_pos ht]
            push_cast
            rw [mul_add, Finset.mul_sum]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun j _ => by ring
          · rw [if_neg ht, if_neg ht, zero_add, mul_zero, zero_add]
            push_cast
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.mul_sum]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hsplit_sum, htFlag_sum]
      have hsum_ν : (∑ j : Fin k, ((ν.1 j).val : ℝ)) = (n : ℝ) := by
        exact_mod_cast ν.2
      have hM_sum : (∑ j : Fin k, ((ν.1 j).val : ℝ) *
            (∑ p : WirePair V, d' p * (Isup j p : ℝ))) ≤
          (n : ℝ) * M := by
        calc ∑ j : Fin k, ((ν.1 j).val : ℝ) *
              (∑ p : WirePair V, d' p * (Isup j p : ℝ))
            ≤ ∑ j : Fin k, ((ν.1 j).val : ℝ) * M :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM' j) (Nat.cast_nonneg _)
          _ = (∑ j : Fin k, ((ν.1 j).val : ℝ)) * M := (Finset.sum_mul _ _ _).symm
          _ = (n : ℝ) * M := by rw [hsum_ν]
      have hL_bd : (b : ℝ) * treeLength d.distMat T ≤
          ((n : ℝ) * Real.logb 2 (k : ℝ) + 1) * treeLength d.distMat T :=
        mul_le_mul_of_nonneg_right hb_le hL_nn
      linarith
    let C : ℝ := (n : ℝ) * M + (n : ℝ) * treeLength d.distMat T * Real.logb 2 (k : ℝ) +
      treeLength d.distMat T
    have hsum_pow : (∑ idx : Fin Ic.k,
          (2 : ℝ) ^ wireDot d.distMat (orientCap eV (Ic.terms idx).sup)) ≤
        ((n + 1 : ℝ) ^ k) * (2 : ℝ) ^ C := by
      have h1 : (∑ idx : Fin Ic.k,
            (2 : ℝ) ^ wireDot d.distMat (orientCap eV (Ic.terms idx).sup)) ≤
          ∑ _ : Fin Ic.k, (2 : ℝ) ^ C :=
        Finset.sum_le_sum fun idx _ => Real.rpow_le_rpow_of_exponent_le (by norm_num) (hsup_idx idx)
      have hcardR : (Ic.k : ℝ) ≤ (n + 1 : ℝ) ^ k := by
        have hkIc : Ic.k = Fintype.card (TreeTypeVec k n) := rfl
        rw [hkIc]
        exact_mod_cast hTV_card
      calc ∑ idx : Fin Ic.k, (2 : ℝ) ^ wireDot d.distMat (orientCap eV (Ic.terms idx).sup)
          ≤ (Ic.k : ℝ) * (2 : ℝ) ^ C := by simpa using h1
        _ ≤ ((n + 1 : ℝ) ^ k) * (2 : ℝ) ^ C :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
    have hpos_sum : 0 < ∑ idx : Fin Ic.k,
        (2 : ℝ) ^ wireDot d.distMat (orientCap eV (Ic.terms idx).sup) := by
      have h0 : Fin Ic.k := ⟨0, Ic.k_pos⟩
      exact Finset.sum_pos (fun _ _ => by positivity) ⟨h0, Finset.mem_univ h0⟩
    have hlog_le : (n : ℝ) * wireDot d.distMat D ≤
        (k : ℝ) * Real.logb 2 ((n : ℝ) + 1) + C := by
      rw [← hLHS_n]
      refine le_trans hadm_n ?_
      refine le_trans (Real.logb_le_logb_of_le (by norm_num) hpos_sum hsum_pow) ?_
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_rpow (by norm_num) (by norm_num)]
      have hpow : Real.logb 2 ((n + 1 : ℝ) ^ k) = (k : ℝ) * Real.logb 2 ((n : ℝ) + 1) := by
        rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
      rw [hpow]
    have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    rw [← le_div_iff₀' hn_posR] at hlog_le
    dsimp only [C] at hlog_le
    have heq_rhs : ((k : ℝ) * Real.logb 2 ((n : ℝ) + 1) +
        ((n : ℝ) * M + (n : ℝ) * treeLength d.distMat T * Real.logb 2 (k : ℝ) +
          treeLength d.distMat T)) / (n : ℝ) =
        M + treeLength d.distMat T * Real.logb 2 (k : ℝ) +
          (k * Real.logb 2 (((m * m : ℕ) : ℝ) + 1) + treeLength d.distMat T) /
            ((m * m : ℕ) : ℝ) := by
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
      dsimp only [n]
      push_cast
      field_simp [hne]
      ring
    rwa [heq_rhs] at hlog_le
  have hlog_bound : ∀ m : ℕ, 1 ≤ m →
      Real.logb 2 (((m * m : ℕ) : ℝ) + 1) ≤ (4 / Real.log 2) * (m : ℝ) := by
    intro m hm
    let y : ℝ := ((m * m : ℕ) : ℝ) + 1
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hy_pos : 0 < y := by positivity
    have hsq_le : Real.sqrt y ≤ 2 * (m : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      dsimp only [y]
      push_cast
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
    have hlog_y : Real.log y = 2 * Real.log (Real.sqrt y) := by
      conv_lhs => rw [← Real.sq_sqrt (le_of_lt hy_pos)]
      rw [Real.log_pow]
      norm_num
    have hlog_sqrt : Real.log (Real.sqrt y) ≤ Real.sqrt y := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    have : (4 / Real.log 2) * (m : ℝ) * Real.log 2 = 4 * (m : ℝ) := by
      field_simp [ne_of_gt hlog2_pos]
    rw [this]
    linarith
  apply le_of_forall_pos_lt_add
  intro ε hε
  let A : ℝ := (k : ℝ) * (4 / Real.log 2) + treeLength d.distMat T
  have hA_nn : 0 ≤ A := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (A / ε + 1)
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) ≤ A / ε := div_nonneg hA_nn (le_of_lt hε)
    have hmR : (1 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast le_of_lt hmR
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hAm : A / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm_posR]
    have h1 : A / ε < (m : ℝ) := by linarith
    rwa [div_lt_iff₀ hε, mul_comm] at h1
  have hstep := hstep_m m hm1
  have hrem : ((k : ℝ) * Real.logb 2 (((m * m : ℕ) : ℝ) + 1) + treeLength d.distMat T) /
      ((m * m : ℕ) : ℝ) ≤ A / (m : ℝ) := by
    have hm2_pos : (0 : ℝ) < ((m * m : ℕ) : ℝ) := by
      push_cast; exact mul_pos hm_posR hm_posR
    have hnum : (k : ℝ) * Real.logb 2 (((m * m : ℕ) : ℝ) + 1) + treeLength d.distMat T ≤
        A * (m : ℝ) := by
      have hk_b := mul_le_mul_of_nonneg_left (hlog_bound m hm1) (Nat.cast_nonneg k)
      have hL_m : treeLength d.distMat T ≤ treeLength d.distMat T * (m : ℝ) :=
        le_mul_of_one_le_right hL_nn (by exact_mod_cast hm1)
      dsimp only [A]
      linarith
    calc ((k : ℝ) * Real.logb 2 (((m * m : ℕ) : ℝ) + 1) + treeLength d.distMat T) /
          ((m * m : ℕ) : ℝ)
        ≤ (A * (m : ℝ)) / ((m : ℝ) * (m : ℝ)) := by
          push_cast at hnum hm2_pos ⊢
          exact div_le_div_of_nonneg_right hnum (le_of_lt hm2_pos)
      _ = A / (m : ℝ) := by field_simp [ne_of_gt hm_posR]
  linarith

/-! ### Section 2: `eq4_of_eq3` -/

private noncomputable def reachSet {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (root : V) : ℕ → Finset V
  | 0 => {root}
  | n + 1 =>
    letI := G.fintypeE
    reachSet G root n ∪ Finset.univ.filter fun v =>
      ∃ u ∈ reachSet G root n, ∃ e : G.E, u ∈ G.ends e ∧ v ∈ G.ends e

private lemma reachSet_exists {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (root v : V) : ∃ n : ℕ, v ∈ reachSet G root n := by
  classical
  have hconn := G.connected root v
  induction hconn with
  | refl => exact ⟨0, by simp [reachSet]⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨n, hn⟩
    rcases hbc with ⟨e, hb, hc⟩
    refine ⟨n + 1, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)⟩
    exact ⟨b, hn, e, hb, hc⟩

private lemma reachSet_parent {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (root v : V) (hv : v ≠ root) :
    let h := reachSet_exists G root v
    let k := Nat.find h
    ∃ u : V, u ∈ reachSet G root (k - 1) ∧ ∃ e : G.E, u ∈ G.ends e ∧ v ∈ G.ends e := by
  classical
  intro h k
  have hk_mem : v ∈ reachSet G root k := Nat.find_spec h
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    rw [hk0, reachSet, Finset.mem_singleton] at hk_mem
    exact hv hk_mem
  have hk_eq : k = (k - 1) + 1 := (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk_ne0)).symm
  have hk_prev : v ∉ reachSet G root (k - 1) :=
    Nat.find_min h (Nat.sub_lt (Nat.pos_of_ne_zero hk_ne0) Nat.one_pos)
  rw [hk_eq, reachSet, Finset.mem_union] at hk_mem
  rcases hk_mem with hprev | hfilt
  · exact absurd hprev hk_prev
  · exact (Finset.mem_filter.mp hfilt).2

private noncomputable def spanningTreeOfGraph {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (root : V) :
    { T : SpanningTree V //
      T.root = root ∧ ∀ v : V, v ≠ root → ∃ e : G.E, G.ends e = s(v, T.parent v) } := by
  classical
  let level : V → ℕ := fun v => Nat.find (reachSet_exists G root v)
  let parent : V → V := fun v =>
    if hv : v = root then root else (reachSet_parent G root v hv).choose
  have hroot_lev : level root = 0 :=
    Nat.le_zero.mp (Nat.find_le (by simp [reachSet]))
  have hpar_lev : ∀ v : V, v ≠ root → level (parent v) < level v := by
    intro v hv
    have hp := (reachSet_parent G root v hv).choose_spec.1
    have hle : Nat.find (reachSet_exists G root (parent v)) ≤
        Nat.find (reachSet_exists G root v) - 1 :=
      Nat.find_le (by dsimp only [parent]; rw [dif_neg hv]; exact hp)
    have hne0 : Nat.find (reachSet_exists G root v) ≠ 0 := by
      intro hk0
      have hmem := Nat.find_spec (reachSet_exists G root v)
      rw [hk0, reachSet, Finset.mem_singleton] at hmem
      exact hv hmem
    have hpos : 0 < Nat.find (reachSet_exists G root v) := Nat.pos_of_ne_zero hne0
    change Nat.find (reachSet_exists G root (parent v)) < Nat.find (reachSet_exists G root v)
    omega
  refine ⟨⟨root, parent, level, hroot_lev, hpar_lev⟩, rfl, fun v hv => ?_⟩
  rcases (reachSet_parent G root v hv).choose_spec.2 with ⟨e, hu, hve⟩
  have hne : parent v ≠ v := by
    intro h
    have hlt := hpar_lev v hv
    rw [h] at hlt
    exact Nat.lt_irrefl _ hlt
  have hpar_eq : parent v = (reachSet_parent G root v hv).choose := dif_neg hv
  rw [← hpar_eq] at hu
  rcases Quot.exists_rep (G.ends e) with ⟨⟨a, b⟩, hab⟩
  change s(a, b) = G.ends e at hab
  rw [← hab] at hu hve
  simp only [Sym2.mem_iff] at hu hve
  refine ⟨e, ?_⟩
  rcases hu with hua | hub <;> rcases hve with hva | hvb
  · exact absurd (hua.trans hva.symm) hne
  · rw [← hab, ← hua, ← hvb, Sym2.eq_swap]
  · rw [← hab, ← hub, ← hva]
  · exact absurd (hub.trans hvb.symm) hne

/-- Midpoint convexity `(4)` follows from `SatisfiesEq3` via `midpoint_ineq_eq4`. -/
theorem eq4_of_eq3 {V : Type} [Fintype V] [DecidableEq V] (d : V → V → ℝ)
    (hsym : ∀ x y, d x y = d y x)
    (hdiag : ∀ x, d x x = 0)
    (hnn : ∀ x y, 0 ≤ d x y)
    (_htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hsat : SatisfiesEq3 d)
    (A₀ A₁ U B₀ B₁ Vp : V)
    (hUA₀ : d A₀ U = d A₀ A₁ / 2) (hUA₁ : d U A₁ = d A₀ A₁ / 2)
    (hVB₀ : d B₀ Vp = d B₀ B₁ / 2) (hVB₁ : d Vp B₁ = d B₀ B₁ / 2) :
    d U Vp ≤ (d A₀ B₀ + d A₁ B₁) / 2 := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let dp := pairDist d hsym
  have hadm : HomogeneousAdmissible V dp := by
    refine ⟨fun p => ?_, fun G hprice D I M hM => ?_⟩
    · rcases wirePair_exists_endpoints p with ⟨u, v, huv, hp⟩
      have hp' : p = mkWirePair huv := Subtype.ext hp
      subst hp'
      dsimp only [dp]
      rw [pairDist_mkWirePair]
      exact hnn u v
    · obtain ⟨T, hTroot, hTedge⟩ := spanningTreeOfGraph G A₀
      let edgeOf (v : { v : V // v ≠ T.root }) : G.E :=
        (hTedge v.1 (hTroot ▸ v.2)).choose
      have hedgeOf_ends : ∀ v : { v : V // v ≠ T.root },
          G.ends (edgeOf v) = s(v.1, T.parent v.1) :=
        fun v => (hTedge v.1 (hTroot ▸ v.2)).choose_spec
      have hedgeOf_inj : Function.Injective edgeOf := by
        intro v w hvw
        apply Subtype.ext
        have heq := (hedgeOf_ends v).symm.trans ((congrArg G.ends hvw).trans (hedgeOf_ends w))
        exact spanningTree_edge_inj T v.2 w.2 heq
      have htree_le : treeLength d T ≤ ∑ e : G.E, G.price e := by
        unfold treeLength
        have hsum1 : (∑ v ∈ Finset.univ.erase T.root, d v (T.parent v)) =
            ∑ v : { v : V // v ≠ T.root }, d v.1 (T.parent v.1) :=
          Finset.sum_subtype (Finset.univ.erase T.root)
            (fun v => Finset.mem_erase.trans (and_iff_left (Finset.mem_univ v)))
            (fun v => d v (T.parent v))
        have hsum2 : (∑ v : { v : V // v ≠ T.root }, d v.1 (T.parent v.1)) ≤
            ∑ v : { v : V // v ≠ T.root }, G.price (edgeOf v) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hpv := hprice (edgeOf v)
          rw [hedgeOf_ends v, sym2Dist_pairDist_eq d hsym hdiag] at hpv
          exact hpv
        have hsum3 : (∑ v : { v : V // v ≠ T.root }, G.price (edgeOf v)) =
            ∑ e ∈ Finset.univ.image edgeOf, G.price e :=
          (Finset.sum_image (fun v _ w _ h => hedgeOf_inj h)).symm
        have hsum4 : (∑ e ∈ Finset.univ.image edgeOf, G.price e) ≤ ∑ e : G.E, G.price e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun e _ _ => G.price_nonneg e)
        linarith
      obtain ⟨Ic, hk_eq, hsup_eq⟩ := wireImpl_pushToComplete G D I
      have hc : IsCompleteWireImpl V D (fun j => (Ic.terms j).sup) := ⟨Ic, rfl, fun _ => rfl⟩
      have himpl := isCompleteWireImpl_to_isWireImpl eV hc
      have hdot_S : ∀ j : Fin Ic.k,
          wireDot d (orientCap eV (fun p : WirePair V => (Ic.terms j).sup p)) ≤ M := by
        intro j
        rw [wireDot_orientCap_gen eV d hsym]
        have hsupj : (∑ p : WirePair V, dp p * ((Ic.terms j).sup p : ℝ)) ≤
            ∑ e : G.E, G.price e * ((I.terms (Fin.cast hk_eq j)).sup e : ℝ) := by
          simp_rw [hsup_eq j]
          have hrewrite : ∀ p : WirePair V,
              dp p * ((∑ e ∈ @Finset.univ G.E G.fintypeE,
                if G.ends e = p.1 then (I.terms (Fin.cast hk_eq j)).sup e else 0 : ℕ) : ℝ) =
              ∑ e : G.E, if G.ends e = p.1 then
                sym2Dist dp (G.ends e) * ((I.terms (Fin.cast hk_eq j)).sup e : ℝ) else 0 := by
            intro p
            rw [Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            split_ifs with he
            · rw [← sym2Dist_wirePair dp p, he]
            · rw [Nat.cast_zero, mul_zero]
          change (∑ p : WirePair V, dp p * ((∑ e ∈ @Finset.univ G.E G.fintypeE,
              if G.ends e = p.1 then (I.terms (Fin.cast hk_eq j)).sup e else 0 : ℕ) : ℝ)) ≤ _
          simp_rw [hrewrite]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases hd : (G.ends e).IsDiag
          · have hzero : ∀ p : WirePair V, G.ends e ≠ p.1 := fun p he => p.2 (he ▸ hd)
            simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
            exact mul_nonneg (G.price_nonneg e) (Nat.cast_nonneg _)
          · let pe : WirePair V := ⟨G.ends e, hd⟩
            rw [Finset.sum_eq_single pe]
            · rw [if_pos rfl]
              exact mul_le_mul_of_nonneg_right (hprice e) (Nat.cast_nonneg _)
            · intro p _ hne
              rw [if_neg fun he => hne (Subtype.ext he.symm)]
            · intro h; exact absurd (Finset.mem_univ pe) h
        exact le_trans hsupj (hM (Fin.cast hk_eq j))
      have hsat_res := hsat (orientCap eV D) Ic.k
        (fun j => orientCap eV (fun p : WirePair V => (Ic.terms j).sup p)) T himpl M hdot_S
      change wireDot d (orientCap eV D) ≤ _ at hsat_res
      rw [wireDot_orientCap_gen eV d hsym] at hsat_res
      have hlog_nn : 0 ≤ Real.logb 2 (Ic.k : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast Ic.k_pos)
      have hmul : treeLength d T * Real.logb 2 (Ic.k : ℝ) ≤
          (∑ e : G.E, G.price e) * Real.logb 2 (I.k : ℝ) := by
        rw [hk_eq]
        exact mul_le_mul_of_nonneg_right htree_le (hk_eq ▸ hlog_nn)
      linarith
  have h1 : sym2Dist dp s(A₀, U) ≤ sym2Dist dp s(A₀, A₁) / 2 := by
    simp only [dp, sym2Dist_pairDist_eq d hsym hdiag]; exact le_of_eq hUA₀
  have h2 : sym2Dist dp s(A₁, U) ≤ sym2Dist dp s(A₀, A₁) / 2 := by
    simp only [dp, sym2Dist_pairDist_eq d hsym hdiag]; rw [hsym A₁ U]; exact le_of_eq hUA₁
  have h3 : sym2Dist dp s(B₀, Vp) ≤ sym2Dist dp s(B₀, B₁) / 2 := by
    simp only [dp, sym2Dist_pairDist_eq d hsym hdiag]; exact le_of_eq hVB₀
  have h4 : sym2Dist dp s(B₁, Vp) ≤ sym2Dist dp s(B₀, B₁) / 2 := by
    simp only [dp, sym2Dist_pairDist_eq d hsym hdiag]; rw [hsym B₁ Vp]; exact le_of_eq hVB₁
  have hres := midpoint_ineq_eq4 dp hadm A₀ A₁ U B₀ B₁ Vp h1 h2 h3 h4
  simpa only [dp, sym2Dist_pairDist_eq d hsym hdiag] using hres

/-! ### Section 3: `midpoint_extension_wireAdmissible` -/

/-- Construct an `AdmissibleWireMetric V` from an `IsAdmissibleWireCost V d_pair`. -/
noncomputable def admissibleWireMetricOfCost {V : Type} [Fintype V] [DecidableEq V]
    (d_pair : WirePair V → ℝ) (hadm : IsAdmissibleWireCost V d_pair) :
    AdmissibleWireMetric V where
  distMat := pairDistMatrix d_pair
  nonneg x y := by
    change 0 ≤ sym2Dist d_pair s(x, y)
    exact sym2Dist_nonneg d_pair hadm.1 _
  symm x y := by
    change sym2Dist d_pair s(x, y) = sym2Dist d_pair s(y, x)
    rw [Sym2.eq_swap]
  diag_zero x := by
    change sym2Dist d_pair s(x, x) = 0
    exact sym2Dist_diag d_pair x
  tri x y z := by
    change sym2Dist d_pair s(x, z) ≤ sym2Dist d_pair s(x, y) + sym2Dist d_pair s(y, z)
    exact homogeneousAdmissible_tri d_pair hadm.homogeneousAdmissible x y z
  wire_admissible D k S himpl := by
    have hc := isWireImpl_to_isCompleteWireImpl himpl
    have hadm_c := hadm.2 (symmCap D) (fun j => symmCap (S j)) hc
    have hsym_p : ∀ x y : V, pairDistMatrix d_pair x y = pairDistMatrix d_pair y x := fun x y => by
      change sym2Dist d_pair s(x, y) = sym2Dist d_pair s(y, x)
      rw [Sym2.eq_swap]
    have hdiag_p : ∀ x : V, pairDistMatrix d_pair x x = 0 := sym2Dist_diag d_pair
    have hp_eq : ∀ p : WirePair V, pairDist (pairDistMatrix d_pair) hsym_p p = d_pair p := by
      intro p
      rcases wirePair_exists_endpoints p with ⟨u, v, huv, hp⟩
      have hp' : p = mkWirePair huv := Subtype.ext hp
      subst hp'
      rw [pairDist_mkWirePair]
      exact sym2Dist_wirePair d_pair (mkWirePair huv)
    rw [wireDot_symmCap_gen (pairDistMatrix d_pair) hsym_p hdiag_p D]
    simp_rw [hp_eq]
    refine le_trans hadm_c (le_of_eq (congrArg (Real.logb 2) ?_))
    refine Finset.sum_congr rfl fun j _ => congrArg ((2 : ℝ) ^ ·) ?_
    rw [wireDot_symmCap_gen (pairDistMatrix d_pair) hsym_p hdiag_p (S j)]
    simp_rw [hp_eq]

/-- Midpoint extension for `AdmissibleWireMetric` (`geometry.md §1`). -/
theorem midpoint_extension_wireAdmissible {V : Type} [Fintype V] [DecidableEq V]
    (d : AdmissibleWireMetric V) (u v : V) :
    ∃ d' : AdmissibleWireMetric (Option V),
      (∀ x y : V, d'.distMat (some x) (some y) = d.distMat x y) ∧
      d'.distMat (some u) none = d.distMat u v / 2 ∧
      d'.distMat none (some v) = d.distMat u v / 2 := by
  classical
  let d_pair := metricPairCost d
  have hadm : IsAdmissibleWireCost V d_pair := by
    refine ⟨metricPairCost_nonneg d, fun D' k S' hc => ?_⟩
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have himpl := isCompleteWireImpl_to_isWireImpl eV hc
    have hadm_d := d.wire_admissible _ k _ himpl
    have hp_eq : ∀ p : WirePair V, pairDist d.distMat d.symm p = d_pair p := by
      intro p
      rcases wirePair_exists_endpoints p with ⟨a, b, hab, hp⟩
      have hp' : p = mkWirePair hab := Subtype.ext hp
      subst hp'
      dsimp only [d_pair]
      rw [pairDist_mkWirePair, metricPairCost_mk]
    rw [wireDot_orientCap_gen eV d.distMat d.symm] at hadm_d
    simp_rw [hp_eq] at hadm_d
    refine le_trans hadm_d (le_of_eq (congrArg (Real.logb 2) ?_))
    refine Finset.sum_congr rfl fun j _ => congrArg ((2 : ℝ) ^ ·) ?_
    rw [wireDot_orientCap_gen eV d.distMat d.symm]
    simp_rw [hp_eq]
  have hpair_eq : ∀ a b : V, pairDistMatrix d_pair a b = d.distMat a b := by
    intro a b
    by_cases hab : a = b
    · subst hab; change sym2Dist d_pair s(a, a) = d.distMat a a
      rw [sym2Dist_diag, d.diag_zero]
    · change sym2Dist d_pair (mkWirePair hab).1 = d.distMat a b
      rw [sym2Dist_wirePair]
      exact metricPairCost_mk d hab
  obtain ⟨d'_pair, hadm', h_embed, h_u, h_v⟩ := midpoint_extension d_pair hadm u v
  refine ⟨admissibleWireMetricOfCost d'_pair hadm', fun x y => ?_, ?_, ?_⟩
  · change sym2Dist d'_pair s(some x, some y) = d.distMat x y
    by_cases hxy : x = y
    · subst hxy; rw [sym2Dist_diag, d.diag_zero]
    · have hs : some x ≠ some y := fun h => hxy (Option.some.inj h)
      change sym2Dist d'_pair (mkWirePair hs).1 = d.distMat x y
      rw [sym2Dist_wirePair]
      have he := h_embed x y hxy
      dsimp only [d_pair] at he
      rw [metricPairCost_mk d hxy] at he
      exact (congrArg d'_pair (Subtype.ext rfl)).trans he
  · change sym2Dist d'_pair s(some u, none) = d.distMat u v / 2
    have hne : (some u : Option V) ≠ none := Option.some_ne_none u
    change sym2Dist d'_pair (mkWirePair hne).1 = d.distMat u v / 2
    rw [sym2Dist_wirePair]
    have hu := h_u
    rw [hpair_eq u v] at hu
    exact (congrArg d'_pair (Subtype.ext rfl)).trans hu
  · change sym2Dist d'_pair s(none, some v) = d.distMat u v / 2
    have hne : (none : Option V) ≠ some v := (Option.some_ne_none v).symm
    change sym2Dist d'_pair (mkWirePair hne).1 = d.distMat u v / 2
    rw [sym2Dist_wirePair]
    have hv := h_v
    rw [hpair_eq u v] at hv
    exact (congrArg d'_pair (Subtype.ext Sym2.eq_swap)).trans hv

/-! ### Section 4: `scale1_finite_tensor_extension` -/

/-- Exact binary wire implementation of a `PlacedTensor V` via a finite sum of local images of
`Superlinear.wireArray (S j)`. -/
def IsTensorWireImpl {V : Type} [Fintype V] [DecidableEq V]
    (T : PlacedTensor V) {k : ℕ} (S : Fin k → V → V → ℕ) : Prop :=
  0 < k ∧ ∃ e : Fin k → ((i : Fin T.numLegs) → Fin (T.dim i)) → ZMod 2,
    (∀ j : Fin k, LocalImageEntry (Superlinear.wireArray (S j)) T.numLegs T.loc T.dim (e j)) ∧
    (∀ a, T.entry a = ∑ j : Fin k, e j a)

private lemma zmod2_eq_one {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  fin_cases z
  · exact absurd rfl hz
  · rfl

lemma isLocalImage_tensorProd_proj₁ {V : Type}
    (T₁ T₂ : PlacedTensor V) :
    IsLocalImage (tensorProd T₁ T₂) T₁ := by
  classical
  obtain ⟨x₂, hx₂⟩ := T₂.nonZero
  have hx₂_one : T₂.entry x₂ = 1 := zmod2_eq_one hx₂
  let supp : Finset V :=
    Finset.image (tensorProd T₁ T₂).loc Finset.univ ∪ Finset.image T₁.loc Finset.univ
  have hs_in : ∀ i, (tensorProd T₁ T₂).loc i ∈ supp := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hs_out : ∀ j, T₁.loc j ∈ supp := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  refine ⟨supp, hs_in, hs_out, fun y bOut aIn =>
    if (∀ i : { i : Fin T₁.numLegs // T₁.loc i = y },
          (aIn ⟨Fin.castAdd T₂.numLegs i.1, by simp [tensorProd, i.2]⟩).val =
            (bOut i).val) ∧
        (∀ j : { j : Fin T₂.numLegs // T₂.loc j = y },
          (aIn ⟨Fin.natAdd T₁.numLegs j.1, by simp [tensorProd, j.2]⟩).val =
            (x₂ j.1).val) then
      1 else 0, fun b => ?_⟩
  let target :
      (i : Fin (tensorProd T₁ T₂).numLegs) → Fin ((tensorProd T₁ T₂).dim i) :=
    Fin.addCases (fun i => Fin.cast (by simp [tensorProd]) (b i))
      (fun j => Fin.cast (by simp [tensorProd]) (x₂ j))
  have hprod : ∀ a : (i : Fin (tensorProd T₁ T₂).numLegs) → Fin ((tensorProd T₁ T₂).dim i),
      (∏ y ∈ supp,
        (if (∀ i : { i : Fin T₁.numLegs // T₁.loc i = y },
              (a (Fin.castAdd T₂.numLegs i.1)).val = (b i.1).val) ∧
            (∀ j : { j : Fin T₂.numLegs // T₂.loc j = y },
              (a (Fin.natAdd T₁.numLegs j.1)).val = (x₂ j.1).val) then
          (1 : ZMod 2) else 0)) = if a = target then 1 else 0 := by
    intro a
    by_cases ha : a = target
    · subst ha
      rw [if_pos rfl]
      refine Finset.prod_eq_one fun y _ => ?_
      rw [if_pos]
      exact ⟨fun i => by simp [target, Fin.addCases_left],
        fun j => by simp [target, Fin.addCases_right]⟩
    · rw [if_neg ha]
      have hne : ∃ i, a i ≠ target i := by
        by_contra hall
        push Not at hall
        exact ha (funext hall)
      rcases hne with ⟨k, hk⟩
      refine Finset.prod_eq_zero (hs_in k) ?_
      rw [if_neg]
      intro hcond
      apply hk
      ext
      by_cases hk1 : k.val < T₁.numLegs
      · let i : Fin T₁.numLegs := ⟨k.val, hk1⟩
        have hki :
            (Fin.castAdd T₂.numLegs i : Fin (tensorProd T₁ T₂).numLegs) = k :=
          Fin.ext rfl
        have hloc : T₁.loc i = (tensorProd T₁ T₂).loc k := by
          rw [← hki]; simp [tensorProd]
        have he := hcond.1 ⟨i, hloc⟩
        rw [hki] at he
        have htr : (target k).val = (b i).val := by
          rw [← hki]; simp [target, Fin.addCases_left]
        exact he.trans htr.symm
      · let j : Fin T₂.numLegs := ⟨k.val - T₁.numLegs, by
          have hklt := k.isLt; simp [tensorProd] at hklt; omega⟩
        have hkj :
            (Fin.natAdd T₁.numLegs j : Fin (tensorProd T₁ T₂).numLegs) = k :=
          Fin.ext (by simp [j]; omega)
        have hloc : T₂.loc j = (tensorProd T₁ T₂).loc k := by
          rw [← hkj]; simp [tensorProd]
        have he := hcond.2 ⟨j, hloc⟩
        rw [hkj] at he
        have htr : (target k).val = (x₂ j).val := by
          rw [← hkj]; simp [target, Fin.addCases_right]
        exact he.trans htr.symm
  have hsum : (∑ a : (i : Fin (tensorProd T₁ T₂).numLegs) → Fin ((tensorProd T₁ T₂).dim i),
        (tensorProd T₁ T₂).entry a * ∏ y ∈ supp,
          (if (∀ i : { i : Fin T₁.numLegs // T₁.loc i = y },
                (a (Fin.castAdd T₂.numLegs i.1)).val = (b i.1).val) ∧
              (∀ j : { j : Fin T₂.numLegs // T₂.loc j = y },
                (a (Fin.natAdd T₁.numLegs j.1)).val = (x₂ j.1).val) then
            (1 : ZMod 2) else 0)) =
      (tensorProd T₁ T₂).entry target := by
    simp_rw [hprod]
    rw [Finset.sum_eq_single target]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ target) h
  have h1' : (fun i : Fin T₁.numLegs =>
      (⟨(target (Fin.castAdd T₂.numLegs i)).val, by
        rw [show (target (Fin.castAdd T₂.numLegs i)).val = (b i).val by
          simp [target, Fin.addCases_left]]
        exact (b i).isLt⟩ : Fin (T₁.dim i))) = b :=
    funext fun i => Fin.ext (by simp [target, Fin.addCases_left])
  have h2' : (fun j : Fin T₂.numLegs =>
      (⟨(target (Fin.natAdd T₁.numLegs j)).val, by
        rw [show (target (Fin.natAdd T₁.numLegs j)).val = (x₂ j).val by
          simp [target, Fin.addCases_right]]
        exact (x₂ j).isLt⟩ : Fin (T₂.dim j))) = x₂ :=
    funext fun j => Fin.ext (by simp [target, Fin.addCases_right])
  change T₁.entry b = _
  rw [hsum]
  dsimp [tensorProd]
  rw [h1', h2', hx₂_one, mul_one]

lemma isLocalImage_tensorProd_proj₂ {V : Type}
    (T₁ T₂ : PlacedTensor V) :
    IsLocalImage (tensorProd T₁ T₂) T₂ := by
  classical
  obtain ⟨x₁, hx₁⟩ := T₁.nonZero
  have hx₁_one : T₁.entry x₁ = 1 := zmod2_eq_one hx₁
  let supp : Finset V :=
    Finset.image (tensorProd T₁ T₂).loc Finset.univ ∪ Finset.image T₂.loc Finset.univ
  have hs_in : ∀ i, (tensorProd T₁ T₂).loc i ∈ supp := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hs_out : ∀ j, T₂.loc j ∈ supp := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  refine ⟨supp, hs_in, hs_out, fun y bOut aIn =>
    if (∀ i : { i : Fin T₁.numLegs // T₁.loc i = y },
          (aIn ⟨Fin.castAdd T₂.numLegs i.1, by simp [tensorProd, i.2]⟩).val =
            (x₁ i.1).val) ∧
        (∀ j : { j : Fin T₂.numLegs // T₂.loc j = y },
          (aIn ⟨Fin.natAdd T₁.numLegs j.1, by simp [tensorProd, j.2]⟩).val =
            (bOut j).val) then
      1 else 0, fun b => ?_⟩
  let target :
      (i : Fin (tensorProd T₁ T₂).numLegs) → Fin ((tensorProd T₁ T₂).dim i) :=
    Fin.addCases (fun i => Fin.cast (by simp [tensorProd]) (x₁ i))
      (fun j => Fin.cast (by simp [tensorProd]) (b j))
  have hprod : ∀ a : (i : Fin (tensorProd T₁ T₂).numLegs) → Fin ((tensorProd T₁ T₂).dim i),
      (∏ y ∈ supp,
        (if (∀ i : { i : Fin T₁.numLegs // T₁.loc i = y },
              (a (Fin.castAdd T₂.numLegs i.1)).val = (x₁ i.1).val) ∧
            (∀ j : { j : Fin T₂.numLegs // T₂.loc j = y },
              (a (Fin.natAdd T₁.numLegs j.1)).val = (b j.1).val) then
          (1 : ZMod 2) else 0)) = if a = target then 1 else 0 := by
    intro a
    by_cases ha : a = target
    · subst ha
      rw [if_pos rfl]
      refine Finset.prod_eq_one fun y _ => ?_
      rw [if_pos]
      exact ⟨fun i => by simp [target, Fin.addCases_left],
        fun j => by simp [target, Fin.addCases_right]⟩
    · rw [if_neg ha]
      have hne : ∃ i, a i ≠ target i := by
        by_contra hall
        push Not at hall
        exact ha (funext hall)
      rcases hne with ⟨k, hk⟩
      refine Finset.prod_eq_zero (hs_in k) ?_
      rw [if_neg]
      intro hcond
      apply hk
      ext
      by_cases hk1 : k.val < T₁.numLegs
      · let i : Fin T₁.numLegs := ⟨k.val, hk1⟩
        have hki :
            (Fin.castAdd T₂.numLegs i : Fin (tensorProd T₁ T₂).numLegs) = k :=
          Fin.ext rfl
        have hloc : T₁.loc i = (tensorProd T₁ T₂).loc k := by
          rw [← hki]; simp [tensorProd]
        have he := hcond.1 ⟨i, hloc⟩
        rw [hki] at he
        have htr : (target k).val = (x₁ i).val := by
          rw [← hki]; simp [target, Fin.addCases_left]
        exact he.trans htr.symm
      · let j : Fin T₂.numLegs := ⟨k.val - T₁.numLegs, by
          have hklt := k.isLt; simp [tensorProd] at hklt; omega⟩
        have hkj :
            (Fin.natAdd T₁.numLegs j : Fin (tensorProd T₁ T₂).numLegs) = k :=
          Fin.ext (by simp [j]; omega)
        have hloc : T₂.loc j = (tensorProd T₁ T₂).loc k := by
          rw [← hkj]; simp [tensorProd]
        have he := hcond.2 ⟨j, hloc⟩
        rw [hkj] at he
        have htr : (target k).val = (b j).val := by
          rw [← hkj]; simp [target, Fin.addCases_right]
        exact he.trans htr.symm
  have hsum : (∑ a : (i : Fin (tensorProd T₁ T₂).numLegs) → Fin ((tensorProd T₁ T₂).dim i),
        (tensorProd T₁ T₂).entry a * ∏ y ∈ supp,
          (if (∀ i : { i : Fin T₁.numLegs // T₁.loc i = y },
                (a (Fin.castAdd T₂.numLegs i.1)).val = (x₁ i.1).val) ∧
              (∀ j : { j : Fin T₂.numLegs // T₂.loc j = y },
                (a (Fin.natAdd T₁.numLegs j.1)).val = (b j.1).val) then
            (1 : ZMod 2) else 0)) =
      (tensorProd T₁ T₂).entry target := by
    simp_rw [hprod]
    rw [Finset.sum_eq_single target]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ target) h
  have h1' : (fun i : Fin T₁.numLegs =>
      (⟨(target (Fin.castAdd T₂.numLegs i)).val, by
        rw [show (target (Fin.castAdd T₂.numLegs i)).val = (x₁ i).val by
          simp [target, Fin.addCases_left]]
        exact (x₁ i).isLt⟩ : Fin (T₁.dim i))) = x₁ :=
    funext fun i => Fin.ext (by simp [target, Fin.addCases_left])
  have h2' : (fun j : Fin T₂.numLegs =>
      (⟨(target (Fin.natAdd T₁.numLegs j)).val, by
        rw [show (target (Fin.natAdd T₁.numLegs j)).val = (b j).val by
          simp [target, Fin.addCases_right]]
        exact (b j).isLt⟩ : Fin (T₂.dim j))) = b :=
    funext fun j => Fin.ext (by simp [target, Fin.addCases_right])
  change T₂.entry b = _
  rw [hsum]
  dsimp [tensorProd]
  rw [h1', h2', hx₁_one, one_mul]

private lemma wireArray_entry_eq_one {V : Type} [Fintype V] (W : V → V → ℕ)
    (a : (i : Fin (Superlinear.wireArray W).numLegs) → Fin ((Superlinear.wireArray W).dim i))
    (h : ∀ u v : V,
      (a ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, false))).val =
      (a ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, true))).val) :
    (Superlinear.wireArray W).entry a = 1 := by
  dsimp only [Superlinear.wireArray]
  split_ifs with hc
  · rfl
  · exact absurd h hc

private lemma wireArray_entry_eq_zero {V : Type} [Fintype V] (W : V → V → ℕ)
    (a : (i : Fin (Superlinear.wireArray W).numLegs) → Fin ((Superlinear.wireArray W).dim i))
    (h : ¬ ∀ u v : V,
      (a ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, false))).val =
      (a ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, true))).val) :
    (Superlinear.wireArray W).entry a = 0 := by
  dsimp only [Superlinear.wireArray]
  split_ifs with hc
  · exact absurd hc h
  · rfl

private def powAddEquiv (a b : ℕ) : Fin (2 ^ a) × Fin (2 ^ b) ≃ Fin (2 ^ (a + b)) where
  toFun p := Fin.cast (pow_add 2 a b).symm (finProdFinEquiv p)
  invFun z := finProdFinEquiv.symm (Fin.cast (pow_add 2 a b) z)
  left_inv p := by
    apply finProdFinEquiv.injective
    apply Fin.ext
    dsimp only [Fin.val_cast]
    rw [Equiv.apply_symm_apply]
    rfl
  right_inv z := by
    apply Fin.ext
    dsimp only [Fin.val_cast]
    rw [Equiv.apply_symm_apply]
    rfl

private lemma powAddEquiv_val_inj {a b : ℕ} {p₁ p₂ : Fin (2 ^ a) × Fin (2 ^ b)}
    (h : (powAddEquiv a b p₁).val = (powAddEquiv a b p₂).val) : p₁ = p₂ :=
  (powAddEquiv a b).injective (Fin.ext h)

private lemma tensorProd_wireArray_loc_left {V : Type} [Fintype V]
    (W₁ W₂ : V → V → ℕ) (j : Fin (Superlinear.wireArray W₁).numLegs) :
    (tensorProd (Superlinear.wireArray W₁) (Superlinear.wireArray W₂)).loc
      (Fin.castAdd (Superlinear.wireArray W₂).numLegs j) =
      (Superlinear.wireArray W₁).loc j := by
  simp [tensorProd, Fin.append_left]

private lemma tensorProd_wireArray_loc_right {V : Type} [Fintype V]
    (W₁ W₂ : V → V → ℕ) (j : Fin (Superlinear.wireArray W₂).numLegs) :
    (tensorProd (Superlinear.wireArray W₁) (Superlinear.wireArray W₂)).loc
      (Fin.natAdd (Superlinear.wireArray W₁).numLegs j) =
      (Superlinear.wireArray W₂).loc j := by
  simp [tensorProd, Fin.append_right]

private lemma tensorProd_wireArray_dim_left {V : Type} [Fintype V]
    (W₁ W₂ : V → V → ℕ) (j : Fin (Superlinear.wireArray W₁).numLegs) :
    (tensorProd (Superlinear.wireArray W₁) (Superlinear.wireArray W₂)).dim
      (Fin.castAdd (Superlinear.wireArray W₂).numLegs j) =
      (Superlinear.wireArray W₁).dim j := by
  simp [tensorProd, Fin.append_left]

private lemma tensorProd_wireArray_dim_right {V : Type} [Fintype V]
    (W₁ W₂ : V → V → ℕ) (j : Fin (Superlinear.wireArray W₂).numLegs) :
    (tensorProd (Superlinear.wireArray W₁) (Superlinear.wireArray W₂)).dim
      (Fin.natAdd (Superlinear.wireArray W₁).numLegs j) =
      (Superlinear.wireArray W₂).dim j := by
  simp [tensorProd, Fin.append_right]

lemma isLocalImage_wireArray_add {V : Type} [Fintype V]
    (W₁ W₂ : V → V → ℕ) :
    IsLocalImage (tensorProd (Superlinear.wireArray W₁) (Superlinear.wireArray W₂))
      (Superlinear.wireArray (fun u v => W₁ u v + W₂ u v)) := by
  classical
  let W := fun u v => W₁ u v + W₂ u v
  let eW : Fin (Fintype.card (V × V × Bool)) ≃ V × V × Bool :=
    (Fintype.equivFin (V × V × Bool)).symm
  let n₁ := (Superlinear.wireArray W₁).numLegs
  let n₂ := (Superlinear.wireArray W₂).numLegs
  let TIn := tensorProd (Superlinear.wireArray W₁) (Superlinear.wireArray W₂)
  let TOut := Superlinear.wireArray W
  let supp : Finset V := Finset.univ
  refine ⟨supp, fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _,
    fun y bOut aIn =>
      if ∀ j : { j : Fin TOut.numLegs // TOut.loc j = y },
          let p := eW j.1
          let i₁ : { i : Fin TIn.numLegs // TIn.loc i = y } :=
            ⟨Fin.castAdd n₂ j.1, by
              rw [tensorProd_wireArray_loc_left W₁ W₂ j.1]; exact j.2⟩
          let i₂ : { i : Fin TIn.numLegs // TIn.loc i = y } :=
            ⟨Fin.natAdd n₁ j.1, by
              rw [tensorProd_wireArray_loc_right W₁ W₂ j.1]; exact j.2⟩
          let a₁ : Fin (2 ^ W₁ p.1 p.2.1) :=
            Fin.cast (by rw [tensorProd_wireArray_dim_left W₁ W₂ j.1]; rfl) (aIn i₁)
          let a₂ : Fin (2 ^ W₂ p.1 p.2.1) :=
            Fin.cast (by rw [tensorProd_wireArray_dim_right W₁ W₂ j.1]; rfl) (aIn i₂)
          (powAddEquiv (W₁ p.1 p.2.1) (W₂ p.1 p.2.1) (a₁, a₂)).val = (bOut j).val then
        1 else 0,
    fun b => ?_⟩
  let target₁ : (j : Fin n₁) → Fin ((Superlinear.wireArray W₁).dim j) := fun j =>
    let p := eW j
    Fin.cast (by simp [Superlinear.wireArray, p, eW])
      ((powAddEquiv (W₁ p.1 p.2.1) (W₂ p.1 p.2.1)).symm
        (Fin.cast (by simp [Superlinear.wireArray, p, eW]) (b j))).1
  let target₂ : (j : Fin n₂) → Fin ((Superlinear.wireArray W₂).dim j) := fun j =>
    let p := eW j
    Fin.cast (by simp [Superlinear.wireArray, p, eW])
      ((powAddEquiv (W₁ p.1 p.2.1) (W₂ p.1 p.2.1)).symm
        (Fin.cast (by simp [Superlinear.wireArray, p, eW]) (b j))).2
  let target : (i : Fin TIn.numLegs) → Fin (TIn.dim i) := fun i =>
    if h : i.val < n₁ then
      Fin.cast (tensorProd_wireArray_dim_left W₁ W₂ ⟨i.val, h⟩).symm (target₁ ⟨i.val, h⟩)
    else
      let j : Fin n₂ := ⟨i.val - n₁, by
        have hi := i.isLt; dsimp [TIn, tensorProd, n₁, n₂] at hi; omega⟩
      have hk : Fin.natAdd (Superlinear.wireArray W₁).numLegs j = i :=
        Fin.ext (by simp [j, n₁]; omega)
      Fin.cast ((tensorProd_wireArray_dim_right W₁ W₂ j).symm.trans (congrArg TIn.dim hk))
        (target₂ j)
  have htargetL : ∀ i : Fin n₁,
      (target (Fin.castAdd n₂ i)).val = (target₁ i).val := fun i => by
    dsimp only [target]
    split_ifs with h
    · rfl
    · exact absurd i.isLt h
  have htargetR : ∀ j : Fin n₂,
      (target (Fin.natAdd n₁ j)).val = (target₂ j).val := fun j => by
    dsimp only [target]
    split_ifs with h
    · exfalso; simp [n₁] at h
    · simp only [Fin.val_cast]
      exact congrArg (fun x : Fin n₂ => (target₂ x).val) (Fin.ext (by
        change (Fin.natAdd n₁ j).val - n₁ = j.val
        have hv : (Fin.natAdd n₁ j).val = n₁ + j.val := rfl
        rw [hv]; omega))
  have hprod : ∀ a : (i : Fin TIn.numLegs) → Fin (TIn.dim i),
      (∏ y ∈ supp,
        (if ∀ j : { j : Fin TOut.numLegs // TOut.loc j = y },
            let p := eW j.1
            let a₁ : Fin (2 ^ W₁ p.1 p.2.1) :=
              Fin.cast (by rw [tensorProd_wireArray_dim_left W₁ W₂ j.1]; rfl)
                (a (Fin.castAdd n₂ j.1))
            let a₂ : Fin (2 ^ W₂ p.1 p.2.1) :=
              Fin.cast (by rw [tensorProd_wireArray_dim_right W₁ W₂ j.1]; rfl)
                (a (Fin.natAdd n₁ j.1))
            (powAddEquiv (W₁ p.1 p.2.1) (W₂ p.1 p.2.1) (a₁, a₂)).val = (b j.1).val then
          (1 : ZMod 2) else 0)) = if a = target then 1 else 0 := by
    intro a
    by_cases ha : a = target
    · subst ha
      rw [if_pos rfl]
      refine Finset.prod_eq_one fun y _ => ?_
      rw [if_pos]
      intro j
      dsimp only
      let p := eW j.1
      have hpair :
          (Fin.cast (by rw [tensorProd_wireArray_dim_left W₁ W₂ j.1]; rfl)
              (target (Fin.castAdd n₂ j.1)),
            Fin.cast (by rw [tensorProd_wireArray_dim_right W₁ W₂ j.1]; rfl)
              (target (Fin.natAdd n₁ j.1))) =
          (powAddEquiv (W₁ p.1 p.2.1) (W₂ p.1 p.2.1)).symm
            (Fin.cast (by simp [TOut, Superlinear.wireArray, W, p, eW]) (b j.1)) := by
        ext
        · rw [Fin.val_cast, show (target (Fin.castAdd n₂ j.1)).val = (target₁ j.1).val from
            htargetL j.1]
          dsimp only [target₁, p]
          rfl
        · rw [Fin.val_cast, show (target (Fin.natAdd n₁ j.1)).val = (target₂ j.1).val from
            htargetR j.1]
          dsimp only [target₂, p]
          rfl
      rw [hpair, Equiv.apply_symm_apply]
      rfl
    · rw [if_neg ha]
      have hne : ∃ i, a i ≠ target i := by
        by_contra hall
        push Not at hall
        exact ha (funext hall)
      rcases hne with ⟨k, hk⟩
      by_cases hk1 : k.val < n₁
      · let j : Fin TOut.numLegs := ⟨k.val, hk1⟩
        have hkj : (Fin.castAdd n₂ j : Fin TIn.numLegs) = k := Fin.ext rfl
        refine Finset.prod_eq_zero (Finset.mem_univ (TOut.loc j)) ?_
        rw [if_neg]
        intro hcond
        have hj := hcond ⟨j, rfl⟩
        dsimp only at hj
        let p := eW j
        have heq := @powAddEquiv_val_inj (W₁ p.1 p.2.1) (W₂ p.1 p.2.1) _
          ((powAddEquiv (W₁ p.1 p.2.1) (W₂ p.1 p.2.1)).symm
            (Fin.cast (by simp [Superlinear.wireArray, p, eW]) (b j))) (by
          rw [hj]
          exact (congrArg Fin.val ((powAddEquiv (W₁ p.1 p.2.1) (W₂ p.1 p.2.1)).apply_symm_apply
            (Fin.cast (by simp [Superlinear.wireArray, p, eW]) (b j)))).symm)
        have h1 : (a k).val = (target k).val := by
          have hfst := congrArg (fun x => x.1.val) heq
          dsimp only at hfst
          rw [Fin.val_cast] at hfst
          rw [← hkj, show (target (Fin.castAdd n₂ j)).val = (target₁ j).val from htargetL j]
          dsimp only [target₁, p]
          exact hfst
        exact hk (Fin.ext h1)
      · let j : Fin TOut.numLegs := ⟨k.val - n₁, by
          have hklt : k.val < n₁ + n₂ := k.isLt
          dsimp only [TIn, TOut, tensorProd, Superlinear.wireArray, n₁, n₂] at *
          omega⟩
        have hkj : (Fin.natAdd n₁ j : Fin TIn.numLegs) = k :=
          Fin.ext (by
            have hv : (Fin.natAdd n₁ j : Fin TIn.numLegs).val = n₁ + j.val := rfl
            rw [hv]; dsimp only [j]; omega)
        refine Finset.prod_eq_zero (Finset.mem_univ (TOut.loc j)) ?_
        rw [if_neg]
        intro hcond
        have hj := hcond ⟨j, rfl⟩
        dsimp only at hj
        let p := eW j
        have heq := @powAddEquiv_val_inj (W₁ p.1 p.2.1) (W₂ p.1 p.2.1) _
          ((powAddEquiv (W₁ p.1 p.2.1) (W₂ p.1 p.2.1)).symm
            (Fin.cast (by simp [Superlinear.wireArray, p, eW]) (b j))) (by
          rw [hj]
          exact (congrArg Fin.val ((powAddEquiv (W₁ p.1 p.2.1) (W₂ p.1 p.2.1)).apply_symm_apply
            (Fin.cast (by simp [Superlinear.wireArray, p, eW]) (b j)))).symm)
        have h2 : (a k).val = (target k).val := by
          have hsnd := congrArg (fun x => x.2.val) heq
          dsimp only at hsnd
          rw [Fin.val_cast] at hsnd
          rw [← hkj, show (target (Fin.natAdd n₁ j)).val = (target₂ j).val from htargetR j]
          dsimp only [target₂, p]
          exact hsnd
        exact hk (Fin.ext h2)
  have hsum : (∑ a : (i : Fin TIn.numLegs) → Fin (TIn.dim i),
        TIn.entry a * ∏ y ∈ supp,
          (if ∀ j : { j : Fin TOut.numLegs // TOut.loc j = y },
              let p := eW j.1
              let a₁ : Fin (2 ^ W₁ p.1 p.2.1) :=
                Fin.cast (by rw [tensorProd_wireArray_dim_left W₁ W₂ j.1]; rfl)
                  (a (Fin.castAdd n₂ j.1))
              let a₂ : Fin (2 ^ W₂ p.1 p.2.1) :=
                Fin.cast (by rw [tensorProd_wireArray_dim_right W₁ W₂ j.1]; rfl)
                  (a (Fin.natAdd n₁ j.1))
              (powAddEquiv (W₁ p.1 p.2.1) (W₂ p.1 p.2.1) (a₁, a₂)).val = (b j.1).val then
            (1 : ZMod 2) else 0)) = TIn.entry target := by
    simp_rw [hprod]
    rw [Finset.sum_eq_single target]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ target) h
  change TOut.entry b = _
  rw [hsum]
  have h1' : (fun i : Fin n₁ =>
      (⟨(target (Fin.castAdd n₂ i)).val, by
        rw [htargetL i]; exact (target₁ i).isLt⟩ : Fin ((Superlinear.wireArray W₁).dim i))) =
      target₁ :=
    funext fun i => Fin.ext (htargetL i)
  have h2' : (fun j : Fin n₂ =>
      (⟨(target (Fin.natAdd n₁ j)).val, by
        rw [htargetR j]; exact (target₂ j).isLt⟩ : Fin ((Superlinear.wireArray W₂).dim j))) =
      target₂ :=
    funext fun j => Fin.ext (htargetR j)
  dsimp only [TIn, tensorProd]
  rw [h1', h2']
  have powSymm_val_eq : ∀ {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
      {z₁ : Fin (2 ^ (a₁ + b₁))} {z₂ : Fin (2 ^ (a₂ + b₂))},
      z₁.val = z₂.val →
      ((powAddEquiv a₁ b₁).symm z₁).1.val = ((powAddEquiv a₂ b₂).symm z₂).1.val ∧
      ((powAddEquiv a₁ b₁).symm z₁).2.val = ((powAddEquiv a₂ b₂).symm z₂).2.val := by
    intro a₁ b₁ a₂ b₂ ha hb z₁ z₂ hz
    subst ha; subst hb
    have hz' : z₁ = z₂ := Fin.ext hz
    subst hz'; exact ⟨rfl, rfl⟩
  let castB (u v : V) (fl : Bool) : Fin (2 ^ (W₁ u v + W₂ u v)) :=
    Fin.cast (by dsimp only [TOut, Superlinear.wireArray, W, eW]; simp [Equiv.symm_apply_apply])
      (b (eW.symm (u, v, fl)))
  have htarget1_val : ∀ (u v : V) (fl : Bool),
      (target₁ (eW.symm (u, v, fl))).val =
        ((powAddEquiv (W₁ u v) (W₂ u v)).symm (castB u v fl)).1.val := by
    intro u v fl
    dsimp only [target₁, castB]
    let q := eW (eW.symm (u, v, fl))
    have hq : q = (u, v, fl) := eW.apply_symm_apply (u, v, fl)
    exact (powSymm_val_eq (a₁ := W₁ q.1 q.2.1) (b₁ := W₂ q.1 q.2.1)
      (a₂ := W₁ u v) (b₂ := W₂ u v)
      (congrArg (fun p => W₁ p.1 p.2.1) hq) (congrArg (fun p => W₂ p.1 p.2.1) hq) rfl).1
  have htarget2_val : ∀ (u v : V) (fl : Bool),
      (target₂ (eW.symm (u, v, fl))).val =
        ((powAddEquiv (W₁ u v) (W₂ u v)).symm (castB u v fl)).2.val := by
    intro u v fl
    dsimp only [target₂, castB]
    let q := eW (eW.symm (u, v, fl))
    have hq : q = (u, v, fl) := eW.apply_symm_apply (u, v, fl)
    exact (powSymm_val_eq (a₁ := W₁ q.1 q.2.1) (b₁ := W₂ q.1 q.2.1)
      (a₂ := W₁ u v) (b₂ := W₂ u v)
      (congrArg (fun p => W₁ p.1 p.2.1) hq) (congrArg (fun p => W₂ p.1 p.2.1) hq) rfl).2
  by_cases hcond : ∀ u v : V,
      (b (eW.symm (u, v, false))).val = (b (eW.symm (u, v, true))).val
  · have hb1 : TOut.entry b = 1 := wireArray_entry_eq_one W b hcond
    have hw1 : (Superlinear.wireArray W₁).entry target₁ = 1 := by
      refine wireArray_entry_eq_one W₁ target₁ fun u v => ?_
      have hf : castB u v false = castB u v true :=
        Fin.ext (by simpa [castB, Fin.val_cast] using hcond u v)
      rw [htarget1_val u v false, htarget1_val u v true, hf]
    have hw2 : (Superlinear.wireArray W₂).entry target₂ = 1 := by
      refine wireArray_entry_eq_one W₂ target₂ fun u v => ?_
      have hf : castB u v false = castB u v true :=
        Fin.ext (by simpa [castB, Fin.val_cast] using hcond u v)
      rw [htarget2_val u v false, htarget2_val u v true, hf]
    rw [hb1, hw1, hw2, mul_one]
  · have hb0 : TOut.entry b = 0 := wireArray_entry_eq_zero W b hcond
    push Not at hcond
    rcases hcond with ⟨u, v, huv⟩
    have hneq_pair :
        (powAddEquiv (W₁ u v) (W₂ u v)).symm (castB u v false) ≠
        (powAddEquiv (W₁ u v) (W₂ u v)).symm (castB u v true) := by
      intro heq
      apply huv
      have heq' := (powAddEquiv (W₁ u v) (W₂ u v)).symm.injective heq
      simpa [castB, Fin.val_cast] using congrArg Fin.val heq'
    have hsplit : (target₁ (eW.symm (u, v, false))).val ≠ (target₁ (eW.symm (u, v, true))).val ∨
        (target₂ (eW.symm (u, v, false))).val ≠ (target₂ (eW.symm (u, v, true))).val := by
      by_contra hboth
      push Not at hboth
      apply hneq_pair
      ext
      · simpa [htarget1_val] using hboth.1
      · simpa [htarget2_val] using hboth.2
    rcases hsplit with h1 | h2
    · have hw1 : (Superlinear.wireArray W₁).entry target₁ = 0 := by
        refine wireArray_entry_eq_zero W₁ target₁ fun hall => h1 (hall u v)
      rw [hb0, hw1, zero_mul]
    · have hw2 : (Superlinear.wireArray W₂).entry target₂ = 0 := by
        refine wireArray_entry_eq_zero W₂ target₂ fun hall => h2 (hall u v)
      rw [hb0, hw2, mul_zero]

lemma isLocalImage_add_wireArray {V : Type} [Fintype V]
    (W₁ W₂ : V → V → ℕ) :
    IsLocalImage (Superlinear.wireArray (fun u v => W₁ u v + W₂ u v))
      (tensorProd (Superlinear.wireArray W₁) (Superlinear.wireArray W₂)) := by
  classical
  let W := fun u v => W₁ u v + W₂ u v
  let eW : Fin (Fintype.card (V × V × Bool)) ≃ V × V × Bool :=
    (Fintype.equivFin (V × V × Bool)).symm
  let n₁ := (Superlinear.wireArray W₁).numLegs
  let n₂ := (Superlinear.wireArray W₂).numLegs
  let TIn := Superlinear.wireArray W
  let TOut := tensorProd (Superlinear.wireArray W₁) (Superlinear.wireArray W₂)
  let supp : Finset V := Finset.univ
  refine ⟨supp, fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _,
    fun y bOut aIn =>
      if ∀ j : { j : Fin TIn.numLegs // TIn.loc j = y },
          let p := eW j.1
          let j₁ : { i : Fin TOut.numLegs // TOut.loc i = y } :=
            ⟨Fin.castAdd n₂ j.1, by
              rw [tensorProd_wireArray_loc_left W₁ W₂ j.1]; exact j.2⟩
          let j₂ : { i : Fin TOut.numLegs // TOut.loc i = y } :=
            ⟨Fin.natAdd n₁ j.1, by
              rw [tensorProd_wireArray_loc_right W₁ W₂ j.1]; exact j.2⟩
          let b₁ : Fin (2 ^ W₁ p.1 p.2.1) :=
            Fin.cast (by rw [tensorProd_wireArray_dim_left W₁ W₂ j.1]; rfl) (bOut j₁)
          let b₂ : Fin (2 ^ W₂ p.1 p.2.1) :=
            Fin.cast (by rw [tensorProd_wireArray_dim_right W₁ W₂ j.1]; rfl) (bOut j₂)
          (powAddEquiv (W₁ p.1 p.2.1) (W₂ p.1 p.2.1) (b₁, b₂)).val = (aIn j).val then
        1 else 0,
    fun b => ?_⟩
  let target : (i : Fin TIn.numLegs) → Fin (TIn.dim i) := fun i =>
    let p := eW i
    let b₁ : Fin (2 ^ W₁ p.1 p.2.1) :=
      Fin.cast (by rw [tensorProd_wireArray_dim_left W₁ W₂ i]; rfl) (b (Fin.castAdd n₂ i))
    let b₂ : Fin (2 ^ W₂ p.1 p.2.1) :=
      Fin.cast (by rw [tensorProd_wireArray_dim_right W₁ W₂ i]; rfl) (b (Fin.natAdd n₁ i))
    Fin.cast (by simp [TIn, Superlinear.wireArray, W, p, eW])
      (powAddEquiv (W₁ p.1 p.2.1) (W₂ p.1 p.2.1) (b₁, b₂))
  have hprod : ∀ a : (i : Fin TIn.numLegs) → Fin (TIn.dim i),
      (∏ y ∈ supp,
        (if ∀ j : { j : Fin TIn.numLegs // TIn.loc j = y },
            let p := eW j.1
            let b₁ : Fin (2 ^ W₁ p.1 p.2.1) :=
              Fin.cast (by rw [tensorProd_wireArray_dim_left W₁ W₂ j.1]; rfl)
                (b (Fin.castAdd n₂ j.1))
            let b₂ : Fin (2 ^ W₂ p.1 p.2.1) :=
              Fin.cast (by rw [tensorProd_wireArray_dim_right W₁ W₂ j.1]; rfl)
                (b (Fin.natAdd n₁ j.1))
            (powAddEquiv (W₁ p.1 p.2.1) (W₂ p.1 p.2.1) (b₁, b₂)).val = (a j.1).val then
          (1 : ZMod 2) else 0)) = if a = target then 1 else 0 := by
    intro a
    by_cases ha : a = target
    · subst ha
      rw [if_pos rfl]
      refine Finset.prod_eq_one fun y _ => ?_
      rw [if_pos]
      intro j
      dsimp only [target]
      rfl
    · rw [if_neg ha]
      have hne : ∃ i, a i ≠ target i := by
        by_contra hall
        push Not at hall
        exact ha (funext hall)
      rcases hne with ⟨k, hk⟩
      refine Finset.prod_eq_zero (Finset.mem_univ (TIn.loc k)) ?_
      rw [if_neg]
      intro hcond
      apply hk
      exact Fin.ext (hcond ⟨k, rfl⟩).symm
  have hsum : (∑ a : (i : Fin TIn.numLegs) → Fin (TIn.dim i),
        TIn.entry a * ∏ y ∈ supp,
          (if ∀ j : { j : Fin TIn.numLegs // TIn.loc j = y },
              let p := eW j.1
              let b₁ : Fin (2 ^ W₁ p.1 p.2.1) :=
                Fin.cast (by rw [tensorProd_wireArray_dim_left W₁ W₂ j.1]; rfl)
                  (b (Fin.castAdd n₂ j.1))
              let b₂ : Fin (2 ^ W₂ p.1 p.2.1) :=
                Fin.cast (by rw [tensorProd_wireArray_dim_right W₁ W₂ j.1]; rfl)
                  (b (Fin.natAdd n₁ j.1))
              (powAddEquiv (W₁ p.1 p.2.1) (W₂ p.1 p.2.1) (b₁, b₂)).val = (a j.1).val then
            (1 : ZMod 2) else 0)) = TIn.entry target := by
    simp_rw [hprod]
    rw [Finset.sum_eq_single target]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ target) h
  change TOut.entry b = _
  rw [hsum]
  dsimp only [TOut, tensorProd]
  let b₁' : (i : Fin n₁) → Fin ((Superlinear.wireArray W₁).dim i) := fun i =>
    Fin.cast (tensorProd_wireArray_dim_left W₁ W₂ i) (b (Fin.castAdd n₂ i))
  let b₂' : (j : Fin n₂) → Fin ((Superlinear.wireArray W₂).dim j) := fun j =>
    Fin.cast (tensorProd_wireArray_dim_right W₁ W₂ j) (b (Fin.natAdd n₁ j))
  change (Superlinear.wireArray W₁).entry b₁' * (Superlinear.wireArray W₂).entry b₂' =
    TIn.entry target
  have powAddEquiv_val_eq : ∀ {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
      {x₁ : Fin (2 ^ a₁)} {y₁ : Fin (2 ^ b₁)}
      {x₂ : Fin (2 ^ a₂)} {y₂ : Fin (2 ^ b₂)},
      x₁.val = x₂.val → y₁.val = y₂.val →
      (powAddEquiv a₁ b₁ (x₁, y₁)).val = (powAddEquiv a₂ b₂ (x₂, y₂)).val := by
    intro a₁ b₁ a₂ b₂ ha hb x₁ y₁ x₂ y₂ hx hy
    subst ha; subst hb
    have hx' : x₁ = x₂ := Fin.ext hx
    have hy' : y₁ = y₂ := Fin.ext hy
    subst hx'; subst hy'; rfl
  let b₁UV (u v : V) (fl : Bool) : Fin (2 ^ W₁ u v) :=
    Fin.cast (by dsimp only [Superlinear.wireArray, eW]; simp [Equiv.symm_apply_apply])
      (b₁' (eW.symm (u, v, fl)))
  let b₂UV (u v : V) (fl : Bool) : Fin (2 ^ W₂ u v) :=
    Fin.cast (by dsimp only [Superlinear.wireArray, eW]; simp [Equiv.symm_apply_apply])
      (b₂' (eW.symm (u, v, fl)))
  have htarget_val : ∀ (u v : V) (fl : Bool),
      (target (eW.symm (u, v, fl))).val =
        (powAddEquiv (W₁ u v) (W₂ u v) (b₁UV u v fl, b₂UV u v fl)).val := by
    intro u v fl
    dsimp only [target, b₁UV, b₂UV, b₁', b₂', TIn, Superlinear.wireArray]
    rw [Fin.val_cast]
    exact powAddEquiv_val_eq
      (by dsimp only [eW]; simp [Equiv.symm_apply_apply])
      (by dsimp only [eW]; simp [Equiv.symm_apply_apply])
      (by rfl) (by rfl)
  by_cases h1 : ∀ u v : V,
      (b₁' (eW.symm (u, v, false))).val = (b₁' (eW.symm (u, v, true))).val
  · by_cases h2 : ∀ u v : V,
        (b₂' (eW.symm (u, v, false))).val = (b₂' (eW.symm (u, v, true))).val
    · have hw1 : (Superlinear.wireArray W₁).entry b₁' = 1 := wireArray_entry_eq_one W₁ b₁' h1
      have hw2 : (Superlinear.wireArray W₂).entry b₂' = 1 := wireArray_entry_eq_one W₂ b₂' h2
      have hwt : TIn.entry target = 1 := by
        refine wireArray_entry_eq_one W target fun u v => ?_
        rw [htarget_val u v false, htarget_val u v true]
        have heq₁ : b₁UV u v false = b₁UV u v true :=
          Fin.ext (by simpa [b₁UV, Fin.val_cast] using h1 u v)
        have heq₂ : b₂UV u v false = b₂UV u v true :=
          Fin.ext (by simpa [b₂UV, Fin.val_cast] using h2 u v)
        exact congrArg (fun p => (powAddEquiv (W₁ u v) (W₂ u v) p).val) (Prod.ext heq₁ heq₂)
      rw [hw1, hw2, hwt, mul_one]
    · have hw2 : (Superlinear.wireArray W₂).entry b₂' = 0 := wireArray_entry_eq_zero W₂ b₂' h2
      push Not at h2
      rcases h2 with ⟨u, v, huv⟩
      have hwt : TIn.entry target = 0 := by
        refine wireArray_entry_eq_zero W target fun hall => ?_
        have hu := hall u v
        rw [htarget_val u v false, htarget_val u v true] at hu
        have heq := powAddEquiv_val_inj hu
        exact huv (by simpa [b₂UV, Fin.val_cast] using congrArg (fun p => p.2.val) heq)
      rw [hw2, hwt, mul_zero]
  · have hw1 : (Superlinear.wireArray W₁).entry b₁' = 0 := wireArray_entry_eq_zero W₁ b₁' h1
    push Not at h1
    rcases h1 with ⟨u, v, huv⟩
    have hwt : TIn.entry target = 0 := by
      refine wireArray_entry_eq_zero W target fun hall => ?_
      have hu := hall u v
      rw [htarget_val u v false, htarget_val u v true] at hu
      have heq := powAddEquiv_val_inj hu
      exact huv (by simpa [b₁UV, Fin.val_cast] using congrArg (fun p => p.1.val) heq)
    rw [hw1, hwt, zero_mul]

lemma isLocalImage_wireArray_wireTensor {V : Type} [Fintype V] [DecidableEq V]
    (u v : V) (w : ℕ) :
    IsLocalImage (Superlinear.wireArray (fun x y => if x = u ∧ y = v then w else 0))
      (wireTensor u v w) := by
  classical
  let W : V → V → ℕ := fun x y => if x = u ∧ y = v then w else 0
  let eW : Fin (Fintype.card (V × V × Bool)) ≃ V × V × Bool :=
    (Fintype.equivFin (V × V × Bool)).symm
  let i₀ : Fin (Superlinear.wireArray W).numLegs := eW.symm (u, v, false)
  let i₁ : Fin (Superlinear.wireArray W).numLegs := eW.symm (u, v, true)
  have hi₀_loc : (Superlinear.wireArray W).loc i₀ = u := by
    simp [Superlinear.wireArray, i₀, eW]
  have hi₁_loc : (Superlinear.wireArray W).loc i₁ = v := by
    simp [Superlinear.wireArray, i₁, eW]
  let j₀ : Fin (wireTensor u v w).numLegs := ⟨0, Nat.zero_lt_two⟩
  let j₁ : Fin (wireTensor u v w).numLegs := ⟨1, Nat.one_lt_two⟩
  have hj₀_loc : (wireTensor u v w).loc j₀ = u := rfl
  have hj₁_loc : (wireTensor u v w).loc j₁ = v := rfl
  let supp : Finset V := Finset.univ
  refine ⟨supp, fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _,
    fun y bOut aIn =>
      if (∀ h : u = y,
            (bOut ⟨j₀, hj₀_loc.trans h⟩).val =
              (aIn ⟨i₀, by rw [hi₀_loc, h]⟩).val) ∧
          (∀ h : v = y,
            (bOut ⟨j₁, hj₁_loc.trans h⟩).val =
              (aIn ⟨i₁, by rw [hi₁_loc, h]⟩).val) then
        1 else 0,
    fun b => ?_⟩
  let target :
      (i : Fin (Superlinear.wireArray W).numLegs) → Fin ((Superlinear.wireArray W).dim i) :=
    fun i =>
      if h : (eW i).1 = u ∧ (eW i).2.1 = v then
        if (eW i).2.2 then
          Fin.cast (by simp [wireTensor, Superlinear.wireArray, W, h, eW]) (b j₁)
        else
          Fin.cast (by simp [wireTensor, Superlinear.wireArray, W, h, eW]) (b j₀)
      else
        ⟨0, by dsimp [Superlinear.wireArray]; exact Nat.pow_pos (by decide)⟩
  have ht_i₀ : (target i₀).val = (b j₀).val := by
    have hfalse : eW i₀ = (u, v, false) := by simp [i₀, eW]
    dsimp only [target]
    rw [dif_pos (by rw [hfalse]; exact ⟨rfl, rfl⟩),
      if_neg (by rw [hfalse]; exact Bool.false_ne_true)]
    rfl
  have ht_i₁ : (target i₁).val = (b j₁).val := by
    have htrue : eW i₁ = (u, v, true) := by simp [i₁, eW]
    dsimp only [target]
    rw [dif_pos (by rw [htrue]; exact ⟨rfl, rfl⟩), if_pos (by rw [htrue])]
    rfl
  have hprod : ∀ a : (i : Fin (Superlinear.wireArray W).numLegs) →
        Fin ((Superlinear.wireArray W).dim i),
      (∏ y ∈ supp,
        (if (∀ _ : u = y, (b j₀).val = (a i₀).val) ∧
            (∀ _ : v = y, (b j₁).val = (a i₁).val) then
          (1 : ZMod 2) else 0)) = if a = target then 1 else 0 := by
    intro a
    by_cases ha : a = target
    · subst ha
      rw [if_pos rfl]
      refine Finset.prod_eq_one fun y _ => ?_
      rw [if_pos]
      exact ⟨fun _ => ht_i₀.symm, fun _ => ht_i₁.symm⟩
    · rw [if_neg ha]
      have hne : ∃ i, a i ≠ target i := by
        by_contra hall
        push Not at hall
        exact ha (funext hall)
      rcases hne with ⟨k, hk⟩
      by_cases hkuv : (eW k).1 = u ∧ (eW k).2.1 = v
      · by_cases hkb : (eW k).2.2
        · have hk1 : k = i₁ := by
            apply eW.injective
            ext <;> simp [i₁, eW, hkuv.1, hkuv.2, hkb]
          refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
          rw [if_neg]
          intro hcond
          apply hk
          apply Fin.ext
          rw [hk1]
          exact (hcond.2 rfl).symm.trans ht_i₁.symm
        · have hk0 : k = i₀ := by
            apply eW.injective
            ext <;> simp [i₀, eW, hkuv.1, hkuv.2, hkb]
          refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
          rw [if_neg]
          intro hcond
          apply hk
          apply Fin.ext
          rw [hk0]
          exact (hcond.1 rfl).symm.trans ht_i₀.symm
      · exfalso
        apply hk
        have hdim1 : (Superlinear.wireArray W).dim k = 1 := by
          simp [Superlinear.wireArray, W, hkuv, eW]
        exact Fin.ext (by
          have ha0 : (a k).val < 1 := hdim1 ▸ (a k).isLt
          have ht0 : (target k).val < 1 := hdim1 ▸ (target k).isLt
          omega)
  have hsum : (∑ a : (i : Fin (Superlinear.wireArray W).numLegs) →
        Fin ((Superlinear.wireArray W).dim i),
        (Superlinear.wireArray W).entry a * ∏ y ∈ supp,
          (if (∀ _ : u = y, (b j₀).val = (a i₀).val) ∧
              (∀ _ : v = y, (b j₁).val = (a i₁).val) then
            (1 : ZMod 2) else 0)) = (Superlinear.wireArray W).entry target := by
    have hcongr : (∑ a : (i : Fin (Superlinear.wireArray W).numLegs) →
          Fin ((Superlinear.wireArray W).dim i),
          (Superlinear.wireArray W).entry a * ∏ y ∈ supp,
            (if (∀ _ : u = y, (b j₀).val = (a i₀).val) ∧
                (∀ _ : v = y, (b j₁).val = (a i₁).val) then
              (1 : ZMod 2) else 0)) =
        ∑ a : (i : Fin (Superlinear.wireArray W).numLegs) →
          Fin ((Superlinear.wireArray W).dim i),
          (Superlinear.wireArray W).entry a * (if a = target then 1 else 0) :=
      Finset.sum_congr rfl fun a _ => by rw [hprod a]
    rw [hcongr, Finset.sum_eq_single target]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ target) h
  change (wireTensor u v w).entry b = _
  rw [hsum]
  change (if (b j₀).val = (b j₁).val then (1 : ZMod 2) else 0) = _
  by_cases hb : (b j₀).val = (b j₁).val
  · rw [if_pos hb]
    symm
    refine wireArray_entry_eq_one W target fun x y => ?_
    by_cases hxy : x = u ∧ y = v
    · have h0 : (target ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, false))).val =
          (b j₀).val := by
        have hfalse : (eW ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, false))) =
            (x, y, false) := by
          simp [eW]
        dsimp only [target]
        rw [dif_pos (by rw [hfalse]; exact hxy),
          if_neg (by rw [hfalse]; exact Bool.false_ne_true)]
        rfl
      have h1 : (target ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, true))).val =
          (b j₁).val := by
        have htrue : (eW ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, true))) =
            (x, y, true) := by
          simp [eW]
        dsimp only [target]
        rw [dif_pos (by rw [htrue]; exact hxy), if_pos (by rw [htrue])]
        rfl
      rw [h0, h1, hb]
    · have hdim : (Superlinear.wireArray W).dim
              ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, false)) = 1 ∧
            (Superlinear.wireArray W).dim
              ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, true)) = 1 := by
          simp [Superlinear.wireArray, W, hxy]
      have h0 : (target ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, false))).val < 1 :=
        hdim.1 ▸ (target ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, false))).isLt
      have h1 : (target ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, true))).val < 1 :=
        hdim.2 ▸ (target ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, true))).isLt
      omega
  · rw [if_neg hb]
    symm
    refine wireArray_entry_eq_zero W target fun hall => ?_
    have hu := hall u v
    have h0 : (target ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, false))).val =
        (b j₀).val := by
      have hfalse : (eW ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, false))) =
          (u, v, false) := by
        simp [eW]
      dsimp only [target]
      rw [dif_pos (by rw [hfalse]; exact ⟨rfl, rfl⟩),
        if_neg (by rw [hfalse]; exact Bool.false_ne_true)]
      rfl
    have h1 : (target ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, true))).val =
        (b j₁).val := by
      have htrue : (eW ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, true))) =
          (u, v, true) := by
        simp [eW]
      dsimp only [target]
      rw [dif_pos (by rw [htrue]; exact ⟨rfl, rfl⟩),
        if_pos (by rw [htrue])]
      rfl
    rw [h0, h1] at hu
    exact hb hu

lemma isLocalImage_wireTensor_wireArray {V : Type} [Fintype V] [DecidableEq V]
    (u v : V) (w : ℕ) :
    IsLocalImage (wireTensor u v w)
      (Superlinear.wireArray (fun x y => if x = u ∧ y = v then w else 0)) := by
  classical
  let W : V → V → ℕ := fun x y => if x = u ∧ y = v then w else 0
  let eW : Fin (Fintype.card (V × V × Bool)) ≃ V × V × Bool :=
    (Fintype.equivFin (V × V × Bool)).symm
  let i₀ : Fin (Superlinear.wireArray W).numLegs := eW.symm (u, v, false)
  let i₁ : Fin (Superlinear.wireArray W).numLegs := eW.symm (u, v, true)
  have hi₀_loc : (Superlinear.wireArray W).loc i₀ = u := by
    simp [Superlinear.wireArray, i₀, eW]
  have hi₁_loc : (Superlinear.wireArray W).loc i₁ = v := by
    simp [Superlinear.wireArray, i₁, eW]
  let supp : Finset V := Finset.univ
  let j₀ : Fin (wireTensor u v w).numLegs := ⟨0, Nat.zero_lt_two⟩
  let j₁ : Fin (wireTensor u v w).numLegs := ⟨1, Nat.one_lt_two⟩
  have hj₀_loc : (wireTensor u v w).loc j₀ = u := rfl
  have hj₁_loc : (wireTensor u v w).loc j₁ = v := rfl
  refine ⟨supp, fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _,
    fun y bOut aIn =>
      if (∀ h : u = y,
            (bOut ⟨i₀, by rw [hi₀_loc, h]⟩).val =
              (aIn ⟨j₀, hj₀_loc.trans h⟩).val) ∧
          (∀ h : v = y,
            (bOut ⟨i₁, by rw [hi₁_loc, h]⟩).val =
              (aIn ⟨j₁, hj₁_loc.trans h⟩).val) then
        1 else 0,
    fun b => ?_⟩
  let target :
      (i : Fin (wireTensor u v w).numLegs) → Fin ((wireTensor u v w).dim i) := fun i =>
    if i.val = 0 then
      Fin.cast (by simp [Superlinear.wireArray, i₀, eW]; rfl) (b i₀)
    else
      Fin.cast (by simp [Superlinear.wireArray, i₁, eW]; rfl) (b i₁)
  have ht0 : (target j₀).val = (b i₀).val := by
    dsimp [target, j₀]
  have ht1 : (target j₁).val = (b i₁).val := by
    dsimp [target, j₁]
  have hprod : ∀ a : (i : Fin (wireTensor u v w).numLegs) → Fin ((wireTensor u v w).dim i),
      (∏ y ∈ supp,
        (if (∀ _ : u = y, (b i₀).val = (a j₀).val) ∧
            (∀ _ : v = y, (b i₁).val = (a j₁).val) then
          (1 : ZMod 2) else 0)) = if a = target then 1 else 0 := by
    intro a
    by_cases ha : a = target
    · subst ha
      rw [if_pos rfl]
      refine Finset.prod_eq_one fun y _ => ?_
      rw [if_pos]
      exact ⟨fun _ => ht0.symm, fun _ => ht1.symm⟩
    · rw [if_neg ha]
      have hne : a j₀ ≠ target j₀ ∨ a j₁ ≠ target j₁ := by
        by_contra hboth
        push Not at hboth
        apply ha
        funext i
        have hi : i.val < 2 := i.isLt
        have hicases : i = j₀ ∨ i = j₁ := by
          by_cases h0 : i.val = 0
          · left; exact Fin.ext h0
          · right; exact Fin.ext (by change i.val = 1; omega)
        rcases hicases with rfl | rfl
        · exact hboth.1
        · exact hboth.2
      rcases hne with h0 | h1
      · refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
        rw [if_neg]
        intro hcond
        apply h0
        apply Fin.ext
        exact (hcond.1 rfl).symm.trans ht0.symm
      · refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
        rw [if_neg]
        intro hcond
        apply h1
        apply Fin.ext
        exact (hcond.2 rfl).symm.trans ht1.symm
  have hsum : (∑ a : (i : Fin (wireTensor u v w).numLegs) → Fin ((wireTensor u v w).dim i),
        (wireTensor u v w).entry a * ∏ y ∈ supp,
          (if (∀ _ : u = y, (b i₀).val = (a j₀).val) ∧
              (∀ _ : v = y, (b i₁).val = (a j₁).val) then
            (1 : ZMod 2) else 0)) = (wireTensor u v w).entry target := by
    have hcongr : (∑ a : (i : Fin (wireTensor u v w).numLegs) → Fin ((wireTensor u v w).dim i),
          (wireTensor u v w).entry a * ∏ y ∈ supp,
            (if (∀ _ : u = y, (b i₀).val = (a j₀).val) ∧
                (∀ _ : v = y, (b i₁).val = (a j₁).val) then
              (1 : ZMod 2) else 0)) =
        ∑ a : (i : Fin (wireTensor u v w).numLegs) → Fin ((wireTensor u v w).dim i),
          (wireTensor u v w).entry a * (if a = target then 1 else 0) :=
      Finset.sum_congr rfl fun a _ => by rw [hprod a]
    rw [hcongr, Finset.sum_eq_single target]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ target) h
  change (Superlinear.wireArray W).entry b = _
  rw [hsum]
  change (Superlinear.wireArray W).entry b =
    if (target j₀).val = (target j₁).val then 1 else 0
  by_cases hb : (b i₀).val = (b i₁).val
  · have hwt : (Superlinear.wireArray W).entry b = 1 := by
      refine wireArray_entry_eq_one W b fun x y => ?_
      by_cases hxy : x = u ∧ y = v
      · have h0 : (Fintype.equivFin (V × V × Bool)).symm.symm (x, y, false) = i₀ := by
          simp [i₀, hxy.1, hxy.2, eW]
        have h1 : (Fintype.equivFin (V × V × Bool)).symm.symm (x, y, true) = i₁ := by
          simp [i₁, hxy.1, hxy.2, eW]
        rw [h0, h1]
        exact hb
      · have hdim : (Superlinear.wireArray W).dim
              ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, false)) = 1 ∧
            (Superlinear.wireArray W).dim
              ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, true)) = 1 := by
          simp [Superlinear.wireArray, W, hxy]
        have ha0 : (b ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, false))).val < 1 :=
          hdim.1 ▸ (b ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, false))).isLt
        have ha1 : (b ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, true))).val < 1 :=
          hdim.2 ▸ (b ((Fintype.equivFin (V × V × Bool)).symm.symm (x, y, true))).isLt
        omega
    rw [hwt]
    rw [if_pos (by rw [ht0, ht1, hb])]
  · have hwt : (Superlinear.wireArray W).entry b = 0 := by
      refine wireArray_entry_eq_zero W b fun hall => hb (hall u v)
    rw [hwt, if_neg (by rw [ht0, ht1]; exact hb)]

lemma isLocalImage_wireArray0_scalarOne {V : Type} [Fintype V] :
    IsLocalImage (Superlinear.wireArray (fun _ _ : V => 0)) (scalarOne V) := by
  classical
  let TIn := Superlinear.wireArray (fun _ _ : V => 0)
  let a₀ : (i : Fin TIn.numLegs) → Fin (TIn.dim i) := fun _ =>
    ⟨0, by dsimp [TIn, Superlinear.wireArray]; exact Nat.one_pos⟩
  refine ⟨Finset.univ, fun _ => Finset.mem_univ _, fun j => Fin.elim0 j,
    fun _ _ _ => 1, fun b => ?_⟩
  have ha_uniq : ∀ a : (i : Fin TIn.numLegs) → Fin (TIn.dim i), a = a₀ := fun a => by
    funext i
    apply Fin.ext
    have hi : TIn.dim i = 1 := by simp [TIn, Superlinear.wireArray]
    have hlt : (a i).val < 1 := hi ▸ (a i).isLt
    change (a i).val = 0
    omega
  have ha₀ : TIn.entry a₀ = 1 := by
    refine wireArray_entry_eq_one (fun _ _ : V => 0) a₀ fun u v => rfl
  change (scalarOne V).entry b = ∑ a, TIn.entry a * ∏ y ∈ Finset.univ, (1 : ZMod 2)
  rw [Finset.sum_eq_single a₀]
  · simp [scalarOne, ha₀]
  · intro a _ hne; exact absurd (ha_uniq a) hne
  · intro h; exact absurd (Finset.mem_univ a₀) h

lemma isLocalImage_scalarOne_wireArray0 {V : Type} [Fintype V] :
    IsLocalImage (scalarOne V) (Superlinear.wireArray (fun _ _ : V => 0)) := by
  classical
  let TOut := Superlinear.wireArray (fun _ _ : V => 0)
  let a₀ : (i : Fin (scalarOne V).numLegs) → Fin ((scalarOne V).dim i) := fun i => Fin.elim0 i
  refine ⟨Finset.univ, fun i => Fin.elim0 i, fun _ => Finset.mem_univ _,
    fun _ _ _ => 1, fun b => ?_⟩
  have ha_uniq : ∀ a : (i : Fin (scalarOne V).numLegs) → Fin ((scalarOne V).dim i), a = a₀ :=
    fun a => funext fun i => Fin.elim0 i
  have hb : TOut.entry b = 1 := by
    refine wireArray_entry_eq_one (fun _ _ : V => 0) b fun u v => ?_
    have h1 : TOut.dim ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, false)) = 1 := by
      simp [TOut, Superlinear.wireArray]
    have h2 : TOut.dim ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, true)) = 1 := by
      simp [TOut, Superlinear.wireArray]
    have ha1 : (b ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, false))).val < 1 :=
      h1 ▸ (b ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, false))).isLt
    have ha2 : (b ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, true))).val < 1 :=
      h2 ▸ (b ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, true))).isLt
    omega
  change TOut.entry b = ∑ a, (scalarOne V).entry a * ∏ y ∈ Finset.univ, (1 : ZMod 2)
  rw [Finset.sum_eq_single a₀]
  · simp [scalarOne, hb]
  · intro a _ hne; exact absurd (ha_uniq a) hne
  · intro h; exact absurd (Finset.mem_univ a₀) h

lemma exists_wireArray_isLocalImage {V : Type} [Fintype V] [Nonempty V]
    (T : PlacedTensor V) :
    ∃ W : V → V → ℕ, IsLocalImage (Superlinear.wireArray W) T := by
  classical
  let z₀ : V := Classical.arbitrary V
  let W : V → V → ℕ := fun u v =>
    ∑ i : Fin T.numLegs, if T.loc i = u ∧ z₀ = v then Nat.clog 2 (T.dim i) else 0
  refine ⟨W, ?_⟩
  let SiteAssign (u : V) : Type :=
    (i : { i : Fin T.numLegs // T.loc i = u }) → Fin (T.dim i.1)
  have hcard : ∀ u : V, Fintype.card (SiteAssign u) ≤ 2 ^ W u z₀ := by
    intro u
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    have hle : (∏ i : { i : Fin T.numLegs // T.loc i = u }, T.dim i.1) ≤
        ∏ i : { i : Fin T.numLegs // T.loc i = u }, 2 ^ Nat.clog 2 (T.dim i.1) :=
      Finset.prod_le_prod' fun i _ => Nat.le_pow_clog Nat.one_lt_two (T.dim i.1)
    have hpow : (∏ i : { i : Fin T.numLegs // T.loc i = u }, 2 ^ Nat.clog 2 (T.dim i.1)) =
        2 ^ ∑ i : { i : Fin T.numLegs // T.loc i = u }, Nat.clog 2 (T.dim i.1) := by
      rw [Finset.prod_pow_eq_pow_sum]
    have hsum_u : (∑ i : { i : Fin T.numLegs // T.loc i = u }, Nat.clog 2 (T.dim i.1)) =
        W u z₀ := by
      have hsub : (∑ i : { i : Fin T.numLegs // T.loc i = u }, Nat.clog 2 (T.dim i.1)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin T.numLegs => T.loc i = u),
            Nat.clog 2 (T.dim i) := by
        symm
        exact Finset.sum_subtype (Finset.univ.filter (fun i : Fin T.numLegs => T.loc i = u))
          (by intro i; simp) (fun i => Nat.clog 2 (T.dim i))
      rw [hsub, Finset.sum_filter]
      dsimp only [W]
      simp
    rw [hpow, hsum_u] at hle
    exact hle
  let enc (u : V) : SiteAssign u → Fin (2 ^ W u z₀) :=
    fun x => Fin.castLE (hcard u) (Fintype.equivFin (SiteAssign u) x)
  have enc_inj : ∀ u : V, Function.Injective (enc u) := fun u x₁ x₂ h =>
    (Fintype.equivFin (SiteAssign u)).injective (Fin.ext (by simpa [enc] using congrArg Fin.val h))
  let eW : Fin (Fintype.card (V × V × Bool)) ≃ V × V × Bool :=
    (Fintype.equivFin (V × V × Bool)).symm
  let inIdx (u : V) : Fin (Superlinear.wireArray W).numLegs := eW.symm (u, z₀, false)
  let arrIdx (u : V) : Fin (Superlinear.wireArray W).numLegs := eW.symm (u, z₀, true)
  have hinLoc : ∀ u : V, (Superlinear.wireArray W).loc (inIdx u) = u := fun u => by
    simp [Superlinear.wireArray, inIdx, eW]
  have harrLoc : ∀ u : V, (Superlinear.wireArray W).loc (arrIdx u) = z₀ := fun u => by
    simp [Superlinear.wireArray, arrIdx, eW]
  refine ⟨Finset.univ, fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _,
    fun y bOut aIn =>
      if hy : y = z₀ then
        if hcond :
            (enc z₀ (fun i => bOut ⟨i.1, i.2.trans hy.symm⟩)).val =
              (aIn ⟨inIdx z₀, (hinLoc z₀).trans hy.symm⟩).val ∧
            ∀ u : V, ∃ x_u : SiteAssign u,
              (enc u x_u).val = (aIn ⟨arrIdx u, (harrLoc u).trans hy.symm⟩).val then
          T.entry (fun i => (Classical.choose (hcond.2 (T.loc i))) ⟨i, rfl⟩)
        else 0
      else
        if (enc y bOut).val = (aIn ⟨inIdx y, hinLoc y⟩).val then 1 else 0,
    fun b => ?_⟩
  let bSite (u : V) : SiteAssign u := fun i => b i.1
  let target :
      (i : Fin (Superlinear.wireArray W).numLegs) → Fin ((Superlinear.wireArray W).dim i) :=
    fun i =>
      if h : (eW i).2.1 = z₀ then
        Fin.cast (by simp [Superlinear.wireArray, h, eW]) (enc (eW i).1 (bSite (eW i).1))
      else
        ⟨0, by dsimp [Superlinear.wireArray]; exact Nat.pow_pos (by decide)⟩
  have htarget_in : ∀ u : V, (target (inIdx u)).val = (enc u (bSite u)).val := fun u => by
    have hfalse : eW (inIdx u) = (u, z₀, false) := by simp [inIdx, eW]
    have hfst : (eW (inIdx u)).1 = u := congrArg Prod.fst hfalse
    dsimp only [target]
    rw [dif_pos (by rw [hfalse])]
    rw [Fin.val_cast, hfst]
  have htarget_arr : ∀ u : V, (target (arrIdx u)).val = (enc u (bSite u)).val := fun u => by
    have htrue : eW (arrIdx u) = (u, z₀, true) := by simp [arrIdx, eW]
    have hfst : (eW (arrIdx u)).1 = u := congrArg Prod.fst htrue
    dsimp only [target]
    rw [dif_pos (by rw [htrue])]
    rw [Fin.val_cast, hfst]
  have htarget_entry : (Superlinear.wireArray W).entry target = 1 := by
    refine wireArray_entry_eq_one W target fun u v => ?_
    by_cases hv : v = z₀
    · subst hv
      change (target (inIdx u)).val = (target (arrIdx u)).val
      exact (htarget_in u).trans (htarget_arr u).symm
    · have hdim : (Superlinear.wireArray W).dim
            ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, false)) = 1 ∧
          (Superlinear.wireArray W).dim
            ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, true)) = 1 := by
        simp [Superlinear.wireArray, W, Ne.symm hv]
      have h0 : (target ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, false))).val < 1 :=
        hdim.1 ▸ (target ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, false))).isLt
      have h1 : (target ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, true))).val < 1 :=
        hdim.2 ▸ (target ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, true))).isLt
      omega
  have hterm : ∀ a : (i : Fin (Superlinear.wireArray W).numLegs) →
        Fin ((Superlinear.wireArray W).dim i),
      (Superlinear.wireArray W).entry a * ∏ y ∈ Finset.univ,
        (if hy : y = z₀ then
          if hcond :
              (enc z₀ (fun i => b i.1)).val =
                (a (inIdx z₀)).val ∧
              ∀ u : V, ∃ x_u : SiteAssign u, (enc u x_u).val = (a (arrIdx u)).val then
            T.entry (fun i => (Classical.choose (hcond.2 (T.loc i))) ⟨i, rfl⟩)
          else 0
        else
          if (enc y (fun i => b i.1)).val = (a (inIdx y)).val then (1 : ZMod 2) else 0) =
      if a = target then T.entry b else 0 := by
    intro a
    by_cases ha : a = target
    · subst ha
      rw [if_pos rfl, htarget_entry, one_mul]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z₀)]
      have hrest : (∏ y ∈ Finset.univ.erase z₀,
          (if hy : y = z₀ then
            if hcond :
                (enc z₀ (fun i => b i.1)).val = (target (inIdx z₀)).val ∧
                ∀ u : V, ∃ x_u : SiteAssign u,
                  (enc u x_u).val = (target (arrIdx u)).val then
              T.entry (fun i => (Classical.choose (hcond.2 (T.loc i))) ⟨i, rfl⟩)
            else 0
          else
            if (enc y (fun i => b i.1)).val = (target (inIdx y)).val then
              (1 : ZMod 2) else 0)) = 1 :=
        Finset.prod_eq_one fun y hy => by
          rw [dif_neg (Finset.ne_of_mem_erase hy), if_pos (htarget_in y).symm]
      rw [hrest, mul_one, dif_pos rfl]
      have hcond :
          (enc z₀ (fun i => b i.1)).val = (target (inIdx z₀)).val ∧
          ∀ u : V, ∃ x_u : SiteAssign u, (enc u x_u).val = (target (arrIdx u)).val :=
        ⟨(by simpa [bSite] using (htarget_in z₀).symm),
          fun u => ⟨bSite u, (htarget_arr u).symm⟩⟩
      rw [dif_pos hcond]
      congr 1
      funext i
      have hch := Classical.choose_spec (hcond.2 (T.loc i))
      have heq : Classical.choose (hcond.2 (T.loc i)) = bSite (T.loc i) :=
        enc_inj (T.loc i) (Fin.ext (hch.trans (htarget_arr (T.loc i))))
      rw [heq]
    · rw [if_neg ha]
      by_cases ha1 : (Superlinear.wireArray W).entry a = 0
      · rw [ha1, zero_mul]
      · have ha_one : ∀ u v : V,
            (a (eW.symm (u, v, false))).val = (a (eW.symm (u, v, true))).val := by
          by_contra hc
          exact ha1 (wireArray_entry_eq_zero W a (by simpa [eW] using hc))
        have hne : ∃ k, a k ≠ target k := by
          by_contra hall
          push Not at hall
          exact ha (funext hall)
        rcases hne with ⟨k, hk⟩
        have hkz : (eW k).2.1 = z₀ := by
          by_contra hnz
          apply hk
          have hdim1 : (Superlinear.wireArray W).dim k = 1 := by
            simp [Superlinear.wireArray, W, Ne.symm hnz, eW]
          exact Fin.ext (by
            have h1 : (a k).val < 1 := hdim1 ▸ (a k).isLt
            have h2 : (target k).val < 1 := hdim1 ▸ (target k).isLt
            omega)
        let u := (eW k).1
        have hka : (a (inIdx u)).val ≠ (target (inIdx u)).val := by
          intro heq
          apply hk
          cases hkb : (eW k).2.2
          · have hk0 : k = inIdx u := by
              apply eW.injective
              ext <;> simp [inIdx, u, eW, hkz, hkb]
            rw [hk0]
            exact Fin.ext heq
          · have hk1 : k = arrIdx u := by
              apply eW.injective
              ext <;> simp [arrIdx, u, eW, hkz, hkb]
            rw [hk1]
            exact Fin.ext ((ha_one u z₀).symm.trans (heq.trans
              ((htarget_in u).trans (htarget_arr u).symm)))
        by_cases huz : u = z₀
        · rw [huz] at hka
          refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ z₀) ?_)
          rw [dif_pos rfl, dif_neg]
          intro hcond
          exact hka (hcond.1.symm.trans (htarget_in z₀).symm)
        · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ u) ?_)
          rw [dif_neg huz, if_neg]
          intro heq
          exact hka (heq.symm.trans (htarget_in u).symm)
  change T.entry b = _
  have hcongr : (∑ a : (i : Fin (Superlinear.wireArray W).numLegs) →
        Fin ((Superlinear.wireArray W).dim i),
        (Superlinear.wireArray W).entry a * ∏ y ∈ Finset.univ,
          (if hy : y = z₀ then
            if hcond :
                (enc z₀ (fun i => b i.1)).val =
                  (a (inIdx z₀)).val ∧
                ∀ u : V, ∃ x_u : SiteAssign u, (enc u x_u).val = (a (arrIdx u)).val then
              T.entry (fun i => (Classical.choose (hcond.2 (T.loc i))) ⟨i, rfl⟩)
            else 0
          else
            if (enc y (fun i => b i.1)).val = (a (inIdx y)).val then
              (1 : ZMod 2) else 0)) =
      ∑ a : (i : Fin (Superlinear.wireArray W).numLegs) →
        Fin ((Superlinear.wireArray W).dim i), if a = target then T.entry b else 0 :=
    Finset.sum_congr rfl fun a _ => hterm a
  rw [hcongr]
  simp

private lemma localImageEntry_zero {V : Type} [Nonempty V]
    (T₁ T₂ : PlacedTensor V) :
    LocalImageEntry T₁ T₂.numLegs T₂.loc T₂.dim (fun _ => 0) := by
  classical
  refine ⟨Finset.image T₁.loc Finset.univ ∪ Finset.image T₂.loc Finset.univ ∪
      {Classical.arbitrary V},
    fun i => Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
    fun j => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
    fun _ _ _ => 0, fun _ => ?_⟩
  have hmem : Classical.arbitrary V ∈
      Finset.image T₁.loc Finset.univ ∪ Finset.image T₂.loc Finset.univ ∪
        {Classical.arbitrary V} :=
    Finset.mem_union_right _ (Finset.mem_singleton_self _)
  change (0 : ZMod 2) = ∑ a, T₁.entry a *
    ∏ _y ∈ Finset.image T₁.loc Finset.univ ∪ Finset.image T₂.loc Finset.univ ∪
      {Classical.arbitrary V}, (0 : ZMod 2)
  rw [Finset.prod_eq_zero hmem rfl]
  simp

lemma isTensorWireImpl_of_isLocalImage {V : Type} [Fintype V] [DecidableEq V]
    {T : PlacedTensor V} {W : V → V → ℕ}
    (h : IsLocalImage (Superlinear.wireArray W) T) :
    IsTensorWireImpl T (k := 1) (fun _ => W) :=
  ⟨Nat.one_pos, fun _ => T.entry, fun _ => h, fun _ => by simp⟩

lemma isTensorWireImpl_trans {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {T₁ T₂ : PlacedTensor V} {k : ℕ} {S : Fin k → V → V → ℕ}
    (h1 : IsTensorWireImpl T₁ S) (h2 : IsLocalImage T₁ T₂) :
    IsTensorWireImpl T₂ S := by
  classical
  rcases h1 with ⟨hk, e₁, he₁, hsum₁⟩
  rcases h2 with ⟨supp, hs₁, hs₂, M, hM⟩
  let e₂ : Fin k → ((j : Fin T₂.numLegs) → Fin (T₂.dim j)) → ZMod 2 :=
    fun j b => ∑ a : (i : Fin T₁.numLegs) → Fin (T₁.dim i),
      e₁ j a * ∏ y ∈ supp, M y (fun q => b q.1) (fun p => a p.1)
  refine ⟨hk, e₂, fun j => ?_, fun b => ?_⟩
  · by_cases hnz₁ : ∃ a, e₁ j a ≠ 0
    · by_cases hnz₂ : ∃ b', e₂ j b' ≠ 0
      · let T₁j : PlacedTensor V :=
          { numLegs := T₁.numLegs, loc := T₁.loc, dim := T₁.dim,
            dim_pos := T₁.dim_pos, entry := e₁ j, nonZero := hnz₁ }
        let T₂j : PlacedTensor V :=
          { numLegs := T₂.numLegs, loc := T₂.loc, dim := T₂.dim,
            dim_pos := T₂.dim_pos, entry := e₂ j, nonZero := hnz₂ }
        have hA : IsLocalImage (Superlinear.wireArray (S j)) T₁j := he₁ j
        have hB : IsLocalImage T₁j T₂j := ⟨supp, hs₁, hs₂, M, fun b' => rfl⟩
        exact isLocalImage_trans hA hB
      · push Not at hnz₂
        have he0 : e₂ j = fun _ => 0 := funext hnz₂
        rw [he0]
        exact localImageEntry_zero (Superlinear.wireArray (S j)) T₂
    · push Not at hnz₁
      have he0 : e₂ j = fun _ => 0 := funext fun b' => by
        simp [e₂, hnz₁]
      rw [he0]
      exact localImageEntry_zero (Superlinear.wireArray (S j)) T₂
  · rw [hM b]
    have hcongr : (∑ a : (i : Fin T₁.numLegs) → Fin (T₁.dim i),
          T₁.entry a * ∏ y ∈ supp, M y (fun q => b q.1) (fun p => a p.1)) =
        ∑ a, ∑ j : Fin k, e₁ j a * ∏ y ∈ supp, M y (fun q => b q.1) (fun p => a p.1) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hsum₁ a, Finset.sum_mul]
    rw [hcongr, Finset.sum_comm]

lemma isTensorWireImpl_tensorProd {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {T₁ T₂ : PlacedTensor V} {k₁ k₂ : ℕ}
    {S₁ : Fin k₁ → V → V → ℕ} {S₂ : Fin k₂ → V → V → ℕ}
    (h1 : IsTensorWireImpl T₁ S₁) (h2 : IsTensorWireImpl T₂ S₂) :
    IsTensorWireImpl (tensorProd T₁ T₂)
      (fun p : Fin (k₁ * k₂) => fun u v =>
        S₁ (finProdFinEquiv.symm p).1 u v + S₂ (finProdFinEquiv.symm p).2 u v) := by
  classical
  rcases h1 with ⟨hk₁, e₁, he₁, hsum₁⟩
  rcases h2 with ⟨hk₂, e₂, he₂, hsum₂⟩
  let eProd : Fin (k₁ * k₂) →
      ((i : Fin (tensorProd T₁ T₂).numLegs) → Fin ((tensorProd T₁ T₂).dim i)) → ZMod 2 :=
    fun p a =>
      let pq := finProdFinEquiv.symm p
      e₁ pq.1 (fun i => Fin.cast (by simp [tensorProd, Fin.append_left])
        (a (Fin.castAdd T₂.numLegs i))) *
      e₂ pq.2 (fun j => Fin.cast (by simp [tensorProd, Fin.append_right])
        (a (Fin.natAdd T₁.numLegs j)))
  refine ⟨Nat.mul_pos hk₁ hk₂, eProd, fun p => ?_, fun a => ?_⟩
  · let pq := finProdFinEquiv.symm p
    by_cases hnz₁ : ∃ x₁, e₁ pq.1 x₁ ≠ 0
    · by_cases hnz₂ : ∃ x₂, e₂ pq.2 x₂ ≠ 0
      · let T₁j : PlacedTensor V :=
          { numLegs := T₁.numLegs, loc := T₁.loc, dim := T₁.dim,
            dim_pos := T₁.dim_pos, entry := e₁ pq.1, nonZero := hnz₁ }
        let T₂j : PlacedTensor V :=
          { numLegs := T₂.numLegs, loc := T₂.loc, dim := T₂.dim,
            dim_pos := T₂.dim_pos, entry := e₂ pq.2, nonZero := hnz₂ }
        have hW : IsLocalImage
            (Superlinear.wireArray (fun u v => S₁ pq.1 u v + S₂ pq.2 u v))
            (tensorProd (Superlinear.wireArray (S₁ pq.1)) (Superlinear.wireArray (S₂ pq.2))) :=
          isLocalImage_add_wireArray (S₁ pq.1) (S₂ pq.2)
        have hC : IsLocalImage
            (tensorProd (Superlinear.wireArray (S₁ pq.1)) (Superlinear.wireArray (S₂ pq.2)))
            (tensorProd T₁j T₂j) :=
          isLocalImage_tensorProd_cong (he₁ pq.1) (he₂ pq.2)
        have hT : IsLocalImage
            (Superlinear.wireArray (fun u v => S₁ pq.1 u v + S₂ pq.2 u v))
            (tensorProd T₁j T₂j) :=
          isLocalImage_trans hW hC
        exact hT
      · push Not at hnz₂
        have he0 : eProd p = fun _ => 0 := funext fun a' => by
          dsimp only [eProd]
          change e₁ pq.1 _ * e₂ pq.2 _ = 0
          rw [hnz₂, mul_zero]
        rw [he0]
        exact localImageEntry_zero _ (tensorProd T₁ T₂)
    · push Not at hnz₁
      have he0 : eProd p = fun _ => 0 := funext fun a' => by
        dsimp only [eProd]
        change e₁ pq.1 _ * e₂ pq.2 _ = 0
        rw [hnz₁, zero_mul]
      rw [he0]
      exact localImageEntry_zero _ (tensorProd T₁ T₂)
  · let a₁ : (i : Fin T₁.numLegs) → Fin (T₁.dim i) := fun i =>
      Fin.cast (by simp [tensorProd, Fin.append_left]) (a (Fin.castAdd T₂.numLegs i))
    let a₂ : (j : Fin T₂.numLegs) → Fin (T₂.dim j) := fun j =>
      Fin.cast (by simp [tensorProd, Fin.append_right]) (a (Fin.natAdd T₁.numLegs j))
    have hprod_eq : (tensorProd T₁ T₂).entry a = T₁.entry a₁ * T₂.entry a₂ := rfl
    rw [hprod_eq, hsum₁ a₁, hsum₂ a₂, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type' (fun j₁ j₂ => e₁ j₁ a₁ * e₂ j₂ a₂)]
    symm
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun p => ?_
    rfl

lemma isWireImpl_of_isTensorWireImpl {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → ℕ} {k : ℕ} {S : Fin k → V → V → ℕ}
    (h : IsTensorWireImpl (Superlinear.wireArray D) S) :
    Superlinear.IsWireImpl D S := by
  rcases h with ⟨hk, e, he, hsum⟩
  exact ⟨hk, e, he, hsum⟩

/-! ### Layer C: Finite `BigTensor` Monoid, `optTensorCost`, and Scale-1 Tensor Prices -/

lemma isLocalImage_tensorProd_scalarOne_left {Y : Type*} (T : PlacedTensor Y) :
    IsLocalImage T (tensorProd (scalarOne Y) T) := by
  let e : Fin (tensorProd (scalarOne Y) T).numLegs ≃ Fin T.numLegs :=
    finCongr (Nat.zero_add T.numLegs)
  have hj (j : Fin (tensorProd (scalarOne Y) T).numLegs) :
      j = Fin.natAdd (scalarOne Y).numLegs (e j) :=
    Fin.ext (Nat.zero_add (e j).val).symm
  refine isLocalImage_perm e ?_ ?_ ?_
  · intro j
    change T.loc (e j) = Fin.append (scalarOne Y).loc T.loc j
    conv_rhs => rw [hj j, Fin.append_right]
  · intro j
    change T.dim (e j) = Fin.append (scalarOne Y).dim T.dim j
    conv_rhs => rw [hj j, Fin.append_right]
  · intro b
    change (scalarOne Y).entry _ * T.entry _ = _
    have hs : ∀ a, (scalarOne Y).entry a = (1 : ZMod 2) := fun _ => rfl
    rw [hs, one_mul]
    congr 1
    funext i
    ext
    change (b (Fin.natAdd (scalarOne Y).numLegs i)).val = (b (e.symm i)).val
    have heq : Fin.natAdd (scalarOne Y).numLegs i = e.symm i := Fin.ext (Nat.zero_add i.val)
    rw [heq]

lemma isLocalImage_tensorProd_scalarOne_left_inv {Y : Type*} (T : PlacedTensor Y) :
    IsLocalImage (tensorProd (scalarOne Y) T) T := by
  let e : Fin T.numLegs ≃ Fin (tensorProd (scalarOne Y) T).numLegs :=
    finCongr (Nat.zero_add T.numLegs).symm
  have he (j : Fin T.numLegs) : e j = Fin.natAdd (scalarOne Y).numLegs j :=
    Fin.ext (Nat.zero_add j.val).symm
  refine isLocalImage_perm e ?_ ?_ ?_
  · intro j
    change Fin.append (scalarOne Y).loc T.loc (e j) = T.loc j
    rw [he j, Fin.append_right]
  · intro j
    change Fin.append (scalarOne Y).dim T.dim (e j) = T.dim j
    rw [he j, Fin.append_right]
  · intro b
    change T.entry b = (scalarOne Y).entry _ * T.entry _
    have hs : ∀ a, (scalarOne Y).entry a = (1 : ZMod 2) := fun _ => rfl
    rw [hs, one_mul]
    congr 1
    funext j
    apply Fin.ext
    simp only [Fin.val_cast]
    rw [← he j, e.symm_apply_apply]

lemma isLocalImage_tensorProd_scalarOne_right {Y : Type*} (T : PlacedTensor Y) :
    IsLocalImage T (tensorProd T (scalarOne Y)) := by
  let e : Fin (tensorProd T (scalarOne Y)).numLegs ≃ Fin T.numLegs :=
    finCongr (Nat.add_zero T.numLegs)
  have hj (j : Fin (tensorProd T (scalarOne Y)).numLegs) :
      j = Fin.castAdd (scalarOne Y).numLegs (e j) := Fin.ext rfl
  refine isLocalImage_perm e ?_ ?_ ?_
  · intro j
    change T.loc (e j) = Fin.append T.loc (scalarOne Y).loc j
    conv_rhs => rw [hj j, Fin.append_left]
  · intro j
    change T.dim (e j) = Fin.append T.dim (scalarOne Y).dim j
    conv_rhs => rw [hj j, Fin.append_left]
  · intro b
    change T.entry _ * (scalarOne Y).entry _ = _
    have hs : ∀ a, (scalarOne Y).entry a = (1 : ZMod 2) := fun _ => rfl
    rw [hs, mul_one]
    congr 1

lemma isLocalImage_tensorProd_scalarOne_right_inv {Y : Type*} (T : PlacedTensor Y) :
    IsLocalImage (tensorProd T (scalarOne Y)) T := by
  let e : Fin T.numLegs ≃ Fin (tensorProd T (scalarOne Y)).numLegs :=
    finCongr (Nat.add_zero T.numLegs).symm
  have he (j : Fin T.numLegs) : e j = Fin.castAdd (scalarOne Y).numLegs j := Fin.ext rfl
  refine isLocalImage_perm e ?_ ?_ ?_
  · intro j
    change Fin.append T.loc (scalarOne Y).loc (e j) = T.loc j
    rw [he j, Fin.append_left]
  · intro j
    change Fin.append T.dim (scalarOne Y).dim (e j) = T.dim j
    rw [he j, Fin.append_left]
  · intro b
    change T.entry b = T.entry _ * (scalarOne Y).entry _
    have hs : ∀ a, (scalarOne Y).entry a = (1 : ZMod 2) := fun _ => rfl
    rw [hs, mul_one]
    congr 1

lemma isLocalImage_tensorProd_comm {Y : Type*} (T₁ T₂ : PlacedTensor Y) :
    IsLocalImage (tensorProd T₁ T₂) (tensorProd T₂ T₁) := by
  let e : Fin (T₂.numLegs + T₁.numLegs) ≃ Fin (T₁.numLegs + T₂.numLegs) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  have heL : ∀ j : Fin T₂.numLegs, e (Fin.castAdd T₁.numLegs j) = Fin.natAdd T₁.numLegs j :=
    fun j => by simp [e]
  have heR : ∀ i : Fin T₁.numLegs, e (Fin.natAdd T₂.numLegs i) = Fin.castAdd T₂.numLegs i :=
    fun i => by simp [e]
  have hsymL : ∀ i : Fin T₁.numLegs, e.symm (Fin.castAdd T₂.numLegs i) = Fin.natAdd T₂.numLegs i :=
    fun i => by simp [e]
  have hsymR : ∀ j : Fin T₂.numLegs, e.symm (Fin.natAdd T₁.numLegs j) = Fin.castAdd T₁.numLegs j :=
    fun j => by simp [e]
  refine isLocalImage_perm e ?_ ?_ ?_
  · intro j
    change (tensorProd T₁ T₂).loc (e j) = (tensorProd T₂ T₁).loc j
    dsimp only [tensorProd] at j ⊢
    by_cases hj : j.val < T₂.numLegs
    · have hj_eq : j = Fin.castAdd T₁.numLegs ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hj_eq, heL, Fin.append_right, Fin.append_left]
    · have hj_eq : j = Fin.natAdd T₂.numLegs ⟨j.val - T₂.numLegs, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hj_eq, heR, Fin.append_left, Fin.append_right]
  · intro j
    change (tensorProd T₁ T₂).dim (e j) = (tensorProd T₂ T₁).dim j
    dsimp only [tensorProd] at j ⊢
    by_cases hj : j.val < T₂.numLegs
    · have hj_eq : j = Fin.castAdd T₁.numLegs ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hj_eq, heL, Fin.append_right, Fin.append_left]
    · have hj_eq : j = Fin.natAdd T₂.numLegs ⟨j.val - T₂.numLegs, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hj_eq, heR, Fin.append_left, Fin.append_right]
  · intro b
    change T₂.entry _ * T₁.entry _ = T₁.entry _ * T₂.entry _
    rw [mul_comm]
    refine congrArg₂ (· * ·) (congrArg T₁.entry (funext fun i => Fin.ext ?_))
      (congrArg T₂.entry (funext fun j => Fin.ext ?_))
    · simp only [Fin.val_cast]
      exact congrArg (fun x => (b x).val) (Fin.ext (congrArg Fin.val (hsymL i).symm))
    · simp only [Fin.val_cast]
      exact congrArg (fun x => (b x).val) (Fin.ext (congrArg Fin.val (hsymR j).symm))

lemma isLocalImage_tensorProd_assoc {Y : Type*} (T₁ T₂ T₃ : PlacedTensor Y) :
    IsLocalImage (tensorProd (tensorProd T₁ T₂) T₃) (tensorProd T₁ (tensorProd T₂ T₃)) := by
  let e : Fin (T₁.numLegs + (T₂.numLegs + T₃.numLegs)) ≃
      Fin ((T₁.numLegs + T₂.numLegs) + T₃.numLegs) :=
    finCongr (Nat.add_assoc T₁.numLegs T₂.numLegs T₃.numLegs).symm
  have hloc : ∀ j, (tensorProd (tensorProd T₁ T₂) T₃).loc (e j) =
      (tensorProd T₁ (tensorProd T₂ T₃)).loc j := by
    intro j
    dsimp only [tensorProd] at j ⊢
    by_cases hj1 : j.val < T₁.numLegs
    · have hj_eq : j = Fin.castAdd (T₂.numLegs + T₃.numLegs) ⟨j.val, hj1⟩ := Fin.ext rfl
      have he_eq : e j = Fin.castAdd T₃.numLegs (Fin.castAdd T₂.numLegs ⟨j.val, hj1⟩) :=
        Fin.ext rfl
      rw [he_eq, Fin.append_left, Fin.append_left]
      conv_rhs => rw [hj_eq, Fin.append_left]
    · by_cases hj2 : j.val < T₁.numLegs + T₂.numLegs
      · let k : Fin T₂.numLegs := ⟨j.val - T₁.numLegs, by omega⟩
        have hj_eq : j = Fin.natAdd T₁.numLegs (Fin.castAdd T₃.numLegs k) :=
          Fin.ext (by simp [k]; omega)
        have he_eq : e j = Fin.castAdd T₃.numLegs (Fin.natAdd T₁.numLegs k) :=
          Fin.ext (by simp [e, k]; omega)
        rw [he_eq, Fin.append_left, Fin.append_right]
        conv_rhs => rw [hj_eq, Fin.append_right, Fin.append_left]
      · let k : Fin T₃.numLegs := ⟨j.val - (T₁.numLegs + T₂.numLegs), by have := j.isLt; omega⟩
        have hj_eq : j = Fin.natAdd T₁.numLegs (Fin.natAdd T₂.numLegs k) :=
          Fin.ext (by simp [k]; omega)
        have he_eq : e j = Fin.natAdd (T₁.numLegs + T₂.numLegs) k :=
          Fin.ext (by simp [e, k]; omega)
        rw [he_eq, Fin.append_right]
        conv_rhs => rw [hj_eq, Fin.append_right, Fin.append_right]
  have hdim : ∀ j, (tensorProd (tensorProd T₁ T₂) T₃).dim (e j) =
      (tensorProd T₁ (tensorProd T₂ T₃)).dim j := by
    intro j
    dsimp only [tensorProd] at j ⊢
    by_cases hj1 : j.val < T₁.numLegs
    · have hj_eq : j = Fin.castAdd (T₂.numLegs + T₃.numLegs) ⟨j.val, hj1⟩ := Fin.ext rfl
      have he_eq : e j = Fin.castAdd T₃.numLegs (Fin.castAdd T₂.numLegs ⟨j.val, hj1⟩) :=
        Fin.ext rfl
      rw [he_eq, Fin.append_left, Fin.append_left]
      conv_rhs => rw [hj_eq, Fin.append_left]
    · by_cases hj2 : j.val < T₁.numLegs + T₂.numLegs
      · let k : Fin T₂.numLegs := ⟨j.val - T₁.numLegs, by omega⟩
        have hj_eq : j = Fin.natAdd T₁.numLegs (Fin.castAdd T₃.numLegs k) :=
          Fin.ext (by simp [k]; omega)
        have he_eq : e j = Fin.castAdd T₃.numLegs (Fin.natAdd T₁.numLegs k) :=
          Fin.ext (by simp [e, k]; omega)
        rw [he_eq, Fin.append_left, Fin.append_right]
        conv_rhs => rw [hj_eq, Fin.append_right, Fin.append_left]
      · let k : Fin T₃.numLegs := ⟨j.val - (T₁.numLegs + T₂.numLegs), by have := j.isLt; omega⟩
        have hj_eq : j = Fin.natAdd T₁.numLegs (Fin.natAdd T₂.numLegs k) :=
          Fin.ext (by simp [k]; omega)
        have he_eq : e j = Fin.natAdd (T₁.numLegs + T₂.numLegs) k :=
          Fin.ext (by simp [e, k]; omega)
        rw [he_eq, Fin.append_right]
        conv_rhs => rw [hj_eq, Fin.append_right, Fin.append_right]
  refine isLocalImage_perm e hloc hdim fun b => ?_
  change T₁.entry _ * (T₂.entry _ * T₃.entry _) = (T₁.entry _ * T₂.entry _) * T₃.entry _
  rw [← mul_assoc]
  refine congrArg₂ (· * ·)
    (congrArg₂ (· * ·)
      (congrArg T₁.entry (funext fun i => Fin.ext (by
        simp only [Fin.val_cast]
        exact congrArg (fun x => (b x).val) (Fin.ext (by
          change i.val = (e.symm _).val
          dsimp only [e, finCongr]
          rfl)))))
      (congrArg T₂.entry (funext fun j => Fin.ext (by
        simp only [Fin.val_cast]
        exact congrArg (fun x => (b x).val) (Fin.ext (by
          change (Fin.natAdd T₁.numLegs (Fin.castAdd T₃.numLegs j)).val = (e.symm _).val
          dsimp only [e, finCongr]
          rfl))))))
    (congrArg T₃.entry (funext fun k => Fin.ext (by
      simp only [Fin.val_cast]
      exact congrArg (fun x => (b x).val) (Fin.ext (by
        change (Fin.natAdd T₁.numLegs (Fin.natAdd T₂.numLegs k)).val = (e.symm _).val
        dsimp only [e, finCongr]
        simp [tensorProd]; omega)))))

lemma isLocalImage_tensorProd_assoc_inv {Y : Type*} (T₁ T₂ T₃ : PlacedTensor Y) :
    IsLocalImage (tensorProd T₁ (tensorProd T₂ T₃)) (tensorProd (tensorProd T₁ T₂) T₃) := by
  let e : Fin ((T₁.numLegs + T₂.numLegs) + T₃.numLegs) ≃
      Fin (T₁.numLegs + (T₂.numLegs + T₃.numLegs)) :=
    finCongr (Nat.add_assoc T₁.numLegs T₂.numLegs T₃.numLegs)
  have hloc : ∀ j, (tensorProd T₁ (tensorProd T₂ T₃)).loc (e j) =
      (tensorProd (tensorProd T₁ T₂) T₃).loc j := by
    intro j
    dsimp only [tensorProd] at j ⊢
    by_cases hj1 : j.val < T₁.numLegs
    · have hj_eq : j = Fin.castAdd T₃.numLegs (Fin.castAdd T₂.numLegs ⟨j.val, hj1⟩) :=
        Fin.ext rfl
      have he_eq : e j = Fin.castAdd (T₂.numLegs + T₃.numLegs) ⟨j.val, hj1⟩ := Fin.ext rfl
      rw [he_eq, Fin.append_left]
      conv_rhs => rw [hj_eq, Fin.append_left, Fin.append_left]
    · by_cases hj2 : j.val < T₁.numLegs + T₂.numLegs
      · let k : Fin T₂.numLegs := ⟨j.val - T₁.numLegs, by omega⟩
        have hj_eq : j = Fin.castAdd T₃.numLegs (Fin.natAdd T₁.numLegs k) :=
          Fin.ext (by simp [k]; omega)
        have he_eq : e j = Fin.natAdd T₁.numLegs (Fin.castAdd T₃.numLegs k) :=
          Fin.ext (by simp [e, k]; omega)
        rw [he_eq, Fin.append_right, Fin.append_left]
        conv_rhs => rw [hj_eq, Fin.append_left, Fin.append_right]
      · let k : Fin T₃.numLegs := ⟨j.val - (T₁.numLegs + T₂.numLegs), by have := j.isLt; omega⟩
        have hj_eq : j = Fin.natAdd (T₁.numLegs + T₂.numLegs) k :=
          Fin.ext (by simp [k]; omega)
        have he_eq : e j = Fin.natAdd T₁.numLegs (Fin.natAdd T₂.numLegs k) :=
          Fin.ext (by simp [e, k]; omega)
        rw [he_eq, Fin.append_right, Fin.append_right]
        conv_rhs => rw [hj_eq, Fin.append_right]
  have hdim : ∀ j, (tensorProd T₁ (tensorProd T₂ T₃)).dim (e j) =
      (tensorProd (tensorProd T₁ T₂) T₃).dim j := by
    intro j
    dsimp only [tensorProd] at j ⊢
    by_cases hj1 : j.val < T₁.numLegs
    · have hj_eq : j = Fin.castAdd T₃.numLegs (Fin.castAdd T₂.numLegs ⟨j.val, hj1⟩) :=
        Fin.ext rfl
      have he_eq : e j = Fin.castAdd (T₂.numLegs + T₃.numLegs) ⟨j.val, hj1⟩ := Fin.ext rfl
      rw [he_eq, Fin.append_left]
      conv_rhs => rw [hj_eq, Fin.append_left, Fin.append_left]
    · by_cases hj2 : j.val < T₁.numLegs + T₂.numLegs
      · let k : Fin T₂.numLegs := ⟨j.val - T₁.numLegs, by omega⟩
        have hj_eq : j = Fin.castAdd T₃.numLegs (Fin.natAdd T₁.numLegs k) :=
          Fin.ext (by simp [k]; omega)
        have he_eq : e j = Fin.natAdd T₁.numLegs (Fin.castAdd T₃.numLegs k) :=
          Fin.ext (by simp [e, k]; omega)
        rw [he_eq, Fin.append_right, Fin.append_left]
        conv_rhs => rw [hj_eq, Fin.append_left, Fin.append_right]
      · let k : Fin T₃.numLegs := ⟨j.val - (T₁.numLegs + T₂.numLegs), by have := j.isLt; omega⟩
        have hj_eq : j = Fin.natAdd (T₁.numLegs + T₂.numLegs) k :=
          Fin.ext (by simp [k]; omega)
        have he_eq : e j = Fin.natAdd T₁.numLegs (Fin.natAdd T₂.numLegs k) :=
          Fin.ext (by simp [e, k]; omega)
        rw [he_eq, Fin.append_right, Fin.append_right]
        conv_rhs => rw [hj_eq, Fin.append_right]
  refine isLocalImage_perm e hloc hdim fun b => ?_
  change (T₁.entry _ * T₂.entry _) * T₃.entry _ = T₁.entry _ * (T₂.entry _ * T₃.entry _)
  rw [mul_assoc]
  refine congrArg₂ (· * ·)
    (congrArg T₁.entry (funext fun i => Fin.ext (by
      simp only [Fin.val_cast]
      exact congrArg (fun x => (b x).val) (Fin.ext (by
        change (Fin.castAdd T₃.numLegs (Fin.castAdd T₂.numLegs i)).val = (e.symm _).val
        dsimp only [e, finCongr]
        rfl)))))
    (congrArg₂ (· * ·)
      (congrArg T₂.entry (funext fun j => Fin.ext (by
        simp only [Fin.val_cast]
        exact congrArg (fun x => (b x).val) (Fin.ext (by
          change (Fin.castAdd T₃.numLegs (Fin.natAdd T₁.numLegs j)).val = (e.symm _).val
          dsimp only [e, finCongr]
          rfl)))))
      (congrArg T₃.entry (funext fun k => Fin.ext (by
        simp only [Fin.val_cast]
        exact congrArg (fun x => (b x).val) (Fin.ext (by
          change (Fin.natAdd (tensorProd T₁ T₂).numLegs k).val = (e.symm _).val
          dsimp only [e, finCongr]
          simp [tensorProd]; omega))))))

noncomputable def tensorRep {Y : Type*} (T : PlacedTensor Y) : ℕ → PlacedTensor Y
  | 0 => scalarOne Y
  | n + 1 => tensorProd T (tensorRep T n)

noncomputable def tensorProdList {Y : Type*} : List (PlacedTensor Y) → PlacedTensor Y
  | [] => scalarOne Y
  | T :: rest => tensorProd T (tensorProdList rest)

noncomputable def tensorProdVec {Y : Type*} :
    (n : ℕ) → (Fin n → PlacedTensor Y) → PlacedTensor Y
  | 0, _ => scalarOne Y
  | n + 1, F => tensorProd (F 0) (tensorProdVec n (fun i => F i.succ))

noncomputable def bigTensor {Y : Type*} {M : ℕ} (atoms : Fin M → PlacedTensor Y)
    (A : Fin M → ℕ) : PlacedTensor Y :=
  tensorProdList ((List.finRange M).map fun i => tensorRep (atoms i) (A i))

lemma isLocalImage_tensorRep_add {Y : Type*} (T : PlacedTensor Y) (a b : ℕ) :
    IsLocalImage (tensorProd (tensorRep T a) (tensorRep T b)) (tensorRep T (a + b)) ∧
    IsLocalImage (tensorRep T (a + b)) (tensorProd (tensorRep T a) (tensorRep T b)) := by
  induction a with
  | zero =>
    simp only [Nat.zero_add]
    exact ⟨isLocalImage_tensorProd_scalarOne_left_inv _,
      isLocalImage_tensorProd_scalarOne_left _⟩
  | succ a ih =>
    have hstep1 :
        IsLocalImage (tensorProd (tensorProd T (tensorRep T a)) (tensorRep T b))
          (tensorProd T (tensorProd (tensorRep T a) (tensorRep T b))) :=
      isLocalImage_tensorProd_assoc T (tensorRep T a) (tensorRep T b)
    have hstep2 :
        IsLocalImage (tensorProd T (tensorProd (tensorRep T a) (tensorRep T b)))
          (tensorProd T (tensorRep T (a + b))) :=
      isLocalImage_tensorProd_cong (isLocalImage_refl T) ih.1
    have hstep1' :
        IsLocalImage (tensorProd T (tensorRep T (a + b)))
          (tensorProd T (tensorProd (tensorRep T a) (tensorRep T b))) :=
      isLocalImage_tensorProd_cong (isLocalImage_refl T) ih.2
    have hstep2' :
        IsLocalImage (tensorProd T (tensorProd (tensorRep T a) (tensorRep T b)))
          (tensorProd (tensorProd T (tensorRep T a)) (tensorRep T b)) :=
      isLocalImage_tensorProd_assoc_inv T (tensorRep T a) (tensorRep T b)
    have hadd : a + 1 + b = a + b + 1 := by omega
    rw [hadd]
    exact ⟨isLocalImage_trans hstep1 hstep2, isLocalImage_trans hstep1' hstep2'⟩

lemma isLocalImage_tensorProdList_append {Y : Type*} (xs ys : List (PlacedTensor Y)) :
    IsLocalImage (tensorProdList (xs ++ ys))
      (tensorProd (tensorProdList xs) (tensorProdList ys)) ∧
    IsLocalImage (tensorProd (tensorProdList xs) (tensorProdList ys))
      (tensorProdList (xs ++ ys)) := by
  induction xs with
  | nil =>
    exact ⟨isLocalImage_tensorProd_scalarOne_left _, isLocalImage_tensorProd_scalarOne_left_inv _⟩
  | cons x xs ih =>
    refine ⟨?_, ?_⟩
    · exact isLocalImage_trans (isLocalImage_tensorProd_cong (isLocalImage_refl x) ih.1)
        (isLocalImage_tensorProd_assoc_inv x (tensorProdList xs) (tensorProdList ys))
    · exact isLocalImage_trans
        (isLocalImage_tensorProd_assoc x (tensorProdList xs) (tensorProdList ys))
        (isLocalImage_tensorProd_cong (isLocalImage_refl x) ih.2)

lemma isLocalImage_tensorProdList_map_prod {Y α : Type*} (l : List α)
    (F G : α → PlacedTensor Y) :
    IsLocalImage (tensorProd (tensorProdList (l.map F)) (tensorProdList (l.map G)))
      (tensorProdList (l.map fun i => tensorProd (F i) (G i))) ∧
    IsLocalImage (tensorProdList (l.map fun i => tensorProd (F i) (G i)))
      (tensorProd (tensorProdList (l.map F)) (tensorProdList (l.map G))) := by
  induction l with
  | nil =>
    exact ⟨isLocalImage_tensorProd_scalarOne_left_inv _,
      isLocalImage_tensorProd_scalarOne_left _⟩
  | cons a l ih =>
    refine ⟨?_, ?_⟩
    · have h1 := isLocalImage_tensorProd_assoc (F a) (tensorProdList (l.map F))
        (tensorProd (G a) (tensorProdList (l.map G)))
      have h2 := isLocalImage_tensorProd_cong (isLocalImage_refl (F a))
        (isLocalImage_trans
          (isLocalImage_tensorProd_assoc_inv (tensorProdList (l.map F)) (G a)
            (tensorProdList (l.map G)))
          (isLocalImage_trans
            (isLocalImage_tensorProd_cong
              (isLocalImage_tensorProd_comm (tensorProdList (l.map F)) (G a))
              (isLocalImage_refl (tensorProdList (l.map G))))
            (isLocalImage_tensorProd_assoc (G a) (tensorProdList (l.map F))
              (tensorProdList (l.map G)))))
      have h3 := isLocalImage_tensorProd_assoc_inv (F a) (G a)
        (tensorProd (tensorProdList (l.map F)) (tensorProdList (l.map G)))
      have h4 := isLocalImage_tensorProd_cong (isLocalImage_refl (tensorProd (F a) (G a))) ih.1
      exact isLocalImage_trans (isLocalImage_trans h1 h2) (isLocalImage_trans h3 h4)
    · have h1 := isLocalImage_tensorProd_cong (isLocalImage_refl (tensorProd (F a) (G a))) ih.2
      have h2 := isLocalImage_tensorProd_assoc (F a) (G a)
        (tensorProd (tensorProdList (l.map F)) (tensorProdList (l.map G)))
      have h3 := isLocalImage_tensorProd_cong (isLocalImage_refl (F a))
        (isLocalImage_trans
          (isLocalImage_tensorProd_assoc_inv (G a) (tensorProdList (l.map F))
            (tensorProdList (l.map G)))
          (isLocalImage_trans
            (isLocalImage_tensorProd_cong
              (isLocalImage_tensorProd_comm (G a) (tensorProdList (l.map F)))
              (isLocalImage_refl (tensorProdList (l.map G))))
            (isLocalImage_tensorProd_assoc (tensorProdList (l.map F)) (G a)
              (tensorProdList (l.map G)))))
      have h4 := isLocalImage_tensorProd_assoc_inv (F a) (tensorProdList (l.map F))
        (tensorProd (G a) (tensorProdList (l.map G)))
      exact isLocalImage_trans (isLocalImage_trans h1 h2) (isLocalImage_trans h3 h4)

lemma isLocalImage_tensorProdList_cong {Y : Type*} :
    ∀ {xs ys : List (PlacedTensor Y)},
      xs.length = ys.length →
      (∀ (i : ℕ) (hi1 : i < xs.length) (hi2 : i < ys.length),
        IsLocalImage xs[i] ys[i]) →
      IsLocalImage (tensorProdList xs) (tensorProdList ys)
  | [], [], _, _ => isLocalImage_refl _
  | x :: xs, y :: ys, hlen, hmem => by
    have hxy := hmem 0 (by simp) (by simp)
    have hrest : IsLocalImage (tensorProdList xs) (tensorProdList ys) :=
      isLocalImage_tensorProdList_cong (by simpa using hlen)
        fun i hi1 hi2 => hmem (i + 1) (by simpa using hi1) (by simpa using hi2)
    exact isLocalImage_tensorProd_cong hxy hrest

lemma isLocalImage_bigTensor_add {Y : Type*} {M : ℕ} (atoms : Fin M → PlacedTensor Y)
    (A B : Fin M → ℕ) :
    IsLocalImage (tensorProd (bigTensor atoms A) (bigTensor atoms B))
      (bigTensor atoms (A + B)) ∧
    IsLocalImage (bigTensor atoms (A + B))
      (tensorProd (bigTensor atoms A) (bigTensor atoms B)) := by
  have h1 := isLocalImage_tensorProdList_map_prod (List.finRange M)
    (fun i => tensorRep (atoms i) (A i)) (fun i => tensorRep (atoms i) (B i))
  have hc1 : IsLocalImage
      (tensorProdList ((List.finRange M).map fun i =>
        tensorProd (tensorRep (atoms i) (A i)) (tensorRep (atoms i) (B i))))
      (bigTensor atoms (A + B)) := by
    refine isLocalImage_tensorProdList_cong (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map]
    exact (isLocalImage_tensorRep_add (atoms _) (A _) (B _)).1
  have hc2 : IsLocalImage (bigTensor atoms (A + B))
      (tensorProdList ((List.finRange M).map fun i =>
        tensorProd (tensorRep (atoms i) (A i)) (tensorRep (atoms i) (B i)))) := by
    refine isLocalImage_tensorProdList_cong (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map]
    exact (isLocalImage_tensorRep_add (atoms _) (A _) (B _)).2
  exact ⟨isLocalImage_trans h1.1 hc1, isLocalImage_trans hc2 h1.2⟩

lemma isLocalImage_bigTensor_mono {V : Type} [Nonempty V] {M : ℕ}
    (atoms : Fin M → PlacedTensor V) {A B : Fin M → ℕ} (hAB : ∀ i, A i ≤ B i) :
    IsLocalImage (bigTensor atoms B) (bigTensor atoms A) := by
  have hsplit : B = A + (B - A) := funext fun i => (Nat.add_sub_of_le (hAB i)).symm
  rw [hsplit]
  exact isLocalImage_trans (isLocalImage_bigTensor_add atoms A (B - A)).2
    (isLocalImage_tensorProd_proj₁ _ _)

lemma isLocalImage_tensorProdList_single {Y : Type*} {M : ℕ} (atoms : Fin M → PlacedTensor Y)
    (i₀ : Fin M) :
    ∀ l : List (Fin M), l.Nodup → i₀ ∈ l →
      IsLocalImage (tensorProdList (l.map fun i =>
          tensorRep (atoms i) (if i = i₀ then 1 else 0))) (atoms i₀) ∧
      IsLocalImage (atoms i₀) (tensorProdList (l.map fun i =>
          tensorRep (atoms i) (if i = i₀ then 1 else 0)))
  | [], _, hmem => absurd hmem (by simp)
  | a :: l, hnd, hmem => by
    have hnd_tail : l.Nodup := (List.nodup_cons.mp hnd).2
    have ha_notin : a ∉ l := (List.nodup_cons.mp hnd).1
    by_cases ha : a = i₀
    · subst ha
      have htail_zero :
          IsLocalImage (tensorProdList (l.map fun i =>
            tensorRep (atoms i) (if i = a then 1 else 0))) (scalarOne Y) ∧
          IsLocalImage (scalarOne Y) (tensorProdList (l.map fun i =>
            tensorRep (atoms i) (if i = a then 1 else 0))) := by
        clear hnd hnd_tail hmem
        induction l with
        | nil => exact ⟨isLocalImage_refl _, isLocalImage_refl _⟩
        | cons x xs ih =>
          have hx_ne : x ≠ a := fun h => ha_notin (by simp [h])
          have hxs_notin : a ∉ xs := fun h => ha_notin (by simp [h])
          obtain ⟨ih1, ih2⟩ := ih hxs_notin
          have hpow : tensorRep (atoms x) (if x = a then 1 else 0) = scalarOne Y := by
            simp [hx_ne, tensorRep]
          refine ⟨?_, ?_⟩
          · change IsLocalImage (tensorProd _ _) (scalarOne Y)
            dsimp only
            rw [hpow]
            exact isLocalImage_trans (isLocalImage_tensorProd_scalarOne_left_inv _) ih1
          · change IsLocalImage (scalarOne Y) (tensorProd _ _)
            dsimp only
            rw [hpow]
            exact isLocalImage_trans ih2 (isLocalImage_tensorProd_scalarOne_left _)
      have hhead :
          IsLocalImage (tensorRep (atoms a) (if a = a then 1 else 0)) (atoms a) ∧
          IsLocalImage (atoms a) (tensorRep (atoms a) (if a = a then 1 else 0)) := by
        simp only [↓reduceIte, tensorRep]
        exact ⟨isLocalImage_tensorProd_scalarOne_right_inv _,
          isLocalImage_tensorProd_scalarOne_right _⟩
      refine ⟨?_, ?_⟩
      · exact isLocalImage_trans (isLocalImage_tensorProd_cong hhead.1 htail_zero.1)
          (isLocalImage_tensorProd_scalarOne_right_inv _)
      · exact isLocalImage_trans (isLocalImage_tensorProd_scalarOne_right _)
          (isLocalImage_tensorProd_cong hhead.2 htail_zero.2)
    · have hi₀_l : i₀ ∈ l := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl ha
        · exact h
      obtain ⟨ih1, ih2⟩ := isLocalImage_tensorProdList_single atoms i₀ l hnd_tail hi₀_l
      have hpow : tensorRep (atoms a) (if a = i₀ then 1 else 0) = scalarOne Y := by
        simp [ha, tensorRep]
      refine ⟨?_, ?_⟩
      · change IsLocalImage (tensorProd _ _) (atoms i₀)
        dsimp only
        rw [hpow]
        exact isLocalImage_trans (isLocalImage_tensorProd_scalarOne_left_inv _) ih1
      · change IsLocalImage (atoms i₀) (tensorProd _ _)
        dsimp only
        rw [hpow]
        exact isLocalImage_trans ih2 (isLocalImage_tensorProd_scalarOne_left _)

lemma isLocalImage_bigTensor_single {Y : Type*} {M : ℕ} (atoms : Fin M → PlacedTensor Y)
    (i₀ : Fin M) :
    IsLocalImage (bigTensor atoms (Pi.single i₀ 1)) (atoms i₀) ∧
    IsLocalImage (atoms i₀) (bigTensor atoms (Pi.single i₀ 1)) := by
  have heq : (fun i : Fin M => tensorRep (atoms i) ((Pi.single (M := fun _ => ℕ) i₀ 1) i)) =
      (fun i : Fin M => tensorRep (atoms i) (if i = i₀ then 1 else 0)) := by
    funext i
    by_cases h : i = i₀ <;> simp [h]
  dsimp only [bigTensor]
  rw [heq]
  exact isLocalImage_tensorProdList_single atoms i₀ (List.finRange M)
    (List.nodup_finRange M) (List.mem_finRange i₀)

lemma isLocalImage_tensorProdList_scalarOne_filter {Y α : Type*} (F : α → PlacedTensor Y)
    (p : α → Prop) [DecidablePred p] :
    ∀ l : List α,
      (∀ x ∈ l, ¬ p x → F x = scalarOne Y) →
      IsLocalImage (tensorProdList (l.map F)) (tensorProdList ((l.filter p).map F)) ∧
      IsLocalImage (tensorProdList ((l.filter p).map F)) (tensorProdList (l.map F))
  | [], _ => ⟨isLocalImage_refl _, isLocalImage_refl _⟩
  | x :: l, hx => by
    obtain ⟨ih1, ih2⟩ := isLocalImage_tensorProdList_scalarOne_filter F p l
      fun y hy => hx y (by simp [hy])
    by_cases hpx : p x
    · simp only [List.filter_cons, decide_eq_true hpx, ↓reduceIte, List.map_cons]
      exact ⟨isLocalImage_tensorProd_cong (isLocalImage_refl _) ih1,
        isLocalImage_tensorProd_cong (isLocalImage_refl _) ih2⟩
    · have hFx : F x = scalarOne Y := hx x (by simp) hpx
      simp only [List.filter_cons, decide_eq_false hpx, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, hFx]
      exact ⟨isLocalImage_trans (isLocalImage_tensorProd_scalarOne_left_inv _) ih1,
        isLocalImage_trans ih2 (isLocalImage_tensorProd_scalarOne_left _)⟩

lemma isLocalImage_tensorProdList_perm {Y : Type*} {xs ys : List (PlacedTensor Y)}
    (h : xs.Perm ys) :
    IsLocalImage (tensorProdList xs) (tensorProdList ys) := by
  induction h with
  | nil => exact isLocalImage_refl _
  | cons x _ ih => exact isLocalImage_tensorProd_cong (isLocalImage_refl x) ih
  | swap x y zs =>
    refine isLocalImage_trans (isLocalImage_tensorProd_assoc_inv y x (tensorProdList zs)) ?_
    refine isLocalImage_trans (isLocalImage_tensorProd_cong (isLocalImage_tensorProd_comm y x)
      (isLocalImage_refl _)) ?_
    exact isLocalImage_tensorProd_assoc x y (tensorProdList zs)
  | trans _ _ ih1 ih2 => exact isLocalImage_trans ih1 ih2

lemma isLocalImage_tensorProdVec_list {Y : Type*} :
    ∀ (n : ℕ) (F : Fin n → PlacedTensor Y),
      IsLocalImage (tensorProdVec n F) (tensorProdList ((List.finRange n).map F)) ∧
      IsLocalImage (tensorProdList ((List.finRange n).map F)) (tensorProdVec n F)
  | 0, _ => ⟨isLocalImage_refl _, isLocalImage_refl _⟩
  | n + 1, F => by
    obtain ⟨ih1, ih2⟩ := isLocalImage_tensorProdVec_list n (fun i => F i.succ)
    have hlist : (List.finRange (n + 1)).map F =
        F 0 :: (List.finRange n).map (fun i => F i.succ) := by
      rw [List.finRange_succ, List.map_cons, List.map_map]
      rfl
    rw [hlist]
    exact ⟨isLocalImage_tensorProd_cong (isLocalImage_refl _) ih1,
      isLocalImage_tensorProd_cong (isLocalImage_refl _) ih2⟩

lemma isLocalImage_tensorRep_wireArray {V : Type} [Fintype V] [DecidableEq V]
    (u v : V) : ∀ w : ℕ,
    IsLocalImage (tensorRep (wireTensor u v 1) w)
      (Superlinear.wireArray (fun x y => if x = u ∧ y = v then w else 0)) ∧
    IsLocalImage (Superlinear.wireArray (fun x y => if x = u ∧ y = v then w else 0))
      (tensorRep (wireTensor u v 1) w)
  | 0 => by
    have h0 : (fun x y : V => if x = u ∧ y = v then (0 : ℕ) else 0) = 0 := by
      funext x y; simp
    rw [h0]
    exact ⟨isLocalImage_scalarOne_wireArray0, isLocalImage_wireArray0_scalarOne⟩
  | w + 1 => by
    obtain ⟨ih1, ih2⟩ := isLocalImage_tensorRep_wireArray u v w
    let W₁ : V → V → ℕ := fun x y => if x = u ∧ y = v then 1 else 0
    let W₂ : V → V → ℕ := fun x y => if x = u ∧ y = v then w else 0
    have hadd_W : (fun x y : V => if x = u ∧ y = v then w + 1 else 0) =
        fun x y => W₁ x y + W₂ x y := by
      funext x y
      by_cases h : x = u ∧ y = v <;> simp [W₁, W₂, h, Nat.add_comm]
    rw [hadd_W]
    refine ⟨?_, ?_⟩
    · exact isLocalImage_trans
        (isLocalImage_tensorProd_cong (isLocalImage_wireTensor_wireArray u v 1) ih1)
        (isLocalImage_wireArray_add W₁ W₂)
    · exact isLocalImage_trans (isLocalImage_add_wireArray W₁ W₂)
        (isLocalImage_tensorProd_cong (isLocalImage_wireArray_wireTensor u v 1) ih2)

lemma isLocalImage_tensorProdList_wireArray_finset {V : Type} [Fintype V] [DecidableEq V]
    (W : V → V → ℕ) :
    ∀ l : List (V × V), l.Nodup →
      IsLocalImage
        (tensorProdList (l.map fun uv =>
          Superlinear.wireArray (fun x y => if x = uv.1 ∧ y = uv.2 then W uv.1 uv.2 else 0)))
        (Superlinear.wireArray fun x y => if (x, y) ∈ l then W x y else 0) ∧
      IsLocalImage
        (Superlinear.wireArray fun x y => if (x, y) ∈ l then W x y else 0)
        (tensorProdList (l.map fun uv =>
          Superlinear.wireArray (fun x y => if x = uv.1 ∧ y = uv.2 then W uv.1 uv.2 else 0)))
  | [], _ => by
    have h0 : (fun x y : V => if (x, y) ∈ ([] : List (V × V)) then W x y else 0) = 0 := by
      funext x y; simp
    rw [h0]
    exact ⟨isLocalImage_scalarOne_wireArray0, isLocalImage_wireArray0_scalarOne⟩
  | uv :: l, hnd => by
    have hnd' : l.Nodup := (List.nodup_cons.mp hnd).2
    have huv_notin : uv ∉ l := (List.nodup_cons.mp hnd).1
    obtain ⟨ih1, ih2⟩ := isLocalImage_tensorProdList_wireArray_finset W l hnd'
    let W₁ : V → V → ℕ := fun x y => if x = uv.1 ∧ y = uv.2 then W uv.1 uv.2 else 0
    let W₂ : V → V → ℕ := fun x y => if (x, y) ∈ l then W x y else 0
    have hsum : (fun x y : V => if (x, y) ∈ uv :: l then W x y else 0) =
        fun x y => W₁ x y + W₂ x y := by
      funext x y
      by_cases h1 : (x, y) = uv
      · subst h1
        have h2 : (x, y) ∉ l := huv_notin
        simp [W₁, W₂, h2]
      · have hne : ¬ (x = uv.1 ∧ y = uv.2) := fun ⟨hx, hy⟩ => h1 (Prod.ext hx hy)
        simp [W₁, W₂, h1, hne]
    rw [hsum]
    refine ⟨?_, ?_⟩
    · exact isLocalImage_trans (isLocalImage_tensorProd_cong (isLocalImage_refl _) ih1)
        (isLocalImage_wireArray_add W₁ W₂)
    · exact isLocalImage_trans (isLocalImage_add_wireArray W₁ W₂)
        (isLocalImage_tensorProd_cong (isLocalImage_refl _) ih2)

lemma wireTensor_one_inj {V : Type} (u₁ v₁ u₂ v₂ : V)
    (h : wireTensor u₁ v₁ 1 = wireTensor u₂ v₂ 1) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hloc : ∀ {T₁ T₂ : PlacedTensor V}, T₁ = T₂ →
      ∀ (i : ℕ) (hi₁ : i < T₁.numLegs) (hi₂ : i < T₂.numLegs),
        T₁.loc ⟨i, hi₁⟩ = T₂.loc ⟨i, hi₂⟩ := by
    rintro T _ rfl i hi₁ hi₂; rfl
  exact ⟨hloc h 0 Nat.zero_lt_two Nat.zero_lt_two,
    hloc h 1 Nat.one_lt_two Nat.one_lt_two⟩

lemma isLocalImage_wireTensor_list {V : Type} [Fintype V]
    {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (wireIdx : V × V → Fin M)
    (hwire : ∀ uv, atoms (wireIdx uv) = wireTensor uv.1 uv.2 1)
    (W : V → V → ℕ) :
    let AW : Fin M → ℕ := fun i =>
      if h : ∃ uv : V × V, wireIdx uv = i then W h.choose.1 h.choose.2 else 0
    IsLocalImage (bigTensor atoms AW) (Superlinear.wireArray W) ∧
    IsLocalImage (Superlinear.wireArray W) (bigTensor atoms AW) := by
  classical
  intro AW
  have hwireIdx_inj : Function.Injective wireIdx := by
    intro uv₁ uv₂ heq
    have h1 := (hwire uv₁).symm.trans ((congrArg atoms heq).trans (hwire uv₂))
    have h2 := wireTensor_one_inj uv₁.1 uv₁.2 uv₂.1 uv₂.2 h1
    exact Prod.ext h2.1 h2.2
  have hAW_at : ∀ uv : V × V, AW (wireIdx uv) = W uv.1 uv.2 := by
    intro uv
    have hex : ∃ uv' : V × V, wireIdx uv' = wireIdx uv := ⟨uv, rfl⟩
    rw [show AW (wireIdx uv) = W hex.choose.1 hex.choose.2 from dif_pos hex]
    have heq := hwireIdx_inj hex.choose_spec
    rw [heq]
  let p : Fin M → Prop := fun i => ∃ uv : V × V, wireIdx uv = i
  have hfilt := isLocalImage_tensorProdList_scalarOne_filter
    (fun i => tensorRep (atoms i) (AW i)) p (List.finRange M)
    fun i _ hi => by
      have h0 : AW i = 0 := dif_neg hi
      rw [h0, tensorRep]
  let lUV : List (V × V) := Finset.univ.toList
  have hperm_idx :
      ((List.finRange M).filter p).Perm (lUV.map wireIdx) := by
    refine (List.perm_iff_count).mpr fun i => ?_
    have hnd1 : ((List.finRange M).filter p).Nodup :=
      (List.nodup_finRange M).filter _
    have hnd2 : (lUV.map wireIdx).Nodup :=
      (Finset.nodup_toList _).map hwireIdx_inj
    by_cases hi : p i
    · have hm1 : i ∈ (List.finRange M).filter p := by
        simp [List.mem_filter, hi]
      rcases hi with ⟨uv, rfl⟩
      have hm2 : wireIdx uv ∈ lUV.map wireIdx :=
        List.mem_map.mpr ⟨uv, Finset.mem_toList.mpr (Finset.mem_univ uv), rfl⟩
      rw [List.Nodup.count hnd1, if_pos hm1, List.Nodup.count hnd2, if_pos hm2]
    · have hm1 : i ∉ (List.finRange M).filter p := by
        simp [List.mem_filter, hi]
      have hm2 : i ∉ lUV.map wireIdx := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨uv, _, rfl⟩
        exact hi ⟨uv, rfl⟩
      rw [List.count_eq_zero.mpr hm1, List.count_eq_zero.mpr hm2]
  have hperm_tensors :
      (((List.finRange M).filter p).map fun i => tensorRep (atoms i) (AW i)).Perm
        (lUV.map fun uv => tensorRep (wireTensor uv.1 uv.2 1) (W uv.1 uv.2)) := by
    have h1 := hperm_idx.map (fun i => tensorRep (atoms i) (AW i))
    have hmap : (lUV.map wireIdx).map (fun i => tensorRep (atoms i) (AW i)) =
        lUV.map fun uv => tensorRep (wireTensor uv.1 uv.2 1) (W uv.1 uv.2) := by
      rw [List.map_map]
      refine List.map_congr_left fun uv _ => ?_
      change tensorRep (atoms (wireIdx uv)) (AW (wireIdx uv)) = _
      rw [hwire uv, hAW_at uv]
    rwa [hmap] at h1
  have hperm1 : IsLocalImage
      (tensorProdList (((List.finRange M).filter p).map fun i => tensorRep (atoms i) (AW i)))
      (tensorProdList (lUV.map fun uv => tensorRep (wireTensor uv.1 uv.2 1) (W uv.1 uv.2))) :=
    isLocalImage_tensorProdList_perm hperm_tensors
  have hperm2 : IsLocalImage
      (tensorProdList (lUV.map fun uv => tensorRep (wireTensor uv.1 uv.2 1) (W uv.1 uv.2)))
      (tensorProdList (((List.finRange M).filter p).map fun i => tensorRep (atoms i) (AW i))) :=
    isLocalImage_tensorProdList_perm hperm_tensors.symm
  have hpow_w1 : IsLocalImage
      (tensorProdList (lUV.map fun uv => tensorRep (wireTensor uv.1 uv.2 1) (W uv.1 uv.2)))
      (tensorProdList (lUV.map fun uv =>
        Superlinear.wireArray (fun x y => if x = uv.1 ∧ y = uv.2 then W uv.1 uv.2 else 0))) := by
    refine isLocalImage_tensorProdList_cong (by simp) fun i _ _ => ?_
    simp only [List.getElem_map]
    exact (isLocalImage_tensorRep_wireArray _ _ _).1
  have hpow_w2 : IsLocalImage
      (tensorProdList (lUV.map fun uv =>
        Superlinear.wireArray (fun x y => if x = uv.1 ∧ y = uv.2 then W uv.1 uv.2 else 0)))
      (tensorProdList (lUV.map fun uv => tensorRep (wireTensor uv.1 uv.2 1) (W uv.1 uv.2))) := by
    refine isLocalImage_tensorProdList_cong (by simp) fun i _ _ => ?_
    simp only [List.getElem_map]
    exact (isLocalImage_tensorRep_wireArray _ _ _).2
  have hfin := isLocalImage_tensorProdList_wireArray_finset W lUV (Finset.nodup_toList _)
  have hW_eq : (fun x y : V => if (x, y) ∈ lUV then W x y else 0) = W := by
    funext x y
    simp [lUV]
  rw [hW_eq] at hfin
  exact ⟨isLocalImage_trans hfilt.1 (isLocalImage_trans hperm1 (isLocalImage_trans hpow_w1 hfin.1)),
    isLocalImage_trans hfin.2 (isLocalImage_trans hpow_w2 (isLocalImage_trans hperm2 hfilt.2))⟩

lemma isTensorWireImpl_sum_of_sameShape {V : Type} [Fintype V] [DecidableEq V]
    {m n : ℕ} (hm : 1 ≤ m) (loc : Fin n → V) (dim : Fin n → ℕ)
    (hdim : ∀ i, 0 < dim i)
    (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
    (hE : ∀ j, ∃ a, entries j a ≠ 0)
    (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0)
    (T₀ : PlacedTensor V)
    (k : Fin m → ℕ) (S : ∀ j : Fin m, Fin (k j) → V → V → ℕ)
    (himpl : ∀ j : Fin m,
      IsTensorWireImpl (tensorProd T₀ ⟨n, loc, dim, hdim, entries j, hE j⟩) (S j)) :
    let kTot := Fintype.card (Σ j : Fin m, Fin (k j))
    let eSig : Fin kTot ≃ Σ j : Fin m, Fin (k j) := (Fintype.equivFin _).symm
    IsTensorWireImpl
      (tensorProd T₀ ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩)
      (fun r => S (eSig r).1 (eSig r).2) := by
  classical
  intro kTot eSig
  choose hk_j e_j he_j hsum_j using himpl
  have hkTot : 0 < kTot := by
    rw [Fintype.card_pos_iff]
    exact ⟨⟨⟨0, hm⟩, ⟨0, hk_j ⟨0, hm⟩⟩⟩⟩
  let Tsum : PlacedTensor V :=
    tensorProd T₀ ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩
  let eTot : Fin kTot → ((i : Fin Tsum.numLegs) → Fin (Tsum.dim i)) → ZMod 2 :=
    fun r a => e_j (eSig r).1 (eSig r).2 a
  refine ⟨hkTot, eTot, ?_, ?_⟩
  · intro r
    exact he_j (eSig r).1 (eSig r).2
  · intro a
    let a₁ : (i : Fin T₀.numLegs) → Fin (T₀.dim i) := fun i =>
      Fin.cast (by simp [tensorProd, Fin.append_left]) (a (Fin.castAdd n i))
    let a₂ : (j : Fin n) → Fin (dim j) := fun j =>
      Fin.cast (by simp [tensorProd, Fin.append_right]) (a (Fin.natAdd T₀.numLegs j))
    have hTsum : Tsum.entry a = T₀.entry a₁ * (∑ j : Fin m, entries j a₂) := rfl
    rw [hTsum, Finset.mul_sum]
    have hterm : ∀ j : Fin m, T₀.entry a₁ * entries j a₂ = ∑ s : Fin (k j), e_j j s a :=
      fun j => hsum_j j a
    simp_rw [hterm]
    symm
    rw [Fintype.sum_equiv eSig _ (fun p => e_j p.1 p.2 a) (fun _ => rfl)]
    exact Fintype.sum_sigma (f := fun p : Σ j : Fin m, Fin (k j) => e_j p.1 p.2 a)

lemma isTensorWireImpl_sumRep_of_sameShape {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V)
    {m n : ℕ} (hm : 1 ≤ m) (loc : Fin n → V) (dim : Fin n → ℕ)
    (hdim : ∀ i, 0 < dim i)
    (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
    (hE : ∀ j, ∃ a, entries j a ≠ 0)
    (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0) :
    ∀ (r : ℕ) (T₀ : PlacedTensor V) (k : (Fin r → Fin m) → ℕ)
      (S : ∀ w : Fin r → Fin m, Fin (k w) → V → V → ℕ)
      (_himpl : ∀ w : Fin r → Fin m,
        IsTensorWireImpl (tensorProd T₀ (tensorProdVec r (fun s =>
          ⟨n, loc, dim, hdim, entries (w s), hE (w s)⟩))) (S w)),
      ∃ (kTot : ℕ) (S_tot : Fin kTot → V → V → ℕ),
        IsTensorWireImpl (tensorProd T₀ (tensorRep
          ⟨n, loc, dim, hdim, fun b => ∑ j : Fin m, entries j b, hSum⟩ r)) S_tot ∧
        ∑ jTot : Fin kTot, (2 : ℝ) ^ wireDot d.distMat (S_tot jTot) =
          ∑ w : Fin r → Fin m, ∑ s : Fin (k w), (2 : ℝ) ^ wireDot d.distMat (S w s) := by
  intro r
  let Tsum : PlacedTensor V :=
    ⟨n, loc, dim, hdim, fun b => ∑ j : Fin m, entries j b, hSum⟩
  let F : Fin m → PlacedTensor V := fun j => ⟨n, loc, dim, hdim, entries j, hE j⟩
  induction r with
  | zero =>
    intro T₀ k S himpl
    refine ⟨k Fin.elim0, S Fin.elim0, himpl Fin.elim0, ?_⟩
    symm
    rw [Finset.sum_eq_single Fin.elim0]
    · intro w _ hw; exact absurd (funext fun i => Fin.elim0 i) hw
    · intro h; exact absurd (Finset.mem_univ Fin.elim0) h
  | succ r ih =>
    intro T₀ k S himpl
    have hstep : ∀ j : Fin m, ∃ (k_j : ℕ) (S_j : Fin k_j → V → V → ℕ),
        IsTensorWireImpl (tensorProd (tensorProd T₀ (tensorRep Tsum r)) (F j)) S_j ∧
        ∑ s : Fin k_j, (2 : ℝ) ^ wireDot d.distMat (S_j s) =
          ∑ w' : Fin r → Fin m,
            ∑ s : Fin (k (Fin.cons j w')), (2 : ℝ) ^ wireDot d.distMat (S (Fin.cons j w') s) := by
      intro j
      have himpl_j : ∀ w' : Fin r → Fin m,
          IsTensorWireImpl (tensorProd (tensorProd T₀ (F j)) (tensorProdVec r (fun s =>
            F (w' s)))) (S (Fin.cons j w')) := by
        intro w'
        let w : Fin (r + 1) → Fin m := @Fin.cons r (fun _ => Fin m) j w'
        have hloc_img :
            IsLocalImage
              (tensorProd T₀ (tensorProdVec (r + 1) (fun s => F (w s))))
              (tensorProd (tensorProd T₀ (F j)) (tensorProdVec r (fun s => F (w' s)))) := by
          have hcons0 : F (w 0) = F j := rfl
          have hconsS : (fun s : Fin r => F (w s.succ)) = fun s => F (w' s) :=
            funext fun s => by simp [w, Fin.cons_succ]
          change IsLocalImage (tensorProd T₀ (tensorProd (F (w 0))
            (tensorProdVec r (fun s => F (w s.succ))))) _
          rw [hcons0, hconsS]
          exact isLocalImage_tensorProd_assoc_inv T₀ (F j) (tensorProdVec r (fun s => F (w' s)))
        exact isTensorWireImpl_trans (himpl w) hloc_img
      obtain ⟨k_j, S_j, h_ij, hsum_j⟩ :=
        ih (tensorProd T₀ (F j)) (fun w' => k (Fin.cons j w')) (fun w' => S (Fin.cons j w'))
          himpl_j
      have htrans :
          IsLocalImage (tensorProd (tensorProd T₀ (F j)) (tensorRep Tsum r))
            (tensorProd (tensorProd T₀ (tensorRep Tsum r)) (F j)) := by
        refine isLocalImage_trans (isLocalImage_tensorProd_assoc T₀ (F j) (tensorRep Tsum r)) ?_
        refine isLocalImage_trans (isLocalImage_tensorProd_cong (isLocalImage_refl T₀)
          (isLocalImage_tensorProd_comm (F j) (tensorRep Tsum r))) ?_
        exact isLocalImage_tensorProd_assoc_inv T₀ (tensorRep Tsum r) (F j)
      exact ⟨k_j, S_j, isTensorWireImpl_trans h_ij htrans, hsum_j⟩
    choose k_j S_j himpl_j hsum_j using hstep
    let kTot := Fintype.card (Σ j : Fin m, Fin (k_j j))
    let eSig : Fin kTot ≃ Σ j : Fin m, Fin (k_j j) := (Fintype.equivFin _).symm
    let S_tot : Fin kTot → V → V → ℕ := fun r => S_j (eSig r).1 (eSig r).2
    have hsum_raw := isTensorWireImpl_sum_of_sameShape hm loc dim hdim entries hE hSum
      (tensorProd T₀ (tensorRep Tsum r)) k_j S_j himpl_j
    have hback :
        IsLocalImage (tensorProd (tensorProd T₀ (tensorRep Tsum r)) Tsum)
          (tensorProd T₀ (tensorRep Tsum (r + 1))) := by
      refine isLocalImage_trans
        (isLocalImage_tensorProd_assoc T₀ (tensorRep Tsum r) Tsum) ?_
      exact isLocalImage_tensorProd_cong (isLocalImage_refl T₀)
        (isLocalImage_tensorProd_comm (tensorRep Tsum r) Tsum)
    refine ⟨kTot, S_tot, isTensorWireImpl_trans hsum_raw hback, ?_⟩
    rw [Fintype.sum_equiv eSig _
      (fun p : Σ j : Fin m, Fin (k_j j) =>
        (2 : ℝ) ^ wireDot d.distMat (S_j p.1 p.2)) (fun _ => rfl)]
    rw [Fintype.sum_sigma]
    simp_rw [hsum_j]
    rw [← Fintype.sum_prod_type' (fun j w' =>
      ∑ s : Fin (k (Fin.cons j w')), (2 : ℝ) ^ wireDot d.distMat (S (Fin.cons j w') s))]
    let eW : (Fin m × (Fin r → Fin m)) ≃ (Fin (r + 1) → Fin m) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, Fin.tail w)
        left_inv := fun ⟨j, w'⟩ => Prod.ext (by simp) (by funext i; simp)
        right_inv := fun w => Fin.cons_self_tail w }
    exact Fintype.sum_equiv eW _ _ fun ⟨j, w'⟩ => rfl

noncomputable def optTensorCost {V : Type} [Fintype V] [DecidableEq V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (A : Fin M → ℕ) : ℝ :=
  sInf { r : ℝ | ∃ (k : ℕ) (S : Fin k → V → V → ℕ),
    IsTensorWireImpl (bigTensor atoms A) S ∧
    r = Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ wireDot d.distMat (S j)) }

lemma optTensorCost_mem_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (A : Fin M → ℕ) :
    ∀ r ∈ { r : ℝ | ∃ (k : ℕ) (S : Fin k → V → V → ℕ),
      IsTensorWireImpl (bigTensor atoms A) S ∧
      r = Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ wireDot d.distMat (S j)) },
      0 ≤ r := by
  rintro r ⟨k, S, himpl, rfl⟩
  have hk := himpl.1
  have h1le : (1 : ℝ) ≤ ∑ j : Fin k, (2 : ℝ) ^ wireDot d.distMat (S j) := by
    have hj0 : Fin k := ⟨0, hk⟩
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ wireDot d.distMat (S hj0) := by
      have hdot : 0 ≤ wireDot d.distMat (S hj0) :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
          mul_nonneg (d.nonneg u v) (Nat.cast_nonneg _)
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hdot
    exact le_trans hpow
      (Finset.single_le_sum
        (fun (j : Fin k) _ => Real.rpow_nonneg zero_le_two (wireDot d.distMat (S j)))
        (Finset.mem_univ hj0))
  exact Real.logb_nonneg (by norm_num) h1le

lemma optTensorCost_bddBelow {V : Type} [Fintype V] [DecidableEq V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (A : Fin M → ℕ) :
    BddBelow { r : ℝ | ∃ (k : ℕ) (S : Fin k → V → V → ℕ),
      IsTensorWireImpl (bigTensor atoms A) S ∧
      r = Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ wireDot d.distMat (S j)) } :=
  ⟨0, optTensorCost_mem_nonneg d atoms A⟩

lemma optTensorCost_nonempty {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (A : Fin M → ℕ) :
    { r : ℝ | ∃ (k : ℕ) (S : Fin k → V → V → ℕ),
      IsTensorWireImpl (bigTensor atoms A) S ∧
      r = Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ wireDot d.distMat (S j)) }.Nonempty := by
  obtain ⟨W, hW⟩ := exists_wireArray_isLocalImage (bigTensor atoms A)
  refine ⟨Real.logb 2 (∑ _ : Fin 1, (2 : ℝ) ^ wireDot d.distMat W), 1, fun _ => W,
    isTensorWireImpl_of_isLocalImage hW, rfl⟩

lemma optTensorCost_nonneg {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (A : Fin M → ℕ) :
    0 ≤ optTensorCost d atoms A :=
  le_csInf (optTensorCost_nonempty d atoms A) (optTensorCost_mem_nonneg d atoms A)

lemma optTensorCost_le_of_impl {V : Type} [Fintype V] [DecidableEq V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    {A : Fin M → ℕ} {k : ℕ} {S : Fin k → V → V → ℕ}
    (h : IsTensorWireImpl (bigTensor atoms A) S) :
    optTensorCost d atoms A ≤ Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ wireDot d.distMat (S j)) :=
  csInf_le (optTensorCost_bddBelow d atoms A) ⟨k, S, h, rfl⟩

lemma optTensorCost_zero {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V) :
    optTensorCost d atoms 0 = 0 := by
  have h1 : IsLocalImage (scalarOne V) (bigTensor atoms 0) := by
    refine isLocalImage_trans ?_
      (isLocalImage_tensorProdList_scalarOne_filter
        (fun i => tensorRep (atoms i) 0) (fun _ => False) (List.finRange M)
        (fun i _ _ => rfl)).2
    simp only [decide_false, List.filter_false, List.map_nil]
    exact isLocalImage_refl _
  have hW : IsLocalImage (Superlinear.wireArray 0) (bigTensor atoms 0) :=
    isLocalImage_trans isLocalImage_wireArray0_scalarOne h1
  have himpl : IsTensorWireImpl (bigTensor atoms 0) (fun _ : Fin 1 => 0) :=
    isTensorWireImpl_of_isLocalImage hW
  have hle := optTensorCost_le_of_impl d atoms himpl
  have hdot : wireDot d.distMat (0 : V → V → ℕ) = 0 := by simp [wireDot]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hdot,
    Real.rpow_zero, Real.logb_one] at hle
  exact le_antisymm hle (optTensorCost_nonneg d atoms 0)

lemma optTensorCost_mono_local {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    {A B : Fin M → ℕ} (h : IsLocalImage (bigTensor atoms B) (bigTensor atoms A)) :
    optTensorCost d atoms A ≤ optTensorCost d atoms B := by
  refine le_csInf (optTensorCost_nonempty d atoms B) ?_
  rintro r ⟨k, S, himpl, rfl⟩
  exact optTensorCost_le_of_impl d atoms (isTensorWireImpl_trans himpl h)

lemma optTensorCost_mono {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    {A B : Fin M → ℕ} (hAB : ∀ i, A i ≤ B i) :
    optTensorCost d atoms A ≤ optTensorCost d atoms B :=
  optTensorCost_mono_local d atoms (isLocalImage_bigTensor_mono atoms hAB)

lemma optTensorCost_subadd {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (A B : Fin M → ℕ) :
    optTensorCost d atoms (A + B) ≤ optTensorCost d atoms A + optTensorCost d atoms B := by
  have h1 : ∀ a ∈ { r : ℝ | ∃ (k : ℕ) (S : Fin k → V → V → ℕ),
      IsTensorWireImpl (bigTensor atoms A) S ∧
      r = Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ wireDot d.distMat (S j)) },
      optTensorCost d atoms (A + B) - a ≤ optTensorCost d atoms B := by
    rintro _ ⟨k₁, S₁, h₁, rfl⟩
    refine le_csInf (optTensorCost_nonempty d atoms B) ?_
    rintro _ ⟨k₂, S₂, h₂, rfl⟩
    have hp := isTensorWireImpl_tensorProd h₁ h₂
    have hAB := isTensorWireImpl_trans hp (isLocalImage_bigTensor_add atoms A B).1
    have hle := optTensorCost_le_of_impl d atoms hAB
    have hsum_pos1 : 0 < ∑ j₁ : Fin k₁, (2 : ℝ) ^ wireDot d.distMat (S₁ j₁) := by
      have hj0 : Fin k₁ := ⟨0, h₁.1⟩
      exact Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩
    have hsum_pos2 : 0 < ∑ j₂ : Fin k₂, (2 : ℝ) ^ wireDot d.distMat (S₂ j₂) := by
      have hj0 : Fin k₂ := ⟨0, h₂.1⟩
      exact Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩
    have hprod_sum :
        (∑ p : Fin (k₁ * k₂), (2 : ℝ) ^ wireDot d.distMat
          (fun u v => S₁ (finProdFinEquiv.symm p).1 u v + S₂ (finProdFinEquiv.symm p).2 u v)) =
        (∑ j₁ : Fin k₁, (2 : ℝ) ^ wireDot d.distMat (S₁ j₁)) *
        (∑ j₂ : Fin k₂, (2 : ℝ) ^ wireDot d.distMat (S₂ j₂)) := by
      rw [Fintype.sum_equiv finProdFinEquiv.symm _
        (fun pq : Fin k₁ × Fin k₂ =>
          (2 : ℝ) ^ wireDot d.distMat (fun u v => S₁ pq.1 u v + S₂ pq.2 u v))
        (fun _ => rfl)]
      have hterm : ∀ pq : Fin k₁ × Fin k₂,
          (2 : ℝ) ^ wireDot d.distMat (fun u v => S₁ pq.1 u v + S₂ pq.2 u v) =
          (2 : ℝ) ^ wireDot d.distMat (S₁ pq.1) * (2 : ℝ) ^ wireDot d.distMat (S₂ pq.2) := by
        intro pq
        have hdot : wireDot d.distMat (fun u v => S₁ pq.1 u v + S₂ pq.2 u v) =
            wireDot d.distMat (S₁ pq.1) + wireDot d.distMat (S₂ pq.2) := by
          simp only [wireDot, Nat.cast_add, mul_add, Finset.sum_add_distrib]
        rw [hdot, Real.rpow_add (by norm_num)]
      simp_rw [hterm, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    rw [hprod_sum, Real.logb_mul (ne_of_gt hsum_pos1) (ne_of_gt hsum_pos2)] at hle
    linarith
  have h2 : ∀ a ∈ { r : ℝ | ∃ (k : ℕ) (S : Fin k → V → V → ℕ),
      IsTensorWireImpl (bigTensor atoms A) S ∧
      r = Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ wireDot d.distMat (S j)) },
      optTensorCost d atoms (A + B) - optTensorCost d atoms B ≤ a := by
    intro a ha; linarith [h1 a ha]
  have h3 : optTensorCost d atoms (A + B) - optTensorCost d atoms B ≤ optTensorCost d atoms A :=
    le_csInf (optTensorCost_nonempty d atoms A) h2
  linarith [h3]

lemma optTensorCost_wire_le {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (i₀ : Fin M) (u v : V) (hi₀ : atoms i₀ = wireTensor u v 1) :
    optTensorCost d atoms (Pi.single i₀ 1) ≤ d.distMat u v := by
  let W : V → V → ℕ := fun x y => if x = u ∧ y = v then 1 else 0
  have h1 : IsLocalImage (Superlinear.wireArray W) (wireTensor u v 1) :=
    isLocalImage_wireArray_wireTensor u v 1
  have h2 : IsLocalImage (wireTensor u v 1) (bigTensor atoms (Pi.single i₀ 1)) :=
    hi₀ ▸ (isLocalImage_bigTensor_single atoms i₀).2
  have himpl : IsTensorWireImpl (bigTensor atoms (Pi.single i₀ 1)) (fun _ : Fin 1 => W) :=
    isTensorWireImpl_of_isLocalImage (isLocalImage_trans h1 h2)
  have hle := optTensorCost_le_of_impl d atoms himpl
  have hdot : wireDot d.distMat W = d.distMat u v := by
    dsimp only [wireDot, W]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ v) h
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hx]
    · intro h; exact absurd (Finset.mem_univ u) h
  simpa [hdot] using hle

lemma optTensorCost_linear_bound {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (A : Fin M → ℕ) :
    optTensorCost d atoms A ≤
      ∑ i : Fin M, (A i : ℝ) * optTensorCost d atoms (Pi.single i 1) := by
  have hsub : ∀ l : List (Fin M), ∀ B : Fin M → ℕ,
      (∀ i, i ∉ l → B i = 0) →
      optTensorCost d atoms B ≤
        (l.map fun i => (B i : ℝ) * optTensorCost d atoms (Pi.single i 1)).sum := by
    intro l
    induction l with
    | nil =>
      intro B hB
      have hB0 : B = 0 := funext fun i => hB i (by simp)
      rw [hB0, optTensorCost_zero]
      simp
    | cons a l ih =>
      intro B hB
      by_cases ha : a ∈ l
      · have hB' : ∀ i, i ∉ l → B i = 0 := fun i hi =>
          hB i fun hmem => hi ((List.mem_cons.mp hmem).resolve_left fun h => hi (h ▸ ha))
        have hle := ih B hB'
        have hnn : 0 ≤ (B a : ℝ) * optTensorCost d atoms (Pi.single a 1) :=
          mul_nonneg (Nat.cast_nonneg _) (optTensorCost_nonneg d atoms _)
        simp only [List.map_cons, List.sum_cons]
        linarith
      · let B' : Fin M → ℕ := fun i => if i = a then 0 else B i
        have hsplit : B = B a • Pi.single a 1 + B' := by
          ext i
          by_cases hi : i = a
          · subst hi; simp [B']
          · simp [B', hi]
        have hB' : ∀ i, i ∉ l → B' i = 0 := by
          intro i hi
          by_cases hia : i = a
          · simp [B', hia]
          · simp only [B', if_neg hia]
            exact hB i (fun hmem => (List.mem_cons.mp hmem).elim hia hi)
        have hpow : ∀ n : ℕ, optTensorCost d atoms (n • Pi.single a 1) ≤
            (n : ℝ) * optTensorCost d atoms (Pi.single a 1) := by
          intro n
          induction n with
          | zero => simp [optTensorCost_zero]
          | succ n ihn =>
            have hs : (n + 1) • (Pi.single a 1 : Fin M → ℕ) =
                n • Pi.single a 1 + Pi.single a 1 := by
              rw [add_smul, one_smul]
            rw [hs]
            have ha1 := le_trans (optTensorCost_subadd d atoms (n • Pi.single a 1) (Pi.single a 1))
              (add_le_add ihn le_rfl)
            push_cast
            linarith
        have hstep : optTensorCost d atoms B ≤
            (B a : ℝ) * optTensorCost d atoms (Pi.single a 1) + optTensorCost d atoms B' := by
          calc optTensorCost d atoms B
              = optTensorCost d atoms (B a • Pi.single a 1 + B') := congrArg _ hsplit
            _ ≤ optTensorCost d atoms (B a • Pi.single a 1) + optTensorCost d atoms B' :=
                optTensorCost_subadd d atoms _ _
            _ ≤ (B a : ℝ) * optTensorCost d atoms (Pi.single a 1) + optTensorCost d atoms B' :=
                add_le_add (hpow (B a)) le_rfl
        have hih := ih B' hB'
        have hmap : (l.map fun i => (B' i : ℝ) * optTensorCost d atoms (Pi.single i 1)).sum =
            (l.map fun i => (B i : ℝ) * optTensorCost d atoms (Pi.single i 1)).sum := by
          congr 1
          refine List.map_congr_left fun i hi => ?_
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          simp [B', hia]
        rw [hmap] at hih
        simp only [List.map_cons, List.sum_cons]
        linarith [hstep, hih]
  have hfin := hsub (List.finRange M) A (fun i hi => absurd (List.mem_finRange i) hi)
  have hsum : ((List.finRange M).map fun i =>
      (A i : ℝ) * optTensorCost d atoms (Pi.single i 1)).sum =
      ∑ i : Fin M, (A i : ℝ) * optTensorCost d atoms (Pi.single i 1) := by
    rw [← Fin.sum_univ_def]
  rwa [hsum] at hfin

def posPartVec {M : ℕ} (x : Fin M → ℝ) : Fin M → ℝ := fun i => max (x i) 0

noncomputable def feketeTensorCost {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (x : Fin M → ℝ) : ℝ :=
  ⨅ m : ℕ+, optTensorCost d atoms (fun i => Nat.ceil ((m : ℝ) * posPartVec x i)) / (m : ℝ)

lemma feketeTensorCost_tendsto {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (x : Fin M → ℝ) :
    Filter.Tendsto
      (fun m : ℕ => optTensorCost d atoms (fun i => Nat.ceil ((m : ℝ) * posPartVec x i)) / (m : ℝ))
      Filter.atTop (nhds (feketeTensorCost d atoms x)) := by
  apply fekete_tendsto
  · intro n; exact optTensorCost_nonneg d atoms _
  · intro a b
    have hle : ∀ i : Fin M,
        Nat.ceil (((a + b : ℕ) : ℝ) * posPartVec x i) ≤
          Nat.ceil ((a : ℝ) * posPartVec x i) + Nat.ceil ((b : ℝ) * posPartVec x i) := by
      intro i
      have hx : 0 ≤ posPartVec x i := le_max_right _ _
      rw [Nat.ceil_le]
      push_cast
      have ha : (a : ℝ) * posPartVec x i ≤ (Nat.ceil ((a : ℝ) * posPartVec x i) : ℝ) :=
        Nat.le_ceil _
      have hb : (b : ℝ) * posPartVec x i ≤ (Nat.ceil ((b : ℝ) * posPartVec x i) : ℝ) :=
        Nat.le_ceil _
      linarith
    exact le_trans (optTensorCost_mono d atoms hle) (optTensorCost_subadd d atoms _ _)

lemma feketeTensorCost_nonneg {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (x : Fin M → ℝ) :
    0 ≤ feketeTensorCost d atoms x := by
  apply le_ciInf
  intro m
  exact div_nonneg (optTensorCost_nonneg d atoms _) (Nat.cast_nonneg _)

lemma feketeTensorCost_le_div {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (x : Fin M → ℝ) (m : ℕ+) :
    feketeTensorCost d atoms x ≤
      optTensorCost d atoms (fun i => Nat.ceil ((m : ℝ) * posPartVec x i)) / (m : ℝ) :=
  ciInf_le
    ⟨0, fun _ ⟨_, hk⟩ => hk ▸ div_nonneg (optTensorCost_nonneg d atoms _) (Nat.cast_nonneg _)⟩ m

lemma feketeTensorCost_le_nat {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (A : Fin M → ℕ) :
    feketeTensorCost d atoms (fun i => (A i : ℝ)) ≤ optTensorCost d atoms A := by
  have h1 := feketeTensorCost_le_div d atoms (fun i => (A i : ℝ)) 1
  have hpos : (fun i : Fin M =>
      Nat.ceil (((1 : ℕ+) : ℝ) * posPartVec (fun j => (A j : ℝ)) i)) = A := by
    ext i
    have h1r : ((1 : ℕ+) : ℝ) = 1 := by norm_num
    have hnn : (0 : ℝ) ≤ (A i : ℝ) := Nat.cast_nonneg _
    dsimp only [posPartVec]
    rw [h1r, one_mul, max_eq_left hnn, Nat.ceil_natCast]
  rw [hpos, show ((1 : ℕ+) : ℝ) = 1 by norm_num, div_one] at h1
  exact h1

lemma feketeTensorCost_zero {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V) :
    feketeTensorCost d atoms 0 = 0 := by
  have hnat := feketeTensorCost_le_nat d atoms (0 : Fin M → ℕ)
  rw [optTensorCost_zero] at hnat
  have hz : (fun i : Fin M => (((0 : Fin M → ℕ) i) : ℝ)) = 0 := by ext i; simp
  rw [hz] at hnat
  exact le_antisymm hnat (feketeTensorCost_nonneg d atoms 0)

lemma feketeTensorCost_posPart {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (x : Fin M → ℝ) :
    feketeTensorCost d atoms x = feketeTensorCost d atoms (posPartVec x) := by
  unfold feketeTensorCost
  have hpp : posPartVec (posPartVec x) = posPartVec x := by
    ext i; exact max_eq_left (le_max_right (x i) 0)
  simp_rw [hpp]

lemma feketeTensorCost_subadd {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (x y : Fin M → ℝ) :
    feketeTensorCost d atoms (x + y) ≤ feketeTensorCost d atoms x + feketeTensorCost d atoms y := by
  have hadd : Filter.Tendsto (fun m : ℕ =>
      optTensorCost d atoms (fun i => Nat.ceil ((m : ℝ) * posPartVec x i)) / (m : ℝ) +
      optTensorCost d atoms (fun i => Nat.ceil ((m : ℝ) * posPartVec y i)) / (m : ℝ))
      Filter.atTop (nhds (feketeTensorCost d atoms x + feketeTensorCost d atoms y)) :=
    (feketeTensorCost_tendsto d atoms x).add (feketeTensorCost_tendsto d atoms y)
  apply le_of_tendsto_of_tendsto (feketeTensorCost_tendsto d atoms (x + y)) hadd
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hle : ∀ i : Fin M,
      Nat.ceil ((m : ℝ) * posPartVec (x + y) i) ≤
        Nat.ceil ((m : ℝ) * posPartVec x i) + Nat.ceil ((m : ℝ) * posPartVec y i) := by
    intro i
    rw [Nat.ceil_le]
    push_cast
    have hxy : posPartVec (x + y) i ≤ posPartVec x i + posPartVec y i := by
      dsimp only [posPartVec, Pi.add_apply]
      exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have hm1 := mul_le_mul_of_nonneg_left hxy (le_of_lt hm_pos)
    have hx := Nat.le_ceil ((m : ℝ) * posPartVec x i)
    have hy := Nat.le_ceil ((m : ℝ) * posPartVec y i)
    linarith
  have hcost := le_trans (optTensorCost_mono d atoms hle) (optTensorCost_subadd d atoms _ _)
  rw [← add_div]
  exact div_le_div_of_nonneg_right hcost (le_of_lt hm_pos)

lemma feketeTensorCost_linear_bound {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (x : Fin M → ℝ) :
    feketeTensorCost d atoms x ≤
      ∑ i : Fin M, posPartVec x i * optTensorCost d atoms (Pi.single i 1) := by
  let c : Fin M → ℝ := fun i => optTensorCost d atoms (Pi.single i 1)
  have hc : ∀ i, 0 ≤ c i := fun i => optTensorCost_nonneg d atoms _
  let U : ℝ := ∑ i : Fin M, c i
  have ht : Filter.Tendsto (fun m : ℕ => ∑ i : Fin M, posPartVec x i * c i + U / (m : ℝ))
      Filter.atTop (nhds (∑ i : Fin M, posPartVec x i * c i)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply le_of_tendsto_of_tendsto (feketeTensorCost_tendsto d atoms x) ht
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hopt := optTensorCost_linear_bound d atoms (fun i => Nat.ceil ((m : ℝ) * posPartVec x i))
  have hceil : ∑ i : Fin M, ((Nat.ceil ((m : ℝ) * posPartVec x i) : ℕ) : ℝ) * c i ≤
      (m : ℝ) * (∑ i : Fin M, posPartVec x i * c i) + U := by
    have hsum : (m : ℝ) * (∑ i : Fin M, posPartVec x i * c i) + U =
        ∑ i : Fin M, ((m : ℝ) * posPartVec x i + 1) * c i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (hc i)
    have hlt : ((Nat.ceil ((m : ℝ) * posPartVec x i) : ℕ) : ℝ) < (m : ℝ) * posPartVec x i + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hm_pos) (le_max_right _ _))
    exact le_of_lt hlt
  rw [div_le_iff₀ hm_pos]
  calc optTensorCost d atoms (fun i => Nat.ceil ((m : ℝ) * posPartVec x i)) ≤ _ := hopt
    _ ≤ (m : ℝ) * (∑ i : Fin M, posPartVec x i * c i) + U := hceil
    _ = (∑ i : Fin M, posPartVec x i * c i + U / (m : ℝ)) * (m : ℝ) := by
        field_simp [ne_of_gt hm_pos]

lemma feketeTensorCost_lipschitz {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Fin M → ℝ,
      |feketeTensorCost d atoms x - feketeTensorCost d atoms y| ≤ C * ∑ i : Fin M, |x i - y i| := by
  let C : ℝ := ∑ i : Fin M, optTensorCost d atoms (Pi.single i 1)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => optTensorCost_nonneg d atoms _
  refine ⟨C, hC, fun x y => ?_⟩
  have hdiff : ∀ a b : Fin M → ℝ,
      feketeTensorCost d atoms a - feketeTensorCost d atoms b ≤ C * ∑ i : Fin M, |a i - b i| := by
    intro a b
    have hsub := feketeTensorCost_subadd d atoms b (a - b)
    have hba : b + (a - b) = a := add_sub_cancel b a
    rw [hba] at hsub
    have hlin := feketeTensorCost_linear_bound d atoms (a - b)
    have hbd : ∑ i : Fin M, posPartVec (a - b) i * optTensorCost d atoms (Pi.single i 1) ≤
        C * ∑ i : Fin M, |a i - b i| := by
      have hc_le : ∀ i : Fin M, posPartVec (a - b) i ≤ ∑ j : Fin M, |a j - b j| := by
        intro i
        have hpp : posPartVec (a - b) i ≤ |a i - b i| := by
          dsimp only [posPartVec, Pi.sub_apply]
          exact max_le (le_abs_self _) (abs_nonneg _)
        exact le_trans hpp
          (Finset.single_le_sum (fun j _ => abs_nonneg (a j - b j)) (Finset.mem_univ i))
      calc ∑ i : Fin M, posPartVec (a - b) i * optTensorCost d atoms (Pi.single i 1)
          ≤ ∑ i : Fin M, (∑ j : Fin M, |a j - b j|) *
              optTensorCost d atoms (Pi.single i 1) := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_right (hc_le i) (optTensorCost_nonneg d atoms _)
        _ = C * ∑ j : Fin M, |a j - b j| := by
            rw [← Finset.mul_sum, mul_comm]
    linarith
  exact abs_le.mpr ⟨neg_le.mpr (by simpa [abs_sub_comm] using hdiff y x), hdiff x y⟩

lemma feketeTensorCost_smul_nat {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (n : ℕ) (x : Fin M → ℝ) :
    feketeTensorCost d atoms ((n : ℝ) • x) = (n : ℝ) * feketeTensorCost d atoms x := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_smul, zero_mul, feketeTensorCost_zero]
  | succ n ih =>
    have hup : feketeTensorCost d atoms (((n + 1 : ℕ) : ℝ) • x) ≤
        ((n + 1 : ℕ) : ℝ) * feketeTensorCost d atoms x := by
      rw [Nat.cast_succ, add_smul, one_smul, add_mul, one_mul, ← ih]
      exact feketeTensorCost_subadd d atoms ((n : ℝ) • x) x
    by_cases hn : n = 0
    · subst hn; simp
    have hnpos : 0 < n + 1 := Nat.succ_pos n
    have hdown : ((n + 1 : ℕ) : ℝ) * feketeTensorCost d atoms x ≤
        feketeTensorCost d atoms (((n + 1 : ℕ) : ℝ) • x) := by
      have hsub : Filter.Tendsto (fun m : ℕ =>
          ((n + 1 : ℕ) : ℝ) *
            (optTensorCost d atoms (fun i =>
              Nat.ceil ((((m * (n + 1) : ℕ) : ℝ)) * posPartVec x i)) /
              ((m * (n + 1) : ℕ) : ℝ)))
          Filter.atTop (nhds (((n + 1 : ℕ) : ℝ) * feketeTensorCost d atoms x)) := by
        have hsub0 : Filter.Tendsto (fun m : ℕ =>
            optTensorCost d atoms (fun i =>
              Nat.ceil ((((m * (n + 1) : ℕ) : ℝ)) * posPartVec x i)) /
              ((m * (n + 1) : ℕ) : ℝ))
            Filter.atTop (nhds (feketeTensorCost d atoms x)) :=
          (feketeTensorCost_tendsto d atoms x).comp (Filter.tendsto_atTop_atTop.mpr fun N =>
            ⟨N, fun m hm => le_trans hm (Nat.le_mul_of_pos_right m hnpos)⟩)
        exact hsub0.const_mul _
      have hrhs : Filter.Tendsto (fun m : ℕ =>
          optTensorCost d atoms (fun i =>
            Nat.ceil ((m : ℝ) * posPartVec (((n + 1 : ℕ) : ℝ) • x) i)) / (m : ℝ))
          Filter.atTop (nhds (feketeTensorCost d atoms (((n + 1 : ℕ) : ℝ) • x))) :=
        feketeTensorCost_tendsto d atoms _
      apply le_of_tendsto_of_tendsto hsub hrhs
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hceil_eq : ∀ i : Fin M,
          Nat.ceil ((((m * (n + 1) : ℕ) : ℝ)) * posPartVec x i) =
            Nat.ceil ((m : ℝ) * posPartVec (((n + 1 : ℕ) : ℝ) • x) i) := by
        intro i
        congr 1
        dsimp only [posPartVec, Pi.smul_apply, smul_eq_mul]
        rw [Nat.cast_mul, mul_assoc,
          mul_max_of_nonneg (x i) 0 (Nat.cast_nonneg (n + 1)), mul_zero]
      simp_rw [hceil_eq]
      have hdiv : ((n + 1 : ℕ) : ℝ) *
          (optTensorCost d atoms (fun i =>
            Nat.ceil ((m : ℝ) * posPartVec (((n + 1 : ℕ) : ℝ) • x) i)) /
            ((m * (n + 1) : ℕ) : ℝ)) =
          optTensorCost d atoms (fun i =>
            Nat.ceil ((m : ℝ) * posPartVec (((n + 1 : ℕ) : ℝ) • x) i)) / (m : ℝ) := by
        rw [Nat.cast_mul]
        field_simp [ne_of_gt hm_pos, (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnpos))]
      exact le_of_eq hdiv
    exact le_antisymm hup hdown

lemma feketeTensorCost_smul {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    {t : ℝ} (ht : 0 ≤ t) (x : Fin M → ℝ) :
    feketeTensorCost d atoms (t • x) = t * feketeTensorCost d atoms x := by
  classical
  have hrat : ∀ (a : ℕ) (b : ℕ+),
      feketeTensorCost d atoms (((a : ℝ) / (b : ℝ)) • x) =
        ((a : ℝ) / (b : ℝ)) * feketeTensorCost d atoms x := by
    intro a b
    have hb : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr b.pos
    have h1 := feketeTensorCost_smul_nat d atoms b (((a : ℝ) / (b : ℝ)) • x)
    have hsmul : ((b : ℕ) : ℝ) • (((a : ℝ) / (b : ℝ)) • x) = ((a : ℝ)) • x := by
      rw [smul_smul, mul_div_cancel₀ _ (ne_of_gt hb)]
    rw [hsmul, feketeTensorCost_smul_nat] at h1
    have heq : (a : ℝ) * feketeTensorCost d atoms x =
        (b : ℝ) * (((a : ℝ) / (b : ℝ)) * feketeTensorCost d atoms x) := by
      field_simp [ne_of_gt hb]
    nlinarith
  obtain ⟨C, _, hLip⟩ := feketeTensorCost_lipschitz d atoms
  let seq : ℕ → ℝ := fun n => ((Nat.floor (((n + 1 : ℕ) : ℝ) * t) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hseq_t : Filter.Tendsto seq Filter.atTop (nhds t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hfl1 := Nat.floor_le (mul_nonneg (le_of_lt hn1) ht)
    have hfl2 := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * t)
    have hdiff : |seq n - t| < 1 / ((n + 1 : ℕ) : ℝ) := by
      dsimp only [seq]
      rw [abs_lt]
      constructor
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn1, add_mul, neg_mul,
          div_mul_cancel₀ _ (ne_of_gt hn1)]
        linarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn1, add_mul,
          div_mul_cancel₀ _ (ne_of_gt hn1)]
        linarith
    have hN1 : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast; linarith
    have h1n : 1 / ((n + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hn1]
      have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith [mul_lt_mul_of_pos_right hN1 hε]
    rw [Real.dist_eq]
    exact lt_trans hdiff h1n
  have hLHS : Filter.Tendsto (fun n : ℕ => feketeTensorCost d atoms (seq n • x))
      Filter.atTop (nhds (feketeTensorCost d atoms (t • x))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Sx := ∑ i : Fin M, |x i|
    have hSx : 0 ≤ Sx := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hpos : 0 < (C * Sx + 1) := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq_t (ε / (C * Sx + 1)) (div_pos hε hpos)
    refine ⟨N, fun n hn => ?_⟩
    have hlip := hLip (seq n • x) (t • x)
    have hsum : ∑ i : Fin M, |(seq n • x) i - (t • x) i| = |seq n - t| * Sx := by
      have hterm : ∀ i : Fin M, |(seq n • x) i - (t • x) i| = |seq n - t| * |x i| := fun i => by
        change |seq n * x i - t * x i| = _
        rw [← sub_mul, abs_mul]
      simp_rw [hterm, ← Finset.mul_sum]
      rfl
    have hdn := hN n hn
    rw [Real.dist_eq] at hdn ⊢
    rw [lt_div_iff₀ hpos] at hdn
    calc |feketeTensorCost d atoms (seq n • x) - feketeTensorCost d atoms (t • x)|
        ≤ C * (|seq n - t| * Sx) := by rw [← hsum]; exact hlip
      _ = |seq n - t| * (C * Sx) := by ring
      _ ≤ |seq n - t| * (C * Sx + 1) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < ε := hdn
  have hLHS_eq : (fun n : ℕ => feketeTensorCost d atoms (seq n • x)) =
      (fun n : ℕ => seq n * feketeTensorCost d atoms x) := by
    ext n
    exact hrat (Nat.floor (((n + 1 : ℕ) : ℝ) * t)) ⟨n + 1, Nat.succ_pos n⟩
  have hRHS : Filter.Tendsto (fun n : ℕ => seq n * feketeTensorCost d atoms x)
      Filter.atTop (nhds (t * feketeTensorCost d atoms x)) :=
    hseq_t.mul_const _
  rw [hLHS_eq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

def dualTensorQ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V) :
    Set (Fin M → ℝ) :=
  { p : Fin M → ℝ | ∀ z : Fin M → ℝ, (∑ i : Fin M, p i * z i) ≤ feketeTensorCost d atoms z }

lemma dualTensorQ_nonneg {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    {p : Fin M → ℝ} (hp : p ∈ dualTensorQ d atoms) (i : Fin M) :
    0 ≤ p i := by
  have h := hp (-Pi.single (M := fun _ => ℝ) i 1)
  have hsum : (∑ j : Fin M, p j * (-Pi.single (M := fun _ => ℝ) i 1) j) = -p i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpp : posPartVec (-Pi.single (M := fun _ => ℝ) i 1) = 0 := by
    ext j
    by_cases hj : j = i <;> simp [posPartVec, hj]
  have h0 : feketeTensorCost d atoms (-Pi.single (M := fun _ => ℝ) i 1) = 0 := by
    rw [feketeTensorCost_posPart, hpp, feketeTensorCost_zero]
  linarith

lemma dualTensorQ_le_cost {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    {p : Fin M → ℝ} (hp : p ∈ dualTensorQ d atoms) (i : Fin M) :
    p i ≤ optTensorCost d atoms (Pi.single i 1) := by
  have h := hp (Pi.single (M := fun _ => ℝ) i 1)
  have hsum : (∑ j : Fin M, p j * Pi.single (M := fun _ => ℝ) i 1 j) = p i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle := feketeTensorCost_le_nat d atoms (Pi.single i 1)
  have hcoe : (fun j : Fin M => (((Pi.single (M := fun _ => ℕ) i 1 j) : ℕ) : ℝ)) =
      Pi.single (M := fun _ => ℝ) i 1 := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [hcoe] at hle
  linarith

lemma isClosed_dualTensorQ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V) :
    IsClosed (dualTensorQ d atoms) := by
  have heq : dualTensorQ d atoms =
      ⋂ z : Fin M → ℝ,
        { p : Fin M → ℝ | (∑ i : Fin M, p i * z i) ≤ feketeTensorCost d atoms z } := by
    ext p; simp [dualTensorQ]
  rw [heq]
  refine isClosed_iInter fun z => ?_
  have hcont : Continuous (fun p : Fin M → ℝ => ∑ i : Fin M, p i * z i) :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const
  exact isClosed_Iic.preimage hcont

lemma isCompact_dualTensorQ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V) :
    IsCompact (dualTensorQ d atoms) := by
  let box : Set (Fin M → ℝ) :=
    Set.pi Set.univ fun i => Set.Icc (0 : ℝ) (optTensorCost d atoms (Pi.single i 1))
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : dualTensorQ d atoms ⊆ box := fun p hp i _ =>
    ⟨dualTensorQ_nonneg d atoms hp i, dualTensorQ_le_cost d atoms hp i⟩
  exact hbox.of_isClosed_subset (isClosed_dualTensorQ d atoms) hsub

lemma dualTensor_linear_support {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (x : Fin M → ℝ) :
    ∃ p ∈ dualTensorQ d atoms, (∑ i : Fin M, p i * x i) = feketeTensorCost d atoms x := by
  let E := Fin M → ℝ
  have hx_init : ∃ (W₀ : Submodule ℝ E) (f₀ : W₀ →ₗ[ℝ] ℝ),
      x ∈ W₀ ∧ (∀ h : x ∈ W₀, f₀ ⟨x, h⟩ = feketeTensorCost d atoms x) ∧
      (∀ y : W₀, f₀ y ≤ feketeTensorCost d atoms y.1) := by
    by_cases hx : x = 0
    · refine ⟨⊥, 0, hx ▸ Submodule.zero_mem _, fun _ => ?_, fun y => ?_⟩
      · simp [hx, feketeTensorCost_zero]
      · exact feketeTensorCost_nonneg d atoms y.1
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin M, x i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      let W₀ : Submodule ℝ E := Submodule.span ℝ {x}
      let f₀ : W₀ →ₗ[ℝ] ℝ :=
        { toFun := fun y => (y.1 i₀ / x i₀) * feketeTensorCost d atoms x
          map_add' := fun y₁ y₂ => by
            rw [Submodule.coe_add, Pi.add_apply, add_div, add_mul]
          map_smul' := fun c y => by
            rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
            simp only [RingHom.id_apply]
            ring }
      refine ⟨W₀, f₀, Submodule.subset_span (Set.mem_singleton x), fun _ => ?_, fun y => ?_⟩
      · change (x i₀ / x i₀) * feketeTensorCost d atoms x = feketeTensorCost d atoms x
        rw [div_self hi₀, one_mul]
      · rcases Submodule.mem_span_singleton.mp y.2 with ⟨c, hc⟩
        have hyc : y.1 i₀ / x i₀ = c := by
          have h1 : y.1 i₀ = c * x i₀ := congrFun hc.symm i₀
          rw [h1, mul_div_cancel_right₀ c hi₀]
        have hf : f₀ y = c * feketeTensorCost d atoms x := by
          change (y.1 i₀ / x i₀) * feketeTensorCost d atoms x = _
          rw [hyc]
        rw [hf, ← hc]
        rcases le_total 0 c with hc0 | hc0
        · rw [feketeTensorCost_smul d atoms hc0 x]
        · have hleft : c * feketeTensorCost d atoms x ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hc0 (feketeTensorCost_nonneg d atoms x)
          exact le_trans hleft (feketeTensorCost_nonneg d atoms _)
  rcases hx_init with ⟨W₀, f₀, hxW₀, hfx₀, hdom₀⟩
  have hext : ∀ s : Finset (Fin M),
      ∃ (W : Submodule ℝ E) (f : W →ₗ[ℝ] ℝ),
        (∃ h : x ∈ W, f ⟨x, h⟩ = feketeTensorCost d atoms x) ∧
        (∀ i ∈ s, Pi.single i (1 : ℝ) ∈ W) ∧
        (∀ y : W, f y ≤ feketeTensorCost d atoms y.1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨W₀, f₀, ⟨hxW₀, hfx₀ hxW₀⟩, fun _ h => absurd h (by simp), hdom₀⟩
    | @insert a s ha ih =>
      rcases ih with ⟨W, f, ⟨hxW, hfx⟩, hmem, hdom⟩
      let w : E := Pi.single a (1 : ℝ)
      by_cases hw : w ∈ W
      · refine ⟨W, f, ⟨hxW, hfx⟩, fun i hi => ?_, hdom⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hw
        · exact hmem i his
      · obtain ⟨_, c, hc⟩ := Geometry.sublinear_extension_step
          (feketeTensorCost d atoms) (feketeTensorCost_subadd d atoms)
          (fun t z ht => feketeTensorCost_smul d atoms ht z) W f hdom w
        let W' : Submodule ℝ E := W ⊔ Submodule.span ℝ {w}
        have hdecomp : ∀ z ∈ W', ∃! yt : W × ℝ, yt.1.1 + yt.2 • w = z := by
          intro z hz
          rcases Submodule.mem_sup.mp hz with ⟨y, hy, v, hv, hyvz⟩
          rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
          refine ⟨(⟨y, hy⟩, t), hyvz, ?_⟩
          rintro ⟨y', t'⟩ hyt'
          have hsub : (t' - t) • w = y - y'.1 := by
            rw [sub_smul]
            calc t' • w - t • w = (y'.1 + t' • w) - y'.1 - t • w := by abel
              _ = (y + t • w) - y'.1 - t • w := by rw [hyt'.trans hyvz.symm]
              _ = y - y'.1 := by abel
          have ht_eq : t' = t := by
            by_contra hne
            have hne0 : t' - t ≠ 0 := sub_ne_zero.mpr hne
            have hw_mem : w ∈ W := by
              have hw_eq : w = (t' - t)⁻¹ • (y - y'.1) := by
                rw [← hsub, smul_smul, inv_mul_cancel₀ hne0, one_smul]
              rw [hw_eq]
              exact Submodule.smul_mem W _ (Submodule.sub_mem W hy y'.2)
            exact hw hw_mem
          subst ht_eq
          have hy_eq : y' = ⟨y, hy⟩ := by
            apply Subtype.ext
            exact add_right_cancel (hyt'.trans hyvz.symm)
          exact Prod.ext hy_eq rfl
        let pick : W' → W × ℝ := fun z => (hdecomp z.1 z.2).choose
        have hpick_eq : ∀ z : W', (pick z).1.1 + (pick z).2 • w = z.1 :=
          fun z => (hdecomp z.1 z.2).choose_spec.1
        have hpick_uniq : ∀ (z : W') (y : W) (t : ℝ),
            y.1 + t • w = z.1 → pick z = (y, t) :=
          fun z y t h => ((hdecomp z.1 z.2).choose_spec.2 (y, t) h).symm
        let f' : W' →ₗ[ℝ] ℝ :=
          { toFun := fun z => f (pick z).1 + (pick z).2 * c
            map_add' := fun z₁ z₂ => by
              have hsum : ((pick z₁).1 + (pick z₂).1).1 +
                  ((pick z₁).2 + (pick z₂).2) • w = (z₁ + z₂).1 := by
                rw [Submodule.coe_add, Submodule.coe_add, add_smul]
                calc (pick z₁).1.1 + (pick z₂).1.1 +
                      ((pick z₁).2 • w + (pick z₂).2 • w)
                    = ((pick z₁).1.1 + (pick z₁).2 • w) +
                        ((pick z₂).1.1 + (pick z₂).2 • w) := by abel
                  _ = z₁.1 + z₂.1 := by rw [hpick_eq z₁, hpick_eq z₂]
              have hp := hpick_uniq (z₁ + z₂) ((pick z₁).1 + (pick z₂).1)
                ((pick z₁).2 + (pick z₂).2) hsum
              rw [hp, map_add]
              ring
            map_smul' := fun r z => by
              have hsm : (r • (pick z).1).1 + (r * (pick z).2) • w = (r • z).1 := by
                rw [Submodule.coe_smul, mul_smul, ← smul_add, hpick_eq z]
                rfl
              have hp := hpick_uniq (r • z) (r • (pick z).1) (r * (pick z).2) hsm
              rw [hp, map_smul, smul_eq_mul]
              simp only [RingHom.id_apply]
              ring }
        have hW_le : W ≤ W' := le_sup_left
        have hxW' : x ∈ W' := hW_le hxW
        refine ⟨W', f', ⟨hxW', ?_⟩, fun i hi => ?_, fun z => ?_⟩
        · have hp := hpick_uniq ⟨x, hxW'⟩ ⟨x, hxW⟩ 0 (by simp)
          change f (pick ⟨x, hxW'⟩).1 + (pick ⟨x, hxW'⟩).2 * c = feketeTensorCost d atoms x
          rw [hp]
          simpa using hfx
        · rcases Finset.mem_insert.mp hi with rfl | his
          · exact le_sup_right (a := W) (b := Submodule.span ℝ {w})
              (Submodule.subset_span (Set.mem_singleton w))
          · exact hW_le (hmem i his)
        · change f (pick z).1 + (pick z).2 * c ≤ feketeTensorCost d atoms z.1
          rw [← hpick_eq z]
          exact hc (pick z).1 (pick z).2
  obtain ⟨W, f, ⟨hxW, hfx⟩, hmem, hdom⟩ := hext Finset.univ
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z = ∑ i : Fin M, z i • Pi.single i (1 : ℝ) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      · intro i _ hne
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Ne.symm hne), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hz]
    exact W.sum_mem fun i _ => W.smul_mem _ (hmem i (Finset.mem_univ i))
  have hsingle_mem : ∀ i : Fin M, Pi.single i (1 : ℝ) ∈ W :=
    fun i => hmem i (Finset.mem_univ i)
  let p : Fin M → ℝ := fun i => f ⟨Pi.single i (1 : ℝ), hsingle_mem i⟩
  have hfeq : ∀ z : E, ∀ hz : z ∈ W, f ⟨z, hz⟩ = ∑ i : Fin M, p i * z i := by
    intro z hz
    have hz_sum : (⟨z, hz⟩ : W) = ∑ i : Fin M, z i • ⟨Pi.single i (1 : ℝ), hsingle_mem i⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      ext j
      have hcoe : ∀ (i : Fin M),
          ((z i • ⟨Pi.single i (1 : ℝ), hsingle_mem i⟩ : W) : E) j =
            z i * Pi.single (M := fun _ => ℝ) i 1 j := fun i => by
        rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_apply]
      simp_rw [hcoe]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hz_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨p, fun z => ?_, ?_⟩
  · have hzW : z ∈ W := hW_top ▸ Submodule.mem_top
    rw [← hfeq z hzW]
    exact hdom ⟨z, hzW⟩
  · rw [← hfeq x hxW]
    exact hfx

lemma dualTensorQ_nonempty {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V) :
    (dualTensorQ d atoms).Nonempty :=
  let ⟨p, hp, _⟩ := dualTensor_linear_support d atoms 0
  ⟨p, hp⟩

lemma isLocalImage_bigTensor_smul_single {Y : Type*} {M : ℕ}
    (atoms : Fin M → PlacedTensor Y) (i₀ : Fin M) :
    ∀ r : ℕ,
      IsLocalImage (bigTensor atoms (r • Pi.single i₀ 1)) (tensorRep (atoms i₀) r) ∧
      IsLocalImage (tensorRep (atoms i₀) r) (bigTensor atoms (r • Pi.single i₀ 1))
  | 0 => by
    have h1 : IsLocalImage (bigTensor atoms 0) (scalarOne Y) := by
      refine isLocalImage_trans
        (isLocalImage_tensorProdList_scalarOne_filter
          (fun i => tensorRep (atoms i) 0) (fun _ => False) (List.finRange M)
          (fun i _ _ => rfl)).1 ?_
      simp only [decide_false, List.filter_false, List.map_nil]
      exact isLocalImage_refl _
    have h2 : IsLocalImage (scalarOne Y) (bigTensor atoms 0) := by
      refine isLocalImage_trans ?_
        (isLocalImage_tensorProdList_scalarOne_filter
          (fun i => tensorRep (atoms i) 0) (fun _ => False) (List.finRange M)
          (fun i _ _ => rfl)).2
      simp only [decide_false, List.filter_false, List.map_nil]
      exact isLocalImage_refl _
    simpa [tensorRep] using ⟨h1, h2⟩
  | r + 1 => by
    obtain ⟨ih1, ih2⟩ := isLocalImage_bigTensor_smul_single atoms i₀ r
    have hadd : (r + 1) • (Pi.single i₀ 1 : Fin M → ℕ) = Pi.single i₀ 1 + r • Pi.single i₀ 1 := by
      rw [Nat.add_comm, add_smul, one_smul]
    rw [hadd]
    have hba := isLocalImage_bigTensor_add atoms (Pi.single i₀ 1) (r • Pi.single i₀ 1)
    have hs := isLocalImage_bigTensor_single atoms i₀
    refine ⟨?_, ?_⟩
    · exact isLocalImage_trans hba.2 (isLocalImage_tensorProd_cong hs.1 ih1)
    · exact isLocalImage_trans (isLocalImage_tensorProd_cong hs.2 ih2) hba.1

lemma isLocalImage_tensorProdVec_bigTensor {Y : Type*} {M : ℕ}
    (atoms : Fin M → PlacedTensor Y) :
    ∀ (r : ℕ) (f : Fin r → Fin M),
      IsLocalImage (tensorProdVec r (fun s => atoms (f s)))
        (bigTensor atoms (∑ s : Fin r, Pi.single (f s) 1)) ∧
      IsLocalImage (bigTensor atoms (∑ s : Fin r, Pi.single (f s) 1))
        (tensorProdVec r (fun s => atoms (f s)))
  | 0, _ => by
    have h1 : IsLocalImage (scalarOne Y) (bigTensor atoms 0) := by
      refine isLocalImage_trans ?_
        (isLocalImage_tensorProdList_scalarOne_filter
          (fun i => tensorRep (atoms i) 0) (fun _ => False) (List.finRange M)
          (fun i _ _ => rfl)).2
      simp only [decide_false, List.filter_false, List.map_nil]
      exact isLocalImage_refl _
    have h2 : IsLocalImage (bigTensor atoms 0) (scalarOne Y) := by
      refine isLocalImage_trans
        (isLocalImage_tensorProdList_scalarOne_filter
          (fun i => tensorRep (atoms i) 0) (fun _ => False) (List.finRange M)
          (fun i _ _ => rfl)).1 ?_
      simp only [decide_false, List.filter_false, List.map_nil]
      exact isLocalImage_refl _
    simpa [tensorProdVec] using ⟨h1, h2⟩
  | r + 1, f => by
    obtain ⟨ih1, ih2⟩ := isLocalImage_tensorProdVec_bigTensor atoms r (fun s => f s.succ)
    have hsum : (∑ s : Fin (r + 1), (Pi.single (M := fun _ => ℕ) (f s) 1)) =
        Pi.single (M := fun _ => ℕ) (f 0) 1 +
          ∑ s : Fin r, Pi.single (M := fun _ => ℕ) (f s.succ) 1 := by
      rw [Fin.sum_univ_succ]
    rw [hsum]
    have hba := isLocalImage_bigTensor_add atoms (Pi.single (f 0) 1)
      (∑ s : Fin r, Pi.single (f s.succ) 1)
    have hs := isLocalImage_bigTensor_single atoms (f 0)
    refine ⟨?_, ?_⟩
    · exact isLocalImage_trans (isLocalImage_tensorProd_cong hs.2 ih1) hba.1
    · exact isLocalImage_trans hba.2 (isLocalImage_tensorProd_cong hs.1 ih2)

lemma feketeTensorCost_shifted_mono {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (v : Fin M → ℝ) (hv : ∀ i, 0 ≤ v i) (A B : Fin M → ℕ)
    (hAB : IsLocalImage (bigTensor atoms B) (bigTensor atoms A)) :
    feketeTensorCost d atoms (v + fun i => (A i : ℝ)) ≤
      feketeTensorCost d atoms (v + fun i => (B i : ℝ)) := by
  have hpow : ∀ m : ℕ,
      IsLocalImage (tensorRep (bigTensor atoms B) m) (tensorRep (bigTensor atoms A) m) := by
    intro m
    induction m with
    | zero => exact isLocalImage_refl _
    | succ m ih => exact isLocalImage_tensorProd_cong hAB ih
  have hadd_split : ∀ (m : ℕ) (C : Fin M → ℕ),
      (fun i : Fin M => Nat.ceil ((m : ℝ) * posPartVec (v + fun j => (C j : ℝ)) i)) =
        (fun i => Nat.ceil ((m : ℝ) * v i)) + m • C := by
    intro m C
    ext i
    have hnn : 0 ≤ (m : ℝ) * v i := mul_nonneg (Nat.cast_nonneg _) (hv i)
    have hpp : posPartVec (v + fun j => (C j : ℝ)) i = v i + (C i : ℝ) :=
      max_eq_left (add_nonneg (hv i) (Nat.cast_nonneg _))
    rw [hpp, mul_add]
    have hmul : (m : ℝ) * (C i : ℝ) = ((m * C i : ℕ) : ℝ) := by push_cast; ring
    rw [hmul]
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply le_antisymm
    · rw [Nat.ceil_le]; push_cast; linarith [Nat.le_ceil ((m : ℝ) * v i)]
    · have hle := Nat.le_ceil ((m : ℝ) * v i + ((m * C i : ℕ) : ℝ))
      have hk : ((m * C i : ℕ) : ℝ) ≤
          (Nat.ceil ((m : ℝ) * v i + ((m * C i : ℕ) : ℝ)) : ℝ) := le_trans (by linarith) hle
      have hc : Nat.ceil ((m : ℝ) * v i) ≤
          Nat.ceil ((m : ℝ) * v i + ((m * C i : ℕ) : ℝ)) - m * C i := by
        rw [Nat.ceil_le, Nat.cast_sub (Nat.cast_le.mp hk)]
        linarith
      exact Nat.add_le_of_le_sub (Nat.cast_le.mp hk) hc
  have hrep_big : ∀ (m : ℕ) (C : Fin M → ℕ),
      IsLocalImage (bigTensor atoms (m • C)) (tensorRep (bigTensor atoms C) m) ∧
      IsLocalImage (tensorRep (bigTensor atoms C) m) (bigTensor atoms (m • C)) := by
    intro m C
    induction m with
    | zero =>
      have h1 : IsLocalImage (bigTensor atoms 0) (scalarOne V) := by
        refine isLocalImage_trans
          (isLocalImage_tensorProdList_scalarOne_filter
            (fun i => tensorRep (atoms i) 0) (fun _ => False) (List.finRange M)
            (fun i _ _ => rfl)).1 ?_
        simp only [decide_false, List.filter_false, List.map_nil]; exact isLocalImage_refl _
      have h2 : IsLocalImage (scalarOne V) (bigTensor atoms 0) := by
        refine isLocalImage_trans ?_
          (isLocalImage_tensorProdList_scalarOne_filter
            (fun i => tensorRep (atoms i) 0) (fun _ => False) (List.finRange M)
            (fun i _ _ => rfl)).2
        simp only [decide_false, List.filter_false, List.map_nil]; exact isLocalImage_refl _
      simpa [tensorRep] using ⟨h1, h2⟩
    | succ m ih =>
      have hs : (m + 1) • C = C + m • C := by rw [Nat.add_comm, add_smul, one_smul]
      rw [hs]
      have hba := isLocalImage_bigTensor_add atoms C (m • C)
      refine ⟨isLocalImage_trans hba.2 (isLocalImage_tensorProd_cong (isLocalImage_refl _) ih.1),
        isLocalImage_trans (isLocalImage_tensorProd_cong (isLocalImage_refl _) ih.2) hba.1⟩
  refine le_of_tendsto_of_tendsto (feketeTensorCost_tendsto d atoms _)
    (feketeTensorCost_tendsto d atoms _) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
  rw [hadd_split m A, hadd_split m B]
  let mv : Fin M → ℕ := fun i => Nat.ceil ((m : ℝ) * v i)
  have hchain : IsLocalImage (bigTensor atoms (mv + m • B)) (bigTensor atoms (mv + m • A)) := by
    refine isLocalImage_trans (isLocalImage_bigTensor_add atoms mv (m • B)).2 ?_
    refine isLocalImage_trans (isLocalImage_tensorProd_cong (isLocalImage_refl _)
      (hrep_big m B).1) ?_
    refine isLocalImage_trans (isLocalImage_tensorProd_cong (isLocalImage_refl _) (hpow m)) ?_
    refine isLocalImage_trans (isLocalImage_tensorProd_cong (isLocalImage_refl _)
      (hrep_big m A).2) ?_
    exact (isLocalImage_bigTensor_add atoms mv (m • A)).1
  exact optTensorCost_mono_local d atoms hchain

lemma feketeTensorCost_sum_shifted {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) {M : ℕ} (atoms : Fin M → PlacedTensor V)
    (v : Fin M → ℝ) (hv : ∀ i, 0 ≤ v i)
    {m n : ℕ} (hm : 1 ≤ m) (loc : Fin n → V) (dim : Fin n → ℕ) (hdim : ∀ i, 0 < dim i)
    (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
    (hE : ∀ j, ∃ a, entries j a ≠ 0)
    (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0)
    (j_idx : Fin m → Fin M) (j_sum : Fin M)
    (hj_idx : ∀ j, atoms (j_idx j) = ⟨n, loc, dim, hdim, entries j, hE j⟩)
    (hj_sum : atoms j_sum = ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩) :
    feketeTensorCost d atoms (v + fun i => ((Pi.single (M := fun _ => ℕ) j_sum 1 i) : ℝ)) ≤
      Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^
        feketeTensorCost d atoms
          (v + fun i => ((Pi.single (M := fun _ => ℕ) (j_idx j) 1 i) : ℝ))) := by
  let Svec : Fin m → Fin M → ℕ := fun j => Pi.single (j_idx j) 1
  let Dvec : Fin M → ℕ := Pi.single j_sum 1
  let rhs := Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^
    feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ)))
  apply le_of_forall_pos_le_add
  intro ε hε
  have hM_exists : ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ (j : Fin m) (r : ℕ), M₀ ≤ r →
      optTensorCost d atoms (fun i => Nat.ceil ((r : ℝ) * (v i + (Svec j i : ℝ)))) ≤
        (r : ℝ) * (feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ)) + ε / 2) := by
    have hj_bound : ∀ j : Fin m, ∃ Mj : ℕ, 1 ≤ Mj ∧ ∀ r : ℕ, Mj ≤ r →
        optTensorCost d atoms (fun i => Nat.ceil ((r : ℝ) * (v i + (Svec j i : ℝ)))) ≤
          (r : ℝ) * (feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ)) + ε / 2) := by
      intro j
      have ht := feketeTensorCost_tendsto d atoms (v + fun i => (Svec j i : ℝ))
      have hpp : posPartVec (v + fun i => (Svec j i : ℝ)) = fun i => v i + (Svec j i : ℝ) := by
        ext i
        exact max_eq_left (add_nonneg (hv i) (Nat.cast_nonneg _))
      simp_rw [hpp] at ht
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε / 2) (half_pos hε)
      refine ⟨max N 1, le_max_right _ _, fun r hr => ?_⟩
      have hr_pos : (0 : ℝ) < (r : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hr))
      have hd := hN r (le_trans (le_max_left _ _) hr)
      rw [Real.dist_eq, abs_lt] at hd
      rw [← div_le_iff₀' hr_pos]
      linarith
    choose Mf hMf using hj_bound
    refine ⟨(Finset.univ.sup Mf) + 1, by omega, fun j r hr => ?_⟩
    exact (hMf j).2 r (le_trans (le_trans (Finset.le_sup (Finset.mem_univ j)) (Nat.le_succ _)) hr)
  obtain ⟨M₀, _, hM₀⟩ := hM_exists
  let C₀ : ℝ := (m : ℝ) * (∑ j : Fin m, ∑ r ∈ Finset.range M₀,
    optTensorCost d atoms (fun i => Nat.ceil ((r : ℝ) * (v i + (Svec j i : ℝ)))))
  have hC₀_nonneg : 0 ≤ C₀ :=
    mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => optTensorCost_nonneg d atoms _)
  have hbound : ∀ r : ℕ, 0 < r →
      optTensorCost d atoms
        (fun i => Nat.ceil ((r : ℝ) * posPartVec (v + fun i => (Dvec i : ℝ)) i)) /
          (r : ℝ) ≤
        (C₀ + 1) / (r : ℝ) + ε / 2 + rhs := by
    intro r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    let rv : Fin M → ℕ := fun i => Nat.ceil ((r : ℝ) * v i)
    have hD_split :
        (fun i : Fin M => Nat.ceil ((r : ℝ) * posPartVec (v + fun i => (Dvec i : ℝ)) i)) =
          rv + r • Dvec := by
      ext i
      have hpp : posPartVec (v + fun i => (Dvec i : ℝ)) i = v i + (Dvec i : ℝ) :=
        max_eq_left (add_nonneg (hv i) (Nat.cast_nonneg _))
      have hmul : (r : ℝ) * (Dvec i : ℝ) = ((r * Dvec i : ℕ) : ℝ) := by push_cast; ring
      rw [hpp, mul_add, hmul]
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rv]
      apply le_antisymm
      · rw [Nat.ceil_le]; push_cast; linarith [Nat.le_ceil ((r : ℝ) * v i)]
      · have hle := Nat.le_ceil ((r : ℝ) * v i + ((r * Dvec i : ℕ) : ℝ))
        have hrv : 0 ≤ (r : ℝ) * v i := mul_nonneg (le_of_lt hr_pos) (hv i)
        have hk : ((r * Dvec i : ℕ) : ℝ) ≤
            (Nat.ceil ((r : ℝ) * v i + ((r * Dvec i : ℕ) : ℝ)) : ℝ) := le_trans (by linarith) hle
        have hc : Nat.ceil ((r : ℝ) * v i) ≤
            Nat.ceil ((r : ℝ) * v i + ((r * Dvec i : ℕ) : ℝ)) - r * Dvec i := by
          rw [Nat.ceil_le, Nat.cast_sub (Nat.cast_le.mp hk)]; linarith
        exact Nat.add_le_of_le_sub (Nat.cast_le.mp hk) hc
    have hw_impl : ∀ w : Fin r → Fin m, ∃ (kw : ℕ) (Sw : Fin kw → V → V → ℕ),
        IsTensorWireImpl
          (tensorProd (bigTensor atoms rv)
            (tensorProdVec r (fun s => ⟨n, loc, dim, hdim, entries (w s), hE (w s)⟩))) Sw ∧
        ∑ a : Fin kw, (2 : ℝ) ^ wireDot d.distMat (Sw a) ≤
          (2 : ℝ) ^ (C₀ + 1) * ∏ s : Fin r,
            (2 : ℝ) ^ (feketeTensorCost d atoms (v + fun i => (Svec (w s) i : ℝ)) + ε / 2) := by
      intro w
      let ν : Fin m → ℕ := fun j => (Finset.univ.filter fun s : Fin r => w s = j).card
      have hν_sum : ∑ j : Fin m, ν j = r := by
        have h1 : ∀ s : Fin r, (∑ j : Fin m, if w s = j then (1 : ℕ) else 0) = 1 :=
          fun s => by simp
        have hcard : ∀ j : Fin m, ν j = ∑ s : Fin r, (if w s = j then (1 : ℕ) else 0) :=
          fun j => by simp only [ν, Finset.card_eq_sum_ones, Finset.sum_filter]
        simp_rw [hcard]; rw [Finset.sum_comm]; simp_rw [h1]; simp
      let Bw : Fin M → ℕ := rv + ∑ s : Fin r, Svec (w s)
      have hBw_le : ∀ i : Fin M,
          Bw i ≤ ∑ j : Fin m, Nat.ceil ((ν j : ℝ) * (v i + (Svec j i : ℝ))) := by
        intro i
        have hfib : (∑ s : Fin r, Svec (w s)) i = ∑ j : Fin m, ν j * Svec j i := by
          rw [Finset.sum_apply]
          calc ∑ s : Fin r, Svec (w s) i
              = ∑ s : Fin r, ∑ j : Fin m, (if w s = j then Svec (w s) i else 0) :=
                Finset.sum_congr rfl fun s _ => by simp
            _ = ∑ j : Fin m, ∑ s : Fin r, (if w s = j then Svec (w s) i else 0) := Finset.sum_comm
            _ = ∑ j : Fin m, ∑ s ∈ Finset.univ.filter (fun s => w s = j), Svec (w s) i :=
                Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
            _ = ∑ j : Fin m, ∑ _s ∈ Finset.univ.filter (fun s => w s = j), Svec j i :=
                Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s hs => by
                  rw [(Finset.mem_filter.mp hs).2]
            _ = ∑ j : Fin m, ν j * Svec j i :=
                Finset.sum_congr rfl fun j _ => by rw [Finset.sum_const, nsmul_eq_mul]; rfl
        change rv i + (∑ s : Fin r, Svec (w s)) i ≤ _
        rw [hfib]
        have hr_le : ((r : ℝ) * v i) ≤
            (∑ j : Fin m, (ν j : ℝ) * (v i + (Svec j i : ℝ))) -
              ∑ j : Fin m, (ν j * Svec j i : ℕ) := by
          have hsum_v : (∑ j : Fin m, (ν j : ℝ)) = (r : ℝ) := by exact_mod_cast hν_sum
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_v]
          push_cast; ring_nf; rfl
        have hprod_le : (∑ j : Fin m, ν j * Svec j i : ℕ) ≤
            ∑ j : Fin m, Nat.ceil ((ν j : ℝ) * (v i + (Svec j i : ℝ))) := by
          apply Finset.sum_le_sum
          intro j _
          exact Nat.cast_le.mp (le_trans (by
            push_cast
            linarith [mul_nonneg (Nat.cast_nonneg (ν j)) (hv i)])
            (Nat.le_ceil _))
        have hnat_sub : rv i ≤
            (∑ j : Fin m, Nat.ceil ((ν j : ℝ) * (v i + (Svec j i : ℝ)))) -
              ∑ j : Fin m, ν j * Svec j i := by
          rw [Nat.ceil_le]
          have hsub_le : (∑ j : Fin m, (ν j : ℝ) * (v i + (Svec j i : ℝ))) ≤
              ((∑ j : Fin m, Nat.ceil ((ν j : ℝ) * (v i + (Svec j i : ℝ))) : ℕ) : ℝ) := by
            push_cast
            exact Finset.sum_le_sum fun j _ => Nat.le_ceil _
          rw [Nat.cast_sub hprod_le]
          linarith
        exact Nat.add_le_of_le_sub hprod_le hnat_sub
      have hopt_sum :
          optTensorCost d atoms (fun i =>
              ∑ j : Fin m, Nat.ceil ((ν j : ℝ) * (v i + (Svec j i : ℝ)))) ≤
            ∑ j : Fin m,
              optTensorCost d atoms (fun i => Nat.ceil ((ν j : ℝ) * (v i + (Svec j i : ℝ)))) := by
        have hsub_fin : ∀ l : Finset (Fin m),
            optTensorCost d atoms (fun i =>
                ∑ j ∈ l, Nat.ceil ((ν j : ℝ) * (v i + (Svec j i : ℝ)))) ≤
              ∑ j ∈ l,
                optTensorCost d atoms (fun i => Nat.ceil ((ν j : ℝ) * (v i + (Svec j i : ℝ)))) := by
          intro l
          induction l using Finset.cons_induction with
          | empty =>
            have hzero : (fun i : Fin M =>
                ∑ j ∈ (∅ : Finset (Fin m)), Nat.ceil ((ν j : ℝ) * (v i + (Svec j i : ℝ)))) =
                (0 : Fin M → ℕ) := by
              ext i; simp
            rw [hzero, optTensorCost_zero]
            simp
          | cons j s hjs ih =>
            have hadd_f : (fun i : Fin M =>
                ∑ q ∈ Finset.cons j s hjs, Nat.ceil ((ν q : ℝ) * (v i + (Svec q i : ℝ)))) =
                (fun i => Nat.ceil ((ν j : ℝ) * (v i + (Svec j i : ℝ)))) +
                  (fun i => ∑ q ∈ s, Nat.ceil ((ν q : ℝ) * (v i + (Svec q i : ℝ)))) := by
              ext i; exact Finset.sum_cons hjs
            rw [hadd_f, Finset.sum_cons]
            exact le_trans (optTensorCost_subadd d atoms _ _) (add_le_add le_rfl ih)
        exact hsub_fin Finset.univ
      have hopt_j : ∀ j : Fin m,
          optTensorCost d atoms (fun i => Nat.ceil ((ν j : ℝ) * (v i + (Svec j i : ℝ)))) ≤
            (∑ q ∈ Finset.range M₀,
              optTensorCost d atoms (fun i => Nat.ceil ((q : ℝ) * (v i + (Svec j i : ℝ))))) +
            (ν j : ℝ) * (feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ)) + ε / 2) := by
        intro j
        by_cases hM : M₀ ≤ ν j
        · have h1 := hM₀ j (ν j) hM
          have h2 : 0 ≤ ∑ q ∈ Finset.range M₀,
              optTensorCost d atoms (fun i => Nat.ceil ((q : ℝ) * (v i + (Svec j i : ℝ)))) :=
            Finset.sum_nonneg fun _ _ => optTensorCost_nonneg d atoms _
          linarith
        · push Not at hM
          have h1 : optTensorCost d atoms (fun i => Nat.ceil ((ν j : ℝ) * (v i + (Svec j i : ℝ)))) ≤
              ∑ q ∈ Finset.range M₀,
                optTensorCost d atoms (fun i => Nat.ceil ((q : ℝ) * (v i + (Svec j i : ℝ)))) :=
            Finset.single_le_sum
              (f := fun q : ℕ => optTensorCost d atoms (fun i =>
                Nat.ceil ((q : ℝ) * (v i + (Svec j i : ℝ)))))
              (fun _ _ => optTensorCost_nonneg d atoms _)
              (Finset.mem_range.mpr hM)
          have h2 : 0 ≤ (ν j : ℝ) *
              (feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ)) + ε / 2) :=
            mul_nonneg (Nat.cast_nonneg _) (add_nonneg (feketeTensorCost_nonneg d atoms _)
              (le_of_lt (half_pos hε)))
          linarith
      have hBw_bound : optTensorCost d atoms Bw ≤
          C₀ + ∑ s : Fin r,
            (feketeTensorCost d atoms (v + fun i => (Svec (w s) i : ℝ)) + ε / 2) := by
        have h1 := le_trans (optTensorCost_mono d atoms hBw_le) hopt_sum
        have h2 : ∑ j : Fin m,
            optTensorCost d atoms (fun i => Nat.ceil ((ν j : ℝ) * (v i + (Svec j i : ℝ)))) ≤
            C₀ + ∑ j : Fin m, (ν j : ℝ) *
              (feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ)) + ε / 2) := by
          have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hopt_j j
          rw [Finset.sum_add_distrib] at hle
          have hC₀_ge : (∑ j : Fin m, ∑ q ∈ Finset.range M₀,
              optTensorCost d atoms
                (fun i => Nat.ceil ((q : ℝ) * (v i + (Svec j i : ℝ))))) ≤ C₀ := by
            dsimp only [C₀]
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              optTensorCost_nonneg d atoms _) hm1
          linarith
        have hfib_r : (∑ j : Fin m, (ν j : ℝ) *
            (feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ)) + ε / 2)) =
            ∑ s : Fin r, (feketeTensorCost d atoms (v + fun i => (Svec (w s) i : ℝ)) + ε / 2) := by
          symm
          calc ∑ s : Fin r, (feketeTensorCost d atoms (v + fun i => (Svec (w s) i : ℝ)) + ε / 2)
              = ∑ s : Fin r, ∑ j : Fin m, (if w s = j then
                  feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ)) + ε / 2 else 0) :=
                Finset.sum_congr rfl fun s _ => by simp
            _ = ∑ j : Fin m, ∑ s : Fin r, (if w s = j then
                  feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ)) + ε / 2 else 0) :=
                Finset.sum_comm
            _ = ∑ j : Fin m, (ν j : ℝ) *
                  (feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ)) + ε / 2) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        linarith
      have hlt : optTensorCost d atoms Bw < optTensorCost d atoms Bw + 1 := by linarith
      obtain ⟨c, ⟨kw, Sw, himpl_Bw, rfl⟩, hc⟩ :=
        exists_lt_of_csInf_lt (optTensorCost_nonempty d atoms Bw) hlt
      have hloc_w : IsLocalImage (bigTensor atoms Bw)
          (tensorProd (bigTensor atoms rv)
            (tensorProdVec r (fun s => ⟨n, loc, dim, hdim, entries (w s), hE (w s)⟩))) := by
        have heq_f :
            (fun s : Fin r =>
              (⟨n, loc, dim, hdim, entries (w s), hE (w s)⟩ : PlacedTensor V)) =
            fun s => atoms (j_idx (w s)) := funext fun s => (hj_idx (w s)).symm
        rw [heq_f]
        refine isLocalImage_trans
          (isLocalImage_bigTensor_add atoms rv (∑ s : Fin r, Svec (w s))).2 ?_
        exact isLocalImage_tensorProd_cong (isLocalImage_refl _)
          (isLocalImage_tensorProdVec_bigTensor atoms r (fun s => j_idx (w s))).2
      have hsum_exp : ∑ a : Fin kw, (2 : ℝ) ^ wireDot d.distMat (Sw a) ≤
          (2 : ℝ) ^ (C₀ + 1) * ∏ s : Fin r,
            (2 : ℝ) ^ (feketeTensorCost d atoms (v + fun i => (Svec (w s) i : ℝ)) + ε / 2) := by
        have hpos_s : 0 < ∑ a : Fin kw, (2 : ℝ) ^ wireDot d.distMat (Sw a) := by
          have ha0 : Fin kw := ⟨0, himpl_Bw.1⟩
          exact Finset.sum_pos (fun _ _ => by positivity) ⟨ha0, Finset.mem_univ ha0⟩
        have hlog_le : Real.logb 2 (∑ a : Fin kw, (2 : ℝ) ^ wireDot d.distMat (Sw a)) ≤
            (C₀ + 1) + ∑ s : Fin r,
              (feketeTensorCost d atoms (v + fun i => (Svec (w s) i : ℝ)) + ε / 2) := by
          linarith
        have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
        rw [Real.rpow_logb (by norm_num) (by norm_num) hpos_s,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)] at hrpow
        exact hrpow
      exact ⟨kw, Sw, isTensorWireImpl_trans himpl_Bw hloc_w, hsum_exp⟩
    choose kw Sw himpl_w hsum_w using hw_impl
    obtain ⟨kTot, S_tot, himpl_tot, hsum_tot⟩ :=
      isTensorWireImpl_sumRep_of_sameShape d hm loc dim hdim entries hE hSum r
        (bigTensor atoms rv) kw Sw himpl_w
    have hback_big :
        IsLocalImage
          (tensorProd (bigTensor atoms rv)
            (tensorRep ⟨n, loc, dim, hdim, fun b => ∑ j : Fin m, entries j b, hSum⟩ r))
          (bigTensor atoms (rv + r • Dvec)) := by
      rw [← hj_sum]
      exact isLocalImage_trans
        (isLocalImage_tensorProd_cong (isLocalImage_refl _)
          (isLocalImage_bigTensor_smul_single atoms j_sum r).2)
        (isLocalImage_bigTensor_add atoms rv (r • Dvec)).1
    have himpl_final : IsTensorWireImpl (bigTensor atoms (rv + r • Dvec)) S_tot :=
      isTensorWireImpl_trans himpl_tot hback_big
    have hle_opt := optTensorCost_le_of_impl d atoms himpl_final
    rw [← hD_split] at hle_opt
    have hsum_ub : ∑ a : Fin kTot, (2 : ℝ) ^ wireDot d.distMat (S_tot a) ≤
        (2 : ℝ) ^ (C₀ + 1) * ((2 : ℝ) ^ (ε / 2) *
          ∑ j : Fin m, (2 : ℝ) ^ feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ))) ^ r := by
      rw [hsum_tot]
      have h1 : ∑ w : Fin r → Fin m, ∑ a : Fin (kw w), (2 : ℝ) ^ wireDot d.distMat (Sw w a) ≤
          ∑ w : Fin r → Fin m, (2 : ℝ) ^ (C₀ + 1) * ∏ s : Fin r,
            (2 : ℝ) ^ (feketeTensorCost d atoms (v + fun i => (Svec (w s) i : ℝ)) + ε / 2) :=
        Finset.sum_le_sum fun w _ => hsum_w w
      have hprod_sum :
          (∑ w : Fin r → Fin m, (2 : ℝ) ^ (C₀ + 1) * ∏ s : Fin r,
            (2 : ℝ) ^ (feketeTensorCost d atoms (v + fun i => (Svec (w s) i : ℝ)) + ε / 2)) =
          (2 : ℝ) ^ (C₀ + 1) * (∑ j : Fin m,
            (2 : ℝ) ^ (feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ)) + ε / 2)) ^ r := by
        rw [← Finset.mul_sum]
        congr 1
        symm
        let g : Fin m → ℝ := fun j =>
          (2 : ℝ) ^ (feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ)) + ε / 2)
        change (∑ j : Fin m, g j) ^ r = ∑ w : Fin r → Fin m, ∏ s : Fin r, g (w s)
        have hpow_sum : ∀ k : ℕ,
            (∑ j : Fin m, g j) ^ k = ∑ w : Fin k → Fin m, ∏ s : Fin k, g (w s) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', ih, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            have hprod_t :
                (∑ p : Fin m × (Fin k → Fin m), g p.1 * ∏ s : Fin k, g (p.2 s)) =
                ∑ j : Fin m, ∑ w : Fin k → Fin m, g j * ∏ s : Fin k, g (w s) :=
              Fintype.sum_prod_type'
                (fun (j : Fin m) (w : Fin k → Fin m) => g j * ∏ s : Fin k, g (w s))
            rw [← hprod_t]
            let eW : (Fin m × (Fin k → Fin m)) ≃ (Fin (k + 1) → Fin m) :=
              { toFun := fun p => Fin.cons p.1 p.2
                invFun := fun w => (w 0, Fin.tail w)
                left_inv := fun ⟨j, w'⟩ => Prod.ext (by simp) (by funext i; simp)
                right_inv := fun w => Fin.cons_self_tail w }
            exact Fintype.sum_equiv eW _ _ fun ⟨j, w'⟩ => by simp [eW, Fin.prod_univ_succ]
        exact hpow_sum r
      have hfactor : (∑ j : Fin m,
          (2 : ℝ) ^ (feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ)) + ε / 2)) =
          (2 : ℝ) ^ (ε / 2) *
            ∑ j : Fin m, (2 : ℝ) ^ feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [hprod_sum, hfactor] at h1
      exact h1
    have hpos_L : 0 < ∑ a : Fin kTot, (2 : ℝ) ^ wireDot d.distMat (S_tot a) := by
      have ha0 : Fin kTot := ⟨0, himpl_final.1⟩
      exact Finset.sum_pos (fun _ _ => by positivity) ⟨ha0, Finset.mem_univ ha0⟩
    have hsum_j_pos : 0 < ∑ j : Fin m,
        (2 : ℝ) ^ feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ)) := by
      have hj0 : Fin m := ⟨0, hm⟩
      exact Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩
    have hpos_R : 0 < (2 : ℝ) ^ (C₀ + 1) * ((2 : ℝ) ^ (ε / 2) *
        ∑ j : Fin m, (2 : ℝ) ^ feketeTensorCost d atoms (v + fun i => (Svec j i : ℝ))) ^ r := by
      positivity
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos_L hsum_ub
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_pow,
      Real.logb_mul (by positivity) (ne_of_gt hsum_j_pos),
      Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    rw [div_le_iff₀ hr_pos]
    have hmul : ((C₀ + 1) / (r : ℝ) + ε / 2 + rhs) * (r : ℝ) =
        (C₀ + 1) + (r : ℝ) * (ε / 2 + rhs) := by
      field_simp [ne_of_gt hr_pos]
      ring
    linarith [hmul]
  have ht_ub : Filter.Tendsto (fun r : ℕ => (C₀ + 1) / (r : ℝ) + ε / 2 + rhs)
      Filter.atTop (nhds (0 + ε / 2 + rhs)) :=
    ((tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).add
      tendsto_const_nhds).add tendsto_const_nhds
  have hle_lim := le_of_tendsto_of_tendsto (feketeTensorCost_tendsto d atoms _) ht_ub (by
    filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    exact hbound r hr)
  linarith

lemma scale1_finite_tensor_extension_aux {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : AdmissibleWireMetric V) (Ts : List (PlacedTensor V)) :
    ∃ P : PlacedTensor V → ℝ,
      (∀ T, 0 ≤ P T) ∧
      P (scalarOne V) = 0 ∧
      (∀ u v : V, P (wireTensor u v 1) = d.distMat u v) ∧
      (∀ T₁ T₂, T₁ ∈ Ts → T₂ ∈ Ts → tensorProd T₁ T₂ ∈ Ts →
        P (tensorProd T₁ T₂) = P T₁ + P T₂) ∧
      (∀ T₁ T₂, T₁ ∈ Ts → T₂ ∈ Ts → IsLocalImage T₁ T₂ → P T₂ ≤ P T₁) ∧
      (∀ {m n : ℕ}, 1 ≤ m → ∀ (loc : Fin n → V) (dim : Fin n → ℕ)
        (hdim : ∀ i, 0 < dim i)
        (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
        (hE : ∀ j, ∃ a, entries j a ≠ 0)
        (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0),
        (∀ j, (⟨n, loc, dim, hdim, entries j, hE j⟩ : PlacedTensor V) ∈ Ts) →
        (⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩ :
          PlacedTensor V) ∈ Ts →
        P ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩ ≤
          Real.logb 2 (∑ j : Fin m,
            (2 : ℝ) ^ P ⟨n, loc, dim, hdim, entries j, hE j⟩)) := by
  classical
  let wiresList : List (PlacedTensor V) :=
    (Finset.univ : Finset (V × V)).toList.map fun uv => wireTensor uv.1 uv.2 1
  let L₀ : List (PlacedTensor V) := (Ts ++ [scalarOne V] ++ wiresList).dedup
  let M : ℕ := L₀.length
  let atoms : Fin M → PlacedTensor V := fun i => L₀[i]
  have hmem_atoms : ∀ T ∈ Ts ++ [scalarOne V] ++ wiresList, ∃ i : Fin M, atoms i = T := by
    intro T hT
    have hL₀ : T ∈ L₀ := List.mem_dedup.mpr hT
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hL₀
    exact ⟨⟨k, hk⟩, heq⟩
  have hTs_idx : ∀ T ∈ Ts, ∃ i : Fin M, atoms i = T := fun T hT =>
    hmem_atoms T (by simp [hT])
  obtain ⟨iOne, hiOne⟩ := hmem_atoms (scalarOne V) (by simp)
  have hwire_ex : ∀ uv : V × V, ∃ i : Fin M, atoms i = wireTensor uv.1 uv.2 1 := fun uv =>
    hmem_atoms _ (by
      simp only [List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
        wiresList]
      right; exact ⟨uv, rfl⟩)
  choose wireIdx hwire using hwire_ex
  let x₀ : Fin M → ℝ := ∑ uv : V × V, Pi.single (wireIdx uv) 1
  have hx₀_nn : ∀ i : Fin M, 0 ≤ x₀ i := fun i => by
    dsimp only [x₀]
    rw [Finset.sum_apply]
    refine Finset.sum_nonneg fun uv _ => ?_
    by_cases h : i = wireIdx uv
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hQne := dualTensorQ_nonempty d atoms
  have hQcpt := isCompact_dualTensorQ d atoms
  have heps : ∀ ε : ℝ, 0 < ε → ∃ pstar ∈ dualTensorQ d atoms,
      feketeTensorCost d atoms x₀ - ε * ∑ i : Fin M, (pstar i) ^ 2 ≤ ∑ i : Fin M, pstar i * x₀ i ∧
      pstar iOne = 0 ∧
      (∀ i₁ i₂, IsLocalImage (atoms i₁) (atoms i₂) → pstar i₂ ≤ pstar i₁) ∧
      (∀ i₁ i₂ i₃, atoms i₃ = tensorProd (atoms i₁) (atoms i₂) →
        pstar i₃ = pstar i₁ + pstar i₂) ∧
      (∀ {m n : ℕ}, 1 ≤ m → ∀ (loc : Fin n → V) (dim : Fin n → ℕ)
        (hdim : ∀ i, 0 < dim i)
        (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
        (hE : ∀ j, ∃ a, entries j a ≠ 0)
        (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0)
        (j_idx : Fin m → Fin M) (j_sum : Fin M),
        (∀ j, atoms (j_idx j) = ⟨n, loc, dim, hdim, entries j, hE j⟩) →
        atoms j_sum = ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩ →
        pstar j_sum ≤ Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ pstar (j_idx j))) := by
    intro ε hε
    let obj : (Fin M → ℝ) → ℝ :=
      fun p => (∑ i : Fin M, p i * x₀ i) + ε * ∑ i : Fin M, (p i) ^ 2
    have hcont : Continuous obj :=
      (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const).add
        (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
          (continuous_apply i).pow 2))
    obtain ⟨pstar, hpstarQ, hpstar_max⟩ := hQcpt.exists_isMaxOn hQne hcont.continuousOn
    let u : Fin M → ℝ := fun i => x₀ i + 2 * ε * pstar i
    have hu_nn : ∀ i, 0 ≤ u i := fun i =>
      add_nonneg (hx₀_nn i) (mul_nonneg (mul_nonneg zero_le_two (le_of_lt hε))
        (dualTensorQ_nonneg d atoms hpstarQ i))
    have hmargin : ∀ p ∈ dualTensorQ d atoms,
        (∑ i : Fin M, p i * u i) + ε * ∑ i : Fin M, (p i - pstar i) ^ 2 ≤
          ∑ i : Fin M, pstar i * u i := by
      intro p hpQ
      have hmax : obj p ≤ obj pstar := hpstar_max hpQ
      have hdiff : 0 ≤ obj pstar - obj p := sub_nonneg.mpr hmax
      have halg : (∑ i : Fin M, pstar i * u i) -
          ((∑ i : Fin M, p i * u i) + ε * ∑ i : Fin M, (p i - pstar i) ^ 2) =
          obj pstar - obj p := by
        dsimp only [obj, u]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      linarith
    have hdu : (∑ i : Fin M, pstar i * u i) = feketeTensorCost d atoms u := by
      obtain ⟨q, hqQ, hq⟩ := dualTensor_linear_support d atoms u
      have h1 := hmargin q hqQ
      have hsq : 0 ≤ ε * ∑ i : Fin M, (q i - pstar i) ^ 2 :=
        mul_nonneg (le_of_lt hε) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h2 := hpstarQ u
      linarith
    have hsand_upper : ∀ (r : ℕ+) (z : Fin M → ℝ),
        feketeTensorCost d atoms ((r : ℝ) • u + z) - (r : ℝ) * feketeTensorCost d atoms u ≤
          (∑ i : Fin M, pstar i * z i) + (∑ i : Fin M, (z i) ^ 2) / (4 * (r : ℝ) * ε) := by
      intro r z
      obtain ⟨p, hpQ, hp⟩ := dualTensor_linear_support d atoms ((r : ℝ) • u + z)
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr r.pos
      have hm := mul_le_mul_of_nonneg_left (hmargin p hpQ) (le_of_lt hr_pos)
      have hsq_i : ∀ i : Fin M,
          (p i - pstar i) * z i - (r : ℝ) * ε * (p i - pstar i) ^ 2 ≤
            (z i) ^ 2 / (4 * (r : ℝ) * ε) := by
        intro i
        have hpos : 0 < 4 * (r : ℝ) * ε := by positivity
        rw [le_div_iff₀ hpos]
        nlinarith [sq_nonneg (z i - 2 * (r : ℝ) * ε * (p i - pstar i))]
      have hsplit :
          feketeTensorCost d atoms ((r : ℝ) • u + z) -
              (r : ℝ) * feketeTensorCost d atoms u =
          (r : ℝ) * (∑ i : Fin M, p i * u i - ∑ i : Fin M, pstar i * u i) +
            (∑ i : Fin M, pstar i * z i) + (∑ i : Fin M, (p i - pstar i) * z i) := by
        rw [← hp, ← hdu]
        have hlin_p : (∑ i : Fin M, p i * ((r : ℝ) • u + z) i) =
            (r : ℝ) * (∑ i : Fin M, p i * u i) + ∑ i : Fin M, p i * z i := by
          have hpt : ∀ i, p i * ((r : ℝ) • u + z) i = (r : ℝ) * (p i * u i) + p i * z i :=
            fun i => by change p i * ((r : ℝ) * u i + z i) = _; ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hlin_d : (∑ i : Fin M, pstar i * z i) + ∑ i : Fin M, (p i - pstar i) * z i =
            ∑ i : Fin M, p i * z i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      have hsum_sq : ∑ i : Fin M, ((p i - pstar i) * z i - (r : ℝ) * ε * (p i - pstar i) ^ 2) ≤
          (∑ i : Fin M, (z i) ^ 2) / (4 * (r : ℝ) * ε) := by
        rw [Finset.sum_div]
        exact Finset.sum_le_sum fun i _ => hsq_i i
      have hsum_split : (∑ i : Fin M, ((p i - pstar i) * z i - (r : ℝ) * ε * (p i - pstar i) ^ 2)) =
          (∑ i : Fin M, (p i - pstar i) * z i) -
            (r : ℝ) * ε * (∑ i : Fin M, (p i - pstar i) ^ 2) := by
        rw [Finset.sum_sub_distrib]; congr 1; rw [Finset.mul_sum]
      linarith
    have hsand_lower : ∀ (r : ℕ+) (z : Fin M → ℝ),
        ∑ i : Fin M, pstar i * z i ≤
          feketeTensorCost d atoms ((r : ℝ) • u + z) - (r : ℝ) * feketeTensorCost d atoms u := by
      intro r z
      have hQ := hpstarQ ((r : ℝ) • u + z)
      have heq : (∑ i : Fin M, pstar i * ((r : ℝ) • u + z) i) -
            (r : ℝ) * (∑ i : Fin M, pstar i * u i) = ∑ i : Fin M, pstar i * z i := by
        have hlin_d : (∑ i : Fin M, pstar i * ((r : ℝ) • u + z) i) =
            (r : ℝ) * (∑ i : Fin M, pstar i * u i) + ∑ i : Fin M, pstar i * z i := by
          have hpt : ∀ i, pstar i * ((r : ℝ) • u + z) i =
              (r : ℝ) * (pstar i * u i) + pstar i * z i := fun i => by
            change pstar i * ((r : ℝ) * u i + z i) = _; ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith
      rw [hdu] at heq
      linarith [hQ, heq]
    have hdot_le : ∀ (A B : Fin M → ℕ),
        IsLocalImage (bigTensor atoms B) (bigTensor atoms A) →
        ∑ i : Fin M, pstar i * (A i : ℝ) ≤ ∑ i : Fin M, pstar i * (B i : ℝ) := by
      intro A B hAB
      have hineq : ∀ r : ℕ,
          ∑ i : Fin M, pstar i * (A i : ℝ) ≤
            ∑ i : Fin M, pstar i * (B i : ℝ) +
              (∑ i : Fin M, (B i : ℝ) ^ 2) / (4 * ((r + 1 : ℕ) : ℝ) * ε) := by
        intro r
        let rn : ℕ+ := ⟨r + 1, Nat.succ_pos r⟩
        have h1 := hsand_lower rn (fun i => (A i : ℝ))
        have h2 := feketeTensorCost_shifted_mono d atoms ((rn : ℝ) • u)
          (fun i => mul_nonneg (Nat.cast_nonneg _) (hu_nn i)) A B hAB
        have h3 := hsand_upper rn (fun i => (B i : ℝ))
        have hrn : ((rn : ℝ)) = ((r + 1 : ℕ) : ℝ) := rfl
        rw [hrn] at h1 h2 h3
        linarith
      have ht : Filter.Tendsto (fun r : ℕ =>
          ∑ i : Fin M, pstar i * (B i : ℝ) +
            (∑ i : Fin M, (B i : ℝ) ^ 2) / (4 * ((r + 1 : ℕ) : ℝ) * ε))
          Filter.atTop (nhds (∑ i : Fin M, pstar i * (B i : ℝ))) := by
        have h0 : Filter.Tendsto (fun r : ℕ =>
            ((∑ i : Fin M, (B i : ℝ) ^ 2) / (4 * ε)) / ((r + 1 : ℕ) : ℝ))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
        have h0' : Filter.Tendsto (fun r : ℕ =>
            (∑ i : Fin M, (B i : ℝ) ^ 2) / (4 * ((r + 1 : ℕ) : ℝ) * ε))
            Filter.atTop (nhds 0) := by
          convert h0 using 1; ext r; ring
        simpa using tendsto_const_nhds.add h0'
      refine ge_of_tendsto ht ?_
      filter_upwards with r
      exact hineq r
    have hdot_single : ∀ i : Fin M,
        ∑ j : Fin M, pstar j * ((Pi.single (M := fun _ => ℕ) i 1 j) : ℝ) = pstar i := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    refine ⟨pstar, hpstarQ, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨p0, hp0Q, hp0x⟩ := dualTensor_linear_support d atoms x₀
      have hmax : obj p0 ≤ obj pstar := hpstar_max hp0Q
      have hsq : 0 ≤ ε * ∑ i : Fin M, (p0 i) ^ 2 :=
        mul_nonneg (le_of_lt hε) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      dsimp only [obj] at hmax
      linarith
    · have hle := dualTensorQ_le_cost d atoms hpstarQ iOne
      have h0 : optTensorCost d atoms (Pi.single iOne 1) = 0 := by
        have h1 : IsLocalImage (bigTensor atoms 0) (bigTensor atoms (Pi.single iOne 1)) := by
          have h0_one : IsLocalImage (bigTensor atoms 0) (scalarOne V) := by
            refine isLocalImage_trans
              (isLocalImage_tensorProdList_scalarOne_filter
                (fun i => tensorRep (atoms i) 0) (fun _ => False) (List.finRange M)
                (fun i _ _ => rfl)).1 ?_
            simp only [decide_false, List.filter_false, List.map_nil]; exact isLocalImage_refl _
          exact isLocalImage_trans h0_one (hiOne ▸ (isLocalImage_bigTensor_single atoms iOne).2)
        have hle0 := optTensorCost_mono_local d atoms h1
        rw [optTensorCost_zero] at hle0
        exact le_antisymm hle0 (optTensorCost_nonneg d atoms _)
      linarith [dualTensorQ_nonneg d atoms hpstarQ iOne]
    · intro i₁ i₂ hloc
      have hbig : IsLocalImage (bigTensor atoms (Pi.single i₁ 1))
          (bigTensor atoms (Pi.single i₂ 1)) :=
        isLocalImage_trans (isLocalImage_bigTensor_single atoms i₁).1
          (isLocalImage_trans hloc (isLocalImage_bigTensor_single atoms i₂).2)
      have hle := hdot_le (Pi.single i₂ 1) (Pi.single i₁ 1) hbig
      simpa [hdot_single] using hle
    · intro i₁ i₂ i₃ hi₃
      have h12 : IsLocalImage (bigTensor atoms (Pi.single i₁ 1 + Pi.single i₂ 1))
          (bigTensor atoms (Pi.single i₃ 1)) := by
        refine isLocalImage_trans (isLocalImage_bigTensor_add atoms _ _).2 ?_
        refine isLocalImage_trans (isLocalImage_tensorProd_cong
          (isLocalImage_bigTensor_single atoms i₁).1
          (isLocalImage_bigTensor_single atoms i₂).1) ?_
        rw [← hi₃]
        exact (isLocalImage_bigTensor_single atoms i₃).2
      have h21 : IsLocalImage (bigTensor atoms (Pi.single i₃ 1))
          (bigTensor atoms (Pi.single i₁ 1 + Pi.single i₂ 1)) := by
        refine isLocalImage_trans (isLocalImage_bigTensor_single atoms i₃).1 ?_
        rw [hi₃]
        refine isLocalImage_trans (isLocalImage_tensorProd_cong
          (isLocalImage_bigTensor_single atoms i₁).2
          (isLocalImage_bigTensor_single atoms i₂).2) ?_
        exact (isLocalImage_bigTensor_add atoms _ _).1
      have hle1 := hdot_le (Pi.single i₃ 1) (Pi.single i₁ 1 + Pi.single i₂ 1) h12
      have hle2 := hdot_le (Pi.single i₁ 1 + Pi.single i₂ 1) (Pi.single i₃ 1) h21
      have hadd_dot : ∑ j : Fin M,
          pstar j * (((Pi.single (M := fun _ => ℕ) i₁ 1 +
            Pi.single (M := fun _ => ℕ) i₂ 1) j) : ℝ) =
          pstar i₁ + pstar i₂ := by
        simp_rw [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib, hdot_single]
      rw [hdot_single, hadd_dot] at hle1 hle2
      exact le_antisymm hle1 hle2
    · intro m n hm loc dim hdim entries hE hSum j_idx j_sum hj_idx hj_sum
      have hineq_r : ∀ r : ℕ,
          pstar j_sum ≤ Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ (
            pstar (j_idx j) +
              (∑ i : Fin M, ((Pi.single (M := fun _ => ℕ) (j_idx j) 1 i : ℕ) : ℝ) ^ 2) /
                (4 * ((r + 1 : ℕ) : ℝ) * ε))) := by
        intro r
        let rn : ℕ+ := ⟨r + 1, Nat.succ_pos r⟩
        have hrn_nn : ∀ i, 0 ≤ ((rn : ℝ) • u) i := fun i =>
          mul_nonneg (Nat.cast_nonneg _) (hu_nn i)
        have hL := hsand_lower rn (fun i => ((Pi.single (M := fun _ => ℕ) j_sum 1 i : ℕ) : ℝ))
        have hsum_sh := feketeTensorCost_sum_shifted d atoms ((rn : ℝ) • u) hrn_nn
          hm loc dim hdim entries hE hSum j_idx j_sum hj_idx hj_sum
        have hR : ∀ j : Fin m,
            feketeTensorCost d atoms ((rn : ℝ) • u +
                fun i => ((Pi.single (M := fun _ => ℕ) (j_idx j) 1 i : ℕ) : ℝ)) -
              (rn : ℝ) * feketeTensorCost d atoms u ≤
            pstar (j_idx j) +
              (∑ i : Fin M, ((Pi.single (M := fun _ => ℕ) (j_idx j) 1 i : ℕ) : ℝ) ^ 2) /
                (4 * (rn : ℝ) * ε) := by
          intro j
          have hu_j := hsand_upper rn
            (fun i => ((Pi.single (M := fun _ => ℕ) (j_idx j) 1 i : ℕ) : ℝ))
          rwa [hdot_single] at hu_j
        have hsum_le : ∑ j : Fin m,
            (2 : ℝ) ^ feketeTensorCost d atoms
              ((rn : ℝ) • u + fun i => ((Pi.single (M := fun _ => ℕ) (j_idx j) 1 i : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ ((rn : ℝ) * feketeTensorCost d atoms u) *
              ∑ j : Fin m, (2 : ℝ) ^ (pstar (j_idx j) +
                (∑ i : Fin M, ((Pi.single (M := fun _ => ℕ) (j_idx j) 1 i : ℕ) : ℝ) ^ 2) /
                  (4 * (rn : ℝ) * ε)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hR j])
        have hpos_L : 0 < ∑ j : Fin m,
            (2 : ℝ) ^ feketeTensorCost d atoms
              ((rn : ℝ) • u +
                fun i => ((Pi.single (M := fun _ => ℕ) (j_idx j) 1 i : ℕ) : ℝ)) := by
          have hj0 : Fin m := ⟨0, hm⟩
          exact Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩
        have hpos_R : 0 < ∑ j : Fin m, (2 : ℝ) ^ (pstar (j_idx j) +
            (∑ i : Fin M, ((Pi.single (M := fun _ => ℕ) (j_idx j) 1 i : ℕ) : ℝ) ^ 2) /
              (4 * (rn : ℝ) * ε)) := by
          have hj0 : Fin m := ⟨0, hm⟩
          exact Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩
        have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos_L hsum_le
        rw [Real.logb_mul (by positivity) (ne_of_gt hpos_R),
          Real.logb_rpow (by norm_num) (by norm_num)] at hlog
        rw [hdot_single] at hL
        have hrn_eq : (rn : ℝ) = ((r + 1 : ℕ) : ℝ) := rfl
        rw [hrn_eq] at hL hsum_sh hlog
        linarith
      have hRHS_tend : Filter.Tendsto (fun r : ℕ =>
          Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ (
            pstar (j_idx j) +
              (∑ i : Fin M, ((Pi.single (M := fun _ => ℕ) (j_idx j) 1 i : ℕ) : ℝ) ^ 2) /
                (4 * ((r + 1 : ℕ) : ℝ) * ε))))
          Filter.atTop (nhds (Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ pstar (j_idx j)))) := by
        have hsum_tend : Filter.Tendsto (fun r : ℕ =>
            ∑ j : Fin m, (2 : ℝ) ^ (
              pstar (j_idx j) +
                (∑ i : Fin M, ((Pi.single (M := fun _ => ℕ) (j_idx j) 1 i : ℕ) : ℝ) ^ 2) /
                  (4 * ((r + 1 : ℕ) : ℝ) * ε)))
            Filter.atTop (nhds (∑ j : Fin m, (2 : ℝ) ^ pstar (j_idx j))) := by
          refine tendsto_finsetSum Finset.univ fun j _ => ?_
          have hexp : Filter.Tendsto (fun r : ℕ =>
              pstar (j_idx j) +
                (∑ i : Fin M, ((Pi.single (M := fun _ => ℕ) (j_idx j) 1 i : ℕ) : ℝ) ^ 2) /
                  (4 * ((r + 1 : ℕ) : ℝ) * ε))
              Filter.atTop (nhds (pstar (j_idx j))) := by
            have h0 : Filter.Tendsto (fun r : ℕ =>
                ((∑ i : Fin M, ((Pi.single (M := fun _ => ℕ) (j_idx j) 1 i : ℕ) : ℝ) ^ 2) /
                  (4 * ε)) / ((r + 1 : ℕ) : ℝ))
                Filter.atTop (nhds 0) :=
              tendsto_const_nhds.div_atTop
                ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
            have h0' : Filter.Tendsto (fun r : ℕ =>
                (∑ i : Fin M, ((Pi.single (M := fun _ => ℕ) (j_idx j) 1 i : ℕ) : ℝ) ^ 2) /
                  (4 * ((r + 1 : ℕ) : ℝ) * ε))
                Filter.atTop (nhds 0) := by
              convert h0 using 1; ext r; ring
            simpa using tendsto_const_nhds.add h0'
          simp_rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hexp)
        have hpos_lim : ∑ j : Fin m, (2 : ℝ) ^ pstar (j_idx j) ≠ 0 := by
          have hj0 : Fin m := ⟨0, hm⟩
          exact ne_of_gt (Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩)
        exact ((Real.continuousAt_log hpos_lim).div_const _).tendsto.comp hsum_tend
      refine ge_of_tendsto hRHS_tend ?_
      filter_upwards with r
      exact hineq_r r
  choose pseq hpseqQ hpseqSup hpseqOne hpseqLoc hpseqProd hpseqSum using
    fun r : ℕ => heps (1 / ((r + 1 : ℕ) : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos r)))
  obtain ⟨plim, hplimQ, φ, hφ, hp_tend⟩ := hQcpt.tendsto_subseq hpseqQ
  have hplim_x₀ : (∑ i : Fin M, plim i * x₀ i) = feketeTensorCost d atoms x₀ := by
    have hupper := hplimQ x₀
    have htL : Filter.Tendsto (fun r : ℕ => ∑ i : Fin M, pseq (φ r) i * x₀ i)
        Filter.atTop (nhds (∑ i : Fin M, plim i * x₀ i)) :=
      tendsto_finsetSum Finset.univ fun i _ =>
        ((continuous_apply i).continuousAt.tendsto.comp hp_tend).mul_const _
    have htR : Filter.Tendsto (fun r : ℕ =>
        feketeTensorCost d atoms x₀ -
          (1 / ((φ r + 1 : ℕ) : ℝ)) * ∑ i : Fin M, (pseq (φ r) i) ^ 2)
        Filter.atTop (nhds (feketeTensorCost d atoms x₀)) := by
      have hbd_sq : ∀ r : ℕ, 0 ≤ ∑ i : Fin M, (pseq (φ r) i) ^ 2 := fun r =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnorm : Filter.Tendsto (fun r : ℕ => ∑ i : Fin M, (pseq (φ r) i) ^ 2)
          Filter.atTop (nhds (∑ i : Fin M, (plim i) ^ 2)) :=
        tendsto_finsetSum Finset.univ fun i _ =>
          ((continuous_apply i).continuousAt.tendsto.comp hp_tend).pow 2
      have h0 : Filter.Tendsto (fun r : ℕ => 1 / ((φ r + 1 : ℕ) : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
            ((Filter.tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))
      simpa using tendsto_const_nhds.sub (h0.mul hnorm)
    have hlower := le_of_tendsto_of_tendsto htR htL
      (Filter.Eventually.of_forall fun r => hpseqSup (φ r))
    exact le_antisymm hupper hlower
  have hwire_cost_le : ∀ uv : V × V, plim (wireIdx uv) ≤ d.distMat uv.1 uv.2 := fun uv =>
    le_trans (dualTensorQ_le_cost d atoms hplimQ (wireIdx uv))
      (optTensorCost_wire_le d atoms (wireIdx uv) uv.1 uv.2 (hwire uv))
  have hwire_sum_ge : ∑ uv : V × V, d.distMat uv.1 uv.2 ≤ feketeTensorCost d atoms x₀ := by
    have ht_eq : Filter.Tendsto (fun r : ℕ =>
        optTensorCost d atoms (fun i => Nat.ceil ((r : ℝ) * posPartVec x₀ i)) / (r : ℝ))
        Filter.atTop (nhds (feketeTensorCost d atoms x₀)) := feketeTensorCost_tendsto d atoms x₀
    refine ge_of_tendsto ht_eq ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    rw [le_div_iff₀ hr_pos]
    refine le_csInf (optTensorCost_nonempty d atoms _) ?_
    rintro _ ⟨k, S, himpl, rfl⟩
    let W_r : V → V → ℕ := fun _ _ => r
    have hx₀_nat : (fun i : Fin M => Nat.ceil ((r : ℝ) * posPartVec x₀ i)) =
        fun i => if h : ∃ uv : V × V, wireIdx uv = i then W_r h.choose.1 h.choose.2 else 0 := by
      ext i
      have hnn : 0 ≤ x₀ i := hx₀_nn i
      rw [show posPartVec x₀ i = x₀ i from max_eq_left hnn]
      by_cases hex : ∃ uv : V × V, wireIdx uv = i
      · rcases hex with ⟨uv₀, rfl⟩
        have hwireIdx_inj : Function.Injective wireIdx := by
          intro uv₁ uv₂ heq
          have h1 := (hwire uv₁).symm.trans ((congrArg atoms heq).trans (hwire uv₂))
          have h2 := wireTensor_one_inj uv₁.1 uv₁.2 uv₂.1 uv₂.2 h1
          exact Prod.ext h2.1 h2.2
        have hx₀_at : x₀ (wireIdx uv₀) = 1 := by
          dsimp only [x₀]
          rw [Finset.sum_apply, Finset.sum_eq_single uv₀]
          · simp
          · intro uv _ hne
            have hne' : wireIdx uv ≠ wireIdx uv₀ := fun h => hne (hwireIdx_inj h)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ uv₀) h
        have h_ch : (⟨uv₀, rfl⟩ : ∃ uv, wireIdx uv = wireIdx uv₀).choose = uv₀ :=
          hwireIdx_inj (⟨uv₀, rfl⟩ : ∃ uv, wireIdx uv = wireIdx uv₀).choose_spec
        rw [dif_pos ⟨uv₀, rfl⟩, hx₀_at, mul_one, Nat.ceil_natCast]
      · have hx₀_zero : x₀ i = 0 := by
          dsimp only [x₀]
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun uv _ => ?_
          have hne : wireIdx uv ≠ i := fun h => hex ⟨uv, h⟩
          simp [hne]
        rw [dif_neg hex, hx₀_zero, mul_zero, Nat.ceil_zero]
    rw [hx₀_nat] at himpl
    have hwire_impl := isWireImpl_of_isTensorWireImpl
      (isTensorWireImpl_trans himpl (isLocalImage_wireTensor_list atoms wireIdx hwire W_r).1)
    have hadm := d.wire_admissible W_r k S hwire_impl
    have hdot_Wr : wireDot d.distMat W_r = (∑ uv : V × V, d.distMat uv.1 uv.2) * (r : ℝ) := by
      dsimp only [wireDot, W_r]
      rw [← Fintype.sum_prod_type', ← Finset.sum_mul]
    linarith
  have hsum_plim_ge : ∑ uv : V × V, d.distMat uv.1 uv.2 ≤ ∑ uv : V × V, plim (wireIdx uv) := by
    have hdot_eq : (∑ i : Fin M, plim i * x₀ i) = ∑ uv : V × V, plim (wireIdx uv) := by
      dsimp only [x₀]
      simp_rw [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun uv _ => ?_
      rw [Finset.sum_eq_single (wireIdx uv)]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ (wireIdx uv)) h
    linarith [hplim_x₀, hwire_sum_ge, hdot_eq]
  have hwire_eq : ∀ uv : V × V, plim (wireIdx uv) = d.distMat uv.1 uv.2 := by
    intro uv
    by_contra hne
    have hlt : plim (wireIdx uv) < d.distMat uv.1 uv.2 :=
      lt_of_le_of_ne (hwire_cost_le uv) hne
    have hsum_lt : ∑ p : V × V, plim (wireIdx p) < ∑ p : V × V, d.distMat p.1 p.2 :=
      Finset.sum_lt_sum (fun p _ => hwire_cost_le p) ⟨uv, Finset.mem_univ uv, hlt⟩
    linarith
  let P : PlacedTensor V → ℝ := fun T =>
    if h : ∃ i : Fin M, atoms i = T then plim h.choose else 0
  have hP_at : ∀ i : Fin M, P (atoms i) = plim i := by
    intro i
    have hex : ∃ j : Fin M, atoms j = atoms i := ⟨i, rfl⟩
    rw [show P (atoms i) = plim hex.choose from dif_pos hex]
    have hnd : L₀.Nodup := List.nodup_dedup _
    have heq_idx : hex.choose = i := by
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff hnd).mp hex.choose_spec
    rw [heq_idx]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T
    dsimp only [P]
    by_cases h : ∃ i : Fin M, atoms i = T
    · rw [dif_pos h]; exact dualTensorQ_nonneg d atoms hplimQ h.choose
    · rw [dif_neg h]
  · rw [← hiOne, hP_at iOne]
    have ht : Filter.Tendsto (fun r : ℕ => pseq (φ r) iOne) Filter.atTop (nhds (plim iOne)) :=
      (continuous_apply iOne).continuousAt.tendsto.comp hp_tend
    have hconst : (fun r : ℕ => pseq (φ r) iOne) = fun _ => (0 : ℝ) :=
      funext fun r => hpseqOne (φ r)
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro u v
    rw [← hwire (u, v), hP_at (wireIdx (u, v))]
    exact hwire_eq (u, v)
  · intro T₁ T₂ h₁ h₂ h₃
    obtain ⟨i₁, rfl⟩ := hTs_idx T₁ h₁
    obtain ⟨i₂, rfl⟩ := hTs_idx T₂ h₂
    obtain ⟨i₃, hi₃⟩ := hTs_idx (tensorProd (atoms i₁) (atoms i₂)) h₃
    rw [← hi₃, hP_at i₃, hP_at i₁, hP_at i₂]
    have htL : Filter.Tendsto (fun r : ℕ => pseq (φ r) i₃) Filter.atTop (nhds (plim i₃)) :=
      (continuous_apply i₃).continuousAt.tendsto.comp hp_tend
    have htR : Filter.Tendsto (fun r : ℕ => pseq (φ r) i₁ + pseq (φ r) i₂)
        Filter.atTop (nhds (plim i₁ + plim i₂)) :=
      ((continuous_apply i₁).continuousAt.tendsto.comp hp_tend).add
        ((continuous_apply i₂).continuousAt.tendsto.comp hp_tend)
    have heq : (fun r : ℕ => pseq (φ r) i₃) = fun r => pseq (φ r) i₁ + pseq (φ r) i₂ :=
      funext fun r => hpseqProd (φ r) i₁ i₂ i₃ hi₃
    rw [heq] at htL
    exact tendsto_nhds_unique htL htR
  · intro T₁ T₂ h₁ h₂ hloc
    obtain ⟨i₁, rfl⟩ := hTs_idx T₁ h₁
    obtain ⟨i₂, rfl⟩ := hTs_idx T₂ h₂
    rw [hP_at i₁, hP_at i₂]
    have ht₁ : Filter.Tendsto (fun r : ℕ => pseq (φ r) i₁) Filter.atTop (nhds (plim i₁)) :=
      (continuous_apply i₁).continuousAt.tendsto.comp hp_tend
    have ht₂ : Filter.Tendsto (fun r : ℕ => pseq (φ r) i₂) Filter.atTop (nhds (plim i₂)) :=
      (continuous_apply i₂).continuousAt.tendsto.comp hp_tend
    exact le_of_tendsto_of_tendsto ht₂ ht₁
      (Filter.Eventually.of_forall fun r => hpseqLoc (φ r) i₁ i₂ hloc)
  · intro m n hm loc dim hdim entries hE hSum hTs_j hTs_sum
    have hj_idx_ex : ∀ j : Fin m, ∃ idx : Fin M,
        atoms idx = ⟨n, loc, dim, hdim, entries j, hE j⟩ := fun j => hTs_idx _ (hTs_j j)
    choose j_idx hj_idx using hj_idx_ex
    obtain ⟨j_sum, hj_sum⟩ := hTs_idx _ hTs_sum
    rw [← hj_sum, hP_at j_sum]
    have hP_j : ∀ j : Fin m, P ⟨n, loc, dim, hdim, entries j, hE j⟩ = plim (j_idx j) :=
      fun j => by rw [← hj_idx j, hP_at (j_idx j)]
    simp_rw [hP_j]
    have htL : Filter.Tendsto (fun r : ℕ => pseq (φ r) j_sum) Filter.atTop (nhds (plim j_sum)) :=
      (continuous_apply j_sum).continuousAt.tendsto.comp hp_tend
    have htR : Filter.Tendsto (fun r : ℕ =>
        Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ pseq (φ r) (j_idx j)))
        Filter.atTop (nhds (Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ plim (j_idx j)))) := by
      have hsum : Filter.Tendsto (fun r : ℕ => ∑ j : Fin m, (2 : ℝ) ^ pseq (φ r) (j_idx j))
          Filter.atTop (nhds (∑ j : Fin m, (2 : ℝ) ^ plim (j_idx j))) := by
        refine tendsto_finsetSum Finset.univ fun j _ => ?_
        simp_rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul ((continuous_apply (j_idx j)).continuousAt.tendsto.comp hp_tend))
      have hpos : ∑ j : Fin m, (2 : ℝ) ^ plim (j_idx j) ≠ 0 := by
        have hj0 : Fin m := ⟨0, hm⟩
        exact ne_of_gt (Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩)
      exact ((Real.continuousAt_log hpos).div_const _).tendsto.comp hsum
    exact le_of_tendsto_of_tendsto htL htR
      (Filter.Eventually.of_forall fun r =>
        hpseqSum (φ r) hm loc dim hdim entries hE hSum j_idx j_sum hj_idx hj_sum)

theorem scale1_finite_tensor_extension {V : Type} [Fintype V] [DecidableEq V]
    (d : AdmissibleWireMetric V) (Ts : List (PlacedTensor V)) :
    ∃ P : PlacedTensor V → ℝ,
      (∀ T, 0 ≤ P T) ∧
      P (scalarOne V) = 0 ∧
      (∀ u v : V, P (wireTensor u v 1) = d.distMat u v) ∧
      (∀ T₁ T₂, T₁ ∈ Ts → T₂ ∈ Ts → tensorProd T₁ T₂ ∈ Ts →
        P (tensorProd T₁ T₂) = P T₁ + P T₂) ∧
      (∀ T₁ T₂, T₁ ∈ Ts → T₂ ∈ Ts → IsLocalImage T₁ T₂ → P T₂ ≤ P T₁) ∧
      (∀ {m n : ℕ}, 1 ≤ m → ∀ (loc : Fin n → V) (dim : Fin n → ℕ)
        (hdim : ∀ i, 0 < dim i)
        (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
        (hE : ∀ j, ∃ a, entries j a ≠ 0)
        (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0),
        (∀ j, (⟨n, loc, dim, hdim, entries j, hE j⟩ : PlacedTensor V) ∈ Ts) →
        (⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩ :
          PlacedTensor V) ∈ Ts →
        P ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩ ≤
          Real.logb 2 (∑ j : Fin m,
            (2 : ℝ) ^ P ⟨n, loc, dim, hdim, entries j, hE j⟩)) := by
  by_cases hV : Nonempty V
  · exact scale1_finite_tensor_extension_aux d Ts
  · refine ⟨fun _ => 0, fun _ => le_rfl, rfl, fun u => absurd ⟨u⟩ hV,
      fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => le_rfl, fun {m _} hm _ _ _ _ _ _ _ _ => ?_⟩
    have hm1 : (1 : ℝ) ≤ ∑ _ : Fin m, (2 : ℝ) ^ (0 : ℝ) := by
      simp only [Real.rpow_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast hm
    exact Real.logb_nonneg (by norm_num) hm1

/-! ### Section 5: Assembled Bridge Exports -/

/-- All three `S1S2Hypotheses` required by `S5TensorPrices.GeometryBridgeProp_from_S1S2`. -/
theorem s1s2Hypotheses_proved : S1S2Hypotheses where
  homog3_of_wireAdmissible := @homog3_of_wireAdmissible
  eq4_of_eq3 := @eq4_of_eq3
  midpoint_extension_wireAdmissible := @midpoint_extension_wireAdmissible
  scale1_finite_tensor_extension := @scale1_finite_tensor_extension

/-- The full `Superlinear.GeometryBridgeProp` assembled from Sections 1–4. -/
theorem geometryBridgeProp_proved : Superlinear.GeometryBridgeProp :=
  GeometryBridgeProp_from_S1S2 s1s2Hypotheses_proved

private noncomputable def bitVecEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → ZMod 2) :=
  (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm

private noncomputable def fiberBitEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p] (w : ι → ℕ) :
    Fin (2 ^ ∑ i : ι, if p i then w i else 0) ≃
      ((i : { i : ι // p i }) → Fin (w i.1) → ZMod 2) :=
  have hsum : (∑ i : ι, if p i then w i else 0) = ∑ i : { i : ι // p i }, w i.1 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter p)
      (fun x => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))) w
  ((Equiv.cast (congrArg (fun n => Fin (2 ^ n)) hsum)).trans
    (finPowSumEquiv fun i : { i : ι // p i } => w i.1)).trans
    (Equiv.piCongrRight fun i => bitVecEquiv (w i.1))

private lemma wireArray_numLegs_eq {V : Type} [Fintype V] (W : V → V → ℕ) :
    (Superlinear.wireArray W).numLegs = Fintype.card (V × V × Bool) := rfl

private lemma wireArray_loc_false {V : Type} [Fintype V] (W : V → V → ℕ) (u v : V) :
    (Superlinear.wireArray W).loc (Fintype.equivFin (V × V × Bool) (u, v, false)) = u := by
  dsimp only [Superlinear.wireArray]
  simp

private lemma wireArray_loc_true {V : Type} [Fintype V] (W : V → V → ℕ) (u v : V) :
    (Superlinear.wireArray W).loc (Fintype.equivFin (V × V × Bool) (u, v, true)) = v := by
  dsimp only [Superlinear.wireArray]
  simp

private lemma wireArray_dim_apply {V : Type} [Fintype V] (W : V → V → ℕ) (u v : V) (b : Bool) :
    (Superlinear.wireArray W).dim (Fintype.equivFin (V × V × Bool) (u, v, b)) = 2 ^ W u v := by
  dsimp only [Superlinear.wireArray]
  simp

private lemma wireDot_eq_sum_pairs {V : Type} [Fintype V] [DecidableEq V]
    {ι : Type} [Fintype ι]
    (d : V → V → ℝ) (src dst : ι → V) (c : ι → ℕ) :
    wireDot d (fun u v => ∑ i : ι, if src i = u ∧ dst i = v then c i else 0) =
      ∑ i : ι, (c i : ℝ) * d (src i) (dst i) := by
  classical
  unfold wireDot
  have hterm : ∀ u v : V,
      d u v * ((∑ i : ι, if src i = u ∧ dst i = v then c i else 0 : ℕ) : ℝ) =
        ∑ i : ι, if src i = u ∧ dst i = v then (c i : ℝ) * d (src i) (dst i) else 0 := by
    intro u v
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [h.1, h.2, mul_comm]
    · simp
  simp_rw [hterm]
  have hswap1 : (∑ u : V, ∑ v : V, ∑ i : ι,
      if src i = u ∧ dst i = v then (c i : ℝ) * d (src i) (dst i) else 0) =
      ∑ u : V, ∑ i : ι, ∑ v : V,
        if src i = u ∧ dst i = v then (c i : ℝ) * d (src i) (dst i) else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : ∀ u : V,
      (∑ v : V, if src i = u ∧ dst i = v then (c i : ℝ) * d (src i) (dst i) else 0) =
        if src i = u then (c i : ℝ) * d (src i) (dst i) else 0 := by
    intro u
    by_cases hu : src i = u
    · rw [if_pos hu, Finset.sum_eq_single (dst i)]
      · simp [hu]
      · intro v _ hv; simp [hu, hv.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hu]
      refine Finset.sum_eq_zero fun v _ => by simp [hu]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (src i)]
  · simp
  · intro u _ hu; simp [hu.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma wireArray_dim_eq_symm {V : Type} [Fintype V] (W : V → V → ℕ)
    (l : Fin (Superlinear.wireArray W).numLegs) :
    2 ^ W ((Fintype.equivFin (V × V × Bool)).symm l).1
        ((Fintype.equivFin (V × V × Bool)).symm l).2.1 =
      (Superlinear.wireArray W).dim l := rfl

private noncomputable def wireDemDecode (N : Superlinear.CompressionBridge.WireNetworkSpec)
    (dem : N.I → ℕ)
    (a : (l : Fin (Superlinear.wireArray (fun u v =>
        @Finset.sum N.I ℕ _ (@Finset.univ N.I N.fintypeI) fun i =>
          @ite ℕ (N.demSrc i = u ∧ N.demDst i = v)
            (@instDecidableAnd _ _ (N.decEqV (N.demSrc i) u) (N.decEqV (N.demDst i) v))
            (dem i) 0)).numLegs) →
      Fin ((Superlinear.wireArray (fun u v =>
        @Finset.sum N.I ℕ _ (@Finset.univ N.I N.fintypeI) fun i =>
          @ite ℕ (N.demSrc i = u ∧ N.demDst i = v)
            (@instDecidableAnd _ _ (N.decEqV (N.demSrc i) u) (N.decEqV (N.demDst i) v))
            (dem i) 0)).dim l)) :
    ((i : N.I) → Fin (dem i) → ZMod 2) × ((i : N.I) → Fin (dem i) → ZMod 2) :=
  letI := N.fintypeV
  letI := N.decEqV
  letI := N.fintypeI
  letI := N.decEqI
  let eW := Fintype.equivFin (N.V × N.V × Bool)
  let D_fn : N.V → N.V → ℕ := fun u v =>
    ∑ i : N.I, if N.demSrc i = u ∧ N.demDst i = v then dem i else 0
  (fun i => fiberBitEquiv (fun r => N.demSrc r = N.demSrc i ∧ N.demDst r = N.demDst i) dem
      (Fin.cast (wireArray_dim_apply D_fn (N.demSrc i) (N.demDst i) false)
        (a (eW (N.demSrc i, N.demDst i, false)))) ⟨i, rfl, rfl⟩,
   fun i => fiberBitEquiv (fun r => N.demSrc r = N.demSrc i ∧ N.demDst r = N.demDst i) dem
      (Fin.cast (wireArray_dim_apply D_fn (N.demSrc i) (N.demDst i) true)
        (a (eW (N.demSrc i, N.demDst i, true)))) ⟨i, rfl, rfl⟩)

private noncomputable def wireLegGet {V : Type} [Fintype V] (W : V → V → ℕ)
    (f : (l : Fin (Superlinear.wireArray W).numLegs) → Fin ((Superlinear.wireArray W).dim l))
    (u v : V) (b : Bool) : Fin (2 ^ W u v) :=
  Fin.cast (wireArray_dim_apply W u v b) (f (Fintype.equivFin (V × V × Bool) (u, v, b)))

private noncomputable def wireLegMk {V : Type} [Fintype V] (W : V → V → ℕ)
    (g : ∀ u v : V, Fin (2 ^ W u v)) :
    (l : Fin (Superlinear.wireArray W).numLegs) → Fin ((Superlinear.wireArray W).dim l) := fun l =>
  let p := (Fintype.equivFin (V × V × Bool)).symm l
  Fin.cast (wireArray_dim_eq_symm W l) (g p.1 p.2.1)

private lemma wireLegGet_wireLegMk {V : Type} [Fintype V] (W : V → V → ℕ)
    (g : ∀ u v : V, Fin (2 ^ W u v)) (u v : V) (b : Bool) :
    wireLegGet W (wireLegMk W g) u v b = g u v := by
  let eW := Fintype.equivFin (V × V × Bool)
  have hL : eW.symm (eW (u, v, b)) = (u, v, b) := eW.symm_apply_apply _
  apply Fin.ext
  have h1 : (wireLegGet W (wireLegMk W g) u v b).val =
      (g (eW.symm (eW (u, v, b))).1 (eW.symm (eW (u, v, b))).2.1).val := rfl
  exact h1.trans (congrArg (fun p : V × V × Bool => (g p.1 p.2.1).val) hL)

private lemma wireLegMk_eq {V : Type} [Fintype V] (W : V → V → ℕ)
    (g : ∀ u v : V, Fin (2 ^ W u v)) (u v : V) :
    let eW := Fintype.equivFin (V × V × Bool)
    (wireLegMk W g (eW (u, v, false))).val = (wireLegMk W g (eW (u, v, true))).val := by
  let eW := Fintype.equivFin (V × V × Bool)
  have h1 : (wireLegMk W g (eW (u, v, false))).val = (g u v).val := by
    have hL : eW.symm (eW (u, v, false)) = (u, v, false) := eW.symm_apply_apply _
    exact congrArg (fun p : V × V × Bool => (g p.1 p.2.1).val) hL
  have h2 : (wireLegMk W g (eW (u, v, true))).val = (g u v).val := by
    have hL : eW.symm (eW (u, v, true)) = (u, v, true) := eW.symm_apply_apply _
    exact congrArg (fun p : V × V × Bool => (g p.1 p.2.1).val) hL
  exact h1.trans h2.symm

private lemma wireLegMk_wireLegGet {V : Type} [Fintype V] (W : V → V → ℕ)
    (f : (l : Fin (Superlinear.wireArray W).numLegs) → Fin ((Superlinear.wireArray W).dim l))
    (hf : let eW := Fintype.equivFin (V × V × Bool)
      ∀ u v : V, (f (eW (u, v, false))).val = (f (eW (u, v, true))).val) :
    wireLegMk W (fun u v => wireLegGet W f u v false) = f := by
  let eW := Fintype.equivFin (V × V × Bool)
  funext l
  obtain ⟨⟨u, v, b0⟩, hl⟩ := eW.surjective l
  subst hl
  have hL : eW.symm (eW (u, v, b0)) = (u, v, b0) := eW.symm_apply_apply _
  have hbv : (f (eW (u, v, b0))).val = (f (eW (u, v, false))).val := by
    cases b0
    · rfl
    · exact (hf u v).symm
  apply Fin.ext
  have h1 : (wireLegMk W (fun u v => wireLegGet W f u v false) (eW (u, v, b0))).val =
      (wireLegGet W f (eW.symm (eW (u, v, b0))).1
        (eW.symm (eW (u, v, b0))).2.1 false).val := rfl
  have h2 : (wireLegGet W f (eW.symm (eW (u, v, b0))).1
        (eW.symm (eW (u, v, b0))).2.1 false).val =
      (wireLegGet W f u v false).val :=
    congrArg (fun p : V × V × Bool => (wireLegGet W f p.1 p.2.1 false).val) hL
  exact h1.trans (h2.trans hbv.symm)

private noncomputable def wireSupTo {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src dst : E → V) (c : E → ℕ)
    (bIn : (l : Fin (Superlinear.wireArray (fun u v =>
        ∑ e : E, if src e = u ∧ dst e = v then c e else 0)).numLegs) →
      Fin ((Superlinear.wireArray (fun u v =>
        ∑ e : E, if src e = u ∧ dst e = v then c e else 0)).dim l)) :
    (e : E) → Fin (c e) → ZMod 2 := fun e =>
  let S_fn : V → V → ℕ := fun u v => ∑ e : E, if src e = u ∧ dst e = v then c e else 0
  fiberBitEquiv (fun r => src r = src e ∧ dst r = dst e) c
    (wireLegGet S_fn bIn (src e) (dst e) false) ⟨e, rfl, rfl⟩

private noncomputable def wireSupSAt {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src dst : E → V) (c : E → ℕ) (u v : V)
    (s : (e : E) → Fin (c e) → ZMod 2) :
    Fin (2 ^ ∑ e : E, if src e = u ∧ dst e = v then c e else 0) :=
  (fiberBitEquiv (fun r => src r = u ∧ dst r = v) c).symm (fun e => s e.1)

private noncomputable def wireSupFrom {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src dst : E → V) (c : E → ℕ)
    (s : (e : E) → Fin (c e) → ZMod 2) :
    (l : Fin (Superlinear.wireArray (fun u v =>
        ∑ e : E, if src e = u ∧ dst e = v then c e else 0)).numLegs) →
      Fin ((Superlinear.wireArray (fun u v =>
        ∑ e : E, if src e = u ∧ dst e = v then c e else 0)).dim l) :=
  wireLegMk (fun u v => ∑ e : E, if src e = u ∧ dst e = v then c e else 0)
    (fun u v => wireSupSAt src dst c u v s)

private lemma wireSupFrom_eq {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src dst : E → V) (c : E → ℕ)
    (s : (e : E) → Fin (c e) → ZMod 2) (u v : V) :
    let eW := Fintype.equivFin (V × V × Bool)
    (wireSupFrom src dst c s (eW (u, v, false))).val =
      (wireSupFrom src dst c s (eW (u, v, true))).val :=
  wireLegMk_eq _ (fun u v => wireSupSAt src dst c u v s) u v

private lemma wireSupFrom_to {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src dst : E → V) (c : E → ℕ)
    (bIn : (l : Fin (Superlinear.wireArray (fun u v =>
        ∑ e : E, if src e = u ∧ dst e = v then c e else 0)).numLegs) →
      Fin ((Superlinear.wireArray (fun u v =>
        ∑ e : E, if src e = u ∧ dst e = v then c e else 0)).dim l))
    (hb : let eW := Fintype.equivFin (V × V × Bool)
      ∀ u v : V, (bIn (eW (u, v, false))).val = (bIn (eW (u, v, true))).val) :
    wireSupFrom src dst c (wireSupTo src dst c bIn) = bIn := by
  let S_fn : V → V → ℕ := fun u v => ∑ e : E, if src e = u ∧ dst e = v then c e else 0
  have hg : (fun u v => wireSupSAt src dst c u v (wireSupTo src dst c bIn)) =
      fun u v => wireLegGet S_fn bIn u v false := by
    funext u v
    let eqv := fiberBitEquiv (fun r => src r = u ∧ dst r = v) c
    have hfun : (fun e : { r : E // src r = u ∧ dst r = v } =>
        wireSupTo src dst c bIn e.1) = eqv (wireLegGet S_fn bIn u v false) := by
      funext ⟨e, he1, he2⟩; subst he1; subst he2; rfl
    change eqv.symm _ = _
    rw [hfun, eqv.symm_apply_apply]
  change wireLegMk S_fn (fun u v => wireSupSAt src dst c u v (wireSupTo src dst c bIn)) = bIn
  rw [hg]
  exact wireLegMk_wireLegGet S_fn bIn hb

private lemma wireSupTo_from {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src dst : E → V) (c : E → ℕ)
    (s : (e : E) → Fin (c e) → ZMod 2) :
    wireSupTo src dst c (wireSupFrom src dst c s) = s := by
  funext e
  let S_fn : V → V → ℕ := fun u v => ∑ e : E, if src e = u ∧ dst e = v then c e else 0
  let eqv := fiberBitEquiv (fun r => src r = src e ∧ dst r = dst e) c
  have hget : wireLegGet S_fn (wireSupFrom src dst c s) (src e) (dst e) false =
      wireSupSAt src dst c (src e) (dst e) s :=
    wireLegGet_wireLegMk S_fn (fun u v => wireSupSAt src dst c u v s) (src e) (dst e) false
  change eqv _ ⟨e, rfl, rfl⟩ = s e
  rw [hget]
  exact congrFun (eqv.apply_symm_apply (fun e' => s e'.1)) ⟨e, rfl, rfl⟩

/-- Any `Superlinear.AdmissibleWireMetric N.V` satisfies `CompressionBridge.WireAdmissible N d`. -/
theorem wireAdmissible_of_metric (N : Superlinear.CompressionBridge.WireNetworkSpec)
    (d : Superlinear.AdmissibleWireMetric N.V) :
    Superlinear.CompressionBridge.WireAdmissible N d := by
  classical
  let := N.fintypeV
  let := N.decEqV
  let := N.fintypeE
  let := N.decEqE
  let := N.fintypeI
  let := N.decEqI
  intro dem impl
  let := impl.fintypeι
  let := impl.decEqι
  let k : ℕ := Fintype.card impl.ι
  have hk_pos : 0 < k := @Fintype.card_pos impl.ι impl.fintypeι impl.nonemptyι
  let eι : impl.ι ≃ Fin k := Fintype.equivFin impl.ι
  let eW : (N.V × N.V × Bool) ≃ Fin (Fintype.card (N.V × N.V × Bool)) :=
    Fintype.equivFin (N.V × N.V × Bool)
  let D_fn : N.V → N.V → ℕ := fun u v =>
    ∑ i : N.I, if N.demSrc i = u ∧ N.demDst i = v then dem i else 0
  let S_fn : Fin k → N.V → N.V → ℕ := fun j u v =>
    ∑ e : N.E, if N.supSrc e = u ∧ N.supDst e = v then impl.S (eι.symm j) e else 0
  let decodeD := wireDemDecode N dem
  have hdecodeD_eq : ∀ a,
      (decodeD a).1 = (decodeD a).2 ↔
        ∀ u v : N.V,
          (a (eW (u, v, false))).val = (a (eW (u, v, true))).val := by
    intro a
    constructor
    · intro heq u v
      let eqv := fiberBitEquiv (fun r => N.demSrc r = u ∧ N.demDst r = v) dem
      have hcastF : (Superlinear.wireArray D_fn).dim (eW (u, v, false)) = 2 ^ D_fn u v :=
        wireArray_dim_apply D_fn u v false
      have hcastT : (Superlinear.wireArray D_fn).dim (eW (u, v, true)) = 2 ^ D_fn u v :=
        wireArray_dim_apply D_fn u v true
      have hinj : eqv (Fin.cast hcastF (a (eW (u, v, false)))) =
          eqv (Fin.cast hcastT (a (eW (u, v, true)))) := by
        funext r
        have hr := congrFun heq r.1
        dsimp only [decodeD, wireDemDecode] at hr
        rcases r with ⟨r, hr_u, hr_v⟩
        subst hr_u; subst hr_v
        exact hr
      have hval := congrArg Fin.val (eqv.injective hinj)
      simpa using hval
    · intro heq
      funext i
      have hft : (Fin.cast (wireArray_dim_apply D_fn (N.demSrc i) (N.demDst i) false)
            (a (eW (N.demSrc i, N.demDst i, false)))) =
          Fin.cast (wireArray_dim_apply D_fn (N.demSrc i) (N.demDst i) true)
            (a (eW (N.demSrc i, N.demDst i, true))) :=
        Fin.ext (heq (N.demSrc i) (N.demDst i))
      dsimp only [decodeD, wireDemDecode]
      rw [hft]
  let e_sum : Fin k →
      ((l : Fin (Superlinear.wireArray D_fn).numLegs) →
        Fin ((Superlinear.wireArray D_fn).dim l)) → ZMod 2 := fun j a =>
    ∑ s : ((e : N.E) → Fin (impl.S (eι.symm j) e) → ZMod 2),
      ∏ y : N.V, impl.F (eι.symm j) y (decodeD a)
        (Superlinear.CompressionBridge.sharedSup s)
  have himpl_w : Superlinear.IsWireImpl D_fn S_fn := by
    refine ⟨hk_pos, e_sum, fun j => ?_, fun a => ?_⟩
    · let jj := eι.symm j
      let supp : Finset N.V := Finset.univ
      let locMap : (y : N.V) →
          ((l : { l : Fin (Superlinear.wireArray D_fn).numLegs //
              (Superlinear.wireArray D_fn).loc l = y }) →
            Fin ((Superlinear.wireArray D_fn).dim l.1)) →
          ((l : { l : Fin (Superlinear.wireArray (S_fn j)).numLegs //
              (Superlinear.wireArray (S_fn j)).loc l = y }) →
            Fin ((Superlinear.wireArray (S_fn j)).dim l.1)) →
          ZMod 2 := fun y aOut bIn => by
        let u_y : (i : N.I) → Fin (dem i) → ZMod 2 := fun i =>
          if hi : N.demSrc i = y then
            fiberBitEquiv (fun r => N.demSrc r = N.demSrc i ∧ N.demDst r = N.demDst i) dem
              (Fin.cast (wireArray_dim_apply D_fn (N.demSrc i) (N.demDst i) false)
                (aOut ⟨eW (N.demSrc i, N.demDst i, false),
                  (wireArray_loc_false D_fn (N.demSrc i) (N.demDst i)).trans hi⟩))
              ⟨i, rfl, rfl⟩
          else 0
        let w_y : (i : N.I) → Fin (dem i) → ZMod 2 := fun i =>
          if hi : N.demDst i = y then
            fiberBitEquiv (fun r => N.demSrc r = N.demSrc i ∧ N.demDst r = N.demDst i) dem
              (Fin.cast (wireArray_dim_apply D_fn (N.demSrc i) (N.demDst i) true)
                (aOut ⟨eW (N.demSrc i, N.demDst i, true),
                  (wireArray_loc_true D_fn (N.demSrc i) (N.demDst i)).trans hi⟩))
              ⟨i, rfl, rfl⟩
          else 0
        let se_y : Superlinear.CompressionBridge.SupAssign N (impl.S jj) := fun e =>
          (if he : N.supSrc e = y then
            fiberBitEquiv (fun r => N.supSrc r = N.supSrc e ∧ N.supDst r = N.supDst e) (impl.S jj)
              (Fin.cast (wireArray_dim_apply (S_fn j) (N.supSrc e) (N.supDst e) false)
                (bIn ⟨eW (N.supSrc e, N.supDst e, false),
                  (wireArray_loc_false (S_fn j) (N.supSrc e) (N.supDst e)).trans he⟩))
              ⟨e, rfl, rfl⟩
          else 0,
          if he : N.supDst e = y then
            fiberBitEquiv (fun r => N.supSrc r = N.supSrc e ∧ N.supDst r = N.supDst e) (impl.S jj)
              (Fin.cast (wireArray_dim_apply (S_fn j) (N.supSrc e) (N.supDst e) true)
                (bIn ⟨eW (N.supSrc e, N.supDst e, true),
                  (wireArray_loc_true (S_fn j) (N.supSrc e) (N.supDst e)).trans he⟩))
              ⟨e, rfl, rfl⟩
          else 0)
        exact impl.F jj y (u_y, w_y) se_y
      refine ⟨supp, fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _, locMap, fun a => ?_⟩
      have hfilt :
          (∑ bIn : (l : Fin (Superlinear.wireArray (S_fn j)).numLegs) →
              Fin ((Superlinear.wireArray (S_fn j)).dim l),
            (Superlinear.wireArray (S_fn j)).entry bIn *
              ∏ y ∈ supp, locMap y
                (fun l => a l.1) (fun l => bIn l.1)) =
          ∑ bIn ∈ Finset.univ.filter (fun bIn :
              (l : Fin (Superlinear.wireArray (S_fn j)).numLegs) →
                Fin ((Superlinear.wireArray (S_fn j)).dim l) =>
              ∀ u v : N.V,
                (bIn (eW (u, v, false))).val = (bIn (eW (u, v, true))).val),
            ∏ y : N.V, locMap y (fun l => a l.1) (fun l => bIn l.1) := by
        rw [← Finset.sum_filter_of_ne (p := fun bIn :
            (l : Fin (Superlinear.wireArray (S_fn j)).numLegs) →
              Fin ((Superlinear.wireArray (S_fn j)).dim l) =>
            ∀ u v : N.V, (bIn (eW (u, v, false))).val = (bIn (eW (u, v, true))).val)]
        · refine Finset.sum_congr rfl fun bIn hbIn => ?_
          rw [Finset.mem_filter] at hbIn
          have hent : (Superlinear.wireArray (S_fn j)).entry bIn = 1 := by
            dsimp only [Superlinear.wireArray]
            exact if_pos (by simpa [eW] using hbIn.2)
          rw [hent, one_mul]
        · intro bIn _ hne
          contrapose! hne
          rcases hne with ⟨u, v, huv⟩
          have hent0 : (Superlinear.wireArray (S_fn j)).entry bIn = 0 := by
            dsimp only [Superlinear.wireArray]
            refine if_neg fun h => huv ?_
            simpa [eW] using h u v
          rw [hent0, zero_mul]
      rw [hfilt]
      refine Finset.sum_nbij' (wireSupFrom N.supSrc N.supDst (impl.S jj))
        (wireSupTo N.supSrc N.supDst (impl.S jj))
        (fun s _ => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, wireSupFrom_eq N.supSrc N.supDst (impl.S jj) s⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun s _ => wireSupTo_from N.supSrc N.supDst (impl.S jj) s)
        (fun bIn hbIn => wireSupFrom_to N.supSrc N.supDst (impl.S jj) bIn
          (Finset.mem_filter.mp hbIn).2)
        (fun s _ => ?_)
      refine Finset.prod_congr rfl fun y _ => ?_
      dsimp only [locMap]
      have hd1 : impl.F jj y (decodeD a)
            (Superlinear.CompressionBridge.sharedSup s) =
          impl.F jj y
            (fun i => if N.demSrc i = y then (decodeD a).1 i else 0,
             fun i => if N.demDst i = y then (decodeD a).2 i else 0)
            (Superlinear.CompressionBridge.sharedSup s) := by
        apply impl.localDem
        · intro i hi; simp [hi, decodeD, wireDemDecode]
        · intro i hi; simp [hi, decodeD, wireDemDecode]
      rw [hd1]
      apply impl.localSup
      · intro e he
        change s e = if he' : N.supSrc e = y then _ else 0
        rw [dif_pos he]
        exact (congrFun (wireSupTo_from N.supSrc N.supDst (impl.S jj) s) e).symm
      · intro e he
        have htrue := wireSupFrom_eq N.supSrc N.supDst (impl.S jj) s (N.supSrc e) (N.supDst e)
        have hcast_eq :
            Fin.cast (wireArray_dim_apply (S_fn j) (N.supSrc e) (N.supDst e) true)
              (wireSupFrom N.supSrc N.supDst (impl.S jj) s
                (eW (N.supSrc e, N.supDst e, true))) =
            Fin.cast (wireArray_dim_apply (S_fn j) (N.supSrc e) (N.supDst e) false)
              (wireSupFrom N.supSrc N.supDst (impl.S jj) s
                (eW (N.supSrc e, N.supDst e, false))) :=
          Fin.ext htrue.symm
        change s e = if he' : N.supDst e = y then _ else 0
        rw [dif_pos he, hcast_eq]
        exact (congrFun (wireSupTo_from N.supSrc N.supDst (impl.S jj) s) e).symm
    · have hentry : (Superlinear.wireArray D_fn).entry a =
          Superlinear.CompressionBridge.demEqProd N dem (decodeD a).1 (decodeD a).2 := by
        unfold Superlinear.CompressionBridge.demEqProd
        by_cases hdec : (decodeD a).1 = (decodeD a).2
        · have heq_val : ∀ u v : N.V,
              (a (eW (u, v, false))).val = (a (eW (u, v, true))).val :=
            (hdecodeD_eq a).mp hdec
          have h1 : (Superlinear.wireArray D_fn).entry a = 1 := by
            dsimp only [Superlinear.wireArray]
            exact if_pos (by simpa [eW] using heq_val)
          have h2 : (∏ i : N.I, if (decodeD a).1 i = (decodeD a).2 i then (1 : ZMod 2) else 0) =
              1 := Finset.prod_eq_one fun i _ => by rw [if_pos (congrFun hdec i)]
          rw [h1, h2]
        · have hne_val : ¬ ∀ u v : N.V,
              (a (eW (u, v, false))).val = (a (eW (u, v, true))).val :=
            fun h => hdec ((hdecodeD_eq a).mpr h)
          have h1 : (Superlinear.wireArray D_fn).entry a = 0 := by
            dsimp only [Superlinear.wireArray]
            exact if_neg (by simpa [eW] using hne_val)
          have hex : ∃ i : N.I, (decodeD a).1 i ≠ (decodeD a).2 i := by
            by_contra hall
            push Not at hall
            exact hdec (funext hall)
          obtain ⟨i₀, hi₀⟩ := hex
          have h2 : (∏ i : N.I, if (decodeD a).1 i = (decodeD a).2 i then (1 : ZMod 2) else 0) =
              0 := Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [if_neg hi₀])
          rw [h1, h2]
      rw [hentry, impl.exact (decodeD a).1 (decodeD a).2]
      exact (Fintype.sum_equiv eι.symm _ _ fun _ => rfl).symm
  have hadm := d.wire_admissible D_fn k S_fn himpl_w
  rw [wireDot_eq_sum_pairs d.distMat N.demSrc N.demDst dem] at hadm
  have hS_eq : (∑ j : Fin k, (2 : ℝ) ^ wireDot d.distMat (S_fn j)) =
      ∑ j : impl.ι, (2 : ℝ) ^
        ∑ e : N.E, (impl.S j e : ℝ) * d.distMat (N.supSrc e) (N.supDst e) := by
    refine Fintype.sum_equiv eι.symm _ _ fun j => ?_
    congr 1
    exact wireDot_eq_sum_pairs d.distMat N.supSrc N.supDst (impl.S (eι.symm j))
  rwa [hS_eq] at hadm

@[reducible]
private noncomputable def supplyGraphOfSpec
    (N : Superlinear.CompressionBridge.WireNetworkSpec) (w : N.E → ℝ)
    (hw : ∀ e : N.E, 0 ≤ w e) : SupplyGraph N.V :=
  letI := N.fintypeV
  letI := N.decEqV
  letI := N.fintypeE
  letI := N.decEqE
  { E := N.E
    fintypeE := N.fintypeE
    decEqE := N.decEqE
    ends := fun e => s(N.supSrc e, N.supDst e)
    price := w
    price_nonneg := hw
    connected := fun u v => by
      classical
      let R : N.V → N.V → Prop := Relation.ReflTransGen (fun a b =>
        ∃ e : N.E, a ∈ s(N.supSrc e, N.supDst e) ∧ b ∈ s(N.supSrc e, N.supDst e))
      let S : Finset N.V := Finset.univ.filter (fun z => R u z)
      by_contra hnu
      have hS_ne : S.Nonempty :=
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩⟩
      have hS_nu : S ≠ Finset.univ := fun h => by
        have hv : v ∈ S := h ▸ Finset.mem_univ v
        exact hnu (Finset.mem_filter.mp hv).2
      obtain ⟨e, ⟨hs, hd⟩ | ⟨hd, hs⟩⟩ := N.connected S hS_ne hS_nu
      · have hRs : R u (N.supSrc e) := (Finset.mem_filter.mp hs).2
        have hRd : R u (N.supDst e) := Relation.ReflTransGen.tail hRs
          ⟨e, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
        exact hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRd⟩)
      · have hRd : R u (N.supDst e) := (Finset.mem_filter.mp hd).2
        have hRs : R u (N.supSrc e) := Relation.ReflTransGen.tail hRd
          ⟨e, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
        exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRs⟩) }

private noncomputable def wireImplToCompression
    (N : Superlinear.CompressionBridge.WireNetworkSpec) (w : N.E → ℝ)
    (hw : ∀ e : N.E, 0 ≤ w e) (dem : N.I → ℕ)
    (I : WireImpl (supplyGraphOfSpec N w hw) (fun p : WirePair N.V =>
      ∑ i : N.I, if s(N.demSrc i, N.demDst i) = p.1 then dem i else 0)) :
    Superlinear.CompressionBridge.WireImpl N dem :=
  letI := N.fintypeV
  letI := N.decEqV
  letI := N.fintypeE
  letI := N.decEqE
  letI := N.fintypeI
  letI := N.decEqI
  let G := supplyGraphOfSpec N w hw
  let D : WirePair N.V → ℕ := fun p =>
    ∑ i : N.I, if s(N.demSrc i, N.demDst i) = p.1 then dem i else 0
  let halfDem (v : N.V) (u wv : (i : N.I) → Fin (dem i) → ZMod 2) (i : N.I) :
      Fin (dem i) → ZMod 2 :=
    if N.demSrc i = v then u i else if N.demDst i = v then wv i else 0
  let xdemOf (v : N.V) (u wv : (i : N.I) → Fin (dem i) → ZMod 2) : LocalDem N.V D v :=
    fun p _ =>
      (fiberBitEquiv (fun i => s(N.demSrc i, N.demDst i) = p.1) dem).symm
        (fun i => halfDem v u wv i.1)
  let xsupOf (j : Fin I.k) (v : N.V)
      (se : Superlinear.CompressionBridge.SupAssign N (I.terms j).sup) :
      (e : G.E) → v ∈ G.ends e → Fin (2 ^ (I.terms j).sup e) := fun e _ =>
    (bitVecEquiv ((I.terms j).sup e)).symm (if N.supSrc e = v then (se e).1 else (se e).2)
  let selfCheck (v : N.V) (u wv : (i : N.I) → Fin (dem i) → ZMod 2) : ZMod 2 :=
    ∏ i : N.I, if N.demSrc i = v ∧ N.demDst i = v then (if u i = wv i then 1 else 0) else 1
  { ι := Fin I.k
    nonemptyι := ⟨⟨0, I.k_pos⟩⟩
    fintypeι := inferInstance
    decEqι := inferInstance
    S := fun j e => (I.terms j).sup e
    F := fun j v de se =>
      selfCheck v de.1 de.2 * (I.terms j).localMap v (xdemOf v de.1 de.2) (xsupOf j v se)
    localDem := fun j v u₁ w₁ u₂ w₂ se hu hw_eq => by
      dsimp only
      have hsc : selfCheck v u₁ w₁ = selfCheck v u₂ w₂ := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases h : N.demSrc i = v ∧ N.demDst i = v
        · simp [h, hu i h.1, hw_eq i h.2]
        · simp [h]
      have hxd : xdemOf v u₁ w₁ = xdemOf v u₂ w₂ := by
        funext p _
        refine congrArg (fiberBitEquiv _ dem).symm (funext fun i => ?_)
        dsimp only [halfDem]
        by_cases h1 : N.demSrc i.1 = v
        · simp [h1, hu i.1 h1]
        · by_cases h2 : N.demDst i.1 = v
          · simp [h1, h2, hw_eq i.1 h2]
          · simp [h1, h2]
      rw [hsc, hxd]
    localSup := fun j v de s₁ s₂ hs hd => by
      refine congrArg
        (fun z => selfCheck v de.1 de.2 * (I.terms j).localMap v (xdemOf v de.1 de.2) z)
        (funext fun e => funext fun he => ?_)
      refine congrArg (bitVecEquiv ((I.terms j).sup e)).symm ?_
      by_cases hsrc : N.supSrc e = v
      · rw [if_pos hsrc, if_pos hsrc, hs e hsrc]
      · rw [if_neg hsrc, if_neg hsrc]
        have hdst : N.supDst e = v := by
          rcases Sym2.mem_iff.mp he with h | h
          · exact absurd h.symm hsrc
          · exact h.symm
        exact hd e hdst
    exact := fun u wv => by
      classical
      by_cases hself : ∀ i : N.I, N.demSrc i = N.demDst i → u i = wv i
      · have hsc_one : ∀ v : N.V, selfCheck v u wv = 1 := fun v =>
          Finset.prod_eq_one fun i _ => by
            by_cases h : N.demSrc i = v ∧ N.demDst i = v
            · simp [h, hself i (h.1.trans h.2.symm)]
            · simp [h]
        let xAssign : DemAssign N.V D := fun p v hv => xdemOf v u wv p hv
        have hsum_eq : ∀ j : Fin I.k,
            (∑ s : ((e : N.E) → Fin ((I.terms j).sup e) → ZMod 2),
              ∏ v : N.V,
                selfCheck v u wv *
                  (I.terms j).localMap v (xdemOf v u wv)
                    (xsupOf j v (Superlinear.CompressionBridge.sharedSup s))) =
            (I.terms j).eval xAssign := by
          intro j
          unfold WireTerm.eval
          let eSup : ((e : N.E) → Fin ((I.terms j).sup e) → ZMod 2) ≃
              ((e : G.E) → Fin (2 ^ (I.terms j).sup e)) :=
            Equiv.piCongrRight fun e => (bitVecEquiv ((I.terms j).sup e)).symm
          refine Fintype.sum_equiv eSup _ _ fun s => ?_
          refine Finset.prod_congr rfl fun v _ => ?_
          rw [hsc_one v, one_mul]
          congr 1
          funext e he
          dsimp only [xsupOf, Superlinear.CompressionBridge.sharedSup, eSup]
          split_ifs <;> rfl
        simp_rw [hsum_eq]
        rw [I.correct xAssign]
        unfold wireArray Superlinear.CompressionBridge.demEqProd
        have hiff : (∀ (p : WirePair N.V) (u₁ u₂ : N.V) (hu₁ : u₁ ∈ p.1) (hu₂ : u₂ ∈ p.1),
            xAssign p u₁ hu₁ = xAssign p u₂ hu₂) ↔ u = wv := by
          constructor
          · intro hx
            funext i
            by_cases hdiag : N.demSrc i = N.demDst i
            · exact hself i hdiag
            · let p : WirePair N.V := mkWirePair hdiag
              have hx' := hx p (N.demSrc i) (N.demDst i)
                (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
              let eqv := fiberBitEquiv (fun r => s(N.demSrc r, N.demDst r) = p.1) dem
              have hinj := eqv.symm.injective hx'
              have hi := congrFun hinj ⟨i, rfl⟩
              dsimp only [halfDem] at hi
              rw [if_pos rfl, if_neg hdiag, if_pos rfl] at hi
              exact hi
          · intro heq p u₁ u₂ hu₁ hu₂
            subst heq
            dsimp only [xAssign, xdemOf]
            congr 1
            funext i
            have hne : N.demSrc i.1 ≠ N.demDst i.1 := fun he =>
              p.2 (i.2 ▸ he ▸ Sym2.mk_isDiag_iff.mpr rfl)
            have h1 : halfDem u₁ u u i.1 = u i.1 := by
              dsimp only [halfDem]
              rcases Sym2.mem_iff.mp (i.2.symm ▸ hu₁) with h | h
              · rw [if_pos h.symm]
              · rw [if_neg (fun h' => hne (h'.trans h)), if_pos h.symm]
            have h2 : halfDem u₂ u u i.1 = u i.1 := by
              dsimp only [halfDem]
              rcases Sym2.mem_iff.mp (i.2.symm ▸ hu₂) with h | h
              · rw [if_pos h.symm]
              · rw [if_neg (fun h' => hne (h'.trans h)), if_pos h.symm]
            rw [h1, h2]
        by_cases huw : u = wv
        · have h1 : (∏ i : N.I, if u i = wv i then (1 : ZMod 2) else 0) = 1 :=
            Finset.prod_eq_one fun i _ => by rw [if_pos (congrFun huw i)]
          rw [h1, if_pos (hiff.mpr huw)]
        · have h0 : (∏ i : N.I, if u i = wv i then (1 : ZMod 2) else 0) = 0 := by
            have hex : ∃ i, u i ≠ wv i := by
              by_contra h
              push Not at h
              exact huw (funext h)
            obtain ⟨i₀, hi₀⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [if_neg hi₀])
          rw [h0, if_neg (mt hiff.mp huw)]
      · push Not at hself
        obtain ⟨i₀, hloop, hne⟩ := hself
        have hlhs : Superlinear.CompressionBridge.demEqProd N dem u wv = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [if_neg hne])
        have hrhs : ∀ (j : Fin I.k) (s : ((e : N.E) → Fin ((I.terms j).sup e) → ZMod 2)),
            (∏ v : N.V,
              selfCheck v u wv *
                (I.terms j).localMap v (xdemOf v u wv)
                  (xsupOf j v (Superlinear.CompressionBridge.sharedSup s))) = 0 := by
          intro j s
          refine Finset.prod_eq_zero (Finset.mem_univ (N.demSrc i₀)) ?_
          have hsc0 : selfCheck (N.demSrc i₀) u wv = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hloop, hne])
          rw [hsc0, zero_mul]
        rw [hlhs]
        symm
        exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => hrhs j s }

/-- Full `Superlinear.CompressionBridge.WireGeometryAssumptions N` for any `WireNetworkSpec`. -/
theorem wireGeometryAssumptions_proved (N : Superlinear.CompressionBridge.WireNetworkSpec) :
    Superlinear.CompressionBridge.WireGeometryAssumptions N := by
  refine Superlinear.CompressionBridge.wireGeometryAssumptions_of_bridge geometryBridgeProp_proved
    fun w x hw hw_sum hx => ?_
  classical
  let := N.fintypeV
  let := N.decEqV
  let := N.fintypeE
  let := N.decEqE
  let := N.fintypeI
  let := N.decEqI
  let G := supplyGraphOfSpec N w hw
  let xPair : WirePair N.V → ℝ := fun p =>
    ∑ i : N.I, if s(N.demSrc i, N.demDst i) = p.1 then x i else 0
  have hxPair : ∀ p : WirePair N.V, 0 ≤ xPair p := fun p =>
    Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hx i; exact le_rfl]
  obtain ⟨d_pair, hd_mem, hd_adm, hd_eq⟩ := dual_claim G xPair hxPair
  let d : Superlinear.AdmissibleWireMetric N.V := admissibleWireMetricOfCost d_pair hd_adm
  refine ⟨d, wireAdmissible_of_metric N d, fun e => ?_, fun ε hε => ?_⟩
  · by_cases hne : N.supSrc e = N.supDst e
    · change pairDistMatrix d_pair (N.supSrc e) (N.supDst e) ≤ w e
      rw [hne, pairDistMatrix_diag]
      exact hw e
    · change pairDistMatrix d_pair (N.supSrc e) (N.supDst e) ≤ w e
      rw [pairDistMatrix, dif_neg hne]
      exact dualPolyhedron_edge_le G hd_mem e hne rfl
  · have hsum_d : (∑ i : N.I, x i * d.distMat (N.demSrc i) (N.demDst i)) = feketeCost G xPair := by
      rw [← hd_eq]
      have hterm : ∀ p : WirePair N.V, d_pair p * xPair p =
          ∑ i : N.I, if s(N.demSrc i, N.demDst i) = p.1 then
            x i * d.distMat (N.demSrc i) (N.demDst i) else 0 := by
        intro p
        dsimp only [xPair]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with he
        · have hne : N.demSrc i ≠ N.demDst i := fun h =>
            p.2 (he ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
          have hpair : mkWirePair hne = p := Subtype.ext he
          change d_pair p * x i = x i * pairDistMatrix d_pair (N.demSrc i) (N.demDst i)
          rw [pairDistMatrix, dif_neg hne, hpair, mul_comm]
        · rw [mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hdiag : N.demSrc i = N.demDst i
      · have hzero : ∀ p : WirePair N.V, s(N.demSrc i, N.demDst i) ≠ p.1 := fun p he =>
          p.2 (he ▸ hdiag ▸ Sym2.mk_isDiag_iff.mpr rfl)
        simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
        rw [hdiag, d.diag_zero, mul_zero]
      · let pi : WirePair N.V := mkWirePair hdiag
        rw [Finset.sum_eq_single pi]
        · split_ifs with h
          · rfl
          · exact absurd rfl h
        · intro p _ hp
          rw [if_neg fun he => hp (Subtype.ext he.symm)]
        · intro h; exact absurd (Finset.mem_univ pi) h
    let nI : ℕ := Fintype.card N.I
    let ones : WirePair N.V → ℕ := fun _ => nI
    have htend := Metric.tendsto_atTop.mp (feketeCost_tendsto G xPair) (ε / 3)
      (div_pos hε (by norm_num))
    obtain ⟨m₁, hm₁⟩ := htend
    let m₂ : ℕ := max 1 (Nat.ceil (3 * (optimalCost G ones + 1) / ε) + 1)
    let m₀ : ℕ := max m₁ m₂
    refine ⟨m₀, fun m hm => ?_⟩
    have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : m₂ ≤ m := le_trans (le_max_right _ _) hm
    have hm_pos_nat : 0 < m := lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one
      (le_max_left _ _)) hm2
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
    let dem : N.I → ℕ := fun i => Nat.ceil ((m : ℝ) * x i)
    let D : WirePair N.V → ℕ := fun p =>
      ∑ i : N.I, if s(N.demSrc i, N.demDst i) = p.1 then dem i else 0
    have hD_le : ∀ p : WirePair N.V,
        D p ≤ Nat.ceil ((m : ℝ) * xPair p) + ones p := by
      intro p
      have hreal : (D p : ℝ) ≤ ((Nat.ceil ((m : ℝ) * xPair p) + ones p : ℕ) : ℝ) := by
        have hstep1 : (D p : ℝ) = ∑ i : N.I,
            if s(N.demSrc i, N.demDst i) = p.1 then (dem i : ℝ) else 0 := by
          dsimp only [D]
          push_cast
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
        have hstep2 : (∑ i : N.I,
            if s(N.demSrc i, N.demDst i) = p.1 then (dem i : ℝ) else 0) ≤
            ∑ i : N.I, if s(N.demSrc i, N.demDst i) = p.1 then (m : ℝ) * x i + 1 else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact le_of_lt (Nat.ceil_lt_add_one (mul_nonneg hm_pos.le (hx i)))
          · exact le_rfl
        have hstep3 : (∑ i : N.I,
            if s(N.demSrc i, N.demDst i) = p.1 then (m : ℝ) * x i + 1 else 0) ≤
            (m : ℝ) * xPair p + (nI : ℝ) := by
          have hsplit : (∑ i : N.I,
              if s(N.demSrc i, N.demDst i) = p.1 then (m : ℝ) * x i + 1 else 0) =
              (m : ℝ) * xPair p +
                ∑ i : N.I, if s(N.demSrc i, N.demDst i) = p.1 then (1 : ℝ) else 0 := by
            dsimp only [xPair]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          rw [hsplit]
          refine add_le_add le_rfl ?_
          have hle1 : (∑ i : N.I, if s(N.demSrc i, N.demDst i) = p.1 then (1 : ℝ) else 0) ≤
              ∑ _i : N.I, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
          simpa [nI] using hle1
        have hceil := Nat.le_ceil ((m : ℝ) * xPair p)
        push_cast
        linarith
      exact_mod_cast hreal
    have hopt_le : optimalCost G D ≤
        optimalCost G (fun p => Nat.ceil ((m : ℝ) * xPair p)) + optimalCost G ones :=
      le_trans (optimalCost_mono G hD_le) (optimalCost_subadd G _ ones)
    have hm1_bound : optimalCost G (fun p => Nat.ceil ((m : ℝ) * xPair p)) / (m : ℝ) <
        feketeCost G xPair + ε / 3 := by
      have hposPart : posPart xPair = xPair := funext fun p => max_eq_left (hxPair p)
      have hdist := hm₁ m hm1
      rw [hposPart, Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).2]
    have hm2_bound : optimalCost G ones / (m : ℝ) < ε / 3 := by
      have hm_ge : 3 * (optimalCost G ones + 1) / ε ≤ (m : ℝ) := by
        have h1 : 3 * (optimalCost G ones + 1) / ε ≤
            (Nat.ceil (3 * (optimalCost G ones + 1) / ε) + 1 : ℕ) := by
          push_cast; linarith [Nat.le_ceil (3 * (optimalCost G ones + 1) / ε)]
        have h2 : Nat.ceil (3 * (optimalCost G ones + 1) / ε) + 1 ≤ m :=
          le_trans (le_max_right _ _) hm2
        exact le_trans h1 (by exact_mod_cast h2)
      have hmul : 3 * (optimalCost G ones + 1) ≤ (m : ℝ) * ε :=
        (div_le_iff₀ hε).mp hm_ge
      rw [div_lt_iff₀ hm_pos]
      linarith
    have hopt_m : optimalCost G D < (m : ℝ) * (feketeCost G xPair + 2 * ε / 3) := by
      have h1 : optimalCost G (fun p => Nat.ceil ((m : ℝ) * xPair p)) <
          (feketeCost G xPair + ε / 3) * (m : ℝ) := (div_lt_iff₀ hm_pos).mp hm1_bound
      have h2 : optimalCost G ones < (ε / 3) * (m : ℝ) := (div_lt_iff₀ hm_pos).mp hm2_bound
      rw [mul_comm] at h1 h2
      linarith
    have hlt_inf : optimalCost G D < optimalCost G D + (m : ℝ) * (ε / 3) := by
      have : 0 < (m : ℝ) * (ε / 3) := mul_pos hm_pos (div_pos hε (by norm_num))
      linarith
    obtain ⟨c, ⟨I, rfl⟩, hc⟩ := exists_lt_of_csInf_lt (optimalCost_nonempty G D) hlt_inf
    let impl := wireImplToCompression N w hw dem I
    refine ⟨dem, impl, fun i => Nat.le_ceil ((m : ℝ) * x i), ?_⟩
    have hcost_eq : Compression.scalarCost w (fun j e => (impl.S j e : ℝ)) = I.cost := by
      unfold Compression.scalarCost Compression.innerProd WireImpl.cost
      simp_rw [hw_sum, div_one]
      rfl
    rw [hcost_eq, hsum_d]
    linarith

end Superlinear.GeometryBridge
