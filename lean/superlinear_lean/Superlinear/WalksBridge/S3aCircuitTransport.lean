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

public import Superlinear.WalksBridge.S1S5ComparisonFamily

/-!
# `walks.md` §3 part (a): circuit transport, eqs. `(12)`–`(14)`

Starting from a `B_2` circuit for `ShiftTableTest k t b M`, we trim it (`trimB2Circuit`), attach the
bank chain (`chainFactorGraph`), and pass to the subdivided + matched graph `G₂`
(`walks_s2_subdivided_poincare`). Then:

- Part 0: edge sites of `G₂` (`s3a_subEdgeEquiv`, `s3a_E`) and the triangle/kernel identity.
- Part 1: block sites `s3a_blockSite`, the placement `s3a_loc` of the circuit's input legs, and the
  triangle sums `s3a_tau`, `s3a_sqp` on `G₂`.
- Part 2: `walks.md` (13), `s3a_circuit_price_upper`: price `≤ (M + 15 b √(N M)) √E_H`.
- Part 3: `walks.md` (14) for a fixed shift, `s3a_circuit_price_lower`, via pinned table and shift
  bits and the local image `s3a_isLocalImage_of_legFun`.
- Part 4: the interface theorem `s3a_shift_averaged_bound` (shift averaging, (12), Poincaré).
-/

@[expose] public section

namespace Superlinear.WalksBridge

/-! ## Part 0: edge sites of the subdivided + matched graph `G₂` -/

section S3aG2

variable (G₁ : CubicLeafGraph) {D₀ : ℕ} (edgeOf : Fin D₀ → Fin G₁.numEdges)
  (hinj : Function.Injective edgeOf) (perms : Fin 16 → Equiv.Perm (Fin D₀))

/-- Half-edge to `(edge, endpoint)` equivalence for `subdivideMatchGraph G₁ edgeOf hinj perms`. -/
noncomputable def s3a_subEdgeEquiv :
    SubHalf G₁ D₀ ≃ Fin (subdivideMatchGraph G₁ edgeOf hinj perms).numEdges × Bool :=
  let G := subdivideMatchGraph G₁ edgeOf hinj perms
  let vMap : (Σ v : SubVert G₁ D₀, Fin (if subIsThree G₁ D₀ v then 3 else 1)) ≃
      Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1) :=
    { toFun := fun h =>
        ⟨Fintype.equivFin (SubVert G₁ D₀) h.1, Fin.cast
          (congrArg (fun u => if subIsThree G₁ D₀ u = true then 3 else 1)
            ((Fintype.equivFin (SubVert G₁ D₀)).symm_apply_apply h.1).symm) h.2⟩
      invFun := fun p => ⟨(Fintype.equivFin (SubVert G₁ D₀)).symm p.1, p.2⟩
      left_inv := fun h =>
        sigma_fin_ext (d := fun u => if subIsThree G₁ D₀ u = true then 3 else 1)
          ((Fintype.equivFin (SubVert G₁ D₀)).symm_apply_apply h.1) rfl
      right_inv := fun p =>
        sigma_fin_ext (d := fun u => if G.isThree u = true then 3 else 1)
          ((Fintype.equivFin (SubVert G₁ D₀)).apply_symm_apply p.1) rfl }
  ((subHalfEquiv G₁ D₀).trans vMap).trans G.epEquiv.symm

/-- The `G₂` edge site carrying a half-edge `x : SubHalf G₁ D₀`. -/
noncomputable def s3a_E (x : SubHalf G₁ D₀) :
    Fin (subdivideMatchGraph G₁ edgeOf hinj perms).numEdges :=
  (s3a_subEdgeEquiv G₁ edgeOf hinj perms x).1

/-- Port `k` of a 3-valent vertex `v` of `G₂`, as a `SubHalf`. -/
def s3a_port (v : SubVert G₁ D₀) (hv : subIsThree G₁ D₀ v = true) (k : Fin 3) :
    SubHalf G₁ D₀ :=
  (subHalfEquiv G₁ D₀).symm ⟨v, Fin.cast (by simp [hv]) k⟩

lemma s3a_subEdgeEquiv_opp (x : SubHalf G₁ D₀) :
    s3a_subEdgeEquiv G₁ edgeOf hinj perms (subOpp G₁ edgeOf perms x) =
      ((s3a_subEdgeEquiv G₁ edgeOf hinj perms x).1,
        !(s3a_subEdgeEquiv G₁ edgeOf hinj perms x).2) := by
  let Φ := s3a_subEdgeEquiv G₁ edgeOf hinj perms
  have hI : Function.Involutive (subHalfOpp G₁ edgeOf perms) := fun h => by
    unfold subHalfOpp
    rw [Equiv.symm_apply_apply, subOpp_invol G₁ edgeOf perms hinj _, Equiv.apply_symm_apply]
  have hN : ∀ h, subHalfOpp G₁ edgeOf perms h ≠ h := fun h heq => by
    have h2 := congrArg (subHalfEquiv G₁ D₀).symm heq
    unfold subHalfOpp at h2
    rw [Equiv.symm_apply_apply] at h2
    exact subOpp_ne G₁ edgeOf perms _ h2
  let e := (Φ x).1
  have hsym : ∀ b : Bool, Φ (Φ.symm (e, b)) = (e, b) := fun b => Φ.apply_symm_apply (e, b)
  have hopp_e : Φ.symm (e, true) = subOpp G₁ edgeOf perms (Φ.symm (e, false)) := by
    let fE := CubicLeafGraph.ofInvEquiv (subIsThree G₁ D₀) (subHalfOpp G₁ edgeOf perms) hI hN
    let eV := Fintype.equivFin (SubVert G₁ D₀)
    have hraw : (⟨eV.symm (fE (e, true)).1, Fin.cast rfl (fE (e, true)).2⟩ :
          Σ v : SubVert G₁ D₀, Fin (if subIsThree G₁ D₀ v then 3 else 1)) =
        subHalfOpp G₁ edgeOf perms ⟨eV.symm (fE (e, false)).1,
          Fin.cast rfl (fE (e, false)).2⟩ :=
      CubicLeafGraph.ofInvEquiv_symm_true (subIsThree G₁ D₀) (subHalfOpp G₁ edgeOf perms) hI hN e
    have h2 := congrArg (subHalfEquiv G₁ D₀).symm hraw
    unfold subHalfOpp at h2
    rw [Equiv.symm_apply_apply] at h2
    exact h2
  change Φ (subOpp G₁ edgeOf perms x) = (e, !(Φ x).2)
  cases hb : (Φ x).2
  · have hh : x = Φ.symm (e, false) := by
      apply Φ.injective
      rw [hsym false]; exact Prod.ext rfl hb
    rw [hh, ← hopp_e, hsym true]; rfl
  · have hh : x = Φ.symm (e, true) := by
      apply Φ.injective
      rw [hsym true]; exact Prod.ext rfl hb
    rw [hh, hopp_e, subOpp_invol G₁ edgeOf perms hinj, hsym false]; rfl

lemma s3a_g2_E_opp (x : SubHalf G₁ D₀) :
    s3a_E G₁ edgeOf hinj perms (subOpp G₁ edgeOf perms x) = s3a_E G₁ edgeOf hinj perms x := by
  unfold s3a_E
  rw [s3a_subEdgeEquiv_opp]

lemma s3a_E_eq_iff (x x' : SubHalf G₁ D₀) :
    s3a_E G₁ edgeOf hinj perms x = s3a_E G₁ edgeOf hinj perms x' ↔
      x' = x ∨ x' = subOpp G₁ edgeOf perms x := by
  let Φ := s3a_subEdgeEquiv G₁ edgeOf hinj perms
  change (Φ x).1 = (Φ x').1 ↔ _
  constructor
  · intro h
    by_cases hb : (Φ x').2 = (Φ x).2
    · left; exact Φ.injective (Prod.ext h.symm hb)
    · right
      apply Φ.injective
      rw [s3a_subEdgeEquiv_opp]
      exact Prod.ext h.symm (Bool.eq_not_iff.mpr hb)
  · rintro (rfl | rfl)
    · rfl
    · exact (congrArg Prod.fst (s3a_subEdgeEquiv_opp G₁ edgeOf hinj perms x)).symm

lemma s3a_E_plain (e : Fin G₁.numEdges) (he : ∀ r, edgeOf r ≠ e) :
    s3a_E G₁ edgeOf hinj perms (Sum.inl (G₁.ep e false)) =
      s3a_E G₁ edgeOf hinj perms (Sum.inl (G₁.ep e true)) := by
  have h : subOpp G₁ edgeOf perms (Sum.inl (G₁.ep e false)) = Sum.inl (G₁.ep e true) := by
    rw [subOpp_inl, sub_epEquiv_symm_ep, subInlOpp_none G₁ edgeOf (invEdge_eq_none.mpr he)]
    rfl
  rw [← h, s3a_g2_E_opp]

lemma s3a_E_chain_start (r : Fin D₀) :
    s3a_E G₁ edgeOf hinj perms (Sum.inl (G₁.ep (edgeOf r) false)) =
      s3a_E G₁ edgeOf hinj perms (Sum.inr (r, 0, 0)) := by
  have h : subOpp G₁ edgeOf perms (Sum.inr (r, 0, 0)) = Sum.inl (G₁.ep (edgeOf r) false) :=
    sco_k0_j0 G₁ edgeOf perms r 0 0 rfl rfl
  rw [← h, s3a_g2_E_opp]

lemma s3a_E_chain_step (r : Fin D₀) (j : ℕ) (hj : j + 1 < 32) :
    s3a_E G₁ edgeOf hinj perms (Sum.inr (r, ⟨j, by omega⟩, 1)) =
      s3a_E G₁ edgeOf hinj perms (Sum.inr (r, ⟨j + 1, hj⟩, 0)) := by
  have h : subOpp G₁ edgeOf perms (Sum.inr (r, ⟨j, by omega⟩, 1)) =
      Sum.inr (r, ⟨j + 1, hj⟩, 0) :=
    sco_k1 G₁ edgeOf perms r ⟨j, by omega⟩ 1 rfl (by change j ≠ 31; omega)
  rw [← h, s3a_g2_E_opp]

lemma s3a_E_chain_end (r : Fin D₀) :
    s3a_E G₁ edgeOf hinj perms (Sum.inr (r, 31, 1)) =
      s3a_E G₁ edgeOf hinj perms (Sum.inl (G₁.ep (edgeOf r) true)) := by
  have h : subOpp G₁ edgeOf perms (Sum.inr (r, 31, 1)) = Sum.inl (G₁.ep (edgeOf r) true) :=
    sco_k1_j31 G₁ edgeOf perms r 31 1 rfl rfl
  rw [← h, s3a_g2_E_opp]

/-- Triangle/kernel identity on any `CubicLeafGraph`, for any symmetric `F` vanishing on the
diagonal. -/
theorem s3a_sum_tri_kernel (G : CubicLeafGraph) (F : Fin G.numEdges → Fin G.numEdges → ℝ)
    (hsymm : ∀ e e', F e e' = F e' e) (hdiag : ∀ e, F e e = 0) :
    (∑ v : { v : Fin G.numVerts // G.isThree v = true },
      (1 / 2 : ℝ) * (F (G.epEquiv.symm ⟨v.1, ⟨0, by simp [v.2]⟩⟩).1
          (G.epEquiv.symm ⟨v.1, ⟨1, by simp [v.2]⟩⟩).1 +
        F (G.epEquiv.symm ⟨v.1, ⟨1, by simp [v.2]⟩⟩).1
          (G.epEquiv.symm ⟨v.1, ⟨2, by simp [v.2]⟩⟩).1 +
        F (G.epEquiv.symm ⟨v.1, ⟨2, by simp [v.2]⟩⟩).1
          (G.epEquiv.symm ⟨v.1, ⟨0, by simp [v.2]⟩⟩).1)) =
      ∑ e : Fin G.numEdges, ∑ e' : Fin G.numEdges, G.toDeg4Graph.kernel e e' * F e e' := by
  have hlhs : (∑ e : Fin G.numEdges, ∑ e' : Fin G.numEdges,
        G.toDeg4Graph.kernel e e' * F e e') =
      (1 / 4 : ℝ) * ∑ e : Fin G.numEdges, ∑ p : Bool × Bool,
        F e (G.stepPair e p.1 p.2).1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    have hrow : (∑ e' : Fin G.numEdges, (G.toDeg4Graph.adjCount e e' : ℝ) * F e e') =
        ∑ p : Bool × Bool, F e (G.stepPair e p.1 p.2).1 := by
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun p : Bool × Bool => (G.stepPair e p.1 p.2).1) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun e' _ => ?_)
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
      simp [CubicLeafGraph.toDeg4Graph]
    calc (∑ e' : Fin G.numEdges, G.toDeg4Graph.kernel e e' * F e e')
        = (1 / 4 : ℝ) * ∑ e' : Fin G.numEdges,
            (G.toDeg4Graph.adjCount e e' : ℝ) * F e e' := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun e' _ => ?_)
          simp only [Deg4Graph.kernel]; ring
      _ = (1 / 4 : ℝ) * ∑ p : Bool × Bool, F e (G.stepPair e p.1 p.2).1 := by
          rw [hrow]
  rw [hlhs]
  have hswap : (∑ e : Fin G.numEdges, ∑ p : Bool × Bool, F e (G.stepPair e p.1 p.2).1) =
      ∑ v : Fin G.numVerts, ∑ k : Fin (if G.isThree v then 3 else 1), ∑ dir : Bool,
        F (G.epEquiv.symm ⟨v, k⟩).1 (G.epEquiv.symm (G.stepHalf dir ⟨v, k⟩)).1 := by
    have h0 : (∑ e : Fin G.numEdges, ∑ p : Bool × Bool, F e (G.stepPair e p.1 p.2).1) =
        ∑ x : Fin G.numEdges × Bool × Bool, F x.1 (G.stepPair x.1 x.2.1 x.2.2).1 :=
      (Fintype.sum_prod_type (fun x : Fin G.numEdges × Bool × Bool =>
        F x.1 (G.stepPair x.1 x.2.1 x.2.2).1)).symm
    have h1 : (∑ x : Fin G.numEdges × Bool × Bool, F x.1 (G.stepPair x.1 x.2.1 x.2.2).1) =
        ∑ p : (Fin G.numEdges × Bool) × Bool, F p.1.1 (G.stepPair p.1.1 p.1.2 p.2).1 :=
      Fintype.sum_equiv (Equiv.prodAssoc _ _ _).symm _ _ (fun _ => rfl)
    rw [h0, h1, Fintype.sum_equiv (G.epEquiv.prodCongr (Equiv.refl Bool)) _
      (fun q : (Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1)) × Bool =>
        F (G.epEquiv.symm q.1).1 (G.epEquiv.symm (G.stepHalf q.2 q.1)).1)]
    · rw [Fintype.sum_prod_type, Fintype.sum_sigma]
    · intro ⟨⟨e, b⟩, dir⟩
      dsimp only [CubicLeafGraph.stepPair, Equiv.trans_apply, Equiv.prodCongr_apply,
        Equiv.refl_apply]
      have he1 : (G.epEquiv.symm (G.ep e b)).1 = e :=
        congrArg Prod.fst (G.epEquiv.symm_apply_apply (e, b))
      change F e (G.epEquiv.symm (G.stepHalf dir (G.ep e b))).1 =
        F (G.epEquiv.symm (G.ep e b)).1 (G.epEquiv.symm (G.stepHalf dir (G.ep e b))).1
      rw [he1]
  rw [hswap]
  have hsplit : (∑ v : Fin G.numVerts, ∑ k : Fin (if G.isThree v then 3 else 1), ∑ dir : Bool,
        F (G.epEquiv.symm ⟨v, k⟩).1 (G.epEquiv.symm (G.stepHalf dir ⟨v, k⟩)).1) =
      ∑ v : { v : Fin G.numVerts // G.isThree v = true }, 2 *
        (F (G.epEquiv.symm ⟨v.1, ⟨0, by simp [v.2]⟩⟩).1
            (G.epEquiv.symm ⟨v.1, ⟨1, by simp [v.2]⟩⟩).1 +
          F (G.epEquiv.symm ⟨v.1, ⟨1, by simp [v.2]⟩⟩).1
            (G.epEquiv.symm ⟨v.1, ⟨2, by simp [v.2]⟩⟩).1 +
          F (G.epEquiv.symm ⟨v.1, ⟨2, by simp [v.2]⟩⟩).1
            (G.epEquiv.symm ⟨v.1, ⟨0, by simp [v.2]⟩⟩).1) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun v : Fin G.numVerts => G.isThree v = true)]
    have hzero : (∑ v : { v : Fin G.numVerts // ¬ G.isThree v = true },
        ∑ k : Fin (if G.isThree v.1 then 3 else 1), ∑ dir : Bool,
          F (G.epEquiv.symm ⟨v.1, k⟩).1 (G.epEquiv.symm (G.stepHalf dir ⟨v.1, k⟩)).1) =
        0 := by
      refine Finset.sum_eq_zero (fun ⟨v, hv⟩ _ => Finset.sum_eq_zero (fun k _ =>
        Finset.sum_eq_zero (fun dir _ => ?_)))
      have h3 : G.isThree v = false := Bool.eq_false_iff.mpr hv
      have hs : G.stepHalf dir ⟨v, k⟩ = ⟨v, k⟩ := by
        dsimp only [CubicLeafGraph.stepHalf]
        rw [dif_neg (by simp [h3])]
      rw [hs]
      exact hdiag _
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl (fun ⟨v, hv⟩ _ => ?_)
    have hstep0 : ∀ k : Fin 3, ∀ dir : Bool,
        G.stepHalf dir ⟨v, Fin.cast (by simp [hv]) k⟩ =
          ⟨v, Fin.cast (by simp [hv]) ⟨(k.val + if dir then 2 else 1) % 3,
            Nat.mod_lt _ (by decide)⟩⟩ := by
      intro k dir
      dsimp only [CubicLeafGraph.stepHalf]
      rw [dif_pos hv]
      exact sigma_fin_ext (d := fun u => if G.isThree u then 3 else 1) rfl rfl
    let e0 := (G.epEquiv.symm ⟨v, ⟨0, by simp [hv]⟩⟩).1
    let e1 := (G.epEquiv.symm ⟨v, ⟨1, by simp [hv]⟩⟩).1
    let e2 := (G.epEquiv.symm ⟨v, ⟨2, by simp [hv]⟩⟩).1
    have hk_eq : (∑ k : Fin (if G.isThree v then 3 else 1), ∑ dir : Bool,
        F (G.epEquiv.symm ⟨v, k⟩).1 (G.epEquiv.symm (G.stepHalf dir ⟨v, k⟩)).1) =
        ∑ k : Fin 3, ∑ dir : Bool,
          F (G.epEquiv.symm ⟨v, Fin.cast (by simp [hv]) k⟩).1
            (G.epEquiv.symm (G.stepHalf dir ⟨v, Fin.cast (by simp [hv]) k⟩)).1 := by
      refine Fintype.sum_equiv (Fin.castOrderIso (by simp [hv])).toEquiv _ _ (fun k => rfl)
    have hcast_eq : ∀ k : Fin 3,
        (G.epEquiv.symm ⟨v, Fin.cast (by simp [hv]) k⟩).1 =
          (G.epEquiv.symm ⟨v, ⟨k.val, by simp [hv, k.isLt]⟩⟩).1 :=
      fun _ => rfl
    have hst : ∀ (k : Fin 3) (k' : ℕ) (hk' : k' < 3) (dir : Bool),
        (k.val + (if dir then 2 else 1)) % 3 = k' →
        (G.epEquiv.symm (G.stepHalf dir ⟨v, Fin.cast (by simp [hv]) k⟩)).1 =
          (G.epEquiv.symm ⟨v, ⟨k', by simp [hv, hk']⟩⟩).1 := by
      intro k k' hk' dir hmod
      rw [hstep0 k dir]
      congr 2
      exact sigma_fin_ext (d := fun u => if G.isThree u then 3 else 1) rfl hmod
    rw [hk_eq, Fin.sum_univ_three]
    simp only [Fintype.sum_bool]
    rw [hcast_eq 0, hcast_eq 1, hcast_eq 2]
    rw [hst 0 2 (by decide) true rfl, hst 0 1 (by decide) false rfl,
      hst 1 0 (by decide) true rfl, hst 1 2 (by decide) false rfl,
      hst 2 1 (by decide) true rfl, hst 2 0 (by decide) false rfl]
    change (F e0 e2 + F e0 e1) + (F e1 e0 + F e1 e2) + (F e2 e1 + F e2 e0) =
      2 * (F e0 e1 + F e1 e2 + F e2 e0)
    linarith [hsymm e1 e0, hsymm e2 e0, hsymm e2 e1]
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => by ring)

/-- The same identity on `G₂`, indexed by `SubVert` and `SubHalf` ports. -/
theorem s3a_sub_tri_kernel
    (F : Fin (subdivideMatchGraph G₁ edgeOf hinj perms).numEdges →
      Fin (subdivideMatchGraph G₁ edgeOf hinj perms).numEdges → ℝ)
    (hsymm : ∀ e e', F e e' = F e' e) (hdiag : ∀ e, F e e = 0) :
    (∑ v : { v : SubVert G₁ D₀ // subIsThree G₁ D₀ v = true },
      (1 / 2 : ℝ) *
        (F (s3a_E G₁ edgeOf hinj perms (s3a_port G₁ v.1 v.2 0))
            (s3a_E G₁ edgeOf hinj perms (s3a_port G₁ v.1 v.2 1)) +
          F (s3a_E G₁ edgeOf hinj perms (s3a_port G₁ v.1 v.2 1))
            (s3a_E G₁ edgeOf hinj perms (s3a_port G₁ v.1 v.2 2)) +
          F (s3a_E G₁ edgeOf hinj perms (s3a_port G₁ v.1 v.2 2))
            (s3a_E G₁ edgeOf hinj perms (s3a_port G₁ v.1 v.2 0)))) =
      ∑ e, ∑ e', (subdivideMatchGraph G₁ edgeOf hinj perms).toDeg4Graph.kernel e e' * F e e' := by
  let G := subdivideMatchGraph G₁ edgeOf hinj perms
  rw [← s3a_sum_tri_kernel G F hsymm hdiag]
  let eV := Fintype.equivFin (SubVert G₁ D₀)
  have his3 : ∀ v : SubVert G₁ D₀, G.isThree (eV v) = subIsThree G₁ D₀ v := fun v =>
    congrArg (subIsThree G₁ D₀) (eV.symm_apply_apply v)
  let eV3 : { v : SubVert G₁ D₀ // subIsThree G₁ D₀ v = true } ≃
      { v : Fin G.numVerts // G.isThree v = true } :=
    { toFun := fun v => ⟨eV v.1, by rw [his3]; exact v.2⟩
      invFun := fun v => ⟨eV.symm v.1, by
        have h := v.2
        rw [← eV.apply_symm_apply v.1, his3] at h
        exact h⟩
      left_inv := fun v => Subtype.ext (eV.symm_apply_apply v.1)
      right_inv := fun v => Subtype.ext (eV.apply_symm_apply v.1) }
  refine Fintype.sum_equiv eV3 _ _ (fun ⟨v, hv⟩ => ?_)
  rcases v with v | ⟨r, j⟩ <;> rfl

/-- Kernel-weighted squared distances equal `numEdges * energy`. -/
lemma s3a_kernel_sq_sum_eq {M : ℕ} (G : Deg4Graph M) (T : TestSpace) (y : Fin M → T.Carrier) :
    ∑ e : Fin M, ∑ e' : Fin M,
      G.kernel e e' * (@dist T.Carrier T.cat0.toPseudoMetricSpace.toDist (y e) (y e')) ^ 2 =
      (M : ℝ) * G.energy T y := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  unfold Deg4Graph.energy
  rw [if_neg hM.ne', mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')]

end S3aG2




/-! ### Generic finite-sum helpers -/

lemma s3a_sum_comp_le {α β : Type*} [Fintype α] [Fintype β] (ι : α → β)
    (hι : Function.Injective ι) (g : β → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ a, g (ι a) ≤ ∑ x, g x := by
  classical
  rw [← Finset.sum_image (fun a _ b _ h => hι h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hg x)

lemma s3a_sum_range_mul (f : ℕ → ℝ) (Q b : ℕ) :
    ∑ i ∈ Finset.range (Q * b), f i =
      ∑ q ∈ Finset.range Q, ∑ c ∈ Finset.range b, f (q * b + c) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma s3a_sum_le_sqrt {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, f i ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) :=
  (le_abs_self _).trans (Real.abs_le_sqrt (sq_sum_le_card_mul_sum_sq' s f))

/-! ### Chain-graph and subdivided-graph bookkeeping -/

/-- Port `k` of the bank leaf `i < N` of the chain graph. -/
def s3a_leafHalf {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (i : ℕ) (hi : i < N)
    (k : Fin 3) : ChainHalf TC N :=
  ⟨.inl (.inLeaf ⟨i, lt_of_lt_of_le hi hN⟩), Fin.cast (by simp [chainIsThree, hi]) k⟩

/-- The `G₁` half-edge of a chain half-edge. -/
noncomputable def s3a_g1h {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (hN2 : 2 ≤ N)
    (h : ChainHalf TC N) : G1Half (chainFactorGraph TC N hN hN2) :=
  (chainFactorGraph TC N hN hN2).epEquiv (chainHalfToEdgeEquiv TC N hN hN2 h)

lemma s3a_g1h_eq {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (hN2 : 2 ≤ N)
    (h : ChainHalf TC N) :
    s3a_g1h TC N hN hN2 h = ⟨Fintype.equivFin (ChainVert TC) h.1, Fin.cast
      (congrArg (fun u => if chainIsThree TC N u = true then 3 else 1)
        ((Fintype.equivFin (ChainVert TC)).symm_apply_apply h.1).symm) h.2⟩ :=
  (chainFactorGraph TC N hN hN2).epEquiv.apply_symm_apply _

lemma s3a_g1h_injective {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (hN2 : 2 ≤ N) :
    Function.Injective (s3a_g1h TC N hN hN2) := fun _ _ h =>
  (chainHalfToEdgeEquiv TC N hN hN2).injective
    ((chainFactorGraph TC N hN hN2).epEquiv.injective h)

lemma s3a_g1h_opp {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (hN2 : 2 ≤ N)
    (h : ChainHalf TC N) :
    s3a_g1h TC N hN hN2 (chainOpp TC N hN hN2 h) =
      (chainFactorGraph TC N hN hN2).ep (chainHalfToEdgeEquiv TC N hN hN2 h).1
        (!(chainHalfToEdgeEquiv TC N hN hN2 h).2) := by
  unfold s3a_g1h
  rw [chainHalfToEdgeEquiv_opp]
  rfl

/-- The `G₂` edge site of a chain half-edge. -/
noncomputable def s3a_Phi {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (hN2 : 2 ≤ N)
    {D₀ : ℕ} (edgeOf : Fin D₀ → Fin (chainFactorGraph TC N hN hN2).numEdges)
    (hinj : Function.Injective edgeOf) (perms : Fin 16 → Equiv.Perm (Fin D₀))
    (h : ChainHalf TC N) :
    Fin (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges :=
  s3a_E (chainFactorGraph TC N hN hN2) edgeOf hinj perms (Sum.inl (s3a_g1h TC N hN hN2 h))

lemma s3a_lift_fst {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (h : CircuitHalf TC) :
    ((liftCircuitHalfEquiv TC N h).1).1 = .inl h.1 := by
  rcases h with ⟨v, _⟩
  cases v <;> rfl

lemma s3a_lift_inLeaf {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (i : ℕ)
    (hi : i < N) :
    (liftCircuitHalfEquiv TC N ⟨.inLeaf ⟨i, lt_of_lt_of_le hi hN⟩, 0⟩).1 =
      s3a_leafHalf TC N hN i hi 0 := rfl

lemma s3a_circuitOpp_inLeaf {n₀ : ℕ} (TC : TrimCircuit n₀) (i : Fin n₀) (j : Fin n₀) :
    (circuitOpp TC ⟨.inLeaf i, 0⟩).1 ≠ .inLeaf j := by
  change (circuitWireFirst TC _).1 ≠ _
  unfold circuitWireFirst circuitWireSlot
  split_ifs <;> simp

lemma s3a_chainOpp_leaf0 {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (hN2 : 2 ≤ N)
    (i : ℕ) (hi : i < N) :
    (chainOpp TC N hN hN2 (s3a_leafHalf TC N hN i hi 0)).1 =
      .inl (circuitOpp TC ⟨.inLeaf ⟨i, lt_of_lt_of_le hi hN⟩, 0⟩).1 := by
  have hl : isLiftedHalf TC N (s3a_leafHalf TC N hN i hi 0) = true := rfl
  unfold chainOpp
  rw [dif_pos hl]
  exact s3a_lift_fst TC N _

section S3aSites

variable {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (hN2 : 2 ≤ N) {D₀ : ℕ}
  (edgeOf : Fin D₀ → Fin (chainFactorGraph TC N hN hN2).numEdges)
  (hinj : Function.Injective edgeOf) (perms : Fin 16 → Equiv.Perm (Fin D₀))
  (Q b : ℕ) (hNQ : N = Q * b) (hb : 1 ≤ b)

lemma s3a_Phi_leaf_injective (i i' : ℕ) (hi : i < N) (hi' : i' < N)
    (h : s3a_Phi TC N hN hN2 edgeOf hinj perms (s3a_leafHalf TC N hN i hi 0) =
      s3a_Phi TC N hN hN2 edgeOf hinj perms (s3a_leafHalf TC N hN i' hi' 0)) : i = i' := by
  have key : ∀ (L L' : ChainHalf TC N),
      (L'.1 = .inl (.inLeaf ⟨i', lt_of_lt_of_le hi' hN⟩)) → L = s3a_leafHalf TC N hN i hi 0 →
      L' = L → i = i' := by
    intro L L' h1 h2 h3
    subst h3 h2
    have := congrArg (fun v : ChainVert TC => match v with
      | .inl (.inLeaf j) => j.val | _ => 0) h1
    exact this
  rcases (s3a_E_eq_iff _ edgeOf hinj perms _ _).mp h with h1 | h1
  · exact key _ _ rfl rfl (s3a_g1h_injective TC N hN hN2 (Sum.inl.inj h1))
  · rw [subOpp_inl] at h1
    let L := s3a_leafHalf TC N hN i hi 0
    have hsy : (chainFactorGraph TC N hN hN2).epEquiv.symm (s3a_g1h TC N hN hN2 L) =
        chainHalfToEdgeEquiv TC N hN hN2 L :=
      (chainFactorGraph TC N hN hN2).epEquiv.symm_apply_apply _
    rw [hsy] at h1
    cases hinv : invEdge edgeOf (chainHalfToEdgeEquiv TC N hN hN2 L).1 with
    | none =>
      rw [show chainHalfToEdgeEquiv TC N hN hN2 L =
        ((chainHalfToEdgeEquiv TC N hN hN2 L).1, (chainHalfToEdgeEquiv TC N hN hN2 L).2) from rfl,
        subInlOpp_none _ edgeOf hinv, ← s3a_g1h_opp] at h1
      have h2 := s3a_g1h_injective TC N hN hN2 (Sum.inl.inj h1)
      have h3 := congrArg Sigma.fst h2
      rw [s3a_chainOpp_leaf0] at h3
      have h4 : (circuitOpp TC ⟨.inLeaf ⟨i, lt_of_lt_of_le hi hN⟩, 0⟩).1 =
          .inLeaf ⟨i', lt_of_lt_of_le hi' hN⟩ := Sum.inl.inj h3.symm
      exact absurd h4 (s3a_circuitOpp_inLeaf TC _ _)
    | some r =>
      rw [show chainHalfToEdgeEquiv TC N hN hN2 L =
        ((chainHalfToEdgeEquiv TC N hN hN2 L).1, (chainHalfToEdgeEquiv TC N hN hN2 L).2) from rfl,
        subInlOpp_some _ edgeOf hinv] at h1
      split_ifs at h1

/-- The block site of block `q`: the `G₂` edge site at port `0` of the block's first bank leaf. -/
noncomputable def s3a_blockSite (q : Fin Q) :
    Fin (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges :=
  s3a_Phi TC N hN hN2 edgeOf hinj perms (s3a_leafHalf TC N hN (q.val * b)
    (by rw [hNQ]; exact Nat.mul_lt_mul_of_pos_right q.isLt hb) 0)

lemma s3a_blockSite_injective :
    Function.Injective (s3a_blockSite TC N hN hN2 edgeOf hinj perms Q b hNQ hb) := by
  intro q q' h
  have h1 := s3a_Phi_leaf_injective TC N hN hN2 edgeOf hinj perms _ _ _ _ h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hb h1)

omit hN hN2 hb in
include hNQ in
lemma s3a_div_lt (i : ℕ) (hi : i < N) : i / b < Q := by
  rw [hNQ] at hi
  exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)

/-- Placement of the circuit tensor's input legs: bank bits at their block sites, other inputs at
their own `G₂` edge sites. -/
noncomputable def s3a_loc (T : TestSpace)
    (y : Fin (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges →
      T.Carrier) (i : Fin n₀) : T.Carrier :=
  if hi : i.val < N then
    y (s3a_blockSite TC N hN hN2 edgeOf hinj perms Q b hNQ hb
      ⟨i.val / b, s3a_div_lt N Q b hNQ i.val hi⟩)
  else y (s3a_Phi TC N hN hN2 edgeOf hinj perms (liftCircuitHalfEquiv TC N ⟨.inLeaf i, 0⟩).1)

/-- Half-edge placement used in `circuitTensor_price_le_half_sum`. -/
noncomputable def s3a_u (T : TestSpace)
    (y : Fin (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges →
      T.Carrier) : CircuitHalf TC → T.Carrier
  | ⟨.inLeaf i, _⟩ => s3a_loc TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y i
  | h => y (s3a_Phi TC N hN hN2 edgeOf hinj perms (liftCircuitHalfEquiv TC N h).1)

lemma s3a_u_of_ne (T : TestSpace)
    (y : Fin (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges →
      T.Carrier) (h : CircuitHalf TC) (hne : ∀ i, h.1 ≠ .inLeaf i) :
    s3a_u TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y h =
      y (s3a_Phi TC N hN hN2 edgeOf hinj perms (liftCircuitHalfEquiv TC N h).1) := by
  rcases h with ⟨v, k⟩
  cases v with
  | inLeaf i => exact absurd rfl (hne i)
  | _ => rfl

end S3aSites

/-! ### Triangle sums on `G₂` -/

section S3aTri

variable (G₁ : CubicLeafGraph) {D₀ : ℕ} (edgeOf : Fin D₀ → Fin G₁.numEdges)
  (hinj : Function.Injective edgeOf) (perms : Fin 16 → Equiv.Perm (Fin D₀)) (T : TestSpace)
  (y : Fin (subdivideMatchGraph G₁ edgeOf hinj perms).numEdges → T.Carrier)

/-- Half triangle perimeter at a vertex of `G₂` (zero at leaves). -/
noncomputable def s3a_tau (w : SubVert G₁ D₀) : ℝ :=
  if h : subIsThree G₁ D₀ w = true then
    (1 / 2 : ℝ) * triPerim T (y (s3a_E G₁ edgeOf hinj perms (s3a_port G₁ w h 0)))
      (y (s3a_E G₁ edgeOf hinj perms (s3a_port G₁ w h 1)))
      (y (s3a_E G₁ edgeOf hinj perms (s3a_port G₁ w h 2)))
  else 0

/-- Sum of squared triangle sides at a vertex of `G₂` (zero at leaves). -/
noncomputable def s3a_sqp (w : SubVert G₁ D₀) : ℝ :=
  let _ := T.cat0.toPseudoMetricSpace
  if h : subIsThree G₁ D₀ w = true then
    dist (y (s3a_E G₁ edgeOf hinj perms (s3a_port G₁ w h 0)))
        (y (s3a_E G₁ edgeOf hinj perms (s3a_port G₁ w h 1))) ^ 2 +
      dist (y (s3a_E G₁ edgeOf hinj perms (s3a_port G₁ w h 1)))
        (y (s3a_E G₁ edgeOf hinj perms (s3a_port G₁ w h 2))) ^ 2 +
      dist (y (s3a_E G₁ edgeOf hinj perms (s3a_port G₁ w h 2)))
        (y (s3a_E G₁ edgeOf hinj perms (s3a_port G₁ w h 0))) ^ 2
  else 0

lemma s3a_tau_nonneg (w : SubVert G₁ D₀) : 0 ≤ s3a_tau G₁ edgeOf hinj perms T y w := by
  let _ := T.cat0.toPseudoMetricSpace
  unfold s3a_tau triPerim
  split_ifs
  · positivity
  · exact le_rfl

lemma s3a_sqp_nonneg (w : SubVert G₁ D₀) : 0 ≤ s3a_sqp G₁ edgeOf hinj perms T y w := by
  unfold s3a_sqp
  split_ifs
  · positivity
  · exact le_rfl

lemma s3a_sum_subtype_three (f : SubVert G₁ D₀ → ℝ)
    (hf : ∀ w, ¬ subIsThree G₁ D₀ w = true → f w = 0) :
    ∑ w, f w = ∑ w : { w : SubVert G₁ D₀ // subIsThree G₁ D₀ w = true }, f w.1 := by
  have h0 : ∑ w : { w : SubVert G₁ D₀ // ¬ subIsThree G₁ D₀ w = true }, f w.1 = 0 :=
    Finset.sum_eq_zero (fun w _ => hf w.1 w.2)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w => subIsThree G₁ D₀ w = true) f, h0, add_zero]

lemma s3a_sum_tau_le :
    ∑ w, s3a_tau G₁ edgeOf hinj perms T y w ≤
      ((subdivideMatchGraph G₁ edgeOf hinj perms).numEdges : ℝ) *
        Real.sqrt ((subdivideMatchGraph G₁ edgeOf hinj perms).toDeg4Graph.energy T y) := by
  let _ := T.cat0.toPseudoMetricSpace
  rw [s3a_sum_subtype_three G₁ _ (fun w hw => by unfold s3a_tau; rw [dif_neg hw])]
  have h1 := s3a_sub_tri_kernel G₁ edgeOf hinj perms (fun e e' => dist (y e) (y e'))
    (fun e e' => dist_comm _ _) (fun e => dist_self _)
  have h2 := deg4_l1_le_numVerts_mul_sqrt_energy
    (subdivideMatchGraph G₁ edgeOf hinj perms).toDeg4Graph T y
  refine le_of_eq_of_le ?_ (h1.trans_le h2)
  refine Finset.sum_congr rfl (fun w _ => ?_)
  unfold s3a_tau triPerim
  rw [dif_pos w.2]

lemma s3a_sum_sqp_eq :
    ∑ w, s3a_sqp G₁ edgeOf hinj perms T y w =
      2 * (((subdivideMatchGraph G₁ edgeOf hinj perms).numEdges : ℝ) *
        (subdivideMatchGraph G₁ edgeOf hinj perms).toDeg4Graph.energy T y) := by
  let _ := T.cat0.toPseudoMetricSpace
  rw [s3a_sum_subtype_three G₁ _ (fun w hw => by unfold s3a_sqp; rw [dif_neg hw])]
  have h1 := s3a_sub_tri_kernel G₁ edgeOf hinj perms (fun e e' => dist (y e) (y e') ^ 2)
    (fun e e' => by rw [dist_comm]) (fun e => by rw [dist_self]; ring)
  have h2 := s3a_kernel_sq_sum_eq (subdivideMatchGraph G₁ edgeOf hinj perms).toDeg4Graph T y
  rw [← h2, ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  unfold s3a_sqp
  rw [dif_pos w.2]
  ring

lemma s3a_side_le_tau (r : Fin D₀) (j : Fin 32) :
    @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
        (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 0))))
        (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 1)))) ≤
      s3a_tau G₁ edgeOf hinj perms T y (Sum.inr (r, j)) := by
  let _ := T.cat0.toPseudoMetricSpace
  unfold s3a_tau triPerim
  have h3 : subIsThree G₁ D₀ (Sum.inr (r, j)) = true := rfl
  rw [dif_pos h3]
  have := dist_triangle (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 0))))
    (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 2))))
    (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 1))))
  change _ ≤ 1 / 2 * (dist (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 0))))
      (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 1)))) +
    dist (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 1))))
      (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 2)))) +
    dist (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 2))))
      (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 0)))))
  have c1 := dist_comm (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 2))))
    (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 1))))
  have c2 := dist_comm (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 2))))
    (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 0))))
  linarith

lemma s3a_side_sq_le_sqp (r : Fin D₀) (j : Fin 32) :
    @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
        (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 0))))
        (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 1)))) ^ 2 ≤
      s3a_sqp G₁ edgeOf hinj perms T y (Sum.inr (r, j)) := by
  let _ := T.cat0.toPseudoMetricSpace
  unfold s3a_sqp
  have h3 : subIsThree G₁ D₀ (Sum.inr (r, j)) = true := rfl
  rw [dif_pos h3]
  change _ ≤ dist (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 0))))
      (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 1)))) ^ 2 +
    dist (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 1))))
      (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 2)))) ^ 2 +
    dist (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 2))))
      (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 0)))) ^ 2
  nlinarith [sq_nonneg (dist (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 1))))
      (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 2))))),
    sq_nonneg (dist (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 2))))
      (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 0)))))]

/-- Discrepancy across an original edge `e` of `G₁` after subdivision. -/
noncomputable def s3a_disc (e : Fin G₁.numEdges) : ℝ :=
  @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
    (y (s3a_E G₁ edgeOf hinj perms (Sum.inl (G₁.ep e false))))
    (y (s3a_E G₁ edgeOf hinj perms (Sum.inl (G₁.ep e true))))

/-- Chain cost of the subdivision chain of piece `r`. -/
noncomputable def s3a_CS (r : Fin D₀) : ℝ :=
  ∑ j : Fin 32, @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
    (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 0))))
    (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, j, 1))))

lemma s3a_CS_nonneg (r : Fin D₀) : 0 ≤ s3a_CS G₁ edgeOf hinj perms T y r :=
  Finset.sum_nonneg (fun _ _ => @dist_nonneg _ T.cat0.toPseudoMetricSpace _ _)

lemma s3a_disc_chain (r : Fin D₀) :
    s3a_disc G₁ edgeOf hinj perms T y (edgeOf r) ≤ s3a_CS G₁ edgeOf hinj perms T y r := by
  let _ := T.cat0.toPseudoMetricSpace
  let cs : ℕ → ℝ := fun j =>
    if h : j < 32 then dist (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, ⟨j, h⟩, 0))))
      (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, ⟨j, h⟩, 1)))) else 0
  have key : ∀ n (hn : n < 32),
      dist (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, 0, 0))))
        (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, ⟨n, hn⟩, 1)))) ≤
        ∑ j ∈ Finset.range (n + 1), cs j := by
    intro n
    induction n with
    | zero =>
      intro hn
      simp [cs]
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have hstep := s3a_E_chain_step G₁ edgeOf hinj perms r n hn
      have htri := dist_triangle (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, 0, 0))))
        (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, ⟨n, by omega⟩, 1))))
        (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, ⟨n + 1, hn⟩, 1))))
      rw [hstep] at htri h1
      rw [Finset.sum_range_succ]
      have hcs : cs (n + 1) = dist (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, ⟨n + 1, hn⟩, 0))))
          (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, ⟨n + 1, hn⟩, 1)))) := by
        simp only [cs, dif_pos hn]
      rw [hcs]
      linarith
  have hd : s3a_disc G₁ edgeOf hinj perms T y (edgeOf r) =
      dist (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, 0, 0))))
        (y (s3a_E G₁ edgeOf hinj perms (Sum.inr (r, ⟨31, by decide⟩, 1)))) := by
    unfold s3a_disc
    rw [s3a_E_chain_start, ← s3a_E_chain_end]
    rfl
  have hCS : s3a_CS G₁ edgeOf hinj perms T y r = ∑ j ∈ Finset.range 32, cs j := by
    unfold s3a_CS
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [cs, dif_pos j.isLt]
  rw [hd, hCS]
  exact key 31 (by decide)

end S3aTri

section S3aUpper

variable {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (hN2 : 2 ≤ N) {D₀ : ℕ}
  (edgeOf : Fin D₀ → Fin (chainFactorGraph TC N hN hN2).numEdges)
  (hinj : Function.Injective edgeOf) (perms : Fin 16 → Equiv.Perm (Fin D₀))
  (Q b : ℕ) (hNQ : N = Q * b) (hb : 1 ≤ b)

/-- Bank bits sit at their block sites. -/
lemma s3a_loc_bank (T : TestSpace)
    (y : Fin (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges →
      T.Carrier) (i : Fin n₀) (q : Fin Q) (c : ℕ) (hc : c < b) (hi : i.val = q.val * b + c) :
    s3a_loc TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y i =
      y (s3a_blockSite TC N hN hN2 edgeOf hinj perms Q b hNQ hb q) := by
  have hiN : i.val < N := by
    rw [hNQ, hi]
    have hq : q.val + 1 ≤ Q := q.isLt
    nlinarith
  unfold s3a_loc
  rw [dif_pos hiN]
  congr 2
  apply Fin.ext
  change i.val / b = q.val
  rw [hi, mul_comm, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hc, add_zero]

end S3aUpper

/-! ## Part 2: transport along the bank chain and `(13)` -/

lemma s3a_lift_snd_val {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (h : CircuitHalf TC) :
    ((liftCircuitHalfEquiv TC N h).1).2.val = h.2.val := by
  rcases h with ⟨v, k⟩
  cases v with
  | inLeaf i =>
    have : k.val = 0 := by have := k.isLt; simp [circuitIsThree] at this; omega
    exact this.symm
  | outLeaf =>
    have : k.val = 0 := by have := k.isLt; simp [circuitIsThree] at this; omega
    exact this.symm
  | gate i => rfl
  | fan w j => rfl

lemma s3a_three_inl {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (hN2 : 2 ≤ N)
    (D₀ : ℕ) (v : ChainVert TC) (hv : chainIsThree TC N v = true) :
    subIsThree (chainFactorGraph TC N hN hN2) D₀ (Sum.inl (Fintype.equivFin (ChainVert TC) v)) =
      true := by
  change chainIsThree TC N ((Fintype.equivFin (ChainVert TC)).symm
    (Fintype.equivFin (ChainVert TC) v)) = true
  rw [Equiv.symm_apply_apply]
  exact hv

section S3aUpperDev

variable {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (hN2 : 2 ≤ N) {D₀ : ℕ}
  (edgeOf : Fin D₀ → Fin (chainFactorGraph TC N hN hN2).numEdges)
  (hinj : Function.Injective edgeOf) (perms : Fin 16 → Equiv.Perm (Fin D₀))
  (Q b : ℕ) (hNQ : N = Q * b) (hb : 1 ≤ b)

lemma s3a_Phi_eq_E_port (L : ChainHalf TC N) (v : ChainVert TC) (hv : L.1 = v)
    (h3 : subIsThree (chainFactorGraph TC N hN hN2) D₀
      (Sum.inl (Fintype.equivFin (ChainVert TC) v)) = true)
    (k : Fin 3) (hk : L.2.val = k.val) :
    s3a_Phi TC N hN hN2 edgeOf hinj perms L =
      s3a_E (chainFactorGraph TC N hN hN2) edgeOf hinj perms
        (s3a_port (chainFactorGraph TC N hN hN2) (Sum.inl (Fintype.equivFin (ChainVert TC) v))
          h3 k) := by
  unfold s3a_Phi
  congr 1
  rw [s3a_g1h_eq]
  exact congrArg Sum.inl (sigma_fin_ext
    (d := fun u => if (chainFactorGraph TC N hN hN2).isThree u = true then 3 else 1)
    (congrArg (Fintype.equivFin (ChainVert TC)) hv) hk)

lemma s3a_disc_flip (T : TestSpace)
    (y : Fin (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges →
      T.Carrier) (e : Fin (chainFactorGraph TC N hN hN2).numEdges) (bb : Bool) :
    @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
      (y (s3a_E (chainFactorGraph TC N hN hN2) edgeOf hinj perms
        (Sum.inl ((chainFactorGraph TC N hN hN2).ep e bb))))
      (y (s3a_E (chainFactorGraph TC N hN hN2) edgeOf hinj perms
        (Sum.inl ((chainFactorGraph TC N hN hN2).ep e (!bb))))) =
      s3a_disc (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y e := by
  cases bb
  · rfl
  · exact @dist_comm _ T.cat0.toPseudoMetricSpace _ _

lemma s3a_disc_opp (T : TestSpace)
    (y : Fin (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges →
      T.Carrier) (L : ChainHalf TC N) :
    @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
      (y (s3a_Phi TC N hN hN2 edgeOf hinj perms L))
      (y (s3a_Phi TC N hN hN2 edgeOf hinj perms (chainOpp TC N hN hN2 L))) =
      s3a_disc (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y
        (chainHalfToEdgeEquiv TC N hN hN2 L).1 := by
  unfold s3a_Phi
  rw [s3a_g1h_opp]
  exact s3a_disc_flip TC N hN hN2 edgeOf hinj perms T y _ _

lemma s3a_disc_le_sum (T : TestSpace)
    (y : Fin (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges →
      T.Carrier) (e : Fin (chainFactorGraph TC N hN hN2).numEdges) :
    s3a_disc (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y e ≤
      ∑ r ∈ Finset.univ.filter (fun r => edgeOf r = e),
        s3a_CS (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y r := by
  by_cases hr : ∃ r, edgeOf r = e
  · obtain ⟨r, rfl⟩ := hr
    refine (s3a_disc_chain _ edgeOf hinj perms T y r).trans ?_
    exact Finset.single_le_sum (f := s3a_CS (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y)
      (fun r' _ => s3a_CS_nonneg _ edgeOf hinj perms T y r')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  · push Not at hr
    have h0 : s3a_disc (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y e = 0 := by
      unfold s3a_disc
      rw [s3a_E_plain _ edgeOf hinj perms e hr]
      exact @dist_self _ T.cat0.toPseudoMetricSpace _
    rw [h0]
    exact Finset.sum_nonneg (fun r _ => s3a_CS_nonneg _ edgeOf hinj perms T y r)

lemma s3a_lift_circuitOpp (hf : CircuitHalf TC) :
    (liftCircuitHalfEquiv TC N (circuitOpp TC hf)).1 =
      chainOpp TC N hN hN2 (liftCircuitHalfEquiv TC N hf).1 := by
  dsimp only [chainOpp]
  rw [dif_pos (liftCircuitHalfEquiv TC N hf).2]
  exact congrArg (fun x => ((liftCircuitHalfEquiv TC N) (circuitOpp TC x)).1)
    ((liftCircuitHalfEquiv TC N).symm_apply_apply hf).symm

omit hN hN2 in
lemma s3a_circuit_opp_e (e : Fin (circuitFactorGraph TC).numEdges) :
    (circuitHalfToEdgeEquiv TC).symm (e, true) =
      circuitOpp TC ((circuitHalfToEdgeEquiv TC).symm (e, false)) := by
  apply (circuitHalfToEdgeEquiv TC).injective
  rw [circuitHalfToEdgeEquiv_opp TC ((circuitHalfToEdgeEquiv TC).symm (e, false)),
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- Circuit part of `(13)`: the circuit price is at most the `G₂` triangle sum plus the transport
discrepancies of the bank bits. -/
lemma s3a_price_le_tau_add (hx : ∃ x, TC.eval x = true) (T : TestSpace)
    (y : Fin (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges →
      T.Carrier) :
    T.price (circuitTensor TC hx (s3a_loc TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y)) ≤
      ∑ w, s3a_tau (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y w +
        ∑ i : Fin n₀, @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
          (s3a_loc TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y i)
          (y (s3a_Phi TC N hN hN2 edgeOf hinj perms
            (liftCircuitHalfEquiv TC N ⟨.inLeaf i, 0⟩).1)) := by
  let _ := T.cat0.toPseudoMetricSpace
  set τ := s3a_tau (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y with hτ
  have h1 := circuitTensor_price_le_half_sum TC hx T
    (s3a_u TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y)
  change T.price (circuitTensor TC hx (s3a_loc TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y)) ≤ _
    at h1
  set u := s3a_u TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y with hu
  -- Part A: circuit triangles are triangles of `G₂`.
  have hA : (∑ v : { v : CircuitVert TC // circuitIsThree v = true },
      (1 / 2 : ℝ) * triPerim T (u ⟨v.1, ⟨0, by simp [v.2]⟩⟩) (u ⟨v.1, ⟨1, by simp [v.2]⟩⟩)
        (u ⟨v.1, ⟨2, by simp [v.2]⟩⟩)) ≤
      ∑ w₁ : Fin (chainFactorGraph TC N hN hN2).numVerts, τ (Sum.inl w₁) := by
    have hterm : ∀ v : { v : CircuitVert TC // circuitIsThree v = true },
        (1 / 2 : ℝ) * triPerim T (u ⟨v.1, ⟨0, by simp [v.2]⟩⟩) (u ⟨v.1, ⟨1, by simp [v.2]⟩⟩)
          (u ⟨v.1, ⟨2, by simp [v.2]⟩⟩) =
          τ (Sum.inl (Fintype.equivFin (ChainVert TC) (.inl v.1))) := by
      rintro ⟨cv, hcv⟩
      have hne : ∀ i, cv ≠ .inLeaf i := by
        rintro i rfl
        simp [circuitIsThree] at hcv
      have hc3 : chainIsThree TC N (.inl cv) = true := by
        cases cv with
        | inLeaf i => exact absurd rfl (hne i)
        | outLeaf => simp [circuitIsThree] at hcv
        | gate i => rfl
        | fan w j => rfl
      have h3 := s3a_three_inl TC N hN hN2 D₀ (.inl cv) hc3
      have hk : ∀ (k : ℕ) (hk : k < 3),
          u ⟨cv, ⟨k, by simp [hcv, hk]⟩⟩ = y (s3a_E (chainFactorGraph TC N hN hN2) edgeOf hinj perms
            (s3a_port (chainFactorGraph TC N hN hN2)
              (Sum.inl (Fintype.equivFin (ChainVert TC) (.inl cv))) h3 ⟨k, hk⟩)) := by
        intro k hk
        rw [hu, s3a_u_of_ne TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y
          ⟨cv, ⟨k, by simp [hcv, hk]⟩⟩ (fun i => hne i)]
        exact congrArg y (s3a_Phi_eq_E_port TC N hN hN2 edgeOf hinj perms _ (.inl cv)
          (s3a_lift_fst TC N _) h3 ⟨k, hk⟩ (s3a_lift_snd_val TC N _))
      rw [hk 0 (by decide), hk 1 (by decide), hk 2 (by decide), hτ]
      unfold s3a_tau
      rw [dif_pos h3]
      rfl
    calc _ = ∑ v : { v : CircuitVert TC // circuitIsThree v = true },
          τ (Sum.inl (Fintype.equivFin (ChainVert TC) (.inl v.1))) :=
          Finset.sum_congr rfl (fun v _ => hterm v)
      _ ≤ _ := s3a_sum_comp_le
          (fun v : { v : CircuitVert TC // circuitIsThree v = true } =>
            Fintype.equivFin (ChainVert TC) (.inl v.1))
          (fun a a' h => Subtype.ext (Sum.inl.inj ((Fintype.equivFin (ChainVert TC)).injective h)))
          (fun w₁ => τ (Sum.inl w₁))
          (fun w₁ => s3a_tau_nonneg (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y _)
  -- Part B: circuit-edge discrepancies.
  let ext : CircuitHalf TC → ℝ := fun h =>
    dist (u h) (y (s3a_Phi TC N hN hN2 edgeOf hinj perms (liftCircuitHalfEquiv TC N h).1))
  have hext : ∀ h, ext h =
      dist (u h) (y (s3a_Phi TC N hN hN2 edgeOf hinj perms (liftCircuitHalfEquiv TC N h).1)) :=
    fun _ => rfl
  have hext0 : ∀ h : CircuitHalf TC, (∀ i, h.1 ≠ .inLeaf i) → ext h = 0 := by
    intro h hne
    rw [hext, hu, s3a_u_of_ne TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y h hne]
    exact dist_self _
  let g : Fin (circuitFactorGraph TC).numEdges → Fin (chainFactorGraph TC N hN hN2).numEdges :=
    fun e =>
    (chainHalfToEdgeEquiv TC N hN hN2
      (liftCircuitHalfEquiv TC N ((circuitHalfToEdgeEquiv TC).symm (e, false))).1).1
  have hB1 : ∀ e : Fin (circuitFactorGraph TC).numEdges,
      dist (u ((circuitHalfToEdgeEquiv TC).symm (e, false)))
        (u ((circuitHalfToEdgeEquiv TC).symm (e, true))) ≤
        s3a_disc (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y (g e) +
          (ext ((circuitHalfToEdgeEquiv TC).symm (e, false)) +
            ext ((circuitHalfToEdgeEquiv TC).symm (e, true))) := by
    intro e
    have htri := dist_triangle4 (u ((circuitHalfToEdgeEquiv TC).symm (e, false)))
      (y (s3a_Phi TC N hN hN2 edgeOf hinj perms
        (liftCircuitHalfEquiv TC N ((circuitHalfToEdgeEquiv TC).symm (e, false))).1))
      (y (s3a_Phi TC N hN hN2 edgeOf hinj perms
        (liftCircuitHalfEquiv TC N ((circuitHalfToEdgeEquiv TC).symm (e, true))).1))
      (u ((circuitHalfToEdgeEquiv TC).symm (e, true)))
    have hmid : dist (y (s3a_Phi TC N hN hN2 edgeOf hinj perms
          (liftCircuitHalfEquiv TC N ((circuitHalfToEdgeEquiv TC).symm (e, false))).1))
        (y (s3a_Phi TC N hN hN2 edgeOf hinj perms
          (liftCircuitHalfEquiv TC N ((circuitHalfToEdgeEquiv TC).symm (e, true))).1)) =
        s3a_disc (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y (g e) := by
      rw [s3a_circuit_opp_e, s3a_lift_circuitOpp TC N hN hN2]
      exact s3a_disc_opp TC N hN hN2 edgeOf hinj perms T y _
    have hc := dist_comm (y (s3a_Phi TC N hN hN2 edgeOf hinj perms
        (liftCircuitHalfEquiv TC N ((circuitHalfToEdgeEquiv TC).symm (e, true))).1))
      (u ((circuitHalfToEdgeEquiv TC).symm (e, true)))
    change _ ≤ _ + (dist _ _ + dist _ _)
    linarith
  have hbool : ∀ a c : Bool, ¬ a = c → c = !a := by decide
  have hg_inj : Function.Injective g := by
    intro e e' hge
    by_cases hbb : (chainHalfToEdgeEquiv TC N hN hN2
        (liftCircuitHalfEquiv TC N ((circuitHalfToEdgeEquiv TC).symm (e, false))).1).2 =
        (chainHalfToEdgeEquiv TC N hN hN2
          (liftCircuitHalfEquiv TC N ((circuitHalfToEdgeEquiv TC).symm (e', false))).1).2
    · have h2 := (chainHalfToEdgeEquiv TC N hN hN2).injective (Prod.ext hge hbb)
      have h3 := (liftCircuitHalfEquiv TC N).injective (Subtype.ext h2)
      exact (Prod.mk.inj ((circuitHalfToEdgeEquiv TC).symm.injective h3)).1
    · have h1 : chainHalfToEdgeEquiv TC N hN hN2
            (liftCircuitHalfEquiv TC N ((circuitHalfToEdgeEquiv TC).symm (e', false))).1 =
          chainHalfToEdgeEquiv TC N hN hN2 (chainOpp TC N hN hN2
            (liftCircuitHalfEquiv TC N ((circuitHalfToEdgeEquiv TC).symm (e, false))).1) := by
        rw [chainHalfToEdgeEquiv_opp]
        exact Prod.ext hge.symm (hbool _ _ hbb)
      have h2 := (chainHalfToEdgeEquiv TC N hN hN2).injective h1
      rw [← s3a_lift_circuitOpp TC N hN hN2, ← s3a_circuit_opp_e] at h2
      have h3 := (liftCircuitHalfEquiv TC N).injective (Subtype.ext h2)
      have h4 := (Prod.mk.inj ((circuitHalfToEdgeEquiv TC).symm.injective h3)).2
      exact absurd h4 (by decide)
  have hB2 : ∑ e, s3a_disc (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y (g e) ≤
      ∑ e₁, s3a_disc (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y e₁ :=
    s3a_sum_comp_le g hg_inj _ (fun _ => dist_nonneg)
  have hB3 : ∑ e₁, s3a_disc (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y e₁ ≤
      ∑ r, s3a_CS (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y r := by
    calc _ ≤ ∑ e₁, ∑ r ∈ Finset.univ.filter (fun r => edgeOf r = e₁),
          s3a_CS (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y r :=
          Finset.sum_le_sum (fun e₁ _ => s3a_disc_le_sum TC N hN hN2 edgeOf hinj perms T y e₁)
      _ = _ := Finset.sum_fiberwise Finset.univ edgeOf _
  have hB4 : ∑ r, s3a_CS (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y r ≤
      ∑ x : Fin D₀ × Fin 32, τ (Sum.inr x) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum (fun r _ => Finset.sum_le_sum
      (fun j _ => s3a_side_le_tau (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y r j))
  -- Part C: the leftover discrepancies sit at the bank leaves.
  have hC1 : ∑ e : Fin (circuitFactorGraph TC).numEdges,
      (ext ((circuitHalfToEdgeEquiv TC).symm (e, false)) +
        ext ((circuitHalfToEdgeEquiv TC).symm (e, true))) = ∑ h, ext h := by
    rw [← (circuitHalfToEdgeEquiv TC).symm.sum_comp ext, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Fintype.sum_bool, add_comm]
  have hC2 : ∑ h, ext h =
      ∑ i : Fin n₀, dist (s3a_loc TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y i)
      (y (s3a_Phi TC N hN hN2 edgeOf hinj perms (liftCircuitHalfEquiv TC N ⟨.inLeaf i, 0⟩).1)) := by
    refine (Fintype.sum_of_injective (fun i : Fin n₀ => (⟨.inLeaf i, 0⟩ : CircuitHalf TC)) ?_ _
      ext ?_ (fun i => rfl)).symm
    · intro i j hij
      exact CircuitVert.inLeaf.inj (congrArg Sigma.fst hij)
    · rintro ⟨v, k⟩ hv
      cases v with
      | inLeaf i =>
        exfalso
        apply hv
        have hk0 : k.val = 0 := by have := k.isLt; simp [circuitIsThree] at this; omega
        exact ⟨i, sigma_fin_ext (d := fun v => if circuitIsThree v then 3 else 1) rfl hk0.symm⟩
      | outLeaf => exact hext0 _ (fun i h => by cases h)
      | gate i => exact hext0 _ (fun i h => by cases h)
      | fan w j => exact hext0 _ (fun i h => by cases h)
  have hsplit : ∑ w, τ w = ∑ w₁ : Fin (chainFactorGraph TC N hN hN2).numVerts, τ (Sum.inl w₁) +
      ∑ x : Fin D₀ × Fin 32, τ (Sum.inr x) := Fintype.sum_sum_type _
  have hE : ∑ e : Fin (circuitFactorGraph TC).numEdges,
      dist (u ((circuitHalfToEdgeEquiv TC).symm (e, false)))
        (u ((circuitHalfToEdgeEquiv TC).symm (e, true))) ≤
      ∑ e, s3a_disc (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y (g e) +
        ∑ e : Fin (circuitFactorGraph TC).numEdges,
          (ext ((circuitHalfToEdgeEquiv TC).symm (e, false)) +
            ext ((circuitHalfToEdgeEquiv TC).symm (e, true))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun e _ => hB1 e)
  refine h1.trans ?_
  linarith

/-! ### Transport along the bank chain -/

lemma s3a_chainOpp_link (i : ℕ) (hi : i + 1 < N) :
    chainOpp TC N hN hN2 (s3a_leafHalf TC N hN i (Nat.lt_of_succ_lt hi) 2) =
      s3a_leafHalf TC N hN (i + 1) hi 1 := by
  have hl : ¬ isLiftedHalf TC N (s3a_leafHalf TC N hN i (Nat.lt_of_succ_lt hi) 2) = true := by
    simp [isLiftedHalf, s3a_leafHalf]
  dsimp only [chainOpp]
  rw [dif_neg hl]
  dsimp only [s3a_leafHalf]
  rw [dif_pos (Nat.lt_of_succ_lt hi), dif_neg (by simp), dif_pos hi]
  rfl

/-- The chain edge from bank leaf `i` to bank leaf `i + 1`. -/
noncomputable def s3a_link (i : ℕ) (hi : i + 1 < N) :
    Fin (chainFactorGraph TC N hN hN2).numEdges :=
  (chainHalfToEdgeEquiv TC N hN hN2 (s3a_leafHalf TC N hN i (Nat.lt_of_succ_lt hi) 2)).1

lemma s3a_link_injective (i i' : ℕ) (hi : i + 1 < N) (hi' : i' + 1 < N)
    (h : s3a_link TC N hN hN2 i hi = s3a_link TC N hN hN2 i' hi') : i = i' := by
  have hbool : ∀ a c : Bool, ¬ a = c → c = !a := by decide
  unfold s3a_link at h
  set L := s3a_leafHalf TC N hN i (Nat.lt_of_succ_lt hi) 2 with hL
  set L' := s3a_leafHalf TC N hN i' (Nat.lt_of_succ_lt hi') 2 with hL'
  by_cases hbb : (chainHalfToEdgeEquiv TC N hN hN2 L).2 = (chainHalfToEdgeEquiv TC N hN hN2 L').2
  · have h2 := (chainHalfToEdgeEquiv TC N hN hN2).injective (Prod.ext h hbb)
    rw [hL, hL'] at h2
    exact congrArg (fun x : ChainHalf TC N => match x.1 with
      | .inl (.inLeaf j) => j.val | _ => 0) h2
  · have h1 : chainHalfToEdgeEquiv TC N hN hN2 L' =
        chainHalfToEdgeEquiv TC N hN hN2 (chainOpp TC N hN hN2 L) := by
      rw [chainHalfToEdgeEquiv_opp]
      exact Prod.ext h.symm (hbool _ _ hbb)
    have h2 := (chainHalfToEdgeEquiv TC N hN hN2).injective h1
    rw [hL, s3a_chainOpp_link TC N hN hN2 i hi, hL'] at h2
    have h3 := congrArg (fun x : ChainHalf TC N => x.2.val) h2
    exact absurd h3 (by simp [s3a_leafHalf])

variable (T : TestSpace)
  (y : Fin (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges →
    T.Carrier)

/-- Site of port `k` at bank leaf `i` (clamped to leaf `0` beyond `N`). -/
noncomputable def s3a_P (i : ℕ) (k : Fin 3) : T.Carrier :=
  if hi : i < N then y (s3a_Phi TC N hN hN2 edgeOf hinj perms (s3a_leafHalf TC N hN i hi k))
  else y (s3a_Phi TC N hN hN2 edgeOf hinj perms
    (s3a_leafHalf TC N hN 0 (lt_of_lt_of_le (by decide) hN2) k))

/-- Discrepancy along the chain link from leaf `i` to leaf `i + 1`. -/
noncomputable def s3a_Cc (i : ℕ) : ℝ :=
  if i + 1 < N then
    @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
      (s3a_P TC N hN hN2 edgeOf hinj perms T y i 2)
      (s3a_P TC N hN hN2 edgeOf hinj perms T y (i + 1) 1)
  else 0

/-- Pieces whose subdivided edge is the chain link `i`. -/
noncomputable def s3a_F (i : ℕ) : Finset (Fin D₀) :=
  if hi : i + 1 < N then Finset.univ.filter (fun r => edgeOf r = s3a_link TC N hN hN2 i hi)
  else ∅

lemma s3a_Cc_le (i : ℕ) :
    s3a_Cc TC N hN hN2 edgeOf hinj perms T y i ≤
      ∑ r ∈ s3a_F TC N hN hN2 edgeOf i,
        s3a_CS (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y r := by
  unfold s3a_Cc s3a_F
  split_ifs with hi
  · have h1 := s3a_disc_opp TC N hN hN2 edgeOf hinj perms T y
      (s3a_leafHalf TC N hN i (Nat.lt_of_succ_lt hi) 2)
    rw [s3a_chainOpp_link TC N hN hN2 i hi] at h1
    unfold s3a_P
    rw [dif_pos (Nat.lt_of_succ_lt hi), dif_pos hi, h1]
    exact s3a_disc_le_sum TC N hN hN2 edgeOf hinj perms T y _
  · simp

lemma s3a_step (i : ℕ) (hi : i + 1 < N) :
    @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
        (s3a_P TC N hN hN2 edgeOf hinj perms T y i 0)
        (s3a_P TC N hN hN2 edgeOf hinj perms T y (i + 1) 0) ≤
      @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
          (s3a_P TC N hN hN2 edgeOf hinj perms T y i 0)
          (s3a_P TC N hN hN2 edgeOf hinj perms T y i 2) +
        s3a_Cc TC N hN hN2 edgeOf hinj perms T y i +
        @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
          (s3a_P TC N hN hN2 edgeOf hinj perms T y (i + 1) 1)
          (s3a_P TC N hN hN2 edgeOf hinj perms T y (i + 1) 0) := by
  let _ := T.cat0.toPseudoMetricSpace
  unfold s3a_Cc
  rw [if_pos hi]
  exact dist_triangle4 _ _ _ _

lemma s3a_telescope (i₀ : ℕ) : ∀ c, i₀ + c < N →
    @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
        (s3a_P TC N hN hN2 edgeOf hinj perms T y i₀ 0)
        (s3a_P TC N hN hN2 edgeOf hinj perms T y (i₀ + c) 0) ≤
      ∑ c' ∈ Finset.range c,
        (@dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
            (s3a_P TC N hN hN2 edgeOf hinj perms T y (i₀ + c') 0)
            (s3a_P TC N hN hN2 edgeOf hinj perms T y (i₀ + c') 2) +
          s3a_Cc TC N hN hN2 edgeOf hinj perms T y (i₀ + c') +
          @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
            (s3a_P TC N hN hN2 edgeOf hinj perms T y (i₀ + c' + 1) 1)
            (s3a_P TC N hN hN2 edgeOf hinj perms T y (i₀ + c' + 1) 0)) := by
  let _ := T.cat0.toPseudoMetricSpace
  intro c
  induction c with
  | zero =>
    intro _
    simp
  | succ c ih =>
    intro hc
    rw [Finset.sum_range_succ]
    have h1 := ih (by omega)
    have h2 := s3a_step TC N hN hN2 edgeOf hinj perms T y (i₀ + c) (by omega)
    have h3 := dist_triangle (s3a_P TC N hN hN2 edgeOf hinj perms T y i₀ 0)
      (s3a_P TC N hN hN2 edgeOf hinj perms T y (i₀ + c) 0)
      (s3a_P TC N hN hN2 edgeOf hinj perms T y (i₀ + c + 1) 0)
    rw [show i₀ + (c + 1) = i₀ + c + 1 from rfl]
    linarith

lemma s3a_Cc_nonneg (i : ℕ) : 0 ≤ s3a_Cc TC N hN hN2 edgeOf hinj perms T y i := by
  unfold s3a_Cc
  split_ifs
  · exact @dist_nonneg _ T.cat0.toPseudoMetricSpace _ _
  · exact le_rfl

/-- Total transport cost inside block `q`. -/
noncomputable def s3a_W (q : ℕ) : ℝ :=
  ∑ c' ∈ Finset.range (b - 1),
    (@dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
        (s3a_P TC N hN hN2 edgeOf hinj perms T y (q * b + c') 0)
        (s3a_P TC N hN hN2 edgeOf hinj perms T y (q * b + c') 2) +
      s3a_Cc TC N hN hN2 edgeOf hinj perms T y (q * b + c') +
      @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
        (s3a_P TC N hN hN2 edgeOf hinj perms T y (q * b + c' + 1) 1)
        (s3a_P TC N hN hN2 edgeOf hinj perms T y (q * b + c' + 1) 0))

lemma s3a_ext_le (i : Fin n₀) :
    @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
      (s3a_loc TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y i)
      (y (s3a_Phi TC N hN hN2 edgeOf hinj perms (liftCircuitHalfEquiv TC N ⟨.inLeaf i, 0⟩).1)) ≤
      if i.val < N then s3a_W TC N hN hN2 edgeOf hinj perms b T y (i.val / b) else 0 := by
  let _ := T.cat0.toPseudoMetricSpace
  by_cases hi : i.val < N
  · rw [if_pos hi]
    have hq : i.val / b * b + i.val % b = i.val := Nat.div_add_mod' i.val b
    have hqN : i.val / b * b < N := lt_of_le_of_lt (by omega) hi
    have hloc : s3a_loc TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y i =
        s3a_P TC N hN hN2 edgeOf hinj perms T y (i.val / b * b) 0 := by
      unfold s3a_loc s3a_P
      rw [dif_pos hi, dif_pos hqN]
      rfl
    have hlift : y (s3a_Phi TC N hN hN2 edgeOf hinj perms
        (liftCircuitHalfEquiv TC N ⟨.inLeaf i, 0⟩).1) =
        s3a_P TC N hN hN2 edgeOf hinj perms T y i.val 0 := by
      unfold s3a_P
      rw [dif_pos hi]
      rfl
    rw [hloc, hlift]
    have ht := s3a_telescope TC N hN hN2 edgeOf hinj perms T y (i.val / b * b) (i.val % b)
      (by rw [hq]; exact hi)
    rw [hq] at ht
    refine ht.trans ?_
    unfold s3a_W
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by have := Nat.mod_lt i.val (by omega : 0 < b); omega)
    · intro c' _ _
      exact add_nonneg (add_nonneg dist_nonneg (s3a_Cc_nonneg TC N hN hN2 edgeOf hinj perms T y _))
        dist_nonneg
  · rw [if_neg hi]
    unfold s3a_loc
    rw [dif_neg hi]
    exact le_of_eq (dist_self _)

lemma s3a_W_le (q : ℕ) :
    s3a_W TC N hN hN2 edgeOf hinj perms b T y q ≤
      ∑ c ∈ Finset.range b, @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
          (s3a_P TC N hN hN2 edgeOf hinj perms T y (q * b + c) 0)
          (s3a_P TC N hN hN2 edgeOf hinj perms T y (q * b + c) 2) +
        ∑ c ∈ Finset.range b, s3a_Cc TC N hN hN2 edgeOf hinj perms T y (q * b + c) +
        ∑ c ∈ Finset.range b, @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
          (s3a_P TC N hN hN2 edgeOf hinj perms T y (q * b + c) 1)
          (s3a_P TC N hN hN2 edgeOf hinj perms T y (q * b + c) 0) := by
  let _ := T.cat0.toPseudoMetricSpace
  unfold s3a_W
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsub : Finset.range (b - 1) ⊆ Finset.range b := Finset.range_mono (Nat.sub_le b 1)
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ =>
    dist_nonneg (x := s3a_P TC N hN hN2 edgeOf hinj perms T y (q * b + c) 0)
      (y := s3a_P TC N hN hN2 edgeOf hinj perms T y (q * b + c) 2))
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ =>
    s3a_Cc_nonneg TC N hN hN2 edgeOf hinj perms T y (q * b + c))
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · subst hb0
    simp
  have h3 := Finset.sum_range_succ' (fun c => dist
    (s3a_P TC N hN hN2 edgeOf hinj perms T y (q * b + c) 1)
    (s3a_P TC N hN hN2 edgeOf hinj perms T y (q * b + c) 0)) (b - 1)
  rw [show b - 1 + 1 = b by omega] at h3
  simp only [← add_assoc] at h3
  have h4 := dist_nonneg (x := s3a_P TC N hN hN2 edgeOf hinj perms T y (q * b + 0) 1)
    (y := s3a_P TC N hN hN2 edgeOf hinj perms T y (q * b + 0) 0)
  linarith

lemma s3a_Tr_le :
    ∑ i : Fin n₀, @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
      (s3a_loc TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y i)
      (y (s3a_Phi TC N hN hN2 edgeOf hinj perms (liftCircuitHalfEquiv TC N ⟨.inLeaf i, 0⟩).1)) ≤
      b * (∑ i ∈ Finset.range N, (@dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
            (s3a_P TC N hN hN2 edgeOf hinj perms T y i 0)
            (s3a_P TC N hN hN2 edgeOf hinj perms T y i 2) +
          @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
            (s3a_P TC N hN hN2 edgeOf hinj perms T y i 1)
            (s3a_P TC N hN hN2 edgeOf hinj perms T y i 0)) +
        ∑ i ∈ Finset.range N, s3a_Cc TC N hN hN2 edgeOf hinj perms T y i) := by
  let _ := T.cat0.toPseudoMetricSpace
  have hdiv : ∀ q c, c < b → (q * b + c) / b = q := by
    intro q c hc
    rw [add_comm, Nat.add_mul_div_right c q (by omega), Nat.div_eq_of_lt hc, zero_add]
  calc _ ≤ ∑ i : Fin n₀,
        (if i.val < N then s3a_W TC N hN hN2 edgeOf hinj perms b T y (i.val / b) else 0) :=
        Finset.sum_le_sum (fun i _ => s3a_ext_le TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y i)
    _ = ∑ i ∈ Finset.range n₀,
        (if i < N then s3a_W TC N hN hN2 edgeOf hinj perms b T y (i / b) else 0) :=
        Fin.sum_univ_eq_sum_range
          (fun i => if i < N then s3a_W TC N hN hN2 edgeOf hinj perms b T y (i / b) else 0) n₀
    _ = ∑ i ∈ Finset.range N, s3a_W TC N hN hN2 edgeOf hinj perms b T y (i / b) := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
    _ = ∑ q ∈ Finset.range Q, b * s3a_W TC N hN hN2 edgeOf hinj perms b T y q := by
        rw [show Finset.range N = Finset.range (Q * b) by rw [hNQ], s3a_sum_range_mul]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [Finset.sum_congr rfl (fun c hc => by rw [hdiv q c (Finset.mem_range.mp hc)]),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = b * ∑ q ∈ Finset.range Q, s3a_W TC N hN hN2 edgeOf hinj perms b T y q :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg b)
        refine (Finset.sum_le_sum (fun q _ => s3a_W_le TC N hN hN2 edgeOf hinj perms b T y q)).trans
          (le_of_eq ?_)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          show Finset.range N = Finset.range (Q * b) by rw [hNQ], s3a_sum_range_mul,
          s3a_sum_range_mul]
        simp only [Finset.sum_add_distrib]
        ring

lemma s3a_P_eq_port (i : ℕ) (hi : i < N) (k : Fin 3) :
    s3a_P TC N hN hN2 edgeOf hinj perms T y i k =
      y (s3a_E (chainFactorGraph TC N hN hN2) edgeOf hinj perms
        (s3a_port (chainFactorGraph TC N hN hN2)
          (Sum.inl (Fintype.equivFin (ChainVert TC) (.inl (.inLeaf ⟨i, lt_of_lt_of_le hi hN⟩))))
          (s3a_three_inl TC N hN hN2 D₀ _ (by simp [chainIsThree, hi])) k)) := by
  unfold s3a_P
  rw [dif_pos hi]
  exact congrArg y (s3a_Phi_eq_E_port TC N hN hN2 edgeOf hinj perms _ _ rfl _ k rfl)

lemma s3a_leaf_sq_le (i : ℕ) (hi : i < N) :
    (@dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
        (s3a_P TC N hN hN2 edgeOf hinj perms T y i 0)
        (s3a_P TC N hN hN2 edgeOf hinj perms T y i 2) +
      @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
        (s3a_P TC N hN hN2 edgeOf hinj perms T y i 1)
        (s3a_P TC N hN hN2 edgeOf hinj perms T y i 0)) ^ 2 ≤
      2 * s3a_sqp (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y
        (Sum.inl (Fintype.equivFin (ChainVert TC) (.inl (.inLeaf ⟨i, lt_of_lt_of_le hi hN⟩)))) := by
  let _ := T.cat0.toPseudoMetricSpace
  rw [s3a_P_eq_port TC N hN hN2 edgeOf hinj perms T y i hi 0,
    s3a_P_eq_port TC N hN hN2 edgeOf hinj perms T y i hi 1,
    s3a_P_eq_port TC N hN hN2 edgeOf hinj perms T y i hi 2]
  unfold s3a_sqp
  rw [dif_pos (s3a_three_inl TC N hN hN2 D₀ _ (by simp [chainIsThree, hi]))]
  set Y : Fin 3 → T.Carrier := fun k => y (s3a_E (chainFactorGraph TC N hN hN2) edgeOf hinj perms
    (s3a_port (chainFactorGraph TC N hN hN2)
      (Sum.inl (Fintype.equivFin (ChainVert TC) (.inl (.inLeaf ⟨i, lt_of_lt_of_le hi hN⟩))))
      (s3a_three_inl TC N hN hN2 D₀ _ (by simp [chainIsThree, hi])) k)) with hY
  change (dist (Y 0) (Y 2) + dist (Y 1) (Y 0)) ^ 2 ≤
    2 * (dist (Y 0) (Y 1) ^ 2 + dist (Y 1) (Y 2) ^ 2 + dist (Y 2) (Y 0) ^ 2)
  rw [dist_comm (Y 0) (Y 2), dist_comm (Y 1) (Y 0)]
  nlinarith [sq_nonneg (dist (Y 2) (Y 0) - dist (Y 0) (Y 1)), sq_nonneg (dist (Y 1) (Y 2))]

lemma s3a_sqp_sum_nonneg :
    0 ≤ ((subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges : ℝ) *
      (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).toDeg4Graph.energy
        T y := by
  have h := s3a_sum_sqp_eq (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y
  have h0 := Finset.sum_nonneg (fun w (_ : w ∈ Finset.univ) =>
    s3a_sqp_nonneg (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y w)
  linarith

lemma s3a_leaf_sum_le :
    ∑ i ∈ Finset.range N, (@dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
          (s3a_P TC N hN hN2 edgeOf hinj perms T y i 0)
          (s3a_P TC N hN hN2 edgeOf hinj perms T y i 2) +
        @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
          (s3a_P TC N hN hN2 edgeOf hinj perms T y i 1)
          (s3a_P TC N hN hN2 edgeOf hinj perms T y i 0)) ≤
      Real.sqrt ((N : ℝ) * (2 * (2 *
        (((subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges : ℝ) *
          (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).toDeg4Graph.energy
            T y)))) := by
  let _ := T.cat0.toPseudoMetricSpace
  rw [← Fin.sum_univ_eq_sum_range (fun i => dist (s3a_P TC N hN hN2 edgeOf hinj perms T y i 0)
      (s3a_P TC N hN hN2 edgeOf hinj perms T y i 2) +
    dist (s3a_P TC N hN hN2 edgeOf hinj perms T y i 1)
      (s3a_P TC N hN hN2 edgeOf hinj perms T y i 0)) N]
  refine (s3a_sum_le_sqrt Finset.univ _).trans (Real.sqrt_le_sqrt ?_)
  rw [Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
  let ι : Fin N → SubVert (chainFactorGraph TC N hN hN2) D₀ := fun i =>
    Sum.inl (Fintype.equivFin (ChainVert TC) (.inl (.inLeaf ⟨i.val, lt_of_lt_of_le i.isLt hN⟩)))
  have hι : Function.Injective ι := by
    intro i j h
    have h1 := (Fintype.equivFin (ChainVert TC)).injective (Sum.inl.inj h)
    have h2 := CircuitVert.inLeaf.inj (Sum.inl.inj h1)
    have h3 := congrArg Fin.val h2
    exact Fin.ext h3
  calc _ ≤ ∑ i : Fin N, 2 * s3a_sqp (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y (ι i) :=
        Finset.sum_le_sum (fun i _ => s3a_leaf_sq_le TC N hN hN2 edgeOf hinj perms T y i i.isLt)
    _ = 2 * ∑ i : Fin N, s3a_sqp (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y (ι i) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ∑ w, s3a_sqp (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y w :=
        mul_le_mul_of_nonneg_left (s3a_sum_comp_le ι hι _
          (s3a_sqp_nonneg (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y)) (by norm_num)
    _ = _ := by rw [s3a_sum_sqp_eq]

lemma s3a_chain_sum_le :
    ∑ i ∈ Finset.range N, s3a_Cc TC N hN hN2 edgeOf hinj perms T y i ≤
      Real.sqrt ((32 * (N : ℝ)) * (2 *
        (((subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges : ℝ) *
          (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).toDeg4Graph.energy
            T y))) := by
  let _ := T.cat0.toPseudoMetricSpace
  classical
  have hdisj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint (s3a_F TC N hN hN2 edgeOf) := by
    intro i _ i' _ hne
    refine Finset.disjoint_left.mpr (fun r hr hr' => ?_)
    unfold s3a_F at hr hr'
    split_ifs at hr hr' with h1 h2
    · have e1 := (Finset.mem_filter.mp hr).2
      have e2 := (Finset.mem_filter.mp hr').2
      exact hne (s3a_link_injective TC N hN hN2 i i' h1 h2 (e1.symm.trans e2))
    all_goals simp at hr hr'
  have hcardF : ∀ i, (s3a_F TC N hN hN2 edgeOf i).card ≤ 1 := by
    intro i
    unfold s3a_F
    split_ifs
    · exact Finset.card_le_one.mpr (fun a ha a' ha' =>
        hinj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp ha').2.symm))
    · simp
  set R := (Finset.range N).biUnion (s3a_F TC N hN hN2 edgeOf) with hRdef
  have hR : R.card ≤ N := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ i ∈ Finset.range N, (s3a_F TC N hN hN2 edgeOf i).card
        ≤ ∑ _i ∈ Finset.range N, 1 := Finset.sum_le_sum (fun i _ => hcardF i)
      _ = N := by simp
  let cs : Fin D₀ × Fin 32 → ℝ := fun x =>
    dist (y (s3a_E (chainFactorGraph TC N hN hN2) edgeOf hinj perms (Sum.inr (x.1, x.2, 0))))
      (y (s3a_E (chainFactorGraph TC N hN hN2) edgeOf hinj perms (Sum.inr (x.1, x.2, 1))))
  have hsq : ∑ x ∈ R ×ˢ (Finset.univ : Finset (Fin 32)), cs x ^ 2 ≤
      2 * (((subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges : ℝ) *
        (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).toDeg4Graph.energy
          T y) := by
    rw [← s3a_sum_sqp_eq, Fintype.sum_sum_type]
    have h0 := Finset.sum_nonneg (fun w (_ : w ∈ Finset.univ) =>
      s3a_sqp_nonneg (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y (Sum.inl w))
    have h1 : ∑ x ∈ R ×ˢ (Finset.univ : Finset (Fin 32)), cs x ^ 2 ≤
        ∑ x : Fin D₀ × Fin 32,
          s3a_sqp (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y (Sum.inr x) :=
      (Finset.sum_le_sum (fun x _ =>
        s3a_side_sq_le_sqp (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y x.1 x.2)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => s3a_sqp_nonneg _ edgeOf hinj perms T y _))
    linarith
  have hcard : ((R ×ˢ (Finset.univ : Finset (Fin 32))).card : ℝ) ≤ 32 * N := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have : R.card * 32 ≤ 32 * N := by omega
    exact_mod_cast this
  calc _ ≤ ∑ i ∈ Finset.range N, ∑ r ∈ s3a_F TC N hN hN2 edgeOf i,
        s3a_CS (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y r :=
        Finset.sum_le_sum (fun i _ => s3a_Cc_le TC N hN hN2 edgeOf hinj perms T y i)
    _ = ∑ r ∈ R, s3a_CS (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y r :=
        (Finset.sum_biUnion hdisj).symm
    _ = ∑ x ∈ R ×ˢ (Finset.univ : Finset (Fin 32)), cs x :=
        (Finset.sum_product R Finset.univ cs).symm
    _ ≤ Real.sqrt (((R ×ˢ (Finset.univ : Finset (Fin 32))).card : ℝ) *
        ∑ x ∈ R ×ˢ (Finset.univ : Finset (Fin 32)), cs x ^ 2) := s3a_sum_le_sqrt _ _
    _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul hcard hsq
        (Finset.sum_nonneg (fun x _ => sq_nonneg _)) (by positivity))

/-- `walks.md` (13) (argument order with `T y` before `hx`). -/
theorem s3a_circuit_price_upper_aux (hx : ∃ x, TC.eval x = true) :
    T.price (circuitTensor TC hx (s3a_loc TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y)) ≤
      (((subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges : ℝ) +
        15 * b * Real.sqrt ((N : ℝ) *
          (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges)) *
        Real.sqrt ((subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj
          perms).toDeg4Graph.energy T y) := by
  set E₂ := ((subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges : ℝ)
    with hE₂
  set En := (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj
    perms).toDeg4Graph.energy T y with hEn
  have hP := s3a_price_le_tau_add TC N hN hN2 edgeOf hinj perms Q b hNQ hb hx T y
  have hτ := s3a_sum_tau_le (chainFactorGraph TC N hN hN2) edgeOf hinj perms T y
  have hTr := s3a_Tr_le TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y
  have hL := s3a_leaf_sum_le TC N hN hN2 edgeOf hinj perms T y
  have hC := s3a_chain_sum_le TC N hN hN2 edgeOf hinj perms T y
  have hX : 0 ≤ E₂ * En := s3a_sqp_sum_nonneg TC N hN hN2 edgeOf hinj perms T y
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hs : Real.sqrt ((N : ℝ) * (E₂ * En)) = Real.sqrt ((N : ℝ) * E₂) * Real.sqrt En := by
    rw [← mul_assoc]
    exact Real.sqrt_mul (mul_nonneg hN0 (Nat.cast_nonneg _)) En
  have hL' : Real.sqrt ((N : ℝ) * (2 * (2 * (E₂ * En)))) =
      2 * Real.sqrt ((N : ℝ) * (E₂ * En)) := by
    rw [show (N : ℝ) * (2 * (2 * (E₂ * En))) = 2 ^ 2 * ((N : ℝ) * (E₂ * En)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hC' : Real.sqrt ((32 * (N : ℝ)) * (2 * (E₂ * En))) =
      8 * Real.sqrt ((N : ℝ) * (E₂ * En)) := by
    rw [show (32 * (N : ℝ)) * (2 * (E₂ * En)) = 8 ^ 2 * ((N : ℝ) * (E₂ * En)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hL'] at hL
  rw [hC'] at hC
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hsq0 : 0 ≤ Real.sqrt ((N : ℝ) * (E₂ * En)) := Real.sqrt_nonneg _
  have hTr' : ∑ i : Fin n₀, @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
      (s3a_loc TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y i)
      (y (s3a_Phi TC N hN hN2 edgeOf hinj perms (liftCircuitHalfEquiv TC N ⟨.inLeaf i, 0⟩).1)) ≤
      15 * b * Real.sqrt ((N : ℝ) * (E₂ * En)) := by
    refine hTr.trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add hL hC) hb0
    nlinarith
  rw [hs] at hTr'
  nlinarith

end S3aUpperDev

section S3aUpperFinal

variable {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (hN2 : 2 ≤ N) {D₀ : ℕ}
  (edgeOf : Fin D₀ → Fin (chainFactorGraph TC N hN hN2).numEdges)
  (hinj : Function.Injective edgeOf) (perms : Fin 16 → Equiv.Perm (Fin D₀))
  (Q b : ℕ) (hNQ : N = Q * b) (hb : 1 ≤ b)

/-- `walks.md` (13): with the bank bits moved to their block sites, the circuit tensor's price is
at most `(M + 15 b √(N M)) √E_H`, where `M` is the number of edge sites of `G₂`. -/
theorem s3a_circuit_price_upper (hx : ∃ x, TC.eval x = true) (T : TestSpace)
    (y : Fin (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges →
      T.Carrier) :
    T.price (circuitTensor TC hx (s3a_loc TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y)) ≤
      (((subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges : ℝ) +
        15 * b * Real.sqrt ((N : ℝ) *
          (subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj perms).numEdges)) *
        Real.sqrt ((subdivideMatchGraph (chainFactorGraph TC N hN hN2) edgeOf hinj
          perms).toDeg4Graph.energy T y) :=
  s3a_circuit_price_upper_aux TC N hN hN2 edgeOf hinj perms Q b hNQ hb T y hx

end S3aUpperFinal

/-! ## Part 3: pinned lower bound `(14)` for a fixed shift vector -/

/-- Generic local-image criterion: if every leg value of `T₁` is a function `Ψ` of the `T₂` legs
placed at the same site, and `T₂.entry b = T₁.entry (Ψ ∘ b)`, then `T₂` is a local image of `T₁`. -/
lemma s3a_isLocalImage_of_legFun {Y : Type*} (T₁ T₂ : PlacedTensor Y)
    (Ψ : (i : Fin T₁.numLegs) →
      ((j : {j : Fin T₂.numLegs // T₂.loc j = T₁.loc i}) → Fin (T₂.dim j.1)) → Fin (T₁.dim i))
    (h : ∀ b, T₂.entry b = T₁.entry (fun i => Ψ i (fun j => b j.1))) :
    IsLocalImage T₁ T₂ := by
  classical
  refine ⟨Finset.univ.image T₁.loc ∪ Finset.univ.image T₂.loc,
    fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
  refine ⟨fun y bY aY => if ∀ i : {i : Fin T₁.numLegs // T₁.loc i = y},
      aY i = Ψ i.1 (fun j => bY ⟨j.1, j.2.trans i.2⟩) then 1 else 0, fun b => ?_⟩
  let a₀ : (i : Fin T₁.numLegs) → Fin (T₁.dim i) := fun i => Ψ i (fun j => b j.1)
  rw [h b, Finset.sum_eq_single a₀]
  · rw [Finset.prod_eq_one, mul_one]
    intro y _
    beta_reduce
    rw [if_pos]
    intro i
    rfl
  · intro a _ ha
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    rw [Finset.prod_eq_zero (i := T₁.loc i)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))), mul_zero]
    beta_reduce
    rw [if_neg]
    intro hall
    exact hi (hall ⟨i, rfl⟩)
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- A product of `ZMod 2` values is the indicator that all of them equal `1`. -/
private lemma s3a_lb_prod_zmod2 {ι : Type*} [Fintype ι] (f : ι → ZMod 2)
    [Decidable (∀ i, f i = 1)] :
    ∏ i, f i = if ∀ i, f i = 1 then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ => h i
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have h0 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
    exact Finset.prod_eq_zero (Finset.mem_univ i) (h0 _ hi)

/-- Base-`2^t` digit reconstruction (copy of the private `base_two_pow_sum_eq`). -/
private lemma s3a_lb_base_two_pow_sum_eq (k t v : ℕ) (hv : v < 2 ^ (k * t)) :
    (∑ j : Fin k, ((v / 2 ^ ((k - 1 - j.val) * t)) % 2 ^ t) * 2 ^ ((k - 1 - j.val) * t)) =
      v := by
  induction k generalizing v with
  | zero =>
    simp only [zero_mul, pow_zero] at hv
    simp [show v = 0 by omega]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero]
    have hpow : 0 < 2 ^ (k * t) := Nat.two_pow_pos _
    have hdiv_lt : v / 2 ^ (k * t) < 2 ^ t := by
      rw [Nat.succ_mul, pow_add] at hv
      exact Nat.div_lt_of_lt_mul (by linarith)
    have htail : (∑ j : Fin k,
        ((v / 2 ^ ((k - 1 - j.val) * t)) % 2 ^ t) * 2 ^ ((k - 1 - j.val) * t)) =
        v % 2 ^ (k * t) := by
      have hcongr : ∀ j : Fin k,
          (v / 2 ^ ((k - 1 - j.val) * t)) % 2 ^ t =
            ((v % 2 ^ (k * t)) / 2 ^ ((k - 1 - j.val) * t)) % 2 ^ t := by
        intro j
        have hexp : k * t = (k - 1 - j.val) * t + (j.val + 1) * t := by
          have : k = (k - 1 - j.val) + (j.val + 1) := by omega
          calc k * t = ((k - 1 - j.val) + (j.val + 1)) * t := by rw [← this]
            _ = (k - 1 - j.val) * t + (j.val + 1) * t := Nat.add_mul _ _ _
        have hlt_j : 1 ≤ j.val + 1 := by omega
        have hsplit := Nat.div_add_mod v (2 ^ (k * t))
        have hdiv_mod : v / 2 ^ ((k - 1 - j.val) * t) =
            (v / 2 ^ (k * t)) * 2 ^ ((j.val + 1) * t) +
              (v % 2 ^ (k * t)) / 2 ^ ((k - 1 - j.val) * t) := by
          have hpow1 : 0 < 2 ^ ((k - 1 - j.val) * t) := Nat.two_pow_pos _
          have hpow2 : 2 ^ (k * t) = 2 ^ ((k - 1 - j.val) * t) * 2 ^ ((j.val + 1) * t) := by
            rw [← pow_add, ← hexp]
          calc v / 2 ^ ((k - 1 - j.val) * t)
              = (2 ^ ((k - 1 - j.val) * t) * ((v / 2 ^ (k * t)) * 2 ^ ((j.val + 1) * t)) +
                  v % 2 ^ (k * t)) / 2 ^ ((k - 1 - j.val) * t) := by
                  rw [mul_left_comm _ (v / 2 ^ (k * t)), ← hpow2,
                    show (v / 2 ^ (k * t)) * 2 ^ (k * t) =
                    v - v % 2 ^ (k * t) from by rw [mul_comm]; omega, Nat.sub_add_cancel
                    (Nat.mod_le v _)]
            _ = _ := by
                rw [Nat.mul_add_div hpow1]
        have hj1 : (j.val + 1) * t = t + j.val * t := by ring
        rw [hdiv_mod, hj1, pow_add, ← mul_assoc, mul_comm _ (2 ^ t), mul_assoc,
          Nat.mul_add_mod_self_left]
      calc (∑ j : Fin k,
            ((v / 2 ^ ((k - 1 - j.val) * t)) % 2 ^ t) * 2 ^ ((k - 1 - j.val) * t))
          = ∑ j : Fin k,
              (((v % 2 ^ (k * t)) / 2 ^ ((k - 1 - j.val) * t)) % 2 ^ t) *
                2 ^ ((k - 1 - j.val) * t) :=
            Finset.sum_congr rfl fun j _ => by rw [hcongr j]
        _ = v % 2 ^ (k * t) := ih (v % 2 ^ (k * t)) (Nat.mod_lt _ hpow)
    have hcongr' : ∀ x : Fin k, k - (x.val + 1) = k - 1 - x.val := fun _ => by omega
    have htail' : (∑ x : Fin k,
        ((v / 2 ^ ((k - (x.val + 1)) * t)) % 2 ^ t) * 2 ^ ((k - (x.val + 1)) * t)) =
        v % 2 ^ (k * t) := by
      simpa only [hcongr'] using htail
    rw [htail', Nat.mod_eq_of_lt hdiv_lt, mul_comm (v / 2 ^ (k * t)), Nat.div_add_mod]

/-- Base-`2^t` digits of an encoded vector: `∑ v j 2^((k-1-j)t)` is some `w < 2^(kt)` whose
`j`-th big-endian base-`2^t` digit is `v j`. -/
private lemma s3a_lb_enc_spec (k t : ℕ) (v : Fin k → ℕ) (hv : ∀ j, v j < 2 ^ t) :
    ∃ w : Fin (2 ^ (k * t)), (∑ j : Fin k, v j * 2 ^ ((k - 1 - j.val) * t)) = w.val ∧
      ∀ j : Fin k, w.val / 2 ^ ((k - 1 - j.val) * t) % 2 ^ t = v j := by
  let dec : Fin (2 ^ (k * t)) → (Fin k → Fin (2 ^ t)) := fun w j =>
    ⟨w.val / 2 ^ ((k - 1 - j.val) * t) % 2 ^ t, Nat.mod_lt _ (Nat.two_pow_pos t)⟩
  have henc : ∀ w : Fin (2 ^ (k * t)),
      (∑ j : Fin k, (dec w j).val * 2 ^ ((k - 1 - j.val) * t)) = w.val :=
    fun w => s3a_lb_base_two_pow_sum_eq k t w.val w.isLt
  have hinj : Function.Injective dec := by
    intro w₁ w₂ h
    apply Fin.ext
    rw [← henc w₁, ← henc w₂, h]
  have hcard : Fintype.card (Fin (2 ^ (k * t))) = Fintype.card (Fin k → Fin (2 ^ t)) := by
    simp only [Fintype.card_fin, Fintype.card_fun]
    rw [← pow_mul, mul_comm]
  obtain ⟨w, hw⟩ := ((Fintype.bijective_iff_injective_and_card dec).mpr ⟨hinj, hcard⟩).2
    (fun j => ⟨v j, hv j⟩)
  refine ⟨w, ?_, fun j => ?_⟩
  · rw [← henc w, hw]
  · have := congrArg (fun u => (u j).val) hw
    exact this

/-- `ShiftTableTest` acceptance for an input whose shift fields read as the valid shifts `sv`. -/
private lemma s3a_lb_stt_iff (k t b M m : ℕ) (hM : 4 ≤ M) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hb : 1 ≤ b) (hmdef : m = (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) (hm : 2 ≤ m)
    (x : Fin M → Bool) (f : ℕ → Bool)
    (hf : ∀ q, (if hq : q < M then x ⟨q, hq⟩ else false) = f q) (sv : Fin k → Fin m)
    (hsh : ∀ j : Fin k, readBigEndian (Nat.clog 2 M) f
      (k * m * b + m * 2 ^ (k * t) + j.val * Nat.clog 2 M) = (sv j).val) :
    ShiftTableTest k t b M x = true ↔ ∀ (i : Fin m) (a : Fin (b / t)),
      f (k * m * b + i.val * 2 ^ (k * t) + (List.finRange k).foldl (fun acc j =>
        acc * 2 ^ t + readBigEndian t f ((j.val * m + (i.val + (sv j).val) % m) * b +
          a.val * t)) 0) = true := by
  have hbad : ¬ (M < 4 ∨ t = 0 ∨ k = 0 ∨ b = 0) := by omega
  have hm_not : ¬ m < 2 := by omega
  have hall : ((List.finRange k).all fun _ => true) = true :=
    List.all_eq_true.mpr fun _ _ => rfl
  subst hmdef
  unfold ShiftTableTest
  simp only [hf, hbad, hm_not, hsh, Fin.is_lt, decide_true, ↓reduceIte, hall,
    List.all_eq_true, List.mem_finRange, forall_const, Bool.not_true,
    Bool.false_eq_true]


/-- `walks.md` §3 (14) per fixed shift vector `s`: pinning the shift bits to `s` and row `i`'s truth
table to `A i`, the circuit tensor has the row-by-row, chunk-by-chunk product of the `kLegTensor`s
as a local image, so its price is at least `b (1 - ε) ∑_i J(row i block sites)`. -/
theorem s3a_circuit_price_lower (k t b M m : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) (hb : 1 ≤ b)
    (htb : t ∣ b) (hmdef : m = (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) (hm : 2 ≤ m)
    (TC : TrimCircuit (shiftTestNumInputs k t b M))
    (hTC : ∀ x : Fin (shiftTestNumInputs k t b M) → Bool, TC.eval x =
      ShiftTableTest k t b M (fun p => if h : p.val < shiftTestNumInputs k t b M then
        x ⟨p.val, h⟩ else false))
    (hx : ∃ x, TC.eval x = true) (T : TestSpace)
    (loc : Fin (shiftTestNumInputs k t b M) → T.Carrier) (z : Fin k → Fin m → T.Carrier)
    (hloc : ∀ (i : Fin (shiftTestNumInputs k t b M)) (j : Fin k) (p : Fin m) (c : ℕ), c < b →
      i.val = (j.val * m + p.val) * b + c → loc i = z j p)
    (s : Fin k → Fin m) (ε : ℝ)
    (A : Fin m → (Fin k → Fin (2 ^ t)) → ZMod 2) (hA : ∀ i, ∃ a, A i a ≠ 0)
    (hAε : ∀ i : Fin m, (1 - ε) * J_centerSum T (fun j => z j (i + s j)) ≤
      T.price (kLegTensor (fun j => z j (i + s j)) t (A i) (hA i)) / (t : ℝ)) :
    (b : ℝ) * (1 - ε) * ∑ i : Fin m, J_centerSum T (fun j => z j (i + s j)) ≤
      T.price (circuitTensor TC hx loc) := by
  classical
  -- Numerology.
  have hm0 : 0 < m := by omega
  have hN : shiftTestNumInputs k t b M =
      k * m * b + m * 2 ^ (k * t) + k * Nat.clog 2 M := by
    rw [hmdef]; rfl
  have hDpos : 0 < 2 ^ (k * t) := Nat.two_pow_pos _
  have h2t : 0 < 2 ^ t := Nat.two_pow_pos _
  have hbt : t ≤ b := Nat.le_of_dvd hb htb
  have hRpos : 0 < b / t := Nat.div_pos hbt ht
  have hRt : b / t * t = b := Nat.div_mul_cancel htb
  have hmM : m * (k * b + 2 ^ (k * t)) ≤ M - k * Nat.clog 2 M := by
    rw [hmdef]; exact Nat.div_mul_le_self _ _
  have hkb1 : 1 ≤ k * b := Nat.mul_le_mul hk hb
  have hkt : 1 ≤ k * t := Nat.mul_le_mul hk ht
  have hD2 : 2 ≤ 2 ^ (k * t) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (k * t) := Nat.pow_le_pow_right (by norm_num) hkt
  have h6 : 2 * 3 ≤ m * (k * b + 2 ^ (k * t)) := Nat.mul_le_mul hm (by omega)
  have hM4 : 4 ≤ M := by omega
  have hmleM : m ≤ M := by
    have := Nat.le_mul_of_pos_right m (by omega : 0 < k * b + 2 ^ (k * t))
    omega
  have hMh : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
  have hhpos : 0 < Nat.clog 2 M := by
    rcases Nat.eq_zero_or_pos (Nat.clog 2 M) with h0 | h0
    · rw [h0] at hMh; simp at hMh; omega
    · exact h0
  have hNM : shiftTestNumInputs k t b M ≤ M :=
    shiftTestNumInputs_le k t b M hk hb (by rw [← hmdef]; exact hm)
  have hsubadd : ∀ x y : Fin m, x - y + y = x := by
    intro x y
    have := y.isLt
    apply Fin.ext
    rw [Fin.val_add, Fin.val_sub, Nat.mod_add_mod,
      show m - y.val + x.val + y.val = x.val + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt x.isLt]
  have haddsub : ∀ x y : Fin m, x + y - y = x := by
    intro x y
    have := y.isLt
    apply Fin.ext
    rw [Fin.val_sub, Fin.val_add, Nat.add_mod_mod,
      show m - y.val + (x.val + y.val) = x.val + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt x.isLt]
  -- The target tensor: product over (row, chunk) of `kLegTensor`s.
  let F : Fin (m * (b / t)) → PlacedTensor T.Carrier := fun q =>
    kLegTensor (fun j => z j ((finProdFinEquiv.symm q).1 + s j)) t
      (A (finProdFinEquiv.symm q).1) (hA _)
  let leg : Fin m → Fin (b / t) → Fin k → Fin (finProdTensor F).numLegs := fun i a j =>
    (finProdTensorLegEquiv F).symm ⟨finProdFinEquiv (i, a), j⟩
  have hlegloc : ∀ i a j, (finProdTensor F).loc (leg i a j) = z j (i + s j) := by
    intro i a j
    change (finProdTensor F).loc ((finProdTensorLegEquiv F).symm ⟨finProdFinEquiv (i, a), j⟩) = _
    rw [finProdTensorLegEquiv_loc, Equiv.apply_symm_apply]
    change z j ((finProdFinEquiv.symm (finProdFinEquiv (i, a))).1 + s j) = _
    rw [Equiv.symm_apply_apply]
  have hlegdim : ∀ i a j, (finProdTensor F).dim (leg i a j) = 2 ^ t := by
    intro i a j
    change (finProdTensor F).dim ((finProdTensorLegEquiv F).symm ⟨finProdFinEquiv (i, a), j⟩) = _
    rw [finProdTensorLegEquiv_dim, Equiv.apply_symm_apply]
    rfl
  -- Decoding of bank offsets.
  let jOf : ℕ → Fin k := fun q => ⟨q / (m * b) % k, Nat.mod_lt _ (by omega)⟩
  let pOf : ℕ → Fin m := fun q => ⟨q / b % m, Nat.mod_lt _ hm0⟩
  let aOf : ℕ → Fin (b / t) := fun q => ⟨q % b / t % (b / t), Nat.mod_lt _ hRpos⟩
  let cOf : ℕ → ℕ := fun q => q % b % t
  let legOf : ℕ → Fin (finProdTensor F).numLegs := fun q =>
    leg (pOf q - s (jOf q)) (aOf q) (jOf q)
  have hdecomp : ∀ q : ℕ, q < k * m * b →
      q = (q / (m * b) % k * m + q / b % m) * b + q % b := by
    intro q hq
    have hlt : q / (m * b) < k :=
      Nat.div_lt_of_lt_mul (by calc q < k * m * b := hq
                                  _ = m * b * k := by ring)
    rw [Nat.mod_eq_of_lt hlt]
    have e1 := Nat.div_add_mod q b
    have e2 := Nat.div_add_mod (q / b) m
    rw [Nat.div_div_eq_div_mul, mul_comm b m] at e2
    generalize q / (m * b) = X at e2 ⊢
    generalize q / b % m = Y at e2 ⊢
    generalize q % b = Z at e1 ⊢
    generalize q / b = Q at e1 e2 ⊢
    subst e1 e2
    ring
  have hbankloc : ∀ (l : Fin (shiftTestNumInputs k t b M)) (_ : l.val < k * m * b),
      (finProdTensor F).loc (legOf l.val) = loc l := by
    intro l hl
    rw [hloc l (jOf l.val) (pOf l.val) (l.val % b) (Nat.mod_lt _ (by omega))
      (hdecomp l.val hl)]
    change (finProdTensor F).loc (leg (pOf l.val - s (jOf l.val)) (aOf l.val) (jOf l.val)) = _
    rw [hlegloc, hsubadd]
  -- Pinned (constant) bits: truth tables and shifts.
  let cb : ℕ → Bool := fun q =>
    if q < k * m * b + m * 2 ^ (k * t) then
      decide (A ⟨(q - k * m * b) / 2 ^ (k * t) % m, Nat.mod_lt _ hm0⟩
        (fun j => ⟨(q - k * m * b) % 2 ^ (k * t) / 2 ^ ((k - 1 - j.val) * t) % 2 ^ t,
          Nat.mod_lt _ h2t⟩) = 1)
    else Nat.testBit (s ⟨(q - k * m * b - m * 2 ^ (k * t)) / Nat.clog 2 M % k,
        Nat.mod_lt _ (by omega)⟩).val
      (Nat.clog 2 M - 1 - (q - k * m * b - m * 2 ^ (k * t)) % Nat.clog 2 M)
  let Ψ : (l : Fin (shiftTestNumInputs k t b M)) →
      ((j : {j : Fin (finProdTensor F).numLegs // (finProdTensor F).loc j = loc l}) →
        Fin ((finProdTensor F).dim j.1)) → Fin 2 := fun l g =>
    if hl : l.val < k * m * b then
      (if Nat.testBit (g ⟨legOf l.val, hbankloc l hl⟩).val (t - 1 - cOf l.val) then 1 else 0)
    else (if cb l.val then 1 else 0)
  have hcong : ∀ (i₁ i₂ : Fin m) (v₁ v₂ : Fin k → Fin (2 ^ t)), i₁.val = i₂.val →
      (∀ j, (v₁ j).val = (v₂ j).val) → A i₁ v₁ = A i₂ v₂ := by
    intro i₁ i₂ v₁ v₂ h1 h2
    obtain rfl := Fin.ext h1
    obtain rfl := funext fun j => Fin.ext (h2 j)
    rfl
  have himg : IsLocalImage (circuitTensor TC hx loc) (finProdTensor F) := by
    refine s3a_isLocalImage_of_legFun _ _ Ψ ?_
    intro bb
    let w : Fin m → Fin (b / t) → Fin k → ℕ := fun i a j => (bb (leg i a j)).val
    have hw : ∀ i a j, w i a j < 2 ^ t := fun i a j =>
      lt_of_lt_of_eq (bb (leg i a j)).isLt (hlegdim i a j)
    let vec : Fin m → Fin (b / t) → Fin k → Fin (2 ^ t) := fun i a j => ⟨w i a j, hw i a j⟩
    let bitF : ℕ → Bool := fun q =>
      if q < k * m * b then Nat.testBit (bb (legOf q)).val (t - 1 - cOf q) else cb q
    let f : ℕ → Bool := fun q => if q < shiftTestNumInputs k t b M then bitF q else false
    have hxb : (fun l : Fin (shiftTestNumInputs k t b M) =>
        decide ((Ψ l (fun j => bb j.1)).val = 1)) = fun l => bitF l.val := by
      funext l
      have key : ∀ c : Bool, decide ((if c = true then (1 : Fin 2) else 0).val = 1) = c := by
        decide
      by_cases hl : l.val < k * m * b
      · simp only [Ψ, bitF, hl, ↓reduceDIte, ↓reduceIte]
        exact key _
      · simp only [Ψ, bitF, hl, ↓reduceDIte, ↓reduceIte]
        exact key _
    have hf : ∀ q, (if hq : q < M then (fun p : Fin M =>
        if h : p.val < shiftTestNumInputs k t b M then
          (fun l : Fin (shiftTestNumInputs k t b M) => bitF l.val) ⟨p.val, h⟩ else false)
          ⟨q, hq⟩ else false) = f q := by
      intro q
      simp only [f]
      split_ifs <;> first | rfl | omega
    have hsh : ∀ j : Fin k, readBigEndian (Nat.clog 2 M) f
        (k * m * b + m * 2 ^ (k * t) + j.val * Nat.clog 2 M) = (s j).val := by
      intro j
      have hsj : (s j).val < 2 ^ Nat.clog 2 M := by have := (s j).isLt; omega
      rw [← readBigEndian_testBit (Nat.clog 2 M) (s j).val hsj
        (k * m * b + m * 2 ^ (k * t) + j.val * Nat.clog 2 M)]
      apply readBigEndian_congr
      intro c hc
      have hjk : j.val * Nat.clog 2 M + Nat.clog 2 M ≤ k * Nat.clog 2 M := by
        have := Nat.mul_le_mul_right (Nat.clog 2 M) (Nat.succ_le_of_lt j.isLt)
        rwa [Nat.succ_mul] at this
      have hlt : k * m * b + m * 2 ^ (k * t) + j.val * Nat.clog 2 M + c <
          shiftTestNumInputs k t b M := by omega
      have hnb : ¬ (k * m * b + m * 2 ^ (k * t) + j.val * Nat.clog 2 M + c < k * m * b) := by
        omega
      have hnt : ¬ (k * m * b + m * 2 ^ (k * t) + j.val * Nat.clog 2 M + c <
          k * m * b + m * 2 ^ (k * t)) := by omega
      have hin : k * m * b + m * 2 ^ (k * t) + j.val * Nat.clog 2 M ≤
            k * m * b + m * 2 ^ (k * t) + j.val * Nat.clog 2 M + c ∧
          k * m * b + m * 2 ^ (k * t) + j.val * Nat.clog 2 M + c <
            k * m * b + m * 2 ^ (k * t) + j.val * Nat.clog 2 M + Nat.clog 2 M := by omega
      simp only [f, bitF, cb, hlt, hnb, hnt, hin, ↓reduceIte]
      have e1 : k * m * b + m * 2 ^ (k * t) + j.val * Nat.clog 2 M + c - k * m * b -
          m * 2 ^ (k * t) = c + j.val * Nat.clog 2 M := by omega
      have e2 : k * m * b + m * 2 ^ (k * t) + j.val * Nat.clog 2 M + c -
          (k * m * b + m * 2 ^ (k * t) + j.val * Nat.clog 2 M) = c := by omega
      rw [e2]
      congr 1
      · exact congrArg (fun x => (s x).val) (Fin.ext (by
          change (k * m * b + m * 2 ^ (k * t) + j.val * Nat.clog 2 M + c - k * m * b -
            m * 2 ^ (k * t)) / Nat.clog 2 M % k = j.val
          rw [e1, Nat.add_mul_div_right _ _ hhpos, Nat.div_eq_of_lt hc, zero_add,
            Nat.mod_eq_of_lt j.isLt]))
      · rw [e1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    have hiff := s3a_lb_stt_iff k t b M m hM4 ht hk hb hmdef hm
      (fun p : Fin M => if h : p.val < shiftTestNumInputs k t b M then
        (fun l : Fin (shiftTestNumInputs k t b M) => bitF l.val) ⟨p.val, h⟩ else false)
      f hf s hsh
    have hread : ∀ (i : Fin m) (a : Fin (b / t)) (j : Fin k),
        readBigEndian t f ((j.val * m + (i.val + (s j).val) % m) * b + a.val * t) =
          w i a j := by
      intro i a j
      have hpv : (i.val + (s j).val) % m = (i + s j).val := (Fin.val_add i (s j)).symm
      rw [hpv, ← readBigEndian_testBit t (w i a j) (hw i a j)
        ((j.val * m + (i + s j).val) * b + a.val * t)]
      apply readBigEndian_congr
      intro c hc
      have hatc : a.val * t + c < b := by
        have := Nat.mul_le_mul_right t (Nat.succ_le_of_lt a.isLt)
        rw [Nat.succ_mul, hRt] at this
        omega
      have hX : j.val * m + (i + s j).val + 1 ≤ k * m := by
        have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt j.isLt)
        rw [Nat.succ_mul] at this
        have := (i + s j).isLt
        omega
      have hXb := Nat.mul_le_mul_right b hX
      have hXe : (j.val * m + (i + s j).val + 1) * b =
          (j.val * m + (i + s j).val) * b + b := by ring
      have hqlt : (j.val * m + (i + s j).val) * b + a.val * t + c < k * m * b := by omega
      have hqN : (j.val * m + (i + s j).val) * b + a.val * t + c <
          shiftTestNumInputs k t b M := by omega
      have hin : (j.val * m + (i + s j).val) * b + a.val * t ≤
            (j.val * m + (i + s j).val) * b + a.val * t + c ∧
          (j.val * m + (i + s j).val) * b + a.val * t + c <
            (j.val * m + (i + s j).val) * b + a.val * t + t := by omega
      simp only [f, bitF, hqN, hqlt, hin, and_self, ↓reduceIte]
      have hqe : (j.val * m + (i + s j).val) * b + a.val * t + c =
          (a.val * t + c) + (j.val * m + (i + s j).val) * b := by ring
      have hmodb : ((j.val * m + (i + s j).val) * b + a.val * t + c) % b = a.val * t + c := by
        rw [hqe, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hatc]
      have hdivb : ((j.val * m + (i + s j).val) * b + a.val * t + c) / b =
          j.val * m + (i + s j).val := by
        rw [hqe, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hatc, zero_add]
      have hj : jOf ((j.val * m + (i + s j).val) * b + a.val * t + c) = j := by
        apply Fin.ext
        change ((j.val * m + (i + s j).val) * b + a.val * t + c) / (m * b) % k = j.val
        rw [mul_comm m b, ← Nat.div_div_eq_div_mul, hdivb, add_comm,
          Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt (i + s j).isLt, zero_add,
          Nat.mod_eq_of_lt j.isLt]
      have hp : pOf ((j.val * m + (i + s j).val) * b + a.val * t + c) = i + s j := by
        apply Fin.ext
        change ((j.val * m + (i + s j).val) * b + a.val * t + c) / b % m = (i + s j).val
        rw [hdivb, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (i + s j).isLt]
      have ha : aOf ((j.val * m + (i + s j).val) * b + a.val * t + c) = a := by
        apply Fin.ext
        change ((j.val * m + (i + s j).val) * b + a.val * t + c) % b / t % (b / t) = a.val
        rw [hmodb, add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc,
          zero_add, Nat.mod_eq_of_lt a.isLt]
      have hc' : cOf ((j.val * m + (i + s j).val) * b + a.val * t + c) = c := by
        change ((j.val * m + (i + s j).val) * b + a.val * t + c) % b % t = c
        rw [hmodb, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
      have hlegq : legOf ((j.val * m + (i + s j).val) * b + a.val * t + c) = leg i a j := by
        change leg (pOf _ - s (jOf _)) (aOf _) (jOf _) = leg i a j
        rw [hj, hp, ha, haddsub]
      have e2 : (j.val * m + (i + s j).val) * b + a.val * t + c -
          ((j.val * m + (i + s j).val) * b + a.val * t) = c := by omega
      rw [hlegq, hc', e2]
    have htbl : ∀ (i : Fin m) (a : Fin (b / t)),
        f (k * m * b + i.val * 2 ^ (k * t) + (List.finRange k).foldl (fun acc j =>
          acc * 2 ^ t + readBigEndian t f ((j.val * m + (i.val + (s j).val) % m) * b +
            a.val * t)) 0) = decide (A i (vec i a) = 1) := by
      intro i a
      simp only [hread i a]
      rw [foldl_base_two_pow (fun j => w i a j), zero_mul, zero_add]
      obtain ⟨wd, hwd, hdig⟩ := s3a_lb_enc_spec k t (w i a) (hw i a)
      rw [hwd]
      have hwdD := wd.isLt
      have hiD : i.val * 2 ^ (k * t) + 2 ^ (k * t) ≤ m * 2 ^ (k * t) := by
        have := Nat.mul_le_mul_right (2 ^ (k * t)) (Nat.succ_le_of_lt i.isLt)
        rwa [Nat.succ_mul] at this
      have hq1 : k * m * b + i.val * 2 ^ (k * t) + wd.val < k * m * b + m * 2 ^ (k * t) := by
        omega
      have hqN : k * m * b + i.val * 2 ^ (k * t) + wd.val < shiftTestNumInputs k t b M := by
        omega
      have hnb : ¬ (k * m * b + i.val * 2 ^ (k * t) + wd.val < k * m * b) := by omega
      simp only [f, bitF, cb, hqN, hnb, hq1, ↓reduceIte]
      have e1 : k * m * b + i.val * 2 ^ (k * t) + wd.val - k * m * b =
          wd.val + i.val * 2 ^ (k * t) := by omega
      have hAeq : A ⟨(k * m * b + i.val * 2 ^ (k * t) + wd.val - k * m * b) / 2 ^ (k * t) % m,
          Nat.mod_lt _ hm0⟩
          (fun j => ⟨(k * m * b + i.val * 2 ^ (k * t) + wd.val - k * m * b) % 2 ^ (k * t) /
            2 ^ ((k - 1 - j.val) * t) % 2 ^ t, Nat.mod_lt _ h2t⟩) = A i (vec i a) := by
        apply hcong
        · change (k * m * b + i.val * 2 ^ (k * t) + wd.val - k * m * b) / 2 ^ (k * t) % m =
            i.val
          rw [e1, Nat.add_mul_div_right _ _ hDpos, Nat.div_eq_of_lt hwdD, zero_add,
            Nat.mod_eq_of_lt i.isLt]
        · intro j
          change (k * m * b + i.val * 2 ^ (k * t) + wd.val - k * m * b) % 2 ^ (k * t) /
            2 ^ ((k - 1 - j.val) * t) % 2 ^ t = w i a j
          rw [e1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwdD, hdig j]
      rw [hAeq]
    change _ = if TC.eval (fun l => decide ((Ψ l (fun j => bb j.1)).val = 1)) = true then 1 else 0
    rw [hxb, hTC, finProdTensor_entry_prod F bb]
    refine (Fintype.prod_equiv finProdFinEquiv
      (fun p : Fin m × Fin (b / t) => A p.1 (vec p.1 p.2)) _ ?_).symm.trans ?_
    · intro p
      exact hcong _ _ _ _ (by rw [Equiv.symm_apply_apply]) (fun j => rfl)
    rw [s3a_lb_prod_zmod2]
    refine if_congr ?_ rfl rfl
    refine Iff.trans ?_ hiff.symm
    constructor
    · intro H i a
      rw [htbl i a]
      exact decide_eq_true (H (i, a))
    · intro H p
      have := H p.1 p.2
      rw [htbl] at this
      exact of_decide_eq_true this
  -- Price bookkeeping.
  have hle := T.price_localImage _ _ himg
  rw [price_finProdTensor] at hle
  have hsum : ∑ q, T.price (F q) = ∑ i : Fin m, ((b / t : ℕ) : ℝ) *
      T.price (kLegTensor (fun j => z j (i + s j)) t (A i) (hA i)) := by
    rw [← Fintype.sum_equiv finProdFinEquiv
      (fun p : Fin m × Fin (b / t) => T.price (F (finProdFinEquiv p))) _ (fun _ => rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hFi : ∀ x : Fin (b / t), T.price (F (finProdFinEquiv (i, x))) =
        T.price (kLegTensor (fun j => z j (i + s j)) t (A i) (hA i)) := fun x => by
      simp only [F, Equiv.symm_apply_apply]
    rw [Finset.sum_congr rfl fun x _ => hFi x, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hle
  refine le_trans ?_ hle
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hRtR : ((b / t : ℕ) : ℝ) * t = b := by exact_mod_cast hRt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hAε i
  rw [le_div_iff₀ htpos] at hi
  calc (b : ℝ) * (1 - ε) * J_centerSum T (fun j => z j (i + s j))
      = ((b / t : ℕ) : ℝ) * ((1 - ε) * J_centerSum T (fun j => z j (i + s j)) * t) := by
        rw [← hRtR]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)

/-! ## Part 4: assembly of `walks.md` (12)–(14) -/

/-- `walks.md` §3 part (a), eqs. `(13)`–`(14)`: the subdivided + matched graph `G₂` of the trimmed
`ShiftTableTest` circuit, with its block sites `σ`, edge count, Poincaré inequality, and the
shift-averaged price comparison. -/
theorem s3a_shift_averaged_bound (_hG : GeometryBridgeProp) (k t b : ℕ) (hk : 9 ≤ k) (ht : 1 ≤ t)
    (hb : 3 ≤ b) (htb : t ∣ b) (ε : ℝ) (_hε : 0 < ε) (_hε1 : ε < 1)
    (htε : ∀ (T : TestSpace) (x : Fin k → T.Carrier), ∃ (A : (Fin k → Fin (2 ^ t)) → ZMod 2)
      (hA : ∃ a, A a ≠ 0), (1 - ε) * J_centerSum T x ≤ T.price (kLegTensor x t A hA) / (t : ℝ))
    (A : ℕ) (hA : 2 ≤ A) (M s : ℕ)
    (hm : 2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)))
    (hAm : A ≤ k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b)
    (hC : ModelTransfer.B2SizeLe (ShiftTableTest k t b M) s) :
    let m := (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))
    ∃ (G₂ : CubicLeafGraph) (σ : Fin k → Fin m → Fin G₂.numEdges),
      (∀ j, Function.Injective (σ j)) ∧ k * m * b ≤ G₂.numEdges ∧
      2 * A * G₂.numEdges ≤ (3 * A + 96) * (2 * s + 4) ∧
      (∀ f : Fin G₂.numEdges → ℝ, ∃ c : ℝ, ∑ e, (f e - c) ^ 2 ≤
        (1 / 3 + 2 * (2 * (1000000 * (((3 * A : ℕ) : ℝ) + 21) ^ 2))) *
        ∑ e, ∑ e', G₂.toDeg4Graph.kernel e e' * (f e - f e') ^ 2) ∧
      ∀ (T : TestSpace) (x : Fin G₂.numEdges → T.Carrier),
        (m : ℝ) * b * (1 - ε) * ((∑ p : Fin k → Fin m, J_centerSum T (fun j => x (σ j (p j)))) /
          (m : ℝ) ^ k) ≤ ((G₂.numEdges : ℝ) + 15 * b * Real.sqrt (((k * m * b : ℕ) : ℝ) *
            G₂.numEdges)) * Real.sqrt (G₂.toDeg4Graph.energy T x) := by
  intro m
  change 2 ≤ m at hm
  change A ≤ k * m * b at hAm
  have hk1 : 1 ≤ k := by omega
  have hb1 : 1 ≤ b := by omega
  -- Numerology.
  have hn0 : shiftTestNumInputs k t b M = k * m * b + m * 2 ^ (k * t) + k * Nat.clog 2 M := rfl
  have hn0M : shiftTestNumInputs k t b M ≤ M := shiftTestNumInputs_le k t b M hk1 hb1 hm
  have hkb : 27 ≤ k * b := Nat.mul_le_mul hk hb
  have hkm : 18 ≤ k * m := Nat.mul_le_mul hk hm
  have hN2 : 2 ≤ k * m * b := by nlinarith
  have hNn0 : k * m * b ≤ shiftTestNumInputs k t b M := by rw [hn0]; omega
  have hM4 : 4 ≤ M := by
    have hmM : m * (k * b + 2 ^ (k * t)) ≤ M - k * Nat.clog 2 M := Nat.div_mul_le_self _ _
    have h6 : 2 * 27 ≤ m * (k * b + 2 ^ (k * t)) :=
      Nat.mul_le_mul hm (hkb.trans (Nat.le_add_right _ _))
    omega
  -- Trim the circuit.
  obtain ⟨C, hCs, hCeval⟩ := hC
  have hres : ∀ x : Fin M → Bool, ShiftTableTest k t b M (fun p : Fin M =>
      if h : p.val < shiftTestNumInputs k t b M then x ⟨p.val, p.isLt⟩ else false) =
      ShiftTableTest k t b M x := fun x =>
    shiftTableTest_congr_prefix k t b M ht htb (fun _ hidx _ => dif_pos hidx)
  have hess : ∀ idx < shiftTestNumInputs k t b M,
      ∃ x0 x1 : Fin (shiftTestNumInputs k t b M) → Bool,
        (∀ i : Fin (shiftTestNumInputs k t b M), i.val ≠ idx → x0 i = x1 i) ∧
        ShiftTableTest k t b M (fun p => if h : p.val < shiftTestNumInputs k t b M then
          x0 ⟨p.val, h⟩ else false) = true ∧
        ShiftTableTest k t b M (fun p => if h : p.val < shiftTestNumInputs k t b M then
          x1 ⟨p.val, h⟩ else false) = false := by
    intro idx hidx
    obtain ⟨x0, x1, hagree, h0, h1⟩ :=
      shiftTableTest_essential k t b M hM4 ht hk1 hb1 htb hm idx hidx
    exact ⟨fun i => x0 ⟨i.val, by omega⟩, fun i => x1 ⟨i.val, by omega⟩,
      fun i hi => hagree _ hi, (hres x0).trans h0, (hres x1).trans h1⟩
  obtain ⟨TC, hTCg, hTC⟩ := trimB2Circuit (shiftTestNumInputs k t b M) M (by omega) hn0M C
    (fun z => ShiftTableTest k t b M (fun p => if h : p.val < shiftTestNumInputs k t b M then
      z ⟨p.val, h⟩ else false))
    (fun x hx => by
      rw [hCeval]
      refine (shiftTableTest_congr_prefix k t b M ht htb ?_).symm
      intro _ hidx _
      exact dif_pos hidx)
    hess
  have hx : ∃ x, TC.eval x = true := by
    obtain ⟨x0, -, -, h0, -⟩ := hess 0 (by omega)
    exact ⟨x0, (hTC x0).trans h0⟩
  -- The chain graph `G₁` and its vertex count.
  let G₁ := chainFactorGraph TC (k * m * b) hNn0 hN2
  have hV₁ : G₁.numVerts = 2 * TC.numGates + 4 := chainFactorGraph_numVerts TC _ hNn0 hN2
  have hn0g : TC.numGates + (shiftTestNumInputs k t b M + 1) ≤ 2 * TC.numGates + 2 := by
    have h := Fintype.card_le_of_injective
      (fun y : Fin TC.numGates ⊕ (Fin (shiftTestNumInputs k t b M) ⊕ Unit) =>
        Sum.elim CircuitVert.gate (Sum.elim CircuitVert.inLeaf (fun _ => CircuitVert.outLeaf)) y)
      (by
        rintro (a | a | ⟨⟩) (a' | a' | ⟨⟩) h <;> (try cases h) <;> rfl)
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_unit, card_circuitVert] at h
    exact h
  have hE₁ : G₁.numVerts ≤ 2 * G₁.numEdges := by
    rw [cubicLeafGraph_two_mul_edges]
    calc G₁.numVerts = ∑ _v : Fin G₁.numVerts, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun v _ => by split_ifs <;> omega)
  -- The subdivided + matched graph `G₂`.
  obtain ⟨D₀, edgeOf, hinj, perms, -, hDA, hE₂, hPoin⟩ :=
    walks_s2_subdivided_poincare G₁ A hA (by rw [hV₁]; omega)
  let σ : Fin k → Fin m → Fin (subdivideMatchGraph G₁ edgeOf hinj perms).numEdges :=
    fun j p => s3a_blockSite TC (k * m * b) hNn0 hN2 edgeOf hinj perms (k * m) b rfl hb1
      ⟨j.val * m + p.val, by have := j.isLt; have := p.isLt; nlinarith⟩
  refine ⟨subdivideMatchGraph G₁ edgeOf hinj perms, σ, ?_, ?_, ?_, hPoin, ?_⟩
  · intro j p p' h
    have h2 := congrArg Fin.val
      (s3a_blockSite_injective TC (k * m * b) hNn0 hN2 edgeOf hinj perms (k * m) b rfl hb1 h)
    have h3 : j.val * m + p.val = j.val * m + p'.val := h2
    exact Fin.ext (by omega)
  · rw [hE₂]
    omega
  · calc 2 * A * (subdivideMatchGraph G₁ edgeOf hinj perms).numEdges
        ≤ (3 * A + 96) * G₁.numVerts := walks_s2_edge_count G₁ A _ D₀ hE₂ hDA
      _ ≤ (3 * A + 96) * (2 * s + 4) := Nat.mul_le_mul_left _ (by rw [hV₁]; omega)
  · intro T x
    choose Af hAf hAε using htε
    have : NeZero m := ⟨by omega⟩
    have hU := s3a_circuit_price_upper TC (k * m * b) hNn0 hN2 edgeOf hinj perms (k * m) b rfl hb1
      hx T x
    set U := (((subdivideMatchGraph G₁ edgeOf hinj perms).numEdges : ℝ) +
        15 * b * Real.sqrt (((k * m * b : ℕ) : ℝ) *
          (subdivideMatchGraph G₁ edgeOf hinj perms).numEdges)) *
        Real.sqrt ((subdivideMatchGraph G₁ edgeOf hinj perms).toDeg4Graph.energy T x) with hUdef
    have hrow : ∀ s' : Fin k → Fin m,
        (b : ℝ) * (1 - ε) * ∑ i : Fin m, J_centerSum T (fun j => x (σ j (i + s' j))) ≤ U :=
      fun s' => (s3a_circuit_price_lower k t b M m hk1 ht hb1 htb rfl hm TC (fun y => hTC y) hx T
        (s3a_loc TC (k * m * b) hNn0 hN2 edgeOf hinj perms (k * m) b rfl hb1 T x)
        (fun j p => x (σ j p))
        (fun i j p c hc hi => s3a_loc_bank TC (k * m * b) hNn0 hN2 edgeOf hinj perms (k * m) b
          rfl hb1 T x i ⟨j.val * m + p.val, by have := j.isLt; have := p.isLt; nlinarith⟩ c hc hi)
        s' ε (fun i => Af T (fun j => x (σ j (i + s' j)))) (fun i => hAf T _)
        (fun i => hAε T _)).trans hU
    have hsum : ∑ s' : Fin k → Fin m,
        (b : ℝ) * (1 - ε) * ∑ i : Fin m, J_centerSum T (fun j => x (σ j (i + s' j))) ≤
        ∑ _s' : Fin k → Fin m, U := Finset.sum_le_sum (fun s' _ => hrow s')
    have hre : ∑ s' : Fin k → Fin m, ∑ i : Fin m, J_centerSum T (fun j => x (σ j (i + s' j))) =
        (m : ℝ) * ∑ p : Fin k → Fin m, J_centerSum T (fun j => x (σ j (p j))) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun i _ => Fintype.sum_equiv
        (Equiv.piCongrRight (fun _ => Equiv.addLeft i))
        (fun s' => J_centerSum T (fun j => x (σ j (i + s' j))))
        (fun p => J_centerSum T (fun j => x (σ j (p j)))) (fun _ => rfl))]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hre] at hsum
    push_cast at hsum
    have hmk : 0 < (m : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
    rw [mul_div_assoc', div_le_iff₀ hmk]
    calc (m : ℝ) * b * (1 - ε) * ∑ p : Fin k → Fin m, J_centerSum T (fun j => x (σ j (p j)))
        = (b : ℝ) * (1 - ε) *
          ((m : ℝ) * ∑ p : Fin k → Fin m, J_centerSum T (fun j => x (σ j (p j)))) := by ring
      _ ≤ (m : ℝ) ^ k * U := hsum
      _ = U * (m : ℝ) ^ k := by ring

end Superlinear.WalksBridge
