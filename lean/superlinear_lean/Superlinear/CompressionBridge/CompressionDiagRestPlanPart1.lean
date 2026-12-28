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

public import Superlinear.CompressionBridge.CompressionDiagSubstPlanDef
public import Superlinear.CompressionBridge.CompressionDiagStepHelpersBase
public import Superlinear.CompressionBridge.CompressionDiagExecFG
public import Superlinear.CompressionBridge.CompressionDiagCanonPure3

/-!
# Compression-to-Diag `hBuildRestPlan` Part 1 (Defs, Static Proofs, Core Helpers)

Builds the `SubstPlanMem` layout for Move 2 of `canonRest` (`canonRestPtwSt2`) in time and heap
linear in `cf.nX * 2 ^ L'` (times `O_EB(1)` and `O(w)`).
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

namespace RestPlanAux
end RestPlanAux
open RestPlanAux

/-! ### Transport helpers along `h : M = M'` for `deg4_matrix_net` -/

section RestTransport

/-- Transport an `ExactRatNormSpec` on `deg4_matrix_net` along `castDeg4`. -/
def restTransportRatSpec {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') {H' : ℝ}
    (S_rn : ExactRatNormSpec (deg4_matrix_net Dg hM) H') :
    ExactRatNormSpec (deg4_matrix_net (castDeg4 h Dg) hM') H' := by
  cases h
  exact S_rn

/-- Transport an `ExplicitS1Realization` on `deg4_matrix_net` along `castDeg4`, keeping scalar
constants `C_d`, `C_w`, `Csym`, `C0_nat` definitionally unchanged. -/
def restTransportED {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') {H' : ℝ}
    {S_rn : ExactRatNormSpec (deg4_matrix_net Dg hM) H'}
    (E : ExplicitS1Realization (deg4_matrix_net Dg hM) H' S_rn) :
    ExplicitS1Realization (deg4_matrix_net (castDeg4 h Dg) hM') H'
      (restTransportRatSpec h Dg hM hM' S_rn) where
  T := by cases h; exact E.T
  P := by cases h; exact E.P
  C_d := E.C_d
  C_w := E.C_w
  Csym := E.Csym
  C0_nat := E.C0_nat
  hC_d := by cases h; exact E.hC_d
  hWc_bound := by cases h; exact E.hWc_bound
  hC0_le := by cases h; exact E.hC0_le
  R := by cases h; exact E.R
  hR_admitted := by cases h; exact E.hR_admitted
  hR_B_bnd := by cases h; exact E.hR_B_bnd
  hR_Kprog := by cases h; exact E.hR_Kprog

lemma restTransportRatSpec_rfl {M : ℕ} (Dg : Deg4Graph M) (hM hM' : 0 < M) {H' : ℝ}
    (S_rn : ExactRatNormSpec (deg4_matrix_net Dg hM) H') :
    restTransportRatSpec rfl Dg hM hM' S_rn = S_rn := rfl

lemma restTransportED_rfl {M : ℕ} (Dg : Deg4Graph M) (hM hM' : 0 < M) {H' : ℝ}
    {S_rn : ExactRatNormSpec (deg4_matrix_net Dg hM) H'}
    (E : ExplicitS1Realization (deg4_matrix_net Dg hM) H' S_rn) :
    restTransportED rfl Dg hM hM' E = E := rfl

lemma restTransportRatSpec_deg4 {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') (H_nat : ℕ) :
    restTransportRatSpec h Dg hM hM' (deg4RatSpec Dg hM H_nat) =
      deg4RatSpec (castDeg4 h Dg) hM' H_nat := by
  cases h
  rfl

lemma restTransport_C0_nat {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') {H' : ℝ}
    {S_rn : ExactRatNormSpec (deg4_matrix_net Dg hM) H'}
    (E : ExplicitS1Realization (deg4_matrix_net Dg hM) H' S_rn) :
    (restTransportED h Dg hM hM' E).C0_nat = E.C0_nat := rfl

lemma restTransport_Csym {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') {H' : ℝ}
    {S_rn : ExactRatNormSpec (deg4_matrix_net Dg hM) H'}
    (E : ExplicitS1Realization (deg4_matrix_net Dg hM) H' S_rn) :
    (restTransportED h Dg hM hM' E).Csym = E.Csym := rfl

lemma restTransport_s1Lib {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') {H' : ℝ}
    {S_rn : ExactRatNormSpec (deg4_matrix_net Dg hM) H'}
    (E : ExplicitS1Realization (deg4_matrix_net Dg hM) H' S_rn) :
    S1Inst.s1Lib (restTransportED h Dg hM hM' E).P = S1Inst.s1Lib E.P := by
  cases h
  rfl

lemma restTransport_hLibS1 {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') {H' : ℝ}
    {S_rn : ExactRatNormSpec (deg4_matrix_net Dg hM) H'}
    (E : ExplicitS1Realization (deg4_matrix_net Dg hM) H' S_rn)
    {lib : List TermCircuit} {libOff : ℕ}
    (hL : ∀ i (hi : i < (compileLib (S1Inst.s1Lib E.P)).length),
      lib[libOff + i]? = some (compileLib (S1Inst.s1Lib E.P))[i]) :
    ∀ i (hi : i < (compileLib (S1Inst.s1Lib (restTransportED h Dg hM hM' E).P)).length),
      lib[libOff + i]? =
        some (compileLib (S1Inst.s1Lib (restTransportED h Dg hM hM' E).P))[i] := by
  cases h
  exact hL

lemma restTransport_s1MemOK {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') {H' : ℝ}
    {S_rn : ExactRatNormSpec (deg4_matrix_net Dg hM) H'}
    {E : ExplicitS1Realization (deg4_matrix_net Dg hM) H' S_rn}
    {libOff basePtr : ℕ} {wm : ℕ → ℕ}
    (hok : S1MemOK S_rn E libOff basePtr wm) :
    S1MemOK (restTransportRatSpec h Dg hM hM' S_rn) (restTransportED h Dg hM hM' E)
      libOff basePtr wm := by
  cases h
  exact hok

lemma restTransport_s1EmitOK {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') {H' : ℝ}
    {S_rn : ExactRatNormSpec (deg4_matrix_net Dg hM) H'}
    {E : ExplicitS1Realization (deg4_matrix_net Dg hM) H' S_rn}
    {libOff w maxA maxWc : ℕ}
    (hok : S1EmitOK S_rn E libOff w maxA maxWc) :
    S1EmitOK (restTransportRatSpec h Dg hM hM' S_rn) (restTransportED h Dg hM hM' E)
      libOff w maxA maxWc := by
  cases h
  exact hok

lemma restTransport_s1StaticWords_len {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') {H' : ℝ}
    (S_rn : ExactRatNormSpec (deg4_matrix_net Dg hM) H')
    (E : ExplicitS1Realization (deg4_matrix_net Dg hM) H' S_rn)
    (libOff basePtr : ℕ) :
    (s1StaticWords (restTransportRatSpec h Dg hM hM' S_rn) (restTransportED h Dg hM hM' E)
      libOff basePtr).length = (s1StaticWords S_rn E libOff basePtr).length := by
  cases h
  rfl

lemma restTransport_s1FrameSize {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') {H' : ℝ}
    {S_rn : ExactRatNormSpec (deg4_matrix_net Dg hM) H'}
    (E : ExplicitS1Realization (deg4_matrix_net Dg hM) H' S_rn) :
    s1FrameSize (deg4_matrix_net (castDeg4 h Dg) hM') (restTransportED h Dg hM hM' E).P =
      s1FrameSize (deg4_matrix_net Dg hM) E.P := by
  cases h
  rfl

lemma restTransport_card_V {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') :
    Fintype.card (deg4_matrix_net (castDeg4 h Dg) hM').V =
      Fintype.card (deg4_matrix_net Dg hM).V := by
  cases h
  rfl

lemma restTransport_card_I {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') :
    Fintype.card (deg4_matrix_net (castDeg4 h Dg) hM').I =
      Fintype.card (deg4_matrix_net Dg hM).I := by
  cases h
  rfl

lemma restTransport_card_E {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') :
    Fintype.card (deg4_matrix_net (castDeg4 h Dg) hM').E =
      Fintype.card (deg4_matrix_net Dg hM).E := by
  cases h
  rfl

lemma restTransport_R {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') {H' : ℝ}
    {S_rn : ExactRatNormSpec (deg4_matrix_net Dg hM) H'}
    (E : ExplicitS1Realization (deg4_matrix_net Dg hM) H' S_rn) :
    HEq (restTransportED h Dg hM hM' E).R (transportSymRz h Dg hM hM' E.R) := by
  cases h
  exact HEq.rfl

lemma restTransport_R_toOuter {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M)
    (hM : 0 < M) (hM' : 0 < M') {H' : ℝ}
    {S_rn : ExactRatNormSpec (deg4_matrix_net Dg hM) H'}
    (E : ExplicitS1Realization (deg4_matrix_net Dg hM) H' S_rn) :
    (fun a => ((restTransportED h Dg hM hM' E).R a).toOuterWireRealization) =
      transportRz h Dg hM hM' (fun a => (E.R a).toOuterWireRealization) := by
  cases h
  rfl

end RestTransport

/-! ### Pure `deg4_matrix_net` cardinalities and `O_EB(1)` static lookup tables -/

section RestPlanTables

namespace RestPlanAux

lemma rp_adjCount_le_four {D : ℕ} (G : Deg4Graph D) (u v : Fin D) :
    G.adjCount u v ≤ 4 := by
  have h := Finset.single_le_sum (f := fun j => G.adjCount u j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  exact h.trans_eq (G.row_sum_four u)

lemma rp_fin4_filter_len (m : ℕ) (hm : m ≤ 4) :
    ((List.finRange 4).filter fun k : Fin 4 => decide (k.val < m)).length = m := by
  interval_cases m <;> decide

lemma rp_fin4_filterMap_len {α : Type*} (m : ℕ) (hm : m ≤ 4)
    (f : (r : Fin 4) → r.val < m → α) :
    ((List.finRange 4).filterMap fun r : Fin 4 =>
      if hr : r.val < m then some (f r hr) else none).length = m := by
  have heq : ∀ l : List (Fin 4),
      (l.filterMap fun r : Fin 4 =>
        if hr : r.val < m then some (f r hr) else none).length =
      (l.filter fun r : Fin 4 => decide (r.val < m)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons r rs ih =>
      by_cases hr : r.val < m
      · simp [hr, ih]
      · simp [hr, ih]
  exact (heq _).trans (rp_fin4_filter_len m hm)

lemma rp_deg4SupEdgesList_len {D : ℕ} (G : Deg4Graph D) :
    (deg4SupEdgesList G).length = 4 * D := by
  unfold deg4SupEdgesList
  rw [List.length_flatMap, ← Fin.sum_univ_def]
  have hrow : ∀ i : Fin D,
      ((List.finRange D).flatMap fun j =>
        ((List.finRange 4).filter fun k => decide (k.val < G.adjCount i j)).map
          fun k => (i, j, k)).length = 4 := fun i => by
    rw [List.length_flatMap, ← Fin.sum_univ_def]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (G.row_sum_four i)
    rw [List.length_map]
    exact rp_fin4_filter_len _ (rp_adjCount_le_four G i j)
  calc ∑ i : Fin D, _ = ∑ _i : Fin D, 4 := Finset.sum_congr rfl fun i _ => hrow i
    _ = 4 * D := by simp [Nat.mul_comm]

end RestPlanAux

lemma restPlan_card_I {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) :
    Fintype.card (deg4_matrix_net G hD).I = D * D := by
  exact (Fintype.card_congr (deg4ProdEquiv D).symm).trans (Fintype.card_fin _)

lemma restPlan_card_E {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) :
    Fintype.card (deg4_matrix_net G hD).E = 4 * D := by
  exact (Fintype.card_congr (deg4EdgeEquiv G hD).symm).trans
    ((Fintype.card_fin _).trans (rp_deg4SupEdgesList_len G))

lemma restPlan_card_V {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) :
    Fintype.card (deg4_matrix_net G hD).V = D := by
  exact (Fintype.card_congr (Equiv.refl (Fin D))).trans (Fintype.card_fin _)

/-- Outgoing supply edges of `v₀` in `canonRestSupOut` order. -/
noncomputable def restPlanSupOutEdges {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D) :
    List (deg4_matrix_net G hD).E :=
  (List.finRange D).flatMap fun v =>
    (List.finRange 4).filterMap fun r =>
      if hr : r.val < G.adjCount v₀ v then some ⟨(v₀, v, r), hr⟩ else none

/-- Incoming supply edges of `v₀` in `canonRestSupIn` order. -/
noncomputable def restPlanSupInEdges {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D) :
    List (deg4_matrix_net G hD).E :=
  (List.finRange D).flatMap fun u =>
    (List.finRange 4).filterMap fun r =>
      if hr : r.val < G.adjCount u v₀ then some ⟨(u, v₀, r), hr⟩ else none

namespace RestPlanAux

lemma rp_supOutEdges_len {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D) :
    (restPlanSupOutEdges G hD v₀).length = 4 := by
  unfold restPlanSupOutEdges
  rw [List.length_flatMap, ← Fin.sum_univ_def]
  exact (Finset.sum_congr rfl fun v _ =>
    rp_fin4_filterMap_len _ (rp_adjCount_le_four G v₀ v) _).trans (G.row_sum_four v₀)

lemma rp_supInEdges_len {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D) :
    (restPlanSupInEdges G hD v₀).length = 4 := by
  unfold restPlanSupInEdges
  rw [List.length_flatMap, ← Fin.sum_univ_def]
  refine (Finset.sum_congr rfl fun u _ => ?_).trans (G.row_sum_four v₀)
  exact (rp_fin4_filterMap_len _ (rp_adjCount_le_four G u v₀) _).trans (G.symm u v₀)

lemma rp_nodup_filterMap {α β : Type*} (l : List α) (hl : l.Nodup)
    (f : α → Option β) (hf : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hnx := List.nodup_cons.mp hl
    cases hfx : f x with
    | none => simpa [hfx] using ih hnx.2
    | some b =>
      simp only [List.filterMap_cons, hfx, List.nodup_cons, List.mem_filterMap]
      exact ⟨fun ⟨y, hy, hfy⟩ => hnx.1 (hf y x b hfy hfx ▸ hy), ih hnx.2⟩

lemma rp_nodup_flatMap_finRange {n : ℕ} {α : Type*} (f : Fin n → List α)
    (hnd : ∀ i, (f i).Nodup) (hdisj : ∀ i j x, x ∈ f i → x ∈ f j → i = j) :
    ((List.finRange n).flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => hnd i, ?_⟩
  exact (List.nodup_finRange n).imp fun {i j} hne x hxi hxj => hne (hdisj i j x hxi hxj)

lemma rp_supOutEdges_nodup {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D) :
    (restPlanSupOutEdges G hD v₀).Nodup := by
  unfold restPlanSupOutEdges
  refine rp_nodup_flatMap_finRange _ (fun v =>
    rp_nodup_filterMap _ (List.nodup_finRange 4) _ fun r₁ r₂ a h1 h2 => ?_)
    (fun v₁ v₂ a h1 h2 => ?_)
  · split_ifs at h1 with hr₁
    split_ifs at h2 with hr₂
    exact congrArg (fun e : (deg4_matrix_net G hD).E => e.1.2.2)
      ((Option.some.inj h1).trans (Option.some.inj h2).symm)
  · simp only [List.mem_filterMap, List.mem_finRange, true_and] at h1 h2
    rcases h1 with ⟨r₁, h1⟩; rcases h2 with ⟨r₂, h2⟩
    split_ifs at h1 with hr₁
    split_ifs at h2 with hr₂
    exact congrArg (fun e : (deg4_matrix_net G hD).E => e.1.2.1)
      ((Option.some.inj h1).trans (Option.some.inj h2).symm)

lemma rp_supInEdges_nodup {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D) :
    (restPlanSupInEdges G hD v₀).Nodup := by
  unfold restPlanSupInEdges
  refine rp_nodup_flatMap_finRange _ (fun u =>
    rp_nodup_filterMap _ (List.nodup_finRange 4) _ fun r₁ r₂ a h1 h2 => ?_)
    (fun u₁ u₂ a h1 h2 => ?_)
  · split_ifs at h1 with hr₁
    split_ifs at h2 with hr₂
    exact congrArg (fun e : (deg4_matrix_net G hD).E => e.1.2.2)
      ((Option.some.inj h1).trans (Option.some.inj h2).symm)
  · simp only [List.mem_filterMap, List.mem_finRange, true_and] at h1 h2
    rcases h1 with ⟨r₁, h1⟩; rcases h2 with ⟨r₂, h2⟩
    split_ifs at h1 with hr₁
    split_ifs at h2 with hr₂
    exact congrArg (fun e : (deg4_matrix_net G hD).E => e.1.1)
      ((Option.some.inj h1).trans (Option.some.inj h2).symm)

lemma rp_incDemSrc_perm {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D) :
    List.Perm (incDemSrc (deg4_matrix_net G hD) v₀)
      ((List.finRange D).map fun h : Fin D => (v₀, h)) := by
  refine (List.perm_ext_iff_of_nodup (incDemSrc_nodup (deg4_matrix_net G hD) v₀)
    ((List.nodup_finRange D).map fun _ _ h => (Prod.mk.inj h).2)).mpr ?_
  rintro ⟨u, h⟩
  refine (mem_incDemSrc (deg4_matrix_net G hD) v₀ (u, h)).trans ?_
  constructor
  · intro hu
    exact List.mem_map.mpr ⟨h, List.mem_finRange _, Prod.ext hu.symm rfl⟩
  · intro hm
    rcases List.mem_map.mp hm with ⟨_, _, he⟩
    exact (Prod.mk.inj he).1.symm

lemma rp_incDemDst_perm {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D) :
    List.Perm (incDemDst (deg4_matrix_net G hD) v₀)
      ((List.finRange D).map fun i : Fin D => (i, v₀)) := by
  refine (List.perm_ext_iff_of_nodup (incDemDst_nodup (deg4_matrix_net G hD) v₀)
    ((List.nodup_finRange D).map fun _ _ h => (Prod.mk.inj h).1)).mpr ?_
  rintro ⟨i, v⟩
  refine (mem_incDemDst (deg4_matrix_net G hD) v₀ (i, v)).trans ?_
  constructor
  · intro hv
    exact List.mem_map.mpr ⟨i, List.mem_finRange _, Prod.ext rfl hv.symm⟩
  · intro hm
    rcases List.mem_map.mp hm with ⟨_, _, he⟩
    exact (Prod.mk.inj he).2.symm

lemma rp_incDemSrc_len {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D) :
    (incDemSrc (deg4_matrix_net G hD) v₀).length = D :=
  (rp_incDemSrc_perm G hD v₀).length_eq.trans
    ((List.length_map _).trans List.length_finRange)

lemma rp_incDemDst_len {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D) :
    (incDemDst (deg4_matrix_net G hD) v₀).length = D :=
  (rp_incDemDst_perm G hD v₀).length_eq.trans
    ((List.length_map _).trans List.length_finRange)

lemma rp_incSupSrc_len {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D) :
    (incSupSrc (deg4_matrix_net G hD) v₀).length = 4 := by
  have hp : List.Perm (incSupSrc (deg4_matrix_net G hD) v₀)
      (restPlanSupOutEdges G hD v₀) := by
    refine (List.perm_ext_iff_of_nodup (incSupSrc_nodup (deg4_matrix_net G hD) v₀)
      (rp_supOutEdges_nodup G hD v₀)).mpr ?_
    rintro ⟨⟨u, v, r⟩, hr⟩
    refine (mem_incSupSrc (deg4_matrix_net G hD) v₀ ⟨(u, v, r), hr⟩).trans ?_
    constructor
    · intro hu
      change u = v₀ at hu; subst hu
      exact List.mem_flatMap.mpr ⟨v, List.mem_finRange _,
        List.mem_filterMap.mpr ⟨r, List.mem_finRange _, by rw [dif_pos hr]⟩⟩
    · intro hm
      rcases List.mem_flatMap.mp hm with ⟨v', _, hm'⟩
      rcases List.mem_filterMap.mp hm' with ⟨r', _, h⟩
      split_ifs at h with hr'
      exact (congrArg (fun e : (deg4_matrix_net G hD).E => e.1.1) (Option.some.inj h)).symm
  exact hp.length_eq.trans (rp_supOutEdges_len G hD v₀)

lemma rp_incSupDst_len {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D) :
    (incSupDst (deg4_matrix_net G hD) v₀).length = 4 := by
  have hp : List.Perm (incSupDst (deg4_matrix_net G hD) v₀)
      (restPlanSupInEdges G hD v₀) := by
    refine (List.perm_ext_iff_of_nodup (incSupDst_nodup (deg4_matrix_net G hD) v₀)
      (rp_supInEdges_nodup G hD v₀)).mpr ?_
    rintro ⟨⟨u, v, r⟩, hr⟩
    refine (mem_incSupDst (deg4_matrix_net G hD) v₀ ⟨(u, v, r), hr⟩).trans ?_
    constructor
    · intro hv
      change v = v₀ at hv; subst hv
      exact List.mem_flatMap.mpr ⟨u, List.mem_finRange _,
        List.mem_filterMap.mpr ⟨r, List.mem_finRange _, by rw [dif_pos hr]⟩⟩
    · intro hm
      rcases List.mem_flatMap.mp hm with ⟨u', _, hm'⟩
      rcases List.mem_filterMap.mp hm' with ⟨r', _, h⟩
      split_ifs at h with hr'
      exact (congrArg (fun e : (deg4_matrix_net G hD).E => e.1.2.1) (Option.some.inj h)).symm
  exact hp.length_eq.trans (rp_supInEdges_len G hD v₀)

lemma rp_flatMap_const_len {α : Type*} {K : ℕ} :
    ∀ {m : ℕ} (f : Fin m → List α), (∀ v, (f v).length = K) →
      ((List.finRange m).flatMap f).length = m * K
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    rw [List.finRange_succ, List.flatMap_cons, List.length_append, List.flatMap_map,
      hf 0, rp_flatMap_const_len (fun v => f v.succ) (fun v => hf v.succ)]
    ring

lemma rp_flatMap_const_getElem {α : Type*} {K : ℕ} :
    ∀ {m : ℕ} (f : Fin m → List α) (hf : ∀ v, (f v).length = K)
      (v : Fin m) (j : ℕ) (hj : j < K)
      (hlt : v.val * K + j < ((List.finRange m).flatMap f).length),
      ((List.finRange m).flatMap f)[v.val * K + j]'hlt =
        (f v)[j]'(by rw [hf]; exact hj)
  | 0, _, _, v, _, _, _ => v.elim0
  | m + 1, f, hf, v, j, hj, hlt => by
    revert hlt
    refine Fin.cases ?_ ?_ v
    · intro hlt
      simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      have h0 : j < (f 0).length := by rw [hf 0]; exact hj
      have hsplit : (List.finRange (m + 1)).flatMap f =
          f 0 ++ (List.finRange m).flatMap (fun i => f i.succ) := by
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      simp only [hsplit, List.getElem_append_left h0]
    · intro i hlt
      have hsplit : (List.finRange (m + 1)).flatMap f =
          f 0 ++ (List.finRange m).flatMap (fun t => f t.succ) := by
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      have hge : (f 0).length ≤ i.succ.val * K + j := by
        rw [hf 0, Fin.val_succ, Nat.add_mul, Nat.one_mul]; omega
      have hsub : i.succ.val * K + j - (f 0).length = i.val * K + j := by
        rw [hf 0, Fin.val_succ, Nat.add_mul, Nat.one_mul]; omega
      have hlt' : i.val * K + j < ((List.finRange m).flatMap (fun t => f t.succ)).length := by
        rw [rp_flatMap_const_len (fun t => f t.succ) (fun t => hf t.succ)]
        have hi := i.isLt
        nlinarith
      simp only [hsplit, List.getElem_append_right hge, hsub]
      exact rp_flatMap_const_getElem (fun t => f t.succ) (fun t => hf t.succ) i j hj hlt'

end RestPlanAux

/-- Static lookup list `iIdx⁻¹(i) ↦ i₁ * D + i₂` (length `D * D`). -/
noncomputable def restPlanIToC (EB : ExplicitLaneSymBlockParams) : List ℕ :=
  let D := 2 ^ EB.kD
  let hD := two_pow_pos_nat EB.kD
  let N := deg4_matrix_net EB.Dg hD
  (List.finRange (D * D)).map fun i =>
    let ih := (iIdx N).symm (Fin.cast (restPlan_card_I EB.Dg hD).symm i)
    ih.1.val * D + ih.2.val

/-- Static lookup list `eIdx⁻¹(e) ↦ supSrc` (length `4 * D`). -/
noncomputable def restPlanESrc (EB : ExplicitLaneSymBlockParams) : List ℕ :=
  let D := 2 ^ EB.kD
  let hD := two_pow_pos_nat EB.kD
  let N := deg4_matrix_net EB.Dg hD
  (List.finRange (4 * D)).map fun e =>
    (N.supSrc ((eIdx N).symm (Fin.cast (restPlan_card_E EB.Dg hD).symm e))).val

/-- Static lookup list `eIdx⁻¹(e) ↦ supDst` (length `4 * D`). -/
noncomputable def restPlanEDst (EB : ExplicitLaneSymBlockParams) : List ℕ :=
  let D := 2 ^ EB.kD
  let hD := two_pow_pos_nat EB.kD
  let N := deg4_matrix_net EB.Dg hD
  (List.finRange (4 * D)).map fun e =>
    (N.supDst ((eIdx N).symm (Fin.cast (restPlan_card_E EB.Dg hD).symm e))).val

/-- Static lookup list `v₀ ↦ (Fintype.equivFin N.V v₀).val` (length `D`). -/
noncomputable def restPlanVEq (EB : ExplicitLaneSymBlockParams) : List ℕ :=
  let D := 2 ^ EB.kD
  let N := deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)
  (List.finRange D).map fun v : Fin D => (Fintype.equivFin N.V v).val

/-- Static lookup list of `eIdx` for `restPlanSupOutEdges` (length `4 * D`, stride 4). -/
noncomputable def restPlanSupOutTbl (EB : ExplicitLaneSymBlockParams) : List ℕ :=
  let hD := two_pow_pos_nat EB.kD
  let N := deg4_matrix_net EB.Dg hD
  (List.finRange (2 ^ EB.kD)).flatMap fun v =>
    (restPlanSupOutEdges EB.Dg hD v).map fun e => (eIdx N e).val

/-- Static lookup list of `eIdx` for `restPlanSupInEdges` (length `4 * D`, stride 4). -/
noncomputable def restPlanSupInTbl (EB : ExplicitLaneSymBlockParams) : List ℕ :=
  let hD := two_pow_pos_nat EB.kD
  let N := deg4_matrix_net EB.Dg hD
  (List.finRange (2 ^ EB.kD)).flatMap fun v =>
    (restPlanSupInEdges EB.Dg hD v).map fun e => (eIdx N e).val

/-- Static lookup list of `i.2.val` for `incDemSrc N v` (length `D * D`, stride `D`). -/
noncomputable def restPlanIncDSTbl (EB : ExplicitLaneSymBlockParams) : List ℕ :=
  let N := deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)
  (List.finRange (2 ^ EB.kD)).flatMap fun v =>
    (incDemSrc N v).map fun i => i.2.val

/-- Static lookup list of `i.1.val` for `incDemDst N v` (length `D * D`, stride `D`). -/
noncomputable def restPlanIncDDTbl (EB : ExplicitLaneSymBlockParams) : List ℕ :=
  let N := deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)
  (List.finRange (2 ^ EB.kD)).flatMap fun v =>
    (incDemDst N v).map fun i => i.1.val

/-- Static lookup list of `eIdx` for `incSupSrc N v` (length `4 * D`, stride 4). -/
noncomputable def restPlanIncSSTbl (EB : ExplicitLaneSymBlockParams) : List ℕ :=
  let N := deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)
  (List.finRange (2 ^ EB.kD)).flatMap fun v =>
    (incSupSrc N v).map fun e => (eIdx N e).val

/-- Static lookup list of `eIdx` for `incSupDst N v` (length `4 * D`, stride 4). -/
noncomputable def restPlanIncSDTbl (EB : ExplicitLaneSymBlockParams) : List ℕ :=
  let N := deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)
  (List.finRange (2 ^ EB.kD)).flatMap fun v =>
    (incSupDst N v).map fun e => (eIdx N e).val

/-- The 10 `(slot, words)` static tables emitted at the start of `hBuildRestPlan`. -/
noncomputable def restPlanTblSpec (EB : ExplicitLaneSymBlockParams) : List (ℕ × List ℕ) :=
  [ (212, restPlanIToC EB),
    (213, restPlanESrc EB),
    (214, restPlanEDst EB),
    (215, restPlanVEq EB),
    (216, restPlanSupOutTbl EB),
    (217, restPlanSupInTbl EB),
    (220, restPlanIncDSTbl EB),
    (221, restPlanIncDDTbl EB),
    (222, restPlanIncSSTbl EB),
    (223, restPlanIncSDTbl EB) ]

/-- Total word count of the 10 static lookup tables. -/
def restPlanTblSz (D : ℕ) : ℕ := 3 * (D * D) + 25 * D

namespace RestPlanAux

lemma rp_four_le_D (EB : ExplicitLaneSymBlockParams) : 4 ≤ 2 ^ EB.kD := by
  have hk : 2 ≤ EB.kD := le_trans (two_le_degExp EB.s₀) EB.hkD
  exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)

lemma rp_s1FrameSize_ge (EB : ExplicitLaneSymBlockParams) :
    let D := 2 ^ EB.kD
    33 + 2 * (D * D) + 8 * D ≤
      s1FrameSize (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)) EB.ED.P := by
  dsimp only [s1FrameSize, s1LocSize]
  rw [restPlan_card_I, restPlan_card_E]
  omega

lemma rp_tbl_lens (EB : ExplicitLaneSymBlockParams) :
    let D := 2 ^ EB.kD
    (restPlanIToC EB).length = D * D ∧
    (restPlanESrc EB).length = 4 * D ∧
    (restPlanEDst EB).length = 4 * D ∧
    (restPlanVEq EB).length = D ∧
    (restPlanSupOutTbl EB).length = 4 * D ∧
    (restPlanSupInTbl EB).length = 4 * D ∧
    (restPlanIncDSTbl EB).length = D * D ∧
    (restPlanIncDDTbl EB).length = D * D ∧
    (restPlanIncSSTbl EB).length = 4 * D ∧
    (restPlanIncSDTbl EB).length = 4 * D := by
  have hD := two_pow_pos_nat EB.kD
  refine ⟨by simp [restPlanIToC], by simp [restPlanESrc], by simp [restPlanEDst],
    (List.length_map _).trans List.length_finRange,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (rp_flatMap_const_len (K := 4) _ fun v => by
      simp [rp_supOutEdges_len EB.Dg hD v]).trans (Nat.mul_comm _ 4)
  · exact (rp_flatMap_const_len (K := 4) _ fun v => by
      simp [rp_supInEdges_len EB.Dg hD v]).trans (Nat.mul_comm _ 4)
  · exact rp_flatMap_const_len (K := 2 ^ EB.kD) _ fun v => by
      simp [rp_incDemSrc_len EB.Dg hD v]
  · exact rp_flatMap_const_len (K := 2 ^ EB.kD) _ fun v => by
      simp [rp_incDemDst_len EB.Dg hD v]
  · exact (rp_flatMap_const_len (K := 4) _ fun v => by
      simp [rp_incSupSrc_len EB.Dg hD v]).trans (Nat.mul_comm _ 4)
  · exact (rp_flatMap_const_len (K := 4) _ fun v => by
      simp [rp_incSupDst_len EB.Dg hD v]).trans (Nat.mul_comm _ 4)

lemma rp_tblSpec_totalLen (EB : ExplicitLaneSymBlockParams) :
    ((restPlanTblSpec EB).map fun p => p.2.length).sum = restPlanTblSz (2 ^ EB.kD) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := rp_tbl_lens EB
  simp only [restPlanTblSpec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, restPlanTblSz]
  omega

lemma rp_tblSpec_vals_lt (EB : ExplicitLaneSymBlockParams) :
    ∀ p ∈ restPlanTblSpec EB, ∀ v ∈ p.2, v < 2 ^ EB.kD * 2 ^ EB.kD := by
  set D := 2 ^ EB.kD
  have hD4 : 4 ≤ D := rp_four_le_D EB
  have h4D : 4 * D ≤ D * D := Nat.mul_le_mul_right D hD4
  have hDlt : D ≤ D * D := le_trans (by omega) h4D
  have hD := two_pow_pos_nat EB.kD
  have hcE : Fintype.card (deg4_matrix_net EB.Dg hD).E = 4 * D := restPlan_card_E EB.Dg hD
  have hcV : Fintype.card (deg4_matrix_net EB.Dg hD).V = D := restPlan_card_V EB.Dg hD
  intro p hp v hv
  simp only [restPlanTblSpec, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [restPlanIToC, List.mem_map, List.mem_finRange, true_and] at hv
    rcases hv with ⟨i, rfl⟩
    set ih := (iIdx (deg4_matrix_net EB.Dg hD)).symm
      (Fin.cast (restPlan_card_I EB.Dg hD).symm i)
    have h1 : ih.1.val < D := ih.1.isLt; have h2 : ih.2.val < D := ih.2.isLt
    change ih.1.val * D + ih.2.val < D * D
    nlinarith
  · simp only [restPlanESrc, List.mem_map, List.mem_finRange, true_and] at hv
    rcases hv with ⟨e, rfl⟩
    exact lt_of_lt_of_le (Fin.isLt _) hDlt
  · simp only [restPlanEDst, List.mem_map, List.mem_finRange, true_and] at hv
    rcases hv with ⟨e, rfl⟩
    exact lt_of_lt_of_le (Fin.isLt _) hDlt
  · rcases List.mem_map.mp hv with ⟨u, _, rfl⟩
    exact lt_of_lt_of_le ((Fin.isLt _).trans_eq hcV) hDlt
  · rcases List.mem_flatMap.mp hv with ⟨_, _, hv⟩
    rcases List.mem_map.mp hv with ⟨e, _, rfl⟩
    exact lt_of_lt_of_le ((eIdx _ e).isLt.trans_eq hcE) h4D
  · rcases List.mem_flatMap.mp hv with ⟨_, _, hv⟩
    rcases List.mem_map.mp hv with ⟨e, _, rfl⟩
    exact lt_of_lt_of_le ((eIdx _ e).isLt.trans_eq hcE) h4D
  · rcases List.mem_flatMap.mp hv with ⟨_, _, hv⟩
    rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
    exact lt_of_lt_of_le i.2.isLt hDlt
  · rcases List.mem_flatMap.mp hv with ⟨_, _, hv⟩
    rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
    exact lt_of_lt_of_le i.1.isLt hDlt
  · rcases List.mem_flatMap.mp hv with ⟨_, _, hv⟩
    rcases List.mem_map.mp hv with ⟨e, _, rfl⟩
    exact lt_of_lt_of_le ((eIdx _ e).isLt.trans_eq hcE) h4D
  · rcases List.mem_flatMap.mp hv with ⟨_, _, hv⟩
    rcases List.mem_map.mp hv with ⟨e, _, rfl⟩
    exact lt_of_lt_of_le ((eIdx _ e).isLt.trans_eq hcE) h4D

end RestPlanAux

end RestPlanTables

/-! ### Scratch slots, `restPlanClobs`, and `MemStmt` combinators -/

section RestPlanCore

/-- Clobbered scalar slots of `hBuildRestPlan` (strictly within `{49, 274}`, `78..99`, `212..217`,
and `220..252`). -/
def restPlanClobs : List ℕ :=
  [49, 274] ++ List.range' 78 22 ++ List.range' 212 6 ++ List.range' 220 33

lemma restPlanClobs_mem_iff (x : ℕ) :
    x ∈ restPlanClobs ↔
      x = 49 ∨ x = 274 ∨ (78 ≤ x ∧ x ≤ 99) ∨ (212 ≤ x ∧ x ≤ 217) ∨ (220 ≤ x ∧ x ≤ 252) := by
  simp only [restPlanClobs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_range'_1]
  omega

lemma restPlanClobs_lt_300 : ∀ x ∈ restPlanClobs, x < 300 := fun x hx => by
  rw [restPlanClobs_mem_iff] at hx; omega

/-- Store a list of slot values (`.inl s`) and constants (`.inr c`) at `wm[pSlot] + off + j`. -/
def restPlanStoreRow (pSlot off : ℕ) : List (ℕ ⊕ ℕ) → MemStmt
  | [] => .nop
  | .inl s :: xs =>
    .seq (hStore (eAdd (eV pSlot) (eC off)) (eV s)) (restPlanStoreRow pSlot (off + 1) xs)
  | .inr c :: xs =>
    .seq (hStore (eAdd (eV pSlot) (eC off)) (eC c)) (restPlanStoreRow pSlot (off + 1) xs)

/-- Sequentially write `(slot, words)` tables at `dvHeap`, saving each start pointer in `slot`. -/
def restPlanWriteTbls : List (ℕ × List ℕ) → MemStmt
  | [] => .nop
  | (s, xs) :: rest =>
    .seq (.seq (hAssign s (eV dvHeap)) (hWriteStaticList dvHeap xs)) (restPlanWriteTbls rest)

/-- Total heap words allocated by `hBuildRestPlan` for `nG = cf.nX * 2 ^ L'`. -/
def restPlanHeapSz (EB : ExplicitLaneSymBlockParams) (nG : ℕ) : ℕ :=
  let D := 2 ^ EB.kD
  (3 * (D * D) + 25 * D + 12) + nG * (22 * (D * D) + 112 * D)

/-- Uniform per-primitive-statement step budget (`100 * w + 250`). -/
def restPlanUnitCost (w : ℕ) : ℕ := 100 * w + 250

/-! #### Fast `AllSlotsLt`, `maxConst`, and `NoStoreOut` helpers -/

namespace RestPlanAux

def rpVarsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 294)
  | .bin _ e1 e2 => rpVarsInB e1 && rpVarsInB e2
  | .load e => rpVarsInB e
  | .descr e => rpVarsInB e

lemma rp_vi {w : ℕ} (h294 : 294 ≤ 2 ^ w) :
    ∀ {e : HExpr}, rpVarsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [rpVarsInB, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h294⟩
  | .bin _ _ _, h => by
    simp only [rpVarsInB, Bool.and_eq_true] at h
    exact ⟨rp_vi h294 h.1, rp_vi h294 h.2⟩
  | .load e, h => rp_vi (e := e) h294 h
  | .descr e, h => rp_vi (e := e) h294 h

lemma rp_seq_slt {B : ℕ} {s1 s2 : MemStmt}
    (h1 : s1.AllSlotsLt B) (h2 : s2.AllSlotsLt B) : (MemStmt.seq s1 s2).AllSlotsLt B :=
  ⟨h1, h2⟩

lemma rp_assign_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    {dst : ℕ} {e : HExpr} (hd : decide (dst < 294) = true)
    (hsp : decide (e.depth ≤ 32) = true) (hv : rpVarsInB e = true) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (lt_of_lt_of_le (of_decide_eq_true hd) h294) h32
    (of_decide_eq_true hsp) (rp_vi h294 hv)

lemma rp_store_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    {a v : HExpr} (h1 : decide (a.depth ≤ 32) = true) (h2 : decide (1 + v.depth ≤ 32) = true)
    (hva : rpVarsInB a = true) (hvv : rpVarsInB v = true) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w a v h32 (of_decide_eq_true h1) (of_decide_eq_true h2)
    (rp_vi h294 hva) (rp_vi h294 hvv)

lemma rp_for_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    {idx bnd : ℕ} {lo hi : HExpr} {body : MemStmt}
    (hi1 : decide (32 ≤ idx ∧ idx < 294) = true) (hb : decide (bnd < 294) = true)
    (dlo : decide (lo.depth ≤ 32) = true) (dhi : decide (hi.depth ≤ 32) = true)
    (vlo : rpVarsInB lo = true) (vhi : rpVarsInB hi = true)
    (hB : body.AllSlotsLt (2 ^ w)) :
    (hForRange idx bnd lo hi body).AllSlotsLt (2 ^ w) :=
  let hi1' := of_decide_eq_true hi1
  hForRange_allSlotsLt w idx bnd lo hi body h32 ⟨hi1'.1, lt_of_lt_of_le hi1'.2 h294⟩
    (lt_of_lt_of_le (of_decide_eq_true hb) h294) (of_decide_eq_true dlo) (of_decide_eq_true dhi)
    (rp_vi h294 vlo) (rp_vi h294 vhi) hB

def rpAtomSlotB : ℕ ⊕ ℕ → Bool
  | .inl s => decide (32 ≤ s ∧ s < 294)
  | .inr _ => true

lemma rp_storeRow_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    {pSlot : ℕ} (hp : 32 ≤ pSlot ∧ pSlot < 294) :
    ∀ (off : ℕ) (xs : List (ℕ ⊕ ℕ)), xs.all rpAtomSlotB = true →
      (restPlanStoreRow pSlot off xs).AllSlotsLt (2 ^ w)
  | _, [], _ => trivial
  | off, .inl s :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true, rpAtomSlotB, decide_eq_true_eq] at h
    exact ⟨hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by simp [HExpr.depth])
      ⟨⟨hp.1, lt_of_lt_of_le hp.2 h294⟩, trivial⟩ ⟨h.1.1, lt_of_lt_of_le h.1.2 h294⟩,
      rp_storeRow_slt h32 h294 hp (off + 1) xs h.2⟩
  | off, .inr c :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by simp [HExpr.depth])
      ⟨⟨hp.1, lt_of_lt_of_le hp.2 h294⟩, trivial⟩ trivial,
      rp_storeRow_slt h32 h294 hp (off + 1) xs h.2⟩

lemma rp_writeTbls_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    ∀ ts : List (ℕ × List ℕ), (∀ p ∈ ts, p.1 < 294) →
      (restPlanWriteTbls ts).AllSlotsLt (2 ^ w)
  | [], _ => trivial
  | (s, xs) :: rest, h => by
    have hs : s < 2 ^ w := lt_of_lt_of_le (h (s, xs) (by simp)) h294
    have hhp : 32 ≤ dvHeap ∧ dvHeap < 2 ^ w := ⟨by decide, lt_of_lt_of_le (by decide) h294⟩
    exact ⟨⟨hAssign_allSlotsLt w s (eV dvHeap) hs h32 (by simp [HExpr.depth]) hhp,
      hWriteStaticList_allSlotsLt w dvHeap h32 hhp xs⟩,
      rp_writeTbls_slt h32 h294 rest fun p hp => h p (by simp [hp])⟩

lemma rp_seq_mc {Bnd : ℕ} {s1 s2 : MemStmt}
    (h1 : s1.maxConst < Bnd) (h2 : s2.maxConst < Bnd) : (MemStmt.seq s1 s2).maxConst < Bnd :=
  max_lt h1 h2

lemma rp_assign_mc {Bnd dst : ℕ} {e : HExpr} (he : e.maxConst < Bnd) :
    (hAssign dst e).maxConst < Bnd := by
  rwa [hAssign_maxConst]

lemma rp_store_mc {Bnd : ℕ} {a v : HExpr} (ha : a.maxConst < Bnd)
    (hv : v.maxConst < Bnd) : (hStore a v).maxConst < Bnd := by
  rw [hStore_maxConst]; exact max_lt ha hv

lemma rp_for_mc {Bnd idx bnd : ℕ} {lo hi : HExpr} {body : MemStmt}
    (h1 : 1 < Bnd) (hlo : lo.maxConst < Bnd) (hhi : hi.maxConst < Bnd)
    (hB : body.maxConst < Bnd) : (hForRange idx bnd lo hi body).maxConst < Bnd := by
  rw [hForRange_maxConst]; exact max_lt hlo (max_lt hhi (max_lt h1 hB))

lemma rp_storeRow_mc {Bnd pSlot : ℕ} (h0 : 0 < Bnd) :
    ∀ (off : ℕ) (xs : List (ℕ ⊕ ℕ)), off + xs.length ≤ Bnd →
      (∀ a ∈ xs, match a with | .inl _ => True | .inr c => c < Bnd) →
      (restPlanStoreRow pSlot off xs).maxConst < Bnd
  | _, [], _, _ => by simpa [restPlanStoreRow, MemStmt.maxConst] using h0
  | off, .inl s :: xs, hoff, hxs => by
    simp only [List.length_cons] at hoff
    refine rp_seq_mc (rp_store_mc ?_ ?_)
      (rp_storeRow_mc h0 (off + 1) xs (by omega) fun a ha => hxs a (by simp [ha]))
    · simp only [HExpr.maxConst]; omega
    · simpa [HExpr.maxConst] using h0
  | off, .inr c :: xs, hoff, hxs => by
    simp only [List.length_cons] at hoff
    have hc : c < Bnd := hxs (.inr c) (by simp)
    refine rp_seq_mc (rp_store_mc ?_ ?_)
      (rp_storeRow_mc h0 (off + 1) xs (by omega) fun a ha => hxs a (by simp [ha]))
    · simp only [HExpr.maxConst]; omega
    · simpa [HExpr.maxConst] using hc

lemma rp_writeTbls_mc {Bnd : ℕ} (h1 : 1 < Bnd) :
    ∀ ts : List (ℕ × List ℕ), (∀ p ∈ ts, ∀ v ∈ p.2, v < Bnd) →
      (restPlanWriteTbls ts).maxConst < Bnd
  | [], _ => by simp only [restPlanWriteTbls, MemStmt.maxConst]; omega
  | (s, xs) :: rest, h =>
    rp_seq_mc (rp_seq_mc (rp_assign_mc (by simp [HExpr.maxConst]; omega))
        (hWriteStaticList_maxConst Bnd dvHeap xs (h (s, xs) (by simp)) h1))
      (rp_writeTbls_mc h1 rest fun p hp => h p (by simp [hp]))

lemma rp_seq_nso {s1 s2 : MemStmt}
    (h1 : s1.NoStoreOut = true) (h2 : s2.NoStoreOut = true) :
    (MemStmt.seq s1 s2).NoStoreOut = true := by
  simp [MemStmt.NoStoreOut, h1, h2]

lemma rp_storeRow_nso (pSlot : ℕ) :
    ∀ (off : ℕ) (xs : List (ℕ ⊕ ℕ)), (restPlanStoreRow pSlot off xs).NoStoreOut = true
  | _, [] => rfl
  | off, .inl _ :: xs => rp_seq_nso (hStore_noStoreOut _ _) (rp_storeRow_nso pSlot (off + 1) xs)
  | off, .inr _ :: xs => rp_seq_nso (hStore_noStoreOut _ _) (rp_storeRow_nso pSlot (off + 1) xs)

lemma rp_writeTbls_nso :
    ∀ ts : List (ℕ × List ℕ), (restPlanWriteTbls ts).NoStoreOut = true
  | [] => rfl
  | (_, xs) :: rest =>
    rp_seq_nso (rp_seq_nso (hAssign_noStoreOut _ _) (hWriteStaticList_noStoreOut _ xs))
      (rp_writeTbls_nso rest)

end RestPlanAux

/-! #### Unit-cost Hoare wrapper `rpRun` and primitive execution lemmas -/

namespace RestPlanAux

def rpRun (w R A u : ℕ) (Dc : ℕ → ℕ) (s : MemStmt) (k : ℕ)
    (wm : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ om rem, k * restPlanUnitCost w ≤ rem →
    ∃ wm' rem',
      evalMemStmt w R A u Dc s wm om rem = some (wm', om, rem') ∧
      rem - k * restPlanUnitCost w ≤ rem' ∧
      (∀ x, wm' x < 2 ^ w) ∧
      P wm'

lemma rp_512 {w : ℕ} (hw : 9 ≤ w) : 512 ≤ 2 ^ w :=
  le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

lemma rp_half_eq {w : ℕ} (hw : 9 ≤ w) : 2 * 2 ^ (w - 1) = 2 ^ w := by
  have h : w = (w - 1) + 1 := by omega
  conv_rhs => rw [h, pow_succ']

lemma rp_lt_half {w x : ℕ} (hw : 9 ≤ w) (hx : 2 * x < 2 ^ w) : x < 2 ^ (w - 1) := by
  have := rp_half_eq hw; omega

lemma rp_nop {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) :
    rpRun w R A u Dc .nop 0 wm (fun wm' => wm' = wm) := by
  intro om rem _
  exact ⟨wm, rem, by simp [evalMemStmt], by simp, hwm, rfl⟩

lemma rp_mono {w R A u : ℕ} {Dc wm : ℕ → ℕ} {s : MemStmt} {k1 k2 : ℕ}
    {P1 P2 : (ℕ → ℕ) → Prop} (h : rpRun w R A u Dc s k1 wm P1) (hk : k1 ≤ k2)
    (hP : ∀ wm', (∀ x, wm' x < 2 ^ w) → P1 wm' → P2 wm') :
    rpRun w R A u Dc s k2 wm P2 := by
  intro om rem hrem
  have hle : k1 * restPlanUnitCost w ≤ k2 * restPlanUnitCost w := Nat.mul_le_mul_right _ hk
  obtain ⟨wm', rem', he, hr, hw', hp⟩ := h om rem (le_trans hle hrem)
  exact ⟨wm', rem', he, by omega, hw', hP wm' hw' hp⟩

lemma rp_seq {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    {s1 s2 : MemStmt} {k1 k2 k : ℕ} {P1 P2 : (ℕ → ℕ) → Prop}
    (hk : k1 + k2 ≤ k) (h1 : rpRun w R A u Dc s1 k1 wm P1)
    (h2 : ∀ wm1, (∀ x, wm1 x < 2 ^ w) → P1 wm1 → rpRun w R A u Dc s2 k2 wm1 P2) :
    rpRun w R A u Dc (.seq s1 s2) k wm P2 := by
  intro om rem hrem
  have hle : k1 * restPlanUnitCost w + k2 * restPlanUnitCost w ≤ k * restPlanUnitCost w := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hk
  obtain ⟨wm1, rem1, he1, hr1, hw1, hp1⟩ := h1 om rem (by omega)
  obtain ⟨wm2, rem2, he2, hr2, hw2, hp2⟩ := h2 wm1 hw1 hp1 om rem1 (by omega)
  exact ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm he1 he2, by omega, hw2, hp2⟩

lemma rp_assign_of {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) (dst : ℕ) (e : HExpr) {val : ℕ}
    (hd : e.depth ≤ 32) (hv : rpVarsInB e = true)
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some val)
    (hc : hExprCost w e + 24 ≤ restPlanUnitCost w) :
    rpRun w R A u Dc (hAssign dst e) 1 wm
      (fun wm' => wm' dst = val ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  intro om rem hrem
  rw [Nat.one_mul] at hrem ⊢
  have h512 := rp_512 hw
  obtain ⟨wm', rem', he, hr, hw', hval, hfr⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) (dst := dst) (e := e)
      (om := om) (rem := rem) (by omega) hd (rp_vi (by omega) hv) hwm hl hev (le_trans hc hrem)
  exact ⟨wm', rem', he, by omega, hw', hval, hfr⟩

lemma rp_store_of {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) (aE vE : HExpr) {addr val : ℕ}
    (hd1 : aE.depth ≤ 32) (hd2 : 1 + vE.depth ≤ 32)
    (hv1 : rpVarsInB aE = true) (hv2 : rpVarsInB vE = true)
    (hl1 : aE.LoadsGe 32 w R A Dc wm) (hl2 : vE.LoadsGe 32 w R A Dc wm)
    (he1 : evalHExpr w R A Dc wm aE = some addr) (he2 : evalHExpr w R A Dc wm vE = some val)
    (hc : hExprCost w aE + hExprCost w vE + 30 ≤ restPlanUnitCost w) :
    rpRun w R A u Dc (hStore aE vE) 1 wm
      (fun wm' => wm' addr = val ∧ ∀ x, 32 ≤ x → x ≠ addr → wm' x = wm x) := by
  intro om rem hrem
  rw [Nat.one_mul] at hrem ⊢
  have h512 := rp_512 hw
  obtain ⟨wm', rem', he, hr, hw', hval, hfr⟩ :=
    hDoStore (R := R) (A := A) (u := u) (Dc := Dc) (addrE := aE) (valE := vE)
      (om := om) (rem := rem) (by omega) hd1 hd2 (rp_vi (by omega) hv1) (rp_vi (by omega) hv2)
      hwm hl1 hl2 he1 he2 (le_trans hc hrem)
  exact ⟨wm', rem', he, by omega, hw', hval, hfr⟩

lemma rp_ev_v {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr_var, h]

lemma rp_a_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (dst c : ℕ) (hc : c < 2 ^ w) :
    rpRun w R A u Dc (hAssign dst (eC c)) 1 wm
      (fun wm' => wm' dst = c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) rfl trivial (evalHExpr_const hc)
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (dst s : ℕ) {v : ℕ} (hs : 32 ≤ s ∧ s < 294) (hv : wm s = v) :
    rpRun w R A u Dc (hAssign dst (eV s)) 1 wm
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hs]) trivial
    (rp_ev_v hv) (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_add_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (dst s c : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 294) (ha : wm s = a) (hlt : a + c < 2 ^ w) :
    rpRun w R A u Dc (hAssign dst (eAdd (eV s) (eC c))) 1 wm
      (fun wm' => wm' dst = a + c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hs]) ⟨trivial, trivial⟩
    (evalHExpr_add (rp_ev_v ha) (evalHExpr_const (by omega)) hlt)
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_add_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (dst s1 s2 : ℕ) {a b : ℕ} (hs1 : 32 ≤ s1 ∧ s1 < 294) (hs2 : 32 ≤ s2 ∧ s2 < 294)
    (ha : wm s1 = a) (hb : wm s2 = b) (hlt : a + b < 2 ^ w) :
    rpRun w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) 1 wm
      (fun wm' => wm' dst = a + b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hs1, hs2])
    ⟨trivial, trivial⟩ (evalHExpr_add (rp_ev_v ha) (rp_ev_v hb) hlt)
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_sub_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (dst s c : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 294) (ha : wm s = a) (hle : c ≤ a) :
    rpRun w R A u Dc (hAssign dst (eSub (eV s) (eC c))) 1 wm
      (fun wm' => wm' dst = a - c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have haw : a < 2 ^ w := ha ▸ hwm s
  exact rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hs])
    ⟨trivial, trivial⟩
    (evalHExpr_sub (rp_ev_v ha) (evalHExpr_const (by omega)) haw (by omega) hle)
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_shl1 {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (dst s : ℕ) {b : ℕ} (hs : 32 ≤ s ∧ s < 294) (hb : wm s = b) (hbw : b < w) :
    rpRun w R A u Dc (hAssign dst (eShl (eC 1) (eV s))) 1 wm
      (fun wm' => wm' dst = 2 ^ b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := rp_512 hw
  have hpow : 2 ^ b < 2 ^ w := Nat.pow_lt_pow_right (by decide) hbw
  have hev : evalHExpr w R A Dc wm (eShl (eC 1) (eV s)) = some (2 ^ b) := by
    rw [evalHExpr_shl (evalHExpr_const (by omega)) (rp_ev_v hb) hbw,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]
  exact rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hs])
    ⟨trivial, trivial⟩ hev (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_shl_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (dst s1 s2 : ℕ) {a b : ℕ} (hs1 : 32 ≤ s1 ∧ s1 < 294) (hs2 : 32 ≤ s2 ∧ s2 < 294)
    (ha : wm s1 = a) (hb : wm s2 = b) (hbw : b < w) (hlt : a * 2 ^ b < 2 ^ w) :
    rpRun w R A u Dc (hAssign dst (eShl (eV s1) (eV s2))) 1 wm
      (fun wm' => wm' dst = a * 2 ^ b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have hev : evalHExpr w R A Dc wm (eShl (eV s1) (eV s2)) = some (a * 2 ^ b) := by
    rw [evalHExpr_shl (rp_ev_v ha) (rp_ev_v hb) hbw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
  exact rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hs1, hs2])
    ⟨trivial, trivial⟩ hev (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_mul_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (dst s c : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 294) (ha : wm s = a)
    (hch : c < 2 ^ (w - 1)) (hlt : a * c < 2 ^ w) :
    rpRun w R A u Dc (hAssign dst (eMul (eV s) (eC c))) 1 wm
      (fun wm' => wm' dst = a * c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have hh := rp_half_eq hw
  exact rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hs])
    ⟨trivial, trivial⟩
    (evalHExpr_mul (rp_ev_v ha) (evalHExpr_const (by omega)) hlt hch)
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_add_mul_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) (dst sb s c : ℕ) {b a : ℕ}
    (hsb : 32 ≤ sb ∧ sb < 294) (hs : 32 ≤ s ∧ s < 294)
    (hb : wm sb = b) (ha : wm s = a) (hch : c < 2 ^ (w - 1)) (hlt : b + a * c < 2 ^ w) :
    rpRun w R A u Dc (hAssign dst (eAdd (eV sb) (eMul (eV s) (eC c)))) 1 wm
      (fun wm' => wm' dst = b + a * c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have hh := rp_half_eq hw
  exact rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hsb, hs])
    ⟨trivial, trivial, trivial⟩
    (evalHExpr_add (rp_ev_v hb)
      (evalHExpr_mul (rp_ev_v ha) (evalHExpr_const (by omega)) (by omega) hch) hlt)
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_add_mul_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) (dst sb s1 s2 : ℕ) {b a c : ℕ}
    (hsb : 32 ≤ sb ∧ sb < 294) (hs1 : 32 ≤ s1 ∧ s1 < 294) (hs2 : 32 ≤ s2 ∧ s2 < 294)
    (hb : wm sb = b) (ha : wm s1 = a) (hc : wm s2 = c)
    (hch : c < 2 ^ (w - 1)) (hlt : b + a * c < 2 ^ w) :
    rpRun w R A u Dc (hAssign dst (eAdd (eV sb) (eMul (eV s1) (eV s2)))) 1 wm
      (fun wm' => wm' dst = b + a * c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hsb, hs1, hs2])
    ⟨trivial, trivial, trivial⟩
    (evalHExpr_add (rp_ev_v hb) (evalHExpr_mul (rp_ev_v ha) (rp_ev_v hc) (by omega) hch) hlt)
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_div_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (dst s c : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 294) (ha : wm s = a)
    (hah : a < 2 ^ (w - 1)) (hc0 : 0 < c) (hc2 : 2 * c ≤ 2 ^ w) :
    rpRun w R A u Dc (hAssign dst (eDiv (eV s) (eC c))) 1 wm
      (fun wm' => wm' dst = a / c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hs]) ⟨trivial, trivial⟩
    (evalHExpr_div (rp_ev_v ha) (evalHExpr_const (by omega)) hah hc0 hc2)
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_mod_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (dst s c : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 294) (ha : wm s = a)
    (hah : a < 2 ^ (w - 1)) (hc0 : 0 < c) (hc2 : 2 * c ≤ 2 ^ w) :
    rpRun w R A u Dc (hAssign dst (eMod (eV s) (eC c))) 1 wm
      (fun wm' => wm' dst = a % c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hs]) ⟨trivial, trivial⟩
    (evalHExpr_mod (rp_ev_v ha) (evalHExpr_const (by omega)) hah hc0 hc2)
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_div_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (dst s1 s2 : ℕ) {a b : ℕ} (hs1 : 32 ≤ s1 ∧ s1 < 294) (hs2 : 32 ≤ s2 ∧ s2 < 294)
    (ha : wm s1 = a) (hb : wm s2 = b) (hah : a < 2 ^ (w - 1)) (hb0 : 0 < b) (hb2 : 2 * b ≤ 2 ^ w) :
    rpRun w R A u Dc (hAssign dst (eDiv (eV s1) (eV s2))) 1 wm
      (fun wm' => wm' dst = a / b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hs1, hs2])
    ⟨trivial, trivial⟩ (evalHExpr_div (rp_ev_v ha) (rp_ev_v hb) hah hb0 hb2)
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_mod_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (dst s1 s2 : ℕ) {a b : ℕ} (hs1 : 32 ≤ s1 ∧ s1 < 294) (hs2 : 32 ≤ s2 ∧ s2 < 294)
    (ha : wm s1 = a) (hb : wm s2 = b) (hah : a < 2 ^ (w - 1)) (hb0 : 0 < b) (hb2 : 2 * b ≤ 2 ^ w) :
    rpRun w R A u Dc (hAssign dst (eMod (eV s1) (eV s2))) 1 wm
      (fun wm' => wm' dst = a % b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hs1, hs2])
    ⟨trivial, trivial⟩ (evalHExpr_mod (rp_ev_v ha) (rp_ev_v hb) hah hb0 hb2)
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_load_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (dst s : ℕ) {a v : ℕ} (hs : 32 ≤ s ∧ s < 294) (ha : wm s = a) (ha32 : 32 ≤ a)
    (hm : wm a = v) :
    rpRun w R A u Dc (hAssign dst (eLoad (eV s))) 1 wm
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hs])
    ⟨trivial, a, rp_ev_v ha, ha32⟩ ((evalHExpr_load (rp_ev_v ha)).trans (congrArg some hm))
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_load_add_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) (dst s c : ℕ) {a v : ℕ} (hs : 32 ≤ s ∧ s < 294)
    (ha : wm s = a) (ha32 : 32 ≤ a) (hlt : a + c < 2 ^ w) (hm : wm (a + c) = v) :
    rpRun w R A u Dc (hAssign dst (eLoad (eAdd (eV s) (eC c)))) 1 wm
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have hea := evalHExpr_add (R := R) (A := A) (Dc := Dc) (rp_ev_v ha)
    (evalHExpr_const (by omega)) hlt
  rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hs])
    ⟨⟨trivial, trivial⟩, a + c, hea, by omega⟩
    ((evalHExpr_load hea).trans (congrArg some hm))
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_a_load_add_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) (dst s1 s2 : ℕ) {a b v : ℕ}
    (hs1 : 32 ≤ s1 ∧ s1 < 294) (hs2 : 32 ≤ s2 ∧ s2 < 294)
    (ha : wm s1 = a) (hb : wm s2 = b) (ha32 : 32 ≤ a) (hlt : a + b < 2 ^ w)
    (hm : wm (a + b) = v) :
    rpRun w R A u Dc (hAssign dst (eLoad (eAdd (eV s1) (eV s2)))) 1 wm
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have hea := evalHExpr_add (R := R) (A := A) (Dc := Dc) (rp_ev_v ha) (rp_ev_v hb) hlt
  rp_assign_of hw hwm dst _ (by simp [HExpr.depth]) (by simp [rpVarsInB, hs1, hs2])
    ⟨⟨trivial, trivial⟩, a + b, hea, by omega⟩
    ((evalHExpr_load hea).trans (congrArg some hm))
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_s_v_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (p s : ℕ) {a v : ℕ} (hp : 32 ≤ p ∧ p < 294) (hs : 32 ≤ s ∧ s < 294)
    (ha : wm p = a) (hv : wm s = v) :
    rpRun w R A u Dc (hStore (eV p) (eV s)) 1 wm
      (fun wm' => wm' a = v ∧ ∀ x, 32 ≤ x → x ≠ a → wm' x = wm x) :=
  rp_store_of hw hwm _ _ (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (by simp [rpVarsInB, hp]) (by simp [rpVarsInB, hs]) trivial trivial
    (rp_ev_v ha) (rp_ev_v hv) (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_s_add_v_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (p s1 s2 : ℕ) {a b v : ℕ} (hp : 32 ≤ p ∧ p < 294) (hs1 : 32 ≤ s1 ∧ s1 < 294)
    (hs2 : 32 ≤ s2 ∧ s2 < 294) (ha : wm p = a) (hb : wm s1 = b) (hv : wm s2 = v)
    (hlt : a + b < 2 ^ w) :
    rpRun w R A u Dc (hStore (eAdd (eV p) (eV s1)) (eV s2)) 1 wm
      (fun wm' => wm' (a + b) = v ∧ ∀ x, 32 ≤ x → x ≠ a + b → wm' x = wm x) :=
  rp_store_of hw hwm _ _ (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (by simp [rpVarsInB, hp, hs1]) (by simp [rpVarsInB, hs2]) ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (rp_ev_v ha) (rp_ev_v hb) hlt) (rp_ev_v hv)
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_s_add_c_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (p c s : ℕ) {a v : ℕ} (hp : 32 ≤ p ∧ p < 294) (hs : 32 ≤ s ∧ s < 294)
    (ha : wm p = a) (hv : wm s = v) (hlt : a + c < 2 ^ w) :
    rpRun w R A u Dc (hStore (eAdd (eV p) (eC c)) (eV s)) 1 wm
      (fun wm' => wm' (a + c) = v ∧ ∀ x, 32 ≤ x → x ≠ a + c → wm' x = wm x) :=
  rp_store_of hw hwm _ _ (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (by simp [rpVarsInB, hp]) (by simp [rpVarsInB, hs]) ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (rp_ev_v ha) (evalHExpr_const (by omega)) hlt) (rp_ev_v hv)
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

lemma rp_s_add_c_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (p c v : ℕ) {a : ℕ} (hp : 32 ≤ p ∧ p < 294) (ha : wm p = a)
    (hlt : a + c < 2 ^ w) (hvw : v < 2 ^ w) :
    rpRun w R A u Dc (hStore (eAdd (eV p) (eC c)) (eC v)) 1 wm
      (fun wm' => wm' (a + c) = v ∧ ∀ x, 32 ≤ x → x ≠ a + c → wm' x = wm x) :=
  rp_store_of hw hwm _ _ (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (by simp [rpVarsInB, hp]) rfl ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (rp_ev_v ha) (evalHExpr_const (by omega)) hlt) (evalHExpr_const hvw)
    (by dsimp [hExprCost, restPlanUnitCost]; omega)

def rpAtomVal (wm : ℕ → ℕ) : ℕ ⊕ ℕ → ℕ
  | .inl s => wm s
  | .inr c => c

lemma rp_storeRow_run {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (pSlot : ℕ) (hp : 32 ≤ pSlot ∧ pSlot < 294) :
    ∀ (xs : List (ℕ ⊕ ℕ)) (off ptr : ℕ) (wm : ℕ → ℕ),
      (∀ x, wm x < 2 ^ w) → wm pSlot = ptr → 300 ≤ ptr →
      ptr + off + xs.length ≤ 2 ^ w →
      xs.all rpAtomSlotB = true →
      (∀ a ∈ xs, match a with | .inl _ => True | .inr c => c < 2 ^ w) →
      rpRun w R A u Dc (restPlanStoreRow pSlot off xs) xs.length wm
        (fun wm' =>
          (∀ j (hj : j < xs.length), wm' (ptr + off + j) = rpAtomVal wm xs[j]) ∧
          (∀ x, 32 ≤ x → (x < ptr + off ∨ ptr + off + xs.length ≤ x) → wm' x = wm x))
  | [], off, ptr, wm, hwm, _, _, _, _, _ =>
    rp_mono (rp_nop hwm) le_rfl fun _ _ heq =>
      ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ => heq ▸ rfl⟩
  | .inl s :: xs, off, ptr, wm, hwm, hptr, h300, hlt, hsl, hcs => by
    simp only [List.length_cons] at hlt ⊢
    simp only [List.all_cons, Bool.and_eq_true, rpAtomSlotB, decide_eq_true_eq] at hsl
    refine rp_seq hw hwm (k1 := 1) (k2 := xs.length) (by omega)
      (rp_s_add_c_v hw hwm pSlot off s hp hsl.1 hptr rfl (by omega)) ?_
    intro wm1 hw1 ⟨hv1, hf1⟩
    have hptr1 : wm1 pSlot = ptr := (hf1 pSlot hp.1 (by omega)).trans hptr
    refine rp_mono (rp_storeRow_run hw pSlot hp xs (off + 1) ptr wm1 hw1 hptr1 h300
      (by omega) hsl.2 (fun a ha => hcs a (by simp [ha]))) le_rfl ?_
    intro wm2 _ ⟨hv2, hf2⟩
    refine ⟨fun j hj => ?_, fun x hx hrg => ?_⟩
    · cases j with
      | zero =>
        simpa [rpAtomVal] using (hf2 (ptr + off) (by omega) (Or.inl (by omega))).trans hv1
      | succ j' =>
        have h2 := hv2 j' (by omega)
        have hidx : ptr + (off + 1) + j' = ptr + off + (j' + 1) := by omega
        rw [hidx] at h2
        rw [h2]
        have hmem : xs[j']'(by omega) ∈ xs := List.getElem_mem _
        have hok := List.all_eq_true.mp hsl.2 _ hmem
        dsimp only [List.getElem_cons_succ]
        cases ha : xs[j']'(by omega) with
        | inl t =>
          rw [ha] at hok
          simp only [rpAtomSlotB, decide_eq_true_eq] at hok
          exact hf1 t hok.1 (by omega)
        | inr _ => rfl
    · exact (hf2 x hx (by omega)).trans (hf1 x hx (by omega))
  | .inr c :: xs, off, ptr, wm, hwm, hptr, h300, hlt, hsl, hcs => by
    simp only [List.length_cons] at hlt ⊢
    simp only [List.all_cons, Bool.and_eq_true] at hsl
    have hcw : c < 2 ^ w := hcs (.inr c) (by simp)
    refine rp_seq hw hwm (k1 := 1) (k2 := xs.length) (by omega)
      (rp_s_add_c_c hw hwm pSlot off c hp hptr (by omega) hcw) ?_
    intro wm1 hw1 ⟨hv1, hf1⟩
    have hptr1 : wm1 pSlot = ptr := (hf1 pSlot hp.1 (by omega)).trans hptr
    refine rp_mono (rp_storeRow_run hw pSlot hp xs (off + 1) ptr wm1 hw1 hptr1 h300
      (by omega) hsl.2 (fun a ha => hcs a (by simp [ha]))) le_rfl ?_
    intro wm2 _ ⟨hv2, hf2⟩
    refine ⟨fun j hj => ?_, fun x hx hrg => ?_⟩
    · cases j with
      | zero =>
        simpa [rpAtomVal] using (hf2 (ptr + off) (by omega) (Or.inl (by omega))).trans hv1
      | succ j' =>
        have h2 := hv2 j' (by omega)
        have hidx : ptr + (off + 1) + j' = ptr + off + (j' + 1) := by omega
        rw [hidx] at h2
        rw [h2]
        have hmem : xs[j']'(by omega) ∈ xs := List.getElem_mem _
        have hok := List.all_eq_true.mp hsl.2 _ hmem
        dsimp only [List.getElem_cons_succ]
        cases ha : xs[j']'(by omega) with
        | inl t =>
          rw [ha] at hok
          simp only [rpAtomSlotB, decide_eq_true_eq] at hok
          exact hf1 t hok.1 (by omega)
        | inr _ => rfl
    · exact (hf2 x hx (by omega)).trans (hf1 x hx (by omega))

lemma rp_writeStaticList_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) (xs : List ℕ) (ptr0 : ℕ)
    (hptr : wm dvHeap = ptr0) (h300 : 300 ≤ ptr0) (hlt : ptr0 + xs.length < 2 ^ w)
    (hxs : ∀ v ∈ xs, v < 2 ^ w) :
    rpRun w R A u Dc (hWriteStaticList dvHeap xs) xs.length wm
      (fun wm' =>
        wm' dvHeap = ptr0 + xs.length ∧
        (∀ i (hi : i < xs.length), wm' (ptr0 + i) = xs[i]) ∧
        (∀ x, 32 ≤ x → x ≠ dvHeap → (x < ptr0 ∨ ptr0 + xs.length ≤ x) → wm' x = wm x)) := by
  intro om rem hrem
  have hcost : 180 * xs.length ≤ xs.length * restPlanUnitCost w := by
    rw [Nat.mul_comm 180]
    exact Nat.mul_le_mul_left _ (by dsimp [restPlanUnitCost]; omega)
  obtain ⟨wm', rem', he, hr, hhp, hmem, hfr⟩ :=
    evalMemStmt_hWriteStaticList (R := R) (A := A) (u := u) (Dc := Dc) (by omega) dvHeap
      (by decide) xs wm om ptr0 rem hwm hptr (by omega) hlt
      (Or.inl (by dsimp [dvHeap]; omega)) hxs (le_trans hcost hrem)
  have hw' := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm' om rem' he hwm).2
  exact ⟨wm', rem', he, by omega, hw', hhp, fun i hi => hmem ⟨i, hi⟩, hfr⟩

lemma rp_writeTbls_run {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) :
    ∀ (ts : List (ℕ × List ℕ)) (ptr0 : ℕ) (wm : ℕ → ℕ),
      (∀ x, wm x < 2 ^ w) → wm dvHeap = ptr0 → 300 ≤ ptr0 →
      ptr0 + (ts.map fun p => p.2.length).sum < 2 ^ w →
      (ts.map Prod.fst).Nodup →
      (∀ p ∈ ts, 32 ≤ p.1 ∧ p.1 < 294 ∧ p.1 ≠ dvHeap) →
      (∀ p ∈ ts, ∀ v ∈ p.2, v < 2 ^ w) →
      rpRun w R A u Dc (restPlanWriteTbls ts) (ts.length + (ts.map fun p => p.2.length).sum) wm
        (fun wm' =>
          let tot := (ts.map fun p => p.2.length).sum
          wm' dvHeap = ptr0 + tot ∧
          (∀ p ∈ ts, ptr0 ≤ wm' p.1 ∧ wm' p.1 + p.2.length ≤ ptr0 + tot ∧
            ∀ i (hi : i < p.2.length), wm' (wm' p.1 + i) = p.2[i]) ∧
          (∀ x, 32 ≤ x → x ≠ dvHeap → x ∉ ts.map Prod.fst →
            (x < ptr0 ∨ ptr0 + tot ≤ x) → wm' x = wm x))
  | [], ptr0, wm, hwm, hptr, _, _, _, _, _ =>
    rp_mono (rp_nop hwm) (by simp) fun _ _ heq =>
      ⟨by simpa using heq ▸ hptr, (fun _ hp => nomatch hp), fun _ _ _ _ _ => by rw [heq]⟩
  | (s, xs) :: rest, ptr0, wm, hwm, hptr, h300, hlt, hnd, hsl, hvs => by
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hlt hnd ⊢
    obtain ⟨hs_not, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hs32, hs294, hsne⟩ := hsl (s, xs) (by simp)
    set rtot := (rest.map fun p => p.2.length).sum
    have hhead : rpRun w R A u Dc
        (.seq (hAssign s (eV dvHeap)) (hWriteStaticList dvHeap xs)) (1 + xs.length) wm
        (fun wm2 => wm2 dvHeap = ptr0 + xs.length ∧ wm2 s = ptr0 ∧
          (∀ i (hi : i < xs.length), wm2 (ptr0 + i) = xs[i]) ∧
          (∀ x, 32 ≤ x → x ≠ dvHeap → x ≠ s →
            (x < ptr0 ∨ ptr0 + xs.length ≤ x) → wm2 x = wm x)) :=
      rp_seq hw hwm (k1 := 1) (k2 := xs.length) le_rfl
        (rp_a_v hw hwm s dvHeap (by decide) hptr)
        (fun wm1 hw1 ⟨hv1, hf1⟩ =>
          rp_mono (rp_writeStaticList_run hw hw1 xs ptr0
            ((hf1 dvHeap (by decide) hsne.symm).trans hptr) h300 (by omega)
            (hvs (s, xs) (by simp))) le_rfl
            (fun wm2 _ ⟨hhp2, hm2, hf2⟩ =>
              ⟨hhp2, (hf2 s hs32 hsne (Or.inl (by omega))).trans hv1, hm2,
                fun x hx hxh hxs hrg => (hf2 x hx hxh hrg).trans (hf1 x hx hxs)⟩))
    refine rp_seq hw hwm (k1 := 1 + xs.length) (k2 := rest.length + rtot) (by omega) hhead ?_
    intro wm2 hw2 ⟨hhp2, hs2, hm2, hf2⟩
    refine rp_mono (rp_writeTbls_run hw rest (ptr0 + xs.length) wm2 hw2 hhp2 (by omega)
      (by omega) hnd' (fun p hp => hsl p (by simp [hp]))
      (fun p hp => hvs p (by simp [hp]))) le_rfl ?_
    intro wm3 _ ⟨hhp3, hok3, hf3⟩
    refine ⟨by omega, fun p hp => ?_, fun x hx hxh hxm hrg => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp'
      · dsimp only
        have hs3 : wm3 s = ptr0 :=
          (hf3 s hs32 hsne hs_not (Or.inl (by omega))).trans hs2
        refine ⟨by omega, by omega, fun i hi => ?_⟩
        rw [hs3, hf3 (ptr0 + i) (by omega) (by dsimp [dvHeap]; omega)
          (fun hm => by
            rcases List.mem_map.mp hm with ⟨q, hq, hqe⟩
            have := (hsl q (by simp [hq])).2.1; omega)
          (Or.inl (by omega))]
        exact hm2 i hi
      · obtain ⟨a, b, c⟩ := hok3 p hp'
        exact ⟨by omega, by omega, c⟩
    · simp only [List.mem_cons, not_or] at hxm
      exact (hf3 x hx hxh hxm.2 (by omega)).trans (hf2 x hx hxh hxm.1 (by omega))

/-- Forward-indexed `hForRange` execution rule in `rpRun` units (for `lo = 0`, `hiE` of cost ≤ 24).
-/
lemma rp_for_aux {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (idx bnd : ℕ) (hidx : 32 ≤ idx ∧ idx < 294) (hbnd : 32 ≤ bnd ∧ bnd < 294) (hne : idx ≠ bnd)
    (hiE : HExpr) (hi : ℕ) (hhi_d : hiE.depth ≤ 32) (hhi_v : rpVarsInB hiE = true)
    (hhi_c : hExprCost w hiE ≤ 24)
    (hhi_ev : ∀ wm1, (∀ a, 32 ≤ a → a ≠ idx → wm1 a = wm a) →
      hiE.LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 hiE = some hi)
    (hhi_w : hi < 2 ^ w)
    (body : MemStmt) (hnso : body.NoStoreOut = true) (kBody : ℕ)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_fr : ∀ k wm1 wm2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → wm1 a = wm2 a) →
      Inv k wm1 → Inv k wm2)
    (hInv_0 : Inv 0 wm)
    (hStep : ∀ k wm', k < hi → (∀ x, wm' x < 2 ^ w) → wm' idx = k → wm' bnd = hi →
      Inv k wm' →
      rpRun w R A u Dc body kBody wm'
        (fun wm1 => wm1 idx = k ∧ wm1 bnd = hi ∧ Inv (k + 1) wm1)) :
    rpRun w R A u Dc (hForRange idx bnd (eC 0) hiE body) (1 + hi * (kBody + 1)) wm
      (fun wm' => Inv hi wm') := by
  intro om rem hrem
  have h512 := rp_512 hw
  have hU : 250 ≤ restPlanUnitCost w := by dsimp [restPlanUnitCost]; omega
  have hcost : (hExprCost w (eC 0) + 24) + (hExprCost w hiE + 24) +
      ((hi - 0) * (kBody * restPlanUnitCost w + 174) + 36) ≤
      (1 + hi * (kBody + 1)) * restPlanUnitCost w := by
    have h1 : kBody * restPlanUnitCost w + 174 ≤ (kBody + 1) * restPlanUnitCost w := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : hi * (kBody * restPlanUnitCost w + 174) ≤
        hi * ((kBody + 1) * restPlanUnitCost w) := Nat.mul_le_mul_left hi h1
    rw [Nat.sub_zero, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    dsimp only [hExprCost]
    omega
  let Inv' : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ hi ∧ wm' idx = hi - n ∧ wm' bnd = hi ∧ Inv (hi - n) wm'
  obtain ⟨wm', om', rem', he, hr, hfin⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc) (by omega)
      idx bnd ⟨hidx.1, by omega⟩ ⟨hbnd.1, by omega⟩ hne (eC 0) hiE body
      (kBody * restPlanUnitCost w) (by simp [HExpr.depth]) hhi_d trivial (rp_vi (by omega) hhi_v)
      wm om rem 0 hi hwm trivial (evalHExpr_const (by omega)) hhi_ev (Nat.zero_le _) hhi_w Inv'
      (fun n w1 w2 heq ⟨hn, hi1, hb1, hI⟩ =>
        ⟨hn, (heq idx hidx.1).symm.trans hi1, (heq bnd hbnd.1).symm.trans hb1,
          hInv_fr _ w1 w2 (fun a ha _ _ => heq a ha) hI⟩)
      (fun w2 hw2 => by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [hw2 idx hidx.1, Function.update_of_ne hne, Function.update_self]; omega
        · rw [hw2 bnd hbnd.1, Function.update_self]
        · rw [show hi - (hi - 0) = 0 by omega]
          exact hInv_fr 0 wm w2 (fun a ha hai hab => by
            rw [hw2 a ha, Function.update_of_ne hab, Function.update_of_ne hai]) hInv_0)
      (fun n w' ⟨hn, hi1, hb1, _⟩ => ⟨hb1, hi1, fun h0 => by omega⟩)
      (fun n w' om' rem' hn0 ⟨hn, hi1, hb1, hI⟩ hw' hr' => by
        obtain ⟨w1, r1, he1, hr1, _, hwi, hwb, hI1⟩ :=
          hStep (hi - n) w' (by omega) hw' hi1 hb1 hI om' rem' hr'
        refine ⟨w1, om', r1, he1, hr1, hwi.trans hi1.symm, hwb.trans hb1.symm,
          by omega, ?_, ?_, ?_⟩
        · rw [Function.update_self, hi1]; omega
        · rw [Function.update_of_ne hne.symm, hwb]
        · rw [show hi - (n - 1) = hi - n + 1 by omega]
          exact hInv_fr _ w1 _ (fun a _ hai _ => (Function.update_of_ne hai _ _).symm) hI1)
      (le_trans hcost hrem)
  have hom : om' = om := evalMemStmt_hForRange_om_eq (by omega) hnso he
  rw [hom] at he
  have hw' := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm' om rem' he hwm).2
  exact ⟨wm', rem', he, by omega, hw', by simpa using hfin.2.2.2⟩

lemma rp_for_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (idx bnd hi : ℕ) (hidx : 32 ≤ idx ∧ idx < 294) (hbnd : 32 ≤ bnd ∧ bnd < 294)
    (hne : idx ≠ bnd) (hhi_w : hi < 2 ^ w)
    (body : MemStmt) (hnso : body.NoStoreOut = true) (kBody : ℕ)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_fr : ∀ k wm1 wm2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → wm1 a = wm2 a) →
      Inv k wm1 → Inv k wm2)
    (hInv_0 : Inv 0 wm)
    (hStep : ∀ k wm', k < hi → (∀ x, wm' x < 2 ^ w) → wm' idx = k → wm' bnd = hi →
      Inv k wm' →
      rpRun w R A u Dc body kBody wm'
        (fun wm1 => wm1 idx = k ∧ wm1 bnd = hi ∧ Inv (k + 1) wm1)) :
    rpRun w R A u Dc (hForRange idx bnd (eC 0) (eC hi) body) (1 + hi * (kBody + 1)) wm
      (fun wm' => Inv hi wm') :=
  rp_for_aux hw hwm idx bnd hidx hbnd hne (eC hi) hi (by simp [HExpr.depth]) rfl
    (by simp [hExprCost]) (fun _ _ => ⟨trivial, evalHExpr_const hhi_w⟩) hhi_w body hnso kBody
    Inv hInv_fr hInv_0 hStep

lemma rp_for_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (idx bnd sHi hi : ℕ) (hidx : 32 ≤ idx ∧ idx < 294) (hbnd : 32 ≤ bnd ∧ bnd < 294)
    (hsHi : 32 ≤ sHi ∧ sHi < 294) (hne : idx ≠ bnd) (hneS : sHi ≠ idx) (hval : wm sHi = hi)
    (body : MemStmt) (hnso : body.NoStoreOut = true) (kBody : ℕ)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_fr : ∀ k wm1 wm2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → wm1 a = wm2 a) →
      Inv k wm1 → Inv k wm2)
    (hInv_0 : Inv 0 wm)
    (hStep : ∀ k wm', k < hi → (∀ x, wm' x < 2 ^ w) → wm' idx = k → wm' bnd = hi →
      Inv k wm' →
      rpRun w R A u Dc body kBody wm'
        (fun wm1 => wm1 idx = k ∧ wm1 bnd = hi ∧ Inv (k + 1) wm1)) :
    rpRun w R A u Dc (hForRange idx bnd (eC 0) (eV sHi) body) (1 + hi * (kBody + 1)) wm
      (fun wm' => Inv hi wm') :=
  rp_for_aux hw hwm idx bnd hidx hbnd hne (eV sHi) hi (by simp [HExpr.depth])
    (by simp [rpVarsInB, hsHi]) (by simp [hExprCost])
    (fun w1 hf1 => ⟨trivial, rp_ev_v ((hf1 sHi hsHi.1 hneS).trans hval)⟩)
    (hval ▸ hwm sHi) body hnso kBody Inv hInv_fr hInv_0 hStep

end RestPlanAux

/-! ### Part 1 builders: `init`, header, `aArr`, `ndArcs`, `supArcs` -/

/-- Compute scalar dimensions and `FGMem` table pointers into slots `224..229, 235..237`. -/
def restPlanInitDims (kD D : ℕ) : MemStmt :=
  mSeqList
    [ hAssign 94 (eSub (eV dvCurL) (eC kD)),
      hAssign 224 (eShl (eC 1) (eV 94)),
      hAssign 225 (eShl (eV dvCurNX) (eV 94)),
      hAssign 226 (eMul (eV 225) (eC D)),
      hAssign 227 (eMul (eV 225) (eC 2)),
      hAssign 228 (eLoad (eAdd (eV dvCurFg) (eC 2))),
      hAssign 229 (eLoad (eAdd (eV dvCurFg) (eC 3))),
      hAssign 235 (eC (4 * D + 2)),
      hAssign 236 (eC (6 * D)),
      hAssign 94 (eC 84),
      hAssign 95 (eC D),
      hAssign 237 (eAdd (eV 94) (eMul (eV 95) (eC 20))) ]

/-- Compute `planPtr`, section pointers `230..234`, and final `dvHeap = planEnd`. -/
def restPlanInitPtrs (D : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvPlanPtr (eV dvHeap),
      hAssign 230 (eAdd (eV dvPlanPtr) (eC 12)),
      hAssign 231 (eAdd (eV 230) (eMul (eV 227) (eC (D * D)))),
      hAssign 232 (eAdd (eV 231) (eMul (eV 226) (eC 3))),
      hAssign 94 (eMul (eV 227) (eC (4 * D))),
      hAssign 233 (eAdd (eV 232) (eMul (eV 94) (eC 2))),
      hAssign 234 (eAdd (eV 233) (eMul (eV 226) (eC 9))),
      hAssign dvHeap (eAdd (eV 234) (eMul (eV 226) (eV 237))) ]

/-- Write the 12-word `SubstPlanMem` header at `dvPlanPtr`. -/
noncomputable def restPlanWriteHdr (EB : ExplicitLaneSymBlockParams)
    (bBitsS bBitsE maxDeg maxArgs : ℕ) : MemStmt :=
  restPlanStoreRow dvPlanPtr 0
    [ .inl 226, .inl 227, .inl 226,
      .inr bBitsS, .inr bBitsE,
      .inr (s1FrameSize (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)) EB.ED.P),
      .inr maxDeg, .inr maxArgs,
      .inl 230, .inl 231, .inl 232, .inl 233 ]

/-- Fill `aArr` (`numΓ * (D * D)` demand widths in `iIdx` order). -/
def restPlanBuildAArr (D : ℕ) : MemStmt :=
  hForRange 78 79 (eC 0) (eV 227) <|
    mSeqList
      [ hAssign 82 (eMul (eV 78) (eC (D * D))),
        hAssign 83 (eAdd (eV 226) (eV 82)),
        hAssign 84 (eAdd (eV 230) (eV 82)),
        hForRange 80 81 (eC 0) (eC (D * D)) <|
          mSeqList
            [ hAssign 94 (eLoad (eAdd (eV 212) (eV 80))),
              hAssign 95 (eAdd (eV 83) (eV 94)),
              hAssign 96 (eAdd (eV 229) (eMul (eV 95) (eC 3))),
              hAssign 97 (eLoad (eAdd (eV 96) (eC 2))),
              hStore (eAdd (eV 84) (eV 80)) (eV 97) ] ]

/-- Fill `ndArcs` (`numV` triples `(src, dst, k)` copied from `S1`'s first `numV` arcs). -/
def restPlanBuildNdArcs : MemStmt :=
  hForRange 78 79 (eC 0) (eV 226) <|
    mSeqList
      [ hAssign 94 (eAdd (eV 229) (eMul (eV 78) (eC 3))),
        hAssign 95 (eLoad (eV 94)),
        hAssign 96 (eLoad (eAdd (eV 94) (eC 1))),
        hAssign 97 (eAdd (eV 231) (eMul (eV 78) (eC 3))),
        restPlanStoreRow 97 0 [.inl 95, .inl 96, .inl 78] ]

/-- Fill `supArcs` (`numΓ * (4 * D)` pairs `(srcPos, dstPos)` in `eIdx` order). -/
def restPlanBuildSupArcs (D : ℕ) : MemStmt :=
  hForRange 78 79 (eC 0) (eV 227) <|
    mSeqList
      [ hAssign 94 (eDiv (eV 78) (eC 2)),
        hAssign 82 (eDiv (eV 94) (eV 224)),
        hAssign 83 (eMod (eV 94) (eV 224)),
        hAssign 84 (eMul (eV 82) (eC D)),
        hAssign 85 (eMul (eV 78) (eC (4 * D))),
        hForRange 80 81 (eC 0) (eC (4 * D)) <|
          mSeqList
            [ hAssign 94 (eLoad (eAdd (eV 213) (eV 80))),
              hAssign 95 (eAdd (eV 84) (eV 94)),
              hAssign 96 (eAdd (eV 83) (eMul (eV 95) (eV 224))),
              hAssign 94 (eLoad (eAdd (eV 214) (eV 80))),
              hAssign 95 (eAdd (eV 84) (eV 94)),
              hAssign 97 (eAdd (eV 83) (eMul (eV 95) (eV 224))),
              hAssign 98 (eAdd (eV 85) (eV 80)),
              hAssign 99 (eAdd (eV 232) (eMul (eV 98) (eC 2))),
              restPlanStoreRow 99 0 [.inl 96, .inl 97] ] ]

/-! #### Part 1 `AllSlotsLt`, `maxConst`, `NoStoreOut` -/

namespace RestPlanAux

lemma rp_initDims_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (kD D : ℕ) :
    (restPlanInitDims kD D).AllSlotsLt (2 ^ w) := by
  dsimp only [restPlanInitDims, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | (with_reducible apply rp_assign_slt h32 h294) <;> rfl

lemma rp_initPtrs_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (D : ℕ) :
    (restPlanInitPtrs D).AllSlotsLt (2 ^ w) := by
  dsimp only [restPlanInitPtrs, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | (with_reducible apply rp_assign_slt h32 h294) <;> rfl

lemma rp_writeHdr_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (EB : ExplicitLaneSymBlockParams) (bS bE mD mA : ℕ) :
    (restPlanWriteHdr EB bS bE mD mA).AllSlotsLt (2 ^ w) :=
  rp_storeRow_slt h32 h294 (by decide) 0 _ rfl

lemma rp_buildAArr_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (D : ℕ) :
    (restPlanBuildAArr D).AllSlotsLt (2 ^ w) := by
  dsimp only [restPlanBuildAArr, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | (with_reducible apply rp_assign_slt h32 h294) <;> rfl
    | (with_reducible apply rp_store_slt h32 h294) <;> rfl
    | (with_reducible apply rp_for_slt h32 h294); rfl; rfl; rfl; rfl; rfl; rfl

lemma rp_buildNdArcs_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    restPlanBuildNdArcs.AllSlotsLt (2 ^ w) := by
  dsimp only [restPlanBuildNdArcs, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | (with_reducible apply rp_assign_slt h32 h294) <;> rfl
    | (with_reducible apply rp_for_slt h32 h294); rfl; rfl; rfl; rfl; rfl; rfl
    | exact rp_storeRow_slt h32 h294 (by decide) _ _ rfl

lemma rp_buildSupArcs_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (D : ℕ) :
    (restPlanBuildSupArcs D).AllSlotsLt (2 ^ w) := by
  dsimp only [restPlanBuildSupArcs, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | (with_reducible apply rp_assign_slt h32 h294) <;> rfl
    | (with_reducible apply rp_for_slt h32 h294); rfl; rfl; rfl; rfl; rfl; rfl
    | exact rp_storeRow_slt h32 h294 (by decide) _ _ rfl

lemma rp_initDims_nso (kD D : ℕ) : (restPlanInitDims kD D).NoStoreOut = true := by
  dsimp only [restPlanInitDims, mSeqList]
  repeat' first | with_reducible apply rp_seq_nso | exact hAssign_noStoreOut _ _

lemma rp_initPtrs_nso (D : ℕ) : (restPlanInitPtrs D).NoStoreOut = true := by
  dsimp only [restPlanInitPtrs, mSeqList]
  repeat' first | with_reducible apply rp_seq_nso | exact hAssign_noStoreOut _ _

lemma rp_buildAArr_nso (D : ℕ) : (restPlanBuildAArr D).NoStoreOut = true := by
  dsimp only [restPlanBuildAArr, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible apply hForRange_noStoreOut
    | exact hAssign_noStoreOut _ _
    | exact hStore_noStoreOut _ _

lemma rp_buildNdArcs_nso : restPlanBuildNdArcs.NoStoreOut = true := by
  dsimp only [restPlanBuildNdArcs, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible apply hForRange_noStoreOut
    | exact hAssign_noStoreOut _ _
    | exact rp_storeRow_nso _ _ _

lemma rp_buildSupArcs_nso (D : ℕ) : (restPlanBuildSupArcs D).NoStoreOut = true := by
  dsimp only [restPlanBuildSupArcs, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible apply hForRange_noStoreOut
    | exact hAssign_noStoreOut _ _
    | exact rp_storeRow_nso _ _ _

lemma rp_initDims_mc {Bnd kD D : ℕ} (h84 : 84 < Bnd) (hk : kD < Bnd) (h6D : 6 * D < Bnd)
    (h4D2 : 4 * D + 2 < Bnd) : (restPlanInitDims kD D).maxConst < Bnd := by
  dsimp only [restPlanInitDims, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_mc
    | (with_reducible apply rp_assign_mc); (simp only [HExpr.maxConst]; omega)

lemma rp_initPtrs_mc {Bnd D : ℕ} (h12 : 12 < Bnd) (hDD : D * D < Bnd)
    (h4D : 4 * D < Bnd) : (restPlanInitPtrs D).maxConst < Bnd := by
  dsimp only [restPlanInitPtrs, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_mc
    | (with_reducible apply rp_assign_mc); (simp only [HExpr.maxConst]; omega)

lemma rp_writeHdr_mc {Bnd : ℕ} (EB : ExplicitLaneSymBlockParams) (bS bE mD mA : ℕ)
    (h12 : 12 ≤ Bnd)
    (hs1 : s1FrameSize (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)) EB.ED.P < Bnd)
    (hbS : bS < Bnd) (hbE : bE < Bnd) (hmD : mD < Bnd) (hmA : mA < Bnd) :
    (restPlanWriteHdr EB bS bE mD mA).maxConst < Bnd := by
  refine rp_storeRow_mc (by omega) 0 _ (by simpa using h12) fun a ha => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    trivial

lemma rp_buildAArr_mc {Bnd D : ℕ} (h3 : 3 < Bnd) (hDD : D * D < Bnd) :
    (restPlanBuildAArr D).maxConst < Bnd := by
  dsimp only [restPlanBuildAArr, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_mc
    | (with_reducible apply rp_assign_mc); (simp only [HExpr.maxConst]; omega)
    | (with_reducible apply rp_store_mc) <;> (simp only [HExpr.maxConst]; omega)
    | (with_reducible apply rp_for_mc (by omega : 1 < Bnd));
        (simp only [HExpr.maxConst]; omega); (simp only [HExpr.maxConst]; omega)

lemma rp_buildNdArcs_mc {Bnd : ℕ} (h3 : 3 < Bnd) :
    restPlanBuildNdArcs.maxConst < Bnd := by
  dsimp only [restPlanBuildNdArcs, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_mc
    | (with_reducible apply rp_assign_mc); (simp only [HExpr.maxConst]; omega)
    | (with_reducible apply rp_for_mc (by omega : 1 < Bnd));
        (simp only [HExpr.maxConst]; omega); (simp only [HExpr.maxConst]; omega)
    | exact rp_storeRow_mc (by omega) 0 _ (by simp; omega) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> trivial)

lemma rp_buildSupArcs_mc {Bnd D : ℕ} (h3 : 3 < Bnd) (h4D : 4 * D < Bnd) :
    (restPlanBuildSupArcs D).maxConst < Bnd := by
  dsimp only [restPlanBuildSupArcs, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_mc
    | (with_reducible apply rp_assign_mc); (simp only [HExpr.maxConst]; omega)
    | (with_reducible apply rp_for_mc (by omega : 1 < Bnd));
        (simp only [HExpr.maxConst]; omega); (simp only [HExpr.maxConst]; omega)
    | exact rp_storeRow_mc (by omega) 0 _ (by simp; omega) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> trivial)

end RestPlanAux

/-! #### Part 1 execution proofs -/

namespace RestPlanAux

lemma rp_initDims_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) {kD D nX L' oldFg vTblP aTblP : ℕ}
    (hNX : wm dvCurNX = nX) (hL : wm dvCurL = kD + L') (hFg : wm dvCurFg = oldFg)
    (hFg300 : 300 ≤ oldFg) (hFgW : oldFg + 4 ≤ 2 ^ w)
    (hVT : wm (oldFg + 2) = vTblP) (hAT : wm (oldFg + 3) = aTblP)
    (hLp : L' < w) (hDh : D < 2 ^ (w - 1))
    (hNG : nX * 2 ^ L' < 2 ^ w) (hNV : nX * 2 ^ L' * D < 2 ^ w)
    (hNGr : nX * 2 ^ L' * 2 < 2 ^ w) (hVb : 84 + D * 20 < 2 ^ w) :
    rpRun w R A u Dc (restPlanInitDims kD D) 12 wm
      (fun wm' =>
        wm' 224 = 2 ^ L' ∧ wm' 225 = nX * 2 ^ L' ∧
        wm' 226 = nX * 2 ^ L' * D ∧ wm' 227 = nX * 2 ^ L' * 2 ∧
        wm' 228 = vTblP ∧ wm' 229 = aTblP ∧
        wm' 235 = 4 * D + 2 ∧ wm' 236 = 6 * D ∧ wm' 237 = 84 + D * 20 ∧
        ∀ x, 32 ≤ x → x ≠ 94 → x ≠ 95 → ¬ (224 ≤ x ∧ x ≤ 229) → ¬ (235 ≤ x ∧ x ≤ 237) →
          wm' x = wm x) := by
  have h512 := rp_512 hw
  have h2h : 2 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  have h20h : 20 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  dsimp only [restPlanInitDims, mSeqList]
  refine rp_seq hw hwm (k1 := 1) (k2 := 11) le_rfl
    (rp_a_sub_c hw hwm 94 dvCurL kD (by decide) hL (by omega)) fun w1 hw1 ⟨v1, f1⟩ => ?_
  rw [Nat.add_sub_cancel_left] at v1
  refine rp_seq hw hw1 (k1 := 1) (k2 := 10) le_rfl
    (rp_a_shl1 hw hw1 224 94 (by decide) v1 hLp) fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine rp_seq hw hw2 (k1 := 1) (k2 := 9) le_rfl
    (rp_a_shl_v hw hw2 225 dvCurNX 94 (by decide) (by decide)
      (by rw [f2 _ (by decide) (by decide), f1 _ (by decide) (by decide), hNX])
      (by rw [f2 _ (by decide) (by decide), v1]) hLp hNG) fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine rp_seq hw hw3 (k1 := 1) (k2 := 8) le_rfl
    (rp_a_mul_c hw hw3 226 225 D (by decide) v3 hDh hNV) fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine rp_seq hw hw4 (k1 := 1) (k2 := 7) le_rfl
    (rp_a_mul_c hw hw4 227 225 2 (by decide)
      (by rw [f4 _ (by decide) (by decide), v3]) h2h hNGr) fun w5 hw5 ⟨v5, f5⟩ => ?_
  have hfg5 : w5 dvCurFg = oldFg := by
    rw [f5 _ (by decide) (by decide), f4 _ (by decide) (by decide),
      f3 _ (by decide) (by decide), f2 _ (by decide) (by decide),
      f1 _ (by decide) (by decide), hFg]
  have hvt5 : w5 (oldFg + 2) = vTblP := by
    rw [f5 _ (by omega) (by omega), f4 _ (by omega) (by omega),
      f3 _ (by omega) (by omega), f2 _ (by omega) (by omega),
      f1 _ (by omega) (by omega), hVT]
  refine rp_seq hw hw5 (k1 := 1) (k2 := 6) le_rfl
    (rp_a_load_add_c hw hw5 228 dvCurFg 2 (by decide) hfg5 (by omega) (by omega) hvt5)
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  have hat6 : w6 (oldFg + 3) = aTblP := by
    rw [f6 _ (by omega) (by omega), f5 _ (by omega) (by omega), f4 _ (by omega) (by omega),
      f3 _ (by omega) (by omega), f2 _ (by omega) (by omega),
      f1 _ (by omega) (by omega), hAT]
  refine rp_seq hw hw6 (k1 := 1) (k2 := 5) le_rfl
    (rp_a_load_add_c hw hw6 229 dvCurFg 3 (by decide)
      (by rw [f6 _ (by decide) (by decide), hfg5]) (by omega) (by omega) hat6)
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  refine rp_seq hw hw7 (k1 := 1) (k2 := 4) le_rfl
    (rp_a_c hw hw7 235 (4 * D + 2) (by omega)) fun w8 hw8 ⟨v8, f8⟩ => ?_
  refine rp_seq hw hw8 (k1 := 1) (k2 := 3) le_rfl
    (rp_a_c hw hw8 236 (6 * D) (by omega)) fun w9 hw9 ⟨v9, f9⟩ => ?_
  refine rp_seq hw hw9 (k1 := 1) (k2 := 2) le_rfl
    (rp_a_c hw hw9 94 84 (by omega)) fun w10 hw10 ⟨v10, f10⟩ => ?_
  refine rp_seq hw hw10 (k1 := 1) (k2 := 1) le_rfl
    (rp_a_c hw hw10 95 D (by omega)) fun w11 hw11 ⟨v11, f11⟩ => ?_
  refine rp_mono (rp_a_add_mul_c hw hw11 237 94 95 20 (by decide) (by decide)
    (by rw [f11 _ (by decide) (by decide), v10]) v11 h20h hVb) le_rfl ?_
  intro w12 _ ⟨v12, f12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, v12, ?_⟩
  · simp [f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, v2]
  · simp [f12, f11, f10, f9, f8, f7, f6, f5, f4, v3]
  · simp [f12, f11, f10, f9, f8, f7, f6, f5, v4]
  · simp [f12, f11, f10, f9, f8, f7, f6, v5]
  · simp [f12, f11, f10, f9, f8, f7, v6]
  · simp [f12, f11, f10, f9, f8, v7]
  · simp [f12, f11, f10, f9, v8]
  · simp [f12, f11, f10, v9]
  · intro x hx h94 h95 ha hb
    rw [f12 x hx (by omega), f11 x hx (by omega), f10 x hx (by omega), f9 x hx (by omega),
      f8 x hx (by omega), f7 x hx (by omega), f6 x hx (by omega), f5 x hx (by omega),
      f4 x hx (by omega), f3 x hx (by omega), f2 x hx (by omega), f1 x hx (by omega)]

lemma rp_initPtrs_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) {D planPtr numV numG vbS : ℕ}
    (hHp : wm dvHeap = planPtr) (hNV : wm 226 = numV) (hNG : wm 227 = numG)
    (hVb : wm 237 = vbS) (hDDh : D * D < 2 ^ (w - 1)) (h4Dh : 4 * D < 2 ^ (w - 1))
    (hVbh : vbS < 2 ^ (w - 1))
    (hEnd : planPtr + 12 + numG * (D * D) + numV * 3 + numG * (4 * D) * 2 +
      numV * 9 + numV * vbS < 2 ^ w) :
    let aP := planPtr + 12
    let ndP := aP + numG * (D * D)
    let supP := ndP + numV * 3
    let vhP := supP + numG * (4 * D) * 2
    let vbP := vhP + numV * 9
    rpRun w R A u Dc (restPlanInitPtrs D) 8 wm
      (fun wm' =>
        wm' dvPlanPtr = planPtr ∧ wm' 230 = aP ∧ wm' 231 = ndP ∧ wm' 232 = supP ∧
        wm' 233 = vhP ∧ wm' 234 = vbP ∧ wm' dvHeap = vbP + numV * vbS ∧
        ∀ x, 32 ≤ x → x ≠ dvHeap → x ≠ dvPlanPtr → x ≠ 94 → ¬ (230 ≤ x ∧ x ≤ 234) →
          wm' x = wm x) := by
  have h512 := rp_512 hw
  have h2h : 2 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  have h3h : 3 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  have h9h : 9 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  dsimp only [restPlanInitPtrs, mSeqList]
  refine rp_seq hw hwm (k1 := 1) (k2 := 7) le_rfl
    (rp_a_v hw hwm dvPlanPtr dvHeap (by decide) hHp) fun w1 hw1 ⟨v1, f1⟩ => ?_
  have f1' : ∀ x, 32 ≤ x → x ≠ 274 → w1 x = wm x := f1
  refine rp_seq hw hw1 (k1 := 1) (k2 := 6) le_rfl
    (rp_a_add_c hw hw1 230 dvPlanPtr 12 (by decide) v1 (by omega)) fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine rp_seq hw hw2 (k1 := 1) (k2 := 5) le_rfl
    (rp_a_add_mul_c hw hw2 231 230 227 (D * D) (by decide) (by decide) v2
      (show w2 227 = numG by simp [f2, f1', hNG]) hDDh (by omega)) fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine rp_seq hw hw3 (k1 := 1) (k2 := 4) le_rfl
    (rp_a_add_mul_c hw hw3 232 231 226 3 (by decide) (by decide) v3
      (show w3 226 = numV by simp [f3, f2, f1', hNV]) h3h (by omega)) fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine rp_seq hw hw4 (k1 := 1) (k2 := 3) le_rfl
    (rp_a_mul_c hw hw4 94 227 (4 * D) (by decide)
      (show w4 227 = numG by simp [f4, f3, f2, f1', hNG]) h4Dh (by omega))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  refine rp_seq hw hw5 (k1 := 1) (k2 := 2) le_rfl
    (rp_a_add_mul_c hw hw5 233 232 94 2 (by decide) (by decide)
      ((f5 232 (by decide) (by decide)).trans v4) v5 h2h (by omega))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  refine rp_seq hw hw6 (k1 := 1) (k2 := 1) le_rfl
    (rp_a_add_mul_c hw hw6 234 233 226 9 (by decide) (by decide) v6
      (show w6 226 = numV by simp [f6, f5, f4, f3, f2, f1', hNV]) h9h (by omega))
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  refine rp_mono (rp_a_add_mul_v hw hw7 dvHeap 234 226 237 (by decide) (by decide) (by decide) v7
    (show w7 226 = numV by simp [f7, f6, f5, f4, f3, f2, f1', hNV])
    (show w7 237 = vbS by simp [f7, f6, f5, f4, f3, f2, f1', hVb]) hVbh (by omega)) le_rfl ?_
  intro w8 _ ⟨v8, f8⟩
  have f8' : ∀ x, 32 ≤ x → x ≠ 49 → w8 x = w7 x := f8
  have v1' : w1 274 = planPtr := v1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, v8, ?_⟩
  · change w8 274 = planPtr; simp [f8', f7, f6, f5, f4, f3, f2, v1']
  · simp [f8', f7, f6, f5, f4, f3, v2]
  · simp [f8', f7, f6, f5, f4, v3]
  · simp [f8', f7, f6, f5, v4]
  · simp [f8', f7, v6]
  · simp [f8', v7]
  · intro x hx hhp hpl h94 ha
    rw [f8 x hx hhp, f7 x hx (by omega), f6 x hx (by omega), f5 x hx h94,
      f4 x hx (by omega), f3 x hx (by omega), f2 x hx (by omega), f1 x hx hpl]

lemma rp_buildAArr_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) {D numV numG iToCP aTblP aArrP : ℕ}
    (hIT : wm 212 = iToCP) (hNV : wm 226 = numV) (hNG : wm 227 = numG)
    (hAT : wm 229 = aTblP) (hAP : wm 230 = aArrP)
    (hIT300 : 300 ≤ iToCP) (hITle : iToCP + D * D ≤ aArrP)
    (hAT300 : 300 ≤ aTblP) (hATle : aTblP + 3 * (numV + numG * (D * D)) ≤ aArrP)
    (hAPw : aArrP + numG * (D * D) < 2 ^ w)
    (hDDh : D * D < 2 ^ (w - 1))
    (hITlt : ∀ i < D * D, wm (iToCP + i) < D * D) :
    rpRun w R A u Dc (restPlanBuildAArr D) (1 + numG * (5 + D * D * 6)) wm
      (fun wm' =>
        (∀ g < numG, ∀ i < D * D,
          wm' (aArrP + g * (D * D) + i) =
            wm (aTblP + 3 * (numV + g * (D * D) + wm (iToCP + i)) + 2)) ∧
        (∀ x, 32 ≤ x → ¬ (78 ≤ x ∧ x ≤ 99) →
          (x < aArrP ∨ aArrP + numG * (D * D) ≤ x) → wm' x = wm x)) := by
  have h512 := rp_512 hw
  have h3h : 3 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  have hDDw : D * D < 2 ^ w := by have := rp_half_eq hw; omega
  have hAP300 : 300 ≤ aArrP := by omega
  let nI := D * D
  have hATle' : aTblP + 3 * (numV + numG * nI) ≤ aArrP := hATle
  have hAPw' : aArrP + numG * nI < 2 ^ w := hAPw
  let OInv : ℕ → (ℕ → ℕ) → Prop := fun g w' =>
    (∀ g' < g, ∀ i < nI,
      w' (aArrP + g' * nI + i) =
        wm (aTblP + 3 * (numV + g' * nI + wm (iToCP + i)) + 2)) ∧
    (∀ x, 32 ≤ x → ¬ (78 ≤ x ∧ x ≤ 99) →
      (x < aArrP ∨ aArrP + g * nI ≤ x) → w' x = wm x)
  let inBody := mSeqList
    [ hAssign 94 (eLoad (eAdd (eV 212) (eV 80))),
      hAssign 95 (eAdd (eV 83) (eV 94)),
      hAssign 96 (eAdd (eV 229) (eMul (eV 95) (eC 3))),
      hAssign 97 (eLoad (eAdd (eV 96) (eC 2))),
      hStore (eAdd (eV 84) (eV 80)) (eV 97) ]
  have hInNso : inBody.NoStoreOut = true := by
    dsimp only [inBody, mSeqList]
    repeat' first
      | with_reducible apply rp_seq_nso
      | exact hAssign_noStoreOut _ _
      | exact hStore_noStoreOut _ _
  have hOutNso : (mSeqList
      [ hAssign 82 (eMul (eV 78) (eC nI)),
        hAssign 83 (eAdd (eV 226) (eV 82)),
        hAssign 84 (eAdd (eV 230) (eV 82)),
        hForRange 80 81 (eC 0) (eC nI) inBody ]).NoStoreOut = true := by
    dsimp only [mSeqList]
    exact rp_seq_nso (hAssign_noStoreOut _ _) (rp_seq_nso (hAssign_noStoreOut _ _)
      (rp_seq_nso (hAssign_noStoreOut _ _) (hForRange_noStoreOut _ _ _ _ hInNso)))
  refine rp_mono (rp_for_v hw hwm 78 79 227 numG (by decide) (by decide) (by decide)
    (by decide) (by decide) hNG _ hOutNso (4 + nI * 6) OInv ?_ ?_ ?_)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp only [nI]; omega)) 1)
    (fun _ _ h => h)
  · intro g w1 w2 heq ⟨hA, hF⟩
    refine ⟨fun g' hg' i hi => ?_, fun x hx hsc hrg => ?_⟩
    · rw [← heq _ (by omega) (by omega) (by omega)]; exact hA g' hg' i hi
    · rw [← heq x hx (by omega) (by omega)]; exact hF x hx hsc hrg
  · exact ⟨fun _ hg => absurd hg (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro g wg hg hwg hgi hgb ⟨hAg, hFg⟩
    have hgn : (g + 1) * nI ≤ numG * nI := Nat.mul_le_mul_right nI hg
    have hgn' : g * nI + nI ≤ numG * nI := by rwa [Nat.add_mul, Nat.one_mul] at hgn
    dsimp only [mSeqList]
    refine rp_seq hw hwg (k1 := 1) (k2 := 3 + nI * 6) (by omega)
      (rp_a_mul_c hw hwg 82 78 nI (by decide) hgi hDDh (by omega)) fun w1 hw1 ⟨v1, f1⟩ => ?_
    refine rp_seq hw hw1 (k1 := 1) (k2 := 2 + nI * 6) (by omega)
      (rp_a_add_v hw hw1 83 226 82 (by decide) (by decide)
        (show w1 226 = numV by
          rw [f1 _ (by decide) (by decide), hFg _ (by decide) (by omega) (Or.inl (by omega)), hNV])
        v1 (by omega)) fun w2 hw2 ⟨v2, f2⟩ => ?_
    refine rp_seq hw hw2 (k1 := 1) (k2 := 1 + nI * 6) (by omega)
      (rp_a_add_v hw hw2 84 230 82 (by decide) (by decide)
        (show w2 230 = aArrP by
          rw [f2 _ (by decide) (by decide), f1 _ (by decide) (by decide),
            hFg _ (by decide) (by omega) (Or.inl (by omega)), hAP])
        ((f2 82 (by decide) (by decide)).trans v1) (by omega)) fun w3 hw3 ⟨v3, f3⟩ => ?_
    let IInv : ℕ → (ℕ → ℕ) → Prop := fun i w' =>
      (∀ i' < i, w' (aArrP + g * nI + i') =
        wm (aTblP + 3 * (numV + g * nI + wm (iToCP + i')) + 2)) ∧
      (∀ x, 32 ≤ x → ¬ (x = 80 ∨ x = 81 ∨ (94 ≤ x ∧ x ≤ 97)) →
        (x < aArrP + g * nI ∨ aArrP + g * nI + i ≤ x) → w' x = w3 x)
    refine rp_mono (rp_for_c hw hw3 80 81 nI (by decide) (by decide) (by decide) hDDw _ hInNso 5
      IInv ?_ ?_ ?_) le_rfl ?_
    · intro i u1 u2 heq ⟨hA, hF⟩
      exact ⟨fun i' hi' => (heq _ (by omega) (by omega) (by omega)).symm.trans (hA i' hi'),
        fun x hx hsc hrg => (heq x hx (by omega) (by omega)).symm.trans (hF x hx hsc hrg)⟩
    · exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
    · intro i wi hi hwi hij hib ⟨hAi, hFi⟩
      have hci_lt : wm (iToCP + i) < nI := hITlt i hi
      have hfr_w3 : ∀ x, 32 ≤ x → ¬ (78 ≤ x ∧ x ≤ 99) → x < aArrP → wi x = wm x :=
        fun x hx hsc hlt => by
          rw [hFi x hx (by omega) (Or.inl (by omega)), f3 x hx (by omega), f2 x hx (by omega),
            f1 x hx (by omega), hFg x hx hsc (Or.inl hlt)]
      have h212 : wi 212 = iToCP := (hfr_w3 212 (by decide) (by omega) (by omega)).trans hIT
      have h229 : wi 229 = aTblP := (hfr_w3 229 (by decide) (by omega) (by omega)).trans hAT
      have h83 : wi 83 = numV + g * nI := by
        rw [hFi 83 (by decide) (by omega) (Or.inl (by omega)), f3 83 (by decide) (by decide), v2]
      have h84 : wi 84 = aArrP + g * nI := by
        rw [hFi 84 (by decide) (by omega) (Or.inl (by omega)), v3]
      have hci_eq : wi (iToCP + i) = wm (iToCP + i) :=
        hfr_w3 _ (by omega) (by omega) (by omega)
      set ci := wm (iToCP + i)
      set arc := numV + g * nI + ci
      have hwd_eq : wi (aTblP + arc * 3 + 2) = wm (aTblP + 3 * arc + 2) := by
        rw [Nat.mul_comm arc 3]; exact hfr_w3 _ (by omega) (by omega) (by omega)
      refine rp_seq hw hwi (k1 := 1) (k2 := 4) le_rfl
        (rp_a_load_add_v hw hwi 94 212 80 (by decide) (by decide) h212 hij (by omega) (by omega)
          hci_eq) fun u1 hu1 ⟨t1, g1⟩ => ?_
      refine rp_seq hw hu1 (k1 := 1) (k2 := 3) le_rfl
        (rp_a_add_v hw hu1 95 83 94 (by decide) (by decide)
          ((g1 83 (by decide) (by decide)).trans h83) t1 (by omega)) fun u2 hu2 ⟨t2, g2⟩ => ?_
      refine rp_seq hw hu2 (k1 := 1) (k2 := 2) le_rfl
        (rp_a_add_mul_c hw hu2 96 229 95 3 (by decide) (by decide)
          (show u2 229 = aTblP by simp [g2, g1, h229]) t2 h3h
          (by omega)) fun u3 hu3 ⟨t3, g3⟩ => ?_
      refine rp_seq hw hu3 (k1 := 1) (k2 := 1) le_rfl
        (rp_a_load_add_c hw hu3 97 96 2 (by decide) t3 (by omega) (by omega)
          (show u3 (aTblP + arc * 3 + 2) = wm (aTblP + 3 * arc + 2) by
            rw [g3 _ (by omega) (by omega), g2 _ (by omega) (by omega),
              g1 _ (by omega) (by omega)]; exact hwd_eq)) fun u4 hu4 ⟨t4, g4⟩ => ?_
      refine rp_mono (rp_s_add_v_v hw hu4 84 80 97 (by decide) (by decide) (by decide)
        (show u4 84 = aArrP + g * nI by simp [g4, g3, g2, g1, h84])
        (show u4 80 = i by simp [g4, g3, g2, g1, hij]) t4 (by omega)) le_rfl ?_
      intro u5 _ ⟨t5, g5⟩
      refine ⟨by rw [g5 _ (by decide) (by omega)]; simp [g4, g3, g2, g1, hij],
        by rw [g5 _ (by decide) (by omega)]; simp [g4, g3, g2, g1, hib],
        fun i' hi' => ?_, fun x hx hsc hrg => ?_⟩
      · by_cases heq : i' = i
        · subst heq; exact t5
        · rw [g5 _ (by omega) (by omega), g4 _ (by omega) (by omega), g3 _ (by omega) (by omega),
            g2 _ (by omega) (by omega), g1 _ (by omega) (by omega)]
          exact hAi i' (by omega)
      · rw [g5 x hx (by omega), g4 x hx (by omega), g3 x hx (by omega), g2 x hx (by omega),
          g1 x hx (by omega)]
        exact hFi x hx hsc (by omega)
    · intro w4 _ ⟨hA4, hF4⟩
      refine ⟨by rw [hF4 78 (by decide) (by omega) (Or.inl (by omega)),
          f3 _ (by decide) (by decide), f2 _ (by decide) (by decide),
          f1 _ (by decide) (by decide), hgi],
        by rw [hF4 79 (by decide) (by omega) (Or.inl (by omega)),
          f3 _ (by decide) (by decide), f2 _ (by decide) (by decide),
          f1 _ (by decide) (by decide), hgb],
        fun g' hg' i hi => ?_, fun x hx hsc hrg => ?_⟩
      · by_cases heq : g' = g
        · subst heq; exact hA4 i hi
        · have hlt' : g' * nI + i < g * nI := by
            have := Nat.mul_le_mul_right nI (show g' + 1 ≤ g by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          rw [hF4 _ (by omega) (by omega) (Or.inl (by omega)), f3 _ (by omega) (by omega),
            f2 _ (by omega) (by omega), f1 _ (by omega) (by omega)]
          exact hAg g' (by omega) i hi
      · rw [Nat.add_mul, Nat.one_mul] at hrg
        rw [hF4 x hx (by omega) (by omega), f3 x hx (by omega), f2 x hx (by omega),
          f1 x hx (by omega)]
        exact hFg x hx hsc (by omega)

lemma rp_buildNdArcs_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) {numV aTblP ndP : ℕ}
    (hNV : wm 226 = numV) (hAT : wm 229 = aTblP) (hND : wm 231 = ndP)
    (hAT300 : 300 ≤ aTblP) (hATle : aTblP + 3 * numV ≤ ndP)
    (hNDw : ndP + 3 * numV < 2 ^ w) :
    rpRun w R A u Dc restPlanBuildNdArcs (1 + numV * 8) wm
      (fun wm' =>
        (∀ k < numV,
          wm' (ndP + 3 * k) = wm (aTblP + 3 * k) ∧
          wm' (ndP + 3 * k + 1) = wm (aTblP + 3 * k + 1) ∧
          wm' (ndP + 3 * k + 2) = k) ∧
        (∀ x, 32 ≤ x → ¬ (78 ≤ x ∧ x ≤ 99) →
          (x < ndP ∨ ndP + 3 * numV ≤ x) → wm' x = wm x)) := by
  have h512 := rp_512 hw
  have h3h : 3 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  have hBNso : (mSeqList
      [ hAssign 94 (eAdd (eV 229) (eMul (eV 78) (eC 3))),
        hAssign 95 (eLoad (eV 94)),
        hAssign 96 (eLoad (eAdd (eV 94) (eC 1))),
        hAssign 97 (eAdd (eV 231) (eMul (eV 78) (eC 3))),
        restPlanStoreRow 97 0 [.inl 95, .inl 96, .inl 78] ]).NoStoreOut = true := by
    dsimp only [mSeqList]
    repeat' first
      | with_reducible apply rp_seq_nso
      | exact hAssign_noStoreOut _ _
      | exact rp_storeRow_nso _ _ _
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k w' =>
    (∀ k' < k, w' (ndP + 3 * k') = wm (aTblP + 3 * k') ∧
      w' (ndP + 3 * k' + 1) = wm (aTblP + 3 * k' + 1) ∧
      w' (ndP + 3 * k' + 2) = k') ∧
    (∀ x, 32 ≤ x → ¬ (78 ≤ x ∧ x ≤ 99) → (x < ndP ∨ ndP + 3 * k ≤ x) → w' x = wm x)
  refine rp_for_v hw hwm 78 79 226 numV (by decide) (by decide) (by decide) (by decide)
    (by decide) hNV _ hBNso 7 Inv ?_ ?_ ?_
  · intro k w1 w2 heq ⟨hA, hF⟩
    refine ⟨fun k' hk' => ?_, fun x hx hsc hrg =>
      (heq x hx (by omega) (by omega)).symm.trans (hF x hx hsc hrg)⟩
    rw [← heq _ (by omega) (by omega) (by omega), ← heq _ (by omega) (by omega) (by omega),
      ← heq _ (by omega) (by omega) (by omega)]
    exact hA k' hk'
  · exact ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro k wk hk hwk hki hkb ⟨hAk, hFk⟩
    have h229 : wk 229 = aTblP := (hFk 229 (by decide) (by omega) (Or.inl (by omega))).trans hAT
    have h231 : wk 231 = ndP := (hFk 231 (by decide) (by omega) (Or.inl (by omega))).trans hND
    dsimp only [mSeqList]
    refine rp_seq hw hwk (k1 := 1) (k2 := 6) le_rfl
      (rp_a_add_mul_c hw hwk 94 229 78 3 (by decide) (by decide) h229 hki h3h (by omega))
      fun w1 hw1 ⟨v1, f1⟩ => ?_
    rw [Nat.mul_comm k 3] at v1
    refine rp_seq hw hw1 (k1 := 1) (k2 := 5) le_rfl
      (rp_a_load_v hw hw1 95 94 (by decide) v1 (by omega)
        ((f1 _ (by omega) (by omega)).trans (hFk _ (by omega) (by omega) (Or.inl (by omega)))))
      fun w2 hw2 ⟨v2, f2⟩ => ?_
    refine rp_seq hw hw2 (k1 := 1) (k2 := 4) le_rfl
      (rp_a_load_add_c hw hw2 96 94 1 (by decide) ((f2 94 (by decide) (by decide)).trans v1)
        (by omega) (by omega)
        ((f2 _ (by omega) (by omega)).trans ((f1 _ (by omega) (by omega)).trans
          (hFk _ (by omega) (by omega) (Or.inl (by omega))))))
      fun w3 hw3 ⟨v3, f3⟩ => ?_
    refine rp_seq hw hw3 (k1 := 1) (k2 := 3) le_rfl
      (rp_a_add_mul_c hw hw3 97 231 78 3 (by decide) (by decide)
        (show w3 231 = ndP by simp [f3, f2, f1, h231])
        (show w3 78 = k by simp [f3, f2, f1, hki]) h3h (by omega))
      fun w4 hw4 ⟨v4, f4⟩ => ?_
    rw [Nat.mul_comm k 3] at v4
    refine rp_mono (rp_storeRow_run hw 97 (by decide) [.inl 95, .inl 96, .inl 78] 0
      (ndP + 3 * k) w4 hw4 v4 (by omega) (by simp; omega) (by decide)
      (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> trivial)) le_rfl ?_
    intro w5 _ ⟨hv5, f5⟩
    have h0 := hv5 0 (by decide); have h1 := hv5 1 (by decide); have h2 := hv5 2 (by decide)
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ, rpAtomVal] at h0 h1 h2
    refine ⟨by rw [f5 78 (by decide) (Or.inl (by omega))]; simp [f4, f3, f2, f1, hki],
      by rw [f5 79 (by decide) (Or.inl (by omega))]; simp [f4, f3, f2, f1, hkb],
      fun k' hk' => ?_, fun x hx hsc hrg => ?_⟩
    · by_cases heq : k' = k
      · subst heq
        exact ⟨by simpa [f4, f3, v2] using h0, by simpa [f4, v3] using h1,
          by simpa [f4, f3, f2, f1, hki] using h2⟩
      · have hfr : ∀ d < 3, w5 (ndP + 3 * k' + d) = wk (ndP + 3 * k' + d) := fun d hd => by
          rw [f5 _ (by omega) (Or.inl (by omega)), f4 _ (by omega) (by omega),
            f3 _ (by omega) (by omega), f2 _ (by omega) (by omega), f1 _ (by omega) (by omega)]
        exact ⟨(hfr 0 (by decide)).trans (hAk k' (by omega)).1,
          (hfr 1 (by decide)).trans (hAk k' (by omega)).2.1,
          (hfr 2 (by decide)).trans (hAk k' (by omega)).2.2⟩
    · rw [f5 x hx (by simp; omega), f4 x hx (by omega), f3 x hx (by omega),
        f2 x hx (by omega), f1 x hx (by omega)]
      exact hFk x hx hsc (by omega)

lemma rp_buildSupArcs_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) {D nX P2 eSrcP eDstP supP : ℕ}
    (hES : wm 213 = eSrcP) (hED : wm 214 = eDstP) (hP2 : wm 224 = P2)
    (hNG : wm 227 = nX * P2 * 2) (hSP : wm 232 = supP)
    (hP2pos : 0 < P2) (hDh : D < 2 ^ (w - 1)) (h4Dh : 4 * D < 2 ^ (w - 1))
    (hES300 : 300 ≤ eSrcP) (hESle : eSrcP + 4 * D ≤ supP)
    (hED300 : 300 ≤ eDstP) (hEDle : eDstP + 4 * D ≤ supP)
    (hSPw : supP + 2 * (nX * P2 * 2 * (4 * D)) < 2 ^ w)
    (hNVw : nX * D * P2 < 2 ^ w) (hNGh : nX * P2 * 2 < 2 ^ (w - 1))
    (hESlt : ∀ e < 4 * D, wm (eSrcP + e) < D)
    (hEDlt : ∀ e < 4 * D, wm (eDstP + e) < D) :
    rpRun w R A u Dc (restPlanBuildSupArcs D) (1 + nX * P2 * 2 * (7 + 4 * D * 11)) wm
      (fun wm' =>
        (∀ g < nX * P2 * 2, ∀ e < 4 * D,
          let grp := g / 2; let ix := grp / P2; let ig := grp % P2
          let r := supP + 2 * (g * (4 * D) + e)
          wm' r = (ix * D + wm (eSrcP + e)) * P2 + ig ∧
          wm' (r + 1) = (ix * D + wm (eDstP + e)) * P2 + ig) ∧
        (∀ x, 32 ≤ x → ¬ (78 ≤ x ∧ x ≤ 99) →
          (x < supP ∨ supP + 2 * (nX * P2 * 2 * (4 * D)) ≤ x) → wm' x = wm x)) := by
  have h512 := rp_512 hw
  have h2h : 2 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  have h4Dw : 4 * D < 2 ^ w := by have := rp_half_eq hw; omega
  let numG := nX * P2 * 2
  let nE := 4 * D
  have hSPw' : supP + 2 * (numG * nE) < 2 ^ w := hSPw
  let inBody := mSeqList
    [ hAssign 94 (eLoad (eAdd (eV 213) (eV 80))),
      hAssign 95 (eAdd (eV 84) (eV 94)),
      hAssign 96 (eAdd (eV 83) (eMul (eV 95) (eV 224))),
      hAssign 94 (eLoad (eAdd (eV 214) (eV 80))),
      hAssign 95 (eAdd (eV 84) (eV 94)),
      hAssign 97 (eAdd (eV 83) (eMul (eV 95) (eV 224))),
      hAssign 98 (eAdd (eV 85) (eV 80)),
      hAssign 99 (eAdd (eV 232) (eMul (eV 98) (eC 2))),
      restPlanStoreRow 99 0 [.inl 96, .inl 97] ]
  have hInNso : inBody.NoStoreOut = true := by
    dsimp only [inBody, mSeqList]
    repeat' first
      | with_reducible apply rp_seq_nso
      | exact hAssign_noStoreOut _ _
      | exact rp_storeRow_nso _ _ _
  have hOutNso : (mSeqList
      [ hAssign 94 (eDiv (eV 78) (eC 2)),
        hAssign 82 (eDiv (eV 94) (eV 224)),
        hAssign 83 (eMod (eV 94) (eV 224)),
        hAssign 84 (eMul (eV 82) (eC D)),
        hAssign 85 (eMul (eV 78) (eC nE)),
        hForRange 80 81 (eC 0) (eC nE) inBody ]).NoStoreOut = true := by
    dsimp only [mSeqList]
    exact rp_seq_nso (hAssign_noStoreOut _ _) (rp_seq_nso (hAssign_noStoreOut _ _)
      (rp_seq_nso (hAssign_noStoreOut _ _) (rp_seq_nso (hAssign_noStoreOut _ _)
        (rp_seq_nso (hAssign_noStoreOut _ _) (hForRange_noStoreOut _ _ _ _ hInNso)))))
  let OInv : ℕ → (ℕ → ℕ) → Prop := fun g w' =>
    (∀ g' < g, ∀ e < nE,
      let grp := g' / 2; let ix := grp / P2; let ig := grp % P2
      let r := supP + 2 * (g' * nE + e)
      w' r = (ix * D + wm (eSrcP + e)) * P2 + ig ∧
      w' (r + 1) = (ix * D + wm (eDstP + e)) * P2 + ig) ∧
    (∀ x, 32 ≤ x → ¬ (78 ≤ x ∧ x ≤ 99) →
      (x < supP ∨ supP + 2 * (g * nE) ≤ x) → w' x = wm x)
  refine rp_mono (rp_for_v hw hwm 78 79 227 numG (by decide) (by decide) (by decide)
    (by decide) (by decide) hNG _ hOutNso (6 + nE * 11) OInv ?_ ?_ ?_)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp only [nE]; omega)) 1)
    (fun _ _ h => h)
  · intro g w1 w2 heq ⟨hA, hF⟩
    refine ⟨fun g' hg' e he => ?_, fun x hx hsc hrg =>
      (heq x hx (by omega) (by omega)).symm.trans (hF x hx hsc hrg)⟩
    dsimp only
    rw [← heq _ (by omega) (by omega) (by omega), ← heq _ (by omega) (by omega) (by omega)]
    exact hA g' hg' e he
  · exact ⟨fun _ hg => absurd hg (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro g wg hg hwg hgi hgb ⟨hAg, hFg⟩
    have hnXpos : 0 < nX := Nat.pos_of_ne_zero fun h0 => by
      simp [numG, h0] at hg
    have hP2h : P2 < 2 ^ (w - 1) := by
      have : P2 ≤ nX * P2 := Nat.le_mul_of_pos_left P2 hnXpos
      omega
    have hP22 : 2 * P2 ≤ 2 ^ w := by have := rp_half_eq hw; omega
    have hgn : g * nE + nE ≤ numG * nE := by
      have := Nat.mul_le_mul_right nE hg; rwa [Nat.succ_mul] at this
    set grp := g / 2
    set ix := grp / P2
    set ig := grp % P2
    have hgrp_lt : grp < nX * P2 := by dsimp only [grp, numG] at hg ⊢; omega
    have hix_lt : ix < nX := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hig_lt : ig < P2 := Nat.mod_lt _ hP2pos
    have hixD_le : ix * D + D ≤ nX * D := by
      have := Nat.mul_le_mul_right D hix_lt; rwa [Nat.succ_mul] at this
    have hpos_lt : ∀ v < D, ig + (ix * D + v) * P2 < 2 ^ w := fun v hv => by
      have h1 : (ix * D + v + 1) * P2 ≤ nX * D * P2 := Nat.mul_le_mul_right P2 (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hixD_w : ix * D < 2 ^ w := by
      have : nX * D ≤ nX * D * P2 := Nat.le_mul_of_pos_right _ hP2pos; omega
    have h224 : wg 224 = P2 := (hFg 224 (by decide) (by omega) (Or.inl (by omega))).trans hP2
    dsimp only [mSeqList]
    refine rp_seq hw hwg (k1 := 1) (k2 := 5 + nE * 11) (by omega)
      (rp_a_div_c hw hwg 94 78 2 (by decide) hgi (by omega) (by decide) (by omega))
      fun w1 hw1 ⟨v1, f1⟩ => ?_
    refine rp_seq hw hw1 (k1 := 1) (k2 := 4 + nE * 11) (by omega)
      (rp_a_div_v hw hw1 82 94 224 (by decide) (by decide) v1
        ((f1 224 (by decide) (by decide)).trans h224) (by omega) hP2pos hP22)
      fun w2 hw2 ⟨v2, f2⟩ => ?_
    refine rp_seq hw hw2 (k1 := 1) (k2 := 3 + nE * 11) (by omega)
      (rp_a_mod_v hw hw2 83 94 224 (by decide) (by decide)
        ((f2 94 (by decide) (by decide)).trans v1)
        (show w2 224 = P2 by simp [f2, f1, h224]) (by omega) hP2pos hP22)
      fun w3 hw3 ⟨v3, f3⟩ => ?_
    refine rp_seq hw hw3 (k1 := 1) (k2 := 2 + nE * 11) (by omega)
      (rp_a_mul_c hw hw3 84 82 D (by decide)
        ((f3 82 (by decide) (by decide)).trans v2) hDh hixD_w)
      fun w4 hw4 ⟨v4, f4⟩ => ?_
    refine rp_seq hw hw4 (k1 := 1) (k2 := 1 + nE * 11) (by omega)
      (rp_a_mul_c hw hw4 85 78 nE (by decide)
        (show w4 78 = g by simp [f4, f3, f2, f1, hgi]) h4Dh (by omega))
      fun w5 hw5 ⟨v5, f5⟩ => ?_
    let IInv : ℕ → (ℕ → ℕ) → Prop := fun e w' =>
      (∀ e' < e,
        let r := supP + 2 * (g * nE + e')
        w' r = (ix * D + wm (eSrcP + e')) * P2 + ig ∧
        w' (r + 1) = (ix * D + wm (eDstP + e')) * P2 + ig) ∧
      (∀ x, 32 ≤ x → ¬ (x = 80 ∨ x = 81 ∨ (94 ≤ x ∧ x ≤ 99)) →
        (x < supP + 2 * (g * nE) ∨ supP + 2 * (g * nE + e) ≤ x) → w' x = w5 x)
    refine rp_mono (rp_for_c hw hw5 80 81 nE (by decide) (by decide) (by decide) h4Dw _ hInNso 10
      IInv ?_ ?_ ?_) le_rfl ?_
    · intro e u1 u2 heq ⟨hA, hF⟩
      refine ⟨fun e' he' => ?_, fun x hx hsc hrg =>
        (heq x hx (by omega) (by omega)).symm.trans (hF x hx hsc hrg)⟩
      dsimp only
      rw [← heq _ (by omega) (by omega) (by omega), ← heq _ (by omega) (by omega) (by omega)]
      exact hA e' he'
    · exact ⟨fun _ he => absurd he (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
    · intro e we he hwe hej heb ⟨hAe, hFe⟩
      have hfr_wm : ∀ x, 32 ≤ x → ¬ (78 ≤ x ∧ x ≤ 99) → x < supP → we x = wm x :=
        fun x hx hsc hlt => by
          rw [hFe x hx (by omega) (Or.inl (by omega)), f5 x hx (by omega), f4 x hx (by omega),
            f3 x hx (by omega), f2 x hx (by omega), f1 x hx (by omega), hFg x hx hsc (Or.inl hlt)]
      have h213 : we 213 = eSrcP := (hfr_wm 213 (by decide) (by omega) (by omega)).trans hES
      have h214 : we 214 = eDstP := (hfr_wm 214 (by decide) (by omega) (by omega)).trans hED
      have h224e : we 224 = P2 := (hfr_wm 224 (by decide) (by omega) (by omega)).trans hP2
      have h232 : we 232 = supP := (hfr_wm 232 (by decide) (by omega) (by omega)).trans hSP
      have h83 : we 83 = ig := by
        rw [hFe 83 (by decide) (by omega) (Or.inl (by omega))]; simp [f5, f4, v3, ig, grp]
      have h84 : we 84 = ix * D := by
        rw [hFe 84 (by decide) (by omega) (Or.inl (by omega))]; simp [f5, v4, ix, grp]
      have h85 : we 85 = g * nE := by
        rw [hFe 85 (by decide) (by omega) (Or.inl (by omega)), v5]
      set us := wm (eSrcP + e); set vd := wm (eDstP + e)
      have hus : us < D := hESlt e he; have hvd : vd < D := hEDlt e he
      have hus_w : ix * D + us < 2 ^ w := by
        have := Nat.le_mul_of_pos_right (ix * D + us) hP2pos
        have := hpos_lt us hus; omega
      have hvd_w : ix * D + vd < 2 ^ w := by
        have := Nat.le_mul_of_pos_right (ix * D + vd) hP2pos
        have := hpos_lt vd hvd; omega
      refine rp_seq hw hwe (k1 := 1) (k2 := 9) le_rfl
        (rp_a_load_add_v hw hwe 94 213 80 (by decide) (by decide) h213 hej (by omega) (by omega)
          (hfr_wm _ (by omega) (by omega) (by omega))) fun u1 hu1 ⟨t1, g1⟩ => ?_
      refine rp_seq hw hu1 (k1 := 1) (k2 := 8) le_rfl
        (rp_a_add_v hw hu1 95 84 94 (by decide) (by decide)
          ((g1 84 (by decide) (by decide)).trans h84) t1 hus_w)
        fun u2 hu2 ⟨t2, g2⟩ => ?_
      refine rp_seq hw hu2 (k1 := 1) (k2 := 7) le_rfl
        (rp_a_add_mul_v hw hu2 96 83 95 224 (by decide) (by decide) (by decide)
          (show u2 83 = ig by simp [g2, g1, h83]) t2
          (show u2 224 = P2 by simp [g2, g1, h224e]) hP2h (hpos_lt us hus))
        fun u3 hu3 ⟨t3, g3⟩ => ?_
      refine rp_seq hw hu3 (k1 := 1) (k2 := 6) le_rfl
        (rp_a_load_add_v hw hu3 94 214 80 (by decide) (by decide)
          (show u3 214 = eDstP by simp [g3, g2, g1, h214])
          (show u3 80 = e by simp [g3, g2, g1, hej]) (by omega) (by omega)
          (show u3 (eDstP + e) = vd by
            rw [g3 _ (by omega) (by omega), g2 _ (by omega) (by omega),
              g1 _ (by omega) (by omega)]; exact hfr_wm _ (by omega) (by omega) (by omega)))
        fun u4 hu4 ⟨t4, g4⟩ => ?_
      refine rp_seq hw hu4 (k1 := 1) (k2 := 5) le_rfl
        (rp_a_add_v hw hu4 95 84 94 (by decide) (by decide)
          (show u4 84 = ix * D by simp [g4, g3, g2, g1, h84]) t4 hvd_w)
        fun u5 hu5 ⟨t5, g5⟩ => ?_
      refine rp_seq hw hu5 (k1 := 1) (k2 := 4) le_rfl
        (rp_a_add_mul_v hw hu5 97 83 95 224 (by decide) (by decide) (by decide)
          (show u5 83 = ig by simp [g5, g4, g3, g2, g1, h83]) t5
          (show u5 224 = P2 by simp [g5, g4, g3, g2, g1, h224e])
          hP2h (hpos_lt vd hvd)) fun u6 hu6 ⟨t6, g6⟩ => ?_
      refine rp_seq hw hu6 (k1 := 1) (k2 := 3) le_rfl
        (rp_a_add_v hw hu6 98 85 80 (by decide) (by decide)
          (show u6 85 = g * nE by simp [g6, g5, g4, g3, g2, g1, h85])
          (show u6 80 = e by simp [g6, g5, g4, g3, g2, g1, hej])
          (by omega)) fun u7 hu7 ⟨t7, g7⟩ => ?_
      refine rp_seq hw hu7 (k1 := 1) (k2 := 2) le_rfl
        (rp_a_add_mul_c hw hu7 99 232 98 2 (by decide) (by decide)
          (show u7 232 = supP by simp [g7, g6, g5, g4, g3, g2, g1, h232]) t7 h2h (by omega))
        fun u8 hu8 ⟨t8, g8⟩ => ?_
      rw [Nat.mul_comm (g * nE + e) 2] at t8
      refine rp_mono (rp_storeRow_run hw 99 (by decide) [.inl 96, .inl 97] 0
        (supP + 2 * (g * nE + e)) u8 hu8 t8 (by omega) (by simp; omega) (by decide)
        (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> trivial)) le_rfl ?_
      intro u9 _ ⟨hv9, g9⟩
      have h0 := hv9 0 (by decide); have h1 := hv9 1 (by decide)
      simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ, rpAtomVal] at h0 h1
      refine ⟨by rw [g9 80 (by decide) (Or.inl (by omega))]
                 simp [g8, g7, g6, g5, g4, g3, g2, g1, hej],
        by rw [g9 81 (by decide) (Or.inl (by omega))]
           simp [g8, g7, g6, g5, g4, g3, g2, g1, heb],
        fun e' he' => ?_, fun x hx hsc hrg => ?_⟩
      · by_cases heq : e' = e
        · subst heq
          refine ⟨?_, ?_⟩
          · rw [h0]; simp only [g8, g7, g6, g5, g4, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
              Nat.reduceLeDiff, t3]; exact Nat.add_comm _ _
          · rw [h1]; simp only [g8, g7, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
              Nat.reduceLeDiff, t6]; exact Nat.add_comm _ _
        · have hfr : ∀ d < 2, u9 (supP + 2 * (g * nE + e') + d) =
              we (supP + 2 * (g * nE + e') + d) := fun d hd => by
            rw [g9 _ (by omega) (Or.inl (by omega)), g8 _ (by omega) (by omega),
              g7 _ (by omega) (by omega), g6 _ (by omega) (by omega), g5 _ (by omega) (by omega),
              g4 _ (by omega) (by omega), g3 _ (by omega) (by omega), g2 _ (by omega) (by omega),
              g1 _ (by omega) (by omega)]
          exact ⟨(hfr 0 (by decide)).trans (hAe e' (by omega)).1,
            (hfr 1 (by decide)).trans (hAe e' (by omega)).2⟩
      · rw [g9 x hx (by simp; omega), g8 x hx (by omega), g7 x hx (by omega), g6 x hx (by omega),
          g5 x hx (by omega), g4 x hx (by omega), g3 x hx (by omega), g2 x hx (by omega),
          g1 x hx (by omega)]
        exact hFe x hx hsc (by omega)
    · intro w6 _ ⟨hA6, hF6⟩
      refine ⟨by rw [hF6 78 (by decide) (by omega) (Or.inl (by omega))]
                 simp [f5, f4, f3, f2, f1, hgi],
        by rw [hF6 79 (by decide) (by omega) (Or.inl (by omega))]
           simp [f5, f4, f3, f2, f1, hgb],
        fun g' hg' e he => ?_, fun x hx hsc hrg => ?_⟩
      · by_cases heq : g' = g
        · subst heq; exact hA6 e he
        · have hlt' : g' * nE + e < g * nE := by
            have := Nat.mul_le_mul_right nE (show g' + 1 ≤ g by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hfr : ∀ d < 2, w6 (supP + 2 * (g' * nE + e) + d) =
              wg (supP + 2 * (g' * nE + e) + d) := fun d hd => by
            rw [hF6 _ (by omega) (by omega) (Or.inl (by omega)), f5 _ (by omega) (by omega),
              f4 _ (by omega) (by omega), f3 _ (by omega) (by omega), f2 _ (by omega) (by omega),
              f1 _ (by omega) (by omega)]
          exact ⟨(hfr 0 (by decide)).trans (hAg g' (by omega) e he).1,
            (hfr 1 (by decide)).trans (hAg g' (by omega) e he).2⟩
      · rw [Nat.add_mul, Nat.one_mul] at hrg
        rw [hF6 x hx (by omega) (by omega), f5 x hx (by omega), f4 x hx (by omega),
          f3 x hx (by omega), f2 x hx (by omega), f1 x hx (by omega)]
        exact hFg x hx hsc (by omega)

end RestPlanAux

end RestPlanCore

/-! ### Part 2a: Pure `canonRest` / `canonTieSlots` index and prefix-sum lemmas -/

section RestPlanPure

namespace RestPlanAux

lemma rp_segSliceMap_getElem {α : Type*} (w dst : α → ℕ) :
    ∀ (ls : List α) (base k : ℕ) (hk : k < ls.length),
      (segSliceMap base w dst ls)[k]'(by rw [segSliceMap_length]; exact hk) =
        ⟨base + ((ls.take k).map w).sum, dst (ls[k]'hk), w (ls[k]'hk)⟩
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | x :: xs, base, 0, _ => by simp [segSliceMap]
  | x :: xs, base, k + 1, hk => by
    have ih := rp_segSliceMap_getElem w dst xs (base + w x) k (Nat.lt_of_succ_lt_succ hk)
    simpa [segSliceMap, Nat.add_assoc] using ih

lemma rp_take_sum_succ {α : Type*} (w : α → ℕ) (ls : List α)
    {k : ℕ} (hk : k < ls.length) :
    ((ls.take (k + 1)).map w).sum = ((ls.take k).map w).sum + w (ls[k]'hk) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]

lemma rp_take_sum_le {α : Type*} (w : α → ℕ) (ls : List α) (k : ℕ) :
    ((ls.take k).map w).sum ≤ (ls.map w).sum := by
  have h : (ls.map w).sum = ((ls.take k).map w).sum + ((ls.drop k).map w).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  omega

lemma rp_finPrefixTake_le {m : ℕ} (f : Fin m → ℕ) (k : ℕ) :
    finPrefixTake f k ≤ ∑ j : Fin m, f j :=
  Finset.sum_le_sum fun j _ => by split_ifs <;> omega

lemma rp_finPrefixTake_eq_take_sum {m : ℕ} (f : Fin m → ℕ) :
    ∀ k ≤ m, finPrefixTake f k = (((List.finRange m).take k).map f).sum
  | 0, _ => by simp [finPrefixTake_zero]
  | k + 1, hk => by
    have hlt : k < m := hk
    rw [finPrefixTake_succ f hlt, rp_finPrefixTake_eq_take_sum f k (by omega),
      rp_take_sum_succ f (List.finRange m) (by simpa using hlt)]
    simp

lemma rp_take_sum_eq_finPrefixTake {α : Type*} (w : α → ℕ) (ls : List α)
    {m : ℕ} (hm : ls.length = m) (f : Fin m → ℕ)
    (hf : ∀ (k : ℕ) (hk : k < m), w (ls[k]'(hm ▸ hk)) = f ⟨k, hk⟩) :
    ∀ k ≤ m, ((ls.take k).map w).sum = finPrefixTake f k
  | 0, _ => by simp [finPrefixTake_zero]
  | k + 1, hk => by
    have hlt : k < m := hk
    rw [rp_take_sum_succ w ls (hm ▸ hlt), rp_take_sum_eq_finPrefixTake w ls hm f hf k (by omega),
      finPrefixTake_succ f hlt, hf k hlt]

lemma rp_finPrefixTake_two {m d : ℕ} (hm : m = 2 * d)
    (g : Fin m → ℕ) (f0 f1 : Fin d → ℕ)
    (h0 : ∀ (k : ℕ) (hk : k < d), g ⟨k, by omega⟩ = f0 ⟨k, hk⟩)
    (h1 : ∀ (k : ℕ) (hk : k < d), g ⟨d + k, by omega⟩ = f1 ⟨k, hk⟩) :
    (∀ k ≤ d, finPrefixTake g k = finPrefixTake f0 k) ∧
    (∀ k ≤ d, finPrefixTake g (d + k) = (∑ j : Fin d, f0 j) + finPrefixTake f1 k) ∧
    (∑ j : Fin m, g j) = (∑ j : Fin d, f0 j) + (∑ j : Fin d, f1 j) := by
  have ha : ∀ k ≤ d, finPrefixTake g k = finPrefixTake f0 k := by
    intro k
    induction k with
    | zero => intro _; rw [finPrefixTake_zero, finPrefixTake_zero]
    | succ k ih =>
      intro hk
      rw [finPrefixTake_succ g (by omega), finPrefixTake_succ f0 hk, ih (by omega), h0 k hk]
  have hb : ∀ k ≤ d, finPrefixTake g (d + k) = (∑ j : Fin d, f0 j) + finPrefixTake f1 k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero, finPrefixTake_zero, Nat.add_zero, ha d le_rfl, finPrefixTake_full]
    | succ k ih =>
      intro hk
      rw [show d + (k + 1) = (d + k) + 1 by omega, finPrefixTake_succ g (by omega),
        finPrefixTake_succ f1 hk, ih (by omega), h1 k hk, Nat.add_assoc]
  refine ⟨ha, hb, ?_⟩
  exact (finPrefixTake_full g).symm.trans
    ((congrArg (finPrefixTake g) (show m = d + d by omega)).trans
      ((hb d le_rfl).trans (congrArg _ (finPrefixTake_full f1))))

lemma rp_segTotal_incDemSrc {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D)
    (f : (deg4_matrix_net G hD).I → ℕ) :
    segTotal f (incDemSrc (deg4_matrix_net G hD) v₀) = ∑ h : Fin D, f (v₀, h) :=
  ((rp_incDemSrc_perm G hD v₀).map f).sum_eq.trans
    ((congrArg List.sum (List.map_map (f := fun h : Fin D => (v₀, h)) (g := f))).trans
      (Fin.sum_univ_def fun h : Fin D => f (v₀, h)).symm)

lemma rp_segTotal_incDemDst {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) (v₀ : Fin D)
    (f : (deg4_matrix_net G hD).I → ℕ) :
    segTotal f (incDemDst (deg4_matrix_net G hD) v₀) = ∑ i : Fin D, f (i, v₀) :=
  ((rp_incDemDst_perm G hD v₀).map f).sum_eq.trans
    ((congrArg List.sum (List.map_map (f := fun i : Fin D => (i, v₀)) (g := f))).trans
      (Fin.sum_univ_def fun i : Fin D => f (i, v₀)).symm)

lemma rp_filterMap_finRange_zero {α : Type*} {n : ℕ} (hn : 0 < n)
    (f : Fin n → Option α) (a : α)
    (h0 : f ⟨0, hn⟩ = some a) (hpos : ∀ j : Fin n, 0 < j.val → f j = none) :
    (List.finRange n).filterMap f = [a] := by
  cases n with
  | zero => omega
  | succ m =>
    rw [List.finRange_succ, List.filterMap_cons]
    have h0' : f 0 = some a := h0
    rw [h0']
    dsimp only
    congr 1
    refine List.filterMap_eq_nil_iff.mpr fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    exact hpos j.succ (Nat.succ_pos _)

lemma rp_nPos_coords (R : RestorationData) {nX : ℕ} (eX : Fin nX ≃ R.G.X)
    (wIdx : Fin (nX * R.G.d * 2 ^ R.L')) :
    let p := restNPosEquiv R eX wIdx
    (eX.symm p.1.1).val = (wIdx.val / 2 ^ R.L') / R.G.d ∧
    p.1.2.val = (wIdx.val / 2 ^ R.L') % R.G.d ∧
    (finVecEquiv R.L' p.2).val = wIdx.val % 2 ^ R.L' :=
  ⟨congrArg Fin.val (eX.symm_apply_apply _), rfl,
    congrArg Fin.val ((finVecEquiv R.L').apply_symm_apply _)⟩

lemma rp_tieGrp_coords (R : RestorationData) {nX : ℕ} (eX : Fin nX ≃ R.G.X)
    (γ : Fin (nX * 2 ^ R.L' * 2)) :
    let γ₀ := restTieGrpEquiv' R eX γ
    (eX.symm γ₀.2.1).val = (γ.val / 2) / 2 ^ R.L' ∧
    (finVecEquiv R.L' γ₀.2.2).val = (γ.val / 2) % 2 ^ R.L' :=
  ⟨congrArg Fin.val (eX.symm_apply_apply _),
    congrArg Fin.val ((finVecEquiv R.L').apply_symm_apply _)⟩

lemma rp_tArc_symm_inr (R : RestorationData) {nX : ℕ} (eX : Fin nX ≃ R.G.X)
    (γ : R.TieGrp) (i h : Fin R.G.d) :
    ((restTArcEquiv R eX).symm (.inr (γ, (i, h)))).val =
      nX * R.G.d * 2 ^ R.L' +
        ((restTieGrpEquiv' R eX).symm γ).val * (R.G.d * R.G.d) + (i.val * R.G.d + h.val) := by
  rcases γ with ⟨c, x, g⟩
  rw [canonRest_tieArc_val, canonRest_tieGrp_val]
  omega

lemma rp_tiePl_not_inl (R : RestorationData) (b : R.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (q : R.NPos) :
    ¬ ∃ i, (R.tiePl b Rz').arcOf i = Sum.inl q := by
  rintro ⟨_, hi⟩; cases hi

lemma rp_substNonDemOut_eq (R : RestorationData) (b : R.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (p : R.NPos) :
    substNonDemOutList (canonTieSlots R b) (R.tiePl b Rz') p =
      [⟨⟨Sum.inl p, rp_tiePl_not_inl R b Rz' p⟩, rfl⟩] := by
  unfold substNonDemOutList
  refine rp_filterMap_finRange_zero (by rw [canonTieSlots_outDeg_eq]; omega) _ _ ?_ ?_
  · have hz : ((canonTieSlots R b).outSlots p ⟨0, by dsimp [canonTieSlots]; omega⟩).1 =
        Sum.inl p := congrArg Subtype.val (canonTieSlots_outSlot_zero R b p)
    have hnd : ¬ ∃ i, (R.tiePl b Rz').arcOf i =
        ((canonTieSlots R b).outSlots p ⟨0, by dsimp [canonTieSlots]; omega⟩).1 := by
      rw [hz]; exact rp_tiePl_not_inl R b Rz' p
    dsimp only
    rw [dif_pos hnd]
    exact congrArg some (Subtype.ext (Subtype.ext hz))
  · intro j hj
    have hlt : j.val < 1 + 2 * R.G.d := j.isLt
    dsimp only
    by_cases h1 : j.val < 1 + R.G.d
    · refine dif_neg (not_not.mpr
        ⟨⟨(true, (p.1.1, p.2)), (p.1.2, ⟨j.val - 1, by omega⟩)⟩, ?_⟩)
      have hje : j = ⟨1 + (j.val - 1), by dsimp [canonTieSlots]; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      exact (congrArg Subtype.val
        ((congrArg ((canonTieSlots R b).outSlots p) hje).trans
          (canonTieSlots_outSlot_true R b p ⟨j.val - 1, by omega⟩))).symm
    · refine dif_neg (not_not.mpr
        ⟨⟨(false, (p.1.1, p.2)), (p.1.2, ⟨j.val - (1 + R.G.d), by omega⟩)⟩, ?_⟩)
      have hje : j = ⟨1 + R.G.d + (j.val - (1 + R.G.d)), by dsimp [canonTieSlots]; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      exact (congrArg Subtype.val
        ((congrArg ((canonTieSlots R b).outSlots p) hje).trans
          (canonTieSlots_outSlot_false R b p ⟨j.val - (1 + R.G.d), by omega⟩))).symm

lemma rp_substNonDemIn_eq (R : RestorationData) (b : R.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (p : R.NPos) :
    substNonDemInList (canonTieSlots R b) (R.tiePl b Rz') p =
      [⟨⟨Sum.inl (R.inExt p), rp_tiePl_not_inl R b Rz' (R.inExt p)⟩, R.tDst_inExt p⟩] := by
  unfold substNonDemInList
  refine rp_filterMap_finRange_zero (by rw [canonTieSlots_inDeg_eq]; omega) _ _ ?_ ?_
  · have hz : ((canonTieSlots R b).inSlots p ⟨0, by dsimp [canonTieSlots]; omega⟩).1 =
        Sum.inl (R.inExt p) := congrArg Subtype.val (canonTieSlots_inSlot_zero R b p)
    have hnd : ¬ ∃ i, (R.tiePl b Rz').arcOf i =
        ((canonTieSlots R b).inSlots p ⟨0, by dsimp [canonTieSlots]; omega⟩).1 := by
      rw [hz]; exact rp_tiePl_not_inl R b Rz' (R.inExt p)
    dsimp only
    rw [dif_pos hnd]
    exact congrArg some (Subtype.ext (Subtype.ext hz))
  · intro j hj
    have hlt : j.val < 1 + 2 * R.G.d := j.isLt
    dsimp only
    by_cases h1 : j.val < 1 + R.G.d
    · refine dif_neg (not_not.mpr
        ⟨⟨(true, (p.1.1, p.2)), (⟨j.val - 1, by omega⟩, p.1.2)⟩, ?_⟩)
      have hje : j = ⟨1 + (j.val - 1), by dsimp [canonTieSlots]; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      exact (congrArg Subtype.val
        ((congrArg ((canonTieSlots R b).inSlots p) hje).trans
          (canonTieSlots_inSlot_true R b p ⟨j.val - 1, by omega⟩))).symm
    · refine dif_neg (not_not.mpr
        ⟨⟨(false, (p.1.1, p.2)), (⟨j.val - (1 + R.G.d), by omega⟩, p.1.2)⟩, ?_⟩)
      have hje : j = ⟨1 + R.G.d + (j.val - (1 + R.G.d)), by dsimp [canonTieSlots]; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      exact (congrArg Subtype.val
        ((congrArg ((canonTieSlots R b).inSlots p) hje).trans
          (canonTieSlots_inSlot_false R b p ⟨j.val - (1 + R.G.d), by omega⟩))).symm

lemma rp_supOut_map_val (R : RestorationData) (b : R.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    {nX : ℕ} (eX : Fin nX ≃ R.G.X) (p : R.NPos) :
    let N := deg4_matrix_net R.Dg R.d_pos
    let cA' := substArcEquiv (N := N) (restTieNonDemEquiv R b Rz' eX) (restTieGrpEquiv' R eX)
    let grp := (eX.symm p.1.1).val * 2 ^ R.L' + (finVecEquiv R.L' p.2).val
    let numV := nX * R.G.d * 2 ^ R.L'
    let nE := Fintype.card N.E
    (canonRestSupOut R b Rz' p).map (fun e => (cA'.symm (.inr e.1)).val) =
      (restPlanSupOutEdges R.Dg R.d_pos p.1.2).map
        (fun e => numV + grp * 2 * nE + (eIdx N e).val) ++
      (restPlanSupOutEdges R.Dg R.d_pos p.1.2).map
        (fun e => numV + (grp * 2 + 1) * nE + (eIdx N e).val) := by
  intro N cA' grp numV nE
  unfold canonRestSupOut restPlanSupOutEdges
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.map_flatMap]
  refine congrArg₂ List.append (List.flatMap_congr fun v _ => ?_)
    (List.flatMap_congr fun v _ => ?_)
  · refine (list_map_filterMap_dite_pos (fun r : Fin 4 => r.val < R.Dg.adjCount p.1.2 v)
        _ _ _).trans (Eq.trans (List.filterMap_congr fun r _ => ?_)
        (list_map_filterMap_dite_pos (fun r : Fin 4 => r.val < R.Dg.adjCount p.1.2 v)
          _ _ _).symm)
    by_cases hr : r.val < R.Dg.adjCount p.1.2 v
    · rw [dif_pos hr, dif_pos hr]
      congr 1
      exact (substArcEquiv_symm_inr (N := N) _ _ _ _).trans (by
        rw [canonRest_tieGrp_val]; simp [grp, numV, nE])
    · rw [dif_neg hr, dif_neg hr]
  · refine (list_map_filterMap_dite_pos (fun r : Fin 4 => r.val < R.Dg.adjCount p.1.2 v)
        _ _ _).trans (Eq.trans (List.filterMap_congr fun r _ => ?_)
        (list_map_filterMap_dite_pos (fun r : Fin 4 => r.val < R.Dg.adjCount p.1.2 v)
          _ _ _).symm)
    by_cases hr : r.val < R.Dg.adjCount p.1.2 v
    · rw [dif_pos hr, dif_pos hr]
      congr 1
      exact (substArcEquiv_symm_inr (N := N) _ _ _ _).trans (by
        rw [canonRest_tieGrp_val]; simp [grp, numV, nE])
    · rw [dif_neg hr, dif_neg hr]

lemma rp_supIn_map_val (R : RestorationData) (b : R.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    {nX : ℕ} (eX : Fin nX ≃ R.G.X) (p : R.NPos) :
    let N := deg4_matrix_net R.Dg R.d_pos
    let cA' := substArcEquiv (N := N) (restTieNonDemEquiv R b Rz' eX) (restTieGrpEquiv' R eX)
    let grp := (eX.symm p.1.1).val * 2 ^ R.L' + (finVecEquiv R.L' p.2).val
    let numV := nX * R.G.d * 2 ^ R.L'
    let nE := Fintype.card N.E
    (canonRestSupIn R b Rz' p).map (fun e => (cA'.symm (.inr e.1)).val) =
      (restPlanSupInEdges R.Dg R.d_pos p.1.2).map
        (fun e => numV + grp * 2 * nE + (eIdx N e).val) ++
      (restPlanSupInEdges R.Dg R.d_pos p.1.2).map
        (fun e => numV + (grp * 2 + 1) * nE + (eIdx N e).val) := by
  intro N cA' grp numV nE
  unfold canonRestSupIn restPlanSupInEdges
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.map_flatMap]
  refine congrArg₂ List.append (List.flatMap_congr fun u _ => ?_)
    (List.flatMap_congr fun u _ => ?_)
  · refine (list_map_filterMap_dite_pos (fun r : Fin 4 => r.val < R.Dg.adjCount u p.1.2)
        _ _ _).trans (Eq.trans (List.filterMap_congr fun r _ => ?_)
        (list_map_filterMap_dite_pos (fun r : Fin 4 => r.val < R.Dg.adjCount u p.1.2)
          _ _ _).symm)
    by_cases hr : r.val < R.Dg.adjCount u p.1.2
    · rw [dif_pos hr, dif_pos hr]
      congr 1
      exact (substArcEquiv_symm_inr (N := N) _ _ _ _).trans (by
        rw [canonRest_tieGrp_val]; simp [grp, numV, nE])
    · rw [dif_neg hr, dif_neg hr]
  · refine (list_map_filterMap_dite_pos (fun r : Fin 4 => r.val < R.Dg.adjCount u p.1.2)
        _ _ _).trans (Eq.trans (List.filterMap_congr fun r _ => ?_)
        (list_map_filterMap_dite_pos (fun r : Fin 4 => r.val < R.Dg.adjCount u p.1.2)
          _ _ _).symm)
    by_cases hr : r.val < R.Dg.adjCount u p.1.2
    · rw [dif_pos hr, dif_pos hr]
      congr 1
      exact (substArcEquiv_symm_inr (N := N) _ _ _ _).trans (by
        rw [canonRest_tieGrp_val]; simp [grp, numV, nE])
    · rw [dif_neg hr, dif_neg hr]

lemma rp_demU_get_false (R : RestorationData) (b : R.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (p : R.NPos) (h : Fin R.G.d) (hlt : h.val < (canonRestDemU R b Rz' p).length) :
    (canonRestDemU R b Rz' p)[h.val]'hlt = ⟨⟨(false, (p.1.1, p.2)), (p.1.2, h)⟩, rfl⟩ := by
  simp only [canonRestDemU, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.getElem_append_left (by simp [h.isLt])]
  simp

lemma rp_demU_get_true (R : RestorationData) (b : R.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (p : R.NPos) (h : Fin R.G.d) (hlt : R.G.d + h.val < (canonRestDemU R b Rz' p).length) :
    (canonRestDemU R b Rz' p)[R.G.d + h.val]'hlt =
      ⟨⟨(true, (p.1.1, p.2)), (p.1.2, h)⟩, rfl⟩ := by
  simp only [canonRestDemU, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.getElem_append_right (by simp)]
  simp

lemma rp_demW_get_false (R : RestorationData) (b : R.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (p : R.NPos) (i : Fin R.G.d) (hlt : i.val < (canonRestDemW R b Rz' p).length) :
    (canonRestDemW R b Rz' p)[i.val]'hlt = ⟨⟨(false, (p.1.1, p.2)), (i, p.1.2)⟩, rfl⟩ := by
  simp only [canonRestDemW, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.getElem_append_left (by simp [i.isLt])]
  simp

lemma rp_demW_get_true (R : RestorationData) (b : R.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (p : R.NPos) (i : Fin R.G.d) (hlt : R.G.d + i.val < (canonRestDemW R b Rz' p).length) :
    (canonRestDemW R b Rz' p)[R.G.d + i.val]'hlt =
      ⟨⟨(true, (p.1.1, p.2)), (i, p.1.2)⟩, rfl⟩ := by
  simp only [canonRestDemW, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.getElem_append_right (by simp)]
  simp

lemma rp_sum_1_2d (d : ℕ) (f : Fin (1 + 2 * d) → ℕ) :
    ∑ k : Fin (1 + 2 * d), f k =
      f ⟨0, by omega⟩ + (∑ i : Fin d, f ⟨1 + i.val, by omega⟩) +
      (∑ i : Fin d, f ⟨1 + d + i.val, by omega⟩) := by
  have heq : 1 + 2 * d = 1 + d + d := by omega
  rw [Fintype.sum_equiv (finCongr heq) f (fun k => f (Fin.cast heq.symm k)) (fun _ => by simp),
    Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  rfl

lemma rp_uw_le_nBits (R : RestorationData) (b : R.G.Arc → ℕ) (p : R.NPos) :
    (∑ h : Fin R.G.d, R.tieWd (R.zeroSt b) (false, (p.1.1, p.2)) p.1.2 h) +
    (∑ h : Fin R.G.d, R.tieWd (R.zeroSt b) (true, (p.1.1, p.2)) p.1.2 h) +
    ((∑ i : Fin R.G.d, R.tieWd (R.zeroSt b) (false, (p.1.1, p.2)) i p.1.2) +
     (∑ i : Fin R.G.d, R.tieWd (R.zeroSt b) (true, (p.1.1, p.2)) i p.1.2)) ≤
      (canonTieSlots R b).nBits p := by
  have hout : (canonTieSlots R b).outTotal p =
      (R.tieShape b).b ((canonTieSlots R b).outSlots p ⟨0, by dsimp [canonTieSlots]; omega⟩).1 +
      (∑ h : Fin R.G.d, R.tieWd (R.zeroSt b) (true, (p.1.1, p.2)) p.1.2 h) +
      (∑ h : Fin R.G.d, R.tieWd (R.zeroSt b) (false, (p.1.1, p.2)) p.1.2 h) := by
    change ∑ k : Fin (1 + 2 * R.G.d), (R.tieShape b).b ((canonTieSlots R b).outSlots p k).1 = _
    rw [rp_sum_1_2d]
    refine congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd rfl ?_) ?_
    · exact Finset.sum_congr rfl fun h _ =>
        congrArg (R.tieShape b).b (congrArg Subtype.val (canonTieSlots_outSlot_true R b p h))
    · exact Finset.sum_congr rfl fun h _ =>
        congrArg (R.tieShape b).b (congrArg Subtype.val (canonTieSlots_outSlot_false R b p h))
  have hin := canonTieSlots_inTotal_eq R b p
  change _ ≤ (canonTieSlots R b).outTotal p + (canonTieSlots R b).inTotal p
  omega

end RestPlanAux

end RestPlanPure

/-! ### Part 2b: Vertex-section builders, `hBuildRestPlan`, and static properties -/

section RestPlanVertDefs

/-- Write a 9-word `outSlotsL` or `inSlotsL` array: `[firstVal] ++ (b0 + tbl) ++ (b1 + tbl)`.
Inputs: `82 = dstP`, `83 = firstVal`, `84 = tblRowP`, `251 = b0`, `252 = b1`. -/
def restPlanFillSlotList : MemStmt :=
  mSeqList
    [ hStore (eV 82) (eV 83),
      hForRange 80 81 (eC 0) (eC 4) <|
        mSeqList
          [ hAssign 94 (eLoad (eAdd (eV 84) (eV 80))),
            hAssign 95 (eAdd (eV 251) (eV 94)),
            hAssign 96 (eAdd (eV 82) (eV 80)),
            hStore (eAdd (eV 96) (eC 1)) (eV 95),
            hAssign 95 (eAdd (eV 252) (eV 94)),
            hStore (eAdd (eV 96) (eC 5)) (eV 95) ] ]

/-- Write `D` demand-slot pairs `(1, acc)` at `82`, advancing `93` by each arc's width.
Inputs: `82 = dstP`, `83 = arcBase`, `84 = arcStride`, `93 = acc`, `229 = aTblP`. -/
def restPlanFillDemMap (D : ℕ) : MemStmt :=
  hForRange 80 81 (eC 0) (eC D) <|
    mSeqList
      [ hAssign 94 (eAdd (eV 83) (eMul (eV 80) (eV 84))),
        hAssign 95 (eAdd (eV 229) (eMul (eV 94) (eC 3))),
        hAssign 96 (eLoad (eAdd (eV 95) (eC 2))),
        hAssign 97 (eAdd (eV 82) (eMul (eV 80) (eC 2))),
        restPlanStoreRow 97 0 [.inr 1, .inl 93],
        hAssign 93 (eAdd (eV 93) (eV 96)) ]

/-- Write `D` `Slice` triples `(acc, map[2*h+1], wd)` at `82`, advancing `93` by `wd`.
Inputs: `82 = dstP`, `83 = tblRowP`, `84 = mapP`, `85 = arcBase`, `86 = arcStride`, `93 = acc`. -/
def restPlanFillDemSlices (D : ℕ) : MemStmt :=
  hForRange 80 81 (eC 0) (eC D) <|
    mSeqList
      [ hAssign 94 (eLoad (eAdd (eV 83) (eV 80))),
        hAssign 95 (eAdd (eV 84) (eMul (eV 94) (eC 2))),
        hAssign 96 (eLoad (eAdd (eV 95) (eC 1))),
        hAssign 97 (eAdd (eV 85) (eMul (eV 94) (eV 86))),
        hAssign 98 (eAdd (eV 229) (eMul (eV 97) (eC 3))),
        hAssign 97 (eLoad (eAdd (eV 98) (eC 2))),
        hAssign 99 (eAdd (eV 82) (eMul (eV 80) (eC 3))),
        restPlanStoreRow 99 0 [.inl 93, .inl 96, .inl 97],
        hAssign 93 (eAdd (eV 93) (eV 97)) ]

/-- Write 4 `supSegList` triples `(ei, supBase + ei, tag)` at `82`.
Inputs: `82 = dstP`, `83 = tblRowP`, `92 = supBase`. -/
def restPlanFillSupSegs (tag : ℕ) : MemStmt :=
  hForRange 80 81 (eC 0) (eC 4) <|
    mSeqList
      [ hAssign 94 (eLoad (eAdd (eV 83) (eV 80))),
        hAssign 95 (eAdd (eV 92) (eV 94)),
        hAssign 96 (eAdd (eV 82) (eMul (eV 80) (eC 3))),
        restPlanStoreRow 96 0 [.inl 94, .inl 95, .inr tag] ]

/-- Fill `demSlices` (`6 * D` words at `88`) for one site, leaving `b2` in `93`.
Inputs: `87 = γIdx`, `88 = dsP`, `90 = uMapP`, `91 = wMapP`, `220 = incDSP`, `221 = incDDP`. -/
def restPlanFillSiteDem (D : ℕ) : MemStmt :=
  mSeqList
    [ hAssign 93 (eC 0),
      hAssign 82 (eV 88),
      hAssign 83 (eAdd (eV 220) (eMul (eV 238) (eC D))),
      hAssign 84 (eV 90),
      hAssign 94 (eAdd (eV 226) (eMul (eV 87) (eC (D * D)))),
      hAssign 85 (eAdd (eV 94) (eMul (eV 238) (eC D))),
      hAssign 86 (eC 1),
      restPlanFillDemSlices D,
      hAssign 82 (eAdd (eV 88) (eC (3 * D))),
      hAssign 83 (eAdd (eV 221) (eMul (eV 238) (eC D))),
      hAssign 84 (eV 91),
      hAssign 94 (eAdd (eV 226) (eMul (eV 87) (eC (D * D)))),
      hAssign 85 (eAdd (eV 94) (eV 238)),
      hAssign 86 (eC D),
      restPlanFillDemSlices D ]

/-- Fill `supSegList` (`24` words at `89`) and the 7-word `sRow` at `wm[245] + sOff`. -/
def restPlanFillSiteSup (D sOff : ℕ) : MemStmt :=
  mSeqList
    [ hAssign 82 (eV 89),
      hAssign 83 (eAdd (eV 222) (eMul (eV 238) (eC 4))),
      restPlanFillSupSegs 0,
      hAssign 82 (eAdd (eV 89) (eC 12)),
      hAssign 83 (eAdd (eV 223) (eMul (eV 238) (eC 4))),
      restPlanFillSupSegs 1,
      hAssign 94 (eLoad (eAdd (eV 215) (eV 238))),
      restPlanStoreRow 245 sOff
        [.inl 87, .inl 94, .inr (2 * D), .inl 88, .inr 8, .inl 89, .inl 93] ]

/-- Load site arguments into `87..92` and emit `demSlices`, `supSegList`, and `sRow`. -/
def restPlanCallSite (D sOff sG sDs sSs mapOff sSupB : ℕ) : MemStmt :=
  mSeqList
    [ hAssign 87 (eV sG),
      hAssign 88 (eV sDs),
      hAssign 89 (eV sSs),
      hAssign 90 (eAdd (eV 243) (eC mapOff)),
      hAssign 91 (eAdd (eV 244) (eC mapOff)),
      hAssign 92 (eV sSupB),
      restPlanFillSiteDem D,
      restPlanFillSiteSup D sOff ]

/-- Load `restPlanFillDemMap` arguments for one `(c, row/col)` half and run it. -/
def restPlanCallDemMap (D sMap off sG : ℕ) (isCol : Bool) : MemStmt :=
  mSeqList
    [ hAssign 82 (eAdd (eV sMap) (eC off)),
      hAssign 94 (eAdd (eV 226) (eMul (eV sG) (eC (D * D)))),
      if isCol then hAssign 83 (eAdd (eV 94) (eV 238))
        else hAssign 83 (eAdd (eV 94) (eMul (eV 238) (eC D))),
      hAssign 84 (eC (if isCol then D else 1)),
      restPlanFillDemMap D ]

/-- Per-vertex setup A: decode `(ix, iv, ig)`, `g0`, `g1`, `supB0`, `supB1`, `inExtIdx`. -/
def restPlanVertSetupA (D : ℕ) : MemStmt :=
  mSeqList
    [ hAssign 94 (eDiv (eV 78) (eV 224)),
      hAssign 95 (eMod (eV 78) (eV 224)),
      hAssign 238 (eMod (eV 94) (eC D)),
      hAssign 96 (eDiv (eV 94) (eC D)),
      hAssign 97 (eAdd (eV 95) (eMul (eV 96) (eV 224))),
      hAssign 239 (eMul (eV 97) (eC 2)),
      hAssign 240 (eAdd (eV 239) (eC 1)),
      hAssign 251 (eAdd (eV 226) (eMul (eV 239) (eC (4 * D)))),
      hAssign 252 (eAdd (eV 251) (eC (4 * D))),
      hAssign 94 (eAdd (eV 228) (eMul (eV 78) (eC 5))),
      hAssign 95 (eLoad (eAdd (eV 94) (eC 4))),
      hAssign 241 (eLoad (eV 95)) ]

/-- Per-vertex setup B: compute fixed-stride block sub-pointers in `242..249`. -/
def restPlanVertSetupB : MemStmt :=
  mSeqList
    [ hAssign 242 (eAdd (eV 234) (eMul (eV 78) (eV 237))),
      hAssign 243 (eAdd (eV 242) (eC 18)),
      hAssign 244 (eAdd (eV 243) (eV 235)),
      hAssign 245 (eAdd (eV 244) (eV 235)),
      hAssign 246 (eAdd (eV 245) (eC 14)),
      hAssign 247 (eAdd (eV 246) (eV 236)),
      hAssign 248 (eAdd (eV 247) (eV 236)),
      hAssign 249 (eAdd (eV 248) (eC 24)) ]

/-- Per-vertex `outSlotsL` and `inSlotsL` (`[vb, vb + 18)`). -/
def restPlanVertSlots : MemStmt :=
  mSeqList
    [ hAssign 82 (eV 242),
      hAssign 83 (eV 78),
      hAssign 84 (eAdd (eV 216) (eMul (eV 238) (eC 4))),
      restPlanFillSlotList,
      hAssign 82 (eAdd (eV 242) (eC 9)),
      hAssign 83 (eV 241),
      hAssign 84 (eAdd (eV 217) (eMul (eV 238) (eC 4))),
      restPlanFillSlotList ]

/-- Per-vertex `outMap` and `inMap`, storing `uW_p + wW_p` in `250`. -/
def restPlanVertMaps (D : ℕ) : MemStmt :=
  mSeqList
    [ restPlanStoreRow 243 0 [.inr 0, .inl 78],
      restPlanStoreRow 244 0 [.inr 0, .inl 241],
      hAssign 93 (eC 0),
      restPlanCallDemMap D 243 (2 * D + 2) 239 false,
      restPlanCallDemMap D 243 2 240 false,
      restPlanCallDemMap D 244 (2 * D + 2) 239 true,
      restPlanCallDemMap D 244 2 240 true,
      hAssign 250 (eV 93) ]

/-- Per-vertex two sites (`false`, `true`) and 9-word `vertHdr` row. -/
def restPlanVertSitesAndRow (D : ℕ) : MemStmt :=
  mSeqList
    [ restPlanCallSite D 0 239 246 248 (2 * D + 2) 251,
      restPlanCallSite D 7 240 247 249 2 252,
      hAssign 94 (eAdd (eV 233) (eMul (eV 78) (eC 9))),
      hAssign 95 (eAdd (eV 242) (eC 9)),
      restPlanStoreRow 94 0
        [.inr 9, .inl 242, .inr 9, .inl 95, .inl 250, .inr 2, .inl 245, .inl 243, .inl 244] ]

/-- Full per-vertex loop body. -/
def restPlanVertBody (D : ℕ) : MemStmt :=
  mSeqList
    [ restPlanVertSetupA D,
      restPlanVertSetupB,
      restPlanVertSlots,
      restPlanVertMaps D,
      restPlanVertSitesAndRow D ]

/-- Fill `vertHdr` and all per-vertex blocks for `wIdx ∈ [0, numV)`. -/
def restPlanBuildVerts (D : ℕ) : MemStmt :=
  hForRange 78 79 (eC 0) (eV 226) (restPlanVertBody D)

/-- Full RAM builder producing `SubstPlanMem` for `canonRestPtwSt2`. -/
noncomputable def hBuildRestPlan (EB : ExplicitLaneSymBlockParams)
    (bBitsS bBitsE maxDeg maxArgs : ℕ) : MemStmt :=
  let D := 2 ^ EB.kD
  mSeqList
    [ restPlanWriteTbls (restPlanTblSpec EB),
      restPlanInitDims EB.kD D,
      restPlanInitPtrs D,
      restPlanWriteHdr EB bBitsS bBitsE maxDeg maxArgs,
      restPlanBuildAArr D,
      restPlanBuildNdArcs,
      restPlanBuildSupArcs D,
      restPlanBuildVerts D ]

/-- Step-count budget of `hBuildRestPlan` for `nG = cf.nX * 2 ^ L'` and word width `w`. -/
def restPlanCost (EB : ExplicitLaneSymBlockParams) (nG w : ℕ) : ℕ :=
  let D := 2 ^ EB.kD
  ((50 + 25 * D + 3 * (D * D)) + nG * (30 + 410 * D + 100 * (D * D))) * restPlanUnitCost w

/-! #### Part 2b `AllSlotsLt`, `NoStoreOut`, `maxConst` -/

namespace RestPlanAux

lemma rp_fillSlotList_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    restPlanFillSlotList.AllSlotsLt (2 ^ w) := by
  dsimp only [restPlanFillSlotList, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | (with_reducible apply rp_assign_slt h32 h294) <;> rfl
    | (with_reducible apply rp_store_slt h32 h294) <;> rfl
    | (with_reducible apply rp_for_slt h32 h294); rfl; rfl; rfl; rfl; rfl; rfl

lemma rp_fillDemMap_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (D : ℕ) :
    (restPlanFillDemMap D).AllSlotsLt (2 ^ w) := by
  dsimp only [restPlanFillDemMap, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | (with_reducible apply rp_assign_slt h32 h294) <;> rfl
    | (with_reducible apply rp_for_slt h32 h294); rfl; rfl; rfl; rfl; rfl; rfl
    | exact rp_storeRow_slt h32 h294 (by decide) _ _ rfl

lemma rp_fillDemSlices_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (D : ℕ) :
    (restPlanFillDemSlices D).AllSlotsLt (2 ^ w) := by
  dsimp only [restPlanFillDemSlices, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | (with_reducible apply rp_assign_slt h32 h294) <;> rfl
    | (with_reducible apply rp_for_slt h32 h294); rfl; rfl; rfl; rfl; rfl; rfl
    | exact rp_storeRow_slt h32 h294 (by decide) _ _ rfl

lemma rp_fillSupSegs_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (tag : ℕ) :
    (restPlanFillSupSegs tag).AllSlotsLt (2 ^ w) := by
  dsimp only [restPlanFillSupSegs, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | (with_reducible apply rp_assign_slt h32 h294) <;> rfl
    | (with_reducible apply rp_for_slt h32 h294); rfl; rfl; rfl; rfl; rfl; rfl
    | exact rp_storeRow_slt h32 h294 (by decide) _ _ rfl

lemma rp_fillSiteDem_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (D : ℕ) :
    (restPlanFillSiteDem D).AllSlotsLt (2 ^ w) := by
  have hS := rp_fillDemSlices_slt h32 h294 D
  dsimp only [restPlanFillSiteDem, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | (with_reducible apply rp_assign_slt h32 h294) <;> rfl
    | with_reducible exact hS

lemma rp_fillSiteSup_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (D sOff : ℕ) :
    (restPlanFillSiteSup D sOff).AllSlotsLt (2 ^ w) := by
  have h0 := rp_fillSupSegs_slt h32 h294 0
  have h1 := rp_fillSupSegs_slt h32 h294 1
  dsimp only [restPlanFillSiteSup, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | (with_reducible apply rp_assign_slt h32 h294) <;> rfl
    | with_reducible exact h0
    | with_reducible exact h1
    | exact rp_storeRow_slt h32 h294 (by decide) _ _ rfl

lemma rp_callSite_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (D sOff sG sDs sSs mapOff sSupB : ℕ)
    (hG : decide (32 ≤ sG ∧ sG < 294) = true) (hDs : decide (32 ≤ sDs ∧ sDs < 294) = true)
    (hSs : decide (32 ≤ sSs ∧ sSs < 294) = true)
    (hSB : decide (32 ≤ sSupB ∧ sSupB < 294) = true) :
    (restPlanCallSite D sOff sG sDs sSs mapOff sSupB).AllSlotsLt (2 ^ w) := by
  dsimp only [restPlanCallSite, mSeqList]
  exact ⟨rp_assign_slt h32 h294 rfl rfl hG, rp_assign_slt h32 h294 rfl rfl hDs,
    rp_assign_slt h32 h294 rfl rfl hSs, rp_assign_slt h32 h294 rfl rfl rfl,
    rp_assign_slt h32 h294 rfl rfl rfl, rp_assign_slt h32 h294 rfl rfl hSB,
    rp_fillSiteDem_slt h32 h294 D, rp_fillSiteSup_slt h32 h294 D sOff⟩

lemma rp_callDemMap_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (D sMap off sG : ℕ) (isCol : Bool)
    (hM : decide (32 ≤ sMap ∧ sMap < 294) = true)
    (hG : decide (32 ≤ sG ∧ sG < 294) = true) :
    (restPlanCallDemMap D sMap off sG isCol).AllSlotsLt (2 ^ w) := by
  dsimp only [restPlanCallDemMap, mSeqList]
  refine ⟨rp_assign_slt h32 h294 rfl rfl (by simp [rpVarsInB, of_decide_eq_true hM]),
    rp_assign_slt h32 h294 rfl rfl (by simp [rpVarsInB, of_decide_eq_true hG]), ?_,
    rp_assign_slt h32 h294 rfl rfl rfl, rp_fillDemMap_slt h32 h294 D⟩
  cases isCol <;> exact rp_assign_slt h32 h294 rfl rfl rfl

lemma rp_buildVerts_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (D : ℕ) :
    (restPlanBuildVerts D).AllSlotsLt (2 ^ w) := by
  refine rp_for_slt h32 h294 rfl rfl rfl rfl rfl rfl ?_
  dsimp only [restPlanVertBody, mSeqList]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [restPlanVertSetupA, mSeqList]
    repeat' first
      | with_reducible apply rp_seq_slt
      | (with_reducible apply rp_assign_slt h32 h294) <;> rfl
  · dsimp only [restPlanVertSetupB, mSeqList]
    repeat' first
      | with_reducible apply rp_seq_slt
      | (with_reducible apply rp_assign_slt h32 h294) <;> rfl
  · have hF := rp_fillSlotList_slt h32 h294
    dsimp only [restPlanVertSlots, mSeqList]
    repeat' first
      | with_reducible apply rp_seq_slt
      | (with_reducible apply rp_assign_slt h32 h294) <;> rfl
      | with_reducible exact hF
  · dsimp only [restPlanVertMaps, mSeqList]
    exact ⟨rp_storeRow_slt h32 h294 (by decide) 0 _ rfl,
      rp_storeRow_slt h32 h294 (by decide) 0 _ rfl,
      rp_assign_slt h32 h294 rfl rfl rfl,
      rp_callDemMap_slt h32 h294 D 243 _ 239 false rfl rfl,
      rp_callDemMap_slt h32 h294 D 243 _ 240 false rfl rfl,
      rp_callDemMap_slt h32 h294 D 244 _ 239 true rfl rfl,
      rp_callDemMap_slt h32 h294 D 244 _ 240 true rfl rfl,
      rp_assign_slt h32 h294 rfl rfl rfl⟩
  · dsimp only [restPlanVertSitesAndRow, mSeqList]
    exact ⟨rp_callSite_slt h32 h294 D 0 239 246 248 _ 251 rfl rfl rfl rfl,
      rp_callSite_slt h32 h294 D 7 240 247 249 _ 252 rfl rfl rfl rfl,
      rp_assign_slt h32 h294 rfl rfl rfl,
      rp_assign_slt h32 h294 rfl rfl rfl,
      rp_storeRow_slt h32 h294 (by decide) 0 _ rfl⟩

end RestPlanAux

lemma hBuildRestPlan_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (EB : ExplicitLaneSymBlockParams) (bBitsS bBitsE maxDeg maxArgs : ℕ) :
    (hBuildRestPlan EB bBitsS bBitsE maxDeg maxArgs).AllSlotsLt (2 ^ w) := by
  dsimp only [hBuildRestPlan, mSeqList]
  refine ⟨rp_writeTbls_slt h32 h294 _ (fun p hp => ?_),
    rp_initDims_slt h32 h294 _ _, rp_initPtrs_slt h32 h294 _,
    rp_writeHdr_slt h32 h294 EB _ _ _ _, rp_buildAArr_slt h32 h294 _,
    rp_buildNdArcs_slt h32 h294, rp_buildSupArcs_slt h32 h294 _,
    rp_buildVerts_slt h32 h294 _⟩
  simp only [restPlanTblSpec, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only; decide)

namespace RestPlanAux

lemma rp_fillSlotList_nso : restPlanFillSlotList.NoStoreOut = true := by
  dsimp only [restPlanFillSlotList, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible apply hForRange_noStoreOut
    | exact hAssign_noStoreOut _ _
    | exact hStore_noStoreOut _ _

lemma rp_fillDemMap_nso (D : ℕ) : (restPlanFillDemMap D).NoStoreOut = true := by
  dsimp only [restPlanFillDemMap, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible apply hForRange_noStoreOut
    | exact hAssign_noStoreOut _ _
    | exact rp_storeRow_nso _ _ _

lemma rp_fillDemSlices_nso (D : ℕ) : (restPlanFillDemSlices D).NoStoreOut = true := by
  dsimp only [restPlanFillDemSlices, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible apply hForRange_noStoreOut
    | exact hAssign_noStoreOut _ _
    | exact rp_storeRow_nso _ _ _

lemma rp_fillSupSegs_nso (tag : ℕ) : (restPlanFillSupSegs tag).NoStoreOut = true := by
  dsimp only [restPlanFillSupSegs, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible apply hForRange_noStoreOut
    | exact hAssign_noStoreOut _ _
    | exact rp_storeRow_nso _ _ _

lemma rp_fillSiteDem_nso (D : ℕ) : (restPlanFillSiteDem D).NoStoreOut = true := by
  dsimp only [restPlanFillSiteDem, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact rp_fillDemSlices_nso D

lemma rp_fillSiteSup_nso (D sOff : ℕ) : (restPlanFillSiteSup D sOff).NoStoreOut = true := by
  dsimp only [restPlanFillSiteSup, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact rp_fillSupSegs_nso _
    | with_reducible exact rp_storeRow_nso _ _ _

lemma rp_callSite_nso (D sOff sG sDs sSs mapOff sSupB : ℕ) :
    (restPlanCallSite D sOff sG sDs sSs mapOff sSupB).NoStoreOut = true := by
  dsimp only [restPlanCallSite, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact rp_fillSiteDem_nso D
    | with_reducible exact rp_fillSiteSup_nso D sOff

lemma rp_callDemMap_nso (D sMap off sG : ℕ) (isCol : Bool) :
    (restPlanCallDemMap D sMap off sG isCol).NoStoreOut = true := by
  cases isCol <;> simp only [restPlanCallDemMap, mSeqList, Bool.false_eq_true, ↓reduceIte] <;>
    repeat' first
      | with_reducible apply rp_seq_nso
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact rp_fillDemMap_nso D

lemma rp_vertBody_nso (D : ℕ) : (restPlanVertBody D).NoStoreOut = true := by
  dsimp only [restPlanVertBody, restPlanVertSetupA, restPlanVertSetupB, restPlanVertSlots,
    restPlanVertMaps, restPlanVertSitesAndRow, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact rp_storeRow_nso _ _ _
    | with_reducible exact rp_fillSlotList_nso
    | with_reducible exact rp_callDemMap_nso _ _ _ _ _
    | with_reducible exact rp_callSite_nso _ _ _ _ _ _ _

end RestPlanAux

lemma hBuildRestPlan_noStoreOut (EB : ExplicitLaneSymBlockParams)
    (bBitsS bBitsE maxDeg maxArgs : ℕ) :
    (hBuildRestPlan EB bBitsS bBitsE maxDeg maxArgs).NoStoreOut = true := by
  dsimp only [hBuildRestPlan, mSeqList]
  exact rp_seq_nso (rp_writeTbls_nso _) <| rp_seq_nso (rp_initDims_nso _ _) <|
    rp_seq_nso (rp_initPtrs_nso _) <| rp_seq_nso (rp_storeRow_nso _ _ _) <|
    rp_seq_nso (rp_buildAArr_nso _) <| rp_seq_nso rp_buildNdArcs_nso <|
    rp_seq_nso (rp_buildSupArcs_nso _) (hForRange_noStoreOut _ _ _ _ (rp_vertBody_nso _))

namespace RestPlanAux

lemma rp_fillSlotList_mc {Bnd : ℕ} (h5 : 5 < Bnd) :
    restPlanFillSlotList.maxConst < Bnd := by
  dsimp only [restPlanFillSlotList, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_mc
    | (with_reducible apply rp_assign_mc); (simp only [HExpr.maxConst]; omega)
    | (with_reducible apply rp_store_mc) <;> (simp only [HExpr.maxConst]; omega)
    | (with_reducible apply rp_for_mc (by omega : 1 < Bnd));
        (simp only [HExpr.maxConst]; omega); (simp only [HExpr.maxConst]; omega)

lemma rp_fillDemMap_mc {Bnd D : ℕ} (h3 : 3 < Bnd) (hD : D < Bnd) :
    (restPlanFillDemMap D).maxConst < Bnd := by
  dsimp only [restPlanFillDemMap, mSeqList]
  refine rp_for_mc (by omega) (by simp [HExpr.maxConst]; omega)
    (by simp [HExpr.maxConst]; omega) ?_
  repeat' first
    | with_reducible apply rp_seq_mc
    | (with_reducible apply rp_assign_mc); (simp only [HExpr.maxConst]; omega)
  refine rp_storeRow_mc (by omega) 0 _ (by simp; omega) fun a ha => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> first | exact trivial | (dsimp only; omega)

lemma rp_fillDemSlices_mc {Bnd D : ℕ} (h3 : 3 < Bnd) (hD : D < Bnd) :
    (restPlanFillDemSlices D).maxConst < Bnd := by
  dsimp only [restPlanFillDemSlices, mSeqList]
  refine rp_for_mc (by omega) (by simp [HExpr.maxConst]; omega)
    (by simp [HExpr.maxConst]; omega) ?_
  repeat' first
    | with_reducible apply rp_seq_mc
    | (with_reducible apply rp_assign_mc); (simp only [HExpr.maxConst]; omega)
  refine rp_storeRow_mc (by omega) 0 _ (by simp; omega) fun a ha => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> exact trivial

lemma rp_fillSupSegs_mc {Bnd tag : ℕ} (h4 : 4 < Bnd) (ht : tag < Bnd) :
    (restPlanFillSupSegs tag).maxConst < Bnd := by
  dsimp only [restPlanFillSupSegs, mSeqList]
  refine rp_for_mc (by omega) (by simp [HExpr.maxConst]; omega)
    (by simp [HExpr.maxConst]; omega) ?_
  repeat' first
    | with_reducible apply rp_seq_mc
    | (with_reducible apply rp_assign_mc); (simp only [HExpr.maxConst]; omega)
  refine rp_storeRow_mc (by omega) 0 _ (by simp; omega) fun a ha => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> trivial

lemma rp_callSite_mc {Bnd D sOff sG sDs sSs mapOff sSupB : ℕ}
    (h14 : 14 < Bnd) (h3D : 3 * D < Bnd) (hDD : D * D < Bnd)
    (hso : sOff + 7 ≤ Bnd) (hmo : mapOff < Bnd) :
    (restPlanCallSite D sOff sG sDs sSs mapOff sSupB).maxConst < Bnd := by
  have hS := rp_fillDemSlices_mc (Bnd := Bnd) (D := D) (by omega) (by omega)
  have h0 := rp_fillSupSegs_mc (Bnd := Bnd) (tag := 0) (by omega) (by omega)
  have h1 := rp_fillSupSegs_mc (Bnd := Bnd) (tag := 1) (by omega) (by omega)
  dsimp only [restPlanCallSite, restPlanFillSiteDem, restPlanFillSiteSup, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_mc
    | (with_reducible apply rp_assign_mc); (simp only [HExpr.maxConst]; omega)
    | with_reducible exact hS
    | with_reducible exact h0
    | with_reducible exact h1
  refine rp_storeRow_mc (by omega) sOff _ (by simp; omega) fun a ha => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact trivial | (dsimp only; omega)

lemma rp_callDemMap_mc {Bnd D sMap off sG : ℕ} (isCol : Bool)
    (h3 : 3 < Bnd) (hD : D < Bnd) (hDD : D * D < Bnd) (ho : off < Bnd) :
    (restPlanCallDemMap D sMap off sG isCol).maxConst < Bnd := by
  have hM := rp_fillDemMap_mc h3 hD
  cases isCol <;> simp only [restPlanCallDemMap, mSeqList, Bool.false_eq_true, ↓reduceIte] <;>
    repeat' first
      | with_reducible apply rp_seq_mc
      | (with_reducible apply rp_assign_mc); (simp only [HExpr.maxConst]; omega)
      | with_reducible exact hM

lemma rp_buildVerts_mc {Bnd D : ℕ} (h24 : 24 < Bnd) (h4D : 4 * D < Bnd)
    (h2D2 : 2 * D + 2 < Bnd) (hDD : D * D < Bnd) :
    (restPlanBuildVerts D).maxConst < Bnd := by
  refine rp_for_mc (by omega) (by simp [HExpr.maxConst]; omega)
    (by simp [HExpr.maxConst]; omega) ?_
  dsimp only [restPlanVertBody, mSeqList]
  refine rp_seq_mc ?_ (rp_seq_mc ?_ (rp_seq_mc ?_ (rp_seq_mc ?_ ?_)))
  · dsimp only [restPlanVertSetupA, mSeqList]
    repeat' first
      | with_reducible apply rp_seq_mc
      | (with_reducible apply rp_assign_mc); (simp only [HExpr.maxConst]; omega)
  · dsimp only [restPlanVertSetupB, mSeqList]
    repeat' first
      | with_reducible apply rp_seq_mc
      | (with_reducible apply rp_assign_mc); (simp only [HExpr.maxConst]; omega)
  · have hF := rp_fillSlotList_mc (Bnd := Bnd) (by omega)
    dsimp only [restPlanVertSlots, mSeqList]
    repeat' first
      | with_reducible apply rp_seq_mc
      | (with_reducible apply rp_assign_mc); (simp only [HExpr.maxConst]; omega)
      | with_reducible exact hF
  · dsimp only [restPlanVertMaps, mSeqList]
    refine rp_seq_mc (rp_storeRow_mc (by omega) 0 _ (by simp; omega) fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> first | exact trivial | (dsimp only; omega)) <|
      rp_seq_mc (rp_storeRow_mc (by omega) 0 _ (by simp; omega) fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> first | exact trivial | (dsimp only; omega)) <|
      rp_seq_mc (rp_assign_mc (by simp [HExpr.maxConst]; omega)) <|
      rp_seq_mc (rp_callDemMap_mc false (by omega) (by omega) hDD h2D2) <|
      rp_seq_mc (rp_callDemMap_mc false (by omega) (by omega) hDD (by omega)) <|
      rp_seq_mc (rp_callDemMap_mc true (by omega) (by omega) hDD h2D2) <|
      rp_seq_mc (rp_callDemMap_mc true (by omega) (by omega) hDD (by omega))
        (rp_assign_mc (by simp [HExpr.maxConst]; omega))
  · dsimp only [restPlanVertSitesAndRow, mSeqList]
    refine rp_seq_mc (rp_callSite_mc (by omega) (by omega) hDD (by omega) h2D2) <|
      rp_seq_mc (rp_callSite_mc (by omega) (by omega) hDD (by omega) (by omega)) <|
      rp_seq_mc (rp_assign_mc (by simp [HExpr.maxConst]; omega)) <|
      rp_seq_mc (rp_assign_mc (by simp [HExpr.maxConst]; omega))
        (rp_storeRow_mc (by omega) 0 _ (by simp; omega) fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact trivial | (dsimp only; omega))

end RestPlanAux

lemma hBuildRestPlan_maxConst {Bnd : ℕ} (EB : ExplicitLaneSymBlockParams)
    (bBitsS bBitsE maxDeg maxArgs : ℕ)
    (hs1 : s1FrameSize (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)) EB.ED.P < Bnd)
    (hbS : bBitsS < Bnd) (hbE : bBitsE < Bnd)
    (hmD : maxDeg < Bnd) (hmA : maxArgs < Bnd) :
    (hBuildRestPlan EB bBitsS bBitsE maxDeg maxArgs).maxConst < Bnd := by
  have hD4 : 4 ≤ 2 ^ EB.kD := rp_four_le_D EB
  have hDD16 : 16 ≤ 2 ^ EB.kD * 2 ^ EB.kD := Nat.mul_le_mul hD4 hD4
  have hge := rp_s1FrameSize_ge EB
  dsimp only at hge
  have hkD : EB.kD < 2 ^ EB.kD := Nat.lt_two_pow_self
  dsimp only [hBuildRestPlan, mSeqList]
  exact rp_seq_mc (rp_writeTbls_mc (by omega) _ fun p hp v hv =>
      lt_of_lt_of_le (rp_tblSpec_vals_lt EB p hp v hv) (by omega)) <|
    rp_seq_mc (rp_initDims_mc (by omega) (by omega) (by omega) (by omega)) <|
    rp_seq_mc (rp_initPtrs_mc (by omega) (by omega) (by omega)) <|
    rp_seq_mc (rp_writeHdr_mc EB _ _ _ _ (by omega) hs1 hbS hbE hmD hmA) <|
    rp_seq_mc (rp_buildAArr_mc (by omega) (by omega)) <|
    rp_seq_mc (rp_buildNdArcs_mc (by omega)) <|
    rp_seq_mc (rp_buildSupArcs_mc (by omega) (by omega))
      (rp_buildVerts_mc (by omega) (by omega) (by omega) (by omega))

/-! #### Part 2b inner helper execution proofs -/

namespace RestPlanAux

lemma rp_fillSlotList_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) {dstP firstVal tblP b0 b1 : ℕ}
    (h82 : wm 82 = dstP) (h83 : wm 83 = firstVal) (h84 : wm 84 = tblP)
    (h251 : wm 251 = b0) (h252 : wm 252 = b1)
    (hT300 : 300 ≤ tblP) (hTle : tblP + 4 ≤ dstP) (hDw : dstP + 9 < 2 ^ w)
    (hb : ∀ r < 4, b0 + wm (tblP + r) < 2 ^ w ∧ b1 + wm (tblP + r) < 2 ^ w) :
    rpRun w R A u Dc restPlanFillSlotList 30 wm
      (fun wm' =>
        wm' dstP = firstVal ∧
        (∀ r < 4, wm' (dstP + 1 + r) = b0 + wm (tblP + r) ∧
          wm' (dstP + 5 + r) = b1 + wm (tblP + r)) ∧
        (∀ x, 32 ≤ x → ¬ (x = 80 ∨ x = 81 ∨ (94 ≤ x ∧ x ≤ 96)) →
          (x < dstP ∨ dstP + 9 ≤ x) → wm' x = wm x)) := by
  have h512 := rp_512 hw
  dsimp only [restPlanFillSlotList, mSeqList]
  refine rp_seq hw hwm (k1 := 1) (k2 := 29) le_rfl
    (rp_s_v_v hw hwm 82 83 (by decide) (by decide) h82 h83) fun w0 hw0 ⟨v0, f0⟩ => ?_
  let body := mSeqList
    [ hAssign 94 (eLoad (eAdd (eV 84) (eV 80))),
      hAssign 95 (eAdd (eV 251) (eV 94)),
      hAssign 96 (eAdd (eV 82) (eV 80)),
      hStore (eAdd (eV 96) (eC 1)) (eV 95),
      hAssign 95 (eAdd (eV 252) (eV 94)),
      hStore (eAdd (eV 96) (eC 5)) (eV 95) ]
  have hNso : body.NoStoreOut = true := by
    dsimp only [body, mSeqList]
    repeat' first
      | with_reducible apply rp_seq_nso
      | exact hAssign_noStoreOut _ _
      | exact hStore_noStoreOut _ _
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k w' =>
    w' dstP = firstVal ∧
    (∀ r < k, w' (dstP + 1 + r) = b0 + wm (tblP + r) ∧
      w' (dstP + 5 + r) = b1 + wm (tblP + r)) ∧
    (∀ x, 32 ≤ x → ¬ (x = 80 ∨ x = 81 ∨ (94 ≤ x ∧ x ≤ 96)) →
      (x < dstP ∨ dstP + 9 ≤ x) → w' x = wm x)
  refine rp_for_c hw hw0 80 81 4 (by decide) (by decide) (by decide) (by omega) body hNso 6
    Inv ?_ ?_ ?_
  · intro k u1 u2 heq ⟨h0, hA, hF⟩
    refine ⟨(heq _ (by omega) (by omega) (by omega)).symm.trans h0, fun r hr => ?_,
      fun x hx hsc hrg => (heq x hx (by omega) (by omega)).symm.trans (hF x hx hsc hrg)⟩
    exact ⟨(heq _ (by omega) (by omega) (by omega)).symm.trans (hA r hr).1,
      (heq _ (by omega) (by omega) (by omega)).symm.trans (hA r hr).2⟩
  · exact ⟨v0, fun _ hr => absurd hr (Nat.not_lt_zero _),
      fun x hx _ hrg => f0 x hx (by omega)⟩
  · intro r wr hr hwr hrj hrb ⟨h0r, hAr, hFr⟩
    have hw82 : wr 82 = dstP := (hFr 82 (by decide) (by omega) (Or.inl (by omega))).trans h82
    have hw84 : wr 84 = tblP := (hFr 84 (by decide) (by omega) (Or.inl (by omega))).trans h84
    have hw251 : wr 251 = b0 := (hFr 251 (by decide) (by omega) (Or.inl (by omega))).trans h251
    have hw252 : wr 252 = b1 := (hFr 252 (by decide) (by omega) (Or.inl (by omega))).trans h252
    have hei : wr (tblP + r) = wm (tblP + r) := hFr _ (by omega) (by omega) (Or.inl (by omega))
    obtain ⟨hb0, hb1⟩ := hb r hr
    dsimp only [body, mSeqList]
    refine rp_seq hw hwr (k1 := 1) (k2 := 5) le_rfl
      (rp_a_load_add_v hw hwr 94 84 80 (by decide) (by decide) hw84 hrj (by omega) (by omega) hei)
      fun u1 hu1 ⟨t1, g1⟩ => ?_
    refine rp_seq hw hu1 (k1 := 1) (k2 := 4) le_rfl
      (rp_a_add_v hw hu1 95 251 94 (by decide) (by decide)
        ((g1 251 (by decide) (by decide)).trans hw251) t1 hb0) fun u2 hu2 ⟨t2, g2⟩ => ?_
    refine rp_seq hw hu2 (k1 := 1) (k2 := 3) le_rfl
      (rp_a_add_v hw hu2 96 82 80 (by decide) (by decide)
        (show u2 82 = dstP by simp [g2, g1, hw82])
        (show u2 80 = r by simp [g2, g1, hrj]) (by omega)) fun u3 hu3 ⟨t3, g3⟩ => ?_
    refine rp_seq hw hu3 (k1 := 1) (k2 := 2) le_rfl
      (rp_s_add_c_v hw hu3 96 1 95 (by decide) (by decide) t3
        ((g3 95 (by decide) (by decide)).trans t2) (by omega)) fun u4 hu4 ⟨t4, g4⟩ => ?_
    refine rp_seq hw hu4 (k1 := 1) (k2 := 1) le_rfl
      (rp_a_add_v hw hu4 95 252 94 (by decide) (by decide)
        (show u4 252 = b1 by rw [g4 _ (by decide) (by omega)]; simp [g3, g2, g1, hw252])
        (show u4 94 = wm (tblP + r) by rw [g4 _ (by decide) (by omega)]; simp [g3, g2, t1]) hb1)
      fun u5 hu5 ⟨t5, g5⟩ => ?_
    refine rp_mono (rp_s_add_c_v hw hu5 96 5 95 (by decide) (by decide)
      (show u5 96 = dstP + r by rw [g5 _ (by decide) (by decide), g4 _ (by decide) (by omega), t3])
      t5 (by omega)) le_rfl ?_
    intro u6 _ ⟨t6, g6⟩
    have hfr : ∀ x, 32 ≤ x → ¬ (94 ≤ x ∧ x ≤ 96) → x ≠ dstP + r + 1 → x ≠ dstP + r + 5 →
        u6 x = wr x := fun x hx hsc h1 h2 => by
      rw [g6 x hx h2, g5 x hx (by omega), g4 x hx h1, g3 x hx (by omega),
        g2 x hx (by omega), g1 x hx (by omega)]
    refine ⟨(hfr 80 (by decide) (by omega) (by omega) (by omega)).trans hrj,
      (hfr 81 (by decide) (by omega) (by omega) (by omega)).trans hrb,
      (hfr dstP (by omega) (by omega) (by omega) (by omega)).trans h0r,
      fun r' hr' => ?_, fun x hx hsc hrg =>
        (hfr x hx (by omega) (by omega) (by omega)).trans (hFr x hx hsc hrg)⟩
    by_cases heq : r' = r
    · subst heq
      refine ⟨?_, by rwa [show dstP + 5 + r' = dstP + r' + 5 by omega]⟩
      rw [show dstP + 1 + r' = dstP + r' + 1 by omega, g6 _ (by omega) (by omega),
        g5 _ (by omega) (by omega), t4]
    · exact ⟨(hfr _ (by omega) (by omega) (by omega) (by omega)).trans (hAr r' (by omega)).1,
        (hfr _ (by omega) (by omega) (by omega) (by omega)).trans (hAr r' (by omega)).2⟩

lemma rp_fillDemMap_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) {D dstP arcBase arcStride acc0 aTblP : ℕ}
    (f : Fin D → ℕ)
    (h82 : wm 82 = dstP) (h83 : wm 83 = arcBase) (h84 : wm 84 = arcStride)
    (h93 : wm 93 = acc0) (h229 : wm 229 = aTblP)
    (hDw : D < 2 ^ w) (hSh : arcStride < 2 ^ (w - 1))
    (hAT300 : 300 ≤ aTblP) (hD300 : 300 ≤ dstP) (hDstW : dstP + 2 * D < 2 ^ w)
    (hArc : ∀ k < D, aTblP + 3 * (arcBase + k * arcStride) + 3 ≤ dstP)
    (hf : ∀ k : Fin D, wm (aTblP + 3 * (arcBase + k.val * arcStride) + 2) = f k)
    (hSum : acc0 + ∑ k : Fin D, f k < 2 ^ w) :
    rpRun w R A u Dc (restPlanFillDemMap D) (1 + D * 8) wm
      (fun wm' =>
        wm' 93 = acc0 + ∑ k : Fin D, f k ∧
        (∀ k < D, wm' (dstP + 2 * k) = 1 ∧ wm' (dstP + 2 * k + 1) = acc0 + finPrefixTake f k) ∧
        (∀ x, 32 ≤ x → ¬ (x = 80 ∨ x = 81 ∨ (93 ≤ x ∧ x ≤ 97)) →
          (x < dstP ∨ dstP + 2 * D ≤ x) → wm' x = wm x)) := by
  have h512 := rp_512 hw
  have h2h : 2 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  have h3h : 3 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  let body := mSeqList
    [ hAssign 94 (eAdd (eV 83) (eMul (eV 80) (eV 84))),
      hAssign 95 (eAdd (eV 229) (eMul (eV 94) (eC 3))),
      hAssign 96 (eLoad (eAdd (eV 95) (eC 2))),
      hAssign 97 (eAdd (eV 82) (eMul (eV 80) (eC 2))),
      restPlanStoreRow 97 0 [.inr 1, .inl 93],
      hAssign 93 (eAdd (eV 93) (eV 96)) ]
  have hNso : body.NoStoreOut = true := by
    dsimp only [body, mSeqList]
    repeat' first
      | with_reducible apply rp_seq_nso
      | exact hAssign_noStoreOut _ _
      | exact rp_storeRow_nso _ _ _
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k w' =>
    w' 93 = acc0 + finPrefixTake f k ∧
    (∀ j < k, w' (dstP + 2 * j) = 1 ∧ w' (dstP + 2 * j + 1) = acc0 + finPrefixTake f j) ∧
    (∀ x, 32 ≤ x → ¬ (x = 80 ∨ x = 81 ∨ (93 ≤ x ∧ x ≤ 97)) →
      (x < dstP ∨ dstP + 2 * k ≤ x) → w' x = wm x)
  refine rp_mono (rp_for_c hw hwm 80 81 D (by decide) (by decide) (by decide) hDw body hNso 7
    Inv ?_ ?_ ?_) le_rfl (fun _ _ ⟨ha, hA, hF⟩ => ⟨by rwa [finPrefixTake_full] at ha, hA, hF⟩)
  · intro k u1 u2 heq ⟨ha, hA, hF⟩
    refine ⟨(heq 93 (by decide) (by decide) (by decide)).symm.trans ha, fun j hj => ?_,
      fun x hx hsc hrg => (heq x hx (by omega) (by omega)).symm.trans (hF x hx hsc hrg)⟩
    exact ⟨(heq _ (by omega) (by omega) (by omega)).symm.trans (hA j hj).1,
      (heq _ (by omega) (by omega) (by omega)).symm.trans (hA j hj).2⟩
  · exact ⟨by rw [finPrefixTake_zero, Nat.add_zero]; exact h93,
      fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro k wk hk hwk hkj hkb ⟨hak, hAk, hFk⟩
    have hA_le := hArc k hk
    have hw82 : wk 82 = dstP := (hFk 82 (by decide) (by omega) (Or.inl (by omega))).trans h82
    have hw83 : wk 83 = arcBase := (hFk 83 (by decide) (by omega) (Or.inl (by omega))).trans h83
    have hw84 : wk 84 = arcStride := (hFk 84 (by decide) (by omega) (Or.inl (by omega))).trans h84
    have hw229 : wk 229 = aTblP := (hFk 229 (by decide) (by omega) (Or.inl (by omega))).trans h229
    have hstep_le : finPrefixTake f k + f ⟨k, hk⟩ ≤ ∑ j : Fin D, f j := by
      rw [← finPrefixTake_succ f hk]; exact rp_finPrefixTake_le f (k + 1)
    dsimp only [body, mSeqList]
    refine rp_seq hw hwk (k1 := 1) (k2 := 6) le_rfl
      (rp_a_add_mul_v hw hwk 94 83 80 84 (by decide) (by decide) (by decide)
        hw83 hkj hw84 hSh (by omega)) fun u1 hu1 ⟨t1, g1⟩ => ?_
    refine rp_seq hw hu1 (k1 := 1) (k2 := 5) le_rfl
      (rp_a_add_mul_c hw hu1 95 229 94 3 (by decide) (by decide)
        ((g1 229 (by decide) (by decide)).trans hw229) t1 h3h (by omega)) fun u2 hu2 ⟨t2, g2⟩ => ?_
    rw [Nat.mul_comm (arcBase + k * arcStride) 3] at t2
    refine rp_seq hw hu2 (k1 := 1) (k2 := 4) le_rfl
      (rp_a_load_add_c hw hu2 96 95 2 (by decide) t2 (by omega) (by omega)
        (show u2 (aTblP + 3 * (arcBase + k * arcStride) + 2) = f ⟨k, hk⟩ by
          rw [g2 _ (by omega) (by omega), g1 _ (by omega) (by omega),
            hFk _ (by omega) (by omega) (Or.inl (by omega))]; exact hf ⟨k, hk⟩))
      fun u3 hu3 ⟨t3, g3⟩ => ?_
    refine rp_seq hw hu3 (k1 := 1) (k2 := 3) le_rfl
      (rp_a_add_mul_c hw hu3 97 82 80 2 (by decide) (by decide)
        (show u3 82 = dstP by simp [g3, g2, g1, hw82])
        (show u3 80 = k by simp [g3, g2, g1, hkj]) h2h (by omega)) fun u4 hu4 ⟨t4, g4⟩ => ?_
    rw [Nat.mul_comm k 2] at t4
    refine rp_seq hw hu4 (k1 := 2) (k2 := 1) le_rfl
      (rp_storeRow_run hw 97 (by decide) [.inr 1, .inl 93] 0 (dstP + 2 * k) u4 hu4 t4
        (by omega) (by simp; omega) rfl (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> first | exact trivial | (dsimp only; omega)))
      fun u5 hu5 ⟨hv5, g5⟩ => ?_
    have h93_4 : u4 93 = acc0 + finPrefixTake f k := by simp [g4, g3, g2, g1, hak]
    refine rp_mono (rp_a_add_v hw hu5 93 93 96 (by decide) (by decide)
      ((g5 93 (by decide) (Or.inl (by omega))).trans h93_4)
      (show u5 96 = f ⟨k, hk⟩ by
        rw [g5 96 (by decide) (Or.inl (by omega)), g4 96 (by decide) (by decide), t3])
      (by omega)) le_rfl ?_
    intro u6 _ ⟨t6, g6⟩
    have hfr : ∀ x, 32 ≤ x → ¬ (93 ≤ x ∧ x ≤ 97) → (x < dstP + 2 * k ∨ dstP + 2 * k + 2 ≤ x) →
        u6 x = wk x := fun x hx hsc hrg => by
      rw [g6 x hx (by omega), g5 x hx (by simp; omega), g4 x hx (by omega), g3 x hx (by omega),
        g2 x hx (by omega), g1 x hx (by omega)]
    have h0 := hv5 0 (by decide); have h1 := hv5 1 (by decide)
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ, rpAtomVal] at h0 h1
    refine ⟨(hfr 80 (by decide) (by omega) (Or.inl (by omega))).trans hkj,
      (hfr 81 (by decide) (by omega) (Or.inl (by omega))).trans hkb,
      by rw [t6, finPrefixTake_succ f hk, Nat.add_assoc],
      fun j hj => ?_, fun x hx hsc hrg =>
        (hfr x hx (by omega) (by omega)).trans (hFk x hx hsc (by omega))⟩
    by_cases heq : j = k
    · subst heq
      exact ⟨(g6 _ (by omega) (by omega)).trans h0,
        (g6 _ (by omega) (by omega)).trans (h1.trans h93_4)⟩
    · exact ⟨(hfr _ (by omega) (by omega) (Or.inl (by omega))).trans (hAk j (by omega)).1,
        (hfr _ (by omega) (by omega) (Or.inl (by omega))).trans (hAk j (by omega)).2⟩

lemma rp_fillDemSlices_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) {D dstP tblP mapP arcBase arcStride acc0 aTblP : ℕ}
    (idx : Fin D → Fin D) (f : Fin D → ℕ)
    (h82 : wm 82 = dstP) (h83 : wm 83 = tblP) (h84 : wm 84 = mapP)
    (h85 : wm 85 = arcBase) (h86 : wm 86 = arcStride) (h93 : wm 93 = acc0)
    (h229 : wm 229 = aTblP)
    (hDw : D < 2 ^ w) (hSh : arcStride < 2 ^ (w - 1))
    (hT300 : 300 ≤ tblP) (hTle : tblP + D ≤ dstP)
    (hM300 : 300 ≤ mapP) (hMle : mapP + 2 * D ≤ dstP)
    (hAT300 : 300 ≤ aTblP) (hDstW : dstP + 3 * D < 2 ^ w)
    (hIdx : ∀ k : Fin D, wm (tblP + k.val) = (idx k).val)
    (hArc : ∀ h < D, aTblP + 3 * (arcBase + h * arcStride) + 3 ≤ dstP)
    (hf : ∀ k : Fin D, wm (aTblP + 3 * (arcBase + (idx k).val * arcStride) + 2) = f k)
    (hSum : acc0 + ∑ k : Fin D, f k < 2 ^ w) :
    rpRun w R A u Dc (restPlanFillDemSlices D) (1 + D * 12) wm
      (fun wm' =>
        wm' 93 = acc0 + ∑ k : Fin D, f k ∧
        (∀ k : Fin D,
          wm' (dstP + 3 * k.val) = acc0 + finPrefixTake f k.val ∧
          wm' (dstP + 3 * k.val + 1) = wm (mapP + 2 * (idx k).val + 1) ∧
          wm' (dstP + 3 * k.val + 2) = f k) ∧
        (∀ x, 32 ≤ x → ¬ (x = 80 ∨ x = 81 ∨ (93 ≤ x ∧ x ≤ 99)) →
          (x < dstP ∨ dstP + 3 * D ≤ x) → wm' x = wm x)) := by
  have h512 := rp_512 hw
  have h2h : 2 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  have h3h : 3 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  let body := mSeqList
    [ hAssign 94 (eLoad (eAdd (eV 83) (eV 80))),
      hAssign 95 (eAdd (eV 84) (eMul (eV 94) (eC 2))),
      hAssign 96 (eLoad (eAdd (eV 95) (eC 1))),
      hAssign 97 (eAdd (eV 85) (eMul (eV 94) (eV 86))),
      hAssign 98 (eAdd (eV 229) (eMul (eV 97) (eC 3))),
      hAssign 97 (eLoad (eAdd (eV 98) (eC 2))),
      hAssign 99 (eAdd (eV 82) (eMul (eV 80) (eC 3))),
      restPlanStoreRow 99 0 [.inl 93, .inl 96, .inl 97],
      hAssign 93 (eAdd (eV 93) (eV 97)) ]
  have hNso : body.NoStoreOut = true := by
    dsimp only [body, mSeqList]
    repeat' first
      | with_reducible apply rp_seq_nso
      | exact hAssign_noStoreOut _ _
      | exact rp_storeRow_nso _ _ _
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k w' =>
    w' 93 = acc0 + finPrefixTake f k ∧
    (∀ j : Fin D, j.val < k →
      w' (dstP + 3 * j.val) = acc0 + finPrefixTake f j.val ∧
      w' (dstP + 3 * j.val + 1) = wm (mapP + 2 * (idx j).val + 1) ∧
      w' (dstP + 3 * j.val + 2) = f j) ∧
    (∀ x, 32 ≤ x → ¬ (x = 80 ∨ x = 81 ∨ (93 ≤ x ∧ x ≤ 99)) →
      (x < dstP ∨ dstP + 3 * k ≤ x) → w' x = wm x)
  refine rp_mono (rp_for_c hw hwm 80 81 D (by decide) (by decide) (by decide) hDw body hNso 11
    Inv ?_ ?_ ?_) le_rfl (fun _ _ ⟨ha, hA, hF⟩ =>
      ⟨by rwa [finPrefixTake_full] at ha, fun k => hA k k.isLt, hF⟩)
  · intro k u1 u2 heq ⟨ha, hA, hF⟩
    refine ⟨(heq 93 (by decide) (by decide) (by decide)).symm.trans ha, fun j hj => ?_,
      fun x hx hsc hrg => (heq x hx (by omega) (by omega)).symm.trans (hF x hx hsc hrg)⟩
    exact ⟨(heq _ (by omega) (by omega) (by omega)).symm.trans (hA j hj).1,
      (heq _ (by omega) (by omega) (by omega)).symm.trans (hA j hj).2.1,
      (heq _ (by omega) (by omega) (by omega)).symm.trans (hA j hj).2.2⟩
  · exact ⟨by rw [finPrefixTake_zero, Nat.add_zero]; exact h93,
      fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro k wk hk hwk hkj hkb ⟨hak, hAk, hFk⟩
    set kf : Fin D := ⟨k, hk⟩
    set hv := (idx kf).val
    have hhv : hv < D := (idx kf).isLt
    have hA_le := hArc hv hhv
    have hw82 : wk 82 = dstP := (hFk 82 (by decide) (by omega) (Or.inl (by omega))).trans h82
    have hw83 : wk 83 = tblP := (hFk 83 (by decide) (by omega) (Or.inl (by omega))).trans h83
    have hw84 : wk 84 = mapP := (hFk 84 (by decide) (by omega) (Or.inl (by omega))).trans h84
    have hw85 : wk 85 = arcBase := (hFk 85 (by decide) (by omega) (Or.inl (by omega))).trans h85
    have hw86 : wk 86 = arcStride := (hFk 86 (by decide) (by omega) (Or.inl (by omega))).trans h86
    have hw229 : wk 229 = aTblP := (hFk 229 (by decide) (by omega) (Or.inl (by omega))).trans h229
    have hstep_le : finPrefixTake f k + f kf ≤ ∑ j : Fin D, f j := by
      rw [← finPrefixTake_succ f hk]; exact rp_finPrefixTake_le f (k + 1)
    dsimp only [body, mSeqList]
    refine rp_seq hw hwk (k1 := 1) (k2 := 10) le_rfl
      (rp_a_load_add_v hw hwk 94 83 80 (by decide) (by decide) hw83 hkj (by omega) (by omega)
        ((hFk _ (by omega) (by omega) (Or.inl (by omega))).trans (hIdx kf)))
      fun u1 hu1 ⟨t1, g1⟩ => ?_
    refine rp_seq hw hu1 (k1 := 1) (k2 := 9) le_rfl
      (rp_a_add_mul_c hw hu1 95 84 94 2 (by decide) (by decide)
        ((g1 84 (by decide) (by decide)).trans hw84) t1 h2h (by omega)) fun u2 hu2 ⟨t2, g2⟩ => ?_
    rw [Nat.mul_comm hv 2] at t2
    refine rp_seq hw hu2 (k1 := 1) (k2 := 8) le_rfl
      (rp_a_load_add_c hw hu2 96 95 1 (by decide) t2 (by omega) (by omega)
        (show u2 (mapP + 2 * hv + 1) = wm (mapP + 2 * hv + 1) by
          rw [g2 _ (by omega) (by omega), g1 _ (by omega) (by omega)]
          exact hFk _ (by omega) (by omega) (Or.inl (by omega))))
      fun u3 hu3 ⟨t3, g3⟩ => ?_
    refine rp_seq hw hu3 (k1 := 1) (k2 := 7) le_rfl
      (rp_a_add_mul_v hw hu3 97 85 94 86 (by decide) (by decide) (by decide)
        (show u3 85 = arcBase by simp [g3, g2, g1, hw85])
        (show u3 94 = hv by simp [g3, g2, t1, hv])
        (show u3 86 = arcStride by simp [g3, g2, g1, hw86]) hSh (by omega))
      fun u4 hu4 ⟨t4, g4⟩ => ?_
    refine rp_seq hw hu4 (k1 := 1) (k2 := 6) le_rfl
      (rp_a_add_mul_c hw hu4 98 229 97 3 (by decide) (by decide)
        (show u4 229 = aTblP by simp [g4, g3, g2, g1, hw229]) t4 h3h (by omega))
      fun u5 hu5 ⟨t5, g5⟩ => ?_
    rw [Nat.mul_comm (arcBase + hv * arcStride) 3] at t5
    refine rp_seq hw hu5 (k1 := 1) (k2 := 5) le_rfl
      (rp_a_load_add_c hw hu5 97 98 2 (by decide) t5 (by omega) (by omega)
        (show u5 (aTblP + 3 * (arcBase + hv * arcStride) + 2) = f kf by
          rw [g5 _ (by omega) (by omega), g4 _ (by omega) (by omega), g3 _ (by omega) (by omega),
            g2 _ (by omega) (by omega), g1 _ (by omega) (by omega),
            hFk _ (by omega) (by omega) (Or.inl (by omega))]; exact hf kf))
      fun u6 hu6 ⟨t6, g6⟩ => ?_
    refine rp_seq hw hu6 (k1 := 1) (k2 := 4) le_rfl
      (rp_a_add_mul_c hw hu6 99 82 80 3 (by decide) (by decide)
        (show u6 82 = dstP by simp [g6, g5, g4, g3, g2, g1, hw82])
        (show u6 80 = k by simp [g6, g5, g4, g3, g2, g1, hkj]) h3h (by omega))
      fun u7 hu7 ⟨t7, g7⟩ => ?_
    rw [Nat.mul_comm k 3] at t7
    refine rp_seq hw hu7 (k1 := 3) (k2 := 1) le_rfl
      (rp_storeRow_run hw 99 (by decide) [.inl 93, .inl 96, .inl 97] 0 (dstP + 3 * k) u7 hu7 t7
        (by omega) (by simp; omega) rfl (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> trivial))
      fun u8 hu8 ⟨hv8, g8⟩ => ?_
    have h93_7 : u7 93 = acc0 + finPrefixTake f k := by simp [g7, g6, g5, g4, g3, g2, g1, hak]
    have h96_7 : u7 96 = wm (mapP + 2 * hv + 1) := by simp [g7, g6, g5, g4, t3]
    have h97_7 : u7 97 = f kf := (g7 97 (by decide) (by decide)).trans t6
    refine rp_mono (rp_a_add_v hw hu8 93 93 97 (by decide) (by decide)
      ((g8 93 (by decide) (Or.inl (by omega))).trans h93_7)
      ((g8 97 (by decide) (Or.inl (by omega))).trans h97_7) (by omega)) le_rfl ?_
    intro u9 _ ⟨t9, g9⟩
    have hfr : ∀ x, 32 ≤ x → ¬ (93 ≤ x ∧ x ≤ 99) → (x < dstP + 3 * k ∨ dstP + 3 * k + 3 ≤ x) →
        u9 x = wk x := fun x hx hsc hrg => by
      rw [g9 x hx (by omega), g8 x hx (by simp; omega), g7 x hx (by omega), g6 x hx (by omega),
        g5 x hx (by omega), g4 x hx (by omega), g3 x hx (by omega), g2 x hx (by omega),
        g1 x hx (by omega)]
    have h0 := hv8 0 (by decide); have h1 := hv8 1 (by decide); have h2 := hv8 2 (by decide)
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ, rpAtomVal] at h0 h1 h2
    refine ⟨(hfr 80 (by decide) (by omega) (Or.inl (by omega))).trans hkj,
      (hfr 81 (by decide) (by omega) (Or.inl (by omega))).trans hkb,
      by rw [t9, finPrefixTake_succ f hk, Nat.add_assoc],
      fun j hj => ?_, fun x hx hsc hrg =>
        (hfr x hx (by omega) (by omega)).trans (hFk x hx hsc (by omega))⟩
    by_cases heq : j.val = k
    · have hjf : j = kf := Fin.ext heq
      subst hjf
      exact ⟨(g9 _ (by omega) (by omega)).trans (h0.trans h93_7),
        (g9 _ (by omega) (by omega)).trans (h1.trans h96_7),
        (g9 _ (by omega) (by omega)).trans (h2.trans h97_7)⟩
    · exact ⟨(hfr _ (by omega) (by omega) (Or.inl (by omega))).trans (hAk j (by omega)).1,
        (hfr _ (by omega) (by omega) (Or.inl (by omega))).trans (hAk j (by omega)).2.1,
        (hfr _ (by omega) (by omega) (Or.inl (by omega))).trans (hAk j (by omega)).2.2⟩

lemma rp_fillSupSegs_run {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (hwm : ∀ x, wm x < 2 ^ w) {tag dstP tblP supBase : ℕ}
    (h82 : wm 82 = dstP) (h83 : wm 83 = tblP) (h92 : wm 92 = supBase)
    (htag : tag < 2 ^ w) (hT300 : 300 ≤ tblP) (hTle : tblP + 4 ≤ dstP)
    (hDstW : dstP + 12 < 2 ^ w) (hSB : ∀ k < 4, supBase + wm (tblP + k) < 2 ^ w) :
    rpRun w R A u Dc (restPlanFillSupSegs tag) 29 wm
      (fun wm' =>
        (∀ k < 4,
          wm' (dstP + 3 * k) = wm (tblP + k) ∧
          wm' (dstP + 3 * k + 1) = supBase + wm (tblP + k) ∧
          wm' (dstP + 3 * k + 2) = tag) ∧
        (∀ x, 32 ≤ x → ¬ (x = 80 ∨ x = 81 ∨ (94 ≤ x ∧ x ≤ 96)) →
          (x < dstP ∨ dstP + 12 ≤ x) → wm' x = wm x)) := by
  have h512 := rp_512 hw
  have h3h : 3 < 2 ^ (w - 1) := rp_lt_half hw (by omega)
  let body := mSeqList
    [ hAssign 94 (eLoad (eAdd (eV 83) (eV 80))),
      hAssign 95 (eAdd (eV 92) (eV 94)),
      hAssign 96 (eAdd (eV 82) (eMul (eV 80) (eC 3))),
      restPlanStoreRow 96 0 [.inl 94, .inl 95, .inr tag] ]
  have hNso : body.NoStoreOut = true := by
    dsimp only [body, mSeqList]
    repeat' first
      | with_reducible apply rp_seq_nso
      | exact hAssign_noStoreOut _ _
      | exact rp_storeRow_nso _ _ _
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k w' =>
    (∀ j < k, w' (dstP + 3 * j) = wm (tblP + j) ∧
      w' (dstP + 3 * j + 1) = supBase + wm (tblP + j) ∧
      w' (dstP + 3 * j + 2) = tag) ∧
    (∀ x, 32 ≤ x → ¬ (x = 80 ∨ x = 81 ∨ (94 ≤ x ∧ x ≤ 96)) →
      (x < dstP ∨ dstP + 3 * k ≤ x) → w' x = wm x)
  refine rp_for_c hw hwm 80 81 4 (by decide) (by decide) (by decide) (by omega) body hNso 6
    Inv ?_ ?_ ?_
  · intro k u1 u2 heq ⟨hA, hF⟩
    refine ⟨fun j hj => ?_, fun x hx hsc hrg =>
      (heq x hx (by omega) (by omega)).symm.trans (hF x hx hsc hrg)⟩
    exact ⟨(heq _ (by omega) (by omega) (by omega)).symm.trans (hA j hj).1,
      (heq _ (by omega) (by omega) (by omega)).symm.trans (hA j hj).2.1,
      (heq _ (by omega) (by omega) (by omega)).symm.trans (hA j hj).2.2⟩
  · exact ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro k wk hk hwk hkj hkb ⟨hAk, hFk⟩
    have hw82 : wk 82 = dstP := (hFk 82 (by decide) (by omega) (Or.inl (by omega))).trans h82
    have hw83 : wk 83 = tblP := (hFk 83 (by decide) (by omega) (Or.inl (by omega))).trans h83
    have hw92 : wk 92 = supBase := (hFk 92 (by decide) (by omega) (Or.inl (by omega))).trans h92
    dsimp only [body, mSeqList]
    refine rp_seq hw hwk (k1 := 1) (k2 := 5) le_rfl
      (rp_a_load_add_v hw hwk 94 83 80 (by decide) (by decide) hw83 hkj (by omega) (by omega)
        (hFk _ (by omega) (by omega) (Or.inl (by omega)))) fun u1 hu1 ⟨t1, g1⟩ => ?_
    refine rp_seq hw hu1 (k1 := 1) (k2 := 4) le_rfl
      (rp_a_add_v hw hu1 95 92 94 (by decide) (by decide)
        ((g1 92 (by decide) (by decide)).trans hw92) t1 (hSB k hk)) fun u2 hu2 ⟨t2, g2⟩ => ?_
    refine rp_seq hw hu2 (k1 := 1) (k2 := 3) le_rfl
      (rp_a_add_mul_c hw hu2 96 82 80 3 (by decide) (by decide)
        (show u2 82 = dstP by simp [g2, g1, hw82])
        (show u2 80 = k by simp [g2, g1, hkj]) h3h (by omega)) fun u3 hu3 ⟨t3, g3⟩ => ?_
    rw [Nat.mul_comm k 3] at t3
    refine rp_mono (rp_storeRow_run hw 96 (by decide) [.inl 94, .inl 95, .inr tag] 0
      (dstP + 3 * k) u3 hu3 t3 (by omega) (by simp; omega) rfl (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> trivial)) le_rfl ?_
    intro u4 _ ⟨hv4, g4⟩
    have hfr : ∀ x, 32 ≤ x → ¬ (94 ≤ x ∧ x ≤ 96) → (x < dstP + 3 * k ∨ dstP + 3 * k + 3 ≤ x) →
        u4 x = wk x := fun x hx hsc hrg => by
      rw [g4 x hx (by simp; omega), g3 x hx (by omega), g2 x hx (by omega), g1 x hx (by omega)]
    have h0 := hv4 0 (by simp); have h1 := hv4 1 (by simp); have h2 := hv4 2 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ, rpAtomVal] at h0 h1 h2
    refine ⟨(hfr 80 (by decide) (by omega) (Or.inl (by omega))).trans hkj,
      (hfr 81 (by decide) (by omega) (Or.inl (by omega))).trans hkb,
      fun j hj => ?_, fun x hx hsc hrg =>
        (hfr x hx (by omega) (by omega)).trans (hFk x hx hsc (by omega))⟩
    by_cases heq : j = k
    · subst heq
      exact ⟨by simpa [g3, g2, t1] using h0, by simpa [g3, t2] using h1, h2⟩
    · exact ⟨(hfr _ (by omega) (by omega) (Or.inl (by omega))).trans (hAk j (by omega)).1,
        (hfr _ (by omega) (by omega) (Or.inl (by omega))).trans (hAk j (by omega)).2.1,
        (hfr _ (by omega) (by omega) (Or.inl (by omega))).trans (hAk j (by omega)).2.2⟩

end RestPlanAux

end RestPlanVertDefs

end Superlinear.CompressionBridge
