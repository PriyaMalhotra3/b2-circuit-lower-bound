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

public import Superlinear.CompressionBridge.CompressionDiagCanonEquiv

/-!
# Compression-to-Diag `SubstPlanMem` Layout and Choice Decoding (`§4B.3b.3a`, Plan Defs)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! #### §4B.3b.3a: `hBuildSubst` (`flatStep_subst` Compiler and Rejection) -/

def dvSubstWdArr : ℕ := 294
def dvSubstProgArr : ℕ := 295
def dvSubstLocPtr : ℕ := 296
def dvSubstCurOff : ℕ := 297
def dvSubstSitePtr : ℕ := 298
def dvSubstCopLen : ℕ := 299

/-- Bijection `Fin (m * n) ≃ Fin m × Fin n` without requiring `0 < n`. -/
def substMulEquiv (m n : ℕ) : Fin (m * n) ≃ Fin m × Fin n where
  toFun k :=
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
      subst h; rw [Nat.mul_zero] at k; exact Fin.elim0 k
    (⟨k.val / n, Nat.div_lt_of_lt_mul (k.isLt.trans_eq (Nat.mul_comm m n))⟩,
      ⟨k.val % n, Nat.mod_lt _ hn⟩)
  invFun p :=
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => absurd p.2.isLt (by subst h; simp)
    ⟨p.1.val * n + p.2.val, by
      calc p.1.val * n + p.2.val < p.1.val * n + n := Nat.add_lt_add_left p.2.isLt _
        _ = (p.1.val + 1) * n := by ring
        _ ≤ m * n := Nat.mul_le_mul_right n p.1.isLt⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    exact Nat.div_add_mod' k.val n
  right_inv p := by
    rcases p with ⟨a, b⟩
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => absurd b.isLt (by subst h; simp)
    ext
    · dsimp only
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    · dsimp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.isLt]

lemma substMulEquiv_symm_val (m n : ℕ) (a : Fin m) (b : Fin n) :
    ((substMulEquiv m n).symm (a, b)).val = a.val * n + b.val := rfl

/-- Canonical static arc equivalence `Fin (numND + numΓ * nE) ≃ P.NonDem ⊕ (Σ γ, N.E)`. -/
noncomputable def substArcEquiv {sh : FGShape} {L : LocalRealization}
    {P : FGState.DemandPlacement sh.dummy L}
    {Γ : Type} {N : WireNetworkSpec} {numND numΓ : ℕ}
    (cND : Fin numND ≃ P.NonDem) (cΓ : Fin numΓ ≃ Γ) :
    Fin (numND + numΓ * Fintype.card N.E) ≃ P.NonDem ⊕ (Σ _ : Γ, N.E) :=
  (finSumFinEquiv (m := numND) (n := numΓ * Fintype.card N.E)).symm.trans
    (Equiv.sumCongr cND
      ((substMulEquiv numΓ (Fintype.card N.E)).trans
        ((Equiv.prodCongr cΓ (eIdx N).symm).trans (Equiv.sigmaEquivProd Γ N.E).symm)))

lemma substArcEquiv_symm_inl {sh : FGShape} {L : LocalRealization}
    {P : FGState.DemandPlacement sh.dummy L}
    {Γ : Type} {N : WireNetworkSpec} {numND numΓ : ℕ}
    (cND : Fin numND ≃ P.NonDem) (cΓ : Fin numΓ ≃ Γ) (e : P.NonDem) :
    ((substArcEquiv (N := N) cND cΓ).symm (.inl e)).val = (cND.symm e).val := by
  simp [substArcEquiv, finSumFinEquiv]

lemma substArcEquiv_symm_inr {sh : FGShape} {L : LocalRealization}
    {P : FGState.DemandPlacement sh.dummy L}
    {Γ : Type} {N : WireNetworkSpec} {numND numΓ : ℕ}
    (cND : Fin numND ≃ P.NonDem) (cΓ : Fin numΓ ≃ Γ) (γ : Γ) (e : N.E) :
    ((substArcEquiv (N := N) cND cΓ).symm (.inr ⟨γ, e⟩)).val =
      numND + (cΓ.symm γ).val * Fintype.card N.E + (eIdx N e).val := by
  simp only [substArcEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
    Sum.map_inr, Equiv.symm_symm, Equiv.prodCongr_symm, Equiv.sigmaEquivProd_apply,
    Equiv.prodCongr_apply, Prod.map_apply]
  change numND + ((cΓ.symm γ).val * Fintype.card N.E + (eIdx N e).val) = _
  exact (Nat.add_assoc _ _ _).symm

noncomputable def s1FrameSize (N : WireNetworkSpec) {H' : ℝ} {T : RatS1Template N H'}
    (P : SymS1Params T) : ℕ :=
  s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E + 7 * s1MaxOps N P + s1MaxArgWords N P

/-- Static memory layout invariant for `flatStep_subst` plan at `planPtr`. -/
structure SubstPlanMem (wm : ℕ → ℕ) (planPtr planEnd : ℕ)
    {N : WireNetworkSpec} {H' : ℝ} (S_rn : ExactRatNormSpec N H')
    (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ)
    (a : (γ : Γ) → N.I → ℕ)
    {sh : FGShape} (S : CanonSlots sh)
    (P : FGState.DemandPlacement sh.dummy
      (familyLocal fun γ => (E.R (a γ)).toOuterWireRealization))
    (supOut : ∀ p, List {e : Σ _ : Γ, N.E // P.site ⟨e.1, N.supSrc e.2⟩ = p})
    (supOut_nd : ∀ p, (supOut p).Nodup) (supOut_mem : ∀ p e, e ∈ supOut p)
    (supIn : ∀ p, List {e : Σ _ : Γ, N.E // P.site ⟨e.1, N.supDst e.2⟩ = p})
    (supIn_nd : ∀ p, (supIn p).Nodup) (supIn_mem : ∀ p e, e ∈ supIn p)
    (demU : ∀ p, List {i : Σ _ : Γ, N.I // P.site ⟨i.1, N.demSrc i.2⟩ = p})
    (demU_nd : ∀ p, (demU p).Nodup) (demU_mem : ∀ p i, i ∈ demU p)
    (demW : ∀ p, List {i : Σ _ : Γ, N.I // P.site ⟨i.1, N.demDst i.2⟩ = p})
    (demW_nd : ∀ p, (demW p).Nodup) (demW_mem : ∀ p i, i ∈ demW p)
    (sites : ∀ p, List {v : Σ _ : Γ, N.V // P.site v = p})
    {numV numA numND : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cND : Fin numND ≃ P.NonDem)
    (bBitsS bBitsE maxDeg maxArgs : ℕ) : Prop where
  hdr_numV : wm planPtr = numV
  hdr_numG : wm (planPtr + 1) = numΓ
  hdr_numND : wm (planPtr + 2) = numND
  hdr_bS : wm (planPtr + 3) = bBitsS
  hdr_bE : wm (planPtr + 4) = bBitsE
  hdr_s1Sz : wm (planPtr + 5) = s1FrameSize N E.P
  hdr_maxDeg : wm (planPtr + 6) = maxDeg
  hdr_maxArgs : wm (planPtr + 7) = maxArgs
  range_hdr : 300 ≤ planPtr ∧ planPtr + 12 ≤ planEnd
  range_aArr : 300 ≤ wm (planPtr + 8) ∧
    wm (planPtr + 8) + numΓ * Fintype.card N.I ≤ planEnd
  range_ndArcs : 300 ≤ wm (planPtr + 9) ∧ wm (planPtr + 9) + 3 * numND ≤ planEnd
  range_supArcs : 300 ≤ wm (planPtr + 10) ∧
    wm (planPtr + 10) + 2 * (numΓ * Fintype.card N.E) ≤ planEnd
  range_vertHdr : 300 ≤ wm (planPtr + 11) ∧ wm (planPtr + 11) + 9 * numV ≤ planEnd
  aArr_eq : ∀ (γ : Fin numΓ) (i : Fin (Fintype.card N.I)),
    wm (wm (planPtr + 8) + γ.val * Fintype.card N.I + i.val) = a (cΓ γ) ((iIdx N).symm i)
  ndArcs_eq : ∀ k : Fin numND,
    let e := (cND k).1
    let r := wm (planPtr + 9) + 3 * k.val
    wm r = (cV.symm (sh.src e)).val ∧
    wm (r + 1) = (cV.symm (sh.dst e)).val ∧
    wm (r + 2) = (cA.symm e).val
  supArcs_eq : ∀ (γ : Fin numΓ) (e : Fin (Fintype.card N.E)),
    let γ₀ := cΓ γ
    let e₀ := (eIdx N).symm e
    let r := wm (planPtr + 10) + 2 * (γ.val * Fintype.card N.E + e.val)
    wm r = (cV.symm (P.site ⟨γ₀, N.supSrc e₀⟩)).val ∧
    wm (r + 1) = (cV.symm (P.site ⟨γ₀, N.supDst e₀⟩)).val
  vert_ok : ∀ wIdx : Fin numV,
    let L := familyLocal fun γ => (E.R (a γ)).toOuterWireRealization
    let p := cV wIdx
    let cA' := substArcEquiv (N := N) cND cΓ
    let row := wm (planPtr + 11) + 9 * wIdx.val
    let outSlotsL :=
      (substNonDemOutList S P p).map (fun e => cA'.symm (.inl e.1)) ++
      (supOut p).map (fun e => cA'.symm (.inr e.1))
    let inSlotsL :=
      (substNonDemInList S P p).map (fun e => cA'.symm (.inl e.1)) ++
      (supIn p).map (fun e => cA'.symm (.inr e.1))
    let uW_p := ∑ k : Fin (demU p).length, L.a ((demU p)[k.val]'k.isLt).1
    let wW_p := ∑ k : Fin (demW p).length, L.a ((demW p)[k.val]'k.isLt).1
    let uEquiv := listMemEquiv (demU p) (demU_nd p) (demU_mem p)
    let wEquiv := listMemEquiv (demW p) (demW_nd p) (demW_mem p)
    let uRel : {i : L.I // P.site (L.demSrc i) = p} → ℕ := fun i =>
      finPrefixOff (fun k : Fin (demU p).length => L.a ((demU p)[k.val]'k.isLt).1)
        (uEquiv.symm i)
    let wRel : {i : L.I // P.site (L.demDst i) = p} → ℕ := fun i =>
      uW_p + finPrefixOff (fun k : Fin (demW p).length => L.a ((demW p)[k.val]'k.isLt).1)
        (wEquiv.symm i)
    wm row = outSlotsL.length ∧
    300 ≤ wm (row + 1) ∧ wm (row + 1) + outSlotsL.length ≤ planEnd ∧
    (∀ j : Fin outSlotsL.length, wm (wm (row + 1) + j.val) = outSlotsL[j.val].val) ∧
    wm (row + 2) = inSlotsL.length ∧
    300 ≤ wm (row + 3) ∧ wm (row + 3) + inSlotsL.length ≤ planEnd ∧
    (∀ j : Fin inSlotsL.length, wm (wm (row + 3) + j.val) = inSlotsL[j.val].val) ∧
    wm (row + 4) = uW_p + wW_p ∧
    wm (row + 5) = (sites p).length ∧
    300 ≤ wm (row + 6) ∧ wm (row + 6) + 7 * (sites p).length ≤ planEnd ∧
    (∀ sIdx : Fin (sites p).length,
      let v := (sites p)[sIdx.val]'sIdx.isLt
      let γ := v.1.1; let v₀ := v.1.2
      let sRow := wm (row + 6) + 7 * sIdx.val
      let demSrcTgt : N.I → ℕ := fun i =>
        if h : N.demSrc i = v₀ then
          uRel ⟨⟨γ, i⟩, (congrArg P.site (congrArg (Sigma.mk γ) h)).trans v.2⟩
        else 0
      let demDstTgt : N.I → ℕ := fun i =>
        if h : N.demDst i = v₀ then
          wRel ⟨⟨γ, i⟩, (congrArg P.site (congrArg (Sigma.mk γ) h)).trans v.2⟩
        else 0
      let b1 := segTotal (a γ) (incDemSrc N v₀)
      let b2 := b1 + segTotal (a γ) (incDemDst N v₀)
      let demSlices :=
        segSliceMap 0 (a γ) demSrcTgt (incDemSrc N v₀) ++
        segSliceMap b1 (a γ) demDstTgt (incDemDst N v₀)
      let supSegList :=
        (incSupSrc N v₀).map (fun e =>
          ((eIdx N e).val, (cA'.symm (.inr ⟨γ, e⟩)).val, 0)) ++
        (incSupDst N v₀).map (fun e =>
          ((eIdx N e).val, (cA'.symm (.inr ⟨γ, e⟩)).val, 1))
      wm sRow = (cΓ.symm γ).val ∧
      wm (sRow + 1) = (Fintype.equivFin N.V v₀).val ∧
      wm (sRow + 2) = demSlices.length ∧
      300 ≤ wm (sRow + 3) ∧ wm (sRow + 3) + 3 * demSlices.length ≤ planEnd ∧
      (∀ k : Fin demSlices.length,
        let s := demSlices[k.val]'k.isLt
        let q := wm (sRow + 3) + 3 * k.val
        wm q = s.srcOff ∧ wm (q + 1) = s.dstOff ∧ wm (q + 2) = s.len) ∧
      wm (sRow + 4) = supSegList.length ∧
      300 ≤ wm (sRow + 5) ∧ wm (sRow + 5) + 3 * supSegList.length ≤ planEnd ∧
      (∀ k : Fin supSegList.length,
        let t := supSegList[k.val]'k.isLt
        let q := wm (sRow + 5) + 3 * k.val
        wm q = t.1 ∧ wm (q + 1) = t.2.1 ∧ wm (q + 2) = t.2.2) ∧
      wm (sRow + 6) = b2) ∧
    300 ≤ wm (row + 7) ∧ wm (row + 7) + 2 * S.outDeg p ≤ planEnd ∧
    (∀ j : Fin (S.outDeg p),
      let e := S.outSlots p j
      let q := wm (row + 7) + 2 * j.val
      if h : ∃ i : L.I, P.arcOf i = e.1 then
        let i := h.choose
        let hsite : P.site (L.demSrc i) = p :=
          (P.site_demSrc i).trans (by change sh.src (P.arcOf i) = p; rw [h.choose_spec]; exact e.2)
        wm q = 1 ∧ wm (q + 1) = uRel ⟨i, hsite⟩
      else
        wm q = 0 ∧ wm (q + 1) = (cA'.symm (.inl ⟨e.1, h⟩)).val) ∧
    300 ≤ wm (row + 8) ∧ wm (row + 8) + 2 * S.inDeg p ≤ planEnd ∧
    (∀ j : Fin (S.inDeg p),
      let e := S.inSlots p j
      let q := wm (row + 8) + 2 * j.val
      if h : ∃ i : L.I, P.arcOf i = e.1 then
        let i := h.choose
        let hsite : P.site (L.demDst i) = p :=
          (P.site_demDst i).trans (by change sh.dst (P.arcOf i) = p; rw [h.choose_spec]; exact e.2)
        wm q = 1 ∧ wm (q + 1) = wRel ⟨i, hsite⟩
      else
        wm q = 0 ∧ wm (q + 1) = (cA'.symm (.inl ⟨e.1, h⟩)).val)

def decodeLEBits (wm : ℕ → ℕ) (ptr len : ℕ) : ℕ :=
  ∑ j : Fin len, wm (ptr + j.val) * 2 ^ j.val

def decodeSubstChoice (wm : ℕ → ℕ) (cp bBitsS bBitsE nE : ℕ) (γ : ℕ) :
    ℕ × (Fin nE → ℕ) :=
  let base := cp + γ * (bBitsS + nE * bBitsE)
  (decodeLEBits wm base bBitsS, fun e => decodeLEBits wm (base + bBitsS + e.val * bBitsE) bBitsE)

/-! ##### Shared `mergeExtArcList` and `mergeExtArcEquiv` -/

noncomputable def mergeExtArcList {numA : ℕ} (ps pd : Fin numA → ℕ) :
    ℕ → List (Fin numA)
  | 0 => []
  | m + 1 =>
    if h : m < numA then
      if ps ⟨m, h⟩ ≠ pd ⟨m, h⟩ then mergeExtArcList ps pd m ++ [⟨m, h⟩]
      else mergeExtArcList ps pd m
    else mergeExtArcList ps pd m

lemma mergeExtArcList_length_le {numA : ℕ} (ps pd : Fin numA → ℕ) :
    ∀ m, (mergeExtArcList ps pd m).length ≤ m
  | 0 => le_rfl
  | m + 1 => by
    dsimp only [mergeExtArcList]
    have ih := mergeExtArcList_length_le ps pd m
    by_cases h : m < numA
    · rw [dif_pos h]
      by_cases hne : ps ⟨m, h⟩ ≠ pd ⟨m, h⟩
      · rw [if_pos hne, List.length_append, List.length_singleton]; omega
      · rw [if_neg hne]; omega
    · rw [dif_neg h]; omega

lemma mergeExtArcList_mem_iff {numA : ℕ} (ps pd : Fin numA → ℕ) :
    ∀ m, m ≤ numA → ∀ e : Fin numA,
      e ∈ mergeExtArcList ps pd m ↔ e.val < m ∧ ps e ≠ pd e
  | 0, _, e => by simp [mergeExtArcList]
  | m + 1, hm, e => by
    dsimp only [mergeExtArcList]
    have hlt_m : m < numA := by omega
    rw [dif_pos hlt_m]
    by_cases hne : ps ⟨m, hlt_m⟩ ≠ pd ⟨m, hlt_m⟩
    · rw [if_pos hne, List.mem_append, List.mem_singleton,
        mergeExtArcList_mem_iff ps pd m (by omega)]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨by omega, h2⟩
        · exact ⟨Nat.lt_succ_self m, hne⟩
      · rintro ⟨h1, h2⟩
        by_cases hlt : e.val < m
        · exact Or.inl ⟨hlt, h2⟩
        · exact Or.inr (Fin.ext (by dsimp only; omega))
    · rw [if_neg hne, mergeExtArcList_mem_iff ps pd m (by omega)]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        have hne_m : e.val ≠ m := fun heq => hne (by
          have : e = ⟨m, hlt_m⟩ := Fin.ext heq
          rwa [← this])
        exact ⟨by omega, h2⟩

lemma mergeExtArcList_nodup {numA : ℕ} (ps pd : Fin numA → ℕ) :
    ∀ m, m ≤ numA → (mergeExtArcList ps pd m).Nodup
  | 0, _ => List.nodup_nil
  | m + 1, hm => by
    dsimp only [mergeExtArcList]
    have hlt_m : m < numA := by omega
    rw [dif_pos hlt_m]
    by_cases hne : ps ⟨m, hlt_m⟩ ≠ pd ⟨m, hlt_m⟩
    · rw [if_pos hne]
      refine List.nodup_append.mpr ⟨mergeExtArcList_nodup ps pd m (by omega),
        List.nodup_singleton _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      have hlt' := ((mergeExtArcList_mem_iff ps pd m (by omega) a).mp ha).1
      intro heq; rw [heq] at hlt'; exact Nat.lt_irrefl m hlt'
    · rw [if_neg hne]; exact mergeExtArcList_nodup ps pd m (by omega)

noncomputable def mergeExtArcEquiv {sh : FGShape} {P' : Type} [Fintype P']
    [DecidableEq P'] {numA numW : ℕ} (cA : Fin numA ≃ sh.Arc) (cW : Fin numW ≃ P')
    (π : sh.Pos → P') :
    Fin (mergeExtArcList
      (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
      (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length ≃
      (sh.mergeShape π).Arc :=
  let psFn : Fin numA → ℕ := fun e => (cW.symm (π (sh.src (cA e)))).val
  let pdFn : Fin numA → ℕ := fun e => (cW.symm (π (sh.dst (cA e)))).val
  let extL := mergeExtArcList psFn pdFn numA
  let hnd : extL.Nodup := mergeExtArcList_nodup psFn pdFn numA le_rfl
  let eL : Fin extL.length ≃ {e : Fin numA // psFn e ≠ pdFn e} :=
    { toFun := fun i => ⟨extL[i.val]'i.isLt,
        ((mergeExtArcList_mem_iff psFn pdFn numA le_rfl _).mp (List.getElem_mem i.isLt)).2⟩
      invFun := fun e => ⟨extL.idxOf e.1, List.idxOf_lt_length_iff.mpr
        ((mergeExtArcList_mem_iff psFn pdFn numA le_rfl e.1).mpr ⟨e.1.isLt, e.2⟩)⟩
      left_inv := fun i => by
        apply Fin.ext
        dsimp only
        have hm : extL.idxOf (extL[i.val]'i.isLt) < extL.length :=
          List.idxOf_lt_length_iff.mpr (List.getElem_mem i.isLt)
        exact (List.Nodup.getElem_inj_iff hnd).mp (List.getElem_idxOf hm)
      right_inv := fun e => Subtype.ext (List.getElem_idxOf
        (List.idxOf_lt_length_iff.mpr
          ((mergeExtArcList_mem_iff psFn pdFn numA le_rfl e.1).mpr ⟨e.1.isLt, e.2⟩))) }
  let eS : {e : Fin numA // psFn e ≠ pdFn e} ≃ (sh.mergeShape π).Arc :=
    Equiv.subtypeEquiv cA (fun e => by
      dsimp only [psFn, pdFn, FGShape.mergeShape]
      constructor
      · intro hne heq; apply hne; rw [heq]
      · intro hne heq; apply hne
        exact cW.symm.injective (Fin.ext heq))
  eL.trans eS

lemma mergeExtArcEquiv_apply_symm {sh : FGShape} {P' : Type} [Fintype P']
    [DecidableEq P'] {numA numW : ℕ} (cA : Fin numA ≃ sh.Arc) (cW : Fin numW ≃ P')
    (π : sh.Pos → P') (idx : Fin (mergeExtArcList
      (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
      (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length) :
    cA ((mergeExtArcList
      (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
      (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA)[idx.val]'idx.isLt) =
      (mergeExtArcEquiv cA cW π idx).1 := rfl

lemma mergeExtArcEquiv_symm_eq {sh : FGShape} {P' : Type} [Fintype P'] [DecidableEq P']
    {numA numW : ℕ} (cA : Fin numA ≃ sh.Arc) (cW : Fin numW ≃ P') (π : sh.Pos → P')
    (e : Fin numA) (hne : π (sh.src (cA e)) ≠ π (sh.dst (cA e))) :
    let psFn : Fin numA → ℕ := fun e' => (cW.symm (π (sh.src (cA e')))).val
    let pdFn : Fin numA → ℕ := fun e' => (cW.symm (π (sh.dst (cA e')))).val
    (mergeExtArcList psFn pdFn numA)[((mergeExtArcEquiv cA cW π).symm ⟨cA e, hne⟩).val]'
      (Fin.isLt _) = e := by
  intro psFn pdFn
  have h1 := congrArg Subtype.val
    ((mergeExtArcEquiv cA cW π).apply_symm_apply ⟨cA e, hne⟩)
  rw [← mergeExtArcEquiv_apply_symm cA cW π] at h1
  exact cA.injective h1

end MemStmtDiag

end Superlinear.CompressionBridge
