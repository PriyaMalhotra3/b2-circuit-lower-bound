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

public import Superlinear.CompressionBridge.LaneSymSteps
public import Superlinear.CompressionBridge.SymTemplateKernels

/-!
# Slice-Wired Local Data for Family Realization Substitutions (`compression.md §8`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Segmented `SliceMap` builder (`segSliceMap`) -/

section SegSliceMap

/-- Piecewise-contiguous `SliceMap` mapping consecutive blocks of `ls` from
`[base, base + segTotal w ls)` to `[dst x, dst x + w x)`. -/
def segSliceMap {α : Type*} (base : ℕ) (w : α → ℕ) (dst : α → ℕ) : List α → SliceMap
  | [] => []
  | x :: xs => ⟨base, dst x, w x⟩ :: segSliceMap (base + w x) w dst xs

theorem segSliceMap_length {α : Type*} (base : ℕ) (w : α → ℕ) (dst : α → ℕ) :
    ∀ ls : List α, (segSliceMap base w dst ls).length = ls.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (segSliceMap_length _ w dst xs)

theorem segSliceMap_srcGe {α : Type*} (w : α → ℕ) (dst : α → ℕ) :
    ∀ (base : ℕ) (ls : List α) {s : Slice}, s ∈ segSliceMap base w dst ls → base ≤ s.srcOff
  | _, [], _, hs => by simp [segSliceMap] at hs
  | base, x :: xs, s, hs => by
    rcases List.mem_cons.1 hs with rfl | hs
    · exact le_rfl
    · exact (Nat.le_add_right base (w x)).trans (segSliceMap_srcGe w dst (base + w x) xs hs)

theorem segSliceMap_srcLe {α : Type*} (w : α → ℕ) (dst : α → ℕ) :
    ∀ (base : ℕ) (ls : List α) {n : ℕ}, base + segTotal w ls ≤ n →
      (segSliceMap base w dst ls).SrcLe n
  | _, [], _, _, s, hs => by simp [segSliceMap] at hs
  | base, x :: xs, n, hle, s, hs => by
    simp only [segTotal, List.map_cons, List.sum_cons] at hle
    rcases List.mem_cons.1 hs with rfl | hs
    · dsimp only
      omega
    · exact segSliceMap_srcLe w dst (base + w x) xs (by dsimp only [segTotal]; omega) s hs

theorem segSliceMap_dstLe {α : Type*} (w : α → ℕ) (dst : α → ℕ) :
    ∀ (base : ℕ) (ls : List α) {M : ℕ}, (∀ x ∈ ls, dst x + w x ≤ M) →
      (segSliceMap base w dst ls).DstLe M
  | _, [], _, _, s, hs => by simp [segSliceMap] at hs
  | base, x :: xs, M, hM, s, hs => by
    rcases List.mem_cons.1 hs with rfl | hs
    · exact hM x List.mem_cons_self
    · exact segSliceMap_dstLe w dst (base + w x) xs
        (fun y hy => hM y (List.mem_cons_of_mem _ hy)) s hs

theorem segSliceMap_disjoint {α : Type*} (w : α → ℕ) (dst : α → ℕ) :
    ∀ (base : ℕ) (ls : List α), (segSliceMap base w dst ls).Disjoint
  | _, [] => List.Pairwise.nil
  | base, x :: xs => by
    rw [segSliceMap, SliceMap.Disjoint, List.pairwise_cons]
    refine ⟨fun s hs i hi hsi => ?_, segSliceMap_disjoint w dst (base + w x) xs⟩
    have hge := segSliceMap_srcGe w dst (base + w x) xs hs
    have hi2 : i < base + w x := hi.2
    have hs1 : s.srcOff ≤ i := hsi.1
    omega

theorem segSliceMap_covers {α : Type*} (w : α → ℕ) (dst : α → ℕ) :
    ∀ (base : ℕ) (ls : List α) {i : ℕ}, base ≤ i → i < base + segTotal w ls →
      ∃ s ∈ segSliceMap base w dst ls, s.Mem i
  | base, [], i, hi1, hi2 => by simp [segTotal] at hi2; omega
  | base, x :: xs, i, hi1, hi2 => by
    simp only [segTotal, List.map_cons, List.sum_cons] at hi2
    by_cases hlt : i < base + w x
    · exact ⟨⟨base, dst x, w x⟩, List.mem_cons_self, hi1, hlt⟩
    · obtain ⟨s, hs, hsm⟩ := segSliceMap_covers w dst (base + w x) xs (i := i)
        (by omega) (by dsimp only [segTotal]; omega)
      exact ⟨s, List.mem_cons_of_mem _ hs, hsm⟩

theorem segSliceMap_inputMap {α : Type*} (w : α → ℕ) (dst : α → ℕ) (ls : List α)
    {n M : ℕ} (hn : segTotal w ls = n) (hM : ∀ x ∈ ls, dst x + w x ≤ M) :
    (segSliceMap 0 w dst ls).InputMap n M :=
  ⟨segSliceMap_disjoint w dst 0 ls,
   fun _ hi => segSliceMap_covers w dst 0 ls (Nat.zero_le _) (by omega),
   segSliceMap_dstLe w dst 0 ls hM,
   segSliceMap_srcLe w dst 0 ls (by omega)⟩

theorem segSliceMap_mem_slice {α : Type*} [DecidableEq α] (w : α → ℕ) (dst : α → ℕ) :
    ∀ (base : ℕ) (ls : List α) {x : α}, ls.Nodup → x ∈ ls →
      ⟨base + segOff w ls x, dst x, w x⟩ ∈ segSliceMap base w dst ls
  | _, [], _, _, hx => by cases hx
  | base, y :: ys, x, hnod, hx => by
    by_cases hxy : x = y
    · subst hxy
      simp [segOff, segSliceMap]
    · have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left hxy
      have hsub := segSliceMap_mem_slice w dst (base + w y) ys (List.nodup_cons.mp hnod).2 hx'
      simp only [segOff, if_neg hxy, segSliceMap]
      refine List.mem_cons_of_mem _ ?_
      simpa [Nat.add_assoc] using hsub

theorem segSliceMap_mem_apply {α : Type*} [DecidableEq α] (base : ℕ) (w : α → ℕ) (dst : α → ℕ)
    (ls : List α) {x : α} {k : ℕ} (hnod : ls.Nodup) (hx : x ∈ ls) (hk : k < w x) :
    (segSliceMap base w dst ls).apply (base + segOff w ls x + k) = dst x + k := by
  have hmem := segSliceMap_mem_slice w dst base ls hnod hx
  rw [SliceMap.apply_of_mem (segSliceMap_disjoint w dst base ls) hmem
    ⟨by dsimp only; omega, by dsimp only; omega⟩]
  simp only
  omega

end SegSliceMap

/-! ### Segment-offset inversion and `SliceMap` append helpers -/

section Helpers

private theorem exists_mem_segOff_of_lt {α : Type*} [DecidableEq α] (w : α → ℕ) :
    ∀ (ls : List α), ls.Nodup → ∀ {m : ℕ}, m < segTotal w ls →
      ∃ x ∈ ls, ∃ k, ∃ _ : k < w x, m = segOff w ls x + k
  | [], _, m, hm => by simp [segTotal] at hm
  | y :: ys, hnod, m, hm => by
    simp only [segTotal, List.map_cons, List.sum_cons] at hm
    by_cases hlt : m < w y
    · exact ⟨y, List.mem_cons_self, m, hlt, by simp [segOff]⟩
    · have hm' : m - w y < segTotal w ys := by dsimp only [segTotal]; omega
      have hnod' := List.nodup_cons.mp hnod
      obtain ⟨x, hx, k, hk, heq⟩ := exists_mem_segOff_of_lt w ys hnod'.2 hm'
      have hxy : x ≠ y := fun h => hnod'.1 (h ▸ hx)
      refine ⟨x, List.mem_cons_of_mem _ hx, k, hk, ?_⟩
      simp only [segOff, if_neg hxy]
      omega

private theorem disjoint_append {μ₁ μ₂ : SliceMap} (h1 : μ₁.Disjoint) (h2 : μ₂.Disjoint)
    {b : ℕ} (hb1 : μ₁.SrcLe b) (hb2 : ∀ s ∈ μ₂, b ≤ s.srcOff) :
    (μ₁ ++ μ₂).Disjoint := by
  rw [SliceMap.Disjoint, List.pairwise_append]
  refine ⟨h1, h2, fun s₁ hs₁ s₂ hs₂ i hi1 hi2 => ?_⟩
  have hlt := hb1 s₁ hs₁
  have hge := hb2 s₂ hs₂
  have := hi1.2
  have := hi2.1
  omega

private theorem srcLe_append {μ₁ μ₂ : SliceMap} {n₁ n₂ : ℕ}
    (h1 : μ₁.SrcLe n₁) (h2 : μ₂.SrcLe n₂) (hle : n₁ ≤ n₂) : (μ₁ ++ μ₂).SrcLe n₂ := by
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · exact (h1 s hs).trans hle
  · exact h2 s hs

private theorem dstLe_append {μ₁ μ₂ : SliceMap} {M : ℕ}
    (h1 : μ₁.DstLe M) (h2 : μ₂.DstLe M) : (μ₁ ++ μ₂).DstLe M := by
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · exact h1 s hs
  · exact h2 s hs

private theorem covers_append {μ₁ μ₂ : SliceMap} {a b c : ℕ}
    (h1 : ∀ i, a ≤ i → i < b → ∃ s ∈ μ₁, s.Mem i)
    (h2 : ∀ i, b ≤ i → i < c → ∃ s ∈ μ₂, s.Mem i) :
    ∀ i, a ≤ i → i < c → ∃ s ∈ μ₁ ++ μ₂, s.Mem i := by
  intro i ha hc
  by_cases hi : i < b
  · obtain ⟨s, hs, hsm⟩ := h1 i ha hi
    exact ⟨s, List.mem_append_left _ hs, hsm⟩
  · obtain ⟨s, hs, hsm⟩ := h2 i (by omega) hc
    exact ⟨s, List.mem_append_right _ hs, hsm⟩

private theorem sum_map_le_length_mul {α : Type*} (f : α → ℕ) (M : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ M) → (l.map f).sum ≤ l.length * M
  | [], _ => by simp
  | a :: l, hl => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hl a List.mem_cons_self
    have h2 := sum_map_le_length_mul f M l (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    rw [Nat.add_mul, Nat.one_mul, add_comm (l.length * M)]
    exact Nat.add_le_add h1 h2

end Helpers

/-! ### Slice-wired substitution for a family of `SymOuterWireRealization`s -/

section SubstFamily

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ] {N : Γ → WireNetworkSpec}
  {a : (γ : Γ) → (N γ).I → ℕ} {H' C₀ : ℝ} {Csym : ℕ}
  {lib : List TermCircuit} {trie : List PrefixTrieNode}
  (Rs : ∀ γ, SymOuterWireRealization (N γ) (a γ) H' C₀ Csym lib trie)

/-- Target offset in `(new bits, local demand bits)` for a `demSrc` wire `i` at site `v`. -/
noncomputable def demSrcTarget (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (p : sh.Pos)
    (v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p})
    (i : (N v.1.1).I) : ℕ :=
  if h : (N v.1.1).demSrc i = v.1.2 then
    SymWiredLocalData.substUOff sh P ι p ⟨⟨v.1.1, i⟩,
      (congrArg P.site (congrArg (Sigma.mk v.1.1) h)).trans v.2⟩
  else 0

/-- Target offset in `(new bits, local demand bits)` for a `demDst` wire `i` at site `v`. -/
noncomputable def demDstTarget (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (p : sh.Pos)
    (v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p})
    (i : (N v.1.1).I) : ℕ :=
  if h : (N v.1.1).demDst i = v.1.2 then
    SymWiredLocalData.substWOff sh P ι p ⟨⟨v.1.1, i⟩,
      (congrArg P.site (congrArg (Sigma.mk v.1.1) h)).trans v.2⟩
  else 0

/-- Target offset in `(new bits, local demand bits)` for a `supSrc` wire `e` at site `v`. -/
noncomputable def supSrcTarget (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (p : sh.Pos)
    (v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p})
    (e : (N v.1.1).E) : ℕ :=
  if h : (N v.1.1).supSrc e = v.1.2 then
    (sh.substShape P ι).outOff p ⟨Sum.inr ⟨v.1.1, e⟩,
      (congrArg P.site (congrArg (Sigma.mk v.1.1) h)).trans v.2⟩
  else 0

/-- Target offset in `(new bits, local demand bits)` for a `supDst` wire `e` at site `v`. -/
noncomputable def supDstTarget (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (p : sh.Pos)
    (v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p})
    (e : (N v.1.1).E) : ℕ :=
  if h : (N v.1.1).supDst e = v.1.2 then
    (sh.substShape P ι).inOff p ⟨Sum.inr ⟨v.1.1, e⟩,
      (congrArg P.site (congrArg (Sigma.mk v.1.1) h)).trans v.2⟩
  else 0

/-- Slice map wiring the incident vector of `(Rs v.1.1).Kprog (ι v.1.1).1 v.1.2` into
`(new bits at p, local demand bits at p)`. -/
noncomputable def substFamilySlice (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (p : sh.Pos)
    (v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p}) :
    SliceMap :=
  let γ := v.1.1
  let v₀ := v.1.2
  let wdγ : (N γ).E → ℕ := fun e => (ι γ).1.1 + (ι γ).1.2 e
  let b₁ := segTotal (a γ) (incDemSrc (N γ) v₀)
  let b₂ := b₁ + segTotal (a γ) (incDemDst (N γ) v₀)
  let b₃ := b₂ + segTotal wdγ (incSupSrc (N γ) v₀)
  segSliceMap 0 (a γ) (demSrcTarget Rs sh P ι p v) (incDemSrc (N γ) v₀) ++
  segSliceMap b₁ (a γ) (demDstTarget Rs sh P ι p v) (incDemDst (N γ) v₀) ++
  segSliceMap b₂ wdγ (supSrcTarget Rs sh P ι p v) (incSupSrc (N γ) v₀) ++
  segSliceMap b₃ wdγ (supDstTarget Rs sh P ι p v) (incSupDst (N γ) v₀)

theorem substFamilySlice_length_le (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (p : sh.Pos)
    (v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p}) :
    (substFamilySlice Rs sh P ι p v).length ≤
      2 * (Fintype.card (N v.1.1).I + Fintype.card (N v.1.1).E) := by
  unfold substFamilySlice
  simp only [List.length_append, segSliceMap_length]
  have hlenI : ∀ ls : List (N v.1.1).I, ls.Nodup → ls.length ≤ Fintype.card (N v.1.1).I :=
    fun ls h => (ls.toFinset_card_of_nodup h).symm.le.trans (Finset.card_le_univ _)
  have hlenE : ∀ ls : List (N v.1.1).E, ls.Nodup → ls.length ≤ Fintype.card (N v.1.1).E :=
    fun ls h => (ls.toFinset_card_of_nodup h).symm.le.trans (Finset.card_le_univ _)
  have h1 := hlenI _ (incDemSrc_nodup (N v.1.1) v.1.2)
  have h2 := hlenI _ (incDemDst_nodup (N v.1.1) v.1.2)
  have h3 := hlenE _ (incSupSrc_nodup (N v.1.1) v.1.2)
  have h4 := hlenE _ (incSupDst_nodup (N v.1.1) v.1.2)
  omega

theorem substFamilySlice_inputMap (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (p : sh.Pos)
    (v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p}) :
    (substFamilySlice Rs sh P ι p v).InputMap
      (incNumIn (N v.1.1) (a v.1.1) (ι v.1.1).1 v.1.2)
      ((sh.substShape P ι).nBits p + SymWiredLocalData.substTau sh P p) := by
  let γ := v.1.1
  let v₀ := v.1.2
  let b₁ := segTotal (a γ) (incDemSrc (N γ) v₀)
  let b₂ := b₁ + segTotal (a γ) (incDemDst (N γ) v₀)
  let b₃ := b₂ + segTotal (fun e => (ι γ).1.1 + (ι γ).1.2 e) (incSupSrc (N γ) v₀)
  let n := incNumIn (N γ) (a γ) (ι γ).1 v₀
  let M := (sh.substShape P ι).nBits p + SymWiredLocalData.substTau sh P p
  let μ₁ := segSliceMap 0 (a γ) (demSrcTarget Rs sh P ι p v) (incDemSrc (N γ) v₀)
  let μ₂ := segSliceMap b₁ (a γ) (demDstTarget Rs sh P ι p v) (incDemDst (N γ) v₀)
  let μ₃ := segSliceMap b₂ (fun e => (ι γ).1.1 + (ι γ).1.2 e) (supSrcTarget Rs sh P ι p v)
    (incSupSrc (N γ) v₀)
  let μ₄ := segSliceMap b₃ (fun e => (ι γ).1.1 + (ι γ).1.2 e) (supDstTarget Rs sh P ι p v)
    (incSupDst (N γ) v₀)
  have hs1 : μ₁.SrcLe b₁ := segSliceMap_srcLe _ _ 0 _ (by omega)
  have hs2 : μ₂.SrcLe b₂ := segSliceMap_srcLe _ _ b₁ _ le_rfl
  have hs3 : μ₃.SrcLe b₃ := segSliceMap_srcLe _ _ b₂ _ le_rfl
  have hs4 : μ₄.SrcLe n := segSliceMap_srcLe _ _ b₃ _ (le_of_eq rfl)
  have h12 : (μ₁ ++ μ₂).Disjoint := disjoint_append
    (segSliceMap_disjoint _ _ 0 _) (segSliceMap_disjoint _ _ b₁ _)
    hs1 (fun _ hs => segSliceMap_srcGe _ _ b₁ _ hs)
  have h123 : (μ₁ ++ μ₂ ++ μ₃).Disjoint := disjoint_append h12
    (segSliceMap_disjoint _ _ b₂ _)
    (srcLe_append hs1 hs2 (Nat.le_add_right _ _))
    (fun _ hs => segSliceMap_srcGe _ _ b₂ _ hs)
  have hdisj : (substFamilySlice Rs sh P ι p v).Disjoint := disjoint_append h123
    (segSliceMap_disjoint _ _ b₃ _)
    (srcLe_append (srcLe_append hs1 hs2 (Nat.le_add_right _ _)) hs3 (Nat.le_add_right _ _))
    (fun _ hs => segSliceMap_srcGe _ _ b₃ _ hs)
  have hn : n = b₃ + segTotal (fun e => (ι γ).1.1 + (ι γ).1.2 e) (incSupDst (N γ) v₀) := rfl
  have hcov : (substFamilySlice Rs sh P ι p v).Covers n := fun i hi =>
    covers_append
      (covers_append
        (covers_append
          (fun j ha hb => segSliceMap_covers (a γ) _ 0 _ (i := j) ha
            (by dsimp only [b₁, γ, v₀] at hb ⊢; omega))
          (fun j ha hb => segSliceMap_covers (a γ) _ b₁ _ (i := j) ha hb))
        (fun j ha hb => segSliceMap_covers _ _ b₂ _ (i := j) ha hb))
      (fun j ha hb => segSliceMap_covers _ _ b₃ _ (i := j) ha hb)
      i (Nat.zero_le _) (hn ▸ hi)
  have hd1 : μ₁.DstLe M := segSliceMap_dstLe _ _ 0 _ fun i hi => by
    have hs := (mem_incDemSrc (N γ) v₀ i).1 hi
    rw [demSrcTarget, dif_pos hs]
    exact SymWiredLocalData.substUOff_add_le sh P ι p _
  have hd2 : μ₂.DstLe M := segSliceMap_dstLe _ _ b₁ _ fun i hi => by
    have hs := (mem_incDemDst (N γ) v₀ i).1 hi
    rw [demDstTarget, dif_pos hs]
    exact SymWiredLocalData.substWOff_add_le sh P ι p _
  have hd3 : μ₃.DstLe M := segSliceMap_dstLe _ _ b₂ _ fun e he => by
    have hs := (mem_incSupSrc (N γ) v₀ e).1 he
    rw [supSrcTarget, dif_pos hs]
    let e' : {a : (sh.substShape P ι).Arc // (sh.substShape P ι).src a = p} :=
      ⟨Sum.inr ⟨γ, e⟩, (congrArg P.site (congrArg (Sigma.mk γ) hs)).trans v.2⟩
    have ho := (sh.substShape P ι).outOff_add_le p e'
    have hbd : (sh.substShape P ι).b e'.1 = (ι γ).1.1 + (ι γ).1.2 e := rfl
    rw [hbd] at ho
    have ho' : (sh.substShape P ι).outOff p e' + ((ι γ).1.1 + (ι γ).1.2 e) ≤
        (sh.substShape P ι).nBits p := ho.trans (Nat.le_add_right _ _)
    exact ho'.trans (Nat.le_add_right _ _)
  have hd4 : μ₄.DstLe M := segSliceMap_dstLe _ _ b₃ _ fun e he => by
    have hs := (mem_incSupDst (N γ) v₀ e).1 he
    rw [supDstTarget, dif_pos hs]
    let e' : {a : (sh.substShape P ι).Arc // (sh.substShape P ι).dst a = p} :=
      ⟨Sum.inr ⟨γ, e⟩, (congrArg P.site (congrArg (Sigma.mk γ) hs)).trans v.2⟩
    have hi := (sh.substShape P ι).inOff_add_le p e'
    have hbd : (sh.substShape P ι).b e'.1 = (ι γ).1.1 + (ι γ).1.2 e := rfl
    rw [hbd] at hi
    change _ ≤ (sh.substShape P ι).nBits p at hi
    exact hi.trans (Nat.le_add_right _ _)
  have hdst : (substFamilySlice Rs sh P ι p v).DstLe M :=
    dstLe_append (dstLe_append (dstLe_append hd1 hd2) hd3) hd4
  have hsrc : (substFamilySlice Rs sh P ι p v).SrcLe n :=
    srcLe_append
      (srcLe_append (srcLe_append hs1 hs2 (Nat.le_add_right _ _)) hs3 (Nat.le_add_right _ _))
      hs4 (by dsimp only [b₃, b₂, b₁, n, incNumIn]; omega)
  exact ⟨hdisj, hcov, hdst, hsrc⟩

private theorem substFamilySlice_apply_demSrc (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (p : sh.Pos)
    (v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p})
    {i : (N v.1.1).I} (hi : (N v.1.1).demSrc i = v.1.2) {k : ℕ} (hk : k < a v.1.1 i) :
    (substFamilySlice Rs sh P ι p v).apply (demSrcOff (N v.1.1) v.1.2 (a v.1.1) i + k) =
      SymWiredLocalData.substUOff sh P ι p ⟨⟨v.1.1, i⟩,
        (congrArg P.site (congrArg (Sigma.mk v.1.1) hi)).trans v.2⟩ + k := by
  have hm := segSliceMap_mem_slice (a v.1.1) (demSrcTarget Rs sh P ι p v) 0 _
    (incDemSrc_nodup _ _) ((mem_incDemSrc _ _ _).2 hi)
  have hmem : ⟨0 + segOff (a v.1.1) (incDemSrc (N v.1.1) v.1.2) i,
      demSrcTarget Rs sh P ι p v i, a v.1.1 i⟩ ∈ substFamilySlice Rs sh P ι p v :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm))
  have hdisj := (substFamilySlice_inputMap Rs sh P ι p v).1
  rw [SliceMap.apply_of_mem hdisj hmem ⟨by dsimp only [demSrcOff]; omega,
    by dsimp only [demSrcOff]; omega⟩]
  simp only [demSrcTarget, dif_pos hi, demSrcOff, zero_add]
  omega

private theorem substFamilySlice_apply_demDst (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (p : sh.Pos)
    (v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p})
    {i : (N v.1.1).I} (hi : (N v.1.1).demDst i = v.1.2) {k : ℕ} (hk : k < a v.1.1 i) :
    (substFamilySlice Rs sh P ι p v).apply (demDstOff (N v.1.1) v.1.2 (a v.1.1) i + k) =
      SymWiredLocalData.substWOff sh P ι p ⟨⟨v.1.1, i⟩,
        (congrArg P.site (congrArg (Sigma.mk v.1.1) hi)).trans v.2⟩ + k := by
  have hm := segSliceMap_mem_slice (a v.1.1) (demDstTarget Rs sh P ι p v)
    (segTotal (a v.1.1) (incDemSrc (N v.1.1) v.1.2)) _
    (incDemDst_nodup _ _) ((mem_incDemDst _ _ _).2 hi)
  have hmem : ⟨segTotal (a v.1.1) (incDemSrc (N v.1.1) v.1.2) +
      segOff (a v.1.1) (incDemDst (N v.1.1) v.1.2) i,
      demDstTarget Rs sh P ι p v i, a v.1.1 i⟩ ∈ substFamilySlice Rs sh P ι p v :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))
  have hdisj := (substFamilySlice_inputMap Rs sh P ι p v).1
  rw [SliceMap.apply_of_mem hdisj hmem ⟨by dsimp only [demDstOff]; omega,
    by dsimp only [demDstOff]; omega⟩]
  simp only [demDstTarget, dif_pos hi, demDstOff]
  omega

private theorem substFamilySlice_apply_supSrc (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (p : sh.Pos)
    (v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p})
    {e : (N v.1.1).E} (he : (N v.1.1).supSrc e = v.1.2)
    {k : ℕ} (hk : k < (ι v.1.1).1.1 + (ι v.1.1).1.2 e) :
    (substFamilySlice Rs sh P ι p v).apply (supSrcOff (N v.1.1) v.1.2 (a v.1.1) (ι v.1.1).1 e + k) =
      (sh.substShape P ι).outOff p ⟨Sum.inr ⟨v.1.1, e⟩,
        (congrArg P.site (congrArg (Sigma.mk v.1.1) he)).trans v.2⟩ + k := by
  let wdγ : (N v.1.1).E → ℕ := fun e' => (ι v.1.1).1.1 + (ι v.1.1).1.2 e'
  let b₂ := segTotal (a v.1.1) (incDemSrc (N v.1.1) v.1.2) +
    segTotal (a v.1.1) (incDemDst (N v.1.1) v.1.2)
  have hm := segSliceMap_mem_slice wdγ (supSrcTarget Rs sh P ι p v) b₂ _
    (incSupSrc_nodup _ _) ((mem_incSupSrc _ _ _).2 he)
  have hmem : ⟨b₂ + segOff wdγ (incSupSrc (N v.1.1) v.1.2) e,
      supSrcTarget Rs sh P ι p v e, wdγ e⟩ ∈ substFamilySlice Rs sh P ι p v :=
    List.mem_append_left _ (List.mem_append_right _ hm)
  have hdisj := (substFamilySlice_inputMap Rs sh P ι p v).1
  rw [SliceMap.apply_of_mem hdisj hmem ⟨by dsimp only [supSrcOff, b₂, wdγ]; omega,
    by dsimp only [supSrcOff, b₂, wdγ]; omega⟩]
  simp only [supSrcTarget, dif_pos he, supSrcOff, b₂, wdγ]
  omega

private theorem substFamilySlice_apply_supDst (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (p : sh.Pos)
    (v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p})
    {e : (N v.1.1).E} (he : (N v.1.1).supDst e = v.1.2)
    {k : ℕ} (hk : k < (ι v.1.1).1.1 + (ι v.1.1).1.2 e) :
    (substFamilySlice Rs sh P ι p v).apply (supDstOff (N v.1.1) v.1.2 (a v.1.1) (ι v.1.1).1 e + k) =
      (sh.substShape P ι).inOff p ⟨Sum.inr ⟨v.1.1, e⟩,
        (congrArg P.site (congrArg (Sigma.mk v.1.1) he)).trans v.2⟩ + k := by
  let wdγ : (N v.1.1).E → ℕ := fun e' => (ι v.1.1).1.1 + (ι v.1.1).1.2 e'
  let b₃ := segTotal (a v.1.1) (incDemSrc (N v.1.1) v.1.2) +
    segTotal (a v.1.1) (incDemDst (N v.1.1) v.1.2) +
    segTotal wdγ (incSupSrc (N v.1.1) v.1.2)
  have hm := segSliceMap_mem_slice wdγ (supDstTarget Rs sh P ι p v) b₃ _
    (incSupDst_nodup _ _) ((mem_incSupDst _ _ _).2 he)
  have hmem : ⟨b₃ + segOff wdγ (incSupDst (N v.1.1) v.1.2) e,
      supDstTarget Rs sh P ι p v e, wdγ e⟩ ∈ substFamilySlice Rs sh P ι p v :=
    List.mem_append_right _ hm
  have hdisj := (substFamilySlice_inputMap Rs sh P ι p v).1
  rw [SliceMap.apply_of_mem hdisj hmem ⟨by dsimp only [supDstOff, b₃, wdγ]; omega,
    by dsimp only [supDstOff, b₃, wdγ]; omega⟩]
  simp only [supDstTarget, dif_pos he, supDstOff, b₃, wdγ]
  omega

private theorem substFamily_wire (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (p : sh.Pos)
    (v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p})
    (x : (sh.substShape P ι).OutLab p) (y : (sh.substShape P ι).InLab p)
    (t : P.LocU p × P.LocW p)
    (hm : (substFamilySlice Rs sh P ι p v).InputMap
      ((Rs v.1.1).Kprog (ι v.1.1).1 v.1.2).numIn
      ((sh.substShape P ι).nBits p + SymWiredLocalData.substTau sh P p))
    (j : Fin ((Rs v.1.1).Kprog (ι v.1.1).1 v.1.2).numIn) :
    Fin.append ((sh.substShape P ι).enc p (x, y)) (SymWiredLocalData.substEncT sh P p t)
        (hm.toFin j) =
      packIncAssign (N v.1.1) v.1.2 (a v.1.1) (ι v.1.1).1
        (fun i => P.extU p t.1 ⟨v.1.1, i⟩, fun i => P.extW p t.2 ⟨v.1.1, i⟩)
        (fun e => P.supArgs ι p v x y ⟨v.1.1, e⟩)
        (Fin.cast ((Rs v.1.1).Kprog_numIn (ι v.1.1).1 (ι v.1.1).2 v.1.2) j) := by
  let γ := v.1.1
  let v₀ := v.1.2
  let ιγ := (ι γ).1
  let de : DemAssign (N γ) (a γ) :=
    (fun i => P.extU p t.1 ⟨γ, i⟩, fun i => P.extW p t.2 ⟨γ, i⟩)
  let se : SupAssign (N γ) (fun e => ιγ.1 + ιγ.2 e) := fun e => P.supArgs ι p v x y ⟨γ, e⟩
  let b₁ := segTotal (a γ) (incDemSrc (N γ) v₀)
  let b₂ := b₁ + segTotal (a γ) (incDemDst (N γ) v₀)
  let b₃ := b₂ + segTotal (fun e => ιγ.1 + ιγ.2 e) (incSupSrc (N γ) v₀)
  have hjlt : (j : ℕ) < incNumIn (N γ) (a γ) ιγ v₀ := by
    rw [← (Rs γ).Kprog_numIn ιγ (ι γ).2 v₀]
    exact j.isLt
  by_cases h1 : (j : ℕ) < b₁
  · obtain ⟨i, hi, k, hk, heq⟩ := exists_mem_segOff_of_lt (a γ) _ (incDemSrc_nodup _ _) h1
    have hsrc := (mem_incDemSrc (N γ) v₀ i).1 hi
    have hjv : (j : ℕ) = demSrcOff (N γ) v₀ (a γ) i + k := heq
    have hcast : Fin.cast ((Rs γ).Kprog_numIn ιγ (ι γ).2 v₀) j =
        ⟨demSrcOff (N γ) v₀ (a γ) i + k, demSrcOff_lt hsrc hk⟩ := Fin.ext hjv
    rw [hcast, packIncAssign_demSrc de se hsrc hk]
    have hsite : P.site ((familyLocal fun γ => (Rs γ).toOuterWireRealization).demSrc ⟨γ, i⟩) =
        p :=
      (congrArg P.site (congrArg (Sigma.mk γ) hsrc)).trans v.2
    have hle : SymWiredLocalData.substUOff sh P ι p ⟨⟨γ, i⟩, hsite⟩ + a γ i ≤
        (sh.substShape P ι).nBits p + SymWiredLocalData.substTau sh P p :=
      SymWiredLocalData.substUOff_add_le sh P ι p ⟨⟨γ, i⟩, hsite⟩
    have hfin : hm.toFin j = ⟨SymWiredLocalData.substUOff sh P ι p ⟨⟨γ, i⟩, hsite⟩ + k,
        by omega⟩ := by
      apply Fin.ext
      change (substFamilySlice Rs sh P ι p v).apply (j : ℕ) = _
      rw [hjv, substFamilySlice_apply_demSrc Rs sh P ι p v hsrc hk]
    rw [hfin, SymWiredLocalData.append_substEncT_u sh P ι p x y t ⟨⟨γ, i⟩, hsite⟩ ⟨k, hk⟩]
    exact congrArg (fun z => zmod2Bool (z ⟨k, hk⟩))
      (P.extU_apply_of p t.1 ⟨γ, i⟩ hsite).symm
  · by_cases h2 : (j : ℕ) < b₂
    · have hm' : (j : ℕ) - b₁ < segTotal (a γ) (incDemDst (N γ) v₀) := by
        dsimp only [b₂, b₁] at h1 h2 ⊢; omega
      obtain ⟨i, hi, k, hk, heq⟩ := exists_mem_segOff_of_lt (a γ) _ (incDemDst_nodup _ _) hm'
      have hdst := (mem_incDemDst (N γ) v₀ i).1 hi
      have hjv : (j : ℕ) = demDstOff (N γ) v₀ (a γ) i + k := by
        dsimp only [demDstOff, b₁] at heq ⊢; omega
      have hcast : Fin.cast ((Rs γ).Kprog_numIn ιγ (ι γ).2 v₀) j =
          ⟨demDstOff (N γ) v₀ (a γ) i + k, demDstOff_lt hdst hk⟩ := Fin.ext hjv
      rw [hcast, packIncAssign_demDst de se hdst hk]
      have hsite : P.site ((familyLocal fun γ => (Rs γ).toOuterWireRealization).demDst ⟨γ, i⟩) =
          p :=
        (congrArg P.site (congrArg (Sigma.mk γ) hdst)).trans v.2
      have hle : SymWiredLocalData.substWOff sh P ι p ⟨⟨γ, i⟩, hsite⟩ + a γ i ≤
          (sh.substShape P ι).nBits p + SymWiredLocalData.substTau sh P p :=
        SymWiredLocalData.substWOff_add_le sh P ι p ⟨⟨γ, i⟩, hsite⟩
      have hfin : hm.toFin j = ⟨SymWiredLocalData.substWOff sh P ι p ⟨⟨γ, i⟩, hsite⟩ + k,
          by omega⟩ := by
        apply Fin.ext
        change (substFamilySlice Rs sh P ι p v).apply (j : ℕ) = _
        rw [hjv, substFamilySlice_apply_demDst Rs sh P ι p v hdst hk]
      rw [hfin, SymWiredLocalData.append_substEncT_w sh P ι p x y t ⟨⟨γ, i⟩, hsite⟩ ⟨k, hk⟩]
      exact congrArg (fun z => zmod2Bool (z ⟨k, hk⟩))
        (P.extW_apply_of p t.2 ⟨γ, i⟩ hsite).symm
    · by_cases h3 : (j : ℕ) < b₃
      · have hm' : (j : ℕ) - b₂ < segTotal (fun e => ιγ.1 + ιγ.2 e) (incSupSrc (N γ) v₀) := by
          dsimp only [b₃, b₂, b₁] at h2 h3 ⊢; omega
        obtain ⟨e, he, k, hk, heq⟩ := exists_mem_segOff_of_lt (fun e => ιγ.1 + ιγ.2 e) _
          (incSupSrc_nodup _ _) hm'
        have hsrc := (mem_incSupSrc (N γ) v₀ e).1 he
        have hjv : (j : ℕ) = supSrcOff (N γ) v₀ (a γ) ιγ e + k := by
          dsimp only [supSrcOff, b₂, b₁] at heq ⊢; omega
        have hcast : Fin.cast ((Rs γ).Kprog_numIn ιγ (ι γ).2 v₀) j =
            ⟨supSrcOff (N γ) v₀ (a γ) ιγ e + k, supSrcOff_lt hsrc hk⟩ := Fin.ext hjv
        rw [hcast, packIncAssign_supSrc de se hsrc hk]
        let e' : {a : (sh.substShape P ι).Arc // (sh.substShape P ι).src a = p} :=
          ⟨Sum.inr ⟨γ, e⟩, (congrArg P.site (congrArg (Sigma.mk γ) hsrc)).trans v.2⟩
        have ho0 := (sh.substShape P ι).outOff_add_le p e'
        have hbd : (sh.substShape P ι).b e'.1 = ιγ.1 + ιγ.2 e := rfl
        rw [hbd] at ho0
        have ho1 : (sh.substShape P ι).outOff p e' + (ιγ.1 + ιγ.2 e) ≤
            (sh.substShape P ι).nBits p := ho0.trans (Nat.le_add_right _ _)
        have ho : (sh.substShape P ι).outOff p e' + k < (sh.substShape P ι).nBits p := by omega
        have hap : (substFamilySlice Rs sh P ι p v).apply (j : ℕ) =
            (sh.substShape P ι).outOff p e' + k := by
          rw [hjv, substFamilySlice_apply_supSrc Rs sh P ι p v hsrc hk]
        rw [toFin_eq_castAdd hm hap ho, Fin.append_left]
        rw [(sh.substShape P ι).enc_outOff_eq p x y e' ⟨k, hk⟩ rfl ho]
        exact congrArg (fun z => zmod2Bool (z ⟨k, hk⟩))
          (P.supArgs_fst_of ι p v x y ⟨γ, e⟩ (congrArg (Sigma.mk γ) hsrc)).symm
      · have hm' : (j : ℕ) - b₃ < segTotal (fun e => ιγ.1 + ιγ.2 e) (incSupDst (N γ) v₀) := by
          dsimp only [incNumIn, b₃, b₂, b₁] at hjlt h3 ⊢; omega
        obtain ⟨e, he, k, hk, heq⟩ := exists_mem_segOff_of_lt (fun e => ιγ.1 + ιγ.2 e) _
          (incSupDst_nodup _ _) hm'
        have hdst := (mem_incSupDst (N γ) v₀ e).1 he
        have hjv : (j : ℕ) = supDstOff (N γ) v₀ (a γ) ιγ e + k := by
          dsimp only [supDstOff, b₃, b₂, b₁] at heq ⊢; omega
        have hcast : Fin.cast ((Rs γ).Kprog_numIn ιγ (ι γ).2 v₀) j =
            ⟨supDstOff (N γ) v₀ (a γ) ιγ e + k, supDstOff_lt hdst hk⟩ := Fin.ext hjv
        rw [hcast, packIncAssign_supDst de se hdst hk]
        let e' : {a : (sh.substShape P ι).Arc // (sh.substShape P ι).dst a = p} :=
          ⟨Sum.inr ⟨γ, e⟩, (congrArg P.site (congrArg (Sigma.mk γ) hdst)).trans v.2⟩
        have hi0 := (sh.substShape P ι).inOff_add_le p e'
        have hbd : (sh.substShape P ι).b e'.1 = ιγ.1 + ιγ.2 e := rfl
        rw [hbd] at hi0
        change _ ≤ (sh.substShape P ι).nBits p at hi0
        have hi : (sh.substShape P ι).inOff p e' + k < (sh.substShape P ι).nBits p := by omega
        have hap : (substFamilySlice Rs sh P ι p v).apply (j : ℕ) =
            (sh.substShape P ι).inOff p e' + k := by
          rw [hjv, substFamilySlice_apply_supDst Rs sh P ι p v hdst hk]
        rw [toFin_eq_castAdd hm hap hi, Fin.append_left]
        rw [(sh.substShape P ι).enc_inOff_eq p x y e' ⟨k, hk⟩ rfl hi]
        exact congrArg (fun z => zmod2Bool (z ⟨k, hk⟩))
          (P.supArgs_snd_of ι p v x y ⟨γ, e⟩ (congrArg (Sigma.mk γ) hdst)).symm

/-- Kernel program family at each site placed at `p`. -/
noncomputable def substFamilyProg (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (p : sh.Pos)
    (v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p}) :
    SymbolicTermProg :=
  (Rs v.1.1).Kprog (ι v.1.1).1 v.1.2

namespace SymWiredLocalData

/-- Slice-wired local data for `sh.substLocal P ι` realizing a finite family of
`SymOuterWireRealization`s `Rs`. -/
noncomputable def substFamily (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (hlt : LibTrieOK lib trie) :
    SymWiredLocalData (sh.substLocal P ι) lib trie :=
  SymWiredLocalData.subst sh P ι hlt
    (fun p v => substFamilyProg Rs sh P ι p v)
    (fun p v => substFamilySlice Rs sh P ι p v)
    (fun _ v => ⟨(Rs v.1.1).Kprog_lib _ _, (Rs v.1.1).Kprog_trie _ _⟩)
    (fun _ v => (Rs v.1.1).Kprog_wf _ (ι v.1.1).2 _)
    (fun _ v op hop => by
      obtain ⟨c, i, args, rfl⟩ := (Rs v.1.1).Kprog_ops_shape _ (ι v.1.1).2 _ op hop
      exact ⟨rfl, trivial⟩)
    (fun p v => by
      dsimp only [substFamilyProg]
      rw [(Rs v.1.1).Kprog_numIn _ (ι v.1.1).2 _]
      exact substFamilySlice_inputMap Rs sh P ι p v)
    (fun p v x y t => by
      have hpar := (Rs v.1.1).Kprog_parity (ι v.1.1).1 (ι v.1.1).2 v.1.2
        (fun i => P.extU p t.1 ⟨v.1.1, i⟩, fun i => P.extW p t.2 ⟨v.1.1, i⟩)
        (fun e => P.supArgs ι p v x y ⟨v.1.1, e⟩)
      have hpar' : (substFamilyProg Rs sh P ι p v).parityAnd _ =
          (familyLocal fun γ => (Rs γ).toOuterWireRealization).K ι v.1
            (P.extU p t.1) (P.extW p t.2) (P.supArgs ι p v x y) :=
        ((substFamilyProg Rs sh P ι p v).parity_eq_parityAnd _).symm.trans hpar
      refine Eq.trans (congrArg (substFamilyProg Rs sh P ι p v).parityAnd ?_) hpar'
      funext j
      exact substFamily_wire Rs sh P ι p v x y t _ j)

theorem substFamily_fiberCard (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (p : sh.Pos) :
    Fintype.card {v : sh.Pos // (sh.substLocal P ι).π v = p} = 1 :=
  card_fiber_equiv (Equiv.refl sh.Pos) p

theorem substFamily_μ_length (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (hlt : LibTrieOK lib trie)
    (p : sh.Pos) (v : {v : sh.Pos // (sh.substLocal P ι).π v = p}) :
    ((substFamily Rs sh P ι hlt).μ p v).length =
      Fintype.card {e : sh.Arc // sh.src e = p} + Fintype.card {e : sh.Arc // sh.dst e = p} :=
  subst_μ_length sh P ι hlt _ _ _ _ _ _ _ p v

theorem substFamily_κ_length (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (hlt : LibTrieOK lib trie)
    (p : sh.Pos) :
    ((substFamily Rs sh P ι hlt).κ p).length = 1 := rfl

theorem substFamily_τ_le (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (hlt : LibTrieOK lib trie)
    (p : sh.Pos) :
    (substFamily Rs sh P ι hlt).τ p ≤
      (∑ i : {i : (familyLocal fun γ => (Rs γ).toOuterWireRealization).I //
        P.site ((familyLocal fun γ => (Rs γ).toOuterWireRealization).demSrc i) = p},
          a i.1.1 i.1.2) +
      (∑ i : {i : (familyLocal fun γ => (Rs γ).toOuterWireRealization).I //
        P.site ((familyLocal fun γ => (Rs γ).toOuterWireRealization).demDst i) = p},
          a i.1.1 i.1.2) :=
  le_rfl

theorem substFamily_ops_le (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (hlt : LibTrieOK lib trie)
    (p : sh.Pos) :
    ((substFamily Rs sh P ι hlt).pK p).ops.length ≤
      ∑ v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p},
        Csym * (1 + Csym * (2 * (Fintype.card (N v.1.1).I + Fintype.card (N v.1.1).E) + 1)) := by
  have hle : ((substFamily Rs sh P ι hlt).pK p).ops.length ≤
      ∑ v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p},
        ((substFamilyProg Rs sh P ι p v).ops.map fun op =>
          1 + op.argsLen * ((substFamilySlice Rs sh P ι p v).length + 1)).sum :=
    subst_pK_ops_length_le sh P ι hlt _ _ _ _ _ _ _ p
  refine hle.trans (Finset.sum_le_sum fun v _ => ?_)
  have hmap := sum_map_le_length_mul
    (fun op : SymOp => 1 + op.argsLen * ((substFamilySlice Rs sh P ι p v).length + 1))
    (1 + Csym * (2 * (Fintype.card (N v.1.1).I + Fintype.card (N v.1.1).E) + 1))
    (substFamilyProg Rs sh P ι p v).ops fun op hop =>
      Nat.add_le_add_left (Nat.mul_le_mul ((Rs v.1.1).Kprog_args_le _ (ι v.1.1).2 _ op hop)
        (Nat.add_le_add_right (substFamilySlice_length_le Rs sh P ι p v) 1)) 1
  exact hmap.trans (Nat.mul_le_mul_right _ ((Rs v.1.1).Kprog_ops_le _ (ι v.1.1).2 _))

theorem substFamily_argsLen_le (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (hlt : LibTrieOK lib trie)
    (p : sh.Pos) :
    ∀ op ∈ ((substFamily Rs sh P ι hlt).pK p).ops, op.argsLen ≤ Csym := by
  change ∀ op ∈ (SymbolicTermProg.conjSymF ((sh.substShape P ι).nBits p + substTau sh P p)
    0 lib trie (substFamilyProg Rs sh P ι p) (substFamilySlice Rs sh P ι p)).ops,
    op.argsLen ≤ Csym
  exact SymbolicTermProg.conjSymF_argsLen_le _ 0 lib trie
    (substFamilyProg Rs sh P ι p) (substFamilySlice Rs sh P ι p) Csym
    fun v op hop => (Rs v.1.1).Kprog_args_le _ (ι v.1.1).2 _ op hop

theorem substFamily_numHid_le (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (hlt : LibTrieOK lib trie)
    (p : sh.Pos) :
    ((substFamily Rs sh P ι hlt).pK p).numHid ≤
      ∑ v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p},
        Csym * (maxDem (N v.1.1) (a v.1.1) + 1) ^ 2 *
          (Nat.clog 2 (maxDem (N v.1.1) (a v.1.1) + 2) + 2) := by
  have heq : ((substFamily Rs sh P ι hlt).pK p).numHid =
      ∑ v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p},
        (substFamilyProg Rs sh P ι p v).numHid :=
    subst_pK_numHid sh P ι hlt _ _ _ _ _ _ _ p
  rw [heq]
  exact Finset.sum_le_sum fun v _ => (Rs v.1.1).Kprog_hid_le _ (ι v.1.1).2 _

theorem substFamily_maxCount_le (sh : FGShape)
    (P : FGState.DemandPlacement sh.dummy (familyLocal fun γ => (Rs γ).toOuterWireRealization))
    (ι : (familyLocal fun γ => (Rs γ).toOuterWireRealization).Idx) (hlt : LibTrieOK lib trie)
    (p : sh.Pos) (Wmax : ℕ)
    (hW : ∀ v : {v : (familyLocal fun γ => (Rs γ).toOuterWireRealization).V // P.site v = p},
      maxDem (N v.1.1) (a v.1.1) ≤ Wmax) :
    ((substFamily Rs sh P ι hlt).pK p).maxCount ≤
      Csym * (Wmax + 1) ^ 2 * (Nat.clog 2 (Wmax + 2) + 2) := by
  change (SymbolicTermProg.conjSymF ((sh.substShape P ι).nBits p + substTau sh P p) 0 lib trie
    (substFamilyProg Rs sh P ι p) (substFamilySlice Rs sh P ι p)).maxCount ≤ _
  refine (SymbolicTermProg.conjSymF_maxCount_le ((sh.substShape P ι).nBits p + substTau sh P p)
    0 lib trie (substFamilyProg Rs sh P ι p) (substFamilySlice Rs sh P ι p)).trans ?_
  refine Finset.sup_le fun v _ => ?_
  refine ((Rs v.1.1).Kprog_count_le _ (ι v.1.1).2 _).trans ?_
  have hv := hW v
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
    (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 2)

end SymWiredLocalData

end SubstFamily

end Superlinear.CompressionBridge
