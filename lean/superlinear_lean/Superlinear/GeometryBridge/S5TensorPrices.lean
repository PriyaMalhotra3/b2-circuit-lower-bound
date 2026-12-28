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

public import Superlinear.GeometryBridge.S3S5FermionCat0Tensor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Geometry Bridge `§5`: Scale-1 Tensor Prices, One-Site Extension, and Compactness `(11)`

Formalizes `geometry.md §5`:
1. `§5.1`: Placed-tensor local-image calculus, transport bound along wires, spanning-tree
   change of scale `(10)`, and isometric embedding of finite admissible wire metrics into
   `Superlinear.TestSpace` (`wireAdmissible_embeds_in_testSpace`).
2. `§5.2`: One-site extension `B(T)` via Hahn-Banach linear majorant (`one_site_extension_exists`),
   adjoining `o` at sum `R(P, x)`.
3. `§5.3`: Compactness proof of `(11)` (`compactness_rank_rate_lower_bound`) and
   `GeometryBridgeProp_from_S1S2 : S1S2Hypotheses → GeometryBridgeProp`.
-/

@[expose] public section

namespace Superlinear.GeometryBridge

open scoped BigOperators

/-! ### Section 3A (`geometry.md §5.1`): Placed-Tensor Local Images & Wire Transport -/

private lemma placedTensor_eq_of_parts {Y : Type*} {T₁ T₂ : PlacedTensor Y}
    (hn : T₁.numLegs = T₂.numLegs)
    (hl : ∀ i, T₁.loc i = T₂.loc (Fin.cast hn i))
    (hd : ∀ i, T₁.dim i = T₂.dim (Fin.cast hn i))
    (he : ∀ b : (j : Fin T₂.numLegs) → Fin (T₂.dim j),
      T₂.entry b = T₁.entry (fun i => Fin.cast (hd i).symm (b (Fin.cast hn i)))) :
    T₁ = T₂ := by
  cases T₁ with | mk n1 l1 d1 dp1 e1 nz1 =>
  cases T₂ with | mk n2 l2 d2 dp2 e2 nz2 =>
  dsimp at hn hl hd he
  subst hn
  have hl' : l1 = l2 := funext fun i => hl i
  have hd' : d1 = d2 := funext fun i => hd i
  subst hl' hd'
  congr 1
  funext b
  exact (he b).symm

/-- Relabel sites of a placed tensor along `f : Y → Z`, grouping coincident outputs. -/
def mapTensorLoc {Y Z : Type*} (f : Y → Z) (T : PlacedTensor Y) : PlacedTensor Z where
  numLegs := T.numLegs
  loc := f ∘ T.loc
  dim := T.dim
  dim_pos := T.dim_pos
  entry := T.entry
  nonZero := T.nonZero

lemma mapTensorLoc_scalarOne {Y Z : Type*} (f : Y → Z) :
    mapTensorLoc f (scalarOne Y) = scalarOne Z := by
  refine placedTensor_eq_of_parts rfl (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun b => ?_)
  simp [mapTensorLoc, scalarOne]

lemma mapTensorLoc_wireTensor {Y Z : Type*} (f : Y → Z) (u v : Y) (w : ℕ) :
    mapTensorLoc f (wireTensor u v w) = wireTensor (f u) (f v) w := by
  refine placedTensor_eq_of_parts rfl (fun i => by fin_cases i <;> rfl) (fun _ => rfl)
    (fun _ => rfl)

lemma mapTensorLoc_tensorProd {Y Z : Type*} (f : Y → Z) (T₁ T₂ : PlacedTensor Y) :
    mapTensorLoc f (tensorProd T₁ T₂) = tensorProd (mapTensorLoc f T₁) (mapTensorLoc f T₂) := by
  refine placedTensor_eq_of_parts rfl (fun i => ?_) (fun _ => rfl) (fun _ => rfl)
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    simp [mapTensorLoc, tensorProd, Fin.append_left, Fin.append_right]

lemma mapTensorLoc_kLegTensor {Y Z : Type*} {k : ℕ} (f : Y → Z)
    (x : Fin k → Y) (t : ℕ) (A : (Fin k → Fin (2 ^ t)) → ZMod 2) (hA : ∃ a, A a ≠ 0) :
    mapTensorLoc f (kLegTensor x t A hA) = kLegTensor (f ∘ x) t A hA := rfl

private def siteSplitEquiv {Y : Type*} {n : ℕ} (loc : Fin n → Y) (dim : Fin n → ℕ)
    (supp : Finset Y) (hsupp : ∀ i, loc i ∈ supp) :
    ((i : Fin n) → Fin (dim i)) ≃
      ((y : supp) → ((i : {i : Fin n // loc i = y.1}) → Fin (dim i.1))) where
  toFun a y i := a i.1
  invFun g i := g ⟨loc i, hsupp i⟩ ⟨i, rfl⟩
  left_inv _ := rfl
  right_inv g := by
    funext ⟨y, hy⟩ ⟨i, hi⟩
    cases hi
    rfl

lemma isLocalImage_refl {Y : Type*} (T : PlacedTensor Y) : IsLocalImage T T := by
  classical
  refine ⟨Finset.univ.image T.loc, fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i),
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
  refine ⟨fun y b a => if ∀ i : {i : Fin T.numLegs // T.loc i = y}, b i = a i then 1 else 0,
    fun b => ?_⟩
  have hprod : ∀ a : (i : Fin T.numLegs) → Fin (T.dim i),
      (∏ y ∈ Finset.univ.image T.loc,
        (if ∀ i : {i : Fin T.numLegs // T.loc i = y},
            b i.1 = a i.1 then (1 : ZMod 2) else 0)) =
      if a = b then 1 else 0 := by
    intro a
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl]
      exact Finset.prod_eq_one fun y _ => if_pos fun _ => rfl
    · rw [if_neg hab]
      have hne : ∃ i, b i ≠ a i := by
        by_contra h
        push Not at h
        exact hab (funext fun i => (h i).symm)
      rcases hne with ⟨i₀, hi₀⟩
      have hmem : T.loc i₀ ∈ Finset.univ.image T.loc :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
      refine Finset.prod_eq_zero hmem (if_neg ?_)
      intro h
      exact hi₀ (h ⟨i₀, rfl⟩)
  simp_rw [hprod, mul_ite, mul_one, mul_zero]
  simp

open scoped Classical in
private lemma sum_prod_siteSplit {Y : Type*} {n : ℕ} (loc : Fin n → Y) (dim : Fin n → ℕ)
    (supp : Finset Y) (hsupp : ∀ i, loc i ∈ supp)
    (F : (y : Y) → ((i : {i : Fin n // loc i = y}) → Fin (dim i.1)) → ZMod 2) :
    ∑ b : (i : Fin n) → Fin (dim i), (∏ y ∈ supp, F y (fun i => b i.1)) =
      ∏ y ∈ supp, ∑ by_y : (i : {i : Fin n // loc i = y}) → Fin (dim i.1), F y by_y := by
  calc ∑ b : (i : Fin n) → Fin (dim i), ∏ y ∈ supp, F y (fun i => b i.1)
    _ = ∑ b : (i : Fin n) → Fin (dim i), ∏ y : supp, F y.1 (fun i => b i.1) :=
          Finset.sum_congr rfl fun b _ =>
            (Finset.prod_coe_sort supp fun y => F y (fun i => b i.1)).symm
    _ = ∑ g : (y : supp) → ((i : {i : Fin n // loc i = y.1}) → Fin (dim i.1)),
          ∏ y : supp, F y.1 (g y) :=
          Fintype.sum_equiv (siteSplitEquiv loc dim supp hsupp) _ _ fun _ => rfl
    _ = ∏ y : supp, ∑ by_y, F y.1 by_y := (Fintype.prod_sum _).symm
    _ = ∏ y ∈ supp, ∑ by_y, F y by_y :=
          Finset.prod_coe_sort supp fun y => ∑ by_y, F y by_y

lemma isLocalImage_trans {Y : Type*} {T₁ T₂ T₃ : PlacedTensor Y}
    (h12 : IsLocalImage T₁ T₂) (h23 : IsLocalImage T₂ T₃) : IsLocalImage T₁ T₃ := by
  classical
  rcases h12 with ⟨s1, hs1_in, hs1_out, M1, hM1⟩
  rcases h23 with ⟨s2, hs2_in, hs2_out, M2, hM2⟩
  let supp := s1 ∪ s2
  have h1_in : ∀ i, T₁.loc i ∈ supp := fun i => Finset.mem_union_left _ (hs1_in i)
  have h2_in : ∀ i, T₂.loc i ∈ supp := fun i => Finset.mem_union_left _ (hs1_out i)
  have h3_out : ∀ j, T₃.loc j ∈ supp := fun j => Finset.mem_union_right _ (hs2_out j)
  let M1' : (y : Y) →
      (((j : {j : Fin T₂.numLegs // T₂.loc j = y}) → Fin (T₂.dim j.1)) →
        ((i : {i : Fin T₁.numLegs // T₁.loc i = y}) → Fin (T₁.dim i.1)) → ZMod 2) :=
    fun y b a => if y ∈ s1 then M1 y b a else 1
  let M2' : (y : Y) →
      (((j : {j : Fin T₃.numLegs // T₃.loc j = y}) → Fin (T₃.dim j.1)) →
        ((i : {i : Fin T₂.numLegs // T₂.loc i = y}) → Fin (T₂.dim i.1)) → ZMod 2) :=
    fun y c b => if y ∈ s2 then M2 y c b else 1
  have hM1' : ∀ b, T₂.entry b =
      ∑ a, T₁.entry a * ∏ y ∈ supp, M1' y (fun j => b j.1) (fun i => a i.1) := by
    intro b
    rw [hM1 b]
    refine Finset.sum_congr rfl fun a _ => congrArg (T₁.entry a * ·) ?_
    have hsplit : supp = s1 ∪ (supp \ s1) := (Finset.union_sdiff_of_subset
      Finset.subset_union_left).symm
    rw [hsplit, Finset.prod_union disjoint_sdiff_self_right]
    have hp1 : (∏ y ∈ s1, M1' y (fun j => b j.1) (fun i => a i.1)) =
        ∏ y ∈ s1, M1 y (fun j => b j.1) (fun i => a i.1) :=
      Finset.prod_congr rfl fun y hy => if_pos hy
    have hp2 : (∏ y ∈ supp \ s1, M1' y (fun j => b j.1) (fun i => a i.1)) = 1 :=
      Finset.prod_eq_one fun y hy => if_neg (Finset.mem_sdiff.mp hy).2
    rw [hp1, hp2, mul_one]
  have hM2' : ∀ c, T₃.entry c =
      ∑ b, T₂.entry b * ∏ y ∈ supp, M2' y (fun j => c j.1) (fun i => b i.1) := by
    intro c
    rw [hM2 c]
    refine Finset.sum_congr rfl fun b _ => congrArg (T₂.entry b * ·) ?_
    have hsplit : supp = s2 ∪ (supp \ s2) := (Finset.union_sdiff_of_subset
      Finset.subset_union_right).symm
    rw [hsplit, Finset.prod_union disjoint_sdiff_self_right]
    have hp1 : (∏ y ∈ s2, M2' y (fun j => c j.1) (fun i => b i.1)) =
        ∏ y ∈ s2, M2 y (fun j => c j.1) (fun i => b i.1) :=
      Finset.prod_congr rfl fun y hy => if_pos hy
    have hp2 : (∏ y ∈ supp \ s2, M2' y (fun j => c j.1) (fun i => b i.1)) = 1 :=
      Finset.prod_eq_one fun y hy => if_neg (Finset.mem_sdiff.mp hy).2
    rw [hp1, hp2, mul_one]
  let M : (y : Y) →
      (((j : {j : Fin T₃.numLegs // T₃.loc j = y}) → Fin (T₃.dim j.1)) →
        ((i : {i : Fin T₁.numLegs // T₁.loc i = y}) → Fin (T₁.dim i.1)) → ZMod 2) :=
    fun y c a => ∑ b, M2' y c b * M1' y b a
  refine ⟨supp, h1_in, h3_out, M, fun c => ?_⟩
  calc T₃.entry c
    _ = ∑ b : (i : Fin T₂.numLegs) → Fin (T₂.dim i),
          T₂.entry b * ∏ y ∈ supp, M2' y (fun j => c j.1) (fun i => b i.1) := hM2' c
    _ = ∑ b : (i : Fin T₂.numLegs) → Fin (T₂.dim i),
          (∑ a, T₁.entry a * ∏ y ∈ supp, M1' y (fun j => b j.1) (fun i => a i.1)) *
          ∏ y ∈ supp, M2' y (fun j => c j.1) (fun i => b i.1) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hM1' b]
    _ = ∑ a, T₁.entry a * ∑ b : (i : Fin T₂.numLegs) → Fin (T₂.dim i),
          ∏ y ∈ supp, M2' y (fun j => c j.1) (fun i => b i.1) *
            M1' y (fun j => b j.1) (fun i => a i.1) := by
            have hswap : ∀ b : (i : Fin T₂.numLegs) → Fin (T₂.dim i),
                (∑ a, T₁.entry a * ∏ y ∈ supp, M1' y (fun j => b j.1) (fun i => a i.1)) *
                  (∏ y ∈ supp, M2' y (fun j => c j.1) (fun i => b i.1)) =
                ∑ a, T₁.entry a * (∏ y ∈ supp, M2' y (fun j => c j.1) (fun i => b i.1) *
                  M1' y (fun j => b j.1) (fun i => a i.1)) := fun b => by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [mul_assoc, mul_comm (∏ y ∈ supp, M1' _ _ _), ← Finset.prod_mul_distrib]
            simp_rw [hswap]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ a, T₁.entry a * ∏ y ∈ supp, M y (fun j => c j.1) (fun i => a i.1) := by
            refine Finset.sum_congr rfl fun a _ => congrArg (T₁.entry a * ·) ?_
            exact sum_prod_siteSplit T₂.loc T₂.dim supp h2_in
              (fun y b => M2' y (fun j => c j.1) b * M1' y b (fun i => a i.1))

lemma isLocalImage_mapLoc {Y Z : Type*} (f : Y → Z) {T₁ T₂ : PlacedTensor Y}
    (h : IsLocalImage T₁ T₂) : IsLocalImage (mapTensorLoc f T₁) (mapTensorLoc f T₂) := by
  classical
  rcases h with ⟨supp, hs_in, hs_out, M, hM⟩
  let suppZ := supp.image f
  have hZ_in : ∀ i, (mapTensorLoc f T₁).loc i ∈ suppZ := fun i =>
    Finset.mem_image_of_mem f (hs_in i)
  have hZ_out : ∀ j, (mapTensorLoc f T₂).loc j ∈ suppZ := fun j =>
    Finset.mem_image_of_mem f (hs_out j)
  let MZ : (z : Z) →
      (((j : {j : Fin T₂.numLegs // f (T₂.loc j) = z}) → Fin (T₂.dim j.1)) →
        ((i : {i : Fin T₁.numLegs // f (T₁.loc i) = z}) → Fin (T₁.dim i.1)) → ZMod 2) :=
    fun z b a => ∏ y ∈ supp.filter (f · = z),
      if hy : f y = z then
        M y
          (fun j => b ⟨j.1, by rw [← hy]; exact congrArg f j.2⟩)
          (fun i => a ⟨i.1, by rw [← hy]; exact congrArg f i.2⟩)
      else 1
  refine ⟨suppZ, hZ_in, hZ_out, MZ, fun b => ?_⟩
  change T₂.entry b = ∑ a, T₁.entry a * ∏ z ∈ suppZ, MZ z (fun j => b j.1) (fun i => a i.1)
  rw [hM b]
  refine Finset.sum_congr rfl fun a _ => congrArg (T₁.entry a * ·) ?_
  calc ∏ y ∈ supp, M y (fun j => b j.1) (fun i => a i.1)
    _ = ∏ z ∈ suppZ, ∏ y ∈ supp.filter (f · = z), M y (fun j => b j.1) (fun i => a i.1) := by
          symm
          exact Finset.prod_fiberwise_of_maps_to (fun y hy => Finset.mem_image_of_mem f hy) _
    _ = ∏ z ∈ suppZ, MZ z (fun j => b j.1) (fun i => a i.1) := by
          refine Finset.prod_congr rfl fun z _ => Finset.prod_congr rfl fun y hy => ?_
          have hyz : f y = z := (Finset.mem_filter.mp hy).2
          simp [hyz]

private lemma tensorProd_entry_eq {Y : Type*} (T₁ T₂ : PlacedTensor Y)
    (a : (i : Fin (T₁.numLegs + T₂.numLegs)) → Fin (Fin.append T₁.dim T₂.dim i)) :
    (tensorProd T₁ T₂).entry a =
      T₁.entry (fun i => ⟨(a (Fin.castAdd T₂.numLegs i)).val, by
        simpa [Fin.append_left] using (a (Fin.castAdd T₂.numLegs i)).isLt⟩) *
      T₂.entry (fun j => ⟨(a (Fin.natAdd T₁.numLegs j)).val, by
        simpa [Fin.append_right] using (a (Fin.natAdd T₁.numLegs j)).isLt⟩) := rfl

private def appendIndexEquiv {Y : Type*} (T₁ T₂ : PlacedTensor Y) :
    ((i : Fin (T₁.numLegs + T₂.numLegs)) → Fin (Fin.append T₁.dim T₂.dim i)) ≃
      (((i : Fin T₁.numLegs) → Fin (T₁.dim i)) ×
        ((j : Fin T₂.numLegs) → Fin (T₂.dim j))) :=
  let toFun : ((i : Fin (T₁.numLegs + T₂.numLegs)) → Fin (Fin.append T₁.dim T₂.dim i)) →
      (((i : Fin T₁.numLegs) → Fin (T₁.dim i)) ×
        ((j : Fin T₂.numLegs) → Fin (T₂.dim j))) := fun a =>
    (fun i => ⟨(a (Fin.castAdd T₂.numLegs i)).val, by
        simpa [Fin.append_left] using (a (Fin.castAdd T₂.numLegs i)).isLt⟩,
     fun j => ⟨(a (Fin.natAdd T₁.numLegs j)).val, by
        simpa [Fin.append_right] using (a (Fin.natAdd T₁.numLegs j)).isLt⟩)
  let invFun : (((i : Fin T₁.numLegs) → Fin (T₁.dim i)) ×
      ((j : Fin T₂.numLegs) → Fin (T₂.dim j))) →
      ((i : Fin (T₁.numLegs + T₂.numLegs)) → Fin (Fin.append T₁.dim T₂.dim i)) := fun p =>
    Fin.addCases (motive := fun i => Fin (Fin.append T₁.dim T₂.dim i))
      (fun i => ⟨(p.1 i).val, by simp [Fin.append_left]⟩)
      (fun j => ⟨(p.2 j).val, by simp [Fin.append_right]⟩)
  { toFun := toFun
    invFun := invFun
    left_inv := fun a => by
      funext i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · ext; dsimp [toFun, invFun]; rw [Fin.addCases_left]
      · ext; dsimp [toFun, invFun]; rw [Fin.addCases_right]
    right_inv := fun p => by
      ext1
      · funext i; ext; dsimp [toFun, invFun]; rw [Fin.addCases_left]
      · funext j; ext; dsimp [toFun, invFun]; rw [Fin.addCases_right] }

lemma isLocalImage_tensorProd_cong {Y : Type*} {T₁ T₂ S₁ S₂ : PlacedTensor Y}
    (h1 : IsLocalImage T₁ S₁) (h2 : IsLocalImage T₂ S₂) :
    IsLocalImage (tensorProd T₁ T₂) (tensorProd S₁ S₂) := by
  classical
  rcases h1 with ⟨s1, hs1_in, hs1_out, M1, hM1⟩
  rcases h2 with ⟨s2, hs2_in, hs2_out, M2, hM2⟩
  let supp := s1 ∪ s2
  let M1' : (y : Y) →
      (((j : {j : Fin S₁.numLegs // S₁.loc j = y}) → Fin (S₁.dim j.1)) →
        ((i : {i : Fin T₁.numLegs // T₁.loc i = y}) → Fin (T₁.dim i.1)) → ZMod 2) :=
    fun y b a => if y ∈ s1 then M1 y b a else 1
  let M2' : (y : Y) →
      (((j : {j : Fin S₂.numLegs // S₂.loc j = y}) → Fin (S₂.dim j.1)) →
        ((i : {i : Fin T₂.numLegs // T₂.loc i = y}) → Fin (T₂.dim i.1)) → ZMod 2) :=
    fun y b a => if y ∈ s2 then M2 y b a else 1
  let M : (y : Y) →
      (((j : {j : Fin (S₁.numLegs + S₂.numLegs) //
          Fin.append S₁.loc S₂.loc j = y}) → Fin (Fin.append S₁.dim S₂.dim j.1)) →
        ((i : {i : Fin (T₁.numLegs + T₂.numLegs) //
          Fin.append T₁.loc T₂.loc i = y}) → Fin (Fin.append T₁.dim T₂.dim i.1)) → ZMod 2) :=
    fun y b a =>
      M1' y
        (fun j => ⟨(b ⟨Fin.castAdd S₂.numLegs j.1, by
            simpa [Fin.append_left] using j.2⟩).val, by
          simpa [Fin.append_left] using
            (b ⟨Fin.castAdd S₂.numLegs j.1, by
              simpa [Fin.append_left] using j.2⟩).isLt⟩)
        (fun i => ⟨(a ⟨Fin.castAdd T₂.numLegs i.1, by
            simpa [Fin.append_left] using i.2⟩).val, by
          simpa [Fin.append_left] using
            (a ⟨Fin.castAdd T₂.numLegs i.1, by
              simpa [Fin.append_left] using i.2⟩).isLt⟩) *
      M2' y
        (fun j => ⟨(b ⟨Fin.natAdd S₁.numLegs j.1, by
            simpa [Fin.append_right] using j.2⟩).val, by
          simpa [Fin.append_right] using
            (b ⟨Fin.natAdd S₁.numLegs j.1, by
              simpa [Fin.append_right] using j.2⟩).isLt⟩)
        (fun i => ⟨(a ⟨Fin.natAdd T₁.numLegs i.1, by
            simpa [Fin.append_right] using i.2⟩).val, by
          simpa [Fin.append_right] using
            (a ⟨Fin.natAdd T₁.numLegs i.1, by
              simpa [Fin.append_right] using i.2⟩).isLt⟩)
  refine ⟨supp, ?_, ?_, M, fun b => ?_⟩
  · intro i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · dsimp [supp, tensorProd]; rw [Fin.append_left]
      exact Finset.mem_union_left s2 (hs1_in i₁)
    · dsimp [supp, tensorProd]; rw [Fin.append_right]
      exact Finset.mem_union_right s1 (hs2_in i₂)
  · intro j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · dsimp [supp, tensorProd]; rw [Fin.append_left]
      exact Finset.mem_union_left s2 (hs1_out j₁)
    · dsimp [supp, tensorProd]; rw [Fin.append_right]
      exact Finset.mem_union_right s1 (hs2_out j₂)
  · let b1 := (appendIndexEquiv S₁ S₂ b).1
    let b2 := (appendIndexEquiv S₁ S₂ b).2
    have hM1b : S₁.entry b1 =
        ∑ a₁, T₁.entry a₁ * ∏ y ∈ supp, M1' y (fun j => b1 j.1) (fun i => a₁ i.1) := by
      rw [hM1 b1]
      refine Finset.sum_congr rfl fun a₁ _ => congrArg (T₁.entry a₁ * ·) ?_
      have hsplit1 : supp = s1 ∪ (supp \ s1) :=
        (Finset.union_sdiff_of_subset Finset.subset_union_left).symm
      rw [hsplit1, Finset.prod_union disjoint_sdiff_self_right]
      have hp1 : (∏ y ∈ s1, M1' y (fun j => b1 j.1) (fun i => a₁ i.1)) =
          ∏ y ∈ s1, M1 y (fun j => b1 j.1) (fun i => a₁ i.1) :=
        Finset.prod_congr rfl fun y hy => if_pos hy
      have hp2 : (∏ y ∈ supp \ s1, M1' y (fun j => b1 j.1) (fun i => a₁ i.1)) = 1 :=
        Finset.prod_eq_one fun y hy => if_neg (Finset.mem_sdiff.mp hy).2
      rw [hp1, hp2, mul_one]
    have hM2b : S₂.entry b2 =
        ∑ a₂, T₂.entry a₂ * ∏ y ∈ supp, M2' y (fun j => b2 j.1) (fun i => a₂ i.1) := by
      rw [hM2 b2]
      refine Finset.sum_congr rfl fun a₂ _ => congrArg (T₂.entry a₂ * ·) ?_
      have hsplit2 : supp = s2 ∪ (supp \ s2) :=
        (Finset.union_sdiff_of_subset Finset.subset_union_right).symm
      rw [hsplit2, Finset.prod_union disjoint_sdiff_self_right]
      have hp1 : (∏ y ∈ s2, M2' y (fun j => b2 j.1) (fun i => a₂ i.1)) =
          ∏ y ∈ s2, M2 y (fun j => b2 j.1) (fun i => a₂ i.1) :=
        Finset.prod_congr rfl fun y hy => if_pos hy
      have hp2 : (∏ y ∈ supp \ s2, M2' y (fun j => b2 j.1) (fun i => a₂ i.1)) = 1 :=
        Finset.prod_eq_one fun y hy => if_neg (Finset.mem_sdiff.mp hy).2
      rw [hp1, hp2, mul_one]
    calc (tensorProd S₁ S₂).entry b
      _ = S₁.entry b1 * S₂.entry b2 := rfl
      _ = (∑ a₁, T₁.entry a₁ * ∏ y ∈ supp, M1' y (fun j => b1 j.1) (fun i => a₁ i.1)) *
          (∑ a₂, T₂.entry a₂ * ∏ y ∈ supp, M2' y (fun j => b2 j.1) (fun i => a₂ i.1)) := by
            rw [hM1b, hM2b]
      _ = ∑ p : ((i : Fin T₁.numLegs) → Fin (T₁.dim i)) ×
            ((j : Fin T₂.numLegs) → Fin (T₂.dim j)),
            (T₁.entry p.1 * T₂.entry p.2) *
            ((∏ y ∈ supp, M1' y (fun j => b1 j.1) (fun i => p.1 i.1)) *
             (∏ y ∈ supp, M2' y (fun j => b2 j.1) (fun i => p.2 i.1))) := by
            rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
      _ = ∑ a, (tensorProd T₁ T₂).entry a *
            ∏ y ∈ supp, M y (fun j => b j.1) (fun i => a i.1) := by
            refine (Fintype.sum_equiv (appendIndexEquiv T₁ T₂) _ _ fun a => ?_).symm
            rw [tensorProd_entry_eq, ← Finset.prod_mul_distrib]
            rfl

lemma isLocalImage_singleSite_from_scalarOne {Y : Type*} (z₀ : Y) (T : PlacedTensor Y) :
    IsLocalImage (scalarOne Y) (mapTensorLoc (fun _ => z₀) T) := by
  classical
  refine ⟨{z₀}, fun i => Fin.elim0 i, fun _ => Finset.mem_singleton_self z₀, ?_⟩
  refine ⟨fun y b _ =>
    if hy : y = z₀ then T.entry (fun j => b ⟨j, by simp [mapTensorLoc, hy]⟩) else 1,
    fun b => ?_⟩
  simp only [scalarOne, Finset.prod_singleton]
  rw [Finset.sum_eq_single (fun i => Fin.elim0 i)]
  · simp [mapTensorLoc]
  · intro a _ ha
    exfalso
    exact ha (funext fun i => Fin.elim0 i)
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma isLocalImage_scalarOne_singleSite {Y : Type*} (T : PlacedTensor Y) :
    IsLocalImage T (scalarOne Y) := by
  classical
  rcases T.nonZero with ⟨a₀, ha₀⟩
  have ha₀1 : T.entry a₀ = 1 := by
    match h : (T.entry a₀ : Fin 2) with
    | ⟨0, _⟩ => exact absurd h ha₀
    | ⟨1, _⟩ => rfl
  refine ⟨Finset.univ.image T.loc, fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i),
    fun j => Fin.elim0 j, ?_⟩
  refine ⟨fun y _ a => if ∀ i : {i : Fin T.numLegs // T.loc i = y}, a i = a₀ i.1 then 1 else 0,
    fun b => ?_⟩
  have hprod : ∀ a : (i : Fin T.numLegs) → Fin (T.dim i),
      (∏ y ∈ Finset.univ.image T.loc,
        (if ∀ i : {i : Fin T.numLegs // T.loc i = y}, a i = a₀ i.1 then (1 : ZMod 2) else 0)) =
      if a = a₀ then 1 else 0 := by
    intro a
    by_cases ha : a = a₀
    · subst ha; rw [if_pos rfl]
      exact Finset.prod_eq_one fun y _ => if_pos fun _ => rfl
    · rw [if_neg ha]
      have hne : ∃ i, a i ≠ a₀ i := by
        by_contra h; push Not at h; exact ha (funext h)
      rcases hne with ⟨i₀, hi₀⟩
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ i₀)) (if_neg ?_)
      intro h; exact hi₀ (h ⟨i₀, rfl⟩)
  simp_rw [hprod, mul_ite, mul_one, mul_zero]
  simp [scalarOne, ha₀1]

lemma isLocalImage_perm {Y : Type*} {T₁ T₂ : PlacedTensor Y}
    (e : Fin T₂.numLegs ≃ Fin T₁.numLegs)
    (hloc : ∀ j, T₁.loc (e j) = T₂.loc j)
    (hdim : ∀ j, T₁.dim (e j) = T₂.dim j)
    (hent : ∀ b, T₂.entry b =
      T₁.entry (fun i => Fin.cast (by rw [← hdim (e.symm i), e.apply_symm_apply])
        (b (e.symm i)))) :
    IsLocalImage T₁ T₂ := by
  classical
  refine ⟨Finset.univ.image T₂.loc, ?_, fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
  · intro i
    rw [← e.apply_symm_apply i, hloc]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · let M : (y : Y) →
        (((j : {j : Fin T₂.numLegs // T₂.loc j = y}) → Fin (T₂.dim j.1)) →
          ((i : {i : Fin T₁.numLegs // T₁.loc i = y}) → Fin (T₁.dim i.1)) → ZMod 2) :=
      fun y b a => if ∀ j : {j : Fin T₂.numLegs // T₂.loc j = y},
          (b j).val = (a ⟨e j.1, by rw [hloc, j.2]⟩).val then 1 else 0
    refine ⟨M, fun b => ?_⟩
    let targetA : (i : Fin T₁.numLegs) → Fin (T₁.dim i) :=
      fun i => Fin.cast (by rw [← hdim (e.symm i), e.apply_symm_apply]) (b (e.symm i))
    have hprod : ∀ a : (i : Fin T₁.numLegs) → Fin (T₁.dim i),
        (∏ y ∈ Finset.univ.image T₂.loc, M y (fun j => b j.1) (fun i => a i.1)) =
        if a = targetA then 1 else 0 := by
      intro a
      by_cases ha : a = targetA
      · subst ha; rw [if_pos rfl]
        exact Finset.prod_eq_one fun y _ => if_pos fun j => by
          dsimp [targetA]
          rw [e.symm_apply_apply]
      · rw [if_neg ha]
        have hne : ∃ i, a i ≠ targetA i := by
          by_contra h; push Not at h; exact ha (funext h)
        rcases hne with ⟨i₀, hi₀⟩
        let j₀ := e.symm i₀
        have hj₀_val : (b j₀).val ≠ (a i₀).val := by
          intro heq
          apply hi₀
          ext
          simpa [targetA, j₀] using heq.symm
        have hmem : T₂.loc j₀ ∈ Finset.univ.image T₂.loc :=
          Finset.mem_image_of_mem _ (Finset.mem_univ j₀)
        refine Finset.prod_eq_zero hmem (if_neg ?_)
        intro h
        have hh := h ⟨j₀, rfl⟩
        dsimp only [j₀] at hh
        rw [e.apply_symm_apply] at hh
        exact hj₀_val hh
    simp_rw [hprod, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hent b

private lemma wireTensor_split_equiv {Y : Type*} (u v : Y) (w : ℕ) :
    IsLocalImage (tensorProd (wireTensor u v 1) (wireTensor u v w)) (wireTensor u v (w + 1)) ∧
    IsLocalImage (wireTensor u v (w + 1)) (tensorProd (wireTensor u v 1) (wireTensor u v w)) := by
  classical
  have hw_pos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hw1_pos : 0 < 2 ^ (w + 1) := Nat.two_pow_pos (w + 1)
  have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ']
  let Tsmall := tensorProd (wireTensor u v 1) (wireTensor u v w)
  let Tbig := wireTensor u v (w + 1)
  have hns : Tsmall.numLegs = 4 := rfl
  have hnb : Tbig.numLegs = 2 := rfl
  have hn1 : (wireTensor u v 1).numLegs = 2 := rfl
  have hnw : (wireTensor u v w).numLegs = 2 := rfl
  have hdim_L : ∀ k : Fin 2, Tsmall.dim (Fin.castAdd (wireTensor u v w).numLegs k) = 2 :=
    fun k => by fin_cases k <;> rfl
  have hdim_R : ∀ k : Fin 2, Tsmall.dim (Fin.natAdd (wireTensor u v 1).numLegs k) = 2 ^ w :=
    fun k => by fin_cases k <;> rfl
  have hdim_B : ∀ k : Fin 2, Tbig.dim k = 2 ^ (w + 1) := fun _ => rfl
  have hloc_match : ∀ k : Fin 2, Tsmall.loc (Fin.castAdd 2 k) = Tbig.loc k ∧
      Tsmall.loc (Fin.natAdd 2 k) = Tbig.loc k := fun k => by
    dsimp only [Tsmall, Tbig, tensorProd, wireTensor]
    fin_cases k
    · constructor <;> rfl
    · constructor <;> rfl
  refine ⟨?_, ?_⟩
  · refine ⟨{u, v}, ?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · dsimp only [Tsmall, tensorProd, wireTensor] at i₁ ⊢
        rw [Fin.append_left]
        fin_cases i₁ <;> simp
      · dsimp only [Tsmall, tensorProd, wireTensor] at i₂ ⊢
        rw [Fin.append_right]
        fin_cases i₂ <;> simp
    · intro j; fin_cases j <;> simp [wireTensor]
    · let M : (y : Y) →
          (((j : {j : Fin Tbig.numLegs // Tbig.loc j = y}) → Fin (Tbig.dim j.1)) →
            ((i : {i : Fin Tsmall.numLegs // Tsmall.loc i = y}) → Fin (Tsmall.dim i.1)) →
            ZMod 2) :=
        fun y b a =>
          if ∀ j : {j : Fin Tbig.numLegs // Tbig.loc j = y},
              (b j).val =
                (a ⟨Fin.castAdd 2 j.1, by rw [(hloc_match j.1).1, j.2]⟩).val * 2 ^ w +
                (a ⟨Fin.natAdd 2 j.1, by rw [(hloc_match j.1).2, j.2]⟩).val
          then 1 else 0
      refine ⟨M, fun b => ?_⟩
      let targetA : (i : Fin Tsmall.numLegs) → Fin (Tsmall.dim i) := fun i =>
        if h : i.val < 2 then
          ⟨(b ⟨i.val, by rw [hnb]; exact h⟩).val / 2 ^ w, by
            have hb : (b ⟨i.val, by rw [hnb]; exact h⟩).val < 2 ^ (w + 1) := by
              rw [← hdim_B ⟨i.val, h⟩]
              exact (b ⟨i.val, by rw [hnb]; exact h⟩).isLt
            have hdim_i : Tsmall.dim i = 2 := by
              have hidx : i = Fin.castAdd (wireTensor u v w).numLegs ⟨i.val, h⟩ := Fin.ext rfl
              rw [hidx]; exact hdim_L ⟨i.val, h⟩
            rw [hdim_i]
            exact Nat.div_lt_of_lt_mul (by linarith)⟩
        else
          ⟨(b ⟨i.val - 2, by
              have hi : i.val < 4 := by rw [← hns]; exact i.isLt
              rw [hnb]; omega⟩).val % 2 ^ w, by
            have hi : i.val < 4 := by rw [← hns]; exact i.isLt
            have hdim_i : Tsmall.dim i = 2 ^ w := by
              have hidx : i = Fin.natAdd (wireTensor u v 1).numLegs ⟨i.val - 2, by
                  rw [hnw]; omega⟩ := Fin.ext (by simp [hn1]; omega)
              rw [hidx]
              exact hdim_R ⟨i.val - 2, by omega⟩
            rw [hdim_i]
            exact Nat.mod_lt _ hw_pos⟩
      have htargetA_L : ∀ (k : Fin 2) (i : Fin Tsmall.numLegs), i.val = k.val →
          (targetA i).val = (b k).val / 2 ^ w := fun k i hi => by
        have hlt : i.val < 2 := hi ▸ k.isLt
        dsimp only [targetA]
        rw [dif_pos hlt]
        have hfeq : (⟨i.val, by rw [hnb]; exact hlt⟩ : Fin Tbig.numLegs) =
            ⟨k.val, by rw [hnb]; exact k.isLt⟩ := Fin.ext hi
        rw [hfeq]
        rfl
      have htargetA_R : ∀ (k : Fin 2) (i : Fin Tsmall.numLegs), i.val = 2 + k.val →
          (targetA i).val = (b k).val % 2 ^ w := fun k i hi => by
        have hlt : ¬ i.val < 2 := by omega
        dsimp only [targetA]
        rw [dif_neg hlt]
        have hfeq : (⟨i.val - 2, by
              have hi4 : i.val < 4 := by rw [← hns]; exact i.isLt
              rw [hnb]; omega⟩ : Fin Tbig.numLegs) =
            ⟨k.val, by rw [hnb]; exact k.isLt⟩ := Fin.ext (by dsimp; omega)
        rw [hfeq]
        rfl
      have hprod : ∀ a : (i : Fin Tsmall.numLegs) → Fin (Tsmall.dim i),
          (∏ y ∈ ({u, v} : Finset Y), M y (fun j => b j.1) (fun i => a i.1)) =
          if a = targetA then 1 else 0 := by
        intro a
        by_cases ha : a = targetA
        · subst ha; rw [if_pos rfl]
          exact Finset.prod_eq_one fun y _ => if_pos fun j => by
            rw [htargetA_L j.1 _ rfl, htargetA_R j.1 _ rfl, mul_comm, Nat.div_add_mod]
        · rw [if_neg ha]
          have hne : ∃ i, a i ≠ targetA i := by
            by_contra h; push Not at h; exact ha (funext h)
          rcases hne with ⟨i₀, hi₀⟩
          have hfail : ∃ k : Fin 2, (b k).val ≠
              (a (Fin.castAdd 2 k)).val * 2 ^ w + (a (Fin.natAdd 2 k)).val := by
            revert hi₀
            refine Fin.addCases (fun (k : Fin 2) => ?_) (fun (k : Fin 2) => ?_) i₀
            · intro hi₀
              refine ⟨k, fun heq => hi₀ ?_⟩
              have hr : (a (Fin.natAdd 2 k)).val < 2 ^ w := by
                change (a (Fin.natAdd (wireTensor u v 1).numLegs k)).val < 2 ^ w
                rw [← hdim_R k]
                exact (a (Fin.natAdd (wireTensor u v 1).numLegs k)).isLt
              ext
              have := congrArg (· / 2 ^ w) heq
              rw [Nat.add_comm ((a (Fin.castAdd 2 k)).val * 2 ^ w),
                Nat.add_mul_div_right _ _ hw_pos, Nat.div_eq_of_lt hr, zero_add] at this
              rw [htargetA_L k (Fin.castAdd (wireTensor u v w).numLegs k) rfl]
              exact this.symm
            · intro hi₀
              refine ⟨k, fun heq => hi₀ ?_⟩
              have hr : (a (Fin.natAdd 2 k)).val < 2 ^ w := by
                change (a (Fin.natAdd (wireTensor u v 1).numLegs k)).val < 2 ^ w
                rw [← hdim_R k]
                exact (a (Fin.natAdd (wireTensor u v 1).numLegs k)).isLt
              ext
              have := congrArg (· % 2 ^ w) heq
              simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr] at this
              rw [htargetA_R k (Fin.natAdd (wireTensor u v 1).numLegs k) rfl]
              exact this.symm
          rcases hfail with ⟨k₀, hk₀⟩
          have hmem : Tbig.loc k₀ ∈ ({u, v} : Finset Y) := by
            fin_cases k₀ <;> simp [Tbig, wireTensor]
          refine Finset.prod_eq_zero hmem (if_neg ?_)
          intro h
          exact hk₀ (h ⟨k₀, rfl⟩)
      rw [Finset.sum_eq_single targetA]
      · rw [hprod targetA, if_pos rfl, mul_one]
        change Tbig.entry b = Tsmall.entry targetA
        simp only [Tbig, Tsmall, tensorProd, wireTensor]
        let zb : Fin Tbig.numLegs := ⟨0, by rw [hnb]; omega⟩
        let ob : Fin Tbig.numLegs := ⟨1, by rw [hnb]; omega⟩
        let z0 : Fin (wireTensor u v 1).numLegs := ⟨0, by rw [hn1]; omega⟩
        let o0 : Fin (wireTensor u v 1).numLegs := ⟨1, by rw [hn1]; omega⟩
        let z2 : Fin (wireTensor u v w).numLegs := ⟨0, by rw [hnw]; omega⟩
        let o2 : Fin (wireTensor u v w).numLegs := ⟨1, by rw [hnw]; omega⟩
        have ht0 : (targetA (Fin.castAdd (wireTensor u v w).numLegs z0)).val =
            (b zb).val / 2 ^ w := htargetA_L 0 _ (by simp [z0])
        have ht1 : (targetA (Fin.castAdd (wireTensor u v w).numLegs o0)).val =
            (b ob).val / 2 ^ w := htargetA_L 1 _ (by simp [o0])
        have ht2 : (targetA (Fin.natAdd (wireTensor u v 1).numLegs z2)).val =
            (b zb).val % 2 ^ w := htargetA_R 0 _ (by simp [z2, hn1])
        have ht3 : (targetA (Fin.natAdd (wireTensor u v 1).numLegs o2)).val =
            (b ob).val % 2 ^ w := htargetA_R 1 _ (by simp [o2, hn1])
        change (if (b zb).val = (b ob).val then (1 : ZMod 2) else 0) =
          (if (targetA (Fin.castAdd (wireTensor u v w).numLegs z0)).val =
              (targetA (Fin.castAdd (wireTensor u v w).numLegs o0)).val then 1 else 0) *
          (if (targetA (Fin.natAdd (wireTensor u v 1).numLegs z2)).val =
              (targetA (Fin.natAdd (wireTensor u v 1).numLegs o2)).val then 1 else 0)
        rw [ht0, ht1, ht2, ht3]
        by_cases h01 : (b zb).val = (b ob).val
        · simp [h01]
        · have hne : (b zb).val / 2 ^ w ≠ (b ob).val / 2 ^ w ∨
              (b zb).val % 2 ^ w ≠ (b ob).val % 2 ^ w := by
            by_contra h
            push Not at h
            apply h01
            rw [← Nat.div_add_mod (b zb).val (2 ^ w), ← Nat.div_add_mod (b ob).val (2 ^ w),
              h.1, h.2]
          rcases hne with hq | hr
          · simp [h01, hq]
          · simp [h01, hr]
      · intro a _ ha
        rw [hprod a, if_neg ha, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  · refine ⟨{u, v}, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp [wireTensor]
    · intro i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · dsimp only [Tsmall, tensorProd, wireTensor] at i₁ ⊢
        rw [Fin.append_left]
        fin_cases i₁ <;> simp
      · dsimp only [Tsmall, tensorProd, wireTensor] at i₂ ⊢
        rw [Fin.append_right]
        fin_cases i₂ <;> simp
    · let M : (y : Y) →
          (((j : {j : Fin Tsmall.numLegs // Tsmall.loc j = y}) → Fin (Tsmall.dim j.1)) →
            ((i : {i : Fin Tbig.numLegs // Tbig.loc i = y}) → Fin (Tbig.dim i.1)) →
            ZMod 2) :=
        fun y b a =>
          if ∀ i : {i : Fin Tbig.numLegs // Tbig.loc i = y},
              (a i).val =
                (b ⟨Fin.castAdd 2 i.1, by rw [(hloc_match i.1).1, i.2]⟩).val * 2 ^ w +
                (b ⟨Fin.natAdd 2 i.1, by rw [(hloc_match i.1).2, i.2]⟩).val
          then 1 else 0
      refine ⟨M, fun b => ?_⟩
      have hb_lt : ∀ k : Fin 2,
          (b (Fin.castAdd 2 k)).val * 2 ^ w + (b (Fin.natAdd 2 k)).val < 2 ^ (w + 1) := by
        intro k
        have h1 : (b (Fin.castAdd 2 k)).val < 2 := by
          change (b (Fin.castAdd (wireTensor u v w).numLegs k)).val < 2
          rw [← hdim_L k]
          exact (b (Fin.castAdd (wireTensor u v w).numLegs k)).isLt
        have h2 : (b (Fin.natAdd 2 k)).val < 2 ^ w := by
          change (b (Fin.natAdd (wireTensor u v 1).numLegs k)).val < 2 ^ w
          rw [← hdim_R k]
          exact (b (Fin.natAdd (wireTensor u v 1).numLegs k)).isLt
        have hle : (b (Fin.castAdd 2 k)).val ≤ 1 := Nat.lt_succ_iff.mp h1
        calc (b (Fin.castAdd 2 k)).val * 2 ^ w + (b (Fin.natAdd 2 k)).val
          _ ≤ 1 * 2 ^ w + (b (Fin.natAdd 2 k)).val := by gcongr
          _ < 2 * 2 ^ w := by omega
          _ = 2 ^ (w + 1) := hpow.symm
      let targetA : (i : Fin Tbig.numLegs) → Fin (Tbig.dim i) := fun i =>
        ⟨(b (Fin.castAdd 2 i)).val * 2 ^ w + (b (Fin.natAdd 2 i)).val, hb_lt i⟩
      have hprod : ∀ a : (i : Fin Tbig.numLegs) → Fin (Tbig.dim i),
          (∏ y ∈ ({u, v} : Finset Y), M y (fun j => b j.1) (fun i => a i.1)) =
          if a = targetA then 1 else 0 := by
        intro a
        by_cases ha : a = targetA
        · subst ha; rw [if_pos rfl]
          exact Finset.prod_eq_one fun y _ => if_pos fun _ => rfl
        · rw [if_neg ha]
          have hne : ∃ i, a i ≠ targetA i := by
            by_contra h; push Not at h; exact ha (funext h)
          rcases hne with ⟨i₀, hi₀⟩
          have hmem : Tbig.loc i₀ ∈ ({u, v} : Finset Y) := by
            fin_cases i₀ <;> simp [Tbig, wireTensor]
          refine Finset.prod_eq_zero hmem (if_neg ?_)
          intro h
          apply hi₀
          ext
          exact h ⟨i₀, rfl⟩
      rw [Finset.sum_eq_single targetA]
      · rw [hprod targetA, if_pos rfl, mul_one]
        change Tsmall.entry b = Tbig.entry targetA
        let z1 : Fin (wireTensor u v 1).numLegs := ⟨0, by rw [hn1]; omega⟩
        let o1 : Fin (wireTensor u v 1).numLegs := ⟨1, by rw [hn1]; omega⟩
        let zw : Fin (wireTensor u v w).numLegs := ⟨0, by rw [hnw]; omega⟩
        let ow : Fin (wireTensor u v w).numLegs := ⟨1, by rw [hnw]; omega⟩
        let b0 : Fin Tsmall.numLegs := Fin.castAdd (wireTensor u v w).numLegs z1
        let b1 : Fin Tsmall.numLegs := Fin.castAdd (wireTensor u v w).numLegs o1
        let b2 : Fin Tsmall.numLegs := Fin.natAdd (wireTensor u v 1).numLegs zw
        let b3 : Fin Tsmall.numLegs := Fin.natAdd (wireTensor u v 1).numLegs ow
        have hb2 : (b b2).val < 2 ^ w := by rw [← hdim_R zw]; exact (b b2).isLt
        have hb3 : (b b3).val < 2 ^ w := by rw [← hdim_R ow]; exact (b b3).isLt
        change ((if (b b0).val = (b b1).val then (1 : ZMod 2) else 0) *
            (if (b b2).val = (b b3).val then (1 : ZMod 2) else 0)) =
          if (b b0).val * 2 ^ w + (b b2).val = (b b1).val * 2 ^ w + (b b3).val
          then 1 else 0
        by_cases h01 : (b b0).val = (b b1).val <;> by_cases h23 : (b b2).val = (b b3).val
        · simp [h01, h23]
        · simp [h01, h23]
        · simp [h01, h23]
        · have hmul : (b b0).val * 2 ^ w + (b b2).val ≠ (b b1).val * 2 ^ w + (b b3).val := by
            intro heq
            apply h23
            have hmod := congrArg (· % 2 ^ w) heq
            simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb2,
              Nat.mod_eq_of_lt hb3] using hmod
          simp [h01, h23, hmul]
      · intro a _ ha
        rw [hprod a, if_neg ha, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h

lemma scalePrice_wireTensor {Y : Type*} [PseudoMetricSpace Y] {P : PlacedTensor Y → ℝ}
    {lam : ℝ} (hP : ScalePrice Y P lam) (u v : Y) :
    ∀ w : ℕ, P (wireTensor u v w) = (w : ℝ) * dist u v := by
  classical
  intro w
  induction w with
  | zero =>
    have h1 : IsLocalImage (scalarOne Y) (wireTensor u v 0) := by
      refine ⟨{u, v}, fun i => Fin.elim0 i, fun j => by fin_cases j <;> simp [wireTensor], ?_⟩
      refine ⟨fun y b _ => if y = u then 1 else 1, fun b => ?_⟩
      have hb : ∀ k : Fin 2, (b k).val = 0 := fun k => by
        have := (b k).isLt
        simp only [wireTensor, pow_zero] at this
        omega
      let a₀ : (i : Fin (scalarOne Y).numLegs) → Fin ((scalarOne Y).dim i) :=
        fun i => Fin.elim0 i
      have hsum1 : (∑ a : (i : Fin (scalarOne Y).numLegs) → Fin ((scalarOne Y).dim i),
          (scalarOne Y).entry a *
            ∏ y ∈ ({u, v} : Finset Y),
              (if y = u then (1 : ZMod 2) else 1)) = 1 := by
        rw [Finset.sum_eq_single a₀
          (s := Finset.univ)
          (fun a _ ha => absurd (funext fun i => Fin.elim0 i) ha)
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [scalarOne, a₀]
      rw [hsum1]
      simp [wireTensor, hb 0, hb 1]
    have h2 : IsLocalImage (wireTensor u v 0) (scalarOne Y) :=
      isLocalImage_scalarOne_singleSite _
    have hle := hP.localImage_le _ _ h1
    have hge := hP.localImage_le _ _ h2
    rw [hP.scalarOne_zero] at hle hge
    simp only [Nat.cast_zero, zero_mul]
    exact le_antisymm hle hge
  | succ w ih =>
    obtain ⟨h1, h2⟩ := wireTensor_split_equiv u v w
    have hle := hP.localImage_le _ _ h1
    have hge := hP.localImage_le _ _ h2
    rw [hP.tensorProd_add, hP.wire_dist, ih] at hle hge
    push_cast
    linarith

lemma isLocalImage_transport_one {Y : Type*} (T : PlacedTensor Y)
    (i₀ : Fin T.numLegs) (v : Y) (w : ℕ) (hdim : T.dim i₀ ≤ 2 ^ w) :
    IsLocalImage (tensorProd T (wireTensor (T.loc i₀) v w))
      { T with loc := Function.update T.loc i₀ v } := by
  classical
  let u := T.loc i₀
  let T' : PlacedTensor Y := { T with loc := Function.update T.loc i₀ v }
  let TW := tensorProd T (wireTensor u v w)
  have hnw : (wireTensor u v w).numLegs = 2 := rfl
  let z2 : Fin (wireTensor u v w).numLegs := ⟨0, by rw [hnw]; omega⟩
  let o2 : Fin (wireTensor u v w).numLegs := ⟨1, by rw [hnw]; omega⟩
  let supp := Finset.univ.image T.loc ∪ {u, v}
  have hs_in : ∀ i, TW.loc i ∈ supp := by
    intro i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · dsimp only [TW, tensorProd]; rw [Fin.append_left]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · dsimp only [TW, tensorProd, wireTensor] at i₂ ⊢
      rw [Fin.append_right]
      fin_cases i₂
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hs_out : ∀ j, T'.loc j ∈ supp := by
    intro j
    by_cases hj : j = i₀
    · simp only [T', hj, Function.update_self]
      exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · simp only [T', Function.update_of_ne hj]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let M : (y : Y) →
      (((j : {j : Fin T'.numLegs // T'.loc j = y}) → Fin (T'.dim j.1)) →
        ((i : {i : Fin TW.numLegs // TW.loc i = y}) → Fin (TW.dim i.1)) → ZMod 2) :=
    fun y b a =>
      if (∀ j : {j : Fin T'.numLegs // T'.loc j = y},
          if hj : j.1 = i₀ then
            (b j).val = (a ⟨Fin.natAdd T.numLegs o2, by
              have hvy : v = y := by simpa [T', hj] using j.2
              dsimp only [TW, tensorProd]
              rw [Fin.append_right]
              simp [wireTensor, o2, hvy]⟩).val
          else
            (b j).val = (a ⟨Fin.castAdd (wireTensor u v w).numLegs j.1, by
              have hty : T.loc j.1 = y := by simpa [T', Function.update_of_ne hj] using j.2
              dsimp only [TW, tensorProd]; rw [Fin.append_left]; exact hty⟩).val) ∧
         (∀ hu : u = y,
          (a ⟨Fin.castAdd (wireTensor u v w).numLegs i₀, by
            dsimp only [TW, tensorProd]; rw [Fin.append_left]; exact hu⟩).val =
          (a ⟨Fin.natAdd T.numLegs z2, by
            dsimp only [TW, tensorProd]
            rw [Fin.append_right]
            simp [wireTensor, z2, hu]⟩).val)
      then 1 else 0
  refine ⟨supp, hs_in, hs_out, M, fun b => ?_⟩
  let targetA : (i : Fin TW.numLegs) → Fin (TW.dim i) :=
    Fin.addCases (motive := fun i => Fin (TW.dim i))
      (fun i₁ => ⟨(b i₁).val, by
        dsimp only [TW, tensorProd]; rw [Fin.append_left]; exact (b i₁).isLt⟩)
      (fun i₂ => ⟨(b i₀).val, by
        have hb0 : (b i₀).val < 2 ^ w := lt_of_lt_of_le (b i₀).isLt hdim
        dsimp only [TW, tensorProd]; rw [Fin.append_right]; exact hb0⟩)
  have htA_L : ∀ i₁ : Fin T.numLegs,
      (targetA (Fin.castAdd (wireTensor u v w).numLegs i₁)).val = (b i₁).val := fun i₁ => by
    dsimp only [targetA]
    rw [Fin.addCases_left]
  have htA_R : ∀ i₂ : Fin (wireTensor u v w).numLegs,
      (targetA (Fin.natAdd T.numLegs i₂)).val = (b i₀).val := fun i₂ => by
    dsimp only [targetA]
    rw [Fin.addCases_right]
  have hprod : ∀ a : (i : Fin TW.numLegs) → Fin (TW.dim i),
      TW.entry a * (∏ y ∈ supp, M y (fun j => b j.1) (fun i => a i.1)) =
      if a = targetA then TW.entry targetA else 0 := by
    intro a
    by_cases ha : a = targetA
    · subst ha
      rw [if_pos rfl]
      have hp1 : (∏ y ∈ supp, M y (fun j => b j.1) (fun i => targetA i.1)) = 1 := by
        refine Finset.prod_eq_one fun y _ => if_pos ⟨fun j => ?_, fun _ => ?_⟩
        · by_cases hj : j.1 = i₀
          · rw [dif_pos hj, htA_R]
            exact congrArg (fun k => (b k).val) hj
          · rw [dif_neg hj, htA_L]
        · rw [htA_L, htA_R]
      rw [hp1, mul_one]
    · rw [if_neg ha]
      by_contra hnz
      have hmul_ne : TW.entry a ≠ 0 ∧ (∏ y ∈ supp, M y (fun j => b j.1) (fun i => a i.1)) ≠ 0 :=
        mul_ne_zero_iff.mp hnz
      have hwire_eq : (a (Fin.natAdd T.numLegs z2)).val = (a (Fin.natAdd T.numLegs o2)).val := by
        have hwa : (wireTensor u v w).entry
            (fun i₂ => ⟨(a (Fin.natAdd T.numLegs i₂)).val, by
              simpa [TW, tensorProd, Fin.append_right] using
                (a (Fin.natAdd T.numLegs i₂)).isLt⟩) ≠ 0 := by
          intro h0
          apply hmul_ne.1
          change T.entry _ * _ = 0
          rw [h0, mul_zero]
        dsimp only [wireTensor] at hwa
        by_contra hne
        exact hwa (if_neg hne)
      have hM_all : ∀ y ∈ supp, M y (fun j => b j.1) (fun i => a i.1) = 1 := by
        intro y hy
        by_contra hne
        dsimp only [M] at hne
        split_ifs at hne with h
        · exact absurd rfl hne
        · exact hmul_ne.2 (Finset.prod_eq_zero hy (by dsimp only [M]; exact if_neg h))
      have hMu : (a (Fin.castAdd (wireTensor u v w).numLegs i₀)).val =
          (a (Fin.natAdd T.numLegs z2)).val := by
        have h1 := hM_all u (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        dsimp [M] at h1
        split_ifs at h1 with hcond
        · exact hcond.2 rfl
        · exact absurd h1 (by decide)
      have hMv : (b i₀).val = (a (Fin.natAdd T.numLegs o2)).val := by
        have h1 := hM_all v
          (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        dsimp [M] at h1
        split_ifs at h1 with hcond
        · have hj := hcond.1 ⟨i₀, by simp [T']⟩
          simpa using hj
        · exact absurd h1 (by decide)
      have hM_other : ∀ j : Fin T.numLegs, j ≠ i₀ →
          (b j).val = (a (Fin.castAdd (wireTensor u v w).numLegs j)).val := by
        intro j hj
        have hmem : T.loc j ∈ supp :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have h1 := hM_all (T.loc j) hmem
        dsimp [M] at h1
        split_ifs at h1 with hcond
        · have hj' := hcond.1 ⟨j, by simp [T', Function.update_of_ne hj]⟩
          simpa [hj] using hj'
        · exact absurd h1 (by decide)
      apply ha
      funext i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · ext
        by_cases hi0 : i₁ = i₀
        · subst hi0
          rw [htA_L, hMu, hwire_eq, ← hMv]
        · rw [htA_L]
          exact (hM_other i₁ hi0).symm
      · ext
        rw [htA_R i₂]
        fin_cases i₂
        · change (a (Fin.natAdd T.numLegs z2)).val = (b i₀).val
          rw [hwire_eq, ← hMv]
        · change (a (Fin.natAdd T.numLegs o2)).val = (b i₀).val
          exact hMv.symm
  calc T'.entry b
    _ = T.entry b := rfl
    _ = TW.entry targetA := by
          change T.entry b = T.entry _ * (wireTensor u v w).entry _
          have h1 : (fun i => (⟨(targetA (Fin.castAdd (wireTensor u v w).numLegs i)).val, by
              simpa [TW, tensorProd, Fin.append_left] using
                (targetA (Fin.castAdd (wireTensor u v w).numLegs i)).isLt⟩ :
              Fin (T.dim i))) = b := by
            funext i; ext; exact htA_L i
          have h2 : (wireTensor u v w).entry (fun i₂ =>
              ⟨(targetA (Fin.natAdd T.numLegs i₂)).val, by
                simpa [TW, tensorProd, Fin.append_right] using
                  (targetA (Fin.natAdd T.numLegs i₂)).isLt⟩) = 1 := by
            dsimp only [wireTensor]
            rw [if_pos]
            change (targetA (Fin.natAdd T.numLegs z2)).val =
              (targetA (Fin.natAdd T.numLegs o2)).val
            rw [htA_R z2, htA_R o2]
          rw [h1, h2, mul_one]
    _ = ∑ a, (if a = targetA then TW.entry targetA else 0) := by simp
    _ = ∑ a, TW.entry a * ∏ y ∈ supp, M y (fun j => b j.1) (fun i => a i.1) := by
          refine Finset.sum_congr rfl fun a _ => (hprod a).symm

lemma scalePrice_transport_le {Y : Type*} [PseudoMetricSpace Y] {P : PlacedTensor Y → ℝ}
    {lam : ℝ} (hP : ScalePrice Y P lam) (T : PlacedTensor Y) (loc' : Fin T.numLegs → Y)
    (w : Fin T.numLegs → ℕ) (hw : ∀ i, T.dim i ≤ 2 ^ w i) :
    P { T with loc := loc' } ≤ P T + ∑ i : Fin T.numLegs, (w i : ℝ) * dist (T.loc i) (loc' i) := by
  classical
  let pref : ℕ → Fin T.numLegs → Y := fun k i => if i.val < k then loc' i else T.loc i
  have hstep : ∀ k : ℕ, k ≤ T.numLegs →
      P { T with loc := pref k } ≤ P T +
        ∑ i : Fin T.numLegs, if i.val < k then (w i : ℝ) * dist (T.loc i) (loc' i) else 0 := by
    intro k hk
    induction k with
    | zero =>
      have hp0 : { T with loc := pref 0 } = T := by
        refine placedTensor_eq_of_parts rfl (fun i => by simp [pref]) (fun _ => rfl) (fun _ => rfl)
      simp [hp0]
    | succ k ih =>
      have hk_lt : k < T.numLegs := Nat.lt_of_succ_le hk
      let i₀ : Fin T.numLegs := ⟨k, hk_lt⟩
      have ihk := ih (Nat.le_of_lt hk_lt)
      have hupd : pref (k + 1) = Function.update (pref k) i₀ (loc' i₀) := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [pref, i₀]
        · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
          have hlt : (i.val < k + 1) ↔ (i.val < k) := by omega
          simp [pref, Function.update_of_ne hi, hlt]
      let Tk : PlacedTensor Y := { T with loc := pref k }
      have himg := isLocalImage_transport_one Tk i₀ (loc' i₀) (w i₀) (hw i₀)
      have hle := hP.localImage_le _ _ himg
      rw [hP.tensorProd_add, scalePrice_wireTensor hP] at hle
      have hloc_k : Tk.loc i₀ = T.loc i₀ := by simp [Tk, pref, i₀]
      have hT_eq : { T with loc := pref (k + 1) } =
          { Tk with loc := Function.update Tk.loc i₀ (loc' i₀) } := by
        refine placedTensor_eq_of_parts rfl (fun i => ?_) (fun _ => rfl) (fun _ => rfl)
        dsimp only [Tk]
        exact congrFun hupd i
      rw [hT_eq]
      have hsum : (∑ i : Fin T.numLegs,
            if i.val < k + 1 then (w i : ℝ) * dist (T.loc i) (loc' i) else 0) =
          (∑ i : Fin T.numLegs,
            if i.val < k then (w i : ℝ) * dist (T.loc i) (loc' i) else 0) +
            (w i₀ : ℝ) * dist (T.loc i₀) (loc' i₀) := by
        have hsplit : ∀ i : Fin T.numLegs,
            (if i.val < k + 1 then (w i : ℝ) * dist (T.loc i) (loc' i) else 0) =
            (if i.val < k then (w i : ℝ) * dist (T.loc i) (loc' i) else 0) +
              (if i = i₀ then (w i₀ : ℝ) * dist (T.loc i₀) (loc' i₀) else 0) := by
          intro i
          by_cases hi : i = i₀
          · subst hi; simp [i₀]
          · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
            have hlt : (i.val < k + 1) ↔ (i.val < k) := by omega
            simp [hi, hlt]
        simp_rw [hsplit, Finset.sum_add_distrib]
        simp
      rw [hsum]
      rw [hloc_k] at hle
      linarith [hle, ihk]
  have hfull := hstep T.numLegs le_rfl
  have hpfull : { T with loc := pref T.numLegs } = { T with loc := loc' } := by
    refine placedTensor_eq_of_parts rfl (fun i => by simp [pref, i.isLt]) (fun _ => rfl)
      (fun _ => rfl)
  rw [hpfull] at hfull
  have hsum_full : (∑ i : Fin T.numLegs,
      if i.val < T.numLegs then (w i : ℝ) * dist (T.loc i) (loc' i) else 0) =
      ∑ i : Fin T.numLegs, (w i : ℝ) * dist (T.loc i) (loc' i) :=
    Finset.sum_congr rfl fun i _ => if_pos i.isLt
  rwa [hsum_full] at hfull

lemma scalePrice_bound_from_base {Y : Type*} [PseudoMetricSpace Y] {P : PlacedTensor Y → ℝ}
    {lam : ℝ} (hP : ScalePrice Y P lam) (z₀ : Y) (T : PlacedTensor Y)
    (w : Fin T.numLegs → ℕ) (hw : ∀ i, T.dim i ≤ 2 ^ w i) :
    P T ≤ ∑ i : Fin T.numLegs, (w i : ℝ) * dist z₀ (T.loc i) := by
  let T₀ := mapTensorLoc (fun _ => z₀) T
  have hT₀ : P T₀ = 0 :=
    le_antisymm ((hP.localImage_le _ _ (isLocalImage_singleSite_from_scalarOne z₀ T)).trans_eq
      hP.scalarOne_zero) (hP.nonneg _)
  have htr := scalePrice_transport_le hP T₀ T.loc w hw
  have hT_eq : { T₀ with loc := T.loc } = T :=
    placedTensor_eq_of_parts rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rw [hT_eq, hT₀, zero_add] at htr
  change P T ≤ ∑ i : Fin T.numLegs, (w i : ℝ) * dist z₀ (T.loc i) at htr
  exact htr

lemma scalePrice_induced {V Y : Type*} [pmY : PseudoMetricSpace Y] {P : PlacedTensor Y → ℝ}
    {lam : ℝ} (hP : @ScalePrice Y pmY P lam) (f : V → Y) :
    @ScalePrice V (@PseudoMetricSpace.induced V Y f pmY) (fun T => P (mapTensorLoc f T))
      lam :=
  letI := @PseudoMetricSpace.induced V Y f pmY
  { lam_pos := hP.lam_pos
    nonneg := fun T => hP.nonneg (mapTensorLoc f T)
    scalarOne_zero := by rw [mapTensorLoc_scalarOne, hP.scalarOne_zero]
    tensorProd_add := fun T₁ T₂ => by
      rw [mapTensorLoc_tensorProd, hP.tensorProd_add]
    localImage_le := fun T₁ T₂ h => hP.localImage_le _ _ (isLocalImage_mapLoc f h)
    sum_log := by
      intro m n hm loc dim hdim entries hE hSum
      exact hP.sum_log hm (f ∘ loc) dim hdim entries hE hSum
    wire_dist := fun u v => by
      rw [mapTensorLoc_wireTensor, hP.wire_dist]
      rfl }

/-! ### Section 3B (`geometry.md §5.1`): Spanning-Tree Change of Scale `(10)` -/

@[reducible] private def vecNumLegs : ℕ → ℕ → ℕ
  | 0, _ => 0
  | N + 1, n => vecNumLegs N n + n

private def vecLoc {Y : Type*} : ∀ (N n : ℕ), (Fin n → Y) → Fin (vecNumLegs N n) → Y
  | 0, _, _ => Fin.elim0
  | N + 1, n, loc => Fin.append (vecLoc N n loc) loc

private def vecDim : ∀ (N n : ℕ), (Fin n → ℕ) → Fin (vecNumLegs N n) → ℕ
  | 0, _, _ => Fin.elim0
  | N + 1, n, dim => Fin.append (vecDim N n dim) dim

private def vecTensorProd {Y : Type*} :
    ∀ {N : ℕ}, (Fin N → PlacedTensor Y) → PlacedTensor Y
  | 0, _ => scalarOne Y
  | _ + 1, Ts => tensorProd (vecTensorProd (fun t => Ts t.castSucc)) (Ts (Fin.last _))

private lemma vecTensorProd_price {Y : Type*} [PseudoMetricSpace Y] {P : PlacedTensor Y → ℝ}
    {lam : ℝ} (hP : ScalePrice Y P lam) :
    ∀ {N : ℕ} (Ts : Fin N → PlacedTensor Y), P (vecTensorProd Ts) = ∑ t : Fin N, P (Ts t)
  | 0, _ => by simp [vecTensorProd, hP.scalarOne_zero]
  | N + 1, Ts => by
      simp only [vecTensorProd, hP.tensorProd_add, vecTensorProd_price hP, Fin.sum_univ_castSucc]

private def vecIndexEquiv (N n : ℕ) (dim : Fin n → ℕ) :
    ((i : Fin (vecNumLegs N n)) → Fin (vecDim N n dim i)) ≃
      ((t : Fin N) → ((i : Fin n) → Fin (dim i))) :=
  match N with
  | 0 =>
    { toFun := fun _ t => Fin.elim0 t
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun a => funext fun i => Fin.elim0 i
      right_inv := fun g => funext fun t => Fin.elim0 t }
  | N + 1 =>
    let ih := vecIndexEquiv N n dim
    let toFun : ((i : Fin (vecNumLegs (N + 1) n)) → Fin (vecDim (N + 1) n dim i)) →
        ((t : Fin (N + 1)) → ((i : Fin n) → Fin (dim i))) := fun a =>
      Fin.snoc
        (ih (fun i => ⟨(a (Fin.castAdd n i)).val, by
          simpa [vecDim, Fin.append_left] using (a (Fin.castAdd n i)).isLt⟩))
        (fun j => ⟨(a (Fin.natAdd (vecNumLegs N n) j)).val, by
          simpa [vecDim, Fin.append_right] using (a (Fin.natAdd (vecNumLegs N n) j)).isLt⟩)
    let invFun : ((t : Fin (N + 1)) → ((i : Fin n) → Fin (dim i))) →
        ((i : Fin (vecNumLegs (N + 1) n)) → Fin (vecDim (N + 1) n dim i)) := fun g =>
      Fin.addCases (motive := fun i => Fin (vecDim (N + 1) n dim i))
        (fun i => ⟨(ih.symm (fun t => g t.castSucc) i).val, by
          simp [vecDim, Fin.append_left]⟩)
        (fun j => ⟨(g (Fin.last N) j).val, by
          simp [vecDim, Fin.append_right]⟩)
    { toFun := toFun
      invFun := invFun
      left_inv := fun a => by
        funext i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · ext
          have hsn : (fun t : Fin N => toFun a t.castSucc) =
              ih (fun i => ⟨(a (Fin.castAdd n i)).val, by
                simpa [vecDim, Fin.append_left] using (a (Fin.castAdd n i)).isLt⟩) := by
            funext t
            dsimp only [toFun]
            rw [Fin.snoc_castSucc]
          dsimp [toFun, invFun]
          rw [Fin.addCases_left]
          dsimp
          change (ih.symm (fun t : Fin N => toFun a t.castSucc) i₁).val = _
          rw [hsn, ih.symm_apply_apply]
        · ext; dsimp [toFun, invFun]; rw [Fin.addCases_right]; simp [Fin.snoc_last]
      right_inv := fun g => by
        funext t
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · funext j; ext; dsimp [toFun, invFun]; simp [Fin.snoc_last, Fin.addCases_right]
        · dsimp [toFun, invFun]
          rw [Fin.snoc_castSucc]
          have hsub : (fun i : Fin (vecNumLegs N n) =>
              (⟨(invFun g (Fin.castAdd n i)).val, by
                simpa [vecDim, Fin.append_left] using (invFun g (Fin.castAdd n i)).isLt⟩ :
                Fin (vecDim N n dim i))) =
              ih.symm (fun t => g t.castSucc) := by
            funext i; ext; dsimp [invFun]; rw [Fin.addCases_left]
          rw [hsub, ih.apply_symm_apply] }

private structure SameFormatVec {Y : Type*} (N n : ℕ) (loc : Fin n → Y) (dim : Fin n → ℕ)
    (Ts : Fin N → PlacedTensor Y) : Prop where
  num_eq : ∀ t, (Ts t).numLegs = n
  loc_eq : ∀ t i, (Ts t).loc i = loc (Fin.cast (num_eq t) i)
  dim_eq : ∀ t i, (Ts t).dim i = dim (Fin.cast (num_eq t) i)

private lemma vecTensorProd_sameFormat {Y : Type*} {N n : ℕ} {loc : Fin n → Y} {dim : Fin n → ℕ}
    (hdim : ∀ i, 0 < dim i) (entries : Fin N → ((i : Fin n) → Fin (dim i)) → ZMod 2)
    (hE : ∀ t, ∃ a, entries t a ≠ 0) :
    let Ts : Fin N → PlacedTensor Y := fun t => ⟨n, loc, dim, hdim, entries t, hE t⟩
    ∃ (hnum : (vecTensorProd Ts).numLegs = vecNumLegs N n)
      (_ : ∀ i, (vecTensorProd Ts).loc i = vecLoc N n loc (Fin.cast hnum i))
      (hdim' : ∀ i, (vecTensorProd Ts).dim i = vecDim N n dim (Fin.cast hnum i)),
      ∀ a : (i : Fin (vecNumLegs N n)) → Fin (vecDim N n dim i),
        (vecTensorProd Ts).entry (fun i =>
          Fin.cast (hdim' i).symm (a (Fin.cast hnum i))) =
        ∏ t : Fin N, entries t (vecIndexEquiv N n dim a t) := by
  induction N with
  | zero =>
    intro Ts
    refine ⟨rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun a => by
      simp [vecTensorProd, scalarOne]⟩
  | succ N ih =>
    intro Ts
    have ih' := ih (fun t => entries t.castSucc) (fun t => hE t.castSucc)
    rcases ih' with ⟨hnum0, hloc0, hdim0, hent0⟩
    have hnum : (vecTensorProd Ts).numLegs = vecNumLegs (N + 1) n := by
      change (vecTensorProd (fun t => Ts t.castSucc)).numLegs + n = vecNumLegs N n + n
      rw [hnum0]
    have hloc : ∀ i, (vecTensorProd Ts).loc i = vecLoc (N + 1) n loc (Fin.cast hnum i) := by
      intro i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · have hcast : Fin.cast hnum (Fin.castAdd (Ts (Fin.last N)).numLegs i₁) =
            Fin.castAdd n (Fin.cast hnum0 i₁) := Fin.ext rfl
        rw [hcast]
        simp only [vecTensorProd, tensorProd, Fin.append_left]
        rw [hloc0 i₁]
        simp [vecLoc, Fin.append_left]
      · have hcast : Fin.cast hnum
            (Fin.natAdd (vecTensorProd (fun t => Ts t.castSucc)).numLegs i₂) =
            Fin.natAdd (vecNumLegs N n) i₂ := by
          ext
          change (vecTensorProd (fun t => Ts t.castSucc)).numLegs + i₂.val =
            vecNumLegs N n + i₂.val
          rw [hnum0]
        rw [hcast]
        simp only [vecTensorProd, tensorProd, Fin.append_right]
        simp [vecLoc, Fin.append_right, Ts]
    have hdim' : ∀ i, (vecTensorProd Ts).dim i = vecDim (N + 1) n dim (Fin.cast hnum i) := by
      intro i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · have hcast : Fin.cast hnum (Fin.castAdd (Ts (Fin.last N)).numLegs i₁) =
            Fin.castAdd n (Fin.cast hnum0 i₁) := Fin.ext rfl
        rw [hcast]
        simp only [vecTensorProd, tensorProd, Fin.append_left]
        rw [hdim0 i₁]
        simp [vecDim, Fin.append_left]
      · have hcast : Fin.cast hnum
            (Fin.natAdd (vecTensorProd (fun t => Ts t.castSucc)).numLegs i₂) =
            Fin.natAdd (vecNumLegs N n) i₂ := by
          ext
          change (vecTensorProd (fun t => Ts t.castSucc)).numLegs + i₂.val =
            vecNumLegs N n + i₂.val
          rw [hnum0]
        rw [hcast]
        simp only [vecTensorProd, tensorProd, Fin.append_right]
        simp [vecDim, Fin.append_right, Ts]
    refine ⟨hnum, hloc, hdim', ?_⟩
    intro a
    change (vecTensorProd (fun t => Ts t.castSucc)).entry
        (fun i => ⟨(Fin.cast (hdim' (Fin.castAdd n i)).symm
            (a (Fin.cast hnum (Fin.castAdd n i)))).val, by
          simpa [vecTensorProd, tensorProd, Fin.append_left, Ts] using
            (Fin.cast (hdim' (Fin.castAdd n i)).symm
              (a (Fin.cast hnum (Fin.castAdd n i)))).isLt⟩) *
        entries (Fin.last N) (fun j : Fin n =>
          ⟨(Fin.cast (hdim' (Fin.natAdd (vecTensorProd (fun t => Ts t.castSucc)).numLegs j)).symm
              (a (Fin.cast hnum
                (Fin.natAdd (vecTensorProd (fun t => Ts t.castSucc)).numLegs j)))).val, by
            simpa [vecTensorProd, tensorProd, Fin.append_right, Ts] using
              (Fin.cast
                (hdim' (Fin.natAdd (vecTensorProd (fun t => Ts t.castSucc)).numLegs j)).symm
                (a (Fin.cast hnum
                  (Fin.natAdd (vecTensorProd (fun t => Ts t.castSucc)).numLegs j)))).isLt⟩) =
      ∏ t : Fin (N + 1), entries t (vecIndexEquiv (N + 1) n dim a t)
    let a0 : (i : Fin (vecNumLegs N n)) → Fin (vecDim N n dim i) := fun i =>
      ⟨(a (Fin.castAdd n i)).val, by
        simpa [vecDim, Fin.append_left] using (a (Fin.castAdd n i)).isLt⟩
    have hL : (fun i =>
        (⟨(Fin.cast (hdim' (Fin.castAdd n i)).symm
            (a (Fin.cast hnum (Fin.castAdd n i)))).val, by
          simpa [vecTensorProd, tensorProd, Fin.append_left, Ts] using
            (Fin.cast (hdim' (Fin.castAdd n i)).symm
              (a (Fin.cast hnum (Fin.castAdd n i)))).isLt⟩ :
          Fin ((vecTensorProd (fun t => Ts t.castSucc)).dim i))) =
        fun i => Fin.cast (hdim0 i).symm (a0 (Fin.cast hnum0 i)) := by
      funext i; ext; exact congrArg (fun x => (a x).val) (Fin.ext rfl)
    have hR : (fun j : Fin n =>
        (⟨(Fin.cast (hdim' (Fin.natAdd (vecTensorProd (fun t => Ts t.castSucc)).numLegs j)).symm
            (a (Fin.cast hnum
              (Fin.natAdd (vecTensorProd (fun t => Ts t.castSucc)).numLegs j)))).val, by
          simpa [vecTensorProd, tensorProd, Fin.append_right, Ts] using
            (Fin.cast
              (hdim' (Fin.natAdd (vecTensorProd (fun t => Ts t.castSucc)).numLegs j)).symm
              (a (Fin.cast hnum
                (Fin.natAdd (vecTensorProd (fun t => Ts t.castSucc)).numLegs j)))).isLt⟩ :
          Fin (dim j))) =
        vecIndexEquiv (N + 1) n dim a (Fin.last N) := by
      funext j; ext
      have h_last : (vecIndexEquiv (N + 1) n dim a (Fin.last N) j).val =
          (a (Fin.natAdd (vecNumLegs N n) j)).val := by
        have hsn : (vecIndexEquiv (N + 1) n dim a (Fin.last N) j).val =
            (Fin.snoc (α := fun _ : Fin (N + 1) => ((i : Fin n) → Fin (dim i)))
              (vecIndexEquiv N n dim a0)
              (fun k => ⟨(a (Fin.natAdd (vecNumLegs N n) k)).val, by
                simpa [vecDim, Fin.append_right] using
                  (a (Fin.natAdd (vecNumLegs N n) k)).isLt⟩) (Fin.last N) j).val := rfl
        rw [hsn, Fin.snoc_last]
      rw [h_last]
      exact congrArg (fun x => (a x).val) (Fin.ext (by
        change (vecTensorProd (fun t => Ts t.castSucc)).numLegs + j.val =
          vecNumLegs N n + j.val
        rw [hnum0]))
    rw [hL, hR, hent0 a0, Fin.prod_univ_castSucc]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    have ht : vecIndexEquiv (N + 1) n dim a t.castSucc = vecIndexEquiv N n dim a0 t := by
      have hsn : vecIndexEquiv (N + 1) n dim a t.castSucc =
          Fin.snoc (α := fun _ : Fin (N + 1) => ((i : Fin n) → Fin (dim i)))
            (vecIndexEquiv N n dim a0)
            (fun k => ⟨(a (Fin.natAdd (vecNumLegs N n) k)).val, by
              simpa [vecDim, Fin.append_right] using
                (a (Fin.natAdd (vecNumLegs N n) k)).isLt⟩) t.castSucc := rfl
      rw [hsn, Fin.snoc_castSucc]
    rw [ht]

private def histFun {N m : ℕ} (f : Fin N → Fin m) (j : Fin m) : ℕ :=
  (Finset.univ.filter (fun t => f t = j)).card

private lemma histFun_sum {N m : ℕ} (f : Fin N → Fin m) :
    ∑ j : Fin m, histFun f j = N := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    (fun t _ => Finset.mem_univ (f t))
  simpa [histFun] using h.symm

private lemma histFun_fiber_card :
    ∀ (N m : ℕ) (c : Fin m → ℕ), ∑ j : Fin m, c j = N →
      (∏ j : Fin m, Nat.factorial (c j)) *
        (Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c)).card =
        Nat.factorial N := by
  intro N
  induction N with
  | zero =>
    intro m c hc
    have hc0 : c = 0 := funext fun j => Nat.eq_zero_of_le_zero (by
      have := Finset.single_le_sum (fun x _ => Nat.zero_le (c x)) (Finset.mem_univ j)
      omega)
    subst hc0
    have hcard : (Finset.univ.filter (fun f : Fin 0 → Fin m => histFun f = 0)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨Fin.elim0, ?_⟩
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; funext t; exact Fin.elim0 t
      · intro hf; subst hf; funext j; simp [histFun]
    rw [hcard]
    simp
  | succ N ih =>
    intro m c hc
    classical
    let fiber := Finset.univ.filter (fun f : Fin (N + 1) → Fin m => histFun f = c)
    let subFiber : Fin m → Finset (Fin N → Fin m) := fun j =>
      Finset.univ.filter (fun g : Fin N → Fin m => histFun g = Function.update c j (c j - 1))
    let posJ := Finset.univ.filter (fun j : Fin m => 0 < c j)
    have hsnoc_hist : ∀ (g : Fin N → Fin m) (j k : Fin m),
        histFun (Fin.snoc g j) k = histFun g k + if j = k then 1 else 0 := by
      intro g j k
      simp only [histFun, Finset.card_filter]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hpart : fiber.card = ∑ j ∈ posJ, (subFiber j).card := by
      let e : fiber ≃ Σ j : posJ, { g : Fin N → Fin m // g ∈ subFiber j.1 } :=
        { toFun := fun ⟨f, hf⟩ =>
            let j := f (Fin.last N)
            let g : Fin N → Fin m := fun t => f t.castSucc
            have hfeq : histFun f = c := (Finset.mem_filter.mp hf).2
            have hfs : Fin.snoc g j = f := by
              funext t
              refine Fin.lastCases ?_ (fun t' => ?_) t
              · simp [Fin.snoc_last, j]
              · simp [Fin.snoc_castSucc, g]
            have hpos : j ∈ posJ := by
              simp only [posJ, Finset.mem_filter, Finset.mem_univ, true_and]
              have h0 := congrFun hfeq j
              rw [← hfs, hsnoc_hist, if_pos rfl] at h0
              omega
            ⟨⟨j, hpos⟩, ⟨g, by
              simp only [subFiber, Finset.mem_filter, Finset.mem_univ, true_and]
              funext k
              have h0 := congrFun hfeq k
              rw [← hfs, hsnoc_hist] at h0
              by_cases hjk : j = k
              · subst hjk; rw [Function.update_self]; rw [if_pos rfl] at h0; omega
              · rw [Function.update_of_ne (Ne.symm hjk)]; rw [if_neg hjk] at h0; omega⟩⟩
          invFun := fun ⟨⟨j, hj⟩, ⟨g, hg⟩⟩ =>
            ⟨Fin.snoc g j, by
              simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
              have hgeq : histFun g = Function.update c j (c j - 1) :=
                (Finset.mem_filter.mp hg).2
              have hcj : 0 < c j := (Finset.mem_filter.mp hj).2
              funext k
              rw [hsnoc_hist, congrFun hgeq k]
              by_cases hjk : j = k
              · subst hjk; rw [Function.update_self, if_pos rfl]; omega
              · rw [Function.update_of_ne (Ne.symm hjk), if_neg hjk, add_zero]⟩
          left_inv := fun ⟨f, _⟩ => by
            ext t
            refine Fin.lastCases ?_ (fun t' => ?_) t
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc]
          right_inv := fun ⟨⟨j, hj⟩, ⟨g, hg⟩⟩ => by
            have hext : ∀ j' (hj' : j' ∈ posJ) (g' : Fin N → Fin m) (hg' : g' ∈ subFiber j'),
                j' = j → (∀ t, g' t = g t) →
                (⟨⟨j', hj'⟩, ⟨g', hg'⟩⟩ : Σ x : posJ, { g : Fin N → Fin m // g ∈ subFiber x.1 }) =
                  ⟨⟨j, hj⟩, ⟨g, hg⟩⟩ := by
              rintro _ _ g' _ rfl hge
              have hg_eq : g' = g := funext hge
              subst hg_eq
              rfl
            exact hext _ _ _ _ (Fin.snoc_last _ _) fun t => Fin.snoc_castSucc _ _ _ }
      rw [← Fintype.card_coe fiber, Fintype.card_congr e, Fintype.card_sigma]
      rw [← Finset.sum_coe_sort posJ]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.card_coe]
    rw [hpart, Finset.mul_sum]
    have hterm : ∀ j ∈ posJ,
        (∏ k : Fin m, Nat.factorial (c k)) * (subFiber j).card = c j * Nat.factorial N := by
      intro j hj
      have hcj : 0 < c j := (Finset.mem_filter.mp hj).2
      have hsum_upd : ∑ k : Fin m, Function.update c j (c j - 1) k = N := by
        have hs := Finset.add_sum_erase Finset.univ (fun k => Function.update c j (c j - 1) k)
          (Finset.mem_univ j)
        have hs0 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ j)
        have hrem : (∑ k ∈ Finset.univ.erase j, Function.update c j (c j - 1) k) =
            ∑ k ∈ Finset.univ.erase j, c k :=
          Finset.sum_congr rfl fun k hk =>
            Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
        rw [Function.update_self, hrem] at hs
        omega
      have ihj := ih m (Function.update c j (c j - 1)) hsum_upd
      have hprod_upd : (∏ k : Fin m, Nat.factorial (c k)) =
          c j * ∏ k : Fin m, Nat.factorial (Function.update c j (c j - 1) k) := by
        have hp1 := Finset.mul_prod_erase Finset.univ (fun k => Nat.factorial (c k))
          (Finset.mem_univ j)
        have hp2 := Finset.mul_prod_erase Finset.univ
          (fun k => Nat.factorial (Function.update c j (c j - 1) k)) (Finset.mem_univ j)
        have hrem :
            (∏ k ∈ Finset.univ.erase j, Nat.factorial (Function.update c j (c j - 1) k)) =
            ∏ k ∈ Finset.univ.erase j, Nat.factorial (c k) :=
          Finset.prod_congr rfl fun k hk => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [Function.update_self, hrem] at hp2
        have hfac : Nat.factorial (c j) = c j * Nat.factorial (c j - 1) := by
          cases hcj' : c j with
          | zero => omega
          | succ d => simp [Nat.factorial_succ]
        calc ∏ k : Fin m, Nat.factorial (c k)
          _ = Nat.factorial (c j) * ∏ k ∈ Finset.univ.erase j, Nat.factorial (c k) := hp1.symm
          _ = (c j * Nat.factorial (c j - 1)) *
                ∏ k ∈ Finset.univ.erase j, Nat.factorial (c k) := by rw [hfac]
          _ = c j * (Nat.factorial (c j - 1) *
                ∏ k ∈ Finset.univ.erase j, Nat.factorial (c k)) := by ring
          _ = c j * ∏ k : Fin m, Nat.factorial (Function.update c j (c j - 1) k) := by rw [hp2]
      rw [hprod_upd, mul_assoc, ihj]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum_pos : ∑ j ∈ posJ, c j = N + 1 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => 0 < c j) c
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ 0 < c j), c j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have := (Finset.mem_filter.mp hj).2; omega
      change (∑ j ∈ posJ, c j) + _ = _ at hsplit
      rw [hzero, add_zero] at hsplit
      omega
    rw [hsum_pos, Nat.factorial_succ]

private lemma histFun_fiber_card_eq_multinomial (N m : ℕ) (c : Fin m → ℕ)
    (hc : ∑ j : Fin m, c j = N) :
    (Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c)).card =
      Nat.multinomial Finset.univ c := by
  have h1 := histFun_fiber_card N m c hc
  have h2 := Nat.multinomial_spec Finset.univ c
  rw [hc] at h2
  have hpos : 0 < ∏ j : Fin m, Nat.factorial (c j) :=
    Finset.prod_pos fun j _ => Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)

private noncomputable def permOfSameHist {N m : ℕ} {f f₀ : Fin N → Fin m}
    (h : histFun f = histFun f₀) :
    Equiv.Perm (Fin N) :=
  let hcard : ∀ j : Fin m, Fintype.card { x : Fin N // f x = j } =
      Fintype.card { x : Fin N // f₀ x = j } := fun j => by
    have hj := congrFun h j
    simpa only [Fintype.card_subtype, histFun] using hj
  (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun j => Fintype.equivOfCardEq (hcard j)).trans
      (Equiv.sigmaFiberEquiv f₀))

private lemma permOfSameHist_apply {N m : ℕ} {f f₀ : Fin N → Fin m}
    (h : histFun f = histFun f₀) (t : Fin N) : f₀ (permOfSameHist h t) = f t := by
  let hcard : ∀ j : Fin m, Fintype.card { x : Fin N // f x = j } =
      Fintype.card { x : Fin N // f₀ x = j } := fun j => by
    have hj := congrFun h j
    simpa only [Fintype.card_subtype, histFun] using hj
  let eMid := Equiv.sigmaCongrRight fun j => Fintype.equivOfCardEq (hcard j)
  let q := eMid ((Equiv.sigmaFiberEquiv f).symm t)
  have hq : f₀ (Equiv.sigmaFiberEquiv f₀ q) = q.1 := q.2.2
  exact hq

private lemma permOfSameHist_congr {N m : ℕ} {f₁ f₂ f₀ : Fin N → Fin m}
    (hf : f₁ = f₂) (h₁ : histFun f₁ = histFun f₀) (h₂ : histFun f₂ = histFun f₀) :
    permOfSameHist h₁ = permOfSameHist h₂ := by
  subst hf
  rfl

private lemma permOfSameHist_symm_self {N m : ℕ} {f₁ f₂ f₀ : Fin N → Fin m}
    (hf : f₁ = f₂) (h₁ : histFun f₁ = histFun f₀) (h₂ : histFun f₂ = histFun f₀)
    (t : Fin N) : (permOfSameHist h₁).symm (permOfSameHist h₂ t) = t := by
  subst hf
  simp

private def wirePairEquiv (E : ℕ) : (Fin E × Fin 2) ≃ Fin (2 * E) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  left_inv p := by
    ext1
    · ext; have := p.2.isLt; simp; omega
    · ext; have := p.2.isLt; simp; omega
  right_inv i := by
    ext; simp; omega

private noncomputable def pairWireArray {Y : Type*} (E : ℕ) (u v : Fin E → Y) (w : ℕ) :
    PlacedTensor Y where
  numLegs := 2 * E
  loc i :=
    let p := (wirePairEquiv E).symm i
    if p.2 = 0 then u p.1 else v p.1
  dim _ := 2 ^ w
  dim_pos _ := Nat.two_pow_pos w
  entry a :=
    letI := Classical.propDecidable
    if ∀ q : Fin E, (a (wirePairEquiv E (q, 0))).val = (a (wirePairEquiv E (q, 1))).val
    then 1 else 0
  nonZero := by
    classical
    refine ⟨fun _ => ⟨0, Nat.two_pow_pos w⟩, ?_⟩
    simp

private lemma wirePairEquiv_succ_castAdd {E : ℕ} (q : Fin E) (b : Fin 2) :
    wirePairEquiv (E + 1) (q.castSucc, b) = Fin.castAdd 2 (wirePairEquiv E (q, b)) :=
  Fin.ext rfl

private lemma wirePairEquiv_succ_natAdd {E : ℕ} (b : Fin 2) :
    wirePairEquiv (E + 1) (Fin.last E, b) = Fin.natAdd (2 * E) b :=
  Fin.ext rfl

private lemma scalePrice_pairWireArray_le {Y : Type*} [PseudoMetricSpace Y]
    {P : PlacedTensor Y → ℝ} {lam : ℝ} (hP : ScalePrice Y P lam) :
    ∀ {E : ℕ} (u v : Fin E → Y) (w : ℕ),
      P (pairWireArray E u v w) ≤ ∑ q : Fin E, (w : ℝ) * dist (u q) (v q) := by
  intro E
  induction E with
  | zero =>
    intro u v w
    have h0 : pairWireArray 0 u v w = scalarOne Y := by
      refine placedTensor_eq_of_parts rfl (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
        (fun b => ?_)
      simp [pairWireArray, scalarOne]
    simp [h0, hP.scalarOne_zero]
  | succ E ih =>
    intro u v w
    let T1 := pairWireArray E (fun q => u q.castSucc) (fun q => v q.castSucc) w
    let T2 := wireTensor (u (Fin.last E)) (v (Fin.last E)) w
    let Tbig := pairWireArray (E + 1) u v w
    have heq_dim : ∀ j, (tensorProd T1 T2).dim j = Tbig.dim j := fun j => by
      dsimp only [T1, T2, Tbig, tensorProd]
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) j
      · rw [Fin.append_left]; dsimp only [T1, Tbig, pairWireArray]
      · rw [Fin.append_right]; dsimp only [T2, Tbig, wireTensor, pairWireArray]
    let ePerm : Fin Tbig.numLegs ≃ Fin (tensorProd T1 T2).numLegs :=
      { toFun := fun i => ⟨i.val, by
          have := i.isLt
          dsimp only [Tbig, T1, T2, pairWireArray, tensorProd, wireTensor] at this ⊢
          omega⟩
        invFun := fun j => ⟨j.val, by
          have := j.isLt
          dsimp only [Tbig, T1, T2, pairWireArray, tensorProd, wireTensor] at this ⊢
          omega⟩
        left_inv := fun _ => Fin.ext rfl
        right_inv := fun _ => Fin.ext rfl }
    have himg : IsLocalImage (tensorProd T1 T2) Tbig := by
      refine isLocalImage_perm ePerm (fun j => ?_) (fun j => ?_) (fun b => ?_)
      · by_cases hj : j.val < 2 * E
        · let i₁ : Fin T1.numLegs := ⟨j.val, hj⟩
          let j' : Fin (tensorProd T1 T2).numLegs := Fin.castAdd T2.numLegs i₁
          have hj_eq : ePerm j = j' := Fin.ext rfl
          have hL : (tensorProd T1 T2).loc j' = T1.loc i₁ := Fin.append_left _ _ _
          rw [hj_eq, hL]
          obtain ⟨q, k, hqk⟩ : ∃ q k, wirePairEquiv E (q, k) = i₁ :=
            ⟨((wirePairEquiv E).symm i₁).1, ((wirePairEquiv E).symm i₁).2,
              (wirePairEquiv E).apply_symm_apply i₁⟩
          have hjbig : j = wirePairEquiv (E + 1) (q.castSucc, k) := by
            ext
            change j.val = (Fin.castAdd 2 (wirePairEquiv E (q, k))).val
            rw [hqk]
            rfl
          rw [hjbig]
          dsimp only [T1, Tbig, pairWireArray]
          rw [← hqk, (wirePairEquiv E).symm_apply_apply,
            (wirePairEquiv (E + 1)).symm_apply_apply]
        · have hj2 : j.val - 2 * E < 2 := by
            have := j.isLt
            dsimp only [Tbig, pairWireArray] at this
            omega
          let i₂ : Fin T2.numLegs := ⟨j.val - 2 * E, hj2⟩
          let j' : Fin (tensorProd T1 T2).numLegs := Fin.natAdd T1.numLegs i₂
          have hj_eq : ePerm j = j' := by
            ext; change j.val = T1.numLegs + (j.val - 2 * E)
            dsimp only [T1, pairWireArray]; omega
          have hR : (tensorProd T1 T2).loc j' = T2.loc i₂ := Fin.append_right _ _ _
          rw [hj_eq, hR]
          have hjbig : j = wirePairEquiv (E + 1) (Fin.last E, i₂) := by
            ext
            change j.val = (Fin.natAdd (2 * E) i₂).val
            rw [Fin.val_natAdd]; dsimp only [i₂]; omega
          rw [hjbig]
          dsimp only [T2, Tbig, wireTensor, pairWireArray]
          rw [(wirePairEquiv (E + 1)).symm_apply_apply]
          let i₂' : Fin 2 := ⟨i₂.val, i₂.isLt⟩
          change (![u (Fin.last E), v (Fin.last E)] i₂') =
            if (Fin.last E, i₂').2 = 0 then u (Fin.last E, i₂').1 else v (Fin.last E, i₂').1
          have hi2 : i₂'.val = 0 ∨ i₂'.val = 1 := by dsimp only [i₂', i₂]; omega
          rcases hi2 with hi2 | hi2
          · have hi2' : i₂' = 0 := Fin.ext hi2
            simp [hi2']
          · have hi2' : i₂' = 1 := Fin.ext hi2
            simp [hi2']
      · exact heq_dim (ePerm j)
      · classical
        have hb_L_val : ∀ (q : Fin E) (k : Fin 2),
            (Fin.cast (heq_dim (Fin.castAdd T2.numLegs (wirePairEquiv E (q, k)))).symm
              (b (ePerm.symm (Fin.castAdd T2.numLegs (wirePairEquiv E (q, k)))))).val =
            (b (wirePairEquiv (E + 1) (q.castSucc, k))).val := fun q k => by
          refine congrArg (fun x => (b x).val) (Fin.ext ?_)
          trans (Fin.castAdd T2.numLegs (wirePairEquiv E (q, k))).val
          · rfl
          · rw [wirePairEquiv_succ_castAdd, Fin.val_castAdd, Fin.val_castAdd]
        have hb_R_val : ∀ k : Fin 2,
            (Fin.cast (heq_dim (Fin.natAdd T1.numLegs k)).symm
              (b (ePerm.symm (Fin.natAdd T1.numLegs k)))).val =
            (b (wirePairEquiv (E + 1) (Fin.last E, k))).val := fun k => by
          refine congrArg (fun x => (b x).val) (Fin.ext ?_)
          trans (Fin.natAdd T1.numLegs k).val
          · rfl
          · dsimp only [T1, pairWireArray]
            rw [wirePairEquiv_succ_natAdd, Fin.val_natAdd]
        have hLHS_val : Tbig.entry b =
            if ∀ q : Fin (E + 1),
                (b (wirePairEquiv (E + 1) (q, 0))).val =
                (b (wirePairEquiv (E + 1) (q, 1))).val
            then (1 : ZMod 2) else 0 := by
          dsimp only [Tbig, pairWireArray]
          split_ifs <;> rfl
        have hRHS_1 : T1.entry (fun i =>
              ⟨(Fin.cast (heq_dim (Fin.castAdd T2.numLegs i)).symm
                (b (ePerm.symm (Fin.castAdd T2.numLegs i)))).val, by
                simpa [tensorProd, Fin.append_left] using
                  (Fin.cast (heq_dim (Fin.castAdd T2.numLegs i)).symm
                    (b (ePerm.symm (Fin.castAdd T2.numLegs i)))).isLt⟩) =
            if ∀ q : Fin E,
                (b (wirePairEquiv (E + 1) (q.castSucc, 0))).val =
                (b (wirePairEquiv (E + 1) (q.castSucc, 1))).val
            then (1 : ZMod 2) else 0 := by
          by_cases h1 : ∀ q : Fin E,
              (b (wirePairEquiv (E + 1) (q.castSucc, 0))).val =
              (b (wirePairEquiv (E + 1) (q.castSucc, 1))).val
          · rw [if_pos h1]
            dsimp only [T1, pairWireArray]
            refine if_pos fun q => ?_
            exact (hb_L_val q 0).trans ((h1 q).trans (hb_L_val q 1).symm)
          · rw [if_neg h1]
            dsimp only [T1, pairWireArray]
            refine if_neg fun h => h1 fun q => ?_
            exact (hb_L_val q 0).symm.trans ((h q).trans (hb_L_val q 1))
        have hRHS_2 : T2.entry (fun j =>
              ⟨(Fin.cast (heq_dim (Fin.natAdd T1.numLegs j)).symm
                (b (ePerm.symm (Fin.natAdd T1.numLegs j)))).val, by
                simpa [tensorProd, Fin.append_right] using
                  (Fin.cast (heq_dim (Fin.natAdd T1.numLegs j)).symm
                    (b (ePerm.symm (Fin.natAdd T1.numLegs j)))).isLt⟩) =
            if (b (wirePairEquiv (E + 1) (Fin.last E, 0))).val =
                (b (wirePairEquiv (E + 1) (Fin.last E, 1))).val
            then (1 : ZMod 2) else 0 := by
          by_cases h2 : (b (wirePairEquiv (E + 1) (Fin.last E, 0))).val =
              (b (wirePairEquiv (E + 1) (Fin.last E, 1))).val
          · rw [if_pos h2]
            dsimp only [T2, wireTensor]
            refine if_pos ?_
            exact (hb_R_val 0).trans (h2.trans (hb_R_val 1).symm)
          · rw [if_neg h2]
            dsimp only [T2, wireTensor]
            refine if_neg fun h => h2 ?_
            exact (hb_R_val 0).symm.trans (h.trans (hb_R_val 1))
        have hiff : (∀ q : Fin (E + 1),
              (b (wirePairEquiv (E + 1) (q, 0))).val =
              (b (wirePairEquiv (E + 1) (q, 1))).val) ↔
            ((∀ q : Fin E,
                (b (wirePairEquiv (E + 1) (q.castSucc, 0))).val =
                (b (wirePairEquiv (E + 1) (q.castSucc, 1))).val) ∧
              (b (wirePairEquiv (E + 1) (Fin.last E, 0))).val =
              (b (wirePairEquiv (E + 1) (Fin.last E, 1))).val) := by
          constructor
          · intro h
            exact ⟨fun q => h q.castSucc, h (Fin.last E)⟩
          · rintro ⟨h1, h2⟩ q
            refine Fin.lastCases h2 h1 q
        calc Tbig.entry b
          _ = if ∀ q : Fin (E + 1),
                (b (wirePairEquiv (E + 1) (q, 0))).val =
                (b (wirePairEquiv (E + 1) (q, 1))).val
              then (1 : ZMod 2) else 0 := hLHS_val
          _ = (if ∀ q : Fin E,
                (b (wirePairEquiv (E + 1) (q.castSucc, 0))).val =
                (b (wirePairEquiv (E + 1) (q.castSucc, 1))).val
              then (1 : ZMod 2) else 0) *
              (if (b (wirePairEquiv (E + 1) (Fin.last E, 0))).val =
                (b (wirePairEquiv (E + 1) (Fin.last E, 1))).val
              then (1 : ZMod 2) else 0) := by
                by_cases hL : ∀ q : Fin (E + 1),
                    (b (wirePairEquiv (E + 1) (q, 0))).val =
                    (b (wirePairEquiv (E + 1) (q, 1))).val
                · simp [hL]
                · by_cases h1 : ∀ q : Fin E,
                      (b (wirePairEquiv (E + 1) (q.castSucc, 0))).val =
                      (b (wirePairEquiv (E + 1) (q.castSucc, 1))).val
                  · have h2 : (b (wirePairEquiv (E + 1) (Fin.last E, 0))).val ≠
                        (b (wirePairEquiv (E + 1) (Fin.last E, 1))).val :=
                      fun h2 => hL (hiff.mpr ⟨h1, h2⟩)
                    simp [hL, h1, h2]
                  · simp [hL, h1]
          _ = T1.entry (fun i =>
                ⟨(Fin.cast (heq_dim (Fin.castAdd T2.numLegs i)).symm
                  (b (ePerm.symm (Fin.castAdd T2.numLegs i)))).val, by
                  simpa [tensorProd, Fin.append_left] using
                    (Fin.cast (heq_dim (Fin.castAdd T2.numLegs i)).symm
                      (b (ePerm.symm (Fin.castAdd T2.numLegs i)))).isLt⟩) *
              T2.entry (fun j =>
                ⟨(Fin.cast (heq_dim (Fin.natAdd T1.numLegs j)).symm
                  (b (ePerm.symm (Fin.natAdd T1.numLegs j)))).val, by
                  simpa [tensorProd, Fin.append_right] using
                    (Fin.cast (heq_dim (Fin.natAdd T1.numLegs j)).symm
                      (b (ePerm.symm (Fin.natAdd T1.numLegs j)))).isLt⟩) := by
                rw [hRHS_1, hRHS_2]
          _ = (tensorProd T1 T2).entry (fun i =>
                Fin.cast (heq_dim i).symm (b (ePerm.symm i))) := rfl
    have hle := (hP.localImage_le _ _ himg).trans_eq (hP.tensorProd_add T1 T2)
    rw [scalePrice_wireTensor hP] at hle
    have ih' := ih (fun q => u q.castSucc) (fun q => v q.castSucc) w
    rw [Fin.sum_univ_castSucc]
    linarith [hle, ih']

private lemma spanningTree_level_zero_eq_root {V : Type*} [Fintype V] (Tr : SpanningTree V) :
    ∀ u : V, Tr.level u = 0 → u = Tr.root := by
  intro u hu
  by_contra hne
  have hlt := Tr.parent_level u hne
  omega

private lemma spanningTree_root_has_child {V : Type*} [Fintype V]
    (Tr : SpanningTree V) (hcard : 2 ≤ Fintype.card V) :
    ∃ w₀ : V, w₀ ≠ Tr.root ∧ Tr.parent w₀ = Tr.root := by
  classical
  have hne : (Finset.univ.erase Tr.root).Nonempty := by
    have hc : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
    have he : 0 < (Finset.univ.erase Tr.root).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    exact Finset.card_pos.mp he
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := Finset.exists_min_image _ Tr.level hne
  have hw₀_ne : w₀ ≠ Tr.root := Finset.ne_of_mem_erase hw₀_mem
  refine ⟨w₀, hw₀_ne, ?_⟩
  by_contra hp_ne
  have hp_mem : Tr.parent w₀ ∈ Finset.univ.erase Tr.root :=
    Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_univ _⟩
  have hle := hw₀_min _ hp_mem
  have hlt := Tr.parent_level w₀ hw₀_ne
  omega

private lemma spanningTree_broadcast_eq {V : Type*} [Fintype V]
    (Tr : SpanningTree V) (g : V → ℕ) (hg : ∀ v : V, v ≠ Tr.root → g v = g (Tr.parent v)) :
    ∀ v : V, g v = g Tr.root := by
  have hrec : ∀ k : ℕ, ∀ v : V, Tr.level v ≤ k → g v = g Tr.root := by
    intro k
    induction k with
    | zero =>
      intro v hv
      rw [spanningTree_level_zero_eq_root Tr v (Nat.le_zero.mp hv)]
    | succ k ih =>
      intro v hv
      by_cases hvr : v = Tr.root
      · subst hvr; rfl
      · rw [hg v hvr]
        have hlt := Tr.parent_level v hvr
        exact ih (Tr.parent v) (by omega)
  exact fun v => hrec (Tr.level v) v le_rfl

private lemma logb_add_one_div_tendsto_zero :
    Filter.Tendsto (fun N : ℕ => Real.logb 2 ((N : ℝ) + 1) / (N : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt ((4 / (Real.log 2 * ε)) ^ 2 + 4)
  rw [Filter.eventually_atTop]
  refine ⟨M + 1, fun N hN => ?_⟩
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by
    have hlt : (4 : ℝ) < (M : ℝ) := by
      have hp : 0 ≤ (4 / (Real.log 2 * ε)) ^ 2 := sq_nonneg _
      linarith
    have hNM : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hN)
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hnp1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
  have hlog_le : Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt ((N : ℝ) + 1) := by
    have hs : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have h1 := Real.log_le_sub_one_of_pos hs
    have h2 : Real.log ((N : ℝ) + 1) = 2 * Real.log (Real.sqrt ((N : ℝ) + 1)) := by
      rw [← Real.log_rpow hs, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
      norm_num
    linarith
  have hrt : Real.sqrt ((N : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hnp1
  have hrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hbd : Real.logb 2 ((N : ℝ) + 1) / (N : ℝ) ≤ 4 / (Real.log 2 * Real.sqrt (N : ℝ)) := by
    rw [Real.logb, div_div, div_le_div_iff₀ (mul_pos hlog2 hN_pos) (mul_pos hlog2 hsqN)]
    have hN_sq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
      (Real.mul_self_sqrt hN_pos.le).symm
    calc Real.log ((N : ℝ) + 1) * (Real.log 2 * Real.sqrt (N : ℝ))
      _ ≤ (2 * Real.sqrt ((N : ℝ) + 1)) * (Real.log 2 * Real.sqrt (N : ℝ)) := by
            gcongr
      _ ≤ (2 * (2 * Real.sqrt (N : ℝ))) * (Real.log 2 * Real.sqrt (N : ℝ)) := by
            gcongr; exact hrt.trans (mul_le_mul_of_nonneg_right hrt2 hsqN.le)
      _ = 4 * (Real.log 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ))) := by ring
      _ = 4 * (Real.log 2 * (N : ℝ)) := by rw [← hN_sq]
  have hnn : 0 ≤ Real.logb 2 ((N : ℝ) + 1) / (N : ℝ) := by
    apply div_nonneg _ hN_pos.le
    exact Real.logb_nonneg (by norm_num) (by linarith)
  have hsqrt_gt : 4 / (Real.log 2 * ε) < Real.sqrt (N : ℝ) := by
    have hMN : (M : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_succ_self M) hN)
    have hsq_lt : (4 / (Real.log 2 * ε)) ^ 2 < (N : ℝ) := by linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / (Real.log 2 * ε))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hlt_eps : 4 / (Real.log 2 * Real.sqrt (N : ℝ)) < ε := by
    rw [div_lt_iff₀ (mul_pos hlog2 hsqN)]
    rw [div_lt_iff₀ (mul_pos hlog2 hε)] at hsqrt_gt
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hbd.trans_lt hlt_eps

private def vecLegEquiv (N n : ℕ) : (Fin N × Fin n) ≃ Fin (vecNumLegs N n) :=
  match N with
  | 0 =>
    { toFun := fun p => Fin.elim0 p.1
      invFun := fun i => Fin.elim0 i
      left_inv := fun p => Fin.elim0 p.1
      right_inv := fun i => Fin.elim0 i }
  | N + 1 =>
    let ih := vecLegEquiv N n
    let toFun : (Fin (N + 1) × Fin n) → Fin (vecNumLegs (N + 1) n) := fun p =>
      if h : p.1.val < N then
        ⟨(ih (⟨p.1.val, h⟩, p.2)).val, by
          have := (ih (⟨p.1.val, h⟩, p.2)).isLt
          change _ < vecNumLegs N n + n
          omega⟩
      else
        ⟨vecNumLegs N n + p.2.val, by
          have := p.2.isLt
          change _ < vecNumLegs N n + n
          omega⟩
    let invFun : Fin (vecNumLegs (N + 1) n) → (Fin (N + 1) × Fin n) := fun p =>
      if h : p.val < vecNumLegs N n then
        let q := ih.symm ⟨p.val, h⟩
        (q.1.castSucc, q.2)
      else
        (Fin.last N, ⟨p.val - vecNumLegs N n, by
          have hp := p.isLt
          change p.val < vecNumLegs N n + n at hp
          omega⟩)
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨t, j⟩ => by
        dsimp only [toFun, invFun]
        by_cases h : t.val < N
        · rw [dif_pos h, dif_pos (ih (⟨t.val, h⟩, j)).isLt]
          have hq := ih.symm_apply_apply (⟨t.val, h⟩, j)
          ext
          · exact congrArg (fun x => x.1.val) hq
          · exact congrArg (fun x => x.2.val) hq
        · rw [dif_neg h, dif_neg (by dsimp only; omega)]
          ext
          · have ht : t.val = N := by have := t.isLt; omega
            exact ht.symm
          · simp
      right_inv := fun p => by
        dsimp only [toFun, invFun]
        by_cases h : p.val < vecNumLegs N n
        · rw [dif_pos h]
          have hlt : (ih.symm ⟨p.val, h⟩).1.castSucc.val < N := (ih.symm ⟨p.val, h⟩).1.isLt
          rw [dif_pos hlt]
          ext
          have hfst : (⟨(ih.symm ⟨p.val, h⟩).1.castSucc.val, hlt⟩,
              (ih.symm ⟨p.val, h⟩).2) = ih.symm ⟨p.val, h⟩ := by
            ext <;> rfl
          change (ih (⟨(ih.symm ⟨p.val, h⟩).1.castSucc.val, hlt⟩,
              (ih.symm ⟨p.val, h⟩).2)).val = p.val
          rw [hfst]
          exact congrArg Fin.val (ih.apply_symm_apply ⟨p.val, h⟩)
        · rw [dif_neg h]
          have hn : ¬ (Fin.last N).val < N := by simp
          rw [dif_neg hn]
          ext
          simp only
          omega }

private lemma vecLegEquiv_succ_last (N n : ℕ) (i : Fin n) :
    vecLegEquiv (N + 1) n (Fin.last N, i) = Fin.natAdd (vecNumLegs N n) i := by
  have hdef : vecLegEquiv (N + 1) n (Fin.last N, i) =
      if h : (Fin.last N).val < N then
        ⟨(vecLegEquiv N n (⟨(Fin.last N).val, h⟩, i)).val,
          Nat.lt_of_lt_of_le (vecLegEquiv N n _).isLt
            (by change vecNumLegs N n ≤ vecNumLegs N n + n; omega)⟩
      else ⟨vecNumLegs N n + i.val, by
        change vecNumLegs N n + i.val < vecNumLegs N n + n; omega⟩ := rfl
  rw [hdef, dif_neg (by simp)]
  ext
  simp [Fin.val_natAdd]

private lemma vecLegEquiv_succ_castSucc (N n : ℕ) (t' : Fin N) (i : Fin n) :
    vecLegEquiv (N + 1) n (t'.castSucc, i) = Fin.castAdd n (vecLegEquiv N n (t', i)) := by
  have hdef : vecLegEquiv (N + 1) n (t'.castSucc, i) =
      if h : t'.castSucc.val < N then
        ⟨(vecLegEquiv N n (⟨t'.castSucc.val, h⟩, i)).val,
          Nat.lt_of_lt_of_le (vecLegEquiv N n _).isLt
            (by change vecNumLegs N n ≤ vecNumLegs N n + n; omega)⟩
      else ⟨vecNumLegs N n + i.val, by
        change vecNumLegs N n + i.val < vecNumLegs N n + n; omega⟩ := rfl
  have hlt : t'.castSucc.val < N := by rw [Fin.val_castSucc]; exact t'.isLt
  rw [hdef, dif_pos hlt]
  have hcs : (⟨t'.castSucc.val, hlt⟩ : Fin N) = t' := Fin.ext rfl
  rw [hcs]
  ext
  simp [Fin.val_castAdd]

private lemma vecLoc_vecLegEquiv {Y : Type*} (N n : ℕ) (loc : Fin n → Y) (t : Fin N)
    (i : Fin n) : vecLoc N n loc (vecLegEquiv N n (t, i)) = loc i := by
  induction N with
  | zero => exact Fin.elim0 t
  | succ N ih =>
    refine Fin.lastCases ?_ (fun t' => ?_) t
    · rw [vecLegEquiv_succ_last]
      change Fin.append (vecLoc N n loc) loc (Fin.natAdd (vecNumLegs N n) i) = loc i
      rw [Fin.append_right]
    · rw [vecLegEquiv_succ_castSucc]
      change Fin.append (vecLoc N n loc) loc (Fin.castAdd n (vecLegEquiv N n (t', i))) = loc i
      rw [Fin.append_left, ih t']

private lemma vecDim_vecLegEquiv (N n : ℕ) (dim : Fin n → ℕ) (t : Fin N) (i : Fin n) :
    vecDim N n dim (vecLegEquiv N n (t, i)) = dim i := by
  induction N with
  | zero => exact Fin.elim0 t
  | succ N ih =>
    refine Fin.lastCases ?_ (fun t' => ?_) t
    · rw [vecLegEquiv_succ_last]
      change Fin.append (vecDim N n dim) dim (Fin.natAdd (vecNumLegs N n) i) = dim i
      rw [Fin.append_right]
    · rw [vecLegEquiv_succ_castSucc]
      change Fin.append (vecDim N n dim) dim (Fin.castAdd n (vecLegEquiv N n (t', i))) = dim i
      rw [Fin.append_left, ih t']

private lemma vecIndexEquiv_vecLegEquiv (N n : ℕ) (dim : Fin n → ℕ)
    (a : (p : Fin (vecNumLegs N n)) → Fin (vecDim N n dim p)) (t : Fin N) (i : Fin n) :
    (vecIndexEquiv N n dim a t i).val = (a (vecLegEquiv N n (t, i))).val := by
  induction N with
  | zero => exact Fin.elim0 t
  | succ N ih =>
    refine Fin.lastCases ?_ (fun t' => ?_) t
    · rw [vecLegEquiv_succ_last]
      have hsn : vecIndexEquiv (N + 1) n dim a (Fin.last N) =
          Fin.snoc (α := fun _ : Fin (N + 1) => ((i : Fin n) → Fin (dim i)))
            (vecIndexEquiv N n dim (fun j => ⟨(a (Fin.castAdd n j)).val, by
              simpa [vecDim, Fin.append_left] using (a (Fin.castAdd n j)).isLt⟩))
            (fun k => ⟨(a (Fin.natAdd (vecNumLegs N n) k)).val, by
              simpa [vecDim, Fin.append_right] using
                (a (Fin.natAdd (vecNumLegs N n) k)).isLt⟩) (Fin.last N) := rfl
      rw [hsn, Fin.snoc_last]
    · rw [vecLegEquiv_succ_castSucc]
      have hsn : vecIndexEquiv (N + 1) n dim a t'.castSucc =
          Fin.snoc (α := fun _ : Fin (N + 1) => ((i : Fin n) → Fin (dim i)))
            (vecIndexEquiv N n dim (fun j => ⟨(a (Fin.castAdd n j)).val, by
              simpa [vecDim, Fin.append_left] using (a (Fin.castAdd n j)).isLt⟩))
            (fun k => ⟨(a (Fin.natAdd (vecNumLegs N n) k)).val, by
              simpa [vecDim, Fin.append_right] using
                (a (Fin.natAdd (vecNumLegs N n) k)).isLt⟩) t'.castSucc := rfl
      rw [hsn, Fin.snoc_castSucc, ih]

private lemma multinomial_prod_le_sum_pow (m N K : ℕ) (f : Fin m → ℝ) (hf : ∀ j, 0 ≤ f j)
    (c : Fin m → ℕ) (hc : c ∈ Finset.univ.piAntidiag N)
    (hK : K = Nat.multinomial Finset.univ c) :
    (K : ℝ) * ∏ j : Fin m, (f j) ^ (c j) ≤ (∑ j : Fin m, f j) ^ N := by
  let term : (Fin m → ℕ) → ℝ := fun d =>
    (Nat.multinomial Finset.univ d : ℝ) * ∏ j : Fin m, (f j) ^ (d j)
  rw [hK, Finset.sum_pow_eq_sum_piAntidiag]
  exact Finset.single_le_sum (f := term) (fun d _ => mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun j _ => pow_nonneg (hf j) _)) hc

private lemma clog_two_le_logb_add_one (K : ℕ) (hK : 0 < K) :
    (Nat.clog 2 K : ℝ) ≤ Real.logb 2 (K : ℝ) + 1 := by
  by_cases hK1 : K = 1
  · simp [hK1]
  · have hK2 : 1 < K := Nat.lt_of_le_of_ne hK (Ne.symm hK1)
    have hclog_pos : 0 < Nat.clog 2 K := Nat.clog_pos (by norm_num) hK2
    have hlt_K : 2 ^ (Nat.clog 2 K - 1) < K :=
      Nat.pow_pred_clog_lt_self (by norm_num) hK2
    have hlt_r : (2 : ℝ) ^ ((Nat.clog 2 K - 1 : ℕ) : ℝ) < (K : ℝ) := by
      have : ((2 ^ (Nat.clog 2 K - 1) : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast hlt_K
      simpa using this
    have hlog_lt := (Real.lt_logb_iff_rpow_lt (by norm_num)
      (by exact_mod_cast hK : (0 : ℝ) < K)).mpr hlt_r
    have hsub : ((Nat.clog 2 K - 1 : ℕ) : ℝ) = (Nat.clog 2 K : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_pos, Nat.cast_one]
    linarith

private lemma scale_change_combine (L : ℝ) (hL_pos : 0 < L) (N m K_c w_c : ℕ)
    (hm : 1 ≤ m) (hK_pos : 0 < K_c) (hw_c : w_c = Nat.clog 2 K_c) (c : Fin m → ℕ)
    (hc : c ∈ Finset.univ.piAntidiag N) (hK_eq : K_c = Nat.multinomial Finset.univ c)
    (pT : Fin m → ℝ) (pUc pClean pWires : ℝ)
    (hle : pUc ≤ pClean + pWires)
    (hpC : pClean = ∑ j : Fin m, (c j : ℝ) * pT j)
    (hpW : pWires ≤ (w_c : ℝ) * L) :
    pUc ≤ (N : ℝ) * (L * Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ (pT j / L))) + L := by
  have hwc_le : (w_c : ℝ) ≤ Real.logb 2 (K_c : ℝ) + 1 := by
    rw [hw_c]; exact clog_two_le_logb_add_one K_c hK_pos
  have hmult_le : (K_c : ℝ) * ∏ j : Fin m, ((2 : ℝ) ^ (pT j / L)) ^ (c j) ≤
      (∑ j : Fin m, (2 : ℝ) ^ (pT j / L)) ^ N :=
    multinomial_prod_le_sum_pow m N K_c (fun j => (2 : ℝ) ^ (pT j / L))
      (fun j => (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le) c hc hK_eq
  have hprod_pos : 0 < (K_c : ℝ) * ∏ j : Fin m, ((2 : ℝ) ^ (pT j / L)) ^ (c j) :=
    mul_pos (by exact_mod_cast hK_pos)
      (Finset.prod_pos fun j _ => pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _)
  have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) hprod_pos hmult_le
  have hlog_lhs : Real.logb 2
      ((K_c : ℝ) * ∏ j : Fin m, ((2 : ℝ) ^ (pT j / L)) ^ (c j)) =
      Real.logb 2 (K_c : ℝ) + (∑ j : Fin m, (c j : ℝ) * pT j) / L := by
    rw [Real.logb_mul (by exact_mod_cast hK_pos.ne')
        (Finset.prod_ne_zero_iff.mpr fun j _ =>
          (pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _).ne')]
    congr 1
    rw [Real.logb_prod _ _ fun j _ => (pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _).ne']
    simp_rw [Real.logb_pow, Real.logb_rpow (b := 2) (by norm_num) (by norm_num),
      ← mul_div_assoc, ← Finset.sum_div]
  have hlog_rhs : Real.logb 2 ((∑ j : Fin m, (2 : ℝ) ^ (pT j / L)) ^ N) =
      (N : ℝ) * Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ (pT j / L)) :=
    Real.logb_pow _ _ _
  rw [hlog_lhs, hlog_rhs] at hlog_le
  have hmul_L := mul_le_mul_of_nonneg_left hlog_le hL_pos.le
  rw [mul_add, mul_div_cancel₀ _ hL_pos.ne'] at hmul_L
  have hw_L : (w_c : ℝ) * L ≤ L * Real.logb 2 (K_c : ℝ) + L := by nlinarith [hwc_le, hL_pos]
  have h_pos_m : 0 < ∑ j : Fin m, (2 : ℝ) ^ (pT j / L) :=
    Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (by norm_num) _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  linarith [hle, hpC, hpW, hw_L, hmul_L, h_pos_m]

private lemma scale_change_uc_bound {V : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace V] {P : PlacedTensor V → ℝ} {lam : ℝ} (hP : ScalePrice V P lam)
    (Tr : SpanningTree V) {L : ℝ} (hL_pos : 0 < L) (hL : treeLength dist Tr ≤ L)
    {w₀ : V} (hw₀_ne : w₀ ≠ Tr.root) (hw₀_par : Tr.parent w₀ = Tr.root)
    {E : ℕ} (eEquiv : Fin E ≃ { e : V // e ≠ Tr.root })
    {m n N : ℕ} (hm : 1 ≤ m) (loc : Fin n → V) (dim : Fin n → ℕ) (hdim : ∀ i, 0 < dim i)
    (hdimPow_pos : ∀ i, 0 < vecDim N n dim i)
    (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
    (hE : ∀ j, ∃ a, entries j a ≠ 0)
    (c : Fin m → ℕ) (hc : c ∈ Finset.univ.piAntidiag N)
    (hnz : ∃ a : (p : Fin (vecNumLegs N n)) → Fin (vecDim N n dim p),
      (∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c),
        ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t)) ≠ 0) :
    P ⟨vecNumLegs N n, vecLoc N n loc, vecDim N n dim, hdimPow_pos,
        fun a => ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c),
          ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t), hnz⟩ ≤
      (N : ℝ) * (L * Real.logb 2 (∑ j : Fin m,
        (2 : ℝ) ^ (P ⟨n, loc, dim, hdim, entries j, hE j⟩ / L))) + L := by
  classical
  let uEdge : Fin E → V := fun q => (eEquiv q).1
  let vEdge : Fin E → V := fun q => Tr.parent (eEquiv q).1
  have htree_sum : ∑ q : Fin E, dist (uEdge q) (vEdge q) = treeLength dist Tr := by
    have h1 := Fintype.sum_equiv eEquiv (fun q => dist (uEdge q) (vEdge q))
      (fun e => dist e.1 (Tr.parent e.1)) (fun _ => rfl)
    rw [h1]
    dsimp [treeLength]
    let eErase : { e : V // e ≠ Tr.root } ≃ (Finset.univ.erase Tr.root : Finset V) :=
      { toFun := fun e => ⟨e.1, Finset.mem_erase.mpr ⟨e.2, Finset.mem_univ _⟩⟩
        invFun := fun e => ⟨e.1, Finset.ne_of_mem_erase e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv eErase
      (fun e : { e : V // e ≠ Tr.root } => dist e.1 (Tr.parent e.1))
      (fun e : (Finset.univ.erase Tr.root : Finset V) => dist e.1 (Tr.parent e.1))
      (fun _ => rfl)]
    exact Finset.sum_coe_sort (Finset.univ.erase Tr.root) (fun v => dist v (Tr.parent v))
  let T : Fin m → PlacedTensor V := fun j => ⟨n, loc, dim, hdim, entries j, hE j⟩
  have hc_sum : ∑ j : Fin m, c j = N := (Finset.mem_piAntidiag.mp hc).1
  let fiber := Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c)
  let K_c := fiber.card
  have hK_eq : K_c = Nat.multinomial Finset.univ c :=
    histFun_fiber_card_eq_multinomial N m c hc_sum
  have hK_pos : 0 < K_c := by
    rw [hK_eq]
    exact Nat.multinomial_pos Finset.univ c
  let w_c := Nat.clog 2 K_c
  let e_fc : Fin K_c ≃ fiber := (Finset.equivFin fiber).symm
  let f₀ : Fin N → Fin m := (e_fc ⟨0, hK_pos⟩).1
  have hf₀_mem : f₀ ∈ fiber := (e_fc ⟨0, hK_pos⟩).2
  have hf₀_hist : histFun f₀ = c := (Finset.mem_filter.mp hf₀_mem).2
  let prodVec := vecTensorProd (fun t : Fin N => T (f₀ t))
  obtain ⟨hnumF, hlocF, hdimF, hentF⟩ := vecTensorProd_sameFormat (loc := loc) hdim
    (fun t => entries (f₀ t)) (fun t => hE (f₀ t))
  let dimPow := vecDim N n dim
  let locPow := vecLoc N n loc
  let cleanProd : PlacedTensor V :=
    { numLegs := vecNumLegs N n
      loc := locPow
      dim := dimPow
      dim_pos := hdimPow_pos
      entry := fun a => ∏ t : Fin N, entries (f₀ t) (vecIndexEquiv N n dim a t)
      nonZero := by
        have hnz' : ∀ t : Fin N, ∃ x, entries (f₀ t) x ≠ 0 := fun t => hE (f₀ t)
        choose x hx using hnz'
        refine ⟨(vecIndexEquiv N n dim).symm x, ?_⟩
        simp only [Equiv.apply_symm_apply]
        exact Finset.prod_ne_zero_iff.mpr fun t _ => hx t }
  have hprod_eq : prodVec = cleanProd :=
    placedTensor_eq_of_parts hnumF hlocF hdimF (fun b => (hentF b).symm)
  have hP_cleanProd : P cleanProd = ∑ j : Fin m, (c j : ℝ) * P (T j) := by
    rw [← hprod_eq, vecTensorProd_price hP]
    have hfib := Finset.sum_fiberwise_of_maps_to (g := f₀) (s := Finset.univ) (t := Finset.univ)
      (fun t _ => Finset.mem_univ (f₀ t)) (fun t => P (T (f₀ t)))
    rw [← hfib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcon : ∑ t ∈ Finset.univ.filter (fun t => f₀ t = j), P (T (f₀ t)) =
        ∑ _ ∈ Finset.univ.filter (fun t => f₀ t = j), P (T j) :=
      Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    rw [hcon, Finset.sum_const, nsmul_eq_mul]
    have hc_eq := congrFun hf₀_hist j
    dsimp [histFun] at hc_eq
    rw [hc_eq]
  let wires := pairWireArray E uEdge vEdge w_c
  let Base := tensorProd cleanProd wires
  let Uc : PlacedTensor V :=
    ⟨vecNumLegs N n, locPow, dimPow, hdimPow_pos,
      fun a => ∑ f ∈ fiber, ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t), hnz⟩
  have himg : IsLocalImage Base Uc := by
    let supp : Finset V := Finset.univ
    let idxAt : (v : V) →
        ((i : {i : Fin Base.numLegs // Base.loc i = v}) → Fin (Base.dim i.1)) → ℕ :=
      fun v a =>
        if hv : v = Tr.root then
          (a ⟨Fin.natAdd (vecNumLegs N n) (wirePairEquiv E (eEquiv.symm ⟨w₀, hw₀_ne⟩, 1)), by
            dsimp only [Base, tensorProd, wires, pairWireArray]
            rw [Fin.append_right, (wirePairEquiv E).symm_apply_apply]
            simp [vEdge, hw₀_par, hv]⟩).val
        else
          (a ⟨Fin.natAdd (vecNumLegs N n) (wirePairEquiv E (eEquiv.symm ⟨v, hv⟩, 0)), by
            dsimp only [Base, tensorProd, wires, pairWireArray]
            rw [Fin.append_right, (wirePairEquiv E).symm_apply_apply]
            simp [uEdge]⟩).val
    let M : (v : V) →
        (((j : {j : Fin Uc.numLegs // Uc.loc j = v}) → Fin (Uc.dim j.1)) →
          ((i : {i : Fin Base.numLegs // Base.loc i = v}) → Fin (Base.dim i.1)) → ZMod 2) :=
      fun v b a =>
        if hlt : idxAt v a < K_c then
          let f := (e_fc ⟨idxAt v a, hlt⟩).1
          let hf_mem : histFun f = c := (Finset.mem_filter.mp (e_fc ⟨idxAt v a, hlt⟩).2).2
          let σ := permOfSameHist (hf_mem.trans hf₀_hist.symm)
          if (∀ q : Fin E, ∀ hqv : vEdge q = v,
              (a ⟨Fin.natAdd (vecNumLegs N n) (wirePairEquiv E (q, 1)), by
                dsimp only [Base, tensorProd, wires, pairWireArray]
                rw [Fin.append_right, (wirePairEquiv E).symm_apply_apply]
                simp [hqv]⟩).val =
                idxAt v a) ∧
             (∀ j : {j : Fin Uc.numLegs // Uc.loc j = v},
                let ti := (vecLegEquiv N n).symm j.1
                (b j).val = (a ⟨Fin.castAdd (2 * E) (vecLegEquiv N n (σ ti.1, ti.2)), by
                  have hloc1 : locPow (vecLegEquiv N n (σ ti.1, ti.2)) = loc ti.2 :=
                    vecLoc_vecLegEquiv N n loc (σ ti.1) ti.2
                  have hloc2 : locPow j.1 = loc ti.2 := by
                    simpa [ti] using vecLoc_vecLegEquiv N n loc ti.1 ti.2
                  have hj2 : locPow j.1 = v := j.2
                  dsimp only [Base, tensorProd, cleanProd, wires, pairWireArray]
                  rw [Fin.append_left, hloc1, ← hloc2, hj2]⟩).val)
          then 1 else 0
        else 0
    refine ⟨supp, fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _, M, fun b => ?_⟩
    have hidx_const : ∀ a : (i : Fin Base.numLegs) → Fin (Base.dim i),
        wires.entry (fun i₂ => ⟨(a (Fin.natAdd (vecNumLegs N n) i₂)).val,
          Nat.lt_of_lt_of_eq (a (Fin.natAdd cleanProd.numLegs i₂)).isLt
            (by dsimp only [Base, tensorProd]; rw [Fin.append_right])⟩) ≠ 0 →
        (∏ v : V, M v (fun j => b j.1) (fun i => a i.1)) ≠ 0 →
        ∃ idx : Fin K_c,
          (∀ q : Fin E,
            (a (Fin.natAdd (vecNumLegs N n) (wirePairEquiv E (q, 0)))).val = idx.val ∧
            (a (Fin.natAdd (vecNumLegs N n) (wirePairEquiv E (q, 1)))).val = idx.val) ∧
          ∀ p : Fin (vecNumLegs N n),
            let f := (e_fc idx).1
            let hf_mem : histFun f = c := (Finset.mem_filter.mp (e_fc idx).2).2
            let σ := permOfSameHist (hf_mem.trans hf₀_hist.symm)
            let ti := (vecLegEquiv N n).symm p
            (b p).val = (a (Fin.castAdd (2 * E) (vecLegEquiv N n (σ ti.1, ti.2)))).val := by
      intro a hwa hpM
      have hw_eq : ∀ q : Fin E,
          (a (Fin.natAdd (vecNumLegs N n) (wirePairEquiv E (q, 0)))).val =
          (a (Fin.natAdd (vecNumLegs N n) (wirePairEquiv E (q, 1)))).val := by
        intro q
        simp only [wires, pairWireArray] at hwa
        by_contra hne
        apply hwa
        rw [if_neg]
        intro h; exact hne (h q)
      have hMv : ∀ v : V, M v (fun j => b j.1) (fun i => a i.1) = 1 := by
        intro v
        by_contra hne
        have h0 : M v (fun j => b j.1) (fun i => a i.1) = 0 := by
          dsimp [M] at hne ⊢
          split_ifs at hne ⊢ with h1 h2
          · exact absurd rfl hne
          · rfl
          · rfl
        exact hpM (Finset.prod_eq_zero (Finset.mem_univ v) h0)
      have hpar_eq : ∀ v : V, v ≠ Tr.root →
          idxAt v (fun i => a i.1) = idxAt (Tr.parent v) (fun i => a i.1) := by
        intro v hv
        let q := eEquiv.symm ⟨v, hv⟩
        have hq_v : vEdge q = Tr.parent v := by simp [vEdge, q]
        have hpar_M := hMv (Tr.parent v)
        dsimp [M] at hpar_M
        split_ifs at hpar_M with hlt hcond
        · have hc' := hcond.1 q hq_v
          have hidx_v : idxAt v (fun i => a i.1) =
              (a (Fin.natAdd (vecNumLegs N n) (wirePairEquiv E (q, 0)))).val := by
            simp [idxAt, hv, q]
          rw [hidx_v, hw_eq q, hc']
        · exact absurd hpar_M (by decide)
        · exact absurd hpar_M (by decide)
      have hconst : ∀ v : V, idxAt v (fun i => a i.1) = idxAt Tr.root (fun i => a i.1) :=
        spanningTree_broadcast_eq Tr (fun v => idxAt v (fun i => a i.1)) hpar_eq
      have hroot_M := hMv Tr.root
      have hlt_root : idxAt Tr.root (fun i => a i.1) < K_c := by
        dsimp [M] at hroot_M
        split_ifs at hroot_M with hlt
        · exact hlt
        · exact hlt
        · exact absurd hroot_M (by decide)
      let idx : Fin K_c := ⟨idxAt Tr.root (fun i => a i.1), hlt_root⟩
      refine ⟨idx, fun q => ?_, fun p => ?_⟩
      · let v := uEdge q
        have hv : v ≠ Tr.root := (eEquiv q).2
        have hq_eq : eEquiv.symm ⟨v, hv⟩ = q := by simp [v, uEdge]
        have h0 : (a (Fin.natAdd (vecNumLegs N n) (wirePairEquiv E (q, 0)))).val = idx.val := by
          have hc' := hconst v
          have hidx_v : idxAt v (fun i => a i.1) =
              (a (Fin.natAdd (vecNumLegs N n) (wirePairEquiv E (eEquiv.symm ⟨v, hv⟩, 0)))).val := by
            simp [idxAt, hv]
          have ha_eq : (a (Fin.natAdd (vecNumLegs N n) (wirePairEquiv E (q, 0)))).val =
              (a (Fin.natAdd (vecNumLegs N n)
                (wirePairEquiv E (eEquiv.symm ⟨v, hv⟩, 0)))).val :=
            congrArg (fun x => (a ⟨vecNumLegs N n + (wirePairEquiv E (x, 0)).val, by
              change vecNumLegs N n + _ < cleanProd.numLegs + wires.numLegs
              dsimp only [cleanProd, wires, pairWireArray]; omega⟩).val) hq_eq.symm
          exact ha_eq.trans (hidx_v.symm.trans hc')
        exact ⟨h0, by rw [← hw_eq q, h0]⟩
      · let v := locPow p
        have hMv' := hMv v
        dsimp [M] at hMv'
        split_ifs at hMv' with hlt_v hcond_v
        · have hj := hcond_v.2 ⟨p, rfl⟩
          have hidx_eq : (⟨idxAt v (fun i => a i.1), hlt_v⟩ : Fin K_c) = idx :=
            Fin.ext (hconst v)
          have hσ_eq : permOfSameHist ((Finset.mem_filter.mp
              (e_fc ⟨idxAt v (fun i => a i.1), hlt_v⟩).2).2.trans hf₀_hist.symm) =
              permOfSameHist ((Finset.mem_filter.mp (e_fc idx).2).2.trans hf₀_hist.symm) :=
            permOfSameHist_congr (congrArg (fun k => (e_fc k).1) hidx_eq) _ _
          let readA : Equiv.Perm (Fin N) → ℕ := fun s =>
            (a ⟨(vecLegEquiv N n
              (s ((vecLegEquiv N n).symm p).1, ((vecLegEquiv N n).symm p).2)).val, by
              change (vecLegEquiv N n _).val < cleanProd.numLegs + wires.numLegs
              dsimp only [cleanProd, wires, pairWireArray]
              exact Nat.lt_of_lt_of_le (vecLegEquiv N n _).isLt
                (Nat.le_add_right _ _)⟩).val
          change (b p).val = readA _ at hj
          change (b p).val = readA _
          exact hj.trans (congrArg readA hσ_eq)
        · exact absurd hMv' (by decide)
        · exact absurd hMv' (by decide)
    let candA : Fin K_c → (i : Fin Base.numLegs) → Fin (Base.dim i) := fun idx i =>
      let f := (e_fc idx).1
      let hf_mem : histFun f = c := (Finset.mem_filter.mp (e_fc idx).2).2
      let σ := permOfSameHist (hf_mem.trans hf₀_hist.symm)
      if hi : i.val < vecNumLegs N n then
        let p : Fin (vecNumLegs N n) := ⟨i.val, hi⟩
        let ti := (vecLegEquiv N n).symm p
        let p' := vecLegEquiv N n (σ.symm ti.1, ti.2)
        ⟨(b p').val, by
          have hd1 : dimPow p' = dim ti.2 := vecDim_vecLegEquiv N n dim (σ.symm ti.1) ti.2
          have hd2 : dimPow p = dim ti.2 := by
            simpa [ti] using vecDim_vecLegEquiv N n dim ti.1 ti.2
          have hb' : (b p').val < dimPow p' := (b p').isLt
          have hBi : Base.dim i = dimPow p := by
            have hidx : i = Fin.castAdd wires.numLegs ⟨i.val, hi⟩ := Fin.ext rfl
            rw [hidx]; dsimp only [Base, tensorProd, cleanProd]; rw [Fin.append_left]
          rw [hBi, hd2, ← hd1]
          exact hb'⟩
      else
        ⟨idx.val, by
          have hlt : idx.val < 2 ^ w_c :=
            lt_of_lt_of_le idx.isLt (Nat.le_pow_clog Nat.one_lt_two _)
          have hi_le : i.val < vecNumLegs N n + 2 * E := i.isLt
          have hBi : Base.dim i = 2 ^ w_c := by
            have hidx : i = Fin.natAdd cleanProd.numLegs ⟨i.val - vecNumLegs N n, by
                change i.val - vecNumLegs N n < 2 * E; omega⟩ :=
              Fin.ext (by change i.val = vecNumLegs N n + (i.val - vecNumLegs N n); omega)
            rw [hidx]; dsimp only [Base, tensorProd, wires, pairWireArray]; rw [Fin.append_right]
          rw [hBi]; exact hlt⟩
    have hcandA_left_val : ∀ (idx : Fin K_c) (i : Fin Base.numLegs) (hi : i.val < vecNumLegs N n),
        (candA idx i).val =
          let f := (e_fc idx).1
          let hf_mem : histFun f = c := (Finset.mem_filter.mp (e_fc idx).2).2
          let σ := permOfSameHist (hf_mem.trans hf₀_hist.symm)
          let ti := (vecLegEquiv N n).symm ⟨i.val, hi⟩
          (b (vecLegEquiv N n (σ.symm ti.1, ti.2))).val := fun idx i hi => by
      dsimp only [candA]; rw [dif_pos hi]
    have hcandA_right_val : ∀ (idx : Fin K_c) (i : Fin Base.numLegs)
        (hi : ¬ i.val < vecNumLegs N n), (candA idx i).val = idx.val := fun idx i hi => by
      dsimp only [candA]; rw [dif_neg hi]
    have hBase_L : ∀ p : Fin cleanProd.numLegs,
        Base.dim (Fin.castAdd wires.numLegs p) = dimPow p := fun p => by
      dsimp only [Base, tensorProd, cleanProd]; rw [Fin.append_left]
    have hBase_R : ∀ i₂ : Fin wires.numLegs,
        Base.dim (Fin.natAdd cleanProd.numLegs i₂) = wires.dim i₂ := fun i₂ => by
      dsimp only [Base, tensorProd]; rw [Fin.append_right]
    have hcandA_inj : Function.Injective candA := by
      intro idx₁ idx₂ heq
      have hw₀_q : 0 < E :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (eEquiv.symm ⟨w₀, hw₀_ne⟩).isLt
      let q₀ : Fin E := ⟨0, hw₀_q⟩
      let q₀_w : Fin wires.numLegs := wirePairEquiv E (q₀, 0)
      let idx_q₀ : Fin Base.numLegs := ⟨vecNumLegs N n + q₀_w.val, by
        change vecNumLegs N n + q₀_w.val < cleanProd.numLegs + wires.numLegs
        dsimp only [cleanProd]; omega⟩
      have hval := congrArg (fun a => (a idx_q₀).val) heq
      have hnlt : ¬ idx_q₀.val < vecNumLegs N n := by
        change ¬ (vecNumLegs N n + q₀_w.val) < vecNumLegs N n; omega
      rw [hcandA_right_val _ _ hnlt, hcandA_right_val _ _ hnlt] at hval
      exact Fin.ext hval
    have hprod_cand : ∀ a : (i : Fin Base.numLegs) → Fin (Base.dim i),
        Base.entry a * (∏ v ∈ supp, M v (fun j => b j.1) (fun i => a i.1)) =
        if ∃ idx, a = candA idx then Base.entry a else 0 := by
      intro a
      by_cases hex : ∃ idx, a = candA idx
      · rw [if_pos hex]
        rcases hex with ⟨idx, rfl⟩
        have hp1 : (∏ v ∈ supp, M v (fun j => b j.1) (fun i => candA idx i.1)) = 1 := by
          refine Finset.prod_eq_one fun v _ => ?_
          dsimp [M]
          have hidx_v : idxAt v (fun i => candA idx i.1) = idx.val := by
            by_cases hv : v = Tr.root
            · simp only [idxAt, dif_pos hv]
              let idx_r : Fin Base.numLegs :=
                ⟨vecNumLegs N n + (wirePairEquiv E (eEquiv.symm ⟨w₀, hw₀_ne⟩, 1)).val, by
                  change vecNumLegs N n + _ < cleanProd.numLegs + wires.numLegs
                  dsimp only [cleanProd, wires, pairWireArray]; omega⟩
              exact hcandA_right_val idx idx_r (by
                change ¬ (vecNumLegs N n + _) < vecNumLegs N n; omega)
            · simp only [idxAt, dif_neg hv]
              let idx_v : Fin Base.numLegs :=
                ⟨vecNumLegs N n + (wirePairEquiv E (eEquiv.symm ⟨v, hv⟩, 0)).val, by
                  change vecNumLegs N n + _ < cleanProd.numLegs + wires.numLegs
                  dsimp only [cleanProd, wires, pairWireArray]; omega⟩
              exact hcandA_right_val idx idx_v (by
                change ¬ (vecNumLegs N n + _) < vecNumLegs N n; omega)
          rw [dif_pos (by rw [hidx_v]; exact idx.isLt)]
          refine if_pos ⟨fun q hqv => ?_, fun j => ?_⟩
          · let idxq : Fin Base.numLegs := ⟨vecNumLegs N n + (wirePairEquiv E (q, 1)).val, by
              change vecNumLegs N n + (wirePairEquiv E (q, 1)).val <
                cleanProd.numLegs + wires.numLegs
              dsimp only [cleanProd, wires, pairWireArray]
              omega⟩
            have hcr := hcandA_right_val idx idxq (by
              change ¬ (vecNumLegs N n + (wirePairEquiv E (q, 1)).val) < vecNumLegs N n
              omega)
            rw [hidx_v]
            change (candA idx idxq).val = idx.val
            exact hcr
          · have hidx_eq : (⟨idxAt v (fun i => candA idx i.1), by
                rw [hidx_v]; exact idx.isLt⟩ : Fin K_c) = idx := Fin.ext hidx_v
            let efc_v := e_fc ⟨idxAt v (fun i => candA idx i.1), by
              rw [hidx_v]; exact idx.isLt⟩
            have hfm_v : histFun efc_v.1 = c := (Finset.mem_filter.mp efc_v.2).2
            let σ_v := permOfSameHist (hfm_v.trans hf₀_hist.symm)
            have hσ_eq : σ_v = permOfSameHist
                ((Finset.mem_filter.mp (e_fc idx).2).2.trans hf₀_hist.symm) :=
              permOfSameHist_congr (congrArg (fun k => (e_fc k).1) hidx_eq) _ _
            let permLeg : Fin (vecNumLegs N n) :=
              vecLegEquiv N n (σ_v ((vecLegEquiv N n).symm j.1).1,
                ((vecLegEquiv N n).symm j.1).2)
            let idxj : Fin Base.numLegs := ⟨permLeg.val, by
              change permLeg.val < cleanProd.numLegs + wires.numLegs
              dsimp only [cleanProd]
              omega⟩
            have hcl := hcandA_left_val idx idxj (by
              change permLeg.val < vecNumLegs N n
              exact permLeg.isLt)
            change (b j).val = (candA idx idxj).val
            rw [hcl]
            dsimp only
            have hfeq : (⟨idxj.val, (by
                change permLeg.val < vecNumLegs N n
                exact permLeg.isLt :
                idxj.val < vecNumLegs N n)⟩ : Fin (vecNumLegs N n)) = permLeg :=
              Fin.ext rfl
            rw [hfeq]
            dsimp only [permLeg]
            rw [Equiv.symm_apply_apply, hσ_eq]
            dsimp only
            rw [permOfSameHist_symm_self rfl, Equiv.apply_symm_apply]
        rw [hp1, mul_one]
      · rw [if_neg hex]
        by_contra hnz'
        have hmul_ne := mul_ne_zero_iff.mp hnz'
        have hwa : wires.entry (fun i₂ => ⟨(a (Fin.natAdd (vecNumLegs N n) i₂)).val, by
            have hB := hBase_R ⟨i₂.val, i₂.isLt⟩
            exact Nat.lt_of_lt_of_eq (a _).isLt hB⟩) ≠ 0 := by
          intro h0; apply hmul_ne.1; change cleanProd.entry _ * _ = 0; rw [h0, mul_zero]
        obtain ⟨idx, hwire, hten⟩ := hidx_const a hwa hmul_ne.2
        apply hex
        refine ⟨idx, ?_⟩
        funext i
        refine Fin.addCases (fun p => ?_) (fun i₂ => ?_) i
        · ext
          let f := (e_fc idx).1
          let hf_mem : histFun f = c := (Finset.mem_filter.mp (e_fc idx).2).2
          let σ := permOfSameHist (hf_mem.trans hf₀_hist.symm)
          let ti := (vecLegEquiv N n).symm p
          let p' := vecLegEquiv N n (σ.symm ti.1, ti.2)
          have htp := hten p'
          have hti' : (vecLegEquiv N n).symm p' = (σ.symm ti.1, ti.2) :=
            (vecLegEquiv N n).symm_apply_apply _
          have hp_eq : vecLegEquiv N n (σ ((vecLegEquiv N n).symm p').1,
              ((vecLegEquiv N n).symm p').2) = p := by
            rw [hti']
            simp [ti]
          change (b p').val =
            (a (Fin.castAdd (2 * E)
              (vecLegEquiv N n (σ ((vecLegEquiv N n).symm p').1,
                ((vecLegEquiv N n).symm p').2)))).val at htp
          rw [hp_eq] at htp
          let idxp : Fin Base.numLegs := ⟨p.val, by
            change p.val < cleanProd.numLegs + wires.numLegs
            dsimp only [cleanProd]
            omega⟩
          change (a idxp).val = (candA idx idxp).val
          have hcl := hcandA_left_val idx idxp (by
            change p.val < vecNumLegs N n
            exact p.isLt)
          rw [hcl]
          have hpeq : (⟨idxp.val, (by
              change p.val < vecNumLegs N n
              exact p.isLt :
              idxp.val < vecNumLegs N n)⟩ : Fin (vecNumLegs N n)) = p :=
            Fin.ext rfl
          dsimp only
          rw [hpeq]
          exact htp.symm
        · ext
          obtain ⟨q, k, hqk⟩ : ∃ q k, wirePairEquiv E (q, k) = i₂ :=
            ⟨((wirePairEquiv E).symm i₂).1, ((wirePairEquiv E).symm i₂).2,
              (wirePairEquiv E).apply_symm_apply i₂⟩
          let idx2 : Fin Base.numLegs := ⟨cleanProd.numLegs + i₂.val, by
            change cleanProd.numLegs + i₂.val < cleanProd.numLegs + wires.numLegs
            dsimp only [wires, pairWireArray]
            omega⟩
          have hcr := hcandA_right_val idx idx2 (by
            change ¬ (cleanProd.numLegs + i₂.val) < vecNumLegs N n
            dsimp only [cleanProd]; omega)
          change (a idx2).val = (candA idx idx2).val
          rw [hcr]
          let idx2' : Fin Base.numLegs := ⟨vecNumLegs N n + (wirePairEquiv E (q, k)).val, by
            change vecNumLegs N n + (wirePairEquiv E (q, k)).val <
              cleanProd.numLegs + wires.numLegs
            dsimp only [cleanProd, wires, pairWireArray]
            omega⟩
          have hi2_eq : idx2 = idx2' := by
            ext
            dsimp only [idx2, idx2', cleanProd]
            rw [hqk]
          have ha_eq : (a idx2).val = (a idx2').val :=
            congrArg (fun x => (a x).val) hi2_eq
          rw [ha_eq]
          fin_cases k
          · exact (hwire q).1
          · exact (hwire q).2
    have hterm_entry : ∀ idx : Fin K_c,
        Base.entry (candA idx) =
          ∏ t : Fin N, entries ((e_fc idx).1 t) (vecIndexEquiv N n dim b t) := by
      intro idx
      let f := (e_fc idx).1
      let hf_mem : histFun f = c := (Finset.mem_filter.mp (e_fc idx).2).2
      let σ := permOfSameHist (hf_mem.trans hf₀_hist.symm)
      have hwa : wires.entry (fun i₂ => ⟨(candA idx (Fin.natAdd cleanProd.numLegs i₂)).val,
          Nat.lt_of_lt_of_eq (candA idx (Fin.natAdd cleanProd.numLegs i₂)).isLt
            (hBase_R i₂)⟩) = 1 := by
        refine if_pos fun q => ?_
        let q0 : Fin wires.numLegs := wirePairEquiv E (q, 0)
        let q1 : Fin wires.numLegs := wirePairEquiv E (q, 1)
        let idx0 : Fin Base.numLegs := ⟨cleanProd.numLegs + q0.val, by
          change cleanProd.numLegs + q0.val < cleanProd.numLegs + wires.numLegs; omega⟩
        let idx1 : Fin Base.numLegs := ⟨cleanProd.numLegs + q1.val, by
          change cleanProd.numLegs + q1.val < cleanProd.numLegs + wires.numLegs; omega⟩
        have h0 := hcandA_right_val idx idx0 (by
          change ¬ (cleanProd.numLegs + q0.val) < vecNumLegs N n
          dsimp only [cleanProd]; omega)
        have h1 := hcandA_right_val idx idx1 (by
          change ¬ (cleanProd.numLegs + q1.val) < vecNumLegs N n
          dsimp only [cleanProd]; omega)
        exact h0.trans h1.symm
      change cleanProd.entry _ * _ = _
      rw [hwa, mul_one]
      change (∏ t : Fin N, entries (f₀ t) (vecIndexEquiv N n dim _ t)) = _
      have hσ_eq : ∀ t : Fin N,
          vecIndexEquiv N n dim (fun p => ⟨(candA idx (Fin.castAdd wires.numLegs p)).val,
            Nat.lt_of_lt_of_eq (candA idx (Fin.castAdd wires.numLegs p)).isLt
              (hBase_L p)⟩) (σ t) =
          vecIndexEquiv N n dim b t := by
        intro t
        funext i
        ext
        rw [vecIndexEquiv_vecLegEquiv, vecIndexEquiv_vecLegEquiv]
        dsimp only
        have hcand := hcandA_left_val idx
          (Fin.castAdd wires.numLegs (vecLegEquiv N n (σ t, i)))
          (by rw [Fin.val_castAdd]; exact (vecLegEquiv N n (σ t, i)).isLt)
        rw [hcand]
        dsimp only
        have hpeq : (⟨(Fin.castAdd wires.numLegs (vecLegEquiv N n (σ t, i))).val,
            (by simp [Fin.val_castAdd] :
              (Fin.castAdd wires.numLegs _).val < vecNumLegs N n)⟩ : Fin (vecNumLegs N n)) =
            vecLegEquiv N n (σ t, i) := Fin.ext rfl
        rw [hpeq, Equiv.symm_apply_apply (vecLegEquiv N n) (σ t, i)]
        dsimp only [σ]
        rw [Equiv.symm_apply_apply]
      calc ∏ t : Fin N, entries (f₀ t) (vecIndexEquiv N n dim _ t)
        _ = ∏ t : Fin N, entries (f₀ (σ t)) (vecIndexEquiv N n dim _ (σ t)) := by
              symm
              exact Fintype.prod_equiv σ _ (fun t => entries (f₀ t) (vecIndexEquiv N n dim _ t))
                (fun _ => rfl)
        _ = ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim b t) := by
              refine Finset.prod_congr rfl fun t _ => ?_
              rw [permOfSameHist_apply (hf_mem.trans hf₀_hist.symm) t, hσ_eq t]
    calc Uc.entry b
      _ = ∑ f ∈ fiber, ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim b t) := rfl
      _ = ∑ idx : Fin K_c, ∏ t : Fin N, entries ((e_fc idx).1 t) (vecIndexEquiv N n dim b t) := by
            symm
            exact (Fintype.sum_equiv e_fc _
              (fun f => ∏ t : Fin N, entries (f.1 t) (vecIndexEquiv N n dim b t))
              (fun _ => rfl)).trans
              (Finset.sum_coe_sort fiber
                (fun f => ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim b t)))
      _ = ∑ idx : Fin K_c, Base.entry (candA idx) :=
            Finset.sum_congr rfl fun idx _ => (hterm_entry idx).symm
      _ = ∑ a ∈ Finset.univ.filter
              (fun a : (i : Fin Base.numLegs) → Fin (Base.dim i) => ∃ idx, a = candA idx),
            Base.entry a := by
            rw [show Finset.univ.filter
                (fun a : (i : Fin Base.numLegs) → Fin (Base.dim i) => ∃ idx, a = candA idx) =
                Finset.univ.image candA by
              ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun ⟨idx, h⟩ => ⟨idx, h.symm⟩, fun ⟨idx, h⟩ => ⟨idx, h.symm⟩⟩]
            exact (Finset.sum_image fun x _ y _ h => hcandA_inj h).symm
      _ = ∑ a, (if ∃ idx, a = candA idx then Base.entry a else 0) :=
            Finset.sum_filter _ _
      _ = ∑ a, Base.entry a * ∏ v ∈ supp, M v (fun j => b j.1) (fun i => a i.1) := by
            refine Finset.sum_congr rfl fun a _ => (hprod_cand a).symm
  have hle_Uc := (hP.localImage_le _ _ himg).trans_eq (hP.tensorProd_add cleanProd wires)
  have hP_wires : P wires ≤ (w_c : ℝ) * L := by
    have h1 := scalePrice_pairWireArray_le hP uEdge vEdge w_c
    rw [← Finset.mul_sum, htree_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _))
  exact scale_change_combine L hL_pos N m K_c w_c hm hK_pos rfl c hc hK_eq
    (fun j => P (T j)) _ _ _ hle_Uc hP_cleanProd hP_wires

/-- Spanning-tree change of scale `(10)` (`geometry.md §5.1`): if `Tr` is a spanning tree on a
finite space `V` with `treeLength dist Tr ≤ L` (`0 < L`), then `P` obeys `(10)` at scale `L`. -/
lemma scale_change_on_spanning_tree {V : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} {lam : ℝ} (hP : ScalePrice V P lam) (Tr : SpanningTree V)
    {L : ℝ} (hL_pos : 0 < L) (hL : treeLength dist Tr ≤ L) :
    ScalePrice V P L := by
  classical
  refine
    { lam_pos := hL_pos
      nonneg := hP.nonneg
      scalarOne_zero := hP.scalarOne_zero
      tensorProd_add := hP.tensorProd_add
      localImage_le := hP.localImage_le
      wire_dist := hP.wire_dist
      sum_log := ?_ }
  intro m n hm loc dim hdim entries hE hSum
  let T : Fin m → PlacedTensor V := fun j => ⟨n, loc, dim, hdim, entries j, hE j⟩
  let S : PlacedTensor V := ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩
  by_cases hcard : Fintype.card V ≤ 1
  · have hz₀ : ∃ v₀ : V, ∀ v : V, v = v₀ := by
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
      exact ⟨Tr.root, fun v => Subsingleton.elim v Tr.root⟩
    rcases hz₀ with ⟨v₀, hv₀⟩
    have hSeq : S = mapTensorLoc (fun _ => v₀) S := by
      refine placedTensor_eq_of_parts rfl (fun i => by dsimp [S, mapTensorLoc]; rw [hv₀ (loc i)])
        (fun _ => rfl) (fun _ => rfl)
    have hPS : P S = 0 := by
      have hle := hP.localImage_le _ _ (isLocalImage_singleSite_from_scalarOne v₀ S)
      rw [← hSeq, hP.scalarOne_zero] at hle
      exact le_antisymm hle (hP.nonneg S)
    rw [hPS]
    apply mul_nonneg hL_pos.le
    refine Real.logb_nonneg (by norm_num) ?_
    let j₀ : Fin m := ⟨0, hm⟩
    have hj₀ : (1 : ℝ) ≤ (2 : ℝ) ^ (P (T j₀) / L) :=
      Real.one_le_rpow (by norm_num) (div_nonneg (hP.nonneg _) hL_pos.le)
    have hle := Finset.single_le_sum (fun j _ => (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
      (P (T j) / L)).le) (Finset.mem_univ j₀)
    linarith
  have hcard2 : 2 ≤ Fintype.card V := by omega
  obtain ⟨w₀, hw₀_ne, hw₀_par⟩ := spanningTree_root_has_child Tr hcard2
  let E := Fintype.card { e : V // e ≠ Tr.root }
  let eEquiv : Fin E ≃ { e : V // e ≠ Tr.root } := (Fintype.equivFin _).symm
  let targetRHS := L * Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ (P (T j) / L))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hN_tend : Filter.Tendsto
      (fun N : ℕ => lam * (m : ℝ) * (Real.logb 2 ((N : ℝ) + 1) / (N : ℝ)) + L / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun N : ℕ => lam * (m : ℝ) * (Real.logb 2 ((N : ℝ) + 1) / (N : ℝ)))
        Filter.atTop (nhds (lam * (m : ℝ) * 0)) :=
      logb_add_one_div_tendsto_zero.const_mul (lam * (m : ℝ))
    have h2 : Filter.Tendsto (fun N : ℕ => L / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h1.add h2
  rw [Metric.tendsto_nhds] at hN_tend
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hN_tend ε hε)
  let N := max N₀ 1
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hN_ge : N₀ ≤ N := le_max_left _ _
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have herr_lt : lam * (m : ℝ) * (Real.logb 2 ((N : ℝ) + 1) / (N : ℝ)) + L / (N : ℝ) < ε := by
    have h := hN₀ N hN_ge
    rw [Real.dist_eq, sub_zero] at h
    have hnn : 0 ≤ lam * (m : ℝ) * (Real.logb 2 ((N : ℝ) + 1) / (N : ℝ)) + L / (N : ℝ) := by
      have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      have hl0 : 0 ≤ Real.logb 2 ((N : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith)
      positivity [hP.lam_pos.le, hL_pos.le]
    rwa [abs_of_nonneg hnn] at h
  let SPowVec := vecTensorProd (fun _ : Fin N => S)
  obtain ⟨hnumS, hlocS, hdimS, hentS⟩ := vecTensorProd_sameFormat (loc := loc) hdim
    (fun _ => S.entry) (fun _ => hSum)
  let dimPow := vecDim N n dim
  let locPow := vecLoc N n loc
  have hdimPow_pos : ∀ i, 0 < dimPow i := fun i => by
    have h := hdimS (Fin.cast hnumS.symm i)
    have hcast : Fin.cast hnumS (Fin.cast hnumS.symm i) = i := Fin.ext rfl
    rw [hcast] at h
    dsimp only [dimPow]
    rw [← h]
    exact SPowVec.dim_pos _
  let SPowClean : PlacedTensor V :=
    { numLegs := vecNumLegs N n
      loc := locPow
      dim := dimPow
      dim_pos := hdimPow_pos
      entry := fun a => ∏ t : Fin N, S.entry (vecIndexEquiv N n dim a t)
      nonZero := by
        rcases hSum with ⟨a₀, ha₀⟩
        refine ⟨(vecIndexEquiv N n dim).symm (fun _ => a₀), ?_⟩
        simp only [Equiv.apply_symm_apply]
        exact Finset.prod_ne_zero_iff.mpr fun _ _ => ha₀ }
  have hSPow_eq : SPowVec = SPowClean :=
    placedTensor_eq_of_parts hnumS hlocS hdimS (fun b => (hentS b).symm)
  have hP_SPowClean : (N : ℝ) * P S = P SPowClean := by
    rw [← hSPow_eq]
    have hp := vecTensorProd_price hP (fun _ : Fin N => S)
    simpa [SPowVec] using hp.symm
  let histSet := Finset.univ.piAntidiag N (ι := Fin m)
  let nzHist := histSet.filter (fun c =>
    ∃ a : (p : Fin (vecNumLegs N n)) → Fin (dimPow p),
      (∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c),
        ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t)) ≠ 0)
  let nzList := nzHist.attach
  have hnz_nonempty : nzHist.Nonempty := by
    rcases SPowClean.nonZero with ⟨a₀, ha₀⟩
    have hsum_all : SPowClean.entry a₀ = ∑ c ∈ histSet,
        ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c),
          ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a₀ t) := by
      change (∏ t : Fin N, ∑ j : Fin m, entries j (vecIndexEquiv N n dim a₀ t)) = _
      rw [Fintype.prod_sum]
      symm
      refine Finset.sum_fiberwise_of_maps_to (g := histFun) (t := histSet) (fun f _ => ?_) _
      simp only [histSet, Finset.mem_piAntidiag, Finset.mem_univ, imp_true_iff, and_true]
      exact histFun_sum f
    rw [hsum_all] at ha₀
    obtain ⟨c, hc_mem, hc_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha₀
    exact ⟨c, Finset.mem_filter.mpr ⟨hc_mem, a₀, hc_ne⟩⟩
  let M_hist := nzHist.card
  have hM_pos : 1 ≤ M_hist := Finset.card_pos.mpr hnz_nonempty
  have hM_le : M_hist ≤ (N + 1) ^ m := by
    let g : (c : Fin m → ℕ) → (Fin m → Fin (N + 1)) := fun c j =>
      ⟨min (c j) N, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hinj : Set.InjOn g (nzHist : Set (Fin m → ℕ)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hm1 := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hc₁).1).1
      have hm2 := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hc₂).1).1
      funext j
      have h1j : c₁ j ≤ N := by
        rw [← hm1]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2j : c₂ j ≤ N := by
        rw [← hm2]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hv := congrArg (fun f => (f j).val) heq
      simpa [g, min_eq_left h1j, min_eq_left h2j] using hv
    have hsub := Finset.card_le_card_of_injOn g (fun c _ => Finset.mem_univ (g c)) hinj
    simpa [M_hist, Fintype.card_fun, Fintype.card_fin] using hsub
  let eNz : Fin M_hist ≃ nzHist := (Finset.equivFin nzHist).symm
  let ucEntry : Fin M_hist → ((p : Fin (vecNumLegs N n)) → Fin (dimPow p)) → ZMod 2 :=
    fun r a =>
      ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = (eNz r).1),
        ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t)
  have hUc_nz : ∀ r : Fin M_hist, ∃ a, ucEntry r a ≠ 0 := fun r =>
    (Finset.mem_filter.mp (eNz r).2).2
  have hUc_sum : ∀ a, (∑ r : Fin M_hist, ucEntry r a) = SPowClean.entry a := by
    intro a
    rw [Fintype.sum_equiv eNz _ (fun c : nzHist =>
      ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c.1),
        ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t)) (fun _ => rfl)]
    change (∑ c : nzHist,
      ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c.1),
        ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t)) = SPowClean.entry a
    rw [Finset.sum_coe_sort nzHist (fun c =>
      ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c),
        ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t))]
    have hsplit := Finset.sum_filter_add_sum_filter_not histSet (fun c =>
      ∃ a', (∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c),
        ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a' t)) ≠ 0)
      (fun c => ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c),
        ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t))
    have hzero : (∑ c ∈ histSet.filter (fun c => ¬ ∃ a' :
          (p : Fin (vecNumLegs N n)) → Fin (dimPow p),
          (∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c),
            ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a' t)) ≠ 0),
        ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c),
          ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t)) = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have hne := (Finset.mem_filter.mp hc).2
      push Not at hne
      exact hne a
    have hnz_sum : (∑ c ∈ nzHist,
        ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c),
          ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t)) =
        ∑ c ∈ histSet,
          ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c),
            ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t) := by
      have htmp : (∑ c ∈ nzHist,
          ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c),
            ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t)) +
          (∑ c ∈ histSet.filter (fun c => ¬ ∃ a' :
            (p : Fin (vecNumLegs N n)) → Fin (dimPow p),
            (∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c),
              ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a' t)) ≠ 0),
          ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c),
            ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t)) =
          ∑ c ∈ histSet,
            ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin m => histFun f = c),
              ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t) := hsplit
      rw [hzero, add_zero] at htmp
      exact htmp
    rw [hnz_sum]
    have hsp : SPowClean.entry a =
        ∏ t : Fin N, ∑ j : Fin m, entries j (vecIndexEquiv N n dim a t) := rfl
    rw [hsp, Fintype.prod_sum]
    exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := histSet) (g := histFun)
      (fun f _ => by
        simp only [histSet, Finset.mem_piAntidiag, Finset.mem_univ, imp_true_iff, and_true]
        exact histFun_sum f)
      (fun f : Fin N → Fin m =>
        ∏ t : Fin N, entries (f t) (vecIndexEquiv N n dim a t))
  have hSPow_sum_nz : ∃ a, (∑ r : Fin M_hist, ucEntry r a) ≠ 0 := by
    rcases SPowClean.nonZero with ⟨a₀, ha₀⟩
    exact ⟨a₀, by rwa [hUc_sum a₀]⟩
  have hSPow_eq_sum : SPowClean =
      ⟨vecNumLegs N n, locPow, dimPow, hdimPow_pos, fun a => ∑ r : Fin M_hist, ucEntry r a,
        hSPow_sum_nz⟩ := by
    refine placedTensor_eq_of_parts rfl (fun _ => rfl) (fun _ => rfl) (fun b => ?_)
    have hb_eq : (fun i => Fin.cast rfl (b (Fin.cast rfl i))) = b := by
      funext i; ext; simp
    dsimp only
    rw [hb_eq]
    exact hUc_sum b
  have hsum_log_lam := hP.sum_log hM_pos locPow dimPow hdimPow_pos ucEntry hUc_nz hSPow_sum_nz
  rw [← hSPow_eq_sum, ← hP_SPowClean] at hsum_log_lam
  have hUc_bd : ∀ r : Fin M_hist,
      P ⟨vecNumLegs N n, locPow, dimPow, hdimPow_pos, ucEntry r, hUc_nz r⟩ ≤
        (N : ℝ) * targetRHS + L := fun r =>
    scale_change_uc_bound hP Tr hL_pos hL hw₀_ne hw₀_par eEquiv hm loc dim hdim
      hdimPow_pos entries hE (eNz r).1 (Finset.mem_filter.mp (eNz r).2).1 (hUc_nz r)
  let B := (N : ℝ) * targetRHS + L
  have hsum_2_le : ∑ r : Fin M_hist,
      (2 : ℝ) ^ (P ⟨vecNumLegs N n, locPow, dimPow, hdimPow_pos, ucEntry r, hUc_nz r⟩ / lam) ≤
      (M_hist : ℝ) * (2 : ℝ) ^ (B / lam) := by
    calc ∑ r : Fin M_hist,
          (2 : ℝ) ^ (P ⟨vecNumLegs N n, locPow, dimPow, hdimPow_pos, ucEntry r, hUc_nz r⟩ / lam)
      _ ≤ ∑ _ : Fin M_hist, (2 : ℝ) ^ (B / lam) := by
            refine Finset.sum_le_sum fun r _ => ?_
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (div_le_div_of_nonneg_right (hUc_bd r) hP.lam_pos.le)
      _ = (M_hist : ℝ) * (2 : ℝ) ^ (B / lam) := by simp
  have hlog_bd : Real.logb 2 (∑ r : Fin M_hist,
      (2 : ℝ) ^ (P ⟨vecNumLegs N n, locPow, dimPow, hdimPow_pos, ucEntry r, hUc_nz r⟩ / lam)) ≤
      Real.logb 2 ((M_hist : ℝ) * (2 : ℝ) ^ (B / lam)) :=
    Real.logb_le_logb_of_le (b := 2) (by norm_num) (Finset.sum_pos
      (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _) ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩) hsum_2_le
  have hM_r : (0 : ℝ) < (M_hist : ℝ) := by exact_mod_cast hM_pos
  rw [Real.logb_mul hM_r.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.logb_rpow (by norm_num) (by norm_num)] at hlog_bd
  have hmul_lam := mul_le_mul_of_nonneg_left hlog_bd hP.lam_pos.le
  rw [mul_add, mul_div_cancel₀ _ hP.lam_pos.ne'] at hmul_lam
  have hM_log : Real.logb 2 (M_hist : ℝ) ≤ (m : ℝ) * Real.logb 2 ((N : ℝ) + 1) := by
    have hM_le_r : (M_hist : ℝ) ≤ ((N : ℝ) + 1) ^ m := by exact_mod_cast hM_le
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hM_r hM_le_r
    rwa [Real.logb_pow] at h1
  have hcomb : (N : ℝ) * P S ≤ lam * (m : ℝ) * Real.logb 2 ((N : ℝ) + 1) +
      ((N : ℝ) * targetRHS + L) := by
    have hlam_m := mul_le_mul_of_nonneg_left hM_log hP.lam_pos.le
    linarith [hsum_log_lam, hmul_lam, hlam_m]
  have hdiv : P S ≤ targetRHS +
      (lam * (m : ℝ) * (Real.logb 2 ((N : ℝ) + 1) / (N : ℝ)) + L / (N : ℝ)) := by
    have h := div_le_div_of_nonneg_right hcomb hN_real.le
    rw [mul_div_cancel_left₀ _ hN_real.ne'] at h
    calc P S ≤ (lam * (m : ℝ) * Real.logb 2 ((N : ℝ) + 1) +
          ((N : ℝ) * targetRHS + L)) / (N : ℝ) := h
      _ = targetRHS + (lam * (m : ℝ) * (Real.logb 2 ((N : ℝ) + 1) / (N : ℝ)) + L / (N : ℝ)) := by
            field_simp [hN_real.ne']; ring
  linarith [hdiv, herr_lt]

/-! ### Section 3C (`geometry.md §5.1`): Wire Arrays, Eq. `(3)` / Eq. `(1)` Transfer,
and Embedding into `Superlinear.TestSpace` -/

lemma scalePrice_eq_of_perm {Y : Type*} [PseudoMetricSpace Y]
    {P : PlacedTensor Y → ℝ} {lam : ℝ} (hP : ScalePrice Y P lam)
    {T₁ T₂ : PlacedTensor Y} (e : Fin T₂.numLegs ≃ Fin T₁.numLegs)
    (hloc : ∀ j, T₁.loc (e j) = T₂.loc j)
    (hdim : ∀ j, T₁.dim (e j) = T₂.dim j)
    (hent : ∀ b, T₂.entry b =
      T₁.entry (fun i => Fin.cast (by rw [← hdim (e.symm i), e.apply_symm_apply])
        (b (e.symm i)))) :
    P T₁ = P T₂ := by
  have h12 : IsLocalImage T₁ T₂ := isLocalImage_perm e hloc hdim hent
  have h21 : IsLocalImage T₂ T₁ := by
    have hloc' : ∀ i, T₂.loc (e.symm i) = T₁.loc i := fun i => by
      rw [← hloc (e.symm i), e.apply_symm_apply]
    have hdim' : ∀ i, T₂.dim (e.symm i) = T₁.dim i := fun i => by
      rw [← hdim (e.symm i), e.apply_symm_apply]
    refine isLocalImage_perm e.symm hloc' hdim' (fun a => ?_)
    have ha := hent (fun j => Fin.cast (hdim j) (a (e j)))
    have harg1 : (fun i => Fin.cast (by rw [← hdim (e.symm i), e.apply_symm_apply])
        (Fin.cast (hdim (e.symm i)) (a (e (e.symm i))))) = a := by
      funext i; ext; simp only [Fin.val_cast]
      exact congrArg (fun k => (a k).val) (e.apply_symm_apply i)
    rw [harg1] at ha
    exact ha.symm
  exact le_antisymm (hP.localImage_le _ _ h21) (hP.localImage_le _ _ h12)

private noncomputable def wireSubArray {V : Type*} [Fintype V]
    (eUV : Fin (Fintype.card (V × V)) ≃ V × V)
    (W : V → V → ℕ) (k : ℕ) (hk : k ≤ Fintype.card (V × V)) : PlacedTensor V where
  numLegs := 2 * k
  loc := fun i =>
    let p := (wirePairEquiv k).symm i
    let uv := eUV ⟨p.1.val, Nat.lt_of_lt_of_le p.1.isLt hk⟩
    if p.2 = 0 then uv.1 else uv.2
  dim := fun i =>
    let p := (wirePairEquiv k).symm i
    let uv := eUV ⟨p.1.val, Nat.lt_of_lt_of_le p.1.isLt hk⟩
    2 ^ W uv.1 uv.2
  dim_pos := fun i => Nat.two_pow_pos _
  entry := fun a =>
    letI := Classical.propDecidable
    if ∀ q : Fin k,
        (a (wirePairEquiv k (q, 0))).val = (a (wirePairEquiv k (q, 1))).val then 1 else 0
  nonZero := by
    classical
    refine ⟨fun i => ⟨0, Nat.two_pow_pos _⟩, ?_⟩
    simp

private lemma wireSubArray_loc {V : Type*} [Fintype V]
    (eUV : Fin (Fintype.card (V × V)) ≃ V × V) (W : V → V → ℕ)
    (k : ℕ) (hk : k ≤ Fintype.card (V × V)) (q : Fin k) (s : Fin 2) :
    (wireSubArray eUV W k hk).loc (wirePairEquiv k (q, s)) =
      if s = 0 then (eUV ⟨q.val, Nat.lt_of_lt_of_le q.isLt hk⟩).1
      else (eUV ⟨q.val, Nat.lt_of_lt_of_le q.isLt hk⟩).2 := by
  dsimp only [wireSubArray]
  simp only [(wirePairEquiv k).symm_apply_apply]

private lemma wireSubArray_dim {V : Type*} [Fintype V]
    (eUV : Fin (Fintype.card (V × V)) ≃ V × V) (W : V → V → ℕ)
    (k : ℕ) (hk : k ≤ Fintype.card (V × V)) (q : Fin k) (s : Fin 2) :
    (wireSubArray eUV W k hk).dim (wirePairEquiv k (q, s)) =
      2 ^ W (eUV ⟨q.val, Nat.lt_of_lt_of_le q.isLt hk⟩).1
            (eUV ⟨q.val, Nat.lt_of_lt_of_le q.isLt hk⟩).2 := by
  dsimp only [wireSubArray]
  simp only [(wirePairEquiv k).symm_apply_apply]

private lemma wireSubArray_entry_eq_one {V : Type*} [Fintype V]
    (eUV : Fin (Fintype.card (V × V)) ≃ V × V) (W : V → V → ℕ)
    (k : ℕ) (hk : k ≤ Fintype.card (V × V))
    (b : (i : Fin (wireSubArray eUV W k hk).numLegs) →
      Fin ((wireSubArray eUV W k hk).dim i))
    (h : ∀ q : Fin k,
      (b (wirePairEquiv k (q, 0))).val = (b (wirePairEquiv k (q, 1))).val) :
    (wireSubArray eUV W k hk).entry b = 1 := by
  dsimp only [wireSubArray]
  split_ifs
  · rfl
  · contradiction

private lemma wireSubArray_entry_eq_zero {V : Type*} [Fintype V]
    (eUV : Fin (Fintype.card (V × V)) ≃ V × V) (W : V → V → ℕ)
    (k : ℕ) (hk : k ≤ Fintype.card (V × V))
    (b : (i : Fin (wireSubArray eUV W k hk).numLegs) →
      Fin ((wireSubArray eUV W k hk).dim i))
    (h : ¬ ∀ q : Fin k,
      (b (wirePairEquiv k (q, 0))).val = (b (wirePairEquiv k (q, 1))).val) :
    (wireSubArray eUV W k hk).entry b = 0 := by
  dsimp only [wireSubArray]
  split_ifs
  · contradiction
  · rfl

private lemma scalePrice_wireSubArray {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} {lam : ℝ} (hP : ScalePrice V P lam)
    (eUV : Fin (Fintype.card (V × V)) ≃ V × V) (W : V → V → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ Fintype.card (V × V)),
      P (wireSubArray eUV W k hk) =
        ∑ q : Fin k, (W (eUV ⟨q.val, Nat.lt_of_lt_of_le q.isLt hk⟩).1
          (eUV ⟨q.val, Nat.lt_of_lt_of_le q.isLt hk⟩).2 : ℝ) *
          dist (eUV ⟨q.val, Nat.lt_of_lt_of_le q.isLt hk⟩).1
            (eUV ⟨q.val, Nat.lt_of_lt_of_le q.isLt hk⟩).2 := by
  classical
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : wireSubArray eUV W 0 hk = scalarOne V := by
      refine placedTensor_eq_of_parts rfl (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
        (fun b => ?_)
      simp [wireSubArray, scalarOne]
    simp [h0, hP.scalarOne_zero]
  | succ k ih =>
    intro hk
    have hk_lt : k < Fintype.card (V × V) := Nat.lt_of_succ_le hk
    let uv := eUV ⟨k, hk_lt⟩
    let T1 := wireSubArray eUV W k (Nat.le_of_lt hk_lt)
    let T2 := wireTensor uv.1 uv.2 (W uv.1 uv.2)
    let Tbig := wireSubArray eUV W (k + 1) hk
    let ePerm : Fin Tbig.numLegs ≃ Fin (tensorProd T1 T2).numLegs :=
      { toFun := fun i => ⟨i.val, by
          have := i.isLt
          dsimp only [Tbig, T1, T2, wireSubArray, tensorProd, wireTensor] at this ⊢
          omega⟩
        invFun := fun j => ⟨j.val, by
          have := j.isLt
          dsimp only [Tbig, T1, T2, wireSubArray, tensorProd, wireTensor] at this ⊢
          omega⟩
        left_inv := fun _ => Fin.ext rfl
        right_inv := fun _ => Fin.ext rfl }
    have hloc : ∀ j : Fin Tbig.numLegs, (tensorProd T1 T2).loc (ePerm j) = Tbig.loc j := by
      intro j
      by_cases hj : j.val < 2 * k
      · let i₁ : Fin T1.numLegs := ⟨j.val, hj⟩
        let j' : Fin (tensorProd T1 T2).numLegs := Fin.castAdd T2.numLegs i₁
        have hj_eq : ePerm j = j' := Fin.ext rfl
        have hL : (tensorProd T1 T2).loc j' = T1.loc i₁ := Fin.append_left _ _ _
        rw [hj_eq, hL]
        obtain ⟨q, s, hqs⟩ : ∃ q s, wirePairEquiv k (q, s) = i₁ :=
          ⟨((wirePairEquiv k).symm i₁).1, ((wirePairEquiv k).symm i₁).2,
            (wirePairEquiv k).apply_symm_apply i₁⟩
        have hjbig : j = wirePairEquiv (k + 1) (q.castSucc, s) := by
          ext; change j.val = (Fin.castAdd 2 (wirePairEquiv k (q, s))).val; rw [hqs]; rfl
        rw [hjbig, ← hqs]
        change (wireSubArray eUV W k (Nat.le_of_lt hk_lt)).loc (wirePairEquiv k (q, s)) =
          (wireSubArray eUV W (k + 1) hk).loc (wirePairEquiv (k + 1) (q.castSucc, s))
        rw [wireSubArray_loc, wireSubArray_loc]
        rfl
      · have hj2 : j.val - 2 * k < 2 := by
          have := j.isLt; dsimp only [Tbig, wireSubArray] at this; omega
        let i₂ : Fin T2.numLegs := ⟨j.val - 2 * k, hj2⟩
        let j' : Fin (tensorProd T1 T2).numLegs := Fin.natAdd T1.numLegs i₂
        have hj_eq : ePerm j = j' := by
          ext; change j.val = 2 * k + (j.val - 2 * k); omega
        have hR : (tensorProd T1 T2).loc j' = T2.loc i₂ := Fin.append_right _ _ _
        rw [hj_eq, hR]
        have hjbig : j = wirePairEquiv (k + 1) (Fin.last k, i₂) := by
          ext
          change j.val = (Fin.natAdd (2 * k) i₂).val
          rw [Fin.val_natAdd]
          change j.val = 2 * k + (j.val - 2 * k)
          omega
        rw [hjbig]
        change T2.loc i₂ =
          (wireSubArray eUV W (k + 1) hk).loc (wirePairEquiv (k + 1) (Fin.last k, i₂))
        rw [wireSubArray_loc eUV W (k + 1) hk (Fin.last k) i₂]
        have huv : eUV ⟨(Fin.last k).val, Nat.lt_of_lt_of_le (Fin.last k).isLt hk⟩ = uv := rfl
        rw [huv]
        change T2.loc i₂ = if (⟨i₂.val, i₂.isLt⟩ : Fin 2) = 0 then uv.1 else uv.2
        have hlt2 : i₂.val < 2 := i₂.isLt
        by_cases h0 : i₂.val = 0
        · have hi2 : i₂ = ⟨0, by dsimp [T2, wireTensor]; omega⟩ := Fin.ext h0
          rw [hi2]; simp [T2, wireTensor]
        · have h1 : i₂.val = 1 := by omega
          have hi2 : i₂ = ⟨1, by dsimp [T2, wireTensor]; omega⟩ := Fin.ext h1
          rw [hi2]; simp [T2, wireTensor]
    have hdim : ∀ j : Fin Tbig.numLegs, (tensorProd T1 T2).dim (ePerm j) = Tbig.dim j := by
      intro j
      by_cases hj : j.val < 2 * k
      · let i₁ : Fin T1.numLegs := ⟨j.val, hj⟩
        let j' : Fin (tensorProd T1 T2).numLegs := Fin.castAdd T2.numLegs i₁
        have hj_eq : ePerm j = j' := Fin.ext rfl
        have hL : (tensorProd T1 T2).dim j' = T1.dim i₁ := Fin.append_left _ _ _
        rw [hj_eq, hL]
        obtain ⟨q, s, hqs⟩ : ∃ q s, wirePairEquiv k (q, s) = i₁ :=
          ⟨((wirePairEquiv k).symm i₁).1, ((wirePairEquiv k).symm i₁).2,
            (wirePairEquiv k).apply_symm_apply i₁⟩
        have hjbig : j = wirePairEquiv (k + 1) (q.castSucc, s) := by
          ext; change j.val = (Fin.castAdd 2 (wirePairEquiv k (q, s))).val; rw [hqs]; rfl
        rw [hjbig, ← hqs]
        change (wireSubArray eUV W k (Nat.le_of_lt hk_lt)).dim (wirePairEquiv k (q, s)) =
          (wireSubArray eUV W (k + 1) hk).dim (wirePairEquiv (k + 1) (q.castSucc, s))
        rw [wireSubArray_dim, wireSubArray_dim]
        rfl
      · have hj2 : j.val - 2 * k < 2 := by
          have := j.isLt; dsimp only [Tbig, wireSubArray] at this; omega
        let i₂ : Fin T2.numLegs := ⟨j.val - 2 * k, hj2⟩
        let j' : Fin (tensorProd T1 T2).numLegs := Fin.natAdd T1.numLegs i₂
        have hj_eq : ePerm j = j' := by
          ext; change j.val = 2 * k + (j.val - 2 * k); omega
        have hR : (tensorProd T1 T2).dim j' = T2.dim i₂ := Fin.append_right _ _ _
        rw [hj_eq, hR]
        have hjbig : j = wirePairEquiv (k + 1) (Fin.last k, i₂) := by
          ext
          change j.val = (Fin.natAdd (2 * k) i₂).val
          rw [Fin.val_natAdd]
          change j.val = 2 * k + (j.val - 2 * k)
          omega
        rw [hjbig]
        change T2.dim i₂ =
          (wireSubArray eUV W (k + 1) hk).dim (wirePairEquiv (k + 1) (Fin.last k, i₂))
        rw [wireSubArray_dim eUV W (k + 1) hk (Fin.last k) i₂]
        have huv : eUV ⟨(Fin.last k).val, Nat.lt_of_lt_of_le (Fin.last k).isLt hk⟩ = uv := rfl
        rw [huv]
        rfl
    have hent : ∀ b, Tbig.entry b =
        (tensorProd T1 T2).entry (fun i =>
          Fin.cast (by rw [← hdim (ePerm.symm i), ePerm.apply_symm_apply])
            (b (ePerm.symm i))) := by
      intro b
      let a1 : (i₁ : Fin T1.numLegs) → Fin (T1.dim i₁) := fun i₁ =>
        ⟨(b (ePerm.symm (Fin.castAdd T2.numLegs i₁))).val,
          Nat.lt_of_lt_of_eq (b _).isLt (by
            have hd := hdim (ePerm.symm (Fin.castAdd T2.numLegs i₁))
            have happ : ePerm (ePerm.symm (Fin.castAdd T2.numLegs i₁)) =
                Fin.castAdd T2.numLegs i₁ :=
              ePerm.apply_symm_apply (Fin.castAdd T2.numLegs i₁)
            rw [happ] at hd
            dsimp only [tensorProd] at hd
            rw [Fin.append_left] at hd
            exact hd.symm)⟩
      let a2 : (i₂ : Fin T2.numLegs) → Fin (T2.dim i₂) := fun i₂ =>
        ⟨(b (ePerm.symm (Fin.natAdd T1.numLegs i₂))).val,
          Nat.lt_of_lt_of_eq (b _).isLt (by
            have hd := hdim (ePerm.symm (Fin.natAdd T1.numLegs i₂))
            have happ : ePerm (ePerm.symm (Fin.natAdd T1.numLegs i₂)) =
                Fin.natAdd T1.numLegs i₂ :=
              ePerm.apply_symm_apply (Fin.natAdd T1.numLegs i₂)
            rw [happ] at hd
            dsimp only [tensorProd] at hd
            rw [Fin.append_right] at hd
            exact hd.symm)⟩
      have hten : (tensorProd T1 T2).entry (fun i =>
          Fin.cast (by rw [← hdim (ePerm.symm i), ePerm.apply_symm_apply])
            (b (ePerm.symm i))) = T1.entry a1 * T2.entry a2 := rfl
      rw [hten]
      have hl_one : (∀ q : Fin k,
            (b (wirePairEquiv (k + 1) (q.castSucc, 0))).val =
            (b (wirePairEquiv (k + 1) (q.castSucc, 1))).val) →
          T1.entry a1 = 1 := fun h => wireSubArray_entry_eq_one eUV W k _ a1 h
      have hl_zero : (¬ ∀ q : Fin k,
            (b (wirePairEquiv (k + 1) (q.castSucc, 0))).val =
            (b (wirePairEquiv (k + 1) (q.castSucc, 1))).val) →
          T1.entry a1 = 0 := fun h => wireSubArray_entry_eq_zero eUV W k _ a1 h
      have hr : T2.entry a2 =
          (if (b (wirePairEquiv (k + 1) (Fin.last k, 0))).val =
              (b (wirePairEquiv (k + 1) (Fin.last k, 1))).val then 1 else 0) := rfl
      have hsplit : (∀ q : Fin (k + 1),
            (b (wirePairEquiv (k + 1) (q, 0))).val =
            (b (wirePairEquiv (k + 1) (q, 1))).val) ↔
          (∀ q : Fin k,
              (b (wirePairEquiv (k + 1) (q.castSucc, 0))).val =
              (b (wirePairEquiv (k + 1) (q.castSucc, 1))).val) ∧
            (b (wirePairEquiv (k + 1) (Fin.last k, 0))).val =
            (b (wirePairEquiv (k + 1) (Fin.last k, 1))).val :=
        ⟨fun h => ⟨fun q => h q.castSucc, h (Fin.last k)⟩,
         fun ⟨h1, h2⟩ => Fin.lastCases h2 h1⟩
      by_cases hL : ∀ q : Fin (k + 1),
          (b (wirePairEquiv (k + 1) (q, 0))).val = (b (wirePairEquiv (k + 1) (q, 1))).val
      · obtain ⟨h1, h2⟩ := hsplit.mp hL
        rw [wireSubArray_entry_eq_one eUV W (k + 1) hk b hL, hl_one h1, hr, if_pos h2, mul_one]
      · have hnot : ¬ ((∀ q : Fin k,
            (b (wirePairEquiv (k + 1) (q.castSucc, 0))).val =
            (b (wirePairEquiv (k + 1) (q.castSucc, 1))).val) ∧
            (b (wirePairEquiv (k + 1) (Fin.last k, 0))).val =
            (b (wirePairEquiv (k + 1) (Fin.last k, 1))).val) := fun hh => hL (hsplit.mpr hh)
        rw [wireSubArray_entry_eq_zero eUV W (k + 1) hk b hL]
        rw [not_and_or] at hnot
        rcases hnot with h1 | h2
        · rw [hl_zero h1, zero_mul]
        · rw [hr, if_neg h2, mul_zero]
    have heq := scalePrice_eq_of_perm hP ePerm hloc hdim hent
    rw [hP.tensorProd_add, ih (Nat.le_of_lt hk_lt), scalePrice_wireTensor hP] at heq
    rw [← heq, Fin.sum_univ_castSucc]
    rfl

lemma scalePrice_wireArray {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} {lam : ℝ} (hP : ScalePrice V P lam) (W : V → V → ℕ) :
    P (wireArray W) = wireDot dist W := by
  classical
  let E := Fintype.card (V × V)
  let eUV : Fin E ≃ V × V := (Fintype.equivFin (V × V)).symm
  let eW : Fin (wireArray W).numLegs ≃ V × V × Bool := (Fintype.equivFin (V × V × Bool)).symm
  let Tsub := wireSubArray eUV W E le_rfl
  let e₀ : Fin (wireArray W).numLegs ≃ Fin (2 * E) :=
    { toFun := fun j => wirePairEquiv E (eUV.symm ((eW j).1, (eW j).2.1),
        if (eW j).2.2 then 1 else 0)
      invFun := fun i => eW.symm ((eUV ((wirePairEquiv E).symm i).1).1,
        (eUV ((wirePairEquiv E).symm i).1).2,
        ((wirePairEquiv E).symm i).2 = 1)
      left_inv := fun j => by
        dsimp only
        rw [(wirePairEquiv E).symm_apply_apply, eUV.apply_symm_apply]
        have htri : ((eW j).1, (eW j).2.1,
            decide ((if (eW j).2.2 then (1 : Fin 2) else 0) = 1)) = eW j := by
          refine Prod.ext rfl (Prod.ext rfl ?_)
          cases (eW j).2.2 <;> rfl
        rw [htri, eW.symm_apply_apply]
      right_inv := fun i => by
        dsimp only
        rw [eW.apply_symm_apply, eUV.symm_apply_apply]
        dsimp only
        by_cases h0 : ((wirePairEquiv E).symm i).2.val = 0
        · have hi0 : ((wirePairEquiv E).symm i).2 = 0 := Fin.ext h0
          rw [hi0]
          simp only [Fin.isValue, decide_eq_true_eq, ↓reduceIte, zero_ne_one]
          rw [← hi0, Prod.mk.eta, (wirePairEquiv E).apply_symm_apply]
        · have hlt : ((wirePairEquiv E).symm i).2.val < 2 := ((wirePairEquiv E).symm i).2.isLt
          have h1 : ((wirePairEquiv E).symm i).2.val = 1 := by omega
          have hi1 : ((wirePairEquiv E).symm i).2 = 1 := Fin.ext h1
          rw [hi1]
          simp only [Fin.isValue, ↓reduceIte, decide_true]
          rw [← hi1, Prod.mk.eta, (wirePairEquiv E).apply_symm_apply] }
  let e : Fin (wireArray W).numLegs ≃ Fin Tsub.numLegs := e₀
  have hloc : ∀ j, Tsub.loc (e j) = (wireArray W).loc j := fun j => by
    change (wireSubArray eUV W E le_rfl).loc
        (wirePairEquiv E (eUV.symm ((eW j).1, (eW j).2.1), if (eW j).2.2 then 1 else 0)) =
      (wireArray W).loc j
    rw [wireSubArray_loc, eUV.apply_symm_apply]
    dsimp only [wireArray, eW]
    cases ((Fintype.equivFin (V × V × Bool)).symm j).2.2 <;> rfl
  have hdim : ∀ j, Tsub.dim (e j) = (wireArray W).dim j := fun j => by
    change (wireSubArray eUV W E le_rfl).dim
        (wirePairEquiv E (eUV.symm ((eW j).1, (eW j).2.1), if (eW j).2.2 then 1 else 0)) =
      (wireArray W).dim j
    rw [wireSubArray_dim, eUV.apply_symm_apply]
    rfl
  have hent : ∀ b, (wireArray W).entry b =
      Tsub.entry (fun i => Fin.cast (by rw [← hdim (e.symm i), e.apply_symm_apply])
        (b (e.symm i))) := fun b => by
    have hiff : (∀ u v : V,
          (b (eW.symm (u, v, false))).val = (b (eW.symm (u, v, true))).val) ↔
        (∀ q : Fin E,
          (b (e.symm (wirePairEquiv E (q, 0)))).val =
          (b (e.symm (wirePairEquiv E (q, 1)))).val) := by
      have hsymm : ∀ x : Fin (2 * E),
          e.symm x = eW.symm ((eUV ((wirePairEquiv E).symm x).1).1,
            (eUV ((wirePairEquiv E).symm x).1).2,
            ((wirePairEquiv E).symm x).2 = 1) := fun _ => rfl
      constructor
      · intro h q
        have hq := h (eUV q).1 (eUV q).2
        have h0 : e.symm (wirePairEquiv E (q, 0)) = eW.symm ((eUV q).1, (eUV q).2, false) := by
          rw [hsymm, (wirePairEquiv E).symm_apply_apply]; simp
        have h1 : e.symm (wirePairEquiv E (q, 1)) = eW.symm ((eUV q).1, (eUV q).2, true) := by
          rw [hsymm, (wirePairEquiv E).symm_apply_apply]; simp
        rw [h0, h1]
        exact hq
      · intro h u v
        have hq := h (eUV.symm (u, v))
        have h0 : e.symm (wirePairEquiv E (eUV.symm (u, v), 0)) = eW.symm (u, v, false) := by
          rw [hsymm, (wirePairEquiv E).symm_apply_apply, eUV.apply_symm_apply]; simp
        have h1 : e.symm (wirePairEquiv E (eUV.symm (u, v), 1)) = eW.symm (u, v, true) := by
          rw [hsymm, (wirePairEquiv E).symm_apply_apply, eUV.apply_symm_apply]; simp
        rw [h0, h1] at hq
        exact hq
    have hWA_one : (∀ u v : V,
          (b (eW.symm (u, v, false))).val = (b (eW.symm (u, v, true))).val) →
        (wireArray W).entry b = 1 := fun h => by
      dsimp only [wireArray]; split_ifs <;> [rfl; contradiction]
    have hWA_zero : (¬ ∀ u v : V,
          (b (eW.symm (u, v, false))).val = (b (eW.symm (u, v, true))).val) →
        (wireArray W).entry b = 0 := fun h => by
      dsimp only [wireArray]; split_ifs <;> [contradiction; rfl]
    by_cases hL : ∀ u v : V,
        (b (eW.symm (u, v, false))).val = (b (eW.symm (u, v, true))).val
    · rw [hWA_one hL, wireSubArray_entry_eq_one]
      intro q
      simpa [Fin.val_cast] using hiff.mp hL q
    · rw [hWA_zero hL, wireSubArray_entry_eq_zero]
      intro hR
      apply hL
      exact hiff.mpr fun q => by simpa [Fin.val_cast] using hR q
  rw [← scalePrice_eq_of_perm hP e hloc hdim hent, scalePrice_wireSubArray hP eUV W E le_rfl]
  rw [Fintype.sum_equiv eUV _ (fun uv : V × V => (W uv.1 uv.2 : ℝ) * dist uv.1 uv.2)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

lemma scalePrice_wireImpl_bound {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} {L : ℝ} (hP : ScalePrice V P L)
    {D : V → V → ℕ} {k : ℕ} {S : Fin k → V → V → ℕ} (himpl : IsWireImpl D S) :
    wireDot dist D ≤ L * Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ (wireDot dist (S j) / L)) := by
  classical
  rcases himpl with ⟨hk, e, hloc, hsum⟩
  let WD := wireArray D
  let J := Finset.univ.filter (fun j : Fin k => ∃ a, e j a ≠ 0)
  have hJ_ne : J.Nonempty := by
    rcases WD.nonZero with ⟨a₀, ha₀⟩
    rw [hsum a₀] at ha₀
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha₀
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, a₀, hj⟩⟩
  let m := J.card
  have hm : 1 ≤ m := Finset.card_pos.mpr hJ_ne
  let eJ : Fin m ≃ J := (Finset.equivFin J).symm
  let entJ : Fin m → ((i : Fin WD.numLegs) → Fin (WD.dim i)) → ZMod 2 :=
    fun r a => e (eJ r).1 a
  have hE : ∀ r, ∃ a, entJ r a ≠ 0 := fun r => (Finset.mem_filter.mp (eJ r).2).2
  have hSum_eq : ∀ a, (∑ r : Fin m, entJ r a) = WD.entry a := by
    intro a
    rw [Fintype.sum_equiv eJ _ (fun j : J => e j.1 a) (fun _ => rfl)]
    rw [Finset.sum_coe_sort J (fun j => e j a)]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
      (fun j => ∃ a', e j a' ≠ 0) (fun j => e j a)
    have h0 : (∑ j ∈ Finset.univ.filter (fun j => ¬ ∃ a', e j a' ≠ 0), e j a) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hn := (Finset.mem_filter.mp hj).2
      push Not at hn
      exact hn a
    rw [h0, add_zero] at hsplit
    rw [hsplit, hsum a]
  have hSum_nz : ∃ a, (∑ r : Fin m, entJ r a) ≠ 0 := by
    rcases WD.nonZero with ⟨a₀, ha₀⟩
    exact ⟨a₀, by rwa [hSum_eq a₀]⟩
  have hlog := hP.sum_log hm WD.loc WD.dim WD.dim_pos entJ hE hSum_nz
  have hWD_eq : (⟨WD.numLegs, WD.loc, WD.dim, WD.dim_pos,
      fun a => ∑ r : Fin m, entJ r a, hSum_nz⟩ : PlacedTensor V) = WD :=
    placedTensor_eq_of_parts rfl (fun _ => rfl) (fun _ => rfl) (fun b => (hSum_eq b).symm)
  rw [hWD_eq, scalePrice_wireArray hP D] at hlog
  have hterm : ∀ r : Fin m,
      P ⟨WD.numLegs, WD.loc, WD.dim, WD.dim_pos, entJ r, hE r⟩ ≤ wireDot dist (S (eJ r).1) := by
    intro r
    have himg : IsLocalImage (wireArray (S (eJ r).1))
        ⟨WD.numLegs, WD.loc, WD.dim, WD.dim_pos, entJ r, hE r⟩ := hloc (eJ r).1
    exact (hP.localImage_le _ _ himg).trans_eq (scalePrice_wireArray hP (S (eJ r).1))
  have hsum_le : ∑ r : Fin m,
        (2 : ℝ) ^ (P ⟨WD.numLegs, WD.loc, WD.dim, WD.dim_pos, entJ r, hE r⟩ / L) ≤
      ∑ j : Fin k, (2 : ℝ) ^ (wireDot dist (S j) / L) := by
    calc ∑ r : Fin m,
          (2 : ℝ) ^ (P ⟨WD.numLegs, WD.loc, WD.dim, WD.dim_pos, entJ r, hE r⟩ / L)
      _ ≤ ∑ r : Fin m, (2 : ℝ) ^ (wireDot dist (S (eJ r).1) / L) :=
            Finset.sum_le_sum fun r _ =>
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (div_le_div_of_nonneg_right (hterm r) hP.lam_pos.le)
      _ = ∑ j ∈ J, (2 : ℝ) ^ (wireDot dist (S j) / L) := by
            rw [Fintype.sum_equiv eJ _ (fun j : J => (2 : ℝ) ^ (wireDot dist (S j.1) / L))
              (fun _ => rfl)]
            exact Finset.sum_coe_sort J (fun j => (2 : ℝ) ^ (wireDot dist (S j) / L))
      _ ≤ ∑ j : Fin k, (2 : ℝ) ^ (wireDot dist (S j) / L) :=
            Finset.sum_le_univ_sum_of_nonneg fun j => (Real.rpow_pos_of_pos (by norm_num) _).le
  have hpos_m : 0 < ∑ r : Fin m,
      (2 : ℝ) ^ (P ⟨WD.numLegs, WD.loc, WD.dim, WD.dim_pos, entJ r, hE r⟩ / L) :=
    Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hlog2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos_m hsum_le
  exact hlog.trans (mul_le_mul_of_nonneg_left hlog2 hP.lam_pos.le)

lemma scalePrice_implies_satisfiesEq3 {V : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace V] {P : PlacedTensor V → ℝ} {lam : ℝ} (hP : ScalePrice V P lam) :
    SatisfiesEq3 (dist : V → V → ℝ) := by
  intro D k S Tr himpl m hm
  have hk_pos : 1 ≤ k := himpl.1
  have htree_nn : 0 ≤ treeLength (dist : V → V → ℝ) Tr :=
    Finset.sum_nonneg fun _ _ => dist_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (|Real.logb 2 (k : ℝ)| + 1)
  have hδ : 0 < δ := by positivity
  let L := treeLength (dist : V → V → ℝ) Tr + δ
  have hL_pos : 0 < L := by positivity
  have hL_ge : treeLength (dist : V → V → ℝ) Tr ≤ L := by dsimp [L]; linarith
  have hP_L := scale_change_on_spanning_tree hP Tr hL_pos hL_ge
  have hbd := scalePrice_wireImpl_bound hP_L himpl
  have hsum_le : ∑ j : Fin k, (2 : ℝ) ^ (wireDot dist (S j) / L) ≤
      (k : ℝ) * (2 : ℝ) ^ (m / L) := by
    calc ∑ j : Fin k, (2 : ℝ) ^ (wireDot dist (S j) / L)
      _ ≤ ∑ _ : Fin k, (2 : ℝ) ^ (m / L) :=
            Finset.sum_le_sum fun j _ =>
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (div_le_div_of_nonneg_right (hm j) hL_pos.le)
      _ = (k : ℝ) * (2 : ℝ) ^ (m / L) := by simp
  have hpos_sum : 0 < ∑ j : Fin k, (2 : ℝ) ^ (wireDot dist (S j) / L) :=
    Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
      ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hlog2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos_sum hsum_le
  rw [Real.logb_mul hk_r.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.logb_rpow (by norm_num) (by norm_num)] at hlog2
  have hmul := mul_le_mul_of_nonneg_left hlog2 hL_pos.le
  rw [mul_add, mul_div_cancel₀ _ hL_pos.ne'] at hmul
  have herr : δ * Real.logb 2 (k : ℝ) ≤ ε := by
    calc δ * Real.logb 2 (k : ℝ)
      _ ≤ δ * (|Real.logb 2 (k : ℝ)| + 1) :=
            mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (by linarith)) hδ.le
      _ = ε := by dsimp [δ]; field_simp [(by positivity : 0 < |Real.logb 2 (k : ℝ)| + 1).ne']
  have hL_split : L * Real.logb 2 (k : ℝ) =
      treeLength (dist : V → V → ℝ) Tr * Real.logb 2 (k : ℝ) + δ * Real.logb 2 (k : ℝ) := by
    dsimp [L]; ring
  linarith [hbd, hmul, hL_split, herr]

noncomputable def scalePrice_implies_wireAdmissible {V : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace V] {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) :
    AdmissibleWireMetric V where
  distMat := dist
  symm := dist_comm
  diag_zero := dist_self
  nonneg := fun _ _ => dist_nonneg
  tri := dist_triangle
  wire_admissible := fun D k S himpl => by
    have h := scalePrice_wireImpl_bound hP himpl
    simpa only [one_mul, div_one] using h

lemma countable_placedTensor {Y : Type*} [Countable Y] : Countable (PlacedTensor Y) := by
  let Code := Σ n : ℕ, (Fin n → Y) × (Fin n → ℕ) × List (ZMod 2)
  let encode : PlacedTensor Y → Code := fun T =>
    ⟨T.numLegs, T.loc, T.dim,
      List.ofFn (fun i : Fin (Fintype.card ((j : Fin T.numLegs) → Fin (T.dim j))) =>
        T.entry ((Fintype.equivFin _).symm i))⟩
  refine Function.Injective.countable (f := encode) fun T₁ T₂ h => ?_
  have hn : T₁.numLegs = T₂.numLegs := congrArg Sigma.fst h
  cases T₁ with | mk n1 l1 d1 dp1 e1 nz1 =>
  cases T₂ with | mk n2 l2 d2 dp2 e2 nz2 =>
  dsimp at hn
  subst hn
  have h2 := eq_of_heq (Sigma.ext_iff.mp h).2
  have hl : l1 = l2 := congrArg Prod.fst h2
  have hd : d1 = d2 := congrArg (fun p => p.1) (congrArg Prod.snd h2)
  subst hl hd
  have hlist : List.ofFn (fun i : Fin (Fintype.card ((j : Fin n1) → Fin (d1 j))) =>
      e1 ((Fintype.equivFin _).symm i)) =
      List.ofFn (fun i : Fin (Fintype.card ((j : Fin n1) → Fin (d1 j))) =>
        e2 ((Fintype.equivFin _).symm i)) :=
    congrArg (fun p => p.2) (congrArg Prod.snd h2)
  have he : e1 = e2 := by
    funext a
    have hfn := congrArg (fun l => l[(Fintype.equivFin ((j : Fin n1) → Fin (d1 j)) a).val]?) hlist
    have hlt : (Fintype.equivFin ((j : Fin n1) → Fin (d1 j)) a).val <
        Fintype.card ((j : Fin n1) → Fin (d1 j)) := (Fintype.equivFin _ a).isLt
    rw [List.getElem?_ofFn, List.getElem?_ofFn, dif_pos hlt, dif_pos hlt] at hfn
    simpa using Option.some.inj hfn
  subst he
  rfl

private lemma wireArray_entry_eq_one {V : Type*} [Fintype V] (W : V → V → ℕ)
    (a : (i : Fin (wireArray W).numLegs) → Fin ((wireArray W).dim i))
    (h : ∀ u v : V,
      (a ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, false))).val =
      (a ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, true))).val) :
    (wireArray W).entry a = 1 := by
  dsimp only [wireArray]
  split_ifs with hc
  · rfl
  · exact absurd h hc

private lemma wireArray_entry_eq_zero {V : Type*} [Fintype V] (W : V → V → ℕ)
    (a : (i : Fin (wireArray W).numLegs) → Fin ((wireArray W).dim i))
    (h : ¬ ∀ u v : V,
      (a ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, false))).val =
      (a ((Fintype.equivFin (V × V × Bool)).symm.symm (u, v, true))).val) :
    (wireArray W).entry a = 0 := by
  dsimp only [wireArray]
  split_ifs with hc
  · exact absurd hc h
  · rfl

private lemma localImageEntry_mapEquiv {W V : Type*} [Fintype W]
    [Fintype V] (e : W ≃ V)
    (D : W → W → ℕ) (S : W → W → ℕ)
    (ent : ((i : Fin (wireArray D).numLegs) → Fin ((wireArray D).dim i)) → ZMod 2)
    (himg : LocalImageEntry (wireArray S) (wireArray D).numLegs (wireArray D).loc
      (wireArray D).dim ent) :
    let D' : V → V → ℕ := fun u v => D (e.symm u) (e.symm v)
    let S' : V → V → ℕ := fun u v => S (e.symm u) (e.symm v)
    let eW := (Fintype.equivFin (W × W × Bool)).symm
    let eV := (Fintype.equivFin (V × V × Bool)).symm
    let σ : Fin (wireArray D').numLegs ≃ Fin (wireArray D).numLegs :=
      { toFun := fun i => eW.symm (e.symm (eV i).1, e.symm (eV i).2.1, (eV i).2.2)
        invFun := fun j => eV.symm (e (eW j).1, e (eW j).2.1, (eW j).2.2)
        left_inv := fun i => by
          dsimp only
          rw [eW.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
          exact eV.symm_apply_apply i
        right_inv := fun j => by
          dsimp only
          rw [eV.apply_symm_apply, e.symm_apply_apply, e.symm_apply_apply]
          exact eW.symm_apply_apply j }
    have hdimD : ∀ i, (wireArray D).dim (σ i) = (wireArray D').dim i := fun i => by
      rw [show σ i = eW.symm (e.symm (eV i).1, e.symm (eV i).2.1, (eV i).2.2) from rfl]
      dsimp only [wireArray, D', eW, eV]
      rw [Equiv.symm_symm, Equiv.symm_apply_apply]
    LocalImageEntry (wireArray S') (wireArray D').numLegs (wireArray D').loc (wireArray D').dim
      (fun b => ent (fun j => Fin.cast (by rw [← hdimD (σ.symm j), σ.apply_symm_apply])
        (b (σ.symm j)))) := by
  classical
  intro D' S' eW eV σ hdimD
  rcases himg with ⟨supp, hs_in, hs_out, M, hM⟩
  let eW_S := (Fintype.equivFin (W × W × Bool)).symm
  let eV_S := (Fintype.equivFin (V × V × Bool)).symm
  let σS : Fin (wireArray S').numLegs ≃ Fin (wireArray S).numLegs :=
    { toFun := fun i => eW_S.symm (e.symm (eV_S i).1, e.symm (eV_S i).2.1, (eV_S i).2.2)
      invFun := fun j => eV_S.symm (e (eW_S j).1, e (eW_S j).2.1, (eW_S j).2.2)
      left_inv := fun i => by
        dsimp only
        rw [eW_S.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
        exact eV_S.symm_apply_apply i
      right_inv := fun j => by
        dsimp only
        rw [eV_S.apply_symm_apply, e.symm_apply_apply, e.symm_apply_apply]
        exact eW_S.symm_apply_apply j }
  have hσ : ∀ i, σ i = eW.symm (e.symm (eV i).1, e.symm (eV i).2.1, (eV i).2.2) :=
    fun _ => rfl
  have hσS : ∀ i, σS i = eW_S.symm (e.symm (eV_S i).1, e.symm (eV_S i).2.1, (eV_S i).2.2) :=
    fun _ => rfl
  have hlocD : ∀ i, e ((wireArray D).loc (σ i)) = (wireArray D').loc i := fun i => by
    rw [hσ]
    dsimp only [wireArray, D', eW, eV]
    rw [Equiv.symm_symm, Equiv.symm_apply_apply]
    cases ((Fintype.equivFin (V × V × Bool)).symm i).2.2 <;> simp
  have hlocS : ∀ i, e ((wireArray S).loc (σS i)) = (wireArray S').loc i := fun i => by
    rw [hσS]
    dsimp only [wireArray, S', eW_S, eV_S]
    rw [Equiv.symm_symm, Equiv.symm_apply_apply]
    cases ((Fintype.equivFin (V × V × Bool)).symm i).2.2 <;> simp
  have hdimS : ∀ i, (wireArray S).dim (σS i) = (wireArray S').dim i := fun i => by
    rw [hσS]
    dsimp only [wireArray, S', eW_S, eV_S]
    rw [Equiv.symm_symm, Equiv.symm_apply_apply]
  let suppV := supp.image e
  have hV_in : ∀ i, (wireArray S').loc i ∈ suppV := fun i => by
    rw [← hlocS i]; exact Finset.mem_image_of_mem e (hs_in (σS i))
  have hV_out : ∀ j, (wireArray D').loc j ∈ suppV := fun j => by
    rw [← hlocD j]; exact Finset.mem_image_of_mem e (hs_out (σ j))
  let MV : (y' : V) →
      (((j : {j : Fin (wireArray D').numLegs // (wireArray D').loc j = y'}) →
          Fin ((wireArray D').dim j.1)) →
        ((i : {i : Fin (wireArray S').numLegs // (wireArray S').loc i = y'}) →
          Fin ((wireArray S').dim i.1)) → ZMod 2) :=
    fun y' b' a' =>
      M (e.symm y')
        (fun j => Fin.cast (by rw [← hdimD (σ.symm j.1), σ.apply_symm_apply])
          (b' ⟨σ.symm j.1, by rw [← hlocD (σ.symm j.1), σ.apply_symm_apply, j.2]; simp⟩))
        (fun i => Fin.cast (by rw [← hdimS (σS.symm i.1), σS.apply_symm_apply])
          (a' ⟨σS.symm i.1, by rw [← hlocS (σS.symm i.1), σS.apply_symm_apply, i.2]; simp⟩))
  refine ⟨suppV, hV_in, hV_out, MV, fun b' => ?_⟩
  let b : (j : Fin (wireArray D).numLegs) → Fin ((wireArray D).dim j) :=
    fun j => Fin.cast (by rw [← hdimD (σ.symm j), σ.apply_symm_apply]) (b' (σ.symm j))
  dsimp only
  rw [hM b]
  let ea : ((i : Fin (wireArray S).numLegs) → Fin ((wireArray S).dim i)) ≃
      ((i' : Fin (wireArray S').numLegs) → Fin ((wireArray S').dim i')) :=
    { toFun := fun a i' => Fin.cast (hdimS i') (a (σS i'))
      invFun := fun a' i => Fin.cast (by rw [← hdimS (σS.symm i), σS.apply_symm_apply])
        (a' (σS.symm i))
      left_inv := fun a => by
        funext i; ext
        have ha_ext : ∀ {i₁ i₂ : Fin (wireArray S).numLegs}, i₁ = i₂ →
            (a i₁).val = (a i₂).val := by rintro i₁ _ rfl; rfl
        dsimp only [Fin.val_cast]
        exact ha_ext (σS.apply_symm_apply i)
      right_inv := fun a' => by
        funext i'; ext
        have ha'_ext : ∀ {i₁ i₂ : Fin (wireArray S').numLegs}, i₁ = i₂ →
            (a' i₁).val = (a' i₂).val := by rintro i₁ _ rfl; rfl
        dsimp only [Fin.val_cast]
        exact ha'_ext (σS.symm_apply_apply i') }
  rw [Fintype.sum_equiv ea _ (fun a' =>
      (wireArray S').entry a' * ∏ y' ∈ suppV, MV y' (fun j => b' j.1) (fun i => a' i.1))
    (fun a => ?_)]
  have hS_eq : (wireArray S).entry a = (wireArray S').entry (ea a) := by
    have ha_ext : ∀ {i₁ i₂ : Fin (wireArray S).numLegs}, i₁ = i₂ →
        (a i₁).val = (a i₂).val := by rintro i₁ _ rfl; rfl
    have hea : ∀ x : Fin (Fintype.card (V × V × Bool)),
        (ea a x).val = (a (σS x)).val := fun _ => rfl
    have hiff : (∀ u w : W,
          (a (eW_S.symm (u, w, false))).val = (a (eW_S.symm (u, w, true))).val) ↔
        (∀ u' v' : V,
          (ea a (eV_S.symm (u', v', false))).val = (ea a (eV_S.symm (u', v', true))).val) := by
      constructor
      · intro h u' v'
        have hw := h (e.symm u') (e.symm v')
        have h0 : σS (eV_S.symm (u', v', false)) = eW_S.symm (e.symm u', e.symm v', false) :=
          (hσS _).trans (by rw [eV_S.apply_symm_apply])
        have h1 : σS (eV_S.symm (u', v', true)) = eW_S.symm (e.symm u', e.symm v', true) :=
          (hσS _).trans (by rw [eV_S.apply_symm_apply])
        rw [hea, hea, ha_ext h0, ha_ext h1]
        exact hw
      · intro h u w
        have hv := h (e u) (e w)
        have h0 : σS (eV_S.symm (e u, e w, false)) = eW_S.symm (u, w, false) :=
          (hσS _).trans (by rw [eV_S.apply_symm_apply]; simp; rfl)
        have h1 : σS (eV_S.symm (e u, e w, true)) = eW_S.symm (u, w, true) :=
          (hσS _).trans (by rw [eV_S.apply_symm_apply]; simp; rfl)
        rw [hea, hea, ha_ext h0, ha_ext h1] at hv
        exact hv
    by_cases hL : ∀ u w : W,
        (a (eW_S.symm (u, w, false))).val = (a (eW_S.symm (u, w, true))).val
    · rw [wireArray_entry_eq_one _ _ hL, wireArray_entry_eq_one _ _ (hiff.mp hL)]
    · rw [wireArray_entry_eq_zero _ _ hL, wireArray_entry_eq_zero _ _ (fun h => hL (hiff.mpr h))]
  rw [hS_eq]
  congr 1
  have hprod := Finset.prod_image (f := fun y' => MV y' (fun j => b' j.1) (fun i => (ea a) i.1))
    (s := supp) (g := e) (fun _ _ _ _ h => e.injective h)
  change _ = ∏ y' ∈ suppV, MV y' (fun j => b' j.1) (fun i => (ea a) i.1)
  dsimp only [suppV]
  rw [hprod]
  have hMv_gen : ∀ (y y' : W) (_ : y' = y)
      (b₁ : ∀ j : {j : Fin (wireArray D).numLegs // (wireArray D).loc j = y'},
        Fin ((wireArray D).dim j.1))
      (b₂ : ∀ j : {j : Fin (wireArray D).numLegs // (wireArray D).loc j = y},
        Fin ((wireArray D).dim j.1))
      (_ : ∀ j h1 h2, (b₁ ⟨j, h1⟩).val = (b₂ ⟨j, h2⟩).val)
      (a₁ : ∀ i : {i : Fin (wireArray S).numLegs // (wireArray S).loc i = y'},
        Fin ((wireArray S).dim i.1))
      (a₂ : ∀ i : {i : Fin (wireArray S).numLegs // (wireArray S).loc i = y},
        Fin ((wireArray S).dim i.1))
      (_ : ∀ i h1 h2, (a₁ ⟨i, h1⟩).val = (a₂ ⟨i, h2⟩).val),
      M y' b₁ a₁ = M y b₂ a₂ := by
    rintro y y' rfl b₁ b₂ hb a₁ a₂ ha
    congr 1 <;> funext k <;> ext <;> [exact hb k.1 k.2 k.2; exact ha k.1 k.2 k.2]
  refine Finset.prod_congr rfl fun y _ => ?_
  dsimp only [MV]
  have ha_ext : ∀ {i₁ i₂ : Fin (wireArray S).numLegs}, i₁ = i₂ →
      (a i₁).val = (a i₂).val := by rintro i₁ _ rfl; rfl
  have hea' : ∀ i' : Fin (wireArray S').numLegs, (ea a i').val = (a (σS i')).val := fun _ => rfl
  refine (hMv_gen y (e.symm (e y)) (e.symm_apply_apply y) _ _ ?_ _ _ ?_).symm
  · intro _ _ _; rfl
  · intro i _ _
    exact (Fin.val_cast _ _).trans ((hea' _).trans (ha_ext (σS.apply_symm_apply i)))

noncomputable def admissibleWireMetric_pullback {W V : Type*} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (e : W ≃ V) (d : AdmissibleWireMetric V) :
    AdmissibleWireMetric W where
  distMat u v := d.distMat (e u) (e v)
  symm u v := d.symm (e u) (e v)
  diag_zero v := d.diag_zero (e v)
  nonneg u v := d.nonneg (e u) (e v)
  tri u v w := d.tri (e u) (e v) (e w)
  wire_admissible D k S himpl := by
    classical
    rcases himpl with ⟨hk, e_j, hloc, hsum⟩
    let D' : V → V → ℕ := fun u v => D (e.symm u) (e.symm v)
    let S' : Fin k → V → V → ℕ := fun j u v => S j (e.symm u) (e.symm v)
    let eW := (Fintype.equivFin (W × W × Bool)).symm
    let eV := (Fintype.equivFin (V × V × Bool)).symm
    let σ : Fin (wireArray D').numLegs ≃ Fin (wireArray D).numLegs :=
      { toFun := fun i => eW.symm (e.symm (eV i).1, e.symm (eV i).2.1, (eV i).2.2)
        invFun := fun j => eV.symm (e (eW j).1, e (eW j).2.1, (eW j).2.2)
        left_inv := fun i => by
          dsimp only
          rw [eW.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
          exact eV.symm_apply_apply i
        right_inv := fun j => by
          dsimp only
          rw [eV.apply_symm_apply, e.symm_apply_apply, e.symm_apply_apply]
          exact eW.symm_apply_apply j }
    have hdimD : ∀ i, (wireArray D).dim (σ i) = (wireArray D').dim i := fun i => by
      rw [show σ i = eW.symm (e.symm (eV i).1, e.symm (eV i).2.1, (eV i).2.2) from rfl]
      dsimp only [wireArray, D', eW, eV]
      rw [Equiv.symm_symm, Equiv.symm_apply_apply]
    let e_j' : Fin k → (((i : Fin (wireArray D').numLegs) → Fin ((wireArray D').dim i)) →
        ZMod 2) :=
      fun j b => e_j j (fun i => Fin.cast (by rw [← hdimD (σ.symm i), σ.apply_symm_apply])
        (b (σ.symm i)))
    have hloc' : ∀ j, LocalImageEntry (wireArray (S' j)) (wireArray D').numLegs
        (wireArray D').loc (wireArray D').dim (e_j' j) :=
      fun j => localImageEntry_mapEquiv e D (S j) (e_j j) (hloc j)
    have hsum' : ∀ b, (wireArray D').entry b = ∑ j : Fin k, e_j' j b := fun b => by
      let a : (i : Fin (wireArray D).numLegs) → Fin ((wireArray D).dim i) :=
        fun i => Fin.cast (by rw [← hdimD (σ.symm i), σ.apply_symm_apply]) (b (σ.symm i))
      have hDa : (wireArray D').entry b = (wireArray D).entry a := by
        have hb_ext : ∀ {i₁ i₂ : Fin (wireArray D').numLegs}, i₁ = i₂ →
            (b i₁).val = (b i₂).val := by
          rintro i₁ _ rfl
          rfl
        have hσ_symm : ∀ j : Fin (wireArray D).numLegs,
            σ.symm j = eV.symm (e (eW j).1, e (eW j).2.1, (eW j).2.2) := fun _ => rfl
        have hiff : (∀ u' v' : V,
              (b (eV.symm (u', v', false))).val = (b (eV.symm (u', v', true))).val) ↔
            (∀ u w : W,
              (a (eW.symm (u, w, false))).val = (a (eW.symm (u, w, true))).val) := by
          constructor
          · intro h u w
            have hv := h (e u) (e w)
            have h0 : σ.symm (eW.symm (u, w, false)) = eV.symm (e u, e w, false) :=
              (hσ_symm _).trans (by rw [eW.apply_symm_apply])
            have h1 : σ.symm (eW.symm (u, w, true)) = eV.symm (e u, e w, true) :=
              (hσ_symm _).trans (by rw [eW.apply_symm_apply])
            dsimp only [a, Fin.val_cast]
            rw [hb_ext h0, hb_ext h1]
            exact hv
          · intro h u' v'
            have hw := h (e.symm u') (e.symm v')
            have h0 : σ.symm (eW.symm (e.symm u', e.symm v', false)) = eV.symm (u', v', false) :=
              (hσ_symm _).trans (by rw [eW.apply_symm_apply]; simp; rfl)
            have h1 : σ.symm (eW.symm (e.symm u', e.symm v', true)) = eV.symm (u', v', true) :=
              (hσ_symm _).trans (by rw [eW.apply_symm_apply]; simp; rfl)
            dsimp only [a, Fin.val_cast] at hw
            rw [hb_ext h0, hb_ext h1] at hw
            exact hw
        by_cases hL : ∀ u' v' : V,
            (b (eV.symm (u', v', false))).val = (b (eV.symm (u', v', true))).val
        · rw [wireArray_entry_eq_one _ _ hL, wireArray_entry_eq_one _ _ (hiff.mp hL)]
        · rw [wireArray_entry_eq_zero _ _ hL,
            wireArray_entry_eq_zero _ _ (fun h => hL (hiff.mpr h))]
      rw [hDa, hsum a]
    have hadm := d.wire_admissible D' k S' ⟨hk, e_j', hloc', hsum'⟩
    have hdotD : wireDot d.distMat D' = wireDot (fun u v => d.distMat (e u) (e v)) D := by
      dsimp only [wireDot]
      refine Fintype.sum_equiv e.symm _ _ fun u => ?_
      refine Fintype.sum_equiv e.symm _ _ fun v => ?_
      simp [D']
    have hdotS : ∀ j, wireDot d.distMat (S' j) =
        wireDot (fun u v => d.distMat (e u) (e v)) (S j) := fun j => by
      dsimp only [wireDot]
      refine Fintype.sum_equiv e.symm _ _ fun u => ?_
      refine Fintype.sum_equiv e.symm _ _ fun v => ?_
      simp [S']
    simpa [hdotD, hdotS] using hadm

private lemma finiteScale_wireTensor_le {Y : Type*} [PseudoMetricSpace Y]
    {P : PlacedTensor Y → ℝ} {Ts : List (PlacedTensor Y)}
    (h0 : P (scalarOne Y) = 0)
    (hw1 : ∀ u v : Y, P (wireTensor u v 1) = dist u v)
    (hadd : ∀ T₁ T₂, T₁ ∈ Ts → T₂ ∈ Ts → tensorProd T₁ T₂ ∈ Ts →
      P (tensorProd T₁ T₂) = P T₁ + P T₂)
    (himg : ∀ T₁ T₂, T₁ ∈ Ts → T₂ ∈ Ts → IsLocalImage T₁ T₂ → P T₂ ≤ P T₁)
    (u v : Y) (w : ℕ)
    (hTs_s : scalarOne Y ∈ Ts)
    (hTs_1 : wireTensor u v 1 ∈ Ts)
    (hTs_w : ∀ q ≤ w, wireTensor u v q ∈ Ts)
    (hTs_p : ∀ q < w, tensorProd (wireTensor u v 1) (wireTensor u v q) ∈ Ts) :
    P (wireTensor u v w) ≤ (w : ℝ) * dist u v := by
  classical
  induction w with
  | zero =>
    have hzero : IsLocalImage (scalarOne Y) (wireTensor u v 0) := by
      refine ⟨{u, v}, fun i => Fin.elim0 i, fun j => by fin_cases j <;> simp [wireTensor], ?_⟩
      refine ⟨fun _ _ _ => 1, fun b => ?_⟩
      have hb : ∀ k : Fin 2, (b k).val = 0 := fun k => by
        have := (b k).isLt; simp only [wireTensor, pow_zero] at this; omega
      let a₀ : (i : Fin (scalarOne Y).numLegs) → Fin ((scalarOne Y).dim i) := fun i => Fin.elim0 i
      have hsum1 : (∑ a : (i : Fin (scalarOne Y).numLegs) → Fin ((scalarOne Y).dim i),
          (scalarOne Y).entry a * ∏ _y ∈ ({u, v} : Finset Y), (1 : ZMod 2)) = 1 := by
        rw [Finset.sum_eq_single a₀ (s := Finset.univ)
          (fun a _ ha => absurd (funext fun i => Fin.elim0 i) ha)
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [scalarOne]
      rw [hsum1]
      simp [wireTensor, hb 0, hb 1]
    have hle := himg _ _ hTs_s (hTs_w 0 le_rfl) hzero
    rw [h0] at hle
    simpa using hle
  | succ q ih =>
    have h1 := (wireTensor_split_equiv u v q).1
    have hq_in : wireTensor u v q ∈ Ts := hTs_w q (Nat.le_succ q)
    have hp_in : tensorProd (wireTensor u v 1) (wireTensor u v q) ∈ Ts :=
      hTs_p q (Nat.lt_succ_self q)
    have hle := himg _ _ hp_in (hTs_w (q + 1) le_rfl) h1
    rw [hadd _ _ hTs_1 hq_in hp_in, hw1] at hle
    have ihq := ih (fun r hr => hTs_w r (Nat.le_trans hr (Nat.le_succ q)))
      (fun r hr => hTs_p r (Nat.lt_of_lt_of_le hr (Nat.le_succ q)))
    push_cast
    linarith

private noncomputable def wireChainList {Y : Type*} (u v : Y) (w : ℕ) : List (PlacedTensor Y) :=
  wireTensor u v 1 ::
    (List.range (w + 1)).map (fun q => wireTensor u v q) ++
    (List.range w).map (fun q => tensorProd (wireTensor u v 1) (wireTensor u v q))

private noncomputable def transportList {Y : Type*} (z₀ : Y) (T : PlacedTensor Y) :
    List (PlacedTensor Y) :=
  let w : Fin T.numLegs → ℕ := fun i => Nat.clog 2 (T.dim i)
  let pref : ℕ → Fin T.numLegs → Y := fun k i => if i.val < k then T.loc i else z₀
  scalarOne Y ::
    (List.range (T.numLegs + 1)).map (fun k => ({ T with loc := pref k } : PlacedTensor Y)) ++
    (List.finRange T.numLegs).flatMap (fun i =>
      tensorProd { T with loc := pref i.val } (wireTensor z₀ (T.loc i) (w i)) ::
        wireChainList z₀ (T.loc i) (w i))

private lemma finiteScale_bound_from_base {Y : Type*} [PseudoMetricSpace Y]
    {P : PlacedTensor Y → ℝ} {Ts : List (PlacedTensor Y)}
    (hnn : ∀ T, 0 ≤ P T)
    (h0 : P (scalarOne Y) = 0)
    (hw1 : ∀ u v : Y, P (wireTensor u v 1) = dist u v)
    (hadd : ∀ T₁ T₂, T₁ ∈ Ts → T₂ ∈ Ts → tensorProd T₁ T₂ ∈ Ts →
      P (tensorProd T₁ T₂) = P T₁ + P T₂)
    (himg : ∀ T₁ T₂, T₁ ∈ Ts → T₂ ∈ Ts → IsLocalImage T₁ T₂ → P T₂ ≤ P T₁)
    (z₀ : Y) (T : PlacedTensor Y) (hSub : ∀ X ∈ transportList z₀ T, X ∈ Ts) :
    P T ≤ ∑ i : Fin T.numLegs, (Nat.clog 2 (T.dim i) : ℝ) * dist z₀ (T.loc i) := by
  classical
  let w : Fin T.numLegs → ℕ := fun i => Nat.clog 2 (T.dim i)
  let pref : ℕ → Fin T.numLegs → Y := fun k i => if i.val < k then T.loc i else z₀
  have hTs_s : scalarOne Y ∈ Ts := hSub _ (by simp [transportList])
  have hPref_in : ∀ k ≤ T.numLegs, ({ T with loc := pref k } : PlacedTensor Y) ∈ Ts :=
    fun k hk => by
    refine hSub _ (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ ?_)))
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  have hWire_bd : ∀ i : Fin T.numLegs,
      P (wireTensor z₀ (T.loc i) (w i)) ≤ (w i : ℝ) * dist z₀ (T.loc i) := fun i => by
    have hChain : ∀ X ∈ wireChainList z₀ (T.loc i) (w i), X ∈ Ts := fun X hX => by
      refine hSub _ (List.mem_append.mpr (Or.inr ?_))
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_of_mem _ hX⟩
    refine finiteScale_wireTensor_le h0 hw1 hadd himg z₀ (T.loc i) (w i) hTs_s ?_ ?_ ?_
    · apply hChain; simp [wireChainList]
    · intro q hq
      apply hChain
      simp only [wireChainList, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
      left; right
      exact ⟨q, Nat.lt_succ_of_le hq, rfl⟩
    · intro q hq
      apply hChain
      simp only [wireChainList, List.mem_append, List.mem_map, List.mem_range]
      right
      exact ⟨q, hq, rfl⟩
  have hstep : ∀ k ≤ T.numLegs,
      P { T with loc := pref k } ≤
        ∑ i : Fin T.numLegs, if i.val < k then (w i : ℝ) * dist z₀ (T.loc i) else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hp0 : { T with loc := pref 0 } = mapTensorLoc (fun _ => z₀) T := by
        refine placedTensor_eq_of_parts rfl (fun i => by simp [pref, mapTensorLoc])
          (fun _ => rfl) (fun _ => rfl)
      have h0le := himg _ _ hTs_s (hPref_in 0 (Nat.zero_le _))
        (by rw [hp0]; exact isLocalImage_singleSite_from_scalarOne z₀ T)
      rw [h0] at h0le
      simpa using h0le
    | succ k ih =>
      intro hk
      have hk_lt : k < T.numLegs := Nat.lt_of_succ_le hk
      let i₀ : Fin T.numLegs := ⟨k, hk_lt⟩
      have ihk := ih (Nat.le_of_lt hk_lt)
      let Tk : PlacedTensor Y := { T with loc := pref k }
      have hloc_k : Tk.loc i₀ = z₀ := by simp [Tk, pref, i₀]
      have hw_dim : Tk.dim i₀ ≤ 2 ^ w i₀ := Nat.le_pow_clog Nat.one_lt_two (T.dim i₀)
      have himg1 := isLocalImage_transport_one Tk i₀ (T.loc i₀) (w i₀) hw_dim
      rw [hloc_k] at himg1
      have hTk_in : Tk ∈ Ts := hPref_in k (Nat.le_of_lt hk_lt)
      have hW_in : wireTensor z₀ (T.loc i₀) (w i₀) ∈ Ts := by
        refine hSub _ (List.mem_append.mpr (Or.inr ?_))
        refine List.mem_flatMap.mpr ⟨i₀, List.mem_finRange i₀, List.mem_cons_of_mem _ ?_⟩
        refine List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ ?_))
        exact List.mem_map.mpr ⟨w i₀, List.mem_range.mpr (Nat.lt_succ_self _), rfl⟩
      have hProd_in : tensorProd Tk (wireTensor z₀ (T.loc i₀) (w i₀)) ∈ Ts := by
        refine hSub _ (List.mem_append.mpr (Or.inr ?_))
        exact List.mem_flatMap.mpr ⟨i₀, List.mem_finRange i₀, List.mem_cons_self⟩
      have hupd : { T with loc := pref (k + 1) } =
          { Tk with loc := Function.update Tk.loc i₀ (T.loc i₀) } := by
        refine placedTensor_eq_of_parts rfl (fun i => ?_) (fun _ => rfl) (fun _ => rfl)
        by_cases hi : i = i₀
        · subst hi; simp [Tk, pref, i₀]
        · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
          have hlt : (i.val < k + 1) ↔ (i.val < k) := by omega
          simp [Tk, pref, Function.update_of_ne hi, hlt]
      have hNext_in : { Tk with loc := Function.update Tk.loc i₀ (T.loc i₀) } ∈ Ts := by
        rw [← hupd]; exact hPref_in (k + 1) hk
      have hle := himg _ _ hProd_in hNext_in himg1
      rw [hadd _ _ hTk_in hW_in hProd_in, ← hupd] at hle
      have hsum : (∑ i : Fin T.numLegs,
            if i.val < k + 1 then (w i : ℝ) * dist z₀ (T.loc i) else 0) =
          (∑ i : Fin T.numLegs,
            if i.val < k then (w i : ℝ) * dist z₀ (T.loc i) else 0) +
            (w i₀ : ℝ) * dist z₀ (T.loc i₀) := by
        have hsplit : ∀ i : Fin T.numLegs,
            (if i.val < k + 1 then (w i : ℝ) * dist z₀ (T.loc i) else 0) =
            (if i.val < k then (w i : ℝ) * dist z₀ (T.loc i) else 0) +
              (if i = i₀ then (w i₀ : ℝ) * dist z₀ (T.loc i₀) else 0) := fun i => by
          by_cases hi : i = i₀
          · subst hi; simp [i₀]
          · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
            have hlt : (i.val < k + 1) ↔ (i.val < k) := by omega
            simp [hi, hlt]
        simp_rw [hsplit, Finset.sum_add_distrib]
        simp
      rw [hsum]
      have hwb := hWire_bd i₀
      have hnn_unused : 0 ≤ P Tk := hnn Tk
      linarith
  have hfull := hstep T.numLegs le_rfl
  have hpfull : { T with loc := pref T.numLegs } = T :=
    placedTensor_eq_of_parts rfl (fun i => by simp [pref, i.isLt]) (fun _ => rfl) (fun _ => rfl)
  rw [hpfull] at hfull
  have hsum_full : (∑ i : Fin T.numLegs,
      if i.val < T.numLegs then (w i : ℝ) * dist z₀ (T.loc i) else 0) =
      ∑ i : Fin T.numLegs, (w i : ℝ) * dist z₀ (T.loc i) :=
    Finset.sum_congr rfl fun i _ => if_pos i.isLt
  rwa [hsum_full] at hfull

private lemma scale1_of_wireAdmissible_aux (hS1S2 : S1S2Hypotheses)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] [PseudoMetricSpace W]
    (d : AdmissibleWireMetric W) (hd : ∀ u v : W, dist u v = d.distMat u v) :
    ∃ P : PlacedTensor W → ℝ, ScalePrice W P 1 := by
  classical
  obtain ⟨surj, hsurj⟩ :=
    @exists_surjective_nat (PlacedTensor W) ⟨scalarOne W⟩ countable_placedTensor
  let Ts : ℕ → List (PlacedTensor W) := fun N => (List.range (N + 1)).map surj
  let PN : ℕ → PlacedTensor W → ℝ := fun N =>
    (hS1S2.scale1_finite_tensor_extension d (Ts N)).choose
  have hPN : ∀ N,
      (∀ T, 0 ≤ PN N T) ∧
      PN N (scalarOne W) = 0 ∧
      (∀ u v : W, PN N (wireTensor u v 1) = d.distMat u v) ∧
      (∀ T₁ T₂, T₁ ∈ Ts N → T₂ ∈ Ts N → tensorProd T₁ T₂ ∈ Ts N →
        PN N (tensorProd T₁ T₂) = PN N T₁ + PN N T₂) ∧
      (∀ T₁ T₂, T₁ ∈ Ts N → T₂ ∈ Ts N → IsLocalImage T₁ T₂ → PN N T₂ ≤ PN N T₁) ∧
      (∀ {m n : ℕ}, 1 ≤ m → ∀ (loc : Fin n → W) (dim : Fin n → ℕ)
        (hdim : ∀ i, 0 < dim i)
        (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
        (hE : ∀ j, ∃ a, entries j a ≠ 0)
        (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0),
        (∀ j, (⟨n, loc, dim, hdim, entries j, hE j⟩ : PlacedTensor W) ∈ Ts N) →
        (⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩ :
          PlacedTensor W) ∈ Ts N →
        PN N ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩ ≤
          Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ PN N ⟨n, loc, dim, hdim, entries j, hE j⟩)) :=
    fun N => (hS1S2.scale1_finite_tensor_extension d (Ts N)).choose_spec
  let z₀ : W := Classical.arbitrary W
  let bound : PlacedTensor W → ℝ := fun T =>
    ∑ i : Fin T.numLegs, (Nat.clog 2 (T.dim i) : ℝ) * dist z₀ (T.loc i)
  have hbound_nn : ∀ T, 0 ≤ bound T := fun T =>
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) dist_nonneg
  let f : ℕ → PlacedTensor W → ℝ := fun N T => min (PN N T) (bound T)
  have hf_bd : ∀ N T, 0 ≤ f N T ∧ f N T ≤ bound T := fun N T =>
    ⟨le_min ((hPN N).1 T) (hbound_nn T), min_le_right _ _⟩
  obtain ⟨φ, hφ_mono, hφ_lim⟩ :=
    @diag_subseq_countable (PlacedTensor W) countable_placedTensor f (fun _ => 0) bound hf_bd
  let P : PlacedTensor W → ℝ := fun T => (hφ_lim T).choose
  have hP_tend : ∀ T, Filter.Tendsto (fun n => f (φ n) T) Filter.atTop (nhds (P T)) :=
    fun T => (hφ_lim T).choose_spec
  have hex_idx : ∀ L : List (PlacedTensor W), ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ X ∈ L, X ∈ Ts N := by
    intro L
    induction L with
    | nil => exact ⟨0, fun _ _ _ h => absurd h (by simp)⟩
    | cons X L ih =>
      obtain ⟨k, hk⟩ := hsurj X
      obtain ⟨N₁, hN₁⟩ := ih
      refine ⟨max k N₁, fun N hN Y hY => ?_⟩
      rcases List.mem_cons.mp hY with rfl | hYL
      · exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), hk⟩
      · exact hN₁ N (le_trans (le_max_right _ _) hN) Y hYL
  have hEv_in : ∀ T, ∀ᶠ n in Filter.atTop, T ∈ Ts (φ n) ∧ f (φ n) T = PN (φ n) T := by
    intro T
    obtain ⟨N₀, hN₀⟩ := hex_idx (T :: transportList z₀ T)
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
    have hφ_ge : N₀ ≤ φ n := le_trans hn (hφ_mono.id_le n)
    have hT_in : T ∈ Ts (φ n) := hN₀ (φ n) hφ_ge T List.mem_cons_self
    have hSub : ∀ X ∈ transportList z₀ T, X ∈ Ts (φ n) :=
      fun X hX => hN₀ (φ n) hφ_ge X (List.mem_cons_of_mem _ hX)
    have hle := finiteScale_bound_from_base (hPN (φ n)).1 (hPN (φ n)).2.1
      (fun u v => ((hPN (φ n)).2.2.1 u v).trans (hd u v).symm)
      (hPN (φ n)).2.2.2.1 (hPN (φ n)).2.2.2.2.1 z₀ T hSub
    exact ⟨hT_in, min_eq_left hle⟩
  refine ⟨P, ?_⟩
  refine
    { lam_pos := one_pos
      nonneg := fun T => le_of_tendsto_of_tendsto tendsto_const_nhds (hP_tend T)
        (Filter.Eventually.of_forall fun n => (hf_bd (φ n) T).1)
      scalarOne_zero := by
        have hconst : Filter.Tendsto (fun n => f (φ n) (scalarOne W)) Filter.atTop (nhds 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hEv_in (scalarOne W)] with n hn
          rw [hn.2, (hPN (φ n)).2.1]
        exact tendsto_nhds_unique (hP_tend (scalarOne W)) hconst
      tensorProd_add := fun T₁ T₂ => by
        have hsum_t := (hP_tend T₁).add (hP_tend T₂)
        have hEq : Filter.Tendsto (fun n => f (φ n) (tensorProd T₁ T₂))
            Filter.atTop (nhds (P T₁ + P T₂)) := by
          refine hsum_t.congr' ?_
          filter_upwards [hEv_in T₁, hEv_in T₂, hEv_in (tensorProd T₁ T₂)] with n h1 h2 h12
          rw [h1.2, h2.2, h12.2, (hPN (φ n)).2.2.2.1 T₁ T₂ h1.1 h2.1 h12.1]
        exact tendsto_nhds_unique (hP_tend (tensorProd T₁ T₂)) hEq
      localImage_le := fun T₁ T₂ himg => by
        refine le_of_tendsto_of_tendsto (hP_tend T₂) (hP_tend T₁) ?_
        filter_upwards [hEv_in T₁, hEv_in T₂] with n h1 h2
        rw [h1.2, h2.2]
        exact (hPN (φ n)).2.2.2.2.1 T₁ T₂ h1.1 h2.1 himg
      sum_log := by
        intro m n hm loc dim hdim entries hE hSum
        let T : Fin m → PlacedTensor W := fun j => ⟨n, loc, dim, hdim, entries j, hE j⟩
        let S : PlacedTensor W :=
          ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩
        have hT_all : ∀ᶠ k in Filter.atTop, ∀ j : Fin m, T j ∈ Ts (φ k) ∧
            f (φ k) (T j) = PN (φ k) (T j) :=
          Filter.eventually_all.mpr fun j => hEv_in (T j)
        have hRHS_tend : Filter.Tendsto
            (fun k => (1 : ℝ) * Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ (f (φ k) (T j) / 1)))
            Filter.atTop
            (nhds ((1 : ℝ) * Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ (P (T j) / 1)))) := by
          have hpow : ∀ j : Fin m, Filter.Tendsto
              (fun k => (2 : ℝ) ^ (f (φ k) (T j) / 1)) Filter.atTop
              (nhds ((2 : ℝ) ^ (P (T j) / 1))) := fun j =>
            tendsto_const_nhds.rpow ((hP_tend (T j)).div_const 1) (Or.inl (by norm_num))
          have hsum_t : Filter.Tendsto
              (fun k => ∑ j : Fin m, (2 : ℝ) ^ (f (φ k) (T j) / 1)) Filter.atTop
              (nhds (∑ j : Fin m, (2 : ℝ) ^ (P (T j) / 1))) :=
            tendsto_finsetSum Finset.univ fun j _ => hpow j
          have hsum_pos : ∑ j : Fin m, (2 : ℝ) ^ (P (T j) / 1) ≠ 0 := by
            have h0 : 0 < ∑ j : Fin m, (2 : ℝ) ^ (P (T j) / 1) :=
              Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
                ⟨⟨0, hm⟩, Finset.mem_univ _⟩
            exact h0.ne'
          exact (hsum_t.logb hsum_pos).const_mul 1
        refine le_of_tendsto_of_tendsto (hP_tend S) hRHS_tend ?_
        filter_upwards [hT_all, hEv_in S] with k hT hS
        simp only [one_mul, div_one]
        rw [hS.2]
        have hsum_log := (hPN (φ k)).2.2.2.2.2 hm loc dim hdim entries hE hSum
          (fun j => (hT j).1) hS.1
        refine hsum_log.trans_eq ?_
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(hT j).2]
      wire_dist := fun u v => by
        have hconst : Filter.Tendsto (fun n => f (φ n) (wireTensor u v 1))
            Filter.atTop (nhds (dist u v)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hEv_in (wireTensor u v 1)] with n hn
          rw [hn.2, (hPN (φ n)).2.2.1 u v, ← hd u v]
        exact tendsto_nhds_unique (hP_tend (wireTensor u v 1)) hconst }

lemma scale1_of_wireAdmissible (hS1S2 : S1S2Hypotheses)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (d : AdmissibleWireMetric W) :
    letI := mkPseudoMetricSpace d.distMat d.diag_zero d.symm d.tri
    ∃ P : PlacedTensor W → ℝ, ScalePrice W P 1 :=
  letI := mkPseudoMetricSpace d.distMat d.diag_zero d.symm d.tri
  scale1_of_wireAdmissible_aux hS1S2 d (fun _ _ => rfl)

private inductive EmptyTestCarrier : Type
  | pt

@[instance_reducible]
private def punitCat0 : Geometry.Cat0GeodesicSpace EmptyTestCarrier where
  dist _ _ := 0
  dist_self _ := rfl
  dist_comm _ _ := rfl
  dist_triangle _ _ _ := by norm_num
  seg _ _ _ := EmptyTestCarrier.pt
  seg_zero x _ := by cases x; rfl
  seg_one _ y := by cases y; rfl
  seg_dist_left _ _ _ _ := by norm_num
  seg_dist_right _ _ _ _ := by norm_num
  seg_convex _ _ _ _ _ _ := by norm_num
  cat0_ineq _ _ _ _ _ := by norm_num

private noncomputable def punitTestSpace : TestSpace where
  Carrier := EmptyTestCarrier
  cat0 := punitCat0
  complete := @CompleteSpace.mk EmptyTestCarrier punitCat0.toPseudoMetricSpace.toUniformSpace
    (fun {_} _ => ⟨EmptyTestCarrier.pt, fun s hs => by
      have hmem : EmptyTestCarrier.pt ∈ s :=
        @mem_of_mem_nhds EmptyTestCarrier
          punitCat0.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ hs
      have huniv : s = Set.univ := Set.eq_univ_of_forall fun u => by cases u; exact hmem
      rw [huniv]; exact Filter.univ_mem⟩)
  price _ := 0
  price_nonneg _ := le_rfl
  price_scalarOne := rfl
  price_tensorProd _ _ := by norm_num
  price_localImage _ _ _ := le_rfl
  price_sum hm _ _ _ _ _ _ := by
    apply Real.logb_nonneg (by norm_num)
    simp only [Real.rpow_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hm
  wire_dist _ _ := rfl

private def optFinEquiv (m : ℕ) : Option (Fin m) ≃ Fin (m + 1) where
  toFun
    | none => Fin.last m
    | some i => i.castSucc
  invFun j := if h : j.val < m then some ⟨j.val, h⟩ else none
  left_inv
    | none => by simp
    | some i => by simp [i.isLt]
  right_inv j := by
    by_cases h : j.val < m
    · simp only [h, dif_pos]; exact Fin.ext rfl
    · simp only [h, dif_neg, not_false_eq_true]
      exact Fin.ext (by have := j.isLt; simp; omega)

private lemma optFinEquiv_symm_castSucc (m : ℕ) (x : Fin m) :
    (optFinEquiv m).symm x.castSucc = some x := by
  have hdef : (optFinEquiv m).symm x.castSucc =
      if h : x.castSucc.val < m then some (⟨x.castSucc.val, h⟩ : Fin m) else none := rfl
  rw [hdef, dif_pos (by simp [Fin.val_castSucc])]
  rfl

private lemma optFinEquiv_symm_last (m : ℕ) :
    (optFinEquiv m).symm (Fin.last m) = none := by
  have hdef : (optFinEquiv m).symm (Fin.last m) =
      if h : (Fin.last m).val < m then some (⟨(Fin.last m).val, h⟩ : Fin m) else none := rfl
  rw [hdef, dif_neg (by simp)]

private def towerU (M n : ℕ) (hM : 0 < M) : Fin (M + n) :=
  if h : (Nat.unpair n).1 < M + n then ⟨(Nat.unpair n).1, h⟩ else ⟨0, by omega⟩

private def towerV (M n : ℕ) (hM : 0 < M) : Fin (M + n) :=
  if h : (Nat.unpair n).2 < M + n then ⟨(Nat.unpair n).2, h⟩ else ⟨0, by omega⟩

private noncomputable def wireMetricTower (hS1S2 : S1S2Hypotheses) {M : ℕ} (hM : 0 < M)
    (d₀ : AdmissibleWireMetric (Fin M)) : (n : ℕ) → AdmissibleWireMetric (Fin (M + n))
  | 0 => d₀
  | n + 1 =>
    let prev := wireMetricTower hS1S2 hM d₀ n
    let d' := (hS1S2.midpoint_extension_wireAdmissible prev
      (towerU M n hM) (towerV M n hM)).choose
    admissibleWireMetric_pullback (optFinEquiv (M + n)).symm d'

private lemma wireMetricTower_succ_cast (hS1S2 : S1S2Hypotheses) {M : ℕ} (hM : 0 < M)
    (d₀ : AdmissibleWireMetric (Fin M)) (n : ℕ) (x y : Fin (M + n)) :
    (wireMetricTower hS1S2 hM d₀ (n + 1)).distMat x.castSucc y.castSucc =
      (wireMetricTower hS1S2 hM d₀ n).distMat x y := by
  dsimp only [wireMetricTower, admissibleWireMetric_pullback]
  have hspec := (hS1S2.midpoint_extension_wireAdmissible
    (wireMetricTower hS1S2 hM d₀ n) (towerU M n hM) (towerV M n hM)).choose_spec
  rw [optFinEquiv_symm_castSucc, optFinEquiv_symm_castSucc]
  exact hspec.1 x y

private lemma wireMetricTower_le (hS1S2 : S1S2Hypotheses) {M : ℕ} (hM : 0 < M)
    (d₀ : AdmissibleWireMetric (Fin M)) {k n : ℕ} (hkn : k ≤ n) (x y : Fin (M + k)) :
    (wireMetricTower hS1S2 hM d₀ n).distMat
        (Fin.castLE (Nat.add_le_add_left hkn M) x)
        (Fin.castLE (Nat.add_le_add_left hkn M) y) =
      (wireMetricTower hS1S2 hM d₀ k).distMat x y := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkn
    rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · rfl
    · have hle : k ≤ n := Nat.lt_succ_iff.mp hlt
      have hcast1 : Fin.castLE (Nat.add_le_add_left hkn M) x =
          (Fin.castLE (Nat.add_le_add_left hle M) x).castSucc := Fin.ext rfl
      have hcast2 : Fin.castLE (Nat.add_le_add_left hkn M) y =
          (Fin.castLE (Nat.add_le_add_left hle M) y).castSucc := Fin.ext rfl
      rw [hcast1, hcast2, wireMetricTower_succ_cast, ih hle]

private structure TowerSite where
  val : ℕ
deriving DecidableEq

private instance : Countable TowerSite :=
  Function.Injective.countable (f := TowerSite.val) fun a b h => by
    cases a; cases b; cases h; rfl

private lemma scalePrice_induced_metricEq3 {X : Type*} [PseudoMetricSpace X]
    {P : PlacedTensor X → ℝ} {lam : ℝ} (hP : ScalePrice X P lam) :
    MetricSatisfiesEq3 X := fun n fn =>
  letI := PseudoMetricSpace.induced fn inferInstance
  @scalePrice_implies_satisfiesEq3 (Fin n) _ _ _ _ _ (scalePrice_induced hP fn)

private lemma wireAdmissible_embeds_tower_aux (hS1S2 : S1S2Hypotheses)
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (d : AdmissibleWireMetric V)
    [PseudoMetricSpace TowerSite]
    (hdInf_eq : ∀ (n a b : ℕ) (ha : a < Fintype.card V + n) (hb : b < Fintype.card V + n),
      dist (⟨a⟩ : TowerSite) ⟨b⟩ =
        (wireMetricTower hS1S2 (Fintype.card_pos (α := V))
          (admissibleWireMetric_pullback (Fintype.equivFin V).symm d) n).distMat
          ⟨a, ha⟩ ⟨b, hb⟩)
    (hmid_L : ∀ a b : TowerSite, dist a ⟨Fintype.card V + Nat.pair a.val b.val⟩ = dist a b / 2)
    (hmid_R : ∀ a b : TowerSite, dist ⟨Fintype.card V + Nat.pair a.val b.val⟩ b = dist a b / 2) :
    ∃ T : TestSpace, ∃ emb : V → T.Carrier,
      ∀ u v : V,
        @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist (emb u) (emb v) = d.distMat u v := by
  classical
  let M := Fintype.card V
  have hM : 0 < M := Fintype.card_pos
  let eV : V ≃ Fin M := Fintype.equivFin V
  let d₀ : AdmissibleWireMetric (Fin M) := admissibleWireMetric_pullback eV.symm d
  let tower : (n : ℕ) → AdmissibleWireMetric (Fin (M + n)) :=
    wireMetricTower hS1S2 hM d₀
  let instT : (n : ℕ) → PseudoMetricSpace (Fin (M + n)) := fun n =>
    mkPseudoMetricSpace (tower n).distMat (tower n).diag_zero (tower n).symm (tower n).tri
  let Pstep : (n : ℕ) → PlacedTensor (Fin (M + n)) → ℝ := fun n =>
    (scale1_of_wireAdmissible hS1S2 (tower n)).choose
  have hPstep : ∀ n, @ScalePrice (Fin (M + n)) (instT n) (Pstep n) 1 :=
    fun n => (scale1_of_wireAdmissible hS1S2 (tower n)).choose_spec
  let trunc : (n : ℕ) → TowerSite → Fin (M + n) := fun n x =>
    if hx : x.val < M + n then ⟨x.val, hx⟩ else ⟨0, by omega⟩
  let Q : ℕ → PlacedTensor TowerSite → ℝ := fun n T => Pstep n (mapTensorLoc (trunc n) T)
  let boundS : PlacedTensor TowerSite → ℝ := fun T =>
    ∑ i : Fin T.numLegs, (Nat.clog 2 (T.dim i) : ℝ) * dist (⟨0⟩ : TowerSite) (T.loc i)
  have hQ_bd : ∀ n T, 0 ≤ Q n T ∧ Q n T ≤ boundS T := fun n T => by
    refine ⟨@ScalePrice.nonneg _ (instT n) _ _ (hPstep n) _, ?_⟩
    let w : Fin T.numLegs → ℕ := fun i => Nat.clog 2 (T.dim i)
    have hbd := @scalePrice_bound_from_base (Fin (M + n)) (instT n) (Pstep n) 1 (hPstep n)
      ⟨0, by omega⟩ (mapTensorLoc (trunc n) T) w
      (fun i => Nat.le_pow_clog Nat.one_lt_two (T.dim i))
    refine hbd.trans (Finset.sum_le_sum fun i _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    change (tower n).distMat ⟨0, by omega⟩ (trunc n (T.loc i)) ≤ dist (⟨0⟩ : TowerSite) (T.loc i)
    by_cases hx : (T.loc i).val < M + n
    · simp only [trunc, dif_pos hx]
      exact (hdInf_eq n 0 (T.loc i).val (by omega) hx).ge
    · simp only [trunc, dif_neg hx, (tower n).diag_zero]
      exact dist_nonneg
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := @diag_subseq_countable (PlacedTensor TowerSite)
    countable_placedTensor Q (fun _ => 0) boundS hQ_bd
  let P₀ : PlacedTensor TowerSite → ℝ := fun T => (hφ_lim T).choose
  have hP₀_tend : ∀ T, Filter.Tendsto (fun n => Q (φ n) T) Filter.atTop (nhds (P₀ T)) :=
    fun T => (hφ_lim T).choose_spec
  have hP₀ : ScalePrice TowerSite P₀ 1 :=
    { lam_pos := one_pos
      nonneg := fun T => le_of_tendsto_of_tendsto tendsto_const_nhds (hP₀_tend T)
        (Filter.Eventually.of_forall fun n => (hQ_bd (φ n) T).1)
      scalarOne_zero := by
        have hconst : Filter.Tendsto (fun n => Q (φ n) (scalarOne TowerSite))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.congr (fun n => by
            dsimp only [Q]
            rw [mapTensorLoc_scalarOne]
            exact (@ScalePrice.scalarOne_zero _ (instT (φ n)) _ _ (hPstep (φ n))).symm)
        exact tendsto_nhds_unique (hP₀_tend (scalarOne TowerSite)) hconst
      tensorProd_add := fun T₁ T₂ => by
        have hEq : Filter.Tendsto (fun n => Q (φ n) (tensorProd T₁ T₂))
            Filter.atTop (nhds (P₀ T₁ + P₀ T₂)) :=
          ((hP₀_tend T₁).add (hP₀_tend T₂)).congr (fun n => by
            dsimp only [Q]
            rw [mapTensorLoc_tensorProd]
            exact (@ScalePrice.tensorProd_add _ (instT (φ n)) _ _ (hPstep (φ n)) _ _).symm)
        exact tendsto_nhds_unique (hP₀_tend (tensorProd T₁ T₂)) hEq
      localImage_le := fun T₁ T₂ himg =>
        le_of_tendsto_of_tendsto (hP₀_tend T₂) (hP₀_tend T₁)
          (Filter.Eventually.of_forall fun n =>
            @ScalePrice.localImage_le _ (instT (φ n)) _ _ (hPstep (φ n)) _ _
              (isLocalImage_mapLoc (trunc (φ n)) himg))
      sum_log := fun {m n} hm loc dim hdim entries hE hSum => by
        let Tj : Fin m → PlacedTensor TowerSite := fun j =>
          ⟨n, loc, dim, hdim, entries j, hE j⟩
        let S : PlacedTensor TowerSite :=
          ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩
        have hRHS_tend : Filter.Tendsto
            (fun k => (1 : ℝ) * Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ (Q (φ k) (Tj j) / 1)))
            Filter.atTop
            (nhds ((1 : ℝ) * Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ (P₀ (Tj j) / 1)))) := by
          have hpow : ∀ j : Fin m, Filter.Tendsto
              (fun k => (2 : ℝ) ^ (Q (φ k) (Tj j) / 1)) Filter.atTop
              (nhds ((2 : ℝ) ^ (P₀ (Tj j) / 1))) := fun j =>
            tendsto_const_nhds.rpow ((hP₀_tend (Tj j)).div_const 1) (Or.inl (by norm_num))
          have hsum_t := tendsto_finsetSum Finset.univ fun j _ => hpow j
          have hsum_pos : ∑ j : Fin m, (2 : ℝ) ^ (P₀ (Tj j) / 1) ≠ 0 :=
            (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
              ⟨⟨0, hm⟩, Finset.mem_univ _⟩).ne'
          exact (hsum_t.logb hsum_pos).const_mul 1
        have hEv : ∀ᶠ k in Filter.atTop,
            Q (φ k) S ≤ (1 : ℝ) * Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ (Q (φ k) (Tj j) / 1)) :=
          Filter.Eventually.of_forall fun k => by
            have hsl := @ScalePrice.sum_log _ (instT (φ k)) _ _ (hPstep (φ k))
              _ _ hm (trunc (φ k) ∘ loc) dim hdim entries hE hSum
            simpa only [Q, S, Tj, mapTensorLoc, one_mul, div_one] using hsl
        simpa only [one_mul, div_one] using le_of_tendsto_of_tendsto (hP₀_tend S) hRHS_tend hEv
      wire_dist := fun u v => by
        have hev : Filter.Tendsto (fun n => Q (φ n) (wireTensor u v 1))
            Filter.atTop (nhds (dist u v)) := by
          refine tendsto_const_nhds.congr' ?_
          refine Filter.eventually_atTop.mpr ⟨max u.val v.val, fun n hn => ?_⟩
          have hφ_ge : max u.val v.val ≤ φ n := le_trans hn (hφ_mono.id_le n)
          have hu : u.val < M + φ n := by omega
          have hv : v.val < M + φ n := by omega
          dsimp only [Q]
          rw [mapTensorLoc_wireTensor]
          have hwd := @ScalePrice.wire_dist _ (instT (φ n)) _ _ (hPstep (φ n))
            (trunc (φ n) u) (trunc (φ n) v)
          rw [hwd]
          change dist u v = (tower (φ n)).distMat (trunc (φ n) u) (trunc (φ n) v)
          simp only [trunc, dif_pos hu, dif_pos hv]
          exact hdInf_eq (φ n) u.val v.val hu hv
        exact tendsto_nhds_unique (hP₀_tend (wireTensor u v 1)) hev }
  have heq3S : MetricSatisfiesEq3 TowerSite := scalePrice_induced_metricEq3 hP₀
  let midS : TowerSite → TowerSite → TowerSite := fun a b => ⟨M + Nat.pair a.val b.val⟩
  let cat0X := completionMidpointEq3ToCat0 TowerSite hS1S2 heq3S midS hmid_L hmid_R
  let X := UniformSpace.Completion TowerSite
  let coeX : TowerSite → X := ((↑) : TowerSite → X)
  have hdense := Metric.denseRange_iff.mp (UniformSpace.Completion.denseRange_coe (α := TowerSite))
  let approx : ℕ → X → TowerSite := fun m x =>
    (hdense x (1 / ((m : ℝ) + 1)) (by positivity)).choose
  have happrox : ∀ (m : ℕ) (x : X), dist (coeX (approx m x)) x < 1 / ((m : ℝ) + 1) :=
    fun m x => by
      rw [dist_comm]
      exact (hdense x (1 / ((m : ℝ) + 1)) (by positivity)).choose_spec
  have happrox_tend : ∀ x : X,
      Filter.Tendsto (fun m => coeX (approx m x)) Filter.atTop (nhds x) := by
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
    have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    exact (happrox m x).trans (hm1.trans_lt hN)
  let P : PlacedTensor X → ℝ := fun T =>
    Filter.limUnder Filter.atTop (fun m => P₀ (mapTensorLoc (approx m) T))
  have hP_cauchy : ∀ T : PlacedTensor X,
      CauchySeq (fun m => P₀ (mapTensorLoc (approx m) T)) := by
    intro T
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let w : Fin T.numLegs → ℕ := fun i => Nat.clog 2 (T.dim i)
    let W : ℝ := (∑ i : Fin T.numLegs, (w i : ℝ)) + 1
    have hW : 0 < W := by
      have hsum : 0 ≤ ∑ i : Fin T.numLegs, (w i : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      dsimp [W]; linarith
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / (2 * W) by positivity)
    refine ⟨N, fun m hm k hk => ?_⟩
    have hstep : ∀ p q : ℕ, P₀ (mapTensorLoc (approx p) T) -
          P₀ (mapTensorLoc (approx q) T) ≤
        ∑ i : Fin T.numLegs, (w i : ℝ) * dist (approx q (T.loc i)) (approx p (T.loc i)) := by
      intro p q
      have htr := scalePrice_transport_le hP₀ (mapTensorLoc (approx q) T)
        ((approx p) ∘ T.loc) w (fun i => Nat.le_pow_clog Nat.one_lt_two (T.dim i))
      have heq : { mapTensorLoc (approx q) T with loc := (approx p) ∘ T.loc } =
          mapTensorLoc (approx p) T :=
        placedTensor_eq_of_parts rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      rw [heq] at htr
      change P₀ (mapTensorLoc (approx p) T) ≤ P₀ (mapTensorLoc (approx q) T) +
        ∑ i : Fin T.numLegs, (w i : ℝ) * dist (approx q (T.loc i)) (approx p (T.loc i)) at htr
      linarith
    have hdist_site : ∀ i : Fin T.numLegs,
        dist (approx m (T.loc i)) (approx k (T.loc i)) < 2 * (1 / ((N : ℝ) + 1)) := by
      intro i
      rw [← UniformSpace.Completion.dist_eq]
      have hm1 : dist (coeX (approx m (T.loc i))) (T.loc i) < 1 / ((N : ℝ) + 1) :=
        (happrox m (T.loc i)).trans_le (one_div_le_one_div_of_le
          (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1))
      have hk1 : dist (coeX (approx k (T.loc i))) (T.loc i) < 1 / ((N : ℝ) + 1) :=
        (happrox k (T.loc i)).trans_le (one_div_le_one_div_of_le
          (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1))
      calc dist (coeX (approx m (T.loc i))) (coeX (approx k (T.loc i)))
        _ ≤ dist (coeX (approx m (T.loc i))) (T.loc i) +
            dist (T.loc i) (coeX (approx k (T.loc i))) := dist_triangle _ _ _
        _ = dist (coeX (approx m (T.loc i))) (T.loc i) +
            dist (coeX (approx k (T.loc i))) (T.loc i) := by rw [dist_comm (T.loc i)]
        _ < 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := add_lt_add hm1 hk1
        _ = 2 * (1 / ((N : ℝ) + 1)) := by ring
    have hbd1 : P₀ (mapTensorLoc (approx m) T) - P₀ (mapTensorLoc (approx k) T) ≤
        (∑ i : Fin T.numLegs, (w i : ℝ)) * (2 * (1 / ((N : ℝ) + 1))) := by
      refine (hstep m k).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (by rw [dist_comm]; exact (hdist_site i).le) (Nat.cast_nonneg _)
    have hbd2 : P₀ (mapTensorLoc (approx k) T) - P₀ (mapTensorLoc (approx m) T) ≤
        (∑ i : Fin T.numLegs, (w i : ℝ)) * (2 * (1 / ((N : ℝ) + 1))) := by
      refine (hstep k m).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hdist_site i).le (Nat.cast_nonneg _)
    rw [Real.dist_eq, abs_lt]
    have hlt_eps : (∑ i : Fin T.numLegs, (w i : ℝ)) * (2 * (1 / ((N : ℝ) + 1))) < ε := by
      have hW' : ∑ i : Fin T.numLegs, (w i : ℝ) ≤ W := by dsimp [W]; linarith
      have h1 : (∑ i : Fin T.numLegs, (w i : ℝ)) * (2 * (1 / ((N : ℝ) + 1))) ≤
          W * (2 * (1 / ((N : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hW' (by positivity)
      have h2 : W * (2 * (1 / ((N : ℝ) + 1))) < W * (2 * (ε / (2 * W))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hN zero_lt_two) hW
      have h3 : W * (2 * (ε / (2 * W))) = ε := by field_simp [hW.ne']
      linarith
    constructor <;> linarith
  have hP_tend : ∀ T : PlacedTensor X,
      Filter.Tendsto (fun m => P₀ (mapTensorLoc (approx m) T)) Filter.atTop (nhds (P T)) :=
    fun T => (hP_cauchy T).tendsto_limUnder
  let TX : TestSpace :=
    { Carrier := X
      cat0 := cat0X
      complete := UniformSpace.Completion.completeSpace TowerSite
      price := P
      price_nonneg := fun T => le_of_tendsto_of_tendsto tendsto_const_nhds (hP_tend T)
        (Filter.Eventually.of_forall fun m => hP₀.nonneg _)
      price_scalarOne := by
        have hconst : Filter.Tendsto (fun m => P₀ (mapTensorLoc (approx m) (scalarOne X)))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.congr (fun m => by
            rw [mapTensorLoc_scalarOne, hP₀.scalarOne_zero])
        exact tendsto_nhds_unique (hP_tend (scalarOne X)) hconst
      price_tensorProd := fun T₁ T₂ => by
        have hEq : Filter.Tendsto (fun m => P₀ (mapTensorLoc (approx m) (tensorProd T₁ T₂)))
            Filter.atTop (nhds (P T₁ + P T₂)) :=
          ((hP_tend T₁).add (hP_tend T₂)).congr (fun m => by
            rw [mapTensorLoc_tensorProd, hP₀.tensorProd_add])
        exact tendsto_nhds_unique (hP_tend (tensorProd T₁ T₂)) hEq
      price_localImage := fun T₁ T₂ himg =>
        le_of_tendsto_of_tendsto (hP_tend T₂) (hP_tend T₁)
          (Filter.Eventually.of_forall fun m =>
            hP₀.localImage_le _ _ (isLocalImage_mapLoc (approx m) himg))
      price_sum := fun {m n} hm loc dim hdim entries hE hSum => by
        let Tj : Fin m → PlacedTensor X := fun j => ⟨n, loc, dim, hdim, entries j, hE j⟩
        let S : PlacedTensor X := ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩
        have hRHS_tend : Filter.Tendsto
            (fun k => Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ P₀ (mapTensorLoc (approx k) (Tj j))))
            Filter.atTop
            (nhds (Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ P (Tj j)))) := by
          have hpow : ∀ j : Fin m, Filter.Tendsto
              (fun k => (2 : ℝ) ^ P₀ (mapTensorLoc (approx k) (Tj j))) Filter.atTop
              (nhds ((2 : ℝ) ^ P (Tj j))) := fun j =>
            tendsto_const_nhds.rpow (hP_tend (Tj j)) (Or.inl (by norm_num))
          have hsum_t := tendsto_finsetSum Finset.univ fun j _ => hpow j
          have hsum_pos : ∑ j : Fin m, (2 : ℝ) ^ P (Tj j) ≠ 0 :=
            (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
              ⟨⟨0, hm⟩, Finset.mem_univ _⟩).ne'
          exact hsum_t.logb hsum_pos
        have hEv : ∀ᶠ k in Filter.atTop,
            P₀ (mapTensorLoc (approx k) S) ≤
              Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ P₀ (mapTensorLoc (approx k) (Tj j))) :=
          Filter.Eventually.of_forall fun k => by
            simpa [S, Tj, mapTensorLoc] using
              hP₀.sum_log hm (approx k ∘ loc) dim hdim entries hE hSum
        exact le_of_tendsto_of_tendsto (hP_tend S) hRHS_tend hEv
      wire_dist := fun u v => by
        have hLim : Filter.Tendsto (fun m => P₀ (mapTensorLoc (approx m) (wireTensor u v 1)))
            Filter.atTop (nhds (@dist X cat0X.toPseudoMetricSpace.toDist u v)) := by
          have hd := (happrox_tend u).dist (happrox_tend v)
          refine hd.congr (fun m => ?_)
          rw [mapTensorLoc_wireTensor, hP₀.wire_dist]
          exact UniformSpace.Completion.dist_eq (approx m u) (approx m v)
        exact tendsto_nhds_unique (hP_tend (wireTensor u v 1)) hLim }
  refine ⟨TX, fun v => coeX ⟨(eV v).val⟩, fun u v => ?_⟩
  change dist (coeX ⟨(eV u).val⟩) (coeX ⟨(eV v).val⟩) = d.distMat u v
  rw [UniformSpace.Completion.dist_eq]
  rw [hdInf_eq 0 (eV u).val (eV v).val (eV u).isLt (eV v).isLt]
  dsimp only [tower, wireMetricTower, admissibleWireMetric_pullback, d₀, eV]
  simp

/-- Every finite admissible `F_2` wire metric embeds isometrically into a `Superlinear.TestSpace`
(`geometry.md §5.1`). -/
theorem wireAdmissible_embeds_in_testSpace (hS1S2 : S1S2Hypotheses)
    (V : Type) [Fintype V] [DecidableEq V] (d : AdmissibleWireMetric V) :
    ∃ T : TestSpace, ∃ emb : V → T.Carrier,
      ∀ u v : V,
        @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist (emb u) (emb v) = d.distMat u v := by
  classical
  by_cases hV : Nonempty V
  · let M := Fintype.card V
    have hM : 0 < M := Fintype.card_pos
    let eV : V ≃ Fin M := Fintype.equivFin V
    let d₀ : AdmissibleWireMetric (Fin M) := admissibleWireMetric_pullback eV.symm d
    let tower : (n : ℕ) → AdmissibleWireMetric (Fin (M + n)) :=
      wireMetricTower hS1S2 hM d₀
    let dInf : TowerSite → TowerSite → ℝ := fun a b =>
      (tower (max a.val b.val)).distMat ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
    have hdInf_eq : ∀ (n a b : ℕ) (ha : a < M + n) (hb : b < M + n),
        dInf ⟨a⟩ ⟨b⟩ = (tower n).distMat ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro n a b ha hb
      have h1 := wireMetricTower_le hS1S2 hM d₀ (le_max_left (max a b) n)
        ⟨a, by omega⟩ ⟨b, by omega⟩
      have h2 := wireMetricTower_le hS1S2 hM d₀ (le_max_right (max a b) n) ⟨a, ha⟩ ⟨b, hb⟩
      have hca : Fin.castLE (Nat.add_le_add_left (le_max_left (max a b) n) M)
            (⟨a, by omega⟩ : Fin (M + max a b)) =
          Fin.castLE (Nat.add_le_add_left (le_max_right (max a b) n) M) ⟨a, ha⟩ := Fin.ext rfl
      have hcb : Fin.castLE (Nat.add_le_add_left (le_max_left (max a b) n) M)
            (⟨b, by omega⟩ : Fin (M + max a b)) =
          Fin.castLE (Nat.add_le_add_left (le_max_right (max a b) n) M) ⟨b, hb⟩ := Fin.ext rfl
      dsimp only [dInf]
      rw [← h1, ← h2, hca, hcb]
    have hdInf_zero : ∀ a, dInf a a = 0 := fun a => (tower _).diag_zero _
    have hdInf_symm : ∀ a b, dInf a b = dInf b a := fun a b => by
      rw [hdInf_eq (max a.val b.val) a.val b.val (by omega) (by omega),
        hdInf_eq (max a.val b.val) b.val a.val (by omega) (by omega)]
      exact (tower (max a.val b.val)).symm _ _
    have hdInf_tri : ∀ a b c, dInf a c ≤ dInf a b + dInf b c := fun a b c => by
      let K := max a.val (max b.val c.val)
      rw [hdInf_eq K a.val c.val (by omega) (by omega),
        hdInf_eq K a.val b.val (by omega) (by omega),
        hdInf_eq K b.val c.val (by omega) (by omega)]
      exact (tower K).tri _ _ _
    let instS : PseudoMetricSpace TowerSite :=
      mkPseudoMetricSpace dInf hdInf_zero hdInf_symm hdInf_tri
    have hmid_L : ∀ a b : TowerSite,
        @dist TowerSite instS.toDist a ⟨M + Nat.pair a.val b.val⟩ =
          @dist TowerSite instS.toDist a b / 2 := fun a b => by
      let n := Nat.pair a.val b.val
      have hle_a : a.val ≤ n := by simpa [n] using Nat.unpair_left_le n
      have hle_b : b.val ≤ n := by simpa [n] using Nat.unpair_right_le n
      have ha : a.val < M + n := lt_of_le_of_lt hle_a (by omega)
      have hb : b.val < M + n := lt_of_le_of_lt hle_b (by omega)
      have ha' : a.val < M + (n + 1) := by omega
      have hm' : M + n < M + (n + 1) := by omega
      change dInf ⟨a.val⟩ ⟨M + n⟩ = dInf ⟨a.val⟩ ⟨b.val⟩ / 2
      rw [hdInf_eq (n + 1) a.val (M + n) ha' hm', hdInf_eq n a.val b.val ha hb]
      dsimp only [tower, wireMetricTower, admissibleWireMetric_pullback]
      have hspec := (hS1S2.midpoint_extension_wireAdmissible
        (wireMetricTower hS1S2 hM d₀ n) (towerU M n hM) (towerV M n hM)).choose_spec
      have hu_eq : towerU M n hM = ⟨a.val, ha⟩ := by
        have hp1 : (Nat.unpair n).1 = a.val := by simp [n]
        simp only [towerU, hp1, dif_pos ha]
      have hv_eq : towerV M n hM = ⟨b.val, hb⟩ := by
        have hp2 : (Nat.unpair n).2 = b.val := by simp [n]
        simp only [towerV, hp2, dif_pos hb]
      have hopt_a : (optFinEquiv (M + n)).symm ⟨a.val, ha'⟩ = some ⟨a.val, ha⟩ := by
        change (optFinEquiv (M + n)).symm (⟨a.val, ha⟩ : Fin (M + n)).castSucc = some ⟨a.val, ha⟩
        exact optFinEquiv_symm_castSucc (M + n) ⟨a.val, ha⟩
      have hopt_m : (optFinEquiv (M + n)).symm ⟨M + n, hm'⟩ = none := by
        change (optFinEquiv (M + n)).symm (Fin.last (M + n)) = none
        exact optFinEquiv_symm_last (M + n)
      rw [hopt_a, hopt_m, ← hu_eq, ← hv_eq]
      exact hspec.2.1
    have hmid_R : ∀ a b : TowerSite,
        @dist TowerSite instS.toDist ⟨M + Nat.pair a.val b.val⟩ b =
          @dist TowerSite instS.toDist a b / 2 := fun a b => by
      let n := Nat.pair a.val b.val
      have hle_a : a.val ≤ n := by simpa [n] using Nat.unpair_left_le n
      have hle_b : b.val ≤ n := by simpa [n] using Nat.unpair_right_le n
      have ha : a.val < M + n := lt_of_le_of_lt hle_a (by omega)
      have hb : b.val < M + n := lt_of_le_of_lt hle_b (by omega)
      have hb' : b.val < M + (n + 1) := by omega
      have hm' : M + n < M + (n + 1) := by omega
      change dInf ⟨M + n⟩ ⟨b.val⟩ = dInf ⟨a.val⟩ ⟨b.val⟩ / 2
      rw [hdInf_eq (n + 1) (M + n) b.val hm' hb', hdInf_eq n a.val b.val ha hb]
      dsimp only [tower, wireMetricTower, admissibleWireMetric_pullback]
      have hspec := (hS1S2.midpoint_extension_wireAdmissible
        (wireMetricTower hS1S2 hM d₀ n) (towerU M n hM) (towerV M n hM)).choose_spec
      have hu_eq : towerU M n hM = ⟨a.val, ha⟩ := by
        have hp1 : (Nat.unpair n).1 = a.val := by simp [n]
        simp only [towerU, hp1, dif_pos ha]
      have hv_eq : towerV M n hM = ⟨b.val, hb⟩ := by
        have hp2 : (Nat.unpair n).2 = b.val := by simp [n]
        simp only [towerV, hp2, dif_pos hb]
      have hopt_b : (optFinEquiv (M + n)).symm ⟨b.val, hb'⟩ = some ⟨b.val, hb⟩ := by
        change (optFinEquiv (M + n)).symm (⟨b.val, hb⟩ : Fin (M + n)).castSucc = some ⟨b.val, hb⟩
        exact optFinEquiv_symm_castSucc (M + n) ⟨b.val, hb⟩
      have hopt_m : (optFinEquiv (M + n)).symm ⟨M + n, hm'⟩ = none := by
        change (optFinEquiv (M + n)).symm (Fin.last (M + n)) = none
        exact optFinEquiv_symm_last (M + n)
      rw [hopt_m, hopt_b, ← hu_eq, ← hv_eq]
      exact hspec.2.2
    exact @wireAdmissible_embeds_tower_aux hS1S2 V _ _ hV d instS
      (fun n a b ha hb => hdInf_eq n a b ha hb) hmid_L hmid_R
  · refine ⟨punitTestSpace, fun v => False.elim (hV ⟨v⟩), fun u => False.elim (hV ⟨u⟩)⟩

/-! ### Section 3B (`geometry.md §5.2`): One-Site Extension `B(T)` and Hahn-Banach Majorant -/

@[instance_reducible] noncomputable def scaledPM (V : Type*) [PseudoMetricSpace V]
    (c : ℝ) (hc : 0 < c) : PseudoMetricSpace V :=
  mkPseudoMetricSpace (fun u v : V => c * dist u v)
    (fun v => by simp) (fun u v => by simp [dist_comm])
    (fun u v w => by
      simpa [mul_add] using mul_le_mul_of_nonneg_left (dist_triangle u v w) hc.le)

lemma scalePrice_smul {V : Type*} [PseudoMetricSpace V] {P : PlacedTensor V → ℝ} {lam : ℝ}
    (hP : ScalePrice V P lam) {c : ℝ} (hc : 0 < c) :
    @ScalePrice V (scaledPM V c hc) (fun T => c * P T) (c * lam) :=
  @ScalePrice.mk V (scaledPM V c hc) (fun T => c * P T) (c * lam)
    (mul_pos hc hP.lam_pos)
    (fun T => mul_nonneg hc.le (hP.nonneg T))
    (by rw [hP.scalarOne_zero, mul_zero])
    (fun T₁ T₂ => by rw [hP.tensorProd_add, mul_add])
    (fun _ _ h => mul_le_mul_of_nonneg_left (hP.localImage_le _ _ h) hc.le)
    (fun hm loc dim hdim entries hE hSum => by
      have hlog := hP.sum_log hm loc dim hdim entries hE hSum
      have hmul := mul_le_mul_of_nonneg_left hlog hc.le
      refine hmul.trans_eq ?_
      rw [← mul_assoc]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [mul_div_mul_left _ _ hc.ne'])
    (fun u v => congrArg (c * ·) (hP.wire_dist u v))

def tensorPow {Y : Type*} : List (PlacedTensor Y) → PlacedTensor Y
  | [] => scalarOne Y
  | T :: L => tensorProd T (tensorPow L)

private lemma mapTensorLoc_tensorPow {Y Z : Type*} (f : Y → Z) (L : List (PlacedTensor Y)) :
    mapTensorLoc f (tensorPow L) = tensorPow (L.map (mapTensorLoc f)) := by
  induction L with
  | nil => exact mapTensorLoc_scalarOne f
  | cons T L ih =>
    simp only [tensorPow, List.map_cons, mapTensorLoc_tensorProd, ih]

private lemma scalePrice_tensorPow {Y : Type*} [PseudoMetricSpace Y] {P : PlacedTensor Y → ℝ}
    {lam : ℝ} (hP : ScalePrice Y P lam) (L : List (PlacedTensor Y)) :
    P (tensorPow L) = (L.map P).sum := by
  induction L with
  | nil => simp [tensorPow, hP.scalarOne_zero]
  | cons T L ih => simp [tensorPow, hP.tensorProd_add, ih]

private lemma isLocalImage_relabel {Y : Type*} {T₁ T₂ : PlacedTensor Y}
    (e : Fin T₁.numLegs ≃ Fin T₂.numLegs)
    (hloc : ∀ j : Fin T₂.numLegs, T₁.loc (e.symm j) = T₂.loc j)
    (hdim : ∀ j : Fin T₂.numLegs, T₁.dim (e.symm j) = T₂.dim j)
    (hent : ∀ b : (j : Fin T₂.numLegs) → Fin (T₂.dim j),
      T₁.entry (fun i => Fin.cast (by rw [← hdim (e i), e.symm_apply_apply]) (b (e i))) =
        T₂.entry b) :
    IsLocalImage T₁ T₂ := by
  classical
  refine ⟨Finset.univ.image T₂.loc, fun i => ?_, fun j => ?_, ?_⟩
  · have hmem : T₂.loc (e i) ∈ Finset.univ.image T₂.loc :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simpa [← hloc (e i), e.symm_apply_apply] using hmem
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  · let M : (y : Y) →
        (((j : {j : Fin T₂.numLegs // T₂.loc j = y}) → Fin (T₂.dim j.1)) →
          ((i : {i : Fin T₁.numLegs // T₁.loc i = y}) → Fin (T₁.dim i.1)) → ZMod 2) :=
      fun _ b a =>
        if ∀ j : {j : Fin T₂.numLegs // T₂.loc j = _},
            (b j).val = (a ⟨e.symm j.1, by rw [hloc j.1, j.2]⟩).val
        then 1 else 0
    refine ⟨M, fun b => ?_⟩
    let targetA : (i : Fin T₁.numLegs) → Fin (T₁.dim i) :=
      fun i => Fin.cast (by rw [← hdim (e i), e.symm_apply_apply]) (b (e i))
    have hprod : ∀ a : (i : Fin T₁.numLegs) → Fin (T₁.dim i),
        (∏ y ∈ Finset.univ.image T₂.loc, M y (fun j => b j.1) (fun i => a i.1)) =
        if a = targetA then 1 else 0 := by
      intro a
      by_cases ha : a = targetA
      · subst ha
        rw [if_pos rfl]
        exact Finset.prod_eq_one fun y _ => if_pos fun j => by
          dsimp [targetA]
          rw [e.apply_symm_apply]
      · rw [if_neg ha]
        have hne : ∃ i, a i ≠ targetA i := by
          by_contra h
          push Not at h
          exact ha (funext h)
        rcases hne with ⟨i₀, hi₀⟩
        let j₀ := e i₀
        have hj₀ : (b j₀).val ≠ (a i₀).val := by
          intro heq
          apply hi₀
          ext
          simpa [targetA, j₀] using heq.symm
        refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ j₀)) (if_neg ?_)
        intro h
        have hh := h ⟨j₀, rfl⟩
        dsimp only [j₀] at hh
        rw [e.symm_apply_apply] at hh
        exact hj₀ hh
    simp_rw [hprod, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (hent b).symm

private def finAddComm (a b : ℕ) : Fin (a + b) ≃ Fin (b + a) where
  toFun i := if h : i.val < a then Fin.natAdd b ⟨i.val, h⟩ else ⟨i.val - a, by omega⟩
  invFun j := if h : j.val < b then Fin.natAdd a ⟨j.val, h⟩ else ⟨j.val - b, by omega⟩
  left_inv i := by
    by_cases h : i.val < a
    · simp only [dif_pos h, Fin.val_natAdd]
      have hnot : ¬ b + i.val < b := by omega
      rw [dif_neg hnot]
      apply Fin.ext
      change b + i.val - b = i.val
      omega
    · simp only [dif_neg h]
      have hlt : i.val - a < b := by omega
      rw [dif_pos hlt]
      apply Fin.ext
      change a + (i.val - a) = i.val
      omega
  right_inv j := by
    by_cases h : j.val < b
    · simp only [dif_pos h, Fin.val_natAdd]
      have hnot : ¬ a + j.val < a := by omega
      rw [dif_neg hnot]
      apply Fin.ext
      change a + j.val - a = j.val
      omega
    · simp only [dif_neg h]
      have hlt : j.val - b < a := by omega
      rw [dif_pos hlt]
      apply Fin.ext
      change b + (j.val - b) = j.val
      omega

private lemma isLocalImage_tensorProd_comm {Y : Type*} (T₁ T₂ : PlacedTensor Y) :
    IsLocalImage (tensorProd T₁ T₂) (tensorProd T₂ T₁) := by
  let e : Fin (tensorProd T₁ T₂).numLegs ≃ Fin (tensorProd T₂ T₁).numLegs :=
    finAddComm T₁.numLegs T₂.numLegs
  have he_symm_L : ∀ j : Fin T₂.numLegs,
      e.symm (Fin.castAdd T₁.numLegs j) = Fin.natAdd T₁.numLegs j := fun j => by
    apply Fin.ext
    dsimp only [e, finAddComm]
    change Fin.val (if h : (Fin.castAdd T₁.numLegs j).val < T₂.numLegs then
      Fin.natAdd T₁.numLegs ⟨(Fin.castAdd T₁.numLegs j).val, h⟩
      else ⟨(Fin.castAdd T₁.numLegs j).val - T₂.numLegs, by omega⟩) = _
    rw [dif_pos (by simp : (Fin.castAdd T₁.numLegs j).val < T₂.numLegs)]; rfl
  have he_symm_R : ∀ j : Fin T₁.numLegs,
      e.symm (Fin.natAdd T₂.numLegs j) = Fin.castAdd T₂.numLegs j := fun j => by
    apply Fin.ext
    dsimp only [e, finAddComm]
    change Fin.val (if h : (Fin.natAdd T₂.numLegs j).val < T₂.numLegs then
      Fin.natAdd T₁.numLegs ⟨(Fin.natAdd T₂.numLegs j).val, h⟩
      else ⟨(Fin.natAdd T₂.numLegs j).val - T₂.numLegs, by omega⟩) = _
    rw [dif_neg (by simp : ¬ (Fin.natAdd T₂.numLegs j).val < T₂.numLegs)]; simp
  have he_L : ∀ i : Fin T₁.numLegs,
      e (Fin.castAdd T₂.numLegs i) = Fin.natAdd T₂.numLegs i := fun i => by
    apply Fin.ext
    dsimp only [e, finAddComm]
    change Fin.val (if h : (Fin.castAdd T₂.numLegs i).val < T₁.numLegs then
      Fin.natAdd T₂.numLegs ⟨(Fin.castAdd T₂.numLegs i).val, h⟩
      else ⟨(Fin.castAdd T₂.numLegs i).val - T₁.numLegs, by omega⟩) = _
    rw [dif_pos (by simp : (Fin.castAdd T₂.numLegs i).val < T₁.numLegs)]; rfl
  have he_R : ∀ i : Fin T₂.numLegs,
      e (Fin.natAdd T₁.numLegs i) = Fin.castAdd T₁.numLegs i := fun i => by
    apply Fin.ext
    dsimp only [e, finAddComm]
    change Fin.val (if h : (Fin.natAdd T₁.numLegs i).val < T₁.numLegs then
      Fin.natAdd T₂.numLegs ⟨(Fin.natAdd T₁.numLegs i).val, h⟩
      else ⟨(Fin.natAdd T₁.numLegs i).val - T₁.numLegs, by omega⟩) = _
    rw [dif_neg (by simp : ¬ (Fin.natAdd T₁.numLegs i).val < T₁.numLegs)]; simp
  refine isLocalImage_relabel e (fun j => ?_) (fun j => ?_) (fun b => ?_)
  · refine Fin.addCases (fun j₂ => ?_) (fun j₁ => ?_) j
    · rw [he_symm_L]; simp [tensorProd, Fin.append_left, Fin.append_right]
    · rw [he_symm_R]; simp [tensorProd, Fin.append_left, Fin.append_right]
  · refine Fin.addCases (fun j₂ => ?_) (fun j₁ => ?_) j
    · rw [he_symm_L]; simp [tensorProd, Fin.append_left, Fin.append_right]
    · rw [he_symm_R]; simp [tensorProd, Fin.append_left, Fin.append_right]
  · change (T₁.entry fun i => _) * (T₂.entry fun j => _) =
      (T₂.entry fun i => _) * (T₁.entry fun j => _)
    rw [mul_comm]
    congr 1
    · congr 1; funext i; ext
      change (b (e (Fin.natAdd T₁.numLegs i))).val = (b (Fin.castAdd T₁.numLegs i)).val
      rw [he_R]
    · congr 1; funext j; ext
      change (b (e (Fin.castAdd T₂.numLegs j))).val = (b (Fin.natAdd T₂.numLegs j)).val
      rw [he_L]

private lemma append_assoc_eq {Y : Type*} {a b c : ℕ} (f : Fin a → Y) (g : Fin b → Y)
    (h : Fin c → Y) (k : ℕ) (hk : k < a + (b + c)) :
    Fin.append (Fin.append f g) h ⟨k, by omega⟩ =
      Fin.append f (Fin.append g h) ⟨k, hk⟩ := by
  by_cases h1 : k < a
  · rw [show (⟨k, by omega⟩ : Fin ((a + b) + c)) = Fin.castAdd c (Fin.castAdd b ⟨k, h1⟩)
        from Fin.ext rfl,
      show (⟨k, hk⟩ : Fin (a + (b + c))) = Fin.castAdd (b + c) ⟨k, h1⟩ from Fin.ext rfl,
      Fin.append_left, Fin.append_left, Fin.append_left]
  · by_cases h2 : k < a + b
    · rw [show (⟨k, by omega⟩ : Fin ((a + b) + c)) =
            Fin.castAdd c (Fin.natAdd a ⟨k - a, by omega⟩) from by ext; simp; omega,
        show (⟨k, hk⟩ : Fin (a + (b + c))) =
            Fin.natAdd a (Fin.castAdd c ⟨k - a, by omega⟩) from by ext; simp; omega,
        Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_left]
    · rw [show (⟨k, by omega⟩ : Fin ((a + b) + c)) =
            Fin.natAdd (a + b) ⟨k - (a + b), by omega⟩ from by ext; simp; omega,
        show (⟨k, hk⟩ : Fin (a + (b + c))) =
            Fin.natAdd a (Fin.natAdd b ⟨k - (a + b), by omega⟩) from by ext; simp; omega,
        Fin.append_right, Fin.append_right, Fin.append_right]

private lemma isLocalImage_tensorProd_assoc₁ {Y : Type*} (T₁ T₂ T₃ : PlacedTensor Y) :
    IsLocalImage (tensorProd (tensorProd T₁ T₂) T₃) (tensorProd T₁ (tensorProd T₂ T₃)) := by
  let e : Fin (tensorProd (tensorProd T₁ T₂) T₃).numLegs ≃
      Fin (tensorProd T₁ (tensorProd T₂ T₃)).numLegs :=
    finCongr (Nat.add_assoc T₁.numLegs T₂.numLegs T₃.numLegs)
  refine isLocalImage_relabel e (fun j => ?_) (fun j => ?_) (fun b => ?_)
  · exact append_assoc_eq T₁.loc T₂.loc T₃.loc j.val j.isLt
  · exact append_assoc_eq T₁.dim T₂.dim T₃.dim j.val j.isLt
  · simp only [tensorProd]
    rw [mul_assoc]
    refine congrArg₂ (· * ·)
      (congrArg T₁.entry (funext fun i => Fin.ext
        (congrArg (fun k => (b k).val) (Fin.ext rfl))))
      (congrArg₂ (· * ·)
        (congrArg T₂.entry (funext fun i => Fin.ext
          (congrArg (fun k => (b k).val) (Fin.ext rfl))))
        (congrArg T₃.entry (funext fun i => Fin.ext
          (congrArg (fun k => (b k).val) (Fin.ext (Nat.add_assoc _ _ _))))))

private lemma isLocalImage_tensorProd_assoc₂ {Y : Type*} (T₁ T₂ T₃ : PlacedTensor Y) :
    IsLocalImage (tensorProd T₁ (tensorProd T₂ T₃)) (tensorProd (tensorProd T₁ T₂) T₃) := by
  let e : Fin (tensorProd T₁ (tensorProd T₂ T₃)).numLegs ≃
      Fin (tensorProd (tensorProd T₁ T₂) T₃).numLegs :=
    finCongr (Nat.add_assoc T₁.numLegs T₂.numLegs T₃.numLegs).symm
  refine isLocalImage_relabel e (fun j => ?_) (fun j => ?_) (fun b => ?_)
  · exact (append_assoc_eq T₁.loc T₂.loc T₃.loc j.val
      (Nat.lt_of_lt_of_eq j.isLt (Nat.add_assoc _ _ _))).symm
  · exact (append_assoc_eq T₁.dim T₂.dim T₃.dim j.val
      (Nat.lt_of_lt_of_eq j.isLt (Nat.add_assoc _ _ _))).symm
  · simp only [tensorProd]
    rw [← mul_assoc]
    refine congrArg₂ (· * ·)
      (congrArg₂ (· * ·)
        (congrArg T₁.entry (funext fun i => Fin.ext
          (congrArg (fun k => (b k).val) (Fin.ext rfl))))
        (congrArg T₂.entry (funext fun i => Fin.ext
          (congrArg (fun k => (b k).val) (Fin.ext rfl)))))
      (congrArg T₃.entry (funext fun i => Fin.ext
        (congrArg (fun k => (b k).val) (Fin.ext (Nat.add_assoc _ _ _).symm))))

private lemma isLocalImage_scalarOne_tensorProd {Y : Type*} (T : PlacedTensor Y) :
    IsLocalImage (tensorProd (scalarOne Y) T) T ∧
    IsLocalImage T (tensorProd (scalarOne Y) T) := by
  let e : Fin (tensorProd (scalarOne Y) T).numLegs ≃ Fin T.numLegs :=
    finCongr (Nat.zero_add T.numLegs)
  have h1 : IsLocalImage (tensorProd (scalarOne Y) T) T := by
    refine isLocalImage_relabel e (fun j => ?_) (fun j => ?_) (fun b => ?_)
    · have hj : e.symm j = Fin.natAdd 0 j :=
        Fin.ext (by dsimp [e]; exact (Nat.zero_add j.val).symm)
      rw [hj]; change Fin.append (scalarOne Y).loc T.loc (Fin.natAdd 0 j) = T.loc j
      exact Fin.append_right (scalarOne Y).loc T.loc j
    · have hj : e.symm j = Fin.natAdd 0 j :=
        Fin.ext (by dsimp [e]; exact (Nat.zero_add j.val).symm)
      rw [hj]; change Fin.append (scalarOne Y).dim T.dim (Fin.natAdd 0 j) = T.dim j
      exact Fin.append_right (scalarOne Y).dim T.dim j
    · change (scalarOne Y).entry _ * T.entry _ = T.entry b
      rw [show (scalarOne Y).entry _ = 1 from rfl, one_mul]
      congr 1; funext j; ext; simp only [Fin.val_cast]
      exact congrArg (fun k => (b k).val) (Fin.ext (by dsimp [e]; exact Nat.zero_add j.val))
  have h2 : IsLocalImage T (tensorProd (scalarOne Y) T) := by
    refine isLocalImage_relabel e.symm (fun j => ?_) (fun j => ?_) (fun b => ?_)
    · have hj : j = Fin.natAdd 0 (e j) :=
        Fin.ext (by dsimp [e]; exact (Nat.zero_add j.val).symm)
      conv_rhs => rw [hj]
      change T.loc (e j) = Fin.append (scalarOne Y).loc T.loc (Fin.natAdd 0 (e j))
      exact (Fin.append_right (scalarOne Y).loc T.loc (e j)).symm
    · have hj : j = Fin.natAdd 0 (e j) :=
        Fin.ext (by dsimp [e]; exact (Nat.zero_add j.val).symm)
      conv_rhs => rw [hj]
      change T.dim (e j) = Fin.append (scalarOne Y).dim T.dim (Fin.natAdd 0 (e j))
      exact (Fin.append_right (scalarOne Y).dim T.dim (e j)).symm
    · change T.entry _ = (scalarOne Y).entry _ * T.entry _
      rw [show (scalarOne Y).entry _ = 1 from rfl, one_mul]
      congr 1; funext i; ext
      exact congrArg (fun k => (b k).val) (Fin.ext (by dsimp [e]; exact (Nat.zero_add i.val).symm))
  exact ⟨h1, h2⟩

private lemma isLocalImage_tensorProd_left {Y : Type*} (T₁ T₂ : PlacedTensor Y) :
    IsLocalImage (tensorProd T₁ T₂) T₁ :=
  isLocalImage_trans
    (isLocalImage_tensorProd_cong (isLocalImage_refl T₁) (isLocalImage_scalarOne_singleSite T₂))
    (isLocalImage_trans (isLocalImage_tensorProd_comm T₁ (scalarOne Y))
      (isLocalImage_scalarOne_tensorProd T₁).1)

private lemma isLocalImage_tensorPow_append {Y : Type*} (L₁ L₂ : List (PlacedTensor Y)) :
    IsLocalImage (tensorPow (L₁ ++ L₂)) (tensorProd (tensorPow L₁) (tensorPow L₂)) ∧
    IsLocalImage (tensorProd (tensorPow L₁) (tensorPow L₂)) (tensorPow (L₁ ++ L₂)) := by
  induction L₁ with
  | nil =>
    simpa [tensorPow] using
      ⟨(isLocalImage_scalarOne_tensorProd (tensorPow L₂)).2,
       (isLocalImage_scalarOne_tensorProd (tensorPow L₂)).1⟩
  | cons T L₁ ih =>
    simp only [List.cons_append, tensorPow]
    refine ⟨?_, ?_⟩
    · exact isLocalImage_trans
        (isLocalImage_tensorProd_cong (isLocalImage_refl T) ih.1)
        (isLocalImage_tensorProd_assoc₂ T (tensorPow L₁) (tensorPow L₂))
    · exact isLocalImage_trans
        (isLocalImage_tensorProd_assoc₁ T (tensorPow L₁) (tensorPow L₂))
        (isLocalImage_tensorProd_cong (isLocalImage_refl T) ih.2)

private lemma isLocalImage_tensorPow_perm {Y : Type*} {L₁ L₂ : List (PlacedTensor Y)}
    (h : L₁.Perm L₂) : IsLocalImage (tensorPow L₁) (tensorPow L₂) := by
  induction h with
  | nil => exact isLocalImage_refl _
  | cons T _ ih => exact isLocalImage_tensorProd_cong (isLocalImage_refl T) ih
  | swap T₁ T₂ L =>
    dsimp only [tensorPow]
    exact isLocalImage_trans
      (isLocalImage_tensorProd_assoc₂ T₂ T₁ (tensorPow L))
      (isLocalImage_trans
        (isLocalImage_tensorProd_cong (isLocalImage_tensorProd_comm T₂ T₁)
          (isLocalImage_refl (tensorPow L)))
        (isLocalImage_tensorProd_assoc₁ T₁ T₂ (tensorPow L)))
  | trans _ _ ih1 ih2 => exact isLocalImage_trans ih1 ih2

def tensorList {Y : Type*} {L : ℕ} (U : Fin L → PlacedTensor Y) (c : Fin L → ℕ) :
    List (PlacedTensor Y) :=
  (List.finRange L).flatMap fun j => List.replicate (c j) (U j)

private lemma tensorList_perm_of_flatMap_add {Y : Type*} {L : ℕ} (U : Fin L → PlacedTensor Y)
    (c₁ c₂ : Fin L → ℕ) (xs : List (Fin L)) :
    (xs.flatMap fun j => List.replicate (c₁ j + c₂ j) (U j)).Perm
      ((xs.flatMap fun j => List.replicate (c₁ j) (U j)) ++
        (xs.flatMap fun j => List.replicate (c₂ j) (U j))) := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    change (List.replicate (c₁ j + c₂ j) (U j) ++
        xs.flatMap (fun i => List.replicate (c₁ i + c₂ i) (U i))).Perm
      ((List.replicate (c₁ j) (U j) ++ xs.flatMap (fun i => List.replicate (c₁ i) (U i))) ++
        (List.replicate (c₂ j) (U j) ++ xs.flatMap (fun i => List.replicate (c₂ i) (U i))))
    rw [List.replicate_add, List.append_assoc, List.append_assoc]
    refine List.Perm.append (List.Perm.refl _) ?_
    have h3 := List.Perm.append (List.Perm.refl (List.replicate (c₂ j) (U j))) ih
    have hswap : (List.replicate (c₂ j) (U j) ++
        xs.flatMap (fun i => List.replicate (c₁ i) (U i))).Perm
        (xs.flatMap (fun i => List.replicate (c₁ i) (U i)) ++ List.replicate (c₂ j) (U j)) :=
      List.perm_append_comm
    exact h3.trans ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
      ((List.Perm.append hswap (List.Perm.refl _)).trans
        (List.Perm.of_eq (List.append_assoc _ _ _))))

private lemma tensorList_add_perm {Y : Type*} {L : ℕ} (U : Fin L → PlacedTensor Y)
    (c₁ c₂ : Fin L → ℕ) :
    (tensorList U (c₁ + c₂)).Perm (tensorList U c₁ ++ tensorList U c₂) :=
  tensorList_perm_of_flatMap_add U c₁ c₂ (List.finRange L)

private lemma tensorList_split_single {Y : Type*} {L : ℕ} (U : Fin L → PlacedTensor Y)
    (c : Fin L → ℕ) (i₀ : Fin L) :
    (tensorList U c).Perm
      (List.replicate (c i₀) (U i₀) ++ tensorList U (Function.update c i₀ 0)) := by
  let c₀ : Fin L → ℕ := fun j => if j = i₀ then c i₀ else 0
  let cRest : Fin L → ℕ := Function.update c i₀ 0
  have hsum : c = c₀ + cRest := by
    funext j
    by_cases hj : j = i₀
    · subst hj; simp [c₀, cRest]
    · simp [c₀, cRest, hj]
  conv_lhs => rw [hsum]
  refine (tensorList_add_perm U c₀ cRest).trans (List.Perm.append ?_ (List.Perm.refl _))
  have hsplit : ∀ (xs : List (Fin L)), xs.Nodup → i₀ ∈ xs →
      (xs.flatMap fun j => List.replicate (c₀ j) (U j)).Perm
        (List.replicate (c i₀) (U i₀)) := by
    intro xs hnd hmem
    induction xs with
    | nil => simp at hmem
    | cons x xs ih =>
      simp only [List.flatMap_cons]
      rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_xs⟩
      rcases List.mem_cons.mp hmem with hx_eq | hmem_xs
      · have hc₀x : c₀ x = c i₀ := if_pos hx_eq.symm
        have hzero : xs.flatMap (fun j => List.replicate (c₀ j) (U j)) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro j hj
          have hne : j ≠ i₀ := fun h => hx_not (hx_eq ▸ h ▸ hj)
          simp [c₀, hne]
        rw [hc₀x, hzero, List.append_nil, hx_eq]
      · have hne : x ≠ i₀ := fun h => hx_not (h ▸ hmem_xs)
        have hc₀x : c₀ x = 0 := if_neg hne
        rw [hc₀x, List.replicate_zero, List.nil_append]
        exact ih hnd_xs hmem_xs
  exact hsplit (List.finRange L) (List.nodup_finRange L) (List.mem_finRange i₀)

private lemma scalePrice_siteFactorized_zero {V : Type*}
    [PseudoMetricSpace V] {P : PlacedTensor V → ℝ} {lam : ℝ} (hP : ScalePrice V P lam)
    (T : PlacedTensor V) (S : Finset V) (hloc : ∀ i, T.loc i ∈ S)
    (f : (v : V) → ((i : {i : Fin T.numLegs // T.loc i = v}) → Fin (T.dim i.1)) → ZMod 2)
    (hf : ∀ b : (i : Fin T.numLegs) → Fin (T.dim i),
      T.entry b = ∏ v ∈ S, f v (fun i => b i.1)) :
    P T = 0 := by
  classical
  have hgen : ∀ (S : Finset V) (T : PlacedTensor V), (∀ i, T.loc i ∈ S) →
      (∀ (v : V) (b : (i : {i : Fin T.numLegs // T.loc i = v}) → Fin (T.dim i.1)), ZMod 2) →
      Prop := fun _ _ _ _ => True
  clear hgen
  induction S using Finset.induction generalizing T with
  | empty =>
    have hnum0 : T.numLegs = 0 := by
      by_contra hnz
      have h0 : 0 < T.numLegs := Nat.pos_of_ne_zero hnz
      exact Finset.notMem_empty _ (hloc ⟨0, h0⟩)
    let e : Fin (scalarOne V).numLegs ≃ Fin T.numLegs :=
      { toFun := fun i => Fin.elim0 i
        invFun := fun j => absurd (Nat.lt_of_lt_of_eq j.isLt hnum0) (Nat.not_lt_zero _)
        left_inv := fun i => Fin.elim0 i
        right_inv := fun j => absurd (Nat.lt_of_lt_of_eq j.isLt hnum0) (Nat.not_lt_zero _) }
    have his : IsLocalImage (scalarOne V) T := by
      refine isLocalImage_relabel e
        (fun j => absurd (Nat.lt_of_lt_of_eq j.isLt hnum0) (Nat.not_lt_zero _))
        (fun j => absurd (Nat.lt_of_lt_of_eq j.isLt hnum0) (Nat.not_lt_zero _)) (fun b => ?_)
      have hb : T.entry b = 1 := by
        rw [hf b, Finset.prod_empty]
      rw [hb]
      rfl
    have hle := (hP.localImage_le _ _ his).trans_eq hP.scalarOne_zero
    exact le_antisymm hle (hP.nonneg T)
  | insert v₀ S' hv₀ ih =>
    let I₀ := {i : Fin T.numLegs // T.loc i = v₀}
    let I' := {i : Fin T.numLegs // T.loc i ∈ S'}
    let e₀ : Fin (Fintype.card I₀) ≃ I₀ := (Fintype.equivFin I₀).symm
    let e' : Fin (Fintype.card I') ≃ I' := (Fintype.equivFin I').symm
    let eSum : Fin T.numLegs ≃ I₀ ⊕ I' :=
      { toFun := fun i =>
          if h : T.loc i = v₀ then Sum.inl ⟨i, h⟩
          else Sum.inr ⟨i, (Finset.mem_insert.mp (hloc i)).resolve_left h⟩
        invFun := fun s => Sum.elim (fun x => x.1) (fun x => x.1) s
        left_inv := fun i => by by_cases h : T.loc i = v₀ <;> simp [h]
        right_inv := fun s => by
          rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
          · simp [hi]
          · have hne : T.loc i ≠ v₀ := fun h => hv₀ (h ▸ hi)
            simp [hne] }
    let eProd : Fin (Fintype.card I₀ + Fintype.card I') ≃ Fin T.numLegs :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr e₀ e').trans eSum.symm)
    rcases T.nonZero with ⟨a₀, ha₀⟩
    have ha₀_prod : (∏ v ∈ insert v₀ S', f v (fun i => a₀ i.1)) ≠ 0 := by
      rwa [← hf a₀]
    have hf₀_nz : f v₀ (fun i => a₀ i.1) ≠ 0 := fun h => by
      apply ha₀_prod
      rw [Finset.prod_insert hv₀, h, zero_mul]
    have hf'_nz : (∏ v ∈ S', f v (fun i => a₀ i.1)) ≠ 0 := fun h => by
      apply ha₀_prod
      rw [Finset.prod_insert hv₀, h, mul_zero]
    let f' : (v : V) → ((i : {i : Fin T.numLegs // T.loc i = v}) → Fin (T.dim i.1)) → ZMod 2 :=
      f
    let b'₀ : (i : Fin (Fintype.card I')) → Fin (T.dim (e' i).1) := fun i => a₀ (e' i).1
    let ent' : ((i : Fin (Fintype.card I')) → Fin (T.dim (e' i).1)) → ZMod 2 := fun b' =>
      ∏ v ∈ S'.attach, f' v.1 (fun i =>
        let idx : I' := ⟨i.1, Eq.mp (congrArg (· ∈ S') i.2.symm) v.2⟩
        Fin.cast (congrArg (fun x : I' => T.dim x.1) (e'.apply_symm_apply idx))
          (b' (e'.symm idx)))
    have hent'₀ : ent' b'₀ ≠ 0 := by
      have hprod : ent' b'₀ = ∏ v ∈ S', f v (fun i => a₀ i.1) := by
        dsimp only [ent']
        have hcon : ∀ v : {v // v ∈ S'},
            f' v.1 (fun i => Fin.cast
                (congrArg (fun x : I' => T.dim x.1)
                  (e'.apply_symm_apply ⟨i.1, Eq.mp (congrArg (· ∈ S') i.2.symm) v.2⟩))
              (b'₀ (e'.symm ⟨i.1, Eq.mp (congrArg (· ∈ S') i.2.symm) v.2⟩))) =
              f v.1 (fun i => a₀ i.1) := fun v => by
          congr 1; funext i; ext; dsimp [b'₀]; rw [e'.apply_symm_apply]
        simp_rw [hcon]
        exact Finset.prod_attach S' (fun v => f v (fun i => a₀ i.1))
      rw [hprod]
      exact hf'_nz
    let T₀ : PlacedTensor V :=
      { numLegs := Fintype.card I₀
        loc := fun _ => v₀
        dim := fun i => T.dim (e₀ i).1
        dim_pos := fun i => T.dim_pos (e₀ i).1
        entry := fun b₀ => f v₀ (fun i => Fin.cast (by simp [e₀]) (b₀ (e₀.symm i)))
        nonZero := ⟨fun i => a₀ (e₀ i).1, by
          have : f v₀ (fun i => Fin.cast (by simp [e₀]) (a₀ (e₀ (e₀.symm i)).1)) =
              f v₀ (fun i => a₀ i.1) := by
            congr 1; funext i; ext; rw [Fin.val_cast, e₀.apply_symm_apply]
          rwa [this]⟩ }
    let T' : PlacedTensor V :=
      { numLegs := Fintype.card I'
        loc := fun i => T.loc (e' i).1
        dim := fun i => T.dim (e' i).1
        dim_pos := fun i => T.dim_pos (e' i).1
        entry := ent'
        nonZero := ⟨b'₀, hent'₀⟩ }
    have hloc' : ∀ i : Fin T'.numLegs, T'.loc i ∈ S' := fun i => (e' i).2
    let f'' : (v : V) → ((i : {i : Fin T'.numLegs // T'.loc i = v}) → Fin (T'.dim i.1)) →
        ZMod 2 := fun v b =>
      if hv : v ∈ S' then
        f' v (fun i =>
          let idx : I' := ⟨i.1, Eq.mp (congrArg (· ∈ S') i.2.symm) hv⟩
          Fin.cast (congrArg (fun x : I' => T.dim x.1) (e'.apply_symm_apply idx))
            (b ⟨e'.symm idx, Eq.trans (congrArg (fun x : I' => T.loc x.1)
              (e'.apply_symm_apply idx)) i.2⟩))
      else 1
    have hf'' : ∀ b : (i : Fin T'.numLegs) → Fin (T'.dim i),
        T'.entry b = ∏ v ∈ S', f'' v (fun i => b i.1) := fun b => by
      dsimp only [T', ent']
      rw [← Finset.prod_attach S' (fun v => f'' v (fun i => b i.1))]
      refine Finset.prod_congr rfl fun v _ => ?_
      dsimp only [f'']
      rw [dif_pos v.2]
    have hPT' : P T' = 0 := ih T' hloc' f'' hf''
    have hT₀_eq : mapTensorLoc (fun _ => v₀) T₀ = T₀ :=
      placedTensor_eq_of_parts rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    have hPT₀ : P T₀ = 0 := by
      have hle := (hP.localImage_le _ _
        (hT₀_eq ▸ isLocalImage_singleSite_from_scalarOne v₀ T₀)).trans_eq hP.scalarOne_zero
      exact le_antisymm hle (hP.nonneg T₀)
    have himg : IsLocalImage (tensorProd T₀ T') T := by
      let eProd' : Fin (tensorProd T₀ T').numLegs ≃ Fin T.numLegs := eProd
      have heProd_inl : ∀ (j : Fin T.numLegs) (hj : T.loc j = v₀),
          eProd'.symm j = Fin.castAdd T'.numLegs (e₀.symm ⟨j, hj⟩) := fun j hj => by
        dsimp only [eProd', eProd, eSum]
        change finSumFinEquiv (Equiv.sumCongr e₀.symm e'.symm
            (if h : T.loc j = v₀ then Sum.inl ⟨j, h⟩ else _)) = _
        rw [dif_pos hj]; rfl
      have heProd_inr : ∀ (j : Fin T.numLegs) (hj : T.loc j ≠ v₀) (hjS : T.loc j ∈ S'),
          eProd'.symm j = Fin.natAdd T₀.numLegs (e'.symm ⟨j, hjS⟩) := fun j hj hjS => by
        dsimp only [eProd', eProd, eSum]
        change finSumFinEquiv (Equiv.sumCongr e₀.symm e'.symm
            (if h : T.loc j = v₀ then Sum.inl ⟨j, h⟩ else _)) = _
        rw [dif_neg hj]; rfl
      refine isLocalImage_relabel eProd' (fun j => ?_) (fun j => ?_) (fun b => ?_)
      · by_cases hj : T.loc j = v₀
        · rw [heProd_inl j hj]; simp [tensorProd, Fin.append_left, T₀, hj]
        · have hjS : T.loc j ∈ S' := (Finset.mem_insert.mp (hloc j)).resolve_left hj
          rw [heProd_inr j hj hjS]; simp [tensorProd, Fin.append_right, T', e']
      · by_cases hj : T.loc j = v₀
        · rw [heProd_inl j hj]; simp [tensorProd, Fin.append_left, T₀, e₀]
        · have hjS : T.loc j ∈ S' := (Finset.mem_insert.mp (hloc j)).resolve_left hj
          rw [heProd_inr j hj hjS]; simp [tensorProd, Fin.append_right, T', e']
      · change T₀.entry _ * T'.entry _ = T.entry b
        rw [hf b, Finset.prod_insert hv₀]
        congr 1
        · dsimp only [T₀]
          congr 1; funext i; ext
          have hi' : eProd' (Fin.castAdd T'.numLegs (e₀.symm i)) = i.1 :=
            (eProd'.symm_apply_eq.mp (heProd_inl i.1 i.2)).symm
          exact congrArg (fun k => (b k).val) hi'
        · dsimp only [T', ent']
          rw [← Finset.prod_attach S' (fun v => f v (fun i => b i.1))]
          refine Finset.prod_congr rfl fun v _ => ?_
          congr 1; funext i; ext
          have hiS : T.loc i.1 ∈ S' := by rw [i.2]; exact v.2
          have hne : T.loc i.1 ≠ v₀ := fun h => hv₀ (h ▸ hiS)
          have hi' : eProd' (Fin.natAdd T₀.numLegs (e'.symm ⟨i.1, hiS⟩)) = i.1 :=
            (eProd'.symm_apply_eq.mp (heProd_inr i.1 hne hiS)).symm
          exact congrArg (fun k => (b k).val) hi'
    have hle := (hP.localImage_le _ _ himg).trans_eq (hP.tensorProd_add T₀ T')
    rw [hPT₀, hPT', add_zero] at hle
    exact le_antisymm hle (hP.nonneg T)

noncomputable def B_raw {V : Type*} (P : PlacedTensor V → ℝ)
    (A : PlacedTensor (Option V)) : ℝ :=
  sSup { r : ℝ | ∃ res : PlacedTensor V, IsLocalImage A (mapTensorLoc some res) ∧ r = P res }

private lemma B_raw_set_nonempty {V : Type*} [PseudoMetricSpace V] {P : PlacedTensor V → ℝ}
    {lam : ℝ} (hP : ScalePrice V P lam) (A : PlacedTensor (Option V)) :
    { r : ℝ | ∃ res : PlacedTensor V,
      IsLocalImage A (mapTensorLoc some res) ∧ r = P res }.Nonempty :=
  ⟨0, scalarOne V, by rw [mapTensorLoc_scalarOne]; exact isLocalImage_scalarOne_singleSite A,
    hP.scalarOne_zero.symm⟩

open Classical in
private lemma prod_option_finset {V : Type*}
    (supp : Finset (Option V)) (g : Option V → ZMod 2) :
    (∏ y ∈ supp, g y) =
      (if none ∈ supp then g none else 1) *
        ∏ v ∈ supp.preimage some (fun _ _ _ _ h => Option.some.inj h), g (some v) := by
  let suppV : Finset V := supp.preimage some (fun _ _ _ _ h => Option.some.inj h)
  have hsupp_eq : supp = (if none ∈ supp then ({none} : Finset (Option V)) else ∅) ∪
      suppV.image some := by
    ext y
    cases y with
    | none => by_cases hn : none ∈ supp <;> simp [suppV, hn]
    | some v =>
      have hnot : some v ∉ (if none ∈ supp then ({none} : Finset (Option V)) else ∅) := by
        split_ifs <;> simp
      rw [Finset.mem_union, Finset.mem_image]
      exact ⟨fun h => Or.inr ⟨v, Finset.mem_preimage.mpr h, rfl⟩, fun h =>
        h.elim (fun h0 => absurd h0 hnot) fun ⟨x, hx, hxv⟩ => by
          have hx' := Finset.mem_preimage.mp hx
          rwa [← hxv]⟩
  have hdisj : Disjoint (if none ∈ supp then ({none} : Finset (Option V)) else ∅)
      (suppV.image some) := by
    split_ifs <;> simp
  conv_lhs => rw [hsupp_eq]
  rw [Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => Option.some.inj h)]
  congr 1
  by_cases hn : none ∈ supp <;> simp [hn]

private lemma B_raw_mem_le_logDim {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) (A : PlacedTensor (Option V))
    {res : PlacedTensor V} (himg : IsLocalImage A (mapTensorLoc some res)) :
    P res ≤ Real.logb 2 (∏ i : Fin A.numLegs, (A.dim i : ℝ)) := by
  classical
  rcases himg with ⟨supp, _, hs_out, M, hM⟩
  let entA : ((i : Fin A.numLegs) → Fin (A.dim i)) →
      ((j : Fin res.numLegs) → Fin (res.dim j)) → ZMod 2 := fun a b =>
    A.entry a * ∏ y ∈ supp, M y (fun j => b j.1) (fun i => a i.1)
  let act := Finset.univ.filter (fun a => ∃ b, entA a b ≠ 0)
  have hact_ne : act.Nonempty := by
    rcases res.nonZero with ⟨b₀, hb₀⟩
    have hb₀' : (∑ a, entA a b₀) ≠ 0 := by
      change (∑ a, A.entry a * ∏ y ∈ supp, M y (fun j => b₀ j.1) (fun i => a i.1)) ≠ 0
      rw [← hM b₀]
      exact hb₀
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb₀'
    exact ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, b₀, ha₀⟩⟩
  let m := act.card
  have hm : 1 ≤ m := Finset.card_pos.mpr hact_ne
  let eAct : Fin m ≃ act := (Finset.equivFin act).symm
  let entries : Fin m → ((j : Fin res.numLegs) → Fin (res.dim j)) → ZMod 2 :=
    fun r b => entA (eAct r).1 b
  have hE : ∀ r : Fin m, ∃ b, entries r b ≠ 0 := fun r => (Finset.mem_filter.mp (eAct r).2).2
  have hSum_eq : ∀ b, (∑ r : Fin m, entries r b) = res.entry b := fun b => by
    rw [Fintype.sum_equiv eAct _ (fun a : act => entA a.1 b) (fun _ => rfl)]
    rw [Finset.sum_coe_sort act (fun a => entA a b)]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset ((i : Fin A.numLegs) → Fin (A.dim i)))
      (fun a => ∃ b', entA a b' ≠ 0) (fun a => entA a b)
    have h0 : (∑ a ∈ Finset.univ.filter (fun a => ¬ ∃ b', entA a b' ≠ 0), entA a b) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hna := (Finset.mem_filter.mp ha).2
      push Not at hna
      exact hna b
    rw [h0, add_zero] at hsplit
    change _ = (mapTensorLoc some res).entry b
    rw [hM b, hsplit]
  have hSum_nz : ∃ b, (∑ r : Fin m, entries r b) ≠ 0 := by
    rcases res.nonZero with ⟨b₀, hb₀⟩
    exact ⟨b₀, by rwa [hSum_eq b₀]⟩
  have hlog := hP.sum_log hm res.loc res.dim res.dim_pos entries hE hSum_nz
  have hS_eq : (⟨res.numLegs, res.loc, res.dim, res.dim_pos,
      fun b => ∑ r : Fin m, entries r b, hSum_nz⟩ : PlacedTensor V) = res :=
    placedTensor_eq_of_parts rfl (fun _ => rfl) (fun _ => rfl) (fun b => (hSum_eq b).symm)
  rw [hS_eq] at hlog
  let suppV : Finset V := supp.preimage some (fun _ _ _ _ h => Option.some.inj h)
  have hlocV : ∀ j : Fin res.numLegs, res.loc j ∈ suppV := fun j =>
    Finset.mem_preimage.mpr (hs_out j)
  have hR_zero : ∀ r : Fin m,
      P ⟨res.numLegs, res.loc, res.dim, res.dim_pos, entries r, hE r⟩ = 0 := fun r => by
    let a := (eAct r).1
    rcases hE r with ⟨b₀, hb₀⟩
    have hAa : A.entry a = 1 := by
      have hnz : A.entry a ≠ 0 := fun h => by apply hb₀; simp [entries, entA, a, h]
      match h : (A.entry a : Fin 2) with
      | ⟨0, _⟩ => exact absurd h hnz
      | ⟨1, _⟩ => rfl
    have hnone_eq : (if none ∈ supp then M none
        (fun j => False.elim (by have hj := j.2; dsimp [mapTensorLoc] at hj; cases hj))
        (fun i => a i.1) else 1) = 1 := by
      by_cases hn : none ∈ supp
      · rw [if_pos hn]
        have hnz : M none
            (fun j => False.elim (by have hj := j.2; dsimp [mapTensorLoc] at hj; cases hj))
            (fun i => a i.1) ≠ 0 := fun h => by
          apply hb₀
          dsimp only [entries, entA, a]
          have hM_eq : M none (fun j => b₀ j.1) (fun i => a i.1) =
              M none (fun j => False.elim (by
                have hj := j.2; dsimp [mapTensorLoc] at hj; cases hj)) (fun i => a i.1) := by
            congr 1; funext j
            exact False.elim (by have hj := j.2; dsimp [mapTensorLoc] at hj; cases hj)
          rw [Finset.prod_eq_zero hn (hM_eq.trans h), mul_zero]
        match h : (M none
            (fun j => False.elim (by have hj := j.2; dsimp [mapTensorLoc] at hj; cases hj))
            (fun i => a i.1) : Fin 2) with
        | ⟨0, _⟩ => exact absurd h hnz
        | ⟨1, _⟩ => rfl
      · rw [if_neg hn]
    let fR : (v : V) → ((j : {j : Fin res.numLegs // res.loc j = v}) → Fin (res.dim j.1)) →
        ZMod 2 :=
      fun v bv => M (some v)
        (fun j => bv ⟨j.1, Option.some.inj (by simpa [mapTensorLoc] using j.2)⟩)
        (fun i => a i.1)
    refine scalePrice_siteFactorized_zero hP _ suppV hlocV fR fun b => ?_
    change entA a b = ∏ v ∈ suppV, fR v (fun j => b j.1)
    dsimp only [entA]
    rw [hAa, one_mul, prod_option_finset supp]
    have h1 : (if none ∈ supp then M none (fun j => b j.1) (fun i => a i.1) else 1) = 1 := by
      by_cases hn : none ∈ supp
      · rw [if_pos hn]
        rw [if_pos hn] at hnone_eq
        have hcon : M none (fun j => b j.1) (fun i => a i.1) =
            M none (fun j => False.elim (by
              have hj := j.2; dsimp [mapTensorLoc] at hj; cases hj)) (fun i => a i.1) := by
          congr 1; funext j
          exact False.elim (by have hj := j.2; dsimp [mapTensorLoc] at hj; cases hj)
        exact hcon.trans hnone_eq
      · rw [if_neg hn]
    rw [h1, one_mul]
  simp_rw [hR_zero, zero_div, Real.rpow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, one_mul] at hlog
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_le : (m : ℝ) ≤ ∏ i : Fin A.numLegs, (A.dim i : ℝ) := by
    have hcard : m ≤ Fintype.card ((i : Fin A.numLegs) → Fin (A.dim i)) :=
      Finset.card_filter_le _ _
    rw [Fintype.card_pi] at hcard
    simpa using (show (m : ℝ) ≤ ((∏ i : Fin A.numLegs, Fintype.card (Fin (A.dim i)) : ℕ) : ℝ)
      from by exact_mod_cast hcard)
  exact hlog.trans (Real.logb_le_logb_of_le (by norm_num) hm_pos hm_le)

private lemma B_raw_bddAbove {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) (A : PlacedTensor (Option V)) :
    BddAbove
      { r : ℝ | ∃ res : PlacedTensor V, IsLocalImage A (mapTensorLoc some res) ∧ r = P res } :=
  ⟨Real.logb 2 (∏ i : Fin A.numLegs, (A.dim i : ℝ)), by
    rintro r ⟨res, himg, rfl⟩
    exact B_raw_mem_le_logDim hP A himg⟩

private lemma B_raw_nonneg {V : Type*} [PseudoMetricSpace V] {P : PlacedTensor V → ℝ}
    (hP : ScalePrice V P 1) (A : PlacedTensor (Option V)) : 0 ≤ B_raw P A :=
  Real.sSup_nonneg (by rintro r ⟨res, _, rfl⟩; exact hP.nonneg res)

private lemma B_raw_le_logDim {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) (A : PlacedTensor (Option V)) :
    B_raw P A ≤ Real.logb 2 (∏ i : Fin A.numLegs, (A.dim i : ℝ)) :=
  csSup_le (B_raw_set_nonempty hP A)
    (by rintro r ⟨res, himg, rfl⟩; exact B_raw_mem_le_logDim hP A himg)

private lemma B_raw_mono {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) {A₁ A₂ : PlacedTensor (Option V)}
    (h : IsLocalImage A₁ A₂) : B_raw P A₂ ≤ B_raw P A₁ :=
  csSup_le (B_raw_set_nonempty hP A₂) fun _ ⟨res, h2, hr⟩ =>
    le_csSup (B_raw_bddAbove hP A₁) ⟨res, isLocalImage_trans h h2, hr⟩

private lemma B_raw_scalarOne {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) : B_raw P (scalarOne (Option V)) = 0 := by
  refine le_antisymm ?_ (B_raw_nonneg hP _)
  have h0 := B_raw_le_logDim hP (scalarOne (Option V))
  have hdim : (∏ i : Fin (scalarOne (Option V)).numLegs,
      ((scalarOne (Option V)).dim i : ℝ)) = 1 :=
    Finset.prod_eq_one fun i _ => Fin.elim0 i
  rw [hdim, Real.logb_one] at h0
  exact h0

private lemma B_raw_tensorProd_superadd {V : Type*}
    [PseudoMetricSpace V] {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (A₁ A₂ : PlacedTensor (Option V)) :
    B_raw P A₁ + B_raw P A₂ ≤ B_raw P (tensorProd A₁ A₂) := by
  have h1 : ∀ r₂ ∈ {r : ℝ | ∃ res, IsLocalImage A₂ (mapTensorLoc some res) ∧ r = P res},
      B_raw P A₁ + r₂ ≤ B_raw P (tensorProd A₁ A₂) := by
    rintro _ ⟨res₂, h2, rfl⟩
    refine le_sub_iff_add_le.mp (csSup_le (B_raw_set_nonempty hP A₁) ?_)
    rintro _ ⟨res₁, h1, rfl⟩
    refine le_sub_iff_add_le.mpr ?_
    refine le_csSup (B_raw_bddAbove hP (tensorProd A₁ A₂)) ⟨tensorProd res₁ res₂, ?_, ?_⟩
    · rw [mapTensorLoc_tensorProd]
      exact isLocalImage_tensorProd_cong h1 h2
    · exact (hP.tensorProd_add res₁ res₂).symm
  rw [add_comm]
  exact le_sub_iff_add_le.mp (csSup_le (B_raw_set_nonempty hP A₂) fun r₂ hr₂ =>
    le_sub_iff_add_le.mpr (by rw [add_comm]; exact h1 r₂ hr₂))

private lemma B_raw_tensorProd_le {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (A T : PlacedTensor (Option V)) :
    B_raw P (tensorProd A T) ≤ B_raw P A + Real.logb 2 (∏ i : Fin T.numLegs, (T.dim i : ℝ)) := by
  classical
  refine csSup_le (B_raw_set_nonempty hP (tensorProd A T)) ?_
  rintro _ ⟨res, himg, rfl⟩
  rcases himg with ⟨supp, _, hs_out, M, hM⟩
  let eqAT := appendIndexEquiv A T
  let ent2 : ((i : Fin T.numLegs) → Fin (T.dim i)) →
      ((j : Fin res.numLegs) → Fin (res.dim j)) → ZMod 2 := fun a₂ b =>
    ∑ a₁ : (i : Fin A.numLegs) → Fin (A.dim i),
      (tensorProd A T).entry (eqAT.symm (a₁, a₂)) *
        ∏ y ∈ supp, M y (fun j => b j.1) (fun i => (eqAT.symm (a₁, a₂)) i.1)
  let act := Finset.univ.filter (fun a₂ => ∃ b, ent2 a₂ b ≠ 0)
  have hact_ne : act.Nonempty := by
    rcases res.nonZero with ⟨b₀, hb₀⟩
    change (mapTensorLoc some res).entry b₀ ≠ 0 at hb₀
    rw [hM b₀] at hb₀
    have hsum_eq_p : (∑ a : (i : Fin (tensorProd A T).numLegs) → Fin ((tensorProd A T).dim i),
          (tensorProd A T).entry a * ∏ y ∈ supp, M y (fun j => b₀ j.1) (fun i => a i.1)) =
        ∑ a₂, ent2 a₂ b₀ := by
      calc (∑ a : (i : Fin (tensorProd A T).numLegs) → Fin ((tensorProd A T).dim i),
            (tensorProd A T).entry a * ∏ y ∈ supp, M y (fun j => b₀ j.1) (fun i => a i.1))
        _ = ∑ p : ((i : Fin A.numLegs) → Fin (A.dim i)) × ((j : Fin T.numLegs) → Fin (T.dim j)),
              (tensorProd A T).entry (eqAT.symm p) *
                ∏ y ∈ supp, M y (fun j => b₀ j.1) (fun i => (eqAT.symm p) i.1) :=
              (Fintype.sum_equiv eqAT.symm _ _ fun _ => rfl).symm
        _ = ∑ a₁ : (i : Fin A.numLegs) → Fin (A.dim i),
              ∑ a₂ : (j : Fin T.numLegs) → Fin (T.dim j),
                (tensorProd A T).entry (eqAT.symm (a₁, a₂)) *
                  ∏ y ∈ supp, M y (fun j => b₀ j.1) (fun i => (eqAT.symm (a₁, a₂)) i.1) :=
              Fintype.sum_prod_type _
        _ = ∑ a₂, ent2 a₂ b₀ := Finset.sum_comm
    rw [hsum_eq_p] at hb₀
    obtain ⟨a₂, _, ha₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb₀
    exact ⟨a₂, Finset.mem_filter.mpr ⟨Finset.mem_univ a₂, b₀, ha₂⟩⟩
  let m := act.card
  have hm : 1 ≤ m := Finset.card_pos.mpr hact_ne
  let eAct : Fin m ≃ act := (Finset.equivFin act).symm
  let entries : Fin m → ((j : Fin res.numLegs) → Fin (res.dim j)) → ZMod 2 :=
    fun r b => ent2 (eAct r).1 b
  have hE : ∀ r : Fin m, ∃ b, entries r b ≠ 0 := fun r => (Finset.mem_filter.mp (eAct r).2).2
  have hSum_eq : ∀ b, (∑ r : Fin m, entries r b) = res.entry b := fun b => by
    rw [Fintype.sum_equiv eAct _ (fun a₂ : act => ent2 a₂.1 b) (fun _ => rfl)]
    rw [Finset.sum_coe_sort act (fun a₂ => ent2 a₂ b)]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset ((i : Fin T.numLegs) → Fin (T.dim i)))
      (fun a₂ => ∃ b', ent2 a₂ b' ≠ 0) (fun a₂ => ent2 a₂ b)
    have h0 : (∑ a₂ ∈ Finset.univ.filter (fun a₂ => ¬ ∃ b', ent2 a₂ b' ≠ 0), ent2 a₂ b) = 0 := by
      refine Finset.sum_eq_zero fun a₂ ha₂ => ?_
      have hna := (Finset.mem_filter.mp ha₂).2
      push Not at hna
      exact hna b
    rw [h0, add_zero] at hsplit
    change _ = (mapTensorLoc some res).entry b
    rw [hM b, hsplit, Finset.sum_comm]
    calc ∑ a₁, ∑ a₂, (tensorProd A T).entry (eqAT.symm (a₁, a₂)) *
          ∏ y ∈ supp, M y (fun j => b j.1) (fun i => (eqAT.symm (a₁, a₂)) i.1)
      _ = ∑ p : ((i : Fin A.numLegs) → Fin (A.dim i)) × ((j : Fin T.numLegs) → Fin (T.dim j)),
            (tensorProd A T).entry (eqAT.symm p) *
              ∏ y ∈ supp, M y (fun j => b j.1) (fun i => (eqAT.symm p) i.1) :=
            (Fintype.sum_prod_type' _).symm
      _ = ∑ a : (i : Fin (tensorProd A T).numLegs) → Fin ((tensorProd A T).dim i),
            (tensorProd A T).entry a * ∏ y ∈ supp, M y (fun j => b j.1) (fun i => a i.1) :=
            Fintype.sum_equiv eqAT.symm _ _ fun p => rfl
  have hSum_nz : ∃ b, (∑ r : Fin m, entries r b) ≠ 0 := by
    rcases res.nonZero with ⟨b₀, hb₀⟩
    exact ⟨b₀, by rwa [hSum_eq b₀]⟩
  have hlog := hP.sum_log hm res.loc res.dim res.dim_pos entries hE hSum_nz
  have hS_eq : (⟨res.numLegs, res.loc, res.dim, res.dim_pos,
      fun b => ∑ r : Fin m, entries r b, hSum_nz⟩ : PlacedTensor V) = res :=
    placedTensor_eq_of_parts rfl (fun _ => rfl) (fun _ => rfl) (fun b => (hSum_eq b).symm)
  rw [hS_eq] at hlog
  have hterm_le : ∀ r : Fin m,
      P ⟨res.numLegs, res.loc, res.dim, res.dim_pos, entries r, hE r⟩ ≤ B_raw P A := by
    intro r
    let a₂ := (eAct r).1
    rcases hE r with ⟨b₀, hb₀⟩
    have hent_eq : ∀ a₁ : (i : Fin A.numLegs) → Fin (A.dim i),
        (tensorProd A T).entry (eqAT.symm (a₁, a₂)) = A.entry a₁ * T.entry a₂ := fun a₁ => by
      change (A.entry fun i => _) * (T.entry fun j => _) = A.entry a₁ * T.entry a₂
      congr 1
      · congr 1; funext i; ext; simp [eqAT, appendIndexEquiv]
      · congr 1; funext j; ext; simp [eqAT, appendIndexEquiv]
    have hTa₂ : T.entry a₂ = 1 := by
      have hnz : T.entry a₂ ≠ 0 := fun h => by
        apply hb₀
        dsimp only [entries, ent2, a₂]
        refine Finset.sum_eq_zero fun a₁ _ => ?_
        rw [hent_eq a₁, h, mul_zero, zero_mul]
      match h : (T.entry a₂ : Fin 2) with
      | ⟨0, _⟩ => exact absurd h hnz
      | ⟨1, _⟩ => rfl
    let resR : PlacedTensor V := ⟨res.numLegs, res.loc, res.dim, res.dim_pos, entries r, hE r⟩
    refine le_csSup (B_raw_bddAbove hP A) ⟨resR, ?_, rfl⟩
    let supp' := supp ∪ Finset.univ.image A.loc
    let M' : (y : Option V) →
        (((j : {j : Fin (mapTensorLoc some resR).numLegs // (mapTensorLoc some resR).loc j = y}) →
            Fin ((mapTensorLoc some resR).dim j.1)) →
          ((i : {i : Fin A.numLegs // A.loc i = y}) → Fin (A.dim i.1)) → ZMod 2) :=
      fun y b a₁ =>
        if hy : y ∈ supp then
          M y b fun i =>
            if h : i.1.val < A.numLegs then
              let i₁ : Fin A.numLegs := ⟨i.1.val, h⟩
              have hi_eq : i.1 = Fin.castAdd T.numLegs i₁ := Fin.ext rfl
              have hloc : A.loc i₁ = y := by
                have h2 := i.2
                rw [hi_eq] at h2
                simpa [tensorProd, Fin.append_left] using h2
              ⟨(a₁ ⟨i₁, hloc⟩).val, by
                have hd := (a₁ ⟨i₁, hloc⟩).isLt
                rw [hi_eq]; simp [tensorProd]⟩
            else
              let i₂ : Fin T.numLegs := ⟨i.1.val - A.numLegs, by
                have hi_lt : i.1.val < A.numLegs + T.numLegs := i.1.isLt
                omega⟩
              have hi_eq : i.1 = Fin.natAdd A.numLegs i₂ := by ext; simp [not_lt.mp h, i₂]
              ⟨(a₂ i₂).val, by
                have hd := (a₂ i₂).isLt
                rw [hi_eq]; simp [tensorProd]⟩
        else 1
    refine ⟨supp', fun i => Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      fun j => Finset.mem_union_left _ (hs_out j), M', fun b => ?_⟩
    have hsplit : supp' = supp ∪ (supp' \ supp) :=
      (Finset.union_sdiff_of_subset Finset.subset_union_left).symm
    have hprod_eq : ∀ a₁ : (i : Fin A.numLegs) → Fin (A.dim i),
        (∏ y ∈ supp', M' y (fun j => b j.1) (fun i => a₁ i.1)) =
        ∏ y ∈ supp, M y (fun j => b j.1) (fun i => (eqAT.symm (a₁, a₂)) i.1) := by
      intro a₁
      rw [hsplit, Finset.prod_union disjoint_sdiff_self_right]
      have hp1 : (∏ y ∈ supp, M' y (fun j => b j.1) (fun i => a₁ i.1)) =
          ∏ y ∈ supp, M y (fun j => b j.1) (fun i => (eqAT.symm (a₁, a₂)) i.1) := by
        refine Finset.prod_congr rfl fun y hy => ?_
        dsimp only [M']
        rw [dif_pos hy]
        congr 1; funext k; ext
        by_cases hk : k.1.val < A.numLegs
        · rw [dif_pos hk]
          have hcast : k.1 = Fin.castAdd T.numLegs ⟨k.1.val, hk⟩ := Fin.ext rfl
          conv_rhs => rw [hcast]
          change (a₁ ⟨k.1.val, hk⟩).val =
            (Fin.addCases (motive := fun x => Fin (Fin.append A.dim T.dim x))
              (fun i => ⟨(a₁ i).val, by simp [Fin.append_left]⟩)
              (fun j => ⟨(a₂ j).val, by simp [Fin.append_right]⟩)
              (Fin.castAdd T.numLegs ⟨k.1.val, hk⟩)).val
          rw [Fin.addCases_left]
        · rw [dif_neg hk]
          have hkt : k.1.val < A.numLegs + T.numLegs := k.1.isLt
          have hcast : k.1 = Fin.natAdd A.numLegs ⟨k.1.val - A.numLegs, by omega⟩ := by
            ext; simp [not_lt.mp hk]
          conv_rhs => rw [hcast]
          change (a₂ ⟨k.1.val - A.numLegs, by omega⟩).val =
            (Fin.addCases (motive := fun x => Fin (Fin.append A.dim T.dim x))
              (fun i => ⟨(a₁ i).val, by simp [Fin.append_left]⟩)
              (fun j => ⟨(a₂ j).val, by simp [Fin.append_right]⟩)
              (Fin.natAdd A.numLegs ⟨k.1.val - A.numLegs, by omega⟩)).val
          rw [Fin.addCases_right]
      have hp2 : (∏ y ∈ supp' \ supp, M' y (fun j => b j.1) (fun i => a₁ i.1)) = 1 :=
        Finset.prod_eq_one fun y hy => by dsimp only [M']; rw [dif_neg (Finset.mem_sdiff.mp hy).2]
      rw [hp1, hp2, mul_one]
    change ent2 a₂ b = ∑ a₁, A.entry a₁ * ∏ y ∈ supp', M' y (fun j => b j.1) (fun i => a₁ i.1)
    dsimp only [ent2]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    have he : (tensorProd A T).entry (eqAT.symm (a₁, a₂)) = A.entry a₁ := by
      rw [hent_eq a₁, hTa₂, mul_one]
    rw [he, hprod_eq a₁]
  have hsum_le : ∑ r : Fin m, (2 : ℝ) ^ (P ⟨res.numLegs, res.loc, res.dim, res.dim_pos,
      entries r, hE r⟩ / 1) ≤ (m : ℝ) * (2 : ℝ) ^ B_raw P A := by
    calc ∑ r : Fin m, (2 : ℝ) ^ (P ⟨res.numLegs, res.loc, res.dim, res.dim_pos,
          entries r, hE r⟩ / 1)
      _ ≤ ∑ _ : Fin m, (2 : ℝ) ^ B_raw P A := Finset.sum_le_sum fun r _ => by
            rw [div_one]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hterm_le r)
      _ = (m : ℝ) * (2 : ℝ) ^ B_raw P A := by simp
  have hpos_sum : 0 < ∑ r : Fin m, (2 : ℝ) ^ (P ⟨res.numLegs, res.loc, res.dim, res.dim_pos,
      entries r, hE r⟩ / 1) :=
    Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hlog2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos_sum hsum_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_le : (m : ℝ) ≤ ∏ i : Fin T.numLegs, (T.dim i : ℝ) := by
    have hcard : m ≤ Fintype.card ((i : Fin T.numLegs) → Fin (T.dim i)) :=
      Finset.card_filter_le _ _
    rw [Fintype.card_pi] at hcard
    simpa using (show (m : ℝ) ≤ ((∏ i : Fin T.numLegs, Fintype.card (Fin (T.dim i)) : ℕ) : ℝ)
      from by exact_mod_cast hcard)
  have hlog_m : Real.logb 2 ((m : ℝ) * (2 : ℝ) ^ B_raw P A) ≤
      B_raw P A + Real.logb 2 (∏ i : Fin T.numLegs, (T.dim i : ℝ)) := by
    rw [Real.logb_mul hm_pos.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.logb_rpow (by norm_num) (by norm_num)]
    linarith [Real.logb_le_logb_of_le (b := 2) (by norm_num) hm_pos hm_le]
  rw [one_mul] at hlog
  exact hlog.trans (hlog2.trans hlog_m)

private lemma B_raw_mapTensorLoc_some {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (A : PlacedTensor (Option V)) (T : PlacedTensor V) :
    B_raw P (tensorProd A (mapTensorLoc some T)) = B_raw P A + P T := by
  classical
  refine le_antisymm ?_ ?_
  · refine csSup_le (B_raw_set_nonempty hP _) ?_
    rintro _ ⟨res, himg, rfl⟩
    rcases himg with ⟨supp, hs_in, hs_out, M, hM⟩
    let Isome := {i : Fin A.numLegs // (A.loc i).isSome}
    let Inone := {i : Fin A.numLegs // A.loc i = none}
    let eS : Fin (Fintype.card Isome) ≃ Isome := (Fintype.equivFin Isome).symm
    let splitFunA : ((j : Fin (Fintype.card Isome)) → Fin (A.dim (eS j).1)) ×
        ((k : Inone) → Fin (A.dim k.1)) → ((i : Fin A.numLegs) → Fin (A.dim i)) :=
      fun p i =>
        match h : A.loc i with
        | some _ => Fin.cast (by simp [eS]) (p.1 (eS.symm ⟨i, by simp [h]⟩))
        | none => p.2 ⟨i, h⟩
    let invFunA : ((i : Fin A.numLegs) → Fin (A.dim i)) →
        ((j : Fin (Fintype.card Isome)) → Fin (A.dim (eS j).1)) ×
          ((k : Inone) → Fin (A.dim k.1)) :=
      fun a => (fun j => a (eS j).1, fun k => a k.1)
    let AT := tensorProd A (mapTensorLoc some T)
    let eqAT := appendIndexEquiv A (mapTensorLoc some T)
    have hnone_lt : ∀ {i : Fin AT.numLegs}, AT.loc i = none → i.val < A.numLegs := by
      intro i hi
      by_contra hnot
      have hlt_sub : i.val - A.numLegs < (mapTensorLoc some T).numLegs :=
        Nat.sub_lt_left_of_lt_add (not_lt.mp hnot) i.isLt
      have hi_eq : i = Fin.natAdd A.numLegs ⟨i.val - A.numLegs, hlt_sub⟩ := by
        ext; exact (Nat.add_sub_cancel' (not_lt.mp hnot)).symm
      rw [hi_eq] at hi
      change Fin.append A.loc (some ∘ T.loc)
          (Fin.natAdd A.numLegs ⟨i.val - A.numLegs, hlt_sub⟩) = none at hi
      rw [Fin.append_right] at hi
      cases hi
    let toInone : {i : Fin AT.numLegs // AT.loc i = none} → Inone := fun i =>
      ⟨⟨i.1.val, hnone_lt i.2⟩, by
        have hi := i.2
        have hi_eq : i.1 = Fin.castAdd (mapTensorLoc some T).numLegs ⟨i.1.val, hnone_lt i.2⟩ :=
          Fin.ext rfl
        change Fin.append A.loc (mapTensorLoc some T).loc i.1 = none at hi
        rw [hi_eq, Fin.append_left] at hi
        exact hi⟩
    have hdim_none : ∀ i : {i : Fin AT.numLegs // AT.loc i = none},
        A.dim (toInone i).1 = AT.dim i.1 := fun i => by
      have hi_eq : i.1 = Fin.castAdd (mapTensorLoc some T).numLegs ⟨i.1.val, hnone_lt i.2⟩ :=
        Fin.ext rfl
      conv_rhs => rw [hi_eq]
      change A.dim ⟨i.1.val, hnone_lt i.2⟩ =
        Fin.append A.dim (mapTensorLoc some T).dim
          (Fin.castAdd (mapTensorLoc some T).numLegs ⟨i.1.val, hnone_lt i.2⟩)
      rw [Fin.append_left]
    let Mnone : ((k : Inone) → Fin (A.dim k.1)) → ZMod 2 := fun aN =>
      if hn : none ∈ supp then
        M none (fun j => by
            exfalso; have hj := j.2; dsimp [mapTensorLoc] at hj; cases hj)
          (fun i => Fin.cast (hdim_none i) (aN (toInone i)))
      else 1
    let A'entry : ((j : Fin (Fintype.card Isome)) → Fin (A.dim (eS j).1)) → ZMod 2 :=
      fun aS => ∑ aN : ((k : Inone) → Fin (A.dim k.1)), A.entry (splitFunA (aS, aN)) * Mnone aN
    let suppV : Finset V := supp.preimage some (fun _ _ _ _ h => Option.some.inj h)
    let Msome : (v : V) → ((j : {j : Fin res.numLegs // res.loc j = v}) → Fin (res.dim j.1)) →
        ((j : {j : Fin (Fintype.card Isome) //
            Option.get (A.loc (eS j).1) (eS j).2 = v}) → Fin (A.dim (eS j.1).1)) →
        ((i : {i : Fin T.numLegs // T.loc i = v}) → Fin (T.dim i.1)) → ZMod 2 :=
      fun v bv aS aT =>
        M (some v)
          (fun j => Fin.cast (by rfl) (bv ⟨j.1, by
            have := j.2; dsimp [mapTensorLoc] at this; exact Option.some.inj this⟩))
          (fun i =>
            Fin.addCases (motive := fun k => AT.loc k = some v → Fin (AT.dim k))
              (fun i₁ h₁ => by
                have hs : (A.loc i₁).isSome := by
                  have : A.loc i₁ = some v := by simpa [AT, tensorProd, Fin.append_left] using h₁
                  simp [this]
                have hv' : Option.get (A.loc (eS (eS.symm ⟨i₁, hs⟩)).1)
                    (eS (eS.symm ⟨i₁, hs⟩)).2 = v := by
                  rw [eS.apply_symm_apply]
                  have h1' : A.loc i₁ = some v := by
                    simpa [AT, tensorProd, Fin.append_left] using h₁
                  simp [Option.get_some, h1']
                exact ⟨(aS ⟨eS.symm ⟨i₁, hs⟩, hv'⟩).val,
                  Nat.lt_of_lt_of_eq (aS ⟨eS.symm ⟨i₁, hs⟩, hv'⟩).isLt (by
                    change A.dim (eS (eS.symm ⟨i₁, hs⟩)).1 =
                      AT.dim (Fin.castAdd (mapTensorLoc some T).numLegs i₁)
                    rw [eS.apply_symm_apply]
                    simp [AT, tensorProd, Fin.append_left])⟩)
              (fun i₂ h₂ => by
                have h2' : T.loc i₂ = v := by
                  change Fin.append A.loc (mapTensorLoc some T).loc
                    (Fin.natAdd A.numLegs i₂) = some v at h₂
                  rw [Fin.append_right] at h₂
                  exact Option.some.inj h₂
                exact ⟨(aT ⟨i₂, h2'⟩).val,
                  Nat.lt_of_lt_of_eq (aT ⟨i₂, h2'⟩).isLt (by
                    change T.dim i₂ = Fin.append A.dim (mapTensorLoc some T).dim
                      (Fin.natAdd A.numLegs i₂)
                    rw [Fin.append_right]; rfl)⟩)
              i.1 i.2)
    have hprod_split : ∀ (b : (j : Fin res.numLegs) → Fin (res.dim j))
        (aS : (j : Fin (Fintype.card Isome)) → Fin (A.dim (eS j).1))
        (aN : (k : Inone) → Fin (A.dim k.1))
        (aT : (i : Fin T.numLegs) → Fin (T.dim i)),
        (∏ y ∈ supp, M y (fun j => b j.1)
          (fun i => (eqAT.symm (splitFunA (aS, aN), aT)) i.1)) =
        Mnone aN * ∏ v ∈ suppV, Msome v (fun j => b j.1) (fun j => aS j.1) (fun i => aT i.1) := by
      intro b aS aN aT
      rw [prod_option_finset supp]
      congr 1
      · by_cases hn : none ∈ supp
        · rw [if_pos hn]
          simp only [Mnone, dif_pos hn]
          congr 1
          · funext j; exfalso; have hj := j.2; dsimp [mapTensorLoc] at hj; cases hj
          · funext i; ext
            have hcast : (Fin.cast (hdim_none i) (aN (toInone i))).val = (aN (toInone i)).val := rfl
            have hrhs : ((eqAT.symm (splitFunA (aS, aN), aT)) i.1).val =
                (splitFunA (aS, aN) (toInone i).1).val := by
              have hi_eq' : i.1 =
                  Fin.castAdd (mapTensorLoc some T).numLegs (toInone i).1 := Fin.ext rfl
              rw [hi_eq']
              simp [eqAT, appendIndexEquiv]
            rw [hcast, hrhs]
            dsimp only [splitFunA]
            have ha₁ : A.loc (toInone i).1 = none := (toInone i).2
            split
            · next h => exact False.elim (by rw [ha₁] at h; cases h)
            · rfl
        · simp [Mnone, hn]
      · refine Finset.prod_congr rfl fun v _ => ?_
        dsimp only [Msome]
        congr 1
        funext i; ext
        rcases i with ⟨i, hi⟩
        refine Fin.addCases (fun i₁ h₁ => ?_) (fun i₂ h₂ => ?_) i hi
        · rw [Fin.addCases_left]
          have ha₁ : A.loc i₁ = some v := by simpa [AT, tensorProd, Fin.append_left] using h₁
          have hrhs : ((eqAT.symm (splitFunA (aS, aN), aT))
              (Fin.castAdd (mapTensorLoc some T).numLegs i₁)).val =
              (splitFunA (aS, aN) i₁).val := by
            simp [eqAT, appendIndexEquiv]
          rw [hrhs]
          dsimp only [splitFunA]
          split
          · next h =>
            rw [Fin.val_cast]
          · next h => exact False.elim (by rw [ha₁] at h; cases h)
        · rw [Fin.addCases_right]
          simp [eqAT, appendIndexEquiv]
    let eqSplitA : ((i : Fin A.numLegs) → Fin (A.dim i)) ≃
        ((j : Fin (Fintype.card Isome)) → Fin (A.dim (eS j).1)) ×
          ((k : Inone) → Fin (A.dim k.1)) :=
      { toFun := invFunA
        invFun := splitFunA
        left_inv := fun a => by
          funext i; dsimp only [splitFunA, invFunA]
          split
          · next h =>
            have hsub : (⟨i, by simp [h]⟩ : Isome) = eS (eS.symm ⟨i, by simp [h]⟩) :=
              (eS.apply_symm_apply _).symm
            apply Fin.ext; rw [Fin.val_cast]
            exact congrArg (fun x : Isome => (a x.1).val) hsub.symm
          · rfl
        right_inv := fun p => by
          ext1
          · funext j; ext; dsimp only [invFunA, splitFunA]
            split
            · next h =>
              have hidx : eS.symm ⟨(eS j).1, by simp [h]⟩ = j := by
                have hsub : (⟨(eS j).1, by simp [h]⟩ : Isome) = eS j := Subtype.ext rfl
                rw [hsub, eS.symm_apply_apply]
              rw [Fin.val_cast, hidx]
            · next h => exact False.elim (by have := (eS j).2; simp [h] at this)
          · funext k; ext; dsimp only [invFunA, splitFunA]
            split
            · next h => exact False.elim (by have hk := k.2.symm.trans h; cases hk)
            · rfl }
    have hres_eq : ∀ b, res.entry b =
        ∑ aS, ∑ aT, A'entry aS * T.entry aT *
          ∏ v ∈ suppV, Msome v (fun j => b j.1) (fun j => aS j.1) (fun i => aT i.1) := by
      intro b
      change (mapTensorLoc some res).entry b = _
      have hM' : (mapTensorLoc some res).entry b =
          ∑ x : (i : Fin A.numLegs) → Fin (A.dim i),
            ∑ aT : (i : Fin T.numLegs) → Fin (T.dim i),
              AT.entry (eqAT.symm (x, aT)) *
                ∏ z ∈ supp, M z (fun j => b j.1) (fun i => (eqAT.symm (x, aT)) i.1) := by
        rw [hM b]
        calc ∑ a : (i : Fin AT.numLegs) → Fin (AT.dim i),
              AT.entry a * ∏ y ∈ supp, M y (fun j => b j.1) (fun i => a i.1)
          _ = ∑ p : ((i : Fin A.numLegs) → Fin (A.dim i)) ×
                ((j : Fin T.numLegs) → Fin (T.dim j)),
                AT.entry (eqAT.symm p) *
                  ∏ z ∈ supp, M z (fun j => b j.1) (fun i => (eqAT.symm p) i.1) :=
                (Fintype.sum_equiv eqAT.symm _ _ fun _ => rfl).symm
          _ = _ := Fintype.sum_prod_type _
      rw [hM']
      have hswap : (∑ x : (i : Fin A.numLegs) → Fin (A.dim i),
            ∑ aT : (i : Fin T.numLegs) → Fin (T.dim i),
              AT.entry (eqAT.symm (x, aT)) *
                ∏ z ∈ supp, M z (fun j => b j.1) (fun i => (eqAT.symm (x, aT)) i.1)) =
          ∑ aS, ∑ aT, ∑ aN,
            A.entry (splitFunA (aS, aN)) * T.entry aT *
              (Mnone aN *
                ∏ v ∈ suppV, Msome v (fun j => b j.1) (fun j => aS j.1) (fun i => aT i.1)) := by
        calc ∑ x, ∑ aT, AT.entry (eqAT.symm (x, aT)) *
              ∏ z ∈ supp, M z (fun j => b j.1) (fun i => (eqAT.symm (x, aT)) i.1)
          _ = ∑ p : ((j : Fin (Fintype.card Isome)) → Fin (A.dim (eS j).1)) ×
                ((k : Inone) → Fin (A.dim k.1)),
                ∑ aT, AT.entry (eqAT.symm (splitFunA p, aT)) *
                  ∏ z ∈ supp, M z (fun j => b j.1) (fun i => (eqAT.symm (splitFunA p, aT)) i.1) :=
                (Fintype.sum_equiv eqSplitA.symm _ _ fun _ => rfl).symm
          _ = ∑ aS, ∑ aT, ∑ aN, _ := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun aS _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun aT _ => Finset.sum_congr rfl fun aN _ => ?_
                have he : AT.entry (eqAT.symm (splitFunA (aS, aN), aT)) =
                    A.entry (splitFunA (aS, aN)) * T.entry aT := by
                  change (A.entry _) * (T.entry _) = _
                  congr 1
                  · congr 1; funext i; ext; simp [eqAT, appendIndexEquiv]
                  · congr 1; funext j; ext; simp [eqAT, appendIndexEquiv]
                rw [he, hprod_split b aS aN aT]
      rw [hswap]
      refine Finset.sum_congr rfl fun aS _ => Finset.sum_congr rfl fun aT _ => ?_
      simp_rw [show ∀ aN, A.entry (splitFunA (aS, aN)) * T.entry aT *
          (Mnone aN * ∏ v ∈ suppV, Msome v (fun j => b j.1) (fun j => aS j.1) (fun i => aT i.1)) =
          (A.entry (splitFunA (aS, aN)) * Mnone aN) *
            (T.entry aT * ∏ v ∈ suppV,
              Msome v (fun j => b j.1) (fun j => aS j.1) (fun i => aT i.1))
        from fun _ => by ring, ← Finset.sum_mul, mul_assoc]
      rfl
    have hA'_nz : ∃ aS, A'entry aS ≠ 0 := by
      rcases res.nonZero with ⟨b₀, hb₀⟩
      rw [hres_eq b₀] at hb₀
      obtain ⟨aS₀, _, haS₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb₀
      obtain ⟨aT₀, _, haT₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero haS₀
      exact ⟨aS₀, fun h0 => haT₀ (by rw [h0, zero_mul, zero_mul])⟩
    let A' : PlacedTensor V :=
      { numLegs := Fintype.card Isome
        loc := fun j => Option.get (A.loc (eS j).1) (eS j).2
        dim := fun j => A.dim (eS j).1
        dim_pos := fun j => A.dim_pos (eS j).1
        entry := A'entry
        nonZero := hA'_nz }
    have hA_img : IsLocalImage A (mapTensorLoc some A') := by
      let MA : (y : Option V) →
          (((j : {j : Fin (mapTensorLoc some A').numLegs //
              (mapTensorLoc some A').loc j = y}) →
            Fin ((mapTensorLoc some A').dim j.1)) →
            ((i : {i : Fin A.numLegs // A.loc i = y}) → Fin (A.dim i.1)) → ZMod 2) :=
        fun y b a => match y with
        | none => Mnone (fun k => Fin.cast (by rfl) (a ⟨k.1, k.2⟩))
        | some v =>
          if ∀ j : {j : Fin (mapTensorLoc some A').numLegs //
              (mapTensorLoc some A').loc j = some v},
              (b j).val = (a ⟨(eS j.1).1, by
                have hj := j.2
                dsimp [mapTensorLoc, A'] at hj
                rw [← Option.some_get (eS j.1).2]
                exact congrArg some (Option.some.inj hj)⟩).val
          then 1 else 0
      let suppA : Finset (Option V) := insert none (Finset.univ.image A.loc)
      let suppAV : Finset V := suppA.preimage some (fun _ _ _ _ h => Option.some.inj h)
      refine ⟨suppA,
        fun i => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        fun j => Finset.mem_insert_of_mem (by
          change some (Option.get (A.loc (eS j).1) (eS j).2) ∈ Finset.univ.image A.loc
          rw [Option.some_get]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        MA, fun b => ?_⟩
      have hprod_A : ∀ (b' : (j : Fin (Fintype.card Isome)) → Fin (A.dim (eS j).1))
          (aS : (j : Fin (Fintype.card Isome)) → Fin (A.dim (eS j).1))
          (aN : (k : Inone) → Fin (A.dim k.1)),
          (∏ y ∈ suppA, MA y (fun j => b' j.1) (fun i => (splitFunA (aS, aN)) i.1)) =
          Mnone aN * if aS = b' then 1 else 0 := by
        intro b' aS aN
        rw [prod_option_finset suppA, if_pos (Finset.mem_insert_self none _)]
        congr 1
        · dsimp only [MA]
          have harg : (fun k : Inone => Fin.cast (by rfl) (splitFunA (aS, aN) k.1)) = aN := by
            funext k; ext
            dsimp only [splitFunA]
            split
            · next h => exact False.elim (by have hk := k.2.symm.trans h; cases hk)
            · rfl
          exact congrArg Mnone harg
        · by_cases hab : aS = b'
          · subst hab; rw [if_pos rfl]
            refine Finset.prod_eq_one fun v _ => if_pos fun j => ?_
            let jF : Fin (Fintype.card Isome) := j.1
            have hloc_j : A.loc (eS jF).1 = some v := by
              have hj := j.2
              dsimp [mapTensorLoc, A'] at hj
              have h1 := Option.some.inj hj
              exact (Option.some_get (eS jF).2).symm.trans (congrArg some h1)
            dsimp only [splitFunA]
            split
            · next _ =>
              rw [Fin.val_cast]
              exact congrArg (fun x => (aS x).val) (eS.symm_apply_eq.mpr (Subtype.ext rfl)).symm
            · next h' => exact False.elim (by rw [hloc_j] at h'; cases h')
          · rw [if_neg hab]
            have hne : ∃ j₀, aS j₀ ≠ b' j₀ := by
              by_contra h; push Not at h; exact hab (funext h)
            rcases hne with ⟨j₀, hj₀⟩
            let v₀ := Option.get (A.loc (eS j₀).1) (eS j₀).2
            have hv₀ : v₀ ∈ suppAV := by
              refine Finset.mem_preimage.mpr (Finset.mem_insert_of_mem ?_)
              dsimp only [v₀]
              rw [Option.some_get]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            refine Finset.prod_eq_zero hv₀ (if_neg ?_)
            intro h
            have hloc_j₀ : A.loc (eS j₀).1 = some v₀ := (Option.some_get (eS j₀).2).symm
            have hh := h ⟨j₀, rfl⟩
            dsimp only at hh
            apply hj₀
            ext
            have hs : (splitFunA (aS, aN) (eS j₀).1).val = (aS j₀).val := by
              dsimp only [splitFunA]
              split
              · next h' =>
                have hsub : (⟨(eS j₀).1, by simp [h']⟩ : Isome) = eS j₀ := Subtype.ext rfl
                change (Fin.cast _ (aS (eS.symm ⟨(eS j₀).1, by simp [h']⟩))).val = (aS j₀).val
                rw [Fin.val_cast, hsub, eS.symm_apply_apply]
              · next h' => exact False.elim (by rw [hloc_j₀] at h'; cases h')
            exact hs.symm.trans hh.symm
      let b' : (j : Fin (Fintype.card Isome)) → Fin (A.dim (eS j).1) := fun j => b j
      change A'entry b' =
        ∑ a, A.entry a * ∏ y ∈ suppA, MA y (fun j => b j.1) (fun i => a i.1)
      have hA_sum : (∑ a, A.entry a * ∏ y ∈ suppA, MA y (fun j => b j.1) (fun i => a i.1)) =
          ∑ p : ((j : Fin (Fintype.card Isome)) → Fin (A.dim (eS j).1)) ×
            ((k : Inone) → Fin (A.dim k.1)),
            A.entry (splitFunA p) *
              ∏ y ∈ suppA, MA y (fun j => b j.1) (fun i => (splitFunA p) i.1) :=
        (Fintype.sum_equiv eqSplitA.symm _ _ fun _ => rfl).symm
      rw [hA_sum, Fintype.sum_prod_type, Finset.sum_comm]
      have hb_eq : ∀ (p₁ : (j : Fin (Fintype.card Isome)) → Fin (A.dim (eS j).1))
          (p₂ : (k : Inone) → Fin (A.dim k.1)),
          (∏ y ∈ suppA, MA y (fun j => b j.1) (fun i => (splitFunA (p₁, p₂)) i.1)) =
          Mnone p₂ * if p₁ = b' then 1 else 0 := fun p₁ p₂ => by
        simpa [b'] using hprod_A b' p₁ p₂
      simp_rw [hb_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp [A'entry]
    have hres_img : IsLocalImage (tensorProd A' T) res := by
      let eqA'T := appendIndexEquiv A' T
      let MV : (v : V) → ((j : {j : Fin res.numLegs // res.loc j = v}) → Fin (res.dim j.1)) →
          ((i : {i : Fin (tensorProd A' T).numLegs // (tensorProd A' T).loc i = v}) →
            Fin ((tensorProd A' T).dim i.1)) → ZMod 2 :=
        fun v bv a =>
          Msome v bv
            (fun j => ⟨(a ⟨Fin.castAdd T.numLegs j.1, by
                simpa [tensorProd, Fin.append_left, A'] using j.2⟩).val, by
              simpa [tensorProd, Fin.append_left, A'] using
                (a ⟨Fin.castAdd T.numLegs j.1, by
                  simpa [tensorProd, Fin.append_left, A'] using j.2⟩).isLt⟩)
            (fun i => ⟨(a ⟨Fin.natAdd A'.numLegs i.1, by
                simpa [tensorProd, Fin.append_right] using i.2⟩).val, by
              simpa [tensorProd, Fin.append_right] using
                (a ⟨Fin.natAdd A'.numLegs i.1, by
                  simpa [tensorProd, Fin.append_right] using i.2⟩).isLt⟩)
      refine ⟨suppV, fun i => ?_, fun j => Finset.mem_preimage.mpr (hs_out j), MV, fun b => ?_⟩
      · refine Fin.addCases (fun j => ?_) (fun i => ?_) i
        · refine Finset.mem_preimage.mpr ?_
          change some (Fin.append A'.loc T.loc (Fin.castAdd T.numLegs j)) ∈ supp
          rw [Fin.append_left]
          dsimp only [A']
          rw [Option.some_get]
          simpa [AT, tensorProd, Fin.append_left] using
            hs_in (Fin.castAdd (mapTensorLoc some T).numLegs (eS j).1)
        · refine Finset.mem_preimage.mpr ?_
          simpa [AT, tensorProd, Fin.append_right, mapTensorLoc] using
            hs_in (Fin.natAdd A.numLegs i)
      · have hres_sum : (∑ a, (tensorProd A' T).entry a *
              ∏ v ∈ suppV, MV v (fun j => b j.1) (fun i => a i.1)) =
            ∑ p : ((j : Fin A'.numLegs) → Fin (A'.dim j)) ×
              ((i : Fin T.numLegs) → Fin (T.dim i)),
              (tensorProd A' T).entry (eqA'T.symm p) *
                ∏ v ∈ suppV, MV v (fun j => b j.1) (fun i => (eqA'T.symm p) i.1) :=
          (Fintype.sum_equiv eqA'T.symm _ _ fun _ => rfl).symm
        rw [hres_eq b, hres_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun aS _ => Finset.sum_congr rfl fun aT _ => ?_
        have he : (tensorProd A' T).entry (eqA'T.symm (aS, aT)) = A'entry aS * T.entry aT := by
          change (A'.entry _) * (T.entry _) = _
          congr 1
          · congr 1; funext i; ext; simp [eqA'T, appendIndexEquiv]
          · congr 1; funext j; ext; simp [eqA'T, appendIndexEquiv]
        have hprod_v : (∏ v ∈ suppV, MV v (fun j => b j.1) (fun i => (eqA'T.symm (aS, aT)) i.1)) =
            ∏ v ∈ suppV, Msome v (fun j => b j.1) (fun j => aS j.1) (fun i => aT i.1) := by
          refine Finset.prod_congr rfl fun v _ => ?_
          dsimp only [MV]
          have hf1 : (fun j : {j : Fin (Fintype.card Isome) //
                Option.get (A.loc (eS j).1) (eS j).2 = v} =>
              (⟨((eqA'T.symm (aS, aT)) (Fin.castAdd T.numLegs j.1)).val, by
                simpa [tensorProd, Fin.append_left, A'] using
                  (eqA'T.symm (aS, aT) (Fin.castAdd T.numLegs j.1)).isLt⟩ :
                Fin (A.dim (eS j.1).1))) =
              fun j : {j : Fin (Fintype.card Isome) //
                  Option.get (A.loc (eS j).1) (eS j).2 = v} => aS j.1 := by
            funext j; ext; simp [eqA'T, appendIndexEquiv]
          have hf2 : (fun i : {i : Fin T.numLegs // T.loc i = v} =>
              (⟨((eqA'T.symm (aS, aT)) (Fin.natAdd A'.numLegs i.1)).val, by
                simpa [tensorProd, Fin.append_right] using
                  (eqA'T.symm (aS, aT) (Fin.natAdd A'.numLegs i.1)).isLt⟩ :
                Fin (T.dim i.1))) = fun i : {i : Fin T.numLegs // T.loc i = v} => aT i.1 := by
            funext i; ext; simp [eqA'T, appendIndexEquiv]
          exact congrArg₂ (Msome v fun j => b j.1) hf1 hf2
        rw [he, hprod_v]
    have hle1 : P res ≤ P (tensorProd A' T) := hP.localImage_le _ _ hres_img
    rw [hP.tensorProd_add A' T] at hle1
    have hle2 : P A' ≤ B_raw P A := le_csSup (B_raw_bddAbove hP A) ⟨A', hA_img, rfl⟩
    linarith
  · have h1 : ∀ rA ∈ {r : ℝ | ∃ res, IsLocalImage A (mapTensorLoc some res) ∧ r = P res},
        rA + P T ≤ B_raw P (tensorProd A (mapTensorLoc some T)) := by
      rintro _ ⟨resA, hA, rfl⟩
      refine le_csSup (B_raw_bddAbove hP _) ⟨tensorProd resA T, ?_, (hP.tensorProd_add resA T).symm⟩
      rw [mapTensorLoc_tensorProd]
      exact isLocalImage_tensorProd_cong hA (isLocalImage_refl _)
    exact le_sub_iff_add_le.mp (csSup_le (B_raw_set_nonempty hP A) fun rA hrA =>
      le_sub_iff_add_le.mpr (h1 rA hrA))

noncomputable def bNat {V : Type*} {L : ℕ} (P : PlacedTensor V → ℝ)
    (U : Fin L → PlacedTensor (Option V)) (c : Fin L → ℕ) : ℝ :=
  B_raw P (tensorPow (tensorList U c))

private noncomputable def mWeight {Y : Type*} {L : ℕ}
    (U : Fin L → PlacedTensor Y) (j : Fin L) : ℝ :=
  Real.logb 2 (∏ i : Fin (U j).numLegs, ((U j).dim i : ℝ))

private lemma mWeight_nonneg {Y : Type*} {L : ℕ} (U : Fin L → PlacedTensor Y) (j : Fin L) :
    0 ≤ mWeight U j := by
  apply Real.logb_nonneg (by norm_num)
  have h1 : ∀ i : Fin (U j).numLegs, (1 : ℝ) ≤ ((U j).dim i : ℝ) :=
    fun i => by exact_mod_cast (U j).dim_pos i
  exact Finset.one_le_prod fun i _ => h1 i

private lemma bNat_nonneg {V : Type*} [PseudoMetricSpace V] {L : ℕ} {P : PlacedTensor V → ℝ}
    (hP : ScalePrice V P 1) (U : Fin L → PlacedTensor (Option V)) (c : Fin L → ℕ) :
    0 ≤ bNat P U c :=
  B_raw_nonneg hP _

private lemma bNat_zero {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) : bNat P U 0 = 0 := by
  have hlist : tensorList U 0 = [] := by
    dsimp [tensorList]
    rw [List.flatMap_eq_nil_iff]
    intro j _
    simp
  simp [bNat, hlist, tensorPow, B_raw_scalarOne hP]

private lemma bNat_superadd {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (c₁ c₂ : Fin L → ℕ) :
    bNat P U c₁ + bNat P U c₂ ≤ bNat P U (c₁ + c₂) := by
  have hperm := isLocalImage_tensorPow_perm (tensorList_add_perm U c₁ c₂)
  have happ := (isLocalImage_tensorPow_append (tensorList U c₁) (tensorList U c₂)).1
  have himg := isLocalImage_trans hperm happ
  exact (B_raw_tensorProd_superadd hP _ _).trans (B_raw_mono hP himg)

private lemma bNat_mono {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) {c₁ c₂ : Fin L → ℕ} (h : c₁ ≤ c₂) :
    bNat P U c₁ ≤ bNat P U c₂ := by
  let d : Fin L → ℕ := fun j => c₂ j - c₁ j
  have hc₂ : c₂ = c₁ + d := funext fun j => (Nat.add_sub_cancel' (h j)).symm
  rw [hc₂]
  have h0 : 0 ≤ bNat P U d := bNat_nonneg hP U d
  linarith [bNat_superadd hP U c₁ d]

private lemma bNat_add_single_le {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (c : Fin L → ℕ) (j : Fin L) :
    bNat P U (fun i => c i + if i = j then 1 else 0) ≤ bNat P U c + mWeight U j := by
  let ej : Fin L → ℕ := fun i => if i = j then 1 else 0
  have heq : (fun i => c i + if i = j then 1 else 0) = c + ej := rfl
  rw [heq]
  have happ := (isLocalImage_tensorPow_append (tensorList U c) (tensorList U ej)).2
  have hsing : (tensorList U ej).Perm [U j] := by
    have hz : tensorList U (Function.update ej j 0) = [] := by
      dsimp [tensorList]; rw [List.flatMap_eq_nil_iff]
      intro i _
      by_cases hi : i = j <;> simp [ej, hi]
    simpa [ej, hz] using tensorList_split_single U ej j
  have hU' : IsLocalImage (tensorProd (tensorPow (tensorList U c)) (U j))
      (tensorPow (tensorList U (c + ej))) := by
    have h1 : IsLocalImage (U j) (tensorPow [U j]) := by
      dsimp [tensorPow]
      exact isLocalImage_trans (isLocalImage_scalarOne_tensorProd (U j)).2
        (isLocalImage_tensorProd_comm (scalarOne _) (U j))
    exact isLocalImage_trans (isLocalImage_tensorProd_cong (isLocalImage_refl _)
      (isLocalImage_trans h1 (isLocalImage_tensorPow_perm hsing.symm)))
      (isLocalImage_trans happ (isLocalImage_tensorPow_perm (tensorList_add_perm U c ej).symm))
  exact (B_raw_mono hP hU').trans (B_raw_tensorProd_le hP (tensorPow (tensorList U c)) (U j))

private lemma bNat_add_le {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (c₁ c₂ : Fin L → ℕ) :
    bNat P U (c₁ + c₂) ≤ bNat P U c₁ + ∑ j : Fin L, (c₂ j : ℝ) * mWeight U j := by
  have hind : ∀ (xs : List (Fin L)) (d : Fin L → ℕ), (∀ j, j ∉ xs → d j = 0) →
      bNat P U (c₁ + d) ≤ bNat P U c₁ + ∑ j : Fin L, (d j : ℝ) * mWeight U j := by
    intro xs
    induction xs with
    | nil =>
      intro d hd
      have hd0 : d = 0 := funext fun j => hd j (by simp)
      simp [hd0]
    | cons j xs ih =>
      intro d hd
      have hd_step : ∀ k : ℕ,
          let d' := Function.update d j k
          bNat P U (c₁ + d') ≤ bNat P U c₁ + ∑ i : Fin L, (d' i : ℝ) * mWeight U i := by
        intro k
        induction k with
        | zero =>
          intro d'
          apply ih
          intro i hi
          by_cases hij : i = j
          · subst hij; simp [d']
          · simpa [d', hij] using hd i (by simp [hi, hij])
        | succ k ihk =>
          intro d'
          let dprev := Function.update d j k
          have hstep : c₁ + d' = fun i => (c₁ + dprev) i + if i = j then 1 else 0 := by
            funext i
            by_cases hij : i = j
            · subst hij; simp [d', dprev, add_assoc]
            · simp [d', dprev, hij]
          rw [hstep]
          have hle := bNat_add_single_le hP U (c₁ + dprev) j
          have hsum_d : ∑ i : Fin L, (d' i : ℝ) * mWeight U i =
              ∑ i : Fin L, (dprev i : ℝ) * mWeight U i + mWeight U j := by
            have hdiff : ∀ i : Fin L, (d' i : ℝ) * mWeight U i =
                (dprev i : ℝ) * mWeight U i + if i = j then mWeight U j else 0 := fun i => by
              by_cases hij : i = j
              · subst hij; simp [d', dprev]; ring
              · simp [d', dprev, hij]
            simp_rw [hdiff, Finset.sum_add_distrib]
            simp
          linarith [hle, ihk, hsum_d]
      simpa [Function.update_eq_self] using hd_step (d j)
  exact hind (List.finRange L) c₂ fun j hj => absurd (List.mem_finRange j) hj

private lemma bNat_le_sum {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (c : Fin L → ℕ) :
    bNat P U c ≤ ∑ j : Fin L, (c j : ℝ) * mWeight U j := by
  have h := bNat_add_le hP U 0 c
  simpa [bNat_zero hP U] using h

private lemma bNat_localImage_replace {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) {j₁ j₂ : Fin L} (himg : IsLocalImage (U j₁) (U j₂))
    {c : Fin L → ℕ} (hc : 1 ≤ c j₂) :
    bNat P U c ≤ bNat P U (fun i => (if i = j₂ then c j₂ - 1 else c i) +
      if i = j₁ then 1 else 0) := by
  let c' : Fin L → ℕ := Function.update c j₂ (c j₂ - 1)
  have heq : c = Function.update c j₂ ((c j₂ - 1) + 1) := by
    funext i; by_cases hi : i = j₂
    · subst hi; simp [Nat.sub_add_cancel hc]
    · simp [hi]
  have hp1 : (tensorList U c).Perm (U j₂ :: tensorList U c') := by
    refine (tensorList_split_single U c j₂).trans ?_
    have hrep : List.replicate (c j₂) (U j₂) = U j₂ :: List.replicate (c j₂ - 1) (U j₂) := by
      cases h : c j₂ with
      | zero => omega
      | succ m => simp [List.replicate_succ]
    rw [hrep, List.cons_append]
    refine List.Perm.cons _ ?_
    have hupd : Function.update c' j₂ 0 = Function.update c j₂ 0 := by
      funext i; by_cases hi : i = j₂ <;> simp [c', hi]
    have hp' := tensorList_split_single U c' j₂
    simp only [c', Function.update_self] at hp'
    rw [hupd] at hp'
    exact hp'.symm
  let c'' : Fin L → ℕ := fun i => c' i + if i = j₁ then 1 else 0
  have heq'' : (fun i => (if i = j₂ then c j₂ - 1 else c i) + if i = j₁ then 1 else 0) = c'' := by
    funext i; by_cases hi : i = j₂ <;> simp [c'', c', hi]
  rw [heq'']
  have hp2 : (tensorList U c'').Perm (U j₁ :: tensorList U c') := by
    refine (tensorList_add_perm U c' (fun i => if i = j₁ then 1 else 0)).trans ?_
    have hsing : (tensorList U (fun i => if i = j₁ then 1 else 0)).Perm [U j₁] := by
      have hz : tensorList U (Function.update (fun i => if i = j₁ then 1 else 0) j₁ 0) = [] := by
        dsimp [tensorList]; rw [List.flatMap_eq_nil_iff]
        intro i _; by_cases hi : i = j₁ <;> simp [hi]
      simpa [hz] using tensorList_split_single U (fun i => if i = j₁ then 1 else 0) j₁
    exact (List.Perm.append (List.Perm.refl _) hsing).trans
      (List.perm_append_comm.trans (List.Perm.refl _))
  have himg' : IsLocalImage (tensorPow (tensorList U c'')) (tensorPow (tensorList U c)) :=
    isLocalImage_trans (isLocalImage_tensorPow_perm hp2)
      (isLocalImage_trans (isLocalImage_tensorProd_cong himg (isLocalImage_refl _))
        (isLocalImage_tensorPow_perm hp1.symm))
  exact B_raw_mono hP himg'

private lemma bNat_mapTensorLoc_some {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) {j : Fin L} {T : PlacedTensor V}
    (hU : U j = mapTensorLoc some T) (c : Fin L → ℕ) (k : ℕ) :
    bNat P U (fun i => c i + if i = j then k else 0) = bNat P U c + (k : ℝ) * P T := by
  induction k with
  | zero => simp
  | succ k ih =>
    let ck : Fin L → ℕ := fun i => c i + if i = j then k else 0
    have hc1 : (fun i => c i + if i = j then k + 1 else 0) =
        fun i => ck i + if i = j then 1 else 0 := by
      funext i; by_cases hi : i = j <;> simp [ck, hi]; omega
    rw [hc1]
    have hperm : (tensorList U (fun i => ck i + if i = j then 1 else 0)).Perm
        (tensorList U ck ++ [U j]) := by
      refine (tensorList_add_perm U ck (fun i => if i = j then 1 else 0)).trans ?_
      refine List.Perm.append (List.Perm.refl _) ?_
      have hz : tensorList U (Function.update (fun i => if i = j then 1 else 0) j 0) = [] := by
        dsimp [tensorList]; rw [List.flatMap_eq_nil_iff]
        intro i _; by_cases hi : i = j <;> simp [hi]
      simpa [hz] using tensorList_split_single U (fun i => if i = j then 1 else 0) j
    have h1 := (isLocalImage_tensorPow_append (tensorList U ck) [U j]).1
    have h2 := (isLocalImage_tensorPow_append (tensorList U ck) [U j]).2
    have hU1 : IsLocalImage (tensorPow [U j]) (U j) := by
      dsimp [tensorPow]
      exact isLocalImage_trans (isLocalImage_tensorProd_comm (U j) (scalarOne _))
        (isLocalImage_scalarOne_tensorProd (U j)).1
    have hU2 : IsLocalImage (U j) (tensorPow [U j]) := by
      dsimp [tensorPow]
      exact isLocalImage_trans (isLocalImage_scalarOne_tensorProd (U j)).2
        (isLocalImage_tensorProd_comm (scalarOne _) (U j))
    have himg1 : IsLocalImage (tensorProd (tensorPow (tensorList U ck)) (U j))
        (tensorPow (tensorList U (fun i => ck i + if i = j then 1 else 0))) :=
      isLocalImage_trans (isLocalImage_tensorProd_cong (isLocalImage_refl _) hU2)
        (isLocalImage_trans h2 (isLocalImage_tensorPow_perm hperm.symm))
    have himg2 : IsLocalImage (tensorPow (tensorList U (fun i => ck i + if i = j then 1 else 0)))
        (tensorProd (tensorPow (tensorList U ck)) (U j)) :=
      isLocalImage_trans (isLocalImage_tensorPow_perm hperm)
        (isLocalImage_trans h1 (isLocalImage_tensorProd_cong (isLocalImage_refl _) hU1))
    have heq : bNat P U (fun i => ck i + if i = j then 1 else 0) =
        B_raw P (tensorProd (tensorPow (tensorList U ck)) (mapTensorLoc some T)) := by
      rw [← hU]
      exact le_antisymm (B_raw_mono hP himg1) (B_raw_mono hP himg2)
    rw [heq, B_raw_mapTensorLoc_some hP _ T]
    change bNat P U ck + P T = bNat P U c + ((k + 1 : ℕ) : ℝ) * P T
    rw [ih]
    push_cast
    ring

noncomputable def bInf {V : Type*} {L : ℕ} (P : PlacedTensor V → ℝ)
    (U : Fin L → PlacedTensor (Option V)) (c : Fin L → ℕ) : ℝ :=
  ⨆ n : {n : ℕ // 1 ≤ n}, bNat P U (n.1 • c) / (n.1 : ℝ)

private lemma bInf_bddAbove {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (c : Fin L → ℕ) :
    BddAbove (Set.range fun n : {n : ℕ // 1 ≤ n} => bNat P U (n.1 • c) / (n.1 : ℝ)) := by
  refine ⟨∑ j : Fin L, (c j : ℝ) * mWeight U j, ?_⟩
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ hn_pos]
  have h := bNat_le_sum hP U (n • c)
  have hsum : ∑ j : Fin L, ((n • c) j : ℝ) * mWeight U j =
      (∑ j : Fin L, (c j : ℝ) * mWeight U j) * (n : ℝ) := by
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  exact h.trans_eq hsum

private lemma bInf_nonneg {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (c : Fin L → ℕ) : 0 ≤ bInf P U c := by
  have h1 := le_ciSup (bInf_bddAbove hP U c) ⟨1, le_rfl⟩
  have h0 : 0 ≤ bNat P U ((1 : ℕ) • c) / ((1 : ℕ) : ℝ) :=
    div_nonneg (bNat_nonneg hP U _) (by norm_num)
  exact h0.trans h1

private lemma bNat_le_bInf {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (c : Fin L → ℕ) : bNat P U c ≤ bInf P U c := by
  have h1 := le_ciSup (bInf_bddAbove hP U c) ⟨1, le_rfl⟩
  have h0 : bNat P U c = bNat P U ((1 : ℕ) • c) / ((1 : ℕ) : ℝ) := by simp [one_smul]
  exact h0.trans_le h1

private lemma bInf_le_sum {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (c : Fin L → ℕ) :
    bInf P U c ≤ ∑ j : Fin L, (c j : ℝ) * mWeight U j := by
  refine ciSup_le ?_
  rintro ⟨n, hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ hn_pos]
  have h := bNat_le_sum hP U (n • c)
  have hsum : ∑ j : Fin L, ((n • c) j : ℝ) * mWeight U j =
      (∑ j : Fin L, (c j : ℝ) * mWeight U j) * (n : ℝ) := by
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  exact h.trans_eq hsum

private lemma bInf_mono {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) {c₁ c₂ : Fin L → ℕ} (h : c₁ ≤ c₂) :
    bInf P U c₁ ≤ bInf P U c₂ := by
  refine ciSup_le ?_
  rintro ⟨n, hn⟩
  have hsm : n • c₁ ≤ n • c₂ := fun j => Nat.mul_le_mul_left n (h j)
  exact (div_le_div_of_nonneg_right (bNat_mono hP U hsm) (Nat.cast_nonneg n)).trans
    (le_ciSup (bInf_bddAbove hP U c₂) ⟨n, hn⟩)

private lemma bNat_mul_superadd {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (c : Fin L → ℕ) (M : ℕ) :
    (M : ℝ) * bNat P U c ≤ bNat P U (M • c) := by
  induction M with
  | zero => simp [bNat_zero hP U]
  | succ M ih =>
    have heq : (M + 1) • c = M • c + c := by funext j; simp [add_mul]
    rw [heq]
    have hsup := bNat_superadd hP U (M • c) c
    push_cast
    linarith

private lemma bInf_nsmul {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (k : ℕ) (hk : 1 ≤ k) (c : Fin L → ℕ) :
    bInf P U (k • c) = (k : ℝ) * bInf P U c := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine le_antisymm ?_ ?_
  · refine ciSup_le ?_
    rintro ⟨m, hm⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hmk : 1 ≤ m * k := Nat.mul_pos hm hk
    have hsup := le_ciSup (bInf_bddAbove hP U c) ⟨m * k, hmk⟩
    have hsm : m • (k • c) = (m * k) • c := by funext j; simp [mul_assoc]
    rw [hsm]
    have heq : bNat P U ((m * k) • c) / (m : ℝ) =
        (k : ℝ) * (bNat P U ((m * k) • c) / ((m * k : ℕ) : ℝ)) := by
      push_cast; field_simp [hm_pos.ne', hk_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hsup hk_pos.le
  · rw [← le_div_iff₀' hk_pos]
    refine ciSup_le ?_
    rintro ⟨n, hn⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let B := max (bInf P U (k • c)) 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨M, hM⟩ := exists_nat_gt (B / (n * ε))
    have hM1 : 1 ≤ M := by
      have : (0 : ℝ) < M := lt_trans (by positivity) hM
      exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast (by positivity : (0 : ℝ) < M))
    let q := (M * n) / k + 1
    have hq1 : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le _)
    have hle_mul : M * n ≤ q * k := by
      have hdiv := (Nat.div_add_mod (M * n) k).symm
      have hmod := Nat.mod_lt (M * n) hk
      dsimp [q]
      rw [add_mul, one_mul, mul_comm ((M * n) / k) k]
      refine Nat.le_of_lt ?_
      calc M * n = k * ((M * n) / k) + (M * n) % k := hdiv
        _ < k * ((M * n) / k) + k := Nat.add_lt_add_left hmod _
    have hmul_le : q * k ≤ M * n + k := by
      dsimp [q]
      rw [add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self (M * n) k) k
    have h1 : (M : ℝ) * bNat P U (n • c) ≤ bNat P U ((M * n) • c) := by
      have heq : M • (n • c) = (M * n) • c := by funext j; simp [mul_assoc]
      rw [← heq]
      exact bNat_mul_superadd hP U (n • c) M
    have h2 : bNat P U ((M * n) • c) ≤ bNat P U (q • (k • c)) := by
      refine bNat_mono hP U fun j => ?_
      change (M * n) * c j ≤ q * (k * c j)
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hle_mul
    have h3 : bNat P U (q • (k • c)) ≤ (q : ℝ) * bInf P U (k • c) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      rw [← div_le_iff₀' hq_pos]
      exact le_ciSup (bInf_bddAbove hP U (k • c)) ⟨q, hq1⟩
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM1
    have hMn_pos : (0 : ℝ) < (M : ℝ) * (n : ℝ) := mul_pos hM' hn_pos
    have h4 : (M : ℝ) * bNat P U (n • c) / ((M : ℝ) * (n : ℝ)) = bNat P U (n • c) / (n : ℝ) :=
      by field_simp [hM'.ne', hn_pos.ne']
    have h5 : (q : ℝ) * bInf P U (k • c) / ((M : ℝ) * (n : ℝ)) ≤
        bInf P U (k • c) / (k : ℝ) + ε := by
      have hq_r : (q : ℝ) * (k : ℝ) ≤ (M : ℝ) * (n : ℝ) + (k : ℝ) := by exact_mod_cast hmul_le
      have hdiv : (q : ℝ) / ((M : ℝ) * (n : ℝ)) ≤ 1 / (k : ℝ) + 1 / ((M : ℝ) * (n : ℝ)) := by
        rw [div_le_iff₀ hMn_pos]
        calc (q : ℝ) ≤ ((M : ℝ) * (n : ℝ) + (k : ℝ)) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr hq_r
          _ = (1 / (k : ℝ) + 1 / ((M : ℝ) * (n : ℝ))) * ((M : ℝ) * (n : ℝ)) := by
                field_simp [hk_pos.ne', hn_pos.ne', hM'.ne']
      have hB_nn := bInf_nonneg hP U (k • c)
      calc (q : ℝ) * bInf P U (k • c) / ((M : ℝ) * (n : ℝ))
        _ = ((q : ℝ) / ((M : ℝ) * (n : ℝ))) * bInf P U (k • c) := by ring
        _ ≤ (1 / (k : ℝ) + 1 / ((M : ℝ) * (n : ℝ))) * bInf P U (k • c) :=
              mul_le_mul_of_nonneg_right hdiv hB_nn
        _ = bInf P U (k • c) / (k : ℝ) + bInf P U (k • c) / ((M : ℝ) * (n : ℝ)) := by ring
        _ ≤ bInf P U (k • c) / (k : ℝ) + B / ((M : ℝ) * (n : ℝ)) := by
              gcongr; exact le_max_left _ _
        _ ≤ bInf P U (k • c) / (k : ℝ) + ε := by
              gcongr
              rw [div_le_iff₀ hMn_pos]
              rw [div_lt_iff₀ (mul_pos hn_pos hε)] at hM
              nlinarith
    have hcomb := div_le_div_of_nonneg_right (h1.trans (h2.trans h3)) hMn_pos.le
    rw [h4] at hcomb
    linarith [hcomb, h5]

private lemma bInf_superadd {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (c₁ c₂ : Fin L → ℕ) :
    bInf P U c₁ + bInf P U c₂ ≤ bInf P U (c₁ + c₂) := by
  have h1 : ∀ n₂ : {n : ℕ // 1 ≤ n},
      bInf P U c₁ + bNat P U (n₂.1 • c₂) / (n₂.1 : ℝ) ≤ bInf P U (c₁ + c₂) := by
    rintro ⟨n₂, hn₂⟩
    refine le_sub_iff_add_le.mp (ciSup_le ?_)
    rintro ⟨n₁, hn₁⟩
    refine le_sub_iff_add_le.mpr ?_
    have hn12 : 1 ≤ n₁ * n₂ := Nat.mul_pos hn₁ hn₂
    have hn1_pos : (0 : ℝ) < n₁ := by exact_mod_cast hn₁
    have hn2_pos : (0 : ℝ) < n₂ := by exact_mod_cast hn₂
    have hm1 : (n₂ : ℝ) * bNat P U (n₁ • c₁) ≤ bNat P U ((n₁ * n₂) • c₁) := by
      have heq : n₂ • (n₁ • c₁) = (n₁ * n₂) • c₁ := by funext j; dsimp; ring
      rw [← heq]; exact bNat_mul_superadd hP U (n₁ • c₁) n₂
    have hm2 : (n₁ : ℝ) * bNat P U (n₂ • c₂) ≤ bNat P U ((n₁ * n₂) • c₂) := by
      have heq : n₁ • (n₂ • c₂) = (n₁ * n₂) • c₂ := by funext j; simp [mul_assoc]
      rw [← heq]; exact bNat_mul_superadd hP U (n₂ • c₂) n₁
    have hsup := bNat_superadd hP U ((n₁ * n₂) • c₁) ((n₁ * n₂) • c₂)
    have hsm_add : (n₁ * n₂) • c₁ + (n₁ * n₂) • c₂ = (n₁ * n₂) • (c₁ + c₂) := by
      funext j; simp [mul_add]
    rw [hsm_add] at hsup
    have hdiv : bNat P U (n₁ • c₁) / (n₁ : ℝ) + bNat P U (n₂ • c₂) / (n₂ : ℝ) ≤
        bNat P U ((n₁ * n₂) • (c₁ + c₂)) / ((n₁ * n₂ : ℕ) : ℝ) := by
      have hmul := add_le_add hm1 hm2
      have hcomb := (mul_le_mul_of_nonneg_right (hmul.trans hsup)
        (by positivity : 0 ≤ 1 / ((n₁ : ℝ) * (n₂ : ℝ))))
      calc bNat P U (n₁ • c₁) / (n₁ : ℝ) + bNat P U (n₂ • c₂) / (n₂ : ℝ)
        _ = ((n₂ : ℝ) * bNat P U (n₁ • c₁) + (n₁ : ℝ) * bNat P U (n₂ • c₂)) *
              (1 / ((n₁ : ℝ) * (n₂ : ℝ))) := by field_simp [hn1_pos.ne', hn2_pos.ne']
        _ ≤ bNat P U ((n₁ * n₂) • (c₁ + c₂)) * (1 / ((n₁ : ℝ) * (n₂ : ℝ))) := hcomb
        _ = bNat P U ((n₁ * n₂) • (c₁ + c₂)) / ((n₁ * n₂ : ℕ) : ℝ) := by push_cast; ring
    exact hdiv.trans (le_ciSup (bInf_bddAbove hP U (c₁ + c₂)) ⟨n₁ * n₂, hn12⟩)
  rw [add_comm]
  refine le_sub_iff_add_le.mp (ciSup_le fun n₂ => ?_)
  refine le_sub_iff_add_le.mpr ?_
  rw [add_comm]
  exact h1 n₂

private lemma bInf_add_le {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (c₁ c₂ : Fin L → ℕ) :
    bInf P U (c₁ + c₂) ≤ bInf P U c₁ + ∑ j : Fin L, (c₂ j : ℝ) * mWeight U j := by
  refine ciSup_le ?_
  rintro ⟨n, hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsm : n • (c₁ + c₂) = n • c₁ + n • c₂ := by funext j; simp [mul_add]
  rw [hsm]
  have h := bNat_add_le hP U (n • c₁) (n • c₂)
  have hsum : ∑ j : Fin L, ((n • c₂) j : ℝ) * mWeight U j =
      (n : ℝ) * ∑ j : Fin L, (c₂ j : ℝ) * mWeight U j := by
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum] at h
  have h1 := le_ciSup (bInf_bddAbove hP U c₁) ⟨n, hn⟩
  rw [div_le_iff₀ hn_pos] at h1
  calc bNat P U (n • c₁ + n • c₂) / (n : ℝ)
    _ ≤ (bNat P U (n • c₁) + (n : ℝ) * ∑ j : Fin L, (c₂ j : ℝ) * mWeight U j) / (n : ℝ) :=
          div_le_div_of_nonneg_right h hn_pos.le
    _ = bNat P U (n • c₁) / (n : ℝ) + ∑ j : Fin L, (c₂ j : ℝ) * mWeight U j := by
          field_simp [hn_pos.ne']
    _ ≤ bInf P U c₁ + ∑ j : Fin L, (c₂ j : ℝ) * mWeight U j := by
          gcongr
          rw [div_le_iff₀ hn_pos]
          exact h1

private lemma bInf_mapTensorLoc_some {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) {j : Fin L} {T : PlacedTensor V}
    (hU : U j = mapTensorLoc some T) (c : Fin L → ℕ) (k : ℕ) :
    bInf P U (fun i => c i + if i = j then k else 0) = bInf P U c + (k : ℝ) * P T := by
  have heq : ∀ n : {n : ℕ // 1 ≤ n},
      bNat P U (n.1 • fun i => c i + if i = j then k else 0) / (n.1 : ℝ) =
      bNat P U (n.1 • c) / (n.1 : ℝ) + (k : ℝ) * P T := by
    rintro ⟨n, hn⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsm : (n • fun i => c i + if i = j then k else 0) =
        fun i => (n • c) i + if i = j then n * k else 0 := by
      funext i; by_cases hi : i = j <;> simp [hi, mul_add]
    rw [hsm, bNat_mapTensorLoc_some hP U hU]
    push_cast
    field_simp [hn_pos.ne']
  dsimp only [bInf]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun n => ?_
    rw [heq n]
    gcongr
    exact le_ciSup (bInf_bddAbove hP U c) n
  · refine le_sub_iff_add_le.mp (ciSup_le fun n => ?_)
    refine le_sub_iff_add_le.mpr ?_
    rw [← heq n]
    exact le_ciSup (bInf_bddAbove hP U _) n

private noncomputable def bReal {V : Type*} {L : ℕ} (P : PlacedTensor V → ℝ)
    (U : Fin L → PlacedTensor (Option V)) (y : Fin L → ℝ) : ℝ :=
  ⨆ n : ℕ, bInf P U (fun j => Nat.floor (2 ^ n * max (y j) 0)) / (2 ^ n : ℝ)

private lemma bReal_seq_mono {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (y : Fin L → ℝ) :
    Monotone (fun n : ℕ => bInf P U (fun j => Nat.floor (2 ^ n * max (y j) 0)) / (2 ^ n : ℝ)) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hle : 2 • (fun j => Nat.floor ((2 : ℝ) ^ n * max (y j) 0)) ≤
      fun j => Nat.floor ((2 : ℝ) ^ (n + 1) * max (y j) 0) := by
    intro j
    rw [Pi.smul_apply, smul_eq_mul, pow_succ']
    refine Nat.le_floor ?_
    push_cast
    have hfl := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ n * max (y j) 0)
    nlinarith
  have hmon := bInf_mono hP U hle
  rw [bInf_nsmul hP U 2 (by norm_num)] at hmon
  norm_num at hmon
  rw [pow_succ'] at hmon
  rw [pow_succ']
  calc bInf P U (fun j => ⌊(2 : ℝ) ^ n * max (y j) 0⌋₊) / (2 : ℝ) ^ n
    _ = (2 * bInf P U (fun j => ⌊(2 : ℝ) ^ n * max (y j) 0⌋₊)) / (2 * (2 : ℝ) ^ n) := by
          rw [mul_div_mul_left _ _ two_ne_zero]
    _ ≤ bInf P U (fun j => ⌊2 * (2 : ℝ) ^ n * max (y j) 0⌋₊) / (2 * (2 : ℝ) ^ n) :=
          div_le_div_of_nonneg_right hmon (by positivity)

private lemma bReal_seq_bddAbove {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (y : Fin L → ℝ) :
    BddAbove (Set.range fun n : ℕ =>
      bInf P U (fun j => Nat.floor (2 ^ n * max (y j) 0)) / (2 ^ n : ℝ)) := by
  refine ⟨∑ j : Fin L, max (y j) 0 * mWeight U j, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ h2n]
  have hle := bInf_le_sum hP U (fun j => Nat.floor (2 ^ n * max (y j) 0))
  refine hle.trans ?_
  calc ∑ j : Fin L, (⌊(2 : ℝ) ^ n * max (y j) 0⌋₊ : ℝ) * mWeight U j
    _ ≤ ∑ j : Fin L, ((2 : ℝ) ^ n * max (y j) 0) * mWeight U j := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
            (Nat.floor_le (by positivity)) (mWeight_nonneg U j)
    _ = (∑ j : Fin L, max (y j) 0 * mWeight U j) * (2 : ℝ) ^ n := by
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring

private lemma bReal_tendsto {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (y : Fin L → ℝ) :
    Filter.Tendsto
      (fun n : ℕ => bInf P U (fun j => Nat.floor (2 ^ n * max (y j) 0)) / (2 ^ n : ℝ))
      Filter.atTop (nhds (bReal P U y)) :=
  tendsto_atTop_ciSup (bReal_seq_mono hP U y) (bReal_seq_bddAbove hP U y)

private lemma bReal_nonneg {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (y : Fin L → ℝ) : 0 ≤ bReal P U y := by
  have h0 := le_ciSup (bReal_seq_bddAbove hP U y) 0
  have hnn : 0 ≤ bInf P U (fun j => Nat.floor ((2 : ℝ) ^ 0 * max (y j) 0)) / (2 : ℝ) ^ 0 :=
    div_nonneg (bInf_nonneg hP U _) (by positivity)
  exact hnn.trans h0

private lemma bReal_le_sum {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (y : Fin L → ℝ) :
    bReal P U y ≤ ∑ j : Fin L, max (y j) 0 * mWeight U j := by
  refine ciSup_le ?_
  rintro n
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ h2n]
  refine (bInf_le_sum hP U _).trans ?_
  calc ∑ j : Fin L, (⌊(2 : ℝ) ^ n * max (y j) 0⌋₊ : ℝ) * mWeight U j
    _ ≤ ∑ j : Fin L, ((2 : ℝ) ^ n * max (y j) 0) * mWeight U j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
            (Nat.floor_le (by positivity)) (mWeight_nonneg U j)
    _ = (∑ j : Fin L, max (y j) 0 * mWeight U j) * (2 : ℝ) ^ n := by
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring

private lemma bReal_zero {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) : bReal P U 0 = 0 := by
  have h := bReal_le_sum hP U 0
  simp only [Pi.zero_apply, max_self, zero_mul, Finset.sum_const_zero] at h
  exact le_antisymm h (bReal_nonneg hP U 0)

private lemma bReal_of_nat {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (c : Fin L → ℕ) :
    bReal P U (fun j => (c j : ℝ)) = bInf P U c := by
  have hconst : ∀ n : ℕ,
      bInf P U (fun j => Nat.floor ((2 : ℝ) ^ n * max (c j : ℝ) 0)) / (2 ^ n : ℝ) =
      bInf P U c := fun n => by
    have hfl : (fun j => Nat.floor ((2 : ℝ) ^ n * max (c j : ℝ) 0)) = (2 ^ n) • c := by
      funext j
      rw [max_eq_left (Nat.cast_nonneg _), Pi.smul_apply, smul_eq_mul]
      have h2 : (((2 ^ n * c j : ℕ) : ℝ)) = (2 : ℝ) ^ n * (c j : ℝ) := by push_cast; rfl
      rw [← h2, Nat.floor_natCast]
    rw [hfl, bInf_nsmul hP U (2 ^ n) (Nat.two_pow_pos n)]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    push_cast; field_simp [h2n]
  exact tendsto_nhds_unique (bReal_tendsto hP U _)
    (tendsto_const_nhds.congr fun n => (hconst n).symm)

private lemma bReal_superadd {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) {y₁ y₂ : Fin L → ℝ}
    (hy₁ : ∀ j, 0 ≤ y₁ j) (hy₂ : ∀ j, 0 ≤ y₂ j) :
    bReal P U y₁ + bReal P U y₂ ≤ bReal P U (y₁ + y₂) := by
  refine le_of_tendsto_of_tendsto ((bReal_tendsto hP U y₁).add (bReal_tendsto hP U y₂))
    (bReal_tendsto hP U (y₁ + y₂)) (Filter.Eventually.of_forall fun n => ?_)
  dsimp only
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ h2n.le
  have hle : (fun j => ⌊(2 : ℝ) ^ n * max (y₁ j) 0⌋₊) +
      (fun j => ⌊(2 : ℝ) ^ n * max (y₂ j) 0⌋₊) ≤
      fun j => ⌊(2 : ℝ) ^ n * max ((y₁ + y₂) j) 0⌋₊ := fun j => by
    simp only [Pi.add_apply, max_eq_left (hy₁ j), max_eq_left (hy₂ j),
      max_eq_left (add_nonneg (hy₁ j) (hy₂ j)), mul_add]
    have hfl1 := Nat.floor_le (mul_nonneg h2n.le (hy₁ j))
    have hfl2 := Nat.floor_le (mul_nonneg h2n.le (hy₂ j))
    exact Nat.le_floor (by push_cast; linarith)
  exact (bInf_superadd hP U _ _).trans (bInf_mono hP U hle)

private lemma bReal_add_le {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) {y₁ y₂ : Fin L → ℝ}
    (hy₁ : ∀ j, 0 ≤ y₁ j) (hy₂ : ∀ j, 0 ≤ y₂ j) :
    bReal P U (y₁ + y₂) ≤ bReal P U y₁ + ∑ j : Fin L, y₂ j * mWeight U j := by
  have hlim : Filter.Tendsto (fun n : ℕ =>
      bInf P U (fun j => ⌊(2 : ℝ) ^ n * max (y₁ j) 0⌋₊) / (2 : ℝ) ^ n +
        ∑ j : Fin L, ((⌊(2 : ℝ) ^ n * y₂ j⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n * mWeight U j)
      Filter.atTop (nhds (bReal P U y₁ + ∑ j : Fin L, y₂ j * mWeight U j)) := by
    refine (bReal_tendsto hP U y₁).add (tendsto_finsetSum Finset.univ fun j _ => ?_)
    have hrat : Filter.Tendsto (fun n : ℕ =>
        ((⌊(2 : ℝ) ^ n * y₂ j⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds (y₂ j)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      have h2n_lt : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      have hN0 : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
      have hinv : 1 / (2 : ℝ) ^ n < ε := by
        rw [div_lt_iff₀ h2n]; rw [div_lt_iff₀ hε] at hN0; nlinarith [h2n_lt]
      have hfl1 := Nat.floor_le (mul_nonneg h2n.le (hy₂ j))
      have hfl2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * y₂ j)
      push_cast
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : y₂ j < ((⌊(2 : ℝ) ^ n * y₂ j⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n :=
          (lt_div_iff₀ h2n).mpr (by linarith)
        linarith
      · have : ((⌊(2 : ℝ) ^ n * y₂ j⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n ≤ y₂ j + 1 / (2 : ℝ) ^ n := by
          rw [div_le_iff₀ h2n]; field_simp [h2n.ne']; linarith
        linarith
    exact hrat.mul_const (mWeight U j)
  refine le_of_tendsto_of_tendsto (bReal_tendsto hP U (y₁ + y₂)) hlim
    (Filter.Eventually.of_forall fun n => ?_)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  let c₁ := fun j => Nat.floor ((2 : ℝ) ^ n * max (y₁ j) 0)
  let c₂ := fun j => Nat.floor ((2 : ℝ) ^ n * y₂ j) + 1
  have hle : (fun j => Nat.floor ((2 : ℝ) ^ n * max ((y₁ + y₂) j) 0)) ≤ c₁ + c₂ := by
    intro j
    dsimp only
    rw [Pi.add_apply, max_eq_left (add_nonneg (hy₁ j) (hy₂ j))]
    have hlt1 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * y₁ j)
    have hlt2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * y₂ j)
    by_contra hlt
    push Not at hlt
    have hle_r : ((c₁ j + c₂ j + 1 : ℕ) : ℝ) ≤ (Nat.floor ((2 : ℝ) ^ n * (y₁ j + y₂ j)) : ℝ) :=
      Nat.cast_le.mpr hlt
    have hfl := Nat.floor_le (mul_nonneg h2n.le (add_nonneg (hy₁ j) (hy₂ j)))
    simp only [c₁, c₂, max_eq_left (hy₁ j)] at hle_r
    push_cast at hle_r
    linarith
  have hm := (bInf_mono hP U hle).trans (bInf_add_le hP U c₁ c₂)
  have hdiv := div_le_div_of_nonneg_right hm h2n.le
  rw [add_div] at hdiv
  refine hdiv.trans_eq ?_
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_right_comm]

private lemma bReal_mono {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) {y₁ y₂ : Fin L → ℝ} (h : ∀ j, y₁ j ≤ y₂ j) :
    bReal P U y₁ ≤ bReal P U y₂ := by
  refine le_of_tendsto_of_tendsto (bReal_tendsto hP U y₁) (bReal_tendsto hP U y₂)
    (Filter.Eventually.of_forall fun n => ?_)
  refine div_le_div_of_nonneg_right (bInf_mono hP U fun j => ?_) (by positivity)
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left (max_le_max (h j) le_rfl) (by positivity))

private lemma bReal_smul_ge {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) {c : ℝ} (hc : 0 < c) (y : Fin L → ℝ) :
    c * bReal P U y ≤ bReal P U (c • y) := by
  let p : Fin L → ℝ := fun j => max (y j) 0
  have hp : ∀ j, 0 ≤ p j := fun j => le_max_right _ _
  have hcp : (fun j => max ((c • y) j) 0) = fun j => c * p j := by
    funext j; dsimp only [p]; rw [Pi.smul_apply, smul_eq_mul]
    calc max (c * y j) 0 = max (c * y j) (c * 0) := by rw [mul_zero]
      _ = c * max (y j) 0 := (mul_max_of_nonneg (y j) 0 hc.le).symm
  have hN : ∀ N : ℕ, c * (bInf P U (fun j => Nat.floor (2 ^ N * p j)) / (2 ^ N : ℝ)) ≤
      bReal P U (c • y) := by
    intro N
    have h2N : (0 : ℝ) < 2 ^ N := by positivity
    have hlim : Filter.Tendsto
        (fun K : ℕ => ((Nat.floor ((2 : ℝ) ^ K * c) : ℕ) : ℝ) / (2 : ℝ) ^ K *
          (bInf P U (fun j => Nat.floor ((2 : ℝ) ^ N * p j)) / (2 : ℝ) ^ N))
        Filter.atTop
        (nhds (c * (bInf P U (fun j => Nat.floor ((2 : ℝ) ^ N * p j)) / (2 : ℝ) ^ N))) := by
      refine Filter.Tendsto.mul_const _ ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
      rw [Filter.eventually_atTop]
      refine ⟨M, fun K hK => ?_⟩
      have h2K : (0 : ℝ) < 2 ^ K := by positivity
      have h2K_lt : (K : ℝ) < 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
      have hM0 : 1 / ε < (K : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hK)
      have hinv : 1 / (2 : ℝ) ^ K < ε := by
        rw [div_lt_iff₀ h2K]; rw [div_lt_iff₀ hε] at hM0; nlinarith [h2K_lt]
      have h1 := Nat.floor_le (mul_nonneg h2K.le hc.le)
      have h2 := Nat.lt_floor_add_one ((2 : ℝ) ^ K * c)
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : c - 1 / (2 : ℝ) ^ K < (Nat.floor ((2 : ℝ) ^ K * c) : ℝ) / (2 : ℝ) ^ K := by
          rw [lt_div_iff₀ h2K, sub_mul, div_mul_cancel₀ _ h2K.ne']; linarith
        linarith
      · have : (Nat.floor ((2 : ℝ) ^ K * c) : ℝ) / (2 : ℝ) ^ K ≤ c :=
          (div_le_iff₀ h2K).mpr (by linarith [h1])
        linarith
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / c)
    refine le_of_tendsto_of_tendsto hlim tendsto_const_nhds ?_
    refine Filter.eventually_atTop.mpr ⟨K₀, fun K hK => ?_⟩
    have h2K : (0 : ℝ) < 2 ^ K := by positivity
    have h2K_lt : (K : ℝ) < 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
    have hK0 : 1 / c < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast hK)
    have h1lt : 1 < (2 : ℝ) ^ K * c := by
      rw [div_lt_iff₀ hc] at hK0
      nlinarith [h2K_lt]
    have hk1 : 1 ≤ Nat.floor ((2 : ℝ) ^ K * c) := Nat.le_floor (by push_cast; exact h1lt.le)
    let kK := Nat.floor ((2 : ℝ) ^ K * c)
    let cN := fun j => Nat.floor ((2 : ℝ) ^ N * p j)
    have hle_fl : kK • cN ≤ fun j => Nat.floor ((2 : ℝ) ^ (K + N) * max ((c • y) j) 0) := by
      intro j
      rw [Pi.smul_apply, smul_eq_mul]
      refine Nat.le_floor ?_
      have hflK := Nat.floor_le (mul_nonneg h2K.le hc.le)
      have hflN := Nat.floor_le (mul_nonneg h2N.le (hp j))
      have hmax : max ((c • y) j) 0 = c * p j := congrFun hcp j
      rw [hmax, pow_add]
      push_cast
      nlinarith [mul_le_mul hflK hflN (Nat.cast_nonneg _) (mul_nonneg h2K.le hc.le)]
    have hm := (bInf_mono hP U hle_fl).trans_eq' (bInf_nsmul hP U kK hk1 cN)
    have hdiv := div_le_div_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (K + N))
    have hterm := le_ciSup (bReal_seq_bddAbove hP U (c • y)) (K + N)
    have hlhs : ((kK : ℕ) : ℝ) / (2 : ℝ) ^ K * (bInf P U cN / (2 : ℝ) ^ N) =
        ((kK : ℝ) * bInf P U cN) / (2 : ℝ) ^ (K + N) := by
      rw [pow_add]; ring
    dsimp only
    rw [hlhs]
    exact hdiv.trans hterm
  have hlimN : Filter.Tendsto
      (fun N : ℕ => c * (bInf P U (fun j => Nat.floor ((2 : ℝ) ^ N * p j)) / (2 : ℝ) ^ N))
      Filter.atTop (nhds (c * bReal P U y)) :=
    (bReal_tendsto hP U y).const_mul c
  exact le_of_tendsto_of_tendsto hlimN tendsto_const_nhds (Filter.Eventually.of_forall hN)

private lemma bReal_smul {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) {c : ℝ} (hc : 0 ≤ c) (y : Fin L → ℝ) :
    bReal P U (c • y) = c * bReal P U y := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [bReal_zero hP U]
  · refine le_antisymm ?_ (bReal_smul_ge hP U hc_pos y)
    have hge := bReal_smul_ge hP U (inv_pos.mpr hc_pos) (c • y)
    rw [inv_smul_smul₀ hc_pos.ne'] at hge
    have hmul := mul_le_mul_of_nonneg_left hge hc_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
    exact hmul

private lemma bReal_mapTensorLoc_some {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) {j : Fin L} {T : PlacedTensor V}
    (hU : U j = mapTensorLoc some T) (y : Fin L → ℝ) (hy : ∀ i, 0 ≤ y i)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    bReal P U (fun i => y i + if i = j then δ else 0) = bReal P U y + δ * P T := by
  let y' : Fin L → ℝ := fun i => y i + if i = j then δ else 0
  have hrat : Filter.Tendsto (fun n : ℕ => (Nat.floor ((2 : ℝ) ^ n * δ) : ℝ) / (2 : ℝ) ^ n)
      Filter.atTop (nhds δ) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    rw [Filter.eventually_atTop]
    refine ⟨M, fun n hn => ?_⟩
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have h2n_lt : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hM0 : 1 / ε < (n : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hn)
    have hinv : 1 / (2 : ℝ) ^ n < ε := by
      rw [div_lt_iff₀ h2n]; rw [div_lt_iff₀ hε] at hM0; nlinarith [h2n_lt]
    have h1 := Nat.floor_le (mul_nonneg h2n.le hδ)
    have h2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * δ)
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : δ - 1 / (2 : ℝ) ^ n < (Nat.floor ((2 : ℝ) ^ n * δ) : ℝ) / (2 : ℝ) ^ n := by
        rw [lt_div_iff₀ h2n, sub_mul, div_mul_cancel₀ _ h2n.ne']; linarith
      linarith
    · have : (Nat.floor ((2 : ℝ) ^ n * δ) : ℝ) / (2 : ℝ) ^ n ≤ δ :=
        (div_le_iff₀ h2n).mpr (by linarith [h1])
      linarith
  have hrat1 : Filter.Tendsto
      (fun n : ℕ => ((Nat.floor ((2 : ℝ) ^ n * δ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)
      Filter.atTop (nhds δ) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa [add_div] using hrat.add h0
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto_of_tendsto (bReal_tendsto hP U y')
      ((bReal_tendsto hP U y).add (hrat1.mul_const (P T))) (Filter.Eventually.of_forall fun n => ?_)
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    let cy := fun i => Nat.floor ((2 : ℝ) ^ n * max (y i) 0)
    let kd := Nat.floor ((2 : ℝ) ^ n * δ) + 1
    have hfl : (fun i => Nat.floor ((2 : ℝ) ^ n * max (y' i) 0)) ≤
        fun i => cy i + if i = j then kd else 0 := fun i => by
      by_cases hi : i = j
      · subst hi
        simp only [y', cy, kd, ↓reduceIte]
        rw [max_eq_left (add_nonneg (hy i) hδ), max_eq_left (hy i)]
        have hlt1 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * y i)
        have hlt2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * δ)
        by_contra hlt
        push Not at hlt
        have hle_r : ((Nat.floor ((2 : ℝ) ^ n * y i) + (Nat.floor ((2 : ℝ) ^ n * δ) + 1) + 1 : ℕ) :
            ℝ) ≤ (Nat.floor ((2 : ℝ) ^ n * (y i + δ)) : ℝ) := Nat.cast_le.mpr hlt
        have hfl' := Nat.floor_le (mul_nonneg h2n.le (add_nonneg (hy i) hδ))
        push_cast at hle_r
        linarith
      · simp [y', cy, hi]
    have h1 := (bInf_mono hP U hfl).trans_eq (bInf_mapTensorLoc_some hP U hU cy kd)
    have hdiv := div_le_div_of_nonneg_right h1 h2n.le
    rw [add_div, mul_div_right_comm] at hdiv
    exact hdiv
  · refine le_of_tendsto_of_tendsto ((bReal_tendsto hP U y).add (hrat.mul_const (P T)))
      (bReal_tendsto hP U y') (Filter.Eventually.of_forall fun n => ?_)
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    let cy := fun i => Nat.floor ((2 : ℝ) ^ n * max (y i) 0)
    let kd := Nat.floor ((2 : ℝ) ^ n * δ)
    have hfl : (fun i => cy i + if i = j then kd else 0) ≤
        fun i => Nat.floor ((2 : ℝ) ^ n * max (y' i) 0) := fun i => by
      by_cases hi : i = j
      · subst hi
        simp only [y', cy, kd, ↓reduceIte]
        rw [max_eq_left (add_nonneg (hy i) hδ), max_eq_left (hy i)]
        refine Nat.le_floor ?_
        have h1 := Nat.floor_le (mul_nonneg h2n.le (hy i))
        have h2 := Nat.floor_le (mul_nonneg h2n.le hδ)
        push_cast; linarith
      · simp [y', cy, hi]
    have h1 := (bInf_mapTensorLoc_some hP U hU cy kd).symm.trans_le (bInf_mono hP U hfl)
    have hdiv := div_le_div_of_nonneg_right h1 h2n.le
    rw [add_div, mul_div_right_comm] at hdiv
    exact hdiv

private lemma bNat_localImage_replace_iter {V : Type*}
    [PseudoMetricSpace V] {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) {j₁ j₂ : Fin L} (hne : j₁ ≠ j₂)
    (himg : IsLocalImage (U j₁) (U j₂)) :
    ∀ (r : ℕ) (d : Fin L → ℕ), r ≤ d j₂ →
      bNat P U d ≤ bNat P U (fun i => (if i = j₂ then d j₂ - r else d i) +
        if i = j₁ then r else 0) := by
  intro r
  induction r with
  | zero =>
    intro d _
    have heq : (fun i => (if i = j₂ then d j₂ - 0 else d i) + if i = j₁ then 0 else 0) = d := by
      funext i; by_cases hi : i = j₂ <;> simp [hi]
    rw [heq]
  | succ r ih =>
    intro d hr
    let d1 : Fin L → ℕ := fun i => (if i = j₂ then d j₂ - 1 else d i) + if i = j₁ then 1 else 0
    have hstep1 : bNat P U d ≤ bNat P U d1 := bNat_localImage_replace hP U himg (by omega)
    have hd1_j₂ : d1 j₂ = d j₂ - 1 := by simp [d1, hne.symm]
    have hd1_ge : r ≤ d1 j₂ := by rw [hd1_j₂]; omega
    have hih := ih d1 hd1_ge
    have heq : (fun i => (if i = j₂ then d1 j₂ - r else d1 i) + if i = j₁ then r else 0) =
        fun i => (if i = j₂ then d j₂ - (r + 1) else d i) + if i = j₁ then r + 1 else 0 := by
      funext i
      by_cases h1 : i = j₁ <;> by_cases h2 : i = j₂
      · exact absurd (h1.symm.trans h2) hne
      · subst h1; simp [d1, h2]; ring
      · subst h2; simp [d1, hne.symm]; omega
      · simp [d1, h1, h2]
    rw [heq] at hih
    exact hstep1.trans hih

private lemma bReal_localImage_le {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) {j₁ j₂ : Fin L} (himg : IsLocalImage (U j₁) (U j₂))
    (y : Fin L → ℝ) (hy : ∀ i, 0 ≤ y i) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδy : δ ≤ y j₂) :
    bReal P U y ≤ bReal P U (fun i => (if i = j₂ then y j₂ - δ else y i) +
      if i = j₁ then δ else 0) := by
  by_cases hEq : j₁ = j₂
  · subst hEq
    have hy' : (fun i => (if i = j₁ then y j₁ - δ else y i) + if i = j₁ then δ else 0) = y := by
      funext i; by_cases hi : i = j₁ <;> simp [hi]
    rw [hy']
  let y' : Fin L → ℝ := fun i => (if i = j₂ then y j₂ - δ else y i) + if i = j₁ then δ else 0
  have h0 : Filter.Tendsto (fun n : ℕ => mWeight U j₂ / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  rw [← add_zero (bReal P U fun i => (if i = j₂ then y j₂ - δ else y i) + if i = j₁ then δ else 0)]
  change bReal P U y ≤ bReal P U y' + 0
  refine le_of_tendsto_of_tendsto (bReal_tendsto hP U y)
    ((bReal_tendsto hP U y').add h0) (Filter.Eventually.of_forall fun n => ?_)
  dsimp only
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  let cy := fun i => Nat.floor ((2 : ℝ) ^ n * max (y i) 0)
  let kd := Nat.floor ((2 : ℝ) ^ n * δ)
  have hkd_le : kd ≤ cy j₂ := by
    dsimp only [kd, cy]
    rw [max_eq_left (hy j₂)]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hδy h2n.le)
  let cStep : Fin L → ℕ := fun i => (if i = j₂ then cy j₂ - kd else cy i) +
    if i = j₁ then kd else 0
  have hinf_le : bInf P U cy ≤ bInf P U cStep := by
    refine ciSup_le ?_
    rintro ⟨m, hm⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hmul := bNat_localImage_replace_iter hP U hEq himg (m * kd) (m • cy)
      (by simpa [Pi.smul_apply, smul_eq_mul] using Nat.mul_le_mul_left m hkd_le)
    have heq_step : (fun i => (if i = j₂ then (m • cy) j₂ - m * kd else (m • cy) i) +
          if i = j₁ then m * kd else 0) = m • cStep := by
      funext i
      by_cases h1 : i = j₁ <;> by_cases h2 : i = j₂
      · exact absurd (h1.symm.trans h2) hEq
      · subst h1; simp [cStep, h2, mul_add]
      · subst h2; simp [cStep, h1, Nat.mul_sub_left_distrib]
      · simp [cStep, h1, h2]
    rw [heq_step] at hmul
    exact (div_le_div_of_nonneg_right hmul hm_pos.le).trans
      (le_ciSup (bInf_bddAbove hP U cStep) ⟨m, hm⟩)
  let cy' := fun i => Nat.floor ((2 : ℝ) ^ n * max (y' i) 0)
  have hcStep_le : cStep ≤ fun i => cy' i + if i = j₂ then 1 else 0 := by
    intro i
    by_cases h1 : i = j₁ <;> by_cases h2 : i = j₂
    · exact absurd (h1.symm.trans h2) hEq
    · subst h1
      simp only [cStep, cy', cy, kd, y', h2, ↓reduceIte, add_zero]
      rw [max_eq_left (hy i), max_eq_left (add_nonneg (hy i) hδ0), mul_add]
      have hfl1 := Nat.floor_le (mul_nonneg (pow_nonneg two_pos.le n) (hy i))
      have hfl2 := Nat.floor_le (mul_nonneg (pow_nonneg two_pos.le n) hδ0)
      exact Nat.le_floor (by push_cast; linarith)
    · subst h2
      simp only [cStep, cy', cy, kd, y', h1, ↓reduceIte, add_zero]
      rw [max_eq_left (hy i), max_eq_left (sub_nonneg.mpr hδy), mul_sub]
      have h1_lt := Nat.lt_floor_add_one ((2 : ℝ) ^ n * y i - (2 : ℝ) ^ n * δ)
      have h2_lt := Nat.lt_floor_add_one ((2 : ℝ) ^ n * δ)
      have hfl1 := Nat.floor_le (mul_nonneg (pow_nonneg two_pos.le n) (hy i))
      have hcy_eq : Nat.floor ((2 : ℝ) ^ n * max (y i) 0) = Nat.floor ((2 : ℝ) ^ n * y i) := by
        rw [max_eq_left (hy i)]
      have hsub : (cy i : ℕ) - kd ≤ Nat.floor ((2 : ℝ) ^ n * y i - (2 : ℝ) ^ n * δ) + 1 := by
        have hlt_r : ((Nat.floor ((2 : ℝ) ^ n * y i) : ℕ) : ℝ) <
            ((Nat.floor ((2 : ℝ) ^ n * y i - (2 : ℝ) ^ n * δ) + 1 : ℕ) : ℝ) +
            ((Nat.floor ((2 : ℝ) ^ n * δ) + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        have hlt_n : Nat.floor ((2 : ℝ) ^ n * y i) <
            Nat.floor ((2 : ℝ) ^ n * y i - (2 : ℝ) ^ n * δ) + 1 +
            (Nat.floor ((2 : ℝ) ^ n * δ) + 1) := by exact_mod_cast hlt_r
        dsimp only [cy, kd]
        rw [hcy_eq]
        omega
      simpa only [cy, kd, hcy_eq] using hsub
    · simp [cStep, cy', cy, y', h1, h2]
  have h2 := hinf_le.trans ((bInf_mono hP U hcStep_le).trans
    (bInf_add_le hP U cy' (fun i => if i = j₂ then 1 else 0)))
  have hsum1 : ∑ j : Fin L, ((if j = j₂ then 1 else 0 : ℕ) : ℝ) * mWeight U j = mWeight U j₂ := by
    have heq : (fun j : Fin L => ((if j = j₂ then 1 else 0 : ℕ) : ℝ) * mWeight U j) =
        fun j => if j = j₂ then mWeight U j₂ else 0 := by
      funext j; by_cases hj : j = j₂ <;> simp [hj]
    simp_rw [heq]
    simp
  rw [hsum1] at h2
  have hdiv := div_le_div_of_nonneg_right h2 h2n.le
  rw [add_div] at hdiv
  exact hdiv

private lemma vecDim_pos {n : ℕ} {dim : Fin n → ℕ} (hdim : ∀ i, 0 < dim i) :
    ∀ (N : ℕ) (i : Fin (vecNumLegs N n)), 0 < vecDim N n dim i
  | 0, i => Fin.elim0 i
  | N + 1, i => by
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simp only [vecDim, Fin.append_left]; exact vecDim_pos hdim N i₁
    · simp only [vecDim, Fin.append_right]; exact hdim i₂

private def vecSameFormatTensor {Y : Type*} {N n : ℕ} (loc : Fin n → Y) (dim : Fin n → ℕ)
    (hdim : ∀ i, 0 < dim i) (entries : Fin N → ((i : Fin n) → Fin (dim i)) → ZMod 2)
    (hE : ∀ t, ∃ a, entries t a ≠ 0) : PlacedTensor Y :=
  ⟨vecNumLegs N n, vecLoc N n loc, vecDim N n dim, vecDim_pos hdim N,
    fun a => ∏ t : Fin N, entries t (vecIndexEquiv N n dim a t),
    by
      choose a₀ ha₀ using hE
      refine ⟨(vecIndexEquiv N n dim).symm a₀, ?_⟩
      rw [(vecIndexEquiv N n dim).apply_symm_apply]
      exact Finset.prod_ne_zero_iff.mpr fun t _ => ha₀ t⟩

private lemma isLocalImage_vecSameFormat {Y : Type*} {N n : ℕ} {loc : Fin n → Y}
    {dim : Fin n → ℕ} (hdim : ∀ i, 0 < dim i)
    (entries : Fin N → ((i : Fin n) → Fin (dim i)) → ZMod 2)
    (hE : ∀ t, ∃ a, entries t a ≠ 0) :
    let Ts : Fin N → PlacedTensor Y := fun t => ⟨n, loc, dim, hdim, entries t, hE t⟩
    let VVec := vecSameFormatTensor loc dim hdim entries hE
    IsLocalImage (vecTensorProd Ts) VVec ∧ IsLocalImage VVec (vecTensorProd Ts) := by
  intro Ts VVec
  rcases vecTensorProd_sameFormat hdim entries hE with ⟨hnum, hloc, hdim', hent⟩
  let e : Fin (vecTensorProd Ts).numLegs ≃ Fin VVec.numLegs := finCongr hnum
  have h1 : IsLocalImage (vecTensorProd Ts) VVec := by
    refine isLocalImage_relabel e (fun j => ?_) (fun j => ?_) (fun b => ?_)
    · have hj : e.symm j = Fin.cast hnum.symm j := rfl
      rw [hj, hloc]
      dsimp [VVec, vecSameFormatTensor]
      congr 1
    · have hj : e.symm j = Fin.cast hnum.symm j := rfl
      rw [hj, hdim']
      dsimp [VVec, vecSameFormatTensor]
      congr 1
    · let b0 : (i : Fin (vecNumLegs N n)) → Fin (vecDim N n dim i) := b
      have hb0 := hent b0
      change (vecTensorProd Ts).entry (fun i => Fin.cast _ (b (e i))) =
        ∏ t : Fin N, entries t (vecIndexEquiv N n dim b0 t)
      rw [← hb0]
      congr 1
  have h2 : IsLocalImage VVec (vecTensorProd Ts) := by
    refine isLocalImage_relabel e.symm (fun j => ?_) (fun j => ?_) (fun b => ?_)
    · have hj : e.symm.symm j = Fin.cast hnum j := rfl
      rw [hj, hloc]
      rfl
    · have hj : e.symm.symm j = Fin.cast hnum j := rfl
      rw [hj, hdim']
      rfl
    · have hdim_eq : ∀ i : Fin (vecNumLegs N n),
          (vecTensorProd Ts).dim (e.symm i) = vecDim N n dim i :=
        fun i => (hdim' (e.symm i)).trans (by congr 1)
      let b' : (i : Fin (vecNumLegs N n)) → Fin (vecDim N n dim i) :=
        fun i => Fin.cast (hdim_eq i) (b (e.symm i))
      have hb'' : (fun i : Fin (vecTensorProd Ts).numLegs =>
          Fin.cast (hdim' i).symm (b' (Fin.cast hnum i))) = b := by
        funext i; ext; dsimp only [b', Fin.val_cast]
        exact congrArg (fun k => (b k).val) (Fin.ext rfl)
      have hent_b' := hent b'
      rw [hb''] at hent_b'
      change ∏ t : Fin N, entries t (vecIndexEquiv N n dim _ t) = (vecTensorProd Ts).entry b
      rw [hent_b']
      refine Finset.prod_congr rfl fun t _ => ?_
      congr 1
  exact ⟨h1, h2⟩

private lemma fin_prod_sum_eq {q m : ℕ} (g : Fin q → Fin m → ZMod 2) :
    (∏ t : Fin q, ∑ j : Fin m, g t j) = ∑ f : Fin q → Fin m, ∏ t : Fin q, g t (f t) := by
  induction q with
  | zero =>
    let e0 : Fin 0 → Fin m := fun t => Fin.elim0 t
    rw [Fin.prod_univ_zero, Finset.sum_eq_single e0
      (fun f _ hf => absurd (funext fun t => Fin.elim0 t) hf)
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  | succ q ih =>
    let snoc : (Fin q → Fin m) → Fin m → Fin (q + 1) → Fin m := fun f x t =>
      if h : t.val < q then f ⟨t.val, h⟩ else x
    have hsnoc_cast : ∀ f x (t : Fin q), snoc f x t.castSucc = f t := fun f x t => by
      dsimp [snoc]; split_ifs with h
      · rfl
      · exact absurd t.isLt h
    have hsnoc_last : ∀ f x, snoc f x (Fin.last q) = x := fun f x => by
      dsimp [snoc]; split_ifs with h
      · exact absurd h (lt_irrefl q)
      · rfl
    let eSnoc : ((Fin q → Fin m) × Fin m) ≃ (Fin (q + 1) → Fin m) :=
      { toFun := fun p => snoc p.1 p.2
        invFun := fun f => (fun t => f t.castSucc, f (Fin.last q))
        left_inv := fun p => by
          ext1
          · funext t; exact hsnoc_cast p.1 p.2 t
          · exact hsnoc_last p.1 p.2
        right_inv := fun f => by
          funext t
          refine Fin.lastCases ?_ (fun t' => ?_) t
          · exact hsnoc_last _ _
          · exact hsnoc_cast _ _ t' }
    rw [Fin.prod_univ_castSucc, ih, Finset.sum_mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eSnoc _ _ fun p => ?_
    change (∏ t : Fin q, g t.castSucc (p.1 t)) * g (Fin.last q) p.2 =
      ∏ t : Fin (q + 1), g t (snoc p.1 p.2 t)
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_; rw [hsnoc_cast]
    · rw [hsnoc_last]

private lemma vecSameFormatTensor_sum_eq {Y : Type*} {q m n : ℕ}
    {loc : Fin n → Y} {dim : Fin n → ℕ} (hdim : ∀ i, 0 < dim i)
    (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
    (hE : ∀ j, ∃ a, entries j a ≠ 0)
    (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0) :
    let S_ent : Fin q → ((i : Fin n) → Fin (dim i)) → ZMod 2 :=
      fun _ a => ∑ j : Fin m, entries j a
    let hSE : ∀ t, ∃ a, S_ent t a ≠ 0 := fun _ => hSum
    let VVecS := vecSameFormatTensor loc dim hdim S_ent hSE
    ∀ a : (i : Fin VVecS.numLegs) → Fin (VVecS.dim i),
      VVecS.entry a =
        ∑ f : Fin q → Fin m,
          (vecSameFormatTensor loc dim hdim (fun t => entries (f t)) (fun t => hE (f t))).entry
            a := fun a => by
  change (∏ t : Fin q, ∑ j : Fin m, entries j (vecIndexEquiv q n dim a t)) =
    ∑ f : Fin q → Fin m, ∏ t : Fin q, entries (f t) (vecIndexEquiv q n dim a t)
  exact fin_prod_sum_eq fun t j => entries j (vecIndexEquiv q n dim a t)

private lemma isLocalImage_vecTensorProd_of_list {Y : Type*} {q : ℕ}
    (Ts : Fin q → PlacedTensor Y) :
    IsLocalImage (vecTensorProd Ts) (tensorPow (List.ofFn Ts)) ∧
    IsLocalImage (tensorPow (List.ofFn Ts)) (vecTensorProd Ts) := by
  induction q with
  | zero =>
    change IsLocalImage (scalarOne Y) (scalarOne Y) ∧ IsLocalImage (scalarOne Y) (scalarOne Y)
    exact ⟨isLocalImage_refl _, isLocalImage_refl _⟩
  | succ q ih =>
    have ih' := ih (fun t => Ts t.castSucc)
    have hperm2 :
        (List.ofFn Ts).Perm ([Ts (Fin.last q)] ++ List.ofFn (fun t => Ts t.castSucc)) := by
      rw [List.ofFn_succ', List.concat_eq_append]
      exact List.perm_append_comm
    have h1 : IsLocalImage (vecTensorProd Ts) (tensorPow ([Ts (Fin.last q)] ++
        List.ofFn (fun t => Ts t.castSucc))) := by
      dsimp only [vecTensorProd]
      exact isLocalImage_trans (isLocalImage_tensorProd_cong ih'.1 (isLocalImage_refl _))
        (isLocalImage_trans (isLocalImage_tensorProd_comm _ _)
          (by simpa [tensorPow] using isLocalImage_refl _))
    have h2 : IsLocalImage (tensorPow ([Ts (Fin.last q)] ++
        List.ofFn (fun t => Ts t.castSucc))) (vecTensorProd Ts) := by
      dsimp only [vecTensorProd]
      exact isLocalImage_trans (by simpa [tensorPow] using isLocalImage_refl _)
        (isLocalImage_trans (isLocalImage_tensorProd_comm _ _)
          (isLocalImage_tensorProd_cong ih'.2 (isLocalImage_refl _)))
    exact ⟨isLocalImage_trans h1 (isLocalImage_tensorPow_perm hperm2.symm),
      isLocalImage_trans (isLocalImage_tensorPow_perm hperm2) h2⟩

private lemma tensorList_ofFn_perm {Y : Type*} {L q : ℕ} (U : Fin L → PlacedTensor Y)
    (cRest : Fin L → ℕ) (g : Fin q → Fin L) :
    (tensorList U (fun i => cRest i + (Finset.univ.filter fun t : Fin q => g t = i).card)).Perm
      (List.ofFn (fun t : Fin q => U (g t)) ++ tensorList U cRest) := by
  induction q with
  | zero => simp [List.ofFn_zero]
  | succ q ih =>
    let g0 : Fin q → Fin L := fun t => g t.castSucc
    let j0 := g (Fin.last q)
    let c0 : Fin L → ℕ := fun i => cRest i + (Finset.univ.filter fun t : Fin q => g0 t = i).card
    have hc_eq : (fun i => cRest i + (Finset.univ.filter fun t : Fin (q + 1) => g t = i).card) =
        c0 + fun i => if i = j0 then 1 else 0 := by
      funext i
      have hcard : (Finset.univ.filter fun t : Fin (q + 1) => g t = i).card =
          (Finset.univ.filter fun t : Fin q => g0 t = i).card + if j0 = i then 1 else 0 := by
        simp_rw [Finset.card_filter, Fin.sum_univ_castSucc]
        rfl
      rw [hcard]
      by_cases hij : i = j0
      · subst hij; simp [c0]; ring
      · have hij' : j0 ≠ i := fun h' => hij h'.symm
        simp [c0, hij, hij']
    rw [hc_eq, List.ofFn_succ', List.concat_eq_append]
    have hsing : (tensorList U (fun i => if i = j0 then 1 else 0)).Perm [U j0] := by
      have hz : tensorList U (Function.update (fun i => if i = j0 then 1 else 0) j0 0) = [] := by
        dsimp [tensorList]; rw [List.flatMap_eq_nil_iff]
        intro i _; by_cases hi : i = j0 <;> simp [hi]
      simpa [hz] using tensorList_split_single U (fun i => if i = j0 then 1 else 0) j0
    have h1 := (tensorList_add_perm U c0 (fun i => if i = j0 then 1 else 0)).trans
      (List.Perm.append (ih g0) hsing)
    have h2 : ((List.ofFn (fun t => U (g0 t)) ++ tensorList U cRest) ++ [U j0]).Perm
        (List.ofFn (fun t => U (g0 t)) ++ [U j0] ++ tensorList U cRest) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append (List.Perm.refl _) List.perm_append_comm
    exact h1.trans h2

private lemma extPrice_at_x {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) {L : ℕ} (hL : 1 ≤ L)
    (U : Fin L → PlacedTensor (Option V)) (x : Fin L → ℝ) (hx : ∀ j, 0 < x j) :
    ∃ u : Fin L → ℝ,
      (∀ j, 0 ≤ u j ∧ u j ≤ mWeight U j) ∧
      (∀ y : Fin L → ℝ, (∀ j, 0 ≤ y j) → bReal P U y ≤ ∑ j : Fin L, u j * y j) ∧
      ∑ j : Fin L, u j * x j = bReal P U x := by
  let N : (Fin L → ℝ) → ℝ := fun y =>
    (∑ j : Fin L, mWeight U j * max (-y j) 0) - bReal P U y
  have N_hom : ∀ c : ℝ, 0 < c → ∀ y : Fin L → ℝ, N (c • y) = c * N y := by
    intro c hc y
    dsimp only [N]
    rw [bReal_smul hP U hc.le y, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmax : max (-(c * y j)) 0 = c * max (-y j) 0 := by
      calc max (-(c * y j)) 0 = max (c * (-y j)) (c * 0) := by rw [mul_neg, mul_zero]
        _ = c * max (-y j) 0 := (mul_max_of_nonneg (-y j) 0 hc.le).symm
    simp only [Pi.smul_apply, smul_eq_mul, hmax]
    ring
  have N_add : ∀ y₁ y₂ : Fin L → ℝ, N (y₁ + y₂) ≤ N y₁ + N y₂ := by
    intro y₁ y₂
    let p₁ : Fin L → ℝ := fun j => max (y₁ j) 0
    let p₂ : Fin L → ℝ := fun j => max (y₂ j) 0
    let p₁₂ : Fin L → ℝ := fun j => max (y₁ j + y₂ j) 0
    let d : Fin L → ℝ := fun j => p₁ j + p₂ j - p₁₂ j
    have hp₁ : ∀ j, 0 ≤ p₁ j := fun j => le_max_right _ _
    have hp₂ : ∀ j, 0 ≤ p₂ j := fun j => le_max_right _ _
    have hd : ∀ j, 0 ≤ d j := fun j => by
      dsimp only [d, p₁, p₂, p₁₂]
      rcases le_total (y₁ j + y₂ j) 0 with h12 | h12
      · rw [max_eq_right h12, sub_zero]; exact add_nonneg (le_max_right _ _) (le_max_right _ _)
      · rw [max_eq_left h12]; linarith [le_max_left (y₁ j) 0, le_max_left (y₂ j) 0]
    have hp_sum : p₁ + p₂ = p₁₂ + d := by funext j; dsimp [d]; ring
    have hb_eq : ∀ z : Fin L → ℝ, bReal P U z = bReal P U (fun j => max (z j) 0) := by
      intro z; dsimp [bReal]; congr 1; funext n; congr 2; funext j
      rw [max_eq_left (le_max_right _ _)]
    have h1 := bReal_superadd hP U hp₁ hp₂
    have h2 := bReal_add_le hP U (y₁ := p₁₂) (y₂ := d) (fun j => le_max_right _ _) hd
    rw [← hp_sum] at h2
    have hcomb : bReal P U y₁ + bReal P U y₂ ≤
        bReal P U (y₁ + y₂) + ∑ j : Fin L, d j * mWeight U j := by
      rw [hb_eq y₁, hb_eq y₂, hb_eq (y₁ + y₂)]
      exact h1.trans h2
    have hneg_d : ∀ j, d j = max (-y₁ j) 0 + max (-y₂ j) 0 - max (-(y₁ j + y₂ j)) 0 := by
      intro j
      dsimp only [d, p₁, p₂, p₁₂]
      rcases le_total (y₁ j) 0 with h1 | h1 <;>
        rcases le_total (y₂ j) 0 with h2 | h2 <;>
        rcases le_total (y₁ j + y₂ j) 0 with h12 | h12
      · rw [max_eq_right h1, max_eq_right h2, max_eq_right h12,
          max_eq_left (neg_nonneg.mpr h1), max_eq_left (neg_nonneg.mpr h2),
          max_eq_left (neg_nonneg.mpr h12)]; ring
      · rw [max_eq_right h1, max_eq_right h2, max_eq_left h12,
          max_eq_left (neg_nonneg.mpr h1), max_eq_left (neg_nonneg.mpr h2),
          max_eq_right (neg_nonpos.mpr h12)]; linarith
      · rw [max_eq_right h1, max_eq_left h2, max_eq_right h12,
          max_eq_left (neg_nonneg.mpr h1), max_eq_right (neg_nonpos.mpr h2),
          max_eq_left (neg_nonneg.mpr h12)]; ring
      · rw [max_eq_right h1, max_eq_left h2, max_eq_left h12,
          max_eq_left (neg_nonneg.mpr h1), max_eq_right (neg_nonpos.mpr h2),
          max_eq_right (neg_nonpos.mpr h12)]; ring
      · rw [max_eq_left h1, max_eq_right h2, max_eq_right h12,
          max_eq_right (neg_nonpos.mpr h1), max_eq_left (neg_nonneg.mpr h2),
          max_eq_left (neg_nonneg.mpr h12)]; ring
      · rw [max_eq_left h1, max_eq_right h2, max_eq_left h12,
          max_eq_right (neg_nonpos.mpr h1), max_eq_left (neg_nonneg.mpr h2),
          max_eq_right (neg_nonpos.mpr h12)]; ring
      · rw [max_eq_left h1, max_eq_left h2, max_eq_right h12,
          max_eq_right (neg_nonpos.mpr h1), max_eq_right (neg_nonpos.mpr h2),
          max_eq_left (neg_nonneg.mpr h12)]; linarith
      · rw [max_eq_left h1, max_eq_left h2, max_eq_left h12,
          max_eq_right (neg_nonpos.mpr h1), max_eq_right (neg_nonpos.mpr h2),
          max_eq_right (neg_nonpos.mpr h12)]; ring
    dsimp only [N]
    have hsum_d : ∑ j : Fin L, d j * mWeight U j =
        (∑ j : Fin L, mWeight U j * max (-y₁ j) 0 + ∑ j : Fin L, mWeight U j * max (-y₂ j) 0) -
          ∑ j : Fin L, mWeight U j * max (-(y₁ + y₂) j) 0 := by
      simp_rw [hneg_d, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Pi.add_apply]
      congr 1
      · congr 1 <;> exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    linarith [hcomb, hsum_d]
  have hx_ne : x ≠ 0 := fun h => (hx ⟨0, hL⟩).ne' (congrFun h ⟨0, hL⟩)
  let f : (Fin L → ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton x (-bReal P U x) hx_ne
  have hf : ∀ z : f.domain, f z ≤ N z := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    dsimp only [f]
    rw [LinearPMap.mkSpanSingleton'_apply]
    rcases le_total 0 c with hc | hc
    · have hmax : ∀ j : Fin L, max (-(c • x) j) 0 = 0 := fun j =>
        max_eq_right (neg_nonpos.mpr (mul_nonneg hc (hx j).le))
      dsimp only [N]
      simp only [hmax, mul_zero, Finset.sum_const_zero, zero_sub, bReal_smul hP U hc x,
        RingHom.id_apply, smul_eq_mul, mul_neg]
      exact le_refl _
    · have hneg : 0 ≤ -c := neg_nonneg.mpr hc
      have hmax0 : ∀ j : Fin L, max ((c • x) j) 0 = 0 := fun j =>
        max_eq_right (mul_nonpos_of_nonpos_of_nonneg hc (hx j).le)
      have hb0 : bReal P U (c • x) = 0 := by
        have h := bReal_le_sum hP U (c • x)
        have hsum0 : ∑ j : Fin L, max ((c • x) j) 0 * mWeight U j = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hmax0 j, zero_mul]
        exact le_antisymm (h.trans_eq hsum0) (bReal_nonneg hP U _)
      have hmax_neg : ∀ j : Fin L, max (-(c • x) j) 0 = (-c) * x j := fun j =>
        (max_eq_left (show (0 : ℝ) ≤ -(c • x) j by
          change 0 ≤ -(c * x j); nlinarith [(hx j).le])).trans (by change -(c * x j) = _; ring)
      dsimp only [N]
      simp only [hmax_neg, hb0, sub_zero, RingHom.id_apply, smul_eq_mul]
      have hble := bReal_le_sum hP U x
      have hpx : ∀ j : Fin L, max (x j) 0 = x j := fun j => max_eq_left (hx j).le
      have hble' : bReal P U x ≤ ∑ j : Fin L, x j * mWeight U j :=
        hble.trans_eq (Finset.sum_congr rfl fun j _ => by rw [hpx j])
      have hsum : ∑ j : Fin L, mWeight U j * ((-c) * x j) =
          (-c) * ∑ j : Fin L, x j * mWeight U j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      nlinarith [hble']
  obtain ⟨g, hg_eq, hg_le⟩ := exists_extension_of_le_sublinear f N N_hom N_add hf
  let u : Fin L → ℝ := fun j => -g (fun i => if j = i then 1 else 0)
  have hg_repr : ∀ y : Fin L → ℝ, g y = -∑ j : Fin L, u j * y j := fun y => by
    rw [LinearMap.pi_apply_eq_sum_univ g y, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      dsimp only [u]
      simp [smul_eq_mul]; ring
  refine ⟨u, ?_, ?_, ?_⟩
  · intro j
    constructor
    · let ej : Fin L → ℝ := fun i => if j = i then 1 else 0
      have hle := hg_le ej
      have hmax : ∀ i : Fin L, max (-ej i) 0 = 0 := fun i => by
        by_cases hi : j = i <;> simp [ej, hi]
      have hgy : g ej = -u j := (neg_neg (g ej)).symm
      simp only [N, hmax, mul_zero, Finset.sum_const_zero, zero_sub] at hle
      have hnn := bReal_nonneg hP U ej
      linarith
    · let mej : Fin L → ℝ := fun i => -(if j = i then 1 else 0)
      have hle := hg_le mej
      dsimp only [N] at hle
      have hb0 : bReal P U mej = 0 := by
        have h := bReal_le_sum hP U mej
        have hm0 : ∀ i : Fin L, max (mej i) 0 = 0 := fun i => by
          by_cases hi : j = i <;> simp [mej, hi]
        have hsum0 : ∑ i : Fin L, max (mej i) 0 * mWeight U i = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hm0 i, zero_mul]
        exact le_antisymm (h.trans_eq hsum0) (bReal_nonneg hP U _)
      have hmax : ∑ i : Fin L, mWeight U i * max (-mej i) 0 = mWeight U j := by
        have heq : (fun i : Fin L => mWeight U i * max (-mej i) 0) =
            fun i => if j = i then mWeight U j else 0 := by
          funext i; by_cases hi : j = i
          · subst hi; simp [mej]
          · simp [mej, hi]
        simp_rw [heq]
        simp
      have hgm : g mej = u j := by
        rw [hg_repr mej]
        have heq : (fun i : Fin L => u i * mej i) = fun i => if j = i then -u j else 0 := by
          funext i; by_cases hi : j = i
          · subst hi; simp [mej]
          · simp [mej, hi]
        simp_rw [heq]
        simp
      rw [hgm, hmax, hb0, sub_zero] at hle
      exact hle
  · intro y hy
    have hle := hg_le y
    have hmax : ∀ j : Fin L, max (-y j) 0 = 0 := fun j => max_eq_right (neg_nonpos.mpr (hy j))
    simp only [N, hmax, mul_zero, Finset.sum_const_zero, zero_sub] at hle
    rw [hg_repr y] at hle
    linarith
  · have heq := hg_eq ⟨x, Submodule.mem_span_singleton_self x⟩
    dsimp only [f] at heq
    rw [LinearPMap.mkSpanSingleton_apply ℝ ℝ hx_ne (-bReal P U x), hg_repr x] at heq
    linarith

private lemma bNat_replace_natVec {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (a b : Fin L → ℕ)
    (himg : IsLocalImage (tensorPow (tensorList U b)) (tensorPow (tensorList U a)))
    (c : Fin L → ℕ) (k : ℕ) :
    bNat P U (c + k • a) ≤ bNat P U (c + k • b) := by
  have hk_img : IsLocalImage (tensorPow (tensorList U (k • b)))
      (tensorPow (tensorList U (k • a))) := by
    induction k with
    | zero => simp [isLocalImage_refl]
    | succ k ih =>
      have hkb : (k + 1) • b = k • b + b := by funext i; simp [add_mul]
      have hka : (k + 1) • a = k • a + a := by funext i; simp [add_mul]
      rw [hkb, hka]
      exact isLocalImage_trans
        (isLocalImage_tensorPow_perm (tensorList_add_perm U (k • b) b))
        (isLocalImage_trans
          (isLocalImage_tensorPow_append (tensorList U (k • b)) (tensorList U b)).1
          (isLocalImage_trans (isLocalImage_tensorProd_cong ih himg)
            (isLocalImage_trans
              (isLocalImage_tensorPow_append (tensorList U (k • a)) (tensorList U a)).2
              (isLocalImage_tensorPow_perm (tensorList_add_perm U (k • a) a).symm))))
  have hfull : IsLocalImage (tensorPow (tensorList U (c + k • b)))
      (tensorPow (tensorList U (c + k • a))) :=
    isLocalImage_trans
      (isLocalImage_tensorPow_perm (tensorList_add_perm U c (k • b)))
      (isLocalImage_trans
        (isLocalImage_tensorPow_append (tensorList U c) (tensorList U (k • b))).1
        (isLocalImage_trans (isLocalImage_tensorProd_cong (isLocalImage_refl _) hk_img)
          (isLocalImage_trans
            (isLocalImage_tensorPow_append (tensorList U c) (tensorList U (k • a))).2
            (isLocalImage_tensorPow_perm (tensorList_add_perm U c (k • a)).symm))))
  exact B_raw_mono hP hfull

private lemma bReal_replace_natVec {V : Type*} [PseudoMetricSpace V]
    {L : ℕ} {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1)
    (U : Fin L → PlacedTensor (Option V)) (a b : Fin L → ℕ)
    (himg : IsLocalImage (tensorPow (tensorList U b)) (tensorPow (tensorList U a)))
    (y₀ : Fin L → ℝ) (hy₀ : ∀ i, 0 ≤ y₀ i) (δ : ℝ) (hδ : 0 ≤ δ) :
    bReal P U (fun i => y₀ i + δ * (a i : ℝ)) ≤
      bReal P U (fun i => y₀ i + δ * (b i : ℝ)) := by
  let ya : Fin L → ℝ := fun i => y₀ i + δ * (a i : ℝ)
  let yb : Fin L → ℝ := fun i => y₀ i + δ * (b i : ℝ)
  let C : ℝ := ∑ i : Fin L, ((a i + 1 : ℕ) : ℝ) * mWeight U i
  have h0 : Filter.Tendsto (fun n : ℕ => C / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  rw [← add_zero (bReal P U fun i => y₀ i + δ * (b i : ℝ))]
  change bReal P U ya ≤ bReal P U yb + 0
  refine le_of_tendsto_of_tendsto (bReal_tendsto hP U ya) ((bReal_tendsto hP U yb).add h0)
    (Filter.Eventually.of_forall fun n => ?_)
  dsimp only
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  let cy : Fin L → ℕ := fun i => Nat.floor ((2 : ℝ) ^ n * y₀ i)
  let kd : ℕ := Nat.floor ((2 : ℝ) ^ n * δ)
  have hca : (fun i => Nat.floor ((2 : ℝ) ^ n * max (ya i) 0)) ≤
      (cy + kd • a) + fun i => a i + 1 := fun i => by
    dsimp only [ya]
    rw [max_eq_left (add_nonneg (hy₀ i) (mul_nonneg hδ (Nat.cast_nonneg _)))]
    refine Nat.floor_le_of_le ?_
    have h1 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * y₀ i)
    have h2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * δ)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cy, kd]
    push_cast
    have ha0 : (0 : ℝ) ≤ (a i : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ n * δ ≤ (kd : ℝ) + 1 from h2.le) ha0]
  have hcb : cy + kd • b ≤ fun i => Nat.floor ((2 : ℝ) ^ n * max (yb i) 0) := fun i => by
    dsimp only [yb]
    rw [max_eq_left (add_nonneg (hy₀ i) (mul_nonneg hδ (Nat.cast_nonneg _)))]
    refine Nat.le_floor ?_
    have h1 := Nat.floor_le (mul_nonneg (pow_nonneg two_pos.le n) (hy₀ i))
    have h2 := Nat.floor_le (mul_nonneg (pow_nonneg two_pos.le n) hδ)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cy, kd]
    push_cast
    have hb0 : (0 : ℝ) ≤ (b i : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h2 hb0]
  have hinf_le : bInf P U (cy + kd • a) ≤ bInf P U (cy + kd • b) := by
    refine ciSup_le ?_
    rintro ⟨m, hm⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hsm_a : m • (cy + kd • a) = m • cy + (m * kd) • a := by
      funext i; simp [mul_add, mul_assoc]
    have hsm_b : m • (cy + kd • b) = m • cy + (m * kd) • b := by
      funext i; simp [mul_add, mul_assoc]
    rw [hsm_a]
    have hrep := bNat_replace_natVec hP U a b himg (m • cy) (m * kd)
    rw [← hsm_b] at hrep
    exact (div_le_div_of_nonneg_right hrep hm_pos.le).trans
      (le_ciSup (bInf_bddAbove hP U (cy + kd • b)) ⟨m, hm⟩)
  have hstep := ((bInf_mono hP U hca).trans (bInf_add_le hP U (cy + kd • a) (fun i => a i + 1)))
  have hstep2 : bInf P U (fun i => Nat.floor ((2 : ℝ) ^ n * max (ya i) 0)) ≤
      bInf P U (fun i => Nat.floor ((2 : ℝ) ^ n * max (yb i) 0)) + C := by
    have hmid : bInf P U (cy + kd • a) + C ≤
        bInf P U (fun i => Nat.floor ((2 : ℝ) ^ n * max (yb i) 0)) + C := by
      linarith [hinf_le.trans (bInf_mono hP U hcb)]
    dsimp only [C] at hmid ⊢
    exact hstep.trans hmid
  have hdiv := div_le_div_of_nonneg_right hstep2 h2n.le
  rw [add_div] at hdiv
  exact hdiv

private lemma extPrice_natVec_le {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) {L : ℕ} (hL : 1 ≤ L)
    (U : Fin L → PlacedTensor (Option V)) (x u : Fin L → ℝ) (hx : ∀ i, 0 < x i)
    (hge : ∀ y : Fin L → ℝ, (∀ i, 0 ≤ y i) → bReal P U y ≤ ∑ i : Fin L, u i * y i)
    (heq : ∑ i : Fin L, u i * x i = bReal P U x)
    (a b : Fin L → ℕ)
    (himg : IsLocalImage (tensorPow (tensorList U b)) (tensorPow (tensorList U a))) :
    ∑ i : Fin L, u i * (a i : ℝ) ≤ ∑ i : Fin L, u i * (b i : ℝ) := by
  let S : Finset (Fin L) := Finset.univ
  have hne : S.Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  let δ := S.inf' hne fun i => x i / ((a i : ℝ) + 1)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ =>
    div_pos (hx i) (by positivity)
  have hδ_le : ∀ i, δ * (a i : ℝ) ≤ x i := fun i => by
    have hi : δ ≤ x i / ((a i : ℝ) + 1) := Finset.inf'_le _ (Finset.mem_univ i)
    have hpos : (0 : ℝ) < (a i : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hpos] at hi
    nlinarith [hδ_pos]
  let y₀ : Fin L → ℝ := fun i => x i - δ * (a i : ℝ)
  have hy₀ : ∀ i, 0 ≤ y₀ i := fun i => sub_nonneg.mpr (hδ_le i)
  have hx_eq : x = fun i => y₀ i + δ * (a i : ℝ) := funext fun i => by dsimp [y₀]; ring
  let y : Fin L → ℝ := fun i => y₀ i + δ * (b i : ℝ)
  have hy : ∀ i, 0 ≤ y i := fun i => add_nonneg (hy₀ i) (mul_nonneg hδ_pos.le (Nat.cast_nonneg _))
  have hb := bReal_replace_natVec hP U a b himg y₀ hy₀ δ hδ_pos.le
  rw [← hx_eq] at hb
  have hge_y := hge y hy
  have hdiff : ∑ i : Fin L, u i * y i - ∑ i : Fin L, u i * x i =
      δ * (∑ i : Fin L, u i * (b i : ℝ) - ∑ i : Fin L, u i * (a i : ℝ)) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [y, y₀]; ring
  have h0 : 0 ≤ δ * (∑ i : Fin L, u i * (b i : ℝ) - ∑ i : Fin L, u i * (a i : ℝ)) := by
    linarith [hb, hge_y, heq, hdiff]
  nlinarith

private lemma extPrice_mapTensorLoc_some
    {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) {L : ℕ}
    (U : Fin L → PlacedTensor (Option V)) (x u : Fin L → ℝ) (hx : ∀ i, 0 < x i)
    (hge : ∀ y : Fin L → ℝ, (∀ i, 0 ≤ y i) → bReal P U y ≤ ∑ i : Fin L, u i * y i)
    (heq : ∑ i : Fin L, u i * x i = bReal P U x)
    {j : Fin L} {T : PlacedTensor V} (hU : U j = mapTensorLoc some T) :
    u j = P T := by
  have hlo : P T ≤ u j := by
    let ej : Fin L → ℝ := fun i => if i = j then 1 else 0
    have h0 := bReal_mapTensorLoc_some hP U hU 0 (fun _ => le_rfl) 1 zero_le_one
    rw [bReal_zero hP U, zero_add, one_mul] at h0
    have hsum_ej : ∑ i : Fin L, u i * ej i = u j := by
      have he : (fun i : Fin L => u i * ej i) = fun i => if i = j then u j else 0 := by
        funext i; by_cases hi : i = j <;> simp [ej, hi]
      simp_rw [he]; simp
    have hge_ej := hge ej fun i => by by_cases hi : i = j <;> simp [ej, hi]
    have h0_ej : (fun i => (0 : Fin L → ℝ) i + if i = j then 1 else 0) = ej := by
      funext i; simp [ej]
    rw [h0_ej] at h0
    linarith [h0, hge_ej, hsum_ej]
  have hhi : u j ≤ P T := by
    let δ := x j / 2
    have hδ : 0 < δ := half_pos (hx j)
    let y : Fin L → ℝ := fun i => x i - if i = j then δ else 0
    have hy : ∀ i, 0 ≤ y i := fun i => by
      by_cases hi : i = j
      · subst hi; dsimp [y, δ]; rw [if_pos rfl]; linarith [hx i]
      · dsimp [y]; simp [hi, (hx i).le]
    have hx_eq : x = fun i => y i + if i = j then δ else 0 := by
      funext i; by_cases hi : i = j <;> simp [y, hi]
    have hb := bReal_mapTensorLoc_some hP U hU y hy δ hδ.le
    rw [← hx_eq] at hb
    have hsum_y : ∑ i : Fin L, u i * y i = ∑ i : Fin L, u i * x i - δ * u j := by
      have he : (fun i : Fin L => u i * y i) =
          fun i => u i * x i - if i = j then δ * u j else 0 := by
        funext i; by_cases hi : i = j
        · subst hi; simp [y]; ring
        · simp [y, hi]
      simp_rw [he, Finset.sum_sub_distrib]; simp
    have hge_y := hge y hy
    have hmul : δ * u j ≤ δ * P T := by linarith [hb, hsum_y, hge_y, heq]
    exact le_of_mul_le_mul_left hmul hδ
  exact le_antisymm hhi hlo

private lemma extPrice_tensorProd_single {Y : Type*} {L : ℕ} (U : Fin L → PlacedTensor Y)
    (j : Fin L) :
    IsLocalImage (tensorPow (tensorList U (fun i => if i = j then 1 else 0))) (U j) ∧
    IsLocalImage (U j) (tensorPow (tensorList U (fun i => if i = j then 1 else 0))) := by
  have hz : tensorList U (Function.update (fun i => if i = j then 1 else 0) j 0) = [] := by
    dsimp [tensorList]; rw [List.flatMap_eq_nil_iff]
    intro i _; by_cases hi : i = j <;> simp [hi]
  have hperm := tensorList_split_single U (fun i => if i = j then 1 else 0) j
  simp only [↓reduceIte, hz, List.append_nil, List.replicate_one] at hperm
  have h1 : IsLocalImage (tensorPow [U j]) (U j) := by
    dsimp [tensorPow]
    exact isLocalImage_trans (isLocalImage_tensorProd_comm (U j) (scalarOne Y))
      (isLocalImage_scalarOne_tensorProd (U j)).1
  have h2 : IsLocalImage (U j) (tensorPow [U j]) := by
    dsimp [tensorPow]
    exact isLocalImage_trans (isLocalImage_scalarOne_tensorProd (U j)).2
      (isLocalImage_tensorProd_comm (scalarOne Y) (U j))
  exact ⟨isLocalImage_trans (isLocalImage_tensorPow_perm hperm) h1,
    isLocalImage_trans h2 (isLocalImage_tensorPow_perm hperm.symm)⟩

private lemma extPrice_localImage_le {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) {L : ℕ} (hL : 1 ≤ L)
    (U : Fin L → PlacedTensor (Option V)) (x u : Fin L → ℝ) (hx : ∀ i, 0 < x i)
    (hge : ∀ y : Fin L → ℝ, (∀ i, 0 ≤ y i) → bReal P U y ≤ ∑ i : Fin L, u i * y i)
    (heq : ∑ i : Fin L, u i * x i = bReal P U x)
    {j₁ j₂ : Fin L} (himg : IsLocalImage (U j₁) (U j₂)) :
    u j₂ ≤ u j₁ := by
  let a : Fin L → ℕ := fun i => if i = j₂ then 1 else 0
  let b : Fin L → ℕ := fun i => if i = j₁ then 1 else 0
  have h12 : IsLocalImage (tensorPow (tensorList U b)) (tensorPow (tensorList U a)) :=
    isLocalImage_trans (extPrice_tensorProd_single U j₁).1
      (isLocalImage_trans himg (extPrice_tensorProd_single U j₂).2)
  have hle := extPrice_natVec_le hP hL U x u hx hge heq a b h12
  have ha : ∑ i : Fin L, u i * (a i : ℝ) = u j₂ := by
    have he : (fun i : Fin L => u i * (a i : ℝ)) = fun i => if i = j₂ then u j₂ else 0 := by
      funext i; by_cases hi : i = j₂ <;> simp [a, hi]
    simp_rw [he]; simp
  have hb : ∑ i : Fin L, u i * (b i : ℝ) = u j₁ := by
    have he : (fun i : Fin L => u i * (b i : ℝ)) = fun i => if i = j₁ then u j₁ else 0 := by
      funext i; by_cases hi : i = j₁ <;> simp [b, hi]
    simp_rw [he]; simp
  linarith [hle, ha, hb]

private lemma extPrice_tensorProd_add {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) {L : ℕ} (hL : 1 ≤ L)
    (U : Fin L → PlacedTensor (Option V)) (x u : Fin L → ℝ) (hx : ∀ i, 0 < x i)
    (hge : ∀ y : Fin L → ℝ, (∀ i, 0 ≤ y i) → bReal P U y ≤ ∑ i : Fin L, u i * y i)
    (heq : ∑ i : Fin L, u i * x i = bReal P U x)
    {j₁ j₂ j₁₂ : Fin L} (htp : U j₁₂ = tensorProd (U j₁) (U j₂)) :
    u j₁₂ = u j₁ + u j₂ := by
  let a : Fin L → ℕ := fun i => if i = j₁₂ then 1 else 0
  let e1 : Fin L → ℕ := fun i => if i = j₁ then 1 else 0
  let e2 : Fin L → ℕ := fun i => if i = j₂ then 1 else 0
  let b : Fin L → ℕ := e1 + e2
  have hba1 : IsLocalImage (tensorPow (tensorList U b)) (tensorPow (tensorList U a)) := by
    have hperm := tensorList_add_perm U e1 e2
    have happ := (isLocalImage_tensorPow_append (tensorList U e1) (tensorList U e2)).1
    have h1 := isLocalImage_tensorProd_cong
      (extPrice_tensorProd_single U j₁).1 (extPrice_tensorProd_single U j₂).1
    rw [← htp] at h1
    exact isLocalImage_trans (isLocalImage_tensorPow_perm hperm)
      (isLocalImage_trans happ (isLocalImage_trans h1 (extPrice_tensorProd_single U j₁₂).2))
  have hab2 : IsLocalImage (tensorPow (tensorList U a)) (tensorPow (tensorList U b)) := by
    have hperm := (tensorList_add_perm U e1 e2).symm
    have happ := (isLocalImage_tensorPow_append (tensorList U e1) (tensorList U e2)).2
    have h2 := isLocalImage_tensorProd_cong
      (extPrice_tensorProd_single U j₁).2 (extPrice_tensorProd_single U j₂).2
    rw [← htp] at h2
    exact isLocalImage_trans (extPrice_tensorProd_single U j₁₂).1
      (isLocalImage_trans h2 (isLocalImage_trans happ (isLocalImage_tensorPow_perm hperm)))
  have hle1 := extPrice_natVec_le hP hL U x u hx hge heq a b hba1
  have hle2 := extPrice_natVec_le hP hL U x u hx hge heq b a hab2
  have ha : ∑ i : Fin L, u i * (a i : ℝ) = u j₁₂ := by
    have he : (fun i : Fin L => u i * (a i : ℝ)) = fun i => if i = j₁₂ then u j₁₂ else 0 := by
      funext i; by_cases hi : i = j₁₂ <;> simp [a, hi]
    simp_rw [he]; simp
  have hb : ∑ i : Fin L, u i * (b i : ℝ) = u j₁ + u j₂ := by
    have he1 : ∑ i : Fin L, u i * (e1 i : ℝ) = u j₁ := by
      have he : (fun i : Fin L => u i * (e1 i : ℝ)) = fun i => if i = j₁ then u j₁ else 0 := by
        funext i; by_cases hi : i = j₁ <;> simp [e1, hi]
      simp_rw [he]; simp
    have he2 : ∑ i : Fin L, u i * (e2 i : ℝ) = u j₂ := by
      have he : (fun i : Fin L => u i * (e2 i : ℝ)) = fun i => if i = j₂ then u j₂ else 0 := by
        funext i; by_cases hi : i = j₂ <;> simp [e2, hi]
      simp_rw [he]; simp
    simp only [b, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib, he1, he2]
  linarith [hle1, hle2, ha, hb]

private lemma real_fin_fun_prod_sum (q₀ m : ℕ) (g : Fin m → ℝ) :
    ∑ f : Fin q₀ → Fin m, ∏ t : Fin q₀, g (f t) = (∑ j : Fin m, g j) ^ q₀ := by
  induction q₀ with
  | zero =>
    let e0 : Fin 0 → Fin m := Fin.elim0
    rw [Finset.sum_eq_single e0 (fun f _ hf => absurd (funext fun t => Fin.elim0 t) hf)
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  | succ q₀ ih =>
    let snoc : (Fin q₀ → Fin m) → Fin m → Fin (q₀ + 1) → Fin m := fun f x t =>
      if h : t.val < q₀ then f ⟨t.val, h⟩ else x
    have hsnoc_cast : ∀ f x (t : Fin q₀), snoc f x t.castSucc = f t := fun f x t => by
      dsimp [snoc]; split_ifs with h
      · rfl
      · exact absurd t.isLt h
    have hsnoc_last : ∀ f x, snoc f x (Fin.last q₀) = x := fun f x => by
      dsimp [snoc]; split_ifs with h
      · exact absurd h (lt_irrefl q₀)
      · rfl
    let eSnoc : ((Fin q₀ → Fin m) × Fin m) ≃ (Fin (q₀ + 1) → Fin m) :=
      { toFun := fun p => snoc p.1 p.2
        invFun := fun f => (fun t => f t.castSucc, f (Fin.last q₀))
        left_inv := fun p => by
          ext1
          · funext t; exact hsnoc_cast p.1 p.2 t
          · exact hsnoc_last p.1 p.2
        right_inv := fun f => by
          funext t
          refine Fin.lastCases ?_ (fun t' => ?_) t
          · exact hsnoc_last _ _
          · exact hsnoc_cast _ _ t' }
    calc ∑ f : Fin (q₀ + 1) → Fin m, ∏ t : Fin (q₀ + 1), g (f t)
      _ = ∑ p : (Fin q₀ → Fin m) × Fin m,
            (∏ t : Fin q₀, g (p.1 t)) * g p.2 := by
            refine (Fintype.sum_equiv eSnoc _ _ fun p => ?_).symm
            change (∏ t : Fin q₀, g (p.1 t)) * g p.2 =
              ∏ t : Fin (q₀ + 1), g (snoc p.1 p.2 t)
            rw [Fin.prod_univ_castSucc]
            congr 1
            · refine Finset.prod_congr rfl fun t _ => ?_; rw [hsnoc_cast]
            · rw [hsnoc_last]
      _ = (∑ f : Fin q₀ → Fin m, ∏ t : Fin q₀, g (f t)) * (∑ j : Fin m, g j) := by
            rw [Fintype.sum_prod_type]
            dsimp only
            rw [← Finset.sum_mul_sum]
      _ = (∑ j : Fin m, g j) ^ (q₀ + 1) := by rw [ih, pow_succ]

private lemma extPrice_sum_log {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) {L : ℕ} (_hL : 1 ≤ L)
    (U : Fin L → PlacedTensor (Option V)) (x u : Fin L → ℝ) (hx : ∀ i, 0 < x i)
    (hge : ∀ y : Fin L → ℝ, (∀ i, 0 ≤ y i) → bReal P U y ≤ ∑ i : Fin L, u i * y i)
    (heq : ∑ i : Fin L, u i * x i = bReal P U x)
    {m n : ℕ} (hm : 1 ≤ m) (loc : Fin n → Option V) (dim : Fin n → ℕ) (hdim : ∀ i, 0 < dim i)
    (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
    (hE : ∀ j, ∃ a, entries j a ≠ 0)
    (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0)
    {i₀ : Fin L} {idx : Fin m → Fin L}
    (hUi₀ : U i₀ = ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩)
    (hUidx : ∀ j, U (idx j) = ⟨n, loc, dim, hdim, entries j, hE j⟩) :
    u i₀ ≤ Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ u (idx j)) := by
  classical
  let R := Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ u (idx j))
  let S : PlacedTensor (Option V) := ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩
  let T : Fin m → PlacedTensor (Option V) := fun j => ⟨n, loc, dim, hdim, entries j, hE j⟩
  have hS : U i₀ = S := hUi₀
  have hT : ∀ j, U (idx j) = T j := hUidx
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / x i₀)
  have hK_bd : ∀ K : ℕ, K₀ ≤ K →
      bInf P U (fun i => Nat.floor (2 ^ K * x i)) / (2 ^ K : ℝ) ≤
        ∑ i : Fin L, u i * ((Nat.floor (2 ^ K * x i) : ℝ) / 2 ^ K) +
          ((Nat.floor (2 ^ K * x i₀) : ℝ) / 2 ^ K) * (R - u i₀) := by
    intro K hK
    have h2K : (0 : ℝ) < 2 ^ K := by positivity
    have h2K_lt : (K : ℝ) < 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
    have hK0 : 1 / x i₀ < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast hK)
    have h1lt : 1 < (2 : ℝ) ^ K * x i₀ := by
      rw [div_lt_iff₀ (hx i₀)] at hK0; nlinarith [h2K_lt]
    let c₀ : Fin L → ℕ := fun i => Nat.floor ((2 : ℝ) ^ K * x i)
    have hc₀_pos : 1 ≤ c₀ i₀ := Nat.le_floor (by push_cast; exact h1lt.le)
    have hN_bd : ∀ m_mul : {n : ℕ // 1 ≤ n},
        bNat P U (m_mul.1 • c₀) / (m_mul.1 : ℝ) ≤
          ∑ i : Fin L, u i * (c₀ i : ℝ) + (c₀ i₀ : ℝ) * (R - u i₀) := by
      rintro ⟨n_mul, hn_mul⟩
      have hn_pos : (0 : ℝ) < (n_mul : ℝ) := by exact_mod_cast hn_mul
      let c := n_mul • c₀
      let q := c i₀
      have hq : 1 ≤ q := Nat.mul_pos hn_mul hc₀_pos
      let cRest := Function.update c i₀ 0
      let Rest := tensorPow (tensorList U cRest)
      let S_ent : Fin q → ((i : Fin n) → Fin (dim i)) → ZMod 2 :=
        fun _ a => ∑ j : Fin m, entries j a
      let hSE : ∀ t : Fin q, ∃ a, S_ent t a ≠ 0 := fun _ => hSum
      let VT := vecSameFormatTensor loc dim hdim S_ent hSE
      have hc_perm :
          (tensorList U c).Perm (List.ofFn (fun _ : Fin q => S) ++ tensorList U cRest) := by
        refine (tensorList_split_single U c i₀).trans ?_
        refine List.Perm.append ?_ (List.Perm.refl _)
        rw [List.ofFn_const, hS]
      have hVT_img : IsLocalImage (tensorProd VT Rest) (tensorPow (tensorList U c)) :=
        isLocalImage_trans
          (isLocalImage_tensorProd_cong
            (isLocalImage_trans (isLocalImage_vecSameFormat hdim S_ent hSE).2
              (isLocalImage_vecTensorProd_of_list _).1)
            (isLocalImage_refl _))
          (isLocalImage_trans (isLocalImage_tensorPow_append _ _).2
            (isLocalImage_tensorPow_perm hc_perm.symm))
      have hB_le : bNat P U c ≤ ∑ i : Fin L, u i * (c i : ℝ) + (q : ℝ) * (R - u i₀) := by
        refine csSup_le (B_raw_set_nonempty hP _) ?_
        rintro _ ⟨res, himg_c, rfl⟩
        have himg := isLocalImage_trans hVT_img himg_c
        rcases himg with ⟨supp, hs_in, hs_out, M_loc, hM_loc⟩
        let projL : ((i : Fin (tensorProd VT Rest).numLegs) →
              Fin ((tensorProd VT Rest).dim i)) → (i : Fin VT.numLegs) → Fin (VT.dim i) :=
          fun a i =>
            ⟨(a (Fin.castAdd Rest.numLegs i)).val, by
              have h := (a (Fin.castAdd Rest.numLegs i)).isLt
              change _ < Fin.append VT.dim Rest.dim (Fin.castAdd Rest.numLegs i) at h
              rwa [Fin.append_left] at h⟩
        let projR : ((i : Fin (tensorProd VT Rest).numLegs) →
              Fin ((tensorProd VT Rest).dim i)) → (j : Fin Rest.numLegs) → Fin (Rest.dim j) :=
          fun a j =>
            ⟨(a (Fin.natAdd VT.numLegs j)).val, by
              have h := (a (Fin.natAdd VT.numLegs j)).isLt
              change _ < Fin.append VT.dim Rest.dim (Fin.natAdd VT.numLegs j) at h
              rwa [Fin.append_right] at h⟩
        let entF : (Fin q → Fin m) → ((j : Fin res.numLegs) → Fin (res.dim j)) → ZMod 2 :=
          fun f b =>
            ∑ a : (i : Fin (tensorProd VT Rest).numLegs) → Fin ((tensorProd VT Rest).dim i),
              ((vecSameFormatTensor loc dim hdim (fun t => entries (f t))
                    (fun t => hE (f t))).entry (projL a) * Rest.entry (projR a)) *
                ∏ y ∈ supp, M_loc y (fun j => b j.1) (fun i => a i.1)
        let act := Finset.univ.filter (fun f => ∃ b, entF f b ≠ 0)
        have hres_sum_all : ∀ b, res.entry b = ∑ f : Fin q → Fin m, entF f b := fun b => by
          change (mapTensorLoc some res).entry b = _
          rw [hM_loc b]
          have hterm : ∀ a : (i : Fin (tensorProd VT Rest).numLegs) →
              Fin ((tensorProd VT Rest).dim i),
              (tensorProd VT Rest).entry a * ∏ y ∈ supp, M_loc y (fun j => b j.1) (fun i => a i.1) =
              ∑ f : Fin q → Fin m,
                ((vecSameFormatTensor loc dim hdim (fun t => entries (f t))
                      (fun t => hE (f t))).entry (projL a) * Rest.entry (projR a)) *
                  ∏ y ∈ supp, M_loc y (fun j => b j.1) (fun i => a i.1) := fun a => by
            let a₁ : (i : Fin VT.numLegs) → Fin (VT.dim i) := projL a
            let a₂ : (j : Fin Rest.numLegs) → Fin (Rest.dim j) := projR a
            have he : (tensorProd VT Rest).entry a = VT.entry a₁ * Rest.entry a₂ := rfl
            rw [he, vecSameFormatTensor_sum_eq hdim entries hE hSum a₁, Finset.sum_mul,
              Finset.sum_mul]
          simp_rw [hterm]
          exact Finset.sum_comm
        have hact_ne : act.Nonempty := by
          rcases res.nonZero with ⟨b₀, hb₀⟩
          rw [hres_sum_all b₀] at hb₀
          obtain ⟨f₀, _, hf₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb₀
          exact ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ f₀, b₀, hf₀⟩⟩
        let M_act := act.card
        have hM_act : 1 ≤ M_act := Finset.card_pos.mpr hact_ne
        let eAct : Fin M_act ≃ act := (Finset.equivFin act).symm
        let ents : Fin M_act → ((j : Fin res.numLegs) → Fin (res.dim j)) → ZMod 2 :=
          fun r b => entF (eAct r).1 b
        have hE_act : ∀ r : Fin M_act, ∃ b, ents r b ≠ 0 :=
          fun r => (Finset.mem_filter.mp (eAct r).2).2
        have hSum_eq : ∀ b, (∑ r : Fin M_act, ents r b) = res.entry b := fun b => by
          rw [Fintype.sum_equiv eAct _ (fun f : act => entF f.1 b) (fun _ => rfl)]
          rw [Finset.sum_coe_sort act (fun f => entF f b)]
          have hsplit := Finset.sum_filter_add_sum_filter_not
            (Finset.univ : Finset (Fin q → Fin m)) (fun f => ∃ b', entF f b' ≠ 0)
            (fun f => entF f b)
          have h0 : (∑ f ∈ Finset.univ.filter (fun f => ¬ ∃ b', entF f b' ≠ 0), entF f b) = 0 := by
            refine Finset.sum_eq_zero fun f hf => ?_
            have hnf := (Finset.mem_filter.mp hf).2
            push Not at hnf
            exact hnf b
          rw [h0, add_zero] at hsplit
          rw [hres_sum_all b, hsplit]
        have hSum_nz : ∃ b, (∑ r : Fin M_act, ents r b) ≠ 0 := by
          rcases res.nonZero with ⟨b₀, hb₀⟩
          exact ⟨b₀, by rwa [hSum_eq b₀]⟩
        have hlog := hP.sum_log hM_act res.loc res.dim res.dim_pos ents hE_act hSum_nz
        have hS_eq : (⟨res.numLegs, res.loc, res.dim, res.dim_pos,
            fun b => ∑ r : Fin M_act, ents r b, hSum_nz⟩ : PlacedTensor V) = res :=
          placedTensor_eq_of_parts rfl (fun _ => rfl) (fun _ => rfl) (fun b => (hSum_eq b).symm)
        rw [hS_eq] at hlog
        have hterm_le : ∀ r : Fin M_act,
            P ⟨res.numLegs, res.loc, res.dim, res.dim_pos, ents r, hE_act r⟩ ≤
              ∑ i : Fin L, u i * (c i : ℝ) - (q : ℝ) * u i₀ +
                ∑ t : Fin q, u (idx ((eAct r).1 t)) := by
          intro r
          let f := (eAct r).1
          let resF : PlacedTensor V :=
            ⟨res.numLegs, res.loc, res.dim, res.dim_pos, ents r, hE_act r⟩
          let cf : Fin L → ℕ :=
            fun i => cRest i + (Finset.univ.filter fun t : Fin q => idx (f t) = i).card
          let VTF := vecSameFormatTensor loc dim hdim (fun t => entries (f t))
            (fun t => hE (f t))
          have himg_F : IsLocalImage (tensorPow (tensorList U cf)) (mapTensorLoc some resF) := by
            have hpermF := tensorList_ofFn_perm U cRest (fun t => idx (f t))
            have hU_eq :
                List.ofFn (fun t : Fin q => U (idx (f t))) = List.ofFn (fun t => T (f t)) :=
              congrArg List.ofFn (funext fun t => hT (f t))
            rw [hU_eq] at hpermF
            have himg1 : IsLocalImage (tensorPow (tensorList U cf)) (tensorProd VTF Rest) :=
              isLocalImage_trans (isLocalImage_tensorPow_perm hpermF)
                (isLocalImage_trans (isLocalImage_tensorPow_append _ _).1
                  (isLocalImage_tensorProd_cong
                    (isLocalImage_trans (isLocalImage_vecTensorProd_of_list _).2
                      (isLocalImage_vecSameFormat hdim (fun t => entries (f t))
                        (fun t => hE (f t))).1)
                    (isLocalImage_refl _)))
            have himg2 : IsLocalImage (tensorProd VTF Rest) (mapTensorLoc some resF) :=
              ⟨supp, hs_in, hs_out, M_loc, fun b => rfl⟩
            exact isLocalImage_trans himg1 himg2
          have hP_le : P resF ≤ bReal P U (fun i => (cf i : ℝ)) := by
            have h1 : P resF ≤ B_raw P (tensorPow (tensorList U cf)) :=
              le_csSup (B_raw_bddAbove hP _) ⟨resF, himg_F, rfl⟩
            have h2 : B_raw P (tensorPow (tensorList U cf)) = bNat P U cf := rfl
            rw [h2] at h1
            exact (h1.trans (bNat_le_bInf hP U cf)).trans_eq (bReal_of_nat hP U cf).symm
          have h_le_u := hP_le.trans (hge (fun i => (cf i : ℝ)) (fun _ => Nat.cast_nonneg _))
          have hcf_split : ∑ i : Fin L, u i * (cf i : ℝ) =
              ∑ i : Fin L, u i * (c i : ℝ) - (q : ℝ) * u i₀ +
                ∑ t : Fin q, u (idx (f t)) := by
            have h1 : ∑ i : Fin L, u i * (cf i : ℝ) =
                ∑ i : Fin L, u i * (cRest i : ℝ) +
                  ∑ i : Fin L, u i *
                    ((Finset.univ.filter fun t : Fin q => idx (f t) = i).card : ℝ) := by
              simp only [cf, Nat.cast_add, mul_add, Finset.sum_add_distrib]
            have h2 : ∑ i : Fin L, u i * (cRest i : ℝ) =
                ∑ i : Fin L, u i * (c i : ℝ) - (q : ℝ) * u i₀ := by
              have hc_eq : ∑ i : Fin L, u i * (c i : ℝ) =
                  ∑ i : Fin L, u i * (cRest i : ℝ) + (q : ℝ) * u i₀ := by
                have he : (fun i : Fin L => u i * (c i : ℝ)) =
                    fun i => u i * (cRest i : ℝ) +
                      if i = i₀ then (q : ℝ) * u i₀ else 0 := by
                  funext i
                  by_cases hi : i = i₀
                  · subst hi; simp [cRest, q]; ring
                  · simp [cRest, hi]
                simp_rw [he, Finset.sum_add_distrib]; simp
              linarith
            have h3 : ∑ i : Fin L, u i *
                  ((Finset.univ.filter fun t : Fin q => idx (f t) = i).card : ℝ) =
                ∑ t : Fin q, u (idx (f t)) := by
              have he : ∀ i : Fin L,
                  u i * ((Finset.univ.filter fun t : Fin q => idx (f t) = i).card : ℝ) =
                    ∑ t : Fin q, if idx (f t) = i then u (idx (f t)) else 0 := fun i => by
                rw [← Finset.sum_filter]
                have hcon : ∀ t ∈ Finset.univ.filter (fun t : Fin q => idx (f t) = i),
                    u (idx (f t)) = u i := fun t ht => by rw [(Finset.mem_filter.mp ht).2]
                rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, mul_comm]
              simp_rw [he]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              simp
            linarith
          exact h_le_u.trans_eq hcf_split
        let A₀ := ∑ i : Fin L, u i * (c i : ℝ) - (q : ℝ) * u i₀
        have hZpos : 0 < ∑ j : Fin m, (2 : ℝ) ^ u (idx j) :=
          Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
            ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        have hZ : ∑ j : Fin m, (2 : ℝ) ^ u (idx j) = (2 : ℝ) ^ R :=
          (Real.rpow_logb (by norm_num) (by norm_num) hZpos).symm
        have hcoe : (∑ f : act, (2 : ℝ) ^ (A₀ + ∑ t : Fin q, u (idx (f.1 t)))) =
            ∑ f ∈ act, (2 : ℝ) ^ (A₀ + ∑ t : Fin q, u (idx (f t))) :=
          Finset.sum_coe_sort act (fun f => (2 : ℝ) ^ (A₀ + ∑ t : Fin q, u (idx (f t))))
        have hsum_2 : ∑ r : Fin M_act,
            (2 : ℝ) ^ P ⟨res.numLegs, res.loc, res.dim, res.dim_pos, ents r, hE_act r⟩ ≤
            (2 : ℝ) ^ (∑ i : Fin L, u i * (c i : ℝ) + (q : ℝ) * (R - u i₀)) := by
          have h1 : ∑ r : Fin M_act,
              (2 : ℝ) ^ P ⟨res.numLegs, res.loc, res.dim, res.dim_pos, ents r, hE_act r⟩ ≤
              ∑ r : Fin M_act, (2 : ℝ) ^ (A₀ + ∑ t : Fin q, u (idx ((eAct r).1 t))) :=
            Finset.sum_le_sum fun r _ =>
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (hterm_le r)
          have h2 : ∑ r : Fin M_act, (2 : ℝ) ^ (A₀ + ∑ t : Fin q, u (idx ((eAct r).1 t))) =
              ∑ f ∈ act, (2 : ℝ) ^ (A₀ + ∑ t : Fin q, u (idx (f t))) := by
            rw [Fintype.sum_equiv eAct
              (fun r => (2 : ℝ) ^ (A₀ + ∑ t : Fin q, u (idx ((eAct r).1 t))))
              (fun f : act => (2 : ℝ) ^ (A₀ + ∑ t : Fin q, u (idx (f.1 t)))) (fun _ => rfl)]
            exact hcoe
          have h3 : ∑ f ∈ act, (2 : ℝ) ^ (A₀ + ∑ t : Fin q, u (idx (f t))) ≤
              ∑ f : Fin q → Fin m, (2 : ℝ) ^ (A₀ + ∑ t : Fin q, u (idx (f t))) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
          have h4 : ∑ f : Fin q → Fin m, (2 : ℝ) ^ (A₀ + ∑ t : Fin q, u (idx (f t))) =
              (2 : ℝ) ^ A₀ * (∑ j : Fin m, (2 : ℝ) ^ u (idx j)) ^ q := by
            calc ∑ f : Fin q → Fin m, (2 : ℝ) ^ (A₀ + ∑ t : Fin q, u (idx (f t)))
              _ = ∑ f : Fin q → Fin m, (2 : ℝ) ^ A₀ * ∏ t : Fin q, (2 : ℝ) ^ u (idx (f t)) := by
                    refine Finset.sum_congr rfl fun f _ => ?_
                    rw [Real.rpow_add (by norm_num), Real.rpow_sum_of_pos (by norm_num)]
              _ = (2 : ℝ) ^ A₀ * (∑ j : Fin m, (2 : ℝ) ^ u (idx j)) ^ q := by
                    rw [← Finset.mul_sum, real_fin_fun_prod_sum q m (fun j => (2 : ℝ) ^ u (idx j))]
          have h5 : (2 : ℝ) ^ A₀ * (∑ j : Fin m, (2 : ℝ) ^ u (idx j)) ^ q =
              (2 : ℝ) ^ (∑ i : Fin L, u i * (c i : ℝ) + (q : ℝ) * (R - u i₀)) := by
            rw [hZ, ← Real.rpow_natCast ((2 : ℝ) ^ R) q,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num)]
            exact congrArg ((2 : ℝ) ^ ·) (by dsimp only [A₀]; ring)
          exact h1.trans (h2.trans_le (h3.trans_eq (h4.trans h5)))
        have hpos_act : 0 < ∑ r : Fin M_act,
            (2 : ℝ) ^ P ⟨res.numLegs, res.loc, res.dim, res.dim_pos, ents r, hE_act r⟩ :=
          Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
            ⟨⟨0, hM_act⟩, Finset.mem_univ _⟩
        have hlog2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos_act hsum_2
        rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog2
        have hlog' : P res ≤ Real.logb 2 (∑ r : Fin M_act,
            (2 : ℝ) ^ P ⟨res.numLegs, res.loc, res.dim, res.dim_pos, ents r, hE_act r⟩) := by
          simpa only [one_mul, div_one] using hlog
        exact hlog'.trans hlog2
      have hmul_eq : ∑ i : Fin L, u i * (c i : ℝ) + (q : ℝ) * (R - u i₀) =
          (n_mul : ℝ) * (∑ i : Fin L, u i * (c₀ i : ℝ) + (c₀ i₀ : ℝ) * (R - u i₀)) := by
        have hsum_c : ∑ i : Fin L, u i * (c i : ℝ) =
            (n_mul : ℝ) * ∑ i : Fin L, u i * (c₀ i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [c]; rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]; ring
        have hq_eq : (q : ℝ) = (n_mul : ℝ) * (c₀ i₀ : ℝ) := by
          dsimp only [q, c]; rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
        rw [hsum_c, hq_eq]; ring
      rw [hmul_eq] at hB_le
      exact (div_le_iff₀ hn_pos).mpr (by linarith only [hB_le])
    have hInf_bd : bInf P U c₀ ≤
        ∑ i : Fin L, u i * (c₀ i : ℝ) + (c₀ i₀ : ℝ) * (R - u i₀) :=
      ciSup_le fun m_mul => hN_bd m_mul
    have hc₀_eq : (fun i => Nat.floor (2 ^ K * x i)) = c₀ := funext fun i => rfl
    rw [hc₀_eq]
    have hdiv := div_le_div_of_nonneg_right hInf_bd h2K.le
    refine hdiv.trans_eq ?_
    rw [add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_; rw [mul_div_assoc]
    · rw [mul_div_right_comm]
  have htend_fl : ∀ i : Fin L,
      Filter.Tendsto (fun K : ℕ => ((Nat.floor (2 ^ K * x i) : ℕ) : ℝ) / (2 ^ K : ℝ))
        Filter.atTop (nhds (x i)) := fun i => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2n_lt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hN0 : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have hinv : 1 / (2 : ℝ) ^ n < ε := by
      rw [div_lt_iff₀ h2n]; rw [div_lt_iff₀ hε] at hN0; nlinarith [h2n_lt]
    have hfl1 := Nat.floor_le (mul_nonneg h2n.le (hx i).le)
    have hfl2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * x i)
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : x i < ((Nat.floor ((2 : ℝ) ^ n * x i) : ℝ) + 1) / (2 : ℝ) ^ n :=
        (lt_div_iff₀ h2n).mpr (by linarith)
      rw [add_div] at this
      linarith
    · have : (Nat.floor ((2 : ℝ) ^ n * x i) : ℝ) / (2 : ℝ) ^ n ≤ x i :=
        (div_le_iff₀ h2n).mpr (by linarith)
      linarith
  have htend_L : Filter.Tendsto
      (fun K : ℕ => bInf P U (fun i => Nat.floor (2 ^ K * x i)) / (2 ^ K : ℝ))
      Filter.atTop (nhds (∑ i : Fin L, u i * x i)) := by
    rw [heq]
    have hmax : (fun K : ℕ => bInf P U (fun i => Nat.floor (2 ^ K * x i)) / (2 ^ K : ℝ)) =
        fun K : ℕ => bInf P U (fun i => Nat.floor ((2 : ℝ) ^ K * max (x i) 0)) / (2 : ℝ) ^ K := by
      funext K; congr 1
      · congr 1; funext i; rw [max_eq_left (hx i).le]
    rw [hmax]
    exact bReal_tendsto hP U x
  have htend_R : Filter.Tendsto
      (fun K : ℕ => ∑ i : Fin L, u i * ((Nat.floor (2 ^ K * x i) : ℝ) / 2 ^ K) +
        ((Nat.floor (2 ^ K * x i₀) : ℝ) / 2 ^ K) * (R - u i₀))
      Filter.atTop (nhds (∑ i : Fin L, u i * x i + x i₀ * (R - u i₀))) :=
    (tendsto_finsetSum Finset.univ fun i _ => tendsto_const_nhds.mul (htend_fl i)).add
      ((htend_fl i₀).mul_const (R - u i₀))
  have hle_lim :=
    le_of_tendsto_of_tendsto htend_L htend_R (Filter.eventually_atTop.mpr ⟨K₀, hK_bd⟩)
  have hmul_nn : 0 ≤ x i₀ * (R - u i₀) := by linarith
  by_contra hlt
  push Not at hlt
  nlinarith [hx i₀]

private lemma extPrice_at_e0 {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) {L : ℕ} (hL : 1 ≤ L)
    (U : Fin L → PlacedTensor (Option V)) :
    ∃ u : Fin L → ℝ,
      (∀ j, 0 ≤ u j ∧ u j ≤ mWeight U j) ∧
      (∀ y : Fin L → ℝ, (∀ j, 0 ≤ y j) → bReal P U y ≤ ∑ j : Fin L, u j * y j) ∧
      u ⟨0, hL⟩ = bReal P U (fun j => if j = ⟨0, hL⟩ then 1 else 0) ∧
      (∀ {m n : ℕ}, 1 ≤ m → ∀ (loc : Fin n → Option V) (dim : Fin n → ℕ)
        (hdim : ∀ i, 0 < dim i) (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
        (hE : ∀ j, ∃ a, entries j a ≠ 0) (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0)
        {i₀ : Fin L} {idx : Fin m → Fin L},
        U i₀ = ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩ →
        (∀ j, U (idx j) = ⟨n, loc, dim, hdim, entries j, hE j⟩) →
        u i₀ ≤ Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ u (idx j))) ∧
      (∀ {j : Fin L} {T : PlacedTensor V}, U j = mapTensorLoc some T → u j = P T) ∧
      (∀ {j₁ j₂ : Fin L}, IsLocalImage (U j₁) (U j₂) → u j₂ ≤ u j₁) ∧
      (∀ {j₁ j₂ j₁₂ : Fin L}, U j₁₂ = tensorProd (U j₁) (U j₂) → u j₁₂ = u j₁ + u j₂) := by
  let x_r : ℕ → Fin L → ℝ := fun r j => if j = ⟨0, hL⟩ then 1 else 1 / ((r : ℝ) + 1)
  have hx_r : ∀ r j, 0 < x_r r j := fun r j => by
    dsimp [x_r]; split_ifs <;> positivity
  have hex : ∀ r : ℕ, ∃ u : Fin L → ℝ,
      (∀ j, 0 ≤ u j ∧ u j ≤ mWeight U j) ∧
      (∀ y : Fin L → ℝ, (∀ j, 0 ≤ y j) → bReal P U y ≤ ∑ j : Fin L, u j * y j) ∧
      ∑ j : Fin L, u j * x_r r j = bReal P U (x_r r) :=
    fun r => extPrice_at_x hP hL U (x_r r) (hx_r r)
  choose u_r hu_bd hu_ge hu_eq using hex
  obtain ⟨φ, hφ_mono, hφ_lim⟩ :=
    diag_subseq_countable u_r (fun _ => 0) (mWeight U) hu_bd
  let u : Fin L → ℝ := fun j => Classical.choose (hφ_lim j)
  have hu_lim : ∀ j : Fin L, Filter.Tendsto (fun k => u_r (φ k) j) Filter.atTop (nhds (u j)) :=
    fun j => Classical.choose_spec (hφ_lim j)
  refine ⟨u, fun j => ?_, fun y hy => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨ge_of_tendsto (hu_lim j) (Filter.Eventually.of_forall fun k => (hu_bd (φ k) j).1),
      le_of_tendsto (hu_lim j) (Filter.Eventually.of_forall fun k => (hu_bd (φ k) j).2)⟩
  · exact ge_of_tendsto (tendsto_finsetSum Finset.univ fun j _ => (hu_lim j).mul_const (y j))
      (Filter.Eventually.of_forall fun k => hu_ge (φ k) y hy)
  · let e₀ : Fin L → ℝ := fun j => if j = ⟨0, hL⟩ then 1 else 0
    have he₀ : ∀ j, 0 ≤ e₀ j := fun j => by dsimp [e₀]; split_ifs <;> norm_num
    have hinv : Filter.Tendsto (fun k : ℕ => 1 / (((φ k : ℕ) : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      rw [Filter.eventually_atTop]
      refine ⟨N, fun k hk => ?_⟩
      have hk1 : (N : ℝ) < ((φ k : ℕ) : ℝ) + 1 := by
        have hle : N ≤ φ k := hk.trans (hφ_mono.id_le k)
        exact_mod_cast (by omega : N < φ k + 1)
      have hpos : (0 : ℝ) < ((φ k : ℕ) : ℝ) + 1 := by positivity
      have hdiv : 1 / (((φ k : ℕ) : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hpos]
        rw [div_lt_iff₀ hε] at hN
        nlinarith
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact hdiv
    have hx_lim : ∀ j : Fin L, Filter.Tendsto (fun k => x_r (φ k) j) Filter.atTop (nhds (e₀ j)) :=
      fun j => by
        dsimp [x_r, e₀]
        by_cases hj : j = ⟨0, hL⟩
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          exact hinv
    have hlhs : Filter.Tendsto (fun k => ∑ j : Fin L, u_r (φ k) j * x_r (φ k) j)
        Filter.atTop (nhds (u ⟨0, hL⟩)) := by
      have hsum : ∑ j : Fin L, u j * e₀ j = u ⟨0, hL⟩ := by
        have he : (fun j : Fin L => u j * e₀ j) =
            fun j => if j = ⟨0, hL⟩ then u ⟨0, hL⟩ else 0 := by
          funext j; dsimp [e₀]; split_ifs <;> simp [*]
        simp_rw [he]; simp
      rw [← hsum]
      exact tendsto_finsetSum Finset.univ fun j _ => (hu_lim j).mul (hx_lim j)
    have hrhs_lim : Filter.Tendsto (fun k => bReal P U (x_r (φ k)))
        Filter.atTop (nhds (bReal P U e₀)) := by
      have hupper : Filter.Tendsto
          (fun k => bReal P U e₀ + ∑ j : Fin L,
            (if j = ⟨0, hL⟩ then 0 else 1 / (((φ k : ℕ) : ℝ) + 1)) * mWeight U j)
          Filter.atTop (nhds (bReal P U e₀)) := by
        have h0 : bReal P U e₀ + ∑ _j : Fin L, (0 : ℝ) * mWeight U _j = bReal P U e₀ := by simp
        nth_rw 2 [← h0]
        refine tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j _ => ?_)
        refine Filter.Tendsto.mul_const _ ?_
        by_cases hj : j = ⟨0, hL⟩
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          exact hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun k => bReal_mono hP U fun j => ?_) (fun k => ?_)
      · dsimp [e₀, x_r]
        split_ifs
        · exact le_rfl
        · positivity
      · let d_k : Fin L → ℝ := fun j => if j = ⟨0, hL⟩ then 0 else 1 / (((φ k : ℕ) : ℝ) + 1)
        have hx_split : x_r (φ k) = e₀ + d_k := by
          funext j; dsimp [x_r, e₀, d_k]; split_ifs <;> ring
        rw [hx_split]
        exact bReal_add_le hP U he₀ fun j => by dsimp [d_k]; split_ifs <;> positivity
    have hlhs' : Filter.Tendsto (fun k => bReal P U (x_r (φ k)))
        Filter.atTop (nhds (u ⟨0, hL⟩)) :=
      hlhs.congr fun k => hu_eq (φ k)
    exact tendsto_nhds_unique hlhs' hrhs_lim
  · intro m n hm loc dim hdim entries hE hSum i₀ idx hUi₀ hUidx
    have hZpos : 0 < ∑ j : Fin m, (2 : ℝ) ^ u (idx j) :=
      Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
        ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have htend_rpow : ∀ j : Fin m,
        Filter.Tendsto (fun k => (2 : ℝ) ^ u_r (φ k) (idx j))
          Filter.atTop (nhds ((2 : ℝ) ^ u (idx j))) := fun j =>
      (continuous_const.rpow continuous_id (fun _ => Or.inl (by norm_num))).continuousAt.tendsto
        |>.comp (hu_lim (idx j))
    have htend_sum : Filter.Tendsto (fun k => ∑ j : Fin m, (2 : ℝ) ^ u_r (φ k) (idx j))
        Filter.atTop (nhds (∑ j : Fin m, (2 : ℝ) ^ u (idx j))) :=
      tendsto_finsetSum Finset.univ fun j _ => htend_rpow j
    have htend_log : Filter.Tendsto
        (fun k => Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ u_r (φ k) (idx j)))
        Filter.atTop (nhds (Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ u (idx j)))) := by
      simp only [Real.logb]
      exact ((Real.continuousAt_log hZpos.ne').tendsto.comp htend_sum).div_const (Real.log 2)
    refine le_of_tendsto_of_tendsto (hu_lim i₀) htend_log (Filter.Eventually.of_forall fun k => ?_)
    exact extPrice_sum_log hP hL U (x_r (φ k)) (u_r (φ k)) (hx_r (φ k)) (hu_ge (φ k))
      (hu_eq (φ k)) hm loc dim hdim entries hE hSum hUi₀ hUidx
  · intro j T hUj
    have hconst : ∀ k, u_r (φ k) j = P T := fun k =>
      extPrice_mapTensorLoc_some hP U (x_r (φ k)) (u_r (φ k)) (hx_r (φ k))
        (hu_ge (φ k)) (hu_eq (φ k)) hUj
    exact tendsto_nhds_unique (hu_lim j) (tendsto_const_nhds.congr fun k => (hconst k).symm)
  · intro j₁ j₂ himg
    exact le_of_tendsto_of_tendsto (hu_lim j₂) (hu_lim j₁) (Filter.Eventually.of_forall fun k =>
      extPrice_localImage_le hP hL U (x_r (φ k)) (u_r (φ k)) (hx_r (φ k))
        (hu_ge (φ k)) (hu_eq (φ k)) himg)
  · intro j₁ j₂ j₁₂ htp
    have heq_t : Filter.Tendsto (fun k => u_r (φ k) j₁ + u_r (φ k) j₂)
        Filter.atTop (nhds (u j₁ + u j₂)) := (hu_lim j₁).add (hu_lim j₂)
    have hlim' : Filter.Tendsto (fun k => u_r (φ k) j₁ + u_r (φ k) j₂)
        Filter.atTop (nhds (u j₁₂)) := (hu_lim j₁₂).congr fun k =>
      extPrice_tensorProd_add hP hL U (x_r (φ k)) (u_r (φ k)) (hx_r (φ k))
        (hu_ge (φ k)) (hu_eq (φ k)) htp
    exact tendsto_nhds_unique hlim' heq_t

noncomputable def B_star {V : Type*} (P : PlacedTensor V → ℝ)
    (T : PlacedTensor (Option V)) : ℝ :=
  bInf P (fun _ : Fin 1 => T) (fun _ => 1)

private lemma bReal_e0_eq_B_star {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) {L : ℕ} (hL : 1 ≤ L)
    (U : Fin L → PlacedTensor (Option V)) :
    bReal P U (fun j => if j = ⟨0, hL⟩ then 1 else 0) = B_star P (U ⟨0, hL⟩) := by
  let e₀Nat : Fin L → ℕ := fun j => if j = ⟨0, hL⟩ then 1 else 0
  have heq : (fun j => if j = (⟨0, hL⟩ : Fin L) then (1 : ℝ) else 0) =
      fun j => (e₀Nat j : ℝ) := by
    funext j; dsimp [e₀Nat]; split_ifs <;> simp
  rw [heq, bReal_of_nat hP U e₀Nat]
  dsimp only [B_star, bInf]
  congr 1; funext ⟨k, hk⟩
  congr 1
  have hp : (tensorList U (k • e₀Nat)).Perm
      (tensorList (fun _ : Fin 1 => U ⟨0, hL⟩) (k • fun _ => 1)) := by
    have hs := tensorList_split_single U (k • e₀Nat) ⟨0, hL⟩
    have hz : tensorList U (Function.update (k • e₀Nat) ⟨0, hL⟩ 0) = [] := by
      dsimp [tensorList]; rw [List.flatMap_eq_nil_iff]
      intro j _; by_cases hj : j = ⟨0, hL⟩ <;> simp [e₀Nat, hj]
    have hrep : tensorList (fun _ : Fin 1 => U ⟨0, hL⟩) (k • fun _ => 1) =
        List.replicate k (U ⟨0, hL⟩) := by
      simp [tensorList, List.finRange_succ, List.finRange_zero]
    rw [hz, List.append_nil] at hs
    have hk0 : (k • e₀Nat) ⟨0, hL⟩ = k := by simp [e₀Nat]
    rwa [hk0, ← hrep] at hs
  exact le_antisymm
    (B_raw_mono hP (isLocalImage_tensorPow_perm hp.symm))
    (B_raw_mono hP (isLocalImage_tensorPow_perm hp))

private lemma one_site_extension_wire_tri {Y : Type*}
    (Q : PlacedTensor Y → ℝ) (hlocal : ∀ T₁ T₂, IsLocalImage T₁ T₂ → Q T₂ ≤ Q T₁)
    (hadd : ∀ T₁ T₂, Q (tensorProd T₁ T₂) = Q T₁ + Q T₂)
    (u v w : Y) :
    Q (wireTensor u w 1) ≤ Q (wireTensor u v 1) + Q (wireTensor v w 1) := by
  classical
  let T₁ := tensorProd (wireTensor u v 1) (wireTensor v w 1)
  let T₂ := wireTensor u w 1
  have himg : IsLocalImage T₁ T₂ := by
    let supp : Finset Y := {u, v, w}
    have hu : u ∈ supp := by simp [supp]
    have hv : v ∈ supp := by simp [supp]
    have hw : w ∈ supp := by simp [supp]
    let i0 : Fin T₁.numLegs := Fin.castAdd 2 (0 : Fin 2)
    let i1 : Fin T₁.numLegs := Fin.castAdd 2 (1 : Fin 2)
    let i2 : Fin T₁.numLegs := Fin.natAdd 2 (0 : Fin 2)
    let i3 : Fin T₁.numLegs := Fin.natAdd 2 (1 : Fin 2)
    let i0' : Fin T₂.numLegs := (0 : Fin 2)
    let i1' : Fin T₂.numLegs := (1 : Fin 2)
    have h0 : T₁.loc i0 = u := rfl
    have h1 : T₁.loc i1 = v := rfl
    have h2 : T₁.loc i2 = v := rfl
    have h3 : T₁.loc i3 = w := rfl
    have h0' : T₂.loc i0' = u := rfl
    have h1' : T₂.loc i1' = w := rfl
    let M : (y : Y) →
        (((j : {j : Fin T₂.numLegs // T₂.loc j = y}) → Fin (T₂.dim j.1)) →
          ((i : {i : Fin T₁.numLegs // T₁.loc i = y}) → Fin (T₁.dim i.1)) → ZMod 2) :=
      fun y b a =>
        (if hy : y = u then
          if (b ⟨i0', h0'.trans hy.symm⟩).val = (a ⟨i0, h0.trans hy.symm⟩).val
          then 1 else 0 else 1) *
        (if hy : y = v then
          if (a ⟨i1, h1.trans hy.symm⟩).val = (a ⟨i2, h2.trans hy.symm⟩).val
          then 1 else 0 else 1) *
        (if hy : y = w then
          if (b ⟨i1', h1'.trans hy.symm⟩).val = (a ⟨i3, h3.trans hy.symm⟩).val
          then 1 else 0 else 1)
    refine ⟨supp, ?_, ?_, M, fun b => ?_⟩
    · intro i
      dsimp only [T₁, tensorProd] at i ⊢
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) i
      · rw [Fin.append_left]
        dsimp only [wireTensor] at j₁ ⊢
        fin_cases j₁
        · exact hu
        · exact hv
      · rw [Fin.append_right]
        dsimp only [wireTensor] at j₂ ⊢
        fin_cases j₂
        · exact hv
        · exact hw
    · intro j
      dsimp only [T₂, wireTensor] at j ⊢
      fin_cases j
      · exact hu
      · exact hw
    · have hprod : ∀ a : (i : Fin T₁.numLegs) → Fin (T₁.dim i),
          (∏ y ∈ supp, M y (fun j => b j.1) (fun i => a i.1)) =
          (if (b i0').val = (a i0).val then 1 else 0) *
          (if (a i1).val = (a i2).val then 1 else 0) *
          (if (b i1').val = (a i3).val then 1 else 0) :=
          fun a => by
        dsimp only [M]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        congr 1
        · congr 1
          · rw [Finset.prod_eq_single u (fun y _ hy => dif_neg hy) (fun h => absurd hu h),
              dif_pos rfl]
          · rw [Finset.prod_eq_single v (fun y _ hy => dif_neg hy) (fun h => absurd hv h),
              dif_pos rfl]
        · rw [Finset.prod_eq_single w (fun y _ hy => dif_neg hy) (fun h => absurd hw h),
            dif_pos rfl]
      simp_rw [hprod]
      let target : (i : Fin T₁.numLegs) → Fin (T₁.dim i) :=
        Fin.addCases (motive := fun i => Fin (T₁.dim i))
          (fun i => Fin.cast (by fin_cases i <;> rfl) (b i0'))
          (fun i => Fin.cast (by fin_cases i <;> rfl)
            (b (if (i : ℕ) = 0 then i0' else i1')))
      have hT₁_eq : ∀ x : (i : Fin T₁.numLegs) → Fin (T₁.dim i),
          T₁.entry x =
            (if (x i0).val = (x i1).val then (1 : ZMod 2) else 0) *
            (if (x i2).val = (x i3).val then (1 : ZMod 2) else 0) := fun _ => rfl
      have ht0 : (target i0).val = (b i0').val := by
        dsimp only [target, i0, T₁, tensorProd, wireTensor]
        rw [Fin.addCases_left]; rfl
      have ht1 : (target i1).val = (b i0').val := by
        dsimp only [target, i1, T₁, tensorProd, wireTensor]
        rw [Fin.addCases_left]; rfl
      have ht2 : (target i2).val = (b i0').val := by
        dsimp only [target, i2, T₁, tensorProd, wireTensor]
        rw [Fin.addCases_right]; rfl
      have ht3 : (target i3).val = (b i1').val := by
        dsimp only [target, i3, T₁, tensorProd, wireTensor]
        rw [Fin.addCases_right]; rfl
      have hterm : ∀ a : (i : Fin T₁.numLegs) → Fin (T₁.dim i),
          T₁.entry a *
            ((if (b i0').val = (a i0).val then 1 else 0) *
            (if (a i1).val = (a i2).val then 1 else 0) *
            (if (b i1').val = (a i3).val then 1 else 0)) =
          if (b i0').val = (b i1').val ∧ a = target then 1 else 0 := fun a => by
        rw [hT₁_eq a]
        by_cases ha : a = target
        · subst ha
          rw [ht0, ht1, ht2, ht3, if_pos rfl, one_mul, if_pos rfl, mul_one]
          by_cases hb : (b i0').val = (b i1').val
          · rw [if_pos hb, mul_one, mul_one, if_pos ⟨hb, rfl⟩]
          · rw [if_neg hb, mul_one, zero_mul, if_neg (fun h => hb h.1)]
        · conv_rhs => rw [if_neg (fun h => ha h.2)]
          by_cases h01 : (a i0).val = (a i1).val
          · by_cases h23 : (a i2).val = (a i3).val
            · by_cases hb0 : (b i0').val = (a i0).val
              · by_cases h12 : (a i1).val = (a i2).val
                · by_cases hb1 : (b i1').val = (a i3).val
                  · exfalso; apply ha; funext i
                    dsimp only [T₁, tensorProd] at i
                    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) i
                    · dsimp only [wireTensor] at j₁
                      fin_cases j₁
                      · exact Fin.ext (hb0.symm.trans ht0.symm)
                      · exact Fin.ext (h01.symm.trans (hb0.symm.trans ht1.symm))
                    · dsimp only [wireTensor] at j₂
                      fin_cases j₂
                      · exact Fin.ext (h12.symm.trans (h01.symm.trans (hb0.symm.trans ht2.symm)))
                      · exact Fin.ext (hb1.symm.trans ht3.symm)
                  · simp [hb1]
                · simp [h12]
              · simp [hb0]
            · simp [h23]
          · simp [h01]
      simp_rw [hterm]
      have hT₂_eq : T₂.entry b = if (b i0').val = (b i1').val then 1 else 0 := rfl
      rw [hT₂_eq]
      by_cases hb : (b i0').val = (b i1').val
      · simp [hb]
      · simp [hb]
  exact (hlocal T₁ T₂ himg).trans_eq (hadd _ _)

lemma one_site_extension_exists {V : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) (T_star : PlacedTensor (Option V)) :
    ∃ (ad : AdmissibleWireMetric (Option V)) (P' : PlacedTensor (Option V) → ℝ),
      (∀ u v : V, ad.distMat (some u) (some v) = dist u v) ∧
      (∀ T : PlacedTensor V, P' (mapTensorLoc some T) = P T) ∧
      P' T_star = B_star P T_star ∧
      (∀ T, 0 ≤ P' T) ∧
      P' (scalarOne (Option V)) = 0 ∧
      (∀ T₁ T₂, P' (tensorProd T₁ T₂) = P' T₁ + P' T₂) ∧
      (∀ T₁ T₂, IsLocalImage T₁ T₂ → P' T₂ ≤ P' T₁) ∧
      (∀ {m n : ℕ}, 1 ≤ m → ∀ (loc : Fin n → Option V) (dim : Fin n → ℕ)
        (hdim : ∀ i, 0 < dim i) (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
        (hE : ∀ j, ∃ a, entries j a ≠ 0)
        (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0),
        P' ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩ ≤
          Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ P' ⟨n, loc, dim, hdim, entries j, hE j⟩)) ∧
      (∀ u v : Option V, P' (wireTensor u v 1) = ad.distMat u v) := by
  classical
  have instOptFin : Finite (Option V) := inferInstance
  let instCPT : Countable (PlacedTensor (Option V)) :=
    @countable_placedTensor (Option V) (@Finite.to_countable (Option V) instOptFin)
  obtain ⟨surj, hsurj⟩ := @exists_surjective_nat (PlacedTensor (Option V))
    ⟨scalarOne (Option V)⟩ instCPT
  let base : ℕ → PlacedTensor (Option V) := fun n => match n with
    | 0 => T_star
    | k + 1 => surj k
  let idxOf : PlacedTensor (Option V) → ℕ := fun T =>
    if _ : T = T_star then 0 else (hsurj T).choose + 1
  have hbase_idx : ∀ T, base (idxOf T) = T := fun T => by
    dsimp [idxOf]
    split_ifs with h
    · exact h.symm
    · exact (hsurj T).choose_spec
  let U_seq : ∀ N : ℕ, Fin (N + 1) → PlacedTensor (Option V) := fun _ j => base j.val
  have hex_N : ∀ N : ℕ, ∃ u : Fin (N + 1) → ℝ,
      (∀ j, 0 ≤ u j ∧ u j ≤ mWeight (U_seq N) j) ∧
      (∀ y : Fin (N + 1) → ℝ, (∀ j, 0 ≤ y j) →
        bReal P (U_seq N) y ≤ ∑ j : Fin (N + 1), u j * y j) ∧
      u ⟨0, Nat.succ_pos N⟩ =
        bReal P (U_seq N) (fun j => if j = ⟨0, Nat.succ_pos N⟩ then 1 else 0) ∧
      (∀ {m n : ℕ}, 1 ≤ m → ∀ (loc : Fin n → Option V) (dim : Fin n → ℕ)
        (hdim : ∀ i, 0 < dim i) (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
        (hE : ∀ j, ∃ a, entries j a ≠ 0) (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0)
        {i₀ : Fin (N + 1)} {idx : Fin m → Fin (N + 1)},
        U_seq N i₀ = ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩ →
        (∀ j, U_seq N (idx j) = ⟨n, loc, dim, hdim, entries j, hE j⟩) →
        u i₀ ≤ Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ u (idx j))) ∧
      (∀ {j : Fin (N + 1)} {T : PlacedTensor V},
        U_seq N j = mapTensorLoc some T → u j = P T) ∧
      (∀ {j₁ j₂ : Fin (N + 1)}, IsLocalImage (U_seq N j₁) (U_seq N j₂) → u j₂ ≤ u j₁) ∧
      (∀ {j₁ j₂ j₁₂ : Fin (N + 1)},
        U_seq N j₁₂ = tensorProd (U_seq N j₁) (U_seq N j₂) → u j₁₂ = u j₁ + u j₂) :=
    fun N => extPrice_at_e0 hP (Nat.succ_pos N) (U_seq N)
  choose u_seq hu_bd hu_ge hu_e0 hu_log hu_map hu_local hu_add using hex_N
  let P_seq : ℕ → PlacedTensor (Option V) → ℝ := fun N T =>
    if h : N < idxOf T then 0 else u_seq N ⟨idxOf T, Nat.lt_succ_of_le (not_lt.mp h)⟩
  let upper : PlacedTensor (Option V) → ℝ := fun T => mWeight (fun _ : Fin 1 => T) 0
  have hP_bd : ∀ N T, 0 ≤ P_seq N T ∧ P_seq N T ≤ upper T := fun N T => by
    dsimp [P_seq]
    split_ifs with h
    · exact ⟨le_rfl, mWeight_nonneg _ _⟩
    · have hbd := hu_bd N ⟨idxOf T, Nat.lt_succ_of_le (not_lt.mp h)⟩
      refine ⟨hbd.1, hbd.2.trans_eq ?_⟩
      dsimp only [upper, mWeight]
      have hU_dim : ∀ A B : PlacedTensor (Option V), A = B →
          Real.logb 2 (∏ i : Fin A.numLegs, (A.dim i : ℝ)) =
            Real.logb 2 (∏ i : Fin B.numLegs, (B.dim i : ℝ)) := by
        rintro A _ rfl; rfl
      exact hU_dim _ T (hbase_idx T)
  obtain ⟨φ, hφ_mono, hφ_lim⟩ :=
    @diag_subseq_countable (PlacedTensor (Option V)) instCPT P_seq (fun _ => 0) upper hP_bd
  let P' : PlacedTensor (Option V) → ℝ := fun T => Classical.choose (hφ_lim T)
  have hP'_lim : ∀ T, Filter.Tendsto (fun k => P_seq (φ k) T) Filter.atTop (nhds (P' T)) :=
    fun T => Classical.choose_spec (hφ_lim T)
  have hP'_nn : ∀ T, 0 ≤ P' T := fun T =>
    ge_of_tendsto (hP'_lim T) (Filter.Eventually.of_forall fun k => (hP_bd (φ k) T).1)
  have hP'_star : P' T_star = B_star P T_star := by
    have hconst : ∀ k : ℕ, P_seq (φ k) T_star = B_star P T_star := fun k => by
      have hidx0 : idxOf T_star = 0 := by simp [idxOf]
      have hnot : ¬ φ k < idxOf T_star := by rw [hidx0]; exact Nat.not_lt_zero _
      dsimp only [P_seq]
      rw [dif_neg hnot]
      have hfin : (⟨idxOf T_star, Nat.lt_succ_of_le (not_lt.mp hnot)⟩ : Fin (φ k + 1)) =
          ⟨0, Nat.succ_pos (φ k)⟩ := Fin.ext hidx0
      rw [hfin, hu_e0 (φ k), bReal_e0_eq_B_star hP (Nat.succ_pos (φ k)) (U_seq (φ k))]
    exact tendsto_nhds_unique (hP'_lim T_star) (tendsto_const_nhds.congr fun k => (hconst k).symm)
  have hP'_map : ∀ T : PlacedTensor V, P' (mapTensorLoc some T) = P T := fun T => by
    let T' := mapTensorLoc some T
    have hev : ∀ k : ℕ, idxOf T' ≤ k → P_seq (φ k) T' = P T := fun k hk => by
      have hle : idxOf T' ≤ φ k := hk.trans (hφ_mono.id_le k)
      have hnot : ¬ φ k < idxOf T' := not_lt.mpr hle
      dsimp only [P_seq]
      rw [dif_neg hnot]
      exact hu_map (φ k) (hbase_idx T')
    exact tendsto_nhds_unique (hP'_lim T')
      (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
        ⟨idxOf T', fun k hk => (hev k hk).symm⟩))
  have hP'_one : P' (scalarOne (Option V)) = 0 := by
    rw [← mapTensorLoc_scalarOne some, hP'_map, hP.scalarOne_zero]
  have hP'_add : ∀ T₁ T₂, P' (tensorProd T₁ T₂) = P' T₁ + P' T₂ := fun T₁ T₂ => by
    let T₁₂ := tensorProd T₁ T₂
    let N₀ := max (idxOf T₁) (max (idxOf T₂) (idxOf T₁₂))
    have hev : ∀ k : ℕ, N₀ ≤ k → P_seq (φ k) T₁₂ = P_seq (φ k) T₁ + P_seq (φ k) T₂ := fun k hk => by
      have hle : N₀ ≤ φ k := hk.trans (hφ_mono.id_le k)
      have h1 : ¬ φ k < idxOf T₁ := not_lt.mpr (le_trans (le_max_left _ _) hle)
      have h2 : ¬ φ k < idxOf T₂ :=
        not_lt.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle)
      have h12 : ¬ φ k < idxOf T₁₂ :=
        not_lt.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle)
      dsimp only [P_seq]
      rw [dif_neg h1, dif_neg h2, dif_neg h12]
      have htp : U_seq (φ k) ⟨idxOf T₁₂, Nat.lt_succ_of_le (not_lt.mp h12)⟩ =
          tensorProd (U_seq (φ k) ⟨idxOf T₁, Nat.lt_succ_of_le (not_lt.mp h1)⟩)
            (U_seq (φ k) ⟨idxOf T₂, Nat.lt_succ_of_le (not_lt.mp h2)⟩) := by
        dsimp only [U_seq]
        rw [hbase_idx T₁₂, hbase_idx T₁, hbase_idx T₂]
      exact hu_add (φ k) htp
    have hlim' : Filter.Tendsto (fun k => P_seq (φ k) T₁ + P_seq (φ k) T₂)
        Filter.atTop (nhds (P' T₁ + P' T₂)) := (hP'_lim T₁).add (hP'_lim T₂)
    have hlim'' : Filter.Tendsto (fun k => P_seq (φ k) T₁ + P_seq (φ k) T₂)
        Filter.atTop (nhds (P' T₁₂)) :=
      (hP'_lim T₁₂).congr' (Filter.eventually_atTop.mpr ⟨N₀, fun k hk => hev k hk⟩)
    exact tendsto_nhds_unique hlim'' hlim'
  have hP'_local : ∀ T₁ T₂, IsLocalImage T₁ T₂ → P' T₂ ≤ P' T₁ := fun T₁ T₂ himg => by
    let N₀ := max (idxOf T₁) (idxOf T₂)
    refine le_of_tendsto_of_tendsto (hP'_lim T₂) (hP'_lim T₁)
      (Filter.eventually_atTop.mpr ⟨N₀, fun k hk => ?_⟩)
    have hle : N₀ ≤ φ k := hk.trans (hφ_mono.id_le k)
    have h1 : ¬ φ k < idxOf T₁ := not_lt.mpr (le_trans (le_max_left _ _) hle)
    have h2 : ¬ φ k < idxOf T₂ := not_lt.mpr (le_trans (le_max_right _ _) hle)
    dsimp only [P_seq]
    rw [dif_neg h1, dif_neg h2]
    have himg' : IsLocalImage (U_seq (φ k) ⟨idxOf T₁, Nat.lt_succ_of_le (not_lt.mp h1)⟩)
        (U_seq (φ k) ⟨idxOf T₂, Nat.lt_succ_of_le (not_lt.mp h2)⟩) := by
      dsimp only [U_seq]
      rw [hbase_idx T₁, hbase_idx T₂]; exact himg
    exact hu_local (φ k) himg'
  have hP'_log : ∀ {m n : ℕ}, 1 ≤ m → ∀ (loc : Fin n → Option V) (dim : Fin n → ℕ)
      (hdim : ∀ i, 0 < dim i) (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
      (hE : ∀ j, ∃ a, entries j a ≠ 0)
      (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0),
      P' ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩ ≤
        Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ P' ⟨n, loc, dim, hdim, entries j, hE j⟩) := by
    intro m n hm loc dim hdim entries hE hSum
    let S : PlacedTensor (Option V) :=
      ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩
    let T : Fin m → PlacedTensor (Option V) := fun j => ⟨n, loc, dim, hdim, entries j, hE j⟩
    let N₀ := max (idxOf S) (Finset.univ.sup fun j : Fin m => idxOf (T j))
    have hZpos : 0 < ∑ j : Fin m, (2 : ℝ) ^ P' (T j) :=
      Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
        ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have htend_rpow : ∀ j : Fin m,
        Filter.Tendsto (fun k => (2 : ℝ) ^ P_seq (φ k) (T j))
          Filter.atTop (nhds ((2 : ℝ) ^ P' (T j))) := fun j =>
      (continuous_const.rpow continuous_id (fun _ => Or.inl (by norm_num))).continuousAt.tendsto
        |>.comp (hP'_lim (T j))
    have htend_sum : Filter.Tendsto (fun k => ∑ j : Fin m, (2 : ℝ) ^ P_seq (φ k) (T j))
        Filter.atTop (nhds (∑ j : Fin m, (2 : ℝ) ^ P' (T j))) :=
      tendsto_finsetSum Finset.univ fun j _ => htend_rpow j
    have htend_log : Filter.Tendsto
        (fun k => Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ P_seq (φ k) (T j)))
        Filter.atTop (nhds (Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ P' (T j)))) := by
      simp only [Real.logb]
      exact ((Real.continuousAt_log hZpos.ne').tendsto.comp htend_sum).div_const (Real.log 2)
    refine le_of_tendsto_of_tendsto (hP'_lim S) htend_log
      (Filter.eventually_atTop.mpr ⟨N₀, fun k hk => ?_⟩)
    have hle : N₀ ≤ φ k := hk.trans (hφ_mono.id_le k)
    have hS : ¬ φ k < idxOf S := not_lt.mpr (le_trans (le_max_left _ _) hle)
    have hT : ∀ j : Fin m, ¬ φ k < idxOf (T j) := fun j =>
      not_lt.mpr (le_trans (le_trans (Finset.le_sup (f := fun j : Fin m => idxOf (T j))
        (Finset.mem_univ j)) (le_max_right _ _)) hle)
    dsimp only [P_seq]
    rw [dif_neg hS]
    have hS_eq : U_seq (φ k) ⟨idxOf S, Nat.lt_succ_of_le (not_lt.mp hS)⟩ = S := hbase_idx S
    have hT_eq : ∀ j : Fin m,
        U_seq (φ k) ⟨idxOf (T j), Nat.lt_succ_of_le (not_lt.mp (hT j))⟩ = T j :=
      fun j => hbase_idx (T j)
    have hlog_k := hu_log (φ k) hm loc dim hdim entries hE hSum hS_eq hT_eq
    refine hlog_k.trans_eq ?_
    refine congrArg (Real.logb 2) (Finset.sum_congr rfl fun j _ => ?_)
    congr 1
    rw [dif_neg (hT j)]
  let d' : Option V → Option V → ℝ := fun u v => P' (wireTensor u v 1)
  have hd_zero : ∀ u, d' u u = 0 := fun u => by
    dsimp only [d']
    have heq : mapTensorLoc (fun _ => u) (wireTensor u u 1) = wireTensor u u 1 :=
      placedTensor_eq_of_parts rfl (fun i => by fin_cases i <;> rfl) (fun _ => rfl) (fun _ => rfl)
    have himg : IsLocalImage (scalarOne (Option V)) (wireTensor u u 1) := by
      rw [← heq]; exact isLocalImage_singleSite_from_scalarOne u (wireTensor u u 1)
    exact le_antisymm ((hP'_local _ _ himg).trans_eq hP'_one) (hP'_nn _)
  have hd_symm : ∀ u v, d' u v = d' v u := fun u v => by
    dsimp only [d']
    let e : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) (1 : Fin 2)
    have hswap : ∀ x y : Option V, IsLocalImage (wireTensor x y 1) (wireTensor y x 1) := by
      intro x y
      refine isLocalImage_relabel e (fun j => ?_) (fun _ => rfl) (fun b => ?_)
      · fin_cases j <;> rfl
      · change (if (b (e (0 : Fin 2))).val = (b (e (1 : Fin 2))).val then (1 : ZMod 2) else 0) =
          if (b (0 : Fin 2)).val = (b (1 : Fin 2)).val then 1 else 0
        have he0 : e (0 : Fin 2) = (1 : Fin 2) := rfl
        have he1 : e (1 : Fin 2) = (0 : Fin 2) := rfl
        rw [he0, he1]
        simp only [eq_comm]
    exact le_antisymm (hP'_local _ _ (hswap v u)) (hP'_local _ _ (hswap u v))
  have hd_tri : ∀ u v w, d' u w ≤ d' u v + d' v w := fun u v w =>
    one_site_extension_wire_tri P' hP'_local hP'_add u v w
  let pm : PseudoMetricSpace (Option V) := mkPseudoMetricSpace d' hd_zero hd_symm hd_tri
  have hP'_scale : @ScalePrice (Option V) pm P' 1 :=
    @ScalePrice.mk (Option V) pm P' 1 zero_lt_one hP'_nn hP'_one hP'_add hP'_local
      (fun {m n} hm loc dim hdim entries hE hSum => by
        simpa [one_mul, div_one] using hP'_log hm loc dim hdim entries hE hSum)
      (fun _ _ => rfl)
  let ad : AdmissibleWireMetric (Option V) :=
    @scalePrice_implies_wireAdmissible (Option V) _ _ pm P' hP'_scale
  refine ⟨ad, P', ?_, hP'_map, hP'_star, hP'_nn, hP'_one, hP'_add, hP'_local, hP'_log,
    fun _ _ => rfl⟩
  intro u v
  change P' (wireTensor (some u) (some v) 1) = dist u v
  have hmap : mapTensorLoc some (wireTensor u v 1) = wireTensor (some u) (some v) 1 :=
    placedTensor_eq_of_parts rfl (fun i => by fin_cases i <;> rfl) (fun _ => rfl) (fun _ => rfl)
  rw [← hmap, hP'_map, hP.wire_dist u v]

noncomputable def starTensor {V : Type*} {k : ℕ} (x : Fin k → V) : PlacedTensor (Option V) :=
  tensorPow ((List.finRange k).map fun i => wireTensor (some (x i)) none 1)

private lemma tensorPow_add_of_props {Y : Type*} (Q : PlacedTensor Y → ℝ)
    (h0 : Q (scalarOne Y) = 0) (hadd : ∀ T₁ T₂, Q (tensorProd T₁ T₂) = Q T₁ + Q T₂)
    (L : List (PlacedTensor Y)) : Q (tensorPow L) = (L.map Q).sum := by
  induction L with
  | nil => simp [tensorPow, h0]
  | cons T L ih => simp [tensorPow, hadd, ih]

private lemma sum_map_finRange {k : ℕ} (f : Fin k → ℝ) :
    ((List.finRange k).map f).sum = ∑ i : Fin k, f i := by
  induction k with
  | zero => simp [List.finRange_zero]
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ, ih]
    rfl

lemma starTensor_price {V : Type*} {k : ℕ} (x : Fin k → V)
    (Q : PlacedTensor (Option V) → ℝ)
    (h0 : Q (scalarOne (Option V)) = 0) (hadd : ∀ T₁ T₂, Q (tensorProd T₁ T₂) = Q T₁ + Q T₂) :
    Q (starTensor x) = ∑ i : Fin k, Q (wireTensor (some (x i)) none 1) := by
  dsimp only [starTensor]
  rw [tensorPow_add_of_props Q h0 hadd, List.map_map, sum_map_finRange]
  rfl

private def starGrid {V : Type*} {k : ℕ} (x : Fin k → V) (n : ℕ) : PlacedTensor (Option V) where
  numLegs := k + k
  loc := Fin.append (fun i => some (x i)) (fun _ : Fin k => none)
  dim := fun _ => 2 ^ n
  dim_pos := fun _ => Nat.two_pow_pos n
  entry a :=
    if ∀ i : Fin k, (a (Fin.castAdd k i)).val = (a (Fin.natAdd k i)).val then 1 else 0
  nonZero := ⟨fun _ => ⟨0, Nat.two_pow_pos n⟩, by simp⟩

private lemma isLocalImage_tensorPow_congr {Y : Type*} {α : Type*}
    {f g : α → PlacedTensor Y} (L : List α)
    (h : ∀ x ∈ L, IsLocalImage (f x) (g x)) :
    IsLocalImage (tensorPow (L.map f)) (tensorPow (L.map g)) := by
  induction L with
  | nil => exact isLocalImage_refl _
  | cons x xs ih =>
    simp only [List.map_cons, tensorPow]
    exact isLocalImage_tensorProd_cong (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private lemma isLocalImage_tensorPow_pair {Y : Type*} (L : List (PlacedTensor Y))
    (g : PlacedTensor Y → List (PlacedTensor Y)) :
    IsLocalImage (tensorProd (tensorPow L) (tensorPow (L.map fun T => tensorPow (g T))))
      (tensorPow (L.map fun T => tensorProd T (tensorPow (g T)))) := by
  induction L with
  | nil =>
    simp only [List.map_nil, tensorPow]
    exact (isLocalImage_scalarOne_tensorProd (scalarOne Y)).1
  | cons T L ih =>
    simp only [List.map_cons, tensorPow]
    let B := tensorPow L
    let C := tensorPow (g T)
    let D := tensorPow (L.map fun T' => tensorPow (g T'))
    have h1 := isLocalImage_tensorProd_assoc₁ T B (tensorProd C D)
    have h2 := isLocalImage_tensorProd_cong (isLocalImage_refl T)
      (isLocalImage_tensorProd_assoc₂ B C D)
    have h3 := isLocalImage_tensorProd_cong (isLocalImage_refl T)
      (isLocalImage_tensorProd_cong (isLocalImage_tensorProd_comm B C) (isLocalImage_refl D))
    have h4 := isLocalImage_tensorProd_cong (isLocalImage_refl T)
      (isLocalImage_tensorProd_assoc₁ C B D)
    have h5 := isLocalImage_tensorProd_assoc₂ T C (tensorProd B D)
    have h6 := isLocalImage_tensorProd_cong (isLocalImage_refl (tensorProd T C)) ih
    exact isLocalImage_trans h1 (isLocalImage_trans h2
      (isLocalImage_trans h3 (isLocalImage_trans h4 (isLocalImage_trans h5 h6))))

private lemma isLocalImage_tensorPow_pair_rev {Y : Type*} (L : List (PlacedTensor Y))
    (g : PlacedTensor Y → List (PlacedTensor Y)) :
    IsLocalImage (tensorPow (L.map fun T => tensorProd T (tensorPow (g T))))
      (tensorProd (tensorPow L) (tensorPow (L.map fun T => tensorPow (g T)))) := by
  induction L with
  | nil =>
    simp only [List.map_nil, tensorPow]
    exact (isLocalImage_scalarOne_tensorProd (scalarOne Y)).2
  | cons T L ih =>
    simp only [List.map_cons, tensorPow]
    let B := tensorPow L
    let C := tensorPow (g T)
    let D := tensorPow (L.map fun T' => tensorPow (g T'))
    have h6 := isLocalImage_tensorProd_cong (isLocalImage_refl (tensorProd T C)) ih
    have h5 := isLocalImage_tensorProd_assoc₁ T C (tensorProd B D)
    have h4 := isLocalImage_tensorProd_cong (isLocalImage_refl T)
      (isLocalImage_tensorProd_assoc₂ C B D)
    have h3 := isLocalImage_tensorProd_cong (isLocalImage_refl T)
      (isLocalImage_tensorProd_cong (isLocalImage_tensorProd_comm C B) (isLocalImage_refl D))
    have h2 := isLocalImage_tensorProd_cong (isLocalImage_refl T)
      (isLocalImage_tensorProd_assoc₁ B C D)
    have h1 := isLocalImage_tensorProd_assoc₂ T B (tensorProd C D)
    exact isLocalImage_trans h6 (isLocalImage_trans h5
      (isLocalImage_trans h4 (isLocalImage_trans h3 (isLocalImage_trans h2 h1))))

private lemma isLocalImage_replicate_succ_tensorPow {Y : Type*}
    (L : List (PlacedTensor Y)) (m : ℕ) :
    IsLocalImage (tensorPow (List.replicate (m + 1) (tensorPow L)))
      (tensorPow (L.map fun T => tensorPow (List.replicate (m + 1) T))) ∧
    IsLocalImage (tensorPow (L.map fun T => tensorPow (List.replicate (m + 1) T)))
      (tensorPow (List.replicate (m + 1) (tensorPow L))) := by
  induction m with
  | zero =>
    change IsLocalImage (tensorProd (tensorPow L) (scalarOne Y))
        (tensorPow (L.map fun T => tensorProd T (scalarOne Y))) ∧
      IsLocalImage (tensorPow (L.map fun T => tensorProd T (scalarOne Y)))
        (tensorProd (tensorPow L) (scalarOne Y))
    have h1 : IsLocalImage (tensorProd (tensorPow L) (scalarOne Y)) (tensorPow L) ∧
        IsLocalImage (tensorPow L) (tensorProd (tensorPow L) (scalarOne Y)) :=
      ⟨isLocalImage_trans (isLocalImage_tensorProd_comm _ _)
          (isLocalImage_scalarOne_tensorProd _).1,
        isLocalImage_trans (isLocalImage_scalarOne_tensorProd _).2
          (isLocalImage_tensorProd_comm _ _)⟩
    have h2 : IsLocalImage (tensorPow L)
          (tensorPow (L.map fun T => tensorProd T (scalarOne Y))) ∧
        IsLocalImage (tensorPow (L.map fun T => tensorProd T (scalarOne Y)))
          (tensorPow L) := by
      clear h1
      induction L with
      | nil => exact ⟨isLocalImage_refl _, isLocalImage_refl _⟩
      | cons T L ih =>
        change IsLocalImage (tensorProd T (tensorPow L))
            (tensorProd (tensorProd T (scalarOne Y))
              (tensorPow (L.map fun T => tensorProd T (scalarOne Y)))) ∧
          IsLocalImage (tensorProd (tensorProd T (scalarOne Y))
              (tensorPow (L.map fun T => tensorProd T (scalarOne Y))))
            (tensorProd T (tensorPow L))
        refine ⟨isLocalImage_tensorProd_cong ?_ ih.1, isLocalImage_tensorProd_cong ?_ ih.2⟩
        · exact isLocalImage_trans (isLocalImage_scalarOne_tensorProd T).2
            (isLocalImage_tensorProd_comm _ _)
        · exact isLocalImage_trans (isLocalImage_tensorProd_comm _ _)
            (isLocalImage_scalarOne_tensorProd T).1
    exact ⟨isLocalImage_trans h1.1 h2.1, isLocalImage_trans h2.2 h1.2⟩
  | succ m ih =>
    change IsLocalImage
        (tensorProd (tensorPow L) (tensorPow (List.replicate (m + 1) (tensorPow L))))
        (tensorPow (L.map fun T => tensorProd T (tensorPow (List.replicate (m + 1) T)))) ∧
      IsLocalImage
        (tensorPow (L.map fun T => tensorProd T (tensorPow (List.replicate (m + 1) T))))
        (tensorProd (tensorPow L) (tensorPow (List.replicate (m + 1) (tensorPow L))))
    exact
      ⟨isLocalImage_trans (isLocalImage_tensorProd_cong (isLocalImage_refl _) ih.1)
          (isLocalImage_tensorPow_pair L (fun T => List.replicate (m + 1) T)),
       isLocalImage_trans (isLocalImage_tensorPow_pair_rev L (fun T => List.replicate (m + 1) T))
          (isLocalImage_tensorProd_cong (isLocalImage_refl _) ih.2)⟩

private lemma isLocalImage_replicate_wireTensor {Y : Type*} (u v : Y) (m : ℕ) :
    IsLocalImage (tensorPow (List.replicate (m + 1) (wireTensor u v 1)))
      (wireTensor u v (m + 1)) ∧
    IsLocalImage (wireTensor u v (m + 1))
      (tensorPow (List.replicate (m + 1) (wireTensor u v 1))) := by
  induction m with
  | zero =>
    change IsLocalImage (tensorProd (wireTensor u v 1) (scalarOne Y)) (wireTensor u v 1) ∧
      IsLocalImage (wireTensor u v 1) (tensorProd (wireTensor u v 1) (scalarOne Y))
    exact
      ⟨isLocalImage_trans (isLocalImage_tensorProd_comm _ _)
          (isLocalImage_scalarOne_tensorProd _).1,
       isLocalImage_trans (isLocalImage_scalarOne_tensorProd _).2
          (isLocalImage_tensorProd_comm _ _)⟩
  | succ m ih =>
    change IsLocalImage
        (tensorProd (wireTensor u v 1) (tensorPow (List.replicate (m + 1) (wireTensor u v 1))))
        (wireTensor u v (m + 2)) ∧
      IsLocalImage (wireTensor u v (m + 2))
        (tensorProd (wireTensor u v 1) (tensorPow (List.replicate (m + 1) (wireTensor u v 1))))
    exact
      ⟨isLocalImage_trans (isLocalImage_tensorProd_cong (isLocalImage_refl _) ih.1)
          (wireTensor_split_equiv u v (m + 1)).1,
       isLocalImage_trans (wireTensor_split_equiv u v (m + 1)).2
          (isLocalImage_tensorProd_cong (isLocalImage_refl _) ih.2)⟩

private lemma isLocalImage_finRange_wireTensor_starGrid {V : Type*} {k : ℕ}
    (x : Fin k → V) (n : ℕ) :
    IsLocalImage
      (tensorPow ((List.finRange k).map fun i => wireTensor (some (x i)) none n))
      (starGrid x n) ∧
    IsLocalImage (starGrid x n)
      (tensorPow ((List.finRange k).map fun i => wireTensor (some (x i)) none n)) := by
  induction k with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, tensorPow]
    exact
      ⟨isLocalImage_relabel (Equiv.refl (Fin 0))
          (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun _ => rfl),
       isLocalImage_relabel (Equiv.refl (Fin 0))
          (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun _ => rfl)⟩
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, tensorPow]
    have h1F := isLocalImage_tensorProd_cong
      (isLocalImage_refl (wireTensor (some (x 0)) none n)) (ih (x ∘ Fin.succ)).1
    have h1B := isLocalImage_tensorProd_cong
      (isLocalImage_refl (wireTensor (some (x 0)) none n)) (ih (x ∘ Fin.succ)).2
    let T₁ := tensorProd (wireTensor (some (x 0)) none n) (starGrid (x ∘ Fin.succ) n)
    let T₂ := starGrid x n
    have hn1 : T₁.numLegs = 2 + (k + k) := rfl
    let toF : Fin (2 + (k + k)) → Fin ((k + 1) + (k + 1)) :=
      Fin.addCases
        (fun j : Fin 2 => if j = 0 then Fin.castAdd (k + 1) 0 else Fin.natAdd (k + 1) 0)
        (Fin.addCases
          (fun i : Fin k => Fin.castAdd (k + 1) i.succ)
          (fun i : Fin k => Fin.natAdd (k + 1) i.succ))
    let invF : Fin ((k + 1) + (k + 1)) → Fin (2 + (k + k)) :=
      Fin.addCases
        (Fin.cases (Fin.castAdd (k + k) 0) (fun i => Fin.natAdd 2 (Fin.castAdd k i)))
        (Fin.cases (Fin.castAdd (k + k) 1) (fun i => Fin.natAdd 2 (Fin.natAdd k i)))
    let e0 : Fin (2 + (k + k)) ≃ Fin ((k + 1) + (k + 1)) :=
      { toFun := toF
        invFun := invF
        left_inv := fun a => by
          refine Fin.addCases (fun j => ?_) (fun b => ?_) a
          · fin_cases j
            · dsimp [toF, invF]; rw [Fin.addCases_left, if_pos rfl, Fin.addCases_left]; rfl
            · dsimp [toF, invF]
              rw [Fin.addCases_left, if_neg (by decide), Fin.addCases_right]; rfl
          · refine Fin.addCases (fun i => ?_) (fun i => ?_) b
            · dsimp [toF, invF]
              rw [Fin.addCases_right, Fin.addCases_left, Fin.addCases_left, Fin.cases_succ]
            · dsimp [toF, invF]
              rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right, Fin.cases_succ]
        right_inv := fun b => by
          refine Fin.addCases (fun i => ?_) (fun i => ?_) b
          · refine Fin.cases ?_ (fun i' => ?_) i
            · dsimp [toF, invF]
              rw [Fin.addCases_left, Fin.cases_zero, Fin.addCases_left, if_pos rfl]
            · dsimp [toF, invF]
              rw [Fin.addCases_left, Fin.cases_succ, Fin.addCases_right, Fin.addCases_left]
          · refine Fin.cases ?_ (fun i' => ?_) i
            · dsimp [toF, invF]
              rw [Fin.addCases_right, Fin.cases_zero, Fin.addCases_left, if_neg (by decide)]
            · dsimp [toF, invF]
              rw [Fin.addCases_right, Fin.cases_succ, Fin.addCases_right, Fin.addCases_right] }
    have he0L : e0 (Fin.castAdd (k + k) (0 : Fin 2)) = Fin.castAdd (k + 1) 0 := by
      dsimp [e0, toF]; rw [Fin.addCases_left, if_pos rfl]
    have he0R : e0 (Fin.castAdd (k + k) (1 : Fin 2)) = Fin.natAdd (k + 1) 0 := by
      dsimp [e0, toF]; rw [Fin.addCases_left, if_neg (by decide)]
    have he0SL : ∀ i : Fin k, e0 (Fin.natAdd 2 (Fin.castAdd k i)) =
        Fin.castAdd (k + 1) i.succ := fun i => by
      dsimp [e0, toF]; rw [Fin.addCases_right, Fin.addCases_left]
    have he0SR : ∀ i : Fin k, e0 (Fin.natAdd 2 (Fin.natAdd k i)) =
        Fin.natAdd (k + 1) i.succ := fun i => by
      dsimp [e0, toF]; rw [Fin.addCases_right, Fin.addCases_right]
    let e : Fin T₁.numLegs ≃ Fin T₂.numLegs := (finCongr hn1).trans e0
    have heL : e (Fin.castAdd (k + k) (0 : Fin 2)) = Fin.castAdd (k + 1) 0 :=
      (congrArg e0 (Fin.ext rfl)).trans he0L
    have heR : e (Fin.castAdd (k + k) (1 : Fin 2)) = Fin.natAdd (k + 1) 0 :=
      (congrArg e0 (Fin.ext rfl)).trans he0R
    have heSL : ∀ i : Fin k, e (Fin.natAdd 2 (Fin.castAdd k i)) =
        Fin.castAdd (k + 1) i.succ := fun i => (congrArg e0 (Fin.ext rfl)).trans (he0SL i)
    have heSR : ∀ i : Fin k, e (Fin.natAdd 2 (Fin.natAdd k i)) =
        Fin.natAdd (k + 1) i.succ := fun i => (congrArg e0 (Fin.ext rfl)).trans (he0SR i)
    have hloc0L : T₁.loc (Fin.castAdd (k + k) (0 : Fin 2)) =
        T₂.loc (Fin.castAdd (k + 1) 0) := by
      dsimp [T₁, T₂, tensorProd, starGrid, wireTensor]
      rw [Fin.append_left]; rfl
    have hloc0R : T₁.loc (Fin.castAdd (k + k) (1 : Fin 2)) =
        T₂.loc (Fin.natAdd (k + 1) 0) := by
      dsimp [T₁, T₂, tensorProd, starGrid, wireTensor]
      rw [Fin.append_left, Fin.append_right]; rfl
    have hlocSL : ∀ i' : Fin k, T₁.loc (Fin.natAdd 2 (Fin.castAdd k i')) =
        T₂.loc (Fin.castAdd (k + 1) i'.succ) := fun i' => by
      dsimp [T₁, T₂, tensorProd, starGrid, wireTensor]
      rw [Fin.append_right, Fin.append_left, Fin.append_left]
    have hlocSR : ∀ i' : Fin k, T₁.loc (Fin.natAdd 2 (Fin.natAdd k i')) =
        T₂.loc (Fin.natAdd (k + 1) i'.succ) := fun i' => by
      dsimp [T₁, T₂, tensorProd, starGrid, wireTensor]
      rw [Fin.append_right, Fin.append_right, Fin.append_right]
    have hdim_const : (∀ i : Fin T₁.numLegs, T₁.dim i = 2 ^ n) ∧
        (∀ j : Fin T₂.numLegs, T₂.dim j = 2 ^ n) := by
      constructor
      · intro i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · dsimp [T₁, tensorProd]; rw [Fin.append_left]; rfl
        · dsimp [T₁, tensorProd]; rw [Fin.append_right]; rfl
      · intro j; rfl
    let jL0 : Fin T₁.numLegs := Fin.castAdd (k + k) (0 : Fin 2)
    let jL1 : Fin T₁.numLegs := Fin.castAdd (k + k) (1 : Fin 2)
    let jR0 : Fin k → Fin T₁.numLegs := fun i => Fin.natAdd 2 (Fin.castAdd k i)
    let jR1 : Fin k → Fin T₁.numLegs := fun i => Fin.natAdd 2 (Fin.natAdd k i)
    let kL : Fin (k + 1) → Fin T₂.numLegs := fun i => Fin.castAdd (k + 1) i
    let kR : Fin (k + 1) → Fin T₂.numLegs := fun i => Fin.natAdd (k + 1) i
    have hT₁_ent : ∀ a : (i : Fin T₁.numLegs) → Fin (T₁.dim i),
        T₁.entry a =
          (if (a jL0).val = (a jL1).val then (1 : ZMod 2) else 0) *
          (if ∀ i : Fin k, (a (jR0 i)).val = (a (jR1 i)).val then 1 else 0) :=
      fun _ => rfl
    have hT₂_ent : ∀ b : (j : Fin T₂.numLegs) → Fin (T₂.dim j),
        T₂.entry b =
          if ∀ i : Fin (k + 1), (b (kL i)).val = (b (kR i)).val then 1 else 0 :=
      fun _ => rfl
    have h2F : IsLocalImage T₁ T₂ := by
      refine isLocalImage_relabel e (fun j => ?_) (fun j => ?_) (fun b => ?_)
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · refine Fin.cases ?_ (fun i' => ?_) i
          · rw [e.symm_apply_eq.mpr heL.symm]; exact hloc0L
          · rw [e.symm_apply_eq.mpr (heSL i').symm]; exact hlocSL i'
        · refine Fin.cases ?_ (fun i' => ?_) i
          · rw [e.symm_apply_eq.mpr heR.symm]; exact hloc0R
          · rw [e.symm_apply_eq.mpr (heSR i').symm]; exact hlocSR i'
      · exact (hdim_const.1 (e.symm j)).trans (hdim_const.2 j).symm
      · rw [hT₁_ent, hT₂_ent]
        simp only [Fin.val_cast]
        have h0' : (b (e jL0)).val = (b (kL 0)).val := congrArg (fun p => (b p).val) heL
        have h1' : (b (e jL1)).val = (b (kR 0)).val := congrArg (fun p => (b p).val) heR
        have hS0 : ∀ i, (b (e (jR0 i))).val = (b (kL i.succ)).val :=
          fun i => congrArg (fun p => (b p).val) (heSL i)
        have hS1 : ∀ i, (b (e (jR1 i))).val = (b (kR i.succ)).val :=
          fun i => congrArg (fun p => (b p).val) (heSR i)
        have hiff :
            ((b (e jL0)).val = (b (e jL1)).val ∧
              ∀ i : Fin k, (b (e (jR0 i))).val = (b (e (jR1 i))).val) ↔
              (∀ i : Fin (k + 1), (b (kL i)).val = (b (kR i)).val) := by
          rw [Fin.forall_fin_succ, h0', h1']
          simp_rw [hS0, hS1]
        by_cases h0 : (b (e jL0)).val = (b (e jL1)).val
        · by_cases hS : ∀ i : Fin k, (b (e (jR0 i))).val = (b (e (jR1 i))).val
          · rw [if_pos h0, if_pos hS, if_pos (hiff.mp ⟨h0, hS⟩), mul_one]
          · rw [if_pos h0, if_neg hS, if_neg (fun h => hS (hiff.mpr h).2), mul_zero]
        · rw [if_neg h0, if_neg (fun h => h0 (hiff.mpr h).1), zero_mul]
    have h2B : IsLocalImage T₂ T₁ := by
      refine isLocalImage_relabel e.symm (fun j => ?_) (fun j => ?_) (fun b => ?_)
      · refine Fin.addCases (fun i => ?_) (fun b' => ?_) j
        · fin_cases i
          · change T₂.loc (e (Fin.castAdd (k + k) (0 : Fin 2))) = _
            rw [heL]; exact hloc0L.symm
          · change T₂.loc (e (Fin.castAdd (k + k) (1 : Fin 2))) = _
            rw [heR]; exact hloc0R.symm
        · refine Fin.addCases (fun i' => ?_) (fun i' => ?_) b'
          · change T₂.loc (e (Fin.natAdd 2 (Fin.castAdd k i'))) = _
            rw [heSL]; exact (hlocSL i').symm
          · change T₂.loc (e (Fin.natAdd 2 (Fin.natAdd k i'))) = _
            rw [heSR]; exact (hlocSR i').symm
      · change T₂.dim (e j) = T₁.dim j
        exact (hdim_const.2 (e j)).trans (hdim_const.1 j).symm
      · have heL_symm : e.symm (kL 0) = jL0 := e.symm_apply_eq.mpr heL.symm
        have heR_symm : e.symm (kR 0) = jL1 := e.symm_apply_eq.mpr heR.symm
        have heSL_symm : ∀ i : Fin k, e.symm (kL i.succ) = jR0 i :=
          fun i => e.symm_apply_eq.mpr (heSL i).symm
        have heSR_symm : ∀ i : Fin k, e.symm (kR i.succ) = jR1 i :=
          fun i => e.symm_apply_eq.mpr (heSR i).symm
        rw [hT₂_ent, hT₁_ent]
        simp only [Fin.val_cast]
        have h0B : (b (e.symm (kL 0))).val = (b jL0).val :=
          congrArg (fun p => (b p).val) heL_symm
        have h1B : (b (e.symm (kR 0))).val = (b jL1).val :=
          congrArg (fun p => (b p).val) heR_symm
        have hSB0 : ∀ i, (b (e.symm (kL i.succ))).val = (b (jR0 i)).val :=
          fun i => congrArg (fun p => (b p).val) (heSL_symm i)
        have hSB1 : ∀ i, (b (e.symm (kR i.succ))).val = (b (jR1 i)).val :=
          fun i => congrArg (fun p => (b p).val) (heSR_symm i)
        have hiffB :
            (∀ i : Fin (k + 1), (b (e.symm (kL i))).val = (b (e.symm (kR i))).val) ↔
              ((b jL0).val = (b jL1).val ∧
                ∀ i : Fin k, (b (jR0 i)).val = (b (jR1 i)).val) := by
          rw [Fin.forall_fin_succ, h0B, h1B]
          simp_rw [hSB0, hSB1]
        by_cases h0 : (b jL0).val = (b jL1).val
        · by_cases hS : ∀ i : Fin k, (b (jR0 i)).val = (b (jR1 i)).val
          · rw [if_pos (hiffB.mpr ⟨h0, hS⟩), if_pos h0, if_pos hS, mul_one]
          · rw [if_neg (fun h => hS (hiffB.mp h).2), if_pos h0, if_neg hS, mul_zero]
        · rw [if_neg (fun h => h0 (hiffB.mp h).1), if_neg h0, zero_mul]
    exact ⟨isLocalImage_trans h1F h2F, isLocalImage_trans h2B h1B⟩

lemma B_star_le_of_kLegTensor {V : Type*} [PseudoMetricSpace V]
    {P : PlacedTensor V → ℝ} (hP : ScalePrice V P 1) {k : ℕ} (x : Fin k → V)
    {R : ℝ} (hbd : ∀ (n : ℕ), 1 ≤ n →
      ∀ (A : (Fin k → Fin (2 ^ n)) → ZMod 2) (hA : ∃ a, A a ≠ 0),
        P (kLegTensor x n A hA) ≤ (n : ℝ) * R) :
    B_star P (starTensor x) ≤ R := by
  classical
  refine ciSup_le ?_
  rintro ⟨n, hn⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
  rw [div_le_iff₀ hn_pos]
  refine csSup_le (B_raw_set_nonempty hP _) ?_
  rintro _ ⟨res, himg, rfl⟩
  have hrep : tensorList (fun _ : Fin 1 => starTensor x) ((m + 1) • fun _ => 1) =
      List.replicate (m + 1) (starTensor x) := by
    simp [tensorList, List.finRange_succ, List.finRange_zero]
  rw [hrep] at himg
  have hstep1 : IsLocalImage (starGrid x (m + 1))
      (tensorPow (List.replicate (m + 1) (starTensor x))) := by
    have h1 := (isLocalImage_replicate_succ_tensorPow
      ((List.finRange k).map fun i => wireTensor (some (x i)) none 1) m).2
    rw [List.map_map] at h1
    have h2 : IsLocalImage
        (tensorPow ((List.finRange k).map fun i => wireTensor (some (x i)) none (m + 1)))
        (tensorPow ((List.finRange k).map fun i =>
          tensorPow (List.replicate (m + 1) (wireTensor (some (x i)) none 1)))) :=
      isLocalImage_tensorPow_congr (List.finRange k) fun i _ =>
        (isLocalImage_replicate_wireTensor (some (x i)) none m).2
    exact isLocalImage_trans (isLocalImage_finRange_wireTensor_starGrid x (m + 1)).2
      (isLocalImage_trans h2 h1)
  have hgrid := isLocalImage_trans hstep1 himg
  rcases hgrid with ⟨supp, hs_in, hs_out, M, hM⟩
  let G := starGrid x (m + 1)
  let suppV : Finset V := supp.preimage some (fun _ _ _ _ h => Option.some.inj h)
  let liftC : (Fin k → Fin (2 ^ (m + 1))) →
      ((i : Fin G.numLegs) → Fin (G.dim i)) :=
    fun c i => Fin.addCases (motive := fun _ => Fin (2 ^ (m + 1))) c c i
  have hG_some_lt : ∀ {v : V} {i : Fin G.numLegs}, G.loc i = some v → i.val < k := by
    intro v i hi
    by_contra hnot
    have hik : k ≤ i.val := not_lt.mp hnot
    have hGk : G.numLegs = k + k := rfl
    have hi_eq : i = Fin.natAdd k
        ⟨i.val - k, Nat.sub_lt_left_of_lt_add hik (Nat.lt_of_lt_of_eq i.isLt hGk)⟩ := by
      ext; simp [hik]
    rw [hi_eq] at hi
    dsimp only [G, starGrid] at hi
    rw [Fin.append_right] at hi
    cases hi
  let A : (Fin k → Fin (2 ^ (m + 1))) → ZMod 2 := fun c =>
    if h : none ∈ supp then
      M none (fun j => False.elim (by have hj := j.2; dsimp [mapTensorLoc] at hj; cases hj))
        (fun i => liftC c i.1)
    else 1
  have hres_decomp : ∀ b : (j : Fin res.numLegs) → Fin (res.dim j),
      res.entry b = ∑ c : Fin k → Fin (2 ^ (m + 1)),
        A c * ∏ v ∈ suppV,
          M (some v)
            (fun j => Fin.cast rfl (b j.1))
            (fun i => Fin.cast rfl (c ⟨i.1.val, hG_some_lt i.2⟩)) := fun b => by
    change (mapTensorLoc some res).entry b = _
    rw [hM b]
    let eSplit : ((i : Fin (k + k)) → Fin (2 ^ (m + 1))) ≃
        ((Fin k → Fin (2 ^ (m + 1))) × (Fin k → Fin (2 ^ (m + 1)))) :=
      { toFun := fun a => (fun t => a (Fin.castAdd k t), fun t => a (Fin.natAdd k t))
        invFun := fun p => Fin.addCases (motive := fun _ => Fin (2 ^ (m + 1))) p.1 p.2
        left_inv := fun a => by
          funext i
          refine Fin.addCases (fun t => ?_) (fun t => ?_) i
          · dsimp only; rw [Fin.addCases_left]
          · dsimp only; rw [Fin.addCases_right]
        right_inv := fun p => by
          ext1
          · funext t; dsimp only; rw [Fin.addCases_left]
          · funext t; dsimp only; rw [Fin.addCases_right] }
    have hsum_c : (∑ a : (i : Fin G.numLegs) → Fin (G.dim i),
        G.entry a * ∏ y ∈ supp, M y (fun j => b j.1) (fun i => a i.1)) =
        ∑ c : Fin k → Fin (2 ^ (m + 1)),
          ∏ y ∈ supp, M y (fun j => b j.1) (fun i => liftC c i.1) := by
      calc ∑ a : (i : Fin G.numLegs) → Fin (G.dim i),
            G.entry a * ∏ y ∈ supp, M y (fun j => b j.1) (fun i => a i.1)
        _ = ∑ p : (Fin k → Fin (2 ^ (m + 1))) × (Fin k → Fin (2 ^ (m + 1))),
              G.entry (eSplit.symm p) *
                ∏ y ∈ supp, M y (fun j => b j.1) (fun i => eSplit.symm p i.1) :=
              (Fintype.sum_equiv eSplit.symm _ _ fun _ => rfl).symm
        _ = ∑ c₁ : Fin k → Fin (2 ^ (m + 1)), ∑ c₂ : Fin k → Fin (2 ^ (m + 1)),
              (if c₂ = c₁ then
                ∏ y ∈ supp, M y (fun j => b j.1) (fun i => eSplit.symm (c₁, c₂) i.1)
              else 0) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
              have hG : G.entry (eSplit.symm (c₁, c₂)) = if c₂ = c₁ then 1 else 0 := by
                change (if ∀ i : Fin k,
                    (Fin.addCases (motive := fun _ => Fin (2 ^ (m + 1)))
                      c₁ c₂ (Fin.castAdd k i)).val =
                    (Fin.addCases (motive := fun _ => Fin (2 ^ (m + 1)))
                      c₁ c₂ (Fin.natAdd k i)).val
                  then (1 : ZMod 2) else 0) = if c₂ = c₁ then 1 else 0
                have hiff : (∀ i : Fin k,
                    (Fin.addCases (motive := fun _ => Fin (2 ^ (m + 1)))
                      c₁ c₂ (Fin.castAdd k i)).val =
                    (Fin.addCases (motive := fun _ => Fin (2 ^ (m + 1)))
                      c₁ c₂ (Fin.natAdd k i)).val) ↔ c₂ = c₁ := by
                  constructor
                  · intro h; funext i
                    have hi := h i
                    rw [Fin.addCases_left, Fin.addCases_right] at hi
                    exact Fin.ext hi.symm
                  · rintro rfl i; rw [Fin.addCases_left, Fin.addCases_right]
                by_cases hc : c₂ = c₁
                · rw [if_pos (hiff.mpr hc), if_pos hc]
                · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
              rw [hG, ite_mul, one_mul, zero_mul]
        _ = ∑ c : Fin k → Fin (2 ^ (m + 1)),
              ∏ y ∈ supp, M y (fun j => b j.1) (fun i => liftC c i.1) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              rfl
    rw [hsum_c]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [prod_option_finset supp]
    congr 1
    · by_cases hn : none ∈ supp
      · rw [if_pos hn]
        dsimp only [A]
        rw [dif_pos hn]
        congr 1; funext j
        exact False.elim (by have hj := j.2; dsimp [mapTensorLoc] at hj; cases hj)
      · rw [if_neg hn]; dsimp only [A]; rw [dif_neg hn]
    · refine Finset.prod_congr rfl fun v _ => ?_
      congr 1
      funext i
      have hi_lt : i.1.val < k := hG_some_lt i.2
      have hval : (liftC c i.1).val = (c ⟨i.1.val, hi_lt⟩).val := by
        have hk' : ∀ (j : Fin (k + k)) (hj : j.val < k),
            (Fin.addCases (motive := fun _ => Fin (2 ^ (m + 1))) c c j).val =
              (c ⟨j.val, hj⟩).val := by
          intro j hj
          have hjeq : j = Fin.castAdd k ⟨j.val, hj⟩ := Fin.ext rfl
          conv_lhs => rw [hjeq]
          rw [Fin.addCases_left]
        exact hk' i.1 hi_lt
      exact Fin.ext hval
  have hA : ∃ c : Fin k → Fin (2 ^ (m + 1)), A c ≠ 0 := by
    rcases res.nonZero with ⟨b₀, hb₀⟩
    rw [hres_decomp b₀] at hb₀
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb₀
    exact ⟨c₀, fun h => by simp [h] at hc₀⟩
  let KT := kLegTensor x (m + 1) A hA
  have himg_KT : IsLocalImage KT res := by
    let M_V : (v : V) →
        (((j : {j : Fin res.numLegs // res.loc j = v}) → Fin (res.dim j.1)) →
          ((i : {i : Fin KT.numLegs // KT.loc i = v}) → Fin (KT.dim i.1)) → ZMod 2) :=
      fun v bV cV =>
        M (some v)
          (fun j => Fin.cast rfl (bV ⟨j.1, Option.some.inj j.2⟩))
          (fun i => Fin.cast rfl
            (cV ⟨⟨i.1.val, hG_some_lt i.2⟩, by
              have hi_loc : (starGrid x (m + 1)).loc
                  (Fin.castAdd k ⟨i.1.val, hG_some_lt i.2⟩) = some v :=
                (congrArg (starGrid x (m + 1)).loc
                  (Fin.ext rfl :
                    (Fin.castAdd k ⟨i.1.val, hG_some_lt i.2⟩ :
                      Fin (starGrid x (m + 1)).numLegs) = i.1)).trans i.2
              exact Option.some.inj
                ((Fin.append_left (fun t => some (x t)) (fun _ => none)
                  ⟨i.1.val, hG_some_lt i.2⟩).symm.trans hi_loc)⟩))
    refine ⟨suppV, ?_, ?_, M_V, fun b => ?_⟩
    · intro i
      have hloc_eq : G.loc (Fin.castAdd k i) = some (KT.loc i) :=
        Fin.append_left (fun t => some (x t)) (fun _ => none) i
      exact Finset.mem_preimage.mpr (hloc_eq ▸ hs_in (Fin.castAdd k i))
    · intro j
      exact Finset.mem_preimage.mpr (hs_out j)
    · rw [hres_decomp b]
      rfl
  exact (hP.localImage_le KT res himg_KT).trans ((hbd (m + 1) hn A hA).trans_eq (mul_comm _ R))

/-! ### Section 3C (`geometry.md §5.3`): Compactness Proof of `(11)` & `GeometryBridgeProp` -/

private def prodFinEquiv (m n : ℕ) (hn : 0 < n) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := ⟨p.1.val * n + p.2.val, by
    have h1 : p.1.val * n + p.2.val < p.1.val * n + n := Nat.add_lt_add_left p.2.isLt _
    calc p.1.val * n + p.2.val < (p.1.val + 1) * n := h1.trans_eq (Nat.succ_mul _ _).symm
      _ ≤ m * n := Nat.mul_le_mul_right n p.1.isLt⟩
  invFun c := (⟨c.val / n, Nat.div_lt_of_lt_mul (c.isLt.trans_eq (mul_comm m n))⟩,
    ⟨c.val % n, Nat.mod_lt _ hn⟩)
  left_inv p := by
    ext
    · exact Nat.le_antisymm
        (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by nlinarith [p.2.isLt])))
        ((Nat.le_div_iff_mul_le hn).mpr (Nat.le_add_right _ _))
    · simp [Nat.mod_eq_of_lt p.2.isLt]
  right_inv c := Fin.ext (by
    change (c.val / n) * n + c.val % n = c.val
    rw [mul_comm, Nat.div_add_mod])

private def basePackEquiv (B : ℕ) (hB : 0 < B) : ∀ q : ℕ, (Fin q → Fin B) ≃ Fin (B ^ q)
  | 0 =>
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ r => Fin.elim0 r
      left_inv := fun f => funext fun r => Fin.elim0 r
      right_inv := fun c => Fin.ext (Nat.lt_one_iff.mp (by simpa using c.isLt)).symm }
  | q + 1 =>
    let ih := basePackEquiv B hB q
    let eP := prodFinEquiv B (B ^ q) (Nat.pow_pos hB)
    { toFun := fun f => Fin.cast (pow_succ' B q).symm (eP (f 0, ih fun r => f r.succ))
      invFun := fun c =>
        let p := eP.symm (Fin.cast (pow_succ' B q) c)
        Fin.cases p.1 (ih.symm p.2)
      left_inv := fun f => funext fun r => by
        refine Fin.cases ?_ (fun r' => ?_) r
        · simp [eP.symm_apply_apply]
        · simp [eP.symm_apply_apply, ih.symm_apply_apply]
      right_inv := fun c => Fin.ext (by
        simp [ih.apply_symm_apply, eP.apply_symm_apply]) }

private def vecPosEquiv : ∀ (q k : ℕ), Fin (vecNumLegs q k) ≃ Fin q × Fin k
  | 0, _ =>
    { toFun := Fin.elim0
      invFun := fun p => Fin.elim0 p.1
      left_inv := fun j => Fin.elim0 j
      right_inv := fun p => Fin.elim0 p.1 }
  | q + 1, k =>
    let ih := vecPosEquiv q k
    { toFun := Fin.addCases
        (fun j => ((ih j).1.castSucc, (ih j).2))
        (fun i => (Fin.last q, i))
      invFun := fun p =>
        Fin.lastCases (motive := fun _ => Fin k → Fin (vecNumLegs q k + k))
          (fun i => Fin.natAdd (vecNumLegs q k) i)
          (fun r i => Fin.castAdd k (ih.symm (r, i))) p.1 p.2
      left_inv := fun j => by
        refine Fin.addCases (fun j₁ => ?_) (fun i => ?_) j
        · dsimp only
          rw [Fin.addCases_left]
          dsimp only
          rw [Fin.lastCases_castSucc, ih.symm_apply_apply]
        · dsimp only
          rw [Fin.addCases_right]
          dsimp only
          rw [Fin.lastCases_last]
      right_inv := fun p => by
        rcases p with ⟨r, i⟩
        refine Fin.lastCases ?_ (fun r' => ?_) r
        · dsimp only
          rw [Fin.lastCases_last, Fin.addCases_right]
        · dsimp only
          rw [Fin.lastCases_castSucc, Fin.addCases_left, ih.apply_symm_apply] }

private lemma vecLoc_vecPosEquiv {Y : Type*} :
    ∀ (q k : ℕ) (x : Fin k → Y) (j : Fin (vecNumLegs q k)),
      vecLoc q k x j = x (vecPosEquiv q k j).2
  | 0, _, _, j => Fin.elim0 j
  | q + 1, k, x, j => by
    refine Fin.addCases (fun j₁ => ?_) (fun i => ?_) j
    · dsimp only [vecLoc, vecPosEquiv, Equiv.coe_fn_mk]
      rw [Fin.append_left, Fin.addCases_left]
      exact vecLoc_vecPosEquiv q k x j₁
    · dsimp only [vecLoc, vecPosEquiv, Equiv.coe_fn_mk]
      rw [Fin.append_right, Fin.addCases_right]

private lemma vecDim_const :
    ∀ (q k D : ℕ) (j : Fin (vecNumLegs q k)), vecDim q k (fun _ => D) j = D
  | 0, _, _, j => Fin.elim0 j
  | q + 1, k, D, j => by
    refine Fin.addCases (fun j₁ => ?_) (fun i => ?_) j
    · dsimp only [vecDim]; rw [Fin.append_left]; exact vecDim_const q k D j₁
    · dsimp only [vecDim]; rw [Fin.append_right]

private lemma vecIndexEquiv_vecPosEquiv_val {k : ℕ} {dim : Fin k → ℕ} :
    ∀ (q : ℕ) (b : (j : Fin (vecNumLegs q k)) → Fin (vecDim q k dim j))
      (r : Fin q) (i : Fin k),
      (vecIndexEquiv q k dim b r i).val = (b ((vecPosEquiv q k).symm (r, i))).val
  | 0, _, r, _ => Fin.elim0 r
  | q + 1, b, r, i => by
    refine Fin.lastCases ?_ (fun r' => ?_) r
    · dsimp only [vecIndexEquiv, vecPosEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      rw [Fin.snoc_last, Fin.lastCases_last]
    · dsimp only [vecIndexEquiv, vecPosEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      rw [Fin.snoc_castSucc, Fin.lastCases_castSucc]
      exact vecIndexEquiv_vecPosEquiv_val q _ r' i

private lemma exists_kLegTensor_pack_le {Y : Type*} [PseudoMetricSpace Y]
    {P : PlacedTensor Y → ℝ} {lam : ℝ} (hP : ScalePrice Y P lam)
    {k a q t : ℕ} (hqa : q * a ≤ t)
    (x : Fin k → Y) (A : (Fin k → Fin (2 ^ a)) → ZMod 2) (hA : ∃ v, A v ≠ 0) :
    ∃ (B : (Fin k → Fin (2 ^ t)) → ZMod 2) (hB : ∃ c, B c ≠ 0),
      (q : ℝ) * P (kLegTensor x a A hA) ≤ P (kLegTensor x t B hB) := by
  classical
  have h2a : 0 < 2 ^ a := Nat.two_pow_pos a
  have hpow : (2 ^ a) ^ q ≤ 2 ^ t := by
    rw [← Nat.pow_mul, mul_comm a q]
    exact Nat.pow_le_pow_right (by norm_num) hqa
  let ePack : (Fin q → Fin (2 ^ a)) ≃ Fin ((2 ^ a) ^ q) := basePackEquiv (2 ^ a) h2a q
  let B : (Fin k → Fin (2 ^ t)) → ZMod 2 := fun c =>
    if hc : ∀ i : Fin k, (c i).val < (2 ^ a) ^ q then
      ∏ r : Fin q, A (fun i => ePack.symm ⟨(c i).val, hc i⟩ r)
    else 0
  have hB : ∃ c, B c ≠ 0 := by
    rcases hA with ⟨v₀, hv₀⟩
    let c₀ : Fin k → Fin (2 ^ t) := fun i =>
      ⟨(ePack fun _ => v₀ i).val, lt_of_lt_of_le (ePack _).isLt hpow⟩
    have hc₀ : ∀ i : Fin k, (c₀ i).val < (2 ^ a) ^ q := fun i => (ePack _).isLt
    refine ⟨c₀, ?_⟩
    dsimp only [B]
    rw [dif_pos hc₀]
    have hconst : (fun r : Fin q => A (fun i => ePack.symm ⟨(c₀ i).val, hc₀ i⟩ r)) =
        fun _ => A v₀ := by
      funext r
      congr 1
      funext i
      have hfin : (⟨(c₀ i).val, hc₀ i⟩ : Fin ((2 ^ a) ^ q)) = ePack (fun _ => v₀ i) :=
        Fin.ext rfl
      rw [hfin, ePack.symm_apply_apply]
    rw [hconst, Finset.prod_const, Finset.card_fin]
    exact pow_ne_zero q hv₀
  let Ts : Fin q → PlacedTensor Y := fun _ => kLegTensor x a A hA
  let VVec := @vecSameFormatTensor Y q k x
    (fun _ => 2 ^ a) (fun _ => h2a) (fun _ => A) (fun _ => hA)
  let KT := kLegTensor x t B hB
  have himg_KT : IsLocalImage KT VVec := by
    let supp : Finset Y := Finset.univ.image x
    let ePos := vecPosEquiv q k
    let packTarget : ((j : Fin VVec.numLegs) → Fin (VVec.dim j)) →
        (i : Fin KT.numLegs) → Fin (KT.dim i) :=
      fun b i =>
        ⟨(ePack fun r : Fin q =>
          Fin.cast (vecDim_const q k (2 ^ a) _) (b (ePos.symm (r, i)))).val,
          lt_of_lt_of_le (ePack _).isLt hpow⟩
    let M : (v : Y) →
        (((j : {j : Fin VVec.numLegs // VVec.loc j = v}) → Fin (VVec.dim j.1)) →
          ((i : {i : Fin KT.numLegs // KT.loc i = v}) → Fin (KT.dim i.1)) → ZMod 2) :=
      fun v bV aV =>
        if ∀ (i : {i : Fin k // x i = v}),
          (aV i).val =
            (ePack fun r : Fin q =>
              Fin.cast (vecDim_const q k (2 ^ a) _)
                (bV ⟨ePos.symm (r, i.1),
                  (vecLoc_vecPosEquiv q k x _).trans (by simp [ePos, i.2])⟩)).val
        then 1 else 0
    refine ⟨supp, ?_, ?_, M, fun b => ?_⟩
    · intro i
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · intro j
      dsimp only [VVec, vecSameFormatTensor] at j ⊢
      rw [vecLoc_vecPosEquiv]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · have hprod : ∀ a : (i : Fin KT.numLegs) → Fin (KT.dim i),
          (∏ v ∈ supp, M v (fun j => b j.1) (fun i => a i.1)) =
          if a = packTarget b then 1 else 0 := fun a => by
        by_cases ha : a = packTarget b
        · rw [if_pos ha]
          refine Finset.prod_eq_one fun v _ => ?_
          dsimp only [M]
          exact if_pos fun i => by rw [ha]
        · rw [if_neg ha]
          have hnot : ¬ ∀ i : Fin k, (a i).val = (packTarget b i).val :=
            fun h => ha (funext fun i => Fin.ext (h i))
          obtain ⟨i₀, hi₀⟩ := not_forall.mp hnot
          refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ i₀)) ?_
          dsimp only [M]
          exact if_neg fun h => hi₀ (h ⟨i₀, rfl⟩)
      simp_rw [hprod, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      have hc : ∀ i : Fin k, (packTarget b i).val < (2 ^ a) ^ q := fun i => (ePack _).isLt
      change VVec.entry b = B (packTarget b)
      dsimp only [B, VVec, vecSameFormatTensor]
      rw [dif_pos hc]
      refine Finset.prod_congr rfl fun r _ => ?_
      congr 1
      funext i
      have hfin : (⟨(packTarget b i).val, hc i⟩ : Fin ((2 ^ a) ^ q)) =
          ePack (fun r' : Fin q =>
            Fin.cast (vecDim_const q k (2 ^ a) _) (b (ePos.symm (r', i)))) :=
        Fin.ext rfl
      rw [hfin, ePack.symm_apply_apply]
      let b' : (j : Fin (vecNumLegs q k)) → Fin (vecDim q k (fun _ => 2 ^ a) j) := b
      exact Fin.ext (vecIndexEquiv_vecPosEquiv_val q b' r i)
  have himg_vec : IsLocalImage VVec (vecTensorProd Ts) :=
    (isLocalImage_vecSameFormat (fun _ => h2a) (fun _ => A) (fun _ => hA)).2
  have hle := hP.localImage_le KT _ (isLocalImage_trans himg_KT himg_vec)
  rw [vecTensorProd_price hP Ts] at hle
  dsimp only [Ts] at hle
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hle
  exact ⟨B, hB, hle⟩

private noncomputable def cat0MidEval {Y : Type*} (C : Geometry.Cat0GeodesicSpace Y)
    {α : Type*} (x : α → Y) : MidExpr α → Y
  | .leaf i => x i
  | .mid l r => C.seg (cat0MidEval C x l) (cat0MidEval C x r) (1 / 2)

private lemma cat0MidEval_dist_le {Y : Type*} (C : Geometry.Cat0GeodesicSpace Y)
    {α : Type*} (x : α → Y) (z : Y) {M : ℝ}
    (hM : ∀ i : α, @dist Y C.toPseudoMetricSpace.toDist z (x i) ≤ M) :
    ∀ e : MidExpr α, @dist Y C.toPseudoMetricSpace.toDist z (cat0MidEval C x e) ≤ M := by
  let _ := C.toPseudoMetricSpace
  intro e
  induction e with
  | leaf i => exact hM i
  | mid l r ihl ihr =>
    have hzz : dist z (C.seg z z (1 / 2)) = 0 := by
      have h1 := C.seg_dist_left z z (s := 1 / 2) (by norm_num) (by norm_num)
      rw [dist_self, mul_zero] at h1
      exact h1
    have h5 := C.seg_convex z z (cat0MidEval C x l) (cat0MidEval C x r)
      (s := 1 / 2) (by norm_num) (by norm_num)
    have htri := dist_triangle z (C.seg z z (1 / 2))
      (C.seg (cat0MidEval C x l) (cat0MidEval C x r) (1 / 2))
    dsimp only [cat0MidEval]
    linarith

private lemma cat0MidEval_diam_le {Y : Type*} (C : Geometry.Cat0GeodesicSpace Y)
    {α : Type*} (x : α → Y) {M : ℝ}
    (hM : ∀ i₁ i₂ : α, @dist Y C.toPseudoMetricSpace.toDist (x i₁) (x i₂) ≤ M)
    (e₁ e₂ : MidExpr α) :
    @dist Y C.toPseudoMetricSpace.toDist (cat0MidEval C x e₁) (cat0MidEval C x e₂) ≤ M := by
  let _ := C.toPseudoMetricSpace
  have hleaf : ∀ i₁ : α, dist (x i₁) (cat0MidEval C x e₂) ≤ M :=
    fun i₁ => cat0MidEval_dist_le C x (x i₁) (hM i₁) e₂
  have hz : ∀ i₁ : α, dist (cat0MidEval C x e₂) (x i₁) ≤ M :=
    fun i₁ => by rw [dist_comm]; exact hleaf i₁
  rw [dist_comm]
  exact cat0MidEval_dist_le C x (cat0MidEval C x e₂) hz e₁

private lemma J_centerSum_nonneg (T : TestSpace) {k : ℕ} (hk : 1 ≤ k) (x : Fin k → T.Carrier) :
    0 ≤ J_centerSum T x :=
  letI := T.cat0.toPseudoMetricSpace
  have _ : Nonempty T.Carrier := ⟨x ⟨0, hk⟩⟩
  le_ciInf fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg

private lemma J_centerSum_le (T : TestSpace) {k : ℕ} (x : Fin k → T.Carrier) (z : T.Carrier) :
    J_centerSum T x ≤ ∑ i : Fin k, @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist z (x i) :=
  letI := T.cat0.toPseudoMetricSpace
  have hbdd : BddBelow (Set.range fun w : T.Carrier => ∑ i : Fin k, dist w (x i)) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Finset.sum_nonneg fun _ _ => dist_nonneg⟩
  ciInf_le hbdd z

private lemma dist_le_J_centerSum (T : TestSpace) {k : ℕ} (x : Fin k → T.Carrier)
    {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) :
    @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist (x i₁) (x i₂) ≤ J_centerSum T x :=
  letI := T.cat0.toPseudoMetricSpace
  have _ : Nonempty T.Carrier := ⟨x i₁⟩
  le_ciInf fun z => by
    have htri : dist (x i₁) (x i₂) ≤ dist z (x i₁) + dist z (x i₂) :=
      dist_triangle_left (x i₁) (x i₂) z
    have hsub : dist z (x i₁) + dist z (x i₂) ≤ ∑ i : Fin k, dist z (x i) := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i₁, i₂})
        (f := fun i => dist z (x i)) (fun _ _ _ => dist_nonneg)
      simpa only [Finset.sum_pair hne] using h
    exact htri.trans hsub

private def starSpanningTree (N : ℕ) : SpanningTree (Fin (N + 1)) where
  root := 0
  parent _ := 0
  level v := if v = 0 then 0 else 1
  root_level := if_pos rfl
  parent_level v hv := by simp [hv]

private lemma starSpanningTree_length_le {N : ℕ} {d : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hd : ∀ u v, d u v ≤ 1) :
    treeLength d (starSpanningTree N) ≤ (N : ℝ) + 1 := by
  dsimp only [treeLength, starSpanningTree]
  have hle : ∑ v ∈ Finset.univ.erase (0 : Fin (N + 1)), d v 0 ≤
      ∑ _v ∈ Finset.univ.erase (0 : Fin (N + 1)), (1 : ℝ) :=
    Finset.sum_le_sum fun v _ => hd v 0
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
  have hcard : (Finset.univ.erase (0 : Fin (N + 1))).card ≤ N + 1 := by
    calc (Finset.univ.erase (0 : Fin (N + 1))).card ≤ (Finset.univ : Finset (Fin (N + 1))).card :=
          Finset.card_le_univ _
      _ = N + 1 := Finset.card_fin (N + 1)
  exact hle.trans (by exact_mod_cast Nat.le_trans hcard le_rfl)

private lemma completion_cat0_proj_sum_le (hS1S2 : S1S2Hypotheses)
    {M : Type*} [pmM : PseudoMetricSpace M] (heq3M : MetricSatisfiesEq3 M)
    (midM : M → M → M)
    (hML : ∀ a b : M, dist a (midM a b) = dist a b / 2)
    (hMR : ∀ a b : M, dist (midM a b) b = dist a b / 2)
    {M' : Type*} [pmM' : PseudoMetricSpace M'] (heq3M' : MetricSatisfiesEq3 M')
    (midM' : M' → M' → M')
    (hM'L : ∀ a b : M', dist a (midM' a b) = dist a b / 2)
    (hM'R : ∀ a b : M', dist (midM' a b) b = dist a b / 2)
    (f₀ : M → M') (hf₀ : ∀ a b : M, dist (f₀ a) (f₀ b) = dist a b)
    (o : M') {k : ℕ} (hk : 1 ≤ k) (x : Fin k → M) :
    let catZ := completionMidpointEq3ToCat0 M hS1S2 heq3M midM hML hMR
    let Z := UniformSpace.Completion M
    ⨅ z : Z, ∑ i : Fin k, @dist Z catZ.toPseudoMetricSpace.toDist z (x i : Z) ≤
      ∑ i : Fin k, dist o (f₀ (x i)) := by
  let catZ := completionMidpointEq3ToCat0 M hS1S2 heq3M midM hML hMR
  let catZ' := completionMidpointEq3ToCat0 M' hS1S2 heq3M' midM' hM'L hM'R
  let Z := UniformSpace.Completion M
  let Z' := UniformSpace.Completion M'
  let f₁ : M → Z' := fun a => (f₀ a : Z')
  have hf₁_iso : Isometry f₁ := Isometry.of_dist_eq fun a b => by
    rw [UniformSpace.Completion.dist_eq, hf₀ a b]
  let ι : Z → Z' := UniformSpace.Completion.extension f₁
  have hι_iso : Isometry ι := hf₁_iso.completion_extension
  have hι_coe : ∀ a : M, ι (a : Z) = (f₀ a : Z') :=
    fun a => UniformSpace.Completion.extension_coe hf₁_iso.uniformContinuous a
  have heq3Z' : MetricSatisfiesEq3 Z' := completion_metricSatisfiesEq3 heq3M'
  have hι_mid : ∀ a b : Z, ι (catZ.seg a b (1 / 2)) = catZ'.seg (ι a) (ι b) (1 / 2) := by
    intro a b
    let m₁ := ι (catZ.seg a b (1 / 2))
    let m₂ := catZ'.seg (ι a) (ι b) (1 / 2)
    have ha1 : dist (ι a) m₁ = dist (ι a) (ι b) / 2 := by
      dsimp only [m₁]
      rw [hι_iso.dist_eq, hι_iso.dist_eq]
      have h := catZ.seg_dist_left a b (s := 1 / 2) (by norm_num) (by norm_num)
      linarith
    have hb1 : dist m₁ (ι b) = dist (ι a) (ι b) / 2 := by
      dsimp only [m₁]
      rw [hι_iso.dist_eq, hι_iso.dist_eq]
      have h := catZ.seg_dist_right a b (s := 1 / 2) (by norm_num) (by norm_num)
      linarith
    have ha2 : dist (ι a) m₂ = dist (ι a) (ι b) / 2 := by
      have h := catZ'.seg_dist_left (ι a) (ι b) (s := 1 / 2) (by norm_num) (by norm_num)
      linarith
    have hb2 : dist m₂ (ι b) = dist (ι a) (ι b) / 2 := by
      have h := catZ'.seg_dist_right (ι a) (ι b) (s := 1 / 2) (by norm_num) (by norm_num)
      linarith
    have h4 := metricSatisfiesEq3_eq4 hS1S2 heq3Z' (ι a) (ι b) m₁ (ι a) (ι b) m₂ ha1 hb1 ha2 hb2
    rw [dist_self, dist_self, add_zero, zero_div] at h4
    exact dist_eq_zero.mp (le_antisymm h4 dist_nonneg)
  let oZ : Z' := (o : Z')
  let I_inf : ℝ := ⨅ z : Z, dist oZ (ι z) ^ 2
  have hbdd : BddBelow (Set.range fun z : Z => dist oZ (ι z) ^ 2) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩
  have h_min : ∀ n : ℕ, ∃ z : Z, dist oZ (ι z) ^ 2 < I_inf + 1 / ((n : ℝ) + 1) := fun n => by
    have _ : Nonempty Z := ⟨(x ⟨0, hk⟩ : Z)⟩
    have hlt : I_inf < I_inf + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    exact exists_lt_of_ciInf_lt hlt
  choose zSeq hzSeq using h_min
  have hz_cauchy : CauchySeq zSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε ^ 2 / 8 by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    let mid_mn := catZ.seg (zSeq m) (zSeq n) (1 / 2)
    have hcat := catZ'.cat0_ineq oZ (ι (zSeq m)) (ι (zSeq n))
      (s := 1 / 2) (by norm_num) (by norm_num)
    rw [← hι_mid (zSeq m) (zSeq n)] at hcat
    have hI_le : I_inf ≤ dist oZ (ι mid_mn) ^ 2 := ciInf_le hbdd mid_mn
    dsimp only [mid_mn] at hI_le
    rw [hι_iso.dist_eq] at hcat
    have hzm := hzSeq m
    have hzn := hzSeq n
    have hsq_lt : dist (zSeq m) (zSeq n) ^ 2 < ε ^ 2 := by
      norm_num at hcat
      have hNpos : 0 < 1 / ((N : ℝ) + 1) := by positivity
      have h4 : dist (zSeq m) (zSeq n) ^ 2 / 4 < 2 * (1 / ((N : ℝ) + 1)) := by linarith
      linarith
    have hpos : 0 ≤ dist (zSeq m) (zSeq n) := dist_nonneg
    nlinarith [sq_nonneg (ε - dist (zSeq m) (zSeq n))]
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hz_cauchy
  have hp_att : dist oZ (ι p) ^ 2 = I_inf := by
    have ht1 : Filter.Tendsto (fun n => dist oZ (ι (zSeq n)) ^ 2) Filter.atTop
        (nhds (dist oZ (ι p) ^ 2)) :=
      ((continuous_const.dist hι_iso.continuous).pow 2).continuousAt.tendsto.comp hp
    have ht0 : Filter.Tendsto (fun n : ℕ => I_inf + 1 / ((n : ℝ) + 1)) Filter.atTop
        (nhds I_inf) := by
      have hdiv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add hdiv
    have hle1 : I_inf ≤ dist oZ (ι p) ^ 2 := ciInf_le hbdd p
    have hle2 : dist oZ (ι p) ^ 2 ≤ I_inf :=
      le_of_tendsto_of_tendsto ht1 ht0 (Filter.Eventually.of_forall fun n => (hzSeq n).le)
    exact le_antisymm hle2 hle1
  have hproj : ∀ w : Z, dist p w ≤ dist oZ (ι w) := fun w => by
    let m : ℕ → Z := fun r => Nat.rec w (fun _ prev => catZ.seg p prev (1 / 2)) r
    have hm_dist : ∀ r : ℕ, dist p (m r) = (1 / 2 : ℝ) ^ r * dist p w := fun r => by
      induction r with
      | zero => simp [m]
      | succ r ih =>
        dsimp only [m]
        rw [catZ.seg_dist_left p (m r) (s := 1 / 2) (by norm_num) (by norm_num), ih]
        ring
    let f : ℕ → ℝ := fun r => dist oZ (ι (m r)) ^ 2 - dist oZ (ι p) ^ 2
    have hf_nn : ∀ r, 0 ≤ f r := fun r => by
      dsimp only [f]
      rw [hp_att]
      linarith [ciInf_le hbdd (m r)]
    have htele : ∀ R : ℕ, (2 : ℝ) ^ R * f R + (1 - (1 / 2 : ℝ) ^ R) * dist p w ^ 2 ≤ f 0 := by
      intro R
      induction R with
      | zero => simp
      | succ R ih =>
        have hcat := catZ'.cat0_ineq oZ (ι p) (ι (m R)) (s := 1 / 2) (by norm_num) (by norm_num)
        rw [← hι_mid p (m R), hι_iso.dist_eq, hm_dist R] at hcat
        change dist oZ (ι (m (R + 1))) ^ 2 ≤ _ at hcat
        have hstep : f (R + 1) ≤ (1 / 2) * f R - (1 / 4) * ((1 / 2 : ℝ) ^ R * dist p w) ^ 2 := by
          dsimp only [f]; linarith
        have hmul : (2 : ℝ) ^ (R + 1) * f (R + 1) + (1 / 2 : ℝ) ^ (R + 1) * dist p w ^ 2 ≤
            (2 : ℝ) ^ R * f R := by
          have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (R + 1) := by positivity
          have hmul0 := mul_le_mul_of_nonneg_left hstep h2pos
          have halg1 : (2 : ℝ) ^ (R + 1) * ((1 / 2 : ℝ) * f R) = (2 : ℝ) ^ R * f R := by
            rw [pow_succ]; ring
          have halg2 : (2 : ℝ) ^ (R + 1) * ((1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ R * dist p w) ^ 2) =
              (1 / 2 : ℝ) ^ (R + 1) * dist p w ^ 2 := by
            have hinv : (2 : ℝ) ^ R * (1 / 2 : ℝ) ^ R = 1 := by
              rw [← mul_pow]; norm_num
            calc (2 : ℝ) ^ (R + 1) * ((1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ R * dist p w) ^ 2)
              _ = ((2 : ℝ) * ((2 : ℝ) ^ R * (1 / 2 : ℝ) ^ R)) * (1 / 4) * (1 / 2 : ℝ) ^ R *
                    dist p w ^ 2 := by rw [pow_succ]; ring
              _ = ((2 : ℝ) * 1) * (1 / 4) * (1 / 2 : ℝ) ^ R * dist p w ^ 2 := by rw [hinv]
              _ = (1 / 2 : ℝ) ^ (R + 1) * dist p w ^ 2 := by rw [pow_succ]; ring
          linarith
        have hrem : (1 - (1 / 2 : ℝ) ^ (R + 1)) * dist p w ^ 2 =
            (1 - (1 / 2 : ℝ) ^ R) * dist p w ^ 2 + (1 / 2 : ℝ) ^ (R + 1) * dist p w ^ 2 := by
          rw [pow_succ]; ring
        linarith
    have hbd_R : ∀ R : ℕ, (1 - (1 / 2 : ℝ) ^ R) * dist p w ^ 2 ≤ dist oZ (ι w) ^ 2 := fun R => by
      have h0 := htele R
      have h2f : 0 ≤ (2 : ℝ) ^ R * f R := mul_nonneg (by positivity) (hf_nn R)
      have hf0 : f 0 ≤ dist oZ (ι w) ^ 2 := by
        dsimp only [f]
        change dist oZ (ι w) ^ 2 - dist oZ (ι p) ^ 2 ≤ dist oZ (ι w) ^ 2
        linarith [sq_nonneg (dist oZ (ι p))]
      linarith
    have htend : Filter.Tendsto (fun R : ℕ => (1 - (1 / 2 : ℝ) ^ R) * dist p w ^ 2)
        Filter.atTop (nhds (dist p w ^ 2)) := by
      have hpow0 : Filter.Tendsto (fun R : ℕ => (1 / 2 : ℝ) ^ R) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0).mul_const (dist p w ^ 2)
    have hsq : dist p w ^ 2 ≤ dist oZ (ι w) ^ 2 :=
      le_of_tendsto htend (Filter.Eventually.of_forall hbd_R)
    have hdpw : 0 ≤ dist p w := dist_nonneg
    have hdoz : 0 ≤ dist oZ (ι w) := dist_nonneg
    nlinarith [sq_nonneg (dist oZ (ι w) - dist p w)]
  have hbdd_Z : BddBelow (Set.range fun z : Z => ∑ i : Fin k, dist z (x i : Z)) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Finset.sum_nonneg fun _ _ => dist_nonneg⟩
  calc ⨅ z : Z, ∑ i : Fin k, dist z (x i : Z)
    _ ≤ ∑ i : Fin k, dist p (x i : Z) := ciInf_le hbdd_Z p
    _ ≤ ∑ i : Fin k, dist oZ (ι (x i : Z)) := Finset.sum_le_sum fun i _ => hproj (x i : Z)
    _ = ∑ i : Fin k, dist o (f₀ (x i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hι_coe (x i), UniformSpace.Completion.dist_eq]

theorem compactness_rank_rate_lower_bound (hS1S2 : S1S2Hypotheses)
    (k : ℕ) (ε : ℝ) (hk : 1 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ (T : TestSpace) (x : Fin k → T.Carrier) (t : ℕ), t₀ ≤ t →
      ∃ (A : (Fin k → Fin (2 ^ t)) → ZMod 2) (hA : ∃ a, A a ≠ 0),
        (1 - ε) * J_centerSum T x ≤ T.price (kLegTensor x t A hA) / (t : ℝ) := by
  classical
  by_contra hneg
  push Not at hneg
  have hex : ∀ j : ℕ, ∃ (T : TestSpace) (x : Fin k → T.Carrier) (t : ℕ),
      j + 1 ≤ t ∧ ∀ (A : (Fin k → Fin (2 ^ t)) → ZMod 2) (hA : ∃ a, A a ≠ 0),
        T.price (kLegTensor x t A hA) / (t : ℝ) < (1 - ε) * J_centerSum T x :=
    fun j => hneg (j + 1) (Nat.succ_pos j)
  choose T_seq x_seq t_seq ht_ge hbad using hex
  have hJ_pos : ∀ j : ℕ, 0 < J_centerSum (T_seq j) (x_seq j) := fun j => by
    let A0 : (Fin k → Fin (2 ^ t_seq j)) → ZMod 2 := fun _ => 1
    have hA0 : ∃ a, A0 a ≠ 0 := ⟨fun _ => 0, one_ne_zero⟩
    have h0 := (hbad j A0 hA0)
    have hnn : 0 ≤ (T_seq j).price (kLegTensor (x_seq j) (t_seq j) A0 hA0) / (t_seq j : ℝ) :=
      div_nonneg ((T_seq j).price_nonneg _) (Nat.cast_nonneg _)
    nlinarith [sub_pos.mpr hε1]
  let pairs : Finset (Fin k × Fin k) := Finset.univ
  have hpne : pairs.Nonempty := ⟨(⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _⟩
  let diam : ℕ → ℝ := fun j => pairs.sup' hpne fun p =>
    @dist (T_seq j).Carrier (T_seq j).cat0.toPseudoMetricSpace.toDist
      (x_seq j p.1) (x_seq j p.2)
  have hdiam_le : ∀ j i₁ i₂,
      @dist (T_seq j).Carrier (T_seq j).cat0.toPseudoMetricSpace.toDist
        (x_seq j i₁) (x_seq j i₂) ≤ diam j := fun j i₁ i₂ =>
    Finset.le_sup' (f := fun p : Fin k × Fin k =>
      @dist (T_seq j).Carrier (T_seq j).cat0.toPseudoMetricSpace.toDist
        (x_seq j p.1) (x_seq j p.2)) (Finset.mem_univ (i₁, i₂))
  have hdiam_pos : ∀ j : ℕ, 0 < diam j := fun j => by
    by_contra hle
    push Not at hle
    have hzero : ∀ i : Fin k,
        @dist (T_seq j).Carrier (T_seq j).cat0.toPseudoMetricSpace.toDist
          (x_seq j ⟨0, hk⟩) (x_seq j i) ≤ 0 :=
      fun i => (hdiam_le j ⟨0, hk⟩ i).trans hle
    have hJ0 : J_centerSum (T_seq j) (x_seq j) ≤ 0 :=
      (J_centerSum_le (T_seq j) (x_seq j) (x_seq j ⟨0, hk⟩)).trans
        (Finset.sum_nonpos fun i _ => hzero i)
    linarith [hJ_pos j]
  let scale : ℕ → ℝ := fun j => 1 / diam j
  have hscale_pos : ∀ j : ℕ, 0 < scale j := fun j => one_div_pos.mpr (hdiam_pos j)
  let evalJ : (j : ℕ) → MidExpr (Fin k) → (T_seq j).Carrier :=
    fun j e => cat0MidEval (T_seq j).cat0 (x_seq j) e
  let dJ : ℕ → MidExpr (Fin k) → MidExpr (Fin k) → ℝ := fun j e₁ e₂ =>
    scale j * @dist (T_seq j).Carrier (T_seq j).cat0.toPseudoMetricSpace.toDist
      (evalJ j e₁) (evalJ j e₂)
  have hdJ_bd : ∀ j e₁ e₂, 0 ≤ dJ j e₁ e₂ ∧ dJ j e₁ e₂ ≤ 1 := fun j e₁ e₂ => by
    refine ⟨mul_nonneg (hscale_pos j).le (@dist_nonneg _ (T_seq j).cat0.toPseudoMetricSpace _ _),
      ?_⟩
    have hbd := cat0MidEval_diam_le (T_seq j).cat0 (x_seq j) (hdiam_le j) e₁ e₂
    calc scale j * @dist (T_seq j).Carrier (T_seq j).cat0.toPseudoMetricSpace.toDist
          (evalJ j e₁) (evalJ j e₂)
      _ ≤ scale j * diam j := mul_le_mul_of_nonneg_left hbd (hscale_pos j).le
      _ = 1 := by dsimp [scale]; field_simp [(hdiam_pos j).ne']
  let pmJ : (j : ℕ) → PseudoMetricSpace (T_seq j).Carrier := fun j =>
    @scaledPM (T_seq j).Carrier (T_seq j).cat0.toPseudoMetricSpace (scale j) (hscale_pos j)
  let P_j : (j : ℕ) → PlacedTensor (T_seq j).Carrier → ℝ := fun j T => scale j * (T_seq j).price T
  have hP_j : ∀ j, @ScalePrice (T_seq j).Carrier (pmJ j) (P_j j) (scale j) := fun j => by
    simpa only [mul_one] using @scalePrice_smul (T_seq j).Carrier
      (T_seq j).cat0.toPseudoMetricSpace _ 1 (testSpace_scalePrice (T_seq j))
      (scale j) (hscale_pos j)
  let M := MidExpr (Fin k)
  have instCM : Countable M := countable_midExpr (Fin k)
  have instCMT : Countable (PlacedTensor M) := @countable_placedTensor M instCM
  let Obs := (M × M) ⊕ PlacedTensor M
  let valObs : ℕ → Obs → ℝ := fun j q => match q with
    | .inl p => dJ j p.1 p.2
    | .inr T => P_j j (mapTensorLoc (evalJ j) T)
  let upObs : Obs → ℝ := fun q => match q with
    | .inl _ => 1
    | .inr T => ∑ i : Fin T.numLegs, (Nat.clog 2 (T.dim i) : ℝ)
  have hObs_bd : ∀ j q, 0 ≤ valObs j q ∧ valObs j q ≤ upObs q := fun j q => by
    cases q with
    | inl p => exact hdJ_bd j p.1 p.2
    | inr T =>
      refine ⟨mul_nonneg (hscale_pos j).le ((T_seq j).price_nonneg _), ?_⟩
      let w : Fin T.numLegs → ℕ := fun i => Nat.clog 2 (T.dim i)
      have hbd := @scalePrice_bound_from_base (T_seq j).Carrier (pmJ j) (P_j j) (scale j)
        (hP_j j) (evalJ j (.leaf ⟨0, hk⟩)) (mapTensorLoc (evalJ j) T) w
        (fun i => Nat.le_pow_clog Nat.one_lt_two (T.dim i))
      refine hbd.trans (Finset.sum_le_sum fun i _ => ?_)
      have hd_le1 : @dist (T_seq j).Carrier (pmJ j).toDist
          (evalJ j (.leaf ⟨0, hk⟩)) ((mapTensorLoc (evalJ j) T).loc i) ≤ 1 :=
        (hdJ_bd j (.leaf ⟨0, hk⟩) (T.loc i)).2
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hd_le1
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := @diag_subseq_countable Obs inferInstance valObs
    (fun _ => 0) upObs hObs_bd
  let dStar : M → M → ℝ := fun a b => (hφ_lim (.inl (a, b))).choose
  have hdStar_tend : ∀ a b : M,
      Filter.Tendsto (fun n => dJ (φ n) a b) Filter.atTop (nhds (dStar a b)) :=
    fun a b => (hφ_lim (.inl (a, b))).choose_spec
  let PStar : PlacedTensor M → ℝ := fun T => (hφ_lim (.inr T)).choose
  have hPStar_tend : ∀ T : PlacedTensor M,
      Filter.Tendsto (fun n => P_j (φ n) (mapTensorLoc (evalJ (φ n)) T)) Filter.atTop
        (nhds (PStar T)) :=
    fun T => (hφ_lim (.inr T)).choose_spec
  have hdStar_zero : ∀ a, dStar a a = 0 := fun a => by
    have hconst : Filter.Tendsto (fun n => dJ (φ n) a a) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr (fun n => by
        dsimp only [dJ]
        rw [@dist_self _ (T_seq (φ n)).cat0.toPseudoMetricSpace, mul_zero])
    exact tendsto_nhds_unique (hdStar_tend a a) hconst
  have hdStar_symm : ∀ a b, dStar a b = dStar b a := fun a b => by
    have hrev : Filter.Tendsto (fun n => dJ (φ n) a b) Filter.atTop (nhds (dStar b a)) :=
      (hdStar_tend b a).congr (fun n => by
        dsimp only [dJ]; rw [@dist_comm _ (T_seq (φ n)).cat0.toPseudoMetricSpace])
    exact tendsto_nhds_unique (hdStar_tend a b) hrev
  have hdStar_tri : ∀ a b c, dStar a c ≤ dStar a b + dStar b c := fun a b c => by
    refine le_of_tendsto_of_tendsto (hdStar_tend a c) ((hdStar_tend a b).add (hdStar_tend b c))
      (Filter.Eventually.of_forall fun n => ?_)
    dsimp only [dJ]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (@dist_triangle _ (T_seq (φ n)).cat0.toPseudoMetricSpace _ _ _) (hscale_pos (φ n)).le
  have hdStar_le1 : ∀ a b, dStar a b ≤ 1 := fun a b =>
    le_of_tendsto (hdStar_tend a b) (Filter.Eventually.of_forall fun n => (hdJ_bd (φ n) a b).2)
  have hmidM_L : ∀ a b : M, dStar a (.mid a b) = dStar a b / 2 := fun a b => by
    have ht : Filter.Tendsto (fun n => dJ (φ n) a (.mid a b)) Filter.atTop
        (nhds (dStar a b / 2)) := by
      refine ((hdStar_tend a b).div_const 2).congr' (Filter.Eventually.of_forall fun n => ?_)
      dsimp only [dJ, evalJ, cat0MidEval]
      rw [(T_seq (φ n)).cat0.seg_dist_left _ _ (s := 1 / 2) (by norm_num) (by norm_num)]
      ring
    exact tendsto_nhds_unique (hdStar_tend a (.mid a b)) ht
  have hmidM_R : ∀ a b : M, dStar (.mid a b) b = dStar a b / 2 := fun a b => by
    have ht : Filter.Tendsto (fun n => dJ (φ n) (.mid a b) b) Filter.atTop
        (nhds (dStar a b / 2)) := by
      refine ((hdStar_tend a b).div_const 2).congr' (Filter.Eventually.of_forall fun n => ?_)
      dsimp only [dJ, evalJ, cat0MidEval]
      rw [(T_seq (φ n)).cat0.seg_dist_right _ _ (s := 1 / 2) (by norm_num) (by norm_num)]
      ring
    exact tendsto_nhds_unique (hdStar_tend (.mid a b) b) ht
  let pmM : PseudoMetricSpace M := mkPseudoMetricSpace dStar hdStar_zero hdStar_symm hdStar_tri
  obtain ⟨surjM, hsurjM⟩ := @exists_surjective_nat M ⟨.leaf ⟨0, hk⟩⟩ instCM
  let baseM : ℕ → M := fun n => if h : n < k then .leaf ⟨n, h⟩ else surjM (n - k)
  let idxM : M → ℕ := fun r => match r with
    | .leaf i => i.val
    | .mid l r' => (hsurjM (.mid l r')).choose + k
  have hbase_idxM : ∀ r : M, baseM (idxM r) = r := fun r => by
    cases r with
    | leaf i =>
      dsimp only [baseM, idxM]
      rw [dif_pos i.isLt]
    | mid l r' =>
      dsimp only [baseM, idxM]
      have hnot : ¬ ((hsurjM (.mid l r')).choose + k < k) := by omega
      rw [dif_neg hnot, Nat.add_sub_cancel]
      exact (hsurjM (.mid l r')).choose_spec
  have hscale_M : ∀ m : ℕ,
      let V := Fin (k + m + 1)
      let fV : V → M := fun u => baseM u.val
      let pmV : PseudoMetricSpace V := @PseudoMetricSpace.induced V M fV pmM
      @ScalePrice V pmV (fun T => PStar (mapTensorLoc fV T)) (k + m + 1 : ℝ) := fun m => by
    intro V fV pmV
    let L : ℝ := (k + m + 1 : ℝ)
    have hL_pos : 0 < L := by positivity
    let pmVJ : (n : ℕ) → PseudoMetricSpace V := fun n =>
      @PseudoMetricSpace.induced V (T_seq (φ n)).Carrier (evalJ (φ n) ∘ fV) (pmJ (φ n))
    have hP_VJ : ∀ n : ℕ, @ScalePrice V (pmVJ n)
        (fun T => P_j (φ n) (mapTensorLoc (evalJ (φ n)) (mapTensorLoc fV T))) L := fun n => by
      have hind := @scalePrice_induced V (T_seq (φ n)).Carrier (pmJ (φ n))
        (P_j (φ n)) (scale (φ n)) (hP_j (φ n)) (evalJ (φ n) ∘ fV)
      have hcomp :
          (fun T => P_j (φ n) (mapTensorLoc (evalJ (φ n)) (mapTensorLoc fV T))) =
            fun T => P_j (φ n) (mapTensorLoc (evalJ (φ n) ∘ fV) T) :=
        funext fun T => congrArg (P_j (φ n))
          (placedTensor_eq_of_parts rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
      have hind' : @ScalePrice V (pmVJ n)
          (fun T => P_j (φ n) (mapTensorLoc (evalJ (φ n)) (mapTensorLoc fV T)))
          (scale (φ n)) :=
        hcomp ▸ hind
      let Tr : SpanningTree V := starSpanningTree (k + m)
      have hlen : treeLength (@dist V (pmVJ n).toDist) Tr ≤ L :=
        (starSpanningTree_length_le (d := @dist V (pmVJ n).toDist)
          fun u v => (hdJ_bd (φ n) (fV u) (fV v)).2).trans_eq (by
            dsimp only [L]; push_cast; ring)
      exact @scale_change_on_spanning_tree V _ _ (pmVJ n) _ _ hind' Tr L hL_pos hlen
    exact
      { lam_pos := hL_pos
        nonneg := fun T => le_of_tendsto_of_tendsto tendsto_const_nhds
          (hPStar_tend (mapTensorLoc fV T)) (Filter.Eventually.of_forall fun n =>
            @ScalePrice.nonneg V (pmVJ n) _ _ (hP_VJ n) T)
        scalarOne_zero := by
          have hconst : Filter.Tendsto (fun n => P_j (φ n)
              (mapTensorLoc (evalJ (φ n)) (mapTensorLoc fV (scalarOne V))))
              Filter.atTop (nhds 0) :=
            tendsto_const_nhds.congr (fun n =>
              (@ScalePrice.scalarOne_zero V (pmVJ n) _ _ (hP_VJ n)).symm)
          exact tendsto_nhds_unique (hPStar_tend (mapTensorLoc fV (scalarOne V))) hconst
        tensorProd_add := fun T₁ T₂ => by
          have ht := (hPStar_tend (mapTensorLoc fV T₁)).add (hPStar_tend (mapTensorLoc fV T₂))
          have hEq : Filter.Tendsto (fun n => P_j (φ n)
              (mapTensorLoc (evalJ (φ n)) (mapTensorLoc fV (tensorProd T₁ T₂))))
              Filter.atTop (nhds (PStar (mapTensorLoc fV T₁) + PStar (mapTensorLoc fV T₂))) :=
            ht.congr (fun n => (@ScalePrice.tensorProd_add V (pmVJ n) _ _ (hP_VJ n) T₁ T₂).symm)
          exact tendsto_nhds_unique (hPStar_tend (mapTensorLoc fV (tensorProd T₁ T₂))) hEq
        localImage_le := fun T₁ T₂ himg =>
          le_of_tendsto_of_tendsto (hPStar_tend (mapTensorLoc fV T₂))
            (hPStar_tend (mapTensorLoc fV T₁))
            (Filter.Eventually.of_forall fun n =>
              @ScalePrice.localImage_le V (pmVJ n) _ _ (hP_VJ n) T₁ T₂ himg)
        sum_log := fun {m₀ n₀} hm₀ loc dim hdim entries hE hSum => by
          let Tj : Fin m₀ → PlacedTensor V := fun r => ⟨n₀, loc, dim, hdim, entries r, hE r⟩
          let S : PlacedTensor V :=
            ⟨n₀, loc, dim, hdim, fun a => ∑ r : Fin m₀, entries r a, hSum⟩
          have hpow : ∀ r : Fin m₀, Filter.Tendsto
              (fun n => (2 : ℝ) ^ (P_j (φ n) (mapTensorLoc (evalJ (φ n))
                (mapTensorLoc fV (Tj r))) / L))
              Filter.atTop (nhds ((2 : ℝ) ^ (PStar (mapTensorLoc fV (Tj r)) / L))) := fun r =>
            tendsto_const_nhds.rpow ((hPStar_tend (mapTensorLoc fV (Tj r))).div_const L)
              (Or.inl (by norm_num))
          have hsum_t := tendsto_finsetSum Finset.univ fun r _ => hpow r
          have hsum_pos : ∑ r : Fin m₀, (2 : ℝ) ^ (PStar (mapTensorLoc fV (Tj r)) / L) ≠ 0 :=
            (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
              ⟨⟨0, hm₀⟩, Finset.mem_univ _⟩).ne'
          have hRHS : Filter.Tendsto (fun n => L * Real.logb 2 (∑ r : Fin m₀,
              (2 : ℝ) ^ (P_j (φ n) (mapTensorLoc (evalJ (φ n))
                (mapTensorLoc fV (Tj r))) / L)))
              Filter.atTop (nhds (L * Real.logb 2 (∑ r : Fin m₀,
                (2 : ℝ) ^ (PStar (mapTensorLoc fV (Tj r)) / L)))) := by
            simp_rw [Real.logb]
            exact ((hsum_t.log hsum_pos).div_const (Real.log 2)).const_mul L
          have hEv : ∀ᶠ n in Filter.atTop,
              P_j (φ n) (mapTensorLoc (evalJ (φ n)) (mapTensorLoc fV S)) ≤
              L * Real.logb 2 (∑ r : Fin m₀, (2 : ℝ) ^
                (P_j (φ n) (mapTensorLoc (evalJ (φ n)) (mapTensorLoc fV (Tj r))) / L)) :=
            Filter.Eventually.of_forall fun n =>
              @ScalePrice.sum_log V (pmVJ n) _ _ (hP_VJ n) m₀ n₀ hm₀ loc dim hdim entries hE hSum
          change PStar (mapTensorLoc fV S) ≤ L * Real.logb 2 (∑ r : Fin m₀,
            (2 : ℝ) ^ (PStar (mapTensorLoc fV (Tj r)) / L))
          exact le_of_tendsto_of_tendsto (hPStar_tend (mapTensorLoc fV S)) hRHS hEv
        wire_dist := fun u v => by
          have hconst : Filter.Tendsto (fun n => P_j (φ n)
              (mapTensorLoc (evalJ (φ n)) (mapTensorLoc fV (wireTensor u v 1))))
              Filter.atTop (nhds (dStar (fV u) (fV v))) := by
            refine (hdStar_tend (fV u) (fV v)).congr (fun n => ?_)
            have hwd := @ScalePrice.wire_dist V (pmVJ n) _ _ (hP_VJ n) u v
            exact hwd.symm
          exact tendsto_nhds_unique (hPStar_tend (mapTensorLoc fV (wireTensor u v 1))) hconst }
  let heq3M : MetricSatisfiesEq3 M := fun n fn => by
    let mMax : ℕ := Finset.univ.sup (fun i : Fin n => idxM (fn i))
    let V := Fin (k + mMax + 1)
    let fV : V → M := fun u => baseM u.val
    let pmV : PseudoMetricSpace V := @PseudoMetricSpace.induced V M fV pmM
    have hPV := hscale_M mMax
    let fnV : Fin n → V := fun i => ⟨idxM (fn i), by
      have hle : idxM (fn i) ≤ mMax :=
        Finset.le_sup (f := fun i : Fin n => idxM (fn i)) (Finset.mem_univ i)
      omega⟩
    have hEq3V : SatisfiesEq3 (@dist V pmV.toDist) :=
      @scalePrice_implies_satisfiesEq3 V _ _ pmV _ _ hPV
    have hpull : (fun i j : Fin n => @dist M pmM.toDist (fn i) (fn j)) =
        fun i j : Fin n => @dist V pmV.toDist (fnV i) (fnV j) := by
      funext i j
      change dStar (fn i) (fn j) = dStar (baseM (fnV i).val) (baseM (fnV j).val)
      rw [hbase_idxM (fn i), hbase_idxM (fn j)]
    rw [hpull]
    let pmFn : PseudoMetricSpace (Fin n) := @PseudoMetricSpace.induced (Fin n) V fnV pmV
    let fP : PlacedTensor (Fin n) → ℝ := fun T =>
      PStar (mapTensorLoc fV (mapTensorLoc fnV T))
    have hP_Fn := @scalePrice_induced (Fin n) V pmV _ _ hPV fnV
    exact @scalePrice_implies_satisfiesEq3 (Fin n) _ _ pmFn fP (k + mMax + 1 : ℝ) hP_Fn
  let PIdx := Σ (a : ℕ+), { A : (Fin k → Fin (2 ^ a.val)) → ZMod 2 // ∃ v, A v ≠ 0 }
  let rateP : PIdx → ℝ := fun p =>
    PStar (kLegTensor MidExpr.leaf p.1.val p.2.1 p.2.2) / (p.1.val : ℝ)
  have hrate_bdd : BddAbove (Set.range rateP) := by
    refine ⟨(k : ℝ), ?_⟩
    rintro _ ⟨⟨⟨a, ha⟩, A, hA⟩, rfl⟩
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    dsimp only [rateP]
    change PStar (kLegTensor MidExpr.leaf a A hA) / (a : ℝ) ≤ (k : ℝ)
    rw [div_le_iff₀ ha_pos]
    have hP_le : ∀ n : ℕ, P_j (φ n) (mapTensorLoc (evalJ (φ n))
        (kLegTensor MidExpr.leaf a A hA)) ≤ (k : ℝ) * (a : ℝ) := fun n => by
      have hbd := @scalePrice_bound_from_base (T_seq (φ n)).Carrier (pmJ (φ n)) (P_j (φ n))
        (scale (φ n)) (hP_j (φ n)) (evalJ (φ n) (.leaf ⟨0, hk⟩))
        (mapTensorLoc (evalJ (φ n)) (kLegTensor MidExpr.leaf a A hA))
        (fun _ => a) (fun _ => le_rfl)
      refine hbd.trans ?_
      dsimp only [mapTensorLoc, kLegTensor]
      calc ∑ i : Fin k, (a : ℝ) * @dist (T_seq (φ n)).Carrier (pmJ (φ n)).toDist
            (evalJ (φ n) (.leaf ⟨0, hk⟩)) (evalJ (φ n) (.leaf i))
        _ ≤ ∑ _ : Fin k, (a : ℝ) := Finset.sum_le_sum fun i _ =>
            mul_le_of_le_one_right (Nat.cast_nonneg _)
              (hdJ_bd (φ n) (.leaf ⟨0, hk⟩) (.leaf i)).2
        _ = (k : ℝ) * (a : ℝ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact le_of_tendsto (hPStar_tend (kLegTensor MidExpr.leaf a A hA))
      (Filter.Eventually.of_forall hP_le)
  let R_sup : ℝ := ⨆ p : PIdx, rateP p
  have hR_sup_ge : ∀ {a : ℕ} (ha : 1 ≤ a) (A : (Fin k → Fin (2 ^ a)) → ZMod 2)
      (hA : ∃ v, A v ≠ 0),
      PStar (kLegTensor MidExpr.leaf a A hA) / (a : ℝ) ≤ R_sup := fun {a} ha A hA =>
    le_ciSup hrate_bdd ⟨⟨a, ha⟩, A, hA⟩
  have hex_ext : ∀ m : ℕ, ∃ (Y : TestSpace) (emb : Option (Fin (k + m + 1)) → Y.Carrier),
      (∀ u v : Fin (k + m + 1),
        (k + m + 1 : ℝ) * @dist Y.Carrier Y.cat0.toPseudoMetricSpace.toDist
          (emb (some u)) (emb (some v)) = dStar (baseM u.val) (baseM v.val)) ∧
      ∑ i : Fin k, (k + m + 1 : ℝ) * @dist Y.Carrier Y.cat0.toPseudoMetricSpace.toDist
        (emb (some ⟨i.val, by omega⟩)) (emb none) ≤ R_sup := fun m => by
    let V := Fin (k + m + 1)
    let fV : V → M := fun u => baseM u.val
    let L : ℝ := (k + m + 1 : ℝ)
    have hL_pos : 0 < L := by positivity
    let pmV : PseudoMetricSpace V := @PseudoMetricSpace.induced V M fV pmM
    have hPV := hscale_M m
    let cInv : ℝ := 1 / L
    have hcInv : 0 < cInv := one_div_pos.mpr hL_pos
    let pmV1 : PseudoMetricSpace V := @scaledPM V pmV cInv hcInv
    let PV1 : PlacedTensor V → ℝ := fun T => cInv * PStar (mapTensorLoc fV T)
    have hPV1 : @ScalePrice V pmV1 PV1 1 := by
      simpa only [cInv, one_div_mul_cancel hL_pos.ne'] using
        @scalePrice_smul V pmV _ L hPV cInv hcInv
    let xV : Fin k → V := fun i => ⟨i.val, by omega⟩
    let T_star := starTensor xV
    obtain ⟨ad, P', had_same, _, hP'_star, hP'_nn, hP'_one, hP'_add, hP'_local, _, hP'_wire⟩ :=
      @one_site_extension_exists V _ _ pmV1 PV1 hPV1 T_star
    have hB_le : B_star PV1 T_star ≤ cInv * R_sup := by
      refine @B_star_le_of_kLegTensor V pmV1 PV1 hPV1 k xV (cInv * R_sup) fun n hn A hA => ?_
      have hmap_eq : mapTensorLoc fV (kLegTensor xV n A hA) = kLegTensor MidExpr.leaf n A hA :=
        placedTensor_eq_of_parts rfl (fun i => by
          have hlt : i.val < k := i.isLt
          change baseM (xV ⟨i.val, hlt⟩).val = MidExpr.leaf ⟨i.val, hlt⟩
          dsimp only [baseM, xV]
          rw [dif_pos hlt]) (fun _ => rfl) (fun _ => rfl)
      have hR := hR_sup_ge hn A hA
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hP_le : PStar (mapTensorLoc fV (kLegTensor xV n A hA)) ≤ (n : ℝ) * R_sup := by
        rw [hmap_eq]; exact ((div_le_iff₀ hn_pos).mp hR).trans_eq (mul_comm _ _)
      calc PV1 (kLegTensor xV n A hA) = cInv * PStar (mapTensorLoc fV (kLegTensor xV n A hA)) := rfl
        _ ≤ cInv * ((n : ℝ) * R_sup) := mul_le_mul_of_nonneg_left hP_le hcInv.le
        _ = (n : ℝ) * (cInv * R_sup) := by ring
    obtain ⟨Y, emb, hY_emb⟩ := wireAdmissible_embeds_in_testSpace hS1S2 (Option V) ad
    refine ⟨Y, emb, fun u v => ?_, ?_⟩
    · rw [hY_emb (some u) (some v), had_same u v]
      change L * (cInv * dStar (baseM u.val) (baseM v.val)) = dStar (baseM u.val) (baseM v.val)
      dsimp [cInv]; field_simp [hL_pos.ne']
    · have hsum_ad : ∑ i : Fin k, ad.distMat (some (xV i)) none = P' T_star := by
        rw [starTensor_price xV P' hP'_one hP'_add]
        refine Finset.sum_congr rfl fun i _ => (hP'_wire (some (xV i)) none).symm
      have hsum_le : ∑ i : Fin k, ad.distMat (some (xV i)) none ≤ cInv * R_sup := by
        rw [hsum_ad, hP'_star]; exact hB_le
      calc ∑ i : Fin k, L * @dist Y.Carrier Y.cat0.toPseudoMetricSpace.toDist
            (emb (some ⟨i.val, by omega⟩)) (emb none)
        _ = L * ∑ i : Fin k, ad.distMat (some (xV i)) none := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by rw [hY_emb]
        _ ≤ L * (cInv * R_sup) := mul_le_mul_of_nonneg_left hsum_le hL_pos.le
        _ = R_sup := by dsimp [cInv]; field_simp [hL_pos.ne']
  choose Y_ext emb_ext hY_same hY_sum using hex_ext
  let M' := MidExpr (Option M)
  let evalExt : (m : ℕ) → M' → (Y_ext m).Carrier := fun m =>
    cat0MidEval (Y_ext m).cat0 (fun opt => match opt with
      | none => emb_ext m none
      | some r => if h : idxM r < k + m + 1 then emb_ext m (some ⟨idxM r, h⟩) else emb_ext m none)
  let dExt_m : ℕ → M' → M' → ℝ := fun m e₁ e₂ =>
    (k + m + 1 : ℝ) * @dist (Y_ext m).Carrier (Y_ext m).cat0.toPseudoMetricSpace.toDist
      (evalExt m e₁) (evalExt m e₂)
  have hR_sup_nn : 0 ≤ R_sup := by
    let A0 : (Fin k → Fin (2 ^ 1)) → ZMod 2 := fun _ => 1
    have hA0 : ∃ v, A0 v ≠ 0 := ⟨fun _ => 0, one_ne_zero⟩
    have hnn : 0 ≤ PStar (kLegTensor MidExpr.leaf 1 A0 hA0) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (hPStar_tend (kLegTensor MidExpr.leaf 1 A0 hA0))
        (Filter.Eventually.of_forall fun n =>
          mul_nonneg (hscale_pos (φ n)).le ((T_seq (φ n)).price_nonneg _))
    have hle := hR_sup_ge (a := 1) le_rfl A0 hA0
    norm_num at hle
    exact hnn.trans hle
  have hdExt_bd : ∀ m e₁ e₂,
      0 ≤ dExt_m m e₁ e₂ ∧ dExt_m m e₁ e₂ ≤ 2 * (1 + R_sup) := fun m e₁ e₂ => by
    let L : ℝ := (k + m + 1 : ℝ)
    have hL_pos : 0 < L := by positivity
    let evalOpt : Option M → (Y_ext m).Carrier := fun opt => match opt with
      | none => emb_ext m none
      | some r => if h : idxM r < k + m + 1 then emb_ext m (some ⟨idxM r, h⟩) else emb_ext m none
    have hleaf_bd : ∀ opt : Option M,
        L * @dist (Y_ext m).Carrier (Y_ext m).cat0.toPseudoMetricSpace.toDist
          (emb_ext m none) (evalOpt opt) ≤ 1 + R_sup := fun opt => by
      cases opt with
      | none =>
        dsimp only [evalOpt]
        rw [@dist_self _ (Y_ext m).cat0.toPseudoMetricSpace, mul_zero]
        linarith
      | some r =>
        dsimp only [evalOpt]
        by_cases hr : idxM r < k + m + 1
        · rw [dif_pos hr]
          have h0_le : L * @dist (Y_ext m).Carrier (Y_ext m).cat0.toPseudoMetricSpace.toDist
              (emb_ext m (some ⟨0, by omega⟩)) (emb_ext m none) ≤ R_sup := by
            have hsingle := Finset.single_le_sum
              (f := fun i : Fin k => L * @dist (Y_ext m).Carrier
                (Y_ext m).cat0.toPseudoMetricSpace.toDist
                (emb_ext m (some ⟨i.val, by omega⟩)) (emb_ext m none))
              (fun i _ => mul_nonneg hL_pos.le
                (@dist_nonneg _ (Y_ext m).cat0.toPseudoMetricSpace _ _))
              (Finset.mem_univ (⟨0, hk⟩ : Fin k))
            exact hsingle.trans (hY_sum m)
          have htri := @dist_triangle _ (Y_ext m).cat0.toPseudoMetricSpace
            (emb_ext m none) (emb_ext m (some ⟨0, by omega⟩)) (emb_ext m (some ⟨idxM r, hr⟩))
          rw [@dist_comm _ (Y_ext m).cat0.toPseudoMetricSpace (emb_ext m none)
            (emb_ext m (some ⟨0, by omega⟩))] at htri
          have hsame := hY_same m ⟨0, by omega⟩ ⟨idxM r, hr⟩
          have h1 : L * @dist (Y_ext m).Carrier (Y_ext m).cat0.toPseudoMetricSpace.toDist
              (emb_ext m (some ⟨0, by omega⟩)) (emb_ext m (some ⟨idxM r, hr⟩)) ≤ 1 := by
            rw [hsame]; exact hdStar_le1 _ _
          have hmul := mul_le_mul_of_nonneg_left htri hL_pos.le
          linarith
        · rw [dif_neg hr, @dist_self _ (Y_ext m).cat0.toPseudoMetricSpace, mul_zero]
          linarith
    have hdiam : ∀ a b : Option M,
        L * @dist (Y_ext m).Carrier (Y_ext m).cat0.toPseudoMetricSpace.toDist
          (evalOpt a) (evalOpt b) ≤ 2 * (1 + R_sup) := fun a b => by
      have htri := @dist_triangle_left _ (Y_ext m).cat0.toPseudoMetricSpace
        (evalOpt a) (evalOpt b) (emb_ext m none)
      have hmul := mul_le_mul_of_nonneg_left htri hL_pos.le
      linarith [hleaf_bd a, hleaf_bd b]
    have hfull := cat0MidEval_diam_le (Y_ext m).cat0 _
      (fun a b => (le_div_iff₀' hL_pos).mpr (hdiam a b)) e₁ e₂
    exact ⟨mul_nonneg hL_pos.le (@dist_nonneg _ (Y_ext m).cat0.toPseudoMetricSpace _ _),
      (le_div_iff₀' hL_pos).mp hfull⟩
  have _ : Countable (Option M) := inferInstance
  have instCM' : Countable M' := countable_midExpr (Option M)
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ := @diag_subseq_countable (M' × M') inferInstance
    (fun m p => dExt_m m p.1 p.2) (fun _ => 0) (fun _ => 2 * (1 + R_sup))
    (fun m p => hdExt_bd m p.1 p.2)
  let dExt : M' → M' → ℝ := fun e₁ e₂ => (hψ_lim (e₁, e₂)).choose
  have hdExt_tend : ∀ e₁ e₂ : M',
      Filter.Tendsto (fun m => dExt_m (ψ m) e₁ e₂) Filter.atTop (nhds (dExt e₁ e₂)) :=
    fun e₁ e₂ => (hψ_lim (e₁, e₂)).choose_spec
  have hdExt_zero : ∀ e, dExt e e = 0 := fun e => by
    have hconst : Filter.Tendsto (fun m => dExt_m (ψ m) e e) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr (fun m => by
        dsimp only [dExt_m]; rw [@dist_self _ (Y_ext (ψ m)).cat0.toPseudoMetricSpace, mul_zero])
    exact tendsto_nhds_unique (hdExt_tend e e) hconst
  have hdExt_symm : ∀ e₁ e₂, dExt e₁ e₂ = dExt e₂ e₁ := fun e₁ e₂ => by
    have hcongr : (fun m => dExt_m (ψ m) e₁ e₂) = (fun m => dExt_m (ψ m) e₂ e₁) := by
      funext m; dsimp only [dExt_m]
      rw [@dist_comm _ (Y_ext (ψ m)).cat0.toPseudoMetricSpace]
    exact tendsto_nhds_unique (hdExt_tend e₁ e₂) (by simpa [hcongr] using hdExt_tend e₂ e₁)
  have hdExt_tri : ∀ e₁ e₂ e₃, dExt e₁ e₃ ≤ dExt e₁ e₂ + dExt e₂ e₃ := fun e₁ e₂ e₃ => by
    refine le_of_tendsto_of_tendsto (hdExt_tend e₁ e₃) ((hdExt_tend e₁ e₂).add (hdExt_tend e₂ e₃))
      (Filter.Eventually.of_forall fun m => ?_)
    dsimp only [dExt_m]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (@dist_triangle _ (Y_ext (ψ m)).cat0.toPseudoMetricSpace _ _ _) (by positivity)
  have hmidM'_L : ∀ a b : M', dExt a (.mid a b) = dExt a b / 2 := fun a b => by
    have ht : Filter.Tendsto (fun m => dExt_m (ψ m) a (.mid a b)) Filter.atTop
        (nhds (dExt a b / 2)) := by
      refine ((hdExt_tend a b).div_const 2).congr' (Filter.Eventually.of_forall fun m => ?_)
      dsimp only [dExt_m, evalExt, cat0MidEval]
      rw [(Y_ext (ψ m)).cat0.seg_dist_left _ _ (s := 1 / 2) (by norm_num) (by norm_num)]
      ring
    exact tendsto_nhds_unique (hdExt_tend a (.mid a b)) ht
  have hmidM'_R : ∀ a b : M', dExt (.mid a b) b = dExt a b / 2 := fun a b => by
    have ht : Filter.Tendsto (fun m => dExt_m (ψ m) (.mid a b) b) Filter.atTop
        (nhds (dExt a b / 2)) := by
      refine ((hdExt_tend a b).div_const 2).congr' (Filter.Eventually.of_forall fun m => ?_)
      dsimp only [dExt_m, evalExt, cat0MidEval]
      rw [(Y_ext (ψ m)).cat0.seg_dist_right _ _ (s := 1 / 2) (by norm_num) (by norm_num)]
      ring
    exact tendsto_nhds_unique (hdExt_tend (.mid a b) b) ht
  let pmM' : PseudoMetricSpace M' := mkPseudoMetricSpace dExt hdExt_zero hdExt_symm hdExt_tri
  have heq3M' : @MetricSatisfiesEq3 M' pmM' := fun n fn => by
    refine satisfiesEq3_tendsto (d := fun m i j => dExt_m (ψ m) (fn i) (fn j))
      (dlim := fun i j => @dist M' pmM'.toDist (fn i) (fn j))
      (fun i j => hdExt_tend (fn i) (fn j)) fun m => ?_
    let L : ℝ := (k + ψ m + 1 : ℝ)
    have hL_pos : 0 < L := by positivity
    let pmYm : PseudoMetricSpace (Y_ext (ψ m)).Carrier :=
      @scaledPM (Y_ext (ψ m)).Carrier (Y_ext (ψ m)).cat0.toPseudoMetricSpace L hL_pos
    have hPYm : @ScalePrice (Y_ext (ψ m)).Carrier pmYm
        (fun T => L * (Y_ext (ψ m)).price T) L := by
      simpa only [mul_one] using @scalePrice_smul (Y_ext (ψ m)).Carrier
        (Y_ext (ψ m)).cat0.toPseudoMetricSpace _ 1 (testSpace_scalePrice (Y_ext (ψ m))) L hL_pos
    let pmFn : PseudoMetricSpace (Fin n) :=
      @PseudoMetricSpace.induced (Fin n) (Y_ext (ψ m)).Carrier (evalExt (ψ m) ∘ fn) pmYm
    have hP_Fn := @scalePrice_induced (Fin n) (Y_ext (ψ m)).Carrier pmYm _ _ hPYm
      (evalExt (ψ m) ∘ fn)
    exact @scalePrice_implies_satisfiesEq3 (Fin n) _ _ pmFn _ L hP_Fn
  let f₀ : M → M' := fun r => .leaf (some r)
  have hf₀_iso : ∀ a b : M,
      @dist M' pmM'.toDist (f₀ a) (f₀ b) = @dist M pmM.toDist a b := fun a b => by
    let N₀ := max (idxM a) (idxM b)
    have hev : Filter.Tendsto (fun m => dExt_m (ψ m) (f₀ a) (f₀ b)) Filter.atTop
        (nhds (@dist M pmM.toDist a b)) := by
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun m hm => ?_⟩)
      have hψ_ge : N₀ ≤ ψ m := hm.trans (hψ_mono.id_le m)
      have ha : idxM a < k + ψ m + 1 := by have := le_max_left (idxM a) (idxM b); omega
      have hb : idxM b < k + ψ m + 1 := by have := le_max_right (idxM a) (idxM b); omega
      dsimp only [dExt_m, f₀, evalExt, cat0MidEval]
      rw [dif_pos ha, dif_pos hb, hY_same (ψ m) ⟨idxM a, ha⟩ ⟨idxM b, hb⟩,
        hbase_idxM a, hbase_idxM b]
      rfl
    exact tendsto_nhds_unique (hdExt_tend (f₀ a) (f₀ b)) hev
  have hsum_o : ∑ i : Fin k, @dist M' pmM'.toDist (.leaf none) (f₀ (.leaf i)) ≤ R_sup := by
    have hle : Filter.Tendsto (fun m => ∑ i : Fin k, dExt_m (ψ m) (.leaf none) (f₀ (.leaf i)))
        Filter.atTop (nhds (∑ i : Fin k, @dist M' pmM'.toDist (.leaf none) (f₀ (.leaf i)))) :=
      tendsto_finsetSum Finset.univ fun i _ => hdExt_tend (.leaf none) (f₀ (.leaf i))
    refine le_of_tendsto hle (Filter.Eventually.of_forall fun m => ?_)
    have hsum_eq : (∑ i : Fin k, dExt_m (ψ m) (.leaf none) (f₀ (.leaf i))) =
        ∑ i : Fin k, (k + ψ m + 1 : ℝ) *
          @dist (Y_ext (ψ m)).Carrier (Y_ext (ψ m)).cat0.toPseudoMetricSpace.toDist
            (emb_ext (ψ m) (some ⟨i.val, by omega⟩)) (emb_ext (ψ m) none) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [dExt_m, f₀, evalExt, cat0MidEval, idxM]
      rw [dif_pos (by omega), @dist_comm _ (Y_ext (ψ m)).cat0.toPseudoMetricSpace]
    rw [hsum_eq]
    exact hY_sum (ψ m)
  let catZ := @completionMidpointEq3ToCat0 M pmM hS1S2 heq3M MidExpr.mid hmidM_L hmidM_R
  let Z := UniformSpace.Completion M
  have hJ_Z_le_R : ⨅ z : Z, ∑ i : Fin k, @dist Z catZ.toPseudoMetricSpace.toDist z
      ((MidExpr.leaf i : M) : Z) ≤ R_sup :=
    (@completion_cat0_proj_sum_le hS1S2 M pmM heq3M MidExpr.mid hmidM_L hmidM_R
      M' pmM' heq3M' MidExpr.mid hmidM'_L hmidM'_R f₀ hf₀_iso (.leaf none) k hk
      MidExpr.leaf).trans hsum_o
  let JZ : ℝ := ⨅ z : Z, ∑ i : Fin k, @dist Z catZ.toPseudoMetricSpace.toDist z
    ((MidExpr.leaf i : M) : Z)
  have hdiam_star_eq1 : ∃ p : Fin k × Fin k, @dist M pmM.toDist (.leaf p.1) (.leaf p.2) = 1 := by
    have hex_p : ∀ j : ℕ, ∃ p : Fin k × Fin k, dJ j (.leaf p.1) (.leaf p.2) = 1 := fun j => by
      obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' hpne (fun p : Fin k × Fin k =>
        @dist (T_seq j).Carrier (T_seq j).cat0.toPseudoMetricSpace.toDist
          (x_seq j p.1) (x_seq j p.2))
      refine ⟨p, ?_⟩
      dsimp only [dJ, evalJ, cat0MidEval, scale]
      have hdiam_eq : @dist (T_seq j).Carrier (T_seq j).cat0.toPseudoMetricSpace.toDist
          (x_seq j p.1) (x_seq j p.2) = diam j := hp.symm
      rw [hdiam_eq]
      field_simp [(hdiam_pos j).ne']
    let pSeq : ℕ → Fin k × Fin k := fun j => (hex_p (φ j)).choose
    obtain ⟨p₀, hp₀_inf⟩ := Finite.exists_infinite_fiber pSeq
    have hp₀ : Set.Infinite { j : ℕ | pSeq j = p₀ } := Set.infinite_coe_iff.mp hp₀_inf
    refine ⟨p₀, ?_⟩
    have hdist_eq : dStar (.leaf p₀.1) (.leaf p₀.2) =
        @dist M pmM.toDist (.leaf p₀.1) (.leaf p₀.2) := rfl
    have ht1 : ∀ ε' > 0, ∃ j : ℕ, |dJ (φ j) (.leaf p₀.1) (.leaf p₀.2) -
        @dist M pmM.toDist (.leaf p₀.1) (.leaf p₀.2)| < ε' ∧ pSeq j = p₀ := fun ε' hε' => by
      have ht := (Metric.tendsto_nhds.mp (hdStar_tend (.leaf p₀.1) (.leaf p₀.2))) ε' hε'
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ht
      obtain ⟨j, hj_mem, hj_ge⟩ := hp₀.exists_gt N
      exact ⟨j, by simpa [Real.dist_eq, hdist_eq] using hN j hj_ge.le, hj_mem⟩
    by_contra hne
    obtain ⟨j, hj_lt, hj_eq⟩ := ht1 (|1 - @dist M pmM.toDist (.leaf p₀.1) (.leaf p₀.2)| / 2)
      (div_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))) (by norm_num))
    have hd1 : dJ (φ j) (.leaf p₀.1) (.leaf p₀.2) = 1 := by
      rw [← hj_eq]; exact (hex_p (φ j)).choose_spec
    rw [hd1] at hj_lt
    have hpos : 0 < |1 - @dist M pmM.toDist (.leaf p₀.1) (.leaf p₀.2)| :=
      abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    linarith
  rcases hdiam_star_eq1 with ⟨⟨i₁, i₂⟩, hi₁₂⟩
  have hne₁₂ : i₁ ≠ i₂ := by
    intro heq
    rw [heq, @dist_self M pmM] at hi₁₂
    norm_num at hi₁₂
  have _ : Nonempty Z := ⟨((MidExpr.leaf ⟨0, hk⟩ : M) : Z)⟩
  have hJZ_ge1 : 1 ≤ JZ := by
    have htri : ∀ z : Z, @dist Z catZ.toPseudoMetricSpace.toDist
        ((MidExpr.leaf i₁ : M) : Z) ((MidExpr.leaf i₂ : M) : Z) ≤
        ∑ i : Fin k, @dist Z catZ.toPseudoMetricSpace.toDist z ((MidExpr.leaf i : M) : Z) := by
      intro z
      have h1 : @dist Z catZ.toPseudoMetricSpace.toDist
          ((MidExpr.leaf i₁ : M) : Z) ((MidExpr.leaf i₂ : M) : Z) ≤
          @dist Z catZ.toPseudoMetricSpace.toDist z ((MidExpr.leaf i₁ : M) : Z) +
          @dist Z catZ.toPseudoMetricSpace.toDist z ((MidExpr.leaf i₂ : M) : Z) :=
        @dist_triangle_left Z catZ.toPseudoMetricSpace _ _ z
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i₁, i₂})
        (f := fun i : Fin k => @dist Z catZ.toPseudoMetricSpace.toDist z
          ((MidExpr.leaf i : M) : Z)) (fun _ _ _ => @dist_nonneg Z catZ.toPseudoMetricSpace _ _)
      rw [Finset.sum_pair hne₁₂] at h2
      exact h1.trans h2
    have hd_Z : @dist Z catZ.toPseudoMetricSpace.toDist
        ((MidExpr.leaf i₁ : M) : Z) ((MidExpr.leaf i₂ : M) : Z) = 1 := by
      rw [@UniformSpace.Completion.dist_eq M pmM]; exact hi₁₂
    refine le_ciInf fun z => hd_Z ▸ htri z
  have hR_lt : (1 - ε / 2) * JZ < R_sup := by
    have : 0 < (ε / 2) * JZ := by positivity
    linarith [hJ_Z_le_R]
  have _ : Nonempty PIdx := ⟨⟨⟨1, Nat.one_pos⟩, fun _ => 1, ⟨fun _ => 0, one_ne_zero⟩⟩⟩
  obtain ⟨⟨⟨a, ha⟩, A, hA⟩, hRate_gt⟩ := exists_lt_of_lt_ciSup hR_lt
  change (1 - ε / 2) * JZ < PStar (kLegTensor MidExpr.leaf a A hA) / (a : ℝ) at hRate_gt
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  have hJZ_lt : JZ < JZ + δ / 2 := by linarith
  obtain ⟨z₀, hz₀⟩ := exists_lt_of_ciInf_lt hJZ_lt
  have hdense := Metric.denseRange_iff.mp
    (@UniformSpace.Completion.denseRange_coe M pmM.toUniformSpace)
  obtain ⟨r₀, hr₀⟩ := hdense z₀ (δ / (2 * (k : ℝ))) (by positivity)
  rw [@dist_comm Z catZ.toPseudoMetricSpace] at hr₀
  have hsum_r₀ : ∑ i : Fin k, @dist M pmM.toDist r₀ (.leaf i) < JZ + δ := by
    have htri : ∑ i : Fin k, @dist Z catZ.toPseudoMetricSpace.toDist (r₀ : Z)
        ((MidExpr.leaf i : M) : Z) ≤
        ∑ i : Fin k, (@dist Z catZ.toPseudoMetricSpace.toDist (r₀ : Z) z₀ +
          @dist Z catZ.toPseudoMetricSpace.toDist z₀ ((MidExpr.leaf i : M) : Z)) :=
      Finset.sum_le_sum fun i _ => @dist_triangle Z catZ.toPseudoMetricSpace _ _ _
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at htri
    have h1 : (k : ℝ) * @dist Z catZ.toPseudoMetricSpace.toDist (r₀ : Z) z₀ < δ / 2 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      calc (k : ℝ) * @dist Z catZ.toPseudoMetricSpace.toDist (r₀ : Z) z₀ <
            (k : ℝ) * (δ / (2 * (k : ℝ))) := mul_lt_mul_of_pos_left hr₀ hk_pos
        _ = δ / 2 := by field_simp [hk_pos.ne']
    have hEq : ∑ i : Fin k, @dist M pmM.toDist r₀ (.leaf i) =
        ∑ i : Fin k, @dist Z catZ.toPseudoMetricSpace.toDist (r₀ : Z)
          ((MidExpr.leaf i : M) : Z) :=
      Finset.sum_congr rfl fun i _ => (@UniformSpace.Completion.dist_eq M pmM r₀ (.leaf i)).symm
    linarith [hEq, htri, h1, hz₀]
  have hEv_J : ∀ᶠ n in Filter.atTop,
      scale (φ n) * J_centerSum (T_seq (φ n)) (x_seq (φ n)) < JZ + δ := by
    have ht : Filter.Tendsto (fun n => ∑ i : Fin k, dJ (φ n) r₀ (.leaf i)) Filter.atTop
        (nhds (∑ i : Fin k, @dist M pmM.toDist r₀ (.leaf i))) :=
      tendsto_finsetSum Finset.univ fun i _ => hdStar_tend r₀ (.leaf i)
    refine (ht.eventually (gt_mem_nhds hsum_r₀)).mono fun n hn => ?_
    have hJle := J_centerSum_le (T_seq (φ n)) (x_seq (φ n)) (evalJ (φ n) r₀)
    have hmul := mul_le_mul_of_nonneg_left hJle (hscale_pos (φ n)).le
    rw [Finset.mul_sum] at hmul
    exact hmul.trans_lt hn
  have hEv_P : ∀ᶠ n in Filter.atTop,
      (1 - ε / 2) * JZ < P_j (φ n) (mapTensorLoc (evalJ (φ n))
        (kLegTensor MidExpr.leaf a A hA)) / (a : ℝ) :=
    ((hPStar_tend (kLegTensor MidExpr.leaf a A hA)).div_const (a : ℝ)).eventually
      (lt_mem_nhds hRate_gt)
  have ha_pos_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  let eta : ℝ := ε / 4
  have hgap : (1 - ε) * (JZ + δ) < (1 - eta) * ((1 - ε / 2) * JZ) := by
    dsimp only [δ, eta]
    have h1 : 0 ≤ ε * (JZ - 1) := mul_nonneg hε0.le (sub_nonneg.mpr hJZ_ge1)
    have h2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have h3 : 0 < ε ^ 2 * JZ := mul_pos h2 (by linarith)
    linarith
  have hEv_ratio : ∀ᶠ n in Filter.atTop,
      (1 - eta) * (1 / (a : ℝ)) ≤ ((t_seq (φ n) / a : ℕ) : ℝ) / (t_seq (φ n) : ℝ) := by
    have hN : ∃ N₀ : ℕ, (a : ℝ) / eta ≤ (N₀ : ℝ) := exists_nat_ge _
    rcases hN with ⟨N₀, hN₀⟩
    refine Filter.eventually_atTop.mpr ⟨N₀ + a, fun n hn => ?_⟩
    have hn_phi : N₀ + a ≤ t_seq (φ n) := by
      have h1 : N₀ + a ≤ φ n + 1 := by
        have hle : n ≤ φ n := hφ_mono.id_le n
        omega
      exact h1.trans (ht_ge (φ n))
    have ht_pos : (0 : ℝ) < (t_seq (φ n) : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le ha (le_trans (Nat.le_add_left a N₀) hn_phi)
    have hdiv_rem : (t_seq (φ n) : ℝ) - (a : ℝ) < (a : ℝ) * ((t_seq (φ n) / a : ℕ) : ℝ) := by
      have hmod := Nat.div_add_mod (t_seq (φ n)) a
      have hmlt := Nat.mod_lt (t_seq (φ n)) ha
      have hr : (t_seq (φ n) : ℝ) =
          (a : ℝ) * ((t_seq (φ n) / a : ℕ) : ℝ) + ((t_seq (φ n) % a : ℕ) : ℝ) := by
        exact_mod_cast hmod.symm
      have hm_r : ((t_seq (φ n) % a : ℕ) : ℝ) < (a : ℝ) := by exact_mod_cast hmlt
      linarith
    rw [mul_one_div, div_le_div_iff₀ ha_pos_r ht_pos]
    have hN_le : (a : ℝ) / eta ≤ (t_seq (φ n) : ℝ) := hN₀.trans (by
      exact_mod_cast le_trans (Nat.le_add_right N₀ a) hn_phi)
    have ha_le_eta : (a : ℝ) ≤ eta * (t_seq (φ n) : ℝ) :=
      (div_le_iff₀' (show 0 < eta by positivity)).mp hN_le
    linarith
  have hEv_t : ∀ᶠ n in Filter.atTop, a ≤ t_seq (φ n) :=
    Filter.eventually_atTop.mpr ⟨a, fun n hn => by
      have hle : n ≤ φ n := hφ_mono.id_le n
      have := ht_ge (φ n)
      omega⟩
  obtain ⟨n, ⟨hJn, ⟨hPn, hRn⟩⟩, htn⟩ :=
    ((hEv_J.and (hEv_P.and hEv_ratio)).and hEv_t).exists
  have hqa : (t_seq (φ n) / a) * a ≤ t_seq (φ n) := Nat.div_mul_le_self _ _
  have hmap_k : mapTensorLoc (evalJ (φ n)) (kLegTensor MidExpr.leaf a A hA) =
      kLegTensor (x_seq (φ n)) a A hA := rfl
  obtain ⟨B, hB, hpack⟩ := @exists_kLegTensor_pack_le (T_seq (φ n)).Carrier (pmJ (φ n))
    (P_j (φ n)) (scale (φ n)) (hP_j (φ n)) k a (t_seq (φ n) / a) (t_seq (φ n)) hqa
    (x_seq (φ n)) A hA
  rw [← hmap_k] at hpack
  have ht_pos : (0 : ℝ) < (t_seq (φ n) : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le ha htn
  have hP_pos : 0 ≤ P_j (φ n) (mapTensorLoc (evalJ (φ n)) (kLegTensor MidExpr.leaf a A hA)) :=
    mul_nonneg (hscale_pos (φ n)).le ((T_seq (φ n)).price_nonneg _)
  have hbad_n := hbad (φ n) B hB
  have hbad_scaled : P_j (φ n) (kLegTensor (x_seq (φ n)) (t_seq (φ n)) B hB) /
      (t_seq (φ n) : ℝ) < (1 - ε) * (scale (φ n) * J_centerSum (T_seq (φ n)) (x_seq (φ n))) := by
    dsimp only [P_j]
    have hmul := mul_lt_mul_of_pos_left hbad_n (hscale_pos (φ n))
    linarith [mul_div_assoc' (scale (φ n))
      ((T_seq (φ n)).price (kLegTensor (x_seq (φ n)) (t_seq (φ n)) B hB)) (t_seq (φ n) : ℝ)]
  have hlow : (1 - eta) * ((1 - ε / 2) * JZ) <
      P_j (φ n) (kLegTensor (x_seq (φ n)) (t_seq (φ n)) B hB) / (t_seq (φ n) : ℝ) := by
    have h1 : (1 - eta) * (P_j (φ n) (mapTensorLoc (evalJ (φ n))
        (kLegTensor MidExpr.leaf a A hA)) / (a : ℝ)) ≤
        (((t_seq (φ n) / a : ℕ) : ℝ) / (t_seq (φ n) : ℝ)) *
          P_j (φ n) (mapTensorLoc (evalJ (φ n)) (kLegTensor MidExpr.leaf a A hA)) := by
      have hmul := mul_le_mul_of_nonneg_right hRn hP_pos
      calc (1 - eta) * (P_j (φ n) (mapTensorLoc (evalJ (φ n))
              (kLegTensor MidExpr.leaf a A hA)) / (a : ℝ))
        _ = (1 - eta) * (1 / (a : ℝ)) *
              P_j (φ n) (mapTensorLoc (evalJ (φ n)) (kLegTensor MidExpr.leaf a A hA)) := by ring
        _ ≤ (((t_seq (φ n) / a : ℕ) : ℝ) / (t_seq (φ n) : ℝ)) *
              P_j (φ n) (mapTensorLoc (evalJ (φ n)) (kLegTensor MidExpr.leaf a A hA)) := hmul
    have h2 : (((t_seq (φ n) / a : ℕ) : ℝ) / (t_seq (φ n) : ℝ)) *
          P_j (φ n) (mapTensorLoc (evalJ (φ n)) (kLegTensor MidExpr.leaf a A hA)) ≤
        P_j (φ n) (kLegTensor (x_seq (φ n)) (t_seq (φ n)) B hB) / (t_seq (φ n) : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hpack ht_pos.le
      calc (((t_seq (φ n) / a : ℕ) : ℝ) / (t_seq (φ n) : ℝ)) *
            P_j (φ n) (mapTensorLoc (evalJ (φ n)) (kLegTensor MidExpr.leaf a A hA))
        _ = (((t_seq (φ n) / a : ℕ) : ℝ) *
            P_j (φ n) (mapTensorLoc (evalJ (φ n)) (kLegTensor MidExpr.leaf a A hA))) /
            (t_seq (φ n) : ℝ) := by ring
        _ ≤ P_j (φ n) (kLegTensor (x_seq (φ n)) (t_seq (φ n)) B hB) / (t_seq (φ n) : ℝ) := hdiv
    have h3 : (1 - eta) * ((1 - ε / 2) * JZ) <
        (1 - eta) * (P_j (φ n) (mapTensorLoc (evalJ (φ n))
          (kLegTensor MidExpr.leaf a A hA)) / (a : ℝ)) :=
      mul_lt_mul_of_pos_left hPn (by dsimp only [eta]; linarith)
    exact h3.trans_le (h1.trans h2)
  have hup : (1 - ε) * (scale (φ n) * J_centerSum (T_seq (φ n)) (x_seq (φ n))) <
      (1 - ε) * (JZ + δ) :=
    mul_lt_mul_of_pos_left hJn (sub_pos.mpr hε1)
  linarith

theorem GeometryBridgeProp_from_S1S2 (hS1S2 : S1S2Hypotheses) :
    GeometryBridgeProp :=
  ⟨fun V _ _ d => wireAdmissible_embeds_in_testSpace hS1S2 V d,
   fun k ε hk hε0 hε1 => compactness_rank_rate_lower_bound hS1S2 k ε hk hε0 hε1⟩

end Superlinear.GeometryBridge
