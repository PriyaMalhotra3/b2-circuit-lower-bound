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

public import Superlinear.CompressionBridge.CompressionDiagFlat

/-!
# Compression-to-Diag Canonical Step Facts (`§4B.3c`, pure part)

`MemStmt`-independent prefix-sum helpers and the structural obligations of the generic move
compilers (`hBuildRefine`, ...) for the canonical `FlatStep`s of `CompressionDiagFlat`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section PrefixSums

lemma finPrefixOff_eq_sum_lt : ∀ {m : ℕ} (w : Fin m → ℕ) (i : ℕ) (hi : i < m),
    finPrefixOff w ⟨i, hi⟩ = ∑ j : Fin m, if j.val < i then w j else 0
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, w, 0, _ => by
    simp [finPrefixOff]
  | m + 1, w, i + 1, hi => by
    have hi' : i < m + 1 := Nat.lt_of_succ_lt hi
    have ih := finPrefixOff_eq_sum_lt (fun j : Fin m => w j.succ) i (Nat.lt_of_succ_lt_succ hi)
    change w 0 + finPrefixOff (fun j : Fin m => w j.succ) ⟨i, Nat.lt_of_succ_lt_succ hi⟩ = _
    rw [ih, Fin.sum_univ_succ]
    simp

def finPrefixTake {m : ℕ} (w : Fin m → ℕ) (q : ℕ) : ℕ :=
  ∑ j : Fin m, if j.val < q then w j else 0

lemma finPrefixTake_zero {m : ℕ} (w : Fin m → ℕ) : finPrefixTake w 0 = 0 := by
  simp [finPrefixTake]

lemma finPrefixTake_full {m : ℕ} (w : Fin m → ℕ) :
    finPrefixTake w m = ∑ j : Fin m, w j := by
  simp only [finPrefixTake]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos j.isLt]

lemma finPrefixTake_succ {m : ℕ} (w : Fin m → ℕ) {i : ℕ} (hi : i < m) :
    finPrefixTake w (i + 1) = finPrefixTake w i + w ⟨i, hi⟩ := by
  have hdiff : ∀ j : Fin m,
      (if j.val < i + 1 then w j else 0) =
        (if j.val < i then w j else 0) + (if j.val = i then w j else 0) := fun j => by
    by_cases hlt : j.val < i
    · have hlt1 : j.val < i + 1 := by omega
      have hne : j.val ≠ i := by omega
      simp [hlt, hlt1, hne]
    · by_cases heq : j.val = i
      · subst heq; simp
      · have hnot : ¬ j.val < i + 1 := by omega
        simp [hlt, hnot, heq]
  simp only [finPrefixTake, hdiff, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => by
    have : j.val ≠ i := fun h => hj (Fin.ext h)
    simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

end PrefixSums

section CanonSteps

/-! #### §4B.3c.0: Shared list and prefix-sum helpers -/

lemma finPrefixOff_eq_finPrefixTake {m : ℕ} (w : Fin m → ℕ) (i : Fin m) :
    finPrefixOff w i = finPrefixTake w i.val :=
  finPrefixOff_eq_sum_lt w i.val i.isLt

/-- `finPrefixTake` is invariant under reindexing along a length equality. -/
lemma finPrefixTake_congr {m₁ m₂ : ℕ} (hm : m₁ = m₂) (w₁ : Fin m₁ → ℕ) (w₂ : Fin m₂ → ℕ)
    (hw : ∀ (j : ℕ) (h₁ : j < m₁) (h₂ : j < m₂), w₁ ⟨j, h₁⟩ = w₂ ⟨j, h₂⟩) (q : ℕ) :
    finPrefixTake w₁ q = finPrefixTake w₂ q := by
  subst hm
  have hw' : w₁ = w₂ := funext fun j => hw j.val j.isLt j.isLt
  rw [hw']

/-- Indicator sum over an enumeration of a subtype picks the unique matching index. -/
lemma sum_ite_enum_eq {α : Type*} [DecidableEq α] {P : α → Prop} {n : ℕ} (σ : Fin n ≃ {a // P a})
    (f : Fin n → ℕ) (x : α) (hx : P x) :
    (∑ j : Fin n, if (σ j).1 = x then f j else 0) = f (σ.symm ⟨x, hx⟩) := by
  rw [Finset.sum_eq_single (σ.symm ⟨x, hx⟩)]
  · rw [if_pos (by rw [σ.apply_symm_apply])]
  · intro j _ hj
    rw [if_neg]
    intro h
    apply hj
    rw [Equiv.eq_symm_apply]
    exact Subtype.ext h
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `List.flatMap` as `flatten ∘ map`. -/
lemma list_flatMap_eq_flatten_map {α β : Type*} (f : α → List β) :
    ∀ l : List α, l.flatMap f = (l.map f).flatten
  | [] => rfl
  | _ :: t => by simp [list_flatMap_eq_flatten_map f t]

/-- Mapping over `List.finRange l.length` via `getElem` agrees with `List.map`. -/
lemma list_finRange_map_getElem {α β : Type*} (l : List α) (f : α → β) :
    (List.finRange l.length).map (fun j => f (l[j.val]'j.isLt)) = l.map f :=
  List.ext_getElem (by simp) (fun _ _ _ => by simp)

/-- Mapping after a `filterMap` that drops elements satisfying `p` (dependent form). -/
lemma list_map_filterMap_dite_neg {α β γ : Type*} (p : α → Prop) [DecidablePred p]
    (g : (a : α) → ¬p a → β) (h : β → γ) :
    ∀ l : List α,
      (l.filterMap fun a => if ha : p a then none else some (g a ha)).map h =
        l.filterMap fun a => if ha : p a then none else some (h (g a ha))
  | [] => rfl
  | a :: t => by
    by_cases ha : p a
    · simp [ha, list_map_filterMap_dite_neg p g h t]
    · simp [ha, list_map_filterMap_dite_neg p g h t]

/-- Mapping after a `filterMap` that keeps elements satisfying `p` (dependent form). -/
lemma list_map_filterMap_dite_pos {α β γ : Type*} (p : α → Prop) [DecidablePred p]
    (g : (a : α) → p a → β) (h : β → γ) :
    ∀ l : List α,
      (l.filterMap fun a => if ha : p a then some (g a ha) else none).map h =
        l.filterMap fun a => if ha : p a then some (h (g a ha)) else none
  | [] => rfl
  | a :: t => by
    by_cases ha : p a
    · simp [ha, list_map_filterMap_dite_pos p g h t]
    · simp [ha, list_map_filterMap_dite_pos p g h t]

/-- Partitioning a list by a predicate preserves the sum of a weight function. -/
lemma list_sum_filterMap_partition {α : Type*} (p : α → Prop) [DecidablePred p] (f : α → ℕ) :
    ∀ l : List α,
      (l.filterMap fun a => if p a then none else some (f a)).sum +
        (l.filterMap fun a => if p a then some (f a) else none).sum = (l.map f).sum
  | [] => rfl
  | a :: t => by
    have ih := list_sum_filterMap_partition p f t
    by_cases ha : p a <;> simp [ha] <;> omega

/-- Any witness matching `e` in `S.outSlots` determines its canonical outgoing offset uniquely. -/
lemma canonSlots_outOff_eq_of_slot {sh : FGShape} (S : CanonSlots sh) {w : sh.Pos}
    {j : Fin (S.outDeg w)} {e : sh.Arc} (he : (S.outSlots w j).1 = e) :
    S.outOff w j = S.outOff (sh.src e) ((S.outSlots (sh.src e)).symm ⟨e, rfl⟩) := by
  have hw : sh.src e = w := (congrArg sh.src he.symm).trans (S.outSlots w j).2
  subst hw
  congr 1
  exact (S.outSlots _).injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext he)

/-- Any witness matching `e` in `S.inSlots` determines its canonical incoming offset uniquely. -/
lemma canonSlots_inOff_eq_of_slot {sh : FGShape} (S : CanonSlots sh) {w : sh.Pos}
    {j : Fin (S.inDeg w)} {e : sh.Arc} (he : (S.inSlots w j).1 = e) :
    S.inOff w j = S.inOff (sh.dst e) ((S.inSlots (sh.dst e)).symm ⟨e, rfl⟩) := by
  have hw : sh.dst e = w := (congrArg sh.dst he.symm).trans (S.inSlots w j).2
  subst hw
  congr 1
  exact (S.inSlots _).injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext he)

/-- Values of list entries agree along an equality of the indexing arc. -/
lemma fine_getElem_val_congr {sh : FGShape} {A : Type} {g : A → sh.Arc}
    (fine : ∀ c : sh.Arc, List {e : A // g e = c}) {c₁ c₂ : sh.Arc} (h : c₁ = c₂)
    (k : ℕ) (hk₁ : k < (fine c₁).length) (hk₂ : k < (fine c₂).length) :
    ((fine c₁)[k]'hk₁).1 = ((fine c₂)[k]'hk₂).1 := by
  subst h
  rfl

/-! #### §4B.3c.1: `flatStep_refine` obligations for `hBuildRefine` -/

/-- Enumerated fine lists of `flatStep_refine` under arc enumerations `cA` (old), `cA'` (new). -/
def refineFineList {sh : FGShape} {A : Type} {g : A → sh.Arc}
    (fine : ∀ c : sh.Arc, List {e : A // g e = c})
    {numA numA' : ℕ} (cA : Fin numA ≃ sh.Arc) (cA' : Fin numA' ≃ A) (c : Fin numA) :
    List (Fin numA') :=
  (fine (cA c)).map fun e => cA'.symm e.1

lemma refineFineList_length {sh : FGShape} {A : Type} {g : A → sh.Arc}
    (fine : ∀ c : sh.Arc, List {e : A // g e = c})
    {numA numA' : ℕ} (cA : Fin numA ≃ sh.Arc) (cA' : Fin numA' ≃ A) (c : Fin numA) :
    (refineFineList fine cA cA' c).length = (fine (cA c)).length :=
  List.length_map _

lemma refineFineList_getElem {sh : FGShape} {A : Type} {g : A → sh.Arc}
    (fine : ∀ c : sh.Arc, List {e : A // g e = c})
    {numA numA' : ℕ} (cA : Fin numA ≃ sh.Arc) (cA' : Fin numA' ≃ A) (c : Fin numA)
    (k : ℕ) (hk : k < (refineFineList fine cA cA' c).length) :
    cA' ((refineFineList fine cA cA' c)[k]'hk) =
      ((fine (cA c))[k]'(by rw [← refineFineList_length fine cA cA' c]; exact hk)).1 := by
  simp only [refineFineList, List.getElem_map, Equiv.apply_symm_apply]

/-- Entries of `refineFineList` at `cA.symm x` read the fine list of `x` directly. -/
lemma refineFineList_symm_getElem {sh : FGShape} {A : Type} {g : A → sh.Arc}
    (fine : ∀ c : sh.Arc, List {e : A // g e = c})
    {numA numA' : ℕ} (cA : Fin numA ≃ sh.Arc) (cA' : Fin numA' ≃ A) (x : sh.Arc)
    (k : ℕ) (hk : k < (refineFineList fine cA cA' (cA.symm x)).length)
    (hk' : k < (fine x).length) :
    cA' ((refineFineList fine cA cA' (cA.symm x))[k]'hk) = ((fine x)[k]'hk').1 :=
  (refineFineList_getElem fine cA cA' (cA.symm x) k hk).trans
    (fine_getElem_val_congr fine (cA.apply_symm_apply x) k _ hk')

lemma refineFineList_symm_length {sh : FGShape} {A : Type} {g : A → sh.Arc}
    (fine : ∀ c : sh.Arc, List {e : A // g e = c})
    {numA numA' : ℕ} (cA : Fin numA ≃ sh.Arc) (cA' : Fin numA' ≃ A) (x : sh.Arc) :
    (refineFineList fine cA cA' (cA.symm x)).length = (fine x).length := by
  rw [refineFineList_length, cA.apply_symm_apply]

lemma refine_fineSum {sh : FGShape} {A : Type} {g : A → sh.Arc}
    {bA : A → ℕ} {fine : ∀ c : sh.Arc, List {e : A // g e = c}}
    (hsum : ∀ c, sh.b c = ∑ k : Fin (fine c).length, bA ((fine c)[k.val]'k.isLt).1)
    {numA numA' : ℕ} (cA : Fin numA ≃ sh.Arc) (cA' : Fin numA' ≃ A) (c : Fin numA) :
    ∑ k : Fin (refineFineList fine cA cA' c).length,
      bA (cA' ((refineFineList fine cA cA' c)[k.val]'k.isLt)) = sh.b (cA c) := by
  rw [hsum (cA c)]
  refine Fintype.sum_equiv (finCongr (refineFineList_length fine cA cA' c)) _ _ fun k => ?_
  exact congrArg bA (refineFineList_getElem fine cA cA' c k.val k.isLt)

lemma refine_outList_eq {sh : FGShape} (S : CanonSlots sh) {A : Type} [Fintype A]
    [DecidableEq A] (g : A → sh.Arc) (bA : A → ℕ) (fine : ∀ c : sh.Arc, List {e : A // g e = c})
    (fine_nd : ∀ c, (fine c).Nodup) (fine_mem : ∀ c e, e ∈ fine c)
    {numA numA' : ℕ} (cA : Fin numA ≃ sh.Arc) (cA' : Fin numA' ≃ A) (v : sh.Pos) :
    (List.finRange ((S.refine g bA fine fine_nd fine_mem).outDeg v)).map
        (fun j => (cA'.symm ((S.refine g bA fine fine_nd fine_mem).outSlots v j).1).val) =
      ((List.finRange (S.outDeg v)).map fun i =>
        (refineFineList fine cA cA' (cA.symm (S.outSlots v i).1)).map (·.val)).flatten := by
  have h1 : (List.finRange ((S.refine g bA fine fine_nd fine_mem).outDeg v)).map
      (fun j => (cA'.symm ((S.refine g bA fine fine_nd fine_mem).outSlots v j).1).val) =
      (refineOutList S g fine v).map (fun e => (cA'.symm e.1).val) := by
    change (List.finRange (refineOutList S g fine v).length).map
      (fun j => (cA'.symm ((refineOutList S g fine v)[j.val]'j.isLt).1).val) = _
    exact List.ext_getElem (by simp) (fun i _ _ => by simp)
  rw [h1]
  dsimp only [refineOutList]
  rw [list_flatMap_eq_flatten_map, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.map_map]
  unfold refineFineList
  rw [cA.apply_symm_apply, List.map_map]
  rfl

lemma refine_inList_eq {sh : FGShape} (S : CanonSlots sh) {A : Type} [Fintype A]
    [DecidableEq A] (g : A → sh.Arc) (bA : A → ℕ) (fine : ∀ c : sh.Arc, List {e : A // g e = c})
    (fine_nd : ∀ c, (fine c).Nodup) (fine_mem : ∀ c e, e ∈ fine c)
    {numA numA' : ℕ} (cA : Fin numA ≃ sh.Arc) (cA' : Fin numA' ≃ A) (v : sh.Pos) :
    (List.finRange ((S.refine g bA fine fine_nd fine_mem).inDeg v)).map
        (fun j => (cA'.symm ((S.refine g bA fine fine_nd fine_mem).inSlots v j).1).val) =
      ((List.finRange (S.inDeg v)).map fun i =>
        (refineFineList fine cA cA' (cA.symm (S.inSlots v i).1)).map (·.val)).flatten := by
  have h1 : (List.finRange ((S.refine g bA fine fine_nd fine_mem).inDeg v)).map
      (fun j => (cA'.symm ((S.refine g bA fine fine_nd fine_mem).inSlots v j).1).val) =
      (refineInList S g fine v).map (fun e => (cA'.symm e.1).val) := by
    change (List.finRange (refineInList S g fine v).length).map
      (fun j => (cA'.symm ((refineInList S g fine v)[j.val]'j.isLt).1).val) = _
    exact List.ext_getElem (by simp) (fun i _ _ => by simp)
  rw [h1]
  dsimp only [refineInList]
  rw [list_flatMap_eq_flatten_map, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.map_map]
  unfold refineFineList
  rw [cA.apply_symm_apply, List.map_map]
  rfl

section RefineStepFacts

variable {sh : FGShape} (S : CanonSlots sh) {A : Type} [Fintype A] [DecidableEq A]
  (g : A → sh.Arc) (bA : A → ℕ) (fine : ∀ c : sh.Arc, List {e : A // g e = c})
  (fine_nd : ∀ c, (fine c).Nodup) (fine_mem : ∀ c e, e ∈ fine c)
  (hsum : ∀ c, sh.b c = ∑ k : Fin (fine c).length, bA ((fine c)[k.val]'k.isLt).1)
  (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib [])

lemma flatStep_refine_children (w : sh.Pos) :
    (flatStep_refine S g bA fine fine_nd fine_mem hsum lib libEq hLibOK).children w =
      [⟨w, rfl⟩] :=
  rfl

lemma flatStep_refine_tau (w : sh.Pos) :
    (flatStep_refine S g bA fine fine_nd fine_mem hsum lib libEq hLibOK).τ w = 0 :=
  rfl

lemma flatStep_refine_pK (w : sh.Pos) :
    ((flatStep_refine S g bA fine fine_nd fine_mem hsum lib libEq hLibOK).pK w).numHid = 0 ∧
      ((flatStep_refine S g bA fine fine_nd fine_mem hsum lib libEq hLibOK).pK w).ops = [] :=
  ⟨rfl, rfl⟩

/-- Explicit `copies` of `flatStep_refine` (one block per fine sub-arc, both sides). -/
lemma flatStep_refine_copies (w : sh.Pos)
    (i0 : Fin ((flatStep_refine S g bA fine fine_nd fine_mem hsum lib libEq hLibOK).children
      w).length) :
    (flatStep_refine S g bA fine fine_nd fine_mem hsum lib libEq hLibOK).copies w i0 =
      ((List.finRange (S.outDeg w)).flatMap fun i =>
        (List.finRange (fine (S.outSlots w i).1).length).map fun k =>
          (S.outOff w i + finPrefixOff (fun k' : Fin (fine (S.outSlots w i).1).length =>
              bA ((fine (S.outSlots w i).1)[k'.val]'k'.isLt).1) k,
            (S.refine g bA fine fine_nd fine_mem).outOff w
              (((S.refine g bA fine fine_nd fine_mem).outSlots w).symm
                ⟨((fine (S.outSlots w i).1)[k.val]'k.isLt).1,
                  (congrArg sh.src ((fine (S.outSlots w i).1)[k.val]'k.isLt).2).trans
                    (S.outSlots w i).2⟩),
            bA ((fine (S.outSlots w i).1)[k.val]'k.isLt).1)) ++
      ((List.finRange (S.inDeg w)).flatMap fun i =>
        (List.finRange (fine (S.inSlots w i).1).length).map fun k =>
          (S.inOff w i + finPrefixOff (fun k' : Fin (fine (S.inSlots w i).1).length =>
              bA ((fine (S.inSlots w i).1)[k'.val]'k'.isLt).1) k,
            (S.refine g bA fine fine_nd fine_mem).inOff w
              (((S.refine g bA fine fine_nd fine_mem).inSlots w).symm
                ⟨((fine (S.inSlots w i).1)[k.val]'k.isLt).1,
                  (congrArg sh.dst ((fine (S.inSlots w i).1)[k.val]'k.isLt).2).trans
                    (S.inSlots w i).2⟩),
            bA ((fine (S.inSlots w i).1)[k.val]'k.isLt).1)) :=
  rfl

end RefineStepFacts

/-- One side (out or in) of the `hBuildRefine` copy-list identity for `flatStep_refine`. -/
lemma refine_copies_side_eq {sh : FGShape} {A : Type} [DecidableEq A] {g : A → sh.Arc} (bA : A → ℕ)
    (fine : ∀ c : sh.Arc, List {e : A // g e = c})
    {numA numA' : ℕ} (cA : Fin numA ≃ sh.Arc) (cA' : Fin numA' ≃ A)
    {P : A → Prop} {nS : ℕ} (σ : Fin nS ≃ {a // P a}) (offS : Fin nS → ℕ)
    (x : sh.Arc) (base : ℕ) (hP : ∀ e : {e : A // g e = x}, P e.1) :
    ((List.finRange (fine x).length).map fun k =>
        let e := (fine x)[k.val]'k.isLt
        (base + finPrefixOff (fun k' : Fin (fine x).length =>
            bA ((fine x)[k'.val]'k'.isLt).1) k,
          offS (σ.symm ⟨e.1, hP e⟩), bA e.1)) =
      ((List.finRange (refineFineList fine cA cA' (cA.symm x)).length).map fun k =>
        let e := (refineFineList fine cA cA' (cA.symm x))[k.val]'k.isLt
        (base + finPrefixTake (fun q : Fin (refineFineList fine cA cA' (cA.symm x)).length =>
            bA (cA' ((refineFineList fine cA cA' (cA.symm x))[q.val]'q.isLt))) k.val,
          ∑ j : Fin nS, if (σ j).1 = cA' e then offS j else 0,
          bA (cA' e))) := by
  have hlen := refineFineList_symm_length fine cA cA' x
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, hlen]
  · intro m hm1 hm2
    simp only [List.length_map, List.length_finRange] at hm1 hm2
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hget := refineFineList_symm_getElem fine cA cA' x m hm2 hm1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only
      rw [finPrefixOff_eq_finPrefixTake]
      congr 1
      refine finPrefixTake_congr hlen.symm _ _ (fun j h₁ h₂ => ?_) m
      exact congrArg bA (refineFineList_symm_getElem fine cA cA' x j h₂ h₁).symm
    · dsimp only
      rw [sum_ite_enum_eq σ offS _ (by rw [hget]; exact hP _)]
      congr 2
      exact Subtype.ext hget.symm
    · dsimp only
      rw [hget]

/-- Full `hCp` identity of `hBuildRefine` for the canonical `flatStep_refine`. -/
lemma flatStep_refine_hCp {sh : FGShape} (S : CanonSlots sh) {A : Type} [Fintype A]
    [DecidableEq A] (g : A → sh.Arc) (bA : A → ℕ) (fine : ∀ c : sh.Arc, List {e : A // g e = c})
    (fine_nd : ∀ c, (fine c).Nodup) (fine_mem : ∀ c e, e ∈ fine c)
    (hsum : ∀ c, sh.b c = ∑ k : Fin (fine c).length, bA ((fine c)[k.val]'k.isLt).1)
    (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib [])
    {numA numA' : ℕ} (cA : Fin numA ≃ sh.Arc) (cA' : Fin numA' ≃ (sh.refineShape g bA).Arc)
    (v : sh.Pos)
    (i0 : Fin ((flatStep_refine S g bA fine fine_nd fine_mem hsum lib libEq hLibOK).children
      v).length) :
    let S' := S.refine g bA fine fine_nd fine_mem
    let fineList := refineFineList fine cA cA'
    (flatStep_refine S g bA fine fine_nd fine_mem hsum lib libEq hLibOK).copies v i0 =
      ((List.finRange (S.outDeg v)).map fun i =>
        (List.finRange (fineList (cA.symm (S.outSlots v i).1)).length).map fun k =>
          let c := cA.symm (S.outSlots v i).1
          let e := (fineList c)[k.val]'k.isLt
          (S.outOff v i + finPrefixTake (fun q =>
            (sh.refineShape g bA).b (cA' ((fineList c)[q.val]'q.isLt))) k.val,
           ∑ j : Fin (S'.outDeg v),
             if (S'.outSlots v j).1 = cA' e then S'.outOff v j else 0,
           (sh.refineShape g bA).b (cA' e))).flatten ++
      ((List.finRange (S.inDeg v)).map fun i =>
        (List.finRange (fineList (cA.symm (S.inSlots v i).1)).length).map fun k =>
          let c := cA.symm (S.inSlots v i).1
          let e := (fineList c)[k.val]'k.isLt
          (S.inOff v i + finPrefixTake (fun q =>
            (sh.refineShape g bA).b (cA' ((fineList c)[q.val]'q.isLt))) k.val,
           ∑ j : Fin (S'.inDeg v),
             if (S'.inSlots v j).1 = cA' e then S'.inOff v j else 0,
           (sh.refineShape g bA).b (cA' e))).flatten := by
  intro S' fineList
  rw [flatStep_refine_copies S g bA fine fine_nd fine_mem hsum lib libEq hLibOK v i0]
  rw [list_flatMap_eq_flatten_map, list_flatMap_eq_flatten_map]
  congr 2
  · refine List.map_congr_left fun i _ => ?_
    exact refine_copies_side_eq bA fine cA cA' (S'.outSlots v) (S'.outOff v)
      (S.outSlots v i).1 (S.outOff v i)
      (fun e => (congrArg sh.src e.2).trans (S.outSlots v i).2)
  · refine List.map_congr_left fun i _ => ?_
    exact refine_copies_side_eq bA fine cA cA' (S'.inSlots v) (S'.inOff v)
      (S.inSlots v i).1 (S.inOff v i)
      (fun e => (congrArg sh.dst e.2).trans (S.inSlots v i).2)

/-! #### §4B.3c.2: `flatStep_flip` obligations for `hBuildFlip` / `hRunUnitArcStepAndExec` -/

lemma flip_outDeg_le {sh : FGShape} (S : CanonSlots sh) (rev : sh.Arc → Prop)
    [DecidablePred rev] (w : sh.Pos) :
    (S.flip rev).outDeg w ≤ S.outDeg w + S.inDeg w := by
  change (flipOutList S rev w).length ≤ _
  dsimp only [flipOutList]
  rw [List.length_append]
  exact Nat.add_le_add
    (le_trans (List.length_filterMap_le _ _) (by simp))
    (le_trans (List.length_filterMap_le _ _) (by simp))

lemma flip_inDeg_le {sh : FGShape} (S : CanonSlots sh) (rev : sh.Arc → Prop)
    [DecidablePred rev] (w : sh.Pos) :
    (S.flip rev).inDeg w ≤ S.inDeg w + S.outDeg w := by
  change (flipInList S rev w).length ≤ _
  dsimp only [flipInList]
  rw [List.length_append]
  exact Nat.add_le_add
    (le_trans (List.length_filterMap_le _ _) (by simp))
    (le_trans (List.length_filterMap_le _ _) (by simp))

lemma flip_outList_eq {sh : FGShape} (S : CanonSlots sh) (rev : sh.Arc → Prop)
    [DecidablePred rev] {numA : ℕ} (cA : Fin numA ≃ sh.Arc) (v : sh.Pos) :
    (List.finRange ((S.flip rev).outDeg v)).map
        (fun j => (cA.symm ((S.flip rev).outSlots v j).1).val) =
      ((List.finRange (S.outDeg v)).filterMap fun i =>
        if rev (S.outSlots v i).1 then none else some (cA.symm (S.outSlots v i).1).val) ++
      ((List.finRange (S.inDeg v)).filterMap fun i =>
        if rev (S.inSlots v i).1 then some (cA.symm (S.inSlots v i).1).val else none) := by
  have h1 : (List.finRange ((S.flip rev).outDeg v)).map
      (fun j => (cA.symm ((S.flip rev).outSlots v j).1).val) =
      (flipOutList S rev v).map (fun e => (cA.symm e.1).val) :=
    list_finRange_map_getElem (flipOutList S rev v) (fun e => (cA.symm e.1).val)
  rw [h1]
  dsimp only [flipOutList]
  rw [List.map_append]
  exact congrArg₂ List.append
    (list_map_filterMap_dite_neg (fun i => rev (S.outSlots v i).1) _
      (fun (e : {e : (sh.flipShape rev).Arc // (sh.flipShape rev).src e = v}) =>
        (cA.symm e.1).val) _)
    (list_map_filterMap_dite_pos (fun i => rev (S.inSlots v i).1) _
      (fun (e : {e : (sh.flipShape rev).Arc // (sh.flipShape rev).src e = v}) =>
        (cA.symm e.1).val) _)

lemma flip_inList_eq {sh : FGShape} (S : CanonSlots sh) (rev : sh.Arc → Prop)
    [DecidablePred rev] {numA : ℕ} (cA : Fin numA ≃ sh.Arc) (v : sh.Pos) :
    (List.finRange ((S.flip rev).inDeg v)).map
        (fun j => (cA.symm ((S.flip rev).inSlots v j).1).val) =
      ((List.finRange (S.inDeg v)).filterMap fun i =>
        if rev (S.inSlots v i).1 then none else some (cA.symm (S.inSlots v i).1).val) ++
      ((List.finRange (S.outDeg v)).filterMap fun i =>
        if rev (S.outSlots v i).1 then some (cA.symm (S.outSlots v i).1).val else none) := by
  have h1 : (List.finRange ((S.flip rev).inDeg v)).map
      (fun j => (cA.symm ((S.flip rev).inSlots v j).1).val) =
      (flipInList S rev v).map (fun e => (cA.symm e.1).val) :=
    list_finRange_map_getElem (flipInList S rev v) (fun e => (cA.symm e.1).val)
  rw [h1]
  dsimp only [flipInList]
  rw [List.map_append]
  exact congrArg₂ List.append
    (list_map_filterMap_dite_neg (fun i => rev (S.inSlots v i).1) _
      (fun (e : {e : (sh.flipShape rev).Arc // (sh.flipShape rev).dst e = v}) =>
        (cA.symm e.1).val) _)
    (list_map_filterMap_dite_pos (fun i => rev (S.outSlots v i).1) _
      (fun (e : {e : (sh.flipShape rev).Arc // (sh.flipShape rev).dst e = v}) =>
        (cA.symm e.1).val) _)

/-- Reversing a subset of arcs preserves total boundary bit width at every position. -/
lemma flip_nBits_eq {sh : FGShape} (S : CanonSlots sh) (rev : sh.Arc → Prop)
    [DecidablePred rev] (w : sh.Pos) :
    (S.flip rev).nBits w = S.nBits w := by
  have ho : (S.flip rev).outTotal w =
      ((List.finRange (S.outDeg w)).filterMap fun i =>
        if rev (S.outSlots w i).1 then none else some (sh.b (S.outSlots w i).1)).sum +
      ((List.finRange (S.inDeg w)).filterMap fun i =>
        if rev (S.inSlots w i).1 then some (sh.b (S.inSlots w i).1) else none).sum := by
    change ∑ j : Fin (flipOutList S rev w).length, sh.b ((flipOutList S rev w)[j.val]'j.isLt).1 = _
    rw [Fin.sum_univ_def, list_finRange_map_getElem (flipOutList S rev w)
      (fun (e : {e : (sh.flipShape rev).Arc // (sh.flipShape rev).src e = w}) => sh.b e.1)]
    dsimp only [flipOutList]
    rw [List.map_append, List.sum_append,
      list_map_filterMap_dite_neg (fun i => rev (S.outSlots w i).1) _
        (fun (e : {e : (sh.flipShape rev).Arc // (sh.flipShape rev).src e = w}) => sh.b e.1),
      list_map_filterMap_dite_pos (fun i => rev (S.inSlots w i).1) _
        (fun (e : {e : (sh.flipShape rev).Arc // (sh.flipShape rev).src e = w}) => sh.b e.1)]
    rfl
  have hi : (S.flip rev).inTotal w =
      ((List.finRange (S.inDeg w)).filterMap fun i =>
        if rev (S.inSlots w i).1 then none else some (sh.b (S.inSlots w i).1)).sum +
      ((List.finRange (S.outDeg w)).filterMap fun i =>
        if rev (S.outSlots w i).1 then some (sh.b (S.outSlots w i).1) else none).sum := by
    change ∑ j : Fin (flipInList S rev w).length, sh.b ((flipInList S rev w)[j.val]'j.isLt).1 = _
    rw [Fin.sum_univ_def, list_finRange_map_getElem (flipInList S rev w)
      (fun (e : {e : (sh.flipShape rev).Arc // (sh.flipShape rev).dst e = w}) => sh.b e.1)]
    dsimp only [flipInList]
    rw [List.map_append, List.sum_append,
      list_map_filterMap_dite_neg (fun i => rev (S.inSlots w i).1) _
        (fun (e : {e : (sh.flipShape rev).Arc // (sh.flipShape rev).dst e = w}) => sh.b e.1),
      list_map_filterMap_dite_pos (fun i => rev (S.outSlots w i).1) _
        (fun (e : {e : (sh.flipShape rev).Arc // (sh.flipShape rev).dst e = w}) => sh.b e.1)]
    rfl
  have hpo := list_sum_filterMap_partition (fun i : Fin (S.outDeg w) => rev (S.outSlots w i).1)
    (fun i => sh.b (S.outSlots w i).1) (List.finRange (S.outDeg w))
  have hpi := list_sum_filterMap_partition (fun i : Fin (S.inDeg w) => rev (S.inSlots w i).1)
    (fun i => sh.b (S.inSlots w i).1) (List.finRange (S.inDeg w))
  change (S.flip rev).outTotal w + (S.flip rev).inTotal w = S.outTotal w + S.inTotal w
  have hso : S.outTotal w = ((List.finRange (S.outDeg w)).map fun i => sh.b (S.outSlots w i).1).sum
    := Fin.sum_univ_def _
  have hsi : S.inTotal w = ((List.finRange (S.inDeg w)).map fun i => sh.b (S.inSlots w i).1).sum
    := Fin.sum_univ_def _
  omega

/-- Helper expressing `flipTgtOut` in terms of an arbitrary arc. -/
noncomputable def flipArcOut {sh : FGShape} (S : CanonSlots sh) (rev : sh.Arc → Prop)
    [DecidablePred rev] (e : sh.Arc) : ℕ :=
  let sh' := sh.flipShape rev
  let S' := S.flip rev
  if rev e then
    S'.inOff (sh'.dst e) ((S'.inSlots (sh'.dst e)).symm ⟨e, rfl⟩)
  else
    S'.outOff (sh'.src e) ((S'.outSlots (sh'.src e)).symm ⟨e, rfl⟩)

/-- Helper expressing `flipTgtIn` in terms of an arbitrary arc. -/
noncomputable def flipArcIn {sh : FGShape} (S : CanonSlots sh) (rev : sh.Arc → Prop)
    [DecidablePred rev] (e : sh.Arc) : ℕ :=
  let sh' := sh.flipShape rev
  let S' := S.flip rev
  if rev e then
    S'.outOff (sh'.src e) ((S'.outSlots (sh'.src e)).symm ⟨e, rfl⟩)
  else
    S'.inOff (sh'.dst e) ((S'.inSlots (sh'.dst e)).symm ⟨e, rfl⟩)

/-- Target outgoing-endpoint offset of old arc `cA e` in `S.flip rev`. -/
noncomputable def flipTgtOut {sh : FGShape} (S : CanonSlots sh) (rev : sh.Arc → Prop)
    [DecidablePred rev] {numA : ℕ} (cA : Fin numA ≃ sh.Arc) (e : Fin numA) : ℕ :=
  flipArcOut S rev (cA e)

/-- Target incoming-endpoint offset of old arc `cA e` in `S.flip rev`. -/
noncomputable def flipTgtIn {sh : FGShape} (S : CanonSlots sh) (rev : sh.Arc → Prop)
    [DecidablePred rev] {numA : ℕ} (cA : Fin numA ≃ sh.Arc) (e : Fin numA) : ℕ :=
  flipArcIn S rev (cA e)

section FlipStepFacts

variable {sh : FGShape} (S : CanonSlots sh) (rev : sh.Arc → Prop) [DecidablePred rev]
  (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib [])

lemma flatStep_flip_pi (w : sh.Pos) : (sh.flipLocal rev).π w = w := rfl

lemma flatStep_flip_children (w : sh.Pos) :
    (flatStep_flip S rev lib libEq hLibOK).children w = [⟨w, rfl⟩] := rfl

lemma flatStep_flip_tau (w : sh.Pos) :
    (flatStep_flip S rev lib libEq hLibOK).τ w = 0 := rfl

lemma flatStep_flip_pK (w : sh.Pos) :
    ((flatStep_flip S rev lib libEq hLibOK).pK w).numHid = 0 ∧
      ((flatStep_flip S rev lib libEq hLibOK).pK w).ops = [] := ⟨rfl, rfl⟩

/-- `hCp` identity of `hRunUnitArcStepAndExec` for `flatStep_flip`. -/
lemma flatStep_flip_hCp {numA : ℕ} (cA : Fin numA ≃ sh.Arc) (tgtOut tgtIn : Fin numA → ℕ)
    (htOut : ∀ e, tgtOut e = flipTgtOut S rev cA e)
    (htIn : ∀ e, tgtIn e = flipTgtIn S rev cA e)
    (w : sh.Pos) (i0 : Fin ((flatStep_flip S rev lib libEq hLibOK).children w).length) :
    (flatStep_flip S rev lib libEq hLibOK).copies w i0 =
      ((List.finRange (S.outDeg w)).map fun i =>
        (S.outOff w i, tgtOut (cA.symm (S.outSlots w i).1), sh.b (S.outSlots w i).1)) ++
      ((List.finRange (S.inDeg w)).map fun i =>
        (S.inOff w i, tgtIn (cA.symm (S.inSlots w i).1), sh.b (S.inSlots w i).1)) := by
  let S' := S.flip rev
  refine congrArg₂ List.append (List.map_congr_left fun i _ => ?_)
    (List.map_congr_left fun i _ => ?_)
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only
    rw [htOut, flipTgtOut, congrArg (flipArcOut S rev) (cA.apply_symm_apply _)]
    dsimp only [flipArcOut]
    by_cases h : rev (S.outSlots w i).1
    · rw [dif_pos h, if_pos h]
      exact canonSlots_inOff_eq_of_slot S'
        (congrArg Subtype.val ((S'.inSlots w).apply_symm_apply _))
    · rw [dif_neg h, if_neg h]
      exact canonSlots_outOff_eq_of_slot S'
        (congrArg Subtype.val ((S'.outSlots w).apply_symm_apply _))
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only
    rw [htIn, flipTgtIn, congrArg (flipArcIn S rev) (cA.apply_symm_apply _)]
    dsimp only [flipArcIn]
    by_cases h : rev (S.inSlots w i).1
    · rw [dif_pos h, if_pos h]
      exact canonSlots_outOff_eq_of_slot S'
        (congrArg Subtype.val ((S'.outSlots w).apply_symm_apply _))
    · rw [dif_neg h, if_neg h]
      exact canonSlots_inOff_eq_of_slot S'
        (congrArg Subtype.val ((S'.inSlots w).apply_symm_apply _))

end FlipStepFacts

/-! #### §4B.3c.3: `flatStep_padZero` obligations for `hBuildPadZero` / `hRunUnitArcStepAndExec` -/

/-- Arc enumeration `Fin (numA + numZ) ≃ (sh.padZeroShape Z zsrc zdst).Arc` of `hBuildPadZero`. -/
def padZeroArcEquiv {A Z : Type} {numA numZ : ℕ} (cA : Fin numA ≃ A) (cZ : Fin numZ ≃ Z) :
    Fin (numA + numZ) ≃ A ⊕ Z :=
  (finSumFinEquiv (m := numA) (n := numZ)).symm.trans (Equiv.sumCongr cA cZ)

lemma padZeroArcEquiv_symm_inl {A Z : Type} {numA numZ : ℕ} (cA : Fin numA ≃ A)
    (cZ : Fin numZ ≃ Z) (e : A) :
    ((padZeroArcEquiv cA cZ).symm (.inl e)).val = (cA.symm e).val := by
  simp [padZeroArcEquiv, finSumFinEquiv]

lemma padZeroArcEquiv_symm_inr {A Z : Type} {numA numZ : ℕ} (cA : Fin numA ≃ A)
    (cZ : Fin numZ ≃ Z) (z : Z) :
    ((padZeroArcEquiv cA cZ).symm (.inr z)).val = numA + (cZ.symm z).val := by
  simp [padZeroArcEquiv, finSumFinEquiv]

lemma padZeroArcEquiv_apply_lt {A Z : Type} {numA numZ : ℕ} (cA : Fin numA ≃ A)
    (cZ : Fin numZ ≃ Z) (e : Fin numA) :
    padZeroArcEquiv cA cZ ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right _ _)⟩ =
      .inl (cA e) := by
  dsimp only [padZeroArcEquiv, Equiv.trans_apply, Equiv.sumCongr_apply]
  rw [finSumFinEquiv_symm_mk, dif_pos e.isLt]
  rfl

lemma padZeroArcEquiv_apply_ge {A Z : Type} {numA numZ : ℕ} (cA : Fin numA ≃ A)
    (cZ : Fin numZ ≃ Z) (z : Fin numZ) :
    padZeroArcEquiv cA cZ ⟨numA + z.val, Nat.add_lt_add_left z.isLt numA⟩ = .inr (cZ z) := by
  dsimp only [padZeroArcEquiv, Equiv.trans_apply, Equiv.sumCongr_apply]
  rw [finSumFinEquiv_symm_mk, dif_neg (by omega)]
  simp

section PadZeroFacts

variable {sh : FGShape} (S : CanonSlots sh)
  (Z : Type) [Fintype Z] [DecidableEq Z] (zsrc zdst : Z → sh.Pos)
  (zOut : ∀ w, List {z : Z // zsrc z = w}) (zOut_nd : ∀ w, (zOut w).Nodup)
  (zOut_mem : ∀ w z, z ∈ zOut w)
  (zIn : ∀ w, List {z : Z // zdst z = w}) (zIn_nd : ∀ w, (zIn w).Nodup)
  (zIn_mem : ∀ w z, z ∈ zIn w)

lemma padZero_outDeg_eq (w : sh.Pos) :
    (S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem).outDeg w =
      S.outDeg w + (zOut w).length := rfl

lemma padZero_inDeg_eq (w : sh.Pos) :
    (S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem).inDeg w =
      S.inDeg w + (zIn w).length := rfl

lemma padZero_outSlots_lt (w : sh.Pos) (i : Fin (S.outDeg w)) :
    (S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem).outSlots w
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
      ⟨.inl (S.outSlots w i).1, (S.outSlots w i).2⟩ := by
  have hmk : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ :
      Fin (S.outDeg w + (zOut w).length)) = Fin.castAdd _ i := rfl
  unfold CanonSlots.padZero
  change ((finSumFinEquiv.symm.trans _)) (Fin.castAdd _ i) = _
  simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
    Sum.map_inl]
  rfl

lemma padZero_inSlots_lt (w : sh.Pos) (i : Fin (S.inDeg w)) :
    (S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem).inSlots w
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
      ⟨.inl (S.inSlots w i).1, (S.inSlots w i).2⟩ := by
  change ((finSumFinEquiv.symm.trans _)) (Fin.castAdd _ i) = _
  simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
    Sum.map_inl]
  rfl

lemma padZero_outSlots_ge (w : sh.Pos) (k : Fin (zOut w).length) :
    (S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem).outSlots w
        ⟨S.outDeg w + k.val, Nat.add_lt_add_left k.isLt _⟩ =
      ⟨.inr ((zOut w)[k.val]'k.isLt).1, ((zOut w)[k.val]'k.isLt).2⟩ := by
  change ((finSumFinEquiv.symm.trans _)) (Fin.natAdd _ k) = _
  simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
    Sum.map_inr]
  rfl

lemma padZero_inSlots_ge (w : sh.Pos) (k : Fin (zIn w).length) :
    (S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem).inSlots w
        ⟨S.inDeg w + k.val, Nat.add_lt_add_left k.isLt _⟩ =
      ⟨.inr ((zIn w)[k.val]'k.isLt).1, ((zIn w)[k.val]'k.isLt).2⟩ := by
  change ((finSumFinEquiv.symm.trans _)) (Fin.natAdd _ k) = _
  simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
    Sum.map_inr]
  rfl

lemma padZero_outList_eq {numA numZ : ℕ} (cA : Fin numA ≃ sh.Arc) (cZ : Fin numZ ≃ Z)
    (v : sh.Pos) :
    let S' := S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem
    let cA' : Fin (numA + numZ) ≃ (sh.padZeroShape Z zsrc zdst).Arc := padZeroArcEquiv cA cZ
    (List.finRange (S'.outDeg v)).map (fun j => (cA'.symm (S'.outSlots v j).1).val) =
      ((List.finRange (S.outDeg v)).map fun i => (cA.symm (S.outSlots v i).1).val) ++
      (zOut v).map (fun z => numA + (cZ.symm z.1).val) := by
  intro S' cA'
  apply List.ext_getElem
  · simp [S', CanonSlots.padZero]
  · intro k hk1 hk2
    simp only [List.length_map, List.length_finRange] at hk1
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    by_cases hlt : k < S.outDeg v
    · rw [List.getElem_append_left (by simp [hlt])]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      have hs := padZero_outSlots_lt S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem v
        ⟨k, hlt⟩
      change (cA'.symm (S'.outSlots v ⟨k, hk1⟩).1).val = _
      rw [congrArg Subtype.val hs]
      exact padZeroArcEquiv_symm_inl cA cZ _
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange, List.getElem_map]
      have hk' : k - S.outDeg v < (zOut v).length := by
        change k < S.outDeg v + (zOut v).length at hk1; omega
      have hidx : (⟨k, hk1⟩ : Fin (S'.outDeg v)) =
          ⟨S.outDeg v + (k - S.outDeg v), Nat.add_lt_add_left hk' _⟩ :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hlt)).symm
      rw [hidx]
      have hs := padZero_outSlots_ge S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem v
        ⟨k - S.outDeg v, hk'⟩
      change (cA'.symm (S'.outSlots v _).1).val = _
      rw [congrArg Subtype.val hs]
      exact padZeroArcEquiv_symm_inr cA cZ _

lemma padZero_inList_eq {numA numZ : ℕ} (cA : Fin numA ≃ sh.Arc) (cZ : Fin numZ ≃ Z)
    (v : sh.Pos) :
    let S' := S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem
    let cA' : Fin (numA + numZ) ≃ (sh.padZeroShape Z zsrc zdst).Arc := padZeroArcEquiv cA cZ
    (List.finRange (S'.inDeg v)).map (fun j => (cA'.symm (S'.inSlots v j).1).val) =
      ((List.finRange (S.inDeg v)).map fun i => (cA.symm (S.inSlots v i).1).val) ++
      (zIn v).map (fun z => numA + (cZ.symm z.1).val) := by
  intro S' cA'
  apply List.ext_getElem
  · simp [S', CanonSlots.padZero]
  · intro k hk1 hk2
    simp only [List.length_map, List.length_finRange] at hk1
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    by_cases hlt : k < S.inDeg v
    · rw [List.getElem_append_left (by simp [hlt])]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      have hs := padZero_inSlots_lt S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem v
        ⟨k, hlt⟩
      change (cA'.symm (S'.inSlots v ⟨k, hk1⟩).1).val = _
      rw [congrArg Subtype.val hs]
      exact padZeroArcEquiv_symm_inl cA cZ _
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange, List.getElem_map]
      have hk' : k - S.inDeg v < (zIn v).length := by
        change k < S.inDeg v + (zIn v).length at hk1; omega
      have hidx : (⟨k, hk1⟩ : Fin (S'.inDeg v)) =
          ⟨S.inDeg v + (k - S.inDeg v), Nat.add_lt_add_left hk' _⟩ :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hlt)).symm
      rw [hidx]
      have hs := padZero_inSlots_ge S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem v
        ⟨k - S.inDeg v, hk'⟩
      change (cA'.symm (S'.inSlots v _).1).val = _
      rw [congrArg Subtype.val hs]
      exact padZeroArcEquiv_symm_inr cA cZ _

lemma padZero_outTotal_eq (w : sh.Pos) :
    (S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem).outTotal w =
      S.outTotal w := by
  let S' := S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem
  change ∑ j : Fin (S.outDeg w + (zOut w).length),
    (sh.padZeroShape Z zsrc zdst).b (S'.outSlots w j).1 = _
  rw [Fin.sum_univ_add]
  have hL : ∑ i : Fin (S.outDeg w),
      (sh.padZeroShape Z zsrc zdst).b (S'.outSlots w (Fin.castAdd _ i)).1 = S.outTotal w := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (sh.padZeroShape Z zsrc zdst).b (congrArg Subtype.val
      (padZero_outSlots_lt S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem w i))
  have hR : ∑ k : Fin (zOut w).length,
      (sh.padZeroShape Z zsrc zdst).b (S'.outSlots w (Fin.natAdd _ k)).1 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    exact congrArg (sh.padZeroShape Z zsrc zdst).b (congrArg Subtype.val
      (padZero_outSlots_ge S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem w k))
  rw [hL, hR, Nat.add_zero]

lemma padZero_inTotal_eq (w : sh.Pos) :
    (S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem).inTotal w =
      S.inTotal w := by
  let S' := S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem
  change ∑ j : Fin (S.inDeg w + (zIn w).length),
    (sh.padZeroShape Z zsrc zdst).b (S'.inSlots w j).1 = _
  rw [Fin.sum_univ_add]
  have hL : ∑ i : Fin (S.inDeg w),
      (sh.padZeroShape Z zsrc zdst).b (S'.inSlots w (Fin.castAdd _ i)).1 = S.inTotal w := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (sh.padZeroShape Z zsrc zdst).b (congrArg Subtype.val
      (padZero_inSlots_lt S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem w i))
  have hR : ∑ k : Fin (zIn w).length,
      (sh.padZeroShape Z zsrc zdst).b (S'.inSlots w (Fin.natAdd _ k)).1 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    exact congrArg (sh.padZeroShape Z zsrc zdst).b (congrArg Subtype.val
      (padZero_inSlots_ge S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem w k))
  rw [hL, hR, Nat.add_zero]

/-- Padding with zero-width arcs preserves `nBits` at every position. -/
lemma padZero_nBits_eq (w : sh.Pos) :
    (S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem).nBits w = S.nBits w :=
  congrArg₂ HAdd.hAdd
    (padZero_outTotal_eq S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem w)
    (padZero_inTotal_eq S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem w)

lemma padZero_outOff_lt (w : sh.Pos) (i : Fin (S.outDeg w)) :
    (S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem).outOff w
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ = S.outOff w i := by
  let S' := S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem
  rw [CanonSlots.outOff, CanonSlots.outOff, finPrefixOff_eq_finPrefixTake,
    finPrefixOff_eq_finPrefixTake]
  change ∑ j : Fin (S.outDeg w + (zOut w).length),
      (if j.val < i.val then (sh.padZeroShape Z zsrc zdst).b (S'.outSlots w j).1 else 0) =
    ∑ j : Fin (S.outDeg w), if j.val < i.val then sh.b (S.outSlots w j).1 else 0
  rw [Fin.sum_univ_add]
  have hL : ∑ j : Fin (S.outDeg w),
      (if (Fin.castAdd (zOut w).length j).val < i.val then (sh.padZeroShape Z zsrc zdst).b
        (S'.outSlots w (Fin.castAdd _ j)).1 else 0) =
      ∑ j : Fin (S.outDeg w), if j.val < i.val then sh.b (S.outSlots w j).1 else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact if_congr Iff.rfl (congrArg (sh.padZeroShape Z zsrc zdst).b (congrArg Subtype.val
      (padZero_outSlots_lt S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem w j))) rfl
  have hR : ∑ k : Fin (zOut w).length,
      (if (Fin.natAdd (S.outDeg w) k).val < i.val then
        (sh.padZeroShape Z zsrc zdst).b (S'.outSlots w (Fin.natAdd _ k)).1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => if_neg (by simp; omega)
  exact (congrArg₂ HAdd.hAdd hL hR).trans (Nat.add_zero _)

lemma padZero_inOff_lt (w : sh.Pos) (i : Fin (S.inDeg w)) :
    (S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem).inOff w
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ = S.inOff w i := by
  let S' := S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem
  rw [CanonSlots.inOff, CanonSlots.inOff,
    padZero_outTotal_eq S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem w,
    finPrefixOff_eq_finPrefixTake, finPrefixOff_eq_finPrefixTake]
  congr 1
  change ∑ j : Fin (S.inDeg w + (zIn w).length),
      (if j.val < i.val then (sh.padZeroShape Z zsrc zdst).b (S'.inSlots w j).1 else 0) =
    ∑ j : Fin (S.inDeg w), if j.val < i.val then sh.b (S.inSlots w j).1 else 0
  rw [Fin.sum_univ_add]
  have hL : ∑ j : Fin (S.inDeg w),
      (if (Fin.castAdd (zIn w).length j).val < i.val then (sh.padZeroShape Z zsrc zdst).b
        (S'.inSlots w (Fin.castAdd _ j)).1 else 0) =
      ∑ j : Fin (S.inDeg w), if j.val < i.val then sh.b (S.inSlots w j).1 else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact if_congr Iff.rfl (congrArg (sh.padZeroShape Z zsrc zdst).b (congrArg Subtype.val
      (padZero_inSlots_lt S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem w j))) rfl
  have hR : ∑ k : Fin (zIn w).length,
      (if (Fin.natAdd (S.inDeg w) k).val < i.val then
        (sh.padZeroShape Z zsrc zdst).b (S'.inSlots w (Fin.natAdd _ k)).1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => if_neg (by simp; omega)
  exact (congrArg₂ HAdd.hAdd hL hR).trans (Nat.add_zero _)

variable (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib [])

lemma flatStep_padZero_pi (w : sh.Pos) : (sh.padZeroLocal Z zsrc zdst).π w = w := rfl

lemma flatStep_padZero_children (w : sh.Pos) :
    (flatStep_padZero S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem
      lib libEq hLibOK).children w = [⟨w, rfl⟩] := rfl

lemma flatStep_padZero_tau (w : sh.Pos) :
    (flatStep_padZero S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem
      lib libEq hLibOK).τ w = 0 := rfl

lemma flatStep_padZero_pK (w : sh.Pos) :
    ((flatStep_padZero S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem
        lib libEq hLibOK).pK w).numHid = 0 ∧
      ((flatStep_padZero S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem
        lib libEq hLibOK).pK w).ops = [] := ⟨rfl, rfl⟩

/-- `hCp` identity of `hRunUnitArcStepAndExec` for `flatStep_padZero`. -/
lemma flatStep_padZero_hCp {numA : ℕ} (cA : Fin numA ≃ sh.Arc) (tgtOut tgtIn : Fin numA → ℕ)
    (htOut : ∀ e : Fin numA, tgtOut e =
      (S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem).outOff (sh.src (cA e))
        (((S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem).outSlots
          (sh.src (cA e))).symm ⟨.inl (cA e), rfl⟩))
    (htIn : ∀ e : Fin numA, tgtIn e =
      (S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem).inOff (sh.dst (cA e))
        (((S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem).inSlots
          (sh.dst (cA e))).symm ⟨.inl (cA e), rfl⟩))
    (w : sh.Pos) (i0 : Fin ((flatStep_padZero S Z zsrc zdst zOut zOut_nd zOut_mem
      zIn zIn_nd zIn_mem lib libEq hLibOK).children w).length) :
    (flatStep_padZero S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem
        lib libEq hLibOK).copies w i0 =
      ((List.finRange (S.outDeg w)).map fun i =>
        (S.outOff w i, tgtOut (cA.symm (S.outSlots w i).1), sh.b (S.outSlots w i).1)) ++
      ((List.finRange (S.inDeg w)).map fun i =>
        (S.inOff w i, tgtIn (cA.symm (S.inSlots w i).1), sh.b (S.inSlots w i).1)) := by
  let S' := S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem
  refine congrArg₂ List.append (List.map_congr_left fun i _ => ?_)
    (List.map_congr_left fun i _ => ?_)
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    rw [htOut, cA.apply_symm_apply]
    exact canonSlots_outOff_eq_of_slot S' (congrArg Subtype.val
      (padZero_outSlots_lt S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem w i))
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    rw [htIn, cA.apply_symm_apply]
    exact canonSlots_inOff_eq_of_slot S' (congrArg Subtype.val
      (padZero_inSlots_lt S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem w i))

end PadZeroFacts

/-! #### §4B.3c.4: `flatStep_toLane` obligations for `hBuildToLane` / `hRunUnitArcStepAndExec` -/

section ToLaneFacts

variable {sh : FGShape} (S : CanonSlots sh) (G : LaneBaseGraph)
  (ePos : sh.Pos ≃ G.Pos) (eArc : sh.Arc ≃ G.Arc)
  (hsrc : ∀ e, G.arcSrc (eArc e) = ePos (sh.src e))
  (hdst : ∀ e, G.arcDst (eArc e) = ePos (sh.dst e))

/-- Outgoing slot bijection between `S` at `ePos.symm w` and `laneCanonSlots G b'` at `w`. -/
noncomputable def toLaneOutSlotEquiv (w : G.Pos) :
    Fin (S.outDeg (ePos.symm w)) ≃ Fin G.d :=
  (S.outSlots (ePos.symm w)).trans
    (({ toFun := fun e => ⟨eArc e.1, (hsrc e.1).trans (by rw [e.2, ePos.apply_symm_apply])⟩
        invFun := fun f => ⟨eArc.symm f.1, ePos.injective ((hsrc (eArc.symm f.1)).symm.trans
          (by rw [eArc.apply_symm_apply, f.2, ePos.apply_symm_apply]))⟩
        left_inv := fun e => Subtype.ext (eArc.symm_apply_apply e.1)
        right_inv := fun f => Subtype.ext (eArc.apply_symm_apply f.1) } :
        {e : sh.Arc // sh.src e = ePos.symm w} ≃ {f : G.Arc // G.arcSrc f = w}).trans
      (G.outSlotEquiv w).symm)

/-- Incoming slot bijection between `S` at `ePos.symm w` and `laneCanonSlots G b'` at `w`. -/
noncomputable def toLaneInSlotEquiv (w : G.Pos) :
    Fin (S.inDeg (ePos.symm w)) ≃ Fin G.d :=
  (S.inSlots (ePos.symm w)).trans
    (({ toFun := fun e => ⟨eArc e.1, (hdst e.1).trans (by rw [e.2, ePos.apply_symm_apply])⟩
        invFun := fun f => ⟨eArc.symm f.1, ePos.injective ((hdst (eArc.symm f.1)).symm.trans
          (by rw [eArc.apply_symm_apply, f.2, ePos.apply_symm_apply]))⟩
        left_inv := fun e => Subtype.ext (eArc.symm_apply_apply e.1)
        right_inv := fun f => Subtype.ext (eArc.apply_symm_apply f.1) } :
        {e : sh.Arc // sh.dst e = ePos.symm w} ≃ {f : G.Arc // G.arcDst f = w}).trans
      (G.inSlotEquiv w).symm)

end ToLaneFacts

lemma toLane_outDeg_eq_old {sh : FGShape} (S : CanonSlots sh) (G : LaneBaseGraph)
    (ePos : sh.Pos ≃ G.Pos) (eArc : sh.Arc ≃ G.Arc)
    (hsrc : ∀ e, G.arcSrc (eArc e) = ePos (sh.src e)) (w : G.Pos) :
    S.outDeg (ePos.symm w) = G.d := by
  simpa using Fintype.card_congr (toLaneOutSlotEquiv S G ePos eArc hsrc w)

lemma toLane_inDeg_eq_old {sh : FGShape} (S : CanonSlots sh) (G : LaneBaseGraph)
    (ePos : sh.Pos ≃ G.Pos) (eArc : sh.Arc ≃ G.Arc)
    (hdst : ∀ e, G.arcDst (eArc e) = ePos (sh.dst e)) (w : G.Pos) :
    S.inDeg (ePos.symm w) = G.d := by
  simpa using Fintype.card_congr (toLaneInSlotEquiv S G ePos eArc hdst w)

lemma toLane_outTotal_eq {sh : FGShape} (S : CanonSlots sh) (G : LaneBaseGraph)
    (ePos : sh.Pos ≃ G.Pos) (eArc : sh.Arc ≃ G.Arc)
    (hsrc : ∀ e, G.arcSrc (eArc e) = ePos (sh.src e)) (w : G.Pos) :
    (laneCanonSlots G (fun f => sh.b (eArc.symm f))).outTotal w = S.outTotal (ePos.symm w) := by
  refine (Fintype.sum_equiv (toLaneOutSlotEquiv S G ePos eArc hsrc w) _ _ fun i => ?_).symm
  have hap : (G.outSlotEquiv w (toLaneOutSlotEquiv S G ePos eArc hsrc w i)).1 =
      eArc (S.outSlots (ePos.symm w) i).1 :=
    congrArg Subtype.val ((G.outSlotEquiv w).apply_symm_apply _)
  change sh.b (S.outSlots (ePos.symm w) i).1 =
    sh.b (eArc.symm (G.outSlotEquiv w (toLaneOutSlotEquiv S G ePos eArc hsrc w i)).1)
  rw [hap, eArc.symm_apply_apply]

lemma toLane_inTotal_eq {sh : FGShape} (S : CanonSlots sh) (G : LaneBaseGraph)
    (ePos : sh.Pos ≃ G.Pos) (eArc : sh.Arc ≃ G.Arc)
    (hdst : ∀ e, G.arcDst (eArc e) = ePos (sh.dst e)) (w : G.Pos) :
    (laneCanonSlots G (fun f => sh.b (eArc.symm f))).inTotal w = S.inTotal (ePos.symm w) := by
  refine (Fintype.sum_equiv (toLaneInSlotEquiv S G ePos eArc hdst w) _ _ fun i => ?_).symm
  have hap : (G.inSlotEquiv w (toLaneInSlotEquiv S G ePos eArc hdst w i)).1 =
      eArc (S.inSlots (ePos.symm w) i).1 :=
    congrArg Subtype.val ((G.inSlotEquiv w).apply_symm_apply _)
  change sh.b (S.inSlots (ePos.symm w) i).1 =
    sh.b (eArc.symm (G.inSlotEquiv w (toLaneInSlotEquiv S G ePos eArc hdst w i)).1)
  rw [hap, eArc.symm_apply_apply]

/-- Relabeling into a `LaneBaseGraph` preserves `nBits` at every position. -/
lemma toLane_nBits_eq {sh : FGShape} (S : CanonSlots sh) (G : LaneBaseGraph)
    (ePos : sh.Pos ≃ G.Pos) (eArc : sh.Arc ≃ G.Arc)
    (hsrc : ∀ e, G.arcSrc (eArc e) = ePos (sh.src e))
    (hdst : ∀ e, G.arcDst (eArc e) = ePos (sh.dst e)) (w : G.Pos) :
    (laneCanonSlots G (fun f => sh.b (eArc.symm f))).nBits w = S.nBits (ePos.symm w) :=
  congrArg₂ HAdd.hAdd
    (toLane_outTotal_eq S G ePos eArc hsrc w)
    (toLane_inTotal_eq S G ePos eArc hdst w)

section ToLaneFacts

variable {sh : FGShape} (S : CanonSlots sh) (G : LaneBaseGraph)
  (ePos : sh.Pos ≃ G.Pos) (eArc : sh.Arc ≃ G.Arc)
  (hsrc : ∀ e, G.arcSrc (eArc e) = ePos (sh.src e))
  (hdst : ∀ e, G.arcDst (eArc e) = ePos (sh.dst e))

/-- Target outgoing-endpoint offset of old arc `cA e` in `laneCanonSlots G b'`. -/
noncomputable def toLaneTgtOut {numA : ℕ} (cA : Fin numA ≃ sh.Arc) (e : Fin numA) : ℕ :=
  (laneCanonSlots G (fun f => sh.b (eArc.symm f))).outOff (G.arcSrc (eArc (cA e)))
    (eArc (cA e)).1.2

/-- Target incoming-endpoint offset of old arc `cA e` in `laneCanonSlots G b'`. -/
noncomputable def toLaneTgtIn {numA : ℕ} (cA : Fin numA ≃ sh.Arc) (e : Fin numA) : ℕ :=
  (laneCanonSlots G (fun f => sh.b (eArc.symm f))).inOff (G.arcDst (eArc (cA e)))
    (G.inSlot (eArc (cA e)).1)

variable (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib [])

lemma flatStep_toLane_pi (w : G.Pos) :
    (sh.toLaneLocal G ePos eArc hsrc hdst).π (ePos.symm w) = w :=
  ePos.apply_symm_apply w

lemma flatStep_toLane_children (w : G.Pos) :
    (flatStep_toLane S G ePos eArc hsrc hdst lib libEq hLibOK).children w =
      [⟨ePos.symm w, ePos.apply_symm_apply w⟩] := rfl

lemma flatStep_toLane_tau (w : G.Pos) :
    (flatStep_toLane S G ePos eArc hsrc hdst lib libEq hLibOK).τ w = 0 := rfl

lemma flatStep_toLane_pK (w : G.Pos) :
    ((flatStep_toLane S G ePos eArc hsrc hdst lib libEq hLibOK).pK w).numHid = 0 ∧
      ((flatStep_toLane S G ePos eArc hsrc hdst lib libEq hLibOK).pK w).ops = [] := ⟨rfl, rfl⟩

/-- `hCp` identity of `hRunUnitArcStepAndExec` for `flatStep_toLane`. -/
lemma flatStep_toLane_hCp {numA : ℕ} (cA : Fin numA ≃ sh.Arc) (tgtOut tgtIn : Fin numA → ℕ)
    (htOut : ∀ e, tgtOut e = toLaneTgtOut (sh := sh) G eArc cA e)
    (htIn : ∀ e, tgtIn e = toLaneTgtIn (sh := sh) G eArc cA e)
    (w : G.Pos)
    (i0 : Fin ((flatStep_toLane S G ePos eArc hsrc hdst lib libEq hLibOK).children w).length) :
    (flatStep_toLane S G ePos eArc hsrc hdst lib libEq hLibOK).copies w i0 =
      ((List.finRange (S.outDeg (ePos.symm w))).map fun i =>
        (S.outOff (ePos.symm w) i, tgtOut (cA.symm (S.outSlots (ePos.symm w) i).1),
          sh.b (S.outSlots (ePos.symm w) i).1)) ++
      ((List.finRange (S.inDeg (ePos.symm w))).map fun i =>
        (S.inOff (ePos.symm w) i, tgtIn (cA.symm (S.inSlots (ePos.symm w) i).1),
          sh.b (S.inSlots (ePos.symm w) i).1)) := by
  let S' := laneCanonSlots G (fun f => sh.b (eArc.symm f))
  refine congrArg₂ List.append (List.map_congr_left fun i _ => ?_)
    (List.map_congr_left fun i _ => ?_)
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    rw [htOut]
    dsimp only [toLaneTgtOut]
    rw [cA.apply_symm_apply]
    have hs : G.arcSrc (eArc (S.outSlots (ePos.symm w) i).1) = w :=
      (hsrc _).trans (by rw [(S.outSlots (ePos.symm w) i).2, ePos.apply_symm_apply])
    exact congrArg (fun p => S'.outOff p (eArc (S.outSlots (ePos.symm w) i).1).1.2) hs.symm
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    rw [htIn]
    dsimp only [toLaneTgtIn]
    rw [cA.apply_symm_apply]
    have hd : G.arcDst (eArc (S.inSlots (ePos.symm w) i).1) = w :=
      (hdst _).trans (by rw [(S.inSlots (ePos.symm w) i).2, ePos.apply_symm_apply])
    exact congrArg (fun p => S'.inOff p (G.inSlot (eArc (S.inSlots (ePos.symm w) i).1).1)) hd.symm

end ToLaneFacts

/-! #### §4B.3c.5: Generic `refine` width preservation and `Fin` / lane enumerations -/

/-- Sum of widths is preserved under `CanonSlots.refine` (outgoing side). -/
lemma refine_outTotal_eq {sh : FGShape} (S : CanonSlots sh) {A : Type} [Fintype A]
    [DecidableEq A] (g : A → sh.Arc) (bA : A → ℕ)
    (fine : ∀ c : sh.Arc, List {e : A // g e = c})
    (fine_nd : ∀ c, (fine c).Nodup) (fine_mem : ∀ c e, e ∈ fine c)
    (hsum : ∀ c, sh.b c = ∑ k : Fin (fine c).length, bA ((fine c)[k.val]'k.isLt).1)
    (w : sh.Pos) :
    (S.refine g bA fine fine_nd fine_mem).outTotal w = S.outTotal w := by
  change ∑ j : Fin (refineOutList S g fine w).length,
    bA ((refineOutList S g fine w)[j.val]'j.isLt).1 = _
  rw [Fin.sum_univ_def, list_finRange_map_getElem (refineOutList S g fine w)
    (fun (e : {e : (sh.refineShape g bA).Arc // (sh.refineShape g bA).src e = w}) => bA e.1)]
  dsimp only [refineOutList]
  rw [list_flatMap_eq_flatten_map, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  change ((List.finRange (S.outDeg w)).map fun i =>
    ((List.map _ (fine (S.outSlots w i).1)).map
      (fun (e : {e : (sh.refineShape g bA).Arc // (sh.refineShape g bA).src e = w}) =>
        bA e.1)).sum).sum = _
  rw [CanonSlots.outTotal, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [List.map_map]
  change ((fine (S.outSlots w i).1).map fun e => bA e.1).sum = sh.b (S.outSlots w i).1
  rw [← list_finRange_map_getElem (fine (S.outSlots w i).1) (fun e => bA e.1),
    ← Fin.sum_univ_def, ← hsum (S.outSlots w i).1]

/-- Sum of widths is preserved under `CanonSlots.refine` (incoming side). -/
lemma refine_inTotal_eq {sh : FGShape} (S : CanonSlots sh) {A : Type} [Fintype A]
    [DecidableEq A] (g : A → sh.Arc) (bA : A → ℕ)
    (fine : ∀ c : sh.Arc, List {e : A // g e = c})
    (fine_nd : ∀ c, (fine c).Nodup) (fine_mem : ∀ c e, e ∈ fine c)
    (hsum : ∀ c, sh.b c = ∑ k : Fin (fine c).length, bA ((fine c)[k.val]'k.isLt).1)
    (w : sh.Pos) :
    (S.refine g bA fine fine_nd fine_mem).inTotal w = S.inTotal w := by
  change ∑ j : Fin (refineInList S g fine w).length,
    bA ((refineInList S g fine w)[j.val]'j.isLt).1 = _
  rw [Fin.sum_univ_def, list_finRange_map_getElem (refineInList S g fine w)
    (fun (e : {e : (sh.refineShape g bA).Arc // (sh.refineShape g bA).dst e = w}) => bA e.1)]
  dsimp only [refineInList]
  rw [list_flatMap_eq_flatten_map, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  change ((List.finRange (S.inDeg w)).map fun i =>
    ((List.map _ (fine (S.inSlots w i).1)).map
      (fun (e : {e : (sh.refineShape g bA).Arc // (sh.refineShape g bA).dst e = w}) =>
        bA e.1)).sum).sum = _
  rw [CanonSlots.inTotal, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [List.map_map]
  change ((fine (S.inSlots w i).1).map fun e => bA e.1).sum = sh.b (S.inSlots w i).1
  rw [← list_finRange_map_getElem (fine (S.inSlots w i).1) (fun e => bA e.1),
    ← Fin.sum_univ_def, ← hsum (S.inSlots w i).1]

/-- Total boundary width `nBits` is preserved under `CanonSlots.refine`. -/
lemma refine_nBits_eq {sh : FGShape} (S : CanonSlots sh) {A : Type} [Fintype A]
    [DecidableEq A] (g : A → sh.Arc) (bA : A → ℕ)
    (fine : ∀ c : sh.Arc, List {e : A // g e = c})
    (fine_nd : ∀ c, (fine c).Nodup) (fine_mem : ∀ c e, e ∈ fine c)
    (hsum : ∀ c, sh.b c = ∑ k : Fin (fine c).length, bA ((fine c)[k.val]'k.isLt).1)
    (w : sh.Pos) :
    (S.refine g bA fine fine_nd fine_mem).nBits w = S.nBits w :=
  congrArg₂ HAdd.hAdd
    (refine_outTotal_eq S g bA fine fine_nd fine_mem hsum w)
    (refine_inTotal_eq S g bA fine fine_nd fine_mem hsum w)

/-- Explicit bijection `Fin 2 ≃ Bool` (`0 ↦ false`, `1 ↦ true`). -/
def fin2BoolEquiv : Fin 2 ≃ Bool where
  toFun i := decide (i.val = 1)
  invFun b := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

/-- Explicit product enumeration `Fin (m * n) ≃ α × β` matching `canonFinMulEquiv` order. -/
def pureFinProdEquiv {α β : Type} {m n : ℕ} (hn : 0 < n) (eα : Fin m ≃ α) (eβ : Fin n ≃ β) :
    Fin (m * n) ≃ α × β :=
  (canonFinMulEquiv m n hn).trans (Equiv.prodCongr eα eβ)

lemma pureFinProdEquiv_symm_val {α β : Type} {m n : ℕ} (hn : 0 < n)
    (eα : Fin m ≃ α) (eβ : Fin n ≃ β) (a : α) (b : β) :
    ((pureFinProdEquiv hn eα eβ).symm (a, b)).val = (eα.symm a).val * n + (eβ.symm b).val :=
  rfl

lemma pureFinProdEquiv_apply_mk {α β : Type} {m n : ℕ} (hn : 0 < n)
    (eα : Fin m ≃ α) (eβ : Fin n ≃ β) (i : Fin m) (j : Fin n)
    (hij : i.val * n + j.val < m * n) :
    pureFinProdEquiv hn eα eβ ⟨i.val * n + j.val, hij⟩ = (eα i, eβ j) := by
  have h := (pureFinProdEquiv hn eα eβ).apply_symm_apply (eα i, eβ j)
  have hv : (pureFinProdEquiv hn eα eβ).symm (eα i, eβ j) = ⟨i.val * n + j.val, hij⟩ := by
    apply Fin.ext
    simp [pureFinProdEquiv_symm_val]
  rwa [hv] at h

/-- Filtered enumeration list for a decidable subtype along `e : Fin n ≃ α`. -/
def pureSubtypeList {α : Type} {n : ℕ} (e : Fin n ≃ α) (p : α → Prop) [DecidablePred p] :
    List {a : α // p a} :=
  (List.finRange n).filterMap fun i => if h : p (e i) then some ⟨e i, h⟩ else none

private lemma pureSubtypeList_nodup_aux {α : Type} {n : ℕ} (e : Fin n ≃ α) (p : α → Prop)
    [DecidablePred p] : ∀ (l : List (Fin n)), l.Nodup →
      (l.filterMap fun i =>
        if h : p (e i) then some (⟨e i, h⟩ : {a : α // p a}) else none).Nodup
  | [], _ => List.nodup_nil
  | i :: t, hnd => by
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hnd
    by_cases hp : p (e i)
    · simp only [List.filterMap_cons, dif_pos hp, List.nodup_cons, List.mem_filterMap]
      refine ⟨?_, pureSubtypeList_nodup_aux e p t ht⟩
      rintro ⟨j, hj, hje⟩
      by_cases hpj : p (e j)
      · rw [dif_pos hpj, Option.some.injEq] at hje
        exact hi (e.injective (congrArg Subtype.val hje) ▸ hj)
      · rw [dif_neg hpj] at hje; cases hje
    · simp only [List.filterMap_cons, dif_neg hp]
      exact pureSubtypeList_nodup_aux e p t ht

lemma pureSubtypeList_nodup {α : Type} {n : ℕ} (e : Fin n ≃ α) (p : α → Prop)
    [DecidablePred p] : (pureSubtypeList e p).Nodup :=
  pureSubtypeList_nodup_aux e p (List.finRange n) (List.nodup_finRange n)

lemma pureSubtypeList_mem {α : Type} {n : ℕ} (e : Fin n ≃ α) (p : α → Prop)
    [DecidablePred p] (x : {a : α // p a}) : x ∈ pureSubtypeList e p := by
  rcases x with ⟨a, ha⟩
  refine List.mem_filterMap.mpr ⟨e.symm a, List.mem_finRange _, ?_⟩
  have hap : e (e.symm a) = a := e.apply_symm_apply a
  simp only [hap, dif_pos ha]

lemma pureSubtypeList_length_le {α : Type} {n : ℕ} (e : Fin n ≃ α) (p : α → Prop)
    [DecidablePred p] : (pureSubtypeList e p).length ≤ n :=
  le_trans (List.length_filterMap_le _ _) (by simp)

/-- Canonical `Fin` enumeration of a decidable subtype induced by `e : Fin n ≃ α`. -/
def pureSubtypeEquiv {α : Type} [DecidableEq α] {n : ℕ} (e : Fin n ≃ α)
    (p : α → Prop) [DecidablePred p] : Fin (pureSubtypeList e p).length ≃ {a : α // p a} :=
  listMemEquiv (pureSubtypeList e p) (pureSubtypeList_nodup e p) (pureSubtypeList_mem e p)

lemma finVecEquiv_cast_apply {L₁ L₂ : ℕ} (h : L₁ = L₂) (g : Fin L₁ → ZMod 2) :
    (finVecEquiv L₂ (fun i => g (Fin.cast h.symm i))).val = (finVecEquiv L₁ g).val := by
  subst h; rfl

lemma finVecEquiv_symm_cast {L₁ L₂ : ℕ} (h : L₁ = L₂) (ig : Fin (2 ^ L₁)) (i : Fin L₂) :
    (finVecEquiv L₁).symm ig (Fin.cast h.symm i) =
      (finVecEquiv L₂).symm ⟨ig.val, by rw [← h]; exact ig.isLt⟩ i := by
  subst h; rfl

/-- Position enumeration of `cf : CanonCfg` (definitionally equal to `canonPosEquiv cf`). -/
def lanePosEquiv (cf : CanonCfg) : Fin (cf.nX * 2 ^ cf.G.L) ≃ cf.G.Pos :=
  (canonFinMulEquiv cf.nX (2 ^ cf.G.L) (Nat.two_pow_pos _)).trans
    (Equiv.prodCongr cf.eX (finVecEquiv cf.G.L).symm)

lemma lanePosEquiv_symm_val (cf : CanonCfg) (x : cf.G.X) (g : Fin cf.G.L → ZMod 2) :
    ((lanePosEquiv cf).symm (x, g)).val =
      (cf.eX.symm x).val * 2 ^ cf.G.L + (finVecEquiv cf.G.L g).val :=
  rfl

lemma lanePosEquiv_apply_mk (cf : CanonCfg) (ix : Fin cf.nX) (ig : Fin (2 ^ cf.G.L))
    (h : ix.val * 2 ^ cf.G.L + ig.val < cf.nX * 2 ^ cf.G.L) :
    lanePosEquiv cf ⟨ix.val * 2 ^ cf.G.L + ig.val, h⟩ =
      (cf.eX ix, (finVecEquiv cf.G.L).symm ig) :=
  pureFinProdEquiv_apply_mk (Nat.two_pow_pos _) cf.eX (finVecEquiv cf.G.L).symm ix ig h

/-- Arc enumeration of `cf : CanonCfg` (definitionally equal to `canonArcEquiv cf hd`). -/
def laneArcEquiv (cf : CanonCfg) (hd : 0 < cf.G.d) :
    Fin (cf.nX * 2 ^ cf.G.L * cf.G.d) ≃ cf.G.Arc :=
  ((canonFinMulEquiv (cf.nX * 2 ^ cf.G.L) cf.G.d hd).trans
    (Equiv.prodCongr (lanePosEquiv cf) (Equiv.refl (Fin cf.G.d)))).trans
    { toFun := fun ((x, g), h) => ((x, h), g)
      invFun := fun ((x, h), g) => ((x, g), h)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }

lemma laneArcEquiv_symm_val (cf : CanonCfg) (hd : 0 < cf.G.d) (a : cf.G.Arc) :
    ((laneArcEquiv cf hd).symm a).val =
      ((cf.eX.symm a.1.1).val * 2 ^ cf.G.L + (finVecEquiv cf.G.L a.2).val) * cf.G.d +
        a.1.2.val :=
  rfl

lemma laneArcEquiv_src_div (cf : CanonCfg) (hd : 0 < cf.G.d)
    (e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d)) :
    ((lanePosEquiv cf).symm (cf.G.arcSrc (laneArcEquiv cf hd e))).val = e.val / cf.G.d := by
  obtain ⟨ix, ig, h, rfl⟩ : ∃ (ix : Fin cf.nX) (ig : Fin (2 ^ cf.G.L)) (h : Fin cf.G.d),
      e = (laneArcEquiv cf hd).symm ((cf.eX ix, h), (finVecEquiv cf.G.L).symm ig) :=
    ⟨cf.eX.symm (laneArcEquiv cf hd e).1.1, finVecEquiv cf.G.L (laneArcEquiv cf hd e).2,
      (laneArcEquiv cf hd e).1.2, by
        apply (laneArcEquiv cf hd).injective
        simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]⟩
  rw [Equiv.apply_symm_apply]
  change ((lanePosEquiv cf).symm (cf.eX ix, (finVecEquiv cf.G.L).symm ig)).val = _
  rw [lanePosEquiv_symm_val, laneArcEquiv_symm_val]
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rw [Nat.add_comm, Nat.mul_comm _ cf.G.d, Nat.mul_add_div hd, Nat.div_eq_of_lt h.isLt,
    Nat.add_zero]

lemma laneArcEquiv_slot_mod (cf : CanonCfg) (hd : 0 < cf.G.d)
    (e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d)) :
    (laneArcEquiv cf hd e).1.2.val = e.val % cf.G.d :=
  rfl

lemma card_lanePos_of_cfg (cf : CanonCfg) :
    Fintype.card cf.G.Pos = cf.nX * 2 ^ cf.G.L := by
  simpa using (Fintype.card_congr (lanePosEquiv cf)).symm

lemma card_laneArc_of_cfg (cf : CanonCfg) (hd : 0 < cf.G.d) :
    Fintype.card cf.G.Arc = cf.nX * 2 ^ cf.G.L * cf.G.d := by
  simpa using (Fintype.card_congr (laneArcEquiv cf hd)).symm

/-! #### §4B.3c.6: `canonRaise` enumerations and pure builder obligations -/

/-- Output `CanonCfg` of `canonRaiseStep m n L hmn` (definitionally `.next`). -/
def canonRaiseCfg (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L) : CanonCfg :=
  ⟨canonRaiseGraph cf m n L hmn hd hL, cf.nX, cf.eX⟩

/-- Intermediate `CanonSlots` after the `refine` move of `canonRaiseCompile`. -/
noncomputable def canonRaiseRefSlots (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L) (b : cf.G.Arc → ℕ) :
    CanonSlots ((laneShape cf.G b).refineShape (canonRaiseOld cf m n L hmn hd hL)
      (canonRaiseWidth cf m n L hmn hd hL b)) :=
  (laneCanonSlots cf.G b).refine (canonRaiseOld cf m n L hmn hd hL)
    (canonRaiseWidth cf m n L hmn hd hL b) (canonRaiseFine cf m n L hmn hd hL)
    (canonRaiseFine_nodup cf m n L hmn hd hL) (canonRaiseFine_mem cf m n L hmn hd hL)

lemma canonRaiseStep_next_eq (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L) (b : cf.G.Arc → ℕ) :
    (canonRaiseStep m n L hmn).next cf ⟨hd, hL⟩ b () = canonRaiseCfg cf m n L hmn hd hL :=
  rfl

lemma canonRaiseFine_length (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L) (c : cf.G.Arc) :
    (canonRaiseFine cf m n L hmn hd hL c).length = 2 ^ (n - m) := by
  simp [canonRaiseFine]

lemma canonRaise_refSlots_deg (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L) (b : cf.G.Arc → ℕ) (w : cf.G.Pos) :
    (canonRaiseRefSlots cf m n L hmn hd hL b).outDeg w = 2 ^ n ∧
      (canonRaiseRefSlots cf m n L hmn hd hL b).inDeg w = 2 ^ n := by
  have hdr : cf.G.d * 2 ^ (n - m) = 2 ^ n := by
    rw [hd, ← pow_add, Nat.add_sub_cancel' hmn]
  refine ⟨?_, ?_⟩
  · change (refineOutList (laneCanonSlots cf.G b) (canonRaiseOld cf m n L hmn hd hL)
      (canonRaiseFine cf m n L hmn hd hL) w).length = 2 ^ n
    rw [refineOutList, List.length_flatMap, ← Fin.sum_univ_def]
    simp only [List.length_map, canonRaiseFine_length, Finset.sum_const, Finset.card_fin,
      smul_eq_mul]
    exact hdr
  · change (refineInList (laneCanonSlots cf.G b) (canonRaiseOld cf m n L hmn hd hL)
      (canonRaiseFine cf m n L hmn hd hL) w).length = 2 ^ n
    rw [refineInList, List.length_flatMap, ← Fin.sum_univ_def]
    simp only [List.length_map, canonRaiseFine_length, Finset.sum_const, Finset.card_fin,
      smul_eq_mul]
    exact hdr

lemma canonRaise_refSlots_nBits_eq (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L) (b : cf.G.Arc → ℕ) (w : cf.G.Pos) :
    (canonRaiseRefSlots cf m n L hmn hd hL b).nBits w = (laneCanonSlots cf.G b).nBits w :=
  refine_nBits_eq (laneCanonSlots cf.G b) (canonRaiseOld cf m n L hmn hd hL)
    (canonRaiseWidth cf m n L hmn hd hL b) (canonRaiseFine cf m n L hmn hd hL)
    (canonRaiseFine_nodup cf m n L hmn hd hL) (canonRaiseFine_mem cf m n L hmn hd hL)
    (canonRaise_hsum cf m n L hmn hd hL b) w

lemma canonRaise_newSlots_nBits_eq (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L) (b : cf.G.Arc → ℕ)
    (w : (canonRaiseGraph cf m n L hmn hd hL).Pos) :
    (laneCanonSlots (canonRaiseGraph cf m n L hmn hd hL)
        (canonRaiseWidth cf m n L hmn hd hL b)).nBits w =
      (laneCanonSlots cf.G b).nBits ((canonRaisePosEquiv cf m n L hmn hd hL).symm w) := by
  have h1 := toLane_nBits_eq (canonRaiseRefSlots cf m n L hmn hd hL b)
    (canonRaiseGraph cf m n L hmn hd hL) (canonRaisePosEquiv cf m n L hmn hd hL)
    (Equiv.refl _) (fun e => canonRaise_hsrc cf m n L hmn hd hL b e)
    (fun e => canonRaise_hdst cf m n L hmn hd hL b e) w
  exact h1.trans (canonRaise_refSlots_nBits_eq cf m n L hmn hd hL b _)

/-- `canonRaisePosEquiv` preserves `lanePosEquiv` index values (discharges `hOldV`). -/
lemma canonRaise_oldV_val (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L)
    (k : Fin (cf.nX * 2 ^ (canonRaiseGraph cf m n L hmn hd hL).L)) :
    let cf' := canonRaiseCfg cf m n L hmn hd hL
    ((lanePosEquiv cf).symm
      ((canonRaisePosEquiv cf m n L hmn hd hL).symm (lanePosEquiv cf' k))).val = k.val := by
  intro cf'
  let q := canonFinMulEquiv cf.nX (2 ^ L) (Nat.two_pow_pos _) k
  have hk : k = ⟨q.1.val * 2 ^ L + q.2.val, by
      have := q.1.isLt; have := q.2.isLt; change _ < cf.nX * 2 ^ L; nlinarith⟩ := by
    have hinv := (canonFinMulEquiv cf.nX (2 ^ L) (Nat.two_pow_pos _)).symm_apply_apply k
    exact (congrArg Fin.val hinv).symm |> Fin.ext
  have hap : lanePosEquiv cf' k = (cf.eX q.1, (finVecEquiv L).symm q.2) := by
    rw [hk]
    exact lanePosEquiv_apply_mk cf' q.1 q.2 _
  rw [hap]
  change ((lanePosEquiv cf).symm
    (cf.eX q.1, fun i => (finVecEquiv L).symm q.2 (Fin.cast hL i))).val = k.val
  rw [lanePosEquiv_symm_val, cf.eX.symm_apply_apply,
    finVecEquiv_cast_apply hL.symm, (finVecEquiv L).apply_symm_apply, hL]
  exact (congrArg Fin.val hk).symm

/-- `canonRaisePosEquiv` applied to `lanePosEquiv cf` has the same index in `canonRaiseCfg`. -/
lemma canonRaise_arcSrc_val (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L)
    (e : Fin (cf.nX * 2 ^ L * 2 ^ n)) :
    let cf' := canonRaiseCfg cf m n L hmn hd hL
    let cA' : Fin (cf.nX * 2 ^ L * 2 ^ n) ≃ cf'.G.Arc := laneArcEquiv cf' (two_pow_pos_nat n)
    ((lanePosEquiv cf').symm (cf'.G.arcSrc (cA' e))).val = e.val / 2 ^ n ∧
      (cA' e).1.2.val = e.val % 2 ^ n :=
  ⟨laneArcEquiv_src_div (canonRaiseCfg cf m n L hmn hd hL) (two_pow_pos_nat n) e,
    laneArcEquiv_slot_mod (canonRaiseCfg cf m n L hmn hd hL) (two_pow_pos_nat n) e⟩

/-- Width of the `k`-th fine sub-arc of `c` in `canonRaiseFine`. -/
lemma canonRaiseFine_width (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L) (b : cf.G.Arc → ℕ)
    (c : cf.G.Arc) (k : Fin (2 ^ (n - m))) :
    let hk : k.val < (canonRaiseFine cf m n L hmn hd hL c).length := by
      rw [canonRaiseFine_length]; exact k.isLt
    canonRaiseWidth cf m n L hmn hd hL b ((canonRaiseFine cf m n L hmn hd hL c)[k.val]'hk).1 =
      Compression.nearlyEqualSplit (b c) (2 ^ (n - m)) k := by
  intro hk
  simp only [canonRaiseFine, List.getElem_map, List.getElem_finRange]
  unfold canonRaiseWidth
  rw [Equiv.symm_apply_apply]
  have hc : (c.1, fun i => c.2 (Fin.cast hL.symm (Fin.cast hL i))) = c :=
    Prod.ext rfl (funext fun _ => congrArg c.2 (Fin.ext rfl))
  exact congrArg₂ (fun x y => Compression.nearlyEqualSplit (b x) (2 ^ (n - m)) y) hc rfl

/-- Exact factor equality `hF'` matching `evalMemStmt_hBuildToLane` for `canonRaiseStep`. -/
lemma canonRaise_hF' (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L) (b : cf.G.Arc → ℕ) (F : LaneFactors cf.G b) :
    let G' := canonRaiseGraph cf m n L hmn hd hL
    let old := canonRaiseOld cf m n L hmn hd hL
    let b' := canonRaiseWidth cf m n L hmn hd hL b
    let fine := canonRaiseFine cf m n L hmn hd hL
    let enc := fun c => canonBlockLabelEquiv (fine c)
      (canonRaiseFine_nodup cf m n L hmn hd hL c) (canonRaiseFine_mem cf m n L hmn hd hL c)
      (fun e => b' e.1) (canonRaise_hsum cf m n L hmn hd hL b c)
    let sh1 := (laneShape cf.G b).refineShape old b'
    let D1 := (laneShape cf.G b).refineLocal old b' enc
    let D2 := sh1.toLaneLocal G' (canonRaisePosEquiv cf m n L hmn hd hL) (Equiv.refl G'.Arc)
      (fun e => canonRaise_hsrc cf m n L hmn hd hL b e)
      (fun e => canonRaise_hdst cf m n L hmn hd hL b e)
    laneToFG (laneOfFG (((canonRaiseStep m n L hmn).loc cf ⟨hd, hL⟩ b ()).apply (laneToFG F))) =
      D2.apply (D1.apply (laneToFG F)) := by
  intro G' old b' fine enc sh1 D1 D2
  change laneToFG (laneOfFG ((D1.comp D2).apply (laneToFG F))) = _
  rw [laneToFG_laneOfFG, LocalData.apply_comp]

lemma canonRaise_refineFineList_length (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L) (b : cf.G.Arc → ℕ) {numA numA' : ℕ}
    (cA : Fin numA ≃ (laneShape cf.G b).Arc)
    (cA' : Fin numA' ≃ (canonRaiseGraph cf m n L hmn hd hL).Arc) (c : Fin numA) :
    (refineFineList (sh := laneShape cf.G b)
      (canonRaiseFine cf m n L hmn hd hL) cA cA' c).length = 2 ^ (n - m) := by
  rw [refineFineList_length, canonRaiseFine_length]

/-- `canonRaise` `refineFineList` + `hOutList`/`hInList`/`hFineSum` package for `hBuildRefine`. -/
lemma canonRaise_refine_obligations (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L) (b : cf.G.Arc → ℕ) {numV numA numA' : ℕ}
    (cV : Fin numV ≃ cf.G.Pos) (cA : Fin numA ≃ (laneShape cf.G b).Arc)
    (cA' : Fin numA' ≃ (canonRaiseGraph cf m n L hmn hd hL).Arc) :
    let S0 := laneCanonSlots cf.G b
    let S1 := canonRaiseRefSlots cf m n L hmn hd hL b
    let fineList := refineFineList (sh := laneShape cf.G b)
      (canonRaiseFine cf m n L hmn hd hL) cA cA'
    (∀ vIdx : Fin numV,
      (List.finRange (S1.outDeg (cV vIdx))).map
          (fun j => (cA'.symm (S1.outSlots (cV vIdx) j).1).val) =
      ((List.finRange (S0.outDeg (cV vIdx))).map fun i =>
        (fineList (cA.symm (S0.outSlots (cV vIdx) i).1)).map (·.val)).flatten) ∧
    (∀ vIdx : Fin numV,
      (List.finRange (S1.inDeg (cV vIdx))).map
          (fun j => (cA'.symm (S1.inSlots (cV vIdx) j).1).val) =
      ((List.finRange (S0.inDeg (cV vIdx))).map fun i =>
        (fineList (cA.symm (S0.inSlots (cV vIdx) i).1)).map (·.val)).flatten) ∧
    (∀ c : Fin numA, ∑ k : Fin (fineList c).length,
      canonRaiseWidth cf m n L hmn hd hL b (cA' ((fineList c)[k.val]'k.isLt)) = b (cA c)) :=
  ⟨fun vIdx => refine_outList_eq (laneCanonSlots cf.G b) (canonRaiseOld cf m n L hmn hd hL)
      (canonRaiseWidth cf m n L hmn hd hL b) (canonRaiseFine cf m n L hmn hd hL)
      (canonRaiseFine_nodup cf m n L hmn hd hL) (canonRaiseFine_mem cf m n L hmn hd hL)
      cA cA' (cV vIdx),
    fun vIdx => refine_inList_eq (laneCanonSlots cf.G b) (canonRaiseOld cf m n L hmn hd hL)
      (canonRaiseWidth cf m n L hmn hd hL b) (canonRaiseFine cf m n L hmn hd hL)
      (canonRaiseFine_nodup cf m n L hmn hd hL) (canonRaiseFine_mem cf m n L hmn hd hL)
      cA cA' (cV vIdx),
    fun c => refine_fineSum (canonRaise_hsum cf m n L hmn hd hL b) cA cA' c⟩

/-! #### §4B.3c.7: `canonTieSlots` and `canonTieFlatStep` pure extraction (`canonRestSt1`) -/

section CanonTieFacts

variable (R : RestorationData) (b : R.G.Arc → ℕ)

lemma canonTieSlots_outDeg_eq (p : R.NPos) :
    (canonTieSlots R b).outDeg p = 1 + 2 * R.G.d := rfl

lemma canonTieSlots_inDeg_eq (p : R.NPos) :
    (canonTieSlots R b).inDeg p = 1 + 2 * R.G.d := rfl

lemma canonTieSlots_outOff_zero (p : R.NPos) :
    (canonTieSlots R b).outOff p ⟨0, by dsimp [canonTieSlots]; omega⟩ = 0 := by
  unfold CanonSlots.outOff
  exact (finPrefixOff_eq_finPrefixTake _ _).trans (finPrefixTake_zero _)

lemma canonTieSlots_inOff_zero (p : R.NPos) :
    (canonTieSlots R b).inOff p ⟨0, by dsimp [canonTieSlots]; omega⟩ =
      (canonTieSlots R b).outTotal p := by
  unfold CanonSlots.inOff
  rw [finPrefixOff_eq_finPrefixTake, finPrefixTake_zero, Nat.add_zero]

lemma canonTieSlots_outList_eq {numA : ℕ} (cA : Fin numA ≃ (R.tieShape b).Arc) (p : R.NPos) :
    (List.finRange ((canonTieSlots R b).outDeg p)).map
        (fun j => (cA.symm ((canonTieSlots R b).outSlots p j).1).val) =
      [(cA.symm (.inl p)).val] ++
      ((List.finRange R.G.d).map fun i =>
        (cA.symm (.inr ((true, (p.1.1, p.2)), (p.1.2, i)))).val) ++
      ((List.finRange R.G.d).map fun i =>
        (cA.symm (.inr ((false, (p.1.1, p.2)), (p.1.2, i)))).val) := by
  apply List.ext_getElem
  · simp [canonTieSlots]; omega
  · intro k hk1 hk2
    simp only [List.length_map, List.length_finRange, canonTieSlots_outDeg_eq] at hk1
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    by_cases h0 : k = 0
    · subst h0
      exact congrArg (fun z => (cA.symm z.1).val) (canonTieSlots_outSlot_zero R b p)
    · by_cases h1 : k < 1 + R.G.d
      · have hL : k < ([(cA.symm (.inl p)).val] ++
            (List.finRange R.G.d).map fun i =>
              (cA.symm (.inr ((true, (p.1.1, p.2)), (p.1.2, i)))).val).length := by
          simp; omega
        rw [List.getElem_append_left hL, List.getElem_append_right (by simp; omega)]
        simp only [List.length_singleton, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        have hi : k - 1 < R.G.d := by omega
        have hidx : (⟨k, hk1⟩ : Fin ((canonTieSlots R b).outDeg p)) =
            ⟨1 + (k - 1), by dsimp [canonTieSlots]; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
        exact congrArg (fun z => (cA.symm z.1).val)
          (canonTieSlots_outSlot_true R b p ⟨k - 1, hi⟩)
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_singleton, List.length_map,
          List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        have hi : k - (1 + R.G.d) < R.G.d := by omega
        have hidx : (⟨k, hk1⟩ : Fin ((canonTieSlots R b).outDeg p)) =
            ⟨1 + R.G.d + (k - (1 + R.G.d)), by dsimp [canonTieSlots]; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
        exact congrArg (fun z => (cA.symm z.1).val)
          (canonTieSlots_outSlot_false R b p ⟨k - (1 + R.G.d), hi⟩)

lemma canonTieSlots_inList_eq {numA : ℕ} (cA : Fin numA ≃ (R.tieShape b).Arc) (p : R.NPos) :
    (List.finRange ((canonTieSlots R b).inDeg p)).map
        (fun j => (cA.symm ((canonTieSlots R b).inSlots p j).1).val) =
      [(cA.symm (.inl (R.inExt p))).val] ++
      ((List.finRange R.G.d).map fun i =>
        (cA.symm (.inr ((true, (p.1.1, p.2)), (i, p.1.2)))).val) ++
      ((List.finRange R.G.d).map fun i =>
        (cA.symm (.inr ((false, (p.1.1, p.2)), (i, p.1.2)))).val) := by
  apply List.ext_getElem
  · simp [canonTieSlots]; omega
  · intro k hk1 hk2
    simp only [List.length_map, List.length_finRange, canonTieSlots_inDeg_eq] at hk1
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    by_cases h0 : k = 0
    · subst h0
      exact congrArg (fun z => (cA.symm z.1).val) (canonTieSlots_inSlot_zero R b p)
    · by_cases h1 : k < 1 + R.G.d
      · have hL : k < ([(cA.symm (.inl (R.inExt p))).val] ++
            (List.finRange R.G.d).map fun i =>
              (cA.symm (.inr ((true, (p.1.1, p.2)), (i, p.1.2)))).val).length := by
          simp; omega
        rw [List.getElem_append_left hL, List.getElem_append_right (by simp; omega)]
        simp only [List.length_singleton, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        have hi : k - 1 < R.G.d := by omega
        have hidx : (⟨k, hk1⟩ : Fin ((canonTieSlots R b).inDeg p)) =
            ⟨1 + (k - 1), by dsimp [canonTieSlots]; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
        exact congrArg (fun z => (cA.symm z.1).val)
          (canonTieSlots_inSlot_true R b p ⟨k - 1, hi⟩)
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_singleton, List.length_map,
          List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        have hi : k - (1 + R.G.d) < R.G.d := by omega
        have hidx : (⟨k, hk1⟩ : Fin ((canonTieSlots R b).inDeg p)) =
            ⟨1 + R.G.d + (k - (1 + R.G.d)), by dsimp [canonTieSlots]; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
        exact congrArg (fun z => (cA.symm z.1).val)
          (canonTieSlots_inSlot_false R b p ⟨k - (1 + R.G.d), hi⟩)

private lemma sum_fin_one_add_two_mul (d : ℕ) (f : Fin (1 + 2 * d) → ℕ) :
    ∑ k : Fin (1 + 2 * d), f k =
      f ⟨0, by omega⟩ +
      (∑ i : Fin d, f ⟨1 + i.val, by omega⟩) +
      (∑ i : Fin d, f ⟨1 + d + i.val, by omega⟩) := by
  have heq : 1 + 2 * d = 1 + d + d := by omega
  rw [Fintype.sum_equiv (finCongr heq) f (fun k => f (Fin.cast heq.symm k)) (fun k => by simp),
    Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  rfl

lemma canonTieSlots_outTotal_eq (p : R.NPos) :
    (canonTieSlots R b).outTotal p =
      (∑ i : Fin R.G.d, R.extParts (R.zeroSt b) p.1 p.2 i) +
      (laneCanonSlots R.G b).outTotal (R.oldPosEquiv p) +
      (laneCanonSlots R.G b).inTotal (R.oldPosEquiv p) := by
  change ∑ k : Fin (1 + 2 * R.G.d), (R.tieShape b).b ((canonTieSlots R b).outSlots p k).1 = _
  rw [sum_fin_one_add_two_mul]
  refine congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd ?_ ?_) ?_
  · exact congrArg (R.tieShape b).b (congrArg Subtype.val (canonTieSlots_outSlot_zero R b p))
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (R.tieShape b).b (congrArg Subtype.val (canonTieSlots_outSlot_true R b p i))
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (R.tieShape b).b (congrArg Subtype.val (canonTieSlots_outSlot_false R b p i))

lemma canonTieSlots_inTotal_eq (p : R.NPos) :
    (canonTieSlots R b).inTotal p =
      (∑ i : Fin R.G.d, R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2 i) +
      (∑ i : Fin R.G.d, R.tieWd (R.zeroSt b) (true, (p.1.1, p.2)) i p.1.2) +
      (∑ i : Fin R.G.d, R.tieWd (R.zeroSt b) (false, (p.1.1, p.2)) i p.1.2) := by
  change ∑ k : Fin (1 + 2 * R.G.d), (R.tieShape b).b ((canonTieSlots R b).inSlots p k).1 = _
  rw [sum_fin_one_add_two_mul]
  refine congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd ?_ ?_) ?_
  · exact congrArg (R.tieShape b).b (congrArg Subtype.val (canonTieSlots_inSlot_zero R b p))
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (R.tieShape b).b (congrArg Subtype.val (canonTieSlots_inSlot_true R b p i))
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (R.tieShape b).b (congrArg Subtype.val (canonTieSlots_inSlot_false R b p i))

lemma canonTieSlots_nBits_le (p : R.NPos) :
    (canonTieSlots R b).nBits p ≤ 6 * R.G.d * maxWidth b := by
  have hsum_le : ∀ (f : Fin R.G.d → ℕ), (∀ i, f i ≤ maxWidth b) →
      ∑ i : Fin R.G.d, f i ≤ R.G.d * maxWidth b := fun f hf =>
    (Finset.sum_le_sum fun i _ => hf i).trans (by simp)
  have h1 := hsum_le (fun i => R.extParts (R.zeroSt b) p.1 p.2 i)
    fun _ => Finset.le_sup (f := b) (Finset.mem_univ _)
  have h2 := laneCanonSlots_nBits_le R.G b (R.oldPosEquiv p)
  have h3 := hsum_le (fun i => R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2 i)
    fun _ => Finset.le_sup (f := b) (Finset.mem_univ _)
  have h4 := hsum_le (fun i => R.tieWd (R.zeroSt b) (true, (p.1.1, p.2)) i p.1.2)
    fun _ => Finset.le_sup (f := b) (Finset.mem_univ _)
  have h5 := hsum_le (fun i => R.tieWd (R.zeroSt b) (false, (p.1.1, p.2)) i p.1.2)
    fun _ => Finset.le_sup (f := b) (Finset.mem_univ _)
  change (canonTieSlots R b).outTotal p + (canonTieSlots R b).inTotal p ≤ _
  rw [canonTieSlots_outTotal_eq, canonTieSlots_inTotal_eq]
  have hnb : (laneCanonSlots R.G b).outTotal (R.oldPosEquiv p) +
      (laneCanonSlots R.G b).inTotal (R.oldPosEquiv p) =
      (laneCanonSlots R.G b).nBits (R.oldPosEquiv p) := rfl
  linarith

variable (lib : List TermCircuit) (libEq libOffB : ℕ) (hLibOK : LibTrieOK lib [])
  (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
    lib[libOffB + i]? = some (compileLib basicLib)[i])

lemma canonTieFlatStep_pi (p : R.NPos) :
    (R.tieLocal b).π (R.oldPosEquiv p) = p :=
  R.oldPosEquiv.symm_apply_apply p

lemma canonTieFlatStep_children (p : R.NPos) :
    (canonTieFlatStep R b lib libEq libOffB hLibOK hLibB).children p =
      [⟨R.oldPosEquiv p, R.oldPosEquiv.symm_apply_apply p⟩] := rfl

lemma canonTieFlatStep_tau (p : R.NPos) :
    (canonTieFlatStep R b lib libEq libOffB hLibOK hLibB).τ p = 0 := rfl

lemma canonTieFlatStep_pK (p : R.NPos) :
    (canonTieFlatStep R b lib libEq libOffB hLibOK hLibB).pK p =
      (progOfFCons ((canonTieSlots R b).nBits p) 0 basicLib (canonTieCons R b p)).shiftLib
        lib [] libOffB 0 := rfl

lemma canonTieFlatStep_pK_numHid (p : R.NPos) :
    ((canonTieFlatStep R b lib libEq libOffB hLibOK hLibB).pK p).numHid = 0 := rfl

lemma canonTieFlatStep_pK_ops_length (p : R.NPos) :
    ((canonTieFlatStep R b lib libEq libOffB hLibOK hLibB).pK p).ops.length = 2 * R.G.d := by
  change (List.map _ (progOfFCons ((canonTieSlots R b).nBits p) 0 basicLib
    (canonTieCons R b p)).ops).length = _
  rw [List.length_map, progOfFCons_ops_length, canonTieCons_length]

/-- Explicit `copies` of `canonTieFlatStep` (old out slots → `1 + i`, old in → `1 + d + i`). -/
lemma canonTieFlatStep_copies (p : R.NPos)
    (i0 : Fin ((canonTieFlatStep R b lib libEq libOffB hLibOK hLibB).children p).length) :
    let S0 := laneCanonSlots R.G b
    let S1 := canonTieSlots R b
    (canonTieFlatStep R b lib libEq libOffB hLibOK hLibB).copies p i0 =
      ((List.finRange R.G.d).map fun i =>
        (S0.outOff (R.oldPosEquiv p) ⟨i.val, i.isLt⟩,
          S1.outOff p ⟨1 + i.val, by dsimp [S1, canonTieSlots]; omega⟩,
          b (R.G.outArc (R.oldPosEquiv p) i))) ++
      ((List.finRange R.G.d).map fun i =>
        (S0.inOff (R.oldPosEquiv p) ⟨i.val, i.isLt⟩,
          S1.outOff p ⟨1 + R.G.d + i.val, by dsimp [S1, canonTieSlots]; omega⟩,
          b (R.G.inArc (R.oldPosEquiv p) i))) := rfl

end CanonTieFacts

/-! #### §4B.3c.8: `canonRest` `Fin` enumerations and cardinality formulas -/

lemma restData_padM_pos (R : RestorationData) : 0 < R.padM := by
  have hsum : 4 * 47 ≤ ∑ v : Fin R.G.d, R.padDef v := by
    calc 4 * 47 ≤ R.G.d * 47 := Nat.mul_le_mul_right 47 R.four_le_d
      _ = ∑ _v : Fin R.G.d, 47 := by simp
      _ ≤ ∑ v : Fin R.G.d, R.padDef v :=
        Finset.sum_le_sum fun v _ => (R.padDef_bounds v).1
  unfold RestorationData.padM
  omega

/-- Enumeration `Fin (nX * R.G.d) ≃ R.Site`. -/
def restSiteEquiv (R : RestorationData) {nX : ℕ} (eX : Fin nX ≃ R.G.X) :
    Fin (nX * R.G.d) ≃ R.Site :=
  pureFinProdEquiv R.d_pos eX (Equiv.refl (Fin R.G.d))

/-- Enumeration `Fin (nX * R.G.d * 2 ^ R.L') ≃ R.NPos`. -/
def restNPosEquiv (R : RestorationData) {nX : ℕ} (eX : Fin nX ≃ R.G.X) :
    Fin (nX * R.G.d * 2 ^ R.L') ≃ R.NPos :=
  pureFinProdEquiv (Nat.two_pow_pos _) (restSiteEquiv R eX) (finVecEquiv R.L').symm

/-- Enumeration `Fin (nX * 2 ^ R.L') ≃ R.Grp`. -/
def restGrpEquiv (R : RestorationData) {nX : ℕ} (eX : Fin nX ≃ R.G.X) :
    Fin (nX * 2 ^ R.L') ≃ R.Grp :=
  pureFinProdEquiv (Nat.two_pow_pos _) eX (finVecEquiv R.L').symm

/-- Enumeration `Fin (2 * (nX * 2 ^ R.L')) ≃ R.TieGrp` (for `canonRestSt2` `cΓ`). -/
def restTieGrpEquiv (R : RestorationData) {nX : ℕ} (hnX : 0 < nX) (eX : Fin nX ≃ R.G.X) :
    Fin (2 * (nX * 2 ^ R.L')) ≃ R.TieGrp :=
  pureFinProdEquiv (Nat.mul_pos hnX (Nat.two_pow_pos _)) fin2BoolEquiv (restGrpEquiv R eX)

/-- Variant `Fin (nX * 2 ^ R.L' * 2) ≃ R.TieGrp` requiring no `0 < nX` assumption. -/
def restTieGrpEquiv' (R : RestorationData) {nX : ℕ} (eX : Fin nX ≃ R.G.X) :
    Fin (nX * 2 ^ R.L' * 2) ≃ R.TieGrp :=
  (pureFinProdEquiv (by decide : 0 < 2) (restGrpEquiv R eX) fin2BoolEquiv).trans
    (Equiv.prodComm R.Grp Bool)

/-- Enumeration of tie-state arcs `R.TArc` (external wires followed by tie arcs). -/
def restTArcEquiv (R : RestorationData) {nX : ℕ} (eX : Fin nX ≃ R.G.X) :
    Fin (nX * R.G.d * 2 ^ R.L' + nX * 2 ^ R.L' * 2 * (R.G.d * R.G.d)) ≃ R.TArc :=
  padZeroArcEquiv (restNPosEquiv R eX)
    (pureFinProdEquiv (Nat.mul_pos R.d_pos R.d_pos) (restTieGrpEquiv' R eX)
      (pureFinProdEquiv R.d_pos (Equiv.refl (Fin R.G.d)) (Equiv.refl (Fin R.G.d))))

/-- Enumeration of non-demand arcs `(R.tiePl b Rz').NonDem` (for `canonRestSt2` `cND`). -/
noncomputable def restTieNonDemEquiv (R : RestorationData) (b : R.G.Arc → ℕ)
    {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    {nX : ℕ} (eX : Fin nX ≃ R.G.X) :
    Fin (nX * R.G.d * 2 ^ R.L') ≃ (R.tiePl b Rz').NonDem :=
  (restNPosEquiv R eX).trans
    { toFun := fun ag => ⟨Sum.inl ag, by rintro ⟨i, hi⟩; cases hi⟩
      invFun := fun ⟨e, h⟩ => match e with
        | Sum.inl ag => ag
        | Sum.inr ⟨γ, ih⟩ => absurd ⟨⟨γ, ih⟩, rfl⟩ h
      left_inv := fun _ => rfl
      right_inv := fun ⟨e, h⟩ => match e with
        | Sum.inl _ => rfl
        | Sum.inr ⟨γ, ih⟩ => absurd ⟨⟨γ, ih⟩, rfl⟩ h }

/-- Enumeration of `CanonRestPadArc` (for `canonRestSt4` `cZ`). -/
noncomputable def restPadArcEquiv (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) :
    Fin (cf.nX * (refRestData n hn Dg).padM * 2 * 2 ^ L') ≃ CanonRestPadArc cf n L' hn Dg :=
  (pureFinProdEquiv (Nat.two_pow_pos _)
    (pureFinProdEquiv (by decide : 0 < 2)
      (pureFinProdEquiv (restData_padM_pos (refRestData n hn Dg)) cf.eX (Equiv.refl _))
      fin2BoolEquiv)
    (finVecEquiv L').symm).trans
    { toFun := fun (((x, k), b), g) => (x, k, b, g)
      invFun := fun (x, k, b, g) => (((x, k), b), g)
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- Output `CanonCfg` of `canonRestStep n L' hn Dg` (definitionally `.next`). -/
noncomputable def canonRestCfg (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L') : CanonCfg :=
  ⟨canonNewGraph cf n L' hn Dg hd hL, cf.nX * 2 ^ n,
    (canonFinMulEquiv cf.nX (2 ^ n) (two_pow_pos_nat n)).trans
      (Equiv.prodCongr cf.eX (Equiv.refl _))⟩

/-- `canonRestPosEquiv` preserves index values between `lanePosEquiv` and `restNPosEquiv`. -/
lemma canonRest_oldV_val (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (k : Fin (cf.nX * 2 ^ n * 2 ^ (canonNewGraph cf n L' hn Dg hd hL).L)) :
    let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
    let cf' := canonRestCfg cf n L' hn Dg hd hL
    ((restNPosEquiv R cf.eX).symm
      ((canonRestPosEquiv cf n L' hn Dg hd hL).symm (lanePosEquiv cf' k))).val = k.val := by
  intro R cf'
  let q := canonFinMulEquiv (cf.nX * 2 ^ n) (2 ^ L') (Nat.two_pow_pos _) k
  let s := canonFinMulEquiv cf.nX (2 ^ n) (two_pow_pos_nat n) q.1
  have hq : q.1.val = s.1.val * 2 ^ n + s.2.val :=
    (congrArg Fin.val ((canonFinMulEquiv cf.nX (2 ^ n) (two_pow_pos_nat n)).symm_apply_apply
      q.1)).symm
  have hk : k.val = q.1.val * 2 ^ L' + q.2.val :=
    (congrArg Fin.val ((canonFinMulEquiv (cf.nX * 2 ^ n) (2 ^ L')
      (Nat.two_pow_pos _)).symm_apply_apply k)).symm
  have hkmk : k = ⟨q.1.val * 2 ^ L' + q.2.val, by
      change _ < cf.nX * 2 ^ n * 2 ^ L'; have := q.1.isLt; have := q.2.isLt; nlinarith⟩ :=
    Fin.ext hk
  have hsmk : cf'.eX q.1 = (cf.eX s.1, s.2) := rfl
  have hap : lanePosEquiv cf' k = ((cf.eX s.1, s.2), (finVecEquiv L').symm q.2) := by
    rw [hkmk]
    exact (lanePosEquiv_apply_mk cf' q.1 q.2 _).trans (congrArg (·, _) hsmk)
  rw [hap]
  have hval : ((restNPosEquiv R cf.eX).symm
      ((canonRestPosEquiv cf n L' hn Dg hd hL).symm
        ((cf.eX s.1, s.2), (finVecEquiv L').symm q.2))).val =
      ((cf.eX.symm (cf.eX s.1)).val * R.G.d + ((finCastEquiv hd).symm s.2).val) * 2 ^ L' +
        (finVecEquiv L' ((finVecEquiv L').symm q.2)).val := rfl
  refine hval.trans ?_
  rw [cf.eX.symm_apply_apply, (finVecEquiv L').apply_symm_apply]
  change (s.1.val * R.G.d + s.2.val) * 2 ^ L' + q.2.val = k.val
  have hRd : R.G.d = 2 ^ n := hd
  rw [hRd, ← hq, ← hk]

lemma restNPos_card (R : RestorationData) {nX : ℕ} (eX : Fin nX ≃ R.G.X) :
    Fintype.card R.NPos = nX * R.G.d * 2 ^ R.L' := by
  simpa using (Fintype.card_congr (restNPosEquiv R eX)).symm

lemma restTieGrp_card (R : RestorationData) {nX : ℕ} (eX : Fin nX ≃ R.G.X) :
    Fintype.card R.TieGrp = nX * 2 ^ R.L' * 2 := by
  simpa using (Fintype.card_congr (restTieGrpEquiv' R eX)).symm

lemma restTArc_card (R : RestorationData) {nX : ℕ} (eX : Fin nX ≃ R.G.X) :
    Fintype.card R.TArc = nX * R.G.d * 2 ^ R.L' + nX * 2 ^ R.L' * 2 * (R.G.d * R.G.d) := by
  simpa using (Fintype.card_congr (restTArcEquiv R eX)).symm

lemma restTieNonDem_card (R : RestorationData) (b : R.G.Arc → ℕ)
    {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    {nX : ℕ} (eX : Fin nX ≃ R.G.X) :
    Fintype.card (R.tiePl b Rz').NonDem = nX * R.G.d * 2 ^ R.L' := by
  simpa using (Fintype.card_congr (restTieNonDemEquiv R b Rz' eX)).symm

lemma restPadArc_card (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n)) :
    Fintype.card (CanonRestPadArc cf n L' hn Dg) =
      cf.nX * (refRestData n hn Dg).padM * 2 * 2 ^ L' := by
  simpa using (Fintype.card_congr (restPadArcEquiv cf n L' hn Dg)).symm

end CanonSteps

end Superlinear.CompressionBridge
