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

public import Superlinear.Spec
public import Superlinear.Interfaces
public import ModelTransfer.Circuits
public import Walks.Defs
public import Walks.W1GateAndBehrend
public import Walks.W2Cat0BarycenterAndWalks
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

/-!
# Walks Bridge (`walks.md` §§1–5): From `ShiftTableTest` Circuits to `ComparisonFamily`

Proves the `walks.md` §§1–5 bridge cleanly without Python in the trusted computing base:
- §1: Essential inputs of `ShiftTableTest`, trimming a `B2Circuit` into a connected 3-valent
  factor network on `2g + 2` vertices, `r`-fold `W`-tensor diagonal decomposition, and
  Behrend sphere wire factorization (`b' / r → 1/2`).
- §2: Bank tree subdivision (`< 2 M_data` added vertices), `[A, 4A]` spanning-tree
  decomposition, probabilistic degree-32 balancing expander existence, pendant restoration,
  degree-4 edge-site walk `H`, and Poincaré inequality `Var(f) ≤ C_* E_H(f)`.
- §3: Shift-averaged `J_Y` lower bound in `TestSpace` giving `√v ≤ a_H √E_H` `(17)`–`(18)`.
- §4: Comparison-family amplification Theorem `(21)` for rational symmetric doubly
  stochastic kernels.
- §5: Direct application of `(21)` to `P = H` (`a = 2`, `4a = 8 < 9 = γ`,
  `(3 * 11 / 100)^2 * 9 < 1`) yielding `ComparisonFamily`.
-/

@[expose] public section

namespace Superlinear.WalksBridge

/-! ### Part 0: `PlacedTensor` Helpers and Scale-1 Price Lemmas -/

/-- `r`-fold tensor power of a `PlacedTensor`. -/
def tensorPow {Y : Type*} (S : PlacedTensor Y) : ℕ → PlacedTensor Y
  | 0 => scalarOne Y
  | n + 1 => tensorProd S (tensorPow S n)

/-- Price of an `r`-fold tensor power scales linearly. -/
lemma price_tensorPow (T : TestSpace) (S : PlacedTensor T.Carrier) (r : ℕ) :
    T.price (tensorPow S r) = (r : ℝ) * T.price S := by
  induction r with
  | zero => simp [tensorPow, T.price_scalarOne]
  | succ n ih =>
    simp only [tensorPow, T.price_tensorProd, ih, Nat.cast_succ]
    ring

/-- Iterated tensor product of a finite sequence of `PlacedTensor`s. -/
def listTensorProd {Y : Type*} : List (PlacedTensor Y) → PlacedTensor Y
  | [] => scalarOne Y
  | S :: Ss => tensorProd S (listTensorProd Ss)

/-- Price of `listTensorProd` equals the sum of component prices. -/
lemma price_listTensorProd (T : TestSpace) (L : List (PlacedTensor T.Carrier)) :
    T.price (listTensorProd L) = (L.map T.price).sum := by
  induction L with
  | nil => simp [listTensorProd, T.price_scalarOne]
  | cons S Ss ih => simp [listTensorProd, T.price_tensorProd, ih]

/-- Price of `listTensorProd` indexed by `Fin n`. -/
lemma price_finTensorProd (T : TestSpace) {n : ℕ} (F : Fin n → PlacedTensor T.Carrier) :
    T.price (listTensorProd (List.ofFn F)) = ∑ i : Fin n, T.price (F i) := by
  simp [price_listTensorProd, List.map_ofFn, List.sum_ofFn]

/-- Any `PlacedTensor` with `numLegs ≤ 1` is a local image of `scalarOne`, hence has price `0`. -/
lemma isLocalImage_scalarOne_of_le_one {Y : Type*} (S : PlacedTensor Y) (h1 : S.numLegs ≤ 1) :
    IsLocalImage (scalarOne Y) S := by
  classical
  have hzmod : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
  · refine ⟨∅, fun i => Fin.elim0 i, fun j => Fin.elim0 ⟨j.val, by omega⟩,
      fun _ _ _ => 1, fun b => ?_⟩
    rcases S.nonZero with ⟨a₀, ha₀⟩
    have hsub : Subsingleton ((i : Fin S.numLegs) → Fin (S.dim i)) :=
      ⟨fun x y => funext fun i => Fin.elim0 ⟨i.val, by omega⟩⟩
    rw [Subsingleton.elim b a₀, hzmod _ ha₀]
    rw [Fintype.sum_eq_single
      (fun i : Fin (scalarOne Y).numLegs => (Fin.elim0 i : Fin ((scalarOne Y).dim i)))]
    · simp [scalarOne]
    · intro x hne
      exact absurd (funext fun i => Fin.elim0 i) hne
  · let j₀ : Fin S.numLegs := ⟨0, by omega⟩
    let y₀ : Y := S.loc j₀
    refine ⟨{y₀}, fun i => Fin.elim0 i, fun j => ?_, ?_⟩
    · have hj : j = j₀ := Fin.ext (by omega)
      simp [hj, y₀]
    · refine ⟨fun y b _ => if hy : y = y₀ then
        S.entry (fun j =>
          have hj : j = j₀ := Fin.ext (by omega)
          Fin.cast (by subst hj; rfl) (b ⟨j₀, by simp [y₀, hy]⟩))
        else 1, fun b => ?_⟩
      rw [Fintype.sum_eq_single
        (fun i : Fin (scalarOne Y).numLegs => (Fin.elim0 i : Fin ((scalarOne Y).dim i)))]
      · simp only [Finset.prod_singleton, scalarOne, one_mul, ↓reduceDIte]
        congr 1
        funext j
        have hj : j = j₀ := Fin.ext (by omega)
        subst hj
        rfl
      · intro x hne
        exact absurd (funext fun i => Fin.elim0 i) hne

/-- Any `PlacedTensor` with `numLegs ≤ 1` has `T.price S = 0`. -/
lemma price_eq_zero_of_numLegs_le_one (T : TestSpace) (S : PlacedTensor T.Carrier)
    (h1 : S.numLegs ≤ 1) : T.price S = 0 := by
  have hle := T.price_localImage (scalarOne T.Carrier) S (isLocalImage_scalarOne_of_le_one S h1)
  rw [T.price_scalarOne] at hle
  exact le_antisymm hle (T.price_nonneg S)

/-- A 1-leg tensor pinning a single bit at `y` to `val`. -/
def unaryPin {Y : Type*} (y : Y) (val : Fin 2) : PlacedTensor Y where
  numLegs := 1
  loc := fun _ => y
  dim := fun _ => 2
  dim_pos := fun _ => by decide
  entry := fun a => if a 0 = val then 1 else 0
  nonZero := ⟨fun _ => val, by simp⟩

/-- A unary pin has price `0`. -/
lemma price_unaryPin (T : TestSpace) (y : T.Carrier) (val : Fin 2) :
    T.price (unaryPin y val) = 0 :=
  price_eq_zero_of_numLegs_le_one T (unaryPin y val) (by simp [unaryPin])

/-- `wireTensor u v 0` is a local image of `scalarOne`. -/
lemma isLocalImage_scalarOne_wire0 {Y : Type*} (u v : Y) :
    IsLocalImage (scalarOne Y) (wireTensor u v 0) := by
  classical
  refine ⟨{u, v}, fun i => Fin.elim0 i, fun j => ?_, fun _ _ _ => 1, fun b => ?_⟩
  · fin_cases j <;> simp [wireTensor]
  · rw [Fintype.sum_eq_single
      (fun i : Fin (scalarOne Y).numLegs => (Fin.elim0 i : Fin ((scalarOne Y).dim i)))]
    · simp only [scalarOne, Finset.prod_const_one, mul_one]
      have h0 : (b ⟨0, by simp [wireTensor]⟩).val < 1 := by
        simpa [wireTensor] using (b ⟨0, by simp [wireTensor]⟩).isLt
      have h1 : (b ⟨1, by simp [wireTensor]⟩).val < 1 := by
        simpa [wireTensor] using (b ⟨1, by simp [wireTensor]⟩).isLt
      have heq : (b ⟨0, by simp [wireTensor]⟩).val = (b ⟨1, by simp [wireTensor]⟩).val := by
        omega
      exact if_pos heq
    · intro x hne
      exact absurd (funext fun i => Fin.elim0 i) hne

/-- `wireTensor u v (w + 1)` is a local image of `tensorProd (wireTensor u v 1) (wireTensor u v w)`.
-/
lemma isLocalImage_wire_succ {Y : Type*} (u v : Y) (w : ℕ) :
    IsLocalImage (tensorProd (wireTensor u v 1) (wireTensor u v w)) (wireTensor u v (w + 1)) := by
  classical
  let T1 := tensorProd (wireTensor u v 1) (wireTensor u v w)
  have hloc1 : ∀ i : Fin 4, T1.loc i ∈ ({u, v} : Finset Y) := by
    intro i
    fin_cases i <;> simp [T1, tensorProd, wireTensor, Fin.append, Fin.addCases]
  refine ⟨{u, v}, hloc1, fun j => ?_, ?_⟩
  · fin_cases j <;> simp [wireTensor]
  · let M : (y : Y) →
        (((j : {j : Fin (wireTensor u v (w + 1)).numLegs //
            (wireTensor u v (w + 1)).loc j = y}) →
            Fin ((wireTensor u v (w + 1)).dim j.1)) →
          ((i : {i : Fin 4 // T1.loc i = y}) → Fin (T1.dim i.1)) → ZMod 2) :=
      fun y b a =>
        if (∀ h0 : u = y,
              (a ⟨0, by simp [T1, tensorProd, wireTensor, Fin.append, Fin.addCases, h0]⟩).val =
                (b ⟨⟨0, by simp [wireTensor]⟩, by simp [wireTensor, h0]⟩).val % 2 ∧
              (a ⟨2, by simp [T1, tensorProd, wireTensor, Fin.append, Fin.addCases, h0]⟩).val =
                (b ⟨⟨0, by simp [wireTensor]⟩, by simp [wireTensor, h0]⟩).val / 2) ∧
           (∀ h1 : v = y,
              (a ⟨1, by simp [T1, tensorProd, wireTensor, Fin.append, Fin.addCases, h1]⟩).val =
                (b ⟨⟨1, by simp [wireTensor]⟩, by simp [wireTensor, h1]⟩).val % 2 ∧
              (a ⟨3, by simp [T1, tensorProd, wireTensor, Fin.append, Fin.addCases, h1]⟩).val =
                (b ⟨⟨1, by simp [wireTensor]⟩, by simp [wireTensor, h1]⟩).val / 2)
        then 1 else 0
    refine ⟨M, fun b => ?_⟩
    let b0 := b ⟨0, by simp [wireTensor]⟩
    let b1 := b ⟨1, by simp [wireTensor]⟩
    let a₀ : (i : Fin T1.numLegs) → Fin (T1.dim i)
      | ⟨0, _⟩ => ⟨b0.val % 2, Nat.mod_lt _ (by decide)⟩
      | ⟨1, _⟩ => ⟨b1.val % 2, Nat.mod_lt _ (by decide)⟩
      | ⟨2, _⟩ =>
        ⟨b0.val / 2, by
          have hb : b0.val < 2 ^ (w + 1) := by simpa [wireTensor] using b0.isLt
          rw [pow_succ'] at hb
          change b0.val / 2 < 2 ^ w
          exact Nat.div_lt_of_lt_mul (by linarith)⟩
      | ⟨3, _⟩ =>
        ⟨b1.val / 2, by
          have hb : b1.val < 2 ^ (w + 1) := by simpa [wireTensor] using b1.isLt
          rw [pow_succ'] at hb
          change b1.val / 2 < 2 ^ w
          exact Nat.div_lt_of_lt_mul (by linarith)⟩
      | ⟨k + 4, hk⟩ => False.elim (by have : T1.numLegs = 4 := rfl; omega)
    have hprod : ∀ a : (i : Fin T1.numLegs) → Fin (T1.dim i),
        (∏ y ∈ ({u, v} : Finset Y), M y (fun j => b j.1) (fun i => a i.1)) =
          if a = a₀ then 1 else 0 := by
      intro a
      by_cases ha : a = a₀
      · subst ha
        rw [if_pos rfl]
        apply Finset.prod_eq_one
        intro y hy
        simp only [M]
        rw [if_pos]
        exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
      · rw [if_neg ha]
        have hex : ∃ y ∈ ({u, v} : Finset Y),
            M y (fun j => b j.1) (fun i => a i.1) = 0 := by
          by_contra hne
          push Not at hne
          apply ha
          funext i
          have hu := hne u (by simp)
          have hv := hne v (by simp)
          simp only [M] at hu hv
          split_ifs at hu with hcu
          · split_ifs at hv with hcv
            · have h0 := (hcu.1 trivial).1
              have h2 := (hcu.1 trivial).2
              have h1 := (hcv.2 trivial).1
              have h3 := (hcv.2 trivial).2
              rcases i with ⟨iv, hiv⟩
              have hiv4 : iv < 4 := hiv
              apply Fin.ext
              rcases iv with _ | _ | _ | _ | k
              · trans b0.val % 2 <;> [exact h0; rfl]
              · trans b1.val % 2 <;> [exact h1; rfl]
              · trans b0.val / 2 <;> [exact h2; rfl]
              · trans b1.val / 2 <;> [exact h3; rfl]
              · omega
            · contradiction
          · contradiction
        rcases hex with ⟨y, hy, hy0⟩
        exact Finset.prod_eq_zero hy hy0
    have hsum : (∑ a, T1.entry a *
        ∏ y ∈ ({u, v} : Finset Y), M y (fun j => b j.1) (fun i => a i.1)) = T1.entry a₀ := by
      rw [Fintype.sum_eq_single a₀]
      · rw [hprod a₀, if_pos rfl, mul_one]
      · intro a hne
        rw [hprod a, if_neg hne, mul_zero]
    rw [hsum]
    have hLHS : (wireTensor u v (w + 1)).entry b =
        if b0.val = b1.val then 1 else 0 := rfl
    have hRHS : T1.entry a₀ =
        (if b0.val % 2 = b1.val % 2 then 1 else 0) *
        (if b0.val / 2 = b1.val / 2 then 1 else 0) := rfl
    rw [hLHS, hRHS]
    by_cases heq : b0.val = b1.val
    · simp [heq]
    · have hne : b0.val % 2 ≠ b1.val % 2 ∨ b0.val / 2 ≠ b1.val / 2 := by
        by_contra hcon
        push Not at hcon
        apply heq
        have := Nat.div_add_mod b0.val 2
        have := Nat.div_add_mod b1.val 2
        omega
      rcases hne with h | h <;> simp [heq, h]

/-- Price of a `w`-bit wire tensor between `u` and `v` is at most `w * dist u v`. -/
lemma price_wireTensor_le (T : TestSpace) (u v : T.Carrier) (w : ℕ) :
    T.price (wireTensor u v w) ≤
      (w : ℝ) * @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist u v := by
  induction w with
  | zero =>
    have hle := T.price_localImage (scalarOne T.Carrier) (wireTensor u v 0)
      (isLocalImage_scalarOne_wire0 u v)
    rw [T.price_scalarOne] at hle
    simp only [Nat.cast_zero, zero_mul]
    exact hle
  | succ w ih =>
    have hle := T.price_localImage
      (tensorProd (wireTensor u v 1) (wireTensor u v w))
      (wireTensor u v (w + 1)) (isLocalImage_wire_succ u v w)
    rw [T.price_tensorProd, T.wire_dist u v] at hle
    push_cast
    linarith

/-- Any `IsLocalImage` between `Finset` / `List` reordering of two `PlacedTensor`s preserves
price (`≤`). Even more generally, any bijection on legs commuting with `loc` and `dim` yields
`IsLocalImage`. -/
lemma isLocalImage_of_equiv {Y : Type*} (T₁ T₂ : PlacedTensor Y)
    (e : Fin T₂.numLegs ≃ Fin T₁.numLegs)
    (hloc : ∀ j, T₁.loc (e j) = T₂.loc j)
    (hdim : ∀ j, T₁.dim (e j) = T₂.dim j)
    (hent : ∀ b, T₂.entry b =
      T₁.entry (fun i => Fin.cast (by
        have h := hdim (e.symm i)
        simpa using h.symm) (b (e.symm i)))) :
    IsLocalImage T₁ T₂ := by
  classical
  refine ⟨Finset.univ.image T₁.loc ∪ Finset.univ.image T₂.loc,
    fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
  let M : (y : Y) →
      (((j : {j : Fin T₂.numLegs // T₂.loc j = y}) → Fin (T₂.dim j.1)) →
        ((i : {i : Fin T₁.numLegs // T₁.loc i = y}) → Fin (T₁.dim i.1)) → ZMod 2) :=
    fun y b a =>
      if ∀ j : {j : Fin T₂.numLegs // T₂.loc j = y},
          (a ⟨e j.1, by rw [hloc, j.2]⟩).val = (b j).val
      then 1 else 0
  refine ⟨M, fun b => ?_⟩
  let a₀ : (i : Fin T₁.numLegs) → Fin (T₁.dim i) := fun i =>
    Fin.cast (by have h := hdim (e.symm i); simpa using h.symm) (b (e.symm i))
  have hprod : ∀ a : (i : Fin T₁.numLegs) → Fin (T₁.dim i),
      (∏ y ∈ Finset.univ.image T₁.loc ∪ Finset.univ.image T₂.loc,
        M y (fun j => b j.1) (fun i => a i.1)) = if a = a₀ then 1 else 0 := by
    intro a
    by_cases ha : a = a₀
    · subst ha
      rw [if_pos rfl]
      apply Finset.prod_eq_one
      intro y _
      simp only [M]
      rw [if_pos]
      intro j
      simp only [a₀, Fin.val_cast]
      rw [e.symm_apply_apply]
    · rw [if_neg ha]
      have hex : ∃ y ∈ Finset.univ.image T₁.loc ∪ Finset.univ.image T₂.loc,
          M y (fun j => b j.1) (fun i => a i.1) = 0 := by
        by_contra hne
        push Not at hne
        apply ha
        funext i
        have hy := hne (T₁.loc i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_univ _)))
        simp only [M] at hy
        split_ifs at hy with hc
        · have hj := hc ⟨e.symm i, by rw [← hloc]; simp⟩
          have hj' : (a i).val = (b (e.symm i)).val := by
            have he := e.apply_symm_apply i
            exact (congrArg (fun k => (a k).val) he).symm.trans hj
          apply Fin.ext
          simpa [a₀] using hj'
        · contradiction
      rcases hex with ⟨y, hy, hy0⟩
      exact Finset.prod_eq_zero hy hy0
  have hsum_eq : (∑ a : (i : Fin T₁.numLegs) → Fin (T₁.dim i),
      T₁.entry a * ∏ y ∈ Finset.univ.image T₁.loc ∪ Finset.univ.image T₂.loc,
        M y (fun j => b j.val) (fun i => a i.val)) = T₁.entry a₀ := by
    rw [Finset.sum_eq_single a₀]
    · have hp := hprod a₀
      rw [if_pos rfl] at hp
      change T₁.entry a₀ * (∏ y ∈ Finset.univ.image T₁.loc ∪ Finset.univ.image T₂.loc,
        M y (fun j => b j.1) (fun i => a₀ i.1)) = T₁.entry a₀
      rw [hp, mul_one]
    · intro a _ hne
      have hp := hprod a
      rw [if_neg hne] at hp
      change T₁.entry a * (∏ y ∈ Finset.univ.image T₁.loc ∪ Finset.univ.image T₂.loc,
        M y (fun j => b j.1) (fun i => a i.1)) = 0
      rw [hp, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ a₀) hmem
  change T₂.entry b = ∑ a : (i : Fin T₁.numLegs) → Fin (T₁.dim i),
    T₁.entry a * ∏ y ∈ Finset.univ.image T₁.loc ∪ Finset.univ.image T₂.loc,
      M y (fun j => b j.val) (fun i => a i.val)
  rw [hsum_eq]
  exact hent b

/-! ### Part 1A: `readBigEndian` and Essential Inputs of `ShiftTableTest` -/

/-- `readBigEndian len f off` is strictly less than `2 ^ len`. -/
lemma readBigEndian_lt (len : ℕ) (f : ℕ → Bool) (off : ℕ) :
    readBigEndian len f off < 2 ^ len := by
  induction len generalizing off with
  | zero => simp [Superlinear.readBigEndian]
  | succ n ih =>
    simp only [Superlinear.readBigEndian, pow_succ']
    have := ih (off + 1)
    cases f off <;> simp <;> omega

/-- Congruence for `readBigEndian` on the slice `[off, off + len)`. -/
lemma readBigEndian_congr (len : ℕ) (f g : ℕ → Bool) (off : ℕ)
    (h : ∀ i < len, f (off + i) = g (off + i)) :
    readBigEndian len f off = readBigEndian len g off := by
  induction len generalizing off with
  | zero => rfl
  | succ n ih =>
    simp only [Superlinear.readBigEndian]
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp only [add_zero] at h0
    rw [h0]
    congr 1
    apply ih
    intro i hi
    rw [add_assoc, add_comm 1 i]
    exact h (i + 1) (by omega)

/-- `readBigEndian` on an all-`false` slice is `0`. -/
lemma readBigEndian_false (len : ℕ) (f : ℕ → Bool) (off : ℕ)
    (h : ∀ i < len, f (off + i) = false) :
    readBigEndian len f off = 0 := by
  induction len generalizing off with
  | zero => rfl
  | succ n ih =>
    simp only [Superlinear.readBigEndian]
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp only [add_zero] at h0
    rw [h0, ih (off + 1) (fun i hi => by
      rw [add_assoc, add_comm 1 i]
      exact h (i + 1) (by omega))]
    simp

/-- `readBigEndian` on a slice with a single `true` at offset `p < len` is `2^(len - 1 - p)`. -/
lemma readBigEndian_single (len p : ℕ) (hp : p < len) (f : ℕ → Bool) (off : ℕ)
    (h : ∀ i < len, f (off + i) = decide (i = p)) :
    readBigEndian len f off = 2 ^ (len - 1 - p) := by
  induction len generalizing p off with
  | zero => omega
  | succ n ih =>
    simp only [Superlinear.readBigEndian]
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp only [add_zero] at h0
    cases p with
    | zero =>
      simp only [decide_true] at h0
      rw [h0]
      have hrest := readBigEndian_false n f (off + 1) (fun i hi => by
        have := h (i + 1) (by omega)
        rw [add_assoc, add_comm 1 i]
        simpa using this)
      rw [hrest]
      simp
    | succ p' =>
      simp only [Nat.zero_ne_add_one, decide_false] at h0
      rw [h0]
      simp only [zero_add, Bool.false_eq_true, ↓reduceIte]
      rw [ih p' (by omega) (off + 1) (fun i hi => by
        have := h (i + 1) (by omega)
        rw [add_assoc, add_comm 1 i]
        simpa using this)]
      congr 1
      omega

/-- `readBigEndian` on an all-`true` slice is `2 ^ len - 1`. -/
lemma readBigEndian_all_true (len : ℕ) (f : ℕ → Bool) (off : ℕ)
    (h : ∀ i < len, f (off + i) = true) :
    readBigEndian len f off = 2 ^ len - 1 := by
  induction len generalizing off with
  | zero => rfl
  | succ n ih =>
    simp only [Superlinear.readBigEndian]
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp only [add_zero] at h0
    rw [h0, ih (off + 1) (fun i hi => by
      rw [add_assoc, add_comm 1 i]
      exact h (i + 1) (by omega))]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ']
    simp only [if_true]
    omega

/-- `readBigEndian` recovers `v < 2 ^ len` from its big-endian `Nat.testBit` bits. -/
lemma readBigEndian_testBit (len v : ℕ) (hv : v < 2 ^ len) (off : ℕ) :
    readBigEndian len (fun idx =>
      if off ≤ idx ∧ idx < off + len then Nat.testBit v (len - 1 - (idx - off)) else false) off =
      v := by
  induction len generalizing v off with
  | zero =>
    simp only [pow_zero] at hv
    have : v = 0 := by omega
    subst this
    rfl
  | succ n ih =>
    simp only [Superlinear.readBigEndian]
    have h0 : off ≤ off ∧ off < off + (n + 1) := ⟨le_rfl, by omega⟩
    simp only [if_pos h0, Nat.sub_self, Nat.add_sub_cancel]
    have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
    have hdiv_lt : v / 2 ^ n < 2 := by
      rw [pow_succ'] at hv
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hbit : Nat.testBit v n = decide (2 ^ n ≤ v) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases lt_or_ge v (2 ^ n) with hlt | hge
      · have hd : v / 2 ^ n = 0 := Nat.div_eq_of_lt hlt
        simp [hd, hlt.not_ge]
      · have hd : v / 2 ^ n = 1 :=
          Nat.le_antisymm (by omega) (Nat.div_pos hge hpow)
        simp [hd, hge]
    have hcongr : readBigEndian n (fun idx =>
        if off ≤ idx ∧ idx < off + (n + 1) then
          Nat.testBit v (n - (idx - off)) else false) (off + 1) =
        readBigEndian n (fun idx =>
          if off + 1 ≤ idx ∧ idx < off + 1 + n then
            Nat.testBit (v % 2 ^ n) (n - 1 - (idx - (off + 1))) else false) (off + 1) := by
      apply readBigEndian_congr
      intro i hi
      have ha : off ≤ off + 1 + i ∧ off + 1 + i < off + (n + 1) := by omega
      have hb : off + 1 ≤ off + 1 + i ∧ off + 1 + i < off + 1 + n := by omega
      simp only [if_pos ha, if_pos hb]
      have hid : n - (off + 1 + i - off) = n - 1 - i := by omega
      have hid2 : n - 1 - (off + 1 + i - (off + 1)) = n - 1 - i := by omega
      have hk : n - 1 - i < n := by omega
      rw [hid, hid2, Nat.testBit_mod_two_pow]
      simp [hk]
    rw [hcongr, ih (v % 2 ^ n) (Nat.mod_lt _ hpow) (off + 1), Nat.sub_zero, hbit]
    rcases lt_or_ge v (2 ^ n) with hlt | hge
    · simp [hlt.not_ge, Nat.mod_eq_of_lt hlt]
    · have hmod : v = 2 ^ n + v % 2 ^ n := by
        have hdm := Nat.div_add_mod v (2 ^ n)
        have hd : v / 2 ^ n = 1 :=
          Nat.le_antisymm (by omega) (Nat.div_pos hge hpow)
        rw [hd, mul_one] at hdm
        omega
      simp [hge, ← hmod]

/-- Base-`2^t` fold evaluation over `List.finRange k`. -/
lemma foldl_base_two_pow {k t : ℕ} (f : Fin k → ℕ) (init : ℕ) :
    (List.finRange k).foldl (fun acc j => acc * 2 ^ t + f j) init =
      init * 2 ^ (k * t) + ∑ j : Fin k, f j * 2 ^ ((k - 1 - j.val) * t) := by
  induction k generalizing init with
  | zero =>
    change init = init * 2 ^ (0 * t) + 0
    simp
  | succ k ih =>
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
    have ih' := ih (fun j : Fin k => f j.succ) (init * 2 ^ t + f 0)
    rw [ih', Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero, Nat.succ_mul]
    have e1 : (init * 2 ^ t + f 0) * 2 ^ (k * t) =
        init * 2 ^ (k * t + t) + f 0 * 2 ^ (k * t) := by
      rw [pow_add]
      ring
    have e2 : ∀ j : Fin k, k - (j.val + 1) = k - 1 - j.val := fun j => by omega
    simp only [e2]
    rw [e1, add_assoc]

/-! ### Part 1C–1D: 3-Valent Gate Factorization and Behrend Sphere Wire Bound (`walks.md` §1) -/

/-- Uniform 3-site diagonal tensor `∑_{s < d} e_s ⊗ e_s ⊗ e_s` placed at `(u, v, w)`. -/
def diagTensor {Y : Type*} (u v w : Y) (d : ℕ) (hd : 0 < d) : PlacedTensor Y where
  numLegs := 3
  loc := ![u, v, w]
  dim := fun _ => d
  dim_pos := fun _ => hd
  entry := fun a => if a 0 = a 1 ∧ a 1 = a 2 then 1 else 0
  nonZero := ⟨fun _ => ⟨0, hd⟩, by simp⟩

private lemma diagTensor_entry {Y : Type*} (u v w : Y) (d : ℕ) (hd : 0 < d)
    (x : Fin 3 → Fin d) :
    (diagTensor u v w d hd).entry (fun i => x ⟨i.val, i.isLt⟩) =
      if (x 0).val = (x 1).val ∧ (x 1).val = (x 2).val then 1 else 0 := by
  change (if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0) = _
  simp only [Fin.ext_iff]

/-- Binary `boolGateVal a b c d` truth-relation tensor placed at `(u, v, w)`. -/
def boolGatePlaced {Y : Type*} (u v w : Y) (a b c d : ZMod 2) : PlacedTensor Y where
  numLegs := 3
  loc := ![u, v, w]
  dim := fun _ => 2
  dim_pos := fun _ => by decide
  entry := fun x =>
    if ((x 2).val : ZMod 2) = Walks.boolGateVal a b c d (x 0).val (x 1).val then 1 else 0
  nonZero := by
    refine ⟨![0, 0, ⟨(Walks.boolGateVal a b c d 0 0).val, ZMod.val_lt _⟩], ?_⟩
    simp

/-- `Walks.wTensor` placed at `(u, v, w)`. -/
def wTensorPlaced {Y : Type*} (u v w : Y) : PlacedTensor Y where
  numLegs := 3
  loc := ![u, v, w]
  dim := fun _ => 2
  dim_pos := fun _ => by decide
  entry := fun x => Walks.wTensor (x 0).val (x 1).val (x 2).val
  nonZero := ⟨![1, 0, 0], by decide⟩

/-- Site-factorization criterion for `IsLocalImage` between two 3-leg tensors at `![u, v, w]`,
requiring no distinctness assumption on `u, v, w`. -/
lemma isLocalImage_threeSite_factors {Y : Type*} {T₁ T₂ : PlacedTensor Y} (u v w : Y)
    (h1 : T₁.numLegs = 3) (h2 : T₂.numLegs = 3)
    (hl1 : ∀ i : Fin T₁.numLegs, T₁.loc i = ![u, v, w] ⟨i.val, by omega⟩)
    (hl2 : ∀ j : Fin T₂.numLegs, T₂.loc j = ![u, v, w] ⟨j.val, by omega⟩)
    (f0 : Fin (T₂.dim ⟨0, by omega⟩) → Fin (T₁.dim ⟨0, by omega⟩) → ZMod 2)
    (f1 : Fin (T₂.dim ⟨1, by omega⟩) → Fin (T₁.dim ⟨1, by omega⟩) → ZMod 2)
    (f2 : Fin (T₂.dim ⟨2, by omega⟩) → Fin (T₁.dim ⟨2, by omega⟩) → ZMod 2)
    (hent : ∀ b : (j : Fin T₂.numLegs) → Fin (T₂.dim j),
      T₂.entry b = ∑ a : (i : Fin T₁.numLegs) → Fin (T₁.dim i),
        T₁.entry a *
          f0 (b ⟨0, by omega⟩) (a ⟨0, by omega⟩) *
          f1 (b ⟨1, by omega⟩) (a ⟨1, by omega⟩) *
          f2 (b ⟨2, by omega⟩) (a ⟨2, by omega⟩)) :
    IsLocalImage T₁ T₂ := by
  classical
  refine ⟨{u, v, w}, ?_, ?_, ?_⟩
  · intro i
    rw [hl1 i]
    rcases i with ⟨_ | _ | _ | k, hi⟩ <;> [simp; simp; simp; omega]
  · intro j
    rw [hl2 j]
    rcases j with ⟨_ | _ | _ | k, hj⟩ <;> [simp; simp; simp; omega]
  · let M : (y : Y) →
        ((j : {j : Fin T₂.numLegs // T₂.loc j = y}) → Fin (T₂.dim j.1)) →
        ((i : {i : Fin T₁.numLegs // T₁.loc i = y}) → Fin (T₁.dim i.1)) → ZMod 2 :=
      fun y b a =>
        (if h : u = y then
          f0 (b ⟨⟨0, by omega⟩, (hl2 ⟨0, by omega⟩).trans (by exact h)⟩)
             (a ⟨⟨0, by omega⟩, (hl1 ⟨0, by omega⟩).trans (by exact h)⟩)
         else 1) *
        (if h : v = y then
          f1 (b ⟨⟨1, by omega⟩, (hl2 ⟨1, by omega⟩).trans (by exact h)⟩)
             (a ⟨⟨1, by omega⟩, (hl1 ⟨1, by omega⟩).trans (by exact h)⟩)
         else 1) *
        (if h : w = y then
          f2 (b ⟨⟨2, by omega⟩, (hl2 ⟨2, by omega⟩).trans (by exact h)⟩)
             (a ⟨⟨2, by omega⟩, (hl1 ⟨2, by omega⟩).trans (by exact h)⟩)
         else 1)
    refine ⟨M, fun b => ?_⟩
    rw [hent b]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpart (s : Y) (hs : s ∈ ({u, v, w} : Finset Y))
        (G : ∀ y, s = y → ZMod 2) :
        (∏ y ∈ ({u, v, w} : Finset Y), if h : s = y then G y h else 1) = G s rfl := by
      rw [Finset.prod_eq_single s]
      · simp
      · intro y _ hne
        simp [hne.symm]
      · intro hnm
        exact absurd hs hnm
    have p0 := hpart u (by simp) (fun _ _ =>
      f0 (b ⟨0, by omega⟩) (a ⟨0, by omega⟩))
    have p1 := hpart v (by simp) (fun _ _ =>
      f1 (b ⟨1, by omega⟩) (a ⟨1, by omega⟩))
    have p2 := hpart w (by simp) (fun _ _ =>
      f2 (b ⟨2, by omega⟩) (a ⟨2, by omega⟩))
    have hmul : (∏ y ∈ ({u, v, w} : Finset Y), M y (fun j => b j.1) (fun i => a i.1)) =
        f0 (b ⟨0, by omega⟩) (a ⟨0, by omega⟩) *
        f1 (b ⟨1, by omega⟩) (a ⟨1, by omega⟩) *
        f2 (b ⟨2, by omega⟩) (a ⟨2, by omega⟩) := by
      dsimp only [M]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) p0 p1) p2
    rw [hmul]
    ring

/-- Every rank-2 binary gate (`d = 1 ∨ b * c = 0`) is a local linear image of `diagTensor 2`. -/
lemma isLocalImage_diag2_boolGate {Y : Type*} (u v w : Y) (a b c d : ZMod 2)
    (hr : d = 1 ∨ b * c = 0) :
    IsLocalImage (diagTensor u v w 2 (by decide)) (boolGatePlaced u v w a b c d) := by
  let α : ZMod 2 := a + b * c
  let β : ZMod 2 → ZMod 2 := fun x => if d = 1 then x + c else if b = 1 then x else 1
  let γ : ZMod 2 → ZMod 2 := fun y => if d = 1 then y + b else if b = 1 then 1 else c * y
  have hval : ∀ x y : ZMod 2, Walks.boolGateVal a b c d x y = α + β x * γ y := by
    intro x y
    rcases hr with hd | hbc
    · subst hd
      have hnf := (Walks.boolean_gate_normal_form_and_w_tensor.1 a b c x y)
      simp only [α, β, γ, ↓reduceIte]
      rw [hnf]
      ring
    · rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) d with rfl | rfl
      · rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b with rfl | rfl <;>
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl <;>
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;>
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) y with rfl | rfl <;>
          dsimp only [α, β, γ, Walks.boolGateVal] <;>
          first
          | exact absurd hbc (by decide)
          | (simp; try ring)
      · have hnf := (Walks.boolean_gate_normal_form_and_w_tensor.1 a b c x y)
        simp only [α, β, γ, ↓reduceIte]
        rw [hnf]
        ring
  refine isLocalImage_threeSite_factors u v w rfl rfl (fun i => by fin_cases i <;> rfl)
    (fun j => by fin_cases j <;> rfl)
    (fun x s => if s.val = 0 then 1 else β (x.val : ZMod 2))
    (fun y s => if s.val = 0 then 1 else γ (y.val : ZMod 2))
    (fun z s => if s.val = 0 then 1 + (z.val : ZMod 2) + α else 1) ?_
  intro b'
  have hbnl : (boolGatePlaced u v w a b c d).numLegs = 3 := rfl
  let b0 : ℕ := (b' ⟨0, hbnl ▸ (by decide : 0 < 3)⟩).val
  let b1 : ℕ := (b' ⟨1, hbnl ▸ (by decide : 1 < 3)⟩).val
  let b2 : ℕ := (b' ⟨2, hbnl ▸ (by decide : 2 < 3)⟩).val
  have hs0 : (0 : Fin 2) ≠ 1 := by decide
  have hsum : (∑ a' : (i : Fin 3) → Fin 2,
      (diagTensor u v w 2 (by decide)).entry a' *
        (if (a' 0).val = 0 then 1 else β (b0 : ZMod 2)) *
        (if (a' 1).val = 0 then 1 else γ (b1 : ZMod 2)) *
        (if (a' 2).val = 0 then 1 + (b2 : ZMod 2) + α else 1)) =
      (1 + (b2 : ZMod 2) + α) + β (b0 : ZMod 2) * γ (b1 : ZMod 2) := by
    have hdiag : ∀ s : Fin 2,
        (diagTensor u v w 2 (by decide)).entry (fun _ => s) = 1 := fun s => by
      simp [diagTensor]
    have hsplit : (∑ a' : (i : Fin 3) → Fin 2,
        (diagTensor u v w 2 (by decide)).entry a' *
          (if (a' 0).val = 0 then 1 else β (b0 : ZMod 2)) *
          (if (a' 1).val = 0 then 1 else γ (b1 : ZMod 2)) *
          (if (a' 2).val = 0 then 1 + (b2 : ZMod 2) + α else 1)) =
        ∑ s : Fin 2,
          (if s.val = 0 then 1 else β (b0 : ZMod 2)) *
          (if s.val = 0 then 1 else γ (b1 : ZMod 2)) *
          (if s.val = 0 then 1 + (b2 : ZMod 2) + α else 1) := by
      rw [Fintype.sum_eq_add (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
        (by intro h; have := congrFun h 0; exact hs0 this)]
      · rw [Fin.sum_univ_two]
        have hd0 : (diagTensor u v w 2 (by decide)).entry (fun _ => (0 : Fin 2)) = 1 :=
          hdiag 0
        have hd1 : (diagTensor u v w 2 (by decide)).entry (fun _ => (1 : Fin 2)) = 1 :=
          hdiag 1
        change ((diagTensor u v w 2 (by decide)).entry (fun _ => (0 : Fin 2)) *
            (if (0 : Fin 2).val = 0 then 1 else β (b0 : ZMod 2)) *
            (if (0 : Fin 2).val = 0 then 1 else γ (b1 : ZMod 2)) *
            (if (0 : Fin 2).val = 0 then 1 + (b2 : ZMod 2) + α else 1)) +
          ((diagTensor u v w 2 (by decide)).entry (fun _ => (1 : Fin 2)) *
            (if (1 : Fin 2).val = 0 then 1 else β (b0 : ZMod 2)) *
            (if (1 : Fin 2).val = 0 then 1 else γ (b1 : ZMod 2)) *
            (if (1 : Fin 2).val = 0 then 1 + (b2 : ZMod 2) + α else 1)) = _
        rw [hd0, hd1]
        simp
      · intro x ⟨hx0, hx1⟩
        have hnz : (diagTensor u v w 2 (by decide)).entry x = 0 := by
          simp only [diagTensor]
          rw [if_neg]
          rintro ⟨h01, h12⟩
          have hv : (x 0).val = 0 ∨ (x 0).val = 1 := by
            have := (x 0).isLt
            omega
          rcases hv with hv | hv
          · apply hx0; funext i; fin_cases i <;> apply Fin.ext <;>
              simp [← h01, ← h12, hv]
          · apply hx1; funext i; fin_cases i <;> apply Fin.ext <;>
              simp [← h01, ← h12, hv]
        rw [hnz, zero_mul, zero_mul, zero_mul]
    rw [hsplit, Fin.sum_univ_two]
    simp
  have hdnl : (diagTensor u v w 2 (by decide)).numLegs = 3 := rfl
  have hsum' : (∑ a' : (i : Fin (diagTensor u v w 2 (by decide)).numLegs) →
        Fin ((diagTensor u v w 2 (by decide)).dim i),
      (diagTensor u v w 2 (by decide)).entry a' *
        (if (a' ⟨0, by rw [hdnl]; decide⟩).val = 0 then 1 else β (b0 : ZMod 2)) *
        (if (a' ⟨1, by rw [hdnl]; decide⟩).val = 0 then 1 else γ (b1 : ZMod 2)) *
        (if (a' ⟨2, by rw [hdnl]; decide⟩).val = 0 then 1 + (b2 : ZMod 2) + α else 1)) =
      (1 + (b2 : ZMod 2) + α) + β (b0 : ZMod 2) * γ (b1 : ZMod 2) := hsum
  change (boolGatePlaced u v w a b c d).entry b' = _
  rw [hsum']
  rw [show (boolGatePlaced u v w a b c d).entry b' =
      if (b2 : ZMod 2) = Walks.boolGateVal a b c d (b0 : ZMod 2) (b1 : ZMod 2)
      then 1 else 0 from rfl]
  rw [hval]
  have h2z : ∀ u v : ZMod 2, (if u = v then (1 : ZMod 2) else 0) = 1 + u + v := by decide
  rw [h2z]
  ring

/-- The XOR-like gate (`d = 0, b = 1, c = 1`) is a local linear image of `wTensorPlaced`. -/
lemma isLocalImage_wTensor_boolGate {Y : Type*} (u v w : Y) (a : ZMod 2) :
    IsLocalImage (wTensorPlaced u v w) (boolGatePlaced u v w a 1 1 0) := by
  refine isLocalImage_threeSite_factors u v w rfl rfl (fun i => by fin_cases i <;> rfl)
    (fun j => by fin_cases j <;> rfl)
    (fun x i => if (i.val : ZMod 2) = 0 then 1 else (x.val : ZMod 2))
    (fun y j => if (j.val : ZMod 2) = 0 then 1 else (y.val : ZMod 2))
    (fun z k => if (k.val : ZMod 2) = 0 then 1 else 1 + a + (z.val : ZMod 2)) ?_
  intro b'
  have hbnl : (boolGatePlaced u v w a 1 1 0).numLegs = 3 := rfl
  let b0 : ℕ := (b' ⟨0, hbnl ▸ (by decide : 0 < 3)⟩).val
  let b1 : ℕ := (b' ⟨1, hbnl ▸ (by decide : 1 < 3)⟩).val
  let b2 : ℕ := (b' ⟨2, hbnl ▸ (by decide : 2 < 3)⟩).val
  have hw := Walks.boolean_gate_normal_form_and_w_tensor.2.1 a (b0 : ZMod 2) (b1 : ZMod 2)
    (b2 : ZMod 2)
  have hbi : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 :=
    ⟨fun f => (f 0, f 1, f 2), fun t i => match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2,
      fun f => by funext i; fin_cases i <;> rfl, fun ⟨_, _, _⟩ => rfl⟩
  have hwnl : (wTensorPlaced u v w).numLegs = 3 := rfl
  let w0 : Fin (wTensorPlaced u v w).numLegs := ⟨0, by rw [hwnl]; decide⟩
  let w1 : Fin (wTensorPlaced u v w).numLegs := ⟨1, by rw [hwnl]; decide⟩
  let w2 : Fin (wTensorPlaced u v w).numLegs := ⟨2, by rw [hwnl]; decide⟩
  let hbi : ((i : Fin (wTensorPlaced u v w).numLegs) → Fin ((wTensorPlaced u v w).dim i)) ≃
      ZMod 2 × ZMod 2 × ZMod 2 :=
    { toFun := fun f => (((f w0).val : ℕ), ((f w1).val : ℕ), ((f w2).val : ℕ))
      invFun := fun t i => match i with
        | ⟨0, _⟩ => ⟨t.1.val, ZMod.val_lt t.1⟩
        | ⟨1, _⟩ => ⟨t.2.1.val, ZMod.val_lt t.2.1⟩
        | ⟨2, _⟩ => ⟨t.2.2.val, ZMod.val_lt t.2.2⟩
        | ⟨k + 3, hk⟩ => False.elim (by rw [hwnl] at hk; omega)
      left_inv := fun f => by
        funext i
        rcases i with ⟨_ | _ | _ | k, hk⟩
        · apply Fin.ext
          change ((f w0).val : ZMod 2).val = (f w0).val
          have hv : (f w0).val < 2 := (f w0).isLt
          rcases (by omega : (f w0).val = 0 ∨ (f w0).val = 1) with h | h
          · simp [h]
          · rw [h]; decide
        · apply Fin.ext
          change ((f w1).val : ZMod 2).val = (f w1).val
          have hv : (f w1).val < 2 := (f w1).isLt
          rcases (by omega : (f w1).val = 0 ∨ (f w1).val = 1) with h | h
          · simp [h]
          · rw [h]; decide
        · apply Fin.ext
          change ((f w2).val : ZMod 2).val = (f w2).val
          have hv : (f w2).val < 2 := (f w2).isLt
          rcases (by omega : (f w2).val = 0 ∨ (f w2).val = 1) with h | h
          · simp [h]
          · rw [h]; decide
        · exact absurd hk (by rw [hwnl]; omega)
      right_inv := fun t => by
        rcases t with ⟨t0, t1, t2⟩
        have hz : ∀ z : ZMod 2, ((z.val : ℕ) : ZMod 2) = z := by decide
        ext
        · change (t0.val : ZMod 2) = t0; exact hz t0
        · change (t1.val : ZMod 2) = t1; exact hz t1
        · change (t2.val : ZMod 2) = t2; exact hz t2 }
  have heq : (∑ a' : (i : Fin (wTensorPlaced u v w).numLegs) →
        Fin ((wTensorPlaced u v w).dim i),
      (wTensorPlaced u v w).entry a' *
        (if ((a' w0).val : ZMod 2) = 0 then 1 else (b0 : ZMod 2)) *
        (if ((a' w1).val : ZMod 2) = 0 then 1 else (b1 : ZMod 2)) *
        (if ((a' w2).val : ZMod 2) = 0 then 1 else 1 + a + (b2 : ZMod 2))) =
      ∑ i : ZMod 2, ∑ j : ZMod 2, ∑ k : ZMod 2,
        Walks.wTensor i j k * (if i = 0 then 1 else (b0 : ZMod 2)) *
          (if j = 0 then 1 else (b1 : ZMod 2)) *
          (if k = 0 then 1 else 1 + a + (b2 : ZMod 2)) := by
    rw [← Fintype.sum_equiv hbi.symm _
      (fun a' : (i : Fin (wTensorPlaced u v w).numLegs) →
          Fin ((wTensorPlaced u v w).dim i) =>
        (wTensorPlaced u v w).entry a' *
          (if ((a' w0).val : ZMod 2) = 0 then 1 else (b0 : ZMod 2)) *
          (if ((a' w1).val : ZMod 2) = 0 then 1 else (b1 : ZMod 2)) *
          (if ((a' w2).val : ZMod 2) = 0 then 1 else 1 + a + (b2 : ZMod 2)))
        (fun t => rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hzv : ∀ z : ZMod 2, (z.val : ZMod 2) = z := by decide
    change Walks.wTensor (i.val : ZMod 2) (j.val : ZMod 2) (k.val : ZMod 2) *
        (if (i.val : ZMod 2) = 0 then 1 else (b0 : ZMod 2)) *
        (if (j.val : ZMod 2) = 0 then 1 else (b1 : ZMod 2)) *
        (if (k.val : ZMod 2) = 0 then 1 else 1 + a + (b2 : ZMod 2)) = _
    rw [hzv i, hzv j, hzv k]
  change (boolGatePlaced u v w a 1 1 0).entry b' = _
  rw [show (boolGatePlaced u v w a 1 1 0).entry b' =
      if (b2 : ZMod 2) = Walks.boolGateVal a 1 1 0 (b0 : ZMod 2) (b1 : ZMod 2)
      then 1 else 0 from rfl]
  rw [← hw, ← heq]

/-- Packed `r`-fold power of a 3-leg binary tensor at `(u, v, w)` as a single 3-leg tensor of
dimension `2 ^ r`. -/
def packedPow3 {Y : Type*} (S : PlacedTensor Y) (h3 : S.numLegs = 3)
    (hdim : ∀ i, S.dim i = 2) (r : ℕ) (hne : ∃ s, S.entry s ≠ 0) : PlacedTensor Y where
  numLegs := 3
  loc := fun j => S.loc ⟨j.val, by omega⟩
  dim := fun _ => 2 ^ r
  dim_pos := fun _ => Nat.two_pow_pos r
  entry := fun x =>
    ∏ m : Fin r, S.entry (fun i =>
      Fin.cast (hdim i).symm ⟨if Nat.testBit (x ⟨i.val, by omega⟩).val m.val then 1 else 0,
        by split_ifs <;> decide⟩)
  nonZero := by
    rcases hne with ⟨s, hs⟩
    refine ⟨fun j => ⟨if (s ⟨j.val, by omega⟩).val = 1 then 2 ^ r - 1 else 0, by
      have hpos := Nat.two_pow_pos r
      split_ifs <;> omega⟩, ?_⟩
    have hzmod : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    have hprod : (∏ m : Fin r, S.entry fun i =>
        Fin.cast (hdim i).symm ⟨if Nat.testBit (if (s ⟨i.val, by omega⟩).val = 1
          then 2 ^ r - 1 else 0) m.val then 1 else 0, by split_ifs <;> decide⟩) = 1 := by
      apply Finset.prod_eq_one
      intro m _
      rw [← hzmod _ hs]
      congr 1
      funext i
      apply Fin.ext
      have hi2 := hdim i
      have hsi : (s i).val < 2 := by rw [← hi2]; exact (s i).isLt
      have htest : ∀ n mv : ℕ, mv < n → Nat.testBit (2 ^ n - 1) mv = true := by
        intro n
        induction n with
        | zero => intro mv hm; omega
        | succ n ih =>
          intro mv hm
          have h2pos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
          have heq : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by rw [pow_succ']; omega
          rw [heq]
          cases mv with
          | zero => simp [Nat.testBit_zero]
          | succ mv' =>
            rw [Nat.testBit_succ]
            have hdiv : (2 * (2 ^ n - 1) + 1) / 2 = 2 ^ n - 1 := by omega
            rw [hdiv]
            exact ih mv' (by omega)
      rcases (by omega : (s i).val = 0 ∨ (s i).val = 1) with h0 | h1
      · simp [Nat.zero_testBit, h0]
      · have heq : (s ⟨i.val, by omega⟩).val = 1 := h1
        simp [heq, htest r m.val m.isLt]
    change (∏ m : Fin r, S.entry fun i => _) ≠ 0
    rw [hprod]
    decide

lemma packedPow3_numLegs {Y : Type*} (S : PlacedTensor Y) (h3 : S.numLegs = 3)
    (hdim : ∀ i, S.dim i = 2) (r : ℕ) (hne : ∃ s, S.entry s ≠ 0) :
    (packedPow3 S h3 hdim r hne).numLegs = 3 := rfl

lemma packedPow3_loc {Y : Type*} (S : PlacedTensor Y) (h3 : S.numLegs = 3)
    (hdim : ∀ i, S.dim i = 2) (r : ℕ) (hne : ∃ s, S.entry s ≠ 0) (j : Fin 3) :
    (packedPow3 S h3 hdim r hne).loc j = S.loc ⟨j.val, by omega⟩ := rfl

lemma packedPow3_dim {Y : Type*} (S : PlacedTensor Y) (h3 : S.numLegs = 3)
    (hdim : ∀ i, S.dim i = 2) (r : ℕ) (hne : ∃ s, S.entry s ≠ 0) (j : Fin 3) :
    (packedPow3 S h3 hdim r hne).dim j = 2 ^ r := rfl

lemma packedPow3_loc_fin {Y : Type*} (S : PlacedTensor Y) (h3 : S.numLegs = 3)
    (hdim : ∀ i, S.dim i = 2) (r : ℕ) (hne : ∃ s, S.entry s ≠ 0)
    (j : Fin (packedPow3 S h3 hdim r hne).numLegs) :
    (packedPow3 S h3 hdim r hne).loc j =
      S.loc ⟨j.val, by have hj := j.isLt; change j.val < 3 at hj; omega⟩ := rfl

lemma packedPow3_dim_fin {Y : Type*} (S : PlacedTensor Y) (h3 : S.numLegs = 3)
    (hdim : ∀ i, S.dim i = 2) (r : ℕ) (hne : ∃ s, S.entry s ≠ 0)
    (j : Fin (packedPow3 S h3 hdim r hne).numLegs) :
    (packedPow3 S h3 hdim r hne).dim j = 2 ^ r := rfl

/-- `tensorProd S (packedPow3 S r)` is a local linear image of `packedPow3 S (r + 1)`. -/
lemma isLocalImage_packedPow3_succ {Y : Type*} (S : PlacedTensor Y) (h3 : S.numLegs = 3)
    (hdim : ∀ i, S.dim i = 2) (r : ℕ) :
    IsLocalImage (packedPow3 S h3 hdim (r + 1) S.nonZero)
      (tensorProd S (packedPow3 S h3 hdim r S.nonZero)) := by
  classical
  let T1 := packedPow3 S h3 hdim (r + 1) S.nonZero
  let T2 := tensorProd S (packedPow3 S h3 hdim r S.nonZero)
  let V : Finset Y := Finset.univ.image (fun k : Fin 3 => S.loc ⟨k.val, by omega⟩)
  have hT1nl : T1.numLegs = 3 := rfl
  have hT2nl : T2.numLegs = 6 := by simp [T2, tensorProd, h3, packedPow3_numLegs]
  have hloc1 : ∀ i : Fin T1.numLegs, T1.loc i ∈ V := fun i =>
    Finset.mem_image.mpr ⟨⟨i.val, i.isLt⟩, Finset.mem_univ _, rfl⟩
  have hloc2 : ∀ j : Fin T2.numLegs, T2.loc j ∈ V := by
    intro j
    rcases j with ⟨jv, hjv⟩
    have hj6 : jv < 6 := by omega
    rcases Nat.lt_or_ge jv 3 with hlt | hge
    · refine Finset.mem_image.mpr ⟨⟨jv, hlt⟩, Finset.mem_univ _, ?_⟩
      have hfl : (⟨jv, hjv⟩ : Fin T2.numLegs) =
          Fin.castAdd (packedPow3 S h3 hdim r S.nonZero).numLegs ⟨jv, by omega⟩ :=
        Fin.ext rfl
      rw [hfl]
      dsimp only [T2, tensorProd]
      rw [Fin.append_left]
    · refine Finset.mem_image.mpr ⟨⟨jv - 3, by omega⟩, Finset.mem_univ _, ?_⟩
      have hfr : (⟨jv, hjv⟩ : Fin T2.numLegs) =
          Fin.natAdd S.numLegs ⟨jv - 3, by rw [packedPow3_numLegs]; omega⟩ :=
        Fin.ext (by simp [h3]; omega)
      rw [hfr]
      dsimp only [T2, tensorProd]
      rw [Fin.append_right, packedPow3_loc_fin]
  let legLo : Fin 3 → Fin T2.numLegs := fun k => ⟨k.val, by omega⟩
  let legHi : Fin 3 → Fin T2.numLegs := fun k => ⟨3 + k.val, by omega⟩
  have hlLo : ∀ k : Fin 3, T2.loc (legLo k) = S.loc ⟨k.val, by omega⟩ := fun k => by
    have hfl : legLo k =
        Fin.castAdd (packedPow3 S h3 hdim r S.nonZero).numLegs ⟨k.val, by omega⟩ :=
      Fin.ext rfl
    rw [hfl]
    dsimp only [T2, tensorProd]
    rw [Fin.append_left]
  have hlHi : ∀ k : Fin 3, T2.loc (legHi k) = S.loc ⟨k.val, by omega⟩ := fun k => by
    have hfr : legHi k =
        Fin.natAdd S.numLegs ⟨k.val, by rw [packedPow3_numLegs]; exact k.isLt⟩ :=
      Fin.ext (by simp [legHi, h3])
    rw [hfr]
    dsimp only [T2, tensorProd]
    rw [Fin.append_right, packedPow3_loc_fin]
  have hdimLo : ∀ k : Fin 3, T2.dim (legLo k) = 2 := fun k => by
    have hfl : legLo k =
        Fin.castAdd (packedPow3 S h3 hdim r S.nonZero).numLegs ⟨k.val, by omega⟩ :=
      Fin.ext rfl
    rw [hfl]
    dsimp only [T2, tensorProd]
    rw [Fin.append_left]
    exact hdim ⟨k.val, by omega⟩
  have hdimHi : ∀ k : Fin 3, T2.dim (legHi k) = 2 ^ r := fun k => by
    have hfr : legHi k =
        Fin.natAdd S.numLegs ⟨k.val, by rw [packedPow3_numLegs]; exact k.isLt⟩ :=
      Fin.ext (by simp [legHi, h3])
    rw [hfr]
    dsimp only [T2, tensorProd]
    rw [Fin.append_right, packedPow3_dim_fin]
  let M : (y : Y) →
      ((j : {j : Fin T2.numLegs // T2.loc j = y}) → Fin (T2.dim j.1)) →
      ((i : {i : Fin T1.numLegs // T1.loc i = y}) → Fin (T1.dim i.1)) → ZMod 2 :=
    fun y b a =>
      if ∀ (k : Fin 3) (hk : S.loc ⟨k.val, by omega⟩ = y),
          (a ⟨⟨k.val, k.isLt⟩, (packedPow3_loc S h3 hdim (r + 1) S.nonZero k).trans hk⟩).val /
              2 ^ r = (b ⟨legLo k, (hlLo k).trans hk⟩).val ∧
          (a ⟨⟨k.val, k.isLt⟩, (packedPow3_loc S h3 hdim (r + 1) S.nonZero k).trans hk⟩).val %
              2 ^ r = (b ⟨legHi k, (hlHi k).trans hk⟩).val
      then 1 else 0
  refine ⟨V, hloc1, hloc2, M, fun b => ?_⟩
  let a₀ : (i : Fin T1.numLegs) → Fin (T1.dim i) := fun i =>
    let k : Fin 3 := ⟨i.val, i.isLt⟩
    have hb0 : (b (legLo k)).val < 2 := (hdimLo k) ▸ (b (legLo k)).isLt
    have hb1 : (b (legHi k)).val < 2 ^ r := (hdimHi k) ▸ (b (legHi k)).isLt
    ⟨(b (legLo k)).val * 2 ^ r + (b (legHi k)).val, by
      change (b (legLo k)).val * 2 ^ r + (b (legHi k)).val < 2 ^ (r + 1)
      rw [pow_succ']
      nlinarith [Nat.two_pow_pos r]⟩
  have hprod : ∀ a : (i : Fin T1.numLegs) → Fin (T1.dim i),
      (∏ y ∈ V, M y (fun j => b j.1) (fun i => a i.1)) = if a = a₀ then 1 else 0 := by
    intro a
    by_cases ha : a = a₀
    · subst ha
      rw [if_pos rfl]
      apply Finset.prod_eq_one
      intro y _
      simp only [M]
      rw [if_pos]
      intro k _
      have hb1 : (b (legHi k)).val < 2 ^ r := (hdimHi k) ▸ (b (legHi k)).isLt
      have ha_val : (a₀ ⟨k.val, k.isLt⟩).val =
          (b (legLo k)).val * 2 ^ r + (b (legHi k)).val := rfl
      rw [ha_val]
      constructor
      · rw [add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r),
          Nat.div_eq_of_lt hb1, zero_add]
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb1]
    · rw [if_neg ha]
      have hex : ∃ y ∈ V, M y (fun j => b j.1) (fun i => a i.1) = 0 := by
        by_contra hne
        push Not at hne
        apply ha
        funext i
        let k : Fin 3 := ⟨i.val, i.isLt⟩
        have hy := hne (S.loc ⟨k.val, by omega⟩)
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        simp only [M] at hy
        split_ifs at hy with hc
        · have hck := hc k rfl
          have hdm := Nat.div_add_mod (a i).val (2 ^ r)
          apply Fin.ext
          change (a i).val = (b (legLo k)).val * 2 ^ r + (b (legHi k)).val
          have hd : (a i).val / 2 ^ r = (b (legLo k)).val := hck.1
          have hm : (a i).val % 2 ^ r = (b (legHi k)).val := hck.2
          rw [hd, hm] at hdm
          linarith
        · contradiction
      rcases hex with ⟨y, hy, hy0⟩
      exact Finset.prod_eq_zero hy hy0
  have hsum_eq : (∑ a : (i : Fin T1.numLegs) → Fin (T1.dim i),
      T1.entry a * ∏ y ∈ V, M y (fun j => b j.val) (fun i => a i.val)) = T1.entry a₀ := by
    rw [Finset.sum_eq_single a₀]
    · have hp := hprod a₀
      rw [if_pos rfl] at hp
      change T1.entry a₀ * (∏ y ∈ V, M y (fun j => b j.1) (fun i => a₀ i.1)) = T1.entry a₀
      rw [hp, mul_one]
    · intro a _ hne
      have hp := hprod a
      rw [if_neg hne] at hp
      change T1.entry a * (∏ y ∈ V, M y (fun j => b j.1) (fun i => a i.1)) = 0
      rw [hp, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ a₀) hmem
  change T2.entry b = ∑ a : (i : Fin T1.numLegs) → Fin (T1.dim i),
    T1.entry a * ∏ y ∈ V, M y (fun j => b j.val) (fun i => a i.val)
  rw [hsum_eq]
  have hT2 : T2.entry b =
      S.entry (fun i => ⟨(b (Fin.castAdd (packedPow3 S h3 hdim r S.nonZero).numLegs i)).val, by
        have hi := (b (Fin.castAdd (packedPow3 S h3 hdim r S.nonZero).numLegs i)).isLt
        have hdl : T2.dim (Fin.castAdd (packedPow3 S h3 hdim r S.nonZero).numLegs i) = S.dim i := by
          dsimp only [T2, tensorProd]; rw [Fin.append_left]
        exact hdl ▸ hi⟩) *
      (packedPow3 S h3 hdim r S.nonZero).entry (fun j =>
        ⟨(b (Fin.natAdd S.numLegs j)).val, by
          have hj := (b (Fin.natAdd S.numLegs j)).isLt
          have hdr : T2.dim (Fin.natAdd S.numLegs j) =
              (packedPow3 S h3 hdim r S.nonZero).dim j := by
            dsimp only [T2, tensorProd]; rw [Fin.append_right]
          exact hdr ▸ hj⟩) := rfl
  rw [hT2]
  change (S.entry _ * ∏ m : Fin r, _) =
    ∏ m : Fin (r + 1), S.entry (fun i => Fin.cast (hdim i).symm
      ⟨if Nat.testBit (a₀ ⟨i.val, by omega⟩).val m.val then 1 else 0,
        by split_ifs <;> decide⟩)
  rw [Fin.prod_univ_castSucc]
  conv_rhs => rw [mul_comm]
  congr 1
  · congr 1; funext i; apply Fin.ext
    have hlo_eq : (b (Fin.castAdd (packedPow3 S h3 hdim r S.nonZero).numLegs i)).val =
        (b (legLo ⟨i.val, by omega⟩)).val :=
      congrArg (fun k => (b k).val) (Fin.ext rfl)
    have hdiv : (a₀ ⟨i.val, by omega⟩).val / 2 ^ r = (b (legLo ⟨i.val, by omega⟩)).val := by
      have hb1 : (b (legHi ⟨i.val, by omega⟩)).val < 2 ^ r :=
        (hdimHi ⟨i.val, by omega⟩) ▸ (b (legHi ⟨i.val, by omega⟩)).isLt
      change ((b (legLo ⟨i.val, by omega⟩)).val * 2 ^ r +
        (b (legHi ⟨i.val, by omega⟩)).val) / 2 ^ r = _
      rw [add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r),
        Nat.div_eq_of_lt hb1, zero_add]
    have hb0 : (b (legLo ⟨i.val, by omega⟩)).val < 2 :=
      (hdimLo ⟨i.val, by omega⟩) ▸ (b (legLo ⟨i.val, by omega⟩)).isLt
    have htb : Nat.testBit (a₀ ⟨i.val, by omega⟩).val r =
        decide ((b (legLo ⟨i.val, by omega⟩)).val = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, Nat.mod_eq_of_lt hb0]
    simp only [Fin.val_last, Fin.val_cast, htb]
    rw [hlo_eq]
    split_ifs with h1
    · exact of_decide_eq_true h1
    · have hne1 : (b (legLo ⟨i.val, by omega⟩)).val ≠ 1 := fun h => h1 (decide_eq_true h)
      have : (b (legLo ⟨i.val, by omega⟩)).val = 0 := by omega
      exact this
  · apply Finset.prod_congr rfl
    intro m _
    congr 1; funext i; apply Fin.ext
    have hi3 : i.val < 3 := Nat.lt_of_lt_of_eq i.isLt h3
    let iP : Fin (packedPow3 S h3 hdim r S.nonZero).numLegs :=
      ⟨i.val, Nat.lt_of_lt_of_eq hi3 (packedPow3_numLegs S h3 hdim r S.nonZero).symm⟩
    have hhi_eq' : (b (Fin.natAdd S.numLegs iP)).val =
        (b (legHi ⟨i.val, hi3⟩)).val :=
      congrArg (fun k => (b k).val) (Fin.ext (congrArg (· + i.val) h3))
    have hmod : (a₀ ⟨i.val, hi3⟩).val % 2 ^ r = (b (legHi ⟨i.val, hi3⟩)).val := by
      have hb1 : (b (legHi ⟨i.val, hi3⟩)).val < 2 ^ r :=
        (hdimHi ⟨i.val, hi3⟩) ▸ (b (legHi ⟨i.val, hi3⟩)).isLt
      change ((b (legLo ⟨i.val, hi3⟩)).val * 2 ^ r +
        (b (legHi ⟨i.val, hi3⟩)).val) % 2 ^ r = _
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb1]
    have htb : Nat.testBit (a₀ ⟨i.val, hi3⟩).val m.val =
        Nat.testBit (b (legHi ⟨i.val, hi3⟩)).val m.val := by
      rw [← hmod, Nat.testBit_mod_two_pow]
      simp [m.isLt]
    change (if Nat.testBit (b (Fin.natAdd S.numLegs iP)).val m.val then 1 else 0) =
      if Nat.testBit (a₀ ⟨i.val, hi3⟩).val m.castSucc.val then 1 else 0
    rw [Fin.val_castSucc, hhi_eq', htb]

/-- Price of `tensorPow S r` is bounded above by `T.price (packedPow3 S ... r ...)`. -/
lemma price_tensorPow_le_packedPow3 (T : TestSpace) (S : PlacedTensor T.Carrier)
    (h3 : S.numLegs = 3) (hdim : ∀ i, S.dim i = 2) (r : ℕ) :
    T.price (tensorPow S r) ≤ T.price (packedPow3 S h3 hdim r S.nonZero) := by
  induction r with
  | zero =>
    simp only [tensorPow, T.price_scalarOne]
    exact T.price_nonneg _
  | succ r ih =>
    have hle := T.price_localImage _ _ (isLocalImage_packedPow3_succ S h3 hdim r)
    rw [T.price_tensorProd] at hle
    simp only [tensorPow, T.price_tensorProd]
    linarith

/-- Any `base-B` digit expansion with all digits `< B` is `< B ^ l`. -/
lemma digit_sum_lt_pow (B : ℕ) : ∀ (l : ℕ) (d : Fin l → ℕ), (∀ i, d i < B) →
    ∑ i : Fin l, d i * B ^ (i : ℕ) < B ^ l := by
  intro l
  induction l with
  | zero => intro d _; simp
  | succ l ih =>
    intro d hd
    rw [Fin.sum_univ_succ, pow_succ']
    have h0 : d 0 < B := hd 0
    have hr := ih (fun j => d j.succ) (fun j => hd j.succ)
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) h0
    have e : ∑ i : Fin l, d i.succ * B ^ ((i.succ : ℕ)) =
        B * ∑ i : Fin l, d i.succ * B ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [pow_succ']
      ring
    simp only [Fin.val_zero, pow_zero, mul_one]
    rw [e]
    nlinarith

/-- Perimeter of three sites `(u, v, w)` in a `TestSpace`. -/
noncomputable def triPerim (T : TestSpace) (u v w : T.Carrier) : ℝ :=
  letI := T.cat0.toPseudoMetricSpace
  dist u v + dist v w + dist w u

private lemma three_mul_add_five_le_two_pow (K : ℕ) (hK : 5 ≤ K) : 3 * K + 5 ≤ 2 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk32 : 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    rw [pow_succ']
    omega

private lemma behrend_wire_image {Y : Type*} (u v w : Y) (l n b' r : ℕ)
    (S : Finset (Fin l → Fin l)) (hr2_le : 2 ^ r ≤ n * S.card) (h3n_le : 3 * n ≤ 2 ^ b')
    (hd_lt : ∀ x ∈ S, Walks.digitVecToNat l x < n)
    (hno3ap : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      Walks.digitVecToNat l x + Walks.digitVecToNat l z = 2 * Walks.digitVecToNat l y →
      x = y ∧ y = z) :
    IsLocalImage
      (tensorProd (wireTensor u v b') (tensorProd (wireTensor v w b') (wireTensor w u b')))
      (diagTensor u v w (2 ^ r) (Nat.two_pow_pos r)) := by
  classical
  let W := tensorProd (wireTensor u v b') (tensorProd (wireTensor v w b') (wireTensor w u b'))
  let D := diagTensor u v w (2 ^ r) (Nat.two_pow_pos r)
  have hcard_eq : Fintype.card (Fin n × S) = n * S.card := by simp
  let tripleCode : Fin (2 ^ r) → Fin n × S := fun a =>
    (Fintype.equivFin (Fin n × S)).symm (Fin.castLE (hr2_le.trans hcard_eq.symm.le) a)
  have htc_inj : Function.Injective tripleCode := by
    intro a₁ a₂ h
    have h1 := (Fintype.equivFin (Fin n × S)).symm.injective h
    exact Fin.ext (by simpa [Fin.ext_iff] using h1)
  let dVal : Fin (2 ^ r) → ℕ := fun a => Walks.digitVecToNat l (tripleCode a).2.1
  have hdVal_lt : ∀ a : Fin (2 ^ r), dVal a < n := fun a =>
    hd_lt _ (tripleCode a).2.2
  have hWnl : W.numLegs = 6 := rfl
  refine ⟨{u, v, w}, ?_, ?_, ?_⟩
  · intro i
    rcases i with ⟨iv, hiv⟩
    have hiv6 : iv < 6 := hWnl ▸ hiv
    rcases iv with _ | _ | _ | _ | _ | _ | k <;>
      simp [tensorProd, wireTensor, Fin.append, Fin.addCases] ; try omega
  · intro j
    fin_cases j <;> simp [diagTensor]
  · have hdimW : ∀ i : Fin W.numLegs, W.dim i = 2 ^ b' := by
      intro i
      rcases i with ⟨iv, hiv⟩
      have hiv6 : iv < 6 := hWnl ▸ hiv
      rcases iv with _ | _ | _ | _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    let i0 : Fin W.numLegs := ⟨0, by rw [hWnl]; decide⟩
    let i1 : Fin W.numLegs := ⟨1, by rw [hWnl]; decide⟩
    let i2 : Fin W.numLegs := ⟨2, by rw [hWnl]; decide⟩
    let i3 : Fin W.numLegs := ⟨3, by rw [hWnl]; decide⟩
    let i4 : Fin W.numLegs := ⟨4, by rw [hWnl]; decide⟩
    let i5 : Fin W.numLegs := ⟨5, by rw [hWnl]; decide⟩
    have hl0 : W.loc i0 = u := rfl
    have hl1 : W.loc i1 = v := rfl
    have hl2 : W.loc i2 = v := rfl
    have hl3 : W.loc i3 = w := rfl
    have hl4 : W.loc i4 = w := rfl
    have hl5 : W.loc i5 = u := rfl
    have hDnl : D.numLegs = 3 := rfl
    let j0 : Fin D.numLegs := ⟨0, Nat.lt_of_lt_of_eq (by decide) hDnl.symm⟩
    let j1 : Fin D.numLegs := ⟨1, Nat.lt_of_lt_of_eq (by decide) hDnl.symm⟩
    let j2 : Fin D.numLegs := ⟨2, Nat.lt_of_lt_of_eq (by decide) hDnl.symm⟩
    have hDl0 : D.loc j0 = u := rfl
    have hDl1 : D.loc j1 = v := rfl
    have hDl2 : D.loc j2 = w := rfl
    let M : (y : Y) →
        ((j : {j : Fin D.numLegs // D.loc j = y}) → Fin (D.dim j.1)) →
        ((i : {i : Fin W.numLegs // W.loc i = y}) → Fin (W.dim i.1)) → ZMod 2 :=
      fun y b a =>
        if (∀ hu : u = y,
              (a ⟨i0, hl0.trans hu⟩).val = (tripleCode (b ⟨j0, hDl0.trans hu⟩)).1.val ∧
              (a ⟨i5, hl5.trans hu⟩).val =
                (tripleCode (b ⟨j0, hDl0.trans hu⟩)).1.val + 2 * dVal (b ⟨j0, hDl0.trans hu⟩)) ∧
           (∀ hv : v = y,
              (a ⟨i1, hl1.trans hv⟩).val = (tripleCode (b ⟨j1, hDl1.trans hv⟩)).1.val ∧
              (a ⟨i2, hl2.trans hv⟩).val =
                (tripleCode (b ⟨j1, hDl1.trans hv⟩)).1.val + dVal (b ⟨j1, hDl1.trans hv⟩)) ∧
           (∀ hw : w = y,
              (a ⟨i3, hl3.trans hw⟩).val =
                (tripleCode (b ⟨j2, hDl2.trans hw⟩)).1.val + dVal (b ⟨j2, hDl2.trans hw⟩) ∧
              (a ⟨i4, hl4.trans hw⟩).val =
                (tripleCode (b ⟨j2, hDl2.trans hw⟩)).1.val + 2 * dVal (b ⟨j2, hDl2.trans hw⟩))
        then 1 else 0
    refine ⟨M, fun b => ?_⟩
    let b0 : Fin (2 ^ r) := b j0
    let b1 : Fin (2 ^ r) := b j1
    let b2 : Fin (2 ^ r) := b j2
    have hb0_eq : b j0 = b0 := rfl
    have hb1_eq : b j1 = b1 := rfl
    have hb2_eq : b j2 = b2 := rfl
    have hD_ent : D.entry b = if b0.val = b1.val ∧ b1.val = b2.val then 1 else 0 :=
      diagTensor_entry u v w (2 ^ r) (Nat.two_pow_pos r) (fun i => b ⟨i.val, i.isLt⟩)
    by_cases hb : b0 = b1 ∧ b1 = b2
    · rcases hb with ⟨hb01, hb12⟩
      let c := b0
      have hc1 : b1 = c := hb01.symm
      have hc2 : b2 = c := hb12.symm.trans hb01.symm
      let ic := (tripleCode c).1.val
      let dc := dVal c
      have hic : ic < n := (tripleCode c).1.isLt
      have hdc : dc < n := hdVal_lt c
      have hlt0 : ic < 2 ^ b' := by omega
      have hlt1 : ic + dc < 2 ^ b' := by omega
      have hlt2 : ic + 2 * dc < 2 ^ b' := by omega
      let a₀ : (i : Fin W.numLegs) → Fin (W.dim i)
        | ⟨0, _⟩ => ⟨ic, hlt0⟩
        | ⟨1, _⟩ => ⟨ic, hlt0⟩
        | ⟨2, _⟩ => ⟨ic + dc, hlt1⟩
        | ⟨3, _⟩ => ⟨ic + dc, hlt1⟩
        | ⟨4, _⟩ => ⟨ic + 2 * dc, hlt2⟩
        | ⟨5, _⟩ => ⟨ic + 2 * dc, hlt2⟩
        | ⟨k + 6, hk⟩ => False.elim (by omega)
      have hWa₀ : W.entry a₀ = 1 := by
        change (if (a₀ i0).val = (a₀ i1).val then 1 else 0) *
          ((if (a₀ i2).val = (a₀ i3).val then 1 else 0) *
           (if (a₀ i4).val = (a₀ i5).val then 1 else 0)) = 1
        have e01 : (a₀ i0).val = (a₀ i1).val := rfl
        have e23 : (a₀ i2).val = (a₀ i3).val := rfl
        have e45 : (a₀ i4).val = (a₀ i5).val := rfl
        simp [e01, e23, e45]
      have hprod : ∀ a : (i : Fin W.numLegs) → Fin (W.dim i),
          (∏ y ∈ ({u, v, w} : Finset Y),
            M y (fun j => b j.1) (fun i => a i.1)) = if a = a₀ then 1 else 0 := by
        intro a
        by_cases ha : a = a₀
        · subst ha
          rw [if_pos rfl]
          apply Finset.prod_eq_one
          intro y _
          dsimp only [M]
          rw [if_pos]
          refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
          · exact ⟨rfl, rfl⟩
          · rw [hb1_eq, hc1]
            exact ⟨rfl, rfl⟩
          · rw [hb2_eq, hc2]
            exact ⟨rfl, rfl⟩
        · rw [if_neg ha]
          have hex : ∃ y ∈ ({u, v, w} : Finset Y),
              M y (fun j => b j.1) (fun i => a i.1) = 0 := by
            by_contra hne
            push Not at hne
            apply ha
            funext i
            have hu := hne u (by simp)
            have hv := hne v (by simp)
            have hw := hne w (by simp)
            dsimp only [M] at hu hv hw
            split_ifs at hu with hcu
            · split_ifs at hv with hcv
              · split_ifs at hw with hcw
                · have h0 := (hcu.1 rfl).1
                  have h5 := (hcu.1 rfl).2
                  have h1 := (hcv.2.1 rfl).1
                  have h2 := (hcv.2.1 rfl).2
                  have h3 := (hcw.2.2 rfl).1
                  have h4 := (hcw.2.2 rfl).2
                  rw [hb0_eq] at h0 h5
                  rw [hb1_eq, hc1] at h1 h2
                  rw [hb2_eq, hc2] at h3 h4
                  rcases i with ⟨iv, hiv⟩
                  have hiv6 : iv < 6 := hWnl ▸ hiv
                  apply Fin.ext
                  rcases iv with _ | _ | _ | _ | _ | _ | k
                  · exact h0
                  · exact h1
                  · exact h2
                  · exact h3
                  · exact h4
                  · exact h5
                  · omega
                · contradiction
              · contradiction
            · contradiction
          rcases hex with ⟨y, hy, hy0⟩
          exact Finset.prod_eq_zero hy hy0
      have hsum_eq : (∑ a : (i : Fin W.numLegs) → Fin (W.dim i),
          W.entry a * ∏ y ∈ ({u, v, w} : Finset Y),
            M y (fun j => b j.1) (fun i => a i.1)) = 1 := by
        rw [Finset.sum_eq_single a₀]
        · rw [hWa₀, hprod a₀, if_pos rfl, mul_one]
        · intro a _ hne
          rw [hprod a, if_neg hne, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ a₀) hmem
      rw [hD_ent, if_pos ⟨congrArg Fin.val hb01, congrArg Fin.val hb12⟩]
      exact hsum_eq.symm
    · have hD0 : D.entry b = 0 := by
        rw [hD_ent, if_neg]
        rintro ⟨h01, h12⟩
        exact hb ⟨Fin.ext h01, Fin.ext h12⟩
      rw [hD0]
      symm
      apply Finset.sum_eq_zero
      intro a _
      by_contra hnz
      have hW1 : W.entry a ≠ 0 := fun h => hnz (mul_eq_zero.mpr (Or.inl h))
      have hP1 : (∏ y ∈ ({u, v, w} : Finset Y),
          M y (fun j => b j.1) (fun i => a i.1)) ≠ 0 :=
        fun h => hnz (mul_eq_zero.mpr (Or.inr h))
      have hwires : (a i0).val = (a i1).val ∧ (a i2).val = (a i3).val ∧
          (a i4).val = (a i5).val := by
        have hWe : W.entry a =
            (if (a i0).val = (a i1).val then (1 : ZMod 2) else 0) *
            ((if (a i2).val = (a i3).val then 1 else 0) *
             (if (a i4).val = (a i5).val then 1 else 0)) := rfl
        rw [hWe] at hW1
        by_cases hw0 : (a i0).val = (a i1).val <;>
          by_cases hw1 : (a i2).val = (a i3).val <;>
          by_cases hw2 : (a i4).val = (a i5).val <;>
          simp [hw0, hw1, hw2] at hW1
        exact ⟨hw0, hw1, hw2⟩
      have hM : ∀ y ∈ ({u, v, w} : Finset Y),
          M y (fun j => b j.1) (fun i => a i.1) ≠ 0 := by
        intro y hy hy0
        exact hP1 (Finset.prod_eq_zero hy hy0)
      have hu := hM u (by simp)
      have hv := hM v (by simp)
      have hw := hM w (by simp)
      dsimp only [M] at hu hv hw
      split_ifs at hu with hcu
      · split_ifs at hv with hcv
        · split_ifs at hw with hcw
          · have h0 := (hcu.1 rfl).1
            have h5 := (hcu.1 rfl).2
            have h1 := (hcv.2.1 rfl).1
            have h2 := (hcv.2.1 rfl).2
            have h3 := (hcw.2.2 rfl).1
            have h4 := (hcw.2.2 rfl).2
            rw [hb0_eq] at h0 h5
            rw [hb1_eq] at h1 h2
            rw [hb2_eq] at h3 h4
            have hap : dVal b1 + dVal b2 = 2 * dVal b0 := by omega
            have hs3 := hno3ap (tripleCode b1).2.1 (tripleCode b1).2.2
              (tripleCode b0).2.1 (tripleCode b0).2.2
              (tripleCode b2).2.1 (tripleCode b2).2.2 hap
            have hd01 : dVal b1 = dVal b0 := by simp only [dVal, hs3.1]
            have hd02 : dVal b2 = dVal b0 := by simp only [dVal, hs3.2]
            have hi01 : (tripleCode b0).1 = (tripleCode b1).1 := Fin.ext (by omega)
            have hi12 : (tripleCode b1).1 = (tripleCode b2).1 := Fin.ext (by omega)
            have hb01 : b0 = b1 := htc_inj (Prod.ext hi01 (Subtype.ext hs3.1.symm))
            have hb12 : b1 = b2 :=
              htc_inj (Prod.ext hi12 (Subtype.ext (hs3.1.trans hs3.2)))
            exact hb ⟨hb01, hb12⟩
          · contradiction
        · contradiction
      · contradiction

/-- Behrend sphere wire factorization: for `K ≥ 5`, `l = 2^K`, `n = (2l)^l`, `r = ⌊log₂(n|S|)⌋`,
`b' = ⌈log₂(3n)⌉`, `diagTensor u v w (2^r)` has price `≤ b' * perim` with `b'/r ≤ 1/2 + 1/K`. -/
lemma behrend_diag_wire_bound (T : TestSpace) (u v w : T.Carrier) (K : ℕ) (hK : 5 ≤ K) :
    let l := 2 ^ K
    let n := (2 * l) ^ l
    ∃ S : Finset (Fin l → Fin l),
      let r := Nat.log 2 (n * S.card)
      let b' := Nat.clog 2 (3 * n)
      K * l ≤ r ∧ (b' : ℝ) / (r : ℝ) ≤ 1 / 2 + 1 / (K : ℝ) ∧
      T.price (diagTensor u v w (2 ^ r) (Nat.two_pow_pos r)) ≤
        (b' : ℝ) * triPerim T u v w := by
  classical
  intro l n
  have hl : 1 ≤ l := Nat.one_le_pow K 2 (by decide)
  rcases Walks.behrend_sphere_no_3ap_and_card hl with ⟨hinj, hno3ap, s, _, hcard⟩
  let S := Walks.behrendClass l s
  let r := Nat.log 2 (n * S.card)
  let b' := Nat.clog 2 (3 * n)
  have hl32 : 32 ≤ l := Nat.pow_le_pow_right (by decide : 0 < 2) hK
  have hKl_bound : 3 * K + 5 ≤ l := three_mul_add_five_le_two_pow K hK
  have hn_eq : n = 2 ^ (l + K * l) := by
    change (2 * 2 ^ K) ^ l = 2 ^ (l + K * l)
    rw [mul_pow, ← pow_mul, ← pow_add]
  have hSpos : 0 < S.card := by
    by_contra h0
    have hcard0 : S.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hcard0, mul_zero] at hcard
    have : 0 < l ^ l := Nat.pow_pos (a := l) (n := l) (by omega)
    omega
  have hl3p1 : l ^ 3 + 1 ≤ 2 ^ (3 * K + 1) := by
    have : l ^ 3 = 2 ^ (3 * K) := by change (2 ^ K) ^ 3 = 2 ^ (3 * K); rw [← pow_mul]; ring_nf
    rw [this, pow_succ']
    have : 1 ≤ 2 ^ (3 * K) := Nat.one_le_pow _ _ (by decide)
    omega
  have hprod_ge : 2 ^ (l + 2 * K * l - (3 * K + 1)) ≤ n * S.card := by
    have hle1 : 2 ^ (l + 2 * K * l - (3 * K + 1)) * (l ^ 3 + 1) ≤ 2 ^ (l + 2 * K * l) := by
      calc 2 ^ (l + 2 * K * l - (3 * K + 1)) * (l ^ 3 + 1)
          ≤ 2 ^ (l + 2 * K * l - (3 * K + 1)) * 2 ^ (3 * K + 1) :=
            Nat.mul_le_mul_left _ hl3p1
        _ = 2 ^ (l + 2 * K * l) := by
            rw [← pow_add]; congr 1; omega
    have hle2 : 2 ^ (l + 2 * K * l) = n * l ^ l := by
      rw [hn_eq]
      have hl_pow : l ^ l = 2 ^ (K * l) := by
        change (2 ^ K) ^ l = 2 ^ (K * l); rw [← pow_mul]
      rw [hl_pow, ← pow_add]
      congr 1; ring
    have hle3 : n * l ^ l ≤ (n * S.card) * (l ^ 3 + 1) := by
      calc n * l ^ l ≤ n * ((l ^ 3 + 1) * S.card) := Nat.mul_le_mul_left n hcard
        _ = (n * S.card) * (l ^ 3 + 1) := by ring
    exact Nat.le_of_mul_le_mul_right (hle1.trans (hle2 ▸ hle3)) (by omega)
  have hr_ge : l + 2 * K * l - (3 * K + 1) ≤ r :=
    Nat.le_log_of_pow_le (by decide) hprod_ge
  have hKl_le_r : K * l ≤ r := by
    have h2Kl : 2 * K * l = K * l + K * l := by ring
    have hsum : K * l + (3 * K + 1) ≤ l + (K * l + K * l) := by
      linarith [hKl_bound, Nat.zero_le (K * l)]
    rw [← h2Kl] at hsum
    omega
  have hr1 : 1 ≤ r := by nlinarith
  have hb'_le : b' ≤ l + K * l + 2 := by
    apply Nat.clog_le_of_le_pow
    have h3n : 3 * n < 2 ^ (l + K * l + 2) := by
      rw [hn_eq, show 2 ^ (l + K * l + 2) = 2 ^ (l + K * l) * 4 by rw [pow_add]; norm_num]
      have : 0 < 2 ^ (l + K * l) := Nat.two_pow_pos _
      omega
    exact h3n.le
  have hbr_ratio : (b' : ℝ) / (r : ℝ) ≤ 1 / 2 + 1 / (K : ℝ) := by
    have hKpos : (0 : ℝ) < K := by positivity
    have hlpos : (0 : ℝ) < l := by positivity
    have hrpos : (0 : ℝ) < r := by positivity
    have hKl_r : (K : ℝ) * l ≤ r := by exact_mod_cast hKl_le_r
    have h2b_le : (2 * b' : ℝ) ≤ r + 2 * l := by
      let kl := K * l
      have h2kl : 2 * K * l = 2 * kl := by ring
      have hr' : l + 2 * kl - (3 * K + 1) ≤ r := h2kl ▸ hr_ge
      have hb' : b' ≤ l + kl + 2 := hb'_le
      have : 2 * b' ≤ r + 2 * l := by omega
      exact_mod_cast this
    rw [div_le_iff₀ hrpos]
    calc (b' : ℝ) ≤ (r + 2 * l) / 2 := by linarith
      _ = 1 / 2 * r + l := by ring
      _ ≤ 1 / 2 * r + r / K := by
        gcongr
        rw [le_div_iff₀ hKpos]
        linarith
      _ = (1 / 2 + 1 / K) * r := by ring
  refine ⟨S, hKl_le_r, hbr_ratio, ?_⟩
  let W := tensorProd (wireTensor u v b') (tensorProd (wireTensor v w b') (wireTensor w u b'))
  have hW_price : T.price W ≤ (b' : ℝ) * triPerim T u v w := by
    simp only [W, T.price_tensorProd, triPerim]
    have h1 := price_wireTensor_le T u v b'
    have h2 := price_wireTensor_le T v w b'
    have h3 := price_wireTensor_le T w u b'
    linarith
  have hr2_le : 2 ^ r ≤ n * S.card := Nat.pow_log_le_self 2 (by positivity)
  have h3n_le : 3 * n ≤ 2 ^ b' := Nat.le_pow_clog (by decide) (3 * n)
  have himg : IsLocalImage W (diagTensor u v w (2 ^ r) (Nat.two_pow_pos r)) :=
    behrend_wire_image u v w l n b' r S hr2_le h3n_le
      (fun x _ => digit_sum_lt_pow (2 * l) l (fun i => (x i).val)
        (fun i => by have := (x i).isLt; omega))
      (fun x hx y hy z hz => hno3ap s x hx y hy z hz)
  exact (T.price_localImage W _ himg).trans hW_price

/-- Bitset of an integer `< 2 ^ r` in `Fin r`. -/
def bitSet (r : ℕ) (x : Fin (2 ^ r)) : Finset (Fin r) :=
  Finset.univ.filter (fun m => Nat.testBit x.val m.val)

lemma bitSet_bijective (r : ℕ) : Function.Bijective (bitSet r) := by
  have hinj : Function.Injective (bitSet r) := by
    intro x y hxy
    have hsum : ∀ (k : ℕ) (z : ℕ), z < 2 ^ k →
        ∑ m : Fin k, (if Nat.testBit z m.val then 2 ^ m.val else 0) = z := by
      intro k
      induction k with
      | zero => intro z hz; simp at hz; simp [hz]
      | succ k ih =>
        intro z hz
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, Fin.val_succ]
        have he : ∑ m : Fin k, (if Nat.testBit z (m.val + 1) then 2 ^ (m.val + 1) else 0) =
            2 * ∑ m : Fin k, (if Nat.testBit (z / 2) m.val then 2 ^ m.val else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Nat.testBit_succ]
          split_ifs <;> simp [pow_succ']
        rw [he, ih (z / 2) (by rw [pow_succ'] at hz; exact Nat.div_lt_of_lt_mul (by linarith))]
        have htb0 : Nat.testBit z 0 = decide (z % 2 = 1) := Nat.testBit_zero z
        rw [htb0]
        have := Nat.div_add_mod z 2
        rcases Nat.mod_two_eq_zero_or_one z with hm | hm
        · simp [hm]; omega
        · simp [hm]; omega
    have hx := hsum r x.val x.isLt
    have hy := hsum r y.val y.isLt
    have hf : ∀ z : Fin (2 ^ r),
        (∑ m : Fin r, if Nat.testBit z.val m.val then 2 ^ m.val else 0) =
          ∑ m ∈ bitSet r z, 2 ^ m.val := fun z => by
      rw [← Finset.sum_filter]; rfl
    apply Fin.ext
    rw [← hx, ← hy, hf x, hf y, hxy]
  exact (Fintype.bijective_iff_injective_and_card (bitSet r)).mpr ⟨hinj, by simp⟩

/-- Bijection between `Fin (2 ^ r)` and `Finset (Fin r)`. -/
noncomputable def finToFinset (r : ℕ) : Fin (2 ^ r) ≃ Finset (Fin r) :=
  Equiv.ofBijective (bitSet r) (bitSet_bijective r)

lemma finToFinset_apply (r : ℕ) (x : Fin (2 ^ r)) : finToFinset r x = bitSet r x := rfl

/-- Degree-layer `(p, q)` tensor appearing in the `r`-fold `W`-tensor expansion (`walks.md` §1). -/
noncomputable def wLayerTensor {Y : Type*} (u v w : Y) (r p q : ℕ) (hpq : p + q ≤ r) :
    PlacedTensor Y where
  numLegs := 3
  loc := ![u, v, w]
  dim := fun _ => 2 ^ r
  dim_pos := fun _ => Nat.two_pow_pos r
  entry := fun x =>
    ∑ S : Fin (2 ^ r),
      (if (bitSet r (x 0)).card = p ∧ bitSet r (x 0) ⊆ bitSet r S then 1 else 0) *
      (if (bitSet r (x 1)).card = q ∧ bitSet r (x 1) ⊆ bitSet r S then 1 else 0) *
      (if (bitSet r (x 2)).card = r - p - q ∧ bitSet r (x 2) ⊆ bitSet r S then 1 else 0)
  nonZero := by
    classical
    have hsplit : ∃ A B C : Finset (Fin r),
        A.card = p ∧ B.card = q ∧ C.card = r - p - q ∧
        Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Finset.univ := by
      have hAp : p ≤ (Finset.univ : Finset (Fin r)).card := by simp; omega
      rcases Finset.exists_subset_card_eq hAp with ⟨A, _, hAc⟩
      have hBq : q ≤ (Finset.univ \ A).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A),
          Finset.card_univ, Fintype.card_fin, hAc]
        omega
      rcases Finset.exists_subset_card_eq hBq with ⟨B, hBA, hBc⟩
      let C := (Finset.univ \ A) \ B
      have hAB : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB =>
        (Finset.mem_sdiff.mp (hBA hzB)).2 hzA
      have hAC : Disjoint A C := Finset.disjoint_left.mpr fun z hzA hzC =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzC).1).2 hzA
      have hBC : Disjoint B C := Finset.disjoint_left.mpr fun z hzB hzC =>
        (Finset.mem_sdiff.mp hzC).2 hzB
      have hCc : C.card = r - p - q := by
        rw [Finset.card_sdiff_of_subset hBA,
          Finset.card_sdiff_of_subset (Finset.subset_univ A),
          Finset.card_univ, Fintype.card_fin, hAc, hBc]
      have huniv : A ∪ B ∪ C = Finset.univ := by
        ext z
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, C]
        tauto
      exact ⟨A, B, C, hAc, hBc, hCc, hAB, hAC, hBC, huniv⟩
    rcases hsplit with ⟨A, B, C, hAc, hBc, hCc, _, _, _, huniv⟩
    let e := finToFinset r
    let x0 := e.symm A
    let x1 := e.symm B
    let x2 := e.symm C
    let sU := e.symm Finset.univ
    have he0 : bitSet r x0 = A := e.apply_symm_apply A
    have he1 : bitSet r x1 = B := e.apply_symm_apply B
    have he2 : bitSet r x2 = C := e.apply_symm_apply C
    refine ⟨![x0, x1, x2], ?_⟩
    have huniq : ∀ S : Fin (2 ^ r),
        (if (bitSet r x0).card = p ∧ bitSet r x0 ⊆ bitSet r S then (1 : ZMod 2) else 0) *
        (if (bitSet r x1).card = q ∧ bitSet r x1 ⊆ bitSet r S then 1 else 0) *
        (if (bitSet r x2).card = r - p - q ∧ bitSet r x2 ⊆ bitSet r S then 1 else 0) =
        if S = sU then 1 else 0 := by
      intro S
      rw [he0, he1, he2, hAc, hBc, hCc]
      by_cases hS : S = sU
      · subst hS
        have heU : bitSet r sU = Finset.univ := e.apply_symm_apply Finset.univ
        simp [heU]
      · rw [if_neg hS]
        have hsub : ¬ (A ⊆ bitSet r S ∧ B ⊆ bitSet r S ∧ C ⊆ bitSet r S) := by
          rintro ⟨hA, hB, hC⟩
          apply hS
          apply e.injective
          change bitSet r S = bitSet r sU
          have heU : bitSet r sU = Finset.univ := e.apply_symm_apply Finset.univ
          rw [heU]
          exact Finset.eq_univ_iff_forall.mpr fun z => by
            have hz : z ∈ A ∪ B ∪ C := huniv ▸ Finset.mem_univ z
            rcases Finset.mem_union.mp hz with hAB | hC'
            · rcases Finset.mem_union.mp hAB with hA' | hB'
              · exact hA hA'
              · exact hB hB'
            · exact hC hC'
        by_cases hA : A ⊆ bitSet r S
        · by_cases hB : B ⊆ bitSet r S
          · have hC : ¬ C ⊆ bitSet r S := fun h => hsub ⟨hA, hB, h⟩
            simp [hA, hB, hC]
          · simp [hB]
        · simp [hA]
    change ¬ (∑ S : Fin (2 ^ r),
        (if (bitSet r x0).card = p ∧ bitSet r x0 ⊆ bitSet r S then (1 : ZMod 2) else 0) *
        (if (bitSet r x1).card = q ∧ bitSet r x1 ⊆ bitSet r S then 1 else 0) *
        (if (bitSet r x2).card = r - p - q ∧ bitSet r x2 ⊆ bitSet r S then 1 else 0)) = 0
    simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    decide

/-- Every `wLayerTensor` is a local linear image of `diagTensor u v w (2 ^ r)`. -/
lemma isLocalImage_diag_wLayer {Y : Type*} (u v w : Y) (r p q : ℕ) (hpq : p + q ≤ r) :
    IsLocalImage (diagTensor u v w (2 ^ r) (Nat.two_pow_pos r))
      (wLayerTensor u v w r p q hpq) := by
  refine isLocalImage_threeSite_factors u v w rfl rfl (fun i => by fin_cases i <;> rfl)
    (fun j => by fin_cases j <;> rfl)
    (fun x s => if (bitSet r x).card = p ∧ bitSet r x ⊆ bitSet r s then 1 else 0)
    (fun y s => if (bitSet r y).card = q ∧ bitSet r y ⊆ bitSet r s then 1 else 0)
    (fun z s => if (bitSet r z).card = r - p - q ∧ bitSet r z ⊆ bitSet r s then 1 else 0)
    ?_
  intro b
  let D := diagTensor u v w (2 ^ r) (Nat.two_pow_pos r)
  let L := wLayerTensor u v w r p q hpq
  let b0 := b ⟨0, (by decide : (0 : ℕ) < 3)⟩
  let b1 := b ⟨1, (by decide : (1 : ℕ) < 3)⟩
  let b2 := b ⟨2, (by decide : (2 : ℕ) < 3)⟩
  change L.entry b = ∑ a : (i : Fin D.numLegs) → Fin (D.dim i),
    D.entry a *
      (if (bitSet r b0).card = p ∧
          bitSet r b0 ⊆ bitSet r (a ⟨0, (by decide : (0 : ℕ) < 3)⟩) then 1 else 0) *
      (if (bitSet r b1).card = q ∧
          bitSet r b1 ⊆ bitSet r (a ⟨1, (by decide : (1 : ℕ) < 3)⟩) then 1 else 0) *
      (if (bitSet r b2).card = r - p - q ∧
          bitSet r b2 ⊆ bitSet r (a ⟨2, (by decide : (2 : ℕ) < 3)⟩) then 1 else 0)
  have hdiag : (∑ a : (i : Fin 3) → Fin (2 ^ r),
      D.entry a *
        (if (bitSet r b0).card = p ∧ bitSet r b0 ⊆ bitSet r (a 0) then 1 else 0) *
        (if (bitSet r b1).card = q ∧ bitSet r b1 ⊆ bitSet r (a 1) then 1 else 0) *
        (if (bitSet r b2).card = r - p - q ∧
            bitSet r b2 ⊆ bitSet r (a 2) then 1 else 0)) =
      ∑ s : Fin (2 ^ r),
        (if (bitSet r b0).card = p ∧ bitSet r b0 ⊆ bitSet r s then 1 else 0) *
        (if (bitSet r b1).card = q ∧ bitSet r b1 ⊆ bitSet r s then 1 else 0) *
        (if (bitSet r b2).card = r - p - q ∧ bitSet r b2 ⊆ bitSet r s then 1 else 0) := by
    let constVec : Fin (2 ^ r) → (Fin 3 → Fin (2 ^ r)) := fun s _ => s
    have hinj : Function.Injective constVec := fun s₁ s₂ h => congrFun h 0
    have hzero : ∀ a : Fin 3 → Fin (2 ^ r), a ∉ Set.range constVec →
        D.entry a *
          (if (bitSet r b0).card = p ∧ bitSet r b0 ⊆ bitSet r (a 0) then 1 else 0) *
          (if (bitSet r b1).card = q ∧ bitSet r b1 ⊆ bitSet r (a 1) then 1 else 0) *
          (if (bitSet r b2).card = r - p - q ∧
              bitSet r b2 ⊆ bitSet r (a 2) then 1 else 0) = 0 := by
      intro a ha
      have hne : ¬ (a 0 = a 1 ∧ a 1 = a 2) := by
        rintro ⟨h01, h12⟩
        apply ha
        refine ⟨a 0, funext fun i => ?_⟩
        fin_cases i <;> simp [constVec, h01, h12]
      simp [D, diagTensor, hne]
    rw [← Fintype.sum_of_injective constVec hinj
      (f := fun s =>
        (if (bitSet r b0).card = p ∧ bitSet r b0 ⊆ bitSet r s then 1 else 0) *
        (if (bitSet r b1).card = q ∧ bitSet r b1 ⊆ bitSet r s then 1 else 0) *
        (if (bitSet r b2).card = r - p - q ∧ bitSet r b2 ⊆ bitSet r s then 1 else 0))
      (g := fun a =>
        D.entry a *
          (if (bitSet r b0).card = p ∧ bitSet r b0 ⊆ bitSet r (a 0) then 1 else 0) *
          (if (bitSet r b1).card = q ∧ bitSet r b1 ⊆ bitSet r (a 1) then 1 else 0) *
          (if (bitSet r b2).card = r - p - q ∧
              bitSet r b2 ⊆ bitSet r (a 2) then 1 else 0))
      hzero (fun s => by simp [constVec, D, diagTensor]) ]
  exact hdiag.symm

lemma wTensorPlaced_numLegs {Y : Type*} (u v w : Y) :
    (wTensorPlaced u v w).numLegs = 3 := rfl

lemma wTensorPlaced_dim {Y : Type*} (u v w : Y)
    (i : Fin (wTensorPlaced u v w).numLegs) : (wTensorPlaced u v w).dim i = 2 := rfl

/-- Sum of `wLayerTensor` over `(p, q)` with `p + q ≤ r` equals `packedPow3 wTensorPlaced r`. -/
lemma wLayer_sum_eq_packedPow3 {Y : Type*} (u v w : Y) (r : ℕ)
    (b : (j : Fin 3) → Fin (2 ^ r)) :
    let validPairs := (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter
      (fun p => p.1 + p.2 ≤ r)
    (∑ pq ∈ validPairs.attach,
      (wLayerTensor u v w r pq.1.1 pq.1.2 (Finset.mem_filter.mp pq.2).2).entry b) =
      (packedPow3 (wTensorPlaced u v w) (wTensorPlaced_numLegs u v w)
        (wTensorPlaced_dim u v w) r (wTensorPlaced u v w).nonZero).entry b := by
  classical
  intro validPairs
  let A := bitSet r (b 0)
  let B := bitSet r (b 1)
  let C := bitSet r (b 2)
  let U := A ∪ B ∪ C
  have hS_count : ∀ p q (hpq : p + q ≤ r),
      (wLayerTensor u v w r p q hpq).entry b =
        if A.card = p ∧ B.card = q ∧ C.card = r - p - q ∧ U = Finset.univ then 1 else 0 := by
    intro p q hpq
    simp only [wLayerTensor]
    by_cases hcard : A.card = p ∧ B.card = q ∧ C.card = r - p - q
    · rcases hcard with ⟨hA, hB, hC⟩
      have hsub_eq : (∑ S : Fin (2 ^ r),
          (if A.card = p ∧ A ⊆ bitSet r S then (1 : ZMod 2) else 0) *
          (if B.card = q ∧ B ⊆ bitSet r S then 1 else 0) *
          (if C.card = r - p - q ∧ C ⊆ bitSet r S then 1 else 0)) =
          ((Finset.univ.filter (fun T : Finset (Fin r) => U ⊆ T)).card : ZMod 2) := by
        rw [Fintype.sum_equiv (finToFinset r) _ (fun T : Finset (Fin r) =>
          (if U ⊆ T then (1 : ZMod 2) else 0))]
        · simp [Finset.sum_boole]
        · intro S
          have hfin : finToFinset r S = bitSet r S := rfl
          rw [hfin]
          have hU : U ⊆ bitSet r S ↔ A ⊆ bitSet r S ∧ B ⊆ bitSet r S ∧ C ⊆ bitSet r S := by
            simp only [U, Finset.union_subset_iff, and_assoc]
          by_cases hs1 : A ⊆ bitSet r S <;> by_cases hs2 : B ⊆ bitSet r S <;>
            by_cases hs3 : C ⊆ bitSet r S <;> simp [hA, hB, hC, hU, hs1, hs2, hs3]
      rw [hsub_eq]
      have hfilter_eq : Finset.univ.filter (fun T : Finset (Fin r) => U ⊆ T) =
          (Finset.univ \ U).powerset.image (fun V => U ∪ V) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_powerset, Finset.subset_sdiff]
        constructor
        · intro hUT
          refine ⟨T \ U, ⟨Finset.subset_univ _, disjoint_sdiff_self_left⟩, ?_⟩
          exact Finset.union_sdiff_of_subset hUT
        · rintro ⟨V, _, rfl⟩
          exact Finset.subset_union_left
      have himg_inj : Set.InjOn (fun V => U ∪ V)
          ((Finset.univ \ U).powerset : Set (Finset (Fin r))) := by
        intro V₁ hV₁ V₂ hV₂ heq
        dsimp only at heq
        have h1 : Disjoint U V₁ :=
          (Finset.subset_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp hV₁))).2.symm
        have h2 : Disjoint U V₂ :=
          (Finset.subset_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp hV₂))).2.symm
        ext z
        by_cases hz : z ∈ U
        · have hz1 : z ∉ V₁ := Finset.disjoint_left.mp h1 hz
          have hz2 : z ∉ V₂ := Finset.disjoint_left.mp h2 hz
          simp [hz1, hz2]
        · have hz1 : z ∈ U ∪ V₁ ↔ z ∈ V₁ := by simp [hz]
          have hz2 : z ∈ U ∪ V₂ ↔ z ∈ V₂ := by simp [hz]
          rw [← hz1, ← hz2, heq]
      rw [hfilter_eq, Finset.card_image_of_injOn himg_inj, Finset.card_powerset,
        Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
      by_cases hU : U = Finset.univ
      · simp [hA, hB, hC, hU]
      · have hlt : U.card < r := by
          have hle := Finset.card_le_univ U
          simp only [Fintype.card_fin] at hle
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · exact absurd (Finset.eq_univ_of_card U (by simpa using h)) hU
        have hpos : 0 < r - U.card := by omega
        have hpow2 : ((2 ^ (r - U.card) : ℕ) : ZMod 2) = 0 := by
          have : 2 ∣ 2 ^ (r - U.card) := dvd_pow_self 2 (by omega)
          rcases this with ⟨k, hk⟩
          rw [hk, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
        rw [hpow2, if_neg (by tauto)]
    · rw [if_neg (by tauto)]
      apply Finset.sum_eq_zero
      intro S _
      by_cases hA : A.card = p
      · by_cases hB : B.card = q
        · have hC : C.card ≠ r - p - q := fun hc => hcard ⟨hA, hB, hc⟩
          simp [show ¬ ((bitSet r (b 2)).card = r - p - q ∧ bitSet r (b 2) ⊆ bitSet r S)
            from fun h => hC h.1]
        · simp [show ¬ ((bitSet r (b 1)).card = q ∧ bitSet r (b 1) ⊆ bitSet r S)
            from fun h => hB h.1]
      · simp [show ¬ ((bitSet r (b 0)).card = p ∧ bitSet r (b 0) ⊆ bitSet r S)
          from fun h => hA h.1]
  have hLHS : (∑ pq ∈ validPairs.attach,
      (wLayerTensor u v w r pq.1.1 pq.1.2 (Finset.mem_filter.mp pq.2).2).entry b) =
      if A.card + B.card + C.card = r ∧ U = Finset.univ then 1 else 0 := by
    have hcongr : (∑ pq ∈ validPairs.attach,
        (wLayerTensor u v w r pq.1.1 pq.1.2 (Finset.mem_filter.mp pq.2).2).entry b) =
        ∑ pq ∈ validPairs,
          if A.card = pq.1 ∧ B.card = pq.2 ∧ C.card = r - pq.1 - pq.2 ∧ U = Finset.univ
          then (1 : ZMod 2) else 0 := by
      rw [← Finset.sum_attach (s := validPairs)
        (f := fun pq => if A.card = pq.1 ∧ B.card = pq.2 ∧ C.card = r - pq.1 - pq.2 ∧
          U = Finset.univ then (1 : ZMod 2) else 0)]
      refine Finset.sum_congr rfl fun pq _ => hS_count pq.1.1 pq.1.2 (Finset.mem_filter.mp pq.2).2
    rw [hcongr]
    by_cases hgood : A.card + B.card + C.card = r ∧ U = Finset.univ
    · rw [if_pos hgood]
      have hmem : (A.card, B.card) ∈ validPairs := by
        simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      rw [Finset.sum_eq_single (A.card, B.card)]
      · simp [hgood.2, show C.card = r - A.card - B.card by omega]
      · intro pq _ hne
        rw [if_neg]
        rintro ⟨h1, h2, _⟩
        exact hne (Prod.ext h1.symm h2.symm)
      · intro hnm
        exact absurd hmem hnm
    · rw [if_neg hgood]
      apply Finset.sum_eq_zero
      intro pq hpq
      rw [if_neg]
      rintro ⟨h1, h2, h3, h4⟩
      have hpq' := (Finset.mem_filter.mp hpq).2
      apply hgood
      exact ⟨by omega, h4⟩
  rw [hLHS]
  have hRHS_eq : (packedPow3 (wTensorPlaced u v w) (wTensorPlaced_numLegs u v w)
      (wTensorPlaced_dim u v w) r (wTensorPlaced u v w).nonZero).entry b =
      if ∀ m : Fin r, (m ∈ A ∧ m ∉ B ∧ m ∉ C) ∨ (m ∉ A ∧ m ∈ B ∧ m ∉ C) ∨
          (m ∉ A ∧ m ∉ B ∧ m ∈ C) then 1 else 0 := by
    have hprod_eq : (packedPow3 (wTensorPlaced u v w) (wTensorPlaced_numLegs u v w)
        (wTensorPlaced_dim u v w) r (wTensorPlaced u v w).nonZero).entry b =
        ∏ m : Fin r, (if (m ∈ A ∧ m ∉ B ∧ m ∉ C) ∨ (m ∉ A ∧ m ∈ B ∧ m ∉ C) ∨
            (m ∉ A ∧ m ∉ B ∧ m ∈ C) then (1 : ZMod 2) else 0) := by
      change (∏ m : Fin r, (wTensorPlaced u v w).entry (fun i =>
          Fin.cast (wTensorPlaced_dim u v w i).symm ⟨if Nat.testBit (b ⟨i.val,
            Nat.lt_of_lt_of_eq i.isLt (wTensorPlaced_numLegs u v w)⟩).val m.val
            then 1 else 0, by split_ifs <;> decide⟩)) = _
      refine Finset.prod_congr rfl fun m _ => ?_
      change Walks.wTensor
          ((if Nat.testBit (b 0).val m.val then 1 else 0 : ℕ) : ZMod 2)
          ((if Nat.testBit (b 1).val m.val then 1 else 0 : ℕ) : ZMod 2)
          ((if Nat.testBit (b 2).val m.val then 1 else 0 : ℕ) : ZMod 2) = _
      simp only [A, B, C, bitSet, Finset.mem_filter, Finset.mem_univ, true_and]
      cases Nat.testBit (b 0).val m.val <;> cases Nat.testBit (b 1).val m.val <;>
        cases Nat.testBit (b 2).val m.val <;> decide
    rw [hprod_eq]
    by_cases hall : ∀ m : Fin r, (m ∈ A ∧ m ∉ B ∧ m ∉ C) ∨ (m ∉ A ∧ m ∈ B ∧ m ∉ C) ∨
        (m ∉ A ∧ m ∉ B ∧ m ∈ C)
    · rw [if_pos hall]
      apply Finset.prod_eq_one
      intro m _
      simp [hall m]
    · rw [if_neg hall]
      rcases not_forall.mp hall with ⟨m, hm⟩
      exact Finset.prod_eq_zero (Finset.mem_univ m) (if_neg hm)
  rw [hRHS_eq]
  have hequiv : (A.card + B.card + C.card = r ∧ U = Finset.univ) ↔
      (∀ m : Fin r, (m ∈ A ∧ m ∉ B ∧ m ∉ C) ∨ (m ∉ A ∧ m ∈ B ∧ m ∉ C) ∨
        (m ∉ A ∧ m ∉ B ∧ m ∈ C)) := by
    constructor
    · rintro ⟨hsum, hU⟩
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        by_contra hne
        have hgt : 0 < (A ∩ B).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        have hUcard : (A ∪ B ∪ C).card + (A ∩ B).card ≤ A.card + B.card + C.card := by
          have h1 := Finset.card_union_add_card_inter A B
          have h2 := Finset.card_union_le (A ∪ B) C
          omega
        have hUr : (A ∪ B ∪ C).card = r := by
          change U.card = r
          rw [hU]; simp
        omega
      have hdisjABC : Disjoint (A ∪ B) C := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        by_contra hne
        have hgt : 0 < ((A ∪ B) ∩ C).card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        have hUcard : (A ∪ B ∪ C).card + ((A ∪ B) ∩ C).card ≤ A.card + B.card + C.card := by
          have h1 := Finset.card_union_le A B
          have h2 := Finset.card_union_add_card_inter (A ∪ B) C
          omega
        have hUr : (A ∪ B ∪ C).card = r := by
          change U.card = r
          rw [hU]; simp
        omega
      intro m
      have hmU : m ∈ U := hU ▸ Finset.mem_univ m
      rcases Finset.mem_union.mp hmU with hmAB | hmC
      · have hnmC : m ∉ C := Finset.disjoint_left.mp hdisjABC hmAB
        rcases Finset.mem_union.mp hmAB with hmA | hmB
        · exact Or.inl ⟨hmA, Finset.disjoint_left.mp hdisjAB hmA, hnmC⟩
        · exact Or.inr (Or.inl ⟨Finset.disjoint_right.mp hdisjAB hmB, hmB, hnmC⟩)
      · have hnmAB : m ∉ A ∪ B := Finset.disjoint_right.mp hdisjABC hmC
        rw [Finset.mem_union, not_or] at hnmAB
        exact Or.inr (Or.inr ⟨hnmAB.1, hnmAB.2, hmC⟩)
    · intro hpart
      have hU : U = Finset.univ := by
        ext m
        simp only [U, Finset.mem_union, Finset.mem_univ, iff_true]
        rcases hpart m with h | h | h <;> tauto
      have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun m hmA hmB => by
        rcases hpart m with h | h | h <;> tauto
      have hdisjABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun m hmAB hmC => by
        rw [Finset.mem_union] at hmAB
        rcases hpart m with h | h | h <;> tauto
      have hcard : U.card = A.card + B.card + C.card := by
        change (A ∪ B ∪ C).card = _
        rw [Finset.card_union_of_disjoint hdisjABC, Finset.card_union_of_disjoint hdisjAB]
      have hUr : U.card = r := by rw [hU]; simp
      exact ⟨by omega, hU⟩
  by_cases h1 : A.card + B.card + C.card = r ∧ U = Finset.univ
  · simp [h1, hequiv.mp h1]
  · simp [h1, mt hequiv.mpr h1]

/-- Price bound for `wTensorPlaced` via `r`-fold `W`-tensor decomposition and Behrend spheres. -/
lemma wTensor_price_le_half_perim (T : TestSpace) (u v w : T.Carrier) :
    T.price (wTensorPlaced u v w) ≤ (1 / 2 : ℝ) * triPerim T u v w := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Clog : ℝ := 4 * Real.sqrt 2 / Real.log 2
  have hClog_nn : 0 ≤ Clog := by positivity
  have hlog_le : ∀ r : ℕ, 1 ≤ r → Real.logb 2 ((r : ℝ) + 1) ≤ Clog * Real.sqrt (r : ℝ) := by
    intro r hr
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hlsq : Real.log ((r : ℝ) + 1) = 2 * Real.log (Real.sqrt ((r : ℝ) + 1)) := by
      rw [Real.log_sqrt hr1.le]; ring
    have hlog_sq : Real.log (Real.sqrt ((r : ℝ) + 1)) ≤ Real.sqrt ((r : ℝ) + 1) := by
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr1)
      linarith
    have h2r : (r : ℝ) + 1 ≤ 2 * (r : ℝ) := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hsq_le : Real.sqrt ((r : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (r : ℝ) := by
      calc Real.sqrt ((r : ℝ) + 1) ≤ Real.sqrt (2 * (r : ℝ)) := Real.sqrt_le_sqrt h2r
        _ = Real.sqrt 2 * Real.sqrt (r : ℝ) := Real.sqrt_mul (by norm_num) _
    rw [Real.logb, hlsq]
    calc (2 * Real.log (Real.sqrt ((r : ℝ) + 1))) / Real.log 2
        ≤ (2 * Real.sqrt ((r : ℝ) + 1)) / Real.log 2 := by gcongr
      _ ≤ (2 * (Real.sqrt 2 * Real.sqrt (r : ℝ))) / Real.log 2 := by gcongr
      _ ≤ Clog * Real.sqrt (r : ℝ) := by
          calc (2 * (Real.sqrt 2 * Real.sqrt (r : ℝ))) / Real.log 2
              = (1 / 2 : ℝ) * Clog * Real.sqrt (r : ℝ) := by dsimp only [Clog]; ring
            _ ≤ 1 * Clog * Real.sqrt (r : ℝ) := by
                gcongr
                linarith
            _ = Clog * Real.sqrt (r : ℝ) := by ring
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hperim_nn : 0 ≤ triPerim T u v w := by
    dsimp only [triPerim]
    have h1 := @dist_nonneg _ T.cat0.toPseudoMetricSpace u v
    have h2 := @dist_nonneg _ T.cat0.toPseudoMetricSpace v w
    have h3 := @dist_nonneg _ T.cat0.toPseudoMetricSpace w u
    linarith
  obtain ⟨K0, hK0⟩ := exists_nat_gt ((triPerim T u v w + 2 * Clog) / δ)
  let K := max 5 K0
  have hK5 : 5 ≤ K := le_max_left _ _
  have hKgt : (triPerim T u v w + 2 * Clog) / δ < (K : ℝ) :=
    lt_of_lt_of_le hK0 (by exact_mod_cast le_max_right 5 K0)
  rcases behrend_diag_wire_bound T u v w K hK5 with ⟨S, hKl_r, hbr, hdiag⟩
  let l := 2 ^ K
  let n := (2 * l) ^ l
  let r := Nat.log 2 (n * S.card)
  let b' := Nat.clog 2 (3 * n)
  have h5Kl : 5 ≤ K * 2 ^ K := by
    have h2K : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have hr1 : 1 ≤ r := le_trans (by omega) hKl_r
  let validPairs := (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter
    (fun p => p.1 + p.2 ≤ r)
  have hcard_vp : 1 ≤ validPairs.card := by
    refine Finset.card_pos.mpr ⟨(0, 0), ?_⟩
    simp [validPairs]
  have hcard_le : validPairs.card ≤ (r + 1) ^ 2 :=
    Walks.boolean_gate_normal_form_and_w_tensor.2.2 r
  let fIdx : Fin validPairs.card ≃ ↑validPairs :=
    (Equiv.cast (by simp)).trans (Fintype.equivFin validPairs).symm
  let P := packedPow3 (wTensorPlaced u v w) (wTensorPlaced_numLegs u v w)
    (wTensorPlaced_dim u v w) r (wTensorPlaced u v w).nonZero
  let entries : Fin validPairs.card → ((i : Fin 3) → Fin (2 ^ r)) → ZMod 2 := fun j x =>
    let pq := fIdx j
    (wLayerTensor u v w r pq.1.1 pq.1.2 (Finset.mem_filter.mp pq.2).2).entry x
  have hE : ∀ j, ∃ x, entries j x ≠ 0 := fun j => by
    let L := wLayerTensor u v w r (fIdx j).1.1 (fIdx j).1.2 (Finset.mem_filter.mp (fIdx j).2).2
    rcases L.nonZero with ⟨x, hx⟩
    exact ⟨x, hx⟩
  have hPnl : P.numLegs = 3 := packedPow3_numLegs _ _ _ _ _
  let packVec : ((i : Fin P.numLegs) → Fin (P.dim i)) → (Fin 3 → Fin (2 ^ r)) := fun x i =>
    Fin.cast (packedPow3_dim _ _ _ _ _ i)
      (x ⟨i.val, by rw [hPnl]; exact i.isLt⟩)
  have hP_sum : ∀ x : (i : Fin P.numLegs) → Fin (P.dim i),
      P.entry x = ∑ j : Fin validPairs.card, entries j (packVec x) := by
    intro x
    rw [Fintype.sum_equiv fIdx _
      (fun pq => (wLayerTensor u v w r pq.1.1 pq.1.2 (Finset.mem_filter.mp pq.2).2).entry
        (packVec x))
      (fun _ => rfl)]
    rw [Finset.univ_eq_attach]
    exact (wLayer_sum_eq_packedPow3 u v w r (packVec x)).symm
  have hSum : ∃ x : Fin 3 → Fin (2 ^ r), (∑ j : Fin validPairs.card, entries j x) ≠ 0 := by
    rcases P.nonZero with ⟨x, hx⟩
    refine ⟨packVec x, ?_⟩
    rw [← hP_sum x]
    exact hx
  let S_sum : PlacedTensor T.Carrier :=
    ⟨3, ![u, v, w], fun _ => 2 ^ r, fun _ => Nat.two_pow_pos r,
      fun x => ∑ j : Fin validPairs.card, entries j x, hSum⟩
  have hps := T.price_sum hcard_vp ![u, v, w] (fun _ => 2 ^ r) (fun _ => Nat.two_pow_pos r)
    entries hE hSum
  have himg_P : IsLocalImage S_sum P :=
    isLocalImage_of_equiv S_sum P
      ⟨fun j => ⟨j.val, by change j.val < 3; rw [← hPnl]; exact j.isLt⟩,
       fun i => ⟨i.val, by rw [hPnl]; exact i.isLt⟩,
        fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
      (fun j => by
        rcases j with ⟨_ | _ | _ | k, hj⟩
        · rw [packedPow3_loc_fin]; dsimp only [wTensorPlaced]; rfl
        · rw [packedPow3_loc_fin]; dsimp only [wTensorPlaced]; rfl
        · rw [packedPow3_loc_fin]; dsimp only [wTensorPlaced]; rfl
        · exact absurd hj (by rw [hPnl]; omega))
      (fun _ => rfl)
      (fun b => by
        rw [hP_sum b]
        rfl)
  have hprice_layer : ∀ j : Fin validPairs.card,
      T.price ⟨3, ![u, v, w], fun _ => 2 ^ r, fun _ => Nat.two_pow_pos r,
        entries j, hE j⟩ ≤ (b' : ℝ) * triPerim T u v w := by
    intro j
    let pq := fIdx j
    let L := wLayerTensor u v w r pq.1.1 pq.1.2 (Finset.mem_filter.mp pq.2).2
    let Tj : PlacedTensor T.Carrier :=
      ⟨3, ![u, v, w], fun _ => 2 ^ r, fun _ => Nat.two_pow_pos r, entries j, hE j⟩
    have hLnl : L.numLegs = 3 := rfl
    have himg_L : IsLocalImage L Tj :=
      isLocalImage_of_equiv L Tj
        ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hLnl.symm⟩,
         fun i => ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hLnl⟩,
          fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
        (fun i => by
          rcases i with ⟨_ | _ | _ | k, hi⟩
          · dsimp only [L, wLayerTensor]; rfl
          · dsimp only [L, wLayerTensor]; rfl
          · dsimp only [L, wLayerTensor]; rfl
          · exact absurd hi (by change ¬ k + 3 < 3; omega))
        (fun _ => rfl)
        (fun b => rfl)
    exact (T.price_localImage L Tj himg_L).trans
      ((T.price_localImage _ _ (isLocalImage_diag_wLayer u v w r pq.1.1 pq.1.2 _)).trans hdiag)
  have hlog_sum : T.price P ≤
      (b' : ℝ) * triPerim T u v w + 2 * Real.logb 2 ((r : ℝ) + 1) := by
    have hle_sum : T.price P ≤ T.price S_sum := T.price_localImage S_sum P himg_P
    have hsum_le : (∑ j : Fin validPairs.card,
        (2 : ℝ) ^ T.price ⟨3, ![u, v, w], fun _ => 2 ^ r, fun _ => Nat.two_pow_pos r,
          entries j, hE j⟩) ≤
        ((validPairs.card : ℝ)) * (2 : ℝ) ^ ((b' : ℝ) * triPerim T u v w) := by
      calc ∑ j : Fin validPairs.card,
            (2 : ℝ) ^ T.price ⟨3, ![u, v, w], fun _ => 2 ^ r, fun _ => Nat.two_pow_pos r,
              entries j, hE j⟩
          ≤ ∑ _j : Fin validPairs.card,
              (2 : ℝ) ^ ((b' : ℝ) * triPerim T u v w) := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hprice_layer j)
        _ = (validPairs.card : ℝ) * (2 : ℝ) ^ ((b' : ℝ) * triPerim T u v w) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hpos_sum : 0 < ∑ j : Fin validPairs.card,
        (2 : ℝ) ^ T.price ⟨3, ![u, v, w], fun _ => 2 ^ r, fun _ => Nat.two_pow_pos r,
          entries j, hE j⟩ := by
      apply Finset.sum_pos
      · intro j _; positivity
      · exact ⟨⟨0, hcard_vp⟩, Finset.mem_univ _⟩
    have hlog_mono : Real.logb 2 (∑ j : Fin validPairs.card,
        (2 : ℝ) ^ T.price ⟨3, ![u, v, w], fun _ => 2 ^ r, fun _ => Nat.two_pow_pos r,
          entries j, hE j⟩) ≤
        Real.logb 2 (((validPairs.card : ℝ)) *
          (2 : ℝ) ^ ((b' : ℝ) * triPerim T u v w)) :=
      Real.logb_le_logb_of_le (by norm_num) hpos_sum hsum_le
    have hlog_prod : Real.logb 2 (((validPairs.card : ℝ)) *
        (2 : ℝ) ^ ((b' : ℝ) * triPerim T u v w)) =
        Real.logb 2 (validPairs.card : ℝ) + (b' : ℝ) * triPerim T u v w := by
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_rpow (by norm_num) (by norm_num)]
    have hcard_log : Real.logb 2 (validPairs.card : ℝ) ≤ 2 * Real.logb 2 ((r : ℝ) + 1) := by
      have hcast : (validPairs.card : ℝ) ≤ ((r : ℝ) + 1) ^ (2 : ℕ) := by exact_mod_cast hcard_le
      calc Real.logb 2 (validPairs.card : ℝ)
          ≤ Real.logb 2 (((r : ℝ) + 1) ^ (2 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hcard_vp) hcast
        _ = 2 * Real.logb 2 ((r : ℝ) + 1) := by
            rw [Real.logb_pow]; norm_num
    linarith [hle_sum, hps, hlog_mono, hlog_prod, hcard_log]
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hpow_price := price_tensorPow_le_packedPow3 T (wTensorPlaced u v w)
    (wTensorPlaced_numLegs u v w) (wTensorPlaced_dim u v w) r
  rw [price_tensorPow] at hpow_price
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (r : ℝ) := by
    have hK_le_2K : K ≤ 2 ^ K := Nat.lt_two_pow_self.le
    have hK2 : K * K ≤ r := le_trans (Nat.mul_le_mul_left K hK_le_2K) hKl_r
    have hK2r : (K : ℝ) ^ 2 ≤ r := by
      have : K ^ 2 ≤ r := by simpa [sq] using hK2
      exact_mod_cast this
    exact (Real.le_sqrt (by positivity) hrpos.le).mpr hK2r
  have hdiv_r : T.price (wTensorPlaced u v w) ≤
      ((b' : ℝ) / r) * triPerim T u v w +
        2 * Real.logb 2 ((r : ℝ) + 1) / r := by
    have h1 : (r : ℝ) * T.price (wTensorPlaced u v w) ≤
        (b' : ℝ) * triPerim T u v w + 2 * Real.logb 2 ((r : ℝ) + 1) :=
      hpow_price.trans hlog_sum
    rw [← le_div_iff₀' hrpos] at h1
    calc T.price (wTensorPlaced u v w)
        ≤ ((b' : ℝ) * triPerim T u v w + 2 * Real.logb 2 ((r : ℝ) + 1)) / r := h1
      _ = ((b' : ℝ) / r) * triPerim T u v w +
            2 * Real.logb 2 ((r : ℝ) + 1) / r := by ring
  have hlog_div : 2 * Real.logb 2 ((r : ℝ) + 1) / r ≤ 2 * Clog / (K : ℝ) := by
    have h1 := hlog_le r hr1
    have hsqpos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrpos
    have hKpos : (0 : ℝ) < K := by positivity
    calc 2 * Real.logb 2 ((r : ℝ) + 1) / r
        ≤ 2 * (Clog * Real.sqrt (r : ℝ)) / r := by gcongr
      _ = 2 * Clog * Real.sqrt (r : ℝ) / (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) := by
          rw [Real.mul_self_sqrt hrpos.le]; ring
      _ = 2 * Clog / Real.sqrt (r : ℝ) := by
          field_simp
      _ ≤ 2 * Clog / (K : ℝ) := by
          exact div_le_div_of_nonneg_left (by positivity) hKpos hK_le_sqrt
  have hKpos : (0 : ℝ) < K := by positivity
  have hperim_div : (1 / (K : ℝ)) * triPerim T u v w + 2 * Clog / (K : ℝ) ≤ δ := by
    have hmul : (triPerim T u v w + 2 * Clog) < δ * (K : ℝ) :=
      (div_lt_iff₀' hδ).mp hKgt
    calc (1 / (K : ℝ)) * triPerim T u v w + 2 * Clog / (K : ℝ)
        = (triPerim T u v w + 2 * Clog) / (K : ℝ) := by ring
      _ ≤ (δ * (K : ℝ)) / (K : ℝ) := div_le_div_of_nonneg_right hmul.le hKpos.le
      _ = δ := by field_simp
  calc T.price (wTensorPlaced u v w)
      ≤ (1 / 2 + 1 / (K : ℝ)) * triPerim T u v w + 2 * Clog / (K : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_right hbr hperim_nn]
    _ = 1 / 2 * triPerim T u v w +
          ((1 / (K : ℝ)) * triPerim T u v w + 2 * Clog / (K : ℝ)) := by ring
    _ ≤ 1 / 2 * triPerim T u v w + δ := by linarith

/-- Price bound for 3-valent equality (`diagTensor u v w 2`) at `1/2` perimeter. -/
lemma three_eq_price_le_half_perim (T : TestSpace) (u v w : T.Carrier) :
    T.price (diagTensor u v w 2 (by decide)) ≤
      (1 / 2 : ℝ) * triPerim T u v w := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hperim_nn : 0 ≤ triPerim T u v w := by
    dsimp only [triPerim]
    have h1 := @dist_nonneg _ T.cat0.toPseudoMetricSpace u v
    have h2 := @dist_nonneg _ T.cat0.toPseudoMetricSpace v w
    have h3 := @dist_nonneg _ T.cat0.toPseudoMetricSpace w u
    linarith
  obtain ⟨K0, hK0⟩ := exists_nat_gt ((triPerim T u v w + 1) / δ)
  let K := max 5 K0
  have hK5 : 5 ≤ K := le_max_left _ _
  have hKgt : (triPerim T u v w + 1) / δ < (K : ℝ) :=
    lt_of_lt_of_le hK0 (by exact_mod_cast le_max_right 5 K0)
  rcases behrend_diag_wire_bound T u v w K hK5 with ⟨S, hKl_r, hbr, hdiag⟩
  let l := 2 ^ K
  let n := (2 * l) ^ l
  let r := Nat.log 2 (n * S.card)
  let b' := Nat.clog 2 (3 * n)
  have h2K : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by decide)
  have h5Kl : 1 ≤ K * 2 ^ K := by nlinarith
  have hr1 : 1 ≤ r := le_trans h5Kl hKl_r
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  let D2 := diagTensor u v w 2 (by decide)
  let Dr := diagTensor u v w (2 ^ r) (Nat.two_pow_pos r)
  have hD2nl : D2.numLegs = 3 := rfl
  have hD2dim : ∀ i, D2.dim i = 2 := fun _ => rfl
  let P := packedPow3 D2 hD2nl hD2dim r D2.nonZero
  have hPnl : P.numLegs = 3 := packedPow3_numLegs _ _ _ _ _
  have hDrnl : Dr.numLegs = 3 := rfl
  have himg_eq : IsLocalImage Dr P := by
    refine isLocalImage_threeSite_factors u v w hDrnl hPnl
      (fun i => by
        rcases i with ⟨_ | _ | _ | k, hi⟩
        · change Dr.loc ⟨0, hi⟩ = u; rfl
        · change Dr.loc ⟨1, hi⟩ = v; rfl
        · change Dr.loc ⟨2, hi⟩ = w; rfl
        · exact absurd hi (by rw [hDrnl]; omega))
      (fun j => by
        rcases j with ⟨_ | _ | _ | k, hj⟩
        · change P.loc ⟨0, hj⟩ = u; rw [packedPow3_loc_fin]; rfl
        · change P.loc ⟨1, hj⟩ = v; rw [packedPow3_loc_fin]; rfl
        · change P.loc ⟨2, hj⟩ = w; rw [packedPow3_loc_fin]; rfl
        · exact absurd hj (by rw [hPnl]; omega))
      (fun x s => if x.val = s.val then 1 else 0)
      (fun y s => if y.val = s.val then 1 else 0)
      (fun z s => if z.val = s.val then 1 else 0) ?_
    intro b
    let b0 : Fin (2 ^ r) := Fin.cast (packedPow3_dim_fin _ _ _ _ _ ⟨0, by rw [hPnl]; decide⟩)
      (b ⟨0, by rw [hPnl]; decide⟩)
    let b1 : Fin (2 ^ r) := Fin.cast (packedPow3_dim_fin _ _ _ _ _ ⟨1, by rw [hPnl]; decide⟩)
      (b ⟨1, by rw [hPnl]; decide⟩)
    let b2 : Fin (2 ^ r) := Fin.cast (packedPow3_dim_fin _ _ _ _ _ ⟨2, by rw [hPnl]; decide⟩)
      (b ⟨2, by rw [hPnl]; decide⟩)
    let b_diag : (i : Fin Dr.numLegs) → Fin (Dr.dim i)
      | ⟨0, _⟩ => b0
      | ⟨1, _⟩ => b1
      | ⟨2, _⟩ => b2
      | ⟨k + 3, hk⟩ => False.elim (by rw [hDrnl] at hk; omega)
    have hsum_diag : (∑ a : (i : Fin Dr.numLegs) → Fin (Dr.dim i),
        Dr.entry a *
          (if b0.val = (a ⟨0, by rw [hDrnl]; decide⟩).val then 1 else 0) *
          (if b1.val = (a ⟨1, by rw [hDrnl]; decide⟩).val then 1 else 0) *
          (if b2.val = (a ⟨2, by rw [hDrnl]; decide⟩).val then 1 else 0)) =
        Dr.entry b_diag := by
      rw [Fintype.sum_eq_single b_diag]
      · simp [b_diag]
      · intro a hne
        have hex : ∃ i : Fin Dr.numLegs, b_diag i ≠ a i := by
          by_contra hall
          push Not at hall
          exact hne (funext fun i => (hall i).symm)
        rcases hex with ⟨⟨_ | _ | _ | k, hi⟩, hneq⟩
        · have hv : b0.val ≠ (a ⟨0, by rw [hDrnl]; decide⟩).val := by
            intro h; apply hneq; exact Fin.ext h
          simp [hv]
        · have hv : b1.val ≠ (a ⟨1, by rw [hDrnl]; decide⟩).val := by
            intro h; apply hneq; exact Fin.ext h
          simp [hv]
        · have hv : b2.val ≠ (a ⟨2, by rw [hDrnl]; decide⟩).val := by
            intro h; apply hneq; exact Fin.ext h
          simp [hv]
        · exact absurd hi (by rw [hDrnl]; omega)
    change P.entry b = ∑ a : (i : Fin Dr.numLegs) → Fin (Dr.dim i),
      Dr.entry a *
        (if b0.val = (a ⟨0, by rw [hDrnl]; decide⟩).val then 1 else 0) *
        (if b1.val = (a ⟨1, by rw [hDrnl]; decide⟩).val then 1 else 0) *
        (if b2.val = (a ⟨2, by rw [hDrnl]; decide⟩).val then 1 else 0)
    rw [hsum_diag]
    have hP_ent : P.entry b = if b0 = b1 ∧ b1 = b2 then 1 else 0 := by
      have h0v : (b ⟨0, by rw [hPnl]; decide⟩).val = b0.val := rfl
      have h1v : (b ⟨1, by rw [hPnl]; decide⟩).val = b1.val := rfl
      have h2v : (b ⟨2, by rw [hPnl]; decide⟩).val = b2.val := rfl
      let xm : Fin r → Fin 3 → Fin 2 := fun m i =>
        ⟨if Nat.testBit (b ⟨i.val, by rw [hPnl]; exact i.isLt⟩).val m.val then 1 else 0,
          by split_ifs <;> decide⟩
      have hPent : P.entry b = ∏ m : Fin r, (diagTensor u v w 2 (by decide)).entry (fun i =>
          xm m ⟨i.val, i.isLt⟩) := rfl
      have hxm0 : ∀ m : Fin r,
          (xm m 0).val = if Nat.testBit b0.val m.val then 1 else 0 := fun _ => rfl
      have hxm1 : ∀ m : Fin r,
          (xm m 1).val = if Nat.testBit b1.val m.val then 1 else 0 := fun _ => rfl
      have hxm2 : ∀ m : Fin r,
          (xm m 2).val = if Nat.testBit b2.val m.val then 1 else 0 := fun _ => rfl
      rw [hPent]
      simp only [diagTensor_entry, hxm0, hxm1, hxm2]
      by_cases hb : b0 = b1 ∧ b1 = b2
      · rw [if_pos hb]
        apply Finset.prod_eq_one
        intro m _
        have h01 : b0.val = b1.val := congrArg Fin.val hb.1
        have h12 : b1.val = b2.val := congrArg Fin.val hb.2
        simp [h01, h12]
      · rw [if_neg hb]
        have hex : ∃ m : Fin r,
            Nat.testBit b0.val m.val ≠ Nat.testBit b1.val m.val ∨
            Nat.testBit b1.val m.val ≠ Nat.testBit b2.val m.val := by
          by_contra hall
          push Not at hall
          apply hb
          have hbit_eq : ∀ x y : Fin (2 ^ r),
              (∀ m : Fin r, Nat.testBit x.val m.val = Nat.testBit y.val m.val) → x = y := by
            intro x y hm
            apply (finToFinset r).injective
            rw [finToFinset_apply, finToFinset_apply]
            ext m
            simp only [bitSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact iff_of_eq (by rw [hm m])
          exact ⟨hbit_eq _ _ fun m => by by_contra h; exact h (hall m).1,
            hbit_eq _ _ fun m => by by_contra h; exact h (hall m).2⟩
        rcases hex with ⟨m, hm | hm⟩
        · apply Finset.prod_eq_zero (Finset.mem_univ m)
          cases h0 : Nat.testBit b0.val m.val <;>
            cases h1 : Nat.testBit b1.val m.val <;>
            simp_all
        · apply Finset.prod_eq_zero (Finset.mem_univ m)
          cases h1 : Nat.testBit b1.val m.val <;>
            cases h2 : Nat.testBit b2.val m.val <;>
            simp_all
    exact hP_ent.trans (by
      by_cases hb' : b0 = b1 ∧ b1 = b2
      · simp [Dr, diagTensor, b_diag, hb']
      · simp [Dr, diagTensor, b_diag, hb'])
  have hpow := price_tensorPow_le_packedPow3 T D2 hD2nl hD2dim r
  rw [price_tensorPow] at hpow
  have hle_Dr : T.price P ≤ T.price Dr := T.price_localImage Dr P himg_eq
  have hmul : (r : ℝ) * T.price D2 ≤ (b' : ℝ) * triPerim T u v w :=
    hpow.trans (hle_Dr.trans hdiag)
  have hdiv : T.price D2 ≤ ((b' : ℝ) / r) * triPerim T u v w := by
    rw [← le_div_iff₀' hrpos] at hmul
    calc T.price D2 ≤ (b' : ℝ) * triPerim T u v w / r := hmul
      _ = ((b' : ℝ) / r) * triPerim T u v w := by ring
  have hKpos : (0 : ℝ) < K := by positivity
  have hperim_div : (1 / (K : ℝ)) * triPerim T u v w ≤ δ := by
    have hmul' : (triPerim T u v w + 1) < δ * (K : ℝ) :=
      (div_lt_iff₀' hδ).mp hKgt
    calc (1 / (K : ℝ)) * triPerim T u v w
        ≤ (triPerim T u v w + 1) / (K : ℝ) := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right (by linarith) hKpos.le
      _ ≤ (δ * (K : ℝ)) / (K : ℝ) := div_le_div_of_nonneg_right hmul'.le hKpos.le
      _ = δ := by field_simp
  calc T.price D2
      ≤ (1 / 2 + 1 / (K : ℝ)) * triPerim T u v w :=
        hdiv.trans (mul_le_mul_of_nonneg_right hbr hperim_nn)
    _ = 1 / 2 * triPerim T u v w + (1 / (K : ℝ)) * triPerim T u v w := by ring
    _ ≤ 1 / 2 * triPerim T u v w + δ := by linarith

/-- Every 3-valent Boolean gate truth-relation tensor has price `≤ 1/2` its perimeter. -/
lemma three_valent_gate_price_le_half_perim (T : TestSpace) (u v w : T.Carrier)
    (a b c d : ZMod 2) :
    T.price (boolGatePlaced u v w a b c d) ≤ (1 / 2 : ℝ) * triPerim T u v w := by
  by_cases hr : d = 1 ∨ b * c = 0
  · exact (T.price_localImage _ _ (isLocalImage_diag2_boolGate u v w a b c d hr)).trans
      (three_eq_price_le_half_perim T u v w)
  · rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) d with rfl | rfl <;>
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b with rfl | rfl <;>
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl
    all_goals
      first
      | exact absurd (Or.inl rfl) hr
      | exact absurd (Or.inr rfl) hr
      | exact (T.price_localImage _ _ (isLocalImage_wTensor_boolGate u v w a)).trans
          (wTensor_price_le_half_perim T u v w)

/-! ### Part 1B: `ShiftTableTest` Essential Inputs and `B2Circuit` Normalization & Trimming -/

/-- Effective number of input bits read by `ShiftTableTest k t b M`. -/
def shiftTestNumInputs (k t b M : ℕ) : ℕ :=
  let h := Nat.clog 2 M
  let D := 2 ^ (k * t)
  let m := (M - k * h) / (k * b + D)
  k * m * b + m * D + k * h

/-- Effective input count `shiftTestNumInputs k t b M` is at most `M`. -/
lemma shiftTestNumInputs_le (k t b M : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b)
    (hm : 2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) :
    shiftTestNumInputs k t b M ≤ M := by
  dsimp only [shiftTestNumInputs]
  set h := Nat.clog 2 M
  set D := 2 ^ (k * t)
  set m := (M - k * h) / (k * b + D)
  have hkd_pos : 0 < k * b + D := by positivity
  have hdiv : m * (k * b + D) ≤ M - k * h := Nat.div_mul_le_self (M - k * h) (k * b + D)
  have hmh : 1 ≤ M - k * h := by
    have : 2 * 1 ≤ m * (k * b + D) := Nat.mul_le_mul hm hkd_pos
    omega
  have hkh : k * h ≤ M := by omega
  calc k * m * b + m * D + k * h = m * (k * b + D) + k * h := by ring
    _ ≤ (M - k * h) + k * h := Nat.add_le_add_right hdiv _
    _ = M := Nat.sub_add_cancel hkh

/-- Strict `< 2 ^ (k * t)` bound for base-`2^t` fold over `List.finRange k`. -/
private lemma foldl_base_two_pow_lt {k t : ℕ} (f : Fin k → ℕ) (hf : ∀ j, f j < 2 ^ t) :
    (List.finRange k).foldl (fun acc j => acc * 2 ^ t + f j) 0 < 2 ^ (k * t) := by
  rw [foldl_base_two_pow, zero_mul, zero_add]
  have hrev : (∑ j : Fin k, f j * 2 ^ ((k - 1 - j.val) * t)) =
      ∑ i : Fin k, f (Fin.rev i) * (2 ^ t) ^ (i : ℕ) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : Fin.revPerm i = Fin.rev i := rfl
    rw [hp, Fin.val_rev, ← pow_mul]
    congr 1
    have hi := i.isLt
    rw [show k - 1 - (k - (i.val + 1)) = i.val by omega, mul_comm]
  rw [hrev, mul_comm, pow_mul]
  exact digit_sum_lt_pow (2 ^ t) k (fun i => f (Fin.rev i)) (fun i => hf _)

/-- `ShiftTableTest k t b M x` depends only on the prefix of `x` below `shiftTestNumInputs`. -/
lemma shiftTableTest_congr_prefix (k t b M : ℕ) (ht : 1 ≤ t) (htb : t ∣ b)
    {x y : Fin M → Bool}
    (hxy : ∀ idx, idx < shiftTestNumInputs k t b M → ∀ hm : idx < M,
      x ⟨idx, hm⟩ = y ⟨idx, hm⟩) :
    ShiftTableTest k t b M x = ShiftTableTest k t b M y := by
  unfold ShiftTableTest
  dsimp only
  by_cases hbad : M < 4 ∨ t = 0 ∨ k = 0 ∨ b = 0
  · rw [if_pos hbad, if_pos hbad]
  · rw [if_neg hbad, if_neg hbad]
    push Not at hbad
    rcases hbad with ⟨hM, ht0, hk0, hb0⟩
    set h := Nat.clog 2 M
    set D := 2 ^ (k * t)
    set m := (M - k * h) / (k * b + D)
    set n₀ := k * m * b + m * D + k * h
    have hn0 : n₀ = shiftTestNumInputs k t b M := rfl
    by_cases hm2 : m < 2
    · rw [if_pos hm2, if_pos hm2]
    · rw [if_neg hm2, if_neg hm2]
      have hm : 2 ≤ m := by omega
      let rx : ℕ → ℕ → ℕ := fun off len =>
        readBigEndian len (fun idx => if hidx : idx < M then x ⟨idx, hidx⟩ else false) off
      let ry : ℕ → ℕ → ℕ := fun off len =>
        readBigEndian len (fun idx => if hidx : idx < M then y ⟨idx, hidx⟩ else false) off
      let shOffset := k * m * b + m * D
      have hsh : ∀ j : Fin k, rx (shOffset + j.val * h) h = ry (shOffset + j.val * h) h := by
        intro j
        apply readBigEndian_congr
        intro q hq
        have hlt : shOffset + j.val * h + q < n₀ := by
          have : j.val * h + q < k * h := by nlinarith [j.isLt]
          dsimp only [n₀, shOffset]
          omega
        split_ifs with hM1
        · exact hxy _ (hn0 ▸ hlt) hM1
        · rfl
      have hsv : (List.finRange k).all (fun j => decide (rx (shOffset + j.val * h) h < m)) =
          (List.finRange k).all (fun j => decide (ry (shOffset + j.val * h) h < m)) := by
        congr 1
        funext j
        rw [hsh j]
      have hchk : ∀ (j : Fin k) (blk : ℕ) (hblk : blk < m) (a : Fin (b / t)),
          rx ((j.val * m + blk) * b + a.val * t) t =
            ry ((j.val * m + blk) * b + a.val * t) t := by
        intro j blk hblk a
        apply readBigEndian_congr
        intro q hq
        have hlt : (j.val * m + blk) * b + a.val * t + q < n₀ := by
          have ha_lt : a.val * t + q < b := by
            rcases htb with ⟨R, hR⟩
            have haR : a.val < (t * R) / t := hR ▸ a.isLt
            rw [Nat.mul_div_cancel_left _ ht] at haR
            nlinarith
          have hjm : j.val * m + blk + 1 ≤ k * m := by nlinarith [j.isLt]
          have h1 : (j.val * m + blk) * b + b ≤ k * m * b := by nlinarith
          dsimp only [n₀]
          omega
        split_ifs with hM1
        · exact hxy _ (hn0 ▸ hlt) hM1
        · rfl
      rw [hsv]
      by_cases hsv_f : (!(List.finRange k).all
          (fun j => decide (ry (shOffset + j.val * h) h < m))) = true
      · rw [if_pos hsv_f, if_pos hsv_f]
      · rw [if_neg hsv_f, if_neg hsv_f]
        simp only [Bool.not_eq_true'] at hsv_f
        have hsv_true : ∀ j : Fin k, ry (shOffset + j.val * h) h < m := by
          have h1 := List.all_eq_true.mp (Bool.not_eq_false _ |>.mp hsv_f)
          intro j
          have := h1 j (List.mem_finRange j)
          rw [decide_eq_true_eq] at this
          exact this
        suffices ∀ (i : Fin m) (a : Fin (b / t)),
            (let addr := (List.finRange k).foldl (fun acc j =>
              let sj := rx (shOffset + j.val * h) h
              let blk := (i.val + sj) % m
              let blkOff := (j.val * m + blk) * b + a.val * t
              acc * 2 ^ t + rx blkOff t) 0
            let tblBitOff := k * m * b + i.val * D + addr
            if hbit : tblBitOff < M then x ⟨tblBitOff, hbit⟩ else false) =
            (let addr := (List.finRange k).foldl (fun acc j =>
              let sj := ry (shOffset + j.val * h) h
              let blk := (i.val + sj) % m
              let blkOff := (j.val * m + blk) * b + a.val * t
              acc * 2 ^ t + ry blkOff t) 0
            let tblBitOff := k * m * b + i.val * D + addr
            if hbit : tblBitOff < M then y ⟨tblBitOff, hbit⟩ else false) by
          congr 2; funext i; congr 2; funext a; exact this i a
        intro i a
        have hmpos : 0 < m := by omega
        have haddr_eq : (List.finRange k).foldl (fun acc j =>
              let sj := rx (shOffset + j.val * h) h
              let blk := (i.val + sj) % m
              let blkOff := (j.val * m + blk) * b + a.val * t
              acc * 2 ^ t + rx blkOff t) 0 =
            (List.finRange k).foldl (fun acc j =>
              let sj := ry (shOffset + j.val * h) h
              let blk := (i.val + sj) % m
              let blkOff := (j.val * m + blk) * b + a.val * t
              acc * 2 ^ t + ry blkOff t) 0 := by
          rw [foldl_base_two_pow, foldl_base_two_pow]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          rw [hsh j]
          exact hchk j ((i.val + ry (shOffset + j.val * h) h) % m) (Nat.mod_lt _ hmpos) a
        have haddr_lt : (List.finRange k).foldl (fun acc j =>
              let sj := ry (shOffset + j.val * h) h
              let blk := (i.val + sj) % m
              let blkOff := (j.val * m + blk) * b + a.val * t
              acc * 2 ^ t + ry blkOff t) 0 < D :=
          foldl_base_two_pow_lt _ (fun _ => readBigEndian_lt t _ _)
        rw [haddr_eq]
        set addr := (List.finRange k).foldl (fun acc j =>
          let sj := ry (shOffset + j.val * h) h
          let blk := (i.val + sj) % m
          let blkOff := (j.val * m + blk) * b + a.val * t
          acc * 2 ^ t + ry blkOff t) 0
        have htbl_lt : k * m * b + i.val * D + addr < n₀ := by
          have : i.val * D + addr < m * D := by nlinarith [i.isLt]
          dsimp only [n₀]; omega
        dsimp only
        split_ifs with hbit
        · exact hxy _ (hn0 ▸ htbl_lt) hbit
        · rfl

/-- Base-`2^t` digit reconstruction: summing `((v / 2 ^ ((k - 1 - j) * t)) % 2 ^ t)` weighted by
`2 ^ ((k - 1 - j) * t)` over `j : Fin k` recovers `v < 2 ^ (k * t)`. -/
private lemma base_two_pow_sum_eq (k t v : ℕ) (hv : v < 2 ^ (k * t)) :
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

private lemma shiftTableTest_eq_true_iff (k t b M : ℕ) (hM : 4 ≤ M) (ht : 1 ≤ t)
    (hk : 1 ≤ k) (hb : 1 ≤ b) (hm : 2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)))
    (x : Fin M → Bool)
    (hsh : ∀ j : Fin k, readBigEndian (Nat.clog 2 M)
      (fun q => if hq : q < M then x ⟨q, hq⟩ else false)
      (k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b +
        ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * 2 ^ (k * t) +
        j.val * Nat.clog 2 M) <
      (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) :
    let h := Nat.clog 2 M
    let D := 2 ^ (k * t)
    let m := (M - k * h) / (k * b + D)
    ShiftTableTest k t b M x = true ↔
      ∀ (i : Fin m) (a : Fin (b / t)),
        let addr := (List.finRange k).foldl (fun acc j =>
          let sj := readBigEndian h (fun q => if hq : q < M then x ⟨q, hq⟩ else false)
            (k * m * b + m * D + j.val * h)
          let blk := (i.val + sj) % m
          let blkOff := (j.val * m + blk) * b + a.val * t
          acc * 2 ^ t + readBigEndian t (fun q => if hq : q < M then x ⟨q, hq⟩ else false)
            blkOff) 0
        let tblBitOff := k * m * b + i.val * D + addr
        if hbit : tblBitOff < M then x ⟨tblBitOff, hbit⟩ = true else False := by
  dsimp only
  set h := Nat.clog 2 M
  set D := 2 ^ (k * t)
  set m := (M - k * h) / (k * b + D)
  unfold ShiftTableTest
  dsimp only
  have hbad : ¬ (M < 4 ∨ t = 0 ∨ k = 0 ∨ b = 0) := by omega
  have hm_not : ¬ m < 2 := by omega
  rw [if_neg hbad, if_neg hm_not]
  have hsv : (List.finRange k).all (fun j =>
      decide (readBigEndian h (fun q => if hq : q < M then x ⟨q, hq⟩ else false)
        (k * m * b + m * D + j.val * h) < m)) = true := by
    rw [List.all_eq_true]
    intro j _
    exact decide_eq_true (hsh j)
  rw [hsv, Bool.not_true, if_neg (by decide), List.all_eq_true]
  constructor
  · intro H i a
    have hH := (List.all_eq_true.mp (H i (List.mem_finRange i))) a (List.mem_finRange a)
    dsimp only [m, D, h]
    split_ifs at hH with hbit
    · rw [dif_pos hbit]; exact hH
  · intro H i _
    rw [List.all_eq_true]
    intro a _
    have hH := H i a
    dsimp only [m, D, h] at hH ⊢
    split_ifs with hbit
    · rw [dif_pos hbit] at hH; exact hH
    · rw [dif_neg hbit] at hH; exact False.elim hH

private lemma shiftTableTest_eq_false (k t b M : ℕ) (hM : 4 ≤ M) (ht : 1 ≤ t)
    (hk : 1 ≤ k) (hb : 1 ≤ b) (hm : 2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)))
    (x : Fin M → Bool) :
    let h := Nat.clog 2 M
    let D := 2 ^ (k * t)
    let m := (M - k * h) / (k * b + D)
    ((∃ j : Fin k, m ≤ readBigEndian h (fun q => if hq : q < M then x ⟨q, hq⟩ else false)
        (k * m * b + m * D + j.val * h)) ∨
      ((∀ j : Fin k, readBigEndian h (fun q => if hq : q < M then x ⟨q, hq⟩ else false)
          (k * m * b + m * D + j.val * h) < m) ∧
        ∃ (i : Fin m) (a : Fin (b / t)),
          let addr := (List.finRange k).foldl (fun acc j =>
            let sj := readBigEndian h (fun q => if hq : q < M then x ⟨q, hq⟩ else false)
              (k * m * b + m * D + j.val * h)
            let blk := (i.val + sj) % m
            let blkOff := (j.val * m + blk) * b + a.val * t
            acc * 2 ^ t + readBigEndian t (fun q => if hq : q < M then x ⟨q, hq⟩ else false)
              blkOff) 0
          let tblBitOff := k * m * b + i.val * D + addr
          if hbit : tblBitOff < M then x ⟨tblBitOff, hbit⟩ = false else True)) →
    ShiftTableTest k t b M x = false := by
  dsimp only
  set h := Nat.clog 2 M
  set D := 2 ^ (k * t)
  set m := (M - k * h) / (k * b + D)
  intro hcond
  rcases hcond with ⟨j, hj⟩ | ⟨hsh, i, a, ha⟩
  · unfold ShiftTableTest
    dsimp only
    have hbad : ¬ (M < 4 ∨ t = 0 ∨ k = 0 ∨ b = 0) := by omega
    have hm_not : ¬ m < 2 := by omega
    rw [if_neg hbad, if_neg hm_not]
    have hsv : (List.finRange k).all (fun j =>
        decide (readBigEndian h (fun q => if hq : q < M then x ⟨q, hq⟩ else false)
          (k * m * b + m * D + j.val * h) < m)) = false := by
      rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]
      intro H
      have := decide_eq_true_eq.mp (H j (List.mem_finRange j))
      omega
    rw [hsv, Bool.not_false, if_pos rfl]
  · by_contra hnt
    have htr : ShiftTableTest k t b M x = true := Bool.eq_true_of_not_eq_false hnt
    have hall := (shiftTableTest_eq_true_iff k t b M hM ht hk hb hm x hsh).mp htr i a
    dsimp only [m, D, h] at hall ha
    split_ifs at ha with hbit
    · rw [dif_pos hbit] at hall
      rw [hall] at ha
      exact Bool.false_ne_true ha.symm
    · rw [dif_neg hbit] at hall
      exact hall

private def bankX0 (k t b M : ℕ) : Fin M → Bool := fun p =>
  let m := (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))
  let D := 2 ^ (k * t)
  decide (k * m * b ≤ p.val ∧ p.val < k * m * b + m * D ∧ (p.val - k * m * b) % D = 0)

private def bankX1 (k t b M idx : ℕ) : Fin M → Bool := fun p =>
  if p.val = idx then true else bankX0 k t b M p

private lemma bankX0_eq_false_lt {k t b M : ℕ} (p : Fin M)
    (h : p.val < k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b) :
    bankX0 k t b M p = false := by
  unfold bankX0; dsimp only; rw [decide_eq_false_iff_not]; omega

private lemma bankX0_eq_false_ge {k t b M : ℕ} (p : Fin M)
    (h : k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b +
      ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * 2 ^ (k * t) ≤ p.val) :
    bankX0 k t b M p = false := by
  unfold bankX0; dsimp only; rw [decide_eq_false_iff_not]; omega

private lemma bankX0_accepts (k t b M : ℕ) (hM : 4 ≤ M) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hb : 1 ≤ b) (htb : t ∣ b) (hm : 2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) :
    ShiftTableTest k t b M (bankX0 k t b M) = true := by
  set h := Nat.clog 2 M
  set D := 2 ^ (k * t)
  set m := (M - k * h) / (k * b + D)
  have hm0 : 0 < m := by omega
  have hD0 : 0 < D := by positivity
  have hn0_le : k * m * b + m * D + k * h ≤ M := shiftTestNumInputs_le k t b M hk hb hm
  have hsh0 : ∀ j : Fin k, readBigEndian h
      (fun q => if hq : q < M then bankX0 k t b M ⟨q, hq⟩ else false)
      (k * m * b + m * D + j.val * h) < m := fun j => by
    rw [readBigEndian_false h _ _ (fun q hq => by
      split_ifs with hM1
      · exact bankX0_eq_false_ge ⟨_, hM1⟩ (by dsimp only [m, D, h]; omega)
      · rfl)]
    exact hm0
  refine (shiftTableTest_eq_true_iff k t b M hM ht hk hb hm (bankX0 k t b M) hsh0).mpr ?_
  intro i a
  have haddr0 : (List.finRange k).foldl (fun acc j =>
      let sj := readBigEndian h
        (fun q => if hq : q < M then bankX0 k t b M ⟨q, hq⟩ else false)
        (k * m * b + m * D + j.val * h)
      let blk := (i.val + sj) % m
      let blkOff := (j.val * m + blk) * b + a.val * t
      acc * 2 ^ t + readBigEndian t
        (fun q => if hq : q < M then bankX0 k t b M ⟨q, hq⟩ else false) blkOff) 0 = 0 := by
    rw [foldl_base_two_pow, zero_mul, zero_add]
    apply Finset.sum_eq_zero
    intro j _
    have hre : readBigEndian t
        (fun q => if hq : q < M then bankX0 k t b M ⟨q, hq⟩ else false)
        ((j.val * m + (i.val + readBigEndian h
          (fun q => if hq : q < M then bankX0 k t b M ⟨q, hq⟩ else false)
          (k * m * b + m * D + j.val * h)) % m) * b + a.val * t) = 0 := by
      apply readBigEndian_false
      intro q hq
      have ha_lt : a.val * t + q < b := by
        rcases htb with ⟨R, hR⟩
        have ha_fin : a.val < R :=
          Nat.lt_of_lt_of_eq a.isLt (by rw [hR, Nat.mul_div_cancel_left _ ht])
        have hlt_tr : a.val * t + q < t * R := by nlinarith
        exact hR ▸ hlt_tr
      have hblk_lt : (i.val + readBigEndian h
          (fun q => if hq : q < M then bankX0 k t b M ⟨q, hq⟩ else false)
          (k * m * b + m * D + j.val * h)) % m < m := Nat.mod_lt _ hm0
      have hlt : (j.val * m + (i.val + readBigEndian h
          (fun q => if hq : q < M then bankX0 k t b M ⟨q, hq⟩ else false)
          (k * m * b + m * D + j.val * h)) % m) * b + a.val * t + q < k * m * b := by
        have h1 : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m j.isLt
        rw [Nat.succ_mul] at h1
        have h2 : (j.val * m + (i.val + readBigEndian h
            (fun q => if hq : q < M then bankX0 k t b M ⟨q, hq⟩ else false)
            (k * m * b + m * D + j.val * h)) % m + 1) * b ≤ k * m * b :=
          Nat.mul_le_mul_right b (by omega)
        nlinarith
      split_ifs with hM1
      · exact bankX0_eq_false_lt ⟨_, hM1⟩ (by dsimp only [m]; exact hlt)
      · rfl
    rw [hre, zero_mul]
  rw [haddr0]
  have hi_lt : i.val < m := i.isLt
  have htbl_lt : k * m * b + i.val * D + 0 < M := by
    have : i.val * D < m * D := by nlinarith [hi_lt, hD0]
    omega
  rw [dif_pos htbl_lt]
  unfold bankX0
  dsimp only
  rw [decide_eq_true_eq]
  have hmD : i.val * D < m * D := by nlinarith [hi_lt, hD0]
  change k * m * b ≤ k * m * b + i.val * D + 0 ∧
    k * m * b + i.val * D + 0 < k * m * b + m * D ∧
    (k * m * b + i.val * D + 0 - k * m * b) % D = 0
  refine ⟨by omega, by omega, ?_⟩
  rw [show k * m * b + i.val * D + 0 - k * m * b = i.val * D by omega]
  exact Nat.mul_mod_left i.val D

private lemma bankX1_rejects (k t b M : ℕ) (hM : 4 ≤ M) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hb : 1 ≤ b) (htb : t ∣ b) (hm : 2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)))
    (idx : ℕ) (hidx : idx < k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b) :
    ShiftTableTest k t b M (bankX1 k t b M idx) = false := by
  set h := Nat.clog 2 M
  set D := 2 ^ (k * t)
  set m := (M - k * h) / (k * b + D)
  change idx < k * m * b at hidx
  have hm0 : 0 < m := by omega
  have hD0 : 0 < D := by positivity
  have hn0_le : k * m * b + m * D + k * h ≤ M := shiftTestNumInputs_le k t b M hk hb hm
  let j0 := idx / (m * b)
  let rem1 := idx % (m * b)
  let i0 := rem1 / b
  let bitOff := rem1 % b
  let a0 := bitOff / t
  let r0 := bitOff % t
  have hj0 : j0 < k := Nat.div_lt_of_lt_mul (by nlinarith)
  have hrem1 : rem1 < m * b := Nat.mod_lt _ (by positivity)
  have hi0 : i0 < m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hrem1)
  have hbitOff : bitOff < b := Nat.mod_lt _ hb
  have ha0 : a0 < b / t := by
    rcases htb with ⟨R, hR⟩
    rw [hR, Nat.mul_div_cancel_left _ ht]
    exact Nat.div_lt_of_lt_mul (by rw [hR] at hbitOff; linarith)
  have hr0 : r0 < t := Nat.mod_lt _ ht
  have hidx_eq : idx = (j0 * m + i0) * b + a0 * t + r0 := by
    have h1 := Nat.div_add_mod idx (m * b)
    have h2 := Nat.div_add_mod rem1 b
    have h3 := Nat.div_add_mod bitOff t
    dsimp only [j0, rem1, i0, bitOff, a0, r0] at *
    nlinarith
  apply shiftTableTest_eq_false k t b M hM ht hk hb hm (bankX1 k t b M idx)
  right
  have hsh_z : ∀ j : Fin k, readBigEndian h
      (fun q => if hq : q < M then bankX1 k t b M idx ⟨q, hq⟩ else false)
      (k * m * b + m * D + j.val * h) = 0 := fun j =>
    readBigEndian_false h _ _ (fun q hq => by
      split_ifs with hM1
      · have hne : k * m * b + m * D + j.val * h + q ≠ idx := by omega
        change (if k * m * b + m * D + j.val * h + q = idx then true else bankX0 _ _ _ _ _) =
          false
        rw [if_neg hne]
        exact bankX0_eq_false_ge ⟨_, hM1⟩ (by dsimp only [m, D, h]; omega)
      · rfl)
  have hsh1 : ∀ j : Fin k, readBigEndian h
      (fun q => if hq : q < M then bankX1 k t b M idx ⟨q, hq⟩ else false)
      (k * m * b + m * D + j.val * h) < m := fun j => by
    rw [hsh_z j]; exact hm0
  refine ⟨hsh1, ⟨i0, hi0⟩, ⟨a0, ha0⟩, ?_⟩
  set addr := (List.finRange k).foldl (fun acc j =>
    let sj := readBigEndian h
      (fun q => if hq : q < M then bankX1 k t b M idx ⟨q, hq⟩ else false)
      (k * m * b + m * D + j.val * h)
    let blk := (i0 + sj) % m
    let blkOff := (j.val * m + blk) * b + a0 * t
    acc * 2 ^ t + readBigEndian t
      (fun q => if hq : q < M then bankX1 k t b M idx ⟨q, hq⟩ else false) blkOff) 0
  have haddr_lt : addr < D := foldl_base_two_pow_lt _ (fun _ => readBigEndian_lt t _ _)
  have haddr_pos : 0 < addr := by
    dsimp only [addr]
    rw [foldl_base_two_pow, zero_mul, zero_add]
    have hsh_j0 : readBigEndian h
        (fun q => if hq : q < M then bankX1 k t b M idx ⟨q, hq⟩ else false)
        (k * m * b + m * D + j0 * h) = 0 := hsh_z ⟨j0, hj0⟩
    have hsgl : readBigEndian t
        (fun q => if hq : q < M then bankX1 k t b M idx ⟨q, hq⟩ else false)
        ((j0 * m + (i0 + readBigEndian h
          (fun q => if hq : q < M then bankX1 k t b M idx ⟨q, hq⟩ else false)
          (k * m * b + m * D + j0 * h)) % m) * b + a0 * t) = 2 ^ (t - 1 - r0) := by
      rw [hsh_j0, add_zero, Nat.mod_eq_of_lt hi0]
      apply readBigEndian_single t r0 hr0
      intro q hq
      have hlt : (j0 * m + i0) * b + a0 * t + q < k * m * b := by
        rcases htb with ⟨R, hR⟩
        have haR : a0 < R := by
          have := ha0; rw [hR, Nat.mul_div_cancel_left _ ht] at this; exact this
        have ha_lt : a0 * t + q < b := by rw [hR]; nlinarith
        have h1 : (j0 + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj0
        rw [Nat.succ_mul] at h1
        have h2 : (j0 * m + i0 + 1) * b ≤ k * m * b := Nat.mul_le_mul_right b (by omega)
        nlinarith
      have hltM : (j0 * m + i0) * b + a0 * t + q < M := by omega
      rw [dif_pos hltM]
      by_cases hqr : q = r0
      · subst hqr
        rw [decide_eq_true rfl]
        change (if (j0 * m + i0) * b + a0 * t + r0 = idx then true else _) = true
        rw [if_pos hidx_eq.symm]
      · rw [decide_eq_false hqr]
        change (if (j0 * m + i0) * b + a0 * t + q = idx then true else bankX0 _ _ _ _ _) = false
        rw [if_neg (by rw [hidx_eq]; omega)]
        exact bankX0_eq_false_lt ⟨_, hltM⟩ (by dsimp only [m, D, h]; exact hlt)
    have hj0_term : 0 < readBigEndian t
        (fun q => if hq : q < M then bankX1 k t b M idx ⟨q, hq⟩ else false)
        ((j0 * m + (i0 + readBigEndian h
          (fun q => if hq : q < M then bankX1 k t b M idx ⟨q, hq⟩ else false)
          (k * m * b + m * D + j0 * h)) % m) * b + a0 * t) *
        2 ^ ((k - 1 - j0) * t) := by
      rw [hsgl]; positivity
    have hle := Finset.single_le_sum (f := fun j : Fin k =>
      readBigEndian t
        (fun q => if hq : q < M then bankX1 k t b M idx ⟨q, hq⟩ else false)
        ((j.val * m + (i0 + readBigEndian h
          (fun q => if hq : q < M then bankX1 k t b M idx ⟨q, hq⟩ else false)
          (k * m * b + m * D + j.val * h)) % m) * b + a0 * t) *
        2 ^ ((k - 1 - j.val) * t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨j0, hj0⟩)
    exact lt_of_lt_of_le hj0_term hle
  have htbl_lt : k * m * b + i0 * D + addr < M := by
    have : i0 * D + addr < m * D := by nlinarith [hi0, hD0]
    omega
  rw [dif_pos htbl_lt]
  change (if k * m * b + i0 * D + addr = idx then true else bankX0 _ _ _ _ _) = false
  rw [if_neg (by omega)]
  unfold bankX0; dsimp only; rw [decide_eq_false_iff_not, not_and, not_and]
  intro _ _
  change ¬ ((k * m * b + i0 * D + addr - k * m * b) % D = 0)
  have hsub : k * m * b + i0 * D + addr - k * m * b = i0 * D + addr := by omega
  rw [hsub, add_comm (i0 * D) addr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt haddr_lt]
  omega

private lemma essential_bank_bit (k t b M : ℕ) (hM : 4 ≤ M) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hb : 1 ≤ b) (htb : t ∣ b) (hm : 2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)))
    (idx : ℕ) (hidx : idx < k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b) :
    ∃ (x0 x1 : Fin M → Bool),
      (∀ p : Fin M, p.val ≠ idx → x0 p = x1 p) ∧
      ShiftTableTest k t b M x0 = true ∧ ShiftTableTest k t b M x1 = false :=
  ⟨bankX0 k t b M, bankX1 k t b M idx, fun _ hp => (if_neg hp).symm,
    bankX0_accepts k t b M hM ht hk hb htb hm,
    bankX1_rejects k t b M hM ht hk hb htb hm idx hidx⟩

private def tblX1 (k t b M i0 addr0 idx : ℕ) : Fin M → Bool := fun p =>
  let m := (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))
  let D := 2 ^ (k * t)
  if p.val < k * m * b then
    let j := p.val / (m * b)
    let r1 := p.val % (m * b)
    let i := r1 / b
    let bo := r1 % b
    let q := bo % t
    decide (i = i0) && Nat.testBit ((addr0 / 2 ^ ((k - 1 - j) * t)) % 2 ^ t) (t - 1 - q)
  else if p.val < k * m * b + m * D then decide (p.val ≠ idx)
  else false

private def tblX0 (k t b M i0 addr0 idx : ℕ) : Fin M → Bool := fun p =>
  if p.val = idx then true else tblX1 k t b M i0 addr0 idx p

private lemma tblX1_eq_false_ge {k t b M i0 addr0 idx : ℕ} (p : Fin M)
    (hge : k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b +
      ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * 2 ^ (k * t) ≤ p.val) :
    tblX1 k t b M i0 addr0 idx p = false := by
  unfold tblX1; dsimp only
  rw [if_neg (by omega), if_neg (by omega)]

private lemma tblX0_eq_false_ge {k t b M i0 addr0 idx : ℕ} (p : Fin M)
    (hidx : p.val ≠ idx)
    (hge : k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b +
      ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * 2 ^ (k * t) ≤ p.val) :
    tblX0 k t b M i0 addr0 idx p = false := by
  unfold tblX0
  rw [if_neg hidx]
  exact tblX1_eq_false_ge p hge

private lemma tblX0_accepts (k t b M : ℕ) (hM : 4 ≤ M) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hb : 1 ≤ b) (hm : 2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)))
    (idx i0 addr0 : ℕ)
    (hlt : idx < k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b +
      ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * 2 ^ (k * t)) :
    ShiftTableTest k t b M (tblX0 k t b M i0 addr0 idx) = true := by
  set h := Nat.clog 2 M
  set D := 2 ^ (k * t)
  set m := (M - k * h) / (k * b + D)
  have hm0 : 0 < m := by omega
  have hD0 : 0 < D := by positivity
  have hn0_le : k * m * b + m * D + k * h ≤ M := shiftTestNumInputs_le k t b M hk hb hm
  have hsh0 : ∀ j : Fin k, readBigEndian h
      (fun q => if hq : q < M then tblX0 k t b M i0 addr0 idx ⟨q, hq⟩ else false)
      (k * m * b + m * D + j.val * h) < m := fun j => by
    rw [readBigEndian_false h _ _ (fun q hq => by
      split_ifs with hM1
      · have hne' : k * m * b + m * D + j.val * h + q ≠ idx := by
          dsimp only [m, D, h] at hlt ⊢; omega
        have hge' : k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b +
            ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * 2 ^ (k * t) ≤
            k * m * b + m * D + j.val * h + q := by
          dsimp only [m, D, h]; omega
        exact tblX0_eq_false_ge ⟨_, hM1⟩ hne' hge'
      · rfl)]
    exact hm0
  refine (shiftTableTest_eq_true_iff k t b M hM ht hk hb hm
    (tblX0 k t b M i0 addr0 idx) hsh0).mpr ?_
  intro i a
  set addr := (List.finRange k).foldl (fun acc j =>
    let sj := readBigEndian h
      (fun q => if hq : q < M then tblX0 k t b M i0 addr0 idx ⟨q, hq⟩ else false)
      (k * m * b + m * D + j.val * h)
    let blk := (i.val + sj) % m
    let blkOff := (j.val * m + blk) * b + a.val * t
    acc * 2 ^ t + readBigEndian t
      (fun q => if hq : q < M then tblX0 k t b M i0 addr0 idx ⟨q, hq⟩ else false) blkOff) 0
  have haddr_lt : addr < D := foldl_base_two_pow_lt _ (fun _ => readBigEndian_lt t _ _)
  have hi_lt : i.val < m := i.isLt
  have htbl_lt : k * m * b + i.val * D + addr < M := by
    have : i.val * D + addr < m * D := by nlinarith [hi_lt, hD0]
    omega
  rw [dif_pos htbl_lt]
  unfold tblX0; dsimp only
  by_cases hpi : k * m * b + i.val * D + addr = idx
  · dsimp only [m, D, h] at hpi
    exact if_pos hpi
  · dsimp only [m, D, h] at hpi
    rw [if_neg hpi]
    unfold tblX1; dsimp only
    have hmD_lt : i.val * D + addr < m * D := by nlinarith [hi_lt, hD0]
    dsimp only [m, D, h] at hmD_lt
    rw [if_neg (by dsimp only [m, D, h] at *; omega),
      if_pos (by dsimp only [m, D, h] at *; omega)]
    exact decide_eq_true hpi

private lemma tblX1_rejects (k t b M : ℕ) (hM : 4 ≤ M) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hb : 1 ≤ b) (htb : t ∣ b) (hm : 2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)))
    (idx i0 addr0 : ℕ)
    (hge : k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b ≤ idx)
    (hlt : idx < k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b +
      ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * 2 ^ (k * t))
    (hi0 : i0 < (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)))
    (haddr0 : addr0 < 2 ^ (k * t))
    (hidx_eq : idx = k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b +
      i0 * 2 ^ (k * t) + addr0) :
    ShiftTableTest k t b M (tblX1 k t b M i0 addr0 idx) = false := by
  set h := Nat.clog 2 M
  set D := 2 ^ (k * t)
  set m := (M - k * h) / (k * b + D)
  have hm0 : 0 < m := by omega
  have hD0 : 0 < D := by positivity
  have hn0_le : k * m * b + m * D + k * h ≤ M := shiftTestNumInputs_le k t b M hk hb hm
  have hRb : 1 ≤ b / t := by
    rcases htb with ⟨R, rfl⟩
    rw [Nat.mul_div_cancel_left _ ht]
    nlinarith
  apply shiftTableTest_eq_false k t b M hM ht hk hb hm (tblX1 k t b M i0 addr0 idx)
  right
  have hsh_z : ∀ j : Fin k, readBigEndian h
      (fun q => if hq : q < M then tblX1 k t b M i0 addr0 idx ⟨q, hq⟩ else false)
      (k * m * b + m * D + j.val * h) = 0 := fun j =>
    readBigEndian_false h _ _ (fun q hq => by
      split_ifs with hM1
      · exact tblX1_eq_false_ge ⟨_, hM1⟩ (by dsimp only [m, D, h]; omega)
      · rfl)
  have hsh1 : ∀ j : Fin k, readBigEndian h
      (fun q => if hq : q < M then tblX1 k t b M i0 addr0 idx ⟨q, hq⟩ else false)
      (k * m * b + m * D + j.val * h) < m := fun j => by
    rw [hsh_z j]; exact hm0
  refine ⟨hsh1, ⟨i0, hi0⟩, ⟨0, hRb⟩, ?_⟩
  set addr := (List.finRange k).foldl (fun acc j =>
    let sj := readBigEndian h
      (fun q => if hq : q < M then tblX1 k t b M i0 addr0 idx ⟨q, hq⟩ else false)
      (k * m * b + m * D + j.val * h)
    let blk := (i0 + sj) % m
    let blkOff := (j.val * m + blk) * b + 0 * t
    acc * 2 ^ t + readBigEndian t
      (fun q => if hq : q < M then tblX1 k t b M i0 addr0 idx ⟨q, hq⟩ else false) blkOff) 0
  have haddr_eq : addr = addr0 := by
    dsimp only [addr]
    rw [foldl_base_two_pow, zero_mul, zero_add]
    have hchunk : ∀ j : Fin k,
        readBigEndian t
          (fun q => if hq : q < M then tblX1 k t b M i0 addr0 idx ⟨q, hq⟩ else false)
          ((j.val * m + (i0 + readBigEndian h
            (fun q => if hq : q < M then tblX1 k t b M i0 addr0 idx ⟨q, hq⟩ else false)
            (k * m * b + m * D + j.val * h)) % m) * b + 0 * t) =
          (addr0 / 2 ^ ((k - 1 - j.val) * t)) % 2 ^ t := by
      intro j
      rw [hsh_z j, add_zero, Nat.mod_eq_of_lt hi0, zero_mul, add_zero]
      let v := (addr0 / 2 ^ ((k - 1 - j.val) * t)) % 2 ^ t
      have hv : v < 2 ^ t := Nat.mod_lt _ (Nat.two_pow_pos t)
      have hcongr : readBigEndian t
          (fun q => if hq : q < M then tblX1 k t b M i0 addr0 idx ⟨q, hq⟩ else false)
          ((j.val * m + i0) * b) =
          readBigEndian t (fun q =>
            if (j.val * m + i0) * b ≤ q ∧ q < (j.val * m + i0) * b + t then
              Nat.testBit v (t - 1 - (q - (j.val * m + i0) * b)) else false)
            ((j.val * m + i0) * b) := by
        apply readBigEndian_congr
        intro q hq
        have hqb : q < b := by
          rcases htb with ⟨R, hR⟩
          have : 1 ≤ R := by rw [hR, Nat.mul_div_cancel_left _ ht] at hRb; exact hRb
          nlinarith
        have hlt2 : (j.val * m + i0) * b + q < k * m * b := by
          have hi0_lt : i0 < m := hi0
          have h1 : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m j.isLt
          rw [Nat.succ_mul] at h1
          have h2 : (j.val * m + i0 + 1) * b ≤ k * m * b := by
            apply Nat.mul_le_mul_right b
            omega
          nlinarith
        have hltM : (j.val * m + i0) * b + q < M := by omega
        have hcond : (j.val * m + i0) * b ≤ (j.val * m + i0) * b + q ∧
            (j.val * m + i0) * b + q < (j.val * m + i0) * b + t := by omega
        rw [dif_pos hltM, if_pos hcond]
        unfold tblX1; dsimp only
        rw [if_pos (by dsimp only [m, D, h] at hlt2; exact hlt2)]
        have hi0_m : i0 < m := hi0
        have h1 : ((j.val * m + i0) * b + q) / (m * b) = j.val := by
          have hsp : (j.val * m + i0) * b + q = j.val * (m * b) + (i0 * b + q) := by ring
          rw [hsp, add_comm, Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt (by nlinarith), zero_add]
        have h2 : ((j.val * m + i0) * b + q) % (m * b) = i0 * b + q := by
          have hsp : (j.val * m + i0) * b + q = j.val * (m * b) + (i0 * b + q) := by ring
          rw [hsp, mul_comm j.val (m * b), Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by nlinarith)]
        have h3 : (i0 * b + q) / b = i0 := by
          rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hqb, zero_add]
        have h4 : (i0 * b + q) % b = q := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hqb]
        have h5 : q % t = q := Nat.mod_eq_of_lt hq
        change (decide ((((j.val * m + i0) * b + q) % (m * b)) / b = i0) &&
            Nat.testBit ((addr0 / 2 ^ ((k - 1 - ((j.val * m + i0) * b + q) / (m * b)) * t)) %
              2 ^ t) (t - 1 - (((j.val * m + i0) * b + q) % (m * b) % b % t))) =
          Nat.testBit v (t - 1 - (((j.val * m + i0) * b + q) - (j.val * m + i0) * b))
        rw [h1, h2, h3, h4, h5]
        simp [v]
      rw [hcongr, readBigEndian_testBit t v hv]
    simp only [hchunk]
    exact base_two_pow_sum_eq k t addr0 haddr0
  rw [haddr_eq]
  dsimp only
  rw [← hidx_eq]
  have hidxM : idx < M := by dsimp only [m, D, h] at hlt hn0_le; omega
  rw [dif_pos hidxM]
  unfold tblX1; dsimp only
  rw [if_neg (by dsimp only [m, D, h] at hge; omega),
    if_pos (by dsimp only [m, D, h] at hlt; omega), decide_eq_false_iff_not]
  exact not_not.mpr rfl

private lemma essential_tbl_bit (k t b M : ℕ) (hM : 4 ≤ M) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hb : 1 ≤ b) (htb : t ∣ b) (hm : 2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)))
    (idx : ℕ) (hge : k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b ≤ idx)
    (hlt : idx < k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b +
      ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * 2 ^ (k * t)) :
    ∃ (x0 x1 : Fin M → Bool),
      (∀ p : Fin M, p.val ≠ idx → x0 p = x1 p) ∧
      ShiftTableTest k t b M x0 = true ∧ ShiftTableTest k t b M x1 = false := by
  set h := Nat.clog 2 M
  set D := 2 ^ (k * t)
  set m := (M - k * h) / (k * b + D)
  let off := idx - k * m * b
  let i0 := off / D
  let addr0 := off % D
  have hoff : off < m * D := by omega
  have hD0 : 0 < D := by positivity
  have hi0 : i0 < m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hoff)
  have haddr0 : addr0 < D := Nat.mod_lt _ hD0
  have hidx_eq : idx = k * m * b + i0 * D + addr0 := by
    have hdm := Nat.div_add_mod off D
    have hi0D : D * i0 = i0 * D := mul_comm D i0
    dsimp only [i0, addr0, off] at *
    omega
  exact ⟨tblX0 k t b M i0 addr0 idx, tblX1 k t b M i0 addr0 idx,
    fun p hp => by unfold tblX0; exact if_neg hp,
    tblX0_accepts k t b M hM ht hk hb hm idx i0 addr0 hlt,
    tblX1_rejects k t b M hM ht hk hb htb hm idx i0 addr0 hge hlt hi0 haddr0 hidx_eq⟩

private def shiftX0 (k t b M j0 sStar : ℕ) : Fin M → Bool := fun p =>
  let m := (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))
  let D := 2 ^ (k * t)
  if p.val = (j0 * m + sStar) * b then true
  else decide (k * m * b ≤ p.val ∧ p.val < k * m * b + m * D ∧
    (m ≤ (p.val - k * m * b) / D ∨ D ≤ p.val - k * m * b ∨
      (p.val - k * m * b) % D = 0))

private def shiftX1 (k t b M j0 sStar idx : ℕ) : Fin M → Bool := fun p =>
  if p.val = idx then true else shiftX0 k t b M j0 sStar p

private lemma shiftX0_eq_false_of_lt {k t b M j0 sStar : ℕ} (p : Fin M)
    (hlt : p.val < k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b)
    (hne : p.val ≠ (j0 * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) + sStar) * b) :
    shiftX0 k t b M j0 sStar p = false := by
  unfold shiftX0
  dsimp only
  rw [if_neg hne, decide_eq_false_iff_not]
  omega

private lemma shiftX0_eq_false_of_ge {k t b M j0 sStar : ℕ} (p : Fin M)
    (hge : k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b +
      ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * 2 ^ (k * t) ≤ p.val)
    (hne : p.val ≠ (j0 * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) + sStar) * b) :
    shiftX0 k t b M j0 sStar p = false := by
  unfold shiftX0
  dsimp only
  rw [if_neg hne, decide_eq_false_iff_not]
  omega

private lemma shiftX0_eq_true_of_bank {k t b M j0 sStar : ℕ} (p : Fin M)
    (heq : p.val = (j0 * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) + sStar) * b) :
    shiftX0 k t b M j0 sStar p = true := by
  unfold shiftX0
  dsimp only
  exact if_pos heq

private lemma shiftX1_eq_true {k t b M j0 sStar idx : ℕ} (p : Fin M) (h : p.val = idx) :
    shiftX1 k t b M j0 sStar idx p = true :=
  if_pos h

private lemma shiftX1_eq_shiftX0 {k t b M j0 sStar idx : ℕ} (p : Fin M) (h : p.val ≠ idx) :
    shiftX1 k t b M j0 sStar idx p = shiftX0 k t b M j0 sStar p :=
  if_neg h

private lemma shiftX0_accepts (k t b M : ℕ) (hM : 4 ≤ M) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hb : 1 ≤ b) (htb : t ∣ b) (hm : 2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)))
    (j0 sStar : ℕ) (hj0 : j0 < k) (hs_pos : 0 < sStar)
    (hs : sStar < (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) :
    ShiftTableTest k t b M (shiftX0 k t b M j0 sStar) = true := by
  set h := Nat.clog 2 M
  set D := 2 ^ (k * t)
  set m := (M - k * h) / (k * b + D)
  have hm0 : 0 < m := by omega
  have hD0 : 0 < D := by positivity
  have hn0_le : k * m * b + m * D + k * h ≤ M := shiftTestNumInputs_le k t b M hk hb hm
  have hjm_lt : j0 * m + sStar < k * m := by
    have h1 : (j0 + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj0
    linarith
  have hbank_lt : (j0 * m + sStar) * b < k * m * b := Nat.mul_lt_mul_of_pos_right hjm_lt hb
  have hsh_z : ∀ j : Fin k, readBigEndian h
      (fun q => if hq : q < M then shiftX0 k t b M j0 sStar ⟨q, hq⟩ else false)
      (k * m * b + m * D + j.val * h) = 0 := fun j =>
    readBigEndian_false h _ _ (fun q hq => by
      split_ifs with hM1
      · have hge' : k * m * b + m * D ≤ k * m * b + m * D + j.val * h + q := by omega
        have hne' : k * m * b + m * D + j.val * h + q ≠ (j0 * m + sStar) * b := by omega
        exact shiftX0_eq_false_of_ge ⟨_, hM1⟩ (by dsimp only [m, D, h] at hge'; exact hge')
          (by dsimp only [m, D, h] at hne'; exact hne')
      · rfl)
  have hsh0 : ∀ j : Fin k, readBigEndian h
      (fun q => if hq : q < M then shiftX0 k t b M j0 sStar ⟨q, hq⟩ else false)
      (k * m * b + m * D + j.val * h) < m := fun j => by
    rw [hsh_z j]; exact hm0
  refine (shiftTableTest_eq_true_iff k t b M hM ht hk hb hm (shiftX0 k t b M j0 sStar) hsh0).mpr ?_
  intro i a
  by_cases hi : i.val = 0
  · have haddr0 : (List.finRange k).foldl (fun acc j =>
        let sj := readBigEndian h
          (fun q => if hq : q < M then shiftX0 k t b M j0 sStar ⟨q, hq⟩ else false)
          (k * m * b + m * D + j.val * h)
        let blk := (i.val + sj) % m
        let blkOff := (j.val * m + blk) * b + a.val * t
        acc * 2 ^ t + readBigEndian t
          (fun q => if hq : q < M then shiftX0 k t b M j0 sStar ⟨q, hq⟩ else false)
          blkOff) 0 = 0 := by
      rw [foldl_base_two_pow, zero_mul, zero_add]
      apply Finset.sum_eq_zero
      intro j _
      rw [hsh_z j, hi, zero_add, Nat.zero_mod]
      have hre : readBigEndian t
          (fun q => if hq : q < M then shiftX0 k t b M j0 sStar ⟨q, hq⟩ else false)
          ((j.val * m + 0) * b + a.val * t) = 0 := by
        apply readBigEndian_false
        intro q hq
        have ha_lt : a.val * t + q < b := by
          rcases htb with ⟨R, hR⟩
          have ha_fin : a.val < R :=
            Nat.lt_of_lt_of_eq a.isLt (by rw [hR, Nat.mul_div_cancel_left _ ht])
          have hlt_tr : a.val * t + q < t * R := by nlinarith
          exact hR ▸ hlt_tr
        have hlt2 : (j.val * m + 0) * b + a.val * t + q < k * m * b := by
          have h1 : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m j.isLt
          rw [Nat.succ_mul] at h1
          have h2 : (j.val * m + 1) * b ≤ k * m * b := Nat.mul_le_mul_right b (by omega)
          nlinarith
        have hne : (j.val * m + 0) * b + a.val * t + q ≠ (j0 * m + sStar) * b := by
          intro heq
          have hdiv : ((j.val * m + 0) * b + a.val * t + q) / b = j.val * m := by
            rw [add_assoc, add_comm, Nat.add_mul_div_right _ _ hb,
              Nat.div_eq_of_lt (by nlinarith), zero_add, add_zero]
          rw [heq, Nat.mul_div_cancel _ hb] at hdiv
          have hmod : j.val * m % m = (j0 * m + sStar) % m := congrArg (· % m) hdiv.symm
          rw [Nat.mul_mod_left, mul_comm j0 m, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by dsimp only [m, D, h] at *; exact hs)] at hmod
          omega
        split_ifs with hM1
        · exact shiftX0_eq_false_of_lt ⟨_, hM1⟩ (by dsimp only [m, D, h] at hlt2; exact hlt2)
            (by dsimp only [m, D, h] at hne; exact hne)
        · rfl
      rw [hre, zero_mul]
    rw [haddr0, hi, zero_mul, add_zero]
    have hmD1 : 1 ≤ m * D := by nlinarith [hm0, hD0]
    have hlt2 : k * m * b < M := by omega
    rw [dif_pos (by dsimp only [m, D, h] at hlt2; exact hlt2)]
    unfold shiftX0; dsimp only
    have hne_bk0 : k * m * b ≠ (j0 * m + sStar) * b := by omega
    rw [if_neg (by dsimp only [m, D, h] at hne_bk0; exact hne_bk0), decide_eq_true_eq]
    change k * m * b ≤ k * m * b ∧ k * m * b < k * m * b + m * D ∧
      (m ≤ (k * m * b - k * m * b) / D ∨ D ≤ k * m * b - k * m * b ∨
        (k * m * b - k * m * b) % D = 0)
    refine ⟨le_rfl, by nlinarith [hm0, hD0], Or.inr (Or.inr (by simp))⟩
  · set addr := (List.finRange k).foldl (fun acc j =>
      let sj := readBigEndian h
        (fun q => if hq : q < M then shiftX0 k t b M j0 sStar ⟨q, hq⟩ else false)
        (k * m * b + m * D + j.val * h)
      let blk := (i.val + sj) % m
      let blkOff := (j.val * m + blk) * b + a.val * t
      acc * 2 ^ t + readBigEndian t
        (fun q => if hq : q < M then shiftX0 k t b M j0 sStar ⟨q, hq⟩ else false) blkOff) 0
    have haddr_lt : addr < D := foldl_base_two_pow_lt _ (fun _ => readBigEndian_lt t _ _)
    have hi_lt : i.val < m := i.isLt
    have htbl_lt : k * m * b + i.val * D + addr < M := by
      have : i.val * D + addr < m * D := by nlinarith [hi_lt, hD0]
      omega
    rw [dif_pos htbl_lt]
    unfold shiftX0; dsimp only
    have hne_bk : k * m * b + i.val * D + addr ≠ (j0 * m + sStar) * b := by omega
    rw [if_neg (by dsimp only [m, D, h] at hne_bk; exact hne_bk), decide_eq_true_eq]
    have hDi : D ≤ i.val * D := Nat.le_mul_of_pos_left D (by omega)
    change k * m * b ≤ k * m * b + i.val * D + addr ∧
      k * m * b + i.val * D + addr < k * m * b + m * D ∧
      (m ≤ (k * m * b + i.val * D + addr - k * m * b) / D ∨
        D ≤ k * m * b + i.val * D + addr - k * m * b ∨
        (k * m * b + i.val * D + addr - k * m * b) % D = 0)
    refine ⟨by omega, by nlinarith [hi_lt, hD0], Or.inr (Or.inl ?_)⟩
    have hsub : k * m * b + i.val * D + addr - k * m * b = i.val * D + addr := by omega
    rw [hsub]; omega

private lemma shiftX1_rejects (k t b M : ℕ) (hM : 4 ≤ M) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hb : 1 ≤ b) (htb : t ∣ b) (hm : 2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)))
    (idx j0 bitOff sStar : ℕ) (hj0 : j0 < k) (hbitOff : bitOff < Nat.clog 2 M)
    (hidx_eq : idx = k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b +
      ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * 2 ^ (k * t) +
      j0 * Nat.clog 2 M + bitOff)
    (hs : sStar < (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)))
    (hs_eq : sStar = 2 ^ (Nat.clog 2 M - 1 - bitOff)) :
    ShiftTableTest k t b M (shiftX1 k t b M j0 sStar idx) = false := by
  set h := Nat.clog 2 M
  set D := 2 ^ (k * t)
  set m := (M - k * h) / (k * b + D)
  have hm0 : 0 < m := by omega
  have hD0 : 0 < D := by positivity
  have hh0 : 0 < h := Nat.clog_pos (by decide) (by omega)
  have hn0_le : k * m * b + m * D + k * h ≤ M := shiftTestNumInputs_le k t b M hk hb hm
  have hRb : 1 ≤ b / t := by
    rcases htb with ⟨R, hR⟩
    rw [hR, Nat.mul_div_cancel_left _ ht]; rw [hR] at hb; nlinarith
  have hj0_le : (j0 + 1) * h ≤ k * h := Nat.mul_le_mul_right h hj0
  rw [Nat.succ_mul] at hj0_le
  have hjm_lt : j0 * m + sStar < k * m := by
    have h1 : (j0 + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj0
    linarith
  have hbank_lt : (j0 * m + sStar) * b < k * m * b := Nat.mul_lt_mul_of_pos_right hjm_lt hb
  apply shiftTableTest_eq_false k t b M hM ht hk hb hm (shiftX1 k t b M j0 sStar idx)
  right
  have hsh1_j0 : readBigEndian h
      (fun q => if hq : q < M then shiftX1 k t b M j0 sStar idx ⟨q, hq⟩ else false)
      (k * m * b + m * D + j0 * h) = sStar := by
    conv_rhs => rw [hs_eq]
    apply readBigEndian_single h bitOff hbitOff
    intro q hq
    have hlt2 : k * m * b + m * D + j0 * h + q < k * m * b + m * D + k * h := by omega
    have hltM : k * m * b + m * D + j0 * h + q < M := by omega
    rw [dif_pos hltM]
    by_cases hqb : q = bitOff
    · subst hqb
      rw [decide_eq_true rfl]
      exact shiftX1_eq_true ⟨_, hltM⟩ (by dsimp only [m, D, h]; exact hidx_eq.symm)
    · have hne_idx : k * m * b + m * D + j0 * h + q ≠ idx := by
        intro heq
        have h1 : k * m * b + m * D + j0 * h + q = k * m * b + m * D + j0 * h + bitOff := by
          calc k * m * b + m * D + j0 * h + q = idx := heq
            _ = k * m * b + m * D + j0 * h + bitOff := hidx_eq
        omega
      have hge' : k * m * b + m * D ≤ k * m * b + m * D + j0 * h + q := by omega
      have hne_bk : k * m * b + m * D + j0 * h + q ≠ (j0 * m + sStar) * b := by omega
      rw [decide_eq_false hqb, shiftX1_eq_shiftX0 ⟨_, hltM⟩ hne_idx]
      exact shiftX0_eq_false_of_ge ⟨_, hltM⟩ (by dsimp only [m, D, h] at hge'; exact hge')
        (by dsimp only [m, D, h] at hne_bk; exact hne_bk)
  have hsh1_ne : ∀ j : Fin k, j.val ≠ j0 → readBigEndian h
      (fun q => if hq : q < M then shiftX1 k t b M j0 sStar idx ⟨q, hq⟩ else false)
      (k * m * b + m * D + j.val * h) = 0 := fun j hj =>
    readBigEndian_false h _ _ (fun q hq => by
      split_ifs with hM1
      · have hne : k * m * b + m * D + j.val * h + q ≠ idx := by
          dsimp only [m, D, h] at *
          rw [hidx_eq]; intro heq
          have hdiv : (j.val * Nat.clog 2 M + q) / Nat.clog 2 M =
              (j0 * Nat.clog 2 M + bitOff) / Nat.clog 2 M :=
            congrArg (· / Nat.clog 2 M) (by omega)
          rw [add_comm (j.val * Nat.clog 2 M), Nat.add_mul_div_right _ _ hh0,
            Nat.div_eq_of_lt hq, zero_add,
            add_comm (j0 * Nat.clog 2 M), Nat.add_mul_div_right _ _ hh0,
            Nat.div_eq_of_lt hbitOff, zero_add] at hdiv
          exact hj hdiv
        have hge' : k * m * b + m * D ≤ k * m * b + m * D + j.val * h + q := by omega
        have hne_bk : k * m * b + m * D + j.val * h + q ≠ (j0 * m + sStar) * b := by omega
        rw [shiftX1_eq_shiftX0 ⟨_, hM1⟩ hne]
        exact shiftX0_eq_false_of_ge ⟨_, hM1⟩ (by dsimp only [m, D, h] at hge'; exact hge')
          (by dsimp only [m, D, h] at hne_bk; exact hne_bk)
      · rfl)
  have hsh1 : ∀ j : Fin k, readBigEndian h
      (fun q => if hq : q < M then shiftX1 k t b M j0 sStar idx ⟨q, hq⟩ else false)
      (k * m * b + m * D + j.val * h) < m := fun j => by
    by_cases hj : j.val = j0
    · rw [hj, hsh1_j0]; exact hs
    · rw [hsh1_ne j hj]; exact hm0
  refine ⟨hsh1, ⟨0, hm0⟩, ⟨0, hRb⟩, ?_⟩
  set addr := (List.finRange k).foldl (fun acc j =>
    let sj := readBigEndian h
      (fun q => if hq : q < M then shiftX1 k t b M j0 sStar idx ⟨q, hq⟩ else false)
      (k * m * b + m * D + j.val * h)
    let blk := (0 + sj) % m
    let blkOff := (j.val * m + blk) * b + 0 * t
    acc * 2 ^ t + readBigEndian t
      (fun q => if hq : q < M then shiftX1 k t b M j0 sStar idx ⟨q, hq⟩ else false) blkOff) 0
  have haddr_lt : addr < D := foldl_base_two_pow_lt _ (fun _ => readBigEndian_lt t _ _)
  have haddr_pos : 0 < addr := by
    dsimp only [addr]
    rw [foldl_base_two_pow, zero_mul, zero_add]
    have hrb_j0 : readBigEndian t
        (fun q => if hq : q < M then shiftX1 k t b M j0 sStar idx ⟨q, hq⟩ else false)
        ((j0 * m + (0 + readBigEndian h
          (fun q => if hq : q < M then shiftX1 k t b M j0 sStar idx ⟨q, hq⟩ else false)
          (k * m * b + m * D + j0 * h)) % m) * b + 0 * t) = 2 ^ (t - 1 - 0) := by
      rw [hsh1_j0, zero_add, Nat.mod_eq_of_lt hs, zero_mul, add_zero]
      apply readBigEndian_single t 0 ht
      intro q hq
      have hqb : q < b := by
        rcases htb with ⟨R, hR⟩
        have h1R : 1 ≤ R := by rw [hR, Nat.mul_div_cancel_left _ ht] at hRb; exact hRb
        rw [hR]; nlinarith
      have hlt2 : (j0 * m + sStar) * b + q < k * m * b := by
        have : (j0 * m + sStar + 1) * b ≤ k * m * b := Nat.mul_le_mul_right b hjm_lt
        nlinarith
      have hltM : (j0 * m + sStar) * b + q < M := by omega
      rw [dif_pos hltM]
      by_cases hq0 : q = 0
      · subst hq0
        have hne0 : (j0 * m + sStar) * b + 0 ≠ idx := by omega
        rw [shiftX1_eq_shiftX0 ⟨_, hltM⟩ hne0]
        exact shiftX0_eq_true_of_bank ⟨_, hltM⟩ (by dsimp only [m, D, h]; rfl)
      · have hne_idx : (j0 * m + sStar) * b + q ≠ idx := by omega
        have hne_bank : (j0 * m + sStar) * b + q ≠ (j0 * m + sStar) * b := by omega
        rw [shiftX1_eq_shiftX0 ⟨_, hltM⟩ hne_idx, decide_eq_false hq0]
        exact shiftX0_eq_false_of_lt ⟨_, hltM⟩ (by dsimp only [m, D, h]; exact hlt2)
          (by dsimp only [m, D, h]; exact hne_bank)
    have hj0_pos : 0 < readBigEndian t
        (fun q => if hq : q < M then shiftX1 k t b M j0 sStar idx ⟨q, hq⟩ else false)
        ((j0 * m + (0 + readBigEndian h
          (fun q => if hq : q < M then shiftX1 k t b M j0 sStar idx ⟨q, hq⟩ else false)
          (k * m * b + m * D + j0 * h)) % m) * b + 0 * t) *
        2 ^ ((k - 1 - j0) * t) := by
      rw [hrb_j0]; positivity
    have hle := Finset.single_le_sum (f := fun j : Fin k =>
      readBigEndian t
        (fun q => if hq : q < M then shiftX1 k t b M j0 sStar idx ⟨q, hq⟩ else false)
        ((j.val * m + (0 + readBigEndian h
          (fun q => if hq : q < M then shiftX1 k t b M j0 sStar idx ⟨q, hq⟩ else false)
          (k * m * b + m * D + j.val * h)) % m) * b + 0 * t) *
        2 ^ ((k - 1 - j.val) * t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨j0, hj0⟩)
    exact lt_of_lt_of_le hj0_pos hle
  have hmD : D ≤ m * D := Nat.le_mul_of_pos_left D hm0
  have htbl_lt : k * m * b + 0 * D + addr < M := by omega
  rw [dif_pos htbl_lt]
  have hne_idx : k * m * b + 0 * D + addr ≠ idx := by omega
  have hne_bank : k * m * b + 0 * D + addr ≠ (j0 * m + sStar) * b := by omega
  rw [shiftX1_eq_shiftX0 ⟨_, htbl_lt⟩ hne_idx]
  unfold shiftX0; dsimp only
  rw [if_neg hne_bank, decide_eq_false_iff_not, not_and, not_and]
  intro _ _
  change ¬ (m ≤ (k * m * b + 0 * D + addr - k * m * b) / D ∨
    D ≤ k * m * b + 0 * D + addr - k * m * b ∨
    (k * m * b + 0 * D + addr - k * m * b) % D = 0)
  have hsub : k * m * b + 0 * D + addr - k * m * b = addr := by omega
  rw [hsub, Nat.div_eq_of_lt haddr_lt, Nat.mod_eq_of_lt haddr_lt]
  omega

private lemma essential_shift_bit (k t b M : ℕ) (hM : 4 ≤ M) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hb : 1 ≤ b) (htb : t ∣ b) (hm : 2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)))
    (idx : ℕ) (hge : k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b +
      ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * 2 ^ (k * t) ≤ idx)
    (hlt : idx < shiftTestNumInputs k t b M) :
    ∃ (x0 x1 : Fin M → Bool),
      (∀ p : Fin M, p.val ≠ idx → x0 p = x1 p) ∧
      ShiftTableTest k t b M x0 = true ∧ ShiftTableTest k t b M x1 = false := by
  set h := Nat.clog 2 M
  set D := 2 ^ (k * t)
  set m := (M - k * h) / (k * b + D)
  have hm0 : 0 < m := by omega
  have hD0 : 0 < D := by positivity
  have hn0 : shiftTestNumInputs k t b M = k * m * b + m * D + k * h := rfl
  rw [hn0] at hlt
  have hn0_le : k * m * b + m * D + k * h ≤ M := shiftTestNumInputs_le k t b M hk hb hm
  let off := idx - (k * m * b + m * D)
  let j0 := off / h
  let bitOff := off % h
  have hoff : off < k * h := by omega
  have hh0 : 0 < h := Nat.clog_pos (by decide) (by omega)
  have hj0 : j0 < k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hoff)
  have hj0_le : (j0 + 1) * h ≤ k * h := Nat.mul_le_mul_right h hj0
  rw [Nat.succ_mul] at hj0_le
  have hbitOff : bitOff < h := Nat.mod_lt _ hh0
  have hidx_eq : idx = k * m * b + m * D + j0 * h + bitOff := by
    have hdm := Nat.div_add_mod off h
    have hj0h : h * j0 = j0 * h := mul_comm h j0
    dsimp only [j0, bitOff, off] at *
    omega
  let sStar := 2 ^ (h - 1 - bitOff)
  by_cases hs : m ≤ sStar
  · let x0 : Fin M → Bool := fun p =>
      decide (k * m * b ≤ p.val ∧ p.val < k * m * b + m * D)
    let x1 : Fin M → Bool := fun p => if p.val = idx then true else x0 p
    refine ⟨x0, x1, fun p hp => by simp [x1, hp], ?_, ?_⟩
    · have hsh0 : ∀ j : Fin k,
          readBigEndian h (fun q => if hq : q < M then x0 ⟨q, hq⟩ else false)
            (k * m * b + m * D + j.val * h) < m := fun j => by
        rw [readBigEndian_false h _ _ (fun q hq => by
          split_ifs with hM1
          · simp [x0]; omega
          · rfl)]
        exact hm0
      refine (shiftTableTest_eq_true_iff k t b M hM ht hk hb hm x0 hsh0).mpr ?_
      intro i a
      set addr := (List.finRange k).foldl (fun acc j =>
        let sj := readBigEndian h (fun q => if hq : q < M then x0 ⟨q, hq⟩ else false)
          (k * m * b + m * D + j.val * h)
        let blk := (i.val + sj) % m
        let blkOff := (j.val * m + blk) * b + a.val * t
        acc * 2 ^ t + readBigEndian t (fun q => if hq : q < M then x0 ⟨q, hq⟩ else false)
          blkOff) 0
      have haddr_lt : addr < D :=
        foldl_base_two_pow_lt _ (fun _ => readBigEndian_lt t _ _)
      have hi_lt : i.val < m := i.isLt
      have htbl_lt : k * m * b + i.val * D + addr < M := by
        have : i.val * D + addr < m * D := by nlinarith [hi_lt, hD0]
        omega
      rw [dif_pos htbl_lt]
      change decide (k * m * b ≤ k * m * b + i.val * D + addr ∧
        k * m * b + i.val * D + addr < k * m * b + m * D) = true
      rw [decide_eq_true_eq]
      have : i.val * D + addr < m * D := by nlinarith [hi_lt, hD0]
      omega
    · apply shiftTableTest_eq_false k t b M hM ht hk hb hm x1
      left
      refine ⟨⟨j0, hj0⟩, ?_⟩
      have hsgl : readBigEndian h (fun q => if hq : q < M then x1 ⟨q, hq⟩ else false)
          (k * m * b + m * D + j0 * h) = sStar := by
        apply readBigEndian_single h bitOff hbitOff
        intro q hq
        have hlt2 : k * m * b + m * D + j0 * h + q < k * m * b + m * D + k * h := by omega
        have hltM : k * m * b + m * D + j0 * h + q < M := by omega
        rw [dif_pos hltM]
        by_cases hqb : q = bitOff
        · subst hqb
          rw [decide_eq_true rfl]
          exact if_pos hidx_eq.symm
        · rw [decide_eq_false hqb]
          dsimp only [x1, x0]
          rw [if_neg (by rw [hidx_eq]; omega), decide_eq_false_iff_not]
          omega
      rw [hsgl]
      exact hs
  · push Not at hs
    exact ⟨shiftX0 k t b M j0 sStar, shiftX1 k t b M j0 sStar idx,
      fun p hp => (shiftX1_eq_shiftX0 p hp).symm,
      shiftX0_accepts k t b M hM ht hk hb htb hm j0 sStar hj0 (Nat.two_pow_pos _) hs,
      shiftX1_rejects k t b M hM ht hk hb htb hm idx j0 bitOff sStar hj0 hbitOff hidx_eq hs rfl⟩

/-- Every bit `idx < shiftTestNumInputs k t b M` is essential for `ShiftTableTest k t b M`. -/
lemma shiftTableTest_essential (k t b M : ℕ) (hM : 4 ≤ M) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hb : 1 ≤ b) (htb : t ∣ b) (hm : 2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)))
    (idx : ℕ) (hidx : idx < shiftTestNumInputs k t b M) :
    ∃ (x0 x1 : Fin M → Bool),
      (∀ p : Fin M, p.val ≠ idx → x0 p = x1 p) ∧
      ShiftTableTest k t b M x0 = true ∧ ShiftTableTest k t b M x1 = false := by
  set m := (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))
  rcases lt_or_ge idx (k * m * b) with h1 | h1
  · exact essential_bank_bit k t b M hM ht hk hb htb hm idx h1
  · rcases lt_or_ge idx (k * m * b + m * 2 ^ (k * t)) with h2 | h2
    · exact essential_tbl_bit k t b M hM ht hk hb htb hm idx h1 h2
    · exact essential_shift_bit k t b M hM ht hk hb htb hm idx h2 hidx

/-! ### Part 1B.2: Normalization and Trimming of `B2Circuit` -/

/-- A normalized binary Boolean gate on `Fin k` with strictly ordered inputs `in1 < in2`. -/
structure TrimGate (k : ℕ) where
  in1 : Fin k
  in2 : Fin k
  hlt : in1.val < in2.val
  tt : Bool → Bool → Bool

/-- A trimmed acyclic `B_2` circuit on `n₀` inputs with `1 ≤ numGates`, output at the top gate
`n₀ + numGates - 1`, distinct ordered gate inputs, and every non-output wire used at least once. -/
structure TrimCircuit (n₀ : ℕ) where
  numGates : ℕ
  hg : 1 ≤ numGates
  gates : (g : Fin numGates) → TrimGate (n₀ + g.val)
  all_used : ∀ w : Fin (n₀ + numGates - 1),
    ∃ g : Fin numGates, (gates g).in1.val = w.val ∨ (gates g).in2.val = w.val

/-- Wire evaluation in `TrimCircuit n₀` on input `x : Fin n₀ → Bool`. -/
def TrimCircuit.evalWire {n₀ : ℕ} (TC : TrimCircuit n₀) (x : Fin n₀ → Bool) :
    Fin (n₀ + TC.numGates) → Bool
  | ⟨w, _⟩ =>
    if hlt : w < n₀ then x ⟨w, hlt⟩
    else
      let g : Fin TC.numGates := ⟨w - n₀, by omega⟩
      let gate := TC.gates g
      let a := TC.evalWire x ⟨gate.in1.val, by omega⟩
      let b := TC.evalWire x ⟨gate.in2.val, by omega⟩
      gate.tt a b
termination_by w => w.val
decreasing_by
  · have h := (TC.gates ⟨w - n₀, by omega⟩).in1.isLt
    simp only [Fin.val_mk] at h
    omega
  · have h := (TC.gates ⟨w - n₀, by omega⟩).in2.isLt
    simp only [Fin.val_mk] at h
    omega

/-- Output bit of `TrimCircuit n₀` on `x`. -/
def TrimCircuit.eval {n₀ : ℕ} (TC : TrimCircuit n₀) (x : Fin n₀ → Bool) : Bool :=
  TC.evalWire x ⟨n₀ + TC.numGates - 1, by have := TC.hg; omega⟩

private lemma TrimCircuit.gate_tt_congr {n₀ : ℕ} (TC : TrimCircuit n₀) (x : Fin n₀ → Bool)
    {g₁ g₂ : Fin TC.numGates} (hg : g₁ = g₂) :
    (TC.gates g₁).tt
        (TC.evalWire x ⟨(TC.gates g₁).in1.val, by have := (TC.gates g₁).in1.isLt; omega⟩)
        (TC.evalWire x ⟨(TC.gates g₁).in2.val, by have := (TC.gates g₁).in2.isLt; omega⟩) =
      (TC.gates g₂).tt
        (TC.evalWire x ⟨(TC.gates g₂).in1.val, by have := (TC.gates g₂).in1.isLt; omega⟩)
        (TC.evalWire x ⟨(TC.gates g₂).in2.val, by have := (TC.gates g₂).in2.isLt; omega⟩) := by
  subst hg; rfl

private lemma TrimCircuit.evalWire_gate {n₀ : ℕ} (TC : TrimCircuit n₀) (x : Fin n₀ → Bool)
    (g : Fin TC.numGates) :
    TC.evalWire x ⟨n₀ + g.val, by have := g.isLt; omega⟩ =
      (TC.gates g).tt
        (TC.evalWire x ⟨(TC.gates g).in1.val, by have := (TC.gates g).in1.isLt; omega⟩)
        (TC.evalWire x ⟨(TC.gates g).in2.val, by have := (TC.gates g).in2.isLt; omega⟩) := by
  conv_lhs => rw [TrimCircuit.evalWire]
  simp only [show ¬ n₀ + g.val < n₀ by omega, ↓reduceDIte]
  exact TrimCircuit.gate_tt_congr TC x (Fin.ext (Nat.add_sub_cancel_left n₀ g.val))

/-- Symbolic normalized wire value during `B2Circuit` simplification. -/
private inductive NormWire (K : ℕ) where
  | const (v : Bool) : NormWire K
  | wire (idx : Fin K) (flip : Bool) : NormWire K
  deriving DecidableEq

/-- Kept normalized gate with distinct ordered inputs on `Fin K`. -/
private structure NormGate (K : ℕ) where
  in1 : Fin K
  in2 : Fin K
  hlt : in1.val < in2.val
  tt : Bool → Bool → Bool

private def evalNormWire {K : ℕ} (wEval : Fin K → Bool) : NormWire K → Bool
  | .const v => v
  | .wire idx flip => xor (wEval idx) flip

private def unaryNorm {K : ℕ} (u : Bool → Bool) (i : Fin K) : NormWire K :=
  if u false == u true then .const (u false) else .wire i (u false)

private lemma unaryNorm_eval {K : ℕ} (wEval : Fin K → Bool) (u : Bool → Bool) (i : Fin K) :
    evalNormWire wEval (unaryNorm u i) = u (wEval i) := by
  unfold unaryNorm
  cases hu0 : u false <;> cases hu1 : u true <;> cases hx : wEval i <;>
    simp [evalNormWire, hu0, hu1, hx]

private lemma unaryNorm_wire_eq {K : ℕ} (u : Bool → Bool) (i idx : Fin K) (flip : Bool) :
    unaryNorm u i = .wire idx flip → idx = i := by
  unfold unaryNorm
  split_ifs
  · intro h; cases h
  · intro h; cases h; rfl

private def combineNormGate {K : ℕ} (outIdx : Fin K) (nw1 nw2 : NormWire K)
    (tt : Bool → Bool → Bool) : NormWire K × Option (NormGate K) :=
  match nw1, nw2 with
  | .const c1, .const c2 => (.const (tt c1 c2), none)
  | .const c1, .wire i2 f2 => (unaryNorm (fun b => tt c1 (xor b f2)) i2, none)
  | .wire i1 f1, .const c2 => (unaryNorm (fun b => tt (xor b f1) c2) i1, none)
  | .wire i1 f1, .wire i2 f2 =>
    if h12 : i1 = i2 then
      (unaryNorm (fun b => tt (xor b f1) (xor b f2)) i1, none)
    else if hlt : i1.val < i2.val then
      (.wire outIdx false, some ⟨i1, i2, hlt, fun x y => tt (xor x f1) (xor y f2)⟩)
    else
      (.wire outIdx false,
        some ⟨i2, i1, Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne h12).symm,
          fun x y => tt (xor y f1) (xor x f2)⟩)

private lemma combineNormGate_eval {K : ℕ} (wEval : Fin K → Bool) (outIdx : Fin K)
    (nw1 nw2 : NormWire K) (tt : Bool → Bool → Bool)
    (hgate : ∀ ng, (combineNormGate outIdx nw1 nw2 tt).2 = some ng →
      wEval outIdx = ng.tt (wEval ng.in1) (wEval ng.in2)) :
    evalNormWire wEval (combineNormGate outIdx nw1 nw2 tt).1 =
      tt (evalNormWire wEval nw1) (evalNormWire wEval nw2) := by
  cases nw1 with
  | const c1 =>
    cases nw2 with
    | const c2 => rfl
    | wire i2 f2 => simpa [combineNormGate, evalNormWire] using unaryNorm_eval wEval _ i2
  | wire i1 f1 =>
    cases nw2 with
    | const c2 => simpa [combineNormGate, evalNormWire] using unaryNorm_eval wEval _ i1
    | wire i2 f2 =>
      dsimp only [combineNormGate]
      by_cases h12 : i1 = i2
      · subst h12
        rw [dif_pos rfl]
        simpa [evalNormWire] using unaryNorm_eval wEval _ i1
      · by_cases hlt : i1.val < i2.val
        · rw [dif_neg h12, dif_pos hlt]
          have hg := hgate ⟨i1, i2, hlt, fun x y => tt (xor x f1) (xor y f2)⟩
            (by simp [combineNormGate, h12, hlt])
          simpa [evalNormWire] using hg
        · rw [dif_neg h12, dif_neg hlt]
          have hg := hgate ⟨i2, i1,
              Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne h12).symm,
              fun x y => tt (xor y f1) (xor x f2)⟩
            (by simp [combineNormGate, h12, hlt])
          simpa [evalNormWire] using hg

private def normStep {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ) (hn0 : n₀ ≤ M) (w : ℕ)
    (hw : w < M + C.numGates) :
    NormWire (n₀ + C.numGates) × Option (NormGate (n₀ + C.numGates)) :=
  if hlt : w < M then
    if hlt0 : w < n₀ then (.wire ⟨w, by omega⟩ false, none)
    else (.const false, none)
  else
    let g : Fin C.numGates := ⟨w - M, by omega⟩
    let gate := C.gates g
    let r1 := normStep C n₀ hn0 gate.in1.val (by have := gate.in1.isLt; omega)
    let r2 := normStep C n₀ hn0 gate.in2.val (by have := gate.in2.isLt; omega)
    combineNormGate ⟨n₀ + g.val, by omega⟩ r1.1 r2.1 gate.tt
termination_by w
decreasing_by
  · have h := (C.gates ⟨w - M, by omega⟩).in1.isLt; simp only [Fin.val_mk] at h; omega
  · have h := (C.gates ⟨w - M, by omega⟩).in2.isLt; simp only [Fin.val_mk] at h; omega

private lemma normStep_lt_M {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ) (hn0 : n₀ ≤ M) (w : ℕ)
    (hw : w < M + C.numGates) (hM : w < M) :
    normStep C n₀ hn0 w hw =
      (if h0 : w < n₀ then .wire ⟨w, by omega⟩ false else .const false, none) := by
  rw [normStep]
  by_cases h0 : w < n₀ <;> simp [hM, h0]

private lemma normStep_gate_congr {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ) (hn0 : n₀ ≤ M)
    {out1 out2 : Fin (n₀ + C.numGates)} (hout : out1 = out2)
    {g₁ g₂ : Fin C.numGates} (heq : g₁ = g₂) :
    combineNormGate out1
      (normStep C n₀ hn0 (C.gates g₁).in1.val
        (by have := (C.gates g₁).in1.isLt; have := g₁.isLt; omega)).1
      (normStep C n₀ hn0 (C.gates g₁).in2.val
        (by have := (C.gates g₁).in2.isLt; have := g₁.isLt; omega)).1
      (C.gates g₁).tt =
    combineNormGate out2
      (normStep C n₀ hn0 (C.gates g₂).in1.val
        (by have := (C.gates g₂).in1.isLt; have := g₂.isLt; omega)).1
      (normStep C n₀ hn0 (C.gates g₂).in2.val
        (by have := (C.gates g₂).in2.isLt; have := g₂.isLt; omega)).1
      (C.gates g₂).tt := by
  subst hout; subst heq; rfl

private lemma normStep_isSome_congr {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ) (hn0 : n₀ ≤ M)
    {w₁ w₂ : ℕ} (hw : w₁ = w₂) (h1 : w₁ < M + C.numGates) (h2 : w₂ < M + C.numGates) :
    (normStep C n₀ hn0 w₁ h1).2.isSome = true →
      (normStep C n₀ hn0 w₂ h2).2.isSome = true := by
  subst hw; exact id

private lemma normStep_ge_M {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ) (hn0 : n₀ ≤ M)
    (g : Fin C.numGates) :
    normStep C n₀ hn0 (M + g.val) (by have := g.isLt; omega) =
      combineNormGate ⟨n₀ + g.val, by have := g.isLt; omega⟩
        (normStep C n₀ hn0 (C.gates g).in1.val
          (by have := (C.gates g).in1.isLt; have := g.isLt; omega)).1
        (normStep C n₀ hn0 (C.gates g).in2.val
          (by have := (C.gates g).in2.isLt; have := g.isLt; omega)).1
        (C.gates g).tt := by
  conv_lhs => rw [normStep]
  dsimp only
  rw [dif_neg (by omega)]
  exact normStep_gate_congr C n₀ hn0
    (Fin.ext (congrArg (n₀ + ·) (Nat.add_sub_cancel_left M g.val)))
    (Fin.ext (show (⟨M + g.val - M, by have := g.isLt; omega⟩ : Fin C.numGates).val = g.val
      from Nat.add_sub_cancel_left M g.val))

private lemma normStep_wire_bound {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ) (hn0 : n₀ ≤ M) :
    ∀ w (hw : w < M + C.numGates),
      (∀ idx f, (normStep C n₀ hn0 w hw).1 = .wire idx f →
        (w < M → idx.val < n₀) ∧
        (M ≤ w → idx.val ≤ n₀ + (w - M)) ∧
        (∀ _hidx : n₀ ≤ idx.val, (normStep C n₀ hn0 (M + (idx.val - n₀))
          (by have := idx.isLt; omega)).2.isSome = true)) ∧
      (∀ ng, (normStep C n₀ hn0 w hw).2 = some ng →
        ∃ _hMw : M ≤ w,
        (normStep C n₀ hn0 w hw).1 = .wire ⟨n₀ + (w - M), by omega⟩ false ∧
        ng.in1.val < n₀ + (w - M) ∧ ng.in2.val < n₀ + (w - M) ∧
        (∀ _h1 : n₀ ≤ ng.in1.val,
          (normStep C n₀ hn0 (M + (ng.in1.val - n₀))
            (by have := ng.in1.isLt; omega)).2.isSome = true) ∧
        (∀ _h2 : n₀ ≤ ng.in2.val,
          (normStep C n₀ hn0 (M + (ng.in2.val - n₀))
            (by have := ng.in2.isLt; omega)).2.isSome = true)) := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hw
    by_cases hM : w < M
    · rw [normStep_lt_M C n₀ hn0 w hw hM]
      constructor
      · intro idx f hwire
        by_cases h0 : w < n₀
        · simp only [dif_pos h0, NormWire.wire.injEq] at hwire
          rcases hwire with ⟨rfl, rfl⟩
          exact ⟨fun _ => h0, fun hge => absurd hge (by omega),
            fun hge => by change n₀ ≤ w at hge; omega⟩
        · simp only [dif_neg h0, reduceCtorEq] at hwire
      · intro ng hsome
        simp at hsome
    · have hg_lt : w - M < C.numGates := by omega
      let g : Fin C.numGates := ⟨w - M, hg_lt⟩
      have hw_eq : M + g.val = w := by dsimp [g]; omega
      have h1lt : (C.gates g).in1.val < w := by have := (C.gates g).in1.isLt; dsimp [g] at *; omega
      have h2lt : (C.gates g).in2.val < w := by have := (C.gates g).in2.isLt; dsimp [g] at *; omega
      have ih1 := (ih _ h1lt (by omega)).1
      have ih2 := (ih _ h2lt (by omega)).1
      have hstep : normStep C n₀ hn0 w hw =
          combineNormGate ⟨n₀ + (w - M), by omega⟩
            (normStep C n₀ hn0 (C.gates g).in1.val (by omega)).1
            (normStep C n₀ hn0 (C.gates g).in2.val (by omega)).1
            (C.gates g).tt := by
        have hstep_g := normStep_ge_M C n₀ hn0 g
        have hlt_g : M + g.val < M + C.numGates := by omega
        have hidx_eq : (⟨n₀ + g.val, by have := g.isLt; omega⟩ : Fin (n₀ + C.numGates)) =
            ⟨n₀ + (w - M), by omega⟩ := Fin.ext rfl
        calc normStep C n₀ hn0 w hw = normStep C n₀ hn0 (M + g.val) hlt_g := by
              congr 1; exact hw_eq.symm
          _ = combineNormGate ⟨n₀ + (w - M), by omega⟩ _ _ _ := by rw [hstep_g]
      rw [hstep]
      set r1 := (normStep C n₀ hn0 (C.gates g).in1.val (by omega)).1
      set r2 := (normStep C n₀ hn0 (C.gates g).in2.val (by omega)).1
      have hb1 : ∀ idx f, r1 = .wire idx f → idx.val < n₀ + (w - M) ∧
          (n₀ ≤ idx.val → (normStep C n₀ hn0 (M + (idx.val - n₀))
            (by have := idx.isLt; omega)).2.isSome = true) :=
        fun idx f hf => by
          rcases ih1 idx f hf with ⟨ha, hb, hc⟩
          refine ⟨?_, hc⟩
          by_cases h1m : (C.gates g).in1.val < M
          · have := ha h1m; omega
          · have := hb (by omega); omega
      have hb2 : ∀ idx f, r2 = .wire idx f → idx.val < n₀ + (w - M) ∧
          (n₀ ≤ idx.val → (normStep C n₀ hn0 (M + (idx.val - n₀))
            (by have := idx.isLt; omega)).2.isSome = true) :=
        fun idx f hf => by
          rcases ih2 idx f hf with ⟨ha, hb, hc⟩
          refine ⟨?_, hc⟩
          by_cases h2m : (C.gates g).in2.val < M
          · have := ha h2m; omega
          · have := hb (by omega); omega
      have hself_some : (combineNormGate ⟨n₀ + (w - M), by omega⟩ r1 r2 (C.gates g).tt).2.isSome =
          true → (normStep C n₀ hn0 (M + (w - M)) (by omega)).2.isSome = true := by
        intro hs
        have hstep' : normStep C n₀ hn0 (M + (w - M)) (by omega) =
            combineNormGate ⟨n₀ + (w - M), by omega⟩ r1 r2 (C.gates g).tt := by
          calc normStep C n₀ hn0 (M + (w - M)) (by omega) = normStep C n₀ hn0 w hw := by congr 1
            _ = _ := hstep
        rw [hstep']
        exact hs
      cases hr1 : r1 with
      | const c1 =>
        cases hr2 : r2 with
        | const c2 =>
          simp [combineNormGate]
        | wire i2 f2 =>
          rcases hb2 i2 f2 hr2 with ⟨hlt2, hsome2⟩
          refine ⟨fun idx f hw' => ?_, fun ng hng => by simp [combineNormGate] at hng⟩
          have hid : idx = i2 := unaryNorm_wire_eq _ i2 idx f (by simpa [combineNormGate] using hw')
          subst hid
          exact ⟨fun h => absurd h hM, fun _ => by omega, hsome2⟩
      | wire i1 f1 =>
        cases hr2 : r2 with
        | const c2 =>
          rcases hb1 i1 f1 hr1 with ⟨hlt1, hsome1⟩
          refine ⟨fun idx f hw' => ?_, fun ng hng => by simp [combineNormGate] at hng⟩
          have hid : idx = i1 := unaryNorm_wire_eq _ i1 idx f (by simpa [combineNormGate] using hw')
          subst hid
          exact ⟨fun h => absurd h hM, fun _ => by omega, hsome1⟩
        | wire i2 f2 =>
          rcases hb1 i1 f1 hr1 with ⟨hlt1, hsome1⟩
          rcases hb2 i2 f2 hr2 with ⟨hlt2, hsome2⟩
          dsimp only [combineNormGate]
          by_cases h12 : i1 = i2
          · subst h12
            rw [dif_pos rfl]
            refine ⟨fun idx f hw' => ?_, fun ng hng => by simp at hng⟩
            have hid := unaryNorm_wire_eq _ i1 idx f (by simpa using hw')
            subst hid
            exact ⟨fun h => absurd h hM, fun _ => by omega, hsome1⟩
          · by_cases hlt : i1.val < i2.val
            · simp only [dif_neg h12, dif_pos hlt]
              refine ⟨fun idx f hw' => ?_, fun ng hng => ?_⟩
              · rcases NormWire.wire.injEq _ _ _ _ |>.mp hw' with ⟨rfl, rfl⟩
                refine ⟨fun h => absurd h hM, fun _ => le_rfl, fun _ => ?_⟩
                exact normStep_isSome_congr C n₀ hn0
                  (by change M + (w - M) = M + (n₀ + (w - M) - n₀); omega) _ _
                  (hself_some (by simp [combineNormGate, hr1, hr2, h12, hlt]))
              · rcases Option.some.inj hng with rfl
                exact ⟨by omega, trivial, hlt1, hlt2, hsome1, hsome2⟩
            · simp only [dif_neg h12, dif_neg hlt]
              refine ⟨fun idx f hw' => ?_, fun ng hng => ?_⟩
              · rcases NormWire.wire.injEq _ _ _ _ |>.mp hw' with ⟨rfl, rfl⟩
                refine ⟨fun h => absurd h hM, fun _ => le_rfl, fun _ => ?_⟩
                exact normStep_isSome_congr C n₀ hn0
                  (by change M + (w - M) = M + (n₀ + (w - M) - n₀); omega) _ _
                  (hself_some (by simp [combineNormGate, hr1, hr2, h12, hlt]))
              · rcases Option.some.inj hng with rfl
                exact ⟨by omega, trivial, hlt2, hlt1, hsome2, hsome1⟩

private def normWireEval {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ) (hn0 : n₀ ≤ M)
    (x : Fin n₀ → Bool) : Fin (n₀ + C.numGates) → Bool
  | ⟨w, _⟩ =>
    if hlt : w < n₀ then x ⟨w, hlt⟩
    else
      match hng : (normStep C n₀ hn0 (M + (w - n₀)) (by omega)).2 with
      | none => false
      | some ng =>
        have h1 : ng.in1.val < w := by
          have h := ((normStep_wire_bound C n₀ hn0
            (M + (w - n₀)) (by omega)).2 ng hng).choose_spec.2.1
          omega
        have h2 : ng.in2.val < w := by
          have h := ((normStep_wire_bound C n₀ hn0
            (M + (w - n₀)) (by omega)).2 ng hng).choose_spec.2.2.1
          omega
        ng.tt (normWireEval C n₀ hn0 x ⟨ng.in1.val, by omega⟩)
          (normWireEval C n₀ hn0 x ⟨ng.in2.val, by omega⟩)
termination_by w => w.val

private lemma normStep_eval_eq {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ) (hn0 : n₀ ≤ M)
    (x : Fin n₀ → Bool) :
    ∀ w (hw : w < M + C.numGates),
      evalNormWire (normWireEval C n₀ hn0 x) (normStep C n₀ hn0 w hw).1 =
        C.evalWire (fun i => if h : i.val < n₀ then x ⟨i.val, h⟩ else false) ⟨w, hw⟩ := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hw
    by_cases hM : w < M
    · rw [normStep_lt_M C n₀ hn0 w hw hM]
      conv_rhs => rw [ModelTransfer.B2Circuit.evalWire]
      simp only [dif_pos hM]
      by_cases h0 : w < n₀
      · simp only [dif_pos h0, evalNormWire, Bool.xor_false]
        conv_lhs => rw [normWireEval]
        simp [h0]
      · simp [h0, evalNormWire]
    · have hg_lt : w - M < C.numGates := by omega
      let g : Fin C.numGates := ⟨w - M, hg_lt⟩
      have hw_eq : M + g.val = w := by dsimp [g]; omega
      have hstep : normStep C n₀ hn0 w hw =
          combineNormGate ⟨n₀ + g.val, by omega⟩
            (normStep C n₀ hn0 (C.gates g).in1.val (by have := (C.gates g).in1.isLt; omega)).1
            (normStep C n₀ hn0 (C.gates g).in2.val (by have := (C.gates g).in2.isLt; omega)).1
            (C.gates g).tt := by
        simpa only [hw_eq] using normStep_ge_M C n₀ hn0 g
      rw [hstep]
      have hcomb := combineNormGate_eval (normWireEval C n₀ hn0 x) ⟨n₀ + g.val, by omega⟩
        (normStep C n₀ hn0 (C.gates g).in1.val (by have := (C.gates g).in1.isLt; omega)).1
        (normStep C n₀ hn0 (C.gates g).in2.val (by have := (C.gates g).in2.isLt; omega)).1
        (C.gates g).tt
        (fun ng hng => by
          have hstep2_eq : normStep C n₀ hn0 (M + (n₀ + g.val - n₀)) (by omega) =
              normStep C n₀ hn0 w hw := by
            congr 1; omega
          have hstep2 : (normStep C n₀ hn0 (M + (n₀ + g.val - n₀)) (by omega)).2 = some ng := by
            rw [hstep2_eq, hstep]
            exact hng
          conv_lhs => rw [normWireEval]
          have hnot0 : ¬ n₀ + g.val < n₀ := by omega
          simp only [hnot0, ↓reduceDIte]
          split
          · next h_none => rw [hstep2] at h_none; cases h_none
          · next ng' h_some =>
            rw [hstep2] at h_some
            cases Option.some.inj h_some
            rfl)
      rw [hcomb]
      have h1lt : (C.gates g).in1.val < w := by have := (C.gates g).in1.isLt; dsimp [g] at *; omega
      have h2lt : (C.gates g).in2.val < w := by have := (C.gates g).in2.isLt; dsimp [g] at *; omega
      rw [ih _ h1lt (by omega), ih _ h2lt (by omega)]
      conv_rhs => rw [ModelTransfer.B2Circuit.evalWire]
      simp only [hM, ↓reduceDIte]
      rfl

private def reachStep {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ) (hn0 : n₀ ≤ M) (g : ℕ)
    (m : Fin (n₀ + C.numGates) → Bool) : Fin (n₀ + C.numGates) → Bool :=
  if hg : g < C.numGates then
    if m ⟨n₀ + g, by omega⟩ then
      match (normStep C n₀ hn0 (M + g) (by omega)).2 with
      | none => m
      | some ng => fun v => m v || decide (v = ng.in1) || decide (v = ng.in2)
    else m
  else m

private def reachAux {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ) (hn0 : n₀ ≤ M) :
    ℕ → (Fin (n₀ + C.numGates) → Bool) → Fin (n₀ + C.numGates) → Bool
  | 0, m => m
  | k + 1, m => reachAux C n₀ hn0 k (reachStep C n₀ hn0 k m)

private lemma reachStep_mono {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ) (hn0 : n₀ ≤ M) (g : ℕ)
    (m : Fin (n₀ + C.numGates) → Bool) (v : Fin (n₀ + C.numGates)) :
    m v = true → reachStep C n₀ hn0 g m v = true := by
  intro hv
  unfold reachStep
  split_ifs with hg hm
  · cases (normStep C n₀ hn0 (M + g) (by omega)).2 <;> simp [hv]
  · exact hv
  · exact hv

private lemma reachAux_mono {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ) (hn0 : n₀ ≤ M) (k : ℕ)
    (m : Fin (n₀ + C.numGates) → Bool) (v : Fin (n₀ + C.numGates)) :
    m v = true → reachAux C n₀ hn0 k m v = true := by
  induction k generalizing m with
  | zero => exact id
  | succ k ih => exact fun hv => ih _ (reachStep_mono C n₀ hn0 k m v hv)

private lemma reachStep_hi {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ) (hn0 : n₀ ≤ M) (g : ℕ)
    (m : Fin (n₀ + C.numGates) → Bool) (v : Fin (n₀ + C.numGates)) (hv : n₀ + g ≤ v.val) :
    reachStep C n₀ hn0 g m v = m v := by
  unfold reachStep
  split_ifs with hg hm
  · cases hng : (normStep C n₀ hn0 (M + g) (by omega)).2 with
    | none => rfl
    | some ng =>
      have hb := ((normStep_wire_bound C n₀ hn0 (M + g) (by omega)).2 ng hng).choose_spec.2
      have h1 : v ≠ ng.in1 := fun h => by subst h; omega
      have h2 : v ≠ ng.in2 := fun h => by subst h; omega
      simp [h1, h2]
  · rfl
  · rfl

private lemma reachAux_hi {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ) (hn0 : n₀ ≤ M) (k : ℕ)
    (m : Fin (n₀ + C.numGates) → Bool) (v : Fin (n₀ + C.numGates)) (hv : n₀ + k ≤ v.val) :
    reachAux C n₀ hn0 k m v = m v := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [reachAux, ih _ (by omega), reachStep_hi C n₀ hn0 k m v (by omega)]

private lemma reachAux_preserves_gt {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ)
    (hn0 : n₀ ≤ M) (gOut : Fin C.numGates) (k : ℕ) (m : Fin (n₀ + C.numGates) → Bool)
    (hm : ∀ g : Fin C.numGates, gOut.val < g.val → m ⟨n₀ + g.val, by omega⟩ = false) :
    ∀ g : Fin C.numGates, gOut.val < g.val →
      reachAux C n₀ hn0 k m ⟨n₀ + g.val, by omega⟩ = false := by
  induction k generalizing m with
  | zero => exact hm
  | succ k ih =>
    intro g hg
    rw [reachAux]
    apply ih _ _ g hg
    intro g' hg'
    by_cases hk : k ≤ gOut.val
    · rw [reachStep_hi C n₀ hn0 k m ⟨n₀ + g'.val, by omega⟩
        (by change n₀ + k ≤ n₀ + g'.val; omega)]
      exact hm g' hg'
    · by_cases hlt : k < C.numGates
      · have hmk : m ⟨n₀ + k, by omega⟩ = false := hm ⟨k, hlt⟩ (by change gOut.val < k; omega)
        unfold reachStep
        simp only [hlt, ↓reduceDIte, hmk, Bool.false_eq_true, ↓reduceIte]
        exact hm g' hg'
      · unfold reachStep
        simp only [hlt, ↓reduceDIte]
        exact hm g' hg'

private lemma reachAux_closed {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ)
    (hn0 : n₀ ≤ M) (k : ℕ)
    (m : Fin (n₀ + C.numGates) → Bool) (g : Fin C.numGates) (hg : g.val < k)
    (hmg : reachAux C n₀ hn0 k m ⟨n₀ + g.val, by omega⟩ = true) (ng : NormGate (n₀ + C.numGates))
    (hng : (normStep C n₀ hn0 (M + g.val) (by omega)).2 = some ng) :
    reachAux C n₀ hn0 k m ng.in1 = true ∧ reachAux C n₀ hn0 k m ng.in2 = true := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    rw [reachAux] at hmg ⊢
    by_cases hgk : g.val = k
    · subst hgk
      rw [reachAux_hi C n₀ hn0 g.val _ _ le_rfl, reachStep_hi C n₀ hn0 g.val m _ le_rfl] at hmg
      have hstep1 : reachStep C n₀ hn0 g.val m ng.in1 = true := by
        unfold reachStep
        simp only [g.isLt, ↓reduceDIte, hmg, hng]
        simp
      have hstep2 : reachStep C n₀ hn0 g.val m ng.in2 = true := by
        unfold reachStep
        simp only [g.isLt, ↓reduceDIte, hmg, hng]
        simp
      exact ⟨reachAux_mono C n₀ hn0 g.val _ _ hstep1,
        reachAux_mono C n₀ hn0 g.val _ _ hstep2⟩
    · exact ih (reachStep C n₀ hn0 k m) (by omega) hmg hng

private lemma reachAux_witness {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ)
    (hn0 : n₀ ≤ M) (k : ℕ)
    (m : Fin (n₀ + C.numGates) → Bool) (v : Fin (n₀ + C.numGates))
    (hreach : reachAux C n₀ hn0 k m v = true) :
    m v = true ∨ ∃ (g : Fin C.numGates) (ng : NormGate (n₀ + C.numGates)),
      g.val < k ∧ reachAux C n₀ hn0 k m ⟨n₀ + g.val, by omega⟩ = true ∧
      (normStep C n₀ hn0 (M + g.val) (by omega)).2 = some ng ∧
      (v = ng.in1 ∨ v = ng.in2) := by
  induction k generalizing m with
  | zero => exact Or.inl hreach
  | succ k ih =>
    rw [reachAux] at hreach
    rcases ih (reachStep C n₀ hn0 k m) hreach with hs | ⟨g, ng, hgk, hrg, hng, hvin⟩
    · unfold reachStep at hs
      split_ifs at hs with hk hmk
      · cases hng' : (normStep C n₀ hn0 (M + k) (by omega)).2 with
        | none => rw [hng'] at hs; exact Or.inl hs
        | some ng' =>
          rw [hng'] at hs
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
          rcases hs with (hmv | rfl) | rfl
          · exact Or.inl hmv
          · right
            refine ⟨⟨k, hk⟩, ng', Nat.lt_succ_self k, ?_, hng', Or.inl rfl⟩
            rw [reachAux, reachAux_hi C n₀ hn0 k _ _ le_rfl]
            exact reachStep_mono C n₀ hn0 k m _ hmk
          · right
            refine ⟨⟨k, hk⟩, ng', Nat.lt_succ_self k, ?_, hng', Or.inr rfl⟩
            rw [reachAux, reachAux_hi C n₀ hn0 k _ _ le_rfl]
            exact reachStep_mono C n₀ hn0 k m _ hmk
      · exact Or.inl hs
      · exact Or.inl hs
    · exact Or.inr ⟨g, ng, Nat.lt_succ_of_lt hgk, hrg, hng, hvin⟩

private lemma normWireEval_congr_reach {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ)
    (hn0 : n₀ ≤ M)
    (reach : Fin (n₀ + C.numGates) → Bool)
    (hclosed : ∀ g : Fin C.numGates, reach ⟨n₀ + g.val, by omega⟩ = true →
      ∀ ng, (normStep C n₀ hn0 (M + g.val) (by omega)).2 = some ng →
        reach ng.in1 = true ∧ reach ng.in2 = true)
    (x y : Fin n₀ → Bool) (hxy : ∀ i : Fin n₀, reach ⟨i.val, by omega⟩ = true → x i = y i) :
    ∀ w (hw : w < n₀ + C.numGates), reach ⟨w, hw⟩ = true →
      normWireEval C n₀ hn0 x ⟨w, hw⟩ = normWireEval C n₀ hn0 y ⟨w, hw⟩ := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hw hr
    conv_lhs => rw [normWireEval]
    conv_rhs => rw [normWireEval]
    by_cases hlt : w < n₀
    · simp only [dif_pos hlt]
      exact hxy ⟨w, hlt⟩ hr
    · simp only [dif_neg hlt]
      let g : Fin C.numGates := ⟨w - n₀, by omega⟩
      have hw_eq : n₀ + g.val = w := by dsimp [g]; omega
      cases hng : (normStep C n₀ hn0 (M + (w - n₀)) (by omega)).2 with
      | none => rfl
      | some ng =>
        have hng' : (normStep C n₀ hn0 (M + g.val) (by omega)).2 = some ng := hng
        have hc := hclosed g (by simpa only [hw_eq] using hr) ng hng'
        have hb := ((normStep_wire_bound C n₀ hn0 (M + (w - n₀)) (by omega)).2 ng hng).choose_spec.2
        have h1lt : ng.in1.val < w := by omega
        have h2lt : ng.in2.val < w := by omega
        exact congrArg₂ ng.tt (ih _ h1lt ng.in1.isLt hc.1) (ih _ h2lt ng.in2.isLt hc.2)

private def countReach {M : ℕ} {C : ModelTransfer.B2Circuit M} {n₀ : ℕ}
    (reach : Fin (n₀ + C.numGates) → Bool) (k : ℕ) : ℕ :=
  ∑ g ∈ Finset.range k,
    if h : g < C.numGates then if reach ⟨n₀ + g, by omega⟩ then 1 else 0 else 0

private lemma countReach_succ {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ)
    (reach : Fin (n₀ + C.numGates) → Bool) (k : ℕ) (hk : k < C.numGates) :
    countReach (M := M) (C := C) reach (k + 1) =
      countReach (M := M) (C := C) reach k +
        if reach ⟨n₀ + k, by omega⟩ then 1 else 0 := by
  unfold countReach
  rw [Finset.sum_range_succ, dif_pos hk]

private lemma countReach_mono {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ)
    (reach : Fin (n₀ + C.numGates) → Bool) {a b : ℕ} (hab : a ≤ b) :
    countReach (M := M) (C := C) reach a ≤ countReach (M := M) (C := C) reach b := by
  unfold countReach
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma countReach_lt_of_reach {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ)
    (reach : Fin (n₀ + C.numGates) → Bool) {a b : ℕ} (hab : a < b) (hb : b ≤ C.numGates)
    (ha : reach ⟨n₀ + a, by omega⟩ = true) :
    countReach (M := M) (C := C) reach a < countReach (M := M) (C := C) reach b := by
  have h1 : countReach (M := M) (C := C) reach (a + 1) =
      countReach (M := M) (C := C) reach a + 1 := by
    rw [countReach_succ C n₀ reach a (by omega), if_pos ha]
  have h2 := countReach_mono C n₀ reach (a := a + 1) (b := b) (by omega)
  omega

private lemma countReach_le_self {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ)
    (reach : Fin (n₀ + C.numGates) → Bool) (k : ℕ) :
    countReach (M := M) (C := C) reach k ≤ k := by
  unfold countReach
  calc (∑ g ∈ Finset.range k, _) ≤ ∑ _g ∈ Finset.range k, 1 := by
        apply Finset.sum_le_sum
        intro g _
        split_ifs <;> omega
    _ = k := by simp

private lemma countReach_surj {M : ℕ} (C : ModelTransfer.B2Circuit M) (n₀ : ℕ)
    (reach : Fin (n₀ + C.numGates) → Bool) (i : ℕ)
    (hi : i < countReach (M := M) (C := C) reach C.numGates) :
    ∃ g : Fin C.numGates,
      reach ⟨n₀ + g.val, by omega⟩ = true ∧
      countReach (M := M) (C := C) reach g.val = i := by
  have hex : ∃ m ≤ C.numGates, i < countReach (M := M) (C := C) reach m :=
    ⟨C.numGates, le_rfl, hi⟩
  classical
  let m₀ := Nat.find hex
  have hm₀ : m₀ ≤ C.numGates ∧ i < countReach (M := M) (C := C) reach m₀ :=
    Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have hz : m₀ = 0 := by omega
    have := hm₀.2
    rw [hz] at this
    simp [countReach] at this
  have hprev : ¬ (m₀ - 1 ≤ C.numGates ∧ i < countReach (M := M) (C := C) reach (m₀ - 1)) :=
    Nat.find_min hex (by omega)
  have hle : countReach (M := M) (C := C) reach (m₀ - 1) ≤ i := by
    push Not at hprev
    exact hprev (by omega)
  have hsucc := countReach_succ C n₀ reach (m₀ - 1) (by omega)
  rw [show m₀ - 1 + 1 = m₀ by omega] at hsucc
  have hm_lt := hm₀.2
  rw [hsucc] at hm_lt
  by_cases hr : reach ⟨n₀ + (m₀ - 1), by omega⟩ = true
  · rw [if_pos hr] at hm_lt
    exact ⟨⟨m₀ - 1, by omega⟩, hr, show countReach (M := M) (C := C) reach (m₀ - 1) = i by omega⟩
  · rw [if_neg hr, add_zero] at hm_lt
    omega

/-- Normalizes and trims any `B2Circuit M` computing `f : (Fin n₀ → Bool) → Bool` (whose `n₀`
bits are all essential and which ignores bits `≥ n₀`) into a `TrimCircuit n₀` with at most
`C.numGates` gates. -/
lemma trimB2Circuit (n₀ M : ℕ) (hn0 : 2 ≤ n₀) (hle : n₀ ≤ M) (C : ModelTransfer.B2Circuit M)
    (f : (Fin n₀ → Bool) → Bool)
    (hC : ∀ x : Fin M → Bool, (∀ i : Fin M, n₀ ≤ i.val → x i = false) →
      C.eval x = f (fun i => x ⟨i.val, by omega⟩))
    (hess : ∀ idx < n₀, ∃ x0 x1 : Fin n₀ → Bool,
      (∀ i : Fin n₀, i.val ≠ idx → x0 i = x1 i) ∧ f x0 = true ∧ f x1 = false) :
    ∃ TC : TrimCircuit n₀, TC.numGates ≤ C.numGates ∧ ∀ x : Fin n₀ → Bool, TC.eval x = f x := by
  classical
  have hC_ext : ∀ x : Fin n₀ → Bool,
      evalNormWire (normWireEval C n₀ hle x) (normStep C n₀ hle C.out.val C.out.isLt).1 = f x := by
    intro x
    rw [normStep_eval_eq C n₀ hle x C.out.val C.out.isLt]
    have hce := hC (fun i => if h : i.val < n₀ then x ⟨i.val, h⟩ else false)
      (fun i hi => by simp [show ¬ i.val < n₀ by omega])
    rw [Fin.eta]
    exact hce.trans (congrArg f (funext fun i => dif_pos i.isLt))
  have hout_wire : ∃ (gOut : Fin C.numGates) (outFlip : Bool),
      (normStep C n₀ hle C.out.val C.out.isLt).1 = .wire ⟨n₀ + gOut.val, by omega⟩ outFlip ∧
      (normStep C n₀ hle (M + gOut.val) (by omega)).2.isSome = true := by
    cases hout : (normStep C n₀ hle C.out.val C.out.isLt).1 with
    | const c =>
      rcases hess 0 (by omega) with ⟨x0, x1, _, hf0, hf1⟩
      have h0 := hC_ext x0
      have h1 := hC_ext x1
      rw [hout, evalNormWire] at h0 h1
      rw [← h0] at hf0
      rw [← h1] at hf1
      rw [hf0] at hf1
      exact False.elim (Bool.false_ne_true hf1.symm)
    | wire idx fl =>
      by_cases hlt0 : idx.val < n₀
      · have hother : ∃ j : Fin n₀, j.val ≠ idx.val := by
          by_cases h0 : idx.val = 0
          · exact ⟨⟨1, by omega⟩, by simp [h0]⟩
          · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
        rcases hother with ⟨j, hj⟩
        rcases hess j.val j.isLt with ⟨x0, x1, heq, hf0, hf1⟩
        have h0 := hC_ext x0
        have h1 := hC_ext x1
        rw [hout, evalNormWire] at h0 h1
        have hne_idx : (⟨idx.val, hlt0⟩ : Fin n₀).val ≠ j.val := Ne.symm hj
        have hxy : x0 ⟨idx.val, hlt0⟩ = x1 ⟨idx.val, hlt0⟩ := heq ⟨idx.val, hlt0⟩ hne_idx
        have hnw0 : normWireEval C n₀ hle x0 idx = x0 ⟨idx.val, hlt0⟩ := by
          conv_lhs => rw [normWireEval]
          simp [hlt0]
        have hnw1 : normWireEval C n₀ hle x1 idx = x1 ⟨idx.val, hlt0⟩ := by
          conv_lhs => rw [normWireEval]
          simp [hlt0]
        rw [hnw0] at h0
        rw [hnw1] at h1
        rw [hxy] at h0
        rw [← h0] at hf0
        rw [← h1] at hf1
        rw [hf0] at hf1
        exact False.elim (Bool.false_ne_true hf1.symm)
      · have hsome := ((normStep_wire_bound C n₀ hle C.out.val C.out.isLt).1 idx fl hout).2.2
          (by omega)
        refine ⟨⟨idx.val - n₀, by omega⟩, fl, ?_, hsome⟩
        congr 1
        exact Fin.ext (by change idx.val = n₀ + (idx.val - n₀); omega)
  rcases hout_wire with ⟨gOut, outFlip, hout_eq, hout_some⟩
  let initReach : Fin (n₀ + C.numGates) → Bool := fun v => decide (v.val = n₀ + gOut.val)
  let reach := reachAux C n₀ hle C.numGates initReach
  have hreach_out : reach ⟨n₀ + gOut.val, by omega⟩ = true :=
    reachAux_mono C n₀ hle C.numGates initReach _ (by simp [initReach])
  have hreach_gt : ∀ g : Fin C.numGates, gOut.val < g.val →
      reach ⟨n₀ + g.val, by omega⟩ = false :=
    reachAux_preserves_gt C n₀ hle gOut C.numGates initReach
      (fun g hg => by simp [initReach]; omega)
  have hreach_closed : ∀ g : Fin C.numGates, reach ⟨n₀ + g.val, by omega⟩ = true →
      ∀ ng, (normStep C n₀ hle (M + g.val) (by omega)).2 = some ng →
        reach ng.in1 = true ∧ reach ng.in2 = true := by
    intro g hrg ng hng
    exact reachAux_closed C n₀ hle C.numGates initReach g g.isLt hrg ng hng
  have hreach_inputs : ∀ idx : Fin n₀, reach ⟨idx.val, by omega⟩ = true := by
    intro idx
    by_contra hfalse
    have hr_f : reach ⟨idx.val, by omega⟩ = false := Bool.eq_false_iff.mpr hfalse
    rcases hess idx.val idx.isLt with ⟨x0, x1, heq, hf0, hf1⟩
    have hcongr := normWireEval_congr_reach C n₀ hle reach hreach_closed x0 x1
      (fun i hi => heq i (fun hvi => by
        have hid : i = idx := Fin.ext hvi
        subst hid
        rw [hi] at hr_f
        exact Bool.false_ne_true hr_f.symm))
      (n₀ + gOut.val) (by omega) hreach_out
    have h0 := hC_ext x0
    have h1 := hC_ext x1
    rw [hout_eq, evalNormWire] at h0 h1
    rw [hcongr] at h0
    rw [← h0] at hf0
    rw [← h1] at hf1
    rw [hf0] at hf1
    exact Bool.false_ne_true hf1.symm
  let gTrim := countReach (M := M) (C := C) reach C.numGates
  have hgTrim_pos : 1 ≤ gTrim := by
    have := countReach_lt_of_reach C n₀ reach (a := gOut.val) (b := C.numGates)
      gOut.isLt le_rfl hreach_out
    omega
  have hgTrim_le : gTrim ≤ C.numGates := countReach_le_self C n₀ reach C.numGates
  have hgOut_rank : countReach (M := M) (C := C) reach gOut.val = gTrim - 1 := by
    have hstep1 : countReach (M := M) (C := C) reach (gOut.val + 1) =
        countReach (M := M) (C := C) reach gOut.val + 1 := by
      rw [countReach_succ C n₀ reach gOut.val gOut.isLt, if_pos hreach_out]
    have htail : countReach (M := M) (C := C) reach C.numGates =
        countReach (M := M) (C := C) reach (gOut.val + 1) := by
      have hsub : ∀ m, gOut.val + 1 ≤ m → m ≤ C.numGates →
          countReach (M := M) (C := C) reach m =
            countReach (M := M) (C := C) reach (gOut.val + 1) := by
        intro m hm1 hm2
        induction m with
        | zero => omega
        | succ m' ih =>
          by_cases heq : gOut.val + 1 = m' + 1
          · rw [heq]
          · rw [countReach_succ C n₀ reach m' (by omega),
              if_neg (by rw [hreach_gt ⟨m', by omega⟩ (by change gOut.val < m'; omega)]; decide),
              add_zero]
            exact ih (by omega) (by omega)
      exact hsub C.numGates gOut.isLt le_rfl
    dsimp [gTrim]
    omega
  let newWire : (w : Fin (n₀ + C.numGates)) → Fin (n₀ + gTrim) := fun w =>
    if hw : w.val < n₀ then ⟨w.val, by omega⟩
    else if hlt : countReach (M := M) (C := C) reach (w.val - n₀) < gTrim then
      ⟨n₀ + countReach (M := M) (C := C) reach (w.val - n₀), by omega⟩
    else ⟨0, by omega⟩
  let oldGate (i : Fin gTrim) : { g : Fin C.numGates //
      reach ⟨n₀ + g.val, by omega⟩ = true ∧
      countReach (M := M) (C := C) reach g.val = i.val } :=
    ⟨Classical.choose (countReach_surj C n₀ reach i.val i.isLt),
      Classical.choose_spec (countReach_surj C n₀ reach i.val i.isLt)⟩
  have newWire_lt_of_reach : ∀ {u v : Fin (n₀ + C.numGates)},
      u.val < v.val → reach u = true →
      (v.val < n₀ ∨ ∃ g : Fin C.numGates, v.val = n₀ + g.val ∧ reach v = true) →
      (newWire u).val < (newWire v).val := by
    intro u v huv hru hv
    by_cases hu0 : u.val < n₀
    · by_cases hv0 : v.val < n₀
      · simp [newWire, hu0, hv0, huv]
      · rcases hv with hvlt | ⟨g, hvg, hrv⟩
        · exact absurd hvlt hv0
        · have hv_lt : countReach (M := M) (C := C) reach (v.val - n₀) < gTrim := by
            rw [show v.val - n₀ = g.val by omega]
            exact countReach_lt_of_reach C n₀ reach g.isLt le_rfl (by
              have hf : (⟨n₀ + g.val, by omega⟩ : Fin (n₀ + C.numGates)) = v := Fin.ext hvg.symm
              rw [hf]; exact hrv)
          simp only [newWire, hu0, hv0, hv_lt, ↓reduceDIte, Fin.val_mk]
          omega
    · have hv0 : ¬ v.val < n₀ := by omega
      rcases hv with hvlt | ⟨g, hvg, hrv⟩
      · exact absurd hvlt hv0
      · have hv_lt : countReach (M := M) (C := C) reach (v.val - n₀) < gTrim := by
          rw [show v.val - n₀ = g.val by omega]
          exact countReach_lt_of_reach C n₀ reach g.isLt le_rfl (by
            have hf : (⟨n₀ + g.val, by omega⟩ : Fin (n₀ + C.numGates)) = v := Fin.ext hvg.symm
            rw [hf]; exact hrv)
        have hlt_c := countReach_lt_of_reach C n₀ reach
          (a := u.val - n₀) (b := v.val - n₀) (by omega) (by omega) (by
            have : n₀ + (u.val - n₀) = u.val := by omega
            simpa only [this] using hru)
        have hu_lt : countReach (M := M) (C := C) reach (u.val - n₀) < gTrim :=
          lt_trans hlt_c hv_lt
        simp only [newWire, hu0, hv0, hu_lt, hv_lt, ↓reduceDIte, Fin.val_mk]
        omega
  have hold_in : ∀ (i : Fin gTrim), ∃ ng : NormGate (n₀ + C.numGates),
      (normStep C n₀ hle (M + (oldGate i).1.val) (by omega)).2 = some ng ∧
      reach ng.in1 = true ∧ reach ng.in2 = true ∧
      ng.in1.val < n₀ + (oldGate i).1.val ∧ ng.in2.val < n₀ + (oldGate i).1.val := by
    intro i
    let g := (oldGate i).1
    have hrg := (oldGate i).2.1
    rcases reachAux_witness C n₀ hle C.numGates initReach ⟨n₀ + g.val, by omega⟩ hrg with
      hinit | ⟨g', ng', _, _, hng', hvin⟩
    · simp only [initReach, decide_eq_true_eq] at hinit
      have hg_eq : g = gOut := Fin.ext (by omega)
      cases hng0 : (normStep C n₀ hle (M + g.val) (by omega)).2 with
      | none =>
        exfalso
        have heq_s : normStep C n₀ hle (M + g.val) (by omega) =
            normStep C n₀ hle (M + gOut.val) (by omega) := by
          congr 1; exact congrArg (fun z : Fin C.numGates => M + z.val) hg_eq
        have hs_eq : (normStep C n₀ hle (M + g.val) (by omega)).2 =
            (normStep C n₀ hle (M + gOut.val) (by omega)).2 := congrArg Prod.snd heq_s
        rw [← hs_eq, hng0] at hout_some
        simp at hout_some
      | some ng =>
        have hc := hreach_closed g hrg ng hng0
        have hb := ((normStep_wire_bound C n₀ hle (M + g.val) (by omega)).2 ng hng0).choose_spec.2
        exact ⟨ng, rfl, hc.1, hc.2, by omega, by omega⟩
    · cases hng0 : (normStep C n₀ hle (M + g.val) (by omega)).2 with
      | none =>
        exfalso
        have hsom : (normStep C n₀ hle (M + g.val) (by omega)).2.isSome = true := by
          rcases hvin with hvin1 | hvin2
          · have hv1 : ng'.in1.val = n₀ + g.val := (congrArg Fin.val hvin1).symm
            exact normStep_isSome_congr C n₀ hle
              (by rw [hv1]; omega) _ _
              (((normStep_wire_bound C n₀ hle (M + g'.val)
                (by omega)).2 ng' hng').choose_spec.2.2.2.1 (by omega))
          · have hv2 : ng'.in2.val = n₀ + g.val := (congrArg Fin.val hvin2).symm
            exact normStep_isSome_congr C n₀ hle
              (by rw [hv2]; omega) _ _
              (((normStep_wire_bound C n₀ hle (M + g'.val)
                (by omega)).2 ng' hng').choose_spec.2.2.2.2 (by omega))
        rw [hng0] at hsom
        simp at hsom
      | some ng =>
        have hc := hreach_closed g hrg ng hng0
        have hb := ((normStep_wire_bound C n₀ hle (M + g.val) (by omega)).2 ng hng0).choose_spec.2
        exact ⟨ng, rfl, hc.1, hc.2, by omega, by omega⟩
  let trimGates : (i : Fin gTrim) → TrimGate (n₀ + i.val) := fun i =>
    let ng := Classical.choose (hold_in i)
    let hspec := Classical.choose_spec (hold_in i)
    have hr1 := hspec.2.1
    have hr2 := hspec.2.2.1
    have hlt1 : ng.in1.val < n₀ + (oldGate i).1.val := hspec.2.2.2.1
    have hlt2 : ng.in2.val < n₀ + (oldGate i).1.val := hspec.2.2.2.2
    have hnw1_lt : (newWire ng.in1).val < n₀ + i.val := by
      by_cases h0 : ng.in1.val < n₀
      · simp [newWire, h0]; omega
      · have hcm := countReach_lt_of_reach C n₀ reach
          (a := ng.in1.val - n₀) (b := (oldGate i).1.val) (by omega)
          (le_of_lt (oldGate i).1.isLt) (by
            rw [show (⟨n₀ + (ng.in1.val - n₀), by omega⟩ : Fin (n₀ + C.numGates)) = ng.in1
              from Fin.ext (by change n₀ + (ng.in1.val - n₀) = ng.in1.val; omega)]
            exact hr1)
        rw [(oldGate i).2.2] at hcm
        have hc_lt : countReach (M := M) (C := C) reach (ng.in1.val - n₀) < gTrim :=
          lt_trans hcm i.isLt
        simp only [newWire, h0, hc_lt, ↓reduceDIte, Fin.val_mk]
        omega
    have hnw2_lt : (newWire ng.in2).val < n₀ + i.val := by
      by_cases h0 : ng.in2.val < n₀
      · simp [newWire, h0]; omega
      · have hcm := countReach_lt_of_reach C n₀ reach
          (a := ng.in2.val - n₀) (b := (oldGate i).1.val) (by omega)
          (le_of_lt (oldGate i).1.isLt) (by
            rw [show (⟨n₀ + (ng.in2.val - n₀), by omega⟩ : Fin (n₀ + C.numGates)) = ng.in2
              from Fin.ext (by change n₀ + (ng.in2.val - n₀) = ng.in2.val; omega)]
            exact hr2)
        rw [(oldGate i).2.2] at hcm
        have hc_lt : countReach (M := M) (C := C) reach (ng.in2.val - n₀) < gTrim :=
          lt_trans hcm i.isLt
        simp only [newWire, h0, hc_lt, ↓reduceDIte, Fin.val_mk]
        omega
    have hlt12 : (newWire ng.in1).val < (newWire ng.in2).val := by
      apply newWire_lt_of_reach ng.hlt hr1
      by_cases h0 : ng.in2.val < n₀
      · exact Or.inl h0
      · exact Or.inr ⟨⟨ng.in2.val - n₀, by omega⟩,
          by change ng.in2.val = n₀ + (ng.in2.val - n₀); omega, hr2⟩
    let tt' := if i.val = gTrim - 1 ∧ outFlip then fun x y => !(ng.tt x y) else ng.tt
    ⟨⟨(newWire ng.in1).val, hnw1_lt⟩, ⟨(newWire ng.in2).val, hnw2_lt⟩, hlt12, tt'⟩
  have hall_used : ∀ w : Fin (n₀ + gTrim - 1),
      ∃ i : Fin gTrim, (trimGates i).in1.val = w.val ∨ (trimGates i).in2.val = w.val := by
    intro w
    have hreach_w : ∃ u : Fin (n₀ + C.numGates),
        reach u = true ∧ (newWire u).val = w.val ∧ u.val < n₀ + gOut.val := by
      by_cases hw0 : w.val < n₀
      · refine ⟨⟨w.val, by omega⟩, hreach_inputs ⟨w.val, hw0⟩, ?_,
          by change w.val < n₀ + gOut.val; omega⟩
        simp [newWire, hw0]
      · let r := w.val - n₀
        have hr_lt : r < gTrim - 1 := by omega
        let i_w : Fin gTrim := ⟨r, by omega⟩
        let u := (oldGate i_w).1
        refine ⟨⟨n₀ + u.val, by omega⟩, (oldGate i_w).2.1, ?_, ?_⟩
        · have hcu : countReach (M := M) (C := C) reach u.val < gTrim := by
            rw [(oldGate i_w).2.2]; exact i_w.isLt
          simp only [newWire, show ¬ n₀ + u.val < n₀ by omega,
            show countReach (M := M) (C := C) reach (n₀ + u.val - n₀) < gTrim by
              rw [Nat.add_sub_cancel_left]; exact hcu,
            ↓reduceDIte, Fin.val_mk]
          rw [Nat.add_sub_cancel_left, (oldGate i_w).2.2]
          dsimp [i_w, r]; omega
        · by_contra hge
          change ¬ n₀ + u.val < n₀ + gOut.val at hge
          have hcm : gTrim - 1 ≤ countReach (M := M) (C := C) reach u.val := by
            rw [← hgOut_rank]
            exact countReach_mono C n₀ reach (by omega)
          rw [(oldGate i_w).2.2] at hcm
          dsimp [i_w, r] at hcm
          omega
    rcases hreach_w with ⟨u, hru, hnu, hu_lt⟩
    rcases reachAux_witness C n₀ hle C.numGates initReach u hru with
      hinit | ⟨g, ng, _, hrg, hng, hvin⟩
    · simp only [initReach, decide_eq_true_eq] at hinit
      omega
    · let rk := countReach (M := M) (C := C) reach g.val
      have hrk_lt : rk < gTrim := countReach_lt_of_reach C n₀ reach g.isLt le_rfl hrg
      let i : Fin gTrim := ⟨rk, hrk_lt⟩
      have hold_eq : (oldGate i).1 = g := by
        by_contra hne
        have hlt_or_gt : (oldGate i).1.val < g.val ∨ g.val < (oldGate i).1.val :=
          Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
        rcases hlt_or_gt with h1 | h2
        · have hcm := countReach_lt_of_reach C n₀ reach h1 (le_of_lt g.isLt) (oldGate i).2.1
          rw [(oldGate i).2.2] at hcm
          exact Nat.lt_irrefl rk hcm
        · have hcm := countReach_lt_of_reach C n₀ reach h2 (le_of_lt (oldGate i).1.isLt) hrg
          rw [(oldGate i).2.2] at hcm
          exact Nat.lt_irrefl rk hcm
      have hng_i : (Classical.choose (hold_in i)) = ng := by
        have h1 := (Classical.choose_spec (hold_in i)).1
        have heq_s : normStep C n₀ hle (M + (oldGate i).1.val) (by omega) =
            normStep C n₀ hle (M + g.val) (by omega) := by
          congr 1
          exact congrArg (fun z : Fin C.numGates => M + z.val) hold_eq
        exact Option.some.inj (((congrArg Prod.snd heq_s).symm.trans h1).symm.trans hng)
      refine ⟨i, ?_⟩
      rcases hvin with rfl | rfl
      · left; simp [trimGates, hng_i, hnu]
      · right; simp [trimGates, hng_i, hnu]
  let TC : TrimCircuit n₀ := ⟨gTrim, hgTrim_pos, trimGates, hall_used⟩
  refine ⟨TC, hgTrim_le, fun x => ?_⟩
  have hold_eq_fn : ∀ (g : Fin C.numGates) (hrg : reach ⟨n₀ + g.val, by omega⟩ = true),
      (oldGate ⟨countReach (M := M) (C := C) reach g.val,
        countReach_lt_of_reach C n₀ reach g.isLt le_rfl hrg⟩).1 = g := by
    intro g hrg
    let rk := countReach (M := M) (C := C) reach g.val
    let i : Fin gTrim := ⟨rk, countReach_lt_of_reach C n₀ reach g.isLt le_rfl hrg⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
    · have hcm := countReach_lt_of_reach C n₀ reach h1 (le_of_lt g.isLt) (oldGate i).2.1
      rw [(oldGate i).2.2] at hcm
      exact Nat.lt_irrefl rk hcm
    · have hcm := countReach_lt_of_reach C n₀ reach h2 (le_of_lt (oldGate i).1.isLt) hrg
      rw [(oldGate i).2.2] at hcm
      exact Nat.lt_irrefl rk hcm
  have hwire_eval : ∀ w : Fin (n₀ + C.numGates), reach w = true → w.val < n₀ + gOut.val →
      normWireEval C n₀ hle x w = TC.evalWire x (newWire w) := by
    intro w
    rcases w with ⟨wv, hwm⟩
    induction wv using Nat.strong_induction_on with
    | h wv ih =>
      intro hrw hlt_out
      by_cases h0 : wv < n₀
      · conv_lhs => rw [normWireEval]
        simp only [dif_pos h0]
        have hnw_eq : newWire ⟨wv, hwm⟩ = ⟨wv, by omega⟩ := by simp [newWire, h0]
        rw [hnw_eq]
        conv_rhs => rw [TrimCircuit.evalWire]
        simp [h0]
      · have hg_lt : wv - n₀ < C.numGates := by omega
        let g : Fin C.numGates := ⟨wv - n₀, hg_lt⟩
        have hg_val : g.val = wv - n₀ := rfl
        have hwv_eq : n₀ + g.val = wv := by omega
        have hfin_eq : (⟨n₀ + g.val, by omega⟩ : Fin (n₀ + C.numGates)) = ⟨wv, hwm⟩ :=
          Fin.ext hwv_eq
        have hrg : reach ⟨n₀ + g.val, by omega⟩ = true := by rw [hfin_eq]; exact hrw
        let rk := countReach (M := M) (C := C) reach g.val
        have hwv_lt : wv < n₀ + gOut.val := hlt_out
        have hrk_lt_top : rk < gTrim - 1 := by
          rw [← hgOut_rank]
          exact countReach_lt_of_reach C n₀ reach (show g.val < gOut.val by rw [hg_val]; omega)
            (le_of_lt gOut.isLt) hrg
        let i : Fin gTrim := ⟨rk, by omega⟩
        have hold_eq : (oldGate i).1 = g := hold_eq_fn g hrg
        have hspec := Classical.choose_spec (hold_in i)
        let ng := Classical.choose (hold_in i)
        have hng : (normStep C n₀ hle (M + g.val) (by omega)).2 = some ng := by
          have heq_s : normStep C n₀ hle (M + (oldGate i).1.val) (by omega) =
              normStep C n₀ hle (M + g.val) (by omega) := by
            congr 1
            exact congrArg (fun z : Fin C.numGates => M + z.val) hold_eq
          rw [← heq_s]
          exact hspec.1
        have hr1 := hspec.2.1
        have hr2 := hspec.2.2.1
        have hlt1 : ng.in1.val < n₀ + (wv - n₀) := by
          change ng.in1.val < n₀ + g.val
          rw [← hold_eq]
          exact hspec.2.2.2.1
        have hlt2 : ng.in2.val < n₀ + (wv - n₀) := by
          change ng.in2.val < n₀ + g.val
          rw [← hold_eq]
          exact hspec.2.2.2.2
        have h1_lt_wv : ng.in1.val < wv := by omega
        have h2_lt_wv : ng.in2.val < wv := by omega
        have h1_lt_out : (ng.in1 : Fin (n₀ + C.numGates)).val < n₀ + gOut.val := by
          have : wv < n₀ + gOut.val := hlt_out
          omega
        have h2_lt_out : (ng.in2 : Fin (n₀ + C.numGates)).val < n₀ + gOut.val := by
          have : wv < n₀ + gOut.val := hlt_out
          omega
        have ih1 := ih ng.in1.val h1_lt_wv ng.in1.isLt hr1 h1_lt_out
        have ih2 := ih ng.in2.val h2_lt_wv ng.in2.isLt hr2 h2_lt_out
        have hi_lt_tot : n₀ + i.val < n₀ + gTrim := by
          change n₀ + rk < n₀ + gTrim
          omega
        have hc_rk : rk < gTrim := lt_trans hrk_lt_top (by omega)
        have hnw_eq : newWire ⟨wv, hwm⟩ = ⟨n₀ + i.val, hi_lt_tot⟩ := by
          simp only [newWire, h0, show countReach (M := M) (C := C) reach (wv - n₀) < gTrim
            from hc_rk, ↓reduceDIte]
          exact Fin.ext rfl
        conv_lhs => rw [normWireEval]
        simp only [dif_neg h0]
        have hng_step : (normStep C n₀ hle (M + (wv - n₀)) (by omega)).2 = some ng := hng
        rw [hng_step]
        dsimp only
        rw [ih1, ih2, hnw_eq, TrimCircuit.evalWire_gate TC x i]
        dsimp only [TC, trimGates]
        have hnot_top : ¬ (i.val = gTrim - 1 ∧ outFlip = true) := fun ⟨heq, _⟩ => by
          change rk = gTrim - 1 at heq
          omega
        simp only [if_neg hnot_top]
        rfl
  let iOut : Fin gTrim := ⟨gTrim - 1, by omega⟩
  have hold_out : (oldGate iOut).1 = gOut := by
    have hi_eq : (⟨countReach (M := M) (C := C) reach gOut.val,
        countReach_lt_of_reach C n₀ reach gOut.isLt le_rfl hreach_out⟩ : Fin gTrim) = iOut :=
      Fin.ext hgOut_rank
    rw [← hi_eq]
    exact hold_eq_fn gOut hreach_out
  have hspec_out := Classical.choose_spec (hold_in iOut)
  set ngOut := Classical.choose (hold_in iOut)
  have hng_out : (normStep C n₀ hle (M + gOut.val) (by omega)).2 = some ngOut := by
    have heq_s : normStep C n₀ hle (M + (oldGate iOut).1.val) (by omega) =
        normStep C n₀ hle (M + gOut.val) (by omega) := by
      congr 1
      exact congrArg (fun z : Fin C.numGates => M + z.val) hold_out
    rw [← heq_s]
    exact hspec_out.1
  have hr1 := hspec_out.2.1
  have hr2 := hspec_out.2.2.1
  have hlt1 : ngOut.in1.val < n₀ + gOut.val := by rw [← hold_out]; exact hspec_out.2.2.2.1
  have hlt2 : ngOut.in2.val < n₀ + gOut.val := by rw [← hold_out]; exact hspec_out.2.2.2.2
  have hev1 := hwire_eval ngOut.in1 hr1 (by omega)
  have hev2 := hwire_eval ngOut.in2 hr2 (by omega)
  have hce := hC_ext x
  rw [hout_eq, evalNormWire] at hce
  rw [← hce]
  conv_rhs => rw [normWireEval]
  have hnot0 : ¬ n₀ + gOut.val < n₀ := by omega
  simp only [hnot0, ↓reduceDIte]
  have hng_step : (normStep C n₀ hle (M + (n₀ + gOut.val - n₀)) (by omega)).2 = some ngOut := by
    have heq_w : normStep C n₀ hle (M + (n₀ + gOut.val - n₀)) (by omega) =
        normStep C n₀ hle (M + gOut.val) (by omega) := by congr 1; omega
    rw [heq_w]
    exact hng_out
  rw [hng_step]
  dsimp only
  rw [hev1, hev2]
  have hev_top : TC.eval x = TC.evalWire x ⟨n₀ + iOut.val, by
      change n₀ + iOut.val < n₀ + gTrim; omega⟩ := by
    dsimp [TrimCircuit.eval]
    congr 1
    exact Fin.ext (by dsimp [TC, iOut]; omega)
  rw [hev_top, TrimCircuit.evalWire_gate TC x iOut]
  dsimp only [TC, trimGates]
  have hiOut_val : iOut.val = gTrim - 1 := rfl
  cases outFlip <;> simp [hiOut_val] <;> rfl

/-! ### Part 1B.2 Step B: 3-Valent Leaf Graph, Edge-Site `Deg4Graph`, and Factor Contraction -/

/-- A connected finite multigraph with half-edges partitioned into 3-valent internal vertices and
1-valent leaves. -/
structure CubicLeafGraph where
  numVerts : ℕ
  numEdges : ℕ
  isThree : Fin numVerts → Bool
  ep : Fin numEdges → Bool → Σ v : Fin numVerts, Fin (if isThree v then 3 else 1)
  ep_bij : Function.Bijective (fun p : Fin numEdges × Bool => ep p.1 p.2)
  vert_conn : ∀ S : Finset (Fin numVerts), S.Nonempty → S ≠ Finset.univ →
    ∃ e : Fin numEdges,
      ((ep e false).1 ∈ S ∧ (ep e true).1 ∉ S) ∨
      ((ep e true).1 ∈ S ∧ (ep e false).1 ∉ S)
  has_three : ∃ v : Fin numVerts, isThree v = true

lemma sigma_fin_ext {V : Type*} {d : V → ℕ} {v₁ v₂ : V}
    {k₁ : Fin (d v₁)} {k₂ : Fin (d v₂)} (hv : v₁ = v₂) (hk : k₁.val = k₂.val) :
    (⟨v₁, k₁⟩ : Σ v : V, Fin (d v)) = ⟨v₂, k₂⟩ := by
  subst hv
  congr 1
  exact Fin.ext hk

noncomputable def CubicLeafGraph.ofInvEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (isThree : V → Bool)
    (opp : (Σ v : V, Fin (if isThree v then 3 else 1)) →
      (Σ v : V, Fin (if isThree v then 3 else 1)))
    (hopp_inv : Function.Involutive opp)
    (hopp_ne : ∀ h, opp h ≠ h) :
    let H := Σ v : V, Fin (if isThree v then 3 else 1)
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let eH : H ≃ Fin (Fintype.card H) := Fintype.equivFin H
    let Edge := { h : H // (eH h).val < (eH (opp h)).val }
    let isThree' : Fin (Fintype.card V) → Bool := fun v => isThree (eV.symm v)
    (Fin (Fintype.card Edge) × Bool) ≃
      Σ v : Fin (Fintype.card V), Fin (if isThree' v then 3 else 1) :=
  let H := Σ v : V, Fin (if isThree v then 3 else 1)
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eH : H ≃ Fin (Fintype.card H) := Fintype.equivFin H
  let Edge := { h : H // (eH h).val < (eH (opp h)).val }
  let eE : Edge ≃ Fin (Fintype.card Edge) := Fintype.equivFin Edge
  let hopp_lt : ∀ h : H, ¬ (eH h).val < (eH (opp h)).val →
      (eH (opp h)).val < (eH (opp (opp h))).val := fun h hnot => by
    rw [hopp_inv h]
    have hne : eH (opp h) ≠ eH h := fun heq => hopp_ne h (eH.injective heq)
    have hv : (eH (opp h)).val ≠ (eH h).val := Fin.val_ne_of_ne hne
    omega
  let pairEquiv : Edge × Bool ≃ H :=
    { toFun := fun p => if p.2 then opp p.1.1 else p.1.1
      invFun := fun h =>
        if hlt : (eH h).val < (eH (opp h)).val then (⟨h, hlt⟩, false)
        else (⟨opp h, hopp_lt h hlt⟩, true)
      left_inv := fun p => by
        rcases p with ⟨⟨h, hlt⟩, b⟩
        cases b
        · simp [hlt]
        · dsimp only
          rw [if_pos rfl, dif_neg (by rw [hopp_inv h]; exact Nat.not_lt_of_gt hlt)]
          simp [hopp_inv h]
      right_inv := fun h => by
        by_cases hlt : (eH h).val < (eH (opp h)).val
        · simp [hlt]
        · simp [hlt, hopp_inv h] }
  let isThree' : Fin (Fintype.card V) → Bool := fun v => isThree (eV.symm v)
  let vMap : H ≃ Σ v : Fin (Fintype.card V), Fin (if isThree' v then 3 else 1) :=
    { toFun := fun h => ⟨eV h.1, Fin.cast (by simp [isThree']) h.2⟩
      invFun := fun p => ⟨eV.symm p.1, Fin.cast (by simp [isThree']) p.2⟩
      left_inv := fun h =>
        sigma_fin_ext (d := fun v => if isThree v then 3 else 1)
          (eV.symm_apply_apply h.1) (by simp)
      right_inv := fun p =>
        sigma_fin_ext (d := fun v => if isThree' v then 3 else 1)
          (eV.apply_symm_apply p.1) (by simp) }
  ((eE.symm.prodCongr (Equiv.refl Bool)).trans pairEquiv).trans vMap

lemma CubicLeafGraph.ofInvEquiv_symm_true {V : Type*} [Fintype V] [DecidableEq V]
    (isThree : V → Bool)
    (opp : (Σ v : V, Fin (if isThree v then 3 else 1)) →
      (Σ v : V, Fin (if isThree v then 3 else 1)))
    (hopp_inv : Function.Involutive opp)
    (hopp_ne : ∀ h, opp h ≠ h)
    (e : Fin (Fintype.card { h : Σ v : V, Fin (if isThree v then 3 else 1) //
      (Fintype.equivFin _ h).val < (Fintype.equivFin _ (opp h)).val })) :
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let isThree' : Fin (Fintype.card V) → Bool := fun v => isThree (eV.symm v)
    let vMap : (Σ v : V, Fin (if isThree v then 3 else 1)) ≃
        Σ v : Fin (Fintype.card V), Fin (if isThree' v then 3 else 1) :=
      { toFun := fun h => ⟨eV h.1, Fin.cast (by simp [isThree']) h.2⟩
        invFun := fun p => ⟨eV.symm p.1, Fin.cast (by simp [isThree']) p.2⟩
        left_inv := fun h => sigma_fin_ext (d := fun v => if isThree v then 3 else 1)
          (eV.symm_apply_apply h.1) (by simp)
        right_inv := fun p => sigma_fin_ext (d := fun v => if isThree' v then 3 else 1)
          (eV.apply_symm_apply p.1) (by simp) }
    let fullEquiv := CubicLeafGraph.ofInvEquiv isThree opp hopp_inv hopp_ne
    vMap.symm (fullEquiv (e, true)) = opp (vMap.symm (fullEquiv (e, false))) := by
  intro eV isThree' vMap fullEquiv
  dsimp only [fullEquiv, CubicLeafGraph.ofInvEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, id_eq]
  rw [show vMap.symm (vMap _) = _ from vMap.symm_apply_apply _]
  rw [show vMap.symm (vMap _) = _ from vMap.symm_apply_apply _]
  rfl

/-- Builds a `CubicLeafGraph` from a fixed-point-free involution on half-edges over `V`. -/
noncomputable def CubicLeafGraph.ofInvolution {V : Type*} [Fintype V] [DecidableEq V]
    (isThree : V → Bool)
    (opp : (Σ v : V, Fin (if isThree v then 3 else 1)) →
      (Σ v : V, Fin (if isThree v then 3 else 1)))
    (hopp_inv : Function.Involutive opp)
    (hopp_ne : ∀ h, opp h ≠ h)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ h : Σ v : V, Fin (if isThree v then 3 else 1), h.1 ∈ S ∧ (opp h).1 ∉ S)
    (hthree : ∃ v : V, isThree v = true) : CubicLeafGraph := by
  classical
  let H := Σ v : V, Fin (if isThree v then 3 else 1)
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eH : H ≃ Fin (Fintype.card H) := Fintype.equivFin H
  let Edge := { h : H // (eH h).val < (eH (opp h)).val }
  let isThree' : Fin (Fintype.card V) → Bool := fun v => isThree (eV.symm v)
  let fullEquiv := CubicLeafGraph.ofInvEquiv isThree opp hopp_inv hopp_ne
  refine ⟨Fintype.card V, Fintype.card Edge, isThree', fun e b => fullEquiv (e, b),
    fullEquiv.bijective, ?_, ?_⟩
  · intro S hSne hSuniv
    let S' : Finset V := Finset.univ.filter fun v => eV v ∈ S
    have hS'ne : S'.Nonempty := by
      rcases hSne with ⟨u, hu⟩
      exact ⟨eV.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩⟩
    have hS'univ : S' ≠ Finset.univ := by
      intro h
      apply hSuniv
      rw [Finset.eq_univ_iff_forall]
      intro u
      have hu : eV.symm u ∈ S' := by rw [h]; exact Finset.mem_univ _
      simpa [S'] using (Finset.mem_filter.mp hu).2
    rcases hconn S' hS'ne hS'univ with ⟨h, hhS, hnoS⟩
    have hhh : eV h.1 ∈ S := (Finset.mem_filter.mp hhS).2
    have hnh : eV (opp h).1 ∉ S := fun hm =>
      hnoS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    let p := fullEquiv.symm ⟨eV h.1, Fin.cast
      (congrArg (fun u => if isThree u = true then 3 else 1) (eV.symm_apply_apply h.1).symm)
      h.2⟩
    refine ⟨p.1, ?_⟩
    have hev : ∀ e b, (fullEquiv (e, b)).1 =
        eV (if b then opp ((Fintype.equivFin Edge).symm e).1
            else ((Fintype.equivFin Edge).symm e).1).1 := by
      intro e b
      cases b <;> rfl
    have hp_val : fullEquiv (p.1, p.2) =
        ⟨eV h.1, Fin.cast
          (congrArg (fun u => if isThree u = true then 3 else 1) (eV.symm_apply_apply h.1).symm)
          h.2⟩ :=
      fullEquiv.apply_symm_apply _
    have hp1 : (fullEquiv (p.1, p.2)).1 = eV h.1 := congrArg Sigma.fst hp_val
    have hpre_eq : (if p.2 then opp ((Fintype.equivFin Edge).symm p.1).1
        else ((Fintype.equivFin Edge).symm p.1).1) = h := by
      have hfst : (if p.2 then opp ((Fintype.equivFin Edge).symm p.1).1
          else ((Fintype.equivFin Edge).symm p.1).1).1 = h.1 :=
        eV.injective (by rw [← hev p.1 p.2, hp1])
      have hval : ∀ e b, (fullEquiv (e, b)).2.val =
          (if b then opp ((Fintype.equivFin Edge).symm e).1
            else ((Fintype.equivFin Edge).symm e).1).2.val := fun e b => by cases b <;> rfl
      have hsnd := congrArg (fun x => (x.2 : Fin _).val) hp_val
      have hsnd' : (if p.2 then opp ((Fintype.equivFin Edge).symm p.1).1
          else ((Fintype.equivFin Edge).symm p.1).1).2.val = h.2.val := by
        rw [← hval p.1 p.2]
        simpa [isThree'] using hsnd
      exact sigma_fin_ext hfst hsnd'
    cases hp2 : p.2
    · left
      simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hpre_eq
      have hpt : (fullEquiv (p.1, false)).1 = eV h.1 := by
        rw [hev, if_neg Bool.false_ne_true, hpre_eq]
      have hptt : (fullEquiv (p.1, true)).1 = eV (opp h).1 := by
        rw [hev, if_pos rfl, hpre_eq]
      exact ⟨by simpa [hpt] using hhh, by simpa [hptt] using hnh⟩
    · right
      simp only [hp2, ↓reduceIte] at hpre_eq
      have hpt : (fullEquiv (p.1, true)).1 = eV h.1 := by rw [hev, if_pos rfl, hpre_eq]
      have hpf : (fullEquiv (p.1, false)).1 = eV (opp h).1 := by
        rw [hev, if_neg Bool.false_ne_true, ← hpre_eq, hopp_inv]
      exact ⟨by simpa [hpt] using hhh, by simpa [hpf] using hnh⟩
  · rcases hthree with ⟨v, hv⟩
    exact ⟨eV v, by simpa [isThree'] using hv⟩

def CubicLeafGraph.stepHalf (G : CubicLeafGraph) (dir : Bool)
    (p : Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1)) :
    Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1) :=
  if h3 : G.isThree p.1 = true then
    ⟨p.1, Fin.cast (by simp [h3])
      ⟨(p.2.val + if dir then 2 else 1) % 3, Nat.mod_lt _ (by decide)⟩⟩
  else p

lemma CubicLeafGraph.stepHalf_inv (G : CubicLeafGraph) (dir : Bool)
    (p : Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1)) :
    G.stepHalf (!dir) (G.stepHalf dir p) = p := by
  rcases p with ⟨v, k⟩
  unfold CubicLeafGraph.stepHalf
  by_cases h3 : G.isThree v = true
  · rw [dif_pos h3]
    dsimp only
    rw [dif_pos h3]
    refine sigma_fin_ext (d := fun u => if G.isThree u then 3 else 1) rfl ?_
    have hk : k.val < 3 := by
      have h := k.isLt
      simp only [h3, ↓reduceIte] at h
      exact h
    cases dir <;> simp <;> omega
  · rw [dif_neg h3, dif_neg h3]

noncomputable def CubicLeafGraph.epEquiv (G : CubicLeafGraph) :
    (Fin G.numEdges × Bool) ≃ Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1) :=
  Equiv.ofBijective (fun p => G.ep p.1 p.2) G.ep_bij

noncomputable def CubicLeafGraph.stepPair (G : CubicLeafGraph)
    (e : Fin G.numEdges) (b dir : Bool) : Fin G.numEdges × Bool :=
  G.epEquiv.symm (G.stepHalf dir (G.ep e b))

lemma CubicLeafGraph.stepPair_inv (G : CubicLeafGraph)
    (e : Fin G.numEdges) (b dir : Bool) :
    let q := G.stepPair e b dir
    G.stepPair q.1 q.2 (!dir) = (e, b) := by
  dsimp only [CubicLeafGraph.stepPair]
  have h1 : G.ep (G.epEquiv.symm (G.stepHalf dir (G.ep e b))).1
      (G.epEquiv.symm (G.stepHalf dir (G.ep e b))).2 = G.stepHalf dir (G.ep e b) := by
    change G.epEquiv (G.epEquiv.symm (G.stepHalf dir (G.ep e b))) = _
    exact G.epEquiv.apply_symm_apply _
  rw [h1, G.stepHalf_inv dir]
  exact G.epEquiv.symm_apply_apply (e, b)

/-- The degree-4 edge-site walk `Deg4Graph` induced by a `CubicLeafGraph` (`walks.md` §2). -/
noncomputable def CubicLeafGraph.toDeg4Graph (G : CubicLeafGraph) : Deg4Graph G.numEdges where
  adjCount e e' :=
    (Finset.univ.filter fun p : Bool × Bool => (G.stepPair e p.1 p.2).1 = e').card
  symm e e' := by
    classical
    refine Finset.card_bij
      (fun p _ => ((G.stepPair e p.1 p.2).2, !p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hinv := G.stepPair_inv e p.1 p.2
      dsimp only at hinv
      rw [hp] at hinv
      exact congrArg Prod.fst hinv
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hfst : (G.stepPair e p₁.1 p₁.2).1 = (G.stepPair e p₂.1 p₂.2).1 := hp₁.trans hp₂.symm
      have hsnd : (G.stepPair e p₁.1 p₁.2).2 = (G.stepPair e p₂.1 p₂.2).2 := congrArg Prod.fst heq
      have hdir : p₁.2 = p₂.2 := Bool.not_inj (congrArg Prod.snd heq)
      have hsp : G.stepPair e p₁.1 p₁.2 = G.stepPair e p₂.1 p₂.2 := Prod.ext hfst hsnd
      have hinv1 := G.stepPair_inv e p₁.1 p₁.2
      have hinv2 := G.stepPair_inv e p₂.1 p₂.2
      dsimp only at hinv1 hinv2
      rw [hsp, hdir] at hinv1
      rw [hinv1] at hinv2
      exact Prod.ext (congrArg Prod.snd hinv2) hdir
    · intro p' hp'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      let q := G.stepPair e' p'.1 p'.2
      refine ⟨(q.2, !p'.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hinv := G.stepPair_inv e' p'.1 p'.2
        dsimp only at hinv
        change G.stepPair q.1 q.2 (!p'.2) = (e', p'.1) at hinv
        rw [hp'] at hinv
        exact congrArg Prod.fst hinv
      · have hinv := G.stepPair_inv e' p'.1 p'.2
        dsimp only at hinv
        change G.stepPair q.1 q.2 (!p'.2) = (e', p'.1) at hinv
        rw [hp'] at hinv
        ext <;> simp [q, hinv]
  row_sum_four e := by
    classical
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Bool × Bool => (G.stepPair e p.1 p.2).1)
      (s := (Finset.univ : Finset (Bool × Bool)))
      (t := (Finset.univ : Finset (Fin G.numEdges)))
      (fun p _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at hsum
    simpa [Nat.add_comm] using hsum.symm
  connected T hTne hTuniv := by
    classical
    by_cases hmix : ∃ (e : Fin G.numEdges) (b : Bool) (e' : Fin G.numEdges) (b' : Bool),
        e ∈ T ∧ e' ∉ T ∧ (G.ep e b).1 = (G.ep e' b').1
    · rcases hmix with ⟨e, b, e', b', heT, he'T, hv_eq⟩
      have hne_e : e ≠ e' := fun h => he'T (h ▸ heT)
      have hne_ep : G.ep e b ≠ G.ep e' b' := by
        intro h
        have hpb : (e, b) = (e', b') := G.ep_bij.1 h
        exact hne_e (congrArg Prod.fst hpb)
      have h3 : G.isThree (G.ep e b).1 = true := by
        by_contra hf
        have hf' : G.isThree (G.ep e b).1 = false := Bool.eq_false_iff.mpr hf
        have hf'' : G.isThree (G.ep e' b').1 = false := hv_eq ▸ hf'
        apply hne_ep
        have h1 : (G.ep e b).2.val = 0 := by
          have h := (G.ep e b).2.isLt
          simp only [hf', Bool.false_eq_true, ↓reduceIte] at h
          omega
        have h2 : (G.ep e' b').2.val = 0 := by
          have h := (G.ep e' b').2.isLt
          simp only [hf'', Bool.false_eq_true, ↓reduceIte] at h
          omega
        exact sigma_fin_ext (d := fun u => if G.isThree u then 3 else 1)
          hv_eq (h1.trans h2.symm)
      have hne_k : (G.ep e b).2.val ≠ (G.ep e' b').2.val := by
        intro hk
        apply hne_ep
        exact sigma_fin_ext hv_eq hk
      have h3' : G.isThree (G.ep e' b').1 = true := hv_eq ▸ h3
      have hk1 : (G.ep e b).2.val < 3 := by
        have h := (G.ep e b).2.isLt
        simp only [h3, ↓reduceIte] at h
        exact h
      have hk2 : (G.ep e' b').2.val < 3 := by
        have h := (G.ep e' b').2.isLt
        simp only [h3', ↓reduceIte] at h
        exact h
      have hdir : ∃ dir : Bool,
          ((G.ep e b).2.val + if dir then 2 else 1) % 3 = (G.ep e' b').2.val := by
        by_cases h1 : ((G.ep e b).2.val + 1) % 3 = (G.ep e' b').2.val
        · exact ⟨false, by simpa using h1⟩
        · exact ⟨true, by simp; omega⟩
      rcases hdir with ⟨dir, hstep_k⟩
      have hhalf : G.stepHalf dir (G.ep e b) = G.ep e' b' := by
        unfold CubicLeafGraph.stepHalf
        rw [dif_pos h3]
        exact sigma_fin_ext (d := fun u => if G.isThree u then 3 else 1)
          hv_eq (by exact hstep_k)
      have hsp : G.stepPair e b dir = (e', b') := by
        dsimp only [CubicLeafGraph.stepPair]
        rw [hhalf]
        exact G.epEquiv.symm_apply_apply (e', b')
      refine ⟨e, heT, e', he'T, Finset.card_pos.mpr ⟨(b, dir), ?_⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsp]
    · push Not at hmix
      let S : Finset (Fin G.numVerts) :=
        Finset.univ.filter fun v => ∃ e ∈ T, ∃ b : Bool, (G.ep e b).1 = v
      have hSne : S.Nonempty := by
        rcases hTne with ⟨e, he⟩
        exact ⟨(G.ep e false).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, false, rfl⟩⟩
      have hSuniv : S ≠ Finset.univ := by
        have hne_univ : ∃ e₀, e₀ ∉ T := by
          by_contra hall
          push Not at hall
          apply hTuniv
          exact Finset.eq_univ_iff_forall.mpr hall
        rcases hne_univ with ⟨e₀, he₀⟩
        intro hS
        have hm : (G.ep e₀ false).1 ∈ S := by rw [hS]; exact Finset.mem_univ _
        rcases (Finset.mem_filter.mp hm).2 with ⟨e, heT, b, heq⟩
        exact hmix e b e₀ false heT he₀ heq
      rcases G.vert_conn S hSne hSuniv with ⟨ec, ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩⟩
      · exfalso
        by_cases hec : ec ∈ T
        · apply hc2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ec, hec, true, rfl⟩
        · rcases (Finset.mem_filter.mp hc1).2 with ⟨e, heT, b, heq⟩
          exact hmix e b ec false heT hec heq
      · exfalso
        by_cases hec : ec ∈ T
        · apply hc2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ec, hec, false, rfl⟩
        · rcases (Finset.mem_filter.mp hc1).2 with ⟨e, heT, b, heq⟩
          exact hmix e b ec true heT hec heq

/-! ### Circuit Factor Graph on `2g + 2` Vertices (`walks.md` §1) -/

def listIdx {α : Type*} [DecidableEq α] :
    (l : List α) → (x : α) → x ∈ l → Fin l.length
  | [], _, hx => False.elim (List.not_mem_nil hx)
  | hd :: tl, x, hx =>
    if h : hd = x then ⟨0, by simp⟩
    else ⟨(listIdx tl x ((List.mem_cons.mp hx).resolve_left (Ne.symm h))).val + 1, by simp⟩

private lemma listIdx_getElem {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (x : α) (hx : x ∈ l), l[(listIdx l x hx).val] = x
  | [], _, hx => False.elim (List.not_mem_nil hx)
  | hd :: tl, x, hx => by
    unfold listIdx
    split_ifs with h
    · exact h
    · exact listIdx_getElem tl x ((List.mem_cons.mp hx).resolve_left (Ne.symm h))

private lemma getElem_listIdx {α : Type*} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (i : Fin l.length) (hx : l[i.val] ∈ l),
      listIdx l l[i.val] hx = i
  | [], _, i, _ => Fin.elim0 i
  | hd :: tl, _, ⟨0, _⟩, hx => by
    unfold listIdx
    simp
  | hd :: tl, hl, ⟨i + 1, hi⟩, hx => by
    have hnd := List.nodup_cons.mp hl
    have hlen : i < tl.length := by simp at hi; omega
    have hmem : tl[i]'hlen ∈ tl := List.getElem_mem hlen
    have hne : hd ≠ tl[i]'hlen := fun heq => hnd.1 (heq ▸ hmem)
    simp only [listIdx, List.getElem_cons_succ, dif_neg hne]
    apply Fin.ext
    dsimp only [Fin.val_mk]
    have ih := getElem_listIdx tl hnd.2 ⟨i, hlen⟩ hmem
    exact congrArg (· + 1) (congrArg Fin.val ih)

def trimSlotWire {n₀ : ℕ} (TC : TrimCircuit n₀) (i : Fin TC.numGates) (s : Fin 2) :
    Fin (n₀ + TC.numGates - 1) :=
  if s.val = 0 then
    ⟨(TC.gates i).in1.val, by have := (TC.gates i).in1.isLt; have := i.isLt; omega⟩
  else
    ⟨(TC.gates i).in2.val, by have := (TC.gates i).in2.isLt; have := i.isLt; omega⟩

def trimSlotUses {n₀ : ℕ} (TC : TrimCircuit n₀) (w : Fin (n₀ + TC.numGates - 1)) :
    List (Fin TC.numGates × Fin 2) :=
  ((List.finRange (2 * TC.numGates)).map fun k =>
    (⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩, ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩)).filter
    fun p => trimSlotWire TC p.1 p.2 == w

lemma trimSlotUses_nodup {n₀ : ℕ} (TC : TrimCircuit n₀) (w : Fin (n₀ + TC.numGates - 1)) :
    (trimSlotUses TC w).Nodup := by
  have hinj : Function.Injective (fun k : Fin (2 * TC.numGates) =>
      ((⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩,
        ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩) : Fin TC.numGates × Fin 2)) := by
    intro a b h
    have h1 : a.val / 2 = b.val / 2 := Fin.ext_iff.mp (congrArg Prod.fst h)
    have h2 : a.val % 2 = b.val % 2 := Fin.ext_iff.mp (congrArg Prod.snd h)
    exact Fin.ext (by omega)
  exact ((List.nodup_finRange (2 * TC.numGates)).map hinj).filter _

lemma mem_trimSlotUses {n₀ : ℕ} (TC : TrimCircuit n₀) (w : Fin (n₀ + TC.numGates - 1))
    (p : Fin TC.numGates × Fin 2) :
    p ∈ trimSlotUses TC w ↔ trimSlotWire TC p.1 p.2 = w := by
  simp only [trimSlotUses, List.mem_filter, List.mem_map, List.mem_finRange, true_and, beq_iff_eq]
  constructor
  · rintro ⟨_, hw⟩; exact hw
  · intro hw
    exact ⟨⟨⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩,
      Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩, hw⟩

lemma trimSlotUses_pos {n₀ : ℕ} (TC : TrimCircuit n₀) (w : Fin (n₀ + TC.numGates - 1)) :
    1 ≤ (trimSlotUses TC w).length := by
  rcases TC.all_used w with ⟨i, h1 | h2⟩
  · have hmem : (i, (0 : Fin 2)) ∈ trimSlotUses TC w :=
      (mem_trimSlotUses TC w (i, 0)).mpr (Fin.ext (by simp [trimSlotWire, h1]))
    exact List.length_pos_iff_exists_mem.mpr ⟨_, hmem⟩
  · have hmem : (i, (1 : Fin 2)) ∈ trimSlotUses TC w :=
      (mem_trimSlotUses TC w (i, 1)).mpr (Fin.ext (by simp [trimSlotWire, h2]))
    exact List.length_pos_iff_exists_mem.mpr ⟨_, hmem⟩

lemma trimSlotUses_sum_length {n₀ : ℕ} (TC : TrimCircuit n₀) :
    ∑ w : Fin (n₀ + TC.numGates - 1), (trimSlotUses TC w).length = 2 * TC.numGates := by
  have hcard : ∀ w : Fin (n₀ + TC.numGates - 1), (trimSlotUses TC w).length =
      (Finset.univ.filter fun p : Fin TC.numGates × Fin 2 =>
        trimSlotWire TC p.1 p.2 = w).card := by
    intro w
    rw [← List.toFinset_card_of_nodup (trimSlotUses_nodup TC w)]
    congr 1
    ext p
    simp [mem_trimSlotUses]
  simp_rw [hcard]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin TC.numGates × Fin 2 => trimSlotWire TC p.1 p.2)
    (s := (Finset.univ : Finset (Fin TC.numGates × Fin 2)))
    (t := (Finset.univ : Finset (Fin (n₀ + TC.numGates - 1))))
    (fun p _ => Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hfib
  rw [← hfib, mul_comm]

inductive CircuitVert {n₀ : ℕ} (TC : TrimCircuit n₀) where
  | gate (i : Fin TC.numGates)
  | fan (w : Fin (n₀ + TC.numGates - 1)) (k : Fin ((trimSlotUses TC w).length - 1))
  | inLeaf (i : Fin n₀)
  | outLeaf
  deriving DecidableEq

def circuitVertEquiv {n₀ : ℕ} (TC : TrimCircuit n₀) :
    CircuitVert TC ≃
      Fin TC.numGates ⊕ (Σ w : Fin (n₀ + TC.numGates - 1),
        Fin ((trimSlotUses TC w).length - 1)) ⊕ Fin n₀ ⊕ Unit where
  toFun
    | .gate i => Sum.inl i
    | .fan w k => Sum.inr (Sum.inl ⟨w, k⟩)
    | .inLeaf i => Sum.inr (Sum.inr (Sum.inl i))
    | .outLeaf => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl i => .gate i
    | Sum.inr (Sum.inl ⟨w, k⟩) => .fan w k
    | Sum.inr (Sum.inr (Sum.inl i)) => .inLeaf i
    | Sum.inr (Sum.inr (Sum.inr ())) => .outLeaf
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ | _ | ⟨⟩ <;> rfl

noncomputable instance {n₀ : ℕ} (TC : TrimCircuit n₀) : Fintype (CircuitVert TC) :=
  Fintype.ofEquiv _ (circuitVertEquiv TC).symm

lemma card_circuitVert {n₀ : ℕ} (TC : TrimCircuit n₀) :
    Fintype.card (CircuitVert TC) = 2 * TC.numGates + 2 := by
  rw [Fintype.card_congr (circuitVertEquiv TC)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_unit]
  have h1 : ∀ w ∈ (Finset.univ : Finset (Fin (n₀ + TC.numGates - 1))),
      1 ≤ (trimSlotUses TC w).length := fun w _ => trimSlotUses_pos TC w
  have hsum : (∑ w : Fin (n₀ + TC.numGates - 1), ((trimSlotUses TC w).length - 1)) +
      (n₀ + TC.numGates - 1) = ∑ w : Fin (n₀ + TC.numGates - 1), (trimSlotUses TC w).length := by
    have hconst : ∑ _w : Fin (n₀ + TC.numGates - 1), 1 = n₀ + TC.numGates - 1 := by simp
    conv_lhs => arg 2; rw [← hconst]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hpos := h1 w hw
    omega
  rw [trimSlotUses_sum_length TC] at hsum
  have hg : 1 ≤ TC.numGates := TC.hg
  omega

def circuitIsThree {n₀ : ℕ} {TC : TrimCircuit n₀} : CircuitVert TC → Bool
  | .gate _ => true
  | .fan _ _ => true
  | .inLeaf _ => false
  | .outLeaf => false

private lemma circuitHalf_ext {n₀ : ℕ} {TC : TrimCircuit n₀} {v₁ v₂ : CircuitVert TC}
    {k₁ : Fin (if circuitIsThree v₁ then 3 else 1)}
    {k₂ : Fin (if circuitIsThree v₂ then 3 else 1)}
    (hv : v₁ = v₂) (hk : k₁.val = k₂.val) :
    (⟨v₁, k₁⟩ : Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1)) = ⟨v₂, k₂⟩ :=
  sigma_fin_ext (d := fun v => if circuitIsThree v then 3 else 1) hv hk

def circuitWireStart {n₀ : ℕ} (TC : TrimCircuit n₀) (w : Fin (n₀ + TC.numGates - 1)) :
    Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1) :=
  if h : w.val < n₀ then ⟨.inLeaf ⟨w.val, h⟩, 0⟩
  else ⟨.gate ⟨w.val - n₀, by omega⟩, ⟨2, by simp [circuitIsThree]⟩⟩

def circuitWireSlot {n₀ : ℕ} (TC : TrimCircuit n₀) (p : Fin TC.numGates × Fin 2) :
    Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1) :=
  ⟨.gate p.1, ⟨p.2.val, by have := p.2.isLt; simp [circuitIsThree]; omega⟩⟩

def circuitWireFirst {n₀ : ℕ} (TC : TrimCircuit n₀) (w : Fin (n₀ + TC.numGates - 1)) :
    Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1) :=
  if h : 1 < (trimSlotUses TC w).length then
    ⟨.fan w ⟨0, by omega⟩, ⟨0, by simp [circuitIsThree]⟩⟩
  else circuitWireSlot TC ((trimSlotUses TC w)[0]'(trimSlotUses_pos TC w))

def circuitWireNext {n₀ : ℕ} (TC : TrimCircuit n₀) (w : Fin (n₀ + TC.numGates - 1))
    (k : ℕ) (hk : k < (trimSlotUses TC w).length - 1) :
    Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1) :=
  if h : k + 1 < (trimSlotUses TC w).length - 1 then
    ⟨.fan w ⟨k + 1, h⟩, ⟨0, by simp [circuitIsThree]⟩⟩
  else circuitWireSlot TC
    ((trimSlotUses TC w)[(trimSlotUses TC w).length - 1]'(by
      have := trimSlotUses_pos TC w; omega))

def circuitOppGateSlot {n₀ : ℕ} (TC : TrimCircuit n₀) (i : Fin TC.numGates) (s : Fin 2) :
    Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1) :=
  let p : Fin TC.numGates × Fin 2 := (i, s)
  let w := trimSlotWire TC p.1 p.2
  let idx := listIdx (trimSlotUses TC w) p ((mem_trimSlotUses TC w p).mpr rfl)
  if hlt : idx.val < (trimSlotUses TC w).length - 1 then
    ⟨.fan w ⟨idx.val, hlt⟩, ⟨1, by simp [circuitIsThree]⟩⟩
  else if h1 : (trimSlotUses TC w).length = 1 then circuitWireStart TC w
  else ⟨.fan w ⟨(trimSlotUses TC w).length - 2, by omega⟩, ⟨2, by simp [circuitIsThree]⟩⟩

def circuitOpp {n₀ : ℕ} (TC : TrimCircuit n₀) :
    (Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1)) →
      Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1)
  | ⟨.inLeaf i, _⟩ => circuitWireFirst TC ⟨i.val, by have := TC.hg; omega⟩
  | ⟨.outLeaf, _⟩ =>
    ⟨.gate ⟨TC.numGates - 1, by have := TC.hg; omega⟩, ⟨2, by simp [circuitIsThree]⟩⟩
  | ⟨.gate i, ⟨0, _⟩⟩ => circuitOppGateSlot TC i ⟨0, by decide⟩
  | ⟨.gate i, ⟨1, _⟩⟩ => circuitOppGateSlot TC i ⟨1, by decide⟩
  | ⟨.gate i, ⟨2, _⟩⟩ =>
    if h : i.val = TC.numGates - 1 then ⟨.outLeaf, 0⟩
    else circuitWireFirst TC ⟨n₀ + i.val, by omega⟩
  | ⟨.gate _, ⟨k + 3, hk⟩⟩ => False.elim (by simp [circuitIsThree] at hk)
  | ⟨.fan w k, ⟨0, _⟩⟩ =>
    if hk0 : k.val = 0 then circuitWireStart TC w
    else ⟨.fan w ⟨k.val - 1, by omega⟩, ⟨2, by simp [circuitIsThree]⟩⟩
  | ⟨.fan w k, ⟨1, _⟩⟩ =>
    circuitWireSlot TC ((trimSlotUses TC w)[k.val]'(by omega))
  | ⟨.fan w k, ⟨2, _⟩⟩ => circuitWireNext TC w k.val k.isLt
  | ⟨.fan _ _, ⟨k + 3, hk⟩⟩ => False.elim (by simp [circuitIsThree] at hk)

private lemma circuitOpp_wireStart_wireFirst {n₀ : ℕ} (TC : TrimCircuit n₀)
    (w : Fin (n₀ + TC.numGates - 1)) :
    circuitOpp TC (circuitWireStart TC w) = circuitWireFirst TC w := by
  unfold circuitWireStart
  by_cases hw : w.val < n₀
  · rw [dif_pos hw]
    rfl
  · rw [dif_neg hw]
    dsimp only [circuitOpp]
    have hlt := w.isLt
    rw [dif_neg (by omega)]
    congr 1
    exact Fin.ext (by change n₀ + (w.val - n₀) = w.val; omega)

private lemma circuitOpp_wireSlot_idx {n₀ : ℕ} (TC : TrimCircuit n₀)
    (w : Fin (n₀ + TC.numGates - 1)) (idx : Fin (trimSlotUses TC w).length) :
    let p := (trimSlotUses TC w)[idx.val]'idx.isLt
    circuitOpp TC (circuitWireSlot TC p) =
      if hlt : idx.val < (trimSlotUses TC w).length - 1 then
        ⟨.fan w ⟨idx.val, hlt⟩, ⟨1, by simp [circuitIsThree]⟩⟩
      else if h1 : (trimSlotUses TC w).length = 1 then circuitWireStart TC w
      else ⟨.fan w ⟨(trimSlotUses TC w).length - 2, by omega⟩, ⟨2, by simp [circuitIsThree]⟩⟩ := by
  intro p
  have hp_mem : p ∈ trimSlotUses TC w := List.getElem_mem idx.isLt
  have hpw : trimSlotWire TC p.1 p.2 = w := (mem_trimSlotUses TC w p).mp hp_mem
  have hidx : listIdx (trimSlotUses TC w) p hp_mem = idx :=
    getElem_listIdx (trimSlotUses TC w) (trimSlotUses_nodup TC w) idx hp_mem
  have hs : p.2.val = 0 ∨ p.2.val = 1 := by have := p.2.isLt; omega
  have hcongr_p : ∀ {p' : Fin TC.numGates × Fin 2}, p' = p →
      circuitOppGateSlot TC p'.1 p'.2 =
      (if hlt : idx.val < (trimSlotUses TC w).length - 1 then
        ⟨.fan w ⟨idx.val, hlt⟩, ⟨1, by simp [circuitIsThree]⟩⟩
      else if h1 : (trimSlotUses TC w).length = 1 then circuitWireStart TC w
      else ⟨.fan w ⟨(trimSlotUses TC w).length - 2, by omega⟩,
        ⟨2, by simp [circuitIsThree]⟩⟩) := by
    intro p' hp'
    subst hp'
    unfold circuitOppGateSlot
    dsimp only
    have hw_congr : ∀ {w₁ w₂ : Fin (n₀ + TC.numGates - 1)} (hw : w₁ = w₂)
        (hp₁ : p ∈ trimSlotUses TC w₁) (idx₂ : Fin (trimSlotUses TC w₂).length)
        (hii : (listIdx (trimSlotUses TC w₁) p hp₁).val = idx₂.val),
        (if hlt : (listIdx (trimSlotUses TC w₁) p hp₁).val < (trimSlotUses TC w₁).length - 1 then
          (⟨.fan w₁ ⟨(listIdx (trimSlotUses TC w₁) p hp₁).val, hlt⟩,
              ⟨1, by simp [circuitIsThree]⟩⟩ :
            Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1))
        else if h1 : (trimSlotUses TC w₁).length = 1 then circuitWireStart TC w₁
        else ⟨.fan w₁ ⟨(trimSlotUses TC w₁).length - 2, by omega⟩,
          ⟨2, by simp [circuitIsThree]⟩⟩) =
        (if hlt : idx₂.val < (trimSlotUses TC w₂).length - 1 then
          ⟨.fan w₂ ⟨idx₂.val, hlt⟩, ⟨1, by simp [circuitIsThree]⟩⟩
        else if h1 : (trimSlotUses TC w₂).length = 1 then circuitWireStart TC w₂
        else ⟨.fan w₂ ⟨(trimSlotUses TC w₂).length - 2, by omega⟩,
          ⟨2, by simp [circuitIsThree]⟩⟩) := by
      intro w₁ w₂ hw hp₁ idx₂ hii
      subst hw
      have hi : listIdx (trimSlotUses TC w₁) p hp₁ = idx₂ := Fin.ext hii
      rw [hi]
    have hl : ∀ {w₁ w₂ : Fin (n₀ + TC.numGates - 1)} (hw : w₁ = w₂)
        (hp₁ : p ∈ trimSlotUses TC w₁) (hp₂ : p ∈ trimSlotUses TC w₂),
        (listIdx (trimSlotUses TC w₁) p hp₁).val = (listIdx (trimSlotUses TC w₂) p hp₂).val := by
      intro w₁ w₂ hw _ _; subst hw; rfl
    exact hw_congr hpw ((mem_trimSlotUses TC (trimSlotWire TC p.1 p.2) p).mpr rfl) idx
      ((hl hpw ((mem_trimSlotUses TC (trimSlotWire TC p.1 p.2) p).mpr rfl) hp_mem).trans
        (congrArg Fin.val hidx))
  unfold circuitWireSlot
  rcases hs with hs0 | hs1
  · have hp_eq : (p.1, (⟨0, by decide⟩ : Fin 2)) = p := Prod.ext rfl (Fin.ext hs0.symm)
    have hslot_eq : (⟨.gate p.1, ⟨p.2.val, by have := p.2.isLt; simp [circuitIsThree]; omega⟩⟩ :
        Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1)) =
        ⟨.gate p.1, ⟨0, by simp [circuitIsThree]⟩⟩ :=
      circuitHalf_ext rfl hs0
    rw [hslot_eq]
    dsimp only [circuitOpp]
    exact hcongr_p hp_eq
  · have hp_eq : (p.1, (⟨1, by decide⟩ : Fin 2)) = p := Prod.ext rfl (Fin.ext hs1.symm)
    have hslot_eq : (⟨.gate p.1, ⟨p.2.val, by have := p.2.isLt; simp [circuitIsThree]; omega⟩⟩ :
        Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1)) =
        ⟨.gate p.1, ⟨1, by simp [circuitIsThree]⟩⟩ :=
      circuitHalf_ext rfl hs1
    rw [hslot_eq]
    dsimp only [circuitOpp]
    exact hcongr_p hp_eq

private lemma circuitOpp_wireFirst {n₀ : ℕ} (TC : TrimCircuit n₀)
    (w : Fin (n₀ + TC.numGates - 1)) :
    circuitOpp TC (circuitWireFirst TC w) = circuitWireStart TC w := by
  have hpos := trimSlotUses_pos TC w
  rcases (by omega : 1 < (trimSlotUses TC w).length ∨ (trimSlotUses TC w).length = 1) with
    h1 | h1
  · unfold circuitWireFirst
    rw [dif_pos h1]
    dsimp only [circuitOpp]
    rw [dif_pos rfl]
  · unfold circuitWireFirst
    rw [dif_neg (by omega)]
    rw [circuitOpp_wireSlot_idx TC w ⟨0, hpos⟩]
    simp [h1]

lemma circuitOpp_invol {n₀ : ℕ} (TC : TrimCircuit n₀) :
    Function.Involutive (circuitOpp TC) := by
  intro h
  rcases h with ⟨v, k⟩
  cases v with
  | inLeaf i =>
    have hk0 : k.val = 0 := by have := k.isLt; simp [circuitIsThree] at this; omega
    have hkeq : (⟨.inLeaf i, k⟩ :
        Σ u : CircuitVert TC, Fin (if circuitIsThree u then 3 else 1)) = ⟨.inLeaf i, 0⟩ :=
      circuitHalf_ext rfl hk0
    rw [hkeq]
    change circuitOpp TC (circuitWireFirst TC ⟨i.val, by have := TC.hg; omega⟩) = _
    rw [circuitOpp_wireFirst]
    simp [circuitWireStart]
  | outLeaf =>
    have hk0 : k.val = 0 := by have := k.isLt; simp [circuitIsThree] at this; omega
    have hkeq : (⟨.outLeaf, k⟩ :
        Σ u : CircuitVert TC, Fin (if circuitIsThree u then 3 else 1)) = ⟨.outLeaf, 0⟩ :=
      circuitHalf_ext rfl hk0
    rw [hkeq]
    simp [circuitOpp]
  | gate i =>
    have hk3 : k.val < 3 := by have := k.isLt; simp [circuitIsThree] at this; omega
    rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2) with hk0 | hk1 | hk2
    · have hp_mem : (i, (0 : Fin 2)) ∈
          trimSlotUses TC (trimSlotWire TC i 0) :=
        (mem_trimSlotUses TC _ _).mpr rfl
      let w := trimSlotWire TC i 0
      let idx := listIdx (trimSlotUses TC w) (i, 0) hp_mem
      have hslot : circuitWireSlot TC ((trimSlotUses TC w)[idx.val]'idx.isLt) =
          ⟨.gate i, k⟩ := by
        rw [listIdx_getElem]
        unfold circuitWireSlot
        exact circuitHalf_ext rfl (by simp [hk0])
      have heq_opp : circuitOpp TC ⟨.gate i, k⟩ =
          if hlt : idx.val < (trimSlotUses TC w).length - 1 then
            ⟨.fan w ⟨idx.val, hlt⟩, ⟨1, by simp [circuitIsThree]⟩⟩
          else if h1 : (trimSlotUses TC w).length = 1 then circuitWireStart TC w
          else ⟨.fan w ⟨(trimSlotUses TC w).length - 2, by omega⟩,
            ⟨2, by simp [circuitIsThree]⟩⟩ := by
        rw [← hslot]
        exact circuitOpp_wireSlot_idx TC w idx
      rw [heq_opp]
      by_cases hlt : idx.val < (trimSlotUses TC w).length - 1
      · rw [dif_pos hlt]
        dsimp only [circuitOpp]
        exact hslot
      · rw [dif_neg hlt]
        by_cases h1 : (trimSlotUses TC w).length = 1
        · rw [dif_pos h1, circuitOpp_wireStart_wireFirst]
          unfold circuitWireFirst
          rw [dif_neg (by omega)]
          have hidx0 : idx = ⟨0, by omega⟩ := Fin.ext (by omega)
          simpa [hidx0] using hslot
        · rw [dif_neg h1]
          dsimp only [circuitOpp, circuitWireNext]
          have hnot : ¬ ((trimSlotUses TC w).length - 2 + 1 < (trimSlotUses TC w).length - 1) := by
            omega
          rw [dif_neg hnot]
          have hid_last : idx.val = (trimSlotUses TC w).length - 1 := by omega
          have hget : (trimSlotUses TC w)[(trimSlotUses TC w).length - 1]'(by omega) =
              (trimSlotUses TC w)[idx.val]'idx.isLt := by
            congr 1
            exact hid_last.symm
          rw [hget]
          exact hslot
    · have hp_mem : (i, (1 : Fin 2)) ∈
          trimSlotUses TC (trimSlotWire TC i 1) :=
        (mem_trimSlotUses TC _ _).mpr rfl
      let w := trimSlotWire TC i 1
      let idx := listIdx (trimSlotUses TC w) (i, 1) hp_mem
      have hslot : circuitWireSlot TC ((trimSlotUses TC w)[idx.val]'idx.isLt) =
          ⟨.gate i, k⟩ := by
        rw [listIdx_getElem]
        unfold circuitWireSlot
        exact circuitHalf_ext rfl (by simp [hk1])
      have heq_opp : circuitOpp TC ⟨.gate i, k⟩ =
          if hlt : idx.val < (trimSlotUses TC w).length - 1 then
            ⟨.fan w ⟨idx.val, hlt⟩, ⟨1, by simp [circuitIsThree]⟩⟩
          else if h1 : (trimSlotUses TC w).length = 1 then circuitWireStart TC w
          else ⟨.fan w ⟨(trimSlotUses TC w).length - 2, by omega⟩,
            ⟨2, by simp [circuitIsThree]⟩⟩ := by
        rw [← hslot]
        exact circuitOpp_wireSlot_idx TC w idx
      rw [heq_opp]
      by_cases hlt : idx.val < (trimSlotUses TC w).length - 1
      · rw [dif_pos hlt]
        dsimp only [circuitOpp]
        exact hslot
      · rw [dif_neg hlt]
        by_cases h1 : (trimSlotUses TC w).length = 1
        · rw [dif_pos h1, circuitOpp_wireStart_wireFirst]
          unfold circuitWireFirst
          rw [dif_neg (by omega)]
          have hidx0 : idx = ⟨0, by omega⟩ := Fin.ext (by omega)
          simpa [hidx0] using hslot
        · rw [dif_neg h1]
          dsimp only [circuitOpp, circuitWireNext]
          have hnot : ¬ ((trimSlotUses TC w).length - 2 + 1 < (trimSlotUses TC w).length - 1) := by
            omega
          rw [dif_neg hnot]
          have hid_last : idx.val = (trimSlotUses TC w).length - 1 := by omega
          have hget : (trimSlotUses TC w)[(trimSlotUses TC w).length - 1]'(by omega) =
              (trimSlotUses TC w)[idx.val]'idx.isLt := by
            congr 1
            exact hid_last.symm
          rw [hget]
          exact hslot
    · have hkeq : (⟨.gate i, k⟩ :
          Σ u : CircuitVert TC, Fin (if circuitIsThree u then 3 else 1)) =
          ⟨.gate i, ⟨2, by simp [circuitIsThree]⟩⟩ := circuitHalf_ext rfl hk2
      rw [hkeq]
      conv_lhs => arg 2; dsimp only [circuitOpp]
      by_cases htop : i.val = TC.numGates - 1
      · rw [dif_pos htop]
        dsimp only [circuitOpp]
        exact circuitHalf_ext (congrArg CircuitVert.gate (Fin.ext htop.symm)) rfl
      · rw [dif_neg htop, circuitOpp_wireFirst]
        unfold circuitWireStart
        rw [dif_neg (by change ¬ (n₀ + i.val < n₀); omega)]
        exact circuitHalf_ext
          (congrArg CircuitVert.gate (Fin.ext (by change n₀ + i.val - n₀ = i.val; omega))) rfl
  | fan w j =>
    have hk3 : k.val < 3 := by have := k.isLt; simp [circuitIsThree] at this; omega
    rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2) with hk0 | hk1 | hk2
    · have hkeq : (⟨.fan w j, k⟩ :
          Σ u : CircuitVert TC, Fin (if circuitIsThree u then 3 else 1)) =
          ⟨.fan w j, ⟨0, by simp [circuitIsThree]⟩⟩ := circuitHalf_ext rfl hk0
      rw [hkeq]
      conv_lhs => arg 2; dsimp only [circuitOpp]
      by_cases hj0 : j.val = 0
      · rw [dif_pos hj0, circuitOpp_wireStart_wireFirst]
        unfold circuitWireFirst
        rw [dif_pos (by have := j.isLt; omega)]
        exact circuitHalf_ext (congrArg (CircuitVert.fan w) (Fin.ext hj0.symm)) rfl
      · rw [dif_neg hj0]
        dsimp only [circuitOpp, circuitWireNext]
        rw [dif_pos (by omega)]
        exact circuitHalf_ext
          (congrArg (CircuitVert.fan w) (Fin.ext (by change j.val - 1 + 1 = j.val; omega))) rfl
    · have hkeq : (⟨.fan w j, k⟩ :
          Σ u : CircuitVert TC, Fin (if circuitIsThree u then 3 else 1)) =
          ⟨.fan w j, ⟨1, by simp [circuitIsThree]⟩⟩ := circuitHalf_ext rfl hk1
      rw [hkeq]
      conv_lhs => arg 2; dsimp only [circuitOpp]
      rw [circuitOpp_wireSlot_idx TC w ⟨j.val, by omega⟩, dif_pos j.isLt]
    · have hkeq : (⟨.fan w j, k⟩ :
          Σ u : CircuitVert TC, Fin (if circuitIsThree u then 3 else 1)) =
          ⟨.fan w j, ⟨2, by simp [circuitIsThree]⟩⟩ := circuitHalf_ext rfl hk2
      rw [hkeq]
      conv_lhs => arg 2; dsimp only [circuitOpp, circuitWireNext]
      by_cases hnext : j.val + 1 < (trimSlotUses TC w).length - 1
      · rw [dif_pos hnext]
        dsimp only [circuitOpp]
        rw [dif_neg (by omega)]
        exact circuitHalf_ext
          (congrArg (CircuitVert.fan w) (Fin.ext (by change j.val + 1 - 1 = j.val; omega))) rfl
      · rw [dif_neg hnext]
        have hpos := trimSlotUses_pos TC w
        rw [circuitOpp_wireSlot_idx TC w ⟨(trimSlotUses TC w).length - 1, by omega⟩]
        have hnot1 : ¬ (trimSlotUses TC w).length - 1 < (trimSlotUses TC w).length - 1 := by omega
        have hne1 : (trimSlotUses TC w).length ≠ 1 := by have := j.isLt; omega
        rw [dif_neg hnot1, dif_neg hne1]
        exact circuitHalf_ext
          (congrArg (CircuitVert.fan w)
            (Fin.ext (by change (trimSlotUses TC w).length - 2 = j.val; omega))) rfl

lemma circuitOpp_ne {n₀ : ℕ} (TC : TrimCircuit n₀)
    (h : Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1)) :
    circuitOpp TC h ≠ h := by
  intro heq
  rcases h with ⟨v, k⟩
  cases v with
  | inLeaf i =>
    have hk0 : k.val = 0 := by have := k.isLt; simp [circuitIsThree] at this; omega
    have hkeq : (⟨.inLeaf i, k⟩ :
        Σ u : CircuitVert TC, Fin (if circuitIsThree u then 3 else 1)) = ⟨.inLeaf i, 0⟩ :=
      circuitHalf_ext rfl hk0
    rw [hkeq] at heq
    dsimp only [circuitOpp, circuitWireFirst] at heq
    by_cases h1 : 1 < (trimSlotUses TC ⟨i.val, by have := TC.hg; omega⟩).length
    · rw [dif_pos h1] at heq; cases congrArg Sigma.fst heq
    · rw [dif_neg h1] at heq; cases congrArg Sigma.fst heq
  | outLeaf =>
    have hk0 : k.val = 0 := by have := k.isLt; simp [circuitIsThree] at this; omega
    have hkeq : (⟨.outLeaf, k⟩ :
        Σ u : CircuitVert TC, Fin (if circuitIsThree u then 3 else 1)) = ⟨.outLeaf, 0⟩ :=
      circuitHalf_ext rfl hk0
    rw [hkeq] at heq
    dsimp only [circuitOpp] at heq
    cases congrArg Sigma.fst heq
  | gate i =>
    have hk3 : k.val < 3 := by have := k.isLt; simp [circuitIsThree] at this; omega
    rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2) with hk0 | hk1 | hk2
    · have hp_mem : (i, (0 : Fin 2)) ∈ trimSlotUses TC (trimSlotWire TC i 0) :=
        (mem_trimSlotUses TC _ _).mpr rfl
      let w := trimSlotWire TC i 0
      let idx := listIdx (trimSlotUses TC w) (i, 0) hp_mem
      have hslot : circuitWireSlot TC ((trimSlotUses TC w)[idx.val]'idx.isLt) = ⟨.gate i, k⟩ := by
        rw [listIdx_getElem]; unfold circuitWireSlot; exact circuitHalf_ext rfl (by simp [hk0])
      rw [← hslot, circuitOpp_wireSlot_idx TC w idx] at heq
      by_cases hlt : idx.val < (trimSlotUses TC w).length - 1
      · rw [dif_pos hlt] at heq; cases congrArg Sigma.fst heq
      · rw [dif_neg hlt] at heq
        by_cases h1 : (trimSlotUses TC w).length = 1
        · rw [dif_pos h1] at heq
          unfold circuitWireStart at heq
          by_cases hw0 : w.val < n₀
          · rw [dif_pos hw0] at heq; cases congrArg Sigma.fst heq
          · rw [dif_neg hw0, hslot] at heq
            have hv := congrArg Sigma.fst heq
            have hiv : w.val - n₀ = i.val := by
              injection hv with hfin
              exact congrArg Fin.val hfin
            have hw_lt : w.val < n₀ + i.val := by
              dsimp [w, trimSlotWire]; exact (TC.gates i).in1.isLt
            omega
        · rw [dif_neg h1] at heq; cases congrArg Sigma.fst heq
    · have hp_mem : (i, (1 : Fin 2)) ∈ trimSlotUses TC (trimSlotWire TC i 1) :=
        (mem_trimSlotUses TC _ _).mpr rfl
      let w := trimSlotWire TC i 1
      let idx := listIdx (trimSlotUses TC w) (i, 1) hp_mem
      have hslot : circuitWireSlot TC ((trimSlotUses TC w)[idx.val]'idx.isLt) = ⟨.gate i, k⟩ := by
        rw [listIdx_getElem]; unfold circuitWireSlot; exact circuitHalf_ext rfl (by simp [hk1])
      rw [← hslot, circuitOpp_wireSlot_idx TC w idx] at heq
      by_cases hlt : idx.val < (trimSlotUses TC w).length - 1
      · rw [dif_pos hlt] at heq; cases congrArg Sigma.fst heq
      · rw [dif_neg hlt] at heq
        by_cases h1 : (trimSlotUses TC w).length = 1
        · rw [dif_pos h1] at heq
          unfold circuitWireStart at heq
          by_cases hw0 : w.val < n₀
          · rw [dif_pos hw0] at heq; cases congrArg Sigma.fst heq
          · rw [dif_neg hw0, hslot] at heq
            have hv := congrArg Sigma.fst heq
            have hiv : w.val - n₀ = i.val := by
              injection hv with hfin
              exact congrArg Fin.val hfin
            have hw_lt : w.val < n₀ + i.val := by
              dsimp [w, trimSlotWire]; exact (TC.gates i).in2.isLt
            omega
        · rw [dif_neg h1] at heq; cases congrArg Sigma.fst heq
    · have hkeq : (⟨.gate i, k⟩ :
          Σ u : CircuitVert TC, Fin (if circuitIsThree u then 3 else 1)) =
          ⟨.gate i, ⟨2, by simp [circuitIsThree]⟩⟩ := circuitHalf_ext rfl hk2
      rw [hkeq] at heq
      dsimp only [circuitOpp] at heq
      by_cases htop : i.val = TC.numGates - 1
      · rw [dif_pos htop] at heq
        cases congrArg Sigma.fst heq
      · rw [dif_neg htop] at heq
        unfold circuitWireFirst at heq
        by_cases h1 : 1 < (trimSlotUses TC ⟨n₀ + i.val, by omega⟩).length
        · rw [dif_pos h1] at heq
          cases congrArg Sigma.fst heq
        · rw [dif_neg h1] at heq
          unfold circuitWireSlot at heq
          have hk_eq := congrArg (fun x => (x.2 : Fin _).val) heq
          dsimp only at hk_eq
          have hp2 := ((trimSlotUses TC ⟨n₀ + i.val, by omega⟩)[0]'
            (trimSlotUses_pos TC _)).2.isLt
          omega
  | fan w j =>
    have hk3 : k.val < 3 := by have := k.isLt; simp [circuitIsThree] at this; omega
    rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2) with hk0 | hk1 | hk2
    · have hkeq : (⟨.fan w j, k⟩ :
          Σ u : CircuitVert TC, Fin (if circuitIsThree u then 3 else 1)) =
          ⟨.fan w j, ⟨0, by simp [circuitIsThree]⟩⟩ := circuitHalf_ext rfl hk0
      rw [hkeq] at heq
      dsimp only [circuitOpp] at heq
      by_cases hj0 : j.val = 0
      · rw [dif_pos hj0] at heq
        unfold circuitWireStart at heq
        by_cases hw0 : w.val < n₀
        · rw [dif_pos hw0] at heq; cases congrArg Sigma.fst heq
        · rw [dif_neg hw0] at heq; cases congrArg Sigma.fst heq
      · rw [dif_neg hj0] at heq
        have hk_eq := congrArg (fun x => (x.2 : Fin _).val) heq
        dsimp only at hk_eq
        omega
    · have hkeq : (⟨.fan w j, k⟩ :
          Σ u : CircuitVert TC, Fin (if circuitIsThree u then 3 else 1)) =
          ⟨.fan w j, ⟨1, by simp [circuitIsThree]⟩⟩ := circuitHalf_ext rfl hk1
      rw [hkeq] at heq
      dsimp only [circuitOpp, circuitWireSlot] at heq
      cases congrArg Sigma.fst heq
    · have hkeq : (⟨.fan w j, k⟩ :
          Σ u : CircuitVert TC, Fin (if circuitIsThree u then 3 else 1)) =
          ⟨.fan w j, ⟨2, by simp [circuitIsThree]⟩⟩ := circuitHalf_ext rfl hk2
      rw [hkeq] at heq
      dsimp only [circuitOpp, circuitWireNext] at heq
      by_cases hnext : j.val + 1 < (trimSlotUses TC w).length - 1
      · rw [dif_pos hnext] at heq
        have hk_eq := congrArg (fun x => (x.2 : Fin _).val) heq
        dsimp only at hk_eq
        omega
      · rw [dif_neg hnext] at heq
        unfold circuitWireSlot at heq
        cases congrArg Sigma.fst heq

private lemma circuitOpp_all_of_outLeaf {n₀ : ℕ} (TC : TrimCircuit n₀)
    (S : Finset (CircuitVert TC)) (hout : CircuitVert.outLeaf ∈ S)
    (hclosed : ∀ h : Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1),
      h.1 ∈ S → (circuitOpp TC h).1 ∈ S) :
    S = Finset.univ := by
  have hgate : ∀ d (hd : d < TC.numGates),
      CircuitVert.gate ⟨TC.numGates - 1 - d, by omega⟩ ∈ S := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd
      rcases (by omega : d = 0 ∨ 0 < d) with rfl | hd_pos
      · have hopp := hclosed ⟨.outLeaf, 0⟩ hout
        have htop_eq : (circuitOpp TC ⟨.outLeaf, 0⟩).1 =
            CircuitVert.gate ⟨TC.numGates - 1 - 0, by have := TC.hg; omega⟩ := by
          simp [circuitOpp]
        rwa [htop_eq] at hopp
      · let i : Fin TC.numGates := ⟨TC.numGates - 1 - d, by omega⟩
        have hnot_top : i.val ≠ TC.numGates - 1 := by dsimp [i]; omega
        let w : Fin (n₀ + TC.numGates - 1) := ⟨n₀ + i.val, by omega⟩
        have hchain : (circuitWireFirst TC w).1 ∈ S → CircuitVert.gate i ∈ S := by
          intro hf
          have hopp := hclosed (circuitWireFirst TC w) hf
          rw [circuitOpp_wireFirst] at hopp
          unfold circuitWireStart at hopp
          rw [dif_neg (by dsimp [w]; omega)] at hopp
          have hgeq : (⟨w.val - n₀, by omega⟩ : Fin TC.numGates) = i :=
            Fin.ext (by dsimp [w]; omega)
          simpa [hgeq] using hopp
        apply hchain
        let m := (trimSlotUses TC w).length
        have hm_pos : 1 ≤ m := trimSlotUses_pos TC w
        let p_last := (trimSlotUses TC w)[m - 1]'(by omega)
        have hp_mem : p_last ∈ trimSlotUses TC w := List.getElem_mem (by omega)
        have hpw : trimSlotWire TC p_last.1 p_last.2 = w := (mem_trimSlotUses TC w p_last).mp hp_mem
        have hi_lt_p : i.val < p_last.1.val := by
          have hs := p_last.2.isLt
          rcases (by omega : p_last.2.val = 0 ∨ p_last.2.val = 1) with hs0 | hs1
          · have hweq : (TC.gates p_last.1).in1.val = n₀ + i.val := by
              have := congrArg Fin.val hpw
              simpa [trimSlotWire, hs0, w] using this
            have hlt1 := (TC.gates p_last.1).in1.isLt
            omega
          · have hweq : (TC.gates p_last.1).in2.val = n₀ + i.val := by
              have := congrArg Fin.val hpw
              simpa [trimSlotWire, hs1, w] using this
            have hlt2 := (TC.gates p_last.1).in2.isLt
            omega
        have hp_inS : CircuitVert.gate p_last.1 ∈ S := by
          let d' := TC.numGates - 1 - p_last.1.val
          have hd' : d' < d := by dsimp [i, d'] at *; omega
          have ihp := ih d' hd' (by omega)
          have hpeq : (⟨TC.numGates - 1 - d', by omega⟩ : Fin TC.numGates) = p_last.1 :=
            Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt p_last.1.isLt))
          simpa [hpeq] using ihp
        rcases (by omega : m = 1 ∨ 1 < m) with hm1 | hm_gt
        · unfold circuitWireFirst
          rw [dif_neg (by dsimp [m] at hm1; omega)]
          have hp0 : (trimSlotUses TC w)[0]'(trimSlotUses_pos TC w) = p_last := by
            simp only [p_last]; congr 1; omega
          rw [hp0]
          exact hp_inS
        · have hfan_back : ∀ r, r < m - 1 →
              CircuitVert.fan w ⟨m - 2 - r, by omega⟩ ∈ S := by
            intro r
            induction r with
            | zero =>
              intro hr
              have hstep : (circuitOpp TC (circuitWireSlot TC p_last)).1 ∈ S :=
                hclosed (circuitWireSlot TC p_last) hp_inS
              rw [circuitOpp_wireSlot_idx TC w ⟨m - 1, by omega⟩] at hstep
              have hnlt : ¬ (m - 1 < (trimSlotUses TC w).length - 1) := by dsimp [m]; omega
              have hn1 : (trimSlotUses TC w).length ≠ 1 := by dsimp [m] at hm_gt; omega
              rw [dif_neg hnlt, dif_neg hn1] at hstep
              simpa using hstep
            | succ r ihr =>
              intro hr
              let k : ℕ := m - 2 - (r + 1)
              have hk : k < m - 1 := by omega
              have hk1 : k + 1 = m - 2 - r := by omega
              have hnext : (circuitWireNext TC w k hk).1 ∈ S := by
                unfold circuitWireNext
                rw [dif_pos (by dsimp [m] at *; omega)]
                have heq_f : (⟨k + 1, by dsimp [m] at *; omega⟩ : Fin (m - 1)) =
                    ⟨m - 2 - r, by omega⟩ := Fin.ext hk1
                simpa [heq_f] using ihr (by omega)
              have hopp := hclosed (circuitWireNext TC w k hk) hnext
              have hnext_opp : circuitOpp TC (circuitWireNext TC w k hk) =
                  ⟨.fan w ⟨k, hk⟩, ⟨2, by simp [circuitIsThree]⟩⟩ :=
                circuitOpp_invol TC ⟨.fan w ⟨k, hk⟩, ⟨2, by simp [circuitIsThree]⟩⟩
              rw [hnext_opp] at hopp
              exact hopp
          unfold circuitWireFirst
          rw [dif_pos (by dsimp [m] at *; omega)]
          have h0 := hfan_back (m - 2) (by omega)
          have hf0 : (⟨m - 2 - (m - 2), by omega⟩ : Fin (m - 1)) = ⟨0, by omega⟩ :=
            Fin.ext (Nat.sub_self (m - 2))
          simpa [hf0] using h0
  rw [Finset.eq_univ_iff_forall]
  intro v
  cases v with
  | gate i =>
    have hg := hgate (TC.numGates - 1 - i.val) (by have := TC.hg; omega)
    have heq : (⟨TC.numGates - 1 - (TC.numGates - 1 - i.val), by omega⟩ : Fin TC.numGates) = i :=
      Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt i.isLt))
    simpa [heq] using hg
  | fan w k =>
    let p := (trimSlotUses TC w)[k.val]'(by omega)
    have hpS : CircuitVert.gate p.1 ∈ S := by
      have hg := hgate (TC.numGates - 1 - p.1.val) (by have := TC.hg; omega)
      have heq : (⟨TC.numGates - 1 - (TC.numGates - 1 - p.1.val), by omega⟩ :
          Fin TC.numGates) = p.1 :=
        Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt p.1.isLt))
      simpa [heq] using hg
    have hopp := hclosed (circuitWireSlot TC p) hpS
    rw [circuitOpp_wireSlot_idx TC w ⟨k.val, by omega⟩, dif_pos k.isLt] at hopp
    exact hopp
  | inLeaf i =>
    let w : Fin (n₀ + TC.numGates - 1) := ⟨i.val, by have := TC.hg; omega⟩
    have hpos := trimSlotUses_pos TC w
    have hfS : (circuitWireFirst TC w).1 ∈ S := by
      rcases (by omega : 1 < (trimSlotUses TC w).length ∨ (trimSlotUses TC w).length = 1) with
        h1 | h1
      · unfold circuitWireFirst
        rw [dif_pos h1]
        let p := (trimSlotUses TC w)[0]'hpos
        have hpS : CircuitVert.gate p.1 ∈ S := by
          have hg := hgate (TC.numGates - 1 - p.1.val) (by have := TC.hg; omega)
          have heq : (⟨TC.numGates - 1 - (TC.numGates - 1 - p.1.val), by omega⟩ :
              Fin TC.numGates) = p.1 :=
            Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt p.1.isLt))
          simpa [heq] using hg
        have hopp := hclosed (circuitWireSlot TC p) hpS
        have h0 : 0 < (trimSlotUses TC w).length - 1 := by omega
        rw [circuitOpp_wireSlot_idx TC w ⟨0, hpos⟩, dif_pos h0] at hopp
        exact hopp
      · unfold circuitWireFirst
        rw [dif_neg (by omega)]
        let p := (trimSlotUses TC w)[0]'hpos
        have hg := hgate (TC.numGates - 1 - p.1.val) (by have := TC.hg; omega)
        have heq : (⟨TC.numGates - 1 - (TC.numGates - 1 - p.1.val), by omega⟩ :
            Fin TC.numGates) = p.1 :=
          Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt p.1.isLt))
        have hg' : CircuitVert.gate p.1 ∈ S := by rw [← heq]; exact hg
        exact hg'
    have hopp := hclosed (circuitWireFirst TC w) hfS
    rw [circuitOpp_wireFirst] at hopp
    unfold circuitWireStart at hopp
    rw [dif_pos i.isLt] at hopp
    simpa using hopp
  | outLeaf => exact hout

lemma circuitOpp_conn {n₀ : ℕ} (TC : TrimCircuit n₀) (S : Finset (CircuitVert TC))
    (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ) :
    ∃ h : Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1),
      h.1 ∈ S ∧ (circuitOpp TC h).1 ∉ S := by
  by_contra hnone
  push Not at hnone
  rcases Classical.em (CircuitVert.outLeaf ∈ S) with hout | hout
  · exact hSuniv (circuitOpp_all_of_outLeaf TC S hout hnone)
  · have houtc : CircuitVert.outLeaf ∈ Sᶜ := Finset.mem_compl.mpr hout
    have hclosedc : ∀ h : Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1),
        h.1 ∈ Sᶜ → (circuitOpp TC h).1 ∈ Sᶜ := by
      intro h hmem
      refine Finset.mem_compl.mpr (fun hbad => ?_)
      have hback := hnone (circuitOpp TC h) hbad
      rw [circuitOpp_invol TC h] at hback
      exact (Finset.mem_compl.mp hmem) hback
    have hScuniv := circuitOpp_all_of_outLeaf TC Sᶜ houtc hclosedc
    rcases hSne with ⟨v, hv⟩
    have hvc : v ∈ Sᶜ := by rw [hScuniv]; exact Finset.mem_univ _
    exact (Finset.mem_compl.mp hvc) hv

/-- The 3-valent factor network `G₀` on `2g + 2` vertices for a trimmed circuit `TC`. -/
noncomputable def circuitFactorGraph {n₀ : ℕ} (TC : TrimCircuit n₀) : CubicLeafGraph :=
  CubicLeafGraph.ofInvolution (V := CircuitVert TC) circuitIsThree (circuitOpp TC)
    (circuitOpp_invol TC) (circuitOpp_ne TC) (circuitOpp_conn TC)
    ⟨.gate ⟨0, TC.hg⟩, rfl⟩

lemma circuitFactorGraph_numVerts {n₀ : ℕ} (TC : TrimCircuit n₀) :
    (circuitFactorGraph TC).numVerts = 2 * TC.numGates + 2 :=
  card_circuitVert TC

lemma circuitFactorGraph_numEdges {n₀ : ℕ} (TC : TrimCircuit n₀) :
    (circuitFactorGraph TC).numEdges = 3 * TC.numGates - n₀ + 2 := by
  let G := circuitFactorGraph TC
  have hbij : Fintype.card (Fin G.numEdges × Bool) =
      Fintype.card (Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1)) :=
    Fintype.card_of_bijective G.ep_bij
  have h1 : Fintype.card (Fin G.numEdges × Bool) = 2 * G.numEdges := by
    simp [Nat.mul_comm]
  let eV := Fintype.equivFin (CircuitVert TC)
  have h2 : Fintype.card (Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1)) =
      ∑ v : CircuitVert TC, (if circuitIsThree v then 3 else 1) := by
    rw [Fintype.card_sigma]
    have hcard : ∀ v : Fin G.numVerts,
        Fintype.card (Fin (if G.isThree v then 3 else 1)) = if G.isThree v then 3 else 1 := by
      intro v; simp
    simp_rw [hcard]
    change (∑ v : Fin (Fintype.card (CircuitVert TC)),
        if circuitIsThree (eV.symm v) then 3 else 1) =
      ∑ v : CircuitVert TC, (if circuitIsThree v then 3 else 1)
    exact Fintype.sum_equiv eV.symm _ _ (fun _ => rfl)
  let eSplit := circuitVertEquiv TC
  let S : ℕ := ∑ w : Fin (n₀ + TC.numGates - 1), ((trimSlotUses TC w).length - 1)
  have h3 : (∑ v : CircuitVert TC, (if circuitIsThree v then 3 else 1)) =
      n₀ + 1 + 3 * TC.numGates + 3 * S := by
    rw [Fintype.sum_equiv eSplit (fun v => if circuitIsThree v then 3 else 1)
      (fun p => match p with
        | .inl _ => 3
        | .inr (.inl _) => 3
        | .inr (.inr (.inl _)) => 1
        | .inr (.inr (.inr _)) => 1)
      (fun v => by
        cases v <;> simp [eSplit, circuitVertEquiv, circuitIsThree])]
    simp only [Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_unique, smul_eq_mul, mul_one, Fintype.card_sigma]
    dsimp only [S]
    ring
  have hsum : S + (n₀ + TC.numGates - 1) = 2 * TC.numGates := by
    have hs1 : ∑ w : Fin (n₀ + TC.numGates - 1), (trimSlotUses TC w).length =
        S + (n₀ + TC.numGates - 1) := by
      have hpos : ∀ w : Fin (n₀ + TC.numGates - 1),
          (trimSlotUses TC w).length = ((trimSlotUses TC w).length - 1) + 1 :=
        fun w => by have := trimSlotUses_pos TC w; omega
      calc ∑ w : Fin (n₀ + TC.numGates - 1), (trimSlotUses TC w).length
          = ∑ w : Fin (n₀ + TC.numGates - 1), (((trimSlotUses TC w).length - 1) + 1) :=
            Finset.sum_congr rfl (fun w _ => hpos w)
        _ = S + (n₀ + TC.numGates - 1) := by
            rw [Finset.sum_add_distrib]
            simp [S]
    rw [← hs1]
    exact trimSlotUses_sum_length TC
  have hg := TC.hg
  have hn0 : n₀ ≤ TC.numGates + 1 := by omega
  have h4 : 2 * G.numEdges = 2 * (3 * TC.numGates - n₀ + 2) := by
    rw [← h1, hbij, h2, h3]
    omega
  exact Nat.mul_left_cancel (by decide : 0 < 2) h4

/-! ### Part 1B.2 Step C: Factor Contraction, Triangle Perimeter, and `Deg4Graph` Energy Bound -/

/-- Boolean truth value to `ZMod 2`. -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Truth-table coefficients `(a, b, c, d)` representing `tt : Bool → Bool → Bool` as
`Walks.boolGateVal a b c d`. -/
def ttCoeffs (tt : Bool → Bool → Bool) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
  let f00 := boolToZ2 (tt false false)
  let f10 := boolToZ2 (tt true false)
  let f01 := boolToZ2 (tt false true)
  let f11 := boolToZ2 (tt true true)
  (f00, f10 + f00, f01 + f00, f00 + f10 + f01 + f11)

lemma boolGateVal_ttCoeffs (tt : Bool → Bool → Bool) (x y : Bool) :
    let (a, b, c, d) := ttCoeffs tt
    Walks.boolGateVal a b c d (boolToZ2 x) (boolToZ2 y) = boolToZ2 (tt x y) := by
  have h2 : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> decide
  have bf : boolToZ2 false = 0 := rfl
  have bt : boolToZ2 true = 1 := rfl
  cases x <;> cases y <;> dsimp only [ttCoeffs, Walks.boolGateVal]
  · simp only [bf]; ring
  · simp only [bf, bt]
    calc _ = boolToZ2 (tt false false) + boolToZ2 (tt false false) +
          boolToZ2 (tt false true) := by ring
      _ = _ := by rw [h2, zero_add]
  · simp only [bf, bt]
    calc _ = boolToZ2 (tt false false) + boolToZ2 (tt false false) +
          boolToZ2 (tt true false) := by ring
      _ = _ := by rw [h2, zero_add]
  · simp only [bt]
    calc _ = (boolToZ2 (tt false false) + boolToZ2 (tt false false)) +
          (boolToZ2 (tt false false) + boolToZ2 (tt false false)) +
          (boolToZ2 (tt true false) + boolToZ2 (tt true false)) +
          (boolToZ2 (tt false true) + boolToZ2 (tt false true)) +
          boolToZ2 (tt true true) := by ring
      _ = _ := by simp only [h2, zero_add]

lemma zmod_fin2_eq_boolToZ2 (x : Fin 2) :
    ((x.val : ℕ) : ZMod 2) = boolToZ2 (decide (x.val = 1)) := by
  fin_cases x <;> rfl

/-- `Fin n`-indexed tensor product of `PlacedTensor Y` factors. -/
def finProdTensor {Y : Type*} : ∀ {n : ℕ}, (Fin n → PlacedTensor Y) → PlacedTensor Y
  | 0, _ => scalarOne Y
  | _ + 1, F => tensorProd (F 0) (finProdTensor (fun i => F i.succ))

lemma price_finProdTensor (T : TestSpace) :
    ∀ {n : ℕ} (F : Fin n → PlacedTensor T.Carrier),
      T.price (finProdTensor F) = ∑ i : Fin n, T.price (F i)
  | 0, F => by simp [finProdTensor, T.price_scalarOne]
  | n + 1, F => by
    dsimp only [finProdTensor]
    rw [T.price_tensorProd, price_finProdTensor T (fun i => F i.succ), Fin.sum_univ_succ]

/-- Leg equivalence between `finProdTensor F` and `Σ i : Fin n, Fin (F i).numLegs`. -/
def finProdTensorLegEquiv {Y : Type*} :
    ∀ {n : ℕ} (F : Fin n → PlacedTensor Y),
      Fin (finProdTensor F).numLegs ≃ Σ i : Fin n, Fin (F i).numLegs
  | 0, F =>
    { toFun := fun l => Fin.elim0 (l : Fin 0)
      invFun := fun p => Fin.elim0 p.1
      left_inv := fun l => Fin.elim0 (l : Fin 0)
      right_inv := fun p => Fin.elim0 p.1 }
  | n + 1, F =>
    let rest := finProdTensorLegEquiv (fun i => F i.succ)
    let fwd : Fin ((F 0).numLegs + (finProdTensor (fun i => F i.succ)).numLegs) →
        Σ j : Fin (n + 1), Fin (F j).numLegs :=
      Fin.addCases (motive := fun _ => Σ j : Fin (n + 1), Fin (F j).numLegs)
        (fun k => ⟨0, k⟩) (fun k => ⟨(rest k).1.succ, (rest k).2⟩)
    let bwd : (Σ j : Fin (n + 1), Fin (F j).numLegs) →
        Fin ((F 0).numLegs + (finProdTensor (fun i => F i.succ)).numLegs) := fun ⟨i, k⟩ =>
      Fin.cases (motive := fun j =>
          Fin (F j).numLegs →
            Fin ((F 0).numLegs + (finProdTensor (fun i => F i.succ)).numLegs))
        (fun k => Fin.castAdd _ k)
        (fun (i' : Fin n) k' => Fin.natAdd (F 0).numLegs (rest.symm ⟨i', k'⟩)) i k
    { toFun := fwd
      invFun := bwd
      left_inv := fun l => by
        refine Fin.addCases (fun k => ?_) (fun k => ?_) l
        · dsimp only [fwd, bwd]
          rw [Fin.addCases_left]
          rfl
        · dsimp only [fwd, bwd]
          rw [Fin.addCases_right]
          change Fin.natAdd (F 0).numLegs (rest.symm (rest k)) = Fin.natAdd (F 0).numLegs k
          rw [rest.symm_apply_apply]
      right_inv := fun ⟨i, k⟩ => by
        revert k
        refine Fin.cases (motive := fun j =>
            (k : Fin (F j).numLegs) → fwd (bwd ⟨j, k⟩) = ⟨j, k⟩)
          (fun k => by
            dsimp only [fwd, bwd]
            change Fin.addCases (motive := fun _ => Σ j : Fin (n + 1), Fin (F j).numLegs)
              (fun k => ⟨0, k⟩) (fun k => ⟨(rest k).1.succ, (rest k).2⟩)
              (Fin.castAdd _ k) = ⟨0, k⟩
            rw [Fin.addCases_left])
          (fun i' k => by
            dsimp only [fwd, bwd]
            change Fin.addCases (motive := fun _ => Σ j : Fin (n + 1), Fin (F j).numLegs)
              (fun k => ⟨0, k⟩) (fun k => ⟨(rest k).1.succ, (rest k).2⟩)
              (Fin.natAdd (F 0).numLegs (rest.symm ⟨i', k⟩)) = ⟨i'.succ, k⟩
            rw [Fin.addCases_right]
            exact congrArg
              (fun p : Σ j : Fin n, Fin (F j.succ).numLegs =>
                (⟨p.1.succ, p.2⟩ : Σ j : Fin (n + 1), Fin (F j).numLegs))
              (rest.apply_symm_apply ⟨i', k⟩))
          i }

lemma finProdTensorLegEquiv_loc {Y : Type*} :
    ∀ {n : ℕ} (F : Fin n → PlacedTensor Y) (l : Fin (finProdTensor F).numLegs),
      (finProdTensor F).loc l =
        (F (finProdTensorLegEquiv F l).1).loc (finProdTensorLegEquiv F l).2
  | 0, _, l => Fin.elim0 l
  | n + 1, F, l => by
    have hto : ∀ l' : Fin ((F 0).numLegs + (finProdTensor (fun i => F i.succ)).numLegs),
        finProdTensorLegEquiv F l' = Fin.addCases
          (fun k => (⟨0, k⟩ : Σ j : Fin (n + 1), Fin (F j).numLegs))
          (fun k => (⟨(finProdTensorLegEquiv (fun i => F i.succ) k).1.succ,
            (finProdTensorLegEquiv (fun i => F i.succ) k).2⟩ :
            Σ j : Fin (n + 1), Fin (F j).numLegs)) l' := fun _ => rfl
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · change Fin.append (F 0).loc (finProdTensor (fun i => F i.succ)).loc (Fin.castAdd _ k) =
        (F (finProdTensorLegEquiv F (Fin.castAdd _ k)).1).loc
          (finProdTensorLegEquiv F (Fin.castAdd _ k)).2
      rw [Fin.append_left, hto, Fin.addCases_left]
    · change Fin.append (F 0).loc (finProdTensor (fun i => F i.succ)).loc (Fin.natAdd _ k) =
        (F (finProdTensorLegEquiv F (Fin.natAdd _ k)).1).loc
          (finProdTensorLegEquiv F (Fin.natAdd _ k)).2
      rw [Fin.append_right, hto, Fin.addCases_right]
      exact finProdTensorLegEquiv_loc (fun i => F i.succ) k

lemma finProdTensorLegEquiv_dim {Y : Type*} :
    ∀ {n : ℕ} (F : Fin n → PlacedTensor Y) (l : Fin (finProdTensor F).numLegs),
      (finProdTensor F).dim l =
        (F (finProdTensorLegEquiv F l).1).dim (finProdTensorLegEquiv F l).2
  | 0, _, l => Fin.elim0 l
  | n + 1, F, l => by
    have hto : ∀ l' : Fin ((F 0).numLegs + (finProdTensor (fun i => F i.succ)).numLegs),
        finProdTensorLegEquiv F l' = Fin.addCases
          (fun k => (⟨0, k⟩ : Σ j : Fin (n + 1), Fin (F j).numLegs))
          (fun k => (⟨(finProdTensorLegEquiv (fun i => F i.succ) k).1.succ,
            (finProdTensorLegEquiv (fun i => F i.succ) k).2⟩ :
            Σ j : Fin (n + 1), Fin (F j).numLegs)) l' := fun _ => rfl
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · change Fin.append (F 0).dim (finProdTensor (fun i => F i.succ)).dim (Fin.castAdd _ k) =
        (F (finProdTensorLegEquiv F (Fin.castAdd _ k)).1).dim
          (finProdTensorLegEquiv F (Fin.castAdd _ k)).2
      rw [Fin.append_left, hto, Fin.addCases_left]
    · change Fin.append (F 0).dim (finProdTensor (fun i => F i.succ)).dim (Fin.natAdd _ k) =
        (F (finProdTensorLegEquiv F (Fin.natAdd _ k)).1).dim
          (finProdTensorLegEquiv F (Fin.natAdd _ k)).2
      rw [Fin.append_right, hto, Fin.addCases_right]
      exact finProdTensorLegEquiv_dim (fun i => F i.succ) k

lemma finProdTensor_entry_prod {Y : Type*} :
    ∀ {n : ℕ} (F : Fin n → PlacedTensor Y)
      (a : (l : Fin (finProdTensor F).numLegs) → Fin ((finProdTensor F).dim l)),
      (finProdTensor F).entry a =
        ∏ i : Fin n, (F i).entry (fun k =>
          Fin.cast (by
            rw [finProdTensorLegEquiv_dim F ((finProdTensorLegEquiv F).symm ⟨i, k⟩),
              Equiv.apply_symm_apply])
            (a ((finProdTensorLegEquiv F).symm ⟨i, k⟩)))
  | 0, F, a => by simp [finProdTensor, scalarOne]
  | _ + 1, F, a => by
    dsimp only [finProdTensor, tensorProd]
    rw [Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) ?_ ?_
    · congr 1
    · let a₂ : (l : Fin (finProdTensor (fun i => F i.succ)).numLegs) →
          Fin ((finProdTensor (fun i => F i.succ)).dim l) := fun l =>
        Fin.cast (by
          change (Fin.append (F 0).dim (finProdTensor (fun i => F i.succ)).dim
            (Fin.natAdd (F 0).numLegs l)) = (finProdTensor (fun i => F i.succ)).dim l
          exact Fin.append_right _ _ _) (a (Fin.natAdd (F 0).numLegs l))
      change (finProdTensor (fun i => F i.succ)).entry a₂ = _
      rw [finProdTensor_entry_prod (fun i => F i.succ) a₂]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      congr 1

lemma isLocalImage_finProdTensor_sigma {Y Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (F : Idx → PlacedTensor Y) (T₂ : PlacedTensor Y)
    (supp : Finset Y)
    (hSupp₁ : ∀ idx k, (F idx).loc k ∈ supp)
    (hSupp₂ : ∀ j, T₂.loc j ∈ supp)
    (M : (y : Y) →
      ((j : {j : Fin T₂.numLegs // T₂.loc j = y}) → Fin (T₂.dim j.val)) →
      ((p : {p : Σ idx : Idx, Fin (F idx).numLegs // (F p.1).loc p.2 = y}) →
        Fin ((F p.1.1).dim p.1.2)) → ZMod 2)
    (hEntry : ∀ b, T₂.entry b =
      ∑ a : ((idx : Idx) → (k : Fin (F idx).numLegs) → Fin ((F idx).dim k)),
        (∏ idx : Idx, (F idx).entry (a idx)) *
        ∏ y ∈ supp, M y (fun j => b j.val) (fun p => a p.1.1 p.1.2)) :
    let eIdx := Fintype.equivFin Idx
    IsLocalImage (finProdTensor (F ∘ eIdx.symm)) T₂ := by
  classical
  intro eIdx
  let F' : Fin (Fintype.card Idx) → PlacedTensor Y := F ∘ eIdx.symm
  let FP := finProdTensor F'
  let sigmaIdx : (Σ i : Fin (Fintype.card Idx), Fin (F' i).numLegs) ≃
      Σ idx : Idx, Fin (F idx).numLegs :=
    { toFun := fun p => ⟨eIdx.symm p.1, p.2⟩
      invFun := fun p => ⟨eIdx p.1, Fin.cast (by simp [F']) p.2⟩
      left_inv := fun p =>
        sigma_fin_ext (d := fun i => (F' i).numLegs) (eIdx.apply_symm_apply p.1) (by simp)
      right_inv := fun p =>
        sigma_fin_ext (d := fun idx => (F idx).numLegs) (eIdx.symm_apply_apply p.1) (by simp) }
  let legEquiv : Fin FP.numLegs ≃ Σ idx : Idx, Fin (F idx).numLegs :=
    (finProdTensorLegEquiv F').trans sigmaIdx
  have hloc : ∀ l : Fin FP.numLegs, FP.loc l = (F (legEquiv l).1).loc (legEquiv l).2 := by
    intro l
    exact finProdTensorLegEquiv_loc F' l
  have hdim : ∀ l : Fin FP.numLegs, FP.dim l = (F (legEquiv l).1).dim (legEquiv l).2 := by
    intro l
    exact finProdTensorLegEquiv_dim F' l
  refine ⟨supp, fun l => by rw [hloc l]; exact hSupp₁ _ _, hSupp₂, ?_, ?_⟩
  · intro y b_y a_y
    refine M y b_y (fun p => Fin.cast (by rw [hdim, Equiv.apply_symm_apply])
      (a_y ⟨legEquiv.symm p.1, by rw [hloc, Equiv.apply_symm_apply]; exact p.2⟩))
  · intro b
    rw [hEntry b]
    let piEquiv : ((l : Fin FP.numLegs) → Fin (FP.dim l)) ≃
        ((idx : Idx) → (k : Fin (F idx).numLegs) → Fin ((F idx).dim k)) :=
      { toFun := fun a idx k =>
          Fin.cast (by rw [hdim, Equiv.apply_symm_apply]) (a (legEquiv.symm ⟨idx, k⟩))
        invFun := fun a' l => Fin.cast (hdim l).symm (a' (legEquiv l).1 (legEquiv l).2)
        left_inv := fun a => by
          funext l
          have haval : ∀ l₁ l₂ : Fin FP.numLegs, l₁ = l₂ → (a l₁).val = (a l₂).val := by
            rintro l₁ _ rfl; rfl
          exact Fin.ext (by
            dsimp only
            rw [Fin.val_cast]
            exact haval _ l (legEquiv.symm_apply_apply l))
        right_inv := fun a' => by
          funext idx k
          have hl := legEquiv.apply_symm_apply ⟨idx, k⟩
          exact Fin.ext (by
            simp only [Fin.val_cast]
            cases hl_eq : legEquiv (legEquiv.symm ⟨idx, k⟩) with
            | mk i' k' =>
              rw [hl_eq] at hl
              obtain ⟨rfl, hk⟩ := Sigma.ext_iff.mp hl
              have hk' : k' = k := eq_of_heq hk
              subst hk'
              rfl) }
    symm
    refine Fintype.sum_equiv piEquiv _ _ (fun a => ?_)
    congr 1
    rw [finProdTensor_entry_prod F' a]
    refine Fintype.prod_equiv eIdx.symm _ _ (fun i => ?_)
    congr 1
    funext k
    have hsym : (legEquiv.symm ⟨eIdx.symm i, k⟩) = (finProdTensorLegEquiv F').symm ⟨i, k⟩ := by
      apply legEquiv.injective
      rw [legEquiv.apply_symm_apply]
      dsimp only [legEquiv, Equiv.trans_apply]
      rw [(finProdTensorLegEquiv F').apply_symm_apply]
      rfl
    have haval : ∀ l₁ l₂ : Fin FP.numLegs, l₁ = l₂ → (a l₁).val = (a l₂).val := by
      rintro l₁ _ rfl; rfl
    exact Fin.ext (by
      dsimp only [piEquiv]
      simp only [Fin.val_cast]
      exact (haval _ _ hsym).symm)

/-- Half-edges of `circuitFactorGraph TC` over `CircuitVert TC`. -/
abbrev CircuitHalf {n₀ : ℕ} (TC : TrimCircuit n₀) : Type :=
  Σ v : CircuitVert TC, Fin (if circuitIsThree v then 3 else 1)

/-- The wire index `0 .. n₀ + TC.numGates - 1` carried by a half-edge of `CircuitVert TC`. -/
def circuitHalfWire {n₀ : ℕ} (TC : TrimCircuit n₀) (h : CircuitHalf TC) :
    Fin (n₀ + TC.numGates) :=
  match h with
  | ⟨.inLeaf i, _⟩ => ⟨i.val, by have := TC.hg; omega⟩
  | ⟨.outLeaf, _⟩ => ⟨n₀ + TC.numGates - 1, by have := TC.hg; omega⟩
  | ⟨.gate i, ⟨0, _⟩⟩ => ⟨(TC.gates i).in1.val, by have := (TC.gates i).in1.isLt; omega⟩
  | ⟨.gate i, ⟨1, _⟩⟩ => ⟨(TC.gates i).in2.val, by have := (TC.gates i).in2.isLt; omega⟩
  | ⟨.gate i, ⟨2, _⟩⟩ => ⟨n₀ + i.val, by omega⟩
  | ⟨.gate _, ⟨k + 3, hk⟩⟩ => False.elim (by simp [circuitIsThree] at hk)
  | ⟨.fan w _, _⟩ => ⟨w.val, by have := w.isLt; omega⟩

lemma circuitHalfWire_opp {n₀ : ℕ} (TC : TrimCircuit n₀) (h : CircuitHalf TC) :
    circuitHalfWire TC (circuitOpp TC h) = circuitHalfWire TC h := by
  have hStart : ∀ w : Fin (n₀ + TC.numGates - 1),
      circuitHalfWire TC (circuitWireStart TC w) = ⟨w.val, by omega⟩ := by
    intro w
    unfold circuitWireStart
    by_cases hw : w.val < n₀
    · rw [dif_pos hw]; rfl
    · rw [dif_neg hw]; apply Fin.ext; change n₀ + (w.val - n₀) = w.val; omega
  have hSlot : ∀ p : Fin TC.numGates × Fin 2,
      circuitHalfWire TC (circuitWireSlot TC p) = ⟨(trimSlotWire TC p.1 p.2).val, by omega⟩ := by
    intro ⟨g, s⟩
    fin_cases s <;> rfl
  have hFirst : ∀ w : Fin (n₀ + TC.numGates - 1),
      circuitHalfWire TC (circuitWireFirst TC w) = ⟨w.val, by omega⟩ := by
    intro w
    unfold circuitWireFirst
    by_cases h1 : 1 < (trimSlotUses TC w).length
    · rw [dif_pos h1]; rfl
    · rw [dif_neg h1, hSlot]
      have hpos := trimSlotUses_pos TC w
      have hw := (mem_trimSlotUses TC w (trimSlotUses TC w)[0]).mp (List.getElem_mem hpos)
      have hv : (trimSlotWire TC (trimSlotUses TC w)[0].1 (trimSlotUses TC w)[0].2).val = w.val :=
        congrArg Fin.val hw
      exact Fin.ext hv
  have hNext : ∀ w k hk, circuitHalfWire TC (circuitWireNext TC w k hk) = ⟨w.val, by omega⟩ := by
    intro w k hk
    unfold circuitWireNext
    by_cases hn : k + 1 < (trimSlotUses TC w).length - 1
    · rw [dif_pos hn]; rfl
    · rw [dif_neg hn, hSlot]
      have hpos := trimSlotUses_pos TC w
      have hw := (mem_trimSlotUses TC w
        (trimSlotUses TC w)[(trimSlotUses TC w).length - 1]).mp (List.getElem_mem (by omega))
      have hv : (trimSlotWire TC (trimSlotUses TC w)[(trimSlotUses TC w).length - 1].1
          (trimSlotUses TC w)[(trimSlotUses TC w).length - 1].2).val = w.val :=
        congrArg Fin.val hw
      exact Fin.ext hv
  have hGateSlot : ∀ i s, circuitHalfWire TC (circuitOppGateSlot TC i s) =
      ⟨(trimSlotWire TC i s).val, by omega⟩ := by
    intro i s
    dsimp only [circuitOppGateSlot]
    by_cases hlt : (listIdx (trimSlotUses TC (trimSlotWire TC i s)) (i, s)
        ((mem_trimSlotUses TC _ _).mpr rfl)).val <
        (trimSlotUses TC (trimSlotWire TC i s)).length - 1
    · rw [dif_pos hlt]; rfl
    · rw [dif_neg hlt]
      by_cases h1 : (trimSlotUses TC (trimSlotWire TC i s)).length = 1
      · rw [dif_pos h1, hStart]
      · rw [dif_neg h1]; rfl
  rcases h with ⟨v, k⟩
  cases v with
  | inLeaf i =>
    have hk0 : k.val = 0 := by have := k.isLt; simp [circuitIsThree] at this; omega
    have h_eq : k = ⟨0, by simp [circuitIsThree]⟩ := Fin.ext hk0
    rw [h_eq]; dsimp only [circuitOpp]; rw [hFirst]; rfl
  | outLeaf =>
    have hk0 : k.val = 0 := by have := k.isLt; simp [circuitIsThree] at this; omega
    have h_eq : k = ⟨0, by simp [circuitIsThree]⟩ := Fin.ext hk0
    rw [h_eq]; dsimp only [circuitOpp, circuitHalfWire]
    exact Fin.ext (by change n₀ + (TC.numGates - 1) = n₀ + TC.numGates - 1; have := TC.hg; omega)
  | gate i =>
    have hk3 : k.val < 3 := by have := k.isLt; simp [circuitIsThree] at this; omega
    rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2) with hk0 | hk1 | hk2
    · have h_eq : k = ⟨0, by simp [circuitIsThree]⟩ := Fin.ext hk0
      rw [h_eq]; dsimp only [circuitOpp]; rw [hGateSlot]; rfl
    · have h_eq : k = ⟨1, by simp [circuitIsThree]⟩ := Fin.ext hk1
      rw [h_eq]; dsimp only [circuitOpp]; rw [hGateSlot]; rfl
    · have h_eq : k = ⟨2, by simp [circuitIsThree]⟩ := Fin.ext hk2
      rw [h_eq]; dsimp only [circuitOpp]
      by_cases htop : i.val = TC.numGates - 1
      · rw [dif_pos htop]
        apply Fin.ext
        change n₀ + TC.numGates - 1 = n₀ + i.val
        omega
      · rw [dif_neg htop, hFirst]
        rfl
  | fan w j =>
    have hk3 : k.val < 3 := by have := k.isLt; simp [circuitIsThree] at this; omega
    rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2) with hk0 | hk1 | hk2
    · have h_eq : k = ⟨0, by simp [circuitIsThree]⟩ := Fin.ext hk0
      rw [h_eq]; dsimp only [circuitOpp]
      by_cases hj0 : j.val = 0
      · rw [dif_pos hj0, hStart]; rfl
      · rw [dif_neg hj0]; rfl
    · have h_eq : k = ⟨1, by simp [circuitIsThree]⟩ := Fin.ext hk1
      rw [h_eq]; dsimp only [circuitOpp]; rw [hSlot]
      have hw := (mem_trimSlotUses TC w (trimSlotUses TC w)[j.val]).mp
        (List.getElem_mem (by omega))
      have hv : (trimSlotWire TC (trimSlotUses TC w)[j.val].1
          (trimSlotUses TC w)[j.val].2).val = w.val := congrArg Fin.val hw
      exact Fin.ext hv
    · have h_eq : k = ⟨2, by simp [circuitIsThree]⟩ := Fin.ext hk2
      rw [h_eq]; dsimp only [circuitOpp]
      rw [hNext]; rfl

private lemma fin2_eq_of_zmod {u : Fin 2} {tf : Bool}
    (h : ((u.val : ℕ) : ZMod 2) = boolToZ2 tf) :
    u = if tf then (1 : Fin 2) else (0 : Fin 2) := by
  fin_cases u <;> cases tf <;> simp_all [boolToZ2]

private lemma circuitHalf_val_unique {n₀ : ℕ} (TC : TrimCircuit n₀) (b : Fin n₀ → Fin 2)
    (val : CircuitHalf TC → Fin 2)
    (hin : ∀ i : Fin n₀, val ⟨.inLeaf i, 0⟩ = b i)
    (hopp : ∀ h : CircuitHalf TC, val (circuitOpp TC h) = val h)
    (hfan : ∀ (w : Fin (n₀ + TC.numGates - 1)) (j : Fin ((trimSlotUses TC w).length - 1))
      (k : Fin 3), val ⟨.fan w j, Fin.cast (by simp [circuitIsThree]) k⟩ =
        val ⟨.fan w j, ⟨0, by simp [circuitIsThree]⟩⟩)
    (hgate : ∀ i : Fin TC.numGates,
      let (a₀, b₀, c₀, d₀) := ttCoeffs (TC.gates i).tt
      ((val ⟨.gate i, ⟨2, by simp [circuitIsThree]⟩⟩).val : ZMod 2) =
        Walks.boolGateVal a₀ b₀ c₀ d₀
          ((val ⟨.gate i, ⟨0, by simp [circuitIsThree]⟩⟩).val : ZMod 2)
          ((val ⟨.gate i, ⟨1, by simp [circuitIsThree]⟩⟩).val : ZMod 2)) :
    let x : Fin n₀ → Bool := fun i => decide ((b i).val = 1)
    ∀ h : CircuitHalf TC, val h = if TC.evalWire x (circuitHalfWire TC h) then 1 else 0 := by
  intro x
  let evalB : ∀ w : ℕ, (hw : w < n₀ + TC.numGates) →
      ∀ h : CircuitHalf TC, (circuitHalfWire TC h).val = w →
        val h = if TC.evalWire x ⟨w, hw⟩ then 1 else 0 := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro hw
      have hgateOut : ∀ i : Fin TC.numGates, n₀ + i.val = w →
          val ⟨.gate i, ⟨2, by simp [circuitIsThree]⟩⟩ =
            if TC.evalWire x ⟨w, hw⟩ then 1 else 0 := by
        intro i hiw
        have h1lt : (TC.gates i).in1.val < w := by
          have := (TC.gates i).in1.isLt; omega
        have h2lt : (TC.gates i).in2.val < w := by
          have := (TC.gates i).in2.isLt; omega
        have hv0 := ih (TC.gates i).in1.val h1lt (by omega)
          ⟨.gate i, ⟨0, by simp [circuitIsThree]⟩⟩ rfl
        have hv1 := ih (TC.gates i).in2.val h2lt (by omega)
          ⟨.gate i, ⟨1, by simp [circuitIsThree]⟩⟩ rfl
        have hg := hgate i
        dsimp only at hg
        rw [hv0, hv1] at hg
        have hz0 : (((if TC.evalWire x ⟨(TC.gates i).in1.val, by omega⟩ then (1 : Fin 2)
            else 0).val : ℕ) : ZMod 2) =
            boolToZ2 (TC.evalWire x ⟨(TC.gates i).in1.val,
              by have := (TC.gates i).in1.isLt; omega⟩) := by
          cases TC.evalWire x _ <;> rfl
        have hz1 : (((if TC.evalWire x ⟨(TC.gates i).in2.val, by omega⟩ then (1 : Fin 2)
            else 0).val : ℕ) : ZMod 2) =
            boolToZ2 (TC.evalWire x ⟨(TC.gates i).in2.val,
              by have := (TC.gates i).in2.isLt; omega⟩) := by
          cases TC.evalWire x _ <;> rfl
        dsimp only [ttCoeffs] at hg
        rw [hz0, hz1, boolGateVal_ttCoeffs] at hg
        have hevw := TrimCircuit.evalWire_gate TC x i
        have hfin : (⟨w, hw⟩ : Fin (n₀ + TC.numGates)) = ⟨n₀ + i.val, by have := i.isLt; omega⟩ :=
          Fin.ext hiw.symm
        rw [hfin, hevw]
        simpa using fin2_eq_of_zmod hg
      by_cases hw_lt : w < n₀ + TC.numGates - 1
      · let w' : Fin (n₀ + TC.numGates - 1) := ⟨w, hw_lt⟩
        have hstart : val (circuitWireStart TC w') = if TC.evalWire x ⟨w, hw⟩ then 1 else 0 := by
          unfold circuitWireStart
          by_cases hw0 : w'.val < n₀
          · rw [dif_pos hw0]
            have hw0' : w < n₀ := hw0
            have hev : TC.evalWire x ⟨w, hw⟩ = x ⟨w, hw0'⟩ := by
              conv_lhs => rw [TrimCircuit.evalWire]
              simp only [hw0', ↓reduceDIte]
            rw [hin ⟨w'.val, hw0⟩, hev]
            have hbi : (b ⟨w, hw0'⟩).val = 0 ∨ (b ⟨w, hw0'⟩).val = 1 := by
              have hlt := (b ⟨w, hw0'⟩).isLt; omega
            have hweq : (⟨w'.val, hw0⟩ : Fin n₀) = ⟨w, hw0'⟩ := rfl
            rw [hweq]
            rcases hbi with h0 | h1
            · apply Fin.ext; simp [x, h0]
            · apply Fin.ext; simp [x, h1]
          · rw [dif_neg hw0]
            have hw_eq : w'.val = w := rfl
            have hg_eq : n₀ + (w'.val - n₀) = w := by omega
            exact hgateOut ⟨w'.val - n₀, by dsimp [w'] at *; omega⟩ hg_eq
        have hfan0 : ∀ (k : ℕ) (hk : k < (trimSlotUses TC w').length - 1),
            val ⟨.fan w' ⟨k, hk⟩, ⟨0, by simp [circuitIsThree]⟩⟩ =
              val (circuitWireStart TC w') := by
          intro k
          induction k with
          | zero =>
            intro hk
            rw [← hopp ⟨.fan w' ⟨0, hk⟩, ⟨0, by simp [circuitIsThree]⟩⟩]
            dsimp only [circuitOpp]
            rw [dif_pos rfl]
          | succ k ihk =>
            intro hk
            rw [← hopp ⟨.fan w' ⟨k + 1, hk⟩, ⟨0, by simp [circuitIsThree]⟩⟩]
            dsimp only [circuitOpp]
            rw [dif_neg (Nat.succ_ne_zero k)]
            have hk' : k < (trimSlotUses TC w').length - 1 := Nat.lt_of_succ_lt hk
            have h2 := hfan w' ⟨k, hk'⟩ 2
            change val ⟨.fan w' ⟨k, hk'⟩, ⟨2, by simp [circuitIsThree]⟩⟩ =
              val ⟨.fan w' ⟨k, hk'⟩, ⟨0, by simp [circuitIsThree]⟩⟩ at h2
            have heq_f : ∀ hlt : k + 1 - 1 < (trimSlotUses TC w').length - 1,
                (⟨k + 1 - 1, hlt⟩ : Fin ((trimSlotUses TC w').length - 1)) = ⟨k, hk'⟩ :=
              fun _ => Fin.ext (Nat.add_sub_cancel k 1)
            rw [heq_f _, h2]
            exact ihk hk'
        have hfan_all : ∀ (j : Fin ((trimSlotUses TC w').length - 1))
            (k : Fin (if circuitIsThree (CircuitVert.fan w' j) then 3 else 1)),
            val ⟨.fan w' j, k⟩ = val (circuitWireStart TC w') := by
          intro j k
          have hk3 : k.val < 3 := by have := k.isLt; simp [circuitIsThree] at this; omega
          have heq : (⟨.fan w' j, k⟩ : CircuitHalf TC) =
              ⟨.fan w' j, Fin.cast (by simp [circuitIsThree]) ⟨k.val, hk3⟩⟩ :=
            circuitHalf_ext rfl rfl
          rw [heq, hfan w' j ⟨k.val, hk3⟩]
          exact hfan0 j.val j.isLt
        have hslot : ∀ (idx : Fin (trimSlotUses TC w').length),
            val (circuitWireSlot TC ((trimSlotUses TC w')[idx.val]'idx.isLt)) =
              val (circuitWireStart TC w') := by
          intro idx
          rw [← hopp (circuitWireSlot TC ((trimSlotUses TC w')[idx.val]'idx.isLt)),
            circuitOpp_wireSlot_idx TC w' idx]
          by_cases hlt : idx.val < (trimSlotUses TC w').length - 1
          · rw [dif_pos hlt]; exact hfan_all ⟨idx.val, hlt⟩ _
          · rw [dif_neg hlt]
            by_cases h1 : (trimSlotUses TC w').length = 1
            · rw [dif_pos h1]
            · rw [dif_neg h1]; exact hfan_all ⟨(trimSlotUses TC w').length - 2, by omega⟩ _
        intro h hw_eq
        rcases h with ⟨v, k⟩
        cases v with
        | inLeaf i =>
          have hk0 : k.val = 0 := by have := k.isLt; simp [circuitIsThree] at this; omega
          have hiw : i.val = w := hw_eq
          have hw0 : w < n₀ := by have := i.isLt; omega
          have hk_eq : k = 0 := Fin.ext hk0
          have hi_eq : i = ⟨w, hw0⟩ := Fin.ext hiw
          subst hk_eq; subst hi_eq
          have hev : TC.evalWire x ⟨w, hw⟩ = x ⟨w, hw0⟩ := by
            conv_lhs => rw [TrimCircuit.evalWire]
            simp only [hw0, ↓reduceDIte]
          rw [hin ⟨w, hw0⟩, hev]
          have hbw : (b ⟨w, hw0⟩).val = 0 ∨ (b ⟨w, hw0⟩).val = 1 := by
            have hlt := (b ⟨w, hw0⟩).isLt; omega
          rcases hbw with h0 | h1
          · apply Fin.ext; simp [x, h0]
          · apply Fin.ext; simp [x, h1]
        | outLeaf =>
          change n₀ + TC.numGates - 1 = w at hw_eq
          omega
        | gate i =>
          have hk3 : k.val < 3 := by have := k.isLt; simp [circuitIsThree] at this; omega
          rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2) with hk0 | hk1 | hk2
          · have hkeq : (⟨.gate i, k⟩ : CircuitHalf TC) =
                ⟨.gate i, ⟨0, by simp [circuitIsThree]⟩⟩ := circuitHalf_ext rfl hk0
            rw [hkeq] at hw_eq
            have hw_s : trimSlotWire TC i 0 = w' :=
              Fin.ext (by change (TC.gates i).in1.val = w; exact hw_eq)
            have hmem : (i, (0 : Fin 2)) ∈ trimSlotUses TC w' :=
              (mem_trimSlotUses TC w' (i, 0)).mpr hw_s
            let idx := listIdx (trimSlotUses TC w') (i, 0) hmem
            have hs_eq : circuitWireSlot TC ((trimSlotUses TC w')[idx.val]'idx.isLt) =
                ⟨.gate i, k⟩ := by
              rw [listIdx_getElem]; exact circuitHalf_ext rfl (by simp [hk0])
            rw [← hs_eq, hslot idx, hstart]
          · have hkeq : (⟨.gate i, k⟩ : CircuitHalf TC) =
                ⟨.gate i, ⟨1, by simp [circuitIsThree]⟩⟩ := circuitHalf_ext rfl hk1
            rw [hkeq] at hw_eq
            have hw_s : trimSlotWire TC i 1 = w' :=
              Fin.ext (by change (TC.gates i).in2.val = w; exact hw_eq)
            have hmem : (i, (1 : Fin 2)) ∈ trimSlotUses TC w' :=
              (mem_trimSlotUses TC w' (i, 1)).mpr hw_s
            let idx := listIdx (trimSlotUses TC w') (i, 1) hmem
            have hs_eq : circuitWireSlot TC ((trimSlotUses TC w')[idx.val]'idx.isLt) =
                ⟨.gate i, k⟩ := by
              rw [listIdx_getElem]; exact circuitHalf_ext rfl (by simp [hk1])
            rw [← hs_eq, hslot idx, hstart]
          · have hkeq : (⟨.gate i, k⟩ : CircuitHalf TC) =
                ⟨.gate i, ⟨2, by simp [circuitIsThree]⟩⟩ := circuitHalf_ext rfl hk2
            rw [hkeq] at hw_eq
            rw [hkeq]
            exact hgateOut i hw_eq
        | fan u j =>
          have huw : u = w' := Fin.ext hw_eq
          subst huw
          rw [hfan_all j k, hstart]
      · have hw_top : w = n₀ + TC.numGates - 1 := by have := TC.hg; omega
        let iTop : Fin TC.numGates := ⟨TC.numGates - 1, by have := TC.hg; omega⟩
        have htop_val : val ⟨.gate iTop, ⟨2, by simp [circuitIsThree]⟩⟩ =
            if TC.evalWire x ⟨w, hw⟩ then 1 else 0 :=
          hgateOut iTop (by dsimp [iTop]; have := TC.hg; omega)
        intro h hw_eq
        rcases h with ⟨v, k⟩
        cases v with
        | inLeaf i =>
          have hi := i.isLt
          have hgt := TC.hg
          change i.val = w at hw_eq
          omega
        | outLeaf =>
          have hk0 : k.val = 0 := by have := k.isLt; simp [circuitIsThree] at this; omega
          have hkeq : (⟨.outLeaf, k⟩ : CircuitHalf TC) = ⟨.outLeaf, 0⟩ :=
            circuitHalf_ext rfl hk0
          rw [hkeq, ← hopp ⟨.outLeaf, 0⟩]
          exact htop_val
        | gate i =>
          have hk3 : k.val < 3 := by have := k.isLt; simp [circuitIsThree] at this; omega
          rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2) with hk0 | hk1 | hk2
          · have hkeq : (⟨.gate i, k⟩ : CircuitHalf TC) =
                ⟨.gate i, ⟨0, by simp [circuitIsThree]⟩⟩ := circuitHalf_ext rfl hk0
            rw [hkeq] at hw_eq
            change (TC.gates i).in1.val = w at hw_eq
            have := (TC.gates i).in1.isLt
            have := TC.hg
            omega
          · have hkeq : (⟨.gate i, k⟩ : CircuitHalf TC) =
                ⟨.gate i, ⟨1, by simp [circuitIsThree]⟩⟩ := circuitHalf_ext rfl hk1
            rw [hkeq] at hw_eq
            change (TC.gates i).in2.val = w at hw_eq
            have := (TC.gates i).in2.isLt
            have := TC.hg
            omega
          · have hkeq : (⟨.gate i, k⟩ : CircuitHalf TC) =
                ⟨.gate i, ⟨2, by simp [circuitIsThree]⟩⟩ := circuitHalf_ext rfl hk2
            rw [hkeq] at hw_eq
            have hi_top : i = iTop := by
              apply Fin.ext
              change n₀ + i.val = w at hw_eq
              dsimp [iTop]
              have := TC.hg
              omega
            have hkeq2 : (⟨.gate i, k⟩ : CircuitHalf TC) =
                ⟨.gate iTop, ⟨2, by simp [circuitIsThree]⟩⟩ :=
              circuitHalf_ext (congrArg CircuitVert.gate hi_top) hk2
            rw [hkeq2]
            exact htop_val
        | fan u j =>
          change u.val = w at hw_eq
          have := u.isLt
          have := TC.hg
          omega
  intro h
  exact evalB (circuitHalfWire TC h).val (circuitHalfWire TC h).isLt h rfl

/-- The placed indicator tensor `1[TC.eval(x) = 1]` on `n₀` input legs. -/
def circuitTensor {Y : Type*} {n₀ : ℕ} (TC : TrimCircuit n₀) (hx : ∃ x, TC.eval x = true)
    (loc : Fin n₀ → Y) : PlacedTensor Y where
  numLegs := n₀
  loc := loc
  dim := fun _ => 2
  dim_pos := fun _ => by decide
  entry := fun b => if TC.eval (fun i => decide ((b i).val = 1)) = true then 1 else 0
  nonZero := by
    rcases hx with ⟨x₀, hx₀⟩
    refine ⟨fun i => if x₀ i then 1 else 0, ?_⟩
    have hfun : (fun i => decide (((if x₀ i then (1 : Fin 2) else 0).val) = 1)) = x₀ := by
      funext i; cases x₀ i <;> rfl
    rw [hfun, if_pos hx₀]
    decide

/-- Half-edge to `(edge, endpoint)` equivalence for `circuitFactorGraph TC`. -/
noncomputable def circuitHalfToEdgeEquiv {n₀ : ℕ} (TC : TrimCircuit n₀) :
    CircuitHalf TC ≃ Fin (circuitFactorGraph TC).numEdges × Bool :=
  let G := circuitFactorGraph TC
  let vMap : CircuitHalf TC ≃
      Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1) :=
    { toFun := fun h =>
        ⟨Fintype.equivFin (CircuitVert TC) h.1, Fin.cast
          (congrArg (fun u => if circuitIsThree u = true then 3 else 1)
            ((Fintype.equivFin (CircuitVert TC)).symm_apply_apply h.1).symm) h.2⟩
      invFun := fun p => ⟨(Fintype.equivFin (CircuitVert TC)).symm p.1, p.2⟩
      left_inv := fun h =>
        sigma_fin_ext (d := fun u => if circuitIsThree u = true then 3 else 1)
          ((Fintype.equivFin (CircuitVert TC)).symm_apply_apply h.1) rfl
      right_inv := fun p =>
        sigma_fin_ext (d := fun u => if G.isThree u = true then 3 else 1)
          ((Fintype.equivFin (CircuitVert TC)).apply_symm_apply p.1) rfl }
  vMap.trans G.epEquiv.symm

lemma circuitHalfToEdgeEquiv_opp {n₀ : ℕ} (TC : TrimCircuit n₀) (h : CircuitHalf TC) :
    circuitHalfToEdgeEquiv TC (circuitOpp TC h) =
      ((circuitHalfToEdgeEquiv TC h).1, !(circuitHalfToEdgeEquiv TC h).2) := by
  let e := (circuitHalfToEdgeEquiv TC h).1
  have hsym : ∀ b : Bool,
      circuitHalfToEdgeEquiv TC ((circuitHalfToEdgeEquiv TC).symm (e, b)) = (e, b) :=
    fun b => (circuitHalfToEdgeEquiv TC).apply_symm_apply (e, b)
  have hopp_e : (circuitHalfToEdgeEquiv TC).symm (e, true) =
      circuitOpp TC ((circuitHalfToEdgeEquiv TC).symm (e, false)) := by
    have hraw := CubicLeafGraph.ofInvEquiv_symm_true circuitIsThree (circuitOpp TC)
      (circuitOpp_invol TC) (circuitOpp_ne TC) e
    have hsym_eq : ∀ b : Bool, (circuitHalfToEdgeEquiv TC).symm (e, b) =
        ⟨(Fintype.equivFin (CircuitVert TC)).symm
            ((CubicLeafGraph.ofInvEquiv circuitIsThree (circuitOpp TC)
              (circuitOpp_invol TC) (circuitOpp_ne TC)) (e, b)).1,
          Fin.cast (by simp)
            ((CubicLeafGraph.ofInvEquiv circuitIsThree (circuitOpp TC)
              (circuitOpp_invol TC) (circuitOpp_ne TC)) (e, b)).2⟩ := fun b =>
      sigma_fin_ext (d := fun u => if circuitIsThree u = true then 3 else 1) rfl rfl
    rw [hsym_eq true, hsym_eq false]
    exact hraw
  change circuitHalfToEdgeEquiv TC (circuitOpp TC h) = (e, !(circuitHalfToEdgeEquiv TC h).2)
  cases hb : (circuitHalfToEdgeEquiv TC h).2
  · have hh : h = (circuitHalfToEdgeEquiv TC).symm (e, false) := by
      apply (circuitHalfToEdgeEquiv TC).injective
      rw [hsym false]; exact Prod.ext rfl hb
    rw [hh, ← hopp_e, hsym true]; rfl
  · have hh : h = (circuitHalfToEdgeEquiv TC).symm (e, true) := by
      apply (circuitHalfToEdgeEquiv TC).injective
      rw [hsym true]; exact Prod.ext rfl hb
    rw [hh, hopp_e, circuitOpp_invol TC, hsym false]; rfl

/-- Contraction bound for `circuitTensor`: for any half-edge site assignment `u`,
`T.price (circuitTensor TC hx (fun i => u ⟨.inLeaf i, 0⟩))` is bounded by half the 3-valent
triangle perimeters plus the wire discrepancies across `circuitFactorGraph TC`'s edges. -/
lemma circuitTensor_price_le_half_sum {n₀ : ℕ} (TC : TrimCircuit n₀)
    (hx : ∃ x, TC.eval x = true) (T : TestSpace) (u : CircuitHalf TC → T.Carrier) :
    T.price (circuitTensor TC hx (fun i => u ⟨.inLeaf i, 0⟩)) ≤
      (∑ v : { v : CircuitVert TC // circuitIsThree v = true },
        (1 / 2 : ℝ) * triPerim T
          (u ⟨v.1, ⟨0, by simp [v.2]⟩⟩)
          (u ⟨v.1, ⟨1, by simp [v.2]⟩⟩)
          (u ⟨v.1, ⟨2, by simp [v.2]⟩⟩)) +
      ∑ e : Fin (circuitFactorGraph TC).numEdges,
        @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
          (u ((circuitHalfToEdgeEquiv TC).symm (e, false)))
          (u ((circuitHalfToEdgeEquiv TC).symm (e, true))) := by
  classical
  let G := circuitFactorGraph TC
  let V3 := { v : CircuitVert TC // circuitIsThree v = true }
  let Idx := Option V3 ⊕ Fin G.numEdges
  let eH := circuitHalfToEdgeEquiv TC
  let h0 : Fin G.numEdges → CircuitHalf TC := fun e => eH.symm (e, false)
  let h1 : Fin G.numEdges → CircuitHalf TC := fun e => eH.symm (e, true)
  let vertFactor : Option V3 → PlacedTensor T.Carrier
    | none => unaryPin (u ⟨.outLeaf, 0⟩) 1
    | some ⟨.gate i, _⟩ =>
      let (a₀, b₀, c₀, d₀) := ttCoeffs (TC.gates i).tt
      boolGatePlaced
        (u ⟨.gate i, ⟨0, by simp [circuitIsThree]⟩⟩)
        (u ⟨.gate i, ⟨1, by simp [circuitIsThree]⟩⟩)
        (u ⟨.gate i, ⟨2, by simp [circuitIsThree]⟩⟩) a₀ b₀ c₀ d₀
    | some ⟨.fan w j, _⟩ =>
      diagTensor
        (u ⟨.fan w j, ⟨0, by simp [circuitIsThree]⟩⟩)
        (u ⟨.fan w j, ⟨1, by simp [circuitIsThree]⟩⟩)
        (u ⟨.fan w j, ⟨2, by simp [circuitIsThree]⟩⟩) 2 (by decide)
    | some ⟨.inLeaf _, hv⟩ => False.elim (by simp [circuitIsThree] at hv)
    | some ⟨.outLeaf, hv⟩ => False.elim (by simp [circuitIsThree] at hv)
  let F : Idx → PlacedTensor T.Carrier
    | .inl v => vertFactor v
    | .inr e => wireTensor (u (h0 e)) (u (h1 e)) 1
  let eIdx := Fintype.equivFin Idx
  let T₂ := circuitTensor TC hx (fun i => u ⟨.inLeaf i, 0⟩)
  let legOfNonIn (h : CircuitHalf TC) (hne : ∀ i, h.1 ≠ .inLeaf i) :
      Σ idx : Idx, Fin (F idx).numLegs :=
    match h with
    | ⟨.inLeaf i, _⟩ => False.elim (hne i rfl)
    | ⟨.outLeaf, _⟩ => ⟨.inl none, ⟨0, by simp [F, vertFactor, unaryPin]⟩⟩
    | ⟨.gate i, k⟩ => ⟨.inl (some ⟨.gate i, rfl⟩), Fin.cast rfl k⟩
    | ⟨.fan w j, k⟩ => ⟨.inl (some ⟨.fan w j, rfl⟩), Fin.cast rfl k⟩
  have hleg_loc : ∀ h hne, (F (legOfNonIn h hne).1).loc (legOfNonIn h hne).2 = u h := by
    have hvec0 : ∀ (a b c : T.Carrier) (p : ℕ) (hp : p = 3)
        (k : Fin p) (hk : k.val = 0), ![a, b, c] (Fin.cast hp k) = a := by
      intro a b c p hp k hk; subst hp; rw [show k = 0 from Fin.ext hk]; rfl
    have hvec1 : ∀ (a b c : T.Carrier) (p : ℕ) (hp : p = 3)
        (k : Fin p) (hk : k.val = 1), ![a, b, c] (Fin.cast hp k) = b := by
      intro a b c p hp k hk; subst hp; rw [show k = 1 from Fin.ext hk]; rfl
    have hvec2 : ∀ (a b c : T.Carrier) (p : ℕ) (hp : p = 3)
        (k : Fin p) (hk : k.val = 2), ![a, b, c] (Fin.cast hp k) = c := by
      intro a b c p hp k hk; subst hp; rw [show k = 2 from Fin.ext hk]; rfl
    intro h hne
    rcases h with ⟨v, k⟩
    cases v with
    | inLeaf i => exact False.elim (hne i rfl)
    | outLeaf =>
      have hk0 : k.val = 0 := by have := k.isLt; simp [circuitIsThree] at this; omega
      have h_eq : k = ⟨0, by simp [circuitIsThree]⟩ := Fin.ext hk0
      rw [h_eq]; rfl
    | gate i =>
      have hk3 : k.val < 3 := by have := k.isLt; simp [circuitIsThree] at this; omega
      rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2) with hk0 | hk1 | hk2
      · rw [show k = ⟨0, by simp [circuitIsThree]⟩ from Fin.ext hk0]
        dsimp only [legOfNonIn, F, vertFactor, boolGatePlaced]
        exact hvec0 _ _ _ _ _ _ rfl
      · rw [show k = ⟨1, by simp [circuitIsThree]⟩ from Fin.ext hk1]
        dsimp only [legOfNonIn, F, vertFactor, boolGatePlaced]
        exact hvec1 _ _ _ _ _ _ rfl
      · rw [show k = ⟨2, by simp [circuitIsThree]⟩ from Fin.ext hk2]
        dsimp only [legOfNonIn, F, vertFactor, boolGatePlaced]
        exact hvec2 _ _ _ _ _ _ rfl
    | fan w j =>
      have hk3 : k.val < 3 := by have := k.isLt; simp [circuitIsThree] at this; omega
      rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2) with hk0 | hk1 | hk2
      · rw [show k = ⟨0, by simp [circuitIsThree]⟩ from Fin.ext hk0]
        dsimp only [legOfNonIn, F, vertFactor, diagTensor]
        exact hvec0 _ _ _ _ _ _ rfl
      · rw [show k = ⟨1, by simp [circuitIsThree]⟩ from Fin.ext hk1]
        dsimp only [legOfNonIn, F, vertFactor, diagTensor]
        exact hvec1 _ _ _ _ _ _ rfl
      · rw [show k = ⟨2, by simp [circuitIsThree]⟩ from Fin.ext hk2]
        dsimp only [legOfNonIn, F, vertFactor, diagTensor]
        exact hvec2 _ _ _ _ _ _ rfl
  let wireLeg (h : CircuitHalf TC) : Σ idx : Idx, Fin (F idx).numLegs :=
    ⟨.inr (eH h).1, Fin.cast (by simp [F, wireTensor]) (if (eH h).2 then (1 : Fin 2) else 0)⟩
  have hwire_loc : ∀ h, (F (wireLeg h).1).loc (wireLeg h).2 = u h := by
    intro h
    dsimp only [wireLeg, F, wireTensor]
    have hh : eH.symm ((eH h).1, (eH h).2) = h := eH.symm_apply_apply h
    cases hb : (eH h).2
    · rw [hb] at hh; simp [h0, hh]
    · rw [hb] at hh; simp [h1, hh]
  have hdim_F : ∀ idx k, (F idx).dim k = 2 := by
    intro idx k
    rcases idx with v | e
    · rcases v with _ | ⟨v, hv⟩
      · rfl
      · cases v with
        | inLeaf _ | outLeaf => exact False.elim (by simp [circuitIsThree] at hv)
        | gate _ | fan _ _ => rfl
    · simp [F, wireTensor]
  let supp : Finset T.Carrier := Finset.univ.image u
  have hSupp₁ : ∀ idx k, (F idx).loc k ∈ supp := by
    intro idx k
    refine Finset.mem_image.mpr ?_
    rcases idx with v | e
    · rcases v with _ | ⟨v, hv⟩
      · exact ⟨⟨.outLeaf, 0⟩, Finset.mem_univ _, rfl⟩
      · cases v with
        | inLeaf _ | outLeaf => simp [circuitIsThree] at hv
        | gate i =>
          fin_cases k
          · exact ⟨⟨.gate i, ⟨0, by simp [circuitIsThree]⟩⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨.gate i, ⟨1, by simp [circuitIsThree]⟩⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨.gate i, ⟨2, by simp [circuitIsThree]⟩⟩, Finset.mem_univ _, rfl⟩
        | fan w j =>
          fin_cases k
          · exact ⟨⟨.fan w j, ⟨0, by simp [circuitIsThree]⟩⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨.fan w j, ⟨1, by simp [circuitIsThree]⟩⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨.fan w j, ⟨2, by simp [circuitIsThree]⟩⟩, Finset.mem_univ _, rfl⟩
    · fin_cases k
      · exact ⟨h0 e, Finset.mem_univ _, rfl⟩
      · exact ⟨h1 e, Finset.mem_univ _, rfl⟩
  have hSupp₂ : ∀ j : Fin T₂.numLegs, T₂.loc j ∈ supp :=
    fun j => Finset.mem_image.mpr ⟨⟨.inLeaf j, 0⟩, Finset.mem_univ _, rfl⟩
  let M : (y : T.Carrier) →
      ((j : {j : Fin T₂.numLegs // T₂.loc j = y}) → Fin (T₂.dim j.val)) →
      ((p : {p : Σ idx : Idx, Fin (F idx).numLegs // (F p.1).loc p.2 = y}) →
        Fin ((F p.1.1).dim p.1.2)) → ZMod 2 := fun y b_y a_y =>
    let condNonIn := ∀ h : CircuitHalf TC, ∀ hne : ∀ i, h.1 ≠ .inLeaf i,
      (hu : u h = y) →
        (a_y ⟨wireLeg h, by rw [hwire_loc, hu]⟩).val =
        (a_y ⟨legOfNonIn h hne, by rw [hleg_loc, hu]⟩).val
    let condIn := ∀ i : Fin n₀, (hu : u ⟨.inLeaf i, 0⟩ = y) →
      (a_y ⟨wireLeg ⟨.inLeaf i, 0⟩, by rw [hwire_loc, hu]⟩).val = (b_y ⟨i, hu⟩).val
    if condNonIn ∧ condIn then 1 else 0
  have himg : IsLocalImage (finProdTensor (F ∘ eIdx.symm)) T₂ := by
    refine isLocalImage_finProdTensor_sigma F T₂ supp hSupp₁ hSupp₂ M (fun b => ?_)
    let x : Fin n₀ → Bool := fun i => decide ((b i).val = 1)
    let canonVal : CircuitHalf TC → Fin 2 := fun h =>
      if TC.evalWire x (circuitHalfWire TC h) then 1 else 0
    let canonA : (idx : Idx) → (k : Fin (F idx).numLegs) → Fin ((F idx).dim k)
      | .inl none, k => Fin.cast (hdim_F (.inl none) k).symm (canonVal ⟨.outLeaf, 0⟩)
      | .inl (some ⟨.gate i, hv⟩), k =>
        Fin.cast (hdim_F (.inl (some ⟨.gate i, hv⟩)) k).symm
          (canonVal ⟨.gate i, Fin.cast (by simp [F, vertFactor, boolGatePlaced, hv]) k⟩)
      | .inl (some ⟨.fan w j, hv⟩), k =>
        Fin.cast (hdim_F (.inl (some ⟨.fan w j, hv⟩)) k).symm
          (canonVal ⟨.fan w j, Fin.cast (by simp [F, vertFactor, diagTensor, hv]) k⟩)
      | .inl (some ⟨.inLeaf _, hv⟩), _ => False.elim (by simp [circuitIsThree] at hv)
      | .inl (some ⟨.outLeaf, hv⟩), _ => False.elim (by simp [circuitIsThree] at hv)
      | .inr e, k =>
        Fin.cast (hdim_F (.inr e) k).symm (canonVal (if k.val = 0 then h0 e else h1 e))
    have hM_iff : ∀ a : (idx : Idx) → (k : Fin (F idx).numLegs) → Fin ((F idx).dim k),
        (∏ y ∈ supp, M y (fun j => b j.val) (fun p => a p.1.1 p.1.2)) =
        if (∀ h hne, (a (wireLeg h).1 (wireLeg h).2).val =
              (a (legOfNonIn h hne).1 (legOfNonIn h hne).2).val) ∧
            (∀ i, (a (wireLeg ⟨.inLeaf i, 0⟩).1 (wireLeg ⟨.inLeaf i, 0⟩).2).val = (b i).val)
        then 1 else 0 := by
      intro a
      by_cases hcond :
          (∀ h hne, (a (wireLeg h).1 (wireLeg h).2).val =
              (a (legOfNonIn h hne).1 (legOfNonIn h hne).2).val) ∧
          (∀ i, (a (wireLeg ⟨.inLeaf i, 0⟩).1 (wireLeg ⟨.inLeaf i, 0⟩).2).val = (b i).val)
      · rw [if_pos hcond]
        refine Finset.prod_eq_one (fun y _ => ?_)
        dsimp only [M]
        rw [if_pos ⟨fun h hne _ => hcond.1 h hne, fun i _ => hcond.2 i⟩]
      · rw [if_neg hcond]
        have hex : ∃ y ∈ supp, M y (fun j => b j.val) (fun p => a p.1.1 p.1.2) = 0 := by
          rw [not_and_or] at hcond
          rcases hcond with h1 | h2
          · push Not at h1
            rcases h1 with ⟨h, hne, hneq⟩
            refine ⟨u h, Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩, ?_⟩
            dsimp only [M]
            rw [if_neg (fun hm => hneq (hm.1 h hne rfl))]
          · push Not at h2
            rcases h2 with ⟨i, hneq⟩
            refine ⟨u ⟨.inLeaf i, 0⟩,
              Finset.mem_image.mpr ⟨⟨.inLeaf i, 0⟩, Finset.mem_univ _, rfl⟩, ?_⟩
            dsimp only [M]
            rw [if_neg (fun hm => hneq (hm.2 i rfl))]
        rcases hex with ⟨y, hy, hy0⟩
        exact Finset.prod_eq_zero hy hy0
    have hcanon_ok : ∀ a : (idx : Idx) → (k : Fin (F idx).numLegs) → Fin ((F idx).dim k),
        ((∏ idx : Idx, (F idx).entry (a idx)) *
          ∏ y ∈ supp, M y (fun j => b j.val) (fun p => a p.1.1 p.1.2) ≠ 0) →
        a = canonA ∧ TC.eval x = true := by
      intro a hne0
      have hM1 : (∏ y ∈ supp, M y (fun j => b j.val) (fun p => a p.1.1 p.1.2)) ≠ 0 :=
        right_ne_zero_of_mul hne0
      rw [hM_iff] at hM1
      by_cases hcond :
          (∀ h hne, (a (wireLeg h).1 (wireLeg h).2).val =
              (a (legOfNonIn h hne).1 (legOfNonIn h hne).2).val) ∧
          (∀ i, (a (wireLeg ⟨.inLeaf i, 0⟩).1 (wireLeg ⟨.inLeaf i, 0⟩).2).val = (b i).val)
      · have hprod1 : (∏ idx : Idx, (F idx).entry (a idx)) ≠ 0 := left_ne_zero_of_mul hne0
        have hidx_ne : ∀ idx : Idx, (F idx).entry (a idx) ≠ 0 :=
          fun idx h0 => hprod1 (Finset.prod_eq_zero (Finset.mem_univ idx) h0)
        let val : CircuitHalf TC → Fin 2 := fun h =>
          Fin.cast (hdim_F (wireLeg h).1 (wireLeg h).2) (a (wireLeg h).1 (wireLeg h).2)
        have hin_val : ∀ i : Fin n₀, val ⟨.inLeaf i, 0⟩ = b i :=
          fun i => Fin.ext (by simp [val, hcond.2 i])
        have hopp_val : ∀ h : CircuitHalf TC, val (circuitOpp TC h) = val h := by
          intro h
          have he := circuitHalfToEdgeEquiv_opp TC h
          let e := (eH h).1
          have hwire_ne := hidx_ne (.inr e)
          dsimp only [F, wireTensor] at hwire_ne
          have h01 : (a (.inr e) ⟨0, by simp [F, wireTensor]⟩).val =
              (a (.inr e) ⟨1, by simp [F, wireTensor]⟩).val := by
            by_contra hbad
            exact hwire_ne (if_neg (fun heq => hbad heq))
          have hval_e : ∀ h' : CircuitHalf TC, (eH h').1 = e →
              (val h').val = (a (.inr e) (Fin.cast (by simp [F, wireTensor])
                (if (eH h').2 then (1 : Fin 2) else 0))).val := by
            intro h' hh'
            dsimp only [val, wireLeg]
            simp only [Fin.val_cast]
            have hpair : ∀ (e₁ e₂ : Fin G.numEdges), e₁ = e₂ → ∀ (k : Fin 2),
                (a (.inr e₁) (Fin.cast (by simp [F, wireTensor]) k)).val =
                (a (.inr e₂) (Fin.cast (by simp [F, wireTensor]) k)).val := by
              rintro e₁ _ rfl k; rfl
            exact hpair (eH h').1 e hh' _
          change eH (circuitOpp TC h) = ((eH h).1, !(eH h).2) at he
          have he1 : (eH (circuitOpp TC h)).1 = e := by rw [he]
          have he2 : (eH (circuitOpp TC h)).2 = !(eH h).2 := by rw [he]
          apply Fin.ext
          rw [hval_e (circuitOpp TC h) he1, hval_e h rfl, he2]
          cases (eH h).2
          · exact h01.symm
          · exact h01
        have hfan_val : ∀ (w : Fin (n₀ + TC.numGates - 1))
            (j : Fin ((trimSlotUses TC w).length - 1)) (k : Fin 3),
            val ⟨.fan w j, Fin.cast (by simp [circuitIsThree]) k⟩ =
              val ⟨.fan w j, ⟨0, by simp [circuitIsThree]⟩⟩ := by
          intro w j k
          let h_k : CircuitHalf TC := ⟨.fan w j, Fin.cast (by simp [circuitIsThree]) k⟩
          let h_0 : CircuitHalf TC := ⟨.fan w j, ⟨0, by simp [circuitIsThree]⟩⟩
          have hne_k : ∀ i, h_k.1 ≠ .inLeaf i := fun i hc => by cases hc
          have hne_0 : ∀ i, h_0.1 ≠ .inLeaf i := fun i hc => by cases hc
          have hdiag_ne := hidx_ne (.inl (some ⟨.fan w j, rfl⟩))
          dsimp only [F, vertFactor, diagTensor] at hdiag_ne
          have hlegF : (F (.inl (some ⟨.fan w j, rfl⟩))).numLegs = 3 := rfl
          have h012 :
              a (.inl (some ⟨.fan w j, rfl⟩)) (Fin.cast hlegF.symm 0) =
              a (.inl (some ⟨.fan w j, rfl⟩)) (Fin.cast hlegF.symm 1) ∧
              a (.inl (some ⟨.fan w j, rfl⟩)) (Fin.cast hlegF.symm 1) =
              a (.inl (some ⟨.fan w j, rfl⟩)) (Fin.cast hlegF.symm 2) := by
            by_contra hbad
            refine hdiag_ne (if_neg (fun hsame => hbad ⟨?_, ?_⟩))
            · exact Fin.ext (congrArg Fin.val hsame.1)
            · exact Fin.ext (congrArg Fin.val hsame.2)
          have hd_eq : a (.inl (some ⟨.fan w j, rfl⟩)) (Fin.cast hlegF.symm k) =
              a (.inl (some ⟨.fan w j, rfl⟩)) (Fin.cast hlegF.symm 0) := by
            fin_cases k
            · rfl
            · exact h012.1.symm
            · exact h012.2.symm.trans h012.1.symm
          apply Fin.ext
          change (a (wireLeg h_k).1 (wireLeg h_k).2).val = (a (wireLeg h_0).1 (wireLeg h_0).2).val
          rw [hcond.1 h_k hne_k, hcond.1 h_0 hne_0]
          exact congrArg Fin.val hd_eq
        have hgate_val : ∀ i : Fin TC.numGates,
            let (a₀, b₀, c₀, d₀) := ttCoeffs (TC.gates i).tt
            ((val ⟨.gate i, ⟨2, by simp [circuitIsThree]⟩⟩).val : ZMod 2) =
              Walks.boolGateVal a₀ b₀ c₀ d₀
                ((val ⟨.gate i, ⟨0, by simp [circuitIsThree]⟩⟩).val : ZMod 2)
                ((val ⟨.gate i, ⟨1, by simp [circuitIsThree]⟩⟩).val : ZMod 2) := by
          intro i
          have hbg_ne := hidx_ne (.inl (some ⟨.gate i, rfl⟩))
          dsimp only [F, vertFactor, boolGatePlaced] at hbg_ne
          by_contra hbad
          refine hbg_ne (if_neg (fun hgood => hbad ?_))
          have hv : ∀ m : Fin 3,
              ((val ⟨.gate i, Fin.cast (by simp [circuitIsThree]) m⟩).val : ZMod 2) =
                ((a (.inl (some ⟨.gate i, rfl⟩))
                  (Fin.cast (by rfl : 3 = (F (.inl (some ⟨.gate i, rfl⟩))).numLegs) m)).val :
                  ZMod 2) := by
            intro m
            let hm : CircuitHalf TC := ⟨.gate i, Fin.cast (by simp [circuitIsThree]) m⟩
            apply congrArg (fun z : ℕ => (z : ZMod 2))
            change (a (wireLeg hm).1 (wireLeg hm).2).val = _
            rw [hcond.1 hm (fun _ hc => by cases hc)]
            rfl
          have hgood' :
              ((a (.inl (some ⟨.gate i, rfl⟩))
                (Fin.cast (by rfl : 3 = (F (.inl (some ⟨.gate i, rfl⟩))).numLegs) 2)).val :
                ZMod 2) =
              Walks.boolGateVal (ttCoeffs (TC.gates i).tt).1 (ttCoeffs (TC.gates i).tt).2.1
                (ttCoeffs (TC.gates i).tt).2.2.1 (ttCoeffs (TC.gates i).tt).2.2.2
                ((a (.inl (some ⟨.gate i, rfl⟩))
                  (Fin.cast (by rfl : 3 = (F (.inl (some ⟨.gate i, rfl⟩))).numLegs) 0)).val :
                  ZMod 2)
                ((a (.inl (some ⟨.gate i, rfl⟩))
                  (Fin.cast (by rfl : 3 = (F (.inl (some ⟨.gate i, rfl⟩))).numLegs) 1)).val :
                  ZMod 2) := hgood
          rw [← hv 0, ← hv 1, ← hv 2] at hgood'
          exact hgood'
        have huniq := circuitHalf_val_unique TC b val hin_val hopp_val hfan_val hgate_val
        have hpin_ne := hidx_ne (.inl none)
        dsimp only [F, vertFactor, unaryPin] at hpin_ne
        have hpin_eq : (a (.inl none) ⟨0, by simp [F, vertFactor, unaryPin]⟩).val = 1 := by
          by_contra hbad
          exact hpin_ne (if_neg (fun hm => hbad (congrArg Fin.val hm)))
        have hout_val : val ⟨.outLeaf, 0⟩ = 1 := by
          apply Fin.ext
          change (a (wireLeg ⟨.outLeaf, 0⟩).1 (wireLeg ⟨.outLeaf, 0⟩).2).val = 1
          rw [hcond.1 ⟨.outLeaf, 0⟩ (fun _ hc => by cases hc)]
          exact hpin_eq
        have heval_true : TC.eval x = true := by
          have hout := huniq ⟨.outLeaf, 0⟩
          rw [hout_val] at hout
          change (1 : Fin 2) = if TC.eval x then 1 else 0 at hout
          cases hx_eq : TC.eval x <;> simp [hx_eq] at hout
          rfl
        refine ⟨?_, heval_true⟩
        funext idx k
        apply Fin.ext
        rcases idx with v | e
        · rcases v with _ | ⟨v, hv⟩
          · have hk_lt : k.val < 1 := k.isLt
            have hk0 : k.val = 0 := Nat.lt_one_iff.mp hk_lt
            have h0 : k = ⟨0, by simp [F, vertFactor, unaryPin]⟩ := Fin.ext hk0
            subst h0
            have := hcond.1 ⟨.outLeaf, 0⟩ (fun _ hc => by cases hc)
            rw [← this]
            exact congrArg Fin.val (huniq ⟨.outLeaf, 0⟩)
          · cases v with
            | inLeaf _ | outLeaf => exact False.elim (by simp [circuitIsThree] at hv)
            | gate i =>
              have hleg : (F (.inl (some ⟨.gate i, hv⟩))).numLegs =
                  if circuitIsThree (.gate i) then 3 else 1 := by simp [hv]; rfl
              let h : CircuitHalf TC := ⟨.gate i, Fin.cast hleg k⟩
              have hc1 := hcond.1 h (fun _ hc => by cases hc)
              have hval_h := congrArg Fin.val (huniq h)
              change (a (wireLeg h).1 (wireLeg h).2).val = (canonVal h).val at hval_h
              rw [hc1] at hval_h
              change (a (.inl (some ⟨.gate i, hv⟩)) k).val = (canonVal h).val at hval_h
              refine hval_h.trans ?_
              have hca : (canonA (.inl (some ⟨.gate i, hv⟩)) k).val =
                  (canonVal ⟨.gate i, Fin.cast hleg k⟩).val := rfl
              rw [hca]
            | fan w j =>
              have hleg : (F (.inl (some ⟨.fan w j, hv⟩))).numLegs =
                  if circuitIsThree (.fan w j) then 3 else 1 := by simp [hv]; rfl
              let h : CircuitHalf TC := ⟨.fan w j, Fin.cast hleg k⟩
              have hc1 := hcond.1 h (fun _ hc => by cases hc)
              have hval_h := congrArg Fin.val (huniq h)
              change (a (wireLeg h).1 (wireLeg h).2).val = (canonVal h).val at hval_h
              rw [hc1] at hval_h
              change (a (.inl (some ⟨.fan w j, hv⟩)) k).val = (canonVal h).val at hval_h
              refine hval_h.trans ?_
              have hca : (canonA (.inl (some ⟨.fan w j, hv⟩)) k).val =
                  (canonVal ⟨.fan w j, Fin.cast hleg k⟩).val := rfl
              rw [hca]
        · have hk_lt : k.val < 2 := k.isLt
          have hk : k.val = 0 ∨ k.val = 1 := by omega
          rcases hk with hk0 | hk1
          · have hk_eq : k = ⟨0, by simp [F, wireTensor]⟩ := Fin.ext hk0
            subst hk_eq
            have hval0 := congrArg Fin.val (huniq (h0 e))
            have hh0 : eH (h0 e) = (e, false) := eH.apply_symm_apply (e, false)
            have heq0 : ∀ p : Fin G.numEdges × Bool, p = (e, false) →
                (a (Sum.inr p.1) (Fin.cast (by simp [F, wireTensor])
                  (if p.2 = true then (1 : Fin 2) else 0))).val =
                (a (Sum.inr e) ⟨0, by simp [F, wireTensor]⟩).val := by
              rintro ⟨e', b'⟩ hp; cases hp; rfl
            have ha0 := heq0 (eH (h0 e)) hh0
            have hval0' : (a (Sum.inr (eH (h0 e)).1) (Fin.cast (by simp [F, wireTensor])
                (if (eH (h0 e)).2 = true then (1 : Fin 2) else 0))).val =
                (canonVal (h0 e)).val := hval0
            rw [ha0] at hval0'
            exact hval0'.trans (by simp [canonA])
          · have hk_eq : k = ⟨1, by simp [F, wireTensor]⟩ := Fin.ext hk1
            subst hk_eq
            have hval1 := congrArg Fin.val (huniq (h1 e))
            have hh1 : eH (h1 e) = (e, true) := eH.apply_symm_apply (e, true)
            have heq1 : ∀ p : Fin G.numEdges × Bool, p = (e, true) →
                (a (Sum.inr p.1) (Fin.cast (by simp [F, wireTensor])
                  (if p.2 = true then (1 : Fin 2) else 0))).val =
                (a (Sum.inr e) ⟨1, by simp [F, wireTensor]⟩).val := by
              rintro ⟨e', b'⟩ hp; cases hp; rfl
            have ha1 := heq1 (eH (h1 e)) hh1
            have hval1' : (a (Sum.inr (eH (h1 e)).1) (Fin.cast (by simp [F, wireTensor])
                (if (eH (h1 e)).2 = true then (1 : Fin 2) else 0))).val =
                (canonVal (h1 e)).val := hval1
            rw [ha1] at hval1'
            exact hval1'.trans (by simp [canonA])
      · rw [if_neg hcond] at hM1; exact absurd rfl hM1
    have hcanon_val : ∀ hx_true : TC.eval x = true,
        (∏ idx : Idx, (F idx).entry (canonA idx)) *
          ∏ y ∈ supp, M y (fun j => b j.val) (fun p => canonA p.1.1 p.1.2) = 1 := by
      intro hx_true
      have hM_canon : (∏ y ∈ supp, M y (fun j => b j.val) (fun p => canonA p.1.1 p.1.2)) = 1 := by
        have hwire_c : ∀ h : CircuitHalf TC,
            (canonA (wireLeg h).1 (wireLeg h).2).val = (canonVal h).val := by
          intro h
          have hh : eH.symm ((eH h).1, (eH h).2) = h := eH.symm_apply_apply h
          dsimp only [wireLeg]
          cases hb : (eH h).2
          · simp only [Bool.false_eq_true, ↓reduceIte, canonA, Fin.val_cast]
            change (canonVal (h0 (eH h).1)).val = (canonVal h).val
            rw [show h0 (eH h).1 = h from by dsimp only [h0]; rw [← hb, hh]]
          · simp only [↓reduceIte, canonA, Fin.val_cast]
            change (canonVal (h1 (eH h).1)).val = (canonVal h).val
            rw [show h1 (eH h).1 = h from by dsimp only [h1]; rw [← hb, hh]]
        have hcond_c : (∀ h hne, (canonA (wireLeg h).1 (wireLeg h).2).val =
              (canonA (legOfNonIn h hne).1 (legOfNonIn h hne).2).val) ∧
            (∀ i, (canonA (wireLeg ⟨.inLeaf i, 0⟩).1
              (wireLeg ⟨.inLeaf i, 0⟩).2).val = (b i).val) := by
          refine ⟨fun h hne => ?_, fun i => ?_⟩
          · rw [hwire_c h]
            rcases h with ⟨v, k⟩
            cases v with
            | inLeaf i => exact False.elim (hne i rfl)
            | outLeaf =>
              have hk0 : k.val = 0 := by have := k.isLt; simp [circuitIsThree] at this; omega
              have h_eq : k = 0 := Fin.ext hk0
              subst h_eq; rfl
            | gate i => rfl
            | fan w j => rfl
          · rw [hwire_c ⟨.inLeaf i, 0⟩]
            have hev : TC.evalWire x (circuitHalfWire TC ⟨.inLeaf i, 0⟩) = x i := by
              change TC.evalWire x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ = x i
              conv_lhs => rw [TrimCircuit.evalWire]
              simp only [i.isLt, ↓reduceDIte]
            dsimp only [canonVal]; rw [hev]
            have hbi : (b i).val = 0 ∨ (b i).val = 1 := by
              have hlt : (b i).val < 2 := (b i).isLt
              omega
            rcases hbi with hbi0 | hbi1
            · have hl : (if x i = true then (1 : Fin 2) else 0).val = 0 := by
                rw [if_neg (by dsimp only [x]; rw [hbi0]; decide)]; rfl
              exact hl.trans hbi0.symm
            · have hl : (if x i = true then (1 : Fin 2) else 0).val = 1 := by
                rw [if_pos (by dsimp only [x]; rw [hbi1]; decide)]; rfl
              exact hl.trans hbi1.symm
        exact (hM_iff canonA).trans (if_pos hcond_c)
      have hP_canon : (∏ idx : Idx, (F idx).entry (canonA idx)) = 1 := by
        refine Finset.prod_eq_one (fun idx _ => ?_)
        rcases idx with v | e
        · rcases v with _ | ⟨v, hv⟩
          · dsimp only [F, vertFactor, unaryPin, canonA, canonVal]
            have hev : TC.evalWire x (circuitHalfWire TC ⟨.outLeaf, 0⟩) = TC.eval x := rfl
            rw [hev, hx_true]; rfl
          · cases v with
            | inLeaf _ | outLeaf => exact False.elim (by simp [circuitIsThree] at hv)
            | gate i =>
              let aGate : Fin 3 → Fin 2 := fun m =>
                if TC.evalWire x (circuitHalfWire TC ⟨.gate i, Fin.cast (by simp [hv]) m⟩) = true
                  then 1 else 0
              have hg_eq : (F (.inl (some ⟨.gate i, hv⟩))).entry
                    (canonA (.inl (some ⟨.gate i, hv⟩))) =
                  (boolGatePlaced
                    (u ⟨.gate i, ⟨0, by simp [circuitIsThree]⟩⟩)
                    (u ⟨.gate i, ⟨1, by simp [circuitIsThree]⟩⟩)
                    (u ⟨.gate i, ⟨2, by simp [circuitIsThree]⟩⟩)
                    (ttCoeffs (TC.gates i).tt).1 (ttCoeffs (TC.gates i).tt).2.1
                    (ttCoeffs (TC.gates i).tt).2.2.1 (ttCoeffs (TC.gates i).tt).2.2.2).entry
                    aGate := by
                have hval : ∀ m : Fin 3,
                    (canonA (.inl (some ⟨.gate i, hv⟩))
                      (Fin.cast (by rfl : 3 = (F (.inl (some ⟨.gate i, hv⟩))).numLegs) m)).val =
                      (aGate m).val := fun m => rfl
                change (if ((canonA (.inl (some ⟨.gate i, hv⟩))
                        (Fin.cast (by rfl : 3 = (F (.inl (some ⟨.gate i, hv⟩))).numLegs)
                          (2 : Fin 3))).val : ZMod 2) =
                      Walks.boolGateVal (ttCoeffs (TC.gates i).tt).1
                        (ttCoeffs (TC.gates i).tt).2.1 (ttCoeffs (TC.gates i).tt).2.2.1
                        (ttCoeffs (TC.gates i).tt).2.2.2
                        ((canonA (.inl (some ⟨.gate i, hv⟩))
                          (Fin.cast (by rfl : 3 = (F (.inl (some ⟨.gate i, hv⟩))).numLegs)
                            (0 : Fin 3))).val : ZMod 2)
                        ((canonA (.inl (some ⟨.gate i, hv⟩))
                          (Fin.cast (by rfl : 3 = (F (.inl (some ⟨.gate i, hv⟩))).numLegs)
                            (1 : Fin 3))).val : ZMod 2)
                    then 1 else 0) = _
                rw [hval 0, hval 1, hval 2]
                rfl
              rw [hg_eq]
              dsimp only [boolGatePlaced]
              refine if_pos ?_
              have hbz : ∀ b : Bool,
                  (((if b = true then (1 : Fin 2) else 0).val : ℕ) : ZMod 2) = boolToZ2 b :=
                fun b => by cases b <;> rfl
              have hc0 : circuitHalfWire TC ⟨.gate i, Fin.cast (by simp [hv]) (0 : Fin 3)⟩ =
                  ⟨(TC.gates i).in1.val, by have := (TC.gates i).in1.isLt; omega⟩ := rfl
              have hc1 : circuitHalfWire TC ⟨.gate i, Fin.cast (by simp [hv]) (1 : Fin 3)⟩ =
                  ⟨(TC.gates i).in2.val, by have := (TC.gates i).in2.isLt; omega⟩ := rfl
              have hc2 : circuitHalfWire TC ⟨.gate i, Fin.cast (by simp [hv]) (2 : Fin 3)⟩ =
                  ⟨n₀ + i.val, by have := i.isLt; omega⟩ := rfl
              dsimp only [aGate, ttCoeffs]
              rw [hc0, hc1, hc2, hbz, hbz, hbz, boolGateVal_ttCoeffs,
                ← TrimCircuit.evalWire_gate TC x i]
            | fan w j =>
              dsimp only [F, vertFactor, diagTensor, canonA, canonVal]
              rw [if_pos ⟨Fin.ext rfl, Fin.ext rfl⟩]
        · dsimp only [F, wireTensor, canonA, canonVal]
          have hwe : circuitHalfWire TC (h1 e) = circuitHalfWire TC (h0 e) := by
            have ho : eH (circuitOpp TC (h0 e)) = ((eH (h0 e)).1, !(eH (h0 e)).2) :=
              circuitHalfToEdgeEquiv_opp TC (h0 e)
            have he0 : eH (h0 e) = (e, false) := eH.apply_symm_apply (e, false)
            have he1 : eH (h1 e) = (e, true) := eH.apply_symm_apply (e, true)
            have heq : h1 e = circuitOpp TC (h0 e) := by
              apply eH.injective; rw [ho, he0, he1]; rfl
            rw [heq, circuitHalfWire_opp]
          rw [if_pos (by simp [hwe])]
      rw [hP_canon, hM_canon, mul_one]
    by_cases hx_true : TC.eval x = true
    · change (if TC.eval x = true then 1 else 0) = _
      rw [if_pos hx_true]
      symm
      rw [Finset.sum_eq_single canonA]
      · exact hcanon_val hx_true
      · intro a _ hne
        by_contra h0
        exact hne (hcanon_ok a h0).1
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · change (if TC.eval x = true then 1 else 0) = _
      rw [if_neg hx_true]
      symm
      refine Finset.sum_eq_zero (fun a _ => ?_)
      by_contra h0
      exact hx_true (hcanon_ok a h0).2
  have hprice := (T.price_localImage _ _ himg).trans_eq (price_finProdTensor T (F ∘ eIdx.symm))
  have hsum_F : (∑ i : Fin (Fintype.card Idx), T.price (F (eIdx.symm i))) =
      T.price (F (.inl none)) +
      (∑ v : V3, T.price (F (.inl (some v)))) +
      (∑ e : Fin G.numEdges, T.price (F (.inr e))) := by
    rw [Fintype.sum_equiv eIdx.symm _ (fun idx => T.price (F idx)) (fun _ => rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_option, add_assoc]
  dsimp only [Function.comp_def] at hprice
  rw [hsum_F] at hprice
  have hpin0 : T.price (F (.inl none)) = 0 := price_unaryPin T _ 1
  have hv3 : ∀ v : V3, T.price (F (.inl (some v))) ≤
      (1 / 2 : ℝ) * triPerim T
        (u ⟨v.1, ⟨0, by simp [v.2]⟩⟩)
        (u ⟨v.1, ⟨1, by simp [v.2]⟩⟩)
        (u ⟨v.1, ⟨2, by simp [v.2]⟩⟩) := by
    intro ⟨v, hv⟩
    cases v with
    | inLeaf _ | outLeaf => exact False.elim (by simp [circuitIsThree] at hv)
    | gate i => exact three_valent_gate_price_le_half_perim T _ _ _ _ _ _ _
    | fan w j => exact three_eq_price_le_half_perim T _ _ _
  have hwire : ∀ e : Fin G.numEdges, T.price (F (.inr e)) =
      @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist (u (h0 e)) (u (h1 e)) :=
    fun e => T.wire_dist (u (h0 e)) (u (h1 e))
  calc T.price T₂ ≤ _ := hprice
    _ ≤ 0 + (∑ v : V3, (1 / 2 : ℝ) * triPerim T
          (u ⟨v.1, ⟨0, by simp [v.2]⟩⟩)
          (u ⟨v.1, ⟨1, by simp [v.2]⟩⟩)
          (u ⟨v.1, ⟨2, by simp [v.2]⟩⟩)) +
        ∑ e : Fin G.numEdges,
          @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist (u (h0 e)) (u (h1 e)) := by
      rw [hpin0]
      refine add_le_add (add_le_add (le_refl 0) (Finset.sum_le_sum (fun v _ => hv3 v)))
        (le_of_eq (Finset.sum_congr rfl (fun e _ => hwire e)))
    _ = _ := by rw [zero_add]

lemma sum_triPerim_eq_deg4_l1 (G : CubicLeafGraph) (T : TestSpace)
    (y : Fin G.numEdges → T.Carrier) :
    let d := @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
    (∑ v : { v : Fin G.numVerts // G.isThree v = true },
      (1 / 2 : ℝ) * triPerim T
        (y (G.epEquiv.symm ⟨v.1, ⟨0, by simp [v.2]⟩⟩).1)
        (y (G.epEquiv.symm ⟨v.1, ⟨1, by simp [v.2]⟩⟩).1)
        (y (G.epEquiv.symm ⟨v.1, ⟨2, by simp [v.2]⟩⟩).1)) =
      ∑ e : Fin G.numEdges, ∑ e' : Fin G.numEdges,
        G.toDeg4Graph.kernel e e' * d (y e) (y e') := by
  intro d
  have hlhs : (∑ e : Fin G.numEdges, ∑ e' : Fin G.numEdges,
        G.toDeg4Graph.kernel e e' * d (y e) (y e')) =
      (1 / 4 : ℝ) * ∑ e : Fin G.numEdges, ∑ p : Bool × Bool,
        d (y e) (y (G.stepPair e p.1 p.2).1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    have hrow : (∑ e' : Fin G.numEdges,
        (G.toDeg4Graph.adjCount e e' : ℝ) * d (y e) (y e')) =
        ∑ p : Bool × Bool, d (y e) (y (G.stepPair e p.1 p.2).1) := by
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun p : Bool × Bool => (G.stepPair e p.1 p.2).1) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun e' _ => ?_)
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
      simp [CubicLeafGraph.toDeg4Graph]
    calc (∑ e' : Fin G.numEdges, G.toDeg4Graph.kernel e e' * d (y e) (y e'))
        = (1 / 4 : ℝ) * ∑ e' : Fin G.numEdges,
            (G.toDeg4Graph.adjCount e e' : ℝ) * d (y e) (y e') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun e' _ => ?_)
          simp only [Deg4Graph.kernel]; ring
      _ = (1 / 4 : ℝ) * ∑ p : Bool × Bool, d (y e) (y (G.stepPair e p.1 p.2).1) := by
          rw [hrow]
  rw [hlhs]
  have hswap : (∑ e : Fin G.numEdges, ∑ p : Bool × Bool, d (y e) (y (G.stepPair e p.1 p.2).1)) =
      ∑ v : Fin G.numVerts, ∑ k : Fin (if G.isThree v then 3 else 1), ∑ dir : Bool,
        d (y (G.epEquiv.symm ⟨v, k⟩).1) (y (G.epEquiv.symm (G.stepHalf dir ⟨v, k⟩)).1) := by
    have h0 : (∑ e : Fin G.numEdges, ∑ p : Bool × Bool,
          d (y e) (y (G.stepPair e p.1 p.2).1)) =
        ∑ x : Fin G.numEdges × Bool × Bool,
          d (y x.1) (y (G.stepPair x.1 x.2.1 x.2.2).1) :=
      (Fintype.sum_prod_type (fun x : Fin G.numEdges × Bool × Bool =>
        d (y x.1) (y (G.stepPair x.1 x.2.1 x.2.2).1))).symm
    have h1 : (∑ x : Fin G.numEdges × Bool × Bool,
        d (y x.1) (y (G.stepPair x.1 x.2.1 x.2.2).1)) =
        ∑ p : (Fin G.numEdges × Bool) × Bool,
          d (y p.1.1) (y (G.stepPair p.1.1 p.1.2 p.2).1) :=
      Fintype.sum_equiv (Equiv.prodAssoc _ _ _).symm _ _ (fun _ => rfl)
    rw [h0, h1, Fintype.sum_equiv (G.epEquiv.prodCongr (Equiv.refl Bool)) _
      (fun q : (Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1)) × Bool =>
        d (y (G.epEquiv.symm q.1).1) (y (G.epEquiv.symm (G.stepHalf q.2 q.1)).1))]
    · rw [Fintype.sum_prod_type, Fintype.sum_sigma]
    · intro ⟨⟨e, b⟩, dir⟩
      dsimp only [CubicLeafGraph.stepPair, Equiv.trans_apply, Equiv.prodCongr_apply,
        Equiv.refl_apply]
      have he1 : (G.epEquiv.symm (G.ep e b)).1 = e :=
        congrArg Prod.fst (G.epEquiv.symm_apply_apply (e, b))
      change d (y e) (y (G.epEquiv.symm (G.stepHalf dir (G.ep e b))).1) =
        d (y (G.epEquiv.symm (G.ep e b)).1)
          (y (G.epEquiv.symm (G.stepHalf dir (G.ep e b))).1)
      rw [he1]
  rw [hswap]
  have hsplit : (∑ v : Fin G.numVerts, ∑ k : Fin (if G.isThree v then 3 else 1), ∑ dir : Bool,
        d (y (G.epEquiv.symm ⟨v, k⟩).1) (y (G.epEquiv.symm (G.stepHalf dir ⟨v, k⟩)).1)) =
      ∑ v : { v : Fin G.numVerts // G.isThree v = true }, 2 * triPerim T
        (y (G.epEquiv.symm ⟨v.1, ⟨0, by simp [v.2]⟩⟩).1)
        (y (G.epEquiv.symm ⟨v.1, ⟨1, by simp [v.2]⟩⟩).1)
        (y (G.epEquiv.symm ⟨v.1, ⟨2, by simp [v.2]⟩⟩).1) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun v : Fin G.numVerts => G.isThree v = true)]
    have hzero : (∑ v : { v : Fin G.numVerts // ¬ G.isThree v = true },
        ∑ k : Fin (if G.isThree v.1 then 3 else 1), ∑ dir : Bool,
          d (y (G.epEquiv.symm ⟨v.1, k⟩).1) (y (G.epEquiv.symm (G.stepHalf dir ⟨v.1, k⟩)).1)) =
        0 := by
      refine Finset.sum_eq_zero (fun ⟨v, hv⟩ _ => Finset.sum_eq_zero (fun k _ =>
        Finset.sum_eq_zero (fun dir _ => ?_)))
      have h3 : G.isThree v = false := Bool.eq_false_iff.mpr hv
      have hs : G.stepHalf dir ⟨v, k⟩ = ⟨v, k⟩ := by
        dsimp only [CubicLeafGraph.stepHalf]
        rw [dif_neg (by simp [h3])]
      rw [hs]
      exact @dist_self _ T.cat0.toPseudoMetricSpace _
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
        d (y (G.epEquiv.symm ⟨v, k⟩).1) (y (G.epEquiv.symm (G.stepHalf dir ⟨v, k⟩)).1)) =
        ∑ k : Fin 3, ∑ dir : Bool,
          d (y (G.epEquiv.symm ⟨v, Fin.cast (by simp [hv]) k⟩).1)
            (y (G.epEquiv.symm (G.stepHalf dir ⟨v, Fin.cast (by simp [hv]) k⟩)).1) := by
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
    change (d (y e0) (y e2) + d (y e0) (y e1)) +
        (d (y e1) (y e0) + d (y e1) (y e2)) +
        (d (y e2) (y e1) + d (y e2) (y e0)) =
      2 * triPerim T (y e0) (y e1) (y e2)
    have d10 : d (y e1) (y e0) = d (y e0) (y e1) := @dist_comm _ T.cat0.toPseudoMetricSpace _ _
    have d20 : d (y e2) (y e0) = d (y e0) (y e2) := @dist_comm _ T.cat0.toPseudoMetricSpace _ _
    have d21 : d (y e2) (y e1) = d (y e1) (y e2) := @dist_comm _ T.cat0.toPseudoMetricSpace _ _
    dsimp only [triPerim, d]
    linarith [d10, d20, d21]
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => by ring)

lemma deg4_l1_le_numVerts_mul_sqrt_energy {M : ℕ} (G : Deg4Graph M) (T : TestSpace)
    (y : Fin M → T.Carrier) :
    let d := @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
    ∑ i : Fin M, ∑ j : Fin M, G.kernel i j * d (y i) (y j) ≤
      (M : ℝ) * Real.sqrt (G.energy T y) := by
  intro d
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hKnn : ∀ i j : Fin M, 0 ≤ G.kernel i j := by
    intro i j; unfold Deg4Graph.kernel; positivity
  have hsumK : (∑ i : Fin M, ∑ j : Fin M, G.kernel i j) = M := by
    have hrow : ∀ i : Fin M, (∑ j : Fin M, G.kernel i j) = 1 := by
      intro i
      unfold Deg4Graph.kernel
      rw [← Finset.sum_div]
      have h4 : (∑ j : Fin M, (G.adjCount i j : ℝ)) = 4 := by
        exact_mod_cast G.row_sum_four i
      rw [h4, div_self (by norm_num)]
    simp [hrow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M × Fin M))
    (fun p => Real.sqrt (G.kernel p.1 p.2))
    (fun p => Real.sqrt (G.kernel p.1 p.2) * d (y p.1) (y p.2))
  have hL : (∑ p : Fin M × Fin M, Real.sqrt (G.kernel p.1 p.2) *
        (Real.sqrt (G.kernel p.1 p.2) * d (y p.1) (y p.2))) =
      ∑ i : Fin M, ∑ j : Fin M, G.kernel i j * d (y i) (y j) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [← mul_assoc, Real.mul_self_sqrt (hKnn i j)]
  have hR1 : (∑ p : Fin M × Fin M, Real.sqrt (G.kernel p.1 p.2) ^ 2) = M := by
    rw [Fintype.sum_prod_type, ← hsumK]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    exact Real.sq_sqrt (hKnn i j)
  have hR2 : (∑ p : Fin M × Fin M,
        (Real.sqrt (G.kernel p.1 p.2) * d (y p.1) (y p.2)) ^ 2) =
      (M : ℝ) * G.energy T y := by
    rw [Fintype.sum_prod_type]
    have hE : G.energy T y =
        (∑ i : Fin M, ∑ j : Fin M, G.kernel i j * d (y i) (y j) ^ 2) / (M : ℝ) := by
      simp [Deg4Graph.energy, hM.ne', d]
    rw [hE, mul_div_cancel₀ _ hMpos.ne']
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [mul_pow, Real.sq_sqrt (hKnn i j)]
  rw [hL, hR1, hR2] at hcs
  have hEnn : 0 ≤ G.energy T y := by
    simp only [Deg4Graph.energy, hM.ne', ↓reduceIte]
    exact div_nonneg (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (hKnn i j) (sq_nonneg _)))) hMpos.le
  have hnonneg : 0 ≤ (M : ℝ) * Real.sqrt (G.energy T y) := by positivity
  have hsum_nn : 0 ≤ ∑ i : Fin M, ∑ j : Fin M, G.kernel i j * d (y i) (y j) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (hKnn i j) (@dist_nonneg _ T.cat0.toPseudoMetricSpace _ _)))
  have hsq : ((M : ℝ) * Real.sqrt (G.energy T y)) ^ 2 = (M : ℝ) * ((M : ℝ) * G.energy T y) := by
    rw [mul_pow, Real.sq_sqrt hEnn]; ring
  rw [← Real.sqrt_sq hsum_nn, ← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt (hcs.trans_eq hsq.symm)

lemma circuitTensor_price_le_deg4_energy {n₀ : ℕ} (TC : TrimCircuit n₀)
    (hx : ∃ x, TC.eval x = true) (T : TestSpace)
    (y : Fin (circuitFactorGraph TC).numEdges → T.Carrier) :
    T.price (circuitTensor TC hx
        (fun i => y (circuitHalfToEdgeEquiv TC ⟨.inLeaf i, 0⟩).1)) ≤
      ((circuitFactorGraph TC).numEdges : ℝ) *
        Real.sqrt ((circuitFactorGraph TC).toDeg4Graph.energy T y) := by
  let G := circuitFactorGraph TC
  let eH := circuitHalfToEdgeEquiv TC
  let u : CircuitHalf TC → T.Carrier := fun h => y (eH h).1
  have h1 := circuitTensor_price_le_half_sum TC hx T u
  have hzero : (∑ e : Fin G.numEdges,
      @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
        (u (eH.symm (e, false))) (u (eH.symm (e, true)))) = 0 := by
    refine Finset.sum_eq_zero (fun e _ => ?_)
    have hf : (eH (eH.symm (e, false))).1 = e := by rw [eH.apply_symm_apply]
    have ht : (eH (eH.symm (e, true))).1 = e := by rw [eH.apply_symm_apply]
    simp only [u, hf, ht, dist_self]
  rw [hzero, add_zero] at h1
  let eV := Fintype.equivFin (CircuitVert TC)
  have his3 : ∀ v : CircuitVert TC, G.isThree (eV v) = circuitIsThree v := fun v =>
    congrArg circuitIsThree (eV.symm_apply_apply v)
  let V3 := { v : CircuitVert TC // circuitIsThree v = true }
  let V3' := { v : Fin G.numVerts // G.isThree v = true }
  let eV3 : V3 ≃ V3' :=
    { toFun := fun v => ⟨eV v.1, by rw [his3]; exact v.2⟩
      invFun := fun v => ⟨eV.symm v.1, by
        have h := v.2
        rw [← eV.apply_symm_apply v.1, his3] at h
        exact h⟩
      left_inv := fun v => Subtype.ext (eV.symm_apply_apply v.1)
      right_inv := fun v => Subtype.ext (eV.apply_symm_apply v.1) }
  have heq_sum : (∑ v : V3, (1 / 2 : ℝ) * triPerim T
        (u ⟨v.1, ⟨0, by simp [v.2]⟩⟩)
        (u ⟨v.1, ⟨1, by simp [v.2]⟩⟩)
        (u ⟨v.1, ⟨2, by simp [v.2]⟩⟩)) =
      ∑ v : V3', (1 / 2 : ℝ) * triPerim T
        (y (G.epEquiv.symm ⟨v.1, ⟨0, by simp [v.2]⟩⟩).1)
        (y (G.epEquiv.symm ⟨v.1, ⟨1, by simp [v.2]⟩⟩).1)
        (y (G.epEquiv.symm ⟨v.1, ⟨2, by simp [v.2]⟩⟩).1) := by
    refine Fintype.sum_equiv eV3 _ _ (fun ⟨v, hv⟩ => ?_)
    have he_k : ∀ (k : ℕ) (hk : k < 3),
        (eH ⟨v, ⟨k, by simp [hv, hk]⟩⟩).1 =
          (G.epEquiv.symm ⟨(eV3 ⟨v, hv⟩).1, ⟨k, by simp [(eV3 ⟨v, hv⟩).2, hk]⟩⟩).1 := by
      intro k hk
      dsimp only [eH, circuitHalfToEdgeEquiv, Equiv.trans_apply, eV3]
      exact congrArg (fun p => (G.epEquiv.symm p).1)
        (sigma_fin_ext (d := fun u : Fin G.numVerts => if G.isThree u = true then 3 else 1)
          rfl rfl)
    dsimp only [u]
    rw [he_k 0 (by decide), he_k 1 (by decide), he_k 2 (by decide)]
  rw [heq_sum, sum_triPerim_eq_deg4_l1 G T y] at h1
  exact h1.trans (deg4_l1_le_numVerts_mul_sqrt_energy G.toDeg4Graph T y)

/-! ## Part 2: Bank Chain Attachment, `[A, 4A]` Tree Partition, Degree-32 Balancing Expander,
and Edge-Site Poincaré Inequality (`walks.md` §2) -/

/-- Generic degree-sum / edge-count identity for any `CubicLeafGraph`:
`2 * G.numEdges = ∑ v, if G.isThree v then 3 else 1`. -/
lemma cubicLeafGraph_two_mul_edges (G : CubicLeafGraph) :
    2 * G.numEdges = ∑ v : Fin G.numVerts, if G.isThree v then 3 else 1 := by
  have h1 : Fintype.card (Fin G.numEdges × Bool) =
      Fintype.card (Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1)) :=
    Fintype.card_of_bijective G.ep_bij
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm, Fintype.card_sigma] at h1
  simpa only [Fintype.card_fin] using h1

lemma cubicLeafGraph_numEdges_le (G : CubicLeafGraph) :
    2 * G.numEdges ≤ 3 * G.numVerts := by
  rw [cubicLeafGraph_two_mul_edges]
  calc ∑ v : Fin G.numVerts, (if G.isThree v then 3 else 1)
      ≤ ∑ _v : Fin G.numVerts, 3 :=
          Finset.sum_le_sum (fun v _ => by cases h : G.isThree v <;> simp)
    _ = 3 * G.numVerts := by simp [mul_comm]

/-! ### Part 2A: Bank-Chain Attachment (`G₀ → G₁`) -/

/-- Vertices of the bank-chain graph `G₁`: original circuit vertices plus two 1-valent
chain endcaps (`capStart = 0`, `capEnd = 1`). -/
abbrev ChainVert {n₀ : ℕ} (TC : TrimCircuit n₀) : Type :=
  CircuitVert TC ⊕ Fin 2

/-- Three-valence predicate on `ChainVert TC`: original 3-valent vertices plus the first
`N` input leaves `inLeaf i` (`i < N`), while remaining `inLeaf`s and the two caps are 1-valent. -/
def chainIsThree {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) : ChainVert TC → Bool
  | .inl (.inLeaf i) => decide (i.val < N)
  | .inl v => circuitIsThree v
  | .inr _ => false

abbrev ChainHalf {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) : Type :=
  Σ v : ChainVert TC, Fin (if chainIsThree TC N v then 3 else 1)

def isLiftedHalf {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) : ChainHalf TC N → Bool
  | ⟨.inl (.inLeaf _), k⟩ => decide (k.val = 0)
  | ⟨.inl _, _⟩ => true
  | ⟨.inr _, _⟩ => false

def liftCircuitHalfEquiv {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) :
    CircuitHalf TC ≃ { h : ChainHalf TC N // isLiftedHalf TC N h = true } where
  toFun
    | ⟨.inLeaf i, _⟩ =>
      ⟨⟨.inl (.inLeaf i), ⟨0, by dsimp [chainIsThree]; by_cases h : i.val < N <;> simp [h]⟩⟩,
        by simp [isLiftedHalf]⟩
    | ⟨.outLeaf, _⟩ => ⟨⟨.inl .outLeaf, 0⟩, by simp [isLiftedHalf]⟩
    | ⟨.gate i, k⟩ => ⟨⟨.inl (.gate i), Fin.cast (by simp [chainIsThree, circuitIsThree]) k⟩,
        by simp [isLiftedHalf]⟩
    | ⟨.fan w j, k⟩ => ⟨⟨.inl (.fan w j), Fin.cast (by simp [chainIsThree, circuitIsThree]) k⟩,
        by simp [isLiftedHalf]⟩
  invFun
    | ⟨⟨.inl (.inLeaf i), _⟩, _⟩ => ⟨.inLeaf i, 0⟩
    | ⟨⟨.inl .outLeaf, _⟩, _⟩ => ⟨.outLeaf, 0⟩
    | ⟨⟨.inl (.gate i), k⟩, _⟩ =>
      ⟨.gate i, Fin.cast (by simp [chainIsThree, circuitIsThree]) k⟩
    | ⟨⟨.inl (.fan w j), k⟩, _⟩ =>
      ⟨.fan w j, Fin.cast (by simp [chainIsThree, circuitIsThree]) k⟩
    | ⟨⟨.inr _, _⟩, hl⟩ => False.elim (by simp [isLiftedHalf] at hl)
  left_inv h := by
    rcases h with ⟨v, k⟩
    cases v with
    | inLeaf i =>
      have hk0 : k.val = 0 := by have := k.isLt; simp [circuitIsThree] at this; omega
      exact circuitHalf_ext rfl hk0.symm
    | outLeaf =>
      have hk0 : k.val = 0 := by have := k.isLt; simp [circuitIsThree] at this; omega
      exact circuitHalf_ext rfl hk0.symm
    | gate i =>
      exact sigma_fin_ext (d := fun u : CircuitVert TC => if circuitIsThree u then 3 else 1) rfl rfl
    | fan w j =>
      exact sigma_fin_ext (d := fun u : CircuitVert TC => if circuitIsThree u then 3 else 1) rfl rfl
  right_inv h := by
    rcases h with ⟨⟨v, k⟩, hl⟩
    cases v with
    | inl cv =>
      cases cv with
      | inLeaf i =>
        simp only [isLiftedHalf, decide_eq_true_eq] at hl
        exact Subtype.ext (sigma_fin_ext
          (d := fun u : ChainVert TC => if chainIsThree TC N u then 3 else 1) rfl hl.symm)
      | outLeaf =>
        have hk0 : k.val = 0 := by
          have := k.isLt; simp [chainIsThree, circuitIsThree] at this; omega
        exact Subtype.ext (sigma_fin_ext
          (d := fun u : ChainVert TC => if chainIsThree TC N u then 3 else 1) rfl hk0.symm)
      | gate i =>
        exact Subtype.ext (sigma_fin_ext
          (d := fun u : ChainVert TC => if chainIsThree TC N u then 3 else 1) rfl rfl)
      | fan w j =>
        exact Subtype.ext (sigma_fin_ext
          (d := fun u : ChainVert TC => if chainIsThree TC N u then 3 else 1) rfl rfl)
    | inr _ => exact False.elim (by simp [isLiftedHalf] at hl)

/-- Fixed-point-free involution on `ChainHalf TC N` attaching a chain across `inLeaf 0 .. N-1`. -/
def chainOpp {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (hN2 : 2 ≤ N) :
    ChainHalf TC N → ChainHalf TC N := fun h =>
  if hl : isLiftedHalf TC N h = true then
    (liftCircuitHalfEquiv TC N (circuitOpp TC ((liftCircuitHalfEquiv TC N).symm ⟨h, hl⟩))).1
  else
    match h with
    | ⟨.inl (.inLeaf i), k⟩ =>
      if hi : i.val < N then
        if hk1 : k.val = 1 then
          if hi0 : i.val = 0 then ⟨.inr 0, 0⟩
          else ⟨.inl (.inLeaf ⟨i.val - 1, by omega⟩), ⟨2, by
            simp [chainIsThree, show i.val - 1 < N by omega]⟩⟩
        else
          if hiN : i.val + 1 < N then
            ⟨.inl (.inLeaf ⟨i.val + 1, by omega⟩), ⟨1, by
              simp [chainIsThree, hiN]⟩⟩
          else ⟨.inr 1, 0⟩
      else False.elim (by
        have hlt := k.isLt
        simp only [chainIsThree, hi, decide_false, Bool.false_eq_true, ↓reduceIte] at hlt
        simp only [isLiftedHalf, decide_eq_true_eq] at hl
        omega)
    | ⟨.inr b, _⟩ =>
      if hb : b = 0 then
        ⟨.inl (.inLeaf ⟨0, by omega⟩), ⟨1, by
          simp [chainIsThree, show 0 < N by omega]⟩⟩
      else
        ⟨.inl (.inLeaf ⟨N - 1, by omega⟩), ⟨2, by
          simp [chainIsThree, show N - 1 < N by omega]⟩⟩
    | ⟨.inl .outLeaf, _⟩ | ⟨.inl (.gate _), _⟩ | ⟨.inl (.fan _ _), _⟩ =>
      False.elim (by simp [isLiftedHalf] at hl)

lemma chainOpp_invol {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (hN2 : 2 ≤ N) :
    Function.Involutive (chainOpp TC N hN hN2) := by
  intro h
  by_cases hl : isLiftedHalf TC N h = true
  · have h1 := (liftCircuitHalfEquiv TC N (circuitOpp TC
        ((liftCircuitHalfEquiv TC N).symm ⟨h, hl⟩))).2
    dsimp only [chainOpp]
    rw [dif_pos hl, dif_pos h1]
    have hsym := (liftCircuitHalfEquiv TC N).symm_apply_apply
      (circuitOpp TC ((liftCircuitHalfEquiv TC N).symm ⟨h, hl⟩))
    rw [hsym, circuitOpp_invol TC]
    exact congrArg Subtype.val ((liftCircuitHalfEquiv TC N).apply_symm_apply ⟨h, hl⟩)
  · rcases h with ⟨v, k⟩
    cases v with
    | inl cv =>
      cases cv with
      | inLeaf i =>
        have hi : i.val < N := by
          by_contra hnot
          have hlt := k.isLt
          simp only [chainIsThree, hnot, decide_false, Bool.false_eq_true, ↓reduceIte] at hlt
          simp only [isLiftedHalf, decide_eq_true_eq] at hl
          omega
        have hk3 : k.val < 3 := by
          have hlt := k.isLt
          simp only [chainIsThree, hi, decide_true, ↓reduceIte] at hlt
          exact hlt
        have hk0 : k.val ≠ 0 := by simpa [isLiftedHalf] using hl
        dsimp only [chainOpp]
        rw [dif_neg hl]
        rw [dif_pos hi]
        by_cases hk1 : k.val = 1
        · rw [dif_pos hk1]
          by_cases hi0 : i.val = 0
          · rw [dif_pos hi0]
            dsimp only [chainOpp]
            rw [dif_neg (by simp [isLiftedHalf]), dif_pos rfl]
            exact sigma_fin_ext (d := fun u : ChainVert TC => if chainIsThree TC N u then 3 else 1)
              (congrArg (Sum.inl ∘ CircuitVert.inLeaf) (Fin.ext (by simp [hi0]))) (by simp [hk1])
          · rw [dif_neg hi0]
            dsimp only [chainOpp]
            rw [dif_neg (by simp [isLiftedHalf]), dif_pos (show i.val - 1 < N by omega),
              dif_neg (by decide), dif_pos (show (i.val - 1) + 1 < N by omega)]
            exact sigma_fin_ext (d := fun u : ChainVert TC => if chainIsThree TC N u then 3 else 1)
              (congrArg (Sum.inl ∘ CircuitVert.inLeaf) (Fin.ext (by dsimp only; omega)))
              (by simp [hk1])
        · have hk2 : k.val = 2 := by omega
          rw [dif_neg hk1]
          by_cases hiN : i.val + 1 < N
          · rw [dif_pos hiN]
            dsimp only [chainOpp]
            rw [dif_neg (by simp [isLiftedHalf]), dif_pos hiN, dif_pos rfl, dif_neg (by simp)]
            exact sigma_fin_ext (d := fun u : ChainVert TC => if chainIsThree TC N u then 3 else 1)
              (congrArg (Sum.inl ∘ CircuitVert.inLeaf) (Fin.ext (by dsimp only; omega)))
              (by simp [hk2])
          · rw [dif_neg hiN]
            dsimp only [chainOpp]
            rw [dif_neg (by simp [isLiftedHalf]), dif_neg (by decide)]
            exact sigma_fin_ext (d := fun u : ChainVert TC => if chainIsThree TC N u then 3 else 1)
              (congrArg (Sum.inl ∘ CircuitVert.inLeaf) (Fin.ext (by dsimp only; omega)))
              (by simp [hk2])
      | outLeaf | gate _ | fan _ _ => exact False.elim (hl (by simp [isLiftedHalf]))
    | inr b =>
      have hk0 : k.val = 0 := by
        have := k.isLt; simp [chainIsThree] at this; omega
      fin_cases b
      · have hb0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
        dsimp only [chainOpp]
        rw [dif_neg hl, dif_pos hb0]
        dsimp only [chainOpp]
        rw [dif_neg (by simp [isLiftedHalf]), dif_pos (by omega), dif_pos rfl, dif_pos rfl]
        exact sigma_fin_ext (d := fun u : ChainVert TC => if chainIsThree TC N u then 3 else 1)
          rfl hk0.symm
      · have hb1 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
        dsimp only [chainOpp]
        rw [dif_neg hl, dif_neg hb1]
        dsimp only [chainOpp]
        rw [dif_neg (by simp [isLiftedHalf]), dif_pos (by omega), dif_neg (by decide),
          dif_neg (by omega)]
        exact sigma_fin_ext (d := fun u : ChainVert TC => if chainIsThree TC N u then 3 else 1)
          rfl hk0.symm

lemma chainOpp_ne {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ) (hN : N ≤ n₀) (hN2 : 2 ≤ N)
    (h : ChainHalf TC N) : chainOpp TC N hN hN2 h ≠ h := by
  by_cases hl : isLiftedHalf TC N h = true
  · dsimp only [chainOpp]
    rw [dif_pos hl]
    intro heq
    have hsub : liftCircuitHalfEquiv TC N (circuitOpp TC
        ((liftCircuitHalfEquiv TC N).symm ⟨h, hl⟩)) =
        liftCircuitHalfEquiv TC N ((liftCircuitHalfEquiv TC N).symm ⟨h, hl⟩) :=
      (Subtype.ext heq).trans ((liftCircuitHalfEquiv TC N).apply_symm_apply ⟨h, hl⟩).symm
    exact circuitOpp_ne TC _ ((liftCircuitHalfEquiv TC N).injective hsub)
  · rcases h with ⟨v, k⟩
    cases v with
    | inl cv =>
      cases cv with
      | inLeaf i =>
        have hi : i.val < N := by
          by_contra hnot
          have hlt := k.isLt
          simp only [chainIsThree, hnot, decide_false, Bool.false_eq_true, ↓reduceIte] at hlt
          simp only [isLiftedHalf, decide_eq_true_eq] at hl
          omega
        dsimp only [chainOpp]
        rw [dif_neg hl]
        rw [dif_pos hi]
        by_cases hk1 : k.val = 1
        · rw [dif_pos hk1]
          by_cases hi0 : i.val = 0
          · rw [dif_pos hi0]; intro h; cases h
          · rw [dif_neg hi0]; intro h
            have h1 := congrArg (fun (x : ChainHalf TC N) => match x.1 with
              | .inl (.inLeaf j) => j.val | _ => 0) h
            change i.val - 1 = i.val at h1
            omega
        · rw [dif_neg hk1]
          by_cases hiN : i.val + 1 < N
          · rw [dif_pos hiN]; intro h
            have h1 := congrArg (fun (x : ChainHalf TC N) => match x.1 with
              | .inl (.inLeaf j) => j.val | _ => 0) h
            change i.val + 1 = i.val at h1
            omega
          · rw [dif_neg hiN]; intro h; cases h
      | outLeaf | gate _ | fan _ _ => exact False.elim (hl (by simp [isLiftedHalf]))
    | inr b =>
      dsimp only [chainOpp]
      rw [dif_neg hl]
      by_cases hb : b = 0 <;> simp [hb]

/-- Bank-chain cubic+leaf graph `G₁` over `ChainVert TC N`. -/
noncomputable def chainFactorGraph {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ)
    (hN : N ≤ n₀) (hN2 : 2 ≤ N) : CubicLeafGraph :=
  CubicLeafGraph.ofInvolution (chainIsThree TC N) (chainOpp TC N hN hN2)
    (chainOpp_invol TC N hN hN2) (chainOpp_ne TC N hN hN2)
    (by
      intro S hSne hSuniv
      let S0 : Finset (CircuitVert TC) := Finset.univ.filter (fun v => .inl v ∈ S)
      by_cases h0e : S0.Nonempty ∧ S0 ≠ Finset.univ
      · rcases circuitOpp_conn TC S0 h0e.1 h0e.2 with ⟨h, hhS, hnoS⟩
        let hc := (liftCircuitHalfEquiv TC N h).1
        have hcs : hc.1 ∈ S := by
          have : ∃ v, hc.1 = .inl v ∧ v ∈ S0 := by
            rcases h with ⟨v, k⟩
            cases v <;> exact ⟨_, rfl, hhS⟩
          rcases this with ⟨v, hv, hvs⟩
          rw [hv]
          exact (Finset.mem_filter.mp hvs).2
        have hco : (chainOpp TC N hN hN2 hc).1 ∉ S := by
          dsimp only [chainOpp]
          rw [dif_pos (liftCircuitHalfEquiv TC N h).2]
          have hsym := (liftCircuitHalfEquiv TC N).symm_apply_apply h
          rw [hsym]
          have heq_v : ∀ h' : CircuitHalf TC,
              ((liftCircuitHalfEquiv TC N h').1).1 = .inl h'.1 := fun h' => by
            rcases h' with ⟨v', _⟩; cases v' <;> rfl
          rw [heq_v]
          intro hm
          exact hnoS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        exact ⟨hc, hcs, hco⟩
      · have h0all : S0 = ∅ ∨ S0 = Finset.univ := by
          by_cases he : S0.Nonempty
          · right; push Not at h0e; exact h0e he
          · left; exact Finset.not_nonempty_iff_eq_empty.mp he
        rcases h0all with hEmpty | hAll
        · have hm0 : ∀ v : CircuitVert TC, .inl v ∉ S := fun v hv => by
            have : v ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
            rw [hEmpty] at this; exact Finset.notMem_empty v this
          rcases hSne with ⟨x, hx⟩
          cases x with
          | inl v => exact False.elim (hm0 v hx)
          | inr b =>
            refine ⟨⟨.inr b, 0⟩, hx, ?_⟩
            dsimp only [chainOpp]
            rw [dif_neg (by simp [isLiftedHalf])]
            by_cases hb : b = 0
            · rw [dif_pos hb]; exact hm0 _
            · rw [dif_neg hb]; exact hm0 _
        · have hmAll : ∀ v : CircuitVert TC, .inl v ∈ S := fun v => by
            have : v ∈ S0 := by rw [hAll]; exact Finset.mem_univ _
            exact (Finset.mem_filter.mp this).2
          have hex : ∃ b : Fin 2, .inr b ∉ S := by
            by_contra hall
            push Not at hall
            apply hSuniv
            rw [Finset.eq_univ_iff_forall]
            intro x
            cases x with
            | inl v => exact hmAll v
            | inr b => exact hall b
          rcases hex with ⟨b, hb⟩
          let h_src := chainOpp TC N hN hN2 ⟨.inr b, 0⟩
          have h_in : h_src.1 ∈ S := by
            dsimp only [h_src, chainOpp]
            rw [dif_neg (by simp [isLiftedHalf])]
            by_cases hb0 : b = 0 <;> simp [hb0, hmAll]
          refine ⟨h_src, h_in, ?_⟩
          have h_inv := chainOpp_invol TC N hN hN2 ⟨.inr b, 0⟩
          change (chainOpp TC N hN hN2 h_src).1 ∉ S
          rw [h_inv]
          exact hb)
    ⟨.inl (.gate ⟨0, TC.hg⟩), rfl⟩

lemma chainFactorGraph_numVerts {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ)
    (hN : N ≤ n₀) (hN2 : 2 ≤ N) :
    (chainFactorGraph TC N hN hN2).numVerts = 2 * TC.numGates + 4 := by
  dsimp only [chainFactorGraph, CubicLeafGraph.ofInvolution]
  rw [Fintype.card_sum, Fintype.card_fin, card_circuitVert]

lemma chainFactorGraph_numEdges_le {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ)
    (hN : N ≤ n₀) (hN2 : 2 ≤ N) :
    (chainFactorGraph TC N hN hN2).numEdges ≤ 3 * TC.numGates + 6 := by
  have h2 := cubicLeafGraph_numEdges_le (chainFactorGraph TC N hN hN2)
  rw [chainFactorGraph_numVerts] at h2
  omega

/-- Half-edge to `(edge, endpoint)` equivalence for `chainFactorGraph TC N hN hN2`. -/
noncomputable def chainHalfToEdgeEquiv {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ)
    (hN : N ≤ n₀) (hN2 : 2 ≤ N) :
    ChainHalf TC N ≃ Fin (chainFactorGraph TC N hN hN2).numEdges × Bool :=
  let G := chainFactorGraph TC N hN hN2
  let vMap : ChainHalf TC N ≃
      Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1) :=
    { toFun := fun h =>
        ⟨Fintype.equivFin (ChainVert TC) h.1, Fin.cast
          (congrArg (fun u => if chainIsThree TC N u = true then 3 else 1)
            ((Fintype.equivFin (ChainVert TC)).symm_apply_apply h.1).symm) h.2⟩
      invFun := fun p => ⟨(Fintype.equivFin (ChainVert TC)).symm p.1, p.2⟩
      left_inv := fun h =>
        sigma_fin_ext (d := fun u => if chainIsThree TC N u = true then 3 else 1)
          ((Fintype.equivFin (ChainVert TC)).symm_apply_apply h.1) rfl
      right_inv := fun p =>
        sigma_fin_ext (d := fun u => if G.isThree u = true then 3 else 1)
          ((Fintype.equivFin (ChainVert TC)).apply_symm_apply p.1) rfl }
  vMap.trans G.epEquiv.symm

lemma chainHalfToEdgeEquiv_opp {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ)
    (hN : N ≤ n₀) (hN2 : 2 ≤ N) (h : ChainHalf TC N) :
    chainHalfToEdgeEquiv TC N hN hN2 (chainOpp TC N hN hN2 h) =
      ((chainHalfToEdgeEquiv TC N hN hN2 h).1, !(chainHalfToEdgeEquiv TC N hN hN2 h).2) := by
  let e := (chainHalfToEdgeEquiv TC N hN hN2 h).1
  have hsym : ∀ b : Bool,
      chainHalfToEdgeEquiv TC N hN hN2 ((chainHalfToEdgeEquiv TC N hN hN2).symm (e, b)) =
        (e, b) :=
    fun b => (chainHalfToEdgeEquiv TC N hN hN2).apply_symm_apply (e, b)
  have hopp_e : (chainHalfToEdgeEquiv TC N hN hN2).symm (e, true) =
      chainOpp TC N hN hN2 ((chainHalfToEdgeEquiv TC N hN hN2).symm (e, false)) := by
    have hraw := CubicLeafGraph.ofInvEquiv_symm_true (chainIsThree TC N) (chainOpp TC N hN hN2)
      (chainOpp_invol TC N hN hN2) (chainOpp_ne TC N hN hN2) e
    have hsym_eq : ∀ b : Bool, (chainHalfToEdgeEquiv TC N hN hN2).symm (e, b) =
        ⟨(Fintype.equivFin (ChainVert TC)).symm
            ((CubicLeafGraph.ofInvEquiv (chainIsThree TC N) (chainOpp TC N hN hN2)
              (chainOpp_invol TC N hN hN2) (chainOpp_ne TC N hN hN2)) (e, b)).1,
          Fin.cast (by simp)
            ((CubicLeafGraph.ofInvEquiv (chainIsThree TC N) (chainOpp TC N hN hN2)
              (chainOpp_invol TC N hN hN2) (chainOpp_ne TC N hN hN2)) (e, b)).2⟩ := fun b =>
      sigma_fin_ext (d := fun u => if chainIsThree TC N u = true then 3 else 1) rfl rfl
    rw [hsym_eq true, hsym_eq false]
    exact hraw
  change chainHalfToEdgeEquiv TC N hN hN2 (chainOpp TC N hN hN2 h) =
    (e, !(chainHalfToEdgeEquiv TC N hN hN2 h).2)
  cases hb : (chainHalfToEdgeEquiv TC N hN hN2 h).2
  · have hh : h = (chainHalfToEdgeEquiv TC N hN hN2).symm (e, false) := by
      apply (chainHalfToEdgeEquiv TC N hN hN2).injective
      rw [hsym false]; exact Prod.ext rfl hb
    rw [hh, ← hopp_e, hsym true]; rfl
  · have hh : h = (chainHalfToEdgeEquiv TC N hN hN2).symm (e, true) := by
      apply (chainHalfToEdgeEquiv TC N hN hN2).injective
      rw [hsym true]; exact Prod.ext rfl hb
    rw [hh, hopp_e, chainOpp_invol TC N hN hN2, hsym false]; rfl

/-- The edge of `chainFactorGraph TC N hN hN2` carrying input bit `i : Fin n₀`. -/
noncomputable def chainBitEdge {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ)
    (hN : N ≤ n₀) (hN2 : 2 ≤ N) (i : Fin n₀) :
    Fin (chainFactorGraph TC N hN hN2).numEdges :=
  (chainHalfToEdgeEquiv TC N hN hN2 (liftCircuitHalfEquiv TC N ⟨.inLeaf i, 0⟩).1).1

/-- The chain edge of `chainFactorGraph TC N hN hN2` joining `inLeaf i` (`port 2`) to
`inLeaf (i + 1)` (`port 1`) for `i < N - 1`. -/
noncomputable def chainLinkEdge {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ)
    (hN : N ≤ n₀) (hN2 : 2 ≤ N) (i : Fin (N - 1)) :
    Fin (chainFactorGraph TC N hN hN2).numEdges :=
  (chainHalfToEdgeEquiv TC N hN hN2
    ⟨.inl (.inLeaf ⟨i.val, by omega⟩), ⟨2, by simp [chainIsThree, show i.val < N by omega]⟩⟩).1

lemma chain_stepPair_bit_link {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ)
    (hN : N ≤ n₀) (hN2 : 2 ≤ N) (i : Fin (N - 1)) :
    let G := chainFactorGraph TC N hN hN2
    let eH := chainHalfToEdgeEquiv TC N hN hN2
    let h0 := (liftCircuitHalfEquiv TC N ⟨.inLeaf ⟨i.val, by omega⟩, 0⟩).1
    let h2 : ChainHalf TC N :=
      ⟨.inl (.inLeaf ⟨i.val, by omega⟩), ⟨2, by simp [chainIsThree, show i.val < N by omega]⟩⟩
    let h1 : ChainHalf TC N :=
      ⟨.inl (.inLeaf ⟨i.val + 1, by omega⟩),
        ⟨1, by simp [chainIsThree, show i.val + 1 < N by omega]⟩⟩
    (eH h2).1 = (eH h1).1 ∧
    (G.stepPair (eH h0).1 (eH h0).2 true).1 = (eH h2).1 ∧
    (G.stepPair (eH h1).1 (eH h1).2 true).1 =
      chainBitEdge TC N hN hN2 ⟨i.val + 1, by omega⟩ := by
  intro G eH h0 h2 h1
  have h21_opp : chainOpp TC N hN hN2 h2 = h1 := by
    dsimp only [chainOpp]
    rw [dif_neg (by simp [h2, isLiftedHalf])]
    dsimp only [h2]
    rw [dif_pos (show i.val < N by omega), dif_neg (by decide),
      dif_pos (show i.val + 1 < N by omega)]
  have h21_eq : (eH h2).1 = (eH h1).1 := by
    rw [← h21_opp, chainHalfToEdgeEquiv_opp TC N hN hN2 h2]
  have hstep : ∀ (v : ChainVert TC) (hv : chainIsThree TC N v = true)
      (k : Fin 3) (dir : Bool),
      let h : ChainHalf TC N := ⟨v, Fin.cast (by simp [hv]) k⟩
      let k' : Fin 3 := ⟨(k.val + if dir then 2 else 1) % 3, Nat.mod_lt _ (by decide)⟩
      let h' : ChainHalf TC N := ⟨v, Fin.cast (by simp [hv]) k'⟩
      (G.stepPair (eH h).1 (eH h).2 dir).1 = (eH h').1 := by
    intro v hv k dir h k' h'
    dsimp only [CubicLeafGraph.stepPair]
    let eV := Fintype.equivFin (ChainVert TC)
    have his3 : G.isThree (eV v) = chainIsThree TC N v :=
      congrArg (chainIsThree TC N) (eV.symm_apply_apply v)
    have hev_h : G.ep (eH h).1 (eH h).2 =
        ⟨eV v, Fin.cast (by first | rfl | simp [his3, hv]) k⟩ := by
      dsimp only [eH, chainHalfToEdgeEquiv, Equiv.trans_apply]
      have h_ep : ∀ p : Fin G.numEdges × Bool, G.ep p.1 p.2 = G.epEquiv p := fun _ => rfl
      rw [h_ep, G.epEquiv.apply_symm_apply]
      exact sigma_fin_ext (d := fun u => if G.isThree u then 3 else 1) rfl rfl
    rw [hev_h]
    dsimp only [CubicLeafGraph.stepHalf]
    rw [dif_pos (by rw [his3]; exact hv)]
    dsimp only [eH, chainHalfToEdgeEquiv, Equiv.trans_apply]
    refine congrArg (fun p => (G.epEquiv.symm p).1) ?_
    exact sigma_fin_ext (d := fun u => if G.isThree u then 3 else 1) rfl rfl
  refine ⟨h21_eq, ?_, ?_⟩
  · have hi_lt : i.val < N := by omega
    have hv : chainIsThree TC N (.inl (.inLeaf ⟨i.val, by omega⟩)) = true := by
      simp [chainIsThree, hi_lt]
    have hs := hstep (.inl (.inLeaf ⟨i.val, by omega⟩)) hv 0 true
    exact hs
  · have hi1_lt : i.val + 1 < N := by omega
    have hv : chainIsThree TC N (.inl (.inLeaf ⟨i.val + 1, by omega⟩)) = true := by
      simp [chainIsThree, hi1_lt]
    have hs := hstep (.inl (.inLeaf ⟨i.val + 1, by omega⟩)) hv 1 true
    exact hs

/-- Contraction bound for `circuitTensor` placed at `chainBitEdge` of `chainFactorGraph`:
all circuit-edge discrepancies cancel to zero (`0`), leaving only the `V₃(TC)` triangle
perimeters. -/
lemma chain_circuitTensor_price_le {n₀ : ℕ} (TC : TrimCircuit n₀) (N : ℕ)
    (hN : N ≤ n₀) (hN2 : 2 ≤ N) (hx : ∃ x, TC.eval x = true) (T : TestSpace)
    (y : Fin (chainFactorGraph TC N hN hN2).numEdges → T.Carrier) :
    T.price (circuitTensor TC hx (fun i => y (chainBitEdge TC N hN hN2 i))) ≤
      ∑ v : { v : CircuitVert TC // circuitIsThree v = true },
        (1 / 2 : ℝ) * triPerim T
          (y (chainHalfToEdgeEquiv TC N hN hN2
            (liftCircuitHalfEquiv TC N ⟨v.1, ⟨0, by simp [v.2]⟩⟩).1).1)
          (y (chainHalfToEdgeEquiv TC N hN hN2
            (liftCircuitHalfEquiv TC N ⟨v.1, ⟨1, by simp [v.2]⟩⟩).1).1)
          (y (chainHalfToEdgeEquiv TC N hN hN2
            (liftCircuitHalfEquiv TC N ⟨v.1, ⟨2, by simp [v.2]⟩⟩).1).1) := by
  let eH := chainHalfToEdgeEquiv TC N hN hN2
  let u : CircuitHalf TC → T.Carrier := fun h => y (eH (liftCircuitHalfEquiv TC N h).1).1
  have h1 := circuitTensor_price_le_half_sum TC hx T u
  have hzero : (∑ e : Fin (circuitFactorGraph TC).numEdges,
      @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
        (u ((circuitHalfToEdgeEquiv TC).symm (e, false)))
        (u ((circuitHalfToEdgeEquiv TC).symm (e, true)))) = 0 := by
    refine Finset.sum_eq_zero (fun e _ => ?_)
    let hf := (circuitHalfToEdgeEquiv TC).symm (e, false)
    let ht := (circuitHalfToEdgeEquiv TC).symm (e, true)
    have hhopp : ht = circuitOpp TC hf := by
      apply (circuitHalfToEdgeEquiv TC).injective
      have ho := circuitHalfToEdgeEquiv_opp TC hf
      rw [ho]
      have htf : circuitHalfToEdgeEquiv TC ht = (e, true) :=
        (circuitHalfToEdgeEquiv TC).apply_symm_apply (e, true)
      have hff : circuitHalfToEdgeEquiv TC hf = (e, false) :=
        (circuitHalfToEdgeEquiv TC).apply_symm_apply (e, false)
      rw [htf, hff]; rfl
    have hclift : (liftCircuitHalfEquiv TC N (circuitOpp TC hf)).1 =
        chainOpp TC N hN hN2 (liftCircuitHalfEquiv TC N hf).1 := by
      dsimp only [chainOpp]
      rw [dif_pos (liftCircuitHalfEquiv TC N hf).2]
      exact congrArg (fun x => ((liftCircuitHalfEquiv TC N) (circuitOpp TC x)).1)
        ((liftCircuitHalfEquiv TC N).symm_apply_apply hf).symm
    have hedge : (eH (liftCircuitHalfEquiv TC N ht).1).1 =
        (eH (liftCircuitHalfEquiv TC N hf).1).1 := by
      rw [hhopp, hclift, chainHalfToEdgeEquiv_opp TC N hN hN2]
    change @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist
      (y (eH (liftCircuitHalfEquiv TC N hf).1).1)
      (y (eH (liftCircuitHalfEquiv TC N ht).1).1) = 0
    rw [hedge]
    exact @dist_self _ T.cat0.toPseudoMetricSpace _
  rw [hzero, add_zero] at h1
  exact h1

/-! ### Part 2B: Spanning Tree + `[A, 4A]` Decomposition of Any Connected `CubicLeafGraph` -/

/-- Vertex adjacency in a `CubicLeafGraph`. -/
def CubicLeafGraph.adjVert (G : CubicLeafGraph) (u v : Fin G.numVerts) : Bool :=
  decide (∃ e : Fin G.numEdges,
    ((G.ep e false).1 = u ∧ (G.ep e true).1 = v) ∨
    ((G.ep e true).1 = u ∧ (G.ep e false).1 = v))

lemma CubicLeafGraph.adjVert_symm (G : CubicLeafGraph) (u v : Fin G.numVerts) :
    G.adjVert u v = G.adjVert v u := by
  simp only [CubicLeafGraph.adjVert]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor <;> rintro ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨e, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨e, Or.inl ⟨h2, h1⟩⟩
  · exact ⟨e, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨e, Or.inl ⟨h2, h1⟩⟩

lemma CubicLeafGraph.adjVert_conn (G : CubicLeafGraph) (S : Finset (Fin G.numVerts))
    (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ) :
    ∃ u ∈ S, ∃ v ∉ S, G.adjVert u v = true := by
  rcases G.vert_conn S hSne hSuniv with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨(G.ep e false).1, h1, (G.ep e true).1, h2,
      decide_eq_true ⟨e, Or.inl ⟨rfl, rfl⟩⟩⟩
  · exact ⟨(G.ep e true).1, h1, (G.ep e false).1, h2,
      decide_eq_true ⟨e, Or.inr ⟨rfl, rfl⟩⟩⟩

lemma CubicLeafGraph.adjVert_card_le (G : CubicLeafGraph) (u : Fin G.numVerts) :
    (Finset.univ.filter (fun v => G.adjVert u v = true)).card ≤ 3 := by
  let nbrs := Finset.univ.filter (fun v => G.adjVert u v = true)
  have hinj : ∀ v ∈ nbrs, ∃ k : Fin (if G.isThree u then 3 else 1),
      (G.ep (G.epEquiv.symm ⟨u, k⟩).1 (!(G.epEquiv.symm ⟨u, k⟩).2)).1 = v := by
    intro v hv
    have hadj : G.adjVert u v = true := (Finset.mem_filter.mp hv).2
    simp only [CubicLeafGraph.adjVert, decide_eq_true_eq] at hadj
    rcases hadj with ⟨e, ⟨hu, hv'⟩ | ⟨hu, hv'⟩⟩
    · let k := Fin.cast (by rw [hu]) (G.ep e false).2
      have hsub : (⟨u, k⟩ :
          Σ x : Fin G.numVerts, Fin (if G.isThree x then 3 else 1)) = G.ep e false :=
        sigma_fin_ext (d := fun x => if G.isThree x then 3 else 1) hu.symm (by simp [k])
      refine ⟨k, ?_⟩
      have heq : G.epEquiv.symm ⟨u, k⟩ = (e, false) := by
        apply G.epEquiv.injective; rw [G.epEquiv.apply_symm_apply]; exact hsub
      rw [heq]; exact hv'
    · let k := Fin.cast (by rw [hu]) (G.ep e true).2
      have hsub : (⟨u, k⟩ :
          Σ x : Fin G.numVerts, Fin (if G.isThree x then 3 else 1)) = G.ep e true :=
        sigma_fin_ext (d := fun x => if G.isThree x then 3 else 1) hu.symm (by simp [k])
      refine ⟨k, ?_⟩
      have heq : G.epEquiv.symm ⟨u, k⟩ = (e, true) := by
        apply G.epEquiv.injective; rw [G.epEquiv.apply_symm_apply]; exact hsub
      rw [heq]; exact hv'
  let f : Fin G.numVerts → Fin (if G.isThree u then 3 else 1) := fun v =>
    if hv : v ∈ nbrs then Classical.choose (hinj v hv) else ⟨0, by split_ifs <;> omega⟩
  have hle : nbrs.card ≤ (Finset.univ : Finset (Fin (if G.isThree u then 3 else 1))).card := by
    refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) (fun v₁ hv₁ v₂ hv₂ h => ?_)
    have hv₁' : v₁ ∈ nbrs := Finset.mem_coe.mp hv₁
    have hv₂' : v₂ ∈ nbrs := Finset.mem_coe.mp hv₂
    have h1 := Classical.choose_spec (hinj v₁ hv₁')
    have h2 := Classical.choose_spec (hinj v₂ hv₂')
    dsimp only [f] at h
    rw [dif_pos hv₁', dif_pos hv₂'] at h
    rw [← h1, ← h2, h]
  rw [Finset.card_fin] at hle
  calc nbrs.card ≤ if G.isThree u then 3 else 1 := hle
    _ ≤ 3 := by cases h : G.isThree u <;> simp

/-- Connectedness of a vertex subset `B ⊆ Fin G.numVerts`. -/
def CubicLeafGraph.SubgraphConn (G : CubicLeafGraph) (B : Finset (Fin G.numVerts)) : Prop :=
  B.Nonempty ∧ ∀ S : Finset (Fin G.numVerts), S.Nonempty → S ⊂ B →
    ∃ u ∈ S, ∃ v ∈ B \ S, G.adjVert u v = true

lemma CubicLeafGraph.subgraphConn_singleton (G : CubicLeafGraph) (u : Fin G.numVerts) :
    G.SubgraphConn {u} := by
  refine ⟨⟨u, Finset.mem_singleton_self u⟩, fun S hSne hSB => ?_⟩
  rcases hSne with ⟨x, hx⟩
  have hx' : x = u := Finset.mem_singleton.mp (hSB.1 hx)
  exfalso
  apply hSB.2
  intro y hy
  rw [Finset.mem_singleton.mp hy, ← hx']
  exact hx

lemma CubicLeafGraph.subgraphConn_union (G : CubicLeafGraph)
    (B₁ B₂ : Finset (Fin G.numVerts)) (h1 : G.SubgraphConn B₁) (h2 : G.SubgraphConn B₂)
    (hadj : ∃ u ∈ B₁, ∃ v ∈ B₂, G.adjVert u v = true) :
    G.SubgraphConn (B₁ ∪ B₂) := by
  rcases hadj with ⟨u₀, hu₀, v₀, hv₀, huv₀⟩
  refine ⟨h1.1.mono Finset.subset_union_left, fun S hSne hSB => ?_⟩
  by_cases h1p : (S ∩ B₁).Nonempty ∧ S ∩ B₁ ⊂ B₁
  · rcases h1.2 (S ∩ B₁) h1p.1 h1p.2 with ⟨u, hu, v, hv, huv⟩
    exact ⟨u, (Finset.mem_inter.mp hu).1, v,
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hv).1,
        fun hm => (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mpr
          ⟨hm, (Finset.mem_sdiff.mp hv).1⟩)⟩, huv⟩
  · by_cases h2p : (S ∩ B₂).Nonempty ∧ S ∩ B₂ ⊂ B₂
    · rcases h2.2 (S ∩ B₂) h2p.1 h2p.2 with ⟨u, hu, v, hv, huv⟩
      exact ⟨u, (Finset.mem_inter.mp hu).1, v,
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hv).1,
          fun hm => (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mpr
            ⟨hm, (Finset.mem_sdiff.mp hv).1⟩)⟩, huv⟩
    · have h1cov : S ∩ B₁ = ∅ ∨ B₁ ⊆ S := by
        by_cases he : (S ∩ B₁).Nonempty
        · right
          have hnss : ¬ S ∩ B₁ ⊂ B₁ := fun h => h1p ⟨he, h⟩
          rw [Finset.ssubset_iff_subset_ne] at hnss
          have heq : S ∩ B₁ = B₁ := by
            by_contra hne
            exact hnss ⟨Finset.inter_subset_right, hne⟩
          intro x hx; rw [← heq] at hx; exact (Finset.mem_inter.mp hx).1
        · left; exact Finset.not_nonempty_iff_eq_empty.mp he
      have h2cov : S ∩ B₂ = ∅ ∨ B₂ ⊆ S := by
        by_cases he : (S ∩ B₂).Nonempty
        · right
          have hnss : ¬ S ∩ B₂ ⊂ B₂ := fun h => h2p ⟨he, h⟩
          rw [Finset.ssubset_iff_subset_ne] at hnss
          have heq : S ∩ B₂ = B₂ := by
            by_contra hne
            exact hnss ⟨Finset.inter_subset_right, hne⟩
          intro x hx; rw [← heq] at hx; exact (Finset.mem_inter.mp hx).1
        · left; exact Finset.not_nonempty_iff_eq_empty.mp he
      rcases h1cov with h1e | h1s <;> rcases h2cov with h2e | h2s
      · exfalso
        rcases hSne with ⟨x, hx⟩
        have hxU := hSB.1 hx
        rcases Finset.mem_union.mp hxU with hx1 | hx2
        · have : x ∈ S ∩ B₁ := Finset.mem_inter.mpr ⟨hx, hx1⟩
          rw [h1e] at this; exact Finset.notMem_empty _ this
        · have : x ∈ S ∩ B₂ := Finset.mem_inter.mpr ⟨hx, hx2⟩
          rw [h2e] at this; exact Finset.notMem_empty _ this
      · refine ⟨v₀, h2s hv₀, u₀, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hu₀, fun hm => ?_⟩,
          by rw [G.adjVert_symm]; exact huv₀⟩
        have : u₀ ∈ S ∩ B₁ := Finset.mem_inter.mpr ⟨hm, hu₀⟩
        rw [h1e] at this; exact Finset.notMem_empty _ this
      · refine ⟨u₀, h1s hu₀, v₀, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hv₀, fun hm => ?_⟩,
          huv₀⟩
        have : v₀ ∈ S ∩ B₂ := Finset.mem_inter.mpr ⟨hm, hv₀⟩
        rw [h2e] at this; exact Finset.notMem_empty _ this
      · exfalso
        apply hSB.2
        exact Finset.union_subset h1s h2s

lemma CubicLeafGraph.subgraphConn_has_internal_edge (G : CubicLeafGraph)
    (B : Finset (Fin G.numVerts)) (hconn : G.SubgraphConn B) (h2 : 2 ≤ B.card) :
    ∃ e : Fin G.numEdges, (G.ep e false).1 ∈ B ∧ (G.ep e true).1 ∈ B := by
  rcases hconn.1 with ⟨u₀, hu₀⟩
  have hss : ({u₀} : Finset (Fin G.numVerts)) ⊂ B := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.singleton_subset_iff.mpr hu₀, fun heq => ?_⟩
    rw [← heq, Finset.card_singleton] at h2
    omega
  rcases hconn.2 {u₀} ⟨u₀, Finset.mem_singleton_self u₀⟩ hss with ⟨u, hu, v, hv, huv⟩
  have huB : u ∈ B := by rw [Finset.mem_singleton.mp hu]; exact hu₀
  have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
  simp only [CubicLeafGraph.adjVert, decide_eq_true_eq] at huv
  rcases huv with ⟨e, ⟨hu', hv'⟩ | ⟨hu', hv'⟩⟩
  · exact ⟨e, hu' ▸ huB, hv' ▸ hvB⟩
  · exact ⟨e, hv' ▸ hvB, hu' ▸ huB⟩

/-- Every connected `CubicLeafGraph` with `2 ≤ A ≤ G.numVerts` admits a partition of
`Fin G.numVerts` into connected subsets `P ∈ pieces` each satisfying `A ≤ P.card ≤ 3 * A`. -/
theorem cubicLeafGraph_tree_partition (G : CubicLeafGraph) (A : ℕ) (hA : 2 ≤ A)
    (hAG : A ≤ G.numVerts) :
    ∃ pieces : Finset (Finset (Fin G.numVerts)),
      (pieces : Set (Finset (Fin G.numVerts))).PairwiseDisjoint id ∧
      pieces.biUnion id = Finset.univ ∧
      ∀ P ∈ pieces, G.SubgraphConn P ∧ A ≤ P.card ∧ P.card ≤ 3 * A := by
  classical
  let V := Fin G.numVerts
  let v₀ : V := ⟨0, by omega⟩
  let ReachIn : ℕ → V → Prop := fun n => Nat.rec (fun v => v = v₀)
    (fun _ rec v => rec v ∨ ∃ u : V, rec u ∧ G.adjVert u v = true) n
  have hreach : ∀ v : V, ∃ n, ReachIn n v := by
    let : DecidablePred (fun v : V => ∃ n, ReachIn n v) := Classical.decPred _
    let S : Finset V := Finset.univ.filter (fun v => ∃ n, ReachIn n v)
    have hSne : S.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩⟩
    have hSuniv : S = Finset.univ := by
      by_contra hnot
      rcases G.adjVert_conn S hSne hnot with ⟨u, hu, v, hv, huv⟩
      rcases (Finset.mem_filter.mp hu).2 with ⟨n, hnu⟩
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, n + 1, Or.inr ⟨u, hnu, huv⟩⟩)
    intro v
    have hv : v ∈ S := by rw [hSuniv]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp hv).2
  let dp : ∀ v : V, DecidablePred (fun n => ReachIn n v) := fun _ => Classical.decPred _
  let d0 : V → ℕ := fun v => @Nat.find (fun n => ReachIn n v) (dp v) (hreach v)
  have hd0_zero : ∀ v, d0 v = 0 ↔ v = v₀ := by
    intro v
    constructor
    · intro h
      have hs := @Nat.find_spec (fun n => ReachIn n v) (dp v) (hreach v)
      change ReachIn (d0 v) v at hs
      rw [h] at hs
      exact hs
    · intro h
      subst h
      exact Nat.eq_zero_of_le_zero
        (@Nat.find_min' (fun n => ReachIn n v₀) (dp v₀) (hreach v₀) 0 (show ReachIn 0 v₀ from rfl))
  have hparent_ex : ∀ v : V, v ≠ v₀ → ∃ u : V, d0 u + 1 = d0 v ∧ G.adjVert u v = true := by
    intro v hv
    have hpos : 0 < d0 v := Nat.pos_of_ne_zero (fun h => hv ((hd0_zero v).mp h))
    have hs := @Nat.find_spec (fun n => ReachIn n v) (dp v) (hreach v)
    have hs' : ReachIn (d0 v - 1 + 1) v := by rwa [Nat.sub_add_cancel hpos]
    rcases hs' with hprev | ⟨u, hu, huv⟩
    · exact False.elim (@Nat.find_min (fun n => ReachIn n v) (dp v) (hreach v) (d0 v - 1)
        (Nat.sub_lt hpos Nat.one_pos) hprev)
    · have hle : d0 u ≤ d0 v - 1 :=
        @Nat.find_min' (fun n => ReachIn n u) (dp u) (hreach u) (d0 v - 1) hu
      have hge : d0 v ≤ d0 u + 1 := @Nat.find_min' (fun n => ReachIn n v) (dp v) (hreach v)
        (d0 u + 1) (Or.inr ⟨u, @Nat.find_spec (fun n => ReachIn n u) (dp u) (hreach u), huv⟩)
      exact ⟨u, by omega, huv⟩
  let parent : ∀ v : V, v ≠ v₀ → V := fun v hv => Classical.choose (hparent_ex v hv)
  have hparent_spec : ∀ (v : V) (hv : v ≠ v₀),
      d0 (parent v hv) + 1 = d0 v ∧ G.adjVert (parent v hv) v = true :=
    fun v hv => Classical.choose_spec (hparent_ex v hv)
  let children : V → Finset V := fun u =>
    Finset.univ.filter (fun v => ∃ hv : v ≠ v₀, parent v hv = u)
  have hchild_spec : ∀ u v : V, v ∈ children u →
      ∃ hv : v ≠ v₀, parent v hv = u ∧ d0 v = d0 u + 1 ∧ G.adjVert u v = true := by
    intro u v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨hv0, hp⟩
    have hs := hparent_spec v hv0
    rw [hp] at hs
    exact ⟨hv0, hp, hs.1.symm, hs.2⟩
  have hchild_v0 : (children v₀).card ≤ 3 := by
    refine le_trans (Finset.card_le_card (fun v hv => ?_)) (G.adjVert_card_le v₀)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hchild_spec v₀ v hv).2.2.2⟩
  have hchild_ne : ∀ u : V, u ≠ v₀ → (children u).card ≤ 2 := by
    intro u hu
    let p := parent u hu
    have hp_spec := hparent_spec u hu
    have hp_not : p ∉ children u := by
      intro hm
      have hd := (hchild_spec u p hm).2.2.1
      have hdp : d0 p + 1 = d0 u := hp_spec.1
      omega
    have hsub : insert p (children u) ⊆ Finset.univ.filter (fun v => G.adjVert u v = true) := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvc
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [G.adjVert_symm]; exact hp_spec.2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hchild_spec u v hvc).2.2.2⟩
    have hc := (Finset.card_insert_of_notMem hp_not).symm ▸
      (Finset.card_le_card hsub).trans (G.adjVert_card_le u)
    omega
  let isChild : V → V → Prop := fun x y => y ∈ children x
  let subtree : V → Finset V := fun u =>
    Finset.univ.filter (fun w => Relation.ReflTransGen isChild u w)
  have hmem_self : ∀ u : V, u ∈ subtree u :=
    fun u => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hsub_d0 : ∀ u w : V, w ∈ subtree u → d0 u ≤ d0 w ∧ (w ≠ u → d0 u < d0 w) := by
    intro u w hw
    have hr := (Finset.mem_filter.mp hw).2
    clear hw
    induction hr with
    | refl => exact ⟨le_rfl, fun h => False.elim (h rfl)⟩
    | tail _ hxy ih =>
      have hd := (hchild_spec _ _ hxy).2.2.1
      rcases ih with ⟨hle, _⟩
      exact ⟨by omega, fun _ => by omega⟩
  have hsub_v0 : subtree v₀ = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro w
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hgen : ∀ n : ℕ, ∀ w : V, d0 w = n → Relation.ReflTransGen isChild v₀ w := by
      intro n
      induction n with
      | zero =>
        intro w hw
        rw [(hd0_zero w).mp hw]
      | succ n ihn =>
        intro w hw
        have hw0 : w ≠ v₀ := fun h => by rw [(hd0_zero w).mpr h] at hw; omega
        have hp := hparent_spec w hw0
        have hp_n : d0 (parent w hw0) = n := by omega
        have hmem : w ∈ children (parent w hw0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0, rfl⟩
        exact Relation.ReflTransGen.tail (ihn _ hp_n) hmem
    exact hgen (d0 w) w rfl
  have hsub_step : ∀ u w : V, w ∈ subtree u → w ≠ u →
      ∃ c ∈ children u, w ∈ subtree c := by
    intro u w hw hne
    have hr := (Finset.mem_filter.mp hw).2
    rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨c, huc, hcw⟩
    · exact False.elim (hne rfl)
    · exact ⟨c, huc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩⟩
  have hsub_disj : ∀ u c₁ c₂ : V, c₁ ∈ children u → c₂ ∈ children u →
      c₁ ≠ c₂ → Disjoint (subtree c₁) (subtree c₂) := by
    intro u c₁ c₂ hc₁ hc₂ hne
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have hd1 := (hchild_spec u c₁ hc₁).2.2.1
    have hd2 := (hchild_spec u c₂ hc₂).2.2.1
    have hind : ∀ n : ℕ, ∀ w : V, d0 w = n →
        w ∈ subtree c₁ → w ∈ subtree c₂ → c₁ = c₂ := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        intro w hdw hw₁ hw₂
        by_cases hw_c1 : w = c₁
        · subst hw_c1
          have hle := (hsub_d0 c₂ w hw₂).1
          by_cases hw_c2 : w = c₂
          · exact hw_c2
          · have hlt := (hsub_d0 c₂ w hw₂).2 hw_c2
            omega
        · by_cases hw_c2 : w = c₂
          · subst hw_c2
            have hlt := (hsub_d0 c₁ w hw₁).2 hw_c1
            omega
          · have hr1 := (Finset.mem_filter.mp hw₁).2
            have hr2 := (Finset.mem_filter.mp hw₂).2
            rcases Relation.ReflTransGen.cases_tail hr1 with rfl | ⟨p₁, hp₁, hpw₁⟩
            · exact False.elim (hw_c1 rfl)
            rcases Relation.ReflTransGen.cases_tail hr2 with rfl | ⟨p₂, hp₂, hpw₂⟩
            · exact False.elim (hw_c2 rfl)
            have hsp1 := hchild_spec p₁ w hpw₁
            have hsp2 := hchild_spec p₂ w hpw₂
            have hp_eq : p₁ = p₂ := by
              have h1 := hsp1.2.1
              have h2 := hsp2.2.1
              rw [← h1, ← h2]
            subst hp_eq
            exact ihn (d0 p₁) (by omega) p₁ rfl
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂⟩)
    exact hne (hind (d0 w) w rfl hw₁ hw₂)
  have hsub_eq : ∀ u : V, subtree u = insert u ((children u).biUnion subtree) := by
    intro u
    ext w
    simp only [Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · intro hw
      by_cases hwu : w = u
      · exact Or.inl hwu
      · right; exact hsub_step u w hw hwu
    · rintro (hwu | ⟨c, huc, hwc⟩)
      · rw [hwu]; exact hmem_self u
      · have hr1 := Relation.ReflTransGen.single (show isChild u c from huc)
        have hr2 := (Finset.mem_filter.mp hwc).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1.trans hr2⟩
  have hchop_nonroot : ∀ k : ℕ, ∀ u : V, u ≠ v₀ → (subtree u).card = k →
      ∃ (pieces : Finset (Finset V)) (rem : Finset V),
        (pieces : Set (Finset V)).PairwiseDisjoint id ∧
        Disjoint (pieces.biUnion id) rem ∧
        (pieces.biUnion id) ∪ rem = subtree u ∧
        (∀ P ∈ pieces, G.SubgraphConn P ∧ A ≤ P.card ∧ P.card ≤ 2 * A - 1) ∧
        (rem = ∅ ∨ (u ∈ rem ∧ G.SubgraphConn rem ∧ rem.card ≤ A - 1)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro u hu0 hk
      have hchild_lt : ∀ c ∈ children u, (subtree c).card < k := by
        intro c hc
        rw [← hk]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro x hx
          rw [hsub_eq u]
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hx⟩)
        · intro heq
          have hu_in : u ∈ subtree c := by rw [heq]; exact hmem_self u
          have hle := (hsub_d0 c u hu_in).1
          have hd := (hchild_spec u c hc).2.2.1
          omega
      have hc0 : ∀ c ∈ children u, c ≠ v₀ := fun c hc => (hchild_spec u c hc).1
      let ih_c : ∀ c : { c : V // c ∈ children u },
          ∃ (pieces : Finset (Finset V)) (rem : Finset V),
            (pieces : Set (Finset V)).PairwiseDisjoint id ∧
            Disjoint (pieces.biUnion id) rem ∧
            (pieces.biUnion id) ∪ rem = subtree c.1 ∧
            (∀ P ∈ pieces, G.SubgraphConn P ∧ A ≤ P.card ∧ P.card ≤ 2 * A - 1) ∧
            (rem = ∅ ∨ (c.1 ∈ rem ∧ G.SubgraphConn rem ∧ rem.card ≤ A - 1)) :=
        fun ⟨c, hc⟩ => ih (subtree c).card (hchild_lt c hc) c (hc0 c hc) rfl
      let pc : V → Finset (Finset V) := fun c =>
        if hc : c ∈ children u then Classical.choose (ih_c ⟨c, hc⟩) else ∅
      let rc : V → Finset V := fun c =>
        if hc : c ∈ children u then Classical.choose (Classical.choose_spec (ih_c ⟨c, hc⟩)) else ∅
      have hspec_c : ∀ c (hc : c ∈ children u),
          (pc c : Set (Finset V)).PairwiseDisjoint id ∧
          Disjoint ((pc c).biUnion id) (rc c) ∧
          ((pc c).biUnion id) ∪ (rc c) = subtree c ∧
          (∀ P ∈ pc c, G.SubgraphConn P ∧ A ≤ P.card ∧ P.card ≤ 2 * A - 1) ∧
          (rc c = ∅ ∨ (c ∈ rc c ∧ G.SubgraphConn (rc c) ∧ (rc c).card ≤ A - 1)) := by
        intro c hc
        simp only [pc, rc, dif_pos hc]
        exact Classical.choose_spec (Classical.choose_spec (ih_c ⟨c, hc⟩))
      have hpc_sub : ∀ c ∈ children u, ∀ P ∈ pc c, P ⊆ subtree c := by
        intro c hc P hP x hx
        have heq := (hspec_c c hc).2.2.1
        rw [← heq]
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨P, hP, hx⟩)
      have hrc_sub : ∀ c ∈ children u, rc c ⊆ subtree c := by
        intro c hc x hx
        have heq := (hspec_c c hc).2.2.1
        rw [← heq]
        exact Finset.mem_union_right _ hx
      let pieces' : Finset (Finset V) := (children u).biUnion pc
      let rem' : Finset V := insert u ((children u).biUnion rc)
      have hpieces'_disj : (pieces' : Set (Finset V)).PairwiseDisjoint id := by
        intro P₁ hP₁ P₂ hP₂ hne
        rcases Finset.mem_biUnion.mp hP₁ with ⟨c₁, hc₁, hPc₁⟩
        rcases Finset.mem_biUnion.mp hP₂ with ⟨c₂, hc₂, hPc₂⟩
        by_cases hceq : c₁ = c₂
        · subst hceq
          exact (hspec_c c₁ hc₁).1 hPc₁ hPc₂ hne
        · exact Disjoint.mono (hpc_sub c₁ hc₁ P₁ hPc₁) (hpc_sub c₂ hc₂ P₂ hPc₂)
            (hsub_disj u c₁ c₂ hc₁ hc₂ hceq)
      have hdisj_pr : Disjoint (pieces'.biUnion id) rem' := by
        rw [Finset.disjoint_left]
        intro x hx hx_rem
        rcases Finset.mem_biUnion.mp hx with ⟨P, hP, hxP⟩
        rcases Finset.mem_biUnion.mp hP with ⟨c, hc, hPc⟩
        have hx_sub : x ∈ subtree c := hpc_sub c hc P hPc hxP
        rcases Finset.mem_insert.mp hx_rem with hxu | hx_r
        · rw [hxu] at hx_sub
          have hle := (hsub_d0 c u hx_sub).1
          have hd := (hchild_spec u c hc).2.2.1
          omega
        · rcases Finset.mem_biUnion.mp hx_r with ⟨c', hc', hxc'⟩
          by_cases hceq : c = c'
          · subst hceq
            have hd := (hspec_c c hc).2.1
            rw [Finset.disjoint_left] at hd
            exact hd (Finset.mem_biUnion.mpr ⟨P, hPc, hxP⟩) hxc'
          · exact Finset.disjoint_left.mp (hsub_disj u c c' hc hc' hceq) hx_sub
              (hrc_sub c' hc' hxc')
      have hunion_eq : (pieces'.biUnion id) ∪ rem' = subtree u := by
        rw [hsub_eq u]
        ext x
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, pieces', rem', id_eq]
        constructor
        · rintro (⟨P, ⟨c, hc, hPc⟩, hxP⟩ | rfl | ⟨c, hc, hxc⟩)
          · exact Or.inr ⟨c, hc, hpc_sub c hc P hPc hxP⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨c, hc, hrc_sub c hc hxc⟩
        · rintro (rfl | ⟨c, hc, hxc⟩)
          · exact Or.inr (Or.inl rfl)
          · have heq := (hspec_c c hc).2.2.1
            rw [← heq] at hxc
            rcases Finset.mem_union.mp hxc with hx1 | hx2
            · rcases Finset.mem_biUnion.mp hx1 with ⟨P, hPc, hxP⟩
              exact Or.inl ⟨P, ⟨c, hc, hPc⟩, hxP⟩
            · exact Or.inr (Or.inr ⟨c, hc, hx2⟩)
      have hp'_props : ∀ P ∈ pieces', G.SubgraphConn P ∧ A ≤ P.card ∧ P.card ≤ 2 * A - 1 := by
        intro P hP
        rcases Finset.mem_biUnion.mp hP with ⟨c, hc, hPc⟩
        exact (hspec_c c hc).2.2.2.1 P hPc
      have hrem'_conn : G.SubgraphConn rem' := by
        have hbase : G.SubgraphConn ({u} : Finset V) := G.subgraphConn_singleton u
        have hfold : ∀ S : Finset V, S ⊆ children u →
            G.SubgraphConn (insert u (S.biUnion rc)) := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simpa using hbase
          | @insert c S hnc ihS =>
            intro hsub
            have hc_mem : c ∈ children u := hsub (Finset.mem_insert_self c S)
            have hS_sub : S ⊆ children u := fun z hz => hsub (Finset.mem_insert_of_mem hz)
            have hS_conn := ihS hS_sub
            have hr_c := (hspec_c c hc_mem).2.2.2.2
            have heq_ins : insert u ((insert c S).biUnion rc) =
                insert u (S.biUnion rc) ∪ rc c := by
              rw [Finset.biUnion_insert, Finset.union_comm (rc c), ← Finset.insert_union]
            rw [heq_ins]
            rcases hr_c with hre | ⟨hcin, hr_conn, _⟩
            · rw [hre, Finset.union_empty]; exact hS_conn
            · refine G.subgraphConn_union _ _ hS_conn hr_conn ?_
              exact ⟨u, Finset.mem_insert_self u _, c, hcin, (hchild_spec u c hc_mem).2.2.2⟩
        exact hfold (children u) (Finset.Subset.refl _)
      have hrem'_card : rem'.card ≤ 2 * A - 1 := by
        have hnot_u : u ∉ (children u).biUnion rc := by
          intro hm
          rcases Finset.mem_biUnion.mp hm with ⟨c, hc, huc⟩
          have hle := (hsub_d0 c u (hrc_sub c hc huc)).1
          have hd := (hchild_spec u c hc).2.2.1
          omega
        have hc_sum : ((children u).biUnion rc).card ≤ ∑ c ∈ children u, (rc c).card :=
          Finset.card_biUnion_le
        have hc_le : ∑ c ∈ children u, (rc c).card ≤ (children u).card * (A - 1) := by
          calc ∑ c ∈ children u, (rc c).card
              ≤ ∑ _c ∈ children u, (A - 1) := Finset.sum_le_sum (fun c hc => by
                rcases (hspec_c c hc).2.2.2.2 with hre | ⟨_, _, hle⟩
                · rw [hre, Finset.card_empty]; omega
                · exact hle)
            _ = (children u).card * (A - 1) := by simp
        have hcu := hchild_ne u hu0
        have hmul : (children u).card * (A - 1) ≤ 2 * (A - 1) := Nat.mul_le_mul_right (A - 1) hcu
        rw [Finset.card_insert_of_notMem hnot_u]
        omega
      by_cases hltA : rem'.card < A
      · exact ⟨pieces', rem', hpieces'_disj, hdisj_pr, hunion_eq, hp'_props,
          Or.inr ⟨Finset.mem_insert_self u _, hrem'_conn, by omega⟩⟩
      · have hA_le : A ≤ rem'.card := by omega
        refine ⟨insert rem' pieces', ∅, ?_, Finset.disjoint_empty_right _, ?_, ?_, Or.inl rfl⟩
        · intro P₁ hP₁ P₂ hP₂ hne
          rcases Finset.mem_insert.mp hP₁ with rfl | h1 <;>
            rcases Finset.mem_insert.mp hP₂ with rfl | h2
          · exact False.elim (hne rfl)
          · dsimp only [Function.onFun, id_eq]
            exact Disjoint.symm (Finset.disjoint_left.mpr (fun x hxP hxr =>
              Finset.disjoint_left.mp hdisj_pr (Finset.mem_biUnion.mpr ⟨P₂, h2, hxP⟩) hxr))
          · dsimp only [Function.onFun, id_eq]
            exact Finset.disjoint_left.mpr (fun x hxP hxr =>
              Finset.disjoint_left.mp hdisj_pr (Finset.mem_biUnion.mpr ⟨P₁, h1, hxP⟩) hxr)
          · exact hpieces'_disj h1 h2 hne
        · rw [Finset.biUnion_insert, Finset.union_empty, id_eq, Finset.union_comm]
          exact hunion_eq
        · intro P hP
          rcases Finset.mem_insert.mp hP with rfl | hP'
          · exact ⟨hrem'_conn, hA_le, hrem'_card⟩
          · exact hp'_props P hP'
  -- Root combination at `v₀`
  have hc0_v0 : ∀ c ∈ children v₀, c ≠ v₀ := fun c hc => (hchild_spec v₀ c hc).1
  let ih_v0 : ∀ c : { c : V // c ∈ children v₀ },
      ∃ (pieces : Finset (Finset V)) (rem : Finset V),
        (pieces : Set (Finset V)).PairwiseDisjoint id ∧
        Disjoint (pieces.biUnion id) rem ∧
        (pieces.biUnion id) ∪ rem = subtree c.1 ∧
        (∀ P ∈ pieces, G.SubgraphConn P ∧ A ≤ P.card ∧ P.card ≤ 2 * A - 1) ∧
        (rem = ∅ ∨ (c.1 ∈ rem ∧ G.SubgraphConn rem ∧ rem.card ≤ A - 1)) :=
    fun ⟨c, hc⟩ => hchop_nonroot (subtree c).card c (hc0_v0 c hc) rfl
  let pc : V → Finset (Finset V) := fun c =>
    if hc : c ∈ children v₀ then Classical.choose (ih_v0 ⟨c, hc⟩) else ∅
  let rc : V → Finset V := fun c =>
    if hc : c ∈ children v₀ then Classical.choose (Classical.choose_spec (ih_v0 ⟨c, hc⟩)) else ∅
  have hspec_c : ∀ c (hc : c ∈ children v₀),
      (pc c : Set (Finset V)).PairwiseDisjoint id ∧
      Disjoint ((pc c).biUnion id) (rc c) ∧
      ((pc c).biUnion id) ∪ (rc c) = subtree c ∧
      (∀ P ∈ pc c, G.SubgraphConn P ∧ A ≤ P.card ∧ P.card ≤ 2 * A - 1) ∧
      (rc c = ∅ ∨ (c ∈ rc c ∧ G.SubgraphConn (rc c) ∧ (rc c).card ≤ A - 1)) := by
    intro c hc
    simp only [pc, rc, dif_pos hc]
    exact Classical.choose_spec (Classical.choose_spec (ih_v0 ⟨c, hc⟩))
  have hpc_sub : ∀ c ∈ children v₀, ∀ P ∈ pc c, P ⊆ subtree c := by
    intro c hc P hP x hx
    rw [← (hspec_c c hc).2.2.1]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨P, hP, hx⟩)
  have hrc_sub : ∀ c ∈ children v₀, rc c ⊆ subtree c := by
    intro c hc x hx
    rw [← (hspec_c c hc).2.2.1]
    exact Finset.mem_union_right _ hx
  let pieces₀ : Finset (Finset V) := (children v₀).biUnion pc
  let rem₀ : Finset V := insert v₀ ((children v₀).biUnion rc)
  have hpieces₀_disj : (pieces₀ : Set (Finset V)).PairwiseDisjoint id := by
    intro P₁ hP₁ P₂ hP₂ hne
    rcases Finset.mem_biUnion.mp hP₁ with ⟨c₁, hc₁, hPc₁⟩
    rcases Finset.mem_biUnion.mp hP₂ with ⟨c₂, hc₂, hPc₂⟩
    by_cases hceq : c₁ = c₂
    · subst hceq; exact (hspec_c c₁ hc₁).1 hPc₁ hPc₂ hne
    · exact Disjoint.mono (hpc_sub c₁ hc₁ P₁ hPc₁) (hpc_sub c₂ hc₂ P₂ hPc₂)
        (hsub_disj v₀ c₁ c₂ hc₁ hc₂ hceq)
  have hdisj_pr0 : Disjoint (pieces₀.biUnion id) rem₀ := by
    rw [Finset.disjoint_left]
    intro x hx hx_rem
    rcases Finset.mem_biUnion.mp hx with ⟨P, hP, hxP⟩
    rcases Finset.mem_biUnion.mp hP with ⟨c, hc, hPc⟩
    have hx_sub : x ∈ subtree c := hpc_sub c hc P hPc hxP
    rcases Finset.mem_insert.mp hx_rem with hxv | hx_r
    · rw [hxv] at hx_sub
      have hle := (hsub_d0 c v₀ hx_sub).1
      have hd := (hchild_spec v₀ c hc).2.2.1
      omega
    · rcases Finset.mem_biUnion.mp hx_r with ⟨c', hc', hxc'⟩
      by_cases hceq : c = c'
      · subst hceq
        exact Finset.disjoint_left.mp (hspec_c c hc).2.1
          (Finset.mem_biUnion.mpr ⟨P, hPc, hxP⟩) hxc'
      · exact Finset.disjoint_left.mp (hsub_disj v₀ c c' hc hc' hceq) hx_sub
          (hrc_sub c' hc' hxc')
  have hunion_eq0 : (pieces₀.biUnion id) ∪ rem₀ = Finset.univ := by
    rw [← hsub_v0, hsub_eq v₀]
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, pieces₀, rem₀, id_eq]
    constructor
    · rintro (⟨P, ⟨c, hc, hPc⟩, hxP⟩ | rfl | ⟨c, hc, hxc⟩)
      · exact Or.inr ⟨c, hc, hpc_sub c hc P hPc hxP⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨c, hc, hrc_sub c hc hxc⟩
    · rintro (rfl | ⟨c, hc, hxc⟩)
      · exact Or.inr (Or.inl rfl)
      · have heq := (hspec_c c hc).2.2.1
        rw [← heq] at hxc
        rcases Finset.mem_union.mp hxc with hx1 | hx2
        · rcases Finset.mem_biUnion.mp hx1 with ⟨P, hPc, hxP⟩
          exact Or.inl ⟨P, ⟨c, hc, hPc⟩, hxP⟩
        · exact Or.inr (Or.inr ⟨c, hc, hx2⟩)
  have hp₀_props : ∀ P ∈ pieces₀, G.SubgraphConn P ∧ A ≤ P.card ∧ P.card ≤ 2 * A - 1 := by
    intro P hP
    rcases Finset.mem_biUnion.mp hP with ⟨c, hc, hPc⟩
    exact (hspec_c c hc).2.2.2.1 P hPc
  have hrem₀_conn : G.SubgraphConn rem₀ := by
    have hbase : G.SubgraphConn ({v₀} : Finset V) := G.subgraphConn_singleton v₀
    have hfold : ∀ S : Finset V, S ⊆ children v₀ →
        G.SubgraphConn (insert v₀ (S.biUnion rc)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simpa using hbase
      | @insert c S hnc ihS =>
        intro hsub
        have hc_mem : c ∈ children v₀ := hsub (Finset.mem_insert_self c S)
        have hS_sub : S ⊆ children v₀ := fun z hz => hsub (Finset.mem_insert_of_mem hz)
        have hS_conn := ihS hS_sub
        have hr_c := (hspec_c c hc_mem).2.2.2.2
        have heq_ins : insert v₀ ((insert c S).biUnion rc) =
            insert v₀ (S.biUnion rc) ∪ rc c := by
          rw [Finset.biUnion_insert, Finset.union_comm (rc c), ← Finset.insert_union]
        rw [heq_ins]
        rcases hr_c with hre | ⟨hcin, hr_conn, _⟩
        · rw [hre, Finset.union_empty]; exact hS_conn
        · refine G.subgraphConn_union _ _ hS_conn hr_conn ?_
          exact ⟨v₀, Finset.mem_insert_self v₀ _, c, hcin, (hchild_spec v₀ c hc_mem).2.2.2⟩
    exact hfold (children v₀) (Finset.Subset.refl _)
  have hrem₀_card : rem₀.card ≤ 3 * A - 2 := by
    have hnot_v0 : v₀ ∉ (children v₀).biUnion rc := by
      intro hm
      rcases Finset.mem_biUnion.mp hm with ⟨c, hc, hvc⟩
      have hle := (hsub_d0 c v₀ (hrc_sub c hc hvc)).1
      have hd := (hchild_spec v₀ c hc).2.2.1
      omega
    have hc_sum : ((children v₀).biUnion rc).card ≤ ∑ c ∈ children v₀, (rc c).card :=
      Finset.card_biUnion_le
    have hc_le : ∑ c ∈ children v₀, (rc c).card ≤ (children v₀).card * (A - 1) := by
      calc ∑ c ∈ children v₀, (rc c).card
          ≤ ∑ _c ∈ children v₀, (A - 1) := Finset.sum_le_sum (fun c hc => by
            rcases (hspec_c c hc).2.2.2.2 with hre | ⟨_, _, hle⟩
            · rw [hre, Finset.card_empty]; omega
            · exact hle)
        _ = (children v₀).card * (A - 1) := by simp
    have hmul : (children v₀).card * (A - 1) ≤ 3 * (A - 1) :=
      Nat.mul_le_mul_right (A - 1) hchild_v0
    rw [Finset.card_insert_of_notMem hnot_v0]
    omega
  by_cases hA_le : A ≤ rem₀.card
  · refine ⟨insert rem₀ pieces₀, ?_, ?_, ?_⟩
    · intro P₁ hP₁ P₂ hP₂ hne
      rcases Finset.mem_insert.mp hP₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp hP₂ with rfl | h2
      · exact False.elim (hne rfl)
      · dsimp only [Function.onFun, id_eq]
        exact Disjoint.symm (Finset.disjoint_left.mpr (fun x hxP hxr =>
          Finset.disjoint_left.mp hdisj_pr0 (Finset.mem_biUnion.mpr ⟨P₂, h2, hxP⟩) hxr))
      · dsimp only [Function.onFun, id_eq]
        exact Finset.disjoint_left.mpr (fun x hxP hxr =>
          Finset.disjoint_left.mp hdisj_pr0 (Finset.mem_biUnion.mpr ⟨P₁, h1, hxP⟩) hxr)
      · exact hpieces₀_disj h1 h2 hne
    · rw [Finset.biUnion_insert, Finset.union_comm]; exact hunion_eq0
    · intro P hP
      rcases Finset.mem_insert.mp hP with rfl | hP'
      · exact ⟨hrem₀_conn, hA_le, by omega⟩
      · have hp := hp₀_props P hP'
        exact ⟨hp.1, hp.2.1, by omega⟩
  · have hrem_lt : rem₀.card < A := by omega
    have hnot_univ : rem₀ ≠ Finset.univ := by
      intro heq
      have hc : rem₀.card = G.numVerts := by rw [heq, Finset.card_univ, Fintype.card_fin]
      omega
    rcases G.adjVert_conn rem₀ ⟨v₀, Finset.mem_insert_self v₀ _⟩ hnot_univ with
      ⟨a, ha_rem, b, hb_rem, hab⟩
    have hb_in : b ∈ pieces₀.biUnion id := by
      have hu : b ∈ (pieces₀.biUnion id) ∪ rem₀ := by rw [hunion_eq0]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact h1
      · exact False.elim (hb_rem h2)
    rcases Finset.mem_biUnion.mp hb_in with ⟨P₀, hP₀, hbP₀⟩
    refine ⟨insert (P₀ ∪ rem₀) (pieces₀.erase P₀), ?_, ?_, ?_⟩
    · intro P₁ hP₁ P₂ hP₂ hne
      rcases Finset.mem_insert.mp hP₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp hP₂ with rfl | h2
      · exact False.elim (hne rfl)
      · have hP₂' : P₂ ∈ pieces₀ := (Finset.mem_erase.mp h2).2
        have hne2 : P₀ ≠ P₂ := (Finset.mem_erase.mp h2).1.symm
        dsimp only [Function.onFun, id_eq]
        rw [Finset.disjoint_union_left]
        exact ⟨hpieces₀_disj hP₀ hP₂' hne2, Disjoint.symm (Finset.disjoint_left.mpr
          (fun x hxP hxr => Finset.disjoint_left.mp hdisj_pr0
            (Finset.mem_biUnion.mpr ⟨P₂, hP₂', hxP⟩) hxr))⟩
      · have hP₁' : P₁ ∈ pieces₀ := (Finset.mem_erase.mp h1).2
        have hne1 : P₁ ≠ P₀ := (Finset.mem_erase.mp h1).1
        dsimp only [Function.onFun, id_eq]
        rw [Finset.disjoint_union_right]
        exact ⟨hpieces₀_disj hP₁' hP₀ hne1, Finset.disjoint_left.mpr (fun x hxP hxr =>
          Finset.disjoint_left.mp hdisj_pr0 (Finset.mem_biUnion.mpr ⟨P₁, hP₁', hxP⟩) hxr)⟩
      · exact hpieces₀_disj (Finset.mem_erase.mp h1).2 (Finset.mem_erase.mp h2).2 hne
    · rw [Finset.biUnion_insert, ← hunion_eq0]
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, id_eq]
      constructor
      · rintro ((hxP₀ | hx_rem) | ⟨P, ⟨_, hP⟩, hxP⟩)
        · exact Or.inl ⟨P₀, hP₀, hxP₀⟩
        · exact Or.inr hx_rem
        · exact Or.inl ⟨P, hP, hxP⟩
      · rintro (⟨P, hP, hxP⟩ | hx_rem)
        · by_cases hPP₀ : P = P₀
          · subst hPP₀; exact Or.inl (Or.inl hxP)
          · exact Or.inr ⟨P, ⟨hPP₀, hP⟩, hxP⟩
        · exact Or.inl (Or.inr hx_rem)
    · intro P hP
      rcases Finset.mem_insert.mp hP with rfl | hP'
      · have hp0 := hp₀_props P₀ hP₀
        refine ⟨G.subgraphConn_union P₀ rem₀ hp0.1 hrem₀_conn ⟨b, hbP₀, a, ha_rem, by
          rw [G.adjVert_symm]; exact hab⟩, ?_, ?_⟩
        · exact le_trans hp0.2.1 (Finset.card_le_card Finset.subset_union_left)
        · have hcu := Finset.card_union_le P₀ rem₀
          omega
      · have hp := hp₀_props P (Finset.mem_erase.mp hP').2
        exact ⟨hp.1, hp.2.1, by omega⟩

/-! ### Part 2C: Existence of Degree-32 `(4/5)`-Balancing Expander Matchings (`walks.md` §2) -/

lemma perm_cut_count_le (D₀ : ℕ) (S : Finset (Fin D₀)) (k : ℕ) (hk : k ≤ S.card) :
    ((Finset.univ : Finset (Equiv.Perm (Fin D₀))).filter
        (fun π => (S.filter (fun x => π x ∉ S)).card = k)).card *
      Nat.choose D₀ (S.card - k) ≤
      (Nat.choose S.card k) ^ 2 * D₀.factorial := by
  classical
  let P := (Finset.univ : Finset (Equiv.Perm (Fin D₀))).filter
    (fun π => (S.filter (fun x => π x ∉ S)).card = k)
  let r := S.card
  let C := S.powersetCard (r - k)
  let piece : Finset (Fin D₀) → Finset (Fin D₀) → Finset (Equiv.Perm (Fin D₀)) := fun A B =>
    P.filter (fun π => S.filter (fun x => π x ∈ S) = A ∧
      (S.filter (fun x => π x ∈ S)).image π = B)
  have hcover : P ⊆ (C ×ˢ C).biUnion (fun p => piece p.1 p.2) := by
    intro π hπ
    have hcard_out : (S.filter (fun x => π x ∉ S)).card = k := (Finset.mem_filter.mp hπ).2
    let A := S.filter (fun x => π x ∈ S)
    have hsum : A.card + (S.filter (fun x => π x ∉ S)).card = S.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [A, Finset.mem_union, Finset.mem_filter]
        tauto
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hA_card : A.card = r - k := by
      rw [hcard_out] at hsum
      omega
    have hA_mem : A ∈ C := Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hA_card⟩
    let B := A.image π
    have hB_sub : B ⊆ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    have hB_card : B.card = r - k := by
      rw [Finset.card_image_of_injective A π.injective, hA_card]
    have hB_mem : B ∈ C := Finset.mem_powersetCard.mpr ⟨hB_sub, hB_card⟩
    exact Finset.mem_biUnion.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hA_mem, hB_mem⟩,
      Finset.mem_filter.mpr ⟨hπ, rfl, rfl⟩⟩
  have hpiece_le : ∀ A ∈ C, ∀ B ∈ C,
      (piece A B).card ≤ (r - k).factorial * (D₀ - (r - k)).factorial := by
    intro A hA B hB
    have hAc : A.card = r - k := (Finset.mem_powersetCard.mp hA).2
    have hBc : B.card = r - k := (Finset.mem_powersetCard.mp hB).2
    let T := ({ x : Fin D₀ // x ∈ A } ≃ { y : Fin D₀ // y ∈ B }) ×
      ({ x : Fin D₀ // x ∉ A } ≃ { y : Fin D₀ // y ∉ B })
    have hT_card : Fintype.card T = (r - k).factorial * (D₀ - (r - k)).factorial := by
      rw [Fintype.card_prod]
      have hcA : Fintype.card { x : Fin D₀ // x ∈ A } = r - k := by
        rw [Fintype.card_coe]; exact hAc
      have hcB : Fintype.card { y : Fin D₀ // y ∈ B } = r - k := by
        rw [Fintype.card_coe]; exact hBc
      have hcAc : Fintype.card { x : Fin D₀ // x ∉ A } = D₀ - (r - k) := by
        have hs := Fintype.card_subtype_compl (fun x : Fin D₀ => x ∈ A)
        rw [Fintype.card_fin, Fintype.card_coe, hAc] at hs
        exact hs
      have hcBc : Fintype.card { y : Fin D₀ // y ∉ B } = D₀ - (r - k) := by
        have hs := Fintype.card_subtype_compl (fun y : Fin D₀ => y ∈ B)
        rw [Fintype.card_fin, Fintype.card_coe, hBc] at hs
        exact hs
      have he1 : ({ x : Fin D₀ // x ∈ A } ≃ { y : Fin D₀ // y ∈ B }) ≃
          Equiv.Perm { x : Fin D₀ // x ∈ A } :=
        Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq (hcB.trans hcA.symm))
      have he2 : ({ x : Fin D₀ // x ∉ A } ≃ { y : Fin D₀ // y ∉ B }) ≃
          Equiv.Perm { x : Fin D₀ // x ∉ A } :=
        Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq (hcBc.trans hcAc.symm))
      rw [Fintype.card_congr he1, Fintype.card_congr he2, Fintype.card_perm, Fintype.card_perm,
        hcA, hcAc]
    have hinj : ∀ π ∈ piece A B, ∃ t : T,
        (∀ x (hx : x ∈ A), (t.1 ⟨x, hx⟩).1 = π x) ∧
        (∀ x (hx : x ∉ A), (t.2 ⟨x, hx⟩).1 = π x) := by
      intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨hπA, hπB⟩
      let he1 : { x : Fin D₀ // x ∈ A } ≃ { y : Fin D₀ // y ∈ B } :=
        { toFun := fun ⟨x0, hx0⟩ =>
            ⟨π x0, by rw [← hπB, hπA]; exact Finset.mem_image_of_mem _ hx0⟩
          invFun := fun ⟨y0, hy0⟩ =>
            ⟨π.symm y0, by
              have hy : y0 ∈ (S.filter (fun z => π z ∈ S)).image π := hπB ▸ hy0
              rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
              rw [← hπA, ← hxy, π.symm_apply_apply]; exact hx⟩
          left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1) }
      let he2 : { x : Fin D₀ // x ∉ A } ≃ { y : Fin D₀ // y ∉ B } :=
        { toFun := fun ⟨x0, hx0⟩ =>
            ⟨π x0, fun hy => hx0 (by
              have hy' : π x0 ∈ (S.filter (fun z => π z ∈ S)).image π := hπB ▸ hy
              rcases Finset.mem_image.mp hy' with ⟨z, hz, hzx⟩
              rw [← hπA, ← π.injective hzx]; exact hz)⟩
          invFun := fun ⟨y0, hy0⟩ =>
            ⟨π.symm y0, fun hx => hy0 (by
              have hx' : π.symm y0 ∈ S.filter (fun z => π z ∈ S) := hπA ▸ hx
              rw [← hπB]
              exact Finset.mem_image.mpr ⟨π.symm y0, hx', π.apply_symm_apply y0⟩)⟩
          left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1) }
      exact ⟨(he1, he2), fun _ _ => rfl, fun _ _ => rfl⟩
    let t0 : T := (Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hAc, hBc]),
      Fintype.equivOfCardEq (by
        have h1 := Fintype.card_subtype_compl (fun x : Fin D₀ => x ∈ A)
        have h2 := Fintype.card_subtype_compl (fun y : Fin D₀ => y ∈ B)
        rw [Fintype.card_fin, Fintype.card_coe, hAc] at h1
        rw [Fintype.card_fin, Fintype.card_coe, hBc] at h2
        rw [h1, h2]))
    let f' : Equiv.Perm (Fin D₀) → T := fun π =>
      if hπ : π ∈ piece A B then Classical.choose (hinj π hπ) else t0
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn f' (fun _ _ => Finset.mem_univ _) ?_
    intro π₁ h₁ π₂ h₂ heq
    have h₁' : π₁ ∈ piece A B := h₁
    have h₂' : π₂ ∈ piece A B := h₂
    have hs1 := Classical.choose_spec (hinj π₁ h₁')
    have hs2 := Classical.choose_spec (hinj π₂ h₂')
    dsimp only [f'] at heq
    rw [dif_pos h₁', dif_pos h₂'] at heq
    ext x
    by_cases hx : x ∈ A
    · have h_val := congrArg (fun t : T => (t.1 ⟨x, hx⟩).1) heq
      rw [hs1.1 x hx, hs2.1 x hx] at h_val
      exact congrArg Fin.val h_val
    · have h_val := congrArg (fun t : T => (t.2 ⟨x, hx⟩).1) heq
      rw [hs1.2 x hx, hs2.2 x hx] at h_val
      exact congrArg Fin.val h_val
  have hP_le : P.card ≤ C.card ^ 2 * ((r - k).factorial * (D₀ - (r - k)).factorial) := by
    calc P.card
        ≤ ((C ×ˢ C).biUnion (fun p => piece p.1 p.2)).card := Finset.card_le_card hcover
      _ ≤ ∑ p ∈ C ×ˢ C, (piece p.1 p.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ C ×ˢ C, (r - k).factorial * (D₀ - (r - k)).factorial :=
          Finset.sum_le_sum (fun p hp => hpiece_le p.1 (Finset.mem_product.mp hp).1
            p.2 (Finset.mem_product.mp hp).2)
      _ = (C ×ˢ C).card * ((r - k).factorial * (D₀ - (r - k)).factorial) := by simp
      _ = C.card ^ 2 * ((r - k).factorial * (D₀ - (r - k)).factorial) := by
          rw [Finset.card_product, sq]
  have hC_card : C.card = Nat.choose r k := by
    rw [Finset.card_powersetCard, ← Nat.choose_symm hk]
  rw [hC_card] at hP_le
  by_cases hrk : r - k ≤ D₀
  · have hch := Nat.choose_mul_factorial_mul_factorial hrk
    calc P.card * Nat.choose D₀ (S.card - k)
        ≤ (Nat.choose r k ^ 2 * ((r - k).factorial * (D₀ - (r - k)).factorial)) *
            Nat.choose D₀ (r - k) := Nat.mul_le_mul_right _ hP_le
      _ = Nat.choose r k ^ 2 *
            (Nat.choose D₀ (r - k) * (r - k).factorial * (D₀ - (r - k)).factorial) := by ring
      _ = Nat.choose r k ^ 2 * D₀.factorial := by rw [hch]
  · have hz : Nat.choose D₀ (S.card - k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hz, mul_zero]
    exact Nat.zero_le _

lemma card_tuple_filter_le (B Q : ℕ) (P : (Fin 16 → Fin B) → Prop) [DecidablePred P]
    (hP : ∀ q, P q → ∑ m : Fin 16, (q m).val ≤ Q) :
    (Finset.univ.filter P).card ≤ Nat.choose (Q + 16) 16 := by
  classical
  let TSet := Finset.univ.filter P
  let pos : TSet → Fin 16 → Fin (Q + 16) :=
    fun q m => ⟨(∑ j ∈ Finset.univ.filter (fun j : Fin 16 => j ≤ m), (q.1 j).val) + m.val, by
      have hs : ∑ j ∈ Finset.univ.filter (fun j : Fin 16 => j ≤ m), (q.1 j).val ≤
          ∑ j : Fin 16, (q.1 j).val :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have hq := hP q.1 (Finset.mem_filter.mp q.2).2
      have hm := m.isLt
      omega⟩
  have hstrict : ∀ q, StrictMono (pos q) := by
    intro q m₁ m₂ hlt
    change (pos q m₁).val < (pos q m₂).val
    dsimp only [pos]
    have hsub : Finset.univ.filter (fun j : Fin 16 => j ≤ m₁) ⊆
        Finset.univ.filter (fun j : Fin 16 => j ≤ m₂) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_trans (Finset.mem_filter.mp hj).2 (le_of_lt hlt)⟩
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin 16 => (q.1 j).val)
      hsub (fun _ _ _ => Nat.zero_le _)
    have hm : m₁.val < m₂.val := hlt
    omega
  let toSet : TSet → (Finset.univ : Finset (Fin (Q + 16))).powersetCard 16 :=
    fun q => ⟨Finset.univ.image (pos q), Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective Finset.univ (hstrict q).injective, Finset.card_fin]⟩⟩
  have hinj : Function.Injective toSet := by
    intro q₁ q₂ heq
    have hset : Finset.univ.image (pos q₁) = Finset.univ.image (pos q₂) :=
      congrArg Subtype.val heq
    have hpos_eq : ∀ i : ℕ, ∀ hi : i < 16, pos q₁ ⟨i, hi⟩ = pos q₂ ⟨i, hi⟩ := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        have hmem1 : pos q₁ ⟨i, hi⟩ ∈ Finset.univ.image (pos q₂) := by
          rw [← hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rcases Finset.mem_image.mp hmem1 with ⟨k₂, _, hk2⟩
        have hmem2 : pos q₂ ⟨i, hi⟩ ∈ Finset.univ.image (pos q₁) := by
          rw [hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rcases Finset.mem_image.mp hmem2 with ⟨k₁, _, hk1⟩
        have hk2_ge : i ≤ k₂.val := by
          by_contra hlt
          have hlt' : k₂.val < i := by omega
          have he := ih k₂.val hlt' k₂.isLt
          have hlt_pos : pos q₁ ⟨k₂.val, k₂.isLt⟩ < pos q₁ ⟨i, hi⟩ :=
            hstrict q₁ (Fin.mk_lt_mk.mpr hlt')
          rw [he] at hlt_pos
          have hfin : (⟨k₂.val, k₂.isLt⟩ : Fin 16) = k₂ := Fin.eta _ _
          rw [hfin, hk2] at hlt_pos
          exact lt_irrefl _ hlt_pos
        have hk1_ge : i ≤ k₁.val := by
          by_contra hlt
          have hlt' : k₁.val < i := by omega
          have he := ih k₁.val hlt' k₁.isLt
          have hlt_pos : pos q₂ ⟨k₁.val, k₁.isLt⟩ < pos q₂ ⟨i, hi⟩ :=
            hstrict q₂ (Fin.mk_lt_mk.mpr hlt')
          rw [← he] at hlt_pos
          have hfin : (⟨k₁.val, k₁.isLt⟩ : Fin 16) = k₁ := Fin.eta _ _
          rw [hfin, hk1] at hlt_pos
          exact lt_irrefl _ hlt_pos
        have hle1 : pos q₁ ⟨i, hi⟩ ≤ pos q₂ ⟨i, hi⟩ := by
          calc pos q₁ ⟨i, hi⟩ ≤ pos q₁ k₁ := (hstrict q₁).monotone (Fin.mk_le_mk.mpr hk1_ge)
            _ = pos q₂ ⟨i, hi⟩ := hk1
        have hle2 : pos q₂ ⟨i, hi⟩ ≤ pos q₁ ⟨i, hi⟩ := by
          calc pos q₂ ⟨i, hi⟩ ≤ pos q₂ k₂ := (hstrict q₂).monotone (Fin.mk_le_mk.mpr hk2_ge)
            _ = pos q₁ ⟨i, hi⟩ := hk2
        exact le_antisymm hle1 hle2
    have hsum_eq : ∀ i : ℕ, ∀ hi : i < 16,
        (∑ j ∈ Finset.univ.filter (fun j : Fin 16 => j ≤ ⟨i, hi⟩), (q₁.1 j).val) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin 16 => j ≤ ⟨i, hi⟩), (q₂.1 j).val) := by
      intro i hi
      have hp := congrArg Fin.val (hpos_eq i hi)
      dsimp only [pos] at hp
      omega
    ext m
    rcases m with ⟨m, hm⟩
    induction m with
    | zero =>
      have hs0 := hsum_eq 0 hm
      have hfilt : Finset.univ.filter (fun j : Fin 16 => j ≤ ⟨0, hm⟩) = {⟨0, hm⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Fin.ext (Nat.eq_zero_of_le_zero h), fun h => by rw [h]⟩
      rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at hs0
      exact hs0
    | succ m _ =>
      have hs1 := hsum_eq (m + 1) hm
      have hs0 := hsum_eq m (by omega)
      have hsplit : ∀ q : Fin 16 → Fin B,
          (∑ j ∈ Finset.univ.filter (fun j : Fin 16 => j ≤ ⟨m + 1, hm⟩), (q j).val) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin 16 => j ≤ ⟨m, by omega⟩), (q j).val) +
            (q ⟨m + 1, hm⟩).val := by
        intro q
        have hnot : (⟨m + 1, hm⟩ : Fin 16) ∉
            Finset.univ.filter (fun j : Fin 16 => j ≤ ⟨m, by omega⟩) := by
          simp [Fin.le_iff_val_le_val]
        have hins : Finset.univ.filter (fun j : Fin 16 => j ≤ ⟨m + 1, hm⟩) =
            insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun j : Fin 16 => j ≤ ⟨m, by omega⟩)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
            Fin.le_iff_val_le_val]
          omega
        rw [hins, Finset.sum_insert hnot, add_comm]
      rw [hsplit q₁.1, hsplit q₂.1, hs0] at hs1
      omega
  have hle := Fintype.card_le_of_injective toSet hinj
  rw [Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin] at hle
  exact hle

lemma pow_le_three_pow_mul_factorial (r : ℕ) : r ^ r ≤ 3 ^ r * r.factorial := by
  have hstep : ∀ n : ℕ, (n + 1) ^ n ≤ 3 * n ^ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h2pow : ∀ j : ℕ, 1 ≤ j → 2 ^ (j - 1) ≤ j.factorial := by
        intro j hj
        induction j with
        | zero => omega
        | succ j ih =>
          rcases Nat.eq_zero_or_pos j with rfl | hj'
          · simp
          · calc 2 ^ j = 2 * 2 ^ (j - 1) := by
                  rw [← pow_succ', Nat.sub_add_cancel hj']
              _ ≤ (j + 1) * j.factorial := Nat.mul_le_mul (by omega) (ih hj')
              _ = (j + 1).factorial := (Nat.factorial_succ j).symm
      have hbin : (n + 1) ^ n = ∑ j ∈ Finset.range (n + 1),
          1 ^ j * n ^ (n - j) * Nat.choose n j := by
        simpa [add_comm] using add_pow 1 n n
      have hmul : 2 ^ (n - 1) * (n + 1) ^ n ≤ 2 ^ (n - 1) * (3 * n ^ n) := by
        rw [hbin, Finset.mul_sum]
        have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h0 : 2 ^ (n - 1) * (1 ^ 0 * n ^ (n - 0) * Nat.choose n 0) = 2 ^ (n - 1) * n ^ n := by
          simp
        rw [h0]
        have hrest : ∑ j ∈ Finset.Icc 1 n, 2 ^ (n - 1) * (1 ^ j * n ^ (n - j) * Nat.choose n j) ≤
            ∑ j ∈ Finset.Icc 1 n, 2 ^ (n - j) * n ^ n := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
          have hdesc : j.factorial * Nat.choose n j ≤ n ^ j := by
            rw [← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow n j
          have h2j : 2 ^ (j - 1) * Nat.choose n j ≤ n ^ j :=
            le_trans (Nat.mul_le_mul_right _ (h2pow j hj1)) hdesc
          have hpow2 : 2 ^ (n - 1) = 2 ^ (n - j) * 2 ^ (j - 1) := by
            rw [← pow_add]; congr 1; omega
          have hpow_n : n ^ j * n ^ (n - j) = n ^ n := by
            rw [← pow_add]; congr 1; omega
          calc 2 ^ (n - 1) * (1 ^ j * n ^ (n - j) * Nat.choose n j)
              = 2 ^ (n - j) * ((2 ^ (j - 1) * Nat.choose n j) * n ^ (n - j)) := by
                  rw [hpow2]; simp only [one_pow, one_mul]; ring
            _ ≤ 2 ^ (n - j) * (n ^ j * n ^ (n - j)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2j)
            _ = 2 ^ (n - j) * n ^ n := by rw [hpow_n]
        have hgeom : ∑ j ∈ Finset.Icc 1 n, 2 ^ (n - j) ≤ 2 ^ n := by
          have hinj : ∀ j ∈ Finset.Icc 1 n, n - j ∈ Finset.range n := fun j hj => by
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
            exact Finset.mem_range.mpr (by omega)
          have hpow_sum : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k + 1 = 2 ^ m := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm => rw [Finset.sum_range_succ, pow_succ']; omega
          calc ∑ j ∈ Finset.Icc 1 n, 2 ^ (n - j)
              = ∑ k ∈ (Finset.Icc 1 n).image (fun j => n - j), 2 ^ k := by
                  rw [Finset.sum_image]
                  intro a ha b hb hab
                  rcases Finset.mem_Icc.mp ha with ⟨_, han⟩
                  rcases Finset.mem_Icc.mp hb with ⟨_, hbn⟩
                  dsimp only at hab
                  omega
            _ ≤ ∑ k ∈ Finset.range n, 2 ^ k := Finset.sum_le_sum_of_subset
                  (fun k hk => by
                    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩; exact hinj j hj)
            _ ≤ 2 ^ n := by have := hpow_sum n; omega
        calc 2 ^ (n - 1) * n ^ n +
                ∑ j ∈ Finset.Icc 1 n, 2 ^ (n - 1) * (1 ^ j * n ^ (n - j) * Nat.choose n j)
            ≤ 2 ^ (n - 1) * n ^ n + ∑ j ∈ Finset.Icc 1 n, 2 ^ (n - j) * n ^ n :=
                Nat.add_le_add_left hrest _
          _ = (2 ^ (n - 1) + ∑ j ∈ Finset.Icc 1 n, 2 ^ (n - j)) * n ^ n := by
                rw [← Finset.sum_mul, add_mul]
          _ ≤ (2 ^ (n - 1) + 2 ^ n) * n ^ n := Nat.mul_le_mul_right _ (Nat.add_le_add_left hgeom _)
          _ = 2 ^ (n - 1) * (3 * n ^ n) := by
                have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
                  rw [← pow_succ', Nat.sub_add_cancel hn]
                rw [h2n]; ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  induction r with
  | zero => simp
  | succ r ih =>
    calc (r + 1) ^ (r + 1) = (r + 1) * (r + 1) ^ r := by rw [pow_succ']
      _ ≤ (r + 1) * (3 * r ^ r) := Nat.mul_le_mul_left _ (hstep r)
      _ ≤ (r + 1) * (3 * (3 ^ r * r.factorial)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ = 3 ^ (r + 1) * (r + 1).factorial := by
            rw [Nat.factorial_succ, pow_succ']; ring

lemma choose_mul_pow_le (D₀ r : ℕ) : Nat.choose D₀ r * r ^ r ≤ (3 * D₀) ^ r := by
  have h1 : Nat.choose D₀ r * r.factorial ≤ D₀ ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow D₀ r
  have h2 := pow_le_three_pow_mul_factorial r
  have hmul : (Nat.choose D₀ r * r ^ r) * r.factorial ≤ (3 * D₀) ^ r * r.factorial := by
    calc (Nat.choose D₀ r * r ^ r) * r.factorial
        = (Nat.choose D₀ r * r.factorial) * r ^ r := by ring
      _ ≤ D₀ ^ r * (3 ^ r * r.factorial) := Nat.mul_le_mul h1 h2
      _ = (3 * D₀) ^ r * r.factorial := by rw [mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos r)

lemma pow_le_pow_mul_choose (D₀ r j : ℕ) (hjr : j ≤ r) (hrD : r ≤ D₀) :
    D₀ ^ j ≤ r ^ j * Nat.choose D₀ j := by
  have hprod : ∏ i ∈ Finset.range j, (D₀ * (j - i)) ≤
      ∏ i ∈ Finset.range j, (r * (D₀ - i)) := by
    refine Finset.prod_le_prod' (fun i hi => ?_)
    have hij : i < j := Finset.mem_range.mp hi
    zify [show i ≤ D₀ by omega, show i ≤ j by omega]
    nlinarith
  have hl : ∏ i ∈ Finset.range j, (D₀ * (j - i)) = D₀ ^ j * j.factorial := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have hr : ∏ i ∈ Finset.range j, (r * (D₀ - i)) = r ^ j * (Nat.choose D₀ j * j.factorial) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    ring
  rw [hl, hr, ← mul_assoc] at hprod
  exact Nat.le_of_mul_le_mul_right hprod (Nat.factorial_pos j)

lemma prod_choose_pow125_lt (r : ℕ) (hr : 1 ≤ r) (q : Fin 16 → ℕ)
    (hq : ∀ m, q m ≤ r) (hsum : 5 * ∑ m : Fin 16, q m < 4 * r) :
    (∏ m : Fin 16, Nat.choose r (q m)) ^ 125 < 2 ^ (574 * r) := by
  have hterm : ∀ m : Fin 16, Nat.choose r (q m) * 19 ^ (r - q m) ≤ 20 ^ r := by
    intro m
    have hbin : (1 + 19) ^ r = ∑ j ∈ Finset.range (r + 1), 1 ^ j * 19 ^ (r - j) * Nat.choose r j :=
      add_pow 1 19 r
    have hle := Finset.single_le_sum (f := fun j => 1 ^ j * 19 ^ (r - j) * Nat.choose r j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hq m)))
    simpa [mul_comm, mul_assoc] using hle.trans hbin.symm.le
  have hprod : (∏ m : Fin 16, Nat.choose r (q m)) *
      19 ^ (∑ m : Fin 16, (r - q m)) ≤ (20 ^ r) ^ 16 := by
    calc (∏ m : Fin 16, Nat.choose r (q m)) * 19 ^ (∑ m : Fin 16, (r - q m))
        = ∏ m : Fin 16, (Nat.choose r (q m) * 19 ^ (r - q m)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ _m : Fin 16, 20 ^ r := Finset.prod_le_prod' (fun m _ => hterm m)
      _ = (20 ^ r) ^ 16 := by simp
  have hsum_ge : 76 * r ≤ 5 * ∑ m : Fin 16, (r - q m) := by
    have hsplit : ∑ m : Fin 16, (r - q m) + ∑ m : Fin 16, q m = 16 * r := by
      rw [← Finset.sum_add_distrib]
      calc ∑ m : Fin 16, ((r - q m) + q m) = ∑ _m : Fin 16, r :=
            Finset.sum_congr rfl (fun m _ => Nat.sub_add_cancel (hq m))
        _ = 16 * r := by simp
    omega
  have h19 : 19 ^ (1900 * r) ≤ (19 ^ (∑ m : Fin 16, (r - q m))) ^ 125 := by
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by omega) ?_
    calc 1900 * r = 25 * (76 * r) := by ring
      _ ≤ 25 * (5 * ∑ m : Fin 16, (r - q m)) := Nat.mul_le_mul_left 25 hsum_ge
      _ = (∑ m : Fin 16, (r - q m)) * 125 := by ring
  have h20 : ((20 ^ r) ^ 16) ^ 125 < 2 ^ (574 * r) * 19 ^ (1900 * r) := by
    have hc := Walks.balancing_graph_expansion_constants.1
    have hpow := Nat.pow_lt_pow_left hc (show 2 * r ≠ 0 by omega)
    calc ((20 ^ r) ^ 16) ^ 125 = 20 ^ (r * 16 * 125) := by rw [← pow_mul, ← pow_mul, mul_assoc]
      _ = 20 ^ (1000 * (2 * r)) := by congr 1; ring
      _ = (20 ^ 1000) ^ (2 * r) := by rw [pow_mul]
      _ < (2 ^ 287 * 19 ^ 950) ^ (2 * r) := hpow
      _ = (2 ^ 287) ^ (2 * r) * (19 ^ 950) ^ (2 * r) := by rw [mul_pow]
      _ = 2 ^ (287 * (2 * r)) * 19 ^ (950 * (2 * r)) := by rw [← pow_mul, ← pow_mul]
      _ = 2 ^ (574 * r) * 19 ^ (1900 * r) := by
            congr 1 <;> [congr 1; congr 1] <;> ring
  have hmul : (∏ m : Fin 16, Nat.choose r (q m)) ^ 125 * 19 ^ (1900 * r) <
      2 ^ (574 * r) * 19 ^ (1900 * r) := by
    calc (∏ m : Fin 16, Nat.choose r (q m)) ^ 125 * 19 ^ (1900 * r)
        ≤ (∏ m : Fin 16, Nat.choose r (q m)) ^ 125 *
            (19 ^ (∑ m : Fin 16, (r - q m))) ^ 125 := Nat.mul_le_mul_left _ h19
      _ = ((∏ m : Fin 16, Nat.choose r (q m)) *
            19 ^ (∑ m : Fin 16, (r - q m))) ^ 125 := by rw [mul_pow]
      _ ≤ ((20 ^ r) ^ 16) ^ 125 := Nat.pow_le_pow_left hprod 125
      _ < 2 ^ (574 * r) * 19 ^ (1900 * r) := h20
  exact Nat.lt_of_mul_lt_mul_right hmul

private noncomputable def expTermBound (r : ℕ) : ℝ :=
  if r = 1 then (1 / 10 : ℝ)
  else if r = 2 then (1 / 6 : ℝ)
  else if r = 3 then (1 / 7 : ℝ)
  else if r = 4 then (1 / 12 : ℝ)
  else if r = 5 then (1 / 100 : ℝ)
  else if r = 6 then (1 / 200 : ℝ)
  else if r = 7 then (1 / 500 : ℝ)
  else (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (r - 8)

private lemma prod_div_pow_le_prod_choose (D₀ r : ℕ) (hr1 : 1 ≤ r) (hrD : r ≤ D₀)
    (f : Fin 16 → ℕ) (_hf : ∀ m, f m ≤ r) :
    ((D₀ : ℝ) / (r : ℝ)) ^ (∑ m : Fin 16, (r - f m)) ≤
      ∏ m : Fin 16, (Nat.choose D₀ (r - f m) : ℝ) := by
  have h1 : ((D₀ : ℝ) / (r : ℝ)) ^ (∑ m : Fin 16, (r - f m)) =
      ∏ m : Fin 16, ((D₀ : ℝ) / (r : ℝ)) ^ (r - f m) :=
    (Finset.prod_pow_eq_pow_sum Finset.univ (fun m => r - f m) ((D₀ : ℝ) / (r : ℝ))).symm
  rw [h1]
  refine Finset.prod_le_prod (fun _ _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) _) (fun m _ => ?_)
  have hle := pow_le_pow_mul_choose D₀ r (r - f m) (Nat.sub_le _ _) hrD
  have hle_r : (D₀ : ℝ) ^ (r - f m) ≤
      (r : ℝ) ^ (r - f m) * (Nat.choose D₀ (r - f m) : ℝ) := by exact_mod_cast hle
  have hr_pos : (0 : ℝ) < (r : ℝ) ^ (r - f m) := pow_pos (Nat.cast_pos.mpr hr1) _
  rw [div_pow, div_le_iff₀ hr_pos]
  simpa [mul_comm] using hle_r

private lemma choose_add16_eq (Q M : ℕ)
    (h : ∏ i ∈ Finset.range 16, (Q + 16 - i) = M * (16).factorial) :
    Nat.choose (Q + 16) 16 = M := by
  refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos 16) ?_
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range, h]

private lemma nat_pow_le_pow_left' {a b : ℕ} (h : a ≤ b) : ∀ k : ℕ, a ^ k ≤ b ^ k
  | 0 => le_rfl
  | k + 1 => Nat.mul_le_mul (nat_pow_le_pow_left' h k) h

private lemma choose_tuple_case {C d e M E : ℕ} (hd : 0 < d) (hE : 25 * e ≤ E)
    (hC : C = M) (h5 : (M * d) ^ 5 ≤ 2 ^ e) :
    (C : ℝ) ^ 125 / (2 : ℝ) ^ E ≤ (1 / (d : ℝ)) ^ 125 := by
  have h5' : ((M * d) ^ 5) ^ 25 ≤ (2 ^ e) ^ 25 := nat_pow_le_pow_left' h5 25
  have h5'' : M ^ 125 * d ^ 125 = ((M * d) ^ 5) ^ 25 := by
    rw [show (125 : ℕ) = 5 * 25 from rfl, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  have he' : (2 ^ e) ^ 25 ≤ 2 ^ E := by
    rw [← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right (by omega) hE
  have hnat : C ^ 125 * d ^ 125 ≤ 2 ^ E := by
    rw [hC]
    exact h5''.trans_le (h5'.trans he')
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ E := pow_pos (by norm_num) _
  have hd125_pos : (0 : ℝ) < (d : ℝ) ^ 125 := pow_pos hd_pos _
  rw [div_pow, one_pow, div_le_div_iff₀ h2_pos hd125_pos, one_mul]
  have hnat_r : ((C ^ 125 * d ^ 125 : ℕ) : ℝ) ≤ ((2 ^ E : ℕ) : ℝ) := by exact_mod_cast hnat
  simpa [Nat.cast_pow, Nat.cast_mul] using hnat_r

private lemma choose_tuple_pow125_le (r : ℕ) (hr1 : 1 ≤ r) :
    (Nat.choose ((4 * r - 1) / 5 + 16) 16 : ℝ) ^ 125 / (2 : ℝ) ^ (427 * r) ≤
      (expTermBound r) ^ 125 := by
  let Q := (4 * r - 1) / 5
  have hcase : ∀ d e M : ℕ, 0 < d → expTermBound r = 1 / (d : ℝ) →
      25 * e ≤ 427 * r → Nat.choose (Q + 16) 16 = M → (M * d) ^ 5 ≤ 2 ^ e →
      (Nat.choose (Q + 16) 16 : ℝ) ^ 125 / (2 : ℝ) ^ (427 * r) ≤ (expTermBound r) ^ 125 := by
    intro d e M hd heq hexp hM h5
    rw [heq]
    exact choose_tuple_case hd hexp hM h5
  by_cases h1 : r = 1
  · subst h1
    exact hcase 10 17 1 (by omega) (by dsimp [expTermBound]) (by omega)
      (choose_add16_eq _ 1 (by decide)) (by norm_num)
  by_cases h2 : r = 2
  · subst h2
    exact hcase 6 34 17 (by omega) (by dsimp [expTermBound]) (by omega)
      (choose_add16_eq _ 17 (by decide)) (by norm_num)
  by_cases h3 : r = 3
  · subst h3
    exact hcase 7 51 153 (by omega) (by dsimp [expTermBound]) (by omega)
      (choose_add16_eq _ 153 (by decide)) (by norm_num)
  by_cases h4 : r = 4
  · subst h4
    exact hcase 12 68 969 (by omega) (by dsimp [expTermBound]) (by omega)
      (choose_add16_eq _ 969 (by decide)) (by norm_num)
  by_cases h5 : r = 5
  · subst h5
    exact hcase 100 85 969 (by omega) (by dsimp [expTermBound]) (by omega)
      (choose_add16_eq _ 969 (by decide)) (by norm_num)
  by_cases h6 : r = 6
  · subst h6
    exact hcase 200 102 4845 (by omega) (by dsimp [expTermBound]) (by omega)
      (choose_add16_eq _ 4845 (by decide)) (by norm_num)
  by_cases h7 : r = 7
  · subst h7
    exact hcase 500 119 20349 (by omega) (by dsimp [expTermBound]) (by omega)
      (choose_add16_eq _ 20349 (by decide)) (by norm_num)
  have hr8 : 8 ≤ r := by omega
  have htb8 : expTermBound r = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (r - 8) := by
    dsimp only [expTermBound]
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7]
  rw [htb8]
  have hch_2pow : Nat.choose (Q + 16) 16 ≤ 2 ^ (Q + 16) := by
    have hs := Nat.sum_range_choose (Q + 16)
    have hmem := Finset.single_le_sum (f := fun k => Nat.choose (Q + 16) k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 16 < Q + 16 + 1))
    exact hmem.trans hs.le
  have hch_r : (Nat.choose (Q + 16) 16 : ℝ) ^ 125 ≤ (2 : ℝ) ^ (100 * r + 2000) := by
    have h1' : (Nat.choose (Q + 16) 16 : ℝ) ≤ (2 : ℝ) ^ (Q + 16) := by exact_mod_cast hch_2pow
    calc (Nat.choose (Q + 16) 16 : ℝ) ^ 125
        ≤ ((2 : ℝ) ^ (Q + 16)) ^ 125 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1' 125
      _ = (2 : ℝ) ^ ((Q + 16) * 125) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (100 * r + 2000) := by
            refine pow_le_pow_right₀ (by norm_num) ?_
            have hQ : 5 * Q ≤ 4 * r := by dsimp only [Q]; omega
            omega
  have hexp_le : 100 * r + 2000 + 125 * (4 + (r - 8)) ≤ 427 * r := by omega
  have hrhs_eq : ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (r - 8)) ^ 125 =
      1 / (2 : ℝ) ^ (125 * (4 + (r - 8))) := by
    have h16 : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4 := by norm_num
    rw [h16, ← pow_add, ← pow_mul, one_div, inv_pow, mul_comm (4 + (r - 8)) 125, one_div]
  rw [hrhs_eq, div_le_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _), one_mul]
  calc (Nat.choose (Q + 16) 16 : ℝ) ^ 125 * (2 : ℝ) ^ (125 * (4 + (r - 8)))
      ≤ (2 : ℝ) ^ (100 * r + 2000) * (2 : ℝ) ^ (125 * (4 + (r - 8))) :=
        mul_le_mul_of_nonneg_right hch_r (pow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (100 * r + 2000 + 125 * (4 + (r - 8))) := by rw [← pow_add]
    _ ≤ (2 : ℝ) ^ (427 * r) := pow_le_pow_right₀ (by norm_num) hexp_le

private lemma balancing_q_alg {P Dp C : ℝ} {D₀ r S Q : ℕ} (hr1 : 1 ≤ r) (hrD : 2 * r ≤ D₀)
    (hS : S ≤ Q) (hQ : Q ≤ r) (hden : ((D₀ : ℝ) / (r : ℝ)) ^ (16 * r - S) ≤ Dp)
    (hC_ub : C ≤ (3 * (D₀ : ℝ) / (r : ℝ)) ^ r) :
    P ^ 2 * C / Dp ≤ (3 : ℝ) ^ r * P ^ 2 * (1 / 2 : ℝ) ^ (15 * r - Q) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hD_pos : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDr_pos : (0 : ℝ) < (D₀ : ℝ) / (r : ℝ) := div_pos hD_pos hr_pos
  have hP2 : 0 ≤ P ^ 2 := sq_nonneg _
  have h3Dr_nn : (0 : ℝ) ≤ (3 * (D₀ : ℝ) / (r : ℝ)) ^ r :=
    pow_nonneg (div_nonneg (mul_nonneg (by norm_num) hD_pos.le) hr_pos.le) _
  have h1 : P ^ 2 * C / Dp ≤
      P ^ 2 * (3 * (D₀ : ℝ) / (r : ℝ)) ^ r / ((D₀ : ℝ) / (r : ℝ)) ^ (16 * r - S) :=
    div_le_div₀ (mul_nonneg hP2 h3Dr_nn) (mul_le_mul_of_nonneg_left hC_ub hP2)
      (pow_pos hDr_pos _) hden
  have hDr_ne : ((D₀ : ℝ) / (r : ℝ)) ^ r ≠ 0 := (pow_pos hDr_pos _).ne'
  have hpow_sub : ((D₀ : ℝ) / (r : ℝ)) ^ (16 * r - S) =
      ((D₀ : ℝ) / (r : ℝ)) ^ r * ((D₀ : ℝ) / (r : ℝ)) ^ (15 * r - S) := by
    rw [← pow_add]; congr 1; omega
  have h2 : P ^ 2 * (3 * (D₀ : ℝ) / (r : ℝ)) ^ r / ((D₀ : ℝ) / (r : ℝ)) ^ (16 * r - S) =
      (3 : ℝ) ^ r * P ^ 2 * ((r : ℝ) / (D₀ : ℝ)) ^ (15 * r - S) := by
    rw [mul_div_assoc (3 : ℝ), mul_pow, hpow_sub]
    have hnum_rw : P ^ 2 * ((3 : ℝ) ^ r * ((D₀ : ℝ) / (r : ℝ)) ^ r) =
        ((3 : ℝ) ^ r * P ^ 2) * ((D₀ : ℝ) / (r : ℝ)) ^ r := by ring
    rw [hnum_rw, mul_comm (((D₀ : ℝ) / (r : ℝ)) ^ r), mul_div_mul_right _ _ hDr_ne,
      div_eq_mul_inv, ← inv_pow, inv_div]
  have h3 : (3 : ℝ) ^ r * P ^ 2 * ((r : ℝ) / (D₀ : ℝ)) ^ (15 * r - S) ≤
      (3 : ℝ) ^ r * P ^ 2 * (1 / 2 : ℝ) ^ (15 * r - S) := by
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hr_pos.le hD_pos.le) ?_ _)
      (mul_nonneg (pow_nonneg (by norm_num) _) hP2)
    rw [div_le_div_iff₀ hD_pos (by norm_num)]
    have : (2 : ℝ) * (r : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hrD
    linarith
  have h4 : (3 : ℝ) ^ r * P ^ 2 * (1 / 2 : ℝ) ^ (15 * r - S) ≤
      (3 : ℝ) ^ r * P ^ 2 * (1 / 2 : ℝ) ^ (15 * r - Q) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      (mul_nonneg (pow_nonneg (by norm_num) _) hP2)
  exact h1.trans (h2.trans_le (h3.trans h4))

private lemma balancing_q_le_Q (D₀ r : ℕ) (hr1 : 1 ≤ r) (hrD : 2 * r ≤ D₀)
    (q : Fin 16 → ℕ) (hqm : ∀ m, q m ≤ r) (hsum : 5 * ∑ m : Fin 16, q m < 4 * r) :
    (∏ m : Fin 16, ((Nat.choose r (q m) : ℝ) ^ 2 / (Nat.choose D₀ (r - q m) : ℝ))) *
      (Nat.choose D₀ r : ℝ) ≤
      (3 : ℝ) ^ r * (∏ m : Fin 16, (Nat.choose r (q m) : ℝ)) ^ 2 *
        (1 / 2 : ℝ) ^ (15 * r - (4 * r - 1) / 5) := by
  let Q := (4 * r - 1) / 5
  have hK_le : ∑ m : Fin 16, q m ≤ Q := by dsimp only [Q]; omega
  have hQ_le : Q ≤ r := by dsimp only [Q]; omega
  have hsum_eq : ∑ m : Fin 16, (r - q m) = 16 * r - ∑ m : Fin 16, q m := by
    have : ∑ m : Fin 16, (r - q m) + ∑ m : Fin 16, q m = 16 * r := by
      rw [← Finset.sum_add_distrib]
      calc ∑ m : Fin 16, ((r - q m) + q m) = ∑ _m : Fin 16, r :=
            Finset.sum_congr rfl (fun m _ => Nat.sub_add_cancel (hqm m))
        _ = 16 * r := by simp
    omega
  have hden : ((D₀ : ℝ) / (r : ℝ)) ^ (16 * r - ∑ m : Fin 16, q m) ≤
      ∏ m : Fin 16, (Nat.choose D₀ (r - q m) : ℝ) := by
    rw [← hsum_eq]
    exact prod_div_pow_le_prod_choose D₀ r hr1 (by omega) q hqm
  have hnum_ch : (Nat.choose D₀ r : ℝ) ≤ (3 * (D₀ : ℝ) / (r : ℝ)) ^ r := by
    have hle := choose_mul_pow_le D₀ r
    have hle_r : (Nat.choose D₀ r : ℝ) * (r : ℝ) ^ r ≤ (3 * (D₀ : ℝ)) ^ r := by exact_mod_cast hle
    rw [div_pow, le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hr1) _)]
    exact hle_r
  have hrew : (∏ m : Fin 16, ((Nat.choose r (q m) : ℝ) ^ 2 / (Nat.choose D₀ (r - q m) : ℝ))) *
      (Nat.choose D₀ r : ℝ) =
      (∏ m : Fin 16, (Nat.choose r (q m) : ℝ)) ^ 2 * (Nat.choose D₀ r : ℝ) /
        ∏ m : Fin 16, (Nat.choose D₀ (r - q m) : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_pow, div_mul_eq_mul_div]
  rw [hrew]
  exact balancing_q_alg hr1 hrD hK_le hQ_le hden hnum_ch

private lemma balancing_q_pow125 (r : ℕ) (hr1 : 1 ≤ r) (q : Fin 16 → ℕ)
    (hqm : ∀ m, q m ≤ r) (hsum : 5 * ∑ m : Fin 16, q m < 4 * r) :
    ((Nat.choose ((4 * r - 1) / 5 + 16) 16 : ℝ) * ((3 : ℝ) ^ r *
      (∏ m : Fin 16, (Nat.choose r (q m) : ℝ)) ^ 2 *
      (1 / 2 : ℝ) ^ (15 * r - (4 * r - 1) / 5))) ^ 125 ≤
    ((Nat.choose ((4 * r - 1) / 5 + 16) 16 : ℝ) ^ 125) / (2 : ℝ) ^ (427 * r) := by
  let Q := (4 * r - 1) / 5
  have h3 : ((3 : ℝ) ^ r) ^ 125 ≤ (2 : ℝ) ^ (200 * r) := by
    have h35 : (3 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 8 := by norm_num
    calc ((3 : ℝ) ^ r) ^ 125 = ((3 : ℝ) ^ 5) ^ (25 * r) := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ ((2 : ℝ) ^ 8) ^ (25 * r) := pow_le_pow_left₀ (pow_nonneg (by norm_num) _) h35 _
      _ = (2 : ℝ) ^ (200 * r) := by rw [← pow_mul]; congr 1; ring
  have hp125 : (∏ m : Fin 16, (Nat.choose r (q m) : ℝ)) ^ 125 ≤ (2 : ℝ) ^ (574 * r) := by
    have := prod_choose_pow125_lt r hr1 q hqm hsum
    have hle : ((∏ m : Fin 16, Nat.choose r (q m)) ^ 125 : ℕ) ≤ 2 ^ (574 * r) := this.le
    exact_mod_cast hle
  have hhalf125 : ((1 / 2 : ℝ) ^ (15 * r - Q)) ^ 125 ≤ (1 / 2 : ℝ) ^ (1775 * r) := by
    rw [← pow_mul]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    have hQ : 5 * Q ≤ 4 * r := by dsimp only [Q]; omega
    omega
  have hC2 : ((∏ m : Fin 16, (Nat.choose r (q m) : ℝ)) ^ 2) ^ 125 =
      ((∏ m : Fin 16, (Nat.choose r (q m) : ℝ)) ^ 125) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
  have hpow_eq : ((Nat.choose (Q + 16) 16 : ℝ) * ((3 : ℝ) ^ r *
      (∏ m : Fin 16, (Nat.choose r (q m) : ℝ)) ^ 2 *
      (1 / 2 : ℝ) ^ (15 * r - Q))) ^ 125 =
      (Nat.choose (Q + 16) 16 : ℝ) ^ 125 * ((3 : ℝ) ^ r) ^ 125 *
        ((∏ m : Fin 16, (Nat.choose r (q m) : ℝ)) ^ 125) ^ 2 *
        ((1 / 2 : ℝ) ^ (15 * r - Q)) ^ 125 := by
    rw [mul_pow, mul_pow, mul_pow, hC2]
    simp only [mul_assoc]
  rw [hpow_eq]
  have hC0 : 0 ≤ (Nat.choose (Q + 16) 16 : ℝ) ^ 125 := pow_nonneg (Nat.cast_nonneg _) _
  have h3_0 : (0 : ℝ) ≤ ((∏ m : Fin 16, (Nat.choose r (q m) : ℝ)) ^ 125) ^ 2 := sq_nonneg _
  have h4_0 : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ (15 * r - Q)) ^ 125 :=
    pow_nonneg (pow_nonneg (by norm_num) _) _
  have h2_2 : (0 : ℝ) ≤ (2 : ℝ) ^ (200 * r) := pow_nonneg (by norm_num) _
  have h3_2 : (0 : ℝ) ≤ ((2 : ℝ) ^ (574 * r)) ^ 2 := sq_nonneg _
  have h12 : (Nat.choose (Q + 16) 16 : ℝ) ^ 125 * ((3 : ℝ) ^ r) ^ 125 ≤
      (Nat.choose (Q + 16) 16 : ℝ) ^ 125 * (2 : ℝ) ^ (200 * r) :=
    mul_le_mul_of_nonneg_left h3 hC0
  have h34 : ((∏ m : Fin 16, (Nat.choose r (q m) : ℝ)) ^ 125) ^ 2 ≤
      ((2 : ℝ) ^ (574 * r)) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) _) hp125 2
  have h123 : (Nat.choose (Q + 16) 16 : ℝ) ^ 125 * ((3 : ℝ) ^ r) ^ 125 *
      ((∏ m : Fin 16, (Nat.choose r (q m) : ℝ)) ^ 125) ^ 2 ≤
      (Nat.choose (Q + 16) 16 : ℝ) ^ 125 * (2 : ℝ) ^ (200 * r) * ((2 : ℝ) ^ (574 * r)) ^ 2 :=
    mul_le_mul h12 h34 h3_0 (mul_nonneg hC0 h2_2)
  have h1234 : (Nat.choose (Q + 16) 16 : ℝ) ^ 125 * ((3 : ℝ) ^ r) ^ 125 *
      ((∏ m : Fin 16, (Nat.choose r (q m) : ℝ)) ^ 125) ^ 2 *
      ((1 / 2 : ℝ) ^ (15 * r - Q)) ^ 125 ≤
      (Nat.choose (Q + 16) 16 : ℝ) ^ 125 * (2 : ℝ) ^ (200 * r) * ((2 : ℝ) ^ (574 * r)) ^ 2 *
      (1 / 2 : ℝ) ^ (1775 * r) :=
    mul_le_mul h123 hhalf125 h4_0 (mul_nonneg (mul_nonneg hC0 h2_2) h3_2)
  have hrhs_eq : (Nat.choose (Q + 16) 16 : ℝ) ^ 125 * (2 : ℝ) ^ (200 * r) *
      ((2 : ℝ) ^ (574 * r)) ^ 2 * (1 / 2 : ℝ) ^ (1775 * r) =
      (Nat.choose (Q + 16) 16 : ℝ) ^ 125 / (2 : ℝ) ^ (427 * r) := by
    have hpow_comb : (2 : ℝ) ^ (200 * r) * ((2 : ℝ) ^ (574 * r)) ^ 2 =
        (2 : ℝ) ^ (200 * r + 574 * r * 2) := by rw [← pow_mul, ← pow_add]
    have hdiv : (2 : ℝ) ^ (1775 * r) = (2 : ℝ) ^ (427 * r) *
        (2 : ℝ) ^ (200 * r + 574 * r * 2) := by rw [← pow_add]; congr 1; omega
    have hne : (2 : ℝ) ^ (200 * r + 574 * r * 2) ≠ 0 := (pow_pos (by norm_num) _).ne'
    have hinv : (2 : ℝ) ^ (200 * r) * ((2 : ℝ) ^ (574 * r)) ^ 2 * (1 / 2 : ℝ) ^ (1775 * r) =
        1 / (2 : ℝ) ^ (427 * r) := by
      rw [hpow_comb, one_div, inv_pow, hdiv, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hne,
        one_mul, one_div]
    rw [mul_assoc ((Nat.choose (Q + 16) 16 : ℝ) ^ 125),
      mul_assoc ((Nat.choose (Q + 16) 16 : ℝ) ^ 125), hinv, mul_one_div]
  exact h1234.trans_eq hrhs_eq

private lemma balancing_r_term_le (D₀ r : ℕ) (hr1 : 1 ≤ r) (hrD : 2 * r ≤ D₀) :
    (Nat.choose D₀ r : ℝ) *
      ∑ q ∈ (Finset.univ : Finset (Fin 16 → Fin (r + 1))).filter
          (fun q => 5 * ∑ m : Fin 16, (q m).val < 4 * r),
        (∏ m : Fin 16, ((Nat.choose r (q m).val : ℝ) ^ 2 /
          (Nat.choose D₀ (r - (q m).val) : ℝ))) ≤ expTermBound r := by
  let Q := (4 * r - 1) / 5
  let QFin : Finset (Fin 16 → Fin (r + 1)) :=
    Finset.univ.filter (fun q => 5 * ∑ m : Fin 16, (q m).val < 4 * r)
  have hcnt : (QFin.card : ℝ) ≤ (Nat.choose (Q + 16) 16 : ℝ) := by
    exact_mod_cast card_tuple_filter_le (r + 1) Q
      (fun q : Fin 16 → Fin (r + 1) => 5 * ∑ m : Fin 16, (q m).val < 4 * r)
      (fun _ h => by dsimp only [Q]; omega)
  have hbound125 := choose_tuple_pow125_le r hr1
  have hch_pos : (0 : ℝ) < (Nat.choose (Q + 16) 16 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 16 ≤ Q + 16)
  have htb_nn : 0 ≤ expTermBound r := by
    dsimp only [expTermBound]; split_ifs <;> positivity
  have hterm_each : ∀ q ∈ QFin,
      (Nat.choose D₀ r : ℝ) * (∏ m : Fin 16, ((Nat.choose r (q m).val : ℝ) ^ 2 /
        (Nat.choose D₀ (r - (q m).val) : ℝ))) ≤
      expTermBound r / (Nat.choose (Q + 16) 16 : ℝ) := by
    intro q hq
    have hq_sum : 5 * ∑ m : Fin 16, (q m).val < 4 * r := (Finset.mem_filter.mp hq).2
    have hq_le : ∀ m, (q m).val ≤ r := fun m => Nat.lt_succ_iff.mp (q m).isLt
    have hpow125 : ((Nat.choose (Q + 16) 16 : ℝ) * ((Nat.choose D₀ r : ℝ) *
        (∏ m : Fin 16, ((Nat.choose r (q m).val : ℝ) ^ 2 /
          (Nat.choose D₀ (r - (q m).val) : ℝ))))) ^ 125 ≤ (expTermBound r) ^ 125 := by
      calc ((Nat.choose (Q + 16) 16 : ℝ) * ((Nat.choose D₀ r : ℝ) *
              (∏ m : Fin 16, ((Nat.choose r (q m).val : ℝ) ^ 2 /
                (Nat.choose D₀ (r - (q m).val) : ℝ))))) ^ 125
          = ((Nat.choose (Q + 16) 16 : ℝ) * ((∏ m : Fin 16, ((Nat.choose r (q m).val : ℝ) ^ 2 /
              (Nat.choose D₀ (r - (q m).val) : ℝ))) * (Nat.choose D₀ r : ℝ))) ^ 125 := by
              rw [mul_comm (Nat.choose D₀ r : ℝ)]
        _ ≤ ((Nat.choose (Q + 16) 16 : ℝ) * ((3 : ℝ) ^ r *
              (∏ m : Fin 16, (Nat.choose r (q m).val : ℝ)) ^ 2 *
              (1 / 2 : ℝ) ^ (15 * r - Q))) ^ 125 :=
              pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
                (Finset.prod_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
                (Nat.cast_nonneg _)))
                (mul_le_mul_of_nonneg_left (balancing_q_le_Q D₀ r hr1 hrD (fun m => (q m).val)
                  hq_le hq_sum) (Nat.cast_nonneg _)) _
        _ ≤ (Nat.choose (Q + 16) 16 : ℝ) ^ 125 / (2 : ℝ) ^ (427 * r) :=
            balancing_q_pow125 r hr1 (fun m => (q m).val) hq_le hq_sum
        _ ≤ (expTermBound r) ^ 125 := hbound125
    have hlin := le_of_pow_le_pow_left₀ (by norm_num : 125 ≠ 0) htb_nn hpow125
    rw [le_div_iff₀ hch_pos]
    linarith
  rw [Finset.mul_sum]
  calc ∑ q ∈ QFin, (Nat.choose D₀ r : ℝ) * (∏ m : Fin 16,
          ((Nat.choose r (q m).val : ℝ) ^ 2 / (Nat.choose D₀ (r - (q m).val) : ℝ)))
      ≤ ∑ _q ∈ QFin, (expTermBound r / (Nat.choose (Q + 16) 16 : ℝ)) :=
          Finset.sum_le_sum hterm_each
    _ = (QFin.card : ℝ) * (expTermBound r / (Nat.choose (Q + 16) 16 : ℝ)) := by simp
    _ ≤ (Nat.choose (Q + 16) 16 : ℝ) * (expTermBound r / (Nat.choose (Q + 16) 16 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcnt (div_nonneg htb_nn hch_pos.le)
    _ = expTermBound r := mul_div_cancel₀ _ hch_pos.ne'

/-- Probabilistic existence of `16` permutations on `Fin D₀` forming a `(4/5)`-balancing
degree-32 bipartite multigraph (`walks.md` §2): for every nonempty `S` with `2 * S.card ≤ D₀`,
at least `(4 / 5) * S.card` vertices cross `S ↔ Sᶜ` across the 16 matchings. -/
theorem balancing_expander_exists (D₀ : ℕ) (hD0 : 1 ≤ D₀) :
    ∃ perms : Fin 16 → Equiv.Perm (Fin D₀),
      ∀ S : Finset (Fin D₀), S.Nonempty → 2 * S.card ≤ D₀ →
        (4 / 5 : ℝ) * (S.card : ℝ) ≤
          ∑ m : Fin 16, ((S.filter (fun r => perms m r ∉ S)).card : ℝ) := by
  classical
  by_cases hD1 : D₀ = 1
  · refine ⟨fun _ => Equiv.refl _, fun S hSne hle => ?_⟩
    have := hSne.card_pos
    omega
  have hD2 : 2 ≤ D₀ := by omega
  by_contra hnone
  push Not at hnone
  let Ω := Fin 16 → Equiv.Perm (Fin D₀)
  have hbad_all : ∀ perms : Ω, ∃ r ∈ Finset.Icc 1 (D₀ / 2),
      ∃ S ∈ (Finset.univ : Finset (Fin D₀)).powersetCard r,
      ∃ q ∈ (Finset.univ : Finset (Fin 16 → Fin (r + 1))).filter
          (fun q => 5 * ∑ m : Fin 16, (q m).val < 4 * r),
      ∀ m : Fin 16, (S.filter (fun x => perms m x ∉ S)).card = (q m).val := by
    intro perms
    rcases hnone perms with ⟨S, hSne, h2S, hlt⟩
    refine ⟨S.card, Finset.mem_Icc.mpr ⟨hSne.card_pos, by omega⟩, S,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      fun m => ⟨(S.filter (fun x => perms m x ∉ S)).card,
        Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun _ => rfl⟩
    have hlt' : ((∑ m : Fin 16, (S.filter (fun x => perms m x ∉ S)).card : ℕ) : ℝ) <
        (4 / 5 : ℝ) * (S.card : ℝ) := by
      simpa using hlt
    have hnat_r : ((5 * ∑ m : Fin 16,
        (S.filter (fun x => perms m x ∉ S)).card : ℕ) : ℝ) < ((4 * S.card : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hnat_r
  have hsum_ge_one : (1 : ℝ) ≤ ∑ r ∈ Finset.Icc 1 (D₀ / 2),
      ((Nat.choose D₀ r : ℝ) *
        ∑ q ∈ (Finset.univ : Finset (Fin 16 → Fin (r + 1))).filter
            (fun q => 5 * ∑ m : Fin 16, (q m).val < 4 * r),
          (∏ m : Fin 16, ((Nat.choose r (q m).val : ℝ) ^ 2 /
            (Nat.choose D₀ (r - (q m).val) : ℝ)))) := by
    have hΩ_le : Fintype.card Ω ≤ ∑ r ∈ Finset.Icc 1 (D₀ / 2),
        ∑ S ∈ (Finset.univ : Finset (Fin D₀)).powersetCard r,
        ∑ q ∈ (Finset.univ : Finset (Fin 16 → Fin (r + 1))).filter
            (fun q => 5 * ∑ m : Fin 16, (q m).val < 4 * r),
          ((Finset.univ : Finset Ω).filter (fun perms =>
            ∀ m, (S.filter (fun x => perms m x ∉ S)).card = (q m).val)).card := by
      calc Fintype.card Ω = (Finset.univ : Finset Ω).card := rfl
        _ ≤ ((Finset.Icc 1 (D₀ / 2)).biUnion (fun r =>
              ((Finset.univ : Finset (Fin D₀)).powersetCard r).biUnion (fun S =>
                ((Finset.univ : Finset (Fin 16 → Fin (r + 1))).filter
                    (fun q => 5 * ∑ m : Fin 16, (q m).val < 4 * r)).biUnion (fun q =>
                  (Finset.univ : Finset Ω).filter (fun perms =>
                    ∀ m, (S.filter (fun x => perms m x ∉ S)).card = (q m).val))))).card := by
              refine Finset.card_le_card (fun perms _ => ?_)
              rcases hbad_all perms with ⟨r, hr, S, hS, q, hq, hqm⟩
              exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_biUnion.mpr ⟨S, hS,
                Finset.mem_biUnion.mpr ⟨q, hq,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqm⟩⟩⟩⟩
        _ ≤ _ := by
              refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun r _ => ?_))
              refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun S _ => ?_))
              exact Finset.card_biUnion_le
    have hΩ_card : (Fintype.card Ω : ℝ) = (D₀.factorial : ℝ) ^ 16 := by
      dsimp only [Ω]
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
      push_cast; rfl
    have hfac_pos : (0 : ℝ) < (D₀.factorial : ℝ) ^ 16 := by positivity
    have hle_real : (Fintype.card Ω : ℝ) / (D₀.factorial : ℝ) ^ 16 ≤
        ∑ r ∈ Finset.Icc 1 (D₀ / 2), ((Nat.choose D₀ r : ℝ) *
          ∑ q ∈ (Finset.univ : Finset (Fin 16 → Fin (r + 1))).filter
              (fun q => 5 * ∑ m : Fin 16, (q m).val < 4 * r),
            (∏ m : Fin 16, ((Nat.choose r (q m).val : ℝ) ^ 2 /
              (Nat.choose D₀ (r - (q m).val) : ℝ)))) := by
      calc (Fintype.card Ω : ℝ) / (D₀.factorial : ℝ) ^ 16
          ≤ ((∑ r ∈ Finset.Icc 1 (D₀ / 2),
              ∑ S ∈ (Finset.univ : Finset (Fin D₀)).powersetCard r,
              ∑ q ∈ (Finset.univ : Finset (Fin 16 → Fin (r + 1))).filter
                  (fun q => 5 * ∑ m : Fin 16, (q m).val < 4 * r),
                ((Finset.univ : Finset Ω).filter (fun perms =>
                  ∀ m, (S.filter (fun x => perms m x ∉ S)).card = (q m).val)).card : ℕ) : ℝ) /
              (D₀.factorial : ℝ) ^ 16 := div_le_div_of_nonneg_right
                (by exact_mod_cast hΩ_le) hfac_pos.le
        _ = ∑ r ∈ Finset.Icc 1 (D₀ / 2),
              ∑ S ∈ (Finset.univ : Finset (Fin D₀)).powersetCard r,
              ∑ q ∈ (Finset.univ : Finset (Fin 16 → Fin (r + 1))).filter
                  (fun q => 5 * ∑ m : Fin 16, (q m).val < 4 * r),
                (((Finset.univ : Finset Ω).filter (fun perms =>
                  ∀ m, (S.filter (fun x => perms m x ∉ S)).card = (q m).val)).card : ℝ) /
                  (D₀.factorial : ℝ) ^ 16 := by
                simp only [Nat.cast_sum, Finset.sum_div]
        _ ≤ ∑ r ∈ Finset.Icc 1 (D₀ / 2),
              ∑ S ∈ (Finset.univ : Finset (Fin D₀)).powersetCard r,
              ∑ q ∈ (Finset.univ : Finset (Fin 16 → Fin (r + 1))).filter
                  (fun q => 5 * ∑ m : Fin 16, (q m).val < 4 * r),
                (∏ m : Fin 16, ((Nat.choose r (q m).val : ℝ) ^ 2 /
                  (Nat.choose D₀ (r - (q m).val) : ℝ))) := by
                refine Finset.sum_le_sum (fun r hr =>
                  Finset.sum_le_sum (fun S hS => Finset.sum_le_sum (fun q _ => ?_)))
                have hSr : S.card = r := (Finset.mem_powersetCard.mp hS).2
                have hr_le : r ≤ D₀ / 2 := (Finset.mem_Icc.mp hr).2
                have hfilt_eq : ((Finset.univ : Finset Ω).filter (fun perms =>
                    ∀ m, (S.filter (fun x => perms m x ∉ S)).card = (q m).val)) =
                    Fintype.piFinset (fun m : Fin 16 =>
                      (Finset.univ : Finset (Equiv.Perm (Fin D₀))).filter
                        (fun π => (S.filter (fun x => π x ∉ S)).card = (q m).val)) := by
                  ext perms
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun h => Fintype.mem_piFinset.mpr (fun m =>
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h m⟩),
                    fun h m => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h m)).2⟩
                rw [hfilt_eq, Fintype.card_piFinset, Nat.cast_prod,
                  show (D₀.factorial : ℝ) ^ 16 = ∏ _m : Fin 16, (D₀.factorial : ℝ) by simp,
                  ← Finset.prod_div_distrib]
                refine Finset.prod_le_prod (fun _ _ => by positivity) (fun m _ => ?_)
                have hch_pos : (0 : ℝ) < (Nat.choose D₀ (r - (q m).val) : ℝ) := by
                  exact_mod_cast Nat.choose_pos (show r - (q m).val ≤ D₀ by omega)
                have hpc := perm_cut_count_le D₀ S (q m).val
                  (by rw [hSr]; exact Nat.lt_succ_iff.mp (q m).isLt)
                rw [hSr] at hpc
                exact (div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos D₀)) hch_pos).mpr
                  (by exact_mod_cast hpc)
        _ = _ := by
              refine Finset.sum_congr rfl (fun r _ => ?_)
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]
    rwa [hΩ_card, div_self hfac_pos.ne'] at hle_real
  have hsum_lt_one : ∑ r ∈ Finset.Icc 1 (D₀ / 2), expTermBound r < 1 := by
    have hnonneg : ∀ r : ℕ, 0 ≤ expTermBound r := fun r => by
      dsimp only [expTermBound]; split_ifs <;> positivity
    have hsum1 : ∑ r ∈ Finset.Icc 1 7, expTermBound r =
        1 / 10 + 1 / 6 + 1 / 7 + 1 / 12 + 1 / 100 + 1 / 200 + 1 / 500 := by
      have h7 : Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
      rw [h7]
      simp [expTermBound]
      ring
    have hgeom : ∀ M : ℕ, ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j < 2 := by
      intro M
      have hclosed : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j =
          2 - 2 * (1 / 2 : ℝ) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, pow_succ']
          ring
      rw [hclosed M]
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ M := by positivity
      linarith
    have hsum2 : ∑ r ∈ Finset.Icc 8 (D₀ / 2 + 8), expTermBound r < 1 / 8 := by
      have hbi : ∑ r ∈ Finset.Icc 8 (D₀ / 2 + 8), expTermBound r =
          ∑ j ∈ Finset.range (D₀ / 2 + 1), (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_bij (fun r _ => r - 8) ?_ ?_ ?_ ?_
        · intro r hr
          rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
          exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab
          have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
        · intro j hj
          refine ⟨j + 8, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
            by omega⟩
        · intro r hr
          have hr8 : 8 ≤ r := (Finset.mem_Icc.mp hr).1
          dsimp only [expTermBound]
          have hne : r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 := by omega
          rw [if_neg hne.1, if_neg hne.2.1, if_neg hne.2.2.1, if_neg hne.2.2.2.1,
            if_neg hne.2.2.2.2.1, if_neg hne.2.2.2.2.2.1, if_neg hne.2.2.2.2.2.2]
      rw [hbi, ← Finset.mul_sum]
      have hg := hgeom (D₀ / 2 + 1)
      linarith
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (D₀ / 2))
      (fun r => r ≤ 7) expTermBound).symm
    have hle1 : ∑ r ∈ (Finset.Icc 1 (D₀ / 2)).filter (fun r => r ≤ 7), expTermBound r ≤
        ∑ r ∈ Finset.Icc 1 7, expTermBound r :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
        rcases Finset.mem_filter.mp hr with ⟨h1, h7⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h7⟩) (fun r _ _ => hnonneg r)
    have hle2 : ∑ r ∈ (Finset.Icc 1 (D₀ / 2)).filter (fun r => ¬ r ≤ 7), expTermBound r ≤
        ∑ r ∈ Finset.Icc 8 (D₀ / 2 + 8), expTermBound r :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
        rcases Finset.mem_filter.mp hr with ⟨h1, h7⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp h1).2; omega⟩)
        (fun r _ _ => hnonneg r)
    linarith
  have hlt_one : ∑ r ∈ Finset.Icc 1 (D₀ / 2), ((Nat.choose D₀ r : ℝ) *
      ∑ q ∈ (Finset.univ : Finset (Fin 16 → Fin (r + 1))).filter
          (fun q => 5 * ∑ m : Fin 16, (q m).val < 4 * r),
        (∏ m : Fin 16, ((Nat.choose r (q m).val : ℝ) ^ 2 /
          (Nat.choose D₀ (r - (q m).val) : ℝ)))) < 1 :=
    lt_of_le_of_lt (Finset.sum_le_sum (fun r hr => balancing_r_term_le D₀ r
      (Finset.mem_Icc.mp hr).1 (by have := (Finset.mem_Icc.mp hr).2; omega))) hsum_lt_one
  linarith

/-! ### Part 2D: Multigraph Cheeger Bound, Subdivision + Expander `G₂`, and Edge-Site Poincaré -/

private lemma perm_cut_symm (D₀ : ℕ) (π : Equiv.Perm (Fin D₀)) (A : Finset (Fin D₀)) :
    (Finset.univ.filter (fun r => r ∉ A ∧ π r ∈ A)).card =
      (A.filter (fun r => π r ∉ A)).card := by
  let B := A.image π
  have hBA : B.card = A.card := Finset.card_image_of_injective A π.injective
  have h1 : (Finset.univ.filter (fun r => r ∉ A ∧ π r ∈ A)).card = (A \ B).card := by
    refine Finset.card_bij (fun r _ => π r) (fun r hr => ?_) (fun _ _ _ _ h => π.injective h)
      (fun y hy => ?_)
    · rcases Finset.mem_filter.mp hr with ⟨_, hrA, hpr⟩
      refine Finset.mem_sdiff.mpr ⟨hpr, fun hyB => ?_⟩
      rcases Finset.mem_image.mp hyB with ⟨r', hr'A, hrr'⟩
      exact hrA (by rwa [← π.injective hrr'])
    · rcases Finset.mem_sdiff.mp hy with ⟨hyA, hyB⟩
      refine ⟨π.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hsym => ?_, by simpa⟩,
        by simp⟩
      exact hyB (Finset.mem_image.mpr ⟨π.symm y, hsym, by simp⟩)
  have h2 : (A.filter (fun r => π r ∉ A)).card = (B \ A).card := by
    refine Finset.card_bij (fun r _ => π r) (fun r hr => ?_) (fun _ _ _ _ h => π.injective h)
      (fun y hy => ?_)
    · rcases Finset.mem_filter.mp hr with ⟨hrA, hpr⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨r, hrA, rfl⟩, hpr⟩
    · rcases Finset.mem_sdiff.mp hy with ⟨hyB, hyA⟩
      rcases Finset.mem_image.mp hyB with ⟨r, hrA, rfl⟩
      exact ⟨r, Finset.mem_filter.mpr ⟨hrA, hyA⟩, rfl⟩
  have hsA := Finset.card_sdiff_add_card_inter A B
  have hsB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at hsB
  omega

private lemma multigraph_cheeger_linear (D₀ : ℕ) (perms : Fin 16 → Equiv.Perm (Fin D₀))
    (hexp : ∀ S : Finset (Fin D₀), S.Nonempty → 2 * S.card ≤ D₀ →
      (4 / 5 : ℝ) * (S.card : ℝ) ≤ ∑ m : Fin 16, ((S.filter (fun r => perms m r ∉ S)).card : ℝ))
    (S : Finset (Fin D₀)) (h2S : 2 * S.card ≤ D₀) :
    ∀ h : Fin D₀ → ℝ, (∀ r, 0 ≤ h r) → (∀ r, r ∉ S → h r = 0) →
      (8 / 5 : ℝ) * ∑ r : Fin D₀, h r ≤
        ∑ m : Fin 16, ∑ r : Fin D₀, |h r - h (perms m r)| := by
  have hind : ∀ n : ℕ, ∀ h : Fin D₀ → ℝ,
      (∀ r, 0 ≤ h r) → (∀ r, r ∉ S → h r = 0) →
      (S.filter (fun r => 0 < h r)).card ≤ n →
      (8 / 5 : ℝ) * ∑ r : Fin D₀, h r ≤
        ∑ m : Fin 16, ∑ r : Fin D₀, |h r - h (perms m r)| := by
    intro n
    induction n with
    | zero =>
      intro h hh0 hsupp hcard
      have hempty : S.filter (fun r => 0 < h r) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hz : ∀ r : Fin D₀, h r = 0 := by
        intro r
        by_cases hr : r ∈ S
        · by_contra hne
          have hpos : 0 < h r := lt_of_le_of_ne (hh0 r) (Ne.symm hne)
          have hmem : r ∈ S.filter (fun r => 0 < h r) := Finset.mem_filter.mpr ⟨hr, hpos⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty r hmem
        · exact hsupp r hr
      simp [hz]
    | succ n ih =>
      intro h hh0 hsupp hcard
      let A := S.filter (fun r => 0 < h r)
      by_cases hAne : A.Nonempty
      · obtain ⟨r₀, hr₀A, hr₀min⟩ := Finset.exists_min_image A h hAne
        let t := h r₀
        have ht_pos : 0 < t := (Finset.mem_filter.mp hr₀A).2
        let h' : Fin D₀ → ℝ := fun r => if r ∈ A then h r - t else 0
        have hh'0 : ∀ r, 0 ≤ h' r := by
          intro r
          dsimp only [h']
          split_ifs with hr
          · linarith [hr₀min r hr]
          · exact le_rfl
        have hsupp' : ∀ r, r ∉ S → h' r = 0 := by
          intro r hrS
          dsimp only [h']
          have hrA : r ∉ A := fun hmem => hrS (Finset.mem_filter.mp hmem).1
          rw [if_neg hrA]
        have hsub : S.filter (fun r => 0 < h' r) ⊆ A.erase r₀ := by
          intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hrS, hpos⟩
          have hrA : r ∈ A := by
            dsimp only [h'] at hpos
            split_ifs at hpos with hmem
            · exact hmem
            · linarith
          refine Finset.mem_erase.mpr ⟨fun heq => ?_, hrA⟩
          subst heq
          dsimp only [h'] at hpos
          rw [if_pos hr₀A] at hpos
          linarith
        have hcard' : (S.filter (fun r => 0 < h' r)).card ≤ n := by
          have hle := Finset.card_le_card hsub
          have hAcard : A.card ≤ n + 1 := hcard
          rw [Finset.card_erase_of_mem hr₀A] at hle
          omega
        have hih := ih h' hh'0 hsupp' hcard'
        have hsum_h : ∑ r : Fin D₀, h r = t * (A.card : ℝ) + ∑ r : Fin D₀, h' r := by
          have hpt : ∀ r : Fin D₀, h r = (if r ∈ A then t else 0) + h' r := by
            intro r
            dsimp only [h']
            split_ifs with hrA
            · ring
            · have : h r ≤ 0 := by
                by_cases hrS : r ∈ S
                · by_contra hgt
                  exact hrA (Finset.mem_filter.mpr ⟨hrS, not_le.mp hgt⟩)
                · exact (hsupp r hrS).le
              linarith [hh0 r]
          rw [Finset.sum_congr rfl (fun r _ => hpt r), Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hcut_pt : ∀ m : Fin 16, ∀ r : Fin D₀,
            |h r - h (perms m r)| =
              (if (r ∈ A ∧ perms m r ∉ A) ∨ (r ∉ A ∧ perms m r ∈ A) then t else 0) +
                |h' r - h' (perms m r)| := by
          intro m r
          have hzero : ∀ x : Fin D₀, x ∉ A → h x = 0 := by
            intro x hx
            by_cases hxS : x ∈ S
            · by_contra hne
              exact hx (Finset.mem_filter.mpr ⟨hxS, lt_of_le_of_ne (hh0 x) (Ne.symm hne)⟩)
            · exact hsupp x hxS
          by_cases h1 : r ∈ A <;> by_cases h2 : perms m r ∈ A
          · simp [h1, h2, h']
          · have h2z := hzero (perms m r) h2
            have hr_ge : t ≤ h r := hr₀min r h1
            simp only [h1, h2, h', h2z, sub_zero, not_false_eq_true, and_self,
              not_true_eq_false, or_false, ↓reduceIte]
            rw [abs_of_nonneg (by linarith [hh0 r]), abs_of_nonneg (by linarith)]
            ring
          · have h1z := hzero r h1
            have h2_ge : t ≤ h (perms m r) := hr₀min (perms m r) h2
            simp only [h1, h2, h', h1z, zero_sub, abs_neg, not_true_eq_false,
              not_false_eq_true, and_self, false_or, ↓reduceIte]
            rw [abs_of_nonneg (by linarith [hh0 (perms m r)]), abs_of_nonneg (by linarith)]
            ring
          · have h1z := hzero r h1
            have h2z := hzero (perms m r) h2
            simp [h1, h2, h', h1z, h2z]
        have hcut_sum : (8 / 5 : ℝ) * (t * (A.card : ℝ)) ≤ ∑ m : Fin 16, ∑ r : Fin D₀,
            if (r ∈ A ∧ perms m r ∉ A) ∨ (r ∉ A ∧ perms m r ∈ A) then t else 0 := by
          have hA2 : 2 * A.card ≤ D₀ :=
            le_trans (Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)) h2S
          have hexpA := hexp A hAne hA2
          have hsplit : ∀ m : Fin 16, (∑ r : Fin D₀,
              if (r ∈ A ∧ perms m r ∉ A) ∨ (r ∉ A ∧ perms m r ∈ A) then t else 0) =
              t * (2 * ((A.filter (fun r => perms m r ∉ A)).card : ℝ)) := by
            intro m
            have hpt : ∀ r : Fin D₀,
                (if (r ∈ A ∧ perms m r ∉ A) ∨ (r ∉ A ∧ perms m r ∈ A) then t else 0) =
                (if r ∈ A ∧ perms m r ∉ A then t else 0) +
                  (if r ∉ A ∧ perms m r ∈ A then t else 0) := by
              intro r
              by_cases h1 : r ∈ A <;> by_cases h2 : perms m r ∈ A <;> simp [h1, h2]
            rw [Finset.sum_congr rfl (fun r _ => hpt r), Finset.sum_add_distrib,
              ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
              nsmul_eq_mul, nsmul_eq_mul]
            have h1f : (Finset.univ.filter (fun r => r ∈ A ∧ perms m r ∉ A)).card =
                (A.filter (fun r => perms m r ∉ A)).card := by
              congr 1; ext r; simp [Finset.mem_filter]
            have h2f := perm_cut_symm D₀ (perms m) A
            rw [h1f, h2f]
            ring
          rw [Finset.sum_congr rfl (fun m _ => hsplit m), ← Finset.mul_sum, ← Finset.mul_sum]
          have hmul : (8 / 5 : ℝ) * (t * (A.card : ℝ)) =
              t * (2 * ((4 / 5 : ℝ) * (A.card : ℝ))) := by ring
          rw [hmul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexpA (by norm_num)) ht_pos.le
        have hstep : ∑ m : Fin 16, ∑ r : Fin D₀, |h r - h (perms m r)| =
            (∑ m : Fin 16, ∑ r : Fin D₀,
              if (r ∈ A ∧ perms m r ∉ A) ∨ (r ∉ A ∧ perms m r ∈ A) then t else 0) +
            ∑ m : Fin 16, ∑ r : Fin D₀, |h' r - h' (perms m r)| := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun r _ => hcut_pt m r)
        rw [hsum_h, hstep]
        linarith
      · have hz : ∀ r : Fin D₀, h r = 0 := by
          intro r
          by_cases hr : r ∈ S
          · by_contra hne
            exact hAne ⟨r, Finset.mem_filter.mpr ⟨hr, lt_of_le_of_ne (hh0 r) (Ne.symm hne)⟩⟩
          · exact hsupp r hr
        simp [hz]
  exact fun h hh0 hsupp => hind S.card h hh0 hsupp (Finset.card_filter_le _ _)

private lemma multigraph_cheeger_sq (D₀ : ℕ) (perms : Fin 16 → Equiv.Perm (Fin D₀))
    (hexp : ∀ S : Finset (Fin D₀), S.Nonempty → 2 * S.card ≤ D₀ →
      (4 / 5 : ℝ) * (S.card : ℝ) ≤ ∑ m : Fin 16, ((S.filter (fun r => perms m r ∉ S)).card : ℝ))
    (f : Fin D₀ → ℝ) (hf0 : ∀ r, 0 ≤ f r)
    (S : Finset (Fin D₀)) (h2S : 2 * S.card ≤ D₀) (hfS : ∀ r, r ∉ S → f r = 0) :
    ∑ r : Fin D₀, f r ^ 2 ≤
      25 * ∑ m : Fin 16, ∑ r : Fin D₀, (f r - f (perms m r)) ^ 2 := by
  have hlin := multigraph_cheeger_linear D₀ perms hexp S h2S (fun r => f r ^ 2)
    (fun r => sq_nonneg _) (fun r hr => by simp [hfS r hr])
  have hlin_abs : ∑ m : Fin 16, ∑ r : Fin D₀, |f r ^ 2 - f (perms m r) ^ 2| =
      ∑ p : Fin 16 × Fin D₀, |f p.2 - f (perms p.1 p.2)| * (f p.2 + f (perms p.1 p.2)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun r _ => ?_))
    rw [show f r ^ 2 - f (perms m r) ^ 2 = (f r - f (perms m r)) * (f r + f (perms m r)) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (hf0 r) (hf0 (perms m r)))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 16 × Fin D₀))
    (fun p => |f p.2 - f (perms p.1 p.2)|) (fun p => f p.2 + f (perms p.1 p.2))
  have hE : ∑ p : Fin 16 × Fin D₀, |f p.2 - f (perms p.1 p.2)| ^ 2 =
      ∑ m : Fin 16, ∑ r : Fin D₀, (f r - f (perms m r)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun r _ => sq_abs _))
  have hV : ∑ p : Fin 16 × Fin D₀, (f p.2 + f (perms p.1 p.2)) ^ 2 ≤
      64 * ∑ r : Fin D₀, f r ^ 2 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ m : Fin 16, ∑ r : Fin D₀, (f r + f (perms m r)) ^ 2 ≤
        ∑ r : Fin D₀, (2 * f r ^ 2 + 2 * f (perms m r) ^ 2) := by
      intro m
      refine Finset.sum_le_sum (fun r _ => ?_)
      nlinarith [sq_nonneg (f r - f (perms m r))]
    have h2 : ∀ m : Fin 16, ∑ r : Fin D₀, (2 * f r ^ 2 + 2 * f (perms m r) ^ 2) =
        4 * ∑ r : Fin D₀, f r ^ 2 := by
      intro m
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have heq : ∑ r : Fin D₀, f (perms m r) ^ 2 = ∑ r : Fin D₀, f r ^ 2 :=
        Fintype.sum_equiv (perms m) _ _ (fun _ => rfl)
      rw [heq]
      ring
    calc ∑ m : Fin 16, ∑ r : Fin D₀, (f r + f (perms m r)) ^ 2
        ≤ ∑ _m : Fin 16, (4 * ∑ r : Fin D₀, f r ^ 2) :=
          Finset.sum_le_sum (fun m _ => (h1 m).trans_eq (h2 m))
      _ = 64 * ∑ r : Fin D₀, f r ^ 2 := by simp; ring
  have hS0 : 0 ≤ ∑ r : Fin D₀, f r ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  · have hLHS : ((8 / 5 : ℝ) * ∑ r : Fin D₀, f r ^ 2) ^ 2 ≤
        (∑ m : Fin 16, ∑ r : Fin D₀, (f r - f (perms m r)) ^ 2) *
          (64 * ∑ r : Fin D₀, f r ^ 2) := by
      have hsq1 : ((8 / 5 : ℝ) * ∑ r : Fin D₀, f r ^ 2) ^ 2 ≤
          (∑ p : Fin 16 × Fin D₀, |f p.2 - f (perms p.1 p.2)| * (f p.2 + f (perms p.1 p.2))) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by norm_num) hS0) (hlin.trans_eq hlin_abs) 2
      have hEnn : 0 ≤ ∑ p : Fin 16 × Fin D₀, |f p.2 - f (perms p.1 p.2)| ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      calc ((8 / 5 : ℝ) * ∑ r : Fin D₀, f r ^ 2) ^ 2
          ≤ _ := hsq1
        _ ≤ _ := hcs
        _ ≤ (∑ m : Fin 16, ∑ r : Fin D₀, (f r - f (perms m r)) ^ 2) *
              (64 * ∑ r : Fin D₀, f r ^ 2) := by
          rw [hE]
          exact mul_le_mul_of_nonneg_left hV (hE ▸ hEnn)
    nlinarith

private lemma multigraph_median_exists (D₀ : ℕ) (hD0 : 1 ≤ D₀) (g : Fin D₀ → ℝ) :
    ∃ med : ℝ,
      2 * (Finset.univ.filter (fun r => med < g r)).card ≤ D₀ ∧
      2 * (Finset.univ.filter (fun r => g r < med)).card ≤ D₀ := by
  let huniv : (Finset.univ : Finset (Fin D₀)).Nonempty := ⟨⟨0, hD0⟩, Finset.mem_univ _⟩
  let K := Finset.univ.filter (fun a : Fin D₀ =>
    2 * (Finset.univ.filter (fun r => g a < g r)).card ≤ D₀)
  have hKne : K.Nonempty := by
    obtain ⟨a_max, _, ha_max⟩ := Finset.exists_max_image Finset.univ g huniv
    refine ⟨a_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hempty : Finset.univ.filter (fun r => g a_max < g r) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      exact ha_max r (Finset.mem_univ r)
    rw [hempty, Finset.card_empty]
    omega
  obtain ⟨a₀, ha₀K, ha₀min⟩ := Finset.exists_min_image K g hKne
  refine ⟨g a₀, (Finset.mem_filter.mp ha₀K).2, ?_⟩
  by_contra hbig
  let B := Finset.univ.filter (fun r => g r < g a₀)
  have hB2 : D₀ < 2 * B.card := Nat.lt_of_not_ge hbig
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₁, ha₁B, ha₁max⟩ := Finset.exists_max_image B g hBne
  have ha₁_lt : g a₁ < g a₀ := (Finset.mem_filter.mp ha₁B).2
  have hsub : Finset.univ.filter (fun r => g a₁ < g r) ⊆ Bᶜ := by
    intro r hr
    simp only [Finset.mem_compl, B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    by_contra hlt
    have hrB : r ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt⟩
    linarith [(Finset.mem_filter.mp hr).2, ha₁max r hrB]
  have hcompl : B.card + Bᶜ.card = D₀ := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hcard1 : 2 * (Finset.univ.filter (fun r => g a₁ < g r)).card ≤ D₀ := by
    have := Finset.card_le_card hsub
    omega
  have ha₁K : a₁ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard1⟩
  linarith [ha₀min a₁ ha₁K]

theorem multigraph_cheeger_variance_bound (D₀ : ℕ) (hD0 : 1 ≤ D₀)
    (perms : Fin 16 → Equiv.Perm (Fin D₀))
    (hexp : ∀ S : Finset (Fin D₀), S.Nonempty → 2 * S.card ≤ D₀ →
      (4 / 5 : ℝ) * (S.card : ℝ) ≤ ∑ m : Fin 16, ((S.filter (fun r => perms m r ∉ S)).card : ℝ))
    (g : Fin D₀ → ℝ) :
    let μ := (∑ r : Fin D₀, g r) / (D₀ : ℝ)
    ∑ r : Fin D₀, (g r - μ) ^ 2 ≤
      25 * ∑ m : Fin 16, ∑ r : Fin D₀, (g r - g (perms m r)) ^ 2 := by
  intro μ
  obtain ⟨med, hm1, hm2⟩ := multigraph_median_exists D₀ hD0 g
  have hp := multigraph_cheeger_sq D₀ perms hexp (fun r => max (g r - med) 0)
    (fun _ => le_max_right _ _) (Finset.univ.filter (fun r => med < g r)) hm1 (fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
      exact max_eq_right (by linarith))
  have hn := multigraph_cheeger_sq D₀ perms hexp (fun r => max (med - g r) 0)
    (fun _ => le_max_right _ _) (Finset.univ.filter (fun r => g r < med)) hm2 (fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
      exact max_eq_right (by linarith))
  have hD_pos : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD0
  have hmean : ∑ r : Fin D₀, (g r - μ) ^ 2 ≤ ∑ r : Fin D₀, (g r - med) ^ 2 := by
    have hsum : ∑ r : Fin D₀, g r = (D₀ : ℝ) * μ := by
      dsimp only [μ]; field_simp
    have hid : ∑ r : Fin D₀, (g r - med) ^ 2 =
        ∑ r : Fin D₀, (g r - μ) ^ 2 + (D₀ : ℝ) * (μ - med) ^ 2 := by
      have h1 : ∀ r : Fin D₀, (g r - med) ^ 2 =
          (g r - μ) ^ 2 + (2 * (μ - med) * g r + (med ^ 2 - μ ^ 2)) := fun r => by ring
      rw [Finset.sum_congr rfl (fun r _ => h1 r), Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum]
      ring
    rw [hid]
    nlinarith [mul_nonneg hD_pos.le (sq_nonneg (μ - med))]
  have hsplit : ∑ r : Fin D₀, (g r - med) ^ 2 =
      ∑ r : Fin D₀, max (g r - med) 0 ^ 2 + ∑ r : Fin D₀, max (med - g r) 0 ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rcases le_total (g r) med with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hD : (∑ m : Fin 16, ∑ r : Fin D₀, (max (g r - med) 0 - max (g (perms m r) - med) 0) ^ 2) +
      (∑ m : Fin 16, ∑ r : Fin D₀, (max (med - g r) 0 - max (med - g (perms m r)) 0) ^ 2) ≤
      ∑ m : Fin 16, ∑ r : Fin D₀, (g r - g (perms m r)) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun m _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun r _ => ?_)
    rcases le_total (g r) med with h1 | h1 <;> rcases le_total (g (perms m r)) med with h2 | h2
    · rw [max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith)]; ring_nf; exact le_rfl
    · rw [max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_right (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    · rw [max_eq_left (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith), max_eq_left (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
    · rw [max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith)]; ring_nf; exact le_rfl
  linarith

/-- Vertices of the subdivided graph: original vertices plus `32` chain vertices per piece. -/
abbrev SubVert (G₁ : CubicLeafGraph) (D₀ : ℕ) := Fin G₁.numVerts ⊕ (Fin D₀ × Fin 32)

/-- Chain vertices are all 3-valent (two chain ports plus one matching port). -/
abbrev subIsThree (G₁ : CubicLeafGraph) (D₀ : ℕ) : SubVert G₁ D₀ → Bool :=
  Sum.elim G₁.isThree (fun _ => true)

/-- Half-edges of `G₁`. -/
abbrev G1Half (G₁ : CubicLeafGraph) :=
  Σ v : Fin G₁.numVerts, Fin (if G₁.isThree v then 3 else 1)

/-- Non-dependent presentation of the half-edges of the subdivided graph. -/
abbrev SubHalf (G₁ : CubicLeafGraph) (D₀ : ℕ) := G1Half G₁ ⊕ (Fin D₀ × Fin 32 × Fin 3)

/-- Vertex carrying a half-edge of the subdivided graph. -/
def subHalfVtx {G₁ : CubicLeafGraph} {D₀ : ℕ} : SubHalf G₁ D₀ → SubVert G₁ D₀ :=
  Sum.elim (fun h => Sum.inl h.1) (fun x => Sum.inr (x.1, x.2.1))

/-- `SubHalf` is equivalent to the dependent half-edge type of `subIsThree`. -/
def subHalfEquiv (G₁ : CubicLeafGraph) (D₀ : ℕ) :
    SubHalf G₁ D₀ ≃ Σ v : SubVert G₁ D₀, Fin (if subIsThree G₁ D₀ v then 3 else 1) where
  toFun := fun x => match x with
    | Sum.inl h => ⟨Sum.inl h.1, h.2⟩
    | Sum.inr x => ⟨Sum.inr (x.1, x.2.1), x.2.2⟩
  invFun := fun q => match q with
    | ⟨Sum.inl v, k⟩ => Sum.inl ⟨v, k⟩
    | ⟨Sum.inr x, k⟩ => Sum.inr (x.1, x.2, k)
  left_inv := by rintro (h | ⟨r, j, k⟩) <;> rfl
  right_inv := by rintro ⟨v | ⟨r, j⟩, k⟩ <;> rfl

lemma subHalfEquiv_fst (G₁ : CubicLeafGraph) (D₀ : ℕ) (x : SubHalf G₁ D₀) :
    (subHalfEquiv G₁ D₀ x).1 = subHalfVtx x := by
  rcases x with h | ⟨r, j, k⟩ <;> rfl

noncomputable def invEdge {nE D₀ : ℕ} (edgeOf : Fin D₀ → Fin nE) (e : Fin nE) :
    Option (Fin D₀) :=
  if h : ∃ r, edgeOf r = e then some (Classical.choose h) else none

lemma invEdge_eq_some {nE D₀ : ℕ} {edgeOf : Fin D₀ → Fin nE}
    (hinj : Function.Injective edgeOf) {e : Fin nE} {r : Fin D₀} :
    invEdge edgeOf e = some r ↔ edgeOf r = e := by
  dsimp only [invEdge]
  split_ifs with h
  · constructor
    · intro hs
      have heq := Option.some.inj hs
      rw [← heq]
      exact Classical.choose_spec h
    · intro hr
      congr 1
      exact hinj (by rw [Classical.choose_spec h, hr])
  · exact ⟨fun hs => by simp at hs, fun hr => False.elim (h ⟨r, hr⟩)⟩

lemma invEdge_eq_none {nE D₀ : ℕ} {edgeOf : Fin D₀ → Fin nE} {e : Fin nE} :
    invEdge edgeOf e = none ↔ ∀ r, edgeOf r ≠ e := by
  dsimp only [invEdge]
  split_ifs with h
  · constructor
    · intro hs; simp at hs
    · intro hne; rcases h with ⟨r, hr⟩; exact False.elim (hne r hr)
  · exact ⟨fun _ r hr => h ⟨r, hr⟩, fun _ => rfl⟩

lemma sub_epEquiv_symm_ep (G : CubicLeafGraph) (e : Fin G.numEdges) (b : Bool) :
    G.epEquiv.symm (G.ep e b) = (e, b) :=
  G.epEquiv.symm_apply_apply (e, b)

lemma sub_ep_epEquiv_symm (G : CubicLeafGraph)
    (h : Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1)) :
    G.ep (G.epEquiv.symm h).1 (G.epEquiv.symm h).2 = h :=
  G.epEquiv.apply_symm_apply h

/-- Opposite half-edge of a chain-vertex half-edge `(r, j, k)`: port `0` points back along the
chain, port `1` forward along the chain, and port `2` across the matching `π_{j/2}`. -/
def subChainOpp (G₁ : CubicLeafGraph) {D₀ : ℕ} (edgeOf : Fin D₀ → Fin G₁.numEdges)
    (perms : Fin 16 → Equiv.Perm (Fin D₀)) (r : Fin D₀) (j : Fin 32) (k : Fin 3) :
    SubHalf G₁ D₀ :=
  if k.val = 0 then
    if j.val = 0 then Sum.inl (G₁.ep (edgeOf r) false)
    else Sum.inr (r, ⟨j.val - 1, by have := j.isLt; omega⟩, ⟨1, by decide⟩)
  else if k.val = 1 then
    if hj : j.val = 31 then Sum.inl (G₁.ep (edgeOf r) true)
    else Sum.inr (r, ⟨j.val + 1, by have := j.isLt; omega⟩, ⟨0, by decide⟩)
  else
    if hev : j.val % 2 = 0 then
      Sum.inr (perms ⟨j.val / 2, by have := j.isLt; omega⟩ r,
        ⟨j.val + 1, by have := j.isLt; omega⟩, ⟨2, by decide⟩)
    else
      Sum.inr ((perms ⟨j.val / 2, by have := j.isLt; omega⟩).symm r,
        ⟨j.val - 1, by have := j.isLt; omega⟩, ⟨2, by decide⟩)

/-- Opposite half-edge of an original half-edge `(e, b)` of `G₁`: subdivided edges `edgeOf r`
are rerouted through the chain of piece `r`. -/
noncomputable def subInlOpp (G₁ : CubicLeafGraph) {D₀ : ℕ} (edgeOf : Fin D₀ → Fin G₁.numEdges)
    (p : Fin G₁.numEdges × Bool) : SubHalf G₁ D₀ :=
  (invEdge edgeOf p.1).elim (Sum.inl (G₁.ep p.1 (!p.2)))
    (fun r => if p.2 then Sum.inr (r, ⟨31, by decide⟩, ⟨1, by decide⟩)
      else Sum.inr (r, ⟨0, by decide⟩, ⟨0, by decide⟩))

/-- The half-edge involution of the subdivided + matched graph. -/
noncomputable def subOpp (G₁ : CubicLeafGraph) {D₀ : ℕ} (edgeOf : Fin D₀ → Fin G₁.numEdges)
    (perms : Fin 16 → Equiv.Perm (Fin D₀)) : SubHalf G₁ D₀ → SubHalf G₁ D₀ :=
  Sum.elim (fun h => subInlOpp G₁ edgeOf (G₁.epEquiv.symm h))
    (fun x => subChainOpp G₁ edgeOf perms x.1 x.2.1 x.2.2)

section SubOppLemmas

variable (G₁ : CubicLeafGraph) {D₀ : ℕ} (edgeOf : Fin D₀ → Fin G₁.numEdges)
  (perms : Fin 16 → Equiv.Perm (Fin D₀))

lemma subOpp_inl (h : G1Half G₁) :
    subOpp G₁ edgeOf perms (Sum.inl h) = subInlOpp G₁ edgeOf (G₁.epEquiv.symm h) := rfl

lemma subOpp_inr (r : Fin D₀) (j : Fin 32) (k : Fin 3) :
    subOpp G₁ edgeOf perms (Sum.inr (r, j, k)) = subChainOpp G₁ edgeOf perms r j k := rfl

lemma subInlOpp_none {e : Fin G₁.numEdges} {b : Bool} (hinv : invEdge edgeOf e = none) :
    subInlOpp G₁ edgeOf (e, b) = Sum.inl (G₁.ep e (!b)) := by
  unfold subInlOpp
  rw [hinv]
  rfl

lemma subInlOpp_some {e : Fin G₁.numEdges} {b : Bool} {r : Fin D₀}
    (hinv : invEdge edgeOf e = some r) :
    subInlOpp G₁ edgeOf (e, b) =
      if b then Sum.inr (r, ⟨31, by decide⟩, ⟨1, by decide⟩)
      else Sum.inr (r, ⟨0, by decide⟩, ⟨0, by decide⟩) := by
  unfold subInlOpp
  rw [hinv]
  rfl

lemma sco_k0_j0 (r : Fin D₀) (j : Fin 32) (k : Fin 3) (hk : k.val = 0) (hj : j.val = 0) :
    subChainOpp G₁ edgeOf perms r j k = Sum.inl (G₁.ep (edgeOf r) false) := by
  unfold subChainOpp
  rw [if_pos hk, if_pos hj]

lemma sco_k0 (r : Fin D₀) (j : Fin 32) (k : Fin 3) (hk : k.val = 0) (hj : j.val ≠ 0) :
    subChainOpp G₁ edgeOf perms r j k =
      Sum.inr (r, ⟨j.val - 1, by have := j.isLt; omega⟩, ⟨1, by decide⟩) := by
  unfold subChainOpp
  rw [if_pos hk, if_neg hj]

lemma sco_k1_j31 (r : Fin D₀) (j : Fin 32) (k : Fin 3) (hk : k.val = 1) (hj : j.val = 31) :
    subChainOpp G₁ edgeOf perms r j k = Sum.inl (G₁.ep (edgeOf r) true) := by
  unfold subChainOpp
  rw [if_neg (by omega), if_pos hk, dif_pos hj]

lemma sco_k1 (r : Fin D₀) (j : Fin 32) (k : Fin 3) (hk : k.val = 1) (hj : j.val ≠ 31) :
    subChainOpp G₁ edgeOf perms r j k =
      Sum.inr (r, ⟨j.val + 1, by have := j.isLt; omega⟩, ⟨0, by decide⟩) := by
  unfold subChainOpp
  rw [if_neg (by omega), if_pos hk, dif_neg hj]

lemma sco_k2_even (r : Fin D₀) (j : Fin 32) (k : Fin 3) (hk : k.val = 2)
    (hev : j.val % 2 = 0) :
    subChainOpp G₁ edgeOf perms r j k =
      Sum.inr (perms ⟨j.val / 2, by have := j.isLt; omega⟩ r,
        ⟨j.val + 1, by have := j.isLt; omega⟩, ⟨2, by decide⟩) := by
  unfold subChainOpp
  rw [if_neg (by omega), if_neg (by omega), dif_pos hev]

lemma sco_k2_odd (r : Fin D₀) (j : Fin 32) (k : Fin 3) (hk : k.val = 2)
    (hev : j.val % 2 ≠ 0) :
    subChainOpp G₁ edgeOf perms r j k =
      Sum.inr ((perms ⟨j.val / 2, by have := j.isLt; omega⟩).symm r,
        ⟨j.val - 1, by have := j.isLt; omega⟩, ⟨2, by decide⟩) := by
  unfold subChainOpp
  rw [if_neg (by omega), if_neg (by omega), dif_neg hev]

end SubOppLemmas

lemma subHalf_inr_eq {G₁ : CubicLeafGraph} {D₀ : ℕ} {r r' : Fin D₀} {j j' : Fin 32}
    {k k' : Fin 3} (hr : r = r') (hj : j.val = j'.val) (hk : k.val = k'.val) :
    (Sum.inr (r, j, k) : SubHalf G₁ D₀) = Sum.inr (r', j', k') := by
  subst hr
  rw [Fin.ext hj, Fin.ext hk]

lemma subHalf_inr_inj {G₁ : CubicLeafGraph} {D₀ : ℕ} {r r' : Fin D₀} {j j' : Fin 32}
    {k k' : Fin 3} (h : (Sum.inr (r, j, k) : SubHalf G₁ D₀) = Sum.inr (r', j', k')) :
    r = r' ∧ j.val = j'.val ∧ k.val = k'.val := by
  have h' := Sum.inr.inj h
  simp only [Prod.mk.injEq] at h'
  exact ⟨h'.1, congrArg Fin.val h'.2.1, congrArg Fin.val h'.2.2⟩

lemma perms_fin_congr {D₀ : ℕ} (perms : Fin 16 → Equiv.Perm (Fin D₀)) {a b : ℕ}
    (ha : a < 16) (hb : b < 16) (h : a = b) : perms ⟨a, ha⟩ = perms ⟨b, hb⟩ := by
  subst h
  rfl

lemma subOpp_invol (G₁ : CubicLeafGraph) {D₀ : ℕ} (edgeOf : Fin D₀ → Fin G₁.numEdges)
    (perms : Fin 16 → Equiv.Perm (Fin D₀)) (hinj : Function.Injective edgeOf) :
    Function.Involutive (subOpp G₁ edgeOf perms) := by
  rintro (h | ⟨r, j, k⟩)
  · obtain ⟨e, b, rfl⟩ : ∃ e b, G₁.ep e b = h :=
      ⟨_, _, sub_ep_epEquiv_symm G₁ h⟩
    rw [subOpp_inl, sub_epEquiv_symm_ep]
    cases hinv : invEdge edgeOf e with
    | none =>
      rw [subInlOpp_none G₁ edgeOf hinv, subOpp_inl, sub_epEquiv_symm_ep,
        subInlOpp_none G₁ edgeOf hinv, Bool.not_not]
    | some r =>
      have hre : edgeOf r = e := (invEdge_eq_some hinj).mp hinv
      rw [subInlOpp_some G₁ edgeOf hinv]
      cases b
      · rw [if_neg Bool.false_ne_true, subOpp_inr,
          sco_k0_j0 G₁ edgeOf perms r ⟨0, by decide⟩ ⟨0, by decide⟩ rfl rfl, hre]
      · rw [if_pos rfl, subOpp_inr,
          sco_k1_j31 G₁ edgeOf perms r ⟨31, by decide⟩ ⟨1, by decide⟩ rfl rfl, hre]
  · rw [subOpp_inr]
    have hj32 := j.isLt
    have hk3 := k.isLt
    have hself : invEdge edgeOf (edgeOf r) = some r := (invEdge_eq_some hinj).mpr rfl
    by_cases hk0 : k.val = 0
    · by_cases hj0 : j.val = 0
      · rw [sco_k0_j0 G₁ edgeOf perms r j k hk0 hj0, subOpp_inl, sub_epEquiv_symm_ep,
          subInlOpp_some G₁ edgeOf hself, if_neg Bool.false_ne_true]
        exact subHalf_inr_eq rfl hj0.symm hk0.symm
      · rw [sco_k0 G₁ edgeOf perms r j k hk0 hj0, subOpp_inr,
          sco_k1 G₁ edgeOf perms r ⟨j.val - 1, by omega⟩ ⟨1, by decide⟩ rfl
            (by change j.val - 1 ≠ 31; omega)]
        exact subHalf_inr_eq rfl (show j.val - 1 + 1 = j.val by omega)
          (show 0 = k.val by omega)
    · by_cases hk1 : k.val = 1
      · by_cases hj31 : j.val = 31
        · rw [sco_k1_j31 G₁ edgeOf perms r j k hk1 hj31, subOpp_inl, sub_epEquiv_symm_ep,
            subInlOpp_some G₁ edgeOf hself, if_pos rfl]
          exact subHalf_inr_eq rfl hj31.symm hk1.symm
        · rw [sco_k1 G₁ edgeOf perms r j k hk1 hj31, subOpp_inr,
            sco_k0 G₁ edgeOf perms r ⟨j.val + 1, by omega⟩ ⟨0, by decide⟩ rfl
              (by change j.val + 1 ≠ 0; omega)]
          exact subHalf_inr_eq rfl (show j.val + 1 - 1 = j.val by omega)
            (show 1 = k.val by omega)
      · have hk2 : k.val = 2 := by omega
        by_cases hev : j.val % 2 = 0
        · rw [sco_k2_even G₁ edgeOf perms r j k hk2 hev, subOpp_inr,
            sco_k2_odd G₁ edgeOf perms _ ⟨j.val + 1, by omega⟩ ⟨2, by decide⟩ rfl
              (by change (j.val + 1) % 2 ≠ 0; omega)]
          refine subHalf_inr_eq ?_ (show j.val + 1 - 1 = j.val by omega)
            (show 2 = k.val by omega)
          rw [perms_fin_congr perms (a := (j.val + 1) / 2) (b := j.val / 2)
            (by omega) (by omega) (by omega)]
          exact Equiv.symm_apply_apply _ _
        · rw [sco_k2_odd G₁ edgeOf perms r j k hk2 hev, subOpp_inr,
            sco_k2_even G₁ edgeOf perms _ ⟨j.val - 1, by omega⟩ ⟨2, by decide⟩ rfl
              (by change (j.val - 1) % 2 = 0; omega)]
          refine subHalf_inr_eq ?_ (show j.val - 1 + 1 = j.val by omega)
            (show 2 = k.val by omega)
          rw [perms_fin_congr perms (a := (j.val - 1) / 2) (b := j.val / 2)
            (by omega) (by omega) (by omega)]
          exact Equiv.apply_symm_apply _ _

lemma subOpp_ne (G₁ : CubicLeafGraph) {D₀ : ℕ} (edgeOf : Fin D₀ → Fin G₁.numEdges)
    (perms : Fin 16 → Equiv.Perm (Fin D₀)) (x : SubHalf G₁ D₀) :
    subOpp G₁ edgeOf perms x ≠ x := by
  rcases x with h | ⟨r, j, k⟩
  · obtain ⟨e, b, rfl⟩ : ∃ e b, G₁.ep e b = h :=
      ⟨_, _, sub_ep_epEquiv_symm G₁ h⟩
    rw [subOpp_inl, sub_epEquiv_symm_ep]
    cases hinv : invEdge edgeOf e with
    | none =>
      rw [subInlOpp_none G₁ edgeOf hinv]
      intro heq
      have h2 : ((e, !b) : Fin G₁.numEdges × Bool) = (e, b) :=
        G₁.ep_bij.1 (Sum.inl.inj heq)
      cases b <;> simp at h2
    | some r =>
      rw [subInlOpp_some G₁ edgeOf hinv]
      cases b
      · rw [if_neg Bool.false_ne_true]; exact Sum.inr_ne_inl
      · rw [if_pos rfl]; exact Sum.inr_ne_inl
  · rw [subOpp_inr]
    have hj32 := j.isLt
    have hk3 := k.isLt
    intro heq
    by_cases hk0 : k.val = 0
    · by_cases hj0 : j.val = 0
      · rw [sco_k0_j0 G₁ edgeOf perms r j k hk0 hj0] at heq
        exact Sum.inl_ne_inr heq
      · rw [sco_k0 G₁ edgeOf perms r j k hk0 hj0] at heq
        exact absurd (subHalf_inr_inj heq).2.2 (by change (1 : ℕ) ≠ k.val; omega)
    · by_cases hk1 : k.val = 1
      · by_cases hj31 : j.val = 31
        · rw [sco_k1_j31 G₁ edgeOf perms r j k hk1 hj31] at heq
          exact Sum.inl_ne_inr heq
        · rw [sco_k1 G₁ edgeOf perms r j k hk1 hj31] at heq
          exact absurd (subHalf_inr_inj heq).2.2 (by change (0 : ℕ) ≠ k.val; omega)
      · have hk2 : k.val = 2 := by omega
        by_cases hev : j.val % 2 = 0
        · rw [sco_k2_even G₁ edgeOf perms r j k hk2 hev] at heq
          exact absurd (subHalf_inr_inj heq).2.1 (by change j.val + 1 ≠ j.val; omega)
        · rw [sco_k2_odd G₁ edgeOf perms r j k hk2 hev] at heq
          exact absurd (subHalf_inr_inj heq).2.1 (by change j.val - 1 ≠ j.val; omega)

lemma subOpp_conn (G₁ : CubicLeafGraph) {D₀ : ℕ} (edgeOf : Fin D₀ → Fin G₁.numEdges)
    (perms : Fin 16 → Equiv.Perm (Fin D₀)) (hinj : Function.Injective edgeOf)
    (S : Finset (SubVert G₁ D₀)) (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ) :
    ∃ x : SubHalf G₁ D₀, subHalfVtx x ∈ S ∧ subHalfVtx (subOpp G₁ edgeOf perms x) ∉ S := by
  by_contra hno
  push Not at hno
  have hiff : ∀ x : SubHalf G₁ D₀,
      subHalfVtx x ∈ S ↔ subHalfVtx (subOpp G₁ edgeOf perms x) ∈ S := by
    intro x
    refine ⟨hno x, fun h => ?_⟩
    have h2 := hno _ h
    rwa [subOpp_invol G₁ edgeOf perms hinj x] at h2
  have hchain : ∀ r : Fin D₀, ∀ j : Fin 32,
      ((Sum.inr (r, j) : SubVert G₁ D₀) ∈ S ↔
        (Sum.inl (G₁.ep (edgeOf r) false).1 : SubVert G₁ D₀) ∈ S) := by
    intro r j
    obtain ⟨n, hn⟩ := j
    induction n with
    | zero =>
      have h := hiff (Sum.inr (r, ⟨0, hn⟩, ⟨0, by decide⟩))
      rw [subOpp_inr, sco_k0_j0 G₁ edgeOf perms r ⟨0, hn⟩ ⟨0, by decide⟩ rfl rfl] at h
      exact h
    | succ n ih =>
      have h := hiff (Sum.inr (r, ⟨n, by omega⟩, ⟨1, by decide⟩))
      rw [subOpp_inr, sco_k1 G₁ edgeOf perms r ⟨n, by omega⟩ ⟨1, by decide⟩ rfl
        (by change n ≠ 31; omega)] at h
      exact h.symm.trans (ih (by omega))
  have hend : ∀ r : Fin D₀,
      ((Sum.inr (r, ⟨31, by decide⟩) : SubVert G₁ D₀) ∈ S ↔
        (Sum.inl (G₁.ep (edgeOf r) true).1 : SubVert G₁ D₀) ∈ S) := by
    intro r
    have h := hiff (Sum.inr (r, ⟨31, by decide⟩, ⟨1, by decide⟩))
    rw [subOpp_inr, sco_k1_j31 G₁ edgeOf perms r ⟨31, by decide⟩ ⟨1, by decide⟩ rfl rfl] at h
    exact h
  have hedge : ∀ e : Fin G₁.numEdges,
      ((Sum.inl (G₁.ep e false).1 : SubVert G₁ D₀) ∈ S ↔
        (Sum.inl (G₁.ep e true).1 : SubVert G₁ D₀) ∈ S) := by
    intro e
    cases hinv : invEdge edgeOf e with
    | none =>
      have h := hiff (Sum.inl (G₁.ep e false))
      rw [subOpp_inl, sub_epEquiv_symm_ep, subInlOpp_none G₁ edgeOf hinv] at h
      exact h
    | some r =>
      have hre : edgeOf r = e := (invEdge_eq_some hinj).mp hinv
      subst hre
      exact (hchain r ⟨31, by decide⟩).symm.trans (hend r)
  let S₁ : Finset (Fin G₁.numVerts) :=
    Finset.univ.filter (fun v₁ => (Sum.inl v₁ : SubVert G₁ D₀) ∈ S)
  by_cases hS1ne : S₁.Nonempty
  · by_cases hS1u : S₁ = Finset.univ
    · apply hSuniv
      rw [Finset.eq_univ_iff_forall]
      rintro (v₁ | ⟨r, j⟩)
      · have hv : v₁ ∈ S₁ := by rw [hS1u]; exact Finset.mem_univ _
        exact (Finset.mem_filter.mp hv).2
      · have hv : (G₁.ep (edgeOf r) false).1 ∈ S₁ := by rw [hS1u]; exact Finset.mem_univ _
        exact (hchain r j).mpr (Finset.mem_filter.mp hv).2
    · obtain ⟨e, he⟩ := G₁.vert_conn S₁ hS1ne hS1u
      have h := hedge e
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at he
      tauto
  · rcases hSne with ⟨u, hu⟩
    apply hS1ne
    rcases u with v₁ | ⟨r, j⟩
    · exact ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    · exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hchain r j).mp hu⟩⟩

/-- Dependent half-edge involution transported through `subHalfEquiv`. -/
noncomputable def subHalfOpp (G₁ : CubicLeafGraph) {D₀ : ℕ}
    (edgeOf : Fin D₀ → Fin G₁.numEdges) (perms : Fin 16 → Equiv.Perm (Fin D₀))
    (h : Σ v : SubVert G₁ D₀, Fin (if subIsThree G₁ D₀ v then 3 else 1)) :
    Σ v : SubVert G₁ D₀, Fin (if subIsThree G₁ D₀ v then 3 else 1) :=
  subHalfEquiv G₁ D₀ (subOpp G₁ edgeOf perms ((subHalfEquiv G₁ D₀).symm h))

/-- `G₂`: subdivide each chosen edge `edgeOf r` into a `32`-vertex chain and wire the `16`
matchings `(r, 2m) ↔ (π_m r, 2m + 1)` (`walks.md` §2). -/
noncomputable def subdivideMatchGraph (G₁ : CubicLeafGraph) {D₀ : ℕ}
    (edgeOf : Fin D₀ → Fin G₁.numEdges) (hinj : Function.Injective edgeOf)
    (perms : Fin 16 → Equiv.Perm (Fin D₀)) : CubicLeafGraph :=
  CubicLeafGraph.ofInvolution (subIsThree G₁ D₀) (subHalfOpp G₁ edgeOf perms)
    (fun h => by
      unfold subHalfOpp
      rw [Equiv.symm_apply_apply, subOpp_invol G₁ edgeOf perms hinj _,
        Equiv.apply_symm_apply])
    (fun h heq => by
      have h2 := congrArg (subHalfEquiv G₁ D₀).symm heq
      unfold subHalfOpp at h2
      rw [Equiv.symm_apply_apply] at h2
      exact subOpp_ne G₁ edgeOf perms _ h2)
    (fun S hSne hSuniv => by
      obtain ⟨x, hx, hox⟩ := subOpp_conn G₁ edgeOf perms hinj S hSne hSuniv
      refine ⟨subHalfEquiv G₁ D₀ x, ?_, ?_⟩
      · rw [subHalfEquiv_fst]; exact hx
      · unfold subHalfOpp
        rw [Equiv.symm_apply_apply, subHalfEquiv_fst]
        exact hox)
    (by
      obtain ⟨v, hv⟩ := G₁.has_three
      exact ⟨Sum.inl v, hv⟩)


/-! ### Part 2D (cont.): Path-Free Spread Bound and Per-Piece Poincaré -/

/-- Edges with both endpoints in `B`. -/
def CubicLeafGraph.innerEdges (G : CubicLeafGraph) (B : Finset (Fin G.numVerts)) :
    Finset (Fin G.numEdges) :=
  Finset.univ.filter (fun e => (G.ep e false).1 ∈ B ∧ (G.ep e true).1 ∈ B)

/-- Co-area spread bound: on a connected vertex set `B`, the oscillation of `g` is at most the
total absolute variation of `g` over the inner edges of `B` (no explicit paths needed). -/
lemma CubicLeafGraph.spread_le_edge_sum (G : CubicLeafGraph) (B : Finset (Fin G.numVerts))
    (hB : G.SubgraphConn B) :
    ∀ (g : Fin G.numVerts → ℝ), ∀ u ∈ B, ∀ w ∈ B,
      g u - g w ≤ ∑ e ∈ G.innerEdges B, |g (G.ep e false).1 - g (G.ep e true).1| := by
  have hind : ∀ n : ℕ, ∀ g : Fin G.numVerts → ℝ, (B.image g).card ≤ n →
      ∀ u ∈ B, ∀ w ∈ B,
        g u - g w ≤ ∑ e ∈ G.innerEdges B, |g (G.ep e false).1 - g (G.ep e true).1| := by
    intro n
    induction n with
    | zero =>
      intro g hcard u hu
      exfalso
      have hne : (B.image g).Nonempty := ⟨g u, Finset.mem_image_of_mem g hu⟩
      have := hne.card_pos
      omega
    | succ n ih =>
      intro g hcard u hu w hw
      have hsum_nn : 0 ≤ ∑ e ∈ G.innerEdges B, |g (G.ep e false).1 - g (G.ep e true).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have hImne : (B.image g).Nonempty := ⟨g u, Finset.mem_image_of_mem g hu⟩
      let t₀ := (B.image g).min' hImne
      have ht₀_le : ∀ z ∈ B, t₀ ≤ g z := fun z hz =>
        Finset.min'_le _ _ (Finset.mem_image_of_mem g hz)
      let S := B.filter (fun z => g z = t₀)
      by_cases hSB : S = B
      · have hgu : g u = t₀ := by
          have : u ∈ S := by rw [hSB]; exact hu
          exact (Finset.mem_filter.mp this).2
        have hgw : g w = t₀ := by
          have : w ∈ S := by rw [hSB]; exact hw
          exact (Finset.mem_filter.mp this).2
        rw [hgu, hgw, sub_self]
        exact hsum_nn
      · have hSne : S.Nonempty := by
          obtain ⟨z, hz, hzt⟩ := Finset.mem_image.mp ((B.image g).min'_mem hImne)
          exact ⟨z, Finset.mem_filter.mpr ⟨hz, hzt⟩⟩
        have hSsub : S ⊂ B :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hSB⟩
        obtain ⟨x, hxS, y, hyBS, hxy⟩ := hB.2 S hSne hSsub
        have hyB : y ∈ B := (Finset.mem_sdiff.mp hyBS).1
        have hyS : y ∉ S := (Finset.mem_sdiff.mp hyBS).2
        have hxB : x ∈ B := (Finset.mem_filter.mp hxS).1
        have hgx : g x = t₀ := (Finset.mem_filter.mp hxS).2
        have hBSne : (B \ S).Nonempty := ⟨y, hyBS⟩
        have hIm2ne : ((B \ S).image g).Nonempty := hBSne.image g
        let t₁ := ((B \ S).image g).min' hIm2ne
        have ht₁_le : ∀ z ∈ B \ S, t₁ ≤ g z := fun z hz =>
          Finset.min'_le _ _ (Finset.mem_image_of_mem g hz)
        have hnotS_gt : ∀ z ∈ B, z ∉ S → t₀ < g z := by
          intro z hz hzS
          refine lt_of_le_of_ne (ht₀_le z hz) (fun h => hzS ?_)
          exact Finset.mem_filter.mpr ⟨hz, h.symm⟩
        obtain ⟨z₁, hz₁, hz₁t⟩ := Finset.mem_image.mp (((B \ S).image g).min'_mem hIm2ne)
        have ht₀₁ : t₀ < t₁ := by
          have h := hnotS_gt z₁ (Finset.mem_sdiff.mp hz₁).1 (Finset.mem_sdiff.mp hz₁).2
          change t₀ < ((B \ S).image g).min' hIm2ne
          rw [← hz₁t]
          exact h
        let g' : Fin G.numVerts → ℝ := fun z => max (g z) t₁
        have hsubIm : B.image g' ⊆ (B.image g).erase t₀ := by
          intro a ha
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
          by_cases hzS : z ∈ S
          · have hgz : g z = t₀ := (Finset.mem_filter.mp hzS).2
            have hg'z : g' z = t₁ := by
              change max (g z) t₁ = t₁
              rw [hgz]; exact max_eq_right ht₀₁.le
            rw [hg'z]
            refine Finset.mem_erase.mpr ⟨ne_of_gt ht₀₁, ?_⟩
            change ((B \ S).image g).min' hIm2ne ∈ B.image g
            rw [← hz₁t]
            exact Finset.mem_image_of_mem g (Finset.mem_sdiff.mp hz₁).1
          · have hzBS : z ∈ B \ S := Finset.mem_sdiff.mpr ⟨hz, hzS⟩
            have hg'z : g' z = g z := max_eq_left (ht₁_le z hzBS)
            rw [hg'z]
            exact Finset.mem_erase.mpr ⟨ne_of_gt (hnotS_gt z hz hzS),
              Finset.mem_image_of_mem g hz⟩
        have hcard' : (B.image g').card ≤ n := by
          have h1 := Finset.card_le_card hsubIm
          have h2 := Finset.card_erase_of_mem ((B.image g).min'_mem hImne)
          change (B.image g').card ≤ n
          have : ((B.image g).erase t₀).card = (B.image g).card - 1 := h2
          omega
        have hIH := ih g' hcard' u hu w hw
        have hgu' : g u ≤ g' u := le_max_left _ _
        have hgw' : g' w ≤ g w + (t₁ - t₀) := by
          by_cases hwS : w ∈ S
          · have hgw : g w = t₀ := (Finset.mem_filter.mp hwS).2
            change max (g w) t₁ ≤ g w + (t₁ - t₀)
            rw [hgw, max_eq_right ht₀₁.le]
            linarith
          · have hwBS : w ∈ B \ S := Finset.mem_sdiff.mpr ⟨hw, hwS⟩
            change max (g w) t₁ ≤ g w + (t₁ - t₀)
            rw [max_eq_left (ht₁_le w hwBS)]
            linarith
        have hgy1 : t₁ ≤ g y := ht₁_le y hyBS
        simp only [CubicLeafGraph.adjVert, decide_eq_true_eq] at hxy
        obtain ⟨e₀, he₀⟩ := hxy
        have he₀B : e₀ ∈ G.innerEdges B := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact ⟨hxB, hyB⟩
          · rw [h1, h2]; exact ⟨hyB, hxB⟩
        have hterm : |g' (G.ep e₀ false).1 - g' (G.ep e₀ true).1| + (t₁ - t₀) ≤
            |g (G.ep e₀ false).1 - g (G.ep e₀ true).1| := by
          have hg'x : g' x = t₁ := by
            change max (g x) t₁ = t₁
            rw [hgx]; exact max_eq_right ht₀₁.le
          have hg'y : g' y = g y := max_eq_left hgy1
          rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, hg'x, hg'y, hgx, abs_of_nonpos (show t₁ - g y ≤ 0 by linarith),
              abs_of_nonpos (show t₀ - g y ≤ 0 by linarith)]
            linarith
          · rw [h1, h2, hg'x, hg'y, hgx, abs_of_nonneg (show 0 ≤ g y - t₁ by linarith),
              abs_of_nonneg (show 0 ≤ g y - t₀ by linarith)]
            linarith
        have hrest : ∑ e ∈ (G.innerEdges B).erase e₀,
            |g' (G.ep e false).1 - g' (G.ep e true).1| ≤
            ∑ e ∈ (G.innerEdges B).erase e₀, |g (G.ep e false).1 - g (G.ep e true).1| :=
          Finset.sum_le_sum (fun e _ => abs_max_sub_max_le_abs _ _ _)
        have hsg : |g (G.ep e₀ false).1 - g (G.ep e₀ true).1| +
            ∑ e ∈ (G.innerEdges B).erase e₀, |g (G.ep e false).1 - g (G.ep e true).1| =
            ∑ e ∈ G.innerEdges B, |g (G.ep e false).1 - g (G.ep e true).1| :=
          Finset.add_sum_erase _ (fun e => |g (G.ep e false).1 - g (G.ep e true).1|) he₀B
        have hsg' : |g' (G.ep e₀ false).1 - g' (G.ep e₀ true).1| +
            ∑ e ∈ (G.innerEdges B).erase e₀, |g' (G.ep e false).1 - g' (G.ep e true).1| =
            ∑ e ∈ G.innerEdges B, |g' (G.ep e false).1 - g' (G.ep e true).1| :=
          Finset.add_sum_erase _ (fun e => |g' (G.ep e false).1 - g' (G.ep e true).1|) he₀B
        linarith
  intro g u hu w hw
  exact hind _ g le_rfl u hu w hw

/-- Cauchy–Schwarz `(∑ f)² ≤ #s · ∑ f²`. -/
lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ => (1 : ℝ))
  have e1 : ∑ i ∈ s, f i * 1 = ∑ i ∈ s, f i := by simp
  have e2 : ∑ i ∈ s, (1 : ℝ) ^ 2 = s.card := by simp
  rw [e1, e2] at h
  linarith [h, mul_comm (s.card : ℝ) (∑ i ∈ s, f i ^ 2)]

/-- Per-piece Poincaré: squared deviations from any root are bounded by the inner-edge energy. -/
lemma CubicLeafGraph.piece_sq_dev_le (G : CubicLeafGraph) (B : Finset (Fin G.numVerts))
    (hB : G.SubgraphConn B) (g : Fin G.numVerts → ℝ) (ρ : Fin G.numVerts) (hρ : ρ ∈ B) :
    ∑ w ∈ B, (g w - g ρ) ^ 2 ≤
      (B.card : ℝ) * ((G.innerEdges B).card : ℝ) *
        ∑ e ∈ G.innerEdges B, (g (G.ep e false).1 - g (G.ep e true).1) ^ 2 := by
  have hpt : ∀ w ∈ B, (g w - g ρ) ^ 2 ≤ ((G.innerEdges B).card : ℝ) *
      ∑ e ∈ G.innerEdges B, (g (G.ep e false).1 - g (G.ep e true).1) ^ 2 := by
    intro w hw
    have h1 := G.spread_le_edge_sum B hB g w hw ρ hρ
    have h2 := G.spread_le_edge_sum B hB g ρ hρ w hw
    have habs : |g w - g ρ| ≤
        ∑ e ∈ G.innerEdges B, |g (G.ep e false).1 - g (G.ep e true).1| :=
      abs_sub_le_iff.mpr ⟨h1, h2⟩
    have hcs := sq_sum_le_card_mul_sum_sq' (G.innerEdges B)
      (fun e => |g (G.ep e false).1 - g (G.ep e true).1|)
    simp only [sq_abs] at hcs
    calc (g w - g ρ) ^ 2 = |g w - g ρ| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ e ∈ G.innerEdges B, |g (G.ep e false).1 - g (G.ep e true).1|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ _ := hcs
  calc ∑ w ∈ B, (g w - g ρ) ^ 2
      ≤ ∑ _w ∈ B, ((G.innerEdges B).card : ℝ) *
          ∑ e ∈ G.innerEdges B, (g (G.ep e false).1 - g (G.ep e true).1) ^ 2 :=
        Finset.sum_le_sum hpt
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Discrete path Cauchy–Schwarz: `(a 0 - a n)² ≤ n · ∑_{i<n} (a i - a (i+1))²`. -/
lemma path_sq_le (a : ℕ → ℝ) (n : ℕ) :
    (a 0 - a n) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (a i - a (i + 1)) ^ 2 := by
  have htel : a 0 - a n = ∑ i ∈ Finset.range n, (a i - a (i + 1)) := by
    rw [Finset.sum_range_sub' a n]
  rw [htel]
  have := sq_sum_le_card_mul_sum_sq' (Finset.range n) (fun i => a i - a (i + 1))
  simpa [Finset.card_range] using this


/-! ### Part 2D (cont.): Edge-Site Poincaré from Vertex Poincaré (`walks.md` §2, last paragraph) -/

/-- Value of an edge function at port `n` of vertex `v` (`0` outside the port range). -/
noncomputable def CubicLeafGraph.portVal (G : CubicLeafGraph) (f : Fin G.numEdges → ℝ)
    (v : Fin G.numVerts) (n : ℕ) : ℝ :=
  if h : n < (if G.isThree v then 3 else 1) then f (G.epEquiv.symm ⟨v, ⟨n, h⟩⟩).1 else 0

lemma CubicLeafGraph.portVal_eq (G : CubicLeafGraph) (f : Fin G.numEdges → ℝ)
    (σ : Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1)) (v : Fin G.numVerts) (n : ℕ)
    (hv : σ.1 = v) (hn : σ.2.val = n) :
    f (G.epEquiv.symm σ).1 = G.portVal f v n := by
  rcases σ with ⟨w, k⟩
  dsimp only at hv hn
  subst hv hn
  simp [CubicLeafGraph.portVal, k.isLt]

lemma CubicLeafGraph.stepHalf_fst (G : CubicLeafGraph) (dir : Bool)
    (σ : Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1)) :
    (G.stepHalf dir σ).1 = σ.1 := by
  unfold CubicLeafGraph.stepHalf
  split_ifs <;> rfl

lemma CubicLeafGraph.stepHalf_val (G : CubicLeafGraph) (dir : Bool)
    (σ : Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1)) :
    (G.stepHalf dir σ).2.val =
      if G.isThree σ.1 then (σ.2.val + if dir then 2 else 1) % 3 else σ.2.val := by
  unfold CubicLeafGraph.stepHalf
  by_cases h3 : G.isThree σ.1 = true
  · rw [dif_pos h3]
    simp [h3]
  · rw [dif_neg h3]
    simp [h3]

lemma sum_fin_ite_three (b : Bool) (φ : ℕ → ℝ) :
    ∑ k : Fin (if b then 3 else 1), φ k.val = if b then φ 0 + φ 1 + φ 2 else φ 0 := by
  rw [Fin.sum_univ_eq_sum_range φ]
  cases b <;> simp [Finset.sum_range_succ]

/-- Triangle energy at a vertex (`0` at leaves). -/
noncomputable def CubicLeafGraph.triv (G : CubicLeafGraph) (f : Fin G.numEdges → ℝ)
    (v : Fin G.numVerts) : ℝ :=
  if G.isThree v then
    (G.portVal f v 0 - G.portVal f v 1) ^ 2 + (G.portVal f v 1 - G.portVal f v 2) ^ 2 +
      (G.portVal f v 2 - G.portVal f v 0) ^ 2
  else 0

/-- Incidence mean `h_v` of an edge function at a vertex. -/
noncomputable def CubicLeafGraph.hmean (G : CubicLeafGraph) (f : Fin G.numEdges → ℝ)
    (v : Fin G.numVerts) : ℝ :=
  if G.isThree v then (G.portVal f v 0 + G.portVal f v 1 + G.portVal f v 2) / 3
  else G.portVal f v 0

/-- Vertex degree as a real number. -/
noncomputable def CubicLeafGraph.degR (G : CubicLeafGraph) (v : Fin G.numVerts) : ℝ :=
  if G.isThree v then 3 else 1

lemma CubicLeafGraph.degR_le (G : CubicLeafGraph) (v : Fin G.numVerts) : G.degR v ≤ 3 := by
  unfold CubicLeafGraph.degR
  split_ifs <;> norm_num

lemma CubicLeafGraph.vertex_step_sum (G : CubicLeafGraph) (f : Fin G.numEdges → ℝ)
    (v : Fin G.numVerts) :
    ∑ k : Fin (if G.isThree v then 3 else 1), ∑ dir : Bool,
      (f (G.epEquiv.symm ⟨v, k⟩).1 - f (G.epEquiv.symm (G.stepHalf dir ⟨v, k⟩)).1) ^ 2 =
      2 * G.triv f v := by
  have hself : ∀ k : Fin (if G.isThree v then 3 else 1),
      f (G.epEquiv.symm ⟨v, k⟩).1 = G.portVal f v k.val :=
    fun k => G.portVal_eq f _ v _ rfl rfl
  have hstep : ∀ (k : Fin (if G.isThree v then 3 else 1)) (dir : Bool),
      f (G.epEquiv.symm (G.stepHalf dir ⟨v, k⟩)).1 =
        G.portVal f v (if G.isThree v then (k.val + if dir then 2 else 1) % 3 else k.val) :=
    fun k dir => G.portVal_eq f _ v _ (G.stepHalf_fst dir _) (G.stepHalf_val dir _)
  simp only [hself, hstep]
  rw [sum_fin_ite_three (G.isThree v) (fun n => ∑ dir : Bool, (G.portVal f v n -
    G.portVal f v (if G.isThree v then (n + if dir then 2 else 1) % 3 else n)) ^ 2)]
  unfold CubicLeafGraph.triv
  by_cases h3 : G.isThree v = true
  · simp only [h3, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Nat.reduceAdd,
      Nat.reduceMod]
    ring
  · simp [h3]

lemma CubicLeafGraph.vertex_dev_sum (G : CubicLeafGraph) (f : Fin G.numEdges → ℝ)
    (v : Fin G.numVerts) (c : ℝ) :
    ∑ k : Fin (if G.isThree v then 3 else 1), (f (G.epEquiv.symm ⟨v, k⟩).1 - c) ^ 2 =
      G.triv f v / 3 + G.degR v * (G.hmean f v - c) ^ 2 := by
  have hself : ∀ k : Fin (if G.isThree v then 3 else 1),
      f (G.epEquiv.symm ⟨v, k⟩).1 = G.portVal f v k.val :=
    fun k => G.portVal_eq f _ v _ rfl rfl
  simp only [hself]
  rw [sum_fin_ite_three (G.isThree v) (fun n => (G.portVal f v n - c) ^ 2)]
  unfold CubicLeafGraph.triv CubicLeafGraph.degR CubicLeafGraph.hmean
  by_cases h3 : G.isThree v = true
  · simp only [h3, ↓reduceIte]
    ring
  · simp only [h3, Bool.false_eq_true, ↓reduceIte]
    ring

lemma CubicLeafGraph.sum_half (G : CubicLeafGraph)
    (ψ : (Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1)) → ℝ) :
    ∑ σ, ψ σ = ∑ e : Fin G.numEdges, (ψ (G.ep e false) + ψ (G.ep e true)) := by
  rw [← G.epEquiv.sum_comp ψ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Fintype.sum_bool]
  exact add_comm _ _

lemma CubicLeafGraph.deg4_four_mul_energy (G : CubicLeafGraph) (f : Fin G.numEdges → ℝ) :
    4 * ∑ e, ∑ e', G.toDeg4Graph.kernel e e' * (f e - f e') ^ 2 =
      ∑ σ, ∑ dir : Bool,
        (f (G.epEquiv.symm σ).1 - f (G.epEquiv.symm (G.stepHalf dir σ)).1) ^ 2 := by
  have hfib : ∀ e : Fin G.numEdges, ∑ e', (G.toDeg4Graph.adjCount e e' : ℝ) * (f e - f e') ^ 2 =
      ∑ p : Bool × Bool, (f e - f (G.stepPair e p.1 p.2).1) ^ 2 := by
    intro e
    have hpt : ∀ e' : Fin G.numEdges,
        (G.toDeg4Graph.adjCount e e' : ℝ) * (f e - f e') ^ 2 =
          ∑ p : Bool × Bool,
            if (G.stepPair e p.1 p.2).1 = e' then (f e - f e') ^ 2 else 0 := by
      intro e'
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [Finset.sum_congr rfl (fun e' _ => hpt e'), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_ite_eq]
    simp
  have hk : ∀ e e' : Fin G.numEdges, G.toDeg4Graph.kernel e e' * (f e - f e') ^ 2 =
      (G.toDeg4Graph.adjCount e e' : ℝ) * (f e - f e') ^ 2 / 4 := by
    intro e e'
    unfold Deg4Graph.kernel
    ring
  simp only [hk]
  rw [Finset.mul_sum]
  have h1 : ∀ e : Fin G.numEdges, 4 * ∑ e', (G.toDeg4Graph.adjCount e e' : ℝ) *
      (f e - f e') ^ 2 / 4 = ∑ p : Bool × Bool, (f e - f (G.stepPair e p.1 p.2).1) ^ 2 := by
    intro e
    rw [← Finset.sum_div, ← hfib e]
    ring
  rw [Finset.sum_congr rfl (fun e _ => h1 e)]
  rw [← G.epEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun dir _ => ?_))
  have he : (G.epEquiv.symm (G.epEquiv (e, b))).1 = e := by rw [Equiv.symm_apply_apply]
  rw [he]
  rfl

/-- Edge-site Poincaré inequality for the degree-4 edge-site walk `H = G.toDeg4Graph`, from a
vertex Poincaré inequality with constant `C₀` (`walks.md` §2: `Var(f) ≤ (1/3 + 2 C₀) E_H(f)`). -/
theorem CubicLeafGraph.edgeSite_poincare (G : CubicLeafGraph) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hV : ∀ g : Fin G.numVerts → ℝ, ∃ c : ℝ, ∑ v, (g v - c) ^ 2 ≤
      C₀ * ∑ e, (g (G.ep e false).1 - g (G.ep e true).1) ^ 2)
    (f : Fin G.numEdges → ℝ) :
    ∃ c : ℝ, ∑ e, (f e - c) ^ 2 ≤
      (1 / 3 + 2 * C₀) * ∑ e, ∑ e', G.toDeg4Graph.kernel e e' * (f e - f e') ^ 2 := by
  obtain ⟨c, hc⟩ := hV (G.hmean f)
  refine ⟨c, ?_⟩
  set Q := ∑ e, ∑ e', G.toDeg4Graph.kernel e e' * (f e - f e') ^ 2 with hQdef
  set U := ∑ v, G.triv f v with hUdef
  have hQU : 4 * Q = 2 * U := by
    rw [hQdef, G.deg4_four_mul_energy f, Fintype.sum_sigma, hUdef, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => G.vertex_step_sum f v)
  have hFe : ∀ e b, f (G.epEquiv.symm (G.ep e b)).1 = f e := by
    intro e b
    have : G.epEquiv.symm (G.ep e b) = (e, b) := G.epEquiv.symm_apply_apply (e, b)
    rw [this]
  have hA : 2 * ∑ e, (f e - c) ^ 2 =
      ∑ v, (G.triv f v / 3 + G.degR v * (G.hmean f v - c) ^ 2) := by
    have h1 := G.sum_half (fun σ => (f (G.epEquiv.symm σ).1 - c) ^ 2)
    rw [Fintype.sum_sigma] at h1
    simp only [hFe] at h1
    rw [Finset.mul_sum]
    have h2 : ∑ e, 2 * (f e - c) ^ 2 = ∑ e, ((f e - c) ^ 2 + (f e - c) ^ 2) :=
      Finset.sum_congr rfl (fun e _ => by ring)
    rw [h2, ← h1]
    exact Finset.sum_congr rfl (fun v _ => G.vertex_dev_sum f v c)
  have hB : ∑ e, (G.hmean f (G.ep e false).1 - G.hmean f (G.ep e true).1) ^ 2 ≤
      2 * (U / 3) := by
    have h1 := G.sum_half (fun σ => (f (G.epEquiv.symm σ).1 - G.hmean f σ.1) ^ 2)
    rw [Fintype.sum_sigma] at h1
    simp only [hFe] at h1
    have h3 : ∑ v, ∑ k : Fin (if G.isThree v then 3 else 1),
        (f (G.epEquiv.symm ⟨v, k⟩).1 - G.hmean f v) ^ 2 = U / 3 := by
      rw [hUdef, Finset.sum_div]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [G.vertex_dev_sum f v (G.hmean f v)]
      ring
    have hpt : ∀ e : Fin G.numEdges,
        (G.hmean f (G.ep e false).1 - G.hmean f (G.ep e true).1) ^ 2 ≤
          2 * ((f e - G.hmean f (G.ep e false).1) ^ 2 +
            (f e - G.hmean f (G.ep e true).1) ^ 2) := by
      intro e
      nlinarith [sq_nonneg (G.hmean f (G.ep e false).1 + G.hmean f (G.ep e true).1 - 2 * f e)]
    calc ∑ e, (G.hmean f (G.ep e false).1 - G.hmean f (G.ep e true).1) ^ 2
        ≤ ∑ e, 2 * ((f e - G.hmean f (G.ep e false).1) ^ 2 +
            (f e - G.hmean f (G.ep e true).1) ^ 2) := Finset.sum_le_sum (fun e _ => hpt e)
      _ = 2 * (U / 3) := by rw [← Finset.mul_sum, ← h1, h3]
  have hdeg : ∑ v, G.degR v * (G.hmean f v - c) ^ 2 ≤ 3 * ∑ v, (G.hmean f v - c) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun v _ =>
      mul_le_mul_of_nonneg_right (G.degR_le v) (sq_nonneg _))
  have hsplit : ∑ v, (G.triv f v / 3 + G.degR v * (G.hmean f v - c) ^ 2) =
      U / 3 + ∑ v, G.degR v * (G.hmean f v - c) ^ 2 := by
    rw [Finset.sum_add_distrib, hUdef, Finset.sum_div]
  have hC : C₀ * ∑ e, (G.hmean f (G.ep e false).1 - G.hmean f (G.ep e true).1) ^ 2 ≤
      C₀ * (2 * (U / 3)) := mul_le_mul_of_nonneg_left hB hC₀
  have hU : U = 2 * Q := by linarith
  have key : 2 * ∑ e, (f e - c) ^ 2 ≤ U / 3 + 3 * (C₀ * (2 * (U / 3))) := by
    rw [hA, hsplit]
    linarith
  have hfin : (1 / 3 + 2 * C₀) * Q = (U / 3 + 3 * (C₀ * (2 * (U / 3)))) / 2 := by
    rw [hU]; ring
  linarith


/-! ### Part 2D (cont.): Edge Sums of `CubicLeafGraph.ofInvolution` -/

lemma CubicLeafGraph.ofInvolution_edge_sum {V : Type*} [Fintype V] [DecidableEq V]
    (isThree : V → Bool)
    (opp : (Σ v : V, Fin (if isThree v then 3 else 1)) →
      (Σ v : V, Fin (if isThree v then 3 else 1)))
    (hopp_inv : Function.Involutive opp)
    (hopp_ne : ∀ h, opp h ≠ h)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ h : Σ v : V, Fin (if isThree v then 3 else 1), h.1 ∈ S ∧ (opp h).1 ∉ S)
    (hthree : ∃ v : V, isThree v = true) (g : Fin (Fintype.card V) → ℝ) :
    2 * ∑ e : Fin (CubicLeafGraph.ofInvolution isThree opp hopp_inv hopp_ne hconn
        hthree).numEdges,
      (g ((CubicLeafGraph.ofInvolution isThree opp hopp_inv hopp_ne hconn hthree).ep e
          false).1 -
        g ((CubicLeafGraph.ofInvolution isThree opp hopp_inv hopp_ne hconn hthree).ep e
          true).1) ^ 2 =
      ∑ h : (Σ v : V, Fin (if isThree v then 3 else 1)),
        (g (Fintype.equivFin V h.1) - g (Fintype.equivFin V (opp h).1)) ^ 2 := by
  classical
  let H := Σ v : V, Fin (if isThree v then 3 else 1)
  let eH : H ≃ Fin (Fintype.card H) := Fintype.equivFin H
  let P : H → Prop := fun h => (eH h).val < (eH (opp h)).val
  let Edge := { h : H // P h }
  let eE : Edge ≃ Fin (Fintype.card Edge) := Fintype.equivFin Edge
  let φ : H → ℝ := fun h => (g (Fintype.equivFin V h.1) - g (Fintype.equivFin V (opp h).1)) ^ 2
  have hep : ∀ (e : Fin (Fintype.card Edge)) (b : Bool),
      ((CubicLeafGraph.ofInvolution isThree opp hopp_inv hopp_ne hconn hthree).ep e b).1 =
        Fintype.equivFin V (if b then opp (eE.symm e).1 else (eE.symm e).1).1 := by
    intro e b
    cases b <;> rfl
  have hsum1 : ∑ e : Fin (Fintype.card Edge),
      (g ((CubicLeafGraph.ofInvolution isThree opp hopp_inv hopp_ne hconn hthree).ep e
          false).1 -
        g ((CubicLeafGraph.ofInvolution isThree opp hopp_inv hopp_ne hconn hthree).ep e
          true).1) ^ 2 = ∑ x : Edge, φ x.1 := by
    rw [← eE.symm.sum_comp]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hep, hep]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl
  have hsub : ∑ x : Edge, φ x.1 = ∑ h ∈ Finset.univ.filter P, φ h :=
    (Finset.sum_subtype (Finset.univ.filter P) (fun h => by simp) φ).symm
  have hφopp : ∀ h, φ (opp h) = φ h := by
    intro h
    simp only [φ, hopp_inv h]
    ring
  have hnot : ∑ h ∈ Finset.univ.filter (fun h => ¬ P h), φ h =
      ∑ h ∈ Finset.univ.filter P, φ h := by
    refine Finset.sum_nbij' opp opp (fun h hh => ?_) (fun h hh => ?_)
      (fun h _ => hopp_inv h) (fun h _ => hopp_inv h) (fun h _ => (hφopp h).symm)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      simp only [P, hopp_inv h] at hh ⊢
      have hne : eH (opp h) ≠ eH h := fun heq => hopp_ne h (eH.injective heq)
      have hv : (eH (opp h)).val ≠ (eH h).val := Fin.val_ne_of_ne hne
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      simp only [P, hopp_inv h] at hh ⊢
      omega
  have htot := Finset.sum_filter_add_sum_filter_not Finset.univ P φ
  change 2 * ∑ e : Fin (Fintype.card Edge), _ = ∑ h : H, φ h
  rw [hsum1, hsub, ← htot, hnot]
  ring


/-! ### Part 2D (cont.): Vertex Poincaré on the Subdivided + Matched Graph -/

section SubPoincare

variable (G₁ : CubicLeafGraph) {D₀ : ℕ} (edgeOf : Fin D₀ → Fin G₁.numEdges)
  (perms : Fin 16 → Equiv.Perm (Fin D₀)) (g : SubVert G₁ D₀ → ℝ)

/-- Squared difference across the half-edge `x` of the subdivided graph. -/
noncomputable def subT (x : SubHalf G₁ D₀) : ℝ :=
  (g (subHalfVtx x) - g (subHalfVtx (subOpp G₁ edgeOf perms x))) ^ 2

/-- The `34`-point path `vf_r, (r,0), …, (r,31), vt_r` along the chain of piece `r`. -/
noncomputable def chainSeq (r : Fin D₀) (n : ℕ) : ℝ :=
  if n = 0 then g (Sum.inl (G₁.ep (edgeOf r) false).1)
  else if h : n ≤ 32 then g (Sum.inr (r, ⟨n - 1, by omega⟩))
  else g (Sum.inl (G₁.ep (edgeOf r) true).1)

/-- Chain energy of piece `r`. -/
noncomputable def chainE (r : Fin D₀) : ℝ :=
  ∑ i ∈ Finset.range 33, (chainSeq G₁ edgeOf g r i - chainSeq G₁ edgeOf g r (i + 1)) ^ 2

lemma chainE_nonneg (r : Fin D₀) : 0 ≤ chainE G₁ edgeOf g r :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma chainSeq_dev_le (r : Fin D₀) (n : ℕ) (hn : n ≤ 33) :
    (chainSeq G₁ edgeOf g r 0 - chainSeq G₁ edgeOf g r n) ^ 2 ≤ 33 * chainE G₁ edgeOf g r := by
  have h1 := path_sq_le (chainSeq G₁ edgeOf g r) n
  have h2 : ∑ i ∈ Finset.range n,
      (chainSeq G₁ edgeOf g r i - chainSeq G₁ edgeOf g r (i + 1)) ^ 2 ≤
      chainE G₁ edgeOf g r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hn)
      (fun _ _ _ => sq_nonneg _)
  have hn' : (n : ℝ) ≤ 33 := by exact_mod_cast hn
  have hE := chainE_nonneg G₁ edgeOf g r
  calc _ ≤ (n : ℝ) * _ := h1
    _ ≤ (n : ℝ) * chainE G₁ edgeOf g r := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ ≤ 33 * chainE G₁ edgeOf g r := mul_le_mul_of_nonneg_right hn' hE

lemma chainSeq_pair_le (r : Fin D₀) (a b : ℕ) (ha : a ≤ 33) (hb : b ≤ 33) :
    (chainSeq G₁ edgeOf g r a - chainSeq G₁ edgeOf g r b) ^ 2 ≤
      132 * chainE G₁ edgeOf g r := by
  have h1 := chainSeq_dev_le G₁ edgeOf g r a ha
  have h2 := chainSeq_dev_le G₁ edgeOf g r b hb
  nlinarith [sq_nonneg (chainSeq G₁ edgeOf g r a + chainSeq G₁ edgeOf g r b -
    2 * chainSeq G₁ edgeOf g r 0)]

lemma chainSeq_inr (r : Fin D₀) (j : Fin 32) :
    chainSeq G₁ edgeOf g r (j.val + 1) = g (Sum.inr (r, j)) := by
  unfold chainSeq
  rw [if_neg (by omega), dif_pos (by omega)]
  rfl

lemma chainSeq_zero (r : Fin D₀) :
    chainSeq G₁ edgeOf g r 0 = g (Sum.inl (G₁.ep (edgeOf r) false).1) := by
  unfold chainSeq
  rw [if_pos rfl]

lemma chainSeq_33 (r : Fin D₀) :
    chainSeq G₁ edgeOf g r 33 = g (Sum.inl (G₁.ep (edgeOf r) true).1) := by
  unfold chainSeq
  rw [if_neg (by omega), dif_neg (by omega)]

variable (hinj : Function.Injective edgeOf)
include hinj

lemma chainE_eq (r : Fin D₀) :
    chainE G₁ edgeOf g r =
      subT G₁ edgeOf perms g (Sum.inr (r, ⟨0, by decide⟩, ⟨0, by decide⟩)) +
        ∑ j : Fin 32, subT G₁ edgeOf perms g (Sum.inr (r, j, ⟨1, by decide⟩)) := by
  have hself : invEdge edgeOf (edgeOf r) = some r := (invEdge_eq_some hinj).mpr rfl
  unfold chainE
  rw [Finset.sum_range_succ']
  rw [add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold subT
    rw [subOpp_inr, sco_k0_j0 G₁ edgeOf perms r _ _ rfl rfl, chainSeq_zero]
    have h1 : chainSeq G₁ edgeOf g r (0 + 1) = g (Sum.inr (r, ⟨0, by decide⟩)) :=
      chainSeq_inr G₁ edgeOf g r ⟨0, by decide⟩
    rw [h1]
    change _ = (g (Sum.inr (r, ⟨0, by decide⟩)) - g (Sum.inl (G₁.ep (edgeOf r) false).1)) ^ 2
    ring
  · let φ : ℕ → ℝ := fun i => if h : i < 32 then
      subT G₁ edgeOf perms g (Sum.inr (r, ⟨i, h⟩, ⟨1, by decide⟩)) else 0
    have hφ : ∑ j : Fin 32, subT G₁ edgeOf perms g (Sum.inr (r, j, ⟨1, by decide⟩)) =
        ∑ i ∈ Finset.range 32, φ i := by
      rw [← Fin.sum_univ_eq_sum_range φ]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [φ, j.isLt, dif_pos]
    rw [hφ]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi32 : i < 32 := Finset.mem_range.mp hi
    simp only [φ, hi32, dif_pos]
    unfold subT
    rw [subOpp_inr]
    by_cases h31 : i = 31
    · subst h31
      rw [sco_k1_j31 G₁ edgeOf perms r _ _ rfl rfl, chainSeq_33]
      have h1 : chainSeq G₁ edgeOf g r (31 + 1) = g (Sum.inr (r, ⟨31, by decide⟩)) :=
        chainSeq_inr G₁ edgeOf g r ⟨31, by decide⟩
      rw [h1]
      rfl
    · rw [sco_k1 G₁ edgeOf perms r ⟨i, hi32⟩ _ rfl (by change i ≠ 31; omega)]
      have h1 : chainSeq G₁ edgeOf g r (i + 1) = g (Sum.inr (r, ⟨i, hi32⟩)) :=
        chainSeq_inr G₁ edgeOf g r ⟨i, hi32⟩
      have h2 : chainSeq G₁ edgeOf g r (i + 1 + 1) =
          g (Sum.inr (r, ⟨i + 1, by omega⟩)) :=
        chainSeq_inr G₁ edgeOf g r ⟨i + 1, by omega⟩
      rw [h1, h2]
      rfl

omit hinj in
lemma subT_nonneg (x : SubHalf G₁ D₀) : 0 ≤ subT G₁ edgeOf perms g x := sq_nonneg _

omit hinj in
/-- Matching term of the `m`-th matching at piece `r`. -/
lemma subT_match (r : Fin D₀) (m : Fin 16) :
    subT G₁ edgeOf perms g (Sum.inr (r, ⟨2 * m.val, by omega⟩, ⟨2, by decide⟩)) =
      (g (Sum.inr (r, ⟨2 * m.val, by omega⟩)) -
        g (Sum.inr (perms m r, ⟨2 * m.val + 1, by omega⟩))) ^ 2 := by
  unfold subT
  rw [subOpp_inr, sco_k2_even G₁ edgeOf perms r _ _ rfl (by change 2 * m.val % 2 = 0; omega)]
  have hm : (⟨2 * m.val / 2, by omega⟩ : Fin 16) = m := Fin.ext (by change 2 * m.val / 2 = _; omega)
  rw [hm]
  rfl

/-- Lower bound of the total half-edge energy by the original, chain, and matching parts. -/
lemma subJ_ge :
    ∑ h : G1Half G₁, subT G₁ edgeOf perms g (Sum.inl h) +
      ∑ r : Fin D₀, chainE G₁ edgeOf g r +
      ∑ m : Fin 16, ∑ r : Fin D₀,
        subT G₁ edgeOf perms g (Sum.inr (r, ⟨2 * m.val, by omega⟩, ⟨2, by decide⟩)) ≤
      ∑ x : SubHalf G₁ D₀, subT G₁ edgeOf perms g x := by
  rw [Fintype.sum_sum_type, add_assoc]
  refine add_le_add le_rfl ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ (α := Fin 16)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun r _ => ?_)
  rw [chainE_eq G₁ edgeOf perms g hinj r, Fintype.sum_prod_type]
  have hsplit : ∑ j : Fin 32, ∑ k : Fin 3, subT G₁ edgeOf perms g (Sum.inr (r, j, k)) =
      ∑ j : Fin 32, subT G₁ edgeOf perms g (Sum.inr (r, j, ⟨0, by decide⟩)) +
      ∑ j : Fin 32, subT G₁ edgeOf perms g (Sum.inr (r, j, ⟨1, by decide⟩)) +
      ∑ j : Fin 32, subT G₁ edgeOf perms g (Sum.inr (r, j, ⟨2, by decide⟩)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Fin.sum_univ_three]
    rfl
  rw [hsplit]
  have h0 : subT G₁ edgeOf perms g (Sum.inr (r, ⟨0, by decide⟩, ⟨0, by decide⟩)) ≤
      ∑ j : Fin 32, subT G₁ edgeOf perms g (Sum.inr (r, j, ⟨0, by decide⟩)) :=
    Finset.single_le_sum (f := fun j => subT G₁ edgeOf perms g (Sum.inr (r, j, ⟨0, by decide⟩)))
      (fun j _ => subT_nonneg G₁ edgeOf perms g _) (Finset.mem_univ _)
  have h2 : ∑ m : Fin 16,
      subT G₁ edgeOf perms g (Sum.inr (r, ⟨2 * m.val, by omega⟩, ⟨2, by decide⟩)) ≤
      ∑ j : Fin 32, subT G₁ edgeOf perms g (Sum.inr (r, j, ⟨2, by decide⟩)) := by
    let emb : Fin 16 → Fin 32 := fun m => ⟨2 * m.val, by omega⟩
    have hemb : Function.Injective emb := fun a b h => by
      have := congrArg Fin.val h
      exact Fin.ext (by simp only [emb] at this; omega)
    have himg := Finset.sum_image (s := Finset.univ) (g := emb)
      (f := fun j => subT G₁ edgeOf perms g (Sum.inr (r, j, ⟨2, by decide⟩)))
      (fun a _ b _ h => hemb h)
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => subT_nonneg G₁ edgeOf perms g _)
  linarith

end SubPoincare


section SubPoincare2

variable (G₁ : CubicLeafGraph) {D₀ : ℕ} (edgeOf : Fin D₀ → Fin G₁.numEdges)
  (perms : Fin 16 → Equiv.Perm (Fin D₀)) (g : SubVert G₁ D₀ → ℝ)

/-- `G₁`-edge energy of `g ∘ inl`. -/
noncomputable def subJ1 : ℝ :=
  ∑ e : Fin G₁.numEdges, (g (Sum.inl (G₁.ep e false).1) - g (Sum.inl (G₁.ep e true).1)) ^ 2

lemma subJ1_le (hinj : Function.Injective edgeOf) :
    subJ1 G₁ g ≤ ∑ h : G1Half G₁, subT G₁ edgeOf perms g (Sum.inl h) +
      33 * ∑ r, chainE G₁ edgeOf g r := by
  have hpt : ∀ e : Fin G₁.numEdges,
      (g (Sum.inl (G₁.ep e false).1) - g (Sum.inl (G₁.ep e true).1)) ^ 2 ≤
        subT G₁ edgeOf perms g (Sum.inl (G₁.ep e false)) +
          ∑ r ∈ Finset.univ.filter (fun r => edgeOf r = e), 33 * chainE G₁ edgeOf g r := by
    intro e
    have hnn : 0 ≤ ∑ r ∈ Finset.univ.filter (fun r => edgeOf r = e),
        33 * chainE G₁ edgeOf g r :=
      Finset.sum_nonneg (fun r _ => mul_nonneg (by norm_num) (chainE_nonneg G₁ edgeOf g r))
    have hT0 := subT_nonneg G₁ edgeOf perms g (Sum.inl (G₁.ep e false))
    cases hinv : invEdge edgeOf e with
    | none =>
      have hT : subT G₁ edgeOf perms g (Sum.inl (G₁.ep e false)) =
          (g (Sum.inl (G₁.ep e false).1) - g (Sum.inl (G₁.ep e true).1)) ^ 2 := by
        unfold subT
        rw [subOpp_inl, sub_epEquiv_symm_ep, subInlOpp_none G₁ edgeOf hinv]
        rfl
      linarith
    | some r =>
      have hre : edgeOf r = e := (invEdge_eq_some hinj).mp hinv
      have hmem : r ∈ Finset.univ.filter (fun r => edgeOf r = e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre⟩
      have h1 : (g (Sum.inl (G₁.ep e false).1) - g (Sum.inl (G₁.ep e true).1)) ^ 2 ≤
          33 * chainE G₁ edgeOf g r := by
        have := chainSeq_dev_le G₁ edgeOf g r 33 le_rfl
        rw [chainSeq_zero, chainSeq_33, hre] at this
        exact this
      have h2 : 33 * chainE G₁ edgeOf g r ≤ ∑ r' ∈ Finset.univ.filter (fun r => edgeOf r = e),
          33 * chainE G₁ edgeOf g r' :=
        Finset.single_le_sum (f := fun r' => 33 * chainE G₁ edgeOf g r')
          (fun r' _ => mul_nonneg (by norm_num) (chainE_nonneg G₁ edgeOf g r')) hmem
      linarith
  have hsum := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hpt e)
  rw [Finset.sum_add_distrib,
    Finset.sum_fiberwise Finset.univ edgeOf (fun r => 33 * chainE G₁ edgeOf g r),
    ← Finset.mul_sum] at hsum
  have hhalf := G₁.sum_half (fun h => subT G₁ edgeOf perms g (Sum.inl h))
  rw [Finset.sum_add_distrib] at hhalf
  have htrue : 0 ≤ ∑ e, subT G₁ edgeOf perms g (Sum.inl (G₁.ep e true)) :=
    Finset.sum_nonneg (fun e _ => subT_nonneg G₁ edgeOf perms g _)
  unfold subJ1
  change ∑ h : G1Half G₁, subT G₁ edgeOf perms g (Sum.inl h) = _ at hhalf
  linarith

lemma CubicLeafGraph.innerEdges_card_le (G : CubicLeafGraph) (B : Finset (Fin G.numVerts)) :
    (G.innerEdges B).card ≤ 3 * B.card := by
  let φ : Fin G.numEdges → Fin G.numVerts × ℕ := fun e => ((G.ep e false).1, (G.ep e false).2.val)
  have hinjφ : Set.InjOn φ (G.innerEdges B) := by
    intro a _ b _ h
    have h1 : (G.ep a false).1 = (G.ep b false).1 := congrArg Prod.fst h
    have h2 : (G.ep a false).2.val = (G.ep b false).2.val := congrArg Prod.snd h
    have h3 : G.ep a false = G.ep b false :=
      sigma_fin_ext (d := fun v => if G.isThree v then 3 else 1) h1 h2
    have h4 : ((a, false) : Fin G.numEdges × Bool) = (b, false) := G.ep_bij.1 h3
    exact congrArg Prod.fst h4
  have hmaps : ∀ e ∈ G.innerEdges B, φ e ∈ B ×ˢ Finset.range 3 := by
    intro e he
    have hB := (Finset.mem_filter.mp he).2.1
    refine Finset.mem_product.mpr ⟨hB, Finset.mem_range.mpr ?_⟩
    change (G.ep e false).2.val < 3
    have := (G.ep e false).2.isLt
    split_ifs at this <;> omega
  have := Finset.card_le_card_of_injOn φ hmaps hinjφ
  rw [Finset.card_product, Finset.card_range] at this
  linarith

lemma sub_piece_part (pieceOf : Fin G₁.numVerts → Fin D₀) (Pm : ℕ)
    (hconn : ∀ r, G₁.SubgraphConn (Finset.univ.filter (fun w => pieceOf w = r)))
    (hcard : ∀ r, (Finset.univ.filter (fun w => pieceOf w = r)).card ≤ Pm)
    (hedge : ∀ r, pieceOf (G₁.ep (edgeOf r) false).1 = r ∧
      pieceOf (G₁.ep (edgeOf r) true).1 = r) :
    ∑ w : Fin G₁.numVerts,
      (g (Sum.inl w) - g (Sum.inl (G₁.ep (edgeOf (pieceOf w)) false).1)) ^ 2 ≤
      (Pm : ℝ) * (3 * (Pm : ℝ)) * subJ1 G₁ g := by
  let gl : Fin G₁.numVerts → ℝ := fun w => g (Sum.inl w)
  let Fe : Fin G₁.numEdges → ℝ := fun e => (gl (G₁.ep e false).1 - gl (G₁.ep e true).1) ^ 2
  have hFe : ∀ e, 0 ≤ Fe e := fun e => sq_nonneg _
  rw [← Finset.sum_fiberwise Finset.univ pieceOf]
  have hpiece : ∀ r : Fin D₀,
      ∑ w ∈ Finset.univ.filter (fun w => pieceOf w = r),
        (g (Sum.inl w) - g (Sum.inl (G₁.ep (edgeOf (pieceOf w)) false).1)) ^ 2 ≤
      (Pm : ℝ) * (3 * (Pm : ℝ)) *
        ∑ e ∈ G₁.innerEdges (Finset.univ.filter (fun w => pieceOf w = r)), Fe e := by
    intro r
    let P := Finset.univ.filter (fun w => pieceOf w = r)
    have hcongr : ∑ w ∈ P,
        (g (Sum.inl w) - g (Sum.inl (G₁.ep (edgeOf (pieceOf w)) false).1)) ^ 2 =
        ∑ w ∈ P, (gl w - gl (G₁.ep (edgeOf r) false).1) ^ 2 := by
      refine Finset.sum_congr rfl (fun w hw => ?_)
      rw [(Finset.mem_filter.mp hw).2]
    change ∑ w ∈ P, _ ≤ _
    rw [hcongr]
    have hroot : (G₁.ep (edgeOf r) false).1 ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hedge r).1⟩
    have h1 := G₁.piece_sq_dev_le P (hconn r) gl _ hroot
    have hPc : (P.card : ℝ) ≤ Pm := by exact_mod_cast hcard r
    have hIc : ((G₁.innerEdges P).card : ℝ) ≤ 3 * Pm := by
      have := G₁.innerEdges_card_le P
      have h5 : P.card ≤ Pm := hcard r
      have h2 : (G₁.innerEdges P).card ≤ 3 * Pm := le_trans this (by omega)
      exact_mod_cast h2
    have hS : 0 ≤ ∑ e ∈ G₁.innerEdges P, Fe e := Finset.sum_nonneg (fun e _ => hFe e)
    calc _ ≤ _ := h1
      _ ≤ (Pm : ℝ) * (3 * (Pm : ℝ)) * ∑ e ∈ G₁.innerEdges P, Fe e := by
        apply mul_le_mul_of_nonneg_right _ hS
        exact mul_le_mul hPc hIc (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hinner : ∑ r : Fin D₀,
      ∑ e ∈ G₁.innerEdges (Finset.univ.filter (fun w => pieceOf w = r)), Fe e ≤
      subJ1 G₁ g := by
    have hsub : ∀ r : Fin D₀,
        ∑ e ∈ G₁.innerEdges (Finset.univ.filter (fun w => pieceOf w = r)), Fe e ≤
        ∑ e ∈ Finset.univ.filter (fun e => pieceOf (G₁.ep e false).1 = r), Fe e := by
      intro r
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun e _ _ => hFe e)
      have h1 := (Finset.mem_filter.mp he).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩
    calc _ ≤ ∑ r : Fin D₀,
          ∑ e ∈ Finset.univ.filter (fun e => pieceOf (G₁.ep e false).1 = r), Fe e :=
        Finset.sum_le_sum (fun r _ => hsub r)
      _ = ∑ e, Fe e := Finset.sum_fiberwise Finset.univ (fun e => pieceOf (G₁.ep e false).1) Fe
      _ = subJ1 G₁ g := rfl
  have hPP : (0 : ℝ) ≤ (Pm : ℝ) * (3 * (Pm : ℝ)) := by positivity
  calc _ ≤ ∑ r : Fin D₀, (Pm : ℝ) * (3 * (Pm : ℝ)) *
        ∑ e ∈ G₁.innerEdges (Finset.univ.filter (fun w => pieceOf w = r)), Fe e :=
      Finset.sum_le_sum (fun r _ => hpiece r)
    _ = (Pm : ℝ) * (3 * (Pm : ℝ)) * ∑ r : Fin D₀,
        ∑ e ∈ G₁.innerEdges (Finset.univ.filter (fun w => pieceOf w = r)), Fe e := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hinner hPP

lemma sub_fiber_weighted (pieceOf : Fin G₁.numVerts → Fin D₀) (Pm : ℕ)
    (hcard : ∀ r, (Finset.univ.filter (fun w => pieceOf w = r)).card ≤ Pm)
    (H : Fin D₀ → ℝ) (hH : ∀ r, 0 ≤ H r) :
    ∑ w : Fin G₁.numVerts, H (pieceOf w) ≤ (Pm : ℝ) * ∑ r, H r := by
  rw [← Finset.sum_fiberwise Finset.univ pieceOf, Finset.mul_sum]
  refine Finset.sum_le_sum (fun r _ => ?_)
  have hcongr : ∑ w ∈ Finset.univ.filter (fun w => pieceOf w = r), H (pieceOf w) =
      ∑ _w ∈ Finset.univ.filter (fun w => pieceOf w = r), H r :=
    Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2])
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hc : ((Finset.univ.filter (fun w => pieceOf w = r)).card : ℝ) ≤ Pm := by
    exact_mod_cast hcard r
  exact mul_le_mul_of_nonneg_right hc (hH r)

/-- Vertex Poincaré inequality on the subdivided + matched graph (`walks.md` §2):
`∑_a (g a - c)² ≤ K(Pm) · ∑_x (g(x) - g(opp x))²` with pieces of size `≤ Pm`. -/
theorem sub_vertex_poincare (hinj : Function.Injective edgeOf) (hD0 : 1 ≤ D₀)
    (pieceOf : Fin G₁.numVerts → Fin D₀) (Pm : ℕ)
    (hconn : ∀ r, G₁.SubgraphConn (Finset.univ.filter (fun w => pieceOf w = r)))
    (hcard : ∀ r, (Finset.univ.filter (fun w => pieceOf w = r)).card ≤ Pm)
    (hedge : ∀ r, pieceOf (G₁.ep (edgeOf r) false).1 = r ∧
      pieceOf (G₁.ep (edgeOf r) true).1 = r)
    (hexp : ∀ S : Finset (Fin D₀), S.Nonempty → 2 * S.card ≤ D₀ →
      (4 / 5 : ℝ) * (S.card : ℝ) ≤ ∑ m : Fin 16, ((S.filter (fun r => perms m r ∉ S)).card : ℝ)) :
    ∃ c : ℝ, ∑ a : SubVert G₁ D₀, (g a - c) ^ 2 ≤
      1000000 * ((Pm : ℝ) + 21) ^ 2 * ∑ x : SubHalf G₁ D₀, subT G₁ edgeOf perms g x := by
  have hJ := subJ_ge G₁ edgeOf perms g hinj
  have hSH : 0 ≤ ∑ h : G1Half G₁, subT G₁ edgeOf perms g (Sum.inl h) :=
    Finset.sum_nonneg (fun _ _ => subT_nonneg G₁ edgeOf perms g _)
  have hSCE : 0 ≤ ∑ r : Fin D₀, chainE G₁ edgeOf g r :=
    Finset.sum_nonneg (fun r _ => chainE_nonneg G₁ edgeOf g r)
  have hSM : 0 ≤ ∑ m : Fin 16, ∑ r : Fin D₀,
      subT G₁ edgeOf perms g (Sum.inr (r, ⟨2 * m.val, by omega⟩, ⟨2, by decide⟩)) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => subT_nonneg G₁ edgeOf perms g _))
  have hJ1 := subJ1_le G₁ edgeOf perms g hinj
  let ρ : Fin D₀ → ℝ := fun r => g (Sum.inr (r, ⟨0, by decide⟩))
  have hρseq : ∀ r, ρ r = chainSeq G₁ edgeOf g r 1 :=
    fun r => (chainSeq_inr G₁ edgeOf g r ⟨0, by decide⟩).symm
  have hrep : ∀ (m : Fin 16) (r : Fin D₀), (ρ r - ρ (perms m r)) ^ 2 ≤
      3 * (132 * chainE G₁ edgeOf g r +
        subT G₁ edgeOf perms g (Sum.inr (r, ⟨2 * m.val, by omega⟩, ⟨2, by decide⟩)) +
        132 * chainE G₁ edgeOf g (perms m r)) := by
    intro m r
    have hm := m.isLt
    have ha : (ρ r - g (Sum.inr (r, ⟨2 * m.val, by omega⟩))) ^ 2 ≤
        132 * chainE G₁ edgeOf g r := by
      rw [hρseq, ← chainSeq_inr G₁ edgeOf g r ⟨2 * m.val, by omega⟩]
      exact chainSeq_pair_le G₁ edgeOf g r 1 _ (by norm_num)
        (by change 2 * m.val + 1 ≤ 33; omega)
    have hc : (g (Sum.inr (perms m r, ⟨2 * m.val + 1, by omega⟩)) - ρ (perms m r)) ^ 2 ≤
        132 * chainE G₁ edgeOf g (perms m r) := by
      rw [hρseq, ← chainSeq_inr G₁ edgeOf g (perms m r) ⟨2 * m.val + 1, by omega⟩]
      exact chainSeq_pair_le G₁ edgeOf g _ _ 1 (by change 2 * m.val + 1 + 1 ≤ 33; omega)
        (by norm_num)
    rw [subT_match G₁ edgeOf perms g r m]
    nlinarith [sq_nonneg ((ρ r - g (Sum.inr (r, ⟨2 * m.val, by omega⟩))) -
        (g (Sum.inr (r, ⟨2 * m.val, by omega⟩)) -
          g (Sum.inr (perms m r, ⟨2 * m.val + 1, by omega⟩)))),
      sq_nonneg ((g (Sum.inr (r, ⟨2 * m.val, by omega⟩)) -
          g (Sum.inr (perms m r, ⟨2 * m.val + 1, by omega⟩))) -
        (g (Sum.inr (perms m r, ⟨2 * m.val + 1, by omega⟩)) - ρ (perms m r))),
      sq_nonneg ((ρ r - g (Sum.inr (r, ⟨2 * m.val, by omega⟩))) -
        (g (Sum.inr (perms m r, ⟨2 * m.val + 1, by omega⟩)) - ρ (perms m r)))]
  have hsumrep : ∑ m : Fin 16, ∑ r : Fin D₀, (ρ r - ρ (perms m r)) ^ 2 ≤
      12672 * ∑ r : Fin D₀, chainE G₁ edgeOf g r + 3 * ∑ m : Fin 16, ∑ r : Fin D₀,
        subT G₁ edgeOf perms g (Sum.inr (r, ⟨2 * m.val, by omega⟩, ⟨2, by decide⟩)) := by
    have h2 : ∀ m : Fin 16, ∑ r : Fin D₀, 3 * (132 * chainE G₁ edgeOf g r +
          subT G₁ edgeOf perms g (Sum.inr (r, ⟨2 * m.val, by omega⟩, ⟨2, by decide⟩)) +
          132 * chainE G₁ edgeOf g (perms m r)) =
        792 * ∑ r : Fin D₀, chainE G₁ edgeOf g r + 3 * ∑ r : Fin D₀,
          subT G₁ edgeOf perms g (Sum.inr (r, ⟨2 * m.val, by omega⟩, ⟨2, by decide⟩)) := by
      intro m
      have hperm : ∑ r : Fin D₀, chainE G₁ edgeOf g (perms m r) =
          ∑ r : Fin D₀, chainE G₁ edgeOf g r :=
        Equiv.sum_comp (perms m) (fun r => chainE G₁ edgeOf g r)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hperm]
      ring
    calc _ ≤ ∑ m : Fin 16, ∑ r : Fin D₀, 3 * (132 * chainE G₁ edgeOf g r +
          subT G₁ edgeOf perms g (Sum.inr (r, ⟨2 * m.val, by omega⟩, ⟨2, by decide⟩)) +
          132 * chainE G₁ edgeOf g (perms m r)) :=
        Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun r _ => hrep m r))
      _ = ∑ m : Fin 16, (792 * ∑ r : Fin D₀, chainE G₁ edgeOf g r + 3 * ∑ r : Fin D₀,
          subT G₁ edgeOf perms g (Sum.inr (r, ⟨2 * m.val, by omega⟩, ⟨2, by decide⟩))) :=
        Finset.sum_congr rfl (fun m _ => h2 m)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Finset.mul_sum, nsmul_eq_mul]
        push_cast
        ring
  have hcheeger := multigraph_cheeger_variance_bound D₀ hD0 perms hexp ρ
  dsimp only at hcheeger
  generalize hμ : (∑ r : Fin D₀, ρ r) / (D₀ : ℝ) = μ at hcheeger
  have hSRMnn : 0 ≤ ∑ r : Fin D₀, (ρ r - μ) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨μ, ?_⟩
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinl : ∑ w : Fin G₁.numVerts, (g (Sum.inl w) - μ) ^ 2 ≤
      3 * ((Pm : ℝ) * (3 * (Pm : ℝ)) * subJ1 G₁ g) +
        (Pm : ℝ) * (99 * ∑ r : Fin D₀, chainE G₁ edgeOf g r +
          3 * ∑ r : Fin D₀, (ρ r - μ) ^ 2) := by
    have hpt : ∀ w : Fin G₁.numVerts, (g (Sum.inl w) - μ) ^ 2 ≤
        3 * (g (Sum.inl w) - g (Sum.inl (G₁.ep (edgeOf (pieceOf w)) false).1)) ^ 2 +
          (99 * chainE G₁ edgeOf g (pieceOf w) + 3 * (ρ (pieceOf w) - μ) ^ 2) := by
      intro w
      have hv : (g (Sum.inl (G₁.ep (edgeOf (pieceOf w)) false).1) - ρ (pieceOf w)) ^ 2 ≤
          33 * chainE G₁ edgeOf g (pieceOf w) := by
        rw [hρseq, ← chainSeq_zero G₁ edgeOf g (pieceOf w)]
        exact chainSeq_dev_le G₁ edgeOf g _ 1 (by norm_num)
      nlinarith [sq_nonneg ((g (Sum.inl w) - g (Sum.inl (G₁.ep (edgeOf (pieceOf w)) false).1)) -
          (g (Sum.inl (G₁.ep (edgeOf (pieceOf w)) false).1) - ρ (pieceOf w))),
        sq_nonneg ((g (Sum.inl w) - g (Sum.inl (G₁.ep (edgeOf (pieceOf w)) false).1)) -
          (ρ (pieceOf w) - μ)),
        sq_nonneg ((g (Sum.inl (G₁.ep (edgeOf (pieceOf w)) false).1) - ρ (pieceOf w)) -
          (ρ (pieceOf w) - μ))]
    have hA := sub_piece_part G₁ edgeOf g pieceOf Pm hconn hcard hedge
    have hB := sub_fiber_weighted G₁ pieceOf Pm hcard
      (fun r => 99 * chainE G₁ edgeOf g r + 3 * (ρ r - μ) ^ 2)
      (fun r => add_nonneg (mul_nonneg (by norm_num) (chainE_nonneg G₁ edgeOf g r))
        (mul_nonneg (by norm_num) (sq_nonneg _)))
    have hBsum : ∑ r : Fin D₀, (99 * chainE G₁ edgeOf g r + 3 * (ρ r - μ) ^ 2) =
        99 * ∑ r : Fin D₀, chainE G₁ edgeOf g r + 3 * ∑ r : Fin D₀, (ρ r - μ) ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hBsum] at hB
    calc _ ≤ ∑ w : Fin G₁.numVerts,
          (3 * (g (Sum.inl w) - g (Sum.inl (G₁.ep (edgeOf (pieceOf w)) false).1)) ^ 2 +
          (99 * chainE G₁ edgeOf g (pieceOf w) + 3 * (ρ (pieceOf w) - μ) ^ 2)) :=
        Finset.sum_le_sum (fun w _ => hpt w)
      _ = 3 * ∑ w : Fin G₁.numVerts,
          (g (Sum.inl w) - g (Sum.inl (G₁.ep (edgeOf (pieceOf w)) false).1)) ^ 2 +
          ∑ w : Fin G₁.numVerts,
          (99 * chainE G₁ edgeOf g (pieceOf w) + 3 * (ρ (pieceOf w) - μ) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  have hinr : ∑ r : Fin D₀, ∑ j : Fin 32, (g (Sum.inr (r, j)) - μ) ^ 2 ≤
      8448 * ∑ r : Fin D₀, chainE G₁ edgeOf g r + 64 * ∑ r : Fin D₀, (ρ r - μ) ^ 2 := by
    have hpt : ∀ (r : Fin D₀) (j : Fin 32), (g (Sum.inr (r, j)) - μ) ^ 2 ≤
        264 * chainE G₁ edgeOf g r + 2 * (ρ r - μ) ^ 2 := by
      intro r j
      have h1 : (g (Sum.inr (r, j)) - ρ r) ^ 2 ≤ 132 * chainE G₁ edgeOf g r := by
        rw [hρseq, ← chainSeq_inr G₁ edgeOf g r j]
        exact chainSeq_pair_le G₁ edgeOf g r _ 1 (by have := j.isLt; omega) (by norm_num)
      nlinarith [sq_nonneg ((g (Sum.inr (r, j)) - ρ r) - (ρ r - μ))]
    calc _ ≤ ∑ r : Fin D₀, ∑ _j : Fin 32, (264 * chainE G₁ edgeOf g r + 2 * (ρ r - μ) ^ 2) :=
        Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun j _ => hpt r j))
      _ = 8448 * ∑ r : Fin D₀, chainE G₁ edgeOf g r + 64 * ∑ r : Fin D₀, (ρ r - μ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        push_cast
        ring
  have hPr : (0 : ℝ) ≤ Pm := Nat.cast_nonneg _
  have hSRM : ∑ r : Fin D₀, (ρ r - μ) ^ 2 ≤
      25 * (12672 * ∑ r : Fin D₀, chainE G₁ edgeOf g r + 3 * ∑ m : Fin 16, ∑ r : Fin D₀,
        subT G₁ edgeOf perms g (Sum.inr (r, ⟨2 * m.val, by omega⟩, ⟨2, by decide⟩))) := by
    linarith
  have hJ₂nn : 0 ≤ ∑ x : SubHalf G₁ D₀, subT G₁ edgeOf perms g x := by linarith
  have hJ1' : subJ1 G₁ g ≤ 33 * ∑ x : SubHalf G₁ D₀, subT G₁ edgeOf perms g x := by linarith
  have hX1 : (Pm : ℝ) * (3 * (Pm : ℝ)) * subJ1 G₁ g ≤
      (Pm : ℝ) * (3 * (Pm : ℝ)) * (33 * ∑ x : SubHalf G₁ D₀, subT G₁ edgeOf perms g x) :=
    mul_le_mul_of_nonneg_left hJ1' (by positivity)
  have hX2 : (Pm : ℝ) * (99 * ∑ r : Fin D₀, chainE G₁ edgeOf g r +
        3 * ∑ r : Fin D₀, (ρ r - μ) ^ 2) ≤
      (Pm : ℝ) * (950499 * ∑ x : SubHalf G₁ D₀, subT G₁ edgeOf perms g x) :=
    mul_le_mul_of_nonneg_left (by linarith) hPr
  have hpoly : 3 * ((Pm : ℝ) * (3 * (Pm : ℝ)) *
        (33 * ∑ x : SubHalf G₁ D₀, subT G₁ edgeOf perms g x)) +
      (Pm : ℝ) * (950499 * ∑ x : SubHalf G₁ D₀, subT G₁ edgeOf perms g x) +
      20283648 * ∑ x : SubHalf G₁ D₀, subT G₁ edgeOf perms g x ≤
      1000000 * ((Pm : ℝ) + 21) ^ 2 * ∑ x : SubHalf G₁ D₀, subT G₁ edgeOf perms g x := by
    nlinarith [mul_nonneg (mul_nonneg hPr hPr) hJ₂nn, mul_nonneg hPr hJ₂nn]
  linarith

end SubPoincare2


/-! ### Part 2D (cont.): Assembly — Edge-Site Poincaré for the Subdivided + Matched Graph -/

lemma CubicLeafGraph.two_mul_numEdges (G : CubicLeafGraph) :
    2 * G.numEdges = Fintype.card (Σ v : Fin G.numVerts, Fin (if G.isThree v then 3 else 1)) := by
  rw [← Fintype.card_congr G.epEquiv, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    mul_comm]

lemma CubicLeafGraph.ofInvolution_vertex_poincare {V : Type*} [Fintype V] [DecidableEq V]
    (isThree : V → Bool)
    (opp : (Σ v : V, Fin (if isThree v then 3 else 1)) →
      (Σ v : V, Fin (if isThree v then 3 else 1)))
    (hopp_inv : Function.Involutive opp)
    (hopp_ne : ∀ h, opp h ≠ h)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ h : Σ v : V, Fin (if isThree v then 3 else 1), h.1 ∈ S ∧ (opp h).1 ∉ S)
    (hthree : ∃ v : V, isThree v = true) (K : ℝ)
    (hV : ∀ g' : V → ℝ, ∃ c : ℝ, ∑ v, (g' v - c) ^ 2 ≤
      K * ∑ h : (Σ v : V, Fin (if isThree v then 3 else 1)), (g' h.1 - g' (opp h).1) ^ 2)
    (g : Fin (CubicLeafGraph.ofInvolution isThree opp hopp_inv hopp_ne hconn hthree).numVerts →
      ℝ) :
    ∃ c : ℝ, ∑ u, (g u - c) ^ 2 ≤
      (2 * K) * ∑ e, (g ((CubicLeafGraph.ofInvolution isThree opp hopp_inv hopp_ne hconn
        hthree).ep e false).1 - g ((CubicLeafGraph.ofInvolution isThree opp hopp_inv hopp_ne
        hconn hthree).ep e true).1) ^ 2 := by
  let g' : V → ℝ := fun v => g (Fintype.equivFin V v)
  obtain ⟨c, hc⟩ := hV g'
  refine ⟨c, ?_⟩
  have hE := CubicLeafGraph.ofInvolution_edge_sum isThree opp hopp_inv hopp_ne hconn hthree g
  have hU : ∑ u : Fin (Fintype.card V), (g u - c) ^ 2 = ∑ v, (g' v - c) ^ 2 :=
    ((Fintype.equivFin V).sum_comp (fun u => (g u - c) ^ 2)).symm
  change ∑ u : Fin (Fintype.card V), (g u - c) ^ 2 ≤ _
  rw [hU, mul_comm 2 K, mul_assoc, hE]
  exact hc

/-- Vertex Poincaré on the subdivided + matched graph `G₂`, in `G₂`'s own edge terms. -/
theorem subdivideMatchGraph_vertex_poincare (G₁ : CubicLeafGraph) {D₀ : ℕ}
    (edgeOf : Fin D₀ → Fin G₁.numEdges) (hinj : Function.Injective edgeOf)
    (perms : Fin 16 → Equiv.Perm (Fin D₀)) (hD0 : 1 ≤ D₀)
    (pieceOf : Fin G₁.numVerts → Fin D₀) (Pm : ℕ)
    (hconn : ∀ r, G₁.SubgraphConn (Finset.univ.filter (fun w => pieceOf w = r)))
    (hcard : ∀ r, (Finset.univ.filter (fun w => pieceOf w = r)).card ≤ Pm)
    (hedge : ∀ r, pieceOf (G₁.ep (edgeOf r) false).1 = r ∧
      pieceOf (G₁.ep (edgeOf r) true).1 = r)
    (hexp : ∀ S : Finset (Fin D₀), S.Nonempty → 2 * S.card ≤ D₀ →
      (4 / 5 : ℝ) * (S.card : ℝ) ≤ ∑ m : Fin 16, ((S.filter (fun r => perms m r ∉ S)).card : ℝ))
    (g : Fin (subdivideMatchGraph G₁ edgeOf hinj perms).numVerts → ℝ) :
    ∃ c : ℝ, ∑ u, (g u - c) ^ 2 ≤ (2 * (1000000 * ((Pm : ℝ) + 21) ^ 2)) *
      ∑ e, (g ((subdivideMatchGraph G₁ edgeOf hinj perms).ep e false).1 -
        g ((subdivideMatchGraph G₁ edgeOf hinj perms).ep e true).1) ^ 2 := by
  unfold subdivideMatchGraph at g ⊢
  refine CubicLeafGraph.ofInvolution_vertex_poincare _ _ _ _ _ _ _ (fun g' => ?_) g
  obtain ⟨c, hc⟩ := sub_vertex_poincare G₁ edgeOf perms g' hinj hD0 pieceOf Pm hconn hcard
    hedge hexp
  refine ⟨c, ?_⟩
  have hsum : ∑ x : SubHalf G₁ D₀, subT G₁ edgeOf perms g' x =
      ∑ h : (Σ v : SubVert G₁ D₀, Fin (if subIsThree G₁ D₀ v then 3 else 1)),
        (g' h.1 - g' (subHalfOpp G₁ edgeOf perms h).1) ^ 2 := by
    rw [← (subHalfEquiv G₁ D₀).sum_comp]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold subT subHalfOpp
    rw [Equiv.symm_apply_apply, subHalfEquiv_fst, subHalfEquiv_fst]
  rw [← hsum]
  exact hc

/-- Edge-site Poincaré inequality for the degree-4 walk `H = G₂.toDeg4Graph` on the subdivided +
matched graph (`walks.md` §2): `Var(f) ≤ C_* E_H(f)` with `C_* = 1/3 + 4·10⁶ (Pm + 21)²`. -/
theorem subdivideMatchGraph_edgeSite_poincare (G₁ : CubicLeafGraph) {D₀ : ℕ}
    (edgeOf : Fin D₀ → Fin G₁.numEdges) (hinj : Function.Injective edgeOf)
    (perms : Fin 16 → Equiv.Perm (Fin D₀)) (hD0 : 1 ≤ D₀)
    (pieceOf : Fin G₁.numVerts → Fin D₀) (Pm : ℕ)
    (hconn : ∀ r, G₁.SubgraphConn (Finset.univ.filter (fun w => pieceOf w = r)))
    (hcard : ∀ r, (Finset.univ.filter (fun w => pieceOf w = r)).card ≤ Pm)
    (hedge : ∀ r, pieceOf (G₁.ep (edgeOf r) false).1 = r ∧
      pieceOf (G₁.ep (edgeOf r) true).1 = r)
    (hexp : ∀ S : Finset (Fin D₀), S.Nonempty → 2 * S.card ≤ D₀ →
      (4 / 5 : ℝ) * (S.card : ℝ) ≤ ∑ m : Fin 16, ((S.filter (fun r => perms m r ∉ S)).card : ℝ))
    (f : Fin (subdivideMatchGraph G₁ edgeOf hinj perms).numEdges → ℝ) :
    ∃ c : ℝ, ∑ e, (f e - c) ^ 2 ≤ (1 / 3 + 2 * (2 * (1000000 * ((Pm : ℝ) + 21) ^ 2))) *
      ∑ e, ∑ e', (subdivideMatchGraph G₁ edgeOf hinj perms).toDeg4Graph.kernel e e' *
        (f e - f e') ^ 2 :=
  CubicLeafGraph.edgeSite_poincare _ _ (by positivity)
    (subdivideMatchGraph_vertex_poincare G₁ edgeOf hinj perms hD0 pieceOf Pm hconn hcard hedge
      hexp) f


lemma subdivideMatchGraph_numEdges (G₁ : CubicLeafGraph) {D₀ : ℕ}
    (edgeOf : Fin D₀ → Fin G₁.numEdges) (hinj : Function.Injective edgeOf)
    (perms : Fin 16 → Equiv.Perm (Fin D₀)) :
    (subdivideMatchGraph G₁ edgeOf hinj perms).numEdges = G₁.numEdges + 48 * D₀ := by
  have h2 := (subdivideMatchGraph G₁ edgeOf hinj perms).two_mul_numEdges
  have hG1 := G₁.two_mul_numEdges
  rw [Fintype.card_sigma] at h2 hG1
  simp only [Fintype.card_fin] at h2 hG1
  have hsum : ∑ u : Fin (subdivideMatchGraph G₁ edgeOf hinj perms).numVerts,
      (if (subdivideMatchGraph G₁ edgeOf hinj perms).isThree u then 3 else 1) =
      2 * G₁.numEdges + 96 * D₀ := by
    change ∑ u : Fin (Fintype.card (SubVert G₁ D₀)),
      (if subIsThree G₁ D₀ ((Fintype.equivFin (SubVert G₁ D₀)).symm u) then 3 else 1) = _
    rw [(Fintype.equivFin (SubVert G₁ D₀)).symm.sum_comp
      (fun a => if subIsThree G₁ D₀ a then 3 else 1)]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have e : (∑ x : Fin G₁.numVerts, if subIsThree G₁ D₀ (Sum.inl x) then 3 else 1) =
        2 * G₁.numEdges := hG1.symm
    rw [e]
    simp only [subIsThree, Sum.elim_inr, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  omega

/-- `walks.md` §2 output: from any connected `CubicLeafGraph` `G₁` with `2 ≤ A ≤ #V(G₁)`,
partition into connected pieces of sizes in `[A, 3A]`, subdivide one inner edge per piece into a
`32`-vertex chain, and wire `16` balancing matchings. The resulting edge-site walk
`H = G₂.toDeg4Graph` satisfies `Var(f) ≤ C_* E_H(f)` with `C_* = 1/3 + 4·10⁶ (3A + 21)²`. -/
theorem walks_s2_subdivided_poincare (G₁ : CubicLeafGraph) (A : ℕ) (hA : 2 ≤ A)
    (hAG : A ≤ G₁.numVerts) :
    ∃ (D₀ : ℕ) (edgeOf : Fin D₀ → Fin G₁.numEdges) (hinj : Function.Injective edgeOf)
      (perms : Fin 16 → Equiv.Perm (Fin D₀)),
      1 ≤ D₀ ∧ D₀ * A ≤ G₁.numVerts ∧
      (subdivideMatchGraph G₁ edgeOf hinj perms).numEdges = G₁.numEdges + 48 * D₀ ∧
      ∀ f : Fin (subdivideMatchGraph G₁ edgeOf hinj perms).numEdges → ℝ, ∃ c : ℝ,
        ∑ e, (f e - c) ^ 2 ≤ (1 / 3 + 2 * (2 * (1000000 * (((3 * A : ℕ) : ℝ) + 21) ^ 2))) *
          ∑ e, ∑ e', (subdivideMatchGraph G₁ edgeOf hinj perms).toDeg4Graph.kernel e e' *
            (f e - f e') ^ 2 := by
  classical
  obtain ⟨pieces, hdisj, hcover, hprop⟩ := cubicLeafGraph_tree_partition G₁ A hA hAG
  let D₀ := pieces.card
  let eP : pieces ≃ Fin D₀ := pieces.equivFin
  have hex : ∀ w : Fin G₁.numVerts, ∃ P ∈ pieces, w ∈ P := by
    intro w
    have hw : w ∈ pieces.biUnion id := by rw [hcover]; exact Finset.mem_univ _
    obtain ⟨P, hP, hwP⟩ := Finset.mem_biUnion.mp hw
    exact ⟨P, hP, hwP⟩
  let pc : Fin G₁.numVerts → pieces := fun w =>
    ⟨Classical.choose (hex w), (Classical.choose_spec (hex w)).1⟩
  have hmemP : ∀ w, w ∈ (pc w).1 := fun w => (Classical.choose_spec (hex w)).2
  have huniq : ∀ (w : Fin G₁.numVerts) (P : pieces), w ∈ P.1 → pc w = P := by
    intro w P hwP
    by_contra hne
    have hne' : (pc w).1 ≠ P.1 := fun h => hne (Subtype.ext h)
    have hD := hdisj (pc w).2 P.2 hne'
    exact Finset.disjoint_left.mp hD (hmemP w) hwP
  let pieceOf : Fin G₁.numVerts → Fin D₀ := fun w => eP (pc w)
  have hfilt : ∀ r : Fin D₀, Finset.univ.filter (fun w => pieceOf w = r) = (eP.symm r).1 := by
    intro r
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have : pc w = eP.symm r := by rw [← h]; exact (eP.symm_apply_apply _).symm
      rw [← this]
      exact hmemP w
    · intro h
      change eP (pc w) = r
      rw [huniq w (eP.symm r) h, Equiv.apply_symm_apply]
  have hconn : ∀ r, G₁.SubgraphConn (Finset.univ.filter (fun w => pieceOf w = r)) := by
    intro r
    rw [hfilt r]
    exact (hprop _ (eP.symm r).2).1
  have hcard : ∀ r, (Finset.univ.filter (fun w => pieceOf w = r)).card ≤ 3 * A := by
    intro r
    rw [hfilt r]
    exact (hprop _ (eP.symm r).2).2.2
  have hinner : ∀ r : Fin D₀, ∃ e : Fin G₁.numEdges,
      (G₁.ep e false).1 ∈ (eP.symm r).1 ∧ (G₁.ep e true).1 ∈ (eP.symm r).1 := by
    intro r
    have h := hprop _ (eP.symm r).2
    exact G₁.subgraphConn_has_internal_edge _ h.1 (le_trans hA h.2.1)
  let edgeOf : Fin D₀ → Fin G₁.numEdges := fun r => Classical.choose (hinner r)
  have hedge : ∀ r, pieceOf (G₁.ep (edgeOf r) false).1 = r ∧
      pieceOf (G₁.ep (edgeOf r) true).1 = r := by
    intro r
    have h := Classical.choose_spec (hinner r)
    refine ⟨?_, ?_⟩
    · change eP (pc _) = r
      rw [huniq _ (eP.symm r) h.1, Equiv.apply_symm_apply]
    · change eP (pc _) = r
      rw [huniq _ (eP.symm r) h.2, Equiv.apply_symm_apply]
  have hinj : Function.Injective edgeOf := by
    intro r r' h
    have h1 := (hedge r).1
    have h2 := (hedge r').1
    rw [h] at h1
    exact h1.symm.trans h2
  have hD0 : 1 ≤ D₀ := by
    obtain ⟨P, hP, _⟩ := hex ⟨0, by omega⟩
    exact Finset.card_pos.mpr ⟨P, hP⟩
  have hDA : D₀ * A ≤ G₁.numVerts := by
    have hc := Finset.card_biUnion hdisj
    rw [hcover, Finset.card_univ, Fintype.card_fin] at hc
    have hle := Finset.card_nsmul_le_sum pieces (fun P => (id P).card) A
      (fun P hP => (hprop P hP).2.1)
    rw [smul_eq_mul] at hle
    change pieces.card * A ≤ _
    omega
  obtain ⟨perms, hexp⟩ := balancing_expander_exists D₀ hD0
  refine ⟨D₀, edgeOf, hinj, perms, hD0, hDA,
    subdivideMatchGraph_numEdges G₁ edgeOf hinj perms, fun f => ?_⟩
  exact subdivideMatchGraph_edgeSite_poincare G₁ edgeOf hinj perms hD0 pieceOf (3 * A) hconn
    hcard hedge (fun S hS h2 => hexp S hS h2) f


lemma CubicLeafGraph.two_mul_numEdges_le (G : CubicLeafGraph) :
    2 * G.numEdges ≤ 3 * G.numVerts := by
  rw [G.two_mul_numEdges, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc ∑ v : Fin G.numVerts, (if G.isThree v then 3 else 1)
      ≤ ∑ _v : Fin G.numVerts, 3 := Finset.sum_le_sum (fun v _ => by split_ifs <;> omega)
    _ = 3 * G.numVerts := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Edge-site count bound (`walks.md` (12)): `2 A M ≤ (3 A + 96) V₁` for the subdivided + matched
graph built from `G₁` with `D₀ A ≤ V₁` pieces (`M = E₁ + 48 D₀`, `2 E₁ ≤ 3 V₁`). -/
lemma walks_s2_edge_count (G₁ : CubicLeafGraph) (A M D₀ : ℕ) (hM : M = G₁.numEdges + 48 * D₀)
    (hDA : D₀ * A ≤ G₁.numVerts) : 2 * A * M ≤ (3 * A + 96) * G₁.numVerts := by
  have h1 := G₁.two_mul_numEdges_le
  have h2 : A * (2 * G₁.numEdges) ≤ A * (3 * G₁.numVerts) := Nat.mul_le_mul_left A h1
  have h3 : 96 * (D₀ * A) ≤ 96 * G₁.numVerts := Nat.mul_le_mul_left 96 hDA
  subst hM
  nlinarith [h2, h3]

end Superlinear.WalksBridge
