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

public import Compression.Defs

/-!
# C3: Bitonic Sorting Network, Diagonalization Masks, and Contraction Parity

Proofs of the six `C3` specifications of `Challenge.lean`:

* monotone functoriality and the `0`-`1` principle for `bitonicSort`;
* the Boolean half-cleaner split of a cyclic interval;
* end-to-end correctness (sortedness and permutation) of `bitonicSort`;
* the `2L - 1` diagonalization `XOR` masks;
* the diagonalization exponent schedule;
* the contraction partition identity and the final `F_2` parity contradiction.

The sortedness proof models the network on `ℕ`-indexed Boolean sequences (`layerN`, `mergeN`,
`prefixN`) and tracks a cyclic-interval / block-order invariant through every merge layer.
-/

@[expose] public section

namespace Compression

/-! ### Monotone functoriality -/

theorem bitonicLayer_comp {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : Monotone f) {k : ℕ} (sb tb : ℕ) (h : tb < k) (v : Fin (2 ^ k) → α) :
    bitonicLayer sb tb h (f ∘ v) = f ∘ bitonicLayer sb tb h v := by
  funext r
  simp only [bitonicLayer, Function.comp_apply]
  split_ifs <;> simp [hf.map_min, hf.map_max]

theorem bitonicMerge_comp {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : Monotone f) {k : ℕ} (sb : ℕ) (hs : sb < k) :
    ∀ (j : ℕ) (hj : j ≤ sb) (v : Fin (2 ^ k) → α),
      bitonicMerge sb hs j hj (f ∘ v) = f ∘ bitonicMerge sb hs j hj v
  | 0, hj, v => by
    simp only [bitonicMerge]
    exact bitonicLayer_comp hf _ _ _ v
  | j + 1, hj, v => by
    simp only [bitonicMerge]
    rw [bitonicLayer_comp hf]
    exact bitonicMerge_comp hf sb hs j _ _

theorem bitonicSortPrefix_comp {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : Monotone f) {k : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ k) (v : Fin (2 ^ k) → α),
      bitonicSortPrefix m hm (f ∘ v) = f ∘ bitonicSortPrefix m hm v
  | 0, _, _ => rfl
  | m + 1, hm, v => by
    simp only [bitonicSortPrefix]
    rw [bitonicSortPrefix_comp hf m _ v]
    exact bitonicMerge_comp hf _ _ _ _ _

theorem bitonicSort_comp {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : Monotone f) {k : ℕ} (v : Fin (2 ^ k) → α) :
    bitonicSort (f ∘ v) = f ∘ bitonicSort v :=
  bitonicSortPrefix_comp hf k le_rfl v

theorem bitonicSort_zero_one_aux {k : ℕ} (hB : ∀ b : Fin (2 ^ k) → Bool, Monotone (bitonicSort b))
    {α : Type*} [LinearOrder α] (v : Fin (2 ^ k) → α) : Monotone (bitonicSort v) := by
  intro i j hij
  by_contra hlt
  let f : α → Bool := fun x => decide (bitonicSort v i ≤ x)
  have hf : Monotone f := by
    intro x y hxy
    by_cases hcx : bitonicSort v i ≤ x
    · have hcy : bitonicSort v i ≤ y := le_trans hcx hxy
      simp [f, hcx, hcy]
    · simp [f, hcx]
  have h1 := hB (f ∘ v) hij
  rw [bitonicSort_comp hf v] at h1
  simp only [Function.comp_apply, f, le_refl, decide_true, hlt, decide_false] at h1
  exact absurd h1 (by decide)

/-- Monotone functoriality and the `0`-`1` principle for `bitonicSort` (`proof.md §Diag 2 §R`). -/
theorem bitonic_zero_one_principle {k : ℕ} :
    (∀ {α β : Type*} [LinearOrder α] [LinearOrder β] (f : α → β), Monotone f →
      ∀ v : Fin (2 ^ k) → α, bitonicSort (f ∘ v) = f ∘ bitonicSort v) ∧
    ((∀ b : Fin (2 ^ k) → Bool, Monotone (bitonicSort b)) →
      ∀ {α : Type*} [LinearOrder α] (v : Fin (2 ^ k) → α), Monotone (bitonicSort v)) := by
  refine ⟨fun f hf v => bitonicSort_comp hf v, fun hB => ?_⟩
  intro α _ v
  exact bitonicSort_zero_one_aux hB v

/-! ### Half-cleaner split -/

theorem mod_two_mul_pair (m i s : ℕ) (hm : 0 < m) :
    ((i + s) % (2 * m) = (i + s) % m ∧ (i + m + s) % (2 * m) = (i + s) % m + m) ∨
    ((i + s) % (2 * m) = (i + s) % m + m ∧ (i + m + s) % (2 * m) = (i + s) % m) := by
  have h1 := Nat.div_add_mod (i + s) (2 * m)
  have h2 := Nat.mod_lt (i + s) (show 0 < 2 * m by omega)
  set q := (i + s) / (2 * m)
  set y := (i + s) % (2 * m)
  have key : ∀ a n Q r : ℕ, a = n * Q + r → r < n → a % n = r := by
    intro a n Q r ha hr
    rw [ha, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  by_cases hy : y < m
  · left
    have hx : (i + s) % m = y := key _ _ (2 * q) _ (by linarith) hy
    refine ⟨hx.symm, ?_⟩
    rw [hx]
    exact key _ _ q _ (by linarith) (by omega)
  · right
    obtain ⟨z, hz⟩ : ∃ z, y = m + z := ⟨y - m, by omega⟩
    have hx : (i + s) % m = z := key _ _ (2 * q + 1) _ (by rw [hz] at h1; linarith) (by omega)
    refine ⟨by omega, ?_⟩
    rw [hx]
    exact key _ _ (q + 1) _ (by rw [hz] at h1; linarith) (by omega)

theorem bool_min_eq_true (a b : Bool) : min a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem bool_max_eq_true (a b : Bool) : max a b = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

theorem half_lt_lo {m : ℕ} (i : Fin m) : i.val < 2 * m := by omega

theorem half_lt_hi {m : ℕ} (i : Fin m) : i.val + m < 2 * m := by omega

/-- Auxiliary form of `bitonic_half_clean_split` (keeps the public statement's auxiliary proof
constants identical to the specification). -/
theorem bitonic_half_clean_split_aux {m : ℕ} (hm : 1 ≤ m) (b : Fin (2 * m) → Bool)
    (hb : IsCyclicInterval b) :
    let L : Fin m → Bool := fun i => min (b ⟨i.val, half_lt_lo i⟩) (b ⟨i.val + m, half_lt_hi i⟩)
    let U : Fin m → Bool := fun i => max (b ⟨i.val, half_lt_lo i⟩) (b ⟨i.val + m, half_lt_hi i⟩)
    IsCyclicInterval L ∧ IsCyclicInterval U ∧ (∀ i j : Fin m, L i ≤ U j) ∧
      ((∀ i : Fin m, L i = false) ∨ (∀ i : Fin m, U i = true)) := by
  intro L U
  obtain ⟨s, w, hw, hs⟩ := hb
  have hpair : ∀ i : Fin m,
      (b ⟨i.val, half_lt_lo i⟩ = true ↔ (i.val + s) % (2 * m) < w) ∧
      (b ⟨i.val + m, half_lt_hi i⟩ = true ↔ (i.val + m + s) % (2 * m) < w) :=
    fun i => ⟨hs ⟨i.val, half_lt_lo i⟩, hs ⟨i.val + m, half_lt_hi i⟩⟩
  have hmod : ∀ i : Fin m, (i.val + s) % m < m := fun i => Nat.mod_lt _ (by omega)
  have hclean : (∀ i : Fin m, L i = false) ∨ (∀ i : Fin m, U i = true) := by
    by_cases hwm : w ≤ m
    · left
      intro i
      rw [Bool.eq_false_iff]
      intro hL
      simp only [L, bool_min_eq_true, (hpair i).1, (hpair i).2] at hL
      rcases mod_two_mul_pair m i.val s (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · right
      intro i
      simp only [U, bool_max_eq_true, (hpair i).1, (hpair i).2]
      have := hmod i
      rcases mod_two_mul_pair m i.val s (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hLU : ∀ i j : Fin m, L i ≤ U j := by
    intro i j
    rcases hclean with h | h
    · rw [h i]; exact Bool.false_le _
    · rw [h j]; exact Bool.le_true _
  by_cases hwm : w ≤ m
  · refine ⟨⟨0, 0, Nat.zero_le _, fun i => ?_⟩, ⟨s, w, hwm, fun i => ?_⟩, hLU, hclean⟩
    · simp only [L, bool_min_eq_true, (hpair i).1, (hpair i).2]
      rcases mod_two_mul_pair m i.val s (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · simp only [U, bool_max_eq_true, (hpair i).1, (hpair i).2]
      rcases mod_two_mul_pair m i.val s (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · refine ⟨⟨s, w - m, by omega, fun i => ?_⟩, ⟨0, m, le_rfl, fun i => ?_⟩, hLU, hclean⟩
    · simp only [L, bool_min_eq_true, (hpair i).1, (hpair i).2]
      have := hmod i
      rcases mod_two_mul_pair m i.val s (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · simp only [U, bool_max_eq_true, (hpair i).1, (hpair i).2, Nat.add_zero]
      have := Nat.mod_lt i.val (show 0 < m by omega)
      have := hmod i
      rcases mod_two_mul_pair m i.val s (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Half-cleaner step on a Boolean cyclic interval produces two cyclic intervals, with the lower
all-`false` or the upper all-`true` (`proof.md §Diag 2 §R`). -/
theorem bitonic_half_clean_split {m : ℕ} (hm : 1 ≤ m) (b : Fin (2 * m) → Bool)
    (hb : IsCyclicInterval b) :
    let L : Fin m → Bool := fun i =>
      min (b ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left m Nat.zero_lt_two)⟩)
        (b ⟨i.val + m, Nat.two_mul m ▸ Nat.add_lt_add_right i.isLt m⟩)
    let U : Fin m → Bool := fun i =>
      max (b ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left m Nat.zero_lt_two)⟩)
        (b ⟨i.val + m, Nat.two_mul m ▸ Nat.add_lt_add_right i.isLt m⟩)
    IsCyclicInterval L ∧ IsCyclicInterval U ∧ (∀ i j : Fin m, L i ≤ U j) ∧
      ((∀ i : Fin m, L i = false) ∨ (∀ i : Fin m, U i = true)) :=
  bitonic_half_clean_split_aux hm b hb

/-! ### Permutation property -/

theorem bitonicLayer_perm {α : Type*} [LinearOrder α] {k : ℕ} (sb tb : ℕ) (h : tb < k)
    (hts : tb ≤ sb) (v : Fin (2 ^ k) → α) :
    ∃ σ : Equiv.Perm (Fin (2 ^ k)), bitonicLayer sb tb h v = v ∘ σ := by
  let M : Fin (2 ^ k) → Fin (2 ^ k) := fun r =>
    ⟨r.val ^^^ 2 ^ tb, Nat.xor_lt_two_pow r.isLt (Nat.pow_lt_pow_right (by omega) h)⟩
  have hMM : ∀ r, M (M r) = r := by
    intro r
    apply Fin.ext
    simp [M, Nat.xor_assoc]
  let lo : Fin (2 ^ k) → Bool := fun r =>
    ((!r.val.testBit tb) == (!r.val.testBit (sb + 1)))
  have hlo : ∀ r, lo (M r) = !lo r := by
    intro r
    have hne : tb ≠ sb + 1 := by omega
    simp only [lo, M, Nat.testBit_xor, Nat.testBit_two_pow_self, Nat.testBit_two_pow_of_ne hne]
    generalize r.val.testBit tb = a
    generalize r.val.testBit (sb + 1) = c
    revert a c
    decide
  let p : Fin (2 ^ k) → Fin (2 ^ k) := fun r => if lo r then r else M r
  have hp : ∀ r, p (M r) = p r := by
    intro r
    cases hr : lo r
    · have hr' : lo (M r) = true := by rw [hlo, hr]; rfl
      simp [p, hr, hr']
    · have hr' : lo (M r) = false := by rw [hlo, hr]; rfl
      simp [p, hr, hr', hMM]
  let σf : Fin (2 ^ k) → Fin (2 ^ k) := fun r => if v (M (p r)) < v (p r) then M r else r
  have hinv : Function.Involutive σf := by
    intro r
    by_cases hs : v (M (p r)) < v (p r)
    · simp [σf, hs, hp, hMM]
    · simp [σf, hs]
  refine ⟨hinv.toPerm σf, ?_⟩
  funext r
  rw [Function.comp_apply, Function.Involutive.coe_toPerm]
  change (if lo r then min (v r) (v (M r)) else max (v r) (v (M r))) =
    v (if v (M (p r)) < v (p r) then M r else r)
  cases hr : lo r
  · have hpr : p r = M r := by simp [p, hr]
    rw [if_neg (by simp), hpr, hMM]
    by_cases hs : v r < v (M r)
    · rw [if_pos hs, max_eq_right hs.le]
    · rw [if_neg hs, max_eq_left (not_lt.mp hs)]
  · have hpr : p r = r := by simp [p, hr]
    rw [if_pos rfl, hpr]
    by_cases hs : v (M r) < v r
    · rw [if_pos hs, min_eq_right hs.le]
    · rw [if_neg hs, min_eq_left (not_lt.mp hs)]

theorem bitonicMerge_perm {α : Type*} [LinearOrder α] {k : ℕ} (sb : ℕ) (hs : sb < k) :
    ∀ (j : ℕ) (hj : j ≤ sb) (v : Fin (2 ^ k) → α),
      ∃ σ : Equiv.Perm (Fin (2 ^ k)), bitonicMerge sb hs j hj v = v ∘ σ
  | 0, hj, v => by
    simp only [bitonicMerge]
    exact bitonicLayer_perm _ _ _ (Nat.zero_le _) v
  | j + 1, hj, v => by
    simp only [bitonicMerge]
    obtain ⟨σ₁, h₁⟩ := bitonicLayer_perm sb (j + 1) (Nat.lt_of_le_of_lt hj hs) hj v
    obtain ⟨σ₂, h₂⟩ := bitonicMerge_perm sb hs j (Nat.le_of_lt hj)
      (bitonicLayer sb (j + 1) (Nat.lt_of_le_of_lt hj hs) v)
    refine ⟨σ₂.trans σ₁, ?_⟩
    rw [h₂, h₁]
    rfl

theorem bitonicSortPrefix_perm {α : Type*} [LinearOrder α] {k : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ k) (v : Fin (2 ^ k) → α),
      ∃ σ : Equiv.Perm (Fin (2 ^ k)), bitonicSortPrefix m hm v = v ∘ σ
  | 0, _, _ => ⟨Equiv.refl _, rfl⟩
  | m + 1, hm, v => by
    simp only [bitonicSortPrefix]
    obtain ⟨σ₁, h₁⟩ := bitonicSortPrefix_perm m (Nat.le_of_lt hm) v
    obtain ⟨σ₂, h₂⟩ := bitonicMerge_perm m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm) m le_rfl
      (bitonicSortPrefix m (Nat.le_of_lt hm) v)
    refine ⟨σ₂.trans σ₁, ?_⟩
    rw [h₂, h₁]
    rfl

/-! ### `ℕ`-indexed Boolean model of the network -/

/-- `ℕ`-indexed model of one compare-exchange layer on Boolean sequences. -/
def layerN (m j : ℕ) (X : ℕ → Bool) : ℕ → Bool := fun r =>
  if ((!r.testBit j) == (!r.testBit (m + 1))) then min (X r) (X (r ^^^ 2 ^ j))
  else max (X r) (X (r ^^^ 2 ^ j))

/-- `ℕ`-indexed model of `bitonicMerge`. -/
def mergeN (m : ℕ) : ℕ → (ℕ → Bool) → (ℕ → Bool)
  | 0, X => layerN m 0 X
  | j + 1, X => mergeN m j (layerN m (j + 1) X)

/-- `ℕ`-indexed model of `bitonicSortPrefix`. -/
def prefixN : ℕ → (ℕ → Bool) → (ℕ → Bool)
  | 0, X => X
  | m + 1, X => mergeN m m (prefixN m X)

theorem layerN_rep {k : ℕ} (m j : ℕ) (h : j < k) (x : Fin (2 ^ k) → Bool) (X : ℕ → Bool)
    (hx : ∀ n (hn : n < 2 ^ k), x ⟨n, hn⟩ = X n) :
    ∀ n (hn : n < 2 ^ k), bitonicLayer m j h x ⟨n, hn⟩ = layerN m j X n := by
  intro n hn
  simp only [bitonicLayer, layerN, hx]

theorem mergeN_rep {k : ℕ} (m : ℕ) (hs : m < k) :
    ∀ (j : ℕ) (hj : j ≤ m) (x : Fin (2 ^ k) → Bool) (X : ℕ → Bool),
      (∀ n (hn : n < 2 ^ k), x ⟨n, hn⟩ = X n) →
      ∀ n (hn : n < 2 ^ k), bitonicMerge m hs j hj x ⟨n, hn⟩ = mergeN m j X n
  | 0, hj, x, X, hx => by
    simp only [bitonicMerge, mergeN]
    exact layerN_rep m 0 _ x X hx
  | j + 1, hj, x, X, hx => by
    simp only [bitonicMerge, mergeN]
    exact mergeN_rep m hs j _ _ _ (layerN_rep m (j + 1) _ x X hx)

theorem prefixN_rep {k : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ k) (x : Fin (2 ^ k) → Bool) (X : ℕ → Bool),
      (∀ n (hn : n < 2 ^ k), x ⟨n, hn⟩ = X n) →
      ∀ n (hn : n < 2 ^ k), bitonicSortPrefix m hm x ⟨n, hn⟩ = prefixN m X n
  | 0, _, _, _, hx => hx
  | m + 1, hm, x, X, hx => by
    simp only [bitonicSortPrefix, prefixN]
    exact mergeN_rep m _ m le_rfl _ _ (prefixN_rep m _ x X hx)

/-- Direction-aware order: ascending when `d = false`, descending when `d = true`. -/
def DLe (d a b : Bool) : Prop := if d = true then b ≤ a else a ≤ b

theorem dle_refl (d a : Bool) : DLe d a a := by
  cases d <;> simp [DLe]

/-- Every `2^m`-block is sorted in its direction (bit `m` of the index). -/
def SortedN (m : ℕ) (X : ℕ → Bool) : Prop :=
  ∀ r r', r / 2 ^ m = r' / 2 ^ m → r ≤ r' → DLe (r.testBit m) (X r) (X r')

/-- `g` restricted to `[0, n)` has its `true` entries on one cyclic interval. -/
def CycOn (g : ℕ → Bool) (n : ℕ) : Prop :=
  ∃ s w, w ≤ n ∧ ∀ t < n, g t = true ↔ (t + s) % n < w

/-- Every `2^i`-block is a cyclic interval. -/
def CycN (i : ℕ) (X : ℕ → Bool) : Prop :=
  ∀ β, CycOn (fun t => X (2 ^ i * β + t)) (2 ^ i)

/-- Order between distinct `2^i`-subblocks of the same `2^(m+1)`-block. -/
def OrdN (m i : ℕ) (X : ℕ → Bool) : Prop :=
  ∀ r r', r / 2 ^ (m + 1) = r' / 2 ^ (m + 1) → r / 2 ^ i < r' / 2 ^ i →
    DLe (r.testBit (m + 1)) (X r) (X r')

theorem cycOn_congr {g g' : ℕ → Bool} {n : ℕ} (h : ∀ t < n, g t = g' t) (hg : CycOn g n) :
    CycOn g' n := by
  obtain ⟨s, w, hw, hs⟩ := hg
  exact ⟨s, w, hw, fun t ht => by rw [← h t ht]; exact hs t ht⟩

theorem sortedN_zero (X : ℕ → Bool) : SortedN 0 X := by
  intro r r' h _
  simp only [pow_zero, Nat.div_one] at h
  subst h
  exact dle_refl _ _

/-! #### Index arithmetic for `r = 2^j * (2 * β + h) + u` -/

theorem decomp (r j : ℕ) : ∃ β h u, h < 2 ∧ u < 2 ^ j ∧ r = 2 ^ j * (2 * β + h) + u := by
  refine ⟨r / 2 ^ j / 2, r / 2 ^ j % 2, r % 2 ^ j, Nat.mod_lt _ (by omega),
    Nat.mod_lt _ (Nat.two_pow_pos j), ?_⟩
  rw [Nat.div_add_mod (r / 2 ^ j) 2, Nat.div_add_mod]

theorem idx_div (j β h u : ℕ) (hu : u < 2 ^ j) :
    (2 ^ j * (2 * β + h) + u) / 2 ^ j = 2 * β + h := by
  rw [Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt hu, Nat.add_zero]

theorem idx_div_succ (j β h u : ℕ) (hh : h < 2) (hu : u < 2 ^ j) :
    (2 ^ j * (2 * β + h) + u) / 2 ^ (j + 1) = β := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, idx_div j β h u hu]
  omega

theorem idx_div_high (m j β h u : ℕ) (hjm : j ≤ m) (hh : h < 2) (hu : u < 2 ^ j) :
    (2 ^ j * (2 * β + h) + u) / 2 ^ (m + 1) = β / 2 ^ (m - j) := by
  have : 2 ^ (m + 1) = 2 ^ (j + 1) * 2 ^ (m - j) := by
    rw [← pow_add]; congr 1; omega
  rw [this, ← Nat.div_div_eq_div_mul, idx_div_succ j β h u hh hu]

theorem idx_testBit_low (j β h u : ℕ) (hh : h < 2) (hu : u < 2 ^ j) :
    (2 ^ j * (2 * β + h) + u).testBit j = decide (h = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, idx_div j β h u hu, decide_eq_decide]
  omega

theorem idx_testBit_high (m j β h u : ℕ) (hjm : j ≤ m) (hh : h < 2) (hu : u < 2 ^ j) :
    (2 ^ j * (2 * β + h) + u).testBit (m + 1) = decide (β / 2 ^ (m - j) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, idx_div_high m j β h u hjm hh hu]

theorem idx_xor (j β h u : ℕ) (hh : h < 2) (hu : u < 2 ^ j) :
    (2 ^ j * (2 * β + h) + u) ^^^ 2 ^ j = 2 ^ j * (2 * β + (1 - h)) + u := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hu, Nat.testBit_two_pow_mul_add _ hu,
    Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · simp [hij, Nat.ne_of_gt hij]
  · have ha : (2 * β + h) % 2 = h := by omega
    have hb : (2 * β + (1 - h)) % 2 = 1 - h := by omega
    simp only [lt_irrefl, if_false, Nat.sub_self, Nat.testBit_zero, ha, hb]
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> simp
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + d + 1 := ⟨i - j - 1, by omega⟩
    have hn : ¬ (j + d + 1 < j) := by omega
    have e : j + d + 1 - j = d + 1 := by omega
    have e1 : (2 * β + h) / 2 = β := by omega
    have e2 : (2 * β + (1 - h)) / 2 = β := by omega
    simp only [hn, if_false, e, Nat.testBit_add_one, e1, e2]
    simp [show j ≠ j + d + 1 by omega]

theorem layerN_choice (m j : ℕ) (X : ℕ → Bool) (r : ℕ) :
    layerN m j X r = X r ∨ layerN m j X r = X (r ^^^ 2 ^ j) := by
  simp only [layerN]
  split_ifs
  · exact min_choice _ _
  · exact max_choice _ _

theorem layerN_choice' (m j β h u : ℕ) (hh : h < 2) (hu : u < 2 ^ j) (X : ℕ → Bool) :
    ∃ h₁, h₁ < 2 ∧ layerN m j X (2 ^ j * (2 * β + h) + u) = X (2 ^ j * (2 * β + h₁) + u) := by
  rcases layerN_choice m j X (2 ^ j * (2 * β + h) + u) with e | e
  · exact ⟨h, hh, e⟩
  · exact ⟨1 - h, by omega, by rw [e, idx_xor j β h u hh hu]⟩

/-- Lower output of the half-cleaner on block `β` at stride `2^j`. -/
def lowV (X : ℕ → Bool) (j β u : ℕ) : Bool :=
  min (X (2 ^ j * (2 * β + 0) + u)) (X (2 ^ j * (2 * β + 1) + u))

/-- Upper output of the half-cleaner on block `β` at stride `2^j`. -/
def highV (X : ℕ → Bool) (j β u : ℕ) : Bool :=
  max (X (2 ^ j * (2 * β + 0) + u)) (X (2 ^ j * (2 * β + 1) + u))

theorem layerN_val (m j β h u : ℕ) (hjm : j ≤ m) (hh : h < 2) (hu : u < 2 ^ j)
    (X : ℕ → Bool) :
    layerN m j X (2 ^ j * (2 * β + h) + u) =
      if (decide (h = 1) == decide (β / 2 ^ (m - j) % 2 = 1)) then lowV X j β u
      else highV X j β u := by
  simp only [layerN, idx_testBit_low j β h u hh hu, idx_testBit_high m j β h u hjm hh hu,
    idx_xor j β h u hh hu, lowV, highV]
  generalize decide (β / 2 ^ (m - j) % 2 = 1) = d
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> cases d <;> simp [min_comm, max_comm]

/-! #### Invariant propagation -/

theorem cycOn_of_isCyclicInterval {n : ℕ} (g : Fin n → Bool) (G : ℕ → Bool)
    (hG : ∀ t (ht : t < n), G t = g ⟨t, ht⟩) (hg : IsCyclicInterval g) : CycOn G n := by
  obtain ⟨s, w, hw, hs⟩ := hg
  exact ⟨s, w, hw, fun t ht => by rw [hG t ht]; exact hs ⟨t, ht⟩⟩

theorem block_facts (j β : ℕ) (X : ℕ → Bool)
    (hc : CycOn (fun t => X (2 ^ (j + 1) * β + t)) (2 ^ (j + 1))) :
    CycOn (lowV X j β) (2 ^ j) ∧ CycOn (highV X j β) (2 ^ j) ∧
      ∀ u u', u < 2 ^ j → u' < 2 ^ j → lowV X j β u ≤ highV X j β u' := by
  have e : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have e2 : 2 ^ (j + 1) * β = 2 ^ j * (2 * β + 0) := by ring
  obtain ⟨s, w, hw, hs⟩ := hc
  let b : Fin (2 * 2 ^ j) → Bool := fun t => X (2 ^ j * (2 * β + 0) + t.val)
  have hb : IsCyclicInterval b := by
    refine ⟨s, w, by rw [← e]; exact hw, fun t => ?_⟩
    have := hs t.val (by rw [e]; exact t.isLt)
    rw [e2, e] at this
    exact this
  obtain ⟨hL, hU, hLU, -⟩ := bitonic_half_clean_split (m := 2 ^ j) Nat.one_le_two_pow b hb
  have hhi : ∀ u, X (2 ^ j * (2 * β + 1) + u) = X (2 ^ j * (2 * β + 0) + (u + 2 ^ j)) := by
    intro u; congr 1; ring
  refine ⟨cycOn_of_isCyclicInterval _ _ (fun t ht => ?_) hL,
    cycOn_of_isCyclicInterval _ _ (fun t ht => ?_) hU, fun u u' hu hu' => ?_⟩
  · simp only [lowV, hhi]; rfl
  · simp only [highV, hhi]; rfl
  · have := hLU ⟨u, hu⟩ ⟨u', hu'⟩
    simp only [lowV, highV, hhi]
    exact this

theorem step_inv (m j : ℕ) (hjm : j ≤ m) (X : ℕ → Bool) (hc : CycN (j + 1) X)
    (ho : OrdN m (j + 1) X) : CycN j (layerN m j X) ∧ OrdN m j (layerN m j X) := by
  constructor
  · intro γ
    obtain ⟨hL, hU, -⟩ := block_facts j (γ / 2) X (hc (γ / 2))
    have hγ : γ = 2 * (γ / 2) + γ % 2 := (Nat.div_add_mod γ 2).symm
    have hh : γ % 2 < 2 := Nat.mod_lt _ (by omega)
    have hval := fun u (hu : u < 2 ^ j) =>
      layerN_val m j (γ / 2) (γ % 2) u hjm hh hu X
    rw [← hγ] at hval
    by_cases hc' : (decide (γ % 2 = 1) == decide (γ / 2 / 2 ^ (m - j) % 2 = 1)) = true
    · exact cycOn_congr (fun t ht => by rw [hval t ht, if_pos hc']) hL
    · exact cycOn_congr (fun t ht => by rw [hval t ht, if_neg hc']) hU
  · intro r r' hm1 hlt
    obtain ⟨β, h, u, hh, hu, rfl⟩ := decomp r j
    obtain ⟨β', h', u', hh', hu', rfl⟩ := decomp r' j
    rw [idx_div j β h u hu, idx_div j β' h' u' hu'] at hlt
    have hm1' := hm1
    rw [idx_div_high m j β h u hjm hh hu, idx_div_high m j β' h' u' hjm hh' hu'] at hm1'
    rw [idx_testBit_high m j β h u hjm hh hu]
    rcases Nat.lt_or_ge β β' with hββ | hββ
    · -- different `2^(j+1)`-blocks: use the old order
      have hgen : ∀ h₁ h₁' : ℕ, h₁ < 2 → h₁' < 2 →
          DLe (decide (β / 2 ^ (m - j) % 2 = 1)) (X (2 ^ j * (2 * β + h₁) + u))
            (X (2 ^ j * (2 * β' + h₁') + u')) := by
        intro h₁ h₁' hh₁ hh₁'
        have := ho (2 ^ j * (2 * β + h₁) + u) (2 ^ j * (2 * β' + h₁') + u')
          (by rw [idx_div_high m j β h₁ u hjm hh₁ hu, idx_div_high m j β' h₁' u' hjm hh₁' hu']
              exact hm1')
          (by rw [idx_div_succ j β h₁ u hh₁ hu, idx_div_succ j β' h₁' u' hh₁' hu']; exact hββ)
        rwa [idx_testBit_high m j β h₁ u hjm hh₁ hu] at this
      obtain ⟨h₁, hh₁, e1⟩ := layerN_choice' m j β h u hh hu X
      obtain ⟨h₁', hh₁', e2⟩ := layerN_choice' m j β' h' u' hh' hu' X
      rw [e1, e2]
      exact hgen h₁ h₁' hh₁ hh₁'
    · -- same `2^(j+1)`-block: lower half vs upper half
      have hβ : β = β' := by omega
      subst hβ
      have h0 : h = 0 := by omega
      have h1 : h' = 1 := by omega
      subst h0 h1
      obtain ⟨-, -, hLU⟩ := block_facts j β X (hc β)
      rw [layerN_val m j β 0 u hjm hh hu X, layerN_val m j β 1 u' hjm hh' hu' X]
      generalize hd : decide (β / 2 ^ (m - j) % 2 = 1) = d
      cases d
      · simp only [DLe]
        simpa using hLU u u' hu hu'
      · simp only [DLe]
        simpa using hLU u' u hu' hu

theorem merge_inv (m : ℕ) :
    ∀ j, j ≤ m → ∀ X : ℕ → Bool, CycN (j + 1) X → OrdN m (j + 1) X →
      OrdN m 0 (mergeN m j X)
  | 0, hj, X, hc, ho => by
    simp only [mergeN]
    exact (step_inv m 0 hj X hc ho).2
  | j + 1, hj, X, hc, ho => by
    simp only [mergeN]
    obtain ⟨hc', ho'⟩ := step_inv m (j + 1) hj X hc ho
    exact merge_inv m j (by omega) _ hc' ho'

theorem bool_mono_cut (g : ℕ → Bool) :
    ∀ n : ℕ, (∀ u u', u ≤ u' → u' < n → g u ≤ g u') →
      ∃ a ≤ n, ∀ u < n, g u = true ↔ a ≤ u
  | 0, _ => ⟨0, le_rfl, fun u hu => absurd hu (Nat.not_lt_zero _)⟩
  | n + 1, hg => by
    obtain ⟨a, ha, hia⟩ := bool_mono_cut g n (fun u u' h1 h2 => hg u u' h1 (by omega))
    cases hn : g n
    · refine ⟨n + 1, le_rfl, fun u hu => ⟨fun hu' => ?_, fun h => by omega⟩⟩
      have := hg u n (by omega) (by omega)
      rw [hu', hn] at this
      exact absurd this (by decide)
    · refine ⟨a, by omega, fun u hu => ?_⟩
      rcases Nat.lt_or_ge u n with h | h
      · exact hia u h
      · have : u = n := by omega
        subst this
        simp [hn, ha]

theorem bool_anti_cut (g : ℕ → Bool) :
    ∀ n : ℕ, (∀ u u', u ≤ u' → u' < n → g u' ≤ g u) →
      ∃ c ≤ n, ∀ u < n, g u = true ↔ u < c
  | 0, _ => ⟨0, le_rfl, fun u hu => absurd hu (Nat.not_lt_zero _)⟩
  | n + 1, hg => by
    obtain ⟨c, hc, hic⟩ := bool_anti_cut g n (fun u u' h1 h2 => hg u u' h1 (by omega))
    cases hn : g n
    · refine ⟨c, by omega, fun u hu => ?_⟩
      rcases Nat.lt_or_ge u n with h | h
      · exact hic u h
      · have : u = n := by omega
        subst this
        simp only [hn, Bool.false_eq_true, false_iff]
        omega
    · refine ⟨n + 1, le_rfl, fun u hu => ⟨fun _ => hu, fun _ => ?_⟩⟩
      have := hg u n (by omega) (by omega)
      rw [hn] at this
      revert this
      cases g u <;> decide

theorem cyc_of_sorted (m : ℕ) (X : ℕ → Bool) (hS : SortedN m X) : CycN (m + 1) X := by
  intro β
  have hlo : ∀ u u', u ≤ u' → u' < 2 ^ m →
      X (2 ^ m * (2 * β + 0) + u) ≤ X (2 ^ m * (2 * β + 0) + u') := by
    intro u u' h1 h2
    have := hS (2 ^ m * (2 * β + 0) + u) (2 ^ m * (2 * β + 0) + u')
      (by rw [idx_div m β 0 u (by omega), idx_div m β 0 u' h2]) (by omega)
    rw [idx_testBit_low m β 0 u (by omega) (by omega)] at this
    simpa [DLe] using this
  have hhi : ∀ u u', u ≤ u' → u' < 2 ^ m →
      X (2 ^ m * (2 * β + 1) + u') ≤ X (2 ^ m * (2 * β + 1) + u) := by
    intro u u' h1 h2
    have := hS (2 ^ m * (2 * β + 1) + u) (2 ^ m * (2 * β + 1) + u')
      (by rw [idx_div m β 1 u (by omega), idx_div m β 1 u' h2]) (by omega)
    rw [idx_testBit_low m β 1 u (by omega) (by omega)] at this
    simpa [DLe] using this
  obtain ⟨a, ha, hia⟩ := bool_mono_cut _ _ hlo
  obtain ⟨c, hc, hic⟩ := bool_anti_cut _ _ hhi
  have e : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  refine ⟨2 * 2 ^ m - a, 2 ^ m - a + c, by omega, fun t ht => ?_⟩
  change X (2 ^ (m + 1) * β + t) = true ↔ (t + (2 * 2 ^ m - a)) % 2 ^ (m + 1) < 2 ^ m - a + c
  rw [e] at ht ⊢
  have hP := Nat.two_pow_pos m
  have hmod : (t + (2 * 2 ^ m - a)) % (2 * 2 ^ m) =
      if a ≤ t then t - a else t + 2 * 2 ^ m - a := by
    split_ifs with hat
    · have : t + (2 * 2 ^ m - a) = (t - a) + 2 * 2 ^ m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hmod]
  rcases Nat.lt_or_ge t (2 ^ m) with htm | htm
  · rw [show 2 * 2 ^ m * β + t = 2 ^ m * (2 * β + 0) + t by ring, hia t htm]
    split_ifs <;> omega
  · obtain ⟨u, rfl⟩ : ∃ u, t = 2 ^ m + u := ⟨t - 2 ^ m, by omega⟩
    rw [show 2 * 2 ^ m * β + (2 ^ m + u) = 2 ^ m * (2 * β + 1) + u by ring,
      hic u (by omega)]
    split_ifs <;> omega

theorem ord_init (m : ℕ) (X : ℕ → Bool) : OrdN m (m + 1) X := by
  intro r r' h1 h2
  omega

theorem sorted_of_ord (m : ℕ) (X : ℕ → Bool) (ho : OrdN m 0 X) : SortedN (m + 1) X := by
  intro r r' h1 h2
  rcases Nat.eq_or_lt_of_le h2 with h | h
  · subst h; exact dle_refl _ _
  · exact ho r r' h1 (by simpa using h)

theorem prefixN_sorted : ∀ (m : ℕ) (X : ℕ → Bool), SortedN m (prefixN m X)
  | 0, X => sortedN_zero X
  | m + 1, X => by
    simp only [prefixN]
    exact sorted_of_ord m _ (merge_inv m m le_rfl _
      (cyc_of_sorted m _ (prefixN_sorted m X)) (ord_init m _))

theorem bitonicSort_bool_monotone {k : ℕ} (b : Fin (2 ^ k) → Bool) :
    Monotone (bitonicSort b) := by
  let X : ℕ → Bool := fun n => if h : n < 2 ^ k then b ⟨n, h⟩ else false
  have hx : ∀ n (hn : n < 2 ^ k), b ⟨n, hn⟩ = X n := fun n hn => by simp [X, hn]
  have hrep := prefixN_rep k le_rfl b X hx
  have hs := prefixN_sorted k X
  intro i j hij
  have e1 := hrep i.val i.isLt
  have e2 := hrep j.val j.isLt
  simp only [Fin.eta] at e1 e2
  change bitonicSortPrefix k le_rfl b i ≤ bitonicSortPrefix k le_rfl b j
  rw [e1, e2]
  have := hs i.val j.val (by rw [Nat.div_eq_of_lt i.isLt, Nat.div_eq_of_lt j.isLt]) hij
  rw [Nat.testBit_lt_two_pow i.isLt] at this
  simpa [DLe] using this

/-- End-to-end correctness of `bitonicSort`: sorted output and permutation of inputs. -/
theorem bitonic_sort_correct {k : ℕ} {α : Type*} [LinearOrder α] (v : Fin (2 ^ k) → α) :
    Monotone (bitonicSort v) ∧ ∃ σ : Equiv.Perm (Fin (2 ^ k)), bitonicSort v = v ∘ σ :=
  ⟨bitonicSort_zero_one_aux (fun b => bitonicSort_bool_monotone b) v,
    bitonicSortPrefix_perm k le_rfl v⟩

/-! ### `XOR` masks -/

theorem xor_two_mul (a b x y : ℕ) (hx : x < 2) (hy : y < 2) :
    (2 * a + x) ^^^ (2 * b + y) = 2 * (a ^^^ b) + (x ^^^ y) := by
  have hx' : x < 2 ^ 1 := by simpa using hx
  have hy' : y < 2 ^ 1 := by simpa using hy
  have hxy : x ^^^ y < 2 ^ 1 := Nat.xor_lt_two_pow hx' hy'
  have e : ∀ c z : ℕ, 2 * c + z = 2 ^ 1 * c + z := fun c z => by rw [pow_one]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [e a x, e b y, e (a ^^^ b) (x ^^^ y), Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hx',
    Nat.testBit_two_pow_mul_add _ hy', Nat.testBit_two_pow_mul_add _ hxy]
  split_ifs <;> simp [Nat.testBit_xor]

theorem xor_succ_eq (r : ℕ) : ∃ t, r ^^^ (r + 1) = 2 ^ (t + 1) - 1 ∧ 2 ^ t ≤ r + 1 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.even_or_odd' r with ⟨q, rfl | rfl⟩
    · refine ⟨0, ?_, by simp⟩
      have h := xor_two_mul q q 0 1 (by omega) (by omega)
      rw [Nat.add_zero, Nat.xor_self, Nat.zero_xor] at h
      rw [h]
      norm_num
    · obtain ⟨t, ht, ht'⟩ := ih q (by omega)
      refine ⟨t + 1, ?_, ?_⟩
      · have e : 2 * q + 1 + 1 = 2 * (q + 1) + 0 := by ring
        rw [e, xor_two_mul q (q + 1) 1 0 (by omega) (by omega), ht, Nat.xor_zero]
        have hp : 2 ^ (t + 1 + 1) = 2 * 2 ^ (t + 1) := by ring
        have hq : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
        rw [hp]
        omega
      · have hp : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
        omega

/-- The `2L - 1` nonzero `XOR` communication masks include all single-bit shifts and all
consecutive-row transitions `r ^^^ (r + 1)` (`proof.md §Diag 2 §P`). -/
theorem diag_xor_masks_cover_transitions {L : ℕ} (hL : 1 ≤ L) :
    (diagMasks L).card = 2 * L - 1 ∧
    0 ∉ diagMasks L ∧
    (∀ j : ℕ, j < L → 2 ^ j ∈ diagMasks L) ∧
    (∀ r : ℕ, r + 1 < 2 ^ L → (r ^^^ (r + 1)) ∈ diagMasks L) := by
  have hinjA : Function.Injective (fun j : ℕ => 2 ^ j) := Nat.pow_right_injective le_rfl
  have hinjB : Function.Injective (fun j : ℕ => 2 ^ (j + 1) - 1) := by
    intro a b hab
    simp only at hab
    have ha : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    have hb : 1 ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
    have : 2 ^ (a + 1) = 2 ^ (b + 1) := by omega
    have := hinjA this
    omega
  have hA : ((Finset.range L).image (fun j : ℕ => 2 ^ j)).card = L := by
    rw [Finset.card_image_of_injective _ hinjA, Finset.card_range]
  have hB : ((Finset.range L).image (fun j : ℕ => 2 ^ (j + 1) - 1)).card = L := by
    rw [Finset.card_image_of_injective _ hinjB, Finset.card_range]
  have hAB : (Finset.range L).image (fun j : ℕ => 2 ^ j) ∩
      (Finset.range L).image (fun j : ℕ => 2 ^ (j + 1) - 1) = {1} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, -, rfl⟩, ⟨b, -, hab⟩⟩
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · rfl
      · exfalso
        have e1 : 2 ^ a = 2 * 2 ^ (a - 1) := by
          rw [← pow_succ']; congr 1; omega
        have e2 : 2 ^ (b + 1) = 2 * 2 ^ b := pow_succ' 2 b
        have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        omega
    · rintro rfl
      exact ⟨⟨0, by omega, rfl⟩, ⟨0, by omega, rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcard := Finset.card_union_add_card_inter
      ((Finset.range L).image (fun j : ℕ => 2 ^ j))
      ((Finset.range L).image (fun j : ℕ => 2 ^ (j + 1) - 1))
    rw [hAB, hA, hB, Finset.card_singleton] at hcard
    unfold diagMasks
    omega
  · simp only [diagMasks, Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or,
      not_exists, not_and]
    refine ⟨fun j _ h => absurd h (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos j)), fun j _ h => ?_⟩
    have : 2 ≤ 2 ^ (j + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro j hj
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
  · intro r hr
    obtain ⟨t, ht, ht'⟩ := xor_succ_eq r
    have htL : t < L := by
      by_contra hcon
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.mp hcon)
      omega
    rw [ht]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr htL, rfl⟩)

/-! ### Exponent schedule -/

/-- Diagonalization exponent inequalities (`proof.md §Diag 3–4`). -/
theorem diag_exponent_schedule {D0 : ℝ} (hD0 : 1 ≤ D0) :
    let sigma : ℝ := 1 / 200
    let beta : ℝ := sigma / 32
    let alpha : ℝ := beta / (1024 * D0)
    let nu : ℝ := alpha / 4
    nu < beta / 2 ∧
    4 * beta < sigma ∧
    1 + nu - beta + beta / 1024 < 1 - alpha / 4 ∧
    1 - beta / 2 < 1 - alpha / 4 ∧
    1 + nu - alpha < 1 - alpha / 4 := by
  dsimp only
  have ha0 : 0 < 1 / 200 / 32 / (1024 * D0) := by positivity
  have ha1 : 1 / 200 / 32 / (1024 * D0) ≤ (1 / 200 / 32 / 1024 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, by norm_num, by linarith, by linarith, by linarith⟩

/-! ### Contraction partition identity and parity contradiction -/

/-- Exact local-factor contraction partition identity (`compression.md` eq. (18)) and final
`F_2` parity contradiction `Z = 1 + Z` (`proof.md §Diag 5`). -/
theorem contraction_partition_exact_and_diag_contradiction
    {V W I Z : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype Z]
    [DecidableEq V] [DecidableEq W]
    {Arg : V → Type*} [∀ v : V, Fintype (Arg v)]
    (F : (v : V) → Arg v → ZMod 2) (π : I → V → W)
    (K : (ι : I) → (w : W) → ((v : {v : V // π ι v = w}) → Arg v.val) → Z → ZMod 2)
    (EqProd : ((v : V) → Arg v) → ZMod 2)
    (heq18 : ∀ a : (v : V) → Arg v,
      EqProd a = ∑ ι : I, ∑ z : Z, ∏ w : W, K ι w (fun v => a v.val) z) :
    (∑ a : (v : V) → Arg v, (∏ v : V, F v (a v)) * EqProd a =
      ∑ ι : I, ∑ z : Z, ∏ w : W, ∑ a_w : (v : {v : V // π ι v = w}) → Arg v.val,
        (∏ v : {v : V // π ι v = w}, F v.val (a_w v)) * K ι w a_w z) ∧
    (∀ Z_eval Z_comp : ZMod 2, Z_eval = 1 + Z_comp → Z_comp = Z_eval → False) := by
  refine ⟨?_, ?_⟩
  · have hfib : ∀ (ι : I) (a : (v : V) → Arg v),
        (∏ v : V, F v (a v)) = ∏ w : W, ∏ v : {v : V // π ι v = w}, F v.val (a v.val) :=
      fun ι a => (Fintype.prod_fiberwise (π ι) (fun v => F v (a v))).symm
    calc ∑ a : (v : V) → Arg v, (∏ v : V, F v (a v)) * EqProd a
        = ∑ ι : I, ∑ z : Z, ∑ a : (v : V) → Arg v,
            (∏ v : V, F v (a v)) * ∏ w : W, K ι w (fun v => a v.val) z := by
          simp_rw [heq18, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ι _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ ι : I, ∑ z : Z, ∏ w : W, ∑ a_w : (v : {v : V // π ι v = w}) → Arg v.val,
            (∏ v : {v : V // π ι v = w}, F v.val (a_w v)) * K ι w a_w z := by
          refine Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun z _ => ?_
          rw [Fintype.prod_sum]
          let e : ((v : V) → Arg v) ≃ ((w : W) → (v : {v : V // π ι v = w}) → Arg v.val) :=
            { toFun := fun a _ v => a v.val
              invFun := fun p v => p (π ι v) ⟨v, rfl⟩
              left_inv := fun _ => rfl
              right_inv := fun p => by
                funext w v
                obtain ⟨v, rfl⟩ := v
                rfl }
          refine Fintype.sum_equiv e _ _ fun a => ?_
          change _ = ∏ w : W, (∏ v : {v : V // π ι v = w}, F v.val (a v.val)) *
            K ι w (fun v => a v.val) z
          rw [Finset.prod_mul_distrib, hfib ι a]
  · intro Ze Zc h1 h2
    rw [h2] at h1
    have h3 : (1 : ZMod 2) = 0 := by linear_combination -h1
    exact absurd h3 (by decide)

end Compression
