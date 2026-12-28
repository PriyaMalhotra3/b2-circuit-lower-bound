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

public import Walks.Defs

/-!
# W1: Gate Factorization, Behrend Sphere, Graph Expansion, and Constants

Proofs of the six `W1` statements of `Challenge.lean`: the `F_2` gate normal form, the Behrend
digit-sphere construction, the Cheeger-type variance bound, the edge-site Poincaré inequality,
and the explicit numerical certificates.
-/

@[expose] public section

namespace Walks

/-! ### W1: Gate Factorization, Behrend Sphere, Graph Expansion, and Constants -/

/-- `F_2` quadratic gate rank-2 normal form, `W`-tensor parity specialization, and `(r + 1)^2`
degree-triple bound (`walks.md §1`). -/
theorem boolean_gate_normal_form_and_w_tensor :
    (∀ a b c x y : ZMod 2, boolGateVal a b c 1 x y = (x + c) * (y + b) + (a + b * c)) ∧
    (∀ a x y z : ZMod 2,
      (∑ i : ZMod 2, ∑ j : ZMod 2, ∑ k : ZMod 2,
        wTensor i j k * (if i = 0 then 1 else x) * (if j = 0 then 1 else y) *
          (if k = 0 then 1 else 1 + a + z)) =
        if z = boolGateVal a 1 1 0 x y then 1 else 0) ∧
    (∀ r : ℕ, ((Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter
      (fun p => p.1 + p.2 ≤ r)).card ≤ (r + 1) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c x y
    have h2 : (2 : ZMod 2) = 0 := rfl
    unfold boolGateVal
    linear_combination (-(b * c)) * h2
  · decide
  · intro r
    calc ((Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter
          (fun p => p.1 + p.2 ≤ r)).card
        ≤ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).card := Finset.card_filter_le _ _
      _ = (r + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range]; ring

/-- Uniqueness of base-`B` expansions with digits `< B`. -/
theorem digits_eq_of_sum_eq (B : ℕ) : ∀ (n : ℕ) (a b : Fin n → ℕ), (∀ i, a i < B) →
    (∀ i, b i < B) → ∑ i : Fin n, a i * B ^ (i : ℕ) = ∑ i : Fin n, b i * B ^ (i : ℕ) →
    a = b := by
  intro n
  induction n with
  | zero => intro a b _ _ _; funext i; exact i.elim0
  | succ n ih =>
    intro a b ha hb h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at h
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
    have e : ∀ c : Fin (n + 1) → ℕ, ∑ i : Fin n, c i.succ * (B ^ (i : ℕ) * B) =
        B * ∑ i : Fin n, c i.succ * B ^ (i : ℕ) := by
      intro c; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e a, e b] at h
    have h0 : a 0 = b 0 := by
      have := congrArg (· % B) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)]
        using this
    have hrest : ∑ i : Fin n, a i.succ * B ^ (i : ℕ) = ∑ i : Fin n, b i.succ * B ^ (i : ℕ) := by
      have := congrArg (· / B) h
      simp only [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (ha 0), Nat.div_eq_of_lt (hb 0),
        zero_add] at this
      exact this
    have hs := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _) (fun i => hb _) hrest
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact congrFun hs j

set_option linter.unusedVariables false in
/-- Base-`2l` Behrend digit vectors inject into `ℕ`, constant-norm classes are `3`-AP-free, and
some norm class has cardinality `≥ l^l / (l^3 + 1)` (`walks.md §1`). -/
theorem behrend_sphere_no_3ap_and_card {l : ℕ} (hl : 1 ≤ l) :
    Function.Injective (digitVecToNat l) ∧
    (∀ s : ℕ, ∀ u ∈ behrendClass l s, ∀ v ∈ behrendClass l s, ∀ w ∈ behrendClass l s,
      digitVecToNat l u + digitVecToNat l w = 2 * digitVecToNat l v → u = v ∧ v = w) ∧
    (∃ s : ℕ, s ≤ l ^ 3 ∧ l ^ l ≤ (l ^ 3 + 1) * (behrendClass l s).card) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u w h
    have := digits_eq_of_sum_eq (2 * l) l (fun i => (u i).val) (fun i => (w i).val)
      (fun i => by have := (u i).isLt; omega) (fun i => by have := (w i).isLt; omega) h
    funext i
    exact Fin.ext (congrFun this i)
  · intro s u hu v hv w hw h
    replace hu := (Finset.mem_filter.mp hu).2
    replace hv := (Finset.mem_filter.mp hv).2
    replace hw := (Finset.mem_filter.mp hw).2
    unfold digitSqSum at hu hv hw
    unfold digitVecToNat at h
    have h' : ∑ i : Fin l, ((u i).val + (w i).val) * (2 * l) ^ (i : ℕ) =
        ∑ i : Fin l, (2 * (v i).val) * (2 * l) ^ (i : ℕ) := by
      calc ∑ i : Fin l, ((u i).val + (w i).val) * (2 * l) ^ (i : ℕ)
          = ∑ i : Fin l, (u i).val * (2 * l) ^ (i : ℕ) +
              ∑ i : Fin l, (w i).val * (2 * l) ^ (i : ℕ) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = 2 * ∑ i : Fin l, (v i).val * (2 * l) ^ (i : ℕ) := h
        _ = ∑ i : Fin l, (2 * (v i).val) * (2 * l) ^ (i : ℕ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    have hcoord := digits_eq_of_sum_eq (2 * l) l (fun i => (u i).val + (w i).val)
      (fun i => 2 * (v i).val)
      (fun i => by have := (u i).isLt; have := (w i).isLt; omega)
      (fun i => by have := (v i).isLt; omega) h'
    have hc : ∀ i, (u i).val + (w i).val = 2 * (v i).val := fun i => congrFun hcoord i
    have key : ∑ i : Fin l, (((u i).val : ℤ) - (w i).val) ^ 2 = 0 := by
      have e : ∀ i, (((u i).val : ℤ) - (w i).val) ^ 2 =
          2 * ((u i).val : ℤ) ^ 2 + 2 * ((w i).val : ℤ) ^ 2 - 4 * ((v i).val : ℤ) ^ 2 := by
        intro i
        have h2 : ((u i).val : ℤ) + (w i).val = 2 * (v i).val := by exact_mod_cast hc i
        linear_combination (-(((u i).val : ℤ) + (w i).val + 2 * (v i).val)) * h2
      have hu' : ∑ i : Fin l, ((u i).val : ℤ) ^ 2 = s := by exact_mod_cast hu
      have hv' : ∑ i : Fin l, ((v i).val : ℤ) ^ 2 = s := by exact_mod_cast hv
      have hw' : ∑ i : Fin l, ((w i).val : ℤ) ^ 2 = s := by exact_mod_cast hw
      rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hu', hv', hw']
      ring
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp key
    have huw : ∀ i, (u i).val = (w i).val := by
      intro i
      have := hz i (Finset.mem_univ i)
      have h3 : ((u i).val : ℤ) - (w i).val = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp this
      omega
    refine ⟨funext fun i => Fin.ext ?_, funext fun i => Fin.ext ?_⟩
    · have := hc i; have := huw i; omega
    · have := hc i; have := huw i; omega
  · by_contra hcon'
    have hcon : ∀ b, b ≤ l ^ 3 → (l ^ 3 + 1) * (behrendClass l b).card < l ^ l :=
      fun b hb => not_le.mp (fun h => hcon' ⟨b, hb, h⟩)
    have hmaps : Set.MapsTo (digitSqSum l) (Finset.univ : Finset (Fin l → Fin l))
        (Finset.range (l ^ 3 + 1)) := by
      intro v _
      rw [Finset.mem_coe, Finset.mem_range]
      have : digitSqSum l v ≤ l ^ 3 := by
        unfold digitSqSum
        calc ∑ i : Fin l, (v i).val ^ 2 ≤ ∑ _i : Fin l, l ^ 2 :=
              Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (v i).isLt.le 2)
          _ = l ^ 3 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      omega
    have hcard := Finset.card_eq_sum_card_fiberwise hmaps
    have huniv : (Finset.univ : Finset (Fin l → Fin l)).card = l ^ l := by
      simp [Finset.card_univ, Fintype.card_fin]
    have hlt : (l ^ 3 + 1) * l ^ l < (l ^ 3 + 1) * l ^ l := by
      calc (l ^ 3 + 1) * l ^ l
          = (l ^ 3 + 1) * ∑ b ∈ Finset.range (l ^ 3 + 1), (behrendClass l b).card := by
            rw [← huniv, hcard]; rfl
        _ = ∑ b ∈ Finset.range (l ^ 3 + 1), (l ^ 3 + 1) * (behrendClass l b).card :=
            Finset.mul_sum _ _ _
        _ < ∑ _b ∈ Finset.range (l ^ 3 + 1), l ^ l :=
            Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩
              (fun b hb => hcon b (by rw [Finset.mem_range] at hb; omega))
        _ = (l ^ 3 + 1) * l ^ l := by simp
    exact lt_irrefl _ hlt

/-- Pointwise peeling identity for the layer-cake induction. -/
theorem peel_pointwise (x y c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hcx : 0 < x → c ≤ x) (hcy : 0 < y → c ≤ y) :
    max (x - y) 0 =
      max ((if 0 < x then x - c else 0) - (if 0 < y then y - c else 0)) 0 +
        c * (if 0 < x then (if 0 < y then 0 else 1) else 0) := by
  by_cases h1 : 0 < x <;> by_cases h2 : 0 < y <;> simp only [h1, h2, ↓reduceIte]
  · rw [show x - c - (y - c) = x - y by ring]; ring
  · have hy0 : y = 0 := le_antisymm (not_lt.mp h2) hy
    have := hcx h1
    rw [hy0, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · have hx0 : x = 0 := le_antisymm (not_lt.mp h1) hx
    have := hcy h2
    rw [hx0, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · have hx0 : x = 0 := le_antisymm (not_lt.mp h1) hx
    have hy0 : y = 0 := le_antisymm (not_lt.mp h2) hy
    subst hx0 hy0; simp

/-- Linear (layer-cake) form of the Cheeger inequality, by induction on the support size. -/
theorem cheeger_linear {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Bool)
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      (4 / 5 : ℝ) * (S.card : ℝ) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, if adj u v = true then (1 : ℝ) else 0)
    (S : Finset V) (hS : 2 * S.card ≤ Fintype.card V) (n : ℕ) :
    ∀ g : V → ℝ, (∀ u, 0 ≤ g u) → (∀ u, u ∉ S → g u = 0) →
      (Finset.univ.filter (fun u => 0 < g u)).card ≤ n →
      (4 / 5 : ℝ) * ∑ u, g u ≤ ∑ u, ∑ v, if adj u v = true then max (g u - g v) 0 else 0 := by
  induction n with
  | zero =>
    intro g hg0 _ hcard
    have hz : ∀ u, g u = 0 := by
      intro u
      by_contra hne
      have hpos : 0 < g u := lt_of_le_of_ne (hg0 u) (Ne.symm hne)
      have hmem : u ∈ Finset.univ.filter (fun u => 0 < g u) := by simp [hpos]
      have := Finset.card_pos.mpr ⟨u, hmem⟩
      omega
    simp [hz]
  | succ n ih =>
    intro g hg0 hgS hcard
    by_cases hP : (Finset.univ.filter (fun u => 0 < g u)).Nonempty
    · obtain ⟨u0, hu0, hmin⟩ := Finset.exists_min_image _ g hP
      have hu0' : 0 < g u0 := (Finset.mem_filter.mp hu0).2
      have hge : ∀ u, 0 < g u → g u0 ≤ g u := fun u hu => hmin u (by simp [hu])
      let g' : V → ℝ := fun u => if 0 < g u then g u - g u0 else 0
      have hg'0 : ∀ u, 0 ≤ g' u := by
        intro u; simp only [g']; split_ifs with h
        · linarith [hge u h]
        · exact le_refl 0
      have hg'S : ∀ u, u ∉ S → g' u = 0 := by
        intro u hu; simp only [g', hgS u hu, lt_irrefl, ↓reduceIte]
      have hsub : Finset.univ.filter (fun u => 0 < g' u) ⊆
          (Finset.univ.filter (fun u => 0 < g u)).erase u0 := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g'] at hu
        split_ifs at hu with h
        · rw [Finset.mem_erase]
          refine ⟨?_, by simp [h]⟩
          rintro rfl
          linarith
        · exact absurd hu (lt_irrefl 0)
      have hcard' : (Finset.univ.filter (fun u => 0 < g' u)).card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hu0] at h1
        omega
      have hIH := ih g' hg'0 hg'S hcard'
      have hPS : Finset.univ.filter (fun u => 0 < g u) ⊆ S := by
        intro u hu
        by_contra hn
        simp [hgS u hn] at hu
      have hcut := hexp _ (le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hPS)) hS)
      have hsumg : ∑ u, g u = ∑ u, g' u +
          g u0 * ((Finset.univ.filter (fun u => 0 < g u)).card : ℝ) := by
        rw [← Finset.sum_boole, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        simp only [g']
        split_ifs with h
        · ring
        · have := le_antisymm (not_lt.mp h) (hg0 u)
          rw [this]; ring
      have hedge : (∑ u, ∑ v, if adj u v = true then max (g u - g v) 0 else 0) =
          (∑ u, ∑ v, if adj u v = true then max (g' u - g' v) 0 else 0) +
            g u0 * ∑ u, ∑ v, if adj u v = true then
              (if 0 < g u then (if 0 < g v then 0 else 1) else 0) else 0 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        by_cases hadj : adj u v = true
        · simp only [hadj, ↓reduceIte]
          exact peel_pointwise (g u) (g v) (g u0) (hg0 u) (hg0 v) (hge u) (hge v)
        · simp [hadj]
      have hcutEq : (∑ u ∈ Finset.univ.filter (fun u => 0 < g u),
            ∑ v ∈ (Finset.univ.filter (fun u => 0 < g u))ᶜ,
              if adj u v = true then (1 : ℝ) else 0) =
          ∑ u, ∑ v, if adj u v = true then
              (if 0 < g u then (if 0 < g v then 0 else 1) else 0) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases hu : 0 < g u
        · simp only [hu, ↓reduceIte]
          rw [Finset.compl_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          by_cases hv : 0 < g v <;> by_cases hadj : adj u v = true <;> simp [hv, hadj]
        · simp [hu]
      rw [hsumg, hedge, ← hcutEq]
      linarith [mul_le_mul_of_nonneg_left hcut hu0'.le]
    · have hz : ∀ u, g u = 0 := by
        intro u
        by_contra hne
        exact hP ⟨u, by simp [lt_of_le_of_ne (hg0 u) (Ne.symm hne)]⟩
      simp [hz]

/-- Quadratic Cheeger bound for nonnegative functions supported on a small set. -/
theorem cheeger_sq {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (hsym : ∀ u v : V, adj u v = adj v u)
    (hdeg : ∀ u : V, (Finset.univ.filter (fun v => adj u v = true)).card ≤ 32)
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      (4 / 5 : ℝ) * (S.card : ℝ) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, if adj u v = true then (1 : ℝ) else 0)
    (f : V → ℝ) (hf0 : ∀ u, 0 ≤ f u) (S : Finset V) (hS : 2 * S.card ≤ Fintype.card V)
    (hfS : ∀ u, u ∉ S → f u = 0) :
    ∑ u : V, f u ^ 2 ≤
      100 * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if adj u v = true then (f u - f v) ^ 2 else 0) := by
  have hlin : (4 / 5 : ℝ) * ∑ u, f u ^ 2 ≤
      ∑ u, ∑ v, if adj u v = true then max (f u ^ 2 - f v ^ 2) 0 else 0 :=
    cheeger_linear adj hexp S hS _ (fun u => f u ^ 2) (fun u => sq_nonneg _)
      (fun u hu => by simp [hfS u hu]) le_rfl
  have hR' : (∑ u, ∑ v, if adj u v = true then max (f u ^ 2 - f v ^ 2) 0 else 0) =
      ∑ u, ∑ v, if adj u v = true then max (f v ^ 2 - f u ^ 2) 0 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    rw [hsym]
  have hpt : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      max (x ^ 2 - y ^ 2) 0 + max (y ^ 2 - x ^ 2) 0 ≤ 40 * (x - y) ^ 2 + (x ^ 2 + y ^ 2) / 80 := by
    intro x y hx hy
    rcases le_total y x with h | h
    · rw [max_eq_left (by nlinarith), max_eq_right (by nlinarith)]
      nlinarith [sq_nonneg (x + y - 80 * (x - y)), sq_nonneg (x - y)]
    · rw [max_eq_right (by nlinarith), max_eq_left (by nlinarith)]
      nlinarith [sq_nonneg (x + y - 80 * (y - x)), sq_nonneg (x - y)]
  have key : (∑ u, ∑ v, if adj u v = true then max (f u ^ 2 - f v ^ 2) 0 else 0) +
      (∑ u, ∑ v, if adj u v = true then max (f v ^ 2 - f u ^ 2) 0 else 0) ≤
      40 * (∑ u, ∑ v, if adj u v = true then (f u - f v) ^ 2 else 0) +
        (1 / 80) * ∑ u, ∑ v, if adj u v = true then f u ^ 2 + f v ^ 2 else 0 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun u _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun v _ => ?_)
    by_cases hadj : adj u v = true
    · simp only [hadj, ↓reduceIte]
      have := hpt (f u) (f v) (hf0 u) (hf0 v)
      linarith
    · simp [hadj]
  have hsplit : (∑ u, ∑ v, if adj u v = true then f u ^ 2 + f v ^ 2 else 0) =
      (∑ u, ∑ v, if adj u v = true then f u ^ 2 else 0) +
        ∑ u, ∑ v, if adj u v = true then f v ^ 2 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs <;> ring
  have hswap : (∑ u, ∑ v, if adj u v = true then f v ^ 2 else 0) =
      ∑ u, ∑ v, if adj u v = true then f u ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    rw [hsym]
  have hone : (∑ u, ∑ v, if adj u v = true then f u ^ 2 else 0) ≤ 32 * ∑ u, f u ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun u _ => ?_)
    have e : (∑ v, if adj u v = true then f u ^ 2 else 0) =
        f u ^ 2 * ((Finset.univ.filter (fun v => adj u v = true)).card : ℝ) := by
      rw [← Finset.sum_boole, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      split_ifs <;> ring
    rw [e]
    have hd : ((Finset.univ.filter (fun v => adj u v = true)).card : ℝ) ≤ 32 := by
      exact_mod_cast hdeg u
    nlinarith [sq_nonneg (f u)]
  linarith

/-- Pointwise contraction of the positive/negative part split. -/
theorem split_sq (x y m : ℝ) :
    (max (x - m) 0 - max (y - m) 0) ^ 2 + (max (m - x) 0 - max (m - y) 0) ^ 2 ≤ (x - y) ^ 2 := by
  rcases le_total x m with hx | hx <;> rcases le_total y m with hy | hy
  · rw [max_eq_right (by linarith : x - m ≤ 0), max_eq_right (by linarith : y - m ≤ 0),
      max_eq_left (by linarith : 0 ≤ m - x), max_eq_left (by linarith : 0 ≤ m - y)]
    nlinarith
  · rw [max_eq_right (by linarith : x - m ≤ 0), max_eq_left (by linarith : 0 ≤ y - m),
      max_eq_left (by linarith : 0 ≤ m - x), max_eq_right (by linarith : m - y ≤ 0)]
    nlinarith
  · rw [max_eq_left (by linarith : 0 ≤ x - m), max_eq_right (by linarith : y - m ≤ 0),
      max_eq_right (by linarith : m - x ≤ 0), max_eq_left (by linarith : 0 ≤ m - y)]
    nlinarith
  · rw [max_eq_left (by linarith : 0 ≤ x - m), max_eq_left (by linarith : 0 ≤ y - m),
      max_eq_right (by linarith : m - x ≤ 0), max_eq_right (by linarith : m - y ≤ 0)]
    nlinarith

/-- Existence of a median: a threshold with at most half the vertices strictly on each side. -/
theorem median_exists {V : Type*} [Fintype V] [Nonempty V] (g : V → ℝ) :
    ∃ m : ℝ, 2 * (Finset.univ.filter (fun u => m < g u)).card ≤ Fintype.card V ∧
      2 * (Finset.univ.filter (fun u => g u < m)).card ≤ Fintype.card V := by
  classical
  set T : Finset ℝ := (Finset.univ.image g).filter
    (fun t => 2 * (Finset.univ.filter (fun u => t < g u)).card ≤ Fintype.card V) with hT
  obtain ⟨u1, -, hu1⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  have hTne : T.Nonempty := by
    refine ⟨g u1, ?_⟩
    rw [hT, Finset.mem_filter]
    refine ⟨Finset.mem_image_of_mem g (Finset.mem_univ u1), ?_⟩
    have : Finset.univ.filter (fun u => g u1 < g u) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _
      exact not_lt.mpr (hu1 u (Finset.mem_univ u))
    rw [this]; simp
  have hmT : T.min' hTne ∈ T := Finset.min'_mem T hTne
  have hmle : ∀ t ∈ T, T.min' hTne ≤ t := fun t ht => Finset.min'_le T t ht
  set m := T.min' hTne with hm
  rw [hT, Finset.mem_filter] at hmT
  refine ⟨m, hmT.2, ?_⟩
  by_contra hcon'
  have hcon := not_le.mp hcon'
  have hLne : (Finset.univ.filter (fun u => g u < m)).Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨w, hwL, hwmax⟩ := Finset.exists_max_image _ g hLne
  have hwm : g w < m := (Finset.mem_filter.mp hwL).2
  have hsub : Finset.univ.filter (fun u => g w < g u) ⊆
      Finset.univ.filter (fun u => ¬ g u < m) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    intro hlt
    have := hwmax u (by simp [hlt])
    linarith
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun u => g u < m)
  rw [Finset.card_univ] at hc2
  have hwT : g w ∈ T := by
    rw [hT, Finset.mem_filter]
    exact ⟨Finset.mem_image_of_mem g (Finset.mem_univ w), by omega⟩
  have := hmle _ hwT
  linarith

/-- Cheeger edge expansion `≥ 4/5` on small subsets implies quadratic variance bound `≤ 100 E`
for any real vertex function (`walks.md §2`). -/
theorem edge_expansion_cheeger_variance_bound {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (hsym : ∀ u v : V, adj u v = adj v u)
    (hdeg : ∀ u : V, (Finset.univ.filter (fun v => adj u v = true)).card ≤ 32)
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      (4 / 5 : ℝ) * (S.card : ℝ) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, if adj u v = true then (1 : ℝ) else 0) :
    (∀ f : V → ℝ, (∀ u : V, 0 ≤ f u) →
      (∃ S : Finset V, 2 * S.card ≤ Fintype.card V ∧ ∀ u : V, u ∉ S → f u = 0) →
      ∑ u : V, f u ^ 2 ≤
        100 * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          if adj u v = true then (f u - f v) ^ 2 else 0)) ∧
    (∀ g : V → ℝ, let μ : ℝ := (∑ u : V, g u) / (Fintype.card V : ℝ);
      ∑ u : V, (g u - μ) ^ 2 ≤
        100 * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          if adj u v = true then (g u - g v) ^ 2 else 0)) := by
  refine ⟨?_, ?_⟩
  · rintro f hf0 ⟨S, hS, hfS⟩
    exact cheeger_sq adj hsym hdeg hexp f hf0 S hS hfS
  · intro g μ
    rcases isEmpty_or_nonempty V with hV | hV
    · simp [Finset.univ_eq_empty]
    obtain ⟨m, hm1, hm2⟩ := median_exists g
    have hp : ∑ u, max (g u - m) 0 ^ 2 ≤ 100 * ((1 / 2 : ℝ) * ∑ u, ∑ v,
        if adj u v = true then (max (g u - m) 0 - max (g v - m) 0) ^ 2 else 0) :=
      cheeger_sq adj hsym hdeg hexp (fun u => max (g u - m) 0) (fun u => le_max_right _ _)
        (Finset.univ.filter (fun u => m < g u)) hm1 (by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
          exact max_eq_right (by linarith))
    have hn : ∑ u, max (m - g u) 0 ^ 2 ≤ 100 * ((1 / 2 : ℝ) * ∑ u, ∑ v,
        if adj u v = true then (max (m - g u) 0 - max (m - g v) 0) ^ 2 else 0) :=
      cheeger_sq adj hsym hdeg hexp (fun u => max (m - g u) 0) (fun u => le_max_right _ _)
        (Finset.univ.filter (fun u => g u < m)) hm2 (by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
          exact max_eq_right (by linarith))
    have hmean : ∑ u, (g u - μ) ^ 2 ≤ ∑ u, (g u - m) ^ 2 := by
      have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
      have hsum : ∑ u, g u = (Fintype.card V : ℝ) * μ := by
        simp only [μ]; field_simp
      have e : ∑ u, (g u - m) ^ 2 =
          ∑ u, (g u - μ) ^ 2 + (Fintype.card V : ℝ) * (μ - m) ^ 2 := by
        have h1 : ∀ u, (g u - m) ^ 2 = (g u - μ) ^ 2 + (2 * (μ - m) * g u + (m ^ 2 - μ ^ 2)) :=
          fun u => by ring
        rw [Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hsum]
        ring
      rw [e]
      nlinarith [mul_nonneg hnpos.le (sq_nonneg (μ - m))]
    have hsplit : ∑ u, (g u - m) ^ 2 = ∑ u, max (g u - m) 0 ^ 2 + ∑ u, max (m - g u) 0 ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rcases le_total (g u) m with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hD : (∑ u, ∑ v,
          if adj u v = true then (max (g u - m) 0 - max (g v - m) 0) ^ 2 else 0) +
        (∑ u, ∑ v, if adj u v = true then (max (m - g u) 0 - max (m - g v) 0) ^ 2 else 0) ≤
        ∑ u, ∑ v, if adj u v = true then (g u - g v) ^ 2 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun u _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun v _ => ?_)
      by_cases hadj : adj u v = true
      · simp only [hadj, ↓reduceIte]
        exact split_sq (g u) (g v) m
      · simp [hadj]
    linarith

set_option linter.unusedVariables false in
/-- Three-point triangle variance identity, pendant vertex restoration, and edge-site Poincaré
inequality `Var(f) ≤ (1/3 + 2(3C₀ + 2)) E_H(f)` (`walks.md §2`). -/
theorem edge_site_variance_from_vertex_poincare :
    (∀ a b c : ℝ, let m := (a + b + c) / 3;
      (a - m) ^ 2 + (b - m) ^ 2 + (c - m) ^ 2 =
        ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 3) ∧
    (∀ {C P : Type*} [Fintype C] [Fintype P] (nbr : P → C) (hinj : Function.Injective nbr)
        (fC : C → ℝ) (fP : P → ℝ) (μ C₀ Jc : ℝ),
      0 ≤ C₀ → 0 ≤ Jc → ∑ c : C, (fC c - μ) ^ 2 ≤ C₀ * Jc →
      ∑ c : C, (fC c - μ) ^ 2 + ∑ p : P, (fP p - μ) ^ 2 ≤
        (3 * C₀ + 2) * (Jc + ∑ p : P, (fP p - fC (nbr p)) ^ 2)) ∧
    (∀ {M E_H Var_f C₀ U J' : ℝ}, 0 < M → 0 ≤ C₀ → U = 2 * M * E_H → J' ≤ 2 * U / 3 →
      2 * M * Var_f ≤ U / 3 + 3 * (3 * C₀ + 2) * J' →
      Var_f ≤ (1 / 3 + 2 * (3 * C₀ + 2)) * E_H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    dsimp only
    ring
  · intro C P _ _ nbr hinj fC fP μ C₀ Jc hC₀ hJc hX
    classical
    have hK : 0 ≤ ∑ p, (fP p - fC (nbr p)) ^ 2 := Finset.sum_nonneg (fun p _ => sq_nonneg _)
    have himg : ∑ p, (fC (nbr p) - μ) ^ 2 ≤ ∑ c, (fC c - μ) ^ 2 := by
      have h := Finset.sum_image (s := Finset.univ) (g := nbr)
        (f := fun c => (fC c - μ) ^ 2) (fun x _ y _ hxy => hinj hxy)
      rw [← h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun c _ _ => sq_nonneg _)
    have hpt : ∑ p, (fP p - μ) ^ 2 ≤
        ∑ p, (2 * (fP p - fC (nbr p)) ^ 2 + 2 * (fC (nbr p) - μ) ^ 2) :=
      Finset.sum_le_sum (fun p _ => by nlinarith [sq_nonneg (fP p - 2 * fC (nbr p) + μ)])
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hpt
    nlinarith [mul_nonneg hC₀ hK]
  · intro M E_H Var_f C₀ U J' hM hC₀ hU hJ hV
    subst hU
    have h1 : 3 * (3 * C₀ + 2) * J' ≤ 3 * (3 * C₀ + 2) * (2 * (2 * M * E_H) / 3) :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    have h2 : 2 * M * Var_f ≤ 2 * M * ((1 / 3 + 2 * (3 * C₀ + 2)) * E_H) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by positivity)

/-- Concrete numerical core of the `(A, k, ε, b)` schedule. -/
theorem gamma_key (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 10 ^ 24) :
    (gammaBound : ℝ) * (3 * (cBound : ℝ) * (1 + 64 / ((2 ^ 42 : ℕ) : ℝ)) * (1 + x) /
      ((1 - 1 / 10 ^ 11) * (1 - 2 / 10 ^ 12))) ^ 2 < 1 := by
  have hγ : (0 : ℝ) < (gammaBound : ℝ) := by norm_num [gammaBound]
  have hP : (0 : ℝ) < 3 * (cBound : ℝ) * (1 + 64 / ((2 ^ 42 : ℕ) : ℝ)) := by
    norm_num [cBound]
  have hQ : (0 : ℝ) < (1 - 1 / 10 ^ 11) * (1 - 2 / 10 ^ 12) := by norm_num
  have hbase : (gammaBound : ℝ) * (3 * (cBound : ℝ) * (1 + 64 / ((2 ^ 42 : ℕ) : ℝ)) *
      (1 + 1 / 10 ^ 24) / ((1 - 1 / 10 ^ 11) * (1 - 2 / 10 ^ 12))) ^ 2 < 1 := by
    norm_num [cBound, gammaBound]
  have h1 : 3 * (cBound : ℝ) * (1 + 64 / ((2 ^ 42 : ℕ) : ℝ)) * (1 + x) /
        ((1 - 1 / 10 ^ 11) * (1 - 2 / 10 ^ 12)) ≤
      3 * (cBound : ℝ) * (1 + 64 / ((2 ^ 42 : ℕ) : ℝ)) * (1 + 1 / 10 ^ 24) /
        ((1 - 1 / 10 ^ 11) * (1 - 2 / 10 ^ 12)) := by
    apply div_le_div_of_nonneg_right _ hQ.le
    exact mul_le_mul_of_nonneg_left (by linarith) hP.le
  have h2 := pow_le_pow_left₀ (div_nonneg (mul_nonneg hP.le (by linarith)) hQ.le) h1 2
  calc _ ≤ _ := mul_le_mul_of_nonneg_left h2 hγ.le
    _ < 1 := hbase

/-- The `b`-schedule for a fixed `t`, with `k` abstract. -/
theorem gamma_sched (k t : ℕ) (hk : Real.sqrt (k : ℝ) = 10 ^ 12) (hk9 : 9 ≤ k)
    (hk' : (10 : ℝ) ^ 24 ≤ k) (ht : 1 ≤ t) :
    ∃ b : ℕ, 3 ≤ b ∧ t ∣ b ∧
      (gammaBound : ℝ) * (3 * (cBound : ℝ) * (1 + 64 / ((2 ^ 42 : ℕ) : ℝ)) *
        (1 + (2 : ℝ) ^ (k * t) / ((k : ℝ) * (b : ℝ))) /
          ((1 - 1 / 10 ^ 11) * (1 - 2 / Real.sqrt k))) ^ 2 < 1 := by
  refine ⟨t * 2 ^ (k * t), ?_, dvd_mul_right t _, ?_⟩
  · have h9 : 9 ≤ k * t := le_trans hk9 (Nat.le_mul_of_pos_right k ht)
    have h2 : 2 ^ 9 ≤ 2 ^ (k * t) := Nat.pow_le_pow_right (by norm_num) h9
    calc 3 ≤ 1 * 2 ^ 9 := by norm_num
      _ ≤ t * 2 ^ (k * t) := Nat.mul_le_mul ht h2
  · have hY : (0 : ℝ) < 2 ^ (k * t) := by positivity
    have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (by norm_num) hk'
    have htpos : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hkt : (10 : ℝ) ^ 24 ≤ k * t := by nlinarith
    have hx : (2 : ℝ) ^ (k * t) / ((k : ℝ) * ((t * 2 ^ (k * t) : ℕ) : ℝ)) ≤ 1 / 10 ^ 24 := by
      rw [show ((t * 2 ^ (k * t) : ℕ) : ℝ) = (t : ℝ) * 2 ^ (k * t) by push_cast; ring]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left hkt hY.le]
    rw [hk]
    exact gamma_key _ (by positivity) hx

/-- Exact threshold `(3 cBound)^2 * gammaBound < 1` and existence of valid `(A, k, ε, b)`
schedule (`walks.md §5`). -/
theorem c_gamma_threshold_strict :
    (3 * cBound) ^ 2 * gammaBound < 1 ∧
    (∃ (A k : ℕ) (ε : ℝ), 65536 ≤ A ∧ 9 ≤ k ∧ 0 < ε ∧ ε < 1 ∧
      ∀ t : ℕ, 1 ≤ t → ∃ b : ℕ, 3 ≤ b ∧ t ∣ b ∧
        (gammaBound : ℝ) * (3 * (cBound : ℝ) * (1 + 64 / (A : ℝ)) *
          (1 + (2 : ℝ) ^ (k * t) / ((k : ℝ) * (b : ℝ))) /
            ((1 - ε) * (1 - 2 / Real.sqrt k))) ^ 2 < 1) := by
  refine ⟨by norm_num [cBound, gammaBound], 2 ^ 42, (10 ^ 12) ^ 2, 1 / 10 ^ 11,
    by norm_num, by norm_num, by norm_num, by norm_num, fun t ht => ?_⟩
  refine gamma_sched _ t ?_ (by norm_num) ?_ ht
  · rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
    norm_num
  · push_cast
    norm_num

set_option exponentiation.threshold 2000 in
/-- Union-bound numerical certificates for `1/20`-balancing expanders (`walks.md §2`). -/
theorem balancing_graph_expansion_constants :
    20 ^ 1000 < 2 ^ 287 * 19 ^ 950 ∧
    6 ^ 125 < 2 ^ 326 ∧
    h2 (1 / 20) < 287 / 1000 ∧
    (∀ r : ℝ, 2 ≤ r →
      (3 * r) * (2 : ℝ) ^ (16 * (287 / 1000 : ℝ)) * r ^ (-(76 / 5 : ℝ)) ≤ (2 : ℝ) ^ (-(8 : ℝ))) ∧
    (∀ m : ℕ, ∑ j ∈ Finset.range m, ((2 : ℝ) ^ (-(8 : ℝ))) ^ (j + 1) < 1) := by
  have hA : (20 : ℕ) ^ 1000 < 2 ^ 287 * 19 ^ 950 := by norm_num
  have hB : (6 : ℕ) ^ 125 < 2 ^ 326 := by norm_num
  refine ⟨hA, hB, ?_, ?_, ?_⟩
  · have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : 1000 * Real.log 20 < 287 * Real.log 2 + 950 * Real.log 19 := by
      have hcast : (20 : ℝ) ^ 1000 < 2 ^ 287 * 19 ^ 950 := by exact_mod_cast hA
      have := Real.log_lt_log (by positivity) hcast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow] at this
      push_cast at this
      linarith
    have e1 : Real.log (1 / 20) = -Real.log 20 := by rw [one_div, Real.log_inv]
    have e2 : Real.log (1 - 1 / 20) = Real.log 19 - Real.log 20 := by
      rw [show (1 : ℝ) - 1 / 20 = 19 / 20 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    have e3 : h2 (1 / 20) = (Real.log 20 - 19 / 20 * Real.log 19) / Real.log 2 := by
      unfold h2
      rw [Real.logb, Real.logb, e1, e2]
      field_simp
      ring
    rw [e3, div_lt_iff₀ hl2]
    linarith
  · intro r hr
    have hr0 : 0 < r := by linarith
    have two : (0 : ℝ) < 2 := by norm_num
    have e1 : r * r ^ (-(76 / 5 : ℝ)) = r ^ (-(71 / 5 : ℝ)) := by
      rw [show (-(71 / 5 : ℝ)) = 1 + (-(76 / 5)) by norm_num, Real.rpow_add hr0, Real.rpow_one]
    have h1 : r ^ (-(71 / 5 : ℝ)) ≤ 2 ^ (-(71 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos two hr (by norm_num)
    have h3 : (3 : ℝ) ≤ 2 ^ (201 / 125 : ℝ) := by
      have e : ((2 : ℝ) ^ (201 / 125 : ℝ)) ^ (125 : ℕ) = (2 : ℝ) ^ (201 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two.le]
        norm_num
      have h : (3 : ℝ) ^ (125 : ℕ) ≤ ((2 : ℝ) ^ (201 / 125 : ℝ)) ^ (125 : ℕ) := by
        rw [e]; norm_num
      exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).mp h
    have e2 : (2 : ℝ) ^ (-(8 : ℝ)) =
        2 ^ (201 / 125 : ℝ) * (2 ^ (16 * (287 / 1000 : ℝ)) * 2 ^ (-(71 / 5 : ℝ))) := by
      rw [← Real.rpow_add two, ← Real.rpow_add two]
      norm_num
    have hX : 0 ≤ (2 : ℝ) ^ (16 * (287 / 1000 : ℝ)) * 2 ^ (-(71 / 5 : ℝ)) := by positivity
    calc (3 * r) * (2 : ℝ) ^ (16 * (287 / 1000 : ℝ)) * r ^ (-(76 / 5 : ℝ))
        = 3 * (2 : ℝ) ^ (16 * (287 / 1000 : ℝ)) * r ^ (-(71 / 5 : ℝ)) := by
          rw [← e1]; ring
      _ ≤ 3 * (2 : ℝ) ^ (16 * (287 / 1000 : ℝ)) * 2 ^ (-(71 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 ^ (201 / 125 : ℝ) * (2 ^ (16 * (287 / 1000 : ℝ)) * 2 ^ (-(71 / 5 : ℝ))) := by
          nlinarith [mul_le_mul_of_nonneg_right h3 hX]
      _ = (2 : ℝ) ^ (-(8 : ℝ)) := e2.symm
  · intro m
    have hq : (2 : ℝ) ^ (-(8 : ℝ)) = 1 / 256 := by
      rw [Real.rpow_neg (by norm_num), show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    rw [hq]
    have key : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((1 : ℝ) / 256) ^ (j + 1) =
        (1 - (1 / 256) ^ n) / 255 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [key]
    have : (0 : ℝ) < (1 / 256) ^ m := by positivity
    linarith

end Walks
