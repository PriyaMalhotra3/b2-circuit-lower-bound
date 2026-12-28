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
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.List.Chain

/-!
# W3: Entropy Inequalities, Kraft Reweighting, Word Reduction, and Contradiction

Proofs of the six `W3` specifications of `Challenge.lean`: the Gibbs inequality, the quadratic
lower bound on `1 - H₂`, Kraft reweighting with the thresholded charge bound, signed score
reversal, confluent turn-word reduction, and the `Merge-on-Empty` contradiction.
-/

@[expose] public section

namespace Walks

/-! ### W3: Entropy Inequalities, Kraft Reweighting, Word Reduction, and Contradiction -/

/-! #### Gibbs inequality -/

/-- Gibbs inequality: Shannon entropy is bounded above by any sub-probability cross-entropy. -/
theorem gibbs_entropy_ineq {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha0 : ∀ i : ι, 0 ≤ a i) (ha1 : ∑ i : ι, a i = 1)
    (hb0 : ∀ i : ι, 0 ≤ b i) (hb1 : ∑ i : ι, b i ≤ 1) (hsupp : ∀ i : ι, 0 < a i → 0 < b i) :
    binEntropy a ≤ crossEntropy a b := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : ∀ i, (a i - b i) / Real.log 2 ≤
      (if a i = 0 then 0 else a i * Real.logb 2 (1 / b i)) -
      (if a i = 0 then 0 else a i * Real.logb 2 (1 / a i)) := by
    intro i
    by_cases h : a i = 0
    · simp only [h, if_true, sub_self]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hb0 i]) hl.le
    · simp only [h, if_false]
      have ha : 0 < a i := lt_of_le_of_ne (ha0 i) (Ne.symm h)
      have hb : 0 < b i := hsupp i ha
      have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
      rw [Real.log_div hb.ne' ha.ne'] at h1
      have h2 : a i * (Real.log (b i) - Real.log (a i)) ≤ b i - a i := by
        have h3 := mul_le_mul_of_nonneg_left h1 ha.le
        have h4 : a i * (b i / a i - 1) = b i - a i := by
          field_simp
        linarith
      have e : a i * Real.logb 2 (1 / b i) - a i * Real.logb 2 (1 / a i) =
          a i * (Real.log (a i) - Real.log (b i)) / Real.log 2 := by
        simp only [Real.logb, one_div, Real.log_inv]
        ring
      rw [e, div_le_div_iff_of_pos_right hl]
      linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  rw [← Finset.sum_div] at hsum
  simp only [Finset.sum_sub_distrib, ha1] at hsum
  have h0 : 0 ≤ (1 - ∑ i, b i) / Real.log 2 := div_nonneg (by linarith) hl.le
  unfold binEntropy crossEntropy
  linarith

/-! #### Binary entropy -/

/-- Series lower bound `t² ≤ t (log(1 + t) - log(1 - t)) + log(1 - t²)` for `|t| < 1`. -/
theorem sq_le_log_series {t : ℝ} (ht : |t| < 1) :
    t ^ 2 ≤ t * (Real.log (1 + t) - Real.log (1 - t)) + Real.log (1 - t ^ 2) := by
  have ht2 : |t ^ 2| < 1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg t]
  have H := ((Real.hasSum_log_sub_log_of_abs_lt_one ht).mul_left t).sub
    (Real.hasSum_pow_div_log_of_abs_lt_one ht2)
  have hnn : ∀ j : ℕ, j ≠ 0 →
      0 ≤ t * (2 * (1 / (2 * (j : ℝ) + 1)) * t ^ (2 * j + 1)) -
        (t ^ 2) ^ (j + 1) / ((j : ℝ) + 1) := by
    intro j _
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e : t * (2 * (1 / (2 * (j : ℝ) + 1)) * t ^ (2 * j + 1)) -
        (t ^ 2) ^ (j + 1) / ((j : ℝ) + 1) =
        (t ^ 2) ^ (j + 1) * (2 / (2 * (j : ℝ) + 1) - 1 / ((j : ℝ) + 1)) := by
      rw [← pow_mul]
      ring
    rw [e]
    apply mul_nonneg (pow_nonneg (sq_nonneg t) _)
    rw [sub_nonneg, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have key := le_hasSum H 0 hnn
  norm_num at key
  nlinarith [key]

/-- Pinsker-type bound `2 (p - 1/2)² ≤ log 2 + p log p + (1 - p) log(1 - p)`. -/
theorem binary_kl_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    2 * (p - 1 / 2) ^ 2 ≤ Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p) := by
  have ht : |2 * p - 1| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have key := sq_le_log_series ht
  have hq : 0 < 1 - p := by linarith
  have e1 : 1 + (2 * p - 1) = 2 * p := by ring
  have e2 : 1 - (2 * p - 1) = 2 * (1 - p) := by ring
  have e3 : 1 - (2 * p - 1) ^ 2 = (2 * p) * (2 * (1 - p)) := by ring
  have h2p : (2 * p) ≠ 0 := by positivity
  have h2q : (2 * (1 - p)) ≠ 0 := by positivity
  rw [e1, e2, e3, Real.log_mul h2p h2q, Real.log_mul two_ne_zero hp0.ne',
    Real.log_mul two_ne_zero hq.ne'] at key
  nlinarith [key]

/-- Strong concavity of binary entropy and the `C_Q` transition saving bound. -/
theorem binary_entropy_concavity_cq_bound :
    (∀ p : ℝ, 0 < p → p < 1 → 2 * (p - 1 / 2) ^ 2 / Real.log 2 ≤ 1 - h2 p) ∧
    (∀ B_i B_j B_k t W_i : ℝ, 0 < W_i →
      0 < (B_i * B_j + t / 9) / W_i → (B_i * B_j + t / 9) / W_i < 1 →
      B_i * B_j + t / 9 + (B_i * B_k + t / 9) = W_i →
      B_i ^ 2 * (B_j - B_k) ^ 2 / (4 * W_i * Real.log 2) ≤
        W_i * (1 - h2 ((B_i * B_j + t / 9) / W_i)) / 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl' : Real.log 2 ≠ 0 := hl.ne'
  have c1 : ∀ p : ℝ, 0 < p → p < 1 → 2 * (p - 1 / 2) ^ 2 / Real.log 2 ≤ 1 - h2 p := by
    intro p hp0 hp1
    have e : 1 - h2 p =
        (Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 := by
      unfold h2 Real.logb
      field_simp
      ring
    rw [e, div_le_div_iff_of_pos_right hl]
    exact binary_kl_lower hp0 hp1
  refine ⟨c1, ?_⟩
  intro Bi Bj Bk t W hW h0 h1 hsum
  have key := c1 _ h0 h1
  have hW' : W ≠ 0 := hW.ne'
  have hq : (Bi * Bj + t / 9) / W - 1 / 2 = Bi * (Bj - Bk) / (2 * W) := by
    rw [div_sub' hW', div_eq_div_iff (by positivity) (by positivity), ← hsum]
    ring
  have e : Bi ^ 2 * (Bj - Bk) ^ 2 / (4 * W * Real.log 2) =
      W / 2 * (2 * ((Bi * Bj + t / 9) / W - 1 / 2) ^ 2 / Real.log 2) := by
    rw [hq]
    field_simp
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ W / 2)
  linarith

/-! #### Kraft reweighting and charge bound -/

/-- Empty-run Kraft reweighting and thresholded log-charge bound. -/
theorem unified_kraft_reweight_and_charge_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    (∀ (eps : Ω) (P : Ω → ℝ) (r_rem : ℝ) (ell : Ω → ℝ),
      (∀ w : Ω, 0 ≤ P w) → ∑ w : Ω, P w = 1 → P eps < 1 →
      0 ≤ r_rem → r_rem ≤ 1 → ell eps ≤ 0 →
      ∑ w ∈ Finset.univ.erase eps, P w * ((2 : ℝ) ^ ell w - 1) ≤ 0 →
      let κ := (1 - r_rem * P eps) / (1 - P eps)
      let Prw := fun w => if w = eps then r_rem * P eps else κ * P w
      ∑ w : Ω, Prw w = 1 ∧ (∀ w : Ω, 0 ≤ Prw w) ∧ ∑ w : Ω, Prw w * (2 : ℝ) ^ ell w ≤ 1) ∧
    (∀ (P phat b phi f : Ω → ℝ) (K : ℝ),
      (∀ w : Ω, 0 ≤ P w) → ∑ w : Ω, P w = 1 →
      (∀ w : Ω, 0 ≤ phat w) → (∀ w : Ω, phat w ≤ P w) →
      (∀ w : Ω, b w = (2 : ℝ) ^ ((phi w - f w) / 16 - K)) →
      let u := fun w => max (phat w) (b w)
      let Z := ∑ w : Ω, u w
      let d := 1 - ∑ w : Ω, phat w
      let c := fun w => Real.logb 2 (1 / u w) + (phi w - f w) / 16
      (∀ w : Ω, c w ≤ K) ∧
      binEntropy P ≤ Real.logb 2 Z + ∑ w : Ω, phat w * c w + K * d -
        (∑ w : Ω, P w * phi w) / 16 + (∑ w : Ω, P w * f w) / 16) := by
  have hsplit : ∀ (eps : Ω) (g : Ω → ℝ),
      ∑ w, g w = g eps + ∑ w ∈ Finset.univ.erase eps, g w := fun eps g =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ eps)).symm
  refine ⟨?_, ?_⟩
  · intro eps P r ell hP0 hP1 hPe hr0 hr1 hell hK κ Prw
    have hpos : 0 < 1 - P eps := by linarith
    have hne : (1 - P eps) ≠ 0 := hpos.ne'
    have hErase : ∑ w ∈ Finset.univ.erase eps, P w = 1 - P eps := by
      rw [← hP1, hsplit eps P]
      ring
    have hκ : κ * (1 - P eps) = 1 - r * P eps := by
      change (1 - r * P eps) / (1 - P eps) * (1 - P eps) = _
      exact div_mul_cancel₀ _ hne
    have hκ0 : 0 ≤ κ := by
      change 0 ≤ (1 - r * P eps) / (1 - P eps)
      exact div_nonneg (by nlinarith [hP0 eps]) hpos.le
    have hPe' : Prw eps = r * P eps := by simp [Prw]
    have hPw : ∀ w, w ≠ eps → Prw w = κ * P w := fun w hw => by simp [Prw, hw]
    have hsum1 : ∑ w, Prw w = 1 := by
      rw [hsplit eps Prw, hPe']
      have : ∑ w ∈ Finset.univ.erase eps, Prw w = κ * (1 - P eps) := by
        rw [← hErase, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun w hw => hPw w (Finset.ne_of_mem_erase hw))
      rw [this, hκ]
      ring
    refine ⟨hsum1, ?_, ?_⟩
    · intro w
      by_cases hw : w = eps
      · rw [hw, hPe']
        exact mul_nonneg hr0 (hP0 eps)
      · rw [hPw w hw]
        exact mul_nonneg hκ0 (hP0 w)
    · have h1 : ∑ w, Prw w * (2 : ℝ) ^ ell w =
          ∑ w, Prw w + ∑ w, Prw w * ((2 : ℝ) ^ ell w - 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun w _ => by ring)
      have h2 : ∑ w, Prw w * ((2 : ℝ) ^ ell w - 1) ≤ 0 := by
        rw [hsplit eps (fun w => Prw w * ((2 : ℝ) ^ ell w - 1))]
        have e : ∑ w ∈ Finset.univ.erase eps, Prw w * ((2 : ℝ) ^ ell w - 1) =
            κ * ∑ w ∈ Finset.univ.erase eps, P w * ((2 : ℝ) ^ ell w - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun w hw => ?_)
          rw [hPw w (Finset.ne_of_mem_erase hw)]
          ring
        rw [e, hPe']
        have h3 : (2 : ℝ) ^ ell eps ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hell
        have h4 : r * P eps * ((2 : ℝ) ^ ell eps - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr0 (hP0 eps)) (by linarith)
        have h5 : κ * ∑ w ∈ Finset.univ.erase eps, P w * ((2 : ℝ) ^ ell w - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hκ0 hK
        linarith
      rw [h1, hsum1]
      linarith
  · intro P phat b phi f K hP0 hP1 hph0 hphP hb u Z d c
    have hbpos : ∀ w, 0 < b w := fun w => by
      rw [hb w]
      exact Real.rpow_pos_of_pos two_pos _
    have hbu : ∀ w, b w ≤ u w := fun w => le_max_right (phat w) (b w)
    have hupos : ∀ w, 0 < u w := fun w => lt_of_lt_of_le (hbpos w) (hbu w)
    have hcK : ∀ w, c w ≤ K := by
      intro w
      have h1 : Real.logb 2 (b w) ≤ Real.logb 2 (u w) :=
        Real.logb_le_logb_of_le one_lt_two (hbpos w) (hbu w)
      rw [hb w, Real.logb_rpow two_pos (by norm_num)] at h1
      change Real.logb 2 (1 / u w) + (phi w - f w) / 16 ≤ K
      rw [one_div, Real.logb_inv]
      linarith
    refine ⟨hcK, ?_⟩
    have hne : (Finset.univ : Finset Ω).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      rw [hc, Finset.sum_empty] at hP1
      exact zero_ne_one hP1
    have hZpos : 0 < Z := Finset.sum_pos (fun w _ => hupos w) hne
    have hG := gibbs_entropy_ineq P (fun w => u w / Z) hP0 hP1
      (fun w => (div_pos (hupos w) hZpos).le)
      (by rw [← Finset.sum_div]; exact (div_self hZpos.ne').le)
      (fun w _ => div_pos (hupos w) hZpos)
    have hCE : crossEntropy P (fun w => u w / Z) =
        ∑ w, P w * (Real.logb 2 Z + c w - (phi w - f w) / 16) := by
      unfold crossEntropy
      refine Finset.sum_congr rfl (fun w _ => ?_)
      split_ifs with h
      · rw [h, zero_mul]
      · congr 1
        change Real.logb 2 (1 / (u w / Z)) =
          Real.logb 2 Z + (Real.logb 2 (1 / u w) + (phi w - f w) / 16) - (phi w - f w) / 16
        rw [one_div_div, Real.logb_div hZpos.ne' (hupos w).ne', one_div, Real.logb_inv]
        ring
    have hsum : ∑ w, P w * (Real.logb 2 Z + c w - (phi w - f w) / 16) =
        Real.logb 2 Z + ∑ w, P w * c w - (∑ w, P w * phi w) / 16 +
          (∑ w, P w * f w) / 16 := by
      have e : ∀ w, P w * (Real.logb 2 Z + c w - (phi w - f w) / 16) =
          Real.logb 2 Z * P w + P w * c w - P w * phi w / 16 + P w * f w / 16 :=
        fun w => by ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_div, hP1, mul_one]
    have hPc : ∑ w, P w * c w ≤ ∑ w, phat w * c w + K * d := by
      have hd : d = ∑ w, (P w - phat w) := by
        change 1 - ∑ w, phat w = _
        rw [Finset.sum_sub_distrib, hP1]
      rw [hd, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun w _ => by nlinarith [hcK w, hphP w])
    rw [hCE, hsum] at hG
    linarith

/-! #### Signed excursion scores -/

/-- The alternating score is linear in the starting sign. -/
theorem signedScoreAux_smul (P : Fin 3 → ℤ) :
    ∀ (w : List (Fin 3)) (sgn : ℤ), signedScoreAux P sgn w = sgn * signedScoreAux P 1 w
  | [], sgn => by simp [signedScoreAux]
  | [_], sgn => by simp [signedScoreAux]
  | a :: b :: rest, sgn => by
    rw [signedScoreAux.eq_3, signedScoreAux.eq_3, signedScoreAux_smul P (b :: rest) (-sgn),
      signedScoreAux_smul P (b :: rest) (-1)]
    ring

/-- Appending one more vertex adds a signed increment. -/
theorem signedScoreAux_snoc (P : Fin 3 → ℤ) (x y : Fin 3) :
    ∀ (l : List (Fin 3)) (sgn : ℤ), signedScoreAux P sgn (l ++ [x, y]) =
      signedScoreAux P sgn (l ++ [x]) + sgn * (-1) ^ l.length * (P y - P x)
  | [], sgn => by
    simp only [List.nil_append, signedScoreAux, List.length_nil, pow_zero]
    ring
  | [a], sgn => by
    simp only [List.cons_append, List.nil_append, signedScoreAux, List.length_cons,
      List.length_nil]
    ring
  | a :: b :: rest, sgn => by
    have ih := signedScoreAux_snoc P x y (b :: rest) (-sgn)
    simp only [List.length_cons] at ih
    change sgn * (P b - P a) + signedScoreAux P (-sgn) ((b :: rest) ++ [x, y]) =
      sgn * (P b - P a) + signedScoreAux P (-sgn) ((b :: rest) ++ [x]) +
        sgn * (-1) ^ (rest.length + 1 + 1) * (P y - P x)
    rw [ih]
    ring

/-- Reversal multiplies the signed score by `(-1)^(length - 1)`. -/
theorem signedScoreAux_reverse (P : Fin 3 → ℤ) :
    ∀ w : List (Fin 3),
      signedScoreAux P 1 w.reverse = (-1) ^ (w.length - 1) * signedScoreAux P 1 w
  | [] => by simp [signedScoreAux]
  | [_] => by simp [signedScoreAux]
  | a :: b :: rest => by
    have ih := signedScoreAux_reverse P (b :: rest)
    have hrev : (a :: b :: rest).reverse = rest.reverse ++ [b, a] := by simp
    have hrev2 : rest.reverse ++ [b] = (b :: rest).reverse := by simp
    rw [hrev, signedScoreAux_snoc, hrev2, ih, signedScoreAux.eq_3,
      signedScoreAux_smul P (b :: rest) (-1)]
    simp only [List.length_cons, List.length_reverse, Nat.add_sub_cancel]
    ring

/-- Signed excursion score reversal, nonzero tie-breaker, and score telescoping. -/
theorem signed_turn_score_reversal_and_telescoping :
    (∀ (P : Fin 3 → ℤ) (w : List (Fin 3)) (n : ℕ),
      w.length = n + 1 → signedScore P w.reverse = (-1 : ℤ) ^ n * signedScore P w) ∧
    (∀ a b c : Fin 3, a ≠ b → b ≠ c →
      potentialV b - potentialV a ≠ 0 ∧
        (potentialV b - potentialV a) - (potentialV c - potentialV b) ≠ 0) ∧
    (∀ (P : Fin 3 → ℤ) (a b c : Fin 3) (s : ℤ),
      s * (P b - P a) + s * (P c - P b) = s * (P c - P a)) := by
  refine ⟨?_, by decide, fun P a b c s => by ring⟩
  intro P w n hn
  unfold signedScore
  rw [signedScoreAux_reverse, hn, Nat.add_sub_cancel]

/-! #### Turn-word reduction -/

/-- `IsAlternating` agrees with `List.IsChain` for distinct consecutive signs. -/
theorem isAlternating_iff_isChain :
    ∀ l : List Turn, IsAlternating l ↔ l.IsChain (fun a b => a.1 ≠ b.1)
  | [] => by simp [IsAlternating]
  | [_] => by simp [IsAlternating]
  | a :: b :: rest => by
    simp only [IsAlternating, List.isChain_cons_cons, isAlternating_iff_isChain (b :: rest)]

/-- Alternation is preserved by reversal. -/
theorem isAlternating_reverse (l : List Turn) (h : IsAlternating l) :
    IsAlternating l.reverse := by
  rw [isAlternating_iff_isChain] at h ⊢
  rw [List.isChain_reverse]
  exact List.IsChain.imp (fun _ _ hab => Ne.symm hab) h

/-- Alternation passes to the tail. -/
theorem isAlternating_tail {a : Turn} {l : List Turn} (h : IsAlternating (a :: l)) :
    IsAlternating l := by
  match l, h with
  | [], _ => simp [IsAlternating]
  | _ :: _, h =>
    simp only [IsAlternating] at h
    exact h.2

/-- `pushTurn` preserves alternation of the stack. -/
theorem isAlternating_pushTurn (stk : List Turn) (t : Turn) (h : IsAlternating stk) :
    IsAlternating (pushTurn stk t) := by
  match stk, h with
  | [], _ => simp [pushTurn, IsAlternating]
  | (s, d) :: rest, h =>
    simp only [pushTurn]
    split_ifs with h1 h2
    · exact isAlternating_tail h
    · cases rest with
      | nil => simp [IsAlternating]
      | cons b rest' =>
        simp only [IsAlternating] at h ⊢
        exact h
    · simp only [IsAlternating]
      exact ⟨fun e => h1 e.symm, h⟩

/-- `pushTurn` grows the stack by at most one. -/
theorem length_pushTurn (stk : List Turn) (t : Turn) :
    (pushTurn stk t).length ≤ stk.length + 1 := by
  match stk with
  | [] => simp [pushTurn]
  | (s, d) :: rest =>
    simp only [pushTurn]
    split_ifs <;> simp only [List.length_cons] <;> omega

/-- Folding `pushTurn` grows the stack by at most the word length. -/
theorem length_foldl_pushTurn :
    ∀ (u stk : List Turn), (u.foldl pushTurn stk).length ≤ stk.length + u.length
  | [], stk => by simp
  | t :: u, stk => by
    simp only [List.foldl_cons, List.length_cons]
    have h1 := length_foldl_pushTurn u (pushTurn stk t)
    have h2 := length_pushTurn stk t
    omega

/-- Folding `pushTurn` preserves alternation. -/
theorem isAlternating_foldl :
    ∀ (u stk : List Turn), IsAlternating stk → IsAlternating (u.foldl pushTurn stk)
  | [], _, h => h
  | t :: u, stk, h => isAlternating_foldl u _ (isAlternating_pushTurn stk t h)

/-- Pushing a turn of opposite sign onto an alternating stack just conses it. -/
theorem pushTurn_of_alt (x : Turn) :
    ∀ L : List Turn, IsAlternating (x :: L) → pushTurn L x = x :: L
  | [], _ => rfl
  | (s, d) :: rest, h => by
    simp only [IsAlternating] at h
    simp only [pushTurn]
    rw [if_neg (fun e => h.1 e.symm)]

/-- Re-reducing an alternating stack reproduces it. -/
theorem foldl_reverse_of_alt :
    ∀ (S R : List Turn), IsAlternating (S ++ R) → S.reverse.foldl pushTurn R = S ++ R
  | [], _, _ => rfl
  | x :: S, R, h => by
    have h' : IsAlternating (x :: (S ++ R)) := h
    rw [List.reverse_cons, List.foldl_append, foldl_reverse_of_alt S R (isAlternating_tail h')]
    exact pushTurn_of_alt x (S ++ R) h'

/-- Displacement is additive. -/
theorem wordDisp_append (a b : List Turn) : wordDisp (a ++ b) = wordDisp a + wordDisp b := by
  simp [wordDisp]

/-- Charge score is additive along concatenation. -/
theorem turnScore_append (P : ZMod 3 → ℤ) :
    ∀ (c : ZMod 3) (a b : List Turn),
      turnScore P c (a ++ b) = turnScore P c a + turnScore P (c + wordDisp a) b
  | c, [], b => by simp [turnScore, wordDisp]
  | c, (s, d) :: rest, b => by
    rw [List.cons_append, turnScore, turnScore, turnScore_append P (c + d.val) rest b]
    have e : c + d.val + wordDisp rest = c + wordDisp ((s, d) :: rest) := by
      simp only [wordDisp, List.map_cons, List.sum_cons]
      ring
    rw [e]
    ring

/-- Two consecutive equal-sign turns telescope. -/
theorem turnScore_pair (P : ZMod 3 → ℤ) (c : ZMod 3) (s : Bool) (d e : {x : ZMod 3 // x ≠ 0}) :
    turnScore P c [(s, d), (s, e)] =
      (if s then -1 else 1) * (P (c + (d.val + e.val)) - P c) := by
  simp only [turnScore, add_assoc]
  ring

/-- One `pushTurn` step preserves displacement and charge score. -/
theorem pushTurn_equiv (P : ZMod 3 → ℤ) (stk : List Turn) (t : Turn) :
    wordDisp (pushTurn stk t).reverse = wordDisp (stk.reverse ++ [t]) ∧
    ∀ c, turnScore P c (pushTurn stk t).reverse = turnScore P c (stk.reverse ++ [t]) := by
  match stk, t with
  | [], t => simp [pushTurn]
  | (s, d) :: rest, (b, e) =>
    have hr : ((s, d) :: rest).reverse ++ [(s, e)] = rest.reverse ++ [(s, d), (s, e)] := by
      simp
    simp only [pushTurn]
    split_ifs with h1 h2
    · subst h1
      rw [hr]
      refine ⟨?_, fun c => ?_⟩
      · rw [wordDisp_append]
        simp only [wordDisp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero]
        rw [h2, add_zero]
      · rw [turnScore_append, turnScore_pair]
        rw [h2, add_zero, sub_self, mul_zero, add_zero]
    · subst h1
      rw [hr]
      refine ⟨?_, fun c => ?_⟩
      · rw [List.reverse_cons, wordDisp_append, wordDisp_append]
        simp [wordDisp]
      · rw [List.reverse_cons, turnScore_append, turnScore_append, turnScore_pair]
        simp [turnScore]
    · exact ⟨by simp, fun c => by simp⟩

/-- Folding `pushTurn` preserves displacement and charge score. -/
theorem foldl_equiv (P : ZMod 3 → ℤ) :
    ∀ (u stk : List Turn),
      wordDisp (u.foldl pushTurn stk).reverse = wordDisp (stk.reverse ++ u) ∧
      ∀ c, turnScore P c (u.foldl pushTurn stk).reverse = turnScore P c (stk.reverse ++ u)
  | [], stk => by simp
  | t :: u, stk => by
    obtain ⟨ih1, ih2⟩ := foldl_equiv P u (pushTurn stk t)
    obtain ⟨h1, h2⟩ := pushTurn_equiv P stk t
    have e : stk.reverse ++ t :: u = (stk.reverse ++ [t]) ++ u := by simp
    rw [List.foldl_cons, e]
    refine ⟨?_, fun c => ?_⟩
    · rw [ih1, wordDisp_append, wordDisp_append, h1]
    · rw [ih2, turnScore_append P c (pushTurn stk t).reverse u,
        turnScore_append P c (stk.reverse ++ [t]) u, h2, h1]

/-- Confluent alternating turn-word reduction preserves displacement and exact charge score. -/
theorem word_reduction_confluent_and_score_preserving
    (P : ZMod 3 → ℤ) (c : ZMod 3) (u v : List Turn) :
    IsAlternating (reduceWord u) ∧
    (reduceWord u).length ≤ u.length ∧
    reduceWord (reduceWord u) = reduceWord u ∧
    reduceWord (u ++ v) = reduceWord (reduceWord u ++ v) ∧
    wordDisp (reduceWord u) = wordDisp u ∧
    turnScore P c (reduceWord u) = turnScore P c u := by
  have hA : IsAlternating (u.foldl pushTurn []) :=
    isAlternating_foldl u [] (by simp [IsAlternating])
  have hS : (u.foldl pushTurn []).reverse.foldl pushTurn [] = u.foldl pushTurn [] := by
    have h := foldl_reverse_of_alt (u.foldl pushTurn []) [] (by rwa [List.append_nil])
    rwa [List.append_nil] at h
  obtain ⟨h1, h2⟩ := foldl_equiv P u []
  simp only [List.reverse_nil, List.nil_append] at h1 h2
  refine ⟨isAlternating_reverse _ hA, ?_, ?_, ?_, h1, h2 c⟩
  · unfold reduceWord
    rw [List.length_reverse]
    simpa using length_foldl_pushTurn u []
  · unfold reduceWord
    rw [hS]
  · unfold reduceWord
    rw [List.foldl_append, List.foldl_append, hS]

/-! #### Merge-on-Empty and the final contradiction -/

/-- Eligible empty runs are not adjacent or at distance two. -/
theorem eligibleEmpty_not_near (isEmpty : ℕ → Bool) (k : ℕ) (h : EligibleEmpty isEmpty k) :
    ¬ EligibleEmpty isEmpty (k + 1) ∧ ¬ EligibleEmpty isEmpty (k + 2) := by
  obtain ⟨_, hk, _, _, hk1⟩ := h
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · obtain ⟨_, h1, _, _, _⟩ := h'
    rw [hk1] at h1
    simp at h1
  · obtain ⟨_, _, h2, _, _⟩ := h'
    rw [Nat.add_sub_cancel, hk] at h2
    simp at h2

/-- A linear-minus-logarithmic lower bound cannot hold for all `s ≥ 2`. -/
theorem linear_log_contradiction {γG h_net C_const C_log : ℝ} (hh : h_net < γG)
    (hL : 0 ≤ C_log)
    (H : ∀ s : ℕ, 2 ≤ s → (s : ℝ) * γG ≤ C_const +
      (h_net * (s : ℝ) + C_log * Real.logb 2 s) / (1 - 1 / (s : ℝ))) : False := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδ : 0 < γG - h_net := by linarith
  have hB : 0 ≤ 2 * C_log / Real.log 2 := div_nonneg (by linarith) hl.le
  have hA : 0 ≤ |γG| + |C_const| := by positivity
  obtain ⟨N, hN⟩ :=
    exists_nat_gt ((|γG| + |C_const| + 2 * C_log / Real.log 2) / (γG - h_net) + 2)
  have hq : 0 ≤ (|γG| + |C_const| + 2 * C_log / Real.log 2) / (γG - h_net) :=
    div_nonneg (by linarith) hδ.le
  have hx2 : (2 : ℝ) ≤ N := by linarith
  have hN2 : 2 ≤ N * N := by
    have : 2 ≤ N := by exact_mod_cast hx2
    nlinarith
  have hs := H (N * N) hN2
  rw [Nat.cast_mul] at hs
  set x : ℝ := (N : ℝ) with hxdef
  have hxpos : 0 < x := by linarith
  have hxx : 0 < x * x := mul_pos hxpos hxpos
  have hxd : |γG| + |C_const| + 2 * C_log / Real.log 2 < x * (γG - h_net) := by
    have h1 : (|γG| + |C_const| + 2 * C_log / Real.log 2) / (γG - h_net) < x := by linarith
    rwa [div_lt_iff₀ hδ] at h1
  have hlg : C_log * Real.logb 2 (x * x) ≤ 2 * C_log / Real.log 2 * x := by
    have h1 : Real.logb 2 (x * x) ≤ 2 * x / Real.log 2 := by
      rw [Real.logb, Real.log_mul hxpos.ne' hxpos.ne', div_le_div_iff_of_pos_right hl]
      linarith [Real.log_le_sub_one_of_pos hxpos]
    calc C_log * Real.logb 2 (x * x) ≤ C_log * (2 * x / Real.log 2) :=
          mul_le_mul_of_nonneg_left h1 hL
      _ = 2 * C_log / Real.log 2 * x := by ring
  have hD0 : 0 < 1 - 1 / (x * x) := by
    have : 1 / (x * x) < 1 := by
      rw [div_lt_one hxx]
      nlinarith
    linarith
  have hD1 : 1 - 1 / (x * x) ≤ 1 := by
    have : 0 < 1 / (x * x) := div_pos one_pos hxx
    linarith
  have hxD : x * x * (1 - 1 / (x * x)) = x * x - 1 := by
    rw [mul_sub, mul_one, mul_one_div_cancel hxx.ne']
  have hs' : (x * x * γG - C_const) * (1 - 1 / (x * x)) ≤
      h_net * (x * x) + C_log * Real.logb 2 (x * x) := by
    rw [← le_div_iff₀ hD0]
    linarith
  have e : (x * x * γG - C_const) * (1 - 1 / (x * x)) =
      γG * (x * x - 1) - C_const * (1 - 1 / (x * x)) := by
    rw [← hxD]
    ring
  have hCD : C_const * (1 - 1 / (x * x)) ≤ |C_const| := by
    calc C_const * (1 - 1 / (x * x)) ≤ |C_const| * (1 - 1 / (x * x)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hD0.le
      _ ≤ |C_const| := mul_le_of_le_one_right (abs_nonneg _) hD1
  have hγ : γG ≤ |γG| := le_abs_self _
  rw [e] at hs'
  nlinarith [mul_lt_mul_of_pos_left hxd hxpos, mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1) hA]

/-- Disjointness of `Merge-on-Empty` edits, telescoping code cost, certified gap, and the
`s → ∞` contradiction. -/
theorem merge_on_empty_disjointness_and_contradiction :
    (∀ (isEmpty : ℕ → Bool) (k : ℕ), EligibleEmpty isEmpty k →
      ¬ EligibleEmpty isEmpty (k + 1) ∧ ¬ EligibleEmpty isEmpty (k + 2)) ∧
    (∀ (isEmpty : ℕ → Bool) (k₁ k₂ : ℕ), EligibleEmpty isEmpty k₁ →
      EligibleEmpty isEmpty k₂ → k₁ < k₂ → k₁ + 1 < k₂ - 1) ∧
    (∀ (Code : ℕ → ℝ) (n : ℕ),
      Code n - Code 0 = ∑ k ∈ Finset.range n, (Code (k + 1) - Code k)) ∧
    ((3480193354576 / 10 ^ 12 : ℝ) < (gammaBound : ℝ) * (3877189462686 / 10 ^ 12 : ℝ)) ∧
    (∀ {γG h_net C_const C_log : ℝ}, h_net < γG → 0 ≤ C_log →
      (∀ s : ℕ, 2 ≤ s → (s : ℝ) * γG ≤ C_const +
        (h_net * (s : ℝ) + C_log * Real.logb 2 s) / (1 - 1 / (s : ℝ))) → False) := by
  refine ⟨eligibleEmpty_not_near, ?_, fun Code n => (Finset.sum_range_sub Code n).symm, ?_,
    fun hh hL H => linear_log_contradiction hh hL H⟩
  · intro isEmpty k₁ k₂ h1 h2 hlt
    by_contra hcon
    have : k₂ = k₁ + 1 ∨ k₂ = k₁ + 2 := by omega
    rcases this with rfl | rfl
    · exact (eligibleEmpty_not_near isEmpty k₁ h1).1 h2
    · exact (eligibleEmpty_not_near isEmpty k₁ h1).2 h2
  · norm_num [gammaBound]

end Walks
