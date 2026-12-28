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
# Trusted Specifications for Walks, `CAT(0)` Barycenters, and Entropy (`W1–W3`)

All 18 theorem specifications audited by `comparator_test` against `Walks.*`.
-/

@[expose] public section

namespace Walks

/-! ### W1: Gate Factorization, Behrend Sphere, Graph Expansion, and Thresholds -/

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
  sorry

/-- Base-`2l` Behrend digit vectors inject into `ℕ`, constant-norm classes are `3`-AP-free, and
some norm class has cardinality `≥ l^l / (l^3 + 1)` (`walks.md §1`). -/
theorem behrend_sphere_no_3ap_and_card {l : ℕ} (hl : 1 ≤ l) :
    Function.Injective (digitVecToNat l) ∧
    (∀ s : ℕ, ∀ u ∈ behrendClass l s, ∀ v ∈ behrendClass l s, ∀ w ∈ behrendClass l s,
      digitVecToNat l u + digitVecToNat l w = 2 * digitVecToNat l v → u = v ∧ v = w) ∧
    (∃ s : ℕ, s ≤ l ^ 3 ∧ l ^ l ≤ (l ^ 3 + 1) * (behrendClass l s).card) := by
  sorry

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
  sorry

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
  sorry

/-- Exact threshold `(3 cBound)^2 * gammaBound < 1` and existence of valid `(A, k, ε, b)`
schedule (`walks.md §5`). -/
theorem c_gamma_threshold_strict :
    (3 * cBound) ^ 2 * gammaBound < 1 ∧
    (∃ (A k : ℕ) (ε : ℝ), 65536 ≤ A ∧ 9 ≤ k ∧ 0 < ε ∧ ε < 1 ∧
      ∀ t : ℕ, 1 ≤ t → ∃ b : ℕ, 3 ≤ b ∧ t ∣ b ∧
        (gammaBound : ℝ) * (3 * (cBound : ℝ) * (1 + 64 / (A : ℝ)) *
          (1 + (2 : ℝ) ^ (k * t) / ((k : ℝ) * (b : ℝ))) /
            ((1 - ε) * (1 - 2 / Real.sqrt k))) ^ 2 < 1) := by
  sorry

/-- Union-bound numerical certificates for `1/20`-balancing expanders (`walks.md §2`). -/
theorem balancing_graph_expansion_constants :
    20 ^ 1000 < 2 ^ 287 * 19 ^ 950 ∧
    6 ^ 125 < 2 ^ 326 ∧
    h2 (1 / 20) < 287 / 1000 ∧
    (∀ r : ℝ, 2 ≤ r →
      (3 * r) * (2 : ℝ) ^ (16 * (287 / 1000 : ℝ)) * r ^ (-(76 / 5 : ℝ)) ≤ (2 : ℝ) ^ (-(8 : ℝ))) ∧
    (∀ m : ℕ, ∑ j ∈ Finset.range m, ((2 : ℝ) ^ (-(8 : ℝ))) ^ (j + 1) < 1) := by
  sorry

/-! ### W2: `CAT(0)` Barycenters, Walk Doubling, and Cubic Core Green Function -/

/-- `CAT(0)` barycenter variance inequality: `d(z, b)^2 + E[d(b, X)^2] ≤ E[d(z, X)^2]`
(`walks.md §3`). -/
theorem cat0_barycenter_variance_ineq {X ι : Type*} [Cat0GeodesicSpace X] [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i : ι, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1)
    (x : ι → X) (b : X) (hb : IsWeightedBarycenter w x b) (z : X) :
    dist z b ^ 2 + ∑ i : ι, w i * dist b (x i) ^ 2 ≤ ∑ i : ι, w i * dist z (x i) ^ 2 := by
  sorry

/-- Clamped geodesic step progress inequality (`walks.md` eq. (16)). -/
theorem cat0_iterative_move_eq16 {X : Type*} [Cat0GeodesicSpace X]
    (yPrev xI z : X) {u : ℝ} (hu : 0 < u) :
    let D := dist yPrev xI
    let a := dist z xI
    let yNext := if u ≤ D then Cat0GeodesicSpace.seg yPrev xI (u / D) else xI
    2 * u * (D - a) ≤ dist yPrev z ^ 2 - dist yNext z ^ 2 + u ^ 2 := by
  sorry

/-- Four-point `CAT(0)` quadrilateral inequality and coupled-barycenter contractivity
(`walks.md §5`). -/
theorem cat0_four_point_and_coupled_barycenter {X ι : Type*} [Cat0GeodesicSpace X] [Fintype ι] :
    (∀ x y a b : X,
      dist x b ^ 2 + dist y a ^ 2 - dist x a ^ 2 - dist y b ^ 2 ≤ 2 * dist x y * dist a b) ∧
    (∀ (w : ι → ℝ) (_ : ∀ i : ι, 0 ≤ w i) (_ : ∑ i : ι, w i = 1)
        (x y : ι → X) (a b : X),
      IsWeightedBarycenter w x a → IsWeightedBarycenter w y b →
      dist a b ≤ ∑ i : ι, w i * dist (x i) (y i)) := by
  sorry

/-- Midpoint energy inequality `E_U(m_g) + u ‖x^{g+1} - x^g‖_2^2 ≤ q_g` (`walks.md` (19)). -/
theorem walk_midpoint_energy_eq19 {X V : Type*} [Cat0GeodesicSpace X] [Fintype V]
    (hV : Nonempty V) (U : V → V → ℝ) (hU : IsSymStoch U) (x xNext : V → X)
    (hNext : ∀ i : V, IsWeightedBarycenter (U i) x (xNext i))
    {u : ℝ} (hu : ∀ i : V, u ≤ U i i) :
    let q₀ := (∑ i : V, ∑ j : V, U i j * dist (xNext i) (x j) ^ 2) / (Fintype.card V : ℝ)
    let m := fun i => Cat0GeodesicSpace.seg (x i) (xNext i) (1 / 2)
    q₀ + meanSqDist xNext x ≤ kernelEnergy U x ∧
      kernelEnergy U m + u * meanSqDist xNext x ≤ q₀ := by
  sorry

/-- Walk power doubling lower bound `2 E_{Q_s}(m) ≤ E_{Q_{2s}}(y)` (`proof.md §D`). -/
theorem walk_power_doubling_ineq {X V : Type*} [Cat0GeodesicSpace X] [Fintype V]
    (hV : Nonempty V) (A : V → V → ℝ) (hA : IsDoublyStoch A) (y μA yNext : V → X)
    (hμA : ∀ i : V, IsWeightedBarycenter (A i) y (μA i)) :
    let B : V → V → ℝ := fun i j => A j i
    let Q : V → V → ℝ := fun i j => (A i j + B i j) / 2
    let Q2 : V → V → ℝ := fun u v => ∑ i : V, A i u * B i v
    let m := fun i => Cat0GeodesicSpace.seg (y i) (yNext i) (1 / 2)
    (∀ i : V, IsWeightedBarycenter (Q i) y (yNext i)) →
      2 * kernelEnergy Q m ≤ kernelEnergy Q2 y ∧ meanSqDist m y ≤ kernelEnergy Q y / 4 := by
  sorry

/-- Exact cubic-core tree Green function identities and marker-arm energy inequality
(`walks.md §6`, eq. (24)). -/
theorem tree_green_function_and_return_kernel {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let lam := lambdaParam r
    let u := r / 2
    let G0 := 1 / (3 * (1 + lam) - 3 * lam * u)
    let h0 := h0Param r
    let g := gParam r
    3 * (1 + lam) * u = lam * (1 + 2 * u ^ 2) ∧
    G0 * (1 + u) = (1 - r) / 3 ∧
    (∀ n : ℕ, 1 ≤ n →
      2 ^ (n + 1) * (G0 * (1 + u) ^ 2 * u ^ (n - 1) / 2) = h0 * ((1 - r) * r ^ (n - 1))) ∧
    9 * lam / (h0 * (1 + 2 * lam)) = g ∧
    (∀ A₁ A₂ E2 q : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → 0 ≤ E2 →
      2 * A₁ + lam * A₂ ≤ h0 * q → 3 * E2 ≤ 2 * Real.sqrt A₁ + Real.sqrt A₂ →
      g * E2 ^ 2 ≤ q) := by
  sorry

/-! ### W3: Entropy Bounds, Kraft Reweighting, Word Reduction, and Contradiction -/

/-- Gibbs inequality: Shannon entropy is bounded above by any sub-probability cross-entropy
(`proof.md §E §W`). -/
theorem gibbs_entropy_ineq {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha0 : ∀ i : ι, 0 ≤ a i) (ha1 : ∑ i : ι, a i = 1)
    (hb0 : ∀ i : ι, 0 ≤ b i) (hb1 : ∑ i : ι, b i ≤ 1) (hsupp : ∀ i : ι, 0 < a i → 0 < b i) :
    binEntropy a ≤ crossEntropy a b := by
  sorry

/-- Strong concavity of binary entropy `-H₂'' ≥ 4 / ln 2` and `C_Q` transition saving bound
(`proof.md §E §E`). -/
theorem binary_entropy_concavity_cq_bound :
    (∀ p : ℝ, 0 < p → p < 1 → 2 * (p - 1 / 2) ^ 2 / Real.log 2 ≤ 1 - h2 p) ∧
    (∀ B_i B_j B_k t W_i : ℝ, 0 < W_i →
      0 < (B_i * B_j + t / 9) / W_i → (B_i * B_j + t / 9) / W_i < 1 →
      B_i * B_j + t / 9 + (B_i * B_k + t / 9) = W_i →
      B_i ^ 2 * (B_j - B_k) ^ 2 / (4 * W_i * Real.log 2) ≤
        W_i * (1 - h2 ((B_i * B_j + t / 9) / W_i)) / 2) := by
  sorry

/-- Empty-run Kraft reweighting and thresholded log-charge bound (`proof.md §E §E, Charges`). -/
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
  sorry

/-- Signed excursion score reversal `(-1)^n`, `V = (0, 50, 79)` nonzero tie-breaker, and
equal-sign score telescoping (`walks.md §6`, `proof.md §Charges`). -/
theorem signed_turn_score_reversal_and_telescoping :
    (∀ (P : Fin 3 → ℤ) (w : List (Fin 3)) (n : ℕ),
      w.length = n + 1 → signedScore P w.reverse = (-1 : ℤ) ^ n * signedScore P w) ∧
    (∀ a b c : Fin 3, a ≠ b → b ≠ c →
      potentialV b - potentialV a ≠ 0 ∧
        (potentialV b - potentialV a) - (potentialV c - potentialV b) ≠ 0) ∧
    (∀ (P : Fin 3 → ℤ) (a b c : Fin 3) (s : ℤ),
      s * (P b - P a) + s * (P c - P b) = s * (P c - P a)) := by
  sorry

/-- Confluent alternating turn-word reduction preserves displacement and exact charge score
(`walks.md §6`, `proof.md §§W, Charges`). -/
theorem word_reduction_confluent_and_score_preserving
    (P : ZMod 3 → ℤ) (c : ZMod 3) (u v : List Turn) :
    IsAlternating (reduceWord u) ∧
    (reduceWord u).length ≤ u.length ∧
    reduceWord (reduceWord u) = reduceWord u ∧
    reduceWord (u ++ v) = reduceWord (reduceWord u ++ v) ∧
    wordDisp (reduceWord u) = wordDisp u ∧
    turnScore P c (reduceWord u) = turnScore P c u := by
  sorry

/-- Disjointness of `Merge-on-Empty` edits, telescopic code cost decomposition, exact certified
gap `3.480193354576 < γ * 3.877189462686`, and `s → ∞` contradiction (`proof.md §E §§E, C`). -/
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
  sorry

end Walks
