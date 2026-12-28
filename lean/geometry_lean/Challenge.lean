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

public import Geometry.Defs

/-!
# Trusted Specifications for Free-Fermion Geometry, Cones, and Operators (`G1–G3`)

All 18 theorem specifications audited by `comparator_test` against `Geometry.*`.
-/

@[expose] public section

namespace Geometry

/-! ### G1: Free-Fermion CAR, Pascal/Hankel Inversion, Clipping, and Partition Functions -/

/-- Canonical anticommutation relations (`CAR`) in characteristic `2` (`geometry.md §3`). -/
theorem fermion_car_anticommutation :
    (∀ (i j : ℕ) (f : Finset ℕ → ZMod 2), insertOp i (insertOp j f) = insertOp j (insertOp i f)) ∧
    (∀ (i j : ℕ) (f : Finset ℕ → ZMod 2), deleteOp i (deleteOp j f) = deleteOp j (deleteOp i f)) ∧
    (∀ (i j : ℕ) (f : Finset ℕ → ZMod 2),
      deleteOp j (insertOp i f) + insertOp i (deleteOp j f) = if i = j then f else 0) := by
  sorry

/-- `P Pᵀ = C` (`choose(i+j, i)`) and unit determinant over `ZMod 2` for both raw matrices and
`k`-th compound minors (`geometry.md §3`). -/
theorem pascal_hankel_invertible_zmod2 :
    (∀ m : ℕ, pascalMat m * (pascalMat m).transpose = binomMat m ∧
      (pascalMat m).det = 1 ∧ (binomMat m).det = 1) ∧
    (∀ m k : ℕ, compoundPascal m k * (compoundPascal m k).transpose = compoundBinom m k ∧
      (compoundPascal m k).det = 1 ∧ (compoundBinom m k).det = 1) := by
  sorry

/-- Fermion level selection for prescribed consecutive binomial ratio `2^s` (`geometry.md §2`). -/
theorem fermion_level_binomial_ratio {Q : ℕ} (hQ : 2 ≤ Q) {t : ℝ}
    (ht1 : 1 / (Q : ℝ) ≤ t) (ht2 : t ≤ (Q : ℝ)) :
    ∃ b : ℕ, 1 ≤ b ∧ b < Q ∧
      (Nat.choose Q (b + 1) : ℝ) / (Nat.choose Q b : ℝ) ≤ t ∧
      (Nat.choose Q (b - 1) : ℝ) / (Nat.choose Q b : ℝ) ≤ 1 / t := by
  sorry

/-- Midpoint operator clipping recurrence: halving mixed differences while preserving within-row
bounds and equalizing shifted means (`geometry.md §2`). -/
theorem midpoint_clipping_recurrence (z : Fin 2 → Fin 2 → ℝ) {Mq : ℝ}
    (hrow : ∀ a : Fin 2, |z a 0 - z a 1| ≤ Mq) :
    let c : ℝ := ((z 0 0 - z 1 0) + (z 0 1 - z 1 1)) / 2
    let child0 : Fin 2 → Fin 2 → ℝ := fun a b => if a = 0 then min (z 0 b) (z 1 b + c) else z 1 b
    let child1 : Fin 2 → Fin 2 → ℝ := fun a b => if a = 0 then z 0 b else min (z 1 b) (z 0 b - c)
    let μ : ℝ := (z 0 0 + z 0 1 + z 1 0 + z 1 1) / 4
    let cRow : ℝ := ((z 0 0 + z 0 1) - (z 1 0 + z 1 1)) / 2
    (∀ a b : Fin 2, child0 a b ≤ z a b ∧ child1 a b ≤ z a b) ∧
    (∀ a : Fin 2, |child0 a 0 - child0 a 1| ≤ Mq ∧ |child1 a 0 - child1 a 1| ≤ Mq) ∧
    |(child0 0 0 - child0 1 0) - (child0 0 1 - child0 1 1)| ≤
      |(z 0 0 - z 1 0) - (z 0 1 - z 1 1)| / 2 ∧
    |(child1 0 0 - child1 1 0) - (child1 0 1 - child1 1 1)| ≤
      |(z 0 0 - z 1 0) - (z 0 1 - z 1 1)| / 2 ∧
    ((z 0 0 + z 0 1) / 2 - cRow / 2 = μ ∧ (z 1 0 + z 1 1) / 2 + cRow / 2 = μ) := by
  sorry

/-- One-dimensional Hahn–Banach sublinear extension step (`geometry.md §1`). -/
theorem sublinear_extension_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → ℝ) (hsub : ∀ x y : E, g (x + y) ≤ g x + g y)
    (hhom : ∀ (t : ℝ) (x : E), 0 ≤ t → g (t • x) = t * g x)
    (W : Submodule ℝ E) (f : W →ₗ[ℝ] ℝ) (hdom : ∀ y : W, f y ≤ g y.1) (w : E) :
    (∀ y₁ y₂ : W, f y₁ - g (y₁.1 - w) ≤ g (y₂.1 + w) - f y₂) ∧
    (∃ c : ℝ, ∀ (y : W) (t : ℝ), f y + t * c ≤ g (y.1 + t • w)) := by
  sorry

/-- Exact fermion partition product, Chernoff state-count bound `D_N(H) ≤ e^{λH} Z_N(λ)`, and
independent Fermi occupancy marginals (`geometry.md §3`). -/
theorem fermion_partition_upper_bound (N : ℕ) (H lam : ℝ) (hlam : 0 < lam) :
    (fermionPartFn N lam = ∑ I ∈ (Finset.range N).powerset, Real.exp (-lam * fermionEnergy I)) ∧
    (letI := Classical.propDecidable;
      (((Finset.range N).powerset.filter (fun I => fermionEnergy I ≤ H)).card : ℝ) ≤
        Real.exp (lam * H) * fermionPartFn N lam) ∧
    (∀ i ∈ Finset.range N,
      (∑ I ∈ (Finset.range N).powerset.filter (fun I => i ∈ I),
        Real.exp (-lam * fermionEnergy I)) / fermionPartFn N lam =
          (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))⁻¹) := by
  sorry

/-! ### G2: Normed Planes, Sector Angles, and `CAT(0)` Cones -/

/-- Jordan–von Neumann parallelogram polarization of a seminorm to an inner product
(`geometry.md §4`). -/
theorem parallelogram_implies_inner_product {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : E → ℝ) (hN0 : N 0 = 0)
    (hNhom : ∀ (t : ℝ) (x : E), N (t • x) = |t| * N x)
    (hNtri : ∀ x y : E, N (x + y) ≤ N x + N y)
    (hpar : ∀ x y : E, N (x + y) ^ 2 + N (x - y) ^ 2 = 2 * N x ^ 2 + 2 * N y ^ 2) :
    let B : E → E → ℝ := fun x y => (N (x + y) ^ 2 - N (x - y) ^ 2) / 4
    (∀ x y : E, B x y = B y x) ∧
    (∀ x : E, B x x = N x ^ 2) ∧
    (∀ x₁ x₂ y : E, B (x₁ + x₂) y = B x₁ y + B x₂ y) ∧
    (∀ (t : ℝ) (x y : E), B (t • x) y = t * B x y) := by
  sorry

/-- Rank inequality `(7)` across `δ ∈ (-S, S)` yields the dual parallelogram inequality and
upgrades sub-parallelogram norms to exact equality (`geometry.md §4`). -/
theorem rank_ineq_7_implies_dual_parallelogram {E : Type*} [AddCommGroup E] [Module ℝ E] :
    (∀ {t u A_pos A_neg : ℝ}, 0 < t → 0 < u → 0 ≤ A_pos → 0 ≤ A_neg →
      A_pos ≤ t + u → A_neg ≤ t + u →
      (∀ δ : ℝ, -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
        ¬ (Real.sqrt (t ^ 2 + u ^ 2 + δ) < A_pos ∧ Real.sqrt (t ^ 2 + u ^ 2 - δ) < A_neg)) →
      A_pos ^ 2 + A_neg ^ 2 ≤ 2 * (t ^ 2 + u ^ 2)) ∧
    (∀ (N : E → ℝ), (∀ (t : ℝ) (x : E), N (t • x) = |t| * N x) →
      (∀ x y : E, N (x + y) ^ 2 + N (x - y) ^ 2 ≤ 2 * (N x ^ 2 + N y ^ 2)) →
      ∀ x y : E, N (x + y) ^ 2 + N (x - y) ^ 2 = 2 * (N x ^ 2 + N y ^ 2)) := by
  sorry

/-- Asymptotic Alexandrov comparison angle `u + v ≤ 0` (`geometry.md §4`) and bisection upgrade of
midpoint inequality `(8)` to full `CAT(0)` inequality `(9)`. -/
theorem sector_ray_angle_implies_cat0_midpoint :
    (∀ {A B u v : ℝ}, 0 < A → 0 < B → |u| ≤ 1 → |v| ≤ 1 →
      (∀ T : ℝ, 0 < T → 2 * T * A ≤
        Real.sqrt ((T * A) ^ 2 + B ^ 2 - 2 * T * A * B * u) +
          Real.sqrt ((T * A) ^ 2 + B ^ 2 - 2 * T * A * B * v)) →
      u + v ≤ 0 ∧
        2 * A ^ 2 + 2 * B ^ 2 ≤ (A ^ 2 + B ^ 2 - 2 * A * B * u) +
          (A ^ 2 + B ^ 2 - 2 * A * B * v)) ∧
    (∀ (φ : ℝ → ℝ) (D : ℝ), ContinuousOn φ (Set.Icc 0 1) →
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        φ ((a + b) / 2) ≤ (φ a + φ b) / 2 - (b - a) ^ 2 * D ^ 2 / 4) →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → φ s ≤ (1 - s) * φ 0 + s * φ 1 - s * (1 - s) * D ^ 2) := by
  sorry

/-- `CAT(0)` cone properties: nontrivial `ℝ` instance matching `Real.pseudoMetricSpace`,
Cauchy–Schwarz and `4`-point Lipschitz for `coneK`, `coneAdd` superadditivity, and tip-centering
(`geometry.md §6 §C`). -/
theorem cat0_cone_inner_product_identities {X ι : Type*} [Cat0Cone X] [Fintype ι] :
    (∃ inst : Cat0Cone ℝ, inst.toPseudoMetricSpace = Real.pseudoMetricSpace) ∧
    (∀ U V : X, |coneK U V| ≤ dist Cat0Cone.tip U * dist Cat0Cone.tip V) ∧
    (∀ U V W Z : X, |coneK U Z - coneK U V - coneK W Z + coneK W V| ≤ dist U W * dist Z V) ∧
    (∀ U V : X, dist Cat0Cone.tip (Cat0GeodesicSpace.seg U V (1 / 2)) ^ 2 =
      (dist Cat0Cone.tip U ^ 2 + dist Cat0Cone.tip V ^ 2) / 2 - dist U V ^ 2 / 4) ∧
    (∀ U V Z : X,
      dist Cat0Cone.tip (coneAdd U V) ^ 2 =
        dist Cat0Cone.tip U ^ 2 + dist Cat0Cone.tip V ^ 2 + 2 * coneK U V ∧
      coneK U Z + coneK V Z ≤ coneK (coneAdd U V) Z) ∧
    (∀ (w : ι → ℝ) (x : ι → X), (∀ i : ι, 0 ≤ w i) → ∑ i : ι, w i = 1 →
      (IsWeightedBarycenter w x Cat0Cone.tip ↔ ∀ Z : X, ∑ i : ι, w i * coneK (x i) Z ≤ 0)) := by
  sorry

/-- Strict common-sign pairing lemma for positive directions of admissible self-adjoint forms
(`geometry.md §6 §S`). -/
theorem cone_admissible_form_sign_lemma {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (hμ : ∀ i : ι, 0 < μ i) (D : ι → ι → ℝ)
    (hDsym : ∀ i j : ι, μ i * D i j = μ j * D j i)
    (hDoff : ∀ i j : ι, i ≠ j → 0 ≤ D i j)
    (p₁ p₂ : ι → ℝ) (hp₁ : IsAdmissibleProb μ D p₁) (hp₂ : IsAdmissibleProb μ D p₂)
    (k : ι → ℝ) (hk : 0 < ∑ i : ι, ∑ j : ι, μ i * D i j * k i * k j) :
    0 < (∑ i : ι, p₁ i * k i) * (∑ i : ι, p₂ i * k i) := by
  sorry

/-- First-variation inequality `∑ D_ij K(X_j, V) ≤ λ K(X_i, V)` and scaled neighbor-barycenter
characterization of cone maximizers (`geometry.md §6 §S`). -/
theorem cone_maximizer_barycenter_fixed_point {X ι : Type*} [Cat0Cone X] [Fintype ι]
    [DecidableEq ι] (D : ι → ι → ℝ) (hDoff : ∀ i j : ι, i ≠ j → 0 ≤ D i j)
    (x : ι → X) (i : ι) {lam : ℝ} (hlam : D i i < lam)
    (hmax : ∀ V : X,
      2 * ∑ j ∈ Finset.univ.erase i, D i j * coneK (x j) V -
          (lam - D i i) * dist Cat0Cone.tip V ^ 2 ≤
        2 * ∑ j ∈ Finset.univ.erase i, D i j * coneK (x j) (x i) -
          (lam - D i i) * dist Cat0Cone.tip (x i) ^ 2) :
    (∀ V : X, ∑ j : ι, D i j * coneK (x j) V ≤ lam * coneK (x i) V) ∧
    (∑ j : ι, D i j * coneK (x j) (x i) = lam * coneK (x i) (x i)) ∧
    (let b_i := ∑ j ∈ Finset.univ.erase i, D i j
    (b_i = 0 → dist Cat0Cone.tip (x i) = 0) ∧
    (0 < b_i → IsWeightedBarycenter (fun j => if j = i then 0 else D i j / b_i) x
      (Cat0Cone.csmul ((lam - D i i) / b_i) (x i)))) := by
  sorry

/-! ### G3: Markov Algebra, Certificates, Schur Index-One, and Eq. (12) Contradiction -/

/-- Exact multiplication table of `(G, H, T, R)` and the `L_c = P + (ρ I - P) C_c` decomposition
into `M₁..M₄` (`geometry.md §7 Ops`). -/
theorem markov_kernel_algebra_g_h_t_r :
    (opG.mul opG = opG ∧ opG.mul opH = opH ∧ opH.mul opG = opH ∧
      opH.mul opH = BaseOp.smul (1 / 2) (opG.add opH) ∧
      opT.mul opT = opT ∧ opT.mul opR = opR ∧ opR.mul opT = opR ∧
      opR.mul opR = BaseOp.smul (1 / 2) (opT.add opR) ∧
      opG.mul opT = BaseOp.zero ∧ opH.mul opR = BaseOp.zero) ∧
    (∀ ρ χ C D : ℝ,
      let g : ℝ := 2 / 3
      let a : ℝ := ρ - g
      let P0 : BaseOp := ⟨a, g, -(a - χ), -g⟩
      let C0 : BaseOp := ⟨C, D, C, D⟩
      let u1 : ℝ := ρ * C + χ * (1 - C) / 2
      let u2 : ℝ := a + g * C - g * D / 2 - u1
      let u3 : ℝ := (ρ - χ / 2) * D
      let u4 : ℝ := g - g * C + g * D / 2 - u3
      P0.add ((BaseOp.smul ρ C0).sub (P0.mul C0)) =
        (((BaseOp.smul u1 opM1).add (BaseOp.smul u2 opM2)).add (BaseOp.smul u3 opM3)).add
          (BaseOp.smul u4 opM4)) := by
  sorry

/-- Exact positive pair determinants `U_± X_± - W_±² = ε U_±` and four-distance inequality
`W F_XY ≤ X d_X² + U d_Y²` (`geometry.md §7 Ops, P`). -/
theorem pair_determinant_positive_and_four_dist :
    (∀ {u u' v v' U_p U_m D0 sgn eps : ℝ},
      0 < u → 0 < u' → 0 < U_p → 0 < U_m → 0 ≤ D0 → sgn ^ 2 = 1 → 0 < eps →
      let m0 := u + u'
      let c := (u * v + u' * v') / m0
      let g0 := (v - v') / m0
      let w := sgn * g0 * Real.sqrt (D0 * u * u' * U_p * U_m)
      let W_p := c * U_p + w
      let W_m := c * U_m - w
      let X_p := c ^ 2 * U_p + 2 * c * w + g0 ^ 2 * D0 * u * u' * U_m + eps
      let X_m := c ^ 2 * U_m - 2 * c * w + g0 ^ 2 * D0 * u * u' * U_p + eps
      U_p * X_p - W_p ^ 2 = eps * U_p ∧ U_m * X_m - W_m ^ 2 = eps * U_m) ∧
    (∀ {U X W dX dY F_XY : ℝ},
      0 < U → 0 < X → W ^ 2 ≤ U * X → 0 ≤ dX → 0 ≤ dY → |F_XY| ≤ 2 * dX * dY →
      W * F_XY ≤ X * dX ^ 2 + U * dY ^ 2) := by
  sorry

/-- Zero-solve-error variational Schur credit `N₀ Y + Yᵀ N₀ᵀ - Yᵀ E Y ≤ N₀ E⁻¹ N₀ᵀ`
(`geometry.md §7 Adm`). -/
theorem variational_schur_credit_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E Einv N0 Y : Matrix ι ι ℝ) (hEsym : E.transpose = E)
    (hEpsd : ∀ z : ι → ℝ, 0 ≤ dotProduct z (E.mulVec z)) (hEinv : E * Einv = 1) :
    (∀ v : ι → ℝ,
      dotProduct v ((N0 * Y + Y.transpose * N0.transpose - Y.transpose * E * Y).mulVec v) ≤
        dotProduct v ((N0 * Einv * N0.transpose).mulVec v)) ∧
    (∀ i : ι, (N0 * Y + Y.transpose * N0.transpose - Y.transpose * E * Y) i i ≤
      (N0 * Einv * N0.transpose) i i) := by
  sorry

/-- Index-one hyperplane admissibility criterion and the `2 × 2` negative-definiteness block
`ρ β + e - z > 0` (`geometry.md §7 Adm`). -/
theorem schur_complement_index_one_admissibility {n : Type*} [Fintype n] :
    (∀ (M : Matrix n n ℝ) (w₀ r : n → ℝ), M.transpose = M →
      (∀ x : n → ℝ, dotProduct w₀ x = 0 → dotProduct x (M.mulVec x) ≤ 0) →
      0 < dotProduct r (M.mulVec r) →
      ∀ x : n → ℝ, dotProduct (M.mulVec r) x = 0 → dotProduct x (M.mulVec x) ≤ 0) ∧
    (∀ {ρ e z : ℝ}, 0 < ρ + e - z → 0 < ρ * (1 - ρ) + e - z →
      ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → (z - ρ - e) * x ^ 2 + 2 * ρ * x * y - y ^ 2 < 0) := by
  sorry

/-- Interval Neumann residual certificate `‖x - x̂‖_∞ ≤ (M_Y / (1 - θ)) M_r` and lower-triangular
Cholesky positivity (`L Lᵀ > 0`) (`geometry.md §7 C, F`). -/
theorem neumann_and_cholesky_cert_bounds {n : ℕ} :
    (∀ (A Y : Matrix (Fin n) (Fin n) ℝ) (b x xHat : Fin n → ℝ) (θ MY Mr : ℝ),
      θ < 1 → 0 ≤ MY → 0 ≤ Mr → A.mulVec x = b →
      (∀ i : Fin n, ∑ j : Fin n, |(1 - Y * A) i j| ≤ θ) →
      (∀ i : Fin n, ∑ j : Fin n, |Y i j| ≤ MY) →
      (∀ i : Fin n, |(b - A.mulVec xHat) i| ≤ Mr) →
      ∀ i : Fin n, |x i - xHat i| ≤ (MY / (1 - θ)) * Mr) ∧
    (∀ L : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j : Fin n, i < j → L i j = 0) → (∀ i : Fin n, 0 < L i i) →
      (L * L.transpose).transpose = L * L.transpose ∧
      ∀ x : Fin n → ℝ, x ≠ 0 → 0 < dotProduct x ((L * L.transpose).mulVec x)) := by
  sorry

/-- Final cancellation `Rc + U' + V' - s₀ E_X - E_Y - w_{Q_f} = λ(x_U + y_{Cc} - s₀ x_I - y_I)`
and sign contradiction establishing eq. (12) (`geometry.md §7 P`). -/
theorem geometry_eq12_final_contradiction
    {ρ e s₀ lam x_I y_I w_I x_B x_U x_X'' y_P y_Cc y_PCc y_Lc
      w_U w_Cc w_W' w_W's w_Qf W_G W_H X'_G X'_H cX cY : ℝ}
    (hlam : 0 < lam) (hxI : 0 ≤ x_I) (hyI : 0 ≤ y_I) (hnorm : x_I + y_I = 1)
    (hs0 : 2 * (W_G + W_H) = ρ * (s₀ + 1)) (hX' : X'_G + X'_H = s₀ * (ρ + e))
    (hyLc : y_Lc = y_P + ρ * y_Cc - y_PCc) (hwQf : w_Qf = w_W' + w_W's - ρ * (w_U + w_Cc))
    (hEX : (ρ + e + lam) * x_I - x_B - ρ * w_I = 0)
    (hEY : (ρ + lam) * y_I - y_P - ρ * w_I = 0)
    (hwQf_le : w_Qf ≤ 0)
    (hU' : 0 ≤ x_X'' - s₀ * x_B + lam * x_U - ρ * w_U)
    (hV' : 0 ≤ (ρ + lam) * y_Cc - y_PCc - ρ * w_Cc)
    (hRc : 0 ≤ (X'_G + X'_H) * x_I + ρ * y_I - 2 * (W_G + W_H) * w_I -
      x_X'' - y_Lc + w_W' + w_W's)
    (hxU : x_U ≤ cX * x_I) (hcX : cX < s₀) (hyCc : y_Cc ≤ cY * y_I) (hcY : cY < 1) :
    (((X'_G + X'_H) * x_I + ρ * y_I - 2 * (W_G + W_H) * w_I - x_X'' - y_Lc + w_W' + w_W's) +
      (x_X'' - s₀ * x_B + lam * x_U - ρ * w_U) + ((ρ + lam) * y_Cc - y_PCc - ρ * w_Cc) -
      s₀ * ((ρ + e + lam) * x_I - x_B - ρ * w_I) - ((ρ + lam) * y_I - y_P - ρ * w_I) - w_Qf =
        lam * (x_U + y_Cc - s₀ * x_I - y_I)) ∧ False := by
  sorry

end Geometry
