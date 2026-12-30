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

@[expose] public section

namespace Geometry

open scoped Matrix

/-! ### G3: Markov Operator Algebra, Schur Complement, Certificates, and Eq. (12) -/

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
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;>
      simp only [opG, opH, opT, opR, BaseOp.mul, BaseOp.smul, BaseOp.add, BaseOp.zero] <;> ring
  · intro ρ χ C D
    dsimp only
    ext <;>
      simp only [opG, opH, opT, opR, opM1, opM2, opM3, opM4, BaseOp.add, BaseOp.sub,
        BaseOp.smul, BaseOp.mul] <;> ring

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
  refine ⟨?_, ?_⟩
  · intro u u' v v' U_p U_m D0 sgn eps hu hu' hUp hUm hD0 hsgn _heps
    dsimp only
    have hs : Real.sqrt (D0 * u * u' * U_p * U_m) ^ 2 = D0 * u * u' * U_p * U_m :=
      Real.sq_sqrt (by positivity)
    constructor <;>
      linear_combination (-((v - v') / (u + u')) ^ 2) * hs +
        (-(((v - v') / (u + u')) ^ 2 * Real.sqrt (D0 * u * u' * U_p * U_m) ^ 2)) * hsgn
  · intro U X W dX dY F _hU hX hW _hdX _hdY hF
    have hWF : W * F ≤ |W| * (2 * dX * dY) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hF (abs_nonneg _)
    have hW' : |W| ^ 2 ≤ U * X := by rw [sq_abs]; exact hW
    have key : 0 ≤ X * (X * dX ^ 2 + U * dY ^ 2 - |W| * (2 * dX * dY)) := by
      nlinarith [sq_nonneg (X * dX - |W| * dY), mul_nonneg (sub_nonneg.2 hW') (sq_nonneg dY)]
    have h2 := (mul_nonneg_iff_of_pos_left hX).mp key
    linarith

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
  have hquad : ∀ v : ι → ℝ,
      dotProduct v ((N0 * Y + Y.transpose * N0.transpose - Y.transpose * E * Y).mulVec v) ≤
        dotProduct v ((N0 * Einv * N0.transpose).mulVec v) := by
    intro v
    have hEz : E *ᵥ (Einv *ᵥ (N0ᵀ *ᵥ v)) = N0ᵀ *ᵥ v := by
      rw [Matrix.mulVec_mulVec, hEinv, Matrix.one_mulVec]
    have hsym : ∀ p q : ι → ℝ, p ⬝ᵥ (E *ᵥ q) = q ⬝ᵥ (E *ᵥ p) := by
      intro p q
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hEsym, dotProduct_comm]
    have h1 := hEpsd (Einv *ᵥ (N0ᵀ *ᵥ v) - Y *ᵥ v)
    rw [Matrix.mulVec_sub, hEz, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      hsym (Einv *ᵥ (N0ᵀ *ᵥ v)) (Y *ᵥ v), hEz] at h1
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, dotProduct_sub,
      dotProduct_add]
    rw [Matrix.dotProduct_mulVec v N0, Matrix.dotProduct_mulVec v Yᵀ,
      Matrix.dotProduct_mulVec v Yᵀ, Matrix.dotProduct_mulVec v N0, Matrix.vecMul_transpose,
      ← Matrix.mulVec_transpose]
    linarith [dotProduct_comm (Y *ᵥ v) (N0ᵀ *ᵥ v),
      dotProduct_comm (Einv *ᵥ (N0ᵀ *ᵥ v)) (N0ᵀ *ᵥ v)]
  refine ⟨hquad, fun i => ?_⟩
  have hd := hquad (Pi.single i 1)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one, single_one_dotProduct,
    single_one_dotProduct] at hd
  exact hd

/-- Index-one hyperplane admissibility criterion and the `2 × 2` negative-definiteness block
`ρ β + e - z > 0` (`geometry.md §7 Adm`). -/
theorem schur_complement_index_one_admissibility {n : Type*} [Fintype n] :
    (∀ (M : Matrix n n ℝ) (w₀ r : n → ℝ), M.transpose = M →
      (∀ x : n → ℝ, dotProduct w₀ x = 0 → dotProduct x (M.mulVec x) ≤ 0) →
      0 < dotProduct r (M.mulVec r) →
      ∀ x : n → ℝ, dotProduct (M.mulVec r) x = 0 → dotProduct x (M.mulVec x) ≤ 0) ∧
    (∀ {ρ e z : ℝ}, 0 < ρ + e - z → 0 < ρ * (1 - ρ) + e - z →
      ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → (z - ρ - e) * x ^ 2 + 2 * ρ * x * y - y ^ 2 < 0) := by
  refine ⟨?_, ?_⟩
  · intro M w₀ r hMsym hhyp hr x hx
    have hw : w₀ ⬝ᵥ r ≠ 0 := by
      intro h
      have := hhyp r h
      linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (w₀ ⬝ᵥ x) / (w₀ ⬝ᵥ r) := ⟨_, rfl⟩
    have hy : w₀ ⬝ᵥ (x - t • r) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ht, div_mul_cancel₀ _ hw, sub_self]
    have h1 := hhyp _ hy
    have hrx : r ⬝ᵥ (M *ᵥ x) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsym]
      exact hx
    have hxr : x ⬝ᵥ (M *ᵥ r) = 0 := by
      rw [dotProduct_comm]
      exact hx
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hrx, hxr] at h1
    nlinarith [mul_nonneg (mul_self_nonneg t) hr.le]
  · intro ρ e z _h1 h2 x y hxy
    have key : (z - ρ - e) * x ^ 2 + 2 * ρ * x * y - y ^ 2 =
        -((y - ρ * x) ^ 2 + (ρ * (1 - ρ) + e - z) * x ^ 2) := by ring
    rw [key]
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        rcases hxy with h | h
        · exact absurd hx h
        · exact h
      have hy2 : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy))
      rw [hx]
      nlinarith
    · have hx2 : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx))
      nlinarith [sq_nonneg (y - ρ * x), mul_pos h2 hx2]

/-- Row-sum bound for the Neumann residual certificate. -/
theorem neumann_row_aux {n : ℕ} (B Y : Matrix (Fin n) (Fin n) ℝ) (d r : Fin n → ℝ)
    (θ MY Mr : ℝ) (hθ : θ < 1) (hMr : 0 ≤ Mr) (hvec : d = B *ᵥ d + Y *ᵥ r)
    (hB : ∀ i : Fin n, ∑ j : Fin n, |B i j| ≤ θ) (hY : ∀ i : Fin n, ∑ j : Fin n, |Y i j| ≤ MY)
    (hr : ∀ i : Fin n, |r i| ≤ Mr) (i : Fin n) : |d i| ≤ (MY / (1 - θ)) * Mr := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_max_image Finset.univ (fun j => |d j|) ⟨i, Finset.mem_univ _⟩
  have row : ∀ l, |d l| ≤ θ * |d k| + MY * Mr := by
    intro l
    have hl : d l = ∑ j, B l j * d j + ∑ j, Y l j * r j := congrFun hvec l
    have hb1 : |∑ j, B l j * d j| ≤ (∑ j, |B l j|) * |d k| := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ _)) (abs_nonneg _)
    have hb2 : |∑ j, Y l j * r j| ≤ (∑ j, |Y l j|) * Mr := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _)
    rw [hl]
    calc _ ≤ |∑ j, B l j * d j| + |∑ j, Y l j * r j| := abs_add_le _ _
      _ ≤ (∑ j, |B l j|) * |d k| + (∑ j, |Y l j|) * Mr := add_le_add hb1 hb2
      _ ≤ θ * |d k| + MY * Mr :=
        add_le_add (mul_le_mul_of_nonneg_right (hB l) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hY l) hMr)
  have hk' := row k
  have h1θ : 0 < 1 - θ := by linarith
  have hfin : |d k| ≤ (MY / (1 - θ)) * Mr := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1θ]
    linarith
  exact (hk i (Finset.mem_univ _)).trans hfin

/-- An upper-triangular system `Lᵀ x = 0` with positive diagonal forces `x = 0`. -/
theorem lowerTri_transpose_kernel {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : ∀ i j : Fin n, i < j → L i j = 0) (hdiag : ∀ i : Fin n, 0 < L i i)
    (x : Fin n → ℝ) (h : ∀ i : Fin n, ∑ j : Fin n, L j i * x j = 0) : x = 0 := by
  have key : ∀ m : ℕ, ∀ i : Fin n, n - m ≤ i.val → x i = 0 := by
    intro m
    induction m with
    | zero =>
      intro i hi
      exfalso
      have := i.isLt
      omega
    | succ m ih =>
      intro i hi
      have hsum : ∑ j, L j i * x j = L i i * x i := by
        refine Finset.sum_eq_single i (fun j _ hji => ?_)
          (fun hi' => absurd (Finset.mem_univ i) hi')
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [hL j i hlt, zero_mul]
        · have hij : i.val < j.val := hgt
          rw [ih j (by omega), mul_zero]
      have h2 := h i
      rw [hsum] at h2
      exact (mul_eq_zero.mp h2).resolve_left (hdiag i).ne'
  funext i
  exact key n i (by omega)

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
  refine ⟨?_, ?_⟩
  · intro A Y b x xHat θ MY Mr hθ _hMY hMr hAx hB hY hr i
    have hvec : x - xHat = (1 - Y * A) *ᵥ (x - xHat) + Y *ᵥ (b - A *ᵥ xHat) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_sub A x xHat, hAx, sub_add_cancel]
    exact neumann_row_aux (1 - Y * A) Y (x - xHat) (b - A *ᵥ xHat) θ MY Mr hθ hMr hvec hB hY
      hr i
  · intro L hL hdiag
    refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_transpose], fun x hx => ?_⟩
    have hq : x ⬝ᵥ ((L * Lᵀ) *ᵥ x) = (Lᵀ *ᵥ x) ⬝ᵥ (Lᵀ *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hq]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg _) (fun h0 => hx ?_)
    apply lowerTri_transpose_kernel L hL hdiag x
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg ((Lᵀ *ᵥ x) j))).mp h0.symm i
      (Finset.mem_univ _)
    exact mul_self_eq_zero.mp hi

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
  have hid : ((X'_G + X'_H) * x_I + ρ * y_I - 2 * (W_G + W_H) * w_I - x_X'' - y_Lc + w_W' +
      w_W's) + (x_X'' - s₀ * x_B + lam * x_U - ρ * w_U) +
      ((ρ + lam) * y_Cc - y_PCc - ρ * w_Cc) - s₀ * ((ρ + e + lam) * x_I - x_B - ρ * w_I) -
      ((ρ + lam) * y_I - y_P - ρ * w_I) - w_Qf = lam * (x_U + y_Cc - s₀ * x_I - y_I) := by
    linear_combination x_I * hX' - w_I * hs0 - hyLc - hwQf
  refine ⟨hid, ?_⟩
  have hpos : 0 ≤ lam * (x_U + y_Cc - s₀ * x_I - y_I) := by
    rw [← hid, hEX, hEY]
    linarith
  have hneg : x_U + y_Cc - s₀ * x_I - y_I < 0 := by
    rcases eq_or_lt_of_le hxI with h | h
    · have hy1 : 0 < y_I := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hcX.le) hxI, mul_pos (sub_pos.2 hcY) hy1]
    · nlinarith [mul_pos (sub_pos.2 hcX) h, mul_nonneg (sub_nonneg.2 hcY.le) hyI]
  linarith [mul_neg_of_pos_of_neg hlam hneg]

end Geometry
