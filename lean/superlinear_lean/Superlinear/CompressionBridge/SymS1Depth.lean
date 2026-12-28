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

public import Superlinear.CompressionBridge.PackingContractionSteps

/-!
# Depth and Energy Bounds for Rational `S1` Adaptive Realizations (`compression.md §§1, 8`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

private lemma weightedNorm_sq' {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ a : α, 0 < w a) (x : α → ℝ) :
    (Compression.weightedNorm w x) ^ 2 = Compression.weightedNormSq w x :=
  Real.sq_sqrt (Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hw a).le)

private lemma ratS1_depth_hbd (N : WireNetworkSpec) {H' : ℝ} (T : RatS1Template N H')
    (a : N.I → ℕ) (gI : N.I → Fin T.KI) :
    let m_a : ℝ := Compression.weightedNorm N.p (fun i => (a i : ℝ))
    let k_blk : ℕ := Nat.ceil (m_a / ((T.j₀ : ℝ) * (T.M_nat : ℝ)))
    let depth : ℕ := k_blk * T.j₀
    ∀ L_lf : TreeLeaf (ratTemplateTree T gI depth 0),
      Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) ≤
        H' * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + T.C₀ := by
  intro m_a k_blk depth L_lf
  have hm_a_nn : 0 ≤ m_a := Real.sqrt_nonneg _
  have hM_pos : (0 : ℝ) < (T.M_nat : ℝ) := by exact_mod_cast T.hM
  have hj₀_pos : (0 : ℝ) < (T.j₀ : ℝ) := by exact_mod_cast T.hj₀
  have hT_obeys := ratTemplateTree_obeys T gI depth 0
  have hnb := AdaptiveTree.norm_bound hM_pos T.hR₁ T.hB₀ _ hT_obeys L_lf
  have hbound_norm :
      Compression.weightedNorm N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) ≤
      T.R₂ * (m_a + (T.j₀ : ℝ) * (T.M_nat : ℝ)) := by
    by_cases hk0 : k_blk = 0
    · have hd0 : depth = 0 := by simp [depth, hk0]
      have h1 : (T.M_nat : ℝ) * ((depth : ℝ) * T.R₁ + T.B₀ * Real.sqrt depth) = 0 := by
        simp [hd0]
      have h2 :
          Compression.weightedNorm N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) ≤ 0 :=
        h1 ▸ hnb
      exact le_trans h2 (mul_nonneg (le_trans T.hR₁ T.hR₁₂.le) (by positivity))
    · have hk1 : (1 : ℝ) ≤ (k_blk : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
      have hsqk : Real.sqrt (k_blk : ℝ) ≤ (k_blk : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith [hk1]
      have hdepth_cast : (depth : ℝ) = (k_blk : ℝ) * (T.j₀ : ℝ) := by simp [depth]
      have hsqrt : Real.sqrt (depth : ℝ) ≤ (k_blk : ℝ) * Real.sqrt (T.j₀ : ℝ) := by
        rw [hdepth_cast, Real.sqrt_mul (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right hsqk (Real.sqrt_nonneg _)
      have hinner : (depth : ℝ) * T.R₁ + T.B₀ * Real.sqrt depth ≤
          (k_blk : ℝ) * ((T.j₀ : ℝ) * T.R₁ + T.B₀ * Real.sqrt T.j₀) := by
        have h1 : T.B₀ * Real.sqrt depth ≤ T.B₀ * ((k_blk : ℝ) * Real.sqrt T.j₀) :=
          mul_le_mul_of_nonneg_left hsqrt T.hB₀
        rw [hdepth_cast] at h1 ⊢
        linarith
      have hstep1 : (T.M_nat : ℝ) * ((depth : ℝ) * T.R₁ + T.B₀ * Real.sqrt depth) ≤
          (k_blk : ℝ) * ((T.M_nat : ℝ) * ((T.j₀ : ℝ) * T.R₁ + T.B₀ * Real.sqrt T.j₀)) := by
        have hmul := mul_le_mul_of_nonneg_left hinner hM_pos.le; linarith
      have hstep2 : (k_blk : ℝ) *
          ((T.M_nat : ℝ) * ((T.j₀ : ℝ) * T.R₁ + T.B₀ * Real.sqrt T.j₀)) ≤
          (k_blk : ℝ) * ((T.j₀ : ℝ) * (T.M_nat : ℝ) * T.R₂) :=
        mul_le_mul_of_nonneg_left T.hj₀_le (Nat.cast_nonneg _)
      have hk_upper : (k_blk : ℝ) < m_a / ((T.j₀ : ℝ) * (T.M_nat : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hm_a_nn (by positivity))
      have hjM_pos : (0 : ℝ) < (T.j₀ : ℝ) * (T.M_nat : ℝ) := by positivity
      have hk_mul : (k_blk : ℝ) * ((T.j₀ : ℝ) * (T.M_nat : ℝ)) ≤
          m_a + (T.j₀ : ℝ) * (T.M_nat : ℝ) := by
        have hlt := mul_lt_mul_of_pos_right hk_upper hjM_pos
        rw [add_mul, div_mul_cancel₀ _ hjM_pos.ne', one_mul] at hlt
        exact hlt.le
      have hstep3 : (k_blk : ℝ) * ((T.j₀ : ℝ) * (T.M_nat : ℝ) * T.R₂) ≤
          T.R₂ * (m_a + (T.j₀ : ℝ) * (T.M_nat : ℝ)) := by
        have heq : (k_blk : ℝ) * ((T.j₀ : ℝ) * (T.M_nat : ℝ) * T.R₂) =
            T.R₂ * ((k_blk : ℝ) * ((T.j₀ : ℝ) * (T.M_nat : ℝ))) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hk_mul (le_trans T.hR₁ T.hR₁₂.le)
      exact le_trans hnb (le_trans hstep1 (le_trans hstep2 hstep3))
  have hsq : Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) ≤
      (T.R₂ * (m_a + (T.j₀ : ℝ) * (T.M_nat : ℝ))) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound_norm 2
    have hnn :
        0 ≤ Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) :=
      Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (N.hq e).le
    rwa [Real.sq_sqrt hnn] at h1
  have hmsq : m_a ^ 2 = ∑ i : N.I, (a i : ℝ) ^ 2 / N.p i :=
    weightedNorm_sq' N.p N.hp (fun i => (a i : ℝ))
  have hfin := T.hC₀_bd m_a hm_a_nn
  rw [hmsq] at hfin
  exact le_trans hsq hfin

private lemma ratS1_depth_le_step (N : WireNetworkSpec) {H' : ℝ} (T : RatS1Template N H')
    (a : N.I → ℕ) :
    let C_p : ℕ := Nat.ceil (Real.sqrt (∑ i : N.I, (1 : ℝ) / N.p i)) + 1
    let C_d : ℕ := T.j₀ * (C_p + 1)
    let m_a : ℝ := Compression.weightedNorm N.p (fun i => (a i : ℝ))
    let k_blk : ℕ := Nat.ceil (m_a / ((T.j₀ : ℝ) * (T.M_nat : ℝ)))
    let depth : ℕ := k_blk * T.j₀
    depth ≤ C_d * (maxDem N a + 1) := by
  intro C_p C_d m_a k_blk depth
  have hm_a_nn : 0 ≤ m_a := Real.sqrt_nonneg _
  have hma_le : m_a ≤ (C_p : ℝ) * (maxDem N a : ℝ) := by
    have hsq_le : ∑ i : N.I, (a i : ℝ) ^ 2 / N.p i ≤
        (maxDem N a : ℝ) ^ 2 * ∑ i : N.I, (1 : ℝ) / N.p i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have ha_le : (a i : ℝ) ≤ (maxDem N a : ℝ) := by exact_mod_cast le_maxDem N a i
      have hsq : (a i : ℝ) ^ 2 ≤ (maxDem N a : ℝ) ^ 2 := by nlinarith
      have hp_pos := N.hp i
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hsq hp_pos.le
    have hrt : m_a ≤ (maxDem N a : ℝ) * Real.sqrt (∑ i : N.I, (1 : ℝ) / N.p i) := by
      change Real.sqrt (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) ≤ _
      calc Real.sqrt (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i)
          ≤ Real.sqrt ((maxDem N a : ℝ) ^ 2 * ∑ i : N.I, (1 : ℝ) / N.p i) :=
            Real.sqrt_le_sqrt hsq_le
        _ = (maxDem N a : ℝ) * Real.sqrt (∑ i : N.I, (1 : ℝ) / N.p i) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    have hcp : Real.sqrt (∑ i : N.I, (1 : ℝ) / N.p i) ≤ (C_p : ℝ) := by
      exact le_trans (Nat.le_ceil _) (by norm_cast; omega)
    calc m_a ≤ (maxDem N a : ℝ) * (C_p : ℝ) :=
          le_trans hrt (mul_le_mul_of_nonneg_left hcp (Nat.cast_nonneg _))
      _ = (C_p : ℝ) * (maxDem N a : ℝ) := mul_comm _ _
  have hk_real : (k_blk : ℝ) ≤ (C_p : ℝ) * (maxDem N a : ℝ) + 1 := by
    have hk1 : (k_blk : ℝ) < m_a / ((T.j₀ : ℝ) * (T.M_nat : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hm_a_nn (by positivity))
    have hjM1 : 1 ≤ (T.j₀ : ℝ) * (T.M_nat : ℝ) := by exact_mod_cast Nat.mul_pos T.hj₀ T.hM
    have hdiv : m_a / ((T.j₀ : ℝ) * (T.M_nat : ℝ)) ≤ m_a := div_le_self hm_a_nn hjM1
    linarith
  have hk_nat : k_blk ≤ C_p * maxDem N a + 1 := by
    have hk2 : (k_blk : ℝ) < ((C_p * maxDem N a + 1 : ℕ) : ℝ) + 1 := by
      push_cast; linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hk2)
  have hdj : depth ≤ T.j₀ * (C_p * maxDem N a + 1) := by
    calc depth = k_blk * T.j₀ := rfl
      _ = T.j₀ * k_blk := mul_comm _ _
      _ ≤ T.j₀ * (C_p * maxDem N a + 1) := Nat.mul_le_mul_left _ hk_nat
  calc depth ≤ T.j₀ * (C_p * maxDem N a + 1) := hdj
    _ ≤ T.j₀ * ((C_p + 1) * (maxDem N a + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = C_d * (maxDem N a + 1) := by simp only [C_d]; ring

/-- Depth and weighted-norm energy bound extracted from `RatS1Template`. -/
theorem ratS1_depth_data (N : WireNetworkSpec) {H' : ℝ} (T : RatS1Template N H') :
    ∃ C_d : ℕ, ∀ a : N.I → ℕ, ∃ (gI : N.I → Fin T.KI) (depth : ℕ),
      depth ≤ C_d * (maxDem N a + 1) ∧ (depth = 0 → a = 0) ∧
      ∃ _hle : ∀ i, a i ≤ depth * T.d_vec gI i,
        ∀ L : TreeLeaf (ratTemplateTree T gI depth 0),
          Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L e : ℝ)) ≤
            H' * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + T.C₀ := by
  let C_p : ℕ := Nat.ceil (Real.sqrt (∑ i : N.I, (1 : ℝ) / N.p i)) + 1
  let C_d : ℕ := T.j₀ * (C_p + 1)
  refine ⟨C_d, fun a => ?_⟩
  by_cases ha0 : a = 0
  · let gI : N.I → Fin T.KI := fun _ => ⟨0, T.hKI⟩
    refine ⟨gI, 0, Nat.zero_le _, fun _ => ha0, fun i => by simp [ha0], fun L_lf => ?_⟩
    cases L_lf
    simp only [TreeLeaf.totalWidths, TreeLeaf.selCode, TreeLeaf.payWidths,
      Compression.weightedNormSq, List.length_nil, Nat.cast_zero, zero_add,
      zero_pow (by decide : 2 ≠ 0), zero_div, Finset.sum_const_zero]
    have hsum0 : (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) = 0 := by simp [ha0]
    rw [hsum0, mul_zero, zero_add]
    exact T.hC₀
  · obtain ⟨gI, hgI⟩ := T.pickGI_spec a ha0
    let m_a : ℝ := Compression.weightedNorm N.p (fun i => (a i : ℝ))
    let k_blk : ℕ := Nat.ceil (m_a / ((T.j₀ : ℝ) * (T.M_nat : ℝ)))
    let depth : ℕ := k_blk * T.j₀
    have hM_pos : (0 : ℝ) < (T.M_nat : ℝ) := by exact_mod_cast T.hM
    have hj₀_pos : (0 : ℝ) < (T.j₀ : ℝ) := by exact_mod_cast T.hj₀
    have hle : ∀ i, a i ≤ depth * T.d_vec gI i := fun i => by
      have hreal : (a i : ℝ) ≤ ((depth * T.d_vec gI i : ℕ) : ℝ) := by
        dsimp only [depth, k_blk, m_a]; push_cast; exact hgI i
      exact_mod_cast hreal
    have hma_pos : 0 < m_a := by
      obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
        by_contra h; exact ha0 (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
      have hsq_pos : 0 < ∑ i : N.I, (a i : ℝ) ^ 2 / N.p i := by
        apply Finset.sum_pos' (fun i _ => div_nonneg (sq_nonneg _) (N.hp i).le)
        refine ⟨i₀, Finset.mem_univ i₀, div_pos ?_ (N.hp i₀)⟩
        have : (0 : ℝ) < (a i₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi₀
        positivity
      exact Real.sqrt_pos.mpr hsq_pos
    have hk_pos : 0 < k_blk := Nat.ceil_pos.mpr (div_pos hma_pos (mul_pos hj₀_pos hM_pos))
    have hdepth : 0 < depth := Nat.mul_pos hk_pos T.hj₀
    exact ⟨gI, depth, ratS1_depth_le_step N T a, fun h => absurd h hdepth.ne', hle,
      ratS1_depth_hbd N T a gI⟩

private lemma treeLeaf_leaf_rec {N : WireNetworkSpec} {d : N.I → ℕ}
    {P : TreeLeaf (AdaptiveTree.leaf (N := N) (d := d)) → Prop}
    (h : P TreeLeaf.leaf) : ∀ L, P L
  | TreeLeaf.leaf => h

private lemma treeLeaf_node_rec {N : WireNetworkSpec} {d : N.I → ℕ} {depth : ℕ}
    {impl : WireImpl N d} {s : impl.ι → ℕ} {code : impl.ι → List Bool}
    {hlen : ∀ j, (code j).length = s j}
    {hpf : ∀ j₁ j₂, j₁ ≠ j₂ → ¬ (code j₁ <+: code j₂)}
    {children : impl.ι → AdaptiveTree N d depth}
    {P : TreeLeaf (AdaptiveTree.node impl s code hlen hpf children) → Prop}
    (h : ∀ j sub, P (TreeLeaf.step j sub)) : ∀ L, P L
  | TreeLeaf.step j sub => h j sub

/-- Uniform bound on selector code length and payload widths for every leaf of `ratTemplateTree`.
-/
theorem ratTemplateTree_leaf_bounds' {N : WireNetworkSpec} {H' : ℝ} (T : RatS1Template N H')
    (gI : N.I → Fin T.KI) (sMax SMax : ℕ) (hs : ∀ p j, T.s p j ≤ sMax)
    (hS : ∀ p j e, (T.impl p).S j e ≤ SMax) :
    ∀ (n : ℕ) (v₀ : N.E → ℕ) (L : TreeLeaf (ratTemplateTree T gI n v₀)),
      (TreeLeaf.selCode L).length ≤ n * sMax ∧ ∀ e, TreeLeaf.payWidths L e ≤ n * SMax
  | 0, _, L => by
    refine treeLeaf_leaf_rec (P := fun L =>
      (TreeLeaf.selCode L).length ≤ 0 * sMax ∧ ∀ e, TreeLeaf.payWidths L e ≤ 0 * SMax) ?_ L
    exact ⟨by simp [TreeLeaf.selCode], fun _ => by simp [TreeLeaf.payWidths]⟩
  | n + 1, v₀, L => by
    refine treeLeaf_node_rec (P := fun L =>
      (TreeLeaf.selCode L).length ≤ (n + 1) * sMax ∧
        ∀ e, TreeLeaf.payWidths L e ≤ (n + 1) * SMax) ?_ L
    intro j sub
    have ih := ratTemplateTree_leaf_bounds' T gI sMax SMax hs hS n _ sub
    refine ⟨?_, fun e => ?_⟩
    · change (T.code (ratTemplatePickGE T v₀, gI) j ++ TreeLeaf.selCode sub).length ≤
        (n + 1) * sMax
      rw [List.length_append, T.hlen, Nat.succ_mul]
      have hsj := hs (ratTemplatePickGE T v₀, gI) j
      have ih1 := ih.1
      omega
    · change (T.impl (ratTemplatePickGE T v₀, gI)).S j e + TreeLeaf.payWidths sub e ≤
        (n + 1) * SMax
      have hSe := hS (ratTemplatePickGE T v₀, gI) j e
      have ih2 := ih.2 e
      rw [Nat.succ_mul]
      omega

end Superlinear.CompressionBridge
