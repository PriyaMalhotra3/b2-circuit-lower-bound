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
# C2: Wire Energy, Packing Contraction `126/127`, and Multi-Block Geometric Decay

Proofs of the six `C2` specifications of `Challenge.lean` (`compression.md §§3–7`).
-/

@[expose] public section

namespace Compression

/-! ### C2: Wire Energy, `6`-Site Packing Contraction `126/127`, and Iteration -/

/-- Uniform wire-energy Cauchy bound and concatenation Cauchy inequality (`compression.md §3`). -/
theorem wire_energy_cauchy_and_concat {ι : Type*} [Fintype ι] :
    (∀ (p : ℝ) (b : ι → ℝ), 0 < p → (Fintype.card ι : ℝ) * p = 1 →
      (∑ f : ι, b f) ^ 2 ≤ wireEnergy p b) ∧
    (∀ (p b : ι → ℝ), (∀ i : ι, 0 < p i) → 0 < ∑ i : ι, p i →
      (∑ i : ι, b i) ^ 2 / (∑ i : ι, p i) ≤ ∑ i : ι, b i ^ 2 / p i) := by
  refine ⟨fun p b hp hcard => ?_, fun p b hp _ => ?_⟩
  · have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ b (g := fun _ => p) (fun _ _ => hp)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, div_one] at h
    exact h
  · exact Finset.sq_sum_div_le_sum_sq_div Finset.univ b (fun i _ => hp i)

/-- The number of `i : Fin l` with `i.val < u` is `u` when `u ≤ l`. -/
theorem card_filter_fin_val_lt {l u : ℕ} (h : u ≤ l) :
    (Finset.univ.filter (fun i : Fin l => i.val < u)).card = u := by
  have hmap : (Finset.univ.filter (fun i : Fin l => i.val < u)).map Fin.valEmbedding =
      Finset.range u := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map, hmap, Finset.card_range]

/-- Exact and upper-bounded squared sum of `nearlyEqualSplit` (`compression.md §3`). -/
theorem nearly_equal_split_sq_sum {b l : ℕ} (hl : 1 ≤ l) :
    (∑ i : Fin l, nearlyEqualSplit b l i = b) ∧
    (∑ i : Fin l, ((nearlyEqualSplit b l i : ℝ)) ^ 2 =
      (b : ℝ) ^ 2 / (l : ℝ) +
        ((b % l : ℕ) : ℝ) * ((l - b % l : ℕ) : ℝ) / (l : ℝ)) ∧
    (∑ i : Fin l, ((nearlyEqualSplit b l i : ℝ)) ^ 2 ≤
      (b : ℝ) ^ 2 / (l : ℝ) + (l : ℝ) / 4) := by
  have hbqu : l * (b / l) + b % l = b := Nat.div_add_mod b l
  have hul : b % l < l := Nat.mod_lt _ (by omega)
  have hsplit : ∀ i : Fin l,
      nearlyEqualSplit b l i = if i.val < b % l then b / l + 1 else b / l := by
    intro i
    unfold nearlyEqualSplit
    split_ifs <;> rfl
  obtain ⟨q, hq⟩ : ∃ q, b / l = q := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, b % l = u := ⟨_, rfl⟩
  rw [hq, hu] at hbqu hsplit
  rw [hu] at hul
  rw [hu]
  have hcard : (Finset.univ.filter (fun i : Fin l => i.val < u)).card = u :=
    card_filter_fin_val_lt hul.le
  have hcard' : (Finset.univ.filter (fun i : Fin l => ¬ i.val < u)).card = l - u := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin l)))
      (fun i : Fin l => i.val < u)
    rw [Finset.card_univ, Fintype.card_fin, hcard] at this
    omega
  obtain ⟨w, hw⟩ : ∃ w, l = u + w := ⟨l - u, by omega⟩
  have hlw : l - u = w := by omega
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
  have hbR : (b : ℝ) = (l : ℝ) * q + u := by exact_mod_cast hbqu.symm
  have hlR : (l : ℝ) = u + w := by exact_mod_cast hw
  have hsq : ∑ i : Fin l, ((nearlyEqualSplit b l i : ℝ)) ^ 2 =
      (b : ℝ) ^ 2 / (l : ℝ) + (u : ℝ) * ((l - u : ℕ) : ℝ) / (l : ℝ) := by
    have hterm : ∀ i : Fin l, ((nearlyEqualSplit b l i : ℝ)) ^ 2 =
        if i.val < u then ((q : ℝ) + 1) ^ 2 else (q : ℝ) ^ 2 := by
      intro i
      rw [hsplit]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite, Finset.sum_const,
      Finset.sum_const, hcard, hcard', nsmul_eq_mul, nsmul_eq_mul, hlw, hbR]
    rw [hlR] at hlpos ⊢
    field_simp
    ring
  refine ⟨?_, hsq, ?_⟩
  · rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_ite, Finset.sum_const,
      Finset.sum_const, hcard, hcard', smul_eq_mul, smul_eq_mul, hlw]
    rw [hw] at hbqu
    linarith [hbqu]
  · rw [hsq]
    have hb4 : (u : ℝ) * ((l - u : ℕ) : ℝ) / (l : ℝ) ≤ (l : ℝ) / 4 := by
      rw [hlw, div_le_div_iff₀ hlpos (by norm_num), hlR]
      nlinarith [sq_nonneg ((w : ℝ) - u)]
    linarith

/-- Dot product over `ZMod 2` is additive in its second argument. -/
theorem f2Dot_add {k : ℕ} (a u v : Fin k → ZMod 2) :
    f2Dot a (u + v) = f2Dot a u + f2Dot a v := by
  simp only [f2Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Dot product over `ZMod 2` commutes with scalars in its second argument. -/
theorem f2Dot_smul {k : ℕ} (a u : Fin k → ZMod 2) (c : ZMod 2) :
    f2Dot a (c • u) = c * f2Dot a u := by
  simp only [f2Dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Dot product with a standard basis vector picks out a coordinate. -/
theorem f2Dot_single {k : ℕ} (a : Fin k → ZMod 2) (i : Fin k) :
    f2Dot a (Pi.single i 1) = a i := by
  simp [f2Dot, Pi.single_apply]

/-- Three vectors `(x1, y1)`, `(x2, y2)`, `(x3, y3)` of `ZMod 2 × ZMod 2` with `x1 ≠ y1`,
`x2 ≠ 0`, `y3 ≠ 0` span `ZMod 2 × ZMod 2`. -/
theorem zmod2_span (x1 y1 x2 y2 x3 y3 t1 t2 : ZMod 2) (h1 : x1 ≠ y1) (h2 : x2 ≠ 0)
    (h3 : y3 ≠ 0) : ∃ c1 c2 c3 : ZMod 2,
      c1 * x1 + c2 * x2 + c3 * x3 = t1 ∧ c1 * y1 + c2 * y2 + c3 * y3 = t2 := by
  revert x1 y1 x2 y2 x3 y3 t1 t2
  decide

/-- All fibers of an additive group homomorphism over its range have equal cardinality. -/
theorem addHom_fiber_card {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [DecidableEq H] (Φ : G →+ H) (x₀ : G) :
    (Finset.univ.filter (fun g => Φ g = Φ x₀)).card =
      (Finset.univ.filter (fun g => Φ g = 0)).card := by
  refine Finset.card_nbij' (fun g => g - x₀) (fun g => g + x₀) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [map_sub, hg, sub_self]
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [map_add, hg, zero_add]
  · intro g _
    simp
  · intro g _
    simp

/-- Pairwise independence of distinct nonzero `F_2` linear forms (`compression.md §4`). -/
theorem f2_linear_forms_balanced_pairs {k : ℕ} (a₁ a₂ τ : Fin k → ZMod 2)
    (h1 : a₁ ≠ 0) (h2 : a₂ ≠ 0) (hne : a₁ ≠ a₂) (b₁ b₂ : ZMod 2) :
    4 * (Finset.univ.filter (fun u : Fin k → ZMod 2 =>
      f2Dot a₁ u = b₁ ∧ f2Dot a₂ (u + τ) = b₂)).card = 2 ^ k := by
  classical
  let Φ : (Fin k → ZMod 2) →+ ZMod 2 × ZMod 2 :=
    { toFun := fun u => (f2Dot a₁ u, f2Dot a₂ u)
      map_zero' := by simp [f2Dot]
      map_add' := fun u v => by simp only [f2Dot_add, Prod.mk_add_mk] }
  have hΦ : ∀ u, Φ u = (f2Dot a₁ u, f2Dot a₂ u) := fun u => rfl
  have hsurj : ∀ h : ZMod 2 × ZMod 2, ∃ u, Φ u = h := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp h1
    obtain ⟨j₂, hj₂⟩ := Function.ne_iff.mp h2
    intro h
    obtain ⟨c1, c2, c3, e1, e2⟩ := zmod2_span (a₁ i) (a₂ i) (a₁ j₁) (a₂ j₁) (a₁ j₂) (a₂ j₂)
      h.1 h.2 hi hj₁ hj₂
    refine ⟨c1 • Pi.single i 1 + c2 • Pi.single j₁ 1 + c3 • Pi.single j₂ 1, ?_⟩
    rw [hΦ]
    simp only [f2Dot_add, f2Dot_smul, f2Dot_single]
    exact Prod.ext e1 e2
  have hfilter : Finset.univ.filter (fun u : Fin k → ZMod 2 =>
      f2Dot a₁ u = b₁ ∧ f2Dot a₂ (u + τ) = b₂) =
      Finset.univ.filter (fun u => Φ u = (b₁, b₂ - f2Dot a₂ τ)) := by
    apply Finset.filter_congr
    intro u _
    rw [hΦ, Prod.mk.injEq, f2Dot_add, eq_sub_iff_add_eq]
  have hall : ∀ h : ZMod 2 × ZMod 2, (Finset.univ.filter (fun u => Φ u = h)).card =
      (Finset.univ.filter (fun u => Φ u = 0)).card := by
    intro h
    obtain ⟨u, rfl⟩ := hsurj h
    exact addHom_fiber_card Φ u
  have htot := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin k → ZMod 2)))
    (t := (Finset.univ : Finset (ZMod 2 × ZMod 2))) (f := Φ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.sum_congr rfl (fun h _ => hall h), Finset.sum_const, Finset.card_univ,
    Finset.card_univ, smul_eq_mul, Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at htot
  rw [hfilter, hall]
  linarith

/-- Greedy tag offset selection (`compression.md §4`) and the `2d((d+1) + (d+1)^2)` exclusion
count bound. -/
theorem greedy_tag_offset_existence {n d : ℕ} {Tag : Type*} [AddCommGroup Tag] [Fintype Tag]
    (nbrs : Fin n → Finset (Fin n)) (hirr : ∀ x : Fin n, x ∉ nbrs x)
    (hsym : ∀ x y : Fin n, y ∈ nbrs x → x ∈ nbrs y)
    (selfForb : Fin n → Finset Tag) (pairForb : Fin n → Fin n → Finset Tag)
    (hpairsym : ∀ x y : Fin n, pairForb x y = pairForb y x)
    (hcard : ∀ x : Fin n,
      (selfForb x).card + ∑ y ∈ nbrs x, (pairForb x y).card < Fintype.card Tag) :
    (∃ phi : Fin n → Tag,
      (∀ x : Fin n, phi x ∉ selfForb x) ∧
      (∀ x y : Fin n, y ∈ nbrs x → phi x + phi y ∉ pairForb x y)) ∧
    (∀ (nbrs' : Fin n → Finset (Fin n)) (selfF : Fin n → Finset Tag)
        (pairF : Fin n → Fin n → Finset Tag),
      (∀ x : Fin n, (nbrs' x).card ≤ 2 * d) →
      (∀ x : Fin n, (selfF x).card ≤ 2 * d * (d + 1)) →
      (∀ x y : Fin n, (pairF x y).card ≤ (d + 1) ^ 2) →
      2 * d * ((d + 1) + (d + 1) ^ 2) < Fintype.card Tag →
      ∀ x : Fin n, (selfF x).card + ∑ y ∈ nbrs' x, (pairF x y).card < Fintype.card Tag) := by
  classical
  refine ⟨?_, ?_⟩
  · have main : ∀ m : ℕ, m ≤ n → ∃ phi : Fin n → Tag,
        (∀ x : Fin n, x.val < m → phi x ∉ selfForb x) ∧
        (∀ x y : Fin n, x.val < m → y.val < m → y ∈ nbrs x →
          phi x + phi y ∉ pairForb x y) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨0, fun x hx => absurd hx (Nat.not_lt_zero _),
          fun x _ hx => absurd hx (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro hm
        obtain ⟨phi, hself, hpair⟩ := ih (by omega)
        obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin n, x₀.val = m := ⟨⟨m, by omega⟩, rfl⟩
        let B : Finset Tag := selfForb x₀ ∪
          (nbrs x₀).biUnion (fun y => (pairForb x₀ y).image (fun s => s - phi y))
        have hB : B.card < (Finset.univ : Finset Tag).card := by
          rw [Finset.card_univ]
          calc B.card ≤ (selfForb x₀).card +
                ((nbrs x₀).biUnion (fun y => (pairForb x₀ y).image (fun s => s - phi y))).card :=
                Finset.card_union_le _ _
            _ ≤ (selfForb x₀).card + ∑ y ∈ nbrs x₀, (pairForb x₀ y).card := by
                gcongr
                exact Finset.card_biUnion_le.trans
                  (Finset.sum_le_sum fun y _ => Finset.card_image_le)
            _ < Fintype.card Tag := hcard x₀
        obtain ⟨t, -, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
        have hlt : ∀ x : Fin n, x.val < m + 1 → x ≠ x₀ → x.val < m := by
          intro x hx hxe
          have : x.val ≠ m := fun h => hxe (Fin.ext (h.trans hx₀.symm))
          omega
        refine ⟨fun x => if x = x₀ then t else phi x, ?_, ?_⟩
        · intro x hx
          by_cases hxe : x = x₀
          · subst hxe
            dsimp only
            rw [if_pos rfl]
            exact fun h => ht (Finset.mem_union_left _ h)
          · dsimp only
            rw [if_neg hxe]
            exact hself x (hlt x hx hxe)
        · intro x y hx hy hxy
          by_cases hxe : x = x₀ <;> by_cases hye : y = x₀
          · subst hxe
            subst hye
            exact absurd hxy (hirr _)
          · subst hxe
            dsimp only
            rw [if_pos rfl, if_neg hye]
            intro h
            apply ht
            apply Finset.mem_union_right
            rw [Finset.mem_biUnion]
            exact ⟨y, hxy, Finset.mem_image.2 ⟨t + phi y, h, add_sub_cancel_right _ _⟩⟩
          · subst hye
            dsimp only
            rw [if_neg hxe, if_pos rfl]
            intro h
            apply ht
            apply Finset.mem_union_right
            rw [Finset.mem_biUnion]
            refine ⟨x, hsym x y hxy, Finset.mem_image.2 ⟨phi x + t, ?_, add_sub_cancel_left _ _⟩⟩
            rw [hpairsym]
            exact h
          · dsimp only
            rw [if_neg hxe, if_neg hye]
            exact hpair x y (hlt x hx hxe) (hlt y hy hye) hxy
    obtain ⟨phi, hself, hpair⟩ := main n le_rfl
    exact ⟨phi, fun x => hself x x.isLt, fun x y hxy => hpair x y x.isLt y.isLt hxy⟩
  · intro nbrs' selfF pairF hn hs hp hT x
    have h1 : ∑ y ∈ nbrs' x, (pairF x y).card ≤ (nbrs' x).card * (d + 1) ^ 2 := by
      have := Finset.sum_le_card_nsmul (nbrs' x) (fun y => (pairF x y).card) ((d + 1) ^ 2)
        (fun y _ => hp x y)
      rw [smul_eq_mul] at this
      exact this
    have h2 : (nbrs' x).card * (d + 1) ^ 2 ≤ 2 * d * (d + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (hn x)
    have h3 := hs x
    nlinarith

/-- The packing contraction factor equals `126 / 127`. -/
theorem rho0_eq : rho0 = 126 / 127 := by
  unfold rho0
  norm_num

/-- Single-step packing contraction `ρ₀ = 126 / 127` and quantized parallel-arc split bound
(`compression.md §5`). -/
theorem packing_contraction_126_127 :
    rho0 = 126 / 127 ∧
    (∀ {Lc E_sup S1 S2 Lc_new err₁ err₂ : ℝ},
      E_sup ≤ (63 / 32 : ℝ) * Lc + err₁ → S1 + S2 = E_sup →
      Lc_new ≤ min S1 S2 / (1 - 1 / 128 : ℝ) + err₂ →
      Lc_new ≤ rho0 * Lc + (64 / 127 : ℝ) * err₁ + err₂) ∧
    (∀ {l_e v : ℕ} {p q_e p' ζ : ℝ},
      1 ≤ l_e → 0 < p → 0 < q_e → 0 < p' → ζ < 1 →
      (1 - ζ) * (p * q_e) ≤ (l_e : ℝ) * p' →
      ∑ i : Fin l_e, ((nearlyEqualSplit v l_e i : ℝ)) ^ 2 / p' ≤
        (v : ℝ) ^ 2 / ((1 - ζ) * p * q_e) + (l_e : ℝ) / (4 * p')) := by
  refine ⟨rho0_eq, ?_, ?_⟩
  · intro Lc E_sup S1 S2 Lc_new err₁ err₂ hE hS hL
    have hm1 := min_le_left S1 S2
    have hm2 := min_le_right S1 S2
    have hdiv : min S1 S2 / (1 - 1 / 128 : ℝ) = min S1 S2 * (128 / 127) := by ring
    rw [hdiv] at hL
    rw [rho0_eq]
    nlinarith
  · intro l_e v p q_e p' ζ hl hp hq hp' hζ hpq
    have h3 := (nearly_equal_split_sq_sum (b := v) hl).2.2
    rw [← Finset.sum_div]
    have hA : 0 < (1 - ζ) * p * q_e := mul_pos (mul_pos (by linarith) hp) hq
    have hle : (1 - ζ) * p * q_e ≤ (l_e : ℝ) * p' := by rw [mul_assoc]; exact hpq
    calc (∑ i : Fin l_e, ((nearlyEqualSplit v l_e i : ℝ)) ^ 2) / p' ≤
          ((v : ℝ) ^ 2 / l_e + (l_e : ℝ) / 4) / p' := by gcongr
      _ = (v : ℝ) ^ 2 / ((l_e : ℝ) * p') + (l_e : ℝ) / (4 * p') := by
          rw [add_div, div_div, div_div]
      _ ≤ (v : ℝ) ^ 2 / ((1 - ζ) * p * q_e) + (l_e : ℝ) / (4 * p') := by
          gcongr ?_ + _
          exact div_le_div_of_nonneg_left (sq_nonneg _) hA hle

/-- Existence of `s₀` with `C_* ρ₀^{s₀} ≤ 1/4` and multi-block energy decay `F_t = O(2^(-t) P₀ W₀)`
(`compression.md §7`, eq. (19)). -/
theorem block_iteration_geometric_decay_eq19 :
    (∀ Cstar : ℝ, 0 < Cstar → ∃ s₀ : ℕ, 1 ≤ s₀ ∧ Cstar * rho0 ^ s₀ ≤ 1 / 4) ∧
    (∀ {P₀ κ c d₀ W₀ : ℝ} (Lc : ℕ → ℝ),
      0 ≤ P₀ → 2 < κ → 0 ≤ c → 0 ≤ d₀ → 0 ≤ W₀ →
      (∀ i : ℕ, 0 ≤ Lc i) →
      (∀ i : ℕ, Lc (i + 1) ≤ Lc i / 4 + c * (P₀ / κ ^ i) ^ 2) →
      (∀ t : ℕ, Lc t ≤ (4 : ℝ)⁻¹ ^ t *
        (Lc 0 + 4 * c * P₀ ^ 2 * ∑ i ∈ Finset.range t, (4 / κ ^ 2) ^ i)) ∧
      (∀ t : ℕ, Lc t ≤ (4 : ℝ)⁻¹ ^ t *
        (Lc 0 + 4 * c * P₀ ^ 2 / (1 - 4 / κ ^ 2))) ∧
      (Lc 0 ≤ (P₀ * d₀ * W₀) ^ 2 → ∀ t : ℕ, Real.sqrt (Lc t) ≤
        (2 : ℝ)⁻¹ ^ t * P₀ * (d₀ * W₀ + Real.sqrt (4 * c / (1 - 4 / κ ^ 2))))) := by
  refine ⟨?_, ?_⟩
  · intro Cstar hC
    have hr0 : 0 ≤ rho0 := by rw [rho0_eq]; norm_num
    have hr1 : rho0 < 1 := by rw [rho0_eq]; norm_num
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (4 * Cstar) by positivity) hr1
    refine ⟨n + 1, by omega, ?_⟩
    have h0 : 0 ≤ rho0 ^ n := pow_nonneg hr0 n
    have h2 : rho0 ^ n * rho0 ≤ rho0 ^ n := mul_le_of_le_one_right h0 hr1.le
    rw [lt_div_iff₀ (by positivity)] at hn
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left h2 hC.le]
  · intro P₀ κ c d₀ W₀ Lc hP hκ hc hd hW _ hrec
    have hκpos : 0 < κ := by linarith
    have hκne : κ ≠ 0 := hκpos.ne'
    set r : ℝ := 4 / κ ^ 2 with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      rw [hr, div_lt_one (pow_pos hκpos 2)]
      nlinarith
    have h4 : (0 : ℝ) ≤ 4 * c * P₀ ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hc) (sq_nonneg _)
    have part1 : ∀ t : ℕ, Lc t ≤ (4 : ℝ)⁻¹ ^ t *
        (Lc 0 + 4 * c * P₀ ^ 2 * ∑ i ∈ Finset.range t, r ^ i) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have key : (4 : ℝ)⁻¹ ^ (t + 1) * (4 * c * P₀ ^ 2 * r ^ t) = c * (P₀ / κ ^ t) ^ 2 := by
          have hX : (4 : ℝ) ^ t ≠ 0 := by positivity
          have hK : κ ^ t ≠ 0 := pow_ne_zero _ hκne
          rw [hr, pow_succ, inv_pow, div_pow, ← pow_mul, mul_comm 2 t, pow_mul, div_pow]
          generalize (4 : ℝ) ^ t = X at hX ⊢
          generalize κ ^ t = K at hK ⊢
          field_simp
        calc Lc (t + 1) ≤ Lc t / 4 + c * (P₀ / κ ^ t) ^ 2 := hrec t
          _ ≤ (4 : ℝ)⁻¹ ^ t * (Lc 0 + 4 * c * P₀ ^ 2 * ∑ i ∈ Finset.range t, r ^ i) / 4 +
              c * (P₀ / κ ^ t) ^ 2 := by gcongr
          _ = _ := by
            rw [Finset.sum_range_succ, ← key, pow_succ]
            ring
    have geom : ∀ t : ℕ, (∑ i ∈ Finset.range t, r ^ i) * (1 - r) = 1 - r ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        ring
    have geom_le : ∀ t : ℕ, ∑ i ∈ Finset.range t, r ^ i ≤ 1 / (1 - r) := by
      intro t
      rw [le_div_iff₀ (by linarith), geom t]
      have := pow_nonneg hr0 t
      linarith
    have part2 : ∀ t : ℕ, Lc t ≤ (4 : ℝ)⁻¹ ^ t * (Lc 0 + 4 * c * P₀ ^ 2 / (1 - r)) := by
      intro t
      refine (part1 t).trans ?_
      have h5 : 4 * c * P₀ ^ 2 * ∑ i ∈ Finset.range t, r ^ i ≤ 4 * c * P₀ ^ 2 / (1 - r) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (geom_le t) h4
      gcongr
    refine ⟨part1, part2, ?_⟩
    intro h0 t
    have hA : 0 ≤ 4 * c / (1 - r) := div_nonneg (by linarith) (by linarith)
    set S : ℝ := Real.sqrt (4 * c / (1 - r)) with hS
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    have hS2 : S ^ 2 = 4 * c / (1 - r) := Real.sq_sqrt hA
    have hq : ((2 : ℝ)⁻¹ ^ t) ^ 2 = (4 : ℝ)⁻¹ ^ t := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have e : 4 * c * P₀ ^ 2 / (1 - r) = P₀ ^ 2 * S ^ 2 := by
      rw [hS2]
      ring
    rw [Real.sqrt_le_left
      (mul_nonneg (mul_nonneg (by positivity) hP) (add_nonneg (mul_nonneg hd hW) hS0))]
    calc Lc t ≤ (4 : ℝ)⁻¹ ^ t * ((P₀ * d₀ * W₀) ^ 2 + P₀ ^ 2 * S ^ 2) := by
          rw [← e]
          exact (part2 t).trans (by gcongr)
      _ ≤ (4 : ℝ)⁻¹ ^ t * (P₀ ^ 2 * (d₀ * W₀ + S) ^ 2) := by
          gcongr
          nlinarith [mul_nonneg (sq_nonneg P₀) (mul_nonneg (mul_nonneg hd hW) hS0)]
      _ = _ := by
        rw [← hq]
        ring

end Compression
