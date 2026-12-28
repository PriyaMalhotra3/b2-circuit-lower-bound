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

public import ModelTransfer.Circuits

/-!
# `T5`: multilinear gates, coordinate folding, reachability squaring, and XOR elimination

Proves the three `T5` specifications of `Challenge.lean`:

* `bivariate_multilin_gate`: composing `bivariateGatePoly op` with disjoint `X`/`Y` lifts of
  multilinear `A`, `B` is multilinear, has total degree `≤ 2 * l`, and computes `op`.
* `coord_fold_step_preserves_multilin`: one coordinate-folding step preserves multilinearity,
  eliminates `Y_i`, preserves prior eliminations, and agrees with `T` on the diagonal.
* `t5_full_folding_and_reachability_squaring`: full folding, `l`-fold reachability squaring on
  `Fin l → Bool`, and sequential XOR elimination.
-/

@[expose] public section

namespace ModelTransfer

open MvPolynomial

/-! ### Generic degree bounds -/

section Generic

variable {F : Type*} [CommRing F]

/-- A generic bound for the four-term gate expansion against any subadditive degree function. -/
theorem t5_gate_le {σ : Type*} (d : MvPolynomial σ F → ℕ)
    (hadd : ∀ p q, d (p + q) ≤ max (d p) (d q))
    (hmul : ∀ p q, d (p * q) ≤ d p + d q)
    (hC : ∀ c, d (C c) = 0) (hsub : ∀ p, d (1 - p) ≤ d p)
    (P Q : MvPolynomial σ F) (c₀₀ c₀₁ c₁₀ c₁₁ : F) :
    d (C c₀₀ * (1 - P) * (1 - Q) + C c₀₁ * (1 - P) * Q + C c₁₀ * P * (1 - Q) +
      C c₁₁ * P * Q) ≤ d P + d Q := by
  have h3 : ∀ (c : F) (p q : MvPolynomial σ F), d p ≤ d P → d q ≤ d Q →
      d (C c * p * q) ≤ d P + d Q := by
    intro c p q hp hq
    have h1 := hmul (C c * p) q
    have h2 := hmul (C c) p
    rw [hC] at h2
    omega
  refine (hadd _ _).trans (max_le ((hadd _ _).trans
    (max_le ((hadd _ _).trans (max_le ?_ ?_)) ?_)) ?_)
  · exact h3 _ _ _ (hsub P) (hsub Q)
  · exact h3 _ _ _ (hsub P) le_rfl
  · exact h3 _ _ _ le_rfl (hsub Q)
  · exact h3 _ _ _ le_rfl le_rfl

theorem t5_degreeOf_one_sub_le {σ : Type*} (v : σ) (p : MvPolynomial σ F) :
    (1 - p).degreeOf v ≤ p.degreeOf v := by
  have h := degreeOf_sub_le v (1 : MvPolynomial σ F) p
  rw [degreeOf_one] at h
  omega

theorem t5_totalDegree_one_sub_le {σ : Type*} (p : MvPolynomial σ F) :
    (1 - p).totalDegree ≤ p.totalDegree := by
  have h := totalDegree_sub (1 : MvPolynomial σ F) p
  rw [totalDegree_one] at h
  omega

theorem t5_degreeOf_eq_zero_of_notMem {σ : Type*} {p : MvPolynomial σ F} {v : σ}
    (h : v ∉ p.vars) : p.degreeOf v = 0 := by
  by_contra h'
  exact h (mem_vars_iff_degreeOf_ne_zero.mpr h')

theorem t5_degreeOf_rename_eq_zero {σ τ : Type*} (f : σ → τ) (p : MvPolynomial σ F) (v : τ)
    (hv : ∀ i, f i ≠ v) : (rename f p).degreeOf v = 0 := by
  apply t5_degreeOf_eq_zero_of_notMem
  intro h
  obtain ⟨i, -, hi⟩ := mem_vars_rename f p h
  exact hv i hi

theorem t5_degreeOf_X_le_one {σ : Type*} (v w : σ) :
    (X w : MvPolynomial σ F).degreeOf v ≤ 1 := by
  refine degreeOf_le_iff.mpr fun m hm => ?_
  have hm' : m ∈ ({Finsupp.single w 1} : Finset (σ →₀ ℕ)) := support_monomial_subset hm
  rw [Finset.mem_singleton] at hm'
  subst hm'
  classical
  rw [Finsupp.single_apply]
  split_ifs <;> omega

/-- Degree bound for `bind₁` when every substituted polynomial except `g v` avoids `v`. -/
theorem t5_degreeOf_bind₁_le {σ : Type*} (g : σ → MvPolynomial σ F) (v : σ)
    (hg : ∀ w, w ≠ v → (g w).degreeOf v = 0) (T : MvPolynomial σ F) :
    (bind₁ g T).degreeOf v ≤ T.degreeOf v * (g v).degreeOf v := by
  conv_lhs => rw [T.as_sum, map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [bind₁_monomial]
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
  have hmv : m v ≤ T.degreeOf v := degreeOf_le_iff.mp le_rfl m hm
  calc ∑ w ∈ m.support, (g w ^ m w).degreeOf v
      ≤ ∑ w ∈ m.support, m w * (g w).degreeOf v :=
        Finset.sum_le_sum fun w _ => degreeOf_pow_le _ _ _
    _ ≤ m v * (g v).degreeOf v := by
        rw [Finset.sum_eq_single v (fun w _ hw => by rw [hg w hw, mul_zero])
          (fun hv => by rw [Finsupp.notMem_support_iff.mp hv, zero_mul])]
    _ ≤ T.degreeOf v * (g v).degreeOf v := Nat.mul_le_mul_right _ hmv

end Generic

/-! ### `vecConcat` and index facts -/

section Index

theorem t5_vecConcat_castAdd {α : Type*} {l : ℕ} (x y : Fin l → α) (j : Fin l) :
    vecConcat x y (Fin.castAdd l j) = x j := by
  simp [vecConcat]

theorem t5_vecConcat_natAdd {α : Type*} {l : ℕ} (x y : Fin l → α) (j : Fin l) :
    vecConcat x y (Fin.natAdd l j) = y j := by
  simp [vecConcat]

theorem t5_castAdd_ne_natAdd {l : ℕ} (i j : Fin l) : Fin.castAdd l i ≠ Fin.natAdd l j := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  have := i.isLt
  omega

end Index

/-! ### Bivariate gate composition -/

section Gate

variable {F : Type*} [CommRing F]

theorem t5_compose_eq {l : ℕ} (op : Bool → Bool → Bool) (A B : MvPolynomial (Fin l) F) :
    composeBivariateGate op A B =
      C (boolToField (op false false)) * (1 - rename (Fin.castAdd l) A) *
          (1 - rename (Fin.natAdd l) B) +
        C (boolToField (op false true)) * (1 - rename (Fin.castAdd l) A) *
          rename (Fin.natAdd l) B +
        C (boolToField (op true false)) * rename (Fin.castAdd l) A *
          (1 - rename (Fin.natAdd l) B) +
        C (boolToField (op true true)) * rename (Fin.castAdd l) A * rename (Fin.natAdd l) B := by
  simp [composeBivariateGate, bivariateGatePoly]

theorem t5_compose_multilinear {l : ℕ} (op : Bool → Bool → Bool) (A B : MvPolynomial (Fin l) F)
    (hA : IsMultilinear A) (hB : IsMultilinear B) :
    IsMultilinear (composeBivariateGate op A B) := by
  intro v
  rw [t5_compose_eq]
  refine (t5_gate_le (degreeOf v) (degreeOf_add_le v) (degreeOf_mul_le v)
    (fun c => degreeOf_C c v) (t5_degreeOf_one_sub_le v) _ _ _ _ _ _).trans ?_
  induction v using Fin.addCases with
  | left j =>
    rw [degreeOf_rename_of_injective (Fin.castAdd_injective _ _),
      t5_degreeOf_rename_eq_zero _ _ _ (fun k => (t5_castAdd_ne_natAdd j k).symm)]
    exact hA j
  | right j =>
    rw [degreeOf_rename_of_injective (Fin.natAdd_injective _ _),
      t5_degreeOf_rename_eq_zero _ _ _ (fun k => t5_castAdd_ne_natAdd k j)]
    simpa using hB j

theorem t5_compose_totalDegree {l : ℕ} (op : Bool → Bool → Bool) (A B : MvPolynomial (Fin l) F)
    (hAd : A.totalDegree ≤ l) (hBd : B.totalDegree ≤ l) :
    (composeBivariateGate op A B).totalDegree ≤ 2 * l := by
  rw [t5_compose_eq]
  refine (t5_gate_le totalDegree totalDegree_add totalDegree_mul totalDegree_C
    t5_totalDegree_one_sub_le _ _ _ _ _ _).trans ?_
  have h1 := totalDegree_rename_le (Fin.castAdd l) A
  have h2 := totalDegree_rename_le (Fin.natAdd l) B
  omega

theorem t5_compose_eval {l : ℕ} (op : Bool → Bool → Bool) (A B : MvPolynomial (Fin l) F)
    (x y : Fin l → Bool) (a b : Bool)
    (ha : MvPolynomial.eval (boolToField ∘ x) A = boolToField a)
    (hb : MvPolynomial.eval (boolToField ∘ y) B = boolToField b) :
    MvPolynomial.eval (vecConcat (boolToField ∘ x) (boolToField ∘ y))
      (composeBivariateGate op A B) = boolToField (op a b) := by
  have hA' : MvPolynomial.eval (vecConcat (boolToField ∘ x) (boolToField ∘ y))
      (rename (Fin.castAdd l) A) = boolToField a := by
    have e : vecConcat (boolToField ∘ x) (boolToField ∘ y) ∘ Fin.castAdd l =
        (boolToField ∘ x : Fin l → F) := funext fun j => t5_vecConcat_castAdd _ _ j
    rw [eval_rename, e, ha]
  have hB' : MvPolynomial.eval (vecConcat (boolToField ∘ x) (boolToField ∘ y))
      (rename (Fin.natAdd l) B) = boolToField b := by
    have e : vecConcat (boolToField ∘ x) (boolToField ∘ y) ∘ Fin.natAdd l =
        (boolToField ∘ y : Fin l → F) := funext fun j => t5_vecConcat_natAdd _ _ j
    rw [eval_rename, e, hb]
  rw [t5_compose_eq]
  simp only [map_add, map_mul, map_sub, map_one, eval_C, hA', hB']
  cases a <;> cases b <;> simp [boolToField]

end Gate

theorem bivariate_multilin_gate {F : Type*} [CommRing F] {l : ℕ}
    (op : Bool → Bool → Bool) (A B : MvPolynomial (Fin l) F)
    (hA : IsMultilinear A) (hB : IsMultilinear B)
    (hAd : A.totalDegree ≤ l) (hBd : B.totalDegree ≤ l) :
    IsMultilinear (composeBivariateGate op A B) ∧
    (composeBivariateGate op A B).totalDegree ≤ 2 * l ∧
    ∀ (x y : Fin l → Bool) (a b : Bool),
      MvPolynomial.eval (boolToField ∘ x) A = boolToField a →
      MvPolynomial.eval (boolToField ∘ y) B = boolToField b →
      MvPolynomial.eval (vecConcat (boolToField ∘ x) (boolToField ∘ y))
        (composeBivariateGate op A B) = boolToField (op a b) :=
  ⟨t5_compose_multilinear op A B hA hB, t5_compose_totalDegree op A B hAd hBd,
    fun x y a b ha hb => t5_compose_eval op A B x y a b ha hb⟩

/-! ### Coordinate folding -/

section Fold

variable {F : Type*} [CommRing F]

theorem t5_eval_substXY {l : ℕ} (T : MvPolynomial (Fin (l + l)) F) (i : Fin l) (c : F)
    (f : Fin (l + l) → F) :
    MvPolynomial.eval f (substXY T i c) =
      MvPolynomial.eval
        (fun v => if v = Fin.castAdd l i ∨ v = Fin.natAdd l i then c else f v) T := by
  change eval₂Hom (RingHom.id F) f (bind₁ _ T) = eval₂Hom (RingHom.id F) _ T
  rw [eval₂Hom_bind₁]
  refine congrArg (fun g => eval₂Hom (RingHom.id F) g T) (funext fun v => ?_)
  split_ifs <;> simp

theorem t5_degreeOf_substXY_le {l : ℕ} (T : MvPolynomial (Fin (l + l)) F) (i : Fin l) (c : F)
    (v : Fin (l + l)) : (substXY T i c).degreeOf v ≤ T.degreeOf v := by
  unfold substXY
  refine (t5_degreeOf_bind₁_le _ v ?_ T).trans ?_
  · intro w hw
    split_ifs
    · exact degreeOf_C _ _
    · exact degreeOf_X_of_ne (Ne.symm hw)
  · split_ifs
    · rw [degreeOf_C, mul_zero]
      exact Nat.zero_le _
    · calc _ ≤ T.degreeOf v * 1 := Nat.mul_le_mul_left _ (t5_degreeOf_X_le_one v v)
        _ = _ := mul_one _

theorem t5_degreeOf_substXY_eq_zero {l : ℕ} (T : MvPolynomial (Fin (l + l)) F) (i : Fin l)
    (c : F) (v : Fin (l + l)) (hv : v = Fin.castAdd l i ∨ v = Fin.natAdd l i) :
    (substXY T i c).degreeOf v = 0 := by
  unfold substXY
  refine Nat.eq_zero_of_le_zero ((t5_degreeOf_bind₁_le _ v ?_ T).trans ?_)
  · intro w hw
    split_ifs
    · exact degreeOf_C _ _
    · exact degreeOf_X_of_ne (Ne.symm hw)
  · rw [if_pos hv, degreeOf_C, mul_zero]

theorem t5_degreeOf_coordFoldStep_le {l : ℕ} (T : MvPolynomial (Fin (l + l)) F) (i : Fin l)
    (v : Fin (l + l)) :
    (coordFoldStep T i).degreeOf v ≤
      max ((1 - X (Fin.castAdd l i) : MvPolynomial (Fin (l + l)) F).degreeOf v +
          (substXY T i 0).degreeOf v)
        ((X (Fin.castAdd l i) : MvPolynomial (Fin (l + l)) F).degreeOf v +
          (substXY T i 1).degreeOf v) := by
  unfold coordFoldStep
  exact (degreeOf_add_le _ _ _).trans (max_le_max (degreeOf_mul_le _ _ _) (degreeOf_mul_le _ _ _))

theorem t5_degreeOf_coordFoldStep_le_of_ne {l : ℕ} (T : MvPolynomial (Fin (l + l)) F)
    (i : Fin l) (v : Fin (l + l)) (hv : v ≠ Fin.castAdd l i) :
    (coordFoldStep T i).degreeOf v ≤
      max ((substXY T i 0).degreeOf v) ((substXY T i 1).degreeOf v) := by
  have h := t5_degreeOf_coordFoldStep_le T i v
  have h1 := t5_degreeOf_one_sub_le v (X (Fin.castAdd l i) : MvPolynomial (Fin (l + l)) F)
  rw [degreeOf_X_of_ne hv] at h1 h
  omega

omit [CommRing F] in
theorem t5_fun_update_eq_self {l : ℕ} (p : Fin (l + l) → F) (i : Fin l) (c : F)
    (h1 : p (Fin.castAdd l i) = c) (h2 : p (Fin.natAdd l i) = c) :
    (fun v => if v = Fin.castAdd l i ∨ v = Fin.natAdd l i then c else p v) = p := by
  funext v
  split_ifs with h
  · rcases h with rfl | rfl
    · exact h1.symm
    · exact h2.symm
  · rfl

end Fold

theorem coord_fold_step_preserves_multilin {F : Type*} [CommRing F] {l : ℕ}
    (T : MvPolynomial (Fin (l + l)) F) (hT : IsMultilinear T) (i : Fin l) :
    IsMultilinear (coordFoldStep T i) ∧
    (coordFoldStep T i).degreeOf (Fin.natAdd l i) = 0 ∧
    (∀ j : Fin l, T.degreeOf (Fin.natAdd l j) = 0 →
      (coordFoldStep T i).degreeOf (Fin.natAdd l j) = 0) ∧
    ∀ x y : Fin l → Bool, y i = x i →
      MvPolynomial.eval (vecConcat (boolToField ∘ x) (boolToField ∘ y)) (coordFoldStep T i) =
        MvPolynomial.eval (vecConcat (boolToField ∘ x) (boolToField ∘ y)) T := by
  refine ⟨fun v => ?_, ?_, fun j hj => ?_, ?_⟩
  · by_cases hv : v = Fin.castAdd l i
    · refine (t5_degreeOf_coordFoldStep_le T i v).trans ?_
      rw [t5_degreeOf_substXY_eq_zero T i 0 v (Or.inl hv),
        t5_degreeOf_substXY_eq_zero T i 1 v (Or.inl hv)]
      have h1 := t5_degreeOf_one_sub_le v (X (Fin.castAdd l i) : MvPolynomial (Fin (l + l)) F)
      have h2 := t5_degreeOf_X_le_one (F := F) v (Fin.castAdd l i)
      omega
    · have h := t5_degreeOf_coordFoldStep_le_of_ne T i v hv
      have h0 := t5_degreeOf_substXY_le T i 0 v
      have h1 := t5_degreeOf_substXY_le T i 1 v
      have h2 := hT v
      omega
  · have h := t5_degreeOf_coordFoldStep_le_of_ne T i _ (t5_castAdd_ne_natAdd i i).symm
    rw [t5_degreeOf_substXY_eq_zero T i 0 _ (Or.inr rfl),
      t5_degreeOf_substXY_eq_zero T i 1 _ (Or.inr rfl)] at h
    omega
  · have h := t5_degreeOf_coordFoldStep_le_of_ne T i _ (t5_castAdd_ne_natAdd i j).symm
    have h0 := t5_degreeOf_substXY_le T i 0 (Fin.natAdd l j)
    have h1 := t5_degreeOf_substXY_le T i 1 (Fin.natAdd l j)
    omega
  · intro x y hxy
    set p : Fin (l + l) → F := vecConcat (boolToField ∘ x) (boolToField ∘ y) with hp
    have h1 : p (Fin.castAdd l i) = boolToField (x i) := by
      rw [hp, t5_vecConcat_castAdd, Function.comp_apply]
    have h2 : p (Fin.natAdd l i) = boolToField (x i) := by
      rw [hp, t5_vecConcat_natAdd, Function.comp_apply, hxy]
    simp only [coordFoldStep, map_add, map_mul, map_sub, map_one, eval_X, t5_eval_substXY]
    cases hx : x i
    · have e : boolToField false = (0 : F) := by simp [boolToField]
      rw [hx, e] at h1 h2
      rw [t5_fun_update_eq_self p i 0 h1 h2, h1]
      simp
    · have e : boolToField true = (1 : F) := by simp [boolToField]
      rw [hx, e] at h1 h2
      rw [t5_fun_update_eq_self p i 1 h1 h2, h1]
      simp

/-! ### Full folding -/

section FullFold

variable {F : Type*} [CommRing F]

theorem t5_foldCoordsPrefix_spec {l : ℕ} (T : MvPolynomial (Fin (l + l)) F)
    (hT : IsMultilinear T) :
    ∀ k : ℕ, k ≤ l →
      IsMultilinear (foldCoordsPrefix T k) ∧
      (∀ j : Fin l, j.val < k → (foldCoordsPrefix T k).degreeOf (Fin.natAdd l j) = 0) ∧
      ∀ x : Fin l → Bool,
        MvPolynomial.eval (vecConcat (boolToField ∘ x) (boolToField ∘ x))
            (foldCoordsPrefix T k) =
          MvPolynomial.eval (vecConcat (boolToField ∘ x) (boolToField ∘ x)) T
  | 0, _ => ⟨hT, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ => rfl⟩
  | k + 1, hk => by
    have hk' : k < l := hk
    obtain ⟨ihm, ihz, ihe⟩ := t5_foldCoordsPrefix_spec T hT k (by omega)
    obtain ⟨m, z, pres, ev⟩ := coord_fold_step_preserves_multilin _ ihm ⟨k, hk'⟩
    have hfold : foldCoordsPrefix T (k + 1) = coordFoldStep (foldCoordsPrefix T k) ⟨k, hk'⟩ := by
      simp [foldCoordsPrefix, hk']
    rw [hfold]
    refine ⟨m, fun j hj => ?_, fun x => (ev x x rfl).trans (ihe x)⟩
    by_cases hjk : j.val = k
    · have : j = ⟨k, hk'⟩ := Fin.ext hjk
      rw [this]
      exact z
    · exact pres j (ihz j (by omega))

theorem t5_eval_vecConcat_indep {l : ℕ} (Q : MvPolynomial (Fin (l + l)) F)
    (hQ : ∀ j : Fin l, Q.degreeOf (Fin.natAdd l j) = 0) (x y y' : Fin l → F) :
    MvPolynomial.eval (vecConcat x y) Q = MvPolynomial.eval (vecConcat x y') Q := by
  change eval₂ (RingHom.id F) _ Q = eval₂ (RingHom.id F) _ Q
  apply eval₂_congr
  intro v c hv hc
  induction v using Fin.addCases with
  | left j => rw [t5_vecConcat_castAdd, t5_vecConcat_castAdd]
  | right j =>
    exfalso
    have h0 := degreeOf_le_iff.mp (le_of_eq (hQ j)) c (mem_support_iff.mpr hc)
    exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero h0)

end FullFold

/-! ### Reachability squaring -/

section Reach

/-- A walk of exactly `n` `Step`-edges from `u` to `v`, presented as a function `ℕ → α`. -/
def T5PathN {α : Type*} (Step : α → α → Prop) (n : ℕ) (u v : α) : Prop :=
  ∃ f : ℕ → α, f 0 = u ∧ f n = v ∧ ∀ i < n, Step (f i) (f (i + 1))

theorem t5_reachSq_to_rtg {α : Type*} (Step : α → α → Prop) :
    ∀ (k : ℕ) (u v : α), reachSq Step k u v → Relation.ReflTransGen Step u v
  | 0, u, v, h => by
    simp only [reachSq] at h
    rcases h with rfl | h
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h
  | k + 1, u, v, h => by
    simp only [reachSq] at h
    obtain ⟨w, h1, h2⟩ := h
    exact (t5_reachSq_to_rtg Step k u w h1).trans (t5_reachSq_to_rtg Step k w v h2)

theorem t5_pathN_to_reachSq {α : Type*} (Step : α → α → Prop) :
    ∀ (k n : ℕ) (u v : α), T5PathN Step n u v → n ≤ 2 ^ k → reachSq Step k u v
  | 0, n, u, v, ⟨f, h0, hn, hs⟩, hle => by
    simp only [reachSq]
    rw [pow_zero] at hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
    · left
      rw [← h0, ← hn]
    · right
      rw [← h0, ← hn]
      exact hs 0 (by omega)
  | k + 1, n, u, v, ⟨f, h0, hn, hs⟩, hle => by
    simp only [reachSq]
    rw [pow_succ] at hle
    have hm : min n (2 ^ k) ≤ n := Nat.min_le_left _ _
    refine ⟨f (min n (2 ^ k)),
      t5_pathN_to_reachSq Step k _ _ _ ⟨f, h0, rfl, fun i hi => hs i (by omega)⟩ (by omega),
      t5_pathN_to_reachSq Step k (n - min n (2 ^ k)) _ _
        ⟨fun i => f (min n (2 ^ k) + i), by simp, ?_, fun i hi => ?_⟩ (by omega)⟩
    · simp only
      rw [Nat.add_sub_cancel' hm, hn]
    · simp only
      rw [← Nat.add_assoc]
      exact hs _ (by omega)

theorem t5_rtg_to_pathN {α : Type*} (Step : α → α → Prop) (u v : α)
    (h : Relation.ReflTransGen Step u v) : ∃ n, T5PathN Step n u v := by
  induction h with
  | refl => exact ⟨0, fun _ => u, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, f, h0, hn, hs⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then f i else c, by simp [h0], by simp, fun i hi => ?_⟩
    by_cases h : i + 1 ≤ n
    · simp only [h, show i ≤ n by omega, if_true]
      exact hs i (by omega)
    · have hi' : i = n := by omega
      subst hi'
      simp only [le_refl, if_true, Nat.not_succ_le_self, if_false]
      rw [hn]
      exact hbc

theorem t5_pathN_shorten {α : Type*} [Fintype α] (Step : α → α → Prop) {n : ℕ} {u v : α}
    (h : T5PathN Step n u v) (hn : Fintype.card α ≤ n) : ∃ m < n, T5PathN Step m u v := by
  obtain ⟨f, h0, hfn, hs⟩ := h
  have key : ∀ i j : ℕ, i < j → j ≤ n → f i = f j → ∃ m < n, T5PathN Step m u v := by
    intro i j hij hjn hfij
    refine ⟨n - (j - i), by omega, fun k => if k ≤ i then f k else f (k + (j - i)),
      by simp [h0], ?_, fun k hk => ?_⟩
    · by_cases hle : n - (j - i) ≤ i
      · simp only [hle, if_true]
        have hj : j = n := by omega
        rw [show n - (j - i) = i by omega, hfij, hj, hfn]
      · simp only [hle, if_false]
        rw [show n - (j - i) + (j - i) = n by omega, hfn]
    · by_cases h1 : k + 1 ≤ i
      · simp only [h1, show k ≤ i by omega, if_true]
        exact hs k (by omega)
      · by_cases h2 : k = i
        · subst h2
          simp only [le_refl, if_true, h1, if_false]
          rw [hfij, show k + 1 + (j - k) = j + 1 by omega]
          exact hs j (by omega)
        · simp only [show ¬ k ≤ i by omega, h1, if_false]
          rw [show k + 1 + (j - i) = k + (j - i) + 1 by omega]
          exact hs _ (by omega)
  have hni : ¬ Function.Injective (fun i : Fin (n + 1) => f i) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    omega
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨a, b, hab, hne⟩ := hni
  have hne' : (a : ℕ) ≠ b := fun e => hne (Fin.ext e)
  have ha := a.isLt
  have hb := b.isLt
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
  · exact key a b hlt (by omega) hab
  · exact key b a hlt (by omega) hab.symm

theorem t5_reachSq_iff {l : ℕ} (Step : (Fin l → Bool) → (Fin l → Bool) → Prop)
    (u v : Fin l → Bool) : reachSq Step l u v ↔ Relation.ReflTransGen Step u v := by
  classical
  refine ⟨t5_reachSq_to_rtg Step l u v, fun h => ?_⟩
  have hex : ∃ n, T5PathN Step n u v := t5_rtg_to_pathN Step u v h
  have hm : T5PathN Step (Nat.find hex) u v := Nat.find_spec hex
  have hlt : Nat.find hex < Fintype.card (Fin l → Bool) := by
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨m', hm'lt, hm'⟩ := t5_pathN_shorten Step hm hc
    exact Nat.find_min hex hm'lt hm'
  have hcard : Fintype.card (Fin l → Bool) = 2 ^ l := by simp
  exact t5_pathN_to_reachSq Step l _ u v hm (by omega)

end Reach

/-! ### XOR elimination -/

section Xor

theorem t5_cond_update_iff {n k : ℕ} (y x₀ : Fin n → Bool) (hk : k < n) (b : Bool) :
    (∀ j : Fin n, k ≤ j.val → y j = Function.update x₀ ⟨k, hk⟩ b j) ↔
      (y ⟨k, hk⟩ = b ∧ ∀ j : Fin n, k + 1 ≤ j.val → y j = x₀ j) := by
  constructor
  · intro h
    refine ⟨by simpa using h ⟨k, hk⟩ le_rfl, fun j hj => ?_⟩
    have hne : j ≠ ⟨k, hk⟩ := fun e => by rw [e] at hj; simp at hj
    simpa [Function.update_of_ne hne] using h j (by omega)
  · rintro ⟨h1, h2⟩ j hj
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk
      simpa using h1
    · rw [Function.update_of_ne hjk]
      exact h2 j (by have : j.val ≠ k := fun e => hjk (Fin.ext e); omega)

theorem t5_xorElim_spec {n : ℕ} (P : (Fin n → Bool) → ZMod 2) :
    ∀ k : ℕ, k ≤ n → ∀ x₀ : Fin n → Bool,
      xorElimPrefix k P x₀ =
        ∑ y : Fin n → Bool, if (∀ j : Fin n, k ≤ j.val → y j = x₀ j) then P y else 0
  | 0, _, x₀ => by
    rw [Finset.sum_eq_single x₀
      (fun y _ hy => if_neg fun h => hy (funext fun j => h j (Nat.zero_le _)))
      (fun h => absurd (Finset.mem_univ x₀) h), if_pos (fun _ _ => rfl)]
    rfl
  | k + 1, hk, x₀ => by
    have hk' : k < n := hk
    have hstep : xorElimPrefix (k + 1) P x₀ =
        xorElimPrefix k P (Function.update x₀ ⟨k, hk'⟩ false) +
          xorElimPrefix k P (Function.update x₀ ⟨k, hk'⟩ true) := by
      simp [xorElimPrefix, hk']
    rw [hstep, t5_xorElim_spec P k (by omega), t5_xorElim_spec P k (by omega),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e1 := t5_cond_update_iff y x₀ hk' false
    have e2 := t5_cond_update_iff y x₀ hk' true
    by_cases h : ∀ j : Fin n, k + 1 ≤ j.val → y j = x₀ j
    · cases hy : y ⟨k, hk'⟩
      · rw [if_pos (e1.mpr ⟨hy, h⟩),
          if_neg (fun h' => Bool.false_ne_true (hy.symm.trans (e2.mp h').1)), if_pos h,
          add_zero]
      · rw [if_neg (fun h' => Bool.false_ne_true ((e1.mp h').1.symm.trans hy)),
          if_pos (e2.mpr ⟨hy, h⟩), if_pos h, zero_add]
    · rw [if_neg (fun h' => h (e1.mp h').2), if_neg (fun h' => h (e2.mp h').2), if_neg h,
        add_zero]

theorem t5_xorElim_full {n : ℕ} (P : (Fin n → Bool) → ZMod 2) (x₀ : Fin n → Bool) :
    xorElimPrefix n P x₀ = ∑ y : Fin n → Bool, P y := by
  rw [t5_xorElim_spec P n le_rfl x₀]
  exact Finset.sum_congr rfl fun y _ => if_pos fun j hj => absurd hj (not_le.mpr j.isLt)

end Xor

theorem t5_full_folding_and_reachability_squaring {F : Type*} [CommRing F] {l : ℕ}
    (op : Bool → Bool → Bool) (A B : MvPolynomial (Fin l) F)
    (hA : IsMultilinear A) (hB : IsMultilinear B) :
    (IsMultilinear (foldCoordsPrefix (composeBivariateGate op A B) l) ∧
      (∀ j : Fin l,
        (foldCoordsPrefix (composeBivariateGate op A B) l).degreeOf (Fin.natAdd l j) = 0) ∧
      ∀ (x y₀ : Fin l → Bool) (a b : Bool),
        MvPolynomial.eval (boolToField ∘ x) A = boolToField a →
        MvPolynomial.eval (boolToField ∘ x) B = boolToField b →
        MvPolynomial.eval (vecConcat (boolToField ∘ x) (boolToField ∘ y₀))
          (foldCoordsPrefix (composeBivariateGate op A B) l) = boolToField (op a b)) ∧
    (∀ (Step : (Fin l → Bool) → (Fin l → Bool) → Prop) (u v : Fin l → Bool),
      reachSq Step l u v ↔ Relation.ReflTransGen Step u v) ∧
    (∀ (P : (Fin l → Bool) → ZMod 2) (x₀ : Fin l → Bool),
      xorElimPrefix l P x₀ = ∑ y : Fin l → Bool, P y) := by
  obtain ⟨hm, hz, he⟩ :=
    t5_foldCoordsPrefix_spec _ (t5_compose_multilinear op A B hA hB) l le_rfl
  have hz' : ∀ j : Fin l,
      (foldCoordsPrefix (composeBivariateGate op A B) l).degreeOf (Fin.natAdd l j) = 0 :=
    fun j => hz j j.isLt
  refine ⟨⟨hm, hz', fun x y₀ a b ha hb => ?_⟩, t5_reachSq_iff, t5_xorElim_full⟩
  rw [t5_eval_vecConcat_indep _ hz' _ _ (boolToField ∘ x), he x]
  exact t5_compose_eval op A B x x a b ha hb

end ModelTransfer
