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

public import Superlinear.CompressionBridge.LaneLocalRest
public import Superlinear.CompressionBridge.LaneLocalPack
public import Superlinear.CompressionBridge.LaneBlockChain

/-!
# The `t`-Block Lane Chain in Factor-Generic `(18)` Local Form (`compression.md §§7–8`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Degree raising as a width step -/

section RaiseWidth

variable (G : LaneBaseGraph) (r : ℕ) (b : G.Arc → ℕ) (hr : 1 ≤ r)

/-- Label encodings of the arc multiplication (concatenation of the `r` parts). -/
noncomputable abbrev raiseEnc (c : G.Arc) :
    (Fin ((laneShape G b).b c) → ZMod 2) ≃
      ((e : {e : (raiseGraph G r).Arc // raiseOld G r e = c}) →
        Fin (raiseWidth G r ⟨b, fun _ _ _ => 0⟩ e.1) → ZMod 2) :=
  FGState.concatLabelEquiv (fun e : {e : (raiseGraph G r).Arc // raiseOld G r e = c} =>
    raiseWidth G r ⟨b, fun _ _ _ => 0⟩ e.1) (sum_fiber_raise G r ⟨b, fun _ _ _ => 0⟩ hr c)

/-- Shape of the multiplied arcs (before the lane identification). -/
noncomputable abbrev raiseShape : FGShape :=
  (laneShape G b).refineShape (raiseOld G r) (raiseWidth G r ⟨b, fun _ _ _ => 0⟩)

/-- `(18)` local data of the degree raise (refinement, then lane identification). -/
noncomputable def raiseLoc :
    LocalData (laneShape G b) (laneShape (raiseGraph G r) (raiseWidth G r ⟨b, fun _ _ _ => 0⟩)) :=
  ((laneShape G b).refineLocal (raiseOld G r) (raiseWidth G r ⟨b, fun _ _ _ => 0⟩)
    (raiseEnc G r b hr)).comp
    ((raiseShape G r b).toLaneLocal (raiseGraph G r) (Equiv.refl _) (Equiv.refl _)
      (raise_src G r ⟨b, fun _ _ _ => 0⟩ hr) (raise_dst G r ⟨b, fun _ _ _ => 0⟩ hr))

lemma raise_e1 (Φ₀ : (laneShape G b).Factors) (Φ₁ : (raiseShape G r b).Factors)
    (hΦ₁ : ((laneShape G b).refineLocal (raiseOld G r) (raiseWidth G r ⟨b, fun _ _ _ => 0⟩)
      (raiseEnc G r b hr)).apply Φ₀ = Φ₁) :
    ((laneShape G b).withF Φ₀).closedValue = ((raiseShape G r b).withF Φ₁).closedValue := by
  rw [← FGState.closedValue_refine ((laneShape G b).withF Φ₀) (raiseOld G r)
    (raiseWidth G r ⟨b, fun _ _ _ => 0⟩) (raiseEnc G r b hr)]
  exact FGState.closedValue_congr_F (((laneShape G b).withF Φ₀).refine (raiseOld G r)
    (raiseWidth G r ⟨b, fun _ _ _ => 0⟩) (raiseEnc G r b hr)) Φ₁ fun w x y =>
      (FGState.refine_F_eq ((laneShape G b).withF Φ₀) (raiseOld G r)
        (raiseWidth G r ⟨b, fun _ _ _ => 0⟩) (raiseEnc G r b hr) w x y).trans
        (congrFun (congrFun (congrFun hΦ₁ w) x) y)

lemma raise_e2 (Φ₁ : (raiseShape G r b).Factors)
    (Φ₂ : (laneShape (raiseGraph G r) (raiseWidth G r ⟨b, fun _ _ _ => 0⟩)).Factors)
    (hΦ₂ : ((raiseShape G r b).toLaneLocal (raiseGraph G r) (Equiv.refl _) (Equiv.refl _)
      (raise_src G r ⟨b, fun _ _ _ => 0⟩ hr) (raise_dst G r ⟨b, fun _ _ _ => 0⟩ hr)).apply Φ₁ =
        Φ₂) :
    ((raiseShape G r b).withF Φ₁).closedValue =
      ((laneShape (raiseGraph G r) (raiseWidth G r ⟨b, fun _ _ _ => 0⟩)).withF Φ₂).closedValue := by
  rw [← FGState.closedValue_toLane ((raiseShape G r b).withF Φ₁) (raiseGraph G r) (Equiv.refl _)
    (Equiv.refl _) (raise_src G r ⟨b, fun _ _ _ => 0⟩ hr) (raise_dst G r ⟨b, fun _ _ _ => 0⟩ hr),
    ← LaneState.closedValue_toFG]
  exact FGState.closedValue_congr_F (((raiseShape G r b).withF Φ₁).toLane (raiseGraph G r)
    (Equiv.refl _) (Equiv.refl _) (raise_src G r ⟨b, fun _ _ _ => 0⟩ hr)
    (raise_dst G r ⟨b, fun _ _ _ => 0⟩ hr)).toFG Φ₂ fun w x y =>
      (FGState.toLane_toFG_F_eq ((raiseShape G r b).withF Φ₁) (raiseGraph G r) (Equiv.refl _)
        (Equiv.refl _) (raise_src G r ⟨b, fun _ _ _ => 0⟩ hr)
        (raise_dst G r ⟨b, fun _ _ _ => 0⟩ hr) w x y).trans
        (congrFun (congrFun (congrFun hΦ₂ w) x) y)

theorem raiseLoc_exact (F : LaneFactors G b) :
    (⟨b, F⟩ : LaneState G).closedValue =
      (⟨raiseWidth G r ⟨b, fun _ _ _ => 0⟩, laneOfFG ((raiseLoc G r b hr).apply (laneToFG F))⟩ :
        LaneState (raiseGraph G r)).closedValue := by
  rw [closedValue_eq_fg, raise_e1 G r b hr _ _ rfl, raise_e2 G r b hr _ _ rfl, closedValue_ofFG]
  exact congrArg (fun Φ => ((laneShape (raiseGraph G r)
    (raiseWidth G r ⟨b, fun _ _ _ => 0⟩)).withF Φ).closedValue)
    (LocalData.apply_comp _ _ _).symm

end RaiseWidth

/-- Degree raising `2^m ↦ 2^n` as a width step (same data and constants as `raiseShapedStep`). -/
noncomputable def raiseWidthStep (m n L : ℕ) (hmn : m ≤ n) :
    WidthStep (fun G => G.d = 2 ^ m ∧ G.L = L) (fun G => G.d = 2 ^ n ∧ G.L = L) where
  Idx _ _ _ := Unit
  graph G _ _ _ := raiseGraph G (2 ^ (n - m))
  b' G _ b _ := raiseWidth G (2 ^ (n - m)) ⟨b, fun _ _ _ => 0⟩
  loc G _ b _ := raiseLoc G (2 ^ (n - m)) b Nat.one_le_two_pow
  next G hG b _ := ((raiseShapedStep m n L hmn).next G ⟨hG⟩ ⟨b, fun _ _ _ => 0⟩ ()).down
  exact G _ b F := (raiseLoc_exact G (2 ^ (n - m)) b Nat.one_le_two_pow F).trans
    (Fintype.sum_unique (fun _ : Unit => (⟨raiseWidth G (2 ^ (n - m)) ⟨b, fun _ _ _ => 0⟩,
      laneOfFG ((raiseLoc G (2 ^ (n - m)) b Nat.one_le_two_pow).apply (laneToFG F))⟩ :
        LaneState (raiseGraph G (2 ^ (n - m)))).closedValue)).symm
  ρ := 1
  c := (2 ^ n : ℝ) ^ 2 / 4
  κ := 1
  energy G hG b _ := (raiseShapedStep m n L hmn).energy G ⟨hG⟩ ⟨b, fun _ _ _ => 0⟩ ()
  pos G hG b _ := (raiseShapedStep m n L hmn).pos G ⟨hG⟩ ⟨b, fun _ _ _ => 0⟩ ()

/-- Degree raise followed by restoration, as a width step (constants as `raiseRestStep`). -/
noncomputable def raiseRestWidthStep (s₀ kD : ℕ) (Dg : Deg4Graph (2 ^ kD)) {H' C₀' : ℝ}
    (hH' : 0 ≤ H') (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat kD)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat kD)) a H' C₀')
    (hkD : degExp s₀ ≤ kD) (L'' : ℕ) :
    WidthStep (fun G => G.d = 2 ^ degExp s₀ ∧ G.L = kD + L'') (fun G => G.d = 64 ∧ G.L = L'') :=
  (raiseWidthStep (degExp s₀) kD (kD + L'') hkD).comp
    (restWidthStep kD L'' (le_trans (two_le_degExp s₀) hkD) Dg Rz)
    (by change 0 ≤ 64 * (1 + 2 * H' / 2 ^ kD); positivity) le_rfl

/-! ### Identity width steps and truncated width chains -/

/-- The identity width step (`ρ = 1`, `c = 0`, `κ = 1`). -/
noncomputable def WidthStep.idStep (P : LaneBaseGraph → Prop) : WidthStep P P where
  Idx _ _ _ := Unit
  graph G _ _ _ := G
  b' _ _ b _ := b
  loc G _ b _ := LocalData.id (laneShape G b)
  next _ hG _ _ := hG
  exact G _ b F := by
    rw [LocalData.apply_id, laneOfFG_laneToFG]
    exact (Fintype.sum_unique (fun _ : Unit => (⟨b, F⟩ : LaneState G).closedValue)).symm
  ρ := 1
  c := 0
  κ := 1
  energy _ _ b _ := by simp
  pos _ _ _ _ := mul_one _

/-- Width chain from width steps `τ k` for `k < N`, continued by identity steps after `N`. -/
noncomputable def truncWidth {Shp : ℕ → LaneBaseGraph → Prop} {N : ℕ}
    (τ : (k : ℕ) → k < N → WidthStep (Shp k) (Shp (k + 1))) (k : ℕ) :
    WidthStep (truncShape Shp N k) (truncShape Shp N (k + 1)) :=
  if h : k < N then
    (τ k h).weaken (fun G hG => by
        unfold truncShape at hG; rwa [min_eq_left h.le] at hG)
      (fun G hG => by unfold truncShape; rwa [min_eq_left (show k + 1 ≤ N by omega)])
  else
    (WidthStep.idStep (Shp N)).weaken (fun G hG => by
        unfold truncShape at hG; rwa [min_eq_right (show N ≤ k by omega)] at hG)
      (fun G hG => by unfold truncShape; rwa [min_eq_right (show N ≤ k + 1 by omega)])

lemma truncWidth_of_lt {Shp : ℕ → LaneBaseGraph → Prop} {N : ℕ}
    (τ : (k : ℕ) → k < N → WidthStep (Shp k) (Shp (k + 1))) {k : ℕ} (h : k < N) :
    (truncWidth τ k).ρ = (τ k h).ρ ∧ (truncWidth τ k).c = (τ k h).c ∧
      (truncWidth τ k).κ = (τ k h).κ := by
  unfold truncWidth
  rw [dif_pos h]
  exact ⟨rfl, rfl, rfl⟩

lemma truncWidth_of_ge {Shp : ℕ → LaneBaseGraph → Prop} {N : ℕ}
    (τ : (k : ℕ) → k < N → WidthStep (Shp k) (Shp (k + 1))) {k : ℕ} (h : N ≤ k) :
    (truncWidth τ k).ρ = 1 ∧ (truncWidth τ k).c = 0 ∧ (truncWidth τ k).κ = 1 := by
  unfold truncWidth
  rw [dif_neg (by omega)]
  exact ⟨rfl, rfl, rfl⟩

/-! ### Chain constants depend only on the step constants -/

lemma chainRho_congr {Sh Sh' : ℕ → LaneBaseGraph → Type}
    (σ : (k : ℕ) → ShapedStep (Sh k) (Sh (k + 1))) (σ' : (k : ℕ) → ShapedStep (Sh' k) (Sh' (k + 1)))
    (h : ∀ k, (σ k).ρ = (σ' k).ρ) : ∀ k n, chainRho σ k n = chainRho σ' k n
  | _, 0 => rfl
  | k, n + 1 => by
    change (σ k).ρ * chainRho σ (k + 1) n = (σ' k).ρ * chainRho σ' (k + 1) n
    rw [h k, chainRho_congr σ σ' h (k + 1) n]

lemma chainKappa_congr {Sh Sh' : ℕ → LaneBaseGraph → Type}
    (σ : (k : ℕ) → ShapedStep (Sh k) (Sh (k + 1))) (σ' : (k : ℕ) → ShapedStep (Sh' k) (Sh' (k + 1)))
    (h : ∀ k, (σ k).κ = (σ' k).κ) : ∀ k n, chainKappa σ k n = chainKappa σ' k n
  | _, 0 => rfl
  | k, n + 1 => by
    change (σ k).κ * chainKappa σ (k + 1) n = (σ' k).κ * chainKappa σ' (k + 1) n
    rw [h k, chainKappa_congr σ σ' h (k + 1) n]

lemma chainE_congr {Sh Sh' : ℕ → LaneBaseGraph → Type}
    (σ : (k : ℕ) → ShapedStep (Sh k) (Sh (k + 1))) (σ' : (k : ℕ) → ShapedStep (Sh' k) (Sh' (k + 1)))
    (hρ : ∀ k, (σ k).ρ = (σ' k).ρ) (hc : ∀ k, (σ k).c = (σ' k).c)
    (hκ : ∀ k, (σ k).κ = (σ' k).κ) : ∀ k n, chainE σ k n = chainE σ' k n
  | _, 0 => rfl
  | k, n + 1 => by
    change chainRho σ (k + 1) n * (σ k).c + chainE σ (k + 1) n / ((σ k).κ : ℝ) ^ 2 =
      chainRho σ' (k + 1) n * (σ' k).c + chainE σ' (k + 1) n / ((σ' k).κ : ℝ) ^ 2
    rw [chainRho_congr σ σ' hρ, hc k, hκ k, chainE_congr σ σ' hρ hc hκ (k + 1) n]

/-- Total width of the chain state of a width history = total terminal width. -/
theorem WHistory.totalWidth_toChain {Shp : ℕ → LaneBaseGraph → Prop}
    (τ : (k : ℕ) → WidthStep (Shp k) (Shp (k + 1))) :
    ∀ {n k : ℕ} {G : LaneBaseGraph} {hG : Shp k G} {b : G.Arc → ℕ} (F : LaneFactors G b)
      (h : WHistory τ n k G hG b),
      (chainState n (h.toChain τ F)).2.totalWidth = ∑ f, (h.terminal τ).2 f
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, k, G, hG, b, F, h =>
    WHistory.totalWidth_toChain τ (n := n) (k := k + 1) (G := (τ k).graph G hG b h.1)
      (hG := (τ k).next G hG b h.1) (b := (τ k).b' G hG b h.1)
      (laneOfFG (((τ k).loc G hG b h.1).apply (laneToFG F))) h.2

/-! ### The width-step `t`-block chain -/

section WidthChain

variable (s₀ kD t Lfin : ℕ) {C₀ : ℝ}
  (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
  (Dg : Deg4Graph (2 ^ kD)) {H' C₀' : ℝ} (hH' : 0 ≤ H')
  (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat kD)).I → ℕ) →
    OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat kD)) a H' C₀')

/-- Width-step version of `chainTau`: packing, or raise + restoration, by kind `k % (s₀+1)`. -/
noncomputable def wTau (hkD : degExp s₀ ≤ kD) (k : ℕ) (h : k < t * (s₀ + 1)) :
    WidthStep (chainShp s₀ kD t Lfin k) (chainShp s₀ kD t Lfin (k + 1)) :=
  if hk : k % (s₀ + 1) < s₀ then
    (packWidthStep (degExp (k % (s₀ + 1)))
      (Lfin + laneRem (chainCons s₀ kD) (t * (s₀ + 1)) (k + 1)) R_fn).weaken
      (fun G hG => ⟨hG.1, by
        rw [hG.2, laneRem_succ _ h]
        unfold chainCons
        rw [if_pos hk]
        omega⟩)
      (fun G hG => ⟨by
        rw [hG.1, lanePackDPrime_eq_pow, ← degExp_succ, mod_succ_of_lt (by omega)], hG.2⟩)
  else
    (raiseRestWidthStep s₀ kD Dg hH' Rz hkD
      (Lfin + laneRem (chainCons s₀ kD) (t * (s₀ + 1)) (k + 1))).weaken
      (fun G hG => by
        have hm : k % (s₀ + 1) = s₀ := by
          have := Nat.mod_lt k (show 0 < s₀ + 1 by omega)
          omega
        refine ⟨by rw [hG.1, hm], ?_⟩
        rw [hG.2, laneRem_succ _ h]
        unfold chainCons
        rw [if_neg hk]
        omega)
      (fun G hG => by
        have hm : k % (s₀ + 1) + 1 = s₀ + 1 := by
          have := Nat.mod_lt k (show 0 < s₀ + 1 by omega)
          omega
        refine ⟨?_, hG.2⟩
        rw [hG.1, mod_succ_of_eq hm, degExp_zero]
        norm_num)

/-- The width-step `t`-block chain (identity width steps after `t (s₀+1)` steps). -/
noncomputable def wChain (hkD : degExp s₀ ≤ kD) (k : ℕ) :
    WidthStep (truncShape (chainShp s₀ kD t Lfin) (t * (s₀ + 1)) k)
      (truncShape (chainShp s₀ kD t Lfin) (t * (s₀ + 1)) (k + 1)) :=
  truncWidth (wTau s₀ kD t Lfin R_fn Dg hH' Rz hkD) k

lemma wTau_consts (hkD : degExp s₀ ≤ kD) (k : ℕ) (h : k < t * (s₀ + 1)) :
    (wTau s₀ kD t Lfin R_fn Dg hH' Rz hkD k h).ρ = chainRhoF s₀ kD H' (k % (s₀ + 1)) ∧
      (wTau s₀ kD t Lfin R_fn Dg hH' Rz hkD k h).c = chainCF s₀ kD C₀ C₀' H' (k % (s₀ + 1)) ∧
      (wTau s₀ kD t Lfin R_fn Dg hH' Rz hkD k h).κ = chainKappaF s₀ (k % (s₀ + 1)) := by
  unfold wTau chainRhoF chainCF chainKappaF
  by_cases hk : k % (s₀ + 1) < s₀
  · rw [dif_pos hk, if_pos hk, if_pos hk, if_pos hk]
    exact ⟨rfl, rfl, rfl⟩
  · rw [dif_neg hk, if_neg hk, if_neg hk, if_neg hk]
    exact ⟨rfl, rfl, rfl⟩

lemma wChain_consts (hkD : degExp s₀ ≤ kD) (k : ℕ) (h : k < t * (s₀ + 1)) :
    (wChain s₀ kD t Lfin R_fn Dg hH' Rz hkD k).toShapedStep.ρ =
        chainRhoF s₀ kD H' (k % (s₀ + 1)) ∧
      (wChain s₀ kD t Lfin R_fn Dg hH' Rz hkD k).toShapedStep.c =
        chainCF s₀ kD C₀ C₀' H' (k % (s₀ + 1)) ∧
      (wChain s₀ kD t Lfin R_fn Dg hH' Rz hkD k).toShapedStep.κ =
        chainKappaF s₀ (k % (s₀ + 1)) := by
  obtain ⟨h1, h2, h3⟩ := truncWidth_of_lt (wTau s₀ kD t Lfin R_fn Dg hH' Rz hkD) h
  obtain ⟨e1, e2, e3⟩ := wTau_consts s₀ kD t Lfin R_fn Dg hH' Rz hkD k h
  exact ⟨h1.trans e1, h2.trans e2, h3.trans e3⟩

lemma wChain_block_consts (hkD : degExp s₀ ≤ kD) (i : ℕ) (hi : i < t) :
    chainRho (fun k => (wChain s₀ kD t Lfin R_fn Dg hH' Rz hkD k).toShapedStep)
        (i * (s₀ + 1)) (s₀ + 1) = seqRho (chainRhoF s₀ kD H') 0 (s₀ + 1) ∧
      chainE (fun k => (wChain s₀ kD t Lfin R_fn Dg hH' Rz hkD k).toShapedStep)
        (i * (s₀ + 1)) (s₀ + 1) =
        seqE (chainRhoF s₀ kD H') (chainCF s₀ kD C₀ C₀' H') (chainKappaF s₀) 0 (s₀ + 1) ∧
      chainKappa (fun k => (wChain s₀ kD t Lfin R_fn Dg hH' Rz hkD k).toShapedStep)
        (i * (s₀ + 1)) (s₀ + 1) = seqKappa (chainKappaF s₀) 0 (s₀ + 1) := by
  refine chain_consts_eq_seq _ _ _ _ (s₀ + 1) (i * (s₀ + 1)) 0 fun j hj => ?_
  have hlt : i * (s₀ + 1) + j < t * (s₀ + 1) := by
    have : (i + 1) * (s₀ + 1) ≤ t * (s₀ + 1) := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at this
    omega
  rw [Nat.zero_add]
  have hmod := mul_add_mod_of_lt (i := i) hj
  obtain ⟨h1, h2, h3⟩ := wChain_consts s₀ kD t Lfin R_fn Dg hH' Rz hkD _ hlt
  rw [hmod] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma wChain_rho_nonneg (hkD : degExp s₀ ≤ kD) (k : ℕ) :
    0 ≤ (wChain s₀ kD t Lfin R_fn Dg hH' Rz hkD k).toShapedStep.ρ := by
  by_cases h : k < t * (s₀ + 1)
  · rw [(wChain_consts s₀ kD t Lfin R_fn Dg hH' Rz hkD k h).1]
    exact chainRhoF_nonneg s₀ kD hH' _
  · exact le_of_le_of_eq (by norm_num : (0 : ℝ) ≤ 1)
      (truncWidth_of_ge (wTau s₀ kD t Lfin R_fn Dg hH' Rz hkD) (k := k) (by omega)).1.symm

lemma wChain_kappa_pos (hkD : degExp s₀ ≤ kD) (k : ℕ) :
    1 ≤ (wChain s₀ kD t Lfin R_fn Dg hH' Rz hkD k).toShapedStep.κ := by
  by_cases h : k < t * (s₀ + 1)
  · rw [(wChain_consts s₀ kD t Lfin R_fn Dg hH' Rz hkD k h).2.2]
    exact one_le_chainKappaF s₀ _
  · exact le_of_eq
      (truncWidth_of_ge (wTau s₀ kD t Lfin R_fn Dg hH' Rz hkD) (k := k) (by omega)).2.2.symm

/-- `compression.md §7 (19)` along width histories of the width-step chain: the terminal total
width is bounded exactly as for `laneChain`. -/
theorem wChain_totalWidth_le (hkD : degExp s₀ ≤ kD) (hs₀ : 1 ≤ s₀) (hC₀ : 0 ≤ C₀)
    (hC₀' : 0 ≤ C₀') (hρ : (126 / 127 : ℝ) ^ s₀ * (64 * (1 + 2 * H' / 2 ^ kD)) ≤ 1 / 4)
    {W₀ : ℕ} (G : LaneBaseGraph) (hG : chainShp s₀ kD t Lfin 0 G) (b : G.Arc → ℕ)
    (hW : ∀ f, b f ≤ W₀)
    (h : WHistory (wChain s₀ kD t Lfin R_fn Dg hH' Rz hkD) (t * (s₀ + 1)) 0 G
      (laneChain_shape0 s₀ kD t Lfin G hG) b) :
    ((∑ f, (h.terminal _).2 f : ℕ) : ℝ) ≤
      (2 : ℝ)⁻¹ ^ t * G.numPos * (64 * W₀ + Real.sqrt (4 *
        seqE (chainRhoF s₀ kD H') (chainCF s₀ kD C₀ C₀' H') (chainKappaF s₀) 0 (s₀ + 1) /
          (1 - 4 / (seqKappa (chainKappaF s₀) 0 (s₀ + 1) : ℝ) ^ 2))) := by
  have hd : (G.d : ℝ) = 64 := by
    rw [hG.1, Nat.zero_mod, degExp_zero]
    norm_num
  have hinit : (⟨b, fun _ _ _ => 0⟩ : LaneState G).Lc ≤ ((G.numPos : ℝ) * 64 * W₀) ^ 2 := by
    have := LaneState.Lc_le_of_width_le (⟨b, fun _ _ _ => 0⟩ : LaneState G) hW
    rwa [hd] at this
  rw [← WHistory.totalWidth_toChain _ (fun _ _ _ => 0) h]
  exact chain_block_totalWidth_le
    (fun k => (wChain s₀ kD t Lfin R_fn Dg hH' Rz hkD k).toShapedStep)
    (wChain_rho_nonneg s₀ kD t Lfin R_fn Dg hH' Rz hkD)
    (wChain_kappa_pos s₀ kD t Lfin R_fn Dg hH' Rz hkD)
    (fun i hi => by
      rw [(wChain_block_consts s₀ kD t Lfin R_fn Dg hH' Rz hkD i hi).1, blockRho_eq]
      exact hρ)
    (fun i hi => le_of_eq (wChain_block_consts s₀ kD t Lfin R_fn Dg hH' Rz hkD i hi).2.1)
    (fun i hi => (wChain_block_consts s₀ kD t Lfin R_fn Dg hH' Rz hkD i hi).2.2)
    (two_lt_blockKappa s₀ hs₀) (blockE_nonneg s₀ kD hH' hC₀ hC₀') (by norm_num)
    (Nat.cast_nonneg W₀) G _ _ hinit (h.toChain _ (fun _ _ _ => 0))

end WidthChain

/-! ### Packaged form for `LaneBlockParams` -/

namespace LaneBlockParams

variable (B : LaneBlockParams)

/-- The width-step chain of `t` blocks (same step constants as `B.chain t Lfin`). -/
noncomputable def wchain (t Lfin : ℕ) (k : ℕ) :
    WidthStep (truncShape (chainShp B.s₀ B.kD t Lfin) (t * (B.s₀ + 1)) k)
      (truncShape (chainShp B.s₀ B.kD t Lfin) (t * (B.s₀ + 1)) (k + 1)) :=
  wChain B.s₀ B.kD t Lfin B.R_fn B.Dg B.hH' B.RzO B.hkD k

lemma wchain_consts_eq (t Lfin k : ℕ) :
    (B.wchain t Lfin k).toShapedStep.ρ = (B.chain t Lfin k).ρ ∧
      (B.wchain t Lfin k).toShapedStep.c = (B.chain t Lfin k).c ∧
      (B.wchain t Lfin k).toShapedStep.κ = (B.chain t Lfin k).κ := by
  by_cases h : k < t * (B.s₀ + 1)
  · obtain ⟨h1, h2, h3⟩ := wChain_consts B.s₀ B.kD t Lfin B.R_fn B.Dg B.hH' B.RzO B.hkD k h
    obtain ⟨e1, e2, e3⟩ := laneChain_consts B.s₀ B.kD t Lfin B.R_fn B.Dg B.hH' B.RzO B.hkD k h
    exact ⟨h1.trans e1.symm, h2.trans e2.symm, h3.trans e3.symm⟩
  · obtain ⟨h1, h2, h3⟩ := truncWidth_of_ge
      (wTau B.s₀ B.kD t Lfin B.R_fn B.Dg B.hH' B.RzO B.hkD) (k := k) (by omega)
    obtain ⟨e1, e2, e3⟩ := truncChain_of_ge
      (chainTau B.s₀ B.kD t Lfin B.R_fn B.Dg B.hH' B.RzO B.hkD) (k := k) (by omega)
    exact ⟨h1.trans e1.symm, h2.trans e2.symm, h3.trans e3.symm⟩

/-- `compression.md §7 (18)`, factor-generic: for every family of initial factors `F` with
widths `b`, the closed value is the sum over all width histories of the terminal factor graphs
whose factors are the composite `(18)` local data applied to `F`. -/
theorem closedValue_eq_sum_local (t Lfin : ℕ) (G : LaneBaseGraph)
    (hG : G.d = 64 ∧ G.L = Lfin + t * B.b₀) (b : G.Arc → ℕ) (F : LaneFactors G b) :
    (⟨b, F⟩ : LaneState G).closedValue =
      ∑ h : WHistory (B.wchain t Lfin) (t * (B.s₀ + 1)) 0 G (B.shape0 t Lfin G hG) b,
        ((laneShape (h.terminal _).1 (h.terminal _).2).withF
          ((h.local _).apply (laneToFG F))).closedValue :=
  closedValue_eq_sum_wLocal _ _ _ _ _ _ _

/-- `heq18` form for `B`: `EqProd a = ∑_h ∑_z ∏_w K'_{h,w}(a|π_h⁻¹ w, z)`. -/
theorem eqProd_eq_sum (t Lfin : ℕ) (G : LaneBaseGraph) (hG : G.d = 64 ∧ G.L = Lfin + t * B.b₀)
    (b : G.Arc → ℕ) (a : (v : G.Pos) → (laneShape G b).OutLab v × (laneShape G b).InLab v) :
    (laneShape G b).eqProd a =
      ∑ h : WHistory (B.wchain t Lfin) (t * (B.s₀ + 1)) 0 G (B.shape0 t Lfin G hG) b,
        ∑ z : (e : (h.terminal _).1.Arc) → Fin ((h.terminal _).2 e) → ZMod 2,
          ∏ w : (h.terminal _).1.Pos,
            (h.local _).pointKernel w (fun v => a v.1) (fun e => z e.1) (fun e => z e.1) :=
  eqProd_eq_sum_histories _ _ _ _ _ _ a

/-- `(19)` along the width histories of `B.wchain`. -/
theorem wtotalWidth_le (t Lfin : ℕ) (G : LaneBaseGraph) (hG : G.d = 64 ∧ G.L = Lfin + t * B.b₀)
    (b : G.Arc → ℕ) {W₀ : ℕ} (hW : ∀ f, b f ≤ W₀)
    (h : WHistory (B.wchain t Lfin) (t * (B.s₀ + 1)) 0 G (B.shape0 t Lfin G hG) b) :
    ((∑ f, (h.terminal _).2 f : ℕ) : ℝ) ≤
      (2 : ℝ)⁻¹ ^ t * G.numPos *
        (64 * W₀ + Real.sqrt (4 * B.Eblk / (1 - 4 / (B.κblk : ℝ) ^ 2))) :=
  wChain_totalWidth_le B.s₀ B.kD t Lfin B.R_fn B.Dg B.hH' B.RzO B.hkD B.hs₀ B.hC₀ B.hC₀' B.hρ
    G ((chainShp_zero_iff B.s₀ B.kD t Lfin G).mpr hG) b hW h

end LaneBlockParams

end Superlinear.CompressionBridge
