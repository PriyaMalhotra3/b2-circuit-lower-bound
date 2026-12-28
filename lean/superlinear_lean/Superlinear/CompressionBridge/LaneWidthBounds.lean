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

public import Superlinear.CompressionBridge.LaneWidthPack
public import Superlinear.CompressionBridge.LaneWidthRest

/-!
# Per-Step and Per-Block Maximum Width Bounds (`compression.md §8`)

* `LaneState.maxWidth S = max_f S.b f`.
* `WidthLin τ A`: every step of `τ` maps width bound `W` to `A (W + 1)`; preserved by `weaken`,
  identity steps, truncated chains; holds for packing (`packWidthConst C₀`), the degree raise
  (`1`) and the raised restoration (`restWidthConst kD H' C₀'`).
* `chainState_width_le`: along every history, widths after `j` steps satisfy
  `b + 1 ≤ (A + 1)^j (W₀ + 1)`.
* `LaneBlockParams.width_le`, `maxWidth_le`, `width_block_le` (`Cw^i (W₀ + 1)` at block `i`),
  and `numPos_block` (`P_i κblk^i = P₀`).
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-- Maximum width of a lane state. -/
def LaneState.maxWidth {G : LaneBaseGraph} (S : LaneState G) : ℕ := Finset.univ.sup S.b

lemma LaneState.le_maxWidth {G : LaneBaseGraph} (S : LaneState G) (f : G.Arc) :
    S.b f ≤ S.maxWidth :=
  Finset.le_sup (Finset.mem_univ f)

lemma LaneState.maxWidth_le_iff {G : LaneBaseGraph} (S : LaneState G) (W : ℕ) :
    S.maxWidth ≤ W ↔ ∀ f, S.b f ≤ W := by
  unfold LaneState.maxWidth
  rw [Finset.sup_le_iff]
  simp

/-- Linear width growth of a shaped step: width bound `W` becomes `A (W + 1)`. -/
def WidthLin {A B : LaneBaseGraph → Type} (τ : ShapedStep A B) (K : ℕ) : Prop :=
  ∀ (G : LaneBaseGraph) (hG : A G) (S : LaneState G) (W : ℕ), (∀ f, S.b f ≤ W) →
    ∀ (ι : (τ.step G hG S).Idx) (f : ((τ.step G hG S).graph ι).Arc),
      ((τ.step G hG S).state ι).b f ≤ K * (W + 1)

lemma WidthLin.mono {A B : LaneBaseGraph → Type} {τ : ShapedStep A B} {K K' : ℕ}
    (h : WidthLin τ K) (hK : K ≤ K') : WidthLin τ K' := fun G hG S W hW ι f =>
  (h G hG S W hW ι f).trans (Nat.mul_le_mul_right _ hK)

lemma WidthLin.weaken {P Q P' Q' : LaneBaseGraph → Prop} {τ : PShapedStep P Q} {K : ℕ}
    (h : WidthLin τ K) (hP : ∀ G, P' G → P G) (hQ : ∀ G, Q G → Q' G) :
    WidthLin (τ.weaken hP hQ) K := fun G hG S W hW ι f =>
  h G ⟨hP G hG.down⟩ S W hW ι f

lemma widthLin_idStep (P : LaneBaseGraph → Prop) {K : ℕ} (hK : 1 ≤ K) :
    WidthLin (ShapedStep.idStep P) K := fun _ _ S W hW _ f =>
  (hW f).trans (by nlinarith)

lemma widthLin_truncChain {Shp : ℕ → LaneBaseGraph → Prop} {N : ℕ}
    (τ : (k : ℕ) → k < N → PShapedStep (Shp k) (Shp (k + 1))) {K : ℕ} (hK : 1 ≤ K)
    (hτ : ∀ k h, WidthLin (τ k h) K) (k : ℕ) : WidthLin (truncChain τ k) K := by
  unfold truncChain
  split_ifs with h
  · exact (hτ k h).weaken _ _
  · exact (widthLin_idStep _ hK).weaken _ _

/-- Widths along any history of a chain with linear per-step growth. -/
theorem chainState_width_le {Sh : ℕ → LaneBaseGraph → Type}
    (σ : (k : ℕ) → ShapedStep (Sh k) (Sh (k + 1))) (K : ℕ) (hσ : ∀ k, WidthLin (σ k) K) :
    ∀ (j n k : ℕ) (G : LaneBaseGraph) (hG : Sh k G) (S : LaneState G)
      (h : ChainHistory σ n k G hG S) (W : ℕ), (∀ f, S.b f ≤ W) →
      ∀ f : (chainState j h).1.Arc, (chainState j h).2.b f + 1 ≤ (K + 1) ^ j * (W + 1)
  | 0, _, _, _, _, _, h, W, hW, f => by
    have h1 : (chainState 0 h).2.b f ≤ W := hW f
    rw [pow_zero, one_mul]
    omega
  | j + 1, 0, _, _, _, _, h, W, hW, f => by
    have h1 : (chainState (j + 1) h).2.b f ≤ W := hW f
    have h2 : 1 ≤ (K + 1) ^ (j + 1) := Nat.one_le_pow _ _ (Nat.succ_pos K)
    nlinarith
  | j + 1, n + 1, k, G, hG, S, h, W, hW, f => by
    obtain ⟨ι, h'⟩ := h
    have ih := chainState_width_le σ K hσ j n (k + 1) _ _ _ h' (K * (W + 1))
      (hσ k G hG S W hW ι) f
    calc _ ≤ (K + 1) ^ j * (K * (W + 1) + 1) := ih
      _ ≤ (K + 1) ^ j * ((K + 1) * (W + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (K + 1) ^ (j + 1) * (W + 1) := by ring

lemma widthLin_packShapedStep (m L'' : ℕ) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (hC₀ : 0 ≤ C₀) : WidthLin (packShapedStep m L'' R_fn) (packWidthConst C₀) :=
  fun G hG S _ hW ι f => packShapedStep_width_le m L'' R_fn hC₀ G hG S hW ι f

lemma widthLin_raiseShapedStep (m n L : ℕ) (hmn : m ≤ n) :
    WidthLin (raiseShapedStep m n L hmn) 1 := fun G hG S W hW ι f =>
  (raiseShapedStep_width_le m n L hmn G hG S hW ι f).trans (by omega)

lemma widthLin_restShapedStep (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n)) {H' C₀' : ℝ}
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀')
    (hH' : 0 ≤ H') (hC₀' : 0 ≤ C₀') :
    WidthLin (restShapedStep n L' hn Dg Rz) (restWidthConst n H' C₀') :=
  fun G hG S _ hW ι f => restShapedStep_width_le n L' hn Dg Rz hH' hC₀' G hG S hW ι f

lemma widthLin_raiseRestStep (s₀ kD : ℕ) (Dg : Deg4Graph (2 ^ kD)) {H' C₀' : ℝ} (hH' : 0 ≤ H')
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat kD)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat kD)) a H' C₀')
    (hkD : degExp s₀ ≤ kD) (L'' : ℕ) (hC₀' : 0 ≤ C₀') :
    WidthLin (raiseRestStep s₀ kD Dg hH' Rz hkD L'') (restWidthConst kD H' C₀') :=
  fun G hG S _ hW ι f =>
    restShapedStep_width_le kD L'' _ Dg Rz hH' hC₀' _ _ _
      (fun f' => raiseShapedStep_width_le (degExp s₀) kD (kD + L'') hkD G hG S hW ι.1 f') ι.2 f

section ChainWidth

variable (s₀ kD t Lfin : ℕ) {C₀ : ℝ}
  (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
  (Dg : Deg4Graph (2 ^ kD)) {H' C₀' : ℝ} (hH' : 0 ≤ H')
  (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat kD)).I → ℕ) →
    OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat kD)) a H' C₀')

/-- Per-step width constant of the lane chain. -/
noncomputable def chainWidthConst (C₀ H' C₀' : ℝ) : ℕ :=
  max (packWidthConst C₀) (restWidthConst kD H' C₀')

lemma one_le_chainWidthConst (C₀ H' C₀' : ℝ) : 1 ≤ chainWidthConst kD C₀ H' C₀' :=
  le_trans (by unfold packWidthConst; omega) (le_max_left _ _)

lemma widthLin_laneChain (hkD : degExp s₀ ≤ kD) (hC₀ : 0 ≤ C₀) (hC₀' : 0 ≤ C₀') (k : ℕ) :
    WidthLin (laneChain s₀ kD t Lfin R_fn Dg hH' Rz hkD k) (chainWidthConst kD C₀ H' C₀') := by
  refine widthLin_truncChain _ (one_le_chainWidthConst kD C₀ H' C₀') (fun k h => ?_) k
  unfold chainTau
  split_ifs with hk
  · exact ((widthLin_packShapedStep _ _ R_fn hC₀).weaken _ _).mono (le_max_left _ _)
  · exact ((widthLin_raiseRestStep s₀ kD Dg hH' Rz hkD _ hC₀').weaken _ _).mono
      (le_max_right _ _)

end ChainWidth

namespace LaneBlockParams

variable (B : LaneBlockParams)

/-- Per-step width constant `A = max (packWidthConst C₀) (restWidthConst kD H' C₀')`. -/
noncomputable def widthConst : ℕ := chainWidthConst B.kD B.C₀ B.H' B.C₀'

lemma widthLin_chain (t Lfin k : ℕ) : WidthLin (B.chain t Lfin k) B.widthConst :=
  widthLin_laneChain B.s₀ B.kD t Lfin B.R_fn B.Dg B.hH' B.RzO B.hkD B.hC₀ B.hC₀' k

/-- Widths after `j` steps of any history: `b + 1 ≤ (A + 1)^j (W₀ + 1)`. -/
theorem width_le (t Lfin : ℕ) (G : LaneBaseGraph) (hG : G.d = 64 ∧ G.L = Lfin + t * B.b₀)
    (S : LaneState G) {W₀ : ℕ} (hW : ∀ f, S.b f ≤ W₀)
    (h : ChainHistory (B.chain t Lfin) (t * (B.s₀ + 1)) 0 G ⟨B.shape0 t Lfin G hG⟩ S)
    (j : ℕ) (f : (chainState j h).1.Arc) :
    (chainState j h).2.b f + 1 ≤ (B.widthConst + 1) ^ j * (W₀ + 1) :=
  chainState_width_le (B.chain t Lfin) B.widthConst (B.widthLin_chain t Lfin) j _ 0 G _ S h
    W₀ hW f

/-- Maximum widths after `j` steps: `maxWidth + 1 ≤ (A + 1)^j (W₀ + 1)`. -/
theorem maxWidth_le (t Lfin : ℕ) (G : LaneBaseGraph) (hG : G.d = 64 ∧ G.L = Lfin + t * B.b₀)
    (S : LaneState G) {W₀ : ℕ} (hW : ∀ f, S.b f ≤ W₀)
    (h : ChainHistory (B.chain t Lfin) (t * (B.s₀ + 1)) 0 G ⟨B.shape0 t Lfin G hG⟩ S)
    (j : ℕ) :
    (chainState j h).2.maxWidth + 1 ≤ (B.widthConst + 1) ^ j * (W₀ + 1) := by
  have hpos : 1 ≤ (B.widthConst + 1) ^ j * (W₀ + 1) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero _))
      (Nat.succ_ne_zero _))
  have h1 : (chainState j h).2.maxWidth ≤ (B.widthConst + 1) ^ j * (W₀ + 1) - 1 :=
    ((chainState j h).2.maxWidth_le_iff _).mpr fun f => by
      have := B.width_le t Lfin G hG S hW h j f
      omega
  omega

/-- Block width constant `Cw = (A + 1)^(s₀ + 1)`. -/
noncomputable def blockWidthConst : ℕ := (B.widthConst + 1) ^ (B.s₀ + 1)

/-- Maximum widths at block boundaries: `maxWidth + 1 ≤ Cw^i (W₀ + 1)` after `i` blocks. -/
theorem maxWidth_block_le (t Lfin : ℕ) (G : LaneBaseGraph)
    (hG : G.d = 64 ∧ G.L = Lfin + t * B.b₀) (S : LaneState G) {W₀ : ℕ} (hW : ∀ f, S.b f ≤ W₀)
    (h : ChainHistory (B.chain t Lfin) (t * (B.s₀ + 1)) 0 G ⟨B.shape0 t Lfin G hG⟩ S)
    (i : ℕ) :
    (chainState (i * (B.s₀ + 1)) h).2.maxWidth + 1 ≤ B.blockWidthConst ^ i * (W₀ + 1) := by
  have := B.maxWidth_le t Lfin G hG S hW h (i * (B.s₀ + 1))
  unfold blockWidthConst
  rwa [← pow_mul, mul_comm (B.s₀ + 1) i]

/-- Positions at block boundaries: `P_i κblk^i = P₀` for `i ≤ t`. -/
theorem numPos_block (t Lfin : ℕ) (G : LaneBaseGraph) (hG : G.d = 64 ∧ G.L = Lfin + t * B.b₀)
    (S : LaneState G)
    (h : ChainHistory (B.chain t Lfin) (t * (B.s₀ + 1)) 0 G ⟨B.shape0 t Lfin G hG⟩ S)
    (i : ℕ) (hi : i ≤ t) :
    (chainState (i * (B.s₀ + 1)) h).1.numPos * B.κblk ^ i = G.numPos := by
  have hK : ∀ i ≤ t, chainKappa (B.chain t Lfin) 0 (i * (B.s₀ + 1)) = B.κblk ^ i := by
    intro i
    induction i with
    | zero => intro _; simp [chainKappa]
    | succ i ih =>
      intro hi
      have hb := (laneChain_block_consts B.s₀ B.kD t Lfin B.R_fn B.Dg B.hH' B.RzO B.hkD i
        (by omega)).2.2
      change chainKappa (B.chain t Lfin) (i * (B.s₀ + 1)) (B.s₀ + 1) = B.κblk at hb
      rw [add_mul, one_mul, chainKappa_add, ih (by omega), Nat.zero_add, hb, pow_succ]
  rw [← hK i hi]
  exact chainState_numPos _ _ _ _ _ _ _ h (Nat.mul_le_mul_right _ hi)

end LaneBlockParams

end Superlinear.CompressionBridge
