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

public import Superlinear.CompressionBridge.LaneRestoration
public import Superlinear.CompressionBridge.TermCircuitDefs

/-!
# Lane `t`-Block Compression and Compact Terminal Descriptors (`compression.md §§7–8`)

* (A) `LaneStepper`, `LaneHistory`, `LaneHistory.terminal`, `closedValue_eq_sum_histories`:
  repeated exact `(18)` substitutions write the initial closed value as the sum over all
  allowed outer-choice histories of the terminal closed values (`compression.md §7`).
* (B) `LaneState.closedValue_of_zero_width`: a lane state with all widths `0` has closed value
  equal to the product of its independent local evaluations.
* (C) `laneBlock_totalWidth_le`, `laneBlock_width_eq_zero`, `laneBlock_closedValue_eq_prod`:
  the `(19)` numerics, total width after `t` blocks
  `≤ 2⁻¹^t P₀ (d₀ W₀ + √(4c / (1 - 4/κ²)))`, and its zero-width corollary.
* (D) `TerminalDescr` (`compression.md §8`): compact terminal descriptors mirroring
  `SymbolicTermProg`, with `TerminalDescr.ofTermCircuit` exact on parity.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### (A) History iteration (`compression.md §7`) -/

section LaneHistorySection

/-- Abstract lane stepper: one exact `(18)` substitution for every lane state over every lane
base graph. -/
abbrev LaneStepper : Type 1 := (G : LaneBaseGraph) → (S : LaneState G) → LaneStepResult S

/-- `n`-step allowed outer-choice histories driven by the stepper sequence `σ` (step `k` uses
`σ k`): the nested sigma type of index lists `ι₀, ι₁, …, ι_{n-1}`. -/
def LaneHistory : ℕ → (σ : ℕ → LaneStepper) → (G : LaneBaseGraph) → LaneState G → Type
  | 0, _, _, _ => Unit
  | n + 1, σ, G, S => Σ ι : (σ 0 G S).Idx,
      LaneHistory n (fun k => σ (k + 1)) ((σ 0 G S).graph ι) ((σ 0 G S).state ι)

/-- Histories form a finite type. -/
instance LaneHistory.instFintype : ∀ (n : ℕ) (σ : ℕ → LaneStepper) (G : LaneBaseGraph)
    (S : LaneState G), Fintype (LaneHistory n σ G S)
  | 0, _, _, _ => inferInstanceAs (Fintype Unit)
  | n + 1, σ, G, S =>
    have := fun ι => LaneHistory.instFintype n (fun k => σ (k + 1)) ((σ 0 G S).graph ι)
      ((σ 0 G S).state ι)
    inferInstanceAs (Fintype (Σ ι : (σ 0 G S).Idx,
      LaneHistory n (fun k => σ (k + 1)) ((σ 0 G S).graph ι) ((σ 0 G S).state ι)))

/-- Terminal graph and lane state reached at the end of a history. -/
def LaneHistory.terminal : ∀ {n : ℕ} {σ : ℕ → LaneStepper} {G : LaneBaseGraph}
    {S : LaneState G}, LaneHistory n σ G S → Σ G' : LaneBaseGraph, LaneState G'
  | 0, _, G, S, _ => ⟨G, S⟩
  | n + 1, σ, G, S, h =>
    LaneHistory.terminal (n := n) (σ := fun k => σ (k + 1))
      (G := (σ 0 G S).graph h.1) (S := (σ 0 G S).state h.1) h.2

/-- `compression.md §7`: repeated `(18)` substitutions write the initial closed value as the sum
over all `n`-step histories of the terminal closed values. -/
theorem closedValue_eq_sum_histories : ∀ (n : ℕ) (σ : ℕ → LaneStepper) {G : LaneBaseGraph}
    (S : LaneState G), S.closedValue = ∑ h : LaneHistory n σ G S, h.terminal.2.closedValue
  | 0, σ, G, S => (Fintype.sum_unique (fun _ : Unit => S.closedValue)).symm
  | n + 1, σ, G, S => by
    rw [(σ 0 G S).exact]
    refine Eq.trans ?_ (Fintype.sum_sigma (fun h : (Σ ι : (σ 0 G S).Idx,
      LaneHistory n (fun k => σ (k + 1)) ((σ 0 G S).graph ι) ((σ 0 G S).state ι)) =>
        (LaneHistory.terminal (n := n + 1) (σ := σ) (S := S) h).2.closedValue)).symm
    exact Finset.sum_congr rfl fun ι _ =>
      closedValue_eq_sum_histories n (fun k => σ (k + 1)) ((σ 0 G S).state ι)

/-- Constant-stepper form of `closedValue_eq_sum_histories`. -/
theorem closedValue_eq_sum_histories_const (step : LaneStepper) (n : ℕ) {G : LaneBaseGraph}
    (S : LaneState G) :
    S.closedValue = ∑ h : LaneHistory n (fun _ => step) G S, h.terminal.2.closedValue :=
  closedValue_eq_sum_histories n _ S

end LaneHistorySection

/-! ### (B) Zero-width terminals -/

section ZeroWidthSection

/-- A lane state with every actual width `0` has closed value equal to the product over
positions of the independent local evaluations on the (unique) empty labels. -/
theorem LaneState.closedValue_of_zero_width {G : LaneBaseGraph} (S : LaneState G)
    (hb : ∀ f, S.b f = 0) :
    S.closedValue = ∏ w : G.Pos, S.F w (fun _ i => (Fin.cast (hb _) i).elim0)
      (fun _ i => (Fin.cast (hb _) i).elim0) := by
  have : Subsingleton ((f : G.Arc) → Fin (S.b f) → ZMod 2) :=
    ⟨fun _ _ => funext fun f => funext fun i => (Fin.cast (hb f) i).elim0⟩
  unfold LaneState.closedValue
  rw [Fintype.sum_subsingleton _ (fun f i => (Fin.cast (hb f) i).elim0)]

end ZeroWidthSection

/-! ### (C) `(19)` numerics -/

section BlockNumericsSection

/-- `compression.md §7 (19)`: if the block-boundary lane states satisfy
`Lc_{i+1} ≤ Lc_i / 4 + c (P₀ / κ^i)^2` and `Lc_0 ≤ (P₀ d₀ W₀)^2` with `κ > 2`, then the total
width after `t` blocks is at most `2⁻¹^t P₀ (d₀ W₀ + √(4c / (1 - 4/κ²)))`. -/
theorem laneBlock_totalWidth_le {P₀ κ c d₀ W₀ : ℝ} (G : ℕ → LaneBaseGraph)
    (S : (i : ℕ) → LaneState (G i))
    (hP₀ : 0 ≤ P₀) (hκ : 2 < κ) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀) (hW₀ : 0 ≤ W₀)
    (hstep : ∀ i : ℕ, (S (i + 1)).Lc ≤ (S i).Lc / 4 + c * (P₀ / κ ^ i) ^ 2)
    (hinit : (S 0).Lc ≤ (P₀ * d₀ * W₀) ^ 2) (t : ℕ) :
    ((S t).totalWidth : ℝ) ≤
      (2 : ℝ)⁻¹ ^ t * P₀ * (d₀ * W₀ + Real.sqrt (4 * c / (1 - 4 / κ ^ 2))) :=
  (le_abs_self _).trans ((Real.abs_le_sqrt (S t).totalWidth_sq_le_Lc).trans
    (t_block_iteration (fun i => (S i).Lc) hP₀ hκ hc hd₀ hW₀ (fun i => (S i).Lc_nonneg)
      hstep hinit t))

/-- If the `(19)` bound after `t` blocks is `< 1`, every actual width is `0`. -/
theorem laneBlock_width_eq_zero {P₀ κ c d₀ W₀ : ℝ} (G : ℕ → LaneBaseGraph)
    (S : (i : ℕ) → LaneState (G i))
    (hP₀ : 0 ≤ P₀) (hκ : 2 < κ) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀) (hW₀ : 0 ≤ W₀)
    (hstep : ∀ i : ℕ, (S (i + 1)).Lc ≤ (S i).Lc / 4 + c * (P₀ / κ ^ i) ^ 2)
    (hinit : (S 0).Lc ≤ (P₀ * d₀ * W₀) ^ 2) (t : ℕ)
    (hlt : (2 : ℝ)⁻¹ ^ t * P₀ * (d₀ * W₀ + Real.sqrt (4 * c / (1 - 4 / κ ^ 2))) < 1) :
    ∀ f, (S t).b f = 0 := by
  have hR : ((S t).totalWidth : ℝ) < 1 :=
    (laneBlock_totalWidth_le G S hP₀ hκ hc hd₀ hW₀ hstep hinit t).trans_lt hlt
  have h0 : ∑ f, (S t).b f = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hR)
  exact fun f => Finset.sum_eq_zero_iff.mp h0 f (Finset.mem_univ f)

/-- If the `(19)` bound after `t` blocks is `< 1`, the terminal closed value is the product of
independent local evaluations. -/
theorem laneBlock_closedValue_eq_prod {P₀ κ c d₀ W₀ : ℝ} (G : ℕ → LaneBaseGraph)
    (S : (i : ℕ) → LaneState (G i))
    (hP₀ : 0 ≤ P₀) (hκ : 2 < κ) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀) (hW₀ : 0 ≤ W₀)
    (hstep : ∀ i : ℕ, (S (i + 1)).Lc ≤ (S i).Lc / 4 + c * (P₀ / κ ^ i) ^ 2)
    (hinit : (S 0).Lc ≤ (P₀ * d₀ * W₀) ^ 2) (t : ℕ)
    (hlt : (2 : ℝ)⁻¹ ^ t * P₀ * (d₀ * W₀ + Real.sqrt (4 * c / (1 - 4 / κ ^ 2))) < 1) :
    ∃ hb : ∀ f, (S t).b f = 0,
      (S t).closedValue = ∏ w : (G t).Pos, (S t).F w (fun _ i => (Fin.cast (hb _) i).elim0)
        (fun _ i => (Fin.cast (hb _) i).elim0) :=
  have hb := laneBlock_width_eq_zero G S hP₀ hκ hc hd₀ hW₀ hstep hinit t hlt
  ⟨hb, (S t).closedValue_of_zero_width hb⟩

end BlockNumericsSection

/-! ### (E) Shaped steps, step chains, and periodic `t`-blocks (`compression.md §7`) -/

section ShapedSteps

/-- A lane step on graphs of shape `Shape`, landing in graphs of shape `Next`, with the energy
contraction `Lc' ≤ ρ Lc + c P²` and the position count relation `P' κ = P`. -/
structure ShapedStep (Shape Next : LaneBaseGraph → Type) where
  step : ∀ G, Shape G → (S : LaneState G) → LaneStepResult S
  next : ∀ G (hG : Shape G) (S : LaneState G) (ι : (step G hG S).Idx),
    Next ((step G hG S).graph ι)
  ρ : ℝ
  c : ℝ
  κ : ℕ
  energy : ∀ G (hG : Shape G) (S : LaneState G) (ι : (step G hG S).Idx),
    ((step G hG S).state ι).Lc ≤ ρ * S.Lc + c * (G.numPos : ℝ) ^ 2
  pos : ∀ G (hG : Shape G) (S : LaneState G) (ι : (step G hG S).Idx),
    ((step G hG S).graph ι).numPos * κ = G.numPos

/-- Histories of `n` steps of the chain `σ` started at step index `k` (step `k + j` is `σ (k+j)`):
nested sigma types of outer indices. -/
def ChainHistory {Sh : ℕ → LaneBaseGraph → Type}
    (σ : (k : ℕ) → ShapedStep (Sh k) (Sh (k + 1))) :
    (n k : ℕ) → (G : LaneBaseGraph) → Sh k G → LaneState G → Type
  | 0, _, _, _, _ => Unit
  | n + 1, k, G, hG, S => Σ ι : ((σ k).step G hG S).Idx,
      ChainHistory σ n (k + 1) (((σ k).step G hG S).graph ι) ((σ k).next G hG S ι)
        (((σ k).step G hG S).state ι)

/-- Chain histories form a finite type. -/
instance ChainHistory.instFintype {Sh : ℕ → LaneBaseGraph → Type}
    (σ : (k : ℕ) → ShapedStep (Sh k) (Sh (k + 1))) :
    ∀ (n k : ℕ) (G : LaneBaseGraph) (hG : Sh k G) (S : LaneState G),
      Fintype (ChainHistory σ n k G hG S)
  | 0, _, _, _, _ => inferInstanceAs (Fintype Unit)
  | n + 1, k, G, hG, S =>
    have := fun ι => ChainHistory.instFintype σ n (k + 1) (((σ k).step G hG S).graph ι)
      ((σ k).next G hG S ι) (((σ k).step G hG S).state ι)
    inferInstanceAs (Fintype (Σ ι : ((σ k).step G hG S).Idx,
      ChainHistory σ n (k + 1) (((σ k).step G hG S).graph ι) ((σ k).next G hG S ι)
        (((σ k).step G hG S).state ι)))

/-- Graph and lane state after `j` steps of a history (the terminal state once `j ≥ n`). -/
def chainState {Sh : ℕ → LaneBaseGraph → Type}
    {σ : (k : ℕ) → ShapedStep (Sh k) (Sh (k + 1))} :
    (j : ℕ) → ∀ {n k : ℕ} {G : LaneBaseGraph} {hG : Sh k G} {S : LaneState G},
      ChainHistory σ n k G hG S → Σ G' : LaneBaseGraph, LaneState G'
  | 0, _, _, G, _, S, _ => ⟨G, S⟩
  | _ + 1, 0, _, G, _, S, _ => ⟨G, S⟩
  | j + 1, n + 1, k, G, hG, S, h =>
    chainState j (n := n) (k := k + 1) (G := ((σ k).step G hG S).graph h.1)
      (hG := (σ k).next G hG S h.1) (S := ((σ k).step G hG S).state h.1) h.2

variable {Sh : ℕ → LaneBaseGraph → Type} (σ : (k : ℕ) → ShapedStep (Sh k) (Sh (k + 1)))

/-- `compression.md §7`: repeated exact `(18)` steps write the initial closed value as the sum
over all chain histories of the terminal closed values. -/
theorem closedValue_eq_sum_chainHistories : ∀ (n k : ℕ) (G : LaneBaseGraph) (hG : Sh k G)
    (S : LaneState G),
    S.closedValue = ∑ h : ChainHistory σ n k G hG S, (chainState n h).2.closedValue
  | 0, _, _, _, S => (Fintype.sum_unique (fun _ : Unit => S.closedValue)).symm
  | n + 1, k, G, hG, S => by
    rw [((σ k).step G hG S).exact]
    refine Eq.trans ?_ (Fintype.sum_sigma (fun h : (Σ ι : ((σ k).step G hG S).Idx,
      ChainHistory σ n (k + 1) (((σ k).step G hG S).graph ι) ((σ k).next G hG S ι)
        (((σ k).step G hG S).state ι)) =>
          (chainState (n + 1) (n := n + 1) (k := k) (hG := hG) (S := S) h).2.closedValue)).symm
    exact Finset.sum_congr rfl fun ι _ =>
      closedValue_eq_sum_chainHistories n (k + 1) _ ((σ k).next G hG S ι) _

/-- Product of the energy factors of steps `k, …, k + n - 1`. -/
def chainRho : ℕ → ℕ → ℝ
  | _, 0 => 1
  | k, n + 1 => (σ k).ρ * chainRho (k + 1) n

/-- Additive energy constant of steps `k, …, k + n - 1` (in units of the initial `P²`). -/
noncomputable def chainE : ℕ → ℕ → ℝ
  | _, 0 => 0
  | k, n + 1 => chainRho σ (k + 1) n * (σ k).c + chainE (k + 1) n / ((σ k).κ : ℝ) ^ 2

/-- Product of the position divisors of steps `k, …, k + n - 1`. -/
def chainKappa : ℕ → ℕ → ℕ
  | _, 0 => 1
  | k, n + 1 => (σ k).κ * chainKappa (k + 1) n

lemma chainRho_nonneg (hρ : ∀ k, 0 ≤ (σ k).ρ) : ∀ k n, 0 ≤ chainRho σ k n
  | _, 0 => zero_le_one
  | k, n + 1 => mul_nonneg (hρ k) (chainRho_nonneg hρ (k + 1) n)

lemma chainKappa_add : ∀ (k m m' : ℕ),
    chainKappa σ k (m + m') = chainKappa σ k m * chainKappa σ (k + m) m'
  | k, 0, m' => by simp [chainKappa]
  | k, m + 1, m' => by
    rw [Nat.add_right_comm m 1 m']
    change (σ k).κ * chainKappa σ (k + 1) (m + m') =
      ((σ k).κ * chainKappa σ (k + 1) m) * chainKappa σ (k + (m + 1)) m'
    rw [chainKappa_add (k + 1) m m', show k + 1 + m = k + (m + 1) by omega, mul_assoc]

/-- Positions after `m ≤ n` steps: `P_m · κ_k ⋯ κ_{k+m-1} = P₀`. -/
theorem chainState_numPos : ∀ (m n k : ℕ) (G : LaneBaseGraph) (hG : Sh k G) (S : LaneState G)
    (h : ChainHistory σ n k G hG S), m ≤ n →
      (chainState m h).1.numPos * chainKappa σ k m = G.numPos
  | 0, _, _, _, _, _, _, _ => by simp [chainState, chainKappa]
  | m + 1, 0, _, _, _, _, _, hm => absurd hm (by omega)
  | m + 1, n + 1, k, G, hG, S, h, hm => by
    obtain ⟨ι, h'⟩ := h
    have ih := chainState_numPos m n (k + 1) _ _ _ h' (by omega)
    have hp := (σ k).pos G hG S ι
    change (chainState m h').1.numPos * ((σ k).κ * chainKappa σ (k + 1) m) = G.numPos
    rw [← hp, ← ih]
    ring

/-- Energy after `m ≤ n` steps: `Lc_m ≤ (∏ ρ) Lc₀ + E · P₀²`. -/
theorem chainState_Lc_le (hρ : ∀ k, 0 ≤ (σ k).ρ) (hκ : ∀ k, 1 ≤ (σ k).κ) :
    ∀ (m n k : ℕ) (G : LaneBaseGraph) (hG : Sh k G) (S : LaneState G)
      (h : ChainHistory σ n k G hG S), m ≤ n →
      (chainState m h).2.Lc ≤ chainRho σ k m * S.Lc + chainE σ k m * (G.numPos : ℝ) ^ 2
  | 0, _, _, _, _, _, _, _ => by simp [chainState, chainRho, chainE]
  | m + 1, 0, _, _, _, _, _, hm => absurd hm (by omega)
  | m + 1, n + 1, k, G, hG, S, h, hm => by
    obtain ⟨ι, h'⟩ := h
    have ih := chainState_Lc_le hρ hκ m n (k + 1) _ _ _ h' (by omega)
    have he := (σ k).energy G hG S ι
    have hp := (σ k).pos G hG S ι
    have hκpos : (0 : ℝ) < (σ k).κ := by exact_mod_cast hκ k
    have hP : (((σ k).step G hG S).graph ι).numPos = (G.numPos : ℝ) / (σ k).κ := by
      rw [eq_div_iff hκpos.ne', ← hp]
      push_cast
      ring
    have hPi := chainRho_nonneg σ hρ (k + 1) m
    change (chainState m h').2.Lc ≤ ((σ k).ρ * chainRho σ (k + 1) m) * S.Lc +
      (chainRho σ (k + 1) m * (σ k).c + chainE σ (k + 1) m / ((σ k).κ : ℝ) ^ 2) *
        (G.numPos : ℝ) ^ 2
    rw [hP] at ih
    have h2 := mul_le_mul_of_nonneg_left he hPi
    calc (chainState m h').2.Lc
        ≤ chainRho σ (k + 1) m * (((σ k).step G hG S).state ι).Lc +
          chainE σ (k + 1) m * ((G.numPos : ℝ) / (σ k).κ) ^ 2 := ih
      _ ≤ chainRho σ (k + 1) m * ((σ k).ρ * S.Lc + (σ k).c * (G.numPos : ℝ) ^ 2) +
          chainE σ (k + 1) m * ((G.numPos : ℝ) / (σ k).κ) ^ 2 := by linarith
      _ = _ := by ring

/-- Energy along any segment `[j, j + m]` of a history. -/
theorem chainState_Lc_le_seg (hρ : ∀ k, 0 ≤ (σ k).ρ) (hκ : ∀ k, 1 ≤ (σ k).κ) :
    ∀ (j m n k : ℕ) (G : LaneBaseGraph) (hG : Sh k G) (S : LaneState G)
      (h : ChainHistory σ n k G hG S), j + m ≤ n →
      (chainState (j + m) h).2.Lc ≤ chainRho σ (k + j) m * (chainState j h).2.Lc +
        chainE σ (k + j) m * ((chainState j h).1.numPos : ℝ) ^ 2
  | 0, m, n, k, G, hG, S, h, hm => by
    rw [Nat.zero_add]
    exact chainState_Lc_le σ hρ hκ m n k G hG S h (by omega)
  | j + 1, m, 0, _, _, _, _, _, hm => absurd hm (by omega)
  | j + 1, m, n + 1, k, G, hG, S, h, hm => by
    obtain ⟨ι, h'⟩ := h
    have ih := chainState_Lc_le_seg hρ hκ j m n (k + 1) _ _ _ h' (by omega)
    rw [Nat.add_right_comm j 1 m, show k + (j + 1) = k + 1 + j by omega]
    exact ih

/-- Finite-horizon form of `t_block_iteration` (hypotheses only up to block `t`). -/
theorem block_sqrtLc_le_fin {P₀ κ c d₀ W₀ : ℝ} (Lc : ℕ → ℝ) (t : ℕ)
    (hP₀ : 0 ≤ P₀) (hκ : 2 < κ) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀) (hW₀ : 0 ≤ W₀)
    (hnn : ∀ i ≤ t, 0 ≤ Lc i)
    (hstep : ∀ i < t, Lc (i + 1) ≤ Lc i / 4 + c * (P₀ / κ ^ i) ^ 2)
    (hinit : Lc 0 ≤ (P₀ * d₀ * W₀) ^ 2) :
    Real.sqrt (Lc t) ≤ (2 : ℝ)⁻¹ ^ t * P₀ * (d₀ * W₀ + Real.sqrt (4 * c / (1 - 4 / κ ^ 2))) := by
  set L' : ℕ → ℝ := fun i => if i ≤ t then Lc i else 0 with hL'
  have hnn' : ∀ i, 0 ≤ L' i := fun i => by
    simp only [hL']
    split_ifs with hi
    · exact hnn i hi
    · exact le_rfl
  have hstep' : ∀ i, L' (i + 1) ≤ L' i / 4 + c * (P₀ / κ ^ i) ^ 2 := fun i => by
    by_cases hi : i < t
    · simp only [hL', if_pos (show i + 1 ≤ t by omega), if_pos hi.le]
      exact hstep i hi
    · simp only [hL', if_neg (show ¬ i + 1 ≤ t by omega)]
      exact add_nonneg (div_nonneg (hnn' i) (by norm_num)) (mul_nonneg hc (sq_nonneg _))
  have h0 : L' 0 = Lc 0 := if_pos (Nat.zero_le t)
  have ht : L' t = Lc t := if_pos le_rfl
  have h := t_block_iteration L' hP₀ hκ hc hd₀ hW₀ hnn' hstep' (by rw [h0]; exact hinit) t
  rwa [ht] at h

/-- `compression.md §7 (19)` along chains: if every block of `b` consecutive steps contracts
energy by `≤ 1/4`, has additive constant `≤ Eblk` and divides positions by `κblk > 2`, then every
terminal of every `t`-block history has total width `≤ 2⁻¹^t P₀ (d₀ W₀ + √(4Eblk/(1-4/κblk²)))`. -/
theorem chain_block_totalWidth_le (hρ : ∀ k, 0 ≤ (σ k).ρ) (hκ : ∀ k, 1 ≤ (σ k).κ)
    {b t κblk : ℕ} {Eblk d₀ W₀ : ℝ}
    (hblkρ : ∀ i < t, chainRho σ (i * b) b ≤ 1 / 4)
    (hblkE : ∀ i < t, chainE σ (i * b) b ≤ Eblk)
    (hblkκ : ∀ i < t, chainKappa σ (i * b) b = κblk)
    (hκblk : 2 < κblk) (hE : 0 ≤ Eblk) (hd₀ : 0 ≤ d₀) (hW₀ : 0 ≤ W₀)
    (G : LaneBaseGraph) (hG : Sh 0 G) (S : LaneState G)
    (hinit : S.Lc ≤ ((G.numPos : ℝ) * d₀ * W₀) ^ 2)
    (h : ChainHistory σ (t * b) 0 G hG S) :
    ((chainState (t * b) h).2.totalWidth : ℝ) ≤
      (2 : ℝ)⁻¹ ^ t * G.numPos * (d₀ * W₀ + Real.sqrt (4 * Eblk / (1 - 4 / (κblk : ℝ) ^ 2))) := by
  have hκb : (0 : ℝ) < κblk := by exact_mod_cast (show 0 < κblk by omega)
  have hK : ∀ i ≤ t, chainKappa σ 0 (i * b) = κblk ^ i := by
    intro i
    induction i with
    | zero => intro _; simp [chainKappa]
    | succ i ih =>
      intro hi
      rw [add_mul, one_mul, chainKappa_add, ih (by omega), Nat.zero_add, hblkκ i (by omega),
        pow_succ]
  have hP : ∀ i ≤ t, ((chainState (i * b) h).1.numPos : ℝ) = G.numPos / (κblk : ℝ) ^ i := by
    intro i hi
    have hmb : i * b ≤ t * b := Nat.mul_le_mul_right b hi
    have h1 := chainState_numPos σ (i * b) (t * b) 0 G hG S h hmb
    rw [hK i hi] at h1
    rw [eq_div_iff (pow_pos hκb i).ne', ← h1]
    push_cast
    ring
  have hstep : ∀ i < t, (chainState ((i + 1) * b) h).2.Lc ≤
      (chainState (i * b) h).2.Lc / 4 + Eblk * ((G.numPos : ℝ) / (κblk : ℝ) ^ i) ^ 2 := by
    intro i hi
    have hseg := chainState_Lc_le_seg σ hρ hκ (i * b) b (t * b) 0 G hG S h
      (by rw [← add_one_mul]; exact Nat.mul_le_mul_right b hi)
    rw [Nat.zero_add, ← add_one_mul, hP i hi.le] at hseg
    have hL := (chainState (i * b) h).2.Lc_nonneg
    have h1 := mul_le_mul_of_nonneg_right (hblkρ i hi) hL
    have h2 := mul_le_mul_of_nonneg_right (hblkE i hi)
      (sq_nonneg ((G.numPos : ℝ) / (κblk : ℝ) ^ i))
    linarith
  have hsq := (chainState (t * b) h).2.totalWidth_sq_le_Lc
  refine (le_abs_self _).trans ((Real.abs_le_sqrt hsq).trans ?_)
  exact block_sqrtLc_le_fin (fun i => (chainState (i * b) h).2.Lc) t
    (Nat.cast_nonneg G.numPos) (by exact_mod_cast hκblk) hE hd₀ hW₀
    (fun i _ => (chainState (i * b) h).2.Lc_nonneg) hstep
    (by rw [Nat.zero_mul]; exact hinit)

/-- If the chain `(19)` bound is `< 1`, every terminal of every `t`-block history has width `0`. -/
theorem chain_block_width_eq_zero (hρ : ∀ k, 0 ≤ (σ k).ρ) (hκ : ∀ k, 1 ≤ (σ k).κ)
    {b t κblk : ℕ} {Eblk d₀ W₀ : ℝ}
    (hblkρ : ∀ i < t, chainRho σ (i * b) b ≤ 1 / 4)
    (hblkE : ∀ i < t, chainE σ (i * b) b ≤ Eblk)
    (hblkκ : ∀ i < t, chainKappa σ (i * b) b = κblk)
    (hκblk : 2 < κblk) (hE : 0 ≤ Eblk) (hd₀ : 0 ≤ d₀) (hW₀ : 0 ≤ W₀)
    (G : LaneBaseGraph) (hG : Sh 0 G) (S : LaneState G)
    (hinit : S.Lc ≤ ((G.numPos : ℝ) * d₀ * W₀) ^ 2)
    (hlt : (2 : ℝ)⁻¹ ^ t * G.numPos *
      (d₀ * W₀ + Real.sqrt (4 * Eblk / (1 - 4 / (κblk : ℝ) ^ 2))) < 1)
    (h : ChainHistory σ (t * b) 0 G hG S) :
    ∀ f, (chainState (t * b) h).2.b f = 0 := by
  have hR : ((chainState (t * b) h).2.totalWidth : ℝ) < 1 :=
    (chain_block_totalWidth_le σ hρ hκ hblkρ hblkE hblkκ hκblk hE hd₀ hW₀ G hG S hinit h).trans_lt
      hlt
  have h0 : ∑ f, (chainState (t * b) h).2.b f = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hR)
  exact fun f => Finset.sum_eq_zero_iff.mp h0 f (Finset.mem_univ f)

/-- If the chain `(19)` bound is `< 1`, the initial closed value is the sum over all `t`-block
histories of the products of independent local evaluations of the terminal factors. -/
theorem chain_block_closedValue_eq_sum_prod (hρ : ∀ k, 0 ≤ (σ k).ρ) (hκ : ∀ k, 1 ≤ (σ k).κ)
    {b t κblk : ℕ} {Eblk d₀ W₀ : ℝ}
    (hblkρ : ∀ i < t, chainRho σ (i * b) b ≤ 1 / 4)
    (hblkE : ∀ i < t, chainE σ (i * b) b ≤ Eblk)
    (hblkκ : ∀ i < t, chainKappa σ (i * b) b = κblk)
    (hκblk : 2 < κblk) (hE : 0 ≤ Eblk) (hd₀ : 0 ≤ d₀) (hW₀ : 0 ≤ W₀)
    (G : LaneBaseGraph) (hG : Sh 0 G) (S : LaneState G)
    (hinit : S.Lc ≤ ((G.numPos : ℝ) * d₀ * W₀) ^ 2)
    (hlt : (2 : ℝ)⁻¹ ^ t * G.numPos *
      (d₀ * W₀ + Real.sqrt (4 * Eblk / (1 - 4 / (κblk : ℝ) ^ 2))) < 1) :
    ∃ hb : ∀ (h : ChainHistory σ (t * b) 0 G hG S) f, (chainState (t * b) h).2.b f = 0,
      S.closedValue = ∑ h : ChainHistory σ (t * b) 0 G hG S,
        ∏ w, (chainState (t * b) h).2.F w (fun _ i => (Fin.cast (hb h _) i).elim0)
          (fun _ i => (Fin.cast (hb h _) i).elim0) := by
  have hb := fun h => chain_block_width_eq_zero σ hρ hκ hblkρ hblkE hblkκ hκblk hE hd₀ hW₀ G hG
    S hinit hlt h
  refine ⟨hb, (closedValue_eq_sum_chainHistories σ (t * b) 0 G hG S).trans ?_⟩
  exact Finset.sum_congr rfl fun h _ => (chainState (t * b) h).2.closedValue_of_zero_width (hb h)

/-- Periodic chains: if the constants of `σ` have period `b`, the block constants of every block
equal those of the first block. -/
theorem chain_consts_periodic {b : ℕ} (hρp : ∀ k, (σ (k + b)).ρ = (σ k).ρ)
    (hcp : ∀ k, (σ (k + b)).c = (σ k).c) (hκp : ∀ k, (σ (k + b)).κ = (σ k).κ) (i n : ℕ) :
    chainRho σ (i * b) n = chainRho σ 0 n ∧ chainE σ (i * b) n = chainE σ 0 n ∧
      chainKappa σ (i * b) n = chainKappa σ 0 n := by
  have hR : ∀ n k, chainRho σ (k + b) n = chainRho σ k n := by
    intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      change (σ (k + b)).ρ * chainRho σ (k + b + 1) n = (σ k).ρ * chainRho σ (k + 1) n
      rw [hρp, Nat.add_right_comm, ih]
  have hE : ∀ n k, chainE σ (k + b) n = chainE σ k n := by
    intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      change chainRho σ (k + b + 1) n * (σ (k + b)).c + chainE σ (k + b + 1) n /
          ((σ (k + b)).κ : ℝ) ^ 2 =
        chainRho σ (k + 1) n * (σ k).c + chainE σ (k + 1) n / ((σ k).κ : ℝ) ^ 2
      rw [hcp, hκp, Nat.add_right_comm, ih, hR]
  have hK : ∀ n k, chainKappa σ (k + b) n = chainKappa σ k n := by
    intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      change (σ (k + b)).κ * chainKappa σ (k + b + 1) n = (σ k).κ * chainKappa σ (k + 1) n
      rw [hκp, Nat.add_right_comm, ih]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul, hR, hE, hK]
    exact ih

end ShapedSteps

/-! ### (F) Prop-shaped steps, identity steps, truncated chains, and the `§6` step -/

section PropShaped

/-- Shaped step whose shapes are predicates (wrapped in `PLift`). -/
abbrev PShapedStep (P Q : LaneBaseGraph → Prop) : Type 1 :=
  ShapedStep (fun G => PLift (P G)) (fun G => PLift (Q G))

/-- Weaken the shapes of a Prop-shaped step along implications (same step and constants). -/
def ShapedStep.weaken {P Q P' Q' : LaneBaseGraph → Prop} (τ : PShapedStep P Q)
    (hP : ∀ G, P' G → P G) (hQ : ∀ G, Q G → Q' G) : PShapedStep P' Q' where
  step G hG S := τ.step G ⟨hP G hG.down⟩ S
  next G hG S ι := ⟨hQ _ (τ.next G ⟨hP G hG.down⟩ S ι).down⟩
  ρ := τ.ρ
  c := τ.c
  κ := τ.κ
  energy G hG S ι := τ.energy G ⟨hP G hG.down⟩ S ι
  pos G hG S ι := τ.pos G ⟨hP G hG.down⟩ S ι

/-- The trivial exact step (one outer index, same graph and state). -/
def LaneStepResult.self {G : LaneBaseGraph} (S : LaneState G) : LaneStepResult S where
  Idx := Unit
  graph _ := G
  state _ := S
  exact := (Fintype.sum_unique (fun _ : Unit => S.closedValue)).symm

/-- Identity step on graphs satisfying `P` (`ρ = 1`, `c = 0`, `κ = 1`). -/
def ShapedStep.idStep (P : LaneBaseGraph → Prop) : PShapedStep P P where
  step _ _ S := LaneStepResult.self S
  next _ hG _ _ := hG
  ρ := 1
  c := 0
  κ := 1
  energy _ _ S _ := by
    change S.Lc ≤ 1 * S.Lc + 0 * _
    simp
  pos _ _ _ _ := mul_one _

/-- Shapes of a chain truncated after `N` steps: step index `k` uses the shape of `min k N`. -/
def truncShape (Shp : ℕ → LaneBaseGraph → Prop) (N k : ℕ) (G : LaneBaseGraph) : Prop :=
  Shp (min k N) G

/-- Chain built from steps `τ k` for `k < N`, continued by identity steps after `N`. -/
noncomputable def truncChain {Shp : ℕ → LaneBaseGraph → Prop} {N : ℕ}
    (τ : (k : ℕ) → k < N → PShapedStep (Shp k) (Shp (k + 1))) (k : ℕ) :
    PShapedStep (truncShape Shp N k) (truncShape Shp N (k + 1)) :=
  if h : k < N then
    (τ k h).weaken (fun G hG => by
        unfold truncShape at hG; rwa [min_eq_left h.le] at hG)
      (fun G hG => by unfold truncShape; rwa [min_eq_left (show k + 1 ≤ N by omega)])
  else
    (ShapedStep.idStep (Shp N)).weaken (fun G hG => by
        unfold truncShape at hG; rwa [min_eq_right (show N ≤ k by omega)] at hG)
      (fun G hG => by unfold truncShape; rwa [min_eq_right (show N ≤ k + 1 by omega)])

lemma truncChain_of_lt {Shp : ℕ → LaneBaseGraph → Prop} {N : ℕ}
    (τ : (k : ℕ) → k < N → PShapedStep (Shp k) (Shp (k + 1))) {k : ℕ} (h : k < N) :
    (truncChain τ k).ρ = (τ k h).ρ ∧ (truncChain τ k).c = (τ k h).c ∧
      (truncChain τ k).κ = (τ k h).κ := by
  unfold truncChain
  rw [dif_pos h]
  exact ⟨rfl, rfl, rfl⟩

lemma truncChain_of_ge {Shp : ℕ → LaneBaseGraph → Prop} {N : ℕ}
    (τ : (k : ℕ) → k < N → PShapedStep (Shp k) (Shp (k + 1))) {k : ℕ} (h : N ≤ k) :
    (truncChain τ k).ρ = 1 ∧ (truncChain τ k).c = 0 ∧ (truncChain τ k).κ = 1 := by
  unfold truncChain
  rw [dif_neg (by omega)]
  exact ⟨rfl, rfl, rfl⟩

/-- Lane bits still to be consumed by steps `k, …, N - 1` (step `i` consumes `cons i`). -/
def laneRem (cons : ℕ → ℕ) (N k : ℕ) : ℕ := ∑ i ∈ Finset.Ico k N, cons i

lemma laneRem_succ (cons : ℕ → ℕ) {N k : ℕ} (h : k < N) :
    laneRem cons N k = cons k + laneRem cons N (k + 1) :=
  Finset.sum_eq_sum_Ico_succ_bot h cons

lemma laneRem_self (cons : ℕ → ℕ) (N : ℕ) : laneRem cons N N = 0 := by
  simp [laneRem]

end PropShaped

section WidthInit

/-- `hinit` of `(19)`: widths `≤ W₀` give `Lc ≤ (P d W₀)^2`. -/
theorem LaneState.Lc_le_of_width_le {G : LaneBaseGraph} (S : LaneState G) {W₀ : ℕ}
    (hW : ∀ f, S.b f ≤ W₀) : S.Lc ≤ ((G.numPos : ℝ) * G.d * W₀) ^ 2 := by
  unfold LaneState.Lc
  have hle : ∀ f : G.Arc, ((S.b f : ℝ)) ^ 2 * ((G.numPos * G.d : ℕ) : ℝ) ≤
      (W₀ : ℝ) ^ 2 * ((G.numPos * G.d : ℕ) : ℝ) := fun f =>
    mul_le_mul_of_nonneg_right (by gcongr; exact_mod_cast hW f) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun f _ => hle f).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, G.card_arc, nsmul_eq_mul]
  push_cast
  ring

end WidthInit

section RestStep

/-- Transport a `Deg4Graph` along an equality of orders. -/
def castDeg4 {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M) : Deg4Graph M' := h ▸ Dg

/-- Transport a family of `§2` realizations along `castDeg4`. -/
def transportRz {H' C₀ : ℝ} {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M) (hM : 0 < M)
    (hM' : 0 < M')
    (Rz : (a : (deg4_matrix_net Dg hM).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg hM) a H' C₀) :
    (a : (deg4_matrix_net (castDeg4 h Dg) hM').I → ℕ) →
      OuterWireRealization (deg4_matrix_net (castDeg4 h Dg) hM') a H' C₀ := by
  subst h
  exact Rz

/-- Restoration data of a graph of degree `2^n` with `n + L'` lane bits. -/
def restData (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n)) (G : LaneBaseGraph)
    (hG : G.d = 2 ^ n ∧ G.L = n + L') : RestorationData where
  G := G
  n := n
  L' := L'
  hn := hn
  hD := hG.1
  hL := hG.2
  Dg := castDeg4 hG.1.symm Dg

lemma two_pow_pos_nat (n : ℕ) : 0 < 2 ^ n := pow_pos (by norm_num) n

/-- The `§6` restoration as a Prop-shaped step: degree `2^n` with `n + L'` lane bits ↦ degree
`64` with `L'` lane bits, `κ = 1`, `ρ = 64 (1 + 2H'/2^n)`, `c = 128 C₀ / 2^n`. -/
noncomputable def restShapedStep (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n)) {H' C₀ : ℝ}
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀) :
    PShapedStep (fun G => G.d = 2 ^ n ∧ G.L = n + L') (fun G => G.d = 64 ∧ G.L = L') where
  step G hG S := RestorationData.laneRestoration (restData n L' hn Dg G hG.down) S
    (transportRz hG.down.1.symm Dg (two_pow_pos_nat n) (restData n L' hn Dg G hG.down).d_pos Rz)
  next _ _ _ _ := ⟨⟨rfl, rfl⟩⟩
  ρ := 64 * (1 + 2 * H' / 2 ^ n)
  c := 128 * C₀ / 2 ^ n
  κ := 1
  energy G hG S ι := by
    have h := RestorationData.restoredState_Lc_le (restData n L' hn Dg G hG.down) S
      (transportRz hG.down.1.symm Dg (two_pow_pos_nat n) (restData n L' hn Dg G hG.down).d_pos
        Rz) ι
    have hd : ((G.d : ℕ) : ℝ) = 2 ^ n := by rw [hG.down.1]; norm_num
    change _ ≤ 64 * (1 + 2 * H' / ((G.d : ℕ) : ℝ)) * S.Lc +
      128 * C₀ * ((G.numPos : ℕ) : ℝ) ^ 2 / ((G.d : ℕ) : ℝ) at h
    rw [hd] at h
    refine h.trans (le_of_eq ?_)
    ring
  pos G hG S ι := by
    rw [mul_one]
    exact RestorationData.newGraph_numPos _

end RestStep

/-! ### §8: Standalone Compact Terminal Descriptor (`TerminalDescr`, mirrors `SymbolicTermProg`) -/

section TerminalDescrSection

/-- Selector prefix-trie node (field-for-field mirror of `PrefixTrieNode`). -/
inductive TDTrieNode : Type
  | leaf (cktIdx : ℕ)
  | branch (zeroIdx oneIdx : ℕ)
  deriving DecidableEq, Repr

/-- Compact symbolic operation (field-for-field mirror of `SymOp`). -/
inductive TDSymOp : Type
  | repeatBlock (count : ℕ) (isXor : Bool) (cktIdx : ℕ) (args : List (ℕ × ℕ))
  | s1Repeat (trieRoot selOff selLen qRep : ℕ) (argSpecs : List (ℕ × ℕ))
  deriving DecidableEq, Repr

/-- Compact terminal descriptor (field-for-field mirror of `SymbolicTermProg`). -/
structure TerminalDescr where
  numIn : ℕ
  numHid : ℕ
  lib : List TermCircuit
  trie : List TDTrieNode
  ops : List TDSymOp
  deriving DecidableEq

/-- Walk `trie` from `nodeIdx` along `selBits` (mirror of `evalTrie`). -/
def tdEvalTrie (trie : List TDTrieNode) (nodeIdx : ℕ) (selBits : List Bool) : ℕ :=
  match trie[nodeIdx]? with
  | some (.leaf cktIdx) => cktIdx
  | some (.branch zIdx oIdx) =>
    match selBits with
    | [] => 0
    | b :: rest => tdEvalTrie trie (if b then oIdx else zIdx) rest
  | none => 0

/-- Evaluate `count` strided copies of `lib[cktIdx]` (mirror of `evalRepeat`). -/
def tdEvalRepeat (lib : List TermCircuit) (baseWires : List Bool)
    (count : ℕ) (isXor : Bool) (cktIdx : ℕ) (args : List (ℕ × ℕ)) : Bool :=
  match lib[cktIdx]? with
  | none => !isXor
  | some c =>
    (List.range count).foldl (fun acc r =>
      let xSub : Fin c.numIn → Bool := fun j =>
        let (off, stride) := args.getD j.val (0, 0)
        baseWires.getD (off + r * stride) false
      let bit := c.eval xSub (fun _ => false)
      if isXor then Bool.xor acc bit else acc && bit) (!isXor)

/-- Evaluate one `TDSymOp` (mirror of `SymOp.eval`). -/
def TDSymOp.eval (lib : List TermCircuit) (trie : List TDTrieNode)
    (baseWires : List Bool) : TDSymOp → Bool
  | .repeatBlock count isXor cktIdx args =>
    tdEvalRepeat lib baseWires count isXor cktIdx args
  | .s1Repeat trieRoot selOff selLen qRep argSpecs =>
    let selBits := List.ofFn (fun j : Fin selLen => baseWires.getD (selOff + j.val) false)
    let cktIdx := tdEvalTrie trie trieRoot selBits
    tdEvalRepeat lib baseWires qRep true cktIdx argSpecs

/-- `Bool.xor` sum of all ops (mirror of `SymbolicTermProg.eval`). -/
def TerminalDescr.eval (p : TerminalDescr)
    (xIn : Fin p.numIn → Bool) (zHid : Fin p.numHid → Bool) : Bool :=
  let baseWires := List.ofFn xIn ++ List.ofFn zHid
  p.ops.foldl (fun acc op => Bool.xor acc (op.eval p.lib p.trie baseWires)) false

/-- `ZMod 2` parity over hidden bits (mirror of `SymbolicTermProg.parity`). -/
def TerminalDescr.parity (p : TerminalDescr) (xIn : Fin p.numIn → Bool) : ZMod 2 :=
  ∑ zHid : Fin p.numHid → Bool, if p.eval xIn zHid then 1 else 0

/-- Trie-resolution certificate (mirror of `TrieResolves`). -/
def TDTrieResolves (lib : List TermCircuit) (trie : List TDTrieNode) (expIn : ℕ) :
    ℕ → ℕ → Prop
  | 0, nodeIdx =>
    ∃ cktIdx, ∃ hlt : cktIdx < lib.length,
      trie[nodeIdx]? = some (.leaf cktIdx) ∧ lib[cktIdx].numIn = expIn
  | rem + 1, nodeIdx =>
    match trie[nodeIdx]? with
    | some (.leaf cktIdx) =>
      ∃ hlt : cktIdx < lib.length, lib[cktIdx].numIn = expIn
    | some (.branch zIdx oIdx) =>
      TDTrieResolves lib trie expIn rem zIdx ∧ TDTrieResolves lib trie expIn rem oIdx
    | none => False

/-- Well-formedness of one `TDSymOp` (mirror of `SymOp.WellFormed`). -/
def TDSymOp.WellFormed (numIn numHid : ℕ) (lib : List TermCircuit)
    (trie : List TDTrieNode) : TDSymOp → Prop
  | .repeatBlock count _isXor cktIdx args =>
    ∃ hlt : cktIdx < lib.length,
      args.length = lib[cktIdx].numIn ∧
        ∀ a ∈ args, a.1 ≤ numIn + numHid ∧ a.2 ≤ numIn + numHid ∧
          ∀ r < count, a.1 + r * a.2 < numIn + numHid
  | .s1Repeat trieRoot selOff selLen qRep argSpecs =>
    trieRoot < trie.length ∧
      selOff + selLen ≤ numIn + numHid ∧
      TDTrieResolves lib trie argSpecs.length selLen trieRoot ∧
      ∀ a ∈ argSpecs, a.1 ≤ numIn + numHid ∧ a.2 ≤ numIn + numHid ∧
        ∀ r < qRep, a.1 + r * a.2 < numIn + numHid

/-- Well-formedness of a `TerminalDescr` (mirror of `SymbolicTermProg.WellFormed`). -/
def TerminalDescr.WellFormed (p : TerminalDescr) : Prop :=
  (∀ c ∈ p.lib, c.WellFormed ∧ c.numHid = 0) ∧
    (∀ node ∈ p.trie, match node with
      | .leaf cktIdx => cktIdx < p.lib.length
      | .branch zIdx oIdx => zIdx < p.trie.length ∧ oIdx < p.trie.length) ∧
    (∀ op ∈ p.ops, op.WellFormed p.numIn p.numHid p.lib p.trie)

/-- Total library gate count (mirror of `totalLibGates`). -/
def TerminalDescr.totalLibGates (p : TerminalDescr) : ℕ :=
  (p.lib.map (fun c => c.gates.length)).sum

/-- Maximum library wire count (mirror of `maxLibWires`). -/
def TerminalDescr.maxLibWires (p : TerminalDescr) : ℕ :=
  p.lib.foldl (fun acc c => max acc (c.numIn + c.gates.length)) 0

/-- Number of argument specs of a `TDSymOp` (mirror of `SymOp.argsLen`). -/
def TDSymOp.argsLen : TDSymOp → ℕ
  | .repeatBlock _ _ _ args => args.length
  | .s1Repeat _ _ _ _ argSpecs => argSpecs.length

/-- Total argument specs (mirror of `totalOpArgs`). -/
def TerminalDescr.totalOpArgs (p : TerminalDescr) : ℕ :=
  (p.ops.map TDSymOp.argsLen).sum

/-- Repetition count of a `TDSymOp` (mirror of `SymOp.repCount`). -/
def TDSymOp.repCount : TDSymOp → ℕ
  | .repeatBlock count _ _ _ => count
  | .s1Repeat _ _ _ qRep _ => qRep

/-- Maximum repetition count (mirror of `SymbolicTermProg.maxCount`). -/
def TerminalDescr.maxCount (p : TerminalDescr) : ℕ :=
  p.ops.foldl (fun acc op => max acc op.repCount) 0

/-- Hidden-bit-free library copy of `c` reading all `numIn + numHid` base wires. -/
def TerminalDescr.libCircuit (c : TermCircuit) : TermCircuit :=
  { numIn := c.numIn + c.numHid, numHid := 0, gates := c.gates }

/-- Identity argument specs `(j, 0)` for `j < n`. -/
def TerminalDescr.idArgs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun j => (j, 0)

/-- Compact descriptor of a terminal factor `c`: one library circuit, one `repeatBlock`. -/
def TerminalDescr.ofTermCircuit (c : TermCircuit) : TerminalDescr :=
  { numIn := c.numIn, numHid := c.numHid, lib := [TerminalDescr.libCircuit c], trie := [],
    ops := [.repeatBlock 1 true 0 (TerminalDescr.idArgs (c.numIn + c.numHid))] }

private lemma td_ofFn_getD (l : List Bool) (n : ℕ) (h : l.length = n) :
    List.ofFn (fun j : Fin n => l.getD j.val false) = l := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

private lemma td_idArgs_getD (n j : ℕ) (hj : j < n) :
    (TerminalDescr.idArgs n).getD j (0, 0) = (j, 0) := by
  simp [TerminalDescr.idArgs, List.getElem?_range hj]

lemma TerminalDescr.ofTermCircuit_eval (c : TermCircuit) (xIn : Fin c.numIn → Bool)
    (zHid : Fin c.numHid → Bool) :
    (TerminalDescr.ofTermCircuit c).eval xIn zHid = c.eval xIn zHid := by
  have hlen : (List.ofFn xIn ++ List.ofFn zHid).length = c.numIn + c.numHid := by simp
  have hx : (fun j : Fin (TerminalDescr.libCircuit c).numIn =>
      (List.ofFn xIn ++ List.ofFn zHid).getD
        (((TerminalDescr.idArgs (c.numIn + c.numHid)).getD j.val (0, 0)).1 +
          0 * ((TerminalDescr.idArgs (c.numIn + c.numHid)).getD j.val (0, 0)).2) false) =
      fun j : Fin (c.numIn + c.numHid) => (List.ofFn xIn ++ List.ofFn zHid).getD j.val false := by
    funext j
    rw [td_idArgs_getD (c.numIn + c.numHid) j.val j.isLt]
    simp
  have hwires : List.ofFn (fun j : Fin (TerminalDescr.libCircuit c).numIn =>
      (List.ofFn xIn ++ List.ofFn zHid).getD
        (((TerminalDescr.idArgs (c.numIn + c.numHid)).getD j.val (0, 0)).1 +
          0 * ((TerminalDescr.idArgs (c.numIn + c.numHid)).getD j.val (0, 0)).2) false) =
      List.ofFn xIn ++ List.ofFn zHid := by
    rw [hx]
    exact td_ofFn_getD _ _ hlen
  simp only [TerminalDescr.eval, TerminalDescr.ofTermCircuit, TDSymOp.eval, tdEvalRepeat,
    List.foldl_cons, List.foldl_nil, List.getElem?_cons_zero, List.range_one, Bool.false_xor,
    ↓reduceIte, Bool.not_true]
  simp only [TermCircuit.eval]
  simp only [TerminalDescr.libCircuit, List.ofFn_zero, List.append_nil] at hwires ⊢
  rw [hwires]

/-- `evalTermDescr_eq_parity`: the compact descriptor has exactly the terminal parity. -/
theorem evalTermDescr_eq_parity (c : TermCircuit) (xIn : Fin c.numIn → Bool) :
    (TerminalDescr.ofTermCircuit c).parity xIn = c.parity xIn := by
  unfold TerminalDescr.parity TermCircuit.parity
  refine Finset.sum_congr rfl fun zHid _ => ?_
  exact congrArg (fun b : Bool => if b then (1 : ZMod 2) else 0)
    (TerminalDescr.ofTermCircuit_eval c xIn zHid)

theorem TerminalDescr.ofTermCircuit_wellFormed (c : TermCircuit) (hc : c.WellFormed) :
    (TerminalDescr.ofTermCircuit c).WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · intro c' hc'
    simp only [TerminalDescr.ofTermCircuit, List.mem_singleton] at hc'
    subst hc'
    refine ⟨⟨hc.1, fun i hi => ?_⟩, rfl⟩
    have h := hc.2 i hi
    exact ⟨h.1, h.2⟩
  · intro node hnode
    simp [TerminalDescr.ofTermCircuit] at hnode
  · intro op hop
    simp only [TerminalDescr.ofTermCircuit, List.mem_singleton] at hop
    subst hop
    refine ⟨Nat.one_pos, by simp [TerminalDescr.idArgs, TerminalDescr.ofTermCircuit,
      TerminalDescr.libCircuit], ?_⟩
    intro a ha
    simp only [TerminalDescr.idArgs, List.mem_map, List.mem_range] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    refine ⟨le_of_lt hj, Nat.zero_le _, fun r _ => ?_⟩
    simpa [TerminalDescr.ofTermCircuit] using hj

/-- Size profile of the compact descriptor of `c`. -/
theorem TerminalDescr.ofTermCircuit_size (c : TermCircuit) :
    (TerminalDescr.ofTermCircuit c).numIn = c.numIn ∧
    (TerminalDescr.ofTermCircuit c).numHid = c.numHid ∧
    (TerminalDescr.ofTermCircuit c).totalLibGates = c.gates.length ∧
    (TerminalDescr.ofTermCircuit c).maxLibWires = c.numIn + c.numHid + c.gates.length ∧
    (TerminalDescr.ofTermCircuit c).lib.length = 1 ∧
    (TerminalDescr.ofTermCircuit c).trie.length = 0 ∧
    (TerminalDescr.ofTermCircuit c).ops.length = 1 ∧
    (TerminalDescr.ofTermCircuit c).totalOpArgs = c.numIn + c.numHid ∧
    (TerminalDescr.ofTermCircuit c).maxCount = 1 := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · simp [TerminalDescr.totalLibGates, TerminalDescr.ofTermCircuit, TerminalDescr.libCircuit]
  · simp [TerminalDescr.maxLibWires, TerminalDescr.ofTermCircuit, TerminalDescr.libCircuit]
  · simp [TerminalDescr.totalOpArgs, TerminalDescr.ofTermCircuit, TDSymOp.argsLen,
      TerminalDescr.idArgs]
  · simp [TerminalDescr.maxCount, TerminalDescr.ofTermCircuit, TDSymOp.repCount]
end TerminalDescrSection

end Superlinear.CompressionBridge
