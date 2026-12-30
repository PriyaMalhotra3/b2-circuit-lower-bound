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

public import Superlinear.CompressionBridge.LanePackingStep

/-!
# The Lane `t`-Block Chain: `s₀` Packing Steps and One Restoration per Block (`compression.md §7`)

One block consists of `s₀` packing steps starting from degree `d₀ = 64 = 2^6` (degree exponents
`degExp j`, `2 ^ degExp (j+1) = lanePackDPrime (degExp j)`), then one degree-raising step to an
available order `D = 2^kD ≥ 2^degExp s₀` (every arc split into `2^(kD - degExp s₀)` nearly equal
parallel arcs: `ρ = 1`, `c = D²/4`, `κ = 1`), composed (`ShapedStep.comp`) with the `§6`
restoration at `D` back to degree `64`. Block length `b = s₀ + 1`; step `k` has kind `k % b`.
Step `k` consumes `chainCons s₀ kD k` lane bits (`lanePackBits` for packing, `kD` for the raised
restoration); shapes record `G.L = Lfin + laneRem (chainCons s₀ kD) (t b) k`.

* `ShapedStep.comp`, `raiseGraph`, `raiseLane`, `Lc_raiseLane_le`, `raiseShapedStep`.
* `laneChain s₀ kD t Lfin R_fn Dg hH' Rz hkD`: the truncated chain (identity after `t b` steps).
* Block constants: `blockRho_eq` (`(126/127)^s₀ · 64 (1 + 2H'/D)`), `blockKappa_eq`
  (`∏_{j<s₀} K_j`), `two_lt_blockKappa`, `blockE_nonneg`; lane bits `blockBits s₀ kD`.
* `laneChain_closedValue_eq_sum`, `laneChain_totalWidth_le` (`(19)`).
* `LaneBlockParams` and `exists_laneBlockParams` (from six-site `(16)` geometry, a
  `ComparisonFamily`, and `(17)` geometry), with `closedValue_eq_sum`, `totalWidth_le`,
  `width_eq_zero`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Degree exponents -/

/-- Degree exponent after one packing step: `lanePackDPrime m = 2 ^ lanePackNextExp m`. -/
def lanePackNextExp (m : ℕ) : ℕ := Nat.clog 2 (992 * lanePackBigK (2 ^ m) * 2 ^ m)

lemma lanePackDPrime_eq_pow (m : ℕ) : lanePackDPrime m = 2 ^ lanePackNextExp m :=
  rfl

lemma le_lanePackNextExp (m : ℕ) : m ≤ lanePackNextExp m := by
  have h : m < lanePackNextExp m := by
    unfold lanePackNextExp
    rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
    have hK : 1 ≤ lanePackBigK (2 ^ m) := by
      rw [lanePackBigK_eq]
      have : 1 ≤ (2 ^ m) ^ 2 := Nat.one_le_pow _ _ Nat.one_le_two_pow
      omega
    have h2 : 0 < 2 ^ m := Nat.two_pow_pos m
    nlinarith
  omega

/-- Degree exponents along a block: `degExp 0 = 6` (degree `64`). -/
def degExp (j : ℕ) : ℕ := lanePackNextExp^[j] 6

lemma degExp_zero : degExp 0 = 6 :=
  rfl

lemma degExp_succ (j : ℕ) : degExp (j + 1) = lanePackNextExp (degExp j) :=
  Function.iterate_succ_apply' _ _ _

lemma six_le_degExp (j : ℕ) : 6 ≤ degExp j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [degExp_succ]; exact ih.trans (le_lanePackNextExp _)

lemma two_le_degExp (j : ℕ) : 2 ≤ degExp j :=
  (by norm_num : 2 ≤ 6).trans (six_le_degExp j)

/-! ### Modular arithmetic of step kinds -/

lemma mod_succ_of_lt {b k : ℕ} (h : k % b + 1 < b) : (k + 1) % b = k % b + 1 := by
  conv_lhs => rw [← Nat.div_add_mod k b, add_assoc, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt h

lemma mod_succ_of_eq {b k : ℕ} (h : k % b + 1 = b) : (k + 1) % b = 0 := by
  conv_lhs => rw [← Nat.div_add_mod k b, add_assoc, h]
  rw [← Nat.mul_succ, Nat.mul_mod_right]

lemma mul_add_mod_of_lt {b i j : ℕ} (h : j < b) : (i * b + j) % b = j := by
  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

/-! ### Sequences of step constants -/

/-- `∏_{j<n} ρf (k + j)`. -/
def seqRho (ρf : ℕ → ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | k, n + 1 => ρf k * seqRho ρf (k + 1) n

/-- `∏_{j<n} κf (k + j)`. -/
def seqKappa (κf : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | k, n + 1 => κf k * seqKappa κf (k + 1) n

/-- Additive constant of steps `k, …, k + n - 1` (same recursion as `chainE`). -/
noncomputable def seqE (ρf cf : ℕ → ℝ) (κf : ℕ → ℕ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | k, n + 1 => seqRho ρf (k + 1) n * cf k + seqE ρf cf κf (k + 1) n / (κf k : ℝ) ^ 2

lemma seqRho_nonneg (ρf : ℕ → ℝ) (hρ : ∀ k, 0 ≤ ρf k) : ∀ k n, 0 ≤ seqRho ρf k n
  | _, 0 => zero_le_one
  | k, n + 1 => mul_nonneg (hρ k) (seqRho_nonneg ρf hρ (k + 1) n)

lemma one_le_seqKappa (κf : ℕ → ℕ) (hκ : ∀ k, 1 ≤ κf k) : ∀ k n, 1 ≤ seqKappa κf k n
  | _, 0 => le_rfl
  | k, n + 1 => Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (Nat.one_le_iff_ne_zero.mp (hκ k)) (Nat.one_le_iff_ne_zero.mp
        (one_le_seqKappa κf hκ (k + 1) n)))

lemma seqE_nonneg (ρf cf : ℕ → ℝ) (κf : ℕ → ℕ) (hρ : ∀ k, 0 ≤ ρf k) (hc : ∀ k, 0 ≤ cf k) :
    ∀ k n, 0 ≤ seqE ρf cf κf k n
  | _, 0 => le_rfl
  | k, n + 1 => add_nonneg (mul_nonneg (seqRho_nonneg ρf hρ _ _) (hc k))
      (div_nonneg (seqE_nonneg ρf cf κf hρ hc (k + 1) n) (sq_nonneg _))

lemma seqKappa_eq_prod (κf : ℕ → ℕ) : ∀ n k, seqKappa κf k n = ∏ j ∈ Finset.range n, κf (k + j)
  | 0, _ => rfl
  | n + 1, k => by
    change κf k * seqKappa κf (k + 1) n = _
    rw [seqKappa_eq_prod κf n (k + 1), Finset.prod_range_succ', Nat.add_zero, mul_comm]
    exact congrArg (· * κf k) (Finset.prod_congr rfl fun j _ => by
      rw [show k + 1 + j = k + (j + 1) by omega])

/-- Chain constants over a window agree with sequence constants. -/
lemma chain_consts_eq_seq {Sh : ℕ → LaneBaseGraph → Type}
    (σ : (k : ℕ) → ShapedStep (Sh k) (Sh (k + 1))) (ρf cf : ℕ → ℝ) (κf : ℕ → ℕ) :
    ∀ (n k k₀ : ℕ), (∀ j < n, (σ (k + j)).ρ = ρf (k₀ + j) ∧ (σ (k + j)).c = cf (k₀ + j) ∧
      (σ (k + j)).κ = κf (k₀ + j)) →
      chainRho σ k n = seqRho ρf k₀ n ∧ chainE σ k n = seqE ρf cf κf k₀ n ∧
        chainKappa σ k n = seqKappa κf k₀ n
  | 0, _, _, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, k, k₀, h => by
    obtain ⟨h1, h2, h3⟩ := chain_consts_eq_seq σ ρf cf κf n (k + 1) (k₀ + 1) fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show k + (j + 1) = k + 1 + j by omega, show k₀ + (j + 1) = k₀ + 1 + j by omega]
        at this
    obtain ⟨e1, e2, e3⟩ : (σ k).ρ = ρf k₀ ∧ (σ k).c = cf k₀ ∧ (σ k).κ = κf k₀ :=
      h 0 (Nat.succ_pos n)
    refine ⟨?_, ?_, ?_⟩
    · change (σ k).ρ * chainRho σ (k + 1) n = ρf k₀ * seqRho ρf (k₀ + 1) n
      rw [e1, h1]
    · change chainRho σ (k + 1) n * (σ k).c + chainE σ (k + 1) n / ((σ k).κ : ℝ) ^ 2 =
        seqRho ρf (k₀ + 1) n * cf k₀ + seqE ρf cf κf (k₀ + 1) n / (κf k₀ : ℝ) ^ 2
      rw [h1, e2, h2, e3]
    · change (σ k).κ * chainKappa σ (k + 1) n = κf k₀ * seqKappa κf (k₀ + 1) n
      rw [e3, h3]

/-! ### Composition of shaped steps -/

/-- Composition of two shaped steps (outer indices are pairs): `ρ = ρ₂ ρ₁`,
`c = ρ₂ c₁ + c₂ / κ₁²`, `κ = κ₁ κ₂`. -/
noncomputable def ShapedStep.comp {A B C : LaneBaseGraph → Type} (τ₁ : ShapedStep A B)
    (τ₂ : ShapedStep B C) (hρ₂ : 0 ≤ τ₂.ρ) (hκ₁ : 1 ≤ τ₁.κ) : ShapedStep A C where
  step G hG S :=
    { Idx := Σ ι₁ : (τ₁.step G hG S).Idx,
        (τ₂.step ((τ₁.step G hG S).graph ι₁) (τ₁.next G hG S ι₁)
          ((τ₁.step G hG S).state ι₁)).Idx
      graph := fun ι => (τ₂.step _ (τ₁.next G hG S ι.1) _).graph ι.2
      state := fun ι => (τ₂.step _ (τ₁.next G hG S ι.1) _).state ι.2
      exact := by
        rw [(τ₁.step G hG S).exact, Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun ι₁ _ => (τ₂.step _ _ _).exact }
  next G hG S ι := τ₂.next _ _ _ ι.2
  ρ := τ₂.ρ * τ₁.ρ
  c := τ₂.ρ * τ₁.c + τ₂.c / (τ₁.κ : ℝ) ^ 2
  κ := τ₁.κ * τ₂.κ
  energy G hG S ι := by
    have h₂ := τ₂.energy _ (τ₁.next G hG S ι.1) ((τ₁.step G hG S).state ι.1) ι.2
    have h₁ := τ₁.energy G hG S ι.1
    have hp := τ₁.pos G hG S ι.1
    have hκpos : (0 : ℝ) < τ₁.κ := by exact_mod_cast hκ₁
    have hP : (((τ₁.step G hG S).graph ι.1).numPos : ℝ) = (G.numPos : ℝ) / τ₁.κ := by
      rw [eq_div_iff hκpos.ne', ← hp]
      push_cast
      ring
    rw [hP] at h₂
    have h3 := mul_le_mul_of_nonneg_left h₁ hρ₂
    calc _ ≤ τ₂.ρ * ((τ₁.step G hG S).state ι.1).Lc +
          τ₂.c * ((G.numPos : ℝ) / τ₁.κ) ^ 2 := h₂
      _ ≤ τ₂.ρ * (τ₁.ρ * S.Lc + τ₁.c * (G.numPos : ℝ) ^ 2) +
          τ₂.c * ((G.numPos : ℝ) / τ₁.κ) ^ 2 := by linarith
      _ = (τ₂.ρ * τ₁.ρ) * S.Lc +
          (τ₂.ρ * τ₁.c + τ₂.c / (τ₁.κ : ℝ) ^ 2) * (G.numPos : ℝ) ^ 2 := by
        rw [div_pow]
        ring
  pos G hG S ι := by
    have h₂ := τ₂.pos _ (τ₁.next G hG S ι.1) ((τ₁.step G hG S).state ι.1) ι.2
    have h₁ := τ₁.pos G hG S ι.1
    change ((τ₂.step _ _ _).graph ι.2).numPos * (τ₁.κ * τ₂.κ) = G.numPos
    rw [← h₁, ← h₂]
    ring

/-! ### Degree raising by arc multiplication -/

section Raise

variable (G : LaneBaseGraph) (r : ℕ)

/-- Base arcs of the `r`-fold arc multiplication: base arc and part index. -/
abbrev RaiseArc : Type := G.BaseArc × Fin r

lemma card_raise_src (v : G.X) :
    Fintype.card {a : RaiseArc G r // a.1.1 = v} = G.d * r := by
  rw [Fintype.card_congr (β := Fin G.d × Fin r)
    { toFun := fun a => (a.1.1.2, a.1.2)
      invFun := fun p => ⟨((v, p.1), p.2), rfl⟩
      left_inv := fun a => by
        rcases a with ⟨⟨⟨x, h⟩, j⟩, hx⟩
        change x = v at hx
        subst hx
        rfl
      right_inv := fun _ => rfl },
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

lemma card_raise_dst (v : G.X) :
    Fintype.card {a : RaiseArc G r // G.dst a.1 = v} = G.d * r := by
  rw [Fintype.card_congr (β := Fin G.d × Fin r)
    { toFun := fun a => (G.inSlot a.1.1, a.1.2)
      invFun := fun p => ⟨(G.inBase v p.1, p.2), G.dst_inBase v p.1⟩
      left_inv := fun a => by
        rcases a with ⟨⟨b, j⟩, hb⟩
        change G.dst b = v at hb
        subst hb
        exact Subtype.ext (Prod.ext (G.inBase_dst b) rfl)
      right_inv := fun p => Prod.ext (G.inSlot_inBase v p.1) rfl },
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The lane base graph with every base arc replaced by `r` parallel copies (degree `d r`). -/
noncomputable def raiseGraph : LaneBaseGraph :=
  LaneBaseGraph.ofArcs (fun a : RaiseArc G r => a.1.1) (fun a => G.dst a.1) (G.d * r) G.L
    (fun a => G.displ a.1) (card_raise_src G r) (card_raise_dst G r) (fun a => G.loopless a.1)

/-- Actual arcs of the raised graph ↔ (base arc, part) × lanes. -/
noncomputable def raiseArcEquiv : RaiseArc G r × G.Lane ≃ (raiseGraph G r).Arc :=
  ofArcsArcEquiv (fun a : RaiseArc G r => a.1.1) (fun a => G.dst a.1) (G.d * r) G.L
    (fun a => G.displ a.1) (card_raise_src G r) (card_raise_dst G r) (fun a => G.loopless a.1)

lemma raise_arcDst (x : RaiseArc G r × G.Lane) :
    (raiseGraph G r).arcDst (raiseArcEquiv G r x) = (G.dst x.1.1, x.2 + G.displ x.1.1) :=
  ofArcs_arcDst _ _ _ _ _ _ _ _ x.1 x.2

/-- Old arc of a multiplied arc. -/
noncomputable def raiseOld (f : (raiseGraph G r).Arc) : G.Arc :=
  (((raiseArcEquiv G r).symm f).1.1, ((raiseArcEquiv G r).symm f).2)

/-- Width of a multiplied arc: nearly equal split of the old width into `r` parts. -/
noncomputable def raiseWidth (S : LaneState G) (f : (raiseGraph G r).Arc) : ℕ :=
  Compression.nearlyEqualSplit (S.b (raiseOld G r f)) r ((raiseArcEquiv G r).symm f).1.2

lemma sum_fiber_raise (S : LaneState G) (hr : 1 ≤ r) (c : G.Arc) :
    S.toFG.b c = ∑ f : {f : (raiseGraph G r).Arc // raiseOld G r f = c},
      raiseWidth G r S f.1 := by
  let φ : Fin r → {f : (raiseGraph G r).Arc // raiseOld G r f = c} := fun j =>
    ⟨raiseArcEquiv G r ((c.1, j), c.2), by
      unfold raiseOld
      rw [Equiv.symm_apply_apply]⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro j j' h
      have h1 := (raiseArcEquiv G r).injective (congrArg Subtype.val h)
      simpa using h1
    · rintro ⟨f, hf⟩
      refine ⟨((raiseArcEquiv G r).symm f).1.2, Subtype.ext ?_⟩
      change raiseArcEquiv G r ((c.1, ((raiseArcEquiv G r).symm f).1.2), c.2) = f
      rw [← hf]
      exact (raiseArcEquiv G r).apply_symm_apply f
  rw [← hφ.sum_comp]
  change S.b c = ∑ j : Fin r, Compression.nearlyEqualSplit
    (S.b (raiseOld G r (raiseArcEquiv G r ((c.1, j), c.2)))) r
      ((raiseArcEquiv G r).symm (raiseArcEquiv G r ((c.1, j), c.2))).1.2
  simp only [raiseOld, Equiv.symm_apply_apply]
  exact ((nearly_equal_split_energy _ _ hr).1).symm

/-- Refined factor graph of the raised graph. -/
noncomputable def raiseFG (S : LaneState G) (hr : 1 ≤ r) : FGState :=
  S.toFG.refineSplit (raiseOld G r) (raiseWidth G r S) (sum_fiber_raise G r S hr)

lemma raise_src (S : LaneState G) (hr : 1 ≤ r) (f : (raiseGraph G r).Arc) :
    (raiseGraph G r).arcSrc f = (raiseFG G r S hr).src f := by
  obtain ⟨x, rfl⟩ := (raiseArcEquiv G r).surjective f
  exact (congrArg (fun y : RaiseArc G r × G.Lane => G.arcSrc (y.1.1, y.2))
    ((raiseArcEquiv G r).symm_apply_apply x)).symm

lemma raise_dst (S : LaneState G) (hr : 1 ≤ r) (f : (raiseGraph G r).Arc) :
    (raiseGraph G r).arcDst f = (raiseFG G r S hr).dst f := by
  obtain ⟨x, rfl⟩ := (raiseArcEquiv G r).surjective f
  rw [raise_arcDst]
  exact (congrArg (fun y : RaiseArc G r × G.Lane => G.arcDst (y.1.1, y.2))
    ((raiseArcEquiv G r).symm_apply_apply x)).symm

/-- Lane state on the raised graph (same closed value). -/
noncomputable def raiseLane (S : LaneState G) (hr : 1 ≤ r) : LaneState (raiseGraph G r) :=
  (raiseFG G r S hr).toLane (raiseGraph G r) (Equiv.refl _) (Equiv.refl _)
    (raise_src G r S hr) (raise_dst G r S hr)

theorem closedValue_raiseLane (S : LaneState G) (hr : 1 ≤ r) :
    (raiseLane G r S hr).closedValue = S.closedValue :=
  ((raiseFG G r S hr).closedValue_toLane _ _ _ _ _).trans
    ((S.toFG.closedValue_refineSplit _ _ _).trans S.closedValue_toFG)

lemma sum_sq_raiseLane (S : LaneState G) (hr : 1 ≤ r) :
    ∑ f, ((raiseLane G r S hr).b f : ℝ) ^ 2 =
      ∑ f : G.Arc, ∑ j : Fin r, ((Compression.nearlyEqualSplit (S.b f) r j : ℕ) : ℝ) ^ 2 := by
  rw [← (raiseArcEquiv G r).sum_comp]
  have h1 : ∀ x : RaiseArc G r × G.Lane, ((raiseLane G r S hr).b (raiseArcEquiv G r x) : ℝ) ^ 2 =
      ((Compression.nearlyEqualSplit (S.b (x.1.1, x.2)) r x.1.2 : ℕ) : ℝ) ^ 2 := fun x => by
    change ((Compression.nearlyEqualSplit (S.b (raiseOld G r (raiseArcEquiv G r x))) r
      ((raiseArcEquiv G r).symm (raiseArcEquiv G r x)).1.2 : ℕ) : ℝ) ^ 2 = _
    simp only [raiseOld, Equiv.symm_apply_apply]
  simp only [h1]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x : RaiseArc G r × G.Lane => ((x.1.1, x.2), x.1.2)
      invFun := fun y => ((y.1.1, y.2), y.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Arc multiplication costs `Lc' ≤ Lc + (d r)² P² / 4`. -/
theorem Lc_raiseLane_le (S : LaneState G) (hr : 1 ≤ r) :
    (raiseLane G r S hr).Lc ≤ S.Lc + ((G.d * r : ℕ) : ℝ) ^ 2 / 4 * (G.numPos : ℝ) ^ 2 := by
  have hR : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : (raiseLane G r S hr).Lc =
      (∑ f : G.Arc, ∑ j : Fin r, ((Compression.nearlyEqualSplit (S.b f) r j : ℕ) : ℝ) ^ 2) *
        ((G.numPos * (G.d * r) : ℕ) : ℝ) := by
    unfold LaneState.Lc
    rw [← Finset.sum_mul, sum_sq_raiseLane]
    rfl
  have h2 : S.Lc = (∑ f : G.Arc, ((S.b f : ℝ)) ^ 2) * ((G.numPos * G.d : ℕ) : ℝ) := by
    unfold LaneState.Lc
    rw [Finset.sum_mul]
  have hsum : (∑ f : G.Arc, ∑ j : Fin r,
      ((Compression.nearlyEqualSplit (S.b f) r j : ℕ) : ℝ) ^ 2) ≤
        ∑ f : G.Arc, (((S.b f : ℝ)) ^ 2 / r + r / 4) :=
    Finset.sum_le_sum fun f _ => (nearly_equal_split_energy (S.b f) r hr).2
  have key : (∑ f : G.Arc, (((S.b f : ℝ)) ^ 2 / r + r / 4)) *
      ((G.numPos * (G.d * r) : ℕ) : ℝ) =
      (∑ f : G.Arc, ((S.b f : ℝ)) ^ 2) * ((G.numPos * G.d : ℕ) : ℝ) +
        ((G.d * r : ℕ) : ℝ) ^ 2 / 4 * (G.numPos : ℝ) ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      G.card_arc, nsmul_eq_mul]
    push_cast
    field_simp
  rw [h1, h2, ← key]
  exact mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _)

end Raise

/-- Degree raising `2^m ↦ 2^n` (`m ≤ n`) by `2^(n-m)`-fold arc multiplication:
`ρ = 1`, `c = (2^n)²/4`, `κ = 1`. -/
noncomputable def raiseShapedStep (m n L : ℕ) (hmn : m ≤ n) :
    PShapedStep (fun G => G.d = 2 ^ m ∧ G.L = L) (fun G => G.d = 2 ^ n ∧ G.L = L) where
  step G _ S :=
    { Idx := Unit
      graph := fun _ => raiseGraph G (2 ^ (n - m))
      state := fun _ => raiseLane G (2 ^ (n - m)) S Nat.one_le_two_pow
      exact := (closedValue_raiseLane G _ S _).symm.trans
        (Fintype.sum_unique (fun _ : Unit =>
          (raiseLane G (2 ^ (n - m)) S Nat.one_le_two_pow).closedValue)).symm }
  next G hG _ _ := ⟨⟨by
      change G.d * 2 ^ (n - m) = 2 ^ n
      rw [hG.down.1, ← pow_add, Nat.add_sub_cancel' hmn], hG.down.2⟩⟩
  ρ := 1
  c := (2 ^ n : ℝ) ^ 2 / 4
  κ := 1
  energy G hG S _ := by
    have h := Lc_raiseLane_le G (2 ^ (n - m)) S Nat.one_le_two_pow
    have hd : ((G.d * 2 ^ (n - m) : ℕ) : ℝ) = 2 ^ n := by
      rw [hG.down.1, ← pow_add, Nat.add_sub_cancel' hmn]
      push_cast
      ring
    rw [hd] at h
    change _ ≤ 1 * S.Lc + (2 ^ n : ℝ) ^ 2 / 4 * (G.numPos : ℝ) ^ 2
    linarith
  pos _ _ _ _ := mul_one _

/-! ### The chain -/

section Chain

variable (s₀ kD t Lfin : ℕ)

/-- Lane bits consumed by step `k` (kind `k % (s₀+1)`): `lanePackBits` for packing, `kD` for the
raised restoration. -/
def chainCons (k : ℕ) : ℕ :=
  if k % (s₀ + 1) < s₀ then lanePackBits (degExp (k % (s₀ + 1))) else kD

/-- Shape of the graph before step `k`. -/
def chainShp (k : ℕ) (G : LaneBaseGraph) : Prop :=
  G.d = 2 ^ degExp (k % (s₀ + 1)) ∧ G.L = Lfin + laneRem (chainCons s₀ kD) (t * (s₀ + 1)) k

variable {C₀ : ℝ}
  (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
  (Dg : Deg4Graph (2 ^ kD)) {H' C₀' : ℝ} (hH' : 0 ≤ H')
  (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat kD)).I → ℕ) →
    OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat kD)) a H' C₀')

/-- Raise to degree `2^kD` and restore to degree `64` (`compression.md §7`). -/
noncomputable def raiseRestStep (hkD : degExp s₀ ≤ kD) (L'' : ℕ) :
    PShapedStep (fun G => G.d = 2 ^ degExp s₀ ∧ G.L = kD + L'')
      (fun G => G.d = 64 ∧ G.L = L'') :=
  ShapedStep.comp (raiseShapedStep (degExp s₀) kD (kD + L'') hkD)
    (restShapedStep kD L'' (le_trans (two_le_degExp s₀) hkD) Dg Rz)
    (by change 0 ≤ 64 * (1 + 2 * H' / 2 ^ kD); positivity) le_rfl

/-- Step `k < t (s₀+1)`: packing at degree `2 ^ degExp (k % b)`, or raise + restoration. -/
noncomputable def chainTau (hkD : degExp s₀ ≤ kD) (k : ℕ) (h : k < t * (s₀ + 1)) :
    PShapedStep (chainShp s₀ kD t Lfin k) (chainShp s₀ kD t Lfin (k + 1)) :=
  if hk : k % (s₀ + 1) < s₀ then
    (packShapedStep (degExp (k % (s₀ + 1)))
      (Lfin + laneRem (chainCons s₀ kD) (t * (s₀ + 1)) (k + 1)) R_fn).weaken
      (fun G hG => ⟨hG.1, by
        rw [hG.2, laneRem_succ _ h]
        unfold chainCons
        rw [if_pos hk]
        omega⟩)
      (fun G hG => ⟨by
        rw [hG.1, lanePackDPrime_eq_pow, ← degExp_succ, mod_succ_of_lt (by omega)], hG.2⟩)
  else
    (raiseRestStep s₀ kD Dg hH' Rz hkD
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

/-- The lane `t`-block chain (identity steps after `t (s₀+1)` steps). -/
noncomputable def laneChain (hkD : degExp s₀ ≤ kD) (k : ℕ) :
    PShapedStep (truncShape (chainShp s₀ kD t Lfin) (t * (s₀ + 1)) k)
      (truncShape (chainShp s₀ kD t Lfin) (t * (s₀ + 1)) (k + 1)) :=
  truncChain (chainTau s₀ kD t Lfin R_fn Dg hH' Rz hkD) k

/-- Energy factor of a step of kind `j`. -/
noncomputable def chainRhoF (H' : ℝ) (j : ℕ) : ℝ :=
  if j < s₀ then 126 / 127 else 64 * (1 + 2 * H' / 2 ^ kD) * 1

/-- Additive energy constant of a step of kind `j`. -/
noncomputable def chainCF (C₀ C₀' H' : ℝ) (j : ℕ) : ℝ :=
  if j < s₀ then lanePackErr (degExp j) C₀
  else 64 * (1 + 2 * H' / 2 ^ kD) * ((2 ^ kD : ℝ) ^ 2 / 4) +
    128 * C₀' / 2 ^ kD / ((1 : ℕ) : ℝ) ^ 2

/-- Position divisor of a step of kind `j`. -/
def chainKappaF (j : ℕ) : ℕ :=
  if j < s₀ then lanePackBigK (2 ^ degExp j) else 1 * 1

lemma chainTau_consts (hkD : degExp s₀ ≤ kD) (k : ℕ) (h : k < t * (s₀ + 1)) :
    (chainTau s₀ kD t Lfin R_fn Dg hH' Rz hkD k h).ρ = chainRhoF s₀ kD H' (k % (s₀ + 1)) ∧
      (chainTau s₀ kD t Lfin R_fn Dg hH' Rz hkD k h).c =
        chainCF s₀ kD C₀ C₀' H' (k % (s₀ + 1)) ∧
      (chainTau s₀ kD t Lfin R_fn Dg hH' Rz hkD k h).κ = chainKappaF s₀ (k % (s₀ + 1)) := by
  unfold chainTau chainRhoF chainCF chainKappaF
  by_cases hk : k % (s₀ + 1) < s₀
  · rw [dif_pos hk, if_pos hk, if_pos hk, if_pos hk]
    exact ⟨rfl, rfl, rfl⟩
  · rw [dif_neg hk, if_neg hk, if_neg hk, if_neg hk]
    exact ⟨rfl, rfl, rfl⟩

lemma laneChain_consts (hkD : degExp s₀ ≤ kD) (k : ℕ) (h : k < t * (s₀ + 1)) :
    (laneChain s₀ kD t Lfin R_fn Dg hH' Rz hkD k).ρ = chainRhoF s₀ kD H' (k % (s₀ + 1)) ∧
      (laneChain s₀ kD t Lfin R_fn Dg hH' Rz hkD k).c =
        chainCF s₀ kD C₀ C₀' H' (k % (s₀ + 1)) ∧
      (laneChain s₀ kD t Lfin R_fn Dg hH' Rz hkD k).κ = chainKappaF s₀ (k % (s₀ + 1)) := by
  obtain ⟨h1, h2, h3⟩ := truncChain_of_lt (chainTau s₀ kD t Lfin R_fn Dg hH' Rz hkD) h
  obtain ⟨e1, e2, e3⟩ := chainTau_consts s₀ kD t Lfin R_fn Dg hH' Rz hkD k h
  exact ⟨h1.trans e1, h2.trans e2, h3.trans e3⟩

/-- Block constants are those of block `0`, given by the kind sequences. -/
lemma laneChain_block_consts (hkD : degExp s₀ ≤ kD) (i : ℕ) (hi : i < t) :
    chainRho (laneChain s₀ kD t Lfin R_fn Dg hH' Rz hkD) (i * (s₀ + 1)) (s₀ + 1) =
        seqRho (chainRhoF s₀ kD H') 0 (s₀ + 1) ∧
      chainE (laneChain s₀ kD t Lfin R_fn Dg hH' Rz hkD) (i * (s₀ + 1)) (s₀ + 1) =
        seqE (chainRhoF s₀ kD H') (chainCF s₀ kD C₀ C₀' H') (chainKappaF s₀) 0 (s₀ + 1) ∧
      chainKappa (laneChain s₀ kD t Lfin R_fn Dg hH' Rz hkD) (i * (s₀ + 1)) (s₀ + 1) =
        seqKappa (chainKappaF s₀) 0 (s₀ + 1) := by
  refine chain_consts_eq_seq _ _ _ _ (s₀ + 1) (i * (s₀ + 1)) 0 fun j hj => ?_
  have hlt : i * (s₀ + 1) + j < t * (s₀ + 1) := by
    have : (i + 1) * (s₀ + 1) ≤ t * (s₀ + 1) := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at this
    omega
  rw [Nat.zero_add]
  have hmod := mul_add_mod_of_lt (i := i) hj
  obtain ⟨h1, h2, h3⟩ := laneChain_consts s₀ kD t Lfin R_fn Dg hH' Rz hkD _ hlt
  rw [hmod] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- `blockRho = (126/127)^s₀ · 64 (1 + 2H'/D)` with `D = 2^kD`. -/
lemma blockRho_eq :
    seqRho (chainRhoF s₀ kD H') 0 (s₀ + 1) =
      (126 / 127 : ℝ) ^ s₀ * (64 * (1 + 2 * H' / 2 ^ kD)) := by
  have key : ∀ d ≤ s₀, seqRho (chainRhoF s₀ kD H') (s₀ - d) (d + 1) =
      (126 / 127 : ℝ) ^ d * (64 * (1 + 2 * H' / 2 ^ kD)) := by
    intro d
    induction d with
    | zero =>
      intro _
      change chainRhoF s₀ kD H' (s₀ - 0) * 1 = _
      unfold chainRhoF
      rw [if_neg (by omega)]
      ring
    | succ d ih =>
      intro hd
      change chainRhoF s₀ kD H' (s₀ - (d + 1)) *
        seqRho (chainRhoF s₀ kD H') (s₀ - (d + 1) + 1) (d + 1) = _
      rw [show s₀ - (d + 1) + 1 = s₀ - d by omega, ih (by omega)]
      unfold chainRhoF
      rw [if_pos (by omega)]
      ring
  have h := key s₀ le_rfl
  rwa [Nat.sub_self] at h

lemma one_le_chainKappaF (k : ℕ) : 1 ≤ chainKappaF s₀ k := by
  unfold chainKappaF
  split_ifs
  · rw [lanePackBigK_eq]
    have : 1 ≤ (2 ^ degExp k) ^ 2 := Nat.one_le_pow _ _ Nat.one_le_two_pow
    omega
  · exact le_rfl

lemma two_lt_blockKappa (hs₀ : 1 ≤ s₀) : 2 < seqKappa (chainKappaF s₀) 0 (s₀ + 1) := by
  have h1 : 1 ≤ seqKappa (chainKappaF s₀) 1 s₀ :=
    one_le_seqKappa _ (one_le_chainKappaF s₀) 1 s₀
  have h0 : chainKappaF s₀ 0 = lanePackBigK (2 ^ 6) := by
    unfold chainKappaF
    rw [if_pos (by omega), degExp_zero]
  change 2 < chainKappaF s₀ 0 * seqKappa (chainKappaF s₀) 1 s₀
  rw [h0, lanePackBigK_eq]
  nlinarith

/-- `κblk = ∏_{j<s₀} K(2^{degExp j})`. -/
lemma blockKappa_eq :
    seqKappa (chainKappaF s₀) 0 (s₀ + 1) =
      ∏ j ∈ Finset.range s₀, lanePackBigK (2 ^ degExp j) := by
  rw [seqKappa_eq_prod, Finset.prod_range_succ]
  have hlast : chainKappaF s₀ (0 + s₀) = 1 := by
    unfold chainKappaF
    rw [Nat.zero_add, if_neg (lt_irrefl s₀)]
  rw [hlast, mul_one]
  refine Finset.prod_congr rfl fun j hj => ?_
  unfold chainKappaF
  rw [Nat.zero_add, if_pos (Finset.mem_range.mp hj)]

lemma chainRhoF_nonneg (hH' : 0 ≤ H') (j : ℕ) : 0 ≤ chainRhoF s₀ kD H' j := by
  unfold chainRhoF
  split_ifs
  · norm_num
  · positivity

lemma laneChain_rho_nonneg (hkD : degExp s₀ ≤ kD) (k : ℕ) :
    0 ≤ (laneChain s₀ kD t Lfin R_fn Dg hH' Rz hkD k).ρ := by
  by_cases h : k < t * (s₀ + 1)
  · rw [(laneChain_consts s₀ kD t Lfin R_fn Dg hH' Rz hkD k h).1]
    exact chainRhoF_nonneg s₀ kD hH' _
  · exact le_of_le_of_eq (by norm_num : (0 : ℝ) ≤ 1)
      (truncChain_of_ge (chainTau s₀ kD t Lfin R_fn Dg hH' Rz hkD) (k := k) (by omega)).1.symm

lemma laneChain_kappa_pos (hkD : degExp s₀ ≤ kD) (k : ℕ) :
    1 ≤ (laneChain s₀ kD t Lfin R_fn Dg hH' Rz hkD k).κ := by
  by_cases h : k < t * (s₀ + 1)
  · rw [(laneChain_consts s₀ kD t Lfin R_fn Dg hH' Rz hkD k h).2.2]
    exact one_le_chainKappaF s₀ _
  · exact le_of_eq
      (truncChain_of_ge (chainTau s₀ kD t Lfin R_fn Dg hH' Rz hkD) (k := k) (by omega)).2.2.symm

lemma blockE_nonneg (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀) (hC₀' : 0 ≤ C₀') :
    0 ≤ seqE (chainRhoF s₀ kD H') (chainCF s₀ kD C₀ C₀' H') (chainKappaF s₀) 0 (s₀ + 1) := by
  refine seqE_nonneg _ _ _ (chainRhoF_nonneg s₀ kD hH') (fun j => ?_) 0 (s₀ + 1)
  unfold chainCF lanePackErr
  split_ifs
  · positivity
  · positivity

/-- Lane bits consumed by one block: `∑_{j<s₀} lanePackBits (degExp j) + kD`. -/
def blockBits : ℕ := ∑ j ∈ Finset.range s₀, lanePackBits (degExp j) + kD

lemma sum_chainCons_block :
    ∑ j ∈ Finset.range (s₀ + 1), chainCons s₀ kD j = blockBits s₀ kD := by
  rw [Finset.sum_range_succ]
  unfold blockBits
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < s₀ := Finset.mem_range.mp hj
    unfold chainCons
    rw [Nat.mod_eq_of_lt (by omega), if_pos hj']
  · unfold chainCons
    rw [Nat.mod_eq_of_lt (by omega), if_neg (lt_irrefl s₀)]

/-- All `t` blocks consume `t · blockBits s₀ kD` lane bits. -/
lemma laneRem_chainCons_zero :
    laneRem (chainCons s₀ kD) (t * (s₀ + 1)) 0 = t * blockBits s₀ kD := by
  unfold laneRem
  rw [← Finset.range_eq_Ico]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, ih, ← sum_chainCons_block s₀ kD, add_mul,
      one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < s₀ + 1 := Finset.mem_range.mp hj
    unfold chainCons
    rw [mul_add_mod_of_lt hj', Nat.mod_eq_of_lt hj']

/-- Initial shape of the lane chain: degree `64` and `Lfin + t · blockBits s₀ kD` lane bits. -/
lemma chainShp_zero_iff (G : LaneBaseGraph) :
    chainShp s₀ kD t Lfin 0 G ↔ G.d = 64 ∧ G.L = Lfin + t * blockBits s₀ kD := by
  unfold chainShp
  rw [Nat.zero_mod, degExp_zero, laneRem_chainCons_zero]
  norm_num

lemma laneChain_shape0 (G : LaneBaseGraph) (hG : chainShp s₀ kD t Lfin 0 G) :
    truncShape (chainShp s₀ kD t Lfin) (t * (s₀ + 1)) 0 G := by
  unfold truncShape
  rwa [Nat.zero_min]

/-- `compression.md §7`: exact `(18)` over all `t`-block histories. -/
theorem laneChain_closedValue_eq_sum (hkD : degExp s₀ ≤ kD) (G : LaneBaseGraph)
    (hG : chainShp s₀ kD t Lfin 0 G) (S : LaneState G) :
    S.closedValue = ∑ h : ChainHistory (laneChain s₀ kD t Lfin R_fn Dg hH' Rz hkD)
        (t * (s₀ + 1)) 0 G ⟨laneChain_shape0 s₀ kD t Lfin G hG⟩ S,
      (chainState (t * (s₀ + 1)) h).2.closedValue :=
  closedValue_eq_sum_chainHistories _ _ _ _ _ _

/-- `compression.md §7 (19)` for the lane chain. -/
theorem laneChain_totalWidth_le (hkD : degExp s₀ ≤ kD) (hs₀ : 1 ≤ s₀) (hC₀ : 0 ≤ C₀)
    (hC₀' : 0 ≤ C₀') (hρ : (126 / 127 : ℝ) ^ s₀ * (64 * (1 + 2 * H' / 2 ^ kD)) ≤ 1 / 4)
    {W₀ : ℕ} (G : LaneBaseGraph) (hG : chainShp s₀ kD t Lfin 0 G) (S : LaneState G)
    (hW : ∀ f, S.b f ≤ W₀)
    (h : ChainHistory (laneChain s₀ kD t Lfin R_fn Dg hH' Rz hkD) (t * (s₀ + 1)) 0 G
      ⟨laneChain_shape0 s₀ kD t Lfin G hG⟩ S) :
    ((chainState (t * (s₀ + 1)) h).2.totalWidth : ℝ) ≤
      (2 : ℝ)⁻¹ ^ t * G.numPos * (64 * W₀ + Real.sqrt (4 *
        seqE (chainRhoF s₀ kD H') (chainCF s₀ kD C₀ C₀' H') (chainKappaF s₀) 0 (s₀ + 1) /
          (1 - 4 / (seqKappa (chainKappaF s₀) 0 (s₀ + 1) : ℝ) ^ 2))) := by
  have hd : (G.d : ℝ) = 64 := by
    rw [hG.1, Nat.zero_mod, degExp_zero]
    norm_num
  have hinit : S.Lc ≤ ((G.numPos : ℝ) * 64 * W₀) ^ 2 := by
    have := S.Lc_le_of_width_le hW
    rwa [hd] at this
  exact chain_block_totalWidth_le (laneChain s₀ kD t Lfin R_fn Dg hH' Rz hkD)
    (laneChain_rho_nonneg s₀ kD t Lfin R_fn Dg hH' Rz hkD)
    (laneChain_kappa_pos s₀ kD t Lfin R_fn Dg hH' Rz hkD)
    (fun i hi => by
      rw [(laneChain_block_consts s₀ kD t Lfin R_fn Dg hH' Rz hkD i hi).1, blockRho_eq]
      exact hρ)
    (fun i hi => le_of_eq (laneChain_block_consts s₀ kD t Lfin R_fn Dg hH' Rz hkD i hi).2.1)
    (fun i hi => (laneChain_block_consts s₀ kD t Lfin R_fn Dg hH' Rz hkD i hi).2.2)
    (two_lt_blockKappa s₀ hs₀) (blockE_nonneg s₀ kD hH' hC₀ hC₀') (by norm_num)
    (Nat.cast_nonneg W₀) G _ S hinit h

end Chain

/-! ### Choosing the parameters -/

/-- Choice of `s₀`: for any `Γ ≥ 0` some `s₀ ≥ 1` has `(126/127)^s₀ · 64 (1 + Γ) ≤ 1/4`. -/
theorem exists_s₀ (Γ : ℝ) (hΓ : 0 ≤ Γ) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ (126 / 127 : ℝ) ^ s₀ * (64 * (1 + Γ)) ≤ 1 / 4 := by
  have hpos : (0 : ℝ) < 1 / (4 * (64 * (1 + Γ))) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (126 / 127 : ℝ) < 1)
  refine ⟨max n 1, le_max_right _ _, ?_⟩
  have h1 : (126 / 127 : ℝ) ^ max n 1 ≤ (126 / 127 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
  have h2 : (0 : ℝ) < 64 * (1 + Γ) := by positivity
  have h3 : (126 / 127 : ℝ) ^ max n 1 * (64 * (1 + Γ)) <
      1 / (4 * (64 * (1 + Γ))) * (64 * (1 + Γ)) :=
    mul_lt_mul_of_pos_right (h1.trans_lt hn) h2
  have h4 : 1 / (4 * (64 * (1 + Γ))) * (64 * (1 + Γ)) = 1 / 4 := by
    field_simp
  linarith

/-- With `H' = Γ D / 2` (`deg4_matrix_realization_eq17`), the restoration factor is
`64 (1 + Γ)`. -/
lemma rest_rho_of_gamma (Γ : ℝ) (n : ℕ) :
    64 * (1 + 2 * (Γ * ((2 ^ n : ℕ) : ℝ) / 2) / 2 ^ n) = 64 * (1 + Γ) := by
  have h : (0 : ℝ) < 2 ^ n := by positivity
  push_cast
  field_simp

/-- Parameters of the lane block compression (`compression.md §7`): `s₀ ≥ 1` packing steps per
block with six-site realizations `R_fn`, a degree-4 graph `Dg` of order `D = 2^kD ≥ d_{s₀}` with
realizations `Rz` at `H'`, and the block contraction `(126/127)^s₀ · 64 (1 + 2H'/D) ≤ 1/4`. -/
structure LaneBlockParams where
  s₀ : ℕ
  kD : ℕ
  C₀ : ℝ
  R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀
  Dg : Deg4Graph (2 ^ kD)
  H' : ℝ
  C₀' : ℝ
  Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat kD)).I → ℕ) →
    OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat kD)) a H' C₀'
  hs₀ : 1 ≤ s₀
  hkD : degExp s₀ ≤ kD
  hH' : 0 ≤ H'
  hC₀ : 0 ≤ C₀
  hC₀' : 0 ≤ C₀'
  hρ : (126 / 127 : ℝ) ^ s₀ * (64 * (1 + 2 * H' / 2 ^ kD)) ≤ 1 / 4

/-- `compression.md §§2, 7`: lane block parameters exist under the geometric assumptions (six-site
`(16)` geometry, a comparison family of degree-4 graphs, and `(17)` geometry for their matrix
networks). -/
theorem exists_laneBlockParams (hsix : WireGeometryAssumptions six_site_net)
    (hcf : ComparisonFamily)
    (hdeg4 : ∀ (D : ℕ) (Dg : Deg4Graph D) (hD : 0 < D),
      WireGeometryAssumptions (deg4_matrix_net Dg hD)) :
    Nonempty LaneBlockParams := by
  obtain ⟨C₀, hC₀, _, hR⟩ := six_site_circuit_realization_eq16 hsix
  obtain ⟨Γ, hΓ, hfam⟩ := hcf
  obtain ⟨s₀, hs₀, hρ⟩ := exists_s₀ Γ hΓ.le
  obtain ⟨kD, hkD, Dg, hcomp⟩ := hfam (2 ^ degExp s₀)
  obtain ⟨C₀', hC₀', _, hRz⟩ :=
    deg4_matrix_circuit_realization_eq17 Dg (two_pow_pos_nat kD) hΓ hcomp (hdeg4 _ Dg _)
  refine ⟨⟨s₀, kD, C₀, fun a => (Classical.choice (hR a)).toOuterWireRealization, Dg,
    Γ * ((2 ^ kD : ℕ) : ℝ) / 2, C₀', fun a => (Classical.choice (hRz a)).toOuterWireRealization,
    hs₀, ?_, ?_, hC₀, hC₀', ?_⟩⟩
  · exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hkD
  · positivity
  · rw [rest_rho_of_gamma]
    exact hρ

namespace LaneBlockParams

variable (B : LaneBlockParams)

/-- The degree-4 realizations as plain outer realizations. -/
def RzO (a : (deg4_matrix_net B.Dg (two_pow_pos_nat B.kD)).I → ℕ) :
    OuterWireRealization (deg4_matrix_net B.Dg (two_pow_pos_nat B.kD)) a B.H' B.C₀' :=
  B.Rz a

/-- Lane bits per block. -/
def b₀ : ℕ := blockBits B.s₀ B.kD

/-- Position divisor per block `∏_{j<s₀} K_j > 2`. -/
def κblk : ℕ := seqKappa (chainKappaF B.s₀) 0 (B.s₀ + 1)

/-- Additive energy constant per block. -/
noncomputable def Eblk : ℝ :=
  seqE (chainRhoF B.s₀ B.kD B.H') (chainCF B.s₀ B.kD B.C₀ B.C₀' B.H') (chainKappaF B.s₀) 0
    (B.s₀ + 1)

/-- The lane chain of `t` blocks over `Lfin` final lane bits. -/
noncomputable def chain (t Lfin : ℕ) (k : ℕ) :
    PShapedStep (truncShape (chainShp B.s₀ B.kD t Lfin) (t * (B.s₀ + 1)) k)
      (truncShape (chainShp B.s₀ B.kD t Lfin) (t * (B.s₀ + 1)) (k + 1)) :=
  laneChain B.s₀ B.kD t Lfin B.R_fn B.Dg B.hH' B.RzO B.hkD k

lemma two_lt_κblk : 2 < B.κblk :=
  two_lt_blockKappa B.s₀ B.hs₀

lemma κblk_eq : B.κblk = ∏ j ∈ Finset.range B.s₀, lanePackBigK (2 ^ degExp j) :=
  blockKappa_eq B.s₀

lemma Eblk_nonneg : 0 ≤ B.Eblk :=
  blockE_nonneg B.s₀ B.kD B.hH' B.hC₀ B.hC₀'

/-- Initial shape from degree `64` and `Lfin + t · b₀` lane bits. -/
lemma shape0 (t Lfin : ℕ) (G : LaneBaseGraph) (hG : G.d = 64 ∧ G.L = Lfin + t * B.b₀) :
    truncShape (chainShp B.s₀ B.kD t Lfin) (t * (B.s₀ + 1)) 0 G :=
  laneChain_shape0 B.s₀ B.kD t Lfin G ((chainShp_zero_iff B.s₀ B.kD t Lfin G).mpr hG)

/-- Exact `(18)` over all `t`-block histories. -/
theorem closedValue_eq_sum (t Lfin : ℕ) (G : LaneBaseGraph)
    (hG : G.d = 64 ∧ G.L = Lfin + t * B.b₀) (S : LaneState G) :
    S.closedValue = ∑ h : ChainHistory (B.chain t Lfin) (t * (B.s₀ + 1)) 0 G
        ⟨B.shape0 t Lfin G hG⟩ S, (chainState (t * (B.s₀ + 1)) h).2.closedValue :=
  closedValue_eq_sum_chainHistories _ _ _ _ _ _

/-- `(19)`: terminal total widths after `t` blocks. -/
theorem totalWidth_le (t Lfin : ℕ) (G : LaneBaseGraph) (hG : G.d = 64 ∧ G.L = Lfin + t * B.b₀)
    (S : LaneState G) {W₀ : ℕ} (hW : ∀ f, S.b f ≤ W₀)
    (h : ChainHistory (B.chain t Lfin) (t * (B.s₀ + 1)) 0 G ⟨B.shape0 t Lfin G hG⟩ S) :
    ((chainState (t * (B.s₀ + 1)) h).2.totalWidth : ℝ) ≤
      (2 : ℝ)⁻¹ ^ t * G.numPos *
        (64 * W₀ + Real.sqrt (4 * B.Eblk / (1 - 4 / (B.κblk : ℝ) ^ 2))) :=
  laneChain_totalWidth_le B.s₀ B.kD t Lfin B.R_fn B.Dg B.hH' B.RzO B.hkD B.hs₀ B.hC₀ B.hC₀'
    B.hρ G ((chainShp_zero_iff B.s₀ B.kD t Lfin G).mpr hG) S hW h

/-- Zero-width corollary: if the `(19)` bound is `< 1`, every terminal has width `0`. -/
theorem width_eq_zero (t Lfin : ℕ) (G : LaneBaseGraph) (hG : G.d = 64 ∧ G.L = Lfin + t * B.b₀)
    (S : LaneState G) {W₀ : ℕ} (hW : ∀ f, S.b f ≤ W₀)
    (hlt : (2 : ℝ)⁻¹ ^ t * G.numPos *
      (64 * W₀ + Real.sqrt (4 * B.Eblk / (1 - 4 / (B.κblk : ℝ) ^ 2))) < 1)
    (h : ChainHistory (B.chain t Lfin) (t * (B.s₀ + 1)) 0 G ⟨B.shape0 t Lfin G hG⟩ S) :
    ∀ f, (chainState (t * (B.s₀ + 1)) h).2.b f = 0 := by
  have hR := (B.totalWidth_le t Lfin G hG S hW h).trans_lt hlt
  have h0 : ∑ f, (chainState (t * (B.s₀ + 1)) h).2.b f = 0 :=
    Nat.lt_one_iff.mp (by exact_mod_cast hR)
  exact fun f => Finset.sum_eq_zero_iff.mp h0 f (Finset.mem_univ f)

end LaneBlockParams

end Superlinear.CompressionBridge
