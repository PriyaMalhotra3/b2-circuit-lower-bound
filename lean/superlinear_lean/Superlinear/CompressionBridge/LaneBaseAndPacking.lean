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
public import Superlinear.CompressionBridge.S1S7TensorCompression
public import Superlinear.CompressionBridge.LaneCombinatorics

/-!
# Lane Base Graphs and the Lane Packing Step (`compression.md §§3–5`)

Part A (`§3`): `LaneBaseGraph` (base vertices `X`, `d` outgoing / `d` incoming arc slots per
vertex, lane space `F₂^L`, base arcs with lane displacements), positions `X × F₂^L`, actual arcs,
integer bit widths, the uniform arc mass `p = 1 / (P d)` with `∑ p = 1`, wire energy `Lc`, the
Cauchy bound `(∑_f b_f)^2 ≤ Lc`, `LaneState` (widths + local factors) with its closed value,
and the exact `(18)` substitution relation `LaneStepResult`.

Part B (`§§4–5`, in progress): lane packing step.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Part A: `compression.md §3` lane base graphs -/

section LaneBase

/-- `compression.md §3` lane base graph. Base arc `(x, h)` leaves base vertex `x` at outgoing
slot `h : Fin d`, enters `dst (x, h)` at incoming slot `inSlot (x, h)`, and carries lane
displacement `displ (x, h) ∈ F₂^L`; it represents all actual arcs `(x, g) → (dst, g + displ)`.
Base loops are forbidden and every incoming slot is used by exactly one base arc. -/
structure LaneBaseGraph where
  X : Type
  [fintypeX : Fintype X]
  [decEqX : DecidableEq X]
  d : ℕ
  L : ℕ
  dst : X × Fin d → X
  inSlot : X × Fin d → Fin d
  displ : X × Fin d → Fin L → ZMod 2
  loopless : ∀ a : X × Fin d, dst a ≠ a.1
  inBij : Function.Bijective fun a : X × Fin d => (dst a, inSlot a)

attribute [instance] LaneBaseGraph.fintypeX LaneBaseGraph.decEqX

namespace LaneBaseGraph

variable (G : LaneBaseGraph)

/-- Lane vectors `F₂^L`. -/
abbrev Lane : Type := Fin G.L → ZMod 2

/-- Positions `(x, g)` of a lane base graph. -/
abbrev Pos : Type := G.X × G.Lane

/-- Base arcs, indexed by source vertex and outgoing slot. -/
abbrev BaseArc : Type := G.X × Fin G.d

/-- Actual arcs `((x, h), g)` from position `(x, g)` to `(dst (x, h), g + displ (x, h))`. -/
abbrev Arc : Type := G.BaseArc × G.Lane

/-- Number of positions `P = |X| * 2^L`. -/
def numPos : ℕ := Fintype.card G.X * 2 ^ G.L

/-- Base arc entering base vertex `x` at incoming slot `h`. -/
noncomputable def inBase (x : G.X) (h : Fin G.d) : G.BaseArc :=
  (Equiv.ofBijective _ G.inBij).symm (x, h)

lemma dst_inBase (x : G.X) (h : Fin G.d) : G.dst (G.inBase x h) = x := by
  have := (Equiv.ofBijective _ G.inBij).apply_symm_apply (x, h)
  exact congrArg Prod.fst this

lemma inSlot_inBase (x : G.X) (h : Fin G.d) : G.inSlot (G.inBase x h) = h := by
  have := (Equiv.ofBijective _ G.inBij).apply_symm_apply (x, h)
  exact congrArg Prod.snd this

lemma inBase_dst (a : G.BaseArc) : G.inBase (G.dst a) (G.inSlot a) = a :=
  (Equiv.ofBijective _ G.inBij).symm_apply_apply a

/-- Source position of an actual arc. -/
def arcSrc (f : G.Arc) : G.Pos := (f.1.1, f.2)

/-- Destination position of an actual arc. -/
def arcDst (f : G.Arc) : G.Pos := (G.dst f.1, f.2 + G.displ f.1)

/-- Actual arc leaving position `w` at outgoing slot `h`. -/
def outArc (w : G.Pos) (h : Fin G.d) : G.Arc := ((w.1, h), w.2)

/-- Actual arc entering position `w` at incoming slot `h`. -/
noncomputable def inArc (w : G.Pos) (h : Fin G.d) : G.Arc :=
  (G.inBase w.1 h, w.2 + G.displ (G.inBase w.1 h))

lemma arcSrc_outArc (w : G.Pos) (h : Fin G.d) : G.arcSrc (G.outArc w h) = w := rfl

lemma arcDst_inArc (w : G.Pos) (h : Fin G.d) : G.arcDst (G.inArc w h) = w := by
  have h2 : ∀ y : ZMod 2, y + y = 0 := by decide
  refine Prod.ext (G.dst_inBase w.1 h) (funext fun i => ?_)
  change w.2 i + G.displ (G.inBase w.1 h) i + G.displ (G.inBase w.1 h) i = w.2 i
  rw [add_assoc, h2, add_zero]

lemma card_arc : Fintype.card G.Arc = G.numPos * G.d := by
  simp only [Arc, BaseArc, Lane, numPos, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    ZMod.card]
  ring

end LaneBaseGraph

/-- Lane state: integer bit widths on actual arcs and one local factor per position taking one
separate argument per incident arc (`compression.md §3`). -/
structure LaneState (G : LaneBaseGraph) where
  b : G.Arc → ℕ
  F : (w : G.Pos) → ((h : Fin G.d) → Fin (b (G.outArc w h)) → ZMod 2) →
    ((h : Fin G.d) → Fin (b (G.inArc w h)) → ZMod 2) → ZMod 2

/-- Uniform arc mass `p = 1 / (P d)` of a lane base graph. -/
noncomputable def LaneBaseGraph.arcMass (G : LaneBaseGraph) : ℝ :=
  1 / ((G.numPos * G.d : ℕ) : ℝ)

namespace LaneState

variable {G : LaneBaseGraph} (S : LaneState G)

/-- Closed value: sum over labels (one shared string per actual arc) of the product of all local
factors (`compression.md §3`). -/
noncomputable def closedValue : ZMod 2 :=
  ∑ s : (f : G.Arc) → Fin (S.b f) → ZMod 2,
    ∏ w : G.Pos, S.F w (fun h => s (G.outArc w h)) (fun h => s (G.inArc w h))

/-- Wire energy `Lc = ∑_f b_f^2 / p` (`compression.md §3`). -/
noncomputable def Lc : ℝ := ∑ f : G.Arc, ((S.b f : ℝ) ^ 2) * ((G.numPos * G.d : ℕ) : ℝ)

/-- Total actual width `∑_f b_f`. -/
def totalWidth : ℕ := ∑ f : G.Arc, S.b f

lemma Lc_nonneg : 0 ≤ S.Lc :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Arc masses sum to `1` whenever there is at least one actual arc. -/
lemma sum_arcMass (hpos : 0 < G.numPos * G.d) :
    (Fintype.card G.Arc : ℝ) * (1 / ((G.numPos * G.d : ℕ) : ℝ)) = 1 := by
  rw [G.card_arc]
  have : ((G.numPos * G.d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp

/-- Cauchy bound `(∑_f b_f)^2 ≤ Lc` from `∑_f p_f = 1` (`compression.md §3`). -/
theorem totalWidth_sq_le_Lc : ((S.totalWidth : ℕ) : ℝ) ^ 2 ≤ S.Lc := by
  have hsum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G.Arc)
    (fun _ => (1 : ℝ)) (fun f => (S.b f : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    at hsum
  rw [G.card_arc] at hsum
  unfold totalWidth Lc
  rw [Nat.cast_sum, ← Finset.sum_mul, mul_comm]
  exact hsum

end LaneState

/-- Exact `(18)` substitution (`compression.md §3`): an indexed family of new lane states whose
closed values sum to the old closed value. -/
structure LaneStepResult {G : LaneBaseGraph} (S : LaneState G) where
  Idx : Type
  [fintypeIdx : Fintype Idx]
  graph : Idx → LaneBaseGraph
  state : (ι : Idx) → LaneState (graph ι)
  exact : S.closedValue = ∑ ι : Idx, (state ι).closedValue

attribute [instance] LaneStepResult.fintypeIdx

end LaneBase

/-! ### Part B0: general finite factor graphs and the exact host-merge move -/

section FactorGraph

/-- General finite factor graph (`compression.md §3` semantics): positions, arcs with endpoints,
integer bit widths, and one local factor per position taking one separate argument per incident
arc end. -/
structure FGState where
  Pos : Type
  [fintypePos : Fintype Pos]
  [decEqPos : DecidableEq Pos]
  Arc : Type
  [fintypeArc : Fintype Arc]
  [decEqArc : DecidableEq Arc]
  src : Arc → Pos
  dst : Arc → Pos
  b : Arc → ℕ
  F : (w : Pos) → ((e : {e : Arc // src e = w}) → Fin (b e.1) → ZMod 2) →
    ((e : {e : Arc // dst e = w}) → Fin (b e.1) → ZMod 2) → ZMod 2

attribute [instance] FGState.fintypePos FGState.decEqPos FGState.fintypeArc FGState.decEqArc

namespace FGState

variable (S : FGState)

/-- Closed value: sum over shared arc labels of the product of all local factors. -/
noncomputable def closedValue : ZMod 2 :=
  ∑ s : (e : S.Arc) → Fin (S.b e) → ZMod 2,
    ∏ w : S.Pos, S.F w (fun e => s e.1) (fun e => s e.1)

section HostMerge

variable {P' : Type} [Fintype P'] [DecidableEq P'] (π : S.Pos → P')

/-- Arcs internal to a host. -/
abbrev IntArc : Type := {e : S.Arc // π (S.src e) = π (S.dst e)}

/-- Arcs between distinct hosts. -/
abbrev ExtArc : Type := {e : S.Arc // ¬ π (S.src e) = π (S.dst e)}

/-- Local labels of the internal arcs hosted at `w'`. -/
abbrev HostLabels (w' : P') : Type :=
  (e : {e : S.IntArc π // π (S.src e.1) = w'}) → Fin (S.b e.1.1) → ZMod 2

/-- Argument of an old factor at `v` on an outgoing arc end, read from the host-local labels
`t` (internal arcs) or the external label `x`. -/
def mergeOutArg {w' : P'} (v : {v : S.Pos // π v = w'})
    (x : (e : {e : S.ExtArc π // π (S.src e.1) = w'}) → Fin (S.b e.1.1) → ZMod 2)
    (t : S.HostLabels π w') (e : {e : S.Arc // S.src e = v.1}) : Fin (S.b e.1) → ZMod 2 :=
  if h : π (S.src e.1) = π (S.dst e.1) then
    t ⟨⟨e.1, h⟩, by rw [e.2]; exact v.2⟩
  else x ⟨⟨e.1, h⟩, by rw [e.2]; exact v.2⟩

/-- Argument of an old factor at `v` on an incoming arc end. -/
def mergeInArg {w' : P'} (v : {v : S.Pos // π v = w'})
    (y : (e : {e : S.ExtArc π // π (S.dst e.1) = w'}) → Fin (S.b e.1.1) → ZMod 2)
    (t : S.HostLabels π w') (e : {e : S.Arc // S.dst e = v.1}) : Fin (S.b e.1) → ZMod 2 :=
  if h : π (S.src e.1) = π (S.dst e.1) then
    t ⟨⟨e.1, h⟩, by rw [h, e.2]; exact v.2⟩
  else y ⟨⟨e.1, h⟩, by rw [e.2]; exact v.2⟩

/-- Host merge (`compression.md §3`, `(18)` grouping): positions are grouped along `π`; arcs
internal to a host become local sums inside the new host factor. -/
noncomputable def merge : FGState where
  Pos := P'
  Arc := S.ExtArc π
  src e := π (S.src e.1)
  dst e := π (S.dst e.1)
  b e := S.b e.1
  F w' x y := ∑ t : S.HostLabels π w',
    ∏ v : {v : S.Pos // π v = w'}, S.F v.1 (S.mergeOutArg π v x t) (S.mergeInArg π v y t)

/-- Splitting a global labelling into external labels and host-local internal labels. -/
def labelSplit :
    ((e : S.Arc) → Fin (S.b e) → ZMod 2) ≃
      ((e : S.ExtArc π) → Fin (S.b e.1) → ZMod 2) × ((w' : P') → S.HostLabels π w') where
  toFun s := (fun e => s e.1, fun _ e => s e.1.1)
  invFun p e :=
    if h : π (S.src e) = π (S.dst e) then p.2 (π (S.src e)) ⟨⟨e, h⟩, rfl⟩ else p.1 ⟨e, h⟩
  left_inv s := by
    funext e
    dsimp only
    split_ifs <;> rfl
  right_inv p := by
    refine Prod.ext (funext fun e => ?_) (funext fun w' => funext fun e => ?_)
    · dsimp only
      rw [dif_neg e.2]
    · rcases e with ⟨⟨e, he⟩, hw⟩
      subst hw
      dsimp only
      rw [dif_pos he]

omit [Fintype P'] in
private lemma merge_args_eq {w' : P'} (v : {v : S.Pos // π v = w'})
    (x : (e : S.ExtArc π) → Fin (S.b e.1) → ZMod 2) (T : (w' : P') → S.HostLabels π w') :
    (fun e : {e : S.Arc // S.src e = v.1} => (S.labelSplit π).symm (x, T) e.1) =
      S.mergeOutArg π v (fun e => x e.1) (T w') ∧
    (fun e : {e : S.Arc // S.dst e = v.1} => (S.labelSplit π).symm (x, T) e.1) =
      S.mergeInArg π v (fun e => x e.1) (T w') := by
  have hT : ∀ (e : S.IntArc π) (w₁ w₂ : P') (h₁ : π (S.src e.1) = w₁) (h₂ : π (S.src e.1) = w₂),
      T w₁ ⟨e, h₁⟩ = T w₂ ⟨e, h₂⟩ := by
    intro e w₁ w₂ h₁ h₂
    subst h₁
    subst h₂
    rfl
  constructor
  · funext e
    simp only [labelSplit, Equiv.coe_fn_symm_mk, mergeOutArg]
    split_ifs with h
    · exact hT ⟨e.1, h⟩ _ _ rfl _
    · rfl
  · funext e
    simp only [labelSplit, Equiv.coe_fn_symm_mk, mergeInArg]
    split_ifs with h
    · exact hT ⟨e.1, h⟩ _ _ rfl _
    · rfl

/-- Exactness of the host merge: grouping positions preserves the closed value. -/
theorem closedValue_merge : (S.merge π).closedValue = S.closedValue := by
  symm
  unfold closedValue
  rw [← Equiv.sum_comp (S.labelSplit π).symm (fun s : (e : S.Arc) → Fin (S.b e) → ZMod 2 =>
    ∏ w : S.Pos, S.F w (fun e => s e.1) (fun e => s e.1)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hprod : ∀ T : (w' : P') → S.HostLabels π w',
      (∏ w : S.Pos, S.F w (fun e => (S.labelSplit π).symm (x, T) e.1)
        (fun e => (S.labelSplit π).symm (x, T) e.1)) =
      ∏ w' : P', ∏ v : {v : S.Pos // π v = w'},
        S.F v.1 (S.mergeOutArg π v (fun e => x e.1) (T w'))
          (S.mergeInArg π v (fun e => x e.1) (T w')) := by
    intro T
    rw [← Equiv.prod_comp (Equiv.sigmaFiberEquiv π) (fun w : S.Pos =>
      S.F w (fun e => (S.labelSplit π).symm (x, T) e.1)
        (fun e => (S.labelSplit π).symm (x, T) e.1)), Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun w' _ => Finset.prod_congr rfl fun v _ => ?_
    obtain ⟨h1, h2⟩ := S.merge_args_eq π v x T
    exact congrArg₂ (S.F v.1) h1 h2
  refine (Finset.sum_congr rfl fun T _ => hprod T).trans ?_
  refine (Fintype.prod_sum (fun (w' : P') (t : S.HostLabels π w') =>
    ∏ v : {v : S.Pos // π v = w'},
      S.F v.1 (S.mergeOutArg π v (fun e => x e.1) t)
        (S.mergeInArg π v (fun e => x e.1) t))).symm.trans ?_
  rfl

end HostMerge

end FGState

end FactorGraph

end Superlinear.CompressionBridge
