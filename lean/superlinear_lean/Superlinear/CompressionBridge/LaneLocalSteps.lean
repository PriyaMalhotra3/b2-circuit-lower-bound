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

public import Superlinear.CompressionBridge.LaneLocalKernel
public import Superlinear.CompressionBridge.LaneBlockCompression

/-!
# Factor-Generic Lane Steps in `(18)` Local Form (`compression.md §§3, 7–8`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Lane factors and their factor-graph form -/

/-- Local factor families of lane states over `G` with widths `b`. -/
abbrev LaneFactors (G : LaneBaseGraph) (b : G.Arc → ℕ) : Type :=
  (w : G.Pos) → ((h : Fin G.d) → Fin (b (G.outArc w h)) → ZMod 2) →
    ((h : Fin G.d) → Fin (b (G.inArc w h)) → ZMod 2) → ZMod 2

/-- Factor-graph shape of a lane graph with widths `b` (`= (⟨b, F⟩ : LaneState G).toFG.shape`). -/
abbrev laneShape (G : LaneBaseGraph) (b : G.Arc → ℕ) : FGShape where
  Pos := G.Pos
  Arc := G.Arc
  src := G.arcSrc
  dst := G.arcDst
  b := b

lemma LaneState.toFG_shape {G : LaneBaseGraph} (S : LaneState G) :
    S.toFG.shape = laneShape G S.b := rfl

/-- Lane factors as factor-graph factors (arguments re-indexed by the slot bijections). -/
noncomputable def laneToFG {G : LaneBaseGraph} {b : G.Arc → ℕ} (F : LaneFactors G b) :
    (laneShape G b).Factors :=
  fun w x y => F w (fun h => x (G.outSlotEquiv w h)) (fun h => y (G.inSlotEquiv w h))

lemma LaneState.toFG_F {G : LaneBaseGraph} (S : LaneState G) : S.toFG.F = laneToFG S.F := rfl

/-- Factor-graph factors on a lane shape as lane factors. -/
noncomputable def laneOfFG {G : LaneBaseGraph} {b : G.Arc → ℕ} (F' : (laneShape G b).Factors) :
    LaneFactors G b :=
  fun w o i => F' w (fun e => labelCast b (G.outArc_eq_of_arcSrc e.2) (o e.1.1.2))
    (fun e => labelCast b (G.inArc_eq_of_arcDst e.2) (i (G.inSlot e.1.1)))

lemma laneOfFG_laneToFG {G : LaneBaseGraph} {b : G.Arc → ℕ} (F : LaneFactors G b) :
    laneOfFG (laneToFG F) = F := by
  funext w o i
  refine congrArg₂ (F w) (funext fun h => rfl) (funext fun h => ?_)
  exact labelCast_congr (fun h' => G.inArc w h') b i (G.inSlot_inBase w.1 h) _ rfl

lemma laneToFG_laneOfFG {G : LaneBaseGraph} {b : G.Arc → ℕ} (F' : (laneShape G b).Factors) :
    laneToFG (laneOfFG F') = F' := by
  funext w x y
  refine congrArg₂ (F' w) (funext fun e => ?_) (funext fun e => ?_)
  · exact labelCast_congr (fun e : {e : G.Arc // G.arcSrc e = w} => e.1) b x
      (Subtype.ext (G.outArc_eq_of_arcSrc e.2)) _ rfl
  · exact labelCast_congr (fun e : {e : G.Arc // G.arcDst e = w} => e.1) b y
      (Subtype.ext (G.inArc_eq_of_arcDst e.2)) _ rfl

lemma closedValue_eq_fg {G : LaneBaseGraph} {b : G.Arc → ℕ} (F : LaneFactors G b) :
    (⟨b, F⟩ : LaneState G).closedValue = ((laneShape G b).withF (laneToFG F)).closedValue :=
  (LaneState.closedValue_toFG _).symm

lemma closedValue_ofFG {G : LaneBaseGraph} {b : G.Arc → ℕ} (F' : (laneShape G b).Factors) :
    (⟨b, laneOfFG F'⟩ : LaneState G).closedValue = ((laneShape G b).withF F').closedValue := by
  rw [closedValue_eq_fg, laneToFG_laneOfFG]

/-- Wire energy of widths `b` (`= (⟨b, F⟩ : LaneState G).Lc` for every `F`). -/
noncomputable def widthLc (G : LaneBaseGraph) (b : G.Arc → ℕ) : ℝ :=
  ∑ f : G.Arc, ((b f : ℝ) ^ 2) * ((G.numPos * G.d : ℕ) : ℝ)

lemma LaneState.Lc_eq_widthLc {G : LaneBaseGraph} (S : LaneState G) : S.Lc = widthLc G S.b := rfl

/-! ### Width steps: data depending only on widths -/

/-- A lane step whose outer indices, graphs, widths and `(18)` local data depend only on the old
widths `b`, exact for every family of old factors `F`. -/
structure WidthStep (P Q : LaneBaseGraph → Prop) where
  Idx : ∀ G, P G → (G.Arc → ℕ) → Type
  [fintypeIdx : ∀ G hG b, Fintype (Idx G hG b)]
  graph : ∀ G (hG : P G) b, Idx G hG b → LaneBaseGraph
  b' : ∀ G (hG : P G) b (ι : Idx G hG b), (graph G hG b ι).Arc → ℕ
  loc : ∀ G (hG : P G) b (ι : Idx G hG b),
    LocalData (laneShape G b) (laneShape (graph G hG b ι) (b' G hG b ι))
  next : ∀ G (hG : P G) b (ι : Idx G hG b), Q (graph G hG b ι)
  exact : ∀ G (hG : P G) b (F : LaneFactors G b), (⟨b, F⟩ : LaneState G).closedValue =
    ∑ ι : Idx G hG b, (⟨b' G hG b ι, laneOfFG ((loc G hG b ι).apply (laneToFG F))⟩ :
      LaneState (graph G hG b ι)).closedValue
  ρ : ℝ
  c : ℝ
  κ : ℕ
  energy : ∀ G (hG : P G) b (ι : Idx G hG b),
    widthLc (graph G hG b ι) (b' G hG b ι) ≤ ρ * widthLc G b + c * (G.numPos : ℝ) ^ 2
  pos : ∀ G (hG : P G) b (ι : Idx G hG b), (graph G hG b ι).numPos * κ = G.numPos

attribute [instance] WidthStep.fintypeIdx

namespace WidthStep

variable {P Q : LaneBaseGraph → Prop}

/-- The lane step of a width step. -/
noncomputable def stepResult (τ : WidthStep P Q) (G : LaneBaseGraph) (hG : P G)
    (S : LaneState G) : LaneStepResult S where
  Idx := τ.Idx G hG S.b
  graph := τ.graph G hG S.b
  state ι := ⟨τ.b' G hG S.b ι, laneOfFG ((τ.loc G hG S.b ι).apply (laneToFG S.F))⟩
  exact := τ.exact G hG S.b S.F

/-- A width step as a Prop-shaped step (same constants). -/
noncomputable def toShapedStep (τ : WidthStep P Q) : PShapedStep P Q where
  step G hG S := τ.stepResult G hG.down S
  next G hG S ι := ⟨τ.next G hG.down S.b ι⟩
  ρ := τ.ρ
  c := τ.c
  κ := τ.κ
  energy G hG S ι := τ.energy G hG.down S.b ι
  pos G hG S ι := τ.pos G hG.down S.b ι

/-- Weaken the shapes of a width step along implications (same data and constants). -/
def weaken {P' Q' : LaneBaseGraph → Prop} (τ : WidthStep P Q) (hP : ∀ G, P' G → P G)
    (hQ : ∀ G, Q G → Q' G) : WidthStep P' Q' where
  Idx G hG b := τ.Idx G (hP G hG) b
  graph G hG b ι := τ.graph G (hP G hG) b ι
  b' G hG b ι := τ.b' G (hP G hG) b ι
  loc G hG b ι := τ.loc G (hP G hG) b ι
  next G hG b ι := hQ _ (τ.next G (hP G hG) b ι)
  exact G hG b F := τ.exact G (hP G hG) b F
  ρ := τ.ρ
  c := τ.c
  κ := τ.κ
  energy G hG b ι := τ.energy G (hP G hG) b ι
  pos G hG b ι := τ.pos G (hP G hG) b ι

end WidthStep

/-! ### Composition of width steps -/

namespace WidthStep

variable {P Q R : LaneBaseGraph → Prop}

/-- Composition of width steps (first `τ₁`, then `τ₂`): `ρ = ρ₂ ρ₁`, `c = ρ₂ c₁ + c₂ / κ₁²`,
`κ = κ₁ κ₂`. -/
noncomputable def comp (τ₁ : WidthStep P Q) (τ₂ : WidthStep Q R) (hρ₂ : 0 ≤ τ₂.ρ)
    (hκ₁ : 1 ≤ τ₁.κ) : WidthStep P R where
  Idx G hG b := Σ ι₁ : τ₁.Idx G hG b,
    τ₂.Idx (τ₁.graph G hG b ι₁) (τ₁.next G hG b ι₁) (τ₁.b' G hG b ι₁)
  graph G hG b ι := τ₂.graph _ (τ₁.next G hG b ι.1) _ ι.2
  b' G hG b ι := τ₂.b' _ (τ₁.next G hG b ι.1) _ ι.2
  loc G hG b ι := (τ₁.loc G hG b ι.1).comp (τ₂.loc _ (τ₁.next G hG b ι.1) _ ι.2)
  next G hG b ι := τ₂.next _ (τ₁.next G hG b ι.1) _ ι.2
  exact G hG b F := by
    rw [τ₁.exact G hG b F]
    refine (Finset.sum_congr rfl fun ι₁ _ => τ₂.exact _ (τ₁.next G hG b ι₁) _ _).trans ?_
    refine Eq.trans ?_ (Fintype.sum_sigma _).symm
    refine Finset.sum_congr rfl fun ι₁ _ => Finset.sum_congr rfl fun ι₂ _ => ?_
    rw [laneToFG_laneOfFG, ← LocalData.apply_comp]
  ρ := τ₂.ρ * τ₁.ρ
  c := τ₂.ρ * τ₁.c + τ₂.c / (τ₁.κ : ℝ) ^ 2
  κ := τ₁.κ * τ₂.κ
  energy G hG b ι := by
    have h1 := τ₁.energy G hG b ι.1
    have h2 := τ₂.energy _ (τ₁.next G hG b ι.1) _ ι.2
    have hp := τ₁.pos G hG b ι.1
    have hκpos : (0 : ℝ) < τ₁.κ := by exact_mod_cast hκ₁
    have hP : ((τ₁.graph G hG b ι.1).numPos : ℝ) = (G.numPos : ℝ) / τ₁.κ := by
      rw [eq_div_iff hκpos.ne', ← hp]
      push_cast
      ring
    rw [hP] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hρ₂
    calc _ ≤ τ₂.ρ * widthLc (τ₁.graph G hG b ι.1) (τ₁.b' G hG b ι.1) +
          τ₂.c * ((G.numPos : ℝ) / τ₁.κ) ^ 2 := h2
      _ ≤ τ₂.ρ * (τ₁.ρ * widthLc G b + τ₁.c * (G.numPos : ℝ) ^ 2) +
          τ₂.c * ((G.numPos : ℝ) / τ₁.κ) ^ 2 := by linarith
      _ = _ := by ring
  pos G hG b ι := by
    have h1 := τ₁.pos G hG b ι.1
    have h2 := τ₂.pos _ (τ₁.next G hG b ι.1) _ ι.2
    change (τ₂.graph _ _ _ ι.2).numPos * (τ₁.κ * τ₂.κ) = G.numPos
    rw [← h1, ← h2]
    ring

end WidthStep

/-! ### Width histories and their composite local data -/

section WidthChains

variable {Shp : ℕ → LaneBaseGraph → Prop} (τ : (k : ℕ) → WidthStep (Shp k) (Shp (k + 1)))

/-- Histories of `n` width steps started at step index `k` (independent of the factors). -/
def WHistory : (n k : ℕ) → (G : LaneBaseGraph) → Shp k G → (G.Arc → ℕ) → Type
  | 0, _, _, _, _ => Unit
  | n + 1, k, G, hG, b => Σ ι : (τ k).Idx G hG b,
      WHistory n (k + 1) ((τ k).graph G hG b ι) ((τ k).next G hG b ι) ((τ k).b' G hG b ι)

/-- Width histories form a finite type. -/
instance WHistory.instFintype : ∀ (n k : ℕ) (G : LaneBaseGraph) (hG : Shp k G) (b : G.Arc → ℕ),
    Fintype (WHistory τ n k G hG b)
  | 0, _, _, _, _ => inferInstanceAs (Fintype Unit)
  | n + 1, k, G, hG, b =>
    have := fun ι => WHistory.instFintype n (k + 1) ((τ k).graph G hG b ι)
      ((τ k).next G hG b ι) ((τ k).b' G hG b ι)
    inferInstanceAs (Fintype (Σ ι : (τ k).Idx G hG b,
      WHistory τ n (k + 1) ((τ k).graph G hG b ι) ((τ k).next G hG b ι) ((τ k).b' G hG b ι)))

/-- Terminal graph and widths of a width history. -/
def WHistory.terminal : ∀ {n k : ℕ} {G : LaneBaseGraph} {hG : Shp k G} {b : G.Arc → ℕ},
    WHistory τ n k G hG b → Σ G' : LaneBaseGraph, (G'.Arc → ℕ)
  | 0, _, G, _, b, _ => ⟨G, b⟩
  | n + 1, k, G, hG, b, h =>
    WHistory.terminal (n := n) (k := k + 1) (G := (τ k).graph G hG b h.1)
      (hG := (τ k).next G hG b h.1) (b := (τ k).b' G hG b h.1) h.2

/-- Composite `(18)` local data along a width history. -/
noncomputable def WHistory.local : ∀ {n k : ℕ} {G : LaneBaseGraph} {hG : Shp k G}
    {b : G.Arc → ℕ} (h : WHistory τ n k G hG b),
    LocalData (laneShape G b) (laneShape (h.terminal τ).1 (h.terminal τ).2)
  | 0, _, G, _, b, _ => LocalData.id (laneShape G b)
  | n + 1, k, G, hG, b, h =>
    ((τ k).loc G hG b h.1).comp (WHistory.local (n := n) (k := k + 1)
      (G := (τ k).graph G hG b h.1) (hG := (τ k).next G hG b h.1) (b := (τ k).b' G hG b h.1) h.2)

/-- `compression.md §7 (18)`: for every family of old factors `F`, the closed value is the sum
over all width histories of the closed values of the terminal factor graphs whose factors are the
composite local data applied to `F`. -/
theorem closedValue_eq_sum_wLocal : ∀ (n k : ℕ) (G : LaneBaseGraph) (hG : Shp k G)
    (b : G.Arc → ℕ) (F : LaneFactors G b),
    (⟨b, F⟩ : LaneState G).closedValue = ∑ h : WHistory τ n k G hG b,
      ((laneShape (h.terminal τ).1 (h.terminal τ).2).withF
        ((h.local τ).apply (laneToFG F))).closedValue
  | 0, _, G, _, b, F => by
    rw [closedValue_eq_fg]
    change _ = ∑ _h : Unit, ((laneShape G b).withF
      ((LocalData.id (laneShape G b)).apply (laneToFG F))).closedValue
    rw [Fintype.sum_unique, LocalData.apply_id]
  | n + 1, k, G, hG, b, F => by
    rw [(τ k).exact G hG b F]
    refine (Finset.sum_congr rfl fun ι _ => closedValue_eq_sum_wLocal n (k + 1) _
      ((τ k).next G hG b ι) _ _).trans ?_
    refine Eq.trans ?_ (Fintype.sum_sigma (fun h : (Σ ι : (τ k).Idx G hG b,
      WHistory τ n (k + 1) ((τ k).graph G hG b ι) ((τ k).next G hG b ι) ((τ k).b' G hG b ι)) =>
        ((laneShape (WHistory.terminal τ (n := n + 1) (hG := hG) h).1
          (WHistory.terminal τ (n := n + 1) (hG := hG) h).2).withF
          ((WHistory.local τ (n := n + 1) (hG := hG) h).apply (laneToFG F))).closedValue)).symm
    refine Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun h' _ => ?_
    change ((laneShape (h'.terminal τ).1 (h'.terminal τ).2).withF ((h'.local τ).apply
      (laneToFG (laneOfFG (((τ k).loc G hG b ι).apply (laneToFG F)))))).closedValue =
      ((laneShape (h'.terminal τ).1 (h'.terminal τ).2).withF ((((τ k).loc G hG b ι).comp
        (h'.local τ)).apply (laneToFG F))).closedValue
    rw [laneToFG_laneOfFG, LocalData.apply_comp]

/-- Width histories as chain histories of the associated shaped steps (for any factors). -/
noncomputable def WHistory.toChain : ∀ {n k : ℕ} {G : LaneBaseGraph} {hG : Shp k G} {b : G.Arc → ℕ}
    (F : LaneFactors G b), WHistory τ n k G hG b →
      ChainHistory (fun k => (τ k).toShapedStep) n k G ⟨hG⟩ ⟨b, F⟩
  | 0, _, _, _, _, _, _ => ()
  | n + 1, k, G, hG, b, F, h =>
    ⟨h.1, WHistory.toChain (n := n) (k := k + 1) (G := (τ k).graph G hG b h.1)
      (hG := (τ k).next G hG b h.1) (b := (τ k).b' G hG b h.1)
      (laneOfFG (((τ k).loc G hG b h.1).apply (laneToFG F))) h.2⟩

/-- The terminal of the chain history of a width history has the same graph and widths. -/
theorem WHistory.chainState_toChain : ∀ {n k : ℕ} {G : LaneBaseGraph} {hG : Shp k G}
    {b : G.Arc → ℕ} (F : LaneFactors G b) (h : WHistory τ n k G hG b),
    (chainState n (h.toChain τ F)).1 = (h.terminal τ).1 ∧
      HEq (chainState n (h.toChain τ F)).2.b (h.terminal τ).2
  | 0, _, _, _, _, _, _ => ⟨rfl, HEq.rfl⟩
  | n + 1, k, G, hG, b, F, h =>
    WHistory.chainState_toChain (n := n) (k := k + 1) (G := (τ k).graph G hG b h.1)
      (hG := (τ k).next G hG b h.1) (b := (τ k).b' G hG b h.1)
      (laneOfFG (((τ k).loc G hG b h.1).apply (laneToFG F))) h.2

end WidthChains

/-! ### `DiagContractionEvalHyp`-shaped form -/

section DiagForm

/-- Point-mass factors `[(x, y) = a v]` on a shape. -/
noncomputable def FGShape.delta (sh : FGShape) (a : (v : sh.Pos) → sh.OutLab v × sh.InLab v) :
    sh.Factors :=
  fun v x y => RestorationData.eqBit (x, y) (a v)

/-- `EqProd a`: closed value of the point-mass factors (consistency of separate endpoint
arguments `a` with one shared label per arc). -/
noncomputable def FGShape.eqProd (sh : FGShape) (a : (v : sh.Pos) → sh.OutLab v × sh.InLab v) :
    ZMod 2 :=
  (sh.withF (sh.delta a)).closedValue

/-- Local kernel with the old factors replaced by point masses at `a`:
`K'_w(a|π⁻¹ w, x, y) = ∑_t K_w(x, y, t) ∏_{π v = w} [args_v(x, y, t) = a_v]`. -/
noncomputable def LocalData.pointKernel {sh sh' : FGShape} (D : LocalData sh sh')
    (w : sh'.Pos) (aw : (v : {v : sh.Pos // D.π v = w}) → sh.OutLab v.1 × sh.InLab v.1)
    (x : sh'.OutLab w) (y : sh'.InLab w) : ZMod 2 :=
  ∑ t : D.T w, D.K w x y t *
    ∏ v : {v : sh.Pos // D.π v = w}, RestorationData.eqBit (D.argOut w v x y t, D.argIn w v x y t)
      (aw v)

lemma LocalData.apply_delta {sh sh' : FGShape} (D : LocalData sh sh')
    (a : (v : sh.Pos) → sh.OutLab v × sh.InLab v) (w : sh'.Pos) (x : sh'.OutLab w)
    (y : sh'.InLab w) :
    D.apply (sh.delta a) w x y = D.pointKernel w (fun v => a v.1) x y := rfl

variable {Shp : ℕ → LaneBaseGraph → Prop} (τ : (k : ℕ) → WidthStep (Shp k) (Shp (k + 1)))

/-- `heq18` form: `EqProd a = ∑_h ∑_z ∏_w K'_{h,w}(a|π_h⁻¹ w, z)` over width histories `h`
(independent of `a`) and terminal labels `z`. -/
theorem eqProd_eq_sum_histories (n k : ℕ) (G : LaneBaseGraph) (hG : Shp k G) (b : G.Arc → ℕ)
    (a : (v : G.Pos) → (laneShape G b).OutLab v × (laneShape G b).InLab v) :
    (laneShape G b).eqProd a = ∑ h : WHistory τ n k G hG b,
      ∑ z : (e : (h.terminal τ).1.Arc) → Fin ((h.terminal τ).2 e) → ZMod 2,
        ∏ w : (h.terminal τ).1.Pos,
          (h.local τ).pointKernel w (fun v => a v.1) (fun e => z e.1) (fun e => z e.1) := by
  have h0 := closedValue_eq_sum_wLocal τ n k G hG b (laneOfFG ((laneShape G b).delta a))
  rw [closedValue_ofFG, laneToFG_laneOfFG] at h0
  exact h0

end DiagForm

end Superlinear.CompressionBridge
