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
public import Superlinear.CompressionBridge.TermCircuitOps

/-!
# Circuit-Valued Factors Under Wired Local Data (`compression.md §8`)

* `TermCircuit.conjF`: the conjunction combinator `TermCircuit.conj` indexed by any finite type.
* `FGShape.nBits`, `FGShape.enc`: bitwise encodings of the local argument families of a shape.
* `CircFactors sh F`: factors of shape `sh` given as parities of well-formed terminal circuits.
* `WiredLocalData D`: a local-kernel move `D` (`LocalData`) whose argument maps are bit-rewirings
  and whose kernel is a circuit parity; `WiredLocalData.applyCirc` turns circuit factors for `F`
  into circuit factors for `D.apply F`, and `WiredLocalData.comp` matches `LocalData.comp`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Fintype-indexed conjunction -/

/-- `TermCircuit.conj` over a finite index type (reindexed through `Fintype.equivFin`). -/
noncomputable def TermCircuit.conjF (N τ : ℕ) {ι : Type} [Fintype ι] (c : ι → TermCircuit)
    (σ : (i : ι) → Fin (c i).numIn → Fin (N + τ)) : TermCircuit :=
  TermCircuit.conj N τ (fun i => c ((Fintype.equivFin ι).symm i))
    (fun i => σ ((Fintype.equivFin ι).symm i))

/-- Total size of a terminal circuit: inputs, hidden bits and gates. -/
def TermCircuit.size (c : TermCircuit) : ℕ := c.numIn + c.numHid + c.gates.length

section conjF

variable (N τ : ℕ) {ι : Type} [Fintype ι] (c : ι → TermCircuit)
  (σ : (i : ι) → Fin (c i).numIn → Fin (N + τ))

theorem TermCircuit.conjF_numIn : (TermCircuit.conjF N τ c σ).numIn = N := rfl

theorem TermCircuit.conjF_numHid :
    (TermCircuit.conjF N τ c σ).numHid = τ + ∑ i, (c i).numHid := by
  change τ + ∑ i, (c ((Fintype.equivFin ι).symm i)).numHid = _
  rw [Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => (c i).numHid)]

theorem TermCircuit.conjF_gates_length :
    (TermCircuit.conjF N τ c σ).gates.length ≤
      ∑ i, (c i).gates.length + Fintype.card ι + 1 := by
  have h := TermCircuit.conj_gates_length N τ (fun i => c ((Fintype.equivFin ι).symm i))
    (fun i => σ ((Fintype.equivFin ι).symm i))
  rw [Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => (c i).gates.length)] at h
  exact h

theorem TermCircuit.conjF_size_le :
    (TermCircuit.conjF N τ c σ).size ≤ N + τ + ∑ i, (c i).size + Fintype.card ι + 1 := by
  have h1 := TermCircuit.conjF_gates_length N τ c σ
  have h2 : ∑ i, (c i).numHid + ∑ i, (c i).gates.length ≤ ∑ i, (c i).size := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by unfold TermCircuit.size; omega
  rw [TermCircuit.size, TermCircuit.conjF_numIn, TermCircuit.conjF_numHid]
  omega

theorem TermCircuit.conjF_wellFormed (hc : ∀ i, (c i).WellFormed)
    (hk : Nonempty ι ∨ 0 < N + τ) : (TermCircuit.conjF N τ c σ).WellFormed :=
  TermCircuit.conj_wellFormed N τ _ _ (fun _ => hc _)
    (hk.imp (fun h => Fintype.card_pos_iff.2 h) id)

theorem TermCircuit.conjF_parity (hc : ∀ i, (c i).WellFormed) (x : Fin N → Bool) :
    (TermCircuit.conjF N τ c σ).parity x =
      ∑ t : Fin τ → Bool, ∏ i, (c i).parity (fun j => Fin.append x t (σ i j)) :=
  (TermCircuit.conj_parity N τ _ _ (fun _ => hc _) x).trans
    (Finset.sum_congr rfl fun t _ => Equiv.prod_comp (Fintype.equivFin ι).symm
      (fun i => (c i).parity (fun j => Fin.append x t (σ i j))))

end conjF

/-! ### Bit encodings of local arguments -/

/-- `ZMod 2 ≃ Bool` (`1 ↦ true`). -/
def zmod2Bool : ZMod 2 ≃ Bool where
  toFun a := decide (a = 1)
  invFun b := if b then 1 else 0
  left_inv a := by revert a; decide
  right_inv b := by cases b <;> decide

/-- Concatenation of a finite family of index blocks. -/
noncomputable def lcSigmaFinEquiv {ι : Type} [Fintype ι] (n : ι → ℕ) :
    (Σ i, Fin (n i)) ≃ Fin (∑ i, n i) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Concatenation of a finite family of bit blocks. -/
noncomputable def lcBlockEquiv {ι : Type} [Fintype ι] (n : ι → ℕ) :
    ((i : ι) → Fin (n i) → Bool) ≃ (Fin (∑ i, n i) → Bool) :=
  (Equiv.piCurry fun _ _ => Bool).symm.trans
    (Equiv.arrowCongr (lcSigmaFinEquiv n) (Equiv.refl Bool))

theorem lcBlockEquiv_apply {ι : Type} [Fintype ι] (n : ι → ℕ) (f : (i : ι) → Fin (n i) → Bool)
    (i : ι) (l : Fin (n i)) : lcBlockEquiv n f (lcSigmaFinEquiv n ⟨i, l⟩) = f i l := by
  change (Equiv.piCurry fun _ _ => Bool).symm f
    ((lcSigmaFinEquiv n).symm (lcSigmaFinEquiv n ⟨i, l⟩)) = f i l
  rw [Equiv.symm_apply_apply]
  rfl

/-! ### Contiguous block numbering -/

/-- Reindex a sigma type along an equivalence with `Fin m`. -/
def sigmaFinReindex {α : Type} {m : ℕ} (e : α ≃ Fin m) (b : α → ℕ) :
    (Σ a, Fin (b a)) ≃ (Σ i : Fin m, Fin (b (e.symm i))) where
  toFun p := ⟨e p.1, Fin.cast (by rw [e.symm_apply_apply]) p.2⟩
  invFun q := ⟨e.symm q.1, q.2⟩
  left_inv p := Sigma.ext (e.symm_apply_apply p.1)
    ((Fin.heq_ext_iff (congrArg b (e.symm_apply_apply p.1))).2 rfl)
  right_inv q := Sigma.ext (e.apply_symm_apply q.1)
    ((Fin.heq_ext_iff (congrArg (fun i => b (e.symm i)) (e.apply_symm_apply q.1))).2 rfl)

/-- Contiguous numbering of `Σ a, Fin (b a)`: the blocks `Fin (b a)` are laid out one after the
other in the order of `Fintype.equivFin`. -/
noncomputable def blockEquiv {α : Type} [Fintype α] (b : α → ℕ) :
    (Σ a, Fin (b a)) ≃ Fin (∑ a, b a) :=
  ((sigmaFinReindex (Fintype.equivFin α) b).trans finSigmaFinEquiv).trans
    (finCongr (Equiv.sum_comp (Fintype.equivFin α).symm b))

/-- Offset of the block of `a` in `blockEquiv b`. -/
noncomputable def blockOff {α : Type} [Fintype α] (b : α → ℕ) (a : α) : ℕ :=
  ∑ i : Fin (Fintype.equivFin α a),
    b ((Fintype.equivFin α).symm (Fin.castLE (Fintype.equivFin α a).isLt.le i))

theorem blockEquiv_val {α : Type} [Fintype α] (b : α → ℕ) (a : α) (j : Fin (b a)) :
    (blockEquiv b ⟨a, j⟩ : ℕ) = blockOff b a + j := by
  change ((finSigmaFinEquiv (sigmaFinReindex (Fintype.equivFin α) b ⟨a, j⟩) :
    Fin (∑ i, b ((Fintype.equivFin α).symm i))) : ℕ) = _
  rw [finSigmaFinEquiv_apply]
  rfl

theorem blockOff_add_le {α : Type} [Fintype α] (b : α → ℕ) (a : α) :
    blockOff b a + b a ≤ ∑ a, b a := by
  set e := Fintype.equivFin α with he
  let g : ℕ → ℕ := fun k => if h : k < Fintype.card α then b (e.symm ⟨k, h⟩) else 0
  have hsum : ∀ n (hn : n ≤ Fintype.card α),
      ∑ i : Fin n, b (e.symm (Fin.castLE hn i)) = ∑ k ∈ Finset.range n, g k := by
    intro n hn
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) < Fintype.card α := lt_of_lt_of_le i.isLt hn
    simp only [g, dif_pos hi]
    rfl
  have h1 : blockOff b a = ∑ k ∈ Finset.range (e a), g k := hsum _ _
  have h2 : b a = g (e a) := by
    simp only [g, dif_pos (e a).isLt]
    rw [Fin.eta, Equiv.symm_apply_apply]
  have h3 : ∑ a, b a = ∑ k ∈ Finset.range (Fintype.card α), g k := by
    rw [← Equiv.sum_comp e.symm b, ← hsum _ le_rfl]
    rfl
  rw [h1, h2, h3, ← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (e a).isLt)

namespace FGShape

variable (sh : FGShape)

/-- Number of argument bits at `w` (outgoing then incoming arcs). -/
def nBits (w : sh.Pos) : ℕ :=
  ∑ e : {e : sh.Arc // sh.src e = w}, sh.b e.1 + ∑ e : {e : sh.Arc // sh.dst e = w}, sh.b e.1

/-- Argument bit positions at `w`: (outgoing arc, bit) or (incoming arc, bit). -/
abbrev BitIdx (w : sh.Pos) : Type :=
  (Σ e : {e : sh.Arc // sh.src e = w}, Fin (sh.b e.1)) ⊕
    (Σ e : {e : sh.Arc // sh.dst e = w}, Fin (sh.b e.1))

theorem card_bitIdx (w : sh.Pos) : Fintype.card (sh.BitIdx w) = sh.nBits w := by
  simp [nBits]

/-- Contiguous numbering of the argument bits at `w`: the out-arc blocks (in the order of
`Fintype.equivFin`), then the in-arc blocks. -/
noncomputable def bitIdxEquiv (w : sh.Pos) : sh.BitIdx w ≃ Fin (sh.nBits w) :=
  (Equiv.sumCongr (blockEquiv fun e : {e : sh.Arc // sh.src e = w} => sh.b e.1)
    (blockEquiv fun e : {e : sh.Arc // sh.dst e = w} => sh.b e.1)).trans finSumFinEquiv

/-- Offset of the label block of an out-arc at `w`. -/
noncomputable def outOff (w : sh.Pos) (e : {e : sh.Arc // sh.src e = w}) : ℕ :=
  blockOff (fun e : {e : sh.Arc // sh.src e = w} => sh.b e.1) e

/-- Offset of the label block of an in-arc at `w` (after all out-arc bits). -/
noncomputable def inOff (w : sh.Pos) (e : {e : sh.Arc // sh.dst e = w}) : ℕ :=
  (∑ e : {e : sh.Arc // sh.src e = w}, sh.b e.1) +
    blockOff (fun e : {e : sh.Arc // sh.dst e = w} => sh.b e.1) e

theorem bitIdxEquiv_inl (w : sh.Pos) (e : {e : sh.Arc // sh.src e = w}) (j : Fin (sh.b e.1)) :
    (sh.bitIdxEquiv w (Sum.inl ⟨e, j⟩) : ℕ) = sh.outOff w e + j :=
  blockEquiv_val (fun e : {e : sh.Arc // sh.src e = w} => sh.b e.1) e j

theorem bitIdxEquiv_inr (w : sh.Pos) (e : {e : sh.Arc // sh.dst e = w}) (j : Fin (sh.b e.1)) :
    (sh.bitIdxEquiv w (Sum.inr ⟨e, j⟩) : ℕ) = sh.inOff w e + j := by
  change (∑ e : {e : sh.Arc // sh.src e = w}, sh.b e.1) +
    (blockEquiv (fun e : {e : sh.Arc // sh.dst e = w} => sh.b e.1) ⟨e, j⟩ : ℕ) = _
  rw [blockEquiv_val, inOff, Nat.add_assoc]

theorem outOff_add_le (w : sh.Pos) (e : {e : sh.Arc // sh.src e = w}) :
    sh.outOff w e + sh.b e.1 ≤ ∑ e : {e : sh.Arc // sh.src e = w}, sh.b e.1 :=
  blockOff_add_le (fun e : {e : sh.Arc // sh.src e = w} => sh.b e.1) e

theorem inOff_add_le (w : sh.Pos) (e : {e : sh.Arc // sh.dst e = w}) :
    sh.inOff w e + sh.b e.1 ≤ sh.nBits w := by
  have := blockOff_add_le (fun e : {e : sh.Arc // sh.dst e = w} => sh.b e.1) e
  unfold inOff nBits
  omega

/-- Value of an argument bit. -/
def bitVal (w : sh.Pos) (p : sh.OutLab w × sh.InLab w) : sh.BitIdx w → ZMod 2 :=
  Sum.elim (fun q => p.1 q.1 q.2) (fun q => p.2 q.1 q.2)

/-- Bitwise encoding of the local arguments at `w`. -/
noncomputable def enc (w : sh.Pos) : sh.OutLab w × sh.InLab w ≃ (Fin (sh.nBits w) → Bool) :=
  ((Equiv.prodCongr
      (Equiv.piCurry (β := fun e : {e : sh.Arc // sh.src e = w} => Fin (sh.b e.1))
        fun _ _ => ZMod 2).symm
      (Equiv.piCurry (β := fun e : {e : sh.Arc // sh.dst e = w} => Fin (sh.b e.1))
        fun _ _ => ZMod 2).symm).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
    (Equiv.arrowCongr (sh.bitIdxEquiv w) zmod2Bool)

theorem enc_apply (w : sh.Pos) (p : sh.OutLab w × sh.InLab w) (j : Fin (sh.nBits w)) :
    sh.enc w p j = zmod2Bool (sh.bitVal w p ((sh.bitIdxEquiv w).symm j)) := rfl

end FGShape

/-! ### Circuit factors -/

/-- Factors `F` of shape `sh` realized as parities of well-formed terminal circuits reading the
bit encoding of the local arguments. -/
structure CircFactors (sh : FGShape) (F : sh.Factors) where
  c : sh.Pos → TermCircuit
  wf : ∀ w, (c w).WellFormed
  numIn : ∀ w, (c w).numIn = sh.nBits w
  parity : ∀ w (x : sh.OutLab w) (y : sh.InLab w),
    (c w).parity (fun j => sh.enc w (x, y) (Fin.cast (numIn w) j)) = F w x y

/-- Transport of circuit factors along an equality of factor families. -/
def CircFactors.congr {sh : FGShape} {F F' : sh.Factors} (h : F = F') (C : CircFactors sh F) :
    CircFactors sh F' where
  c := C.c
  wf := C.wf
  numIn := C.numIn
  parity w x y := (C.parity w x y).trans (by rw [h])

/-- A local-kernel move whose argument maps are bit-rewirings of `(new bits, t bits)` and whose
kernel is the parity of a well-formed circuit whose inputs are wired (by `κ`) to
`(new bits, t bits)`. -/
structure WiredLocalData {sh sh' : FGShape} (D : LocalData sh sh') where
  τ : sh'.Pos → ℕ
  encT : ∀ w, D.T w ≃ (Fin (τ w) → Bool)
  σ : ∀ w (v : {v : sh.Pos // D.π v = w}), Fin (sh.nBits v.1) → Fin (sh'.nBits w + τ w)
  wire : ∀ w (v : {v : sh.Pos // D.π v = w}) (x : sh'.OutLab w) (y : sh'.InLab w) (t : D.T w)
    (j : Fin (sh.nBits v.1)),
    sh.enc v.1 (D.argOut w v x y t, D.argIn w v x y t) j =
      Fin.append (sh'.enc w (x, y)) (encT w t) (σ w v j)
  cK : sh'.Pos → TermCircuit
  cK_wf : ∀ w, (cK w).WellFormed
  κ : ∀ w, Fin (cK w).numIn → Fin (sh'.nBits w + τ w)
  cK_parity : ∀ w (x : sh'.OutLab w) (y : sh'.InLab w) (t : D.T w),
    (cK w).parity (fun j => Fin.append (sh'.enc w (x, y)) (encT w t) (κ w j)) = D.K w x y t

namespace WiredLocalData

variable {sh sh' sh'' : FGShape}

/-! ### Applying wired local data to circuit factors -/

section apply

variable {D : LocalData sh sh'}

/-- Sub-circuits at a new position `w`: the kernel (`none`) and the old circuits over `π⁻¹ w`. -/
def applyFam (W : WiredLocalData D) {F : sh.Factors} (C : CircFactors sh F) (w : sh'.Pos) :
    Option {v : sh.Pos // D.π v = w} → TermCircuit
  | none => W.cK w
  | some v => C.c v.1

/-- Wirings of the sub-circuits into `(new bits, t bits)`. -/
def applyWire (W : WiredLocalData D) {F : sh.Factors} (C : CircFactors sh F) (w : sh'.Pos) :
    (o : Option {v : sh.Pos // D.π v = w}) → Fin (W.applyFam C w o).numIn →
      Fin (sh'.nBits w + W.τ w)
  | none => fun j => W.κ w j
  | some v => fun j => W.σ w v (Fin.cast (C.numIn v.1) j)

theorem applyFam_wf (W : WiredLocalData D) {F : sh.Factors} (C : CircFactors sh F)
    (w : sh'.Pos) : ∀ o, (W.applyFam C w o).WellFormed
  | none => W.cK_wf w
  | some v => C.wf v.1

theorem applyCirc_parity (W : WiredLocalData D) {F : sh.Factors} (C : CircFactors sh F)
    (w : sh'.Pos) (x : sh'.OutLab w) (y : sh'.InLab w) :
    (TermCircuit.conjF (sh'.nBits w) (W.τ w) (W.applyFam C w) (W.applyWire C w)).parity
      (sh'.enc w (x, y)) = D.apply F w x y := by
  rw [TermCircuit.conjF_parity _ _ _ _ (W.applyFam_wf C w)]
  unfold LocalData.apply
  rw [← (W.encT w).symm.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.prod_option]
  congr 1
  · have h := W.cK_parity w x y ((W.encT w).symm s)
    rw [Equiv.apply_symm_apply] at h
    exact h
  · refine Finset.prod_congr rfl fun v _ => ?_
    change (C.c v.1).parity
      (fun j => Fin.append (sh'.enc w (x, y)) s (W.σ w v (Fin.cast (C.numIn v.1) j))) = _
    rw [← C.parity v.1]
    congr 1
    funext j
    have h := W.wire w v x y ((W.encT w).symm s) (Fin.cast (C.numIn v.1) j)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Circuit factors for `D.apply F`: at `w`, the conjunction of the kernel circuit and the old
circuits over `π⁻¹ w`, all rewired into `(new bits, t bits)`, with the `t` bits hidden. -/
noncomputable def applyCirc (W : WiredLocalData D) {F : sh.Factors} (C : CircFactors sh F) :
    CircFactors sh' (D.apply F) where
  c w := TermCircuit.conjF (sh'.nBits w) (W.τ w) (W.applyFam C w) (W.applyWire C w)
  wf w := TermCircuit.conjF_wellFormed _ _ _ _ (W.applyFam_wf C w) (Or.inl ⟨none⟩)
  numIn _ := rfl
  parity w x y := W.applyCirc_parity C w x y

theorem applyCirc_size_le (W : WiredLocalData D) {F : sh.Factors} (C : CircFactors sh F)
    (w : sh'.Pos) :
    ((W.applyCirc C).c w).size ≤ (W.cK w).size + ∑ v : {v : sh.Pos // D.π v = w}, (C.c v.1).size +
      Fintype.card {v : sh.Pos // D.π v = w} + 2 + sh'.nBits w + W.τ w := by
  have h := TermCircuit.conjF_size_le (sh'.nBits w) (W.τ w) (W.applyFam C w) (W.applyWire C w)
  rw [Fintype.sum_option, Fintype.card_option] at h
  simp only [applyFam] at h
  change (TermCircuit.conjF (sh'.nBits w) (W.τ w) (W.applyFam C w) (W.applyWire C w)).size ≤ _
  omega

end apply

/-! ### Composition of wired local data -/

section comp

variable {D₁ : LocalData sh sh'} {D₂ : LocalData sh' sh''}

/-- Hidden bits of the first moves over `w`. -/
abbrev compS (W₁ : WiredLocalData D₁) (D₂ : LocalData sh' sh'') (w : sh''.Pos) : ℕ :=
  ∑ u : {u : sh'.Pos // D₂.π u = w}, W₁.τ u.1

/-- Hidden bits of the composed move: those of `D₂`, then the blocks of `D₁` over `w`. -/
abbrev compTau (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos) : ℕ :=
  W₂.τ w + compS W₁ D₂ w

/-- Encoding of the composed local sums. -/
noncomputable def compEncT (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos) :
    (D₁.comp D₂).T w ≃ (Fin (compTau W₁ W₂ w) → Bool) :=
  (Equiv.prodCongr (W₂.encT w)
    ((Equiv.piCongrRight fun u : {u : sh'.Pos // D₂.π u = w} => W₁.encT u.1).trans
      (lcBlockEquiv fun u : {u : sh'.Pos // D₂.π u = w} => W₁.τ u.1))).trans
    (Fin.appendEquiv (W₂.τ w) (compS W₁ D₂ w))

theorem compEncT_apply (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos)
    (t : (D₁.comp D₂).T w) :
    compEncT W₁ W₂ w t = Fin.append (W₂.encT w t.1)
      (lcBlockEquiv (fun u : {u : sh'.Pos // D₂.π u = w} => W₁.τ u.1)
        (fun u => W₁.encT u.1 (t.2 u))) := rfl

theorem compEncT_left (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos)
    (t : (D₁.comp D₂).T w) (i : Fin (W₂.τ w)) :
    compEncT W₁ W₂ w t (Fin.castAdd (compS W₁ D₂ w) i) = W₂.encT w t.1 i := by
  rw [compEncT_apply, Fin.append_left]

theorem compEncT_right (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos)
    (t : (D₁.comp D₂).T w) (u : {u : sh'.Pos // D₂.π u = w}) (l : Fin (W₁.τ u.1)) :
    compEncT W₁ W₂ w t (Fin.natAdd (W₂.τ w)
      (lcSigmaFinEquiv (fun u : {u : sh'.Pos // D₂.π u = w} => W₁.τ u.1) ⟨u, l⟩)) =
      W₁.encT u.1 (t.2 u) l := by
  rw [compEncT_apply, Fin.append_right, lcBlockEquiv_apply]

/-- Embedding of `(new bits, t₂ bits)` into `(new bits, composed t bits)`. -/
def compEmbed (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos)
    (k : Fin (sh''.nBits w + W₂.τ w)) : Fin (sh''.nBits w + compTau W₁ W₂ w) :=
  Fin.cast (Nat.add_assoc _ _ _) (Fin.castAdd (compS W₁ D₂ w) k)

/-- Position of bit `l` of the `t₁` block of `u` among `(new bits, composed t bits)`. -/
noncomputable def compTIdx (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos)
    (u : {u : sh'.Pos // D₂.π u = w}) (l : Fin (W₁.τ u.1)) :
    Fin (sh''.nBits w + compTau W₁ W₂ w) :=
  Fin.natAdd (sh''.nBits w) (Fin.natAdd (W₂.τ w)
    (lcSigmaFinEquiv (fun u : {u : sh'.Pos // D₂.π u = w} => W₁.τ u.1) ⟨u, l⟩))

/-- Wiring of `(intermediate bits of u, t₁ bits of u)` into `(new bits, composed t bits)`. -/
noncomputable def compMid (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos)
    (u : {u : sh'.Pos // D₂.π u = w}) :
    Fin (sh'.nBits u.1 + W₁.τ u.1) → Fin (sh''.nBits w + compTau W₁ W₂ w) :=
  Fin.addCases (motive := fun _ => Fin (sh''.nBits w + compTau W₁ W₂ w))
    (fun i => compEmbed W₁ W₂ w (W₂.σ w u i)) (fun l => compTIdx W₁ W₂ w u l)

theorem append_compEmbed (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos)
    (X : Fin (sh''.nBits w) → Bool) (t : (D₁.comp D₂).T w) (k : Fin (sh''.nBits w + W₂.τ w)) :
    Fin.append X (compEncT W₁ W₂ w t) (compEmbed W₁ W₂ w k) = Fin.append X (W₂.encT w t.1) k := by
  induction k using Fin.addCases with
  | left a =>
    have e : compEmbed W₁ W₂ w (Fin.castAdd (W₂.τ w) a) =
        Fin.castAdd (compTau W₁ W₂ w) a := Fin.ext rfl
    rw [e, Fin.append_left, Fin.append_left]
  | right b =>
    have e : compEmbed W₁ W₂ w (Fin.natAdd (sh''.nBits w) b) =
        Fin.natAdd (sh''.nBits w) (Fin.castAdd (compS W₁ D₂ w) b) := Fin.ext rfl
    rw [e, Fin.append_right, Fin.append_right, compEncT_left]

theorem compMid_spec (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos)
    (u : {u : sh'.Pos // D₂.π u = w}) (x : sh''.OutLab w) (y : sh''.InLab w)
    (t : (D₁.comp D₂).T w) (k : Fin (sh'.nBits u.1 + W₁.τ u.1)) :
    Fin.append (sh''.enc w (x, y)) (compEncT W₁ W₂ w t) (compMid W₁ W₂ w u k) =
      Fin.append (sh'.enc u.1 (D₂.argOut w u x y t.1, D₂.argIn w u x y t.1))
        (W₁.encT u.1 (t.2 u)) k := by
  induction k using Fin.addCases with
  | left i =>
    rw [compMid, Fin.addCases_left, append_compEmbed, Fin.append_left, W₂.wire w u x y t.1 i]
  | right l =>
    rw [compMid, Fin.addCases_right, compTIdx, Fin.append_right, compEncT_right,
      Fin.append_right]

/-- Wirings of the composed move. -/
noncomputable def compSigma (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos)
    (v : {v : sh.Pos // (D₁.comp D₂).π v = w}) (j : Fin (sh.nBits v.1)) :
    Fin (sh''.nBits w + compTau W₁ W₂ w) :=
  compMid W₁ W₂ w ⟨D₁.π v.1, v.2⟩ (W₁.σ (D₁.π v.1) ⟨v.1, rfl⟩ j)

theorem comp_wire (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos)
    (v : {v : sh.Pos // (D₁.comp D₂).π v = w}) (x : sh''.OutLab w) (y : sh''.InLab w)
    (t : (D₁.comp D₂).T w) (j : Fin (sh.nBits v.1)) :
    sh.enc v.1 ((D₁.comp D₂).argOut w v x y t, (D₁.comp D₂).argIn w v x y t) j =
      Fin.append (sh''.enc w (x, y)) (compEncT W₁ W₂ w t) (compSigma W₁ W₂ w v j) := by
  rw [compSigma, compMid_spec]
  exact W₁.wire (D₁.π v.1) ⟨v.1, rfl⟩ (D₂.argOut w ⟨D₁.π v.1, v.2⟩ x y t.1)
    (D₂.argIn w ⟨D₁.π v.1, v.2⟩ x y t.1) (t.2 ⟨D₁.π v.1, v.2⟩) j

/-- Kernel sub-circuits of the composed move: `K₂` (`none`) and the `K₁` over `w`. -/
def compFamK (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos) :
    Option {u : sh'.Pos // D₂.π u = w} → TermCircuit
  | none => W₂.cK w
  | some u => W₁.cK u.1

/-- Wirings of the composed kernel sub-circuits into `(new bits, composed t bits)`. -/
noncomputable def compWireK (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos) :
    (o : Option {u : sh'.Pos // D₂.π u = w}) → Fin (compFamK W₁ W₂ w o).numIn →
      Fin (sh''.nBits w + compTau W₁ W₂ w + 0)
  | none => fun j => compEmbed W₁ W₂ w (W₂.κ w j)
  | some u => fun j => compMid W₁ W₂ w u (W₁.κ u.1 j)

theorem compWireK_none (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos)
    (j : Fin (compFamK W₁ W₂ w none).numIn) :
    compWireK W₁ W₂ w none j = compEmbed W₁ W₂ w (W₂.κ w j) := rfl

theorem compWireK_some (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos)
    (u : {u : sh'.Pos // D₂.π u = w}) (j : Fin (compFamK W₁ W₂ w (some u)).numIn) :
    compWireK W₁ W₂ w (some u) j = compMid W₁ W₂ w u (W₁.κ u.1 j) := rfl

theorem compFamK_wf (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos) :
    ∀ o, (compFamK W₁ W₂ w o).WellFormed
  | none => W₂.cK_wf w
  | some u => W₁.cK_wf u.1

/-- Kernel circuit of the composed move. -/
noncomputable def compK (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos) :
    TermCircuit :=
  TermCircuit.conjF (sh''.nBits w + compTau W₁ W₂ w) 0 (compFamK W₁ W₂ w) (compWireK W₁ W₂ w)

theorem append_zero {α : Type} {N : ℕ} (X : Fin N → α) (s : Fin 0 → α) (k : Fin (N + 0)) :
    Fin.append X s k = X k :=
  fin_append_lt X s k.isLt

theorem compK_parity (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos)
    (x : sh''.OutLab w) (y : sh''.InLab w) (t : (D₁.comp D₂).T w) :
    (compK W₁ W₂ w).parity (Fin.append (sh''.enc w (x, y)) (compEncT W₁ W₂ w t)) =
      (D₁.comp D₂).K w x y t := by
  unfold compK
  rw [TermCircuit.conjF_parity _ _ _ _ (compFamK_wf W₁ W₂ w), Fintype.sum_unique,
    Fintype.prod_option]
  change _ = D₂.K w x y t.1 * ∏ u : {u : sh'.Pos // D₂.π u = w},
    D₁.K u.1 (D₂.argOut w u x y t.1) (D₂.argIn w u x y t.1) (t.2 u)
  congr 1
  · rw [← W₂.cK_parity w x y t.1]
    change (W₂.cK w).parity _ = _
    congr 1
    funext j
    rw [compWireK_none, append_zero, append_compEmbed]
  · refine Finset.prod_congr rfl fun u _ => ?_
    rw [← W₁.cK_parity u.1 _ _ (t.2 u)]
    change (W₁.cK u.1).parity _ = _
    congr 1
    funext j
    rw [compWireK_some, append_zero, compMid_spec]

theorem compK_size_le (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos) :
    (compK W₁ W₂ w).size ≤ (W₂.cK w).size + ∑ u : {u : sh'.Pos // D₂.π u = w}, (W₁.cK u.1).size +
      Fintype.card {u : sh'.Pos // D₂.π u = w} + 2 + sh''.nBits w + compTau W₁ W₂ w := by
  have h := TermCircuit.conjF_size_le (sh''.nBits w + compTau W₁ W₂ w) 0 (compFamK W₁ W₂ w)
    (compWireK W₁ W₂ w)
  rw [Fintype.sum_option, Fintype.card_option] at h
  simp only [compFamK] at h
  change (TermCircuit.conjF (sh''.nBits w + compTau W₁ W₂ w) 0 (compFamK W₁ W₂ w)
    (compWireK W₁ W₂ w)).size ≤ _
  omega

/-- Composition of wired local data, matching `LocalData.comp`: hidden bits add up
(`τ = τ₂ + ∑ τ₁`), wirings compose, and the kernel circuit is the conjunction of `K₂` with the
`K₁` over `w`. -/
noncomputable def comp (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) :
    WiredLocalData (D₁.comp D₂) where
  τ := compTau W₁ W₂
  encT := compEncT W₁ W₂
  σ := compSigma W₁ W₂
  wire := comp_wire W₁ W₂
  cK := compK W₁ W₂
  cK_wf w := TermCircuit.conjF_wellFormed _ _ _ _ (compFamK_wf W₁ W₂ w) (Or.inl ⟨none⟩)
  κ _ j := j
  cK_parity := compK_parity W₁ W₂

theorem comp_tau (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂) (w : sh''.Pos) :
    (W₁.comp W₂).τ w = W₂.τ w + ∑ u : {u : sh'.Pos // D₂.π u = w}, W₁.τ u.1 := rfl

/-- Circuit factors for a two-step history `D₂.apply (D₁.apply F)` through the composed move. -/
noncomputable def applyCircComp (W₁ : WiredLocalData D₁) (W₂ : WiredLocalData D₂)
    {F : sh.Factors} (C : CircFactors sh F) : CircFactors sh'' (D₂.apply (D₁.apply F)) :=
  ((W₁.comp W₂).applyCirc C).congr (LocalData.apply_comp D₁ D₂ F)

end comp

end WiredLocalData

end Superlinear.CompressionBridge
