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
# Wire-Free Tree and Path Lemmas for Rational `S1` Templates (`compression.md §§1, 8`)

`kval` evaluates the `S1` vertex kernel of `ratTemplateTree T gI depth 0` level by level on
function-level input streams (padded demand bits, selector stream, payload streams): at each
level it selects the unique template branch whose selector code matches the stream, multiplies
the branch factor `F j v` on the current windows, and advances the offsets. `kval_eq_evalPay` /
`kval_eq_zero` identify it with `TreeLeaf.evalPay` of the unique matching leaf, and
`ratTemplate_K_eq_kval` identifies the `adaptiveTree_to_outerRealization` kernel `K` with it.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-- `Bool` as an element of `ZMod 2`. -/
def bz (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] lemma bz_true : bz true = 1 := rfl
@[simp] lemma bz_false : bz false = 0 := rfl

lemma bz_decide_eq_one (x : ZMod 2) : bz (decide (x = 1)) = x := by
  fin_cases x <;> rfl

/-- Function-level stream data seen by one vertex kernel. -/
structure PathStreams (N : WireNetworkSpec) where
  demU : N.I → ℕ → Bool
  demW : N.I → ℕ → Bool
  sel : ℕ → Bool
  selLen : ℕ
  payS : N.E → ℕ → Bool
  payD : N.E → ℕ → Bool
  payLen : N.E → ℕ

namespace PathStreams

variable {N : WireNetworkSpec}

/-- Demand assignment at widths `w` read from the streams. -/
def demAt (D : PathStreams N) (w : N.I → ℕ) : DemAssign N w :=
  (fun i k => bz (D.demU i k), fun i k => bz (D.demW i k))

/-- Demand window of level `t` at widths `d`. -/
def demLvl (D : PathStreams N) (d : N.I → ℕ) (t : ℕ) : DemAssign N d :=
  (fun i k => bz (D.demU i (t * d i + k)), fun i k => bz (D.demW i (t * d i + k)))

/-- Payload assignment at widths `S` read from offsets `o`. -/
def payAt (D : PathStreams N) (o : N.E → ℕ) (S : N.E → ℕ) : SupAssign N S :=
  fun e => (fun k => bz (D.payS e (o e + k)), fun k => bz (D.payD e (o e + k)))

/-- Selector stream suffix from offset `σ`. -/
def selFrom (D : PathStreams N) (σ : ℕ) : List Bool :=
  List.ofFn (fun k : Fin (D.selLen - σ) => D.sel (σ + k))

lemma selFrom_length (D : PathStreams N) (σ : ℕ) : (D.selFrom σ).length = D.selLen - σ := by
  simp [selFrom]

lemma selFrom_getD (D : PathStreams N) (σ k : ℕ) (hk : σ + k < D.selLen) :
    (D.selFrom σ).getD k false = D.sel (σ + k) := by
  rw [List.getD_eq_getElem?_getD]
  simp [selFrom, show k < D.selLen - σ by omega]

/-- Splitting the selector suffix after `s` bits. -/
lemma selFrom_split (D : PathStreams N) (σ s : ℕ) (h : σ + s ≤ D.selLen) :
    D.selFrom σ = List.ofFn (fun k : Fin s => D.sel (σ + k)) ++ D.selFrom (σ + s) := by
  apply List.ext_getElem
  · simp [selFrom]; omega
  · intro k h₁ h₂
    simp only [selFrom, List.getElem_ofFn]
    by_cases hk : k < s
    · rw [List.getElem_append_left (by simpa using hk)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1
      omega

end PathStreams

section KVal

variable {N : WireNetworkSpec} {H' : ℝ} (T : RatS1Template N H') (gI : N.I → Fin T.KI)

/-- Branch `j` of the template at `gE` is admissible at selector offset `σ` and payload
offsets `o`: its code is the next selector segment and its payloads fit. -/
def StepOK (D : PathStreams N) (gE : N.E → Fin T.KE) (σ : ℕ) (o : N.E → ℕ)
    (j : (T.impl (gE, gI)).ι) : Prop :=
  σ + T.s (gE, gI) j ≤ D.selLen ∧
    (∀ k < T.s (gE, gI) j, (T.code (gE, gI) j).getD k false = D.sel (σ + k)) ∧
    ∀ e, o e + (T.impl (gE, gI)).S j e ≤ D.payLen e

lemma StepOK.code_eq {D : PathStreams N} {gE : N.E → Fin T.KE} {σ : ℕ} {o : N.E → ℕ}
    {j : (T.impl (gE, gI)).ι} (h : StepOK T gI D gE σ o j) :
    T.code (gE, gI) j = List.ofFn (fun k : Fin (T.s (gE, gI) j) => D.sel (σ + k)) := by
  apply List.ext_getElem
  · simp [T.hlen]
  · intro k h₁ h₂
    have hk : k < T.s (gE, gI) j := by simpa using h₂
    have := h.2.1 k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, Option.getD_some] at this
    rw [this]
    simp

lemma StepOK.prefix {D : PathStreams N} {gE : N.E → Fin T.KE} {σ : ℕ} {o : N.E → ℕ}
    {j : (T.impl (gE, gI)).ι} (h : StepOK T gI D gE σ o j) :
    T.code (gE, gI) j <+: D.selFrom σ := by
  rw [D.selFrom_split σ _ h.1, h.code_eq]
  exact List.prefix_append _ _

lemma StepOK.unique {D : PathStreams N} {gE : N.E → Fin T.KE} {σ : ℕ} {o : N.E → ℕ}
    {j₁ j₂ : (T.impl (gE, gI)).ι} (h₁ : StepOK T gI D gE σ o j₁)
    (h₂ : StepOK T gI D gE σ o j₂) : j₁ = j₂ := by
  by_contra hne
  rcases List.prefix_or_prefix_of_prefix h₁.prefix h₂.prefix with hp | hp
  · exact T.hpf _ _ _ hne hp
  · exact T.hpf _ _ _ (Ne.symm hne) hp

open Classical in
/-- Level-by-level value of the `S1` vertex kernel at vertex `v` on the streams `D`, for the
subtree of remaining depth `n` at running vector `v₀`, selector offset `σ` and payload
offsets `o`. -/
noncomputable def kval (D : PathStreams N) (v : N.V) :
    ℕ → (N.E → ℕ) → ℕ → (N.E → ℕ) → ZMod 2
  | 0, _, σ, o => if σ = D.selLen ∧ ∀ e, o e = D.payLen e then 1 else 0
  | n + 1, v₀, σ, o =>
    if h : ∃ j, StepOK T gI D (ratTemplatePickGE T v₀) σ o j then
      (T.impl (ratTemplatePickGE T v₀, gI)).F h.choose v (D.demLvl (T.d_vec gI) n)
          (D.payAt o _) *
        kval D v n
          (fun e => v₀ e + ((T.impl (ratTemplatePickGE T v₀, gI)).S h.choose e +
            T.s (ratTemplatePickGE T v₀, gI) h.choose))
          (σ + T.s (ratTemplatePickGE T v₀, gI) h.choose)
          (fun e => o e + (T.impl (ratTemplatePickGE T v₀, gI)).S h.choose e)
    else 0

/-- Case analysis on the leaves of an `AdaptiveTree.node`. -/
lemma treeLeaf_node_cases {d : N.I → ℕ} {depth : ℕ} {impl : WireImpl N d}
    {s : impl.ι → ℕ} {code : impl.ι → List Bool} {hlen : ∀ j, (code j).length = s j}
    {hpf : ∀ j₁ j₂, j₁ ≠ j₂ → ¬ (code j₁ <+: code j₂)}
    {children : impl.ι → AdaptiveTree N d depth}
    (P : TreeLeaf (AdaptiveTree.node impl s code hlen hpf children) → Prop)
    (h : ∀ j sub, P (TreeLeaf.step j sub)) : ∀ L, P L := by
  intro L
  cases L
  exact h _ _

/-- The selector/payload conditions of a leaf `step j sub` give `StepOK j`. -/
lemma stepOK_of_leaf {D : PathStreams N} {gE : N.E → Fin T.KE} {σ : ℕ} {o : N.E → ℕ}
    (hσ : σ ≤ D.selLen) (j : (T.impl (gE, gI)).ι) (rest : List Bool) (pw : N.E → ℕ)
    (hsel : T.code (gE, gI) j ++ rest = D.selFrom σ)
    (hpay : ∀ e, o e + ((T.impl (gE, gI)).S j e + pw e) = D.payLen e) :
    StepOK T gI D gE σ o j ∧ rest = D.selFrom (σ + T.s (gE, gI) j) := by
  have hlen := congrArg List.length hsel
  rw [List.length_append, T.hlen, D.selFrom_length] at hlen
  have hle : σ + T.s (gE, gI) j ≤ D.selLen := by omega
  have hget : ∀ k < T.s (gE, gI) j, (T.code (gE, gI) j).getD k false = D.sel (σ + k) := by
    intro k hk
    have h1 : (T.code (gE, gI) j ++ rest).getD k false = (T.code (gE, gI) j).getD k false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [T.hlen]; exact hk)]
    rw [← h1, hsel, D.selFrom_getD σ k (by omega)]
  have hok : StepOK T gI D gE σ o j := ⟨hle, hget, fun e => by have := hpay e; omega⟩
  refine ⟨hok, ?_⟩
  rw [D.selFrom_split σ _ hle, ← hok.code_eq] at hsel
  exact List.append_cancel_left hsel

/-- On a matching leaf, `kval` is the leaf's `evalPay`. -/
theorem kval_eq_evalPay (D : PathStreams N) (v : N.V) :
    ∀ (n : ℕ) (v₀ : N.E → ℕ) (σ : ℕ) (o : N.E → ℕ), σ ≤ D.selLen →
      ∀ L : TreeLeaf (ratTemplateTree T gI n v₀),
        TreeLeaf.selCode L = D.selFrom σ →
        (∀ e, o e + TreeLeaf.payWidths L e = D.payLen e) →
        kval T gI D v n v₀ σ o =
          TreeLeaf.evalPay L v (D.demAt (fun i => n * T.d_vec gI i))
            (D.payAt o (TreeLeaf.payWidths L))
  | 0, v₀, σ, o, hσ, L, hsel, hpay => by
    have hL : ∀ L' : TreeLeaf (ratTemplateTree T gI 0 v₀), L' = TreeLeaf.leaf := by
      intro L'; cases L'; rfl
    obtain rfl := hL L
    have hσ' : σ = D.selLen := by
      have := congrArg List.length hsel
      simp only [TreeLeaf.selCode, List.length_nil, D.selFrom_length] at this
      omega
    have ho : ∀ e, o e = D.payLen e := fun e => by
      have := hpay e
      simp only [TreeLeaf.payWidths, add_zero] at this
      exact this
    simp only [kval, TreeLeaf.evalPay]
    rw [if_pos ⟨hσ', ho⟩]
  | n + 1, v₀, σ, o, hσ, L, hsel, hpay => by
    revert hsel hpay
    refine treeLeaf_node_cases (P := fun L => TreeLeaf.selCode L = D.selFrom σ →
      (∀ e, o e + TreeLeaf.payWidths L e = D.payLen e) →
      kval T gI D v (n + 1) v₀ σ o = TreeLeaf.evalPay L v
        (D.demAt (fun i => (n + 1) * T.d_vec gI i))
        (D.payAt o (TreeLeaf.payWidths L))) ?_ L
    intro j sub hsel hpay
    obtain ⟨hok, hrest⟩ := stepOK_of_leaf T gI hσ j (TreeLeaf.selCode sub)
      (TreeLeaf.payWidths sub) hsel hpay
    have hex : ∃ j, StepOK T gI D (ratTemplatePickGE T v₀) σ o j := ⟨j, hok⟩
    have hj : hex.choose = j := StepOK.unique T gI hex.choose_spec hok
    have ih := kval_eq_evalPay D v n _ (σ + T.s (ratTemplatePickGE T v₀, gI) j)
      (fun e => o e + (T.impl (ratTemplatePickGE T v₀, gI)).S j e) hok.1 sub hrest
      (fun e => by have := hpay e; simp only [TreeLeaf.payWidths_step] at this; omega)
    rw [kval, dif_pos hex, hj, ih]
    change _ = (T.impl (ratTemplatePickGE T v₀, gI)).F j v _ _ * TreeLeaf.evalPay sub v _ _
    congr 1
    congr 1
    funext e
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
      simp only [PathStreams.payAt, splitFinAdd, Fin.val_natAdd, Nat.add_assoc]

/-- Without a matching leaf, `kval` vanishes. -/
theorem kval_eq_zero (D : PathStreams N) (v : N.V) :
    ∀ (n : ℕ) (v₀ : N.E → ℕ) (σ : ℕ) (o : N.E → ℕ), σ ≤ D.selLen →
      (¬ ∃ L : TreeLeaf (ratTemplateTree T gI n v₀),
        TreeLeaf.selCode L = D.selFrom σ ∧ ∀ e, o e + TreeLeaf.payWidths L e = D.payLen e) →
      kval T gI D v n v₀ σ o = 0
  | 0, v₀, σ, o, _, hno => by
    simp only [kval]
    rw [if_neg]
    rintro ⟨hσ, ho⟩
    refine hno ⟨TreeLeaf.leaf, ?_, fun e => by simp [TreeLeaf.payWidths, ho e]⟩
    change [] = _
    symm
    apply List.eq_nil_of_length_eq_zero
    rw [D.selFrom_length]
    omega
  | n + 1, v₀, σ, o, _, hno => by
    rw [kval]
    split_ifs with hex
    · have hok := hex.choose_spec
      have ih := kval_eq_zero D v n
        (fun e => v₀ e + ((T.impl (ratTemplatePickGE T v₀, gI)).S hex.choose e +
          T.s (ratTemplatePickGE T v₀, gI) hex.choose))
        (σ + T.s (ratTemplatePickGE T v₀, gI) hex.choose)
        (fun e => o e + (T.impl (ratTemplatePickGE T v₀, gI)).S hex.choose e) hok.1
        (by
          rintro ⟨sub, hsel, hpay⟩
          refine hno ⟨TreeLeaf.step (children := fun j =>
            ratTemplateTree T gI n (fun e => v₀ e +
              ((T.impl (ratTemplatePickGE T v₀, gI)).S j e +
                T.s (ratTemplatePickGE T v₀, gI) j))) hex.choose sub, ?_, fun e => ?_⟩
          · change T.code _ _ ++ TreeLeaf.selCode sub = _
            rw [hsel, hok.code_eq, ← D.selFrom_split σ _ hok.1]
          · change o e + ((T.impl _).S hex.choose e + TreeLeaf.payWidths sub e) = _
            rw [← hpay e]
            omega)
      rw [ih, mul_zero]
    · rfl

end KVal

section KConn

variable {N : WireNetworkSpec} {H' : ℝ} (T : RatS1Template N H') (gI : N.I → Fin T.KI)

/-- The function-level streams of `(de, se)` seen by the `S1` kernel at `v`. -/
noncomputable def streamsOf (a : N.I → ℕ) (ι : ℕ × (N.E → ℕ)) (v : N.V)
    (de : DemAssign N a) (se : SupAssign N (fun e => ι.1 + ι.2 e)) : PathStreams N where
  demU i k := if h : k < a i then decide (de.1 i ⟨k, h⟩ = 1) else false
  demW i k := if h : k < a i then decide (de.2 i ⟨k, h⟩ = 1) else false
  sel k := if h : k < ι.1 then
    decide (selEndAt v se (N.every_vertex_has_edge v).choose ⟨k, h⟩ = 1) else false
  selLen := ι.1
  payS e k := if h : k < ι.2 e then
    decide ((se e).1 ⟨ι.1 + k, Nat.add_lt_add_left h ι.1⟩ = 1) else false
  payD e k := if h : k < ι.2 e then
    decide ((se e).2 ⟨ι.1 + k, Nat.add_lt_add_left h ι.1⟩ = 1) else false
  payLen := ι.2

lemma selFrom_zero (D : PathStreams N) :
    D.selFrom 0 = List.ofFn (fun k : Fin D.selLen => D.sel k) := by
  apply List.ext_getElem
  · simp [PathStreams.selFrom]
  · intro k _ _
    simp [PathStreams.selFrom]

/-- The `adaptiveTree_to_outerRealization` kernel of `ratTemplateTree T gI depth 0` is `kval` on
the streams of `(de, se)` (when the selectors agree; `0` otherwise). -/
theorem ratTemplate_K_eq_kval (a : N.I → ℕ) (depth : ℕ)
    (hle : ∀ i, a i ≤ depth * T.d_vec gI i) {Hh C₀ : ℝ}
    (hbd : ∀ L : TreeLeaf (ratTemplateTree T gI depth 0),
      Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L e : ℝ)) ≤
        Hh * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + C₀)
    (ι : ℕ × (N.E → ℕ)) (v : N.V) (de : DemAssign N a)
    (se : SupAssign N (fun e => ι.1 + ι.2 e)) :
    (adaptiveTree_to_outerRealization (ratTemplateTree T gI depth 0) hle hbd).K ι v de se =
      if (∀ e : N.E, N.supSrc e = v →
            (splitFinAdd (se e).1).1 = selEndAt v se (N.every_vertex_has_edge v).choose) ∧
          (∀ e : N.E, N.supDst e = v →
            (splitFinAdd (se e).2).1 = selEndAt v se (N.every_vertex_has_edge v).choose)
      then kval T gI (streamsOf a ι v de se) v depth 0 0 0 else 0 := by
  classical
  have hsel0 : ∀ L : TreeLeaf (ratTemplateTree T gI depth 0),
      TreeLeaf.selCode L = List.ofFn (fun k => decide
        (selEndAt v se (N.every_vertex_has_edge v).choose k = 1)) ↔
      TreeLeaf.selCode L = (streamsOf a ι v de se).selFrom 0 := by
    intro L
    rw [selFrom_zero]
    constructor <;> intro h <;> rw [h] <;> apply List.ext_getElem <;> simp [streamsOf]
  have hpay0 : ∀ L : TreeLeaf (ratTemplateTree T gI depth 0),
      TreeLeaf.payWidths L = ι.2 ↔
        ∀ e, 0 + TreeLeaf.payWidths L e = (streamsOf a ι v de se).payLen e := by
    intro L
    simp only [zero_add, streamsOf]
    exact ⟨fun h e => congrFun h e, fun h => funext h⟩
  dsimp only [adaptiveTree_to_outerRealization]
  split_ifs with hAgree hLeaf
  · obtain ⟨hs, hp⟩ := hLeaf.choose_spec
    rw [kval_eq_evalPay T gI (streamsOf a ι v de se) v depth 0 0 0 (Nat.zero_le _) hLeaf.choose
      ((hsel0 _).mp hs) ((hpay0 _).mp hp)]
    congr 1
    · refine Prod.ext (funext fun i => funext fun k => ?_) (funext fun i => funext fun k => ?_)
      all_goals
        simp only [PathStreams.demAt, streamsOf]
        split_ifs with hk
        · rw [bz_decide_eq_one]
        · rfl
    · funext e
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
      all_goals
        have hk : (k : ℕ) < ι.2 e := lt_of_lt_of_eq k.2 (congrFun hp e)
        simp only [PathStreams.payAt, streamsOf, Pi.zero_apply, zero_add]
        rw [dif_pos hk, bz_decide_eq_one]
        rfl
  · rw [kval_eq_zero T gI (streamsOf a ι v de se) v depth 0 0 0 (Nat.zero_le _)]
    rintro ⟨L, hs, hp⟩
    exact hLeaf ⟨L, (hsel0 L).mpr hs, (hpay0 L).mpr hp⟩
  · rfl

end KConn


section Record

/-- Little-endian value of the `len` bits of `y` starting at `off`. -/
def fval (y : ℕ → Bool) (off len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, if y (off + i) then 2 ^ i else 0

/-- Fixed field widths of a level record: `kb` bits per grid index, `bj` branch bits, `bs`
selector-length bits, `bS` payload-length bits, `ib` increment bits, `sm`/`Sm` selector/payload
window cells, `dm` demand-window bits. -/
structure RecWidths where
  kb : ℕ
  bj : ℕ
  bs : ℕ
  bS : ℕ
  ib : ℕ
  sm : ℕ
  Sm : ℕ
  dm : ℕ

namespace RecWidths

variable (W : RecWidths) (nE nI : ℕ)

/-- Offset of the branch field (the `gE` field, `nE` blocks of `kb` bits, starts at `0`). -/
def oJ : ℕ := nE * W.kb
/-- Offset of the selector-length field. -/
def oS : ℕ := W.oJ nE + W.bj
/-- Offset of the payload-length fields (`nE` blocks of `bS` bits). -/
def oSS : ℕ := W.oS nE + W.bs
/-- Offset of the increment fields (`nE` blocks of `ib` bits). -/
def oInc : ℕ := W.oSS nE + nE * W.bS
/-- Offset of the selector window (`sm` cells `(val, mark)`). -/
def oSel : ℕ := W.oInc nE + nE * W.ib
/-- Offset of the source-end payload windows (`nE` blocks of `Sm` cells). -/
def oPS : ℕ := W.oSel nE + 2 * W.sm
/-- Offset of the destination-end payload windows. -/
def oPD : ℕ := W.oPS nE + nE * (2 * W.Sm)
/-- Offset of the source-end demand windows (`nI` blocks of `dm` bits). -/
def oDS : ℕ := W.oPD nE + nE * (2 * W.Sm)
/-- Offset of the destination-end demand windows. -/
def oDD : ℕ := W.oDS nE + nI * W.dm
/-- Total record-check arity. -/
def arity : ℕ := W.oDD nE nI + nI * W.dm

end RecWidths

variable {N : WireNetworkSpec} {H' : ℝ} (T : RatS1Template N H')

/-- Index of an edge. -/
noncomputable abbrev eIdx (N : WireNetworkSpec) : N.E ≃ Fin (Fintype.card N.E) :=
  Fintype.equivFin N.E

/-- Index of a demand. -/
noncomputable abbrev iIdx (N : WireNetworkSpec) : N.I ≃ Fin (Fintype.card N.I) :=
  Fintype.equivFin N.I

/-- Decoded `gE` field of a record input `y`. -/
noncomputable def recGE (W : RecWidths) (y : ℕ → Bool) (e : N.E) : ℕ :=
  fval y ((eIdx N e : ℕ) * W.kb) W.kb

/-- Demand arguments read from the record windows. -/
noncomputable def recDem (W : RecWidths) (d : N.I → ℕ) (y : ℕ → Bool) : DemAssign N d :=
  (fun i k => bz (y (W.oDS (Fintype.card N.E) + (iIdx N i : ℕ) * W.dm + k)),
   fun i k => bz (y (W.oDD (Fintype.card N.E) (Fintype.card N.I) + (iIdx N i : ℕ) * W.dm + k)))

/-- Payload arguments read from the record windows (`val` bits of the cells). -/
noncomputable def recPay (W : RecWidths) (S : N.E → ℕ) (y : ℕ → Bool) : SupAssign N S :=
  fun e =>
    (fun k => bz (y (W.oPS (Fintype.card N.E) + (eIdx N e : ℕ) * (2 * W.Sm) + 2 * k)),
     fun k => bz (y (W.oPD (Fintype.card N.E) + (eIdx N e : ℕ) * (2 * W.Sm) + 2 * k)))

/-- The level-record check at grid index `gE`: the branch field is a valid branch `j`, its code
is the selector window prefix with no end mark, the length/increment fields are `s j`, `S j`,
`S j + s j`, all payloads fit (end marks of the source-end windows), and `F j v = 1` on the
windows. -/
def RecCore (v : N.V) (gI : N.I → Fin T.KI) (W : RecWidths) (y : ℕ → Bool)
    (gE : N.E → Fin T.KE) : Prop :=
  ∃ hj : fval y (W.oJ (Fintype.card N.E)) W.bj < Fintype.card (T.impl (gE, gI)).ι,
    let j := (Fintype.equivFin (T.impl (gE, gI)).ι).symm ⟨_, hj⟩
    (∀ k < T.s (gE, gI) j, (T.code (gE, gI) j).getD k false =
        y (W.oSel (Fintype.card N.E) + 2 * k) ∧
        y (W.oSel (Fintype.card N.E) + 2 * k + 1) = false) ∧
      fval y (W.oS (Fintype.card N.E)) W.bs = T.s (gE, gI) j ∧
      (∀ e, fval y (W.oSS (Fintype.card N.E) + (eIdx N e : ℕ) * W.bS) W.bS =
        (T.impl (gE, gI)).S j e) ∧
      (∀ e, fval y (W.oInc (Fintype.card N.E) + (eIdx N e : ℕ) * W.ib) W.ib =
        (T.impl (gE, gI)).S j e + T.s (gE, gI) j) ∧
      (∀ e, ∀ k < (T.impl (gE, gI)).S j e,
        y (W.oPS (Fintype.card N.E) + (eIdx N e : ℕ) * (2 * W.Sm) + 2 * k + 1) = false) ∧
      (T.impl (gE, gI)).F j v (recDem W (T.d_vec gI) y)
        (recPay W ((T.impl (gE, gI)).S j) y) = 1

/-- The level-record check at vertex `v` for fixed `gI`, as a proposition on the record input
`y`: the `gE` field is a valid grid index and `RecCore` holds there. -/
def RecProp (v : N.V) (gI : N.I → Fin T.KI) (W : RecWidths) (y : ℕ → Bool) : Prop :=
  ∃ hg : ∀ e, recGE W y e < T.KE, RecCore T v gI W y (fun e => ⟨recGE W y e, hg e⟩)

lemma recProp_iff_exists (v : N.V) (gI : N.I → Fin T.KI) (W : RecWidths) (y : ℕ → Bool) :
    RecProp T v gI W y ↔
      ∃ gE : N.E → Fin T.KE, (∀ e, (gE e : ℕ) = recGE W y e) ∧ RecCore T v gI W y gE := by
  constructor
  · rintro ⟨hg, hc⟩
    exact ⟨_, fun _ => rfl, hc⟩
  · rintro ⟨gE, hgE, hc⟩
    have hg : ∀ e, recGE W y e < T.KE := fun e => hgE e ▸ (gE e).2
    have heq : (fun e => (⟨recGE W y e, hg e⟩ : Fin T.KE)) = gE :=
      funext fun e => Fin.ext (hgE e).symm
    exact ⟨hg, heq ▸ hc⟩

/-- The record check as a fixed Boolean function of arity `W.arity`. -/
noncomputable def recCheck (v : N.V) (gI : N.I → Fin T.KI) (W : RecWidths) :
    (Fin (W.arity (Fintype.card N.E) (Fintype.card N.I)) → Bool) → Bool :=
  fun x => @decide (RecProp T v gI W (fun k =>
    if h : k < W.arity (Fintype.card N.E) (Fintype.card N.I) then x ⟨k, h⟩ else false))
    (Classical.propDecidable _)

lemma recCheck_iff (v : N.V) (gI : N.I → Fin T.KI) (W : RecWidths)
    (x : Fin (W.arity (Fintype.card N.E) (Fintype.card N.I)) → Bool) :
    recCheck T v gI W x = true ↔ RecProp T v gI W (fun k =>
      if h : k < W.arity (Fintype.card N.E) (Fintype.card N.I) then x ⟨k, h⟩ else false) := by
  unfold recCheck
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

end Record


section Trace

/-- Decoded contents of one level record: branch index, selector length, payload lengths and
counter increments. -/
structure RecVals (N : WireNetworkSpec) where
  jn : ℕ
  s : ℕ
  S : N.E → ℕ
  inc : N.E → ℕ

instance {N : WireNetworkSpec} : Inhabited (RecVals N) :=
  ⟨⟨0, 0, fun _ => 0, fun _ => 0⟩⟩

variable {N : WireNetworkSpec}

/-- Selector offset before level-record `t`: `σ₀ + ∑_{t ≤ t' < n} s t'`. -/
def recσ (σ₀ n : ℕ) (rec : ℕ → RecVals N) (t : ℕ) : ℕ :=
  σ₀ + ∑ t' ∈ Finset.Ico t n, (rec t').s

/-- Payload offsets before level-record `t`. -/
def recO (o₀ : N.E → ℕ) (n : ℕ) (rec : ℕ → RecVals N) (t : ℕ) : N.E → ℕ :=
  fun e => o₀ e + ∑ t' ∈ Finset.Ico t n, (rec t').S e

/-- Running supply vector before level-record `t`. -/
def recV (v₀ : N.E → ℕ) (n : ℕ) (rec : ℕ → RecVals N) (t : ℕ) : N.E → ℕ :=
  fun e => v₀ e + ∑ t' ∈ Finset.Ico t n, (rec t').inc e

lemma recσ_self (σ₀ n : ℕ) (rec : ℕ → RecVals N) : recσ σ₀ n rec n = σ₀ := by
  simp [recσ]

lemma recO_self (o₀ : N.E → ℕ) (n : ℕ) (rec : ℕ → RecVals N) : recO o₀ n rec n = o₀ := by
  funext e; simp [recO]

lemma recV_self (v₀ : N.E → ℕ) (n : ℕ) (rec : ℕ → RecVals N) : recV v₀ n rec n = v₀ := by
  funext e; simp [recV]

lemma sum_Ico_succ_top' (f : ℕ → ℕ) {t n : ℕ} (h : t ≤ n) :
    ∑ t' ∈ Finset.Ico t (n + 1), f t' = f n + ∑ t' ∈ Finset.Ico t n, f t' := by
  rw [Finset.sum_Ico_succ_top h, add_comm]

lemma recσ_succ (σ₀ n : ℕ) (rec : ℕ → RecVals N) {t : ℕ} (h : t ≤ n) :
    recσ σ₀ (n + 1) rec t = recσ (σ₀ + (rec n).s) n rec t := by
  simp only [recσ, sum_Ico_succ_top' _ h, Nat.add_assoc]

lemma recO_succ (o₀ : N.E → ℕ) (n : ℕ) (rec : ℕ → RecVals N) {t : ℕ} (h : t ≤ n) :
    recO o₀ (n + 1) rec t = recO (fun e => o₀ e + (rec n).S e) n rec t := by
  funext e; simp only [recO, sum_Ico_succ_top' (fun t' => (rec t').S e) h, Nat.add_assoc]

lemma recV_succ (v₀ : N.E → ℕ) (n : ℕ) (rec : ℕ → RecVals N) {t : ℕ} (h : t ≤ n) :
    recV v₀ (n + 1) rec t = recV (fun e => v₀ e + (rec n).inc e) n rec t := by
  funext e; simp only [recV, sum_Ico_succ_top' (fun t' => (rec t').inc e) h, Nat.add_assoc]

lemma recσ_congr {σ₀ n t : ℕ} {rec rec' : ℕ → RecVals N}
    (h : ∀ t', t ≤ t' → t' < n → rec t' = rec' t') : recσ σ₀ n rec t = recσ σ₀ n rec' t := by
  unfold recσ
  congr 1
  exact Finset.sum_congr rfl fun t' ht' => by
    rw [Finset.mem_Ico] at ht'; rw [h t' ht'.1 ht'.2]

lemma recO_congr {o₀ : N.E → ℕ} {n t : ℕ} {rec rec' : ℕ → RecVals N}
    (h : ∀ t', t ≤ t' → t' < n → rec t' = rec' t') : recO o₀ n rec t = recO o₀ n rec' t := by
  funext e
  unfold recO
  congr 1
  exact Finset.sum_congr rfl fun t' ht' => by
    rw [Finset.mem_Ico] at ht'; rw [h t' ht'.1 ht'.2]

lemma recV_congr {v₀ : N.E → ℕ} {n t : ℕ} {rec rec' : ℕ → RecVals N}
    (h : ∀ t', t ≤ t' → t' < n → rec t' = rec' t') : recV v₀ n rec t = recV v₀ n rec' t := by
  funext e
  unfold recV
  congr 1
  exact Finset.sum_congr rfl fun t' ht' => by
    rw [Finset.mem_Ico] at ht'; rw [h t' ht'.1 ht'.2]

variable {H' : ℝ} (T : RatS1Template N H') (gI : N.I → Fin T.KI)

/-- Record `r` is the correct record of level-record index `t` at running vector `vv`,
selector offset `σ` and payload offsets `o`: it encodes the unique admissible branch `j`,
its lengths/increments, and the branch factor is `1`. -/
def LevelAt (D : PathStreams N) (v : N.V) (vv : N.E → ℕ) (σ : ℕ) (o : N.E → ℕ) (t : ℕ)
    (r : RecVals N) : Prop :=
  ∃ j : (T.impl (ratTemplatePickGE T vv, gI)).ι,
    StepOK T gI D (ratTemplatePickGE T vv) σ o j ∧
      r.jn = (Fintype.equivFin _ j : ℕ) ∧ r.s = T.s (ratTemplatePickGE T vv, gI) j ∧
      (∀ e, r.S e = (T.impl (ratTemplatePickGE T vv, gI)).S j e) ∧
      (∀ e, r.inc e = (T.impl (ratTemplatePickGE T vv, gI)).S j e +
        T.s (ratTemplatePickGE T vv, gI) j) ∧
      (T.impl (ratTemplatePickGE T vv, gI)).F j v (D.demLvl (T.d_vec gI) t)
        (D.payAt o _) = 1

lemma LevelAt.unique {D : PathStreams N} {v : N.V} {vv : N.E → ℕ} {σ : ℕ} {o : N.E → ℕ}
    {t : ℕ} {r r' : RecVals N} (h : LevelAt T gI D v vv σ o t r)
    (h' : LevelAt T gI D v vv σ o t r') : r = r' := by
  obtain ⟨j, hj, h1, h2, h3, h4, _⟩ := h
  obtain ⟨j', hj', h1', h2', h3', h4', _⟩ := h'
  obtain rfl := StepOK.unique T gI hj hj'
  cases r
  cases r'
  simp only at h1 h2 h3 h4 h1' h2' h3' h4'
  congr
  · rw [h1, h1']
  · rw [h2, h2']
  · funext e; rw [h3, h3']
  · funext e; rw [h4, h4']

/-- All level records `t < n` are correct (relative to base offsets `v₀ σ₀ o₀`). -/
def LevelsOK (D : PathStreams N) (v : N.V) (v₀ : N.E → ℕ) (σ₀ : ℕ) (o₀ : N.E → ℕ) (n : ℕ)
    (rec : ℕ → RecVals N) : Prop :=
  ∀ t < n, LevelAt T gI D v (recV v₀ n rec (t + 1)) (recσ σ₀ n rec (t + 1))
    (recO o₀ n rec (t + 1)) t (rec t)

/-- The selector and payload streams are consumed exactly. -/
def FinalOK (D : PathStreams N) (σ₀ : ℕ) (o₀ : N.E → ℕ) (n : ℕ) (rec : ℕ → RecVals N) :
    Prop :=
  recσ σ₀ n rec 0 = D.selLen ∧ ∀ e, recO o₀ n rec 0 e = D.payLen e

lemma zmod2_mul_eq_one {a b : ZMod 2} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  have key : ∀ a b : ZMod 2, a * b = 1 → a = 1 ∧ b = 1 := by decide
  exact key a b h

/-- Correct records force `kval = 1`. -/
theorem kval_eq_one_of_levels (D : PathStreams N) (v : N.V) :
    ∀ (n : ℕ) (v₀ : N.E → ℕ) (σ₀ : ℕ) (o₀ : N.E → ℕ) (rec : ℕ → RecVals N),
      LevelsOK T gI D v v₀ σ₀ o₀ n rec → FinalOK D σ₀ o₀ n rec →
      kval T gI D v n v₀ σ₀ o₀ = 1
  | 0, v₀, σ₀, o₀, rec, _, hF => by
    obtain ⟨hσ, ho⟩ := hF
    simp only [recσ, recO, Finset.Ico_self, Finset.sum_empty, add_zero] at hσ ho
    simp only [kval]
    rw [if_pos ⟨hσ, ho⟩]
  | n + 1, v₀, σ₀, o₀, rec, hL, hF => by
    have hn := hL n (Nat.lt_succ_self n)
    rw [recV_self, recσ_self, recO_self] at hn
    obtain ⟨j, hj, _, hs, hS, hinc, hFj⟩ := hn
    have hex : ∃ j, StepOK T gI D (ratTemplatePickGE T v₀) σ₀ o₀ j := ⟨j, hj⟩
    have hch : hex.choose = j := StepOK.unique T gI hex.choose_spec hj
    rw [kval, dif_pos hex, hch, hFj, one_mul]
    have hv : (fun e => v₀ e + ((T.impl (ratTemplatePickGE T v₀, gI)).S j e +
        T.s (ratTemplatePickGE T v₀, gI) j)) = fun e => v₀ e + (rec n).inc e := by
      funext e; rw [hinc e]
    have hσ' : σ₀ + T.s (ratTemplatePickGE T v₀, gI) j = σ₀ + (rec n).s := by rw [hs]
    have ho : (fun e => o₀ e + (T.impl (ratTemplatePickGE T v₀, gI)).S j e) =
        fun e => o₀ e + (rec n).S e := by
      funext e; rw [hS e]
    rw [hv, hσ', ho]
    refine kval_eq_one_of_levels D v n _ _ _ rec (fun t ht => ?_) ?_
    · have h := hL t (Nat.lt_succ_of_lt ht)
      rwa [recV_succ _ _ _ ht, recσ_succ _ _ _ ht, recO_succ _ _ _ ht] at h
    · obtain ⟨h1, h2⟩ := hF
      refine ⟨?_, fun e => ?_⟩
      · rw [← recσ_succ _ _ _ (Nat.zero_le n)]; exact h1
      · rw [← recO_succ _ _ _ (Nat.zero_le n)]; exact h2 e

/-- `kval = 1` yields correct records. -/
theorem levels_of_kval_eq_one (D : PathStreams N) (v : N.V) :
    ∀ (n : ℕ) (v₀ : N.E → ℕ) (σ₀ : ℕ) (o₀ : N.E → ℕ),
      kval T gI D v n v₀ σ₀ o₀ = 1 →
      ∃ rec : ℕ → RecVals N, LevelsOK T gI D v v₀ σ₀ o₀ n rec ∧ FinalOK D σ₀ o₀ n rec
  | 0, v₀, σ₀, o₀, hk => by
    simp only [kval] at hk
    split_ifs at hk with hc
    · refine ⟨fun _ => default, fun t ht => absurd ht (Nat.not_lt_zero t), ?_⟩
      obtain ⟨hσ, ho⟩ := hc
      refine ⟨by simp [recσ, hσ], fun e => by simp [recO, ho e]⟩
    · exact absurd hk (by decide)
  | n + 1, v₀, σ₀, o₀, hk => by
    rw [kval] at hk
    split_ifs at hk with hex
    · obtain ⟨hFj, hrest⟩ := zmod2_mul_eq_one hk
      obtain ⟨rec', hL', hF'⟩ := levels_of_kval_eq_one D v n _ _ _ hrest
      set gE := ratTemplatePickGE T v₀ with hgE
      set j := hex.choose with hjdef
      let r : RecVals N := ⟨(Fintype.equivFin _ j : ℕ), T.s (gE, gI) j,
        fun e => (T.impl (gE, gI)).S j e, fun e => (T.impl (gE, gI)).S j e + T.s (gE, gI) j⟩
      let rcd : ℕ → RecVals N := fun t => if t = n then r else rec' t
      have hrec : ∀ t', t' < n → rcd t' = rec' t' := fun t' ht' => by
        simp only [rcd, if_neg (Nat.ne_of_lt ht')]
      have hrn : rcd n = r := by simp only [rcd, if_pos rfl]
      have hcσ : ∀ t ≤ n, recσ σ₀ (n + 1) rcd t = recσ (σ₀ + T.s (gE, gI) j) n rec' t :=
        fun t ht => by
          rw [recσ_succ _ _ _ ht, hrn]
          exact recσ_congr fun t' _ h => hrec t' h
      have hcO : ∀ t ≤ n, recO o₀ (n + 1) rcd t =
          recO (fun e => o₀ e + (T.impl (gE, gI)).S j e) n rec' t := fun t ht => by
        rw [recO_succ _ _ _ ht, hrn]
        exact recO_congr fun t' _ h => hrec t' h
      have hcV : ∀ t ≤ n, recV v₀ (n + 1) rcd t =
          recV (fun e => v₀ e + ((T.impl (gE, gI)).S j e + T.s (gE, gI) j)) n rec' t :=
        fun t ht => by
          rw [recV_succ _ _ _ ht, hrn]
          exact recV_congr fun t' _ h => hrec t' h
      refine ⟨rcd, fun t ht => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
        · rw [hcV _ ht, hcσ _ ht, hcO _ ht, hrec t ht]
          exact hL' t ht
        · rw [recV_self, recσ_self, recO_self, hrn]
          exact ⟨j, hex.choose_spec, rfl, rfl, fun _ => rfl, fun _ => rfl, hFj⟩
      · obtain ⟨h1, h2⟩ := hF'
        exact ⟨by rw [hcσ 0 (Nat.zero_le n)]; exact h1,
          fun e => by rw [hcO 0 (Nat.zero_le n)]; exact h2 e⟩
    · exact absurd hk (by decide)

/-- Correct records are unique. -/
theorem levels_unique {D : PathStreams N} {v : N.V} {v₀ : N.E → ℕ} {σ₀ : ℕ}
    {o₀ : N.E → ℕ} {n : ℕ} {rec rec' : ℕ → RecVals N}
    (h : LevelsOK T gI D v v₀ σ₀ o₀ n rec) (h' : LevelsOK T gI D v v₀ σ₀ o₀ n rec') :
    ∀ t < n, rec t = rec' t := by
  have key : ∀ m, ∀ t, n ≤ t + 1 + m → t < n → rec t = rec' t := by
    intro m
    induction m with
    | zero =>
      intro t ht htn
      have ht' : t + 1 = n := by omega
      have h1 := h t htn
      have h2 := h' t htn
      rw [ht', recV_self, recσ_self, recO_self] at h1 h2
      exact LevelAt.unique T gI h1 h2
    | succ m ih =>
      intro t ht htn
      by_cases hlast : n ≤ t + 1 + m
      · exact ih t hlast htn
      have heq : ∀ t', t + 1 ≤ t' → t' < n → rec t' = rec' t' :=
        fun t' h1 h2 => ih t' (by omega) h2
      have h1 := h t htn
      have h2 := h' t htn
      rw [recV_congr heq, recσ_congr heq, recO_congr heq] at h1
      exact LevelAt.unique T gI h1 h2
  exact fun t ht => key n t (by omega) ht

end Trace


section Bridge

variable {N : WireNetworkSpec} {H' : ℝ} (T : RatS1Template N H') (gI : N.I → Fin T.KI)

/-- The record widths bound all template lengths. -/
def WidthsOK (W : RecWidths) : Prop :=
  (∀ p j, T.s p j ≤ W.sm) ∧ (∀ p j e, (T.impl p).S j e ≤ W.Sm) ∧
    ∀ gI' i, T.d_vec gI' i ≤ W.dm

/-- Hypotheses describing a record input `y` read from consistent wires: the decoded fields
are `r`, the `gE` field is the grid pick of `vv`, the windows show the streams `D` at offsets
`σ`/`o`, and the demand windows show level `t`. -/
structure RecInput (W : RecWidths) (D : PathStreams N) (v : N.V) (vv : N.E → ℕ) (σ : ℕ)
    (o : N.E → ℕ) (t : ℕ) (r : RecVals N) (y : ℕ → Bool) : Prop where
  hσ : σ ≤ D.selLen
  ho : ∀ e, o e ≤ D.payLen e
  hGE : ∀ e, recGE W y e = (ratTemplatePickGE T vv e : ℕ)
  hJ : fval y (W.oJ (Fintype.card N.E)) W.bj = r.jn
  hS : fval y (W.oS (Fintype.card N.E)) W.bs = r.s
  hSS : ∀ e, fval y (W.oSS (Fintype.card N.E) + (eIdx N e : ℕ) * W.bS) W.bS = r.S e
  hInc : ∀ e, fval y (W.oInc (Fintype.card N.E) + (eIdx N e : ℕ) * W.ib) W.ib = r.inc e
  hselV : ∀ k < W.sm, y (W.oSel (Fintype.card N.E) + 2 * k) =
    (decide (σ + k < D.selLen) && D.sel (σ + k))
  hselM : ∀ k < W.sm, y (W.oSel (Fintype.card N.E) + 2 * k + 1) = decide (σ + k = D.selLen)
  hpM : ∀ e, ∀ k < W.Sm, y (W.oPS (Fintype.card N.E) + (eIdx N e : ℕ) * (2 * W.Sm) + 2 * k + 1) =
    decide (o e + k = D.payLen e)
  hpS : ∀ e, N.supSrc e = v → ∀ k < W.Sm,
    y (W.oPS (Fintype.card N.E) + (eIdx N e : ℕ) * (2 * W.Sm) + 2 * k) =
      (decide (o e + k < D.payLen e) && D.payS e (o e + k))
  hpD : ∀ e, N.supDst e = v → ∀ k < W.Sm,
    y (W.oPD (Fintype.card N.E) + (eIdx N e : ℕ) * (2 * W.Sm) + 2 * k) =
      (decide (o e + k < D.payLen e) && D.payD e (o e + k))
  hdS : ∀ i, N.demSrc i = v → ∀ k < T.d_vec gI i,
    y (W.oDS (Fintype.card N.E) + (iIdx N i : ℕ) * W.dm + k) = D.demU i (t * T.d_vec gI i + k)
  hdD : ∀ i, N.demDst i = v → ∀ k < T.d_vec gI i,
    y (W.oDD (Fintype.card N.E) (Fintype.card N.I) + (iIdx N i : ℕ) * W.dm + k) =
      D.demW i (t * T.d_vec gI i + k)

lemma le_of_marks_false {σ s L : ℕ} (hσ : σ ≤ L)
    (hm : ∀ k < s, decide (σ + k = L) = false) : σ + s ≤ L := by
  by_contra h
  have := hm (L - σ) (by omega)
  simp only [decide_eq_false_iff_not] at this
  omega

/-- The record check at the grid pick of `vv` is exactly `LevelAt`. -/
theorem recCore_iff_levelAt {W : RecWidths} (hW : WidthsOK T W) {D : PathStreams N}
    {v : N.V} {vv : N.E → ℕ} {σ : ℕ} {o : N.E → ℕ} {t : ℕ} {r : RecVals N} {y : ℕ → Bool}
    (hy : RecInput T gI W D v vv σ o t r y) :
    RecCore T v gI W y (ratTemplatePickGE T vv) ↔ LevelAt T gI D v vv σ o t r := by
  -- the factor `F` only sees the windows through incident endpoints
  have hFeq : ∀ j : (T.impl (ratTemplatePickGE T vv, gI)).ι,
      (∀ e, o e + (T.impl (ratTemplatePickGE T vv, gI)).S j e ≤ D.payLen e) →
      (T.impl (ratTemplatePickGE T vv, gI)).F j v (recDem W (T.d_vec gI) y)
          (recPay W ((T.impl (ratTemplatePickGE T vv, gI)).S j) y) =
        (T.impl (ratTemplatePickGE T vv, gI)).F j v (D.demLvl (T.d_vec gI) t)
          (D.payAt o _) := by
    intro j hfit
    rw [(T.impl _).localDem j v (recDem W (T.d_vec gI) y).1 (recDem W (T.d_vec gI) y).2
      (D.demLvl (T.d_vec gI) t).1 (D.demLvl (T.d_vec gI) t).2 _
      (fun i hi => funext fun k => by
        simp only [recDem, PathStreams.demLvl]
        rw [hy.hdS i hi k k.2])
      (fun i hi => funext fun k => by
        simp only [recDem, PathStreams.demLvl]
        rw [hy.hdD i hi k k.2])]
    apply (T.impl _).localSup
    · intro e he
      funext k
      have hk : (k : ℕ) < W.Sm := lt_of_lt_of_le k.2 (hW.2.1 _ _ _)
      have hlt : o e + k < D.payLen e := by have := hfit e; omega
      simp only [recPay, PathStreams.payAt]
      rw [hy.hpS e he k hk, decide_eq_true hlt, Bool.true_and]
    · intro e he
      funext k
      have hk : (k : ℕ) < W.Sm := lt_of_lt_of_le k.2 (hW.2.1 _ _ _)
      have hlt : o e + k < D.payLen e := by have := hfit e; omega
      simp only [recPay, PathStreams.payAt]
      rw [hy.hpD e he k hk, decide_eq_true hlt, Bool.true_and]
  constructor
  · rintro ⟨hj, hcode, hs, hSS, hInc, hfit, hF⟩
    set j := (Fintype.equivFin (T.impl (ratTemplatePickGE T vv, gI)).ι).symm ⟨_, hj⟩ with hjdef
    have hsj := hW.1 (ratTemplatePickGE T vv, gI) j
    have hle : σ + T.s (ratTemplatePickGE T vv, gI) j ≤ D.selLen :=
      le_of_marks_false hy.hσ fun k hk => by
        rw [← hy.hselM k (by omega)]; exact (hcode k hk).2
    have hfitAll : ∀ e, o e + (T.impl (ratTemplatePickGE T vv, gI)).S j e ≤ D.payLen e :=
      fun e => le_of_marks_false (hy.ho e) fun k hk => by
        rw [← hy.hpM e k (lt_of_lt_of_le hk (hW.2.1 _ j e))]; exact hfit e k hk
    refine ⟨j, ⟨hle, fun k hk => ?_, hfitAll⟩, ?_, ?_, fun e => ?_, fun e => ?_, ?_⟩
    · rw [(hcode k hk).1, hy.hselV k (by omega), decide_eq_true (by omega), Bool.true_and]
    · rw [← hy.hJ, hjdef, Equiv.apply_symm_apply]
    · rw [← hy.hS, hs]
    · rw [← hy.hSS e, hSS e]
    · rw [← hy.hInc e, hInc e]
    · rw [← hFeq j hfitAll]; exact hF
  · rintro ⟨j, ⟨hle, hcodeEq, hfitAll⟩, hjn, hs, hSS, hInc, hF⟩
    have hj : fval y (W.oJ (Fintype.card N.E)) W.bj <
        Fintype.card (T.impl (ratTemplatePickGE T vv, gI)).ι := by
      rw [hy.hJ, hjn]; exact (Fintype.equivFin _ j).2
    have hjj : (Fintype.equivFin (T.impl (ratTemplatePickGE T vv, gI)).ι).symm ⟨_, hj⟩ = j := by
      rw [Equiv.symm_apply_eq]
      exact Fin.ext (by simp only; rw [hy.hJ, hjn])
    refine ⟨hj, ?_⟩
    simp only
    rw [hjj]
    have hsj := hW.1 (ratTemplatePickGE T vv, gI) j
    refine ⟨fun k hk => ⟨?_, ?_⟩, by rw [hy.hS, hs], fun e => by rw [hy.hSS e, hSS e],
      fun e => by rw [hy.hInc e, hInc e], fun e k hk => ?_, ?_⟩
    · rw [hcodeEq k hk, hy.hselV k (by omega), decide_eq_true (by omega), Bool.true_and]
    · rw [hy.hselM k (by omega), decide_eq_false_iff_not]; omega
    · rw [hy.hpM e k (lt_of_lt_of_le hk (hW.2.1 _ j e)), decide_eq_false_iff_not]
      have := hfitAll e; omega
    · rw [hFeq j hfitAll]; exact hF

end Bridge

end Superlinear.CompressionBridge
