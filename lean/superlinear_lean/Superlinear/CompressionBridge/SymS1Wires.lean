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

public import Superlinear.CompressionBridge.SymS1Layout

/-!
# Symbolic `S1` Template Kernel Wire Correctness (`compression.md §§1, 8`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

namespace S1Inst

variable {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'} (I : S1Inst T)

/-! ## Private arithmetic helpers -/

private lemma mul_add_lt_mul {a b c d : ℕ} (ha : a < c) (hb : b < d) : a * d + b < c * d := by
  calc a * d + b < a * d + d := Nat.add_lt_add_left hb (a * d)
    _ = (a + 1) * d := by rw [Nat.add_one_mul]
    _ ≤ c * d := Nat.mul_le_mul_right d ha

private lemma pairSlot_add_le {n : ℕ} (base sz k : ℕ) (hk : k < n) (s : Bool) :
    base + (2 * k + s.toNat) * sz + sz ≤ base + 2 * n * sz := by
  have h1 : 2 * k + s.toNat + 1 ≤ 2 * n := by cases s <;> simp <;> omega
  have h2 : (2 * k + s.toNat) * sz + sz = (2 * k + s.toNat + 1) * sz := by ring
  have h3 : (2 * k + s.toNat + 1) * sz ≤ 2 * n * sz := Nat.mul_le_mul_right sz h1
  omega

private lemma pairSlot_disjoint {α : Type*} {n : ℕ} (idx : α ≃ Fin n) (base sz : ℕ)
    {a₁ a₂ : α} {s₁ s₂ : Bool} (hne : (a₁, s₁) ≠ (a₂, s₂)) :
    (base + (2 * (idx a₁ : ℕ) + s₁.toNat) * sz) + sz ≤
        base + (2 * (idx a₂ : ℕ) + s₂.toNat) * sz ∨
      (base + (2 * (idx a₂ : ℕ) + s₂.toNat) * sz) + sz ≤
        base + (2 * (idx a₁ : ℕ) + s₁.toNat) * sz := by
  set k₁ := 2 * (idx a₁ : ℕ) + s₁.toNat
  set k₂ := 2 * (idx a₂ : ℕ) + s₂.toNat
  have hkne : k₁ ≠ k₂ := by
    intro heq
    have hs1 : s₁.toNat < 2 := by cases s₁ <;> simp
    have hs2 : s₂.toNat < 2 := by cases s₂ <;> simp
    have hidx : (idx a₁ : ℕ) = (idx a₂ : ℕ) := by omega
    have hs : s₁.toNat = s₂.toNat := by omega
    have ha : a₁ = a₂ := idx.injective (Fin.ext hidx)
    have hsb : s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp_all
    exact hne (Prod.ext ha hsb)
  rcases lt_or_gt_of_ne hkne with hlt | hlt
  · left
    have h1 : (k₁ + 1) * sz ≤ k₂ * sz := Nat.mul_le_mul_right sz hlt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · right
    have h1 : (k₂ + 1) * sz ≤ k₁ * sz := Nat.mul_le_mul_right sz hlt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega

private lemma div_eq_of_mul_add {a b B : ℕ} (hb : b < B) : (a * B + b) / B = a := by
  have hB : 0 < B := Nat.zero_lt_of_lt hb
  rw [Nat.mul_comm a B, Nat.mul_add_div hB, Nat.div_eq_of_lt hb, Nat.add_zero]

private lemma mod_eq_of_mul_add {a b B : ℕ} (hb : b < B) : (a * B + b) % B = b := by
  rw [Nat.mul_comm a B, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private lemma idx_symm_div {α : Type*} {n : ℕ} (idx : α ≃ Fin n) (a : α) {r B : ℕ}
    (hr : r < B) (h : ((idx a : ℕ) * B + r) / B < n) :
    idx.symm ⟨((idx a : ℕ) * B + r) / B, h⟩ = a := by
  have hfin : (⟨((idx a : ℕ) * B + r) / B, h⟩ : Fin n) = idx a :=
    Fin.ext (div_eq_of_mul_add hr)
  rw [hfin, Equiv.symm_apply_apply]

/-! ## 1. Region ordering and pairwise disjointness -/

lemma nIn_le_recOff (t : ℕ) : I.nIn ≤ I.recOff t :=
  Nat.le_add_right I.nIn (t * I.recSize)

lemma recOff_le_cOff {t : ℕ} (ht : t ≤ I.depth) : I.recOff t ≤ I.cOff := by
  unfold recOff cOff
  exact Nat.add_le_add_left (Nat.mul_le_mul_right I.recSize ht) I.nIn

lemma recOff_add_recSize_le_cOff {t : ℕ} (ht : t < I.depth) :
    I.recOff t + I.recSize ≤ I.cOff := by
  unfold recOff cOff
  have h : (t + 1) * I.recSize ≤ I.depth * I.recSize := Nat.mul_le_mul_right I.recSize ht
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

lemma recOff_add_lt_cOff {t k : ℕ} (ht : t < I.depth) (hk : k < I.recSize) :
    I.recOff t + k < I.cOff :=
  lt_of_lt_of_le (Nat.add_lt_add_left hk (I.recOff t)) (I.recOff_add_recSize_le_cOff ht)

lemma nIn_le_cOff : I.nIn ≤ I.cOff :=
  Nat.le_add_right I.nIn (I.depth * I.recSize)

lemma cOff_add_cntSize : I.cOff + I.cntSize = I.sOff := rfl

lemma cOff_le_sOff : I.cOff ≤ I.sOff :=
  Nat.le_add_right I.cOff I.cntSize

lemma selGrid_gOff : I.selGrid.gOff = I.sOff := rfl

lemma sOff_add_selGrid_size : I.sOff + I.selGrid.size = I.pOff := rfl

lemma sOff_le_pOff : I.sOff ≤ I.pOff :=
  Nat.le_add_right I.sOff I.selGrid.size

lemma payGrid_size (e : N.E) (side : Bool) : (I.payGrid e side).size = I.paySize := rfl

lemma pOff_le_payGrid_gOff (e : N.E) (side : Bool) : I.pOff ≤ (I.payGrid e side).gOff :=
  Nat.le_add_right I.pOff _

lemma payGrid_gOff_add_size_le_dOff (e : N.E) (side : Bool) :
    (I.payGrid e side).gOff + (I.payGrid e side).size ≤ I.dOff := by
  rw [I.payGrid_size e side]
  exact pairSlot_add_le I.pOff I.paySize (eIdx N e : ℕ) (eIdx N e).2 side

lemma payGrid_disjoint {e₁ e₂ : N.E} {s₁ s₂ : Bool} (hne : (e₁, s₁) ≠ (e₂, s₂)) :
    (I.payGrid e₁ s₁).gOff + (I.payGrid e₁ s₁).size ≤ (I.payGrid e₂ s₂).gOff ∨
      (I.payGrid e₂ s₂).gOff + (I.payGrid e₂ s₂).size ≤ (I.payGrid e₁ s₁).gOff := by
  rw [I.payGrid_size e₁ s₁, I.payGrid_size e₂ s₂]
  exact pairSlot_disjoint (eIdx N) I.pOff I.paySize hne

lemma pOff_le_dOff : I.pOff ≤ I.dOff :=
  Nat.le_add_right I.pOff _

lemma dOff_le_padOff (i : N.I) (side : Bool) : I.dOff ≤ I.padOff i side :=
  Nat.le_add_right I.dOff _

lemma padOff_add_padSize_le_zOff (i : N.I) (side : Bool) :
    I.padOff i side + I.padSize ≤ I.zOff :=
  pairSlot_add_le I.dOff I.padSize (iIdx N i : ℕ) (iIdx N i).2 side

lemma pad_disjoint {i₁ i₂ : N.I} {s₁ s₂ : Bool} (hne : (i₁, s₁) ≠ (i₂, s₂)) :
    I.padOff i₁ s₁ + I.padSize ≤ I.padOff i₂ s₂ ∨
      I.padOff i₂ s₂ + I.padSize ≤ I.padOff i₁ s₁ :=
  pairSlot_disjoint (iIdx N) I.dOff I.padSize hne

lemma dOff_le_zOff : I.dOff ≤ I.zOff :=
  Nat.le_add_right I.dOff _

lemma zOff_add_payMax : I.zOff + I.payMax = I.total := rfl

lemma zOff_le_total : I.zOff ≤ I.total :=
  Nat.le_add_right I.zOff I.payMax

lemma nIn_le_sOff : I.nIn ≤ I.sOff := le_trans I.nIn_le_cOff I.cOff_le_sOff
lemma nIn_le_pOff : I.nIn ≤ I.pOff := le_trans I.nIn_le_sOff I.sOff_le_pOff
lemma nIn_le_dOff : I.nIn ≤ I.dOff := le_trans I.nIn_le_pOff I.pOff_le_dOff
lemma nIn_le_zOff : I.nIn ≤ I.zOff := le_trans I.nIn_le_dOff I.dOff_le_zOff
lemma nIn_le_total : I.nIn ≤ I.total := le_trans I.nIn_le_zOff I.zOff_le_total
lemma cOff_le_pOff : I.cOff ≤ I.pOff := le_trans I.cOff_le_sOff I.sOff_le_pOff
lemma cOff_le_dOff : I.cOff ≤ I.dOff := le_trans I.cOff_le_pOff I.pOff_le_dOff
lemma cOff_le_zOff : I.cOff ≤ I.zOff := le_trans I.cOff_le_dOff I.dOff_le_zOff
lemma cOff_le_total : I.cOff ≤ I.total := le_trans I.cOff_le_zOff I.zOff_le_total
lemma sOff_le_dOff : I.sOff ≤ I.dOff := le_trans I.sOff_le_pOff I.pOff_le_dOff
lemma sOff_le_zOff : I.sOff ≤ I.zOff := le_trans I.sOff_le_dOff I.dOff_le_zOff
lemma sOff_le_total : I.sOff ≤ I.total := le_trans I.sOff_le_zOff I.zOff_le_total
lemma pOff_le_zOff : I.pOff ≤ I.zOff := le_trans I.pOff_le_dOff I.dOff_le_zOff
lemma pOff_le_total : I.pOff ≤ I.total := le_trans I.pOff_le_zOff I.zOff_le_total
lemma dOff_le_total : I.dOff ≤ I.total := le_trans I.dOff_le_zOff I.zOff_le_total

lemma nIn_add_numHid : I.nIn + I.numHid = I.total := by
  unfold numHid
  have h := I.nIn_le_total
  omega

/-! ## 2. Gadget side conditions -/

lemma supInc_iff_mem_incSupEnds (e : N.E) (side : Bool) :
    I.supInc e side ↔ (e, side) ∈ incSupEnds N I.v := by
  rw [mem_incSupEnds]
  cases side <;> simp [supInc]

lemma supInc_refEnd : I.supInc (refEnd N I.v).1 (refEnd N I.v).2 := by
  unfold refEnd supInc
  have hspec := (N.every_vertex_has_edge I.v).choose_spec
  by_cases hsrc : N.supSrc (N.every_vertex_has_edge I.v).choose = I.v
  · simp [hsrc]
  · have hdst : N.supDst (N.every_vertex_has_edge I.v).choose = I.v := by
      rcases hspec with h1 | h1
      · exact absurd h1 hsrc
      · exact h1
    simp [hsrc, hdst]

lemma refEnd_mem_incSupEnds : refEnd N I.v ∈ incSupEnds N I.v :=
  (I.supInc_iff_mem_incSupEnds _ _).mp I.supInc_refEnd

lemma selGrid_R : 1 ≤ I.selGrid.R := by
  simp [selGrid]

lemma selGrid_smax_lt : I.selGrid.smax < I.selGrid.S := by
  simp [selGrid]

lemma selGrid_srcLen_lt : I.selGrid.srcLen < I.selGrid.S := by
  simp [selGrid]

lemma selGrid_src_lt_nIn {k : ℕ} (hk : k < I.selGrid.srcLen) :
    I.selGrid.srcOff + k < I.nIn := by
  have hk' : k < I.ι.1 + I.ι.2 (refEnd N I.v).1 := by
    change k < I.ι.1 at hk
    omega
  exact supEndOff_lt I.refEnd_mem_incSupEnds hk'

lemma selGrid_srcOut :
    ∀ k < I.selGrid.srcLen,
      I.selGrid.srcOff + k < I.selGrid.gOff ∨
        I.selGrid.gOff + I.selGrid.size ≤ I.selGrid.srcOff + k := fun _ hk =>
  Or.inl (lt_of_lt_of_le (I.selGrid_src_lt_nIn hk) I.nIn_le_sOff)

lemma selGrid_sh_in_rec {b t : ℕ} (hb : b < I.selGrid.R - 1) (ht : t < I.selGrid.sb) :
    I.nIn ≤ I.selGrid.shOff + b * I.selGrid.shStr + t ∧
      I.selGrid.shOff + b * I.selGrid.shStr + t < I.cOff := by
  change b < I.depth at hb
  change t < I.P.W.bs at ht
  have hk : I.rS + t < I.recSize := by unfold rS recSize; omega
  have hlt := I.recOff_add_lt_cOff hb hk
  have heq : I.selGrid.shOff + b * I.selGrid.shStr + t = I.recOff b + (I.rS + t) := by
    unfold selGrid recOff
    dsimp only
    omega
  rw [heq]
  exact ⟨le_trans (I.nIn_le_recOff b) (Nat.le_add_right _ _), hlt⟩

lemma selGrid_shOut :
    ∀ b < I.selGrid.R - 1, ∀ t < I.selGrid.sb,
      I.selGrid.shOff + b * I.selGrid.shStr + t < I.selGrid.gOff ∨
        I.selGrid.gOff + I.selGrid.size ≤ I.selGrid.shOff + b * I.selGrid.shStr + t :=
  fun _ hb _ ht =>
    Or.inl (lt_of_lt_of_le (I.selGrid_sh_in_rec hb ht).2 I.cOff_le_sOff)

lemma selGrid_sh_eq (w : List Bool) (b : ℕ) :
    I.selGrid.sh w b = bitsVal w (I.recOff b + I.rS) I.P.W.bs := by
  unfold GridParams.sh selGrid recOff
  dsimp only
  congr 1
  omega

lemma payGrid_R (e : N.E) (side : Bool) : 1 ≤ (I.payGrid e side).R := by
  simp [payGrid]

lemma payGrid_smax_lt (e : N.E) (side : Bool) :
    (I.payGrid e side).smax < (I.payGrid e side).S := by
  simp [payGrid, Spay]

lemma payGrid_srcLen_lt (e : N.E) (side : Bool) :
    (I.payGrid e side).srcLen < (I.payGrid e side).S := by
  have hle : I.ι.2 e ≤ I.payMax :=
    Finset.le_sup (f := I.ι.2) (Finset.mem_univ e)
  simp only [payGrid, Spay]
  omega

lemma payGrid_src_lt_nIn (e : N.E) (side : Bool) (hinc : I.supInc e side) {k : ℕ}
    (hk : k < (I.payGrid e side).srcLen) :
    (I.payGrid e side).srcOff + k < I.nIn := by
  simp only [payGrid, hinc, ↓reduceIte] at hk ⊢
  have hlt := supEndOff_lt (a := I.a) ((I.supInc_iff_mem_incSupEnds e side).mp hinc)
    (Nat.add_lt_add_left hk I.ι.1)
  have heq : supEndOff N I.v I.a I.ι (e, side) + I.ι.1 + k =
      supEndOff N I.v I.a I.ι (e, side) + (I.ι.1 + k) := by omega
  rwa [heq]

lemma payGrid_src_ge_zOff (e : N.E) (side : Bool) (hinc : ¬ I.supInc e side) {k : ℕ}
    (hk : k < (I.payGrid e side).srcLen) :
    I.zOff ≤ (I.payGrid e side).srcOff + k ∧ (I.payGrid e side).srcOff + k < I.total := by
  have hle : I.ι.2 e ≤ I.payMax :=
    Finset.le_sup (f := I.ι.2) (Finset.mem_univ e)
  simp only [payGrid, hinc, ↓reduceIte] at hk ⊢
  change k < I.ι.2 e at hk
  exact ⟨Nat.le_add_right _ _, by unfold total; omega⟩

lemma payGrid_srcOut (e : N.E) (side : Bool) :
    ∀ k < (I.payGrid e side).srcLen,
      (I.payGrid e side).srcOff + k < (I.payGrid e side).gOff ∨
        (I.payGrid e side).gOff + (I.payGrid e side).size ≤ (I.payGrid e side).srcOff + k := by
  intro k hk
  by_cases hinc : I.supInc e side
  · left
    exact lt_of_lt_of_le (I.payGrid_src_lt_nIn e side hinc hk)
      (le_trans I.nIn_le_pOff (I.pOff_le_payGrid_gOff e side))
  · right
    exact le_trans (I.payGrid_gOff_add_size_le_dOff e side)
      (le_trans I.dOff_le_zOff (I.payGrid_src_ge_zOff e side hinc hk).1)

lemma payGrid_sh_in_rec (e : N.E) (side : Bool) {b t : ℕ}
    (hb : b < (I.payGrid e side).R - 1) (ht : t < (I.payGrid e side).sb) :
    I.nIn ≤ (I.payGrid e side).shOff + b * (I.payGrid e side).shStr + t ∧
      (I.payGrid e side).shOff + b * (I.payGrid e side).shStr + t < I.cOff := by
  change b < I.depth at hb
  change t < I.P.W.bS at ht
  have hmul : (eIdx N e : ℕ) * I.P.W.bS + t < nE (N := N) * I.P.W.bS :=
    mul_add_lt_mul (eIdx N e).2 ht
  have hk : I.rSS + (eIdx N e : ℕ) * I.P.W.bS + t < I.recSize := by
    unfold rSS recSize
    omega
  have hlt := I.recOff_add_lt_cOff hb hk
  have heq : (I.payGrid e side).shOff + b * (I.payGrid e side).shStr + t =
      I.recOff b + (I.rSS + (eIdx N e : ℕ) * I.P.W.bS + t) := by
    unfold payGrid recOff
    dsimp only
    omega
  rw [heq]
  exact ⟨le_trans (I.nIn_le_recOff b) (Nat.le_add_right _ _), hlt⟩

lemma payGrid_shOut (e : N.E) (side : Bool) :
    ∀ b < (I.payGrid e side).R - 1, ∀ t < (I.payGrid e side).sb,
      (I.payGrid e side).shOff + b * (I.payGrid e side).shStr + t < (I.payGrid e side).gOff ∨
        (I.payGrid e side).gOff + (I.payGrid e side).size ≤
          (I.payGrid e side).shOff + b * (I.payGrid e side).shStr + t :=
  fun _ hb _ ht =>
    Or.inl (lt_of_lt_of_le (I.payGrid_sh_in_rec e side hb ht).2
      (le_trans I.cOff_le_pOff (I.pOff_le_payGrid_gOff e side)))

lemma payGrid_sh_eq (e : N.E) (side : Bool) (w : List Bool) (b : ℕ) :
    (I.payGrid e side).sh w b =
      bitsVal w (I.recOff b + I.rSS + (eIdx N e : ℕ) * I.P.W.bS) I.P.W.bS := by
  unfold GridParams.sh payGrid recOff
  dsimp only
  congr 1
  omega

lemma a_le_padSize (i : N.I) (hle : ∀ i, I.a i ≤ I.depth * T.d_vec I.gI i) :
    I.a i ≤ I.padSize := by
  have h1 : I.a i ≤ I.depth * T.d_vec I.gI i := hle i
  have h2 : T.d_vec I.gI i ≤ I.P.W.dm := I.P.hW.2.2 I.gI i
  have h3 : I.depth * T.d_vec I.gI i ≤ I.depth * I.P.W.dm := Nat.mul_le_mul_left I.depth h2
  have h4 : I.depth * I.P.W.dm ≤ (I.depth + 1) * I.P.W.dm :=
    Nat.mul_le_mul_right I.P.W.dm (Nat.le_succ I.depth)
  exact le_trans h1 (le_trans h3 h4)

lemma padCons_len_le (i : N.I) (side : Bool)
    (hle : ∀ i, I.a i ≤ I.depth * T.d_vec I.gI i) :
    (if I.demInc i side then I.a i else 0) ≤ I.padSize := by
  split_ifs
  · exact I.a_le_padSize i hle
  · exact Nat.zero_le _

lemma demOff_add_lt_nIn (i : N.I) (side : Bool) (hinc : I.demInc i side) {k : ℕ}
    (hk : k < I.a i) : I.demOff i side + k < I.nIn := by
  cases side
  · exact demSrcOff_lt hinc hk
  · exact demDstOff_lt hinc hk

lemma cntLayout_in_addr (b : ℕ) :
    I.cntLayout.inOff + b * I.cntLayout.inStr = I.recOff (b + 1) + I.rInc := by
  unfold cntLayout recOff
  dsimp only
  ring

/-! ## 3. `recAddr` field lemmas -/

private lemma recWidths_mono (W : RecWidths) (nE nI : ℕ) :
    W.oJ nE ≤ W.oS nE ∧ W.oS nE ≤ W.oSS nE ∧ W.oSS nE ≤ W.oInc nE ∧
      W.oInc nE ≤ W.oSel nE ∧ W.oSel nE ≤ W.oPS nE ∧ W.oPS nE ≤ W.oPD nE ∧
      W.oPD nE ≤ W.oDS nE ∧ W.oDS nE ≤ W.oDD nE nI ∧ W.oDD nE nI ≤ W.arity nE nI := by
  dsimp only [RecWidths.arity, RecWidths.oDD, RecWidths.oDS, RecWidths.oPD, RecWidths.oPS,
    RecWidths.oSel, RecWidths.oInc, RecWidths.oSS, RecWidths.oS]
  omega

lemma recAddr_gE (e : Fin (nE (N := N))) (i : ℕ) (hi : i < I.P.W.kb) :
    I.recAddr ((e : ℕ) * I.P.W.kb + i) =
      (I.cOff + (I.Wc - 1) * (I.CS + 2) +
        (pickOut I.cc e ⟨i, I.P.hkb ▸ hi⟩ : ℕ), I.Wc * (I.CS + 2)) := by
  have hlt : (e : ℕ) * I.P.W.kb + i < I.P.W.oJ (nE (N := N)) := mul_add_lt_mul e.2 hi
  have hdiv : ((e : ℕ) * I.P.W.kb + i) / I.P.W.kb = (e : ℕ) := div_eq_of_mul_add hi
  have hmod : ((e : ℕ) * I.P.W.kb + i) % I.P.W.kb = i := mod_eq_of_mul_add hi
  have h1 : ((e : ℕ) * I.P.W.kb + i) / I.P.W.kb < I.cc.nE := by rw [hdiv]; exact e.2
  have h2 : ((e : ℕ) * I.P.W.kb + i) % I.P.W.kb < pickKB I.cc := by
    rw [hmod]; exact I.P.hkb ▸ hi
  unfold recAddr
  rw [if_pos hlt, dif_pos ⟨h1, h2⟩]
  have he : (⟨((e : ℕ) * I.P.W.kb + i) / I.P.W.kb, h1⟩ : Fin I.cc.nE) = e := Fin.ext hdiv
  have hi' : (⟨((e : ℕ) * I.P.W.kb + i) % I.P.W.kb, h2⟩ : Fin (pickKB I.cc)) =
      ⟨i, I.P.hkb ▸ hi⟩ := Fin.ext hmod
  rw [he, hi']

lemma recAddr_J (i : ℕ) (hi : i < I.P.W.bj) :
    I.recAddr (I.P.W.oJ (nE (N := N)) + i) = (I.nIn + i, I.recSize) := by
  have hS : I.P.W.oS (nE (N := N)) = I.P.W.oJ (nE (N := N)) + I.P.W.bj := rfl
  have h1 : ¬ I.P.W.oJ (nE (N := N)) + i < I.P.W.oJ (nE (N := N)) := by omega
  have h2 : I.P.W.oJ (nE (N := N)) + i < I.P.W.oS (nE (N := N)) := by rw [hS]; omega
  unfold recAddr
  rw [if_neg h1, if_pos h2]
  simp

lemma recAddr_S (i : ℕ) (hi : i < I.P.W.bs) :
    I.recAddr (I.P.W.oS (nE (N := N)) + i) = (I.nIn + I.rS + i, I.recSize) := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have hSS : I.P.W.oSS (nE (N := N)) = I.P.W.oS (nE (N := N)) + I.P.W.bs := rfl
  have h1 : ¬ I.P.W.oS (nE (N := N)) + i < I.P.W.oJ (nE (N := N)) := by omega
  have h2 : ¬ I.P.W.oS (nE (N := N)) + i < I.P.W.oS (nE (N := N)) := by omega
  have h3 : I.P.W.oS (nE (N := N)) + i < I.P.W.oSS (nE (N := N)) := by rw [hSS]; omega
  unfold recAddr
  rw [if_neg h1, if_neg h2, if_pos h3]
  simp

lemma recAddr_SS (e : Fin (nE (N := N))) (i : ℕ) (hi : i < I.P.W.bS) :
    I.recAddr (I.P.W.oSS (nE (N := N)) + (e : ℕ) * I.P.W.bS + i) =
      (I.nIn + I.rSS + (e : ℕ) * I.P.W.bS + i, I.recSize) := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have hlt : (e : ℕ) * I.P.W.bS + i < nE (N := N) * I.P.W.bS := mul_add_lt_mul e.2 hi
  have hInc : I.P.W.oInc (nE (N := N)) = I.P.W.oSS (nE (N := N)) + nE (N := N) * I.P.W.bS := rfl
  have h1 : ¬ I.P.W.oSS (nE (N := N)) + (e : ℕ) * I.P.W.bS + i <
      I.P.W.oJ (nE (N := N)) := by omega
  have h2 : ¬ I.P.W.oSS (nE (N := N)) + (e : ℕ) * I.P.W.bS + i <
      I.P.W.oS (nE (N := N)) := by omega
  have h3 : ¬ I.P.W.oSS (nE (N := N)) + (e : ℕ) * I.P.W.bS + i <
      I.P.W.oSS (nE (N := N)) := by omega
  have h4 : I.P.W.oSS (nE (N := N)) + (e : ℕ) * I.P.W.bS + i <
      I.P.W.oInc (nE (N := N)) := by rw [hInc]; omega
  unfold recAddr
  rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
  exact Prod.ext (by omega) rfl

lemma recAddr_Inc (e : Fin (nE (N := N))) (i : ℕ) (hi : i < I.P.W.ib) :
    I.recAddr (I.P.W.oInc (nE (N := N)) + (e : ℕ) * I.P.W.ib + i) =
      (I.nIn + I.rInc + (e : ℕ) * I.P.W.ib + i, I.recSize) := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have hlt : (e : ℕ) * I.P.W.ib + i < nE (N := N) * I.P.W.ib := mul_add_lt_mul e.2 hi
  have hSel : I.P.W.oSel (nE (N := N)) = I.P.W.oInc (nE (N := N)) + nE (N := N) * I.P.W.ib := rfl
  have h1 : ¬ I.P.W.oInc (nE (N := N)) + (e : ℕ) * I.P.W.ib + i <
      I.P.W.oJ (nE (N := N)) := by omega
  have h2 : ¬ I.P.W.oInc (nE (N := N)) + (e : ℕ) * I.P.W.ib + i <
      I.P.W.oS (nE (N := N)) := by omega
  have h3 : ¬ I.P.W.oInc (nE (N := N)) + (e : ℕ) * I.P.W.ib + i <
      I.P.W.oSS (nE (N := N)) := by omega
  have h4 : ¬ I.P.W.oInc (nE (N := N)) + (e : ℕ) * I.P.W.ib + i <
      I.P.W.oInc (nE (N := N)) := by omega
  have h5 : I.P.W.oInc (nE (N := N)) + (e : ℕ) * I.P.W.ib + i <
      I.P.W.oSel (nE (N := N)) := by rw [hSel]; omega
  unfold recAddr
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
  exact Prod.ext (by omega) rfl

lemma recAddr_sel (k : ℕ) (hk : k < I.P.W.sm) (c : ℕ) (hc : c < 2) :
    I.recAddr (I.P.W.oSel (nE (N := N)) + 2 * k + c) =
      (I.selGrid.gOff + (I.selGrid.S + k) * I.selGrid.cs + c, I.selGrid.S * I.selGrid.cs) := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have hPS : I.P.W.oPS (nE (N := N)) = I.P.W.oSel (nE (N := N)) + 2 * I.P.W.sm := rfl
  have h1 : ¬ I.P.W.oSel (nE (N := N)) + 2 * k + c < I.P.W.oJ (nE (N := N)) := by omega
  have h2 : ¬ I.P.W.oSel (nE (N := N)) + 2 * k + c < I.P.W.oS (nE (N := N)) := by omega
  have h3 : ¬ I.P.W.oSel (nE (N := N)) + 2 * k + c < I.P.W.oSS (nE (N := N)) := by omega
  have h4 : ¬ I.P.W.oSel (nE (N := N)) + 2 * k + c < I.P.W.oInc (nE (N := N)) := by omega
  have h5 : ¬ I.P.W.oSel (nE (N := N)) + 2 * k + c < I.P.W.oSel (nE (N := N)) := by omega
  have h6 : I.P.W.oSel (nE (N := N)) + 2 * k + c < I.P.W.oPS (nE (N := N)) := by
    rw [hPS]; omega
  unfold recAddr
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
  have hp : I.P.W.oSel (nE (N := N)) + 2 * k + c - I.P.W.oSel (nE (N := N)) = k * 2 + c := by
    omega
  dsimp only
  rw [hp, div_eq_of_mul_add hc, mod_eq_of_mul_add hc]

lemma recAddr_PS (e : N.E) (k : ℕ) (hk : k < I.P.W.Sm) (c : ℕ) (hc : c < 2) :
    I.recAddr (I.P.W.oPS (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c) =
      ((I.payGrid e false).gOff + (I.Spay + k) * (I.P.W.bS + 3) + c,
        I.Spay * (I.P.W.bS + 3)) := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have hr : 2 * k + c < 2 * I.P.W.Sm := by omega
  have he2 : (eIdx N e : ℕ) < nE (N := N) := (eIdx N e).2
  have hlt : (eIdx N e : ℕ) * (2 * I.P.W.Sm) + (2 * k + c) < nE (N := N) * (2 * I.P.W.Sm) :=
    mul_add_lt_mul he2 hr
  have hPD : I.P.W.oPD (nE (N := N)) =
      I.P.W.oPS (nE (N := N)) + nE (N := N) * (2 * I.P.W.Sm) := rfl
  have h1 : ¬ I.P.W.oPS (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.oJ (nE (N := N)) := by omega
  have h2 : ¬ I.P.W.oPS (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.oS (nE (N := N)) := by omega
  have h3 : ¬ I.P.W.oPS (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.oSS (nE (N := N)) := by omega
  have h4 : ¬ I.P.W.oPS (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.oInc (nE (N := N)) := by omega
  have h5 : ¬ I.P.W.oPS (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.oSel (nE (N := N)) := by omega
  have h6 : ¬ I.P.W.oPS (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.oPS (nE (N := N)) := by omega
  have h7 : I.P.W.oPS (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.oPD (nE (N := N)) := by rw [hPD]; omega
  unfold recAddr
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]
  have hp : I.P.W.oPS (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c -
      I.P.W.oPS (nE (N := N)) = (eIdx N e : ℕ) * (2 * I.P.W.Sm) + (2 * k + c) := by omega
  dsimp only
  rw [hp]
  have hltE : ((eIdx N e : ℕ) * (2 * I.P.W.Sm) + (2 * k + c)) / (2 * I.P.W.Sm) <
      nE (N := N) := by
    rw [div_eq_of_mul_add hr]; exact he2
  rw [dif_pos hltE, idx_symm_div (eIdx N) e hr hltE, mod_eq_of_mul_add hr,
    show (2 * k + c) / 2 = k by omega, show (2 * k + c) % 2 = c by omega]

lemma recAddr_PD (e : N.E) (k : ℕ) (hk : k < I.P.W.Sm) (c : ℕ) (hc : c < 2) :
    I.recAddr (I.P.W.oPD (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c) =
      ((I.payGrid e true).gOff + (I.Spay + k) * (I.P.W.bS + 3) + c,
        I.Spay * (I.P.W.bS + 3)) := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have hr : 2 * k + c < 2 * I.P.W.Sm := by omega
  have he2 : (eIdx N e : ℕ) < nE (N := N) := (eIdx N e).2
  have hlt : (eIdx N e : ℕ) * (2 * I.P.W.Sm) + (2 * k + c) < nE (N := N) * (2 * I.P.W.Sm) :=
    mul_add_lt_mul he2 hr
  have hDS : I.P.W.oDS (nE (N := N)) =
      I.P.W.oPD (nE (N := N)) + nE (N := N) * (2 * I.P.W.Sm) := rfl
  have h1 : ¬ I.P.W.oPD (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.oJ (nE (N := N)) := by omega
  have h2 : ¬ I.P.W.oPD (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.oS (nE (N := N)) := by omega
  have h3 : ¬ I.P.W.oPD (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.oSS (nE (N := N)) := by omega
  have h4 : ¬ I.P.W.oPD (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.oInc (nE (N := N)) := by omega
  have h5 : ¬ I.P.W.oPD (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.oSel (nE (N := N)) := by omega
  have h6 : ¬ I.P.W.oPD (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.oPS (nE (N := N)) := by omega
  have h7 : ¬ I.P.W.oPD (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.oPD (nE (N := N)) := by omega
  have h8 : I.P.W.oPD (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.oDS (nE (N := N)) := by rw [hDS]; omega
  unfold recAddr
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_pos h8]
  have hp : I.P.W.oPD (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c -
      I.P.W.oPD (nE (N := N)) = (eIdx N e : ℕ) * (2 * I.P.W.Sm) + (2 * k + c) := by omega
  dsimp only
  rw [hp]
  have hltE : ((eIdx N e : ℕ) * (2 * I.P.W.Sm) + (2 * k + c)) / (2 * I.P.W.Sm) <
      nE (N := N) := by
    rw [div_eq_of_mul_add hr]; exact he2
  rw [dif_pos hltE, idx_symm_div (eIdx N) e hr hltE, mod_eq_of_mul_add hr,
    show (2 * k + c) / 2 = k by omega, show (2 * k + c) % 2 = c by omega]

lemma recAddr_DS (i : N.I) (k : ℕ) (hk : k < I.P.W.dm) :
    I.recAddr (I.P.W.oDS (nE (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k) =
      (I.padOff i false + k, T.d_vec I.gI i) := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have hi2 : (iIdx N i : ℕ) < nI (N := N) := (iIdx N i).2
  have hlt : (iIdx N i : ℕ) * I.P.W.dm + k < nI (N := N) * I.P.W.dm := mul_add_lt_mul hi2 hk
  have hDD : I.P.W.oDD (nE (N := N)) (nI (N := N)) =
      I.P.W.oDS (nE (N := N)) + nI (N := N) * I.P.W.dm := rfl
  have h1 : ¬ I.P.W.oDS (nE (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oJ (nE (N := N)) := by omega
  have h2 : ¬ I.P.W.oDS (nE (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oS (nE (N := N)) := by omega
  have h3 : ¬ I.P.W.oDS (nE (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oSS (nE (N := N)) := by omega
  have h4 : ¬ I.P.W.oDS (nE (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oInc (nE (N := N)) := by omega
  have h5 : ¬ I.P.W.oDS (nE (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oSel (nE (N := N)) := by omega
  have h6 : ¬ I.P.W.oDS (nE (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oPS (nE (N := N)) := by omega
  have h7 : ¬ I.P.W.oDS (nE (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oPD (nE (N := N)) := by omega
  have h8 : ¬ I.P.W.oDS (nE (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oDS (nE (N := N)) := by omega
  have h9 : I.P.W.oDS (nE (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oDD (nE (N := N)) (nI (N := N)) := by rw [hDD]; omega
  unfold recAddr
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8,
    if_pos h9]
  have hp : I.P.W.oDS (nE (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k -
      I.P.W.oDS (nE (N := N)) = (iIdx N i : ℕ) * I.P.W.dm + k := by omega
  dsimp only
  rw [hp]
  have hltI : ((iIdx N i : ℕ) * I.P.W.dm + k) / I.P.W.dm < nI (N := N) := by
    rw [div_eq_of_mul_add hk]; exact hi2
  rw [dif_pos hltI, dif_pos hltI, idx_symm_div (iIdx N) i hk hltI, mod_eq_of_mul_add hk]

lemma recAddr_DD (i : N.I) (k : ℕ) (hk : k < I.P.W.dm) :
    I.recAddr (I.P.W.oDD (nE (N := N)) (nI (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k) =
      (I.padOff i true + k, T.d_vec I.gI i) := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have hi2 : (iIdx N i : ℕ) < nI (N := N) := (iIdx N i).2
  have h1 : ¬ I.P.W.oDD (nE (N := N)) (nI (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oJ (nE (N := N)) := by omega
  have h2 : ¬ I.P.W.oDD (nE (N := N)) (nI (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oS (nE (N := N)) := by omega
  have h3 : ¬ I.P.W.oDD (nE (N := N)) (nI (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oSS (nE (N := N)) := by omega
  have h4 : ¬ I.P.W.oDD (nE (N := N)) (nI (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oInc (nE (N := N)) := by omega
  have h5 : ¬ I.P.W.oDD (nE (N := N)) (nI (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oSel (nE (N := N)) := by omega
  have h6 : ¬ I.P.W.oDD (nE (N := N)) (nI (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oPS (nE (N := N)) := by omega
  have h7 : ¬ I.P.W.oDD (nE (N := N)) (nI (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oPD (nE (N := N)) := by omega
  have h8 : ¬ I.P.W.oDD (nE (N := N)) (nI (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oDS (nE (N := N)) := by omega
  have h9 : ¬ I.P.W.oDD (nE (N := N)) (nI (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.oDD (nE (N := N)) (nI (N := N)) := by omega
  unfold recAddr
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8,
    if_neg h9]
  have hp : I.P.W.oDD (nE (N := N)) (nI (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k -
      I.P.W.oDD (nE (N := N)) (nI (N := N)) = (iIdx N i : ℕ) * I.P.W.dm + k := by omega
  dsimp only
  rw [hp]
  have hltI : ((iIdx N i : ℕ) * I.P.W.dm + k) / I.P.W.dm < nI (N := N) := by
    rw [div_eq_of_mul_add hk]; exact hi2
  rw [dif_pos hltI, dif_pos hltI, idx_symm_div (iIdx N) i hk hltI, mod_eq_of_mul_add hk]

/-! ## 4. Record input reads and decoded values -/

/-- Padded record input vector of length `W.arity nE nI` at level `t`. -/
noncomputable def recY (base : ℕ) (w : List Bool) (t : ℕ) : ℕ → Bool :=
  fun k => if h : k < I.P.W.arity (nE (N := N)) (nI (N := N)) then
    (I.recCon base).input w t ⟨k, h⟩ else false

lemma recY_lt (base : ℕ) (w : List Bool) (t k : ℕ)
    (hk : k < I.P.W.arity (nE (N := N)) (nI (N := N))) :
    I.recY base w t k = w.getD ((I.recAddr k).1 + t * (I.recAddr k).2) false := by
  simp [recY, hk, FCon.input, recCon]

lemma recY_gE (base : ℕ) (w : List Bool) (t : ℕ) (e : Fin (nE (N := N))) (i : ℕ)
    (hi : i < I.P.W.kb) :
    I.recY base w t ((e : ℕ) * I.P.W.kb + i) =
      w.getD (I.cOff + (t * I.Wc + (I.Wc - 1)) * (I.CS + 2) +
        (pickOut I.cc e ⟨i, I.P.hkb ▸ hi⟩ : ℕ)) false := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have hk1 : (e : ℕ) * I.P.W.kb + i < I.P.W.oJ (nE (N := N)) := mul_add_lt_mul e.2 hi
  have hk : (e : ℕ) * I.P.W.kb + i < I.P.W.arity (nE (N := N)) (nI (N := N)) := by omega
  rw [I.recY_lt base w t _ hk, I.recAddr_gE e i hi]
  exact congrArg (fun idx => w.getD idx false) (by ring)

lemma recY_J (base : ℕ) (w : List Bool) (t i : ℕ) (hi : i < I.P.W.bj) :
    I.recY base w t (I.P.W.oJ (nE (N := N)) + i) = w.getD (I.recOff t + i) false := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have hS : I.P.W.oS (nE (N := N)) = I.P.W.oJ (nE (N := N)) + I.P.W.bj := rfl
  have hk : I.P.W.oJ (nE (N := N)) + i < I.P.W.arity (nE (N := N)) (nI (N := N)) := by
    have hlt : I.P.W.oJ (nE (N := N)) + i < I.P.W.oS (nE (N := N)) := by rw [hS]; omega
    omega
  rw [I.recY_lt base w t _ hk, I.recAddr_J i hi]
  dsimp only [recOff]
  exact congrArg (fun idx => w.getD idx false) (by ring)

lemma recY_S (base : ℕ) (w : List Bool) (t i : ℕ) (hi : i < I.P.W.bs) :
    I.recY base w t (I.P.W.oS (nE (N := N)) + i) = w.getD (I.recOff t + I.rS + i) false := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have hSS : I.P.W.oSS (nE (N := N)) = I.P.W.oS (nE (N := N)) + I.P.W.bs := rfl
  have hk : I.P.W.oS (nE (N := N)) + i < I.P.W.arity (nE (N := N)) (nI (N := N)) := by
    have hlt : I.P.W.oS (nE (N := N)) + i < I.P.W.oSS (nE (N := N)) := by rw [hSS]; omega
    omega
  rw [I.recY_lt base w t _ hk, I.recAddr_S i hi]
  dsimp only [recOff]
  exact congrArg (fun idx => w.getD idx false) (by ring)

lemma recY_SS (base : ℕ) (w : List Bool) (t : ℕ) (e : Fin (nE (N := N))) (i : ℕ)
    (hi : i < I.P.W.bS) :
    I.recY base w t (I.P.W.oSS (nE (N := N)) + (e : ℕ) * I.P.W.bS + i) =
      w.getD (I.recOff t + I.rSS + (e : ℕ) * I.P.W.bS + i) false := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have hlt := mul_add_lt_mul e.2 hi
  have hInc : I.P.W.oInc (nE (N := N)) = I.P.W.oSS (nE (N := N)) + nE (N := N) * I.P.W.bS := rfl
  have hk : I.P.W.oSS (nE (N := N)) + (e : ℕ) * I.P.W.bS + i <
      I.P.W.arity (nE (N := N)) (nI (N := N)) := by
    have hlt' : I.P.W.oSS (nE (N := N)) + (e : ℕ) * I.P.W.bS + i <
        I.P.W.oInc (nE (N := N)) := by rw [hInc]; omega
    omega
  rw [I.recY_lt base w t _ hk, I.recAddr_SS e i hi]
  dsimp only [recOff]
  exact congrArg (fun idx => w.getD idx false) (by ring)

lemma recY_Inc (base : ℕ) (w : List Bool) (t : ℕ) (e : Fin (nE (N := N))) (i : ℕ)
    (hi : i < I.P.W.ib) :
    I.recY base w t (I.P.W.oInc (nE (N := N)) + (e : ℕ) * I.P.W.ib + i) =
      w.getD (I.recOff t + I.rInc + (e : ℕ) * I.P.W.ib + i) false := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have hlt := mul_add_lt_mul e.2 hi
  have hSel : I.P.W.oSel (nE (N := N)) = I.P.W.oInc (nE (N := N)) + nE (N := N) * I.P.W.ib := rfl
  have hk : I.P.W.oInc (nE (N := N)) + (e : ℕ) * I.P.W.ib + i <
      I.P.W.arity (nE (N := N)) (nI (N := N)) := by
    have hlt' : I.P.W.oInc (nE (N := N)) + (e : ℕ) * I.P.W.ib + i <
        I.P.W.oSel (nE (N := N)) := by rw [hSel]; omega
    omega
  rw [I.recY_lt base w t _ hk, I.recAddr_Inc e i hi]
  dsimp only [recOff]
  exact congrArg (fun idx => w.getD idx false) (by ring)

lemma recY_sel (base : ℕ) (w : List Bool) (t k : ℕ) (hk : k < I.P.W.sm) (c : ℕ)
    (hc : c < 2) :
    I.recY base w t (I.P.W.oSel (nE (N := N)) + 2 * k + c) =
      w.getD (I.selGrid.gOff + ((t + 1) * I.selGrid.S + k) * I.selGrid.cs + c) false := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have hPS : I.P.W.oPS (nE (N := N)) = I.P.W.oSel (nE (N := N)) + 2 * I.P.W.sm := rfl
  have har : I.P.W.oSel (nE (N := N)) + 2 * k + c <
      I.P.W.arity (nE (N := N)) (nI (N := N)) := by
    have hlt : I.P.W.oSel (nE (N := N)) + 2 * k + c < I.P.W.oPS (nE (N := N)) := by
      rw [hPS]; omega
    omega
  rw [I.recY_lt base w t _ har, I.recAddr_sel k hk c hc]
  exact congrArg (fun idx => w.getD idx false) (by ring)

lemma recY_sel_val (base : ℕ) (w : List Bool) (t k : ℕ) (hk : k < I.P.W.sm) :
    I.recY base w t (I.P.W.oSel (nE (N := N)) + 2 * k) =
      w.getD (I.selGrid.gOff + ((t + 1) * I.selGrid.S + k) * I.selGrid.cs) false := by
  simpa using I.recY_sel base w t k hk 0 (by decide)

lemma recY_sel_mark (base : ℕ) (w : List Bool) (t k : ℕ) (hk : k < I.P.W.sm) :
    I.recY base w t (I.P.W.oSel (nE (N := N)) + 2 * k + 1) =
      w.getD (I.selGrid.gOff + ((t + 1) * I.selGrid.S + k) * I.selGrid.cs + 1) false :=
  I.recY_sel base w t k hk 1 (by decide)

lemma recY_PS (base : ℕ) (w : List Bool) (t : ℕ) (e : N.E) (k : ℕ) (hk : k < I.P.W.Sm)
    (c : ℕ) (hc : c < 2) :
    I.recY base w t (I.P.W.oPS (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c) =
      w.getD ((I.payGrid e false).gOff + ((t + 1) * I.Spay + k) * (I.P.W.bS + 3) + c)
        false := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have he2 : (eIdx N e : ℕ) < nE (N := N) := (eIdx N e).2
  have hlt := mul_add_lt_mul he2 (by omega : 2 * k + c < 2 * I.P.W.Sm)
  have hPD : I.P.W.oPD (nE (N := N)) =
      I.P.W.oPS (nE (N := N)) + nE (N := N) * (2 * I.P.W.Sm) := rfl
  have har : I.P.W.oPS (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.arity (nE (N := N)) (nI (N := N)) := by
    have hlt' : I.P.W.oPS (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
        I.P.W.oPD (nE (N := N)) := by rw [hPD]; omega
    omega
  rw [I.recY_lt base w t _ har, I.recAddr_PS e k hk c hc]
  exact congrArg (fun idx => w.getD idx false) (by ring)

lemma recY_PS_val (base : ℕ) (w : List Bool) (t : ℕ) (e : N.E) (k : ℕ)
    (hk : k < I.P.W.Sm) :
    I.recY base w t (I.P.W.oPS (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k) =
      w.getD ((I.payGrid e false).gOff + ((t + 1) * I.Spay + k) * (I.P.W.bS + 3)) false := by
  simpa using I.recY_PS base w t e k hk 0 (by decide)

lemma recY_PS_mark (base : ℕ) (w : List Bool) (t : ℕ) (e : N.E) (k : ℕ)
    (hk : k < I.P.W.Sm) :
    I.recY base w t (I.P.W.oPS (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + 1) =
      w.getD ((I.payGrid e false).gOff + ((t + 1) * I.Spay + k) * (I.P.W.bS + 3) + 1)
        false :=
  I.recY_PS base w t e k hk 1 (by decide)

lemma recY_PD (base : ℕ) (w : List Bool) (t : ℕ) (e : N.E) (k : ℕ) (hk : k < I.P.W.Sm)
    (c : ℕ) (hc : c < 2) :
    I.recY base w t (I.P.W.oPD (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c) =
      w.getD ((I.payGrid e true).gOff + ((t + 1) * I.Spay + k) * (I.P.W.bS + 3) + c)
        false := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have he2 : (eIdx N e : ℕ) < nE (N := N) := (eIdx N e).2
  have hlt := mul_add_lt_mul he2 (by omega : 2 * k + c < 2 * I.P.W.Sm)
  have hDS : I.P.W.oDS (nE (N := N)) =
      I.P.W.oPD (nE (N := N)) + nE (N := N) * (2 * I.P.W.Sm) := rfl
  have har : I.P.W.oPD (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
      I.P.W.arity (nE (N := N)) (nI (N := N)) := by
    have hlt' : I.P.W.oPD (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + c <
        I.P.W.oDS (nE (N := N)) := by rw [hDS]; omega
    omega
  rw [I.recY_lt base w t _ har, I.recAddr_PD e k hk c hc]
  exact congrArg (fun idx => w.getD idx false) (by ring)

lemma recY_PD_val (base : ℕ) (w : List Bool) (t : ℕ) (e : N.E) (k : ℕ)
    (hk : k < I.P.W.Sm) :
    I.recY base w t (I.P.W.oPD (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k) =
      w.getD ((I.payGrid e true).gOff + ((t + 1) * I.Spay + k) * (I.P.W.bS + 3)) false := by
  simpa using I.recY_PD base w t e k hk 0 (by decide)

lemma recY_PD_mark (base : ℕ) (w : List Bool) (t : ℕ) (e : N.E) (k : ℕ)
    (hk : k < I.P.W.Sm) :
    I.recY base w t (I.P.W.oPD (nE (N := N)) + (eIdx N e : ℕ) * (2 * I.P.W.Sm) + 2 * k + 1) =
      w.getD ((I.payGrid e true).gOff + ((t + 1) * I.Spay + k) * (I.P.W.bS + 3) + 1)
        false :=
  I.recY_PD base w t e k hk 1 (by decide)

lemma recY_DS (base : ℕ) (w : List Bool) (t : ℕ) (i : N.I) (k : ℕ) (hk : k < I.P.W.dm) :
    I.recY base w t (I.P.W.oDS (nE (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k) =
      w.getD (I.padOff i false + (t * T.d_vec I.gI i + k)) false := by
  have hm := recWidths_mono I.P.W (nE (N := N)) (nI (N := N))
  have hi2 : (iIdx N i : ℕ) < nI (N := N) := (iIdx N i).2
  have hlt := mul_add_lt_mul hi2 hk
  have hDD : I.P.W.oDD (nE (N := N)) (nI (N := N)) =
      I.P.W.oDS (nE (N := N)) + nI (N := N) * I.P.W.dm := rfl
  have har : I.P.W.oDS (nE (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.arity (nE (N := N)) (nI (N := N)) := by
    have hlt' : I.P.W.oDS (nE (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
        I.P.W.oDD (nE (N := N)) (nI (N := N)) := by rw [hDD]; omega
    omega
  rw [I.recY_lt base w t _ har, I.recAddr_DS i k hk]
  exact congrArg (fun idx => w.getD idx false) (by ring)

lemma recY_DD (base : ℕ) (w : List Bool) (t : ℕ) (i : N.I) (k : ℕ) (hk : k < I.P.W.dm) :
    I.recY base w t (I.P.W.oDD (nE (N := N)) (nI (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k) =
      w.getD (I.padOff i true + (t * T.d_vec I.gI i + k)) false := by
  have hi2 : (iIdx N i : ℕ) < nI (N := N) := (iIdx N i).2
  have hlt := mul_add_lt_mul hi2 hk
  have har' : I.P.W.arity (nE (N := N)) (nI (N := N)) =
      I.P.W.oDD (nE (N := N)) (nI (N := N)) + nI (N := N) * I.P.W.dm := rfl
  have har : I.P.W.oDD (nE (N := N)) (nI (N := N)) + (iIdx N i : ℕ) * I.P.W.dm + k <
      I.P.W.arity (nE (N := N)) (nI (N := N)) := by rw [har']; omega
  rw [I.recY_lt base w t _ har, I.recAddr_DD i k hk]
  exact congrArg (fun idx => w.getD idx false) (by ring)

lemma fval_recY_J (base : ℕ) (w : List Bool) (t : ℕ) :
    fval (I.recY base w t) (I.P.W.oJ (nE (N := N))) I.P.W.bj =
      bitsVal w (I.recOff t) I.P.W.bj := by
  unfold fval bitsVal
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [I.recY_J base w t i (Finset.mem_range.mp hi)]

lemma fval_recY_S (base : ℕ) (w : List Bool) (t : ℕ) :
    fval (I.recY base w t) (I.P.W.oS (nE (N := N))) I.P.W.bs =
      bitsVal w (I.recOff t + I.rS) I.P.W.bs := by
  unfold fval bitsVal
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [I.recY_S base w t i (Finset.mem_range.mp hi)]

lemma fval_recY_SS (base : ℕ) (w : List Bool) (t : ℕ) (e : N.E) :
    fval (I.recY base w t) (I.P.W.oSS (nE (N := N)) + (eIdx N e : ℕ) * I.P.W.bS) I.P.W.bS =
      bitsVal w (I.recOff t + I.rSS + (eIdx N e : ℕ) * I.P.W.bS) I.P.W.bS := by
  unfold fval bitsVal
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [I.recY_SS base w t (eIdx N e) i (Finset.mem_range.mp hi)]

lemma fval_recY_Inc (base : ℕ) (w : List Bool) (t : ℕ) (e : N.E) :
    fval (I.recY base w t) (I.P.W.oInc (nE (N := N)) + (eIdx N e : ℕ) * I.P.W.ib) I.P.W.ib =
      bitsVal w (I.recOff t + I.rInc + (eIdx N e : ℕ) * I.P.W.ib) I.P.W.ib := by
  unfold fval bitsVal
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [I.recY_Inc base w t (eIdx N e) i (Finset.mem_range.mp hi)]

lemma recGE_recY (base : ℕ) (w : List Bool) (t : ℕ) (e : N.E) :
    recGE I.P.W (I.recY base w t) e =
      ∑ i : Fin (pickKB I.cc),
        if w.getD (I.cOff + (t * I.Wc + (I.Wc - 1)) * (I.CS + 2) +
            (pickOut I.cc (eIdx N e) i : ℕ)) false
        then 2 ^ (i : ℕ) else 0 := by
  unfold recGE fval
  have hrange : Finset.range I.P.W.kb = Finset.range (pickKB I.cc) :=
    congrArg Finset.range I.P.hkb
  rw [hrange, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) < I.P.W.kb := I.P.hkb.symm ▸ i.2
  rw [I.recY_gE base w t (eIdx N e) i.1 hi]

end S1Inst

end Superlinear.CompressionBridge
