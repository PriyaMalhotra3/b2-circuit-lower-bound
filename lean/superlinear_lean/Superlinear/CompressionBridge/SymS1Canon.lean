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

public import Superlinear.CompressionBridge.SymS1Wires

/-!
# Canonical Hidden-Bit Witness for Symbolic `S1` Template Kernels (`compression.md §§1, 8`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ## Congruence lemmas for `serialEnc` and `gridFill` -/

lemma serialDown_congr (CS q : ℕ) (F : SerialRule CS q) (R : ℕ)
    {rowIn₁ rowIn₂ : ℕ → Fin q → Bool}
    (h : ∀ b, b + 1 < R → rowIn₁ b = rowIn₂ b) :
    ∀ d ≤ R - 1, serialDown CS q F R rowIn₁ d = serialDown CS q F R rowIn₂ d
  | 0, _ => rfl
  | d + 1, hd => by
    have ih := serialDown_congr CS q F R h d (by omega)
    have hb : R - 1 - (d + 1) + 1 < R := by omega
    dsimp only [serialDown]
    rw [ih, h _ hb]

lemma serialFill_congr (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout)
    {rowIn₁ rowIn₂ : ℕ → Fin q → Bool}
    (h : ∀ b, b + 1 < L.R → rowIn₁ b = rowIn₂ b) (b i : ℕ) :
    serialFill CS q F L rowIn₁ b i = serialFill CS q F L rowIn₂ b i := by
  unfold serialFill
  split_ifs with hb
  · exact congrFun (serialDown_congr CS q F L.R h (L.R - 1 - b) (by omega)) i
  · rfl

lemma serialEnc_congr (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout)
    {rowIn₁ rowIn₂ : ℕ → Fin q → Bool}
    (h : ∀ b, b + 1 < L.R → rowIn₁ b = rowIn₂ b) (idx : ℕ) :
    serialEnc CS q F L rowIn₁ idx = serialEnc CS q F L rowIn₂ idx := by
  unfold serialEnc
  dsimp only
  split_ifs
  · exact congrFun (serialFill_congr CS q F L h _ _) _
  · rfl
  · rfl

lemma gridVMGo_congr (P : GridParams) {src₁ src₂ : ℕ → Bool} {sh₁ sh₂ : ℕ → ℕ}
    (hsrc : ∀ k < P.srcLen, src₁ k = src₂ k) (hsh : ∀ b < P.R - 1, sh₁ b = sh₂ b) :
    ∀ rem m : ℕ, gridVMGo P src₁ sh₁ rem m = gridVMGo P src₂ sh₂ rem m
  | 0, m => by
    dsimp only [gridVMGo]
    by_cases hk : m - (P.R - 1) * P.S < P.srcLen
    · simp [hk, hsrc _ hk]
    · simp [hk]
  | rem + 1, m => by
    dsimp only [gridVMGo]
    by_cases hm : (P.R - 1) * P.S ≤ m
    · rw [if_pos hm, if_pos hm]
      by_cases hk : m - (P.R - 1) * P.S < P.srcLen
      · simp [hk, hsrc _ hk]
      · simp [hk]
    · rw [if_neg hm, if_neg hm]
      have hlt : m < (P.R - 1) * P.S := Nat.lt_of_not_le hm
      have hS : 0 < P.S := by
        by_contra h0
        simp [Nat.eq_zero_of_not_pos h0] at hlt
      have hb : m / P.S < P.R - 1 := (Nat.div_lt_iff_lt_mul hS).mpr hlt
      rw [hsh _ hb]
      exact gridVMGo_congr P hsrc hsh rem _

lemma gridVM_congr (P : GridParams) {src₁ src₂ : ℕ → Bool} {sh₁ sh₂ : ℕ → ℕ}
    (hsrc : ∀ k < P.srcLen, src₁ k = src₂ k) (hsh : ∀ b < P.R - 1, sh₁ b = sh₂ b) (m : ℕ) :
    gridVM P src₁ sh₁ m = gridVM P src₂ sh₂ m :=
  gridVMGo_congr P hsrc hsh P.R m

lemma gridFill_congr (P : GridParams) {src₁ src₂ : ℕ → Bool} {sh₁ sh₂ : ℕ → ℕ}
    (hsrc : ∀ k < P.srcLen, src₁ k = src₂ k) (hsh : ∀ b < P.R - 1, sh₁ b = sh₂ b) (i : ℕ) :
    gridFill P src₁ sh₁ i = gridFill P src₂ sh₂ i := by
  unfold gridFill
  dsimp only
  by_cases hc0 : i % P.cs = 0
  · simp [hc0, gridVM_congr P hsrc hsh]
  · by_cases hc1 : i % P.cs = 1
    · simp [hc1, gridVM_congr P hsrc hsh]
    · by_cases hc2 : i % P.cs = 2
      · simp [hc2]
      · simp only [hc0, hc1, hc2, ↓reduceIte]
        by_cases hm : i / P.cs < (P.R - 1) * P.S
        · have hS : 0 < P.S := by
            by_contra h0
            simp [Nat.eq_zero_of_not_pos h0] at hm
          have hb : (i / P.cs) / P.S < P.R - 1 := (Nat.div_lt_iff_lt_mul hS).mpr hm
          rw [decide_eq_true hm, Bool.true_and, Bool.true_and, hsh _ hb]
        · simp [hm]

namespace S1Inst

variable {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'} (I : S1Inst T)

/-! ## Private arithmetic and bit-decoding helpers -/

private lemma div_lt_of_lt_mul {a b c : ℕ} (h : a < b * c) : a / c < b := by
  by_contra hge
  have hle : b ≤ a / c := Nat.le_of_not_lt hge
  have hm : b * c ≤ (a / c) * c := Nat.mul_le_mul_right c hle
  have hdm : (a / c) * c ≤ a := Nat.div_mul_le_self a c
  omega

private lemma div_eq_of_mul_add {a b B : ℕ} (hb : b < B) : (a * B + b) / B = a := by
  have hB : 0 < B := Nat.zero_lt_of_lt hb
  rw [Nat.mul_comm a B, Nat.mul_add_div hB, Nat.div_eq_of_lt hb, Nat.add_zero]

private lemma mod_eq_of_mul_add {a b B : ℕ} (hb : b < B) : (a * B + b) % B = b := by
  rw [Nat.mul_comm a B, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private lemma slot_decomp {n sz m : ℕ} (hm : m < 2 * n * sz) :
    0 < sz ∧ m / sz / 2 < n ∧
      (2 * (m / sz / 2) + (decide (m / sz % 2 = 1)).toNat) * sz + m % sz = m := by
  have hsz : 0 < sz := by
    by_contra h0
    simp [Nat.eq_zero_of_not_pos h0] at hm
  have hslot : m / sz < 2 * n := div_lt_of_lt_mul hm
  have hhalf : m / sz / 2 < n := by omega
  have hmod2 : (decide (m / sz % 2 = 1)).toNat = m / sz % 2 := by
    rcases Nat.mod_two_eq_zero_or_one (m / sz) with h | h <;> simp [h]
  have hdiv : 2 * (m / sz / 2) + m / sz % 2 = m / sz := Nat.div_add_mod (m / sz) 2
  have hdm : m / sz * sz + m % sz = m := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod m sz
  refine ⟨hsz, hhalf, ?_⟩
  rw [hmod2, hdiv, hdm]

private lemma bitsVal_eq_of_testBit (w : List Bool) (off len val : ℕ) (hval : val < 2 ^ len)
    (h : ∀ i < len, w.getD (off + i) false = val.testBit i) :
    bitsVal w off len = val := by
  have hsum : bitsVal w off len = bitsSum (fun i => val.testBit i) len := by
    unfold bitsVal bitsSum
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h i (Finset.mem_range.mp hi)]
  rw [hsum, bitsSum_testBit hval]

/-! ## 1. Canonical hidden-bit witness `canonZ` -/

/-- All fields of `rec t` (`t < depth`) fit in their fixed record bit widths. -/
def FieldsOK (rec : ℕ → RecVals N) : Prop :=
  ∀ t < I.depth, (rec t).jn < 2 ^ I.P.W.bj ∧ (rec t).s < 2 ^ I.P.W.bs ∧
    (∀ e, (rec t).S e < 2 ^ I.P.W.bS) ∧ ∀ e, (rec t).inc e < 2 ^ I.P.W.ib

lemma recOf_fieldsOK (w : List Bool) : I.FieldsOK (I.recOf w) := fun _ _ =>
  ⟨bitsVal_lt _ _ _, bitsVal_lt _ _ _, fun _ => bitsVal_lt _ _ _, fun _ => bitsVal_lt _ _ _⟩

/-- Bit `r` inside canonical record `t` (`r < recSize`). -/
noncomputable def canonRecBit (rec : ℕ → RecVals N) (t r : ℕ) : Bool :=
  if r < I.rS then (rec t).jn.testBit r
  else if r < I.rSS then (rec t).s.testBit (r - I.rS)
  else if r < I.rInc then
    let u := r - I.rSS
    if h : u / I.P.W.bS < nE (N := N) then
      ((rec t).S ((eIdx N).symm ⟨u / I.P.W.bS, h⟩)).testBit (u % I.P.W.bS)
    else false
  else
    let u := r - I.rInc
    if h : u / I.P.W.ib < nE (N := N) then
      ((rec t).inc ((eIdx N).symm ⟨u / I.P.W.ib, h⟩)).testBit (u % I.P.W.ib)
    else false

/-- Canonical row input vector for counter block `b`, read from `rec (b + 1)`. -/
noncomputable def canonRowIn (rec : ℕ → RecVals N) (b : ℕ)
    (j : Fin (nE (N := N) * I.P.W.ib)) : Bool :=
  if h : j.1 / I.P.W.ib < nE (N := N) then
    ((rec (b + 1)).inc ((eIdx N).symm ⟨j.1 / I.P.W.ib, h⟩)).testBit (j.1 % I.P.W.ib)
  else false

/-- Value of wire `idx` under the canonical assignment for input `x` and records `rec`. -/
noncomputable def canonWire (x : Fin I.nIn → Bool) (rec : ℕ → RecVals N) (idx : ℕ) : Bool :=
  if hIn : idx < I.nIn then x ⟨idx, hIn⟩
  else if idx < I.cOff then
    let off := idx - I.nIn
    I.canonRecBit rec (off / I.recSize) (off % I.recSize)
  else if idx < I.sOff then
    serialEnc I.CS (nE (N := N) * I.P.W.ib) (pickRule I.cc) I.cntLayout
      (I.canonRowIn rec) (idx - I.cOff)
  else if idx < I.pOff then
    gridFill I.selGrid
      (fun k => if h : I.selGrid.srcOff + k < I.nIn then x ⟨I.selGrid.srcOff + k, h⟩ else false)
      (fun b => (rec b).s) (idx - I.sOff)
  else if idx < I.dOff then
    let m := idx - I.pOff
    let slot := m / I.paySize
    let rem := m % I.paySize
    let side : Bool := decide (slot % 2 = 1)
    if h : slot / 2 < nE (N := N) then
      let e := (eIdx N).symm ⟨slot / 2, h⟩
      gridFill (I.payGrid e side)
        (fun k => if I.supInc e side then
          if h' : (I.payGrid e side).srcOff + k < I.nIn then
            x ⟨(I.payGrid e side).srcOff + k, h'⟩
          else false
        else false)
        (fun b => (rec b).S e) rem
    else false
  else if idx < I.zOff then
    let m := idx - I.dOff
    let slot := m / I.padSize
    let rem := m % I.padSize
    let side : Bool := decide (slot % 2 = 1)
    if h : slot / 2 < nI (N := N) then
      let i := (iIdx N).symm ⟨slot / 2, h⟩
      let len := if I.demInc i side then I.a i else 0
      decide (rem < len) &&
        if h' : I.demOff i side + rem < I.nIn then x ⟨I.demOff i side + rem, h'⟩ else false
    else false
  else false

/-- Canonical hidden-bit assignment `canonZ I x rec : Fin I.numHid → Bool`. -/
noncomputable def canonZ (x : Fin I.nIn → Bool) (rec : ℕ → RecVals N) :
    Fin I.numHid → Bool :=
  fun k => I.canonWire x rec (I.nIn + k.1)

/-! ## Private dispatch lemmas for `canonRecBit` and `canonWire` -/

private lemma canonRecBit_jn (rec : ℕ → RecVals N) (t r : ℕ) (hr : r < I.P.W.bj) :
    I.canonRecBit rec t r = (rec t).jn.testBit r := by
  have h1 : r < I.rS := hr
  simp [canonRecBit, h1]

private lemma canonRecBit_s (rec : ℕ → RecVals N) (t i : ℕ) (hi : i < I.P.W.bs) :
    I.canonRecBit rec t (I.rS + i) = (rec t).s.testBit i := by
  have h1 : ¬ I.rS + i < I.rS := by omega
  have h2 : I.rS + i < I.rSS := by unfold rS rSS; omega
  simp [canonRecBit, h1, h2]

private lemma canonRecBit_S (rec : ℕ → RecVals N) (t : ℕ) (e : N.E) (i : ℕ)
    (hi : i < I.P.W.bS) :
    I.canonRecBit rec t (I.rSS + (eIdx N e : ℕ) * I.P.W.bS + i) = ((rec t).S e).testBit i := by
  have h1 : ¬ I.rSS + (eIdx N e : ℕ) * I.P.W.bS + i < I.rS := by
    unfold rS rSS; omega
  have h2 : ¬ I.rSS + (eIdx N e : ℕ) * I.P.W.bS + i < I.rSS := by omega
  have hmul : (eIdx N e : ℕ) * I.P.W.bS + i < nE (N := N) * I.P.W.bS := by
    calc (eIdx N e : ℕ) * I.P.W.bS + i < (eIdx N e : ℕ) * I.P.W.bS + I.P.W.bS :=
        Nat.add_lt_add_left hi _
      _ = ((eIdx N e : ℕ) + 1) * I.P.W.bS := by rw [Nat.add_one_mul]
      _ ≤ nE (N := N) * I.P.W.bS := Nat.mul_le_mul_right _ (eIdx N e).2
  have h3 : I.rSS + (eIdx N e : ℕ) * I.P.W.bS + i < I.rInc := by
    unfold rInc rSS at *; omega
  have hu : I.rSS + (eIdx N e : ℕ) * I.P.W.bS + i - I.rSS =
      (eIdx N e : ℕ) * I.P.W.bS + i := by omega
  have hdiv : ((eIdx N e : ℕ) * I.P.W.bS + i) / I.P.W.bS = (eIdx N e : ℕ) :=
    div_eq_of_mul_add hi
  have hmod : ((eIdx N e : ℕ) * I.P.W.bS + i) % I.P.W.bS = i := mod_eq_of_mul_add hi
  have hltE : ((eIdx N e : ℕ) * I.P.W.bS + i) / I.P.W.bS < nE (N := N) := by
    rw [hdiv]; exact (eIdx N e).2
  unfold canonRecBit
  rw [if_neg h1, if_neg h2, if_pos h3]
  dsimp only
  rw [hu, dif_pos hltE]
  have he : (eIdx N).symm ⟨((eIdx N e : ℕ) * I.P.W.bS + i) / I.P.W.bS, hltE⟩ = e := by
    have hfin : (⟨((eIdx N e : ℕ) * I.P.W.bS + i) / I.P.W.bS, hltE⟩ : Fin (nE (N := N))) =
        eIdx N e := Fin.ext hdiv
    rw [hfin, Equiv.symm_apply_apply]
  rw [he, hmod]

private lemma canonRecBit_inc (rec : ℕ → RecVals N) (t : ℕ) (e : N.E) (i : ℕ)
    (hi : i < I.P.W.ib) :
    I.canonRecBit rec t (I.rInc + (eIdx N e : ℕ) * I.P.W.ib + i) = ((rec t).inc e).testBit i := by
  have h1 : ¬ I.rInc + (eIdx N e : ℕ) * I.P.W.ib + i < I.rS := by
    unfold rS rInc; omega
  have h2 : ¬ I.rInc + (eIdx N e : ℕ) * I.P.W.ib + i < I.rSS := by
    unfold rSS rInc; omega
  have h3 : ¬ I.rInc + (eIdx N e : ℕ) * I.P.W.ib + i < I.rInc := by omega
  have hu : I.rInc + (eIdx N e : ℕ) * I.P.W.ib + i - I.rInc =
      (eIdx N e : ℕ) * I.P.W.ib + i := by omega
  have hdiv : ((eIdx N e : ℕ) * I.P.W.ib + i) / I.P.W.ib = (eIdx N e : ℕ) :=
    div_eq_of_mul_add hi
  have hmod : ((eIdx N e : ℕ) * I.P.W.ib + i) % I.P.W.ib = i := mod_eq_of_mul_add hi
  have hltE : ((eIdx N e : ℕ) * I.P.W.ib + i) / I.P.W.ib < nE (N := N) := by
    rw [hdiv]; exact (eIdx N e).2
  unfold canonRecBit
  rw [if_neg h1, if_neg h2, if_neg h3]
  dsimp only
  rw [hu, dif_pos hltE]
  have he : (eIdx N).symm ⟨((eIdx N e : ℕ) * I.P.W.ib + i) / I.P.W.ib, hltE⟩ = e := by
    have hfin : (⟨((eIdx N e : ℕ) * I.P.W.ib + i) / I.P.W.ib, hltE⟩ : Fin (nE (N := N))) =
        eIdx N e := Fin.ext hdiv
    rw [hfin, Equiv.symm_apply_apply]
  rw [he, hmod]

private lemma canonRecBit_inc_fin (rec : ℕ → RecVals N) (b : ℕ)
    (j : Fin (nE (N := N) * I.P.W.ib)) :
    I.canonRecBit rec (b + 1) (I.rInc + j.1) = I.canonRowIn rec b j := by
  have hib : 0 < I.P.W.ib := by
    by_contra h0
    have hj : j.1 < 0 := by
      have : I.P.W.ib = 0 := by omega
      simpa [this] using j.2
    exact Nat.not_lt_zero _ hj
  have hltE : j.1 / I.P.W.ib < nE (N := N) := div_lt_of_lt_mul j.2
  have hmod : j.1 % I.P.W.ib < I.P.W.ib := Nat.mod_lt _ hib
  set e := (eIdx N).symm ⟨j.1 / I.P.W.ib, hltE⟩
  have heIdx : (eIdx N e : ℕ) = j.1 / I.P.W.ib :=
    congrArg Fin.val (Equiv.apply_symm_apply (eIdx N) ⟨j.1 / I.P.W.ib, hltE⟩)
  have hdm : (eIdx N e : ℕ) * I.P.W.ib + j.1 % I.P.W.ib = j.1 := by
    rw [heIdx, Nat.mul_comm]; exact Nat.div_add_mod j.1 I.P.W.ib
  have hadd : I.rInc + j.1 = I.rInc + (eIdx N e : ℕ) * I.P.W.ib + j.1 % I.P.W.ib := by omega
  rw [hadd, I.canonRecBit_inc rec (b + 1) e (j.1 % I.P.W.ib) hmod]
  unfold canonRowIn
  rw [dif_pos hltE]

private lemma canonWire_rec (x : Fin I.nIn → Bool) (rec : ℕ → RecVals N) {t r : ℕ}
    (ht : t < I.depth) (hr : r < I.recSize) :
    I.canonWire x rec (I.recOff t + r) = I.canonRecBit rec t r := by
  have h1 : ¬ I.recOff t + r < I.nIn :=
    Nat.not_lt.mpr (le_trans (I.nIn_le_recOff t) (Nat.le_add_right _ _))
  have h2 : I.recOff t + r < I.cOff := I.recOff_add_lt_cOff ht hr
  have hoff : I.recOff t + r - I.nIn = t * I.recSize + r := by unfold recOff; omega
  unfold canonWire
  rw [dif_neg h1, if_pos h2]
  dsimp only
  rw [hoff, div_eq_of_mul_add hr, mod_eq_of_mul_add hr]

private lemma canonWire_cnt (x : Fin I.nIn → Bool) (rec : ℕ → RecVals N) {k : ℕ}
    (hk : k < I.cntSize) :
    I.canonWire x rec (I.cOff + k) =
      serialEnc I.CS (nE (N := N) * I.P.W.ib) (pickRule I.cc) I.cntLayout
        (I.canonRowIn rec) k := by
  have h1 : ¬ I.cOff + k < I.nIn :=
    Nat.not_lt.mpr (le_trans I.nIn_le_cOff (Nat.le_add_right _ _))
  have h2 : ¬ I.cOff + k < I.cOff := Nat.not_lt.mpr (Nat.le_add_right _ _)
  have h3 : I.cOff + k < I.sOff := by rw [← I.cOff_add_cntSize]; omega
  unfold canonWire
  rw [dif_neg h1, if_neg h2, if_pos h3, Nat.add_sub_cancel_left]

private lemma canonWire_sel (x : Fin I.nIn → Bool) (rec : ℕ → RecVals N) {k : ℕ}
    (hk : k < I.selGrid.size) :
    I.canonWire x rec (I.selGrid.gOff + k) =
      gridFill I.selGrid
        (fun j => if h : I.selGrid.srcOff + j < I.nIn then x ⟨I.selGrid.srcOff + j, h⟩
          else false)
        (fun b => (rec b).s) k := by
  rw [I.selGrid_gOff]
  have h1 : ¬ I.sOff + k < I.nIn :=
    Nat.not_lt.mpr (le_trans I.nIn_le_sOff (Nat.le_add_right _ _))
  have h2 : ¬ I.sOff + k < I.cOff :=
    Nat.not_lt.mpr (le_trans I.cOff_le_sOff (Nat.le_add_right _ _))
  have h3 : ¬ I.sOff + k < I.sOff := Nat.not_lt.mpr (Nat.le_add_right _ _)
  have h4 : I.sOff + k < I.pOff := by rw [← I.sOff_add_selGrid_size]; omega
  unfold canonWire
  rw [dif_neg h1, if_neg h2, if_neg h3, if_pos h4, Nat.add_sub_cancel_left]

private lemma canonWire_pay (x : Fin I.nIn → Bool) (rec : ℕ → RecVals N) (e : N.E)
    (side : Bool) {k : ℕ} (hk : k < (I.payGrid e side).size) :
    I.canonWire x rec ((I.payGrid e side).gOff + k) =
      gridFill (I.payGrid e side)
        (fun j => if I.supInc e side then
          if h' : (I.payGrid e side).srcOff + j < I.nIn then
            x ⟨(I.payGrid e side).srcOff + j, h'⟩
          else false
        else false)
        (fun b => (rec b).S e) k := by
  have hk' : k < I.paySize := by simpa [I.payGrid_size e side] using hk
  have hp : I.pOff ≤ (I.payGrid e side).gOff := I.pOff_le_payGrid_gOff e side
  have hd : (I.payGrid e side).gOff + k < I.dOff :=
    lt_of_lt_of_le (Nat.add_lt_add_left hk _) (I.payGrid_gOff_add_size_le_dOff e side)
  have h1 : ¬ (I.payGrid e side).gOff + k < I.nIn :=
    Nat.not_lt.mpr (le_trans (le_trans I.nIn_le_pOff hp) (Nat.le_add_right _ _))
  have h2 : ¬ (I.payGrid e side).gOff + k < I.cOff :=
    Nat.not_lt.mpr (le_trans (le_trans I.cOff_le_pOff hp) (Nat.le_add_right _ _))
  have h3 : ¬ (I.payGrid e side).gOff + k < I.sOff :=
    Nat.not_lt.mpr (le_trans (le_trans I.sOff_le_pOff hp) (Nat.le_add_right _ _))
  have h4 : ¬ (I.payGrid e side).gOff + k < I.pOff :=
    Nat.not_lt.mpr (le_trans hp (Nat.le_add_right _ _))
  unfold canonWire
  rw [dif_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos hd]
  dsimp only
  have hm : (I.payGrid e side).gOff + k - I.pOff =
      (2 * (eIdx N e : ℕ) + side.toNat) * I.paySize + k := by
    unfold payGrid; dsimp only; omega
  have hdiv : ((I.payGrid e side).gOff + k - I.pOff) / I.paySize =
      2 * (eIdx N e : ℕ) + side.toNat := by
    rw [hm]; exact div_eq_of_mul_add hk'
  have hmod : ((I.payGrid e side).gOff + k - I.pOff) % I.paySize = k := by
    rw [hm]; exact mod_eq_of_mul_add hk'
  have hside : decide ((2 * (eIdx N e : ℕ) + side.toNat) % 2 = 1) = side := by
    cases side <;> simp
  have hhalf : (2 * (eIdx N e : ℕ) + side.toNat) / 2 = (eIdx N e : ℕ) := by
    cases side <;> (simp; try omega)
  have hltE : (2 * (eIdx N e : ℕ) + side.toNat) / 2 < nE (N := N) := by
    rw [hhalf]; exact (eIdx N e).2
  rw [hdiv, hmod, hside, dif_pos hltE]
  have he : (eIdx N).symm ⟨(2 * (eIdx N e : ℕ) + side.toNat) / 2, hltE⟩ = e := by
    have hfin : (⟨(2 * (eIdx N e : ℕ) + side.toNat) / 2, hltE⟩ : Fin (nE (N := N))) =
        eIdx N e := Fin.ext hhalf
    rw [hfin, Equiv.symm_apply_apply]
  rw [he]

private lemma canonWire_pad (x : Fin I.nIn → Bool) (rec : ℕ → RecVals N) (i : N.I)
    (side : Bool) {k : ℕ} (hk : k < I.padSize) :
    I.canonWire x rec (I.padOff i side + k) =
      (decide (k < if I.demInc i side then I.a i else 0) &&
        if h' : I.demOff i side + k < I.nIn then x ⟨I.demOff i side + k, h'⟩ else false) := by
  have hd : I.dOff ≤ I.padOff i side := I.dOff_le_padOff i side
  have hz : I.padOff i side + k < I.zOff :=
    lt_of_lt_of_le (Nat.add_lt_add_left hk _) (I.padOff_add_padSize_le_zOff i side)
  have h1 : ¬ I.padOff i side + k < I.nIn :=
    Nat.not_lt.mpr (le_trans (le_trans I.nIn_le_dOff hd) (Nat.le_add_right _ _))
  have h2 : ¬ I.padOff i side + k < I.cOff :=
    Nat.not_lt.mpr (le_trans (le_trans I.cOff_le_dOff hd) (Nat.le_add_right _ _))
  have h3 : ¬ I.padOff i side + k < I.sOff :=
    Nat.not_lt.mpr (le_trans (le_trans I.sOff_le_dOff hd) (Nat.le_add_right _ _))
  have h4 : ¬ I.padOff i side + k < I.pOff :=
    Nat.not_lt.mpr (le_trans (le_trans I.pOff_le_dOff hd) (Nat.le_add_right _ _))
  have h5 : ¬ I.padOff i side + k < I.dOff :=
    Nat.not_lt.mpr (le_trans hd (Nat.le_add_right _ _))
  unfold canonWire
  rw [dif_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos hz]
  dsimp only
  have hm : I.padOff i side + k - I.dOff = (2 * (iIdx N i : ℕ) + side.toNat) * I.padSize + k := by
    unfold padOff; omega
  have hdiv : (I.padOff i side + k - I.dOff) / I.padSize = 2 * (iIdx N i : ℕ) + side.toNat := by
    rw [hm]; exact div_eq_of_mul_add hk
  have hmod : (I.padOff i side + k - I.dOff) % I.padSize = k := by
    rw [hm]; exact mod_eq_of_mul_add hk
  have hside : decide ((2 * (iIdx N i : ℕ) + side.toNat) % 2 = 1) = side := by
    cases side <;> simp
  have hhalf : (2 * (iIdx N i : ℕ) + side.toNat) / 2 = (iIdx N i : ℕ) := by
    cases side <;> (simp; try omega)
  have hltI : (2 * (iIdx N i : ℕ) + side.toNat) / 2 < nI (N := N) := by
    rw [hhalf]; exact (iIdx N i).2
  rw [hdiv, hmod, hside, dif_pos hltI]
  have hi : (iIdx N).symm ⟨(2 * (iIdx N i : ℕ) + side.toNat) / 2, hltI⟩ = i := by
    have hfin : (⟨(2 * (iIdx N i : ℕ) + side.toNat) / 2, hltI⟩ : Fin (nI (N := N))) =
        iIdx N i := Fin.ext hhalf
    rw [hfin, Equiv.symm_apply_apply]
  rw [hi]

private lemma canonWire_zero (x : Fin I.nIn → Bool) (rec : ℕ → RecVals N) (k : ℕ) :
    I.canonWire x rec (I.zOff + k) = false := by
  have h1 : ¬ I.zOff + k < I.nIn :=
    Nat.not_lt.mpr (le_trans I.nIn_le_zOff (Nat.le_add_right _ _))
  have h2 : ¬ I.zOff + k < I.cOff :=
    Nat.not_lt.mpr (le_trans I.cOff_le_zOff (Nat.le_add_right _ _))
  have h3 : ¬ I.zOff + k < I.sOff :=
    Nat.not_lt.mpr (le_trans I.sOff_le_zOff (Nat.le_add_right _ _))
  have h4 : ¬ I.zOff + k < I.pOff :=
    Nat.not_lt.mpr (le_trans I.pOff_le_zOff (Nat.le_add_right _ _))
  have h5 : ¬ I.zOff + k < I.dOff :=
    Nat.not_lt.mpr (le_trans I.dOff_le_zOff (Nat.le_add_right _ _))
  have h6 : ¬ I.zOff + k < I.zOff := Nat.not_lt.mpr (Nat.le_add_right _ _)
  unfold canonWire
  rw [dif_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]

lemma wiresOf_canonZ_getD_lt (x : Fin I.nIn → Bool) (rec : ℕ → RecVals N) {idx : ℕ}
    (hidx : idx < I.total) :
    (wiresOf x (I.canonZ x rec)).getD idx false = I.canonWire x rec idx := by
  by_cases hIn : idx < I.nIn
  · rw [wiresOf_getD_in x _ idx hIn]
    unfold canonWire
    rw [dif_pos hIn]
  · have hhid : idx - I.nIn < I.numHid := by
      have := I.nIn_add_numHid
      omega
    have heq : I.nIn + (idx - I.nIn) = idx := by omega
    conv_lhs => rw [← heq]
    rw [wiresOf_getD_hid x _ (idx - I.nIn) hhid]
    unfold canonZ
    dsimp only
    rw [heq]

/-! ## 2. Canonical records and region equalities -/

/-- Decoded records on `wiresOf x (canonZ I x rec)` recover `rec` for `t < I.depth`. -/
theorem recOf_canon (x : Fin I.nIn → Bool) (rec : ℕ → RecVals N) (hF : I.FieldsOK rec) :
    ∀ t < I.depth, I.recOf (wiresOf x (I.canonZ x rec)) t = rec t := by
  intro t ht
  set w := wiresOf x (I.canonZ x rec)
  obtain ⟨hjn, hs, hS, hinc⟩ := hF t ht
  have hw : ∀ r < I.recSize, w.getD (I.recOff t + r) false = I.canonRecBit rec t r := by
    intro r hr
    have hlt : I.recOff t + r < I.total :=
      lt_of_lt_of_le (I.recOff_add_lt_cOff ht hr) I.cOff_le_total
    rw [I.wiresOf_canonZ_getD_lt x rec hlt, I.canonWire_rec x rec ht hr]
  have h1 : bitsVal w (I.recOff t) I.P.W.bj = (rec t).jn := by
    refine bitsVal_eq_of_testBit w (I.recOff t) I.P.W.bj (rec t).jn hjn fun i hi => ?_
    have hr : i < I.recSize := by unfold recSize; omega
    rw [hw i hr, I.canonRecBit_jn rec t i hi]
  have h2 : bitsVal w (I.recOff t + I.rS) I.P.W.bs = (rec t).s := by
    refine bitsVal_eq_of_testBit w (I.recOff t + I.rS) I.P.W.bs (rec t).s hs fun i hi => ?_
    have hr : I.rS + i < I.recSize := by unfold rS recSize; omega
    rw [Nat.add_assoc, hw (I.rS + i) hr, I.canonRecBit_s rec t i hi]
  have h3 : ∀ e : N.E,
      bitsVal w (I.recOff t + I.rSS + (eIdx N e : ℕ) * I.P.W.bS) I.P.W.bS = (rec t).S e := by
    intro e
    refine bitsVal_eq_of_testBit w _ I.P.W.bS ((rec t).S e) (hS e) fun i hi => ?_
    have hmul : (eIdx N e : ℕ) * I.P.W.bS + i < nE (N := N) * I.P.W.bS := by
      calc (eIdx N e : ℕ) * I.P.W.bS + i < (eIdx N e : ℕ) * I.P.W.bS + I.P.W.bS :=
          Nat.add_lt_add_left hi _
        _ = ((eIdx N e : ℕ) + 1) * I.P.W.bS := by rw [Nat.add_one_mul]
        _ ≤ nE (N := N) * I.P.W.bS := Nat.mul_le_mul_right _ (eIdx N e).2
    have hr : I.rSS + (eIdx N e : ℕ) * I.P.W.bS + i < I.recSize := by
      unfold rSS recSize; omega
    have hadd : I.recOff t + I.rSS + (eIdx N e : ℕ) * I.P.W.bS + i =
        I.recOff t + (I.rSS + (eIdx N e : ℕ) * I.P.W.bS + i) := by omega
    rw [hadd, hw _ hr, I.canonRecBit_S rec t e i hi]
  have h4 : ∀ e : N.E,
      bitsVal w (I.recOff t + I.rInc + (eIdx N e : ℕ) * I.P.W.ib) I.P.W.ib =
        (rec t).inc e := by
    intro e
    refine bitsVal_eq_of_testBit w _ I.P.W.ib ((rec t).inc e) (hinc e) fun i hi => ?_
    have hmul : (eIdx N e : ℕ) * I.P.W.ib + i < nE (N := N) * I.P.W.ib := by
      calc (eIdx N e : ℕ) * I.P.W.ib + i < (eIdx N e : ℕ) * I.P.W.ib + I.P.W.ib :=
          Nat.add_lt_add_left hi _
        _ = ((eIdx N e : ℕ) + 1) * I.P.W.ib := by rw [Nat.add_one_mul]
        _ ≤ nE (N := N) * I.P.W.ib := Nat.mul_le_mul_right _ (eIdx N e).2
    have hr : I.rInc + (eIdx N e : ℕ) * I.P.W.ib + i < I.recSize := by
      unfold rInc recSize; omega
    have hadd : I.recOff t + I.rInc + (eIdx N e : ℕ) * I.P.W.ib + i =
        I.recOff t + (I.rInc + (eIdx N e : ℕ) * I.P.W.ib + i) := by omega
    rw [hadd, hw _ hr, I.canonRecBit_inc rec t e i hi]
  cases hrec : rec t
  unfold recOf
  simp only [h1, h2, h3, h4, hrec]

theorem canon_cnt (x : Fin I.nIn → Bool) (rec : ℕ → RecVals N) :
    RegionEq (wiresOf x (I.canonZ x rec)) I.cOff I.cntSize
      (serialEnc I.CS (nE (N := N) * I.P.W.ib) (pickRule I.cc) I.cntLayout
        (serialRowIn I.cntLayout (nE (N := N) * I.P.W.ib) (wiresOf x (I.canonZ x rec)))) := by
  intro k hk
  have hlt : I.cOff + k < I.total := by
    have : I.cOff + k < I.sOff := by rw [← I.cOff_add_cntSize]; omega
    exact lt_of_lt_of_le this I.sOff_le_total
  rw [I.wiresOf_canonZ_getD_lt x rec hlt, I.canonWire_cnt x rec hk]
  refine serialEnc_congr I.CS (nE (N := N) * I.P.W.ib) (pickRule I.cc) I.cntLayout ?_ k
  intro b hb
  funext j
  change b + 1 < I.depth at hb
  have hr : I.rInc + j.1 < I.recSize := by unfold rInc recSize; have := j.2; omega
  have hlt' : I.recOff (b + 1) + (I.rInc + j.1) < I.total :=
    lt_of_lt_of_le (I.recOff_add_lt_cOff hb hr) I.cOff_le_total
  have haddr : I.cntLayout.inOff + b * I.cntLayout.inStr + j.1 =
      I.recOff (b + 1) + (I.rInc + j.1) := by
    rw [I.cntLayout_in_addr b, Nat.add_assoc]
  simp only [serialRowIn]
  rw [haddr, I.wiresOf_canonZ_getD_lt x rec hlt', I.canonWire_rec x rec hb hr,
    I.canonRecBit_inc_fin rec b j]

theorem canon_zero (x : Fin I.nIn → Bool) (rec : ℕ → RecVals N) :
    ∀ k < I.payMax, (wiresOf x (I.canonZ x rec)).getD (I.zOff + k) false = false := by
  intro k hk
  have hlt : I.zOff + k < I.total := by unfold total; omega
  rw [I.wiresOf_canonZ_getD_lt x rec hlt, I.canonWire_zero x rec k]

theorem canon_sel (x : Fin I.nIn → Bool) (rec : ℕ → RecVals N) (hF : I.FieldsOK rec) :
    RegionEq (wiresOf x (I.canonZ x rec)) I.selGrid.gOff I.selGrid.size
      (gridFill I.selGrid
        (fun k => (wiresOf x (I.canonZ x rec)).getD (I.selGrid.srcOff + k) false)
        (I.selGrid.sh (wiresOf x (I.canonZ x rec)))) := by
  intro k hk
  have hlt : I.selGrid.gOff + k < I.total := by
    rw [I.selGrid_gOff]
    exact lt_of_lt_of_le (by rw [← I.sOff_add_selGrid_size]; omega) I.pOff_le_total
  rw [I.wiresOf_canonZ_getD_lt x rec hlt, I.canonWire_sel x rec hk]
  refine gridFill_congr I.selGrid ?_ ?_ k
  · intro j hj
    have hIn := I.selGrid_src_lt_nIn hj
    rw [dif_pos hIn, wiresOf_getD_in x _ _ hIn]
  · intro b hb
    change b < I.depth at hb
    rw [I.selGrid_sh_eq]
    exact congrArg RecVals.s (I.recOf_canon x rec hF b hb).symm

private lemma paySrc_eq_wiresOf (x : Fin I.nIn → Bool) (z : Fin I.numHid → Bool)
    (hZero : ∀ k < I.payMax, (wiresOf x z).getD (I.zOff + k) false = false)
    (e : N.E) (side : Bool) {j : ℕ} (hj : j < (I.payGrid e side).srcLen) :
    (if I.supInc e side then
      if h' : (I.payGrid e side).srcOff + j < I.nIn then
        x ⟨(I.payGrid e side).srcOff + j, h'⟩
      else false
    else false) =
      (wiresOf x z).getD ((I.payGrid e side).srcOff + j) false := by
  by_cases hinc : I.supInc e side
  · have hIn := I.payGrid_src_lt_nIn e side hinc hj
    rw [if_pos hinc, dif_pos hIn, wiresOf_getD_in x z _ hIn]
  · have hj_pm : j < I.payMax :=
      lt_of_lt_of_le hj (Finset.le_sup (f := I.ι.2) (Finset.mem_univ e))
    have hsrc : (I.payGrid e side).srcOff = I.zOff := by simp [payGrid, hinc]
    rw [if_neg hinc, hsrc, hZero j hj_pm]

private lemma padBit_eq_wiresOf (x : Fin I.nIn → Bool) (z : Fin I.numHid → Bool)
    (i : N.I) (side : Bool) (rem : ℕ) :
    (decide (rem < (if I.demInc i side then I.a i else 0)) &&
      if h' : I.demOff i side + rem < I.nIn then x ⟨I.demOff i side + rem, h'⟩ else false) =
      (decide (rem < (if I.demInc i side then I.a i else 0)) &&
        (wiresOf x z).getD (I.demOff i side + rem) false) := by
  by_cases hlen : rem < if I.demInc i side then I.a i else 0
  · have hinc : I.demInc i side := by
      by_contra hn
      simp [hn] at hlen
    have hka : rem < I.a i := by simpa [hinc] using hlen
    have hIn := I.demOff_add_lt_nIn i side hinc hka
    rw [decide_eq_true hlen, Bool.true_and, Bool.true_and, dif_pos hIn, wiresOf_getD_in x z _ hIn]
  · rw [decide_eq_false hlen, Bool.false_and, Bool.false_and]

theorem canon_pay (x : Fin I.nIn → Bool) (rec : ℕ → RecVals N) (hF : I.FieldsOK rec)
    (e : N.E) (side : Bool) :
    RegionEq (wiresOf x (I.canonZ x rec)) (I.payGrid e side).gOff (I.payGrid e side).size
      (gridFill (I.payGrid e side)
        (fun k => (wiresOf x (I.canonZ x rec)).getD ((I.payGrid e side).srcOff + k) false)
        ((I.payGrid e side).sh (wiresOf x (I.canonZ x rec)))) := by
  intro k hk
  have hlt : (I.payGrid e side).gOff + k < I.total :=
    lt_of_lt_of_le
      (lt_of_lt_of_le (Nat.add_lt_add_left hk _) (I.payGrid_gOff_add_size_le_dOff e side))
      I.dOff_le_total
  rw [I.wiresOf_canonZ_getD_lt x rec hlt, I.canonWire_pay x rec e side hk]
  refine gridFill_congr (I.payGrid e side)
    (fun _ hj => I.paySrc_eq_wiresOf x (I.canonZ x rec) (I.canon_zero x rec) e side hj) ?_ k
  intro b hb
  change b < I.depth at hb
  rw [I.payGrid_sh_eq]
  exact congrArg (fun r => r.S e) (I.recOf_canon x rec hF b hb).symm

theorem canon_pad (x : Fin I.nIn → Bool) (rec : ℕ → RecVals N) (i : N.I) (side : Bool) :
    RegionEq (wiresOf x (I.canonZ x rec)) (I.padOff i side) I.padSize
      (fun k => decide (k < (if I.demInc i side then I.a i else 0)) &&
        (wiresOf x (I.canonZ x rec)).getD (I.demOff i side + k) false) := by
  intro k hk
  have hlt : I.padOff i side + k < I.total :=
    lt_of_lt_of_le
      (lt_of_lt_of_le (Nat.add_lt_add_left hk _) (I.padOff_add_padSize_le_zOff i side))
      I.zOff_le_total
  rw [I.wiresOf_canonZ_getD_lt x rec hlt, I.canonWire_pad x rec i side hk]
  exact I.padBit_eq_wiresOf x (I.canonZ x rec) i side k

/-! ## 3. Uniqueness of forced hidden bits -/

private lemma canonRecBit_recOf (w : List Bool) (t r : ℕ) (hr : r < I.recSize) :
    I.canonRecBit (I.recOf w) t r = w.getD (I.recOff t + r) false := by
  by_cases h1 : r < I.rS
  · have hbj : r < I.P.W.bj := h1
    rw [I.canonRecBit_jn (I.recOf w) t r hbj]
    change (bitsVal w (I.recOff t) I.P.W.bj).testBit r = _
    rw [testBit_bitsVal, decide_eq_true hbj, Bool.true_and]
  · by_cases h2 : r < I.rSS
    · have hbs : r - I.rS < I.P.W.bs := by unfold rS rSS at *; omega
      have heq : I.rS + (r - I.rS) = r := by omega
      conv_lhs => rw [← heq]
      rw [I.canonRecBit_s (I.recOf w) t (r - I.rS) hbs]
      change (bitsVal w (I.recOff t + I.rS) I.P.W.bs).testBit (r - I.rS) = _
      rw [testBit_bitsVal, decide_eq_true hbs, Bool.true_and, Nat.add_assoc, heq]
    · by_cases h3 : r < I.rInc
      · have hu : r - I.rSS < nE (N := N) * I.P.W.bS := by unfold rSS rInc at *; omega
        have hbS : 0 < I.P.W.bS := by
          by_contra h0
          have hz : I.P.W.bS = 0 := by omega
          simp [hz] at hu
        have hltE : (r - I.rSS) / I.P.W.bS < nE (N := N) := div_lt_of_lt_mul hu
        have hmod : (r - I.rSS) % I.P.W.bS < I.P.W.bS := Nat.mod_lt _ hbS
        set e := (eIdx N).symm ⟨(r - I.rSS) / I.P.W.bS, hltE⟩
        have heIdx : (eIdx N e : ℕ) = (r - I.rSS) / I.P.W.bS :=
          congrArg Fin.val (Equiv.apply_symm_apply (eIdx N) ⟨(r - I.rSS) / I.P.W.bS, hltE⟩)
        have hdm : (eIdx N e : ℕ) * I.P.W.bS + (r - I.rSS) % I.P.W.bS = r - I.rSS := by
          rw [heIdx, Nat.mul_comm]; exact Nat.div_add_mod _ _
        have heq : I.rSS + (eIdx N e : ℕ) * I.P.W.bS + (r - I.rSS) % I.P.W.bS = r := by omega
        conv_lhs => rw [← heq]
        rw [I.canonRecBit_S (I.recOf w) t e _ hmod]
        change (bitsVal w (I.recOff t + I.rSS + (eIdx N e : ℕ) * I.P.W.bS) I.P.W.bS).testBit
          ((r - I.rSS) % I.P.W.bS) = _
        rw [testBit_bitsVal, decide_eq_true hmod, Bool.true_and, Nat.add_assoc, Nat.add_assoc,
          ← Nat.add_assoc I.rSS, heq]
      · have hu : r - I.rInc < nE (N := N) * I.P.W.ib := by unfold rInc recSize at *; omega
        have hib : 0 < I.P.W.ib := by
          by_contra h0
          have hz : I.P.W.ib = 0 := by omega
          simp [hz] at hu
        have hltE : (r - I.rInc) / I.P.W.ib < nE (N := N) := div_lt_of_lt_mul hu
        have hmod : (r - I.rInc) % I.P.W.ib < I.P.W.ib := Nat.mod_lt _ hib
        set e := (eIdx N).symm ⟨(r - I.rInc) / I.P.W.ib, hltE⟩
        have heIdx : (eIdx N e : ℕ) = (r - I.rInc) / I.P.W.ib :=
          congrArg Fin.val (Equiv.apply_symm_apply (eIdx N) ⟨(r - I.rInc) / I.P.W.ib, hltE⟩)
        have hdm : (eIdx N e : ℕ) * I.P.W.ib + (r - I.rInc) % I.P.W.ib = r - I.rInc := by
          rw [heIdx, Nat.mul_comm]; exact Nat.div_add_mod _ _
        have heq : I.rInc + (eIdx N e : ℕ) * I.P.W.ib + (r - I.rInc) % I.P.W.ib = r := by omega
        conv_lhs => rw [← heq]
        rw [I.canonRecBit_inc (I.recOf w) t e _ hmod]
        change (bitsVal w (I.recOff t + I.rInc + (eIdx N e : ℕ) * I.P.W.ib) I.P.W.ib).testBit
          ((r - I.rInc) % I.P.W.ib) = _
        rw [testBit_bitsVal, decide_eq_true hmod, Bool.true_and, Nat.add_assoc, Nat.add_assoc,
          ← Nat.add_assoc I.rInc, heq]

/-- Any hidden assignment `z` satisfying the canonical region equations equals
`canonZ I x (I.recOf (wiresOf x z))`. -/
theorem hid_eq_canonZ (x : Fin I.nIn → Bool) (z : Fin I.numHid → Bool)
    (hCnt : RegionEq (wiresOf x z) I.cOff I.cntSize
      (serialEnc I.CS (nE (N := N) * I.P.W.ib) (pickRule I.cc) I.cntLayout
        (serialRowIn I.cntLayout (nE (N := N) * I.P.W.ib) (wiresOf x z))))
    (hSel : RegionEq (wiresOf x z) I.selGrid.gOff I.selGrid.size
      (gridFill I.selGrid
        (fun k => (wiresOf x z).getD (I.selGrid.srcOff + k) false)
        (I.selGrid.sh (wiresOf x z))))
    (hPay : ∀ e side, RegionEq (wiresOf x z) (I.payGrid e side).gOff (I.payGrid e side).size
      (gridFill (I.payGrid e side)
        (fun k => (wiresOf x z).getD ((I.payGrid e side).srcOff + k) false)
        ((I.payGrid e side).sh (wiresOf x z))))
    (hPad : ∀ i side, RegionEq (wiresOf x z) (I.padOff i side) I.padSize
      (fun k => decide (k < (if I.demInc i side then I.a i else 0)) &&
        (wiresOf x z).getD (I.demOff i side + k) false))
    (hZero : ∀ k < I.payMax, (wiresOf x z).getD (I.zOff + k) false = false) :
    z = I.canonZ x (I.recOf (wiresOf x z)) := by
  set w := wiresOf x z
  funext k
  set idx := I.nIn + k.1
  have hidx_lt : idx < I.total := by have := I.nIn_add_numHid; have := k.2; omega
  have hwz : w.getD idx false = z k := by
    rw [← wiresOf_getD_hid x z k.1 k.2]
  rw [← hwz]
  unfold canonZ
  change w.getD idx false = I.canonWire x (I.recOf w) idx
  by_cases hc : idx < I.cOff
  · have hoff : idx - I.nIn < I.depth * I.recSize := by unfold cOff at hc; omega
    have hrec_pos : 0 < I.recSize := by
      by_contra h0
      have hz : I.recSize = 0 := by omega
      simp [hz] at hoff
    have ht : (idx - I.nIn) / I.recSize < I.depth := div_lt_of_lt_mul hoff
    have hr : (idx - I.nIn) % I.recSize < I.recSize := Nat.mod_lt _ hrec_pos
    have hdm : I.recOff ((idx - I.nIn) / I.recSize) + (idx - I.nIn) % I.recSize = idx := by
      unfold recOff
      have : (idx - I.nIn) / I.recSize * I.recSize + (idx - I.nIn) % I.recSize = idx - I.nIn := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      omega
    conv_lhs => rw [← hdm]
    conv_rhs => rw [← hdm]
    rw [I.canonWire_rec x (I.recOf w) ht hr, I.canonRecBit_recOf w _ _ hr]
  · by_cases hs : idx < I.sOff
    · have hm : idx - I.cOff < I.cntSize := by
        have := I.cOff_add_cntSize; omega
      have heq : I.cOff + (idx - I.cOff) = idx := by omega
      conv_lhs => rw [← heq]
      conv_rhs => rw [← heq]
      rw [hCnt (idx - I.cOff) hm, I.canonWire_cnt x (I.recOf w) hm]
      refine serialEnc_congr I.CS (nE (N := N) * I.P.W.ib) (pickRule I.cc) I.cntLayout ?_ _
      intro b _
      funext j
      have hib : 0 < I.P.W.ib := by
        by_contra h0
        have hj : j.1 < 0 := by
          have : I.P.W.ib = 0 := by omega
          simpa [this] using j.2
        exact Nat.not_lt_zero _ hj
      have hltE : j.1 / I.P.W.ib < nE (N := N) := div_lt_of_lt_mul j.2
      have hmod : j.1 % I.P.W.ib < I.P.W.ib := Nat.mod_lt _ hib
      set e := (eIdx N).symm ⟨j.1 / I.P.W.ib, hltE⟩
      have heIdx : (eIdx N e : ℕ) = j.1 / I.P.W.ib :=
        congrArg Fin.val (Equiv.apply_symm_apply (eIdx N) ⟨j.1 / I.P.W.ib, hltE⟩)
      have hdm : (eIdx N e : ℕ) * I.P.W.ib + j.1 % I.P.W.ib = j.1 := by
        rw [heIdx, Nat.mul_comm]; exact Nat.div_add_mod j.1 I.P.W.ib
      simp only [serialRowIn, canonRowIn]
      rw [dif_pos hltE]
      change _ = (bitsVal w (I.recOff (b + 1) + I.rInc + (eIdx N e : ℕ) * I.P.W.ib)
        I.P.W.ib).testBit (j.1 % I.P.W.ib)
      rw [testBit_bitsVal, decide_eq_true hmod, Bool.true_and, I.cntLayout_in_addr b]
      congr 1
      omega
    · by_cases hp : idx < I.pOff
      · have hm : idx - I.sOff < I.selGrid.size := by
          have := I.sOff_add_selGrid_size; omega
        have heq : I.selGrid.gOff + (idx - I.sOff) = idx := by
          rw [I.selGrid_gOff]; omega
        conv_lhs => rw [← heq]
        conv_rhs => rw [← heq]
        rw [hSel (idx - I.sOff) hm, I.canonWire_sel x (I.recOf w) hm]
        refine gridFill_congr I.selGrid ?_ ?_ _
        · intro j hj
          have hIn := I.selGrid_src_lt_nIn hj
          rw [dif_pos hIn, wiresOf_getD_in x z _ hIn]
        · intro b _
          rw [I.selGrid_sh_eq]
          rfl
      · by_cases hd : idx < I.dOff
        · have hm : idx - I.pOff < 2 * nE (N := N) * I.paySize := by unfold dOff at hd; omega
          obtain ⟨hsz, hhalf, hdm⟩ := slot_decomp hm
          set slot := (idx - I.pOff) / I.paySize
          set rem := (idx - I.pOff) % I.paySize
          set side : Bool := decide (slot % 2 = 1)
          set e := (eIdx N).symm ⟨slot / 2, hhalf⟩
          have heIdx : (eIdx N e : ℕ) = slot / 2 :=
            congrArg Fin.val (Equiv.apply_symm_apply (eIdx N) ⟨slot / 2, hhalf⟩)
          have hrem : rem < (I.payGrid e side).size := by
            rw [I.payGrid_size e side]; exact Nat.mod_lt _ hsz
          have heq : (I.payGrid e side).gOff + rem = idx := by
            change I.pOff + (2 * (eIdx N e : ℕ) + side.toNat) * I.paySize + rem = idx
            rw [heIdx, Nat.add_assoc, hdm]; omega
          conv_lhs => rw [← heq]
          conv_rhs => rw [← heq]
          rw [hPay e side rem hrem, I.canonWire_pay x (I.recOf w) e side hrem]
          refine gridFill_congr (I.payGrid e side)
            (fun _ hj => (I.paySrc_eq_wiresOf x z hZero e side hj).symm) ?_ rem
          intro b _
          rw [I.payGrid_sh_eq]
          rfl
        · by_cases hz : idx < I.zOff
          · have hm : idx - I.dOff < 2 * nI (N := N) * I.padSize := by unfold zOff at hz; omega
            obtain ⟨hsz, hhalf, hdm⟩ := slot_decomp hm
            set slot := (idx - I.dOff) / I.padSize
            set rem := (idx - I.dOff) % I.padSize
            set side : Bool := decide (slot % 2 = 1)
            set i := (iIdx N).symm ⟨slot / 2, hhalf⟩
            have hiIdx : (iIdx N i : ℕ) = slot / 2 :=
              congrArg Fin.val (Equiv.apply_symm_apply (iIdx N) ⟨slot / 2, hhalf⟩)
            have hrem : rem < I.padSize := Nat.mod_lt _ hsz
            have heq : I.padOff i side + rem = idx := by
              change I.dOff + (2 * (iIdx N i : ℕ) + side.toNat) * I.padSize + rem = idx
              rw [hiIdx, Nat.add_assoc, hdm]; omega
            conv_lhs => rw [← heq]
            conv_rhs => rw [← heq]
            rw [hPad i side rem hrem, I.canonWire_pad x (I.recOf w) i side hrem]
            exact (I.padBit_eq_wiresOf x z i side rem).symm
          · have hm : idx - I.zOff < I.payMax := by unfold total at hidx_lt; omega
            have heq : I.zOff + (idx - I.zOff) = idx := by omega
            conv_lhs => rw [← heq]
            conv_rhs => rw [← heq]
            rw [hZero (idx - I.zOff) hm, I.canonWire_zero x (I.recOf w) (idx - I.zOff)]

/-! ## 4. Congruence of `canonZ` in `rec` -/

/-- `canonZ I x rec` depends only on `rec t` for `t < I.depth`. -/
theorem canonZ_congr (x : Fin I.nIn → Bool) {rec₁ rec₂ : ℕ → RecVals N}
    (h : ∀ t < I.depth, rec₁ t = rec₂ t) :
    I.canonZ x rec₁ = I.canonZ x rec₂ := by
  funext k
  unfold canonZ
  set idx := I.nIn + k.1
  have h1 : ¬ idx < I.nIn := Nat.not_lt.mpr (Nat.le_add_right _ _)
  unfold canonWire
  rw [dif_neg h1, dif_neg h1]
  by_cases hc : idx < I.cOff
  · rw [if_pos hc, if_pos hc]
    have hoff : idx - I.nIn < I.depth * I.recSize := by unfold cOff at hc; omega
    have ht : (idx - I.nIn) / I.recSize < I.depth := div_lt_of_lt_mul hoff
    simp only [canonRecBit, h _ ht]
  · rw [if_neg hc, if_neg hc]
    by_cases hs : idx < I.sOff
    · rw [if_pos hs, if_pos hs]
      refine serialEnc_congr I.CS (nE (N := N) * I.P.W.ib) (pickRule I.cc) I.cntLayout ?_ _
      intro b hb
      funext j
      change b + 1 < I.depth at hb
      simp only [canonRowIn, h (b + 1) hb]
    · rw [if_neg hs, if_neg hs]
      by_cases hp : idx < I.pOff
      · rw [if_pos hp, if_pos hp]
        refine gridFill_congr I.selGrid (fun _ _ => rfl) (fun b hb => ?_) _
        change b < I.depth at hb
        rw [h b hb]
      · rw [if_neg hp, if_neg hp]
        by_cases hd : idx < I.dOff
        · rw [if_pos hd, if_pos hd]
          dsimp only
          by_cases hltE : (idx - I.pOff) / I.paySize / 2 < nE (N := N)
          · rw [dif_pos hltE, dif_pos hltE]
            refine gridFill_congr _ (fun _ _ => rfl) (fun b hb => ?_) _
            change b < I.depth at hb
            rw [h b hb]
          · rw [dif_neg hltE, dif_neg hltE]
        · rw [if_neg hd, if_neg hd]

end S1Inst

end Superlinear.CompressionBridge
