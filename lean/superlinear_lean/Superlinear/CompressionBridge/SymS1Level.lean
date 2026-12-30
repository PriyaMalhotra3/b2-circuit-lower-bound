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
# Level-by-Level Check Semantics for Symbolic `S1` Template Kernels (`compression.md §§1, 8`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge


/-! ## Level records from canonical regions -/

namespace S1Inst

variable {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'} (I : S1Inst T)

/-- Standing size hypotheses of an instance. -/
structure Good : Prop where
  hd : 1 ≤ I.depth
  hW1 : 1 ≤ I.Wc
  hWc : pickWidthOK I.cc I.depth I.Wc
  hle : ∀ i, I.a i ≤ I.depth * T.d_vec I.gI i

/-- The input part of `w` is the packed `(de, se)`. -/
def InputIs (w : List Bool) (de : DemAssign N I.a) (se : SupAssign N (fun e => I.ι.1 + I.ι.2 e)) :
    Prop :=
  ∀ k (hk : k < I.nIn), w.getD k false = packIncAssign N I.v I.a I.ι de se ⟨k, hk⟩

/-- All hidden regions other than the records hold their canonical fills (computed from `w`). -/
structure Regions (w : List Bool) : Prop where
  cnt : RegionEq w I.cOff I.cntSize (serialEnc I.CS (nE (N := N) * I.P.W.ib) (pickRule I.cc)
    I.cntLayout (serialRowIn I.cntLayout (nE (N := N) * I.P.W.ib) w))
  sel : RegionEq w I.selGrid.gOff I.selGrid.size
    (gridFill I.selGrid (fun k => w.getD (I.selGrid.srcOff + k) false) (I.selGrid.sh w))
  pay : ∀ e side, RegionEq w (I.payGrid e side).gOff (I.payGrid e side).size
    (gridFill (I.payGrid e side) (fun k => w.getD ((I.payGrid e side).srcOff + k) false)
      ((I.payGrid e side).sh w))
  pad : ∀ i side, RegionEq w (I.padOff i side) I.padSize
    (fun k => decide (k < (if I.demInc i side then I.a i else 0)) &&
      w.getD (I.demOff i side + k) false)
  zero : ∀ k < I.payMax, w.getD (I.zOff + k) false = false

/-- Shift values of the decoded records are within the window sizes. -/
def ShBounds (w : List Bool) : Prop :=
  ∀ b < I.depth, (I.recOf w b).s ≤ I.P.W.sm ∧ ∀ e, (I.recOf w b).S e ≤ I.P.W.Sm

/-- Window lemma for a grid: cell `(b, k)` shows the source shifted by the block sums. -/
lemma grid_window {G : GridParams} {w : List Bool}
    (hreg : RegionEq w G.gOff G.size
      (gridFill G (fun k => w.getD (G.srcOff + k) false) (G.sh w)))
    {b k : ℕ} (hb : b < G.R)
    (hk : k + ∑ b' ∈ Finset.Ico b (G.R - 1), G.sh w b' < G.S)
    (hsm : ∀ b' < G.R - 1, G.sh w b' ≤ G.smax) :
    w.getD (G.gOff + (b * G.S + k) * G.cs) false =
        (decide (k + ∑ b' ∈ Finset.Ico b (G.R - 1), G.sh w b' < G.srcLen) &&
          w.getD (G.srcOff + (k + ∑ b' ∈ Finset.Ico b (G.R - 1), G.sh w b')) false) ∧
      w.getD (G.gOff + (b * G.S + k) * G.cs + 1) false =
        decide (k + ∑ b' ∈ Finset.Ico b (G.R - 1), G.sh w b' = G.srcLen) := by
  have hcs := G.three_le_cs
  have hidx : b * G.S + k < G.R * G.S := by
    have : (b + 1) * G.S ≤ G.R * G.S := Nat.mul_le_mul_right _ hb
    rw [Nat.succ_mul] at this; omega
  have h1 : (b * G.S + k) * G.cs + 1 < G.size := by
    unfold GridParams.size
    have : (b * G.S + k + 1) * G.cs ≤ (G.R * G.S + G.smax) * G.cs :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this; omega
  refine ⟨?_, ?_⟩
  · rw [hreg _ (by omega), gridFill_val G _ _ b k hb hk hsm]
  · rw [Nat.add_assoc, hreg _ h1, gridFill_mark G _ _ b k hb hk hsm]

/-- Block sums of the selector grid are the record selector offsets. -/
lemma selGrid_sum (w : List Bool) (t : ℕ) :
    ∑ b' ∈ Finset.Ico t (I.selGrid.R - 1), I.selGrid.sh w b' = recσ 0 I.depth (I.recOf w) t := by
  simp only [recσ, zero_add, I.selGrid_sh_eq]
  rfl

/-- Block sums of a payload grid are the record payload offsets. -/
lemma payGrid_sum (w : List Bool) (e : N.E) (side : Bool) (t : ℕ) :
    ∑ b' ∈ Finset.Ico t ((I.payGrid e side).R - 1), (I.payGrid e side).sh w b' =
      recO 0 I.depth (I.recOf w) t e := by
  simp only [recO, Pi.zero_apply, zero_add, I.payGrid_sh_eq]
  rfl

end S1Inst

namespace S1Inst

variable {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'} (I : S1Inst T)

/-- Streams of the instance's `(de, se)`. -/
noncomputable abbrev D (de : DemAssign N I.a) (se : SupAssign N (fun e => I.ι.1 + I.ι.2 e)) :
    PathStreams N :=
  streamsOf I.a I.ι I.v de se

lemma input_sel {w : List Bool} {de : DemAssign N I.a}
    {se : SupAssign N (fun e => I.ι.1 + I.ι.2 e)} (hin : I.InputIs w de se) {j : ℕ}
    (hj : j < I.ι.1) : w.getD (I.selGrid.srcOff + j) false = (I.D de se).sel j := by
  have hmem := I.refEnd_mem_incSupEnds
  have hk : j < I.ι.1 + I.ι.2 (refEnd N I.v).1 := by omega
  change w.getD (supEndOff N I.v I.a I.ι (refEnd N I.v) + j) false = _
  rw [hin _ (supEndOff_lt hmem hk), packIncAssign_supEnd de se hmem hk]
  simp only [D, streamsOf, dif_pos hj, selEndAt, refEnd]
  by_cases hs : N.supSrc (N.every_vertex_has_edge I.v).choose = I.v
  · simp only [hs, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      splitFinAdd]
    rfl
  · simp only [hs, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, splitFinAdd]
    rfl

lemma input_payS {w : List Bool} {de : DemAssign N I.a}
    {se : SupAssign N (fun e => I.ι.1 + I.ι.2 e)} (hin : I.InputIs w de se) {e : N.E}
    (he : N.supSrc e = I.v) {j : ℕ} (hj : j < I.ι.2 e) :
    w.getD ((I.payGrid e false).srcOff + j) false = (I.D de se).payS e j := by
  have hinc : I.supInc e false := by simp only [supInc]; exact he
  have hmem : (e, false) ∈ incSupEnds N I.v := (I.supInc_iff_mem_incSupEnds e false).mp hinc
  have hk : I.ι.1 + j < I.ι.1 + I.ι.2 (e, false).1 := by simp only; omega
  have hoff : (I.payGrid e false).srcOff + j = supEndOff N I.v I.a I.ι (e, false) + (I.ι.1 + j) :=
    by simp only [payGrid, if_pos hinc]; omega
  rw [hoff, hin _ (supEndOff_lt hmem hk), packIncAssign_supEnd de se hmem hk]
  simp only [D, streamsOf, dif_pos hj]
  rfl

lemma input_payD {w : List Bool} {de : DemAssign N I.a}
    {se : SupAssign N (fun e => I.ι.1 + I.ι.2 e)} (hin : I.InputIs w de se) {e : N.E}
    (he : N.supDst e = I.v) {j : ℕ} (hj : j < I.ι.2 e) :
    w.getD ((I.payGrid e true).srcOff + j) false = (I.D de se).payD e j := by
  have hinc : I.supInc e true := by simp only [supInc]; exact he
  have hmem : (e, true) ∈ incSupEnds N I.v := (I.supInc_iff_mem_incSupEnds e true).mp hinc
  have hk : I.ι.1 + j < I.ι.1 + I.ι.2 (e, true).1 := by simp only; omega
  have hoff : (I.payGrid e true).srcOff + j = supEndOff N I.v I.a I.ι (e, true) + (I.ι.1 + j) :=
    by simp only [payGrid, if_pos hinc]; omega
  rw [hoff, hin _ (supEndOff_lt hmem hk), packIncAssign_supEnd de se hmem hk]
  simp only [D, streamsOf, dif_pos hj]
  rfl

lemma input_dem {w : List Bool} {de : DemAssign N I.a}
    {se : SupAssign N (fun e => I.ι.1 + I.ι.2 e)} (hin : I.InputIs w de se) {i : N.I}
    (side : Bool) (hi : I.demInc i side) (j : ℕ) :
    (decide (j < (if I.demInc i side then I.a i else 0)) && w.getD (I.demOff i side + j) false)
      = (if side then (I.D de se).demW i j else (I.D de se).demU i j) := by
  rw [if_pos hi]
  by_cases hj : j < I.a i
  · rw [decide_eq_true hj, Bool.true_and]
    cases side
    · have hs : N.demSrc i = I.v := by simpa [demInc] using hi
      simp only [demOff, Bool.false_eq_true, ↓reduceIte]
      rw [hin _ (demSrcOff_lt hs hj), packIncAssign_demSrc de se hs hj]
      simp only [D, streamsOf, dif_pos hj]
    · have hs : N.demDst i = I.v := by simpa [demInc] using hi
      simp only [demOff, ↓reduceIte]
      rw [hin _ (demDstOff_lt hs hj), packIncAssign_demDst de se hs hj]
      simp only [D, streamsOf, dif_pos hj]
  · rw [decide_eq_false hj, Bool.false_and]
    cases side <;> simp [D, streamsOf, dif_neg hj]

lemma and_shift_eq {L s k : ℕ} {f g : ℕ → Bool} (hfg : ∀ j < L, f j = g j) :
    (decide (k + s < L) && f (k + s)) = (decide (s + k < L) && g (s + k)) := by
  rw [Nat.add_comm k s]
  by_cases h : s + k < L
  · rw [decide_eq_true h, Bool.true_and, Bool.true_and, hfg _ h]
  · rw [decide_eq_false h, Bool.false_and, Bool.false_and]

/-- Canonical regions give the record-check input hypotheses at level-record `t`. -/
theorem recInput_of_regions (G : I.Good) (base : ℕ) {w : List Bool} {de : DemAssign N I.a}
    {se : SupAssign N (fun e => I.ι.1 + I.ι.2 e)} (hin : I.InputIs w de se)
    (hR : I.Regions w) (hsh : I.ShBounds w) {t : ℕ} (ht : t < I.depth)
    (hσ : recσ 0 I.depth (I.recOf w) (t + 1) ≤ I.ι.1)
    (ho : ∀ e, recO 0 I.depth (I.recOf w) (t + 1) e ≤ I.ι.2 e) :
    RecInput T I.gI I.P.W (I.D de se) I.v (recV 0 I.depth (I.recOf w) (t + 1))
      (recσ 0 I.depth (I.recOf w) (t + 1)) (recO 0 I.depth (I.recOf w) (t + 1)) t
      (I.recOf w t) (I.recY base w t) := by
  have hbR : t + 1 < I.depth + 1 := by omega
  have hsmS : ∀ b' < I.selGrid.R - 1, I.selGrid.sh w b' ≤ I.selGrid.smax := fun b' hb' => by
    rw [I.selGrid_sh_eq]; exact (hsh b' hb').1
  have hsmP : ∀ e side, ∀ b' < (I.payGrid e side).R - 1,
      (I.payGrid e side).sh w b' ≤ (I.payGrid e side).smax := fun e side b' hb' => by
    rw [I.payGrid_sh_eq]; exact (hsh b' hb').2 e
  have hpm : ∀ e, I.ι.2 e ≤ I.payMax := fun e =>
    Finset.le_sup (f := I.ι.2) (Finset.mem_univ e)
  have hselW : ∀ k < I.P.W.sm,
      w.getD (I.selGrid.gOff + ((t + 1) * I.selGrid.S + k) * I.selGrid.cs) false =
        (decide (k + recσ 0 I.depth (I.recOf w) (t + 1) < I.ι.1) &&
          w.getD (I.selGrid.srcOff + (k + recσ 0 I.depth (I.recOf w) (t + 1))) false) ∧
      w.getD (I.selGrid.gOff + ((t + 1) * I.selGrid.S + k) * I.selGrid.cs + 1) false =
        decide (k + recσ 0 I.depth (I.recOf w) (t + 1) = I.ι.1) := by
    intro k hk
    have h := grid_window hR.sel (b := t + 1) (k := k) hbR
      (by rw [I.selGrid_sum]; change _ < I.ι.1 + I.P.W.sm + 1; omega) hsmS
    rw [I.selGrid_sum] at h
    exact h
  have hpayW : ∀ e side, ∀ k < I.P.W.Sm,
      w.getD ((I.payGrid e side).gOff + ((t + 1) * I.Spay + k) * (I.P.W.bS + 3)) false =
        (decide (k + recO 0 I.depth (I.recOf w) (t + 1) e < I.ι.2 e) &&
          w.getD ((I.payGrid e side).srcOff + (k + recO 0 I.depth (I.recOf w) (t + 1) e))
            false) ∧
      w.getD ((I.payGrid e side).gOff + ((t + 1) * I.Spay + k) * (I.P.W.bS + 3) + 1) false =
        decide (k + recO 0 I.depth (I.recOf w) (t + 1) e = I.ι.2 e) := by
    intro e side k hk
    have h := grid_window (hR.pay e side) (b := t + 1) (k := k) hbR
      (by
        rw [I.payGrid_sum]
        change _ < I.payMax + I.P.W.Sm + 1
        have := ho e; have := hpm e; omega) (hsmP e side)
    rw [I.payGrid_sum] at h
    exact h
  refine
    { hσ := hσ
      ho := ho
      hGE := fun e => ?_
      hJ := I.fval_recY_J base w t
      hS := I.fval_recY_S base w t
      hSS := fun e => I.fval_recY_SS base w t e
      hInc := fun e => I.fval_recY_Inc base w t e
      hselV := fun k hk => ?_
      hselM := fun k hk => ?_
      hpM := fun e k hk => ?_
      hpS := fun e he k hk => ?_
      hpD := fun e he k hk => ?_
      hdS := fun i hi k hk => ?_
      hdD := fun i hi k hk => ?_ }
  · rw [I.recGE_recY]
    have h := I.cnt_out_eq G.hd G.hW1 G.hWc w hR.cnt t ht e
    simp only [Nat.add_assoc] at h ⊢
    exact h
  · rw [I.recY_sel_val base w t k hk, (hselW k hk).1]
    exact and_shift_eq fun j hj => I.input_sel hin hj
  · rw [I.recY_sel_mark base w t k hk, (hselW k hk).2, Nat.add_comm]
    rfl
  · rw [I.recY_PS_mark base w t e k hk, (hpayW e false k hk).2, Nat.add_comm]
    rfl
  · rw [I.recY_PS_val base w t e k hk, (hpayW e false k hk).1]
    exact and_shift_eq fun j hj => I.input_payS hin he hj
  · rw [I.recY_PD_val base w t e k hk, (hpayW e true k hk).1]
    exact and_shift_eq fun j hj => I.input_payD hin he hj
  · have hkd : k < I.P.W.dm := lt_of_lt_of_le hk (I.P.hW.2.2 _ _)
    have hidx : t * T.d_vec I.gI i + k < I.padSize := by
      have h1 : T.d_vec I.gI i ≤ I.P.W.dm := I.P.hW.2.2 _ _
      have h2 : t * T.d_vec I.gI i ≤ t * I.P.W.dm := Nat.mul_le_mul_left _ h1
      have h3 : t * I.P.W.dm + I.P.W.dm ≤ (I.depth + 1) * I.P.W.dm := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      unfold padSize; omega
    have hdi : I.demInc i false := by simp only [demInc]; exact hi
    rw [I.recY_DS base w t i k hkd, hR.pad i false _ hidx]
    dsimp only
    rw [I.input_dem hin false hdi]
    rfl
  · have hkd : k < I.P.W.dm := lt_of_lt_of_le hk (I.P.hW.2.2 _ _)
    have hidx : t * T.d_vec I.gI i + k < I.padSize := by
      have h1 : T.d_vec I.gI i ≤ I.P.W.dm := I.P.hW.2.2 _ _
      have h2 : t * T.d_vec I.gI i ≤ t * I.P.W.dm := Nat.mul_le_mul_left _ h1
      have h3 : t * I.P.W.dm + I.P.W.dm ≤ (I.depth + 1) * I.P.W.dm := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      unfold padSize; omega
    have hdi : I.demInc i true := by simp only [demInc]; exact hi
    rw [I.recY_DD base w t i k hkd, hR.pad i true _ hidx]
    dsimp only
    rw [I.input_dem hin true hdi]
    rfl

end S1Inst


namespace S1Inst

variable {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'} (I : S1Inst T)

/-! ### Decomposition of the constraint list -/

lemma holds_flatMap {α : Type*} (L : List α) (f : α → List FCon) (w : List Bool) :
    FCons.Holds (L.flatMap f) w ↔ ∀ x ∈ L, FCons.Holds (f x) w := by
  simp only [FCons.Holds, List.mem_flatMap, forall_exists_index, and_imp]
  exact ⟨fun h x hx C hC => h C x hx hC, fun h C x hx hC => h x hx C hC⟩

lemma holds_map {α : Type*} (L : List α) (f : α → FCon) (w : List Bool) :
    FCons.Holds (L.map f) w ↔ ∀ x ∈ L, (f x).Holds w := by
  simp [FCons.Holds]

/-- The kernel constraints hold iff each component holds. -/
theorem holds_s1Cons_iff (w : List Bool) :
    FCons.Holds I.s1Cons w ↔
      (I.recCon (tagRec I.P)).Holds w ∧ I.selFinal.Holds w ∧ I.zeroCon.Holds w ∧
      (∀ e : N.E, (bitCon ((I.payGrid e false).gOff + 1) true).Holds w) ∧
      (∀ ep : N.E × Bool, I.supInc ep.1 ep.2 →
        (eqRangeCon (supEndOff N I.v I.a I.ι ep)
          (supEndOff N I.v I.a I.ι (refEnd N I.v)) I.ι.1).Holds w) ∧
      (∀ i side, FCons.Holds (I.padCons i side) w) ∧
      FCons.Holds (gridCons I.selGrid) w ∧
      (∀ e side, FCons.Holds (gridCons (I.payGrid e side)) w) ∧
      FCons.Holds (serialCons I.CS (nE (N := N) * I.P.W.ib) (pickRule I.cc) I.cntLayout) w := by
  simp only [s1Cons, FCons.holds_append, FCons.holds_cons, FCons.holds_nil, and_true,
    FCons.holds_map_shiftTag]
  simp only [payFinals, agreeCons, padConsAll, holds_flatMap, holds_map, List.mem_filter,
    Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq, Prod.forall,
    true_implies]
  tauto

/-- The record constraint holds iff every level record satisfies `RecProp`. -/
theorem recCon_holds_iff (base : ℕ) (w : List Bool) :
    (I.recCon base).Holds w ↔ ∀ t < I.depth, RecProp T I.v I.gI I.P.W (I.recY base w t) := by
  unfold FCon.Holds
  exact forall₂_congr fun t _ => recCheck_iff T I.v I.gI I.P.W _

lemma recProp_bounds {y : ℕ → Bool} (h : RecProp T I.v I.gI I.P.W y) :
    fval y (I.P.W.oS (nE (N := N))) I.P.W.bs ≤ I.P.W.sm ∧
      ∀ e, fval y (I.P.W.oSS (nE (N := N)) + (eIdx N e : ℕ) * I.P.W.bS) I.P.W.bS ≤ I.P.W.Sm := by
  obtain ⟨gE, _, hj, _, hs, hSS, _⟩ := (recProp_iff_exists T I.v I.gI I.P.W y).mp h
  refine ⟨?_, fun e => ?_⟩
  · rw [hs]; exact I.P.hW.1 _ _
  · rw [hSS e]; exact I.P.hW.2.1 _ _ _

lemma shBounds_of (base : ℕ) (w : List Bool)
    (h : ∀ t < I.depth, RecProp T I.v I.gI I.P.W (I.recY base w t)) : I.ShBounds w :=
  fun b hb => by
    obtain ⟨h1, h2⟩ := I.recProp_bounds (h b hb)
    rw [I.fval_recY_S] at h1
    exact ⟨h1, fun e => by have := h2 e; rw [I.fval_recY_SS] at this; exact this⟩

/-- Under shift bounds, the gadget constraints hold iff the regions are canonical. -/
theorem regions_iff (G : I.Good) (w : List Bool) (hsh : I.ShBounds w) :
    (FCons.Holds (serialCons I.CS (nE (N := N) * I.P.W.ib) (pickRule I.cc) I.cntLayout) w ∧
      FCons.Holds (gridCons I.selGrid) w ∧
      (∀ e side, FCons.Holds (gridCons (I.payGrid e side)) w) ∧
      (∀ i side, FCons.Holds (I.padCons i side) w) ∧ I.zeroCon.Holds w) ↔ I.Regions w := by
  have hsel := gridCons_holds_iff I.selGrid w I.selGrid_R I.selGrid_smax_lt
    I.selGrid_srcLen_lt (fun b hb => by rw [I.selGrid_sh_eq]; exact (hsh b hb).1)
    I.selGrid_srcOut I.selGrid_shOut
  have hpay := fun e side => gridCons_holds_iff (I.payGrid e side) w (I.payGrid_R e side)
    (I.payGrid_smax_lt e side) (I.payGrid_srcLen_lt e side)
    (fun b hb => by rw [I.payGrid_sh_eq]; exact (hsh b hb).2 e)
    (I.payGrid_srcOut e side) (I.payGrid_shOut e side)
  have hpad := fun i side => copyPadCons_holds_iff (srcOff := I.demOff i side)
    (dstOff := I.padOff i side) (total := I.padSize) (I.padCons_len_le i side G.hle) w
  have hcnt := serialCons_holds_iff I.CS (nE (N := N) * I.P.W.ib) (pickRule I.cc) I.cntLayout w
  have hz := zeroRangeCon_holds_iff I.zOff I.payMax w
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hcnt.mp h1, hsel.mp h2, fun e side => (hpay e side).mp (h3 e side),
      fun i side => (hpad i side).mp (h4 i side), hz.mp h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hcnt.mpr h1, hsel.mpr h2, fun e side => (hpay e side).mpr (h3 e side),
      fun i side => (hpad i side).mpr (h4 i side), hz.mpr h5⟩

/-! ### Offsets along the records -/

lemma recσ_succ_bot (σ₀ n : ℕ) (rec : ℕ → RecVals N) {t : ℕ} (ht : t < n) :
    recσ σ₀ n rec t = recσ σ₀ n rec (t + 1) + (rec t).s := by
  simp only [recσ, Finset.sum_eq_sum_Ico_succ_bot ht]
  ring

lemma recO_succ_bot (o₀ : N.E → ℕ) (n : ℕ) (rec : ℕ → RecVals N) {t : ℕ} (ht : t < n)
    (e : N.E) : recO o₀ n rec t e = recO o₀ n rec (t + 1) e + (rec t).S e := by
  simp only [recO, Finset.sum_eq_sum_Ico_succ_bot ht]
  ring

lemma recσ_anti (σ₀ n : ℕ) (rec : ℕ → RecVals N) {t t' : ℕ} (h : t ≤ t') :
    recσ σ₀ n rec t' ≤ recσ σ₀ n rec t := by
  unfold recσ
  have := Finset.sum_le_sum_of_subset (f := fun t'' => (rec t'').s)
    (Finset.Ico_subset_Ico_left h : Finset.Ico t' n ⊆ Finset.Ico t n)
  omega

lemma recO_anti (o₀ : N.E → ℕ) (n : ℕ) (rec : ℕ → RecVals N) {t t' : ℕ} (h : t ≤ t')
    (e : N.E) : recO o₀ n rec t' e ≤ recO o₀ n rec t e := by
  unfold recO
  have := Finset.sum_le_sum_of_subset (f := fun t'' => (rec t'').S e)
    (Finset.Ico_subset_Ico_left h : Finset.Ico t' n ⊆ Finset.Ico t n)
  omega

/-- Selector agreement of `se` at the instance vertex (the `hAgree` condition of `K`). -/
def Agree (se : SupAssign N (fun e => I.ι.1 + I.ι.2 e)) : Prop :=
  (∀ e : N.E, N.supSrc e = I.v →
      (splitFinAdd (se e).1).1 = selEndAt I.v se (N.every_vertex_has_edge I.v).choose) ∧
    (∀ e : N.E, N.supDst e = I.v →
      (splitFinAdd (se e).2).1 = selEndAt I.v se (N.every_vertex_has_edge I.v).choose)

lemma zmod2_eq_of_decide {x y : ZMod 2} (h : decide (x = 1) = decide (y = 1)) : x = y := by
  rw [← bz_decide_eq_one x, ← bz_decide_eq_one y, h]

/-- Selector bits of an incident endpoint, read from the input. -/
lemma input_end {w : List Bool} {de : DemAssign N I.a}
    {se : SupAssign N (fun e => I.ι.1 + I.ι.2 e)} (hin : I.InputIs w de se) {ep : N.E × Bool}
    (hep : I.supInc ep.1 ep.2) {k : ℕ} (hk : k < I.ι.1) :
    w.getD (supEndOff N I.v I.a I.ι ep + k) false =
      decide ((if ep.2 then (splitFinAdd (se ep.1).2).1 else (splitFinAdd (se ep.1).1).1)
        ⟨k, hk⟩ = 1) := by
  have hmem := (I.supInc_iff_mem_incSupEnds ep.1 ep.2).mp hep
  have hk' : k < I.ι.1 + I.ι.2 ep.1 := by omega
  rw [hin _ (supEndOff_lt hmem hk'), packIncAssign_supEnd de se hmem hk']
  cases ep.2 <;> rfl

lemma agree_iff {w : List Bool} {de : DemAssign N I.a}
    {se : SupAssign N (fun e => I.ι.1 + I.ι.2 e)} (hin : I.InputIs w de se) :
    (∀ ep : N.E × Bool, I.supInc ep.1 ep.2 →
      (eqRangeCon (supEndOff N I.v I.a I.ι ep)
        (supEndOff N I.v I.a I.ι (refEnd N I.v)) I.ι.1).Holds w) ↔ I.Agree se := by
  have href : ∀ k (hk : k < I.ι.1), w.getD (supEndOff N I.v I.a I.ι (refEnd N I.v) + k) false =
      decide (selEndAt I.v se (N.every_vertex_has_edge I.v).choose ⟨k, hk⟩ = 1) := by
    intro k hk
    have := I.input_sel hin hk
    simp only [D, streamsOf, dif_pos hk] at this
    exact this
  constructor
  · intro h
    refine ⟨fun e he => funext fun k => ?_, fun e he => funext fun k => ?_⟩
    · have hinc : I.supInc (e, false).1 (e, false).2 := by simp only [supInc]; exact he
      have h1 := (eqRangeCon_holds_iff _ _ _ w).mp (h (e, false) hinc) k k.2
      rw [I.input_end hin hinc k.2, href k k.2] at h1
      exact zmod2_eq_of_decide h1
    · have hinc : I.supInc (e, true).1 (e, true).2 := by simp only [supInc]; exact he
      have h1 := (eqRangeCon_holds_iff _ _ _ w).mp (h (e, true) hinc) k k.2
      rw [I.input_end hin hinc k.2, href k k.2] at h1
      exact zmod2_eq_of_decide h1
  · intro hA ep hep
    refine (eqRangeCon_holds_iff _ _ _ w).mpr fun k hk => ?_
    rw [I.input_end hin hep hk, href k hk]
    rcases ep with ⟨e, _ | _⟩
    · have he : N.supSrc e = I.v := by simpa [supInc] using hep
      simp only [Bool.false_eq_true, ↓reduceIte, hA.1 e he]
    · have he : N.supDst e = I.v := by simpa [supInc] using hep
      simp only [↓reduceIte, hA.2 e he]

/-- The end mark of cell `(0, 0)` of a grid. -/
lemma grid_final {G : GridParams} {w : List Bool}
    (hreg : RegionEq w G.gOff G.size
      (gridFill G (fun k => w.getD (G.srcOff + k) false) (G.sh w)))
    (hR1 : 1 ≤ G.R) (hk : ∑ b' ∈ Finset.Ico 0 (G.R - 1), G.sh w b' < G.S)
    (hsm : ∀ b' < G.R - 1, G.sh w b' ≤ G.smax) :
    w.getD (G.gOff + 1) false =
      decide (∑ b' ∈ Finset.Ico 0 (G.R - 1), G.sh w b' = G.srcLen) := by
  have h := (grid_window hreg (b := 0) (k := 0) (by omega) (by simpa using hk) hsm).2
  simpa using h

end S1Inst


namespace S1Inst

variable {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'} (I : S1Inst T)

/-- From valid shift bounds at level-record `t + 1`, a valid record check yields `LevelAt`. -/
lemma levelAt_of_recProp (G : I.Good) {w : List Bool} {de : DemAssign N I.a}
    {se : SupAssign N (fun e => I.ι.1 + I.ι.2 e)} (hin : I.InputIs w de se)
    (hR : I.Regions w) (hsh : I.ShBounds w) {t : ℕ} (ht : t < I.depth)
    (hσ : recσ 0 I.depth (I.recOf w) (t + 1) ≤ I.ι.1)
    (ho : ∀ e, recO 0 I.depth (I.recOf w) (t + 1) e ≤ I.ι.2 e) :
    RecProp T I.v I.gI I.P.W (I.recY (tagRec I.P) w t) ↔
      LevelAt T I.gI (I.D de se) I.v (recV 0 I.depth (I.recOf w) (t + 1))
        (recσ 0 I.depth (I.recOf w) (t + 1)) (recO 0 I.depth (I.recOf w) (t + 1)) t
        (I.recOf w t) := by
  have hy := I.recInput_of_regions G (tagRec I.P) hin hR hsh ht hσ ho
  rw [recProp_iff_exists, ← recCore_iff_levelAt T I.gI I.P.hW hy]
  constructor
  · rintro ⟨gE, hgE, hc⟩
    have : gE = ratTemplatePickGE T (recV 0 I.depth (I.recOf w) (t + 1)) :=
      funext fun e => Fin.ext ((hgE e).trans (hy.hGE e))
    subst this
    exact hc
  · intro hc
    exact ⟨_, fun e => (hy.hGE e).symm, hc⟩

/-- Forward direction: valid constraints give canonical regions, correct records, exact
consumption and selector agreement. -/
theorem forward (G : I.Good) {w : List Bool} {de : DemAssign N I.a}
    {se : SupAssign N (fun e => I.ι.1 + I.ι.2 e)} (hin : I.InputIs w de se)
    (h : FCons.Holds I.s1Cons w) :
    I.Regions w ∧ LevelsOK T I.gI (I.D de se) I.v 0 0 0 I.depth (I.recOf w) ∧
      FinalOK (I.D de se) 0 0 I.depth (I.recOf w) ∧ I.Agree se := by
  obtain ⟨hrec, hsf, hz, hpf, hag, hpad, hsel, hpay, hcnt⟩ := (I.holds_s1Cons_iff w).mp h
  have hRP := (I.recCon_holds_iff _ w).mp hrec
  have hsh := I.shBounds_of _ w hRP
  have hR := (I.regions_iff G w hsh).mp ⟨hcnt, hsel, hpay, hpad, hz⟩
  have hlev : ∀ t < I.depth, recσ 0 I.depth (I.recOf w) (t + 1) ≤ I.ι.1 →
      (∀ e, recO 0 I.depth (I.recOf w) (t + 1) e ≤ I.ι.2 e) →
      LevelAt T I.gI (I.D de se) I.v (recV 0 I.depth (I.recOf w) (t + 1))
        (recσ 0 I.depth (I.recOf w) (t + 1)) (recO 0 I.depth (I.recOf w) (t + 1)) t
        (I.recOf w t) := fun t ht hσ ho =>
    (I.levelAt_of_recProp G hin hR hsh ht hσ ho).mp (hRP t ht)
  have hb : ∀ m, m ≤ I.depth → recσ 0 I.depth (I.recOf w) (I.depth - m) ≤ I.ι.1 ∧
      ∀ e, recO 0 I.depth (I.recOf w) (I.depth - m) e ≤ I.ι.2 e := by
    intro m
    induction m with
    | zero => intro _; simp [recσ_self, recO_self]
    | succ m ih =>
      intro hm
      obtain ⟨hσ, ho⟩ := ih (by omega)
      have ht : I.depth - (m + 1) < I.depth := by omega
      have he : I.depth - (m + 1) + 1 = I.depth - m := by omega
      rw [← he] at hσ ho
      obtain ⟨j, hj, -, hs, hS, -, -⟩ := hlev _ ht hσ ho
      have h1 := hj.1
      have h3 := hj.2.2
      simp only [D, streamsOf] at h1 h3
      refine ⟨?_, fun e => ?_⟩
      · rw [recσ_succ_bot _ _ _ ht, hs]; omega
      · rw [recO_succ_bot _ _ _ ht, hS e]; have := h3 e; omega
  have hb' : ∀ t < I.depth, recσ 0 I.depth (I.recOf w) (t + 1) ≤ I.ι.1 ∧
      ∀ e, recO 0 I.depth (I.recOf w) (t + 1) e ≤ I.ι.2 e := fun t ht => by
    have := hb (I.depth - (t + 1)) (by omega)
    rwa [show I.depth - (I.depth - (t + 1)) = t + 1 by omega] at this
  have hb0 := hb I.depth le_rfl
  rw [Nat.sub_self] at hb0
  refine ⟨hR, fun t ht => hlev t ht (hb' t ht).1 (hb' t ht).2, ⟨?_, fun e => ?_⟩,
    (I.agree_iff hin).mp hag⟩
  · have hsmS : ∀ b' < I.selGrid.R - 1, I.selGrid.sh w b' ≤ I.selGrid.smax := fun b' hb' => by
      rw [I.selGrid_sh_eq]; exact (hsh b' hb').1
    have hfin := grid_final hR.sel I.selGrid_R
      (by rw [I.selGrid_sum]; change _ < I.ι.1 + I.P.W.sm + 1; have := hb0.1; omega) hsmS
    rw [I.selGrid_sum, (bitCon_holds_iff _ _ w).mp hsf] at hfin
    exact (of_decide_eq_true hfin.symm)
  · have hsmP : ∀ b' < (I.payGrid e false).R - 1,
        (I.payGrid e false).sh w b' ≤ (I.payGrid e false).smax := fun b' hb' => by
      rw [I.payGrid_sh_eq]; exact (hsh b' hb').2 e
    have hpm : I.ι.2 e ≤ I.payMax := Finset.le_sup (f := I.ι.2) (Finset.mem_univ e)
    have hfin := grid_final (hR.pay e false) (I.payGrid_R e false)
      (by
        rw [I.payGrid_sum]; change _ < I.payMax + I.P.W.Sm + 1
        have := hb0.2 e; omega) hsmP
    rw [I.payGrid_sum, (bitCon_holds_iff _ _ w).mp (hpf e)] at hfin
    exact (of_decide_eq_true hfin.symm)

/-- Backward direction: canonical regions encoding correct records (with exact consumption
and selector agreement) satisfy all constraints. -/
theorem backward (G : I.Good) {w : List Bool} {de : DemAssign N I.a}
    {se : SupAssign N (fun e => I.ι.1 + I.ι.2 e)} (hin : I.InputIs w de se)
    (hR : I.Regions w) (hL : LevelsOK T I.gI (I.D de se) I.v 0 0 0 I.depth (I.recOf w))
    (hF : FinalOK (I.D de se) 0 0 I.depth (I.recOf w)) (hA : I.Agree se) :
    FCons.Holds I.s1Cons w := by
  have hsh : I.ShBounds w := fun b hb => by
    obtain ⟨j, -, -, hs, hS, -, -⟩ := hL b hb
    exact ⟨by rw [hs]; exact I.P.hW.1 _ _, fun e => by rw [hS e]; exact I.P.hW.2.1 _ _ _⟩
  have hσ0 : recσ 0 I.depth (I.recOf w) 0 = I.ι.1 := hF.1
  have ho0 : ∀ e, recO 0 I.depth (I.recOf w) 0 e = I.ι.2 e := hF.2
  have hσt : ∀ t, recσ 0 I.depth (I.recOf w) t ≤ I.ι.1 := fun t =>
    hσ0 ▸ recσ_anti 0 I.depth (I.recOf w) (Nat.zero_le t)
  have hot : ∀ t e, recO 0 I.depth (I.recOf w) t e ≤ I.ι.2 e := fun t e =>
    ho0 e ▸ recO_anti 0 I.depth (I.recOf w) (Nat.zero_le t) e
  obtain ⟨hcnt, hsel, hpay, hpad, hz⟩ := (I.regions_iff G w hsh).mpr hR
  refine (I.holds_s1Cons_iff w).mpr ⟨?_, ?_, hz, fun e => ?_, (I.agree_iff hin).mpr hA,
    hpad, hsel, hpay, hcnt⟩
  · exact (I.recCon_holds_iff _ w).mpr fun t ht =>
      (I.levelAt_of_recProp G hin hR hsh ht (hσt _) (hot _)).mpr (hL t ht)
  · have hsmS : ∀ b' < I.selGrid.R - 1, I.selGrid.sh w b' ≤ I.selGrid.smax := fun b' hb' => by
      rw [I.selGrid_sh_eq]; exact (hsh b' hb').1
    have hfin := grid_final hR.sel I.selGrid_R
      (by rw [I.selGrid_sum]; change _ < I.ι.1 + I.P.W.sm + 1; have := hσt 0; omega) hsmS
    rw [I.selGrid_sum, hσ0] at hfin
    exact (bitCon_holds_iff _ _ w).mpr (hfin.trans (decide_eq_true rfl))
  · have hsmP : ∀ b' < (I.payGrid e false).R - 1,
        (I.payGrid e false).sh w b' ≤ (I.payGrid e false).smax := fun b' hb' => by
      rw [I.payGrid_sh_eq]; exact (hsh b' hb').2 e
    have hpm : I.ι.2 e ≤ I.payMax := Finset.le_sup (f := I.ι.2) (Finset.mem_univ e)
    have hfin := grid_final (hR.pay e false) (I.payGrid_R e false)
      (by
        rw [I.payGrid_sum]; change _ < I.payMax + I.P.W.Sm + 1
        have := hot 0 e; omega) hsmP
    rw [I.payGrid_sum, ho0 e] at hfin
    exact (bitCon_holds_iff _ _ w).mpr (hfin.trans (decide_eq_true rfl))

end S1Inst

end Superlinear.CompressionBridge
