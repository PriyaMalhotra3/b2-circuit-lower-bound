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
# Symbolic `S1` Template Kernel Program Bounds and Well-Formedness (`compression.md §§1, 8`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

namespace S1Inst

variable {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}

/-! ## Basic layout ordering and region bounds -/

private lemma segOff_le_segTotal {α : Type*} [DecidableEq α] (w : α → ℕ) :
    ∀ (ls : List α) (x : α), segOff w ls x ≤ segTotal w ls
  | [], _ => le_rfl
  | y :: ys, x => by
    simp only [segOff, segTotal, List.map_cons, List.sum_cons]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.add_le_add_left (segOff_le_segTotal w ys x) _

private lemma demOff_add_le_nIn (I : S1Inst T) (i : N.I) (side : Bool) :
    I.demOff i side + (if I.demInc i side then I.a i else 0) ≤ I.nIn := by
  dsimp only [demOff, demInc, nIn]
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hi : N.demSrc i = I.v
    · rw [if_pos hi]
      by_cases ha : I.a i = 0
      · rw [ha, Nat.add_zero]
        exact le_trans (segOff_le_segTotal _ _ _) (by dsimp only [demSrcOff, incNumIn]; omega)
      · have hlt := demSrcOff_lt (N := N) (v := I.v) (a := I.a) (ι := I.ι) hi
          (Nat.sub_lt (Nat.pos_of_ne_zero ha) Nat.zero_lt_one)
        omega
    · rw [if_neg hi, Nat.add_zero]
      exact le_trans (segOff_le_segTotal _ _ _) (by dsimp only [demSrcOff, incNumIn]; omega)
  · simp only [↓reduceIte]
    by_cases hi : N.demDst i = I.v
    · rw [if_pos hi]
      by_cases ha : I.a i = 0
      · rw [ha, Nat.add_zero]
        have hle := segOff_le_segTotal I.a (incDemDst N I.v) i
        dsimp only [demDstOff, incNumIn]
        omega
      · have hlt := demDstOff_lt (N := N) (v := I.v) (a := I.a) (ι := I.ι) hi
          (Nat.sub_lt (Nat.pos_of_ne_zero ha) Nat.zero_lt_one)
        omega
    · rw [if_neg hi, Nat.add_zero]
      have hle := segOff_le_segTotal I.a (incDemDst N I.v) i
      dsimp only [demDstOff, incNumIn]
      omega

private lemma supEndOff_add_le_nIn (I : S1Inst T) (ep : N.E × Bool) (hep : I.supInc ep.1 ep.2) :
    supEndOff N I.v I.a I.ι ep + (I.ι.1 + I.ι.2 ep.1) ≤ I.nIn := by
  have hep' : ep ∈ incSupEnds N I.v := by
    rw [mem_incSupEnds]
    cases hb : ep.2
    · exact Or.inl ⟨rfl, by simpa [supInc, hb] using hep⟩
    · exact Or.inr ⟨rfl, by simpa [supInc, hb] using hep⟩
  by_cases h0 : I.ι.1 + I.ι.2 ep.1 = 0
  · rw [h0, Nat.add_zero]
    rcases ep with ⟨e, side⟩
    cases side
    · have hle := segOff_le_segTotal (fun e' => I.ι.1 + I.ι.2 e') (incSupSrc N I.v) e
      simp only [supEndOff, supSrcOff, nIn, incNumIn, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hle := segOff_le_segTotal (fun e' => I.ι.1 + I.ι.2 e') (incSupDst N I.v) e
      simp only [supEndOff, supDstOff, nIn, incNumIn, ↓reduceIte]
      omega
  · have hlt := supEndOff_lt (N := N) (v := I.v) (a := I.a) (ι := I.ι) hep'
      (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one)
    dsimp only [nIn]
    omega

private lemma refEnd_supInc (I : S1Inst T) :
    I.supInc (refEnd N I.v).1 (refEnd N I.v).2 := by
  dsimp only [refEnd, supInc]
  have h := (N.every_vertex_has_edge I.v).choose_spec
  by_cases hs : N.supSrc (N.every_vertex_has_edge I.v).choose = I.v
  · simp [hs]
  · simp [hs, h.resolve_left hs]

private lemma nIn_le_cOff (I : S1Inst T) : I.nIn ≤ I.cOff := by
  dsimp only [cOff]; omega

private lemma cOff_le_sOff (I : S1Inst T) : I.cOff ≤ I.sOff := by
  dsimp only [sOff]; omega

private lemma sOff_le_pOff (I : S1Inst T) : I.sOff ≤ I.pOff := by
  dsimp only [pOff]; omega

private lemma pOff_le_dOff (I : S1Inst T) : I.pOff ≤ I.dOff := by
  dsimp only [dOff]; omega

private lemma dOff_le_zOff (I : S1Inst T) : I.dOff ≤ I.zOff := by
  dsimp only [zOff]; omega

private lemma zOff_le_total (I : S1Inst T) : I.zOff ≤ I.total := by
  dsimp only [total]; omega

private lemma nIn_le_total (I : S1Inst T) : I.nIn ≤ I.total :=
  le_trans I.nIn_le_cOff <| le_trans I.cOff_le_sOff <| le_trans I.sOff_le_pOff <|
    le_trans I.pOff_le_dOff <| le_trans I.dOff_le_zOff I.zOff_le_total

private lemma nIn_add_numHid_eq_total (I : S1Inst T) : I.nIn + I.numHid = I.total := by
  have := I.nIn_le_total
  dsimp only [numHid]
  omega

private lemma gridCell_lt_size (t S q smax r cs R : ℕ)
    (ht : t + 1 ≤ R) (hq : q + 1 ≤ smax) (hr : r < cs) :
    (S + q) * cs + r + t * (S * cs) < (R * S + smax) * cs := by
  have h1 : (t + 1) * S + q + 1 ≤ R * S + smax := by
    have := Nat.mul_le_mul_right S ht; omega
  calc (S + q) * cs + r + t * (S * cs)
      = ((t + 1) * S + q) * cs + r := by ring
    _ < ((t + 1) * S + q + 1) * cs := by
        rw [Nat.add_one_mul ((t + 1) * S + q) cs]; omega
    _ ≤ (R * S + smax) * cs := Nat.mul_le_mul_right cs h1

private lemma padCell_lt_total (off rem t d dm depth zOff tot : ℕ)
    (hrem : rem < dm) (ht : t < depth) (hd : d ≤ dm)
    (hpad : off + (depth + 1) * dm ≤ zOff) (hz : zOff ≤ tot) :
    off + rem + t * d < tot := by
  have h1 : t * d ≤ t * dm := Nat.mul_le_mul_left t hd
  have h2 : (t + 1) * dm ≤ (depth + 1) * dm := Nat.mul_le_mul_right dm (by omega)
  rw [Nat.add_one_mul] at h2
  omega

private lemma payGrid_end_le_dOff (I : S1Inst T) (e : N.E) (side : Bool) :
    (I.payGrid e side).gOff + I.paySize ≤ I.dOff := by
  dsimp only [payGrid, dOff]
  have he : (eIdx N e : ℕ) < nE (N := N) := (eIdx N e).isLt
  have hto : side.toNat ≤ 1 := by cases side <;> decide
  have h1 : 2 * (eIdx N e : ℕ) + side.toNat + 1 ≤ 2 * nE (N := N) := by omega
  calc I.pOff + (2 * (eIdx N e : ℕ) + side.toNat) * I.paySize + I.paySize
      = I.pOff + (2 * (eIdx N e : ℕ) + side.toNat + 1) * I.paySize := by ring
    _ ≤ I.pOff + 2 * nE (N := N) * I.paySize :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _

private lemma padOff_end_le_zOff (I : S1Inst T) (i : N.I) (side : Bool) :
    I.padOff i side + I.padSize ≤ I.zOff := by
  dsimp only [padOff, zOff]
  have hi : (iIdx N i : ℕ) < nI (N := N) := (iIdx N i).isLt
  have hto : side.toNat ≤ 1 := by cases side <;> decide
  have h1 : 2 * (iIdx N i : ℕ) + side.toNat + 1 ≤ 2 * nI (N := N) := by omega
  calc I.dOff + (2 * (iIdx N i : ℕ) + side.toNat) * I.padSize + I.padSize
      = I.dOff + (2 * (iIdx N i : ℕ) + side.toNat + 1) * I.padSize := by ring
    _ ≤ I.dOff + 2 * nI (N := N) * I.padSize :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _

/-! ## 1. Library positivity -/

private lemma arity_pos (P : SymS1Params T) : 0 < P.W.arity (nE (N := N)) (nI (N := N)) := by
  have hnE : 0 < nE (N := N) := Fintype.card_pos_iff.mpr N.nonemptyE
  have hkb : 0 < P.W.kb := by
    rw [P.hkb]
    exact pickKB_pos _
  have hJ : 0 < P.W.oJ (nE (N := N)) := by
    dsimp only [RecWidths.oJ]
    exact Nat.mul_pos hnE hkb
  dsimp only [RecWidths.arity, RecWidths.oDD, RecWidths.oDS, RecWidths.oPD, RecWidths.oPS,
    RecWidths.oSel, RecWidths.oInc, RecWidths.oSS, RecWidths.oS]
  omega

/-- Every check function in `s1Lib P` has positive arity. -/
lemma s1Lib_pos (P : SymS1Params T) : ∀ p ∈ s1Lib P, 0 < p.1 := by
  intro p hp
  unfold s1Lib at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact basicLib_pos p hp
        · exact gridLib_pos P.W.bs P.W.sm p hp
      · exact gridLib_pos P.W.bS P.W.Sm p hp
    · exact serialLib_pos _ _ _ p hp
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    exact arity_pos P

/-! ## 2. Library tagging -/

private lemma tagged_s1Lib_of_basic {L : List FCon} (P : SymS1Params T)
    (h : FCons.Tagged basicLib L) : FCons.Tagged (s1Lib P) L := by
  unfold s1Lib
  exact FCons.tagged_append_left _ <| FCons.tagged_append_left _ <|
    FCons.tagged_append_left _ <| FCons.tagged_append_left _ h

private lemma recCon_tagged (I : S1Inst T) :
    FCons.Tagged (s1Lib I.P) [I.recCon (tagRec I.P)] := by
  intro C hC
  rw [List.mem_singleton] at hC
  subst hC
  refine ⟨arity_pos I.P, ?_⟩
  let pref : FLib :=
    basicLib ++ gridLib I.P.W.bs I.P.W.sm ++ gridLib I.P.W.bS I.P.W.Sm ++
      serialLib (pickCS (pickConstsOf T I.P.W.ib)) (nE (N := N) * I.P.W.ib)
        (pickRule (pickConstsOf T I.P.W.ib))
  have hpref : pref.length = tagRec I.P := by
    simp only [pref, tagRec, tagCnt, tagPay, tagSel, List.length_append]
  have hmem : (I.v, I.gI) ∈ recKeys T := Finset.mem_toList.mpr (Finset.mem_univ _)
  have hidx : (recKeys T).idxOf (I.v, I.gI) < (recKeys T).length :=
    List.idxOf_lt_length_of_mem hmem
  have hget : (recKeys T)[(recKeys T).idxOf (I.v, I.gI)] = (I.v, I.gI) :=
    List.getElem_idxOf hidx
  have hs1 : s1Lib I.P = pref ++ (recKeys T).map fun k =>
      (⟨I.P.W.arity (nE (N := N)) (nI (N := N)), recCheck T k.1 k.2 I.P.W⟩ :
        Σ n : ℕ, (Fin n → Bool) → Bool) := rfl
  dsimp only [recCon]
  rw [hs1, List.getElem?_append_right (by omega)]
  have hsub : tagRec I.P + (recKeys T).idxOf (I.v, I.gI) - pref.length =
      (recKeys T).idxOf (I.v, I.gI) := by omega
  rw [hsub, List.getElem?_map, List.getElem?_eq_getElem hidx]
  simp [hget]

private lemma payFinals_tagged (I : S1Inst T) : FCons.Tagged (s1Lib I.P) I.payFinals := by
  refine tagged_s1Lib_of_basic I.P fun C hC => ?_
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hC
  exact bitCon_tagged _ _ _ (List.mem_singleton.mpr rfl)

private lemma agreeCons_tagged (I : S1Inst T) : FCons.Tagged (s1Lib I.P) I.agreeCons := by
  refine tagged_s1Lib_of_basic I.P fun C hC => ?_
  obtain ⟨ep, _, rfl⟩ := List.mem_map.mp hC
  exact eqRangeCon_tagged _ _ _ _ (List.mem_singleton.mpr rfl)

private lemma padConsAll_tagged (I : S1Inst T) : FCons.Tagged (s1Lib I.P) I.padConsAll := by
  refine tagged_s1Lib_of_basic I.P fun C hC => ?_
  obtain ⟨p, _, hpC⟩ := List.mem_flatMap.mp hC
  exact copyPadCons_tagged _ _ _ _ C hpC

/-- Every constraint in `I.s1Cons` has positive arity and matches its `s1Lib` entry. -/
lemma s1Cons_tagged (I : S1Inst T) : FCons.Tagged (s1Lib I.P) I.s1Cons := by
  unfold s1Cons
  refine FCons.tagged_append (FCons.tagged_append (FCons.tagged_append
    (FCons.tagged_append (FCons.tagged_append (FCons.tagged_append ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · refine FCons.tagged_append (recCon_tagged I) (tagged_s1Lib_of_basic I.P ?_)
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact bitCon_tagged _ _ _ (List.mem_singleton.mpr rfl)
    · exact zeroRangeCon_tagged _ _ _ (List.mem_singleton.mpr rfl)
  · exact payFinals_tagged I
  · exact agreeCons_tagged I
  · exact padConsAll_tagged I
  · refine FCons.tagged_append_left _ <| FCons.tagged_append_left _ <|
      FCons.tagged_append_left _ ?_
    change FCons.Tagged _ ((gridCons I.selGrid).map (FCon.shiftTag basicLib.length))
    exact FCons.tagged_shift basicLib (gridCons_tagged I.selGrid)
  · refine FCons.tagged_append_left _ <| FCons.tagged_append_left _ ?_
    have hpay : FCons.Tagged (gridLib I.P.W.bS I.P.W.Sm)
        ((Finset.univ : Finset (N.E × Bool)).toList.flatMap fun ep =>
          gridCons (I.payGrid ep.1 ep.2)) := by
      intro C hC
      obtain ⟨ep, _, hCep⟩ := List.mem_flatMap.mp hC
      exact gridCons_tagged (I.payGrid ep.1 ep.2) C hCep
    have hlen : (basicLib ++ gridLib I.P.W.bs I.P.W.sm).length = tagPay I.P := by
      simp [tagPay, tagSel]
    rw [← hlen]
    exact FCons.tagged_shift (basicLib ++ gridLib I.P.W.bs I.P.W.sm) hpay
  · refine FCons.tagged_append_left _ ?_
    have hlen : (basicLib ++ gridLib I.P.W.bs I.P.W.sm ++
        gridLib I.P.W.bS I.P.W.Sm).length = tagCnt I.P := by
      simp [tagCnt, tagPay, tagSel, List.length_append, Nat.add_assoc]
    rw [← hlen]
    exact FCons.tagged_shift _ (serialCons_tagged _ _ _ _)

/-! ## 3. Constant upper bound on the number of constraints -/

/-- Constant upper bound on `I.s1Cons.length`, depending only on `P` and `N`. -/
def s1NumOps (P : SymS1Params T) : ℕ :=
  3 + nE (N := N) + 2 * nE (N := N) + 2 * (2 * nI (N := N)) +
    gridNumOps P.W.sm + 2 * nE (N := N) * gridNumOps P.W.Sm + serialNumOps

private lemma length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (M : ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ M) : (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- The number of constraints in `I.s1Cons` is bounded by `s1NumOps I.P`. -/
lemma s1Cons_length_le (I : S1Inst T) : I.s1Cons.length ≤ s1NumOps I.P := by
  have hpayFin : I.payFinals.length = nE (N := N) := by
    simp [payFinals]
  have hagree : I.agreeCons.length ≤ 2 * nE (N := N) := by
    dsimp only [agreeCons]
    rw [List.length_map]
    refine le_trans (List.length_filter_le _ _) ?_
    simp [Finset.length_toList, nE, mul_comm]
  have hpad : I.padConsAll.length ≤ 2 * (2 * nI (N := N)) := by
    dsimp only [padConsAll]
    have hlen := length_flatMap_le (Finset.univ : Finset (N.I × Bool)).toList
      (fun p => I.padCons p.1 p.2) 2 (fun p _ => by simp [padCons])
    have hcard : (Finset.univ : Finset (N.I × Bool)).toList.length = 2 * nI (N := N) := by
      simp [Finset.length_toList, nI, mul_comm]
    rw [hcard, mul_comm] at hlen
    exact hlen
  have hsel : ((gridCons I.selGrid).map (FCon.shiftTag tagSel)).length ≤
      gridNumOps I.P.W.sm := by
    rw [List.length_map]
    exact gridCons_length I.selGrid
  have hpay : (((Finset.univ : Finset (N.E × Bool)).toList.flatMap fun ep =>
      gridCons (I.payGrid ep.1 ep.2)).map (FCon.shiftTag (tagPay I.P))).length ≤
      2 * nE (N := N) * gridNumOps I.P.W.Sm := by
    rw [List.length_map]
    have hlen := length_flatMap_le (Finset.univ : Finset (N.E × Bool)).toList
      (fun ep => gridCons (I.payGrid ep.1 ep.2)) (gridNumOps I.P.W.Sm)
      (fun ep _ => gridCons_length (I.payGrid ep.1 ep.2))
    have hcard : (Finset.univ : Finset (N.E × Bool)).toList.length = 2 * nE (N := N) := by
      simp [Finset.length_toList, nE, mul_comm]
    rwa [hcard] at hlen
  have hcnt : ((serialCons I.CS (nE (N := N) * I.P.W.ib) (pickRule I.cc) I.cntLayout).map
      (FCon.shiftTag (tagCnt I.P))).length ≤ serialNumOps := by
    rw [List.length_map]
    exact serialCons_length _ _ _ _
  dsimp only [s1Cons, s1NumOps]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-! ## 4. In-bounds verification -/

private lemma recCon_inBounds (I : S1Inst T) (hd : 1 ≤ I.depth) (hWc : 1 ≤ I.Wc) :
    (I.recCon (tagRec I.P)).InBounds I.total := by
  intro k
  dsimp only [recCon]
  have hk_lt : k.1 < I.P.W.arity (nE (N := N)) (nI (N := N)) := k.isLt
  have hcnt_tot : I.cOff + I.cntSize ≤ I.total :=
    le_trans (le_of_eq rfl) <| le_trans I.sOff_le_pOff <| le_trans I.pOff_le_dOff <|
      le_trans I.dOff_le_zOff I.zOff_le_total
  have hs_tot : I.selGrid.gOff + I.selGrid.size ≤ I.total := by
    change I.pOff ≤ I.total
    exact le_trans I.pOff_le_dOff <| le_trans I.dOff_le_zOff I.zOff_le_total
  have hcOff_tot : I.cOff ≤ I.total := le_trans I.cOff_le_sOff <|
    le_trans I.sOff_le_pOff <| le_trans I.pOff_le_dOff <| le_trans I.dOff_le_zOff I.zOff_le_total
  have hrec_le : I.recSize ≤ I.depth * I.recSize := Nat.le_mul_of_pos_left _ hd
  have hrec_tot : I.recSize ≤ I.total := le_trans (by dsimp only [cOff]; omega) hcOff_tot
  by_cases h1 : k.1 < I.P.W.oJ (nE (N := N))
  · have hstr : I.Wc * (I.CS + 2) ≤ I.total := by
      have h1' : I.Wc * (I.CS + 2) ≤ I.cntSize := by
        dsimp only [cntSize]; rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hd
      omega
    have hkey : ∀ t < I.depth, (I.recAddr k.1).1 + t * (I.recAddr k.1).2 < I.total := by
      intro t ht
      dsimp only [recAddr]; rw [if_pos h1]; dsimp only
      split_ifs with hcc
      · have hp : (pickOut I.cc ⟨k.1 / I.P.W.kb, hcc.1⟩ ⟨k.1 % I.P.W.kb, hcc.2⟩ : ℕ) < I.CS :=
          (pickOut _ _ _).isLt
        have hstep : I.cOff + (I.Wc - 1) * (I.CS + 2) +
            (pickOut I.cc ⟨k.1 / I.P.W.kb, hcc.1⟩ ⟨k.1 % I.P.W.kb, hcc.2⟩ : ℕ) +
            t * (I.Wc * (I.CS + 2)) < I.cOff + (t + 1) * (I.Wc * (I.CS + 2)) := by
          have hW1 : I.Wc = (I.Wc - 1) + 1 := by omega
          calc _ < I.cOff + ((I.Wc - 1) * (I.CS + 2) + (I.CS + 2)) +
              t * (I.Wc * (I.CS + 2)) := by omega
            _ = I.cOff + ((I.Wc - 1 + 1) * (I.CS + 2) + t * (I.Wc * (I.CS + 2))) := by ring
            _ = I.cOff + (t + 1) * (I.Wc * (I.CS + 2)) := by rw [← hW1]; ring
        have hmul : (t + 1) * (I.Wc * (I.CS + 2)) ≤ I.cntSize := by
          dsimp only [cntSize]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      · have hmul : t * (I.Wc * (I.CS + 2)) < I.cntSize := by
          dsimp only [cntSize]; rw [Nat.mul_assoc]
          exact Nat.mul_lt_mul_of_pos_right ht (Nat.mul_pos hWc (by omega))
        omega
    have h0 := hkey 0 hd
    simp only [Nat.zero_mul, Nat.add_zero] at h0
    refine ⟨le_of_lt h0, ?_, hkey⟩
    dsimp only [recAddr]; rw [if_pos h1]; exact hstr
  · by_cases h2 : k.1 < I.P.W.oS (nE (N := N))
    · have hkey : ∀ t < I.depth, (I.recAddr k.1).1 + t * (I.recAddr k.1).2 < I.total := by
        intro t ht
        dsimp only [recAddr]; rw [if_neg h1, if_pos h2]; dsimp only
        have hlt : k.1 - I.P.W.oJ (nE (N := N)) < I.recSize := by
          dsimp only [RecWidths.oS] at h2; dsimp only [recSize]; omega
        have hmul : (t + 1) * I.recSize ≤ I.depth * I.recSize :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_one_mul] at hmul
        dsimp only [cOff] at hcOff_tot; omega
      have h0 := hkey 0 hd; simp only [Nat.zero_mul, Nat.add_zero] at h0
      refine ⟨le_of_lt h0, ?_, hkey⟩
      dsimp only [recAddr]; rw [if_neg h1, if_pos h2]; exact hrec_tot
    · by_cases h3 : k.1 < I.P.W.oSS (nE (N := N))
      · have hkey : ∀ t < I.depth, (I.recAddr k.1).1 + t * (I.recAddr k.1).2 < I.total := by
          intro t ht
          dsimp only [recAddr]; rw [if_neg h1, if_neg h2, if_pos h3]; dsimp only
          have hlt : I.rS + (k.1 - I.P.W.oS (nE (N := N))) < I.recSize := by
            dsimp only [RecWidths.oSS] at h3; dsimp only [rS, recSize]; omega
          have hmul : (t + 1) * I.recSize ≤ I.depth * I.recSize :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_one_mul] at hmul
          dsimp only [cOff] at hcOff_tot; omega
        have h0 := hkey 0 hd; simp only [Nat.zero_mul, Nat.add_zero] at h0
        refine ⟨le_of_lt h0, ?_, hkey⟩
        dsimp only [recAddr]; rw [if_neg h1, if_neg h2, if_pos h3]; exact hrec_tot
      · by_cases h4 : k.1 < I.P.W.oInc (nE (N := N))
        · have hkey : ∀ t < I.depth, (I.recAddr k.1).1 + t * (I.recAddr k.1).2 < I.total := by
            intro t ht
            dsimp only [recAddr]; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]; dsimp only
            have hlt : I.rSS + (k.1 - I.P.W.oSS (nE (N := N))) < I.recSize := by
              dsimp only [RecWidths.oInc] at h4; dsimp only [rSS, recSize]; omega
            have hmul : (t + 1) * I.recSize ≤ I.depth * I.recSize :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_one_mul] at hmul
            dsimp only [cOff] at hcOff_tot; omega
          have h0 := hkey 0 hd; simp only [Nat.zero_mul, Nat.add_zero] at h0
          refine ⟨le_of_lt h0, ?_, hkey⟩
          dsimp only [recAddr]; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]; exact hrec_tot
        · by_cases h5 : k.1 < I.P.W.oSel (nE (N := N))
          · have hkey : ∀ t < I.depth, (I.recAddr k.1).1 + t * (I.recAddr k.1).2 < I.total := by
              intro t ht
              dsimp only [recAddr]
              rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]; dsimp only
              have hlt : I.rInc + (k.1 - I.P.W.oInc (nE (N := N))) < I.recSize := by
                dsimp only [RecWidths.oSel] at h5; dsimp only [rInc, recSize]; omega
              have hmul : (t + 1) * I.recSize ≤ I.depth * I.recSize :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_one_mul] at hmul
              dsimp only [cOff] at hcOff_tot; omega
            have h0 := hkey 0 hd; simp only [Nat.zero_mul, Nat.add_zero] at h0
            refine ⟨le_of_lt h0, ?_, hkey⟩
            dsimp only [recAddr]
            rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]; exact hrec_tot
          · by_cases h6 : k.1 < I.P.W.oPS (nE (N := N))
            · have hSpos : 0 < I.P.W.sm := by
                dsimp only [RecWidths.oPS] at h6; omega
              have hcs : I.selGrid.cs = I.P.W.bs + 3 := rfl
              have hstr : I.selGrid.S * I.selGrid.cs ≤ I.total := by
                have h1' : I.selGrid.S * I.selGrid.cs ≤ I.selGrid.size := by
                  dsimp only [GridParams.size]
                  exact Nat.mul_le_mul_right _
                    (le_trans (Nat.le_mul_of_pos_left _ (by dsimp only [selGrid]; omega))
                      (Nat.le_add_right _ _))
                omega
              have hkey : ∀ t < I.depth,
                  (I.recAddr k.1).1 + t * (I.recAddr k.1).2 < I.total := by
                intro t ht
                dsimp only [recAddr]
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
                dsimp only
                have hdiv : (k.1 - I.P.W.oSel (nE (N := N))) / 2 < I.P.W.sm := by
                  dsimp only [RecWidths.oPS] at h6; omega
                have hmod : (k.1 - I.P.W.oSel (nE (N := N))) % 2 < I.selGrid.cs := by omega
                have hblk : (I.selGrid.S + (k.1 - I.P.W.oSel (nE (N := N))) / 2) * I.selGrid.cs +
                    (k.1 - I.P.W.oSel (nE (N := N))) % 2 + t * (I.selGrid.S * I.selGrid.cs) <
                    I.selGrid.size :=
                  gridCell_lt_size t I.selGrid.S _ I.selGrid.smax _ I.selGrid.cs I.selGrid.R
                    (by dsimp only [selGrid]; omega) hdiv hmod
                omega
              have h0 := hkey 0 hd; simp only [Nat.zero_mul, Nat.add_zero] at h0
              refine ⟨le_of_lt h0, ?_, hkey⟩
              dsimp only [recAddr]
              rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]; exact hstr
            · by_cases h7 : k.1 < I.P.W.oPD (nE (N := N))
              · have hd_tot : I.dOff ≤ I.total := le_trans I.dOff_le_zOff I.zOff_le_total
                have hstr : I.Spay * (I.P.W.bS + 3) ≤ I.total := by
                  have h1' : I.Spay * (I.P.W.bS + 3) ≤ I.paySize := by
                    dsimp only [paySize]
                    exact Nat.mul_le_mul_right _
                      (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_right _ _))
                  have hp_le : I.paySize ≤ I.dOff := by
                    have := I.payGrid_end_le_dOff (N.every_vertex_has_edge I.v).choose false
                    omega
                  omega
                have hkey : ∀ t < I.depth,
                    (I.recAddr k.1).1 + t * (I.recAddr k.1).2 < I.total := by
                  intro t ht
                  dsimp only [recAddr]
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]
                  dsimp only
                  have hk' : k.1 - I.P.W.oPS (nE (N := N)) < nE (N := N) * (2 * I.P.W.Sm) := by
                    dsimp only [RecWidths.oPD] at h7; omega
                  have hSm : 0 < I.P.W.Sm := by
                    by_contra h0
                    have heq : I.P.W.Sm = 0 := by omega
                    simp [heq] at hk'
                  have hdiv : (k.1 - I.P.W.oPS (nE (N := N))) / (2 * I.P.W.Sm) < nE (N := N) :=
                    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk')
                  rw [dif_pos hdiv]
                  have hr : (k.1 - I.P.W.oPS (nE (N := N))) % (2 * I.P.W.Sm) < 2 * I.P.W.Sm :=
                    Nat.mod_lt _ (by omega)
                  have hr2 :
                      (k.1 - I.P.W.oPS (nE (N := N))) % (2 * I.P.W.Sm) / 2 < I.P.W.Sm := by omega
                  have hrm :
                      (k.1 - I.P.W.oPS (nE (N := N))) % (2 * I.P.W.Sm) % 2 < I.P.W.bS + 3 := by
                    omega
                  have hblk : (I.Spay + (k.1 - I.P.W.oPS (nE (N := N))) % (2 * I.P.W.Sm) / 2) *
                      (I.P.W.bS + 3) + (k.1 - I.P.W.oPS (nE (N := N))) % (2 * I.P.W.Sm) % 2 +
                      t * (I.Spay * (I.P.W.bS + 3)) < I.paySize :=
                    gridCell_lt_size t I.Spay _ I.P.W.Sm _ (I.P.W.bS + 3) (I.depth + 1)
                      (by omega) hr2 hrm
                  have hpg := I.payGrid_end_le_dOff ((eIdx N).symm ⟨_, hdiv⟩) false
                  omega
                have h0 := hkey 0 hd; simp only [Nat.zero_mul, Nat.add_zero] at h0
                refine ⟨le_of_lt h0, ?_, hkey⟩
                dsimp only [recAddr]
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]
                exact hstr
              · by_cases h8 : k.1 < I.P.W.oDS (nE (N := N))
                · have hd_tot : I.dOff ≤ I.total := le_trans I.dOff_le_zOff I.zOff_le_total
                  have hstr : I.Spay * (I.P.W.bS + 3) ≤ I.total := by
                    have h1' : I.Spay * (I.P.W.bS + 3) ≤ I.paySize := by
                      dsimp only [paySize]
                      exact Nat.mul_le_mul_right _
                        (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
                          (Nat.le_add_right _ _))
                    have hp_le : I.paySize ≤ I.dOff := by
                      have := I.payGrid_end_le_dOff (N.every_vertex_has_edge I.v).choose false
                      omega
                    omega
                  have hkey : ∀ t < I.depth,
                      (I.recAddr k.1).1 + t * (I.recAddr k.1).2 < I.total := by
                    intro t ht
                    dsimp only [recAddr]
                    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
                      if_neg h7, if_pos h8]
                    dsimp only
                    have hk' : k.1 - I.P.W.oPD (nE (N := N)) < nE (N := N) * (2 * I.P.W.Sm) := by
                      dsimp only [RecWidths.oDS] at h8; omega
                    have hSm : 0 < I.P.W.Sm := by
                      by_contra h0
                      have heq : I.P.W.Sm = 0 := by omega
                      simp [heq] at hk'
                    have hdiv : (k.1 - I.P.W.oPD (nE (N := N))) / (2 * I.P.W.Sm) < nE (N := N) :=
                      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk')
                    rw [dif_pos hdiv]
                    have hr : (k.1 - I.P.W.oPD (nE (N := N))) % (2 * I.P.W.Sm) < 2 * I.P.W.Sm :=
                      Nat.mod_lt _ (by omega)
                    have hr2 :
                        (k.1 - I.P.W.oPD (nE (N := N))) % (2 * I.P.W.Sm) / 2 < I.P.W.Sm := by
                      omega
                    have hrm :
                        (k.1 - I.P.W.oPD (nE (N := N))) % (2 * I.P.W.Sm) % 2 < I.P.W.bS + 3 := by
                      omega
                    have hblk : (I.Spay + (k.1 - I.P.W.oPD (nE (N := N))) % (2 * I.P.W.Sm) / 2) *
                        (I.P.W.bS + 3) + (k.1 - I.P.W.oPD (nE (N := N))) % (2 * I.P.W.Sm) % 2 +
                        t * (I.Spay * (I.P.W.bS + 3)) < I.paySize :=
                      gridCell_lt_size t I.Spay _ I.P.W.Sm _ (I.P.W.bS + 3) (I.depth + 1)
                        (by omega) hr2 hrm
                    have hpg := I.payGrid_end_le_dOff ((eIdx N).symm ⟨_, hdiv⟩) true
                    omega
                  have h0 := hkey 0 hd; simp only [Nat.zero_mul, Nat.add_zero] at h0
                  refine ⟨le_of_lt h0, ?_, hkey⟩
                  dsimp only [recAddr]
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
                    if_neg h7, if_pos h8]
                  exact hstr
                · by_cases h9 : k.1 < I.P.W.oDD (nE (N := N)) (nI (N := N))
                  · have hk' : k.1 - I.P.W.oDS (nE (N := N)) < nI (N := N) * I.P.W.dm := by
                      dsimp only [RecWidths.oDD] at h9; omega
                    have hdm : 0 < I.P.W.dm := by
                      by_contra h0
                      have heq : I.P.W.dm = 0 := by omega
                      simp [heq] at hk'
                    have hdiv : (k.1 - I.P.W.oDS (nE (N := N))) / I.P.W.dm < nI (N := N) :=
                      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk')
                    have hmod : (k.1 - I.P.W.oDS (nE (N := N))) % I.P.W.dm < I.P.W.dm :=
                      Nat.mod_lt _ hdm
                    have hdvec := I.P.hW.2.2 I.gI ((iIdx N).symm ⟨_, hdiv⟩)
                    have hpad := I.padOff_end_le_zOff ((iIdx N).symm ⟨_, hdiv⟩) false
                    have hz := I.zOff_le_total
                    have hstr : T.d_vec I.gI ((iIdx N).symm ⟨_, hdiv⟩) ≤ I.total := by
                      have h1' : I.P.W.dm ≤ I.padSize := by
                        dsimp only [padSize]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
                      omega
                    have hkey : ∀ t < I.depth,
                        (I.recAddr k.1).1 + t * (I.recAddr k.1).2 < I.total := by
                      intro t ht
                      dsimp only [recAddr]
                      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
                        if_neg h7, if_neg h8, if_pos h9, dif_pos hdiv, dif_pos hdiv]
                      dsimp only
                      dsimp only [padSize] at hpad
                      exact padCell_lt_total _ _ t _ I.P.W.dm I.depth I.zOff I.total
                        hmod ht hdvec hpad hz
                    have h0 := hkey 0 hd; simp only [Nat.zero_mul, Nat.add_zero] at h0
                    refine ⟨le_of_lt h0, ?_, hkey⟩
                    dsimp only [recAddr]
                    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
                      if_neg h7, if_neg h8, if_pos h9, dif_pos hdiv, dif_pos hdiv]
                    dsimp only
                    exact hstr
                  · have hk' :
                        k.1 - I.P.W.oDD (nE (N := N)) (nI (N := N)) < nI (N := N) * I.P.W.dm := by
                      dsimp only [RecWidths.arity] at hk_lt; omega
                    have hdm : 0 < I.P.W.dm := by
                      by_contra h0
                      have heq : I.P.W.dm = 0 := by omega
                      simp [heq] at hk'
                    have hdiv :
                        (k.1 - I.P.W.oDD (nE (N := N)) (nI (N := N))) / I.P.W.dm < nI (N := N) :=
                      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk')
                    have hmod :
                        (k.1 - I.P.W.oDD (nE (N := N)) (nI (N := N))) % I.P.W.dm < I.P.W.dm :=
                      Nat.mod_lt _ hdm
                    have hdvec := I.P.hW.2.2 I.gI ((iIdx N).symm ⟨_, hdiv⟩)
                    have hpad := I.padOff_end_le_zOff ((iIdx N).symm ⟨_, hdiv⟩) true
                    have hz := I.zOff_le_total
                    have hstr : T.d_vec I.gI ((iIdx N).symm ⟨_, hdiv⟩) ≤ I.total := by
                      have h1' : I.P.W.dm ≤ I.padSize := by
                        dsimp only [padSize]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
                      omega
                    have hkey : ∀ t < I.depth,
                        (I.recAddr k.1).1 + t * (I.recAddr k.1).2 < I.total := by
                      intro t ht
                      dsimp only [recAddr]
                      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
                        if_neg h7, if_neg h8, if_neg h9, dif_pos hdiv, dif_pos hdiv]
                      dsimp only
                      dsimp only [padSize] at hpad
                      exact padCell_lt_total _ _ t _ I.P.W.dm I.depth I.zOff I.total
                        hmod ht hdvec hpad hz
                    have h0 := hkey 0 hd; simp only [Nat.zero_mul, Nat.add_zero] at h0
                    refine ⟨le_of_lt h0, ?_, hkey⟩
                    dsimp only [recAddr]
                    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
                      if_neg h7, if_neg h8, if_neg h9, dif_pos hdiv, dif_pos hdiv]
                    dsimp only
                    exact hstr

private lemma gridCons_inBounds_tight (P : GridParams) (M : ℕ) (hR : 1 ≤ P.R) (hS : 0 < P.S)
    (hg : P.gOff + P.size ≤ M) (hsrc : P.srcOff + P.srcLen ≤ M)
    (hsh : 2 ≤ P.R → P.shStr ≤ M ∧ P.shOff + P.sb + (P.R - 2) * P.shStr ≤ M) :
    FCons.InBounds (gridCons P) M := by
  let P₀ : GridParams := { P with shOff := 0, shStr := 0 }
  have hsb_le : P₀.shOff + P₀.R * P₀.shStr + P₀.sb ≤ M := by
    have hm : 1 ≤ P.R * P.S + P.smax := le_trans (Nat.mul_pos hR hS) (Nat.le_add_right _ _)
    have hcs : P.sb ≤ P.cs := by dsimp only [GridParams.cs]; omega
    have hsz : P.cs ≤ P.size := by
      simpa [GridParams.size] using Nat.mul_le_mul_right P.cs hm
    dsimp only [P₀]
    omega
  have h0 : FCons.InBounds (gridCons P₀) M := gridCons_inBounds P₀ M hR hg hsrc hsb_le
  intro C hC
  obtain ⟨hraw, hpos⟩ := List.mem_filter.mp hC
  rcases List.mem_append.mp hraw with hbase | hsc
  · have hmem : C ∈ gridCons P₀ := List.mem_filter.mpr ⟨List.mem_append_left _ hbase, hpos⟩
    exact h0 C hmem
  · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hsc
    rw [FCon.inBounds_shiftTag]
    by_cases hsb : 0 < P.sb
    · simp only [gridScCons, hsb, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hC₀
      have hsb₀ : 0 < P₀.sb := hsb
      rcases hC₀ with rfl | rfl | rfl
      · have hmem0 : (scSeedFCon P₀).shiftTag (gridBaseLib P₀.sb P₀.smax).length ∈ gridCons P₀ :=
          List.mem_filter.mpr ⟨List.mem_append_right _
            (List.mem_map.mpr ⟨scSeedFCon P₀, by simp [gridScCons, hsb₀], rfl⟩), hpos⟩
        have hseed0 : (scSeedFCon P₀).InBounds M := by
          rw [← FCon.inBounds_shiftTag]
          exact h0 _ hmem0
        have hR2 : 2 ≤ P.R := by
          dsimp only [scSeedFCon, FCon.shiftTag] at hpos
          simp only [decide_eq_true_eq, hS, ↓reduceIte] at hpos
          omega
        obtain ⟨hstr_le, hsh_le⟩ := hsh hR2
        intro j
        by_cases hj : j.1 < P.sb
        · obtain ⟨h1, h2, h3⟩ := hseed0 j
          have hoff : (scSeedFCon P₀).off j = (scSeedFCon P).off j := by
            dsimp only [scSeedFCon]
            rw [if_pos (hj : j.1 < P₀.sb), if_pos hj]
          have hstr : (scSeedFCon P₀).stride j = (scSeedFCon P).stride j := by
            dsimp only [scSeedFCon]
            rw [if_pos (hj : j.1 < P₀.sb), if_pos hj]
            rfl
          refine ⟨?_, ?_, fun r hr => ?_⟩
          · rw [← hoff]; exact h1
          · rw [← hstr]; exact h2
          · rw [← hoff, ← hstr]; exact h3 r hr
        · have hj' : j.1 - P.sb < P.sb := by
            have := j.isLt
            dsimp only [scSeedFCon] at this
            omega
          refine ⟨?_, ?_, fun r hr => ?_⟩
          · dsimp only [scSeedFCon]
            rw [if_neg hj]
            have h0le : 0 ≤ (P.R - 2) * P.shStr := Nat.zero_le _
            omega
          · dsimp only [scSeedFCon]
            rw [if_neg hj]
            exact hstr_le
          · simp only [scSeedFCon, hS, hj, ↓reduceIte] at hr ⊢
            have hmul : r * P.shStr ≤ (P.R - 2) * P.shStr :=
              Nat.mul_le_mul_right _ (by omega)
            omega
      · have hmem0 : (scPropFCon P₀).shiftTag (gridBaseLib P₀.sb P₀.smax).length ∈ gridCons P₀ :=
          List.mem_filter.mpr ⟨List.mem_append_right _
            (List.mem_map.mpr ⟨scPropFCon P₀, by simp [gridScCons, hsb₀], rfl⟩), hpos⟩
        rw [← FCon.inBounds_shiftTag]
        exact h0 _ hmem0
      · have hmem0 : (scZeroFCon P₀).shiftTag (gridBaseLib P₀.sb P₀.smax).length ∈ gridCons P₀ :=
          List.mem_filter.mpr ⟨List.mem_append_right _
            (List.mem_map.mpr ⟨scZeroFCon P₀, by simp [gridScCons, hsb₀], rfl⟩), hpos⟩
        rw [← FCon.inBounds_shiftTag]
        exact h0 _ hmem0
    · simp [gridScCons, hsb] at hC₀

private lemma cntCons_inBounds (I : S1Inst T) (hd : 1 ≤ I.depth) (hWc : 1 ≤ I.Wc) :
    FCons.InBounds
      (serialCons I.CS (nE (N := N) * I.P.W.ib) (pickRule I.cc) I.cntLayout) I.total := by
  let L := I.cntLayout
  let q := nE (N := N) * I.P.W.ib
  let L₀ : SerialLayout := { L with inOff := 0, inStr := 0 }
  have hcOff_tot : I.cOff ≤ I.total := le_trans I.cOff_le_sOff <|
    le_trans I.sOff_le_pOff <| le_trans I.pOff_le_dOff <| le_trans I.dOff_le_zOff I.zOff_le_total
  have hg : L₀.gOff + L₀.R * L₀.W * (I.CS + 2) ≤ I.total := by
    have hs : I.cOff + I.cntSize = I.sOff := rfl
    exact le_trans (by change I.cOff + I.cntSize ≤ I.sOff; rw [hs])
      (le_trans I.sOff_le_pOff <| le_trans I.pOff_le_dOff <|
        le_trans I.dOff_le_zOff I.zOff_le_total)
  have hin₀ : L₀.inOff + (L₀.R - 1) * L₀.inStr + q ≤ I.total := by
    have hq_rec : q ≤ I.recSize := by dsimp only [q, recSize]; omega
    have hrec_c : I.recSize ≤ I.depth * I.recSize := Nat.le_mul_of_pos_left _ hd
    have hrec_tot : I.recSize ≤ I.total := le_trans (by dsimp only [cOff]; omega) hcOff_tot
    dsimp only [L₀]; omega
  have h0 := serialCons_inBounds I.CS q (pickRule I.cc) L₀ I.total hg hin₀
  intro C hC
  simp only [serialCons, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (serialLbFalseCon I.CS L₀).InBounds I.total; exact h0 _ (by simp [serialCons])
  · change (serialLbTrueCon I.CS L₀).InBounds I.total; exact h0 _ (by simp [serialCons])
  · change (serialFcHeadCon I.CS L₀).InBounds I.total; exact h0 _ (by simp [serialCons])
  · change (serialFcRow0Con I.CS L₀).InBounds I.total; exact h0 _ (by simp [serialCons])
  · change (serialFcPropCon I.CS L₀).InBounds I.total; exact h0 _ (by simp [serialCons])
  · change (serialLastCol0Con I.CS q (pickRule I.cc) L₀).InBounds I.total
    exact h0 _ (by simp [serialCons])
  · change (serialLastRestCon I.CS q (pickRule I.cc) L₀).InBounds I.total
    exact h0 _ (by simp [serialCons])
  · dsimp only [serialCol0Con]
    rw [mkSerialCon_inBounds_iff]
    intro j r hr
    by_cases hW0 : L.W = 0
    · exfalso; have : L.W = I.Wc := rfl; omega
    rw [if_neg hW0] at hr
    have hr' : r < I.depth - 1 := hr
    have hd2 : 2 ≤ I.depth := by omega
    by_cases hj : j.1 < 1 + I.CS + I.CS
    · have hcol0 : (serialCol0Con I.CS q (pickRule I.cc) L₀).InBounds I.total :=
        h0 _ (by simp [serialCons])
      dsimp only [serialCol0Con] at hcol0
      rw [mkSerialCon_inBounds_iff] at hcol0
      have hr0 : r < if L₀.W = 0 then 0 else L₀.R - 1 := by
        rw [if_neg (by simpa [L₀] using hW0)]
        exact hr'
      have hlt := hcol0 j r hr0
      have hoff : seg4Off (L.gOff + I.CS) L.gOff (L.gOff + L.W * serialCellSize I.CS)
          L.inOff I.CS j.1 =
          seg4Off (L₀.gOff + I.CS) L₀.gOff (L₀.gOff + L₀.W * serialCellSize I.CS)
            L₀.inOff I.CS j.1 := by
        dsimp only [seg4Off, L₀]
        split_ifs <;> rfl
      have hstr : (if j.1 < 1 + I.CS + I.CS then L.W * serialCellSize I.CS else L.inStr) =
          if j.1 < 1 + I.CS + I.CS then L₀.W * serialCellSize I.CS else L₀.inStr := by
        simp [hj, L₀]
      rwa [hoff, hstr]
    · have hj_lt : j.1 < 1 + I.CS + I.CS + q := j.isLt
      have hoff : seg4Off (L.gOff + I.CS) L.gOff (L.gOff + L.W * serialCellSize I.CS)
          L.inOff I.CS j.1 = L.inOff + (j.1 - (1 + I.CS + I.CS)) := by
        dsimp only [seg4Off]; split_ifs <;> omega
      have hstr : (if j.1 < 1 + I.CS + I.CS then L.W * serialCellSize I.CS else L.inStr) =
          L.inStr := if_neg hj
      rw [hoff, hstr]
      have hlin : L.inOff = I.nIn + I.recSize + I.rInc := by
        dsimp only [L, cntLayout, recOff]; rw [Nat.one_mul]
      have hlstr : L.inStr = I.recSize := rfl
      have hq_rest : I.rInc + (j.1 - (1 + I.CS + I.CS)) < I.recSize := by
        dsimp only [rInc, recSize, q]; omega
      have hmul : (r + 2) * I.recSize ≤ I.depth * I.recSize :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hlin, hlstr]
      have hre : I.nIn + I.recSize + I.rInc + (j.1 - (1 + I.CS + I.CS)) + r * I.recSize =
          I.nIn + (r + 1) * I.recSize + (I.rInc + (j.1 - (1 + I.CS + I.CS))) := by ring
      rw [hre]
      rw [Nat.add_one_mul (r + 1) I.recSize] at hmul
      dsimp only [cOff] at hcOff_tot
      omega
  · change (serialGenericCon I.CS q (pickRule I.cc) L₀).InBounds I.total
    exact h0 _ (by simp [serialCons])

/-- Every constraint in `I.s1Cons` reads only wires `< I.nIn + I.numHid`. -/
lemma s1Cons_inBounds (I : S1Inst T) (hd : 1 ≤ I.depth) (hWc : 1 ≤ I.Wc)
    (hle : ∀ i, I.a i ≤ I.depth * T.d_vec I.gI i) :
    FCons.InBounds I.s1Cons (I.nIn + I.numHid) := by
  rw [I.nIn_add_numHid_eq_total]
  have hs_tot : I.selGrid.gOff + I.selGrid.size ≤ I.total :=
    le_trans (le_of_eq rfl) <| le_trans I.pOff_le_dOff <| le_trans I.dOff_le_zOff I.zOff_le_total
  have hcOff_tot : I.cOff ≤ I.total := le_trans I.cOff_le_sOff <|
    le_trans I.sOff_le_pOff <| le_trans I.pOff_le_dOff <| le_trans I.dOff_le_zOff I.zOff_le_total
  have hrec_le : I.recSize ≤ I.depth * I.recSize := Nat.le_mul_of_pos_left _ hd
  have hrec_tot : I.recSize ≤ I.total := le_trans (by dsimp only [cOff]; omega) hcOff_tot
  unfold s1Cons
  refine FCons.inBounds_append (FCons.inBounds_append (FCons.inBounds_append
    (FCons.inBounds_append (FCons.inBounds_append (FCons.inBounds_append ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · exact recCon_inBounds I hd hWc
    · refine bitCon_inBounds true ?_
      have hsz : 2 ≤ I.selGrid.size := by
        have hm : 1 ≤ I.selGrid.R * I.selGrid.S + I.selGrid.smax := by
          dsimp only [selGrid]; nlinarith
        have hcs : 3 ≤ I.selGrid.cs := by dsimp only [GridParams.cs]; omega
        have h1 : 3 ≤ I.selGrid.size := by
          calc 3 ≤ 1 * I.selGrid.cs := by omega
            _ ≤ I.selGrid.size := Nat.mul_le_mul_right _ hm
        omega
      dsimp only [selGrid] at hs_tot hsz ⊢
      omega
    · exact zeroRangeCon_inBounds (by dsimp only [total]; exact le_rfl)
  · intro C hC
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hC
    refine bitCon_inBounds true ?_
    have hsz : 2 ≤ I.paySize := by
      have hm : 1 ≤ (I.depth + 1) * I.Spay + I.P.W.Sm := by
        dsimp only [Spay]; nlinarith
      have h1 : 3 ≤ I.paySize := by
        calc 3 ≤ 1 * (I.P.W.bS + 3) := by omega
          _ ≤ ((I.depth + 1) * I.Spay + I.P.W.Sm) * (I.P.W.bS + 3) :=
            Nat.mul_le_mul_right _ hm
      exact le_trans (by omega) h1
    have hpg := I.payGrid_end_le_dOff e false
    have hd_tot : I.dOff ≤ I.total := le_trans I.dOff_le_zOff I.zOff_le_total
    omega
  · intro C hC
    obtain ⟨ep, hep, rfl⟩ := List.mem_map.mp hC
    have hinc : I.supInc ep.1 ep.2 := by simpa using (List.mem_filter.mp hep).2
    have h1 := I.supEndOff_add_le_nIn ep hinc
    have h2 := I.supEndOff_add_le_nIn (refEnd N I.v) I.refEnd_supInc
    have hn := I.nIn_le_total
    exact eqRangeCon_inBounds (by omega) (by omega)
  · intro C hC
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hC
    refine copyPadCons_inBounds (N := I.total) ?_ ?_ ?_ C hp
    · split_ifs
      · have h1 := hle p.1
        have h2 := I.P.hW.2.2 I.gI p.1
        have hmul : I.depth * T.d_vec I.gI p.1 ≤ I.depth * I.P.W.dm := Nat.mul_le_mul_left _ h2
        have h3 : I.depth * I.P.W.dm ≤ I.padSize := by
          dsimp only [padSize]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
        omega
      · exact Nat.zero_le _
    · exact le_trans (I.demOff_add_le_nIn p.1 p.2) I.nIn_le_total
    · exact le_trans (I.padOff_end_le_zOff p.1 p.2) I.zOff_le_total
  · refine FCons.inBounds_map_shiftTag _ ?_
    refine gridCons_inBounds_tight I.selGrid I.total
      (by dsimp only [selGrid]; omega) (by dsimp only [selGrid]; omega) hs_tot ?_ ?_
    · have h1 := I.supEndOff_add_le_nIn (refEnd N I.v) I.refEnd_supInc
      have hn := I.nIn_le_total
      dsimp only [selGrid]; omega
    · intro hR2
      refine ⟨by simpa [selGrid] using hrec_tot, ?_⟩
      dsimp only [selGrid]
      have hrs : I.rS + I.P.W.bs ≤ I.recSize := by dsimp only [rS, recSize]; omega
      have hmul : (I.depth + 1 - 2) * I.recSize + I.recSize = I.depth * I.recSize := by
        have h1' : I.depth + 1 - 2 + 1 = I.depth := by omega
        conv_lhs => rw [← Nat.add_one_mul, h1']
      dsimp only [cOff] at hcOff_tot
      omega
  · refine FCons.inBounds_map_shiftTag _ ?_
    intro C hC
    obtain ⟨ep, _, hCep⟩ := List.mem_flatMap.mp hC
    rcases ep with ⟨e, side⟩
    refine gridCons_inBounds_tight (I.payGrid e side) I.total
      (by dsimp only [payGrid]; omega)
      (by dsimp only [payGrid, Spay]; omega) ?_ ?_ ?_ C hCep
    · have hpg := I.payGrid_end_le_dOff e side
      have hd_tot : I.dOff ≤ I.total := le_trans I.dOff_le_zOff I.zOff_le_total
      change (I.payGrid e side).gOff + I.paySize ≤ I.total
      omega
    · dsimp only [payGrid]
      split_ifs with hinc
      · have h1 := I.supEndOff_add_le_nIn (e, side) hinc
        dsimp only at h1
        have hn := I.nIn_le_total
        omega
      · have hle_sup : I.ι.2 e ≤ I.payMax := Finset.le_sup (Finset.mem_univ e)
        have hz := I.zOff_le_total
        dsimp only [total] at hz ⊢
        omega
    · intro _
      refine ⟨by simpa [payGrid] using hrec_tot, ?_⟩
      dsimp only [payGrid]
      have hidx : (eIdx N e : ℕ) + 1 ≤ nE (N := N) := (eIdx N e).isLt
      have hrss : I.rSS + (eIdx N e : ℕ) * I.P.W.bS + I.P.W.bS ≤ I.recSize := by
        have h1' : ((eIdx N e : ℕ) + 1) * I.P.W.bS ≤ nE (N := N) * I.P.W.bS :=
          Nat.mul_le_mul_right _ hidx
        rw [Nat.add_one_mul] at h1'
        dsimp only [rSS, recSize]
        omega
      have hmul : (I.depth + 1 - 2) * I.recSize + I.recSize = I.depth * I.recSize := by
        have h1' : I.depth + 1 - 2 + 1 = I.depth := by omega
        conv_lhs => rw [← Nat.add_one_mul, h1']
      dsimp only [cOff] at hcOff_tot
      omega
  · exact FCons.inBounds_map_shiftTag _ (cntCons_inBounds I hd hWc)

/-! ## 5. Program well-formedness and size lemmas -/

lemma prog_numIn (I : S1Inst T) : I.prog.numIn = I.nIn := rfl

lemma prog_numHid (I : S1Inst T) : I.prog.numHid = I.numHid := rfl

lemma prog_ops_length_le (I : S1Inst T) : I.prog.ops.length ≤ s1NumOps I.P := by
  rw [prog, progOfFCons_ops_length]
  exact I.s1Cons_length_le

lemma prog_wellFormed (I : S1Inst T) (hd : 1 ≤ I.depth) (hWc : 1 ≤ I.Wc)
    (hle : ∀ i, I.a i ≤ I.depth * T.d_vec I.gI i) : I.prog.WellFormed :=
  progOfFCons_wellFormed I.s1Cons_tagged (I.s1Cons_inBounds hd hWc hle) (s1Lib_pos I.P)

/-! ## 6. Hidden-wire upper bound -/

/-- Constant coefficient for `I.numHid` in terms of `M + 1` and `Nat.clog 2 (M + 2) + 2`. -/
noncomputable def s1HidConst (P : SymS1Params T) (C_d C_w : ℕ) : ℕ :=
  C_d * (P.W.bj + P.W.bs + nE (N := N) * P.W.bS + nE (N := N) * P.W.ib) +
    C_d * C_w * (pickCS (pickConstsOf T P.W.ib) + 2) +
    ((C_d + 1) * ((C_d + 1) * P.W.sm + 1) + P.W.sm) * (P.W.bs + 3) +
    2 * nE (N := N) * ((C_d + 1) * ((C_d + 1) * P.W.Sm + 1) + P.W.Sm) * (P.W.bS + 3) +
    2 * nI (N := N) * (C_d + 1) * P.W.dm +
    C_d * P.W.Sm

/-- Hidden-wire count bound `O((M + 1)^2 log(M + 2))`. -/
lemma numHid_le (I : S1Inst T) (C_d C_w M : ℕ) (hd : I.depth ≤ C_d * (M + 1))
    (hWc : I.Wc ≤ C_w * (Nat.clog 2 (M + 2) + 2)) (hι1 : I.ι.1 ≤ I.depth * I.P.W.sm)
    (hι2 : ∀ e, I.ι.2 e ≤ I.depth * I.P.W.Sm) :
    I.numHid ≤ s1HidConst I.P C_d C_w * (M + 1) ^ 2 * (Nat.clog 2 (M + 2) + 2) := by
  set D := M + 1
  set L := Nat.clog 2 (M + 2) + 2
  have hD1 : 1 ≤ D := by omega
  have hL1 : 1 ≤ L := by omega
  have hD_DL : D ≤ D ^ 2 * L := by
    calc D = D * 1 := (mul_one _).symm
      _ ≤ D * (D * L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hD1 hL1)
      _ = D ^ 2 * L := by ring
  have hD2_L : D ^ 2 ≤ D ^ 2 * L := Nat.le_mul_of_pos_right _ hL1
  have hpayMax : I.payMax ≤ C_d * I.P.W.Sm * D := by
    have h1 : I.payMax ≤ I.depth * I.P.W.Sm := Finset.sup_le fun e _ => hι2 e
    calc I.payMax ≤ I.depth * I.P.W.Sm := h1
      _ ≤ C_d * D * I.P.W.Sm := Nat.mul_le_mul_right _ hd
      _ = C_d * I.P.W.Sm * D := by ring
  have h1 : I.depth * I.recSize ≤ C_d * I.recSize * D ^ 2 * L := by
    calc I.depth * I.recSize ≤ C_d * D * I.recSize := Nat.mul_le_mul_right _ hd
      _ = C_d * I.recSize * D := by ring
      _ ≤ C_d * I.recSize * (D ^ 2 * L) := Nat.mul_le_mul_left _ hD_DL
      _ = C_d * I.recSize * D ^ 2 * L := by ring
  have h2 : I.cntSize ≤ C_d * C_w * (I.CS + 2) * D ^ 2 * L := by
    calc I.cntSize = I.depth * I.Wc * (I.CS + 2) := rfl
      _ ≤ (C_d * D) * (C_w * L) * (I.CS + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hWc)
      _ = C_d * C_w * (I.CS + 2) * D * L := by ring
      _ ≤ C_d * C_w * (I.CS + 2) * (D ^ 2) * L := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_left
          nlinarith
  have hd1 : I.depth + 1 ≤ (C_d + 1) * D := by nlinarith
  have hs1 : I.ι.1 + I.P.W.sm + 1 ≤ ((C_d + 1) * I.P.W.sm + 1) * D := by
    have : I.ι.1 ≤ C_d * D * I.P.W.sm := le_trans hι1 (Nat.mul_le_mul_right _ hd)
    nlinarith
  have h3 : I.selGrid.size ≤
      ((C_d + 1) * ((C_d + 1) * I.P.W.sm + 1) + I.P.W.sm) * (I.P.W.bs + 3) * D ^ 2 * L := by
    have hsm : I.P.W.sm ≤ I.P.W.sm * D ^ 2 := Nat.le_mul_of_pos_right _ (by nlinarith)
    have hmul : I.selGrid.R * I.selGrid.S + I.selGrid.smax ≤
        ((C_d + 1) * ((C_d + 1) * I.P.W.sm + 1) + I.P.W.sm) * D ^ 2 := by
      calc (I.depth + 1) * (I.ι.1 + I.P.W.sm + 1) + I.P.W.sm
          ≤ ((C_d + 1) * D) * (((C_d + 1) * I.P.W.sm + 1) * D) + I.P.W.sm * D ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul hd1 hs1) hsm
        _ = ((C_d + 1) * ((C_d + 1) * I.P.W.sm + 1) + I.P.W.sm) * D ^ 2 := by ring
    calc I.selGrid.size = (I.selGrid.R * I.selGrid.S + I.selGrid.smax) * (I.P.W.bs + 3) := rfl
      _ ≤ ((C_d + 1) * ((C_d + 1) * I.P.W.sm + 1) + I.P.W.sm) * D ^ 2 * (I.P.W.bs + 3) :=
          Nat.mul_le_mul_right _ hmul
      _ = ((C_d + 1) * ((C_d + 1) * I.P.W.sm + 1) + I.P.W.sm) * (I.P.W.bs + 3) * D ^ 2 := by ring
      _ ≤ ((C_d + 1) * ((C_d + 1) * I.P.W.sm + 1) + I.P.W.sm) * (I.P.W.bs + 3) * (D ^ 2 * L) :=
          Nat.mul_le_mul_left _ hD2_L
      _ = ((C_d + 1) * ((C_d + 1) * I.P.W.sm + 1) + I.P.W.sm) * (I.P.W.bs + 3) * D ^ 2 * L := by
          ring
  have hS1 : I.payMax + I.P.W.Sm + 1 ≤ ((C_d + 1) * I.P.W.Sm + 1) * D := by nlinarith
  have h4 : 2 * nE (N := N) * I.paySize ≤
      2 * nE (N := N) * ((C_d + 1) * ((C_d + 1) * I.P.W.Sm + 1) + I.P.W.Sm) *
        (I.P.W.bS + 3) * D ^ 2 * L := by
    have hSm : I.P.W.Sm ≤ I.P.W.Sm * D ^ 2 := Nat.le_mul_of_pos_right _ (by nlinarith)
    have hmul : (I.depth + 1) * I.Spay + I.P.W.Sm ≤
        ((C_d + 1) * ((C_d + 1) * I.P.W.Sm + 1) + I.P.W.Sm) * D ^ 2 := by
      dsimp only [Spay]
      calc (I.depth + 1) * (I.payMax + I.P.W.Sm + 1) + I.P.W.Sm
          ≤ ((C_d + 1) * D) * (((C_d + 1) * I.P.W.Sm + 1) * D) + I.P.W.Sm * D ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul hd1 hS1) hSm
        _ = ((C_d + 1) * ((C_d + 1) * I.P.W.Sm + 1) + I.P.W.Sm) * D ^ 2 := by ring
    calc 2 * nE (N := N) * I.paySize
        = 2 * nE (N := N) * (((I.depth + 1) * I.Spay + I.P.W.Sm) * (I.P.W.bS + 3)) := rfl
      _ ≤ 2 * nE (N := N) *
            (((C_d + 1) * ((C_d + 1) * I.P.W.Sm + 1) + I.P.W.Sm) * D ^ 2 * (I.P.W.bS + 3)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmul)
      _ ≤ 2 * nE (N := N) *
            (((C_d + 1) * ((C_d + 1) * I.P.W.Sm + 1) + I.P.W.Sm) * (I.P.W.bS + 3) * (D ^ 2 * L)) :=
          Nat.mul_le_mul_left _ (by
            rw [show ((C_d + 1) * ((C_d + 1) * I.P.W.Sm + 1) + I.P.W.Sm) * D ^ 2 * (I.P.W.bS + 3) =
              ((C_d + 1) * ((C_d + 1) * I.P.W.Sm + 1) + I.P.W.Sm) * (I.P.W.bS + 3) * D ^ 2 by ring]
            exact Nat.mul_le_mul_left _ hD2_L)
      _ = 2 * nE (N := N) * ((C_d + 1) * ((C_d + 1) * I.P.W.Sm + 1) + I.P.W.Sm) *
            (I.P.W.bS + 3) * D ^ 2 * L := by ring
  have h5 : 2 * nI (N := N) * I.padSize ≤
      2 * nI (N := N) * (C_d + 1) * I.P.W.dm * D ^ 2 * L := by
    calc 2 * nI (N := N) * I.padSize
        = 2 * nI (N := N) * ((I.depth + 1) * I.P.W.dm) := rfl
      _ ≤ 2 * nI (N := N) * (((C_d + 1) * D) * I.P.W.dm) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd1)
      _ = 2 * nI (N := N) * (C_d + 1) * I.P.W.dm * D := by ring
      _ ≤ 2 * nI (N := N) * (C_d + 1) * I.P.W.dm * (D ^ 2 * L) := Nat.mul_le_mul_left _ hD_DL
      _ = 2 * nI (N := N) * (C_d + 1) * I.P.W.dm * D ^ 2 * L := by ring
  have h6 : I.payMax ≤ C_d * I.P.W.Sm * D ^ 2 * L := by
    calc I.payMax ≤ C_d * I.P.W.Sm * D := hpayMax
      _ ≤ C_d * I.P.W.Sm * (D ^ 2 * L) := Nat.mul_le_mul_left _ hD_DL
      _ = C_d * I.P.W.Sm * D ^ 2 * L := by ring
  have hnum : I.numHid = I.depth * I.recSize + I.cntSize + I.selGrid.size +
      2 * nE (N := N) * I.paySize + 2 * nI (N := N) * I.padSize + I.payMax := by
    dsimp only [numHid, total, zOff, dOff, pOff, sOff, cOff]
    omega
  rw [hnum]
  calc I.depth * I.recSize + I.cntSize + I.selGrid.size +
        2 * nE (N := N) * I.paySize + 2 * nI (N := N) * I.padSize + I.payMax
      ≤ C_d * I.recSize * D ^ 2 * L + C_d * C_w * (I.CS + 2) * D ^ 2 * L +
          ((C_d + 1) * ((C_d + 1) * I.P.W.sm + 1) + I.P.W.sm) * (I.P.W.bs + 3) * D ^ 2 * L +
          2 * nE (N := N) * ((C_d + 1) * ((C_d + 1) * I.P.W.Sm + 1) + I.P.W.Sm) *
            (I.P.W.bS + 3) * D ^ 2 * L +
          2 * nI (N := N) * (C_d + 1) * I.P.W.dm * D ^ 2 * L +
          C_d * I.P.W.Sm * D ^ 2 * L := by omega
    _ = s1HidConst I.P C_d C_w * D ^ 2 * L := by
        dsimp only [s1HidConst, recSize, CS, cc]
        ring

/-! ## 7. Operation shape, arity bound, and counter-width choice -/

/-- Every operation in `I.prog.ops` is `SymOp.repeatBlock c false i args`. -/
lemma prog_ops_shape (I : S1Inst T) :
    ∀ op ∈ I.prog.ops, ∃ c i args, op = SymOp.repeatBlock c false i args := by
  intro op hop
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp hop
  exact ⟨C.count, C.tag, _, rfl⟩

private lemma gridLib_fst_le (sb smax : ℕ) : ∀ p ∈ gridLib sb smax, p.1 ≤ 2 * sb + 4 := by
  intro p hp
  unfold gridLib gridBaseLib gridScLib at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      dsimp only; omega
  · split_ifs at hp with hsb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> dsimp only <;> omega
    · simp only [List.not_mem_nil] at hp

private lemma serialLib_fst_le (CS q : ℕ) (F : SerialRule CS q) :
    ∀ p ∈ serialLib CS q F, p.1 ≤ 2 + 3 * CS + q := by
  intro p hp
  simp only [serialLib, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [serialNotCheck]; omega
  · dsimp only [serialIdCheck]; omega
  · dsimp only [serialEqCheck]; omega
  · dsimp only [serialLastCol0Check]; omega
  · dsimp only [serialLastRestCheck]; omega
  · dsimp only [serialCol0Check]; omega
  · dsimp only [serialGenericCheck]; omega

/-- Constant upper bound on `op.argsLen` for `op ∈ I.prog.ops`, depending only on `P` and `N`. -/
noncomputable def s1ArgsConst (P : SymS1Params T) : ℕ :=
  max (max (2 * P.W.bs + 4) (2 * P.W.bS + 4))
    (max (2 + 3 * pickCS (pickConstsOf T P.W.ib) + nE (N := N) * P.W.ib)
      (P.W.arity (nE (N := N)) (nI (N := N))))

private lemma s1Lib_fst_le (P : SymS1Params T) : ∀ p ∈ s1Lib P, p.1 ≤ s1ArgsConst P := by
  intro p hp
  unfold s1Lib at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · have hb : p.1 ≤ 2 := by
            simp only [basicLib, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> dsimp only <;> omega
          exact le_trans hb (le_trans (by omega : 2 ≤ 2 * P.W.bs + 4)
            (le_trans (le_max_left _ _) (le_max_left _ _)))
        · exact le_trans (gridLib_fst_le _ _ p hp)
            (le_trans (le_max_left _ _) (le_max_left _ _))
      · exact le_trans (gridLib_fst_le _ _ p hp)
          (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact le_trans (serialLib_fst_le _ _ _ p hp)
        (le_trans (le_max_left _ _) (le_max_right _ _))
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Constant upper bound on `op.argsLen` for every operation of `I.prog`. -/
lemma prog_argsLen_le (I : S1Inst T) : ∀ op ∈ I.prog.ops, op.argsLen ≤ s1ArgsConst I.P := by
  intro op hop
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hop
  have hlen : C.toSymOp.argsLen = C.n := by simp [FCon.toSymOp, SymOp.argsLen]
  rw [hlen]
  obtain ⟨_, htag⟩ := I.s1Cons_tagged C hC
  exact s1Lib_fst_le I.P ⟨C.n, C.f⟩ (List.mem_of_getElem? htag)

/-- Counter width choice for depth `d`: `Nat.clog 2 (pickWidthBound c d + 1) + 1`. -/
noncomputable def cntWidth (P : SymS1Params T) (depth : ℕ) : ℕ :=
  Nat.clog 2 (pickWidthBound (pickConstsOf T P.W.ib) depth + 1) + 1

/-- `cntWidth P d` is always at least `1`. -/
lemma one_le_cntWidth (P : SymS1Params T) (d : ℕ) : 1 ≤ cntWidth P d :=
  Nat.succ_pos _

/-- `cntWidth P d` satisfies `pickWidthOK` for `pickConstsOf T P.W.ib` at depth `d`. -/
lemma cntWidth_pickWidthOK (P : SymS1Params T) (d : ℕ) (_hd : 1 ≤ d) :
    pickWidthOK (pickConstsOf T P.W.ib) d (cntWidth P d) := by
  dsimp only [pickWidthOK, cntWidth]
  have h1 : pickWidthBound (pickConstsOf T P.W.ib) d + 1 ≤
      2 ^ Nat.clog 2 (pickWidthBound (pickConstsOf T P.W.ib) d + 1) :=
    Nat.le_pow_clog (by decide) _
  have h2 : 2 ^ Nat.clog 2 (pickWidthBound (pickConstsOf T P.W.ib) d + 1) ≤
      2 ^ (Nat.clog 2 (pickWidthBound (pickConstsOf T P.W.ib) d + 1) + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  omega

private lemma pickWidthBound_add_one_le (c : PickConsts) (d : ℕ) :
    pickWidthBound c d + 1 ≤
      (max (2 ^ (2 * c.ib))
        (max (2 ^ pickWP c) (2 ^ pickWL c * (∑ e' : Fin c.nE, c.B e' + 1)) *
          (2 ^ c.ib) ^ 2) + 1) * (d + 1) ^ 2 := by
  set B := max (2 ^ pickWP c) (2 ^ pickWL c * (∑ e' : Fin c.nE, c.B e' + 1))
  set K₁ := max (2 ^ (2 * c.ib)) (B * (2 ^ c.ib) ^ 2)
  have hsq : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (Nat.succ_pos _)
  have hd_sq : d ≤ (d + 1) ^ 2 := by
    calc d ≤ d + 1 := Nat.le_succ _
      _ ≤ (d + 1) * (d + 1) := Nat.le_mul_self _
      _ = (d + 1) ^ 2 := (sq _).symm
  have h1 : d * 2 ^ (2 * c.ib) ≤ K₁ * (d + 1) ^ 2 := by
    calc d * 2 ^ (2 * c.ib) = 2 ^ (2 * c.ib) * d := Nat.mul_comm _ _
      _ ≤ K₁ * (d + 1) ^ 2 := Nat.mul_le_mul (le_max_left _ _) hd_sq
  have h2 : B * (d * 2 ^ c.ib) ^ 2 ≤ K₁ * (d + 1) ^ 2 := by
    have hpow : B * (d * 2 ^ c.ib) ^ 2 = (B * (2 ^ c.ib) ^ 2) * d ^ 2 := by ring
    rw [hpow]
    exact Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_left (Nat.le_succ _) 2)
  have hbd : pickWidthBound c d ≤ K₁ * (d + 1) ^ 2 := by
    dsimp only [pickWidthBound]
    exact max_le h1 h2
  calc pickWidthBound c d + 1 ≤ K₁ * (d + 1) ^ 2 + (d + 1) ^ 2 := Nat.add_le_add hbd hsq
    _ = (K₁ + 1) * (d + 1) ^ 2 := by ring

/-- Logarithmic upper bound on `cntWidth P d` when `d ≤ C_d * (M + 1)`. -/
lemma cntWidth_le (P : SymS1Params T) (C_d : ℕ) :
    ∃ C_w, ∀ M d, d ≤ C_d * (M + 1) →
      cntWidth P d ≤ C_w * (Nat.clog 2 (M + 2) + 2) := by
  set c := pickConstsOf T P.W.ib
  set K₀ := max (2 ^ (2 * c.ib))
    (max (2 ^ pickWP c) (2 ^ pickWL c * (∑ e' : Fin c.nE, c.B e' + 1)) * (2 ^ c.ib) ^ 2) + 1
  set Cd' := max C_d 1
  set e₀ := Nat.clog 2 (K₀ * Cd' ^ 2)
  refine ⟨e₀ + 2, fun M d hd => ?_⟩
  have hCd1 : 1 ≤ Cd' := le_max_right _ _
  have hd' : d ≤ Cd' * (M + 1) := le_trans hd (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hd1 : d + 1 ≤ Cd' * (M + 2) := by nlinarith
  have hd1sq : (d + 1) ^ 2 ≤ Cd' ^ 2 * (M + 2) ^ 2 := by
    calc (d + 1) ^ 2 ≤ (Cd' * (M + 2)) ^ 2 := Nat.pow_le_pow_left hd1 2
      _ = Cd' ^ 2 * (M + 2) ^ 2 := by ring
  set L := Nat.clog 2 (M + 2)
  have hK : K₀ * Cd' ^ 2 ≤ 2 ^ e₀ := Nat.le_pow_clog (by decide) _
  have hM : M + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide) _
  have hMsq : (M + 2) ^ 2 ≤ 2 ^ (2 * L) := by
    calc (M + 2) ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left hM 2
      _ = 2 ^ (2 * L) := by rw [← pow_mul, Nat.mul_comm]
  have hbd : pickWidthBound c d + 1 ≤ 2 ^ (e₀ + 2 * L) := by
    calc pickWidthBound c d + 1 ≤ K₀ * (d + 1) ^ 2 := pickWidthBound_add_one_le c d
      _ ≤ K₀ * (Cd' ^ 2 * (M + 2) ^ 2) := Nat.mul_le_mul_left _ hd1sq
      _ = (K₀ * Cd' ^ 2) * (M + 2) ^ 2 := by ring
      _ ≤ 2 ^ e₀ * 2 ^ (2 * L) := Nat.mul_le_mul hK hMsq
      _ = 2 ^ (e₀ + 2 * L) := (pow_add 2 e₀ (2 * L)).symm
  have hclog : Nat.clog 2 (pickWidthBound c d + 1) ≤ e₀ + 2 * L :=
    Nat.clog_le_of_le_pow hbd
  dsimp only [cntWidth]
  nlinarith

/-! ## 8. Operation repetition bound and input-wire bound -/

private lemma foldl_max_repCount_le (ops : List SymOp) (acc M : ℕ)
    (hacc : acc ≤ M) (hops : ∀ op ∈ ops, op.repCount ≤ M) :
    ops.foldl (fun a op => max a op.repCount) acc ≤ M := by
  induction ops generalizing acc with
  | nil => exact hacc
  | cons op ops ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le hacc (hops op List.mem_cons_self))
      fun op' hop' => hops op' (List.mem_cons_of_mem _ hop')

private lemma gridCons_count_le (P : GridParams) (hR : 1 ≤ P.R) (hS : 1 ≤ P.S) :
    ∀ C ∈ gridCons P, C.count ≤ P.size := by
  intro C hC
  have hmem := (List.mem_filter.mp hC).1
  have hcs : 1 ≤ P.cs := by dsimp only [GridParams.cs]; omega
  have hRS : P.R * P.S ≤ P.size := by
    dsimp only [GridParams.size]
    exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ hcs)
  have hS_RS : P.S ≤ P.R * P.S := Nat.le_mul_of_pos_left _ hR
  have hSz : P.R * P.S + P.smax ≤ P.size := by
    dsimp only [GridParams.size]
    exact Nat.le_mul_of_pos_right _ hcs
  have h1 : 0 < P.R * P.S := Nat.mul_pos hR hS
  unfold gridRawCons gridBaseCons gridScCons at hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · rcases List.mem_append.mp hmem with hmem | hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only [bitTrueFCon]; split_ifs <;> omega
      · dsimp only [bitFalseFCon]; omega
      · dsimp only [bitsEq2FCon]
        exact le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hRS
      · dsimp only [bitFalseFCon]; omega
      · dsimp only [srcPrefixFCon]
        exact le_trans (Nat.min_le_right _ _) (by omega)
      · dsimp only [srcMarkFCon]; split_ifs <;> omega
      · dsimp only [srcTailFCon]; omega
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem
      dsimp only [shiftCopyFCon]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hRS
  · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hmem
    dsimp only [FCon.shiftTag]
    split_ifs at hC₀ with hsb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC₀
      rcases hC₀ with rfl | rfl | rfl
      · dsimp only [scSeedFCon]
        split_ifs
        · exact le_trans (Nat.sub_le _ _) (le_trans (Nat.le_mul_of_pos_right _ hS) hRS)
        · exact Nat.zero_le _
      · dsimp only [scPropFCon]
        exact le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hRS
      · dsimp only [scZeroFCon]; omega
    · simp only [List.not_mem_nil] at hC₀

private lemma serialCons_count_le (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout) :
    ∀ C ∈ serialCons CS q F L, C.count ≤ L.R * L.W * (CS + 2) := by
  intro C hC
  have hRW : L.R * L.W ≤ L.R * L.W * (CS + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  simp only [serialCons, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [serialLbFalseCon, mkSerialCon]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hRW
  · dsimp only [serialLbTrueCon, mkSerialCon]
    split_ifs with hR
    · exact Nat.zero_le _
    · exact le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hR)) hRW
  · dsimp only [serialFcHeadCon, mkSerialCon]
    split_ifs with h0
    · exact Nat.zero_le _
    · have hR : 0 < L.R := Nat.pos_of_ne_zero (fun h => h0 (Or.inl h))
      have hW : 0 < L.W := Nat.pos_of_ne_zero (fun h => h0 (Or.inr h))
      exact le_trans (Nat.mul_pos hR hW) hRW
  · dsimp only [serialFcRow0Con, mkSerialCon]
    split_ifs with hR
    · exact Nat.zero_le _
    · exact le_trans (Nat.sub_le _ _)
        (le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hR)) hRW)
  · dsimp only [serialFcPropCon, mkSerialCon]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hRW
  · dsimp only [serialLastCol0Con, mkSerialCon]
    split_ifs with h0
    · exact Nat.zero_le _
    · have hR : 0 < L.R := Nat.pos_of_ne_zero (fun h => h0 (Or.inl h))
      have hW : 0 < L.W := Nat.pos_of_ne_zero (fun h => h0 (Or.inr h))
      exact le_trans (Nat.mul_pos hR hW) hRW
  · dsimp only [serialLastRestCon, mkSerialCon]
    split_ifs with hR
    · exact Nat.zero_le _
    · exact le_trans (Nat.sub_le _ _)
        (le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hR)) hRW)
  · dsimp only [serialCol0Con, mkSerialCon]
    split_ifs with hW
    · exact Nat.zero_le _
    · by_cases hR : L.R = 0
      · simp [hR]
      · exact le_trans (Nat.sub_le _ _)
          (le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hW)) hRW)
  · dsimp only [serialGenericCon, mkSerialCon]
    exact le_trans (Nat.sub_le _ _) (le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hRW)

private lemma s1Cons_count_le (I : S1Inst T) : ∀ C ∈ I.s1Cons, C.count ≤ I.total := by
  have hsel_lb : I.depth + 1 ≤ I.selGrid.size := by
    have hS : 1 ≤ I.selGrid.S := by dsimp only [selGrid]; omega
    have hcs : 1 ≤ I.selGrid.cs := by dsimp only [selGrid, GridParams.cs]; omega
    have h1 : I.depth + 1 ≤ I.selGrid.R * I.selGrid.S := by
      change I.depth + 1 ≤ (I.depth + 1) * I.selGrid.S
      exact Nat.le_mul_of_pos_right _ hS
    have h2 : I.selGrid.R * I.selGrid.S ≤ I.selGrid.size := by
      dsimp only [GridParams.size]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ hcs)
    exact le_trans h1 h2
  have hsel_tot : I.selGrid.size ≤ I.total := by
    have hp : I.sOff + I.selGrid.size = I.pOff := rfl
    have h2 := le_trans I.pOff_le_dOff (le_trans I.dOff_le_zOff I.zOff_le_total)
    omega
  intro C hC
  unfold s1Cons at hC
  rcases List.mem_append.mp hC with hC | hC
  · rcases List.mem_append.mp hC with hC | hC
    · rcases List.mem_append.mp hC with hC | hC
      · rcases List.mem_append.mp hC with hC | hC
        · rcases List.mem_append.mp hC with hC | hC
          · rcases List.mem_append.mp hC with hC | hC
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
              rcases hC with rfl | rfl | rfl
              · dsimp only [recCon]; omega
              · dsimp only [selFinal, bitCon]; omega
              · dsimp only [zeroCon, zeroRangeCon, total]; omega
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hC
              dsimp only [bitCon]; omega
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hC
            dsimp only [eqRangeCon]
            have h1 : I.ι.1 ≤ I.selGrid.S := by dsimp only [selGrid]; omega
            have h2 : I.selGrid.S ≤ I.selGrid.R * I.selGrid.S :=
              Nat.le_mul_of_pos_left _ (by dsimp only [selGrid]; omega)
            have hcs : 1 ≤ I.selGrid.cs := by dsimp only [selGrid, GridParams.cs]; omega
            have h3 : I.selGrid.R * I.selGrid.S ≤ I.selGrid.size := by
              dsimp only [GridParams.size]
              exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ hcs)
            omega
        · obtain ⟨p, _, hpC⟩ := List.mem_flatMap.mp hC
          dsimp only [padCons, copyPadCons] at hpC
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpC
          rcases hpC with rfl | rfl
          · dsimp only [eqRangeCon]
            have h1 := I.demOff_add_le_nIn p.1 p.2
            have hn := I.nIn_le_total
            omega
          · dsimp only [zeroRangeCon]
            have hi : 0 < nI (N := N) := Finset.card_pos.mpr ⟨p.1, Finset.mem_univ p.1⟩
            have hpad : I.padSize ≤ 2 * nI (N := N) * I.padSize :=
              Nat.le_mul_of_pos_left _ (by omega)
            have hz := I.zOff_le_total
            dsimp only [zOff] at hz
            omega
      · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        dsimp only [FCon.shiftTag]
        have hle := gridCons_count_le I.selGrid (by dsimp only [selGrid]; omega)
          (by dsimp only [selGrid]; omega) C₀ hC₀
        omega
    · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      obtain ⟨ep, _, hCep⟩ := List.mem_flatMap.mp hC₀
      dsimp only [FCon.shiftTag]
      have hle := gridCons_count_le (I.payGrid ep.1 ep.2) (by dsimp only [payGrid]; omega)
        (by dsimp only [payGrid, Spay]; omega) C₀ hCep
      have he : 0 < nE (N := N) := Finset.card_pos.mpr ⟨ep.1, Finset.mem_univ ep.1⟩
      have hps : (I.payGrid ep.1 ep.2).size ≤ I.paySize := le_rfl
      have hp2 : I.paySize ≤ 2 * nE (N := N) * I.paySize :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hd_tot := le_trans I.dOff_le_zOff I.zOff_le_total
      dsimp only [dOff] at hd_tot
      omega
  · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    dsimp only [FCon.shiftTag]
    have hle := serialCons_count_le I.CS (nE (N := N) * I.P.W.ib)
      (pickRule I.cc) I.cntLayout C₀ hC₀
    have hcnt : I.cntLayout.R * I.cntLayout.W * (I.CS + 2) = I.cntSize := rfl
    have hs_tot := le_trans I.sOff_le_pOff
      (le_trans I.pOff_le_dOff (le_trans I.dOff_le_zOff I.zOff_le_total))
    dsimp only [sOff] at hs_tot
    omega

/-- Every operation in `I.prog` repeats at most `I.nIn + I.numHid` times. -/
lemma prog_maxCount_le (I : S1Inst T) : I.prog.maxCount ≤ I.nIn + I.numHid := by
  rw [I.nIn_add_numHid_eq_total]
  dsimp only [prog, progOfFCons, SymbolicTermProg.maxCount]
  refine foldl_max_repCount_le _ 0 I.total (Nat.zero_le _) fun op hop => ?_
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hop
  exact s1Cons_count_le I C hC

private lemma segTotal_le_length_mul {α : Type*} (w : α → ℕ) (ls : List α) (B : ℕ)
    (hw : ∀ x ∈ ls, w x ≤ B) : segTotal w ls ≤ ls.length * B := by
  induction ls with
  | nil => simp [segTotal]
  | cons x xs ih =>
    simp only [segTotal, List.map_cons, List.sum_cons, List.length_cons]
    have hx := hw x List.mem_cons_self
    have hxs := ih fun y hy => hw y (List.mem_cons_of_mem _ hy)
    dsimp only [segTotal] at hxs
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Constant coefficient for `I.nIn` in terms of `M + 1`. -/
def s1InConst (P : SymS1Params T) (C_d : ℕ) : ℕ :=
  2 * nI (N := N) + 2 * nE (N := N) * C_d * (P.W.sm + P.W.Sm)

/-- External input wire count bound `O(M + 1)`. -/
lemma nIn_le (I : S1Inst T) {C_d : ℕ} (M : ℕ) (ha : ∀ i, I.a i ≤ M)
    (hι1 : I.ι.1 ≤ I.depth * I.P.W.sm) (hι2 : ∀ e, I.ι.2 e ≤ I.depth * I.P.W.Sm)
    (hd : I.depth ≤ C_d * (M + 1)) :
    I.nIn ≤ s1InConst I.P C_d * (M + 1) := by
  have hincDem : ∀ p : N.I → Prop, [DecidablePred p] →
      segTotal I.a (Finset.univ.filter p).toList ≤ nI (N := N) * (M + 1) := fun p _ => by
    have hlen : (Finset.univ.filter p).toList.length ≤ nI (N := N) := by
      rw [Finset.length_toList]
      exact Finset.card_filter_le _ _
    exact le_trans (segTotal_le_length_mul _ _ _ fun i _ => by have := ha i; omega)
      (Nat.mul_le_mul_right _ hlen)
  have hsup_pt : ∀ e : N.E,
      I.ι.1 + I.ι.2 e ≤ C_d * (I.P.W.sm + I.P.W.Sm) * (M + 1) := fun e => by
    have h1 : I.ι.1 + I.ι.2 e ≤ I.depth * (I.P.W.sm + I.P.W.Sm) := by
      have := hι2 e
      rw [Nat.mul_add]
      omega
    calc I.ι.1 + I.ι.2 e ≤ I.depth * (I.P.W.sm + I.P.W.Sm) := h1
      _ ≤ (C_d * (M + 1)) * (I.P.W.sm + I.P.W.Sm) := Nat.mul_le_mul_right _ hd
      _ = C_d * (I.P.W.sm + I.P.W.Sm) * (M + 1) := by ring
  have hincSup : ∀ p : N.E → Prop, [DecidablePred p] →
      segTotal (fun e => I.ι.1 + I.ι.2 e) (Finset.univ.filter p).toList ≤
        nE (N := N) * C_d * (I.P.W.sm + I.P.W.Sm) * (M + 1) := fun p _ => by
    have hlen : (Finset.univ.filter p).toList.length ≤ nE (N := N) := by
      rw [Finset.length_toList]
      exact Finset.card_filter_le _ _
    calc segTotal (fun e => I.ι.1 + I.ι.2 e) (Finset.univ.filter p).toList
        ≤ (Finset.univ.filter p).toList.length * (C_d * (I.P.W.sm + I.P.W.Sm) * (M + 1)) :=
          segTotal_le_length_mul _ _ _ fun e _ => hsup_pt e
      _ ≤ nE (N := N) * (C_d * (I.P.W.sm + I.P.W.Sm) * (M + 1)) :=
          Nat.mul_le_mul_right _ hlen
      _ = nE (N := N) * C_d * (I.P.W.sm + I.P.W.Sm) * (M + 1) := by ring
  have hds := hincDem (fun i => N.demSrc i = I.v)
  have hdd := hincDem (fun i => N.demDst i = I.v)
  have hss := hincSup (fun e => N.supSrc e = I.v)
  have hsd := hincSup (fun e => N.supDst e = I.v)
  have hadd := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hds hdd) hss) hsd
  dsimp only [nIn, incNumIn, s1InConst]
  calc segTotal I.a (incDemSrc N I.v) + segTotal I.a (incDemDst N I.v) +
        segTotal (fun e => I.ι.1 + I.ι.2 e) (incSupSrc N I.v) +
        segTotal (fun e => I.ι.1 + I.ι.2 e) (incSupDst N I.v)
      ≤ nI (N := N) * (M + 1) + nI (N := N) * (M + 1) +
          nE (N := N) * C_d * (I.P.W.sm + I.P.W.Sm) * (M + 1) +
          nE (N := N) * C_d * (I.P.W.sm + I.P.W.Sm) * (M + 1) := hadd
    _ = (2 * nI (N := N) + 2 * nE (N := N) * C_d * (I.P.W.sm + I.P.W.Sm)) * (M + 1) := by ring

end S1Inst

end Superlinear.CompressionBridge
