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

public import Superlinear.CompressionBridge.CompressionDiagMemStmt

/-!
# Compression-to-Diag `S1` Program Emission and Shared `SymOp` Emitters (`§4B.2b`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### §4B.2b: `S1` Program Emission (`hS1EmitProg`) and Shared `SymOp` Emitters -/

section MemStmtDiag

private lemma dvLt {w s : ℕ} (h : 200 ≤ 2 ^ w) (hs : s < 200 := by decide) : s < 2 ^ w :=
  Nat.lt_of_lt_of_le hs h

private lemma dv200 {w s : ℕ} (h : 200 ≤ 2 ^ w) (h1 : 32 ≤ s := by decide)
    (h2 : s < 200 := by decide) : 32 ≤ s ∧ s < 2 ^ w :=
  ⟨h1, Nat.lt_of_lt_of_le h2 h⟩

private lemma dvNeB {s b : ℕ} (hb : 200 ≤ b) (hs : s < 200 := by decide) : s ≠ b := by
  omega

private lemma dvNotMem2 {x a b : ℕ} (hx : 200 ≤ x)
    (ha : a < 200 := by decide) (hb : b < 200 := by decide) : x ∉ [a, b] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma emit_eV {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr, h]

private lemma emit_eC {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {c : ℕ} (hc : c < 2 ^ w) :
    evalHExpr w R A Dc wm (eC c) = some c := by
  simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt hc]

private lemma emit_getElem_of_eq {α : Type*} {xs ys : List α} (h : xs = ys)
    {i : ℕ} (hi : i < xs.length) : xs[i]'hi = ys[i]'(h ▸ hi) := by
  subst h; rfl

private lemma addOffLt {a b s m : ℕ} (h : a + s ≤ m) (hb : b < s := by decide) : a + b < m := by
  omega

private lemma neAddOfNe {a b c : ℕ} (h : b ≠ c := by decide) : a + b ≠ a + c := by omega
private lemma neAddOfOut {x a o s : ℕ} (hx : x < a ∨ a + s ≤ x) (ho : o < s := by decide) :
    x ≠ a + o := by
  omega

private lemma sub_le_of_le {a b c d : ℕ} (h1 : a - b ≤ c) (h2 : b ≤ d) : a - d ≤ c :=
  (Nat.sub_le_sub_left h2 a).trans h1

private lemma arith_sub_add_one {a n : ℕ} (h1 : 0 < n) (h2 : n ≤ a) :
    a - n + 1 = a - (n - 1) := by omega

private lemma arith_add_sub_one {o a n c : ℕ} (h1 : 0 < n) (h2 : n ≤ a) :
    o + c * (a - n) + c = o + c * (a - (n - 1)) := by
  rw [← arith_sub_add_one h1 h2]; ring

private lemma ult_zero_eq (x : ℕ) : (if 0 < x then 1 else 0) = (if x = 0 then 0 else 1) := by
  cases x <;> rfl

private lemma sub_le_chain {a b c d e : ℕ} (h1 : a - b ≤ c) (h2 : c - d ≤ e) :
    a - (b + d) ≤ e := by omega

/-! #### §4B.2b: `S1` Program Emission (`hS1EmitProg`) and Shared `SymOp` Emitters -/

lemma s1MemOK_of_frame {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr : ℕ} {wm wm' : ℕ → ℕ}
    (hS1 : S1MemOK S E libOff basePtr wm)
    (hfr : ∀ x, basePtr ≤ x → x < basePtr + (s1StaticWords S E libOff basePtr).length →
      wm' x = wm x) :
    S1MemOK S E libOff basePtr wm' := by
  have hlen : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hhdr : ∀ off < s1HdrSize, wm' (basePtr + off) = wm (basePtr + off) :=
    fun off ho => hfr (basePtr + off) (by omega) (by omega)
  exact
    { hdr_nI := (hhdr s1OffNI (by decide)).trans hS1.hdr_nI
      hdr_nE := (hhdr s1OffNE (by decide)).trans hS1.hdr_nE
      hdr_nV := (hhdr s1OffNV (by decide)).trans hS1.hdr_nV
      hdr_j0 := (hhdr s1OffJ0 (by decide)).trans hS1.hdr_j0
      hdr_Mnat := (hhdr s1OffMnat (by decide)).trans hS1.hdr_Mnat
      hdr_j0M := (hhdr s1OffJ0M (by decide)).trans hS1.hdr_j0M
      hdr_sm := (hhdr s1OffSm (by decide)).trans hS1.hdr_sm
      hdr_SM := (hhdr s1OffSM (by decide)).trans hS1.hdr_SM
      hdr_dm := (hhdr s1OffDm (by decide)).trans hS1.hdr_dm
      hdr_ib := (hhdr s1OffIb (by decide)).trans hS1.hdr_ib
      hdr_bj := (hhdr s1OffBj (by decide)).trans hS1.hdr_bj
      hdr_bs := (hhdr s1OffBs (by decide)).trans hS1.hdr_bs
      hdr_bS := (hhdr s1OffBS (by decide)).trans hS1.hdr_bS
      hdr_kb := (hhdr s1OffKb (by decide)).trans hS1.hdr_kb
      hdr_CS := (hhdr s1OffCS (by decide)).trans hS1.hdr_CS
      hdr_recSize := (hhdr s1OffRecSize (by decide)).trans hS1.hdr_recSize
      hdr_C0 := (hhdr s1OffC0 (by decide)).trans hS1.hdr_C0
      hdr_hScale := (hhdr s1OffHScale (by decide)).trans hS1.hdr_hScale
      hdr_qScale := (hhdr s1OffQScale (by decide)).trans hS1.hdr_qScale
      hdr_pwbC := (hhdr s1OffPwbC (by decide)).trans hS1.hdr_pwbC
      hdr_tagSel := (hhdr s1OffTagSel (by decide)).trans hS1.hdr_tagSel
      hdr_tagPay := (hhdr s1OffTagPay (by decide)).trans hS1.hdr_tagPay
      hdr_tagCnt := (hhdr s1OffTagCnt (by decide)).trans hS1.hdr_tagCnt
      hdr_tagRec := (hhdr s1OffTagRec (by decide)).trans hS1.hdr_tagRec
      hdr_gICnt := (hhdr s1OffGICnt (by decide)).trans hS1.hdr_gICnt
      hdr_Cd := (hhdr s1OffCd (by decide)).trans hS1.hdr_Cd
      hdr_libOff := (hhdr s1OffLibOff (by decide)).trans hS1.hdr_libOff
      hdr_arity := (hhdr s1OffArity (by decide)).trans hS1.hdr_arity
      hdr_oJ := (hhdr s1OffOJ (by decide)).trans hS1.hdr_oJ
      hdr_recInStart := (hhdr s1OffRecInStart (by decide)).trans hS1.hdr_recInStart
      pInv_eq := fun i => by
        rw [hhdr s1OffPInvPtr (by decide)]
        exact (hfr _ (by have := hS1.pInvPtr_ge; omega)
          (by have := hS1.pInvPtr_lt; omega)).trans (hS1.pInv_eq i)
      qMul_eq := fun e => by
        rw [hhdr s1OffQMulPtr (by decide)]
        exact (hfr _ (by have := hS1.qMulPtr_ge; omega)
          (by have := hS1.qMulPtr_lt; omega)).trans (hS1.qMul_eq e)
      dVec_eq := fun g i => by
        rw [hhdr s1OffDVecPtr (by decide)]
        have hlt := hS1.dVecPtr_lt
        have hm : (g.val + 1) * Fintype.card N.I ≤
            (gIList N E.T.KI).length * Fintype.card N.I := Nat.mul_le_mul_right _ g.isLt
        rw [Nat.add_one_mul] at hm
        exact (hfr _ (by have := hS1.dVecPtr_ge; omega) (by omega)).trans (hS1.dVec_eq g i)
      pInvPtr_ge := by rw [hhdr s1OffPInvPtr (by decide)]; exact hS1.pInvPtr_ge
      qMulPtr_ge := by rw [hhdr s1OffQMulPtr (by decide)]; exact hS1.qMulPtr_ge
      dVecPtr_ge := by rw [hhdr s1OffDVecPtr (by decide)]; exact hS1.dVecPtr_ge
      pInvPtr_lt := by rw [hhdr s1OffPInvPtr (by decide)]; exact hS1.pInvPtr_lt
      qMulPtr_lt := by rw [hhdr s1OffQMulPtr (by decide)]; exact hS1.qMulPtr_lt
      dVecPtr_lt := by rw [hhdr s1OffDVecPtr (by decide)]; exact hS1.dVecPtr_lt
      mem_range_ge32 := fun off ho =>
        (hfr (basePtr + off) (by omega) (by omega)).trans (hS1.mem_range_ge32 off ho) }

lemma s1MemOK_hdr_eq {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr : ℕ} {wm : ℕ → ℕ}
    (hS1 : S1MemOK S E libOff basePtr wm) (k : ℕ) (hk : k < s1HdrSize) :
    wm (basePtr + k) = (s1StaticHdr S E libOff basePtr)[k]'(by
      rw [s1StaticHdr_length]; exact hk) := by
  have hlen : k < (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  rw [hS1.mem_range_ge32 k hlen]
  dsimp only [s1StaticWords]
  exact List.getElem_append_left (by rw [s1StaticHdr_length]; exact hk)

lemma list_getElem_split_mid {α : Type*} (a b c : List α) {i : ℕ} (hi : i < b.length) :
    (a ++ b ++ c)[a.length + i]'(by simp only [List.length_append]; omega) = b[i] := by
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp

lemma s1MemOK_body_eq {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm)
    (k : ℕ) (hk : k < (s1StaticBody S E basePtr).length) :
    wm (basePtr + s1HdrSize + k) = (s1StaticBody S E basePtr)[k] := by
  have hlen : s1HdrSize + k < (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  rw [add_assoc, hS1.mem_range_ge32 (s1HdrSize + k) hlen]
  dsimp only [s1StaticWords] at hlen ⊢
  rw [List.getElem_append_right (by rw [s1StaticHdr_length]; omega)]
  simp [s1StaticHdr_length]

lemma list_getElem_split_mid_r {α : Type*} {xs a b c : List α}
    (hxs : xs = a ++ (b ++ c)) {i : ℕ} (hi : i < b.length) :
    xs[a.length + i]'(by rw [hxs]; simp only [List.length_append]; omega) = b[i] := by
  subst hxs
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  have hsub : a.length + i - a.length = i := by omega
  simp only [hsub, List.getElem_append_left hi]

lemma list_flatMap_finCast {α β : Type*} (xs : List α) (n : ℕ) (hn : xs.length = n)
    (g : α → List β) :
    xs.flatMap g = (List.finRange n).flatMap (fun k => g (xs[k.val]'(hn ▸ k.isLt))) := by
  subst hn
  have h : xs = (List.finRange xs.length).map (fun k => xs[k.val]) := by
    apply List.ext_getElem <;> simp
  conv_lhs => rw [h]
  rw [List.flatMap_map]

lemma mSeqList_maxConst_lt {Bnd : ℕ} :
    ∀ (ss : List MemStmt), 0 < Bnd → (∀ s ∈ ss, s.maxConst < Bnd) → (mSeqList ss).maxConst < Bnd
  | [], h0, _ => by simp [mSeqList, MemStmt.maxConst, h0]
  | [s], _, hs => hs s (by simp)
  | s :: s' :: ss, h0, hs => by
    have h1 : s.maxConst < Bnd := hs s (by simp)
    have h2 : (mSeqList (s' :: ss)).maxConst < Bnd :=
      mSeqList_maxConst_lt (s' :: ss) h0 (fun u hu => hs u (by simp [hu]))
    simp only [mSeqList, MemStmt.maxConst]
    omega

lemma s1Body_slice_eq {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm)
    {pref tgt rest : List ℕ} (hsplit : s1StaticBody S E basePtr = pref ++ (tgt ++ rest))
    {ptr : ℕ} (hptr : ptr = basePtr + s1HdrSize + pref.length)
    {i : ℕ} (hi : i < tgt.length) :
    wm (ptr + i) = tgt[i] := by
  have hk : pref.length + i < (s1StaticBody S E basePtr).length := by
    rw [hsplit]; simp only [List.length_append]; omega
  rw [hptr, add_assoc, s1MemOK_body_eq hS1 _ hk]
  exact list_getElem_split_mid_r hsplit hi

lemma s1StaticBody_lengths_and_ptrs {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S) (_basePtr : ℕ) :
    let T := E.T; let P := E.P; let W := P.W
    let nI := Fintype.card N.I; let nE := Fintype.card N.E; let _nV := Fintype.card N.V
    let _gIs := gIList N T.KI; let _arity := W.arity nE nI
    let payFinOrd := (Finset.univ : Finset N.E).toList
    let payGrdOrd := (Finset.univ : Finset (N.E × Bool)).toList
    let padOrd := (Finset.univ : Finset (N.I × Bool)).toList
    payFinOrd.length = nE ∧ payGrdOrd.length = 2 * nE ∧ padOrd.length = 2 * nI := by
  intro T P W nI nE _nV _gIs _arity payFinOrd payGrdOrd padOrd
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [payFinOrd]; rw [Finset.length_toList, Finset.card_univ]
  · dsimp only [payGrdOrd]; rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool]; ring
  · dsimp only [padOrd]; rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool]; ring

lemma list_flatMap_split_prefix_nat {α : Type*} (n : ℕ) (f : Fin n → List α)
    (k : Fin n) (i : ℕ) (hi : i < (f k).length) :
    let prefLen := ((List.finRange k.val).map fun j =>
      (f ⟨j.val, lt_trans j.isLt k.isLt⟩).length).sum
    prefLen + i < ((List.finRange n).flatMap f).length ∧
      ((List.finRange n).flatMap f)[prefLen + i]'(by
        have hsp := list_flatMap_split_prefix n f k
        have hl : ((List.finRange k.val).flatMap fun j =>
            f ⟨j.val, lt_trans j.isLt k.isLt⟩).length = prefLen := List.length_flatMap
        rw [hsp, List.length_append, List.length_append, hl]; omega) = (f k)[i] := by
  intro prefLen
  have hsp := list_flatMap_split_prefix n f k
  have hl : ((List.finRange k.val).flatMap fun j =>
      f ⟨j.val, lt_trans j.isLt k.isLt⟩).length = prefLen := List.length_flatMap
  refine ⟨by rw [hsp, List.length_append, List.length_append, hl]; omega, ?_⟩
  have hget := emit_getElem_of_eq hsp (i := prefLen + i)
    (by rw [hsp, List.length_append, List.length_append, hl]; omega)
  refine hget.trans ?_
  let pre := (List.finRange k.val).flatMap fun j => f ⟨j.val, lt_trans j.isLt k.isLt⟩
  let suf := (List.finRange (n - (k.val + 1))).flatMap fun r => f ⟨k.val + 1 + r.val, by omega⟩
  have h2 : ∀ (p : ℕ) (hp : p = pre.length) (hh : p + i < (pre ++ f k ++ suf).length),
      (pre ++ f k ++ suf)[p + i]'hh = (f k)[i] := by
    intro p hp hh; subst hp; exact list_getElem_split_mid _ _ _ hi
  exact h2 prefLen hl.symm _

private lemma list_flatMap_split_nat {α : Type*} (n : ℕ) (f : Fin n → List α)
    (k : Fin n) (i p : ℕ) (hi : i < (f k).length)
    (hp : ((List.finRange k.val).map fun j =>
      (f ⟨j.val, lt_trans j.isLt k.isLt⟩).length).sum = p) :
    p + i < ((List.finRange n).flatMap f).length ∧
      ((List.finRange n).flatMap f)[p + i]'(by
        subst hp; exact (list_flatMap_split_prefix_nat n f k i hi).1) = (f k)[i] := by
  subst hp; exact list_flatMap_split_prefix_nat n f k i hi

private lemma s1MemOK_hdr_ptrs {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm) :
    let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
    let gLen := (gIList N E.T.KI).length; let ar := E.P.W.arity nE nI
    let pf := (Finset.univ : Finset N.E).toList.length
    let pg := (Finset.univ : Finset (N.E × Bool)).toList.length
    let po := (Finset.univ : Finset (N.I × Bool)).toList.length
    let b0 := basePtr + s1HdrSize + nI + nE + nE + nE + gLen * nI
    wm (basePtr + s1OffRecTagPtr) = b0 ∧
    wm (basePtr + s1OffRecAddrPtr) = b0 + nV * gLen ∧
    wm (basePtr + s1OffSupIncPtr) = b0 + nV * gLen + 3 * ar ∧
    wm (basePtr + s1OffDemIncPtr) = b0 + nV * gLen + 3 * ar + 2 * (nV * nE) ∧
    wm (basePtr + s1OffRefEndPtr) = b0 + nV * gLen + 3 * ar + 2 * (nV * nE) + 2 * (nV * nI) ∧
    wm (basePtr + s1OffPayFinPtr) =
      b0 + nV * gLen + 3 * ar + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV ∧
    wm (basePtr + s1OffPayGrdPtr) =
      b0 + nV * gLen + 3 * ar + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + pf ∧
    wm (basePtr + s1OffPadOrdPtr) =
      b0 + nV * gLen + 3 * ar + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + pf + 2 * pg ∧
    wm (basePtr + s1OffVertHdrPtr) =
      b0 + nV * gLen + 3 * ar + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + pf + 2 * pg + 2 * po ∧
    wm (basePtr + s1OffPayFinLen) = pf ∧
    wm (basePtr + s1OffPayGrdLen) = pg ∧
    wm (basePtr + s1OffPadOrdLen) = po := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (s1MemOK_hdr_eq hS1 s1OffRecTagPtr (by decide)).trans rfl
  · exact (s1MemOK_hdr_eq hS1 s1OffRecAddrPtr (by decide)).trans rfl
  · exact (s1MemOK_hdr_eq hS1 s1OffSupIncPtr (by decide)).trans rfl
  · exact (s1MemOK_hdr_eq hS1 s1OffDemIncPtr (by decide)).trans rfl
  · exact (s1MemOK_hdr_eq hS1 s1OffRefEndPtr (by decide)).trans rfl
  · exact (s1MemOK_hdr_eq hS1 s1OffPayFinPtr (by decide)).trans rfl
  · exact (s1MemOK_hdr_eq hS1 s1OffPayGrdPtr (by decide)).trans rfl
  · exact (s1MemOK_hdr_eq hS1 s1OffPadOrdPtr (by decide)).trans rfl
  · exact (s1MemOK_hdr_eq hS1 s1OffVertHdrPtr (by decide)).trans rfl
  · exact (s1MemOK_hdr_eq hS1 s1OffPayFinLen (by decide)).trans rfl
  · exact (s1MemOK_hdr_eq hS1 s1OffPayGrdLen (by decide)).trans rfl
  · exact (s1MemOK_hdr_eq hS1 s1OffPadOrdLen (by decide)).trans rfl

private lemma s1MemOK_hdr_totLen {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm) :
    let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
    let gLen := (gIList N E.T.KI).length; let ar := E.P.W.arity nE nI
    let pf := (Finset.univ : Finset N.E).toList.length
    let pg := (Finset.univ : Finset (N.E × Bool)).toList.length
    let po := (Finset.univ : Finset (N.I × Bool)).toList.length
    let vbp := basePtr + s1HdrSize + nI + nE + nE + nE + gLen * nI + nV * gLen + 3 * ar +
      2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + pf + 2 * pg + 2 * po + 10 * nV
    wm (basePtr + s1OffTotLen) = (vbp - basePtr) + ((List.finRange nV).map fun v =>
      let vv := (Fintype.equivFin N.V).symm v
      (incDemSrc N vv).length + (incDemDst N vv).length + (incSupSrc N vv).length +
        (incSupDst N vv).length + 2 * ((Finset.univ : Finset (N.E × Bool)).toList.filter fun ep =>
          if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv).length).sum :=
  (s1MemOK_hdr_eq hS1 s1OffTotLen (by decide)).trans rfl

private lemma pickAL_len {N : WireNetworkSpec} {H' : ℝ} (T : RatS1Template N H') (ib : ℕ) :
    ((List.finRange (Fintype.card N.E)).map fun e => (pickConstsOf T ib).A e).length =
      Fintype.card N.E := by
  exact (List.length_map (f := fun e : Fin (Fintype.card N.E) => (pickConstsOf T ib).A e)).trans
    List.length_finRange

private lemma pickBL_len {N : WireNetworkSpec} {H' : ℝ} (T : RatS1Template N H') (ib : ℕ) :
    ((List.finRange (Fintype.card N.E)).map fun e => (pickConstsOf T ib).B e).length =
      Fintype.card N.E := by
  exact (List.length_map (f := fun e : Fin (Fintype.card N.E) => (pickConstsOf T ib).B e)).trans
    List.length_finRange

private lemma s1MemOK_extra_tail {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm) :
    let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
    let eV := Fintype.equivFin N.V; let eE := eIdx N; let eI := iIdx N
    let payFinOrd := (Finset.univ : Finset N.E).toList
    let payGrdOrd := (Finset.univ : Finset (N.E × Bool)).toList
    let padOrd := (Finset.univ : Finset (N.I × Bool)).toList
    let refEndP := wm (basePtr + s1OffRefEndPtr)
    let payFinP := wm (basePtr + s1OffPayFinPtr)
    let payGrdP := wm (basePtr + s1OffPayGrdPtr)
    let padOrdP := wm (basePtr + s1OffPadOrdPtr)
    (∀ v : Fin nV, let ep := S1Inst.refEnd N (eV.symm v)
      wm (refEndP + 2 * v.val) = (eE ep.1 : ℕ) ∧ wm (refEndP + 2 * v.val + 1) = ep.2.toNat) ∧
    (∀ k : Fin nE,
      wm (payFinP + k.val) = (eE (payFinOrd[k.val]'(by
        rw [(s1StaticBody_lengths_and_ptrs S E basePtr).1]; exact k.isLt)) : ℕ)) ∧
    (∀ k : Fin (2 * nE), let ep := payGrdOrd[k.val]'(by
        rw [(s1StaticBody_lengths_and_ptrs S E basePtr).2.1]; exact k.isLt)
      wm (payGrdP + 2 * k.val) = (eE ep.1 : ℕ) ∧ wm (payGrdP + 2 * k.val + 1) = ep.2.toNat) ∧
    (∀ k : Fin (2 * nI), let ip := padOrd[k.val]'(by
        rw [(s1StaticBody_lengths_and_ptrs S E basePtr).2.2]; exact k.isLt)
      wm (padOrdP + 2 * k.val) = (eI ip.1 : ℕ) ∧ wm (padOrdP + 2 * k.val + 1) = ip.2.toNat) := by
  intro nI nE nV eV eE eI payFinOrd payGrdOrd padOrd refEndP payFinP payGrdP padOrdP
  let T := E.T; let P := E.P; let W := P.W
  let gIs := gIList N T.KI; let arity := W.arity nE nI
  let recTagP := wm (basePtr + s1OffRecTagPtr)
  let recAddrP := wm (basePtr + s1OffRecAddrPtr)
  let supIncP := wm (basePtr + s1OffSupIncPtr)
  let demIncP := wm (basePtr + s1OffDemIncPtr)
  let vertHdrP := wm (basePtr + s1OffVertHdrPtr)
  obtain ⟨hlPF, hlPG, hlPO⟩ := s1StaticBody_lengths_and_ptrs S E basePtr
  let pInvL := (List.finRange nI).map fun i => S.pInv (eI.symm i)
  let qMulL := (List.finRange nE).map fun e => S.qMul (eE.symm e)
  let pickAL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).A e
  let pickBL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).B e
  let dVecL := gIs.flatMap fun gI => (List.finRange nI).map fun i => T.d_vec gI (eI.symm i)
  let recTagL := (List.finRange nV).flatMap fun v =>
    gIs.map fun gI => (S1Inst.recKeys T).idxOf (eV.symm v, gI)
  let recAddrL := (List.finRange arity).flatMap fun k =>
    let r := s1RecAddrSpec P k.val; [r.1, r.2.1, r.2.2]
  let supIncL := (List.finRange nV).flatMap fun v =>
    (List.finRange nE).flatMap fun e =>
      [if N.supSrc (eE.symm e) = eV.symm v then 1 else 0,
       if N.supDst (eE.symm e) = eV.symm v then 1 else 0]
  let demIncL := (List.finRange nV).flatMap fun v =>
    (List.finRange nI).flatMap fun i =>
      [if N.demSrc (eI.symm i) = eV.symm v then 1 else 0,
       if N.demDst (eI.symm i) = eV.symm v then 1 else 0]
  let refEndL := (List.finRange nV).flatMap fun v =>
    let ep := S1Inst.refEnd N (eV.symm v); [(eE ep.1 : ℕ), ep.2.toNat]
  let payFinL := payFinOrd.map fun e => (eE e : ℕ)
  let payGrdL := payGrdOrd.flatMap fun ep => [(eE ep.1 : ℕ), ep.2.toNat]
  let padOrdL := padOrd.flatMap fun ip => [(eI ip.1 : ℕ), ip.2.toNat]
  let vIncLists : Fin nV → List ℕ × List ℕ × List ℕ × List ℕ × List ℕ := fun v =>
    let vv := eV.symm v
    let dSrc := (incDemSrc N vv).map fun i => (eI i : ℕ)
    let dDst := (incDemDst N vv).map fun i => (eI i : ℕ)
    let sSrc := (incSupSrc N vv).map fun e => (eE e : ℕ)
    let sDst := (incSupDst N vv).map fun e => (eE e : ℕ)
    let agr := (payGrdOrd.filter fun ep =>
      if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv).flatMap fun ep =>
      [(eE ep.1 : ℕ), ep.2.toNat]
    (dSrc, dDst, sSrc, sDst, agr)
  let vertHdrL := (List.finRange nV).flatMap fun v =>
    let t := vIncLists v
    let b := basePtr + s1HdrSize + nI + nE + nE + nE + gIs.length * nI + nV * gIs.length +
      3 * arity + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + payFinOrd.length +
      2 * payGrdOrd.length + 2 * padOrd.length + 10 * nV +
      ((List.finRange v.val).map fun j =>
        let tj := vIncLists ⟨j.val, lt_trans j.isLt v.isLt⟩
        tj.1.length + tj.2.1.length + tj.2.2.1.length + tj.2.2.2.1.length +
          tj.2.2.2.2.length).sum
    let p1 := b + t.1.length; let p2 := p1 + t.2.1.length
    let p3 := p2 + t.2.2.1.length; let p4 := p3 + t.2.2.2.1.length
    [b, t.1.length, p1, t.2.1.length, p2, t.2.2.1.length, p3, t.2.2.2.1.length,
     p4, t.2.2.2.2.length / 2]
  let vertBodyL := (List.finRange nV).flatMap fun v =>
    let t := vIncLists v
    t.1 ++ t.2.1 ++ t.2.2.1 ++ t.2.2.2.1 ++ t.2.2.2.2
  have hl_pI : pInvL.length = nI := by
    dsimp only [pInvL]; rw [List.length_map, List.length_finRange]
  have hl_qM : qMulL.length = nE := by
    dsimp only [qMulL]; rw [List.length_map, List.length_finRange]
  have hl_pA : pickAL.length = nE := pickAL_len T W.ib
  have hl_pB : pickBL.length = nE := pickBL_len T W.ib
  have hl_dV : dVecL.length = gIs.length * nI := by
    simp [dVecL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hl_rT : recTagL.length = nV * gIs.length := by
    simp [recTagL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hl_rA : recAddrL.length = 3 * arity := by
    simp [recAddrL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_comm]
  have hl_sI : supIncL.length = 2 * (nV * nE) := by
    have h1 : ∀ v : Fin nV, ((List.finRange nE).flatMap fun e =>
        [if N.supSrc (eE.symm e) = eV.symm v then 1 else 0,
         if N.supDst (eE.symm e) = eV.symm v then 1 else 0]).length = 2 * nE := fun v => by
      simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    dsimp only [supIncL]; rw [List.length_flatMap]
    simp only [h1, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]; ring
  have hl_dI : demIncL.length = 2 * (nV * nI) := by
    have h1 : ∀ v : Fin nV, ((List.finRange nI).flatMap fun i =>
        [if N.demSrc (eI.symm i) = eV.symm v then 1 else 0,
         if N.demDst (eI.symm i) = eV.symm v then 1 else 0]).length = 2 * nI := fun v => by
      simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    dsimp only [demIncL]; rw [List.length_flatMap]
    simp only [h1, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]; ring
  have hl_rE : refEndL.length = 2 * nV := by
    simp [refEndL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_comm]
  have hl_pF : payFinL.length = nE := by dsimp only [payFinL]; rw [List.length_map]; exact hlPF
  have hl_pG : payGrdL.length = 2 * (2 * nE) := by
    dsimp only [payGrdL]; rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
    have hpg : payGrdOrd.length = 2 * nE := hlPG; omega
  have hl_pO : padOrdL.length = 2 * (2 * nI) := by
    dsimp only [padOrdL]; rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
    have hpo : padOrd.length = 2 * nI := hlPO; omega
  have hl_vH : vertHdrL.length = 10 * nV := by
    simp [vertHdrL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_comm]
  have hl_vB : vertBodyL.length = ((List.finRange nV).map fun v =>
      (vIncLists v).1.length + (vIncLists v).2.1.length + (vIncLists v).2.2.1.length +
        (vIncLists v).2.2.2.1.length + (vIncLists v).2.2.2.2.length).sum := by
    dsimp only [vertBodyL]; rw [List.length_flatMap]
    congr 1; ext v; simp only [List.length_append]
  have hBodyEq : s1StaticBody S E basePtr =
      pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL ++ recAddrL ++
        supIncL ++ demIncL ++ refEndL ++ payFinL ++ payGrdL ++ padOrdL ++ vertHdrL ++ vertBodyL :=
    rfl
  have hBodyLen : (s1StaticBody S E basePtr).length =
      nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV + nE + 2 * (2 * nE) + 2 * (2 * nI) + 10 * nV + vertBodyL.length := by
    rw [hBodyEq]; simp only [List.length_append, hl_pI, hl_qM, hl_pA, hl_pB, hl_dV, hl_rT,
      hl_rA, hl_sI, hl_dI, hl_rE, hl_pF, hl_pG, hl_pO, hl_vH]
  have hTotLen : (s1StaticWords S E libOff basePtr).length = s1HdrSize +
      (s1StaticBody S E basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]
  obtain ⟨qrT, qrA, qsI, qdI, qrE, qpF, qpG, qpO, qvH, qlPF, qlPG, qlPO⟩ := s1MemOK_hdr_ptrs hS1
  have hp_rT : recTagP = basePtr + s1HdrSize + (nI + nE + nE + nE + gIs.length * nI) := by
    exact qrT.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_rA : recAddrP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length) :=
    qrA.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_sI : supIncP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity) :=
    qsI.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_dI : demIncP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE)) :=
    qdI.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_rE : refEndP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI)) :=
    qrE.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_pF : payFinP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV) :=
    qpF.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_pG : payGrdP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV + nE) :=
    qpG.trans (by rw [hlPF]; simp only [Nat.add_assoc]; rfl)
  have hp_pO : padOrdP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV + nE + 2 * (2 * nE)) :=
    qpO.trans (by rw [hlPF, hlPG]; simp only [Nat.add_assoc]; rfl)
  have hp_vH : vertHdrP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV + nE + 2 * (2 * nE) + 2 * (2 * nI)) :=
    qvH.trans (by rw [hlPF, hlPG, hlPO]; simp only [Nat.add_assoc]; rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    let pref := pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL ++ recAddrL ++ supIncL ++
      demIncL
    have hpre : pref.length = nI + nE + nE + nE + gIs.length * nI + nV * gIs.length +
        3 * arity + 2 * (nV * nE) + 2 * (nV * nI) := by
      simp only [pref, List.length_append, hl_pI, hl_qM, hl_pA, hl_pB, hl_dV, hl_rT, hl_rA,
        hl_sI, hl_dI]
    have hsp : s1StaticBody S E basePtr = pref ++ (refEndL ++ (payFinL ++ payGrdL ++ padOrdL ++
        vertHdrL ++ vertBodyL)) := by
      rw [hBodyEq]; simp only [pref, List.append_assoc]
    have hstep : ∀ d (hd : d < 2), wm (refEndP + 2 * v.val + d) =
        [(eE (S1Inst.refEnd N (eV.symm v)).1 : ℕ),
         (S1Inst.refEnd N (eV.symm v)).2.toNat][d]'(by omega) := by
      intro d hd
      have hsum : ((List.finRange v.val).map fun j =>
          (let ep := S1Inst.refEnd N (eV.symm ⟨j.val, lt_trans j.isLt v.isLt⟩);
           [(eE ep.1 : ℕ), ep.2.toNat]).length).sum = 2 * v.val := by
        simp [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
      have hf := list_flatMap_split_nat nV
        (fun v' => let ep := S1Inst.refEnd N (eV.symm v'); [(eE ep.1 : ℕ), ep.2.toNat])
        v d (2 * v.val) (by simp; omega) hsum
      rw [add_assoc, s1Body_slice_eq hS1 hsp (by rw [hp_rE, hpre]) hf.1]
      exact hf.2
    exact ⟨hstep 0 (by decide), hstep 1 (by decide)⟩
  · intro k
    let pref := pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL ++ recAddrL ++ supIncL ++
      demIncL ++ refEndL
    have hpre : pref.length = nI + nE + nE + nE + gIs.length * nI + nV * gIs.length +
        3 * arity + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV := by
      simp only [pref, List.length_append, hl_pI, hl_qM, hl_pA, hl_pB, hl_dV, hl_rT, hl_rA,
        hl_sI, hl_dI, hl_rE]
    have hsp : s1StaticBody S E basePtr = pref ++ (payFinL ++ (payGrdL ++ padOrdL ++ vertHdrL ++
        vertBodyL)) := by
      rw [hBodyEq]; simp only [pref, List.append_assoc]
    rw [s1Body_slice_eq hS1 hsp (by rw [hp_pF, hpre]) (by rw [hl_pF]; exact k.isLt)]
    dsimp only [payFinL]; rw [List.getElem_map]
  · intro k
    let pref := pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL ++ recAddrL ++ supIncL ++
      demIncL ++ refEndL ++ payFinL
    have hpre : pref.length = nI + nE + nE + nE + gIs.length * nI + nV * gIs.length +
        3 * arity + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + nE := by
      simp only [pref, List.length_append, hl_pI, hl_qM, hl_pA, hl_pB, hl_dV, hl_rT, hl_rA,
        hl_sI, hl_dI, hl_rE, hl_pF]
    have hsp : s1StaticBody S E basePtr = pref ++ (payGrdL ++ (padOrdL ++ vertHdrL ++
        vertBodyL)) := by
      rw [hBodyEq]; simp only [pref, List.append_assoc]
    have hstep : ∀ d (hd : d < 2), wm (payGrdP + 2 * k.val + d) =
        [(eE (payGrdOrd[k.val]'(by rw [hlPG]; exact k.isLt)).1 : ℕ),
         (payGrdOrd[k.val]'(by rw [hlPG]; exact k.isLt)).2.toNat][d]'(by omega) := by
      intro d hd
      have hpay : payGrdL = (List.finRange (2 * nE)).flatMap fun k' =>
          let ep := payGrdOrd[k'.val]'(by rw [hlPG]; exact k'.isLt)
          [(eE ep.1 : ℕ), ep.2.toNat] :=
        list_flatMap_finCast payGrdOrd (2 * nE) hlPG fun ep => [(eE ep.1 : ℕ), ep.2.toNat]
      have hsum : ((List.finRange k.val).map fun j =>
          (let ep := payGrdOrd[j.val]'(by rw [hlPG]; exact lt_trans j.isLt k.isLt)
           [(eE ep.1 : ℕ), ep.2.toNat]).length).sum = 2 * k.val := by
        simp [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
      have hf := list_flatMap_split_nat (2 * nE)
        (fun k' => let ep := payGrdOrd[k'.val]'(by rw [hlPG]; exact k'.isLt)
          [(eE ep.1 : ℕ), ep.2.toNat]) k d (2 * k.val) (by simp; omega) hsum
      rw [add_assoc, s1Body_slice_eq hS1 hsp (by rw [hp_pG, hpre]) (by rw [hpay]; exact hf.1)]
      exact (emit_getElem_of_eq hpay _).trans hf.2
    exact ⟨hstep 0 (by decide), hstep 1 (by decide)⟩
  · intro k
    let pref := pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL ++ recAddrL ++ supIncL ++
      demIncL ++ refEndL ++ payFinL ++ payGrdL
    have hpre : pref.length = nI + nE + nE + nE + gIs.length * nI + nV * gIs.length +
        3 * arity + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + nE + 2 * (2 * nE) := by
      simp only [pref, List.length_append, hl_pI, hl_qM, hl_pA, hl_pB, hl_dV, hl_rT, hl_rA,
        hl_sI, hl_dI, hl_rE, hl_pF, hl_pG]
    have hsp : s1StaticBody S E basePtr = pref ++ (padOrdL ++ (vertHdrL ++ vertBodyL)) := by
      rw [hBodyEq]; simp only [pref, List.append_assoc]
    have hstep : ∀ d (hd : d < 2), wm (padOrdP + 2 * k.val + d) =
        [(eI (padOrd[k.val]'(by rw [hlPO]; exact k.isLt)).1 : ℕ),
         (padOrd[k.val]'(by rw [hlPO]; exact k.isLt)).2.toNat][d]'(by omega) := by
      intro d hd
      have hpad : padOrdL = (List.finRange (2 * nI)).flatMap fun k' =>
          let ip := padOrd[k'.val]'(by rw [hlPO]; exact k'.isLt)
          [(eI ip.1 : ℕ), ip.2.toNat] :=
        list_flatMap_finCast padOrd (2 * nI) hlPO fun ip => [(eI ip.1 : ℕ), ip.2.toNat]
      have hsum : ((List.finRange k.val).map fun j =>
          (let ip := padOrd[j.val]'(by rw [hlPO]; exact lt_trans j.isLt k.isLt)
           [(eI ip.1 : ℕ), ip.2.toNat]).length).sum = 2 * k.val := by
        simp [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
      have hf := list_flatMap_split_nat (2 * nI)
        (fun k' => let ip := padOrd[k'.val]'(by rw [hlPO]; exact k'.isLt)
          [(eI ip.1 : ℕ), ip.2.toNat]) k d (2 * k.val) (by simp; omega) hsum
      rw [add_assoc, s1Body_slice_eq hS1 hsp (by rw [hp_pO, hpre]) (by rw [hpad]; exact hf.1)]
      exact (emit_getElem_of_eq hpad _).trans hf.2
    exact ⟨hstep 0 (by decide), hstep 1 (by decide)⟩


private lemma s1MemOK_extra_sup {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm) :
    let nE := Fintype.card N.E; let nV := Fintype.card N.V
    let eV := Fintype.equivFin N.V; let eE := eIdx N
    let supIncP := wm (basePtr + s1OffSupIncPtr)
    ∀ (v : Fin nV) (e : Fin nE),
      wm (supIncP + 2 * (v.val * nE + e.val)) =
        (if N.supSrc (eE.symm e) = eV.symm v then 1 else 0) ∧
      wm (supIncP + 2 * (v.val * nE + e.val) + 1) =
        (if N.supDst (eE.symm e) = eV.symm v then 1 else 0) := by
  intro nE nV eV eE supIncP
  let nI := Fintype.card N.I; let eI := iIdx N
  let T := E.T; let P := E.P; let W := P.W
  let gIs := gIList N T.KI; let arity := W.arity nE nI
  let payFinOrd := (Finset.univ : Finset N.E).toList
  let payGrdOrd := (Finset.univ : Finset (N.E × Bool)).toList
  let padOrd := (Finset.univ : Finset (N.I × Bool)).toList
  let recTagP := wm (basePtr + s1OffRecTagPtr)
  let recAddrP := wm (basePtr + s1OffRecAddrPtr)
  let demIncP := wm (basePtr + s1OffDemIncPtr)
  let refEndP := wm (basePtr + s1OffRefEndPtr)
  let payFinP := wm (basePtr + s1OffPayFinPtr)
  let payGrdP := wm (basePtr + s1OffPayGrdPtr)
  let padOrdP := wm (basePtr + s1OffPadOrdPtr)
  let vertHdrP := wm (basePtr + s1OffVertHdrPtr)
  obtain ⟨hlPF, hlPG, hlPO⟩ := s1StaticBody_lengths_and_ptrs S E basePtr
  let pInvL := (List.finRange nI).map fun i => S.pInv (eI.symm i)
  let qMulL := (List.finRange nE).map fun e => S.qMul (eE.symm e)
  let pickAL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).A e
  let pickBL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).B e
  let dVecL := gIs.flatMap fun gI => (List.finRange nI).map fun i => T.d_vec gI (eI.symm i)
  let recTagL := (List.finRange nV).flatMap fun v =>
    gIs.map fun gI => (S1Inst.recKeys T).idxOf (eV.symm v, gI)
  let recAddrL := (List.finRange arity).flatMap fun k =>
    let r := s1RecAddrSpec P k.val; [r.1, r.2.1, r.2.2]
  let supIncL := (List.finRange nV).flatMap fun v =>
    (List.finRange nE).flatMap fun e =>
      [if N.supSrc (eE.symm e) = eV.symm v then 1 else 0,
       if N.supDst (eE.symm e) = eV.symm v then 1 else 0]
  let demIncL := (List.finRange nV).flatMap fun v =>
    (List.finRange nI).flatMap fun i =>
      [if N.demSrc (eI.symm i) = eV.symm v then 1 else 0,
       if N.demDst (eI.symm i) = eV.symm v then 1 else 0]
  let refEndL := (List.finRange nV).flatMap fun v =>
    let ep := S1Inst.refEnd N (eV.symm v); [(eE ep.1 : ℕ), ep.2.toNat]
  let payFinL := payFinOrd.map fun e => (eE e : ℕ)
  let payGrdL := payGrdOrd.flatMap fun ep => [(eE ep.1 : ℕ), ep.2.toNat]
  let padOrdL := padOrd.flatMap fun ip => [(eI ip.1 : ℕ), ip.2.toNat]
  let vIncLists : Fin nV → List ℕ × List ℕ × List ℕ × List ℕ × List ℕ := fun v =>
    let vv := eV.symm v
    let dSrc := (incDemSrc N vv).map fun i => (eI i : ℕ)
    let dDst := (incDemDst N vv).map fun i => (eI i : ℕ)
    let sSrc := (incSupSrc N vv).map fun e => (eE e : ℕ)
    let sDst := (incSupDst N vv).map fun e => (eE e : ℕ)
    let agr := (payGrdOrd.filter fun ep =>
      if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv).flatMap fun ep =>
      [(eE ep.1 : ℕ), ep.2.toNat]
    (dSrc, dDst, sSrc, sDst, agr)
  let vertHdrL := (List.finRange nV).flatMap fun v =>
    let t := vIncLists v
    let b := basePtr + s1HdrSize + nI + nE + nE + nE + gIs.length * nI + nV * gIs.length +
      3 * arity + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + payFinOrd.length +
      2 * payGrdOrd.length + 2 * padOrd.length + 10 * nV +
      ((List.finRange v.val).map fun j =>
        let tj := vIncLists ⟨j.val, lt_trans j.isLt v.isLt⟩
        tj.1.length + tj.2.1.length + tj.2.2.1.length + tj.2.2.2.1.length +
          tj.2.2.2.2.length).sum
    let p1 := b + t.1.length; let p2 := p1 + t.2.1.length
    let p3 := p2 + t.2.2.1.length; let p4 := p3 + t.2.2.2.1.length
    [b, t.1.length, p1, t.2.1.length, p2, t.2.2.1.length, p3, t.2.2.2.1.length,
     p4, t.2.2.2.2.length / 2]
  let vertBodyL := (List.finRange nV).flatMap fun v =>
    let t := vIncLists v
    t.1 ++ t.2.1 ++ t.2.2.1 ++ t.2.2.2.1 ++ t.2.2.2.2
  have hl_pI : pInvL.length = nI := by
    dsimp only [pInvL]; rw [List.length_map, List.length_finRange]
  have hl_qM : qMulL.length = nE := by
    dsimp only [qMulL]; rw [List.length_map, List.length_finRange]
  have hl_pA : pickAL.length = nE := pickAL_len T W.ib
  have hl_pB : pickBL.length = nE := pickBL_len T W.ib
  have hl_dV : dVecL.length = gIs.length * nI := by
    simp [dVecL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hl_rT : recTagL.length = nV * gIs.length := by
    simp [recTagL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hl_rA : recAddrL.length = 3 * arity := by
    simp [recAddrL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_comm]
  have hl_sI : supIncL.length = 2 * (nV * nE) := by
    have h1 : ∀ v : Fin nV, ((List.finRange nE).flatMap fun e =>
        [if N.supSrc (eE.symm e) = eV.symm v then 1 else 0,
         if N.supDst (eE.symm e) = eV.symm v then 1 else 0]).length = 2 * nE := fun v => by
      simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    dsimp only [supIncL]; rw [List.length_flatMap]
    simp only [h1, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]; ring
  have hl_dI : demIncL.length = 2 * (nV * nI) := by
    have h1 : ∀ v : Fin nV, ((List.finRange nI).flatMap fun i =>
        [if N.demSrc (eI.symm i) = eV.symm v then 1 else 0,
         if N.demDst (eI.symm i) = eV.symm v then 1 else 0]).length = 2 * nI := fun v => by
      simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    dsimp only [demIncL]; rw [List.length_flatMap]
    simp only [h1, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]; ring
  have hl_rE : refEndL.length = 2 * nV := by
    simp [refEndL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_comm]
  have hl_pF : payFinL.length = nE := by dsimp only [payFinL]; rw [List.length_map]; exact hlPF
  have hl_pG : payGrdL.length = 2 * (2 * nE) := by
    dsimp only [payGrdL]; rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
    have hpg : payGrdOrd.length = 2 * nE := hlPG; omega
  have hl_pO : padOrdL.length = 2 * (2 * nI) := by
    dsimp only [padOrdL]; rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
    have hpo : padOrd.length = 2 * nI := hlPO; omega
  have hl_vH : vertHdrL.length = 10 * nV := by
    simp [vertHdrL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_comm]
  have hl_vB : vertBodyL.length = ((List.finRange nV).map fun v =>
      (vIncLists v).1.length + (vIncLists v).2.1.length + (vIncLists v).2.2.1.length +
        (vIncLists v).2.2.2.1.length + (vIncLists v).2.2.2.2.length).sum := by
    dsimp only [vertBodyL]; rw [List.length_flatMap]
    congr 1; ext v; simp only [List.length_append]
  have hBodyEq : s1StaticBody S E basePtr =
      pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL ++ recAddrL ++
        supIncL ++ demIncL ++ refEndL ++ payFinL ++ payGrdL ++ padOrdL ++ vertHdrL ++ vertBodyL :=
    rfl
  have hBodyLen : (s1StaticBody S E basePtr).length =
      nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV + nE + 2 * (2 * nE) + 2 * (2 * nI) + 10 * nV + vertBodyL.length := by
    rw [hBodyEq]; simp only [List.length_append, hl_pI, hl_qM, hl_pA, hl_pB, hl_dV, hl_rT,
      hl_rA, hl_sI, hl_dI, hl_rE, hl_pF, hl_pG, hl_pO, hl_vH]
  have hTotLen : (s1StaticWords S E libOff basePtr).length = s1HdrSize +
      (s1StaticBody S E basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]
  obtain ⟨qrT, qrA, qsI, qdI, qrE, qpF, qpG, qpO, qvH, qlPF, qlPG, qlPO⟩ := s1MemOK_hdr_ptrs hS1
  have hp_rT : recTagP = basePtr + s1HdrSize + (nI + nE + nE + nE + gIs.length * nI) := by
    exact qrT.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_rA : recAddrP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length) :=
    qrA.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_sI : supIncP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity) :=
    qsI.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_dI : demIncP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE)) :=
    qdI.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_rE : refEndP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI)) :=
    qrE.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_pF : payFinP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV) :=
    qpF.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_pG : payGrdP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV + nE) :=
    qpG.trans (by rw [hlPF]; simp only [Nat.add_assoc]; rfl)
  have hp_pO : padOrdP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV + nE + 2 * (2 * nE)) :=
    qpO.trans (by rw [hlPF, hlPG]; simp only [Nat.add_assoc]; rfl)
  have hp_vH : vertHdrP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV + nE + 2 * (2 * nE) + 2 * (2 * nI)) :=
    qvH.trans (by rw [hlPF, hlPG, hlPO]; simp only [Nat.add_assoc]; rfl)
  intro v e
  let pref := pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL ++ recAddrL
  have hpre : pref.length =
      nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity := by
    simp only [pref, List.length_append, hl_pI, hl_qM, hl_pA, hl_pB, hl_dV, hl_rT, hl_rA]
  have hsp : s1StaticBody S E basePtr = pref ++ (supIncL ++ (demIncL ++ refEndL ++ payFinL ++
      payGrdL ++ padOrdL ++ vertHdrL ++ vertBodyL)) := by
    rw [hBodyEq]; simp only [pref, List.append_assoc]
  have hstep : ∀ d (hd : d < 2), wm (supIncP + 2 * (v.val * nE + e.val) + d) =
      [if N.supSrc (eE.symm e) = eV.symm v then 1 else 0,
       if N.supDst (eE.symm e) = eV.symm v then 1 else 0][d]'(by omega) := by
    intro d hd
    have hsum1 : ((List.finRange v.val).map fun j =>
        ((List.finRange nE).flatMap fun e' =>
          [if N.supSrc (eE.symm e') = eV.symm ⟨j.val, lt_trans j.isLt v.isLt⟩ then 1 else 0,
           if N.supDst (eE.symm e') = eV.symm ⟨j.val, lt_trans j.isLt v.isLt⟩ then 1 else 0]
          ).length).sum = 2 * (v.val * nE) := by
      simp only [List.length_flatMap, List.map_const', List.length_finRange,
        List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil]; ring
    have hf1 := list_flatMap_split_nat nV
      (fun v' => (List.finRange nE).flatMap fun e' =>
        [if N.supSrc (eE.symm e') = eV.symm v' then 1 else 0,
         if N.supDst (eE.symm e') = eV.symm v' then 1 else 0]) v (2 * e.val + d)
      (2 * (v.val * nE))
      (by simp only [List.length_flatMap, List.map_const', List.length_finRange,
        List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil]; omega) hsum1
    have hsum2 : ((List.finRange e.val).map fun j =>
        ([if N.supSrc (eE.symm ⟨j.val, lt_trans j.isLt e.isLt⟩) = eV.symm v then 1 else 0,
          if N.supDst (eE.symm ⟨j.val, lt_trans j.isLt e.isLt⟩) = eV.symm v then 1 else 0]
          ).length).sum = 2 * e.val := by
      simp [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    have hf2 := list_flatMap_split_nat nE
      (fun e' => [if N.supSrc (eE.symm e') = eV.symm v then 1 else 0,
        if N.supDst (eE.symm e') = eV.symm v then 1 else 0]) e d (2 * e.val)
      (by simp; omega) hsum2
    rw [show supIncP + 2 * (v.val * nE + e.val) + d =
      supIncP + (2 * (v.val * nE) + (2 * e.val + d)) by omega,
      s1Body_slice_eq hS1 hsp (by rw [hp_sI, hpre]) hf1.1]
    exact hf1.2.trans hf2.2
  exact ⟨hstep 0 (by decide), hstep 1 (by decide)⟩

private lemma s1MemOK_extra_dem {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm) :
    let nI := Fintype.card N.I; let nV := Fintype.card N.V
    let eV := Fintype.equivFin N.V; let eI := iIdx N
    let demIncP := wm (basePtr + s1OffDemIncPtr)
    ∀ (v : Fin nV) (i : Fin nI),
      wm (demIncP + 2 * (v.val * nI + i.val)) =
        (if N.demSrc (eI.symm i) = eV.symm v then 1 else 0) ∧
      wm (demIncP + 2 * (v.val * nI + i.val) + 1) =
        (if N.demDst (eI.symm i) = eV.symm v then 1 else 0) := by
  intro nI nV eV eI demIncP
  let nE := Fintype.card N.E; let eE := eIdx N
  let T := E.T; let P := E.P; let W := P.W
  let gIs := gIList N T.KI; let arity := W.arity nE nI
  let payFinOrd := (Finset.univ : Finset N.E).toList
  let payGrdOrd := (Finset.univ : Finset (N.E × Bool)).toList
  let padOrd := (Finset.univ : Finset (N.I × Bool)).toList
  let pInvL := (List.finRange nI).map fun i => S.pInv (eI.symm i)
  let qMulL := (List.finRange nE).map fun e => S.qMul (eE.symm e)
  let pickAL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).A e
  let pickBL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).B e
  let dVecL := gIs.flatMap fun gI => (List.finRange nI).map fun i => T.d_vec gI (eI.symm i)
  let recTagL := (List.finRange nV).flatMap fun v =>
    gIs.map fun gI => (S1Inst.recKeys T).idxOf (eV.symm v, gI)
  let recAddrL := (List.finRange arity).flatMap fun k =>
    let r := s1RecAddrSpec P k.val; [r.1, r.2.1, r.2.2]
  let supIncL := (List.finRange nV).flatMap fun v =>
    (List.finRange nE).flatMap fun e =>
      [if N.supSrc (eE.symm e) = eV.symm v then 1 else 0,
       if N.supDst (eE.symm e) = eV.symm v then 1 else 0]
  let demIncL := (List.finRange nV).flatMap fun v =>
    (List.finRange nI).flatMap fun i =>
      [if N.demSrc (eI.symm i) = eV.symm v then 1 else 0,
       if N.demDst (eI.symm i) = eV.symm v then 1 else 0]
  let refEndL := (List.finRange nV).flatMap fun v =>
    let ep := S1Inst.refEnd N (eV.symm v); [(eE ep.1 : ℕ), ep.2.toNat]
  let payFinL := payFinOrd.map fun e => (eE e : ℕ)
  let payGrdL := payGrdOrd.flatMap fun ep => [(eE ep.1 : ℕ), ep.2.toNat]
  let padOrdL := padOrd.flatMap fun ip => [(eI ip.1 : ℕ), ip.2.toNat]
  let vIncLists : Fin nV → List ℕ × List ℕ × List ℕ × List ℕ × List ℕ := fun v =>
    let vv := eV.symm v
    let dSrc := (incDemSrc N vv).map fun i => (eI i : ℕ)
    let dDst := (incDemDst N vv).map fun i => (eI i : ℕ)
    let sSrc := (incSupSrc N vv).map fun e => (eE e : ℕ)
    let sDst := (incSupDst N vv).map fun e => (eE e : ℕ)
    let agr := (payGrdOrd.filter fun ep =>
      if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv).flatMap fun ep =>
      [(eE ep.1 : ℕ), ep.2.toNat]
    (dSrc, dDst, sSrc, sDst, agr)
  let vertHdrL := (List.finRange nV).flatMap fun v =>
    let t := vIncLists v
    let b := basePtr + s1HdrSize + nI + nE + nE + nE + gIs.length * nI + nV * gIs.length +
      3 * arity + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + payFinOrd.length +
      2 * payGrdOrd.length + 2 * padOrd.length + 10 * nV +
      ((List.finRange v.val).map fun j =>
        let tj := vIncLists ⟨j.val, lt_trans j.isLt v.isLt⟩
        tj.1.length + tj.2.1.length + tj.2.2.1.length + tj.2.2.2.1.length +
          tj.2.2.2.2.length).sum
    let p1 := b + t.1.length; let p2 := p1 + t.2.1.length
    let p3 := p2 + t.2.2.1.length; let p4 := p3 + t.2.2.2.1.length
    [b, t.1.length, p1, t.2.1.length, p2, t.2.2.1.length, p3, t.2.2.2.1.length,
     p4, t.2.2.2.2.length / 2]
  let vertBodyL := (List.finRange nV).flatMap fun v =>
    let t := vIncLists v
    t.1 ++ t.2.1 ++ t.2.2.1 ++ t.2.2.2.1 ++ t.2.2.2.2
  have hl_pI : pInvL.length = nI := by
    dsimp only [pInvL]; rw [List.length_map, List.length_finRange]
  have hl_qM : qMulL.length = nE := by
    dsimp only [qMulL]; rw [List.length_map, List.length_finRange]
  have hl_pA : pickAL.length = nE := pickAL_len T W.ib
  have hl_pB : pickBL.length = nE := pickBL_len T W.ib
  have hl_dV : dVecL.length = gIs.length * nI := by
    simp [dVecL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hl_rT : recTagL.length = nV * gIs.length := by
    simp [recTagL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hl_rA : recAddrL.length = 3 * arity := by
    simp [recAddrL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_comm]
  have hl_sI : supIncL.length = 2 * (nV * nE) := by
    have h1 : ∀ v : Fin nV, ((List.finRange nE).flatMap fun e =>
        [if N.supSrc (eE.symm e) = eV.symm v then 1 else 0,
         if N.supDst (eE.symm e) = eV.symm v then 1 else 0]).length = 2 * nE := fun v => by
      simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    dsimp only [supIncL]; rw [List.length_flatMap]
    simp only [h1, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]; ring
  have hBodyEq : s1StaticBody S E basePtr =
      pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL ++ recAddrL ++
        supIncL ++ demIncL ++ refEndL ++ payFinL ++ payGrdL ++ padOrdL ++ vertHdrL ++ vertBodyL :=
    rfl
  obtain ⟨_, _, _, qdI, _, _, _, _, _, _, _, _⟩ := s1MemOK_hdr_ptrs hS1
  have hp_dI : demIncP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE)) :=
    qdI.trans (by simp only [Nat.add_assoc]; rfl)
  intro v i
  let pref := pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL ++ recAddrL ++ supIncL
  have hpre : pref.length = nI + nE + nE + nE + gIs.length * nI + nV * gIs.length +
      3 * arity + 2 * (nV * nE) := by
    simp only [pref, List.length_append, hl_pI, hl_qM, hl_pA, hl_pB, hl_dV, hl_rT, hl_rA, hl_sI]
  have hsp : s1StaticBody S E basePtr = pref ++ (demIncL ++ (refEndL ++ payFinL ++ payGrdL ++
      padOrdL ++ vertHdrL ++ vertBodyL)) := by
    rw [hBodyEq]; simp only [pref, List.append_assoc]
  have hstep : ∀ d (hd : d < 2), wm (demIncP + 2 * (v.val * nI + i.val) + d) =
      [if N.demSrc (eI.symm i) = eV.symm v then 1 else 0,
       if N.demDst (eI.symm i) = eV.symm v then 1 else 0][d]'(by omega) := by
    intro d hd
    have hsum1 : ((List.finRange v.val).map fun j =>
        ((List.finRange nI).flatMap fun i' =>
          [if N.demSrc (eI.symm i') = eV.symm ⟨j.val, lt_trans j.isLt v.isLt⟩ then 1 else 0,
           if N.demDst (eI.symm i') = eV.symm ⟨j.val, lt_trans j.isLt v.isLt⟩ then 1 else 0]
          ).length).sum = 2 * (v.val * nI) := by
      simp only [List.length_flatMap, List.map_const', List.length_finRange,
        List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil]; ring
    have hf1 := list_flatMap_split_nat nV
      (fun v' => (List.finRange nI).flatMap fun i' =>
        [if N.demSrc (eI.symm i') = eV.symm v' then 1 else 0,
         if N.demDst (eI.symm i') = eV.symm v' then 1 else 0]) v (2 * i.val + d)
      (2 * (v.val * nI))
      (by simp only [List.length_flatMap, List.map_const', List.length_finRange,
        List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil]; omega) hsum1
    have hsum2 : ((List.finRange i.val).map fun j =>
        ([if N.demSrc (eI.symm ⟨j.val, lt_trans j.isLt i.isLt⟩) = eV.symm v then 1 else 0,
          if N.demDst (eI.symm ⟨j.val, lt_trans j.isLt i.isLt⟩) = eV.symm v then 1 else 0]
          ).length).sum = 2 * i.val := by
      simp [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    have hf2 := list_flatMap_split_nat nI
      (fun i' => [if N.demSrc (eI.symm i') = eV.symm v then 1 else 0,
        if N.demDst (eI.symm i') = eV.symm v then 1 else 0]) i d (2 * i.val)
      (by simp; omega) hsum2
    rw [show demIncP + 2 * (v.val * nI + i.val) + d =
      demIncP + (2 * (v.val * nI) + (2 * i.val + d)) by omega,
      s1Body_slice_eq hS1 hsp (by rw [hp_dI, hpre]) hf1.1]
    exact hf1.2.trans hf2.2
  exact ⟨hstep 0 (by decide), hstep 1 (by decide)⟩


private lemma s1MemOK_extra_rec {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm) :
    let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
    let eV := Fintype.equivFin N.V
    let gIs := gIList N E.T.KI; let arity := E.P.W.arity nE nI
    let recTagP := wm (basePtr + s1OffRecTagPtr)
    let recAddrP := wm (basePtr + s1OffRecAddrPtr)
    (∀ (v : Fin nV) (g : Fin gIs.length),
      wm (recTagP + v.val * gIs.length + g.val) =
        (S1Inst.recKeys E.T).idxOf (eV.symm v, gIs[g.val])) ∧
    (∀ k : Fin arity, let r := s1RecAddrSpec E.P k.val
      wm (recAddrP + 3 * k.val) = r.1 ∧ wm (recAddrP + 3 * k.val + 1) = r.2.1 ∧
        wm (recAddrP + 3 * k.val + 2) = r.2.2) := by
  intro nI nE nV eV gIs arity recTagP recAddrP
  let T := E.T; let P := E.P; let W := P.W
  let eE := eIdx N; let eI := iIdx N
  let payFinOrd := (Finset.univ : Finset N.E).toList
  let payGrdOrd := (Finset.univ : Finset (N.E × Bool)).toList
  let padOrd := (Finset.univ : Finset (N.I × Bool)).toList
  let supIncP := wm (basePtr + s1OffSupIncPtr)
  let demIncP := wm (basePtr + s1OffDemIncPtr)
  let refEndP := wm (basePtr + s1OffRefEndPtr)
  let payFinP := wm (basePtr + s1OffPayFinPtr)
  let payGrdP := wm (basePtr + s1OffPayGrdPtr)
  let padOrdP := wm (basePtr + s1OffPadOrdPtr)
  let vertHdrP := wm (basePtr + s1OffVertHdrPtr)
  let pInvL := (List.finRange nI).map fun i => S.pInv (eI.symm i)
  let qMulL := (List.finRange nE).map fun e => S.qMul (eE.symm e)
  let pickAL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).A e
  let pickBL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).B e
  let dVecL := gIs.flatMap fun gI => (List.finRange nI).map fun i => T.d_vec gI (eI.symm i)
  let recTagL := (List.finRange nV).flatMap fun v =>
    gIs.map fun gI => (S1Inst.recKeys T).idxOf (eV.symm v, gI)
  let recAddrL := (List.finRange arity).flatMap fun k =>
    let r := s1RecAddrSpec P k.val; [r.1, r.2.1, r.2.2]
  let supIncL := (List.finRange nV).flatMap fun v =>
    (List.finRange nE).flatMap fun e =>
      [if N.supSrc (eE.symm e) = eV.symm v then 1 else 0,
       if N.supDst (eE.symm e) = eV.symm v then 1 else 0]
  let demIncL := (List.finRange nV).flatMap fun v =>
    (List.finRange nI).flatMap fun i =>
      [if N.demSrc (eI.symm i) = eV.symm v then 1 else 0,
       if N.demDst (eI.symm i) = eV.symm v then 1 else 0]
  let refEndL := (List.finRange nV).flatMap fun v =>
    let ep := S1Inst.refEnd N (eV.symm v); [(eE ep.1 : ℕ), ep.2.toNat]
  let payFinL := payFinOrd.map fun e => (eE e : ℕ)
  let payGrdL := payGrdOrd.flatMap fun ep => [(eE ep.1 : ℕ), ep.2.toNat]
  let padOrdL := padOrd.flatMap fun ip => [(eI ip.1 : ℕ), ip.2.toNat]
  let vIncLists : Fin nV → List ℕ × List ℕ × List ℕ × List ℕ × List ℕ := fun v =>
    let vv := eV.symm v
    let dSrc := (incDemSrc N vv).map fun i => (eI i : ℕ)
    let dDst := (incDemDst N vv).map fun i => (eI i : ℕ)
    let sSrc := (incSupSrc N vv).map fun e => (eE e : ℕ)
    let sDst := (incSupDst N vv).map fun e => (eE e : ℕ)
    let agr := (payGrdOrd.filter fun ep =>
      if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv).flatMap fun ep =>
      [(eE ep.1 : ℕ), ep.2.toNat]
    (dSrc, dDst, sSrc, sDst, agr)
  let vertHdrL := (List.finRange nV).flatMap fun v =>
    let t := vIncLists v
    let b := basePtr + s1HdrSize + nI + nE + nE + nE + gIs.length * nI + nV * gIs.length +
      3 * arity + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + payFinOrd.length +
      2 * payGrdOrd.length + 2 * padOrd.length + 10 * nV +
      ((List.finRange v.val).map fun j =>
        let tj := vIncLists ⟨j.val, lt_trans j.isLt v.isLt⟩
        tj.1.length + tj.2.1.length + tj.2.2.1.length + tj.2.2.2.1.length +
          tj.2.2.2.2.length).sum
    let p1 := b + t.1.length; let p2 := p1 + t.2.1.length
    let p3 := p2 + t.2.2.1.length; let p4 := p3 + t.2.2.2.1.length
    [b, t.1.length, p1, t.2.1.length, p2, t.2.2.1.length, p3, t.2.2.2.1.length,
     p4, t.2.2.2.2.length / 2]
  let vertBodyL := (List.finRange nV).flatMap fun v =>
    let t := vIncLists v
    t.1 ++ t.2.1 ++ t.2.2.1 ++ t.2.2.2.1 ++ t.2.2.2.2
  have hl_pI : pInvL.length = nI := by
    dsimp only [pInvL]; rw [List.length_map, List.length_finRange]
  have hl_qM : qMulL.length = nE := by
    dsimp only [qMulL]; rw [List.length_map, List.length_finRange]
  have hl_pA : pickAL.length = nE := pickAL_len T W.ib
  have hl_pB : pickBL.length = nE := pickBL_len T W.ib
  have hl_dV : dVecL.length = gIs.length * nI := by
    simp [dVecL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hl_rT : recTagL.length = nV * gIs.length := by
    simp [recTagL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hBodyEq : s1StaticBody S E basePtr =
      pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL ++ recAddrL ++
        supIncL ++ demIncL ++ refEndL ++ payFinL ++ payGrdL ++ padOrdL ++ vertHdrL ++ vertBodyL :=
    rfl
  obtain ⟨qrT, qrA, _, _, _, _, _, _, _, _, _, _⟩ := s1MemOK_hdr_ptrs hS1
  have hp_rT : recTagP = basePtr + s1HdrSize + (nI + nE + nE + nE + gIs.length * nI) := by
    exact qrT.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_rA : recAddrP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length) :=
    qrA.trans (by simp only [Nat.add_assoc]; rfl)
  refine ⟨?_, ?_⟩
  · intro v g
    let pref := pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL
    have hpre : pref.length = nI + nE + nE + nE + gIs.length * nI := by
      simp only [pref, List.length_append, hl_pI, hl_qM, hl_pA, hl_pB, hl_dV]
    have hsp : s1StaticBody S E basePtr = pref ++ (recTagL ++ (recAddrL ++ supIncL ++ demIncL ++
        refEndL ++ payFinL ++ payGrdL ++ padOrdL ++ vertHdrL ++ vertBodyL)) := by
      rw [hBodyEq]; simp only [pref, List.append_assoc]
    have hsum : ((List.finRange v.val).map fun j =>
        (gIs.map fun gI => (S1Inst.recKeys T).idxOf
          (eV.symm ⟨j.val, lt_trans j.isLt v.isLt⟩, gI)).length).sum = v.val * gIs.length := by
      simp [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    have hflat := list_flatMap_split_nat nV
      (fun v' => gIs.map fun gI => (S1Inst.recKeys T).idxOf (eV.symm v', gI))
      v g.val (v.val * gIs.length) (by simp [g.isLt]) hsum
    rw [add_assoc, s1Body_slice_eq hS1 hsp (by rw [hp_rT, hpre]) hflat.1]
    exact hflat.2.trans (by simp [T])
  · intro k
    let pref := pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL
    have hpre : pref.length = nI + nE + nE + nE + gIs.length * nI + nV * gIs.length := by
      simp only [pref, List.length_append, hl_pI, hl_qM, hl_pA, hl_pB, hl_dV, hl_rT]
    have hsp : s1StaticBody S E basePtr = pref ++ (recAddrL ++ (supIncL ++ demIncL ++ refEndL ++
        payFinL ++ payGrdL ++ padOrdL ++ vertHdrL ++ vertBodyL)) := by
      rw [hBodyEq]; simp only [pref, List.append_assoc]
    have hstep : ∀ d (hd : d < 3), wm (recAddrP + 3 * k.val + d) =
        ([(s1RecAddrSpec P k.val).1, (s1RecAddrSpec P k.val).2.1,
          (s1RecAddrSpec P k.val).2.2])[d]'(by omega) := by
      intro d hd
      have hsum : ((List.finRange k.val).map fun j =>
          (let r := s1RecAddrSpec P j.val; [r.1, r.2.1, r.2.2]).length).sum = 3 * k.val := by
        simp [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
      have hflat := list_flatMap_split_nat arity
        (fun k' => let r := s1RecAddrSpec P k'.val; [r.1, r.2.1, r.2.2]) k d (3 * k.val)
        (by simp; omega) hsum
      rw [add_assoc, s1Body_slice_eq hS1 hsp (by rw [hp_rA, hpre]) hflat.1]
      exact hflat.2
    exact ⟨hstep 0 (by decide), hstep 1 (by decide), hstep 2 (by decide)⟩


private lemma nat_le_chain11 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ) :
    let S := a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11
    a1 + a2 ≤ S ∧ (a1 + a2) + a3 ≤ S ∧ (a1 + a2 + a3) + a4 ≤ S ∧
    (a1 + a2 + a3 + a4) + a5 ≤ S ∧ (a1 + a2 + a3 + a4 + a5) + a6 ≤ S ∧
    (a1 + a2 + a3 + a4 + a5 + a6) + a7 ≤ S ∧ (a1 + a2 + a3 + a4 + a5 + a6 + a7) + a8 ≤ S ∧
    (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) + a9 ≤ S ∧
    (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) + a10 ≤ S := by
  dsimp only; omega

private lemma s1MemOK_vertBody_len (N : WireNetworkSpec) :
    let nV := Fintype.card N.V; let eV := Fintype.equivFin N.V
    let eE := eIdx N; let eI := iIdx N
    let payGrdOrd := (Finset.univ : Finset (N.E × Bool)).toList
    let vIncLists : Fin nV → List ℕ × List ℕ × List ℕ × List ℕ × List ℕ := fun v =>
      let vv := eV.symm v
      let dSrc := (incDemSrc N vv).map fun i => (eI i : ℕ)
      let dDst := (incDemDst N vv).map fun i => (eI i : ℕ)
      let sSrc := (incSupSrc N vv).map fun e => (eE e : ℕ)
      let sDst := (incSupDst N vv).map fun e => (eE e : ℕ)
      let agr := (payGrdOrd.filter fun ep =>
        if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv).flatMap fun ep =>
        [(eE ep.1 : ℕ), ep.2.toNat]
      (dSrc, dDst, sSrc, sDst, agr)
    ((List.finRange nV).flatMap fun v =>
      let t := vIncLists v; t.1 ++ t.2.1 ++ t.2.2.1 ++ t.2.2.2.1 ++ t.2.2.2.2).length =
    ((List.finRange nV).map fun v =>
      let vv := eV.symm v
      (incDemSrc N vv).length + (incDemDst N vv).length + (incSupSrc N vv).length +
        (incSupDst N vv).length + 2 * (payGrdOrd.filter fun ep =>
          if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv).length).sum := by
  intro nV eV eE eI payGrdOrd vIncLists
  rw [List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
  dsimp only [vIncLists]
  simp only [List.length_append, List.length_map, List.length_flatMap, List.length_cons,
    List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm,
    Nat.reduceAdd]

private lemma s1MemOK_extra_totLen {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm) :
    wm (basePtr + s1OffTotLen) = (s1StaticWords S E libOff basePtr).length := by
  let T := E.T; let P := E.P; let W := P.W
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let eV := Fintype.equivFin N.V; let eE := eIdx N; let eI := iIdx N
  let gIs := gIList N T.KI; let arity := W.arity nE nI
  let payFinOrd := (Finset.univ : Finset N.E).toList
  let payGrdOrd := (Finset.univ : Finset (N.E × Bool)).toList
  let padOrd := (Finset.univ : Finset (N.I × Bool)).toList
  obtain ⟨hlPF, hlPG, hlPO⟩ := s1StaticBody_lengths_and_ptrs S E basePtr
  let pInvL := (List.finRange nI).map fun i => S.pInv (eI.symm i)
  let qMulL := (List.finRange nE).map fun e => S.qMul (eE.symm e)
  let pickAL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).A e
  let pickBL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).B e
  let dVecL := gIs.flatMap fun gI => (List.finRange nI).map fun i => T.d_vec gI (eI.symm i)
  let recTagL := (List.finRange nV).flatMap fun v =>
    gIs.map fun gI => (S1Inst.recKeys T).idxOf (eV.symm v, gI)
  let recAddrL := (List.finRange arity).flatMap fun k =>
    let r := s1RecAddrSpec P k.val; [r.1, r.2.1, r.2.2]
  let supIncL := (List.finRange nV).flatMap fun v =>
    (List.finRange nE).flatMap fun e =>
      [if N.supSrc (eE.symm e) = eV.symm v then 1 else 0,
       if N.supDst (eE.symm e) = eV.symm v then 1 else 0]
  let demIncL := (List.finRange nV).flatMap fun v =>
    (List.finRange nI).flatMap fun i =>
      [if N.demSrc (eI.symm i) = eV.symm v then 1 else 0,
       if N.demDst (eI.symm i) = eV.symm v then 1 else 0]
  let refEndL := (List.finRange nV).flatMap fun v =>
    let ep := S1Inst.refEnd N (eV.symm v); [(eE ep.1 : ℕ), ep.2.toNat]
  let payFinL := payFinOrd.map fun e => (eE e : ℕ)
  let payGrdL := payGrdOrd.flatMap fun ep => [(eE ep.1 : ℕ), ep.2.toNat]
  let padOrdL := padOrd.flatMap fun ip => [(eI ip.1 : ℕ), ip.2.toNat]
  let vIncLists : Fin nV → List ℕ × List ℕ × List ℕ × List ℕ × List ℕ := fun v =>
    let vv := eV.symm v
    let dSrc := (incDemSrc N vv).map fun i => (eI i : ℕ)
    let dDst := (incDemDst N vv).map fun i => (eI i : ℕ)
    let sSrc := (incSupSrc N vv).map fun e => (eE e : ℕ)
    let sDst := (incSupDst N vv).map fun e => (eE e : ℕ)
    let agr := (payGrdOrd.filter fun ep =>
      if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv).flatMap fun ep =>
      [(eE ep.1 : ℕ), ep.2.toNat]
    (dSrc, dDst, sSrc, sDst, agr)
  let vertHdrL := (List.finRange nV).flatMap fun v =>
    let t := vIncLists v
    let b := basePtr + s1HdrSize + nI + nE + nE + nE + gIs.length * nI + nV * gIs.length +
      3 * arity + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + payFinOrd.length +
      2 * payGrdOrd.length + 2 * padOrd.length + 10 * nV +
      ((List.finRange v.val).map fun j =>
        let tj := vIncLists ⟨j.val, lt_trans j.isLt v.isLt⟩
        tj.1.length + tj.2.1.length + tj.2.2.1.length + tj.2.2.2.1.length +
          tj.2.2.2.2.length).sum
    let p1 := b + t.1.length; let p2 := p1 + t.2.1.length
    let p3 := p2 + t.2.2.1.length; let p4 := p3 + t.2.2.2.1.length
    [b, t.1.length, p1, t.2.1.length, p2, t.2.2.1.length, p3, t.2.2.2.1.length,
     p4, t.2.2.2.2.length / 2]
  let vertBodyL := (List.finRange nV).flatMap fun v =>
    let t := vIncLists v
    t.1 ++ t.2.1 ++ t.2.2.1 ++ t.2.2.2.1 ++ t.2.2.2.2
  have hl_pI : pInvL.length = nI := by
    dsimp only [pInvL]; rw [List.length_map, List.length_finRange]
  have hl_qM : qMulL.length = nE := by
    dsimp only [qMulL]; rw [List.length_map, List.length_finRange]
  have hl_pA : pickAL.length = nE := pickAL_len T W.ib
  have hl_pB : pickBL.length = nE := pickBL_len T W.ib
  have hl_dV : dVecL.length = gIs.length * nI := by
    simp [dVecL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hl_rT : recTagL.length = nV * gIs.length := by
    simp [recTagL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hl_rA : recAddrL.length = 3 * arity := by
    simp [recAddrL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_comm]
  have hl_sI : supIncL.length = 2 * (nV * nE) := by
    have h1 : ∀ v : Fin nV, ((List.finRange nE).flatMap fun e =>
        [if N.supSrc (eE.symm e) = eV.symm v then 1 else 0,
         if N.supDst (eE.symm e) = eV.symm v then 1 else 0]).length = 2 * nE := fun v => by
      simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    dsimp only [supIncL]; rw [List.length_flatMap]
    simp only [h1, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]; ring
  have hl_dI : demIncL.length = 2 * (nV * nI) := by
    have h1 : ∀ v : Fin nV, ((List.finRange nI).flatMap fun i =>
        [if N.demSrc (eI.symm i) = eV.symm v then 1 else 0,
         if N.demDst (eI.symm i) = eV.symm v then 1 else 0]).length = 2 * nI := fun v => by
      simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    dsimp only [demIncL]; rw [List.length_flatMap]
    simp only [h1, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]; ring
  have hl_rE : refEndL.length = 2 * nV := by
    simp [refEndL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_comm]
  have hl_pF : payFinL.length = nE := by dsimp only [payFinL]; rw [List.length_map]; exact hlPF
  have hl_pG : payGrdL.length = 2 * (2 * nE) := by
    dsimp only [payGrdL]; rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
    have hpg : payGrdOrd.length = 2 * nE := hlPG; omega
  have hl_pO : padOrdL.length = 2 * (2 * nI) := by
    dsimp only [padOrdL]; rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
    have hpo : padOrd.length = 2 * nI := hlPO; omega
  have hl_vH : vertHdrL.length = 10 * nV := by
    simp [vertHdrL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_comm]
  have hBodyEq : s1StaticBody S E basePtr =
      pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL ++ recAddrL ++
        supIncL ++ demIncL ++ refEndL ++ payFinL ++ payGrdL ++ padOrdL ++ vertHdrL ++ vertBodyL :=
    rfl
  have hBodyLen : (s1StaticBody S E basePtr).length =
      nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV + nE + 2 * (2 * nE) + 2 * (2 * nI) + 10 * nV + vertBodyL.length := by
    rw [hBodyEq]; simp only [List.length_append, hl_pI, hl_qM, hl_pA, hl_pB, hl_dV, hl_rT,
      hl_rA, hl_sI, hl_dI, hl_rE, hl_pF, hl_pG, hl_pO, hl_vH]
  have hTotLen : (s1StaticWords S E libOff basePtr).length = s1HdrSize +
      (s1StaticBody S E basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]
  rw [s1MemOK_hdr_totLen hS1, hTotLen, hBodyLen]
  rw [s1MemOK_vertBody_len N, hlPF, hlPG, hlPO]
  dsimp only [nI, nE, nV, gIs, arity, T, P, W]; omega

lemma s1MemOK_extra {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm) :
    let T := E.T; let P := E.P; let W := P.W
    let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
    let eV := Fintype.equivFin N.V; let eE := eIdx N; let eI := iIdx N
    let gIs := gIList N T.KI; let arity := W.arity nE nI
    let payFinOrd := (Finset.univ : Finset N.E).toList
    let payGrdOrd := (Finset.univ : Finset (N.E × Bool)).toList
    let padOrd := (Finset.univ : Finset (N.I × Bool)).toList
    let recTagP := wm (basePtr + s1OffRecTagPtr)
    let recAddrP := wm (basePtr + s1OffRecAddrPtr)
    let supIncP := wm (basePtr + s1OffSupIncPtr)
    let demIncP := wm (basePtr + s1OffDemIncPtr)
    let refEndP := wm (basePtr + s1OffRefEndPtr)
    let payFinP := wm (basePtr + s1OffPayFinPtr)
    let payGrdP := wm (basePtr + s1OffPayGrdPtr)
    let padOrdP := wm (basePtr + s1OffPadOrdPtr)
    let vertHdrP := wm (basePtr + s1OffVertHdrPtr)
    wm (basePtr + s1OffPayFinLen) = nE ∧
    wm (basePtr + s1OffPayGrdLen) = 2 * nE ∧
    wm (basePtr + s1OffPadOrdLen) = 2 * nI ∧
    wm (basePtr + s1OffTotLen) = (s1StaticWords S E libOff basePtr).length ∧
    basePtr ≤ recTagP ∧
      recTagP + nV * gIs.length ≤ basePtr + (s1StaticWords S E libOff basePtr).length ∧
    basePtr ≤ recAddrP ∧ recAddrP + 3 * arity ≤ basePtr + (s1StaticWords S E libOff basePtr).length
      ∧
    basePtr ≤ supIncP ∧
      supIncP + 2 * (nV * nE) ≤ basePtr + (s1StaticWords S E libOff basePtr).length ∧
    basePtr ≤ demIncP ∧
      demIncP + 2 * (nV * nI) ≤ basePtr + (s1StaticWords S E libOff basePtr).length ∧
    basePtr ≤ refEndP ∧ refEndP + 2 * nV ≤ basePtr + (s1StaticWords S E libOff basePtr).length ∧
    basePtr ≤ payFinP ∧ payFinP + nE ≤ basePtr + (s1StaticWords S E libOff basePtr).length ∧
    basePtr ≤ payGrdP ∧
      payGrdP + 2 * (2 * nE) ≤ basePtr + (s1StaticWords S E libOff basePtr).length ∧
    basePtr ≤ padOrdP ∧
      padOrdP + 2 * (2 * nI) ≤ basePtr + (s1StaticWords S E libOff basePtr).length ∧
    basePtr ≤ vertHdrP ∧ vertHdrP + 10 * nV ≤ basePtr + (s1StaticWords S E libOff basePtr).length ∧
    (∀ (v : Fin nV) (g : Fin gIs.length),
      wm (recTagP + v.val * gIs.length + g.val) =
        (S1Inst.recKeys T).idxOf (eV.symm v, gIs[g.val])) ∧
    (∀ k : Fin arity, let r := s1RecAddrSpec P k.val
      wm (recAddrP + 3 * k.val) = r.1 ∧ wm (recAddrP + 3 * k.val + 1) = r.2.1 ∧
      wm (recAddrP + 3 * k.val + 2) = r.2.2) ∧
    (∀ (v : Fin nV) (e : Fin nE),
      wm (supIncP + 2 * (v.val * nE + e.val)) =
        (if N.supSrc (eE.symm e) = eV.symm v then 1 else 0) ∧
      wm (supIncP + 2 * (v.val * nE + e.val) + 1) =
        (if N.supDst (eE.symm e) = eV.symm v then 1 else 0)) ∧
    (∀ (v : Fin nV) (i : Fin nI),
      wm (demIncP + 2 * (v.val * nI + i.val)) =
        (if N.demSrc (eI.symm i) = eV.symm v then 1 else 0) ∧
      wm (demIncP + 2 * (v.val * nI + i.val) + 1) =
        (if N.demDst (eI.symm i) = eV.symm v then 1 else 0)) ∧
    (∀ v : Fin nV, let ep := S1Inst.refEnd N (eV.symm v)
      wm (refEndP + 2 * v.val) = (eE ep.1 : ℕ) ∧ wm (refEndP + 2 * v.val + 1) = ep.2.toNat) ∧
    (∀ k : Fin nE,
      wm (payFinP + k.val) = (eE (payFinOrd[k.val]'(by
        rw [(s1StaticBody_lengths_and_ptrs S E basePtr).1]; exact k.isLt)) : ℕ)) ∧
    (∀ k : Fin (2 * nE), let ep := payGrdOrd[k.val]'(by
        rw [(s1StaticBody_lengths_and_ptrs S E basePtr).2.1]; exact k.isLt)
      wm (payGrdP + 2 * k.val) = (eE ep.1 : ℕ) ∧ wm (payGrdP + 2 * k.val + 1) = ep.2.toNat) ∧
    (∀ k : Fin (2 * nI), let ip := padOrd[k.val]'(by
        rw [(s1StaticBody_lengths_and_ptrs S E basePtr).2.2]; exact k.isLt)
      wm (padOrdP + 2 * k.val) = (eI ip.1 : ℕ) ∧ wm (padOrdP + 2 * k.val + 1) = ip.2.toNat) := by
  intro T P W nI nE nV eV eE eI gIs arity payFinOrd payGrdOrd padOrd
    recTagP recAddrP supIncP demIncP refEndP payFinP payGrdP padOrdP vertHdrP
  obtain ⟨hlPF, hlPG, hlPO⟩ := s1StaticBody_lengths_and_ptrs S E basePtr
  let pInvL := (List.finRange nI).map fun i => S.pInv (eI.symm i)
  let qMulL := (List.finRange nE).map fun e => S.qMul (eE.symm e)
  let pickAL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).A e
  let pickBL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).B e
  let dVecL := gIs.flatMap fun gI => (List.finRange nI).map fun i => T.d_vec gI (eI.symm i)
  let recTagL := (List.finRange nV).flatMap fun v =>
    gIs.map fun gI => (S1Inst.recKeys T).idxOf (eV.symm v, gI)
  let recAddrL := (List.finRange arity).flatMap fun k =>
    let r := s1RecAddrSpec P k.val; [r.1, r.2.1, r.2.2]
  let supIncL := (List.finRange nV).flatMap fun v =>
    (List.finRange nE).flatMap fun e =>
      [if N.supSrc (eE.symm e) = eV.symm v then 1 else 0,
       if N.supDst (eE.symm e) = eV.symm v then 1 else 0]
  let demIncL := (List.finRange nV).flatMap fun v =>
    (List.finRange nI).flatMap fun i =>
      [if N.demSrc (eI.symm i) = eV.symm v then 1 else 0,
       if N.demDst (eI.symm i) = eV.symm v then 1 else 0]
  let refEndL := (List.finRange nV).flatMap fun v =>
    let ep := S1Inst.refEnd N (eV.symm v); [(eE ep.1 : ℕ), ep.2.toNat]
  let payFinL := payFinOrd.map fun e => (eE e : ℕ)
  let payGrdL := payGrdOrd.flatMap fun ep => [(eE ep.1 : ℕ), ep.2.toNat]
  let padOrdL := padOrd.flatMap fun ip => [(eI ip.1 : ℕ), ip.2.toNat]
  let vIncLists : Fin nV → List ℕ × List ℕ × List ℕ × List ℕ × List ℕ := fun v =>
    let vv := eV.symm v
    let dSrc := (incDemSrc N vv).map fun i => (eI i : ℕ)
    let dDst := (incDemDst N vv).map fun i => (eI i : ℕ)
    let sSrc := (incSupSrc N vv).map fun e => (eE e : ℕ)
    let sDst := (incSupDst N vv).map fun e => (eE e : ℕ)
    let agr := (payGrdOrd.filter fun ep =>
      if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv).flatMap fun ep =>
      [(eE ep.1 : ℕ), ep.2.toNat]
    (dSrc, dDst, sSrc, sDst, agr)
  let vertHdrL := (List.finRange nV).flatMap fun v =>
    let t := vIncLists v
    let b := basePtr + s1HdrSize + nI + nE + nE + nE + gIs.length * nI + nV * gIs.length +
      3 * arity + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + payFinOrd.length +
      2 * payGrdOrd.length + 2 * padOrd.length + 10 * nV +
      ((List.finRange v.val).map fun j =>
        let tj := vIncLists ⟨j.val, lt_trans j.isLt v.isLt⟩
        tj.1.length + tj.2.1.length + tj.2.2.1.length + tj.2.2.2.1.length +
          tj.2.2.2.2.length).sum
    let p1 := b + t.1.length; let p2 := p1 + t.2.1.length
    let p3 := p2 + t.2.2.1.length; let p4 := p3 + t.2.2.2.1.length
    [b, t.1.length, p1, t.2.1.length, p2, t.2.2.1.length, p3, t.2.2.2.1.length,
     p4, t.2.2.2.2.length / 2]
  let vertBodyL := (List.finRange nV).flatMap fun v =>
    let t := vIncLists v
    t.1 ++ t.2.1 ++ t.2.2.1 ++ t.2.2.2.1 ++ t.2.2.2.2
  have hl_pI : pInvL.length = nI := by
    dsimp only [pInvL]; rw [List.length_map, List.length_finRange]
  have hl_qM : qMulL.length = nE := by
    dsimp only [qMulL]; rw [List.length_map, List.length_finRange]
  have hl_pA : pickAL.length = nE := pickAL_len T W.ib
  have hl_pB : pickBL.length = nE := pickBL_len T W.ib
  have hl_dV : dVecL.length = gIs.length * nI := by
    simp [dVecL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hl_rT : recTagL.length = nV * gIs.length := by
    simp [recTagL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hl_rA : recAddrL.length = 3 * arity := by
    simp [recAddrL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_comm]
  have hl_sI : supIncL.length = 2 * (nV * nE) := by
    have h1 : ∀ v : Fin nV, ((List.finRange nE).flatMap fun e =>
        [if N.supSrc (eE.symm e) = eV.symm v then 1 else 0,
         if N.supDst (eE.symm e) = eV.symm v then 1 else 0]).length = 2 * nE := fun v => by
      simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    dsimp only [supIncL]; rw [List.length_flatMap]
    simp only [h1, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]; ring
  have hl_dI : demIncL.length = 2 * (nV * nI) := by
    have h1 : ∀ v : Fin nV, ((List.finRange nI).flatMap fun i =>
        [if N.demSrc (eI.symm i) = eV.symm v then 1 else 0,
         if N.demDst (eI.symm i) = eV.symm v then 1 else 0]).length = 2 * nI := fun v => by
      simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    dsimp only [demIncL]; rw [List.length_flatMap]
    simp only [h1, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]; ring
  have hl_rE : refEndL.length = 2 * nV := by
    simp [refEndL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_comm]
  have hl_pF : payFinL.length = nE := by dsimp only [payFinL]; rw [List.length_map]; exact hlPF
  have hl_pG : payGrdL.length = 2 * (2 * nE) := by
    dsimp only [payGrdL]; rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
    have hpg : payGrdOrd.length = 2 * nE := hlPG; omega
  have hl_pO : padOrdL.length = 2 * (2 * nI) := by
    dsimp only [padOrdL]; rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
    have hpo : padOrd.length = 2 * nI := hlPO; omega
  have hl_vH : vertHdrL.length = 10 * nV := by
    simp [vertHdrL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_comm]
  have hBodyEq : s1StaticBody S E basePtr =
      pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL ++ recAddrL ++
        supIncL ++ demIncL ++ refEndL ++ payFinL ++ payGrdL ++ padOrdL ++ vertHdrL ++ vertBodyL :=
    rfl
  have hBodyLen : (s1StaticBody S E basePtr).length =
      nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV + nE + 2 * (2 * nE) + 2 * (2 * nI) + 10 * nV + vertBodyL.length := by
    rw [hBodyEq]; simp only [List.length_append, hl_pI, hl_qM, hl_pA, hl_pB, hl_dV, hl_rT,
      hl_rA, hl_sI, hl_dI, hl_rE, hl_pF, hl_pG, hl_pO, hl_vH]
  have hTotLen : (s1StaticWords S E libOff basePtr).length = s1HdrSize +
      (s1StaticBody S E basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]
  obtain ⟨qrT, qrA, qsI, qdI, qrE, qpF, qpG, qpO, qvH, qlPF, qlPG, qlPO⟩ := s1MemOK_hdr_ptrs hS1
  have hp_rT : recTagP = basePtr + s1HdrSize + (nI + nE + nE + nE + gIs.length * nI) := by
    exact qrT.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_rA : recAddrP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length) :=
    qrA.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_sI : supIncP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity) :=
    qsI.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_dI : demIncP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE)) :=
    qdI.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_rE : refEndP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI)) :=
    qrE.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_pF : payFinP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV) :=
    qpF.trans (by simp only [Nat.add_assoc]; rfl)
  have hp_pG : payGrdP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV + nE) :=
    qpG.trans (by rw [hlPF]; simp only [Nat.add_assoc]; rfl)
  have hp_pO : padOrdP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV + nE + 2 * (2 * nE)) :=
    qpO.trans (by rw [hlPF, hlPG]; simp only [Nat.add_assoc]; rfl)
  have hp_vH : vertHdrP = basePtr + s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV + nE + 2 * (2 * nE) + 2 * (2 * nI)) :=
    qvH.trans (by rw [hlPF, hlPG, hlPO]; simp only [Nat.add_assoc]; rfl)
  have hTot : (s1StaticWords S E libOff basePtr).length = s1HdrSize +
      (nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV + nE + 2 * (2 * nE) + 2 * (2 * nI) + 10 * nV +
        vertBodyL.length) := hTotLen.trans (congrArg (s1HdrSize + ·) hBodyLen)
  have hle_b : ∀ x y z, x = basePtr + s1HdrSize + y →
      y + z ≤ nI + nE + nE + nE + gIs.length * nI + nV * gIs.length + 3 * arity + 2 * (nV * nE) +
        2 * (nV * nI) + 2 * nV + nE + 2 * (2 * nE) + 2 * (2 * nI) + 10 * nV +
        vertBodyL.length →
      x + z ≤ basePtr + (s1StaticWords S E libOff basePtr).length := fun x y z hx hy => by
    rw [hx, hTot]; omega
  have hge_b : ∀ x y, x = basePtr + s1HdrSize + y → basePtr ≤ x := fun x y hx => by rw [hx]; omega
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ :=
    nat_le_chain11 (nI + nE + nE + nE + gIs.length * nI) (nV * gIs.length) (3 * arity)
      (2 * (nV * nE)) (2 * (nV * nI)) (2 * nV) nE (2 * (2 * nE)) (2 * (2 * nI))
      (10 * nV) vertBodyL.length
  obtain ⟨hRecT, hRecA⟩ := s1MemOK_extra_rec hS1
  obtain ⟨hRE, hPF, hPG, hPO⟩ := s1MemOK_extra_tail hS1
  have hTotEq := s1MemOK_extra_totLen hS1
  exact ⟨qlPF.trans hlPF, qlPG.trans hlPG, qlPO.trans hlPO, hTotEq,
    hge_b _ _ hp_rT, hle_b _ _ _ hp_rT hb1,
    hge_b _ _ hp_rA, hle_b _ _ _ hp_rA hb2,
    hge_b _ _ hp_sI, hle_b _ _ _ hp_sI hb3,
    hge_b _ _ hp_dI, hle_b _ _ _ hp_dI hb4,
    hge_b _ _ hp_rE, hle_b _ _ _ hp_rE hb5,
    hge_b _ _ hp_pF, hle_b _ _ _ hp_pF hb6,
    hge_b _ _ hp_pG, hle_b _ _ _ hp_pG hb7,
    hge_b _ _ hp_pO, hle_b _ _ _ hp_pO hb8,
    hge_b _ _ hp_vH, hle_b _ _ _ hp_vH hb9,
    hRecT, hRecA, s1MemOK_extra_sup hS1, s1MemOK_extra_dem hS1, hRE, hPF, hPG, hPO⟩

private lemma s1MemOK_vert_agr {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr p4 : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm)
    (agr : List (N.E × Bool)) (pref rest : List ℕ)
    (hsp : s1StaticBody S E basePtr =
      pref ++ ((agr.flatMap fun ep => [(eIdx N ep.1 : ℕ), ep.2.toNat]) ++ rest))
    (hp4_eq : p4 = basePtr + s1HdrSize + pref.length) :
    ∀ k : Fin agr.length,
      wm (p4 + 2 * k.val) = (eIdx N (agr[k.val]'k.isLt).1 : ℕ) ∧
      wm (p4 + 2 * k.val + 1) = (agr[k.val]'k.isLt).2.toNat := by
  intro k
  let eE := eIdx N
  let agrL := agr.flatMap fun ep => [(eE ep.1 : ℕ), ep.2.toNat]
  have hstep : ∀ d (hd : d < 2), wm (p4 + 2 * k.val + d) =
      [(eE (agr[k.val]'k.isLt).1 : ℕ), (agr[k.val]'k.isLt).2.toNat][d]'(by omega) := by
    intro d hd
    have hagrL : agrL = (List.finRange agr.length).flatMap fun k' =>
        [(eE (agr[k'.val]'k'.isLt).1 : ℕ), (agr[k'.val]'k'.isLt).2.toNat] :=
      list_flatMap_finCast agr agr.length rfl fun ep => [(eE ep.1 : ℕ), ep.2.toNat]
    have hsum : ((List.finRange k.val).map fun j =>
        ([(eE (agr[j.val]'(lt_trans j.isLt k.isLt)).1 : ℕ),
          (agr[j.val]'(lt_trans j.isLt k.isLt)).2.toNat]).length).sum = 2 * k.val := by
      simp only [List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul,
        List.length_cons, List.length_nil, mul_comm, Nat.reduceAdd]
    have hf := list_flatMap_split_nat agr.length
      (fun k' => [(eE (agr[k'.val]'k'.isLt).1 : ℕ), (agr[k'.val]'k'.isLt).2.toNat]) k d
      (2 * k.val) (by simp only [List.length_cons, List.length_nil]; omega) hsum
    rw [add_assoc, s1Body_slice_eq hS1 hsp hp4_eq (by change _ < agrL.length; rw [hagrL]; exact
      hf.1)]
    exact (emit_getElem_of_eq hagrL _).trans hf.2
  exact ⟨hstep 0 (by decide), hstep 1 (by decide)⟩

private lemma s1MemOK_vert_tail {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm)
    (v : Fin (Fintype.card N.V)) :
    let eE := eIdx N
    let vv := (Fintype.equivFin N.V).symm v
    let sDst := incSupDst N vv
    let agr := (Finset.univ : Finset (N.E × Bool)).toList.filter fun ep =>
      if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv
    let vhP := wm (basePtr + s1OffVertHdrPtr) + 10 * v.val
    let p3 := wm (vhP + 6); let p4 := wm (vhP + 8)
    (∀ k : Fin sDst.length, wm (p3 + k.val) = (eE sDst[k.val] : ℕ)) ∧
    (∀ k : Fin agr.length,
      wm (p4 + 2 * k.val) = (eE agr[k.val].1 : ℕ) ∧
      wm (p4 + 2 * k.val + 1) = agr[k.val].2.toNat) := by
  intro eE vv sDst agr vhP p3 p4
  let eV := Fintype.equivFin N.V; let eI := iIdx N
  let payGrdOrd := (Finset.univ : Finset (N.E × Bool)).toList
  let p0 := wm (vhP + 0); let l0 := wm (vhP + 1)
  let p1 := wm (vhP + 2); let l1 := wm (vhP + 3)
  let p2 := wm (vhP + 4); let l2 := wm (vhP + 5)
  let l3 := wm (vhP + 7); let l4 := wm (vhP + 9)
  let T := E.T; let P := E.P; let W := P.W
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let gIs := gIList N T.KI; let arity := W.arity nE nI
  let payFinOrd := (Finset.univ : Finset N.E).toList
  let padOrd := (Finset.univ : Finset (N.I × Bool)).toList
  let pInvL := (List.finRange nI).map fun i => S.pInv (eI.symm i)
  let qMulL := (List.finRange nE).map fun e => S.qMul (eE.symm e)
  let pickAL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).A e
  let pickBL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).B e
  let dVecL := gIs.flatMap fun gI => (List.finRange nI).map fun i => T.d_vec gI (eI.symm i)
  let recTagL := (List.finRange nV).flatMap fun v' =>
    gIs.map fun gI => (S1Inst.recKeys T).idxOf (eV.symm v', gI)
  let recAddrL := (List.finRange arity).flatMap fun k =>
    let r := s1RecAddrSpec P k.val; [r.1, r.2.1, r.2.2]
  let supIncL := (List.finRange nV).flatMap fun v' =>
    (List.finRange nE).flatMap fun e =>
      [if N.supSrc (eE.symm e) = eV.symm v' then 1 else 0,
       if N.supDst (eE.symm e) = eV.symm v' then 1 else 0]
  let demIncL := (List.finRange nV).flatMap fun v' =>
    (List.finRange nI).flatMap fun i =>
      [if N.demSrc (eI.symm i) = eV.symm v' then 1 else 0,
       if N.demDst (eI.symm i) = eV.symm v' then 1 else 0]
  let refEndL := (List.finRange nV).flatMap fun v' =>
    let ep := S1Inst.refEnd N (eV.symm v'); [(eE ep.1 : ℕ), ep.2.toNat]
  let payFinL := payFinOrd.map fun e => (eE e : ℕ)
  let payGrdL := payGrdOrd.flatMap fun ep => [(eE ep.1 : ℕ), ep.2.toNat]
  let padOrdL := padOrd.flatMap fun ip => [(eI ip.1 : ℕ), ip.2.toNat]
  let vIncLists : Fin nV → List ℕ × List ℕ × List ℕ × List ℕ × List ℕ := fun v' =>
    let w := eV.symm v'
    let x0 := (incDemSrc N w).map fun i => (eI i : ℕ)
    let x1 := (incDemDst N w).map fun i => (eI i : ℕ)
    let x2 := (incSupSrc N w).map fun e => (eE e : ℕ)
    let x3 := (incSupDst N w).map fun e => (eE e : ℕ)
    let x4 := (payGrdOrd.filter fun ep =>
      if ep.2 then N.supDst ep.1 = w else N.supSrc ep.1 = w).flatMap fun ep =>
      [(eE ep.1 : ℕ), ep.2.toNat]
    (x0, x1, x2, x3, x4)
  let vBase : Fin nV → ℕ := fun v' =>
    basePtr + s1HdrSize + nI + nE + nE + nE + gIs.length * nI + nV * gIs.length +
      3 * arity + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + payFinOrd.length +
      2 * payGrdOrd.length + 2 * padOrd.length + 10 * nV +
      ((List.finRange v'.val).map fun j =>
        let tj := vIncLists ⟨j.val, lt_trans j.isLt v'.isLt⟩
        tj.1.length + tj.2.1.length + tj.2.2.1.length + tj.2.2.2.1.length +
          tj.2.2.2.2.length).sum
  let vRow : Fin nV → List ℕ := fun v' =>
    let t := vIncLists v'; let b := vBase v'
    let q1 := b + t.1.length; let q2 := q1 + t.2.1.length
    let q3 := q2 + t.2.2.1.length; let q4 := q3 + t.2.2.2.1.length
    [b, t.1.length, q1, t.2.1.length, q2, t.2.2.1.length, q3, t.2.2.2.1.length,
     q4, t.2.2.2.2.length / 2]
  let vertHdrL := (List.finRange nV).flatMap vRow
  let vBody : Fin nV → List ℕ := fun v' =>
    let t := vIncLists v'; t.1 ++ t.2.1 ++ t.2.2.1 ++ t.2.2.2.1 ++ t.2.2.2.2
  let vertBodyL := (List.finRange nV).flatMap vBody
  let prefH := pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL ++ recAddrL ++ supIncL ++
    demIncL ++ refEndL ++ payFinL ++ payGrdL ++ padOrdL
  have hpreH : prefH.length = nI + nE + nE + nE + gIs.length * nI + nV * gIs.length +
      3 * arity + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + payFinOrd.length +
      2 * payGrdOrd.length + 2 * padOrd.length := by
    have h1 : ∀ {α} (l : List α) (f : α → List ℕ) (c : ℕ),
        (∀ x, (f x).length = c) → (l.flatMap f).length = c * l.length := fun l f c hc => by
      simp [List.length_flatMap, hc, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    have hsi : supIncL.length = 2 * (nV * nE) := by
      dsimp only [supIncL]
      rw [h1 _ _ (2 * nE) (fun _ => h1 _ _ 2 (fun _ => rfl) |>.trans (by simp)),
        List.length_finRange]; ring
    have hdi : demIncL.length = 2 * (nV * nI) := by
      dsimp only [demIncL]
      rw [h1 _ _ (2 * nI) (fun _ => h1 _ _ 2 (fun _ => rfl) |>.trans (by simp)),
        List.length_finRange]; ring
    have hdvl : dVecL.length = gIs.length * nI := by
      dsimp only [dVecL]
      rw [h1 _ _ nI (fun _ => by rw [List.length_map, List.length_finRange]), mul_comm]
    have hrtl : recTagL.length = nV * gIs.length := by
      dsimp only [recTagL]
      rw [h1 _ _ gIs.length (fun _ => List.length_map _), List.length_finRange, mul_comm]
    have hral : recAddrL.length = 3 * arity := by
      dsimp only [recAddrL]; rw [h1 _ _ 3 (fun _ => rfl), List.length_finRange]
    have hrel : refEndL.length = 2 * nV := by
      dsimp only [refEndL]; rw [h1 _ _ 2 (fun _ => rfl), List.length_finRange]
    have hpgl : payGrdL.length = 2 * payGrdOrd.length := h1 _ _ 2 (fun _ => rfl)
    have hpol : padOrdL.length = 2 * padOrd.length := h1 _ _ 2 (fun _ => rfl)
    dsimp only [prefH]
    simp only [List.length_append, hsi, hdi, hdvl, hrtl, hral, hrel, hpgl, hpol]
    have hpa : pickAL.length = nE := pickAL_len T W.ib
    have hpb : pickBL.length = nE := pickBL_len T W.ib
    rw [hpa, hpb]
    dsimp only [pInvL, qMulL, payFinL]
    simp only [List.length_map, List.length_finRange]
  have hBodyEq : s1StaticBody S E basePtr = prefH ++ vertHdrL ++ vertBodyL := rfl
  have hp_vH : wm (basePtr + s1OffVertHdrPtr) = basePtr + s1HdrSize + prefH.length := by
    rw [(s1MemOK_hdr_ptrs hS1).2.2.2.2.2.2.2.2.1, hpreH]
    simp only [Nat.add_assoc]; rfl
  have hspH : s1StaticBody S E basePtr = prefH ++ (vertHdrL ++ vertBodyL) := by
    rw [hBodyEq, List.append_assoc]
  have hvh_step : ∀ d (hd : d < 10), wm (vhP + d) =
      (vRow v)[d]'(by dsimp only [vRow]; simp; omega) :=
    fun d hd => by
      have hsum : ((List.finRange v.val).map fun j =>
          (vRow ⟨j.val, lt_trans j.isLt v.isLt⟩).length).sum = 10 * v.val := by
        simp only [vRow, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul,
          List.length_cons, List.length_nil, mul_comm]
      have hf := list_flatMap_split_nat nV vRow v d (10 * v.val)
        (by dsimp only [vRow]; simp; omega) hsum
      rw [show vhP + d = wm (basePtr + s1OffVertHdrPtr) + (10 * v.val + d) by omega]
      rw [s1Body_slice_eq hS1 hspH hp_vH hf.1]
      exact hf.2
  have hl_vH : vertHdrL.length = 10 * nV := by
    simp [vertHdrL, vRow, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_comm]
  have hp0_v : p0 = (vRow v)[0]'(by dsimp only [vRow]; simp) := hvh_step 0 (by decide)
  have hl0_v : l0 = (vRow v)[1]'(by dsimp only [vRow]; simp) := hvh_step 1 (by decide)
  have hp1_v : p1 = (vRow v)[2]'(by dsimp only [vRow]; simp) := hvh_step 2 (by decide)
  have hl1_v : l1 = (vRow v)[3]'(by dsimp only [vRow]; simp) := hvh_step 3 (by decide)
  have hp2_v : p2 = (vRow v)[4]'(by dsimp only [vRow]; simp) := hvh_step 4 (by decide)
  have hl2_v : l2 = (vRow v)[5]'(by dsimp only [vRow]; simp) := hvh_step 5 (by decide)
  have hp3_v : p3 = (vRow v)[6]'(by dsimp only [vRow]; simp) := hvh_step 6 (by decide)
  have hl3_v : l3 = (vRow v)[7]'(by dsimp only [vRow]; simp) := hvh_step 7 (by decide)
  have hp4_v : p4 = (vRow v)[8]'(by dsimp only [vRow]; simp) := hvh_step 8 (by decide)
  have hl4_v : l4 = (vRow v)[9]'(by dsimp only [vRow]; simp) := hvh_step 9 (by decide)
  simp only [vRow, List.getElem_cons_succ, List.getElem_cons_zero] at hp0_v hl0_v hp1_v hl1_v hp2_v
  simp only [vRow, List.getElem_cons_succ, List.getElem_cons_zero] at hl2_v hp3_v hl3_v hp4_v hl4_v
  let vbPref := (List.finRange v.val).flatMap fun j => vBody ⟨j.val, lt_trans j.isLt v.isLt⟩
  let vbRest := (List.finRange (nV - (v.val + 1))).flatMap fun r =>
    vBody ⟨v.val + 1 + r.val, by omega⟩
  have hvb_sp : vertBodyL = vbPref ++ vBody v ++ vbRest :=
    list_flatMap_split_prefix nV vBody v
  have hvbPref_len : vbPref.length = ((List.finRange v.val).map fun j =>
      let tj := vIncLists ⟨j.val, lt_trans j.isLt v.isLt⟩
      tj.1.length + tj.2.1.length + tj.2.2.1.length + tj.2.2.2.1.length +
        tj.2.2.2.2.length).sum := by
    dsimp only [vbPref]; rw [List.length_flatMap]; congr 1; ext j
    dsimp only [vBody]; simp only [List.length_append]
  have hp1_e : p1 = p0 + l0 := by rw [hp1_v, hp0_v, hl0_v]
  have hp2_e : p2 = p1 + l1 := by rw [hp2_v, hp1_v, hl1_v]
  have hp3_e : p3 = p2 + l2 := by rw [hp3_v, hp2_v, hl2_v]
  have hp4_e : p4 = p3 + l3 := by rw [hp4_v, hp3_v, hl3_v]
  have hp0_eq : p0 = basePtr + s1HdrSize + (prefH ++ vertHdrL ++ vbPref).length := by
    rw [hp0_v]; dsimp only [vBase]
    rw [List.length_append, List.length_append, hpreH, hl_vH, hvbPref_len]
    simp only [Nat.add_assoc]
  refine ⟨?_, ?_⟩
  · intro k
    let t := vIncLists v
    have hsp : s1StaticBody S E basePtr =
        (prefH ++ vertHdrL ++ vbPref ++ t.1 ++ t.2.1 ++ t.2.2.1) ++
          (t.2.2.2.1 ++ (t.2.2.2.2 ++ vbRest)) := by
      have hspB : s1StaticBody S E basePtr =
          prefH ++ vertHdrL ++ (vbPref ++ vBody v ++ vbRest) := by
        rw [hBodyEq, hvb_sp]
      rw [hspB]; dsimp only [vBody, t]; simp only [List.append_assoc]
    have hp3_eq : p3 = basePtr + s1HdrSize +
        (prefH ++ vertHdrL ++ vbPref ++ t.1 ++ t.2.1 ++ t.2.2.1).length := by
      rw [hp3_e, hp2_e, hp1_e, hp0_eq, hl0_v, hl1_v, hl2_v]; dsimp only [t]
      simp only [List.length_append, Nat.add_assoc]
    rw [s1Body_slice_eq hS1 hsp hp3_eq
      (by dsimp only [t, vIncLists, sDst]; rw [List.length_map]; exact k.isLt)]
    dsimp only [t, vIncLists, sDst]; rw [List.getElem_map]
  · let t := vIncLists v
    have hsp : s1StaticBody S E basePtr =
        (prefH ++ vertHdrL ++ vbPref ++ t.1 ++ t.2.1 ++ t.2.2.1 ++ t.2.2.2.1) ++
          (t.2.2.2.2 ++ vbRest) := by
      rw [hBodyEq, hvb_sp]; dsimp only [vBody, t]; simp only [List.append_assoc]
    have hp4_eq : p4 = basePtr + s1HdrSize +
        (prefH ++ vertHdrL ++ vbPref ++ t.1 ++ t.2.1 ++ t.2.2.1 ++ t.2.2.2.1).length := by
      rw [hp4_e, hp3_e, hp2_e, hp1_e, hp0_eq, hl0_v, hl1_v, hl2_v, hl3_v]; dsimp only [t]
      simp only [List.length_append, Nat.add_assoc]
    exact s1MemOK_vert_agr hS1 agr _ vbRest hsp hp4_eq


lemma s1MemOK_vert {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm)
    (v : Fin (Fintype.card N.V)) :
    let eV := Fintype.equivFin N.V; let eE := eIdx N; let eI := iIdx N
    let vv := eV.symm v
    let payGrdOrd := (Finset.univ : Finset (N.E × Bool)).toList
    let dSrc := incDemSrc N vv; let dDst := incDemDst N vv
    let sSrc := incSupSrc N vv; let sDst := incSupDst N vv
    let agr := payGrdOrd.filter fun ep =>
      if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv
    let vhP := wm (basePtr + s1OffVertHdrPtr) + 10 * v.val
    let p0 := wm vhP; let l0 := wm (vhP + 1)
    let p1 := wm (vhP + 2); let l1 := wm (vhP + 3)
    let p2 := wm (vhP + 4); let l2 := wm (vhP + 5)
    let p3 := wm (vhP + 6); let l3 := wm (vhP + 7)
    let p4 := wm (vhP + 8); let l4 := wm (vhP + 9)
    l0 = dSrc.length ∧ l1 = dDst.length ∧ l2 = sSrc.length ∧ l3 = sDst.length ∧
    l4 = agr.length ∧ p1 = p0 + l0 ∧ p2 = p1 + l1 ∧ p3 = p2 + l2 ∧ p4 = p3 + l3 ∧
    basePtr ≤ p0 ∧ p4 + 2 * l4 ≤ basePtr + (s1StaticWords S E libOff basePtr).length ∧
    (∀ k : Fin dSrc.length, wm (p0 + k.val) = (eI dSrc[k.val] : ℕ)) ∧
    (∀ k : Fin dDst.length, wm (p1 + k.val) = (eI dDst[k.val] : ℕ)) ∧
    (∀ k : Fin sSrc.length, wm (p2 + k.val) = (eE sSrc[k.val] : ℕ)) ∧
    (∀ k : Fin sDst.length, wm (p3 + k.val) = (eE sDst[k.val] : ℕ)) ∧
    (∀ k : Fin agr.length,
      wm (p4 + 2 * k.val) = (eE agr[k.val].1 : ℕ) ∧
      wm (p4 + 2 * k.val + 1) = agr[k.val].2.toNat) := by
  intro eV eE eI vv payGrdOrd dSrc dDst sSrc sDst agr vhP p0 l0 p1 l1 p2 l2 p3 l3 p4 l4
  let T := E.T; let P := E.P; let W := P.W
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let gIs := gIList N T.KI; let arity := W.arity nE nI
  let payFinOrd := (Finset.univ : Finset N.E).toList
  let padOrd := (Finset.univ : Finset (N.I × Bool)).toList
  let pInvL := (List.finRange nI).map fun i => S.pInv (eI.symm i)
  let qMulL := (List.finRange nE).map fun e => S.qMul (eE.symm e)
  let pickAL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).A e
  let pickBL := (List.finRange nE).map fun e => (pickConstsOf T W.ib).B e
  let dVecL := gIs.flatMap fun gI => (List.finRange nI).map fun i => T.d_vec gI (eI.symm i)
  let recTagL := (List.finRange nV).flatMap fun v' =>
    gIs.map fun gI => (S1Inst.recKeys T).idxOf (eV.symm v', gI)
  let recAddrL := (List.finRange arity).flatMap fun k =>
    let r := s1RecAddrSpec P k.val; [r.1, r.2.1, r.2.2]
  let supIncL := (List.finRange nV).flatMap fun v' =>
    (List.finRange nE).flatMap fun e =>
      [if N.supSrc (eE.symm e) = eV.symm v' then 1 else 0,
       if N.supDst (eE.symm e) = eV.symm v' then 1 else 0]
  let demIncL := (List.finRange nV).flatMap fun v' =>
    (List.finRange nI).flatMap fun i =>
      [if N.demSrc (eI.symm i) = eV.symm v' then 1 else 0,
       if N.demDst (eI.symm i) = eV.symm v' then 1 else 0]
  let refEndL := (List.finRange nV).flatMap fun v' =>
    let ep := S1Inst.refEnd N (eV.symm v'); [(eE ep.1 : ℕ), ep.2.toNat]
  let payFinL := payFinOrd.map fun e => (eE e : ℕ)
  let payGrdL := payGrdOrd.flatMap fun ep => [(eE ep.1 : ℕ), ep.2.toNat]
  let padOrdL := padOrd.flatMap fun ip => [(eI ip.1 : ℕ), ip.2.toNat]
  let vIncLists : Fin nV → List ℕ × List ℕ × List ℕ × List ℕ × List ℕ := fun v' =>
    let w := eV.symm v'
    let x0 := (incDemSrc N w).map fun i => (eI i : ℕ)
    let x1 := (incDemDst N w).map fun i => (eI i : ℕ)
    let x2 := (incSupSrc N w).map fun e => (eE e : ℕ)
    let x3 := (incSupDst N w).map fun e => (eE e : ℕ)
    let x4 := (payGrdOrd.filter fun ep =>
      if ep.2 then N.supDst ep.1 = w else N.supSrc ep.1 = w).flatMap fun ep =>
      [(eE ep.1 : ℕ), ep.2.toNat]
    (x0, x1, x2, x3, x4)
  let vBase : Fin nV → ℕ := fun v' =>
    basePtr + s1HdrSize + nI + nE + nE + nE + gIs.length * nI + nV * gIs.length +
      3 * arity + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + payFinOrd.length +
      2 * payGrdOrd.length + 2 * padOrd.length + 10 * nV +
      ((List.finRange v'.val).map fun j =>
        let tj := vIncLists ⟨j.val, lt_trans j.isLt v'.isLt⟩
        tj.1.length + tj.2.1.length + tj.2.2.1.length + tj.2.2.2.1.length +
          tj.2.2.2.2.length).sum
  let vRow : Fin nV → List ℕ := fun v' =>
    let t := vIncLists v'; let b := vBase v'
    let q1 := b + t.1.length; let q2 := q1 + t.2.1.length
    let q3 := q2 + t.2.2.1.length; let q4 := q3 + t.2.2.2.1.length
    [b, t.1.length, q1, t.2.1.length, q2, t.2.2.1.length, q3, t.2.2.2.1.length,
     q4, t.2.2.2.2.length / 2]
  let vertHdrL := (List.finRange nV).flatMap vRow
  let vBody : Fin nV → List ℕ := fun v' =>
    let t := vIncLists v'; t.1 ++ t.2.1 ++ t.2.2.1 ++ t.2.2.2.1 ++ t.2.2.2.2
  let vertBodyL := (List.finRange nV).flatMap vBody
  let prefH := pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL ++ recAddrL ++ supIncL ++
    demIncL ++ refEndL ++ payFinL ++ payGrdL ++ padOrdL
  have hpreH : prefH.length = nI + nE + nE + nE + gIs.length * nI + nV * gIs.length +
      3 * arity + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV + payFinOrd.length +
      2 * payGrdOrd.length + 2 * padOrd.length := by
    have h1 : ∀ {α} (l : List α) (f : α → List ℕ) (c : ℕ),
        (∀ x, (f x).length = c) → (l.flatMap f).length = c * l.length := fun l f c hc => by
      simp [List.length_flatMap, hc, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    have hsi : supIncL.length = 2 * (nV * nE) := by
      dsimp only [supIncL]
      rw [h1 _ _ (2 * nE) (fun _ => h1 _ _ 2 (fun _ => rfl) |>.trans (by simp)),
        List.length_finRange]; ring
    have hdi : demIncL.length = 2 * (nV * nI) := by
      dsimp only [demIncL]
      rw [h1 _ _ (2 * nI) (fun _ => h1 _ _ 2 (fun _ => rfl) |>.trans (by simp)),
        List.length_finRange]; ring
    have hdvl : dVecL.length = gIs.length * nI := by
      dsimp only [dVecL]
      rw [h1 _ _ nI (fun _ => by rw [List.length_map, List.length_finRange]), mul_comm]
    have hrtl : recTagL.length = nV * gIs.length := by
      dsimp only [recTagL]
      rw [h1 _ _ gIs.length (fun _ => List.length_map _), List.length_finRange, mul_comm]
    have hral : recAddrL.length = 3 * arity := by
      dsimp only [recAddrL]; rw [h1 _ _ 3 (fun _ => rfl), List.length_finRange]
    have hrel : refEndL.length = 2 * nV := by
      dsimp only [refEndL]; rw [h1 _ _ 2 (fun _ => rfl), List.length_finRange]
    have hpgl : payGrdL.length = 2 * payGrdOrd.length := h1 _ _ 2 (fun _ => rfl)
    have hpol : padOrdL.length = 2 * padOrd.length := h1 _ _ 2 (fun _ => rfl)
    dsimp only [prefH]
    simp only [List.length_append, hsi, hdi, hdvl, hrtl, hral, hrel, hpgl, hpol]
    have hpa : pickAL.length = nE := pickAL_len T W.ib
    have hpb : pickBL.length = nE := pickBL_len T W.ib
    rw [hpa, hpb]
    dsimp only [pInvL, qMulL, payFinL]
    simp only [List.length_map, List.length_finRange]
  have hBodyEq : s1StaticBody S E basePtr = prefH ++ vertHdrL ++ vertBodyL := rfl
  have hp_vH : wm (basePtr + s1OffVertHdrPtr) = basePtr + s1HdrSize + prefH.length := by
    rw [(s1MemOK_hdr_ptrs hS1).2.2.2.2.2.2.2.2.1, hpreH]
    simp only [Nat.add_assoc]; rfl
  have hspH : s1StaticBody S E basePtr = prefH ++ (vertHdrL ++ vertBodyL) := by
    rw [hBodyEq, List.append_assoc]
  have hvh_step : ∀ d (hd : d < 10), wm (vhP + d) =
      (vRow v)[d]'(by dsimp only [vRow]; simp; omega) :=
    fun d hd => by
      have hsum : ((List.finRange v.val).map fun j =>
          (vRow ⟨j.val, lt_trans j.isLt v.isLt⟩).length).sum = 10 * v.val := by
        simp [vRow, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
      have hf := list_flatMap_split_nat nV vRow v d (10 * v.val)
        (by dsimp only [vRow]; simp; omega) hsum
      rw [show vhP + d = wm (basePtr + s1OffVertHdrPtr) + (10 * v.val + d) by omega]
      rw [s1Body_slice_eq hS1 hspH hp_vH hf.1]
      exact hf.2
  have hl_vH : vertHdrL.length = 10 * nV := by
    simp [vertHdrL, vRow, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_comm]
  have hl_agr : (vIncLists v).2.2.2.2.length = 2 * agr.length := by
    dsimp only [vIncLists, agr]; rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_comm]
    dsimp only [vv]
  have hp0_v : p0 = (vRow v)[0]'(by dsimp only [vRow]; simp) := hvh_step 0 (by decide)
  have hl0_v : l0 = (vRow v)[1]'(by dsimp only [vRow]; simp) := hvh_step 1 (by decide)
  have hp1_v : p1 = (vRow v)[2]'(by dsimp only [vRow]; simp) := hvh_step 2 (by decide)
  have hl1_v : l1 = (vRow v)[3]'(by dsimp only [vRow]; simp) := hvh_step 3 (by decide)
  have hp2_v : p2 = (vRow v)[4]'(by dsimp only [vRow]; simp) := hvh_step 4 (by decide)
  have hl2_v : l2 = (vRow v)[5]'(by dsimp only [vRow]; simp) := hvh_step 5 (by decide)
  have hp3_v : p3 = (vRow v)[6]'(by dsimp only [vRow]; simp) := hvh_step 6 (by decide)
  have hl3_v : l3 = (vRow v)[7]'(by dsimp only [vRow]; simp) := hvh_step 7 (by decide)
  have hp4_v : p4 = (vRow v)[8]'(by dsimp only [vRow]; simp) := hvh_step 8 (by decide)
  have hl4_v : l4 = (vRow v)[9]'(by dsimp only [vRow]; simp) := hvh_step 9 (by decide)
  simp only [vRow, List.getElem_cons_succ, List.getElem_cons_zero] at hp0_v hl0_v hp1_v hl1_v hp2_v
  simp only [vRow, List.getElem_cons_succ, List.getElem_cons_zero] at hl2_v hp3_v hl3_v hp4_v hl4_v
  have hl0' : l0 = dSrc.length := hl0_v.trans (by simp [vIncLists, dSrc, vv])
  have hl1' : l1 = dDst.length := hl1_v.trans (by simp [vIncLists, dDst, vv])
  have hl2' : l2 = sSrc.length := hl2_v.trans (by simp [vIncLists, sSrc, vv])
  have hl3' : l3 = sDst.length := hl3_v.trans (by simp [vIncLists, sDst, vv])
  have hl4' : l4 = agr.length := hl4_v.trans (by rw [hl_agr]; omega)
  let vbPref := (List.finRange v.val).flatMap fun j => vBody ⟨j.val, lt_trans j.isLt v.isLt⟩
  let vbRest := (List.finRange (nV - (v.val + 1))).flatMap fun r =>
    vBody ⟨v.val + 1 + r.val, by omega⟩
  have hvb_sp : vertBodyL = vbPref ++ vBody v ++ vbRest :=
    list_flatMap_split_prefix nV vBody v
  have hvbPref_len : vbPref.length = ((List.finRange v.val).map fun j =>
      let tj := vIncLists ⟨j.val, lt_trans j.isLt v.isLt⟩
      tj.1.length + tj.2.1.length + tj.2.2.1.length + tj.2.2.2.1.length +
        tj.2.2.2.2.length).sum := by
    dsimp only [vbPref]; rw [List.length_flatMap]; congr 1; ext j
    dsimp only [vBody]; simp only [List.length_append]
  have hp1_e : p1 = p0 + l0 := by rw [hp1_v, hp0_v, hl0_v]
  have hp2_e : p2 = p1 + l1 := by rw [hp2_v, hp1_v, hl1_v]
  have hp3_e : p3 = p2 + l2 := by rw [hp3_v, hp2_v, hl2_v]
  have hp4_e : p4 = p3 + l3 := by rw [hp4_v, hp3_v, hl3_v]
  have hp0_eq : p0 = basePtr + s1HdrSize + (prefH ++ vertHdrL ++ vbPref).length := by
    rw [hp0_v]; dsimp only [vBase]
    rw [List.length_append, List.length_append, hpreH, hl_vH, hvbPref_len]
    simp only [Nat.add_assoc]
  have hp4_le : p4 + 2 * l4 ≤ basePtr + (s1StaticWords S E libOff basePtr).length := by
    have hbody_len : (prefH ++ vertHdrL ++ vbPref).length + (vBody v).length ≤
        (s1StaticBody S E basePtr).length := by
      have hspB : s1StaticBody S E basePtr =
          prefH ++ vertHdrL ++ (vbPref ++ vBody v ++ vbRest) := by
        rw [hBodyEq, hvb_sp]
      rw [hspB]; simp only [List.length_append]; omega
    have htot : (s1StaticWords S E libOff basePtr).length =
        s1HdrSize + (s1StaticBody S E basePtr).length := by
      dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]
    have hvbl : (vBody v).length = l0 + l1 + l2 + l3 + 2 * l4 := by
      have hvb : (vBody v).length = (vIncLists v).1.length + (vIncLists v).2.1.length +
          (vIncLists v).2.2.1.length + (vIncLists v).2.2.2.1.length +
          (vIncLists v).2.2.2.2.length := by
        dsimp only [vBody]; simp only [List.length_append]
      rw [hvb, ← hl0_v, ← hl1_v, ← hl2_v, ← hl3_v, hl_agr, ← hl4']
    rw [hp4_e, hp3_e, hp2_e, hp1_e, hp0_eq, htot]
    omega
  obtain ⟨hSDst, hAgr⟩ := s1MemOK_vert_tail hS1 v
  refine ⟨hl0', hl1', hl2', hl3', hl4', hp1_e, hp2_e, hp3_e, hp4_e, by rw [hp0_eq]; omega,
    hp4_le, ?_, ?_, ?_, hSDst, hAgr⟩
  · intro k
    let t := vIncLists v
    have hsp : s1StaticBody S E basePtr =
        (prefH ++ vertHdrL ++ vbPref) ++ (t.1 ++ (t.2.1 ++ t.2.2.1 ++ t.2.2.2.1 ++
          t.2.2.2.2 ++ vbRest)) := by
      have hspB : s1StaticBody S E basePtr =
          prefH ++ vertHdrL ++ (vbPref ++ vBody v ++ vbRest) := by
        rw [hBodyEq, hvb_sp]
      rw [hspB]; dsimp only [vBody, t]; simp only [List.append_assoc]
    rw [s1Body_slice_eq hS1 hsp hp0_eq
      (by dsimp only [t, vIncLists, dSrc]; rw [List.length_map]; exact k.isLt)]
    dsimp only [t, vIncLists, dSrc]; rw [List.getElem_map]
  · intro k
    let t := vIncLists v
    have hsp : s1StaticBody S E basePtr =
        (prefH ++ vertHdrL ++ vbPref ++ t.1) ++ (t.2.1 ++ (t.2.2.1 ++ t.2.2.2.1 ++
          t.2.2.2.2 ++ vbRest)) := by
      have hspB : s1StaticBody S E basePtr =
          prefH ++ vertHdrL ++ (vbPref ++ vBody v ++ vbRest) := by
        rw [hBodyEq, hvb_sp]
      rw [hspB]; dsimp only [vBody, t]; simp only [List.append_assoc]
    have hp1_eq : p1 = basePtr + s1HdrSize + (prefH ++ vertHdrL ++ vbPref ++ t.1).length := by
      rw [hp1_e, hp0_eq, hl0_v]; dsimp only [t]; simp only [List.length_append, Nat.add_assoc]
    rw [s1Body_slice_eq hS1 hsp hp1_eq
      (by dsimp only [t, vIncLists, dDst]; rw [List.length_map]; exact k.isLt)]
    dsimp only [t, vIncLists, dDst]; rw [List.getElem_map]
  · intro k
    let t := vIncLists v
    have hsp : s1StaticBody S E basePtr =
        (prefH ++ vertHdrL ++ vbPref ++ t.1 ++ t.2.1) ++ (t.2.2.1 ++ (t.2.2.2.1 ++
          t.2.2.2.2 ++ vbRest)) := by
      have hspB : s1StaticBody S E basePtr =
          prefH ++ vertHdrL ++ (vbPref ++ vBody v ++ vbRest) := by
        rw [hBodyEq, hvb_sp]
      rw [hspB]; dsimp only [vBody, t]; simp only [List.append_assoc]
    have hp2_eq : p2 =
        basePtr + s1HdrSize + (prefH ++ vertHdrL ++ vbPref ++ t.1 ++ t.2.1).length := by
      rw [hp2_e, hp1_e, hp0_eq, hl0_v, hl1_v]; dsimp only [t]
      simp only [List.length_append, Nat.add_assoc]
    rw [s1Body_slice_eq hS1 hsp hp2_eq
      (by dsimp only [t, vIncLists, sSrc]; rw [List.length_map]; exact k.isLt)]
    dsimp only [t, vIncLists, sSrc]; rw [List.getElem_map]

/-- Emit one `.repeatBlock` op header at `dvS1OpsPtr + 7 * dvS1OpsLen`, allocating
`2 * nArgs` argument words at `dvHeap` (returned in `dvAcc2`). -/
def hPushOpHdr (countE tagE nArgsE : HExpr) : MemStmt :=
  mSeqList
    [ hAssign dvTmp7 (eAdd (eV dvS1OpsPtr) (eMul (eC 7) (eV dvS1OpsLen))),
      hStore (eAdd (eV dvTmp7) (eC 1)) countE,
      hStore (eAdd (eV dvTmp7) (eC 3)) tagE,
      hAssign dvTmp8 nArgsE,
      hAssign dvAcc2 (eV dvHeap),
      hStore (eV dvTmp7) (eC 0),
      hStore (eAdd (eV dvTmp7) (eC 2)) (eC 0),
      hStore (eAdd (eV dvTmp7) (eC 4)) (eC 0),
      hStore (eAdd (eV dvTmp7) (eC 5)) (eV dvTmp8),
      hStore (eAdd (eV dvTmp7) (eC 6)) (eV dvAcc2),
      hAssign dvHeap (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvTmp8))),
      hAssign dvS1OpsLen (eAdd (eV dvS1OpsLen) (eC 1)) ]

lemma hPushOpHdr_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w)
    {cE tE nE : HExpr} (hcD : cE.depth ≤ 31) (htD : tE.depth ≤ 31) (hnD : nE.depth ≤ 32)
    (hc : cE.VarsIn 32 (2 ^ w)) (ht : tE.VarsIn 32 (2 ^ w)) (hn : nE.VarsIn 32 (2 ^ w)) :
    (hPushOpHdr cE tE nE).AllSlotsLt (2 ^ w) := by
  dsimp only [hPushOpHdr]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvTmp7 _ (dvLt h200) h32 (by decide) ⟨(dv200 h200),
      ⟨trivial, (dv200 h200)⟩⟩
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by omega) ⟨(dv200 h200), trivial⟩ hc
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by omega) ⟨(dv200 h200), trivial⟩ ht
  · exact hAssign_allSlotsLt w dvTmp8 _ (dvLt h200) h32 hnD hn
  · exact hAssign_allSlotsLt w dvAcc2 _ (dvLt h200) h32 (by decide) (dv200 h200)
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) (dv200 h200) trivial
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
      trivial
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
      trivial
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
      (dv200 h200)
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200), trivial⟩
      (dv200 h200)
  · exact hAssign_allSlotsLt w dvHeap _ (dvLt h200) h32 (by decide) ⟨(dv200 h200),
      ⟨trivial, (dv200 h200)⟩⟩
  · exact hAssign_allSlotsLt w dvS1OpsLen _ (dvLt h200) h32 (by decide)
      ⟨(dv200 h200), trivial⟩

lemma hPushOpHdr_maxConst {Bnd : ℕ} (h7 : 7 < Bnd) {cE tE nE : HExpr}
    (hc : cE.maxConst < Bnd) (ht : tE.maxConst < Bnd) (hn : nE.maxConst < Bnd) :
    (hPushOpHdr cE tE nE).maxConst < Bnd := by
  dsimp only [hPushOpHdr]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hAssign_maxConst, hStore_maxConst, HExpr.maxConst] <;> omega

def pushOpHdrCost (w : ℕ) : ℕ := 132 * w + 1500

private lemma hPushOpHdr_tail {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {base hp0 opsLen nArgsVal : ℕ} (hb200 : 200 ≤ base) (hbDisj : base + 7 ≤ hp0)
    (hHpW : hp0 + 2 * nArgsVal < 2 ^ w) (_hOpsHalf : opsLen < 2 ^ (w - 1))
    (hnArgsHalf : nArgsVal < 2 ^ (w - 1)) (hOpsLt : opsLen + 1 < 2 ^ w)
    {wm5 om : ℕ → ℕ} (hwm5_lt : ∀ x, wm5 x < 2 ^ w)
    (hm5_t7 : wm5 dvTmp7 = base) (hm5_t8 : wm5 dvTmp8 = nArgsVal)
    (hv5 : wm5 dvAcc2 = hp0) (hm5_ol : wm5 dvS1OpsLen = opsLen)
    {rem5 : ℕ} (hrem5 : 66 * w + 950 ≤ rem5) :
    ∃ wm12 rem12,
      evalMemStmt w R A u Dc
        (mSeqList
          [ hStore (eV dvTmp7) (eC 0),
            hStore (eAdd (eV dvTmp7) (eC 2)) (eC 0),
            hStore (eAdd (eV dvTmp7) (eC 4)) (eC 0),
            hStore (eAdd (eV dvTmp7) (eC 5)) (eV dvTmp8),
            hStore (eAdd (eV dvTmp7) (eC 6)) (eV dvAcc2),
            hAssign dvHeap (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvTmp8))),
            hAssign dvS1OpsLen (eAdd (eV dvS1OpsLen) (eC 1)) ])
        wm5 om rem5 = some (wm12, om, rem12) ∧
      rem5 - (66 * w + 950) ≤ rem12 ∧
      wm12 dvS1OpsLen = opsLen + 1 ∧ wm12 dvHeap = hp0 + 2 * nArgsVal ∧ wm12 dvAcc2 = hp0 ∧
      wm12 base = 0 ∧ wm12 (base + 2) = 0 ∧ wm12 (base + 4) = 0 ∧
      wm12 (base + 5) = nArgsVal ∧ wm12 (base + 6) = hp0 ∧
      (∀ x, 32 ≤ x → x ∉ [dvHeap, dvS1OpsLen] →
        (x < base ∨ base + 7 ≤ x) → wm12 x = wm5 x) ∧
      (∀ x, 32 ≤ x → x = base + 1 ∨ x = base + 3 → wm12 x = wm5 x) := by
  have h200 : 200 ≤ 2 ^ w := by omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hdv_lt_b : ∀ s : ℕ, s < 200 → s < base ∨ base + 7 ≤ s := fun s hs => Or.inl (by omega)
  obtain ⟨wm6, rem6, hev6, hrem6, hv6, hfr6⟩ :=
    evalMemStmt_hStore (addrE := eV dvTmp7) (valE := eC 0) (om := om) (rem := rem5) (by omega)
      (by decide) (by decide)
      (dv200 h200) trivial hwm5_lt trivial trivial (emit_eV hm5_t7) (emit_eC (by omega))
      (by dsimp only [hExprCost]; omega)
  have hwm6_lt := (evalMemStmt_props w R A u Dc (by omega) rem5 _ wm5 om wm6 om rem6 hev6
    hwm5_lt).2
  have he7a : evalHExpr w R A Dc wm6 (eAdd (eV dvTmp7) (eC 2)) = some (base + 2) :=
    evalHExpr_add (emit_eV ((hfr6 dvTmp7 (by decide) (dvNeB (by omega))).trans hm5_t7))
      (emit_eC (by omega)) (by omega)
  obtain ⟨wm7, rem7, hev7, hrem7, hv7, hfr7⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvTmp7) (eC 2)) (valE := eC 0) (om := om) (rem := rem6)
      (by omega)
      (by decide) (by decide) ⟨(dv200 h200), trivial⟩ trivial hwm6_lt ⟨trivial, trivial⟩ trivial
      he7a (emit_eC (by omega)) (by dsimp only [hExprCost] at hrem6 ⊢; omega)
  have hwm7_lt := (evalMemStmt_props w R A u Dc (by omega) rem6 _ wm6 om wm7 om rem7 hev7
    hwm6_lt).2
  have he8a : evalHExpr w R A Dc wm7 (eAdd (eV dvTmp7) (eC 4)) = some (base + 4) :=
    evalHExpr_add (emit_eV ((hfr7 dvTmp7 (by decide) (dvNeB (by omega))).trans
      ((hfr6 dvTmp7 (by decide) (dvNeB (by omega))).trans hm5_t7)))
      (emit_eC (by omega)) (by omega)
  obtain ⟨wm8, rem8, hev8, hrem8, hv8, hfr8⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvTmp7) (eC 4)) (valE := eC 0) (om := om) (rem := rem7)
      (by omega)
      (by decide) (by decide) ⟨(dv200 h200), trivial⟩ trivial hwm7_lt ⟨trivial, trivial⟩ trivial
      he8a (emit_eC (by omega)) (by dsimp only [hExprCost] at hrem6 hrem7 ⊢; omega)
  have hwm8_lt := (evalMemStmt_props w R A u Dc (by omega) rem7 _ wm7 om wm8 om rem8 hev8
    hwm7_lt).2
  have hkeep8 : ∀ x, 32 ≤ x → x ≠ base → x ≠ base + 2 → x ≠ base + 4 → wm8 x = wm5 x :=
    fun x hx h0 h2 h4 => (hfr8 x hx h4).trans ((hfr7 x hx h2).trans (hfr6 x hx h0))
  have hm8_t7 : wm8 dvTmp7 = base :=
    (hkeep8 dvTmp7 (by decide) (dvNeB (by omega)) (dvNeB (by omega)) (dvNeB (by omega))).trans
      hm5_t7
  have hm8_t8 : wm8 dvTmp8 = nArgsVal :=
    (hkeep8 dvTmp8 (by decide) (dvNeB (by omega)) (dvNeB (by omega)) (dvNeB (by omega))).trans
      hm5_t8
  have he9a : evalHExpr w R A Dc wm8 (eAdd (eV dvTmp7) (eC 5)) = some (base + 5) :=
    evalHExpr_add (emit_eV hm8_t7) (emit_eC (by omega)) (by omega)
  obtain ⟨wm9, rem9, hev9, hrem9, hv9, hfr9⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvTmp7) (eC 5)) (valE := eV dvTmp8) (om := om) (rem
      := rem8) (by omega)
      (by decide) (by decide) ⟨(dv200 h200), trivial⟩ (dv200 h200) hwm8_lt ⟨trivial, trivial⟩
      trivial he9a (emit_eV hm8_t8) (by dsimp only [hExprCost] at hrem6 hrem7 hrem8 ⊢; omega)
  have hwm9_lt := (evalMemStmt_props w R A u Dc (by omega) rem8 _ wm8 om wm9 om rem9 hev9
    hwm8_lt).2
  have he10a : evalHExpr w R A Dc wm9 (eAdd (eV dvTmp7) (eC 6)) = some (base + 6) :=
    evalHExpr_add (emit_eV ((hfr9 dvTmp7 (by decide) (dvNeB (by omega))).trans hm8_t7))
      (emit_eC (by omega)) (by omega)
  have hm9_a2 : wm9 dvAcc2 = hp0 :=
    (hfr9 dvAcc2 (by decide) (dvNeB (by omega))).trans
      ((hkeep8 dvAcc2 (by decide) (dvNeB (by omega)) (dvNeB (by omega)) (dvNeB (by omega))).trans
        hv5)
  obtain ⟨wm10, rem10, hev10, hrem10, hv10, hfr10⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvTmp7) (eC 6)) (valE := eV dvAcc2) (om := om) (rem
      := rem9) (by omega)
      (by decide) (by decide) ⟨(dv200 h200), trivial⟩ (dv200 h200) hwm9_lt ⟨trivial, trivial⟩
      trivial he10a (emit_eV hm9_a2)
      (by dsimp only [hExprCost] at hrem6 hrem7 hrem8 hrem9 ⊢; omega)
  have hwm10_lt := (evalMemStmt_props w R A u Dc (by omega) rem9 _ wm9 om wm10 om rem10 hev10
    hwm9_lt).2
  have hkeep10 : ∀ x, 32 ≤ x → (x < base ∨ base + 7 ≤ x) → wm10 x = wm5 x :=
    fun x hx hdis => (hfr10 x hx (by omega)).trans
      ((hfr9 x hx (by omega)).trans (hkeep8 x hx (by omega) (by omega) (by omega)))
  have hm10_a2 : wm10 dvAcc2 = hp0 :=
    (hkeep10 dvAcc2 (by decide) (hdv_lt_b _ (by decide))).trans hv5
  have hm10_t8 : wm10 dvTmp8 = nArgsVal :=
    (hkeep10 dvTmp8 (by decide) (hdv_lt_b _ (by decide))).trans hm5_t8
  have he11 : evalHExpr w R A Dc wm10 (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvTmp8))) =
      some (hp0 + 2 * nArgsVal) :=
    evalHExpr_add (emit_eV hm10_a2)
      (evalHExpr_mul (emit_eC (by omega)) (emit_eV hm10_t8) (by omega) hnArgsHalf) hHpW
  obtain ⟨wm11, rem11, hev11, hrem11, hv11, hfr11⟩ :=
    evalMemStmt_hAssign (dst := dvHeap) (e := eAdd (eV dvAcc2) (eMul (eC 2) (eV dvTmp8))) (om := om)
      (rem := rem10)
      (by omega) (by decide) ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩ hwm10_lt
      ⟨trivial, ⟨trivial, trivial⟩⟩ he11
      (by dsimp only [hExprCost] at hrem6 hrem7 hrem8 hrem9 hrem10 ⊢; omega)
  have hwm11_lt := (evalMemStmt_props w R A u Dc (by omega) rem10 _ wm10 om wm11 om rem11 hev11
    hwm10_lt).2
  have hm11_ol : wm11 dvS1OpsLen = opsLen :=
    (hfr11 dvS1OpsLen (by decide) (by decide)).trans
      ((hkeep10 dvS1OpsLen (by decide) (hdv_lt_b _ (by decide))).trans hm5_ol)
  have he12 : evalHExpr w R A Dc wm11 (eAdd (eV dvS1OpsLen) (eC 1)) = some (opsLen + 1) :=
    evalHExpr_add (emit_eV hm11_ol) (emit_eC h1_w) hOpsLt
  obtain ⟨wm12, rem12, hev12, hrem12, hv12, hfr12⟩ :=
    evalMemStmt_hAssign (dst := dvS1OpsLen) (e := eAdd (eV dvS1OpsLen) (eC 1)) (om := om) (rem
      := rem11) (by omega)
      (by decide) ⟨(dv200 h200), trivial⟩ hwm11_lt ⟨trivial, trivial⟩ he12
      (by dsimp only [hExprCost] at hrem6 hrem7 hrem8 hrem9 hrem10 hrem11 ⊢; omega)
  have hkeep12 : ∀ x, 32 ≤ x → x ∉ [dvHeap, dvS1OpsLen] → wm12 x = wm10 x := fun x hx hnot =>
    (hfr12 x hx (fun h => hnot (by simp [h]))).trans (hfr11 x hx (fun h => hnot (by simp [h])))
  have hevAll := hMemStmt_seq_eq (by omega) hwm5_lt hev6
    (hMemStmt_seq_eq (by omega) hwm6_lt hev7
      (hMemStmt_seq_eq (by omega) hwm7_lt hev8
        (hMemStmt_seq_eq (by omega) hwm8_lt hev9
          (hMemStmt_seq_eq (by omega) hwm9_lt hev10
            (hMemStmt_seq_eq (by omega) hwm10_lt hev11 hev12)))))
  dsimp only [hExprCost] at hrem6 hrem7 hrem8 hrem9 hrem10 hrem11 hrem12
  refine ⟨wm12, rem12, hevAll, by omega, hv12, (hfr12 dvHeap (by decide) (by decide)).trans hv11,
    (hkeep12 dvAcc2 (by decide) (by decide)).trans hm10_a2,
    (hkeep12 base (by omega) (dvNotMem2 (by omega))).trans
      ((hfr10 base (by omega) (by omega)).trans ((hfr9 base (by omega) (by omega)).trans
        ((hfr8 base (by omega) (by omega)).trans ((hfr7 base (by omega) (by omega)).trans hv6)))),
    (hkeep12 (base + 2) (by omega) (dvNotMem2 (by omega))).trans
      ((hfr10 _ (by omega) (by omega)).trans ((hfr9 _ (by omega) (by omega)).trans
        ((hfr8 _ (by omega) (by omega)).trans hv7))),
    (hkeep12 (base + 4) (by omega) (dvNotMem2 (by omega))).trans
      ((hfr10 _ (by omega) (by omega)).trans ((hfr9 _ (by omega) (by omega)).trans hv8)),
    (hkeep12 (base + 5) (by omega) (dvNotMem2 (by omega))).trans
      ((hfr10 _ (by omega) (by omega)).trans hv9),
    (hkeep12 (base + 6) (by omega) (dvNotMem2 (by omega))).trans hv10,
    fun x hx hnot hdis => (hkeep12 x hx hnot).trans (hkeep10 x hx hdis),
    fun x hx h13 => (hkeep12 x hx (dvNotMem2 (by omega))).trans
      ((hfr10 x hx (by omega)).trans ((hfr9 x hx (by omega)).trans
        (hkeep8 x hx (by omega) (by omega) (by omega))))⟩

lemma evalMemStmt_hPushOpHdr {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {opsPtr opsLen hp0 countVal tagVal nArgsVal : ℕ}
    (hOps200 : 200 ≤ opsPtr) (hDisj : opsPtr + 7 * (opsLen + 1) ≤ hp0)
    (hHpW : hp0 + 2 * nArgsVal < 2 ^ w)
    (hOpsHalf : opsLen < 2 ^ (w - 1)) (hnArgsHalf : nArgsVal < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {cE tE nE : HExpr} (hcD : cE.depth ≤ 31) (htD : tE.depth ≤ 31) (hnD : nE.depth ≤ 32)
    (hcV : cE.VarsIn 32 (2 ^ w)) (htV : tE.VarsIn 32 (2 ^ w)) (hnV : nE.VarsIn 32 (2 ^ w))
    (hce : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvTmp7 → wm' x = wm x) →
      cE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' cE = some countVal)
    (hte : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvTmp7 →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      tE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' tE = some tagVal)
    (hne : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvTmp7 →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      nE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' nE = some nArgsVal)
    (hcVal : countVal < 2 ^ w) (htVal : tagVal < 2 ^ w) (hnVal : nArgsVal < 2 ^ w)
    {rem : ℕ} (hrem : pushOpHdrCost w + hExprCost w cE + hExprCost w tE + hExprCost w nE ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPushOpHdr cE tE nE) wm om rem = some (wm', om, rem') ∧
      rem - (pushOpHdrCost w + hExprCost w cE + hExprCost w tE + hExprCost w nE) ≤ rem' ∧
      wm' dvS1OpsLen = opsLen + 1 ∧ wm' dvHeap = hp0 + 2 * nArgsVal ∧ wm' dvAcc2 = hp0 ∧
      wm' (opsPtr + 7 * opsLen) = 0 ∧ wm' (opsPtr + 7 * opsLen + 1) = countVal ∧
      wm' (opsPtr + 7 * opsLen + 2) = 0 ∧ wm' (opsPtr + 7 * opsLen + 3) = tagVal ∧
      wm' (opsPtr + 7 * opsLen + 4) = 0 ∧ wm' (opsPtr + 7 * opsLen + 5) = nArgsVal ∧
      wm' (opsPtr + 7 * opsLen + 6) = hp0 ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) := by
  have _ := hcVal; have _ := htVal; have _ := hnVal
  have h200 : 200 ≤ 2 ^ w := by omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h7_w : 7 < 2 ^ w := by calc 7 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hp_w : opsPtr + 7 * opsLen + 7 < 2 ^ w := by omega
  let base := opsPtr + 7 * opsLen
  have hdv_lt_b : ∀ s : ℕ, s < 200 → s < base ∨ base + 7 ≤ s := fun s hs => Or.inl (by omega)
  let e1 := eAdd (eV dvS1OpsPtr) (eMul (eC 7) (eV dvS1OpsLen))
  have he1 : evalHExpr w R A Dc wm e1 = some base :=
    evalHExpr_add (emit_eV hOP) (evalHExpr_mul (emit_eC h7_w) (emit_eV hOL)
      (by omega) hOpsHalf) (by omega)
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (dst := dvTmp7) (e := e1) (by omega) (by decide) ⟨(dv200 h200), ⟨trivial,
      (dv200 h200)⟩⟩
      hwm ⟨trivial, ⟨trivial, trivial⟩⟩ he1
      (show hExprCost w e1 + 24 ≤ rem by
        dsimp only [e1, hExprCost, pushOpHdrCost] at hrem ⊢; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hc1 := hce wm1 fun x hx hne7 => hfr1 x hx hne7
  let e2a := eAdd (eV dvTmp7) (eC 1)
  have he2a : evalHExpr w R A Dc wm1 e2a = some (base + 1) :=
    evalHExpr_add (emit_eV hv1) (emit_eC h1_w) (by omega)
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hStore (addrE := e2a) (valE := cE) (by omega) (by decide) (by omega)
      ⟨(dv200 h200), trivial⟩ hcV hwm1_lt ⟨trivial, trivial⟩ hc1.1 he2a hc1.2
      (show hExprCost w e2a + hExprCost w cE + 30 ≤ rem1 by
        dsimp only [e1, e2a, hExprCost, pushOpHdrCost] at hrem hrem1 ⊢; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have hk2 : ∀ x, 32 ≤ x → x ≠ dvTmp7 → (x < base ∨ base + 7 ≤ x) → wm2 x = wm x :=
    fun x hx hne7 hdis => (hfr2 x hx (by omega)).trans (hfr1 x hx hne7)
  have ht2 := hte wm2 hk2
  let e3a := eAdd (eV dvTmp7) (eC 3)
  have he3a : evalHExpr w R A Dc wm2 e3a = some (base + 3) :=
    evalHExpr_add (emit_eV ((hfr2 dvTmp7 (by decide) (dvNeB (by omega))).trans hv1))
      (emit_eC (by omega)) (by omega)
  obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
    evalMemStmt_hStore (addrE := e3a) (valE := tE) (by omega) (by decide) (by omega)
      ⟨(dv200 h200), trivial⟩ htV hwm2_lt ⟨trivial, trivial⟩ ht2.1 he3a ht2.2
      (show hExprCost w e3a + hExprCost w tE + 30 ≤ rem2 by
        dsimp only [e1, e2a, e3a, hExprCost, pushOpHdrCost] at hrem hrem1 hrem2 ⊢; omega)
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3
    hwm2_lt).2
  have hk3 : ∀ x, 32 ≤ x → x ≠ dvTmp7 → (x < base ∨ base + 7 ≤ x) → wm3 x = wm x :=
    fun x hx hne7 hdis => (hfr3 x hx (by omega)).trans (hk2 x hx hne7 hdis)
  have hn3 := hne wm3 hk3
  obtain ⟨wm4, rem4, hev4, hrem4, hv4, hfr4⟩ :=
    evalMemStmt_hAssign (dst := dvTmp8) (e := nE) (by omega) hnD hnV hwm3_lt hn3.1 hn3.2
      (show hExprCost w nE + 24 ≤ rem3 by
        dsimp only [e1, e2a, e3a, hExprCost, pushOpHdrCost] at hrem hrem1 hrem2 hrem3 ⊢; omega)
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem3 _ wm3 om wm4 om rem4 hev4
    hwm3_lt).2
  have hk4 : ∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8] → (x < base ∨ base + 7 ≤ x) → wm4 x = wm x :=
    fun x hx hnot hdis => (hfr4 x hx (fun h => hnot (by simp [h]))).trans
      (hk3 x hx (fun h => hnot (by simp [h])) hdis)
  have hm4_hp : wm4 dvHeap = hp0 :=
    (hk4 dvHeap (by decide) (by decide) (hdv_lt_b _ (by decide))).trans hHp
  obtain ⟨wm5, rem5, hev5, hrem5, hv5, hfr5⟩ :=
    evalMemStmt_hAssign (dst := dvAcc2) (e := eV dvHeap) (by omega) (by decide) (dv200 h200) hwm4_lt
      trivial
      (emit_eV hm4_hp)
      (show hExprCost w (eV dvHeap) + 24 ≤ rem4 by
        dsimp only [e1, e2a, e3a, hExprCost, pushOpHdrCost] at hrem hrem1 hrem2 hrem3 hrem4 ⊢
        omega)
  have hwm5_lt := (evalMemStmt_props w R A u Dc (by omega) rem4 _ wm4 om wm5 om rem5 hev5
    hwm4_lt).2
  have hk5 : ∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2] → (x < base ∨ base + 7 ≤ x) →
      wm5 x = wm x := fun x hx hnot hdis =>
    (hfr5 x hx (fun h => hnot (by simp [h]))).trans
      (hk4 x hx (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h <;> exact hnot (by simp [h])) hdis)
  have hm5_t7 : wm5 dvTmp7 = base :=
    (hfr5 dvTmp7 (by decide) (by decide)).trans
      ((hfr4 dvTmp7 (by decide) (by decide)).trans
        ((hfr3 dvTmp7 (by decide) (dvNeB (by omega))).trans
          ((hfr2 dvTmp7 (by decide) (dvNeB (by omega))).trans hv1)))
  have hm5_b1 : wm5 (base + 1) = countVal :=
    (hfr5 _ (by omega) (by dsimp only [dvAcc2]; omega)).trans
      ((hfr4 _ (by omega) (by dsimp only [dvTmp8]; omega)).trans
        ((hfr3 _ (by omega) (by omega)).trans hv2))
  have hm5_b3 : wm5 (base + 3) = tagVal :=
    (hfr5 _ (by omega) (by dsimp only [dvAcc2]; omega)).trans
      ((hfr4 _ (by omega) (by dsimp only [dvTmp8]; omega)).trans hv3)
  have hm5_t8 : wm5 dvTmp8 = nArgsVal := (hfr5 dvTmp8 (by decide) (by decide)).trans hv4
  have hm5_ol : wm5 dvS1OpsLen = opsLen :=
    (hk5 dvS1OpsLen (by decide) (by decide) (hdv_lt_b _ (by decide))).trans hOL
  obtain ⟨wm12, rem12, hevT, hremT, hv12, hv11, hma2, hb0, hb2, hb4, hb5, hb6, hkeep12, h13⟩ :=
    hPushOpHdr_tail hw (by omega) (by omega) hHpW hOpsHalf hnArgsHalf (by omega) hwm5_lt
      hm5_t7 hm5_t8 hv5 hm5_ol (om := om) (rem5 := rem5) (by
        dsimp only [pushOpHdrCost] at hrem
        dsimp only [e1, e2a, e3a, hExprCost] at hrem1 hrem2 hrem3 hrem4 hrem5; omega)
  have hevAll := hMemStmt_seq_eq (by omega) hwm hev1
    (hMemStmt_seq_eq (by omega) hwm1_lt hev2
      (hMemStmt_seq_eq (by omega) hwm2_lt hev3
        (hMemStmt_seq_eq (by omega) hwm3_lt hev4
          (hMemStmt_seq_eq (by omega) hwm4_lt hev5 hevT))))
  dsimp only [pushOpHdrCost] at hrem ⊢
  dsimp only [e1, e2a, e3a, hExprCost] at hrem1 hrem2 hrem3 hrem4 hrem5
  refine ⟨wm12, rem12, hevAll, by omega, hv12, hv11, hma2, hb0,
    (h13 _ (by omega) (Or.inl rfl)).trans hm5_b1, hb2,
    (h13 _ (by omega) (Or.inr rfl)).trans hm5_b3, hb4, hb5, hb6, fun x hx hnot hdis => ?_⟩
  exact (hkeep12 x hx (fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> exact hnot (by simp [h])) hdis).trans
    (hk5 x hx (fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> exact hnot (by simp [h])) hdis)
/-- Emit one `1`-arg `.repeatBlock` op. -/
lemma hPushOpHdr_noStoreOut (c t n : HExpr) : (hPushOpHdr c t n).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact hAssign_noStoreOut _ _ | exact hStore_noStoreOut _ _

def hPushOp1 (cE tE off0E str0E : HExpr) : MemStmt :=
  mSeqList
    [ hPushOpHdr cE tE (eC 1),
      hStore (eV dvAcc2) off0E,
      hStore (eAdd (eV dvAcc2) (eC 1)) str0E ]

/-- Emit one `2`-arg `.repeatBlock` op. -/
def hPushOp2 (cE tE off0E str0E off1E str1E : HExpr) : MemStmt :=
  mSeqList
    [ hPushOpHdr cE tE (eC 2),
      hStore (eV dvAcc2) off0E,
      hStore (eAdd (eV dvAcc2) (eC 1)) str0E,
      hStore (eAdd (eV dvAcc2) (eC 2)) off1E,
      hStore (eAdd (eV dvAcc2) (eC 3)) str1E ]

lemma hPushOp1_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w)
    {cE tE o0 s0 : HExpr} (hcD : cE.depth ≤ 31) (htD : tE.depth ≤ 31)
    (ho0D : o0.depth ≤ 31) (hs0D : s0.depth ≤ 31)
    (hc : cE.VarsIn 32 (2 ^ w)) (ht : tE.VarsIn 32 (2 ^ w))
    (ho0 : o0.VarsIn 32 (2 ^ w)) (hs0 : s0.VarsIn 32 (2 ^ w)) :
    (hPushOp1 cE tE o0 s0).AllSlotsLt (2 ^ w) := by
  dsimp only [hPushOp1]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hPushOpHdr_allSlotsLt w h32 h200 hcD htD (by decide) hc ht trivial
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by omega) (dv200 h200) ho0
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by omega) ⟨(dv200 h200), trivial⟩ hs0

lemma hPushOp2_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w)
    {cE tE o0 s0 o1 s1 : HExpr} (hcD : cE.depth ≤ 31) (htD : tE.depth ≤ 31)
    (ho0D : o0.depth ≤ 31) (hs0D : s0.depth ≤ 31) (ho1D : o1.depth ≤ 31) (hs1D : s1.depth ≤ 31)
    (hc : cE.VarsIn 32 (2 ^ w)) (ht : tE.VarsIn 32 (2 ^ w))
    (ho0 : o0.VarsIn 32 (2 ^ w)) (hs0 : s0.VarsIn 32 (2 ^ w))
    (ho1 : o1.VarsIn 32 (2 ^ w)) (hs1 : s1.VarsIn 32 (2 ^ w)) :
    (hPushOp2 cE tE o0 s0 o1 s1).AllSlotsLt (2 ^ w) := by
  dsimp only [hPushOp2]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact hPushOpHdr_allSlotsLt w h32 h200 hcD htD (by decide) hc ht trivial
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by omega) (dv200 h200) ho0
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by omega) ⟨(dv200 h200), trivial⟩ hs0
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by omega) ⟨(dv200 h200), trivial⟩ ho1
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by omega) ⟨(dv200 h200), trivial⟩ hs1

lemma hPushOp1_maxConst {Bnd : ℕ} (h7 : 7 < Bnd) {cE tE o0 s0 : HExpr}
    (hc : cE.maxConst < Bnd) (ht : tE.maxConst < Bnd) (ho0 : o0.maxConst < Bnd)
    (hs0 : s0.maxConst < Bnd) : (hPushOp1 cE tE o0 s0).maxConst < Bnd := by
  dsimp only [hPushOp1]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hPushOpHdr_maxConst h7 hc ht (by simp [HExpr.maxConst]; omega)
  · simp only [hStore_maxConst, HExpr.maxConst]; omega
  · simp only [hStore_maxConst, HExpr.maxConst]; omega

lemma hPushOp2_maxConst {Bnd : ℕ} (h7 : 7 < Bnd) {cE tE o0 s0 o1 s1 : HExpr}
    (hc : cE.maxConst < Bnd) (ht : tE.maxConst < Bnd) (ho0 : o0.maxConst < Bnd)
    (hs0 : s0.maxConst < Bnd) (ho1 : o1.maxConst < Bnd) (hs1 : s1.maxConst < Bnd) :
    (hPushOp2 cE tE o0 s0 o1 s1).maxConst < Bnd := by
  dsimp only [hPushOp2]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact hPushOpHdr_maxConst h7 hc ht (by simp [HExpr.maxConst]; omega)
  · simp only [hStore_maxConst, HExpr.maxConst]; omega
  · simp only [hStore_maxConst, HExpr.maxConst]; omega
  · simp only [hStore_maxConst, HExpr.maxConst]; omega
  · simp only [hStore_maxConst, HExpr.maxConst]; omega

lemma evalMemStmt_hPushOp1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {opsPtr opsLen hp0 countVal tagVal o0Val s0Val : ℕ}
    (hOps200 : 200 ≤ opsPtr) (hDisj : opsPtr + 7 * (opsLen + 1) ≤ hp0)
    (hHpW : hp0 + 2 < 2 ^ w) (hOpsHalf : opsLen < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {cE tE o0E s0E : HExpr} (hcD : cE.depth ≤ 31) (htD : tE.depth ≤ 31)
    (ho0D : o0E.depth ≤ 31) (hs0D : s0E.depth ≤ 31)
    (hcV : cE.VarsIn 32 (2 ^ w)) (htV : tE.VarsIn 32 (2 ^ w))
    (ho0V : o0E.VarsIn 32 (2 ^ w)) (hs0V : s0E.VarsIn 32 (2 ^ w))
    (hce : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvTmp7 → wm' x = wm x) →
      cE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' cE = some countVal)
    (hte : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvTmp7 →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      tE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' tE = some tagVal)
    (ho0e : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → x ≠ hp0 → wm' x = wm x) →
      o0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' o0E = some o0Val)
    (hs0e : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → x ≠ hp0 → wm' x = wm x) →
      s0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s0E = some s0Val)
    (hcVal : countVal < 2 ^ w) (htVal : tagVal < 2 ^ w)
    {rem : ℕ} (hrem : pushOpHdrCost w + 250 + hExprCost w cE + hExprCost w tE +
      hExprCost w o0E + hExprCost w s0E ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPushOp1 cE tE o0E s0E) wm om rem = some (wm', om, rem') ∧
      rem - (pushOpHdrCost w + 250 + hExprCost w cE + hExprCost w tE +
        hExprCost w o0E + hExprCost w s0E) ≤ rem' ∧
      wm' dvS1OpsLen = opsLen + 1 ∧ wm' dvHeap = hp0 + 2 ∧
      wm' (opsPtr + 7 * opsLen) = 0 ∧ wm' (opsPtr + 7 * opsLen + 1) = countVal ∧
      wm' (opsPtr + 7 * opsLen + 2) = 0 ∧ wm' (opsPtr + 7 * opsLen + 3) = tagVal ∧
      wm' (opsPtr + 7 * opsLen + 4) = 0 ∧ wm' (opsPtr + 7 * opsLen + 5) = 1 ∧
      wm' (opsPtr + 7 * opsLen + 6) = hp0 ∧
      wm' hp0 = o0Val ∧ wm' (hp0 + 1) = s0Val ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
        (x < hp0 ∨ hp0 + 2 ≤ x) → wm' x = wm x) := by
  have h200 : 200 ≤ 2 ^ w := by omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2w_half : 2 ≤ 2 ^ (w - 1) :=
    calc 2 ≤ 2 ^ 3 := by decide
      _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_ol, hv1_hp, hv1_a2, hv1_0, hv1_1, hv1_2, hv1_3, hv1_4,
      hv1_5, hv1_6, hfr1⟩ :=
    evalMemStmt_hPushOpHdr hw hOps200 hDisj hHpW hOpsHalf (by omega) hwm hOP hOL hHp
      (nE := eC 1) (nArgsVal := 1) (om := om) (rem := rem) hcD htD (by decide) hcV htV trivial hce
        hte
      (fun _ _ => ⟨trivial, emit_eC h1_w⟩) hcVal htVal h1_w
      (by simp only [hExprCost] at *; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have ho0_1 := ho0e wm1 fun x hx hnot hdis _ => hfr1 x hx hnot hdis
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hStore (addrE := eV dvAcc2) (valE := o0E) (by omega) (by decide) (by omega)
      (dv200 h200) ho0V hwm1_lt trivial ho0_1.1 (emit_eV hv1_a2) ho0_1.2
      (show hExprCost w (eV dvAcc2) + hExprCost w o0E + 30 ≤ rem1 by simp [hExprCost] at *; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have hm2_a2 : wm2 dvAcc2 = hp0 := (hfr2 dvAcc2 (by decide) (dvNeB (by omega))).trans hv1_a2
  have hs0_2 := hs0e wm2 fun x hx hnot hdis hne0 =>
    (hfr2 x hx hne0).trans (hfr1 x hx hnot hdis)
  let e3a := eAdd (eV dvAcc2) (eC 1)
  have he3a : evalHExpr w R A Dc wm2 e3a = some (hp0 + 1) :=
    evalHExpr_add (emit_eV hm2_a2) (emit_eC h1_w) (by omega)
  obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
    evalMemStmt_hStore (addrE := e3a) (valE := s0E) (by omega) (by decide) (by omega)
      ⟨(dv200 h200), trivial⟩ hs0V hwm2_lt ⟨trivial, trivial⟩ hs0_2.1 he3a hs0_2.2
      (show hExprCost w e3a + hExprCost w s0E + 30 ≤ rem2 by simp [e3a, hExprCost] at *; omega)
  have hev23 := hMemStmt_seq_eq (by omega) hwm1_lt hev2 hev3
  have hevAll := hMemStmt_seq_eq (by omega) hwm hev1 hev23
  have hkeep3 : ∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 2 ≤ x) → wm3 x = wm1 x := fun x hx hdh =>
    (hfr3 x hx (by omega)).trans (hfr2 x hx (by omega))
  dsimp only [e3a, hExprCost] at hrem1 hrem2 hrem3
  refine ⟨wm3, rem3, hevAll, by omega,
    (hkeep3 dvS1OpsLen (by decide) (by dsimp only [dvS1OpsLen]; omega)).trans hv1_ol,
    (hkeep3 dvHeap (by decide) (by dsimp only [dvHeap]; omega)).trans hv1_hp,
    (hkeep3 _ (by omega) (by omega)).trans hv1_0, (hkeep3 _ (by omega) (by omega)).trans hv1_1,
    (hkeep3 _ (by omega) (by omega)).trans hv1_2, (hkeep3 _ (by omega) (by omega)).trans hv1_3,
    (hkeep3 _ (by omega) (by omega)).trans hv1_4, (hkeep3 _ (by omega) (by omega)).trans hv1_5,
    (hkeep3 _ (by omega) (by omega)).trans hv1_6,
    (hfr3 hp0 (by omega) (by omega)).trans hv2, hv3, fun x hx hnot hdis hdh => ?_⟩
  exact (hkeep3 x hx hdh).trans (hfr1 x hx hnot hdis)

lemma evalMemStmt_hPushOp2 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {opsPtr opsLen hp0 countVal tagVal o0Val s0Val o1Val s1Val : ℕ}
    (hOps200 : 200 ≤ opsPtr) (hDisj : opsPtr + 7 * (opsLen + 1) ≤ hp0)
    (hHpW : hp0 + 4 < 2 ^ w) (hOpsHalf : opsLen < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    {cE tE o0E s0E o1E s1E : HExpr} (hcD : cE.depth ≤ 31) (htD : tE.depth ≤ 31)
    (ho0D : o0E.depth ≤ 31) (hs0D : s0E.depth ≤ 31) (ho1D : o1E.depth ≤ 31) (hs1D : s1E.depth ≤ 31)
    (hcV : cE.VarsIn 32 (2 ^ w)) (htV : tE.VarsIn 32 (2 ^ w))
    (ho0V : o0E.VarsIn 32 (2 ^ w)) (hs0V : s0E.VarsIn 32 (2 ^ w))
    (ho1V : o1E.VarsIn 32 (2 ^ w)) (hs1V : s1E.VarsIn 32 (2 ^ w))
    (hce : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvTmp7 → wm' x = wm x) →
      cE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' cE = some countVal)
    (hte : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvTmp7 →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      tE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' tE = some tagVal)
    (ho0e : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → (x < hp0 ∨ hp0 + 4 ≤ x) →
        wm' x = wm x) →
      o0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' o0E = some o0Val)
    (hs0e : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → (x < hp0 ∨ hp0 + 4 ≤ x) →
        wm' x = wm x) →
      s0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s0E = some s0Val)
    (ho1e : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → (x < hp0 ∨ hp0 + 4 ≤ x) →
        wm' x = wm x) →
      o1E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' o1E = some o1Val)
    (hs1e : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → (x < hp0 ∨ hp0 + 4 ≤ x) →
        wm' x = wm x) →
      s1E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s1E = some s1Val)
    (hcVal : countVal < 2 ^ w) (htVal : tagVal < 2 ^ w)
    {rem : ℕ} (hrem : pushOpHdrCost w + 550 + hExprCost w cE + hExprCost w tE +
      hExprCost w o0E + hExprCost w s0E + hExprCost w o1E + hExprCost w s1E ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPushOp2 cE tE o0E s0E o1E s1E) wm om rem = some (wm', om, rem') ∧
      rem - (pushOpHdrCost w + 550 + hExprCost w cE + hExprCost w tE +
        hExprCost w o0E + hExprCost w s0E + hExprCost w o1E + hExprCost w s1E) ≤ rem' ∧
      wm' dvS1OpsLen = opsLen + 1 ∧ wm' dvHeap = hp0 + 4 ∧
      wm' (opsPtr + 7 * opsLen) = 0 ∧ wm' (opsPtr + 7 * opsLen + 1) = countVal ∧
      wm' (opsPtr + 7 * opsLen + 2) = 0 ∧ wm' (opsPtr + 7 * opsLen + 3) = tagVal ∧
      wm' (opsPtr + 7 * opsLen + 4) = 0 ∧ wm' (opsPtr + 7 * opsLen + 5) = 2 ∧
      wm' (opsPtr + 7 * opsLen + 6) = hp0 ∧
      wm' hp0 = o0Val ∧ wm' (hp0 + 1) = s0Val ∧
      wm' (hp0 + 2) = o1Val ∧ wm' (hp0 + 3) = s1Val ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
        (x < hp0 ∨ hp0 + 4 ≤ x) → wm' x = wm x) := by
  have h200 : 200 ≤ 2 ^ w := by omega
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h4_w : 4 < 2 ^ w := by calc 4 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h2w_half : 2 < 2 ^ (w - 1) := by
    calc 2 < 2 ^ 3 := by decide
      _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_ol, hv1_hp, hv1_a2, hv1_0, hv1_1, hv1_2, hv1_3, hv1_4,
      hv1_5, hv1_6, hfr1⟩ :=
    evalMemStmt_hPushOpHdr hw hOps200 hDisj hHpW hOpsHalf (by omega) hwm hOP hOL hHp
      (nE := eC 2) (nArgsVal := 2) (om := om) (rem := rem) hcD htD (by decide) hcV htV trivial hce
        hte
      (fun _ _ => ⟨trivial, emit_eC h2_w⟩) hcVal htVal h2_w
      (by simp only [hExprCost] at *; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have ho0_1 := ho0e wm1 fun x hx hnot hdis _ => hfr1 x hx hnot hdis
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hStore (addrE := eV dvAcc2) (valE := o0E) (by omega) (by decide) (by omega)
      (dv200 h200) ho0V hwm1_lt trivial ho0_1.1 (emit_eV hv1_a2) ho0_1.2
      (show hExprCost w (eV dvAcc2) + hExprCost w o0E + 30 ≤ rem1 by simp [hExprCost] at *; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have hs0_2 := hs0e wm2 fun x hx hnot hdis hdh =>
    (hfr2 x hx (by omega)).trans (hfr1 x hx hnot hdis)
  let e3a := eAdd (eV dvAcc2) (eC 1)
  have he3a : evalHExpr w R A Dc wm2 e3a = some (hp0 + 1) :=
    evalHExpr_add (emit_eV ((hfr2 dvAcc2 (by decide) (dvNeB (by omega))).trans hv1_a2))
      (emit_eC (by omega)) (by omega)
  obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
    evalMemStmt_hStore (addrE := e3a) (valE := s0E) (by omega) (by decide) (by omega)
      ⟨(dv200 h200), trivial⟩ hs0V hwm2_lt ⟨trivial, trivial⟩ hs0_2.1 he3a hs0_2.2
      (show hExprCost w e3a + hExprCost w s0E + 30 ≤ rem2 by simp [e3a, hExprCost] at *; omega)
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3
    hwm2_lt).2
  have hk3 : ∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 4 ≤ x) → wm3 x = wm1 x := fun x hx hdh =>
    (hfr3 x hx (by omega)).trans (hfr2 x hx (by omega))
  have ho1_3 := ho1e wm3 fun x hx hnot hdis hdh =>
    (hk3 x hx hdh).trans (hfr1 x hx hnot hdis)
  have hm3_a2 : wm3 dvAcc2 = hp0 :=
    (hk3 dvAcc2 (by decide) (Or.inl (by dsimp only [dvAcc2]; omega))).trans hv1_a2
  let e4a := eAdd (eV dvAcc2) (eC 2)
  have he4a : evalHExpr w R A Dc wm3 e4a = some (hp0 + 2) :=
    evalHExpr_add (emit_eV hm3_a2) (emit_eC h2_w) (by omega)
  obtain ⟨wm4, rem4, hev4, hrem4, hv4, hfr4⟩ :=
    evalMemStmt_hStore (addrE := e4a) (valE := o1E) (by omega) (by decide) (by omega)
      ⟨(dv200 h200), trivial⟩ ho1V hwm3_lt ⟨trivial, trivial⟩ ho1_3.1 he4a ho1_3.2
      (show hExprCost w e4a + hExprCost w o1E + 30 ≤ rem3 by
        simp [e3a, e4a, hExprCost] at *; omega)
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem3 _ wm3 om wm4 om rem4 hev4
    hwm3_lt).2
  have hs1_4 := hs1e wm4 fun x hx hnot hdis hdh =>
    (hfr4 x hx (by omega)).trans ((hk3 x hx hdh).trans (hfr1 x hx hnot hdis))
  let e5a := eAdd (eV dvAcc2) (eC 3)
  have he5a : evalHExpr w R A Dc wm4 e5a = some (hp0 + 3) :=
    evalHExpr_add (emit_eV ((hfr4 dvAcc2 (by decide) (dvNeB (by omega))).trans hm3_a2))
      (emit_eC (by omega)) (by omega)
  obtain ⟨wm5, rem5, hev5, hrem5, hv5, hfr5⟩ :=
    evalMemStmt_hStore (addrE := e5a) (valE := s1E) (by omega) (by decide) (by omega)
      ⟨(dv200 h200), trivial⟩ hs1V hwm4_lt ⟨trivial, trivial⟩ hs1_4.1 he5a hs1_4.2
      (show hExprCost w e5a + hExprCost w s1E + 30 ≤ rem4 by
        simp [e3a, e4a, e5a, hExprCost] at *; omega)
  have hev45 := hMemStmt_seq_eq (by omega) hwm3_lt hev4 hev5
  have hev35 := hMemStmt_seq_eq (by omega) hwm2_lt hev3 hev45
  have hev25 := hMemStmt_seq_eq (by omega) hwm1_lt hev2 hev35
  have hevAll := hMemStmt_seq_eq (by omega) hwm hev1 hev25
  have hkeep5 : ∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 4 ≤ x) → wm5 x = wm1 x := fun x hx hdh =>
    (hfr5 x hx (by omega)).trans ((hfr4 x hx (by omega)).trans (hk3 x hx hdh))
  dsimp only [e3a, e4a, e5a, hExprCost] at hrem1 hrem2 hrem3 hrem4 hrem5
  refine ⟨wm5, rem5, hevAll, by omega,
    (hkeep5 dvS1OpsLen (by decide) (by dsimp only [dvS1OpsLen]; omega)).trans hv1_ol,
    (hkeep5 dvHeap (by decide) (by dsimp only [dvHeap]; omega)).trans hv1_hp,
    (hkeep5 _ (by omega) (by omega)).trans hv1_0, (hkeep5 _ (by omega) (by omega)).trans hv1_1,
    (hkeep5 _ (by omega) (by omega)).trans hv1_2, (hkeep5 _ (by omega) (by omega)).trans hv1_3,
    (hkeep5 _ (by omega) (by omega)).trans hv1_4, (hkeep5 _ (by omega) (by omega)).trans hv1_5,
    (hkeep5 _ (by omega) (by omega)).trans hv1_6,
    (hfr5 hp0 (by omega) (by omega)).trans ((hfr4 hp0 (by omega) (by omega)).trans
      ((hfr3 hp0 (by omega) (by omega)).trans hv2)),
    (hfr5 (hp0 + 1) (by omega) (by omega)).trans ((hfr4 (hp0 + 1) (by omega) (by omega)).trans hv3),
    (hfr5 (hp0 + 2) (by omega) (by omega)).trans hv4, hv5, fun x hx hnot hdis hdh => ?_⟩
  exact (hkeep5 x hx hdh).trans (hfr1 x hx hnot hdis)

lemma hPushOp1_noStoreOut (c t o0 s0 : HExpr) : (hPushOp1 c t o0 s0).NoStoreOut = true :=
  MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact hPushOpHdr_noStoreOut _ _ _
    · exact hStore_noStoreOut _ _
    · exact hStore_noStoreOut _ _

lemma hPushOp2_noStoreOut (c t o0 s0 o1 s1 : HExpr) :
    (hPushOp2 c t o0 s0 o1 s1).NoStoreOut = true :=
  MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hPushOpHdr_noStoreOut _ _ _
    · exact hStore_noStoreOut _ _
    · exact hStore_noStoreOut _ _
    · exact hStore_noStoreOut _ _
    · exact hStore_noStoreOut _ _

def s1LocNIn : ℕ := 0
def s1LocPayMax : ℕ := 1
def s1LocCOff : ℕ := 2
def s1LocSOff : ℕ := 3
def s1LocPOff : ℕ := 4
def s1LocDOff : ℕ := 5
def s1LocZOff : ℕ := 6
def s1LocSelS : ℕ := 7
def s1LocSelCs : ℕ := 8
def s1LocSelSize : ℕ := 9
def s1LocSpay : ℕ := 10
def s1LocPayCs : ℕ := 11
def s1LocPaySize : ℕ := 12
def s1LocPadSize : ℕ := 13
def s1LocDemSrcOffPtr : ℕ := 14
def s1LocDemDstOffPtr : ℕ := 15
def s1LocSupSrcOffPtr : ℕ := 16
def s1LocSupDstOffPtr : ℕ := 17
def s1LocRefOff : ℕ := 18
def s1LocRSS : ℕ := 19
def s1LocRInc : ℕ := 20
def s1LocDSrcPtr : ℕ := 21
def s1LocDSrcLen : ℕ := 22
def s1LocDDstPtr : ℕ := 23
def s1LocDDstLen : ℕ := 24
def s1LocSSrcPtr : ℕ := 25
def s1LocSSrcLen : ℕ := 26
def s1LocSDstPtr : ℕ := 27
def s1LocSDstLen : ℕ := 28
def s1LocAgrPtr : ℕ := 29
def s1LocAgrLen : ℕ := 30
def s1LocRecSize : ℕ := 31
def s1LocTotal : ℕ := 32
def s1LocSize : ℕ := 33

noncomputable def s1MaxTotalCap {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S) (maxA maxWc : ℕ) : ℕ :=
  let depCap := E.C_d * (maxA + 1) * E.T.j₀
  let nInCap := 2 * Fintype.card N.I * maxA +
    2 * Fintype.card N.E * (depCap * (E.P.W.sm + E.P.W.Sm))
  let recSize := E.P.W.bj + E.P.W.bs + Fintype.card N.E * E.P.W.bS + Fintype.card N.E * E.P.W.ib
  let CS := pickCS (pickConstsOf E.T E.P.W.ib)
  let cntCap := depCap * maxWc * (CS + 2)
  let selCap := ((depCap + 1) * (depCap * E.P.W.sm + E.P.W.sm + 1) + E.P.W.sm) *
    (E.P.W.bs + 3)
  let payCap := 2 * Fintype.card N.E *
    (((depCap + 1) * (depCap * E.P.W.Sm + E.P.W.Sm + 1) + E.P.W.Sm) * (E.P.W.bS + 3))
  let padCap := 2 * Fintype.card N.I * ((depCap + 1) * E.P.W.dm)
  nInCap + depCap * recSize + cntCap + selCap + payCap + padCap + depCap * E.P.W.Sm + 64

structure S1EmitOK {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    (libOff w maxA maxWc : ℕ) : Prop where
  arith : S1ArithOK S E w maxA
  wc_le : ∀ d ≤ E.C_d * (maxA + 1) * E.T.j₀, S1Inst.cntWidth E.P d ≤ maxWc
  tot_half : s1MaxTotalCap S E maxA maxWc < 2 ^ (w - 1)
  libOff_lt : libOff + S1Inst.tagRec E.P + (S1Inst.recKeys E.T).length < 2 ^ w
  small_lt : E.P.W.arity (Fintype.card N.E) (Fintype.card N.I) + Fintype.card N.V +
    Fintype.card N.E + Fintype.card N.I + (gIList N E.T.KI).length +
    2 * E.P.W.bs + 2 * E.P.W.bS + E.P.W.sm + E.P.W.Sm +
    4 * (pickCS (pickConstsOf E.T E.P.W.ib) + 2) + Fintype.card N.E * E.P.W.ib +
    maxWc + 64 < 2 ^ (w - 1)

lemma s1Inst_total_le_cap {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {maxA maxWc : ℕ} (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (v : N.V)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := v, Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    I.total + 64 ≤ s1MaxTotalCap S E maxA maxWc := by
  intro I
  have hMaxDem : maxDem N a ≤ maxA := Finset.sup_le fun i _ => haLe i
  have hDepCap : detDepth E.T a ≤ E.C_d * (maxA + 1) * E.T.j₀ :=
    ((E.hC_d a).trans (Nat.mul_le_mul_left _ (by omega))).trans
      (Nat.le_mul_of_pos_right _ E.T.hj₀)
  have hSegDem : ∀ ls : List N.I, ls.Nodup → segTotal a ls ≤ Fintype.card N.I * maxA := by
    intro ls hnd
    have hsum : segTotal a ls ≤ ls.length * maxA := by
      clear hnd; dsimp only [segTotal]
      induction ls with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
        have := haLe x; omega
    have hlen : ls.length ≤ Fintype.card N.I := by
      have := List.Nodup.length_le_card hnd; simpa using this
    exact hsum.trans (Nat.mul_le_mul_right _ hlen)
  have hPayMax : I.payMax ≤ detDepth E.T a * E.P.W.Sm :=
    Finset.sup_le fun e _ => hAdm.2 e
  have hSegSup : ∀ ls : List N.E, ls.Nodup →
      segTotal (fun e => valS + valSep e) ls ≤
        Fintype.card N.E * (detDepth E.T a * (E.P.W.sm + E.P.W.Sm)) := by
    intro ls hnd
    have hpt : ∀ e, valS + valSep e ≤ detDepth E.T a * (E.P.W.sm + E.P.W.Sm) := fun e => by
      have h1 := hAdm.1; have h2 := hAdm.2 e; rw [Nat.mul_add]; omega
    have hsum : segTotal (fun e => valS + valSep e) ls ≤
        ls.length * (detDepth E.T a * (E.P.W.sm + E.P.W.Sm)) := by
      clear hnd; dsimp only [segTotal]
      induction ls with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
        have := hpt x; omega
    have hlen : ls.length ≤ Fintype.card N.E := by
      have := List.Nodup.length_le_card hnd; simpa using this
    exact hsum.trans (Nat.mul_le_mul_right _ hlen)
  have hnIn_le : I.nIn ≤ 2 * Fintype.card N.I * maxA +
      2 * Fintype.card N.E * (E.C_d * (maxA + 1) * E.T.j₀ * (E.P.W.sm + E.P.W.Sm)) := by
    dsimp only [S1Inst.nIn, incNumIn]
    have h1 := hSegDem (incDemSrc N v) (incDemSrc_nodup N v)
    have h2 := hSegDem (incDemDst N v) (incDemDst_nodup N v)
    have h3 := hSegSup (incSupSrc N v) (incSupSrc_nodup N v)
    have h4 := hSegSup (incSupDst N v) (incSupDst_nodup N v)
    have h5 : detDepth E.T a * (E.P.W.sm + E.P.W.Sm) ≤
        E.C_d * (maxA + 1) * E.T.j₀ * (E.P.W.sm + E.P.W.Sm) :=
      Nat.mul_le_mul_right _ hDepCap
    have h6 := Nat.mul_le_mul_left (Fintype.card N.E) h5
    simp only [Nat.two_mul, Nat.add_mul]
    have hI : I.a = a := rfl; have hIt : I.ι = (valS, valSep) := rfl; rw [hI, hIt]
    have h12 : segTotal a (incDemSrc N v) + segTotal a (incDemDst N v) ≤
        Fintype.card N.I * maxA + Fintype.card N.I * maxA := by omega
    have h34 : segTotal (fun e => valS + valSep e) (incSupSrc N v) +
        segTotal (fun e => valS + valSep e) (incSupDst N v) ≤
        Fintype.card N.E * (E.C_d * (maxA + 1) * E.T.j₀ * (E.P.W.sm + E.P.W.Sm)) +
        Fintype.card N.E * (E.C_d * (maxA + 1) * E.T.j₀ * (E.P.W.sm + E.P.W.Sm)) := by omega
    dsimp only [I]; omega
  have hCnt_le : I.cntSize ≤
      E.C_d * (maxA + 1) * E.T.j₀ * maxWc * (pickCS (pickConstsOf E.T E.P.W.ib) + 2) := by
    dsimp only [S1Inst.cntSize, S1Inst.CS, S1Inst.cc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hDepCap hwc)
  have hSel_le : I.selGrid.size ≤
      ((E.C_d * (maxA + 1) * E.T.j₀ + 1) *
        (E.C_d * (maxA + 1) * E.T.j₀ * E.P.W.sm + E.P.W.sm + 1) + E.P.W.sm) *
        (E.P.W.bs + 3) := by
    dsimp only [GridParams.size, GridParams.cs, S1Inst.selGrid]
    refine Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right
      hDepCap 1) ?_) _)
    have := Nat.mul_le_mul_right E.P.W.sm hDepCap
    have := hAdm.1
    dsimp only [I]; omega
  have hPay_le : I.paySize ≤
      ((E.C_d * (maxA + 1) * E.T.j₀ + 1) *
        (E.C_d * (maxA + 1) * E.T.j₀ * E.P.W.Sm + E.P.W.Sm + 1) + E.P.W.Sm) *
        (E.P.W.bS + 3) := by
    dsimp only [S1Inst.paySize, S1Inst.Spay]
    refine Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right
      hDepCap 1) ?_) _)
    have := Nat.mul_le_mul_right E.P.W.Sm hDepCap
    have hpm : I.payMax ≤ detDepth E.T a * E.P.W.Sm := hPayMax
    change I.payMax + E.P.W.Sm + 1 ≤ _; omega
  have hPad_le : I.padSize ≤ (E.C_d * (maxA + 1) * E.T.j₀ + 1) * E.P.W.dm := by
    dsimp only [S1Inst.padSize]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hDepCap 1)
  have hz_le : I.payMax ≤ E.C_d * (maxA + 1) * E.T.j₀ * E.P.W.Sm :=
    hPayMax.trans (Nat.mul_le_mul_right _ hDepCap)
  have hRec_le : I.depth * I.recSize ≤ E.C_d * (maxA + 1) * E.T.j₀ *
      (E.P.W.bj + E.P.W.bs + Fintype.card N.E * E.P.W.bS + Fintype.card N.E * E.P.W.ib) :=
    Nat.mul_le_mul_right _ hDepCap
  have h2Pay := Nat.mul_le_mul_left (2 * Fintype.card N.E) hPay_le
  have h2Pad := Nat.mul_le_mul_left (2 * Fintype.card N.I) hPad_le
  dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff, S1Inst.cOff,
    S1Inst.nE, S1Inst.nI, s1MaxTotalCap]
  have hId : I.depth = detDepth E.T a := rfl
  omega

lemma segOff_getElem_eq_take_sum {α : Type*} [DecidableEq α] (w : α → ℕ) :
    ∀ (ls : List α), ls.Nodup → ∀ (k : ℕ) (hk : k < ls.length),
      segOff w ls (ls[k]'hk) = ((ls.take k).map w).sum
  | [], _, k, hk => by simp at hk
  | x :: xs, hnd, 0, hk => by simp [segOff]
  | x :: xs, hnd, k + 1, hk => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hk' : k < xs.length := by simp only [List.length_cons] at hk; omega
    have hne : xs[k]'hk' ≠ x := fun he => hx (he ▸ List.getElem_mem hk')
    simp only [List.getElem_cons_succ, segOff, if_neg hne, List.take_succ_cons, List.map_cons,
      List.sum_cons]
    rw [segOff_getElem_eq_take_sum w xs hnd' k hk']

lemma segOff_not_mem_eq_total {α : Type*} [DecidableEq α] (w : α → ℕ) :
    ∀ (ls : List α) (y : α), y ∉ ls → segOff w ls y = segTotal w ls
  | [], _, _ => rfl
  | x :: xs, y, hnot => by
    have hne : y ≠ x := fun he => hnot (by simp [he])
    have hnot' : y ∉ xs := fun hy => hnot (by simp [hy])
    simp only [segOff, if_neg hne, segTotal, List.map_cons, List.sum_cons]
    rw [segOff_not_mem_eq_total w xs y hnot']; rfl

/-- Shared loop computing `segOff` for one segment (`demSrc`, `demDst`, `supSrc`, `supDst`)
into heap array `s1Loc[arrPtrLoc]` while accumulating `dvAcc1`. -/
def hS1CompSegOff (arrPtrLoc listPtrLoc listLenLoc nOff incOff sideVal : ℕ)
    (srcArrE extraE : HExpr) : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eLoad (eAdd (eV dvScore0) (eC arrPtrLoc))),
      hAssign dvTmp2 (eLoad (eAdd (eV dvTblPtr) (eC nOff))),
      hAssign dvTmp3 (eLoad (eAdd (eV dvScore0) (eC listPtrLoc))),
      hAssign dvTmp4 (eLoad (eAdd (eV dvScore0) (eC listLenLoc))),
      hForRange dvI dvIBnd (eC 0) (eV dvTmp4)
        (mSeqList
          [ hAssign dvTmp5 (eLoad (eAdd (eV dvTmp3) (eV dvI))),
            hStore (eAdd (eV dvTmp1) (eV dvTmp5)) (eV dvAcc1),
            hAssign dvAcc1
              (eAdd (eV dvAcc1) (eAdd extraE (eLoad (eAdd srcArrE (eV dvTmp5))))) ]),
      hAssign dvTmp3 (eAdd (eLoad (eAdd (eV dvTblPtr) (eC incOff)))
        (eMul (eC 2) (eMul (eV dvS1Vert) (eV dvTmp2)))),
      hForRange dvI dvIBnd (eC 0) (eV dvTmp2)
        (hIfZero (eLoad (eAdd (eV dvTmp3) (eAdd (eMul (eC 2) (eV dvI)) (eC sideVal))))
          (hStore (eAdd (eV dvTmp1) (eV dvI)) (eV dvAcc1)) .nop) ]

lemma hS1CompSegOff_allSlotsLt (w aLoc lLoc lenLoc nOff iOff sv : ℕ)
    (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) {sE exE : HExpr}
    (hsD : sE.depth ≤ 28) (hxD : exE.depth ≤ 28)
    (hsV : sE.VarsIn 32 (2 ^ w)) (hxV : exE.VarsIn 32 (2 ^ w)) :
    (hS1CompSegOff aLoc lLoc lenLoc nOff iOff sv sE exE).AllSlotsLt (2 ^ w) := by
  dsimp only [hS1CompSegOff]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by simp [HExpr.depth])
      ⟨(dv200 h200), trivial⟩
  · exact hAssign_allSlotsLt w dvTmp2 _ (dvLt h200) h32 (by simp [HExpr.depth])
      ⟨(dv200 h200), trivial⟩
  · exact hAssign_allSlotsLt w dvTmp3 _ (dvLt h200) h32 (by simp [HExpr.depth])
      ⟨(dv200 h200), trivial⟩
  · exact hAssign_allSlotsLt w dvTmp4 _ (dvLt h200) h32 (by simp [HExpr.depth])
      ⟨(dv200 h200), trivial⟩
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32 (dv200 h200) (dvLt h200)
      (by decide) (by decide) trivial (dv200 h200) ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp5 _ (dvLt h200) h32 (by decide)
        ⟨(dv200 h200), (dv200 h200)⟩
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
        ⟨(dv200 h200), (dv200 h200)⟩ (dv200 h200)
    · have hdp : (eAdd (eV dvAcc1) (eAdd exE (eLoad (eAdd sE (eV dvTmp5))))).depth ≤ 32 := by
        simp only [HExpr.depth]; omega
      exact hAssign_allSlotsLt w dvAcc1 _ (dvLt h200) h32 hdp
        ⟨(dv200 h200), ⟨hxV, ⟨hsV, (dv200 h200)⟩⟩⟩
  · exact hAssign_allSlotsLt w dvTmp3 _ (dvLt h200) h32 (by simp [HExpr.depth])
      ⟨⟨(dv200 h200), trivial⟩, ⟨trivial, ⟨(dv200 h200), (dv200 h200)⟩⟩⟩
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32 (dv200 h200) (dvLt h200)
      (by decide) (by decide) trivial (dv200 h200) ?_
    exact hIfZero_allSlotsLt w _ _ _ h32 (by simp [HExpr.depth])
      ⟨(dv200 h200), ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩
      (hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
        ⟨(dv200 h200), (dv200 h200)⟩ (dv200 h200))
      trivial

lemma hS1CompSegOff_maxConst {Bnd aLoc lLoc lenLoc nOff iOff sv : ℕ}
    (ha : aLoc < Bnd) (hl : lLoc < Bnd) (hlen : lenLoc < Bnd) (hn : nOff < Bnd)
    (hi : iOff < Bnd) (hsv : sv < Bnd) (h2 : 2 < Bnd) {sE exE : HExpr}
    (hs : sE.maxConst < Bnd) (hx : exE.maxConst < Bnd) :
    (hS1CompSegOff aLoc lLoc lenLoc nOff iOff sv sE exE).maxConst < Bnd := by
  dsimp only [hS1CompSegOff]
  refine mSeqList_maxConst_lt _ (by omega) fun s hsm => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
  rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hForRange_maxConst]
    have hbody : (mSeqList [hAssign dvTmp5 (eLoad (eAdd (eV dvTmp3) (eV dvI))),
        hStore (eAdd (eV dvTmp1) (eV dvTmp5)) (eV dvAcc1),
        hAssign dvAcc1 (eAdd (eV dvAcc1) (eAdd exE (eLoad (eAdd sE (eV dvTmp5)))))]).maxConst <
        Bnd := by
      refine mSeqList_maxConst_lt _ (by omega) fun s' hs' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl <;>
        simp only [hAssign_maxConst, hStore_maxConst, HExpr.maxConst] <;> omega
    simp only [HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hForRange_maxConst]
    simp only [hIfZero_maxConst, hStore_maxConst, MemStmt.maxConst, HExpr.maxConst]
    omega

private lemma hS1CompSegOff_for2 {α : Type*} [DecidableEq α]
    {w R A u : ℕ} {Dc wm6 om : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    (h1_w : 1 < 2 ^ w) (h2_w : 2 < 2 ^ w)
    (Ncard : ℕ) (eIdx : α ≃ Fin Ncard) (ls : List α) (hnd : ls.Nodup)
    (wFn : α → ℕ) (arrPtr incPtr baseCur sv : ℕ)
    (hArr200 : 200 ≤ arrPtr) (hArrW : arrPtr + Ncard < 2 ^ w)
    (hNW : Ncard < 2 ^ (w - 1)) (hInc200 : 200 ≤ incPtr) (hIncW : incPtr + 2 * Ncard < 2 ^ w)
    (hIncDisj : ∀ j < 2 * Ncard, incPtr + j < arrPtr ∨ arrPtr + Ncard ≤ incPtr + j)
    (hIncVals : ∀ i : Fin Ncard,
      wm6 (incPtr + 2 * i.val + sv) = (if eIdx.symm i ∈ ls then 1 else 0))
    (hsv : sv < 2) (hwm6_lt : ∀ x, wm6 x < 2 ^ w)
    (hm6_t1 : wm6 dvTmp1 = arrPtr) (hm6_t2 : wm6 dvTmp2 = Ncard)
    (hv6 : wm6 dvTmp3 = incPtr) (hm6_a1 : wm6 dvAcc1 = baseCur + segTotal wFn ls)
    (hm6_arr : ∀ j : Fin ls.length,
      wm6 (arrPtr + (eIdx ls[j.val] : ℕ)) = baseCur + ((ls.take j.val).map wFn).sum)
    {rem6 : ℕ} (hrem6 : (18 + 24) + (24 + 24) + (Ncard * (66 * w + 500 + 174) + 36) ≤ rem6) :
    ∃ wm7 rem7,
      evalMemStmt w R A u Dc
        (hForRange dvI dvIBnd (eC 0) (eV dvTmp2)
          (hIfZero (eLoad (eAdd (eV dvTmp3) (eAdd (eMul (eC 2) (eV dvI)) (eC sv))))
            (hStore (eAdd (eV dvTmp1) (eV dvI)) (eV dvAcc1)) .nop))
        wm6 om rem6 = some (wm7, om, rem7) ∧
      rem6 - ((18 + 24) + (24 + 24) + (Ncard * (66 * w + 500 + 174) + 36)) ≤ rem7 ∧
      wm7 dvAcc1 = baseCur + segTotal wFn ls ∧
      (∀ i : Fin Ncard, wm7 (arrPtr + i.val) = baseCur + segOff wFn ls (eIdx.symm i)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd] → (x < arrPtr ∨ arrPtr + Ncard ≤ x) →
        wm7 x = wm6 x) := by
  have _ := h1_w
  let kept2 : List ℕ := [dvI, dvIBnd]
  let Inv2 : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ Ncard ∧ wm' dvIBnd = Ncard ∧ wm' dvI = Ncard - n ∧
    (∀ i : Fin Ncard, i.val < Ncard - n →
      wm' (arrPtr + i.val) = baseCur + segOff wFn ls (eIdx.symm i)) ∧
    (∀ j : Fin ls.length, (eIdx ls[j.val] : ℕ) ≥ Ncard - n →
      wm' (arrPtr + (eIdx (ls[j.val]'(by omega)) : ℕ)) =
        baseCur + ((ls.take j.val).map wFn).sum) ∧
    (∀ x, 32 ≤ x → x ∉ kept2 → (x < arrPtr ∨ arrPtr + Ncard ≤ x) → wm' x = wm6 x)
  have hInv2_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv2 n w1 → Inv2 n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, hdn, hmem, hoth⟩
    refine ⟨hn, (heq dvIBnd (by decide)).symm.trans hb, (heq dvI (by decide)).symm.trans hi,
      fun i hi' => (heq _ (by omega)).symm.trans (hdn i hi'),
      fun j hj => (heq _ (by omega)).symm.trans (hmem j hj),
      fun x hx hnot hdis => (heq x hx).symm.trans (hoth x hx hnot hdis)⟩
  have hInv2_init : ∀ w7, (∀ x, 32 ≤ x → w7 x =
      Function.update (Function.update wm6 dvI 0) dvIBnd Ncard x) →
      Inv2 (Ncard - 0) w7 := by
    intro w7 h7
    refine ⟨le_rfl, ?_, ?_, fun i hi => by omega, fun j _ => ?_, fun x hx hnot _ => ?_⟩
    · rw [h7 dvIBnd (by decide), Function.update_self]
    · rw [h7 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [h7 _ (by omega), Function.update_of_ne (by dsimp only [dvIBnd]; omega),
        Function.update_of_ne (by dsimp only [dvI]; omega)]
      exact hm6_arr j
    · have hnb : x ≠ dvIBnd := fun h => hnot (by simp [kept2, h])
      have hni : x ≠ dvI := fun h => hnot (by simp [kept2, h])
      rw [h7 x hx, Function.update_of_ne hnb, Function.update_of_ne hni]
  have hInv2_lo : ∀ n w', Inv2 n w' → w' dvIBnd = Ncard ∧ w' dvI = Ncard - n ∧
      (0 < n → w' dvI < Ncard) := fun n w' ⟨hn, hb, hi, _, _, _⟩ => ⟨hb, hi, fun h0 => by omega⟩
  have hStep2 : ∀ n wm' om' rem', 0 < n → Inv2 n wm' → (∀ x, wm' x < 2 ^ w) →
      66 * w + 500 ≤ rem' →
      ∃ wmB omB remB,
        evalMemStmt w R A u Dc
          (hIfZero (eLoad (eAdd (eV dvTmp3) (eAdd (eMul (eC 2) (eV dvI)) (eC sv))))
            (hStore (eAdd (eV dvTmp1) (eV dvI)) (eV dvAcc1)) .nop)
          wm' om' rem' = some (wmB, omB, remB) ∧
        rem' - (66 * w + 500) ≤ remB ∧
        wmB dvI = wm' dvI ∧ wmB dvIBnd = wm' dvIBnd ∧
        Inv2 (n - 1) (Function.update wmB dvI (wm' dvI + 1)) := by
    intro n wm' om' rem' hn ⟨hn_le, hb', hi', hdn', hmem', hoth'⟩ hwm' hrem'
    let i := Ncard - n
    have hi_lt : i < Ncard := by omega
    have h2i_lt : 2 * i + sv < 2 * Ncard := by omega
    have hid := hIncDisj (2 * i + sv) h2i_lt
    have hm'_t3 : wm' dvTmp3 = incPtr :=
      (hoth' dvTmp3 (by decide) (by decide) (by dsimp only [dvTmp3]; omega)).trans hv6
    have hm'_inc : wm' (incPtr + 2 * i + sv) = (if eIdx.symm ⟨i, hi_lt⟩ ∈ ls then 1 else 0) := by
      have h1 : incPtr + 2 * i + sv = incPtr + (2 * i + sv) := by omega
      rw [h1]
      exact (hoth' _ (by omega) (not_mem_of_200 (by decide) (by omega)) hid).trans
        (by rw [← h1]; exact hIncVals ⟨i, hi_lt⟩)
    let eCnd := eLoad (eAdd (eV dvTmp3) (eAdd (eMul (eC 2) (eV dvI)) (eC sv)))
    have he_in : evalHExpr w R A Dc wm'
        (eAdd (eV dvTmp3) (eAdd (eMul (eC 2) (eV dvI)) (eC sv))) =
        some (incPtr + 2 * i + sv) := by
      rw [Nat.add_assoc]
      exact evalHExpr_add (emit_eV hm'_t3) (evalHExpr_add
        (evalHExpr_mul (emit_eC h2_w) (emit_eV hi') (by omega) (lt_trans hi_lt hNW))
        (emit_eC (by omega)) (by omega)) (by omega)
    have hl_in : eCnd.LoadsGe 32 w R A Dc wm' :=
      ⟨⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩, incPtr + 2 * i + sv, he_in, by omega⟩
    have he_cnd : evalHExpr w R A Dc wm' eCnd =
        some (if eIdx.symm ⟨i, hi_lt⟩ ∈ ls then 1 else 0) := by
      exact (evalHExpr_load he_in).trans (by rw [hm'_inc])
    obtain ⟨wmZ, remZ, hevZ, hremZ, hwmZ_lt, hfrZ⟩ :=
      hRun_hIfZero (e := eCnd) (sThen := hStore (eAdd (eV dvTmp1) (eV dvI)) (eV dvAcc1))
        (sElse := .nop) (om := om') (rem := rem') (by omega) (by simp [eCnd, HExpr.depth])
        ⟨(dv200 h200), ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩ hwm' hl_in he_cnd
        (by dsimp only [eCnd, hExprCost]; omega)
    by_cases hmem : eIdx.symm ⟨i, hi_lt⟩ ∈ ls
    · have hcnd_nz : (if eIdx.symm ⟨i, hi_lt⟩ ∈ ls then 1 else 0) ≠ 0 := by simp [hmem]
      rw [if_neg hcnd_nz] at hevZ
      have hevB : evalMemStmt w R A u Dc
          (hIfZero (eLoad (eAdd (eV dvTmp3) (eAdd (eMul (eC 2) (eV dvI)) (eC sv))))
            (hStore (eAdd (eV dvTmp1) (eV dvI)) (eV dvAcc1)) .nop)
          wm' om' rem' = some (wmZ, om', remZ) := by
        rw [hevZ]; simp [evalMemStmt]
      have hm'_i_val : wmZ (arrPtr + i) = baseCur + segOff wFn ls (eIdx.symm ⟨i, hi_lt⟩) := by
        obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hmem
        have hk_eq : (eIdx ls[k] : ℕ) = i := by
          have := congrArg (fun x => (eIdx x : ℕ)) hke
          simpa using this
        have hk_ge : (eIdx ls[k] : ℕ) ≥ i := by omega
        have hval := hmem' ⟨k, hk⟩ hk_ge
        rw [hk_eq] at hval
        rw [hfrZ _ (by omega), hval, ← hke, segOff_getElem_eq_take_sum wFn ls hnd k hk]
      dsimp only [eCnd, hExprCost] at hremZ
      refine ⟨wmZ, om', remZ, hevB, by omega,
        (hfrZ dvI (by decide)), (hfrZ dvIBnd (by decide)),
        ⟨by omega, ?_, ?_, fun i' hi' => ?_, fun j hj => ?_, fun x hx hnot hdis => ?_⟩⟩
      · rw [Function.update_of_ne (by decide), hfrZ dvIBnd (by decide)]; exact hb'
      · rw [Function.update_self, hi']; omega
      · rw [Function.update_of_ne (by dsimp only [dvI]; omega)]
        rcases Nat.lt_or_eq_of_le (by omega : i'.val ≤ i) with hlt | heq
        · rw [hfrZ _ (by omega)]; exact hdn' i' (by omega)
        · have hfi : i' = ⟨i, hi_lt⟩ := Fin.ext heq
          rw [hfi]; exact hm'_i_val
      · rw [Function.update_of_ne (by dsimp only [dvI]; omega), hfrZ _ (by omega)]
        exact hmem' j (by omega)
      · rw [Function.update_of_ne (fun h => hnot (by simp [kept2, h])), hfrZ x hx]
        exact hoth' x hx hnot hdis
    · have hcnd_z : (if eIdx.symm ⟨i, hi_lt⟩ ∈ ls then 1 else 0) = 0 := by simp [hmem]
      rw [if_pos hcnd_z] at hevZ
      have hmZ_t1 : wmZ dvTmp1 = arrPtr := (hfrZ dvTmp1 (by decide)).trans
        ((hoth' dvTmp1 (by decide) (by decide) (by dsimp only [dvTmp1]; omega)).trans hm6_t1)
      have hmZ_i : wmZ dvI = i := (hfrZ dvI (by decide)).trans hi'
      have hmZ_a1 : wmZ dvAcc1 = baseCur + segTotal wFn ls := (hfrZ dvAcc1 (by decide)).trans
        ((hoth' dvAcc1 (by decide) (by decide) (by dsimp only [dvAcc1]; omega)).trans hm6_a1)
      have heS : evalHExpr w R A Dc wmZ (eAdd (eV dvTmp1) (eV dvI)) = some (arrPtr + i) :=
        evalHExpr_add (emit_eV hmZ_t1) (emit_eV hmZ_i) (by omega)
      obtain ⟨wmS, remS, hevS, hremS, hvS, hfrS⟩ :=
        evalMemStmt_hStore (addrE := eAdd (eV dvTmp1) (eV dvI)) (valE := eV dvAcc1) (om := om') (rem
          := remZ)
          (by omega) (by decide) (by decide) ⟨(dv200 h200), (dv200 h200)⟩ (dv200 h200)
          hwmZ_lt ⟨trivial, trivial⟩ trivial heS (emit_eV hmZ_a1)
          (by dsimp only [eCnd, hExprCost] at hremZ ⊢; omega)
      dsimp only [eCnd, hExprCost] at hremS hremZ
      refine ⟨wmS, om', remS, hevZ.trans hevS, by omega,
        (hfrS dvI (by decide) (by dsimp only [dvI]; omega)).trans (hfrZ dvI (by decide)),
        (hfrS dvIBnd (by decide) (by dsimp only [dvIBnd]; omega)).trans (hfrZ dvIBnd (by decide)),
        ⟨by omega, ?_, ?_, fun i' hi' => ?_, fun j hj => ?_, fun x hx hnot hdis => ?_⟩⟩
      · rw [Function.update_of_ne (by decide)]
        exact (hfrS dvIBnd (by decide) (by dsimp only [dvIBnd]; omega)).trans
          ((hfrZ dvIBnd (by decide)).trans hb')
      · rw [Function.update_self, hi']; omega
      · rw [Function.update_of_ne (by dsimp only [dvI]; omega)]
        rcases Nat.lt_or_eq_of_le (by omega : i'.val ≤ i) with hlt | heq
        · exact (hfrS _ (by omega) (by omega)).trans ((hfrZ _ (by omega)).trans (hdn' i' (by
          omega)))
        · have hfi : i' = ⟨i, hi_lt⟩ := Fin.ext heq
          rw [hfi, hvS, segOff_not_mem_eq_total wFn ls _ hmem]
      · rw [Function.update_of_ne (by dsimp only [dvI]; omega)]
        have hne_i : (eIdx (ls[j.val]'j.isLt) : ℕ) ≠ i := by
          intro he
          have h1 : ls[j.val]'j.isLt = eIdx.symm ⟨i, hi_lt⟩ :=
            (eIdx.symm_apply_eq.mpr (Fin.ext he).symm).symm
          exact hmem (h1 ▸ List.getElem_mem j.isLt)
        exact (hfrS _ (by omega) (by omega)).trans ((hfrZ _ (by omega)).trans (hmem' j (by omega)))
      · rw [Function.update_of_ne (fun h => hnot (by simp [kept2, h]))]
        exact (hfrS x hx (by omega)).trans ((hfrZ x hx).trans (hoth' x hx hnot hdis))
  have hlo2 : evalHExpr w R A Dc wm6 (eC 0) = some 0 := by simp [evalHExpr, ramWordMask]
  have hhi2 : ∀ wm7, (∀ x, 32 ≤ x → x ≠ dvI → wm7 x = wm6 x) →
      (eV dvTmp2).LoadsGe 32 w R A Dc wm7 ∧ evalHExpr w R A Dc wm7 (eV dvTmp2) = some Ncard :=
    fun wm7 h7 => ⟨trivial, by simp [evalHExpr, (h7 dvTmp2 (by decide) (by decide)).trans hm6_t2]⟩
  obtain ⟨wm7, om7, rem7, hev7, hrem7, hIF7⟩ :=
    evalMemStmt_hForRange_run (by omega) dvI dvIBnd (dv200 h200) (dv200 h200)
      (by decide) (eC 0) (eV dvTmp2) _ (66 * w + 500) (by decide) (by decide) trivial (dv200 h200)
      wm6 om rem6 0 Ncard hwm6_lt trivial hlo2 hhi2 (Nat.zero_le _) (by omega) Inv2 hInv2_fr
      hInv2_init hInv2_lo hStep2 (by rw [Nat.sub_zero]; dsimp only [hExprCost]; omega)
  have hom7 : om7 = om :=
    evalMemStmt_hForRange_om_eq (by omega)
      (hIfZero_noStoreOut _ (hStore_noStoreOut _ _) rfl) hev7
  rw [hom7] at hev7
  rcases hIF7 with ⟨_, _, _, hdn7, _, hoth7⟩
  refine ⟨wm7, rem7, hev7, by rw [Nat.sub_zero] at hrem7; dsimp only [hExprCost] at hrem7; exact
    hrem7,
    (hoth7 dvAcc1 (by decide) (by decide) (by dsimp only [dvAcc1]; omega)).trans hm6_a1,
    fun i => hdn7 i (by omega), hoth7⟩

private lemma hS1CompSegOff_for1 {α : Type*}
    {w R A u srcArrSlot : ℕ} {Dc wm wm4 om : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    (Ncard : ℕ) (eIdx : α ≃ Fin Ncard) (ls : List α) (hnd : ls.Nodup)
    (wFn : α → ℕ) (arrPtr listPtr srcPtr baseCur : ℕ)
    (hArr200 : 200 ≤ arrPtr) (hArrW : arrPtr + Ncard < 2 ^ w)
    (hListDisj : ∀ k < ls.length, (listPtr + k < arrPtr ∨ arrPtr + Ncard ≤ listPtr + k) ∧
      200 ≤ listPtr + k)
    (hListW : listPtr + ls.length < 2 ^ w)
    (hsVar : 32 ≤ srcArrSlot ∧ srcArrSlot < 200)
    {extraVal : ℕ} {extraE : HExpr} (hxD : extraE.depth ≤ 28) (hxV : extraE.VarsIn 32 (2 ^ w))
    (hxe : ∀ wm', (∀ x, 32 ≤ x →
        x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvAcc1] →
        (x < arrPtr ∨ arrPtr + Ncard ≤ x) → wm' x = wm x) →
      extraE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' extraE = some extraVal)
    (hSrcDisj : srcArrSlot ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvAcc1])
    (hSrcPtr : wm srcArrSlot = srcPtr)
    (hSrcRange : ∀ i < Ncard, 200 ≤ srcPtr + i ∧ srcPtr + i < 2 ^ w ∧
      (srcPtr + i < arrPtr ∨ arrPtr + Ncard ≤ srcPtr + i))
    (hwSrc : ∀ i : Fin Ncard, wm (srcPtr + i.val) + extraVal = wFn (eIdx.symm i))
    (hTotW : baseCur + segTotal wFn ls < 2 ^ w)
    (hListVals : ∀ k : Fin ls.length, wm (listPtr + k.val) = (eIdx ls[k.val] : ℕ))
    (hAcc1 : wm dvAcc1 = baseCur)
    (hwm4_lt : ∀ x, wm4 x < 2 ^ w)
    (hk4 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4] → wm4 x = wm x)
    (hm4_t1 : wm4 dvTmp1 = arrPtr) (hm4_t3 : wm4 dvTmp3 = listPtr) (hv4 : wm4 dvTmp4 = ls.length)
    (hLenW : ls.length < 2 ^ w)
    {rem4 : ℕ} (hrem4 : (18 + 24) + (24 + 24) +
      (ls.length * (600 + hExprCost w extraE + 174) + 36) ≤ rem4) :
    ∃ wm5 rem5,
      evalMemStmt w R A u Dc
        (hForRange dvI dvIBnd (eC 0) (eV dvTmp4)
          (mSeqList
            [ hAssign dvTmp5 (eLoad (eAdd (eV dvTmp3) (eV dvI))),
              hStore (eAdd (eV dvTmp1) (eV dvTmp5)) (eV dvAcc1),
              hAssign dvAcc1
                (eAdd (eV dvAcc1) (eAdd extraE (eLoad (eAdd (eV srcArrSlot) (eV dvTmp5))))) ]))
        wm4 om rem4 = some (wm5, om, rem5) ∧
      rem4 - ((18 + 24) + (24 + 24) +
        (ls.length * (600 + hExprCost w extraE + 174) + 36)) ≤ rem5 ∧
      wm5 dvAcc1 = baseCur + segTotal wFn ls ∧
      (∀ j : Fin ls.length,
        wm5 (arrPtr + (eIdx ls[j.val] : ℕ)) = baseCur + ((ls.take j.val).map wFn).sum) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp5, dvAcc1] → (x < arrPtr ∨ arrPtr + Ncard ≤ x) →
        wm5 x = wm4 x) := by
  let kept1 : List ℕ := [dvI, dvIBnd, dvTmp5, dvAcc1]
  let Inv1 : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ ls.length ∧ wm' dvIBnd = ls.length ∧ wm' dvI = ls.length - n ∧
    wm' dvAcc1 = baseCur + ((ls.take (ls.length - n)).map wFn).sum ∧
    (∀ j : Fin (ls.length - n),
      wm' (arrPtr + (eIdx (ls[j.val]'(by omega)) : ℕ)) =
        baseCur + ((ls.take j.val).map wFn).sum) ∧
    (∀ x, 32 ≤ x → x ∉ kept1 → (x < arrPtr ∨ arrPtr + Ncard ≤ x) → wm' x = wm4 x)
  have hInv1_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv1 n w1 → Inv1 n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, ha1, harr, hoth⟩
    refine ⟨hn, (heq dvIBnd (by decide)).symm.trans hb, (heq dvI (by decide)).symm.trans hi,
      (heq dvAcc1 (by decide)).symm.trans ha1, fun j => ?_, fun x hx hnot hdis => ?_⟩
    · rw [← heq _ (by omega)]; exact harr j
    · rw [← heq x hx]; exact hoth x hx hnot hdis
  have hInv1_init : ∀ w5, (∀ x, 32 ≤ x → w5 x =
      Function.update (Function.update wm4 dvI 0) dvIBnd ls.length x) →
      Inv1 (ls.length - 0) w5 := by
    intro w5 h5
    refine ⟨le_rfl, ?_, ?_, ?_, fun j => absurd j.isLt (by omega), fun x hx hnot _ => ?_⟩
    · rw [h5 dvIBnd (by decide), Function.update_self]
    · rw [h5 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [h5 dvAcc1 (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; simpa using (hk4 dvAcc1 (by decide) (by decide)).trans
        hAcc1
    · have hnb : x ≠ dvIBnd := fun h => hnot (by simp [kept1, h])
      have hni : x ≠ dvI := fun h => hnot (by simp [kept1, h])
      rw [h5 x hx, Function.update_of_ne hnb, Function.update_of_ne hni]
  have hInv1_lo : ∀ n w', Inv1 n w' → w' dvIBnd = ls.length ∧ w' dvI = ls.length - n ∧
      (0 < n → w' dvI < ls.length) := fun n w' ⟨hn, hb, hi, _, _, _⟩ =>
    ⟨hb, hi, fun h0 => by omega⟩
  have hStep1 : ∀ n wm' om' rem', 0 < n → Inv1 n wm' → (∀ x, wm' x < 2 ^ w) →
      600 + hExprCost w extraE ≤ rem' →
      ∃ wmA omA remA,
        evalMemStmt w R A u Dc
          (mSeqList
            [ hAssign dvTmp5 (eLoad (eAdd (eV dvTmp3) (eV dvI))),
              hStore (eAdd (eV dvTmp1) (eV dvTmp5)) (eV dvAcc1),
              hAssign dvAcc1
                (eAdd (eV dvAcc1) (eAdd extraE (eLoad (eAdd (eV srcArrSlot) (eV dvTmp5))))) ])
          wm' om' rem' = some (wmA, omA, remA) ∧
        rem' - (600 + hExprCost w extraE) ≤ remA ∧
        wmA dvI = wm' dvI ∧ wmA dvIBnd = wm' dvIBnd ∧
        Inv1 (n - 1) (Function.update wmA dvI (wm' dvI + 1)) := by
    intro n wm' om' rem' hn ⟨hn_le, hb', hi', ha1', harr', hoth'⟩ hwm' hrem'
    let k := ls.length - n
    have hk_lt : k < ls.length := by omega
    have hkList := hListDisj k hk_lt
    have hm_base : ∀ x, 32 ≤ x →
        x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvAcc1] →
        (x < arrPtr ∨ arrPtr + Ncard ≤ x) → wm' x = wm x := fun x hx hnot hdis =>
      (hoth' x hx (fun h => by
        simp only [kept1, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h <;> exact hnot (by simp [h])) hdis).trans
        (hk4 x hx fun h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h <;> exact hnot (by simp [h]))
    have hm'_t3 : wm' dvTmp3 = listPtr := (hoth' dvTmp3 (by decide) (by decide)
      (by dsimp only [dvTmp3]; omega)).trans hm4_t3
    have hm'_lk : wm' (listPtr + k) = (eIdx ls[k] : ℕ) :=
      (hm_base (listPtr + k) (by omega) (not_mem_of_200 (by decide) hkList.2) hkList.1).trans
        (hListVals ⟨k, hk_lt⟩)
    have hlk_w : listPtr + k < 2 ^ w := by omega
    have heA1 : evalHExpr w R A Dc wm' (eAdd (eV dvTmp3) (eV dvI)) = some (listPtr + k) :=
      evalHExpr_add (emit_eV hm'_t3) (emit_eV hi') hlk_w
    obtain ⟨wmA1, remA1, hevA1, hremA1, hvA1, hfrA1⟩ :=
      evalMemStmt_hAssign (dst := dvTmp5) (e := eLoad (eAdd (eV dvTmp3) (eV dvI))) (om := om') (rem
        := rem') (by omega)
        (by decide) ⟨(dv200 h200), (dv200 h200)⟩ hwm'
        ⟨⟨trivial, trivial⟩, listPtr + k, heA1, by omega⟩
        ((evalHExpr_load heA1).trans (by rw [hm'_lk]))
        (by dsimp only [hExprCost]; omega)
    have hwmA1_lt := (evalMemStmt_props w R A u Dc (by omega) rem' _ wm' om' wmA1 om' remA1 hevA1
      hwm').2
    let idxK := (eIdx (ls[k]'hk_lt) : ℕ)
    have hidxK_lt : idxK < Ncard := (eIdx (ls[k]'hk_lt)).isLt
    have hmA1_t1 : wmA1 dvTmp1 = arrPtr := (hfrA1 dvTmp1 (by decide) (by decide)).trans
      ((hoth' dvTmp1 (by decide) (by decide) (by dsimp only [dvTmp1]; omega)).trans hm4_t1)
    have hmA1_a1 : wmA1 dvAcc1 = baseCur + ((ls.take k).map wFn).sum :=
      (hfrA1 dvAcc1 (by decide) (by decide)).trans ha1'
    have heA2 : evalHExpr w R A Dc wmA1 (eAdd (eV dvTmp1) (eV dvTmp5)) =
        some (arrPtr + idxK) :=
      evalHExpr_add (emit_eV hmA1_t1) (emit_eV hvA1) (by omega)
    obtain ⟨wmA2, remA2, hevA2, hremA2, hvA2, hfrA2⟩ :=
      evalMemStmt_hStore (addrE := eAdd (eV dvTmp1) (eV dvTmp5)) (valE := eV dvAcc1) (om := om')
        (rem := remA1)
        (by omega) (by decide) (by decide) ⟨(dv200 h200), (dv200 h200)⟩ (dv200 h200) hwmA1_lt
        ⟨trivial, trivial⟩ trivial heA2 (emit_eV hmA1_a1)
        (by dsimp only [hExprCost] at hremA1 ⊢; omega)
    have hwmA2_lt := (evalMemStmt_props w R A u Dc (by omega) remA1 _ wmA1 om' wmA2 om' remA2
      hevA2 hwmA1_lt).2
    have hkeepA2 : ∀ x, 32 ≤ x → x ≠ dvTmp5 → (x < arrPtr ∨ arrPtr + Ncard ≤ x) →
        wmA2 x = wm' x := fun x hx hne5 hdis =>
      (hfrA2 x hx (by omega)).trans (hfrA1 x hx hne5)
    have hex2 := hxe wmA2 fun x hx hnot hdis =>
      (hkeepA2 x hx (fun h => hnot (by simp [h])) hdis).trans (hm_base x hx hnot hdis)
    have hsr := hSrcRange idxK hidxK_lt
    have hmA2_sp : wmA2 srcArrSlot = srcPtr :=
      (hkeepA2 srcArrSlot hsVar.1 (fun h => hSrcDisj (by simp [h]))
        (by omega)).trans ((hm_base srcArrSlot hsVar.1 hSrcDisj (by omega)).trans hSrcPtr)
    have hmA2_t5 : wmA2 dvTmp5 = idxK := (hfrA2 dvTmp5 (by decide) (dvNeB (by omega))).trans hvA1
    have hmA2_src : wmA2 (srcPtr + idxK) = wm (srcPtr + idxK) :=
      (hkeepA2 (srcPtr + idxK) (by omega) (by dsimp only [dvTmp5]; omega) hsr.2.2).trans
        (hm_base (srcPtr + idxK) (by omega) (not_mem_of_200 (by decide) hsr.1) hsr.2.2)
    have heA3_in : evalHExpr w R A Dc wmA2 (eAdd (eV srcArrSlot) (eV dvTmp5)) =
        some (srcPtr + idxK) :=
      evalHExpr_add (emit_eV hmA2_sp) (emit_eV hmA2_t5) hsr.2.1
    have hwFn_sum : ((ls.take k).map wFn).sum + wFn (ls[k]'hk_lt) =
        ((ls.take (k + 1)).map wFn).sum := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
        List.map_append, List.sum_append]
      simp
    have hwFn_le_tot : ((ls.take (k + 1)).map wFn).sum ≤ segTotal wFn ls := by
      have hsp := List.take_append_drop (k + 1) ls
      conv_rhs => dsimp only [segTotal]; rw [← hsp, List.map_append, List.sum_append]
      omega
    have hek_w : wFn (ls[k]'hk_lt) = wm (srcPtr + idxK) + extraVal := by
      have hsy := hwSrc ⟨idxK, hidxK_lt⟩
      have heq_el : (eIdx.symm ⟨idxK, hidxK_lt⟩) = ls[k]'hk_lt := by
        dsimp only [idxK]
        change eIdx.symm (eIdx (ls[k]'hk_lt)) = ls[k]'hk_lt
        exact eIdx.symm_apply_apply _
      rw [heq_el] at hsy; exact hsy.symm
    have hsum_w : baseCur + ((ls.take k).map wFn).sum + (extraVal + wm (srcPtr + idxK)) < 2 ^ w :=
      by
      have h1 : baseCur + ((ls.take k).map wFn).sum + (extraVal + wm (srcPtr + idxK)) =
          baseCur + ((ls.take (k + 1)).map wFn).sum := by omega
      rw [h1]; exact lt_of_le_of_lt (Nat.add_le_add_left hwFn_le_tot _) hTotW
    have heA3_add1 : evalHExpr w R A Dc wmA2 (eAdd extraE (eLoad (eAdd (eV srcArrSlot)
        (eV dvTmp5)))) = some (extraVal + wm (srcPtr + idxK)) := by
      exact evalHExpr_add hex2.2 ((evalHExpr_load heA3_in).trans (by rw [hmA2_src])) (by omega)
    have heA3 : evalHExpr w R A Dc wmA2
        (eAdd (eV dvAcc1) (eAdd extraE (eLoad (eAdd (eV srcArrSlot) (eV dvTmp5))))) =
        some (baseCur + ((ls.take (k + 1)).map wFn).sum) := by
      rw [← hwFn_sum, show baseCur + (((ls.take k).map wFn).sum + wFn (ls[k]'hk_lt)) =
          baseCur + ((ls.take k).map wFn).sum + (extraVal + wm (srcPtr + idxK)) by omega]
      have hmA2_a1 : wmA2 dvAcc1 = baseCur + ((ls.take k).map wFn).sum :=
        (hkeepA2 dvAcc1 (by decide) (by decide) (by dsimp only [dvAcc1]; omega)).trans ha1'
      exact evalHExpr_add (emit_eV hmA2_a1) heA3_add1 hsum_w
    have hdpA3 : (eAdd (eV dvAcc1) (eAdd extraE (eLoad (eAdd (eV srcArrSlot) (eV dvTmp5))))).depth
        ≤ 32 := by simp only [HExpr.depth]; omega
    obtain ⟨wmA3, remA3, hevA3, hremA3, hvA3, hfrA3⟩ :=
      evalMemStmt_hAssign (dst := dvAcc1)
        (e := eAdd (eV dvAcc1) (eAdd extraE (eLoad (eAdd (eV srcArrSlot) (eV dvTmp5))))) (om := om')
          (rem := remA2)
        (by omega) hdpA3 ⟨(dv200 h200), ⟨hxV, ⟨⟨hsVar.1, by omega⟩, (dv200 h200)⟩⟩⟩ hwmA2_lt
        ⟨trivial, ⟨hex2.1, ⟨⟨trivial, trivial⟩, srcPtr + idxK, heA3_in, by omega⟩⟩⟩ heA3
        (by dsimp only [hExprCost] at hremA1 hremA2 ⊢; omega)
    have hevA23 := hMemStmt_seq_eq (by omega) hwmA1_lt hevA2 hevA3
    have hevAll := hMemStmt_seq_eq (by omega) hwm' hevA1 hevA23
    have hkeepA3 : ∀ x, 32 ≤ x → x ∉ [dvTmp5, dvAcc1] → (x < arrPtr ∨ arrPtr + Ncard ≤ x) →
        wmA3 x = wm' x := fun x hx hnot hdis =>
      (hfrA3 x hx (fun h => hnot (by simp [h]))).trans
        (hkeepA2 x hx (fun h => hnot (by simp [h])) hdis)
    dsimp only [hExprCost] at hremA1 hremA2 hremA3
    refine ⟨wmA3, om', remA3, hevAll, by omega,
      hkeepA3 dvI (by decide) (by decide) (by dsimp only [dvI]; omega),
      hkeepA3 dvIBnd (by decide) (by decide) (by dsimp only [dvIBnd]; omega),
      ⟨by omega, ?_, ?_, ?_, fun j => ?_, fun x hx hnot hdis => ?_⟩⟩
    · rw [Function.update_of_ne (by decide)]
      exact (hkeepA3 dvIBnd (by decide) (by decide) (by dsimp only [dvIBnd]; omega)).trans hb'
    · rw [Function.update_self, hi']; omega
    · rw [Function.update_of_ne (by decide), hvA3, show ls.length - (n - 1) = k + 1 by omega]
    · have hj_le : j.val < k + 1 := by omega
      have hj_lt : j.val < ls.length := by omega
      have hne_i : arrPtr + (eIdx (ls[j.val]'hj_lt) : ℕ) ≠ dvI := by dsimp only [dvI]; omega
      rw [Function.update_of_ne hne_i]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj_le) with hlt | hjeq
      · have hne_k : (eIdx (ls[j.val]'hj_lt) : ℕ) ≠ idxK := by
          intro he
          have heq := eIdx.injective (Fin.ext he)
          exact absurd ((List.Nodup.getElem_inj_iff hnd).mp heq) (by omega)
        exact (hfrA3 _ (by omega) (by dsimp only [dvAcc1]; omega)).trans
          ((hfrA2 _ (by omega) (by omega)).trans
            ((hfrA1 _ (by omega) (by dsimp only [dvTmp5]; omega)).trans (harr' ⟨j.val, hlt⟩)))
      · simp only [hjeq]
        exact (hfrA3 _ (by omega) (by dsimp only [dvAcc1]; omega)).trans hvA2
    · rw [Function.update_of_ne (fun h => hnot (by simp [kept1, h]))]
      exact (hkeepA3 x hx (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h <;> exact hnot (by simp [kept1, h])) hdis).trans
        (hoth' x hx hnot hdis)
  have hlo1 : evalHExpr w R A Dc wm4 (eC 0) = some 0 := by simp [evalHExpr, ramWordMask]
  have hhi1 : ∀ wm5, (∀ x, 32 ≤ x → x ≠ dvI → wm5 x = wm4 x) →
      (eV dvTmp4).LoadsGe 32 w R A Dc wm5 ∧ evalHExpr w R A Dc wm5 (eV dvTmp4) = some ls.length :=
    fun wm5 h5 => ⟨trivial, by simp [evalHExpr, (h5 dvTmp4 (by decide) (by decide)).trans hv4]⟩
  obtain ⟨wm5, om5, rem5, hev5, hrem5, hIF5⟩ :=
    evalMemStmt_hForRange_run (by omega) dvI dvIBnd (dv200 h200) (dv200 h200)
      (by decide) (eC 0) (eV dvTmp4) _ (600 + hExprCost w extraE) (by decide) (by decide) trivial
      (dv200 h200) wm4 om rem4 0 ls.length hwm4_lt trivial hlo1 hhi1 (Nat.zero_le _)
      (by omega) Inv1 hInv1_fr hInv1_init hInv1_lo hStep1 (by
        rw [Nat.sub_zero]; dsimp only [hExprCost]; exact hrem4)
  have hom5 : om5 = om :=
    evalMemStmt_hForRange_om_eq (by omega) (by
      simp [MemStmt.noStoreOut_mSeqList, hAssign_noStoreOut, hStore_noStoreOut]) hev5
  rw [hom5] at hev5
  rcases hIF5 with ⟨_, _, _, ha1_5, harr_5, hoth_5⟩
  rw [Nat.sub_zero, List.take_length] at ha1_5
  simp only [Nat.sub_zero] at harr_5
  exact ⟨wm5, rem5, hev5, by rw [Nat.sub_zero] at hrem5; dsimp only [hExprCost] at hrem5; exact
    hrem5,
    ha1_5, harr_5, hoth_5⟩

private lemma hS1CompSegOff_head {w R A u aLoc lLoc lenLoc nOff : ℕ}
    {Dc wm om : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {arrPtr Ncard listPtr lsLen locPtr tblPtr : ℕ}
    (hLoc200 : 200 ≤ locPtr) (hLocW : locPtr + s1LocSize < 2 ^ w)
    (haLoc : aLoc < s1LocSize) (hlLoc : lLoc < s1LocSize) (hlenLoc : lenLoc < s1LocSize)
    (hnO_w : tblPtr + nOff < 2 ^ w) (hnO_200 : 200 ≤ tblPtr + nOff) (hnOff_w : nOff < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hSc0 : wm dvScore0 = locPtr) (hTbl : wm dvTblPtr = tblPtr)
    (hLocA : wm (locPtr + aLoc) = arrPtr) (hLocL : wm (locPtr + lLoc) = listPtr)
    (hLocLen : wm (locPtr + lenLoc) = lsLen) (hTblN : wm (tblPtr + nOff) = Ncard)
    {rem : ℕ} (hrem : 600 ≤ rem) :
    ∃ wm4 rem4,
      evalMemStmt w R A u Dc
        (mSeqList
          [ hAssign dvTmp1 (eLoad (eAdd (eV dvScore0) (eC aLoc))),
            hAssign dvTmp2 (eLoad (eAdd (eV dvTblPtr) (eC nOff))),
            hAssign dvTmp3 (eLoad (eAdd (eV dvScore0) (eC lLoc))),
            hAssign dvTmp4 (eLoad (eAdd (eV dvScore0) (eC lenLoc))) ])
        wm om rem = some (wm4, om, rem4) ∧
      rem - 600 ≤ rem4 ∧
      wm4 dvTmp1 = arrPtr ∧ wm4 dvTmp2 = Ncard ∧ wm4 dvTmp3 = listPtr ∧ wm4 dvTmp4 = lsLen ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4] → wm4 x = wm x) := by
  have hLocE : ∀ (w' : ℕ → ℕ) off val, off < s1LocSize → w' dvScore0 = locPtr →
      w' (locPtr + off) = val → (eLoad (eAdd (eV dvScore0) (eC off))).LoadsGe 32 w R A Dc w' ∧
      evalHExpr w R A Dc w' (eLoad (eAdd (eV dvScore0) (eC off))) = some val :=
    fun _ off _ _ hs hv =>
      let he := evalHExpr_add (emit_eV hs) (emit_eC (by omega)) (by omega)
      ⟨⟨⟨trivial, trivial⟩, locPtr + off, he, by omega⟩, (evalHExpr_load he).trans (by rw [hv])⟩
  have hTblE : ∀ (w' : ℕ → ℕ) off val, off < 2 ^ w → tblPtr + off < 2 ^ w →
      200 ≤ tblPtr + off → w' dvTblPtr = tblPtr → w' (tblPtr + off) = val →
      (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc w' ∧
      evalHExpr w R A Dc w' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some val :=
    fun _ off _ ho hw' _ ht hv =>
      let he := evalHExpr_add (emit_eV ht) (emit_eC ho) hw'
      ⟨⟨⟨trivial, trivial⟩, tblPtr + off, he, by omega⟩, (evalHExpr_load he).trans (by rw [hv])⟩
  obtain ⟨hl1, he1⟩ := hLocE wm aLoc arrPtr haLoc hSc0 hLocA
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (dst := dvTmp1) (e := eLoad (eAdd (eV dvScore0) (eC aLoc))) (om := om)
      (rem := rem) (by omega) (by simp [HExpr.depth]) ⟨(dv200 h200), trivial⟩ hwm hl1 he1
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem1
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  obtain ⟨hl2, he2⟩ := hTblE wm1 nOff Ncard hnOff_w hnO_w hnO_200
    ((hfr1 dvTblPtr (by decide) (by decide)).trans hTbl)
    ((hfr1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hTblN)
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hAssign (dst := dvTmp2) (e := eLoad (eAdd (eV dvTblPtr) (eC nOff))) (om := om)
      (rem := rem1) (by omega) (by simp [HExpr.depth]) ⟨(dv200 h200), trivial⟩ hwm1_lt hl2 he2
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem2
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have hk2 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2] → wm2 x = wm x := fun x hx hnot =>
    (hfr2 x hx (fun h => hnot (by simp [h]))).trans (hfr1 x hx (fun h => hnot (by simp [h])))
  obtain ⟨hl3, he3⟩ := hLocE wm2 lLoc listPtr hlLoc
    ((hk2 dvScore0 (by decide) (by decide)).trans hSc0)
    ((hk2 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans hLocL)
  obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
    evalMemStmt_hAssign (dst := dvTmp3) (e := eLoad (eAdd (eV dvScore0) (eC lLoc))) (om := om)
      (rem := rem2) (by omega) (by simp [HExpr.depth]) ⟨(dv200 h200), trivial⟩ hwm2_lt hl3 he3
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem3
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3
    hwm2_lt).2
  have hk3 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3] → wm3 x = wm x := fun x hx hnot =>
    (hfr3 x hx (fun h => hnot (by simp [h]))).trans (hk2 x hx fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> exact hnot (by simp [h]))
  obtain ⟨hl4, he4⟩ := hLocE wm3 lenLoc lsLen hlenLoc
    ((hk3 dvScore0 (by decide) (by decide)).trans hSc0)
    ((hk3 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans hLocLen)
  obtain ⟨wm4, rem4, hev4, hrem4, hv4, hfr4⟩ :=
    evalMemStmt_hAssign (dst := dvTmp4) (e := eLoad (eAdd (eV dvScore0) (eC lenLoc))) (om := om)
      (rem := rem3) (by omega) (by simp [HExpr.depth]) ⟨(dv200 h200), trivial⟩ hwm3_lt hl4 he4
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem4
  have hev34 := hMemStmt_seq_eq (by omega) hwm2_lt hev3 hev4
  have hev24 := hMemStmt_seq_eq (by omega) hwm1_lt hev2 hev34
  have hev14 := hMemStmt_seq_eq (by omega) hwm hev1 hev24
  refine ⟨wm4, rem4, hev14, by omega,
    (hfr4 dvTmp1 (by decide) (by decide)).trans ((hfr3 dvTmp1 (by decide) (by decide)).trans
      ((hfr2 dvTmp1 (by decide) (by decide)).trans hv1)),
    (hfr4 dvTmp2 (by decide) (by decide)).trans ((hfr3 dvTmp2 (by decide) (by decide)).trans hv2),
    (hfr4 dvTmp3 (by decide) (by decide)).trans hv3, hv4, fun x hx hnot => ?_⟩
  exact (hfr4 x hx (fun h => hnot (by simp [h]))).trans (hk3 x hx fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> exact hnot (by simp [h]))

lemma evalMemStmt_hS1CompSegOff {α : Type*} [DecidableEq α]
    {w R A u srcArrSlot tblPtr incBase vVal : ℕ} {Dc wm om : ℕ → ℕ} (hw : 4 ≤ w)
    (Ncard : ℕ) (eIdx : α ≃ Fin Ncard) (ls : List α) (hnd : ls.Nodup)
    (wFn : α → ℕ) (arrPtr listPtr incPtr locPtr srcPtr baseCur : ℕ)
    (aLoc lLoc lenLoc nOff iOff sv : ℕ)
    (hArr200 : 200 ≤ arrPtr) (hArrW : arrPtr + Ncard < 2 ^ w)
    (hLoc200 : 200 ≤ locPtr) (hLocDisj : locPtr + s1LocSize ≤ arrPtr)
    (haLoc : aLoc < s1LocSize) (hlLoc : lLoc < s1LocSize) (hlenLoc : lenLoc < s1LocSize)
    (hNW : Ncard < 2 ^ (w - 1))
    (hListDisj : ∀ k < ls.length, (listPtr + k < arrPtr ∨ arrPtr + Ncard ≤ listPtr + k) ∧
      200 ≤ listPtr + k)
    (hListW : listPtr + ls.length < 2 ^ w)
    (hInc200 : 200 ≤ incPtr) (hIncW : incPtr + 2 * Ncard < 2 ^ w)
    (hIncDisj : ∀ j < 2 * Ncard, incPtr + j < arrPtr ∨ arrPtr + Ncard ≤ incPtr + j)
    (hsVar : 32 ≤ srcArrSlot ∧ srcArrSlot < 200)
    {extraVal : ℕ} {extraE : HExpr} (hxD : extraE.depth ≤ 28)
    (hxV : extraE.VarsIn 32 (2 ^ w))
    (hxe : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5,
        dvAcc1] → (x < arrPtr ∨ arrPtr + Ncard ≤ x) → wm' x = wm x) →
      extraE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' extraE = some extraVal)
    (hSrcDisj : srcArrSlot ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvAcc1])
    (hSrcPtr : wm srcArrSlot = srcPtr)
    (hSrcRange : ∀ k < Ncard, 200 ≤ srcPtr + k ∧ srcPtr + k < 2 ^ w ∧
      (srcPtr + k < arrPtr ∨ arrPtr + Ncard ≤ srcPtr + k))
    (hwSrc : ∀ x : Fin Ncard, wm (srcPtr + x.val) + extraVal = wFn (eIdx.symm x))
    (hTotW : baseCur + segTotal wFn ls < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w)
    (hSc0 : wm dvScore0 = locPtr) (hTbl : wm dvTblPtr = tblPtr)
    (hAcc1 : wm dvAcc1 = baseCur)
    (hLocA : wm (locPtr + aLoc) = arrPtr) (hLocL : wm (locPtr + lLoc) = listPtr)
    (hLocLen : wm (locPtr + lenLoc) = ls.length)
    (hTblN : wm (tblPtr + nOff) = Ncard)
    (hTblInc : wm (tblPtr + iOff) = incBase)
    (hVert : wm dvS1Vert = vVal)
    (hIncEq : incPtr = incBase + 2 * (vVal * Ncard))
    (hvN_half : vVal * Ncard < 2 ^ (w - 1))
    (hIncVals : ∀ i : Fin Ncard,
      wm (incPtr + 2 * i.val + sv) = (if eIdx.symm i ∈ ls then 1 else 0))
    (hListVals : ∀ k : Fin ls.length, wm (listPtr + k.val) = (eIdx ls[k.val] : ℕ))
    (hsv : sv < 2) (hLocTblDisj : ∀ off ∈ [nOff, iOff], tblPtr + off < 2 ^ w ∧
      200 ≤ tblPtr + off ∧ (tblPtr + off < arrPtr ∨ arrPtr + Ncard ≤ tblPtr + off))
    {rem : ℕ} (hrem : 264 * w + 1800 +
      (ls.length + Ncard) * (66 * w + 800 + hExprCost w extraE) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hS1CompSegOff aLoc lLoc lenLoc nOff iOff sv (eV srcArrSlot) extraE) wm om rem =
        some (wm', om, rem') ∧
      rem - (264 * w + 1800 +
        (ls.length + Ncard) * (66 * w + 800 + hExprCost w extraE)) ≤ rem' ∧
      wm' dvAcc1 = baseCur + segTotal wFn ls ∧
      (∀ i : Fin Ncard, wm' (arrPtr + i.val) = baseCur + segOff wFn ls (eIdx.symm i)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvAcc1] →
        (x < arrPtr ∨ arrPtr + Ncard ≤ x) → wm' x = wm x) := by
  have h200 : 200 ≤ 2 ^ w := by omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h2_half : 2 < 2 ^ (w - 1) := by calc 2 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hLocW : locPtr + s1LocSize < 2 ^ w := by omega
  have hloadLoc : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1LocSize → wm' dvScore0 = locPtr →
      wm' (locPtr + off) = val →
      (eLoad (eAdd (eV dvScore0) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvScore0) (eC off))) = some val := by
    intro wm' off val ho hs0 hval
    have he : evalHExpr w R A Dc wm' (eAdd (eV dvScore0) (eC off)) = some (locPtr + off) :=
      evalHExpr_add (emit_eV hs0) (emit_eC (by omega)) (by omega)
    exact ⟨⟨⟨trivial, trivial⟩, locPtr + off, he, by omega⟩,
      (evalHExpr_load he).trans (by rw [hval])⟩
  have hloadTbl : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < 2 ^ w → 200 ≤ tblPtr + off →
      tblPtr + off < 2 ^ w → wm' dvTblPtr = tblPtr → wm' (tblPtr + off) = val →
      (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some val := by
    intro wm' off val how h200t hbw ht hval
    have he : evalHExpr w R A Dc wm' (eAdd (eV dvTblPtr) (eC off)) = some (tblPtr + off) :=
      evalHExpr_add (emit_eV ht) (emit_eC how) hbw
    exact ⟨⟨⟨trivial, trivial⟩, tblPtr + off, he, by omega⟩,
      (evalHExpr_load he).trans (by rw [hval])⟩
  have hnO : tblPtr + nOff < 2 ^ w ∧ 200 ≤ tblPtr + nOff ∧
      (tblPtr + nOff < arrPtr ∨ arrPtr + Ncard ≤ tblPtr + nOff) :=
    hLocTblDisj nOff (by simp)
  have hiO : tblPtr + iOff < 2 ^ w ∧ 200 ≤ tblPtr + iOff ∧
      (tblPtr + iOff < arrPtr ∨ arrPtr + Ncard ≤ tblPtr + iOff) :=
    hLocTblDisj iOff (by simp)
  obtain ⟨wm4, rem4, hev14, hrem4, hm4_t1, hm4_t2, hm4_t3, hv4, hk4⟩ :=
    hS1CompSegOff_head hw h200 hLoc200 hLocW haLoc hlLoc hlenLoc hnO.1 hnO.2.1 (by omega)
      hwm hSc0 hTbl hLocA hLocL hLocLen hTblN (om := om) (rem := rem) (by omega)
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm4 om rem4 hev14 hwm).2
  obtain ⟨wm5, rem5, hev5, hrem5, ha1_5, harr_5, hoth_5⟩ :=
    hS1CompSegOff_for1 hw h200 Ncard eIdx ls hnd wFn arrPtr listPtr srcPtr baseCur
      hArr200 hArrW hListDisj hListW hsVar hxD hxV hxe hSrcDisj hSrcPtr hSrcRange hwSrc
      hTotW hListVals hAcc1 hwm4_lt hk4 hm4_t1 hm4_t3 hv4 (by omega) (om := om) (rem4 := rem4) (by
        have hm := Nat.mul_le_mul (Nat.le_add_right ls.length Ncard)
          (show 600 + hExprCost w extraE + 174 ≤ 66 * w + 800 + hExprCost w extraE by omega)
        omega)
  have hwm5_lt := (evalMemStmt_props w R A u Dc (by omega) rem4 _ wm4 om wm5 om rem5 hev5
    hwm4_lt).2
  have hkeep5 : ∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvAcc1] →
      (x < arrPtr ∨ arrPtr + Ncard ≤ x) → wm5 x = wm x := fun x hx hnot hdis =>
    (hoth_5 x hx (fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h <;> exact hnot (by simp [h])) hdis).trans
      (hk4 x hx (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h <;> exact hnot (by simp [h])))
  have hm5_t1 : wm5 dvTmp1 = arrPtr :=
    (hoth_5 dvTmp1 (by decide) (by decide) (by dsimp only [dvTmp1]; omega)).trans hm4_t1
  have hm5_t2 : wm5 dvTmp2 = Ncard :=
    (hoth_5 dvTmp2 (by decide) (by decide) (by dsimp only [dvTmp2]; omega)).trans hm4_t2
  have hm5_tbl : wm5 dvTblPtr = tblPtr := (hkeep5 dvTblPtr (by decide) (by decide)
    (by dsimp only [dvTblPtr]; omega)).trans hTbl
  have hm5_iO : wm5 (tblPtr + iOff) = incBase :=
    (hkeep5 _ (by have := hiO.2.1; omega) (not_mem_of_200 (by decide) hiO.2.1) hiO.2.2).trans
      hTblInc
  have hm5_vert : wm5 dvS1Vert = vVal := (hkeep5 dvS1Vert (by decide) (by decide)
    (by dsimp only [dvS1Vert]; omega)).trans hVert
  obtain ⟨hl_ib, he_ib⟩ := hloadTbl wm5 iOff incBase (by omega) hiO.2.1 hiO.1 hm5_tbl hm5_iO
  let e6 := eAdd (eLoad (eAdd (eV dvTblPtr) (eC iOff)))
    (eMul (eC 2) (eMul (eV dvS1Vert) (eV dvTmp2)))
  have he6 : evalHExpr w R A Dc wm5 e6 = some incPtr := by
    rw [hIncEq]
    exact evalHExpr_add he_ib (evalHExpr_mul (emit_eC h2_w)
      (evalHExpr_mul (emit_eV hm5_vert) (emit_eV hm5_t2) (by omega) hNW)
      (by omega) hvN_half) (by omega)
  obtain ⟨wm6, rem6, hev6, hrem6, hv6, hfr6⟩ :=
    evalMemStmt_hAssign (dst := dvTmp3) (e := e6) (om := om) (rem := rem5) (by omega) (by
      simp [e6, HExpr.depth])
      ⟨⟨(dv200 h200), trivial⟩, ⟨trivial, ⟨(dv200 h200), (dv200 h200)⟩⟩⟩
      hwm5_lt ⟨hl_ib, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ he6
      (by
        have hm := Nat.mul_le_mul (Nat.le_add_right ls.length Ncard)
          (show 600 + hExprCost w extraE + 174 ≤ 66 * w + 800 + hExprCost w extraE by omega)
        dsimp only [e6, hExprCost]; omega)
  dsimp only [e6, hExprCost] at hrem6
  have hwm6_lt := (evalMemStmt_props w R A u Dc (by omega) rem5 _ wm5 om wm6 om rem6 hev6
    hwm5_lt).2
  have hm6_arr : ∀ j : Fin ls.length,
      wm6 (arrPtr + (eIdx (ls[j.val]'j.isLt) : ℕ)) = baseCur + ((ls.take j.val).map wFn).sum :=
    fun j =>
    (hfr6 _ (by omega) (by dsimp only [dvTmp3]; omega)).trans (harr_5 j)
  have hm6_a1 : wm6 dvAcc1 = baseCur + segTotal wFn ls :=
    (hfr6 dvAcc1 (by decide) (by decide)).trans ha1_5
  have hm6_t1 : wm6 dvTmp1 = arrPtr := (hfr6 dvTmp1 (by decide) (by decide)).trans hm5_t1
  have hm6_t2 : wm6 dvTmp2 = Ncard := (hfr6 dvTmp2 (by decide) (by decide)).trans hm5_t2
  have hm1 := Nat.mul_le_mul_left ls.length
    (show 600 + hExprCost w extraE + 174 ≤ 66 * w + 800 + hExprCost w extraE by omega)
  have hm2 := Nat.mul_le_mul_left Ncard
    (show 66 * w + 500 + 174 ≤ 66 * w + 800 + hExprCost w extraE by omega)
  have hadd := Nat.add_mul ls.length Ncard (66 * w + 800 + hExprCost w extraE)
  have hInc6 : ∀ i : Fin Ncard,
      wm6 (incPtr + 2 * i.val + sv) = (if eIdx.symm i ∈ ls then 1 else 0) := fun i => by
    have h1 : incPtr + 2 * i.val + sv = incPtr + (2 * i.val + sv) := by omega
    rw [h1]
    exact (hfr6 _ (by omega) (by dsimp only [dvTmp3]; omega)).trans
      ((hkeep5 _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (hIncDisj (2 * i.val + sv) (by omega))).trans (by rw [← h1]; exact hIncVals i))
  obtain ⟨wm7, rem7, hev7, hrem7, ha1_7, hdn7, hoth7⟩ :=
    hS1CompSegOff_for2 hw h200 h1_w h2_w Ncard eIdx ls hnd wFn arrPtr incPtr baseCur sv
      hArr200 hArrW hNW hInc200 hIncW hIncDisj hInc6 hsv hwm6_lt hm6_t1 hm6_t2 hv6 hm6_a1 hm6_arr
      (om := om) (rem6 := rem6)
      (by
        omega)
  have hev67 := hMemStmt_seq_eq (by omega) hwm5_lt hev6 hev7
  have hev57 := hMemStmt_seq_eq (by omega) hwm4_lt hev5 hev67
  have hevAll := evalMemStmt_mSeqList_append (by omega)
    [ hAssign dvTmp1 (eLoad (eAdd (eV dvScore0) (eC aLoc))),
      hAssign dvTmp2 (eLoad (eAdd (eV dvTblPtr) (eC nOff))),
      hAssign dvTmp3 (eLoad (eAdd (eV dvScore0) (eC lLoc))),
      hAssign dvTmp4 (eLoad (eAdd (eV dvScore0) (eC lenLoc))) ]
    [ hForRange dvI dvIBnd (eC 0) (eV dvTmp4)
        (mSeqList
          [ hAssign dvTmp5 (eLoad (eAdd (eV dvTmp3) (eV dvI))),
            hStore (eAdd (eV dvTmp1) (eV dvTmp5)) (eV dvAcc1),
            hAssign dvAcc1
              (eAdd (eV dvAcc1) (eAdd extraE (eLoad (eAdd (eV srcArrSlot) (eV dvTmp5))))) ]),
      hAssign dvTmp3 e6,
      hForRange dvI dvIBnd (eC 0) (eV dvTmp2)
        (hIfZero (eLoad (eAdd (eV dvTmp3) (eAdd (eMul (eC 2) (eV dvI)) (eC sv))))
          (hStore (eAdd (eV dvTmp1) (eV dvI)) (eV dvAcc1)) .nop) ]
    (by simp) (by simp) wm om wm4 om wm7 om rem rem4 rem7 hwm hev14 hev57
  refine ⟨wm7, rem7, hevAll, by omega, ha1_7, hdn7, fun x hx hnot hdis => ?_⟩
  exact (hoth7 x hx (fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> exact hnot (by simp [h])) hdis).trans
    ((hfr6 x hx (fun h => hnot (by simp [h]))).trans (hkeep5 x hx hnot hdis))

/-- Store `valE` into `s1Loc[off]` via `dvScore0`. -/
def hStoreLoc (off : ℕ) (valE : HExpr) : MemStmt :=
  hStore (eAdd (eV dvScore0) (eC off)) valE

lemma hStoreLoc_allSlotsLt (w off : ℕ) (valE : HExpr) (h32 : 32 ≤ 2 ^ w)
    (h200 : 200 ≤ 2 ^ w) (hvD : valE.depth ≤ 31) (hvV : valE.VarsIn 32 (2 ^ w)) :
    (hStoreLoc off valE).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by omega) ⟨(dv200 h200), trivial⟩ hvV

lemma hStoreLoc_maxConst {Bnd off : ℕ} (ho : off < Bnd) {valE : HExpr}
    (hv : valE.maxConst < Bnd) : (hStoreLoc off valE).maxConst < Bnd := by
  simp only [hStoreLoc, hStore_maxConst, HExpr.maxConst]
  omega


lemma hStoreLoc_noStoreOut (off : ℕ) (valE : HExpr) : (hStoreLoc off valE).NoStoreOut = true :=
  hStore_noStoreOut _ _
lemma evalMemStmt_hStoreLoc {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {off val locPtr : ℕ} {valE : HExpr} (hoff : off < 2 ^ w) (hlocW : locPtr + off < 2 ^ w)
    (hvD : valE.depth ≤ 31) (hvV : valE.VarsIn 32 (2 ^ w))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hSc0 : wm dvScore0 = locPtr)
    (hlv : valE.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm valE = some val)
    {rem : ℕ} (hrem : hExprCost w valE + 114 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStoreLoc off valE) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w valE + 114) ≤ rem' ∧
      wm' (locPtr + off) = val ∧
      (∀ a, 32 ≤ a → a ≠ locPtr + off → wm' a = wm a) := by
  dsimp only [hStoreLoc]
  have heA : evalHExpr w R A Dc wm (eAdd (eV dvScore0) (eC off)) = some (locPtr + off) :=
    evalHExpr_add (emit_eV hSc0) (emit_eC hoff) hlocW
  obtain ⟨wm', rem', hev', hrem', hv', hfr'⟩ :=
    evalMemStmt_hStore hw (addrE := eAdd (eV dvScore0) (eC off)) (valE := valE)
      (om := om) (rem := rem) (by simp [HExpr.depth]) (by omega) ⟨(dv200 h200), trivial⟩ hvV hwm
      ⟨trivial, trivial⟩ hlv heA hev (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', hev', by dsimp only [hExprCost] at hrem'; omega, hv', hfr'⟩

lemma hLoadTbl_eval {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ}
    {basePtr off val : ℕ} (hoff : off < 2 ^ w) (hbw : basePtr + off < 2 ^ w)
    (h200 : 200 ≤ basePtr + off) (hTbl : wm dvTblPtr = basePtr)
    (hval : wm (basePtr + off) = val) :
    (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm ∧
    evalHExpr w R A Dc wm (eLoad (eAdd (eV dvTblPtr) (eC off))) = some val := by
  have he : evalHExpr w R A Dc wm (eAdd (eV dvTblPtr) (eC off)) = some (basePtr + off) :=
    evalHExpr_add (emit_eV hTbl) (emit_eC hoff) hbw
  exact ⟨⟨⟨trivial, trivial⟩, basePtr + off, he, by omega⟩,
    (evalHExpr_load he).trans (by rw [hval])⟩

lemma hLoadLoc_eval {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ}
    {locPtr off val : ℕ} (hoff : off < 2 ^ w) (hlw : locPtr + off < 2 ^ w)
    (h200 : 200 ≤ locPtr + off) (hSc0 : wm dvScore0 = locPtr) (hval : wm (locPtr + off) = val) :
    (eLoad (eAdd (eV dvScore0) (eC off))).LoadsGe 32 w R A Dc wm ∧
    evalHExpr w R A Dc wm (eLoad (eAdd (eV dvScore0) (eC off))) = some val := by
  have he : evalHExpr w R A Dc wm (eAdd (eV dvScore0) (eC off)) = some (locPtr + off) :=
    evalHExpr_add (emit_eV hSc0) (emit_eC hoff) hlw
  exact ⟨⟨⟨trivial, trivial⟩, locPtr + off, he, by omega⟩, (evalHExpr_load he).trans (by rw [hval])⟩

structure S1LocMemOK {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (I : S1Inst T) (locPtr : ℕ) (wm : ℕ → ℕ) : Prop where
  loc_ptr : wm dvScore0 = locPtr
  nIn_eq : wm (locPtr + s1LocNIn) = I.nIn
  payMax_eq : wm (locPtr + s1LocPayMax) = I.payMax
  cOff_eq : wm (locPtr + s1LocCOff) = I.cOff
  sOff_eq : wm (locPtr + s1LocSOff) = I.sOff
  pOff_eq : wm (locPtr + s1LocPOff) = I.pOff
  dOff_eq : wm (locPtr + s1LocDOff) = I.dOff
  zOff_eq : wm (locPtr + s1LocZOff) = I.zOff
  selS_eq : wm (locPtr + s1LocSelS) = I.selGrid.S
  selCs_eq : wm (locPtr + s1LocSelCs) = I.selGrid.cs
  selSize_eq : wm (locPtr + s1LocSelSize) = I.selGrid.size
  Spay_eq : wm (locPtr + s1LocSpay) = I.Spay
  payCs_eq : wm (locPtr + s1LocPayCs) = I.P.W.bS + 3
  paySize_eq : wm (locPtr + s1LocPaySize) = I.paySize
  padSize_eq : wm (locPtr + s1LocPadSize) = I.padSize
  demSrcOffP : wm (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize
  demDstOffP : wm (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I
  supSrcOffP : wm (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I
  supDstOffP : wm (locPtr + s1LocSupDstOffPtr) =
    locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E
  refOff_eq : wm (locPtr + s1LocRefOff) = supEndOff N I.v I.a I.ι (S1Inst.refEnd N I.v)
  rSS_eq : wm (locPtr + s1LocRSS) = I.rSS
  rInc_eq : wm (locPtr + s1LocRInc) = I.rInc
  agrPtr_eq : wm (locPtr + s1LocAgrPtr) =
    wm (locPtr + s1LocDSrcPtr) + wm (locPtr + s1LocDSrcLen) +
      wm (locPtr + s1LocDDstLen) + wm (locPtr + s1LocSSrcLen) + wm (locPtr + s1LocSDstLen)
  agrLen_eq : wm (locPtr + s1LocAgrLen) =
    ((Finset.univ : Finset (N.E × Bool)).toList.filter fun ep =>
      if ep.2 then N.supDst ep.1 = I.v else N.supSrc ep.1 = I.v).length
  recSize_eq : wm (locPtr + s1LocRecSize) = I.recSize
  total_eq : wm (locPtr + s1LocTotal) = I.total
  demSrcOff_eq : ∀ i : Fin (Fintype.card N.I),
    wm (locPtr + s1LocSize + i.val) = demSrcOff N I.v I.a ((iIdx N).symm i)
  demDstOff_eq : ∀ i : Fin (Fintype.card N.I),
    wm (locPtr + s1LocSize + Fintype.card N.I + i.val) = demDstOff N I.v I.a ((iIdx N).symm i)
  supSrcOff_eq : ∀ e : Fin (Fintype.card N.E),
    wm (locPtr + s1LocSize + 2 * Fintype.card N.I + e.val) =
      supSrcOff N I.v I.a I.ι ((eIdx N).symm e)
  supDstOff_eq : ∀ e : Fin (Fintype.card N.E),
    wm (locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E + e.val) =
      supDstOff N I.v I.a I.ι ((eIdx N).symm e)

lemma s1LocMemOK_of_frame {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    {I : S1Inst T} {locPtr : ℕ} {wm wm' : ℕ → ℕ}
    (hL : S1LocMemOK I locPtr wm)
    (hsc : wm' dvScore0 = wm dvScore0)
    (hfr : ∀ x, locPtr ≤ x → x < locPtr + s1LocSize + 2 * Fintype.card N.I +
      2 * Fintype.card N.E → wm' x = wm x) :
    S1LocMemOK I locPtr wm' := by
  have hl : ∀ off < s1LocSize, wm' (locPtr + off) = wm (locPtr + off) := fun off ho =>
    hfr (locPtr + off) (by omega) (by omega)
  exact
    { loc_ptr := hsc.trans hL.loc_ptr
      nIn_eq := (hl s1LocNIn (by decide)).trans hL.nIn_eq
      payMax_eq := (hl s1LocPayMax (by decide)).trans hL.payMax_eq
      cOff_eq := (hl s1LocCOff (by decide)).trans hL.cOff_eq
      sOff_eq := (hl s1LocSOff (by decide)).trans hL.sOff_eq
      pOff_eq := (hl s1LocPOff (by decide)).trans hL.pOff_eq
      dOff_eq := (hl s1LocDOff (by decide)).trans hL.dOff_eq
      zOff_eq := (hl s1LocZOff (by decide)).trans hL.zOff_eq
      selS_eq := (hl s1LocSelS (by decide)).trans hL.selS_eq
      selCs_eq := (hl s1LocSelCs (by decide)).trans hL.selCs_eq
      selSize_eq := (hl s1LocSelSize (by decide)).trans hL.selSize_eq
      Spay_eq := (hl s1LocSpay (by decide)).trans hL.Spay_eq
      payCs_eq := (hl s1LocPayCs (by decide)).trans hL.payCs_eq
      paySize_eq := (hl s1LocPaySize (by decide)).trans hL.paySize_eq
      padSize_eq := (hl s1LocPadSize (by decide)).trans hL.padSize_eq
      demSrcOffP := (hl s1LocDemSrcOffPtr (by decide)).trans hL.demSrcOffP
      demDstOffP := (hl s1LocDemDstOffPtr (by decide)).trans hL.demDstOffP
      supSrcOffP := (hl s1LocSupSrcOffPtr (by decide)).trans hL.supSrcOffP
      supDstOffP := (hl s1LocSupDstOffPtr (by decide)).trans hL.supDstOffP
      refOff_eq := (hl s1LocRefOff (by decide)).trans hL.refOff_eq
      rSS_eq := (hl s1LocRSS (by decide)).trans hL.rSS_eq
      rInc_eq := (hl s1LocRInc (by decide)).trans hL.rInc_eq
      agrPtr_eq := by
        rw [hl s1LocAgrPtr (by decide), hl s1LocDSrcPtr (by decide), hl s1LocDSrcLen (by decide),
          hl s1LocDDstLen (by decide), hl s1LocSSrcLen (by decide), hl s1LocSDstLen (by decide)]
        exact hL.agrPtr_eq
      agrLen_eq := (hl s1LocAgrLen (by decide)).trans hL.agrLen_eq
      recSize_eq := (hl s1LocRecSize (by decide)).trans hL.recSize_eq
      total_eq := (hl s1LocTotal (by decide)).trans hL.total_eq
      demSrcOff_eq := fun i => (hfr _ (by omega) (by omega)).trans (hL.demSrcOff_eq i)
      demDstOff_eq := fun i => (hfr _ (by omega) (by omega)).trans (hL.demDstOff_eq i)
      supSrcOff_eq := fun e => (hfr _ (by omega) (by omega)).trans (hL.supSrcOff_eq e)
      supDstOff_eq := fun e => (hfr _ (by omega) (by omega)).trans (hL.supDstOff_eq e) }

/-- First half of `hS1CompOffsets`: allocates `s1Loc` + segment offset arrays and computes
`nIn`, `payMax`, `refOff`, and all `segOff` tables. -/
def hS1CompOffsetsCore : MemStmt :=
  let nI_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))
  let nE_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))
  let vhPE := eLoad (eAdd (eV dvTblPtr) (eC s1OffVertHdrPtr))
  let refPE := eLoad (eAdd (eV dvTblPtr) (eC s1OffRefEndPtr))
  mSeqList
    [ hAssign dvScore0 (eV dvHeap),
      hStoreLoc s1LocDemSrcOffPtr (eAdd (eV dvScore0) (eC s1LocSize)),
      hStoreLoc s1LocDemDstOffPtr (eAdd (eV dvScore0) (eAdd (eC s1LocSize) nI_E)),
      hStoreLoc s1LocSupSrcOffPtr
        (eAdd (eV dvScore0) (eAdd (eC s1LocSize) (eMul (eC 2) nI_E))),
      hStoreLoc s1LocSupDstOffPtr
        (eAdd (eV dvScore0) (eAdd (eC s1LocSize) (eAdd (eMul (eC 2) nI_E) nE_E))),
      hAssign dvHeap
        (eAdd (eV dvScore0) (eAdd (eC s1LocSize) (eMul (eC 2) (eAdd nI_E nE_E)))),
      hAssign dvTmp1 (eAdd vhPE (eMul (eC 10) (eV dvS1Vert))),
      hForRange dvI dvIBnd (eC 0) (eC 10)
        (hStore (eAdd (eV dvScore0) (eAdd (eC s1LocDSrcPtr) (eV dvI)))
          (eLoad (eAdd (eV dvTmp1) (eV dvI)))),
      hAssign dvAcc1 (eC 0),
      hS1CompSegOff s1LocDemSrcOffPtr s1LocDSrcPtr s1LocDSrcLen s1OffNI s1OffDemIncPtr 0
        (eV dvS1APtr) (eC 0),
      hS1CompSegOff s1LocDemDstOffPtr s1LocDDstPtr s1LocDDstLen s1OffNI s1OffDemIncPtr 1
        (eV dvS1APtr) (eC 0),
      hS1CompSegOff s1LocSupSrcOffPtr s1LocSSrcPtr s1LocSSrcLen s1OffNE s1OffSupIncPtr 0
        (eV dvS1SPtr) (eV dvS1ValS),
      hS1CompSegOff s1LocSupDstOffPtr s1LocSDstPtr s1LocSDstLen s1OffNE s1OffSupIncPtr 1
        (eV dvS1SPtr) (eV dvS1ValS),
      hAssign dvS1NIn (eV dvAcc1),
      hStoreLoc s1LocNIn (eV dvAcc1),
      hAssign dvTmp1 (eC 0),
      hForRange dvE dvEBnd (eC 0) nE_E
        (mSeqList
          [ hAssign dvTmp2 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
            hIfZero (eUlt (eV dvTmp1) (eV dvTmp2)) .nop (hAssign dvTmp1 (eV dvTmp2)) ]),
      hStoreLoc s1LocPayMax (eV dvTmp1),
      hAssign dvTmp1 (eAdd refPE (eMul (eC 2) (eV dvS1Vert))),
      hAssign dvTmp2 (eLoad (eV dvTmp1)),
      hIfZero (eLoad (eAdd (eV dvTmp1) (eC 1)))
        (hStoreLoc s1LocRefOff
          (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupSrcOffPtr))) (eV dvTmp2))))
        (hStoreLoc s1LocRefOff
          (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupDstOffPtr))) (eV dvTmp2)))) ]

/-- Second half of `hS1CompOffsets`: computes all `S1Inst` region offsets, sets `dvS1NHid`,
and reserves the contiguous op header array at `dvS1OpsPtr`. -/
def hS1CompLayout : MemStmt :=
  let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
  let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
  let nI_E := tbl s1OffNI
  let nE_E := tbl s1OffNE
  let smE := tbl s1OffSm
  let SME := tbl s1OffSM
  let dmE := tbl s1OffDm
  let bjE := tbl s1OffBj
  let bsE := tbl s1OffBs
  let bSE := tbl s1OffBS
  let CSE := tbl s1OffCS
  let recSzE := tbl s1OffRecSize
  mSeqList
    [ hStoreLoc s1LocRecSize recSzE,
      hStoreLoc s1LocRSS (eAdd bjE bsE),
      hStoreLoc s1LocRInc (eAdd (loc s1LocRSS) (eMul nE_E bSE)),
      hStoreLoc s1LocCOff (eAdd (loc s1LocNIn) (eMul (eV dvS1Depth) recSzE)),
      hStoreLoc s1LocSelS (eAdd (eV dvS1ValS) (eAdd smE (eC 1))),
      hStoreLoc s1LocSelCs (eAdd bsE (eC 3)),
      hStoreLoc s1LocSelSize
        (eMul (eAdd (eMul (eAdd (eV dvS1Depth) (eC 1)) (loc s1LocSelS)) smE) (loc s1LocSelCs)),
      hStoreLoc s1LocSOff
        (eAdd (loc s1LocCOff) (eMul (eV dvS1Depth) (eMul (eV dvS1Wc) (eAdd CSE (eC 2))))),
      hStoreLoc s1LocPOff (eAdd (loc s1LocSOff) (loc s1LocSelSize)),
      hStoreLoc s1LocSpay (eAdd (loc s1LocPayMax) (eAdd SME (eC 1))),
      hStoreLoc s1LocPayCs (eAdd bSE (eC 3)),
      hStoreLoc s1LocPaySize
        (eMul (eAdd (eMul (eAdd (eV dvS1Depth) (eC 1)) (loc s1LocSpay)) SME) (loc s1LocPayCs)),
      hStoreLoc s1LocDOff
        (eAdd (loc s1LocPOff) (eMul (eC 2) (eMul nE_E (loc s1LocPaySize)))),
      hStoreLoc s1LocPadSize (eMul (eAdd (eV dvS1Depth) (eC 1)) dmE),
      hStoreLoc s1LocZOff
        (eAdd (loc s1LocDOff) (eMul (eC 2) (eMul nI_E (loc s1LocPadSize)))),
      hStoreLoc s1LocTotal (eAdd (loc s1LocZOff) (loc s1LocPayMax)),
      hAssign dvS1NHid (eSub (loc s1LocTotal) (loc s1LocNIn)),
      hAssign dvTmp1
        (eAdd (eC 23)
          (eAdd (tbl s1OffPayFinLen)
            (eAdd (tbl s1OffPayGrdLen)
              (eAdd (eMul (eC 2) (tbl s1OffPadOrdLen))
                (eAdd smE (eMul (tbl s1OffPayGrdLen) (eAdd SME (eC 11)))))))),
      hAssign dvS1OpsPtr (eV dvHeap),
      hAssign dvS1OpsLen (eC 0),
      hAssign dvHeap (eAdd (eV dvS1OpsPtr) (eMul (eC 7) (eV dvTmp1))) ]

/-- Combined offset/layout precomputation for `S1Inst` (`depth > 0`). -/
def hS1CompOffsets : MemStmt := .seq hS1CompOffsetsCore hS1CompLayout

lemma hS1CompOffsetsCore_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hS1CompOffsetsCore.AllSlotsLt (2 ^ w) := by
  dsimp only [hS1CompOffsetsCore]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvScore0 _ (dvLt h200) h32 (by decide) (dv200 h200)
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨(dv200 h200), trivial⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨(dv200 h200), ⟨trivial,
      ⟨(dv200 h200), trivial⟩⟩⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨(dv200 h200), ⟨trivial,
      ⟨trivial, ⟨(dv200 h200), trivial⟩⟩⟩⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨(dv200 h200), ⟨trivial,
      ⟨⟨trivial, ⟨(dv200 h200), trivial⟩⟩, ⟨(dv200 h200), trivial⟩⟩⟩⟩
  · exact hAssign_allSlotsLt w dvHeap _ (dvLt h200) h32 (by decide) ⟨(dv200 h200),
      ⟨trivial, ⟨trivial, ⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200),
        trivial⟩⟩⟩⟩⟩
  · exact hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide) ⟨⟨(dv200 h200),
      trivial⟩, ⟨trivial, (dv200 h200)⟩⟩
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32 (dv200 h200) (dvLt h200)
      (by decide) (by decide) trivial trivial ?_
    exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
      ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩
      ⟨(dv200 h200), (dv200 h200)⟩
  · exact hAssign_allSlotsLt w dvAcc1 _ (dvLt h200) h32 (by decide) trivial
  · exact hS1CompSegOff_allSlotsLt w _ _ _ _ _ _ h32 h200 (by decide) (by decide)
      (dv200 h200) trivial
  · exact hS1CompSegOff_allSlotsLt w _ _ _ _ _ _ h32 h200 (by decide) (by decide)
      (dv200 h200) trivial
  · exact hS1CompSegOff_allSlotsLt w _ _ _ _ _ _ h32 h200 (by decide) (by decide)
      (dv200 h200) (dv200 h200)
  · exact hS1CompSegOff_allSlotsLt w _ _ _ _ _ _ h32 h200 (by decide) (by decide)
      (dv200 h200) (dv200 h200)
  · exact hAssign_allSlotsLt w dvS1NIn _ (dvLt h200) h32 (by decide) (dv200 h200)
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) (dv200 h200)
  · exact hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide) trivial
  · refine hForRange_allSlotsLt w dvE dvEBnd _ _ _ h32 (dv200 h200) (dvLt h200)
      (by decide) (by decide) trivial ⟨(dv200 h200), trivial⟩ ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp2 _ (dvLt h200) h32 (by decide)
        ⟨(dv200 h200), (dv200 h200)⟩
    · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) ⟨(dv200 h200),
        (dv200 h200)⟩ trivial (hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide)
          (dv200 h200))
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) (dv200 h200)
  · exact hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide) ⟨⟨(dv200 h200),
      trivial⟩, ⟨trivial, (dv200 h200)⟩⟩
  · exact hAssign_allSlotsLt w dvTmp2 _ (dvLt h200) h32 (by decide) (dv200 h200)
  · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) ⟨(dv200 h200), trivial⟩
      (hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨(dv200 h200), trivial⟩,
        (dv200 h200)⟩)
      (hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨(dv200 h200), trivial⟩,
        (dv200 h200)⟩)

lemma hS1CompLayout_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hS1CompLayout.AllSlotsLt (2 ^ w) := by
  dsimp only [hS1CompLayout]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨(dv200 h200), trivial⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨(dv200 h200), trivial⟩,
      ⟨(dv200 h200), trivial⟩⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨(dv200 h200), trivial⟩,
      ⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), trivial⟩⟩⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨(dv200 h200), trivial⟩,
      ⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨(dv200 h200),
      ⟨⟨(dv200 h200), trivial⟩, trivial⟩⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨(dv200 h200), trivial⟩,
      trivial⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨⟨⟨(dv200 h200), trivial⟩,
      ⟨(dv200 h200), trivial⟩⟩, ⟨(dv200 h200), trivial⟩⟩,
      ⟨(dv200 h200), trivial⟩⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨(dv200 h200), trivial⟩,
      ⟨(dv200 h200), ⟨(dv200 h200), ⟨⟨(dv200 h200), trivial⟩,
        trivial⟩⟩⟩⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨(dv200 h200), trivial⟩,
      ⟨(dv200 h200), trivial⟩⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨(dv200 h200), trivial⟩,
      ⟨⟨(dv200 h200), trivial⟩, trivial⟩⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨(dv200 h200), trivial⟩,
      trivial⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨⟨⟨(dv200 h200), trivial⟩,
      ⟨(dv200 h200), trivial⟩⟩, ⟨(dv200 h200), trivial⟩⟩,
      ⟨(dv200 h200), trivial⟩⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨(dv200 h200), trivial⟩,
      ⟨trivial, ⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), trivial⟩⟩⟩⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨(dv200 h200), trivial⟩,
      ⟨(dv200 h200), trivial⟩⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨(dv200 h200), trivial⟩,
      ⟨trivial, ⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), trivial⟩⟩⟩⟩
  · exact hStoreLoc_allSlotsLt w _ _ h32 h200 (by decide) ⟨⟨(dv200 h200), trivial⟩,
      ⟨(dv200 h200), trivial⟩⟩
  · exact hAssign_allSlotsLt w dvS1NHid _ (dvLt h200) h32 (by decide)
      ⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), trivial⟩⟩
  · exact hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide) ⟨trivial, ⟨⟨(dv200 h200),
      trivial⟩, ⟨⟨(dv200 h200), trivial⟩, ⟨⟨trivial, ⟨(dv200 h200), trivial⟩⟩, ⟨⟨(dv200 h200),
      trivial⟩, ⟨⟨(dv200 h200), trivial⟩,
      ⟨⟨(dv200 h200), trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩
  · exact hAssign_allSlotsLt w dvS1OpsPtr _ (dvLt h200) h32 (by decide) (dv200 h200)
  · exact hAssign_allSlotsLt w dvS1OpsLen _ (dvLt h200) h32 (by decide) trivial
  · exact hAssign_allSlotsLt w dvHeap _ (dvLt h200) h32 (by decide) ⟨(dv200 h200),
      ⟨trivial, (dv200 h200)⟩⟩

lemma hS1CompOffsets_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hS1CompOffsets.AllSlotsLt (2 ^ w) :=
  ⟨hS1CompOffsetsCore_allSlotsLt w h32 h200, hS1CompLayout_allSlotsLt w h32 h200⟩

lemma hS1CompOffsets_maxConst {Bnd : ℕ} (h60 : 60 < Bnd) :
    hS1CompOffsets.maxConst < Bnd := by
  have h1 : hS1CompOffsetsCore.maxConst < Bnd := by
    dsimp only [hS1CompOffsetsCore]
    refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · exact hStoreLoc_maxConst (by dsimp only [s1LocDemSrcOffPtr]; omega)
        (by simp [HExpr.maxConst, s1LocSize]; omega)
    · exact hStoreLoc_maxConst (by dsimp only [s1LocDemDstOffPtr]; omega)
        (by simp [HExpr.maxConst, s1LocSize, s1OffNI]; omega)
    · exact hStoreLoc_maxConst (by dsimp only [s1LocSupSrcOffPtr]; omega)
        (by simp [HExpr.maxConst, s1LocSize, s1OffNI]; omega)
    · exact hStoreLoc_maxConst (by dsimp only [s1LocSupDstOffPtr]; omega)
        (by simp [HExpr.maxConst, s1LocSize, s1OffNI, s1OffNE]; omega)
    · simp [hAssign_maxConst, HExpr.maxConst, s1LocSize, s1OffNI, s1OffNE]; omega
    · simp [hAssign_maxConst, HExpr.maxConst, s1OffVertHdrPtr]; omega
    · rw [hForRange_maxConst]
      simp [hStore_maxConst, HExpr.maxConst, s1LocDSrcPtr]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · exact hS1CompSegOff_maxConst (by dsimp only [s1LocDemSrcOffPtr]; omega)
        (by dsimp only [s1LocDSrcPtr]; omega) (by dsimp only [s1LocDSrcLen]; omega)
        (by dsimp only [s1OffNI]; omega) (by dsimp only [s1OffDemIncPtr]; omega) (by omega)
        (by omega) (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
    · exact hS1CompSegOff_maxConst (by dsimp only [s1LocDemDstOffPtr]; omega)
        (by dsimp only [s1LocDDstPtr]; omega) (by dsimp only [s1LocDDstLen]; omega)
        (by dsimp only [s1OffNI]; omega) (by dsimp only [s1OffDemIncPtr]; omega) (by omega)
        (by omega) (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
    · exact hS1CompSegOff_maxConst (by dsimp only [s1LocSupSrcOffPtr]; omega)
        (by dsimp only [s1LocSSrcPtr]; omega) (by dsimp only [s1LocSSrcLen]; omega)
        (by dsimp only [s1OffNE]; omega) (by dsimp only [s1OffSupIncPtr]; omega) (by omega)
        (by omega) (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
    · exact hS1CompSegOff_maxConst (by dsimp only [s1LocSupDstOffPtr]; omega)
        (by dsimp only [s1LocSDstPtr]; omega) (by dsimp only [s1LocSDstLen]; omega)
        (by dsimp only [s1OffNE]; omega) (by dsimp only [s1OffSupIncPtr]; omega) (by omega)
        (by omega) (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · exact hStoreLoc_maxConst (by dsimp only [s1LocNIn]; omega)
        (by simp [HExpr.maxConst]; omega)
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · rw [hForRange_maxConst]
      have hb : (mSeqList [hAssign dvTmp2 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
          hIfZero (eUlt (eV dvTmp1) (eV dvTmp2)) .nop
            (hAssign dvTmp1 (eV dvTmp2))]).maxConst < Bnd := by
        refine mSeqList_maxConst_lt _ (by omega) fun s' hs' => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl | rfl <;> simp [hAssign_maxConst, hIfZero_maxConst, MemStmt.maxConst,
          HExpr.maxConst] <;> omega
      simp [HExpr.maxConst, s1OffNE]; omega
    · exact hStoreLoc_maxConst (by dsimp only [s1LocPayMax]; omega)
        (by simp [HExpr.maxConst]; omega)
    · simp [hAssign_maxConst, HExpr.maxConst, s1OffRefEndPtr]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · rw [hIfZero_maxConst]
      have hs1 := hStoreLoc_maxConst (Bnd := Bnd) (off := s1LocRefOff)
        (by dsimp only [s1LocRefOff]; omega)
        (valE := eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupSrcOffPtr))) (eV dvTmp2)))
        (by simp [HExpr.maxConst, s1LocSupSrcOffPtr]; omega)
      have hs2 := hStoreLoc_maxConst (Bnd := Bnd) (off := s1LocRefOff)
        (by dsimp only [s1LocRefOff]; omega)
        (valE := eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupDstOffPtr))) (eV dvTmp2)))
        (by simp [HExpr.maxConst, s1LocSupDstOffPtr]; omega)
      simp only [HExpr.maxConst]; omega
  have h2 : hS1CompLayout.maxConst < Bnd := by
    dsimp only [hS1CompLayout]
    refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      try simp only [hAssign_maxConst, hStoreLoc, hStore_maxConst, HExpr.maxConst, s1LocRecSize,
        s1LocRSS, s1LocRInc, s1LocCOff, s1LocSelS, s1LocSelCs, s1LocSelSize, s1LocSOff,
        s1LocPOff, s1LocSpay, s1LocPayCs, s1LocPaySize, s1LocDOff, s1LocPadSize, s1LocZOff,
        s1LocTotal, s1LocNIn, s1LocPayMax, s1OffNI, s1OffNE, s1OffSm, s1OffSM, s1OffDm, s1OffBj,
        s1OffBs, s1OffBS, s1OffCS, s1OffRecSize, s1OffPayFinLen, s1OffPayGrdLen,
        s1OffPadOrdLen]; omega
  dsimp only [hS1CompOffsets, MemStmt.maxConst]; omega

def s1CompOffsetsCoreCost (nI nE w : ℕ) : ℕ :=
  2000 * w + 24000 + (nI + nE) * (264 * w + 4000)

def s1CompLayoutCost (w : ℕ) : ℕ := 1600 * w + 13000

def s1CompOffsetsCost (nI nE w : ℕ) : ℕ :=
  s1CompOffsetsCoreCost nI nE w + s1CompLayoutCost w

private def hS1CompOffsetsCore_h9 : List MemStmt :=
  let nI_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))
  let nE_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))
  let vhPE := eLoad (eAdd (eV dvTblPtr) (eC s1OffVertHdrPtr))
  [ hAssign dvScore0 (eV dvHeap),
    hStoreLoc s1LocDemSrcOffPtr (eAdd (eV dvScore0) (eC s1LocSize)),
    hStoreLoc s1LocDemDstOffPtr (eAdd (eV dvScore0) (eAdd (eC s1LocSize) nI_E)),
    hStoreLoc s1LocSupSrcOffPtr
      (eAdd (eV dvScore0) (eAdd (eC s1LocSize) (eMul (eC 2) nI_E))),
    hStoreLoc s1LocSupDstOffPtr
      (eAdd (eV dvScore0) (eAdd (eC s1LocSize) (eAdd (eMul (eC 2) nI_E) nE_E))),
    hAssign dvHeap
      (eAdd (eV dvScore0) (eAdd (eC s1LocSize) (eMul (eC 2) (eAdd nI_E nE_E)))),
    hAssign dvTmp1 (eAdd vhPE (eMul (eC 10) (eV dvS1Vert))),
    hForRange dvI dvIBnd (eC 0) (eC 10)
      (hStore (eAdd (eV dvScore0) (eAdd (eC s1LocDSrcPtr) (eV dvI)))
        (eLoad (eAdd (eV dvTmp1) (eV dvI)))),
    hAssign dvAcc1 (eC 0) ]

private def hS1CompOffsetsCore_t12 : List MemStmt :=
  let nE_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))
  let refPE := eLoad (eAdd (eV dvTblPtr) (eC s1OffRefEndPtr))
  [ hS1CompSegOff s1LocDemSrcOffPtr s1LocDSrcPtr s1LocDSrcLen s1OffNI s1OffDemIncPtr 0
      (eV dvS1APtr) (eC 0),
    hS1CompSegOff s1LocDemDstOffPtr s1LocDDstPtr s1LocDDstLen s1OffNI s1OffDemIncPtr 1
      (eV dvS1APtr) (eC 0),
    hS1CompSegOff s1LocSupSrcOffPtr s1LocSSrcPtr s1LocSSrcLen s1OffNE s1OffSupIncPtr 0
      (eV dvS1SPtr) (eV dvS1ValS),
    hS1CompSegOff s1LocSupDstOffPtr s1LocSDstPtr s1LocSDstLen s1OffNE s1OffSupIncPtr 1
      (eV dvS1SPtr) (eV dvS1ValS),
    hAssign dvS1NIn (eV dvAcc1),
    hStoreLoc s1LocNIn (eV dvAcc1),
    hAssign dvTmp1 (eC 0),
    hForRange dvE dvEBnd (eC 0) nE_E
      (mSeqList
        [ hAssign dvTmp2 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
          hIfZero (eUlt (eV dvTmp1) (eV dvTmp2)) .nop (hAssign dvTmp1 (eV dvTmp2)) ]),
    hStoreLoc s1LocPayMax (eV dvTmp1),
    hAssign dvTmp1 (eAdd refPE (eMul (eC 2) (eV dvS1Vert))),
    hAssign dvTmp2 (eLoad (eV dvTmp1)),
    hIfZero (eLoad (eAdd (eV dvTmp1) (eC 1)))
      (hStoreLoc s1LocRefOff
        (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupSrcOffPtr))) (eV dvTmp2))))
      (hStoreLoc s1LocRefOff
        (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupDstOffPtr))) (eV dvTmp2)))) ]

private def hS1CompOffsetsCore_s4 : List MemStmt := hS1CompOffsetsCore_t12.take 4
private def hS1CompOffsetsCore_s2a : List MemStmt := hS1CompOffsetsCore_s4.take 2
private def hS1CompOffsetsCore_s10 : List MemStmt := hS1CompOffsetsCore_s2a.take 1
private def hS1CompOffsetsCore_s11 : List MemStmt := hS1CompOffsetsCore_s2a.drop 1
private def hS1CompOffsetsCore_s2b : List MemStmt := hS1CompOffsetsCore_s4.drop 2
private def hS1CompOffsetsCore_s12 : List MemStmt := hS1CompOffsetsCore_s2b.take 1
private def hS1CompOffsetsCore_s13 : List MemStmt := hS1CompOffsetsCore_s2b.drop 1
private def hS1CompOffsetsCore_t8 : List MemStmt := hS1CompOffsetsCore_t12.drop 4

private lemma core_h5_cost_le (w : ℕ) :
    let nI_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))
    let nE_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))
    hExprCost w (eAdd (eV dvScore0) (eAdd (eC s1LocSize) (eAdd (eMul (eC 2) nI_E) nE_E))) + 114 ≤
      66 * w + 600 := by
  dsimp only [hExprCost]; omega

private lemma hS1CompOffsetsCore_vh {w R A u : ℕ} {Dc wm7 om : ℕ → ℕ}
    (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w) (h10_w : 10 < 2 ^ w)
    {basePtr locPtr vhP statLen : ℕ}
    (hBase200 : 200 ≤ basePtr) (hLoc200 : basePtr + statLen ≤ locPtr)
    (hLocS_w : locPtr + s1LocSize < 2 ^ w) (hvh_ge : basePtr ≤ vhP) (hvh_w : vhP + 10 ≤ basePtr +
      statLen)
    (hwm7_lt : ∀ x, wm7 x < 2 ^ w) (hm7_sc : wm7 dvScore0 = locPtr) (hv7 : wm7 dvTmp1 = vhP)
    {rem7 : ℕ} (hrem7 : (18 + 24) + (18 + 24) + (10 * (350 + 174) + 36) ≤ rem7) :
    ∃ wm8 rem8,
      evalMemStmt w R A u Dc
        (hForRange dvI dvIBnd (eC 0) (eC 10)
          (hStore (eAdd (eV dvScore0) (eAdd (eC s1LocDSrcPtr) (eV dvI)))
            (eLoad (eAdd (eV dvTmp1) (eV dvI)))))
        wm7 om rem7 = some (wm8, om, rem8) ∧
      rem7 - ((18 + 24) + (18 + 24) + (10 * (350 + 174) + 36)) ≤ rem8 ∧
      (∀ j < 10, wm8 (locPtr + s1LocDSrcPtr + j) = wm7 (vhP + j)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd] →
        (x < locPtr + s1LocDSrcPtr ∨ locPtr + s1LocDSrcPtr + 10 ≤ x) → wm8 x = wm7 x) := by
  let keptVH : List ℕ := [dvI, dvIBnd]
  let InvVH : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ 10 ∧ wm' dvIBnd = 10 ∧ wm' dvI = 10 - n ∧
    (∀ j < 10 - n, wm' (locPtr + s1LocDSrcPtr + j) = wm7 (vhP + j)) ∧
    (∀ x, 32 ≤ x → x ∉ keptVH →
      (x < locPtr + s1LocDSrcPtr ∨ locPtr + s1LocDSrcPtr + 10 ≤ x) → wm' x = wm7 x)
  have hInvVH_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvVH n w1 → InvVH n w2 :=
    fun n w1 w2 h12 ⟨hn, hb, hi, hj, hoth⟩ =>
      ⟨hn, (h12 dvIBnd (by decide)).symm.trans hb, (h12 dvI (by decide)).symm.trans hi,
        fun j hj' => (h12 _ (by omega)).symm.trans (hj j hj'),
        fun x hx hnot hdis => (h12 x hx).symm.trans (hoth x hx hnot hdis)⟩
  have hInvVH_init : ∀ w1,
      (∀ x, 32 ≤ x → w1 x = Function.update (Function.update wm7 dvI 0) dvIBnd 10 x) →
      InvVH (10 - 0) w1 := by
    intro w1 h1
    refine ⟨le_rfl, ?_, ?_, fun j hj => absurd hj (by omega), fun x hx hnot _ => ?_⟩
    · rw [h1 dvIBnd (by decide), Function.update_self]
    · rw [h1 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]
    · have hnb : x ≠ dvIBnd := fun h => hnot (by simp [keptVH, h])
      have hni : x ≠ dvI := fun h => hnot (by simp [keptVH, h])
      rw [h1 x hx, Function.update_of_ne hnb, Function.update_of_ne hni]
  have hInvVH_lo : ∀ n w', InvVH n w' → w' dvIBnd = 10 ∧ w' dvI = 10 - n ∧
      (0 < n → w' dvI < 10) := fun n w' ⟨hn, hb, hi, _, _⟩ => ⟨hb, hi, fun _ => by omega⟩
  have hStepVH : ∀ n wm' om' rem', 0 < n → InvVH n wm' → (∀ x, wm' x < 2 ^ w) → 350 ≤ rem' →
      ∃ wmA omA remA,
        evalMemStmt w R A u Dc
          (hStore (eAdd (eV dvScore0) (eAdd (eC s1LocDSrcPtr) (eV dvI)))
            (eLoad (eAdd (eV dvTmp1) (eV dvI)))) wm' om' rem' = some (wmA, omA, remA) ∧
        rem' - 350 ≤ remA ∧ wmA dvI = wm' dvI ∧ wmA dvIBnd = wm' dvIBnd ∧
        InvVH (n - 1) (Function.update wmA dvI (wm' dvI + 1)) := by
    intro n wm' om' rem' hn ⟨hn_le, hb', hi', hj', hoth'⟩ hwm' hrem'
    let k := 10 - n
    have hk_lt : k < 10 := by omega
    have hm'_sc : wm' dvScore0 = locPtr :=
      (hoth' dvScore0 (by decide) (by decide) (Or.inl (by dsimp only [dvScore0]; omega))).trans
        hm7_sc
    have hm'_t1 : wm' dvTmp1 = vhP :=
      (hoth' dvTmp1 (by decide) (by decide) (Or.inl (by dsimp only [dvTmp1]; omega))).trans hv7
    have hm'_vk : wm' (vhP + k) = wm7 (vhP + k) :=
      hoth' _ (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega))
    have heA : evalHExpr w R A Dc wm' (eAdd (eV dvScore0) (eAdd (eC s1LocDSrcPtr) (eV dvI))) =
        some (locPtr + s1LocDSrcPtr + k) := by
      rw [add_assoc]
      exact evalHExpr_add (emit_eV hm'_sc) (evalHExpr_add (emit_eC (dvLt h200)) (emit_eV hi')
        (by dsimp only [s1LocDSrcPtr, s1LocSize] at hLocS_w ⊢; omega))
        (by dsimp only [s1LocDSrcPtr, s1LocSize] at hLocS_w ⊢; omega)
    have heV_in : evalHExpr w R A Dc wm' (eAdd (eV dvTmp1) (eV dvI)) = some (vhP + k) :=
      evalHExpr_add (emit_eV hm'_t1) (emit_eV hi') (by omega)
    obtain ⟨wmA, remA, hevA, hremA, hvA, hfrA⟩ :=
      evalMemStmt_hStore (addrE := eAdd (eV dvScore0) (eAdd (eC s1LocDSrcPtr) (eV dvI)))
        (valE := eLoad (eAdd (eV dvTmp1) (eV dvI))) (om := om') (rem := rem')
        (by omega) (by decide) (by decide)
        ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩ ⟨(dv200 h200), (dv200 h200)⟩ hwm'
        ⟨trivial, ⟨trivial, trivial⟩⟩ ⟨⟨trivial, trivial⟩, vhP + k, heV_in, by omega⟩ heA
        ((evalHExpr_load heV_in).trans (by rw [hm'_vk]))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hremA
    refine ⟨wmA, om', remA, hevA, sub_le_of_le hremA (by decide),
      hfrA dvI (by decide) (by dsimp only [dvI]; omega),
      hfrA dvIBnd (by decide) (by dsimp only [dvIBnd]; omega),
      ⟨by omega, ?_, ?_, fun j hj => ?_, fun x hx hnot hdis => ?_⟩⟩
    · rw [Function.update_of_ne (by decide)]
      exact (hfrA dvIBnd (by decide) (by dsimp only [dvIBnd]; omega)).trans hb'
    · rw [Function.update_self, hi']; omega
    · rw [Function.update_of_ne (by dsimp only [dvI]; omega)]
      rcases Nat.lt_or_eq_of_le (by omega : j ≤ k) with hlt | rfl
      · exact (hfrA _ (by omega) (by omega)).trans (hj' j (by omega))
      · exact hvA
    · rw [Function.update_of_ne (fun h => hnot (by simp [keptVH, h]))]
      exact (hfrA x hx (by omega)).trans (hoth' x hx hnot hdis)
  obtain ⟨wm8, om8, rem8, hev8, hrem8, hIF8⟩ :=
    evalMemStmt_hForRange_run (by omega) dvI dvIBnd (dv200 h200) (dv200 h200)
      (by decide) (eC 0) (eC 10) _ 350 (by decide) (by decide) trivial trivial wm7 om rem7 0 10
      hwm7_lt trivial (emit_eC (Nat.two_pow_pos w)) (fun _ _ => ⟨trivial, emit_eC h10_w⟩)
      (Nat.zero_le _) (by omega) InvVH hInvVH_fr hInvVH_init hInvVH_lo hStepVH
      (by dsimp only [hExprCost]; exact hrem7)
  rw [evalMemStmt_hForRange_om_eq (by omega) (hStore_noStoreOut _ _) hev8] at hev8
  rcases hIF8 with ⟨_, _, _, hvh8, hoth8⟩
  dsimp only [hExprCost] at hrem8
  exact ⟨wm8, rem8, hev8, hrem8, hvh8, hoth8⟩

private def hS1CompOffsetsCore_h4_s : List MemStmt := hS1CompOffsetsCore_h9.take 4
private def hS1CompOffsetsCore_h5b_s : List MemStmt := hS1CompOffsetsCore_h9.drop 4

private lemma core_h4_cost_le (w : ℕ) :
    let nI_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))
    (((hExprCost w (eV dvHeap) + 24) +
      (hExprCost w (eAdd (eV dvScore0) (eC s1LocSize)) + 114)) +
      (hExprCost w (eAdd (eV dvScore0) (eAdd (eC s1LocSize) nI_E)) + 114)) +
      (hExprCost w (eAdd (eV dvScore0) (eAdd (eC s1LocSize) (eMul (eC 2) nI_E))) + 114) ≤
    120 * w + 1200 := by
  dsimp only [hExprCost]; omega

private lemma hS1CompOffsetsCore_h4 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hHp : wm dvHeap = locPtr) (v : Fin (Fintype.card N.V)) (hVt : wm dvS1Vert = v.val)
    {rem : ℕ} (hrem : 120 * w + 1200 ≤ rem) :
    ∃ wm4 rem4,
      evalMemStmt w R A u Dc (mSeqList hS1CompOffsetsCore_h4_s) wm om rem =
        some (wm4, om, rem4) ∧
      rem - (120 * w + 1200) ≤ rem4 ∧
      wm4 dvScore0 = locPtr ∧
      wm4 (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
      wm4 (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I ∧
      wm4 (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I ∧
      (∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → x ≠ dvScore0 → wm4 x = wm x) := by
  let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let nI_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))
  let nE_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))
  let vhPE := eLoad (eAdd (eV dvTblPtr) (eC s1OffVertHdrPtr))
  let refPE := eLoad (eAdd (eV dvTblPtr) (eC s1OffRefEndPtr))
  let vv := (Fintype.equivFin N.V).symm v
  have h200 : 200 ≤ 2 ^ w := by omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h10_w : 10 < 2 ^ w := by calc 10 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h2_half : 2 < 2 ^ (w - 1) := by calc 2 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hnI_w : nI < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hnE_w : nE < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hnV_w : nV < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hv_w : v.val < 2 ^ (w - 1) := lt_trans v.isLt hnV_w
  have h200L : 200 ≤ locPtr := by omega
  have hLocS_w : locPtr + s1LocSize < 2 ^ w := by omega
  have hHdrLe : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hHdrLt : ∀ off, off < s1HdrSize →
      basePtr + off < 2 ^ w ∧ 200 ≤ basePtr + off ∧
        (basePtr + off < locPtr ∨ locPtr + s1LocSize ≤ basePtr + off) :=
    fun _ _ => ⟨by omega, by omega, Or.inl (by omega)⟩
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (om := om) (rem := rem)
      (dst := dvScore0) (e := eV dvHeap) (by omega) (by decide) (dv200 h200) hwm
      trivial
      (emit_eV hHp)
      (show hExprCost w (eV dvHeap) + 24 ≤ rem by
        dsimp only [nI_E, nE_E, vhPE, refPE, hExprCost]
        omega)
  dsimp only [nI_E, nE_E, vhPE, refPE, hExprCost] at hrem1
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hm1_nI : wm1 (basePtr + s1OffNI) = nI :=
    (hfr1 _ (by omega) (by dsimp only [dvScore0]; omega)).trans hS1.hdr_nI
  have hm1_nE : wm1 (basePtr + s1OffNE) = nE :=
    (hfr1 _ (by omega) (by dsimp only [dvScore0]; omega)).trans hS1.hdr_nE
  have hm1_tbl : wm1 dvTblPtr = basePtr := (hfr1 dvTblPtr (by decide) (by decide)).trans hTbl
  obtain ⟨hl1_nI, he1_nI⟩ := hLoadTbl_eval (w := w) (R := R) (A := A) (Dc := Dc) (dvLt h200)
    (hHdrLt _ (by decide)).1 (hHdrLt _ (by decide)).2.1 hm1_tbl hm1_nI
  obtain ⟨hl1_nE, he1_nE⟩ := hLoadTbl_eval (w := w) (R := R) (A := A) (Dc := Dc) (dvLt h200)
    (hHdrLt _ (by decide)).1 (hHdrLt _ (by decide)).2.1 hm1_tbl hm1_nE
  let pDS := locPtr + s1LocSize
  let pDD := locPtr + s1LocSize + nI
  let pSS := locPtr + s1LocSize + 2 * nI
  let pSD := locPtr + s1LocSize + 2 * nI + nE
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem1)
      (off := s1LocDemSrcOffPtr) (valE := eAdd (eV dvScore0) (eC s1LocSize))
      (by omega) h200 (dvLt h200) (addOffLt (s := s1LocSize) (by omega)) (by decide)
      ⟨(dv200 h200), trivial⟩ hwm1_lt hv1 ⟨trivial, trivial⟩
      (evalHExpr_add (emit_eV hv1) (emit_eC (dvLt h200)) hLocS_w)
      (show hExprCost w _ + 114 ≤ rem1 by
        dsimp only [nI_E, nE_E, vhPE, refPE, hExprCost]
        omega)
  dsimp only [nI_E, nE_E, vhPE, refPE, hExprCost] at hrem2
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have hk2 : ∀ x, 32 ≤ x → x ≠ locPtr + s1LocDemSrcOffPtr → x ≠ dvScore0 → wm2 x = wm x :=
    fun x hx hnl hns => (hfr2 x hx hnl).trans (hfr1 x hx hns)
  obtain ⟨hl2_nI, he2_nI⟩ := hLoadTbl_eval (w := w) (dvLt h200) (hHdrLt _ (by decide)).1 (hHdrLt _
    (by decide)).2.1
    ((hk2 dvTblPtr (by decide) (by dsimp only [dvTblPtr]; omega) (by decide)).trans hTbl)
    ((hk2 _ (by omega) (neAddOfOut (hHdrLt s1OffNI (by decide)).2.2)
      (by dsimp only [dvScore0]; omega)).trans hS1.hdr_nI)
  have hm2_sc : wm2 dvScore0 = locPtr := (hfr2 dvScore0 (by decide) (dvNeB (by omega))).trans hv1
  obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem2)
      (off := s1LocDemDstOffPtr) (valE := eAdd (eV dvScore0) (eAdd (eC
      s1LocSize) nI_E)) (by omega) h200 (dvLt h200) (addOffLt (s := s1LocSize) (by omega))
      (by decide)
      ⟨(dv200 h200), ⟨trivial, ⟨(dv200 h200), trivial⟩⟩⟩ hwm2_lt hm2_sc
      ⟨trivial, ⟨trivial, hl2_nI⟩⟩
      (evalHExpr_add (emit_eV hm2_sc) (evalHExpr_add (emit_eC (dvLt h200)) he2_nI (by omega))
        (by omega))
      (show hExprCost w _ + 114 ≤ rem2 by
        dsimp only [nI_E, nE_E, vhPE, refPE, hExprCost]
        omega)
  dsimp only [nI_E, nE_E, vhPE, refPE, hExprCost] at hrem3
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3
    hwm2_lt).2
  have hk3 : ∀ x, 32 ≤ x → x ≠ locPtr + s1LocDemDstOffPtr → x ≠ locPtr + s1LocDemSrcOffPtr →
      x ≠ dvScore0 → wm3 x = wm x := fun x hx h1 h2 hns =>
    (hfr3 x hx h1).trans (hk2 x hx h2 hns)
  obtain ⟨hl3_nI, he3_nI⟩ := hLoadTbl_eval (w := w) (dvLt h200) (hHdrLt _ (by decide)).1 (hHdrLt _
    (by decide)).2.1
    ((hk3 dvTblPtr (by decide) (dvNeB (by omega)) (dvNeB (by omega)) (by decide)).trans hTbl)
    ((hk3 _ (by omega) (neAddOfOut (hHdrLt s1OffNI (by decide)).2.2) (neAddOfOut (hHdrLt s1OffNI
      (by decide)).2.2) (by dsimp only [dvScore0]; omega)).trans hS1.hdr_nI)
  have hm3_sc : wm3 dvScore0 = locPtr := (hfr3 dvScore0 (by decide) (dvNeB (by omega))).trans hm2_sc
  have he4v : evalHExpr w R A Dc wm3 (eAdd (eV dvScore0) (eAdd (eC s1LocSize)
      (eMul (eC 2) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))))) = some pSS := by
    rw [show pSS = locPtr + (s1LocSize + 2 * nI) by dsimp only [pSS]; omega]
    exact evalHExpr_add (emit_eV hm3_sc) (evalHExpr_add (emit_eC (dvLt h200))
      (evalHExpr_mul (emit_eC h2_w) he3_nI (by omega) hnI_w) (by omega)) (by omega)
  obtain ⟨wm4, rem4, hev4, hrem4, hv4, hfr4⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem3)
      (off := s1LocSupSrcOffPtr) (valE := eAdd (eV dvScore0) (eAdd (eC
      s1LocSize) (eMul (eC 2) nI_E))) (by omega) h200 (dvLt h200) (addOffLt (s := s1LocSize)
      (by omega)) (by decide)
      ⟨(dv200 h200), ⟨trivial, ⟨trivial, ⟨(dv200 h200), trivial⟩⟩⟩⟩ hwm3_lt hm3_sc
      ⟨trivial, ⟨trivial, ⟨trivial, hl3_nI⟩⟩⟩ he4v
      (show hExprCost w _ + 114 ≤ rem3 by
        dsimp only [nI_E, nE_E, vhPE, refPE, hExprCost]
        omega)
  dsimp only [nI_E, nE_E, vhPE, refPE, hExprCost] at hrem4
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem3 _ wm3 om wm4 om rem4 hev4
    hwm3_lt).2
  have hk4 : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → x ≠ dvScore0 → wm4 x = wm x :=
    fun x hx hdis hns => (hfr4 x hx (neAddOfOut hdis)).trans
      (hk3 x hx (neAddOfOut hdis) (neAddOfOut hdis) hns)
  have hev34 := hMemStmt_seq_eq (by omega) hwm2_lt hev3 hev4
  have hev24 := hMemStmt_seq_eq (by omega) hwm1_lt hev2 hev34
  have hev14 := hMemStmt_seq_eq (by omega) hwm hev1 hev24
  have hc14 : rem - (120 * w + 1200) ≤ rem4 := sub_le_of_le
    (sub_le_chain (sub_le_chain (sub_le_chain hrem1 hrem2) hrem3) hrem4) (core_h4_cost_le w)
  exact ⟨wm4, rem4, hev14, hc14,
    (hfr4 dvScore0 (by decide) (dvNeB (by omega))).trans
      ((hfr3 dvScore0 (by decide) (dvNeB (by omega))).trans
        ((hfr2 dvScore0 (by decide) (dvNeB (by omega))).trans hv1)),
    (hfr4 _ (by omega) (by dsimp only [s1LocDemSrcOffPtr, s1LocSupSrcOffPtr]; omega)).trans
      ((hfr3 _ (by omega) (by dsimp only [s1LocDemSrcOffPtr, s1LocDemDstOffPtr]; omega)).trans hv2),
    (hfr4 _ (by omega) (by dsimp only [s1LocDemDstOffPtr, s1LocSupSrcOffPtr]; omega)).trans
      (hv3.trans (add_assoc _ _ _).symm),
    hv4, hk4⟩

private lemma hS1CompOffsetsCore_head {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hHp : wm dvHeap = locPtr) (v : Fin (Fintype.card N.V)) (hVt : wm dvS1Vert = v.val)
    {rem : ℕ} (hrem : 400 * w + 8000 ≤ rem) :
    let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
    let vhP := wm (basePtr + s1OffVertHdrPtr) + 10 * v.val
    ∃ wm9 rem9,
      evalMemStmt w R A u Dc (mSeqList hS1CompOffsetsCore_h9) wm om rem =
        some (wm9, om, rem9) ∧
      rem - (400 * w + 8000) ≤ rem9 ∧
      wm9 dvScore0 = locPtr ∧ wm9 dvHeap = arrEnd ∧ wm9 dvAcc1 = 0 ∧
      wm9 (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
      wm9 (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I ∧
      wm9 (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I ∧
      wm9 (locPtr + s1LocSupDstOffPtr) =
        locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ∧
      (∀ j < 10, wm9 (locPtr + s1LocDSrcPtr + j) = wm (vhP + j)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvAcc1, dvI, dvIBnd, dvTmp1] →
        (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm9 x = wm x) := by
  intro arrEnd _vhP
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let nI_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))
  let nE_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))
  let vhPE := eLoad (eAdd (eV dvTblPtr) (eC s1OffVertHdrPtr))
  let refPE := eLoad (eAdd (eV dvTblPtr) (eC s1OffRefEndPtr))
  let vv := (Fintype.equivFin N.V).symm v
  have h200 : 200 ≤ 2 ^ w := by omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h10_w : 10 < 2 ^ w := by calc 10 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h2_half : 2 < 2 ^ (w - 1) := by calc 2 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hnI_w : nI < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hnE_w : nE < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hnV_w : nV < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hv_w : v.val < 2 ^ (w - 1) := lt_trans v.isLt hnV_w
  have h200L : 200 ≤ locPtr := by omega
  have hLocS_w : locPtr + s1LocSize < 2 ^ w := by omega
  have hHdrLe : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hHdrLt : ∀ off, off < s1HdrSize →
      basePtr + off < 2 ^ w ∧ 200 ≤ basePtr + off ∧
        (basePtr + off < locPtr ∨ locPtr + s1LocSize ≤ basePtr + off) :=
    fun _ _ => ⟨by omega, by omega, Or.inl (by omega)⟩
  let pDS := locPtr + s1LocSize
  let pDD := locPtr + s1LocSize + nI
  let pSS := locPtr + s1LocSize + 2 * nI
  let pSD := locPtr + s1LocSize + 2 * nI + nE
  obtain ⟨wm4, rem4, hev14, hrem4, hm4_sc, hm4_l1, hm4_l2, hm4_l3, hk4⟩ :=
    hS1CompOffsetsCore_h4 S E hw hBase200 hLoc200 hLocW hEO (om := om) (rem := rem)
      hwm hS1 hTbl hHp v hVt (by omega)
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm4 om rem4 hev14 hwm).2
  obtain ⟨hl4_nI, he4_nI⟩ := hLoadTbl_eval (w := w) (dvLt h200) (hHdrLt _ (by decide)).1 (hHdrLt _
    (by decide)).2.1
    ((hk4 dvTblPtr (by decide) (by dsimp only [dvTblPtr]; omega) (by decide)).trans hTbl)
    ((hk4 _ (by omega) (hHdrLt s1OffNI (by decide)).2.2 (by dsimp only [dvScore0]; omega)).trans
      hS1.hdr_nI)
  obtain ⟨hl4_nE, he4_nE⟩ := hLoadTbl_eval (w := w) (dvLt h200) (hHdrLt _ (by decide)).1 (hHdrLt _
    (by decide)).2.1
    ((hk4 dvTblPtr (by decide) (by dsimp only [dvTblPtr]; omega) (by decide)).trans hTbl)
    ((hk4 _ (by omega) (hHdrLt s1OffNE (by decide)).2.2 (by dsimp only [dvScore0]; omega)).trans
      hS1.hdr_nE)
  have he5v : evalHExpr w R A Dc wm4 (eAdd (eV dvScore0) (eAdd (eC s1LocSize)
      (eAdd (eMul (eC 2) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))))
        (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))))) = some pSD := by
    rw [show pSD = locPtr + (s1LocSize + (2 * nI + nE)) by dsimp only [pSD]; omega]
    exact evalHExpr_add (emit_eV hm4_sc) (evalHExpr_add (emit_eC (dvLt h200))
      (evalHExpr_add (evalHExpr_mul (emit_eC h2_w) he4_nI (by omega) hnI_w) he4_nE (by omega))
      (by omega)) (by omega)
  obtain ⟨wm5, rem5, hev5, hrem5, hv5, hfr5⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem4)
      (off := s1LocSupDstOffPtr) (valE := eAdd (eV dvScore0) (eAdd (eC
      s1LocSize) (eAdd (eMul (eC 2) nI_E) nE_E))) (by omega) h200 (dvLt h200) (addOffLt (s
      := s1LocSize) (by omega)) (by decide)
      ⟨(dv200 h200), ⟨trivial, ⟨⟨trivial, ⟨(dv200 h200), trivial⟩⟩,
        ⟨(dv200 h200), trivial⟩⟩⟩⟩ hwm4_lt hm4_sc
      ⟨trivial, ⟨trivial, ⟨⟨trivial, hl4_nI⟩, hl4_nE⟩⟩⟩ he5v
      (le_trans (core_h5_cost_le w) (by omega))
  have hrem5' : rem4 - (66 * w + 600) ≤ rem5 := le_trans (Nat.sub_le_sub_left (core_h5_cost_le w) _)
    hrem5
  have hwm5_lt := (evalMemStmt_props w R A u Dc (by omega) rem4 _ wm4 om wm5 om rem5 hev5
    hwm4_lt).2
  have hk5 : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → x ≠ dvScore0 → wm5 x = wm x :=
    fun x hx hdis hns => (hfr5 x hx (neAddOfOut hdis)).trans (hk4 x hx hdis hns)
  obtain ⟨hl5_nI, he5_nI⟩ := hLoadTbl_eval (w := w) (dvLt h200) (hHdrLt _ (by decide)).1 (hHdrLt _
    (by decide)).2.1
    ((hk5 dvTblPtr (by decide) (by dsimp only [dvTblPtr]; omega) (by decide)).trans hTbl)
    ((hk5 _ (by omega) (hHdrLt s1OffNI (by decide)).2.2 (by dsimp only [dvScore0]; omega)).trans
      hS1.hdr_nI)
  obtain ⟨hl5_nE, he5_nE⟩ := hLoadTbl_eval (w := w) (dvLt h200) (hHdrLt _ (by decide)).1 (hHdrLt _
    (by decide)).2.1
    ((hk5 dvTblPtr (by decide) (by dsimp only [dvTblPtr]; omega) (by decide)).trans hTbl)
    ((hk5 _ (by omega) (hHdrLt s1OffNE (by decide)).2.2 (by dsimp only [dvScore0]; omega)).trans
      hS1.hdr_nE)
  have hm5_sc : wm5 dvScore0 = locPtr := (hfr5 dvScore0 (by decide) (dvNeB (by omega))).trans hm4_sc
  have he6 : evalHExpr w R A Dc wm5 (eAdd (eV dvScore0) (eAdd (eC s1LocSize)
      (eMul (eC 2) (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))
        (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))))))) = some arrEnd := by
    rw [show arrEnd = locPtr + (s1LocSize + 2 * (nI + nE)) by dsimp only [arrEnd]; omega]
    have hIE_half : nI + nE < 2 ^ (w - 1) := by
      have := hEO.small_lt; dsimp only [nI, nE]; omega
    exact evalHExpr_add (emit_eV hm5_sc) (evalHExpr_add (emit_eC (dvLt h200))
      (evalHExpr_mul (emit_eC h2_w) (evalHExpr_add he5_nI he5_nE (by omega))
        (by omega) hIE_half) (by omega)) (by omega)
  obtain ⟨wm6, rem6, hev6, hrem6, hv6, hfr6⟩ :=
    evalMemStmt_hAssign (om := om) (rem := rem5)
      (dst := dvHeap) (e := eAdd (eV dvScore0) (eAdd (eC s1LocSize) (eMul (eC 2)
      (eAdd nI_E nE_E)))) (by omega) (by decide)
      ⟨(dv200 h200), ⟨trivial, ⟨trivial, ⟨⟨(dv200 h200), trivial⟩,
        ⟨(dv200 h200), trivial⟩⟩⟩⟩⟩ hwm5_lt ⟨trivial, ⟨trivial, ⟨trivial, ⟨hl5_nI,
      hl5_nE⟩⟩⟩⟩ he6 (show hExprCost w _ + 24 ≤ rem5 by
      dsimp only [nI_E, nE_E, vhPE, refPE, hExprCost]
      omega)
  dsimp only [nI_E, nE_E, vhPE, refPE, hExprCost] at hrem6
  have hwm6_lt := (evalMemStmt_props w R A u Dc (by omega) rem5 _ wm5 om wm6 om rem6 hev6
    hwm5_lt).2
  have hk6 : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap] → (x < locPtr ∨ locPtr + s1LocSize ≤ x) →
      wm6 x = wm x := fun x hx hnot hdis =>
    (hfr6 x hx (fun h => hnot (by simp [h]))).trans (hk5 x hx hdis (fun h => hnot (by simp [h])))
  have hm6_vhPtr : wm6 (basePtr + s1OffVertHdrPtr) = wm (basePtr + s1OffVertHdrPtr) :=
    hk6 _ (by omega) (not_mem_of_200 (by decide) (by omega)) (hHdrLt s1OffVertHdrPtr
      (by decide)).2.2
  have hm6_vert : wm6 dvS1Vert = v.val :=
    (hk6 dvS1Vert (by decide) (by decide) (by dsimp only [dvS1Vert]; omega)).trans hVt
  let vhP := wm (basePtr + s1OffVertHdrPtr) + 10 * v.val
  have hvh_le : wm (basePtr + s1OffVertHdrPtr) + 10 * nV ≤
      basePtr + (s1StaticWords S E libOff basePtr).length :=
        (s1MemOK_extra hS1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvh_ge : basePtr ≤ wm (basePtr + s1OffVertHdrPtr) :=
    (s1MemOK_extra hS1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h10v_w : 10 * v.val < 2 ^ w := by omega
  have hvh_w : vhP + 10 ≤ basePtr + (s1StaticWords S E libOff basePtr).length := by
    have : 10 * (v.val + 1) ≤ 10 * nV := Nat.mul_le_mul_left 10 v.isLt
    omega
  obtain ⟨hl6_vh, he6_vh⟩ := hLoadTbl_eval (w := w) (dvLt h200) (hHdrLt _ (by decide)).1 (hHdrLt _
    (by decide)).2.1
    ((hk6 dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)).trans hTbl) hm6_vhPtr
  have he7 : evalHExpr w R A Dc wm6
      (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffVertHdrPtr)))
        (eMul (eC 10) (eV dvS1Vert))) = some vhP := by
    exact evalHExpr_add he6_vh
      (evalHExpr_mul (emit_eC h10_w) (emit_eV hm6_vert) h10v_w hv_w) (by omega)
  obtain ⟨wm7, rem7, hev7, hrem7, hv7, hfr7⟩ :=
    evalMemStmt_hAssign (om := om) (rem := rem6)
      (dst := dvTmp1) (e := eAdd vhPE (eMul (eC 10) (eV dvS1Vert))) (by omega)
      (by decide)
      ⟨⟨(dv200 h200), trivial⟩, ⟨trivial, (dv200 h200)⟩⟩ hwm6_lt
      ⟨hl6_vh, ⟨trivial, trivial⟩⟩ he7
      (show hExprCost w _ + 24 ≤ rem6 by
        dsimp only [nI_E, nE_E, vhPE, refPE, hExprCost]
        omega)
  dsimp only [nI_E, nE_E, vhPE, refPE, hExprCost] at hrem7
  have hwm7_lt := (evalMemStmt_props w R A u Dc (by omega) rem6 _ wm6 om wm7 om rem7 hev7
    hwm6_lt).2
  have hk7 : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvTmp1] →
      (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm7 x = wm x := fun x hx hnot hdis =>
    (hfr7 x hx (fun h => hnot (by simp [h]))).trans
      (hk6 x hx (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h <;> exact hnot (by simp [h])) hdis)
  have hm7_sc : wm7 dvScore0 = locPtr :=
    (hfr7 dvScore0 (by decide) (by decide)).trans
      ((hfr6 dvScore0 (by decide) (by decide)).trans hm5_sc)
  have hm7_loc1 : wm7 (locPtr + s1LocDemSrcOffPtr) = pDS :=
    (hfr7 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans
      ((hfr6 _ (by omega) (by dsimp only [dvHeap]; omega)).trans
        ((hfr5 _ (by omega) neAddOfNe).trans
          hm4_l1))
  have hm7_loc2 : wm7 (locPtr + s1LocDemDstOffPtr) = pDD :=
    (hfr7 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans
      ((hfr6 _ (by omega) (by dsimp only [dvHeap]; omega)).trans
        ((hfr5 _ (by omega) neAddOfNe).trans
          hm4_l2))
  have hm7_loc3 : wm7 (locPtr + s1LocSupSrcOffPtr) = pSS :=
    (hfr7 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans
      ((hfr6 _ (by omega) (by dsimp only [dvHeap]; omega)).trans
        ((hfr5 _ (by omega) neAddOfNe).trans hm4_l3))
  have hm7_loc4 : wm7 (locPtr + s1LocSupDstOffPtr) = pSD :=
    (hfr7 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans
      ((hfr6 _ (by omega) (by dsimp only [dvHeap]; omega)).trans hv5)
  obtain ⟨wm8, rem8, hev8, hrem8, hvh8_7, hoth8⟩ :=
    hS1CompOffsetsCore_vh hw h200 h10_w hBase200 hLoc200 hLocS_w
      (hvh_ge.trans (Nat.le_add_right _ _)) hvh_w hwm7_lt hm7_sc hv7
      (om := om) (rem7 := rem7) (by omega)
  have hvh8 : ∀ j < 10, wm8 (locPtr + s1LocDSrcPtr + j) = wm (vhP + j) := fun j hj =>
    (hvh8_7 j hj).trans (hk7 _ (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inl
      (by omega)))
  have hwm8_lt := (evalMemStmt_props w R A u Dc (by omega) rem7 _ wm7 om wm8 om rem8 hev8
    hwm7_lt).2
  have hkeep8 : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvTmp1, dvI, dvIBnd] →
      (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm8 x = wm x := fun x hx hnot hdis =>
    (hoth8 x hx (fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> exact hnot (by simp [h])) (by
      dsimp only [s1LocDSrcPtr, s1LocSize] at hdis ⊢
      omega)).trans
      (hk7 x hx (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h <;> exact hnot (by simp [h])) hdis)
  have hm8_sc : wm8 dvScore0 = locPtr :=
    (hoth8 dvScore0 (by decide) (by decide) (by dsimp only [dvScore0]; omega)).trans hm7_sc
  have hm8_hp : wm8 dvHeap = arrEnd :=
    (hoth8 dvHeap (by decide) (by decide) (by dsimp only [dvHeap]; omega)).trans
      ((hfr7 dvHeap (by decide) (by decide)).trans hv6)
  have hm8_l1 : wm8 (locPtr + s1LocDemSrcOffPtr) = pDS :=
    (hoth8 _ (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by dsimp only [s1LocDemSrcOffPtr, s1LocDSrcPtr]; omega))).trans hm7_loc1
  have hm8_l2 : wm8 (locPtr + s1LocDemDstOffPtr) = pDD :=
    (hoth8 _ (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by dsimp only [s1LocDemDstOffPtr, s1LocDSrcPtr]; omega))).trans hm7_loc2
  have hm8_l3 : wm8 (locPtr + s1LocSupSrcOffPtr) = pSS :=
    (hoth8 _ (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by dsimp only [s1LocSupSrcOffPtr, s1LocDSrcPtr]; omega))).trans hm7_loc3
  have hm8_l4 : wm8 (locPtr + s1LocSupDstOffPtr) = pSD :=
    (hoth8 _ (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by dsimp only [s1LocSupDstOffPtr, s1LocDSrcPtr]; omega))).trans hm7_loc4
  obtain ⟨wm9, rem9, hev9, hrem9, hv9, hfr9⟩ :=
    evalMemStmt_hAssign (om := om) (rem := rem8)
      (dst := dvAcc1) (e := eC 0) (by omega) (by decide) trivial hwm8_lt trivial
      (emit_eC (Nat.two_pow_pos w))
      (show hExprCost w (eC 0) + 24 ≤ rem8 by
        dsimp only [nI_E, nE_E, vhPE, refPE, hExprCost]
        omega)
  dsimp only [nI_E, nE_E, vhPE, refPE, hExprCost] at hrem9
  have hwm9_lt := (evalMemStmt_props w R A u Dc (by omega) rem8 _ wm8 om wm9 om rem9 hev9
    hwm8_lt).2
  have hk9 : ∀ x, 32 ≤ x → x ≠ dvAcc1 → wm9 x = wm8 x := hfr9
  have hev8_9 := hMemStmt_seq_eq (by omega) hwm7_lt hev8 hev9
  have hev7_9 := hMemStmt_seq_eq (by omega) hwm6_lt hev7 hev8_9
  have hev6_9 := hMemStmt_seq_eq (by omega) hwm5_lt hev6 hev7_9
  have hev5_9 := hMemStmt_seq_eq (by omega) hwm4_lt hev5 hev6_9
  have hev1_9 : evalMemStmt w R A u Dc (mSeqList hS1CompOffsetsCore_h9) wm om rem =
      some (wm9, om, rem9) := by
    change evalMemStmt w R A u Dc
      (mSeqList (hS1CompOffsetsCore_h4_s ++ hS1CompOffsetsCore_h5b_s)) wm om rem = _
    exact evalMemStmt_mSeqList_append (by omega) hS1CompOffsetsCore_h4_s hS1CompOffsetsCore_h5b_s
      (by simp [hS1CompOffsetsCore_h4_s, hS1CompOffsetsCore_h9])
      (by simp [hS1CompOffsetsCore_h5b_s, hS1CompOffsetsCore_h9])
      wm om wm4 om wm9 om rem rem4 rem9 hwm hev14 hev5_9
  have hc19 : rem - (400 * w + 8000) ≤ rem9 := sub_le_of_le
    (sub_le_chain (sub_le_chain (sub_le_chain (sub_le_chain (sub_le_chain
      hrem4 hrem5') hrem6) hrem7) hrem8) hrem9) (by omega)
  refine ⟨wm9, rem9, hev1_9, hc19,
    (hk9 dvScore0 (by decide) (by decide)).trans hm8_sc,
    (hfr9 dvHeap (by decide) (by decide)).trans hm8_hp, hv9,
    (hk9 _ (by omega) (by dsimp only [dvAcc1]; omega)).trans hm8_l1,
    (hk9 _ (by omega) (by dsimp only [dvAcc1]; omega)).trans hm8_l2,
    (hk9 _ (by omega) (by dsimp only [dvAcc1]; omega)).trans hm8_l3,
    (hk9 _ (by omega) (by dsimp only [dvAcc1]; omega)).trans hm8_l4,
    fun j hj => (hfr9 _ (by omega) (by dsimp only [dvAcc1]; omega)).trans (hvh8 j hj),
    fun x hx hnot hdis => (hk9 x hx (fun h => hnot (by simp [h]))).trans
      (hkeep8 x hx (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h <;> exact hnot (by simp [h])) hdis)⟩

private lemma hS1CompOffsetsCore_h10 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr aPtr sPtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr) (_hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (haDisj : aPtr + Fintype.card N.I ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ aPtr)
    (_hsDisj : sPtr + Fintype.card N.E ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ sPtr)
    (haW : aPtr + Fintype.card N.I < 2 ^ w) (_hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hHp : wm dvHeap = locPtr) (hAP : wm dvS1APtr = aPtr) (_hSP : wm dvS1SPtr = sPtr)
    (valS : ℕ) (_hVS : wm dvS1ValS = valS) (v : Fin (Fintype.card N.V))
    (hVt : wm dvS1Vert = v.val) (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (valSep : N.E → ℕ)
    (_hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    {rem : ℕ} (hrem : 675 * w + 10000 + Fintype.card N.I * (132 * w + 1636) ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
    ∃ wm10 rem10,
      evalMemStmt w R A u Dc (mSeqList (hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s10))
        wm om rem = some (wm10, om, rem10) ∧
      rem - (675 * w + 10000 + Fintype.card N.I * (132 * w + 1636)) ≤ rem10 ∧
      wm10 dvScore0 = locPtr ∧ wm10 dvHeap = arrEnd ∧
      wm10 dvAcc1 = segTotal a (incDemSrc N I.v) ∧
      wm10 (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
      wm10 (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I ∧
      wm10 (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I ∧
      wm10 (locPtr + s1LocSupDstOffPtr) =
        locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ∧
      (∀ j < 10,
        wm10 (locPtr + s1LocDSrcPtr + j) = wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + j)) ∧
      (∀ i : Fin (Fintype.card N.I),
        wm10 (locPtr + s1LocSize + i.val) = demSrcOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvAcc1, dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3,
        dvTmp4, dvTmp5] → (x < locPtr ∨ locPtr + s1LocSize ≤ x) →
        (x < locPtr + s1LocSize ∨ locPtr + s1LocSize + Fintype.card N.I ≤ x) →
        wm10 x = wm x) := by
  intro I arrEnd
  let nI := Fintype.card N.I; let nV := Fintype.card N.V
  let vv := (Fintype.equivFin N.V).symm v
  have h200 : 200 ≤ 2 ^ w := by omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hCap := (s1Inst_total_le_cap S E a haLe valS valSep hAdm vv hwc).trans_lt hEO.tot_half
  have hnI_w : nI < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have h200L : 200 ≤ locPtr := by omega
  have hLocS_w : locPtr + s1LocSize < 2 ^ w := by omega
  have hHdrLe : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hHdrLt : ∀ off, off < s1HdrSize →
      basePtr + off < 2 ^ w ∧ 200 ≤ basePtr + off ∧
        (basePtr + off < locPtr ∨ locPtr + s1LocSize ≤ basePtr + off) :=
    fun _ _ => ⟨by omega, by omega, Or.inl (by omega)⟩
  have hEx := s1MemOK_extra hS1
  have hVert := s1MemOK_vert hS1 v
  have hDem_ge : basePtr ≤ wm (basePtr + s1OffDemIncPtr) := hEx.2.2.2.2.2.2.2.2.2.2.1
  have hDem_le : wm (basePtr + s1OffDemIncPtr) + 2 * (nV * nI) ≤
      basePtr + (s1StaticWords S E libOff basePtr).length := hEx.2.2.2.2.2.2.2.2.2.2.2.1
  have hvI_le : 2 * (v.val * nI) + 2 * nI ≤ 2 * (nV * nI) := by
    have h1 := Nat.mul_le_mul_right nI (show v.val + 1 ≤ nV from v.isLt)
    rw [Nat.add_one_mul] at h1; omega
  have hDem_hi : wm (basePtr + s1OffDemIncPtr) + 2 * (v.val * nI) + 2 * nI ≤
      basePtr + (s1StaticWords S E libOff basePtr).length := by omega
  let vhP := wm (basePtr + s1OffVertHdrPtr) + 10 * v.val
  have hp0_ge : basePtr ≤ wm (vhP + 0) := by
    dsimp only [vhP]; rw [add_zero]; exact hVert.2.2.2.2.2.2.2.2.2.1
  have hp1_eq_ : wm (vhP + 2) = wm (vhP + 0) + (incDemSrc N vv).length := by
    dsimp only [vhP]; rw [add_zero, hVert.2.2.2.2.2.1, hVert.1]
  have hp2_eq_ : wm (vhP + 4) = wm (vhP + 2) + (incDemDst N vv).length := by
    dsimp only [vhP]; rw [hVert.2.2.2.2.2.2.1, hVert.2.1]
  have hp3_eq_ : wm (vhP + 6) = wm (vhP + 4) + (incSupSrc N vv).length := by
    dsimp only [vhP]; rw [hVert.2.2.2.2.2.2.2.1, hVert.2.2.1]
  have hp4_le_ : wm (vhP + 6) + (incSupDst N vv).length ≤
      basePtr + (s1StaticWords S E libOff basePtr).length := by
    have h1 := hVert.2.2.2.2.2.2.2.2.1; have h2 := hVert.2.2.2.1
    have h3 := hVert.2.2.2.2.2.2.2.2.2.2.1; rw [h1, h2] at h3
    dsimp only [vhP]; exact (Nat.le_add_right _ _).trans h3
  let pDS := locPtr + s1LocSize
  let pDD := locPtr + s1LocSize + nI
  have hIn_w : I.nIn < 2 ^ w := by
    have h1 : I.nIn ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff,
        S1Inst.cOff]; omega
    have h2 : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    have hCap' : I.total + 64 < 2 ^ (w - 1) := hCap; omega
  have hm9_tblD : ∀ (arrP arrN : ℕ), locPtr + s1LocSize ≤ arrP → arrP + arrN ≤ arrEnd →
      ∀ off ∈ [s1OffNI, s1OffDemIncPtr],
        basePtr + off < 2 ^ w ∧ 200 ≤ basePtr + off ∧
          (basePtr + off < arrP ∨ arrP + arrN ≤ basePtr + off) := by
    intro arrP arrN h1 _ off ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    have hoff : off < s1HdrSize := by rcases ho with rfl | rfl <;> decide
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  have hv_nI_half' : v.val * nI < 2 ^ (w - 1) := by
    have h1 : 2 * (v.val * nI) ≤ 2 * (nV * nI) := Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right nI (le_of_lt v.isLt))
    have h2 := hEx.2.2.2.2.2.2.2.2.2.2.2.1
    have h3 : 2 * (v.val * nI) < 2 ^ w := by dsimp only [nV, nI] at h1 h2 ⊢; omega
    have hpow : 2 * 2 ^ (w - 1) = 2 ^ w := by
      have : w = (w - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    omega
  obtain ⟨wm9, rem9, hevH, hrem9, hm9_sc, hm9_hp, hv9, hm9_l1, hm9_l2, hm9_l3, hm9_l4,
      hvh9, hm9_base⟩ :=
    hS1CompOffsetsCore_head S E hw hBase200 hLoc200 hLocW hEO (om := om) (rem := rem)
      hwm hS1 hTbl hHp v hVt (by omega)
  have hwm9_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm9 om rem9 hevH hwm).2
  have ha_rng : ∀ k < nI, 200 ≤ aPtr + k ∧ aPtr + k < 2 ^ w ∧
      (aPtr + k < pDS ∨ pDS + nI ≤ aPtr + k) := fun k hk => ⟨by omega, by omega, by omega⟩
  have hDemSrc_tot : 0 + segTotal a (incDemSrc N vv) < 2 ^ w := by
    have : segTotal a (incDemSrc N vv) ≤ I.nIn := by
      dsimp only [I, S1Inst.nIn, incNumIn, segTotal, vv]; omega
    omega
  have hSeg1 : ((incDemSrc N vv).length + nI) * (66 * w + 800 + 18) ≤
      nI * (132 * w + 1636) := by
    have hl : (incDemSrc N vv).length ≤ nI :=
      by simpa using List.Nodup.length_le_card (incDemSrc_nodup N vv)
    calc _ ≤ (nI + nI) * (66 * w + 818) := Nat.mul_le_mul_right _ (by omega)
      _ = nI * (132 * w + 1636) := by ring
  have hrem9' : 275 * w + 2000 + nI * (132 * w + 1636) ≤ rem9 :=
    by dsimp only [nI] at ⊢; omega
  obtain ⟨wm10, rem10, hev10, hrem10, hv10_acc, hv10_arr, hfr10⟩ :=
    evalMemStmt_hS1CompSegOff (w := w) (srcArrSlot := dvS1APtr) (extraVal := 0) (extraE := eC 0)
      (om := om) (rem := rem9) (R := R) (A := A) (u := u) (Dc := Dc) hw nI (iIdx N)
      (incDemSrc N vv) (incDemSrc_nodup N vv) a pDS (wm (vhP + 0))
      (wm (basePtr + s1OffDemIncPtr) + 2 * (v.val * nI)) locPtr aPtr 0
      s1LocDemSrcOffPtr s1LocDSrcPtr s1LocDSrcLen s1OffNI s1OffDemIncPtr 0
      (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) hnI_w
      (fun k hk => ⟨Or.inl (by omega),
        by omega⟩)
      (by omega)
      (by omega)
      (by omega)
      (fun j hj => Or.inl (by omega))
      (by decide) (by decide) trivial (fun _ _ => ⟨trivial, by simp [evalHExpr, ramWordMask]⟩)
      (by decide)
      ((hm9_base dvS1APtr (by decide) (by decide) (by dsimp only [dvS1APtr]; omega)).trans hAP)
      ha_rng (fun x => by
        rw [(hm9_base (aPtr + x.val) (by omega) (not_mem_of_200 (by decide) (by omega))
          (by omega)).trans (ha x), add_zero])
      hDemSrc_tot hwm9_lt
      hm9_sc
      ((hm9_base dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)).trans hTbl)
      hv9 hm9_l1
      (hvh9 0 (by decide))
      (hvh9 1 (by decide) |>.trans hVert.1)
      ((hm9_base _ (by omega) (not_mem_of_200 (by decide) (by omega)) (hHdrLt s1OffNI
        (by decide)).2.2).trans
        hS1.hdr_nI)
      ((hm9_base _ (by omega) (not_mem_of_200 (by decide) (by omega)) (hHdrLt s1OffDemIncPtr
        (by decide)).2.2).trans
        (by rw [s1MemOK_hdr_eq hS1 s1OffDemIncPtr (by decide)]))
      ((hm9_base dvS1Vert (by decide) (by decide) (by dsimp only [dvS1Vert]; omega)).trans hVt)
      rfl hv_nI_half'
      (fun i => (hm9_base _ (by omega)
        (not_mem_of_200 (by decide) (by omega))
        (by omega)).trans
        (by simpa [mem_incDemSrc, nI, vv, Nat.mul_add, Nat.add_assoc] using
          (hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v
              i).1))
      (fun k => (hm9_base _ (by omega)
        (not_mem_of_200 (by decide) (by omega))
        (by omega)).trans
        (by rw [add_zero]; exact hVert.2.2.2.2.2.2.2.2.2.2.2.1 k))
      (by omega) (hm9_tblD pDS nI le_rfl (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem10
  have hwm10_lt := (evalMemStmt_props w R A u Dc (by omega) rem9 _ wm9 om wm10 om rem10 hev10
    hwm9_lt).2
  have hkeep10 : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvAcc1, dvI, dvIBnd, dvTmp1, dvTmp2,
      dvTmp3, dvTmp4, dvTmp5] → (x < locPtr ∨ locPtr + s1LocSize ≤ x) →
      (x < pDS ∨ pDS + nI ≤ x) → wm10 x = wm x := fun x hx hnot hl hd =>
    (hfr10 x hx (fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact hnot (by decide)) hd).trans
      (hm9_base x hx (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hnot (by decide)) hl)
  have hk10_loc : ∀ x, locPtr ≤ x → x < locPtr + s1LocSize → wm10 x = wm9 x := fun x h1 h2 =>
    hfr10 x (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega))
  have hev1_10 : evalMemStmt w R A u Dc
      (mSeqList (hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s10)) wm om rem =
      some (wm10, om, rem10) :=
    evalMemStmt_mSeqList_append (by omega) hS1CompOffsetsCore_h9 hS1CompOffsetsCore_s10
      (by simp [hS1CompOffsetsCore_h9])
      (by simp [hS1CompOffsetsCore_s10, hS1CompOffsetsCore_s2a, hS1CompOffsetsCore_s4,
        hS1CompOffsetsCore_t12])
      wm om wm9 om wm10 om rem rem9 rem10 hwm hevH hev10
  have hc10 : rem - (675 * w + 10000 + Fintype.card N.I * (132 * w + 1636)) ≤ rem10 :=
    by dsimp only [nI] at hSeg1 hrem10; omega
  refine ⟨wm10, rem10, hev1_10, hc10,
    (hfr10 dvScore0 (by decide) (by decide) (by dsimp only [dvScore0]; omega)).trans hm9_sc,
    (hfr10 dvHeap (by decide) (by decide) (by dsimp only [dvHeap]; omega)).trans hm9_hp,
    by simpa [I, vv] using hv10_acc,
    (hk10_loc _ (by omega) (by dsimp only [s1LocDemSrcOffPtr, s1LocSize]; omega)).trans hm9_l1,
    (hk10_loc _ (by omega) (by dsimp only [s1LocDemDstOffPtr, s1LocSize]; omega)).trans hm9_l2,
    (hk10_loc _ (by omega) (by dsimp only [s1LocSupSrcOffPtr, s1LocSize]; omega)).trans hm9_l3,
    (hk10_loc _ (by omega) (by dsimp only [s1LocSupDstOffPtr, s1LocSize]; omega)).trans hm9_l4,
    fun j hj => (hk10_loc _ (by omega)
      (by dsimp only [s1LocDSrcPtr, s1LocSize]; omega)).trans (hvh9 j hj),
    fun i => (hv10_arr i).trans (Nat.zero_add _),
    fun x hx hnot hl hd => hkeep10 x hx hnot hl (by dsimp only [pDS, nI]; omega)⟩

private lemma core_h11_join {w R A u : ℕ} {Dc wm wm10 wm11 om : ℕ → ℕ}
    {rem rem10 rem11 : ℕ} (hw : 4 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc (mSeqList (hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s10))
      wm om rem = some (wm10, om, rem10))
    (h2 : evalMemStmt w R A u Dc (mSeqList hS1CompOffsetsCore_s11)
      wm10 om rem10 = some (wm11, om, rem11)) :
    evalMemStmt w R A u Dc (mSeqList (hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s2a))
      wm om rem = some (wm11, om, rem11) :=
  evalMemStmt_mSeqList_append (by omega)
    (hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s10) hS1CompOffsetsCore_s11
    (by simp [hS1CompOffsetsCore_h9])
    (by simp [hS1CompOffsetsCore_s11, hS1CompOffsetsCore_s2a, hS1CompOffsetsCore_s4,
      hS1CompOffsetsCore_t12])
    wm om wm10 om wm11 om rem rem10 rem11 hwm h1 h2

private lemma core_h12_join {w R A u : ℕ} {Dc wm wm11 wm12 om : ℕ → ℕ}
    {rem rem11 rem12 : ℕ} (hw : 4 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc (mSeqList (hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s2a))
      wm om rem = some (wm11, om, rem11))
    (h2 : evalMemStmt w R A u Dc (mSeqList hS1CompOffsetsCore_s12)
      wm11 om rem11 = some (wm12, om, rem12)) :
    evalMemStmt w R A u Dc
      (mSeqList ((hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s2a) ++ hS1CompOffsetsCore_s12))
      wm om rem = some (wm12, om, rem12) :=
  evalMemStmt_mSeqList_append (by omega)
    (hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s2a) hS1CompOffsetsCore_s12
    (by simp [hS1CompOffsetsCore_h9])
    (by simp [hS1CompOffsetsCore_s12, hS1CompOffsetsCore_s2b, hS1CompOffsetsCore_s4,
      hS1CompOffsetsCore_t12])
    wm om wm11 om wm12 om rem rem11 rem12 hwm h1 h2

private lemma core_h13_join {w R A u : ℕ} {Dc wm wm12 wm13 om : ℕ → ℕ}
    {rem rem12 rem13 : ℕ} (hw : 4 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc
      (mSeqList ((hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s2a) ++ hS1CompOffsetsCore_s12))
      wm om rem = some (wm12, om, rem12))
    (h2 : evalMemStmt w R A u Dc (mSeqList hS1CompOffsetsCore_s13)
      wm12 om rem12 = some (wm13, om, rem13)) :
    evalMemStmt w R A u Dc (mSeqList (hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s4))
      wm om rem = some (wm13, om, rem13) :=
  evalMemStmt_mSeqList_append (by omega)
    ((hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s2a) ++ hS1CompOffsetsCore_s12)
    hS1CompOffsetsCore_s13 (by simp [hS1CompOffsetsCore_h9])
    (by simp [hS1CompOffsetsCore_s13, hS1CompOffsetsCore_s2b, hS1CompOffsetsCore_s4,
      hS1CompOffsetsCore_t12])
    wm om wm12 om wm13 om rem rem12 rem13 hwm h1 h2

private lemma core_seg11 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr aPtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (haDisj : aPtr + Fintype.card N.I ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ aPtr)
    (haW : aPtr + Fintype.card N.I < 2 ^ w)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm wm10 om : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm)
    (hTbl : wm dvTblPtr = basePtr) (hAP : wm dvS1APtr = aPtr)
    (valS : ℕ) (v : Fin (Fintype.card N.V)) (hVt : wm dvS1Vert = v.val)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (hwm10_lt : ∀ x, wm10 x < 2 ^ w) (h10_sc : wm10 dvScore0 = locPtr)
    (hv10_acc : wm10 dvAcc1 = segTotal a (incDemSrc N ((Fintype.equivFin N.V).symm v)))
    (h10_l2 : wm10 (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I)
    (hvh10 : ∀ j < 10,
      wm10 (locPtr + s1LocDSrcPtr + j) = wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + j))
    (hkeep10' : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvAcc1, dvI, dvIBnd, dvTmp1, dvTmp2,
      dvTmp3, dvTmp4, dvTmp5] → (x < locPtr ∨ locPtr + s1LocSize ≤ x) →
      (x < locPtr + s1LocSize ∨ locPtr + s1LocSize + Fintype.card N.I ≤ x) →
      wm10 x = wm x)
    {rem10 : ℕ} (hrem10' : 275 * w + 2000 + Fintype.card N.I * (132 * w + 1636) ≤ rem10) :
    let vv := (Fintype.equivFin N.V).symm v
    ∃ wm11 rem11,
      evalMemStmt w R A u Dc (mSeqList hS1CompOffsetsCore_s11) wm10 om rem10 =
        some (wm11, om, rem11) ∧
      rem10 - (275 * w + 2000 + Fintype.card N.I * (132 * w + 1636)) ≤ rem11 ∧
      wm11 dvAcc1 = segTotal a (incDemSrc N vv) + segTotal a (incDemDst N vv) ∧
      (∀ i : Fin (Fintype.card N.I),
        wm11 (locPtr + s1LocSize + Fintype.card N.I + i.val) =
          demDstOff N vv a ((iIdx N).symm i)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvAcc1] →
        (x < locPtr + s1LocSize + Fintype.card N.I ∨
          locPtr + s1LocSize + 2 * Fintype.card N.I ≤ x) → wm11 x = wm10 x) := by
  intro vv
  let I : S1Inst E.T :=
    { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
      ι := (valS, valSep), v := vv, Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
  let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
  let nI := Fintype.card N.I; let nV := Fintype.card N.V
  have h200 : 200 ≤ 2 ^ w := by omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hCap := (s1Inst_total_le_cap S E a haLe valS valSep hAdm vv hwc).trans_lt hEO.tot_half
  have hnI_w : nI < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have h200L : 200 ≤ locPtr := by omega
  have hLocS_w : locPtr + s1LocSize < 2 ^ w := by omega
  have hHdrLe : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hHdrLt : ∀ off, off < s1HdrSize →
      basePtr + off < 2 ^ w ∧ 200 ≤ basePtr + off ∧
        (basePtr + off < locPtr ∨ locPtr + s1LocSize ≤ basePtr + off) :=
    fun _ _ => ⟨by omega, by omega, Or.inl (by omega)⟩
  have hEx := s1MemOK_extra hS1
  have hVert := s1MemOK_vert hS1 v
  have hDem_ge : basePtr ≤ wm (basePtr + s1OffDemIncPtr) := hEx.2.2.2.2.2.2.2.2.2.2.1
  have hDem_le : wm (basePtr + s1OffDemIncPtr) + 2 * (nV * nI) ≤
      basePtr + (s1StaticWords S E libOff basePtr).length := hEx.2.2.2.2.2.2.2.2.2.2.2.1
  have hvI_le : 2 * (v.val * nI) + 2 * nI ≤ 2 * (nV * nI) := by
    have h1 := Nat.mul_le_mul_right nI (show v.val + 1 ≤ nV from v.isLt)
    rw [Nat.add_one_mul] at h1; omega
  have hDem_hi : wm (basePtr + s1OffDemIncPtr) + 2 * (v.val * nI) + 2 * nI ≤
      basePtr + (s1StaticWords S E libOff basePtr).length := by omega
  let vhP := wm (basePtr + s1OffVertHdrPtr) + 10 * v.val
  have hp0_ge : basePtr ≤ wm (vhP + 0) := by
    dsimp only [vhP]; rw [add_zero]; exact hVert.2.2.2.2.2.2.2.2.2.1
  have hp1_eq_ : wm (vhP + 2) = wm (vhP + 0) + (incDemSrc N vv).length := by
    dsimp only [vhP]; rw [add_zero, hVert.2.2.2.2.2.1, hVert.1]
  have hp2_eq_ : wm (vhP + 4) = wm (vhP + 2) + (incDemDst N vv).length := by
    dsimp only [vhP]; rw [hVert.2.2.2.2.2.2.1, hVert.2.1]
  have hp3_eq_ : wm (vhP + 6) = wm (vhP + 4) + (incSupSrc N vv).length := by
    dsimp only [vhP]; rw [hVert.2.2.2.2.2.2.2.1, hVert.2.2.1]
  have hp4_le_ : wm (vhP + 6) + (incSupDst N vv).length ≤
      basePtr + (s1StaticWords S E libOff basePtr).length := by
    have h1 := hVert.2.2.2.2.2.2.2.2.1; have h2 := hVert.2.2.2.1
    have h3 := hVert.2.2.2.2.2.2.2.2.2.2.1; rw [h1, h2] at h3
    dsimp only [vhP]; exact (Nat.le_add_right _ _).trans h3
  let pDS := locPtr + s1LocSize
  let pDD := locPtr + s1LocSize + nI
  have hkeep10 : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvAcc1, dvI, dvIBnd, dvTmp1, dvTmp2,
      dvTmp3, dvTmp4, dvTmp5] → (x < locPtr ∨ locPtr + s1LocSize ≤ x) →
      (x < pDS ∨ pDS + nI ≤ x) → wm10 x = wm x :=
    fun x hx hnot hl hd => hkeep10' x hx hnot hl (by dsimp only [pDS, nI] at hd; omega)
  have hDemDst_tot : segTotal a (incDemSrc N vv) + segTotal a (incDemDst N vv) < 2 ^ w := by
    have h1 : I.nIn ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff,
        S1Inst.cOff]; omega
    have h2 : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    have : segTotal a (incDemSrc N vv) + segTotal a (incDemDst N vv) ≤ I.nIn := by
      dsimp only [I, S1Inst.nIn, incNumIn, segTotal, vv]; omega
    exact lt_of_le_of_lt (this.trans h1)
      (lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_right I.total 64) hCap) h2)
  have hm9_tblD : ∀ (arrP arrN : ℕ), locPtr + s1LocSize ≤ arrP → arrP + arrN ≤ arrEnd →
      ∀ off ∈ [s1OffNI, s1OffDemIncPtr],
        basePtr + off < 2 ^ w ∧ 200 ≤ basePtr + off ∧
          (basePtr + off < arrP ∨ arrP + arrN ≤ basePtr + off) := by
    intro arrP arrN h1 _ off ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    have hoff : off < s1HdrSize := by rcases ho with rfl | rfl <;> decide
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  have hv_nI_half' : v.val * nI < 2 ^ (w - 1) := by
    have h1 : 2 * (v.val * nI) ≤ 2 * (nV * nI) := Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right nI (le_of_lt v.isLt))
    have h2 := hEx.2.2.2.2.2.2.2.2.2.2.2.1
    have h3 : 2 * (v.val * nI) < 2 ^ w := by dsimp only [nV, nI] at h1 h2 ⊢; omega
    have hpow : 2 * 2 ^ (w - 1) = 2 ^ w := by
      have : w = (w - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    omega
  have hSeg2 : ((incDemDst N vv).length + nI) * (66 * w + 800 + 18) ≤
      nI * (132 * w + 1636) := by
    have hl : (incDemDst N vv).length ≤ nI :=
      by simpa using List.Nodup.length_le_card (incDemDst_nodup N vv)
    calc _ ≤ (nI + nI) * (66 * w + 818) := Nat.mul_le_mul_right _ (by omega)
      _ = nI * (132 * w + 1636) := by ring
  have hrem10'' : 275 * w + 2000 + nI * (132 * w + 1636) ≤ rem10 := hrem10'
  obtain ⟨wm11, rem11, hev11, hrem11, hv11_acc, hv11_arr, hfr11⟩ :=
    evalMemStmt_hS1CompSegOff (w := w) (srcArrSlot := dvS1APtr) (extraVal := 0) (extraE := eC 0)
      (om := om) (rem := rem10) (R := R) (A := A) (u := u) (Dc := Dc) hw nI (iIdx N)
      (incDemDst N vv) (incDemDst_nodup N vv) a pDD (wm (vhP + 2))
      (wm (basePtr + s1OffDemIncPtr) + 2 * (v.val * nI)) locPtr aPtr
      (segTotal a (incDemSrc N vv))
      s1LocDemDstOffPtr s1LocDDstPtr s1LocDDstLen s1OffNI s1OffDemIncPtr 1
      (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) hnI_w
      (fun k hk => ⟨Or.inl (by omega),
        by omega⟩)
      (by omega)
      (by omega)
      (by omega)
      (fun j hj => Or.inl (by omega))
      (by decide) (by decide) trivial (fun _ _ => ⟨trivial, by simp [evalHExpr, ramWordMask]⟩)
      (by decide)
      ((hkeep10 dvS1APtr (by decide) (by decide) (by dsimp only [dvS1APtr]; omega)
        (by dsimp only [dvS1APtr]; omega)).trans hAP)
      (fun k hk => ⟨by omega, by omega,
        haDisj.imp (fun h => by dsimp only [pDD, nI] at hk ⊢; omega)
          (fun h => by dsimp only [pDD, nI]; omega)⟩)
      (fun x => by
        have hx := x.isLt; dsimp only [nI] at hx
        rw [(hkeep10 (aPtr + x.val) (by omega) (not_mem_of_200 (by decide) (by omega))
          (haDisj.imp (fun h => by omega) (fun h => by omega))
          (haDisj.imp (fun h => by dsimp only [pDS]; omega)
            (fun h => by dsimp only [pDS, nI]; omega))).trans (ha x), add_zero])
      hDemDst_tot hwm10_lt
      h10_sc
      ((hkeep10 dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)
        (by dsimp only [dvTblPtr]; omega)).trans hTbl)
      hv10_acc h10_l2 (hvh10 2 (by decide)) ((hvh10 3 (by decide)).trans hVert.2.1)
      ((hkeep10 _ (by omega) (not_mem_of_200 (by decide) (by omega)) (hHdrLt s1OffNI
        (by decide)).2.2 (Or.inl
          (by dsimp only [pDS, s1OffNI, s1HdrSize] at hHdrLe ⊢; omega))).trans hS1.hdr_nI)
      ((hkeep10 _ (by omega) (not_mem_of_200 (by decide) (by omega)) (hHdrLt s1OffDemIncPtr
        (by decide)).2.2 (Or.inl
          (by dsimp only [pDS, s1OffDemIncPtr, s1HdrSize] at hHdrLe ⊢; omega))).trans
        (by rw [s1MemOK_hdr_eq hS1 s1OffDemIncPtr (by decide)]))
      ((hkeep10 dvS1Vert (by decide) (by decide) (by dsimp only [dvS1Vert]; omega)
        (by dsimp only [dvS1Vert]; omega)).trans hVt)
      rfl hv_nI_half'
      (fun i => (hkeep10 _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by dsimp only [pDS]; omega))).trans
        (by simpa [mem_incDemDst, nI, vv, Nat.mul_add, Nat.add_assoc] using
          (hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v
              i).2))
      (fun k => (hkeep10 _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by dsimp only [pDS]; omega))).trans
        (hVert.2.2.2.2.2.2.2.2.2.2.2.2.1 k))
      (by omega) (hm9_tblD pDD nI (by omega) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem11
  refine ⟨wm11, rem11, hev11, by dsimp only [nI] at hSeg2 hrem11; omega, hv11_acc, hv11_arr,
    fun x hx hnot hd => hfr11 x hx hnot (by dsimp only [pDD, nI]; omega)⟩

private lemma hS1CompOffsetsCore_h11 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr aPtr sPtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr) (hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (haDisj : aPtr + Fintype.card N.I ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ aPtr)
    (hsDisj : sPtr + Fintype.card N.E ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ sPtr)
    (haW : aPtr + Fintype.card N.I < 2 ^ w) (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hHp : wm dvHeap = locPtr) (hAP : wm dvS1APtr = aPtr) (_hSP : wm dvS1SPtr = sPtr)
    (valS : ℕ) (_hVS : wm dvS1ValS = valS) (v : Fin (Fintype.card N.V))
    (hVt : wm dvS1Vert = v.val) (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (valSep : N.E → ℕ)
    (_hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    {rem : ℕ} (hrem : 950 * w + 12000 + Fintype.card N.I * (264 * w + 3272) ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
    ∃ wm11 rem11,
      evalMemStmt w R A u Dc (mSeqList (hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s2a))
        wm om rem = some (wm11, om, rem11) ∧
      rem - (950 * w + 12000 + Fintype.card N.I * (264 * w + 3272)) ≤ rem11 ∧
      wm11 dvScore0 = locPtr ∧ wm11 dvHeap = arrEnd ∧
      wm11 dvAcc1 = segTotal a (incDemSrc N I.v) + segTotal a (incDemDst N I.v) ∧
      wm11 (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
      wm11 (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I ∧
      wm11 (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I ∧
      wm11 (locPtr + s1LocSupDstOffPtr) =
        locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ∧
      (∀ j < 10,
        wm11 (locPtr + s1LocDSrcPtr + j) = wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + j)) ∧
      (∀ i : Fin (Fintype.card N.I),
        wm11 (locPtr + s1LocSize + i.val) = demSrcOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ i : Fin (Fintype.card N.I),
        wm11 (locPtr + s1LocSize + Fintype.card N.I + i.val) =
          demDstOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvAcc1, dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3,
        dvTmp4, dvTmp5] → (x < locPtr ∨ locPtr + s1LocSize ≤ x) →
        (x < locPtr + s1LocSize ∨ locPtr + s1LocSize + 2 * Fintype.card N.I ≤ x) →
        wm11 x = wm x) := by
  intro I arrEnd
  have hSegD : Fintype.card N.I * (264 * w + 3272) =
      Fintype.card N.I * (132 * w + 1636) + Fintype.card N.I * (132 * w + 1636) := by ring
  obtain ⟨wm10, rem10, hev1_10, hrem10, h10_sc, h10_hp, hv10_acc, h10_l1, h10_l2, h10_l3,
      h10_l4, hvh10, hv10_arr, hkeep10⟩ :=
    hS1CompOffsetsCore_h10 S E hw hBase200 ha200 hs200 hLoc200 haDisj hsDisj haW hsW hLocW hEO
      (om := om) (rem := rem) hwm hS1 hTbl hHp hAP _hSP valS _hVS v hVt a haLe ha valSep _hs
      hAdm hwc (by omega)
  have hwm10_lt :=
    (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm10 om rem10 hev1_10 hwm).2
  obtain ⟨wm11, rem11, hev11, hrem11, hv11_acc, hv11_arr, hfr11⟩ :=
    core_seg11 S E hw hBase200 ha200 hLoc200 haDisj haW hLocW hEO hS1 hTbl hAP valS v hVt a
      haLe ha valSep hAdm hwc hwm10_lt h10_sc hv10_acc h10_l2 hvh10 hkeep10 (om := om)
      (rem10 := rem10) (by omega)
  have h200L : 200 ≤ locPtr := by omega
  have hk11_loc : ∀ x, locPtr ≤ x → x < locPtr + s1LocSize → wm11 x = wm10 x := fun x h1 h2 =>
    hfr11 x (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega))
  refine ⟨wm11, rem11, core_h11_join hw hwm hev1_10 hev11, by omega,
    (hfr11 dvScore0 (by decide) (by decide) (Or.inl (by dsimp only [dvScore0]; omega))).trans
      h10_sc,
    (hfr11 dvHeap (by decide) (by decide) (Or.inl (by dsimp only [dvHeap]; omega))).trans h10_hp,
    hv11_acc,
    (hk11_loc _ (by omega) (by dsimp only [s1LocDemSrcOffPtr, s1LocSize]; omega)).trans h10_l1,
    (hk11_loc _ (by omega) (by dsimp only [s1LocDemDstOffPtr, s1LocSize]; omega)).trans h10_l2,
    (hk11_loc _ (by omega) (by dsimp only [s1LocSupSrcOffPtr, s1LocSize]; omega)).trans h10_l3,
    (hk11_loc _ (by omega) (by dsimp only [s1LocSupDstOffPtr, s1LocSize]; omega)).trans h10_l4,
    fun j hj => (hk11_loc _ (by omega)
      (by dsimp only [s1LocDSrcPtr, s1LocSize]; omega)).trans (hvh10 j hj),
    fun i => (hfr11 _ (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by have := i.isLt; omega))).trans (hv10_arr i),
    hv11_arr, fun x hx hnot hl hd => (hfr11 x hx (fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hnot (by decide))
      (hd.imp (fun h => by omega) id)).trans (hkeep10 x hx hnot hl
        (hd.imp id (fun h => by omega)))⟩

private lemma core_seg12 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr sPtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr) (hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hsDisj : sPtr + Fintype.card N.E ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ sPtr)
    (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm wm11 om : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm)
    (hTbl : wm dvTblPtr = basePtr) (hSP : wm dvS1SPtr = sPtr)
    (valS : ℕ) (hVS : wm dvS1ValS = valS) (v : Fin (Fintype.card N.V))
    (hVt : wm dvS1Vert = v.val) (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (hwm11_lt : ∀ x, wm11 x < 2 ^ w) (h11_sc : wm11 dvScore0 = locPtr)
    (hv11_acc : wm11 dvAcc1 = segTotal a (incDemSrc N ((Fintype.equivFin N.V).symm v)) +
      segTotal a (incDemDst N ((Fintype.equivFin N.V).symm v)))
    (h11_l3 : wm11 (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I)
    (hvh11 : ∀ j < 10,
      wm11 (locPtr + s1LocDSrcPtr + j) = wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + j))
    (hkeep11' : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvAcc1, dvI, dvIBnd, dvTmp1, dvTmp2,
      dvTmp3, dvTmp4, dvTmp5] → (x < locPtr ∨ locPtr + s1LocSize ≤ x) →
      (x < locPtr + s1LocSize ∨ locPtr + s1LocSize + 2 * Fintype.card N.I ≤ x) →
      wm11 x = wm x)
    {rem11 : ℕ} (hrem11' : 275 * w + 2000 + Fintype.card N.E * (132 * w + 1648) ≤ rem11) :
    let vv := (Fintype.equivFin N.V).symm v
    ∃ wm12 rem12,
      evalMemStmt w R A u Dc (mSeqList hS1CompOffsetsCore_s12) wm11 om rem11 =
        some (wm12, om, rem12) ∧
      rem11 - (275 * w + 2000 + Fintype.card N.E * (132 * w + 1648)) ≤ rem12 ∧
      wm12 dvAcc1 = segTotal a (incDemSrc N vv) + segTotal a (incDemDst N vv) +
        segTotal (fun e => valS + valSep e) (incSupSrc N vv) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm12 (locPtr + s1LocSize + 2 * Fintype.card N.I + e.val) =
          supSrcOff N vv a (valS, valSep) ((eIdx N).symm e)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvAcc1] →
        (x < locPtr + s1LocSize + 2 * Fintype.card N.I ∨
          locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ≤ x) →
        wm12 x = wm11 x) := by
  intro vv
  let I : S1Inst E.T :=
    { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
      ι := (valS, valSep), v := vv, Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
  let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  have h200 : 200 ≤ 2 ^ w := by omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hCap := (s1Inst_total_le_cap S E a haLe valS valSep hAdm vv hwc).trans_lt hEO.tot_half
  have hnE_w : nE < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have h200L : 200 ≤ locPtr := by omega
  have hLocS_w : locPtr + s1LocSize < 2 ^ w := by omega
  have hHdrLe : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hHdrLt : ∀ off, off < s1HdrSize →
      basePtr + off < 2 ^ w ∧ 200 ≤ basePtr + off ∧
        (basePtr + off < locPtr ∨ locPtr + s1LocSize ≤ basePtr + off) :=
    fun _ _ => ⟨by omega, by omega, Or.inl (by omega)⟩
  have hEx := s1MemOK_extra hS1
  have hVert := s1MemOK_vert hS1 v
  have hSup_ge : basePtr ≤ wm (basePtr + s1OffSupIncPtr) := hEx.2.2.2.2.2.2.2.2.1
  have hSup_le : wm (basePtr + s1OffSupIncPtr) + 2 * (nV * nE) ≤
      basePtr + (s1StaticWords S E libOff basePtr).length := hEx.2.2.2.2.2.2.2.2.2.1
  have hvE_le : 2 * (v.val * nE) + 2 * nE ≤ 2 * (nV * nE) := by
    have h1 := Nat.mul_le_mul_right nE (show v.val + 1 ≤ nV from v.isLt)
    rw [Nat.add_one_mul] at h1; omega
  have hSup_hi : wm (basePtr + s1OffSupIncPtr) + 2 * (v.val * nE) + 2 * nE ≤
      basePtr + (s1StaticWords S E libOff basePtr).length := by omega
  let vhP := wm (basePtr + s1OffVertHdrPtr) + 10 * v.val
  have hp0_ge : basePtr ≤ wm (vhP + 0) := by
    dsimp only [vhP]; rw [add_zero]; exact hVert.2.2.2.2.2.2.2.2.2.1
  have hp1_eq_ : wm (vhP + 2) = wm (vhP + 0) + (incDemSrc N vv).length := by
    dsimp only [vhP]; rw [add_zero, hVert.2.2.2.2.2.1, hVert.1]
  have hp2_eq_ : wm (vhP + 4) = wm (vhP + 2) + (incDemDst N vv).length := by
    dsimp only [vhP]; rw [hVert.2.2.2.2.2.2.1, hVert.2.1]
  have hp3_eq_ : wm (vhP + 6) = wm (vhP + 4) + (incSupSrc N vv).length := by
    dsimp only [vhP]; rw [hVert.2.2.2.2.2.2.2.1, hVert.2.2.1]
  have hp4_le_ : wm (vhP + 6) + (incSupDst N vv).length ≤
      basePtr + (s1StaticWords S E libOff basePtr).length := by
    have h1 := hVert.2.2.2.2.2.2.2.2.1; have h2 := hVert.2.2.2.1
    have h3 := hVert.2.2.2.2.2.2.2.2.2.2.1; rw [h1, h2] at h3
    dsimp only [vhP]; exact (Nat.le_add_right _ _).trans h3
  let pDS := locPtr + s1LocSize
  let pSS := locPtr + s1LocSize + 2 * nI
  let pSD := locPtr + s1LocSize + 2 * nI + nE
  have hIn_w : I.nIn < 2 ^ w := by
    have h1 : I.nIn ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff,
        S1Inst.cOff]; omega
    have h2 : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt h1
      (lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_right I.total 64) hCap) h2)
  have hvalS_w : valS < 2 ^ w := by
    have hmd : maxDem N a ≤ maxA := Finset.sup_le fun i _ => haLe i
    have h2 : detDepth E.T a ≤ E.C_d * (maxA + 1) * E.T.j₀ :=
      ((E.hC_d a).trans (Nat.mul_le_mul_left _ (by omega))).trans
        (Nat.le_mul_of_pos_right _ E.T.hj₀)
    exact lt_of_le_of_lt (hAdm.1.trans (Nat.mul_le_mul_right _ h2)) hEO.arith.smMul_lt
  have hm9_tblS : ∀ (arrP arrN : ℕ), locPtr + s1LocSize ≤ arrP → arrP + arrN ≤ arrEnd →
      ∀ off ∈ [s1OffNE, s1OffSupIncPtr],
        basePtr + off < 2 ^ w ∧ 200 ≤ basePtr + off ∧
          (basePtr + off < arrP ∨ arrP + arrN ≤ basePtr + off) := by
    intro arrP arrN h1 _ off ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    have hoff : off < s1HdrSize := by rcases ho with rfl | rfl <;> decide
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  have hv_nE_half' : v.val * nE < 2 ^ (w - 1) := by
    have h1 : 2 * (v.val * nE) ≤ 2 * (nV * nE) := Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right nE (le_of_lt v.isLt))
    have h2 := hEx.2.2.2.2.2.2.2.2.2.1
    have h3 : 2 * (v.val * nE) < 2 ^ w := by dsimp only [nV, nE] at h1 h2 ⊢; omega
    have hpow : 2 * 2 ^ (w - 1) = 2 ^ w := by
      have : w = (w - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    omega
  have hkeep11 : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvAcc1, dvI, dvIBnd, dvTmp1, dvTmp2,
      dvTmp3, dvTmp4, dvTmp5] → (x < locPtr ∨ locPtr + s1LocSize ≤ x) →
      (x < pDS ∨ locPtr + s1LocSize + 2 * nI ≤ x) → wm11 x = wm x :=
    fun x hx hnot hl hd => hkeep11' x hx hnot hl (by dsimp only [pDS, nI] at hd; omega)
  have hSupSrc_tot : segTotal a (incDemSrc N vv) + segTotal a (incDemDst N vv) +
      segTotal (fun e => valS + valSep e) (incSupSrc N vv) < 2 ^ w := by
    have : segTotal a (incDemSrc N vv) + segTotal a (incDemDst N vv) +
        segTotal (fun e => valS + valSep e) (incSupSrc N vv) ≤ I.nIn := by
      dsimp only [I, S1Inst.nIn, incNumIn, segTotal, vv]; omega
    omega
  have hSeg3 : ((incSupSrc N vv).length + nE) * (66 * w + 800 + 24) ≤
      nE * (132 * w + 1648) := by
    have hl : (incSupSrc N vv).length ≤ nE :=
      by simpa using List.Nodup.length_le_card (incSupSrc_nodup N vv)
    calc _ ≤ (nE + nE) * (66 * w + 824) := Nat.mul_le_mul_right _ (by omega)
      _ = nE * (132 * w + 1648) := by ring
  have hrem11'' : 275 * w + 2000 + nE * (132 * w + 1648) ≤ rem11 := hrem11'
  obtain ⟨wm12, rem12, hev12, hrem12, hv12_acc, hv12_arr, hfr12⟩ :=
    evalMemStmt_hS1CompSegOff (w := w) (srcArrSlot := dvS1SPtr) (extraVal := valS) (extraE := eV
      dvS1ValS)
      (om := om) (rem := rem11) (R := R) (A := A) (u := u) (Dc := Dc) hw nE (eIdx N)
      (incSupSrc N vv) (incSupSrc_nodup N vv) (fun e => valS + valSep e) pSS (wm (vhP + 4))
      (wm (basePtr + s1OffSupIncPtr) + 2 * (v.val * nE)) locPtr sPtr
      (segTotal a (incDemSrc N vv) + segTotal a (incDemDst N vv))
      s1LocSupSrcOffPtr s1LocSSrcPtr s1LocSSrcLen s1OffNE s1OffSupIncPtr 0
      (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) hnE_w
      (fun k hk => ⟨Or.inl (by omega),
        by omega⟩)
      (by omega)
      (by omega)
      (by omega)
      (fun j hj => Or.inl (by omega))
      (by decide) (by decide) (dv200 h200)
      (fun wm' h' => ⟨trivial, by
      simp [evalHExpr, (h' dvS1ValS (by decide) (by decide)
        (by dsimp only [dvS1ValS]; omega)).trans ((hkeep11 dvS1ValS (by decide) (by decide)
        (by dsimp only [dvS1ValS]; omega) (by dsimp only [dvS1ValS]; omega)).trans hVS)]⟩)
      (by decide)
      ((hkeep11 dvS1SPtr (by decide) (by decide) (by dsimp only [dvS1SPtr]; omega)
        (by dsimp only [dvS1SPtr]; omega)).trans hSP)
      (fun k hk => ⟨by omega, by omega,
        hsDisj.imp (fun h => by dsimp only [pSS, nE] at hk ⊢; omega)
          (fun h => by dsimp only [pSS, nI, nE]; omega)⟩)
      (fun x => by
        have hx := x.isLt; dsimp only [nE] at hx
        rw [(hkeep11 (sPtr + x.val) (by omega) (not_mem_of_200 (by decide) (by omega))
          (hsDisj.imp (fun h => by omega) (fun h => by omega))
          (hsDisj.imp (fun h => by dsimp only [pDS]; omega)
            (fun h => by dsimp only [nI]; omega))).trans (hs x)]; omega)
      hSupSrc_tot hwm11_lt
      h11_sc
      ((hkeep11 dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)
        (by dsimp only [dvTblPtr]; omega)).trans hTbl)
      hv11_acc h11_l3 (hvh11 4 (by decide)) ((hvh11 5 (by decide)).trans hVert.2.2.1)
      ((hkeep11 _ (by omega) (not_mem_of_200 (by decide) (by omega)) (hHdrLt s1OffNE
        (by decide)).2.2 (Or.inl
          (by dsimp only [pDS, s1OffNE, s1HdrSize] at hHdrLe ⊢; omega))).trans
        hS1.hdr_nE)
      ((hkeep11 _ (by omega) (not_mem_of_200 (by decide) (by omega)) (hHdrLt s1OffSupIncPtr
        (by decide)).2.2 (Or.inl
          (by dsimp only [pDS, s1OffSupIncPtr, s1HdrSize] at hHdrLe ⊢; omega))).trans
        (by rw [s1MemOK_hdr_eq hS1 s1OffSupIncPtr (by decide)]))
      ((hkeep11 dvS1Vert (by decide) (by decide) (by dsimp only [dvS1Vert]; omega)
        (by dsimp only [dvS1Vert]; omega)).trans hVt)
      rfl hv_nE_half'
      (fun e => (hkeep11 _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by dsimp only [pDS]; omega))).trans
        (by simpa [mem_incSupSrc, nE, vv, Nat.mul_add, Nat.add_assoc] using
          (hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v
              e).1))
      (fun k => (hkeep11 _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by dsimp only [pDS]; omega))).trans
        (hVert.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k))
      (by omega) (hm9_tblS pSS nE (by omega) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem12
  refine ⟨wm12, rem12, hev12, by dsimp only [nE] at hSeg3 hrem12; omega, hv12_acc, hv12_arr,
    fun x hx hnot hd => hfr12 x hx hnot (by dsimp only [pSS, nI, nE]; omega)⟩

private lemma hS1CompOffsetsCore_h12 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr aPtr sPtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr) (hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (haDisj : aPtr + Fintype.card N.I ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ aPtr)
    (hsDisj : sPtr + Fintype.card N.E ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ sPtr)
    (haW : aPtr + Fintype.card N.I < 2 ^ w) (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hHp : wm dvHeap = locPtr) (hAP : wm dvS1APtr = aPtr) (hSP : wm dvS1SPtr = sPtr)
    (valS : ℕ) (hVS : wm dvS1ValS = valS) (v : Fin (Fintype.card N.V))
    (hVt : wm dvS1Vert = v.val) (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    {rem : ℕ} (hrem : 1225 * w + 14000 + Fintype.card N.I * (264 * w + 3272) +
      Fintype.card N.E * (132 * w + 1648) ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
    ∃ wm12 rem12,
      evalMemStmt w R A u Dc
        (mSeqList ((hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s2a) ++ hS1CompOffsetsCore_s12))
        wm om rem = some (wm12, om, rem12) ∧
      rem - (1225 * w + 14000 + Fintype.card N.I * (264 * w + 3272) +
        Fintype.card N.E * (132 * w + 1648)) ≤ rem12 ∧
      wm12 dvScore0 = locPtr ∧ wm12 dvHeap = arrEnd ∧
      wm12 dvAcc1 = segTotal a (incDemSrc N I.v) + segTotal a (incDemDst N I.v) +
        segTotal (fun e => valS + valSep e) (incSupSrc N I.v) ∧
      wm12 (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
      wm12 (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I ∧
      wm12 (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I ∧
      wm12 (locPtr + s1LocSupDstOffPtr) =
        locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ∧
      (∀ j < 10,
        wm12 (locPtr + s1LocDSrcPtr + j) = wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + j)) ∧
      (∀ i : Fin (Fintype.card N.I),
        wm12 (locPtr + s1LocSize + i.val) = demSrcOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ i : Fin (Fintype.card N.I),
        wm12 (locPtr + s1LocSize + Fintype.card N.I + i.val) =
          demDstOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm12 (locPtr + s1LocSize + 2 * Fintype.card N.I + e.val) =
          supSrcOff N I.v I.a I.ι ((eIdx N).symm e)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvAcc1, dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3,
        dvTmp4, dvTmp5] → (x < locPtr ∨ locPtr + s1LocSize ≤ x) →
        (x < locPtr + s1LocSize ∨
          locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ≤ x) →
        wm12 x = wm x) := by
  intro I arrEnd
  obtain ⟨wm11, rem11, hev1_11, hrem11, h11_sc, h11_hp, hv11_acc, h11_l1, h11_l2, h11_l3,
      h11_l4, hvh11, hv10_arr, hv11_arr, hkeep11⟩ :=
    hS1CompOffsetsCore_h11 S E hw hBase200 ha200 hs200 hLoc200 haDisj hsDisj haW hsW hLocW hEO
      (om := om) (rem := rem) hwm hS1 hTbl hHp hAP hSP valS hVS v hVt a haLe ha valSep hs hAdm
      hwc (by omega)
  have hwm11_lt :=
    (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm11 om rem11 hev1_11 hwm).2
  obtain ⟨wm12, rem12, hev12, hrem12, hv12_acc, hv12_arr, hfr12⟩ :=
    core_seg12 S E hw hBase200 hs200 hLoc200 hsDisj hsW hLocW hEO hS1 hTbl hSP valS hVS v hVt
      a haLe valSep hs hAdm hwc hwm11_lt h11_sc hv11_acc h11_l3 hvh11 hkeep11 (om := om)
      (rem11 := rem11) (by omega)
  have h200L : 200 ≤ locPtr := by omega
  have hk12_loc : ∀ x, locPtr ≤ x → x < locPtr + s1LocSize → wm12 x = wm11 x := fun x h1 h2 =>
    hfr12 x (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega))
  refine ⟨wm12, rem12, core_h12_join hw hwm hev1_11 hev12, by omega,
    (hfr12 dvScore0 (by decide) (by decide) (Or.inl (by dsimp only [dvScore0]; omega))).trans
      h11_sc,
    (hfr12 dvHeap (by decide) (by decide) (Or.inl (by dsimp only [dvHeap]; omega))).trans h11_hp,
    hv12_acc,
    (hk12_loc _ (by omega) (by dsimp only [s1LocDemSrcOffPtr, s1LocSize]; omega)).trans h11_l1,
    (hk12_loc _ (by omega) (by dsimp only [s1LocDemDstOffPtr, s1LocSize]; omega)).trans h11_l2,
    (hk12_loc _ (by omega) (by dsimp only [s1LocSupSrcOffPtr, s1LocSize]; omega)).trans h11_l3,
    (hk12_loc _ (by omega) (by dsimp only [s1LocSupDstOffPtr, s1LocSize]; omega)).trans h11_l4,
    fun j hj => (hk12_loc _ (by omega)
      (by dsimp only [s1LocDSrcPtr, s1LocSize]; omega)).trans (hvh11 j hj),
    fun i => (hfr12 _ (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by have := i.isLt; omega))).trans (hv10_arr i),
    fun i => (hfr12 _ (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by have := i.isLt; omega))).trans (hv11_arr i),
    hv12_arr, fun x hx hnot hl hd => (hfr12 x hx (fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hnot (by decide))
      (hd.imp (fun h => by omega) id)).trans (hkeep11 x hx hnot hl
        (hd.imp id (fun h => by omega)))⟩

private lemma core_seg13 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr sPtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr) (hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hsDisj : sPtr + Fintype.card N.E ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ sPtr)
    (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm wm12 om : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm)
    (hTbl : wm dvTblPtr = basePtr) (hSP : wm dvS1SPtr = sPtr)
    (valS : ℕ) (hVS : wm dvS1ValS = valS) (v : Fin (Fintype.card N.V))
    (hVt : wm dvS1Vert = v.val) (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (hwm12_lt : ∀ x, wm12 x < 2 ^ w) (h12_sc : wm12 dvScore0 = locPtr)
    (hv12_acc : wm12 dvAcc1 = segTotal a (incDemSrc N ((Fintype.equivFin N.V).symm v)) +
      segTotal a (incDemDst N ((Fintype.equivFin N.V).symm v)) +
      segTotal (fun e => valS + valSep e) (incSupSrc N ((Fintype.equivFin N.V).symm v)))
    (h12_l4 : wm12 (locPtr + s1LocSupDstOffPtr) =
      locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E)
    (hvh12 : ∀ j < 10,
      wm12 (locPtr + s1LocDSrcPtr + j) = wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + j))
    (hkeep12' : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvAcc1, dvI, dvIBnd, dvTmp1, dvTmp2,
      dvTmp3, dvTmp4, dvTmp5] → (x < locPtr ∨ locPtr + s1LocSize ≤ x) →
      (x < locPtr + s1LocSize ∨
        locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ≤ x) →
      wm12 x = wm x)
    {rem12 : ℕ} (hrem12' : 275 * w + 2000 + Fintype.card N.E * (132 * w + 1648) ≤ rem12) :
    let vv := (Fintype.equivFin N.V).symm v
    ∃ wm13 rem13,
      evalMemStmt w R A u Dc (mSeqList hS1CompOffsetsCore_s13) wm12 om rem12 =
        some (wm13, om, rem13) ∧
      rem12 - (275 * w + 2000 + Fintype.card N.E * (132 * w + 1648)) ≤ rem13 ∧
      wm13 dvAcc1 = incNumIn N a (valS, valSep) vv ∧
      (∀ e : Fin (Fintype.card N.E),
        wm13 (locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E + e.val) =
          supDstOff N vv a (valS, valSep) ((eIdx N).symm e)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvAcc1] →
        (x < locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ∨
          locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ x) →
        wm13 x = wm12 x) := by
  intro vv
  let I : S1Inst E.T :=
    { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
      ι := (valS, valSep), v := vv, Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
  let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  have h200 : 200 ≤ 2 ^ w := by omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hCap := (s1Inst_total_le_cap S E a haLe valS valSep hAdm vv hwc).trans_lt hEO.tot_half
  have hnE_w : nE < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have h200L : 200 ≤ locPtr := by omega
  have hLocS_w : locPtr + s1LocSize < 2 ^ w := by omega
  have hHdrLe : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hHdrLt : ∀ off, off < s1HdrSize →
      basePtr + off < 2 ^ w ∧ 200 ≤ basePtr + off ∧
        (basePtr + off < locPtr ∨ locPtr + s1LocSize ≤ basePtr + off) :=
    fun _ _ => ⟨by omega, by omega, Or.inl (by omega)⟩
  have hEx := s1MemOK_extra hS1
  have hVert := s1MemOK_vert hS1 v
  have hSup_ge : basePtr ≤ wm (basePtr + s1OffSupIncPtr) := hEx.2.2.2.2.2.2.2.2.1
  have hSup_le : wm (basePtr + s1OffSupIncPtr) + 2 * (nV * nE) ≤
      basePtr + (s1StaticWords S E libOff basePtr).length := hEx.2.2.2.2.2.2.2.2.2.1
  have hvE_le : 2 * (v.val * nE) + 2 * nE ≤ 2 * (nV * nE) := by
    have h1 := Nat.mul_le_mul_right nE (show v.val + 1 ≤ nV from v.isLt)
    rw [Nat.add_one_mul] at h1; omega
  have hSup_hi : wm (basePtr + s1OffSupIncPtr) + 2 * (v.val * nE) + 2 * nE ≤
      basePtr + (s1StaticWords S E libOff basePtr).length := by omega
  let vhP := wm (basePtr + s1OffVertHdrPtr) + 10 * v.val
  have hp0_ge : basePtr ≤ wm (vhP + 0) := by
    dsimp only [vhP]; rw [add_zero]; exact hVert.2.2.2.2.2.2.2.2.2.1
  have hp1_eq_ : wm (vhP + 2) = wm (vhP + 0) + (incDemSrc N vv).length := by
    dsimp only [vhP]; rw [add_zero, hVert.2.2.2.2.2.1, hVert.1]
  have hp2_eq_ : wm (vhP + 4) = wm (vhP + 2) + (incDemDst N vv).length := by
    dsimp only [vhP]; rw [hVert.2.2.2.2.2.2.1, hVert.2.1]
  have hp3_eq_ : wm (vhP + 6) = wm (vhP + 4) + (incSupSrc N vv).length := by
    dsimp only [vhP]; rw [hVert.2.2.2.2.2.2.2.1, hVert.2.2.1]
  have hp4_le_ : wm (vhP + 6) + (incSupDst N vv).length ≤
      basePtr + (s1StaticWords S E libOff basePtr).length := by
    have h1 := hVert.2.2.2.2.2.2.2.2.1; have h2 := hVert.2.2.2.1
    have h3 := hVert.2.2.2.2.2.2.2.2.2.2.1; rw [h1, h2] at h3
    dsimp only [vhP]; exact (Nat.le_add_right _ _).trans h3
  let pDS := locPtr + s1LocSize
  let pSS := locPtr + s1LocSize + 2 * nI
  let pSD := locPtr + s1LocSize + 2 * nI + nE
  have hIn_w : I.nIn < 2 ^ w := by
    have h1 : I.nIn ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff,
        S1Inst.cOff]; omega
    have h2 : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt h1
      (lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_right I.total 64) hCap) h2)
  have hvalS_w : valS < 2 ^ w := by
    have hmd : maxDem N a ≤ maxA := Finset.sup_le fun i _ => haLe i
    have h2 : detDepth E.T a ≤ E.C_d * (maxA + 1) * E.T.j₀ :=
      ((E.hC_d a).trans (Nat.mul_le_mul_left _ (by omega))).trans
        (Nat.le_mul_of_pos_right _ E.T.hj₀)
    exact lt_of_le_of_lt (hAdm.1.trans (Nat.mul_le_mul_right _ h2)) hEO.arith.smMul_lt
  have hm9_tblS : ∀ (arrP arrN : ℕ), locPtr + s1LocSize ≤ arrP → arrP + arrN ≤ arrEnd →
      ∀ off ∈ [s1OffNE, s1OffSupIncPtr],
        basePtr + off < 2 ^ w ∧ 200 ≤ basePtr + off ∧
          (basePtr + off < arrP ∨ arrP + arrN ≤ basePtr + off) := by
    intro arrP arrN h1 _ off ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    have hoff : off < s1HdrSize := by rcases ho with rfl | rfl <;> decide
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  have hv_nE_half' : v.val * nE < 2 ^ (w - 1) := by
    have h1 : 2 * (v.val * nE) ≤ 2 * (nV * nE) := Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right nE (le_of_lt v.isLt))
    have h2 := hEx.2.2.2.2.2.2.2.2.2.1
    have h3 : 2 * (v.val * nE) < 2 ^ w := by dsimp only [nV, nE] at h1 h2 ⊢; omega
    have hpow : 2 * 2 ^ (w - 1) = 2 ^ w := by
      have : w = (w - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    omega
  have hkeep12 : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvAcc1, dvI, dvIBnd, dvTmp1, dvTmp2,
      dvTmp3, dvTmp4, dvTmp5] → (x < locPtr ∨ locPtr + s1LocSize ≤ x) →
      (x < pDS ∨ pSS + nE ≤ x) → wm12 x = wm x :=
    fun x hx hnot hl hd => hkeep12' x hx hnot hl (by dsimp only [pDS, pSS, nI, nE] at hd; omega)
  have hSupDst_tot : segTotal a (incDemSrc N vv) + segTotal a (incDemDst N vv) +
      segTotal (fun e => valS + valSep e) (incSupSrc N vv) +
      segTotal (fun e => valS + valSep e) (incSupDst N vv) < 2 ^ w := hIn_w
  have hSeg4 : ((incSupDst N vv).length + nE) * (66 * w + 800 + 24) ≤
      nE * (132 * w + 1648) := by
    have hl : (incSupDst N vv).length ≤ nE :=
      by simpa using List.Nodup.length_le_card (incSupDst_nodup N vv)
    calc _ ≤ (nE + nE) * (66 * w + 824) := Nat.mul_le_mul_right _ (by omega)
      _ = nE * (132 * w + 1648) := by ring
  have hrem12'' : 275 * w + 2000 + nE * (132 * w + 1648) ≤ rem12 := hrem12'
  obtain ⟨wm13, rem13, hev13, hrem13, hv13_acc, hv13_arr, hfr13⟩ :=
    evalMemStmt_hS1CompSegOff (w := w) (srcArrSlot := dvS1SPtr) (extraVal := valS) (extraE := eV
      dvS1ValS)
      (om := om) (rem := rem12) (R := R) (A := A) (u := u) (Dc := Dc) hw nE (eIdx N)
      (incSupDst N vv) (incSupDst_nodup N vv) (fun e => valS + valSep e) pSD (wm (vhP + 6))
      (wm (basePtr + s1OffSupIncPtr) + 2 * (v.val * nE)) locPtr sPtr
      (segTotal a (incDemSrc N vv) + segTotal a (incDemDst N vv) +
        segTotal (fun e => valS + valSep e) (incSupSrc N vv))
      s1LocSupDstOffPtr s1LocSDstPtr s1LocSDstLen s1OffNE s1OffSupIncPtr 1
      (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) hnE_w
      (fun k hk => ⟨Or.inl (by omega),
        by omega⟩)
      (by omega)
      (by omega)
      (by omega)
      (fun j hj => Or.inl (by omega))
      (by decide) (by decide) (dv200 h200)
      (fun wm' h' => ⟨trivial, by
      simp [evalHExpr, (h' dvS1ValS (by decide) (by decide)
        (by dsimp only [dvS1ValS]; omega)).trans ((hkeep12 dvS1ValS (by decide) (by decide)
        (by dsimp only [dvS1ValS]; omega) (by dsimp only [dvS1ValS]; omega)).trans hVS)]⟩)
      (by decide)
      ((hkeep12 dvS1SPtr (by decide) (by decide) (by dsimp only [dvS1SPtr]; omega)
        (by dsimp only [dvS1SPtr]; omega)).trans hSP)
      (fun k hk => ⟨by omega, by omega,
        hsDisj.imp (fun h => by dsimp only [pSD, nE] at hk ⊢; omega)
          (fun h => by dsimp only [pSD, nI, nE]; omega)⟩)
      (fun x => by
        have hx := x.isLt; dsimp only [nE] at hx
        rw [(hkeep12 (sPtr + x.val) (by omega) (not_mem_of_200 (by decide) (by omega))
          (hsDisj.imp (fun h => by omega) (fun h => by omega))
          (hsDisj.imp (fun h => by dsimp only [pDS]; omega)
            (fun h => by dsimp only [pSS, nI, nE]; omega))).trans (hs x)]; omega)
      hSupDst_tot hwm12_lt
      h12_sc
      ((hkeep12 dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)
        (by dsimp only [dvTblPtr]; omega)).trans hTbl)
      hv12_acc h12_l4 (hvh12 6 (by decide)) ((hvh12 7 (by decide)).trans hVert.2.2.2.1)
      ((hkeep12 _ (by omega) (not_mem_of_200 (by decide) (by omega)) (hHdrLt s1OffNE
        (by decide)).2.2 (Or.inl
          (by dsimp only [pDS, s1OffNE, s1HdrSize] at hHdrLe ⊢; omega))).trans
        hS1.hdr_nE)
      ((hkeep12 _ (by omega) (not_mem_of_200 (by decide) (by omega)) (hHdrLt s1OffSupIncPtr
        (by decide)).2.2 (Or.inl
          (by dsimp only [pDS, s1OffSupIncPtr, s1HdrSize] at hHdrLe ⊢; omega))).trans
        (by rw [s1MemOK_hdr_eq hS1 s1OffSupIncPtr (by decide)]))
      ((hkeep12 dvS1Vert (by decide) (by decide) (by dsimp only [dvS1Vert]; omega)
        (by dsimp only [dvS1Vert]; omega)).trans hVt)
      rfl hv_nE_half'
      (fun e => (hkeep12 _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by dsimp only [pDS]; omega))).trans
        (by simpa [mem_incSupDst, nE, vv, Nat.mul_add, Nat.add_assoc] using
          (hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v
              e).2))
      (fun k => (hkeep12 _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by dsimp only [pDS]; omega))).trans
        (hVert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k))
      (by omega) (hm9_tblS pSD nE (by omega) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem13
  refine ⟨wm13, rem13, hev13, by dsimp only [nE] at hSeg4 hrem13; omega, hv13_acc, hv13_arr,
    fun x hx hnot hd => hfr13 x hx hnot (by dsimp only [pSD, nI, nE]; omega)⟩

private lemma hS1CompOffsetsCore_h13 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr aPtr sPtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr) (hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (haDisj : aPtr + Fintype.card N.I ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ aPtr)
    (hsDisj : sPtr + Fintype.card N.E ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ sPtr)
    (haW : aPtr + Fintype.card N.I < 2 ^ w) (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hHp : wm dvHeap = locPtr) (hAP : wm dvS1APtr = aPtr) (hSP : wm dvS1SPtr = sPtr)
    (valS : ℕ) (hVS : wm dvS1ValS = valS) (v : Fin (Fintype.card N.V))
    (hVt : wm dvS1Vert = v.val) (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    {rem : ℕ} (hrem : 1500 * w + 16000 + Fintype.card N.I * (264 * w + 3272) +
      Fintype.card N.E * (264 * w + 3296) ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
    ∃ wm13 rem13,
      evalMemStmt w R A u Dc (mSeqList (hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s4))
        wm om rem = some (wm13, om, rem13) ∧
      rem - (1500 * w + 16000 + Fintype.card N.I * (264 * w + 3272) +
        Fintype.card N.E * (264 * w + 3296)) ≤ rem13 ∧
      wm13 dvScore0 = locPtr ∧ wm13 dvHeap = arrEnd ∧ wm13 dvAcc1 = I.nIn ∧
      wm13 (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
      wm13 (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I ∧
      wm13 (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I ∧
      wm13 (locPtr + s1LocSupDstOffPtr) =
        locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ∧
      (∀ j < 10,
        wm13 (locPtr + s1LocDSrcPtr + j) = wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + j)) ∧
      (∀ i : Fin (Fintype.card N.I),
        wm13 (locPtr + s1LocSize + i.val) = demSrcOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ i : Fin (Fintype.card N.I),
        wm13 (locPtr + s1LocSize + Fintype.card N.I + i.val) =
          demDstOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm13 (locPtr + s1LocSize + 2 * Fintype.card N.I + e.val) =
          supSrcOff N I.v I.a I.ι ((eIdx N).symm e)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm13 (locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E + e.val) =
          supDstOff N I.v I.a I.ι ((eIdx N).symm e)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvAcc1, dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3,
        dvTmp4, dvTmp5] → (x < locPtr ∨ arrEnd ≤ x) → wm13 x = wm x) := by
  intro I arrEnd
  have hSegS : Fintype.card N.E * (264 * w + 3296) =
      Fintype.card N.E * (132 * w + 1648) + Fintype.card N.E * (132 * w + 1648) := by ring
  obtain ⟨wm12, rem12, hev1_12, hrem12, h12_sc, h12_hp, hv12_acc, h12_l1, h12_l2, h12_l3,
      h12_l4, hvh12, hv10_arr, hv11_arr, hv12_arr, hkeep12⟩ :=
    hS1CompOffsetsCore_h12 S E hw hBase200 ha200 hs200 hLoc200 haDisj hsDisj haW hsW hLocW hEO
      (om := om) (rem := rem) hwm hS1 hTbl hHp hAP hSP valS hVS v hVt a haLe ha valSep hs hAdm
      hwc (by omega)
  have hwm12_lt :=
    (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm12 om rem12 hev1_12 hwm).2
  obtain ⟨wm13, rem13, hev13, hrem13, hv13_acc, hv13_arr, hfr13⟩ :=
    core_seg13 S E hw hBase200 hs200 hLoc200 hsDisj hsW hLocW hEO hS1 hTbl hSP valS hVS v hVt
      a haLe valSep hs hAdm hwc hwm12_lt h12_sc hv12_acc h12_l4 hvh12 hkeep12 (om := om)
      (rem12 := rem12) (by omega)
  have h200L : 200 ≤ locPtr := by omega
  have hkeep13_loc : ∀ x, locPtr ≤ x → x < arrEnd - Fintype.card N.E → wm13 x = wm12 x :=
    fun x h1 h2 => hfr13 x (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by dsimp only [arrEnd] at h2; omega))
  refine ⟨wm13, rem13, core_h13_join hw hwm hev1_12 hev13, by omega,
    (hfr13 dvScore0 (by decide) (by decide) (Or.inl (by dsimp only [dvScore0]; omega))).trans
      h12_sc,
    (hfr13 dvHeap (by decide) (by decide) (Or.inl (by dsimp only [dvHeap]; omega))).trans h12_hp,
    hv13_acc,
    (hkeep13_loc _ (by omega)
      (by dsimp only [s1LocDemSrcOffPtr, s1LocSize, arrEnd]; omega)).trans h12_l1,
    (hkeep13_loc _ (by omega)
      (by dsimp only [s1LocDemDstOffPtr, s1LocSize, arrEnd]; omega)).trans h12_l2,
    (hkeep13_loc _ (by omega)
      (by dsimp only [s1LocSupSrcOffPtr, s1LocSize, arrEnd]; omega)).trans h12_l3,
    (hkeep13_loc _ (by omega)
      (by dsimp only [s1LocSupDstOffPtr, s1LocSize, arrEnd]; omega)).trans h12_l4,
    fun j hj => (hkeep13_loc _ (by omega)
      (by dsimp only [s1LocDSrcPtr, s1LocSize, arrEnd]; omega)).trans (hvh12 j hj),
    fun i => (hkeep13_loc _ (by omega)
      (by have := i.isLt; dsimp only [arrEnd]; omega)).trans (hv10_arr i),
    fun i => (hkeep13_loc _ (by omega)
      (by have := i.isLt; dsimp only [arrEnd]; omega)).trans (hv11_arr i),
    fun e => (hkeep13_loc _ (by omega)
      (by have := e.isLt; dsimp only [arrEnd]; omega)).trans (hv12_arr e),
    hv13_arr, fun x hx hnot hdis => (hfr13 x hx (fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hnot (by decide))
      (hdis.imp (fun h => by omega) (fun h => by dsimp only [arrEnd] at h; omega))).trans
      (hkeep12 x hx hnot (hdis.imp id (fun h => by dsimp only [arrEnd] at h; omega))
        (hdis.imp (fun h => by omega) (fun h => by dsimp only [arrEnd] at h; omega)))⟩

private lemma core_payMax_loop {w R A u : ℕ} {Dc wm16 om : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w) {basePtr sPtr nE : ℕ} (hBase200 : 200 ≤ basePtr) (hs200 : 200 ≤ sPtr)
    (hHdrW : basePtr + s1OffNE < 2 ^ w) (hsW : sPtr + nE < 2 ^ w) (hnE_w : nE < 2 ^ w)
    (valSepFn : Fin nE → ℕ) (hwm16_lt : ∀ x, wm16 x < 2 ^ w)
    (hTbl : wm16 dvTblPtr = basePtr) (hSP : wm16 dvS1SPtr = sPtr)
    (hNE : wm16 (basePtr + s1OffNE) = nE) (hT1 : wm16 dvTmp1 = 0)
    (hs : ∀ e : Fin nE, wm16 (sPtr + e.val) = valSepFn e)
    {rem16 : ℕ} (hrem16 : 250 + nE * 600 ≤ rem16) :
    ∃ wm17 rem17,
      evalMemStmt w R A u Dc
        (hForRange dvE dvEBnd (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))
          (mSeqList
            [ hAssign dvTmp2 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
              hIfZero (eUlt (eV dvTmp1) (eV dvTmp2)) .nop (hAssign dvTmp1 (eV dvTmp2)) ]))
        wm16 om rem16 = some (wm17, om, rem17) ∧
      rem16 - (250 + nE * 600) ≤ rem17 ∧
      wm17 dvTmp1 = Finset.univ.sup valSepFn ∧
      (∀ x, 32 ≤ x → x ∉ [dvE, dvEBnd, dvTmp1, dvTmp2] → wm17 x = wm16 x) := by
  let supPrefix : ℕ → ℕ := fun k =>
    ((Finset.univ : Finset (Fin nE)).filter (fun e => e.val < k)).sup valSepFn
  have hSup_all : supPrefix nE = Finset.univ.sup valSepFn := by
    dsimp only [supPrefix]
    have hfilt : (Finset.univ : Finset (Fin nE)).filter (fun e => e.val < nE) = Finset.univ :=
      by ext e; simp
    rw [hfilt]
  let keptPM : List ℕ := [dvE, dvEBnd, dvTmp1, dvTmp2]
  let InvPM : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ nE ∧ wm' dvEBnd = nE ∧ wm' dvE = nE - n ∧ wm' dvTmp1 = supPrefix (nE - n) ∧
    (∀ x, 32 ≤ x → x ∉ keptPM → wm' x = wm16 x)
  have hInvPM_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvPM n w1 → InvPM n w2 :=
    fun _ _ _ heq ⟨hn, hb, he, ht1, hoth⟩ =>
      ⟨hn, (heq dvEBnd (by decide)).symm.trans hb, (heq dvE (by decide)).symm.trans he,
        (heq dvTmp1 (by decide)).symm.trans ht1,
        fun x hx hnot => (heq x hx).symm.trans (hoth x hx hnot)⟩
  have hInvPM_init : ∀ w17, (∀ x, 32 ≤ x → w17 x =
      Function.update (Function.update wm16 dvE 0) dvEBnd nE x) → InvPM (nE - 0) w17 := by
    intro w17 h17
    refine ⟨le_rfl, by rw [h17 dvEBnd (by decide), Function.update_self],
      by rw [h17 dvE (by decide), Function.update_of_ne (by decide), Function.update_self]; omega,
      ?_, fun x hx hnot => ?_⟩
    · rw [h17 dvTmp1 (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hT1]
      dsimp only [supPrefix]; simp
    · rw [h17 x hx, Function.update_of_ne (fun h => hnot (by simp [keptPM, h])),
        Function.update_of_ne (fun h => hnot (by simp [keptPM, h]))]
  have hInvPM_lo : ∀ n w', InvPM n w' → w' dvEBnd = nE ∧ w' dvE = nE - n ∧
      (0 < n → w' dvE < nE) := fun _ _ ⟨hn, hb, he, _, _⟩ => ⟨hb, he, fun _ => by omega⟩
  have hStepPM : ∀ n wm' om' rem', 0 < n → InvPM n wm' → (∀ x, wm' x < 2 ^ w) → 400 ≤ rem' →
      ∃ wmB omB remB,
        evalMemStmt w R A u Dc
          (mSeqList
            [ hAssign dvTmp2 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
              hIfZero (eUlt (eV dvTmp1) (eV dvTmp2)) .nop (hAssign dvTmp1 (eV dvTmp2)) ])
          wm' om' rem' = some (wmB, omB, remB) ∧
        rem' - 400 ≤ remB ∧ wmB dvE = wm' dvE ∧ wmB dvEBnd = wm' dvEBnd ∧
        InvPM (n - 1) (Function.update wmB dvE (wm' dvE + 1)) := by
    intro n wm' om' rem' hn ⟨hn_le, hb', he', ht1', hoth'⟩ hwm' hrem'
    let k := nE - n
    have hk_lt : k < nE := by omega
    have hm'_sp : wm' dvS1SPtr = sPtr := (hoth' dvS1SPtr (by decide) (by decide)).trans hSP
    have hm'_sk : wm' (sPtr + k) = valSepFn ⟨k, hk_lt⟩ :=
      (hoth' _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans (hs ⟨k, hk_lt⟩)
    have heB1 : evalHExpr w R A Dc wm' (eAdd (eV dvS1SPtr) (eV dvE)) = some (sPtr + k) :=
      evalHExpr_add (emit_eV hm'_sp) (emit_eV he') (by omega)
    obtain ⟨wmB1, remB1, hevB1, hremB1, hvB1, hfrB1⟩ :=
      evalMemStmt_hAssign (om := om') (rem := rem') (dst := dvTmp2)
        (e := eLoad (eAdd (eV dvS1SPtr) (eV dvE))) (by omega) (by decide)
        ⟨(dv200 h200), (dv200 h200)⟩ hwm' ⟨⟨trivial, trivial⟩, sPtr + k, heB1, by omega⟩
        ((evalHExpr_load heB1).trans (by rw [hm'_sk])) (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hremB1
    have hwmB1_lt := (evalMemStmt_props w R A u Dc (by omega) rem' _ wm' om' wmB1 om' remB1
      hevB1 hwm').2
    have hmB1_t1 : wmB1 dvTmp1 = supPrefix k :=
      (hfrB1 dvTmp1 (by decide) (by decide)).trans ht1'
    have he_ult : evalHExpr w R A Dc wmB1 (eUlt (eV dvTmp1) (eV dvTmp2)) =
        some (if supPrefix k < valSepFn ⟨k, hk_lt⟩ then 1 else 0) := by
      simp [evalHExpr, evalMemBinOp, hmB1_t1, hvB1]
    obtain ⟨wmZ, remZ, hevZ, hremZ, hwmZ_lt, hfrZ⟩ :=
      hRun_hIfZero (e := eUlt (eV dvTmp1) (eV dvTmp2)) (sThen := .nop)
        (sElse := hAssign dvTmp1 (eV dvTmp2)) (om := om') (rem := remB1) (by omega) (by decide)
        ⟨(dv200 h200), (dv200 h200)⟩ hwmB1_lt ⟨trivial, trivial⟩ he_ult
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hremZ
    have hsup_succ : supPrefix (k + 1) = max (supPrefix k) (valSepFn ⟨k, hk_lt⟩) := by
      dsimp only [supPrefix]
      have hf : (Finset.univ : Finset (Fin nE)).filter (fun e => e.val < k + 1) =
          insert ⟨k, hk_lt⟩ ((Finset.univ : Finset (Fin nE)).filter (fun e => e.val < k)) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hf, Finset.sup_insert, max_comm]
    by_cases hlt : supPrefix k < valSepFn ⟨k, hk_lt⟩
    · rw [if_neg (by simp [hlt])] at hevZ
      obtain ⟨wmB2, remB2, hevB2, hremB2, hvB2, hfrB2⟩ :=
        evalMemStmt_hAssign (om := om') (rem := remZ) (dst := dvTmp1) (e := eV dvTmp2)
          (by omega) (by decide) (dv200 h200) hwmZ_lt trivial
          (emit_eV ((hfrZ dvTmp2 (by decide)).trans hvB1)) (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hremB2
      refine ⟨wmB2, om', remB2, hMemStmt_seq_eq (by omega) hwm' hevB1 (hevZ.trans hevB2),
        by omega,
        (hfrB2 dvE (by decide) (by decide)).trans ((hfrZ dvE (by decide)).trans
          (hfrB1 dvE (by decide) (by decide))),
        (hfrB2 dvEBnd (by decide) (by decide)).trans ((hfrZ dvEBnd (by decide)).trans
          (hfrB1 dvEBnd (by decide) (by decide))),
        ⟨by omega, ?_, ?_, ?_, fun x hx hnot => ?_⟩⟩
      · exact (Function.update_of_ne (by decide) _ wmB2).trans
          ((hfrB2 dvEBnd (by decide) (by decide)).trans ((hfrZ dvEBnd (by decide)).trans
            ((hfrB1 dvEBnd (by decide) (by decide)).trans hb')))
      · rw [Function.update_self, he']; exact arith_sub_add_one hn hn_le
      · rw [Function.update_of_ne (by decide), hvB2, (arith_sub_add_one hn hn_le).symm,
          hsup_succ, max_eq_right (le_of_lt hlt)]
      · rw [Function.update_of_ne (fun h => hnot (by simp [keptPM, h]))]
        exact (hfrB2 x hx (fun h => hnot (by simp [keptPM, h]))).trans
          ((hfrZ x hx).trans ((hfrB1 x hx (fun h => hnot (by simp [keptPM, h]))).trans
            (hoth' x hx hnot)))
    · rw [if_pos (by simp [hlt])] at hevZ
      have hevB2 : evalMemStmt w R A u Dc
          (hIfZero (eUlt (eV dvTmp1) (eV dvTmp2)) .nop (hAssign dvTmp1 (eV dvTmp2)))
          wmB1 om' remB1 = some (wmZ, om', remZ) := by rw [hevZ]; simp [evalMemStmt]
      refine ⟨wmZ, om', remZ, hMemStmt_seq_eq (by omega) hwm' hevB1 hevB2, by omega,
        (hfrZ dvE (by decide)).trans (hfrB1 dvE (by decide) (by decide)),
        (hfrZ dvEBnd (by decide)).trans (hfrB1 dvEBnd (by decide) (by decide)),
        ⟨by omega, ?_, ?_, ?_, fun x hx hnot => ?_⟩⟩
      · exact (Function.update_of_ne (by decide) _ wmZ).trans
          ((hfrZ dvEBnd (by decide)).trans ((hfrB1 dvEBnd (by decide) (by decide)).trans hb'))
      · rw [Function.update_self, he']; exact arith_sub_add_one hn hn_le
      · rw [Function.update_of_ne (by decide), hfrZ dvTmp1 (by decide), hmB1_t1,
          (arith_sub_add_one hn hn_le).symm, hsup_succ, max_eq_left (Nat.le_of_not_lt hlt)]
      · rw [Function.update_of_ne (fun h => hnot (by simp [keptPM, h]))]
        exact (hfrZ x hx).trans ((hfrB1 x hx (fun h => hnot (by simp [keptPM, h]))).trans
          (hoth' x hx hnot))
  obtain ⟨wm17, om17, rem17, hev17, hrem17, hIF17⟩ :=
    evalMemStmt_hForRange_run (by omega) dvE dvEBnd (dv200 h200) (dv200 h200)
      (by decide) (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))) _ 400 (by decide)
      (by decide) trivial ⟨(dv200 h200), trivial⟩ wm16 om rem16 0 nE hwm16_lt trivial
      (emit_eC (Nat.two_pow_pos w))
      (fun wm17 h17 => hLoadTbl_eval (R := R) (A := A) (Dc := Dc) (dvLt h200) hHdrW (by omega)
        ((h17 dvTblPtr (by decide) (by decide)).trans hTbl)
        ((h17 _ (by omega) (by dsimp only [dvE]; omega)).trans hNE))
      (Nat.zero_le _) hnE_w InvPM hInvPM_fr hInvPM_init hInvPM_lo hStepPM
      (by rw [Nat.sub_zero]; dsimp only [hExprCost]; omega)
  have hom17 : om17 = om :=
    evalMemStmt_hForRange_om_eq (by omega) (by
      simp only [mSeqList, MemStmt.NoStoreOut, Bool.and_eq_true]
      exact ⟨hAssign_noStoreOut _ _, hIfZero_noStoreOut _ rfl (hAssign_noStoreOut _ _)⟩) hev17
  rw [hom17] at hev17
  rcases hIF17 with ⟨_, _, _, hpm17, hoth17⟩
  rw [Nat.sub_zero, hSup_all] at hpm17
  rw [Nat.sub_zero] at hrem17; dsimp only [hExprCost] at hrem17
  exact ⟨wm17, rem17, hev17, by omega, hpm17, hoth17⟩

private lemma core_refEnd_cost_le (w ptr : ℕ) :
    (((hExprCost w (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffRefEndPtr)))
          (eMul (eC 2) (eV dvS1Vert))) + 24) +
      (hExprCost w (eLoad (eV dvTmp1)) + 24)) +
      (hExprCost w (eLoad (eAdd (eV dvTmp1) (eC 1))) + 24)) +
      (hExprCost w (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC ptr))) (eV dvTmp2))) + 114) ≤
    100 * w + 1500 := by
  dsimp only [hExprCost]; omega

private lemma core_refEnd_steps {w R A u : ℕ} {Dc wm18 om : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w) {basePtr locPtr pSS pSD refBase vVal epIdx srcVal dstVal : ℕ}
    (epSide : Bool) (hBase200 : 200 ≤ basePtr) (h200L : 200 ≤ locPtr)
    (hRefGE : basePtr ≤ refBase) (hHdrW : basePtr + s1OffRefEndPtr < 2 ^ w)
    (hRefW : refBase + 2 * vVal + 2 < 2 ^ w) (hv_w : vVal < 2 ^ (w - 1))
    (hLocW : locPtr + s1LocSize < 2 ^ w) (hpSS200 : 200 ≤ pSS) (hpSD200 : 200 ≤ pSD)
    (hpSSW : pSS + epIdx < 2 ^ w) (hpSDW : pSD + epIdx < 2 ^ w)
    (hwm18_lt : ∀ x, wm18 x < 2 ^ w) (hTbl : wm18 dvTblPtr = basePtr)
    (hRefP : wm18 (basePtr + s1OffRefEndPtr) = refBase) (hVt : wm18 dvS1Vert = vVal)
    (hSc : wm18 dvScore0 = locPtr) (hR0 : wm18 (refBase + 2 * vVal) = epIdx)
    (hR1 : wm18 (refBase + 2 * vVal + 1) = epSide.toNat)
    (hPSS : wm18 (locPtr + s1LocSupSrcOffPtr) = pSS)
    (hPSD : wm18 (locPtr + s1LocSupDstOffPtr) = pSD)
    (hSrc : wm18 (pSS + epIdx) = srcVal) (hDst : wm18 (pSD + epIdx) = dstVal)
    {rem18 : ℕ} (hrem18 : 100 * w + 1500 ≤ rem18) :
    ∃ wm21 rem21,
      evalMemStmt w R A u Dc
        (mSeqList
          [ hAssign dvTmp1 (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffRefEndPtr)))
              (eMul (eC 2) (eV dvS1Vert))),
            hAssign dvTmp2 (eLoad (eV dvTmp1)),
            hIfZero (eLoad (eAdd (eV dvTmp1) (eC 1)))
              (hStoreLoc s1LocRefOff
                (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupSrcOffPtr)))
                  (eV dvTmp2))))
              (hStoreLoc s1LocRefOff
                (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupDstOffPtr)))
                  (eV dvTmp2)))) ])
        wm18 om rem18 = some (wm21, om, rem21) ∧
      rem18 - (100 * w + 1500) ≤ rem21 ∧
      wm21 (locPtr + s1LocRefOff) = (if epSide then dstVal else srcVal) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → x ≠ dvTmp2 → x ≠ locPtr + s1LocRefOff →
        wm21 x = wm18 x) := by
  let refP := refBase + 2 * vVal
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by omega
  obtain ⟨hl18_r, he18_r⟩ := hLoadTbl_eval (R := R) (A := A) (Dc := Dc)
    (dvLt h200) hHdrW (by omega) hTbl hRefP
  have he19 : evalHExpr w R A Dc wm18
      (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffRefEndPtr))) (eMul (eC 2) (eV dvS1Vert))) =
      some refP :=
    evalHExpr_add he18_r (evalHExpr_mul (emit_eC h2_w) (emit_eV hVt) (by omega) hv_w) (by omega)
  obtain ⟨wm19, rem19, hev19, hrem19, hv19, hfr19⟩ :=
    evalMemStmt_hAssign (om := om) (rem := rem18) (dst := dvTmp1)
      (e := eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffRefEndPtr))) (eMul (eC 2) (eV dvS1Vert)))
      (by omega) (by decide) ⟨⟨(dv200 h200), trivial⟩, ⟨trivial, (dv200 h200)⟩⟩ hwm18_lt
      ⟨hl18_r, ⟨trivial, trivial⟩⟩ he19 (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem19
  have hwm19_lt := (evalMemStmt_props w R A u Dc (by omega) rem18 _ wm18 om wm19 om rem19
    hev19 hwm18_lt).2
  have hm19_r0 : wm19 refP = epIdx :=
    (hfr19 refP (by omega) (by dsimp only [dvTmp1]; omega)).trans hR0
  obtain ⟨wm20, rem20, hev20, hrem20, hv20, hfr20⟩ :=
    evalMemStmt_hAssign (om := om) (rem := rem19) (dst := dvTmp2) (e := eLoad (eV dvTmp1))
      (by omega) (by decide) (dv200 h200) hwm19_lt ⟨trivial, refP, emit_eV hv19, by omega⟩
      ((evalHExpr_load (emit_eV hv19)).trans (by rw [hm19_r0]))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem20
  have hwm20_lt := (evalMemStmt_props w R A u Dc (by omega) rem19 _ wm19 om wm20 om rem20
    hev20 hwm19_lt).2
  have hm20_t1 : wm20 dvTmp1 = refP := (hfr20 dvTmp1 (by decide) (by decide)).trans hv19
  have hm20_r1 : wm20 (refP + 1) = epSide.toNat :=
    (hfr20 _ (by omega) (by dsimp only [dvTmp2]; omega)).trans
      ((hfr19 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hR1)
  have he21_in : evalHExpr w R A Dc wm20 (eAdd (eV dvTmp1) (eC 1)) = some (refP + 1) :=
    evalHExpr_add (emit_eV hm20_t1) (emit_eC h1_w) (by omega)
  obtain ⟨wmZ, remZ, hevZ, hremZ, hwmZ_lt, hfrZ⟩ :=
    hRun_hIfZero (e := eLoad (eAdd (eV dvTmp1) (eC 1)))
      (sThen := hStoreLoc s1LocRefOff (eLoad (eAdd (eLoad (eAdd (eV dvScore0)
        (eC s1LocSupSrcOffPtr))) (eV dvTmp2))))
      (sElse := hStoreLoc s1LocRefOff (eLoad (eAdd (eLoad (eAdd (eV dvScore0)
        (eC s1LocSupDstOffPtr))) (eV dvTmp2))))
      (om := om) (rem := rem20) (by omega) (by decide) ⟨(dv200 h200), trivial⟩ hwm20_lt
      ⟨⟨trivial, trivial⟩, refP + 1, he21_in, by omega⟩
      ((evalHExpr_load he21_in).trans (by rw [hm20_r1])) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremZ
  have hkeepZ : ∀ x, 32 ≤ x → x ≠ dvTmp1 → x ≠ dvTmp2 → wmZ x = wm18 x := fun x hx h1 h2 =>
    (hfrZ x hx).trans ((hfr20 x hx h2).trans (hfr19 x hx h1))
  have hmZ_sc : wmZ dvScore0 = locPtr :=
    (hkeepZ dvScore0 (by decide) (by decide) (by decide)).trans hSc
  have hmZ_t2 : wmZ dvTmp2 = epIdx := (hfrZ dvTmp2 (by decide)).trans hv20
  cases epSide
  · simp only [Bool.toNat_false, ↓reduceIte] at hevZ
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hlp, hep⟩ := hLoadLoc_eval (R := R) (A := A) (Dc := Dc) (off := s1LocSupSrcOffPtr)
      (dvLt h200) (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by omega) hmZ_sc
      ((hkeepZ _ (by omega) (by dsimp only [dvTmp1]; omega) (by dsimp only [dvTmp2]; omega)).trans
        hPSS)
    have heA : evalHExpr w R A Dc wmZ
        (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupSrcOffPtr))) (eV dvTmp2)) =
        some (pSS + epIdx) := evalHExpr_add hep (emit_eV hmZ_t2) hpSSW
    obtain ⟨wm21, rem21, hev21, hrem21, hv21, hfr21⟩ :=
      evalMemStmt_hStoreLoc (om := om) (rem := remZ) (off := s1LocRefOff)
        (valE := eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupSrcOffPtr))) (eV dvTmp2)))
        (by omega) h200 (dvLt h200) (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by decide)
        ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩ hwmZ_lt hmZ_sc
        ⟨⟨hlp, trivial⟩, pSS + epIdx, heA, by omega⟩
        ((evalHExpr_load heA).trans (by
          rw [(hkeepZ _ (by omega) (by dsimp only [dvTmp1]; omega)
            (by dsimp only [dvTmp2]; omega)).trans hSrc]))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem21
    exact ⟨wm21, rem21,
      hMemStmt_seq_eq (by omega) hwm18_lt hev19
        (hMemStmt_seq_eq (by omega) hwm19_lt hev20 (hevZ.trans hev21)),
      sub_le_of_le (sub_le_chain (sub_le_chain (sub_le_chain hrem19 hrem20) hremZ) hrem21)
        (core_refEnd_cost_le w s1LocSupSrcOffPtr),
      hv21, fun x hx h1 h2 h3 => (hfr21 x hx h3).trans (hkeepZ x hx h1 h2)⟩
  · simp only [Bool.toNat_true, one_ne_zero, ↓reduceIte] at hevZ
    simp only [↓reduceIte]
    obtain ⟨hlp, hep⟩ := hLoadLoc_eval (R := R) (A := A) (Dc := Dc) (off := s1LocSupDstOffPtr)
      (dvLt h200) (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by omega) hmZ_sc
      ((hkeepZ _ (by omega) (by dsimp only [dvTmp1]; omega) (by dsimp only [dvTmp2]; omega)).trans
        hPSD)
    have heA : evalHExpr w R A Dc wmZ
        (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupDstOffPtr))) (eV dvTmp2)) =
        some (pSD + epIdx) := evalHExpr_add hep (emit_eV hmZ_t2) hpSDW
    obtain ⟨wm21, rem21, hev21, hrem21, hv21, hfr21⟩ :=
      evalMemStmt_hStoreLoc (om := om) (rem := remZ) (off := s1LocRefOff)
        (valE := eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupDstOffPtr))) (eV dvTmp2)))
        (by omega) h200 (dvLt h200) (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by decide)
        ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩ hwmZ_lt hmZ_sc
        ⟨⟨hlp, trivial⟩, pSD + epIdx, heA, by omega⟩
        ((evalHExpr_load heA).trans (by
          rw [(hkeepZ _ (by omega) (by dsimp only [dvTmp1]; omega)
            (by dsimp only [dvTmp2]; omega)).trans hDst]))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem21
    exact ⟨wm21, rem21,
      hMemStmt_seq_eq (by omega) hwm18_lt hev19
        (hMemStmt_seq_eq (by omega) hwm19_lt hev20 (hevZ.trans hev21)),
      sub_le_of_le (sub_le_chain (sub_le_chain (sub_le_chain hrem19 hrem20) hremZ) hrem21)
        (core_refEnd_cost_le w s1LocSupDstOffPtr),
      hv21, fun x hx h1 h2 h3 => (hfr21 x hx h3).trans (hkeepZ x hx h1 h2)⟩

private lemma core_join_eval {w R A u : ℕ} {Dc wm wm13 wm21 om : ℕ → ℕ} {rem rem13 rem21 : ℕ}
    (hw : 4 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc (mSeqList (hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s4))
      wm om rem = some (wm13, om, rem13))
    (h2 : evalMemStmt w R A u Dc (mSeqList hS1CompOffsetsCore_t8)
      wm13 om rem13 = some (wm21, om, rem21)) :
    evalMemStmt w R A u Dc hS1CompOffsetsCore wm om rem = some (wm21, om, rem21) :=
  evalMemStmt_mSeqList_append (by omega)
    (hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s4) hS1CompOffsetsCore_t8
    (by simp [hS1CompOffsetsCore_h9]) (by simp [hS1CompOffsetsCore_t8, hS1CompOffsetsCore_t12])
    wm om wm13 om wm21 om rem rem13 rem21 hwm h1 h2

private lemma core_tot_cost_le (w nI nE : ℕ) :
    (1500 * w + 16000 + nI * (264 * w + 3272) + nE * (264 * w + 3296)) +
      ((((((24 + 24) + (24 + 114)) + (18 + 24)) + (250 + nE * 600)) + (24 + 114)) +
        (100 * w + 1500)) ≤
    s1CompOffsetsCoreCost nI nE w := by
  dsimp only [s1CompOffsetsCoreCost]
  have h1 : (nI + nE) * (264 * w + 4000) =
      nI * (264 * w + 3272) + nE * (264 * w + 3296) + nI * 728 + nE * 704 := by ring
  omega

private lemma core_s14_18_cost_le (nE : ℕ) :
    ((((24 + 24) + (24 + 114)) + (18 + 24)) + (250 + nE * 600)) + (24 + 114) ≤
      700 + nE * 600 := by omega

private lemma core_tot_cost_le' (w nI nE : ℕ) :
    ((1500 * w + 16000 + nI * (264 * w + 3272) + nE * (264 * w + 3296)) +
      (700 + nE * 600)) + (100 * w + 1500) ≤ s1CompOffsetsCoreCost nI nE w := by
  dsimp only [s1CompOffsetsCoreCost]
  have h1 : (nI + nE) * (264 * w + 4000) =
      nI * (264 * w + 3272) + nE * (264 * w + 3296) + nI * 728 + nE * 704 := by ring
  omega

private lemma core_s14_18 {w R A u : ℕ} {Dc wm13 om : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w) {basePtr sPtr locPtr nI nE nIn : ℕ} (hBase200 : 200 ≤ basePtr)
    (hs200 : 200 ≤ sPtr) (h200L : 200 ≤ locPtr) (hHdrW : basePtr + s1OffNE < 2 ^ w)
    (hHdrL : basePtr + s1OffNE < locPtr) (hsW : sPtr + nE < 2 ^ w) (hnE_w : nE < 2 ^ w)
    (hLocW : locPtr + s1LocSize < 2 ^ w)
    (hsDisj : sPtr + nE ≤ locPtr ∨ locPtr + s1LocSize + 2 * nI + 2 * nE ≤ sPtr)
    (valSepFn : Fin nE → ℕ) (hwm13_lt : ∀ x, wm13 x < 2 ^ w)
    (hSc : wm13 dvScore0 = locPtr) (hAcc : wm13 dvAcc1 = nIn)
    (hTbl : wm13 dvTblPtr = basePtr) (hSP : wm13 dvS1SPtr = sPtr)
    (hNE : wm13 (basePtr + s1OffNE) = nE)
    (hs : ∀ e : Fin nE, wm13 (sPtr + e.val) = valSepFn e)
    {rem13 : ℕ} (hrem13 : 700 + nE * 600 ≤ rem13) :
    ∃ wm18 rem18,
      evalMemStmt w R A u Dc
        ((hAssign dvS1NIn (eV dvAcc1)).seq
          ((hStoreLoc s1LocNIn (eV dvAcc1)).seq
            ((hAssign dvTmp1 (eC 0)).seq
              ((hForRange dvE dvEBnd (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))
                (mSeqList
                  [ hAssign dvTmp2 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
                    hIfZero (eUlt (eV dvTmp1) (eV dvTmp2)) .nop
                      (hAssign dvTmp1 (eV dvTmp2)) ])).seq
                (hStoreLoc s1LocPayMax (eV dvTmp1))))))
        wm13 om rem13 = some (wm18, om, rem18) ∧
      rem13 - (700 + nE * 600) ≤ rem18 ∧
      wm18 dvScore0 = locPtr ∧ wm18 dvS1NIn = nIn ∧
      wm18 (locPtr + s1LocNIn) = nIn ∧ wm18 (locPtr + s1LocPayMax) = Finset.univ.sup valSepFn ∧
      (∀ x, 32 ≤ x → x ∉ [dvS1NIn, dvTmp1, dvTmp2, dvE, dvEBnd] →
        x ≠ locPtr + s1LocNIn → x ≠ locPtr + s1LocPayMax → wm18 x = wm13 x) := by
  obtain ⟨wm14, rem14, hev14, hrem14, hv14, hfr14⟩ :=
    evalMemStmt_hAssign (om := om) (rem := rem13) (dst := dvS1NIn) (e := eV dvAcc1)
      (by omega) (by decide) (dv200 h200) hwm13_lt trivial (emit_eV hAcc)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem14
  have hwm14_lt := (evalMemStmt_props w R A u Dc (by omega) rem13 _ wm13 om wm14 om rem14
    hev14 hwm13_lt).2
  have hm14_sc : wm14 dvScore0 = locPtr := (hfr14 dvScore0 (by decide) (by decide)).trans hSc
  obtain ⟨wm15, rem15, hev15, hrem15, hv15, hfr15⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem14) (off := s1LocNIn) (valE := eV dvAcc1)
      (by omega) h200 (dvLt h200) (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by decide)
      (dv200 h200) hwm14_lt hm14_sc trivial
      (emit_eV ((hfr14 dvAcc1 (by decide) (by decide)).trans hAcc))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem15
  have hwm15_lt := (evalMemStmt_props w R A u Dc (by omega) rem14 _ wm14 om wm15 om rem15
    hev15 hwm14_lt).2
  obtain ⟨wm16, rem16, hev16, hrem16, hv16, hfr16⟩ :=
    evalMemStmt_hAssign (om := om) (rem := rem15) (dst := dvTmp1) (e := eC 0)
      (by omega) (by decide) trivial hwm15_lt trivial (emit_eC (Nat.two_pow_pos w))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem16
  have hwm16_lt := (evalMemStmt_props w R A u Dc (by omega) rem15 _ wm15 om wm16 om rem16
    hev16 hwm15_lt).2
  have hk16 : ∀ x, 32 ≤ x → x ≠ dvS1NIn → x ≠ dvTmp1 → x ≠ locPtr + s1LocNIn → wm16 x = wm13 x :=
    fun x hx h1 h2 h3 => (hfr16 x hx h2).trans ((hfr15 x hx h3).trans (hfr14 x hx h1))
  obtain ⟨wm17, rem17, hev17, hrem17, hpm17, hoth17⟩ :=
    core_payMax_loop hw h200 hBase200 hs200 hHdrW hsW hnE_w valSepFn hwm16_lt
      ((hk16 dvTblPtr (by decide) (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)).trans
        hTbl)
      ((hk16 dvS1SPtr (by decide) (by decide) (by decide) (by dsimp only [dvS1SPtr]; omega)).trans
        hSP)
      ((hk16 _ (by omega) (by dsimp only [dvS1NIn]; omega) (by dsimp only [dvTmp1]; omega)
        (by omega)).trans hNE)
      hv16
      (fun e => (hk16 _ (by omega) (by dsimp only [dvS1NIn]; omega)
        (by dsimp only [dvTmp1]; omega)
        (hsDisj.elim (fun h => by have := e.isLt; omega)
          (fun h => by dsimp only [s1LocNIn, s1LocSize]; omega))).trans (hs e))
      (om := om) (rem16 := rem16) (by omega)
  have hwm17_lt := (evalMemStmt_props w R A u Dc (by omega) rem16 _ wm16 om wm17 om rem17
    hev17 hwm16_lt).2
  have hm17_sc : wm17 dvScore0 = locPtr :=
    (hoth17 dvScore0 (by decide) (by decide)).trans
      ((hk16 dvScore0 (by decide) (by decide) (by decide) (by dsimp only [dvScore0]; omega)).trans
        hSc)
  obtain ⟨wm18, rem18, hev18, hrem18, hv18, hfr18⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem17) (off := s1LocPayMax) (valE := eV dvTmp1)
      (by omega) h200 (dvLt h200) (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by decide)
      (dv200 h200) hwm17_lt hm17_sc trivial (emit_eV hpm17)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem18
  have hk18 : ∀ x, 32 ≤ x → x ∉ [dvS1NIn, dvTmp1, dvTmp2, dvE, dvEBnd] →
      x ≠ locPtr + s1LocNIn → x ≠ locPtr + s1LocPayMax → wm18 x = wm13 x := fun x hx hn h1 h2 =>
    (hfr18 x hx h2).trans ((hoth17 x hx (fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact hn (by decide))).trans
        (hk16 x hx (fun h => hn (by simp [h])) (fun h => hn (by simp [h])) h1))
  refine ⟨wm18, rem18,
    hMemStmt_seq_eq (by omega) hwm13_lt hev14 (hMemStmt_seq_eq (by omega) hwm14_lt hev15
      (hMemStmt_seq_eq (by omega) hwm15_lt hev16 (hMemStmt_seq_eq (by omega) hwm16_lt hev17
        hev18))),
    sub_le_of_le (sub_le_chain (sub_le_chain (sub_le_chain (sub_le_chain hrem14 hrem15)
      hrem16) hrem17) hrem18) (core_s14_18_cost_le nE),
    (hfr18 dvScore0 (by decide) (by dsimp only [dvScore0]; omega)).trans hm17_sc,
    (hfr18 dvS1NIn (by decide) (by dsimp only [dvS1NIn]; omega)).trans
      ((hoth17 dvS1NIn (by decide) (by decide)).trans
        ((hfr16 dvS1NIn (by decide) (by decide)).trans
          ((hfr15 dvS1NIn (by decide) (by dsimp only [dvS1NIn]; omega)).trans hv14))),
    (hfr18 _ (by omega) (neAddOfNe (by decide))).trans
      ((hoth17 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans
        ((hfr16 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hv15)),
    hv18, hk18⟩

private lemma core_tail_info {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {libOff basePtr : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm)
    (v : Fin (Fintype.card N.V)) :
    let vv := (Fintype.equivFin N.V).symm v
    let vhP := wm (basePtr + s1OffVertHdrPtr) + 10 * v.val
    let epRef := S1Inst.refEnd N vv
    basePtr ≤ wm (basePtr + s1OffRefEndPtr) ∧
    wm (basePtr + s1OffRefEndPtr) + 2 * Fintype.card N.V ≤
      basePtr + (s1StaticWords S E libOff basePtr).length ∧
    wm (wm (basePtr + s1OffRefEndPtr) + 2 * v.val) = (eIdx N epRef.1 : ℕ) ∧
    wm (wm (basePtr + s1OffRefEndPtr) + 2 * v.val + 1) = epRef.2.toNat ∧
    wm (vhP + 8) = wm (vhP + 0) + wm (vhP + 1) + wm (vhP + 3) + wm (vhP + 5) + wm (vhP + 7) ∧
    wm (vhP + 9) = ((Finset.univ : Finset (N.E × Bool)).toList.filter fun ep =>
      if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv).length := by
  intro vv vhP epRef
  have hEx := s1MemOK_extra hS1
  have hV := s1MemOK_vert hS1 v
  exact ⟨hEx.2.2.2.2.2.2.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v).1,
    (hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v).2,
    by have := hV.1; have := hV.2.1; have := hV.2.2.1; have := hV.2.2.2.1
       have := hV.2.2.2.2.2.1; have := hV.2.2.2.2.2.2.1; have := hV.2.2.2.2.2.2.2.1
       have := hV.2.2.2.2.2.2.2.2.1; dsimp only [vhP, vv]; rw [add_zero]; omega,
    hV.2.2.2.2.1⟩

private lemma core_join_all {w R A u : ℕ} {Dc wm wm13 wm18 wm21 om : ℕ → ℕ}
    {rem rem13 rem18 rem21 : ℕ} (hw : 4 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (hwm13 : ∀ x, wm13 x < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc (mSeqList (hS1CompOffsetsCore_h9 ++ hS1CompOffsetsCore_s4))
      wm om rem = some (wm13, om, rem13))
    (h2 : evalMemStmt w R A u Dc (mSeqList (hS1CompOffsetsCore_t8.take 5))
      wm13 om rem13 = some (wm18, om, rem18))
    (h3 : evalMemStmt w R A u Dc (mSeqList (hS1CompOffsetsCore_t8.drop 5))
      wm18 om rem18 = some (wm21, om, rem21)) :
    evalMemStmt w R A u Dc hS1CompOffsetsCore wm om rem = some (wm21, om, rem21) := by
  have h23 : evalMemStmt w R A u Dc (mSeqList hS1CompOffsetsCore_t8) wm13 om rem13 =
      some (wm21, om, rem21) :=
    evalMemStmt_mSeqList_append (by omega)
      (hS1CompOffsetsCore_t8.take 5) (hS1CompOffsetsCore_t8.drop 5)
      (by simp [hS1CompOffsetsCore_t8, hS1CompOffsetsCore_t12])
      (by simp [hS1CompOffsetsCore_t8, hS1CompOffsetsCore_t12])
      wm13 om wm18 om wm21 om rem13 rem18 rem21 hwm13 h2 h3
  exact core_join_eval hw hwm h1 h23

private lemma rem_after_step {r r' c d : ℕ} (h1 : c + d ≤ r) (h2 : r - c ≤ r') : d ≤ r' := by
  omega

private lemma rem_after_step2 {r r' c d e t : ℕ} (h1 : (c + d) + e ≤ t) (ht : t ≤ r)
    (h2 : r - c ≤ r') : d + e ≤ r' := by omega

private lemma core_run_14_21 {w R A u : ℕ} {Dc wm wm13 om : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w) {basePtr staticLen sPtr locPtr nI nE nIn refBase vVal epIdx : ℕ}
    (epSide : Bool) (hBase200 : 200 ≤ basePtr) (hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + staticLen ≤ locPtr) (hHdrLe : s1HdrSize ≤ staticLen)
    (hsW : sPtr + nE < 2 ^ w) (hnE_w : nE < 2 ^ w)
    (hLocW : locPtr + s1LocSize + 2 * nI + 2 * nE < 2 ^ w)
    (hsDisj : sPtr + nE ≤ locPtr ∨ locPtr + s1LocSize + 2 * nI + 2 * nE ≤ sPtr)
    (hRefGE : basePtr ≤ refBase) (hRefBnd : refBase + 2 * vVal + 2 ≤ basePtr + staticLen)
    (hv_w : vVal < 2 ^ (w - 1)) (hep_lt : epIdx < nE)
    (valSepFn fSS fSD : Fin nE → ℕ) (hwm13_lt : ∀ x, wm13 x < 2 ^ w)
    (hTbl : wm dvTblPtr = basePtr) (hSP : wm dvS1SPtr = sPtr) (hVt : wm dvS1Vert = vVal)
    (hNE : wm (basePtr + s1OffNE) = nE) (hRefP : wm (basePtr + s1OffRefEndPtr) = refBase)
    (hs : ∀ e : Fin nE, wm (sPtr + e.val) = valSepFn e)
    (hR0 : wm (refBase + 2 * vVal) = epIdx) (hR1 : wm (refBase + 2 * vVal + 1) = epSide.toNat)
    (hm13_sc : wm13 dvScore0 = locPtr) (hnIn_eq : wm13 dvAcc1 = nIn)
    (hm13_l3 : wm13 (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * nI)
    (hm13_l4 : wm13 (locPtr + s1LocSupDstOffPtr) = locPtr + s1LocSize + 2 * nI + nE)
    (hv12_arr : ∀ e : Fin nE, wm13 (locPtr + s1LocSize + 2 * nI + e.val) = fSS e)
    (hv13_arr : ∀ e : Fin nE, wm13 (locPtr + s1LocSize + 2 * nI + nE + e.val) = fSD e)
    (hkeep13 : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvAcc1, dvI, dvIBnd, dvTmp1, dvTmp2,
      dvTmp3, dvTmp4, dvTmp5] → (x < locPtr ∨ locPtr + s1LocSize + 2 * nI + 2 * nE ≤ x) →
      wm13 x = wm x)
    {rem13 : ℕ} (hrem13 : (700 + nE * 600) + (100 * w + 1500) ≤ rem13) :
    let arrEnd := locPtr + s1LocSize + 2 * nI + 2 * nE
    ∃ (wm18 wm21 : ℕ → ℕ) (rem18 rem21 : ℕ),
      evalMemStmt w R A u Dc (mSeqList (hS1CompOffsetsCore_t8.take 5))
        wm13 om rem13 = some (wm18, om, rem18) ∧
      evalMemStmt w R A u Dc (mSeqList (hS1CompOffsetsCore_t8.drop 5))
        wm18 om rem18 = some (wm21, om, rem21) ∧
      rem13 - (700 + nE * 600) ≤ rem18 ∧ rem18 - (100 * w + 1500) ≤ rem21 ∧
      wm18 dvScore0 = locPtr ∧ wm18 dvS1NIn = nIn ∧ wm18 (locPtr + s1LocNIn) = nIn ∧
      wm18 (locPtr + s1LocPayMax) = Finset.univ.sup valSepFn ∧
      (∀ x, 32 ≤ x → x ∉ [dvS1NIn, dvTmp1, dvTmp2, dvE, dvEBnd] →
        x ≠ locPtr + s1LocNIn → x ≠ locPtr + s1LocPayMax → wm18 x = wm13 x) ∧
      (∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvS1NIn, dvAcc1, dvI, dvIBnd, dvE, dvEBnd,
        dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] → (x < locPtr ∨ arrEnd ≤ x) → wm18 x = wm x) ∧
      wm21 (locPtr + s1LocRefOff) = (if epSide then fSD ⟨epIdx, hep_lt⟩ else fSS ⟨epIdx, hep_lt⟩) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → x ≠ dvTmp2 → x ≠ locPtr + s1LocRefOff → wm21 x = wm18 x) := by
  intro arrEnd
  have h200L : 200 ≤ locPtr := by omega
  have hLocS_w : locPtr + s1LocSize < 2 ^ w := by omega
  have hhdr13 : ∀ off, off < s1HdrSize → wm13 (basePtr + off) = wm (basePtr + off) :=
    fun off ho => hkeep13 _ (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by omega))
  obtain ⟨wm18, rem18, hev14_18, hrem14_18, hm18_sc, hm18_nIn, hm18_lnI, hm18_pm, hfr14_18⟩ :=
    core_s14_18 hw h200 hBase200 hs200 h200L
      (by dsimp only [s1OffNE, s1HdrSize] at hHdrLe ⊢; omega)
      (by dsimp only [s1OffNE, s1HdrSize] at hHdrLe ⊢; omega) hsW hnE_w hLocS_w hsDisj
      valSepFn hwm13_lt hm13_sc hnIn_eq
      ((hkeep13 dvTblPtr (by decide) (by decide) (Or.inl (by dsimp only [dvTblPtr]; omega))).trans
        hTbl)
      ((hkeep13 dvS1SPtr (by decide) (by decide) (Or.inl (by dsimp only [dvS1SPtr]; omega))).trans
        hSP)
      ((hhdr13 s1OffNE (by decide)).trans hNE)
      (fun e => (hkeep13 _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (hsDisj.imp (fun h => by have := e.isLt; omega) (fun h => by omega))).trans (hs e))
      (om := om) (rem13 := rem13) (by omega)
  have hwm18_lt :=
    (evalMemStmt_props w R A u Dc (by omega) rem13 _ wm13 om wm18 om rem18 hev14_18 hwm13_lt).2
  have hk18_out : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvS1NIn, dvAcc1, dvI, dvIBnd, dvE,
      dvEBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] → (x < locPtr ∨ arrEnd ≤ x) →
      wm18 x = wm x := fun x hx hn hd =>
    (hfr14_18 x hx (fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> exact hn (by decide))
      (hd.elim (fun h => by omega)
        (fun h => by dsimp only [s1LocNIn, s1LocSize, arrEnd] at h ⊢; omega))
      (hd.elim (fun h => by omega)
        (fun h => by dsimp only [s1LocPayMax, s1LocSize, arrEnd] at h ⊢; omega))).trans
      (hkeep13 x hx (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact hn (by decide)) hd)
  have hstatic18 : ∀ x, basePtr ≤ x → x < basePtr + staticLen → wm18 x = wm x := fun x h1 h2 =>
    hk18_out x (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega))
  have hk18_13 : ∀ x, locPtr ≤ x → x < arrEnd → x ≠ locPtr + s1LocNIn →
      x ≠ locPtr + s1LocPayMax → wm18 x = wm13 x := fun x h1 _ hnn hnp =>
    hfr14_18 x (by omega) (not_mem_of_200 (by decide) (by omega)) hnn hnp
  let pSS := locPtr + s1LocSize + 2 * nI; let pSD := locPtr + s1LocSize + 2 * nI + nE
  obtain ⟨wm21, rem21, hev19_21, hrem19_21, hv21, hfr21⟩ :=
    core_refEnd_steps (pSS := pSS) (pSD := pSD) (refBase := refBase)
      (vVal := vVal) (epIdx := epIdx) hw h200 epSide hBase200 h200L hRefGE
      (by dsimp only [s1OffRefEndPtr, s1HdrSize] at hHdrLe ⊢; omega) (by omega) hv_w hLocS_w
      (by dsimp only [pSS]; omega) (by dsimp only [pSD]; omega)
      (by dsimp only [pSS]; omega) (by dsimp only [pSD]; omega) hwm18_lt
      ((hk18_out dvTblPtr (by decide) (by decide)
        (Or.inl (by dsimp only [dvTblPtr]; omega))).trans hTbl)
      ((hstatic18 _ (by omega) (by dsimp only [s1OffRefEndPtr, s1HdrSize] at hHdrLe ⊢; omega)).trans
        hRefP)
      ((hk18_out dvS1Vert (by decide) (by decide)
        (Or.inl (by dsimp only [dvS1Vert]; omega))).trans hVt)
      hm18_sc ((hstatic18 _ (by omega) (by omega)).trans hR0)
      ((hstatic18 _ (by omega) (by omega)).trans hR1)
      ((hk18_13 _ (by omega) (by dsimp only [s1LocSupSrcOffPtr, s1LocSize, arrEnd]; omega)
        (neAddOfNe (by decide)) (neAddOfNe (by decide))).trans hm13_l3)
      ((hk18_13 _ (by omega) (by dsimp only [s1LocSupDstOffPtr, s1LocSize, arrEnd]; omega)
        (neAddOfNe (by decide)) (neAddOfNe (by decide))).trans hm13_l4)
      ((hk18_13 _ (by dsimp only [pSS]; omega) (by dsimp only [pSS, arrEnd]; omega)
        (by dsimp only [pSS, s1LocSize, s1LocNIn]; omega)
        (by dsimp only [pSS, s1LocSize, s1LocPayMax]; omega)).trans (hv12_arr ⟨epIdx, hep_lt⟩))
      ((hk18_13 _ (by dsimp only [pSD]; omega) (by dsimp only [pSD, arrEnd]; omega)
        (by dsimp only [pSD, s1LocSize, s1LocNIn]; omega)
        (by dsimp only [pSD, s1LocSize, s1LocPayMax]; omega)).trans (hv13_arr ⟨epIdx, hep_lt⟩))
      (om := om) (rem18 := rem18) (rem_after_step hrem13 hrem14_18)
  exact ⟨wm18, wm21, rem18, rem21, hev14_18, hev19_21, hrem14_18, hrem19_21,
    hm18_sc, hm18_nIn, hm18_lnI, hm18_pm, hfr14_18, hk18_out, hv21, hfr21⟩

private lemma core_mk_res {wm wm13 wm18 wm21 : ℕ → ℕ}
    {locPtr nI nE nIn payMax refVal vhP agrLen : ℕ} (h200L : 200 ≤ locPtr)
    (fDS fDD : Fin nI → ℕ) (fSS fSD : Fin nE → ℕ)
    (hm13_hp : wm13 dvHeap = locPtr + s1LocSize + 2 * nI + 2 * nE)
    (hm13_l1 : wm13 (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize)
    (hm13_l2 : wm13 (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + nI)
    (hm13_l3 : wm13 (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * nI)
    (hm13_l4 : wm13 (locPtr + s1LocSupDstOffPtr) = locPtr + s1LocSize + 2 * nI + nE)
    (hvh13 : ∀ j < 10, wm13 (locPtr + s1LocDSrcPtr + j) = wm (vhP + j))
    (hv10_arr : ∀ i : Fin nI, wm13 (locPtr + s1LocSize + i.val) = fDS i)
    (hv11_arr : ∀ i : Fin nI, wm13 (locPtr + s1LocSize + nI + i.val) = fDD i)
    (hv12_arr : ∀ e : Fin nE, wm13 (locPtr + s1LocSize + 2 * nI + e.val) = fSS e)
    (hv13_arr : ∀ e : Fin nE, wm13 (locPtr + s1LocSize + 2 * nI + nE + e.val) = fSD e)
    (hm18_sc : wm18 dvScore0 = locPtr) (hm18_nIn : wm18 dvS1NIn = nIn)
    (hm18_lnI : wm18 (locPtr + s1LocNIn) = nIn)
    (hm18_pm : wm18 (locPtr + s1LocPayMax) = payMax)
    (hfr14_18 : ∀ x, 32 ≤ x → x ∉ [dvS1NIn, dvTmp1, dvTmp2, dvE, dvEBnd] →
      x ≠ locPtr + s1LocNIn → x ≠ locPtr + s1LocPayMax → wm18 x = wm13 x)
    (hk18_out : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvS1NIn, dvAcc1, dvI, dvIBnd, dvE, dvEBnd,
      dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] →
      (x < locPtr ∨ locPtr + s1LocSize + 2 * nI + 2 * nE ≤ x) → wm18 x = wm x)
    (hv21 : wm21 (locPtr + s1LocRefOff) = refVal)
    (hfr21 : ∀ x, 32 ≤ x → x ≠ dvTmp1 → x ≠ dvTmp2 → x ≠ locPtr + s1LocRefOff → wm21 x = wm18 x)
    (hagr_sum : wm (vhP + 8) =
      wm (vhP + 0) + wm (vhP + 1) + wm (vhP + 3) + wm (vhP + 5) + wm (vhP + 7))
    (hagr_len : wm (vhP + 9) = agrLen) :
    let arrEnd := locPtr + s1LocSize + 2 * nI + 2 * nE
    wm21 dvScore0 = locPtr ∧ wm21 dvHeap = arrEnd ∧ wm21 dvS1NIn = nIn ∧
    wm21 (locPtr + s1LocNIn) = nIn ∧ wm21 (locPtr + s1LocPayMax) = payMax ∧
    wm21 (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
    wm21 (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + nI ∧
    wm21 (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * nI ∧
    wm21 (locPtr + s1LocSupDstOffPtr) = locPtr + s1LocSize + 2 * nI + nE ∧
    wm21 (locPtr + s1LocRefOff) = refVal ∧
    wm21 (locPtr + s1LocAgrPtr) =
      wm21 (locPtr + s1LocDSrcPtr) + wm21 (locPtr + s1LocDSrcLen) +
        wm21 (locPtr + s1LocDDstLen) + wm21 (locPtr + s1LocSSrcLen) +
        wm21 (locPtr + s1LocSDstLen) ∧
    wm21 (locPtr + s1LocAgrPtr) = wm (vhP + 8) ∧ wm21 (locPtr + s1LocAgrLen) = agrLen ∧
    (∀ i : Fin nI, wm21 (locPtr + s1LocSize + i.val) = fDS i) ∧
    (∀ i : Fin nI, wm21 (locPtr + s1LocSize + nI + i.val) = fDD i) ∧
    (∀ e : Fin nE, wm21 (locPtr + s1LocSize + 2 * nI + e.val) = fSS e) ∧
    (∀ e : Fin nE, wm21 (locPtr + s1LocSize + 2 * nI + nE + e.val) = fSD e) ∧
    (∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvS1NIn, dvAcc1, dvI, dvIBnd, dvE, dvEBnd,
      dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] → (x < locPtr ∨ arrEnd ≤ x) → wm21 x = wm x) := by
  intro arrEnd
  have hk21_13 : ∀ x, locPtr ≤ x → x ≠ locPtr + s1LocNIn → x ≠ locPtr + s1LocPayMax →
      x ≠ locPtr + s1LocRefOff → wm21 x = wm13 x := fun x h1 hnn hnp hnr =>
    (hfr21 x (by omega) (by dsimp only [dvTmp1]; omega) (by dsimp only [dvTmp2]; omega) hnr).trans
      (hfr14_18 x (by omega) (not_mem_of_200 (by decide) (by omega)) hnn hnp)
  have hm21_vh : ∀ j < 10, wm21 (locPtr + s1LocDSrcPtr + j) = wm (vhP + j) := fun j hj =>
    (hk21_13 _ (by omega) (by dsimp only [s1LocDSrcPtr, s1LocNIn]; omega)
      (by dsimp only [s1LocDSrcPtr, s1LocPayMax]; omega)
      (by dsimp only [s1LocDSrcPtr, s1LocRefOff]; omega)).trans (hvh13 j hj)
  refine ⟨
    (hfr21 dvScore0 (by decide) (by decide) (by decide) (by dsimp only [dvScore0]; omega)).trans
      hm18_sc,
    (hfr21 dvHeap (by decide) (by decide) (by decide) (by dsimp only [dvHeap]; omega)).trans
      ((hfr14_18 dvHeap (by decide) (by decide) (by dsimp only [dvHeap]; omega)
        (by dsimp only [dvHeap]; omega)).trans hm13_hp),
    (hfr21 dvS1NIn (by decide) (by decide) (by decide) (by dsimp only [dvS1NIn]; omega)).trans
      hm18_nIn,
    (hfr21 _ (by omega) (by dsimp only [dvTmp1]; omega) (by dsimp only [dvTmp2]; omega)
      (neAddOfNe (by decide))).trans hm18_lnI,
    (hfr21 _ (by omega) (by dsimp only [dvTmp1]; omega) (by dsimp only [dvTmp2]; omega)
      (neAddOfNe (by decide))).trans hm18_pm,
    (hk21_13 _ (by omega) (neAddOfNe (by decide)) (neAddOfNe (by decide))
      (neAddOfNe (by decide))).trans hm13_l1,
    (hk21_13 _ (by omega) (neAddOfNe (by decide)) (neAddOfNe (by decide))
      (neAddOfNe (by decide))).trans hm13_l2,
    (hk21_13 _ (by omega) (neAddOfNe (by decide)) (neAddOfNe (by decide))
      (neAddOfNe (by decide))).trans hm13_l3,
    (hk21_13 _ (by omega) (neAddOfNe (by decide)) (neAddOfNe (by decide))
      (neAddOfNe (by decide))).trans hm13_l4,
    hv21,
    by change wm21 (locPtr + s1LocDSrcPtr + 8) = wm21 (locPtr + s1LocDSrcPtr + 0) +
         wm21 (locPtr + s1LocDSrcPtr + 1) + wm21 (locPtr + s1LocDSrcPtr + 3) +
         wm21 (locPtr + s1LocDSrcPtr + 5) + wm21 (locPtr + s1LocDSrcPtr + 7)
       rw [hm21_vh 8 (by decide), hm21_vh 0 (by decide), hm21_vh 1 (by decide),
         hm21_vh 3 (by decide), hm21_vh 5 (by decide), hm21_vh 7 (by decide)]
       exact hagr_sum,
    hm21_vh 8 (by decide),
    (hm21_vh 9 (by decide)).trans hagr_len,
    fun i => (hk21_13 _ (by omega) (by dsimp only [s1LocSize, s1LocNIn]; omega)
      (by dsimp only [s1LocSize, s1LocPayMax]; omega)
      (by dsimp only [s1LocSize, s1LocRefOff]; omega)).trans (hv10_arr i),
    fun i => (hk21_13 _ (by omega) (by dsimp only [s1LocSize, s1LocNIn]; omega)
      (by dsimp only [s1LocSize, s1LocPayMax]; omega)
      (by dsimp only [s1LocSize, s1LocRefOff]; omega)).trans (hv11_arr i),
    fun e => (hk21_13 _ (by omega) (by dsimp only [s1LocSize, s1LocNIn]; omega)
      (by dsimp only [s1LocSize, s1LocPayMax]; omega)
      (by dsimp only [s1LocSize, s1LocRefOff]; omega)).trans (hv12_arr e),
    fun e => (hk21_13 _ (by omega) (by dsimp only [s1LocSize, s1LocNIn]; omega)
      (by dsimp only [s1LocSize, s1LocPayMax]; omega)
      (by dsimp only [s1LocSize, s1LocRefOff]; omega)).trans (hv13_arr e),
    fun x hx hn hd => (hfr21 x hx (fun h => hn (by simp [h])) (fun h => hn (by simp [h]))
      (hd.elim (fun h => by omega)
        (fun h => by dsimp only [s1LocRefOff, s1LocSize, arrEnd] at h ⊢; omega))).trans
      (hk18_out x hx hn hd)⟩

lemma evalMemStmt_hS1CompOffsetsCore {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr aPtr sPtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr) (hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (haDisj : aPtr + Fintype.card N.I ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ aPtr)
    (hsDisj : sPtr + Fintype.card N.E ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ sPtr)
    (haW : aPtr + Fintype.card N.I < 2 ^ w) (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hHp : wm dvHeap = locPtr) (hAP : wm dvS1APtr = aPtr) (hSP : wm dvS1SPtr = sPtr)
    (valS : ℕ) (hVS : wm dvS1ValS = valS) (v : Fin (Fintype.card N.V))
    (hVt : wm dvS1Vert = v.val) (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    {rem : ℕ} (hrem : s1CompOffsetsCoreCost (Fintype.card N.I) (Fintype.card N.E) w ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1CompOffsetsCore wm om rem = some (wm', om, rem') ∧
      rem - s1CompOffsetsCoreCost (Fintype.card N.I) (Fintype.card N.E) w ≤ rem' ∧
      wm' dvScore0 = locPtr ∧ wm' dvHeap = arrEnd ∧ wm' dvS1NIn = I.nIn ∧
      wm' (locPtr + s1LocNIn) = I.nIn ∧ wm' (locPtr + s1LocPayMax) = I.payMax ∧
      wm' (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
      wm' (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I ∧
      wm' (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I ∧
      wm' (locPtr + s1LocSupDstOffPtr) =
        locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ∧
      wm' (locPtr + s1LocRefOff) = supEndOff N I.v I.a I.ι (S1Inst.refEnd N I.v) ∧
      wm' (locPtr + s1LocAgrPtr) =
        wm' (locPtr + s1LocDSrcPtr) + wm' (locPtr + s1LocDSrcLen) +
          wm' (locPtr + s1LocDDstLen) + wm' (locPtr + s1LocSSrcLen) + wm' (locPtr + s1LocSDstLen) ∧
      wm' (locPtr + s1LocAgrPtr) =
        wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) ∧
      wm' (locPtr + s1LocAgrLen) =
        ((Finset.univ : Finset (N.E × Bool)).toList.filter fun ep =>
          if ep.2 then N.supDst ep.1 = I.v else N.supSrc ep.1 = I.v).length ∧
      (∀ i : Fin (Fintype.card N.I),
        wm' (locPtr + s1LocSize + i.val) = demSrcOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ i : Fin (Fintype.card N.I),
        wm' (locPtr + s1LocSize + Fintype.card N.I + i.val) =
          demDstOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm' (locPtr + s1LocSize + 2 * Fintype.card N.I + e.val) =
          supSrcOff N I.v I.a I.ι ((eIdx N).symm e)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm' (locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E + e.val) =
          supDstOff N I.v I.a I.ι ((eIdx N).symm e)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvS1NIn, dvAcc1, dvI, dvIBnd, dvE, dvEBnd,
        dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] →
        (x < locPtr ∨ arrEnd ≤ x) → wm' x = wm x) := by
  intro I _
  let vv := (Fintype.equivFin N.V).symm v; let epRef := S1Inst.refEnd N vv
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHdrLe : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hnE_w : Fintype.card N.E < 2 ^ w :=
    lt_of_lt_of_le (show Fintype.card N.E < 2 ^ (w - 1) by have := hEO.small_lt; omega)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hv_w : v.val < 2 ^ (w - 1) := lt_of_lt_of_le v.isLt (by have := hEO.small_lt; omega)
  have hTotLe := core_tot_cost_le' w (Fintype.card N.I) (Fintype.card N.E)
  obtain ⟨href_ge, href_bnd, hr0, hr1, hagr_sum, hagr_len⟩ := core_tail_info S E hS1 v
  obtain ⟨wm13, rem13, hev1_13, hrem13, hm13_sc, hm13_hp, hnIn_eq, hm13_l1, hm13_l2, hm13_l3,
      hm13_l4, hvh13, hv10_arr, hv11_arr, hv12_arr, hv13_arr, hkeep13⟩ :=
    hS1CompOffsetsCore_h13 S E hw hBase200 ha200 hs200 hLoc200 haDisj hsDisj haW hsW hLocW hEO
      (om := om) (rem := rem) hwm hS1 hTbl hHp hAP hSP valS hVS v hVt a haLe ha valSep hs hAdm
      hwc (by omega)
  have hwm13_lt :=
    (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm13 om rem13 hev1_13 hwm).2
  have hv2_le : 2 * v.val + 2 ≤ 2 * Fintype.card N.V := by have := v.isLt; omega
  obtain ⟨wm18, wm21, rem18, rem21, hev14_18, hev19_21, hrem14_18, hrem19_21,
      hm18_sc, hm18_nIn, hm18_lnI, hm18_pm, hfr14_18, hk18_out, hv21, hfr21⟩ :=
    core_run_14_21 hw h200 epRef.2 hBase200 hs200 hLoc200 hHdrLe hsW hnE_w hLocW hsDisj
      href_ge (by omega) hv_w (eIdx N epRef.1).isLt (fun e => valSep ((eIdx N).symm e))
      (fun e => supSrcOff N I.v I.a I.ι ((eIdx N).symm e))
      (fun e => supDstOff N I.v I.a I.ι ((eIdx N).symm e))
      hwm13_lt hTbl hSP hVt hS1.hdr_nE rfl hs hr0 hr1 hm13_sc hnIn_eq hm13_l3 hm13_l4
      hv12_arr hv13_arr hkeep13 (om := om) (rem13 := rem13) (rem_after_step2 hTotLe hrem hrem13)
  have hpm_eq : Finset.univ.sup (fun e : Fin (Fintype.card N.E) => valSep ((eIdx N).symm e)) =
      I.payMax :=
    le_antisymm (Finset.sup_le fun e _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.sup_le fun x _ => by
        simpa using Finset.le_sup
          (f := fun e : Fin (Fintype.card N.E) => valSep ((eIdx N).symm e))
          (Finset.mem_univ (eIdx N x)))
  have href_eq : (if epRef.2 then supDstOff N I.v I.a I.ι ((eIdx N).symm (eIdx N epRef.1))
      else supSrcOff N I.v I.a I.ι ((eIdx N).symm (eIdx N epRef.1))) =
      supEndOff N I.v I.a I.ι epRef := by
    dsimp only [supEndOff]; simp only [Equiv.symm_apply_apply]
  exact ⟨wm21, rem21, core_join_all hw hwm hwm13_lt hev1_13 hev14_18 hev19_21,
    sub_le_of_le (sub_le_chain (sub_le_chain hrem13 hrem14_18) hrem19_21) hTotLe,
    core_mk_res (by omega) _ _ _ _ hm13_hp hm13_l1 hm13_l2 hm13_l3 hm13_l4 hvh13
      hv10_arr hv11_arr hv12_arr hv13_arr hm18_sc hm18_nIn hm18_lnI (hm18_pm.trans hpm_eq)
      hfr14_18 hk18_out (hv21.trans href_eq) hfr21 hagr_sum hagr_len⟩

/-- Exact maximum op count emitted by `hS1EmitProg`. -/
def s1MaxOps (N : WireNetworkSpec) {H' : ℝ} {T : RatS1Template N H'}
    (P : SymS1Params T) : ℕ :=
  23 + Fintype.card N.E + 2 * Fintype.card N.E + 2 * (2 * Fintype.card N.I) + P.W.sm +
    (2 * Fintype.card N.E) * (P.W.Sm + 11)
private def hS1CompLayout_h9 : List MemStmt :=
  let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
  let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
  let nE_E := tbl s1OffNE; let smE := tbl s1OffSm
  let bjE := tbl s1OffBj; let bsE := tbl s1OffBs; let bSE := tbl s1OffBS
  let CSE := tbl s1OffCS; let recSzE := tbl s1OffRecSize
  [ hStoreLoc s1LocRecSize recSzE,
    hStoreLoc s1LocRSS (eAdd bjE bsE),
    hStoreLoc s1LocRInc (eAdd (loc s1LocRSS) (eMul nE_E bSE)),
    hStoreLoc s1LocCOff (eAdd (loc s1LocNIn) (eMul (eV dvS1Depth) recSzE)),
    hStoreLoc s1LocSelS (eAdd (eV dvS1ValS) (eAdd smE (eC 1))),
    hStoreLoc s1LocSelCs (eAdd bsE (eC 3)),
    hStoreLoc s1LocSelSize
      (eMul (eAdd (eMul (eAdd (eV dvS1Depth) (eC 1)) (loc s1LocSelS)) smE) (loc s1LocSelCs)),
    hStoreLoc s1LocSOff
      (eAdd (loc s1LocCOff) (eMul (eV dvS1Depth) (eMul (eV dvS1Wc) (eAdd CSE (eC 2))))),
    hStoreLoc s1LocPOff (eAdd (loc s1LocSOff) (loc s1LocSelSize)) ]

private def hS1CompLayout_t12 : List MemStmt :=
  let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
  let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
  let nI_E := tbl s1OffNI; let nE_E := tbl s1OffNE
  let smE := tbl s1OffSm; let SME := tbl s1OffSM; let dmE := tbl s1OffDm
  let bSE := tbl s1OffBS
  [ hStoreLoc s1LocSpay (eAdd (loc s1LocPayMax) (eAdd SME (eC 1))),
    hStoreLoc s1LocPayCs (eAdd bSE (eC 3)),
    hStoreLoc s1LocPaySize
      (eMul (eAdd (eMul (eAdd (eV dvS1Depth) (eC 1)) (loc s1LocSpay)) SME) (loc s1LocPayCs)),
    hStoreLoc s1LocDOff
      (eAdd (loc s1LocPOff) (eMul (eC 2) (eMul nE_E (loc s1LocPaySize)))),
    hStoreLoc s1LocPadSize (eMul (eAdd (eV dvS1Depth) (eC 1)) dmE),
    hStoreLoc s1LocZOff
      (eAdd (loc s1LocDOff) (eMul (eC 2) (eMul nI_E (loc s1LocPadSize)))),
    hStoreLoc s1LocTotal (eAdd (loc s1LocZOff) (loc s1LocPayMax)),
    hAssign dvS1NHid (eSub (loc s1LocTotal) (loc s1LocNIn)),
    hAssign dvTmp1
      (eAdd (eC 23)
        (eAdd (tbl s1OffPayFinLen)
          (eAdd (tbl s1OffPayGrdLen)
            (eAdd (eMul (eC 2) (tbl s1OffPadOrdLen))
              (eAdd smE (eMul (tbl s1OffPayGrdLen) (eAdd SME (eC 11)))))))),
    hAssign dvS1OpsPtr (eV dvHeap),
    hAssign dvS1OpsLen (eC 0),
    hAssign dvHeap (eAdd (eV dvS1OpsPtr) (eMul (eC 7) (eV dvTmp1))) ]

private def hS1CompLayout_h4_s : List MemStmt := hS1CompLayout_h9.take 4
private def hS1CompLayout_h5b_s : List MemStmt := hS1CompLayout_h9.drop 4
private def hS1CompLayout_h567_s : List MemStmt := (hS1CompLayout_h9.drop 4).take 3
private def hS1CompLayout_h7_s : List MemStmt := hS1CompLayout_h9.take 7
private def hS1CompLayout_h89_s : List MemStmt := hS1CompLayout_h9.drop 7
private def hS1CompLayout_m3a_s : List MemStmt := hS1CompLayout_t12.take 3
private def hS1CompLayout_m3b_s : List MemStmt := (hS1CompLayout_t12.drop 3).take 3
private def hS1CompLayout_m6_s : List MemStmt := hS1CompLayout_t12.take 6
private def hS1CompLayout_t6_s : List MemStmt := hS1CompLayout_t12.drop 6
private def hS1CompLayout_t3a_s : List MemStmt := hS1CompLayout_t6_s.take 3
private def hS1CompLayout_t3b_s : List MemStmt := hS1CompLayout_t6_s.drop 3

private lemma hS1CompLayout_h4 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hOpsW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V))
    (hDep : wm dvS1Depth = detDepth E.T a)
    (_hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (_hVS : wm dvS1ValS = valS)
    (hSc0 : wm dvScore0 = locPtr)
    (hHp : wm dvHeap = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
    (hCore :
      let I : S1Inst E.T :=
        { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
          ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
          Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
      wm (locPtr + s1LocNIn) = I.nIn ∧ wm (locPtr + s1LocPayMax) = I.payMax ∧
      wm (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
      wm (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I ∧
      wm (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I ∧
      wm (locPtr + s1LocSupDstOffPtr) =
        locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ∧
      wm (locPtr + s1LocRefOff) = supEndOff N I.v I.a I.ι (S1Inst.refEnd N I.v) ∧
      wm (locPtr + s1LocAgrPtr) =
        wm (locPtr + s1LocDSrcPtr) + wm (locPtr + s1LocDSrcLen) +
          wm (locPtr + s1LocDDstLen) + wm (locPtr + s1LocSSrcLen) + wm (locPtr + s1LocSDstLen) ∧
      wm (locPtr + s1LocAgrPtr) =
        wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) ∧
      wm (locPtr + s1LocAgrLen) =
        ((Finset.univ : Finset (N.E × Bool)).toList.filter fun ep =>
          if ep.2 then N.supDst ep.1 = I.v else N.supSrc ep.1 = I.v).length ∧
      (∀ i : Fin (Fintype.card N.I),
        wm (locPtr + s1LocSize + i.val) = demSrcOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ i : Fin (Fintype.card N.I),
        wm (locPtr + s1LocSize + Fintype.card N.I + i.val) =
          demDstOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm (locPtr + s1LocSize + 2 * Fintype.card N.I + e.val) =
          supSrcOff N I.v I.a I.ι ((eIdx N).symm e)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm (locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E + e.val) =
          supDstOff N I.v I.a I.ι ((eIdx N).symm e)))
    {rem : ℕ} (hrem : 140 * w + 1800 ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    ∃ wm4 rem4,
      evalMemStmt w R A u Dc (mSeqList hS1CompLayout_h4_s) wm om rem = some (wm4, om, rem4) ∧
      rem - (140 * w + 1800) ≤ rem4 ∧
      wm4 (locPtr + s1LocRecSize) = I.recSize ∧
      wm4 (locPtr + s1LocRSS) = I.rSS ∧
      wm4 (locPtr + s1LocRInc) = I.rInc ∧
      wm4 (locPtr + s1LocCOff) = I.cOff ∧
      (∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm4 x = wm x) ∧
      (∀ off < s1LocSize, off ∉ [s1LocRecSize, s1LocRSS, s1LocRInc, s1LocCOff] →
        wm4 (locPtr + off) = wm (locPtr + off)) := by
  intro I
  let nI := Fintype.card N.I; let nE := Fintype.card N.E
  let vv := (Fintype.equivFin N.V).symm v
  have h200 : 200 ≤ 2 ^ w := by omega
  have h200L : 200 ≤ locPtr := by omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hLocW : locPtr + s1LocSize < 2 ^ w := by dsimp only [s1LocSize] at hOpsW ⊢; omega
  have hCap : I.total + 64 < 2 ^ (w - 1) :=
    (s1Inst_total_le_cap S E a haLe valS valSep hAdm vv hwc).trans_lt hEO.tot_half
  have hSm : E.P.W.sm + E.P.W.Sm + E.P.W.bs + E.P.W.bS + pickCS (pickConstsOf E.T E.P.W.ib) +
      64 < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hnE_w : nE < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hRecSize_le : I.recSize ≤ I.total := by
    have h1 : I.recSize ≤ I.depth * I.recSize := Nat.le_mul_of_pos_left _ hDepPos
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff, S1Inst.cOff]
    omega
  have hSel_le : I.selGrid.size ≤ I.total := by
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff]; omega
  have hCnt_le : I.cntSize ≤ I.total := by
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff]; omega
  have hRecSize_half : I.recSize < 2 ^ (w - 1) := lt_of_le_of_lt hRecSize_le (by omega)
  have hSelS_half : I.selGrid.S < 2 ^ (w - 1) := by
    have h1 : I.selGrid.S ≤ (I.depth + 1) * I.selGrid.S := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (I.depth + 1) * I.selGrid.S ≤ I.selGrid.size := by
      have : 1 ≤ I.selGrid.cs := by dsimp only [GridParams.cs]; omega
      calc (I.depth + 1) * I.selGrid.S
          ≤ (I.depth + 1) * I.selGrid.S + I.P.W.sm := Nat.le_add_right _ _
        _ ≤ ((I.depth + 1) * I.selGrid.S + I.P.W.sm) * I.selGrid.cs :=
          Nat.le_mul_of_pos_right _ this
    omega
  have hWcCS_half : I.Wc * (I.CS + 2) < 2 ^ (w - 1) := by
    have h1 : I.Wc * (I.CS + 2) ≤ I.depth * (I.Wc * (I.CS + 2)) :=
      Nat.le_mul_of_pos_left _ hDepPos
    have h2 : I.depth * (I.Wc * (I.CS + 2)) = I.cntSize := by
      dsimp only [S1Inst.cntSize]; ring
    omega
  have hHalf_w : ∀ a, a < 2 ^ (w - 1) → a < 2 ^ w := fun a ha => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2_w : 2 < 2 ^ w := hHalf_w 2 (calc 2 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega))
  have h3_w : 3 < 2 ^ w := hHalf_w 3 (calc 3 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega))
  have hHdrLt : ∀ off, off < s1HdrSize →
      basePtr + off < 2 ^ w ∧ 200 ≤ basePtr + off ∧
        (basePtr + off < locPtr ∨ locPtr + s1LocSize ≤ basePtr + off) := fun off ho => by
    have : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
      dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  have hTblStep : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1HdrSize →
      (∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm' x = wm x) →
      wm (basePtr + off) = val →
      (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some val := by
    intro wm' off val ho hfr hv
    have ⟨h1, h2, _⟩ := hHdrLt off ho
    exact hLoadTbl_eval (by omega) h1 h2 ((hfr dvTblPtr (by decide) (by
      dsimp only [dvTblPtr]
      omega)).trans hTbl) ((hfr _ (by omega) (by omega)).trans hv)
  have hLocStep : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1LocSize →
      wm' dvScore0 = locPtr → wm' (locPtr + off) = val →
      (eLoad (eAdd (eV dvScore0) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvScore0) (eC off))) = some val := by
    intro wm' off val ho hsc hv
    exact hLoadLoc_eval (by omega) (by omega) (by omega) hsc hv
  let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
  let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
  let nI_E := tbl s1OffNI; let nE_E := tbl s1OffNE
  let smE := tbl s1OffSm; let SME := tbl s1OffSM; let dmE := tbl s1OffDm
  let bjE := tbl s1OffBj; let bsE := tbl s1OffBs; let bSE := tbl s1OffBS
  let CSE := tbl s1OffCS; let recSzE := tbl s1OffRecSize
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨hl1_rs, he1_rs⟩ := hTblStep wm s1OffRecSize I.recSize (by decide) (fun _ _ _ => rfl)
    hS1.hdr_recSize
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem)
      (off := s1LocRecSize) (valE := recSzE) (by omega) h200 (dvLt h200)
      (addOffLt (s := s1LocSize) (by omega)) (by decide)
      ⟨(dv200 h200), trivial⟩ hwm hSc0 hl1_rs he1_rs
      (by
        dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
          hExprCost]
        omega)
  dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
    hExprCost] at hrem1
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hk1 : ∀ x, 32 ≤ x → x ≠ locPtr + s1LocRecSize → wm1 x = wm x := hfr1
  have hk1_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm1 x = wm x :=
    fun x hx hd => hk1 x hx (neAddOfOut hd)
  have hsc1 : wm1 dvScore0 = locPtr := (hk1_out dvScore0 (by decide) (by
    dsimp only [dvScore0]
    omega)).trans hSc0
  obtain ⟨hl2_bj, he2_bj⟩ := hTblStep wm1 s1OffBj E.P.W.bj (by decide) hk1_out hS1.hdr_bj
  obtain ⟨hl2_bs, he2_bs⟩ := hTblStep wm1 s1OffBs E.P.W.bs (by decide) hk1_out hS1.hdr_bs
  have hrss_w : I.rSS < 2 ^ w := by
    have : I.rSS ≤ I.recSize := by dsimp only [S1Inst.rSS, S1Inst.recSize]; omega
    exact hHalf_w _ (lt_of_le_of_lt this hRecSize_half)
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem1)
      (off := s1LocRSS) (valE := eAdd bjE bsE) (by omega) h200 (dvLt h200)
      (addOffLt (s := s1LocSize) (by omega)) (by decide)
      ⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), trivial⟩⟩
      hwm1_lt hsc1 ⟨hl2_bj, hl2_bs⟩ (evalHExpr_add he2_bj he2_bs hrss_w)
      (by
        dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
          hExprCost]
        omega)
  dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
    hExprCost] at hrem2
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have hk2_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm2 x = wm x :=
    fun x hx hd => (hfr2 x hx (neAddOfOut hd)).trans (hk1_out x hx hd)
  have hsc2 : wm2 dvScore0 = locPtr := (hk2_out dvScore0 (by decide) (by
    dsimp only [dvScore0]
    omega)).trans hSc0
  have hm2_rss : wm2 (locPtr + s1LocRSS) = I.rSS := hv2
  obtain ⟨hl3_rss, he3_rss⟩ := hLocStep wm2 s1LocRSS I.rSS (by decide) hsc2 hm2_rss
  obtain ⟨hl3_nE, he3_nE⟩ := hTblStep wm2 s1OffNE nE (by decide) hk2_out hS1.hdr_nE
  obtain ⟨hl3_bS, he3_bS⟩ := hTblStep wm2 s1OffBS E.P.W.bS (by decide) hk2_out hS1.hdr_bS
  have hnEbS_w : nE * E.P.W.bS < 2 ^ w := by
    have : nE * E.P.W.bS ≤ I.recSize := by dsimp only [S1Inst.recSize, S1Inst.nE, nE, I]; omega
    exact hHalf_w _ (lt_of_le_of_lt this hRecSize_half)
  have hrinc_w : I.rInc < 2 ^ w := by
    have : I.rInc ≤ I.recSize := by dsimp only [S1Inst.rInc, S1Inst.recSize]; omega
    exact hHalf_w _ (lt_of_le_of_lt this hRecSize_half)
  obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem2)
      (off := s1LocRInc) (valE := eAdd (loc s1LocRSS) (eMul nE_E bSE))
      (by omega) h200 (dvLt h200) (addOffLt (s := s1LocSize) (by omega)) (by decide)
      ⟨⟨(dv200 h200), trivial⟩, ⟨⟨(dv200 h200), trivial⟩,
        ⟨(dv200 h200), trivial⟩⟩⟩
      hwm2_lt hsc2 ⟨hl3_rss, ⟨hl3_nE, hl3_bS⟩⟩
      (evalHExpr_add he3_rss (evalHExpr_mul he3_nE he3_bS hnEbS_w (by omega)) hrinc_w)
      (by
        dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
          hExprCost]
        omega)
  dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
    hExprCost] at hrem3
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3
    hwm2_lt).2
  have hk3_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm3 x = wm x :=
    fun x hx hd => (hfr3 x hx (neAddOfOut hd)).trans (hk2_out x hx hd)
  have hsc3 : wm3 dvScore0 = locPtr := (hk3_out dvScore0 (by decide) (by
    dsimp only [dvScore0]
    omega)).trans hSc0
  have hm3_nIn : wm3 (locPtr + s1LocNIn) = I.nIn :=
    (hfr3 _ (by omega) (by dsimp only [s1LocNIn, s1LocRInc]; omega)).trans
      ((hfr2 _ (by omega) (by dsimp only [s1LocNIn, s1LocRSS]; omega)).trans
        ((hfr1 _ (by omega) (by dsimp only [s1LocNIn, s1LocRecSize]; omega)).trans hCore.1))
  obtain ⟨hl4_nIn, he4_nIn⟩ := hLocStep wm3 s1LocNIn I.nIn (by decide) hsc3 hm3_nIn
  obtain ⟨hl4_rs, he4_rs⟩ := hTblStep wm3 s1OffRecSize I.recSize (by decide) hk3_out
    hS1.hdr_recSize
  have hcOff_w : I.cOff < 2 ^ w := by
    have : I.cOff ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff]; omega
    exact hHalf_w _ (lt_of_le_of_lt this (by omega))
  have hdRec_w : I.depth * I.recSize < 2 ^ w := by
    have : I.depth * I.recSize ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff, S1Inst.cOff]
      omega
    exact hHalf_w _ (lt_of_le_of_lt this (by omega))
  obtain ⟨wm4, rem4, hev4, hrem4, hv4, hfr4⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem3)
      (off := s1LocCOff) (valE := eAdd (loc s1LocNIn) (eMul (eV dvS1Depth)
      recSzE)) (by omega) h200 (dvLt h200) (addOffLt (s := s1LocSize) (by omega)) (by decide)
      ⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), ⟨(dv200 h200),
        trivial⟩⟩⟩
      hwm3_lt hsc3 ⟨hl4_nIn, ⟨trivial, hl4_rs⟩⟩
      (evalHExpr_add he4_nIn (evalHExpr_mul (emit_eV ((hk3_out dvS1Depth (by decide)
        (by dsimp only [dvS1Depth]; omega)).trans hDep)) he4_rs hdRec_w hRecSize_half) hcOff_w)
      (by
        dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
          hExprCost]
        omega)
  dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
    hExprCost] at hrem4
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem3 _ wm3 om wm4 om rem4 hev4
    hwm3_lt).2
  have hk4_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm4 x = wm x :=
    fun x hx hd => (hfr4 x hx (neAddOfOut hd)).trans (hk3_out x hx hd)
  have hsc4 : wm4 dvScore0 = locPtr := (hk4_out dvScore0 (by decide) (by
    dsimp only [dvScore0]
    omega)).trans hSc0
  have hev34 := hMemStmt_seq_eq (by omega) hwm2_lt hev3 hev4
  have hev24 := hMemStmt_seq_eq (by omega) hwm1_lt hev2 hev34
  have hev14 := hMemStmt_seq_eq (by omega) hwm hev1 hev24
  have hc14 : rem - (140 * w + 1800) ≤ rem4 := sub_le_of_le
    (sub_le_chain (sub_le_chain (sub_le_chain hrem1 hrem2) hrem3) hrem4) (by omega)
  exact ⟨wm4, rem4, hev14, hc14,
    (hfr4 _ (by omega) (by dsimp only [s1LocRecSize, s1LocCOff]; omega)).trans
      ((hfr3 _ (by omega) (by dsimp only [s1LocRecSize, s1LocRInc]; omega)).trans
        ((hfr2 _ (by omega) (by dsimp only [s1LocRecSize, s1LocRSS]; omega)).trans hv1)),
    (hfr4 _ (by omega) (by dsimp only [s1LocRSS, s1LocCOff]; omega)).trans
      ((hfr3 _ (by omega) (by dsimp only [s1LocRSS, s1LocRInc]; omega)).trans hv2),
    (hfr4 _ (by omega) (by dsimp only [s1LocRInc, s1LocCOff]; omega)).trans hv3,
    hv4, hk4_out, fun off _ hnot =>
      (hfr4 _ (by omega) (fun h => hnot (by simp [(by omega : off = s1LocCOff)]))).trans
        ((hfr3 _ (by omega) (fun h => hnot (by simp [(by omega : off = s1LocRInc)]))).trans
          ((hfr2 _ (by omega) (fun h => hnot (by simp [(by omega : off = s1LocRSS)]))).trans
            (hfr1 _ (by omega) (fun h => hnot (by simp [(by omega : off = s1LocRecSize)])))))⟩

private lemma hS1CompLayout_h7 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hOpsW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V))
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (hVS : wm dvS1ValS = valS)
    (hSc0 : wm dvScore0 = locPtr)
    (hHp : wm dvHeap = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
    (hCore :
      let I : S1Inst E.T :=
        { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
          ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
          Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
      wm (locPtr + s1LocNIn) = I.nIn ∧ wm (locPtr + s1LocPayMax) = I.payMax ∧
      wm (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
      wm (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I ∧
      wm (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I ∧
      wm (locPtr + s1LocSupDstOffPtr) =
        locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ∧
      wm (locPtr + s1LocRefOff) = supEndOff N I.v I.a I.ι (S1Inst.refEnd N I.v) ∧
      wm (locPtr + s1LocAgrPtr) =
        wm (locPtr + s1LocDSrcPtr) + wm (locPtr + s1LocDSrcLen) +
          wm (locPtr + s1LocDDstLen) + wm (locPtr + s1LocSSrcLen) + wm (locPtr + s1LocSDstLen) ∧
      wm (locPtr + s1LocAgrPtr) =
        wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) ∧
      wm (locPtr + s1LocAgrLen) =
        ((Finset.univ : Finset (N.E × Bool)).toList.filter fun ep =>
          if ep.2 then N.supDst ep.1 = I.v else N.supSrc ep.1 = I.v).length ∧
      (∀ i : Fin (Fintype.card N.I),
        wm (locPtr + s1LocSize + i.val) = demSrcOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ i : Fin (Fintype.card N.I),
        wm (locPtr + s1LocSize + Fintype.card N.I + i.val) =
          demDstOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm (locPtr + s1LocSize + 2 * Fintype.card N.I + e.val) =
          supSrcOff N I.v I.a I.ι ((eIdx N).symm e)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm (locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E + e.val) =
          supDstOff N I.v I.a I.ι ((eIdx N).symm e)))
    {rem : ℕ} (hrem : 280 * w + 3300 ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    ∃ wm7 rem7,
      evalMemStmt w R A u Dc (mSeqList hS1CompLayout_h7_s) wm om rem = some (wm7, om, rem7) ∧
      rem - (280 * w + 3300) ≤ rem7 ∧
      wm7 (locPtr + s1LocRecSize) = I.recSize ∧
      wm7 (locPtr + s1LocRSS) = I.rSS ∧
      wm7 (locPtr + s1LocRInc) = I.rInc ∧
      wm7 (locPtr + s1LocCOff) = I.cOff ∧
      wm7 (locPtr + s1LocSelS) = I.selGrid.S ∧
      wm7 (locPtr + s1LocSelCs) = I.selGrid.cs ∧
      wm7 (locPtr + s1LocSelSize) = I.selGrid.size ∧
      (∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm7 x = wm x) ∧
      (∀ off < s1LocSize, off ∉ [s1LocRecSize, s1LocRSS, s1LocRInc, s1LocCOff,
        s1LocSelS, s1LocSelCs, s1LocSelSize] →
        wm7 (locPtr + off) = wm (locPtr + off)) := by
  intro I
  let nI := Fintype.card N.I; let nE := Fintype.card N.E
  let vv := (Fintype.equivFin N.V).symm v
  have h200 : 200 ≤ 2 ^ w := by omega
  have h200L : 200 ≤ locPtr := by omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hLocW : locPtr + s1LocSize < 2 ^ w := by dsimp only [s1LocSize] at hOpsW ⊢; omega
  have hCap : I.total + 64 < 2 ^ (w - 1) :=
    (s1Inst_total_le_cap S E a haLe valS valSep hAdm vv hwc).trans_lt hEO.tot_half
  have hSm : E.P.W.sm + E.P.W.Sm + E.P.W.bs + E.P.W.bS + pickCS (pickConstsOf E.T E.P.W.ib) +
      64 < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hnE_w : nE < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hRecSize_le : I.recSize ≤ I.total := by
    have h1 : I.recSize ≤ I.depth * I.recSize := Nat.le_mul_of_pos_left _ hDepPos
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff, S1Inst.cOff]
    omega
  have hSel_le : I.selGrid.size ≤ I.total := by
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff]; omega
  have hCnt_le : I.cntSize ≤ I.total := by
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff]; omega
  have hRecSize_half : I.recSize < 2 ^ (w - 1) := lt_of_le_of_lt hRecSize_le (by omega)
  have hSelS_half : I.selGrid.S < 2 ^ (w - 1) := by
    have h1 : I.selGrid.S ≤ (I.depth + 1) * I.selGrid.S := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (I.depth + 1) * I.selGrid.S ≤ I.selGrid.size := by
      have : 1 ≤ I.selGrid.cs := by dsimp only [GridParams.cs]; omega
      calc (I.depth + 1) * I.selGrid.S
          ≤ (I.depth + 1) * I.selGrid.S + I.P.W.sm := Nat.le_add_right _ _
        _ ≤ ((I.depth + 1) * I.selGrid.S + I.P.W.sm) * I.selGrid.cs :=
          Nat.le_mul_of_pos_right _ this
    omega
  have hWcCS_half : I.Wc * (I.CS + 2) < 2 ^ (w - 1) := by
    have h1 : I.Wc * (I.CS + 2) ≤ I.depth * (I.Wc * (I.CS + 2)) :=
      Nat.le_mul_of_pos_left _ hDepPos
    have h2 : I.depth * (I.Wc * (I.CS + 2)) = I.cntSize := by
      dsimp only [S1Inst.cntSize]; ring
    omega
  have hHalf_w : ∀ a, a < 2 ^ (w - 1) → a < 2 ^ w := fun a ha => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2_w : 2 < 2 ^ w := hHalf_w 2 (calc 2 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega))
  have h3_w : 3 < 2 ^ w := hHalf_w 3 (calc 3 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega))
  have hHdrLt : ∀ off, off < s1HdrSize →
      basePtr + off < 2 ^ w ∧ 200 ≤ basePtr + off ∧
        (basePtr + off < locPtr ∨ locPtr + s1LocSize ≤ basePtr + off) := fun off ho => by
    have : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
      dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  have hTblStep : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1HdrSize →
      (∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm' x = wm x) →
      wm (basePtr + off) = val →
      (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some val := by
    intro wm' off val ho hfr hv
    have ⟨h1, h2, _⟩ := hHdrLt off ho
    exact hLoadTbl_eval (by omega) h1 h2 ((hfr dvTblPtr (by decide) (by
      dsimp only [dvTblPtr]
      omega)).trans hTbl) ((hfr _ (by omega) (by omega)).trans hv)
  have hLocStep : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1LocSize →
      wm' dvScore0 = locPtr → wm' (locPtr + off) = val →
      (eLoad (eAdd (eV dvScore0) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvScore0) (eC off))) = some val := by
    intro wm' off val ho hsc hv
    exact hLoadLoc_eval (by omega) (by omega) (by omega) hsc hv
  let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
  let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
  let nI_E := tbl s1OffNI; let nE_E := tbl s1OffNE
  let smE := tbl s1OffSm; let SME := tbl s1OffSM; let dmE := tbl s1OffDm
  let bjE := tbl s1OffBj; let bsE := tbl s1OffBs; let bSE := tbl s1OffBS
  let CSE := tbl s1OffCS; let recSzE := tbl s1OffRecSize
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨wm4, rem4, hev14, hrem4, hm4_rs, hm4_rSS, hm4_rInc, hm4_cOff, hk4_out, hpre4_loc⟩ :=
    hS1CompLayout_h4 S E hw hBase200 hLoc200 hOpsW hEO (om := om) (rem := rem)
      hwm hS1 hTbl a haLe hDepPos valS valSep hAdm hwc v hDep hWc hVS hSc0 hHp hCore (by omega)
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm4 om rem4 hev14 hwm).2
  have hsc4 : wm4 dvScore0 = locPtr :=
    (hk4_out dvScore0 (by decide) (by dsimp only [dvScore0]; omega)).trans hSc0
  obtain ⟨hl5_sm, he5_sm⟩ := hTblStep wm4 s1OffSm E.P.W.sm (by decide) hk4_out hS1.hdr_sm
  have hm4_vs : wm4 dvS1ValS = valS :=
    (hk4_out dvS1ValS (by decide) (by dsimp only [dvS1ValS]; omega)).trans hVS
  have hselS_w : I.selGrid.S < 2 ^ w := hHalf_w _ hSelS_half
  obtain ⟨wm5, rem5, hev5, hrem5, hv5, hfr5⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem4)
      (off := s1LocSelS) (valE := eAdd (eV dvS1ValS) (eAdd smE (eC 1)))
      (by omega) h200 (dvLt h200) (addOffLt (s := s1LocSize) (by omega)) (by decide)
      ⟨(dv200 h200), ⟨⟨(dv200 h200), trivial⟩, trivial⟩⟩
      hwm4_lt hsc4 ⟨trivial, ⟨hl5_sm, trivial⟩⟩
      (evalHExpr_add (emit_eV hm4_vs) (evalHExpr_add he5_sm (emit_eC (by omega))
        (hHalf_w _ (by have := hEO.small_lt; omega))) hselS_w)
      (by
        dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
          hExprCost]
        omega)
  dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
    hExprCost] at hrem5
  have hwm5_lt := (evalMemStmt_props w R A u Dc (by omega) rem4 _ wm4 om wm5 om rem5 hev5
    hwm4_lt).2
  have hk5_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm5 x = wm x :=
    fun x hx hd => (hfr5 x hx (neAddOfOut hd)).trans (hk4_out x hx hd)
  have hsc5 : wm5 dvScore0 = locPtr := (hk5_out dvScore0 (by decide) (by
    dsimp only [dvScore0]
    omega)).trans hSc0
  obtain ⟨hl6_bs, he6_bs⟩ := hTblStep wm5 s1OffBs E.P.W.bs (by decide) hk5_out hS1.hdr_bs
  have hselCs_w : I.selGrid.cs < 2 ^ w :=
    hHalf_w _ (by dsimp only [GridParams.cs, S1Inst.selGrid, I]; have := hEO.small_lt; omega)
  obtain ⟨wm6, rem6, hev6, hrem6, hv6, hfr6⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem5)
      (off := s1LocSelCs) (valE := eAdd bsE (eC 3)) (by omega) h200 (dvLt h200)
      (addOffLt (s := s1LocSize) (by omega)) (by decide)
      ⟨⟨(dv200 h200), trivial⟩, trivial⟩
      hwm5_lt hsc5 ⟨hl6_bs, trivial⟩
      (evalHExpr_add he6_bs (by simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h3_w]) hselCs_w)
      (by
        dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
          hExprCost]
        omega)
  dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
    hExprCost] at hrem6
  have hwm6_lt := (evalMemStmt_props w R A u Dc (by omega) rem5 _ wm5 om wm6 om rem6 hev6
    hwm5_lt).2
  have hk6_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm6 x = wm x :=
    fun x hx hd => (hfr6 x hx (neAddOfOut hd)).trans (hk5_out x hx hd)
  have hsc6 : wm6 dvScore0 = locPtr := (hk6_out dvScore0 (by decide) (by
    dsimp only [dvScore0]
    omega)).trans hSc0
  have hm6_selS : wm6 (locPtr + s1LocSelS) = I.selGrid.S :=
    (hfr6 _ (by omega) (by dsimp only [s1LocSelS, s1LocSelCs]; omega)).trans hv5
  obtain ⟨hl7_selS, he7_selS⟩ := hLocStep wm6 s1LocSelS I.selGrid.S (by decide) hsc6 hm6_selS
  obtain ⟨hl7_selCs, he7_selCs⟩ := hLocStep wm6 s1LocSelCs I.selGrid.cs (by decide) hsc6 hv6
  obtain ⟨hl7_sm, he7_sm⟩ := hTblStep wm6 s1OffSm E.P.W.sm (by decide) hk6_out hS1.hdr_sm
  have hm6_dep : wm6 dvS1Depth = I.depth :=
    (hk6_out dvS1Depth (by decide) (by dsimp only [dvS1Depth]; omega)).trans hDep
  have hselSize_w : I.selGrid.size < 2 ^ w := hHalf_w _ (lt_of_le_of_lt hSel_le (by omega))
  have hselCs_half : I.selGrid.cs < 2 ^ (w - 1) := by
    dsimp only [GridParams.cs, S1Inst.selGrid, I]; have := hEO.small_lt; omega
  have hds_add_w : (I.depth + 1) * I.selGrid.S + I.P.W.sm < 2 ^ w := by
    have h1 : 1 ≤ I.selGrid.cs := by dsimp only [GridParams.cs]; omega
    have h2 : (I.depth + 1) * I.selGrid.S + I.P.W.sm ≤ I.selGrid.size :=
      Nat.le_mul_of_pos_right _ h1
    omega
  have hds_w : (I.depth + 1) * I.selGrid.S < 2 ^ w := by omega
  have hdep1_w : I.depth + 1 < 2 ^ w := by
    have h1 : 1 ≤ I.selGrid.S := by dsimp only [S1Inst.selGrid, I]; omega
    have h2 : I.depth + 1 ≤ (I.depth + 1) * I.selGrid.S := Nat.le_mul_of_pos_right _ h1
    omega
  obtain ⟨wm7, rem7, hev7, hrem7, hv7, hfr7⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem6)
      (off := s1LocSelSize) (valE := eMul (eAdd (eMul (eAdd (eV dvS1Depth) (eC
      1)) (loc s1LocSelS)) smE) (loc s1LocSelCs)) (by omega) h200 (dvLt h200) (addOffLt (s
      := s1LocSize) (by omega)) (by decide)
      ⟨⟨⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), trivial⟩⟩,
        ⟨(dv200 h200), trivial⟩⟩, ⟨(dv200 h200), trivial⟩⟩
      hwm6_lt hsc6 ⟨⟨⟨⟨trivial, trivial⟩, hl7_selS⟩, hl7_sm⟩, hl7_selCs⟩
      (evalHExpr_mul (evalHExpr_add (evalHExpr_mul
        (evalHExpr_add (emit_eV hm6_dep) (emit_eC h1_w) hdep1_w) he7_selS hds_w hSelS_half)
        he7_sm hds_add_w) he7_selCs hselSize_w hselCs_half)
      (by
        dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
          hExprCost]
        omega)
  dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
    hExprCost] at hrem7
  have hwm7_lt := (evalMemStmt_props w R A u Dc (by omega) rem6 _ wm6 om wm7 om rem7 hev7
    hwm6_lt).2
  have hk7_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm7 x = wm x :=
    fun x hx hd => (hfr7 x hx (neAddOfOut hd)).trans (hk6_out x hx hd)
  have hsc7 : wm7 dvScore0 = locPtr := (hk7_out dvScore0 (by decide) (by
    dsimp only [dvScore0]
    omega)).trans hSc0
  have hev6_7 := hMemStmt_seq_eq (by omega) hwm5_lt hev6 hev7
  have hev5_7 := hMemStmt_seq_eq (by omega) hwm4_lt hev5 hev6_7
  have hev1_7 : evalMemStmt w R A u Dc (mSeqList hS1CompLayout_h7_s) wm om rem =
      some (wm7, om, rem7) := by
    change evalMemStmt w R A u Dc (mSeqList (hS1CompLayout_h4_s ++ hS1CompLayout_h567_s))
      wm om rem = _
    exact evalMemStmt_mSeqList_append (by omega) hS1CompLayout_h4_s hS1CompLayout_h567_s
      (by simp [hS1CompLayout_h4_s, hS1CompLayout_h9])
      (by simp [hS1CompLayout_h567_s, hS1CompLayout_h9])
      wm om wm4 om wm7 om rem rem4 rem7 hwm hev14 hev5_7
  have hkeep57 : ∀ off, off ≠ s1LocSelSize → off ≠ s1LocSelCs → off ≠ s1LocSelS →
      wm7 (locPtr + off) = wm4 (locPtr + off) := fun off h7 h6 h5 =>
    (hfr7 _ (by omega) (by omega)).trans ((hfr6 _ (by omega) (by omega)).trans
      (hfr5 _ (by omega) (by omega)))
  have hpre7_loc : ∀ off < s1LocSize, off ∉ [s1LocRecSize, s1LocRSS, s1LocRInc, s1LocCOff,
      s1LocSelS, s1LocSelCs, s1LocSelSize] →
      wm7 (locPtr + off) = wm (locPtr + off) := fun off ho hnot =>
    (hkeep57 off (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h]))
      (fun h => hnot (by simp [h]))).trans (hpre4_loc off ho fun h => hnot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h <;> simp [h]))
  have hc17 : rem - (280 * w + 3300) ≤ rem7 := sub_le_of_le
    (sub_le_chain (sub_le_chain (sub_le_chain hrem4 hrem5) hrem6) hrem7) (by omega)
  exact ⟨wm7, rem7, hev1_7, hc17,
    (hkeep57 s1LocRecSize (by decide) (by decide) (by decide)).trans hm4_rs,
    (hkeep57 s1LocRSS (by decide) (by decide) (by decide)).trans hm4_rSS,
    (hkeep57 s1LocRInc (by decide) (by decide) (by decide)).trans hm4_rInc,
    (hkeep57 s1LocCOff (by decide) (by decide) (by decide)).trans hm4_cOff,
    (hfr7 _ (by omega) (by dsimp only [s1LocSelS, s1LocSelSize]; omega)).trans
      ((hfr6 _ (by omega) (by dsimp only [s1LocSelS, s1LocSelCs]; omega)).trans hv5),
    (hfr7 _ (by omega) (by dsimp only [s1LocSelCs, s1LocSelSize]; omega)).trans hv6,
    hv7, hk7_out, hpre7_loc⟩

private lemma hS1CompLayout_head {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hOpsW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V))
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (hVS : wm dvS1ValS = valS)
    (hSc0 : wm dvScore0 = locPtr)
    (hHp : wm dvHeap = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
    (hCore :
      let I : S1Inst E.T :=
        { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
          ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
          Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
      wm (locPtr + s1LocNIn) = I.nIn ∧ wm (locPtr + s1LocPayMax) = I.payMax ∧
      wm (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
      wm (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I ∧
      wm (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I ∧
      wm (locPtr + s1LocSupDstOffPtr) =
        locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ∧
      wm (locPtr + s1LocRefOff) = supEndOff N I.v I.a I.ι (S1Inst.refEnd N I.v) ∧
      wm (locPtr + s1LocAgrPtr) =
        wm (locPtr + s1LocDSrcPtr) + wm (locPtr + s1LocDSrcLen) +
          wm (locPtr + s1LocDDstLen) + wm (locPtr + s1LocSSrcLen) + wm (locPtr + s1LocSDstLen) ∧
      wm (locPtr + s1LocAgrPtr) =
        wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) ∧
      wm (locPtr + s1LocAgrLen) =
        ((Finset.univ : Finset (N.E × Bool)).toList.filter fun ep =>
          if ep.2 then N.supDst ep.1 = I.v else N.supSrc ep.1 = I.v).length ∧
      (∀ i : Fin (Fintype.card N.I),
        wm (locPtr + s1LocSize + i.val) = demSrcOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ i : Fin (Fintype.card N.I),
        wm (locPtr + s1LocSize + Fintype.card N.I + i.val) =
          demDstOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm (locPtr + s1LocSize + 2 * Fintype.card N.I + e.val) =
          supSrcOff N I.v I.a I.ι ((eIdx N).symm e)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm (locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E + e.val) =
          supDstOff N I.v I.a I.ι ((eIdx N).symm e)))
    {rem : ℕ} (hrem : 500 * w + 4800 ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    ∃ wm9 rem9,
      evalMemStmt w R A u Dc (mSeqList hS1CompLayout_h9) wm om rem = some (wm9, om, rem9) ∧
      rem - (500 * w + 4800) ≤ rem9 ∧
      wm9 (locPtr + s1LocRecSize) = I.recSize ∧
      wm9 (locPtr + s1LocRSS) = I.rSS ∧
      wm9 (locPtr + s1LocRInc) = I.rInc ∧
      wm9 (locPtr + s1LocCOff) = I.cOff ∧
      wm9 (locPtr + s1LocSelS) = I.selGrid.S ∧
      wm9 (locPtr + s1LocSelCs) = I.selGrid.cs ∧
      wm9 (locPtr + s1LocSelSize) = I.selGrid.size ∧
      wm9 (locPtr + s1LocSOff) = I.sOff ∧
      wm9 (locPtr + s1LocPOff) = I.pOff ∧
      (∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm9 x = wm x) ∧
      (∀ off < s1LocSize, off ∉ [s1LocRecSize, s1LocRSS, s1LocRInc, s1LocCOff,
        s1LocSelS, s1LocSelCs, s1LocSelSize, s1LocSOff, s1LocPOff] →
        wm9 (locPtr + off) = wm (locPtr + off)) := by
  intro I
  let nI := Fintype.card N.I; let nE := Fintype.card N.E
  let vv := (Fintype.equivFin N.V).symm v
  have h200 : 200 ≤ 2 ^ w := by omega
  have h200L : 200 ≤ locPtr := by omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hLocW : locPtr + s1LocSize < 2 ^ w := by dsimp only [s1LocSize] at hOpsW ⊢; omega
  have hCap : I.total + 64 < 2 ^ (w - 1) :=
    (s1Inst_total_le_cap S E a haLe valS valSep hAdm vv hwc).trans_lt hEO.tot_half
  have hSm : E.P.W.sm + E.P.W.Sm + E.P.W.bs + E.P.W.bS + pickCS (pickConstsOf E.T E.P.W.ib) +
      64 < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hnE_w : nE < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hRecSize_le : I.recSize ≤ I.total := by
    have h1 : I.recSize ≤ I.depth * I.recSize := Nat.le_mul_of_pos_left _ hDepPos
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff, S1Inst.cOff]
    omega
  have hSel_le : I.selGrid.size ≤ I.total := by
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff]; omega
  have hCnt_le : I.cntSize ≤ I.total := by
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff]; omega
  have hRecSize_half : I.recSize < 2 ^ (w - 1) := lt_of_le_of_lt hRecSize_le (by omega)
  have hSelS_half : I.selGrid.S < 2 ^ (w - 1) := by
    have h1 : I.selGrid.S ≤ (I.depth + 1) * I.selGrid.S := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (I.depth + 1) * I.selGrid.S ≤ I.selGrid.size := by
      have : 1 ≤ I.selGrid.cs := by dsimp only [GridParams.cs]; omega
      calc (I.depth + 1) * I.selGrid.S
          ≤ (I.depth + 1) * I.selGrid.S + I.P.W.sm := Nat.le_add_right _ _
        _ ≤ ((I.depth + 1) * I.selGrid.S + I.P.W.sm) * I.selGrid.cs :=
          Nat.le_mul_of_pos_right _ this
    omega
  have hWcCS_half : I.Wc * (I.CS + 2) < 2 ^ (w - 1) := by
    have h1 : I.Wc * (I.CS + 2) ≤ I.depth * (I.Wc * (I.CS + 2)) :=
      Nat.le_mul_of_pos_left _ hDepPos
    have h2 : I.depth * (I.Wc * (I.CS + 2)) = I.cntSize := by
      dsimp only [S1Inst.cntSize]; ring
    omega
  have hHalf_w : ∀ a, a < 2 ^ (w - 1) → a < 2 ^ w := fun a ha => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2_w : 2 < 2 ^ w := hHalf_w 2 (calc 2 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega))
  have h3_w : 3 < 2 ^ w := hHalf_w 3 (calc 3 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega))
  have hHdrLt : ∀ off, off < s1HdrSize →
      basePtr + off < 2 ^ w ∧ 200 ≤ basePtr + off ∧
        (basePtr + off < locPtr ∨ locPtr + s1LocSize ≤ basePtr + off) := fun off ho => by
    have : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
      dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  have hTblStep : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1HdrSize →
      (∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm' x = wm x) →
      wm (basePtr + off) = val →
      (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some val := by
    intro wm' off val ho hfr hv
    have ⟨h1, h2, _⟩ := hHdrLt off ho
    exact hLoadTbl_eval (by omega) h1 h2 ((hfr dvTblPtr (by decide) (by
      dsimp only [dvTblPtr]
      omega)).trans hTbl) ((hfr _ (by omega) (by omega)).trans hv)
  have hLocStep : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1LocSize →
      wm' dvScore0 = locPtr → wm' (locPtr + off) = val →
      (eLoad (eAdd (eV dvScore0) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvScore0) (eC off))) = some val := by
    intro wm' off val ho hsc hv
    exact hLoadLoc_eval (by omega) (by omega) (by omega) hsc hv
  let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
  let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
  let nI_E := tbl s1OffNI; let nE_E := tbl s1OffNE
  let smE := tbl s1OffSm; let SME := tbl s1OffSM; let dmE := tbl s1OffDm
  let bjE := tbl s1OffBj; let bsE := tbl s1OffBs; let bSE := tbl s1OffBS
  let CSE := tbl s1OffCS; let recSzE := tbl s1OffRecSize
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨wm7, rem7, hev17, hrem7, hm7_rs, hm7_rSS, hm7_rInc, hm7_cOff, hm7_selS,
      hm7_selCs, hm7_selSize, hk7_out, hpre7_loc⟩ :=
    hS1CompLayout_h7 S E hw hBase200 hLoc200 hOpsW hEO (om := om) (rem := rem)
      hwm hS1 hTbl a haLe hDepPos valS valSep hAdm hwc v hDep hWc hVS hSc0 hHp hCore (by omega)
  have hwm7_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm7 om rem7 hev17 hwm).2
  have hsc7 : wm7 dvScore0 = locPtr :=
    (hk7_out dvScore0 (by decide) (by dsimp only [dvScore0]; omega)).trans hSc0
  obtain ⟨hl8_cOff, he8_cOff⟩ := hLocStep wm7 s1LocCOff I.cOff (by decide) hsc7 hm7_cOff
  obtain ⟨hl8_CS, he8_CS⟩ := hTblStep wm7 s1OffCS I.CS (by decide) hk7_out hS1.hdr_CS
  have hm7_dep : wm7 dvS1Depth = I.depth :=
    (hk7_out dvS1Depth (by decide) (by dsimp only [dvS1Depth]; omega)).trans hDep
  have hm7_wc : wm7 dvS1Wc = I.Wc :=
    (hk7_out dvS1Wc (by decide) (by dsimp only [dvS1Wc]; omega)).trans hWc
  have hsOff_w : I.sOff < 2 ^ w := by
    have : I.sOff ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff]; omega
    exact hHalf_w _ (lt_of_le_of_lt this (by omega))
  have hcntSize_w : I.depth * (I.Wc * (I.CS + 2)) < 2 ^ w := by
    have : I.depth * (I.Wc * (I.CS + 2)) = I.cntSize := by dsimp only [S1Inst.cntSize]; ring
    exact hHalf_w _ (lt_of_le_of_lt (this ▸ hCnt_le) (by omega))
  obtain ⟨wm8, rem8, hev8, hrem8, hv8, hfr8⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem7)
      (off := s1LocSOff) (valE := eAdd (loc s1LocCOff) (eMul (eV dvS1Depth)
      (eMul (eV dvS1Wc) (eAdd CSE (eC 2))))) (val := I.sOff) (by omega) h200 (dvLt h200) (addOffLt
        (s := s1LocSize)
      (by omega)) (by decide)
      ⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), ⟨(dv200 h200),
        ⟨⟨(dv200 h200), trivial⟩, trivial⟩⟩⟩⟩
      hwm7_lt hsc7 ⟨hl8_cOff, ⟨trivial, ⟨trivial, ⟨hl8_CS, trivial⟩⟩⟩⟩
      ((evalHExpr_add he8_cOff (evalHExpr_mul (emit_eV hm7_dep)
        (evalHExpr_mul (emit_eV hm7_wc)
          (evalHExpr_add he8_CS (emit_eC h2_w)
            (hHalf_w _ (by dsimp only [S1Inst.CS, S1Inst.cc, I]; omega)))
          (hHalf_w _ hWcCS_half) (by dsimp only [S1Inst.CS, S1Inst.cc, I]; omega))
        hcntSize_w hWcCS_half)
        (by rw [show I.cOff + I.depth * (I.Wc * (I.CS + 2)) = I.sOff by
              dsimp only [S1Inst.sOff, S1Inst.cntSize]; ring]; exact hsOff_w)).trans
        (by rw [show I.cOff + I.depth * (I.Wc * (I.CS + 2)) = I.sOff by
              dsimp only [S1Inst.sOff, S1Inst.cntSize]; ring]))
      (by
        dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
          hExprCost]
        omega)
  dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
    hExprCost] at hrem8
  have hwm8_lt := (evalMemStmt_props w R A u Dc (by omega) rem7 _ wm7 om wm8 om rem8 hev8
    hwm7_lt).2
  have hk8_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm8 x = wm x :=
    fun x hx hd => (hfr8 x hx (neAddOfOut hd)).trans (hk7_out x hx hd)
  have hsc8 : wm8 dvScore0 = locPtr := (hk8_out dvScore0 (by decide) (by
    dsimp only [dvScore0]
    omega)).trans hSc0
  have hm8_selSize : wm8 (locPtr + s1LocSelSize) = I.selGrid.size :=
    (hfr8 _ (by omega) (by dsimp only [s1LocSelSize, s1LocSOff]; omega)).trans hm7_selSize
  obtain ⟨hl9_sOff, he9_sOff⟩ := hLocStep wm8 s1LocSOff I.sOff (by decide) hsc8 hv8
  obtain ⟨hl9_selSz, he9_selSz⟩ := hLocStep wm8 s1LocSelSize I.selGrid.size (by decide) hsc8
    hm8_selSize
  have hpOff_w : I.pOff < 2 ^ w := by
    have : I.pOff ≤ I.total := by dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff]; omega
    exact hHalf_w _ (lt_of_le_of_lt this (by omega))
  obtain ⟨wm9, rem9, hev9, hrem9, hv9, hfr9⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem8)
      (off := s1LocPOff) (valE := eAdd (loc s1LocSOff) (loc s1LocSelSize))
      (by omega) h200 (dvLt h200) (addOffLt (s := s1LocSize) (by omega)) (by decide)
      ⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), trivial⟩⟩
      hwm8_lt hsc8 ⟨hl9_sOff, hl9_selSz⟩ (evalHExpr_add he9_sOff he9_selSz hpOff_w)
      (by
        dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
          hExprCost]
        omega)
  dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
    hExprCost] at hrem9
  have hwm9_lt := (evalMemStmt_props w R A u Dc (by omega) rem8 _ wm8 om wm9 om rem9 hev9
    hwm8_lt).2
  have hk9_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm9 x = wm x :=
    fun x hx hd => (hfr9 x hx (neAddOfOut hd)).trans (hk8_out x hx hd)
  have hsc9 : wm9 dvScore0 = locPtr := (hk9_out dvScore0 (by decide) (by
    dsimp only [dvScore0]
    omega)).trans hSc0
  have hev8_9 := hMemStmt_seq_eq (by omega) hwm7_lt hev8 hev9
  have hev1_9 : evalMemStmt w R A u Dc (mSeqList hS1CompLayout_h9) wm om rem =
      some (wm9, om, rem9) := by
    change evalMemStmt w R A u Dc (mSeqList (hS1CompLayout_h7_s ++ hS1CompLayout_h89_s))
      wm om rem = _
    exact evalMemStmt_mSeqList_append (by omega) hS1CompLayout_h7_s hS1CompLayout_h89_s
      (by simp [hS1CompLayout_h7_s, hS1CompLayout_h9])
      (by simp [hS1CompLayout_h89_s, hS1CompLayout_h9])
      wm om wm7 om wm9 om rem rem7 rem9 hwm hev17 hev8_9
  have hkeep89 : ∀ off, off ≠ s1LocPOff → off ≠ s1LocSOff →
      wm9 (locPtr + off) = wm7 (locPtr + off) := fun off h9 h8 =>
    (hfr9 _ (by omega) (by omega)).trans (hfr8 _ (by omega) (by omega))
  have hpre9_loc : ∀ off < s1LocSize, off ∉ [s1LocRecSize, s1LocRSS, s1LocRInc, s1LocCOff,
      s1LocSelS, s1LocSelCs, s1LocSelSize, s1LocSOff, s1LocPOff] →
      wm9 (locPtr + off) = wm (locPtr + off) := fun off ho hnot =>
    (hkeep89 off (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h]))).trans
      (hpre7_loc off ho fun h => hnot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h | h <;> simp [h]))
  have hc19 : rem - (500 * w + 4800) ≤ rem9 := sub_le_of_le
    (sub_le_chain (sub_le_chain hrem7 hrem8) hrem9) (by omega)
  exact ⟨wm9, rem9, hev1_9, hc19,
    (hkeep89 s1LocRecSize (by decide) (by decide)).trans hm7_rs,
    (hkeep89 s1LocRSS (by decide) (by decide)).trans hm7_rSS,
    (hkeep89 s1LocRInc (by decide) (by decide)).trans hm7_rInc,
    (hkeep89 s1LocCOff (by decide) (by decide)).trans hm7_cOff,
    (hkeep89 s1LocSelS (by decide) (by decide)).trans hm7_selS,
    (hkeep89 s1LocSelCs (by decide) (by decide)).trans hm7_selCs,
    (hkeep89 s1LocSelSize (by decide) (by decide)).trans hm7_selSize,
    (hfr9 _ (by omega) (by dsimp only [s1LocSOff, s1LocPOff]; omega)).trans hv8,
    hv9, hk9_out, hpre9_loc⟩

private lemma hS1CompLayout_h12 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hOpsW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V))
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (hVS : wm dvS1ValS = valS)
    (hSc0 : wm dvScore0 = locPtr)
    (hHp : wm dvHeap = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
    (hCore :
      let I : S1Inst E.T :=
        { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
          ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
          Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
      wm (locPtr + s1LocNIn) = I.nIn ∧ wm (locPtr + s1LocPayMax) = I.payMax ∧
      wm (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
      wm (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I ∧
      wm (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I ∧
      wm (locPtr + s1LocSupDstOffPtr) =
        locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ∧
      wm (locPtr + s1LocRefOff) = supEndOff N I.v I.a I.ι (S1Inst.refEnd N I.v) ∧
      wm (locPtr + s1LocAgrPtr) =
        wm (locPtr + s1LocDSrcPtr) + wm (locPtr + s1LocDSrcLen) +
          wm (locPtr + s1LocDDstLen) + wm (locPtr + s1LocSSrcLen) + wm (locPtr + s1LocSDstLen) ∧
      wm (locPtr + s1LocAgrPtr) =
        wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) ∧
      wm (locPtr + s1LocAgrLen) =
        ((Finset.univ : Finset (N.E × Bool)).toList.filter fun ep =>
          if ep.2 then N.supDst ep.1 = I.v else N.supSrc ep.1 = I.v).length ∧
      (∀ i : Fin (Fintype.card N.I),
        wm (locPtr + s1LocSize + i.val) = demSrcOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ i : Fin (Fintype.card N.I),
        wm (locPtr + s1LocSize + Fintype.card N.I + i.val) =
          demDstOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm (locPtr + s1LocSize + 2 * Fintype.card N.I + e.val) =
          supSrcOff N I.v I.a I.ι ((eIdx N).symm e)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm (locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E + e.val) =
          supDstOff N I.v I.a I.ι ((eIdx N).symm e)))
    {rem : ℕ} (hrem : 720 * w + 6600 ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    ∃ wm15 rem15,
      evalMemStmt w R A u Dc (mSeqList (hS1CompLayout_h9 ++ hS1CompLayout_m3a_s)) wm om rem =
        some (wm15, om, rem15) ∧
      rem - (720 * w + 6600) ≤ rem15 ∧
      wm15 (locPtr + s1LocRecSize) = I.recSize ∧
      wm15 (locPtr + s1LocRSS) = I.rSS ∧
      wm15 (locPtr + s1LocRInc) = I.rInc ∧
      wm15 (locPtr + s1LocCOff) = I.cOff ∧
      wm15 (locPtr + s1LocSelS) = I.selGrid.S ∧
      wm15 (locPtr + s1LocSelCs) = I.selGrid.cs ∧
      wm15 (locPtr + s1LocSelSize) = I.selGrid.size ∧
      wm15 (locPtr + s1LocSOff) = I.sOff ∧
      wm15 (locPtr + s1LocPOff) = I.pOff ∧
      wm15 (locPtr + s1LocSpay) = I.Spay ∧
      wm15 (locPtr + s1LocPayCs) = E.P.W.bS + 3 ∧
      wm15 (locPtr + s1LocPaySize) = I.paySize ∧
      (∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm15 x = wm x) ∧
      (∀ off < s1LocSize, off ∉ [s1LocRecSize, s1LocRSS, s1LocRInc, s1LocCOff,
        s1LocSelS, s1LocSelCs, s1LocSelSize, s1LocSOff, s1LocPOff, s1LocSpay, s1LocPayCs,
        s1LocPaySize] →
        wm15 (locPtr + off) = wm (locPtr + off)) := by
  intro I
  let nI := Fintype.card N.I; let nE := Fintype.card N.E
  let vv := (Fintype.equivFin N.V).symm v
  have hnE_pos : 1 ≤ nE := Fintype.card_pos_iff.mpr ⟨(N.every_vertex_has_edge vv).choose⟩
  have ha_nz : a ≠ 0 := by
    intro h0; have := (detDepth_eq_zero_iff S E.T a).mpr h0; omega
  have hnI_pos : 1 ≤ nI := by
    have : ∃ i, a i ≠ 0 := by by_contra h; exact ha_nz (funext fun i =>
      by by_contra hi; exact h ⟨i, hi⟩)
    exact Fintype.card_pos_iff.mpr ⟨this.choose⟩
  have h200 : 200 ≤ 2 ^ w := by omega
  have h200L : 200 ≤ locPtr := by omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hLocW : locPtr + s1LocSize < 2 ^ w := by dsimp only [s1LocSize] at hOpsW ⊢; omega
  have hCap : I.total + 64 < 2 ^ (w - 1) :=
    (s1Inst_total_le_cap S E a haLe valS valSep hAdm vv hwc).trans_lt hEO.tot_half
  have hSm : E.P.W.sm + E.P.W.Sm + E.P.W.bs + E.P.W.bS + pickCS (pickConstsOf E.T E.P.W.ib) +
      64 < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hMaxOps_half : s1MaxOps N E.P < 2 ^ (w - 1) := by
    have hpow : 2 * 2 ^ (w - 1) = 2 ^ w := by
      have : w = (w - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    omega
  have hnE_w : nE < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hnI_w : nI < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hRecSize_le : I.recSize ≤ I.total := by
    have h1 : I.recSize ≤ I.depth * I.recSize := Nat.le_mul_of_pos_left _ hDepPos
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff, S1Inst.cOff]
    omega
  have hSel_le : I.selGrid.size ≤ I.total := by
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff]; omega
  have hCnt_le : I.cntSize ≤ I.total := by
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff]; omega
  have hPay_le : I.paySize ≤ I.total := by
    have h1 : I.paySize ≤ 2 * nE * I.paySize := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.nE, nE] at h1 ⊢; omega
  have hPad_le : I.padSize ≤ I.total := by
    have h1 : I.padSize ≤ 2 * nI * I.padSize := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.nI, nI] at h1 ⊢; omega
  have hRecSize_half : I.recSize < 2 ^ (w - 1) := lt_of_le_of_lt hRecSize_le (by omega)
  have hSelS_half : I.selGrid.S < 2 ^ (w - 1) := by
    have h1 : I.selGrid.S ≤ (I.depth + 1) * I.selGrid.S := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (I.depth + 1) * I.selGrid.S ≤ I.selGrid.size := by
      have : 1 ≤ I.selGrid.cs := by dsimp only [GridParams.cs]; omega
      calc (I.depth + 1) * I.selGrid.S
          ≤ (I.depth + 1) * I.selGrid.S + I.P.W.sm := Nat.le_add_right _ _
        _ ≤ ((I.depth + 1) * I.selGrid.S + I.P.W.sm) * I.selGrid.cs :=
          Nat.le_mul_of_pos_right _ this
    omega
  have hSpay_half : I.Spay < 2 ^ (w - 1) := by
    have h1 : I.Spay ≤ (I.depth + 1) * I.Spay := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (I.depth + 1) * I.Spay ≤ I.paySize := by
      have : 1 ≤ E.P.W.bS + 3 := by omega
      calc (I.depth + 1) * I.Spay ≤ (I.depth + 1) * I.Spay + E.P.W.Sm := Nat.le_add_right _ _
        _ ≤ ((I.depth + 1) * I.Spay + E.P.W.Sm) * (E.P.W.bS + 3) :=
          Nat.le_mul_of_pos_right _ this
    omega
  have hWcCS_half : I.Wc * (I.CS + 2) < 2 ^ (w - 1) := by
    have h1 : I.Wc * (I.CS + 2) ≤ I.depth * (I.Wc * (I.CS + 2)) :=
      Nat.le_mul_of_pos_left _ hDepPos
    have h2 : I.depth * (I.Wc * (I.CS + 2)) = I.cntSize := by
      dsimp only [S1Inst.cntSize]; ring
    omega
  have hHalf_w : ∀ a, a < 2 ^ (w - 1) → a < 2 ^ w := fun a ha => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2_w : 2 < 2 ^ w := hHalf_w 2 (calc 2 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega))
  have h3_w : 3 < 2 ^ w := hHalf_w 3 (calc 3 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega))
  have h23_w : 23 < 2 ^ (w - 1) := by
    have : 23 < s1MaxOps N E.P := by dsimp only [s1MaxOps]; omega
    omega
  have hl_PF : wm (basePtr + s1OffPayFinLen) = nE := (s1MemOK_extra hS1).1
  have hl_PG : wm (basePtr + s1OffPayGrdLen) = 2 * nE := (s1MemOK_extra hS1).2.1
  have hl_PO : wm (basePtr + s1OffPadOrdLen) = 2 * nI := (s1MemOK_extra hS1).2.2.1
  have hHdrLt : ∀ off, off < s1HdrSize →
      basePtr + off < 2 ^ w ∧ 200 ≤ basePtr + off ∧
        (basePtr + off < locPtr ∨ locPtr + s1LocSize ≤ basePtr + off) := fun off ho => by
    have : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
      dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  have hTblStep : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1HdrSize →
      (∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm' x = wm x) →
      wm (basePtr + off) = val →
      (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some val := by
    intro wm' off val ho hfr hv
    have ⟨h1, h2, _⟩ := hHdrLt off ho
    exact hLoadTbl_eval (by omega) h1 h2 ((hfr dvTblPtr (by decide) (by
      dsimp only [dvTblPtr]
      omega)).trans hTbl) ((hfr _ (by omega) (by omega)).trans hv)
  have hLocStep : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1LocSize →
      wm' dvScore0 = locPtr → wm' (locPtr + off) = val →
      (eLoad (eAdd (eV dvScore0) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvScore0) (eC off))) = some val := by
    intro wm' off val ho hsc hv
    exact hLoadLoc_eval (by omega) (by omega) (by omega) hsc hv
  let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
  let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
  let nI_E := tbl s1OffNI; let nE_E := tbl s1OffNE
  let smE := tbl s1OffSm; let SME := tbl s1OffSM; let dmE := tbl s1OffDm
  let bjE := tbl s1OffBj; let bsE := tbl s1OffBs; let bSE := tbl s1OffBS
  let CSE := tbl s1OffCS; let recSzE := tbl s1OffRecSize
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨wm9, rem9, hevH, hrem9, hm9_recSize, hm9_rSS, hm9_rInc, hm9_cOff, hm9_selS,
      hm9_selCs, hm9_selSize, hm9_sOff, hm9_pOff, hk9_out, hpre9_loc⟩ :=
    hS1CompLayout_head S E hw hBase200 hLoc200 hOpsW hEO (om := om) (rem := rem)
      hwm hS1 hTbl a haLe hDepPos valS valSep hAdm hwc v hDep hWc hVS hSc0 hHp hCore (by omega)
  have hwm9_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm9 om rem9 hevH hwm).2
  have hsc9 : wm9 dvScore0 = locPtr :=
    (hk9_out dvScore0 (by decide) (by dsimp only [dvScore0]; omega)).trans hSc0
  have hm9_pm : wm9 (locPtr + s1LocPayMax) = I.payMax :=
    (hpre9_loc s1LocPayMax (by decide) (by decide)).trans hCore.2.1
  obtain ⟨hl10_pm, he10_pm⟩ := hLocStep wm9 s1LocPayMax I.payMax (by decide) hsc9 hm9_pm
  obtain ⟨hl10_SM, he10_SM⟩ := hTblStep wm9 s1OffSM E.P.W.Sm (by decide) hk9_out hS1.hdr_SM
  have hSpay_w : I.Spay < 2 ^ w := hHalf_w _ hSpay_half
  obtain ⟨wm10, rem10, hev10, hrem10, hv10, hfr10⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem9)
      (off := s1LocSpay) (valE := eAdd (loc s1LocPayMax) (eAdd SME (eC 1)))
      (by omega) h200 (dvLt h200) (addOffLt (s := s1LocSize) (by omega)) (by decide)
      ⟨⟨(dv200 h200), trivial⟩, ⟨⟨(dv200 h200), trivial⟩, trivial⟩⟩
      hwm9_lt hsc9 ⟨hl10_pm, ⟨hl10_SM, trivial⟩⟩
      (evalHExpr_add he10_pm
        (evalHExpr_add he10_SM (emit_eC h1_w) (hHalf_w _ (by omega))) hSpay_w)
      (by
        dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
          hExprCost]
        omega)
  dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
    hExprCost] at hrem10
  have hwm10_lt := (evalMemStmt_props w R A u Dc (by omega) rem9 _ wm9 om wm10 om rem10 hev10
    hwm9_lt).2
  have hk10_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm10 x = wm x :=
    fun x hx hd => (hfr10 x hx (neAddOfOut hd)).trans (hk9_out x hx hd)
  have hsc10 : wm10 dvScore0 = locPtr := (hk10_out dvScore0 (by decide) (by
    dsimp only [dvScore0]
    omega)).trans hSc0
  obtain ⟨hl11_bS, he11_bS⟩ := hTblStep wm10 s1OffBS E.P.W.bS (by decide) hk10_out hS1.hdr_bS
  have hpayCs_w : E.P.W.bS + 3 < 2 ^ w := hHalf_w _ (by omega)
  obtain ⟨wm11, rem11, hev11, hrem11, hv11, hfr11⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem10)
      (off := s1LocPayCs) (valE := eAdd bSE (eC 3)) (by omega) h200 (dvLt h200)
      (addOffLt (s := s1LocSize) (by omega)) (by decide)
      ⟨⟨(dv200 h200), trivial⟩, trivial⟩
      hwm10_lt hsc10 ⟨hl11_bS, trivial⟩
      (evalHExpr_add he11_bS (by simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h3_w]) hpayCs_w)
      (by
        dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
          hExprCost]
        omega)
  dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
    hExprCost] at hrem11
  have hwm11_lt := (evalMemStmt_props w R A u Dc (by omega) rem10 _ wm10 om wm11 om rem11 hev11
    hwm10_lt).2
  have hk11_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm11 x = wm x :=
    fun x hx hd => (hfr11 x hx (neAddOfOut hd)).trans (hk10_out x hx hd)
  have hsc11 : wm11 dvScore0 = locPtr := (hk11_out dvScore0 (by decide) (by
    dsimp only [dvScore0]
    omega)).trans hSc0
  have hm11_Spay : wm11 (locPtr + s1LocSpay) = I.Spay :=
    (hfr11 _ (by omega) (by dsimp only [s1LocSpay, s1LocPayCs]; omega)).trans hv10
  obtain ⟨hl12_Spay, he12_Spay⟩ := hLocStep wm11 s1LocSpay I.Spay (by decide) hsc11 hm11_Spay
  obtain ⟨hl12_payCs, he12_payCs⟩ := hLocStep wm11 s1LocPayCs (E.P.W.bS + 3) (by decide) hsc11
    hv11
  obtain ⟨hl12_SM, he12_SM⟩ := hTblStep wm11 s1OffSM E.P.W.Sm (by decide) hk11_out hS1.hdr_SM
  have hm11_dep : wm11 dvS1Depth = I.depth :=
    (hk11_out dvS1Depth (by decide) (by dsimp only [dvS1Depth]; omega)).trans hDep
  have hpaySize_w : I.paySize < 2 ^ w := hHalf_w _ (lt_of_le_of_lt hPay_le (by omega))
  have hdp_w : (I.depth + 1) * I.Spay < 2 ^ w := by
    have : 1 ≤ E.P.W.bS + 3 := by omega
    have h1 : (I.depth + 1) * I.Spay ≤ I.paySize := by
      calc (I.depth + 1) * I.Spay ≤ (I.depth + 1) * I.Spay + E.P.W.Sm := Nat.le_add_right _ _
        _ ≤ ((I.depth + 1) * I.Spay + E.P.W.Sm) * (E.P.W.bS + 3) :=
          Nat.le_mul_of_pos_right _ this
    omega
  obtain ⟨wm12, rem12, hev12, hrem12, hv12, hfr12⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem11)
      (off := s1LocPaySize) (valE := eMul (eAdd (eMul (eAdd (eV dvS1Depth) (eC
      1)) (loc s1LocSpay)) SME) (loc s1LocPayCs)) (by omega) h200 (dvLt h200) (addOffLt (s
      := s1LocSize) (by omega)) (by decide)
      ⟨⟨⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), trivial⟩⟩,
        ⟨(dv200 h200), trivial⟩⟩, ⟨(dv200 h200), trivial⟩⟩
      hwm11_lt hsc11 ⟨⟨⟨⟨trivial, trivial⟩, hl12_Spay⟩, hl12_SM⟩, hl12_payCs⟩
      (evalHExpr_mul (evalHExpr_add (evalHExpr_mul
        (evalHExpr_add (emit_eV hm11_dep) (emit_eC h1_w) (by
          have h1 : 1 ≤ I.Spay := by dsimp only [S1Inst.Spay]; omega
          have h2 : I.depth + 1 ≤ (I.depth + 1) * I.Spay := Nat.le_mul_of_pos_right _ h1; omega))
        he12_Spay hdp_w hSpay_half) he12_SM (by
          have h1 : (I.depth + 1) * I.Spay + E.P.W.Sm ≤ I.paySize :=
            Nat.le_mul_of_pos_right _ (by omega : 1 ≤ E.P.W.bS + 3); omega))
        he12_payCs hpaySize_w (by omega))
      (by
        dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
          hExprCost]
        omega)
  dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
    hExprCost] at hrem12
  have hwm12_lt := (evalMemStmt_props w R A u Dc (by omega) rem11 _ wm11 om wm12 om rem12 hev12
    hwm11_lt).2
  have hk12_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm12 x = wm x :=
    fun x hx hd => (hfr12 x hx (neAddOfOut hd)).trans (hk11_out x hx hd)
  have hsc12 : wm12 dvScore0 = locPtr := (hk12_out dvScore0 (by decide) (by
    dsimp only [dvScore0]
    omega)).trans hSc0
  have hm12_pOff : wm12 (locPtr + s1LocPOff) = I.pOff :=
    (hfr12 _ (by omega) (by dsimp only [s1LocPOff, s1LocPaySize]; omega)).trans
      ((hfr11 _ (by omega) (by dsimp only [s1LocPOff, s1LocPayCs]; omega)).trans
        ((hfr10 _ (by omega) (by dsimp only [s1LocPOff, s1LocSpay]; omega)).trans hm9_pOff))
  have hev11_12 := hMemStmt_seq_eq (by omega) hwm10_lt hev11 hev12
  have hev10_12 := hMemStmt_seq_eq (by omega) hwm9_lt hev10 hev11_12
  have hev1_12 := evalMemStmt_mSeqList_append (by omega) hS1CompLayout_h9 hS1CompLayout_m3a_s
    (by simp [hS1CompLayout_h9]) (by simp [hS1CompLayout_m3a_s, hS1CompLayout_t12])
    wm om wm9 om wm12 om rem rem9 rem12 hwm hevH hev10_12
  have hk1012 : ∀ off, off ≠ s1LocPaySize → off ≠ s1LocPayCs → off ≠ s1LocSpay →
      wm12 (locPtr + off) = wm9 (locPtr + off) := fun off h3 h2 h1 =>
    (hfr12 _ (by omega) (by omega)).trans ((hfr11 _ (by omega) (by omega)).trans
      (hfr10 _ (by omega) (by omega)))
  have hc12 : rem - (720 * w + 6600) ≤ rem12 := sub_le_of_le
    (sub_le_chain (sub_le_chain (sub_le_chain hrem9 hrem10) hrem11) hrem12) (by omega)
  exact ⟨wm12, rem12, hev1_12, hc12,
    (hk1012 _ (by decide) (by decide) (by decide)).trans hm9_recSize,
    (hk1012 _ (by decide) (by decide) (by decide)).trans hm9_rSS,
    (hk1012 _ (by decide) (by decide) (by decide)).trans hm9_rInc,
    (hk1012 _ (by decide) (by decide) (by decide)).trans hm9_cOff,
    (hk1012 _ (by decide) (by decide) (by decide)).trans hm9_selS,
    (hk1012 _ (by decide) (by decide) (by decide)).trans hm9_selCs,
    (hk1012 _ (by decide) (by decide) (by decide)).trans hm9_selSize,
    (hk1012 _ (by decide) (by decide) (by decide)).trans hm9_sOff,
    (hk1012 _ (by decide) (by decide) (by decide)).trans hm9_pOff,
    (hfr12 _ (by omega) (by dsimp only [s1LocSpay, s1LocPaySize]; omega)).trans
      ((hfr11 _ (by omega) (by dsimp only [s1LocSpay, s1LocPayCs]; omega)).trans hv10),
    (hfr12 _ (by omega) (by dsimp only [s1LocPayCs, s1LocPaySize]; omega)).trans hv11,
    hv12, hk12_out, fun off ho hnot =>
      (hk1012 off (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h]))
        (fun h => hnot (by simp [h]))).trans (hpre9_loc off ho fun h => hnot (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h | h | h | h | h | h <;> simp [h]))⟩

private lemma hS1CompLayout_h15 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hOpsW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V))
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (hVS : wm dvS1ValS = valS)
    (hSc0 : wm dvScore0 = locPtr)
    (hHp : wm dvHeap = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
    (hCore :
      let I : S1Inst E.T :=
        { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
          ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
          Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
      wm (locPtr + s1LocNIn) = I.nIn ∧ wm (locPtr + s1LocPayMax) = I.payMax ∧
      wm (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
      wm (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I ∧
      wm (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I ∧
      wm (locPtr + s1LocSupDstOffPtr) =
        locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ∧
      wm (locPtr + s1LocRefOff) = supEndOff N I.v I.a I.ι (S1Inst.refEnd N I.v) ∧
      wm (locPtr + s1LocAgrPtr) =
        wm (locPtr + s1LocDSrcPtr) + wm (locPtr + s1LocDSrcLen) +
          wm (locPtr + s1LocDDstLen) + wm (locPtr + s1LocSSrcLen) + wm (locPtr + s1LocSDstLen) ∧
      wm (locPtr + s1LocAgrPtr) =
        wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) ∧
      wm (locPtr + s1LocAgrLen) =
        ((Finset.univ : Finset (N.E × Bool)).toList.filter fun ep =>
          if ep.2 then N.supDst ep.1 = I.v else N.supSrc ep.1 = I.v).length ∧
      (∀ i : Fin (Fintype.card N.I),
        wm (locPtr + s1LocSize + i.val) = demSrcOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ i : Fin (Fintype.card N.I),
        wm (locPtr + s1LocSize + Fintype.card N.I + i.val) =
          demDstOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm (locPtr + s1LocSize + 2 * Fintype.card N.I + e.val) =
          supSrcOff N I.v I.a I.ι ((eIdx N).symm e)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm (locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E + e.val) =
          supDstOff N I.v I.a I.ι ((eIdx N).symm e)))
    {rem : ℕ} (hrem : 1100 * w + 8800 ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    ∃ wm15 rem15,
      evalMemStmt w R A u Dc (mSeqList (hS1CompLayout_h9 ++ hS1CompLayout_m6_s)) wm om rem =
        some (wm15, om, rem15) ∧
      rem - (1100 * w + 8800) ≤ rem15 ∧
      wm15 (locPtr + s1LocRecSize) = I.recSize ∧
      wm15 (locPtr + s1LocRSS) = I.rSS ∧
      wm15 (locPtr + s1LocRInc) = I.rInc ∧
      wm15 (locPtr + s1LocCOff) = I.cOff ∧
      wm15 (locPtr + s1LocSelS) = I.selGrid.S ∧
      wm15 (locPtr + s1LocSelCs) = I.selGrid.cs ∧
      wm15 (locPtr + s1LocSelSize) = I.selGrid.size ∧
      wm15 (locPtr + s1LocSOff) = I.sOff ∧
      wm15 (locPtr + s1LocPOff) = I.pOff ∧
      wm15 (locPtr + s1LocSpay) = I.Spay ∧
      wm15 (locPtr + s1LocPayCs) = E.P.W.bS + 3 ∧
      wm15 (locPtr + s1LocPaySize) = I.paySize ∧
      wm15 (locPtr + s1LocDOff) = I.dOff ∧
      wm15 (locPtr + s1LocPadSize) = I.padSize ∧
      wm15 (locPtr + s1LocZOff) = I.zOff ∧
      (∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm15 x = wm x) ∧
      (∀ off < s1LocSize, off ∉ [s1LocRecSize, s1LocRSS, s1LocRInc, s1LocCOff,
        s1LocSelS, s1LocSelCs, s1LocSelSize, s1LocSOff, s1LocPOff, s1LocSpay, s1LocPayCs,
        s1LocPaySize, s1LocDOff, s1LocPadSize, s1LocZOff] →
        wm15 (locPtr + off) = wm (locPtr + off)) := by
  intro I
  let nI := Fintype.card N.I; let nE := Fintype.card N.E
  let vv := (Fintype.equivFin N.V).symm v
  have hnE_pos : 1 ≤ nE := Fintype.card_pos_iff.mpr ⟨(N.every_vertex_has_edge vv).choose⟩
  have ha_nz : a ≠ 0 := by
    intro h0; have := (detDepth_eq_zero_iff S E.T a).mpr h0; omega
  have hnI_pos : 1 ≤ nI := by
    have : ∃ i, a i ≠ 0 := by by_contra h; exact ha_nz (funext fun i =>
      by by_contra hi; exact h ⟨i, hi⟩)
    exact Fintype.card_pos_iff.mpr ⟨this.choose⟩
  have h200 : 200 ≤ 2 ^ w := by omega
  have h200L : 200 ≤ locPtr := by omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hLocW : locPtr + s1LocSize < 2 ^ w := by dsimp only [s1LocSize] at hOpsW ⊢; omega
  have hCap : I.total + 64 < 2 ^ (w - 1) :=
    (s1Inst_total_le_cap S E a haLe valS valSep hAdm vv hwc).trans_lt hEO.tot_half
  have hSm : E.P.W.sm + E.P.W.Sm + E.P.W.bs + E.P.W.bS + pickCS (pickConstsOf E.T E.P.W.ib) +
      64 < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hMaxOps_half : s1MaxOps N E.P < 2 ^ (w - 1) := by
    have hpow : 2 * 2 ^ (w - 1) = 2 ^ w := by
      have : w = (w - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    omega
  have hnE_w : nE < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hnI_w : nI < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hRecSize_le : I.recSize ≤ I.total := by
    have h1 : I.recSize ≤ I.depth * I.recSize := Nat.le_mul_of_pos_left _ hDepPos
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff, S1Inst.cOff]
    omega
  have hSel_le : I.selGrid.size ≤ I.total := by
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff]; omega
  have hCnt_le : I.cntSize ≤ I.total := by
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff]; omega
  have hPay_le : I.paySize ≤ I.total := by
    have h1 : I.paySize ≤ 2 * nE * I.paySize := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.nE, nE] at h1 ⊢; omega
  have hPad_le : I.padSize ≤ I.total := by
    have h1 : I.padSize ≤ 2 * nI * I.padSize := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.nI, nI] at h1 ⊢; omega
  have hRecSize_half : I.recSize < 2 ^ (w - 1) := lt_of_le_of_lt hRecSize_le (by omega)
  have hSelS_half : I.selGrid.S < 2 ^ (w - 1) := by
    have h1 : I.selGrid.S ≤ (I.depth + 1) * I.selGrid.S := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (I.depth + 1) * I.selGrid.S ≤ I.selGrid.size := by
      have : 1 ≤ I.selGrid.cs := by dsimp only [GridParams.cs]; omega
      calc (I.depth + 1) * I.selGrid.S
          ≤ (I.depth + 1) * I.selGrid.S + I.P.W.sm := Nat.le_add_right _ _
        _ ≤ ((I.depth + 1) * I.selGrid.S + I.P.W.sm) * I.selGrid.cs :=
          Nat.le_mul_of_pos_right _ this
    omega
  have hSpay_half : I.Spay < 2 ^ (w - 1) := by
    have h1 : I.Spay ≤ (I.depth + 1) * I.Spay := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (I.depth + 1) * I.Spay ≤ I.paySize := by
      have : 1 ≤ E.P.W.bS + 3 := by omega
      calc (I.depth + 1) * I.Spay ≤ (I.depth + 1) * I.Spay + E.P.W.Sm := Nat.le_add_right _ _
        _ ≤ ((I.depth + 1) * I.Spay + E.P.W.Sm) * (E.P.W.bS + 3) :=
          Nat.le_mul_of_pos_right _ this
    omega
  have hWcCS_half : I.Wc * (I.CS + 2) < 2 ^ (w - 1) := by
    have h1 : I.Wc * (I.CS + 2) ≤ I.depth * (I.Wc * (I.CS + 2)) :=
      Nat.le_mul_of_pos_left _ hDepPos
    have h2 : I.depth * (I.Wc * (I.CS + 2)) = I.cntSize := by
      dsimp only [S1Inst.cntSize]; ring
    omega
  have hHalf_w : ∀ a, a < 2 ^ (w - 1) → a < 2 ^ w := fun a ha => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2_w : 2 < 2 ^ w := hHalf_w 2 (calc 2 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega))
  have h3_w : 3 < 2 ^ w := hHalf_w 3 (calc 3 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega))
  have h23_w : 23 < 2 ^ (w - 1) := by
    have : 23 < s1MaxOps N E.P := by dsimp only [s1MaxOps]; omega
    omega
  have hl_PF : wm (basePtr + s1OffPayFinLen) = nE := (s1MemOK_extra hS1).1
  have hl_PG : wm (basePtr + s1OffPayGrdLen) = 2 * nE := (s1MemOK_extra hS1).2.1
  have hl_PO : wm (basePtr + s1OffPadOrdLen) = 2 * nI := (s1MemOK_extra hS1).2.2.1
  have hHdrLt : ∀ off, off < s1HdrSize →
      basePtr + off < 2 ^ w ∧ 200 ≤ basePtr + off ∧
        (basePtr + off < locPtr ∨ locPtr + s1LocSize ≤ basePtr + off) := fun off ho => by
    have : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
      dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  have hTblStep : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1HdrSize →
      (∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm' x = wm x) →
      wm (basePtr + off) = val →
      (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some val := by
    intro wm' off val ho hfr hv
    have ⟨h1, h2, _⟩ := hHdrLt off ho
    exact hLoadTbl_eval (by omega) h1 h2 ((hfr dvTblPtr (by decide) (by
      dsimp only [dvTblPtr]
      omega)).trans hTbl) ((hfr _ (by omega) (by omega)).trans hv)
  have hLocStep : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1LocSize →
      wm' dvScore0 = locPtr → wm' (locPtr + off) = val →
      (eLoad (eAdd (eV dvScore0) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvScore0) (eC off))) = some val := by
    intro wm' off val ho hsc hv
    exact hLoadLoc_eval (by omega) (by omega) (by omega) hsc hv
  let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
  let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
  let nI_E := tbl s1OffNI; let nE_E := tbl s1OffNE
  let smE := tbl s1OffSm; let SME := tbl s1OffSM; let dmE := tbl s1OffDm
  let bjE := tbl s1OffBj; let bsE := tbl s1OffBs; let bSE := tbl s1OffBS
  let CSE := tbl s1OffCS; let recSzE := tbl s1OffRecSize
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨wm12, rem12, hev1_12, hrem12, hm12_recSize, hm12_rSS, hm12_rInc, hm12_cOff, hm12_selS,
      hm12_selCs, hm12_selSize, hm12_sOff, hm12_pOff, hm12_spay, hm12_payCs, hv12, hk12_out,
      hpre12_loc⟩ :=
    hS1CompLayout_h12 S E hw hBase200 hLoc200 hOpsW hEO (om := om) (rem := rem)
      hwm hS1 hTbl a haLe hDepPos valS valSep hAdm hwc v hDep hWc hVS hSc0 hHp hCore (by omega)
  have hwm12_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm12 om rem12 hev1_12 hwm).2
  have hsc12 : wm12 dvScore0 = locPtr :=
    (hk12_out dvScore0 (by decide) (by dsimp only [dvScore0]; omega)).trans hSc0
  obtain ⟨hl13_pOff, he13_pOff⟩ := hLocStep wm12 s1LocPOff I.pOff (by decide) hsc12 hm12_pOff
  obtain ⟨hl13_nE, he13_nE⟩ := hTblStep wm12 s1OffNE nE (by decide) hk12_out hS1.hdr_nE
  obtain ⟨hl13_paySz, he13_paySz⟩ := hLocStep wm12 s1LocPaySize I.paySize (by decide) hsc12 hv12
  have hdOff_w : I.dOff < 2 ^ w := by
    have : I.dOff ≤ I.total := by dsimp only [S1Inst.total, S1Inst.zOff]; omega
    exact hHalf_w _ (lt_of_le_of_lt this (by omega))
  have hnEp_w : nE * I.paySize < 2 ^ w := by
    have : nE * I.paySize ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.nE, nE]
      rw [Nat.mul_assoc]; omega
    exact hHalf_w _ (lt_of_le_of_lt this (by omega))
  have h2nEp_w : 2 * (nE * I.paySize) < 2 ^ w := by
    have : 2 * (nE * I.paySize) ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.nE, nE]
      rw [Nat.mul_assoc]; omega
    exact hHalf_w _ (lt_of_le_of_lt this (by omega))
  have hpaySize_half : I.paySize < 2 ^ (w - 1) := lt_of_le_of_lt hPay_le (by omega)
  have hnEp_half : nE * I.paySize < 2 ^ (w - 1) := by
    have : nE * I.paySize ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.nE, nE]
      rw [Nat.mul_assoc]; omega
    omega
  obtain ⟨wm13, rem13, hev13, hrem13, hv13, hfr13⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem12)
      (off := s1LocDOff) (valE := eAdd (loc s1LocPOff) (eMul (eC 2) (eMul nE_E
      (loc s1LocPaySize)))) (val := I.dOff) (by omega) h200 (dvLt h200) (addOffLt (s := s1LocSize)
        (by omega))
      (by decide)
      ⟨⟨(dv200 h200), trivial⟩, ⟨trivial, ⟨⟨(dv200 h200), trivial⟩,
        ⟨(dv200 h200), trivial⟩⟩⟩⟩
      hwm12_lt hsc12 ⟨hl13_pOff, ⟨trivial, ⟨hl13_nE, hl13_paySz⟩⟩⟩
      (by
        rw [show I.dOff = I.pOff + 2 * (nE * I.paySize) by
          dsimp only [S1Inst.dOff, S1Inst.nE, nE]; ring]
        exact evalHExpr_add he13_pOff (evalHExpr_mul (emit_eC h2_w)
          (evalHExpr_mul he13_nE he13_paySz hnEp_w hpaySize_half) h2nEp_w hnEp_half)
          (by rw [show I.pOff + 2 * (nE * I.paySize) = I.dOff
            by dsimp only [S1Inst.dOff, S1Inst.nE, nE]; ring]; exact hdOff_w))
      (by
        dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
          hExprCost]
        omega)
  dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
    hExprCost] at hrem13
  have hwm13_lt := (evalMemStmt_props w R A u Dc (by omega) rem12 _ wm12 om wm13 om rem13 hev13
    hwm12_lt).2
  have hk13_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm13 x = wm x :=
    fun x hx hd => (hfr13 x hx (neAddOfOut hd)).trans (hk12_out x hx hd)
  have hsc13 : wm13 dvScore0 = locPtr := (hk13_out dvScore0 (by decide) (by
    dsimp only [dvScore0]
    omega)).trans hSc0
  obtain ⟨hl14_dm, he14_dm⟩ := hTblStep wm13 s1OffDm E.P.W.dm (by decide) hk13_out hS1.hdr_dm
  have hm13_dep : wm13 dvS1Depth = I.depth :=
    (hk13_out dvS1Depth (by decide) (by dsimp only [dvS1Depth]; omega)).trans hDep
  have hpadSize_w : I.padSize < 2 ^ w := hHalf_w _ (lt_of_le_of_lt hPad_le (by omega))
  have hdm_half : E.P.W.dm < 2 ^ (w - 1) := by
    have : E.P.W.dm ≤ I.padSize := by
      dsimp only [S1Inst.padSize]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨wm14, rem14, hev14, hrem14, hv14, hfr14⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem13)
      (off := s1LocPadSize) (valE := eMul (eAdd (eV dvS1Depth) (eC 1)) dmE)
      (by omega) h200 (dvLt h200) (addOffLt (s := s1LocSize) (by omega)) (by decide)
      ⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), trivial⟩⟩
      hwm13_lt hsc13 ⟨⟨trivial, trivial⟩, hl14_dm⟩
      (evalHExpr_mul (evalHExpr_add (emit_eV hm13_dep) (emit_eC h1_w)
        (by
          have h1 : 1 ≤ I.selGrid.S := by dsimp only [S1Inst.selGrid, I]; omega
          have h2 : 1 ≤ I.selGrid.cs := by dsimp only [GridParams.cs, S1Inst.selGrid, I]; omega
          have h3 : I.depth + 1 ≤ I.selGrid.size := by
            calc I.depth + 1 ≤ (I.depth + 1) * I.selGrid.S := Nat.le_mul_of_pos_right _ h1
              _ ≤ (I.depth + 1) * I.selGrid.S + I.selGrid.smax := Nat.le_add_right _ _
              _ ≤ ((I.depth + 1) * I.selGrid.S + I.selGrid.smax) * I.selGrid.cs :=
                Nat.le_mul_of_pos_right _ h2
              _ = I.selGrid.size := rfl
          exact hHalf_w _ (lt_of_le_of_lt (h3.trans hSel_le) (by omega))))
        he14_dm hpadSize_w hdm_half)
      (by
        dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
          hExprCost]
        omega)
  dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
    hExprCost] at hrem14
  have hwm14_lt := (evalMemStmt_props w R A u Dc (by omega) rem13 _ wm13 om wm14 om rem14 hev14
    hwm13_lt).2
  have hk14_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm14 x = wm x :=
    fun x hx hd => (hfr14 x hx (neAddOfOut hd)).trans (hk13_out x hx hd)
  have hsc14 : wm14 dvScore0 = locPtr := (hk14_out dvScore0 (by decide) (by
    dsimp only [dvScore0]
    omega)).trans hSc0
  have hm14_dOff : wm14 (locPtr + s1LocDOff) = I.dOff :=
    (hfr14 _ (by omega) (by dsimp only [s1LocDOff, s1LocPadSize]; omega)).trans hv13
  obtain ⟨hl15_dOff, he15_dOff⟩ := hLocStep wm14 s1LocDOff I.dOff (by decide) hsc14 hm14_dOff
  obtain ⟨hl15_nI, he15_nI⟩ := hTblStep wm14 s1OffNI nI (by decide) hk14_out hS1.hdr_nI
  obtain ⟨hl15_padSz, he15_padSz⟩ := hLocStep wm14 s1LocPadSize I.padSize (by decide) hsc14 hv14
  have hzOff_w : I.zOff < 2 ^ w := by
    have : I.zOff ≤ I.total := by dsimp only [S1Inst.total]; omega
    exact hHalf_w _ (lt_of_le_of_lt this (by omega))
  have hnIp_w : nI * I.padSize < 2 ^ w := by
    have : nI * I.padSize ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.nI, nI]
      rw [Nat.mul_assoc]; omega
    exact hHalf_w _ (lt_of_le_of_lt this (by omega))
  have h2nIp_w : 2 * (nI * I.padSize) < 2 ^ w := by
    have : 2 * (nI * I.padSize) ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.nI, nI]
      rw [Nat.mul_assoc]; omega
    exact hHalf_w _ (lt_of_le_of_lt this (by omega))
  have hpadSize_half : I.padSize < 2 ^ (w - 1) := lt_of_le_of_lt hPad_le (by omega)
  have hnIp_half : nI * I.padSize < 2 ^ (w - 1) := by
    have : nI * I.padSize ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.nI, nI]
      rw [Nat.mul_assoc]; omega
    omega
  obtain ⟨wm15, rem15, hev15, hrem15, hv15, hfr15⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem14)
      (off := s1LocZOff) (valE := eAdd (loc s1LocDOff) (eMul (eC 2) (eMul nI_E
      (loc s1LocPadSize)))) (val := I.zOff) (by omega) h200 (dvLt h200) (addOffLt (s := s1LocSize)
        (by omega))
      (by decide)
      ⟨⟨(dv200 h200), trivial⟩, ⟨trivial, ⟨⟨(dv200 h200), trivial⟩,
        ⟨(dv200 h200), trivial⟩⟩⟩⟩
      hwm14_lt hsc14 ⟨hl15_dOff, ⟨trivial, ⟨hl15_nI, hl15_padSz⟩⟩⟩
      (by
        rw [show I.zOff = I.dOff + 2 * (nI * I.padSize) by
          dsimp only [S1Inst.zOff, S1Inst.nI, nI]; ring]
        exact evalHExpr_add he15_dOff (evalHExpr_mul (emit_eC h2_w)
          (evalHExpr_mul he15_nI he15_padSz hnIp_w hpadSize_half) h2nIp_w hnIp_half)
          (by rw [show I.dOff + 2 * (nI * I.padSize) = I.zOff
            by dsimp only [S1Inst.zOff, S1Inst.nI, nI]; ring]; exact hzOff_w))
      (by
        dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
          hExprCost]
        omega)
  dsimp only [tbl, loc, nI_E, nE_E, smE, SME, dmE, bjE, bsE, bSE, CSE, recSzE,
    hExprCost] at hrem15
  have hwm15_lt := (evalMemStmt_props w R A u Dc (by omega) rem14 _ wm14 om wm15 om rem15 hev15
    hwm14_lt).2
  have hk15_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm15 x = wm x :=
    fun x hx hd => (hfr15 x hx (neAddOfOut hd)).trans (hk14_out x hx hd)
  have hsc15 : wm15 dvScore0 = locPtr := (hk15_out dvScore0 (by decide) (by
    dsimp only [dvScore0]
    omega)).trans hSc0
  have hk1315 : ∀ off, off ≠ s1LocZOff → off ≠ s1LocPadSize → off ≠ s1LocDOff →
      wm15 (locPtr + off) = wm12 (locPtr + off) := fun off h6 h5 h4 =>
    (hfr15 _ (by omega) (by omega)).trans ((hfr14 _ (by omega) (by omega)).trans
      (hfr13 _ (by omega) (by omega)))
  have hpre15_loc : ∀ off < s1LocSize, off ∉ [s1LocRecSize, s1LocRSS, s1LocRInc, s1LocCOff,
      s1LocSelS, s1LocSelCs, s1LocSelSize, s1LocSOff, s1LocPOff, s1LocSpay, s1LocPayCs,
      s1LocPaySize, s1LocDOff, s1LocPadSize, s1LocZOff] →
      wm15 (locPtr + off) = wm (locPtr + off) := fun off ho hnot =>
    (hk1315 off (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h]))
      (fun h => hnot (by simp [h]))).trans (hpre12_loc off ho fun h => hnot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]))
  have hev14_15 := hMemStmt_seq_eq (by omega) hwm13_lt hev14 hev15
  have hev13_15 := hMemStmt_seq_eq (by omega) hwm12_lt hev13 hev14_15
  have hev1_15 : evalMemStmt w R A u Dc
      (mSeqList (hS1CompLayout_h9 ++ hS1CompLayout_m6_s)) wm om rem = some (wm15, om, rem15) := by
    change evalMemStmt w R A u Dc
      (mSeqList ((hS1CompLayout_h9 ++ hS1CompLayout_m3a_s) ++ hS1CompLayout_m3b_s))
      wm om rem = _
    exact evalMemStmt_mSeqList_append (by omega) (hS1CompLayout_h9 ++ hS1CompLayout_m3a_s)
      hS1CompLayout_m3b_s (by simp [hS1CompLayout_h9])
      (by simp [hS1CompLayout_m3b_s, hS1CompLayout_t12])
      wm om wm12 om wm15 om rem rem12 rem15 hwm hev1_12 hev13_15
  have hc15 : rem - (1100 * w + 8800) ≤ rem15 := sub_le_of_le
    (sub_le_chain (sub_le_chain (sub_le_chain hrem12 hrem13) hrem14) hrem15) (by omega)
  exact ⟨wm15, rem15, hev1_15, hc15,
    (hk1315 _ (by decide) (by decide) (by decide)).trans hm12_recSize,
    (hk1315 _ (by decide) (by decide) (by decide)).trans hm12_rSS,
    (hk1315 _ (by decide) (by decide) (by decide)).trans hm12_rInc,
    (hk1315 _ (by decide) (by decide) (by decide)).trans hm12_cOff,
    (hk1315 _ (by decide) (by decide) (by decide)).trans hm12_selS,
    (hk1315 _ (by decide) (by decide) (by decide)).trans hm12_selCs,
    (hk1315 _ (by decide) (by decide) (by decide)).trans hm12_selSize,
    (hk1315 _ (by decide) (by decide) (by decide)).trans hm12_sOff,
    (hk1315 _ (by decide) (by decide) (by decide)).trans hm12_pOff,
    (hk1315 _ (by decide) (by decide) (by decide)).trans hm12_spay,
    (hk1315 _ (by decide) (by decide) (by decide)).trans hm12_payCs,
    (hk1315 _ (by decide) (by decide) (by decide)).trans hv12,
    (hfr15 _ (by omega) (by dsimp only [s1LocDOff, s1LocZOff]; omega)).trans
      ((hfr14 _ (by omega) (by dsimp only [s1LocDOff, s1LocPadSize]; omega)).trans hv13),
    (hfr15 _ (by omega) (by dsimp only [s1LocPadSize, s1LocZOff]; omega)).trans hv14,
    hv15, hk15_out, hpre15_loc⟩

private lemma he18_bounds {w nE nI sm Sm m : ℕ}
    (hmo : m = 23 + (nE + (2 * nE + (2 * (2 * nI) + (sm + (2 * nE) * (Sm + 11))))))
    (hm : m < 2 ^ (w - 1)) (hsm : sm + Sm + 64 < 2 ^ (w - 1))
    (hpow : 2 * 2 ^ (w - 1) = 2 ^ w) :
    2 * (2 * nI) < 2 ^ w ∧ 2 * nI < 2 ^ (w - 1) ∧ Sm + 11 < 2 ^ w ∧ Sm + 11 < 2 ^ (w - 1) ∧
    sm + (2 * nE) * (Sm + 11) < 2 ^ w ∧ 2 * (2 * nI) + (sm + (2 * nE) * (Sm + 11)) < 2 ^ w ∧
    2 * nE + (2 * (2 * nI) + (sm + (2 * nE) * (Sm + 11))) < 2 ^ w ∧
    nE + (2 * nE + (2 * (2 * nI) + (sm + (2 * nE) * (Sm + 11)))) < 2 ^ w ∧
    m < 2 ^ w := by
  omega

private lemma lay_wm18_cost_le (w : ℕ) :
    hExprCost w
      (eAdd (eC 23) (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayFinLen)))
        (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayGrdLen)))
          (eAdd (eMul (eC 2) (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdLen))))
            (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffSm)))
              (eMul (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayGrdLen)))
                (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffSM))) (eC 11)))))))) + 24 ≤
    200 * w + 1500 := by
  dsimp only [hExprCost]; omega

private lemma hS1CompLayout_step18 {w R A u : ℕ} {Dc wm17 om : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w) {basePtr nE nI sm Sm m : ℕ} (hBase200 : 200 ≤ basePtr)
    (hHdrW : ∀ off < s1HdrSize, basePtr + off < 2 ^ w)
    (hmo : m = 23 + (nE + (2 * nE + (2 * (2 * nI) + (sm + (2 * nE) * (Sm + 11))))))
    (hm : m < 2 ^ (w - 1)) (hsm : sm + Sm + 64 < 2 ^ (w - 1))
    (hwm17_lt : ∀ x, wm17 x < 2 ^ w) (hm17_tbl : wm17 dvTblPtr = basePtr)
    (hPF : wm17 (basePtr + s1OffPayFinLen) = nE)
    (hPG : wm17 (basePtr + s1OffPayGrdLen) = 2 * nE)
    (hPO : wm17 (basePtr + s1OffPadOrdLen) = 2 * nI)
    (hSm : wm17 (basePtr + s1OffSm) = sm) (hSM : wm17 (basePtr + s1OffSM) = Sm)
    {rem17 : ℕ} (hrem17 : 200 * w + 1500 ≤ rem17) :
    let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
    ∃ wm18 rem18,
      evalMemStmt w R A u Dc
        (hAssign dvTmp1 (eAdd (eC 23) (eAdd (tbl s1OffPayFinLen) (eAdd (tbl s1OffPayGrdLen)
          (eAdd (eMul (eC 2) (tbl s1OffPadOrdLen)) (eAdd (tbl s1OffSm)
            (eMul (tbl s1OffPayGrdLen) (eAdd (tbl s1OffSM) (eC 11)))))))))
        wm17 om rem17 = some (wm18, om, rem18) ∧
      rem17 - (200 * w + 1500) ≤ rem18 ∧ wm18 dvTmp1 = m ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → wm18 x = wm17 x) := by
  intro tbl
  have hpow : 2 * 2 ^ (w - 1) = 2 ^ w := by
    have : w = (w - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  obtain ⟨hl_pf, he_pf⟩ := hLoadTbl_eval (R := R) (A := A) (Dc := Dc) (dvLt h200)
    (hHdrW s1OffPayFinLen (by decide)) (by omega) hm17_tbl hPF
  obtain ⟨hl_pg, he_pg⟩ := hLoadTbl_eval (R := R) (A := A) (Dc := Dc) (dvLt h200)
    (hHdrW s1OffPayGrdLen (by decide)) (by omega) hm17_tbl hPG
  obtain ⟨hl_po, he_po⟩ := hLoadTbl_eval (R := R) (A := A) (Dc := Dc) (dvLt h200)
    (hHdrW s1OffPadOrdLen (by decide)) (by omega) hm17_tbl hPO
  obtain ⟨hl_sm, he_sm⟩ := hLoadTbl_eval (R := R) (A := A) (Dc := Dc) (dvLt h200)
    (hHdrW s1OffSm (by decide)) (by omega) hm17_tbl hSm
  obtain ⟨hl_SM, he_SM⟩ := hLoadTbl_eval (R := R) (A := A) (Dc := Dc) (dvLt h200)
    (hHdrW s1OffSM (by decide)) (by omega) hm17_tbl hSM
  rcases he18_bounds hmo hm hsm hpow with ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩
  have he18 : evalHExpr w R A Dc wm17
      (eAdd (eC 23) (eAdd (tbl s1OffPayFinLen) (eAdd (tbl s1OffPayGrdLen)
        (eAdd (eMul (eC 2) (tbl s1OffPadOrdLen)) (eAdd (tbl s1OffSm)
          (eMul (tbl s1OffPayGrdLen) (eAdd (tbl s1OffSM) (eC 11)))))))) = some m := by
    rw [hmo] at hb9 ⊢
    exact evalHExpr_add (emit_eC (by omega)) (evalHExpr_add he_pf (evalHExpr_add he_pg
      (evalHExpr_add (evalHExpr_mul (emit_eC (by omega)) he_po hb1 hb2)
        (evalHExpr_add he_sm (evalHExpr_mul he_pg (evalHExpr_add he_SM (emit_eC (by omega)) hb3)
          (by omega) hb4) hb5) hb6) hb7) hb8) hb9
  obtain ⟨wm18, rem18, hev18, hrem18, hv18, hfr18⟩ :=
    evalMemStmt_hAssign (om := om) (rem := rem17) (dst := dvTmp1)
      (e := eAdd (eC 23) (eAdd (tbl s1OffPayFinLen) (eAdd (tbl s1OffPayGrdLen)
        (eAdd (eMul (eC 2) (tbl s1OffPadOrdLen)) (eAdd (tbl s1OffSm)
          (eMul (tbl s1OffPayGrdLen) (eAdd (tbl s1OffSM) (eC 11))))))))
      (by omega) (by decide)
      ⟨trivial, ⟨⟨(dv200 h200), trivial⟩, ⟨⟨(dv200 h200), trivial⟩,
        ⟨⟨trivial, ⟨(dv200 h200), trivial⟩⟩, ⟨⟨(dv200 h200), trivial⟩,
          ⟨⟨(dv200 h200), trivial⟩, ⟨⟨(dv200 h200), trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩
      hwm17_lt ⟨trivial, ⟨hl_pf, ⟨hl_pg, ⟨⟨trivial, hl_po⟩, ⟨hl_sm, ⟨hl_pg,
        ⟨hl_SM, trivial⟩⟩⟩⟩⟩⟩⟩ he18 (le_trans (lay_wm18_cost_le w) hrem17)
  exact ⟨wm18, rem18, hev18, sub_le_of_le hrem18 (lay_wm18_cost_le w), hv18, hfr18⟩

private lemma hS1CompLayout_tail3 {w R A u : ℕ} {Dc wm18 om : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w) {arrEnd maxOps : ℕ} (hOpsW : arrEnd + 7 * maxOps < 2 ^ w)
    (hMaxOps_half : maxOps < 2 ^ (w - 1)) (hwm18_lt : ∀ x, wm18 x < 2 ^ w)
    (hm18_hp : wm18 dvHeap = arrEnd) (hv18 : wm18 dvTmp1 = maxOps)
    {rem18 : ℕ} (hrem18 : 100 * w + 500 ≤ rem18) :
    ∃ wm21 rem21,
      evalMemStmt w R A u Dc (mSeqList hS1CompLayout_t3b_s) wm18 om rem18 =
        some (wm21, om, rem21) ∧
      rem18 - (100 * w + 500) ≤ rem21 ∧
      wm21 dvS1OpsPtr = arrEnd ∧ wm21 dvS1OpsLen = 0 ∧ wm21 dvHeap = arrEnd + 7 * maxOps ∧
      (∀ x, 32 ≤ x → x ∉ [dvS1OpsPtr, dvS1OpsLen, dvHeap] → wm21 x = wm18 x) := by
  obtain ⟨wm19, rem19, hev19, hrem19, hv19, hfr19⟩ :=
    evalMemStmt_hAssign (om := om) (rem := rem18) (dst := dvS1OpsPtr) (e := eV dvHeap)
      (by omega) (by decide) (dv200 h200) hwm18_lt trivial (emit_eV hm18_hp)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem19
  have hwm19_lt := (evalMemStmt_props w R A u Dc (by omega) rem18 _ wm18 om wm19 om rem19 hev19
    hwm18_lt).2
  obtain ⟨wm20, rem20, hev20, hrem20, hv20, hfr20⟩ :=
    evalMemStmt_hAssign (om := om) (rem := rem19) (dst := dvS1OpsLen) (e := eC 0)
      (by omega) (by decide) trivial hwm19_lt trivial (emit_eC (Nat.two_pow_pos w))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem20
  have hwm20_lt := (evalMemStmt_props w R A u Dc (by omega) rem19 _ wm19 om wm20 om rem20 hev20
    hwm19_lt).2
  have hm20_op : wm20 dvS1OpsPtr = arrEnd :=
    (hfr20 dvS1OpsPtr (by decide) (by decide)).trans hv19
  have hm20_t1 : wm20 dvTmp1 = maxOps :=
    (hfr20 dvTmp1 (by decide) (by decide)).trans ((hfr19 dvTmp1 (by decide) (by decide)).trans hv18)
  have h7_w : 7 < 2 ^ w := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have he21 : evalHExpr w R A Dc wm20 (eAdd (eV dvS1OpsPtr) (eMul (eC 7) (eV dvTmp1))) =
      some (arrEnd + 7 * maxOps) :=
    evalHExpr_add (emit_eV hm20_op)
      (evalHExpr_mul (emit_eC h7_w) (emit_eV hm20_t1) (by omega) hMaxOps_half) hOpsW
  obtain ⟨wm21, rem21, hev21, hrem21, hv21, hfr21⟩ :=
    evalMemStmt_hAssign (om := om) (rem := rem20) (dst := dvHeap)
      (e := eAdd (eV dvS1OpsPtr) (eMul (eC 7) (eV dvTmp1))) (by omega) (by decide)
      ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩ hwm20_lt ⟨trivial, ⟨trivial, trivial⟩⟩ he21
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem21
  have hev19_21 : evalMemStmt w R A u Dc (mSeqList hS1CompLayout_t3b_s) wm18 om rem18 =
      some (wm21, om, rem21) :=
    hMemStmt_seq_eq (by omega) hwm18_lt hev19 (hMemStmt_seq_eq (by omega) hwm19_lt hev20 hev21)
  refine ⟨wm21, rem21, hev19_21, by omega,
    (hfr21 dvS1OpsPtr (by decide) (by decide)).trans hm20_op,
    (hfr21 dvS1OpsLen (by decide) (by decide)).trans hv20, hv21,
    fun x hx hnot => (hfr21 x hx (fun h => hnot (by simp [h]))).trans
      ((hfr20 x hx (fun h => hnot (by simp [h]))).trans
        (hfr19 x hx (fun h => hnot (by simp [h]))))⟩

private lemma hS1CompLayout_s16_17 {w R A u : ℕ} {Dc wm15 om : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w) {locPtr zOff payMax nIn : ℕ} (h200L : 200 ≤ locPtr)
    (hLocW : locPtr + s1LocSize < 2 ^ w) (htot_w : zOff + payMax < 2 ^ w)
    (hnIn_le : nIn ≤ zOff + payMax) (hwm15_lt : ∀ x, wm15 x < 2 ^ w)
    (hsc15 : wm15 dvScore0 = locPtr) (hz : wm15 (locPtr + s1LocZOff) = zOff)
    (hpm : wm15 (locPtr + s1LocPayMax) = payMax) (hnIn : wm15 (locPtr + s1LocNIn) = nIn)
    {rem15 : ℕ} (hrem15 : 1000 ≤ rem15) :
    let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
    ∃ wm17 rem17,
      evalMemStmt w R A u Dc
        ((hStoreLoc s1LocTotal (eAdd (loc s1LocZOff) (loc s1LocPayMax))).seq
          (hAssign dvS1NHid (eSub (loc s1LocTotal) (loc s1LocNIn))))
        wm15 om rem15 = some (wm17, om, rem17) ∧
      rem15 - 1000 ≤ rem17 ∧ wm17 (locPtr + s1LocTotal) = zOff + payMax ∧
      wm17 dvS1NHid = (zOff + payMax) - nIn ∧
      (∀ x, 32 ≤ x → x ≠ dvS1NHid → x ≠ locPtr + s1LocTotal → wm17 x = wm15 x) := by
  intro loc
  obtain ⟨hlZ, heZ⟩ := hLoadLoc_eval (R := R) (A := A) (Dc := Dc) (off := s1LocZOff)
    (dvLt h200) (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by omega) hsc15 hz
  obtain ⟨hlP, heP⟩ := hLoadLoc_eval (R := R) (A := A) (Dc := Dc) (off := s1LocPayMax)
    (dvLt h200) (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by omega) hsc15 hpm
  obtain ⟨wm16, rem16, hev16, hrem16, hv16, hfr16⟩ :=
    evalMemStmt_hStoreLoc (om := om) (rem := rem15) (off := s1LocTotal)
      (valE := eAdd (loc s1LocZOff) (loc s1LocPayMax)) (by omega) h200 (dvLt h200)
      (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by decide)
      ⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), trivial⟩⟩ hwm15_lt hsc15 ⟨hlZ, hlP⟩
      (evalHExpr_add heZ heP htot_w) (by dsimp only [loc, hExprCost]; omega)
  dsimp only [loc, hExprCost] at hrem16
  have hwm16_lt := (evalMemStmt_props w R A u Dc (by omega) rem15 _ wm15 om wm16 om rem16
    hev16 hwm15_lt).2
  have hsc16 : wm16 dvScore0 = locPtr :=
    (hfr16 dvScore0 (by decide) (by dsimp only [dvScore0]; omega)).trans hsc15
  have hm16_nIn : wm16 (locPtr + s1LocNIn) = nIn :=
    (hfr16 _ (by omega) (neAddOfNe (by decide))).trans hnIn
  obtain ⟨hlT, heT⟩ := hLoadLoc_eval (R := R) (A := A) (Dc := Dc) (off := s1LocTotal)
    (dvLt h200) (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by omega) hsc16 hv16
  obtain ⟨hlN, heN⟩ := hLoadLoc_eval (R := R) (A := A) (Dc := Dc) (off := s1LocNIn)
    (dvLt h200) (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by omega) hsc16 hm16_nIn
  obtain ⟨wm17, rem17, hev17, hrem17, hv17, hfr17⟩ :=
    evalMemStmt_hAssign (om := om) (rem := rem16) (dst := dvS1NHid)
      (e := eSub (loc s1LocTotal) (loc s1LocNIn)) (by omega) (by decide)
      ⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), trivial⟩⟩ hwm16_lt ⟨hlT, hlN⟩
      (evalHExpr_sub heT heN htot_w (lt_of_le_of_lt hnIn_le htot_w) hnIn_le)
      (by dsimp only [loc, hExprCost]; omega)
  dsimp only [loc, hExprCost] at hrem17
  exact ⟨wm17, rem17, hMemStmt_seq_eq (by omega) hwm15_lt hev16 hev17,
    sub_le_of_le (sub_le_chain hrem16 hrem17) (by omega),
    (hfr17 _ (by omega) (by dsimp only [dvS1NHid]; omega)).trans hv16, hv17,
    fun x hx h1 h2 => (hfr17 x hx h1).trans (hfr16 x hx h2)⟩

private lemma lay_all_cost_le (w : ℕ) :
    (((1100 * w + 8800) + 1000) + (200 * w + 1500)) + (100 * w + 500) ≤
      s1CompLayoutCost w := by
  dsimp only [s1CompLayoutCost]; omega

private lemma lay_join_eval {w R A u : ℕ} {Dc wm wm15 wm17 wm18 wm21 om : ℕ → ℕ}
    {rem rem15 rem17 rem18 rem21 : ℕ} (hw : 4 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (hwm15 : ∀ x, wm15 x < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc (mSeqList (hS1CompLayout_h9 ++ hS1CompLayout_m6_s))
      wm om rem = some (wm15, om, rem15))
    (h2 : evalMemStmt w R A u Dc (mSeqList (hS1CompLayout_t3a_s.take 2))
      wm15 om rem15 = some (wm17, om, rem17))
    (h3 : evalMemStmt w R A u Dc (mSeqList (hS1CompLayout_t3a_s.drop 2))
      wm17 om rem17 = some (wm18, om, rem18))
    (h4 : evalMemStmt w R A u Dc (mSeqList hS1CompLayout_t3b_s)
      wm18 om rem18 = some (wm21, om, rem21)) :
    evalMemStmt w R A u Dc hS1CompLayout wm om rem = some (wm21, om, rem21) := by
  have h16_18 : evalMemStmt w R A u Dc (mSeqList hS1CompLayout_t3a_s) wm15 om rem15 =
      some (wm18, om, rem18) := by
    change evalMemStmt w R A u Dc
      (mSeqList (hS1CompLayout_t3a_s.take 2 ++ hS1CompLayout_t3a_s.drop 2)) wm15 om rem15 = _
    exact evalMemStmt_mSeqList_append (by omega)
      (hS1CompLayout_t3a_s.take 2) (hS1CompLayout_t3a_s.drop 2)
      (by simp [hS1CompLayout_t3a_s, hS1CompLayout_t6_s, hS1CompLayout_t12])
      (by simp [hS1CompLayout_t3a_s, hS1CompLayout_t6_s, hS1CompLayout_t12])
      wm15 om wm17 om wm18 om rem15 rem17 rem18 hwm15 h2 h3
  have h1_18 := evalMemStmt_mSeqList_append (by omega)
    (hS1CompLayout_h9 ++ hS1CompLayout_m6_s) hS1CompLayout_t3a_s
    (by simp [hS1CompLayout_h9])
    (by simp [hS1CompLayout_t3a_s, hS1CompLayout_t6_s, hS1CompLayout_t12])
    wm om wm15 om wm18 om rem rem15 rem18 hwm h1 h16_18
  change evalMemStmt w R A u Dc
    (mSeqList (((hS1CompLayout_h9 ++ hS1CompLayout_m6_s) ++ hS1CompLayout_t3a_s) ++
      hS1CompLayout_t3b_s)) wm om rem = _
  exact evalMemStmt_mSeqList_append (by omega)
    ((hS1CompLayout_h9 ++ hS1CompLayout_m6_s) ++ hS1CompLayout_t3a_s) hS1CompLayout_t3b_s
    (by simp [hS1CompLayout_h9])
    (by simp [hS1CompLayout_t3b_s, hS1CompLayout_t6_s, hS1CompLayout_t12])
    wm om wm18 om wm21 om rem rem18 rem21 hwm h1_18 h4

private lemma lay_hdr_lens {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {libOff basePtr : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm) :
    wm (basePtr + s1OffPayFinLen) = Fintype.card N.E ∧
    wm (basePtr + s1OffPayGrdLen) = 2 * Fintype.card N.E ∧
    wm (basePtr + s1OffPadOrdLen) = 2 * Fintype.card N.I :=
  have h := s1MemOK_extra hS1; ⟨h.1, h.2.1, h.2.2.1⟩

private lemma lay_mk_loc {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (I : S1Inst T) {locPtr arrEnd : ℕ} {wm wm15 wm17 wm21 : ℕ → ℕ}
    (harr : arrEnd = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
    (h15_recSize : wm15 (locPtr + s1LocRecSize) = I.recSize)
    (h15_rSS : wm15 (locPtr + s1LocRSS) = I.rSS)
    (h15_rInc : wm15 (locPtr + s1LocRInc) = I.rInc)
    (h15_cOff : wm15 (locPtr + s1LocCOff) = I.cOff)
    (h15_selS : wm15 (locPtr + s1LocSelS) = I.selGrid.S)
    (h15_selCs : wm15 (locPtr + s1LocSelCs) = I.selGrid.cs)
    (h15_selSize : wm15 (locPtr + s1LocSelSize) = I.selGrid.size)
    (h15_sOff : wm15 (locPtr + s1LocSOff) = I.sOff)
    (h15_pOff : wm15 (locPtr + s1LocPOff) = I.pOff)
    (h15_spay : wm15 (locPtr + s1LocSpay) = I.Spay)
    (h15_payCs : wm15 (locPtr + s1LocPayCs) = I.P.W.bS + 3)
    (h15_paySize : wm15 (locPtr + s1LocPaySize) = I.paySize)
    (h15_dOff : wm15 (locPtr + s1LocDOff) = I.dOff)
    (h15_padSize : wm15 (locPtr + s1LocPadSize) = I.padSize)
    (h15_zOff : wm15 (locPtr + s1LocZOff) = I.zOff)
    (h17_tot : wm17 (locPtr + s1LocTotal) = I.total)
    (h21_sc : wm21 dvScore0 = locPtr)
    (hl_fin : ∀ off < s1LocSize, wm21 (locPtr + off) = wm17 (locPtr + off))
    (h17_15 : ∀ off < s1LocSize, off ≠ s1LocTotal → wm17 (locPtr + off) = wm15 (locPtr + off))
    (hpre15 : ∀ off < s1LocSize, off ∉ [s1LocRecSize, s1LocRSS, s1LocRInc, s1LocCOff,
      s1LocSelS, s1LocSelCs, s1LocSelSize, s1LocSOff, s1LocPOff, s1LocSpay, s1LocPayCs,
      s1LocPaySize, s1LocDOff, s1LocPadSize, s1LocZOff] →
      wm15 (locPtr + off) = wm (locPtr + off))
    (hkeep_arr : ∀ x, locPtr + s1LocSize ≤ x → x < arrEnd → wm21 x = wm x)
    (hNIn : wm (locPtr + s1LocNIn) = I.nIn) (hPM : wm (locPtr + s1LocPayMax) = I.payMax)
    (hDSP : wm (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize)
    (hDDP : wm (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I)
    (hSSP : wm (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I)
    (hSDP : wm (locPtr + s1LocSupDstOffPtr) =
      locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E)
    (hRef : wm (locPtr + s1LocRefOff) = supEndOff N I.v I.a I.ι (S1Inst.refEnd N I.v))
    (hAgrP : wm (locPtr + s1LocAgrPtr) = wm (locPtr + s1LocDSrcPtr) + wm (locPtr + s1LocDSrcLen) +
      wm (locPtr + s1LocDDstLen) + wm (locPtr + s1LocSSrcLen) + wm (locPtr + s1LocSDstLen))
    (hAgrL : wm (locPtr + s1LocAgrLen) = ((Finset.univ : Finset (N.E × Bool)).toList.filter
      fun ep => if ep.2 then N.supDst ep.1 = I.v else N.supSrc ep.1 = I.v).length)
    (hDS : ∀ i : Fin (Fintype.card N.I),
      wm (locPtr + s1LocSize + i.val) = demSrcOff N I.v I.a ((iIdx N).symm i))
    (hDD : ∀ i : Fin (Fintype.card N.I),
      wm (locPtr + s1LocSize + Fintype.card N.I + i.val) = demDstOff N I.v I.a ((iIdx N).symm i))
    (hSS : ∀ e : Fin (Fintype.card N.E),
      wm (locPtr + s1LocSize + 2 * Fintype.card N.I + e.val) =
        supSrcOff N I.v I.a I.ι ((eIdx N).symm e))
    (hSD : ∀ e : Fin (Fintype.card N.E),
      wm (locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E + e.val) =
        supDstOff N I.v I.a I.ι ((eIdx N).symm e)) :
    S1LocMemOK I locPtr wm21 := by
  have h21_15 : ∀ off < s1LocSize, off ≠ s1LocTotal →
      wm21 (locPtr + off) = wm15 (locPtr + off) := fun off ho hne =>
    (hl_fin off ho).trans (h17_15 off ho hne)
  have h21_0 : ∀ off < s1LocSize, off ∉ [s1LocRecSize, s1LocRSS, s1LocRInc, s1LocCOff,
      s1LocSelS, s1LocSelCs, s1LocSelSize, s1LocSOff, s1LocPOff, s1LocSpay, s1LocPayCs,
      s1LocPaySize, s1LocDOff, s1LocPadSize, s1LocZOff] → off ≠ s1LocTotal →
      wm21 (locPtr + off) = wm (locPtr + off) := fun off ho hn hne =>
    (h21_15 off ho hne).trans (hpre15 off ho hn)
  exact
    { loc_ptr := h21_sc
      nIn_eq := (h21_0 s1LocNIn (by decide) (by decide) (by decide)).trans hNIn
      payMax_eq := (h21_0 s1LocPayMax (by decide) (by decide) (by decide)).trans hPM
      cOff_eq := (h21_15 s1LocCOff (by decide) (by decide)).trans h15_cOff
      sOff_eq := (h21_15 s1LocSOff (by decide) (by decide)).trans h15_sOff
      pOff_eq := (h21_15 s1LocPOff (by decide) (by decide)).trans h15_pOff
      dOff_eq := (h21_15 s1LocDOff (by decide) (by decide)).trans h15_dOff
      zOff_eq := (h21_15 s1LocZOff (by decide) (by decide)).trans h15_zOff
      selS_eq := (h21_15 s1LocSelS (by decide) (by decide)).trans h15_selS
      selCs_eq := (h21_15 s1LocSelCs (by decide) (by decide)).trans h15_selCs
      selSize_eq := (h21_15 s1LocSelSize (by decide) (by decide)).trans h15_selSize
      Spay_eq := (h21_15 s1LocSpay (by decide) (by decide)).trans h15_spay
      payCs_eq := (h21_15 s1LocPayCs (by decide) (by decide)).trans h15_payCs
      paySize_eq := (h21_15 s1LocPaySize (by decide) (by decide)).trans h15_paySize
      padSize_eq := (h21_15 s1LocPadSize (by decide) (by decide)).trans h15_padSize
      demSrcOffP := (h21_0 s1LocDemSrcOffPtr (by decide) (by decide) (by decide)).trans hDSP
      demDstOffP := (h21_0 s1LocDemDstOffPtr (by decide) (by decide) (by decide)).trans hDDP
      supSrcOffP := (h21_0 s1LocSupSrcOffPtr (by decide) (by decide) (by decide)).trans hSSP
      supDstOffP := (h21_0 s1LocSupDstOffPtr (by decide) (by decide) (by decide)).trans hSDP
      refOff_eq := (h21_0 s1LocRefOff (by decide) (by decide) (by decide)).trans hRef
      rSS_eq := (h21_15 s1LocRSS (by decide) (by decide)).trans h15_rSS
      rInc_eq := (h21_15 s1LocRInc (by decide) (by decide)).trans h15_rInc
      agrPtr_eq := by
        rw [h21_0 s1LocAgrPtr (by decide) (by decide) (by decide),
          h21_0 s1LocDSrcPtr (by decide) (by decide) (by decide),
          h21_0 s1LocDSrcLen (by decide) (by decide) (by decide),
          h21_0 s1LocDDstLen (by decide) (by decide) (by decide),
          h21_0 s1LocSSrcLen (by decide) (by decide) (by decide),
          h21_0 s1LocSDstLen (by decide) (by decide) (by decide)]
        exact hAgrP
      agrLen_eq := (h21_0 s1LocAgrLen (by decide) (by decide) (by decide)).trans hAgrL
      recSize_eq := (h21_15 s1LocRecSize (by decide) (by decide)).trans h15_recSize
      total_eq := (hl_fin s1LocTotal (by decide)).trans h17_tot
      demSrcOff_eq := fun i => (hkeep_arr _ (by omega) (by have := i.isLt; omega)).trans (hDS i)
      demDstOff_eq := fun i => (hkeep_arr _ (by omega) (by have := i.isLt; omega)).trans (hDD i)
      supSrcOff_eq := fun e => (hkeep_arr _ (by omega) (by have := e.isLt; omega)).trans (hSS e)
      supDstOff_eq := fun e => (hkeep_arr _ (by omega) (by have := e.isLt; omega)).trans (hSD e) }

private lemma lay_join_t6 {w R A u : ℕ} {Dc wm15 wm17 wm18 wm21 om : ℕ → ℕ}
    {rem15 rem17 rem18 rem21 : ℕ} (hw : 4 ≤ w) (hwm15 : ∀ x, wm15 x < 2 ^ w)
    (h2 : evalMemStmt w R A u Dc (mSeqList (hS1CompLayout_t3a_s.take 2))
      wm15 om rem15 = some (wm17, om, rem17))
    (h3 : evalMemStmt w R A u Dc (mSeqList (hS1CompLayout_t3a_s.drop 2))
      wm17 om rem17 = some (wm18, om, rem18))
    (h4 : evalMemStmt w R A u Dc (mSeqList hS1CompLayout_t3b_s)
      wm18 om rem18 = some (wm21, om, rem21)) :
    evalMemStmt w R A u Dc (mSeqList hS1CompLayout_t6_s) wm15 om rem15 =
      some (wm21, om, rem21) := by
  have h16_18 : evalMemStmt w R A u Dc (mSeqList hS1CompLayout_t3a_s) wm15 om rem15 =
      some (wm18, om, rem18) := by
    change evalMemStmt w R A u Dc
      (mSeqList (hS1CompLayout_t3a_s.take 2 ++ hS1CompLayout_t3a_s.drop 2)) wm15 om rem15 = _
    exact evalMemStmt_mSeqList_append (by omega)
      (hS1CompLayout_t3a_s.take 2) (hS1CompLayout_t3a_s.drop 2)
      (by simp [hS1CompLayout_t3a_s, hS1CompLayout_t6_s, hS1CompLayout_t12])
      (by simp [hS1CompLayout_t3a_s, hS1CompLayout_t6_s, hS1CompLayout_t12])
      wm15 om wm17 om wm18 om rem15 rem17 rem18 hwm15 h2 h3
  change evalMemStmt w R A u Dc
    (mSeqList (hS1CompLayout_t3a_s ++ hS1CompLayout_t3b_s)) wm15 om rem15 = _
  exact evalMemStmt_mSeqList_append (by omega) hS1CompLayout_t3a_s hS1CompLayout_t3b_s
    (by simp [hS1CompLayout_t3a_s, hS1CompLayout_t6_s, hS1CompLayout_t12])
    (by simp [hS1CompLayout_t3b_s, hS1CompLayout_t6_s, hS1CompLayout_t12])
    wm15 om wm18 om wm21 om rem15 rem18 rem21 hwm15 h16_18 h4

private lemma lay_join_h15_t6 {w R A u : ℕ} {Dc wm wm15 wm21 om : ℕ → ℕ}
    {rem rem15 rem21 : ℕ} (hw : 4 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc (mSeqList (hS1CompLayout_h9 ++ hS1CompLayout_m6_s))
      wm om rem = some (wm15, om, rem15))
    (h2 : evalMemStmt w R A u Dc (mSeqList hS1CompLayout_t6_s)
      wm15 om rem15 = some (wm21, om, rem21)) :
    evalMemStmt w R A u Dc hS1CompLayout wm om rem = some (wm21, om, rem21) :=
  evalMemStmt_mSeqList_append (by omega)
    (hS1CompLayout_h9 ++ hS1CompLayout_m6_s) hS1CompLayout_t6_s
    (by simp [hS1CompLayout_h9]) (by simp [hS1CompLayout_t6_s, hS1CompLayout_t12])
    wm om wm15 om wm21 om rem rem15 rem21 hwm h1 h2

private lemma lay_s16_21_cost_le (w : ℕ) :
    (1000 + (200 * w + 1500)) + (100 * w + 500) ≤ 300 * w + 3000 := by omega

private lemma lay_all_cost_le' (w : ℕ) :
    (1100 * w + 8800) + (300 * w + 3000) ≤ s1CompLayoutCost w := by
  dsimp only [s1CompLayoutCost]; omega

private lemma lay_s16_21 {w R A u : ℕ} {Dc wm wm15 om : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w) {basePtr locPtr arrEnd nE nI sm Sm m zOff payMax nIn : ℕ}
    (hBase200 : 200 ≤ basePtr) (h200L : 200 ≤ locPtr) (hLocW : locPtr + s1LocSize < 2 ^ w)
    (hOpsW : arrEnd + 7 * m < 2 ^ w)
    (hHdrW : ∀ off < s1HdrSize, basePtr + off < 2 ^ w ∧
      (basePtr + off < locPtr ∨ locPtr + s1LocSize ≤ basePtr + off))
    (hmo : m = 23 + (nE + (2 * nE + (2 * (2 * nI) + (sm + (2 * nE) * (Sm + 11))))))
    (hm : m < 2 ^ (w - 1)) (hsm : sm + Sm + 64 < 2 ^ (w - 1))
    (htot_w : zOff + payMax < 2 ^ w) (hnIn_le : nIn ≤ zOff + payMax)
    (hwm15_lt : ∀ x, wm15 x < 2 ^ w) (hTbl : wm dvTblPtr = basePtr)
    (hSc0 : wm dvScore0 = locPtr) (hHp : wm dvHeap = arrEnd)
    (hPF : wm (basePtr + s1OffPayFinLen) = nE)
    (hPG : wm (basePtr + s1OffPayGrdLen) = 2 * nE)
    (hPO : wm (basePtr + s1OffPadOrdLen) = 2 * nI)
    (hSm : wm (basePtr + s1OffSm) = sm) (hSM : wm (basePtr + s1OffSM) = Sm)
    (hz : wm15 (locPtr + s1LocZOff) = zOff) (hpm : wm15 (locPtr + s1LocPayMax) = payMax)
    (hnIn : wm15 (locPtr + s1LocNIn) = nIn)
    (hk15_out : ∀ x, 32 ≤ x → (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm15 x = wm x)
    {rem15 : ℕ} (hrem15 : 300 * w + 3000 ≤ rem15) :
    ∃ (wm17 wm21 : ℕ → ℕ) (rem21 : ℕ),
      evalMemStmt w R A u Dc (mSeqList hS1CompLayout_t6_s) wm15 om rem15 =
        some (wm21, om, rem21) ∧
      rem15 - (300 * w + 3000) ≤ rem21 ∧
      wm17 (locPtr + s1LocTotal) = zOff + payMax ∧ wm21 dvScore0 = locPtr ∧
      wm21 dvS1NHid = (zOff + payMax) - nIn ∧ wm21 dvS1OpsPtr = arrEnd ∧
      wm21 dvS1OpsLen = 0 ∧ wm21 dvHeap = arrEnd + 7 * m ∧
      (∀ off < s1LocSize, wm21 (locPtr + off) = wm17 (locPtr + off)) ∧
      (∀ off < s1LocSize, off ≠ s1LocTotal → wm17 (locPtr + off) = wm15 (locPtr + off)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvS1NHid, dvTmp1, dvS1OpsPtr, dvS1OpsLen, dvHeap] →
        (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm21 x = wm x) := by
  have hsc15 : wm15 dvScore0 = locPtr :=
    (hk15_out dvScore0 (by decide) (Or.inl (by dsimp only [dvScore0]; omega))).trans hSc0
  obtain ⟨wm17, rem17, hev16_17, hrem17, hv17_tot, hv17, hfr16_17⟩ :=
    hS1CompLayout_s16_17 hw h200 h200L hLocW htot_w hnIn_le hwm15_lt hsc15 hz hpm hnIn
      (om := om) (rem15 := rem15) (by omega)
  have hwm17_lt := (evalMemStmt_props w R A u Dc (by omega) rem15 _ wm15 om wm17 om rem17
    hev16_17 hwm15_lt).2
  have hk17_out : ∀ x, 32 ≤ x → x ≠ dvS1NHid → (x < locPtr ∨ locPtr + s1LocSize ≤ x) →
      wm17 x = wm x := fun x hx hne hd =>
    (hfr16_17 x hx hne (neAddOfOut hd)).trans (hk15_out x hx hd)
  have h17_hdr : ∀ off val, off < s1HdrSize → wm (basePtr + off) = val →
      wm17 (basePtr + off) = val := fun off val ho hv =>
    (hk17_out _ (by omega) (by dsimp only [dvS1NHid]; omega) (hHdrW off ho).2).trans hv
  obtain ⟨wm18, rem18, hev18, hrem18, hv18, hfr18⟩ :=
    hS1CompLayout_step18 hw h200 hBase200 (fun off ho => (hHdrW off ho).1) hmo hm hsm hwm17_lt
      ((hk17_out dvTblPtr (by decide) (by decide)
        (Or.inl (by dsimp only [dvTblPtr]; omega))).trans hTbl)
      (h17_hdr s1OffPayFinLen nE (by decide) hPF)
      (h17_hdr s1OffPayGrdLen (2 * nE) (by decide) hPG)
      (h17_hdr s1OffPadOrdLen (2 * nI) (by decide) hPO)
      (h17_hdr s1OffSm sm (by decide) hSm) (h17_hdr s1OffSM Sm (by decide) hSM)
      (om := om) (rem17 := rem17) (by omega)
  have hwm18_lt := (evalMemStmt_props w R A u Dc (by omega) rem17 _ wm17 om wm18 om rem18
    hev18 hwm17_lt).2
  obtain ⟨wm21, rem21, hev19_21, hrem21, hv19_21, hv20_21, hv21, hfr19_21⟩ :=
    hS1CompLayout_tail3 hw h200 hOpsW hm hwm18_lt
      ((hfr18 dvHeap (by decide) (by decide)).trans ((hk17_out dvHeap (by decide) (by decide)
        (Or.inl (by dsimp only [dvHeap]; omega))).trans hHp))
      hv18 (om := om) (rem18 := rem18) (by omega)
  refine ⟨wm17, wm21, rem21, lay_join_t6 hw hwm15_lt hev16_17 hev18 hev19_21,
    sub_le_of_le (sub_le_chain (sub_le_chain hrem17 hrem18) hrem21) (lay_s16_21_cost_le w),
    hv17_tot,
    (hfr19_21 dvScore0 (by decide) (by decide)).trans
      ((hfr18 dvScore0 (by decide) (by decide)).trans
      ((hk17_out dvScore0 (by decide) (by decide)
        (Or.inl (by dsimp only [dvScore0]; omega))).trans hSc0)),
    (hfr19_21 dvS1NHid (by decide) (by decide)).trans
      ((hfr18 dvS1NHid (by decide) (by decide)).trans hv17),
    hv19_21, hv20_21, hv21,
    fun off _ => (hfr19_21 (locPtr + off) (by omega)
        (not_mem_of_200 (by decide) (by omega))).trans
      (hfr18 (locPtr + off) (by omega) (by dsimp only [dvTmp1]; omega)),
    fun off _ hne => hfr16_17 (locPtr + off) (by omega)
      (by dsimp only [dvS1NHid]; omega) (neAddOfNe hne),
    fun x hx hn hd => (hfr19_21 x hx (fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> exact hn (by decide))).trans
      ((hfr18 x hx (fun h => hn (by simp [h]))).trans
        (hk17_out x hx (fun h => hn (by simp [h])) hd))⟩

lemma evalMemStmt_hS1CompLayout {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hOpsW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V))
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (hVS : wm dvS1ValS = valS)
    (hSc0 : wm dvScore0 = locPtr)
    (hHp : wm dvHeap = locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E)
    (hCore :
      let I : S1Inst E.T :=
        { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
          ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
          Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
      wm (locPtr + s1LocNIn) = I.nIn ∧ wm (locPtr + s1LocPayMax) = I.payMax ∧
      wm (locPtr + s1LocDemSrcOffPtr) = locPtr + s1LocSize ∧
      wm (locPtr + s1LocDemDstOffPtr) = locPtr + s1LocSize + Fintype.card N.I ∧
      wm (locPtr + s1LocSupSrcOffPtr) = locPtr + s1LocSize + 2 * Fintype.card N.I ∧
      wm (locPtr + s1LocSupDstOffPtr) =
        locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E ∧
      wm (locPtr + s1LocRefOff) = supEndOff N I.v I.a I.ι (S1Inst.refEnd N I.v) ∧
      wm (locPtr + s1LocAgrPtr) =
        wm (locPtr + s1LocDSrcPtr) + wm (locPtr + s1LocDSrcLen) +
          wm (locPtr + s1LocDDstLen) + wm (locPtr + s1LocSSrcLen) + wm (locPtr + s1LocSDstLen) ∧
      wm (locPtr + s1LocAgrPtr) =
        wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) ∧
      wm (locPtr + s1LocAgrLen) =
        ((Finset.univ : Finset (N.E × Bool)).toList.filter fun ep =>
          if ep.2 then N.supDst ep.1 = I.v else N.supSrc ep.1 = I.v).length ∧
      (∀ i : Fin (Fintype.card N.I),
        wm (locPtr + s1LocSize + i.val) = demSrcOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ i : Fin (Fintype.card N.I),
        wm (locPtr + s1LocSize + Fintype.card N.I + i.val) =
          demDstOff N I.v I.a ((iIdx N).symm i)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm (locPtr + s1LocSize + 2 * Fintype.card N.I + e.val) =
          supSrcOff N I.v I.a I.ι ((eIdx N).symm e)) ∧
      (∀ e : Fin (Fintype.card N.E),
        wm (locPtr + s1LocSize + 2 * Fintype.card N.I + Fintype.card N.E + e.val) =
          supDstOff N I.v I.a I.ι ((eIdx N).symm e)))
    {rem : ℕ} (hrem : s1CompLayoutCost w ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1CompLayout wm om rem = some (wm', om, rem') ∧
      rem - s1CompLayoutCost w ≤ rem' ∧
      S1LocMemOK I locPtr wm' ∧
      wm' (locPtr + s1LocAgrPtr) =
        wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) ∧
      wm' dvS1NHid = I.numHid ∧
      wm' dvS1OpsPtr = arrEnd ∧ wm' dvS1OpsLen = 0 ∧
      wm' dvHeap = arrEnd + 7 * s1MaxOps N E.P ∧
      (∀ x, 32 ≤ x → x ∉ [dvS1NHid, dvTmp1, dvS1OpsPtr, dvS1OpsLen, dvHeap] →
        (x < locPtr ∨ locPtr + s1LocSize ≤ x) → wm' x = wm x) := by
  intro I arrEnd
  let nI := Fintype.card N.I; let nE := Fintype.card N.E
  have h200 : 200 ≤ 2 ^ w := by omega
  have h200L : 200 ≤ locPtr := by omega
  have hLocW : locPtr + s1LocSize < 2 ^ w := by omega
  have hCap : I.total + 64 < 2 ^ (w - 1) :=
    (s1Inst_total_le_cap S E a haLe valS valSep hAdm _ hwc).trans_lt hEO.tot_half
  have hSm : E.P.W.sm + E.P.W.Sm + 64 < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hMaxOps_half : s1MaxOps N E.P < 2 ^ (w - 1) := by
    have hpow : 2 * 2 ^ (w - 1) = 2 ^ w := by
      have : w = (w - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    omega
  have hHalf_le : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hl_PF, hl_PG, hl_PO⟩ := lay_hdr_lens S E hS1
  have hHdrLe : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  dsimp only [s1CompLayoutCost] at hrem
  obtain ⟨wm15, rem15, hev1_15, hrem15, hm15_recSize, hm15_rSS, hm15_rInc, hm15_cOff, hm15_selS,
      hm15_selCs, hm15_selSize, hm15_sOff, hm15_pOff, hm15_spay, hm15_payCs, hm15_paySize,
      hm15_dOff, hm15_padSize, hv15, hk15_out, hpre15_loc⟩ :=
    hS1CompLayout_h15 S E hw hBase200 hLoc200 hOpsW hEO (om := om) (rem := rem)
      hwm hS1 hTbl a haLe hDepPos valS valSep hAdm hwc v hDep hWc hVS hSc0 hHp hCore (by omega)
  have hwm15_lt :=
    (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm15 om rem15 hev1_15 hwm).2
  have hnIn_le : I.nIn ≤ I.zOff + I.payMax := by
    dsimp only [S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff, S1Inst.cOff]; omega
  obtain ⟨wm17, wm21, rem21, hev16_21, hrem21, hv17_tot, h21_sc, h21_nh, h21_op, h21_ol, h21_hp,
      hl_fin, h17_15, hk21_out⟩ :=
    lay_s16_21 hw h200 hBase200 h200L hLocW hOpsW (fun off ho => ⟨by omega, Or.inl (by omega)⟩)
      (show s1MaxOps N E.P = 23 + (nE + (2 * nE + (2 * (2 * nI) + (E.P.W.sm + (2 * nE) *
        (E.P.W.Sm + 11))))) by dsimp only [s1MaxOps, nE, nI]; ring)
      hMaxOps_half hSm (by dsimp only [S1Inst.total] at hCap; omega) hnIn_le hwm15_lt hTbl hSc0
      hHp hl_PF hl_PG hl_PO hS1.hdr_sm hS1.hdr_SM hv15
      ((hpre15_loc s1LocPayMax (by decide) (by decide)).trans hCore.2.1)
      ((hpre15_loc s1LocNIn (by decide) (by decide)).trans hCore.1)
      hk15_out (om := om) (rem15 := rem15) (by omega)
  refine ⟨wm21, rem21, lay_join_h15_t6 hw hwm hev1_15 hev16_21,
    sub_le_of_le (sub_le_chain hrem15 hrem21) (lay_all_cost_le' w),
    lay_mk_loc I rfl hm15_recSize hm15_rSS hm15_rInc hm15_cOff hm15_selS hm15_selCs hm15_selSize
      hm15_sOff hm15_pOff hm15_spay hm15_payCs hm15_paySize hm15_dOff hm15_padSize hv15 hv17_tot
      h21_sc hl_fin h17_15 hpre15_loc
      (fun x h1 _ => hk21_out x (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inr h1))
      hCore.1 hCore.2.1 hCore.2.2.1 hCore.2.2.2.1 hCore.2.2.2.2.1 hCore.2.2.2.2.2.1
      hCore.2.2.2.2.2.2.1 hCore.2.2.2.2.2.2.2.1 hCore.2.2.2.2.2.2.2.2.2.1
      hCore.2.2.2.2.2.2.2.2.2.2.1 hCore.2.2.2.2.2.2.2.2.2.2.2.1
      hCore.2.2.2.2.2.2.2.2.2.2.2.2.1 hCore.2.2.2.2.2.2.2.2.2.2.2.2.2,
    (hl_fin s1LocAgrPtr (by decide)).trans ((h17_15 s1LocAgrPtr (by decide) (by decide)).trans
      ((hpre15_loc s1LocAgrPtr (by decide) (by decide)).trans hCore.2.2.2.2.2.2.2.2.1)),
    h21_nh, h21_op, h21_ol, h21_hp, hk21_out⟩

lemma evalMemStmt_hS1CompOffsets {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr aPtr sPtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr) (hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (haDisj : aPtr + Fintype.card N.I ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ aPtr)
    (hsDisj : sPtr + Fintype.card N.E ≤ locPtr ∨
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ sPtr)
    (haW : aPtr + Fintype.card N.I < 2 ^ w) (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hOpsW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
      7 * s1MaxOps N E.P < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hHp : wm dvHeap = locPtr) (hAP : wm dvS1APtr = aPtr) (hSP : wm dvS1SPtr = sPtr)
    (valS : ℕ) (hVS : wm dvS1ValS = valS) (v : Fin (Fintype.card N.V))
    (hVt : wm dvS1Vert = v.val) (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (hDepPos : 1 ≤ detDepth E.T a)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    {rem : ℕ} (hrem : s1CompOffsetsCost (Fintype.card N.I) (Fintype.card N.E) w ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let arrEnd := locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1CompOffsets wm om rem = some (wm', om, rem') ∧
      rem - s1CompOffsetsCost (Fintype.card N.I) (Fintype.card N.E) w ≤ rem' ∧
      S1LocMemOK I locPtr wm' ∧
      wm' (locPtr + s1LocAgrPtr) = wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) ∧
      wm' dvS1NIn = I.nIn ∧ wm' dvS1NHid = I.numHid ∧
      wm' dvS1OpsPtr = arrEnd ∧ wm' dvS1OpsLen = 0 ∧
      wm' dvHeap = arrEnd + 7 * s1MaxOps N E.P ∧
      (∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvS1NIn, dvS1NHid, dvS1OpsPtr, dvS1OpsLen,
        dvAcc1, dvI, dvIBnd, dvE, dvEBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] →
        (x < locPtr ∨ arrEnd ≤ x) → wm' x = wm x) := by
  intro I arrEnd
  have hLocW : arrEnd < 2 ^ w := by dsimp only [arrEnd]; omega
  obtain ⟨wm1, rem1, hev1, hrem1, hm1_sc, hm1_hp, hm1_nI, hm1_lnI, hm1_pm, hm1_l1, hm1_l2,
      hm1_l3, hm1_l4, hm1_ref, hm1_ap, hm1_agr8, hm1_al, hm1_ds, hm1_dd, hm1_ss, hm1_sd, hfr1⟩ :=
    evalMemStmt_hS1CompOffsetsCore S E hw hBase200 ha200 hs200 hLoc200 haDisj hsDisj haW hsW
      hLocW hEO (om := om) (rem := rem) hwm hS1 hTbl hHp hAP hSP valS hVS v hVt a haLe ha valSep hs
        hAdm hwc
      (by dsimp only [s1CompOffsetsCost] at hrem; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hkeep1_out : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvS1NIn, dvAcc1, dvI, dvIBnd, dvE,
      dvEBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] → (x < locPtr ∨ arrEnd ≤ x) →
      wm1 x = wm x := hfr1
  have hS1_1 : S1MemOK S E libOff basePtr wm1 :=
    s1MemOK_of_frame hS1 fun x hx1 hx2 =>
      hkeep1_out x (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega))
  have hvh_keep : wm1 (wm1 (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) =
      wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) := by
    have hvh_eq : wm1 (basePtr + s1OffVertHdrPtr) = wm (basePtr + s1OffVertHdrPtr) := by
      have hsh : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
        dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
      exact hkeep1_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by dsimp only [s1OffVertHdrPtr, s1HdrSize] at hsh ⊢; omega))
    have hEx := s1MemOK_extra hS1
    have hVert0 := hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hVert1 := hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have : 10 * (v.val + 1) ≤ 10 * Fintype.card N.V := Nat.mul_le_mul_left 10 v.isLt
    rw [hvh_eq]
    exact hkeep1_out _ (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega))
  obtain ⟨wm2, rem2, hev2, hrem2, hLoc2, hAgr2, hm2_nh, hm2_op, hm2_ol, hm2_hp, hfr2⟩ :=
    evalMemStmt_hS1CompLayout S E hw hBase200 hLoc200 hOpsW hEO (om := om) (rem := rem1)
      hwm1_lt hS1_1
      ((hkeep1_out dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)).trans hTbl)
      a haLe hDepPos valS valSep hAdm hwc v
      ((hkeep1_out dvS1Depth (by decide) (by decide) (by dsimp only [dvS1Depth]; omega)).trans hDep)
      ((hkeep1_out dvS1Wc (by decide) (by decide) (by dsimp only [dvS1Wc]; omega)).trans hWc)
      ((hkeep1_out dvS1ValS (by decide) (by decide) (by dsimp only [dvS1ValS]; omega)).trans hVS)
      hm1_sc hm1_hp ⟨hm1_lnI, hm1_pm, hm1_l1, hm1_l2, hm1_l3, hm1_l4, hm1_ref, hm1_ap,
        hm1_agr8.trans hvh_keep.symm, hm1_al, hm1_ds, hm1_dd, hm1_ss, hm1_sd⟩
      (by dsimp only [s1CompOffsetsCost] at hrem; omega)
  refine ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm hev1 hev2,
    by dsimp only [s1CompOffsetsCost] at hrem ⊢; omega, hLoc2,
    hAgr2.trans hvh_keep,
    (hfr2 dvS1NIn (by decide) (by decide) (by dsimp only [dvS1NIn]; omega)).trans hm1_nI,
    hm2_nh, hm2_op, hm2_ol, hm2_hp, fun x hx hnot hd => ?_⟩
  refine (hfr2 x hx (fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h <;> exact hnot (by simp [h])) (by
    dsimp only [arrEnd] at hd; omega)).trans (hkeep1_out x hx (fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        exact hnot (by simp [h])) hd)

lemma hExpr_sub_eq {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h₁ : evalHExpr w R A Dc wm e₁ = some a) (h₂ : evalHExpr w R A Dc wm e₂ = some b)
    (hb : b ≤ a) (ha : a < 2 ^ w) :
    evalHExpr w R A Dc wm (eSub e₁ e₂) = some (a - b) := by
  exact evalHExpr_sub h₁ h₂ ha (lt_of_le_of_lt hb ha) hb

lemma hExpr_div_eq {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h₁ : evalHExpr w R A Dc wm e₁ = some a) (h₂ : evalHExpr w R A Dc wm e₂ = some b)
    (ha : a < 2 ^ (w - 1)) (hb0 : 0 < b) (hb2 : 2 * b ≤ 2 ^ w) :
    evalHExpr w R A Dc wm (eDiv e₁ e₂) = some (a / b) := by
  simp [evalHExpr, h₁, h₂, evalMemBinOp, ha, hb0, hb2]

lemma hExpr_mod_eq {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h₁ : evalHExpr w R A Dc wm e₁ = some a) (h₂ : evalHExpr w R A Dc wm e₂ = some b)
    (ha : a < 2 ^ (w - 1)) (hb0 : 0 < b) (hb2 : 2 * b ≤ 2 ^ w) :
    evalHExpr w R A Dc wm (eMod e₁ e₂) = some (a % b) := by
  simp [evalHExpr, h₁, h₂, evalMemBinOp, ha, hb0, hb2]

lemma hExpr_ult_eq {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h₁ : evalHExpr w R A Dc wm e₁ = some a) (h₂ : evalHExpr w R A Dc wm e₂ = some b) :
    evalHExpr w R A Dc wm (eUlt e₁ e₂) = some (if a < b then 1 else 0) := by
  simp [evalHExpr, h₁, h₂, evalMemBinOp]

lemma hExpr_shr_eq {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h₁ : evalHExpr w R A Dc wm e₁ = some a) (h₂ : evalHExpr w R A Dc wm e₂ = some b)
    (hbw : b < w) (ha : a < 2 ^ w) :
    evalHExpr w R A Dc wm (eShr e₁ e₂) = some (a >>> b) := by
  have hlt : a >>> b < 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) ha
  simp [evalHExpr, h₁, h₂, evalMemBinOp, hbw, ramWordMask, Nat.mod_eq_of_lt hlt]

lemma hExpr_and_eq {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h₁ : evalHExpr w R A Dc wm e₁ = some a) (h₂ : evalHExpr w R A Dc wm e₂ = some b) :
    evalHExpr w R A Dc wm (eAnd e₁ e₂) = some (a &&& b) := by
  simp [evalHExpr, h₁, h₂, evalMemBinOp]

end MemStmtDiag

end Superlinear.CompressionBridge
