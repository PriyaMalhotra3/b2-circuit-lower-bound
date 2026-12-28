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

public import Superlinear.CompressionBridge.CompressionDiagEmitPart1a

/-!
# Compression-to-Diag Shared `SymOp` Emitters (Part 1b: Fixed Constraints & RecCon)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

private lemma dvLt {w s : ℕ} (h : 200 ≤ 2 ^ w) (hs : s < 200 := by decide) : s < 2 ^ w :=
  Nat.lt_of_lt_of_le hs h

private lemma dv200 {w s : ℕ} (h : 200 ≤ 2 ^ w) (h1 : 32 ≤ s := by decide)
    (h2 : s < 200 := by decide) : 32 ≤ s ∧ s < 2 ^ w :=
  ⟨h1, Nat.lt_of_lt_of_le h2 h⟩

private lemma emit_eV {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr, h]

private lemma emit_eC {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {c : ℕ} (hc : c < 2 ^ w) :
    evalHExpr w R A Dc wm (eC c) = some c := by
  simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt hc]

private lemma addOffLt {a b s m : ℕ} (h : a + s ≤ m) (hb : b < s := by decide) : a + b < m := by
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

structure S1BodyMemOK {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    (libOff basePtr : ℕ) (wm : ℕ → ℕ) : Prop where
  payFinLen : wm (basePtr + s1OffPayFinLen) = Fintype.card N.E
  payGrdLen : wm (basePtr + s1OffPayGrdLen) = 2 * Fintype.card N.E
  padOrdLen : wm (basePtr + s1OffPadOrdLen) = 2 * Fintype.card N.I
  totLen : wm (basePtr + s1OffTotLen) = (s1StaticWords S E libOff basePtr).length
  recTag_ge : basePtr ≤ wm (basePtr + s1OffRecTagPtr)
  recTag_le : wm (basePtr + s1OffRecTagPtr) + Fintype.card N.V * (gIList N E.T.KI).length ≤
    basePtr + (s1StaticWords S E libOff basePtr).length
  recAddr_ge : basePtr ≤ wm (basePtr + s1OffRecAddrPtr)
  recAddr_le : wm (basePtr + s1OffRecAddrPtr) +
    3 * E.P.W.arity (Fintype.card N.E) (Fintype.card N.I) ≤
    basePtr + (s1StaticWords S E libOff basePtr).length
  supInc_ge : basePtr ≤ wm (basePtr + s1OffSupIncPtr)
  supInc_le : wm (basePtr + s1OffSupIncPtr) + 2 * (Fintype.card N.V * Fintype.card N.E) ≤
    basePtr + (s1StaticWords S E libOff basePtr).length
  demInc_ge : basePtr ≤ wm (basePtr + s1OffDemIncPtr)
  demInc_le : wm (basePtr + s1OffDemIncPtr) + 2 * (Fintype.card N.V * Fintype.card N.I) ≤
    basePtr + (s1StaticWords S E libOff basePtr).length
  refEnd_ge : basePtr ≤ wm (basePtr + s1OffRefEndPtr)
  refEnd_le : wm (basePtr + s1OffRefEndPtr) + 2 * Fintype.card N.V ≤
    basePtr + (s1StaticWords S E libOff basePtr).length
  payFin_ge : basePtr ≤ wm (basePtr + s1OffPayFinPtr)
  payFin_le : wm (basePtr + s1OffPayFinPtr) + Fintype.card N.E ≤
    basePtr + (s1StaticWords S E libOff basePtr).length
  payGrd_ge : basePtr ≤ wm (basePtr + s1OffPayGrdPtr)
  payGrd_le : wm (basePtr + s1OffPayGrdPtr) + 2 * (2 * Fintype.card N.E) ≤
    basePtr + (s1StaticWords S E libOff basePtr).length
  padOrd_ge : basePtr ≤ wm (basePtr + s1OffPadOrdPtr)
  padOrd_le : wm (basePtr + s1OffPadOrdPtr) + 2 * (2 * Fintype.card N.I) ≤
    basePtr + (s1StaticWords S E libOff basePtr).length
  vertHdr_ge : basePtr ≤ wm (basePtr + s1OffVertHdrPtr)
  vertHdr_le : wm (basePtr + s1OffVertHdrPtr) + 10 * Fintype.card N.V ≤
    basePtr + (s1StaticWords S E libOff basePtr).length
  recTag_val : ∀ (v : Fin (Fintype.card N.V)) (g : Fin (gIList N E.T.KI).length),
    wm (wm (basePtr + s1OffRecTagPtr) + v.val * (gIList N E.T.KI).length + g.val) =
      (S1Inst.recKeys E.T).idxOf ((Fintype.equivFin N.V).symm v, (gIList N E.T.KI)[g.val])
  recAddr_val : ∀ k : Fin (E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)),
    let r := s1RecAddrSpec E.P k.val
    wm (wm (basePtr + s1OffRecAddrPtr) + 3 * k.val) = r.1 ∧
    wm (wm (basePtr + s1OffRecAddrPtr) + 3 * k.val + 1) = r.2.1 ∧
    wm (wm (basePtr + s1OffRecAddrPtr) + 3 * k.val + 2) = r.2.2
  supInc_val : ∀ (v : Fin (Fintype.card N.V)) (e : Fin (Fintype.card N.E)),
    wm (wm (basePtr + s1OffSupIncPtr) + 2 * (v.val * Fintype.card N.E + e.val)) =
      (if N.supSrc ((eIdx N).symm e) = (Fintype.equivFin N.V).symm v then 1 else 0) ∧
    wm (wm (basePtr + s1OffSupIncPtr) + 2 * (v.val * Fintype.card N.E + e.val) + 1) =
      (if N.supDst ((eIdx N).symm e) = (Fintype.equivFin N.V).symm v then 1 else 0)
  demInc_val : ∀ (v : Fin (Fintype.card N.V)) (i : Fin (Fintype.card N.I)),
    wm (wm (basePtr + s1OffDemIncPtr) + 2 * (v.val * Fintype.card N.I + i.val)) =
      (if N.demSrc ((iIdx N).symm i) = (Fintype.equivFin N.V).symm v then 1 else 0) ∧
    wm (wm (basePtr + s1OffDemIncPtr) + 2 * (v.val * Fintype.card N.I + i.val) + 1) =
      (if N.demDst ((iIdx N).symm i) = (Fintype.equivFin N.V).symm v then 1 else 0)
  refEnd_val : ∀ v : Fin (Fintype.card N.V),
    let ep := S1Inst.refEnd N ((Fintype.equivFin N.V).symm v)
    wm (wm (basePtr + s1OffRefEndPtr) + 2 * v.val) = (eIdx N ep.1 : ℕ) ∧
    wm (wm (basePtr + s1OffRefEndPtr) + 2 * v.val + 1) = ep.2.toNat
  payFin_val : ∀ k : Fin (Fintype.card N.E),
    wm (wm (basePtr + s1OffPayFinPtr) + k.val) =
      (eIdx N ((Finset.univ : Finset N.E).toList[k.val]'(by
        rw [(s1StaticBody_lengths_and_ptrs S E basePtr).1]; exact k.isLt)) : ℕ)
  payGrd_val : ∀ k : Fin (2 * Fintype.card N.E),
    let ep := (Finset.univ : Finset (N.E × Bool)).toList[k.val]'(by
      rw [(s1StaticBody_lengths_and_ptrs S E basePtr).2.1]; exact k.isLt)
    wm (wm (basePtr + s1OffPayGrdPtr) + 2 * k.val) = (eIdx N ep.1 : ℕ) ∧
    wm (wm (basePtr + s1OffPayGrdPtr) + 2 * k.val + 1) = ep.2.toNat
  padOrd_val : ∀ k : Fin (2 * Fintype.card N.I),
    let ip := (Finset.univ : Finset (N.I × Bool)).toList[k.val]'(by
      rw [(s1StaticBody_lengths_and_ptrs S E basePtr).2.2]; exact k.isLt)
    wm (wm (basePtr + s1OffPadOrdPtr) + 2 * k.val) = (iIdx N ip.1 : ℕ) ∧
    wm (wm (basePtr + s1OffPadOrdPtr) + 2 * k.val + 1) = ip.2.toNat

lemma s1BodyMemOK_of {N : WireNetworkSpec} {H' : ℝ}
    {S : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S}
    {libOff basePtr : ℕ} {wm : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm) :
    S1BodyMemOK S E libOff basePtr wm := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
    f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29⟩ := s1MemOK_extra hS1
  exact ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
    f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29⟩

/-- Heap representation of a single compiled `.repeatBlock` op. -/
def SymOpMem (wm : ℕ → ℕ) (base : ℕ) (op : SymOp) (hpLo hpHi : ℕ) : Prop :=
  match op with
  | .repeatBlock count xorMode tag args =>
      xorMode = false ∧
      wm base = 0 ∧ wm (base + 1) = count ∧ wm (base + 2) = 0 ∧ wm (base + 3) = tag ∧
      wm (base + 4) = 0 ∧ wm (base + 5) = args.length ∧
      hpLo ≤ wm (base + 6) ∧ wm (base + 6) + 2 * args.length ≤ hpHi ∧
      (∀ j : Fin args.length,
        wm (wm (base + 6) + 2 * j.val) = args[j.val].1 ∧
        wm (wm (base + 6) + 2 * j.val + 1) = args[j.val].2)
  | .s1Repeat _ _ _ _ _ => False

/-- Heap representation of a contiguous op list starting at `opsPtr`. -/
def SymOpsMem (wm : ℕ → ℕ) (opsPtr hpLo hpHi : ℕ) (ops : List SymOp) : Prop :=
  ∀ k : Fin ops.length, SymOpMem wm (opsPtr + 7 * k.val) ops[k.val] hpLo hpHi

lemma symOpsMem_nil (wm : ℕ → ℕ) (opsPtr hpLo hpHi : ℕ) :
    SymOpsMem wm opsPtr hpLo hpHi [] := fun k => Fin.elim0 k

lemma symOpMem_mono {wm base op lo1 hi1 lo2 hi2} (h1 : lo2 ≤ lo1) (h2 : hi1 ≤ hi2)
    (h : SymOpMem wm base op lo1 hi1) : SymOpMem wm base op lo2 hi2 := by
  cases op with
  | repeatBlock c x t a =>
    rcases h with ⟨hx, w0, w1, w2, w3, w4, w5, hl, hh, ha⟩
    exact ⟨hx, w0, w1, w2, w3, w4, w5, le_trans h1 hl, le_trans hh h2, ha⟩
  | s1Repeat _ _ _ _ _ => exact False.elim h

lemma symOpsMem_mono {wm opsPtr lo1 hi1 lo2 hi2 ops} (h1 : lo2 ≤ lo1) (h2 : hi1 ≤ hi2)
    (h : SymOpsMem wm opsPtr lo1 hi1 ops) : SymOpsMem wm opsPtr lo2 hi2 ops := fun k =>
  symOpMem_mono h1 h2 (h k)

lemma symOpMem_frame {wm1 wm2 base op lo hi}
    (h : SymOpMem wm1 base op lo hi)
    (hH : ∀ x, base ≤ x → x < base + 7 → wm2 x = wm1 x)
    (hA : ∀ x, lo ≤ x → x < hi → wm2 x = wm1 x) :
    SymOpMem wm2 base op lo hi := by
  cases op with
  | repeatBlock c x t a =>
    rcases h with ⟨hx, w0, w1, w2, w3, w4, w5, hl, hh, ha⟩
    have h6 : wm2 (base + 6) = wm1 (base + 6) := hH (base + 6) (by omega) (by omega)
    refine ⟨hx, (hH base (by omega) (by omega)).trans w0,
      (hH (base + 1) (by omega) (by omega)).trans w1,
      (hH (base + 2) (by omega) (by omega)).trans w2,
      (hH (base + 3) (by omega) (by omega)).trans w3,
      (hH (base + 4) (by omega) (by omega)).trans w4,
      (hH (base + 5) (by omega) (by omega)).trans w5,
      by omega, by omega, fun j => ?_⟩
    rw [h6]
    exact ⟨(hA _ (by omega) (by omega)).trans (ha j).1,
      (hA _ (by omega) (by omega)).trans (ha j).2⟩
  | s1Repeat _ _ _ _ _ => exact False.elim h

lemma symOpsMem_frame {wm1 wm2 opsPtr lo hi ops}
    (h : SymOpsMem wm1 opsPtr lo hi ops)
    (hH : ∀ x, opsPtr ≤ x → x < opsPtr + 7 * ops.length → wm2 x = wm1 x)
    (hA : ∀ x, lo ≤ x → x < hi → wm2 x = wm1 x) :
    SymOpsMem wm2 opsPtr lo hi ops := fun k =>
  symOpMem_frame (h k) (fun x hx1 hx2 => hH x (by omega) (by omega)) hA

lemma symOpsMem_snoc {wm opsPtr lo1 mid1 hi1 ops op}
    (hPre : SymOpsMem wm opsPtr lo1 mid1 ops)
    (hOp : SymOpMem wm (opsPtr + 7 * ops.length) op mid1 hi1)
    (hLe : lo1 ≤ mid1) (hLe2 : mid1 ≤ hi1) :
    SymOpsMem wm opsPtr lo1 hi1 (ops ++ [op]) := by
  intro k
  by_cases hk : k.val < ops.length
  · have := symOpMem_mono le_rfl hLe2 (hPre ⟨k.val, hk⟩)
    simpa [List.getElem_append_left hk] using this
  · have hk_eq : k.val = ops.length := by
      have hk' := k.isLt; simp only [List.length_append, List.length_singleton] at hk'
      omega
    have := symOpMem_mono hLe le_rfl hOp
    simpa [hk_eq] using this

lemma symOpsMem_append {wm opsPtr lo1 mid1 hi1 ops1 ops2}
    (h1 : SymOpsMem wm opsPtr lo1 mid1 ops1)
    (h2 : SymOpsMem wm (opsPtr + 7 * ops1.length) mid1 hi1 ops2)
    (hLe1 : lo1 ≤ mid1) (hLe2 : mid1 ≤ hi1) :
    SymOpsMem wm opsPtr lo1 hi1 (ops1 ++ ops2) := by
  intro k
  by_cases hk : k.val < ops1.length
  · have := symOpMem_mono le_rfl hLe2 (h1 ⟨k.val, hk⟩)
    simpa [List.getElem_append_left hk] using this
  · have hk2 : k.val - ops1.length < ops2.length := by
      have hkl : k.val < ops1.length + ops2.length := by simpa [List.length_append] using k.isLt
      omega
    have hidx : opsPtr + 7 * k.val = opsPtr + 7 * ops1.length + 7 * (k.val - ops1.length) := by
      omega
    have := symOpMem_mono hLe1 le_rfl (h2 ⟨k.val - ops1.length, hk2⟩)
    simpa [List.getElem_append_right (by omega : ops1.length ≤ k.val), hidx] using this

lemma recAddr_eq_of_s1RecAddrSpec {N : WireNetworkSpec} {H' : ℝ}
    {T : RatS1Template N H'} (I : S1Inst T) (k : ℕ)
    (hk : k < I.P.W.arity (Fintype.card N.E) (Fintype.card N.I)) :
    let _nE := Fintype.card N.E; let nI := Fintype.card N.I; let W := I.P.W
    let r := s1RecAddrSpec I.P k
    I.recAddr k =
      if r.1 = 0 then
        (I.cOff + (I.Wc - 1) * (I.CS + 2) + r.2.1, I.Wc * (I.CS + 2))
      else if r.1 = 1 then
        (I.nIn + r.2.1, I.recSize)
      else if r.1 = 2 then
        (I.sOff + (I.selGrid.S + r.2.1) * I.selGrid.cs + r.2.2, I.selGrid.S * I.selGrid.cs)
      else if r.1 = 3 ∨ r.1 = 4 then
        let side := r.1 - 3
        (I.pOff + (2 * r.2.1 + side) * I.paySize + (I.Spay + r.2.2 / 2) * (W.bS + 3) +
          r.2.2 % 2, I.Spay * (W.bS + 3))
      else
        let side := r.1 - 5
        (I.dOff + (2 * r.2.1 + side) * I.padSize + r.2.2,
          if h : r.2.1 < nI then T.d_vec I.gI ((iIdx N).symm ⟨r.2.1, h⟩) else 0) := by
  intro _nE nI W r
  let nE := Fintype.card N.E
  have ho_chain : W.oJ nE ≤ W.oS nE ∧ W.oS nE ≤ W.oSS nE ∧ W.oSS nE ≤ W.oInc nE ∧
      W.oInc nE ≤ W.oSel nE ∧ W.oSel nE ≤ W.oPS nE ∧ W.oPS nE ≤ W.oPD nE ∧
      W.oPD nE ≤ W.oDS nE ∧ W.oDS nE ≤ W.oDD nE nI := by
    simp only [RecWidths.oS, RecWidths.oSS, RecWidths.oInc, RecWidths.oSel, RecWidths.oPS,
      RecWidths.oPD, RecWidths.oDS, RecWidths.oDD]
    omega
  by_cases h1 : k < I.P.W.oJ (Fintype.card N.E)
  · have hdiv : k / I.P.W.kb < (pickConstsOf T I.P.W.ib).nE :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
    have hmod : k % I.P.W.kb < pickKB (pickConstsOf T I.P.W.ib) := by
      rw [← I.P.hkb]; exact Nat.mod_lt _ (I.P.hkb ▸ pickKB_pos _)
    have hr : r = (0, (pickOut (pickConstsOf T I.P.W.ib) ⟨k / I.P.W.kb, hdiv⟩
        ⟨k % I.P.W.kb, hmod⟩ : ℕ), 0) := by dsimp only [r, s1RecAddrSpec]; rw [dif_pos h1]
    rw [hr]; dsimp only; rw [if_pos rfl]
    simp only [S1Inst.recAddr, S1Inst.nE, S1Inst.cc]
    rw [if_pos h1]; exact Prod.ext (dif_pos ⟨hdiv, hmod⟩) rfl
  · by_cases h2 : k < I.P.W.oSel (Fintype.card N.E)
    · have hr : r = (1, k - I.P.W.oJ (Fintype.card N.E), 0) := by
        dsimp only [r, s1RecAddrSpec]; rw [dif_neg h1, dif_pos h2]
      rw [hr]; dsimp only; rw [if_neg (by decide), if_pos rfl]
      simp only [S1Inst.recAddr, S1Inst.nE]; rw [if_neg h1]
      by_cases hs : k < I.P.W.oS (Fintype.card N.E)
      · rw [if_pos hs]
      · rw [if_neg hs]
        by_cases hss : k < I.P.W.oSS (Fintype.card N.E)
        · rw [if_pos hss]; dsimp only [S1Inst.rS, RecWidths.oS] at hs hss ⊢; congr 1; omega
        · rw [if_neg hss]
          by_cases hinc : k < I.P.W.oInc (Fintype.card N.E)
          · rw [if_pos hinc]
            dsimp only [S1Inst.rSS, RecWidths.oS, RecWidths.oSS] at hs hss hinc ⊢; congr 1; omega
          · rw [if_neg hinc, if_pos h2]
            dsimp only [S1Inst.rInc, S1Inst.nE, RecWidths.oS, RecWidths.oSS,
              RecWidths.oInc] at hs hss hinc h2 ⊢
            congr 1; omega
    · have hns : ¬ k < I.P.W.oS (Fintype.card N.E) := by dsimp only [nE, W] at ho_chain; omega
      have hnss : ¬ k < I.P.W.oSS (Fintype.card N.E) := by dsimp only [nE, W] at ho_chain; omega
      have hninc : ¬ k < I.P.W.oInc (Fintype.card N.E) := by dsimp only [nE, W] at ho_chain; omega
      by_cases h3 : k < I.P.W.oPS (Fintype.card N.E)
      · have hr : r = (2, (k - I.P.W.oSel (Fintype.card N.E)) / 2,
            (k - I.P.W.oSel (Fintype.card N.E)) % 2) := by
          dsimp only [r, s1RecAddrSpec]; rw [dif_neg h1, dif_neg h2, dif_pos h3]
        rw [hr]; dsimp only; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
        simp only [S1Inst.recAddr, S1Inst.nE]
        rw [if_neg h1, if_neg hns, if_neg hnss, if_neg hninc, if_neg h2, if_pos h3]; rfl
      · by_cases h4 : k < I.P.W.oPD (Fintype.card N.E)
        · have hr : r = (3, (k - I.P.W.oPS (Fintype.card N.E)) / (2 * I.P.W.Sm),
              (k - I.P.W.oPS (Fintype.card N.E)) % (2 * I.P.W.Sm)) := by
            dsimp only [r, s1RecAddrSpec]; rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
          have hdiv : (k - I.P.W.oPS (Fintype.card N.E)) / (2 * I.P.W.Sm) < Fintype.card N.E :=
            Nat.div_lt_of_lt_mul (by
              have : I.P.W.oPD (Fintype.card N.E) =
                  I.P.W.oPS (Fintype.card N.E) + Fintype.card N.E * (2 * I.P.W.Sm) := rfl
              rw [Nat.mul_comm]; omega)
          rw [hr]; dsimp only
          rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (Or.inl rfl)]
          simp only [S1Inst.recAddr, S1Inst.nE]
          rw [if_neg h1, if_neg hns, if_neg hnss, if_neg hninc, if_neg h2, if_neg h3, if_pos h4,
            dif_pos hdiv]
          simp only [S1Inst.payGrid, Bool.toNat_false, Nat.sub_self, Nat.add_zero,
            Equiv.apply_symm_apply, Fin.val_mk]; rfl
        · by_cases h5 : k < I.P.W.oDS (Fintype.card N.E)
          · have hr : r = (4, (k - I.P.W.oPD (Fintype.card N.E)) / (2 * I.P.W.Sm),
                (k - I.P.W.oPD (Fintype.card N.E)) % (2 * I.P.W.Sm)) := by
              dsimp only [r, s1RecAddrSpec]
              rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos h5]
            have hdiv : (k - I.P.W.oPD (Fintype.card N.E)) / (2 * I.P.W.Sm) < Fintype.card N.E :=
              Nat.div_lt_of_lt_mul (by
                have : I.P.W.oDS (Fintype.card N.E) =
                    I.P.W.oPD (Fintype.card N.E) + Fintype.card N.E * (2 * I.P.W.Sm) := rfl
                rw [Nat.mul_comm]; omega)
            rw [hr]; dsimp only
            rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (Or.inr rfl)]
            simp only [S1Inst.recAddr, S1Inst.nE]
            rw [if_neg h1, if_neg hns, if_neg hnss, if_neg hninc, if_neg h2, if_neg h3, if_neg h4,
              if_pos h5, dif_pos hdiv]
            simp only [S1Inst.payGrid, Bool.toNat_true, Equiv.apply_symm_apply,
              Fin.val_mk]; rfl
          · by_cases h6 : k < I.P.W.oDD (Fintype.card N.E) (Fintype.card N.I)
            · have hr : r = (5, (k - I.P.W.oDS (Fintype.card N.E)) / I.P.W.dm,
                  (k - I.P.W.oDS (Fintype.card N.E)) % I.P.W.dm) := by
                dsimp only [r, s1RecAddrSpec]
                rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_pos h6]
              have hdiv : (k - I.P.W.oDS (Fintype.card N.E)) / I.P.W.dm < Fintype.card N.I :=
                Nat.div_lt_of_lt_mul (by
                  have : I.P.W.oDD (Fintype.card N.E) (Fintype.card N.I) =
                      I.P.W.oDS (Fintype.card N.E) + Fintype.card N.I * I.P.W.dm := rfl
                  rw [Nat.mul_comm]; omega)
              rw [hr]; dsimp only
              rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
              simp only [S1Inst.recAddr, S1Inst.nE, S1Inst.nI]
              rw [if_neg h1, if_neg hns, if_neg hnss, if_neg hninc, if_neg h2, if_neg h3,
                if_neg h4, if_neg h5, if_pos h6, dif_pos hdiv, dif_pos hdiv]
              simp only [S1Inst.padOff, Bool.toNat_false, Nat.sub_self, Nat.add_zero,
                Equiv.apply_symm_apply, Fin.val_mk]
            · have hr : r = (6, (k - I.P.W.oDD (Fintype.card N.E) (Fintype.card N.I)) / I.P.W.dm,
                  (k - I.P.W.oDD (Fintype.card N.E) (Fintype.card N.I)) % I.P.W.dm) := by
                dsimp only [r, s1RecAddrSpec]
                rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h6]
              have hdiv : (k - I.P.W.oDD (Fintype.card N.E) (Fintype.card N.I)) / I.P.W.dm <
                  Fintype.card N.I :=
                Nat.div_lt_of_lt_mul (by
                  have : I.P.W.arity (Fintype.card N.E) (Fintype.card N.I) =
                      I.P.W.oDD (Fintype.card N.E) (Fintype.card N.I) +
                        Fintype.card N.I * I.P.W.dm := rfl
                  rw [Nat.mul_comm]; omega)
              rw [hr]; dsimp only
              rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
              simp only [S1Inst.recAddr, S1Inst.nE, S1Inst.nI]
              rw [if_neg h1, if_neg hns, if_neg hnss, if_neg hninc, if_neg h2, if_neg h3,
                if_neg h4, if_neg h5, if_neg h6, dif_pos hdiv, dif_pos hdiv]
              simp only [S1Inst.padOff, Bool.toNat_true, Equiv.apply_symm_apply, Fin.val_mk]
lemma evalMemStmt_hS1PairAssign {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {e5 e6 : HExpr} {v5 v6 : ℕ} (hd5 : e5.depth ≤ 32) (hd6 : e6.depth ≤ 32)
    (hv5 : e5.VarsIn 32 (2 ^ w)) (hv6 : e6.VarsIn 32 (2 ^ w))
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hl5 : e5.LoadsGe 32 w R A Dc wm) (he5 : evalHExpr w R A Dc wm e5 = some v5)
    (hl6 : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvTmp5 → wm' x = wm x) →
      e6.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' e6 = some v6)
    {rem : ℕ} (hrem : hExprCost w e5 + hExprCost w e6 + 48 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [hAssign dvTmp5 e5, hAssign dvTmp6 e6]) wm om rem =
        some (wm', om, rem') ∧
      rem - (hExprCost w e5 + hExprCost w e6 + 48) ≤ rem' ∧
      wm' dvTmp5 = v5 ∧ wm' dvTmp6 = v6 ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp5 → x ≠ dvTmp6 → wm' x = wm x) := by
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (dst := dvTmp5) (om := om) (rem := rem) hw hd5 hv5 hwm hl5 he5 (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
  have h6 := hl6 wm1 (fun x hx h5 => hfr1 x hx h5)
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hAssign (dst := dvTmp6) (om := om) (rem := rem1) hw hd6 hv6 hwm1_lt h6.1 h6.2
      (by omega)
  refine ⟨wm2, rem2, hMemStmt_seq_eq hw hwm hev1 hev2, by omega,
    (hfr2 dvTmp5 (by decide) (by decide)).trans hv1, hv2, fun x hx h5 h6' =>
      (hfr2 x hx h6').trans (hfr1 x hx h5)⟩

/-- Emit `I.recCon (tagRec I.P)` shifted by `libOff` into `dvS1OpsPtr`/`dvHeap`. -/
def hS1EmitRecCon : MemStmt :=
  let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
  let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
  mSeqList
    [ hPushOpHdr (eV dvS1Depth)
        (eAdd (tbl s1OffTagRec)
          (eLoad (eAdd (tbl s1OffRecTagPtr)
            (eAdd (eMul (eV dvS1Vert) (tbl s1OffGICnt)) (eV dvS1GI)))))
        (tbl s1OffArity),
      hForRange dvI dvIBnd (eC 0) (tbl s1OffArity)
        (mSeqList
          [ hAssign dvTmp1
              (eAdd (tbl s1OffRecAddrPtr) (eMul (eC 3) (eV dvI))),
            hAssign dvTmp2 (eLoad (eV dvTmp1)),
            hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
            hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))),
            hIfZero (eV dvTmp2)
              (mSeqList
                [ hAssign dvTmp5
                    (eAdd (loc s1LocCOff)
                      (eAdd (eMul (eSub (eV dvS1Wc) (eC 1)) (eAdd (tbl s1OffCS) (eC 2)))
                        (eV dvTmp3))),
                  hAssign dvTmp6
                    (eMul (eV dvS1Wc) (eAdd (tbl s1OffCS) (eC 2))) ])
              (hIfZero (eSub (eV dvTmp2) (eC 1))
                (mSeqList
                  [ hAssign dvTmp5 (eAdd (loc s1LocNIn) (eV dvTmp3)),
                    hAssign dvTmp6 (loc s1LocRecSize) ])
                (hIfZero (eSub (eV dvTmp2) (eC 2))
                  (mSeqList
                    [ hAssign dvTmp5
                        (eAdd (loc s1LocSOff)
                          (eAdd (eMul (eAdd (loc s1LocSelS) (eV dvTmp3)) (loc s1LocSelCs))
                            (eV dvTmp4))),
                      hAssign dvTmp6 (eMul (loc s1LocSelS) (loc s1LocSelCs)) ])
                  (hIfZero (eUlt (eV dvTmp2) (eC 5))
                    (mSeqList
                      [ hAssign dvTmp5
                          (eAdd (loc s1LocDOff)
                            (eAdd (eMul (eAdd (eMul (eC 2) (eV dvTmp3))
                                (eSub (eV dvTmp2) (eC 5))) (loc s1LocPadSize))
                              (eV dvTmp4))),
                        hAssign dvTmp6
                          (eLoad (eAdd (tbl s1OffDVecPtr)
                            (eAdd (eMul (eV dvS1GI) (tbl s1OffNI)) (eV dvTmp3)))) ])
                    (mSeqList
                      [ hAssign dvTmp5
                          (eAdd (loc s1LocPOff)
                            (eAdd (eMul (eAdd (eMul (eC 2) (eV dvTmp3))
                                (eSub (eV dvTmp2) (eC 3))) (loc s1LocPaySize))
                              (eAdd (eMul (eAdd (loc s1LocSpay) (eDiv (eV dvTmp4) (eC 2)))
                                  (loc s1LocPayCs))
                                (eMod (eV dvTmp4) (eC 2))))),
                        hAssign dvTmp6 (eMul (loc s1LocSpay) (loc s1LocPayCs)) ])))),
            hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvI))) (eV dvTmp5),
            hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvI)) (eC 1))) (eV dvTmp6) ]) ]

lemma hS1EmitRecCon_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hS1EmitRecCon.AllSlotsLt (2 ^ w) := by
  dsimp only [hS1EmitRecCon]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hPushOpHdr_allSlotsLt w h32 h200 (by decide) (by decide) (by decide)
      (dv200 h200)
      ⟨⟨(dv200 h200), trivial⟩, ⟨⟨(dv200 h200), trivial⟩,
        ⟨⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩, (dv200 h200)⟩⟩⟩
      ⟨(dv200 h200), trivial⟩
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32 (dv200 h200) (dvLt h200)
      (by decide) (by decide) trivial ⟨(dv200 h200), trivial⟩ ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide) ⟨⟨(dv200 h200),
        trivial⟩, ⟨trivial, (dv200 h200)⟩⟩
    · exact hAssign_allSlotsLt w dvTmp2 _ (dvLt h200) h32 (by decide) (dv200 h200)
    · exact hAssign_allSlotsLt w dvTmp3 _ (dvLt h200) h32 (by decide) ⟨(dv200 h200),
        trivial⟩
    · exact hAssign_allSlotsLt w dvTmp4 _ (dvLt h200) h32 (by decide) ⟨(dv200 h200),
        trivial⟩
    · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200) ?_ ?_
      · refine hAllSlotsLt_mSeqList _ fun b hb => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact hAssign_allSlotsLt w dvTmp5 _ (dvLt h200) h32 (by decide) ⟨⟨(dv200 h200), trivial⟩,
            ⟨⟨⟨(dv200 h200), trivial⟩, ⟨⟨(dv200 h200),
            trivial⟩, trivial⟩⟩, (dv200 h200)⟩⟩
        · exact hAssign_allSlotsLt w dvTmp6 _ (dvLt h200) h32 (by decide) ⟨(dv200 h200),
            ⟨⟨(dv200 h200), trivial⟩, trivial⟩⟩
      · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) ⟨(dv200 h200), trivial⟩ ?_ ?_
        · refine hAllSlotsLt_mSeqList _ fun b hb => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact hAssign_allSlotsLt w dvTmp5 _ (dvLt h200) h32 (by decide) ⟨⟨(dv200 h200),
              trivial⟩, (dv200 h200)⟩
          · exact hAssign_allSlotsLt w dvTmp6 _ (dvLt h200) h32 (by decide) ⟨(dv200 h200), trivial⟩
        · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) ⟨(dv200 h200), trivial⟩
            ?_ ?_
          · refine hAllSlotsLt_mSeqList _ fun b hb => ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · exact hAssign_allSlotsLt w dvTmp5 _ (dvLt h200) h32 (by decide) ⟨⟨(dv200 h200),
                trivial⟩, ⟨⟨⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩,
                ⟨(dv200 h200), trivial⟩⟩, (dv200 h200)⟩⟩
            · exact hAssign_allSlotsLt w dvTmp6 _ (dvLt h200) h32 (by decide) ⟨⟨(dv200 h200),
                trivial⟩, ⟨(dv200 h200), trivial⟩⟩
          · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) ⟨(dv200 h200), trivial⟩
              ?_ ?_
            · refine hAllSlotsLt_mSeqList _ fun b hb => ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl
              · exact hAssign_allSlotsLt w dvTmp5 _ (dvLt h200) h32 (by decide) ⟨⟨(dv200 h200),
                  trivial⟩, ⟨⟨⟨⟨trivial, (dv200 h200)⟩, ⟨(dv200 h200), trivial⟩⟩, ⟨(dv200 h200),
                  trivial⟩⟩, (dv200 h200)⟩⟩
              · exact hAssign_allSlotsLt w dvTmp6 _ (dvLt h200) h32 (by decide) ⟨⟨(dv200 h200),
                  trivial⟩, ⟨⟨(dv200 h200), ⟨(dv200 h200),
                  trivial⟩⟩, (dv200 h200)⟩⟩
            · refine hAllSlotsLt_mSeqList _ fun b hb => ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl
              · exact hAssign_allSlotsLt w dvTmp5 _ (dvLt h200) h32 (by decide) ⟨⟨(dv200 h200),
                  trivial⟩, ⟨⟨⟨⟨trivial, (dv200 h200)⟩, ⟨(dv200 h200), trivial⟩⟩, ⟨(dv200 h200),
                  trivial⟩⟩, ⟨⟨⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), trivial⟩⟩, ⟨(dv200 h200),
                  trivial⟩⟩, ⟨(dv200 h200), trivial⟩⟩⟩⟩
              · exact hAssign_allSlotsLt w dvTmp6 _ (dvLt h200) h32 (by decide) ⟨⟨(dv200 h200),
                  trivial⟩, ⟨(dv200 h200), trivial⟩⟩
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200),
        ⟨trivial, (dv200 h200)⟩⟩ (dv200 h200)
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide) ⟨(dv200 h200),
        ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩ (dv200 h200)

lemma hS1EmitRecCon_maxConst {Bnd : ℕ} (h60 : 60 < Bnd) :
    hS1EmitRecCon.maxConst < Bnd := by
  dsimp only [hS1EmitRecCon]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hPushOpHdr_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst, s1OffTagRec, s1OffRecTagPtr, s1OffGICnt]; omega)
      (by simp [HExpr.maxConst, s1OffArity]; omega)
  · rw [hForRange_maxConst]
    refine Nat.max_lt.mpr ⟨by simp [HExpr.maxConst]; omega, Nat.max_lt.mpr
      ⟨by simp [HExpr.maxConst, s1OffArity]; omega, Nat.max_lt.mpr ⟨by omega, ?_⟩⟩⟩
    refine mSeqList_maxConst_lt _ (by omega) fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hAssign_maxConst, HExpr.maxConst, s1OffRecAddrPtr]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · repeat' (rw [hIfZero_maxConst]; refine Nat.max_lt.mpr ⟨?_, Nat.max_lt.mpr ⟨?_, ?_⟩⟩)
      all_goals
        first
        | (refine mSeqList_maxConst_lt _ (by omega) fun b hb => ?_
           simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
           rcases hb with rfl | rfl <;>
             simp [hAssign_maxConst, HExpr.maxConst, s1LocCOff, s1OffCS, s1LocNIn, s1LocRecSize,
               s1LocSOff, s1LocSelS, s1LocSelCs, s1LocDOff, s1LocPadSize, s1OffDVecPtr, s1OffNI,
               s1LocPOff, s1LocPaySize, s1LocSpay, s1LocPayCs] <;> omega)
        | (simp [HExpr.maxConst]; omega)
    · simp [hStore_maxConst, HExpr.maxConst]; omega
    · simp [hStore_maxConst, HExpr.maxConst]; omega

def s1EmitRecConCost (arity w : ℕ) : ℕ :=
  pushOpHdrCost w + 150 * w + 1500 + arity * (900 * w + 5500)

private lemma s1RecAddrSpec_props {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (P : SymS1Params T) (k : ℕ) (hk : k < P.W.arity (Fintype.card N.E) (Fintype.card N.I)) :
    let nE := Fintype.card N.E; let nI := Fintype.card N.I; let W := P.W
    let r := s1RecAddrSpec P k
    r.1 ≤ 6 ∧
    (r.1 = 0 → k < W.oJ nE ∧ r.2.1 < pickCS (pickConstsOf T W.ib)) ∧
    (r.1 = 1 → W.oJ nE ≤ k ∧ k < W.oSel nE ∧ r.2.1 = k - W.oJ nE) ∧
    (r.1 = 2 → W.oSel nE ≤ k ∧ k < W.oPS nE ∧ r = (2, (k - W.oSel nE) / 2, (k - W.oSel nE) % 2)) ∧
    (r.1 ≠ 0 → r.1 ≠ 1 → r.1 ≠ 2 → W.oPS nE ≤ k) ∧
    (r.1 = 3 ∨ r.1 = 4 → r.1 - 3 < 2 ∧ r.2.1 < nE ∧ r.2.2 < 2 * W.Sm) ∧
    (r.1 = 5 ∨ r.1 = 6 → r.1 - 5 < 2 ∧ r.2.1 < nI ∧ r.2.2 < W.dm) := by
  intro nE nI W r
  have div_mod : ∀ a b c : ℕ, a < b * c → a / c < b ∧ a % c < c := fun a b c h => by
    have hc : 0 < c := by by_contra h0; have : c = 0 := (by omega); subst this; simp at h
    exact ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h), Nat.mod_lt _ hc⟩
  dsimp only [r, s1RecAddrSpec]
  by_cases h1 : k < W.oJ nE
  · rw [dif_pos h1]; dsimp only
    exact ⟨by decide, fun _ => ⟨h1, (pickOut _ _ _).isLt⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h _ _ => absurd rfl h, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
  · rw [dif_neg h1]
    by_cases h2 : k < W.oSel nE
    · rw [dif_pos h2]; dsimp only
      exact ⟨by decide, fun h => absurd h (by decide), fun _ => ⟨by omega, h2, rfl⟩, fun h => absurd
        h
        (by decide),
        fun _ h _ => absurd rfl h, fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
    · rw [dif_neg h2]
      by_cases h3 : k < W.oPS nE
      · rw [dif_pos h3]; dsimp only
        exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => ⟨by omega, h3, rfl⟩, fun _ _ h => absurd rfl h,
          fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
      · rw [dif_neg h3]
        by_cases h4 : k < W.oPD nE
        · rw [dif_pos h4]; dsimp only
          have hd := div_mod (k - W.oPS nE) nE (2 * W.Sm)
            (by have : W.oPD nE = W.oPS nE + nE * (2 * W.Sm) := rfl; omega)
          exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide), fun
            h => absurd h (by decide),
            fun _ _ _ => by omega, fun _ => ⟨by decide, hd⟩,
            fun h => absurd h (by decide)⟩
        · rw [dif_neg h4]
          by_cases h5 : k < W.oDS nE
          · rw [dif_pos h5]; dsimp only
            have hd := div_mod (k - W.oPD nE) nE (2 * W.Sm)
              (by have : W.oDS nE = W.oPD nE + nE * (2 * W.Sm) := rfl; omega)
            exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide), fun
              h => absurd h (by decide),
              fun _ _ _ => by omega, fun _ => ⟨by decide, hd⟩,
              fun h => absurd h (by decide)⟩
          · rw [dif_neg h5]
            by_cases h6 : k < W.oDD nE nI
            · rw [dif_pos h6]; dsimp only
              have hd := div_mod (k - W.oDS nE) nI W.dm
                (by have : W.oDD nE nI = W.oDS nE + nI * W.dm := rfl; omega)
              exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide), fun
                h => absurd h (by decide),
                fun _ _ _ => by omega, fun h => absurd h (by decide),
                fun _ => ⟨by decide, hd⟩⟩
            · rw [dif_neg h6]; dsimp only
              have hd := div_mod (k - W.oDD nE nI) nI W.dm
                (by
                  change k < W.arity nE nI at hk
                  have : W.arity nE nI = W.oDD nE nI + nI * W.dm := rfl; omega)
              exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide), fun
                h => absurd h (by decide),
                fun _ _ _ => by omega, fun h => absurd h (by decide),
                fun _ => ⟨by decide, hd⟩⟩

private lemma recCon_b56_cost_le (w : ℕ) :
    ((((hExprCost w (eV dvTmp2) + 24) +
      (hExprCost w (eSub (eV dvTmp2) (eC 1)) + 24)) +
      (hExprCost w (eSub (eV dvTmp2) (eC 2)) + 24)) +
      (hExprCost w (eUlt (eV dvTmp2) (eC 5)) + 24)) + (450 * w + 2000) ≤
    600 * w + 3000 := by
  dsimp only [hExprCost]; omega

private lemma recCon_step14_cost_le (w : ℕ) :
    (((hExprCost w (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffRecAddrPtr)))
          (eMul (eC 3) (eV dvI))) + 24) +
      (hExprCost w (eLoad (eV dvTmp1)) + 24)) +
      (hExprCost w (eLoad (eAdd (eV dvTmp1) (eC 1))) + 24)) +
      (hExprCost w (eLoad (eAdd (eV dvTmp1) (eC 2))) + 24) ≤ 100 * w + 1000 := by
  dsimp only [hExprCost]; omega

private lemma recCon_step14 {w R A u : ℕ} {Dc wm' om' : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w) {basePtr raP k s0 s1 s2 : ℕ} (hBase200 : 200 ≤ basePtr)
    (hHdrW : basePtr + s1OffRecAddrPtr < 2 ^ w) (hra_ge : 200 ≤ raP)
    (hra_le : raP + 3 * k + 3 < 2 ^ w) (hk_half : k < 2 ^ (w - 1))
    (hwm' : ∀ x, wm' x < 2 ^ w) (hTbl : wm' dvTblPtr = basePtr) (hi' : wm' dvI = k)
    (hraP : wm' (basePtr + s1OffRecAddrPtr) = raP) (h0 : wm' (raP + 3 * k) = s0)
    (h1 : wm' (raP + 3 * k + 1) = s1) (h2 : wm' (raP + 3 * k + 2) = s2)
    {rem' : ℕ} (hrem' : 100 * w + 1000 ≤ rem') :
    ∃ wmB4 remB4,
      evalMemStmt w R A u Dc
        (mSeqList
          [ hAssign dvTmp1 (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffRecAddrPtr)))
              (eMul (eC 3) (eV dvI))),
            hAssign dvTmp2 (eLoad (eV dvTmp1)),
            hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
            hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))) ])
        wm' om' rem' = some (wmB4, om', remB4) ∧
      rem' - (100 * w + 1000) ≤ remB4 ∧
      wmB4 dvTmp2 = s0 ∧ wmB4 dvTmp3 = s1 ∧ wmB4 dvTmp4 = s2 ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4] → wmB4 x = wm' x) := by
  obtain ⟨hl_raP, he_raP⟩ := hLoadTbl_eval (R := R) (A := A) (Dc := Dc) (dvLt h200)
    hHdrW (by omega) hTbl hraP
  have heB1 : evalHExpr w R A Dc wm'
      (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffRecAddrPtr))) (eMul (eC 3) (eV dvI))) =
      some (raP + 3 * k) :=
    evalHExpr_add he_raP (evalHExpr_mul (emit_eC (by omega)) (emit_eV hi') (by omega) hk_half)
      (by omega)
  obtain ⟨wmB1, remB1, hevB1, hremB1, hvB1, hfrB1⟩ :=
    evalMemStmt_hAssign (dst := dvTmp1) (e := eAdd (eLoad (eAdd (eV dvTblPtr)
      (eC s1OffRecAddrPtr))) (eMul (eC 3) (eV dvI))) (om := om') (rem := rem')
      (by omega) (by decide) ⟨⟨(dv200 h200), trivial⟩, ⟨trivial, (dv200 h200)⟩⟩ hwm'
      ⟨hl_raP, ⟨trivial, trivial⟩⟩ heB1 (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremB1
  have hwmB1_lt := (evalMemStmt_props w R A u Dc (by omega) rem' _ wm' om' wmB1 om' remB1 hevB1
    hwm').2
  obtain ⟨wmB2, remB2, hevB2, hremB2, hvB2, hfrB2⟩ :=
    evalMemStmt_hAssign (dst := dvTmp2) (e := eLoad (eV dvTmp1)) (om := om') (rem := remB1)
      (by omega) (by decide) (dv200 h200) hwmB1_lt ⟨trivial, raP + 3 * k, emit_eV hvB1, by omega⟩
      ((evalHExpr_load (emit_eV hvB1)).trans
        (by rw [(hfrB1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans h0]))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremB2
  have hwmB2_lt := (evalMemStmt_props w R A u Dc (by omega) remB1 _ wmB1 om' wmB2 om' remB2 hevB2
    hwmB1_lt).2
  have hmB2_t1 : wmB2 dvTmp1 = raP + 3 * k := (hfrB2 dvTmp1 (by decide) (by decide)).trans hvB1
  have heB3 : evalHExpr w R A Dc wmB2 (eAdd (eV dvTmp1) (eC 1)) = some (raP + 3 * k + 1) :=
    evalHExpr_add (emit_eV hmB2_t1) (emit_eC (by omega)) (by omega)
  obtain ⟨wmB3, remB3, hevB3, hremB3, hvB3, hfrB3⟩ :=
    evalMemStmt_hAssign (dst := dvTmp3) (e := eLoad (eAdd (eV dvTmp1) (eC 1)))
      (om := om') (rem := remB2) (by omega) (by decide) ⟨(dv200 h200), trivial⟩ hwmB2_lt
      ⟨⟨trivial, trivial⟩, _, heB3, by omega⟩
      ((evalHExpr_load heB3).trans (by
        rw [(hfrB2 _ (by omega) (by dsimp only [dvTmp2]; omega)).trans
          ((hfrB1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans h1)]))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremB3
  have hwmB3_lt := (evalMemStmt_props w R A u Dc (by omega) remB2 _ wmB2 om' wmB3 om' remB3 hevB3
    hwmB2_lt).2
  have hmB3_t1 : wmB3 dvTmp1 = raP + 3 * k := (hfrB3 dvTmp1 (by decide) (by decide)).trans hmB2_t1
  have heB4 : evalHExpr w R A Dc wmB3 (eAdd (eV dvTmp1) (eC 2)) = some (raP + 3 * k + 2) :=
    evalHExpr_add (emit_eV hmB3_t1) (emit_eC (by omega)) (by omega)
  obtain ⟨wmB4, remB4, hevB4, hremB4, hvB4, hfrB4⟩ :=
    evalMemStmt_hAssign (dst := dvTmp4) (e := eLoad (eAdd (eV dvTmp1) (eC 2)))
      (om := om') (rem := remB3) (by omega) (by decide) ⟨(dv200 h200), trivial⟩ hwmB3_lt
      ⟨⟨trivial, trivial⟩, _, heB4, by omega⟩
      ((evalHExpr_load heB4).trans (by
        rw [(hfrB3 _ (by omega) (by dsimp only [dvTmp3]; omega)).trans
          ((hfrB2 _ (by omega) (by dsimp only [dvTmp2]; omega)).trans
            ((hfrB1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans h2))]))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremB4
  exact ⟨wmB4, remB4,
    hMemStmt_seq_eq (by omega) hwm' hevB1 (hMemStmt_seq_eq (by omega) hwmB1_lt hevB2
      (hMemStmt_seq_eq (by omega) hwmB2_lt hevB3 hevB4)),
    sub_le_of_le (sub_le_chain (sub_le_chain (sub_le_chain hremB1 hremB2) hremB3) hremB4)
      (recCon_step14_cost_le w),
    (hfrB4 dvTmp2 (by decide) (by decide)).trans
      ((hfrB3 dvTmp2 (by decide) (by decide)).trans hvB2),
    (hfrB4 dvTmp3 (by decide) (by decide)).trans hvB3, hvB4,
    fun x hx hnot => (hfrB4 x hx (fun h => hnot (by simp [h]))).trans
      ((hfrB3 x hx (fun h => hnot (by simp [h]))).trans
        ((hfrB2 x hx (fun h => hnot (by simp [h]))).trans
          (hfrB1 x hx (fun h => hnot (by simp [h])))))⟩

private lemma recCon_step_cost_le' (w : ℕ) :
    ((100 * w + 1000) + (600 * w + 3000)) + (200 * w + 600) ≤ 900 * w + 5000 := by omega

private lemma recCon_step_cost_le (w : ℕ) :
    (((((hExprCost w (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffRecAddrPtr)))
          (eMul (eC 3) (eV dvI))) + 24) +
      (hExprCost w (eLoad (eV dvTmp1)) + 24)) +
      (hExprCost w (eLoad (eAdd (eV dvTmp1) (eC 1))) + 24)) +
      (hExprCost w (eLoad (eAdd (eV dvTmp1) (eC 2))) + 24)) +
      (600 * w + 3000)) + (200 * w + 600) ≤
    900 * w + 5000 := by
  dsimp only [hExprCost]; omega

private lemma hS1EmitRecCon_branch56 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocW : locPtr + s1LocSize < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm wmI3 om : ℕ → ℕ} (hwmI3_lt : ∀ x, wmI3 x < 2 ^ w)
    (hfrI : ∀ x, 32 ≤ x → wmI3 x = wm x)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V))
    (gIdx : Fin (gIList N E.T.KI).length)
    (hgIdx : (gIList N E.T.KI)[gIdx.val] = detGI E.T a) (hGI : wm dvS1GI = gIdx.val)
    (hI3_loc : S1LocMemOK
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) } locPtr wmI3)
    (k : Fin (E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)))
    (ht2 : wmI3 dvTmp2 = (s1RecAddrSpec E.P k.val).1)
    (ht3 : wmI3 dvTmp3 = (s1RecAddrSpec E.P k.val).2.1)
    (ht4 : wmI3 dvTmp4 = (s1RecAddrSpec E.P k.val).2.2)
    (hkind56 : (s1RecAddrSpec E.P k.val).1 = 5 ∨ (s1RecAddrSpec E.P k.val).1 = 6)
    (hside56 : (s1RecAddrSpec E.P k.val).1 - 5 < 2 ∧
      (s1RecAddrSpec E.P k.val).2.1 < Fintype.card N.I ∧
      (s1RecAddrSpec E.P k.val).2.2 < E.P.W.dm)
    {remI3 : ℕ} (hremI3 : 450 * w + 2000 ≤ remI3) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
    let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
    let sp := s1RecAddrSpec E.P k.val
    let e5 := eAdd (loc s1LocDOff)
      (eAdd (eMul (eAdd (eMul (eC 2) (eV dvTmp3)) (eSub (eV dvTmp2) (eC 5))) (loc s1LocPadSize))
        (eV dvTmp4))
    let e6 := eLoad (eAdd (tbl s1OffDVecPtr)
      (eAdd (eMul (eV dvS1GI) (tbl s1OffNI)) (eV dvTmp3)))
    ∃ wmF remF,
      evalMemStmt w R A u Dc (mSeqList [hAssign dvTmp5 e5, hAssign dvTmp6 e6]) wmI3 om remI3 =
        some (wmF, om, remF) ∧
      remI3 - (450 * w + 2000) ≤ remF ∧
      wmF dvTmp5 = I.dOff + (2 * sp.2.1 + (sp.1 - 5)) * I.padSize + sp.2.2 ∧
      wmF dvTmp6 = E.T.d_vec I.gI ((iIdx N).symm ⟨sp.2.1, hside56.2.1⟩) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp5 → x ≠ dvTmp6 → wmF x = wmI3 x) := by
  intro I tbl loc sp e5 e6
  let nI := Fintype.card N.I
  have hs1 : sp.1 - 5 < 2 := hside56.1
  have hs2 : sp.2.1 < nI := hside56.2.1
  have hs3 : sp.2.2 < E.P.W.dm := hside56.2.2
  have hk56 : sp.1 = 5 ∨ sp.1 = 6 := hkind56
  have h200 : 200 ≤ 2 ^ w := by omega
  have h2_w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have h5_w : 5 < 2 ^ w := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 * 2 ^ (w - 1) = 2 ^ w := by
    have : w = (w - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by omega
  have hnI_half : nI < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hCap : I.total + 64 < 2 ^ (w - 1) :=
    (s1Inst_total_le_cap S E a haLe valS valSep hAdm _ hwc).trans_lt hEO.tot_half
  have hPad_le : I.padSize ≤ I.total := by
    have : I.padSize ≤ 2 * nI * I.padSize := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.nI, nI] at this ⊢; omega
  have hPadSize_half : I.padSize < 2 ^ (w - 1) := by omega
  have hblock_w : (2 * sp.2.1 + (sp.1 - 5)) * I.padSize < 2 ^ w := by
    have h1 : 2 * sp.2.1 + (sp.1 - 5) < 2 * nI := by omega
    have h2 : (2 * sp.2.1 + (sp.1 - 5)) * I.padSize ≤ 2 * nI * I.padSize :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * nI * I.padSize ≤ I.total :=
      by dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.nI, nI]; omega
    exact hHalf_w _ (by omega)
  have hsum5 : I.dOff + (2 * sp.2.1 + (sp.1 - 5)) * I.padSize + sp.2.2 < 2 ^ w := by
    have h1 : sp.2.2 < I.padSize := by
      have : E.P.W.dm ≤ I.padSize := by
        dsimp only [S1Inst.padSize]; exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    have h2 : (2 * sp.2.1 + (sp.1 - 5)) * I.padSize + sp.2.2 <
        (2 * sp.2.1 + (sp.1 - 5) + 1) * I.padSize :=
      (Nat.add_lt_add_left h1 _).trans_eq (Nat.add_one_mul _ _).symm
    have h3 : (2 * sp.2.1 + (sp.1 - 5) + 1) * I.padSize ≤ 2 * nI * I.padSize :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : I.dOff + 2 * nI * I.padSize ≤ I.total :=
      by dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.nI, nI]; omega
    exact hHalf_w _ (by omega)
  have hHdrLe : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hTblEval : ∀ (wm' : ℕ → ℕ) off val, off < s1HdrSize → wm' dvTblPtr = basePtr →
      wm' (basePtr + off) = val →
      (tbl off).LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' (tbl off) = some val :=
    fun wm' off val ho ht hv =>
      hLoadTbl_eval (off := off) (by omega) (by dsimp only [s1LocSize] at hLocW; omega)
        (by omega) ht hv
  obtain ⟨hl_dO, he_dO⟩ := hLoadLoc_eval (off := s1LocDOff) (dvLt h200)
    (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by omega) hI3_loc.loc_ptr hI3_loc.dOff_eq
  obtain ⟨hl_pSz, he_pSz⟩ := hLoadLoc_eval (off := s1LocPadSize) (dvLt h200)
    (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by omega) hI3_loc.loc_ptr hI3_loc.padSize_eq
  have he5 : evalHExpr w R A Dc wmI3 e5 =
      some (I.dOff + (2 * sp.2.1 + (sp.1 - 5)) * I.padSize + sp.2.2) := by
    dsimp only [e5, loc]; rw [add_assoc]
    exact evalHExpr_add he_dO (evalHExpr_add (evalHExpr_mul (evalHExpr_add
      (evalHExpr_mul (emit_eC h2_w) (emit_eV ht3) (by omega) (by omega))
      (hExpr_sub_eq (emit_eV ht2) (emit_eC h5_w) (by omega) (by omega))
      (by omega)) he_pSz hblock_w hPadSize_half) (emit_eV ht4) (by omega))
      (by rw [← add_assoc]; exact hsum5)
  have hI3_tbl : wmI3 dvTblPtr = basePtr := (hfrI dvTblPtr (by decide)).trans hTbl
  have hI3_gi : wmI3 dvS1GI = gIdx.val := (hfrI dvS1GI (by decide)).trans hGI
  have hI3_dV : wmI3 (basePtr + s1OffDVecPtr) = wm (basePtr + s1OffDVecPtr) :=
    hfrI _ (by omega)
  have hI3_nI : wmI3 (basePtr + s1OffNI) = nI := (hfrI _ (by omega)).trans hS1.hdr_nI
  have hI3_dVal : wmI3 (wm (basePtr + s1OffDVecPtr) + (gIdx.val * nI + sp.2.1)) =
      E.T.d_vec I.gI ((iIdx N).symm ⟨sp.2.1, hside56.2.1⟩) := by
    have h1 := hS1.dVec_eq gIdx ⟨sp.2.1, hside56.2.1⟩
    rw [hgIdx, add_assoc] at h1
    exact (hfrI _ (by have := hS1.dVecPtr_ge; omega)).trans h1
  have hgn_w : gIdx.val * nI < 2 ^ w := by
    have h2 := Nat.mul_le_mul_right nI gIdx.isLt
    rw [Nat.add_one_mul] at h2
    have h3 := hS1.dVecPtr_lt; dsimp only [nI] at h2 ⊢; omega
  have hdv_w : wm (basePtr + s1OffDVecPtr) + (gIdx.val * nI + sp.2.1) < 2 ^ w := by
    have h2 := Nat.mul_le_mul_right nI gIdx.isLt
    rw [Nat.add_one_mul] at h2
    have h3 := hS1.dVecPtr_lt; dsimp only [nI] at hs2 h2 ⊢; omega
  have hcost : hExprCost w e5 + hExprCost w e6 + 48 ≤ 450 * w + 2000 := by
    dsimp only [e5, e6, tbl, loc, hExprCost]; omega
  obtain ⟨wmF, remF, hevF, hremF, hvF5, hvF6, hfrF⟩ :=
    evalMemStmt_hS1PairAssign (e5 := e5) (e6 := e6)
      (v5 := I.dOff + (2 * sp.2.1 + (sp.1 - 5)) * I.padSize + sp.2.2)
      (v6 := E.T.d_vec I.gI ((iIdx N).symm ⟨sp.2.1, hside56.2.1⟩))
      (om := om) (rem := remI3) (by omega) (by decide) (by decide)
      ⟨⟨(dv200 h200), trivial⟩, ⟨⟨⟨⟨trivial, (dv200 h200)⟩, ⟨(dv200 h200), trivial⟩⟩,
        ⟨(dv200 h200), trivial⟩⟩, (dv200 h200)⟩⟩
      ⟨⟨(dv200 h200), trivial⟩, ⟨⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩, (dv200 h200)⟩⟩
      hwmI3_lt ⟨hl_dO, ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, hl_pSz⟩, trivial⟩⟩ he5
      (fun wm' h' => by
        have ht' := (h' dvTblPtr (by decide) (by decide)).trans hI3_tbl
        obtain ⟨hlDV, heDV⟩ := hTblEval wm' s1OffDVecPtr (wm (basePtr + s1OffDVecPtr))
          (by decide) ht' ((h' _ (by omega) (by dsimp only [dvTmp5]; omega)).trans hI3_dV)
        obtain ⟨hlNI, heNI⟩ := hTblEval wm' s1OffNI nI (by decide) ht'
          ((h' _ (by omega) (by dsimp only [dvTmp5]; omega)).trans hI3_nI)
        have heA : evalHExpr w R A Dc wm'
            (eAdd (tbl s1OffDVecPtr) (eAdd (eMul (eV dvS1GI) (tbl s1OffNI)) (eV dvTmp3))) =
            some (wm (basePtr + s1OffDVecPtr) + (gIdx.val * nI + sp.2.1)) :=
          evalHExpr_add heDV (evalHExpr_add (evalHExpr_mul
            (emit_eV ((h' dvS1GI (by decide) (by decide)).trans hI3_gi)) heNI hgn_w hnI_half)
            (emit_eV ((h' dvTmp3 (by decide) (by decide)).trans ht3)) (by omega)) hdv_w
        refine ⟨⟨⟨hlDV, ⟨⟨trivial, hlNI⟩, trivial⟩⟩, _, heA,
          by have := hS1.dVecPtr_ge; omega⟩, ?_⟩
        exact (evalHExpr_load heA).trans (by
          rw [(h' _ (by have := hS1.dVecPtr_ge; omega)
            (by have := hS1.dVecPtr_ge; dsimp only [dvTmp5]; omega)).trans hI3_dVal]))
      (le_trans hcost hremI3)
  exact ⟨wmF, remF, hevF, sub_le_of_le hremF hcost, hvF5, hvF6, hfrF⟩

lemma evalMemStmt_hS1EmitRecCon_branch {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocW : locPtr + s1LocSize < 2 ^ w)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V))
    (gIdx : Fin (gIList N E.T.KI).length)
    (hgIdx : (gIList N E.T.KI)[gIdx.val] = detGI E.T a) (hGI : wm dvS1GI = gIdx.val)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (hLoc : S1LocMemOK
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) } locPtr wm)
    (k : Fin (E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)))
    (ht2 : wm dvTmp2 = (s1RecAddrSpec E.P k.val).1)
    (ht3 : wm dvTmp3 = (s1RecAddrSpec E.P k.val).2.1)
    (ht4 : wm dvTmp4 = (s1RecAddrSpec E.P k.val).2.2)
    {rem : ℕ} (hrem : 600 * w + 3000 ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
    let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hIfZero (eV dvTmp2)
          (mSeqList
            [ hAssign dvTmp5
                (eAdd (loc s1LocCOff)
                  (eAdd (eMul (eSub (eV dvS1Wc) (eC 1)) (eAdd (tbl s1OffCS) (eC 2)))
                    (eV dvTmp3))),
              hAssign dvTmp6 (eMul (eV dvS1Wc) (eAdd (tbl s1OffCS) (eC 2))) ])
          (hIfZero (eSub (eV dvTmp2) (eC 1))
            (mSeqList
              [ hAssign dvTmp5 (eAdd (loc s1LocNIn) (eV dvTmp3)),
                hAssign dvTmp6 (loc s1LocRecSize) ])
            (hIfZero (eSub (eV dvTmp2) (eC 2))
              (mSeqList
                [ hAssign dvTmp5
                    (eAdd (loc s1LocSOff)
                      (eAdd (eMul (eAdd (loc s1LocSelS) (eV dvTmp3)) (loc s1LocSelCs))
                        (eV dvTmp4))),
                  hAssign dvTmp6 (eMul (loc s1LocSelS) (loc s1LocSelCs)) ])
              (hIfZero (eUlt (eV dvTmp2) (eC 5))
                (mSeqList
                  [ hAssign dvTmp5
                      (eAdd (loc s1LocDOff)
                        (eAdd (eMul (eAdd (eMul (eC 2) (eV dvTmp3))
                            (eSub (eV dvTmp2) (eC 5))) (loc s1LocPadSize))
                          (eV dvTmp4))),
                    hAssign dvTmp6
                      (eLoad (eAdd (tbl s1OffDVecPtr)
                        (eAdd (eMul (eV dvS1GI) (tbl s1OffNI)) (eV dvTmp3)))) ])
                (mSeqList
                  [ hAssign dvTmp5
                      (eAdd (loc s1LocPOff)
                        (eAdd (eMul (eAdd (eMul (eC 2) (eV dvTmp3))
                            (eSub (eV dvTmp2) (eC 3))) (loc s1LocPaySize))
                          (eAdd (eMul (eAdd (loc s1LocSpay) (eDiv (eV dvTmp4) (eC 2)))
                              (loc s1LocPayCs))
                            (eMod (eV dvTmp4) (eC 2))))),
                    hAssign dvTmp6 (eMul (loc s1LocSpay) (loc s1LocPayCs)) ])))))
        wm om rem = some (wm', om, rem') ∧
      rem - (600 * w + 3000) ≤ rem' ∧
      wm' dvTmp5 = (I.recAddr k.val).1 ∧ wm' dvTmp6 = (I.recAddr k.val).2 ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp5 → x ≠ dvTmp6 → wm' x = wm x) := by
  intro I tbl loc
  let nI := Fintype.card N.I; let nE := Fintype.card N.E
  let sp := s1RecAddrSpec E.P k.val
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hPow2 : 4 ≤ 2 ^ w := by omega
  have h1_w : 1 < 2 ^ w := by omega
  have h2_w : 2 < 2 ^ w := by omega
  have h3_w : 3 < 2 ^ w := by omega
  have h5_w : 5 < 2 ^ w := by omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have h200L : 200 ≤ locPtr := by omega
  have hCap : I.total + 64 < 2 ^ (w - 1) :=
    (s1Inst_total_le_cap S E a haLe valS valSep hAdm _ hwc).trans_lt hEO.tot_half
  have hWc1 : 1 ≤ I.Wc := S1Inst.one_le_cntWidth E.P _
  have hWc_w : I.Wc < 2 ^ (w - 1) := by have := hEO.small_lt; dsimp only [I]; omega
  have hCS2_half : I.CS + 2 < 2 ^ (w - 1) := by
    have := hEO.small_lt; dsimp only [S1Inst.CS, S1Inst.cc, I]; omega
  have hWcCS_half : I.Wc * (I.CS + 2) < 2 ^ (w - 1) := by
    have h1 : I.Wc * (I.CS + 2) ≤ I.depth * (I.Wc * (I.CS + 2)) :=
      Nat.le_mul_of_pos_left _ hDepPos
    have h2 : I.depth * (I.Wc * (I.CS + 2)) = I.cntSize := by dsimp only [S1Inst.cntSize]; ring
    dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff] at hCap; omega
  have hnE_pos : 1 ≤ nE :=
    Fintype.card_pos_iff.mpr ⟨(N.every_vertex_has_edge ((Fintype.equivFin N.V).symm v)).choose⟩
  have ha_nz : a ≠ 0 := by intro h0; have := (detDepth_eq_zero_iff S E.T a).mpr h0; omega
  have hnI_pos : 1 ≤ nI := by
    have h_nz : ∃ i, a i ≠ 0 := by
      by_contra h; exact ha_nz (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
    exact Fintype.card_pos_iff.mpr ⟨Classical.choose h_nz⟩
  have hnI_half : nI < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hArity_half : E.P.W.arity nE nI < 2 ^ (w - 1) := by
    have := hEO.small_lt; dsimp only [nE, nI]; omega
  have hSm : E.P.W.sm < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hSM : E.P.W.Sm < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hspP := s1RecAddrSpec_props E.P k.val k.isLt
  have hsp_le6 : sp.1 ≤ 6 := hspP.1
  change wm dvTmp2 = sp.1 at ht2
  change wm dvTmp3 = sp.2.1 at ht3
  change wm dvTmp4 = sp.2.2 at ht4
  have h2w_3 : 8 ≤ 2 ^ (w - 1) := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hrec_eq := recAddr_eq_of_s1RecAddrSpec I k.val k.isLt
  dsimp only at hrec_eq
  have hTblEval : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1HdrSize →
      wm' dvTblPtr = basePtr → wm' (basePtr + off) = val →
      (tbl off).LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' (tbl off) = some val := by
    intro wm' off val ho ht hv
    have hhl : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
      dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
    exact hLoadTbl_eval (by omega) (by omega) (by omega) ht hv
  have hLocEval : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1LocSize →
      wm' dvScore0 = locPtr → wm' (locPtr + off) = val →
      (loc off).LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' (loc off) = some val :=
    fun wm' off val ho hs hv => hLoadLoc_eval (by omega) (by omega) (by omega) hs hv
  let e5_0 := eAdd (loc s1LocCOff)
    (eAdd (eMul (eSub (eV dvS1Wc) (eC 1)) (eAdd (tbl s1OffCS) (eC 2))) (eV dvTmp3))
  let e6_0 := eMul (eV dvS1Wc) (eAdd (tbl s1OffCS) (eC 2))
  let e5_1 := eAdd (loc s1LocNIn) (eV dvTmp3)
  let e6_1 := loc s1LocRecSize
  let e5_2 := eAdd (loc s1LocSOff)
    (eAdd (eMul (eAdd (loc s1LocSelS) (eV dvTmp3)) (loc s1LocSelCs)) (eV dvTmp4))
  let e6_2 := eMul (loc s1LocSelS) (loc s1LocSelCs)
  let e5_3 := eAdd (loc s1LocDOff)
    (eAdd (eMul (eAdd (eMul (eC 2) (eV dvTmp3)) (eSub (eV dvTmp2) (eC 5))) (loc s1LocPadSize))
      (eV dvTmp4))
  let e6_3 := eLoad (eAdd (tbl s1OffDVecPtr)
    (eAdd (eMul (eV dvS1GI) (tbl s1OffNI)) (eV dvTmp3)))
  let e5_4 := eAdd (loc s1LocPOff)
    (eAdd (eMul (eAdd (eMul (eC 2) (eV dvTmp3)) (eSub (eV dvTmp2) (eC 3))) (loc s1LocPaySize))
      (eAdd (eMul (eAdd (loc s1LocSpay) (eDiv (eV dvTmp4) (eC 2))) (loc s1LocPayCs))
        (eMod (eV dvTmp4) (eC 2))))
  let e6_4 := eMul (loc s1LocSpay) (loc s1LocPayCs)
  let br0 := mSeqList [hAssign dvTmp5 e5_0, hAssign dvTmp6 e6_0]
  let br1 := mSeqList [hAssign dvTmp5 e5_1, hAssign dvTmp6 e6_1]
  let br2 := mSeqList [hAssign dvTmp5 e5_2, hAssign dvTmp6 e6_2]
  let br3 := mSeqList [hAssign dvTmp5 e5_3, hAssign dvTmp6 e6_3]
  let br4 := mSeqList [hAssign dvTmp5 e5_4, hAssign dvTmp6 e6_4]
  let st3 := hIfZero (eUlt (eV dvTmp2) (eC 5)) br3 br4
  let st2 := hIfZero (eSub (eV dvTmp2) (eC 2)) br2 st3
  let st1 := hIfZero (eSub (eV dvTmp2) (eC 1)) br1 st2
  obtain ⟨wmI0, remI0, hevI0, hremI0, hwmI0_lt, hfrI0⟩ :=
    hRun_hIfZero (e := eV dvTmp2) (sThen := br0) (sElse := st1) (om := om) (rem := rem)
      (by omega) (by decide) (dv200 h200) hwm trivial
      (emit_eV ht2) (by
        dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremI0
  have hI0_loc : S1LocMemOK I locPtr wmI0 :=
    s1LocMemOK_of_frame hLoc (hfrI0 dvScore0 (by decide)) fun x hx1 _ => hfrI0 x (by omega)
  have hI0_tbl : wmI0 dvTblPtr = basePtr := (hfrI0 dvTblPtr (by decide)).trans hTbl
  by_cases hk0 : sp.1 = 0
  · rw [if_pos hk0] at hevI0
    have hk0_eq : k.val < E.P.W.oJ nE := (hspP.2.1 hk0).1
    have hr21_lt : sp.2.1 < I.CS := (hspP.2.1 hk0).2
    have htgt : (I.recAddr k.val).1 = I.cOff + (I.Wc - 1) * (I.CS + 2) + sp.2.1 ∧
        (I.recAddr k.val).2 = I.Wc * (I.CS + 2) := by
      have hreq := hrec_eq
      rw [show s1RecAddrSpec I.P k.val = sp from rfl, if_pos hk0] at hreq
      exact ⟨congrArg Prod.fst hreq, congrArg Prod.snd hreq⟩
    have hprod1 : (I.Wc - 1) * (I.CS + 2) < 2 ^ w := by
      have : (I.Wc - 1) * (I.CS + 2) ≤ I.Wc * (I.CS + 2) := Nat.mul_le_mul_right _ (by omega)
      exact hHalf_w _ (lt_of_le_of_lt this hWcCS_half)
    have hsum1 : I.cOff + ((I.Wc - 1) * (I.CS + 2) + sp.2.1) < 2 ^ w := by
      have h1 : I.cOff + ((I.Wc - 1) * (I.CS + 2) + sp.2.1) < I.cOff + I.Wc * (I.CS + 2) := by
        have : (I.Wc - 1 + 1) * (I.CS + 2) = I.Wc * (I.CS + 2) := by rw [Nat.sub_add_cancel hWc1]
        rw [Nat.add_one_mul] at this; omega
      have h2 : I.cOff + I.Wc * (I.CS + 2) ≤ I.sOff := by
        have : 1 * (I.Wc * (I.CS + 2)) ≤ I.depth * (I.Wc * (I.CS + 2)) :=
          Nat.mul_le_mul_right _ hDepPos
        have : I.depth * (I.Wc * (I.CS + 2)) = I.cntSize := by dsimp only [S1Inst.cntSize]; ring
        dsimp only [S1Inst.sOff]; omega
      have h3 : I.sOff ≤ I.total := by
        dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff]; omega
      exact hHalf_w _ (by omega)
    obtain ⟨hl_cO, he_cO⟩ := hLocEval wmI0 s1LocCOff I.cOff (by decide) hI0_loc.loc_ptr
      hI0_loc.cOff_eq
    have hI0_CS_v : wmI0 (basePtr + s1OffCS) = I.CS := (hfrI0 _ (by omega)).trans hS1.hdr_CS
    obtain ⟨hl_CS, he_CS⟩ := hTblEval wmI0 s1OffCS I.CS (by decide) hI0_tbl hI0_CS_v
    have he5 : evalHExpr w R A Dc wmI0
        (eAdd (loc s1LocCOff)
          (eAdd (eMul (eSub (eV dvS1Wc) (eC 1)) (eAdd (tbl s1OffCS) (eC 2)))
            (eV dvTmp3))) = some (I.recAddr k.val).1 := by
      rw [htgt.1, add_assoc]
      exact evalHExpr_add he_cO (evalHExpr_add (evalHExpr_mul
        (hExpr_sub_eq (emit_eV ((hfrI0 dvS1Wc (by decide)).trans hWc))
          (emit_eC h1_w) hWc1 (hHalf_w _ hWc_w))
        (evalHExpr_add he_CS (emit_eC h2_w) (hHalf_w _ hCS2_half)) hprod1 hCS2_half)
        (emit_eV ((hfrI0 dvTmp3 (by decide)).trans ht3)) (by omega)) hsum1
    obtain ⟨wmF, remF, hevF, hremF, hvF5, hvF6, hfrF⟩ :=
      evalMemStmt_hS1PairAssign (e5 := e5_0) (e6 := e6_0) (v5 := (I.recAddr k.val).1)
        (v6 := (I.recAddr k.val).2) (om := om) (rem := remI0) (by omega)
        (by decide) (by decide)
        ⟨⟨(dv200 h200), trivial⟩, ⟨⟨⟨(dv200 h200), trivial⟩,
          ⟨⟨(dv200 h200), trivial⟩, trivial⟩⟩, (dv200 h200)⟩⟩
        ⟨(dv200 h200), ⟨⟨(dv200 h200), trivial⟩, trivial⟩⟩ hwmI0_lt
        ⟨hl_cO, ⟨⟨⟨trivial, trivial⟩, ⟨hl_CS, trivial⟩⟩, trivial⟩⟩ he5
        (fun wm' h' => by
          have ht' := (h' dvTblPtr (by decide) (by decide)).trans hI0_tbl
          obtain ⟨hlC, heC⟩ := hTblEval wm' s1OffCS I.CS (by decide) ht'
            ((h' _ (by omega) (by dsimp only [dvTmp5]; omega)).trans hI0_CS_v)
          refine ⟨⟨trivial, ⟨hlC, trivial⟩⟩, ?_⟩
          rw [htgt.2]
          exact evalHExpr_mul (emit_eV ((h' dvS1Wc (by decide) (by decide)).trans
            ((hfrI0 dvS1Wc (by decide)).trans hWc)))
            (evalHExpr_add heC (emit_eC h2_w) (hHalf_w _ hCS2_half))
            (hHalf_w _ hWcCS_half) hCS2_half)
        (show hExprCost w _ + hExprCost w _ + 48 ≤ remI0 by
          dsimp only [e5_0, e6_0, tbl, loc,
            hExprCost] at ⊢; omega)
    dsimp only [e5_0, e6_0, tbl, loc,
      hExprCost] at hremF
    exact ⟨wmF, remF, hevI0.trans hevF,
      sub_le_of_le (sub_le_chain hremI0 hremF) (by omega), hvF5, hvF6, fun x hx h5 h6 =>
      (hfrF x hx h5 h6).trans (hfrI0 x hx)⟩
  · rw [if_neg hk0] at hevI0
    obtain ⟨wmI1, remI1, hevI1, hremI1, hwmI1_lt, hfrI1⟩ :=
      hRun_hIfZero (e := eSub (eV dvTmp2) (eC 1)) (sThen := br1) (sElse := st2) (om := om) (rem
        := remI0) (by omega) (by decide) ⟨(dv200 h200), trivial⟩ hwmI0_lt
        ⟨trivial, trivial⟩ (hExpr_sub_eq (emit_eV ((hfrI0 dvTmp2 (by decide)).trans ht2))
          (emit_eC h1_w) (by omega) (hHalf_w _ (by omega)))
        (show hExprCost w _ + 24 ≤ remI0 by
          dsimp only [hExprCost] at ⊢; omega)
    dsimp only [hExprCost] at hremI1
    have hI1_loc : S1LocMemOK I locPtr wmI1 :=
      s1LocMemOK_of_frame hI0_loc (hfrI1 dvScore0 (by decide)) fun x hx1 _ => hfrI1 x (by omega)
    by_cases hk1 : sp.1 = 1
    · have hsub1 : sp.1 - 1 = 0 := by omega
      rw [if_pos hsub1] at hevI1
      have hk1_ge : E.P.W.oJ nE ≤ k.val := (hspP.2.2.1 hk1).1
      have hk1_lt : k.val < E.P.W.oSel nE := (hspP.2.2.1 hk1).2.1
      have hr21_lt : sp.2.1 < I.recSize := by
        have hs1 : sp.2.1 = k.val - E.P.W.oJ nE := (hspP.2.2.1 hk1).2.2
        have : E.P.W.oSel nE = E.P.W.oJ nE + I.recSize := by
          simp only [S1Inst.recSize, S1Inst.nE, nE, RecWidths.oSel, RecWidths.oInc, RecWidths.oSS,
            RecWidths.oS, I]
          omega
        dsimp only [nE] at this hs1 hk1_ge hk1_lt ⊢; omega
      have htgt : (I.recAddr k.val).1 = I.nIn + sp.2.1 ∧ (I.recAddr k.val).2 = I.recSize := by
        have hreq := hrec_eq
        rw [show s1RecAddrSpec I.P k.val = sp from rfl, if_neg hk0, if_pos hk1] at hreq
        exact ⟨congrArg Prod.fst hreq, congrArg Prod.snd hreq⟩
      have hsum_w : I.nIn + sp.2.1 < 2 ^ w := by
        have h1 : I.nIn + I.recSize ≤ I.nIn + I.depth * I.recSize :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hDepPos) _
        have h2 : I.nIn + I.depth * I.recSize ≤ I.total := by
          dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff,
            S1Inst.cOff]; omega
        exact hHalf_w _ (by omega)
      obtain ⟨hl_nIn, he_nIn⟩ := hLocEval wmI1 s1LocNIn I.nIn (by decide) hI1_loc.loc_ptr
        hI1_loc.nIn_eq
      obtain ⟨wmF, remF, hevF, hremF, hvF5, hvF6, hfrF⟩ :=
        evalMemStmt_hS1PairAssign (e5 := e5_1) (e6 := e6_1) (v5 := (I.recAddr k.val).1)
          (v6 := (I.recAddr k.val).2) (om := om) (rem := remI1) (by omega)
          (by decide) (by decide)
          ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩ ⟨(dv200 h200),
            trivial⟩ hwmI1_lt ⟨hl_nIn, trivial⟩
          (by rw [htgt.1]; exact evalHExpr_add he_nIn (emit_eV
            ((hfrI1 dvTmp3 (by decide)).trans ((hfrI0 dvTmp3 (by decide)).trans ht3))) hsum_w)
          (fun wm' h' => by
            have hsc' : wm' dvScore0 = locPtr :=
              (h' dvScore0 (by decide) (by decide)).trans hI1_loc.loc_ptr
            have hrs' : wm' (locPtr + s1LocRecSize) = I.recSize :=
              (h' _ (by omega) (by dsimp only [dvTmp5]; omega)).trans hI1_loc.recSize_eq
            rw [htgt.2]
            exact hLocEval wm' s1LocRecSize I.recSize (by decide) hsc' hrs')
          (show hExprCost w _ + hExprCost w _ + 48 ≤ remI1 by
            dsimp only [e5_1, e6_1, tbl, loc,
              hExprCost] at ⊢; omega)
      dsimp only [e5_1, e6_1, tbl, loc,
        hExprCost] at hremF
      exact ⟨wmF, remF, hevI0.trans (hevI1.trans hevF),
        sub_le_of_le (sub_le_chain (sub_le_chain hremI0 hremI1) hremF) (by omega), hvF5, hvF6, fun x
          hx h5 h6 =>
        (hfrF x hx h5 h6).trans ((hfrI1 x hx).trans (hfrI0 x hx))⟩
    · rw [if_neg (by omega)] at hevI1
      obtain ⟨wmI2, remI2, hevI2, hremI2, hwmI2_lt, hfrI2⟩ :=
        hRun_hIfZero (e := eSub (eV dvTmp2) (eC 2)) (sThen := br2) (sElse := st3) (om := om) (rem
          := remI1) (by omega) (by decide) ⟨(dv200 h200), trivial⟩ hwmI1_lt
          ⟨trivial, trivial⟩ (hExpr_sub_eq (emit_eV ((hfrI1 dvTmp2 (by decide)).trans
            ((hfrI0 dvTmp2 (by decide)).trans ht2))) (emit_eC h2_w) (by omega)
            (hHalf_w _ (by omega)))
          (show hExprCost w _ + 24 ≤ remI1 by
            dsimp only [hExprCost] at ⊢; omega)
      dsimp only [hExprCost] at hremI2
      have hI2_loc : S1LocMemOK I locPtr wmI2 :=
        s1LocMemOK_of_frame hI1_loc (hfrI2 dvScore0 (by decide)) fun x hx1 _ => hfrI2 x (by omega)
      have hI2_tbl : wmI2 dvTblPtr = basePtr :=
        (hfrI2 dvTblPtr (by decide)).trans ((hfrI1 dvTblPtr (by decide)).trans hI0_tbl)
      by_cases hk2 : sp.1 = 2
      · rw [if_pos (by omega)] at hevI2
        have hk2_ge : E.P.W.oSel nE ≤ k.val := (hspP.2.2.2.1 hk2).1
        have hk2_lt : k.val < E.P.W.oPS nE := (hspP.2.2.2.1 hk2).2.1
        have hsp2 : sp = (2, (k.val - E.P.W.oSel nE) / 2, (k.val - E.P.W.oSel nE) % 2) :=
          (hspP.2.2.2.1 hk2).2.2
        have hr21_lt : sp.2.1 < E.P.W.sm := by
          have : E.P.W.oPS nE = E.P.W.oSel nE + 2 * E.P.W.sm := rfl
          rw [hsp2]; dsimp only; exact Nat.div_lt_of_lt_mul (by omega)
        have hr22_lt : sp.2.2 < 2 := by
          rw [hsp2]; dsimp only; exact Nat.mod_lt _ (by decide)
        have htgt : (I.recAddr k.val).1 = I.sOff + (I.selGrid.S + sp.2.1) * I.selGrid.cs +
            sp.2.2 ∧ (I.recAddr k.val).2 = I.selGrid.S * I.selGrid.cs := by
          have hreq := hrec_eq
          rw [show s1RecAddrSpec I.P k.val = sp from rfl, if_neg hk0, if_neg hk1,
            if_pos hk2] at hreq
          exact ⟨congrArg Prod.fst hreq, congrArg Prod.snd hreq⟩
        have hSel_le : I.selGrid.size ≤ I.total := by
          dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff]; omega
        have hSelCs_half : I.selGrid.cs < 2 ^ (w - 1) := by
          dsimp only [GridParams.cs, S1Inst.selGrid, I]; have := hEO.small_lt; omega
        have hSelS_half : I.selGrid.S < 2 ^ (w - 1) := by
          have h1 : I.selGrid.S ≤ (I.depth + 1) * I.selGrid.S := Nat.le_mul_of_pos_left _ (by omega)
          have h2 : (I.depth + 1) * I.selGrid.S ≤ I.selGrid.size := by
            have : 1 ≤ I.selGrid.cs := by dsimp only [GridParams.cs]; omega
            calc (I.depth + 1) * I.selGrid.S ≤ (I.depth + 1) * I.selGrid.S + I.P.W.sm :=
                Nat.le_add_right _ _
              _ ≤ ((I.depth + 1) * I.selGrid.S + I.P.W.sm) * I.selGrid.cs :=
                Nat.le_mul_of_pos_right _ this
          omega
        have hSCs_w : I.selGrid.S * I.selGrid.cs < 2 ^ w := by
          have h1 : I.selGrid.S * I.selGrid.cs ≤ I.selGrid.size := by
            have hcs : I.selGrid.S ≤ (I.depth + 1) * I.selGrid.S + I.P.W.sm := by
              have := Nat.le_mul_of_pos_left I.selGrid.S (show 0 < I.depth + 1 by omega)
              omega
            exact Nat.mul_le_mul_right _ hcs
          exact hHalf_w _ (by omega)
        have hprod2 : (I.selGrid.S + sp.2.1) * I.selGrid.cs < 2 ^ w := by
          have h1 : I.selGrid.S + sp.2.1 ≤ (I.depth + 1) * I.selGrid.S + E.P.W.sm := by
            have := Nat.le_mul_of_pos_left I.selGrid.S (show 0 < I.depth + 1 by omega)
            omega
          have h2 : (I.selGrid.S + sp.2.1) * I.selGrid.cs ≤ I.selGrid.size :=
            Nat.mul_le_mul_right _ h1
          exact hHalf_w _ (by omega)
        have hsum2 : I.sOff + (I.selGrid.S + sp.2.1) * I.selGrid.cs + sp.2.2 < 2 ^ w := by
          have h1 : I.selGrid.S + sp.2.1 + 1 ≤ (I.depth + 1) * I.selGrid.S + E.P.W.sm := by
            have : 2 * I.selGrid.S ≤ (I.depth + 1) * I.selGrid.S :=
              Nat.mul_le_mul_right _ (by dsimp only [I]; omega)
            have : 1 ≤ I.selGrid.S := by dsimp only [S1Inst.selGrid]; omega
            omega
          have h2 : (I.selGrid.S + sp.2.1) * I.selGrid.cs + sp.2.2 <
              (I.selGrid.S + sp.2.1 + 1) * I.selGrid.cs := by
            rw [Nat.add_one_mul]; dsimp only [GridParams.cs]; omega
          have h3 : (I.selGrid.S + sp.2.1 + 1) * I.selGrid.cs ≤ I.selGrid.size :=
            Nat.mul_le_mul_right _ h1
          have hsOff : I.sOff + I.selGrid.size ≤ I.total := by
            dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff]; omega
          exact hHalf_w _ (by omega)
        obtain ⟨hl_sO, he_sO⟩ := hLocEval wmI2 s1LocSOff I.sOff (by decide) hI2_loc.loc_ptr
          hI2_loc.sOff_eq
        obtain ⟨hl_sS, he_sS⟩ := hLocEval wmI2 s1LocSelS I.selGrid.S (by decide) hI2_loc.loc_ptr
          hI2_loc.selS_eq
        obtain ⟨hl_sC, he_sC⟩ := hLocEval wmI2 s1LocSelCs I.selGrid.cs (by decide) hI2_loc.loc_ptr
          hI2_loc.selCs_eq
        have he5 : evalHExpr w R A Dc wmI2
            (eAdd (loc s1LocSOff)
              (eAdd (eMul (eAdd (loc s1LocSelS) (eV dvTmp3)) (loc s1LocSelCs))
                (eV dvTmp4))) = some (I.recAddr k.val).1 := by
          rw [htgt.1, add_assoc]
          have hcs1 : 1 ≤ I.selGrid.cs := by dsimp only [GridParams.cs]; omega
          have hs3_w : I.selGrid.S + sp.2.1 < 2 ^ w := by
            have := Nat.le_mul_of_pos_right (I.selGrid.S + sp.2.1) hcs1; omega
          exact evalHExpr_add he_sO (evalHExpr_add (evalHExpr_mul (evalHExpr_add he_sS
            (emit_eV ((hfrI2 dvTmp3 (by decide)).trans ((hfrI1 dvTmp3 (by decide)).trans
              ((hfrI0 dvTmp3 (by decide)).trans ht3)))) hs3_w)
            he_sC hprod2 hSelCs_half)
            (emit_eV ((hfrI2 dvTmp4 (by decide)).trans ((hfrI1 dvTmp4 (by decide)).trans
              ((hfrI0 dvTmp4 (by decide)).trans ht4))))
            (by omega)) (by omega)
        obtain ⟨wmF, remF, hevF, hremF, hvF5, hvF6, hfrF⟩ :=
          evalMemStmt_hS1PairAssign (e5 := e5_2) (e6 := e6_2) (v5 := (I.recAddr k.val).1)
            (v6 := (I.recAddr k.val).2) (om := om) (rem := remI2) (by omega)
            (by decide) (by decide)
            ⟨⟨(dv200 h200), trivial⟩, ⟨⟨⟨⟨(dv200 h200), trivial⟩,
              (dv200 h200)⟩, ⟨(dv200 h200), trivial⟩⟩, (dv200 h200)⟩⟩
            ⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), trivial⟩⟩ hwmI2_lt
            ⟨hl_sO, ⟨⟨⟨hl_sS, trivial⟩, hl_sC⟩, trivial⟩⟩ he5
            (fun wm' h' => by
              have hsc' := (h' dvScore0 (by decide) (by decide)).trans hI2_loc.loc_ptr
              obtain ⟨hlS, heS⟩ := hLocEval wm' s1LocSelS I.selGrid.S (by decide) hsc'
                ((h' _ (by omega) (by dsimp only [dvTmp5]; omega)).trans hI2_loc.selS_eq)
              obtain ⟨hlC, heC⟩ := hLocEval wm' s1LocSelCs I.selGrid.cs (by decide) hsc'
                ((h' _ (by omega) (by dsimp only [dvTmp5]; omega)).trans hI2_loc.selCs_eq)
              rw [htgt.2]
              exact ⟨⟨hlS, hlC⟩, evalHExpr_mul heS heC hSCs_w hSelCs_half⟩)
            (show hExprCost w _ + hExprCost w _ + 48 ≤ remI2 by
              dsimp only [e5_2, e6_2, tbl, loc,
                hExprCost] at ⊢; omega)
        dsimp only [e5_2, e6_2, tbl, loc,
          hExprCost] at hremF
        exact ⟨wmF, remF, hevI0.trans (hevI1.trans (hevI2.trans hevF)), by   omega, hvF5, hvF6,
          fun x hx h5 h6 =>
            (hfrF x hx h5 h6).trans ((hfrI2 x hx).trans ((hfrI1 x hx).trans (hfrI0 x hx)))⟩
      · rw [if_neg (by omega)] at hevI2
        have hI2_t2 : wmI2 dvTmp2 = sp.1 :=
          (hfrI2 dvTmp2 (by decide)).trans ((hfrI1 dvTmp2 (by decide)).trans
            ((hfrI0 dvTmp2 (by decide)).trans ht2))
        have hI2_t3 : wmI2 dvTmp3 = sp.2.1 :=
          (hfrI2 dvTmp3 (by decide)).trans ((hfrI1 dvTmp3 (by decide)).trans
            ((hfrI0 dvTmp3 (by decide)).trans ht3))
        have hI2_t4 : wmI2 dvTmp4 = sp.2.2 :=
          (hfrI2 dvTmp4 (by decide)).trans ((hfrI1 dvTmp4 (by decide)).trans
            ((hfrI0 dvTmp4 (by decide)).trans ht4))
        obtain ⟨wmI3, remI3, hevI3, hremI3, hwmI3_lt, hfrI3⟩ :=
          hRun_hIfZero (e := eUlt (eV dvTmp2) (eC 5)) (sThen := br3) (sElse := br4) (om := om) (rem
            := remI2) (by omega) (by decide) ⟨(dv200 h200), trivial⟩ hwmI2_lt
            ⟨trivial, trivial⟩ (hExpr_ult_eq (emit_eV hI2_t2) (emit_eC h5_w))
            (show hExprCost w _ + 24 ≤ remI2 by
              dsimp only [hExprCost] at ⊢; omega)
        dsimp only [hExprCost] at hremI3
        have hI3_loc : S1LocMemOK I locPtr wmI3 :=
          s1LocMemOK_of_frame hI2_loc (hfrI3 dvScore0 (by decide)) fun x hx1 _ => hfrI3 x (by omega)
        have hI3_tbl : wmI3 dvTblPtr = basePtr := (hfrI3 dvTblPtr (by decide)).trans hI2_tbl
        by_cases hk34 : sp.1 < 5
        · have hnz5 : (if sp.1 < 5 then 1 else 0) ≠ 0 := by simp [hk34]
          rw [if_neg hnz5] at hevI3
          have hkind34 : sp.1 = 3 ∨ sp.1 = 4 := by omega
          have hside34 : sp.1 - 3 < 2 ∧ sp.2.1 < nE ∧ sp.2.2 < 2 * E.P.W.Sm :=
            hspP.2.2.2.2.2.1 hkind34
          have htgt : (I.recAddr k.val).1 = I.pOff + (2 * sp.2.1 + (sp.1 - 3)) * I.paySize +
              (I.Spay + sp.2.2 / 2) * (E.P.W.bS + 3) + sp.2.2 % 2 ∧
              (I.recAddr k.val).2 = I.Spay * (E.P.W.bS + 3) := by
            have hreq := hrec_eq
            rw [show s1RecAddrSpec I.P k.val = sp from rfl, if_neg hk0, if_neg hk1, if_neg hk2,
              if_pos hkind34] at hreq
            exact ⟨congrArg Prod.fst hreq, congrArg Prod.snd hreq⟩
          have hPay_le : I.paySize ≤ I.total := by
            have : I.paySize ≤ 2 * nE * I.paySize := Nat.le_mul_of_pos_left _ (by omega)
            dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.nE, nE] at this ⊢; omega
          have hPayCs_half : E.P.W.bS + 3 < 2 ^ (w - 1) := by have := hEO.small_lt; omega
          have hSpay_half : I.Spay < 2 ^ (w - 1) := by
            have h1 : I.Spay ≤ (I.depth + 1) * I.Spay := Nat.le_mul_of_pos_left _ (by omega)
            have h2 : (I.depth + 1) * I.Spay ≤ I.paySize := by
              have : 1 ≤ E.P.W.bS + 3 := by omega
              calc (I.depth + 1) * I.Spay ≤ (I.depth + 1) * I.Spay + E.P.W.Sm :=
                  Nat.le_add_right _ _
                _ ≤ ((I.depth + 1) * I.Spay + E.P.W.Sm) * (E.P.W.bS + 3) :=
                  Nat.le_mul_of_pos_right _ this
            omega
          have hSCs_w : I.Spay * (E.P.W.bS + 3) < 2 ^ w := by
            have h1 : I.Spay ≤ (I.depth + 1) * I.Spay + E.P.W.Sm := by
              have := Nat.le_mul_of_pos_left I.Spay (show 0 < I.depth + 1 by omega)
              omega
            have h2 : I.Spay * (E.P.W.bS + 3) ≤ I.paySize := Nat.mul_le_mul_right _ h1
            exact hHalf_w _ (by omega)
          have h2Sm_half : 2 * E.P.W.Sm < 2 ^ (w - 1) := by
            have h1 : 2 * E.P.W.Sm ≤ nE * (2 * E.P.W.Sm) := Nat.le_mul_of_pos_left _ hnE_pos
            have h2 : nE * (2 * E.P.W.Sm) ≤ E.P.W.arity nE nI := by
              simp only [RecWidths.arity, RecWidths.oDD, RecWidths.oDS, RecWidths.oPD]; omega
            omega
          have hrem_half : sp.2.2 < 2 ^ (w - 1) := lt_trans hside34.2.2 h2Sm_half
          have hblock_w : (2 * sp.2.1 + (sp.1 - 3)) * I.paySize < 2 ^ w := by
            have h1 : 2 * sp.2.1 + (sp.1 - 3) < 2 * nE := by omega
            have h2 : (2 * sp.2.1 + (sp.1 - 3)) * I.paySize ≤ 2 * nE * I.paySize :=
              Nat.mul_le_mul_right _ (by omega)
            have h3 : 2 * nE * I.paySize ≤ I.total := by
              dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.nE, nE]; omega
            exact hHalf_w _ (by omega)
          have hcell_w : (I.Spay + sp.2.2 / 2) * (E.P.W.bS + 3) < 2 ^ w := by
            have hdiv : sp.2.2 / 2 < E.P.W.Sm := Nat.div_lt_of_lt_mul hside34.2.2
            have h1 : I.Spay + sp.2.2 / 2 ≤ (I.depth + 1) * I.Spay + E.P.W.Sm := by
              have := Nat.le_mul_of_pos_left I.Spay (show 0 < I.depth + 1 by omega)
              omega
            have hps : (I.Spay + sp.2.2 / 2) * (E.P.W.bS + 3) ≤ I.paySize :=
              Nat.mul_le_mul_right _ h1
            exact hHalf_w _ (by omega)
          have hsum3 : I.pOff + (2 * sp.2.1 + (sp.1 - 3)) * I.paySize +
              ((I.Spay + sp.2.2 / 2) * (E.P.W.bS + 3) + sp.2.2 % 2) < 2 ^ w := by
            have hdiv : sp.2.2 / 2 < E.P.W.Sm := Nat.div_lt_of_lt_mul hside34.2.2
            have hmod : sp.2.2 % 2 < 2 := Nat.mod_lt _ (by decide)
            have h1 : (I.Spay + sp.2.2 / 2) * (E.P.W.bS + 3) + sp.2.2 % 2 <
                (I.Spay + sp.2.2 / 2 + 1) * (E.P.W.bS + 3) := by
              rw [Nat.add_one_mul]; omega
            have h2 : I.Spay + sp.2.2 / 2 + 1 ≤ (I.depth + 1) * I.Spay + E.P.W.Sm := by
              have : 2 * I.Spay ≤ (I.depth + 1) * I.Spay :=
                Nat.mul_le_mul_right _ (by dsimp only [I]; omega)
              have : 1 ≤ I.Spay := by dsimp only [S1Inst.Spay]; omega
              omega
            have h3 : (I.Spay + sp.2.2 / 2 + 1) * (E.P.W.bS + 3) ≤ I.paySize :=
              Nat.mul_le_mul_right _ h2
            have h4 : (2 * sp.2.1 + (sp.1 - 3) + 1) * I.paySize ≤ 2 * nE * I.paySize :=
              Nat.mul_le_mul_right _ (by omega)
            have h5 : I.pOff + 2 * nE * I.paySize ≤ I.total := by
              dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.nE, nE]; omega
            rw [Nat.add_one_mul] at h4
            exact hHalf_w _ (by omega)
          obtain ⟨hl_pO, he_pO⟩ := hLocEval wmI3 s1LocPOff I.pOff (by decide) hI3_loc.loc_ptr
            hI3_loc.pOff_eq
          obtain ⟨hl_pSz, he_pSz⟩ := hLocEval wmI3 s1LocPaySize I.paySize (by decide)
            hI3_loc.loc_ptr hI3_loc.paySize_eq
          obtain ⟨hl_Sp, he_Sp⟩ := hLocEval wmI3 s1LocSpay I.Spay (by decide) hI3_loc.loc_ptr
            hI3_loc.Spay_eq
          obtain ⟨hl_pCs, he_pCs⟩ := hLocEval wmI3 s1LocPayCs (E.P.W.bS + 3) (by decide)
            hI3_loc.loc_ptr hI3_loc.payCs_eq
          have hI3_t2 : wmI3 dvTmp2 = sp.1 := (hfrI3 dvTmp2 (by decide)).trans hI2_t2
          have hI3_t3 : wmI3 dvTmp3 = sp.2.1 := (hfrI3 dvTmp3 (by decide)).trans hI2_t3
          have hI3_t4 : wmI3 dvTmp4 = sp.2.2 := (hfrI3 dvTmp4 (by decide)).trans hI2_t4
          have hsp3_w : 3 ≤ sp.1 := by omega
          have he5 : evalHExpr w R A Dc wmI3
              (eAdd (loc s1LocPOff)
                (eAdd (eMul (eAdd (eMul (eC 2) (eV dvTmp3)) (eSub (eV dvTmp2) (eC 3)))
                    (loc s1LocPaySize))
                  (eAdd (eMul (eAdd (loc s1LocSpay) (eDiv (eV dvTmp4) (eC 2)))
                      (loc s1LocPayCs))
                    (eMod (eV dvTmp4) (eC 2))))) = some (I.recAddr k.val).1 := by
            rw [htgt.1, add_assoc, add_assoc]
            have hnE_half : nE < 2 ^ (w - 1) := by have := hEO.small_lt; omega
            have hpaySz_half : I.paySize < 2 ^ (w - 1) := lt_of_le_of_lt hPay_le (by omega)
            have hsp_div_w : I.Spay + sp.2.2 / 2 < 2 ^ w := by
              have := Nat.le_mul_of_pos_right (I.Spay + sp.2.2 / 2)
                (by omega : 1 ≤ E.P.W.bS + 3); omega
            have hpow : 2 * 2 ^ (w - 1) = 2 ^ w := by
              have : w = (w - 1) + 1 := by omega
              conv_rhs => rw [this, pow_succ']
            exact evalHExpr_add he_pO (evalHExpr_add (evalHExpr_mul (evalHExpr_add
              (evalHExpr_mul (emit_eC h2_w) (emit_eV hI3_t3) (by have := hside34.2.1; omega)
                (lt_trans hside34.2.1 hnE_half))
              (hExpr_sub_eq (emit_eV hI3_t2) (emit_eC h3_w) hsp3_w (hHalf_w _ (by omega)))
              (by have := hside34.1; have := hside34.2.1; omega)) he_pSz hblock_w hpaySz_half)
              (evalHExpr_add (evalHExpr_mul (evalHExpr_add he_Sp (hExpr_div_eq
                (emit_eV hI3_t4) (emit_eC h2_w) hrem_half (by decide) hPow2) hsp_div_w)
                he_pCs hcell_w hPayCs_half)
                (hExpr_mod_eq (emit_eV hI3_t4) (emit_eC h2_w) hrem_half (by decide) hPow2)
                (by omega)) (by omega)) (by rw [← add_assoc]; exact hsum3)
          obtain ⟨wmF, remF, hevF, hremF, hvF5, hvF6, hfrF⟩ :=
            evalMemStmt_hS1PairAssign (e5 := e5_4) (e6 := e6_4) (v5 := (I.recAddr k.val).1)
              (v6 := (I.recAddr k.val).2) (om := om) (rem := remI3) (by omega)
              (by decide) (by decide)
              ⟨⟨(dv200 h200), trivial⟩, ⟨⟨⟨⟨trivial, (dv200 h200)⟩,
                ⟨(dv200 h200), trivial⟩⟩, ⟨(dv200 h200), trivial⟩⟩,
                ⟨⟨⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), trivial⟩⟩,
                  ⟨(dv200 h200), trivial⟩⟩, ⟨(dv200 h200), trivial⟩⟩⟩⟩
              ⟨⟨(dv200 h200), trivial⟩, ⟨(dv200 h200), trivial⟩⟩ hwmI3_lt
              ⟨hl_pO, ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, hl_pSz⟩,
                ⟨⟨⟨hl_Sp, ⟨trivial, trivial⟩⟩, hl_pCs⟩, ⟨trivial, trivial⟩⟩⟩⟩ he5
              (fun wm' h' => by
                have hsc' := (h' dvScore0 (by decide) (by decide)).trans hI3_loc.loc_ptr
                obtain ⟨hlS, heS⟩ := hLocEval wm' s1LocSpay I.Spay (by decide) hsc'
                  ((h' _ (by omega) (by dsimp only [dvTmp5]; omega)).trans hI3_loc.Spay_eq)
                obtain ⟨hlC, heC⟩ := hLocEval wm' s1LocPayCs (E.P.W.bS + 3) (by decide) hsc'
                  ((h' _ (by omega) (by dsimp only [dvTmp5]; omega)).trans hI3_loc.payCs_eq)
                rw [htgt.2]
                exact ⟨⟨hlS, hlC⟩, evalHExpr_mul heS heC hSCs_w hPayCs_half⟩)
              (show hExprCost w _ + hExprCost w _ + 48 ≤ remI3 by
                dsimp only [e5_4, e6_4, tbl, loc,
                  hExprCost] at ⊢; omega)
          dsimp only [e5_4, e6_4, tbl, loc,
            hExprCost] at hremF
          exact ⟨wmF, remF, hevI0.trans (hevI1.trans (hevI2.trans (hevI3.trans hevF))),
            sub_le_of_le (sub_le_chain (sub_le_chain (sub_le_chain (sub_le_chain hremI0 hremI1)
              hremI2) hremI3) hremF) (by omega),
            hvF5, hvF6, fun x hx h5 h6 => (hfrF x hx h5 h6).trans ((hfrI3 x hx).trans
              ((hfrI2 x hx).trans ((hfrI1 x hx).trans (hfrI0 x hx))))⟩
        · have hz5 : (if sp.1 < 5 then 1 else 0) = 0 := by simp [hk34]
          rw [if_pos hz5] at hevI3
          have hkind56 : sp.1 = 5 ∨ sp.1 = 6 := by omega
          have hside56 : sp.1 - 5 < 2 ∧ sp.2.1 < nI ∧ sp.2.2 < E.P.W.dm :=
            hspP.2.2.2.2.2.2 hkind56
          have hnot34 : ¬ (sp.1 = 3 ∨ sp.1 = 4) := by omega
          have htgt : (I.recAddr k.val).1 = I.dOff + (2 * sp.2.1 + (sp.1 - 5)) * I.padSize +
              sp.2.2 ∧ (I.recAddr k.val).2 =
                E.T.d_vec I.gI ((iIdx N).symm ⟨sp.2.1, hside56.2.1⟩) := by
            have hreq := hrec_eq
            rw [show s1RecAddrSpec I.P k.val = sp from rfl, if_neg hk0, if_neg hk1, if_neg hk2,
              if_neg hnot34] at hreq
            rw [dif_pos hside56.2.1] at hreq
            exact ⟨congrArg Prod.fst hreq, congrArg Prod.snd hreq⟩
          have hfrI_all : ∀ x, 32 ≤ x → wmI3 x = wm x := fun x hx =>
            (hfrI3 x hx).trans ((hfrI2 x hx).trans ((hfrI1 x hx).trans (hfrI0 x hx)))
          have hI3_t2 : wmI3 dvTmp2 = sp.1 := (hfrI3 dvTmp2 (by decide)).trans hI2_t2
          have hI3_t3 : wmI3 dvTmp3 = sp.2.1 := (hfrI3 dvTmp3 (by decide)).trans hI2_t3
          have hI3_t4 : wmI3 dvTmp4 = sp.2.2 := (hfrI3 dvTmp4 (by decide)).trans hI2_t4
          obtain ⟨wmF, remF, hevF, hremF, hvF5, hvF6, hfrF⟩ :=
            hS1EmitRecCon_branch56 S E hw hBase200 hLoc200 hLocW hEO hwmI3_lt hfrI_all
              hS1 hTbl a haLe valS valSep hAdm hwc v gIdx hgIdx hGI hI3_loc k
              hI3_t2 hI3_t3 hI3_t4 hkind56 hside56 (om := om) (remI3 := remI3) (by omega)
          exact ⟨wmF, remF, hevI0.trans (hevI1.trans (hevI2.trans (hevI3.trans hevF))),
            sub_le_of_le (sub_le_chain (sub_le_chain (sub_le_chain (sub_le_chain hremI0 hremI1)
              hremI2) hremI3) hremF) (recCon_b56_cost_le w),
            hvF5.trans htgt.1.symm, hvF6.trans htgt.2.symm,
            fun x hx h5 h6 => (hfrF x hx h5 h6).trans (hfrI_all x hx)⟩
private lemma recCon_hdr_cost_le' (w : ℕ) :
    pushOpHdrCost w + hExprCost w (eV dvS1Depth) +
      hExprCost w (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffTagRec)))
        (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffRecTagPtr)))
          (eAdd (eMul (eV dvS1Vert) (eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt))))
            (eV dvS1GI))))) +
      hExprCost w (eLoad (eAdd (eV dvTblPtr) (eC s1OffArity))) ≤
    pushOpHdrCost w + 66 * w + 1000 := by
  dsimp only [hExprCost]; omega

private lemma recCon_hdr_cost_le (w arity : ℕ) :
    pushOpHdrCost w + hExprCost w (eV dvS1Depth) +
      hExprCost w (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffTagRec)))
        (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffRecTagPtr)))
          (eAdd (eMul (eV dvS1Vert) (eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt))))
            (eV dvS1GI))))) +
      hExprCost w (eLoad (eAdd (eV dvTblPtr) (eC s1OffArity))) ≤
    s1EmitRecConCost arity w :=
  (recCon_hdr_cost_le' w).trans (by dsimp only [s1EmitRecConCost]; omega)

private lemma hS1EmitRecCon_stores {w R A u : ℕ} {Dc wmB5 om' : ℕ → ℕ}
    (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w) (h1_w : 1 < 2 ^ w) (h2_w : 2 < 2 ^ w)
    {hp0 k arity v5 v6 : ℕ} (hk_lt : k < arity) (hArity_half : arity < 2 ^ (w - 1))
    (hHp200 : 200 ≤ hp0) (h2k_w : 2 * k < 2 ^ w) (hhk_w : hp0 + 2 * k + 1 < 2 ^ w)
    (hwmB5_lt : ∀ x, wmB5 x < 2 ^ w) (hm5_a2 : wmB5 dvAcc2 = hp0) (hm5_i : wmB5 dvI = k)
    (hvB5_5 : wmB5 dvTmp5 = v5) (hvB5_6 : wmB5 dvTmp6 = v6)
    {remB5 : ℕ} (hremB5 : 200 * w + 600 ≤ remB5) :
    ∃ wmB7 remB7,
      evalMemStmt w R A u Dc
        (mSeqList
          [ hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvI))) (eV dvTmp5),
            hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvI)) (eC 1))) (eV dvTmp6) ])
        wmB5 om' remB5 = some (wmB7, om', remB7) ∧
      remB5 - (200 * w + 600) ≤ remB7 ∧
      wmB7 (hp0 + 2 * k) = v5 ∧ wmB7 (hp0 + 2 * k + 1) = v6 ∧
      (∀ x, 32 ≤ x → x ≠ hp0 + 2 * k → x ≠ hp0 + 2 * k + 1 → wmB7 x = wmB5 x) := by
  have heS1 : evalHExpr w R A Dc wmB5 (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvI))) =
      some (hp0 + 2 * k) :=
    evalHExpr_add (emit_eV hm5_a2) (evalHExpr_mul (emit_eC h2_w) (emit_eV hm5_i) h2k_w
      (lt_trans hk_lt hArity_half)) (by omega)
  obtain ⟨wmB6, remB6, hevB6, hremB6, hvB6, hfrB6⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eMul (eC 2) (eV dvI))) (valE := eV dvTmp5)
      (om := om') (rem := remB5) (by omega) (by decide) (by decide)
      ⟨(dv200 h200), ⟨trivial, (dv200 h200)⟩⟩ (dv200 h200) hwmB5_lt
      ⟨trivial, ⟨trivial, trivial⟩⟩ trivial heS1 (emit_eV hvB5_5)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremB6
  have hwmB6_lt := (evalMemStmt_props w R A u Dc (by omega) remB5 _ wmB5 om' wmB6 om' remB6 hevB6
    hwmB5_lt).2
  have heS2 : evalHExpr w R A Dc wmB6 (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvI)) (eC 1))) =
      some (hp0 + 2 * k + 1) := by
    rw [add_assoc]
    exact evalHExpr_add (emit_eV ((hfrB6 dvAcc2 (by decide) (by dsimp only [dvAcc2]; omega)).trans
        hm5_a2))
      (evalHExpr_add (evalHExpr_mul (emit_eC h2_w)
        (emit_eV ((hfrB6 dvI (by decide) (by dsimp only [dvI]; omega)).trans hm5_i))
        h2k_w (lt_trans hk_lt hArity_half)) (emit_eC h1_w) (by omega)) (by omega)
  obtain ⟨wmB7, remB7, hevB7, hremB7, hvB7, hfrB7⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvI)) (eC 1)))
      (valE := eV dvTmp6) (om := om') (rem := remB6) (by omega) (by decide) (by decide)
      ⟨(dv200 h200), ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩ (dv200 h200) hwmB6_lt
      ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩ trivial heS2
      (emit_eV ((hfrB6 dvTmp6 (by decide) (by dsimp only [dvTmp6]; omega)).trans hvB5_6))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremB7
  exact ⟨wmB7, remB7, hMemStmt_seq_eq (by omega) hwmB5_lt hevB6 hevB7,
    sub_le_of_le (sub_le_chain hremB6 hremB7) (by omega),
    (hfrB7 _ (by omega) (by omega)).trans hvB6, hvB7,
    fun x hx h0 h1 => (hfrB7 x hx h1).trans (hfrB6 x hx h0)⟩

lemma evalMemStmt_hS1EmitRecCon {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr locPtr opsPtr opsLen hp0 maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hOpsDisj : opsPtr + 7 * (opsLen + 1) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hLocOps : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ opsPtr)
    (hHpW : hp0 + 2 * E.P.W.arity (Fintype.card N.E) (Fintype.card N.I) < 2 ^ w)
    (hOpsHalf : opsLen < 2 ^ (w - 1))
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V)) (hVt : wm dvS1Vert = v.val)
    (gIdx : Fin (gIList N E.T.KI).length)
    (hgIdx : (gIList N E.T.KI)[gIdx.val] = detGI E.T a) (hGI : wm dvS1GI = gIdx.val)
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    (hLoc : S1LocMemOK
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) } locPtr wm)
    {rem : ℕ}
    (hrem : s1EmitRecConCost (E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)) w ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let op := ((I.recCon (S1Inst.tagRec E.P)).shiftTag libOff).toSymOp
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1EmitRecCon wm om rem = some (wm', om, rem') ∧
      rem - s1EmitRecConCost (E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)) w ≤ rem' ∧
      wm' dvS1OpsLen = opsLen + 1 ∧
      wm' dvHeap = hp0 + 2 * E.P.W.arity (Fintype.card N.E) (Fintype.card N.I) ∧
      SymOpMem wm' (opsPtr + 7 * opsLen) op hp0
        (hp0 + 2 * E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
        dvAcc2, dvI, dvIBnd, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
        (x < hp0 ∨ hp0 + 2 * E.P.W.arity (Fintype.card N.E) (Fintype.card N.I) ≤ x) →
        wm' x = wm x) := by
  intro I op
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let arity := E.P.W.arity nE nI
  let hp1 := hp0 + 2 * arity
  have hBody := s1BodyMemOK_of hS1
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hArity_half : arity < 2 ^ (w - 1) := by
    have := hEO.small_lt; dsimp only [arity, nE, nI]; omega
  have hGICnt_half : (gIList N E.T.KI).length < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hnE_pos : 1 ≤ nE :=
    Fintype.card_pos_iff.mpr ⟨(N.every_vertex_has_edge ((Fintype.equivFin N.V).symm v)).choose⟩
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := hHalf_w 2 (calc 2 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega))
  have h3_w : 3 < 2 ^ w := hHalf_w 3 (calc 3 < 2 ^ 3 := by decide
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega))
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hCap : I.total + 64 < 2 ^ (w - 1) :=
    (s1Inst_total_le_cap S E a haLe valS valSep hAdm _ hwc).trans_lt hEO.tot_half
  have hTagVal : libOff + S1Inst.tagRec E.P +
      (S1Inst.recKeys E.T).idxOf (I.v, I.gI) < 2 ^ w := by
    have hmem : (I.v, I.gI) ∈ S1Inst.recKeys E.T :=
      Finset.mem_toList.mpr (Finset.mem_univ _)
    have := List.idxOf_lt_length_of_mem hmem
    have := hEO.libOff_lt
    omega
  have hDepW : I.depth < 2 ^ w := by
    have h1 : 1 ≤ I.selGrid.S := by dsimp only [S1Inst.selGrid, I]; omega
    have h2 : 1 ≤ I.selGrid.cs := by dsimp only [GridParams.cs, S1Inst.selGrid, I]; omega
    have h3 : I.depth ≤ I.selGrid.size := by
      calc I.depth ≤ I.depth + 1 := Nat.le_succ _
        _ ≤ (I.depth + 1) * I.selGrid.S := Nat.le_mul_of_pos_right _ h1
        _ ≤ (I.depth + 1) * I.selGrid.S + I.P.W.sm := Nat.le_add_right _ _
        _ ≤ ((I.depth + 1) * I.selGrid.S + I.P.W.sm) * I.selGrid.cs := Nat.le_mul_of_pos_right _ h2
    have h4 : I.selGrid.size ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff]; omega
    exact hHalf_w _ (by omega)
  have hHdrLt : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1HdrSize →
      (∀ x, 200 ≤ x → (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
        (x < hp0 ∨ hp1 ≤ x) → wm' x = wm x) →
      wm' dvTblPtr = basePtr → wm (basePtr + off) = val →
      (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some val := by
    intro wm' off val ho hfr ht hv
    have hhl : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
      dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
    exact hLoadTbl_eval (by omega) (by omega) (by omega) ht ((hfr _ (by omega)
      (by omega) (by omega)).trans hv)
  have hvg_lt_nv : v.val * (gIList N E.T.KI).length + gIdx.val <
      Fintype.card N.V * (gIList N E.T.KI).length := by
    have hmul := Nat.mul_le_mul_right (gIList N E.T.KI).length
      (show v.val + 1 ≤ Fintype.card N.V from v.isLt)
    have hgi := gIdx.isLt
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hvg_mul_w : v.val * (gIList N E.T.KI).length < 2 ^ w := by
    have := hBody.recTag_ge; have := hBody.recTag_le; omega
  let cE_rc := eV dvS1Depth
  let tE_rc := eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffTagRec)))
    (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffRecTagPtr)))
      (eAdd (eMul (eV dvS1Vert) (eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt)))) (eV dvS1GI))))
  let nE_rc := eLoad (eAdd (eV dvTblPtr) (eC s1OffArity))
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_ol, hv1_hp, hv1_a2, hv1_0, hv1_1, hv1_2, hv1_3, hv1_4,
      hv1_5, hv1_6, hfr1⟩ :=
    evalMemStmt_hPushOpHdr hw hOps200 hOpsDisj hHpW hOpsHalf hArity_half (om := om) (rem := rem)
      hwm hOP hOL hHp (cE := cE_rc) (tE := tE_rc) (nE := nE_rc)
      (by decide) (by decide) (by decide) (dv200 h200)
      ⟨⟨(dv200 h200), trivial⟩, ⟨⟨(dv200 h200), trivial⟩,
        ⟨⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩, (dv200 h200)⟩⟩⟩
      ⟨(dv200 h200), trivial⟩
      (fun wm' h' => ⟨trivial, emit_eV ((h' dvS1Depth (by decide) (by decide)).trans hDep)⟩)
      (fun wm' h' => by
        have ht' : wm' dvTblPtr = basePtr :=
          (h' dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)).trans hTbl
        obtain ⟨hlTR, heTR⟩ := hHdrLt wm' s1OffTagRec (libOff + S1Inst.tagRec E.P) (by decide)
          (fun x hx hdis _ => h' x (by omega) (by dsimp only [dvTmp7]; omega) hdis)
          ht' hS1.hdr_tagRec
        obtain ⟨hlRT, heRT⟩ := hHdrLt wm' s1OffRecTagPtr (wm (basePtr + s1OffRecTagPtr)) (by decide)
          (fun x hx hdis _ => h' x (by omega) (by dsimp only [dvTmp7]; omega) hdis) ht' rfl
        obtain ⟨hlGI, heGI⟩ := hHdrLt wm' s1OffGICnt (gIList N E.T.KI).length (by decide)
          (fun x hx hdis _ => h' x (by omega) (by dsimp only [dvTmp7]; omega) hdis) ht'
            hS1.hdr_gICnt
        have hvt' : wm' dvS1Vert = v.val :=
          (h' dvS1Vert (by decide) (by decide) (by dsimp only [dvS1Vert]; omega)).trans hVt
        have hgi' : wm' dvS1GI = gIdx.val :=
          (h' dvS1GI (by decide) (by decide) (by dsimp only [dvS1GI]; omega)).trans hGI
        have hrtPtr : wm (basePtr + s1OffRecTagPtr) +
            (v.val * (gIList N E.T.KI).length + gIdx.val) < 2 ^ w := by
          have : v.val * (gIList N E.T.KI).length + gIdx.val <
              Fintype.card N.V * (gIList N E.T.KI).length := by
            have h1 : v.val + 1 ≤ Fintype.card N.V := v.isLt
            have h2 := Nat.mul_le_mul_right (gIList N E.T.KI).length h1
            rw [Nat.add_mul, Nat.one_mul] at h2; omega
          have := hBody.recTag_le; omega
        have heIdx : evalHExpr w R A Dc wm' (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffRecTagPtr)))
            (eAdd (eMul (eV dvS1Vert) (eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt))))
              (eV dvS1GI))) =
            some (wm (basePtr + s1OffRecTagPtr) + (v.val * (gIList N E.T.KI).length + gIdx.val)) :=
          evalHExpr_add heRT (evalHExpr_add (evalHExpr_mul (by simp [evalHExpr, hvt']) heGI
            hvg_mul_w hGICnt_half) (by simp [evalHExpr, hgi']) (by omega)) (by omega)
        have hvalE : wm' (wm (basePtr + s1OffRecTagPtr) +
            (v.val * (gIList N E.T.KI).length + gIdx.val)) =
            (S1Inst.recKeys E.T).idxOf (I.v, I.gI) := by
          have := h' (wm (basePtr + s1OffRecTagPtr) + (v.val * (gIList N E.T.KI).length +
            gIdx.val)) (by have := hBody.recTag_ge; omega)
            (by have := hBody.recTag_ge; dsimp only [dvTmp7]; omega)
            (Or.inl (by have := hBody.recTag_le; omega))
          rw [this, ← add_assoc, hBody.recTag_val v gIdx, hgIdx]
        have hlIdx : (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffRecTagPtr)))
            (eAdd (eMul (eV dvS1Vert) (eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt))))
              (eV dvS1GI)))).LoadsGe 32 w R A Dc wm' :=
          ⟨⟨hlRT, ⟨⟨trivial, hlGI⟩, trivial⟩⟩, _, heIdx, by have := hBody.recTag_ge; omega⟩
        exact ⟨⟨hlTR, hlIdx⟩,
          evalHExpr_add heTR ((evalHExpr_load heIdx).trans (by rw [hvalE])) hTagVal⟩)
      (fun wm' h' => hHdrLt wm' s1OffArity arity (by decide)
        (fun x hx hdis _ => h' x (by omega) (by dsimp only [dvTmp7]; omega) hdis)
        ((h' dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)).trans hTbl)
        hS1.hdr_arity)
      hDepW hTagVal (hHalf_w _ hArity_half)
      (le_trans (recCon_hdr_cost_le w arity) hrem)
  have hrem1' : rem - (pushOpHdrCost w + 66 * w + 1000) ≤ rem1 :=
    sub_le_of_le hrem1 (recCon_hdr_cost_le' w)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hfr1_out : ∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm1 x = wm x := hfr1
  let keptR : List ℕ := [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6]
  let InvR : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ arity ∧ wm' dvIBnd = arity ∧ wm' dvI = arity - n ∧
    (∀ j : Fin (arity - n),
      let r := I.recAddr j.val
      wm' (hp0 + 2 * j.val) = r.1 ∧ wm' (hp0 + 2 * j.val + 1) = r.2) ∧
    (∀ x, 32 ≤ x → x ∉ keptR → (x < hp0 ∨ hp1 ≤ x) → wm' x = wm1 x)
  have hInvR_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvR n w1 → InvR n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, hj, hoth⟩
    refine ⟨hn, (heq dvIBnd (by decide)).symm.trans hb, (heq dvI (by decide)).symm.trans hi,
      fun j => ⟨(heq _ (by omega)).symm.trans (hj j).1, (heq _ (by omega)).symm.trans (hj j).2⟩,
      fun x hx hnot hd => (heq x hx).symm.trans (hoth x hx hnot hd)⟩
  have hInvR_init : ∀ w2, (∀ x, 32 ≤ x → w2 x =
      Function.update (Function.update wm1 dvI 0) dvIBnd arity x) → InvR (arity - 0) w2 := by
    intro w2 h2
    refine ⟨le_rfl, ?_, ?_, fun j => absurd j.isLt (by omega), fun x hx hnot _ => ?_⟩
    · rw [h2 dvIBnd (by decide), Function.update_self]
    · rw [h2 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · have hnb : x ≠ dvIBnd := fun h => hnot (by simp [keptR, h])
      have hni : x ≠ dvI := fun h => hnot (by simp [keptR, h])
      rw [h2 x hx, Function.update_of_ne hnb, Function.update_of_ne hni]
  have hInvR_lo : ∀ n w', InvR n w' → w' dvIBnd = arity ∧ w' dvI = arity - n ∧
      (0 < n → w' dvI < arity) := fun n w' ⟨hn, hb, hi, _, _⟩ => ⟨hb, hi, fun h0 => by omega⟩
  have hStepR : ∀ n wm' om' rem', 0 < n → InvR n wm' → (∀ x, wm' x < 2 ^ w) →
      900 * w + 5000 ≤ rem' →
      ∃ wmB omB remB,
        evalMemStmt w R A u Dc
          (mSeqList
            [ hAssign dvTmp1 (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffRecAddrPtr)))
                (eMul (eC 3) (eV dvI))),
              hAssign dvTmp2 (eLoad (eV dvTmp1)),
              hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
              hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))),
              hIfZero (eV dvTmp2)
                (mSeqList
                  [ hAssign dvTmp5
                      (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocCOff)))
                        (eAdd (eMul (eSub (eV dvS1Wc) (eC 1))
                            (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffCS))) (eC 2)))
                          (eV dvTmp3))),
                    hAssign dvTmp6
                      (eMul (eV dvS1Wc) (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffCS))) (eC 2))) ])
                (hIfZero (eSub (eV dvTmp2) (eC 1))
                  (mSeqList
                    [ hAssign dvTmp5
                        (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocNIn))) (eV dvTmp3)),
                      hAssign dvTmp6 (eLoad (eAdd (eV dvScore0) (eC s1LocRecSize))) ])
                  (hIfZero (eSub (eV dvTmp2) (eC 2))
                    (mSeqList
                      [ hAssign dvTmp5
                          (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSOff)))
                            (eAdd (eMul (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSelS)))
                                  (eV dvTmp3)) (eLoad (eAdd (eV dvScore0) (eC s1LocSelCs))))
                              (eV dvTmp4))),
                        hAssign dvTmp6
                          (eMul (eLoad (eAdd (eV dvScore0) (eC s1LocSelS)))
                            (eLoad (eAdd (eV dvScore0) (eC s1LocSelCs)))) ])
                    (hIfZero (eUlt (eV dvTmp2) (eC 5))
                      (mSeqList
                        [ hAssign dvTmp5
                            (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDOff)))
                              (eAdd (eMul (eAdd (eMul (eC 2) (eV dvTmp3))
                                    (eSub (eV dvTmp2) (eC 5)))
                                  (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize))))
                                (eV dvTmp4))),
                          hAssign dvTmp6
                            (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffDVecPtr)))
                              (eAdd (eMul (eV dvS1GI) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))))
                                (eV dvTmp3)))) ])
                      (mSeqList
                        [ hAssign dvTmp5
                            (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocPOff)))
                              (eAdd (eMul (eAdd (eMul (eC 2) (eV dvTmp3))
                                    (eSub (eV dvTmp2) (eC 3)))
                                  (eLoad (eAdd (eV dvScore0) (eC s1LocPaySize))))
                                (eAdd (eMul (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSpay)))
                                      (eDiv (eV dvTmp4) (eC 2)))
                                    (eLoad (eAdd (eV dvScore0) (eC s1LocPayCs))))
                                  (eMod (eV dvTmp4) (eC 2))))),
                          hAssign dvTmp6
                            (eMul (eLoad (eAdd (eV dvScore0) (eC s1LocSpay)))
                              (eLoad (eAdd (eV dvScore0) (eC s1LocPayCs)))) ])))),
              hStore (eAdd (eV dvAcc2) (eMul (eC 2) (eV dvI))) (eV dvTmp5),
              hStore (eAdd (eV dvAcc2) (eAdd (eMul (eC 2) (eV dvI)) (eC 1))) (eV dvTmp6) ])
          wm' om' rem' = some (wmB, omB, remB) ∧
        rem' - (900 * w + 5000) ≤ remB ∧ wmB dvI = wm' dvI ∧ wmB dvIBnd = wm' dvIBnd ∧
        InvR (n - 1) (Function.update wmB dvI (wm' dvI + 1)) := by
    intro n wm' om' rem' hn ⟨hn_le, hb', hi', hj', hoth'⟩ hwm' hrem'
    let k := arity - n
    have hk_lt : k < arity := by omega
    have hk_out : ∀ x, 32 ≤ x → x ∉ keptR →
        x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] → (x < hp0 ∨ hp1 ≤ x) →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x :=
      fun x hx hnot hnot1 hdh hdo => (hoth' x hx hnot hdh).trans (hfr1_out x hx hnot1 hdo)
    have hTbl_pre : wm' dvTblPtr = basePtr :=
      (hk_out dvTblPtr (by decide) (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)
        (by dsimp only [dvTblPtr]; omega)).trans hTbl
    have hSc0_pre : wm' dvScore0 = locPtr :=
      (hk_out dvScore0 (by decide) (by decide) (by decide) (by dsimp only [dvScore0]; omega)
        (by dsimp only [dvScore0]; omega)).trans hLoc.loc_ptr
    let raP := wm (basePtr + s1OffRecAddrPtr)
    have hra_ge : 200 ≤ raP := by have := hBody.recAddr_ge; omega
    have hra_le : raP + 3 * k + 3 ≤ basePtr + (s1StaticWords S E libOff basePtr).length := by
      have := hBody.recAddr_le; dsimp only [raP, arity, nE, nI] at *; omega
    let sp := s1RecAddrSpec E.P k
    have hsp_vals := hBody.recAddr_val ⟨k, hk_lt⟩
    have hra_keep : ∀ x, basePtr ≤ x → x < basePtr + (s1StaticWords S E libOff basePtr).length →
        wm' x = wm x := fun x h1 h2 =>
      hk_out x (by omega) (not_mem_of_200 (by decide) (by omega))
        (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    have hhdr_le : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
      dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
    have hsp_off : s1OffRecAddrPtr < s1HdrSize := by decide
    have hra_ge_b : basePtr ≤ raP := hBody.recAddr_ge
    obtain ⟨wmB4, remB4, hev14, hremB4, hm4_t2, hm4_t3, hvB4, hkeep4⟩ :=
      recCon_step14 hw h200 hBase200 (by omega) hra_ge (by omega) (lt_trans hk_lt hArity_half)
        hwm' hTbl_pre hi'
        (hra_keep _ (by omega) (by omega))
        ((hra_keep _ (by omega) (by omega)).trans hsp_vals.1)
        ((hra_keep _ (by omega) (by omega)).trans hsp_vals.2.1)
        ((hra_keep _ (by omega) (by omega)).trans hsp_vals.2.2)
        (om' := om') (rem' := rem') (by omega)
    have hwmB4_lt := (evalMemStmt_props w R A u Dc (by omega) rem' _ wm' om' wmB4 om' remB4
      hev14 hwm').2
    have hS1_4 : S1MemOK S E libOff basePtr wmB4 :=
      s1MemOK_of_frame hS1 fun x hx1 hx2 =>
        (hkeep4 x (by omega) (not_mem_of_200 (by decide) (by omega))).trans
          (hk_out x (by omega) (not_mem_of_200 (by decide) (by omega))
            (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    have hLoc4 : S1LocMemOK I locPtr wmB4 :=
      s1LocMemOK_of_frame hLoc ((hkeep4 dvScore0 (by decide) (by decide)).trans (hSc0_pre.trans
        hLoc.loc_ptr.symm))
        fun x hx1 hx2 => (hkeep4 x (by omega) (not_mem_of_200 (by decide) (by omega))).trans
          (hk_out x (by omega) (not_mem_of_200 (by decide) (by omega)) (not_mem_of_200 (by decide)
            (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    obtain ⟨wmB5, remB5, hevB5, hremB5, hvB5_5, hvB5_6, hfrB5⟩ :=
      evalMemStmt_hS1EmitRecCon_branch S E hw hBase200 hLoc200 (by omega) hEO (om := om')
        (rem := remB4) hwmB4_lt hS1_4
        ((hkeep4 dvTblPtr (by decide) (by decide)).trans hTbl_pre) a haLe hDepPos valS valSep
        hAdm hwc v gIdx hgIdx
        ((hkeep4 dvS1GI (by decide) (by decide)).trans ((hk_out dvS1GI (by decide) (by decide)
          (by decide)
          (by dsimp only [dvS1GI]; omega) (by dsimp only [dvS1GI]; omega)).trans hGI))
        ((hkeep4 dvS1Wc (by decide) (by decide)).trans ((hk_out dvS1Wc (by decide) (by decide)
          (by decide)
          (by dsimp only [dvS1Wc]; omega) (by dsimp only [dvS1Wc]; omega)).trans hWc))
        hLoc4 ⟨k, hk_lt⟩ hm4_t2 hm4_t3 hvB4
        (show 600 * w + 3000 ≤ remB4 by
          omega)
    have hwmB5_lt := (evalMemStmt_props w R A u Dc (by omega) remB4 _ wmB4 om' wmB5 om' remB5
      hevB5 hwmB4_lt).2
    have hkeep5_out : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6] →
        wmB5 x = wm' x := fun x hx hnot =>
      (hfrB5 x hx (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h]))).trans
        (hkeep4 x hx (fun h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h <;> exact hnot (by simp [h])))
    have hm5_a2 : wmB5 dvAcc2 = hp0 :=
      (hkeep5_out dvAcc2 (by decide) (by decide)).trans
        ((hoth' dvAcc2 (by decide) (by decide) (by dsimp only [dvAcc2]; omega)).trans hv1_a2)
    have hm5_i : wmB5 dvI = k := (hkeep5_out dvI (by decide) (by decide)).trans hi'
    have h2k_w : 2 * k < 2 ^ w := by omega
    have hhk_w : hp0 + 2 * k + 1 < 2 ^ w := by dsimp only [arity, nE, nI] at hk_lt; omega
    obtain ⟨wmB7, remB7, hev67, hrem67, hvB6, hvB7, hfr67⟩ :=
      hS1EmitRecCon_stores hw h200 h1_w h2_w hk_lt hArity_half (by omega) h2k_w hhk_w
        hwmB5_lt hm5_a2 hm5_i hvB5_5 hvB5_6 (om' := om') (remB5 := remB5) (by omega)
    have hev57 : evalMemStmt w R A u Dc (mSeqList [_, _, _]) wmB4 om' remB4 =
        some (wmB7, om', remB7) := hMemStmt_seq_eq (by omega) hwmB4_lt hevB5 hev67
    have hevAll := evalMemStmt_mSeqList_append (by omega)
      [ hAssign dvTmp1 (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffRecAddrPtr)))
          (eMul (eC 3) (eV dvI))),
        hAssign dvTmp2 (eLoad (eV dvTmp1)),
        hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
        hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))) ]
      _ (by simp) (by simp) wm' om' wmB4 om' wmB7 om' rem' remB4 remB7 hwm' hev14 hev57
    have hcB : rem' - (900 * w + 5000) ≤ remB7 := sub_le_of_le
      (sub_le_chain (sub_le_chain hremB4 hremB5) hrem67) (recCon_step_cost_le' w)
    refine ⟨wmB7, om', remB7, hevAll, hcB,
      (hfr67 dvI (by decide) (by dsimp only [dvI]; omega) (by dsimp only [dvI]; omega)).trans
        (hm5_i.trans hi'.symm),
      (hfr67 dvIBnd (by decide) (by dsimp only [dvIBnd]; omega)
        (by dsimp only [dvIBnd]; omega)).trans
        (hkeep5_out dvIBnd (by decide) (by decide)),
      ⟨by omega, ?_, ?_, fun j => ?_, fun x hx hnot hd => ?_⟩⟩
    · rw [Function.update_of_ne (by decide)]
      exact (hfr67 dvIBnd (by decide) (by dsimp only [dvIBnd]; omega)
        (by dsimp only [dvIBnd]; omega)).trans
        ((hkeep5_out dvIBnd (by decide) (by decide)).trans hb')
    · exact (Function.update_self dvI _ wmB7).trans (by
        rw [hi']; exact arith_sub_add_one hn hn_le)
    · rw [Function.update_of_ne (by dsimp only [dvI]; omega),
        Function.update_of_ne (by dsimp only [dvI]; omega)]
      have hj_le : j.val ≤ k :=
        Nat.lt_succ_iff.mp (lt_of_lt_of_eq j.isLt (arith_sub_add_one hn hn_le).symm)
      rcases Nat.lt_or_eq_of_le hj_le with hlt | heq
      · exact ⟨(hfr67 _ (by omega) (by omega) (by omega)).trans
          ((hkeep5_out _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans
            (hj' ⟨j.val, by omega⟩).1),
          (hfr67 _ (by omega) (by omega) (by omega)).trans
            ((hkeep5_out _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans
              (hj' ⟨j.val, by omega⟩).2)⟩
      · simp only [heq]; exact ⟨hvB6, hvB7⟩
    · rw [Function.update_of_ne (fun h => hnot (by simp [keptR, h]))]
      exact (hfr67 x hx (by omega) (by omega)).trans
        ((hkeep5_out x hx (fun h => hnot
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))).trans (hoth' x hx hnot hd))
  have hloR : evalHExpr w R A Dc wm1 (eC 0) = some 0 := by simp [evalHExpr, ramWordMask]
  have hhiR : ∀ wm2, (∀ x, 32 ≤ x → x ≠ dvI → wm2 x = wm1 x) →
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffArity))).LoadsGe 32 w R A Dc wm2 ∧
      evalHExpr w R A Dc wm2 (eLoad (eAdd (eV dvTblPtr) (eC s1OffArity))) = some arity :=
    fun wm2 h2 => hHdrLt wm2 s1OffArity arity (by decide)
      (fun x hx hdo hdh => (h2 x (by omega) (by dsimp only [dvI]; omega)).trans
        (hfr1 x (by omega) (not_mem_of_200 (by decide) hx) hdo))
      ((h2 dvTblPtr (by decide) (by decide)).trans
        ((hfr1_out dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)).trans hTbl))
      hS1.hdr_arity
  obtain ⟨wm2, om2, rem2, hev2, hrem2, hIF2⟩ :=
    evalMemStmt_hForRange_run (by omega) dvI dvIBnd (dv200 h200) (dv200 h200)
      (by decide) (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffArity))) _ (900 * w + 5000)
      (by decide) (by decide) trivial ⟨(dv200 h200), trivial⟩ wm1 om rem1 0 arity
      hwm1_lt trivial hloR hhiR (Nat.zero_le _) (hHalf_w _ hArity_half) InvR hInvR_fr hInvR_init
      hInvR_lo hStepR (by
        have hm := Nat.mul_le_mul_left arity (show 900 * w + 5000 + 174 ≤ 900 * w + 5500 by omega)
        rw [Nat.sub_zero]; dsimp only [hExprCost]
        dsimp only [s1EmitRecConCost] at hrem
        dsimp only [arity, nE, nI] at hm ⊢; omega)
  have hom2 : om2 = om :=
    evalMemStmt_hForRange_om_eq (by omega) (by
      simp only [mSeqList, MemStmt.NoStoreOut, Bool.and_eq_true]
      repeat first
        | constructor
        | exact hAssign_noStoreOut _ _
        | exact hStore_noStoreOut _ _
        | refine hIfZero_noStoreOut _ ?_ ?_
        | exact (Bool.and_eq_true _ _).mpr ⟨hAssign_noStoreOut _ _, hAssign_noStoreOut _ _⟩) hev2
  rw [hom2] at hev2
  rcases hIF2 with ⟨_, _, _, hj2, hoth2⟩
  rw [Nat.sub_zero] at hj2
  have hkeep_hdr : ∀ x, opsPtr + 7 * opsLen ≤ x → x < opsPtr + 7 * opsLen + 7 → wm2 x = wm1 x :=
    fun x h1 h2 => hoth2 x (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega))
  have hm := Nat.mul_le_mul_left arity (show 900 * w + 5000 + 174 ≤ 900 * w + 5500 by omega)
  rw [Nat.sub_zero] at hrem2
  dsimp only [hExprCost] at hrem2
  have hcTot : rem - s1EmitRecConCost (E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)) w ≤
      rem2 := by
    dsimp only [s1EmitRecConCost]
    exact sub_le_of_le (sub_le_chain hrem1' hrem2)
      (by dsimp only [arity, nE, nI] at hm hrem2 ⊢; omega)
  refine ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm hev1 hev2, hcTot,
    (hoth2 dvS1OpsLen (by decide) (by decide) (by dsimp only [dvS1OpsLen]; omega)).trans hv1_ol,
    (hoth2 dvHeap (by decide) (by decide) (by dsimp only [dvHeap]; omega)).trans hv1_hp, ?_, ?_⟩
  · dsimp only [op, FCon.toSymOp, FCon.shiftTag, S1Inst.recCon, SymOpMem]
    refine ⟨rfl, (hkeep_hdr _ (by omega) (by omega)).trans hv1_0,
      (hkeep_hdr _ (by omega) (by omega)).trans hv1_1,
      (hkeep_hdr _ (by omega) (by omega)).trans hv1_2,
      by rw [(hkeep_hdr _ (by omega) (by omega)).trans hv1_3]; omega,
      (hkeep_hdr _ (by omega) (by omega)).trans hv1_4, ?_, ?_, ?_, fun j => ?_⟩
    · rw [(hkeep_hdr _ (by omega) (by omega)).trans hv1_5]; simp [S1Inst.nE, S1Inst.nI, I]
    · rw [(hkeep_hdr _ (by omega) (by omega)).trans hv1_6]
    · rw [(hkeep_hdr _ (by omega) (by omega)).trans hv1_6]; simp [S1Inst.nE, S1Inst.nI, I]
    · rw [(hkeep_hdr _ (by omega) (by omega)).trans hv1_6]
      have hj_len : j.val < arity := by simpa [arity, S1Inst.nE, S1Inst.nI, I] using j.isLt
      simpa using hj2 ⟨j.val, hj_len⟩
  · intro x hx hnot hdo hdh
    exact (hoth2 x hx (fun h => by
      simp only [keptR, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h <;> exact hnot (by simp [h])) hdh).trans
      (hfr1 x hx (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h <;> exact hnot (by simp [h])) hdo)

/-- Emit `selFinal`, `zeroCon`, `payFinals`, `agreeCons`, and `padConsAll` shifted by
`libOff`. -/
def hS1EmitSelZero : MemStmt :=
  let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
  let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
  mSeqList
    [ hPushOp1 (eC 1) (eAdd (tbl s1OffLibOff) (eC 1)) (eAdd (loc s1LocSOff) (eC 1)) (eC 0),
      hPushOp1 (loc s1LocPayMax) (tbl s1OffLibOff) (loc s1LocZOff)
        (eUlt (eC 0) (loc s1LocPayMax)) ]

def hS1EmitPayFinals : MemStmt :=
  let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
  let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
  hForRange dvI dvIBnd (eC 0) (tbl s1OffPayFinLen)
    (mSeqList
      [ hAssign dvTmp1 (eLoad (eAdd (tbl s1OffPayFinPtr) (eV dvI))),
        hPushOp1 (eC 1) (eAdd (tbl s1OffLibOff) (eC 1))
          (eAdd (loc s1LocPOff)
            (eAdd (eMul (eC 2) (eMul (eV dvTmp1) (loc s1LocPaySize))) (eC 1)))
          (eC 0) ])

def hS1EmitAgreeCons : MemStmt :=
  let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
  let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
  hForRange dvI dvIBnd (eC 0) (loc s1LocAgrLen)
    (mSeqList
      [ hAssign dvTmp1 (eLoad (eAdd (loc s1LocAgrPtr) (eMul (eC 2) (eV dvI)))),
        hAssign dvTmp2 (eLoad (eAdd (loc s1LocAgrPtr) (eAdd (eMul (eC 2) (eV dvI)) (eC 1)))),
        hIfZero (eV dvTmp2)
          (hAssign dvTmp3 (eLoad (eAdd (loc s1LocSupSrcOffPtr) (eV dvTmp1))))
          (hAssign dvTmp3 (eLoad (eAdd (loc s1LocSupDstOffPtr) (eV dvTmp1)))),
        hPushOp2 (eV dvS1ValS) (eAdd (tbl s1OffLibOff) (eC 2))
          (eV dvTmp3) (eUlt (eC 0) (eV dvS1ValS))
          (loc s1LocRefOff) (eUlt (eC 0) (eV dvS1ValS)) ])

def hS1EmitPadConsAll : MemStmt :=
  let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
  let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
  hForRange dvI dvIBnd (eC 0) (tbl s1OffPadOrdLen)
    (mSeqList
      [ hAssign dvTmp1 (eLoad (eAdd (tbl s1OffPadOrdPtr) (eMul (eC 2) (eV dvI)))),
        hAssign dvTmp2 (eLoad (eAdd (tbl s1OffPadOrdPtr) (eAdd (eMul (eC 2) (eV dvI)) (eC 1)))),
        hAssign dvTmp3
          (eLoad (eAdd (tbl s1OffDemIncPtr)
            (eAdd (eMul (eC 2) (eAdd (eMul (eV dvS1Vert) (tbl s1OffNI)) (eV dvTmp1)))
              (eV dvTmp2)))),
        hIfZero (eV dvTmp2)
          (hAssign dvTmp4 (eLoad (eAdd (loc s1LocDemSrcOffPtr) (eV dvTmp1))))
          (hAssign dvTmp4 (eLoad (eAdd (loc s1LocDemDstOffPtr) (eV dvTmp1)))),
        hAssign dvTmp5
          (eAdd (loc s1LocDOff)
            (eMul (eAdd (eMul (eC 2) (eV dvTmp1)) (eV dvTmp2)) (loc s1LocPadSize))),
        hIfZero (eV dvTmp3)
          (hAssign dvTmp6 (eC 0))
          (hAssign dvTmp6 (eLoad (eAdd (eV dvS1APtr) (eV dvTmp1)))),
        hPushOp2 (eV dvTmp6) (eAdd (tbl s1OffLibOff) (eC 2))
          (eV dvTmp4) (eUlt (eC 0) (eV dvTmp6))
          (eV dvTmp5) (eUlt (eC 0) (eV dvTmp6)),
        hPushOp1 (eSub (loc s1LocPadSize) (eV dvTmp6)) (tbl s1OffLibOff)
          (eAdd (eV dvTmp5) (eV dvTmp6))
          (eUlt (eC 0) (eSub (loc s1LocPadSize) (eV dvTmp6))) ])

def hS1EmitFixedCons : MemStmt :=
  mSeqList [hS1EmitSelZero, hS1EmitPayFinals, hS1EmitAgreeCons, hS1EmitPadConsAll]

lemma hS1EmitFixedCons_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hS1EmitFixedCons.AllSlotsLt (2 ^ w) := by
  dsimp only [hS1EmitFixedCons, hS1EmitSelZero, hS1EmitPayFinals, hS1EmitAgreeCons,
    hS1EmitPadConsAll]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl
    · exact hPushOp1_allSlotsLt w h32 h200 (by decide) (by decide) (by decide) (by decide)
        trivial ⟨⟨(dv200 h200), trivial⟩, trivial⟩
        ⟨⟨(dv200 h200), trivial⟩, trivial⟩ trivial
    · exact hPushOp1_allSlotsLt w h32 h200 (by decide) (by decide) (by decide) (by decide)
        ⟨(dv200 h200), trivial⟩ ⟨(dv200 h200), trivial⟩
        ⟨(dv200 h200), trivial⟩ ⟨trivial, ⟨(dv200 h200), trivial⟩⟩
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32 (dv200 h200) (dvLt h200)
      (by decide) (by decide) trivial ⟨(dv200 h200), trivial⟩ ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide)
        ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩
    · exact hPushOp1_allSlotsLt w h32 h200 (by decide) (by decide) (by decide) (by decide)
        trivial ⟨⟨(dv200 h200), trivial⟩, trivial⟩
        ⟨⟨(dv200 h200), trivial⟩, ⟨⟨trivial, ⟨(dv200 h200),
          ⟨(dv200 h200), trivial⟩⟩⟩, trivial⟩⟩ trivial
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32 (dv200 h200) (dvLt h200)
      (by decide) (by decide) trivial ⟨(dv200 h200), trivial⟩ ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide)
        ⟨⟨(dv200 h200), trivial⟩, ⟨trivial, (dv200 h200)⟩⟩
    · exact hAssign_allSlotsLt w dvTmp2 _ (dvLt h200) h32 (by decide)
        ⟨⟨(dv200 h200), trivial⟩, ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩
    · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200)
        (hAssign_allSlotsLt w dvTmp3 _ (dvLt h200) h32 (by decide)
          ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩)
        (hAssign_allSlotsLt w dvTmp3 _ (dvLt h200) h32 (by decide)
          ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩)
    · exact hPushOp2_allSlotsLt w h32 h200 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (dv200 h200) ⟨⟨(dv200 h200), trivial⟩, trivial⟩
        (dv200 h200) ⟨trivial, (dv200 h200)⟩
        ⟨(dv200 h200), trivial⟩ ⟨trivial, (dv200 h200)⟩
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32 (dv200 h200) (dvLt h200)
      (by decide) (by decide) trivial ⟨(dv200 h200), trivial⟩ ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp1 _ (dvLt h200) h32 (by decide)
        ⟨⟨(dv200 h200), trivial⟩, ⟨trivial, (dv200 h200)⟩⟩
    · exact hAssign_allSlotsLt w dvTmp2 _ (dvLt h200) h32 (by decide)
        ⟨⟨(dv200 h200), trivial⟩, ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩
    · exact hAssign_allSlotsLt w dvTmp3 _ (dvLt h200) h32 (by decide)
        ⟨⟨(dv200 h200), trivial⟩, ⟨⟨trivial, ⟨⟨(dv200 h200),
          ⟨(dv200 h200), trivial⟩⟩, (dv200 h200)⟩⟩, (dv200 h200)⟩⟩
    · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200)
        (hAssign_allSlotsLt w dvTmp4 _ (dvLt h200) h32 (by decide)
          ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩)
        (hAssign_allSlotsLt w dvTmp4 _ (dvLt h200) h32 (by decide)
          ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩)
    · exact hAssign_allSlotsLt w dvTmp5 _ (dvLt h200) h32 (by decide)
        ⟨⟨(dv200 h200), trivial⟩, ⟨⟨⟨trivial, (dv200 h200)⟩,
          (dv200 h200)⟩, ⟨(dv200 h200), trivial⟩⟩⟩
    · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) (dv200 h200)
        (hAssign_allSlotsLt w dvTmp6 _ (dvLt h200) h32 (by decide) trivial)
        (hAssign_allSlotsLt w dvTmp6 _ (dvLt h200) h32 (by decide)
          ⟨(dv200 h200), (dv200 h200)⟩)
    · exact hPushOp2_allSlotsLt w h32 h200 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (dv200 h200) ⟨⟨(dv200 h200), trivial⟩, trivial⟩
        (dv200 h200) ⟨trivial, (dv200 h200)⟩
        (dv200 h200) ⟨trivial, (dv200 h200)⟩
    · exact hPushOp1_allSlotsLt w h32 h200 (by decide) (by decide) (by decide) (by decide)
        ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩ ⟨(dv200 h200), trivial⟩
        ⟨(dv200 h200), (dv200 h200)⟩
        ⟨trivial, ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩⟩

lemma hS1EmitFixedCons_maxConst {Bnd : ℕ} (h60 : 60 < Bnd) :
    hS1EmitFixedCons.maxConst < Bnd := by
  dsimp only [hS1EmitFixedCons, hS1EmitSelZero, hS1EmitPayFinals, hS1EmitAgreeCons,
    hS1EmitPadConsAll]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · refine mSeqList_maxConst_lt _ (by omega) fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl
    · exact hPushOp1_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst, s1OffLibOff]; omega)
        (by simp [HExpr.maxConst, s1LocSOff]; omega) (by simp [HExpr.maxConst]; omega)
    · exact hPushOp1_maxConst (by omega) (by simp [HExpr.maxConst, s1LocPayMax]; omega)
        (by simp [HExpr.maxConst, s1OffLibOff]; omega)
        (by simp [HExpr.maxConst, s1LocZOff]; omega)
        (by simp [HExpr.maxConst, s1LocPayMax]; omega)
  · rw [hForRange_maxConst]
    have hb : (mSeqList [
        hAssign dvTmp1 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayFinPtr)))
          (eV dvI))),
        hPushOp1 (eC 1) (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eC 1))
          (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocPOff)))
            (eAdd (eMul (eC 2) (eMul (eV dvTmp1)
              (eLoad (eAdd (eV dvScore0) (eC s1LocPaySize))))) (eC 1))) (eC 0)]).maxConst
        < Bnd := by
      refine mSeqList_maxConst_lt _ (by omega) fun s' hs' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl
      · simp [hAssign_maxConst, HExpr.maxConst, s1OffPayFinPtr]; omega
      · exact hPushOp1_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst, s1OffLibOff]; omega)
          (by simp [HExpr.maxConst, s1LocPOff, s1LocPaySize]; omega)
          (by simp [HExpr.maxConst]; omega)
    simp [HExpr.maxConst, s1OffPayFinLen]; omega
  · rw [hForRange_maxConst]
    have hb : (mSeqList [
        hAssign dvTmp1 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocAgrPtr)))
          (eMul (eC 2) (eV dvI)))),
        hAssign dvTmp2 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocAgrPtr)))
          (eAdd (eMul (eC 2) (eV dvI)) (eC 1)))),
        hIfZero (eV dvTmp2)
          (hAssign dvTmp3 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupSrcOffPtr)))
            (eV dvTmp1))))
          (hAssign dvTmp3 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupDstOffPtr)))
            (eV dvTmp1)))),
        hPushOp2 (eV dvS1ValS) (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eC 2))
          (eV dvTmp3) (eUlt (eC 0) (eV dvS1ValS))
          (eLoad (eAdd (eV dvScore0) (eC s1LocRefOff)))
          (eUlt (eC 0) (eV dvS1ValS))]).maxConst < Bnd := by
      refine mSeqList_maxConst_lt _ (by omega) fun s' hs' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl
      · simp [hAssign_maxConst, HExpr.maxConst, s1LocAgrPtr]; omega
      · simp [hAssign_maxConst, HExpr.maxConst, s1LocAgrPtr]; omega
      · rw [hIfZero_maxConst]
        simp [hAssign_maxConst, HExpr.maxConst, s1LocSupSrcOffPtr, s1LocSupDstOffPtr]; omega
      · exact hPushOp2_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst, s1OffLibOff]; omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst, s1LocRefOff]; omega)
          (by simp [HExpr.maxConst]; omega)
    simp [HExpr.maxConst, s1LocAgrLen]; omega
  · rw [hForRange_maxConst]
    have hb : (mSeqList [
        hAssign dvTmp1 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdPtr)))
          (eMul (eC 2) (eV dvI)))),
        hAssign dvTmp2 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdPtr)))
          (eAdd (eMul (eC 2) (eV dvI)) (eC 1)))),
        hAssign dvTmp3 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffDemIncPtr)))
          (eAdd (eMul (eC 2) (eAdd (eMul (eV dvS1Vert) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))))
            (eV dvTmp1))) (eV dvTmp2)))),
        hIfZero (eV dvTmp2)
          (hAssign dvTmp4 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDemSrcOffPtr)))
            (eV dvTmp1))))
          (hAssign dvTmp4 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDemDstOffPtr)))
            (eV dvTmp1)))),
        hAssign dvTmp5 (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDOff)))
          (eMul (eAdd (eMul (eC 2) (eV dvTmp1)) (eV dvTmp2))
            (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize))))),
        hIfZero (eV dvTmp3) (hAssign dvTmp6 (eC 0))
          (hAssign dvTmp6 (eLoad (eAdd (eV dvS1APtr) (eV dvTmp1)))),
        hPushOp2 (eV dvTmp6) (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eC 2))
          (eV dvTmp4) (eUlt (eC 0) (eV dvTmp6)) (eV dvTmp5) (eUlt (eC 0) (eV dvTmp6)),
        hPushOp1 (eSub (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize))) (eV dvTmp6))
          (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eAdd (eV dvTmp5) (eV dvTmp6))
          (eUlt (eC 0) (eSub (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize)))
            (eV dvTmp6)))]).maxConst < Bnd := by
      refine mSeqList_maxConst_lt _ (by omega) fun s' hs' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hAssign_maxConst, HExpr.maxConst, s1OffPadOrdPtr]; omega
      · simp [hAssign_maxConst, HExpr.maxConst, s1OffPadOrdPtr]; omega
      · simp [hAssign_maxConst, HExpr.maxConst, s1OffDemIncPtr, s1OffNI]; omega
      · rw [hIfZero_maxConst]
        simp [hAssign_maxConst, HExpr.maxConst, s1LocDemSrcOffPtr, s1LocDemDstOffPtr]; omega
      · simp [hAssign_maxConst, HExpr.maxConst, s1LocDOff, s1LocPadSize]; omega
      · rw [hIfZero_maxConst]; simp [hAssign_maxConst, HExpr.maxConst]; omega
      · exact hPushOp2_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst, s1OffLibOff]; omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst]; omega)
      · exact hPushOp1_maxConst (by omega)
          (by simp [HExpr.maxConst, s1LocPadSize]; omega)
          (by simp [HExpr.maxConst, s1OffLibOff]; omega)
          (by simp [HExpr.maxConst]; omega)
          (by simp [HExpr.maxConst, s1LocPadSize]; omega)
    simp [HExpr.maxConst, s1OffPadOrdLen]; omega

def s1EmitSelZeroCost (w : ℕ) : ℕ := 2 * pushOpHdrCost w + 2000
def s1EmitPayFinalsCost (nE w : ℕ) : ℕ :=
  16 * w + 400 + nE * (pushOpHdrCost w + 200 * w + 2400)
def s1EmitAgreeConsCost (nE w : ℕ) : ℕ :=
  16 * w + 400 + 2 * nE * (pushOpHdrCost w + 200 * w + 3400)
def s1EmitPadConsCost (nI w : ℕ) : ℕ :=
  16 * w + 400 + 2 * nI * (2 * pushOpHdrCost w + 600 * w + 6500)
def s1EmitFixedConsCost (nI nE w : ℕ) : ℕ :=
  s1EmitSelZeroCost w + s1EmitPayFinalsCost nE w + s1EmitAgreeConsCost nE w +
    s1EmitPadConsCost nI w

private lemma selZero_cost_le (w : ℕ) :
    let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
    let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
    (pushOpHdrCost w + 250 + hExprCost w (eC 1) + hExprCost w (eAdd (tbl s1OffLibOff) (eC 1)) +
      hExprCost w (eAdd (loc s1LocSOff) (eC 1)) + hExprCost w (eC 0)) +
    (pushOpHdrCost w + 250 + hExprCost w (loc s1LocPayMax) + hExprCost w (tbl s1OffLibOff) +
      hExprCost w (loc s1LocZOff) + hExprCost w (eUlt (eC 0) (loc s1LocPayMax))) ≤
    s1EmitSelZeroCost w := by
  dsimp only [hExprCost, s1EmitSelZeroCost]; omega

lemma evalMemStmt_hS1EmitSelZero {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr locPtr opsPtr opsLen hp0 maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocOps : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ opsPtr)
    (hOpsDisj : opsPtr + 7 * (opsLen + 2) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 4 < 2 ^ w) (hOpsHalf : opsLen + 1 < 2 ^ (w - 1))
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc) (v : N.V)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    (hLoc : S1LocMemOK
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := v, Wc := S1Inst.cntWidth E.P (detDepth E.T a) } locPtr wm)
    {rem : ℕ} (hrem : s1EmitSelZeroCost w ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := v, Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let ops := ([I.selFinal, I.zeroCon].map fun C => (C.shiftTag libOff).toSymOp)
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1EmitSelZero wm om rem = some (wm', om, rem') ∧
      rem - s1EmitSelZeroCost w ≤ rem' ∧
      wm' dvS1OpsLen = opsLen + 2 ∧ wm' dvHeap = hp0 + 4 ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (hp0 + 4) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 14 ≤ x) →
        (x < hp0 ∨ hp0 + 4 ≤ x) → wm' x = wm x) := by
  intro I ops
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hLocW : locPtr + s1LocSize < 2 ^ w := by omega
  have h200L : 200 ≤ locPtr := by omega
  have hCap : I.total + 64 < 2 ^ (w - 1) :=
    (s1Inst_total_le_cap S E a haLe valS valSep hAdm v hwc).trans_lt hEO.tot_half
  have hSOff1_w : I.sOff + 1 < 2 ^ w := by
    have : I.sOff ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff]; omega
    exact hHalf_w _ (by omega)
  have hZOff_w : I.zOff < 2 ^ w := by
    have : I.zOff ≤ I.total := by dsimp only [S1Inst.total]; omega
    exact hHalf_w _ (by omega)
  have hPM_w : I.payMax < 2 ^ w := by
    have : I.payMax ≤ I.total := by dsimp only [S1Inst.total]; omega
    exact hHalf_w _ (by omega)
  have hLib1_w : libOff + 1 < 2 ^ w := by
    have := hEO.libOff_lt; have h0 : 3 ≤ S1Inst.tagRec E.P := by
      dsimp only [S1Inst.tagRec, S1Inst.tagCnt, S1Inst.tagPay, S1Inst.tagSel, basicLib,
        List.length_cons, List.length_nil]; omega
    omega
  have hHdrLe : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hHdr : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1HdrSize →
      wm' dvTblPtr = basePtr → wm' (basePtr + off) = val →
      (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some val :=
    fun _ _ _ ho ht hv => hLoadTbl_eval (lt_of_lt_of_le ho (by decide : s1HdrSize ≤ 200) |>.trans_le
      h200) (by omega) (by omega) ht hv
  have hBaseDisj : ∀ off, off < s1HdrSize → basePtr + off < opsPtr :=
    fun _ _ => by omega
  have hLocDisj : ∀ off, off < s1LocSize → locPtr + off < opsPtr :=
    fun _ _ => by omega
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_ol, hv1_hp, hv1_0, hv1_1, hv1_2, hv1_3, hv1_4,
      hv1_5, hv1_6, hv1_p0, hv1_p1, hfr1⟩ :=
    evalMemStmt_hPushOp1 hw hOps200 (by omega) (by omega) (by omega) (om := om) (rem := rem)
      hwm hOP hOL hHp (cE := eC 1) (tE := eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eC 1))
      (o0E := eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSOff))) (eC 1)) (s0E := eC 0)
      (by decide) (by decide) (by decide) (by decide) trivial
      ⟨⟨(dv200 h200), trivial⟩, trivial⟩ ⟨⟨(dv200 h200), trivial⟩, trivial⟩
      trivial
      (fun _ _ => ⟨trivial, emit_eC h1_w⟩)
      (fun wm' h' => by
        have ht' := (h' dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)).trans
          hTbl
        obtain ⟨hlL, heL⟩ := hHdr wm' s1OffLibOff libOff (by decide) ht'
          ((h' _ (by omega) (by dsimp only [dvTmp7]; omega) (Or.inl (by
            have := hBaseDisj s1OffLibOff (by decide); omega))).trans hS1.hdr_libOff)
        exact ⟨⟨hlL, trivial⟩, evalHExpr_add heL (emit_eC h1_w) hLib1_w⟩)
      (fun wm' h' => by
        have hsc' := (h' dvScore0 (by decide) (by decide)
          (Or.inl (by dsimp only [dvScore0]; omega)) (by dsimp only [dvScore0]; omega)).trans
          hLoc.loc_ptr
        have hsL : locPtr + s1LocSOff < opsPtr := hLocDisj s1LocSOff (by decide)
        obtain ⟨hlS, heS⟩ := hLoadLoc_eval (off := s1LocSOff) (dvLt h200)
          (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by omega) hsc'
          ((h' _ (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega))
            (by omega)).trans hLoc.sOff_eq)
        exact ⟨⟨hlS, trivial⟩, evalHExpr_add heS (emit_eC h1_w) hSOff1_w⟩)
      (fun _ _ => ⟨trivial, emit_eC (Nat.two_pow_pos w)⟩) h1_w hLib1_w
      (by dsimp only [hExprCost, s1EmitSelZeroCost] at hrem ⊢; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hfr1_base : ∀ x, 32 ≤ x → (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 2 ≤ x) → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      wm1 x = wm x := fun x hx hdo hdh hnot => hfr1 x hx hnot hdo hdh
  have hm1_op : wm1 dvS1OpsPtr = opsPtr :=
    (hfr1_base dvS1OpsPtr (by decide) (by dsimp only [dvS1OpsPtr]; omega)
      (by dsimp only [dvS1OpsPtr]; omega) (by decide)).trans hOP
  have hm1_tbl : wm1 dvTblPtr = basePtr :=
    (hfr1_base dvTblPtr (by decide) (by dsimp only [dvTblPtr]; omega)
      (by dsimp only [dvTblPtr]; omega) (by decide)).trans hTbl
  have hm1_loc : S1LocMemOK I locPtr wm1 :=
    s1LocMemOK_of_frame hLoc
      (hfr1_base dvScore0 (by decide) (by dsimp only [dvScore0]; omega)
        (by dsimp only [dvScore0]; omega) (by decide))
      fun x hx1 hx2 => hfr1_base x (by omega) (Or.inl (by omega)) (Or.inl (by omega))
        (not_mem_of_200 (by decide) (by omega))
  obtain ⟨wm2, rem2, hev2, hrem2, hv2_ol, hv2_hp, hv2_0, hv2_1, hv2_2, hv2_3, hv2_4,
      hv2_5, hv2_6, hv2_p0, hv2_p1, hfr2⟩ :=
    evalMemStmt_hPushOp1 hw hOps200 (by omega) (by omega) hOpsHalf (om := om) (rem := rem1)
      hwm1_lt hm1_op hv1_ol hv1_hp (cE := eLoad (eAdd (eV dvScore0) (eC s1LocPayMax)))
      (tE := eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff)))
      (o0E := eLoad (eAdd (eV dvScore0) (eC s1LocZOff)))
      (s0E := eUlt (eC 0) (eLoad (eAdd (eV dvScore0) (eC s1LocPayMax))))
      (by decide) (by decide) (by decide) (by decide) ⟨(dv200 h200), trivial⟩
      ⟨(dv200 h200), trivial⟩ ⟨(dv200 h200), trivial⟩
      ⟨trivial, ⟨(dv200 h200), trivial⟩⟩
      (fun wm' h' => hLoadLoc_eval (off := s1LocPayMax) (dvLt h200)
        (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by omega)
        ((h' dvScore0 (by decide) (by decide)).trans hm1_loc.loc_ptr)
        ((h' _ (by omega) (by dsimp only [dvTmp7]; omega)).trans hm1_loc.payMax_eq))
      (fun wm' h' => hHdr wm' s1OffLibOff libOff (by decide)
        ((h' dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)).trans hm1_tbl)
        ((h' _ (by omega) (by dsimp only [dvTmp7]; omega) (Or.inl (by
            have := hBaseDisj s1OffLibOff (by decide); omega))).trans
          ((hfr1_base _ (by omega) (Or.inl (by have := hBaseDisj s1OffLibOff (by decide); omega))
            (Or.inl (by have := hBaseDisj s1OffLibOff (by decide); omega))
            (not_mem_of_200 (by decide) (by omega))).trans hS1.hdr_libOff)))
      (fun wm' h' => hLoadLoc_eval (off := s1LocZOff) (dvLt h200)
        (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by omega)
        ((h' dvScore0 (by decide) (by decide) (Or.inl (by dsimp only [dvScore0]; omega))
          (by dsimp only [dvScore0]; omega)).trans hm1_loc.loc_ptr)
        ((h' _ (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inl (by have := hLocDisj s1LocZOff (by decide); omega))
          (by have := hLocDisj s1LocZOff (by decide); omega)).trans hm1_loc.zOff_eq))
      (fun wm' h' => by
        have hpL : locPtr + s1LocPayMax < opsPtr := hLocDisj s1LocPayMax (by decide)
        obtain ⟨hlP, heP⟩ := hLoadLoc_eval (off := s1LocPayMax) (dvLt h200)
          (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by omega)
          ((h' dvScore0 (by decide) (by decide) (Or.inl (by dsimp only [dvScore0]; omega))
            (by dsimp only [dvScore0]; omega)).trans hm1_loc.loc_ptr)
          ((h' _ (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega))
            (by omega)).trans hm1_loc.payMax_eq)
        exact ⟨⟨trivial, hlP⟩, show _ = some (if I.payMax = 0 then 0 else 1) from
          (hExpr_ult_eq (emit_eC (Nat.two_pow_pos w)) heP).trans (by
            congr 1; by_cases h0 : I.payMax = 0 <;> simp [h0, Nat.pos_iff_ne_zero])⟩)
      hPM_w (by omega)
      (by dsimp only [hExprCost, s1EmitSelZeroCost] at hrem hrem1 ⊢; omega)
  have hkeep_op0 : ∀ x, opsPtr + 7 * opsLen ≤ x → x < opsPtr + 7 * opsLen + 7 →
      wm2 x = wm1 x := fun x h1 h2 =>
    hfr2 x (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))
  have hkeep_a0 : ∀ x, hp0 ≤ x → x < hp0 + 2 → wm2 x = wm1 x := fun x h1 h2 =>
    hfr2 x (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inr (by omega))
      (Or.inl (by omega))
  have hop0 : SymOpMem wm2 (opsPtr + 7 * opsLen) ((I.selFinal.shiftTag libOff).toSymOp)
      hp0 (hp0 + 2) := by
    dsimp only [FCon.toSymOp, FCon.shiftTag, S1Inst.selFinal, bitCon, SymOpMem]
    refine ⟨rfl, (hkeep_op0 _ (by omega) (by omega)).trans hv1_0,
      (hkeep_op0 _ (by omega) (by omega)).trans hv1_1,
      (hkeep_op0 _ (by omega) (by omega)).trans hv1_2,
      by rw [(hkeep_op0 _ (by omega) (by omega)).trans hv1_3]; simp [add_comm],
      (hkeep_op0 _ (by omega) (by omega)).trans hv1_4,
      by rw [(hkeep_op0 _ (by omega) (by omega)).trans hv1_5]; simp,
      by rw [(hkeep_op0 _ (by omega) (by omega)).trans hv1_6],
      by rw [(hkeep_op0 _ (by omega) (by omega)).trans hv1_6]; simp, fun j => ?_⟩
    have hj0 : j.val = 0 := by have := j.isLt; simp at this; omega
    rw [(hkeep_op0 _ (by omega) (by omega)).trans hv1_6]
    simp only [hj0, mul_zero, add_zero]
    exact ⟨(hkeep_a0 hp0 (by omega) (by omega)).trans hv1_p0,
      (hkeep_a0 (hp0 + 1) (by omega) (by omega)).trans hv1_p1⟩
  have hop1 : SymOpMem wm2 (opsPtr + 7 * opsLen + 7 * 1)
      ((I.zeroCon.shiftTag libOff).toSymOp) (hp0 + 2) (hp0 + 4) := by
    dsimp only [FCon.toSymOp, FCon.shiftTag, S1Inst.zeroCon, zeroRangeCon, SymOpMem]
    rw [show opsPtr + 7 * opsLen + 7 * 1 = opsPtr + 7 * (opsLen + 1) by omega]
    refine ⟨rfl, hv2_0, hv2_1, hv2_2, by rw [hv2_3]; omega, hv2_4,
      by simp [hv2_5], by omega, by simp [hv2_6], fun j => ?_⟩
    have hj0 : j.val = 0 := by have := j.isLt; simp at this; omega
    rw [hv2_6]
    simp only [hj0, mul_zero, add_zero, List.getElem_ofFn]
    exact ⟨hv2_p0, hv2_p1⟩
  have hops_all : SymOpsMem wm2 (opsPtr + 7 * opsLen) hp0 (hp0 + 4) ops := by
    have hop0' : SymOpsMem wm2 (opsPtr + 7 * opsLen) hp0 (hp0 + 2)
        [((I.selFinal.shiftTag libOff).toSymOp)] := fun k => by
      have hk0 : k.val = 0 := Nat.lt_one_iff.mp k.isLt
      simpa [hk0] using hop0
    have := symOpsMem_snoc hop0' (by simpa using hop1) (by omega) (by omega)
    simpa [ops] using this
  refine ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm hev1 hev2,
    sub_le_of_le (sub_le_chain hrem1 hrem2) (selZero_cost_le w), hv2_ol, hv2_hp,
    hops_all, fun x hx hnot hdo hdh => ?_⟩
  exact (hfr2 x hx hnot (by omega) (by omega)).trans (hfr1 x hx hnot (by omega) (by omega))

lemma evalMemStmt_hS1EmitPayFinals {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr locPtr opsPtr opsLen hp0 maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocOps : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ opsPtr)
    (hOpsDisj : opsPtr + 7 * (opsLen + Fintype.card N.E) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 2 * Fintype.card N.E < 2 ^ w)
    (hOpsHalf : opsLen + Fintype.card N.E < 2 ^ (w - 1))
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (_hDepPos : 1 ≤ detDepth E.T a)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc) (v : N.V)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    (hLoc : S1LocMemOK
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := v, Wc := S1Inst.cntWidth E.P (detDepth E.T a) } locPtr wm)
    {rem : ℕ} (hrem : s1EmitPayFinalsCost (Fintype.card N.E) w ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := v, Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let ops := I.payFinals.map fun C => (C.shiftTag libOff).toSymOp
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1EmitPayFinals wm om rem = some (wm', om, rem') ∧
      rem - s1EmitPayFinalsCost (Fintype.card N.E) w ≤ rem' ∧
      wm' dvS1OpsLen = opsLen + Fintype.card N.E ∧
      wm' dvHeap = hp0 + 2 * Fintype.card N.E ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (hp0 + 2 * Fintype.card N.E) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 * Fintype.card N.E ≤ x) →
        (x < hp0 ∨ hp0 + 2 * Fintype.card N.E ≤ x) → wm' x = wm x) := by
  intro I ops
  let nE := Fintype.card N.E
  let ord := (Finset.univ : Finset N.E).toList
  have hBody := s1BodyMemOK_of hS1
  have hlOrd : ord.length = nE := (s1StaticBody_lengths_and_ptrs S E basePtr).1
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hnE_w : nE < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hLocW : locPtr + s1LocSize < 2 ^ w := by omega
  have h200L : 200 ≤ locPtr := by omega
  have hCap : I.total + 64 < 2 ^ (w - 1) :=
    (s1Inst_total_le_cap S E a haLe valS valSep hAdm v hwc).trans_lt hEO.tot_half
  have hLib1_w : libOff + 1 < 2 ^ w := by
    have := hEO.libOff_lt; have h0 : 3 ≤ S1Inst.tagRec E.P := by
      dsimp only [S1Inst.tagRec, S1Inst.tagCnt, S1Inst.tagPay, S1Inst.tagSel, basicLib,
        List.length_cons, List.length_nil]; omega
    omega
  have hHdrLe : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hHdr : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1HdrSize →
      wm' dvTblPtr = basePtr → wm' (basePtr + off) = val →
      (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some val :=
    fun _ _ _ ho ht hv => hLoadTbl_eval (lt_of_lt_of_le ho (by decide : s1HdrSize ≤ 200) |>.trans_le
      h200) (by omega) (by omega) ht hv
  have hBaseDisj : ∀ off, off < s1HdrSize → basePtr + off < opsPtr :=
    fun _ _ => by omega
  have hLocDisj : ∀ off, off < s1LocSize → locPtr + off < opsPtr :=
    fun _ _ => by omega
  let keptPF : List ℕ := [dvI, dvIBnd, dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap]
  let prefOps : ℕ → List SymOp := fun k =>
    (ord.take k).map fun e => ((bitCon ((I.payGrid e false).gOff + 1) true).shiftTag libOff).toSymOp
  let InvPF : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ nE ∧ wm' dvIBnd = nE ∧ wm' dvI = nE - n ∧
    wm' dvS1OpsLen = opsLen + (nE - n) ∧ wm' dvHeap = hp0 + 2 * (nE - n) ∧
    SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (hp0 + 2 * (nE - n)) (prefOps (nE - n)) ∧
    (∀ x, 32 ≤ x → x ∉ keptPF →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 * nE ≤ x) →
      (x < hp0 ∨ hp0 + 2 * nE ≤ x) → wm' x = wm x)
  have hInvPF_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvPF n w1 → InvPF n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, hol, hhp, hops_m, hoth⟩
    refine ⟨hn, (heq dvIBnd (by decide)).symm.trans hb, (heq dvI (by decide)).symm.trans hi,
      (heq dvS1OpsLen (by decide)).symm.trans hol, (heq dvHeap (by decide)).symm.trans hhp,
      symOpsMem_frame hops_m (fun x _ _ => (heq x (by omega)).symm)
        (fun x _ _ => (heq x (by omega)).symm),
      fun x hx hnot hdo hdh => (heq x hx).symm.trans (hoth x hx hnot hdo hdh)⟩
  have hInvPF_init : ∀ w1, (∀ x, 32 ≤ x → w1 x =
      Function.update (Function.update wm dvI 0) dvIBnd nE x) → InvPF (nE - 0) w1 := by
    intro w1 h1
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, fun x hx hnot _ _ => ?_⟩
    · rw [h1 dvIBnd (by decide), Function.update_self]
    · rw [h1 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [h1 dvS1OpsLen (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hOL]; simp
    · rw [h1 dvHeap (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hHp]; simp
    · simpa [prefOps] using symOpsMem_nil w1 (opsPtr + 7 * opsLen) hp0 (hp0 + 0)
    · have hnb : x ≠ dvIBnd := fun h => hnot (by simp [keptPF, h])
      have hni : x ≠ dvI := fun h => hnot (by simp [keptPF, h])
      rw [h1 x hx, Function.update_of_ne hnb, Function.update_of_ne hni]
  have hInvPF_lo : ∀ n w', InvPF n w' → w' dvIBnd = nE ∧ w' dvI = nE - n ∧
      (0 < n → w' dvI < nE) := fun n w' ⟨hn, hb, hi, _, _, _, _⟩ => ⟨hb, hi, fun h0 => by omega⟩
  have hStepPF : ∀ n wm' om' rem', 0 < n → InvPF n wm' → (∀ x, wm' x < 2 ^ w) →
      pushOpHdrCost w + 200 * w + 2000 ≤ rem' →
      ∃ wmB omB remB,
        evalMemStmt w R A u Dc
          (mSeqList
            [ hAssign dvTmp1 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayFinPtr)))
                (eV dvI))),
              hPushOp1 (eC 1) (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eC 1))
                (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocPOff)))
                  (eAdd (eMul (eC 2) (eMul (eV dvTmp1)
                    (eLoad (eAdd (eV dvScore0) (eC s1LocPaySize))))) (eC 1)))
                (eC 0) ])
          wm' om' rem' = some (wmB, omB, remB) ∧
        rem' - (pushOpHdrCost w + 200 * w + 2000) ≤ remB ∧ wmB dvI = wm' dvI ∧ wmB dvIBnd = wm'
          dvIBnd ∧
        InvPF (n - 1) (Function.update wmB dvI (wm' dvI + 1)) := by
    intro n wm' om' rem' hn ⟨hn_le, hb', hi', hol', hhp', hops', hoth'⟩ hwm' hrem'
    let k := nE - n
    have hk_lt : k < nE := by omega
    have hkept_out : ∀ x, 32 ≤ x → x ∉ keptPF → (x < opsPtr + 7 * opsLen ∨
        opsPtr + 7 * opsLen + 7 * nE ≤ x) → (x < hp0 ∨ hp0 + 2 * nE ≤ x) → wm' x = wm x :=
      hoth'
    have hm'_tbl : wm' dvTblPtr = basePtr :=
      (hkept_out dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)
        (by dsimp only [dvTblPtr]; omega)).trans hTbl
    have hm'_op : wm' dvS1OpsPtr = opsPtr :=
      (hkept_out dvS1OpsPtr (by decide) (by decide) (by dsimp only [dvS1OpsPtr]; omega)
        (by dsimp only [dvS1OpsPtr]; omega)).trans hOP
    have hm'_loc : S1LocMemOK I locPtr wm' :=
      s1LocMemOK_of_frame hLoc
        (hkept_out dvScore0 (by decide) (by decide) (by dsimp only [dvScore0]; omega)
          (by dsimp only [dvScore0]; omega))
        fun x hx1 hx2 => hkept_out x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inl (by omega)) (Or.inl (by omega))
    let pfP := wm (basePtr + s1OffPayFinPtr)
    have hpfP_eq : wm' (basePtr + s1OffPayFinPtr) = pfP :=
      hkept_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by have := hBaseDisj s1OffPayFinPtr (by decide); omega))
        (Or.inl (by have := hBaseDisj s1OffPayFinPtr (by decide); omega))
    obtain ⟨hl_pfP, he_pfP⟩ := hHdr wm' s1OffPayFinPtr pfP (by decide) hm'_tbl hpfP_eq
    have hpf_ge : 200 ≤ pfP := by have := hBody.payFin_ge; omega
    have hpf_le : pfP + k < 2 ^ w := by have := hBody.payFin_le; omega
    let ek := ord[k]'(by rw [hlOrd]; exact hk_lt)
    let ekIdx := (eIdx N ek : ℕ)
    have hek_lt : ekIdx < nE := (eIdx N ek).isLt
    have hpf_ops : pfP + k < opsPtr := by have := hBody.payFin_le; omega
    have hm'_ek : wm' (pfP + k) = ekIdx :=
      (hkept_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))).trans (hBody.payFin_val ⟨k, hk_lt⟩)
    have heA1 : evalHExpr w R A Dc wm'
        (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayFinPtr))) (eV dvI)) = some (pfP + k) := by
      exact evalHExpr_add he_pfP (emit_eV hi') hpf_le
    obtain ⟨wmB1, remB1, hevB1, hremB1, hvB1, hfrB1⟩ :=
      evalMemStmt_hAssign (dst := dvTmp1) (e := eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC
        s1OffPayFinPtr))) (eV dvI))) (om := om') (rem := rem') (by omega) (by decide) ⟨⟨(dv200
        h200), trivial⟩,
        (dv200 h200)⟩ hwm' ⟨⟨hl_pfP, trivial⟩, pfP + k, heA1, by omega⟩
        ((evalHExpr_load heA1).trans (by rw [hm'_ek]))
        (show hExprCost w _ + 24 ≤ rem' by dsimp only [hExprCost]; omega)
    have hwmB1_lt := (evalMemStmt_props w R A u Dc (by omega) rem' _ wm' om' wmB1 om' remB1 hevB1
      hwm').2
    have hmB1_out : ∀ x, 32 ≤ x → x ≠ dvTmp1 → wmB1 x = wm' x := hfrB1
    have hPay_le : I.paySize ≤ I.total := by
      have : 1 ≤ nE := Nat.lt_of_le_of_lt (Nat.zero_le k) hk_lt
      have : I.paySize ≤ 2 * nE * I.paySize := Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.nE, nE] at this ⊢; omega
    have hPaySz_half : I.paySize < 2 ^ (w - 1) := by omega
    have hePay_w : ekIdx * I.paySize < 2 ^ w := by
      have h1 : ekIdx * I.paySize ≤ nE * I.paySize := Nat.mul_le_mul_right _ (le_of_lt hek_lt)
      have h2 : nE * I.paySize ≤ I.total := by
        dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.nE, nE]
        rw [Nat.mul_assoc]; omega
      exact hHalf_w _ (by omega)
    have hePay_half : ekIdx * I.paySize < 2 ^ (w - 1) := by
      have h1 : ekIdx * I.paySize ≤ nE * I.paySize := Nat.mul_le_mul_right _ (le_of_lt hek_lt)
      have h2 : nE * I.paySize ≤ I.total := by
        dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.nE, nE]
        rw [Nat.mul_assoc]; omega
      omega
    have h2ePay_w : 2 * (ekIdx * I.paySize) < 2 ^ w := by
      have h1 : 2 * (ekIdx * I.paySize) ≤ 2 * nE * I.paySize := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 * nE * I.paySize ≤ I.total := by
        dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.nE, nE]; omega
      exact hHalf_w _ (by omega)
    have hgOff_w : (I.payGrid ek false).gOff + 1 < 2 ^ w := by
      have h1 : 2 * ekIdx + 1 ≤ 2 * nE := by omega
      have h2 : (2 * ekIdx + 1) * I.paySize ≤ 2 * nE * I.paySize :=
        Nat.mul_le_mul_right _ h1
      have h3 : I.pOff + 2 * nE * I.paySize ≤ I.total := by
        dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.nE, nE]; omega
      have h4 : 1 ≤ I.paySize := by
        dsimp only [S1Inst.paySize, S1Inst.Spay]
        have : 1 ≤ (I.depth + 1) * (I.payMax + I.P.W.Sm + 1) := Nat.mul_pos (by omega) (by omega)
        exact Nat.mul_pos (by omega) (by omega)
      dsimp only [S1Inst.payGrid, Bool.toNat_false, add_zero]
      rw [Nat.add_one_mul] at h2
      have h5 : I.pOff + (2 * ekIdx * I.paySize + 1) < 2 ^ (w - 1) := by omega
      exact hHalf_w _ (by dsimp only [ekIdx] at h5; rw [add_zero]; omega)
    obtain ⟨wmB2, remB2, hevB2, hremB2, hvB2_ol, hvB2_hp, hvB2_0, hvB2_1, hvB2_2, hvB2_3,
        hvB2_4, hvB2_5, hvB2_6, hvB2_p0, hvB2_p1, hfrB2⟩ :=
      evalMemStmt_hPushOp1 hw hOps200 (by omega) (by omega) (by omega) (om := om') (rem := remB1)
        hwmB1_lt (cE := eC 1) (tE := eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eC 1))
        (o0E := eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocPOff))) (eAdd (eMul (eC 2) (eMul (eV
          dvTmp1) (eLoad (eAdd (eV dvScore0) (eC s1LocPaySize))))) (eC 1))) (s0E := eC 0)
        ((hmB1_out dvS1OpsPtr (by decide) (by decide)).trans hm'_op)
        ((hmB1_out dvS1OpsLen (by decide) (by decide)).trans hol')
        ((hmB1_out dvHeap (by decide) (by decide)).trans hhp')
        (by decide) (by decide) (by decide) (by decide) trivial
        ⟨⟨(dv200 h200), trivial⟩, trivial⟩
        ⟨⟨(dv200 h200), trivial⟩, ⟨⟨trivial, ⟨(dv200 h200),
          ⟨(dv200 h200), trivial⟩⟩⟩, trivial⟩⟩ trivial
        (fun _ _ => ⟨trivial, by simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h1_w]⟩)
        (fun wm'' h'' => by
          have ht'' :=
            (h'' dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)).trans
            ((hmB1_out dvTblPtr (by decide) (by decide)).trans hm'_tbl)
          have hlib_ops : basePtr + s1OffLibOff < opsPtr := hBaseDisj s1OffLibOff (by decide)
          obtain ⟨hlL, heL⟩ := hHdr wm'' s1OffLibOff libOff (by decide) ht''
            ((h'' _ (by omega) (by dsimp only [dvTmp7]; omega) (Or.inl (by omega))).trans
              ((hmB1_out _ (by omega) (by dsimp only [dvTmp1]; omega)).trans
                ((hkept_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
                  (Or.inl (by omega)) (Or.inl (by omega))).trans hS1.hdr_libOff)))
          exact ⟨⟨hlL, trivial⟩, evalHExpr_add heL (emit_eC h1_w) hLib1_w⟩)
        (fun wm'' h'' => by
          have hsc'' := (h'' dvScore0 (by decide) (by decide)
            (Or.inl (by dsimp only [dvScore0]; omega)) (by dsimp only [dvScore0]; omega)).trans
            ((hmB1_out dvScore0 (by decide) (by decide)).trans hm'_loc.loc_ptr)
          have hloc'' : S1LocMemOK I locPtr wm'' :=
            s1LocMemOK_of_frame hm'_loc (hsc''.trans hm'_loc.loc_ptr.symm) fun x hx1 hx2 =>
              (h'' x (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega))
                (by omega)).trans (hmB1_out x (by omega) (by dsimp only [dvTmp1]; omega))
          obtain ⟨hlPO, hePO⟩ := hLoadLoc_eval (off := s1LocPOff) (dvLt h200) (addOffLt (s
            := s1LocSize) (by omega))
            (by omega) hsc''
            hloc''.pOff_eq
          obtain ⟨hlPS, hePS⟩ := hLoadLoc_eval (off := s1LocPaySize) (dvLt h200) (addOffLt (s
            := s1LocSize) (by omega))
            (by omega) hsc''
            hloc''.paySize_eq
          have ht1'' : wm'' dvTmp1 = ekIdx :=
            (h'' dvTmp1 (by decide) (by decide) (by dsimp only [dvTmp1]; omega)
              (by dsimp only [dvTmp1]; omega)).trans hvB1
          refine ⟨⟨hlPO, ⟨⟨trivial, ⟨trivial, hlPS⟩⟩, trivial⟩⟩, ?_⟩
          have hg_rw : I.pOff + (2 * (ekIdx * I.paySize) + 1) = (I.payGrid ek false).gOff + 1 := by
            dsimp only [S1Inst.payGrid, Bool.toNat_false, add_zero, ekIdx]; ring
          exact (evalHExpr_add hePO (evalHExpr_add (evalHExpr_mul (emit_eC h2_w)
          (evalHExpr_mul (emit_eV ht1'') hePS hePay_w hPaySz_half) h2ePay_w hePay_half)
          (emit_eC h1_w) (by omega)) (by omega)).trans (congrArg some hg_rw))
        (fun _ _ => ⟨trivial, emit_eC (Nat.two_pow_pos w)⟩) h1_w hLib1_w
        (by dsimp only [hExprCost] at hrem' hremB1 ⊢; omega)
    have hevAll := hMemStmt_seq_eq (by omega) hwm' hevB1 hevB2
    have hfrB_pre : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * (opsLen + k) ∨ opsPtr + 7 * (opsLen + k) + 7 ≤ x) →
        (x < hp0 + 2 * k ∨ hp0 + 2 * k + 2 ≤ x) → wmB2 x = wm' x := fun x hx hnot hdo hdh =>
      (hfrB2 x hx (fun h => hnot (by simp [h])) hdo hdh).trans
        (hmB1_out x hx (fun h => hnot (by simp [h])))
    have hops_pre : SymOpsMem wmB2 (opsPtr + 7 * opsLen) hp0 (hp0 + 2 * k) (prefOps k) :=
      symOpsMem_frame hops'
        (fun x hx1 hx2 => by
          rw [List.length_map, List.length_take, hlOrd, min_eq_left (by omega)] at hx2
          exact hfrB_pre x (by omega) (not_mem_of_200 (by decide) (by omega))
            (Or.inl (by omega)) (Or.inl (by omega)))
        (fun x hx1 hx2 => hfrB_pre x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inr (by omega)) (Or.inl (by omega)))
    have hop_new : SymOpMem wmB2 (opsPtr + 7 * opsLen + 7 * (prefOps k).length)
        ((bitCon ((I.payGrid ek false).gOff + 1) true).shiftTag libOff).toSymOp
        (hp0 + 2 * k) (hp0 + 2 * (k + 1)) := by
      have hlen : (prefOps k).length = k := by
        dsimp only [prefOps]; rw [List.length_map, List.length_take, hlOrd]; omega
      rw [hlen, show opsPtr + 7 * opsLen + 7 * k = opsPtr + 7 * (opsLen + k) by omega,
        show hp0 + 2 * (k + 1) = hp0 + 2 * k + 2 by omega]
      dsimp only [FCon.toSymOp, FCon.shiftTag, bitCon, SymOpMem]
      refine ⟨rfl, hvB2_0, hvB2_1, hvB2_2, by rw [hvB2_3]; simp [add_comm], hvB2_4,
        hvB2_5, by rw [hvB2_6],
        by rw [hvB2_6]; simp only [List.length_ofFn]; dsimp only [k]; omega, fun j => ?_⟩
      have hj0 : j.val = 0 := by have := j.isLt; simp at this; omega
      rw [hvB2_6]; simp only [hj0, mul_zero, add_zero]; exact ⟨hvB2_p0, hvB2_p1⟩
    have hpref_succ : prefOps (k + 1) =
        prefOps k ++ [((bitCon ((I.payGrid ek false).gOff + 1) true).shiftTag libOff).toSymOp] := by
      dsimp only [prefOps]
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hlOrd]; exact hk_lt),
        Option.toList_some, List.map_append]; rfl
    have hops_succ : SymOpsMem wmB2 (opsPtr + 7 * opsLen) hp0 (hp0 + 2 * (k + 1))
        (prefOps (k + 1)) := by
      rw [hpref_succ]
      exact symOpsMem_snoc hops_pre hop_new (by omega) (by omega)
    dsimp only [hExprCost] at hremB1 hremB2
    refine ⟨wmB2, om', remB2, hevAll, by omega,
      (hfrB2 dvI (by decide) (by decide) (by dsimp only [dvI]; omega)
        (by dsimp only [dvI]; omega)).trans (hmB1_out dvI (by decide) (by decide)),
      (hfrB2 dvIBnd (by decide) (by decide) (by dsimp only [dvIBnd]; omega)
        (by dsimp only [dvIBnd]; omega)).trans (hmB1_out dvIBnd (by decide)
        (by decide)),
      ⟨by omega, ?_, ?_, ?_, ?_, ?_, fun x hx hnot hdo hdh => ?_⟩⟩
    · rw [Function.update_of_ne (by decide)]
      exact (hfrB2 dvIBnd (by decide) (by decide) (by dsimp only [dvIBnd]; omega)
        (by dsimp only [dvIBnd]; omega)).trans
        ((hmB1_out dvIBnd (by decide) (by decide)).trans hb')
    · rw [Function.update_self, hi']; omega
    · rw [Function.update_of_ne (by decide), hvB2_ol]; omega
    · rw [Function.update_of_ne (by decide), hvB2_hp]; omega
    · rw [show nE - (n - 1) = k + 1 by omega]
      exact symOpsMem_frame hops_succ
        (fun x _ _ => Function.update_of_ne (by dsimp only [dvI]; omega) _ _)
        (fun x _ _ => Function.update_of_ne (by dsimp only [dvI]; omega) _ _)
    · rw [Function.update_of_ne (fun h => hnot (by simp [keptPF, h]))]
      exact (hfrB_pre x hx (fun h => hnot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h <;> simp [keptPF, h]))
        (by omega) (by omega)).trans (hkept_out x hx hnot hdo hdh)
  have hloPF : evalHExpr w R A Dc wm (eC 0) = some 0 := by simp [evalHExpr, ramWordMask]
  have hhiPF : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvI → wm' x = wm x) →
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayFinLen))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayFinLen))) = some nE :=
    fun wm' h' => hHdr wm' s1OffPayFinLen nE (by decide)
      ((h' dvTblPtr (by decide) (by decide)).trans hTbl)
      ((h' _ (by omega) (by dsimp only [dvI]; omega)).trans hBody.payFinLen)
  obtain ⟨wm', om', rem', hev', hrem', hIF'⟩ :=
    evalMemStmt_hForRange_run (by omega) dvI dvIBnd (dv200 h200) (dv200 h200)
      (by decide) (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffPayFinLen))) _
      (pushOpHdrCost w + 200 * w + 2000) (by decide) (by decide) trivial ⟨(dv200 h200), trivial⟩
      wm om rem 0 nE hwm trivial hloPF hhiPF (Nat.zero_le _) (by omega) InvPF hInvPF_fr
      hInvPF_init hInvPF_lo hStepPF (by
        have hm := Nat.mul_le_mul_left nE
          (show pushOpHdrCost w + 200 * w + 2000 + 174 ≤ pushOpHdrCost w + 200 * w + 2400 by omega)
        rw [Nat.sub_zero]; dsimp only [nE] at hm ⊢
        dsimp only [hExprCost, s1EmitPayFinalsCost] at hrem ⊢; omega)
  have hom' : om' = om :=
    evalMemStmt_hForRange_om_eq (by omega)
      (by simp [MemStmt.NoStoreOut, mSeqList, hAssign_noStoreOut, hPushOp1_noStoreOut]) hev'
  rw [hom'] at hev'
  rcases hIF' with ⟨_, _, _, hol', hhp', hops', hoth'⟩
  rw [Nat.sub_zero] at hol' hhp' hops'
  have hops_eq : prefOps nE = ops := by
    dsimp only [prefOps, ops, S1Inst.payFinals, ord]
    rw [← hlOrd, List.take_length, List.map_map]; rfl
  rw [hops_eq] at hops'
  have hmul : nE * (pushOpHdrCost w + 200 * w + 2000 + 174) ≤
      nE * (pushOpHdrCost w + 200 * w + 2400) := Nat.mul_le_mul_left nE (by omega)
  rw [Nat.sub_zero] at hrem'
  dsimp only [nE] at hmul hrem'
  dsimp only [hExprCost] at hrem'; dsimp only [s1EmitPayFinalsCost] at hrem ⊢
  exact ⟨wm', rem', hev', by omega, hol', hhp', hops', hoth'⟩

private lemma segOff_le_segTotal {α : Type*} [DecidableEq α] (w : α → ℕ) (ls : List α) (x : α) :
    segOff w ls x ≤ segTotal w ls := by
  induction ls with
  | nil => simp [segOff, segTotal]
  | cons y ys ih =>
    simp only [segOff, segTotal, List.map_cons, List.sum_cons] at ih ⊢; split_ifs <;> omega

private lemma agreeCons_push_cost_le (w p : ℕ) :
    p + 550 + hExprCost w (eV dvS1ValS) +
      hExprCost w (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eC 2)) +
      hExprCost w (eV dvTmp3) + hExprCost w (eUlt (eC 0) (eV dvS1ValS)) +
      hExprCost w (eLoad (eAdd (eV dvScore0) (eC s1LocRefOff))) +
      hExprCost w (eUlt (eC 0) (eV dvS1ValS)) ≤ p + 1200 := by
  dsimp only [hExprCost]; omega

private lemma agreeCons_step_cost_le (w p : ℕ) :
    (((hExprCost w (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocAgrPtr)))
          (eMul (eC 2) (eV dvI)))) + 24) +
      (hExprCost w (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocAgrPtr)))
          (eAdd (eMul (eC 2) (eV dvI)) (eC 1)))) + 24)) + 300) +
      (p + 1200) ≤ p + 200 * w + 3000 := by
  dsimp only [hExprCost]; omega

private lemma agreeCons_rem3_ok {r r1 r2 r3 c1 c2 c3 c4 t : ℕ}
    (hc : ((c1 + c2) + c3) + c4 ≤ t) (ht : t ≤ r) (h1 : r - c1 ≤ r1) (h2 : r1 - c2 ≤ r2)
    (h3 : r2 - c3 ≤ r3) : c4 ≤ r3 := by omega

private lemma agreeCons_step_push {w R A u : ℕ} {Dc wmB3 om' : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w) {libOff basePtr locPtr opsPtr curLen curHp valS endOff refOff : ℕ}
    (hOps200 : 200 ≤ opsPtr) (hBase200 : 200 ≤ basePtr) (hLoc200 : 200 ≤ locPtr)
    (hLibOps : basePtr + s1OffLibOff < opsPtr) (hRefOps : locPtr + s1LocRefOff < opsPtr)
    (hLocOps : locPtr + s1LocSize ≤ opsPtr) (hOpsDisj : opsPtr + 7 * (curLen + 1) ≤ curHp)
    (hHpW : curHp + 4 < 2 ^ w) (hOpsHalf : curLen + 1 < 2 ^ (w - 1))
    (hValS_w : valS < 2 ^ w) (hLib2_w : libOff + 2 < 2 ^ w)
    (hwmB3_lt : ∀ x, wmB3 x < 2 ^ w) (hTbl : wmB3 dvTblPtr = basePtr)
    (hLib : wmB3 (basePtr + s1OffLibOff) = libOff) (hVS : wmB3 dvS1ValS = valS)
    (hOP : wmB3 dvS1OpsPtr = opsPtr) (hOL : wmB3 dvS1OpsLen = curLen) (hHp : wmB3 dvHeap = curHp)
    (hSc : wmB3 dvScore0 = locPtr) (hT3 : wmB3 dvTmp3 = endOff)
    (hRef : wmB3 (locPtr + s1LocRefOff) = refOff)
    {remB3 : ℕ} (hremB3 : pushOpHdrCost w + 1200 ≤ remB3) :
    ∃ (wmB4 : ℕ → ℕ) (remB4 : ℕ),
      evalMemStmt w R A u Dc
        (hPushOp2 (eV dvS1ValS) (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eC 2))
          (eV dvTmp3) (eUlt (eC 0) (eV dvS1ValS))
          (eLoad (eAdd (eV dvScore0) (eC s1LocRefOff))) (eUlt (eC 0) (eV dvS1ValS)))
        wmB3 om' remB3 = some (wmB4, om', remB4) ∧
      remB3 - (pushOpHdrCost w + 1200) ≤ remB4 ∧
      wmB4 dvS1OpsLen = curLen + 1 ∧ wmB4 dvHeap = curHp + 4 ∧
      SymOpMem wmB4 (opsPtr + 7 * curLen)
        ((eqRangeCon endOff refOff valS).shiftTag libOff).toSymOp curHp (curHp + 4) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * curLen ∨ opsPtr + 7 * curLen + 7 ≤ x) →
        (x < curHp ∨ curHp + 4 ≤ x) → wmB4 x = wmB3 x) := by
  have h2_w : 2 < 2 ^ w := by omega
  have hpc := agreeCons_push_cost_le w (pushOpHdrCost w)
  obtain ⟨wmB4, remB4, hevB4, hremB4, hvB4_ol, hvB4_hp, hvB4_0, hvB4_1, hvB4_2, hvB4_3,
      hvB4_4, hvB4_5, hvB4_6, hvB4_p0, hvB4_p1, hvB4_p2, hvB4_p3, hfrB4⟩ :=
    evalMemStmt_hPushOp2 hw hOps200 (by omega) hHpW (by omega) (om := om') (rem := remB3)
      hwmB3_lt (cE := eV dvS1ValS)
      (tE := eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eC 2))
      (o0E := eV dvTmp3) (s0E := eUlt (eC 0) (eV dvS1ValS))
      (o1E := eLoad (eAdd (eV dvScore0) (eC s1LocRefOff))) (s1E := eUlt (eC 0) (eV dvS1ValS))
      hOP hOL hHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dv200 h200) ⟨⟨(dv200 h200), trivial⟩, trivial⟩
      (dv200 h200) ⟨trivial, (dv200 h200)⟩ ⟨(dv200 h200), trivial⟩ ⟨trivial, (dv200 h200)⟩
      (fun wm'' h'' => ⟨trivial, emit_eV ((h'' dvS1ValS (by decide) (by decide)).trans hVS)⟩)
      (fun wm'' h'' => by
        obtain ⟨hlL, heL⟩ := hLoadTbl_eval (R := R) (A := A) (Dc := Dc)
          (dvLt h200) (by omega) (by omega)
          ((h'' dvTblPtr (by decide) (by decide) (Or.inl (by dsimp only [dvTblPtr]; omega))).trans
            hTbl)
          ((h'' _ (by omega) (by dsimp only [dvTmp7]; omega) (Or.inl (by omega))).trans hLib)
        exact ⟨⟨hlL, trivial⟩, evalHExpr_add heL (emit_eC h2_w) hLib2_w⟩)
      (fun wm'' h'' => ⟨trivial, emit_eV ((h'' dvTmp3 (by decide) (by decide)
        (Or.inl (by dsimp only [dvTmp3]; omega))
        (Or.inl (by dsimp only [dvTmp3]; omega))).trans hT3)⟩)
      (fun wm'' h'' => ⟨⟨trivial, trivial⟩, show _ = some (if valS = 0 then 0 else 1) from
        (hExpr_ult_eq (emit_eC (Nat.two_pow_pos w))
          (emit_eV ((h'' dvS1ValS (by decide) (by decide) (Or.inl (by dsimp only [dvS1ValS]; omega))
            (Or.inl (by dsimp only [dvS1ValS]; omega))).trans hVS))).trans (by
              congr 1; by_cases h0 : valS = 0 <;> simp [h0, Nat.pos_iff_ne_zero])⟩)
      (fun wm'' h'' => hLoadLoc_eval (R := R) (A := A) (Dc := Dc) (off := s1LocRefOff) (dvLt h200)
        (addOffLt (s := s1LocSize) (by omega)) (by omega)
        ((h'' dvScore0 (by decide) (by decide) (Or.inl (by dsimp only [dvScore0]; omega))
          (Or.inl (by dsimp only [dvScore0]; omega))).trans hSc)
        ((h'' _ (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inl (by omega)) (Or.inl (by omega))).trans hRef))
      (fun wm'' h'' => ⟨⟨trivial, trivial⟩, show _ = some (if valS = 0 then 0 else 1) from
        (hExpr_ult_eq (emit_eC (Nat.two_pow_pos w))
          (emit_eV ((h'' dvS1ValS (by decide) (by decide) (Or.inl (by dsimp only [dvS1ValS]; omega))
            (Or.inl (by dsimp only [dvS1ValS]; omega))).trans hVS))).trans (by
              congr 1; by_cases h0 : valS = 0 <;> simp [h0, Nat.pos_iff_ne_zero])⟩)
      hValS_w hLib2_w (le_trans hpc hremB3)
  refine ⟨wmB4, remB4, hevB4, sub_le_of_le hremB4 hpc, hvB4_ol, hvB4_hp, ?_, hfrB4⟩
  dsimp only [FCon.toSymOp, FCon.shiftTag, eqRangeCon, SymOpMem]
  refine ⟨rfl, hvB4_0, hvB4_1, hvB4_2, by rw [hvB4_3, add_comm], hvB4_4, hvB4_5, by rw [hvB4_6],
    by rw [hvB4_6]; simp only [List.length_ofFn]; omega, fun j => ?_⟩
  rcases j with ⟨j, hj⟩
  have hj2 : j < 2 := by simpa using hj
  rw [hvB4_6]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simpa using ⟨hvB4_p0, hvB4_p1⟩
  · simpa using ⟨hvB4_p2, hvB4_p3⟩

lemma evalMemStmt_hS1EmitAgreeCons {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr locPtr opsPtr opsLen hp0 maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocOps : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ opsPtr)
    (hOpsDisj : opsPtr + 7 * (opsLen + 2 * Fintype.card N.E) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 4 * (2 * Fintype.card N.E) < 2 ^ w)
    (hOpsHalf : opsLen + 2 * Fintype.card N.E < 2 ^ (w - 1))
    (_h2EHalf : 2 * Fintype.card N.E < 2 ^ (w - 1))
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V)) (hVS : wm dvS1ValS = valS)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    (hLoc : S1LocMemOK
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) } locPtr wm)
    (hAgrP : wm (locPtr + s1LocAgrPtr) =
      wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8))
    {rem : ℕ} (hrem : s1EmitAgreeConsCost (Fintype.card N.E) w ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let ops := I.agreeCons.map fun C => (C.shiftTag libOff).toSymOp
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1EmitAgreeCons wm om rem = some (wm', om, rem') ∧
      rem - s1EmitAgreeConsCost (Fintype.card N.E) w ≤ rem' ∧
      wm' dvS1OpsLen = opsLen + I.agreeCons.length ∧
      wm' dvHeap = hp0 + 4 * I.agreeCons.length ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (hp0 + 4 * I.agreeCons.length) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
        dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 * I.agreeCons.length ≤ x) →
        (x < hp0 ∨ hp0 + 4 * I.agreeCons.length ≤ x) → wm' x = wm x) := by
  intro I ops
  let nI := Fintype.card N.I; let nE := Fintype.card N.E
  let vv := (Fintype.equivFin N.V).symm v
  let payGrdOrd := (Finset.univ : Finset (N.E × Bool)).toList
  let agr := payGrdOrd.filter fun ep => if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv
  have hagr_le : agr.length ≤ 2 * nE := by
    have h1 := List.length_filter_le (fun ep : N.E × Bool =>
      if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv) payGrdOrd
    rw [(s1StaticBody_lengths_and_ptrs S E basePtr).2.1] at h1; exact h1
  have hagr_eq : I.agreeCons = agr.map fun ep => eqRangeCon (supEndOff N I.v I.a I.ι ep)
      (supEndOff N I.v I.a I.ι (S1Inst.refEnd N I.v)) I.ι.1 := by
    dsimp only [S1Inst.agreeCons, agr, payGrdOrd, vv]
    congr 1; exact List.filter_congr fun ep _ => by
      cases ep.2 <;> simp [S1Inst.supInc, I]
  have hlen_agr : I.agreeCons.length = agr.length := by rw [hagr_eq, List.length_map]
  rcases s1MemOK_vert hS1 v with ⟨hl0, hl1, hl2, hl3, hl4, hp1, hp2, hp3, hp4, hp0_ge, hp4_le,
    _, _, _, _, hagr_vals⟩
  let agrPtr := wm (locPtr + s1LocAgrPtr)
  have hagrP_ge : basePtr ≤ agrPtr := by dsimp only [agrPtr]; rw [hAgrP]; omega
  have hagrP_le : agrPtr + 2 * agr.length ≤ basePtr + (s1StaticWords S E libOff basePtr).length :=
    by
    dsimp only [agrPtr]; rw [hAgrP, ← hl4]; exact hp4_le
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hnE_w : nE < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hLocW : locPtr + s1LocSize + 2 * nI + 2 * nE < 2 ^ w := by omega
  have h200L : 200 ≤ locPtr := by omega
  have hCap : I.total + 64 < 2 ^ (w - 1) :=
    (s1Inst_total_le_cap S E a haLe valS valSep hAdm vv hwc).trans_lt hEO.tot_half
  have hValS_w : valS < 2 ^ w := by
    have h1 : valS ≤ I.nIn := by
      have := hAdm.1
      dsimp only [I, S1Inst.nIn, incNumIn]
      by_cases hs : N.supSrc (N.every_vertex_has_edge vv).choose = vv
      · have hmem : (N.every_vertex_has_edge vv).choose ∈ incSupSrc N vv :=
          (mem_incSupSrc _ _ _).mpr hs
        have hle : valS + valSep (N.every_vertex_has_edge vv).choose ≤
            segTotal (fun e => valS + valSep e) (incSupSrc N vv) :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        dsimp only [vv] at hle; omega
      · have hd : N.supDst (N.every_vertex_has_edge vv).choose = vv := by
          have := (N.every_vertex_has_edge vv).choose_spec; tauto
        have hmem : (N.every_vertex_has_edge vv).choose ∈ incSupDst N vv :=
          (mem_incSupDst _ _ _).mpr hd
        have hle : valS + valSep (N.every_vertex_has_edge vv).choose ≤
            segTotal (fun e => valS + valSep e) (incSupDst N vv) :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        dsimp only [vv] at hle; omega
    have h2 : I.nIn ≤ I.total := by
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff, S1Inst.cOff]
      omega
    exact hHalf_w _ (by omega)
  have hLib2_w : libOff + 2 < 2 ^ w := by
    have := hEO.libOff_lt; have h0 : 3 ≤ S1Inst.tagRec E.P := by
      dsimp only [S1Inst.tagRec, S1Inst.tagCnt, S1Inst.tagPay, S1Inst.tagSel, basicLib,
        List.length_cons, List.length_nil]; omega
    omega
  have hHdrLe : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hHdr : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1HdrSize →
      wm' dvTblPtr = basePtr → wm' (basePtr + off) = val →
      (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some val :=
    fun _ _ _ ho ht hv => hLoadTbl_eval (lt_of_lt_of_le ho (by decide : s1HdrSize ≤ 200) |>.trans_le
      h200) (by omega) (by omega) ht hv
  have hBaseDisj : ∀ off, off < s1HdrSize → basePtr + off < opsPtr :=
    fun _ _ => by omega
  have hLocDisj : ∀ off, off < s1LocSize → locPtr + off < opsPtr :=
    fun _ _ => by omega
  let keptAC : List ℕ :=
    [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap]
  let prefOps : ℕ → List SymOp := fun k =>
    (agr.take k).map fun ep =>
      ((eqRangeCon (supEndOff N I.v I.a I.ι ep)
        (supEndOff N I.v I.a I.ι (S1Inst.refEnd N I.v)) I.ι.1).shiftTag libOff).toSymOp
  let InvAC : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ agr.length ∧ wm' dvIBnd = agr.length ∧ wm' dvI = agr.length - n ∧
    wm' dvS1OpsLen = opsLen + (agr.length - n) ∧ wm' dvHeap = hp0 + 4 * (agr.length - n) ∧
    SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (hp0 + 4 * (agr.length - n))
      (prefOps (agr.length - n)) ∧
    (∀ x, 32 ≤ x → x ∉ keptAC →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 * agr.length ≤ x) →
      (x < hp0 ∨ hp0 + 4 * agr.length ≤ x) → wm' x = wm x)
  have hInvAC_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvAC n w1 → InvAC n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, hol, hhp, hops_m, hoth⟩
    refine ⟨hn, (heq dvIBnd (by decide)).symm.trans hb, (heq dvI (by decide)).symm.trans hi,
      (heq dvS1OpsLen (by decide)).symm.trans hol, (heq dvHeap (by decide)).symm.trans hhp,
      symOpsMem_frame hops_m (fun x _ _ => (heq x (by omega)).symm)
        (fun x _ _ => (heq x (by omega)).symm),
      fun x hx hnot hdo hdh => (heq x hx).symm.trans (hoth x hx hnot hdo hdh)⟩
  have hInvAC_init : ∀ w1, (∀ x, 32 ≤ x → w1 x =
      Function.update (Function.update wm dvI 0) dvIBnd agr.length x) →
      InvAC (agr.length - 0) w1 := by
    intro w1 h1
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, fun x hx hnot _ _ => ?_⟩
    · rw [h1 dvIBnd (by decide), Function.update_self]
    · rw [h1 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [h1 dvS1OpsLen (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hOL]; simp
    · rw [h1 dvHeap (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hHp]; simp
    · simpa [prefOps] using symOpsMem_nil w1 (opsPtr + 7 * opsLen) hp0 (hp0 + 0)
    · have hnb : x ≠ dvIBnd := fun h => hnot (by simp [keptAC, h])
      have hni : x ≠ dvI := fun h => hnot (by simp [keptAC, h])
      rw [h1 x hx, Function.update_of_ne hnb, Function.update_of_ne hni]
  have hInvAC_lo : ∀ n w', InvAC n w' → w' dvIBnd = agr.length ∧ w' dvI = agr.length - n ∧
      (0 < n → w' dvI < agr.length) := fun n w' ⟨hn, hb, hi, _, _, _, _⟩ =>
    ⟨hb, hi, fun h0 => by omega⟩
  have hStepAC : ∀ n wm' om' rem', 0 < n → InvAC n wm' → (∀ x, wm' x < 2 ^ w) →
      pushOpHdrCost w + 200 * w + 3000 ≤ rem' →
      ∃ wmB omB remB,
        evalMemStmt w R A u Dc
          (mSeqList
            [ hAssign dvTmp1 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocAgrPtr)))
                (eMul (eC 2) (eV dvI)))),
              hAssign dvTmp2 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocAgrPtr)))
                (eAdd (eMul (eC 2) (eV dvI)) (eC 1)))),
              hIfZero (eV dvTmp2)
                (hAssign dvTmp3 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupSrcOffPtr)))
                  (eV dvTmp1))))
                (hAssign dvTmp3 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupDstOffPtr)))
                  (eV dvTmp1)))),
              hPushOp2 (eV dvS1ValS) (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eC 2))
                (eV dvTmp3) (eUlt (eC 0) (eV dvS1ValS))
                (eLoad (eAdd (eV dvScore0) (eC s1LocRefOff)))
                (eUlt (eC 0) (eV dvS1ValS)) ])
          wm' om' rem' = some (wmB, omB, remB) ∧
        rem' - (pushOpHdrCost w + 200 * w + 3000) ≤ remB ∧ wmB dvI = wm' dvI ∧ wmB dvIBnd = wm'
          dvIBnd ∧
        InvAC (n - 1) (Function.update wmB dvI (wm' dvI + 1)) := by
    intro n wm' om' rem' hn ⟨hn_le, hb', hi', hol', hhp', hops', hoth'⟩ hwm' hrem'
    let k := agr.length - n
    have hk_lt : k < agr.length := by omega
    have hkept_out : ∀ x, 32 ≤ x → x ∉ keptAC → (x < opsPtr + 7 * opsLen ∨
        opsPtr + 7 * opsLen + 7 * agr.length ≤ x) → (x < hp0 ∨ hp0 + 4 * agr.length ≤ x) →
        wm' x = wm x := hoth'
    have hm'_tbl : wm' dvTblPtr = basePtr :=
      (hkept_out dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)
        (by dsimp only [dvTblPtr]; omega)).trans hTbl
    have hm'_op : wm' dvS1OpsPtr = opsPtr :=
      (hkept_out dvS1OpsPtr (by decide) (by decide) (by dsimp only [dvS1OpsPtr]; omega)
        (by dsimp only [dvS1OpsPtr]; omega)).trans hOP
    have hm'_vs : wm' dvS1ValS = valS :=
      (hkept_out dvS1ValS (by decide) (by decide) (by dsimp only [dvS1ValS]; omega)
        (by dsimp only [dvS1ValS]; omega)).trans hVS
    have hm'_loc : S1LocMemOK I locPtr wm' :=
      s1LocMemOK_of_frame hLoc
        (hkept_out dvScore0 (by decide) (by decide) (by dsimp only [dvScore0]; omega)
          (by dsimp only [dvScore0]; omega))
        fun x hx1 hx2 => hkept_out x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inl (by omega)) (Or.inl (by omega))
    have hagr_loc : locPtr + s1LocAgrPtr < opsPtr := hLocDisj s1LocAgrPtr (by decide)
    have hm'_agrP : wm' (locPtr + s1LocAgrPtr) = agrPtr :=
      hkept_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))
    obtain ⟨hl_ap1, he_ap1⟩ := hLoadLoc_eval (off := s1LocAgrPtr) (dvLt h200) (addOffLt (s
      := s1LocSize) (by omega))
      (by omega) hm'_loc.loc_ptr
      hm'_agrP
    have heB1 : evalHExpr w R A Dc wm'
        (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocAgrPtr))) (eMul (eC 2) (eV dvI))) =
        some (agrPtr + 2 * k) := by
      exact evalHExpr_add he_ap1 (evalHExpr_mul (emit_eC h2_w) (emit_eV hi')
        (by omega) (by omega)) (by omega)
    let ep := agr[k]'hk_lt
    let ekIdx := (eIdx N ep.1 : ℕ)
    have hval_k := hagr_vals ⟨k, hk_lt⟩
    rw [← hAgrP] at hval_k
    have hm'_ek : wm' (agrPtr + 2 * k) = ekIdx :=
      (hkept_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))).trans hval_k.1
    have hm'_sk : wm' (agrPtr + 2 * k + 1) = ep.2.toNat :=
      (hkept_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))).trans hval_k.2
    obtain ⟨wmB1, remB1, hevB1, hremB1, hvB1, hfrB1⟩ :=
      evalMemStmt_hAssign (dst := dvTmp1) (e := eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC
        s1LocAgrPtr))) (eMul (eC 2) (eV dvI)))) (om := om') (rem := rem') (by omega) (by decide)
        ⟨⟨(dv200 h200), trivial⟩, ⟨trivial, (dv200 h200)⟩⟩ hwm'
        ⟨⟨hl_ap1, ⟨trivial, trivial⟩⟩, _, heB1, by omega⟩ ((evalHExpr_load heB1).trans
          (by rw [hm'_ek]))
        (show hExprCost w _ + 24 ≤ rem' by dsimp only [hExprCost]; omega)
    have hwmB1_lt := (evalMemStmt_props w R A u Dc (by omega) rem' _ wm' om' wmB1 om' remB1 hevB1
      hwm').2
    have hmB1_loc : S1LocMemOK I locPtr wmB1 :=
      s1LocMemOK_of_frame hm'_loc (hfrB1 dvScore0 (by decide) (by decide)) fun x hx1 hx2 =>
        hfrB1 x (by omega) (by dsimp only [dvTmp1]; omega)
    obtain ⟨hl_ap2, he_ap2⟩ := hLoadLoc_eval (off := s1LocAgrPtr) (dvLt h200) (addOffLt (s
      := s1LocSize) (by omega))
      (by omega) hmB1_loc.loc_ptr
      ((hfrB1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hm'_agrP)
    have heB2 : evalHExpr w R A Dc wmB1
        (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocAgrPtr)))
          (eAdd (eMul (eC 2) (eV dvI)) (eC 1))) = some (agrPtr + 2 * k + 1) := by
      rw [add_assoc]
      have hmB1_i := (hfrB1 dvI (by decide) (by decide)).trans hi'
      exact evalHExpr_add he_ap2 (evalHExpr_add (evalHExpr_mul (emit_eC h2_w) (emit_eV hmB1_i)
        (by omega) (by omega)) (emit_eC h1_w) (by omega)) (by omega)
    obtain ⟨wmB2, remB2, hevB2, hremB2, hvB2, hfrB2⟩ :=
      evalMemStmt_hAssign (dst := dvTmp2) (e := eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC
        s1LocAgrPtr))) (eAdd (eMul (eC 2) (eV dvI)) (eC 1)))) (om := om') (rem := remB1) (by omega)
        (by decide)
        ⟨⟨(dv200 h200), trivial⟩, ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩
        hwmB1_lt ⟨⟨hl_ap2, ⟨⟨trivial, trivial⟩, trivial⟩⟩, _, heB2, by omega⟩
        ((evalHExpr_load heB2).trans (by
          rw [(hfrB1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hm'_sk]))
        (show hExprCost w _ + 24 ≤ remB1 by dsimp only [hExprCost] at hremB1 ⊢; omega)
    dsimp only [hExprCost] at hremB1 hremB2
    have hwmB2_lt := (evalMemStmt_props w R A u Dc (by omega) remB1 _ wmB1 om' wmB2 om' remB2
      hevB2 hwmB1_lt).2
    have hmB2_loc : S1LocMemOK I locPtr wmB2 :=
      s1LocMemOK_of_frame hmB1_loc (hfrB2 dvScore0 (by decide) (by decide)) fun x hx1 hx2 =>
        hfrB2 x (by omega) (by dsimp only [dvTmp2]; omega)
    have hmB2_t1 : wmB2 dvTmp1 = ekIdx := (hfrB2 dvTmp1 (by decide) (by decide)).trans hvB1
    have htgt3 : supEndOff N I.v I.a I.ι ep < 2 ^ w ∧
        ∃ wmB3 remB3,
          evalMemStmt w R A u Dc
            (hIfZero (eV dvTmp2)
              (hAssign dvTmp3 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupSrcOffPtr)))
                (eV dvTmp1))))
              (hAssign dvTmp3 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupDstOffPtr)))
                (eV dvTmp1)))))
            wmB2 om' remB2 = some (wmB3, om', remB3) ∧
          remB2 - 300 ≤ remB3 ∧ wmB3 dvTmp3 = supEndOff N I.v I.a I.ι ep ∧
          (∀ x, 32 ≤ x → x ≠ dvTmp3 → wmB3 x = wmB2 x) := by
      have hsup_lt : supEndOff N I.v I.a I.ι ep < 2 ^ w := by
        have h1 : supEndOff N I.v I.a I.ι ep ≤ I.nIn := by
          cases hside : ep.2
          · simp only [supEndOff, hside, Bool.false_eq_true, ↓reduceIte]
            have : supSrcOff N I.v I.a I.ι ep.1 =
                segTotal a (incDemSrc N vv) + segTotal a (incDemDst N vv) +
                  segOff (fun e => valS + valSep e) (incSupSrc N vv) ep.1 := rfl
            have hso := segOff_le_segTotal (fun e => valS + valSep e) (incSupSrc N vv) ep.1
            dsimp only [I, S1Inst.nIn, incNumIn, vv] at this hso ⊢; omega
          · simp only [supEndOff, hside, ↓reduceIte]
            have hsd : supDstOff N I.v I.a I.ι ep.1 =
                segTotal a (incDemSrc N vv) + segTotal a (incDemDst N vv) +
                  segTotal (fun e => valS + valSep e) (incSupSrc N vv) +
                  segOff (fun e => valS + valSep e) (incSupDst N vv) ep.1 := rfl
            have hso := segOff_le_segTotal (fun e => valS + valSep e) (incSupDst N vv) ep.1
            dsimp only [I, S1Inst.nIn, incNumIn, vv] at hsd hso ⊢; omega
        have h2 : I.nIn ≤ I.total := by
          dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.dOff, S1Inst.pOff, S1Inst.sOff,
            S1Inst.cOff]; omega
        exact hHalf_w _ (by omega)
      refine ⟨hsup_lt, ?_⟩
      obtain ⟨wmZ, remZ, hevZ, hremZ, hwmZ_lt, hfrZ⟩ :=
        hRun_hIfZero (e := eV dvTmp2)
          (sThen := hAssign dvTmp3 (eLoad (eAdd (eLoad (eAdd (eV dvScore0)
            (eC s1LocSupSrcOffPtr))) (eV dvTmp1))))
          (sElse := hAssign dvTmp3 (eLoad (eAdd (eLoad (eAdd (eV dvScore0)
            (eC s1LocSupDstOffPtr))) (eV dvTmp1))))
          (om := om') (rem := remB2) (by omega) (by decide) (dv200 h200) hwmB2_lt trivial
          (emit_eV hvB2)
          (show hExprCost w _ + 24 ≤ remB2 by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hremZ
      have hmZ_loc : S1LocMemOK I locPtr wmZ :=
        s1LocMemOK_of_frame hmB2_loc (hfrZ dvScore0 (by decide)) fun x hx1 _ => hfrZ x (by omega)
      have hmZ_t1 : wmZ dvTmp1 = ekIdx := (hfrZ dvTmp1 (by decide)).trans hmB2_t1
      have hek_fin : ekIdx < nE := (eIdx N ep.1).isLt
      have hsE_symm : (eIdx N).symm ⟨ekIdx, hek_fin⟩ = ep.1 := by
        have h1 : (⟨ekIdx, hek_fin⟩ : Fin nE) = eIdx N ep.1 := Fin.ext rfl
        rw [h1, Equiv.symm_apply_apply]
      cases hep : ep.2
      · rw [hep] at hevZ; simp only [Bool.toNat_false, ↓reduceIte] at hevZ
        obtain ⟨hlP, heP⟩ := hLoadLoc_eval (off := s1LocSupSrcOffPtr) (dvLt h200) (addOffLt (s
          := s1LocSize) (by omega))
          (by omega) hmZ_loc.loc_ptr
          hmZ_loc.supSrcOffP
        have heA : evalHExpr w R A Dc wmZ
            (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupSrcOffPtr))) (eV dvTmp1)) =
            some (locPtr + s1LocSize + 2 * nI + ekIdx) := by
          refine evalHExpr_add heP (by simp [evalHExpr, hmZ_t1]) ?_
          omega
        have hvE : wmZ (locPtr + s1LocSize + 2 * nI + ekIdx) = supEndOff N I.v I.a I.ι ep := by
          rw [hmZ_loc.supSrcOff_eq ⟨ekIdx, hek_fin⟩, hsE_symm]
          simp [supSrcOff, supEndOff, hep, segTotal, I]
        obtain ⟨wmB3, remB3, hevB3, hremB3, hvB3, hfrB3⟩ :=
          evalMemStmt_hAssign (dst := dvTmp3)
            (e := eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupSrcOffPtr))) (eV dvTmp1)))
            (om := om') (rem := remZ) (by omega) (by decide)
            ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩ hwmZ_lt
            ⟨⟨hlP, trivial⟩, _, heA, by omega⟩ ((evalHExpr_load heA).trans (by rw [hvE]))
            (show hExprCost w _ + 24 ≤ remZ by dsimp only [hExprCost]; omega)
        dsimp only [hExprCost] at hremB3
        exact ⟨wmB3, remB3, hevZ.trans hevB3,
          sub_le_of_le (sub_le_chain hremZ hremB3) (by decide), hvB3, fun x hx h3 =>
          (hfrB3 x hx h3).trans (hfrZ x hx)⟩
      · rw [hep] at hevZ; simp only [Bool.toNat_true, one_ne_zero, ↓reduceIte] at hevZ
        obtain ⟨hlP, heP⟩ := hLoadLoc_eval (off := s1LocSupDstOffPtr) (dvLt h200) (addOffLt (s
          := s1LocSize) (by omega))
          (by omega) hmZ_loc.loc_ptr
          hmZ_loc.supDstOffP
        have heA : evalHExpr w R A Dc wmZ
            (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupDstOffPtr))) (eV dvTmp1)) =
            some (locPtr + s1LocSize + 2 * nI + nE + ekIdx) := by
          refine evalHExpr_add heP (by simp [evalHExpr, hmZ_t1]) ?_
          omega
        have hvE : wmZ (locPtr + s1LocSize + 2 * nI + nE + ekIdx) =
            supEndOff N I.v I.a I.ι ep := by
          rw [hmZ_loc.supDstOff_eq ⟨ekIdx, hek_fin⟩, hsE_symm]
          simp [supDstOff, supEndOff, hep, segTotal, I]
        obtain ⟨wmB3, remB3, hevB3, hremB3, hvB3, hfrB3⟩ :=
          evalMemStmt_hAssign (dst := dvTmp3)
            (e := eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocSupDstOffPtr))) (eV dvTmp1)))
            (om := om') (rem := remZ) (by omega) (by decide)
            ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩ hwmZ_lt
            ⟨⟨hlP, trivial⟩, _, heA, by omega⟩ ((evalHExpr_load heA).trans (by rw [hvE]))
            (show hExprCost w _ + 24 ≤ remZ by dsimp only [hExprCost]; omega)
        dsimp only [hExprCost] at hremB3
        exact ⟨wmB3, remB3, hevZ.trans hevB3,
          sub_le_of_le (sub_le_chain hremZ hremB3) (by decide), hvB3, fun x hx h3 =>
          (hfrB3 x hx h3).trans (hfrZ x hx)⟩
    rcases htgt3 with ⟨_, wmB3, remB3, hevB3, hremB3, hvB3, hfrB3⟩
    have hwmB3_lt := (evalMemStmt_props w R A u Dc (by omega) remB2 _ wmB2 om' wmB3 om' remB3
      hevB3 hwmB2_lt).2
    have hkeep3 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3] → wmB3 x = wm' x := fun x hx hnot =>
      (hfrB3 x hx (fun h => hnot (by simp [h]))).trans
        ((hfrB2 x hx (fun h => hnot (by simp [h]))).trans
          (hfrB1 x hx (fun h => hnot (by simp [h]))))
    have hmB3_loc : S1LocMemOK I locPtr wmB3 :=
      s1LocMemOK_of_frame hm'_loc (hkeep3 dvScore0 (by decide) (by decide)) fun x hx1 hx2 =>
        hkeep3 x (by omega) (not_mem_of_200 (by decide) (by omega))
    have hmB3_tbl : wmB3 dvTblPtr = basePtr :=
      (hkeep3 dvTblPtr (by decide) (by decide)).trans hm'_tbl
    have hlib_ops : basePtr + s1OffLibOff < opsPtr := hBaseDisj s1OffLibOff (by decide)
    have href_ops : locPtr + s1LocRefOff < opsPtr := hLocDisj s1LocRefOff (by decide)
    have hremB3_ok : pushOpHdrCost w + 1200 ≤ remB3 :=
      agreeCons_rem3_ok (agreeCons_step_cost_le w (pushOpHdrCost w)) hrem' hremB1 hremB2 hremB3
    obtain ⟨wmB4, remB4, hevB4, hremB4, hvB4_ol, hvB4_hp, hop_new', hfrB4⟩ :=
      agreeCons_step_push hw h200 hOps200 hBase200 (by omega) hlib_ops href_ops (by omega)
        (by omega) (by omega) (by omega) hValS_w hLib2_w hwmB3_lt hmB3_tbl
        ((hkeep3 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans
          ((hkept_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
            (Or.inl (by omega)) (Or.inl (by omega))).trans hS1.hdr_libOff))
        ((hkeep3 dvS1ValS (by decide) (by decide)).trans hm'_vs)
        ((hkeep3 dvS1OpsPtr (by decide) (by decide)).trans hm'_op)
        ((hkeep3 dvS1OpsLen (by decide) (by decide)).trans hol')
        ((hkeep3 dvHeap (by decide) (by decide)).trans hhp')
        hmB3_loc.loc_ptr hvB3 hmB3_loc.refOff_eq (om' := om') (remB3 := remB3) hremB3_ok
    have hev34 := hMemStmt_seq_eq (by omega) hwmB2_lt hevB3 hevB4
    have hev24 := hMemStmt_seq_eq (by omega) hwmB1_lt hevB2 hev34
    have hevAll := hMemStmt_seq_eq (by omega) hwm' hevB1 hev24
    have hfrB_pre : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
        dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * (opsLen + k) ∨ opsPtr + 7 * (opsLen + k) + 7 ≤ x) →
        (x < hp0 + 4 * k ∨ hp0 + 4 * k + 4 ≤ x) → wmB4 x = wm' x := fun x hx hnot hdo hdh =>
      (hfrB4 x hx (fun h => hnot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h | h <;> simp [h])) hdo hdh).trans
        (hkeep3 x hx (fun h => hnot (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with h | h | h <;> simp [h])))
    have hlen_pre : (prefOps k).length = k := by
      dsimp only [prefOps]; rw [List.length_map, List.length_take]; omega
    have hops_pre : SymOpsMem wmB4 (opsPtr + 7 * opsLen) hp0 (hp0 + 4 * k) (prefOps k) :=
      symOpsMem_frame hops'
        (fun x hx1 hx2 => hfrB_pre x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inl (by
            have hx2' : x < opsPtr + 7 * opsLen + 7 * k := by
              rw [← hlen_pre]; exact hx2
            omega)) (Or.inl (by omega)))
        (fun x hx1 hx2 => hfrB_pre x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inr (by omega)) (Or.inl (by omega)))
    let newOp : SymOp :=
      ((eqRangeCon (supEndOff N I.v I.a I.ι ep)
        (supEndOff N I.v I.a I.ι (S1Inst.refEnd N I.v)) I.ι.1).shiftTag libOff).toSymOp
    have hop_new : SymOpMem wmB4 (opsPtr + 7 * opsLen + 7 * (prefOps k).length) newOp
        (hp0 + 4 * k) (hp0 + 4 * (k + 1)) := by
      rw [hlen_pre, show opsPtr + 7 * opsLen + 7 * k = opsPtr + 7 * (opsLen + k) by omega,
        show hp0 + 4 * (k + 1) = hp0 + 4 * k + 4 by omega]
      exact hop_new'
    have hpref_succ : prefOps (k + 1) = prefOps k ++ [newOp] := by
      dsimp only [prefOps, newOp]
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some, List.map_append]
      rfl
    have hops_succ : SymOpsMem wmB4 (opsPtr + 7 * opsLen) hp0 (hp0 + 4 * (k + 1))
        (prefOps (k + 1)) := by
      rw [hpref_succ]; exact symOpsMem_snoc hops_pre hop_new (by omega) (by omega)
    refine ⟨wmB4, om', remB4, hevAll,
      sub_le_of_le (sub_le_chain (sub_le_chain (sub_le_chain hremB1 hremB2) hremB3) hremB4)
        (agreeCons_step_cost_le w (pushOpHdrCost w)),
      (hfrB4 dvI (by decide) (by decide) (by dsimp only [dvI]; omega)
        (by dsimp only [dvI]; omega)).trans (hkeep3 dvI (by decide) (by decide)),
      (hfrB4 dvIBnd (by decide) (by decide) (by dsimp only [dvIBnd]; omega)
        (by dsimp only [dvIBnd]; omega)).trans (hkeep3 dvIBnd (by decide)
        (by decide)),
      ⟨by omega, ?_, ?_, ?_, ?_, ?_, fun x hx hnot hdo hdh => ?_⟩⟩
    · rw [Function.update_of_ne (by decide)]
      exact (hfrB4 dvIBnd (by decide) (by decide) (by dsimp only [dvIBnd]; omega)
        (by dsimp only [dvIBnd]; omega)).trans
        ((hkeep3 dvIBnd (by decide) (by decide)).trans hb')
    · exact (Function.update_self dvI _ wmB4).trans (by
        rw [hi']; exact arith_sub_add_one hn hn_le)
    · exact (Function.update_of_ne (by decide) _ wmB4).trans (hvB4_ol.trans (by
        rw [add_assoc, arith_sub_add_one hn hn_le]))
    · exact (Function.update_of_ne (by decide) _ wmB4).trans
        (hvB4_hp.trans (arith_add_sub_one hn hn_le))
    · rw [(arith_sub_add_one hn hn_le).symm]
      exact symOpsMem_frame hops_succ
        (fun x _ _ => Function.update_of_ne (by dsimp only [dvI]; omega) _ _)
        (fun x _ _ => Function.update_of_ne (by dsimp only [dvI]; omega) _ _)
    · rw [Function.update_of_ne (fun h => hnot (by subst h; exact List.mem_cons_self))]
      exact (hfrB_pre x hx (fun h => hnot
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        (hdo.imp (fun h => by omega) (fun h => by omega))
        (hdh.imp (fun h => by omega) (fun h => by omega))).trans (hkept_out x hx hnot hdo hdh)
  have hloAC : evalHExpr w R A Dc wm (eC 0) = some 0 := by simp [evalHExpr, ramWordMask]
  have hhiAC : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvI → wm' x = wm x) →
      (eLoad (eAdd (eV dvScore0) (eC s1LocAgrLen))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvScore0) (eC s1LocAgrLen))) = some agr.length :=
    fun wm' h' => hLoadLoc_eval (off := s1LocAgrLen) (dvLt h200) (addOffLt (s := s1LocSize)
      (by omega)) (by omega)
      ((h' dvScore0 (by decide) (by decide)).trans hLoc.loc_ptr)
      ((h' _ (by omega) (by dsimp only [dvI]; omega)).trans hLoc.agrLen_eq)
  obtain ⟨wm', om', rem', hev', hrem', hIF'⟩ :=
    evalMemStmt_hForRange_run (by omega) dvI dvIBnd (dv200 h200) (dv200 h200)
      (by decide) (eC 0) (eLoad (eAdd (eV dvScore0) (eC s1LocAgrLen))) _
      (pushOpHdrCost w + 200 * w + 3000) (by decide) (by decide) trivial ⟨(dv200 h200), trivial⟩
      wm om rem 0 agr.length hwm trivial hloAC hhiAC (Nat.zero_le _) (by omega) InvAC hInvAC_fr
      hInvAC_init hInvAC_lo hStepAC (by
        have hm := Nat.mul_le_mul hagr_le
          (show pushOpHdrCost w + 200 * w + 3000 + 174 ≤ pushOpHdrCost w + 200 * w + 3400 by omega)
        rw [Nat.sub_zero]; dsimp only [nE] at hm ⊢
        dsimp only [hExprCost, s1EmitAgreeConsCost] at hrem ⊢; omega)
  have hom' : om' = om :=
    evalMemStmt_hForRange_om_eq (by omega) (by
      simp [MemStmt.NoStoreOut, mSeqList, hAssign_noStoreOut, hIfZero_noStoreOut,
        hPushOp2_noStoreOut]) hev'
  rw [hom'] at hev'
  rcases hIF' with ⟨_, _, _, hol', hhp', hops', hoth'⟩
  rw [Nat.sub_zero] at hol' hhp' hops'
  have hops_eq : prefOps agr.length = ops := by
    dsimp only [prefOps, ops]; rw [hagr_eq, List.take_length, List.map_map]; rfl
  rw [hops_eq] at hops'
  rw [hlen_agr]
  have hmul := Nat.mul_le_mul hagr_le
    (show pushOpHdrCost w + 200 * w + 3000 + 174 ≤ pushOpHdrCost w + 200 * w + 3400 by omega)
  rw [Nat.sub_zero] at hrem'
  dsimp only [nE] at hmul hrem'
  dsimp only [hExprCost] at hrem'; dsimp only [s1EmitAgreeConsCost] at hrem ⊢
  exact ⟨wm', rem', hev', by omega, hol', hhp', hops', hoth'⟩

private lemma padCons_step13_cost_le (w : ℕ) :
    ((hExprCost w (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdPtr)))
          (eMul (eC 2) (eV dvI)))) + 24) +
      (hExprCost w (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdPtr)))
          (eAdd (eMul (eC 2) (eV dvI)) (eC 1)))) + 24)) +
      (hExprCost w (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffDemIncPtr)))
          (eAdd (eMul (eC 2) (eAdd (eMul (eV dvS1Vert)
            (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))) (eV dvTmp1))) (eV dvTmp2)))) + 24) ≤
    300 * w + 1800 := by
  dsimp only [hExprCost]; omega

private lemma padCons_step13 {w R A u : ℕ} {Dc wm' om' : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w) {basePtr poP diP nI vVal k ikIdx sideNat demBit : ℕ}
    (hBase200 : 200 ≤ basePtr) (hHdrW : ∀ off < s1HdrSize, basePtr + off < 2 ^ w)
    (hpo_ge : 200 ≤ poP) (hpo_le : poP + 2 * k + 1 < 2 ^ w) (hk_half : k < 2 ^ (w - 1))
    (hdi_ge : 200 ≤ diP) (hdi_le : diP + 2 * (vVal * nI + ikIdx) + sideNat < 2 ^ w)
    (hvnI_half : vVal * nI + ikIdx < 2 ^ (w - 1)) (hnI_half : nI < 2 ^ (w - 1))
    (hwm' : ∀ x, wm' x < 2 ^ w) (hm'_tbl : wm' dvTblPtr = basePtr)
    (hm'_vt : wm' dvS1Vert = vVal) (hi' : wm' dvI = k)
    (hm'_poP : wm' (basePtr + s1OffPadOrdPtr) = poP) (hm'_ik : wm' (poP + 2 * k) = ikIdx)
    (hm'_sk : wm' (poP + 2 * k + 1) = sideNat)
    (hm'_diP : wm' (basePtr + s1OffDemIncPtr) = diP) (hm'_nI : wm' (basePtr + s1OffNI) = nI)
    (hm'_di : wm' (diP + 2 * (vVal * nI + ikIdx) + sideNat) = demBit)
    {rem' : ℕ} (hrem' : 300 * w + 1800 ≤ rem') :
    let s1 := hAssign dvTmp1 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdPtr)))
      (eMul (eC 2) (eV dvI))))
    let s2 := hAssign dvTmp2 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdPtr)))
      (eAdd (eMul (eC 2) (eV dvI)) (eC 1))))
    let s3 := hAssign dvTmp3 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffDemIncPtr)))
      (eAdd (eMul (eC 2) (eAdd (eMul (eV dvS1Vert)
        (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))) (eV dvTmp1))) (eV dvTmp2))))
    ∃ wmB3 remB3,
      evalMemStmt w R A u Dc (mSeqList [s1, s2, s3]) wm' om' rem' = some (wmB3, om', remB3) ∧
      rem' - (300 * w + 1800) ≤ remB3 ∧
      wmB3 dvTmp1 = ikIdx ∧ wmB3 dvTmp2 = sideNat ∧ wmB3 dvTmp3 = demBit ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3] → wmB3 x = wm' x) := by
  intro s1 s2 s3
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 * 2 ^ (w - 1) = 2 ^ w := by
    have : w = (w - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  obtain ⟨hl_poP, he_poP⟩ := hLoadTbl_eval (R := R) (A := A) (Dc := Dc) (dvLt h200)
    (hHdrW s1OffPadOrdPtr (by decide)) (by omega) hm'_tbl hm'_poP
  have heB1 : evalHExpr w R A Dc wm'
      (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdPtr))) (eMul (eC 2) (eV dvI))) =
      some (poP + 2 * k) :=
    evalHExpr_add he_poP (evalHExpr_mul (emit_eC h2_w) (emit_eV hi') (by omega) hk_half) (by omega)
  obtain ⟨wmB1, remB1, hevB1, hremB1, hvB1, hfrB1⟩ :=
    evalMemStmt_hAssign (dst := dvTmp1) (e := eLoad (eAdd (eLoad (eAdd (eV dvTblPtr)
      (eC s1OffPadOrdPtr))) (eMul (eC 2) (eV dvI)))) (om := om') (rem := rem')
      (by omega) (by decide) ⟨⟨(dv200 h200), trivial⟩, ⟨trivial, (dv200 h200)⟩⟩ hwm'
      ⟨⟨hl_poP, ⟨trivial, trivial⟩⟩, _, heB1, by omega⟩
      ((evalHExpr_load heB1).trans (by rw [hm'_ik]))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremB1
  have hwmB1_lt := (evalMemStmt_props w R A u Dc (by omega) rem' _ wm' om' wmB1 om' remB1 hevB1
    hwm').2
  have hmB1_tbl : wmB1 dvTblPtr = basePtr := (hfrB1 dvTblPtr (by decide) (by decide)).trans hm'_tbl
  obtain ⟨hl_poP2, he_poP2⟩ := hLoadTbl_eval (R := R) (A := A) (Dc := Dc) (dvLt h200)
    (hHdrW s1OffPadOrdPtr (by decide)) (by omega) hmB1_tbl
    ((hfrB1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hm'_poP)
  have heB2 : evalHExpr w R A Dc wmB1
      (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdPtr)))
        (eAdd (eMul (eC 2) (eV dvI)) (eC 1))) = some (poP + 2 * k + 1) := by
    rw [add_assoc]
    exact evalHExpr_add he_poP2 (evalHExpr_add (evalHExpr_mul (emit_eC h2_w)
      (emit_eV ((hfrB1 dvI (by decide) (by decide)).trans hi')) (by omega) hk_half)
      (emit_eC h1_w) (by omega)) (by omega)
  obtain ⟨wmB2, remB2, hevB2, hremB2, hvB2, hfrB2⟩ :=
    evalMemStmt_hAssign (dst := dvTmp2) (e := eLoad (eAdd (eLoad (eAdd (eV dvTblPtr)
      (eC s1OffPadOrdPtr))) (eAdd (eMul (eC 2) (eV dvI)) (eC 1)))) (om := om') (rem := remB1)
      (by omega) (by decide) ⟨⟨(dv200 h200), trivial⟩, ⟨⟨trivial, (dv200 h200)⟩, trivial⟩⟩
      hwmB1_lt ⟨⟨hl_poP2, ⟨⟨trivial, trivial⟩, trivial⟩⟩, _, heB2, by omega⟩
      ((evalHExpr_load heB2).trans
        (by rw [(hfrB1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hm'_sk]))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremB2
  have hwmB2_lt := (evalMemStmt_props w R A u Dc (by omega) remB1 _ wmB1 om' wmB2 om' remB2 hevB2
    hwmB1_lt).2
  have hmB2_tbl : wmB2 dvTblPtr = basePtr :=
    (hfrB2 dvTblPtr (by decide) (by decide)).trans hmB1_tbl
  have hmB2_t1 : wmB2 dvTmp1 = ikIdx := (hfrB2 dvTmp1 (by decide) (by decide)).trans hvB1
  obtain ⟨hl_diP, he_diP⟩ := hLoadTbl_eval (R := R) (A := A) (Dc := Dc) (dvLt h200)
    (hHdrW s1OffDemIncPtr (by decide)) (by omega) hmB2_tbl
    ((hfrB2 _ (by omega) (by dsimp only [dvTmp2]; omega)).trans
      ((hfrB1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hm'_diP))
  obtain ⟨hl_nI, he_nI⟩ := hLoadTbl_eval (R := R) (A := A) (Dc := Dc) (dvLt h200)
    (hHdrW s1OffNI (by decide)) (by omega) hmB2_tbl
    ((hfrB2 _ (by omega) (by dsimp only [dvTmp2]; omega)).trans
      ((hfrB1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hm'_nI))
  have heB3 : evalHExpr w R A Dc wmB2
      (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffDemIncPtr)))
        (eAdd (eMul (eC 2) (eAdd (eMul (eV dvS1Vert)
          (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))) (eV dvTmp1))) (eV dvTmp2))) =
      some (diP + 2 * (vVal * nI + ikIdx) + sideNat) := by
    rw [add_assoc]
    exact evalHExpr_add he_diP (evalHExpr_add (evalHExpr_mul (emit_eC h2_w)
      (evalHExpr_add (evalHExpr_mul (emit_eV ((hfrB2 dvS1Vert (by decide) (by decide)).trans
        ((hfrB1 dvS1Vert (by decide) (by decide)).trans hm'_vt))) he_nI (by omega) hnI_half)
      (emit_eV hmB2_t1) (by omega)) (by omega) hvnI_half) (emit_eV hvB2) (by omega)) (by omega)
  have hdi_v : wmB2 (diP + 2 * (vVal * nI + ikIdx) + sideNat) = demBit :=
    (hfrB2 _ (by omega) (by dsimp only [dvTmp2]; omega)).trans
      ((hfrB1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hm'_di)
  obtain ⟨wmB3, remB3, hevB3, hremB3, hvB3, hfrB3⟩ :=
    evalMemStmt_hAssign (dst := dvTmp3) (e := eLoad (eAdd (eLoad (eAdd (eV dvTblPtr)
      (eC s1OffDemIncPtr))) (eAdd (eMul (eC 2) (eAdd (eMul (eV dvS1Vert)
        (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))) (eV dvTmp1))) (eV dvTmp2))))
      (om := om') (rem := remB2) (by omega) (by decide)
      ⟨⟨(dv200 h200), trivial⟩, ⟨⟨trivial, ⟨⟨(dv200 h200), ⟨(dv200 h200), trivial⟩⟩,
        (dv200 h200)⟩⟩, (dv200 h200)⟩⟩ hwmB2_lt
      ⟨⟨hl_diP, ⟨⟨trivial, ⟨⟨trivial, hl_nI⟩, trivial⟩⟩, trivial⟩⟩, _, heB3, by omega⟩
      ((evalHExpr_load heB3).trans (by rw [hdi_v])) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremB3
  exact ⟨wmB3, remB3,
    hMemStmt_seq_eq (by omega) hwm' hevB1 (hMemStmt_seq_eq (by omega) hwmB1_lt hevB2 hevB3),
    sub_le_of_le (sub_le_chain (sub_le_chain hremB1 hremB2) hremB3) (padCons_step13_cost_le w),
    (hfrB3 dvTmp1 (by decide) (by decide)).trans hmB2_t1,
    (hfrB3 dvTmp2 (by decide) (by decide)).trans hvB2, hvB3,
    fun x hx hnot => (hfrB3 x hx (fun h => hnot (by simp [h]))).trans
      ((hfrB2 x hx (fun h => hnot (by simp [h]))).trans
        (hfrB1 x hx (fun h => hnot (by simp [h]))))⟩

private lemma padCons_htgt4 {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    {I : S1Inst T} {w R A u : ℕ} {Dc wmB3 om' : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {locPtr : ℕ} (h200L : 200 ≤ locPtr)
    (hLocW : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E < 2 ^ w)
    (hwmB3_lt : ∀ x, wmB3 x < 2 ^ w) (hmB3_loc : S1LocMemOK I locPtr wmB3)
    (ip : N.I × Bool) (hmB3_t1 : wmB3 dvTmp1 = (iIdx N ip.1 : ℕ))
    (hmB3_t2 : wmB3 dvTmp2 = ip.2.toNat) {remB3 : ℕ} (hremB3 : 300 ≤ remB3) :
    ∃ wmB4 remB4,
      evalMemStmt w R A u Dc
        (hIfZero (eV dvTmp2)
          (hAssign dvTmp4 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDemSrcOffPtr)))
            (eV dvTmp1))))
          (hAssign dvTmp4 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDemDstOffPtr)))
            (eV dvTmp1)))))
        wmB3 om' remB3 = some (wmB4, om', remB4) ∧
      remB3 - 300 ≤ remB4 ∧ wmB4 dvTmp4 = I.demOff ip.1 ip.2 ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp4 → wmB4 x = wmB3 x) := by
  let nI := Fintype.card N.I
  let ikIdx := (iIdx N ip.1 : ℕ)
  have hik_fin : ikIdx < nI := (iIdx N ip.1).isLt
  have hi_symm : (iIdx N).symm ⟨ikIdx, hik_fin⟩ = ip.1 := (iIdx N).symm_apply_apply ip.1
  obtain ⟨wmZ, remZ, hevZ, hremZ, hwmZ_lt, hfrZ⟩ :=
    hRun_hIfZero (e := eV dvTmp2)
      (sThen := hAssign dvTmp4 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDemSrcOffPtr)))
        (eV dvTmp1))))
      (sElse := hAssign dvTmp4 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDemDstOffPtr)))
        (eV dvTmp1))))
      (om := om') (rem := remB3) (by omega) (by decide) (dv200 h200) hwmB3_lt trivial
      (emit_eV hmB3_t2) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremZ
  have hmZ_loc : S1LocMemOK I locPtr wmZ :=
    s1LocMemOK_of_frame hmB3_loc (hfrZ dvScore0 (by decide)) fun x _ _ => hfrZ x (by omega)
  have hmZ_t1 : wmZ dvTmp1 = ikIdx := (hfrZ dvTmp1 (by decide)).trans hmB3_t1
  cases hep : ip.2
  · rw [hep] at hevZ; simp only [Bool.toNat_false, ↓reduceIte] at hevZ
    obtain ⟨hlP, heP⟩ := hLoadLoc_eval (R := R) (A := A) (Dc := Dc) (off := s1LocDemSrcOffPtr)
      (dvLt h200) (addOffLt (s := s1LocSize) (by omega)) (by omega) hmZ_loc.loc_ptr
      hmZ_loc.demSrcOffP
    have heA : evalHExpr w R A Dc wmZ
        (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDemSrcOffPtr))) (eV dvTmp1)) =
        some (locPtr + s1LocSize + ikIdx) := evalHExpr_add heP (emit_eV hmZ_t1) (by omega)
    have hvE : wmZ (locPtr + s1LocSize + ikIdx) = I.demOff ip.1 false := by
      rw [hmZ_loc.demSrcOff_eq ⟨ikIdx, hik_fin⟩, hi_symm]; simp [S1Inst.demOff]
    obtain ⟨wmB4, remB4, hevB4, hremB4, hvB4, hfrB4⟩ :=
      evalMemStmt_hAssign (dst := dvTmp4)
        (e := eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDemSrcOffPtr))) (eV dvTmp1)))
        (om := om') (rem := remZ) (by omega) (by decide) ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩
        hwmZ_lt ⟨⟨hlP, trivial⟩, _, heA, by omega⟩ ((evalHExpr_load heA).trans (by rw [hvE]))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hremB4
    exact ⟨wmB4, remB4, hevZ.trans hevB4,
      sub_le_of_le (sub_le_chain hremZ hremB4) (by decide), hvB4,
      fun x hx h4 => (hfrB4 x hx h4).trans (hfrZ x hx)⟩
  · rw [hep] at hevZ; simp only [Bool.toNat_true, one_ne_zero, ↓reduceIte] at hevZ
    obtain ⟨hlP, heP⟩ := hLoadLoc_eval (R := R) (A := A) (Dc := Dc) (off := s1LocDemDstOffPtr)
      (dvLt h200) (addOffLt (s := s1LocSize) (by omega)) (by omega) hmZ_loc.loc_ptr
      hmZ_loc.demDstOffP
    have heA : evalHExpr w R A Dc wmZ
        (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDemDstOffPtr))) (eV dvTmp1)) =
        some (locPtr + s1LocSize + nI + ikIdx) := evalHExpr_add heP (emit_eV hmZ_t1) (by omega)
    have hvE : wmZ (locPtr + s1LocSize + nI + ikIdx) = I.demOff ip.1 true := by
      rw [hmZ_loc.demDstOff_eq ⟨ikIdx, hik_fin⟩, hi_symm]; simp [S1Inst.demOff]
    obtain ⟨wmB4, remB4, hevB4, hremB4, hvB4, hfrB4⟩ :=
      evalMemStmt_hAssign (dst := dvTmp4)
        (e := eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDemDstOffPtr))) (eV dvTmp1)))
        (om := om') (rem := remZ) (by omega) (by decide) ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩
        hwmZ_lt ⟨⟨hlP, trivial⟩, _, heA, by omega⟩ ((evalHExpr_load heA).trans (by rw [hvE]))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hremB4
    exact ⟨wmB4, remB4, hevZ.trans hevB4,
      sub_le_of_le (sub_le_chain hremZ hremB4) (by decide), hvB4,
      fun x hx h4 => (hfrB4 x hx h4).trans (hfrZ x hx)⟩

private lemma padCons_htgt6 {w R A u : ℕ} {Dc wmB5 om' : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {aPtr ikIdx aVal : ℕ} (P : Prop) [Decidable P] (ha200 : 200 ≤ aPtr)
    (haW : aPtr + ikIdx < 2 ^ w) (hwmB5_lt : ∀ x, wmB5 x < 2 ^ w)
    (hmB5_t3 : wmB5 dvTmp3 = if P then 1 else 0) (hmB5_ap : wmB5 dvS1APtr = aPtr)
    (hmB5_t1 : wmB5 dvTmp1 = ikIdx) (hmB5_a : wmB5 (aPtr + ikIdx) = aVal)
    {remB5 : ℕ} (hremB5 : 200 ≤ remB5) :
    ∃ wmB6 remB6,
      evalMemStmt w R A u Dc
        (hIfZero (eV dvTmp3) (hAssign dvTmp6 (eC 0))
          (hAssign dvTmp6 (eLoad (eAdd (eV dvS1APtr) (eV dvTmp1)))))
        wmB5 om' remB5 = some (wmB6, om', remB6) ∧
      remB5 - 200 ≤ remB6 ∧ wmB6 dvTmp6 = (if P then aVal else 0) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp6 → wmB6 x = wmB5 x) := by
  obtain ⟨wmZ, remZ, hevZ, hremZ, hwmZ_lt, hfrZ⟩ :=
    hRun_hIfZero (e := eV dvTmp3) (sThen := hAssign dvTmp6 (eC 0))
      (sElse := hAssign dvTmp6 (eLoad (eAdd (eV dvS1APtr) (eV dvTmp1))))
      (om := om') (rem := remB5) (by omega) (by decide) (dv200 h200) hwmB5_lt trivial
      (emit_eV hmB5_t3) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremZ
  by_cases hinc : P
  · rw [if_neg (by simp [hinc])] at hevZ
    have heA : evalHExpr w R A Dc wmZ (eAdd (eV dvS1APtr) (eV dvTmp1)) = some (aPtr + ikIdx) :=
      evalHExpr_add (emit_eV ((hfrZ dvS1APtr (by decide)).trans hmB5_ap))
        (emit_eV ((hfrZ dvTmp1 (by decide)).trans hmB5_t1)) haW
    obtain ⟨wmB6, remB6, hevB6, hremB6, hvB6, hfrB6⟩ :=
      evalMemStmt_hAssign (dst := dvTmp6) (e := eLoad (eAdd (eV dvS1APtr) (eV dvTmp1)))
        (om := om') (rem := remZ) (by omega) (by decide) ⟨(dv200 h200), (dv200 h200)⟩ hwmZ_lt
        ⟨⟨trivial, trivial⟩, _, heA, by omega⟩
        ((evalHExpr_load heA).trans (by rw [(hfrZ _ (by omega)).trans hmB5_a]))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hremB6
    exact ⟨wmB6, remB6, hevZ.trans hevB6,
      sub_le_of_le (sub_le_chain hremZ hremB6) (by decide), by simp [hinc, hvB6],
      fun x hx h6 => (hfrB6 x hx h6).trans (hfrZ x hx)⟩
  · rw [if_pos (by simp [hinc])] at hevZ
    obtain ⟨wmB6, remB6, hevB6, hremB6, hvB6, hfrB6⟩ :=
      evalMemStmt_hAssign (dst := dvTmp6) (e := eC 0) (om := om') (rem := remZ)
        (by omega) (by decide) trivial hwmZ_lt trivial (emit_eC (Nat.two_pow_pos w))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hremB6
    exact ⟨wmB6, remB6, hevZ.trans hevB6,
      sub_le_of_le (sub_le_chain hremZ hremB6) (by decide), by simp [hinc, hvB6],
      fun x hx h6 => (hfrB6 x hx h6).trans (hfrZ x hx)⟩

private lemma padCons_push_cost_le (w p : ℕ) :
    let tbl := fun off => eLoad (eAdd (eV dvTblPtr) (eC off))
    let loc := fun off => eLoad (eAdd (eV dvScore0) (eC off))
    (p + 550 + hExprCost w (eV dvTmp6) + hExprCost w (eAdd (tbl s1OffLibOff) (eC 2)) +
      hExprCost w (eV dvTmp4) + hExprCost w (eUlt (eC 0) (eV dvTmp6)) +
      hExprCost w (eV dvTmp5) + hExprCost w (eUlt (eC 0) (eV dvTmp6))) +
    (p + 250 + hExprCost w (eSub (loc s1LocPadSize) (eV dvTmp6)) +
      hExprCost w (tbl s1OffLibOff) + hExprCost w (eAdd (eV dvTmp5) (eV dvTmp6)) +
      hExprCost w (eUlt (eC 0) (eSub (loc s1LocPadSize) (eV dvTmp6)))) ≤
    2 * p + 2000 := by
  dsimp only [hExprCost]; omega

private lemma padCons_pre6_cost_le (w : ℕ) :
    (((300 * w + 1800) + 300) +
      (hExprCost w (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDOff)))
        (eMul (eAdd (eMul (eC 2) (eV dvTmp1)) (eV dvTmp2))
          (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize))))) + 24)) + 200 ≤
    500 * w + 3200 := by
  dsimp only [hExprCost]; omega

private lemma padCons_tot_cost_le (w p : ℕ) :
    (500 * w + 3200) + (2 * p + 2000) ≤ 2 * p + 600 * w + 6000 := by omega

private lemma padCons_step_push {w R A u : ℕ} {Dc wmB6 om' : ℕ → ℕ} (hw : 4 ≤ w)
    (h200 : 200 ≤ 2 ^ w) {opsPtr opsLen hp0 locPtr basePtr libOff demOff padOff padSize lenK : ℕ}
    (hOps200 : 200 ≤ opsPtr) (hBase200 : 200 ≤ basePtr) (h200L : 200 ≤ locPtr)
    (hDisj : opsPtr + 7 * (opsLen + 2) ≤ hp0) (hHpW : hp0 + 6 < 2 ^ w)
    (hOpsHalf : opsLen + 2 < 2 ^ (w - 1)) (hBaseO : basePtr + s1OffLibOff < opsPtr)
    (hLocO : locPtr + s1LocPadSize < opsPtr) (hLocW : locPtr + s1LocSize < 2 ^ w)
    (hLib2_w : libOff + 2 < 2 ^ w) (hlen_le : lenK ≤ padSize)
    (hPadSz_half : padSize < 2 ^ (w - 1)) (hpo_len_w : padOff + lenK < 2 ^ w)
    (hwmB6_lt : ∀ x, wmB6 x < 2 ^ w) (hOP : wmB6 dvS1OpsPtr = opsPtr)
    (hOL : wmB6 dvS1OpsLen = opsLen) (hHp : wmB6 dvHeap = hp0)
    (hTbl : wmB6 dvTblPtr = basePtr) (hSc0 : wmB6 dvScore0 = locPtr)
    (hLib : wmB6 (basePtr + s1OffLibOff) = libOff)
    (hPadSz : wmB6 (locPtr + s1LocPadSize) = padSize)
    (hT4 : wmB6 dvTmp4 = demOff) (hT5 : wmB6 dvTmp5 = padOff) (hT6 : wmB6 dvTmp6 = lenK)
    {remB6 : ℕ} (hremB6 : 2 * pushOpHdrCost w + 2000 ≤ remB6) :
    let s7 := hPushOp2 (eV dvTmp6) (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eC 2))
      (eV dvTmp4) (eUlt (eC 0) (eV dvTmp6)) (eV dvTmp5) (eUlt (eC 0) (eV dvTmp6))
    let s8 := hPushOp1 (eSub (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize))) (eV dvTmp6))
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eAdd (eV dvTmp5) (eV dvTmp6))
      (eUlt (eC 0) (eSub (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize))) (eV dvTmp6)))
    ∃ wmB8 remB8,
      evalMemStmt w R A u Dc (s7.seq s8) wmB6 om' remB6 = some (wmB8, om', remB8) ∧
      remB6 - (2 * pushOpHdrCost w + 2000) ≤ remB8 ∧
      wmB8 dvS1OpsLen = opsLen + 2 ∧ wmB8 dvHeap = hp0 + 6 ∧
      SymOpMem wmB8 (opsPtr + 7 * opsLen) ((eqRangeCon demOff padOff lenK).shiftTag libOff).toSymOp
        hp0 (hp0 + 4) ∧
      SymOpMem wmB8 (opsPtr + 7 * (opsLen + 1))
        ((zeroRangeCon (padOff + lenK) (padSize - lenK)).shiftTag libOff).toSymOp
        (hp0 + 4) (hp0 + 6) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 14 ≤ x) →
        (x < hp0 ∨ hp0 + 6 ≤ x) → wmB8 x = wmB6 x) := by
  intro s7 s8
  have hpow : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hlen_w : lenK < 2 ^ w := by omega
  have hrem_w : padSize - lenK < 2 ^ w := by omega
  obtain ⟨wmB7, remB7, hevB7, hremB7, hvB7_ol, hvB7_hp, hvB7_0, hvB7_1, hvB7_2, hvB7_3,
      hvB7_4, hvB7_5, hvB7_6, hvB7_p0, hvB7_p1, hvB7_p2, hvB7_p3, hfrB7⟩ :=
    evalMemStmt_hPushOp2 hw hOps200 (by omega) (by omega) (by omega) (om := om') (rem := remB6)
      hwmB6_lt (cE := eV dvTmp6) (tE := eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eC 2))
      (o0E := eV dvTmp4) (s0E := eUlt (eC 0) (eV dvTmp6))
      (o1E := eV dvTmp5) (s1E := eUlt (eC 0) (eV dvTmp6))
      hOP hOL hHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dv200 h200) ⟨⟨(dv200 h200), trivial⟩, trivial⟩ (dv200 h200) ⟨trivial, (dv200 h200)⟩
      (dv200 h200) ⟨trivial, (dv200 h200)⟩
      (fun wm'' h'' => ⟨trivial, emit_eV ((h'' dvTmp6 (by decide) (by decide)).trans hT6)⟩)
      (fun wm'' h'' => by
        obtain ⟨hlL, heL⟩ := hLoadTbl_eval (R := R) (A := A) (Dc := Dc) (dvLt h200) (by omega)
          (by omega) ((h'' dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)).trans
            hTbl) ((h'' _ (by omega) (by dsimp only [dvTmp7]; omega)
              (Or.inl (by omega))).trans hLib)
        exact ⟨⟨hlL, trivial⟩, evalHExpr_add heL (emit_eC (by omega)) hLib2_w⟩)
      (fun wm'' h'' => ⟨trivial, emit_eV ((h'' dvTmp4 (by decide) (by decide)
        (by dsimp only [dvTmp4]; omega) (by dsimp only [dvTmp4]; omega)).trans hT4)⟩)
      (fun wm'' h'' => ⟨⟨trivial, trivial⟩, (hExpr_ult_eq (emit_eC (by omega))
        (emit_eV ((h'' dvTmp6 (by decide) (by decide) (by dsimp only [dvTmp6]; omega)
          (by dsimp only [dvTmp6]; omega)).trans hT6))).trans (congrArg some (ult_zero_eq lenK))⟩)
      (fun wm'' h'' => ⟨trivial, emit_eV ((h'' dvTmp5 (by decide) (by decide)
        (by dsimp only [dvTmp5]; omega) (by dsimp only [dvTmp5]; omega)).trans hT5)⟩)
      (fun wm'' h'' => ⟨⟨trivial, trivial⟩, (hExpr_ult_eq (emit_eC (by omega))
        (emit_eV ((h'' dvTmp6 (by decide) (by decide) (by dsimp only [dvTmp6]; omega)
          (by dsimp only [dvTmp6]; omega)).trans hT6))).trans (congrArg some (ult_zero_eq lenK))⟩)
      hlen_w hLib2_w (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremB7
  have hwmB7_lt := (evalMemStmt_props w R A u Dc (by omega) remB6 _ wmB6 om' wmB7 om' remB7 hevB7
    hwmB6_lt).2
  have hfrB7_out : ∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 4 ≤ x) → wmB7 x = wmB6 x := hfrB7
  have h7_dv : ∀ d, 32 ≤ d → d < 200 → d ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      wmB7 d = wmB6 d := fun d h1 h2 hn => hfrB7_out d h1 hn (Or.inl (by omega)) (Or.inl (by omega))
  have h7_sc : wmB7 dvScore0 = locPtr :=
    (h7_dv dvScore0 (by decide) (by decide) (by decide)).trans hSc0
  have h7_tb : wmB7 dvTblPtr = basePtr :=
    (h7_dv dvTblPtr (by decide) (by decide) (by decide)).trans hTbl
  have h7_t5 : wmB7 dvTmp5 = padOff := (h7_dv dvTmp5 (by decide) (by decide) (by decide)).trans hT5
  have h7_t6 : wmB7 dvTmp6 = lenK := (h7_dv dvTmp6 (by decide) (by decide) (by decide)).trans hT6
  have h7_ps : wmB7 (locPtr + s1LocPadSize) = padSize :=
    (hfrB7_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))).trans hPadSz
  have h7_lb : wmB7 (basePtr + s1OffLibOff) = libOff :=
    (hfrB7_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))).trans hLib
  obtain ⟨wmB8, remB8, hevB8, hremB8, hvB8_ol, hvB8_hp, hvB8_0, hvB8_1, hvB8_2, hvB8_3,
      hvB8_4, hvB8_5, hvB8_6, hvB8_p0, hvB8_p1, hfrB8⟩ :=
    evalMemStmt_hPushOp1 hw hOps200 (by omega) (by omega) (by omega) (om := om') (rem := remB7)
      hwmB7_lt (cE := eSub (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize))) (eV dvTmp6))
      (tE := eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff)))
      (o0E := eAdd (eV dvTmp5) (eV dvTmp6))
      (s0E := eUlt (eC 0) (eSub (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize))) (eV dvTmp6)))
      ((h7_dv dvS1OpsPtr (by decide) (by decide) (by decide)).trans hOP) hvB7_ol hvB7_hp
      (by decide) (by decide) (by decide) (by decide)
      ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩ ⟨(dv200 h200), trivial⟩
      ⟨(dv200 h200), (dv200 h200)⟩ ⟨trivial, ⟨⟨(dv200 h200), trivial⟩, (dv200 h200)⟩⟩
      (fun wm'' h'' => by
        obtain ⟨hlP, heP⟩ := hLoadLoc_eval (R := R) (A := A) (Dc := Dc) (off := s1LocPadSize)
          (dvLt h200) (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by omega)
          ((h'' dvScore0 (by decide) (by decide)).trans h7_sc)
          ((h'' _ (by omega) (by dsimp only [dvTmp7]; omega)).trans h7_ps)
        exact ⟨⟨hlP, trivial⟩, hExpr_sub_eq heP
          (emit_eV ((h'' dvTmp6 (by decide) (by decide)).trans h7_t6)) hlen_le (by omega)⟩)
      (fun wm'' h'' => hLoadTbl_eval (R := R) (A := A) (Dc := Dc) (dvLt h200) (by omega) (by omega)
        ((h'' dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)).trans h7_tb)
        ((h'' _ (by omega) (by dsimp only [dvTmp7]; omega) (Or.inl (by omega))).trans h7_lb))
      (fun wm'' h'' => ⟨⟨trivial, trivial⟩, evalHExpr_add
        (emit_eV ((h'' dvTmp5 (by decide) (by decide)
          (by dsimp only [dvTmp5]; omega) (by dsimp only [dvTmp5]; omega)).trans h7_t5))
        (emit_eV ((h'' dvTmp6 (by decide) (by decide)
          (by dsimp only [dvTmp6]; omega) (by dsimp only [dvTmp6]; omega)).trans h7_t6)) hpo_len_w⟩)
      (fun wm'' h'' => by
        obtain ⟨hlP, heP⟩ := hLoadLoc_eval (R := R) (A := A) (Dc := Dc) (off := s1LocPadSize)
          (dvLt h200) (addOffLt (s := s1LocSize) (le_of_lt hLocW)) (by omega)
          ((h'' dvScore0 (by decide) (by decide) (by dsimp only [dvScore0]; omega)
            (by dsimp only [dvScore0]; omega)).trans h7_sc)
          ((h'' _ (by omega) (not_mem_of_200 (by decide) (by omega))
            (Or.inl (by omega)) (by omega)).trans h7_ps)
        exact ⟨⟨trivial, ⟨hlP, trivial⟩⟩, (hExpr_ult_eq (emit_eC (by omega))
          (hExpr_sub_eq heP (emit_eV ((h'' dvTmp6 (by decide) (by decide)
            (by dsimp only [dvTmp6]; omega) (by dsimp only [dvTmp6]; omega)).trans h7_t6))
            hlen_le (by omega))).trans (congrArg some (ult_zero_eq (padSize - lenK)))⟩)
      hrem_w (by omega) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremB8
  have hkeepA_hdr : ∀ x, opsPtr + 7 * opsLen ≤ x → x < opsPtr + 7 * opsLen + 7 →
      wmB8 x = wmB7 x := fun x h1 h2 => hfrB8 x (by omega)
    (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have hkeepA_arg : ∀ x, hp0 ≤ x → x < hp0 + 4 → wmB8 x = wmB7 x := fun x h1 h2 =>
    hfrB8 x (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inr (by omega)) (Or.inl (by omega))
  refine ⟨wmB8, remB8, hMemStmt_seq_eq (by omega) hwmB6_lt hevB7 hevB8,
    sub_le_of_le (sub_le_chain hremB7 hremB8) (padCons_push_cost_le w (pushOpHdrCost w)),
    hvB8_ol, hvB8_hp, ?_, ?_, fun x hx hnot hdo hdh =>
      (hfrB8 x hx hnot (by omega) (by omega)).trans (hfrB7_out x hx hnot (by omega) (by omega))⟩
  · dsimp only [FCon.toSymOp, FCon.shiftTag, eqRangeCon, SymOpMem]
    refine ⟨rfl, (hkeepA_hdr _ (by omega) (by omega)).trans hvB7_0,
      (hkeepA_hdr _ (by omega) (by omega)).trans hvB7_1,
      (hkeepA_hdr _ (by omega) (by omega)).trans hvB7_2,
      by rw [(hkeepA_hdr _ (by omega) (by omega)).trans hvB7_3, add_comm],
      (hkeepA_hdr _ (by omega) (by omega)).trans hvB7_4,
      (hkeepA_hdr _ (by omega) (by omega)).trans hvB7_5,
      by rw [(hkeepA_hdr _ (by omega) (by omega)).trans hvB7_6],
      by rw [(hkeepA_hdr _ (by omega) (by omega)).trans hvB7_6]
         simp only [List.length_ofFn]; omega,
      fun j => ?_⟩
    rcases j with ⟨j, hj⟩; have hj2 : j < 2 := by simpa using hj
    rw [(hkeepA_hdr _ (by omega) (by omega)).trans hvB7_6]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simpa using ⟨(hkeepA_arg _ (by omega) (by omega)).trans hvB7_p0,
        (hkeepA_arg _ (by omega) (by omega)).trans hvB7_p1⟩
    · simpa using ⟨(hkeepA_arg _ (by omega) (by omega)).trans hvB7_p2,
        (hkeepA_arg _ (by omega) (by omega)).trans hvB7_p3⟩
  · dsimp only [FCon.toSymOp, FCon.shiftTag, zeroRangeCon, SymOpMem]
    refine ⟨rfl, hvB8_0, hvB8_1, hvB8_2, by rw [hvB8_3]; omega, hvB8_4, hvB8_5,
      by rw [hvB8_6], by rw [hvB8_6]; simp only [List.length_ofFn]; omega, fun j => ?_⟩
    have hj0 : j.val = 0 := by have := j.isLt; simp at this; omega
    rw [hvB8_6]; simp only [hj0, mul_zero, add_zero]; exact ⟨hvB8_p0, hvB8_p1⟩

private lemma padCons_step_cost_le (w p : ℕ) :
    (((((300 * w + 1800) + 300) +
      (hExprCost w (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDOff)))
        (eMul (eAdd (eMul (eC 2) (eV dvTmp1)) (eV dvTmp2))
          (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize))))) + 24)) +
      200) +
      (p + 550 + hExprCost w (eV dvTmp6) +
        hExprCost w (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eC 2)) +
        hExprCost w (eV dvTmp4) + hExprCost w (eUlt (eC 0) (eV dvTmp6)) +
        hExprCost w (eV dvTmp5) + hExprCost w (eUlt (eC 0) (eV dvTmp6)))) +
      (p + 250 + hExprCost w (eSub (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize))) (eV dvTmp6)) +
        hExprCost w (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) +
        hExprCost w (eAdd (eV dvTmp5) (eV dvTmp6)) +
        hExprCost w (eUlt (eC 0) (eSub (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize)))
          (eV dvTmp6)))) ≤
    2 * p + 600 * w + 6000 := by
  dsimp only [hExprCost]; omega

lemma evalMemStmt_hS1EmitPadConsAll {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr aPtr locPtr opsPtr opsLen hp0 maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocOps : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ opsPtr)
    (hOpsDisj : opsPtr + 7 * (opsLen + 4 * Fintype.card N.I) ≤ hp0) (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + 12 * Fintype.card N.I < 2 ^ w)
    (hOpsHalf : opsLen + 4 * Fintype.card N.I < 2 ^ (w - 1))
    (h2IHalf : 2 * Fintype.card N.I < 2 ^ (w - 1))
    (haW : aPtr + Fintype.card N.I < 2 ^ w)
    (haDisj : aPtr + Fintype.card N.I ≤ opsPtr ∨ hp0 + 12 * Fintype.card N.I ≤ aPtr)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (hAP : wm dvS1APtr = aPtr)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V)) (hVt : wm dvS1Vert = v.val)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    (hLoc : S1LocMemOK
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) } locPtr wm)
    {rem : ℕ} (hrem : s1EmitPadConsCost (Fintype.card N.I) w ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let ops := I.padConsAll.map fun C => (C.shiftTag libOff).toSymOp
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1EmitPadConsAll wm om rem = some (wm', om, rem') ∧
      rem - s1EmitPadConsCost (Fintype.card N.I) w ≤ rem' ∧
      wm' dvS1OpsLen = opsLen + 4 * Fintype.card N.I ∧
      wm' dvHeap = hp0 + 12 * Fintype.card N.I ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (hp0 + 12 * Fintype.card N.I) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6,
        dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 * (4 * Fintype.card N.I) ≤ x) →
        (x < hp0 ∨ hp0 + 12 * Fintype.card N.I ≤ x) → wm' x = wm x) := by
  intro I ops
  let nI := Fintype.card N.I; let nE := Fintype.card N.E
  let vv := (Fintype.equivFin N.V).symm v
  let padOrd := (Finset.univ : Finset (N.I × Bool)).toList
  have hBody := s1BodyMemOK_of hS1
  have hlPO : padOrd.length = 2 * nI := (s1StaticBody_lengths_and_ptrs S E basePtr).2.2
  have h200 : 200 ≤ 2 ^ w := by omega
  have hHalf_w : ∀ x, x < 2 ^ (w - 1) → x < 2 ^ w := fun x hx => by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by calc 2 < 2 ^ 4 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hnI_w : nI < 2 ^ (w - 1) := by have := hEO.small_lt; omega
  have hnVI_half : Fintype.card N.V * nI < 2 ^ (w - 1) := by
    have h1 := hBody.demInc_ge; have h2 := hBody.demInc_le
    have hpow : 2 * 2 ^ (w - 1) = 2 ^ w := by
      have : w = (w - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    dsimp only [nI] at h1 h2 ⊢; omega
  have hBaseW : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w := by omega
  have hLocW : locPtr + s1LocSize + 2 * nI + 2 * nE < 2 ^ w := by omega
  have h200L : 200 ≤ locPtr := by omega
  have hCap : I.total + 64 < 2 ^ (w - 1) :=
    (s1Inst_total_le_cap S E a haLe valS valSep hAdm vv hwc).trans_lt hEO.tot_half
  have hLib2_w : libOff + 2 < 2 ^ w := by
    have := hEO.libOff_lt; have h0 : 3 ≤ S1Inst.tagRec E.P := by
      dsimp only [S1Inst.tagRec, S1Inst.tagCnt, S1Inst.tagPay, S1Inst.tagSel, basicLib,
        List.length_cons, List.length_nil]; omega
    omega
  have hHdrLe : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hHdr : ∀ (wm' : ℕ → ℕ) (off val : ℕ), off < s1HdrSize →
      wm' dvTblPtr = basePtr → wm' (basePtr + off) = val →
      (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some val :=
    fun _ _ _ ho ht hv => hLoadTbl_eval (lt_of_lt_of_le ho (by decide : s1HdrSize ≤ 200) |>.trans_le
      h200) (by omega) (by omega) ht hv
  have hBaseDisj : ∀ off, off < s1HdrSize → basePtr + off < opsPtr :=
    fun _ _ => by omega
  have hLocDisj : ∀ off, off < s1LocSize → locPtr + off < opsPtr :=
    fun _ _ => by omega
  let keptPD : List ℕ :=
    [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvAcc2,
      dvS1OpsLen, dvHeap]
  let prefOps : ℕ → List SymOp := fun k =>
    ((padOrd.take k).flatMap fun p => I.padCons p.1 p.2).map fun C =>
      (C.shiftTag libOff).toSymOp
  let InvPD : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ 2 * nI ∧ wm' dvIBnd = 2 * nI ∧ wm' dvI = 2 * nI - n ∧
    wm' dvS1OpsLen = opsLen + 2 * (2 * nI - n) ∧ wm' dvHeap = hp0 + 6 * (2 * nI - n) ∧
    SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 (hp0 + 6 * (2 * nI - n)) (prefOps (2 * nI - n)) ∧
    (∀ x, 32 ≤ x → x ∉ keptPD →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 * (4 * nI) ≤ x) →
      (x < hp0 ∨ hp0 + 12 * nI ≤ x) → wm' x = wm x)
  have hInvPD_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvPD n w1 → InvPD n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, hol, hhp, hops_m, hoth⟩
    refine ⟨hn, (heq dvIBnd (by decide)).symm.trans hb, (heq dvI (by decide)).symm.trans hi,
      (heq dvS1OpsLen (by decide)).symm.trans hol, (heq dvHeap (by decide)).symm.trans hhp,
      symOpsMem_frame hops_m (fun x _ _ => (heq x (by omega)).symm)
        (fun x _ _ => (heq x (by omega)).symm),
      fun x hx hnot hdo hdh => (heq x hx).symm.trans (hoth x hx hnot hdo hdh)⟩
  have hInvPD_init : ∀ w1, (∀ x, 32 ≤ x → w1 x =
      Function.update (Function.update wm dvI 0) dvIBnd (2 * nI) x) → InvPD (2 * nI - 0) w1 := by
    intro w1 h1
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, fun x hx hnot _ _ => ?_⟩
    · rw [h1 dvIBnd (by decide), Function.update_self]
    · rw [h1 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [h1 dvS1OpsLen (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hOL]; simp
    · rw [h1 dvHeap (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hHp]; simp
    · simpa [prefOps] using symOpsMem_nil w1 (opsPtr + 7 * opsLen) hp0 (hp0 + 0)
    · have hnb : x ≠ dvIBnd := fun h => hnot (by simp [keptPD, h])
      have hni : x ≠ dvI := fun h => hnot (by simp [keptPD, h])
      rw [h1 x hx, Function.update_of_ne hnb, Function.update_of_ne hni]
  have hInvPD_lo : ∀ n w', InvPD n w' → w' dvIBnd = 2 * nI ∧ w' dvI = 2 * nI - n ∧
      (0 < n → w' dvI < 2 * nI) := fun n w' ⟨hn, hb, hi, _, _, _, _⟩ =>
    ⟨hb, hi, fun h0 => by omega⟩
  have hStepPD : ∀ n wm' om' rem', 0 < n → InvPD n wm' → (∀ x, wm' x < 2 ^ w) →
      2 * pushOpHdrCost w + 600 * w + 6000 ≤ rem' →
      ∃ wmB omB remB,
        evalMemStmt w R A u Dc
          (mSeqList
            [ hAssign dvTmp1 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdPtr)))
                (eMul (eC 2) (eV dvI)))),
              hAssign dvTmp2 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdPtr)))
                (eAdd (eMul (eC 2) (eV dvI)) (eC 1)))),
              hAssign dvTmp3
                (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffDemIncPtr)))
                  (eAdd (eMul (eC 2) (eAdd (eMul (eV dvS1Vert)
                      (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))) (eV dvTmp1))) (eV dvTmp2)))),
              hIfZero (eV dvTmp2)
                (hAssign dvTmp4 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDemSrcOffPtr)))
                  (eV dvTmp1))))
                (hAssign dvTmp4 (eLoad (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDemDstOffPtr)))
                  (eV dvTmp1)))),
              hAssign dvTmp5
                (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDOff)))
                  (eMul (eAdd (eMul (eC 2) (eV dvTmp1)) (eV dvTmp2))
                    (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize))))),
              hIfZero (eV dvTmp3)
                (hAssign dvTmp6 (eC 0))
                (hAssign dvTmp6 (eLoad (eAdd (eV dvS1APtr) (eV dvTmp1)))),
              hPushOp2 (eV dvTmp6) (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eC 2))
                (eV dvTmp4) (eUlt (eC 0) (eV dvTmp6))
                (eV dvTmp5) (eUlt (eC 0) (eV dvTmp6)),
              hPushOp1 (eSub (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize))) (eV dvTmp6))
                (eLoad (eAdd (eV dvTblPtr) (eC s1OffLibOff))) (eAdd (eV dvTmp5) (eV dvTmp6))
                (eUlt (eC 0) (eSub (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize)))
                  (eV dvTmp6))) ])
          wm' om' rem' = some (wmB, omB, remB) ∧
        rem' - (2 * pushOpHdrCost w + 600 * w + 6000) ≤ remB ∧ wmB dvI = wm' dvI ∧
        wmB dvIBnd = wm' dvIBnd ∧ InvPD (n - 1) (Function.update wmB dvI (wm' dvI + 1)) := by
    intro n wm' om' rem' hn ⟨hn_le, hb', hi', hol', hhp', hops', hoth'⟩ hwm' hrem'
    let k := 2 * nI - n
    have hk_lt : k < 2 * nI := by omega
    have hkept_out : ∀ x, 32 ≤ x → x ∉ keptPD → (x < opsPtr + 7 * opsLen ∨
        opsPtr + 7 * opsLen + 7 * (4 * nI) ≤ x) → (x < hp0 ∨ hp0 + 12 * nI ≤ x) →
        wm' x = wm x := hoth'
    have hm'_tbl : wm' dvTblPtr = basePtr :=
      (hkept_out dvTblPtr (by decide) (by decide) (by dsimp only [dvTblPtr]; omega)
        (by dsimp only [dvTblPtr]; omega)).trans hTbl
    have hm'_op : wm' dvS1OpsPtr = opsPtr :=
      (hkept_out dvS1OpsPtr (by decide) (by decide) (by dsimp only [dvS1OpsPtr]; omega)
        (by dsimp only [dvS1OpsPtr]; omega)).trans hOP
    have hm'_vt : wm' dvS1Vert = v.val :=
      (hkept_out dvS1Vert (by decide) (by decide) (by dsimp only [dvS1Vert]; omega)
        (by dsimp only [dvS1Vert]; omega)).trans hVt
    have hm'_ap : wm' dvS1APtr = aPtr :=
      (hkept_out dvS1APtr (by decide) (by decide) (by dsimp only [dvS1APtr]; omega)
        (by dsimp only [dvS1APtr]; omega)).trans hAP
    have hm'_loc : S1LocMemOK I locPtr wm' :=
      s1LocMemOK_of_frame hLoc
        (hkept_out dvScore0 (by decide) (by decide) (by dsimp only [dvScore0]; omega)
          (by dsimp only [dvScore0]; omega))
        fun x hx1 hx2 => hkept_out x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inl (by omega)) (Or.inl (by omega))
    let poP := wm (basePtr + s1OffPadOrdPtr)
    have hpo_ge : 200 ≤ poP := by have := hBody.padOrd_ge; omega
    have hpo_le : poP + 2 * k + 1 < 2 ^ w := by have := hBody.padOrd_le; omega
    have hpoP_ops : basePtr + s1OffPadOrdPtr < opsPtr := hBaseDisj s1OffPadOrdPtr (by decide)
    obtain ⟨hl_poP, he_poP⟩ := hHdr wm' s1OffPadOrdPtr poP (by decide) hm'_tbl
      (hkept_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)))
    let ip := padOrd[k]'(by rw [hlPO]; exact hk_lt)
    let ikIdx := (iIdx N ip.1 : ℕ)
    have hik_fin : ikIdx < nI := (iIdx N ip.1).isLt
    have hi_symm : (iIdx N).symm ⟨ikIdx, hik_fin⟩ = ip.1 := by
      have h1 : (⟨ikIdx, hik_fin⟩ : Fin nI) = iIdx N ip.1 := Fin.ext rfl
      rw [h1, Equiv.symm_apply_apply]
    have hval_k := hBody.padOrd_val ⟨k, hk_lt⟩
    have hpo_ops : poP + 2 * k + 1 < opsPtr := by have := hBody.padOrd_le; omega
    have hm'_ik : wm' (poP + 2 * k) = ikIdx :=
      (hkept_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))).trans hval_k.1
    have hm'_sk : wm' (poP + 2 * k + 1) = ip.2.toNat :=
      (hkept_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))).trans hval_k.2
    let diP := wm (basePtr + s1OffDemIncPtr)
    have hdi_ge : 200 ≤ diP := by have := hBody.demInc_ge; omega
    have hvnI_lt : v.val * nI + ikIdx < Fintype.card N.V * nI := by
      have hv1 := Nat.mul_le_mul_right nI v.isLt; rw [Nat.add_one_mul] at hv1; omega
    have hdi_ops : diP + 2 * (v.val * nI + ikIdx) + ip.2.toNat < opsPtr := by
      have h2 := hBody.demInc_le; have : ip.2.toNat ≤ 1 := by cases ip.2 <;> decide
      dsimp only [nI] at hvnI_lt h2 ⊢; omega
    have hm'_di : wm' (diP + 2 * (v.val * nI + ikIdx) + ip.2.toNat) =
        (if I.demInc ip.1 ip.2 then 1 else 0) := by
      rw [hkept_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))]
      have hd := hBody.demInc_val v ⟨ikIdx, hik_fin⟩
      rw [hi_symm] at hd
      cases ip.2
      · simp only [Bool.toNat_false, add_zero, S1Inst.demInc]; exact hd.1
      · simp only [Bool.toNat_true, S1Inst.demInc, ↓reduceIte]; exact hd.2
    have hdiP_ops : basePtr + s1OffDemIncPtr < opsPtr := hBaseDisj s1OffDemIncPtr (by decide)
    have hnIP_ops : basePtr + s1OffNI < opsPtr := hBaseDisj s1OffNI (by decide)
    obtain ⟨wmB3, remB3, hev13, hremB3, hmB3_t1, hmB3_t2, hvB3, hkeep3⟩ :=
      padCons_step13 hw h200 hBase200 (fun _ _ => by omega) hpo_ge hpo_le (by omega) hdi_ge
        (by omega) (lt_trans hvnI_lt hnVI_half) hnI_w hwm' hm'_tbl hm'_vt hi'
        (hkept_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)))
        hm'_ik hm'_sk
        (hkept_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)))
        ((hkept_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inl (by omega)) (Or.inl (by omega))).trans hS1.hdr_nI)
        hm'_di (om' := om') (rem' := rem') (by omega)
    have hwmB3_lt := (evalMemStmt_props w R A u Dc (by omega) rem' _ wm' om' wmB3 om' remB3
      hev13 hwm').2
    have hmB3_loc : S1LocMemOK I locPtr wmB3 :=
      s1LocMemOK_of_frame hm'_loc (hkeep3 dvScore0 (by decide) (by decide)) fun x hx1 hx2 =>
        hkeep3 x (by omega) (not_mem_of_200 (by decide) (by omega))
    obtain ⟨wmB4, remB4, hevB4, hremB4, hvB4, hfrB4⟩ :=
      padCons_htgt4 hw h200 h200L hLocW hwmB3_lt hmB3_loc ip hmB3_t1 hmB3_t2
        (om' := om') (remB3 := remB3) (by omega)
    have hwmB4_lt := (evalMemStmt_props w R A u Dc (by omega) remB3 _ wmB3 om' wmB4 om' remB4
      hevB4 hwmB3_lt).2
    have hmB4_loc : S1LocMemOK I locPtr wmB4 :=
      s1LocMemOK_of_frame hmB3_loc (hfrB4 dvScore0 (by decide) (by decide)) fun x hx1 _ =>
        hfrB4 x (by omega) (by dsimp only [dvTmp4]; omega)
    have hmB4_t1 : wmB4 dvTmp1 = ikIdx := (hfrB4 dvTmp1 (by decide) (by decide)).trans hmB3_t1
    have hmB4_t2 : wmB4 dvTmp2 = ip.2.toNat := (hfrB4 dvTmp2 (by decide) (by decide)).trans hmB3_t2
    have hPad_le : I.padSize ≤ I.total := by
      have : 1 ≤ nI := Nat.lt_of_le_of_lt (Nat.zero_le _) hik_fin
      have : I.padSize ≤ 2 * nI * I.padSize := Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.nI, nI] at this ⊢; omega
    have hPadSz_half : I.padSize < 2 ^ (w - 1) := by omega
    have h2ik_lt : 2 * ikIdx + ip.2.toNat < 2 * nI := by cases ip.2 <;> simp <;> omega
    have hblk_w : (2 * ikIdx + ip.2.toNat) * I.padSize < 2 ^ w := by
      have h1 : (2 * ikIdx + ip.2.toNat) * I.padSize ≤ 2 * nI * I.padSize :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 * nI * I.padSize ≤ I.total :=
        by dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.nI, nI]; omega
      exact hHalf_w _ (by omega)
    have hpadOff_w : I.padOff ip.1 ip.2 < 2 ^ w := by
      have h1 : (2 * ikIdx + ip.2.toNat) * I.padSize ≤ 2 * nI * I.padSize :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : I.dOff + 2 * nI * I.padSize ≤ I.total :=
        by dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.nI, nI]; omega
      dsimp only [S1Inst.padOff, ikIdx] at h1 ⊢
      exact hHalf_w _ (by omega)
    obtain ⟨hl_dO, he_dO⟩ := hLoadLoc_eval (off := s1LocDOff) (dvLt h200) (addOffLt (s := s1LocSize)
      (by omega))
      (by omega) hmB4_loc.loc_ptr
      hmB4_loc.dOff_eq
    obtain ⟨hl_pSz, he_pSz⟩ := hLoadLoc_eval (off := s1LocPadSize) (dvLt h200) (addOffLt (s
      := s1LocSize) (by omega))
      (by omega) hmB4_loc.loc_ptr
      hmB4_loc.padSize_eq
    have heB5 : evalHExpr w R A Dc wmB4
        (eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDOff)))
          (eMul (eAdd (eMul (eC 2) (eV dvTmp1)) (eV dvTmp2))
            (eLoad (eAdd (eV dvScore0) (eC s1LocPadSize))))) = some (I.padOff ip.1 ip.2) := by
      change _ = some (I.dOff + (2 * ikIdx + ip.2.toNat) * I.padSize)
      exact evalHExpr_add he_dO (evalHExpr_mul (evalHExpr_add (evalHExpr_mul
        (by simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h2_w]) (by simp [evalHExpr, hmB4_t1])
        (by omega) (by omega)) (by simp [evalHExpr, hmB4_t2]) (by omega))
        he_pSz hblk_w hPadSz_half) hpadOff_w
    obtain ⟨wmB5, remB5, hevB5, hremB5, hvB5, hfrB5⟩ :=
      evalMemStmt_hAssign (dst := dvTmp5) (e := eAdd (eLoad (eAdd (eV dvScore0) (eC s1LocDOff)))
        (eMul (eAdd (eMul (eC 2) (eV dvTmp1)) (eV dvTmp2)) (eLoad (eAdd (eV dvScore0) (eC
        s1LocPadSize))))) (om := om') (rem := remB4) (by omega) (by decide)
        ⟨⟨(dv200 h200), trivial⟩, ⟨⟨⟨trivial, (dv200 h200)⟩,
          (dv200 h200)⟩, ⟨(dv200 h200), trivial⟩⟩⟩ hwmB4_lt
        ⟨hl_dO, ⟨⟨⟨trivial, trivial⟩, trivial⟩, hl_pSz⟩⟩ heB5
        (show hExprCost w _ + 24 ≤ remB4 by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hremB5
    have hwmB5_lt := (evalMemStmt_props w R A u Dc (by omega) remB4 _ wmB4 om' wmB5 om' remB5
      hevB5 hwmB4_lt).2
    let lenK := if I.demInc ip.1 ip.2 then a ip.1 else 0
    have hlen_le_pad : lenK ≤ I.padSize := by
      dsimp only [lenK]
      split_ifs with h
      · have h1 : a ip.1 ≤ detDepth E.T a * E.T.d_vec (detGI E.T a) ip.1 := detGI_spec E.T a ip.1
        have h2 : E.T.d_vec (detGI E.T a) ip.1 ≤ E.P.W.dm := E.P.hW.2.2 _ _
        have h3 : detDepth E.T a * E.T.d_vec (detGI E.T a) ip.1 ≤ detDepth E.T a * E.P.W.dm :=
          Nat.mul_le_mul_left _ h2
        have h4 : detDepth E.T a * E.P.W.dm ≤ (detDepth E.T a + 1) * E.P.W.dm :=
          Nat.mul_le_mul_right _ (by omega)
        exact le_trans h1 (le_trans h3 h4)
      · exact Nat.zero_le _
    have hlen_w : lenK < 2 ^ w :=
      hHalf_w _ (lt_of_le_of_lt (le_trans hlen_le_pad hPad_le) (by omega))
    have hmB5_t3 : wmB5 dvTmp3 = if I.demInc ip.1 ip.2 then 1 else 0 :=
      (hfrB5 dvTmp3 (by decide) (by decide)).trans ((hfrB4 dvTmp3 (by decide) (by decide)).trans
        hvB3)
    have hmB5_ap : wmB5 dvS1APtr = aPtr :=
      (hfrB5 dvS1APtr (by decide) (by decide)).trans ((hfrB4 dvS1APtr (by decide)
        (by decide)).trans ((hkeep3 dvS1APtr (by decide) (by decide)).trans hm'_ap))
    have ha_disj_o : aPtr + ikIdx < opsPtr + 7 * opsLen ∨
        opsPtr + 7 * opsLen + 7 * (4 * nI) ≤ aPtr + ikIdx :=
      haDisj.imp (fun h => by dsimp only [nI] at hik_fin ⊢; omega)
        (fun h => by dsimp only [nI] at hik_fin ⊢; omega)
    have ha_disj_h : aPtr + ikIdx < hp0 ∨ hp0 + 12 * nI ≤ aPtr + ikIdx :=
      haDisj.imp (fun h => by dsimp only [nI] at hik_fin ⊢; omega)
        (fun h => by dsimp only [nI] at hik_fin ⊢; omega)
    have hmB5_a : wmB5 (aPtr + ikIdx) = a ip.1 := by
      have hk : wmB5 (aPtr + ikIdx) = wm (aPtr + ikIdx) :=
        (hfrB5 _ (by omega) (by dsimp only [dvTmp5]; omega)).trans ((hfrB4 _ (by omega)
          (by dsimp only [dvTmp4]; omega)).trans ((hkeep3 _ (by omega)
            (not_mem_of_200 (by decide) (by omega))).trans (hkept_out _ (by omega)
              (not_mem_of_200 (by decide) (by omega)) ha_disj_o ha_disj_h)))
      rw [hk, ha ⟨ikIdx, hik_fin⟩, hi_symm]
    obtain ⟨wmB6, remB6, hevB6, hremB6, hvB6, hfrB6⟩ :=
      padCons_htgt6 hw h200 (I.demInc ip.1 ip.2) ha200 (by omega) hwmB5_lt hmB5_t3 hmB5_ap
        ((hfrB5 dvTmp1 (by decide) (by decide)).trans hmB4_t1) hmB5_a
        (om' := om') (remB5 := remB5) (by omega)
    have hwmB6_lt := (evalMemStmt_props w R A u Dc (by omega) remB5 _ wmB5 om' wmB6 om' remB6
      hevB6 hwmB5_lt).2
    have hkeep6 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6] →
        wmB6 x = wm' x := fun x hx hnot =>
      (hfrB6 x hx (fun h => hnot (by simp [h]))).trans
        ((hfrB5 x hx (fun h => hnot (by simp [h]))).trans
          ((hfrB4 x hx (fun h => hnot (by simp [h]))).trans
            (hkeep3 x hx (fun h => hnot (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with h | h | h <;> simp [h])))))
    have hmB6_tbl : wmB6 dvTblPtr = basePtr :=
      (hkeep6 dvTblPtr (by decide) (by decide)).trans hm'_tbl
    have hmB6_t4 : wmB6 dvTmp4 = I.demOff ip.1 ip.2 :=
      (hfrB6 dvTmp4 (by decide) (by decide)).trans ((hfrB5 dvTmp4 (by decide) (by decide)).trans
        hvB4)
    have hmB6_t5 : wmB6 dvTmp5 = I.padOff ip.1 ip.2 :=
      (hfrB6 dvTmp5 (by decide) (by decide)).trans hvB5
    have hpo_len_w : I.padOff ip.1 ip.2 + lenK < 2 ^ w := by
      have h1 : (2 * ikIdx + ip.2.toNat + 1) * I.padSize ≤ 2 * nI * I.padSize :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : I.dOff + 2 * nI * I.padSize ≤ I.total :=
        by dsimp only [S1Inst.total, S1Inst.zOff, S1Inst.nI, nI]; omega
      dsimp only [S1Inst.padOff, ikIdx] at h1 ⊢; rw [Nat.add_one_mul] at h1
      exact hHalf_w _ (by omega)
    have hlib_ops6 : basePtr + s1OffLibOff < opsPtr := hBaseDisj s1OffLibOff (by decide)
    have hps_ops6 : locPtr + s1LocPadSize < opsPtr := hLocDisj s1LocPadSize (by decide)
    have hremB6' : rem' - (500 * w + 3200) ≤ remB6 := sub_le_of_le
      (sub_le_chain (sub_le_chain (sub_le_chain hremB3 hremB4) hremB5) hremB6)
      (padCons_pre6_cost_le w)
    obtain ⟨wmB8, remB8, hev78, hrem78, hvB8_ol, hvB8_hp, hopA0, hopB0, hfrB78⟩ :=
      padCons_step_push hw h200 hOps200 hBase200 h200L (by omega) (by omega) (by omega)
        hlib_ops6 hps_ops6 (by omega) hLib2_w hlen_le_pad hPadSz_half hpo_len_w hwmB6_lt
        ((hkeep6 dvS1OpsPtr (by decide) (by decide)).trans hm'_op)
        ((hkeep6 dvS1OpsLen (by decide) (by decide)).trans hol')
        ((hkeep6 dvHeap (by decide) (by decide)).trans hhp') hmB6_tbl
        ((hkeep6 dvScore0 (by decide) (by decide)).trans hm'_loc.loc_ptr)
        ((hkeep6 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans
          ((hkept_out _ (by omega) (not_mem_of_200 (by decide) (by omega))
            (Or.inl (by omega)) (Or.inl (by omega))).trans hS1.hdr_libOff))
        ((hkeep6 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans hm'_loc.padSize_eq)
        hmB6_t4 hmB6_t5 hvB6 (om' := om') (remB6 := remB6) (by omega)
    have hev68 := hMemStmt_seq_eq (by omega) hwmB5_lt hevB6 hev78
    have hev58 := hMemStmt_seq_eq (by omega) hwmB4_lt hevB5 hev68
    have hev48 := hMemStmt_seq_eq (by omega) hwmB3_lt hevB4 hev58
    have hevAll := evalMemStmt_mSeqList_append (by omega)
      [ hAssign dvTmp1 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdPtr)))
          (eMul (eC 2) (eV dvI)))),
        hAssign dvTmp2 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdPtr)))
          (eAdd (eMul (eC 2) (eV dvI)) (eC 1)))),
        hAssign dvTmp3 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffDemIncPtr)))
          (eAdd (eMul (eC 2) (eAdd (eMul (eV dvS1Vert)
            (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))) (eV dvTmp1))) (eV dvTmp2)))) ]
      [_, _, _, _, _] (by simp) (by simp) wm' om' wmB3 om' wmB8 om' rem' remB3 remB8 hwm' hev13
        hev48
    have hfrB_pre : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7,
        dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * (opsLen + 2 * k) ∨ opsPtr + 7 * (opsLen + 2 * k) + 14 ≤ x) →
        (x < hp0 + 6 * k ∨ hp0 + 6 * k + 6 ≤ x) → wmB8 x = wm' x := fun x hx hnot hdo hdh =>
      (hfrB78 x hx (fun h => hnot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h | h <;> simp [h])) hdo hdh).trans
        (hkeep6 x hx (fun h => hnot (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with h | h | h | h | h | h <;> simp [h])))
    have hlen_pre : (prefOps k).length = 2 * k := by
      dsimp only [prefOps]
      simp only [List.length_map, List.length_flatMap, S1Inst.padCons, copyPadCons_length,
        List.map_const', List.sum_replicate, smul_eq_mul, List.length_take, hlPO,
        min_eq_left (by omega : k ≤ 2 * nI)]
      omega
    have hops_pre : SymOpsMem wmB8 (opsPtr + 7 * opsLen) hp0 (hp0 + 6 * k) (prefOps k) :=
      symOpsMem_frame hops'
        (fun x hx1 hx2 => hfrB_pre x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inl (by
            have hx2' : x < opsPtr + 7 * opsLen + 7 * (2 * k) := by rw [← hlen_pre]; exact hx2
            omega)) (Or.inl (by omega)))
        (fun x hx1 hx2 => hfrB_pre x (by omega) (not_mem_of_200 (by decide) (by omega))
          (Or.inr (by omega)) (Or.inl (by omega)))
    let opA : SymOp := ((eqRangeCon (I.demOff ip.1 ip.2) (I.padOff ip.1 ip.2) lenK).shiftTag
      libOff).toSymOp
    let opB : SymOp := ((zeroRangeCon (I.padOff ip.1 ip.2 + lenK) (I.padSize - lenK)).shiftTag
      libOff).toSymOp
    have hopA : SymOpMem wmB8 (opsPtr + 7 * opsLen + 7 * (prefOps k).length) opA
        (hp0 + 6 * k) (hp0 + 6 * k + 4) := by
      rw [hlen_pre, show opsPtr + 7 * opsLen + 7 * (2 * k) = opsPtr + 7 * (opsLen + 2 * k) by omega]
      exact hopA0
    have hopB : SymOpMem wmB8 (opsPtr + 7 * opsLen + 7 * (prefOps k ++ [opA]).length) opB
        (hp0 + 6 * k + 4) (hp0 + 6 * (k + 1)) := by
      rw [List.length_append, List.length_singleton, hlen_pre,
        show opsPtr + 7 * opsLen + 7 * (2 * k + 1) = opsPtr + 7 * (opsLen + 2 * k + 1) by omega,
        show hp0 + 6 * (k + 1) = hp0 + 6 * k + 4 + 2 by omega]
      exact hopB0
    have hpref_succ : prefOps (k + 1) = (prefOps k ++ [opA]) ++ [opB] := by
      dsimp only [prefOps, opA, opB, lenK, S1Inst.padCons, copyPadCons]
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hlPO]; exact hk_lt),
        Option.toList_some, List.flatMap_append, List.map_append, List.flatMap_singleton]
      simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
        List.nil_append, List.append_cancel_left_eq, List.cons.injEq, and_true]
      exact ⟨rfl, rfl⟩
    have hops_succ : SymOpsMem wmB8 (opsPtr + 7 * opsLen) hp0 (hp0 + 6 * (k + 1))
        (prefOps (k + 1)) := by
      rw [hpref_succ]
      exact symOpsMem_snoc (symOpsMem_snoc hops_pre hopA (by omega) (by omega)) hopB
        (by omega) (by omega)
    have h8_i : wmB8 dvI = wm' dvI :=
      (hfrB78 dvI (by decide) (by decide) (by dsimp only [dvI]; omega)
        (by dsimp only [dvI]; omega)).trans (hkeep6 dvI (by decide) (by decide))
    have h8_b : wmB8 dvIBnd = wm' dvIBnd :=
      (hfrB78 dvIBnd (by decide) (by decide) (by dsimp only [dvIBnd]; omega)
        (by dsimp only [dvIBnd]; omega)).trans (hkeep6 dvIBnd (by decide) (by decide))
    refine ⟨wmB8, om', remB8, hevAll,
      sub_le_of_le (sub_le_chain hremB6' hrem78) (padCons_tot_cost_le w (pushOpHdrCost w)),
      h8_i, h8_b, ⟨by omega, ?_, ?_, ?_, ?_, ?_, fun x hx hnot hdo hdh => ?_⟩⟩
    · exact (Function.update_of_ne (by decide) _ wmB8).trans (h8_b.trans hb')
    · exact (Function.update_self dvI _ wmB8).trans (by
        rw [hi']; exact arith_sub_add_one hn hn_le)
    · exact (Function.update_of_ne (by decide) _ wmB8).trans
        (hvB8_ol.trans (arith_add_sub_one hn hn_le))
    · exact (Function.update_of_ne (by decide) _ wmB8).trans
        (hvB8_hp.trans (arith_add_sub_one hn hn_le))
    · rw [(arith_sub_add_one hn hn_le).symm]
      exact symOpsMem_frame hops_succ
        (fun x _ _ => Function.update_of_ne (by dsimp only [dvI]; omega) _ _)
        (fun x _ _ => Function.update_of_ne (by dsimp only [dvI]; omega) _ _)
    · rw [Function.update_of_ne (fun h => hnot (by simp [keptPD, h]))]
      exact (hfrB_pre x hx (fun h => hnot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h | h | h | h | h | h <;> simp [keptPD, h]))
        (by omega) (by omega)).trans (hkept_out x hx hnot hdo hdh)
  have hloPD : evalHExpr w R A Dc wm (eC 0) = some 0 := by simp [evalHExpr, ramWordMask]
  have hhiPD : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvI → wm' x = wm x) →
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdLen))).LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdLen))) = some (2 * nI) :=
    fun wm' h' => hHdr wm' s1OffPadOrdLen (2 * nI) (by decide)
      ((h' dvTblPtr (by decide) (by decide)).trans hTbl)
      ((h' _ (by omega) (by dsimp only [dvI]; omega)).trans hBody.padOrdLen)
  obtain ⟨wm', om', rem', hev', hrem', hIF'⟩ :=
    evalMemStmt_hForRange_run (by omega) dvI dvIBnd (dv200 h200) (dv200 h200)
      (by decide) (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffPadOrdLen))) _
      (2 * pushOpHdrCost w + 600 * w + 6000) (by decide) (by decide) trivial ⟨(dv200 h200), trivial⟩
      wm om rem 0 (2 * nI) hwm trivial hloPD hhiPD (Nat.zero_le _) (by omega) InvPD hInvPD_fr
      hInvPD_init hInvPD_lo hStepPD (by
        have hm := Nat.mul_le_mul_left (2 * nI)
          (show 2 * pushOpHdrCost w + 600 * w + 6000 + 174 ≤
            2 * pushOpHdrCost w + 600 * w + 6500 by omega)
        rw [Nat.sub_zero]; dsimp only [nI] at hm ⊢
        dsimp only [hExprCost, s1EmitPadConsCost] at hrem ⊢; omega)
  have hom' : om' = om :=
    evalMemStmt_hForRange_om_eq (by omega) (by
      simp [MemStmt.NoStoreOut, mSeqList, hAssign_noStoreOut, hIfZero_noStoreOut,
        hPushOp1_noStoreOut, hPushOp2_noStoreOut]) hev'
  rw [hom'] at hev'
  rcases hIF' with ⟨_, _, _, hol', hhp', hops', hoth'⟩
  rw [Nat.sub_zero] at hol' hhp' hops'
  have hops_eq : prefOps (2 * nI) = ops := by
    dsimp only [prefOps, ops, S1Inst.padConsAll, padOrd]
    rw [← hlPO, List.take_length]
  rw [hops_eq] at hops'
  have hmul := Nat.mul_le_mul_left (2 * nI)
    (show 2 * pushOpHdrCost w + 600 * w + 6000 + 174 ≤
      2 * pushOpHdrCost w + 600 * w + 6500 by omega)
  rw [Nat.sub_zero] at hrem'
  dsimp only [nI] at hmul hrem'
  dsimp only [hExprCost] at hrem'; dsimp only [s1EmitPadConsCost] at hrem ⊢
  exact ⟨wm', rem', hev', by omega, by dsimp only [nI] at hol'; omega,
    by dsimp only [nI] at hhp'; omega,
    (show hp0 + 6 * (2 * nI) = hp0 + 12 * Fintype.card N.I by dsimp only [nI]; omega) ▸ hops',
    hoth'⟩

private lemma fixedCons_s2_rem {r r1 c1 c2 c3 c4 : ℕ} (hr : c1 + c2 + c3 + c4 ≤ r)
    (h1 : r - c1 ≤ r1) : c2 ≤ r1 := by omega

private lemma fixedCons_s3_rem {r r1 r2 c1 c2 c3 c4 : ℕ} (hr : c1 + c2 + c3 + c4 ≤ r)
    (h1 : r - c1 ≤ r1) (h2 : r1 - c2 ≤ r2) : c3 ≤ r2 := by omega

private lemma fixedCons_s4_rem {r r1 r2 r3 c1 c2 c3 c4 : ℕ} (hr : c1 + c2 + c3 + c4 ≤ r)
    (h1 : r - c1 ≤ r1) (h2 : r1 - c2 ≤ r2) (h3 : r2 - c3 ≤ r3) : c4 ≤ r3 := by omega

private lemma fixedCons_tot_rem {r r1 r2 r3 r4 c1 c2 c3 c4 : ℕ} (h1 : r - c1 ≤ r1)
    (h2 : r1 - c2 ≤ r2) (h3 : r2 - c3 ≤ r3) (h4 : r3 - c4 ≤ r4) :
    r - (c1 + c2 + c3 + c4) ≤ r4 := by omega

private lemma fixedCons_join_eval {w R A u : ℕ} {Dc wm wm1 wm2 wm3 wm4 om : ℕ → ℕ}
    {rem rem1 rem2 rem3 rem4 : ℕ} (hw : 4 ≤ w) (hwm : ∀ x, wm x < 2 ^ w)
    (hwm1 : ∀ x, wm1 x < 2 ^ w) (hwm2 : ∀ x, wm2 x < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc hS1EmitSelZero wm om rem = some (wm1, om, rem1))
    (h2 : evalMemStmt w R A u Dc hS1EmitPayFinals wm1 om rem1 = some (wm2, om, rem2))
    (h3 : evalMemStmt w R A u Dc hS1EmitAgreeCons wm2 om rem2 = some (wm3, om, rem3))
    (h4 : evalMemStmt w R A u Dc hS1EmitPadConsAll wm3 om rem3 = some (wm4, om, rem4)) :
    evalMemStmt w R A u Dc hS1EmitFixedCons wm om rem = some (wm4, om, rem4) :=
  hMemStmt_seq_eq (by omega) hwm h1 (hMemStmt_seq_eq (by omega) hwm1 h2
    (hMemStmt_seq_eq (by omega) hwm2 h3 h4))

private lemma fixedCons_join_ops {wm1 wm2 wm3 wm4 : ℕ → ℕ} {opsPtr opsLen hp0 nE nA nI : ℕ}
    {o1 o2 o3 o4 : List SymOp} (hOps200 : 200 ≤ opsPtr)
    (hOpsDisj : opsPtr + 7 * (opsLen + (2 + 3 * nE + 4 * nI)) ≤ hp0) (hA : nA ≤ 2 * nE)
    (hl1 : o1.length = 2) (hl2 : o2.length = nE) (hl3 : o3.length = nA)
    (hops1 : SymOpsMem wm1 (opsPtr + 7 * opsLen) hp0 (hp0 + 4) o1)
    (hops2 : SymOpsMem wm2 (opsPtr + 7 * (opsLen + 2)) (hp0 + 4) (hp0 + 4 + 2 * nE) o2)
    (hops3 : SymOpsMem wm3 (opsPtr + 7 * (opsLen + 2 + nE))
      (hp0 + 4 + 2 * nE) (hp0 + 4 + 2 * nE + 4 * nA) o3)
    (hops4 : SymOpsMem wm4 (opsPtr + 7 * (opsLen + 2 + nE + nA))
      (hp0 + 4 + 2 * nE + 4 * nA) (hp0 + 4 + 2 * nE + 4 * nA + 12 * nI) o4)
    (hk2 : ∀ x, 200 ≤ x →
      (x < opsPtr + 7 * (opsLen + 2) ∨ opsPtr + 7 * (opsLen + 2) + 7 * nE ≤ x) →
      (x < hp0 + 4 ∨ hp0 + 4 + 2 * nE ≤ x) → wm2 x = wm1 x)
    (hk3 : ∀ x, 200 ≤ x →
      (x < opsPtr + 7 * (opsLen + 2 + nE) ∨ opsPtr + 7 * (opsLen + 2 + nE) + 7 * nA ≤ x) →
      (x < hp0 + 4 + 2 * nE ∨ hp0 + 4 + 2 * nE + 4 * nA ≤ x) → wm3 x = wm2 x)
    (hk4 : ∀ x, 200 ≤ x →
      (x < opsPtr + 7 * (opsLen + 2 + nE + nA) ∨
        opsPtr + 7 * (opsLen + 2 + nE + nA) + 7 * (4 * nI) ≤ x) →
      (x < hp0 + 4 + 2 * nE + 4 * nA ∨ hp0 + 4 + 2 * nE + 4 * nA + 12 * nI ≤ x) →
      wm4 x = wm3 x) :
    SymOpsMem wm4 (opsPtr + 7 * opsLen) hp0 (hp0 + 4 + 2 * nE + 4 * nA + 12 * nI)
      (o1 ++ o2 ++ o3 ++ o4) := by
  have h1f : SymOpsMem wm4 (opsPtr + 7 * opsLen) hp0 (hp0 + 4) o1 :=
    symOpsMem_frame hops1
      (fun x _ _ => (hk4 x (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans
        ((hk3 x (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans
          (hk2 x (by omega) (Or.inl (by omega)) (Or.inl (by omega)))))
      (fun x _ _ => (hk4 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans
        ((hk3 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans
          (hk2 x (by omega) (Or.inr (by omega)) (Or.inl (by omega)))))
  have h2f : SymOpsMem wm4 (opsPtr + 7 * opsLen + 7 * o1.length)
      (hp0 + 4) (hp0 + 4 + 2 * nE) o2 := by
    rw [hl1, show opsPtr + 7 * opsLen + 7 * 2 = opsPtr + 7 * (opsLen + 2) by omega]
    exact symOpsMem_frame hops2
      (fun x _ _ => (hk4 x (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans
        (hk3 x (by omega) (Or.inl (by omega)) (Or.inl (by omega))))
      (fun x _ _ => (hk4 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans
        (hk3 x (by omega) (Or.inr (by omega)) (Or.inl (by omega))))
  have h3f : SymOpsMem wm4 (opsPtr + 7 * opsLen + 7 * (o1 ++ o2).length)
      (hp0 + 4 + 2 * nE) (hp0 + 4 + 2 * nE + 4 * nA) o3 := by
    rw [List.length_append, hl1, hl2,
      show opsPtr + 7 * opsLen + 7 * (2 + nE) = opsPtr + 7 * (opsLen + 2 + nE) by omega]
    exact symOpsMem_frame hops3
      (fun x _ _ => hk4 x (by omega) (Or.inl (by omega)) (Or.inl (by omega)))
      (fun x _ _ => hk4 x (by omega) (Or.inr (by omega)) (Or.inl (by omega)))
  have h4f : SymOpsMem wm4 (opsPtr + 7 * opsLen + 7 * (o1 ++ o2 ++ o3).length)
      (hp0 + 4 + 2 * nE + 4 * nA) (hp0 + 4 + 2 * nE + 4 * nA + 12 * nI) o4 := by
    rw [List.length_append, List.length_append, hl1, hl2, hl3,
      show opsPtr + 7 * opsLen + 7 * (2 + nE + nA) = opsPtr + 7 * (opsLen + 2 + nE + nA) by omega]
    exact hops4
  have h12 := symOpsMem_append h1f h2f (by omega) (by omega)
  have h123 := symOpsMem_append h12 h3f (by omega) (by omega)
  exact symOpsMem_append h123 h4f (by omega) (by omega)

private lemma fixedCons_h13 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr locPtr opsPtr opsLen hp0 maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocOps : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ opsPtr)
    (hOpsDisj : opsPtr + 7 * (opsLen + (2 + 3 * Fintype.card N.E + 4 * Fintype.card N.I)) ≤ hp0)
    (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + (4 + 10 * Fintype.card N.E + 12 * Fintype.card N.I) < 2 ^ w)
    (hOpsHalf : opsLen + (2 + 3 * Fintype.card N.E + 4 * Fintype.card N.I) < 2 ^ (w - 1))
    (h2EHalf : 2 * Fintype.card N.E < 2 ^ (w - 1))
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V)) (hVS : wm dvS1ValS = valS)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    (hLoc : S1LocMemOK
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) } locPtr wm)
    (hAgrP : wm (locPtr + s1LocAgrPtr) =
      wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8))
    {rem : ℕ} (hrem : s1EmitFixedConsCost (Fintype.card N.I) (Fintype.card N.E) w ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let nE := Fintype.card N.E
    let sh := fun C : FCon => (C.shiftTag libOff).toSymOp
    ∃ (wm1 wm2 wm3 : ℕ → ℕ) (rem1 rem2 rem3 : ℕ),
      evalMemStmt w R A u Dc hS1EmitSelZero wm om rem = some (wm1, om, rem1) ∧
      evalMemStmt w R A u Dc hS1EmitPayFinals wm1 om rem1 = some (wm2, om, rem2) ∧
      evalMemStmt w R A u Dc hS1EmitAgreeCons wm2 om rem2 = some (wm3, om, rem3) ∧
      rem - s1EmitSelZeroCost w ≤ rem1 ∧ rem1 - s1EmitPayFinalsCost nE w ≤ rem2 ∧
      rem2 - s1EmitAgreeConsCost nE w ≤ rem3 ∧
      wm3 dvS1OpsLen = opsLen + 2 + nE + I.agreeCons.length ∧
      wm3 dvHeap = hp0 + 4 + 2 * nE + 4 * I.agreeCons.length ∧
      SymOpsMem wm1 (opsPtr + 7 * opsLen) hp0 (hp0 + 4) ([I.selFinal, I.zeroCon].map sh) ∧
      SymOpsMem wm2 (opsPtr + 7 * (opsLen + 2)) (hp0 + 4) (hp0 + 4 + 2 * nE)
        (I.payFinals.map sh) ∧
      SymOpsMem wm3 (opsPtr + 7 * (opsLen + 2 + nE))
        (hp0 + 4 + 2 * nE) (hp0 + 4 + 2 * nE + 4 * I.agreeCons.length) (I.agreeCons.map sh) ∧
      (∀ x, 200 ≤ x →
        (x < opsPtr + 7 * (opsLen + 2) ∨ opsPtr + 7 * (opsLen + 2) + 7 * nE ≤ x) →
        (x < hp0 + 4 ∨ hp0 + 4 + 2 * nE ≤ x) → wm2 x = wm1 x) ∧
      (∀ x, 200 ≤ x →
        (x < opsPtr + 7 * (opsLen + 2 + nE) ∨
          opsPtr + 7 * (opsLen + 2 + nE) + 7 * I.agreeCons.length ≤ x) →
        (x < hp0 + 4 + 2 * nE ∨ hp0 + 4 + 2 * nE + 4 * I.agreeCons.length ≤ x) →
        wm3 x = wm2 x) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2,
        dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨
          opsPtr + 7 * opsLen + 7 * (2 + nE + I.agreeCons.length) ≤ x) →
        (x < hp0 ∨ hp0 + 4 + 2 * nE + 4 * I.agreeCons.length ≤ x) → wm3 x = wm x) := by
  intro I nE _
  have hS1B := s1BodyMemOK_of hS1
  have hVH := hS1B.vertHdr_ge; have hVHL := hS1B.vertHdr_le
  have hV10 : 10 * (v.val + 1) ≤ 10 * Fintype.card N.V := Nat.mul_le_mul_left 10 v.isLt
  have hhl : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hagr_le : I.agreeCons.length ≤ 2 * nE := by
    have h1 := List.length_filter_le (fun ep : N.E × Bool => I.supInc ep.1 ep.2)
      (Finset.univ : Finset (N.E × Bool)).toList
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      mul_comm] at h1
    simpa [S1Inst.agreeCons] using h1
  dsimp only [s1EmitFixedConsCost] at hrem
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_ol, hv1_hp, hops1, hkeep1⟩ :=
    evalMemStmt_hS1EmitSelZero S E hw hBase200 hLoc200 (by omega) (by omega) hOps200 (by omega)
      (by omega) hEO (om := om) (rem := rem) hwm hS1 hTbl a haLe valS valSep hAdm hwc _ hOP hOL
      hHp hLoc (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hS1_1 : S1MemOK S E libOff basePtr wm1 :=
    s1MemOK_of_frame hS1 fun x _ _ => hkeep1 x (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
  have hLoc1 : S1LocMemOK I locPtr wm1 :=
    s1LocMemOK_of_frame hLoc
      (hkeep1 dvScore0 (by decide) (by decide) (Or.inl (by dsimp only [dvScore0]; omega))
        (Or.inl (by dsimp only [dvScore0]; omega)))
      fun x _ _ => hkeep1 x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨wm2, rem2, hev2, hrem2, hv2_ol, hv2_hp, hops2, hfr2⟩ :=
    evalMemStmt_hS1EmitPayFinals S E hw hBase200 hLoc200 (by omega) (by omega) hOps200
      (by omega) (by omega) hEO (om := om) (rem := rem1) hwm1_lt hS1_1
      ((hkeep1 dvTblPtr (by decide) (by decide) (Or.inl (by dsimp only [dvTblPtr]; omega))
        (Or.inl (by dsimp only [dvTblPtr]; omega))).trans hTbl)
      a haLe hDepPos valS valSep hAdm hwc _
      ((hkeep1 dvS1OpsPtr (by decide) (by decide) (Or.inl (by dsimp only [dvS1OpsPtr]; omega))
        (Or.inl (by dsimp only [dvS1OpsPtr]; omega))).trans hOP)
      hv1_ol hv1_hp hLoc1 (fixedCons_s2_rem hrem hrem1)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2 hwm1_lt).2
  have hkeep12 : ∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen,
      dvHeap] → (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 * (2 + nE) ≤ x) →
      (x < hp0 ∨ hp0 + 4 + 2 * nE ≤ x) → wm2 x = wm x := fun x hx hnot hdo hdh =>
    (hfr2 x hx hnot (hdo.imp (fun h => by omega) (fun h => by omega))
      (hdh.imp (fun h => by omega) (fun h => by omega))).trans
      (hkeep1 x hx (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> exact hnot (by decide))
        (hdo.imp (fun h => by omega) (fun h => by omega))
        (hdh.imp (fun h => by omega) (fun h => by omega)))
  have hS1_2 : S1MemOK S E libOff basePtr wm2 :=
    s1MemOK_of_frame hS1 fun x _ _ => hkeep12 x (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
  have hLoc2 : S1LocMemOK I locPtr wm2 :=
    s1LocMemOK_of_frame hLoc
      (hkeep12 dvScore0 (by decide) (by decide) (Or.inl (by dsimp only [dvScore0]; omega))
        (Or.inl (by dsimp only [dvScore0]; omega)))
      fun x _ _ => hkeep12 x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))
  have hAgr2 : wm2 (locPtr + s1LocAgrPtr) =
      wm2 (wm2 (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8) := by
    have h1 := hkeep12 (locPtr + s1LocAgrPtr) (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by dsimp only [s1LocAgrPtr, s1LocSize] at hLocOps ⊢; omega))
      (Or.inl (by dsimp only [s1LocAgrPtr, s1LocSize] at hLocOps ⊢; omega))
    have h2 : wm2 (basePtr + s1OffVertHdrPtr) = wm (basePtr + s1OffVertHdrPtr) :=
      hkeep12 _ (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by dsimp only [s1OffVertHdrPtr, s1HdrSize] at hhl ⊢; omega))
        (Or.inl (by dsimp only [s1OffVertHdrPtr, s1HdrSize] at hhl ⊢; omega))
    rw [h1, h2, hAgrP]
    exact (hkeep12 _ (by omega) (not_mem_of_200 (by decide) (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))).symm
  obtain ⟨wm3, rem3, hev3, hrem3, hv3_ol, hv3_hp, hops3, hfr3⟩ :=
    evalMemStmt_hS1EmitAgreeCons S E hw hBase200 hLoc200 hLocOps (by omega) hOps200 (by omega)
      (by omega) h2EHalf hEO (om := om) (rem := rem2) hwm2_lt hS1_2
      ((hkeep12 dvTblPtr (by decide) (by decide) (Or.inl (by dsimp only [dvTblPtr]; omega))
        (Or.inl (by dsimp only [dvTblPtr]; omega))).trans hTbl)
      a haLe valS valSep hAdm hwc v
      ((hkeep12 dvS1ValS (by decide) (by decide) (Or.inl (by dsimp only [dvS1ValS]; omega))
        (Or.inl (by dsimp only [dvS1ValS]; omega))).trans hVS)
      ((hkeep12 dvS1OpsPtr (by decide) (by decide) (Or.inl (by dsimp only [dvS1OpsPtr]; omega))
        (Or.inl (by dsimp only [dvS1OpsPtr]; omega))).trans hOP)
      hv2_ol hv2_hp hLoc2 hAgr2 (fixedCons_s3_rem hrem hrem1 hrem2)
  exact ⟨wm1, wm2, wm3, rem1, rem2, rem3, hev1, hev2, hev3, hrem1, hrem2, hrem3,
    hv3_ol, hv3_hp, hops1, hops2, hops3,
    fun x hx hdo hdh => hfr2 x (by omega) (not_mem_of_200 (by decide) hx) hdo hdh,
    fun x hx hdo hdh => hfr3 x (by omega) (not_mem_of_200 (by decide) hx) hdo hdh,
    fun x hx hnot hdo hdh => (hfr3 x hx hnot
        (hdo.imp (fun h => by omega)
          (fun h => by dsimp only [nE, I] at h ⊢; omega))
        (hdh.imp (fun h => by omega)
          (fun h => by dsimp only [nE, I] at h ⊢; omega))).trans
      (hkeep12 x hx (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hnot (by decide))
        (hdo.imp (fun h => by omega) (fun h => by omega))
        (hdh.imp (fun h => by omega) (fun h => by omega)))⟩

lemma evalMemStmt_hS1EmitFixedCons {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {libOff basePtr aPtr locPtr opsPtr opsLen hp0 maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr)
    (hLoc200 : basePtr + (s1StaticWords S E libOff basePtr).length ≤ locPtr)
    (hLocOps : locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E ≤ opsPtr)
    (hOpsDisj : opsPtr + 7 * (opsLen + (2 + 3 * Fintype.card N.E + 4 * Fintype.card N.I)) ≤ hp0)
    (hOps200 : 200 ≤ opsPtr)
    (hHpW : hp0 + (4 + 10 * Fintype.card N.E + 12 * Fintype.card N.I) < 2 ^ w)
    (hOpsHalf : opsLen + (2 + 3 * Fintype.card N.E + 4 * Fintype.card N.I) < 2 ^ (w - 1))
    (h2Half : 2 * Fintype.card N.I < 2 ^ (w - 1) ∧ 2 * Fintype.card N.E < 2 ^ (w - 1))
    (haW : aPtr + Fintype.card N.I < 2 ^ w)
    (haDisj : aPtr + Fintype.card N.I ≤ opsPtr ∨
      hp0 + (4 + 10 * Fintype.card N.E + 12 * Fintype.card N.I) ≤ aPtr)
    (hEO : S1EmitOK S E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDepPos : 1 ≤ detDepth E.T a)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (hAP : wm dvS1APtr = aPtr)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V)) (hVt : wm dvS1Vert = v.val) (hVS : wm dvS1ValS = valS)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    (hLoc : S1LocMemOK
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) } locPtr wm)
    (hAgrP : wm (locPtr + s1LocAgrPtr) =
      wm (wm (basePtr + s1OffVertHdrPtr) + 10 * v.val + 8))
    {rem : ℕ} (hrem : s1EmitFixedConsCost (Fintype.card N.I) (Fintype.card N.E) w ≤ rem) :
    let I : S1Inst E.T :=
      { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
        ι := (valS, valSep), v := (Fintype.equivFin N.V).symm v,
        Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
    let fc := [I.selFinal, I.zeroCon] ++ I.payFinals ++ I.agreeCons ++ I.padConsAll
    let ops := fc.map fun C => (C.shiftTag libOff).toSymOp
    let hpEnd := hp0 + 4 + 2 * Fintype.card N.E + 4 * I.agreeCons.length + 12 * Fintype.card N.I
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1EmitFixedCons wm om rem = some (wm', om, rem') ∧
      rem - s1EmitFixedConsCost (Fintype.card N.I) (Fintype.card N.E) w ≤ rem' ∧
      wm' dvS1OpsLen = opsLen + fc.length ∧ wm' dvHeap = hpEnd ∧
      SymOpsMem wm' (opsPtr + 7 * opsLen) hp0 hpEnd ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6,
        dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 * fc.length ≤ x) →
        (x < hp0 ∨ hpEnd ≤ x) → wm' x = wm x) := by
  intro I fc ops hpEnd
  let nI := Fintype.card N.I; let nE := Fintype.card N.E
  have hagr_le : I.agreeCons.length ≤ 2 * nE := by
    have h1 := List.length_filter_le (fun ep : N.E × Bool => I.supInc ep.1 ep.2)
      (Finset.univ : Finset (N.E × Bool)).toList
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      mul_comm] at h1
    simpa [S1Inst.agreeCons] using h1
  have hfc_len : fc.length = 2 + nE + I.agreeCons.length + 4 * nI := by
    dsimp only [fc]
    simp only [List.length_append, List.length_cons, List.length_nil, S1Inst.payFinals,
      List.length_map, Finset.length_toList, S1Inst.padConsAll, List.length_flatMap,
      S1Inst.padCons, copyPadCons_length, List.map_const', List.sum_replicate, smul_eq_mul,
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    dsimp only [nE, nI]; ring
  dsimp only [s1EmitFixedConsCost] at hrem ⊢
  obtain ⟨wm1, wm2, wm3, rem1, rem2, rem3, hev1, hev2, hev3, hrem1, hrem2, hrem3,
      hv3_ol, hv3_hp, hops1, hops2, hops3, hk2, hk3, hkeep13⟩ :=
    fixedCons_h13 S E hw hBase200 hLoc200 hLocOps hOpsDisj hOps200 hHpW hOpsHalf h2Half.2 hEO
      (om := om) (rem := rem) hwm hS1 hTbl a haLe hDepPos valS valSep hAdm hwc v hVS hOP hOL hHp
      hLoc hAgrP hrem
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2 hwm1_lt).2
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3 hwm2_lt).2
  have hS1_3 : S1MemOK S E libOff basePtr wm3 :=
    s1MemOK_of_frame hS1 fun x _ _ => hkeep13 x (by omega) (not_mem_of_200 (by decide) (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
  have hLoc3 : S1LocMemOK I locPtr wm3 :=
    s1LocMemOK_of_frame hLoc
      (hkeep13 dvScore0 (by decide) (by decide) (Or.inl (by dsimp only [dvScore0]; omega))
        (Or.inl (by dsimp only [dvScore0]; omega)))
      fun x _ _ => hkeep13 x (by omega) (not_mem_of_200 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))
  have hagr_le' : I.agreeCons.length ≤ 2 * Fintype.card N.E := hagr_le
  dsimp only [I] at hagr_le'
  obtain ⟨wm4, rem4, hev4, hrem4, hv4_ol, hv4_hp, hops4, hfr4⟩ :=
    evalMemStmt_hS1EmitPadConsAll S E hw hBase200 ha200 hLoc200 hLocOps (by omega) hOps200
      (by omega) (by omega) h2Half.1 haW (Or.imp id (fun h => by omega) haDisj)
      hEO (om := om) (rem := rem3) hwm3_lt hS1_3
      ((hkeep13 dvTblPtr (by decide) (by decide) (Or.inl (by dsimp only [dvTblPtr]; omega))
        (Or.inl (by dsimp only [dvTblPtr]; omega))).trans hTbl)
      a haLe (fun i => (hkeep13 (aPtr + i.val) (by omega) (not_mem_of_200 (by decide) (by omega))
        (haDisj.imp (fun h => by have := i.isLt; omega) (fun h => by omega))
        (haDisj.imp (fun h => by have := i.isLt; omega) (fun h => by omega))).trans (ha i))
      ((hkeep13 dvS1APtr (by decide) (by decide) (Or.inl (by dsimp only [dvS1APtr]; omega))
        (Or.inl (by dsimp only [dvS1APtr]; omega))).trans hAP)
      valS valSep hAdm hwc v
      ((hkeep13 dvS1Vert (by decide) (by decide) (Or.inl (by dsimp only [dvS1Vert]; omega))
        (Or.inl (by dsimp only [dvS1Vert]; omega))).trans hVt)
      ((hkeep13 dvS1OpsPtr (by decide) (by decide) (Or.inl (by dsimp only [dvS1OpsPtr]; omega))
        (Or.inl (by dsimp only [dvS1OpsPtr]; omega))).trans hOP)
      hv3_ol hv3_hp hLoc3 (fixedCons_s4_rem hrem hrem1 hrem2 hrem3)
  have hops1234 := fixedCons_join_ops hOps200 hOpsDisj hagr_le rfl
    (by simp [S1Inst.payFinals, Finset.length_toList]) (by simp; rfl)
    hops1 hops2 hops3 hops4 hk2 hk3
    (fun x hx hdo hdh => hfr4 x (by omega) (not_mem_of_200 (by decide) hx) hdo hdh)
  have hops_rw : ([I.selFinal, I.zeroCon].map fun C => (C.shiftTag libOff).toSymOp) ++
      (I.payFinals.map fun C => (C.shiftTag libOff).toSymOp) ++
      (I.agreeCons.map fun C => (C.shiftTag libOff).toSymOp) ++
      (I.padConsAll.map fun C => (C.shiftTag libOff).toSymOp) = ops := by
    dsimp only [ops, fc]; simp only [List.map_append]
  rw [hops_rw] at hops1234
  refine ⟨wm4, rem4, fixedCons_join_eval hw hwm hwm1_lt hwm2_lt hev1 hev2 hev3 hev4,
    fixedCons_tot_rem hrem1 hrem2 hrem3 hrem4,
    by rw [hv4_ol, hfc_len]; dsimp only [nE, nI, I]; omega,
    by rw [hv4_hp],
    hops1234, fun x hx hnot hdo hdh => (hfr4 x hx hnot
        (hdo.imp (fun h => by omega)
          (fun h => by rw [hfc_len] at h; dsimp only [nE, nI, I] at h ⊢; omega))
        (hdh.imp (fun h => by omega)
          (fun h => by dsimp only [hpEnd, nE, nI, I] at h ⊢; omega))).trans
      (hkeep13 x hx (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact hnot (by decide))
        (hdo.imp id (fun h => by rw [hfc_len] at h; dsimp only [nE, nI, I] at h ⊢; omega))
        (hdh.imp id (fun h => by dsimp only [hpEnd, nE, nI, I] at h ⊢; omega)))⟩

end MemStmtDiag

end Superlinear.CompressionBridge
