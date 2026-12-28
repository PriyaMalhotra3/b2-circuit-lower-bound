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

public import Superlinear.CompressionBridge.SymShiftGrid
public import Superlinear.CompressionBridge.SymCounter
public import Superlinear.CompressionBridge.SymSerialArith
public import Superlinear.CompressionBridge.SymTemplatePath
public import Superlinear.CompressionBridge.SymS1Depth

/-!
# Shared Hidden-Wire Layout for Symbolic `S1` Template Kernels (`compression.md §§1, 8`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ## Fixed constants -/

variable {N : WireNetworkSpec} {H' : ℝ}

/-- Counter constants of the template `T` with increment width `ib`. -/
noncomputable def pickConstsOf (T : RatS1Template N H') (ib : ℕ) : PickConsts where
  nE := Fintype.card N.E
  ib := ib
  KE := T.KE
  D₁ := T.D1E
  D₂ := T.D2E
  A := fun e => T.A_numE ((eIdx N).symm e)
  B := fun e => T.B_numE ((eIdx N).symm e)
  hKE := T.hKE

/-- Fixed widths of the symbolic `S1` kernels of `T` (independent of `a`). -/
structure SymS1Params (T : RatS1Template N H') where
  W : RecWidths
  hW : WidthsOK T W
  hbs : W.sm < 2 ^ W.bs
  hbS : W.Sm < 2 ^ W.bS
  hib : W.sm + W.Sm < 2 ^ W.ib
  hbj : ∀ p, Fintype.card (T.impl p).ι ≤ 2 ^ W.bj
  hkb : W.kb = pickKB (pickConstsOf T W.ib)

/-- One kernel instance: widths `P`, demand widths `a`, template inputs `gI`/`depth`, the
outer tuple `ι`, the vertex `v` and the counter width `Wc`. -/
structure S1Inst (T : RatS1Template N H') where
  P : SymS1Params T
  a : N.I → ℕ
  gI : N.I → Fin T.KI
  depth : ℕ
  ι : ℕ × (N.E → ℕ)
  v : N.V
  Wc : ℕ

namespace S1Inst

variable {T : RatS1Template N H'} (I : S1Inst T)

/-! ## Layout: `[records | counter | selector grid | payload grids | demand pads | zeros]` -/

/-- Number of edges. -/
abbrev nE : ℕ := Fintype.card N.E
/-- Number of demands. -/
abbrev nI : ℕ := Fintype.card N.I

/-- Number of external input wires. -/
noncomputable def nIn : ℕ := incNumIn N I.a I.ι I.v

/-- Counter constants. -/
noncomputable def cc : PickConsts := pickConstsOf T I.P.W.ib

/-- Counter cell payload width. -/
noncomputable def CS : ℕ := pickCS I.cc

/-- Bits of one level record: branch, selector length, payload lengths, increments. -/
def recSize : ℕ := I.P.W.bj + I.P.W.bs + nE (N := N) * I.P.W.bS + nE (N := N) * I.P.W.ib

/-- Offset of the selector-length field inside a record. -/
def rS : ℕ := I.P.W.bj
/-- Offset of the payload-length fields inside a record. -/
def rSS : ℕ := I.P.W.bj + I.P.W.bs
/-- Offset of the increment fields inside a record. -/
def rInc : ℕ := I.P.W.bj + I.P.W.bs + nE (N := N) * I.P.W.bS

/-- Start of record `t`. -/
noncomputable def recOff (t : ℕ) : ℕ := I.nIn + t * I.recSize

/-- Start of the counter region. -/
noncomputable def cOff : ℕ := I.nIn + I.depth * I.recSize

/-- Counter layout: `depth` blocks of `Wc` cells; block `b` reads the increments of record
`b + 1`. -/
noncomputable def cntLayout : SerialLayout :=
  ⟨I.depth, I.Wc, I.cOff, I.recOff 1 + I.rInc, I.recSize⟩

/-- Size of the counter region. -/
noncomputable def cntSize : ℕ := I.depth * I.Wc * (I.CS + 2)

/-- Reference supply endpoint whose selector is `sel_v` (as in `selEndAt`). -/
noncomputable def refEnd (N : WireNetworkSpec) (v : N.V) : N.E × Bool :=
  ((N.every_vertex_has_edge v).choose,
    decide (N.supSrc (N.every_vertex_has_edge v).choose ≠ v))

/-- Start of the selector grid. -/
noncomputable def sOff : ℕ := I.cOff + I.cntSize

/-- Selector grid: source = reference selector, shifts = record selector lengths. -/
noncomputable def selGrid : GridParams where
  srcOff := supEndOff N I.v I.a I.ι (refEnd N I.v)
  srcLen := I.ι.1
  R := I.depth + 1
  S := I.ι.1 + I.P.W.sm + 1
  gOff := I.sOff
  shOff := I.nIn + I.rS
  shStr := I.recSize
  sb := I.P.W.bs
  smax := I.P.W.sm

/-- Maximal payload width of `ι`. -/
noncomputable def payMax : ℕ := Finset.univ.sup I.ι.2

/-- Cells per block of every payload grid. -/
noncomputable def Spay : ℕ := I.payMax + I.P.W.Sm + 1

/-- Size of one payload grid region. -/
noncomputable def paySize : ℕ := ((I.depth + 1) * I.Spay + I.P.W.Sm) * (I.P.W.bS + 3)

/-- Start of the payload grids. -/
noncomputable def pOff : ℕ := I.sOff + I.selGrid.size

/-- Size of one demand pad. -/
def padSize : ℕ := (I.depth + 1) * I.P.W.dm

/-- Start of the demand pads. -/
noncomputable def dOff : ℕ := I.pOff + 2 * nE (N := N) * I.paySize

/-- Start of the zero region. -/
noncomputable def zOff : ℕ := I.dOff + 2 * nI (N := N) * I.padSize

/-- Total wire count. -/
noncomputable def total : ℕ := I.zOff + I.payMax

/-- Hidden wire count. -/
noncomputable def numHid : ℕ := I.total - I.nIn

/-- Supply endpoint `(e, side)` is incident to `v`. -/
def supInc (e : N.E) (side : Bool) : Prop :=
  if side then N.supDst e = I.v else N.supSrc e = I.v

instance (e : N.E) (side : Bool) : Decidable (I.supInc e side) := by
  unfold supInc; split <;> infer_instance

/-- Demand endpoint `(i, side)` is incident to `v`. -/
def demInc (i : N.I) (side : Bool) : Prop :=
  if side then N.demDst i = I.v else N.demSrc i = I.v

instance (i : N.I) (side : Bool) : Decidable (I.demInc i side) := by
  unfold demInc; split <;> infer_instance

/-- Payload grid of endpoint `(e, side)` (source: the endpoint's payload if incident, else the
zero region; shifts: the record payload lengths of `e`). -/
noncomputable def payGrid (e : N.E) (side : Bool) : GridParams where
  srcOff := if I.supInc e side then supEndOff N I.v I.a I.ι (e, side) + I.ι.1 else I.zOff
  srcLen := I.ι.2 e
  R := I.depth + 1
  S := I.Spay
  gOff := I.pOff + (2 * (eIdx N e : ℕ) + side.toNat) * I.paySize
  shOff := I.nIn + I.rSS + (eIdx N e : ℕ) * I.P.W.bS
  shStr := I.recSize
  sb := I.P.W.bS
  smax := I.P.W.Sm

/-- Start of the demand pad of `(i, side)`. -/
noncomputable def padOff (i : N.I) (side : Bool) : ℕ :=
  I.dOff + (2 * (iIdx N i : ℕ) + side.toNat) * I.padSize

/-- Demand input offset of `(i, side)`. -/
noncomputable def demOff (i : N.I) (side : Bool) : ℕ :=
  if side then demDstOff N I.v I.a i else demSrcOff N I.v I.a i

/-- Demand pad constraints of `(i, side)`: the `a i` demand bits (if incident), then zeros. -/
noncomputable def padCons (i : N.I) (side : Bool) : List FCon :=
  copyPadCons (I.demOff i side) (if I.demInc i side then I.a i else 0) (I.padOff i side)
    I.padSize

/-! ## The record constraint -/

/-- Wire address (at level-record `0`) and per-record stride of record-check input `k`. -/
noncomputable def recAddr (k : ℕ) : ℕ × ℕ :=
  let W := I.P.W
  if k < W.oJ (nE (N := N)) then
    -- `gE` bit `k % kb` of edge `k / kb`: counter output of block `t`, last column
    (if h : k / W.kb < I.cc.nE ∧ k % W.kb < pickKB I.cc then
      I.cOff + (I.Wc - 1) * (I.CS + 2) + (pickOut I.cc ⟨k / W.kb, h.1⟩ ⟨k % W.kb, h.2⟩ : ℕ)
    else 0, I.Wc * (I.CS + 2))
  else if k < W.oS (nE (N := N)) then
    (I.nIn + (k - W.oJ (nE (N := N))), I.recSize)
  else if k < W.oSS (nE (N := N)) then
    (I.nIn + I.rS + (k - W.oS (nE (N := N))), I.recSize)
  else if k < W.oInc (nE (N := N)) then
    (I.nIn + I.rSS + (k - W.oSS (nE (N := N))), I.recSize)
  else if k < W.oSel (nE (N := N)) then
    (I.nIn + I.rInc + (k - W.oInc (nE (N := N))), I.recSize)
  else if k < W.oPS (nE (N := N)) then
    -- selector window cell `k' / 2`, bit `k' % 2`, of block `t + 1`
    let k' := k - W.oSel (nE (N := N))
    (I.selGrid.gOff + (I.selGrid.S + k' / 2) * I.selGrid.cs + k' % 2,
      I.selGrid.S * I.selGrid.cs)
  else if k < W.oPD (nE (N := N)) then
    let k' := k - W.oPS (nE (N := N))
    let r := k' % (2 * W.Sm)
    (if h : k' / (2 * W.Sm) < nE (N := N) then
      (I.payGrid ((eIdx N).symm ⟨_, h⟩) false).gOff +
        (I.Spay + r / 2) * (W.bS + 3) + r % 2
    else 0, I.Spay * (W.bS + 3))
  else if k < W.oDS (nE (N := N)) then
    let k' := k - W.oPD (nE (N := N))
    let r := k' % (2 * W.Sm)
    (if h : k' / (2 * W.Sm) < nE (N := N) then
      (I.payGrid ((eIdx N).symm ⟨_, h⟩) true).gOff +
        (I.Spay + r / 2) * (W.bS + 3) + r % 2
    else 0, I.Spay * (W.bS + 3))
  else if k < W.oDD (nE (N := N)) (nI (N := N)) then
    let k' := k - W.oDS (nE (N := N))
    (if h : k' / W.dm < nI (N := N) then
      I.padOff ((iIdx N).symm ⟨_, h⟩) false + k' % W.dm else 0,
     if h : k' / W.dm < nI (N := N) then T.d_vec I.gI ((iIdx N).symm ⟨_, h⟩) else 0)
  else
    let k' := k - W.oDD (nE (N := N)) (nI (N := N))
    (if h : k' / W.dm < nI (N := N) then
      I.padOff ((iIdx N).symm ⟨_, h⟩) true + k' % W.dm else 0,
     if h : k' / W.dm < nI (N := N) then T.d_vec I.gI ((iIdx N).symm ⟨_, h⟩) else 0)

/-- Library of the record checks for all `(v, gI)` (fixed, independent of `a`). -/
noncomputable def recKeys (T : RatS1Template N H') : List (N.V × (N.I → Fin T.KI)) :=
  (Finset.univ : Finset (N.V × (N.I → Fin T.KI))).toList

/-- The record constraint over all `depth` level records. -/
noncomputable def recCon (base : ℕ) : FCon where
  n := I.P.W.arity (nE (N := N)) (nI (N := N))
  f := recCheck T I.v I.gI I.P.W
  count := I.depth
  off := fun k => (I.recAddr k).1
  stride := fun k => (I.recAddr k).2
  tag := base + (recKeys T).idxOf (I.v, I.gI)

/-! ## Final checks -/

/-- Selector consumed: end mark at cell `(0, 0)` of the selector grid. -/
noncomputable def selFinal : FCon := bitCon (I.selGrid.gOff + 1) true

/-- Payloads consumed: end mark at cell `(0, 0)` of every source-end payload grid. -/
noncomputable def payFinals : List FCon :=
  (Finset.univ : Finset N.E).toList.map fun e => bitCon ((I.payGrid e false).gOff + 1) true

/-- Selector agreement of every incident supply endpoint with the reference endpoint. -/
noncomputable def agreeCons : List FCon :=
  ((Finset.univ : Finset (N.E × Bool)).toList.filter fun ep => I.supInc ep.1 ep.2).map
    fun ep => eqRangeCon (supEndOff N I.v I.a I.ι ep)
      (supEndOff N I.v I.a I.ι (refEnd N I.v)) I.ι.1

/-- All demand pads. -/
noncomputable def padConsAll : List FCon :=
  ((Finset.univ : Finset (N.I × Bool)).toList).flatMap fun p => I.padCons p.1 p.2

/-- Zero region. -/
noncomputable def zeroCon : FCon := zeroRangeCon I.zOff I.payMax

/-! ## Library and program -/

/-- The fixed library: basic checks, selector-grid checks, payload-grid checks, counter
checks, record checks. -/
noncomputable def s1Lib (P : SymS1Params T) : FLib :=
  basicLib ++ gridLib P.W.bs P.W.sm ++ gridLib P.W.bS P.W.Sm ++
    serialLib (pickCS (pickConstsOf T P.W.ib)) (nE (N := N) * P.W.ib)
      (pickRule (pickConstsOf T P.W.ib)) ++
    (recKeys T).map fun k =>
      (⟨P.W.arity (nE (N := N)) (nI (N := N)), recCheck T k.1 k.2 P.W⟩ :
        Σ n : ℕ, (Fin n → Bool) → Bool)

/-- Tag offset of the selector-grid checks. -/
def tagSel : ℕ := basicLib.length
/-- Tag offset of the payload-grid checks. -/
def tagPay (P : SymS1Params T) : ℕ := tagSel + (gridLib P.W.bs P.W.sm).length
/-- Tag offset of the counter checks. -/
def tagCnt (P : SymS1Params T) : ℕ := tagPay P + (gridLib P.W.bS P.W.Sm).length
/-- Tag offset of the record checks. -/
noncomputable def tagRec (P : SymS1Params T) : ℕ :=
  tagCnt P + (serialLib (pickCS (pickConstsOf T P.W.ib)) (nE (N := N) * P.W.ib)
    (pickRule (pickConstsOf T P.W.ib))).length

/-- All constraints of the kernel program. -/
noncomputable def s1Cons : List FCon :=
  [I.recCon (tagRec I.P), I.selFinal, I.zeroCon] ++ I.payFinals ++ I.agreeCons ++
    I.padConsAll ++
    (gridCons I.selGrid).map (FCon.shiftTag tagSel) ++
    ((Finset.univ : Finset (N.E × Bool)).toList.flatMap fun ep =>
      gridCons (I.payGrid ep.1 ep.2)).map (FCon.shiftTag (tagPay I.P)) ++
    (serialCons I.CS (nE (N := N) * I.P.W.ib) (pickRule I.cc) I.cntLayout).map
      (FCon.shiftTag (tagCnt I.P))

/-- The symbolic kernel program of the instance. -/
noncomputable def prog : SymbolicTermProg :=
  progOfFCons I.nIn I.numHid (s1Lib I.P) I.s1Cons

end S1Inst


/-! ## Decoded records and the counter output -/

namespace S1Inst

variable {T : RatS1Template N H'} (I : S1Inst T)

/-- Level records decoded from the wires `w`. -/
noncomputable def recOf (w : List Bool) (t : ℕ) : RecVals N :=
  ⟨bitsVal w (I.recOff t) I.P.W.bj, bitsVal w (I.recOff t + I.rS) I.P.W.bs,
    fun e => bitsVal w (I.recOff t + I.rSS + (eIdx N e : ℕ) * I.P.W.bS) I.P.W.bS,
    fun e => bitsVal w (I.recOff t + I.rInc + (eIdx N e : ℕ) * I.P.W.ib) I.P.W.ib⟩

/-- The counter's pick equals the template's `gE` pick at the running vector. -/
lemma cntPick_eq_pickGE (hd : 1 ≤ I.depth) (inc : ℕ → Fin I.cc.nE → ℕ)
    (rec : ℕ → RecVals N) (hinc : ∀ b e, inc b e = (rec (b + 1)).inc ((eIdx N).symm e))
    (t : ℕ) (e : N.E) :
    cntPick I.cc inc I.depth t (eIdx N e) =
      (ratTemplatePickGE T (recV 0 I.depth rec (t + 1)) e : ℕ) := by
  set vv := recV 0 I.depth rec (t + 1) with hvv
  have hsum : ∀ e' : Fin I.cc.nE, vSum I.cc inc I.depth t e' = vv ((eIdx N).symm e') := by
    intro e'
    simp only [vSum, hinc, hvv, recV, Pi.zero_apply, zero_add]
    have h1 : I.depth - 1 + 1 = I.depth := by omega
    rw [Finset.sum_Ico_add' (fun x => (rec x).inc ((eIdx N).symm e')) t (I.depth - 1) 1, h1]
  unfold cntPick
  by_cases hv : vv = 0
  · have h0 : (fun e' : Fin I.cc.nE => vSum I.cc inc I.depth t e') = 0 := by
      funext e'; rw [hsum e', hv]; rfl
    rw [if_pos h0]
    unfold ratTemplatePickGE
    rw [if_pos hv]
  · have h0 : (fun e' : Fin I.cc.nE => vSum I.cc inc I.depth t e') ≠ 0 := by
      intro h; apply hv; funext e''
      have h' : vSum I.cc inc I.depth t (eIdx N e'') = 0 := congrFun h (eIdx N e'')
      have h2 : vv ((eIdx N).symm (eIdx N e'')) = 0 := (hsum (eIdx N e'')).symm.trans h'
      rw [Equiv.symm_apply_apply] at h2
      exact h2
    rw [if_neg h0]
    unfold ratTemplatePickGE
    rw [if_neg hv]
    change serialPickG I.cc (fun e' => vSum I.cc inc I.depth t e') (eIdx N e) =
      ratGridPickG T.KE T.D1E T.D2E T.A_numE T.B_numE vv e
    have hSB : (∑ e' : Fin I.cc.nE, I.cc.B e' * vv ((eIdx N).symm e') ^ 2) =
        ∑ e' : N.E, T.B_numE e' * vv e' ^ 2 :=
      Equiv.sum_comp (eIdx N).symm (fun e' => T.B_numE e' * vv e' ^ 2)
    have hse : vSum I.cc inc I.depth t (eIdx N e) = vv e :=
      (hsum (eIdx N e)).trans (by rw [Equiv.symm_apply_apply])
    simp only [serialPickG, ratGridPickG, hsum]
    rw [hSB, hse]
    simp only [cc, pickConstsOf, Equiv.symm_apply_apply]

/-- Counter output of block `t` (last column) is the `gE` pick of the running vector of the
decoded records. -/
lemma cnt_out_eq (hd : 1 ≤ I.depth) (hW1 : 1 ≤ I.Wc) (hWc : pickWidthOK I.cc I.depth I.Wc)
    (w : List Bool)
    (hreg : RegionEq w I.cOff I.cntSize (serialEnc I.CS (nE (N := N) * I.P.W.ib)
      (pickRule I.cc) I.cntLayout (serialRowIn I.cntLayout (nE (N := N) * I.P.W.ib) w)))
    (t : ℕ) (ht : t < I.depth) (e : N.E) :
    (∑ i : Fin (pickKB I.cc), if w.getD (I.cOff + ((t * I.Wc + (I.Wc - 1)) * (I.CS + 2) +
        (pickOut I.cc (eIdx N e) i : ℕ))) false then 2 ^ (i : ℕ) else 0) =
      (ratTemplatePickGE T (recV 0 I.depth (I.recOf w) (t + 1)) e : ℕ) := by
  set q := nE (N := N) * I.P.W.ib
  set rowIn := serialRowIn I.cntLayout q w
  let inc : ℕ → Fin I.cc.nE → ℕ := fun b e' => (I.recOf w (b + 1)).inc ((eIdx N).symm e')
  have hrow : ∀ b (e' : Fin I.cc.nE) (t' : Fin I.cc.ib),
      rowIn b ⟨e'.1 * I.cc.ib + t'.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left t'.2 (e'.1 * I.cc.ib))
          (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul e'.1 I.cc.ib).symm)
            (Nat.mul_le_mul_right I.cc.ib e'.2))⟩ = (inc b e').testBit t'.1 := by
    intro b e' t'
    simp only [rowIn, serialRowIn, inc, recOf, testBit_bitsVal]
    rw [decide_eq_true (show (t' : ℕ) < I.P.W.ib from t'.2), Bool.true_and]
    have hee : ((eIdx N ((eIdx N).symm e') : Fin (Fintype.card N.E)) : ℕ) = (e' : ℕ) :=
      congrArg Fin.val (Equiv.apply_symm_apply (eIdx N) e')
    rw [hee]
    congr 1
    simp only [cntLayout, recOff, cc, pickConstsOf]
    rw [Nat.succ_mul]
    ring
  have key := pickRule_correct I.cc I.depth I.Wc hd hWc inc
    (fun b e' => bitsVal_lt _ _ _) rowIn hrow
    (serialFill I.CS q (pickRule I.cc) I.cntLayout rowIn)
    (fun b hb i hi => serialFill_eq I.CS q (pickRule I.cc) I.cntLayout rowIn hb hi)
    t ht (eIdx N e)
  rw [I.cntPick_eq_pickGE hd inc (I.recOf w) (fun _ _ => rfl)] at key
  rw [← key]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (pickOut I.cc (eIdx N e) i : ℕ) < I.CS := (pickOut I.cc (eIdx N e) i).2
  have hidx : (t * I.Wc + (I.Wc - 1)) * (I.CS + 2) + (pickOut I.cc (eIdx N e) i : ℕ) <
      I.cntSize := by
    have h1 : t * I.Wc + (I.Wc - 1) < I.depth * I.Wc := by
      have : (t + 1) * I.Wc ≤ I.depth * I.Wc := Nat.mul_le_mul_right _ ht
      rw [Nat.succ_mul] at this; omega
    have h2 : (t * I.Wc + (I.Wc - 1)) * (I.CS + 2) + (I.CS + 2) ≤
        I.depth * I.Wc * (I.CS + 2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
    unfold cntSize; omega
  have hval : w.getD (I.cOff + ((t * I.Wc + (I.Wc - 1)) * (I.CS + 2) +
      (pickOut I.cc (eIdx N e) i : ℕ))) false =
      serialFill I.CS q (pickRule I.cc) I.cntLayout rowIn t (I.Wc - 1)
        (pickOut I.cc (eIdx N e) i) :=
    (hreg _ hidx).trans (serialEnc_payload I.CS q (pickRule I.cc) I.cntLayout rowIn t
      (show I.Wc - 1 < I.cntLayout.W by simp only [cntLayout]; omega) _)
  rw [hval]

end S1Inst

end Superlinear.CompressionBridge
