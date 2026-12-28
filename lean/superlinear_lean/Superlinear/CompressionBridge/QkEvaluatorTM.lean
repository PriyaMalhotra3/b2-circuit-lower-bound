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

public import Superlinear.ComputationBridge.UniversalNPAndDiag
public import Superlinear.CompressionBridge.TermCircuitDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-State `Q_k` Evaluator TM for `TermCircuit` (`compression.md §8`)

Constructs a fixed-state (`vTM = 27 ≤ 48`) `Q_k` Turing machine transition table, data encoder
`encodeTermCircuitForQk`, and length bound `qkEvalTotalLen` that evaluate the `ZMod 2` parity of
any well-formed `TermCircuit` over its `c.numHid` hidden variables.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ## Section 1: Fixed-State `Q_k` Turing Machine (`vTM = 27 ≤ 48`) -/

/-- Fixed number of non-halting TM states (`≤ 48`, independent of `c` and `k`). -/
def vTM : ℕ := 27

/-- Accepting halting state index (`vTM`). -/
def stAccept : ℕ := vTM

/-- Rejecting halting state index (`vTM + 1`). -/
def stReject : ℕ := vTM + 1

/-- Control states of the fixed `TermCircuit` evaluator TM. -/
inductive EvalState : Type
  | init
  | readInTag
  | readInBit
  | copyHid
  | seek1
  | ret1_0
  | ret1_1
  | seek2_0
  | seek2_1
  | ret2_00
  | ret2_01
  | ret2_10
  | ret2_11
  | ttRead0
  | ttWait1_1
  | ttRead1
  | ttWait2_2
  | ttWait1_2
  | ttRead2
  | ttWait3_3
  | ttWait2_3
  | ttWait1_3
  | ttRead3
  | ttSkip3
  | ttSkip2
  | ttSkip1
  | checkOut
  deriving DecidableEq, Repr

/-- Next-state target of an `EvalState` transition (`eval st`, `accept`, or `reject`). -/
inductive EvalNext : Type
  | eval (s : EvalState)
  | accept
  | reject
  deriving DecidableEq, Repr

/-- Map `EvalState` to `0 .. 26`. -/
def EvalState.toNat : EvalState → ℕ
  | .init => 0
  | .readInTag => 1
  | .readInBit => 2
  | .copyHid => 3
  | .seek1 => 4
  | .ret1_0 => 5
  | .ret1_1 => 6
  | .seek2_0 => 7
  | .seek2_1 => 8
  | .ret2_00 => 9
  | .ret2_01 => 10
  | .ret2_10 => 11
  | .ret2_11 => 12
  | .ttRead0 => 13
  | .ttWait1_1 => 14
  | .ttRead1 => 15
  | .ttWait2_2 => 16
  | .ttWait1_2 => 17
  | .ttRead2 => 18
  | .ttWait3_3 => 19
  | .ttWait2_3 => 20
  | .ttWait1_3 => 21
  | .ttRead3 => 22
  | .ttSkip3 => 23
  | .ttSkip2 => 24
  | .ttSkip1 => 25
  | .checkOut => 26

/-- Partial inverse of `EvalState.toNat` on `0 .. 26`. -/
def evalStateOfNat : ℕ → Option EvalState
  | 0 => some .init
  | 1 => some .readInTag
  | 2 => some .readInBit
  | 3 => some .copyHid
  | 4 => some .seek1
  | 5 => some .ret1_0
  | 6 => some .ret1_1
  | 7 => some .seek2_0
  | 8 => some .seek2_1
  | 9 => some .ret2_00
  | 10 => some .ret2_01
  | 11 => some .ret2_10
  | 12 => some .ret2_11
  | 13 => some .ttRead0
  | 14 => some .ttWait1_1
  | 15 => some .ttRead1
  | 16 => some .ttWait2_2
  | 17 => some .ttWait1_2
  | 18 => some .ttRead2
  | 19 => some .ttWait3_3
  | 20 => some .ttWait2_3
  | 21 => some .ttWait1_3
  | 22 => some .ttRead3
  | 23 => some .ttSkip3
  | 24 => some .ttSkip2
  | 25 => some .ttSkip1
  | 26 => some .checkOut
  | _ => none

lemma EvalState.toNat_lt (s : EvalState) : s.toNat < vTM := by
  cases s <;> decide

lemma evalStateOfNat_toNat (s : EvalState) : evalStateOfNat s.toNat = some s := by
  cases s <;> rfl

/-- Map `EvalNext` to `0 .. vTM + 1`. -/
def EvalNext.toNat : EvalNext → ℕ
  | .eval s => s.toNat
  | .accept => stAccept
  | .reject => stReject

lemma EvalNext.toNat_lt (n : EvalNext) : n.toNat < vTM + 2 := by
  cases n with
  | eval s => exact Nat.lt_trans s.toNat_lt (by decide)
  | accept => decide
  | reject => decide

/-- Compact transition specification returning `EvalNext`. -/
structure EvalStep where
  writeWork : WorkSym
  moveData : TapeMove
  moveWit : TapeMove
  moveWork : TapeMove
  next : EvalNext
  deriving DecidableEq, Repr

/-- Convert `EvalStep` into `Superlinear.TransEntry`. -/
def EvalStep.toTransEntry (st : EvalStep) : TransEntry :=
  ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork, st.next.toNat⟩

/-- Default rejecting step keeping work-tape cell unchanged. -/
def rejectStep (wks : WorkSym) : EvalStep :=
  ⟨wks, .stay, .stay, .stay, .reject⟩

/-- Deterministic transition function of the `TermCircuit` evaluator TM. -/
def evalStep (s : EvalState) (ds ws : TapeSym) (wks : WorkSym) : EvalStep :=
  match s with
  | .init =>
    match ds, ws, wks with
    | .leftEnd, .leftEnd, .blank => ⟨.blank, .right, .right, .right, .eval .readInTag⟩
    | _, _, _ => rejectStep wks
  | .readInTag =>
    match ds with
    | .bit1 => ⟨wks, .right, .stay, .stay, .eval .readInBit⟩
    | .bit0 => ⟨wks, .right, .stay, .stay, .eval .copyHid⟩
    | _ => rejectStep wks
  | .readInBit =>
    match ds with
    | .bit0 => ⟨.zero, .right, .stay, .right, .eval .readInTag⟩
    | .bit1 => ⟨.one, .right, .stay, .right, .eval .readInTag⟩
    | _ => rejectStep wks
  | .copyHid =>
    match ds, ws with
    | .bit1, .bit0 => ⟨.zero, .right, .right, .right, .eval .copyHid⟩
    | .bit1, .bit1 => ⟨.one, .right, .right, .right, .eval .copyHid⟩
    | .bit0, _ => ⟨wks, .right, .stay, .stay, .eval .seek1⟩
    | _, _ => rejectStep wks
  | .seek1 =>
    match ds, wks with
    | .bit1, _ => ⟨wks, .right, .stay, .left, .eval .seek1⟩
    | .bit0, .zero => ⟨.zero, .right, .stay, .right, .eval .ret1_0⟩
    | .bit0, .one => ⟨.one, .right, .stay, .right, .eval .ret1_1⟩
    | .rightEnd, _ => ⟨wks, .stay, .stay, .left, .eval .checkOut⟩
    | _, _ => rejectStep wks
  | .ret1_0 =>
    match wks with
    | .blank => ⟨.blank, .stay, .stay, .stay, .eval .seek2_0⟩
    | _ => ⟨wks, .stay, .stay, .right, .eval .ret1_0⟩
  | .ret1_1 =>
    match wks with
    | .blank => ⟨.blank, .stay, .stay, .stay, .eval .seek2_1⟩
    | _ => ⟨wks, .stay, .stay, .right, .eval .ret1_1⟩
  | .seek2_0 =>
    match ds, wks with
    | .bit1, _ => ⟨wks, .right, .stay, .left, .eval .seek2_0⟩
    | .bit0, .zero => ⟨.zero, .right, .stay, .right, .eval .ret2_00⟩
    | .bit0, .one => ⟨.one, .right, .stay, .right, .eval .ret2_01⟩
    | _, _ => rejectStep wks
  | .seek2_1 =>
    match ds, wks with
    | .bit1, _ => ⟨wks, .right, .stay, .left, .eval .seek2_1⟩
    | .bit0, .zero => ⟨.zero, .right, .stay, .right, .eval .ret2_10⟩
    | .bit0, .one => ⟨.one, .right, .stay, .right, .eval .ret2_11⟩
    | _, _ => rejectStep wks
  | .ret2_00 =>
    match wks with
    | .blank => ⟨.blank, .stay, .stay, .stay, .eval .ttRead0⟩
    | _ => ⟨wks, .stay, .stay, .right, .eval .ret2_00⟩
  | .ret2_01 =>
    match wks with
    | .blank => ⟨.blank, .stay, .stay, .stay, .eval .ttWait1_1⟩
    | _ => ⟨wks, .stay, .stay, .right, .eval .ret2_01⟩
  | .ret2_10 =>
    match wks with
    | .blank => ⟨.blank, .stay, .stay, .stay, .eval .ttWait2_2⟩
    | _ => ⟨wks, .stay, .stay, .right, .eval .ret2_10⟩
  | .ret2_11 =>
    match wks with
    | .blank => ⟨.blank, .stay, .stay, .stay, .eval .ttWait3_3⟩
    | _ => ⟨wks, .stay, .stay, .right, .eval .ret2_11⟩
  | .ttRead0 =>
    match ds with
    | .bit0 => ⟨.zero, .right, .stay, .right, .eval .ttSkip3⟩
    | .bit1 => ⟨.one, .right, .stay, .right, .eval .ttSkip3⟩
    | _ => rejectStep wks
  | .ttWait1_1 => ⟨wks, .right, .stay, .stay, .eval .ttRead1⟩
  | .ttRead1 =>
    match ds with
    | .bit0 => ⟨.zero, .right, .stay, .right, .eval .ttSkip2⟩
    | .bit1 => ⟨.one, .right, .stay, .right, .eval .ttSkip2⟩
    | _ => rejectStep wks
  | .ttWait2_2 => ⟨wks, .right, .stay, .stay, .eval .ttWait1_2⟩
  | .ttWait1_2 => ⟨wks, .right, .stay, .stay, .eval .ttRead2⟩
  | .ttRead2 =>
    match ds with
    | .bit0 => ⟨.zero, .right, .stay, .right, .eval .ttSkip1⟩
    | .bit1 => ⟨.one, .right, .stay, .right, .eval .ttSkip1⟩
    | _ => rejectStep wks
  | .ttWait3_3 => ⟨wks, .right, .stay, .stay, .eval .ttWait2_3⟩
  | .ttWait2_3 => ⟨wks, .right, .stay, .stay, .eval .ttWait1_3⟩
  | .ttWait1_3 => ⟨wks, .right, .stay, .stay, .eval .ttRead3⟩
  | .ttRead3 =>
    match ds with
    | .bit0 => ⟨.zero, .right, .stay, .right, .eval .seek1⟩
    | .bit1 => ⟨.one, .right, .stay, .right, .eval .seek1⟩
    | _ => rejectStep wks
  | .ttSkip3 => ⟨wks, .right, .stay, .stay, .eval .ttSkip2⟩
  | .ttSkip2 => ⟨wks, .right, .stay, .stay, .eval .ttSkip1⟩
  | .ttSkip1 => ⟨wks, .right, .stay, .stay, .eval .seek1⟩
  | .checkOut =>
    match wks with
    | .one => ⟨.one, .stay, .stay, .stay, .accept⟩
    | _ => ⟨wks, .stay, .stay, .stay, .reject⟩

/-- Numeric-state transition table for `Q_k` encoding. -/
def qkTrans (q : ℕ) (ds ws : TapeSym) (wks : WorkSym) : TransEntry :=
  match evalStateOfNat q with
  | some s => (evalStep s ds ws wks).toTransEntry
  | none => ⟨wks, .stay, .stay, .stay, stReject⟩

lemma qkTrans_evalState (s : EvalState) (ds ws : TapeSym) (wks : WorkSym) :
    qkTrans s.toNat ds ws wks = (evalStep s ds ws wks).toTransEntry := by
  simp [qkTrans, evalStateOfNat_toNat]

lemma qkTrans_nextState_lt (q : ℕ) (ds ws : TapeSym) (wks : WorkSym) :
    (qkTrans q ds ws wks).nextState < vTM + 2 := by
  unfold qkTrans
  cases evalStateOfNat q with
  | none => simp [stReject, vTM]
  | some s => exact (evalStep s ds ws wks).next.toNat_lt

/-! ## Section 2: Data Encoder and Length Bounds -/

/-- Encode `xIn : Fin numIn → Bool` as `1 b` pairs followed by a `0` delimiter. -/
def encodeXIn (numIn : ℕ) (xIn : Fin numIn → Bool) : List Bool :=
  (List.ofFn xIn).flatMap (fun b => [true, b]) ++ [false]

/-- Encode the `1^(numHid) 0` unary marker for copying `numHid` bits from `yAssign`. -/
def encodeHidMarker (numHid : ℕ) : List Bool :=
  List.replicate numHid true ++ [false]

/-- Encode one `TermGate` at wire count `curLen`: unary `dist1`, `0`, unary `dist2`, `0`,
and 4 truth-table bits. -/
def encodeGate (curLen : ℕ) (g : TermGate) : List Bool :=
  List.replicate (curLen - g.in1) true ++ [false] ++
    List.replicate (curLen - g.in2) true ++ [false] ++
    [g.tt false false, g.tt false true, g.tt true false, g.tt true true]

/-- Encode a list of `TermGate`s sequentially starting at wire count `curLen`. -/
def encodeGates (curLen : ℕ) : List TermGate → List Bool
  | [] => []
  | g :: gs => encodeGate curLen g ++ encodeGates (curLen + 1) gs

/-- Full `xData` bitstring for `(c, xIn)`. -/
def encodeTermData (c : TermCircuit) (xIn : Fin c.numIn → Bool) : List Bool :=
  encodeXIn c.numIn xIn ++ encodeHidMarker c.numHid ++
    encodeGates (c.numIn + c.numHid) c.gates

/-- Explicit gate-encoding bit length starting from `curLen`. -/
def qkEvalGatesLen (curLen : ℕ) : List TermGate → ℕ
  | [] => 0
  | g :: gs => (curLen - g.in1) + (curLen - g.in2) + 6 + qkEvalGatesLen (curLen + 1) gs

/-- Explicit `xData` bit length for `c` (independent of `xIn`). -/
def qkEvalDataLen (c : TermCircuit) : ℕ :=
  (2 * c.numIn + 1) + (c.numHid + 1) + qkEvalGatesLen (c.numIn + c.numHid) c.gates

/-- Header bit length `3 l + 48 * vTM * (8 + l)` in `Q_k` for `vTM = 27`. -/
def qkEvalHdrLen (k : ℕ) : ℕ :=
  let l := Nat.clog 2 (k + 2)
  3 * l + 48 * vTM * (8 + l)

/-- Explicit total encoded length in `Fin k` for `(c, k)`. -/
def qkEvalTotalLen (c : TermCircuit) (k : ℕ) : ℕ :=
  qkEvalHdrLen k + qkEvalDataLen c

lemma encodeXIn_length (numIn : ℕ) (xIn : Fin numIn → Bool) :
    (encodeXIn numIn xIn).length = 2 * numIn + 1 := by
  unfold encodeXIn
  have hflat : ∀ (l : List Bool), (l.flatMap (fun b => [true, b])).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih => simp [ih]; omega
  rw [List.length_append, hflat, List.length_ofFn, List.length_singleton]

lemma encodeHidMarker_length (numHid : ℕ) :
    (encodeHidMarker numHid).length = numHid + 1 := by
  simp [encodeHidMarker]

lemma encodeGate_length (curLen : ℕ) (g : TermGate) :
    (encodeGate curLen g).length = (curLen - g.in1) + (curLen - g.in2) + 6 := by
  simp [encodeGate]
  omega

lemma encodeGates_length (curLen : ℕ) (gs : List TermGate) :
    (encodeGates curLen gs).length = qkEvalGatesLen curLen gs := by
  induction gs generalizing curLen with
  | nil => simp [encodeGates, qkEvalGatesLen]
  | cons g gs ih =>
    simp [encodeGates, qkEvalGatesLen, encodeGate_length, ih]

lemma encodeTermData_length (c : TermCircuit) (xIn : Fin c.numIn → Bool) :
    (encodeTermData c xIn).length = qkEvalDataLen c := by
  simp [encodeTermData, qkEvalDataLen, encodeXIn_length, encodeHidMarker_length,
    encodeGates_length, Nat.add_assoc]

lemma qkEvalGatesLen_ge (curLen : ℕ) (gs : List TermGate) :
    6 * gs.length ≤ qkEvalGatesLen curLen gs := by
  induction gs generalizing curLen with
  | nil => simp [qkEvalGatesLen]
  | cons g gs ih =>
    have h := ih (curLen + 1)
    simp [qkEvalGatesLen]
    omega

lemma qkEvalGatesLen_le (curLen : ℕ) (gs : List TermGate) :
    qkEvalGatesLen curLen gs ≤
      2 * gs.length * (curLen + gs.length) + 6 * gs.length := by
  induction gs generalizing curLen with
  | nil => simp [qkEvalGatesLen]
  | cons g gs ih =>
    have h := ih (curLen + 1)
    have hstep : (curLen - g.in1) + (curLen - g.in2) + 6 ≤ 2 * curLen + 6 := by omega
    simp only [qkEvalGatesLen, List.length_cons]
    nlinarith

/-- Explicit `O((c.numIn + c.numHid + c.gates.length)^2 + Nat.clog 2 (k + 2))` upper bound on
`qkEvalTotalLen c k`. -/
theorem qkEvalTotalLen_le (c : TermCircuit) (k : ℕ) :
    qkEvalTotalLen c k ≤
      2 * (c.numIn + c.numHid + c.gates.length) ^ 2 +
        8 * (c.numIn + c.numHid + c.gates.length) +
        1299 * Nat.clog 2 (k + 2) + 10370 := by
  unfold qkEvalTotalLen qkEvalHdrLen qkEvalDataLen
  dsimp only
  have hhdr : 3 * Nat.clog 2 (k + 2) + 48 * vTM * (8 + Nat.clog 2 (k + 2)) =
      1299 * Nat.clog 2 (k + 2) + 10368 := by
    unfold vTM; ring
  have hg := qkEvalGatesLen_le (c.numIn + c.numHid) c.gates
  set S := c.numIn + c.numHid + c.gates.length
  have h1 : 2 * c.gates.length * S + 6 * c.gates.length ≤ 2 * S * S + 6 * S := by
    have hlen : c.gates.length ≤ S := by omega
    nlinarith
  have h2 : 2 * c.numIn + 1 + (c.numHid + 1) ≤ 2 * S + 2 := by omega
  rw [hhdr]
  linarith [hg, h1, h2, show S * S = S ^ 2 by ring]

lemma numWires_le_dataLen (c : TermCircuit) (hwf : c.WellFormed) :
    1 + c.numIn + c.numHid + c.gates.length ≤ qkEvalDataLen c := by
  have h1 : 1 ≤ c.gates.length := hwf.1
  have h2 := qkEvalGatesLen_ge (c.numIn + c.numHid) c.gates
  unfold qkEvalDataLen
  omega

/-- Bit `idx` of the serialized `Q_k` instance encoding `(k, d, h, qkTrans, data)`. -/
def encodeTermProgBit (k d h : ℕ) (data : List Bool) (idx : ℕ) : Bool :=
  let l := Nat.clog 2 (k + 2)
  let hdr := qkEvalHdrLen k
  if idx < l then vTM.testBit (l - 1 - idx)
  else if idx < 2 * l then d.testBit (l - 1 - (idx - l))
  else if idx < 3 * l then h.testBit (l - 1 - (idx - 2 * l))
  else if idx < hdr then
    let rel := idx - 3 * l
    let ew := 8 + l
    let entIdx := rel / ew
    let bitIdx := rel % ew
    let q := entIdx / 48
    let rem := entIdx % 48
    let ds := tapeSymOfOrd (rem / 12)
    let ws := tapeSymOfOrd ((rem % 12) / 3)
    let wks := workSymOfOrd (rem % 3)
    let tr := qkTrans q ds ws wks
    match bitIdx with
    | 0 => (encodeWorkSym tr.writeWork).1
    | 1 => (encodeWorkSym tr.writeWork).2
    | 2 => (encodeTapeMove tr.moveData).1
    | 3 => (encodeTapeMove tr.moveData).2
    | 4 => (encodeTapeMove tr.moveWit).1
    | 5 => (encodeTapeMove tr.moveWit).2
    | 6 => (encodeTapeMove tr.moveWork).1
    | 7 => (encodeTapeMove tr.moveWork).2
    | j + 8 => tr.nextState.testBit (l - 1 - j)
  else if idx < hdr + d then
    data.getD (idx - hdr) false
  else false

/-- Full `Fin k → Bool` instance encoding `(c, xIn)` for `qLang k`. -/
def encodeTermCircuitForQk (k : ℕ) (c : TermCircuit) (xIn : Fin c.numIn → Bool) :
    Fin k → Bool :=
  let data := encodeTermData c xIn
  fun idx => encodeTermProgBit k data.length c.numHid data idx.val

/-! ## Section 3: Header & Single-Step Reduction for `qRunVM` -/

private lemma readFinBE_encodeTermProgBit {k d h : ℕ} {data : List Bool}
    (hk : 48 ≤ k) (hh : h ≤ k) (htot : qkEvalHdrLen k + d ≤ k) :
    let x : Fin k → Bool := fun idx => encodeTermProgBit k d h data idx.val
    let l := Nat.clog 2 (k + 2)
    readFinBE x l 0 = vTM ∧ readFinBE x l l = d ∧ readFinBE x l (2 * l) = h := by
  intro x l
  have hpow : k + 2 ≤ 2 ^ l := Nat.le_pow_clog (by decide) (k + 2)
  have hl3 : 3 * l ≤ qkEvalHdrLen k := by unfold qkEvalHdrLen; dsimp only; omega
  have hv_pow : vTM < 2 ^ l := by unfold vTM; omega
  have hd_pow : d < 2 ^ l := by omega
  have hh_pow : h < 2 ^ l := by omega
  refine ⟨?_, ?_, ?_⟩
  · apply readBigEndian_encode hv_pow
    intro j hj
    dsimp only [l] at hj
    have hjk : j < k := by omega
    rw [Nat.zero_add]
    simp only [x, encodeTermProgBit, dif_pos hjk, if_pos hj]
    rfl
  · apply readBigEndian_encode hd_pow
    intro j hj
    have hjk : l + j < k := by omega
    dsimp only [l] at hj
    have h1 : ¬ Nat.clog 2 (k + 2) + j < Nat.clog 2 (k + 2) := by omega
    have h2 : Nat.clog 2 (k + 2) + j < 2 * Nat.clog 2 (k + 2) := by omega
    simp only [dif_pos hjk, x, encodeTermProgBit]
    rw [if_neg h1, if_pos h2, Nat.add_sub_cancel_left]
  · apply readBigEndian_encode hh_pow
    intro j hj
    have hjk : 2 * l + j < k := by omega
    dsimp only [l] at hj
    have h1 : ¬ 2 * Nat.clog 2 (k + 2) + j < Nat.clog 2 (k + 2) := by omega
    have h2 : ¬ 2 * Nat.clog 2 (k + 2) + j < 2 * Nat.clog 2 (k + 2) := by omega
    have h3 : 2 * Nat.clog 2 (k + 2) + j < 3 * Nat.clog 2 (k + 2) := by omega
    simp only [dif_pos hjk, x, encodeTermProgBit]
    rw [if_neg h1, if_neg h2, if_pos h3]
    congr 1; omega

private lemma qRunVM_step_evalStep {k d h : ℕ} {data : List Bool}
    (hk : 48 ≤ k) (htot : qkEvalHdrLen k + d ≤ k)
    (xData yAssign : ℕ → Bool) (rem' : ℕ)
    (s : EvalState) (dh wh kh : ℕ) (wt : Fin (k + 1) → WorkSym) :
    let prog : Fin k → Bool := fun idx => encodeTermProgBit k d h data idx.val
    let ds := readEndmarkedTape xData d dh
    let ws := readEndmarkedTape yAssign k wh
    let wks := if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else WorkSym.blank
    let st := evalStep s ds ws wks
    qRunVM vTM d k prog xData yAssign (rem' + 1) ⟨s.toNat, dh, wh, kh, wt⟩ =
      match st.next with
      | .accept =>
        match stepHead dh (d + 1) st.moveData,
              stepHead wh (k + 1) st.moveWit,
              stepHead kh k st.moveWork with
        | some _, some _, some _ => true
        | _, _, _ => false
      | .reject => false
      | .eval s' =>
        match stepHead dh (d + 1) st.moveData,
              stepHead wh (k + 1) st.moveWit,
              stepHead kh k st.moveWork with
        | some dh', some wh', some kh' =>
          let wt' := if hk1 : kh < k + 1 then Function.update wt ⟨kh, hk1⟩ st.writeWork else wt
          qRunVM vTM d k prog xData yAssign rem' ⟨s'.toNat, dh', wh', kh', wt'⟩
        | _, _, _ => false := by
  intro prog ds ws wks st
  have hs_lt : s.toNat < vTM := s.toNat_lt
  have hs_ne1 : s.toNat ≠ vTM := Nat.ne_of_lt hs_lt
  have hs_ne2 : s.toNat ≠ vTM + 1 := by omega
  rw [qRunVM]
  simp only [hs_ne1, ↓reduceIte, hs_ne2, hs_lt]
  set l := Nat.clog 2 (k + 2)
  set entIdx := s.toNat * 48 + tapeSymOrd ds * 12 + tapeSymOrd ws * 3 + workSymOrd wks
  set ew := 8 + l
  set off := 3 * l + entIdx * ew
  set f : ℕ → Bool := fun idx => if hidx : idx < k then prog ⟨idx, hidx⟩ else false
  have hds := tapeSymOrd_lt ds
  have hws := tapeSymOrd_lt ws
  have hwks := workSymOrd_lt wks
  have hent : entIdx < 48 * vTM := by
    dsimp only [entIdx]; omega
  have hbit : ∀ j < ew, f (off + j) =
      match j with
      | 0 => (encodeWorkSym st.toTransEntry.writeWork).1
      | 1 => (encodeWorkSym st.toTransEntry.writeWork).2
      | 2 => (encodeTapeMove st.toTransEntry.moveData).1
      | 3 => (encodeTapeMove st.toTransEntry.moveData).2
      | 4 => (encodeTapeMove st.toTransEntry.moveWit).1
      | 5 => (encodeTapeMove st.toTransEntry.moveWit).2
      | 6 => (encodeTapeMove st.toTransEntry.moveWork).1
      | 7 => (encodeTapeMove st.toTransEntry.moveWork).2
      | m + 8 => st.toTransEntry.nextState.testBit (l - 1 - m) := by
    intro j hj
    have hlt_hdr : off + j < qkEvalHdrLen k := by
      dsimp only [off, ew, qkEvalHdrLen]
      dsimp only [ew] at hj
      have hmul : (entIdx + 1) * (8 + Nat.clog 2 (k + 2)) ≤
          48 * vTM * (8 + Nat.clog 2 (k + 2)) :=
        Nat.mul_le_mul_right _ hent
      dsimp only [l] at hj ⊢
      nlinarith
    have hlt_k : off + j < k := by omega
    have h1 : ¬ off + j < Nat.clog 2 (k + 2) := by dsimp only [off, l]; omega
    have h2 : ¬ off + j < 2 * Nat.clog 2 (k + 2) := by dsimp only [off, l]; omega
    have h3 : ¬ off + j < 3 * Nat.clog 2 (k + 2) := by dsimp only [off, l]; omega
    have hsub : off + j - 3 * l = j + ew * entIdx := by
      dsimp only [off]
      rw [Nat.mul_comm entIdx ew]
      omega
    have hew_pos : 0 < ew := by dsimp only [ew]; omega
    have hdiv : (off + j - 3 * l) / ew = entIdx := by
      rw [hsub, Nat.add_mul_div_left _ _ hew_pos, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hmod : (off + j - 3 * l) % ew = j := by
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have hq_div : entIdx / 48 = s.toNat := by dsimp only [entIdx]; omega
    have hrem : entIdx % 48 = tapeSymOrd ds * 12 + tapeSymOrd ws * 3 + workSymOrd wks := by
      dsimp only [entIdx]; omega
    have hds_div : (entIdx % 48) / 12 = tapeSymOrd ds := by rw [hrem]; omega
    have hws_div : ((entIdx % 48) % 12) / 3 = tapeSymOrd ws := by rw [hrem]; omega
    have hwks_mod : (entIdx % 48) % 3 = workSymOrd wks := by rw [hrem]; omega
    dsimp only [f, prog, encodeTermProgBit]
    rw [dif_pos hlt_k, if_neg h1, if_neg h2, if_neg h3, if_pos hlt_hdr]
    have hmod' : (off + j - 3 * Nat.clog 2 (k + 2)) % (8 + Nat.clog 2 (k + 2)) = j := hmod
    have hdiv' : (off + j - 3 * Nat.clog 2 (k + 2)) / (8 + Nat.clog 2 (k + 2)) = entIdx := hdiv
    rw [hmod', hdiv', hq_div, hds_div, hws_div, hwks_mod,
      tapeSymOfOrd_tapeSymOrd, tapeSymOfOrd_tapeSymOrd,
      workSymOfOrd_workSymOrd, qkTrans_evalState]
  have hf0 : f off = (encodeWorkSym st.toTransEntry.writeWork).1 := by
    simpa using hbit 0 (by dsimp only [ew]; omega)
  have hf1 : f (off + 1) = (encodeWorkSym st.toTransEntry.writeWork).2 :=
    hbit 1 (by dsimp only [ew]; omega)
  have hf2 : f (off + 2) = (encodeTapeMove st.toTransEntry.moveData).1 :=
    hbit 2 (by dsimp only [ew]; omega)
  have hf3 : f (off + 3) = (encodeTapeMove st.toTransEntry.moveData).2 :=
    hbit 3 (by dsimp only [ew]; omega)
  have hf4 : f (off + 4) = (encodeTapeMove st.toTransEntry.moveWit).1 :=
    hbit 4 (by dsimp only [ew]; omega)
  have hf5 : f (off + 5) = (encodeTapeMove st.toTransEntry.moveWit).2 :=
    hbit 5 (by dsimp only [ew]; omega)
  have hf6 : f (off + 6) = (encodeTapeMove st.toTransEntry.moveWork).1 :=
    hbit 6 (by dsimp only [ew]; omega)
  have hf7 : f (off + 7) = (encodeTapeMove st.toTransEntry.moveWork).2 :=
    hbit 7 (by dsimp only [ew]; omega)
  have hns_lt : st.toTransEntry.nextState < vTM + 2 := st.next.toNat_lt
  have hpow : st.toTransEntry.nextState < 2 ^ l := by
    have : k + 2 ≤ 2 ^ l := Nat.le_pow_clog (by decide) (k + 2)
    have : vTM + 2 ≤ k + 2 := by unfold vTM; omega
    omega
  have hbe : readBigEndian l f (off + 8) = st.toTransEntry.nextState := by
    apply readBigEndian_encode hpow
    intro m hm
    have h := hbit (m + 8) (by dsimp only [ew]; omega)
    rw [show off + (m + 8) = off + 8 + m by omega] at h
    exact h
  change (match decodeWorkSym (f off) (f (off + 1)),
        decodeTapeMove (f (off + 2)) (f (off + 3)),
        decodeTapeMove (f (off + 4)) (f (off + 5)),
        decodeTapeMove (f (off + 6)) (f (off + 7)) with
    | some ww, some md, some mw, some mk =>
      let ns := readBigEndian l f (off + 8)
      if ns < vTM + 2 then
        match stepHead dh (d + 1) md,
              stepHead wh (k + 1) mw,
              stepHead kh k mk with
        | some dh', some wh', some kh' =>
          let wt' := if hk1 : kh < k + 1 then Function.update wt ⟨kh, hk1⟩ ww else wt
          qRunVM vTM d k prog xData yAssign rem' ⟨ns, dh', wh', kh', wt'⟩
        | _, _, _ => false
      else false
    | _, _, _, _ => false) = _
  rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7,
    decodeWorkSym_encodeWorkSym, decodeTapeMove_encodeTapeMove,
    decodeTapeMove_encodeTapeMove, decodeTapeMove_encodeTapeMove]
  dsimp only
  rw [hbe, if_pos hns_lt]
  change (match stepHead dh (d + 1) st.moveData,
        stepHead wh (k + 1) st.moveWit,
        stepHead kh k st.moveWork with
    | some dh', some wh', some kh' =>
      let wt' := if hk1 : kh < k + 1 then Function.update wt ⟨kh, hk1⟩ st.writeWork else wt
      qRunVM vTM d k prog xData yAssign rem' ⟨st.next.toNat, dh', wh', kh', wt'⟩
    | _, _, _ => false) = _
  cases hnext : st.next with
  | accept =>
    dsimp only [EvalNext.toNat, stAccept]
    cases stepHead dh (d + 1) st.moveData <;> cases stepHead wh (k + 1) st.moveWit <;>
      cases stepHead kh k st.moveWork <;> (try rfl)
    dsimp only; rw [qRunVM.eq_def]; simp
  | reject =>
    dsimp only [EvalNext.toNat, stReject]
    cases stepHead dh (d + 1) st.moveData <;> cases stepHead wh (k + 1) st.moveWit <;>
      cases stepHead kh k st.moveWork <;> (try rfl)
    dsimp only; rw [qRunVM.eq_def]; simp
  | eval s' => rfl

/-! ## Section 4: Work-Tape Construction and Phase Simulation Lemmas -/

/-- Canonical `WorkSym` tape representing wire list `wires` at indices `1 .. wires.length`. -/
def tapeOfWires (k : ℕ) (wires : List Bool) : Fin (k + 1) → WorkSym := fun idx =>
  if idx.val = 0 then WorkSym.blank
  else if idx.val ≤ wires.length then
    if wires.getD (idx.val - 1) false then WorkSym.one else WorkSym.zero
  else WorkSym.blank

lemma tapeOfWires_nil (k : ℕ) :
    tapeOfWires k [] = fun _ => WorkSym.blank := by
  funext idx
  unfold tapeOfWires
  by_cases h0 : idx.val = 0
  · simp [h0]
  · simp [h0]

lemma tapeOfWires_read_lt {k : ℕ} (wires : List Bool) {j : ℕ} (hj : j < wires.length)
    (hk1 : 1 + j < k + 1) :
    tapeOfWires k wires ⟨1 + j, hk1⟩ =
      if wires.getD j false then WorkSym.one else WorkSym.zero := by
  unfold tapeOfWires
  have h2 : 1 + j ≤ wires.length := by omega
  simp [h2]

lemma tapeOfWires_read_ge {k : ℕ} (wires : List Bool) {j : ℕ} (hj : wires.length ≤ j)
    (hk1 : 1 + j < k + 1) :
    tapeOfWires k wires ⟨1 + j, hk1⟩ = WorkSym.blank := by
  unfold tapeOfWires
  have h2 : ¬ 1 + j ≤ wires.length := by omega
  simp [h2]

lemma tapeOfWires_update {k : ℕ} (wires : List Bool) (b : Bool)
    (hk1 : 1 + wires.length < k + 1) :
    Function.update (tapeOfWires k wires) ⟨1 + wires.length, hk1⟩
      (if b then WorkSym.one else WorkSym.zero) = tapeOfWires k (wires ++ [b]) := by
  funext idx
  by_cases hidx : idx = ⟨1 + wires.length, hk1⟩
  · subst hidx
    rw [Function.update_self]
    unfold tapeOfWires
    have h2 : 1 + wires.length ≤ wires.length + 1 := by omega
    simp [h2, List.getD_eq_getElem?_getD]
  · rw [Function.update_of_ne hidx]
    unfold tapeOfWires
    have hne : idx.val ≠ 1 + wires.length := fun h => hidx (Fin.ext h)
    by_cases h0 : idx.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, List.length_append, List.length_singleton]
      by_cases hle : idx.val ≤ wires.length
      · have hle' : idx.val ≤ wires.length + 1 := by omega
        have hlt : idx.val - 1 < wires.length := by omega
        simp only [hle, ↓reduceIte, hle', List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlt]
      · have hgt : ¬ idx.val ≤ wires.length + 1 := by omega
        simp [hle, hgt]

private lemma readTape_at {bits : ℕ → Bool} {m pos : ℕ} (hm : pos < m) :
    readEndmarkedTape bits m (1 + pos) = if bits pos then TapeSym.bit1 else TapeSym.bit0 := by
  have h2 : 1 + pos ≤ m := by omega
  simp [readEndmarkedTape, h2]

private lemma list_slice_right {f : ℕ → Bool} {pos : ℕ} {a b : List Bool}
    (h : ∀ i < (a ++ b).length, f (pos + i) = (a ++ b).getD i false) :
    ∀ i < b.length, f (pos + a.length + i) = b.getD i false := by
  intro i hi
  have hlt : a.length + i < (a ++ b).length := by rw [List.length_append]; omega
  have h1 := h (a.length + i) hlt
  rw [Nat.add_assoc pos a.length i]
  rw [h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

private lemma list_slice_left {f : ℕ → Bool} {pos : ℕ} {a b : List Bool}
    (h : ∀ i < (a ++ b).length, f (pos + i) = (a ++ b).getD i false) :
    ∀ i < a.length, f (pos + i) = a.getD i false := by
  intro i hi
  have hlt : i < (a ++ b).length := by rw [List.length_append]; omega
  have h1 := h i hlt
  rw [h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hi]

private lemma run_init {k d h : ℕ} {data : List Bool}
    (hk : 48 ≤ k) (htot : qkEvalHdrLen k + d ≤ k)
    (xData yAssign : ℕ → Bool) (rem : ℕ) :
    qRunVM vTM d k (fun idx => encodeTermProgBit k d h data idx.val) xData yAssign (1 + rem)
      ⟨EvalState.init.toNat, 0, 0, 0, tapeOfWires k []⟩ =
    qRunVM vTM d k (fun idx => encodeTermProgBit k d h data idx.val) xData yAssign rem
      ⟨EvalState.readInTag.toNat, 1, 1, 1, tapeOfWires k []⟩ := by
  rw [Nat.add_comm 1 rem, qRunVM_step_evalStep hk htot]
  have hk0 : (0 : ℕ) < k + 1 := Nat.zero_lt_succ k
  have hwt0 : tapeOfWires k [] ⟨0, hk0⟩ = WorkSym.blank := by
    rw [tapeOfWires_nil]
  have hds : readEndmarkedTape xData d 0 = TapeSym.leftEnd := by simp [readEndmarkedTape]
  have hws : readEndmarkedTape yAssign k 0 = TapeSym.leftEnd := by simp [readEndmarkedTape]
  have hkh : (0 : ℕ) < k := by omega
  simp only [hds, hws, dif_pos hk0, hwt0]
  dsimp only [evalStep, EvalStep.next]
  simp only [stepHead, Nat.zero_lt_succ, ↓reduceIte, hkh]
  rw [tapeOfWires_nil, Function.update_eq_self]

private lemma run_readIn {k d h : ℕ} {data : List Bool}
    (hk : 48 ≤ k) (htot : qkEvalHdrLen k + d ≤ k)
    (xData yAssign : ℕ → Bool) (wh : ℕ) :
    ∀ (xs : List Bool) (pos : ℕ) (wires : List Bool) (rem : ℕ),
      pos + (2 * xs.length + 1) ≤ d →
      1 + wires.length + xs.length ≤ k →
      (∀ i < (xs.flatMap (fun b => [true, b]) ++ [false]).length,
        xData (pos + i) = (xs.flatMap (fun b => [true, b]) ++ [false]).getD i false) →
      qRunVM vTM d k (fun idx => encodeTermProgBit k d h data idx.val) xData yAssign
        (2 * xs.length + 1 + rem)
        ⟨EvalState.readInTag.toNat, 1 + pos, wh, 1 + wires.length, tapeOfWires k wires⟩ =
      qRunVM vTM d k (fun idx => encodeTermProgBit k d h data idx.val) xData yAssign rem
        ⟨EvalState.copyHid.toNat, 1 + (pos + (2 * xs.length + 1)), wh,
          1 + (wires ++ xs).length, tapeOfWires k (wires ++ xs)⟩ := by
  intro xs
  induction xs with
  | nil =>
    intro pos wires rem hpos hwk hslice
    have h0 : xData pos = false := by
      simpa using hslice 0 (by simp)
    rw [show 2 * ([] : List Bool).length + 1 + rem = rem + 1 by simp; omega]
    rw [qRunVM_step_evalStep hk htot]
    have hk1 : 1 + wires.length < k + 1 := by simp at hwk; omega
    have hds : readEndmarkedTape xData d (1 + pos) = TapeSym.bit0 := by
      rw [readTape_at (by omega : pos < d), h0]; rfl
    have hdh : stepHead (1 + pos) (d + 1) TapeMove.right = some (1 + (pos + 1)) := by
      simp [stepHead]; omega
    rw [hds]
    simp only [evalStep]
    rw [hdh]
    simp only [stepHead, dif_pos hk1, Function.update_eq_self]
    simp
  | cons b bs ih =>
    intro pos wires rem hpos hwk hslice
    have hflat : (b :: bs).flatMap (fun x => [true, x]) ++ [false] =
        [true, b] ++ (bs.flatMap (fun x => [true, x]) ++ [false]) := by
      simp
    have h0 : xData pos = true := by
      have := hslice 0 (by rw [hflat]; simp)
      simpa [hflat, List.getD_eq_getElem?_getD] using this
    have h1 : xData (pos + 1) = b := by
      have := hslice 1 (by rw [hflat]; simp)
      simpa [hflat, List.getD_eq_getElem?_getD] using this
    have hrem : 2 * (b :: bs).length + 1 + rem = ((2 * bs.length + 1 + rem) + 1) + 1 := by
      simp; omega
    rw [hrem, qRunVM_step_evalStep hk htot]
    have hk1 : 1 + wires.length < k + 1 := by simp at hwk; omega
    have hk_lt : 1 + wires.length < k := by simp at hwk; omega
    have hds0 : readEndmarkedTape xData d (1 + pos) = TapeSym.bit1 := by
      rw [readTape_at (by simp at hpos; omega), h0]; rfl
    have hdh0 : stepHead (1 + pos) (d + 1) TapeMove.right = some (1 + (pos + 1)) := by
      simp [stepHead]; simp at hpos; omega
    rw [hds0]
    simp only [evalStep]
    rw [hdh0]
    simp only [stepHead, dif_pos hk1, Function.update_eq_self]
    rw [qRunVM_step_evalStep hk htot]
    have hds1 : readEndmarkedTape xData d (1 + (pos + 1)) =
        if b then TapeSym.bit1 else TapeSym.bit0 := by
      rw [readTape_at (by simp at hpos; omega), h1]
    have hdh1 : stepHead (1 + (pos + 1)) (d + 1) TapeMove.right = some (1 + (pos + 2)) := by
      simp [stepHead]; simp at hpos; omega
    have hkh1 : stepHead (1 + wires.length) k TapeMove.right = some (1 + wires.length + 1) := by
      simp [stepHead, hk_lt]
    have hstep_b : (evalStep EvalState.readInBit (if b then TapeSym.bit1 else TapeSym.bit0)
        (readEndmarkedTape yAssign k wh) (tapeOfWires k wires ⟨1 + wires.length, hk1⟩)) =
        ⟨if b then WorkSym.one else WorkSym.zero, .right, .stay, .right, .eval .readInTag⟩ := by
      cases b <;> rfl
    rw [hds1, dif_pos hk1, hstep_b]
    dsimp only [EvalStep.next]
    rw [hdh1, hkh1]
    simp only [stepHead, dif_pos hk1, tapeOfWires_update]
    have htail : ∀ i < (bs.flatMap (fun x => [true, x]) ++ [false]).length,
        xData (pos + 2 + i) = (bs.flatMap (fun x => [true, x]) ++ [false]).getD i false := by
      intro i hi
      have h' := list_slice_right (a := [true, b]) (b := bs.flatMap (fun x => [true, x]) ++ [false])
        (by rw [← hflat]; exact hslice) i hi
      simpa using h'
    have hih := ih (pos + 2) (wires ++ [b]) rem
      (by simp at hpos; omega)
      (by simp at hwk ⊢; omega)
      htail
    rw [show 1 + (wires ++ [b]).length = 1 + wires.length + 1 by simp; omega] at hih
    rw [show pos + 2 + (2 * bs.length + 1) = pos + (2 * (b :: bs).length + 1) by simp; omega,
      show wires ++ [b] ++ bs = wires ++ b :: bs by simp] at hih
    exact hih

private lemma run_copyHid {k d h : ℕ} {data : List Bool}
    (hk : 48 ≤ k) (htot : qkEvalHdrLen k + d ≤ k)
    (xData yAssign : ℕ → Bool) :
    ∀ (hs : List Bool) (pos witPos : ℕ) (wires : List Bool) (rem : ℕ),
      pos + (hs.length + 1) ≤ d →
      witPos + hs.length ≤ k →
      1 + wires.length + hs.length ≤ k →
      (∀ i < hs.length + 1,
        xData (pos + i) = (List.replicate hs.length true ++ [false]).getD i false) →
      (∀ i < hs.length, yAssign (witPos + i) = hs.getD i false) →
      qRunVM vTM d k (fun idx => encodeTermProgBit k d h data idx.val) xData yAssign
        (hs.length + 1 + rem)
        ⟨EvalState.copyHid.toNat, 1 + pos, 1 + witPos, 1 + wires.length, tapeOfWires k wires⟩ =
      qRunVM vTM d k (fun idx => encodeTermProgBit k d h data idx.val) xData yAssign rem
        ⟨EvalState.seek1.toNat, 1 + (pos + (hs.length + 1)), 1 + (witPos + hs.length),
          1 + (wires ++ hs).length, tapeOfWires k (wires ++ hs)⟩ := by
  intro hs
  induction hs with
  | nil =>
    intro pos witPos wires rem hpos hwit hwk hslice hy
    have h0 : xData pos = false := by
      simpa using hslice 0 (by simp)
    rw [show ([] : List Bool).length + 1 + rem = rem + 1 by simp; omega]
    rw [qRunVM_step_evalStep hk htot]
    have hk1 : 1 + wires.length < k + 1 := by simp at hwk; omega
    have hds : readEndmarkedTape xData d (1 + pos) = TapeSym.bit0 := by
      rw [readTape_at (by simp at hpos; omega), h0]; rfl
    have hdh : stepHead (1 + pos) (d + 1) TapeMove.right = some (1 + (pos + 1)) := by
      simp [stepHead]; simp at hpos; omega
    rw [hds]
    simp only [evalStep]
    rw [hdh]
    simp only [stepHead, dif_pos hk1, Function.update_eq_self]
    simp
  | cons b bs ih =>
    intro pos witPos wires rem hpos hwit hwk hslice hy
    have hrep : List.replicate (b :: bs).length true ++ [false] =
        [true] ++ (List.replicate bs.length true ++ [false]) := by
      simp [List.replicate_succ]
    have h0 : xData pos = true := by
      have := hslice 0 (by simp)
      simpa [hrep, List.getD_eq_getElem?_getD] using this
    have hb : yAssign witPos = b := by
      simpa [List.getD_eq_getElem?_getD] using hy 0 (by simp)
    have hrem : (b :: bs).length + 1 + rem = (bs.length + 1 + rem) + 1 := by
      simp; omega
    rw [hrem, qRunVM_step_evalStep hk htot]
    have hk1 : 1 + wires.length < k + 1 := by simp at hwk; omega
    have hk_lt : 1 + wires.length < k := by simp at hwk; omega
    have hds : readEndmarkedTape xData d (1 + pos) = TapeSym.bit1 := by
      rw [readTape_at (by simp at hpos; omega), h0]; rfl
    have hws : readEndmarkedTape yAssign k (1 + witPos) =
        if b then TapeSym.bit1 else TapeSym.bit0 := by
      rw [readTape_at (by simp at hwit; omega), hb]
    have hdh : stepHead (1 + pos) (d + 1) TapeMove.right = some (1 + (pos + 1)) := by
      simp [stepHead]; simp at hpos; omega
    have hwh : stepHead (1 + witPos) (k + 1) TapeMove.right = some (1 + (witPos + 1)) := by
      simp [stepHead]; simp at hwit; omega
    have hkh : stepHead (1 + wires.length) k TapeMove.right = some (1 + wires.length + 1) := by
      simp [stepHead, hk_lt]
    have hstep_b : evalStep EvalState.copyHid TapeSym.bit1
        (if b then TapeSym.bit1 else TapeSym.bit0) (tapeOfWires k wires ⟨1 + wires.length, hk1⟩) =
        ⟨if b then WorkSym.one else WorkSym.zero, .right, .right, .right, .eval .copyHid⟩ := by
      cases b <;> rfl
    rw [hds, hws, dif_pos hk1, hstep_b]
    dsimp only [EvalStep.next]
    rw [hdh, hwh, hkh]
    simp only [dif_pos hk1, tapeOfWires_update]
    have hslice' : ∀ i < bs.length + 1,
        xData (pos + 1 + i) = (List.replicate bs.length true ++ [false]).getD i false := by
      intro i hi
      have hlen : ([true] ++ (List.replicate bs.length true ++ [false])).length =
          (b :: bs).length + 1 := by simp
      have := list_slice_right (a := [true]) (b := List.replicate bs.length true ++ [false])
        (fun j hj => by rw [← hrep]; exact hslice j (by rw [← hlen]; exact hj))
        i (by simp; omega)
      simpa using this
    have hy' : ∀ i < bs.length, yAssign (witPos + 1 + i) = bs.getD i false := by
      intro i hi
      have := hy (i + 1) (by simp; omega)
      rw [show witPos + (i + 1) = witPos + 1 + i by omega] at this
      simpa [List.getD_eq_getElem?_getD] using this
    have hih := ih (pos + 1) (witPos + 1) (wires ++ [b]) rem
      (by simp at hpos; omega) (by simp at hwit; omega) (by simp at hwk ⊢; omega) hslice' hy'
    rw [show 1 + (wires ++ [b]).length = 1 + wires.length + 1 by simp; omega] at hih
    rw [show pos + 1 + (bs.length + 1) = pos + ((b :: bs).length + 1) by simp; omega,
      show witPos + 1 + bs.length = witPos + (b :: bs).length by simp; omega,
      show wires ++ [b] ++ bs = wires ++ b :: bs by simp] at hih
    exact hih

private lemma evalStep_seek_bit1 {s : EvalState}
    (hs : s = .seek1 ∨ s = .seek2_0 ∨ s = .seek2_1) (ws : TapeSym) (wks : WorkSym) :
    evalStep s TapeSym.bit1 ws wks = ⟨wks, .right, .stay, .left, .eval s⟩ := by
  rcases hs with rfl | rfl | rfl <;> rfl

private lemma run_seekOnes {k d h : ℕ} {data : List Bool}
    (hk : 48 ≤ k) (htot : qkEvalHdrLen k + d ≤ k)
    (xData yAssign : ℕ → Bool) (wh : ℕ) (_hwh : wh < k + 1)
    (s : EvalState) (hs : s = .seek1 ∨ s = .seek2_0 ∨ s = .seek2_1)
    (wires : List Bool) :
    ∀ (m base pos rem : ℕ),
      pos + m ≤ d →
      1 + base + m < k + 1 →
      (∀ i < m, xData (pos + i) = true) →
      qRunVM vTM d k (fun idx => encodeTermProgBit k d h data idx.val) xData yAssign
        (m + rem) ⟨s.toNat, 1 + pos, wh, 1 + base + m, tapeOfWires k wires⟩ =
      qRunVM vTM d k (fun idx => encodeTermProgBit k d h data idx.val) xData yAssign
        rem ⟨s.toNat, 1 + (pos + m), wh, 1 + base, tapeOfWires k wires⟩ := by
  intro m
  induction m with
  | zero =>
    intro base pos rem _ _ _
    simp
  | succ m' ih =>
    intro base pos rem hpos hwk hones
    have h0 : xData pos = true := hones 0 (Nat.zero_lt_succ m')
    rw [show m' + 1 + rem = (m' + rem) + 1 by omega, qRunVM_step_evalStep hk htot]
    have hk1 : 1 + base + (m' + 1) < k + 1 := hwk
    have hds : readEndmarkedTape xData d (1 + pos) = TapeSym.bit1 := by
      rw [readTape_at (by omega : pos < d), h0]; rfl
    have hdh : stepHead (1 + pos) (d + 1) TapeMove.right = some (1 + (pos + 1)) := by
      simp [stepHead]; omega
    have hkh : stepHead (1 + base + (m' + 1)) k TapeMove.left = some (1 + base + m') := by
      simp [stepHead]
    rw [hds, evalStep_seek_bit1 hs]
    dsimp only [EvalStep.next]
    rw [hdh, hkh]
    simp only [stepHead, dif_pos hk1, Function.update_eq_self]
    have hones' : ∀ i < m', xData (pos + 1 + i) = true := by
      intro i hi
      have := hones (i + 1) (by omega)
      rwa [show pos + (i + 1) = pos + 1 + i by omega] at this
    have hih := ih base (pos + 1) rem (by omega) (by omega) hones'
    rw [show 1 + (pos + (m' + 1)) = 1 + (pos + 1 + m') by omega]
    exact hih

/-- Next state after returning right to `.blank` from a `ret*` state. -/
def retNext : EvalState → EvalState
  | .ret1_0 => .seek2_0
  | .ret1_1 => .seek2_1
  | .ret2_00 => .ttRead0
  | .ret2_01 => .ttWait1_1
  | .ret2_10 => .ttWait2_2
  | .ret2_11 => .ttWait3_3
  | s => s

private lemma evalStep_ret_nonblank {s : EvalState}
    (hs : s = .ret1_0 ∨ s = .ret1_1 ∨ s = .ret2_00 ∨ s = .ret2_01 ∨
      s = .ret2_10 ∨ s = .ret2_11)
    (ds ws : TapeSym) {wks : WorkSym} (hwks : wks ≠ WorkSym.blank) :
    evalStep s ds ws wks = ⟨wks, .stay, .stay, .right, .eval s⟩ := by
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> cases wks <;> simp_all [evalStep]

private lemma evalStep_ret_blank {s : EvalState}
    (hs : s = .ret1_0 ∨ s = .ret1_1 ∨ s = .ret2_00 ∨ s = .ret2_01 ∨
      s = .ret2_10 ∨ s = .ret2_11)
    (ds ws : TapeSym) :
    evalStep s ds ws WorkSym.blank = ⟨.blank, .stay, .stay, .stay, .eval (retNext s)⟩ := by
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma run_retRight {k d h : ℕ} {data : List Bool}
    (hk : 48 ≤ k) (htot : qkEvalHdrLen k + d ≤ k)
    (xData yAssign : ℕ → Bool) (dh wh : ℕ) (_hdh : dh ≤ d + 1) (_hwh : wh < k + 1)
    (s : EvalState)
    (hs : s = .ret1_0 ∨ s = .ret1_1 ∨ s = .ret2_00 ∨ s = .ret2_01 ∨
      s = .ret2_10 ∨ s = .ret2_11)
    (wires : List Bool) (hwk : 1 + wires.length < k + 1) :
    ∀ (n j rem : ℕ), j ≤ wires.length → wires.length - j = n →
      qRunVM vTM d k (fun idx => encodeTermProgBit k d h data idx.val) xData yAssign
        (n + 1 + rem) ⟨s.toNat, dh, wh, 1 + j, tapeOfWires k wires⟩ =
      qRunVM vTM d k (fun idx => encodeTermProgBit k d h data idx.val) xData yAssign
        rem ⟨(retNext s).toNat, dh, wh, 1 + wires.length, tapeOfWires k wires⟩ := by
  intro n
  induction n with
  | zero =>
    intro j rem hj hsub
    have heq : j = wires.length := by omega
    subst heq
    rw [show 0 + 1 + rem = rem + 1 by omega, qRunVM_step_evalStep hk htot]
    have hblank : tapeOfWires k wires ⟨1 + wires.length, hwk⟩ = WorkSym.blank :=
      tapeOfWires_read_ge wires le_rfl hwk
    simp only [dif_pos hwk, hblank, evalStep_ret_blank hs, stepHead]
    rw [← hblank, Function.update_eq_self]
  | succ n' ih =>
    intro j rem hj hsub
    have hj_lt : j < wires.length := by omega
    have hk1 : 1 + j < k + 1 := by omega
    have hkh_lt : 1 + j < k := by omega
    rw [show n' + 1 + 1 + rem = (n' + 1 + rem) + 1 by omega, qRunVM_step_evalStep hk htot]
    have hread : tapeOfWires k wires ⟨1 + j, hk1⟩ =
        if wires.getD j false then WorkSym.one else WorkSym.zero :=
      tapeOfWires_read_lt wires hj_lt hk1
    have hne : tapeOfWires k wires ⟨1 + j, hk1⟩ ≠ WorkSym.blank := by
      rw [hread]; cases wires.getD j false <;> decide
    rw [dif_pos hk1, evalStep_ret_nonblank hs _ _ hne]
    dsimp only [EvalStep.next]
    have hkh : stepHead (1 + j) k TapeMove.right = some (1 + (j + 1)) := by
      simp [stepHead, hkh_lt]; omega
    rw [hkh]
    simp only [stepHead, dif_pos hk1, Function.update_eq_self]
    exact ih (j + 1) rem (by omega) (by omega)

private def ret2State : Bool → Bool → EvalState
  | false, false => .ret2_00
  | false, true => .ret2_01
  | true, false => .ret2_10
  | true, true => .ret2_11

private def ttStartState : Bool → Bool → EvalState
  | false, false => .ttRead0
  | false, true => .ttWait1_1
  | true, false => .ttWait2_2
  | true, true => .ttWait3_3

private lemma list_getD_append_left {α : Type*} (a b : List α) (d : α) {i : ℕ}
    (hi : i < a.length) : (a ++ b).getD i d = a.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma list_getD_append_right {α : Type*} (a b : List α) (d : α) {i : ℕ}
    (hi : a.length ≤ i) : (a ++ b).getD i d = b.getD (i - a.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma encodeGate_eq (curLen : ℕ) (g : TermGate) :
    encodeGate curLen g =
      List.replicate (curLen - g.in1) true ++
        (false :: (List.replicate (curLen - g.in2) true ++
          (false :: [g.tt false false, g.tt false true, g.tt true false, g.tt true true]))) := by
  simp [encodeGate]

private lemma run_tt {k d h : ℕ} {data : List Bool}
    (hk : 48 ≤ k) (htot : qkEvalHdrLen k + d ≤ k)
    (xData yAssign : ℕ → Bool) (wh : ℕ) (_hwh : wh < k + 1)
    (wires : List Bool) (pos : ℕ) (b1 b2 t00 t01 t10 t11 : Bool) (rem : ℕ)
    (hpos : pos + 4 ≤ d) (hwk : 1 + wires.length < k)
    (hslice : ∀ i < 4, xData (pos + i) = [t00, t01, t10, t11].getD i false) :
    let outBit := if b1 then (if b2 then t11 else t10) else (if b2 then t01 else t00)
    qRunVM vTM d k (fun idx => encodeTermProgBit k d h data idx.val) xData yAssign
      (4 + rem) ⟨(ttStartState b1 b2).toNat, 1 + pos, wh, 1 + wires.length, tapeOfWires k wires⟩ =
    qRunVM vTM d k (fun idx => encodeTermProgBit k d h data idx.val) xData yAssign
      rem ⟨EvalState.seek1.toNat, 1 + (pos + 4), wh, 1 + (wires ++ [outBit]).length,
        tapeOfWires k (wires ++ [outBit])⟩ := by
  have hk1 : 1 + wires.length < k + 1 := by omega
  have ht0 : xData pos = t00 := by
    simpa [List.getD_eq_getElem?_getD] using hslice 0 (by decide)
  have ht1 : xData (pos + 1) = t01 := by
    simpa [List.getD_eq_getElem?_getD] using hslice 1 (by decide)
  have ht2 : xData (pos + 2) = t10 := by
    simpa [List.getD_eq_getElem?_getD] using hslice 2 (by decide)
  have ht3 : xData (pos + 3) = t11 := by
    simpa [List.getD_eq_getElem?_getD] using hslice 3 (by decide)
  have hds0 : readEndmarkedTape xData d (1 + pos) = if t00 then .bit1 else .bit0 := by
    rw [readTape_at (by omega : pos < d), ht0]
  have hds1 : readEndmarkedTape xData d (1 + (pos + 1)) = if t01 then .bit1 else .bit0 := by
    rw [readTape_at (by omega : pos + 1 < d), ht1]
  have hds2 : readEndmarkedTape xData d (1 + (pos + 2)) = if t10 then .bit1 else .bit0 := by
    rw [readTape_at (by omega : pos + 2 < d), ht2]
  have hds3 : readEndmarkedTape xData d (1 + (pos + 3)) = if t11 then .bit1 else .bit0 := by
    rw [readTape_at (by omega : pos + 3 < d), ht3]
  have hdh0 : stepHead (1 + pos) (d + 1) .right = some (1 + (pos + 1)) := by
    simp [stepHead]; omega
  have hdh1 : stepHead (1 + (pos + 1)) (d + 1) .right = some (1 + (pos + 2)) := by
    simp [stepHead]; omega
  have hdh2 : stepHead (1 + (pos + 2)) (d + 1) .right = some (1 + (pos + 3)) := by
    simp [stepHead]; omega
  have hdh3 : stepHead (1 + (pos + 3)) (d + 1) .right = some (1 + (pos + 4)) := by
    simp [stepHead]; omega
  have hkh : stepHead (1 + wires.length) k .right = some (1 + wires.length + 1) := by
    simp [stepHead, hwk]
  have h4 : 4 + rem = (((rem + 1) + 1) + 1) + 1 := by omega
  dsimp only
  rw [h4]
  cases b1 <;> cases b2
  · dsimp only [ttStartState, Bool.false_eq_true, ↓reduceIte]
    rw [qRunVM_step_evalStep hk htot, hds0, dif_pos hk1]
    have hs0 : evalStep .ttRead0 (if t00 then .bit1 else .bit0)
        (readEndmarkedTape yAssign k wh) (tapeOfWires k wires ⟨1 + wires.length, hk1⟩) =
        ⟨if t00 then .one else .zero, .right, .stay, .right, .eval .ttSkip3⟩ := by
      cases t00 <;> rfl
    rw [hs0]; dsimp only [EvalStep.next]
    rw [hdh0, hkh]; simp only [stepHead, dif_pos hk1, tapeOfWires_update]
    rw [qRunVM_step_evalStep hk htot]; simp only [evalStep]; rw [hdh1]; simp only [stepHead,
      dif_pos (by omega : 1 + wires.length + 1 < k + 1), Function.update_eq_self]
    rw [qRunVM_step_evalStep hk htot]; simp only [evalStep]; rw [hdh2]; simp only [stepHead,
      dif_pos (by omega : 1 + wires.length + 1 < k + 1), Function.update_eq_self]
    rw [qRunVM_step_evalStep hk htot]; simp only [evalStep]; rw [hdh3]; simp only [stepHead,
      dif_pos (by omega : 1 + wires.length + 1 < k + 1), Function.update_eq_self]
    simp [Nat.add_assoc]
  · dsimp only [ttStartState, Bool.false_eq_true, ↓reduceIte]
    rw [qRunVM_step_evalStep hk htot]; simp only [evalStep]; rw [hdh0]; simp only [stepHead,
      dif_pos hk1, Function.update_eq_self]
    rw [qRunVM_step_evalStep hk htot, hds1, dif_pos hk1]
    have hs1 : evalStep .ttRead1 (if t01 then .bit1 else .bit0)
        (readEndmarkedTape yAssign k wh) (tapeOfWires k wires ⟨1 + wires.length, hk1⟩) =
        ⟨if t01 then .one else .zero, .right, .stay, .right, .eval .ttSkip2⟩ := by
      cases t01 <;> rfl
    rw [hs1]; dsimp only [EvalStep.next]
    rw [hdh1, hkh]; simp only [stepHead, dif_pos hk1, tapeOfWires_update]
    rw [qRunVM_step_evalStep hk htot]; simp only [evalStep]; rw [hdh2]; simp only [stepHead,
      dif_pos (by omega : 1 + wires.length + 1 < k + 1), Function.update_eq_self]
    rw [qRunVM_step_evalStep hk htot]; simp only [evalStep]; rw [hdh3]; simp only [stepHead,
      dif_pos (by omega : 1 + wires.length + 1 < k + 1), Function.update_eq_self]
    simp [Nat.add_assoc]
  · dsimp only [ttStartState, ↓reduceIte, Bool.false_eq_true]
    rw [qRunVM_step_evalStep hk htot]; simp only [evalStep]; rw [hdh0]; simp only [stepHead,
      dif_pos hk1, Function.update_eq_self]
    rw [qRunVM_step_evalStep hk htot]; simp only [evalStep]; rw [hdh1]; simp only [stepHead,
      dif_pos hk1, Function.update_eq_self]
    rw [qRunVM_step_evalStep hk htot, hds2, dif_pos hk1]
    have hs2 : evalStep .ttRead2 (if t10 then .bit1 else .bit0)
        (readEndmarkedTape yAssign k wh) (tapeOfWires k wires ⟨1 + wires.length, hk1⟩) =
        ⟨if t10 then .one else .zero, .right, .stay, .right, .eval .ttSkip1⟩ := by
      cases t10 <;> rfl
    rw [hs2]; dsimp only [EvalStep.next]
    rw [hdh2, hkh]; simp only [stepHead, dif_pos hk1, tapeOfWires_update]
    rw [qRunVM_step_evalStep hk htot]; simp only [evalStep]; rw [hdh3]; simp only [stepHead,
      dif_pos (by omega : 1 + wires.length + 1 < k + 1), Function.update_eq_self]
    simp [Nat.add_assoc]
  · dsimp only [ttStartState, ↓reduceIte]
    rw [qRunVM_step_evalStep hk htot]; simp only [evalStep]; rw [hdh0]; simp only [stepHead,
      dif_pos hk1, Function.update_eq_self]
    rw [qRunVM_step_evalStep hk htot]; simp only [evalStep]; rw [hdh1]; simp only [stepHead,
      dif_pos hk1, Function.update_eq_self]
    rw [qRunVM_step_evalStep hk htot]; simp only [evalStep]; rw [hdh2]; simp only [stepHead,
      dif_pos hk1, Function.update_eq_self]
    rw [qRunVM_step_evalStep hk htot, hds3, dif_pos hk1]
    have hs3 : evalStep .ttRead3 (if t11 then .bit1 else .bit0)
        (readEndmarkedTape yAssign k wh) (tapeOfWires k wires ⟨1 + wires.length, hk1⟩) =
        ⟨if t11 then .one else .zero, .right, .stay, .right, .eval .seek1⟩ := by
      cases t11 <;> rfl
    rw [hs3]; dsimp only [EvalStep.next]
    rw [hdh3, hkh]; simp only [stepHead, dif_pos hk1, tapeOfWires_update]
    simp [Nat.add_assoc]

private lemma run_gate {k d h : ℕ} {data : List Bool}
    (hk : 48 ≤ k) (htot : qkEvalHdrLen k + d ≤ k)
    (xData yAssign : ℕ → Bool) (wh : ℕ) (_hwh : wh < k + 1)
    (wires : List Bool) (g : TermGate) (pos rem : ℕ)
    (hg1 : g.in1 < wires.length) (hg2 : g.in2 < wires.length)
    (hpos : pos + (encodeGate wires.length g).length ≤ d)
    (hwk : 1 + wires.length < k)
    (hslice : ∀ i < (encodeGate wires.length g).length,
      xData (pos + i) = (encodeGate wires.length g).getD i false) :
    let dist1 := wires.length - g.in1
    let dist2 := wires.length - g.in2
    let bOut := g.tt (wires.getD g.in1 false) (wires.getD g.in2 false)
    qRunVM vTM d k (fun idx => encodeTermProgBit k d h data idx.val) xData yAssign
      (2 * dist1 + 2 * dist2 + 6 + rem)
      ⟨EvalState.seek1.toNat, 1 + pos, wh, 1 + wires.length, tapeOfWires k wires⟩ =
    qRunVM vTM d k (fun idx => encodeTermProgBit k d h data idx.val) xData yAssign
      rem ⟨EvalState.seek1.toNat, 1 + (pos + (encodeGate wires.length g).length), wh,
        1 + (wires ++ [bOut]).length, tapeOfWires k (wires ++ [bOut])⟩ := by
  intro dist1 dist2 bOut
  set b1 := wires.getD g.in1 false
  set b2 := wires.getD g.in2 false
  have hlen_g : (encodeGate wires.length g).length = dist1 + 1 + (dist2 + 1) + 4 := by
    rw [encodeGate_length]; omega
  have hk1 : 1 + wires.length < k + 1 := by omega
  have hg1_k : 1 + g.in1 < k + 1 := by omega
  have hg2_k : 1 + g.in2 < k + 1 := by omega
  -- Phase 1: seek1 left by `dist1`
  have h_ones1 : ∀ i < dist1, xData (pos + i) = true := by
    intro i hi
    have hlt : i < (encodeGate wires.length g).length := by omega
    rw [hslice i hlt, encodeGate_eq,
      list_getD_append_left _ _ _ (by simp only [List.length_replicate]; exact hi)]
    simp [List.getD_eq_getElem?_getD, dist1, hi]
  have h_zero1 : xData (pos + dist1) = false := by
    have hlt : dist1 < (encodeGate wires.length g).length := by omega
    rw [hslice dist1 hlt, encodeGate_eq, list_getD_append_right _ _ _ (by simp; omega)]
    simp [dist1, List.getD_eq_getElem?_getD]
  have h_ones2 : ∀ i < dist2, xData (pos + dist1 + 1 + i) = true := by
    intro i hi
    have hlt : dist1 + 1 + i < (encodeGate wires.length g).length := by omega
    rw [show pos + dist1 + 1 + i = pos + (dist1 + 1 + i) by omega, hslice _ hlt, encodeGate_eq,
      list_getD_append_right _ _ _ (by simp [dist1]; omega)]
    have hsub1 : dist1 + 1 + i - (List.replicate (wires.length - g.in1) true).length =
        i + 1 := by simp [dist1]; omega
    rw [hsub1]
    change (List.replicate (wires.length - g.in2) true ++ _).getD i false = true
    rw [list_getD_append_left _ _ _ (by simp only [List.length_replicate]; exact hi)]
    simp [List.getD_eq_getElem?_getD, dist2, hi]
  have h_zero2 : xData (pos + dist1 + 1 + dist2) = false := by
    have hlt : dist1 + 1 + dist2 < (encodeGate wires.length g).length := by omega
    rw [show pos + dist1 + 1 + dist2 = pos + (dist1 + 1 + dist2) by omega, hslice _ hlt,
      encodeGate_eq, list_getD_append_right _ _ _ (by simp [dist1]; omega)]
    have hsub1 : dist1 + 1 + dist2 - (List.replicate (wires.length - g.in1) true).length =
        dist2 + 1 := by simp [dist1]; omega
    rw [hsub1]
    change (List.replicate (wires.length - g.in2) true ++ _).getD dist2 false = false
    rw [list_getD_append_right _ _ _ (by simp; omega)]
    simp [dist2, List.getD_eq_getElem?_getD]
  have h_tt_slice : ∀ i < 4, xData (pos + dist1 + 1 + dist2 + 1 + i) =
      [g.tt false false, g.tt false true, g.tt true false, g.tt true true].getD i false := by
    intro i hi
    have hlt : dist1 + 1 + dist2 + 1 + i < (encodeGate wires.length g).length := by omega
    rw [show pos + dist1 + 1 + dist2 + 1 + i = pos + (dist1 + 1 + dist2 + 1 + i) by omega,
      hslice _ hlt, encodeGate_eq, list_getD_append_right _ _ _ (by simp [dist1]; omega)]
    have hsub1 : dist1 + 1 + dist2 + 1 + i - (List.replicate (wires.length - g.in1) true).length =
        (dist2 + 1 + i) + 1 := by simp [dist1]; omega
    rw [hsub1]
    change (List.replicate (wires.length - g.in2) true ++ _).getD (dist2 + 1 + i) false = _
    rw [list_getD_append_right _ _ _ (by simp [dist2]; omega)]
    have hsub2 : dist2 + 1 + i - (List.replicate (wires.length - g.in2) true).length =
        i + 1 := by simp [dist2]; omega
    rw [hsub2]
    rfl
  have htotal_split : 2 * dist1 + 2 * dist2 + 6 + rem =
      dist1 + (1 + ((dist1 - 1) + 1 + (dist2 + (1 + ((dist2 - 1) + 1 + (4 + rem)))))) := by
    omega
  rw [htotal_split]
  have hwire_split : 1 + wires.length = 1 + g.in1 + dist1 := by omega
  rw [hwire_split]
  rw [run_seekOnes hk htot xData yAssign wh _hwh .seek1 (Or.inl rfl) wires dist1 g.in1 pos
    _ (by omega) (by omega) h_ones1]
  -- Step at ds = .bit0 for in1
  rw [show 1 + ((dist1 - 1) + 1 + (dist2 + (1 + ((dist2 - 1) + 1 + (4 + rem))))) =
      ((dist1 - 1) + 1 + (dist2 + (1 + ((dist2 - 1) + 1 + (4 + rem))))) + 1 by omega]
  rw [qRunVM_step_evalStep hk htot]
  have hds1 : readEndmarkedTape xData d (1 + (pos + dist1)) = TapeSym.bit0 := by
    rw [readTape_at (by omega), h_zero1]; rfl
  have hread1 : tapeOfWires k wires ⟨1 + g.in1, hg1_k⟩ =
      if b1 then WorkSym.one else WorkSym.zero := tapeOfWires_read_lt wires hg1 hg1_k
  have hdh1 : stepHead (1 + (pos + dist1)) (d + 1) TapeMove.right =
      some (1 + (pos + dist1 + 1)) := by
    simp [stepHead]; omega
  have hkh1 : stepHead (1 + g.in1) k TapeMove.right = some (1 + (g.in1 + 1)) := by
    simp [stepHead]; omega
  have hstep1 : evalStep .seek1 .bit0 (readEndmarkedTape yAssign k wh)
      (if hk1' : 1 + g.in1 < k + 1 then tapeOfWires k wires ⟨1 + g.in1, hk1'⟩ else .blank) =
      ⟨if b1 then .one else .zero, .right, .stay, .right,
        .eval (if b1 then .ret1_1 else .ret1_0)⟩ := by
    rw [dif_pos hg1_k, hread1]
    cases b1 <;> rfl
  rw [hds1, hstep1]
  dsimp only [EvalStep.next]
  rw [hdh1, hkh1]
  simp only [stepHead, dif_pos hg1_k, ← hread1, Function.update_eq_self]
  -- Return right from in1
  have hret1_st : (if b1 then EvalState.ret1_1 else .ret1_0) = .ret1_0 ∨
      (if b1 then EvalState.ret1_1 else .ret1_0) = .ret1_1 ∨
      (if b1 then EvalState.ret1_1 else .ret1_0) = .ret2_00 ∨
      (if b1 then EvalState.ret1_1 else .ret1_0) = .ret2_01 ∨
      (if b1 then EvalState.ret1_1 else .ret1_0) = .ret2_10 ∨
      (if b1 then EvalState.ret1_1 else .ret1_0) = .ret2_11 := by
    cases b1 <;> simp
  rw [run_retRight hk htot xData yAssign (1 + (pos + dist1 + 1)) wh (by omega) _hwh
    (if b1 then .ret1_1 else .ret1_0) hret1_st wires hk1 (dist1 - 1) (g.in1 + 1) _
    (by omega) (by omega)]
  have hretnext1 : retNext (if b1 then .ret1_1 else .ret1_0) =
      if b1 then .seek2_1 else .seek2_0 := by
    cases b1 <;> rfl
  rw [hretnext1]
  -- Seek left for in2
  have hwire_split2 : 1 + wires.length = 1 + g.in2 + dist2 := by omega
  rw [hwire_split2]
  have hseek2_st : (if b1 then EvalState.seek2_1 else .seek2_0) = .seek1 ∨
      (if b1 then EvalState.seek2_1 else .seek2_0) = .seek2_0 ∨
      (if b1 then EvalState.seek2_1 else .seek2_0) = .seek2_1 := by
    cases b1 <;> simp
  rw [run_seekOnes hk htot xData yAssign wh _hwh
    (if b1 then .seek2_1 else .seek2_0) hseek2_st wires dist2 g.in2 (pos + dist1 + 1)
    _ (by omega) (by omega) h_ones2]
  -- Step at ds = .bit0 for in2
  rw [show 1 + ((dist2 - 1) + 1 + (4 + rem)) = ((dist2 - 1) + 1 + (4 + rem)) + 1 by omega]
  rw [qRunVM_step_evalStep hk htot]
  have hds2 : readEndmarkedTape xData d (1 + (pos + dist1 + 1 + dist2)) = TapeSym.bit0 := by
    rw [readTape_at (by omega), h_zero2]; rfl
  have hread2 : tapeOfWires k wires ⟨1 + g.in2, hg2_k⟩ =
      if b2 then WorkSym.one else WorkSym.zero := tapeOfWires_read_lt wires hg2 hg2_k
  have hdh2 : stepHead (1 + (pos + dist1 + 1 + dist2)) (d + 1) TapeMove.right =
      some (1 + (pos + dist1 + 1 + dist2 + 1)) := by
    simp [stepHead]; omega
  have hkh2 : stepHead (1 + g.in2) k TapeMove.right = some (1 + (g.in2 + 1)) := by
    simp [stepHead]; omega
  have hstep2 : evalStep (if b1 then .seek2_1 else .seek2_0) .bit0
      (readEndmarkedTape yAssign k wh)
      (if hk2' : 1 + g.in2 < k + 1 then tapeOfWires k wires ⟨1 + g.in2, hk2'⟩ else .blank) =
      ⟨if b2 then .one else .zero, .right, .stay, .right, .eval (ret2State b1 b2)⟩ := by
    rw [dif_pos hg2_k, hread2]
    cases b1 <;> cases b2 <;> rfl
  rw [hds2, hstep2]
  dsimp only [EvalStep.next]
  rw [hdh2, hkh2]
  simp only [stepHead, dif_pos hg2_k, ← hread2, Function.update_eq_self]
  -- Return right from in2
  have hret2_st : ret2State b1 b2 = .ret1_0 ∨ ret2State b1 b2 = .ret1_1 ∨
      ret2State b1 b2 = .ret2_00 ∨ ret2State b1 b2 = .ret2_01 ∨
      ret2State b1 b2 = .ret2_10 ∨ ret2State b1 b2 = .ret2_11 := by
    cases b1 <;> cases b2 <;> simp [ret2State]
  rw [run_retRight hk htot xData yAssign (1 + (pos + dist1 + 1 + dist2 + 1)) wh
    (by omega) _hwh (ret2State b1 b2) hret2_st wires hk1 (dist2 - 1) (g.in2 + 1) _
    (by omega) (by omega)]
  have hretnext2 : retNext (ret2State b1 b2) = ttStartState b1 b2 := by
    cases b1 <;> cases b2 <;> rfl
  rw [hretnext2]
  -- TT phase
  rw [run_tt hk htot xData yAssign wh _hwh wires (pos + dist1 + 1 + dist2 + 1)
    b1 b2 (g.tt false false) (g.tt false true) (g.tt true false) (g.tt true true)
    rem (by omega) hwk h_tt_slice]
  have hbout : (if b1 then (if b2 then g.tt true true else g.tt true false)
      else (if b2 then g.tt false true else g.tt false false)) = bOut := by
    change _ = g.tt b1 b2
    cases b1 <;> cases b2 <;> rfl
  rw [hbout, show pos + dist1 + 1 + dist2 + 1 + 4 = pos + (encodeGate wires.length g).length
    by omega]

private def gatesSteps (curLen : ℕ) : List TermGate → ℕ
  | [] => 2
  | g :: gs =>
    2 * (curLen - g.in1) + 2 * (curLen - g.in2) + 6 + gatesSteps (curLen + 1) gs

private lemma gatesSteps_le (curLen : ℕ) (gs : List TermGate) :
    gatesSteps curLen gs ≤ 4 * gs.length * (curLen + gs.length) + 6 * gs.length + 2 := by
  induction gs generalizing curLen with
  | nil => simp [gatesSteps]
  | cons g gs ih =>
    have h := ih (curLen + 1)
    have h1 : 2 * (curLen - g.in1) + 2 * (curLen - g.in2) + 6 ≤ 4 * curLen + 6 := by omega
    simp only [gatesSteps, List.length_cons]
    nlinarith

private lemma getLastD_eq_getD_pred (l : List Bool) (hl : 1 ≤ l.length) :
    l.getD (l.length - 1) false = l.getLastD false := by
  induction l with
  | nil => simp at hl
  | cons a as ih =>
    cases as with
    | nil => simp [List.getD_eq_getElem?_getD]
    | cons b bs =>
      have h1 : 1 ≤ (b :: bs).length := by simp
      have := ih h1
      simp only [List.length_cons, Nat.add_sub_cancel] at this ⊢
      simpa [List.getD_eq_getElem?_getD] using this

private lemma run_gates {k d h : ℕ} {data : List Bool}
    (hk : 48 ≤ k) (htot : qkEvalHdrLen k + d ≤ k)
    (xData yAssign : ℕ → Bool) (wh : ℕ) (_hwh : wh < k + 1) :
    ∀ (gs : List TermGate) (wires : List Bool) (pos rem : ℕ),
      1 ≤ wires.length + gs.length →
      pos + (encodeGates wires.length gs).length = d →
      1 + wires.length + gs.length ≤ k →
      (∀ i : ℕ, (hi : i < gs.length) →
        gs[i].in1 < wires.length + i ∧ gs[i].in2 < wires.length + i) →
      (∀ i < (encodeGates wires.length gs).length,
        xData (pos + i) = (encodeGates wires.length gs).getD i false) →
      qRunVM vTM d k (fun idx => encodeTermProgBit k d h data idx.val) xData yAssign
        (gatesSteps wires.length gs + rem)
        ⟨EvalState.seek1.toNat, 1 + pos, wh, 1 + wires.length, tapeOfWires k wires⟩ =
      (evalTermGates gs wires).getLastD false := by
  intro gs
  induction gs with
  | nil =>
    intro wires pos rem hlen hpos hwk _ _
    have hpos_d : pos = d := by simpa [encodeGates] using hpos
    rw [hpos_d]
    have hw_pos : 1 ≤ wires.length := by simpa using hlen
    have hk1 : 1 + wires.length < k + 1 := by simp at hwk; omega
    have hw_k1 : wires.length < k + 1 := by omega
    rw [show gatesSteps wires.length [] + rem = (rem + 1) + 1 by simp [gatesSteps]; omega]
    rw [qRunVM_step_evalStep hk htot]
    have hds : readEndmarkedTape xData d (1 + d) = TapeSym.rightEnd := by
      simp [readEndmarkedTape]
    have hdh : stepHead (1 + d) (d + 1) TapeMove.stay = some (1 + d) := by
      simp [stepHead]
    have hkh : stepHead (1 + wires.length) k TapeMove.left = some wires.length := by
      simp [stepHead]
    rw [hds, evalStep]
    dsimp only [EvalStep.next]
    rw [hdh, hkh]
    simp only [stepHead, dif_pos hk1, Function.update_eq_self]
    rw [qRunVM_step_evalStep hk htot]
    have hread : tapeOfWires k wires ⟨wires.length, hw_k1⟩ =
        if wires.getD (wires.length - 1) false then WorkSym.one else WorkSym.zero := by
      unfold tapeOfWires
      simp [show wires.length ≠ 0 by omega]
    have hlast : wires.getD (wires.length - 1) false = wires.getLastD false :=
      getLastD_eq_getD_pred wires hw_pos
    rw [dif_pos hw_k1, hread, hlast]
    cases hval : wires.getLastD false
    · simp only [evalStep, evalTermGates]
      exact hval.symm
    · simp only [evalStep, stepHead, evalTermGates]
      exact hval.symm
  | cons g gs' ih =>
    intro wires pos rem _ hpos hwk hwf hslice
    have hg_wf := hwf 0 (by simp)
    have hg1 : g.in1 < wires.length := by simpa using hg_wf.1
    have hg2 : g.in2 < wires.length := by simpa using hg_wf.2
    have hwk_lt : 1 + wires.length < k := by simp at hwk; omega
    have hlen_enc : (encodeGates wires.length (g :: gs')).length =
        (encodeGate wires.length g).length + (encodeGates (wires.length + 1) gs').length := by
      simp [encodeGates]
    have hpos_g : pos + (encodeGate wires.length g).length ≤ d := by omega
    have hslice_g : ∀ i < (encodeGate wires.length g).length,
        xData (pos + i) = (encodeGate wires.length g).getD i false :=
      list_slice_left (a := encodeGate wires.length g)
        (b := encodeGates (wires.length + 1) gs') (by simpa [encodeGates] using hslice)
    have hslice_gs : ∀ i < (encodeGates (wires.length + 1) gs').length,
        xData (pos + (encodeGate wires.length g).length + i) =
          (encodeGates (wires.length + 1) gs').getD i false :=
      list_slice_right (a := encodeGate wires.length g)
        (b := encodeGates (wires.length + 1) gs') (by simpa [encodeGates] using hslice)
    rw [show gatesSteps wires.length (g :: gs') + rem =
        2 * (wires.length - g.in1) + 2 * (wires.length - g.in2) + 6 +
          (gatesSteps (wires.length + 1) gs' + rem) by simp [gatesSteps]; omega]
    rw [run_gate hk htot xData yAssign wh _hwh wires g pos
      (gatesSteps (wires.length + 1) gs' + rem) hg1 hg2 hpos_g hwk_lt hslice_g]
    set bOut := g.tt (wires.getD g.in1 false) (wires.getD g.in2 false)
    have hlen_new : (wires ++ [bOut]).length = wires.length + 1 := by simp
    have hwf' : ∀ i : ℕ, (hi : i < gs'.length) →
        gs'[i].in1 < (wires ++ [bOut]).length + i ∧
        gs'[i].in2 < (wires ++ [bOut]).length + i := by
      intro i hi
      have h := hwf (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h
      rw [hlen_new]
      omega
    have hih := ih (wires ++ [bOut]) (pos + (encodeGate wires.length g).length) rem
      (by rw [hlen_new]; omega)
      (by rw [hlen_new]; omega)
      (by rw [hlen_new]; simp at hwk; omega)
      hwf'
      (by rw [hlen_new]; exact hslice_gs)
    rw [← hlen_new, hih]
    rfl

/-! ## Section 5: Parity Equivalence and Main Theorem -/

private lemma foldl_xor_eq_decide_sum {α : Type*} (l : List α) (f : α → Bool) (b : Bool) :
    l.foldl (fun acc a => Bool.xor acc (f a)) b =
      Bool.xor b (decide ((l.map (fun a => if f a then (1 : ZMod 2) else 0)).sum = 1)) := by
  induction l generalizing b with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    set s : ZMod 2 := (as.map fun x => if f x then (1 : ZMod 2) else 0).sum
    have hs : s = 0 ∨ s = 1 := by
      rcases s with ⟨val, hval⟩
      change val < 2 at hval
      have h01 : val = 0 ∨ val = 1 := by omega
      rcases h01 with rfl | rfl <;> [left; right] <;> rfl
    rcases hs with h | h <;> rw [h] <;> cases b <;> cases f a <;> decide

private lemma finPow2_testBit_bijective :
    ∀ h : ℕ, Function.Bijective (fun (m : Fin (2 ^ h)) (j : Fin h) => m.val.testBit j.val)
  | 0 => by
    constructor
    · intro m1 m2 _; exact Fin.ext (by have := m1.isLt; have := m2.isLt; omega)
    · intro f; exact ⟨⟨0, by decide⟩, funext (fun i => Fin.elim0 i)⟩
  | h + 1 => by
    have ih := finPow2_testBit_bijective h
    constructor
    · intro m1 m2 heq
      have h0 : m1.val % 2 = m2.val % 2 := by
        have hbit := congrFun heq ⟨0, Nat.zero_lt_succ h⟩
        simp only [Nat.testBit_zero, decide_eq_decide] at hbit
        have hm1 : m1.val % 2 = 0 ∨ m1.val % 2 = 1 := Nat.mod_two_eq_zero_or_one m1.val
        have hm2 : m2.val % 2 = 0 ∨ m2.val % 2 = 1 := Nat.mod_two_eq_zero_or_one m2.val
        omega
      have hm1_lt : m1.val < 2 * 2 ^ h := by simpa [pow_succ'] using m1.isLt
      have hm2_lt : m2.val < 2 * 2 ^ h := by simpa [pow_succ'] using m2.isLt
      have hdiv : (⟨m1.val / 2, by omega⟩ : Fin (2 ^ h)) = ⟨m2.val / 2, by omega⟩ := by
        apply ih.1
        funext j
        have hbit := congrFun heq j.succ
        simpa [Nat.testBit_succ] using hbit
      have hdiv_val : m1.val / 2 = m2.val / 2 := congrArg Fin.val hdiv
      exact Fin.ext (by omega)
    · intro f
      obtain ⟨q, hq⟩ := ih.2 (fun j => f j.succ)
      refine ⟨⟨2 * q.val + (if f 0 then 1 else 0), by
        have := q.isLt; rw [pow_succ']
        cases f 0 <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega)⟩, ?_⟩
      funext j
      refine Fin.cases ?_ ?_ j
      · cases f 0 <;> simp [Nat.testBit_zero]
      · intro j'
        have hbit := congrFun hq j'
        have hdiv : (2 * q.val + (if f 0 then 1 else 0)) / 2 = q.val := by
          cases f 0
          · simp
          · simp; omega
        simpa [Nat.testBit_succ, hdiv] using hbit

/-- Running the `Q_k` evaluator TM on `encodeTermCircuitForQk k c xIn` and hidden assignment
`mask` computes `c.eval xIn (fun j => mask.val.testBit j.val)`. -/
theorem qRunVM_encodeTermCircuitForQk {k : ℕ} (hk : 48 ≤ k) (c : TermCircuit)
    (hwf : c.WellFormed) (xIn : Fin c.numIn → Bool)
    (hlen : qkEvalTotalLen c k ≤ k)
    (htime : (c.numIn + c.numHid + c.gates.length + 4) ^ 3 + 100 ≤ 2 ^ k)
    (mask : Fin (2 ^ c.numHid)) :
    let x := encodeTermCircuitForQk k c xIn
    let d := (encodeTermData c xIn).length
    let hdr := qkEvalHdrLen k
    let xData : ℕ → Bool := fun j =>
      if _hj : j < d then if htot : hdr + j < k then x ⟨hdr + j, htot⟩ else false else false
    let yAssign : ℕ → Bool := fun j => if j < c.numHid then mask.val.testBit j else false
    qRunVM vTM d k x xData yAssign (2 ^ k) ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩ =
      c.eval xIn (fun j => mask.val.testBit j.val) := by
  intro x d hdr xData yAssign
  have hd_eq : d = qkEvalDataLen c := encodeTermData_length c xIn
  have htot : hdr + d ≤ k := by
    rw [hd_eq]; exact hlen
  have hwires_le : 1 + c.numIn + c.numHid + c.gates.length ≤ d := by
    rw [hd_eq]; exact numWires_le_dataLen c hwf
  have hdata_eq : ∀ j < d, xData j = (encodeTermData c xIn).getD j false := by
    intro j hj
    have hlt_k : hdr + j < k := by omega
    dsimp only [xData, x, encodeTermCircuitForQk, encodeTermProgBit]
    rw [dif_pos hj, dif_pos hlt_k]
    have hl3 : 3 * Nat.clog 2 (k + 2) ≤ qkEvalHdrLen k := by
      unfold qkEvalHdrLen; dsimp only; omega
    have h1 : ¬ qkEvalHdrLen k + j < Nat.clog 2 (k + 2) := by omega
    have h2 : ¬ qkEvalHdrLen k + j < 2 * Nat.clog 2 (k + 2) := by omega
    have h3 : ¬ qkEvalHdrLen k + j < 3 * Nat.clog 2 (k + 2) := by omega
    have h4 : ¬ qkEvalHdrLen k + j < qkEvalHdrLen k := by omega
    have h5 : qkEvalHdrLen k + j < qkEvalHdrLen k + (encodeTermData c xIn).length := by
      change hdr + j < hdr + d; omega
    dsimp only [hdr]
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5, Nat.add_sub_cancel_left]
  set zHid : Fin c.numHid → Bool := fun j => mask.val.testBit j.val
  set xInList := List.ofFn xIn
  set zHidList := List.ofFn zHid
  set encX := encodeXIn c.numIn xIn
  set encH := encodeHidMarker c.numHid
  set encG := encodeGates (c.numIn + c.numHid) c.gates
  have hdata_split : encodeTermData c xIn = encX ++ encH ++ encG := rfl
  have hx_len : encX.length = 2 * xInList.length + 1 := by
    simp [encX, xInList, encodeXIn_length]
  have hh_len : encH.length = zHidList.length + 1 := by
    simp [encH, zHidList, encodeHidMarker_length]
  have h_used : 1 + (2 * xInList.length + 1) + (zHidList.length + 1) +
      gatesSteps (xInList ++ zHidList).length c.gates ≤ 2 ^ k := by
    have hgs := gatesSteps_le (xInList ++ zHidList).length c.gates
    set S := c.numIn + c.numHid + c.gates.length
    have hxl : xInList.length = c.numIn := List.length_ofFn
    have hzl : zHidList.length = c.numHid := List.length_ofFn
    have hxz : (xInList ++ zHidList).length = c.numIn + c.numHid := by simp [hxl, hzl]
    rw [hxz] at hgs
    have hS : 1 + (2 * xInList.length + 1) + (zHidList.length + 1) +
        (4 * c.gates.length * (c.numIn + c.numHid + c.gates.length) +
          6 * c.gates.length + 2) ≤ (S + 4) ^ 3 + 100 := by
      rw [hxl, hzl]
      have h_in : c.numIn ≤ S := by omega
      have h_hid : c.numHid ≤ S := by omega
      have h_g : c.gates.length ≤ S := by omega
      have h_ch : c.numIn + c.numHid + c.gates.length = S := rfl
      have hsq : c.gates.length * S ≤ S * S := Nat.mul_le_mul_right S h_g
      have hcube : 4 * (S * S) + 9 * S + 5 ≤ (S + 4) ^ 3 + 100 := by
        have h3 : (S + 4) ^ 3 = S * (S * S) + 12 * (S * S) + 48 * S + 64 := by ring
        rw [h3]
        omega
      have h4 : 4 * c.gates.length * S = 4 * (c.gates.length * S) := by ring
      rw [h_ch, h4]
      omega
    rw [hxl, hzl, hxz]
    omega
  set rem := 2 ^ k - (1 + (2 * xInList.length + 1) + (zHidList.length + 1) +
    gatesSteps (xInList ++ zHidList).length c.gates)
  have hpow_split : 2 ^ k = 1 + ((2 * xInList.length + 1) + ((zHidList.length + 1) +
      (gatesSteps (xInList ++ zHidList).length c.gates + rem))) := by
    omega
  rw [hpow_split, show (fun _ : Fin (k + 1) => WorkSym.blank) = tapeOfWires k [] from
    (tapeOfWires_nil k).symm]
  change qRunVM vTM d k (fun idx => encodeTermProgBit k d c.numHid (encodeTermData c xIn) idx.val)
    xData yAssign _ ⟨EvalState.init.toNat, 0, 0, 0, tapeOfWires k []⟩ = _
  rw [run_init hk htot]
  have hslice_x : ∀ i < (xInList.flatMap (fun b => [true, b]) ++ [false]).length,
      xData (0 + i) = (xInList.flatMap (fun b => [true, b]) ++ [false]).getD i false := by
    intro i hi
    have hi' : i < encX.length := hi
    have hlt_d : i < d := by
      have : encX.length ≤ (encodeTermData c xIn).length := by rw [hdata_split]; simp
      exact lt_of_lt_of_le hi' this
    rw [Nat.zero_add, hdata_eq i hlt_d, hdata_split, List.append_assoc,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
    rfl
  have hrun1 := run_readIn (h := c.numHid) (data := encodeTermData c xIn)
    hk htot xData yAssign 1 xInList 0 []
    ((zHidList.length + 1) + (gatesSteps (xInList ++ zHidList).length c.gates + rem))
    (by
      rw [Nat.zero_add, ← hx_len]
      have : encX.length ≤ (encodeTermData c xIn).length := by rw [hdata_split]; simp
      exact this)
    (by simp [xInList]; omega)
    hslice_x
  have hrun1' : qRunVM vTM d k
      (fun idx => encodeTermProgBit k d c.numHid (encodeTermData c xIn) idx.val) xData yAssign
      (2 * xInList.length + 1 + ((zHidList.length + 1) +
        (gatesSteps (xInList ++ zHidList).length c.gates + rem)))
      ⟨EvalState.readInTag.toNat, 1, 1, 1, tapeOfWires k []⟩ =
      qRunVM vTM d k (fun idx => encodeTermProgBit k d c.numHid (encodeTermData c xIn) idx.val)
        xData yAssign ((zHidList.length + 1) +
          (gatesSteps (xInList ++ zHidList).length c.gates + rem))
        ⟨EvalState.copyHid.toNat, 1 + (2 * xInList.length + 1), 1, 1 + xInList.length,
          tapeOfWires k xInList⟩ := by
    simpa only [Nat.zero_add, Nat.add_zero, List.length_nil, List.nil_append] using hrun1
  rw [hrun1']
  have hslice_h : ∀ i < zHidList.length + 1,
      xData (encX.length + i) = (List.replicate zHidList.length true ++ [false]).getD i false := by
    intro i hi
    have hi' : i < encH.length := by rw [hh_len]; exact hi
    have hlt_d : encX.length + i < d := by
      have hlen_d : (encX ++ encH ++ encG).length = d := by rw [← hdata_split]
      rw [List.length_append, List.length_append] at hlen_d
      omega
    rw [hdata_eq _ hlt_d, hdata_split, List.append_assoc,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hi']
    simp [encH, encodeHidMarker, zHidList, List.getD_eq_getElem?_getD]
  have hy_slice : ∀ i < zHidList.length, yAssign (0 + i) = zHidList.getD i false := by
    intro i hi
    have hi' : i < c.numHid := by simpa [zHidList] using hi
    simp only [Nat.zero_add, yAssign, if_pos hi', zHidList, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, dif_pos hi', Option.getD_some, zHid]
  have hrun2 := run_copyHid (h := c.numHid) (data := encodeTermData c xIn)
    hk htot xData yAssign zHidList encX.length 0 xInList
    (gatesSteps (xInList ++ zHidList).length c.gates + rem)
    (by
      rw [← hh_len]
      change encX.length + encH.length ≤ (encodeTermData c xIn).length
      rw [hdata_split]
      simp)
    (by simp [zHidList]; omega)
    (by simp [xInList, zHidList]; omega)
    hslice_h hy_slice
  simp only [Nat.add_zero, Nat.zero_add] at hrun2
  rw [← hx_len, hrun2, show 1 + (encX.length + (zHidList.length + 1)) =
      1 + (encX.length + encH.length) by rw [hh_len]]
  have hxz_len : (xInList ++ zHidList).length = c.numIn + c.numHid := by
    simp [xInList, zHidList]
  have hslice_g : ∀ i < (encodeGates (xInList ++ zHidList).length c.gates).length,
      xData (encX.length + encH.length + i) =
        (encodeGates (xInList ++ zHidList).length c.gates).getD i false := by
    intro i hi
    rw [hxz_len] at hi ⊢
    have hlt_d : encX.length + encH.length + i < d := by
      change i < encG.length at hi
      have hlen_d : (encX ++ encH ++ encG).length = d := by rw [← hdata_split]
      rw [List.length_append, List.length_append] at hlen_d
      omega
    rw [hdata_eq _ hlt_d, hdata_split, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp [encG]
  have hwf_g : ∀ i : ℕ, (hi : i < c.gates.length) →
      c.gates[i].in1 < (xInList ++ zHidList).length + i ∧
      c.gates[i].in2 < (xInList ++ zHidList).length + i := by
    intro i hi
    rw [hxz_len]
    exact hwf.2 i hi
  rw [run_gates hk htot xData yAssign (1 + zHidList.length)
    (by simp [zHidList]; omega) c.gates (xInList ++ zHidList)
    (encX.length + encH.length) rem
    (by have := hwf.1; omega)
    (by
      rw [hxz_len]
      change encX.length + encH.length + encG.length = (encodeTermData c xIn).length
      rw [hdata_split, List.length_append, List.length_append])
    (by rw [hxz_len]; omega)
    hwf_g hslice_g]
  rfl

/-- Main theorem: `qLang k (encodeTermCircuitForQk k c xIn) = decide (c.parity xIn = 1)`. -/
theorem qLang_encodeTermCircuitForQk {k : ℕ} (hk : 48 ≤ k) (c : TermCircuit)
    (hwf : c.WellFormed) (xIn : Fin c.numIn → Bool)
    (hlen : qkEvalTotalLen c k ≤ k)
    (htime : (c.numIn + c.numHid + c.gates.length + 4) ^ 3 + 100 ≤ 2 ^ k) :
    qLang k (encodeTermCircuitForQk k c xIn) = decide (c.parity xIn = 1) := by
  set x := encodeTermCircuitForQk k c xIn
  set d := (encodeTermData c xIn).length
  set hdr := qkEvalHdrLen k
  have hd_eq : d = qkEvalDataLen c := encodeTermData_length c xIn
  have htot : hdr + d ≤ k := by rw [hd_eq]; exact hlen
  have hdw : 1 + c.numIn + c.numHid + c.gates.length ≤ d := by
    rw [hd_eq]; exact numWires_le_dataLen c hwf
  have hk2 : ¬ k < 2 := by omega
  have hd_le : d ≤ k := by omega
  have hh_le : c.numHid ≤ k := by omega
  have hv_ge : 1 ≤ vTM := by decide
  have hv_le : vTM ≤ k := by unfold vTM; omega
  have hread' : readFinBE x (Nat.clog 2 (k + 2)) 0 = vTM ∧
      readFinBE x (Nat.clog 2 (k + 2)) (Nat.clog 2 (k + 2)) = d ∧
      readFinBE x (Nat.clog 2 (k + 2)) (2 * Nat.clog 2 (k + 2)) = c.numHid :=
    readFinBE_encodeTermProgBit (k := k) (d := d) (h := c.numHid)
      (data := encodeTermData c xIn) hk hh_le htot
  have hpad : (List.finRange k).all
      (fun i => if hdr + d ≤ i.val then !x i else true) = true := by
    rw [List.all_eq_true]
    intro i _
    by_cases hi : hdr + d ≤ i.val
    · rw [if_pos hi]
      dsimp only [x, encodeTermCircuitForQk, encodeTermProgBit]
      have hl3 : 3 * Nat.clog 2 (k + 2) ≤ qkEvalHdrLen k := by
        unfold qkEvalHdrLen; dsimp only; omega
      have h1 : ¬ i.val < Nat.clog 2 (k + 2) := by change hdr + d ≤ i.val at hi; omega
      have h2 : ¬ i.val < 2 * Nat.clog 2 (k + 2) := by change hdr + d ≤ i.val at hi; omega
      have h3 : ¬ i.val < 3 * Nat.clog 2 (k + 2) := by change hdr + d ≤ i.val at hi; omega
      have h4 : ¬ i.val < qkEvalHdrLen k := by change hdr + d ≤ i.val at hi; omega
      have h5 : ¬ i.val < qkEvalHdrLen k + (encodeTermData c xIn).length := by
        change hdr + d ≤ i.val at hi; change ¬ i.val < hdr + d; omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
      rfl
    · simp [hi]
  unfold qLang
  rw [if_neg hk2]
  dsimp only
  rw [hread'.1, hread'.2.1, hread'.2.2]
  change (if 1 ≤ vTM ∧ vTM ≤ k ∧ d ≤ k ∧ c.numHid ≤ k ∧ hdr + d ≤ k ∧
      (List.finRange k).all (fun i => if hdr + d ≤ i.val then !x i else true) then _ else _) = _
  rw [if_pos ⟨hv_ge, hv_le, hd_le, hh_le, htot, hpad⟩]
  have hfold : (List.finRange (2 ^ c.numHid)).foldl (fun acc mask =>
      Bool.xor acc (qRunVM vTM d k x (fun j =>
        if _hj : j < d then
          if htot' : 3 * Nat.clog 2 (k + 2) + 48 * vTM * (8 + Nat.clog 2 (k + 2)) + j < k then
            x ⟨3 * Nat.clog 2 (k + 2) + 48 * vTM * (8 + Nat.clog 2 (k + 2)) + j, htot'⟩
          else false
        else false)
        (fun j => if j < c.numHid then mask.val.testBit j else false)
        (2 ^ k) ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩)) false =
      (List.finRange (2 ^ c.numHid)).foldl (fun acc mask =>
        Bool.xor acc (c.eval xIn (fun j => mask.val.testBit j.val))) false := by
    refine congr_arg (fun fn => List.foldl fn false (List.finRange (2 ^ c.numHid))) ?_
    funext acc mask
    congr 1
    exact qRunVM_encodeTermCircuitForQk hk c hwf xIn hlen htime mask
  rw [hfold, foldl_xor_eq_decide_sum]
  simp only [Bool.false_xor]
  congr 1
  have hsum_fin : ((List.finRange (2 ^ c.numHid)).map
      (fun mask => if c.eval xIn (fun j => mask.val.testBit j.val) then (1 : ZMod 2) else 0)).sum =
      ∑ mask : Fin (2 ^ c.numHid),
        if c.eval xIn (fun j => mask.val.testBit j.val) then (1 : ZMod 2) else 0 := by
    rw [← Fin.sum_univ_def]
  rw [hsum_fin]
  have hbij := finPow2_testBit_bijective c.numHid
  have hsum_eq : (∑ mask : Fin (2 ^ c.numHid),
      if c.eval xIn (fun j => mask.val.testBit j.val) then (1 : ZMod 2) else 0) =
      c.parity xIn := by
    unfold TermCircuit.parity
    exact Fintype.sum_bijective (fun (m : Fin (2 ^ c.numHid)) (j : Fin c.numHid) =>
      m.val.testBit j.val) hbij _ _ (fun _ => rfl)
  rw [hsum_eq]

end Superlinear.CompressionBridge

