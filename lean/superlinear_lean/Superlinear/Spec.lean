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

public import ModelTransfer.Circuits
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

/-!
# Trusted Specification: Explicit Bounded-Time NP Verifier Language `L_NP`

Defines the exact 3-tape deterministic bounded-time Turing machine verifier `V` and NP language
`L_N` from `proof.md ## Lang`:
- Input bit length `N` (rejects `N < 4`).
- `r = ⌊√N⌋` program prefix bits, followed by `M = N - r` data bits.
- Witness length bound `W(N) = (N + 2)^500` and step bound `T(N) = (N + 2)^10000`.
- `1^v 0` prefix for `v ≥ 1` nonhalting states followed by `48 v` transitions in lex order
  of `(state < v, dataSym, witnessSym, workSym)`, trailing bits zero, reject on invalid bounds
  or boundary overruns.
-/

@[expose] public section

namespace Superlinear

/-- Witness length bound `W(N) = (N + 2)^500` (`proof.md ## Lang`). -/
def W_bound (N : ℕ) : ℕ :=
  (N + 2) ^ 500

/-- Step clock bound `T(N) = (N + 2)^10000` (`proof.md ## Lang`). -/
def T_bound (N : ℕ) : ℕ :=
  (N + 2) ^ 10000

/-- Program prefix length `r = ⌊√N⌋` (`proof.md ## Lang`). -/
def progPrefixLen (N : ℕ) : ℕ :=
  Nat.sqrt N

/-- Data suffix length `M = N - ⌊√N⌋` (`proof.md ## Lang`). -/
def dataLen (N : ℕ) : ℕ :=
  N - progPrefixLen N

/-- Endmarked binary tape alphabet (`leftEnd`, `bit0`, `bit1`, `rightEnd`). -/
inductive TapeSym : Type
  | leftEnd
  | bit0
  | bit1
  | rightEnd
  deriving DecidableEq, Repr

/-- Work tape alphabet (`blank`, `zero`, `one`). -/
inductive WorkSym : Type
  | blank
  | zero
  | one
  deriving DecidableEq, Repr

/-- Head move direction (`left`, `stay`, `right`). -/
inductive TapeMove : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Decode a 2-bit big-endian pair into a `WorkSym` (`00=blank, 01=0, 10=1; 11=none`). -/
def decodeWorkSym : Bool → Bool → Option WorkSym
  | false, false => some WorkSym.blank
  | false, true => some WorkSym.zero
  | true, false => some WorkSym.one
  | true, true => none

/-- Decode a 2-bit big-endian pair into a `TapeMove` (`00=left, 01=stay, 10=right; 11=none`). -/
def decodeTapeMove : Bool → Bool → Option TapeMove
  | false, false => some TapeMove.left
  | false, true => some TapeMove.stay
  | true, false => some TapeMove.right
  | true, true => none

/-- Read a big-endian unsigned natural number from a slice `f[off .. off + len)`. -/
def readBigEndian (len : ℕ) (f : ℕ → Bool) (off : ℕ) : ℕ :=
  match len with
  | 0 => 0
  | len' + 1 =>
    let tail := readBigEndian len' f (off + 1)
    (if f off then 2 ^ len' else 0) + tail

/-- Bit width `⌈log₂(v + 2)⌉` for next-state indices in `{0, ..., v + 1}`. -/
def stateBitWidth (v : ℕ) : ℕ :=
  Nat.clog 2 (v + 2)

/-- Bit width of one transition entry (`2 + 6 + ⌈log₂(v + 2)⌉`). -/
def transEntryWidth (v : ℕ) : ℕ :=
  8 + stateBitWidth v

/-- Lexicographic ordinal `0 .. 47` of `(dataSym, witnessSym, workSym)`. -/
def tapeSymOrd : TapeSym → ℕ
  | TapeSym.leftEnd => 0
  | TapeSym.bit0 => 1
  | TapeSym.bit1 => 2
  | TapeSym.rightEnd => 3

/-- Lexicographic ordinal `0 .. 2` of `WorkSym`. -/
def workSymOrd : WorkSym → ℕ
  | WorkSym.blank => 0
  | WorkSym.zero => 1
  | WorkSym.one => 2

/-- Decoded transition entry. -/
structure TransEntry where
  writeWork : WorkSym
  moveData : TapeMove
  moveWit : TapeMove
  moveWork : TapeMove
  nextState : ℕ
  deriving DecidableEq, Repr

/-- Count leading `true` bits starting at index `0` inside `Fin r`. -/
def countLeadingOnes {r : ℕ} (prog : Fin r → Bool) (idx : ℕ) : ℕ :=
  if h : idx < r then
    if prog ⟨idx, h⟩ then 1 + countLeadingOnes prog (idx + 1) else 0
  else 0
termination_by r - idx

/-- Parsed universal verifier program header `v` from `1^v 0` + `48v` entries + trailing `0`s. -/
def parseProgHeader {r : ℕ} (prog : Fin r → Bool) : Option ℕ :=
  let v := countLeadingOnes prog 0
  if 1 ≤ v then
    let hdr := v + 1
    let tblBits := 48 * v * transEntryWidth v
    let tot := hdr + tblBits
    if tot ≤ r then
      if ∀ idx : Fin r, tot ≤ idx.val → prog idx = false then
        some v
      else none
    else none
  else none

/-- Read one transition entry for state `q < v` and scanned symbols `(ds, ws, wks)` from `prog`. -/
def readTransEntry {r : ℕ} (prog : Fin r → Bool) (v q : ℕ)
    (ds ws : TapeSym) (wks : WorkSym) : Option TransEntry :=
  let entIdx := q * 48 + tapeSymOrd ds * 12 + tapeSymOrd ws * 3 + workSymOrd wks
  let ew := transEntryWidth v
  let off := v + 1 + entIdx * ew
  let f : ℕ → Bool := fun k => if hk : k < r then prog ⟨k, hk⟩ else false
  match decodeWorkSym (f off) (f (off + 1)),
        decodeTapeMove (f (off + 2)) (f (off + 3)),
        decodeTapeMove (f (off + 4)) (f (off + 5)),
        decodeTapeMove (f (off + 6)) (f (off + 7)) with
  | some ww, some md, some mw, some mk =>
    let ns := readBigEndian (stateBitWidth v) f (off + 8)
    if ns < v + 2 then some ⟨ww, md, mw, mk, ns⟩ else none
  | _, _, _, _ => none

/-- Step a bounded tape head on `0 .. maxPos` rejecting on boundary overrun. -/
def stepHead (pos maxPos : ℕ) : TapeMove → Option ℕ
  | TapeMove.left => if pos = 0 then none else some (pos - 1)
  | TapeMove.stay => some pos
  | TapeMove.right => if pos < maxPos then some (pos + 1) else none

/-- Read symbol on an endmarked bit tape of length `m` at position `pos ∈ [0, m + 1]`. -/
def readEndmarkedTape (bits : ℕ → Bool) (m pos : ℕ) : TapeSym :=
  if pos = 0 then TapeSym.leftEnd
  else if pos ≤ m then if bits (pos - 1) then TapeSym.bit1 else TapeSym.bit0
  else TapeSym.rightEnd

/-- Machine configuration during execution (`1`-indexed work cell `1` mapped to index `0`). -/
structure VMConfig (T : ℕ) where
  state : ℕ
  dataHead : ℕ
  witHead : ℕ
  workHead : ℕ
  workTape : Fin (T + 1) → WorkSym

/-- Execute at most `rem` steps of the universal verifier from `cfg`, returning `true` iff it
reaches accepting state `v` without rejecting or exceeding `rem` transitions. -/
def runVM {r T : ℕ} (prog : Fin r → Bool) (v : ℕ) (dataBits : ℕ → Bool) (M : ℕ)
    (witBits : ℕ → Bool) (wLen : ℕ) (rem : ℕ) (cfg : VMConfig T) : Bool :=
  if cfg.state = v then true
  else if cfg.state = v + 1 then false
  else if cfg.state < v then
    match rem with
    | 0 => false
    | rem' + 1 =>
      let ds := readEndmarkedTape dataBits M cfg.dataHead
      let ws := readEndmarkedTape witBits wLen cfg.witHead
      let wks :=
        if hk : cfg.workHead < T + 1 then cfg.workTape ⟨cfg.workHead, hk⟩ else WorkSym.blank
      match readTransEntry prog v cfg.state ds ws wks with
      | none => false
      | some tr =>
        match stepHead cfg.dataHead (M + 1) tr.moveData,
              stepHead cfg.witHead (wLen + 1) tr.moveWit,
              stepHead cfg.workHead T tr.moveWork with
        | some dh', some wh', some kh' =>
          let wt' :=
            if hk : cfg.workHead < T + 1 then
              Function.update cfg.workTape ⟨cfg.workHead, hk⟩ tr.writeWork
            else cfg.workTape
          runVM prog v dataBits M witBits wLen rem' ⟨tr.nextState, dh', wh', kh', wt'⟩
        | _, _, _ => false
  else false

/-- Extract a prefix-and-data split and run the deterministic verifier `V` on input `x` and
witness `w` (`proof.md ## Lang`). -/
def verifierAccepts (N : ℕ) (x : Fin N → Bool) (w : List Bool) : Bool :=
  if N < 4 then false
  else if w.length > W_bound N then false
  else
    let r := progPrefixLen N
    let M := dataLen N
    have hr : r ≤ N := Nat.sqrt_le_self N
    let prog : Fin r → Bool := fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩
    match parseProgHeader prog with
    | none => false
    | some v =>
      let dataBits : ℕ → Bool := fun j =>
        if hj : r + j < N then x ⟨r + j, hj⟩ else false
      let witBits : ℕ → Bool := fun j => w.getD j false
      let T := T_bound N
      let cfg0 : VMConfig T := ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩
      runVM prog v dataBits M witBits w.length T cfg0

/-- Explicit NP language `L_N : (Fin N → Bool) → Bool`: accepts iff `V` accepts some witness of
length at most `W(N) = (N + 2)^500` (`proof.md ## Lang`). -/
noncomputable def L_NP (N : ℕ) (x : Fin N → Bool) : Bool :=
  letI := Classical.propDecidable
  if N < 4 then false
  else decide (∃ w : List Bool, w.length ≤ W_bound N ∧ verifierAccepts N x w = true)

/-- Specification equivalence:
`L_NP N x = true ↔ 4 ≤ N ∧ ∃ w, w.length ≤ W_bound N ∧ verifierAccepts N x w = true`. -/
theorem L_NP_eq_true_iff (N : ℕ) (x : Fin N → Bool) :
    L_NP N x = true ↔
      4 ≤ N ∧ ∃ w : List Bool, w.length ≤ W_bound N ∧ verifierAccepts N x w = true := by
  classical
  unfold L_NP
  by_cases h : N < 4
  · simp [h]
  · simp [h, Nat.le_of_not_lt h]

end Superlinear
