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

public import Superlinear.Spec
public import Superlinear.Interfaces
public import ModelTransfer.T1Field
public import ModelTransfer.T1T3Glue
public import ModelTransfer.T4CircuitTransfer
public import ModelTransfer.T5Multilinear
public import Compression.C3BitonicAndDiag
public import Mathlib.FieldTheory.Finite.GaloisField
import ModelTransfer.T2Predicate
import ModelTransfer.T3LocalDecode
import Compression.C2PackingAndIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computation, RAM, Diagonalization, and Model-Transfer Bridge

Implements:
1. Concrete universal TM program codec and register-machine compiler for `Superlinear.runVM`.
2. Concrete Program 1 (`ShiftTableTest k t b`) encoding in `runVM` with `O((M + 2)^4)` clock bound
   and unconditional proof of `ProgramsFitInLProp` Part 1.
3. Concrete `Q_k`, 16-register RAM machine (`proof.md §Diag 2 §M`), bitonic-sort trace checker
   (`§Diag 2 §R`), `XOR` communication mask verifier (`§Diag 2 §P`), `DiagH`, and `TransferB`
   (`§T4`), instantiating `Superlinear.ComputationLangs`.
4. `Diag §§3-5` circuit-to-contraction parity reduction factored cleanly over the
   `compression.md §§1-8` + RAM-compilation hypotheses, and `TransferB` + `T4`/`T5`
   decomposition toward `TransferBridgeProp` and `ProgramsFitInLProp` Part 2.
-/

@[expose] public section

namespace Superlinear.ComputationBridge

open ModelTransfer Compression

/-! ## Part 1: Universal TM Codec (`Superlinear.Spec`) -/

/-- Encode a `WorkSym` as a 2-bit big-endian pair matching `decodeWorkSym`. -/
def encodeWorkSym : WorkSym → Bool × Bool
  | WorkSym.blank => (false, false)
  | WorkSym.zero => (false, true)
  | WorkSym.one => (true, false)

/-- Encode a `TapeMove` as a 2-bit big-endian pair matching `decodeTapeMove`. -/
def encodeTapeMove : TapeMove → Bool × Bool
  | TapeMove.left => (false, false)
  | TapeMove.stay => (false, true)
  | TapeMove.right => (true, false)

theorem decodeWorkSym_encodeWorkSym (w : WorkSym) :
    decodeWorkSym (encodeWorkSym w).1 (encodeWorkSym w).2 = some w := by
  cases w <;> rfl

theorem decodeTapeMove_encodeTapeMove (m : TapeMove) :
    decodeTapeMove (encodeTapeMove m).1 (encodeTapeMove m).2 = some m := by
  cases m <;> rfl

/-- Inverse of `tapeSymOrd` on `0 .. 3`. -/
def tapeSymOfOrd : ℕ → TapeSym
  | 0 => TapeSym.leftEnd
  | 1 => TapeSym.bit0
  | 2 => TapeSym.bit1
  | _ => TapeSym.rightEnd

/-- Inverse of `workSymOrd` on `0 .. 2`. -/
def workSymOfOrd : ℕ → WorkSym
  | 0 => WorkSym.blank
  | 1 => WorkSym.zero
  | _ => WorkSym.one

theorem tapeSymOfOrd_tapeSymOrd (s : TapeSym) : tapeSymOfOrd (tapeSymOrd s) = s := by
  cases s <;> rfl

theorem workSymOfOrd_workSymOrd (w : WorkSym) : workSymOfOrd (workSymOrd w) = w := by
  cases w <;> rfl

theorem tapeSymOrd_lt (s : TapeSym) : tapeSymOrd s < 4 := by
  cases s <;> decide

theorem workSymOrd_lt (w : WorkSym) : workSymOrd w < 3 := by
  cases w <;> decide

/-- Bit `bitIdx` of a serialized `TransEntry` of state width `stateBitWidth v`. -/
def entryBit (v : ℕ) (tr : TransEntry) (bitIdx : ℕ) : Bool :=
  match bitIdx with
  | 0 => (encodeWorkSym tr.writeWork).1
  | 1 => (encodeWorkSym tr.writeWork).2
  | 2 => (encodeTapeMove tr.moveData).1
  | 3 => (encodeTapeMove tr.moveData).2
  | 4 => (encodeTapeMove tr.moveWit).1
  | 5 => (encodeTapeMove tr.moveWit).2
  | 6 => (encodeTapeMove tr.moveWork).1
  | 7 => (encodeTapeMove tr.moveWork).2
  | k + 8 => tr.nextState.testBit (stateBitWidth v - 1 - k)

/-- Bit `idx` of a serialized universal verifier program `1^v 0 || table || 0^*`. -/
def progBit (v : ℕ) (trans : ℕ → TapeSym → TapeSym → WorkSym → TransEntry) (idx : ℕ) : Bool :=
  if idx < v then true
  else if idx = v then false
  else
    let off := idx - (v + 1)
    let ew := transEntryWidth v
    let entIdx := off / ew
    let bitIdx := off % ew
    let q := entIdx / 48
    if q < v then
      let rem := entIdx % 48
      let ds := tapeSymOfOrd (rem / 12)
      let ws := tapeSymOfOrd ((rem % 12) / 3)
      let wks := workSymOfOrd (rem % 3)
      entryBit v (trans q ds ws wks) bitIdx
    else false

/-- Total encoded program bit-length `v + 1 + 48 * v * transEntryWidth v`. -/
def progTotalBits (v : ℕ) : ℕ :=
  v + 1 + 48 * v * transEntryWidth v

/-- Canonical serialized program prefix list for a deterministic transition table. -/
def encodeProgList (v : ℕ) (trans : ℕ → TapeSym → TapeSym → WorkSym → TransEntry) :
    List Bool :=
  List.ofFn (fun i : Fin (progTotalBits v) => progBit v trans i.val)

/-- Pad or project a program prefix list into `Fin r → Bool` with trailing zeros. -/
def progFromList {r : ℕ} (l : List Bool) : Fin r → Bool :=
  fun i => l.getD i.val false

theorem progFromList_encodeProgList {r : ℕ} (v : ℕ)
    (trans : ℕ → TapeSym → TapeSym → WorkSym → TransEntry) (i : Fin r) :
    progFromList (encodeProgList v trans) i = progBit v trans i.val := by
  unfold progFromList encodeProgList
  by_cases hi : i.val < progTotalBits v
  · simp [List.getD_eq_getElem?_getD, hi]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
      Option.getD_none]
    unfold progBit
    have h1 : ¬ i.val < v := by unfold progTotalBits at hi; omega
    have h2 : i.val ≠ v := by unfold progTotalBits at hi; omega
    simp only [h1, ↓reduceIte, h2]
    have hlt_ew : 0 < transEntryWidth v := by unfold transEntryWidth; omega
    have hge : 48 * v ≤ (i.val - (v + 1)) / transEntryWidth v := by
      rw [Nat.le_div_iff_mul_le hlt_ew]
      unfold progTotalBits at hi
      omega
    have hq : ¬ ((i.val - (v + 1)) / transEntryWidth v) / 48 < v := by omega
    simp [hq]

theorem readBigEndian_testBit_aux (n : ℕ) :
    ∀ (len : ℕ) (f : ℕ → Bool) (off : ℕ),
      (∀ k < len, f (off + k) = n.testBit (len - 1 - k)) →
      readBigEndian len f off = n % 2 ^ len
  | 0, f, off, _ => by simp [readBigEndian, Nat.mod_one]
  | len + 1, f, off, hf => by
    have h0 : f off = n.testBit len := by
      simpa using hf 0 (Nat.zero_lt_succ len)
    have htail : readBigEndian len f (off + 1) = n % 2 ^ len := by
      apply readBigEndian_testBit_aux n len f (off + 1)
      intro k hk
      have h := hf (k + 1) (Nat.succ_lt_succ hk)
      rw [show off + (k + 1) = off + 1 + k by omega,
        show len + 1 - 1 - (k + 1) = len - 1 - k by omega] at h
      exact h
    unfold readBigEndian
    rw [h0, htail, Nat.testBit_eq_decide_div_mod_eq, Nat.mod_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ len) with h | h
    · simp [h]
    · simp [h]; ring

theorem readBigEndian_encode {len n : ℕ} (hn : n < 2 ^ len) (f : ℕ → Bool) (off : ℕ)
    (hf : ∀ k < len, f (off + k) = n.testBit (len - 1 - k)) :
    readBigEndian len f off = n := by
  rw [readBigEndian_testBit_aux n len f off hf, Nat.mod_eq_of_lt hn]

private theorem countLeadingOnes_progBit {r : ℕ} (v : ℕ)
    (trans : ℕ → TapeSym → TapeSym → WorkSym → TransEntry)
    (hr : v + 1 ≤ r) :
    ∀ idx ≤ v, countLeadingOnes (fun i : Fin r => progBit v trans i.val) idx = v - idx := by
  intro idx hidx
  have key : ∀ d : ℕ, ∀ idx ≤ v, v - idx = d →
      countLeadingOnes (fun i : Fin r => progBit v trans i.val) idx = v - idx := by
    intro d
    induction d with
    | zero =>
      intro idx hidx hd
      have hiv : idx = v := by omega
      rw [hiv]
      have hlt : v < r := by omega
      rw [countLeadingOnes, dif_pos hlt]
      simp [progBit]
    | succ d ih =>
      intro idx hidx hd
      have hltv : idx < v := by omega
      have hltr : idx < r := by omega
      rw [countLeadingOnes, dif_pos hltr]
      have hp : progBit v trans idx = true := by simp [progBit, hltv]
      rw [hp, if_pos rfl, ih (idx + 1) (by omega) (by omega)]
      omega
  exact key (v - idx) idx hidx rfl

theorem parseProgHeader_encodeProg {r : ℕ} (v : ℕ) (hv : 1 ≤ v)
    (trans : ℕ → TapeSym → TapeSym → WorkSym → TransEntry)
    (hr : progTotalBits v ≤ r) :
    parseProgHeader (progFromList (r := r) (encodeProgList v trans)) = some v := by
  have hfun : progFromList (r := r) (encodeProgList v trans) =
      fun i : Fin r => progBit v trans i.val := by
    funext i
    exact progFromList_encodeProgList v trans i
  rw [hfun]
  have hclo := countLeadingOnes_progBit (r := r) v trans (by unfold progTotalBits at hr; omega)
    0 (Nat.zero_le v)
  rw [Nat.sub_zero] at hclo
  simp only [parseProgHeader, hclo, hv, ↓reduceIte]
  split_ifs with htot htrail
  · rfl
  · exfalso
    apply htrail
    intro idx hidx
    unfold progBit
    have h1 : ¬ idx.val < v := by omega
    have h2 : idx.val ≠ v := by omega
    simp only [h1, ↓reduceIte, h2]
    have hlt_ew : 0 < transEntryWidth v := by unfold transEntryWidth; omega
    have hge : 48 * v ≤ (idx.val - (v + 1)) / transEntryWidth v := by
      rw [Nat.le_div_iff_mul_le hlt_ew]
      omega
    have hq : ¬ ((idx.val - (v + 1)) / transEntryWidth v) / 48 < v := by omega
    simp [hq]
  · exfalso
    apply htot
    exact hr

theorem readTransEntry_encodeProg {r : ℕ} (v q : ℕ) (hq : q < v)
    (trans : ℕ → TapeSym → TapeSym → WorkSym → TransEntry)
    (hns : ∀ q' < v, ∀ ds ws wks, (trans q' ds ws wks).nextState < v + 2)
    (hr : progTotalBits v ≤ r) (ds ws : TapeSym) (wks : WorkSym) :
    readTransEntry (progFromList (r := r) (encodeProgList v trans)) v q ds ws wks =
      some (trans q ds ws wks) := by
  have hfun : progFromList (r := r) (encodeProgList v trans) =
      fun i : Fin r => progBit v trans i.val := by
    funext i
    exact progFromList_encodeProgList v trans i
  rw [hfun]
  unfold readTransEntry
  set entIdx := q * 48 + tapeSymOrd ds * 12 + tapeSymOrd ws * 3 + workSymOrd wks
  set ew := transEntryWidth v
  set off := v + 1 + entIdx * ew
  have hds := tapeSymOrd_lt ds
  have hws := tapeSymOrd_lt ws
  have hwks := workSymOrd_lt wks
  have hent : entIdx < 48 * v := by
    dsimp only [entIdx]
    omega
  have hew : 8 ≤ ew := by unfold ew transEntryWidth; omega
  have hf : ∀ k < ew,
      (if hk : off + k < r then progBit v trans (off + k) else false) =
        entryBit v (trans q ds ws wks) k := by
    intro k hk
    have hlt_r : off + k < r := by
      have : off + k < progTotalBits v := by
        dsimp only [off, ew, progTotalBits]
        have : (entIdx + 1) * transEntryWidth v ≤ 48 * v * transEntryWidth v :=
          Nat.mul_le_mul_right _ hent
        nlinarith
      omega
    rw [dif_pos hlt_r]
    unfold progBit
    have h1 : ¬ off + k < v := by dsimp only [off]; omega
    have h2 : off + k ≠ v := by dsimp only [off]; omega
    simp only [h1, ↓reduceIte, h2]
    have hsub : off + k - (v + 1) = k + ew * entIdx := by
      dsimp only [off]
      rw [Nat.mul_comm entIdx ew]
      omega
    have hew_pos : 0 < ew := by omega
    have hdiv : (off + k - (v + 1)) / ew = entIdx := by
      rw [hsub, Nat.add_mul_div_left _ _ hew_pos, Nat.div_eq_of_lt hk, Nat.zero_add]
    have hmod : (off + k - (v + 1)) % ew = k := by
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    have hq_div : entIdx / 48 = q := by dsimp only [entIdx]; omega
    have hrem : entIdx % 48 = tapeSymOrd ds * 12 + tapeSymOrd ws * 3 + workSymOrd wks := by
      dsimp only [entIdx]; omega
    have hds_div : (entIdx % 48) / 12 = tapeSymOrd ds := by rw [hrem]; omega
    have hws_div : ((entIdx % 48) % 12) / 3 = tapeSymOrd ws := by rw [hrem]; omega
    have hwks_mod : (entIdx % 48) % 3 = workSymOrd wks := by rw [hrem]; omega
    simp only [show (off + k - (v + 1)) / transEntryWidth v = entIdx from hdiv,
      show (off + k - (v + 1)) % transEntryWidth v = k from hmod,
      hq_div, if_pos hq, hds_div, hws_div, hwks_mod,
      tapeSymOfOrd_tapeSymOrd, workSymOfOrd_workSymOrd]
  have hf0 : (if hk : off < r then progBit v trans off else false) =
      entryBit v (trans q ds ws wks) 0 := by
    simpa using hf 0 (by omega)
  have hf1 : (if hk : off + 1 < r then progBit v trans (off + 1) else false) =
      entryBit v (trans q ds ws wks) 1 := hf 1 (by omega)
  have hf2 : (if hk : off + 2 < r then progBit v trans (off + 2) else false) =
      entryBit v (trans q ds ws wks) 2 := hf 2 (by omega)
  have hf3 : (if hk : off + 3 < r then progBit v trans (off + 3) else false) =
      entryBit v (trans q ds ws wks) 3 := hf 3 (by omega)
  have hf4 : (if hk : off + 4 < r then progBit v trans (off + 4) else false) =
      entryBit v (trans q ds ws wks) 4 := hf 4 (by omega)
  have hf5 : (if hk : off + 5 < r then progBit v trans (off + 5) else false) =
      entryBit v (trans q ds ws wks) 5 := hf 5 (by omega)
  have hf6 : (if hk : off + 6 < r then progBit v trans (off + 6) else false) =
      entryBit v (trans q ds ws wks) 6 := hf 6 (by omega)
  have hf7 : (if hk : off + 7 < r then progBit v trans (off + 7) else false) =
      entryBit v (trans q ds ws wks) 7 := hf 7 (by omega)
  dsimp only
  rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7]
  simp only [entryBit, decodeWorkSym_encodeWorkSym, decodeTapeMove_encodeTapeMove]
  have hns_lt : (trans q ds ws wks).nextState < v + 2 := hns q hq ds ws wks
  have hpow : (trans q ds ws wks).nextState < 2 ^ stateBitWidth v := by
    unfold stateBitWidth
    exact lt_of_lt_of_le hns_lt (Nat.le_pow_clog (by omega) _)
  have hbe : readBigEndian (stateBitWidth v)
      (fun k => if hk : k < r then progBit v trans k else false) (off + 8) =
      (trans q ds ws wks).nextState := by
    apply readBigEndian_encode hpow
    intro k hk
    have h := hf (k + 8) (by dsimp only [ew, transEntryWidth]; omega)
    rw [show off + (k + 8) = off + 8 + k by omega] at h
    exact h
  rw [hbe, if_pos hns_lt]

theorem runVM_witness_indep {r T v : ℕ} (prog : Fin r → Bool)
    (hwt : ∀ q < v, ∀ ds ws₁ ws₂ wks,
      readTransEntry prog v q ds ws₁ wks = readTransEntry prog v q ds ws₂ wks ∧
      ∀ tr, readTransEntry prog v q ds ws₁ wks = some tr → tr.moveWit = TapeMove.stay)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ) :
    ∀ (rem : ℕ) (cfg : VMConfig T), cfg.witHead = 0 →
      runVM prog v dataBits M witBits wLen rem cfg =
      runVM prog v dataBits M (fun _ => false) 0 rem cfg := by
  intro rem
  induction rem with
  | zero =>
    intro cfg _
    unfold runVM
    split_ifs <;> rfl
  | succ rem ih =>
    intro cfg hwh
    rw [runVM, runVM]
    by_cases hv : cfg.state = v
    · simp [hv]
    · by_cases hv1 : cfg.state = v + 1
      · simp [hv1]
      · by_cases hlt : cfg.state < v
        · simp only [hv, ↓reduceIte, hv1, hlt]
          set wks := if hk : cfg.workHead < T + 1 then cfg.workTape ⟨cfg.workHead, hk⟩
            else WorkSym.blank
          obtain ⟨heq, hstay⟩ := hwt cfg.state hlt
            (readEndmarkedTape dataBits M cfg.dataHead)
            (readEndmarkedTape witBits wLen cfg.witHead)
            (readEndmarkedTape (fun _ => false) 0 cfg.witHead) wks
          rw [heq]
          cases htr : readTransEntry prog v cfg.state
              (readEndmarkedTape dataBits M cfg.dataHead)
              (readEndmarkedTape (fun _ => false) 0 cfg.witHead) wks with
          | none => simp
          | some tr =>
            have hmw : tr.moveWit = TapeMove.stay := hstay tr (heq.trans htr)
            have hw1 : stepHead cfg.witHead (wLen + 1) tr.moveWit = some 0 := by
              simp [hmw, stepHead, hwh]
            have hw2 : stepHead cfg.witHead (0 + 1) tr.moveWit = some 0 := by
              simp [hmw, stepHead, hwh]
            dsimp only
            rw [hw1, hw2]
            cases stepHead cfg.dataHead (M + 1) tr.moveData with
            | none => simp
            | some dh' =>
              cases stepHead cfg.workHead T tr.moveWork with
              | none => simp
              | some kh' =>
                dsimp only
                exact ih _ rfl
        · simp [hv, hv1, hlt]

/-! ## Part 2: Register Machine DSL & Compiler to `runVM` -/

/-- Structured register-machine instructions over `R` interleaved unary registers on the work
tape, plus endmarked read-only data tape head control. -/
inductive RegInstr (R : ℕ) : Type
  | allocRow (next : ℕ)
  | clear (r : Fin R) (next : ℕ)
  | inc (r : Fin R) (next : ℕ)
  | dec (r : Fin R) (onZero next : ℕ)
  | cmpLt (r₁ r₂ : Fin R) (onLt onGe : ℕ)
  | copy (src dst : Fin R) (next : ℕ)
  | dataReset (next : ℕ)
  | dataStep (onZero onOne onOOB : ℕ)
  | accept
  | reject
  deriving DecidableEq, Repr

/-- Fixed TM state stride per `RegInstr R`. -/
def instrStride (R : ℕ) : ℕ :=
  6 * R + 16

/-- Execution state of a `RegInstr R` program. -/
structure RegState (R : ℕ) where
  pc : ℕ
  cap : ℕ
  regs : Fin R → ℕ
  dataHead : ℕ

/-- Single step of a `RegInstr R` program. Returns `Sum.inl Bool` on halt, `Sum.inr st'`
otherwise. -/
def stepRegInstr {R : ℕ} (prog : List (RegInstr R)) (dataBits : ℕ → Bool) (M : ℕ)
    (st : RegState R) : Bool ⊕ RegState R :=
  match prog[st.pc]? with
  | none => Sum.inl false
  | some ins =>
    match ins with
    | RegInstr.allocRow next =>
      Sum.inr ⟨next, st.cap + 1, st.regs, st.dataHead⟩
    | RegInstr.clear r next =>
      Sum.inr ⟨next, st.cap, Function.update st.regs r 0, st.dataHead⟩
    | RegInstr.inc r next =>
      if st.regs r < st.cap then
        Sum.inr ⟨next, st.cap, Function.update st.regs r (st.regs r + 1), st.dataHead⟩
      else Sum.inl false
    | RegInstr.dec r onZero next =>
      if st.regs r = 0 then Sum.inr ⟨onZero, st.cap, st.regs, st.dataHead⟩
      else Sum.inr ⟨next, st.cap, Function.update st.regs r (st.regs r - 1), st.dataHead⟩
    | RegInstr.cmpLt r₁ r₂ onLt onGe =>
      let nxt := if st.regs r₁ < st.regs r₂ then onLt else onGe
      Sum.inr ⟨nxt, st.cap, st.regs, st.dataHead⟩
    | RegInstr.copy src dst next =>
      Sum.inr ⟨next, st.cap, Function.update st.regs dst (st.regs src), st.dataHead⟩
    | RegInstr.dataReset next =>
      Sum.inr ⟨next, st.cap, st.regs, 1⟩
    | RegInstr.dataStep onZero onOne onOOB =>
      if st.dataHead = 0 then Sum.inl false
      else if st.dataHead ≤ M then
        let nxt := if dataBits (st.dataHead - 1) then onOne else onZero
        Sum.inr ⟨nxt, st.cap, st.regs, st.dataHead + 1⟩
      else Sum.inr ⟨onOOB, st.cap, st.regs, st.dataHead⟩
    | RegInstr.accept => Sum.inl true
    | RegInstr.reject => Sum.inl false

/-- Run a `RegInstr R` program for at most `fuel` high-level instructions. -/
def execRegProg {R : ℕ} (prog : List (RegInstr R)) (dataBits : ℕ → Bool) (M : ℕ) :
    ℕ → RegState R → Bool
  | 0, _ => false
  | fuel + 1, st =>
    match stepRegInstr prog dataBits M st with
    | Sum.inl b => b
    | Sum.inr st' => execRegProg prog dataBits M fuel st'

/-- Helper: map instruction target index `< prog.length` to TM state `pc * stride`. -/
def targetState (stride len tgt : ℕ) : ℕ :=
  if tgt < len then tgt * stride else len * stride + 1

/-- Helper for `returnLeft` transitions in `compileInstr`. -/
def ciRetLeft (S len tgt : ℕ) (wks : WorkSym) (locSub : ℕ) : TransEntry :=
  if wks = WorkSym.blank then
    ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, targetState S len tgt⟩
  else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, locSub⟩

/-- Helper for rightward work-head step transitions in `compileInstr`. -/
def ciStepRight (writeW : WorkSym) (ns : ℕ) : TransEntry :=
  ⟨writeW, TapeMove.stay, TapeMove.stay, TapeMove.right, ns⟩

/-- Helper for leftward work-head step transitions in `compileInstr`. -/
def ciStepLeft (writeW : WorkSym) (ns : ℕ) : TransEntry :=
  ⟨writeW, TapeMove.stay, TapeMove.stay, TapeMove.left, ns⟩

private theorem ciRetLeft_ns_lt {S len tgt : ℕ} {wks : WorkSym} {locSub : ℕ}
    (hloc : locSub < len * S + 2) (htg : targetState S len tgt < len * S + 2) :
    (ciRetLeft S len tgt wks locSub).nextState < len * S + 2 := by
  unfold ciRetLeft
  split_ifs <;> assumption

private theorem ciRetLeft_wit {S len tgt : ℕ} {wks : WorkSym} {locSub : ℕ} :
    (ciRetLeft S len tgt wks locSub).moveWit = TapeMove.stay := by
  unfold ciRetLeft
  split_ifs <;> rfl

/-- Compile `RegInstr.allocRow`. -/
def compileAllocRow (R len pc sub : ℕ) (wks : WorkSym) (next : ℕ) : TransEntry :=
  let S := instrStride R
  let loc (nxtSub : ℕ) : ℕ := pc * S + nxtSub
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  if sub = 0 then ciStepRight wks (loc 1)
  else if sub = 1 then
    if wks = WorkSym.blank then
      if 1 < R then ciStepRight WorkSym.zero (loc 2)
      else ciStepLeft WorkSym.zero (loc (R + 1))
    else ciStepRight wks (loc 1)
  else if sub < R + 1 then
    let c := sub - 1
    if c + 1 < R then ciStepRight WorkSym.zero (loc (sub + 1))
    else ciStepLeft WorkSym.zero (loc (R + 1))
  else if sub = R + 1 then ciRetLeft S len next wks (loc sub)
  else rej

/-- Compile `RegInstr.clear`. -/
def compileClear {R : ℕ} (len pc sub : ℕ) (wks : WorkSym) (r : Fin R)
    (next : ℕ) : TransEntry :=
  let S := instrStride R
  let loc (nxtSub : ℕ) : ℕ := pc * S + nxtSub
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  if sub = 0 then ciStepRight wks (loc 1)
  else if sub < R + 1 then
    let c := sub - 1
    if wks = WorkSym.blank then ciStepLeft wks (loc (R + 1))
    else
      let w' := if c = r.val then WorkSym.zero else wks
      let nc := (c + 1) % R
      ciStepRight w' (loc (1 + nc))
  else if sub = R + 1 then ciRetLeft S len next wks (loc sub)
  else rej

/-- Compile `RegInstr.inc`. -/
def compileInc {R : ℕ} (len pc sub : ℕ) (wks : WorkSym) (r : Fin R)
    (next : ℕ) : TransEntry :=
  let S := instrStride R
  let loc (nxtSub : ℕ) : ℕ := pc * S + nxtSub
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  if sub = 0 then ciStepRight wks (loc 1)
  else if sub < R + 1 then
    let c := sub - 1
    if wks = WorkSym.blank then rej
    else if c = r.val ∧ wks = WorkSym.zero then ciStepLeft WorkSym.one (loc (R + 1))
    else ciStepRight wks (loc (1 + (c + 1) % R))
  else if sub = R + 1 then ciRetLeft S len next wks (loc sub)
  else rej

/-- Compile `RegInstr.dec`. -/
def compileDec {R : ℕ} (len pc sub : ℕ) (wks : WorkSym) (r : Fin R)
    (onZero next : ℕ) : TransEntry :=
  let S := instrStride R
  let loc (nxtSub : ℕ) : ℕ := pc * S + nxtSub
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  if sub = 0 then ciStepRight wks (loc 1)
  else if sub < R + 1 then
    let c := sub - 1
    if wks = WorkSym.blank then ciStepLeft wks (loc (4 * R + 1))
    else if c = r.val then
      if wks = WorkSym.one then ciStepRight wks (loc (1 + R + (c + 1) % R))
      else ciStepLeft wks (loc (4 * R + 1))
    else ciStepRight wks (loc (1 + (c + 1) % R))
  else if sub < 2 * R + 1 then
    let c := sub - (1 + R)
    if wks = WorkSym.blank then ciStepLeft wks (loc (2 * R + 1 + r.val))
    else if c = r.val then
      if wks = WorkSym.one then ciStepRight wks (loc (1 + R + (c + 1) % R))
      else ciStepLeft wks (loc (2 * R + 1))
    else ciStepRight wks (loc (1 + R + (c + 1) % R))
  else if sub < 3 * R + 1 then
    let k := sub - (2 * R + 1)
    if k + 1 < R then ciStepLeft wks (loc (2 * R + 1 + k + 1))
    else ciStepLeft WorkSym.zero (loc (4 * R + 2))
  else if sub = 4 * R + 1 then ciRetLeft S len onZero wks (loc sub)
  else if sub = 4 * R + 2 then ciRetLeft S len next wks (loc sub)
  else rej

/-- Compile `RegInstr.cmpLt`. -/
def compileCmpLt {R : ℕ} (len pc sub : ℕ) (wks : WorkSym) (r₁ r₂ : Fin R)
    (onLt onGe : ℕ) : TransEntry :=
  let S := instrStride R
  let loc (nxtSub : ℕ) : ℕ := pc * S + nxtSub
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  if r₁ = r₂ then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, targetState S len onGe⟩
  else
    let lo := min r₁.val r₂.val
    let hi := max r₁.val r₂.val
    let ltTgt := if r₁.val < r₂.val then onLt else onGe
    let gtTgt := if r₁.val < r₂.val then onGe else onLt
    if sub = 0 then ciStepRight wks (loc 1)
    else if sub < R + 1 then
      let c := sub - 1
      if wks = WorkSym.blank then ciStepLeft wks (loc (3 * R + 2))
      else if c = lo then
        if wks = WorkSym.one then ciStepRight wks (loc (1 + R + (c + 1) % R))
        else ciStepRight wks (loc (1 + (c + 1) % R))
      else if c = hi then
        if wks = WorkSym.one then ciStepLeft wks (loc (3 * R + 1))
        else ciStepLeft wks (loc (3 * R + 2))
      else ciStepRight wks (loc (1 + (c + 1) % R))
    else if sub < 2 * R + 1 then
      let c := sub - (1 + R)
      if wks = WorkSym.blank then ciStepLeft wks (loc (3 * R + 2))
      else if c = hi then
        if wks = WorkSym.one then ciStepRight wks (loc (1 + (c + 1) % R))
        else ciStepLeft wks (loc (3 * R + 3))
      else ciStepRight wks (loc (1 + R + (c + 1) % R))
    else if sub = 3 * R + 1 then ciRetLeft S len ltTgt wks (loc sub)
    else if sub = 3 * R + 2 then ciRetLeft S len onGe wks (loc sub)
    else if sub = 3 * R + 3 then ciRetLeft S len gtTgt wks (loc sub)
    else rej

/-- Compile `RegInstr.copy` when `src < dst`. -/
def compileCopyFwd {R : ℕ} (len pc sub : ℕ) (wks : WorkSym) (src dst : Fin R)
    (next : ℕ) : TransEntry :=
  let S := instrStride R
  let loc (nxtSub : ℕ) : ℕ := pc * S + nxtSub
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  if sub = 0 then ciStepRight wks (loc 1)
  else if sub < R + 1 then
    let c := sub - 1
    if wks = WorkSym.blank then ciStepLeft wks (loc (5 * R + 1))
    else if c = src.val then
      if wks = WorkSym.one then ciStepRight wks (loc (1 + R + (c + 1) % R))
      else ciStepRight wks (loc (1 + (c + 1) % R))
    else if c = dst.val then ciStepRight WorkSym.zero (loc (1 + (c + 1) % R))
    else ciStepRight wks (loc (1 + (c + 1) % R))
  else if sub < 2 * R + 1 then
    let c := sub - (1 + R)
    if wks = WorkSym.blank then ciStepLeft wks (loc (5 * R + 1))
    else if c = dst.val then ciStepRight WorkSym.one (loc (1 + (c + 1) % R))
    else ciStepRight wks (loc (1 + R + (c + 1) % R))
  else if sub = 5 * R + 1 then ciRetLeft S len next wks (loc sub)
  else rej

/-- Compile `RegInstr.copy` when `dst < src`. -/
def compileCopyBwd {R : ℕ} (len pc sub : ℕ) (wks : WorkSym) (src dst : Fin R)
    (next : ℕ) : TransEntry :=
  let S := instrStride R
  let loc (nxtSub : ℕ) : ℕ := pc * S + nxtSub
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  let d := src.val - dst.val
  if sub = 0 then ciStepRight wks (loc 1)
  else if sub < R + 1 then
    let c := sub - 1
    if wks = WorkSym.blank then ciStepLeft wks (loc (R + 1))
    else
      let w' := if c = dst.val then WorkSym.zero else wks
      ciStepRight w' (loc (1 + (c + 1) % R))
  else if sub = R + 1 then
    if wks = WorkSym.blank then ciStepRight wks (loc (R + 2))
    else ciStepLeft wks (loc (R + 1))
  else if sub < 2 * R + 2 then
    let c := sub - (R + 2)
    if wks = WorkSym.blank then ciStepLeft wks (loc (5 * R + 1))
    else if c = src.val then
      if wks = WorkSym.one then ciStepLeft wks (loc (2 * R + 2))
      else ciStepLeft wks (loc (5 * R + 1))
    else ciStepRight wks (loc (R + 2 + (c + 1) % R))
  else if sub < 3 * R + 2 then
    let k := sub - (2 * R + 2)
    if k + 1 < d then ciStepLeft wks (loc (2 * R + 2 + k + 1))
    else ciStepRight WorkSym.one (loc (3 * R + 2))
  else if sub < 4 * R + 2 then
    let k := sub - (3 * R + 2)
    if k + 1 < d then ciStepRight wks (loc (3 * R + 2 + k + 1))
    else ciStepRight wks (loc (R + 2 + (src.val + 1) % R))
  else if sub = 5 * R + 1 then ciRetLeft S len next wks (loc sub)
  else rej

/-- Compile `RegInstr.copy`. -/
def compileCopy {R : ℕ} (len pc sub : ℕ) (wks : WorkSym) (src dst : Fin R)
    (next : ℕ) : TransEntry :=
  let S := instrStride R
  if src = dst then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, targetState S len next⟩
  else if src.val < dst.val then compileCopyFwd len pc sub wks src dst next
  else compileCopyBwd len pc sub wks src dst next

/-- Compile a single `RegInstr R` at `pc` (with `len = prog.length`, `v = len * stride`) into a
transition function `sub < stride → TapeSym → WorkSym → TransEntry`. -/
def compileInstr {R : ℕ} (len pc : ℕ) (ins : RegInstr R) (sub : ℕ)
    (ds : TapeSym) (wks : WorkSym) : TransEntry :=
  let S := instrStride R
  let v := len * S
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, v + 1⟩
  let acc : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, v⟩
  match ins with
  | RegInstr.allocRow next => compileAllocRow R len pc sub wks next
  | RegInstr.clear r next => compileClear len pc sub wks r next
  | RegInstr.inc r next => compileInc len pc sub wks r next
  | RegInstr.dec r onZero next => compileDec len pc sub wks r onZero next
  | RegInstr.cmpLt r₁ r₂ onLt onGe => compileCmpLt len pc sub wks r₁ r₂ onLt onGe
  | RegInstr.copy src dst next => compileCopy len pc sub wks src dst next
  | RegInstr.dataReset next =>
    if sub = 0 then
      match ds with
      | TapeSym.leftEnd => ⟨wks, TapeMove.right, TapeMove.stay, TapeMove.stay,
          targetState S len next⟩
      | _ => ⟨wks, TapeMove.left, TapeMove.stay, TapeMove.stay, pc * S⟩
    else rej
  | RegInstr.dataStep onZero onOne onOOB =>
    if sub = 0 then
      match ds with
      | TapeSym.leftEnd => rej
      | TapeSym.bit0 => ⟨wks, TapeMove.right, TapeMove.stay, TapeMove.stay,
          targetState S len onZero⟩
      | TapeSym.bit1 => ⟨wks, TapeMove.right, TapeMove.stay, TapeMove.stay,
          targetState S len onOne⟩
      | TapeSym.rightEnd => ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          targetState S len onOOB⟩
    else rej
  | RegInstr.accept => acc
  | RegInstr.reject => rej

/-- Global TM transition function for a compiled `RegInstr R` program. -/
def compileTrans {R : ℕ} (prog : List (RegInstr R)) (q : ℕ)
    (ds _ws : TapeSym) (wks : WorkSym) : TransEntry :=
  let S := instrStride R
  let len := prog.length
  let pc := q / S
  let sub := q % S
  match prog[pc]? with
  | none => ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  | some ins => compileInstr len pc ins sub ds wks

/-- Every jump target of an instruction lies strictly below `len`. -/
def insTargetsOk {R : ℕ} (len : ℕ) : RegInstr R → Prop
  | RegInstr.allocRow next => next < len
  | RegInstr.clear _ next => next < len
  | RegInstr.inc _ next => next < len
  | RegInstr.dec _ onZero next => onZero < len ∧ next < len
  | RegInstr.cmpLt _ _ onLt onGe => onLt < len ∧ onGe < len
  | RegInstr.copy _ _ next => next < len
  | RegInstr.dataReset next => next < len
  | RegInstr.dataStep onZero onOne onOOB => onZero < len ∧ onOne < len ∧ onOOB < len
  | RegInstr.accept => True
  | RegInstr.reject => True

private theorem targetState_lt {R : ℕ} {len tgt : ℕ} :
    targetState (instrStride R) len tgt < len * instrStride R + 2 := by
  unfold targetState
  split_ifs with h
  · have hpos : 0 < instrStride R := by unfold instrStride; omega
    have : tgt * instrStride R < len * instrStride R := Nat.mul_lt_mul_of_pos_right h hpos
    omega
  · omega

private theorem loc_lt_bound {R len pc nxtSub : ℕ} (hpc : pc < len)
    (hn : nxtSub < instrStride R) :
    pc * instrStride R + nxtSub < len * instrStride R + 2 := by
  have : (pc + 1) * instrStride R ≤ len * instrStride R := Nat.mul_le_mul_right _ hpc
  nlinarith

private theorem stepRight_props {R len pc nxtSub : ℕ} (hpc : pc < len) (w : WorkSym)
    (hn : nxtSub < instrStride R) :
    (ciStepRight w (pc * instrStride R + nxtSub)).nextState < len * instrStride R + 2 ∧
    (ciStepRight w (pc * instrStride R + nxtSub)).moveWit = TapeMove.stay :=
  ⟨loc_lt_bound hpc hn, rfl⟩

private theorem stepLeft_props {R len pc nxtSub : ℕ} (hpc : pc < len) (w : WorkSym)
    (hn : nxtSub < instrStride R) :
    (ciStepLeft w (pc * instrStride R + nxtSub)).nextState < len * instrStride R + 2 ∧
    (ciStepLeft w (pc * instrStride R + nxtSub)).moveWit = TapeMove.stay :=
  ⟨loc_lt_bound hpc hn, rfl⟩

private theorem retLeft_props {R len pc tgt sub : ℕ} (hpc : pc < len) (wks : WorkSym)
    (hn : sub < instrStride R) :
    (ciRetLeft (instrStride R) len tgt wks (pc * instrStride R + sub)).nextState <
      len * instrStride R + 2 ∧
    (ciRetLeft (instrStride R) len tgt wks (pc * instrStride R + sub)).moveWit = TapeMove.stay :=
  ⟨ciRetLeft_ns_lt (loc_lt_bound hpc hn) targetState_lt, ciRetLeft_wit⟩

private theorem ite_trans_props {P : Prop} [Decidable P] {a b : TransEntry} {B : ℕ}
    (ha : a.nextState < B ∧ a.moveWit = TapeMove.stay)
    (hb : b.nextState < B ∧ b.moveWit = TapeMove.stay) :
    (if P then a else b).nextState < B ∧ (if P then a else b).moveWit = TapeMove.stay := by
  split_ifs <;> assumption

private theorem compileAllocRow_props {R len pc sub : ℕ} (hpc : pc < len)
    (wks : WorkSym) (next : ℕ) :
    (compileAllocRow R len pc sub wks next).nextState < len * instrStride R + 2 ∧
    (compileAllocRow R len pc sub wks next).moveWit = TapeMove.stay := by
  unfold compileAllocRow
  dsimp only
  by_cases h0 : sub = 0
  · rw [if_pos h0]; exact stepRight_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h0]
  by_cases h1 : sub = 1
  · rw [if_pos h1]
    repeat' apply ite_trans_props
    · exact stepRight_props hpc _ (by unfold instrStride; omega)
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepRight_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h1]
  by_cases h2 : sub < R + 1
  · rw [if_pos h2]
    by_cases hs : sub - 1 + 1 < R
    · rw [if_pos hs]; exact stepRight_props hpc _ (by unfold instrStride; omega)
    · rw [if_neg hs]; exact stepLeft_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h2]
  by_cases h3 : sub = R + 1
  · rw [if_pos h3]; exact retLeft_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h3]; exact ⟨by simp, rfl⟩

private theorem compileClear_props {R len pc sub : ℕ} (hpc : pc < len) (wks : WorkSym)
    (r : Fin R) (next : ℕ) :
    (compileClear len pc sub wks r next).nextState < len * instrStride R + 2 ∧
    (compileClear len pc sub wks r next).moveWit = TapeMove.stay := by
  have hR : 0 < R := r.pos
  unfold compileClear
  dsimp only
  by_cases h0 : sub = 0
  · rw [if_pos h0]
    exact stepRight_props hpc _ (by unfold instrStride; omega)
  · rw [if_neg h0]
    by_cases h1 : sub < R + 1
    · rw [if_pos h1]
      by_cases hb : wks = WorkSym.blank
      · rw [if_pos hb]
        exact stepLeft_props hpc _ (by unfold instrStride; omega)
      · rw [if_neg hb]
        exact stepRight_props hpc _
          (by unfold instrStride; have := Nat.mod_lt (sub - 1 + 1) hR; omega)
    · rw [if_neg h1]
      by_cases h2 : sub = R + 1
      · rw [if_pos h2]
        exact retLeft_props hpc _ (by unfold instrStride; omega)
      · rw [if_neg h2]
        exact ⟨by simp, rfl⟩

private theorem compileInc_props {R len pc sub : ℕ} (hpc : pc < len) (wks : WorkSym)
    (r : Fin R) (next : ℕ) :
    (compileInc len pc sub wks r next).nextState < len * instrStride R + 2 ∧
    (compileInc len pc sub wks r next).moveWit = TapeMove.stay := by
  have hR : 0 < R := r.pos
  unfold compileInc
  dsimp only
  by_cases h0 : sub = 0
  · rw [if_pos h0]
    exact stepRight_props hpc _ (by unfold instrStride; omega)
  · rw [if_neg h0]
    by_cases h1 : sub < R + 1
    · rw [if_pos h1]
      by_cases hb : wks = WorkSym.blank
      · rw [if_pos hb]
        exact ⟨by simp, rfl⟩
      · rw [if_neg hb]
        by_cases hc : sub - 1 = r.val ∧ wks = WorkSym.zero
        · rw [if_pos hc]
          exact stepLeft_props hpc _ (by unfold instrStride; omega)
        · rw [if_neg hc]
          exact stepRight_props hpc _ (by
            unfold instrStride; have := Nat.mod_lt (sub - 1 + 1) hR; omega)
    · rw [if_neg h1]
      by_cases h2 : sub = R + 1
      · rw [if_pos h2]
        exact retLeft_props hpc _ (by unfold instrStride; omega)
      · rw [if_neg h2]
        exact ⟨by simp, rfl⟩

private theorem compileDec_props {R len pc sub : ℕ} (hpc : pc < len) (wks : WorkSym)
    (r : Fin R) (onZero next : ℕ) :
    (compileDec len pc sub wks r onZero next).nextState < len * instrStride R + 2 ∧
    (compileDec len pc sub wks r onZero next).moveWit = TapeMove.stay := by
  have hR : 0 < R := r.pos
  unfold compileDec
  dsimp only
  have hm1 : ∀ x, 1 + x % R < instrStride R := fun x => by
    unfold instrStride; have := Nat.mod_lt x hR; omega
  have hm2 : ∀ x, 1 + R + x % R < instrStride R := fun x => by
    unfold instrStride; have := Nat.mod_lt x hR; omega
  by_cases h0 : sub = 0
  · rw [if_pos h0]; exact stepRight_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h0]
  by_cases h1 : sub < R + 1
  · rw [if_pos h1]
    repeat' apply ite_trans_props
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepRight_props hpc _ (hm2 _)
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepRight_props hpc _ (hm1 _)
  rw [if_neg h1]
  by_cases h2 : sub < 2 * R + 1
  · rw [if_pos h2]
    repeat' apply ite_trans_props
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepRight_props hpc _ (hm2 _)
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepRight_props hpc _ (hm2 _)
  rw [if_neg h2]
  by_cases h3 : sub < 3 * R + 1
  · rw [if_pos h3]
    by_cases hk : sub - (2 * R + 1) + 1 < R
    · rw [if_pos hk]; exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · rw [if_neg hk]; exact stepLeft_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h3]
  by_cases h4 : sub = 4 * R + 1
  · rw [if_pos h4]; exact retLeft_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h4]
  by_cases h5 : sub = 4 * R + 2
  · rw [if_pos h5]; exact retLeft_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h5]; exact ⟨by simp, rfl⟩

private theorem compileCmpLt_props {R len pc sub : ℕ} (hpc : pc < len) (wks : WorkSym)
    (r₁ r₂ : Fin R) (onLt onGe : ℕ) :
    (compileCmpLt len pc sub wks r₁ r₂ onLt onGe).nextState < len * instrStride R + 2 ∧
    (compileCmpLt len pc sub wks r₁ r₂ onLt onGe).moveWit = TapeMove.stay := by
  have hR : 0 < R := r₁.pos
  unfold compileCmpLt
  dsimp only
  have hm1 : ∀ x, 1 + x % R < instrStride R := fun x => by
    unfold instrStride; have := Nat.mod_lt x hR; omega
  have hm2 : ∀ x, 1 + R + x % R < instrStride R := fun x => by
    unfold instrStride; have := Nat.mod_lt x hR; omega
  by_cases hr : r₁ = r₂
  · rw [if_pos hr]; exact ⟨targetState_lt, rfl⟩
  rw [if_neg hr]
  by_cases h0 : sub = 0
  · rw [if_pos h0]; exact stepRight_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h0]
  by_cases h1 : sub < R + 1
  · rw [if_pos h1]
    repeat' apply ite_trans_props
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepRight_props hpc _ (hm2 _)
    · exact stepRight_props hpc _ (hm1 _)
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepRight_props hpc _ (hm1 _)
  rw [if_neg h1]
  by_cases h2 : sub < 2 * R + 1
  · rw [if_pos h2]
    repeat' apply ite_trans_props
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepRight_props hpc _ (hm1 _)
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepRight_props hpc _ (hm2 _)
  rw [if_neg h2]
  by_cases h3 : sub = 3 * R + 1
  · rw [if_pos h3]; exact retLeft_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h3]
  by_cases h4 : sub = 3 * R + 2
  · rw [if_pos h4]; exact retLeft_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h4]
  by_cases h5 : sub = 3 * R + 3
  · rw [if_pos h5]; exact retLeft_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h5]; exact ⟨by simp, rfl⟩

private theorem compileCopyFwd_props {R len pc sub : ℕ} (hpc : pc < len) (wks : WorkSym)
    (src dst : Fin R) (next : ℕ) :
    (compileCopyFwd len pc sub wks src dst next).nextState < len * instrStride R + 2 ∧
    (compileCopyFwd len pc sub wks src dst next).moveWit = TapeMove.stay := by
  have hR : 0 < R := src.pos
  unfold compileCopyFwd
  dsimp only
  have hm1 : ∀ x, 1 + x % R < instrStride R := fun x => by
    unfold instrStride; have := Nat.mod_lt x hR; omega
  have hm2 : ∀ x, 1 + R + x % R < instrStride R := fun x => by
    unfold instrStride; have := Nat.mod_lt x hR; omega
  by_cases h0 : sub = 0
  · rw [if_pos h0]; exact stepRight_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h0]
  by_cases h1 : sub < R + 1
  · rw [if_pos h1]
    repeat' apply ite_trans_props
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepRight_props hpc _ (hm2 _)
    · exact stepRight_props hpc _ (hm1 _)
    · exact stepRight_props hpc _ (hm1 _)
    · exact stepRight_props hpc _ (hm1 _)
  rw [if_neg h1]
  by_cases h2 : sub < 2 * R + 1
  · rw [if_pos h2]
    repeat' apply ite_trans_props
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepRight_props hpc _ (hm1 _)
    · exact stepRight_props hpc _ (hm2 _)
  rw [if_neg h2]
  by_cases h5 : sub = 5 * R + 1
  · rw [if_pos h5]; exact retLeft_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h5]; exact ⟨by simp, rfl⟩

private theorem compileCopyBwd_props {R len pc sub : ℕ} (hpc : pc < len) (wks : WorkSym)
    (src dst : Fin R) (next : ℕ) :
    (compileCopyBwd len pc sub wks src dst next).nextState < len * instrStride R + 2 ∧
    (compileCopyBwd len pc sub wks src dst next).moveWit = TapeMove.stay := by
  have hR : 0 < R := src.pos
  unfold compileCopyBwd
  dsimp only
  have hm1 : ∀ x, 1 + x % R < instrStride R := fun x => by
    unfold instrStride; have := Nat.mod_lt x hR; omega
  have hm3 : ∀ x, R + 2 + x % R < instrStride R := fun x => by
    unfold instrStride; have := Nat.mod_lt x hR; omega
  by_cases h0 : sub = 0
  · rw [if_pos h0]; exact stepRight_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h0]
  by_cases h1 : sub < R + 1
  · rw [if_pos h1]
    repeat' apply ite_trans_props
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepRight_props hpc _ (hm1 _)
  rw [if_neg h1]
  by_cases h2 : sub = R + 1
  · rw [if_pos h2]
    repeat' apply ite_trans_props
    · exact stepRight_props hpc _ (by unfold instrStride; omega)
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h2]
  by_cases h3 : sub < 2 * R + 2
  · rw [if_pos h3]
    repeat' apply ite_trans_props
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · exact stepRight_props hpc _ (hm3 _)
  rw [if_neg h3]
  by_cases h4 : sub < 3 * R + 2
  · rw [if_pos h4]
    by_cases hk : sub - (2 * R + 2) + 1 < src.val - dst.val
    · rw [if_pos hk]; exact stepLeft_props hpc _ (by unfold instrStride; omega)
    · rw [if_neg hk]; exact stepRight_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h4]
  by_cases h5 : sub < 4 * R + 2
  · rw [if_pos h5]
    by_cases hk : sub - (3 * R + 2) + 1 < src.val - dst.val
    · rw [if_pos hk]; exact stepRight_props hpc _ (by unfold instrStride; omega)
    · rw [if_neg hk]; exact stepRight_props hpc _ (hm3 _)
  rw [if_neg h5]
  by_cases h6 : sub = 5 * R + 1
  · rw [if_pos h6]; exact retLeft_props hpc _ (by unfold instrStride; omega)
  rw [if_neg h6]; exact ⟨by simp, rfl⟩

private theorem compileInstr_props {R : ℕ} (len pc : ℕ) (hpc : pc < len)
    (ins : RegInstr R) (sub : ℕ) (ds : TapeSym) (wks : WorkSym) :
    (compileInstr len pc ins sub ds wks).nextState < len * instrStride R + 2 ∧
    (compileInstr len pc ins sub ds wks).moveWit = TapeMove.stay := by
  unfold compileInstr
  cases ins with
  | allocRow next => exact compileAllocRow_props hpc wks next
  | clear r next => exact compileClear_props hpc wks r next
  | inc r next => exact compileInc_props hpc wks r next
  | dec r onZero next => exact compileDec_props hpc wks r onZero next
  | cmpLt r₁ r₂ onLt onGe => exact compileCmpLt_props hpc wks r₁ r₂ onLt onGe
  | copy src dst next =>
    dsimp only
    unfold compileCopy
    dsimp only
    split_ifs
    · exact ⟨targetState_lt, rfl⟩
    · exact compileCopyFwd_props hpc wks src dst next
    · exact compileCopyBwd_props hpc wks src dst next
  | dataReset next =>
    dsimp only
    have hpc_mul : pc * instrStride R < len * instrStride R + 2 := by
      have hS : 0 < instrStride R := by unfold instrStride; omega
      have := Nat.mul_lt_mul_of_pos_right hpc hS
      omega
    by_cases h0 : sub = 0
    · rw [if_pos h0]
      cases ds
      · exact ⟨targetState_lt, rfl⟩
      · exact ⟨hpc_mul, rfl⟩
      · exact ⟨hpc_mul, rfl⟩
      · exact ⟨hpc_mul, rfl⟩
    · rw [if_neg h0]
      exact ⟨by simp, rfl⟩
  | dataStep onZero onOne onOOB =>
    dsimp only
    by_cases h0 : sub = 0
    · rw [if_pos h0]
      cases ds
      · exact ⟨by simp, rfl⟩
      · exact ⟨targetState_lt, rfl⟩
      · exact ⟨targetState_lt, rfl⟩
      · exact ⟨targetState_lt, rfl⟩
    · rw [if_neg h0]
      exact ⟨by simp, rfl⟩
  | accept => exact ⟨by dsimp only; omega, rfl⟩
  | reject => exact ⟨by dsimp only; omega, rfl⟩

theorem compileTrans_nextState_lt {R : ℕ} (prog : List (RegInstr R)) (q : ℕ)
    (ds ws : TapeSym) (wks : WorkSym) :
    (compileTrans prog q ds ws wks).nextState < prog.length * instrStride R + 2 := by
  unfold compileTrans
  dsimp only
  cases hget : prog[q / instrStride R]? with
  | none => dsimp only; omega
  | some ins =>
    exact (compileInstr_props prog.length (q / instrStride R)
      (List.getElem?_eq_some_iff.mp hget).1 ins (q % instrStride R) ds wks).1

theorem compileTrans_wit_indep {R : ℕ} (prog : List (RegInstr R)) (q : ℕ)
    (ds ws₁ ws₂ : TapeSym) (wks : WorkSym) :
    compileTrans prog q ds ws₁ wks = compileTrans prog q ds ws₂ wks ∧
    (compileTrans prog q ds ws₁ wks).moveWit = TapeMove.stay := by
  refine ⟨rfl, ?_⟩
  unfold compileTrans
  dsimp only
  cases hget : prog[q / instrStride R]? with
  | none => rfl
  | some ins =>
    exact (compileInstr_props prog.length (q / instrStride R)
      (List.getElem?_eq_some_iff.mp hget).1 ins (q % instrStride R) ds wks).2

/-- Single-step reduction of `runVM` executing `compileTrans prog`. -/
theorem runVM_compileStep {r T R : ℕ} (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M rem : ℕ) (cfg : VMConfig T)
    (hlt : cfg.state < prog.length * instrStride R) (hwh : cfg.witHead = 0)
    (dh' kh' : ℕ)
    (tr : TransEntry)
    (htr : tr = compileTrans prog cfg.state (readEndmarkedTape dataBits M cfg.dataHead)
      TapeSym.leftEnd
      (if hk : cfg.workHead < T + 1 then cfg.workTape ⟨cfg.workHead, hk⟩ else WorkSym.blank))
    (hdh : stepHead cfg.dataHead (M + 1) tr.moveData = some dh')
    (hkh : stepHead cfg.workHead T tr.moveWork = some kh') :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
      (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem + 1) cfg =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
      (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
      ⟨tr.nextState, dh', 0, kh',
        if hk : cfg.workHead < T + 1 then
          Function.update cfg.workTape ⟨cfg.workHead, hk⟩ tr.writeWork
        else cfg.workTape⟩ := by
  set v := prog.length * instrStride R
  set p := progFromList (r := r) (encodeProgList v (compileTrans prog))
  have hv : cfg.state ≠ v := by omega
  have hv1 : cfg.state ≠ v + 1 := by omega
  rw [runVM]
  simp only [hv, ↓reduceIte, hv1, hlt]
  set wks := if hk : cfg.workHead < T + 1 then cfg.workTape ⟨cfg.workHead, hk⟩ else WorkSym.blank
  set ds := readEndmarkedTape dataBits M cfg.dataHead
  set ws := readEndmarkedTape (fun _ => false) 0 cfg.witHead
  have hread := readTransEntry_encodeProg (r := r) v cfg.state hlt (compileTrans prog)
    (fun q' _ ds' ws' wks' => compileTrans_nextState_lt prog q' ds' ws' wks') hr ds ws wks
  have hind := (compileTrans_wit_indep prog cfg.state ds ws TapeSym.leftEnd wks).1
  rw [hread, hind, ← htr]
  have hwit : tr.moveWit = TapeMove.stay := by
    rw [htr]
    exact (compileTrans_wit_indep prog cfg.state ds TapeSym.leftEnd TapeSym.leftEnd wks).2
  have hwh' : stepHead cfg.witHead (0 + 1) tr.moveWit = some 0 := by
    simp [hwit, stepHead, hwh]
  dsimp only
  rw [hdh, hwh', hkh]

/-- Cell-level work tape layout: cell `0` is `blank`, cells `1 + row * R + c` (`row < cap`,
`c : Fin R`) hold `f row c`, and cells `≥ 1 + cap * R` are `blank`. -/
def WorkTapeCells {T : ℕ} (R cap : ℕ) (f : ℕ → Fin R → WorkSym)
    (wt : Fin (T + 1) → WorkSym) : Prop :=
  1 + cap * R ≤ T ∧
  wt ⟨0, by omega⟩ = WorkSym.blank ∧
  (∀ (row : ℕ) (c : Fin R) (hk : 1 + row * R + c.val < T + 1),
    row < cap → wt ⟨1 + row * R + c.val, hk⟩ = f row c) ∧
  (∀ k : Fin (T + 1), 1 + cap * R ≤ k.val → wt k = WorkSym.blank)

/-- Register-level work tape invariant: `WorkTapeCells` encoding unary `regs : Fin R → ℕ`. -/
def WorkTapeInv {T : ℕ} (R cap : ℕ) (regs : Fin R → ℕ)
    (wt : Fin (T + 1) → WorkSym) : Prop :=
  (∀ r : Fin R, regs r ≤ cap) ∧
  WorkTapeCells R cap (fun row r => if row < regs r then WorkSym.one else WorkSym.zero) wt

theorem workTapeCells_zero {T : ℕ} (R : ℕ) (hT : 1 ≤ T) :
    WorkTapeCells (T := T) R 0 (fun _ _ => WorkSym.zero) (fun _ => WorkSym.blank) := by
  refine ⟨by omega, rfl, fun row _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩

theorem workTapeInv_zero {T : ℕ} (R : ℕ) (hT : 1 ≤ T) :
    WorkTapeInv (T := T) R 0 (fun _ => 0) (fun _ => WorkSym.blank) :=
  ⟨fun _ => le_rfl, workTapeCells_zero R hT⟩

theorem workTapeCells_read {T R cap : ℕ} {f : ℕ → Fin R → WorkSym}
    {wt : Fin (T + 1) → WorkSym} (hwt : WorkTapeCells R cap f wt)
    {row : ℕ} (hrow : row < cap) (c : Fin R) :
    (if hk : 1 + row * R + c.val < T + 1 then wt ⟨1 + row * R + c.val, hk⟩ else WorkSym.blank) =
      f row c := by
  have hlt : 1 + row * R + c.val < T + 1 := by
    have h1 : (row + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrow
    have := hwt.1
    have := c.isLt
    nlinarith
  rw [dif_pos hlt]
  exact hwt.2.2.1 row c hlt hrow

theorem workTapeCells_read_end {T R cap : ℕ} {f : ℕ → Fin R → WorkSym}
    {wt : Fin (T + 1) → WorkSym} (hwt : WorkTapeCells R cap f wt) :
    (if hk : 1 + cap * R < T + 1 then wt ⟨1 + cap * R, hk⟩ else WorkSym.blank) =
      WorkSym.blank := by
  have hlt : 1 + cap * R < T + 1 := by have := hwt.1; omega
  rw [dif_pos hlt]
  exact hwt.2.2.2 ⟨1 + cap * R, hlt⟩ le_rfl

theorem workTapeCells_update {T R cap : ℕ} {f : ℕ → Fin R → WorkSym}
    {wt : Fin (T + 1) → WorkSym} (hwt : WorkTapeCells R cap f wt)
    {row : ℕ} (hrow : row < cap) (c : Fin R) (w : WorkSym)
    (hk : 1 + row * R + c.val < T + 1) :
    WorkTapeCells R cap
      (fun row' c' => if row' = row ∧ c' = c then w else f row' c')
      (Function.update wt ⟨1 + row * R + c.val, hk⟩ w) := by
  have h0ne : (⟨0, by have := hwt.1; omega⟩ : Fin (T + 1)) ≠ ⟨1 + row * R + c.val, hk⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  refine ⟨hwt.1, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne h0ne]
    exact hwt.2.1
  · intro row' c' hk' hrow'
    by_cases hrc : row' = row ∧ c' = c
    · rcases hrc with ⟨rfl, rfl⟩
      simp only [↓reduceIte, and_self]
      exact Function.update_self _ _ _
    · have hne : (⟨1 + row' * R + c'.val, hk'⟩ : Fin (T + 1)) ≠
          ⟨1 + row * R + c.val, hk⟩ := by
        intro h
        have hv : 1 + row' * R + c'.val = 1 + row * R + c.val := congrArg Fin.val h
        have hc' : c'.val < R := c'.isLt
        have hc : c.val < R := c.isLt
        have hR : 0 < R := by omega
        have hmul : R * row' + c'.val = R * row + c.val := by nlinarith
        have hdiv : (R * row' + c'.val) / R = (R * row + c.val) / R := by rw [hmul]
        rw [Nat.mul_add_div hR, Nat.mul_add_div hR, Nat.div_eq_of_lt hc',
          Nat.div_eq_of_lt hc, Nat.add_zero, Nat.add_zero] at hdiv
        have hc_eq : c' = c := Fin.ext (by subst hdiv; omega)
        exact hrc ⟨hdiv, hc_eq⟩
      dsimp only
      rw [if_neg hrc, Function.update_of_ne hne]
      exact hwt.2.2.1 row' c' hk' hrow'
  · intro k hk_ge
    have hne : k ≠ ⟨1 + row * R + c.val, hk⟩ := by
      intro h
      rw [h] at hk_ge
      have : (row + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrow
      have := c.isLt
      simp only at hk_ge
      nlinarith
    rw [Function.update_of_ne hne]
    exact hwt.2.2.2 k hk_ge

theorem workTapeCells_read_zero {T R cap : ℕ} {f : ℕ → Fin R → WorkSym}
    {wt : Fin (T + 1) → WorkSym} (hwt : WorkTapeCells R cap f wt) :
    (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) = WorkSym.blank := by
  have hlt : 0 < T + 1 := by omega
  rw [dif_pos hlt]
  exact hwt.2.1

theorem workTapeCells_read_pos {T R cap : ℕ} (hR : 1 ≤ R) {f : ℕ → Fin R → WorkSym}
    {wt : Fin (T + 1) → WorkSym} (hwt : WorkTapeCells R cap f wt)
    (hnb : ∀ row < cap, ∀ c : Fin R, f row c ≠ WorkSym.blank)
    {pos : ℕ} (h1 : 1 ≤ pos) (h2 : pos ≤ cap * R) :
    (if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank) ≠ WorkSym.blank := by
  have hpos : pos = 1 + ((pos - 1) / R) * R + (pos - 1) % R := by
    have := Nat.div_add_mod (pos - 1) R
    rw [Nat.mul_comm] at this
    omega
  have hrow : (pos - 1) / R < cap := by
    rw [Nat.div_lt_iff_lt_mul hR]
    omega
  have hc : (pos - 1) % R < R := Nat.mod_lt _ hR
  have hlt : pos < T + 1 := by have := hwt.1; omega
  rw [dif_pos hlt]
  have hpt : (⟨pos, hlt⟩ : Fin (T + 1)) =
      ⟨1 + ((pos - 1) / R) * R + (⟨(pos - 1) % R, hc⟩ : Fin R).val, by rw [← hpos]; exact hlt⟩ :=
    Fin.ext hpos
  rw [hpt, hwt.2.2.1 _ ⟨(pos - 1) % R, hc⟩ _ hrow]
  exact hnb _ hrow _

/-- Generic `returnLeft` loop: walks left from `workHead = pos ≤ cap * R` to `0` and jumps to
`targetState (instrStride R) prog.length tgt`. -/
theorem runVM_retLeft {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ)
    (pc subRet tgt cap : ℕ) (hpc : pc < prog.length) (hsub : subRet < instrStride R)
    (f : ℕ → Fin R → WorkSym)
    (hnb : ∀ row < cap, ∀ c : Fin R, f row c ≠ WorkSym.blank)
    (hret : ∀ ds wks, compileTrans prog (pc * instrStride R + subRet) ds TapeSym.leftEnd wks =
      if wks = WorkSym.blank then
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          targetState (instrStride R) prog.length tgt⟩
      else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, pc * instrStride R + subRet⟩)
    (dh : ℕ) (wt : Fin (T + 1) → WorkSym) (hwt : WorkTapeCells R cap f wt) :
    ∀ pos ≤ cap * R, ∀ rem ≥ pos + 1,
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
        (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
        ⟨pc * instrStride R + subRet, dh, 0, pos, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
        (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - (pos + 1))
        ⟨targetState (instrStride R) prog.length tgt, dh, 0, 0, wt⟩ := by
  have hS : 0 < instrStride R := by unfold instrStride; omega
  have hlt_q : pc * instrStride R + subRet < prog.length * instrStride R := by
    have : (pc + 1) * instrStride R ≤ prog.length * instrStride R :=
      Nat.mul_le_mul_right _ hpc
    nlinarith
  intro pos
  induction pos with
  | zero =>
    intro _ rem hrem
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hwks := workTapeCells_read_zero hwt
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + subRet, dh, 0, 0, wt⟩ hlt_q rfl dh 0
      ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
        targetState (instrStride R) prog.length tgt⟩
      (by rw [hret, hwks]; simp)
      (by simp [stepHead]) (by simp [stepHead])
    have hwt_eq : (if hk : (0 : ℕ) < T + 1 then
        Function.update wt ⟨0, hk⟩ WorkSym.blank else wt) = wt := by
      have h0 : (0 : ℕ) < T + 1 := by omega
      rw [dif_pos h0]
      exact Function.update_eq_self_iff.mpr hwt.2.1.symm
    rw [hwt_eq] at hstep
    simpa [Nat.add_sub_cancel] using hstep
  | succ pos ih =>
    intro hpos rem hrem
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hne := workTapeCells_read_pos hR hwt hnb (by omega) hpos
    set wks := if hk : pos + 1 < T + 1 then wt ⟨pos + 1, hk⟩ else WorkSym.blank
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + subRet, dh, 0, pos + 1, wt⟩ hlt_q rfl dh pos
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, pc * instrStride R + subRet⟩
      (by rw [hret, if_neg hne])
      (by simp [stepHead]) (by simp [stepHead])
    have hwt_eq : (if hk : pos + 1 < T + 1 then
        Function.update wt ⟨pos + 1, hk⟩ wks else wt) = wt := by
      have hlt : pos + 1 < T + 1 := by have := hwt.1; omega
      rw [dif_pos hlt]
      exact Function.update_eq_self_iff.mpr (by simp [wks, hlt])
    rw [hwt_eq] at hstep
    rw [hstep, ih (by omega) rem' (by omega),
      show rem' + 1 - (pos + 1 + 1) = rem' - (pos + 1) by omega]

private lemma compileTrans_at {R : ℕ} (prog : List (RegInstr R)) (pc sub : ℕ)
    (ins : RegInstr R) (hins : prog[pc]? = some ins) (hsub : sub < instrStride R)
    (ds ws : TapeSym) (wks : WorkSym) :
    compileTrans prog (pc * instrStride R + sub) ds ws wks =
      compileInstr prog.length pc ins sub ds wks := by
  have hS : 0 < instrStride R := by unfold instrStride; omega
  have hpc : (pc * instrStride R + sub) / instrStride R = pc := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt hsub,
      Nat.zero_add]
  have hmod : (pc * instrStride R + sub) % instrStride R = sub := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub]
  unfold compileTrans
  dsimp only
  rw [hpc, hmod, hins]

private lemma compileTrans_lt {R : ℕ} (prog : List (RegInstr R)) (pc sub : ℕ)
    (hpc : pc < prog.length) (hsub : sub < instrStride R) :
    pc * instrStride R + sub < prog.length * instrStride R := by
  have : (pc + 1) * instrStride R ≤ prog.length * instrStride R :=
    Nat.mul_le_mul_right _ hpc
  nlinarith

/-- Partial work-tape allocation predicate used during `allocRow`. -/
def WorkTapeAlloc {T : ℕ} (R cap c : ℕ) (f : ℕ → Fin R → WorkSym)
    (wt : Fin (T + 1) → WorkSym) : Prop :=
  1 + (cap + 1) * R ≤ T ∧
  wt ⟨0, by omega⟩ = WorkSym.blank ∧
  (∀ (row : ℕ) (j : Fin R) (hk : 1 + row * R + j.val < T + 1),
    row < cap → wt ⟨1 + row * R + j.val, hk⟩ = f row j) ∧
  (∀ (j : Fin R) (hk : 1 + cap * R + j.val < T + 1),
    j.val < c → wt ⟨1 + cap * R + j.val, hk⟩ = WorkSym.zero) ∧
  (∀ k : Fin (T + 1), 1 + cap * R + c ≤ k.val → wt k = WorkSym.blank)

theorem workTapeAlloc_of_cells {T R cap : ℕ} {f : ℕ → Fin R → WorkSym}
    {wt : Fin (T + 1) → WorkSym} (hwt : WorkTapeCells R cap f wt)
    (hcap : 1 + (cap + 1) * R ≤ T) :
    WorkTapeAlloc R cap 0 f wt := by
  refine ⟨hcap, hwt.2.1, hwt.2.2.1, fun _ _ h => absurd h (Nat.not_lt_zero _), ?_⟩
  simpa using hwt.2.2.2

theorem workTapeAlloc_to_cells {T R cap : ℕ} {f : ℕ → Fin R → WorkSym}
    {wt : Fin (T + 1) → WorkSym} (hwt : WorkTapeAlloc R cap R f wt) :
    WorkTapeCells R (cap + 1) (fun row j => if row < cap then f row j else WorkSym.zero) wt := by
  refine ⟨hwt.1, hwt.2.1, ?_, ?_⟩
  · intro row j hk hrow
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hrow) with h | rfl
    · dsimp only
      rw [if_pos h]
      exact hwt.2.2.1 row j hk h
    · dsimp only
      rw [if_neg (lt_irrefl _)]
      exact hwt.2.2.2.1 j hk j.isLt
  · intro k hk
    exact hwt.2.2.2.2 k (by simpa [Nat.add_mul, Nat.add_assoc] using hk)

theorem workTapeAlloc_step {T R cap c : ℕ} {f : ℕ → Fin R → WorkSym}
    {wt : Fin (T + 1) → WorkSym} (hwt : WorkTapeAlloc R cap c f wt)
    (_hc : c < R) (hk : 1 + cap * R + c < T + 1) :
    WorkTapeAlloc R cap (c + 1) f (Function.update wt ⟨1 + cap * R + c, hk⟩ WorkSym.zero) := by
  have h0ne : (⟨0, by have := hwt.1; omega⟩ : Fin (T + 1)) ≠ ⟨1 + cap * R + c, hk⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  refine ⟨hwt.1, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne h0ne]
    exact hwt.2.1
  · intro row j hk' hrow
    have hne : (⟨1 + row * R + j.val, hk'⟩ : Fin (T + 1)) ≠ ⟨1 + cap * R + c, hk⟩ := by
      intro h
      have hv : 1 + row * R + j.val = 1 + cap * R + c := congrArg Fin.val h
      have : (row + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrow
      have := j.isLt
      nlinarith
    rw [Function.update_of_ne hne]
    exact hwt.2.2.1 row j hk' hrow
  · intro j hk' hj
    by_cases hjc : j.val = c
    · have hpt : (⟨1 + cap * R + j.val, hk'⟩ : Fin (T + 1)) = ⟨1 + cap * R + c, hk⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hpt, Function.update_self]
    · have hne : (⟨1 + cap * R + j.val, hk'⟩ : Fin (T + 1)) ≠ ⟨1 + cap * R + c, hk⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [Function.update_of_ne hne]
      exact hwt.2.2.2.1 j hk' (by omega)
  · intro k hk'
    have hne : k ≠ ⟨1 + cap * R + c, hk⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [Function.update_of_ne hne]
    exact hwt.2.2.2.2 k (by omega)

private lemma runVM_allocRow_fill {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.allocRow next))
    (f : ℕ → Fin R → WorkSym)
    (hnb : ∀ row < cap, ∀ c : Fin R, f row c ≠ WorkSym.blank)
    (dh : ℕ) :
    ∀ k c : ℕ, c + k = R → 1 ≤ c → c < R →
      ∀ wt : Fin (T + 1) → WorkSym, WorkTapeAlloc R cap c f wt →
      ∃ d ≤ k + (cap + 1) * R + 2, 1 ≤ d ∧
        ∃ wt' : Fin (T + 1) → WorkSym, WorkTapeCells R (cap + 1)
          (fun row j => if row < cap then f row j else WorkSym.zero) wt' ∧
        ∀ rem ≥ d,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R + (1 + c), dh, 0, 1 + cap * R + c, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
            ⟨targetState (instrStride R) prog.length next, dh, 0, 0, wt'⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hret : ∀ ds wks,
      compileTrans prog (pc * instrStride R + (R + 1)) ds TapeSym.leftEnd wks =
        if wks = WorkSym.blank then
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            targetState (instrStride R) prog.length next⟩
        else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (R + 1)⟩ := by
    intro ds wks
    rw [compileTrans_at prog pc (R + 1) _ hpc (by unfold instrStride; omega)]
    have hR0 : R ≠ 0 := by omega
    simp [compileInstr, compileAllocRow, ciRetLeft, hR0]
  intro k
  induction k with
  | zero =>
    intro c hck _ hcR _ _
    omega
  | succ k ih =>
    intro c hck hc1 hcR wt hwt
    have hcR : c < R := by omega
    have hlt_q : pc * instrStride R + (1 + c) < prog.length * instrStride R :=
      compileTrans_lt prog pc (1 + c) hpc_lt (by unfold instrStride; omega)
    have hpos_lt : 1 + cap * R + c < T + 1 := by
      have := hwt.1
      have : cap * R + c < (cap + 1) * R := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hwt' := workTapeAlloc_step hwt hcR hpos_lt
    set wt1 := Function.update wt ⟨1 + cap * R + c, hpos_lt⟩ WorkSym.zero
    have htrans := compileTrans_at prog pc (1 + c) _ hpc (by unfold instrStride; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
      (if hk : 1 + cap * R + c < T + 1 then wt ⟨1 + cap * R + c, hk⟩ else WorkSym.blank)
    by_cases hk0 : k = 0
    · subst hk0
      have hc_last : ¬ c + 1 < R := by omega
      have hc0 : c ≠ 0 := by omega
      have hsub_lt : 1 + c < R + 1 := by omega
      have htr_eq : compileTrans prog (pc * instrStride R + (1 + c))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
          (if hk : 1 + cap * R + c < T + 1 then wt ⟨1 + cap * R + c, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * instrStride R + (R + 1)⟩ := by
        rw [htrans]
        simp [compileInstr, compileAllocRow, ciStepLeft, hc0, hsub_lt, hc_last]
      have hcells : WorkTapeCells R (cap + 1)
          (fun row j => if row < cap then f row j else WorkSym.zero) wt1 := by
        have hwa : WorkTapeAlloc R cap R f wt1 := by
          rwa [show c + 1 = R by omega] at hwt'
        exact workTapeAlloc_to_cells hwa
      have hnb' : ∀ row < cap + 1, ∀ j : Fin R,
          (if row < cap then f row j else WorkSym.zero) ≠ WorkSym.blank := by
        intro row hrow j
        split_ifs with hr
        · exact hnb row hr j
        · decide
      have hpos_le : 1 + cap * R + c - 1 ≤ (cap + 1) * R := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      refine ⟨1 + ((1 + cap * R + c - 1) + 1), ?_, by omega, wt1, hcells, fun rem hrem => ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]; omega
      · obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
        have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
          ⟨pc * instrStride R + (1 + c), dh, 0, 1 + cap * R + c, wt⟩ hlt_q rfl dh
          (1 + cap * R + c - 1) _ htr_eq.symm (by simp [stepHead])
          (by simp [stepHead])
        have hwt_upd : (if hk : 1 + cap * R + c < T + 1 then
            Function.update wt ⟨1 + cap * R + c, hk⟩ WorkSym.zero else wt) = wt1 := by
          rw [dif_pos hpos_lt]
        rw [hwt_upd] at hstep
        rw [hstep]
        have hrl := runVM_retLeft hR prog hr dataBits M pc (R + 1) next (cap + 1) hpc_lt
          (by unfold instrStride; omega) _ hnb' hret dh wt1 hcells (1 + cap * R + c - 1)
          hpos_le rem' (by omega)
        rw [hrl, show rem' + 1 - (1 + (1 + cap * R + c - 1 + 1)) =
          rem' - (1 + cap * R + c - 1 + 1) by omega]
    · have hc_more : c + 1 < R := by omega
      obtain ⟨d, hd1, hd2, wt', hcells', hrun⟩ :=
        ih (c + 1) (by omega) (by omega) (by omega) wt1 hwt'
      refine ⟨1 + d, by omega, by omega, wt', hcells', fun rem hrem => ?_⟩
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (1 + c), dh, 0, 1 + cap * R + c, wt⟩ hlt_q rfl dh
        (1 + cap * R + (c + 1))
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * instrStride R + (1 + (c + 1))⟩
        (by
          symm
          rw [htrans]
          have hc0 : c ≠ 0 := by omega
          simp [compileInstr, compileAllocRow, ciStepRight, hc0, show 1 + c < R + 1 by omega,
            hc_more, show pc * instrStride R + (1 + c + 1) =
              pc * instrStride R + (1 + (c + 1)) by omega])
        (by simp [stepHead])
        (by simp [stepHead]; have h1 := hwt.1; rw [Nat.add_mul, Nat.one_mul] at h1; omega)
      have hwt_upd : (if hk : 1 + cap * R + c < T + 1 then
          Function.update wt ⟨1 + cap * R + c, hk⟩ WorkSym.zero else wt) = wt1 := by
        rw [dif_pos hpos_lt]
      rw [hwt_upd] at hstep
      rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]

private lemma runVM_allocRow_scan {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.allocRow next))
    (f : ℕ → Fin R → WorkSym)
    (hnb : ∀ row < cap, ∀ c : Fin R, f row c ≠ WorkSym.blank)
    (dh : ℕ) (wt : Fin (T + 1) → WorkSym)
    (hwt : WorkTapeCells R cap f wt) (hcap : 1 + (cap + 1) * R ≤ T) :
    ∀ k pos : ℕ, 1 ≤ pos → pos + k = 1 + cap * R →
      ∃ d ≤ k + (cap + 1) * R + R + 2, 1 ≤ d ∧
        ∃ wt' : Fin (T + 1) → WorkSym, WorkTapeCells R (cap + 1)
          (fun row j => if row < cap then f row j else WorkSym.zero) wt' ∧
        ∀ rem ≥ d,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R + 1, dh, 0, pos, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
            ⟨targetState (instrStride R) prog.length next, dh, 0, 0, wt'⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hlt_q : pc * instrStride R + 1 < prog.length * instrStride R :=
    compileTrans_lt prog pc 1 hpc_lt (by unfold instrStride; omega)
  have hret : ∀ ds wks,
      compileTrans prog (pc * instrStride R + (R + 1)) ds TapeSym.leftEnd wks =
        if wks = WorkSym.blank then
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            targetState (instrStride R) prog.length next⟩
        else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (R + 1)⟩ := by
    intro ds wks
    rw [compileTrans_at prog pc (R + 1) _ hpc (by unfold instrStride; omega)]
    have hR0 : R ≠ 0 := by omega
    simp [compileInstr, compileAllocRow, ciRetLeft, hR0]
  intro k
  induction k with
  | zero =>
    intro pos hpos1 hpk
    have hpos : pos = 1 + cap * R := by omega
    subst hpos
    have hwks := workTapeCells_read_end hwt
    have hwa0 := workTapeAlloc_of_cells hwt hcap
    have hlt_end : 1 + cap * R < T + 1 := by
      have : cap * R < (cap + 1) * R := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hwa1 := workTapeAlloc_step hwa0 (by omega : 0 < R) hlt_end
    set wt1 := Function.update wt ⟨1 + cap * R, hlt_end⟩ WorkSym.zero
    have htrans := compileTrans_at prog pc 1 _ hpc (by unfold instrStride; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
      (if hk : 1 + cap * R < T + 1 then wt ⟨1 + cap * R, hk⟩ else WorkSym.blank)
    by_cases hR1 : 1 < R
    · obtain ⟨d, hd1, hd2, wt', hcells', hrun⟩ :=
        runVM_allocRow_fill hR prog hr dataBits M pc next cap hpc f hnb dh (R - 1) 1
          (by omega) le_rfl (by omega) wt1 hwa1
      refine ⟨1 + d, by omega, by omega, wt', hcells', fun rem hrem => ?_⟩
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + 1, dh, 0, 1 + cap * R, wt⟩ hlt_q rfl dh
        (1 + cap * R + 1)
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * instrStride R + 2⟩
        (by
          symm
          rw [htrans, hwks]
          simp [compileInstr, compileAllocRow, ciStepRight, hR1])
        (by simp [stepHead]) (by simp [stepHead]; rw [Nat.add_mul, Nat.one_mul] at hcap; omega)
      have hwt_upd : (if hk : 1 + cap * R < T + 1 then
          Function.update wt ⟨1 + cap * R, hk⟩ WorkSym.zero else wt) = wt1 := by
        rw [dif_pos hlt_end]
      rw [hwt_upd] at hstep
      rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]
    · have hReq1 : R = 1 := by omega
      have hcells : WorkTapeCells R (cap + 1)
          (fun row j => if row < cap then f row j else WorkSym.zero) wt1 := by
        subst hReq1
        exact workTapeAlloc_to_cells hwa1
      have hnb' : ∀ row < cap + 1, ∀ j : Fin R,
          (if row < cap then f row j else WorkSym.zero) ≠ WorkSym.blank := by
        intro row hrow j
        split_ifs with hrc
        · exact hnb row hrc j
        · decide
      refine ⟨1 + (cap * R + 1), by rw [Nat.add_mul, Nat.one_mul]; omega, by omega, wt1, hcells,
          fun rem hrem => ?_⟩
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + 1, dh, 0, 1 + cap * R, wt⟩ hlt_q rfl dh (cap * R)
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (R + 1)⟩
        (by
          symm
          rw [htrans, hwks]
          simp [compileInstr, compileAllocRow, ciStepLeft, hR1])
        (by simp [stepHead]) (by simp [stepHead])
      have hwt_upd : (if hk : 1 + cap * R < T + 1 then
          Function.update wt ⟨1 + cap * R, hk⟩ WorkSym.zero else wt) = wt1 := by
        rw [dif_pos hlt_end]
      rw [hwt_upd] at hstep
      rw [hstep]
      have hrl := runVM_retLeft hR prog hr dataBits M pc (R + 1) next (cap + 1) hpc_lt
        (by unfold instrStride; omega) _ hnb' hret dh wt1 hcells (cap * R)
        (by rw [Nat.add_mul, Nat.one_mul]; omega) rem' (by omega)
      rw [hrl, show rem' + 1 - (1 + (cap * R + 1)) = rem' - (cap * R + 1) by omega]
  | succ k ih =>
    intro pos hpos1 hpk
    have hpos_le : pos ≤ cap * R := by omega
    have hne := workTapeCells_read_pos hR hwt hnb hpos1 hpos_le
    set wks := if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank
    have htrans := compileTrans_at prog pc 1 _ hpc (by unfold instrStride; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
    obtain ⟨d, hd1, hd2, wt', hcells', hrun⟩ :=
      ih (pos + 1) (by omega) (by omega)
    refine ⟨1 + d, by omega, by omega, wt', hcells', fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + 1, dh, 0, pos, wt⟩ hlt_q rfl dh (pos + 1)
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * instrStride R + 1⟩ (by
        symm
        rw [htrans]
        have hbn : (wks = WorkSym.blank) = False := eq_false hne
        simp [compileInstr, compileAllocRow, ciStepRight, hbn])
      (by simp [stepHead]) (by simp [stepHead]; have := hwt.1; omega)
    have hwt_upd : (if hk : pos < T + 1 then Function.update wt ⟨pos, hk⟩ wks else wt) = wt := by
      have hlt : pos < T + 1 := by have := hwt.1; omega
      rw [dif_pos hlt]
      exact Function.update_eq_self_iff.mpr (by simp [wks, hlt])
    rw [hwt_upd] at hstep
    rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]

theorem runVM_allocRow {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.allocRow next))
    (regs : Fin R → ℕ) (dh : ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WorkTapeInv R cap regs wt) (hcap : 1 + (cap + 1) * R ≤ T) :
    ∃ d ≤ 2 * (cap + 1) * R + 5, 1 ≤ d ∧
      ∃ wt' : Fin (T + 1) → WorkSym, WorkTapeInv R (cap + 1) regs wt' ∧
      ∀ rem ≥ d,
        runVM (r := r) (T := T)
          (progFromList (r := r)
            (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
          (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
          ⟨pc * instrStride R, dh, 0, 0, wt⟩ =
        runVM (r := r) (T := T)
          (progFromList (r := r)
            (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
          (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
          ⟨targetState (instrStride R) prog.length next, dh, 0, 0, wt'⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hlt_q : pc * instrStride R < prog.length * instrStride R := by
    simpa using compileTrans_lt prog pc 0 hpc_lt (by unfold instrStride; omega)
  have hnb : ∀ row < cap, ∀ c : Fin R,
      (if row < regs c then WorkSym.one else WorkSym.zero) ≠ WorkSym.blank := by
    intro row _ c; split_ifs <;> decide
  obtain ⟨d, hd1, hd2, wt', hcells', hrun⟩ :=
    runVM_allocRow_scan hR prog hr dataBits M pc next cap hpc
      (fun row r => if row < regs r then WorkSym.one else WorkSym.zero)
      hnb dh wt hinv.2 hcap (cap * R) 1 (le_refl 1) (by omega)
  have hinv' : WorkTapeInv R (cap + 1) regs wt' := by
    refine ⟨fun r => Nat.le_succ_of_le (hinv.1 r), ?_⟩
    have hfeq : (fun row j => if row < cap then
        (if row < regs j then WorkSym.one else WorkSym.zero) else WorkSym.zero) =
        (fun row j => if row < regs j then WorkSym.one else WorkSym.zero) := by
      funext row j
      split_ifs with h1 h2
      · rfl
      · rfl
      · exfalso; have := hinv.1 j; omega
      · rfl
    rwa [hfeq] at hcells'
  refine ⟨1 + d, by nlinarith, by omega, wt', hinv',
    fun rem hrem => ?_⟩
  obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
  have hwks := workTapeCells_read_zero hinv.2
  have htrans := compileTrans_at prog pc 0 _ hpc (by unfold instrStride; omega)
    (readEndmarkedTape dataBits M dh) TapeSym.leftEnd WorkSym.blank
  have htr_eq : compileTrans prog (pc * instrStride R) (readEndmarkedTape dataBits M dh)
      TapeSym.leftEnd (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
      ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * instrStride R + 1⟩ := by
    rw [hwks]
    have htr0 := htrans
    rw [show pc * instrStride R + 0 = pc * instrStride R by omega] at htr0
    rw [htr0]
    simp [compileInstr, compileAllocRow, ciStepRight]
  have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
    ⟨pc * instrStride R, dh, 0, 0, wt⟩ hlt_q rfl dh 1
    ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * instrStride R + 1⟩
    htr_eq.symm (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
  have hwt_upd : (if hk : (0 : ℕ) < T + 1 then
      Function.update wt ⟨0, hk⟩ WorkSym.blank else wt) = wt := by
    have h0 : (0 : ℕ) < T + 1 := by omega
    rw [dif_pos h0]
    exact Function.update_eq_self_iff.mpr hinv.2.2.1.symm
  rw [hwt_upd] at hstep
  rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]

theorem runVM_accept {r T R : ℕ} (prog : List (RegInstr R))
    (dataBits : ℕ → Bool) (M rem dh wh : ℕ) (wt : Fin (T + 1) → WorkSym) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
      (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
      ⟨prog.length * instrStride R, dh, wh, 0, wt⟩ = true := by
  unfold runVM
  simp

theorem runVM_reject {r T R : ℕ} (prog : List (RegInstr R))
    (dataBits : ℕ → Bool) (M rem dh wh kh : ℕ) (wt : Fin (T + 1) → WorkSym) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
      (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
      ⟨prog.length * instrStride R + 1, dh, wh, kh, wt⟩ = false := by
  unfold runVM
  simp

theorem runVM_outOfRange {r T R : ℕ} (prog : List (RegInstr R))
    (dataBits : ℕ → Bool) (M pc rem dh kh : ℕ) (hpc : prog.length ≤ pc)
    (wt : Fin (T + 1) → WorkSym) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
      (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
      ⟨targetState (instrStride R) prog.length pc, dh, 0, kh, wt⟩ = false := by
  have htg : targetState (instrStride R) prog.length pc = prog.length * instrStride R + 1 := by
    unfold targetState; rw [if_neg (not_lt.mpr hpc)]
  rw [htg]
  exact runVM_reject prog dataBits M rem dh 0 kh wt

private lemma runVM_dataReset_loop {r T R : ℕ} (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc next : ℕ)
    (hpc : prog[pc]? = some (RegInstr.dataReset next))
    (wt : Fin (T + 1) → WorkSym) (hwt0 : wt ⟨0, Nat.zero_lt_succ T⟩ = WorkSym.blank) :
    ∀ dh ≤ M + 1, ∀ rem ≥ dh + 1,
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
        (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
        ⟨pc * instrStride R, dh, 0, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
        (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - (dh + 1))
        ⟨targetState (instrStride R) prog.length next, 1, 0, 0, wt⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hlt_q : pc * instrStride R < prog.length * instrStride R := by
    simpa using compileTrans_lt prog pc 0 hpc_lt (by unfold instrStride; omega)
  have htrans := compileTrans_at prog pc 0 _ hpc (by unfold instrStride; omega)
  intro dh
  induction dh with
  | zero =>
    intro _ rem hrem
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have htr : compileTrans prog (pc * instrStride R) (readEndmarkedTape dataBits M 0)
        TapeSym.leftEnd (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
        ⟨WorkSym.blank, TapeMove.right, TapeMove.stay, TapeMove.stay,
          targetState (instrStride R) prog.length next⟩ := by
      have hds : readEndmarkedTape dataBits M 0 = TapeSym.leftEnd := by simp [readEndmarkedTape]
      have hwks : (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) = WorkSym.blank := by
        rw [dif_pos (Nat.zero_lt_succ T), hwt0]
      rw [hds, hwks]
      have ht := htrans TapeSym.leftEnd TapeSym.leftEnd WorkSym.blank
      rw [Nat.add_zero] at ht
      rw [ht]
      simp [compileInstr]
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R, 0, 0, 0, wt⟩ hlt_q rfl 1 0 _ htr.symm
      (by simp [stepHead]) (by simp [stepHead])
    have hwt_eq : (if hk : 0 < T + 1 then
        Function.update wt ⟨0, hk⟩ WorkSym.blank else wt) = wt := by
      rw [dif_pos (Nat.zero_lt_succ T)]
      exact Function.update_eq_self_iff.mpr hwt0.symm
    rw [hwt_eq] at hstep
    simpa using hstep
  | succ dh ih =>
    intro hdh rem hrem
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    set ds := readEndmarkedTape dataBits M (dh + 1)
    have hds_ne : ds ≠ TapeSym.leftEnd := by
      simp only [ds, readEndmarkedTape, show dh + 1 ≠ 0 by omega, ↓reduceIte]
      split_ifs <;> decide
    have hds_cases : ds = TapeSym.bit0 ∨ ds = TapeSym.bit1 ∨ ds = TapeSym.rightEnd := by
      rcases hds_val : ds with _ | _ | _ | _
      · exact absurd hds_val hds_ne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have htr : compileTrans prog (pc * instrStride R) ds TapeSym.leftEnd
        (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
        ⟨WorkSym.blank, TapeMove.left, TapeMove.stay, TapeMove.stay, pc * instrStride R⟩ := by
      have hwks : (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) = WorkSym.blank := by
        rw [dif_pos (Nat.zero_lt_succ T), hwt0]
      rw [hwks]
      have ht := htrans ds TapeSym.leftEnd WorkSym.blank
      rw [Nat.add_zero] at ht
      rw [ht]
      rcases hds_cases with h | h | h <;> simp [compileInstr, h]
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R, dh + 1, 0, 0, wt⟩ hlt_q rfl dh 0 _ htr.symm
      (by simp [stepHead]) (by simp [stepHead])
    have hwt_eq : (if hk : 0 < T + 1 then
        Function.update wt ⟨0, hk⟩ WorkSym.blank else wt) = wt := by
      rw [dif_pos (Nat.zero_lt_succ T)]
      exact Function.update_eq_self_iff.mpr hwt0.symm
    rw [hwt_eq] at hstep
    rw [hstep, ih (by omega) rem' (by omega),
      show rem' + 1 - (dh + 1 + 1) = rem' - (dh + 1) by omega]

theorem runVM_dataReset {r T R : ℕ} (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.dataReset next))
    (regs : Fin R → ℕ) (dh : ℕ) (hdh : dh ≤ M + 1) (wt : Fin (T + 1) → WorkSym)
    (hinv : WorkTapeInv R cap regs wt) :
    ∃ d ≤ M + 2, 1 ≤ d ∧ ∀ rem ≥ d,
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
        (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
        ⟨pc * instrStride R, dh, 0, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
        (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
        ⟨targetState (instrStride R) prog.length next, 1, 0, 0, wt⟩ :=
  ⟨dh + 1, by omega, by omega,
    runVM_dataReset_loop prog hr dataBits M pc next hpc wt hinv.2.2.1 dh hdh⟩

theorem runVM_dataStep {r T R : ℕ} (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc onZero onOne onOOB cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.dataStep onZero onOne onOOB))
    (regs : Fin R → ℕ) (dh : ℕ) (hdh : dh ≤ M + 1) (wt : Fin (T + 1) → WorkSym)
    (hinv : WorkTapeInv R cap regs wt) (rem : ℕ) (hrem : 1 ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
      (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
      ⟨pc * instrStride R, dh, 0, 0, wt⟩ =
    (if dh = 0 then false
     else if dh ≤ M then
       runVM (r := r) (T := T)
         (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
         (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - 1)
         ⟨targetState (instrStride R) prog.length (if dataBits (dh - 1) then onOne else onZero),
           dh + 1, 0, 0, wt⟩
     else
       runVM (r := r) (T := T)
         (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
         (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - 1)
         ⟨targetState (instrStride R) prog.length onOOB, dh, 0, 0, wt⟩) := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hlt_q : pc * instrStride R < prog.length * instrStride R := by
    simpa using compileTrans_lt prog pc 0 hpc_lt (by unfold instrStride; omega)
  have htrans := compileTrans_at prog pc 0 _ hpc (by unfold instrStride; omega)
  have hwt0 : (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) = WorkSym.blank :=
    workTapeCells_read_zero hinv.2
  have hwt_eq : (if hk : 0 < T + 1 then
      Function.update wt ⟨0, hk⟩ WorkSym.blank else wt) = wt := by
    rw [dif_pos (Nat.zero_lt_succ T)]
    exact Function.update_eq_self_iff.mpr hinv.2.2.1.symm
  obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
  by_cases h0 : dh = 0
  · subst h0
    rw [if_pos rfl]
    have htr : compileTrans prog (pc * instrStride R) (readEndmarkedTape dataBits M 0)
        TapeSym.leftEnd (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
        ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          prog.length * instrStride R + 1⟩ := by
      rw [hwt0]
      have ht := htrans TapeSym.leftEnd TapeSym.leftEnd WorkSym.blank
      rw [Nat.add_zero] at ht
      simp [readEndmarkedTape, ht, compileInstr]
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R, 0, 0, 0, wt⟩ hlt_q rfl 0 0 _ htr.symm
      (by simp [stepHead]) (by simp [stepHead])
    rw [hwt_eq] at hstep
    rw [hstep, runVM_reject]
  · rw [if_neg h0]
    by_cases hM : dh ≤ M
    · rw [if_pos hM]
      have hds : readEndmarkedTape dataBits M dh =
          if dataBits (dh - 1) then TapeSym.bit1 else TapeSym.bit0 := by
        simp [readEndmarkedTape, h0, hM]
      have htr : compileTrans prog (pc * instrStride R) (readEndmarkedTape dataBits M dh)
          TapeSym.leftEnd (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.blank, TapeMove.right, TapeMove.stay, TapeMove.stay,
            targetState (instrStride R) prog.length
              (if dataBits (dh - 1) then onOne else onZero)⟩ := by
        rw [hwt0, hds]
        have ht := htrans (if dataBits (dh - 1) then TapeSym.bit1 else TapeSym.bit0)
          TapeSym.leftEnd WorkSym.blank
        rw [Nat.add_zero] at ht
        rw [ht]
        cases dataBits (dh - 1) <;> simp [compileInstr]
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R, dh, 0, 0, wt⟩ hlt_q rfl (dh + 1) 0 _ htr.symm
        (by simp [stepHead]; omega) (by simp [stepHead])
      rw [hwt_eq] at hstep
      simpa using hstep
    · rw [if_neg hM]
      have hds : readEndmarkedTape dataBits M dh = TapeSym.rightEnd := by
        simp [readEndmarkedTape, h0, hM]
      have htr : compileTrans prog (pc * instrStride R) (readEndmarkedTape dataBits M dh)
          TapeSym.leftEnd (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            targetState (instrStride R) prog.length onOOB⟩ := by
        rw [hwt0, hds]
        have ht := htrans TapeSym.rightEnd TapeSym.leftEnd WorkSym.blank
        rw [Nat.add_zero] at ht
        rw [ht]
        simp [compileInstr]
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R, dh, 0, 0, wt⟩ hlt_q rfl dh 0 _ htr.symm
        (by simp [stepHead]) (by simp [stepHead])
      rw [hwt_eq] at hstep
      simpa using hstep

private lemma workTapeCells_clear_step {T R cap : ℕ} (hR : 1 ≤ R)
    (regs : Fin R → ℕ) (r : Fin R) {pos : ℕ} (h1 : 1 ≤ pos) (hlt : pos < 1 + cap * R)
    {wt : Fin (T + 1) → WorkSym}
    (hwt : WorkTapeCells R cap (fun row j =>
      if j = r ∧ 1 + row * R + j.val < pos then WorkSym.zero
      else if row < regs j then WorkSym.one else WorkSym.zero) wt) :
    let c : Fin R := ⟨(pos - 1) % R, Nat.mod_lt _ hR⟩
    let wks := if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank
    let w' := if c.val = r.val then WorkSym.zero else wks
    have hpt : pos < T + 1 := by have := hwt.1; omega
    WorkTapeCells R cap (fun row' j =>
      if j = r ∧ 1 + row' * R + j.val < pos + 1 then WorkSym.zero
      else if row' < regs j then WorkSym.one else WorkSym.zero)
      (Function.update wt ⟨pos, hpt⟩ w') := by
  intro c wks w' hpt
  let row := (pos - 1) / R
  have hrow_lt : row < cap := by
    rw [Nat.div_lt_iff_lt_mul hR]; omega
  have hpos_eq : pos = 1 + row * R + c.val := by
    have := Nat.div_add_mod (pos - 1) R
    rw [Nat.mul_comm] at this
    dsimp only [row, c]
    omega
  have hlt_cell : 1 + row * R + c.val < T + 1 := by rw [← hpos_eq]; exact hpt
  have hupd := workTapeCells_update hwt hrow_lt c w' hlt_cell
  have hpt_eq : (⟨1 + row * R + c.val, hlt_cell⟩ : Fin (T + 1)) = ⟨pos, hpt⟩ :=
    Fin.ext hpos_eq.symm
  rw [hpt_eq] at hupd
  have hwks_eq : wks = (if row < regs c then WorkSym.one else WorkSym.zero) := by
    have hr := workTapeCells_read hwt hrow_lt c
    simp only [wks, ← hpos_eq, lt_irrefl, and_false, ↓reduceIte] at hr ⊢
    exact hr
  have hf_eq : (fun row' c' => if row' = row ∧ c' = c then w' else
      if c' = r ∧ 1 + row' * R + c'.val < pos then WorkSym.zero
      else if row' < regs c' then WorkSym.one else WorkSym.zero) =
      (fun row' j => if j = r ∧ 1 + row' * R + j.val < pos + 1 then WorkSym.zero
      else if row' < regs j then WorkSym.one else WorkSym.zero) := by
    funext row' j
    by_cases hrc : row' = row ∧ j = c
    · rcases hrc with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩]
      simp only [show 1 + row * R + c.val < pos + 1 by rw [← hpos_eq]; omega, and_true]
      by_cases hcv : c.val = r.val
      · have hjr : c = r := Fin.ext hcv
        dsimp only [w']; rw [if_pos hcv, if_pos hjr]
      · have hjr : c ≠ r := fun h => hcv (congrArg Fin.val h)
        dsimp only [w']; rw [if_neg hcv, if_neg hjr, hwks_eq]
    · rw [if_neg hrc]
      have hne_pos : 1 + row' * R + j.val ≠ pos := by
        intro heq
        have hmul : R * row' + j.val = R * row + c.val := by nlinarith
        have hdiv : (R * row' + j.val) / R = (R * row + c.val) / R := by rw [hmul]
        rw [Nat.mul_add_div hR, Nat.mul_add_div hR, Nat.div_eq_of_lt j.isLt,
          Nat.div_eq_of_lt c.isLt, Nat.add_zero, Nat.add_zero] at hdiv
        exact hrc ⟨hdiv, Fin.ext (by subst hdiv; omega)⟩
      have hlt_iff : (1 + row' * R + j.val < pos) ↔ (1 + row' * R + j.val < pos + 1) := by
        omega
      simp only [hlt_iff]
  rwa [hf_eq] at hupd

private lemma runVM_clear_scan {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (reg : Fin R) (next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.clear reg next))
    (regs : Fin R → ℕ) (hreg : ∀ j : Fin R, regs j ≤ cap) (dh : ℕ) :
    ∀ k pos : ℕ, 1 ≤ pos → pos + k = 1 + cap * R →
      ∀ wt : Fin (T + 1) → WorkSym,
      WorkTapeCells R cap (fun row j =>
        if j = reg ∧ 1 + row * R + j.val < pos then WorkSym.zero
        else if row < regs j then WorkSym.one else WorkSym.zero) wt →
      ∃ d ≤ k + cap * R + 2, 1 ≤ d ∧
        ∃ wt' : Fin (T + 1) → WorkSym,
          WorkTapeInv R cap (Function.update regs reg 0) wt' ∧
        ∀ rem ≥ d,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
            ⟨targetState (instrStride R) prog.length next, dh, 0, 0, wt'⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hret : ∀ ds wks,
      compileTrans prog (pc * instrStride R + (R + 1)) ds TapeSym.leftEnd wks =
        if wks = WorkSym.blank then
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            targetState (instrStride R) prog.length next⟩
        else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (R + 1)⟩ := by
    intro ds wks
    rw [compileTrans_at prog pc (R + 1) _ hpc (by unfold instrStride; omega)]
    have hR0 : R ≠ 0 := by omega
    simp [compileInstr, compileClear, ciRetLeft, hR0]
  intro k
  induction k with
  | zero =>
    intro pos hpos1 hpk wt hwt
    have hpos : pos = 1 + cap * R := by omega
    subst hpos
    have hwks := workTapeCells_read_end hwt
    have hmod : (1 + cap * R - 1) % R = 0 := by
      rw [Nat.add_sub_cancel_left]; exact Nat.mul_mod_left cap R
    have hinv' : WorkTapeInv R cap (Function.update regs reg 0) wt := by
      refine ⟨fun j => by by_cases hj : j = reg <;> simp [hj, hreg j], ?_⟩
      refine ⟨hwt.1, hwt.2.1, ?_, hwt.2.2.2⟩
      intro row j hk hrow
      have hrw := hwt.2.2.1 row j hk hrow
      have hcell_lt : 1 + row * R + j.val < 1 + cap * R := by
        have h1 : (row + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrow
        have := j.isLt
        nlinarith
      dsimp only
      by_cases hj : j = reg
      · subst hj
        simpa [Function.update_self, hcell_lt] using hrw
      · simpa [Function.update_of_ne hj, hj] using hrw
    have hnb : ∀ row < cap, ∀ j : Fin R,
        (if row < Function.update regs reg 0 j then WorkSym.one else WorkSym.zero) ≠
          WorkSym.blank := by
      intro _ _ _; split_ifs <;> decide
    have hlt_q : pc * instrStride R + (1 + (1 + cap * R - 1) % R) <
        prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt (by unfold instrStride; rw [hmod]; omega)
    have htrans := compileTrans_at prog pc (1 + (1 + cap * R - 1) % R) _ hpc
      (by unfold instrStride; rw [hmod]; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
      (if hk : 1 + cap * R < T + 1 then wt ⟨1 + cap * R, hk⟩ else WorkSym.blank)
    have htr_eq : compileTrans prog (pc * instrStride R + (1 + (1 + cap * R - 1) % R))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
        (if hk : 1 + cap * R < T + 1 then wt ⟨1 + cap * R, hk⟩ else WorkSym.blank) =
        ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (R + 1)⟩ := by
      rw [htrans, hwks, hmod]
      simp [compileInstr, compileClear, ciStepLeft, show 1 < R + 1 by omega]
    refine ⟨1 + (cap * R + 1), by omega, by omega, wt, hinv', fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (1 + (1 + cap * R - 1) % R), dh, 0, 1 + cap * R, wt⟩
      hlt_q rfl dh (cap * R) _ htr_eq.symm (by simp [stepHead]) (by simp [stepHead])
    have hwt_eq : (if hk : 1 + cap * R < T + 1 then
        Function.update wt ⟨1 + cap * R, hk⟩ WorkSym.blank else wt) = wt := by
      have hlt : 1 + cap * R < T + 1 := by have := hwt.1; omega
      rw [dif_pos hlt]
      exact Function.update_eq_self_iff.mpr (hwt.2.2.2 ⟨1 + cap * R, hlt⟩ le_rfl).symm
    rw [hwt_eq] at hstep
    rw [hstep]
    have hrl := runVM_retLeft hR prog hr dataBits M pc (R + 1) next cap hpc_lt
      (by unfold instrStride; omega) _ hnb hret dh wt hinv'.2 (cap * R) le_rfl rem' (by omega)
    rw [hrl, show rem' + 1 - (1 + (cap * R + 1)) = rem' - (cap * R + 1) by omega]
  | succ k ih =>
    intro pos hpos1 hpk wt hwt
    have hpos_lt : pos < 1 + cap * R := by omega
    have hpos_le : pos ≤ cap * R := by omega
    have hpt : pos < T + 1 := by have := hwt.1; omega
    set wks := if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank
    have hnb0 : ∀ row < cap, ∀ j : Fin R,
        (if j = reg ∧ 1 + row * R + j.val < pos then WorkSym.zero
          else if row < regs j then WorkSym.one else WorkSym.zero) ≠ WorkSym.blank := by
      intro _ _ _; split_ifs <;> decide
    have hne := workTapeCells_read_pos hR hwt hnb0 hpos1 hpos_le
    set c : Fin R := ⟨(pos - 1) % R, Nat.mod_lt _ hR⟩
    set w' := if c.val = reg.val then WorkSym.zero else wks
    have hwt' := workTapeCells_clear_step hR regs reg hpos1 hpos_lt hwt
    set wt1 := Function.update wt ⟨pos, hpt⟩ w'
    obtain ⟨d, hd1, hd2, wt', hinv', hrun⟩ := ih (pos + 1) (by omega) (by omega) wt1 hwt'
    refine ⟨1 + d, by omega, by omega, wt', hinv', fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hlt_q : pc * instrStride R + (1 + (pos - 1) % R) < prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt
        (by have := Nat.mod_lt (pos - 1) hR; unfold instrStride; omega)
    have htrans := compileTrans_at prog pc (1 + (pos - 1) % R) _ hpc
      (by have := Nat.mod_lt (pos - 1) hR; unfold instrStride; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
    have htr_eq : compileTrans prog (pc * instrStride R + (1 + (pos - 1) % R))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
        ⟨w', TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * instrStride R + (1 + (pos + 1 - 1) % R)⟩ := by
      rw [htrans]
      have h1 : 1 + (pos - 1) % R < R + 1 := by have := Nat.mod_lt (pos - 1) hR; omega
      have hbn : (wks = WorkSym.blank) = False := eq_false hne
      simp [compileInstr, compileClear, ciStepRight, h1, hbn, c, w', Nat.mod_add_mod,
        Nat.sub_add_cancel hpos1]
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩ hlt_q rfl dh (pos + 1) _
      htr_eq.symm (by simp [stepHead]) (by simp [stepHead]; have := hwt.1; omega)
    have hwt_upd : (if hk : pos < T + 1 then Function.update wt ⟨pos, hk⟩ w' else wt) = wt1 := by
      rw [dif_pos hpt]
    rw [hwt_upd] at hstep
    rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]

theorem runVM_clear {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (reg : Fin R) (next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.clear reg next))
    (regs : Fin R → ℕ) (dh : ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WorkTapeInv R cap regs wt) :
    ∃ d ≤ 2 * cap * R + 3, 1 ≤ d ∧
      ∃ wt' : Fin (T + 1) → WorkSym, WorkTapeInv R cap (Function.update regs reg 0) wt' ∧
      ∀ rem ≥ d,
        runVM (r := r) (T := T)
          (progFromList (r := r)
            (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
          (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
          ⟨pc * instrStride R, dh, 0, 0, wt⟩ =
        runVM (r := r) (T := T)
          (progFromList (r := r)
            (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
          (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
          ⟨targetState (instrStride R) prog.length next, dh, 0, 0, wt'⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hlt_q : pc * instrStride R < prog.length * instrStride R := by
    simpa using compileTrans_lt prog pc 0 hpc_lt (by unfold instrStride; omega)
  have hwt0 : WorkTapeCells R cap (fun row j =>
      if j = reg ∧ 1 + row * R + j.val < 1 then WorkSym.zero
      else if row < regs j then WorkSym.one else WorkSym.zero) wt := by
    simpa using hinv.2
  obtain ⟨d, hd1, hd2, wt', hinv', hrun⟩ :=
    runVM_clear_scan hR prog hr dataBits M pc reg next cap hpc regs hinv.1 dh (cap * R) 1
      le_rfl (by omega) wt hwt0
  refine ⟨1 + d, by rw [Nat.mul_assoc, Nat.two_mul]; omega, by omega, wt', hinv',
      fun rem hrem => ?_⟩
  obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
  have hwks := workTapeCells_read_zero hinv.2
  have htrans := compileTrans_at prog pc 0 _ hpc (by unfold instrStride; omega)
    (readEndmarkedTape dataBits M dh) TapeSym.leftEnd WorkSym.blank
  have htr_eq : compileTrans prog (pc * instrStride R) (readEndmarkedTape dataBits M dh)
      TapeSym.leftEnd (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
      ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * instrStride R + 1⟩ := by
    rw [hwks]
    have ht := htrans
    rw [Nat.add_zero] at ht
    rw [ht]
    simp [compileInstr, compileClear, ciStepRight]
  have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
    ⟨pc * instrStride R, dh, 0, 0, wt⟩ hlt_q rfl dh 1 _ htr_eq.symm
    (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
  have hwt_eq : (if hk : 0 < T + 1 then
      Function.update wt ⟨0, hk⟩ WorkSym.blank else wt) = wt := by
    rw [dif_pos (Nat.zero_lt_succ T)]
    exact Function.update_eq_self_iff.mpr hinv.2.2.1.symm
  rw [hwt_eq] at hstep
  rw [hstep]
  simpa [show 1 + (1 - 1) % R = 1 by simp, show rem' + 1 - (1 + d) = rem' - d by omega] using
    hrun rem' (by omega)

private lemma pos_next_mod {R pos : ℕ} (h1 : 1 ≤ pos) :
    (pos + 1 - 1) % R = ((pos - 1) % R + 1) % R := by
  have h2 : pos + 1 - 1 = pos - 1 + 1 := by omega
  rw [h2, ← Nat.mod_add_mod]

private lemma workTapeInv_inc {T R cap : ℕ} (regs : Fin R → ℕ) (r : Fin R)
    (hlt : regs r < cap) {wt : Fin (T + 1) → WorkSym} (hinv : WorkTapeInv R cap regs wt)
    (hk : 1 + regs r * R + r.val < T + 1) :
    WorkTapeInv R cap (Function.update regs r (regs r + 1))
      (Function.update wt ⟨1 + regs r * R + r.val, hk⟩ WorkSym.one) := by
  refine ⟨fun j => by by_cases hj : j = r <;> simp [hj, hlt, hinv.1 j], ?_⟩
  have hupd := workTapeCells_update hinv.2 hlt r WorkSym.one hk
  have hfeq : (fun row' c' => if row' = regs r ∧ c' = r then WorkSym.one else
      if row' < regs c' then WorkSym.one else WorkSym.zero) =
      (fun row' j => if row' < Function.update regs r (regs r + 1) j then
        WorkSym.one else WorkSym.zero) := by
    funext row' j
    by_cases hj : j = r
    · simp only [hj, Function.update_self, and_true]
      by_cases hr : row' = regs r
      · subst hr; simp
      · have hlt_iff : (row' < regs r) ↔ (row' < regs r + 1) := by omega
        simp [hr, hlt_iff]
    · simp [hj]
  rwa [hfeq] at hupd

private lemma workTapeInv_dec {T R cap : ℕ} (regs : Fin R → ℕ) (r : Fin R)
    (hpos : 1 ≤ regs r) {wt : Fin (T + 1) → WorkSym} (hinv : WorkTapeInv R cap regs wt)
    (hk : 1 + (regs r - 1) * R + r.val < T + 1) :
    WorkTapeInv R cap (Function.update regs r (regs r - 1))
      (Function.update wt ⟨1 + (regs r - 1) * R + r.val, hk⟩ WorkSym.zero) := by
  have hrow : regs r - 1 < cap := by have := hinv.1 r; omega
  refine ⟨fun j => by by_cases hj : j = r <;> simp [hj, hinv.1 j, show regs r - 1 ≤ cap by omega],
    ?_⟩
  have hupd := workTapeCells_update hinv.2 hrow r WorkSym.zero hk
  have hfeq : (fun row' c' => if row' = regs r - 1 ∧ c' = r then WorkSym.zero else
      if row' < regs c' then WorkSym.one else WorkSym.zero) =
      (fun row' j => if row' < Function.update regs r (regs r - 1) j then
        WorkSym.one else WorkSym.zero) := by
    funext row' j
    by_cases hj : j = r
    · simp only [hj, Function.update_self, and_true]
      by_cases hr : row' = regs r - 1
      · subst hr; simp
      · have hlt_iff : (row' < regs r) ↔ (row' < regs r - 1) := by omega
        simp [hr, hlt_iff]
    · simp [hj]
  rwa [hfeq] at hupd

private lemma runVM_inc_scan {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (reg : Fin R) (next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.inc reg next))
    (regs : Fin R → ℕ) (dh : ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WorkTapeInv R cap regs wt) :
    let stopPos := if regs reg < cap then 1 + regs reg * R + reg.val else 1 + cap * R
    ∀ k pos : ℕ, 1 ≤ pos → pos + k = stopPos →
      if regs reg < cap then
        ∃ d ≤ k + cap * R + 2, 1 ≤ d ∧
          ∃ wt' : Fin (T + 1) → WorkSym,
            WorkTapeInv R cap (Function.update regs reg (regs reg + 1)) wt' ∧
          ∀ rem ≥ d,
            runVM (r := r) (T := T)
              (progFromList (r := r)
                (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
              (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
              ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩ =
            runVM (r := r) (T := T)
              (progFromList (r := r)
                (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
              (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
              ⟨targetState (instrStride R) prog.length next, dh, 0, 0, wt'⟩
      else
        ∀ rem ≥ k + 1,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩ = false := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hnb : ∀ row < cap, ∀ j : Fin R,
      (if row < regs j then WorkSym.one else WorkSym.zero) ≠ WorkSym.blank := by
    intro _ _ _; split_ifs <;> decide
  have hret : ∀ ds wks,
      compileTrans prog (pc * instrStride R + (R + 1)) ds TapeSym.leftEnd wks =
        if wks = WorkSym.blank then
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            targetState (instrStride R) prog.length next⟩
        else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (R + 1)⟩ := by
    intro ds wks
    rw [compileTrans_at prog pc (R + 1) _ hpc (by unfold instrStride; omega)]
    have hR0 : R ≠ 0 := by omega
    simp [compileInstr, compileInc, ciRetLeft, hR0]
  intro stopPos k
  induction k with
  | zero =>
    intro pos hpos1 hpk
    have hpos : pos = stopPos := by omega
    subst hpos
    by_cases hrc : regs reg < cap
    · rw [if_pos hrc]
      have hsp : stopPos = 1 + regs reg * R + reg.val := if_pos hrc
      have hlt_cell : 1 + regs reg * R + reg.val < T + 1 := by
        have h1 : (regs reg + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrc
        have := hinv.2.1; have := reg.isLt; nlinarith
      have hmod : (stopPos - 1) % R = reg.val := by
        rw [hsp, show 1 + regs reg * R + reg.val - 1 = regs reg * R + reg.val by omega,
          Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt reg.isLt]
      have hwks : (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
          WorkSym.zero := by
        have hrw := workTapeCells_read hinv.2 hrc reg
        rw [← hsp] at hrw
        simpa [lt_irrefl] using hrw
      have hinv' := workTapeInv_inc regs reg hrc hinv hlt_cell
      set wt1 := Function.update wt ⟨1 + regs reg * R + reg.val, hlt_cell⟩ WorkSym.one
      have hnb' : ∀ row < cap, ∀ j : Fin R,
          (if row < Function.update regs reg (regs reg + 1) j then
            WorkSym.one else WorkSym.zero) ≠ WorkSym.blank := by
        intro _ _ _; split_ifs <;> decide
      have hpos_le : stopPos - 1 ≤ cap * R := by
        have h1 : (regs reg + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrc
        rw [Nat.add_mul, Nat.one_mul] at h1
        rw [hsp]; have := reg.isLt; omega
      have hlt_q : pc * instrStride R + (1 + (stopPos - 1) % R) <
          prog.length * instrStride R :=
        compileTrans_lt prog pc _ hpc_lt (by rw [hmod]; unfold instrStride; omega)
      have htrans := compileTrans_at prog pc (1 + (stopPos - 1) % R) _ hpc
        (by rw [hmod]; unfold instrStride; omega)
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
        (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank)
      have htr_eq : compileTrans prog (pc * instrStride R + (1 + (stopPos - 1) % R))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
          (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * instrStride R + (R + 1)⟩ := by
        rw [htrans, hwks, hmod]
        simp [compileInstr, compileInc, ciStepLeft, show 1 + reg.val < R + 1 by omega]
      refine ⟨1 + (stopPos - 1 + 1), by omega, by omega, wt1, hinv', fun rem hrem => ?_⟩
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (1 + (stopPos - 1) % R), dh, 0, stopPos, wt⟩ hlt_q rfl dh
        (stopPos - 1) _ htr_eq.symm (by simp [stepHead]) (by simp [stepHead]; omega)
      have hwt_eq : (if hk : stopPos < T + 1 then
          Function.update wt ⟨stopPos, hk⟩ WorkSym.one else wt) = wt1 := by
        have hlt_sp : stopPos < T + 1 := by rw [hsp]; exact hlt_cell
        rw [dif_pos hlt_sp]
        congr 1
        exact Fin.ext hsp
      rw [hwt_eq] at hstep
      rw [hstep]
      have hrl := runVM_retLeft hR prog hr dataBits M pc (R + 1) next cap hpc_lt
        (by unfold instrStride; omega) _ hnb' hret dh wt1 hinv'.2 (stopPos - 1) hpos_le
        rem' (by omega)
      rw [hrl, show rem' + 1 - (1 + (stopPos - 1 + 1)) = rem' - (stopPos - 1 + 1) by omega]
    · rw [if_neg hrc]
      intro rem hrem
      have hsp : stopPos = 1 + cap * R := if_neg hrc
      have hmod : (stopPos - 1) % R = 0 := by
        rw [hsp, Nat.add_sub_cancel_left]; exact Nat.mul_mod_left cap R
      have hwks : (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
          WorkSym.blank := by
        rw [hsp]; exact workTapeCells_read_end hinv.2
      have hlt_q : pc * instrStride R + (1 + (stopPos - 1) % R) <
          prog.length * instrStride R :=
        compileTrans_lt prog pc _ hpc_lt (by rw [hmod]; unfold instrStride; omega)
      have htrans := compileTrans_at prog pc (1 + (stopPos - 1) % R) _ hpc
        (by rw [hmod]; unfold instrStride; omega)
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
        (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank)
      have htr_eq : compileTrans prog (pc * instrStride R + (1 + (stopPos - 1) % R))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
          (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            prog.length * instrStride R + 1⟩ := by
        rw [htrans, hwks, hmod]
        simp [compileInstr, compileInc, show 1 < R + 1 by omega]
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (1 + (stopPos - 1) % R), dh, 0, stopPos, wt⟩ hlt_q rfl dh
        stopPos _ htr_eq.symm (by simp [stepHead]) (by simp [stepHead])
      rw [hstep, runVM_reject]
  | succ k ih =>
    intro pos hpos1 hpk
    have hsp_le : stopPos ≤ 1 + cap * R := by
      dsimp only [stopPos]
      split_ifs with hrc
      · have h1 : (regs reg + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrc
        have := reg.isLt; nlinarith
      · exact le_rfl
    have hpos_lt : pos < 1 + cap * R := by omega
    have hpos_le : pos ≤ cap * R := by omega
    set wks := if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank
    have hne := workTapeCells_read_pos hR hinv.2 hnb hpos1 hpos_le
    have hnot_stop : ¬ ((pos - 1) % R = reg.val ∧ wks = WorkSym.zero) := by
      rintro ⟨hcm, hwz⟩
      have hrow_lt : (pos - 1) / R < cap := by rw [Nat.div_lt_iff_lt_mul hR]; omega
      let row := (pos - 1) / R
      have hpos_eq : pos = 1 + row * R + reg.val := by
        have := Nat.div_add_mod (pos - 1) R
        rw [Nat.mul_comm, hcm] at this
        dsimp only [row]; omega
      have hreg_val : row < regs reg := by
        dsimp only [stopPos] at hpk
        split_ifs at hpk with hrc
        · have : row * R < regs reg * R := by omega
          exact (Nat.mul_lt_mul_right hR).mp this
        · have : regs reg = cap := by have := hinv.1 reg; omega
          omega
      have hrw := workTapeCells_read hinv.2 hrow_lt reg
      rw [← hpos_eq] at hrw
      change wks = _ at hrw
      rw [hrw, if_pos hreg_val] at hwz
      exact WorkSym.noConfusion hwz
    have hlt_q : pc * instrStride R + (1 + (pos - 1) % R) < prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt
        (by have := Nat.mod_lt (pos - 1) hR; unfold instrStride; omega)
    have htrans := compileTrans_at prog pc (1 + (pos - 1) % R) _ hpc
      (by have := Nat.mod_lt (pos - 1) hR; unfold instrStride; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
    have htr_eq : compileTrans prog (pc * instrStride R + (1 + (pos - 1) % R))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * instrStride R + (1 + (pos + 1 - 1) % R)⟩ := by
      rw [htrans]
      have h1 : 1 + (pos - 1) % R < R + 1 := by have := Nat.mod_lt (pos - 1) hR; omega
      have hbn : (wks = WorkSym.blank) = False := eq_false hne
      have hns : ((pos - 1) % R = reg.val ∧ wks = WorkSym.zero) = False := eq_false hnot_stop
      simp [compileInstr, compileInc, ciStepRight, h1, hbn, hns, (pos_next_mod hpos1).symm]
    have hwt_eq : (if hk : pos < T + 1 then Function.update wt ⟨pos, hk⟩ wks else wt) = wt := by
      have hpt : pos < T + 1 := by have := hinv.2.1; omega
      rw [dif_pos hpt]
      exact Function.update_eq_self_iff.mpr (by simp [wks, hpt])
    have ih' := ih (pos + 1) (by omega) (by omega)
    by_cases hrc : regs reg < cap
    · rw [if_pos hrc] at ih' ⊢
      obtain ⟨d, hd1, hd2, wt', hinv', hrun⟩ := ih'
      refine ⟨1 + d, ?_, by omega, wt', hinv', fun rem hrem => ?_⟩
      · have hmul6 : 6 * cap * R = 6 * (cap * R) := by ring
        omega
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩ hlt_q rfl dh (pos + 1) _
        htr_eq.symm (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
      rw [hwt_eq] at hstep
      rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]
    · rw [if_neg hrc] at ih' ⊢
      intro rem hrem
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩ hlt_q rfl dh (pos + 1) _
        htr_eq.symm (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
      rw [hwt_eq] at hstep
      rw [hstep, ih' rem' (by omega)]

theorem runVM_inc {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (reg : Fin R) (next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.inc reg next))
    (regs : Fin R → ℕ) (dh : ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WorkTapeInv R cap regs wt) :
    if regs reg < cap then
      ∃ d ≤ 2 * cap * R + 3, 1 ≤ d ∧
        ∃ wt' : Fin (T + 1) → WorkSym,
          WorkTapeInv R cap (Function.update regs reg (regs reg + 1)) wt' ∧
        ∀ rem ≥ d,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R, dh, 0, 0, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
            ⟨targetState (instrStride R) prog.length next, dh, 0, 0, wt'⟩
    else
      ∀ rem ≥ cap * R + 2,
        runVM (r := r) (T := T)
          (progFromList (r := r)
            (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
          (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
          ⟨pc * instrStride R, dh, 0, 0, wt⟩ = false := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hlt_q : pc * instrStride R < prog.length * instrStride R := by
    simpa using compileTrans_lt prog pc 0 hpc_lt (by unfold instrStride; omega)
  have hwks := workTapeCells_read_zero hinv.2
  have htrans := compileTrans_at prog pc 0 _ hpc (by unfold instrStride; omega)
    (readEndmarkedTape dataBits M dh) TapeSym.leftEnd WorkSym.blank
  have htr_eq : compileTrans prog (pc * instrStride R) (readEndmarkedTape dataBits M dh)
      TapeSym.leftEnd (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
      ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * instrStride R + 1⟩ := by
    rw [hwks]
    have ht := htrans
    rw [Nat.add_zero] at ht
    rw [ht]
    simp [compileInstr, compileInc, ciStepRight]
  have hwt_eq : (if hk : 0 < T + 1 then
      Function.update wt ⟨0, hk⟩ WorkSym.blank else wt) = wt := by
    rw [dif_pos (Nat.zero_lt_succ T)]
    exact Function.update_eq_self_iff.mpr hinv.2.2.1.symm
  let stopPos := if regs reg < cap then 1 + regs reg * R + reg.val else 1 + cap * R
  have hsp1 : 1 ≤ stopPos := by dsimp only [stopPos]; split_ifs <;> omega
  have hscan := runVM_inc_scan hR prog hr dataBits M pc reg next cap hpc regs dh wt hinv
    (stopPos - 1) 1 le_rfl (by omega)
  by_cases hrc : regs reg < cap
  · rw [if_pos hrc]
    rw [if_pos hrc] at hscan
    obtain ⟨d, hd1, hd2, wt', hinv', hrun⟩ := hscan
    have hsp_le : stopPos - 1 ≤ cap * R := by
      dsimp only [stopPos]; rw [if_pos hrc]
      have h1 : (regs reg + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrc
      rw [Nat.add_mul, Nat.one_mul] at h1
      have := reg.isLt; omega
    refine ⟨1 + d, by rw [Nat.mul_assoc, Nat.two_mul]; omega, by omega, wt', hinv',
      fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R, dh, 0, 0, wt⟩ hlt_q rfl dh 1 _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
    rw [hwt_eq] at hstep
    rw [hstep]
    simpa [show 1 + (1 - 1) % R = 1 by simp, show rem' + 1 - (1 + d) = rem' - d by omega] using
      hrun rem' (by omega)
  · rw [if_neg hrc]
    rw [if_neg hrc] at hscan
    intro rem hrem
    have hsp_eq : stopPos - 1 = cap * R := by dsimp only [stopPos]; rw [if_neg hrc]; omega
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R, dh, 0, 0, wt⟩ hlt_q rfl dh 1 _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
    rw [hwt_eq] at hstep
    rw [hstep]
    exact hscan rem' (by rw [hsp_eq]; omega)

private lemma runVM_dec_zero {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (reg : Fin R) (onZero next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.dec reg onZero next))
    (regs : Fin R → ℕ) (hreg0 : regs reg = 0) (dh : ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WorkTapeInv R cap regs wt) :
    let stopPos := if 0 < cap then 1 + reg.val else 1
    ∀ k pos : ℕ, 1 ≤ pos → pos + k = stopPos →
      ∃ d ≤ k + cap * R + 2, 1 ≤ d ∧
        ∀ rem ≥ d,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
            ⟨targetState (instrStride R) prog.length onZero, dh, 0, 0, wt⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hnb : ∀ row < cap, ∀ j : Fin R,
      (if row < regs j then WorkSym.one else WorkSym.zero) ≠ WorkSym.blank := by
    intro _ _ _; split_ifs <;> decide
  have hret : ∀ ds wks,
      compileTrans prog (pc * instrStride R + (4 * R + 1)) ds TapeSym.leftEnd wks =
        if wks = WorkSym.blank then
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            targetState (instrStride R) prog.length onZero⟩
        else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (4 * R + 1)⟩ := by
    intro ds wks
    rw [compileTrans_at prog pc (4 * R + 1) _ hpc (by unfold instrStride; omega)]
    have h41 : ¬ 4 * R + 1 < R + 1 := by omega
    have h42 : ¬ 4 * R + 1 < 2 * R + 1 := by omega
    have h43 : ¬ 4 * R + 1 < 3 * R + 1 := by omega
    simp [compileInstr, compileDec, ciRetLeft, h41, h42, h43]
  intro stopPos k
  induction k with
  | zero =>
    intro pos hpos1 hpk
    have hpos : pos = stopPos := by omega
    subst hpos
    by_cases hcap : 0 < cap
    · have hsp : stopPos = 1 + reg.val := if_pos hcap
      have hmod : (stopPos - 1) % R = reg.val := by
        rw [hsp, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt reg.isLt]
      have hwks : (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
          WorkSym.zero := by
        have hrw := workTapeCells_read hinv.2 hcap reg
        rw [Nat.zero_mul, Nat.add_zero, ← hsp, hreg0] at hrw
        simpa using hrw
      have hlt_q : pc * instrStride R + (1 + (stopPos - 1) % R) <
          prog.length * instrStride R :=
        compileTrans_lt prog pc _ hpc_lt (by rw [hmod]; unfold instrStride; omega)
      have htrans := compileTrans_at prog pc (1 + (stopPos - 1) % R) _ hpc
        (by rw [hmod]; unfold instrStride; omega)
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
        (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank)
      have htr_eq : compileTrans prog (pc * instrStride R + (1 + (stopPos - 1) % R))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
          (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * instrStride R + (4 * R + 1)⟩ := by
        rw [htrans, hwks, hmod]
        simp [compileInstr, compileDec, ciStepLeft, show 1 + reg.val < R + 1 by omega]
      have hwt_eq : (if hk : stopPos < T + 1 then
          Function.update wt ⟨stopPos, hk⟩ WorkSym.zero else wt) = wt := by
        have hlt_sp : stopPos < T + 1 := by
          have := hinv.2.1; have := reg.isLt; rw [hsp]; nlinarith
        rw [dif_pos hlt_sp] at hwks ⊢
        exact Function.update_eq_self_iff.mpr hwks.symm
      have hpos_le : stopPos - 1 ≤ cap * R := by
        rw [hsp, Nat.add_sub_cancel_left]; have := reg.isLt; nlinarith
      refine ⟨1 + (stopPos - 1 + 1),
        by rw [hsp]; have := reg.isLt; have : R ≤ cap * R := Nat.le_mul_of_pos_left R hcap; omega,
        by omega, fun rem hrem => ?_⟩
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (1 + (stopPos - 1) % R), dh, 0, stopPos, wt⟩ hlt_q rfl dh
        (stopPos - 1) _ htr_eq.symm (by simp [stepHead]) (by simp [stepHead]; omega)
      rw [hwt_eq] at hstep
      rw [hstep]
      have hrl := runVM_retLeft hR prog hr dataBits M pc (4 * R + 1) onZero cap hpc_lt
        (by unfold instrStride; omega) _ hnb hret dh wt hinv.2 (stopPos - 1) hpos_le
        rem' (by omega)
      rw [hrl, show rem' + 1 - (1 + (stopPos - 1 + 1)) = rem' - (stopPos - 1 + 1) by omega]
    · have hcap0 : cap = 0 := by omega
      subst hcap0
      have hsp : stopPos = 1 := if_neg (lt_irrefl 0)
      have hmod : (stopPos - 1) % R = 0 := by rw [hsp]; simp
      have hwks : (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
          WorkSym.blank := by
        rw [hsp]; simpa using workTapeCells_read_end hinv.2
      have hlt_q : pc * instrStride R + (1 + (stopPos - 1) % R) <
          prog.length * instrStride R :=
        compileTrans_lt prog pc _ hpc_lt (by rw [hmod]; unfold instrStride; omega)
      have htrans := compileTrans_at prog pc (1 + (stopPos - 1) % R) _ hpc
        (by rw [hmod]; unfold instrStride; omega)
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
        (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank)
      have htr_eq : compileTrans prog (pc * instrStride R + (1 + (stopPos - 1) % R))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
          (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * instrStride R + (4 * R + 1)⟩ := by
        rw [htrans, hwks, hmod]
        simp [compileInstr, compileDec, ciStepLeft, show 1 < R + 1 by omega]
      have hwt_eq : (if hk : stopPos < T + 1 then
          Function.update wt ⟨stopPos, hk⟩ WorkSym.blank else wt) = wt := by
        have hlt_sp : stopPos < T + 1 := by have := hinv.2.1; rw [hsp]; omega
        rw [dif_pos hlt_sp] at hwks ⊢
        exact Function.update_eq_self_iff.mpr hwks.symm
      refine ⟨1 + (0 + 1), by omega, by omega, fun rem hrem => ?_⟩
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (1 + (stopPos - 1) % R), dh, 0, stopPos, wt⟩ hlt_q rfl dh
        0 _ htr_eq.symm (by simp [stepHead]) (by simp [stepHead, hsp])
      rw [hwt_eq] at hstep
      rw [hstep]
      have hrl := runVM_retLeft hR prog hr dataBits M pc (4 * R + 1) onZero 0 hpc_lt
        (by unfold instrStride; omega) _ hnb hret dh wt hinv.2 0 (by simp) rem' (by omega)
      rw [hrl, show rem' + 1 - (1 + (0 + 1)) = rem' - (0 + 1) by omega]
  | succ k ih =>
    intro pos hpos1 hpk
    have hsp_lt : pos < stopPos := by omega
    have hcap_pos : 0 < cap := by dsimp only [stopPos] at hsp_lt; split_ifs at hsp_lt <;> omega
    have hsp_eq : stopPos = 1 + reg.val := if_pos hcap_pos
    rw [hsp_eq] at hsp_lt
    have hpos_le : pos ≤ cap * R := by
      have := reg.isLt; have : R ≤ cap * R := Nat.le_mul_of_pos_left R hcap_pos; omega
    have hmod_lt : (pos - 1) % R = pos - 1 := by
      apply Nat.mod_eq_of_lt; have := reg.isLt; omega
    have hne_reg : (pos - 1) % R ≠ reg.val := by rw [hmod_lt]; omega
    set wks := if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank
    have hne := workTapeCells_read_pos hR hinv.2 hnb hpos1 hpos_le
    have hlt_q : pc * instrStride R + (1 + (pos - 1) % R) < prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt
        (by have := Nat.mod_lt (pos - 1) hR; unfold instrStride; omega)
    have htrans := compileTrans_at prog pc (1 + (pos - 1) % R) _ hpc
      (by have := Nat.mod_lt (pos - 1) hR; unfold instrStride; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
    have htr_eq : compileTrans prog (pc * instrStride R + (1 + (pos - 1) % R))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * instrStride R + (1 + (pos + 1 - 1) % R)⟩ := by
      rw [htrans]
      have h1 : 1 + (pos - 1) % R < R + 1 := by have := Nat.mod_lt (pos - 1) hR; omega
      have hbn : (wks = WorkSym.blank) = False := eq_false hne
      simp [compileInstr, compileDec, ciStepRight, h1, hbn, hne_reg, (pos_next_mod hpos1).symm]
    have hwt_eq : (if hk : pos < T + 1 then Function.update wt ⟨pos, hk⟩ wks else wt) = wt := by
      have hpt : pos < T + 1 := by have := hinv.2.1; omega
      rw [dif_pos hpt]
      exact Function.update_eq_self_iff.mpr (by simp [wks, hpt])
    obtain ⟨d, hd1, hd2, hrun⟩ := ih (pos + 1) (by omega) (by omega)
    refine ⟨1 + d, by omega, by omega, fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩ hlt_q rfl dh (pos + 1) _
      htr_eq.symm (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
    rw [hwt_eq] at hstep
    rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]

private lemma runVM_dec_phase3 {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (reg : Fin R) (onZero next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.dec reg onZero next))
    (regs : Fin R → ℕ) (hreg1 : 1 ≤ regs reg) (dh : ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WorkTapeInv R cap regs wt) :
    ∀ k' k pos : ℕ, k + k' = R - 1 → pos = 1 + (regs reg - 1) * R + reg.val + k' →
      pos ≤ cap * R →
      ∃ d ≤ k' + cap * R + 2, 1 ≤ d ∧
        ∃ wt' : Fin (T + 1) → WorkSym,
          WorkTapeInv R cap (Function.update regs reg (regs reg - 1)) wt' ∧
        ∀ rem ≥ d,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R + (2 * R + 1 + k), dh, 0, pos, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
            ⟨targetState (instrStride R) prog.length next, dh, 0, 0, wt'⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hnb : ∀ row < cap, ∀ j : Fin R,
      (if row < regs j then WorkSym.one else WorkSym.zero) ≠ WorkSym.blank := by
    intro _ _ _; split_ifs <;> decide
  have hret : ∀ ds wks,
      compileTrans prog (pc * instrStride R + (4 * R + 2)) ds TapeSym.leftEnd wks =
        if wks = WorkSym.blank then
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            targetState (instrStride R) prog.length next⟩
        else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (4 * R + 2)⟩ := by
    intro ds wks
    rw [compileTrans_at prog pc (4 * R + 2) _ hpc (by unfold instrStride; omega)]
    have h41 : ¬ 4 * R + 2 < R + 1 := by omega
    have h42 : ¬ 4 * R + 2 < 2 * R + 1 := by omega
    have h43 : ¬ 4 * R + 2 < 3 * R + 1 := by omega
    simp [compileInstr, compileDec, ciRetLeft, h41, h42, h43]
  intro k'
  induction k' with
  | zero =>
    intro k pos hkk hpos hple
    have hk : k + 1 = R := by omega
    have hpos_eq : pos = 1 + (regs reg - 1) * R + reg.val := by omega
    subst hpos_eq
    have hlt_cell : 1 + (regs reg - 1) * R + reg.val < T + 1 := by
      have := hinv.2.1; omega
    have hinv' := workTapeInv_dec regs reg hreg1 hinv hlt_cell
    set wt1 := Function.update wt ⟨1 + (regs reg - 1) * R + reg.val, hlt_cell⟩ WorkSym.zero
    have hnb' : ∀ row < cap, ∀ j : Fin R,
        (if row < Function.update regs reg (regs reg - 1) j then
          WorkSym.one else WorkSym.zero) ≠ WorkSym.blank := by
      intro _ _ _; split_ifs <;> decide
    have hlt_q : pc * instrStride R + (2 * R + 1 + k) < prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt (by unfold instrStride; omega)
    have htrans := compileTrans_at prog pc (2 * R + 1 + k) _ hpc
      (by unfold instrStride; omega) (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
      (if hk1 : 1 + (regs reg - 1) * R + reg.val < T + 1 then
        wt ⟨1 + (regs reg - 1) * R + reg.val, hk1⟩ else WorkSym.blank)
    have htr_eq : compileTrans prog (pc * instrStride R + (2 * R + 1 + k))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
        (if hk1 : 1 + (regs reg - 1) * R + reg.val < T + 1 then
          wt ⟨1 + (regs reg - 1) * R + reg.val, hk1⟩ else WorkSym.blank) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (4 * R + 2)⟩ := by
      rw [htrans]
      have hsub2 : ¬ 2 * R + 1 + k < R + 1 := by omega
      have hsub3 : ¬ 2 * R + 1 + k < 2 * R + 1 := by omega
      have hsub4 : 2 * R + 1 + k < 3 * R + 1 := by omega
      have hk_nlt : ¬ k + 1 < R := by omega
      simp [compileInstr, compileDec, ciStepLeft, hsub2, hsub3, hsub4, hk_nlt]
    refine ⟨1 + ((regs reg - 1) * R + reg.val + 1), by omega, by omega, wt1, hinv',
      fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (2 * R + 1 + k), dh, 0,
        1 + (regs reg - 1) * R + reg.val, wt⟩ hlt_q rfl dh
      ((regs reg - 1) * R + reg.val) _ htr_eq.symm (by simp [stepHead]) (by simp [stepHead]; omega)
    have hwt_eq : (if hk1 : 1 + (regs reg - 1) * R + reg.val < T + 1 then
        Function.update wt ⟨1 + (regs reg - 1) * R + reg.val, hk1⟩ WorkSym.zero else wt) =
        wt1 := by
      rw [dif_pos hlt_cell]
    rw [hwt_eq] at hstep
    rw [hstep]
    have hrl := runVM_retLeft hR prog hr dataBits M pc (4 * R + 2) next cap hpc_lt
      (by unfold instrStride; omega) _ hnb' hret dh wt1 hinv'.2 ((regs reg - 1) * R + reg.val)
      (by omega) rem' (by omega)
    rw [hrl, show rem' + 1 - (1 + ((regs reg - 1) * R + reg.val + 1)) =
      rem' - ((regs reg - 1) * R + reg.val + 1) by omega]
  | succ k' ih =>
    intro k pos hkk hpos hple
    have hk_lt : k + 1 < R := by omega
    have hpos1 : 1 ≤ pos := by omega
    set wks := if hk1 : pos < T + 1 then wt ⟨pos, hk1⟩ else WorkSym.blank
    have hlt_q : pc * instrStride R + (2 * R + 1 + k) < prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt (by unfold instrStride; omega)
    have htrans := compileTrans_at prog pc (2 * R + 1 + k) _ hpc
      (by unfold instrStride; omega) (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
    have htr_eq : compileTrans prog (pc * instrStride R + (2 * R + 1 + k))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (2 * R + 1 + (k + 1))⟩ := by
      rw [htrans]
      dsimp only [compileInstr, compileDec]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        Nat.add_sub_cancel_left, if_pos hk_lt]
      simp only [ciStepLeft, Nat.add_assoc]
    have hwt_eq : (if hk1 : pos < T + 1 then Function.update wt ⟨pos, hk1⟩ wks else wt) =
        wt := by
      have hpt : pos < T + 1 := by have := hinv.2.1; omega
      rw [dif_pos hpt]
      exact Function.update_eq_self_iff.mpr (by simp [wks, hpt])
    obtain ⟨d, hd1, hd2, wt', hinv', hrun⟩ :=
      ih (k + 1) (pos - 1) (by omega) (by omega) (by omega)
    refine ⟨1 + d, by omega, by omega, wt', hinv', fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (2 * R + 1 + k), dh, 0, pos, wt⟩ hlt_q rfl dh (pos - 1) _
      htr_eq.symm (by simp [stepHead]) (by simp [stepHead]; omega)
    rw [hwt_eq] at hstep
    rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]

private lemma runVM_dec_phase2 {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (reg : Fin R) (onZero next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.dec reg onZero next))
    (regs : Fin R → ℕ) (hreg1 : 1 ≤ regs reg) (dh : ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WorkTapeInv R cap regs wt) :
    let stopPos := if regs reg < cap then 1 + regs reg * R + reg.val else 1 + cap * R
    ∀ k pos : ℕ, 1 + reg.val + 1 ≤ pos → pos + k = stopPos →
      ∃ d ≤ k + R + cap * R + 2, 1 ≤ d ∧
        ∃ wt' : Fin (T + 1) → WorkSym,
          WorkTapeInv R cap (Function.update regs reg (regs reg - 1)) wt' ∧
        ∀ rem ≥ d,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R + (1 + R + (pos - 1) % R), dh, 0, pos, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
            ⟨targetState (instrStride R) prog.length next, dh, 0, 0, wt'⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hnb : ∀ row < cap, ∀ j : Fin R,
      (if row < regs j then WorkSym.one else WorkSym.zero) ≠ WorkSym.blank := by
    intro _ _ _; split_ifs <;> decide
  intro stopPos k
  induction k with
  | zero =>
    intro pos hpos1 hpk
    have hpos : pos = stopPos := by omega
    subst hpos
    by_cases hrc : regs reg < cap
    · have hsp : stopPos = 1 + regs reg * R + reg.val := if_pos hrc
      have hmod : (stopPos - 1) % R = reg.val := by
        rw [hsp, show 1 + regs reg * R + reg.val - 1 = regs reg * R + reg.val by omega,
          Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt reg.isLt]
      have hwks : (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
          WorkSym.zero := by
        have hrw := workTapeCells_read hinv.2 hrc reg
        rw [← hsp] at hrw
        simpa [lt_irrefl] using hrw
      have hpos_le : stopPos - 1 ≤ cap * R := by
        have h1 : (regs reg + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrc
        rw [Nat.add_mul, Nat.one_mul] at h1
        rw [hsp]; have := reg.isLt; omega
      have hp3_eq : stopPos - 1 = 1 + (regs reg - 1) * R + reg.val + (R - 1) := by
        have : regs reg * R = (regs reg - 1) * R + R := by
          conv_lhs => rw [show regs reg = (regs reg - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        rw [hsp]; omega
      obtain ⟨d, hd1, hd2, wt', hinv', hrun⟩ :=
        runVM_dec_phase3 hR prog hr dataBits M pc reg onZero next cap hpc regs hreg1 dh wt hinv
          (R - 1) 0 (stopPos - 1) (by omega) hp3_eq hpos_le
      have hlt_q : pc * instrStride R + (1 + R + (stopPos - 1) % R) <
          prog.length * instrStride R :=
        compileTrans_lt prog pc _ hpc_lt (by rw [hmod]; unfold instrStride; omega)
      have htrans := compileTrans_at prog pc (1 + R + (stopPos - 1) % R) _ hpc
        (by rw [hmod]; unfold instrStride; omega)
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
        (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank)
      have htr_eq : compileTrans prog (pc * instrStride R + (1 + R + (stopPos - 1) % R))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
          (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * instrStride R + (2 * R + 1 + 0)⟩ := by
        rw [htrans, hwks, hmod]
        have hsub1 : ¬ 1 + R + reg.val < R + 1 := by omega
        have hsub2 : 1 + R + reg.val < 2 * R + 1 := by omega
        simp [compileInstr, compileDec, ciStepLeft, hsub1, hsub2]
      have hwt_eq : (if hk : stopPos < T + 1 then
          Function.update wt ⟨stopPos, hk⟩ WorkSym.zero else wt) = wt := by
        have hlt_sp : stopPos < T + 1 := by have := hinv.2.1; omega
        rw [dif_pos hlt_sp] at hwks ⊢
        exact Function.update_eq_self_iff.mpr hwks.symm
      refine ⟨1 + d, ?_, by omega, wt', hinv', fun rem hrem => ?_⟩
      · have hmul6 : 6 * cap * R = 6 * (cap * R) := by ring
        omega
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (1 + R + (stopPos - 1) % R), dh, 0, stopPos, wt⟩ hlt_q rfl dh
        (stopPos - 1) _ htr_eq.symm (by simp [stepHead]) (by simp [stepHead]; omega)
      rw [hwt_eq] at hstep
      rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]
    · have hrc_eq : regs reg = cap := by have := hinv.1 reg; omega
      have hsp : stopPos = 1 + cap * R := if_neg hrc
      have hmod : (stopPos - 1) % R = 0 := by
        rw [hsp, Nat.add_sub_cancel_left]; exact Nat.mul_mod_left cap R
      have hwks : (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
          WorkSym.blank := by
        rw [hsp]; exact workTapeCells_read_end hinv.2
      have hp3_eq : stopPos - 1 = 1 + (regs reg - 1) * R + reg.val + (R - 1 - reg.val) := by
        have : cap * R = (cap - 1) * R + R := by
          have hcap1 : 1 ≤ cap := by omega
          conv_lhs => rw [show cap = (cap - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        rw [hsp, hrc_eq]; have := reg.isLt; omega
      obtain ⟨d, hd1, hd2, wt', hinv', hrun⟩ :=
        runVM_dec_phase3 hR prog hr dataBits M pc reg onZero next cap hpc regs hreg1 dh wt hinv
          (R - 1 - reg.val) reg.val (stopPos - 1) (by have := reg.isLt; omega) hp3_eq
          (by rw [hsp]; omega)
      have hlt_q : pc * instrStride R + (1 + R + (stopPos - 1) % R) <
          prog.length * instrStride R :=
        compileTrans_lt prog pc _ hpc_lt (by rw [hmod]; unfold instrStride; omega)
      have htrans := compileTrans_at prog pc (1 + R + (stopPos - 1) % R) _ hpc
        (by rw [hmod]; unfold instrStride; omega)
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
        (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank)
      have htr_eq : compileTrans prog (pc * instrStride R + (1 + R + (stopPos - 1) % R))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
          (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * instrStride R + (2 * R + 1 + reg.val)⟩ := by
        rw [htrans, hwks, hmod]
        dsimp only [compileInstr, compileDec]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos rfl]
        rfl
      have hwt_eq : (if hk : stopPos < T + 1 then
          Function.update wt ⟨stopPos, hk⟩ WorkSym.blank else wt) = wt := by
        have hlt_sp : stopPos < T + 1 := by have := hinv.2.1; rw [hsp]; omega
        rw [dif_pos hlt_sp] at hwks ⊢
        exact Function.update_eq_self_iff.mpr hwks.symm
      refine ⟨1 + d, ?_, by omega, wt', hinv', fun rem hrem => ?_⟩
      · have hmul6 : 6 * cap * R = 6 * (cap * R) := by ring
        omega
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (1 + R + (stopPos - 1) % R), dh, 0, stopPos, wt⟩ hlt_q rfl dh
        (stopPos - 1) _ htr_eq.symm (by simp [stepHead]) (by simp [stepHead]; omega)
      rw [hwt_eq] at hstep
      rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]
  | succ k ih =>
    intro pos hpos1 hpk
    have hsp_le : stopPos ≤ 1 + cap * R := by
      dsimp only [stopPos]
      split_ifs with hrc
      · have h1 : (regs reg + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrc
        rw [Nat.add_mul, Nat.one_mul] at h1
        have := reg.isLt; omega
      · exact le_rfl
    have hpos_lt : pos < 1 + cap * R := by omega
    have hpos_le : pos ≤ cap * R := by omega
    set wks := if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank
    have hne := workTapeCells_read_pos hR hinv.2 hnb (by omega) hpos_le
    have hmatch_one : (pos - 1) % R = reg.val → wks = WorkSym.one := by
      intro hcm
      have hrow_lt : (pos - 1) / R < cap := by rw [Nat.div_lt_iff_lt_mul hR]; omega
      let row := (pos - 1) / R
      have hpos_eq : pos = 1 + row * R + reg.val := by
        have := Nat.div_add_mod (pos - 1) R
        rw [Nat.mul_comm, hcm] at this
        dsimp only [row]; omega
      have hreg_val : row < regs reg := by
        dsimp only [stopPos] at hpk
        split_ifs at hpk with hrc
        · have : row * R < regs reg * R := by omega
          exact (Nat.mul_lt_mul_right hR).mp this
        · have : regs reg = cap := by have := hinv.1 reg; omega
          omega
      have hrw := workTapeCells_read hinv.2 hrow_lt reg
      rw [← hpos_eq] at hrw
      change wks = _ at hrw
      rw [hrw, if_pos hreg_val]
    have hlt_q : pc * instrStride R + (1 + R + (pos - 1) % R) < prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt
        (by have := Nat.mod_lt (pos - 1) hR; unfold instrStride; omega)
    have htrans := compileTrans_at prog pc (1 + R + (pos - 1) % R) _ hpc
      (by have := Nat.mod_lt (pos - 1) hR; unfold instrStride; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
    have htr_eq : compileTrans prog (pc * instrStride R + (1 + R + (pos - 1) % R))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * instrStride R + (1 + R + (pos + 1 - 1) % R)⟩ := by
      rw [htrans]
      have hc_lt : (pos - 1) % R < R := Nat.mod_lt (pos - 1) hR
      dsimp only [compileInstr, compileDec]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg hne,
        Nat.add_sub_cancel_left]
      by_cases hcm : (pos - 1) % R = reg.val
      · have hw1 := hmatch_one hcm
        rw [if_pos hcm, if_pos hw1]
        simp only [ciStepRight, hw1, pos_next_mod (by omega : 1 ≤ pos)]
      · rw [if_neg hcm]
        simp only [ciStepRight, pos_next_mod (by omega : 1 ≤ pos)]
    have hwt_eq : (if hk : pos < T + 1 then Function.update wt ⟨pos, hk⟩ wks else wt) = wt := by
      have hpt : pos < T + 1 := by have := hinv.2.1; omega
      rw [dif_pos hpt]
      exact Function.update_eq_self_iff.mpr (by simp [wks, hpt])
    obtain ⟨d, hd1, hd2, wt', hinv', hrun⟩ := ih (pos + 1) (by omega) (by omega)
    refine ⟨1 + d, by omega, by omega, wt', hinv', fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (1 + R + (pos - 1) % R), dh, 0, pos, wt⟩ hlt_q rfl dh (pos + 1) _
      htr_eq.symm (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
    rw [hwt_eq] at hstep
    rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]

private lemma runVM_dec_phase1 {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (reg : Fin R) (onZero next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.dec reg onZero next))
    (regs : Fin R → ℕ) (hreg1 : 1 ≤ regs reg) (dh : ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WorkTapeInv R cap regs wt) :
    ∀ k pos : ℕ, 1 ≤ pos → pos + k = 1 + reg.val →
      ∃ d ≤ k + 2 * cap * R + R + 3, 1 ≤ d ∧
        ∃ wt' : Fin (T + 1) → WorkSym,
          WorkTapeInv R cap (Function.update regs reg (regs reg - 1)) wt' ∧
        ∀ rem ≥ d,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
            ⟨targetState (instrStride R) prog.length next, dh, 0, 0, wt'⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hcap1 : 1 ≤ cap := by have := hinv.1 reg; omega
  have hnb : ∀ row < cap, ∀ j : Fin R,
      (if row < regs j then WorkSym.one else WorkSym.zero) ≠ WorkSym.blank := by
    intro _ _ _; split_ifs <;> decide
  intro k
  induction k with
  | zero =>
    intro pos hpos1 hpk
    have hpos : pos = 1 + reg.val := by omega
    subst hpos
    have hmod : (1 + reg.val - 1) % R = reg.val := by
      rw [Nat.add_sub_cancel_left]; exact Nat.mod_eq_of_lt reg.isLt
    have hwks : (if hk : 1 + reg.val < T + 1 then wt ⟨1 + reg.val, hk⟩ else WorkSym.blank) =
        WorkSym.one := by
      have hrw := workTapeCells_read hinv.2 hcap1 reg
      rw [Nat.zero_mul, Nat.add_zero, if_pos (by omega : 0 < regs reg)] at hrw
      exact hrw
    let stopPos := if regs reg < cap then 1 + regs reg * R + reg.val else 1 + cap * R
    have hsp_ge : 1 + reg.val + 1 ≤ stopPos := by
      dsimp only [stopPos]
      split_ifs with hrc
      · have h1 : 1 * R ≤ regs reg * R := Nat.mul_le_mul_right R hreg1
        rw [Nat.one_mul] at h1; have := reg.isLt; omega
      · have h1 : 1 * R ≤ cap * R := Nat.mul_le_mul_right R hcap1
        rw [Nat.one_mul] at h1; have := reg.isLt; omega
    have hsp_le : stopPos ≤ 1 + cap * R := by
      dsimp only [stopPos]
      split_ifs with hrc
      · have h1 : (regs reg + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrc
        rw [Nat.add_mul, Nat.one_mul] at h1; have := reg.isLt; omega
      · exact le_rfl
    obtain ⟨d, hd1, hd2, wt', hinv', hrun⟩ :=
      runVM_dec_phase2 hR prog hr dataBits M pc reg onZero next cap hpc regs hreg1 dh wt hinv
        (stopPos - (1 + reg.val + 1)) (1 + reg.val + 1) le_rfl (by omega)
    have hlt_q : pc * instrStride R + (1 + (1 + reg.val - 1) % R) <
        prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt (by rw [hmod]; unfold instrStride; omega)
    have htrans := compileTrans_at prog pc (1 + (1 + reg.val - 1) % R) _ hpc
      (by rw [hmod]; unfold instrStride; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
      (if hk : 1 + reg.val < T + 1 then wt ⟨1 + reg.val, hk⟩ else WorkSym.blank)
    have htr_eq : compileTrans prog (pc * instrStride R + (1 + (1 + reg.val - 1) % R))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
        (if hk : 1 + reg.val < T + 1 then wt ⟨1 + reg.val, hk⟩ else WorkSym.blank) =
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * instrStride R + (1 + R + (1 + reg.val + 1 - 1) % R)⟩ := by
      rw [htrans, hwks, hmod]
      simp [compileInstr, compileDec, ciStepRight, Nat.add_comm 1 reg.val]
    have hwt_eq : (if hk : 1 + reg.val < T + 1 then
        Function.update wt ⟨1 + reg.val, hk⟩ WorkSym.one else wt) = wt := by
      have hpt : 1 + reg.val < T + 1 := by
        have := hinv.2.1; have := reg.isLt; have : R ≤ cap * R := Nat.le_mul_of_pos_left R hcap1
        omega
      rw [dif_pos hpt] at hwks ⊢
      exact Function.update_eq_self_iff.mpr hwks.symm
    refine ⟨1 + d, by rw [Nat.mul_assoc, Nat.two_mul]; omega, by omega, wt', hinv',
      fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (1 + (1 + reg.val - 1) % R), dh, 0, 1 + reg.val, wt⟩
      hlt_q rfl dh (1 + reg.val + 1) _ htr_eq.symm (by simp [stepHead])
      (by
        have hT := hinv.2.1; have hrl := reg.isLt
        have hRc : R ≤ cap * R := Nat.le_mul_of_pos_left R hcap1
        simp only [stepHead]
        rw [if_pos (by omega)])
    rw [hwt_eq] at hstep
    rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]
  | succ k ih =>
    intro pos hpos1 hpk
    have hpos_le : pos ≤ cap * R := by
      have := reg.isLt; have : R ≤ cap * R := Nat.le_mul_of_pos_left R hcap1; omega
    have hmod : (pos - 1) % R = pos - 1 := by
      apply Nat.mod_eq_of_lt; have := reg.isLt; omega
    have hne_reg : (pos - 1) % R ≠ reg.val := by omega
    set wks := if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank
    have hne := workTapeCells_read_pos hR hinv.2 hnb hpos1 hpos_le
    have hlt_q : pc * instrStride R + (1 + (pos - 1) % R) < prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt (by rw [hmod]; unfold instrStride; omega)
    have htrans := compileTrans_at prog pc (1 + (pos - 1) % R) _ hpc
      (by rw [hmod]; unfold instrStride; omega) (readEndmarkedTape dataBits M dh)
      TapeSym.leftEnd wks
    have htr_eq : compileTrans prog (pc * instrStride R + (1 + (pos - 1) % R))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * instrStride R + (1 + (pos + 1 - 1) % R)⟩ := by
      rw [htrans]
      have h1 : 1 + (pos - 1) % R < R + 1 := by rw [hmod]; have := reg.isLt; omega
      have hbn : (wks = WorkSym.blank) = False := eq_false hne
      simp [compileInstr, compileDec, ciStepRight, h1, hbn, hne_reg, (pos_next_mod hpos1).symm]
    have hwt_eq : (if hk : pos < T + 1 then Function.update wt ⟨pos, hk⟩ wks else wt) = wt := by
      have hpt : pos < T + 1 := by have := hinv.2.1; omega
      rw [dif_pos hpt]
      exact Function.update_eq_self_iff.mpr (by simp [wks, hpt])
    obtain ⟨d, hd1, hd2, wt', hinv', hrun⟩ := ih (pos + 1) (by omega) (by omega)
    refine ⟨1 + d, by omega, by omega, wt', hinv', fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩ hlt_q rfl dh (pos + 1) _
      htr_eq.symm (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
    rw [hwt_eq] at hstep
    rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]

theorem runVM_dec {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (reg : Fin R) (onZero next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.dec reg onZero next))
    (regs : Fin R → ℕ) (dh : ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WorkTapeInv R cap regs wt) :
    if regs reg = 0 then
      ∃ d ≤ cap * R + R + 4, 1 ≤ d ∧ ∀ rem ≥ d,
        runVM (r := r) (T := T)
          (progFromList (r := r)
            (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
          (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
          ⟨pc * instrStride R, dh, 0, 0, wt⟩ =
        runVM (r := r) (T := T)
          (progFromList (r := r)
            (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
          (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
          ⟨targetState (instrStride R) prog.length onZero, dh, 0, 0, wt⟩
    else
      ∃ d ≤ 2 * cap * R + 2 * R + 4, 1 ≤ d ∧
        ∃ wt' : Fin (T + 1) → WorkSym,
          WorkTapeInv R cap (Function.update regs reg (regs reg - 1)) wt' ∧
        ∀ rem ≥ d,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R, dh, 0, 0, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
            ⟨targetState (instrStride R) prog.length next, dh, 0, 0, wt'⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hlt_q : pc * instrStride R < prog.length * instrStride R := by
    simpa using compileTrans_lt prog pc 0 hpc_lt (by unfold instrStride; omega)
  have hwks := workTapeCells_read_zero hinv.2
  have htrans := compileTrans_at prog pc 0 _ hpc (by unfold instrStride; omega)
    (readEndmarkedTape dataBits M dh) TapeSym.leftEnd WorkSym.blank
  have htr_eq : compileTrans prog (pc * instrStride R) (readEndmarkedTape dataBits M dh)
      TapeSym.leftEnd (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
      ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * instrStride R + 1⟩ := by
    rw [hwks]
    have ht := htrans
    rw [Nat.add_zero] at ht
    rw [ht]
    simp [compileInstr, compileDec, ciStepRight]
  have hwt_eq : (if hk : 0 < T + 1 then
      Function.update wt ⟨0, hk⟩ WorkSym.blank else wt) = wt := by
    rw [dif_pos (Nat.zero_lt_succ T)]
    exact Function.update_eq_self_iff.mpr hinv.2.2.1.symm
  by_cases hz : regs reg = 0
  · rw [if_pos hz]
    let stopPos := if 0 < cap then 1 + reg.val else 1
    have hsp1 : 1 ≤ stopPos := by dsimp only [stopPos]; split_ifs <;> omega
    have hsp_le : stopPos - 1 ≤ R := by
      dsimp only [stopPos]; split_ifs <;> (have := reg.isLt; omega)
    obtain ⟨d, hd1, hd2, hrun⟩ := runVM_dec_zero hR prog hr dataBits M pc reg onZero next cap
      hpc regs hz dh wt hinv (stopPos - 1) 1 le_rfl (by omega)
    refine ⟨1 + d, by omega, by omega, fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R, dh, 0, 0, wt⟩ hlt_q rfl dh 1 _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
    rw [hwt_eq] at hstep
    rw [hstep]
    simpa [show 1 + (1 - 1) % R = 1 by simp, show rem' + 1 - (1 + d) = rem' - d by omega] using
      hrun rem' (by omega)
  · rw [if_neg hz]
    have hreg1 : 1 ≤ regs reg := by omega
    obtain ⟨d, hd1, hd2, wt', hinv', hrun⟩ := runVM_dec_phase1 hR prog hr dataBits M pc reg onZero
      next cap hpc regs hreg1 dh wt hinv reg.val 1 le_rfl rfl
    refine ⟨1 + d, by rw [Nat.mul_assoc, Nat.two_mul] at *; have := reg.isLt; omega,
      by omega, wt', hinv', fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R, dh, 0, 0, wt⟩ hlt_q rfl dh 1 _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
    rw [hwt_eq] at hstep
    rw [hstep]
    simpa [show 1 + (1 - 1) % R = 1 by simp, show rem' + 1 - (1 + d) = rem' - d by omega] using
      hrun rem' (by omega)

private lemma runVM_cmpLt_tail2 {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (r₁ r₂ : Fin R) (onLt onGe cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.cmpLt r₁ r₂ onLt onGe))
    (hne_r : r₁ ≠ r₂)
    (regs : Fin R → ℕ) (m : ℕ) (hm_lt : m < cap)
    (hm_rhi : regs (if r₁.val < r₂.val then r₂ else r₁) = m)
    (dh : ℕ) (wt : Fin (T + 1) → WorkSym) (hinv : WorkTapeInv R cap regs wt) :
    let lo := min r₁.val r₂.val
    let hi := max r₁.val r₂.val
    let gtTgt := if r₁.val < r₂.val then onGe else onLt
    ∀ k pos : ℕ, 1 + m * R + lo + 1 ≤ pos → pos + k = 1 + m * R + hi →
      ∃ d ≤ k + cap * R + 2, 1 ≤ d ∧
        ∀ rem ≥ d,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R + (1 + R + (pos - 1) % R), dh, 0, pos, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
            ⟨targetState (instrStride R) prog.length gtTgt, dh, 0, 0, wt⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hnb : ∀ row < cap, ∀ j : Fin R,
      (if row < regs j then WorkSym.one else WorkSym.zero) ≠ WorkSym.blank := by
    intro _ _ _; split_ifs <;> decide
  intro lo hi gtTgt
  have hlt_lh : lo < hi := by
    have : r₁.val ≠ r₂.val := fun h => hne_r (Fin.ext h)
    dsimp only [lo, hi]; omega
  have hhi_lt : hi < R := by dsimp only [hi]; exact max_lt r₁.isLt r₂.isLt
  have hret : ∀ ds wks,
      compileTrans prog (pc * instrStride R + (3 * R + 3)) ds TapeSym.leftEnd wks =
        if wks = WorkSym.blank then
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            targetState (instrStride R) prog.length gtTgt⟩
        else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (3 * R + 3)⟩ := by
    intro ds wks
    rw [compileTrans_at prog pc (3 * R + 3) _ hpc (by unfold instrStride; omega)]
    dsimp only [compileInstr, compileCmpLt]
    rw [if_neg hne_r, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos rfl]
    rfl
  intro k
  induction k with
  | zero =>
    intro pos hpos1 hpk
    have hpos : pos = 1 + m * R + hi := by omega
    subst hpos
    have hmod : (1 + m * R + hi - 1) % R = hi := by
      rw [show 1 + m * R + hi - 1 = m * R + hi by omega, Nat.mul_comm, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hhi_lt]
    let rHi : Fin R := if r₁.val < r₂.val then r₂ else r₁
    have hrhi_val : rHi.val = hi := by
      dsimp only [rHi, hi]; split_ifs with h <;> omega
    have hwks : (if hk : 1 + m * R + hi < T + 1 then wt ⟨1 + m * R + hi, hk⟩ else
        WorkSym.blank) = WorkSym.zero := by
      have hrw := workTapeCells_read hinv.2 hm_lt rHi
      rw [hrhi_val, hm_rhi, if_neg (lt_irrefl m)] at hrw
      exact hrw
    have hpos_le : 1 + m * R + hi - 1 ≤ cap * R := by
      have h1 : (m + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hm_lt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hlt_q : pc * instrStride R + (1 + R + (1 + m * R + hi - 1) % R) <
        prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt (by rw [hmod]; unfold instrStride; omega)
    have htrans := compileTrans_at prog pc (1 + R + (1 + m * R + hi - 1) % R) _ hpc
      (by rw [hmod]; unfold instrStride; omega) (readEndmarkedTape dataBits M dh)
      TapeSym.leftEnd (if hk : 1 + m * R + hi < T + 1 then wt ⟨1 + m * R + hi, hk⟩ else
        WorkSym.blank)
    have htr_eq : compileTrans prog (pc * instrStride R + (1 + R + (1 + m * R + hi - 1) % R))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
        (if hk : 1 + m * R + hi < T + 1 then wt ⟨1 + m * R + hi, hk⟩ else WorkSym.blank) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (3 * R + 3)⟩ := by
      rw [htrans, hwks, hmod]
      dsimp only [compileInstr, compileCmpLt]
      rw [if_neg hne_r, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        Nat.add_sub_cancel_left, if_neg (by decide), if_pos rfl, if_neg (by decide)]
      rfl
    have hwt_eq : (if hk : 1 + m * R + hi < T + 1 then
        Function.update wt ⟨1 + m * R + hi, hk⟩ WorkSym.zero else wt) = wt := by
      have hlt_sp : 1 + m * R + hi < T + 1 := by have := hinv.2.1; omega
      rw [dif_pos hlt_sp] at hwks ⊢
      exact Function.update_eq_self_iff.mpr hwks.symm
    refine ⟨1 + (1 + m * R + hi - 1 + 1), by omega, by omega, fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (1 + R + (1 + m * R + hi - 1) % R), dh, 0,
        1 + m * R + hi, wt⟩ hlt_q rfl dh (1 + m * R + hi - 1) _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead])
    rw [hwt_eq] at hstep
    rw [hstep]
    have hrl := runVM_retLeft hR prog hr dataBits M pc (3 * R + 3) gtTgt cap hpc_lt
      (by unfold instrStride; omega) _ hnb hret dh wt hinv.2 (1 + m * R + hi - 1) hpos_le
      rem' (by omega)
    rw [hrl, show rem' + 1 - (1 + (1 + m * R + hi - 1 + 1)) =
      rem' - (1 + m * R + hi - 1 + 1) by omega]
  | succ k ih =>
    intro pos hpos1 hpk
    have hmod : (pos - 1) % R = pos - 1 - m * R := by
      have hdiv_eq : pos - 1 = R * m + (pos - 1 - m * R) := by
        rw [Nat.mul_comm R m]; omega
      rw [hdiv_eq, Nat.mul_add_mod, Nat.mul_comm R m, Nat.add_sub_cancel_left,
        Nat.mod_eq_of_lt (by omega)]
    have hne_hi : (pos - 1) % R ≠ hi := by rw [hmod]; omega
    have hpos_le : pos ≤ cap * R := by
      have h1 : (m + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hm_lt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    set wks := if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank
    have hne := workTapeCells_read_pos hR hinv.2 hnb (by omega) hpos_le
    have hc_lt : (pos - 1) % R < R := Nat.mod_lt _ hR
    have hlt_q : pc * instrStride R + (1 + R + (pos - 1) % R) < prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt (by unfold instrStride; omega)
    have htrans := compileTrans_at prog pc (1 + R + (pos - 1) % R) _ hpc
      (by unfold instrStride; omega) (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
    have htr_eq : compileTrans prog (pc * instrStride R + (1 + R + (pos - 1) % R))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * instrStride R + (1 + R + (pos + 1 - 1) % R)⟩ := by
      rw [htrans]
      dsimp only [compileInstr, compileCmpLt]
      rw [if_neg hne_r, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        Nat.add_sub_cancel_left, if_neg hne, if_neg hne_hi]
      simp only [ciStepRight, pos_next_mod (by omega : 1 ≤ pos)]
    have hwt_eq : (if hk : pos < T + 1 then Function.update wt ⟨pos, hk⟩ wks else wt) = wt := by
      have hpt : pos < T + 1 := by have := hinv.2.1; omega
      rw [dif_pos hpt]
      exact Function.update_eq_self_iff.mpr (by simp [wks, hpt])
    obtain ⟨d, hd1, hd2, hrun⟩ := ih (pos + 1) (by omega) (by omega)
    refine ⟨1 + d, by omega, by omega, fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (1 + R + (pos - 1) % R), dh, 0, pos, wt⟩ hlt_q rfl dh (pos + 1) _
      htr_eq.symm (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
    rw [hwt_eq] at hstep
    rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]

private lemma runVM_cmpLt_tail1 {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (r₁ r₂ : Fin R) (onLt onGe cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.cmpLt r₁ r₂ onLt onGe))
    (hne_r : r₁ ≠ r₂)
    (regs : Fin R → ℕ) (m : ℕ) (hm_lt : m < cap)
    (_hm_rlo : regs (if r₁.val < r₂.val then r₁ else r₂) = m)
    (dh : ℕ) (wt : Fin (T + 1) → WorkSym) (hinv : WorkTapeInv R cap regs wt) :
    let lo := min r₁.val r₂.val
    let hi := max r₁.val r₂.val
    let rHi : Fin R := if r₁.val < r₂.val then r₂ else r₁
    let tgt := if m < regs rHi then (if r₁.val < r₂.val then onLt else onGe) else onGe
    ∀ k pos : ℕ, 1 + m * R + lo + 1 ≤ pos → pos + k = 1 + m * R + hi →
      ∃ d ≤ k + cap * R + 2, 1 ≤ d ∧
        ∀ rem ≥ d,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
            ⟨targetState (instrStride R) prog.length tgt, dh, 0, 0, wt⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hnb : ∀ row < cap, ∀ j : Fin R,
      (if row < regs j then WorkSym.one else WorkSym.zero) ≠ WorkSym.blank := by
    intro _ _ _; split_ifs <;> decide
  intro lo hi rHi tgt
  have hlt_lh : lo < hi := by
    have : r₁.val ≠ r₂.val := fun h => hne_r (Fin.ext h)
    dsimp only [lo, hi]; omega
  have hhi_lt : hi < R := by dsimp only [hi]; exact max_lt r₁.isLt r₂.isLt
  have hrhi_val : rHi.val = hi := by dsimp only [rHi, hi]; split_ifs with h <;> omega
  have hret_lt : ∀ ds wks,
      compileTrans prog (pc * instrStride R + (3 * R + 1)) ds TapeSym.leftEnd wks =
        if wks = WorkSym.blank then
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            targetState (instrStride R) prog.length (if r₁.val < r₂.val then onLt else onGe)⟩
        else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (3 * R + 1)⟩ := by
    intro ds wks
    rw [compileTrans_at prog pc (3 * R + 1) _ hpc (by unfold instrStride; omega)]
    dsimp only [compileInstr, compileCmpLt]
    rw [if_neg hne_r, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    rfl
  have hret_ge : ∀ ds wks,
      compileTrans prog (pc * instrStride R + (3 * R + 2)) ds TapeSym.leftEnd wks =
        if wks = WorkSym.blank then
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            targetState (instrStride R) prog.length onGe⟩
        else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (3 * R + 2)⟩ := by
    intro ds wks
    rw [compileTrans_at prog pc (3 * R + 2) _ hpc (by unfold instrStride; omega)]
    dsimp only [compileInstr, compileCmpLt]
    rw [if_neg hne_r, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl]
    rfl
  intro k
  induction k with
  | zero =>
    intro pos hpos1 hpk
    have hpos : pos = 1 + m * R + hi := by omega
    subst hpos
    have hmod : (1 + m * R + hi - 1) % R = hi := by
      rw [show 1 + m * R + hi - 1 = m * R + hi by omega, Nat.mul_comm, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hhi_lt]
    have hpos_le : 1 + m * R + hi - 1 ≤ cap * R := by
      have h1 : (m + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hm_lt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hlt_q : pc * instrStride R + (1 + (1 + m * R + hi - 1) % R) <
        prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt (by rw [hmod]; unfold instrStride; omega)
    have hrw := workTapeCells_read hinv.2 hm_lt rHi
    rw [hrhi_val] at hrw
    by_cases hmhi : m < regs rHi
    · have htgt : tgt = if r₁.val < r₂.val then onLt else onGe := by
        dsimp only [tgt]; exact if_pos hmhi
      have hwks : (if hk : 1 + m * R + hi < T + 1 then wt ⟨1 + m * R + hi, hk⟩ else
          WorkSym.blank) = WorkSym.one := by
        simpa [hmhi] using hrw
      have htrans := compileTrans_at prog pc (1 + (1 + m * R + hi - 1) % R) _ hpc
        (by rw [hmod]; unfold instrStride; omega) (readEndmarkedTape dataBits M dh)
        TapeSym.leftEnd (if hk : 1 + m * R + hi < T + 1 then wt ⟨1 + m * R + hi, hk⟩ else
          WorkSym.blank)
      have htr_eq : compileTrans prog (pc * instrStride R + (1 + (1 + m * R + hi - 1) % R))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
          (if hk : 1 + m * R + hi < T + 1 then wt ⟨1 + m * R + hi, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * instrStride R + (3 * R + 1)⟩ := by
        rw [htrans, hwks, hmod]
        dsimp only [compileInstr, compileCmpLt]
        rw [if_neg hne_r, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
          if_neg (by decide), if_neg (by omega), if_pos rfl, if_pos rfl]
        rfl
      have hwt_eq : (if hk : 1 + m * R + hi < T + 1 then
          Function.update wt ⟨1 + m * R + hi, hk⟩ WorkSym.one else wt) = wt := by
        have hlt_sp : 1 + m * R + hi < T + 1 := by have := hinv.2.1; omega
        rw [dif_pos hlt_sp] at hwks ⊢
        exact Function.update_eq_self_iff.mpr hwks.symm
      refine ⟨1 + (1 + m * R + hi - 1 + 1), by omega, by omega, fun rem hrem => ?_⟩
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (1 + (1 + m * R + hi - 1) % R), dh, 0,
          1 + m * R + hi, wt⟩ hlt_q rfl dh (1 + m * R + hi - 1) _ htr_eq.symm
        (by simp [stepHead]) (by simp [stepHead])
      rw [hwt_eq] at hstep
      rw [hstep, htgt]
      have hrl := runVM_retLeft hR prog hr dataBits M pc (3 * R + 1)
        (if r₁.val < r₂.val then onLt else onGe) cap hpc_lt (by unfold instrStride; omega)
        _ hnb hret_lt dh wt hinv.2 (1 + m * R + hi - 1) hpos_le rem' (by omega)
      rw [hrl, show rem' + 1 - (1 + (1 + m * R + hi - 1 + 1)) =
        rem' - (1 + m * R + hi - 1 + 1) by omega]
    · have htgt : tgt = onGe := by dsimp only [tgt]; exact if_neg hmhi
      have hwks : (if hk : 1 + m * R + hi < T + 1 then wt ⟨1 + m * R + hi, hk⟩ else
          WorkSym.blank) = WorkSym.zero := by
        simpa [hmhi] using hrw
      have htrans := compileTrans_at prog pc (1 + (1 + m * R + hi - 1) % R) _ hpc
        (by rw [hmod]; unfold instrStride; omega) (readEndmarkedTape dataBits M dh)
        TapeSym.leftEnd (if hk : 1 + m * R + hi < T + 1 then wt ⟨1 + m * R + hi, hk⟩ else
          WorkSym.blank)
      have htr_eq : compileTrans prog (pc * instrStride R + (1 + (1 + m * R + hi - 1) % R))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
          (if hk : 1 + m * R + hi < T + 1 then wt ⟨1 + m * R + hi, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * instrStride R + (3 * R + 2)⟩ := by
        rw [htrans, hwks, hmod]
        dsimp only [compileInstr, compileCmpLt]
        rw [if_neg hne_r, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
          if_neg (by decide), if_neg (by omega), if_pos rfl, if_neg (by decide)]
        rfl
      have hwt_eq : (if hk : 1 + m * R + hi < T + 1 then
          Function.update wt ⟨1 + m * R + hi, hk⟩ WorkSym.zero else wt) = wt := by
        have hlt_sp : 1 + m * R + hi < T + 1 := by have := hinv.2.1; omega
        rw [dif_pos hlt_sp] at hwks ⊢
        exact Function.update_eq_self_iff.mpr hwks.symm
      refine ⟨1 + (1 + m * R + hi - 1 + 1), by omega, by omega, fun rem hrem => ?_⟩
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (1 + (1 + m * R + hi - 1) % R), dh, 0,
          1 + m * R + hi, wt⟩ hlt_q rfl dh (1 + m * R + hi - 1) _ htr_eq.symm
        (by simp [stepHead]) (by simp [stepHead])
      rw [hwt_eq] at hstep
      rw [hstep, htgt]
      have hrl := runVM_retLeft hR prog hr dataBits M pc (3 * R + 2) onGe cap hpc_lt
        (by unfold instrStride; omega) _ hnb hret_ge dh wt hinv.2 (1 + m * R + hi - 1) hpos_le
        rem' (by omega)
      rw [hrl, show rem' + 1 - (1 + (1 + m * R + hi - 1 + 1)) =
        rem' - (1 + m * R + hi - 1 + 1) by omega]
  | succ k ih =>
    intro pos hpos1 hpk
    have hmod : (pos - 1) % R = pos - 1 - m * R := by
      have hdiv_eq : pos - 1 = R * m + (pos - 1 - m * R) := by
        rw [Nat.mul_comm R m]; omega
      rw [hdiv_eq, Nat.mul_add_mod, Nat.mul_comm R m, Nat.add_sub_cancel_left,
        Nat.mod_eq_of_lt (by omega)]
    have hne_lo : (pos - 1) % R ≠ lo := by rw [hmod]; omega
    have hne_hi : (pos - 1) % R ≠ hi := by rw [hmod]; omega
    have hpos_le : pos ≤ cap * R := by
      have h1 : (m + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hm_lt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    set wks := if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank
    have hne := workTapeCells_read_pos hR hinv.2 hnb (by omega) hpos_le
    have hc_lt : (pos - 1) % R < R := Nat.mod_lt _ hR
    have hlt_q : pc * instrStride R + (1 + (pos - 1) % R) < prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt
        (by have := Nat.mod_lt (pos - 1) hR; unfold instrStride; omega)
    have htrans := compileTrans_at prog pc (1 + (pos - 1) % R) _ hpc
      (by have := Nat.mod_lt (pos - 1) hR; unfold instrStride; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
    have htr_eq : compileTrans prog (pc * instrStride R + (1 + (pos - 1) % R))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * instrStride R + (1 + (pos + 1 - 1) % R)⟩ := by
      rw [htrans]
      dsimp only [compileInstr, compileCmpLt]
      rw [if_neg hne_r, if_neg (by omega), if_pos (by omega), if_neg hne,
        Nat.add_sub_cancel_left, if_neg hne_lo, if_neg hne_hi]
      simp only [ciStepRight, pos_next_mod (by omega : 1 ≤ pos)]
    have hwt_eq : (if hk : pos < T + 1 then Function.update wt ⟨pos, hk⟩ wks else wt) = wt := by
      have hpt : pos < T + 1 := by have := hinv.2.1; omega
      rw [dif_pos hpt]
      exact Function.update_eq_self_iff.mpr (by simp [wks, hpt])
    obtain ⟨d, hd1, hd2, hrun⟩ := ih (pos + 1) (by omega) (by omega)
    refine ⟨1 + d, by omega, by omega, fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩ hlt_q rfl dh (pos + 1) _
      htr_eq.symm (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
    rw [hwt_eq] at hstep
    rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]

private lemma runVM_cmpLt_scan {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (r₁ r₂ : Fin R) (onLt onGe cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.cmpLt r₁ r₂ onLt onGe))
    (hne_r : r₁ ≠ r₂)
    (regs : Fin R → ℕ) (dh : ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WorkTapeInv R cap regs wt) :
    let lo := min r₁.val r₂.val
    let hi := max r₁.val r₂.val
    let m := min (regs r₁) (regs r₂)
    let stopPos := if m < cap then 1 + m * R + lo else 1 + cap * R
    let nxt := if regs r₁ < regs r₂ then onLt else onGe
    ∀ k pos : ℕ, 1 ≤ pos → pos + k = stopPos →
      ∃ d ≤ k + (if m < cap then hi - lo + 1 else 0) + cap * R + 2, 1 ≤ d ∧
        ∀ rem ≥ d,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R + (if (pos - 1) / R < m ∧ lo < (pos - 1) % R ∧
              (pos - 1) % R ≤ hi then 1 + R + (pos - 1) % R else 1 + (pos - 1) % R),
              dh, 0, pos, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
            ⟨targetState (instrStride R) prog.length nxt, dh, 0, 0, wt⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hnb : ∀ row < cap, ∀ j : Fin R,
      (if row < regs j then WorkSym.one else WorkSym.zero) ≠ WorkSym.blank := by
    intro _ _ _; split_ifs <;> decide
  intro lo hi m stopPos nxt
  have hm_le : m ≤ cap := le_trans (min_le_left _ _) (hinv.1 r₁)
  have hlt_lh : lo < hi := by
    have : r₁.val ≠ r₂.val := fun h => hne_r (Fin.ext h)
    dsimp only [lo, hi]; omega
  have hhi_lt : hi < R := by dsimp only [hi]; exact max_lt r₁.isLt r₂.isLt
  have hlo_lt : lo < R := lt_trans hlt_lh hhi_lt
  have hret_ge : ∀ ds wks,
      compileTrans prog (pc * instrStride R + (3 * R + 2)) ds TapeSym.leftEnd wks =
        if wks = WorkSym.blank then
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            targetState (instrStride R) prog.length onGe⟩
        else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (3 * R + 2)⟩ := by
    intro ds wks
    rw [compileTrans_at prog pc (3 * R + 2) _ hpc (by unfold instrStride; omega)]
    dsimp only [compileInstr, compileCmpLt]
    rw [if_neg hne_r, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl]
    rfl
  intro k
  induction k with
  | zero =>
    intro pos hpos1 hpk
    have hpos : pos = stopPos := by omega
    subst hpos
    by_cases hmc : m < cap
    · have hsp : stopPos = 1 + m * R + lo := if_pos hmc
      have hdiv : (stopPos - 1) / R = m := by
        rw [hsp, show 1 + m * R + lo - 1 = m * R + lo by omega, Nat.mul_comm,
          Nat.mul_add_div hR, Nat.div_eq_of_lt hlo_lt, Nat.add_zero]
      have hmod : (stopPos - 1) % R = lo := by
        rw [hsp, show 1 + m * R + lo - 1 = m * R + lo by omega, Nat.mul_comm,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hlo_lt]
      have hp2_false : ¬ ((stopPos - 1) / R < m ∧ lo < (stopPos - 1) % R ∧
          (stopPos - 1) % R ≤ hi) := by rw [hdiv]; omega
      let rLo : Fin R := if r₁.val < r₂.val then r₁ else r₂
      let rHi : Fin R := if r₁.val < r₂.val then r₂ else r₁
      have hrlo_val : rLo.val = lo := by dsimp only [rLo, lo]; split_ifs <;> omega
      have hrhi_val : rHi.val = hi := by dsimp only [rHi, hi]; split_ifs <;> omega
      have hrw := workTapeCells_read hinv.2 hmc rLo
      rw [hrlo_val, ← hsp] at hrw
      have hlt_q : pc * instrStride R + (1 + (stopPos - 1) % R) <
          prog.length * instrStride R :=
        compileTrans_lt prog pc _ hpc_lt (by rw [hmod]; unfold instrStride; omega)
      have htrans := compileTrans_at prog pc (1 + (stopPos - 1) % R) _ hpc
        (by rw [hmod]; unfold instrStride; omega) (readEndmarkedTape dataBits M dh)
        TapeSym.leftEnd (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank)
      have hlt_sp : stopPos < T + 1 := by
        have h1 : (m + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hmc
        rw [Nat.add_mul, Nat.one_mul] at h1; have := hinv.2.1; omega
      have hlt_spT : stopPos < T := by
        have h1 : (m + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hmc
        rw [Nat.add_mul, Nat.one_mul] at h1; dsimp only [lo] at hlo_lt; have := hinv.2.1; omega
      by_cases hmlo : m < regs rLo
      · have hm_rhi : regs rHi = m := by
          dsimp only [rLo, rHi, m] at hmlo ⊢; split_ifs at hmlo ⊢ <;> omega
        have hnxt_eq : nxt = if r₁.val < r₂.val then onGe else onLt := by
          dsimp only [nxt, rLo, rHi] at hmlo hm_rhi ⊢
          split_ifs at hmlo hm_rhi ⊢ <;> omega
        have hwks : (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
            WorkSym.one := by simpa [hmlo] using hrw
        have htr_eq : compileTrans prog (pc * instrStride R + (1 + (stopPos - 1) % R))
            (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
            (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
            ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
              pc * instrStride R + (1 + R + (stopPos + 1 - 1) % R)⟩ := by
          rw [htrans, hwks, hmod]
          dsimp only [compileInstr, compileCmpLt]
          rw [if_neg hne_r, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
            if_neg (by decide), if_pos rfl, if_pos rfl]
          simp only [ciStepRight]
          have hm1 : (stopPos + 1 - 1) % R = (lo + 1) % R := by
            rw [pos_next_mod hpos1, hmod]
          rw [hm1]
        have hwt_eq : (if hk : stopPos < T + 1 then
            Function.update wt ⟨stopPos, hk⟩ WorkSym.one else wt) = wt := by
          rw [dif_pos hlt_sp] at hwks ⊢
          exact Function.update_eq_self_iff.mpr hwks.symm
        obtain ⟨d, hd1, hd2, hrun⟩ :=
          runVM_cmpLt_tail2 hR prog hr dataBits M pc r₁ r₂ onLt onGe cap hpc hne_r regs m
            hmc hm_rhi dh wt hinv (hi - lo - 1) (stopPos + 1) (by omega) (by omega)
        refine ⟨1 + d, by rw [if_pos hmc]; omega, by omega, fun rem hrem => ?_⟩
        obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
        rw [if_neg hp2_false]
        have hkh_step : stepHead stopPos T TapeMove.right = some (stopPos + 1) := by
          simp only [stepHead]; rw [if_pos hlt_spT]
        have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
          ⟨pc * instrStride R + (1 + (stopPos - 1) % R), dh, 0, stopPos, wt⟩
          hlt_q rfl dh (stopPos + 1) _ htr_eq.symm (by simp [stepHead]) hkh_step
        rw [hwt_eq] at hstep
        rw [hstep, hnxt_eq, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]
      · have hm_rlo : regs rLo = m := by
          dsimp only [rLo, m] at hmlo ⊢; split_ifs at hmlo ⊢ <;> omega
        have hnxt_eq : nxt = if m < regs rHi then
            (if r₁.val < r₂.val then onLt else onGe) else onGe := by
          dsimp only [nxt, rLo, rHi] at hm_rlo ⊢
          split_ifs at hm_rlo ⊢ <;> omega
        have hwks : (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
            WorkSym.zero := by simpa [hmlo] using hrw
        have htr_eq : compileTrans prog (pc * instrStride R + (1 + (stopPos - 1) % R))
            (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
            (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
            ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
              pc * instrStride R + (1 + (stopPos + 1 - 1) % R)⟩ := by
          rw [htrans, hwks, hmod]
          dsimp only [compileInstr, compileCmpLt]
          rw [if_neg hne_r, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
            if_neg (by decide), if_pos rfl, if_neg (by decide)]
          simp only [ciStepRight]
          have hm1 : (stopPos + 1 - 1) % R = (lo + 1) % R := by
            rw [pos_next_mod hpos1, hmod]
          rw [hm1]
        have hwt_eq : (if hk : stopPos < T + 1 then
            Function.update wt ⟨stopPos, hk⟩ WorkSym.zero else wt) = wt := by
          rw [dif_pos hlt_sp] at hwks ⊢
          exact Function.update_eq_self_iff.mpr hwks.symm
        obtain ⟨d, hd1, hd2, hrun⟩ :=
          runVM_cmpLt_tail1 hR prog hr dataBits M pc r₁ r₂ onLt onGe cap hpc hne_r regs m
            hmc hm_rlo dh wt hinv (hi - lo - 1) (stopPos + 1) (by omega) (by omega)
        refine ⟨1 + d, by rw [if_pos hmc]; omega, by omega, fun rem hrem => ?_⟩
        obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
        rw [if_neg hp2_false]
        have hkh_step : stepHead stopPos T TapeMove.right = some (stopPos + 1) := by
          simp only [stepHead]; rw [if_pos hlt_spT]
        have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
          ⟨pc * instrStride R + (1 + (stopPos - 1) % R), dh, 0, stopPos, wt⟩
          hlt_q rfl dh (stopPos + 1) _ htr_eq.symm (by simp [stepHead]) hkh_step
        rw [hwt_eq] at hstep
        rw [hstep, hnxt_eq, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]
    · have hm_cap : m = cap := by omega
      have hsp : stopPos = 1 + cap * R := if_neg hmc
      have hmod : (stopPos - 1) % R = 0 := by
        rw [hsp, Nat.add_sub_cancel_left]; exact Nat.mul_mod_left cap R
      have hdiv : (stopPos - 1) / R = cap := by
        rw [hsp, Nat.add_sub_cancel_left]; exact Nat.mul_div_left cap hR
      have hp2_false : ¬ ((stopPos - 1) / R < m ∧ lo < (stopPos - 1) % R ∧
          (stopPos - 1) % R ≤ hi) := by rw [hdiv, hm_cap]; omega
      have hnxt_eq : nxt = onGe := by
        have hr1 : regs r₁ = cap := le_antisymm (hinv.1 r₁) (hm_cap ▸ min_le_left _ _)
        have hr2 : regs r₂ = cap := le_antisymm (hinv.1 r₂) (hm_cap ▸ min_le_right _ _)
        dsimp only [nxt]; rw [hr1, hr2]; simp
      have hwks : (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
          WorkSym.blank := by
        rw [hsp]; exact workTapeCells_read_end hinv.2
      have hlt_q : pc * instrStride R + (1 + (stopPos - 1) % R) <
          prog.length * instrStride R :=
        compileTrans_lt prog pc _ hpc_lt (by rw [hmod]; unfold instrStride; omega)
      have htrans := compileTrans_at prog pc (1 + (stopPos - 1) % R) _ hpc
        (by rw [hmod]; unfold instrStride; omega) (readEndmarkedTape dataBits M dh)
        TapeSym.leftEnd (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank)
      have htr_eq : compileTrans prog (pc * instrStride R + (1 + (stopPos - 1) % R))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
          (if hk : stopPos < T + 1 then wt ⟨stopPos, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * instrStride R + (3 * R + 2)⟩ := by
        rw [htrans, hwks, hmod]
        dsimp only [compileInstr, compileCmpLt]
        rw [if_neg hne_r, if_neg (by omega), if_pos (by omega), if_pos rfl]
        rfl
      have hwt_eq : (if hk : stopPos < T + 1 then
          Function.update wt ⟨stopPos, hk⟩ WorkSym.blank else wt) = wt := by
        have hlt_sp : stopPos < T + 1 := by have := hinv.2.1; rw [hsp]; omega
        rw [dif_pos hlt_sp] at hwks ⊢
        exact Function.update_eq_self_iff.mpr hwks.symm
      refine ⟨1 + (cap * R + 1), by omega, by omega, fun rem hrem => ?_⟩
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      rw [if_neg hp2_false]
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (1 + (stopPos - 1) % R), dh, 0, stopPos, wt⟩
        hlt_q rfl dh (cap * R) _ htr_eq.symm (by simp [stepHead]) (by simp [stepHead, hsp])
      rw [hwt_eq] at hstep
      rw [hstep, hnxt_eq]
      have hrl := runVM_retLeft hR prog hr dataBits M pc (3 * R + 2) onGe cap hpc_lt
        (by unfold instrStride; omega) _ hnb hret_ge dh wt hinv.2 (cap * R) le_rfl rem'
        (by omega)
      rw [hrl, show rem' + 1 - (1 + (cap * R + 1)) = rem' - (cap * R + 1) by omega]
  | succ k ih =>
    intro pos hpos1 hpk
    have hsp_le : stopPos ≤ 1 + cap * R := by
      dsimp only [stopPos]
      split_ifs with hmc
      · have h1 : (m + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hmc
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      · exact le_rfl
    have hpos_lt : pos < 1 + cap * R := by omega
    have hpos_le : pos ≤ cap * R := by omega
    set wks := if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank
    have hne := workTapeCells_read_pos hR hinv.2 hnb hpos1 hpos_le
    let row := (pos - 1) / R
    let c := (pos - 1) % R
    have hc_lt : c < R := Nat.mod_lt _ hR
    have hrow_lt : row < cap := by rw [Nat.div_lt_iff_lt_mul hR]; omega
    have hpos_eq : pos = 1 + row * R + c := by
      have := Nat.div_add_mod (pos - 1) R; rw [Nat.mul_comm] at this
      dsimp only [row, c]; omega
    have hrow_m : row ≤ m := by
      dsimp only [stopPos] at hpk
      split_ifs at hpk with hmc
      · have : row * R ≤ m * R + lo := by omega
        by_contra hgt
        have h1 : (m + 1) * R ≤ row * R := Nat.mul_le_mul_right R (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      · have hm_cap : m = cap := by omega
        omega
    have hrow_c_lt : row = m → c < lo := by
      intro hrm
      dsimp only [stopPos] at hpk
      split_ifs at hpk with hmc
      · rw [hpos_eq, hrm] at hpk; omega
      · have hm_cap : m = cap := by omega
        omega
    have hnext_p2 :
        ((pos + 1 - 1) / R < m ∧ lo < (pos + 1 - 1) % R ∧ (pos + 1 - 1) % R ≤ hi) ↔
        ((row < m ∧ c = lo) ∨ (row < m ∧ lo < c ∧ c < hi)) := by
      by_cases hc1 : c + 1 < R
      · have hnd : (pos + 1 - 1) / R = row := by
          have : pos + 1 - 1 = row * R + (c + 1) := by omega
          rw [this, Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt hc1, Nat.add_zero]
        have hnm : (pos + 1 - 1) % R = c + 1 := by
          have : pos + 1 - 1 = row * R + (c + 1) := by omega
          rw [this, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1]
        rw [hnd, hnm]
        (by_cases hrm : row < m <;> simp [hrm]); omega
      · have hnd : (pos + 1 - 1) / R = row + 1 := by
          have : pos + 1 - 1 = (row + 1) * R := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [this, Nat.mul_div_cancel _ hR]
        have hnm : (pos + 1 - 1) % R = 0 := by
          have : pos + 1 - 1 = (row + 1) * R := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [this, Nat.mul_mod_left]
        rw [hnd, hnm]
        constructor
        · intro h; omega
        · intro h; exfalso; rcases h with ⟨_, hcl⟩ | ⟨_, _, _⟩ <;> omega
    have hone_at : row < m → (c = lo ∨ c = hi) → wks = WorkSym.one := by
      intro hrm hch
      rcases hch with hcl | hch
      · let rLo : Fin R := if r₁.val < r₂.val then r₁ else r₂
        have hrw := workTapeCells_read hinv.2 hrow_lt rLo
        have hrl_v : rLo.val = c := by dsimp only [rLo, lo] at hcl ⊢; split_ifs <;> omega
        have hrl_r : row < regs rLo := by
          have : m ≤ regs rLo := by
            dsimp only [rLo, m]; split_ifs
            · exact min_le_left _ _
            · exact min_le_right _ _
          omega
        rw [hrl_v, ← hpos_eq] at hrw
        change wks = _ at hrw; rw [hrw, if_pos hrl_r]
      · let rHi : Fin R := if r₁.val < r₂.val then r₂ else r₁
        have hrw := workTapeCells_read hinv.2 hrow_lt rHi
        have hrh_v : rHi.val = c := by dsimp only [rHi, hi] at hch ⊢; split_ifs <;> omega
        have hrh_r : row < regs rHi := by
          have : m ≤ regs rHi := by
            dsimp only [rHi, m]; split_ifs
            · exact min_le_right _ _
            · exact min_le_left _ _
          omega
        rw [hrh_v, ← hpos_eq] at hrw
        change wks = _ at hrw; rw [hrw, if_pos hrh_r]
    have hwt_eq : (if hk : pos < T + 1 then Function.update wt ⟨pos, hk⟩ wks else wt) = wt := by
      have hpt : pos < T + 1 := by have := hinv.2.1; omega
      rw [dif_pos hpt]
      exact Function.update_eq_self_iff.mpr (by simp [wks, hpt])
    obtain ⟨d, hd1, hd2, hrun⟩ := ih (pos + 1) (by omega) (by omega)
    refine ⟨1 + d, by omega, by omega, fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    by_cases hp2 : row < m ∧ lo < c ∧ c ≤ hi
    · have hp2_iff : (pos - 1) / R < m ∧ lo < (pos - 1) % R ∧ (pos - 1) % R ≤ hi := hp2
      have hlt_q : pc * instrStride R + (1 + R + c) < prog.length * instrStride R :=
        compileTrans_lt prog pc _ hpc_lt (by unfold instrStride; omega)
      have htrans := compileTrans_at prog pc (1 + R + c) _ hpc
        (by unfold instrStride; omega) (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
      have htr_eq : compileTrans prog (pc * instrStride R + (1 + R + c))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right,
            pc * instrStride R + (if (pos + 1 - 1) / R < m ∧ lo < (pos + 1 - 1) % R ∧
              (pos + 1 - 1) % R ≤ hi then 1 + R + (pos + 1 - 1) % R else
              1 + (pos + 1 - 1) % R)⟩ := by
        rw [htrans]
        dsimp only [compileInstr, compileCmpLt]
        rw [if_neg hne_r, if_neg (by omega), if_neg (by omega), if_pos (by omega),
          Nat.add_sub_cancel_left, if_neg hne]
        by_cases hch : c = hi
        · have hw1 := hone_at hp2.1 (Or.inr hch)
          have hnp2 : ¬ ((pos + 1 - 1) / R < m ∧ lo < (pos + 1 - 1) % R ∧
              (pos + 1 - 1) % R ≤ hi) := by
            rw [hnext_p2]; omega
          rw [if_pos hch, if_pos hw1, if_neg hnp2]
          simp only [ciStepRight, hw1, pos_next_mod hpos1]; rfl
        · have hp2' : (pos + 1 - 1) / R < m ∧ lo < (pos + 1 - 1) % R ∧
              (pos + 1 - 1) % R ≤ hi := by
            rw [hnext_p2]; exact Or.inr ⟨hp2.1, hp2.2.1, by omega⟩
          rw [if_neg hch, if_pos hp2']
          simp only [ciStepRight, pos_next_mod hpos1]; rfl
      rw [if_pos hp2_iff]
      have hkh_step : stepHead pos T TapeMove.right = some (pos + 1) := by
        have := hinv.2.1; simp only [stepHead]; rw [if_pos (by omega)]
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (1 + R + (pos - 1) % R), dh, 0, pos, wt⟩
        hlt_q rfl dh (pos + 1) _ htr_eq.symm (by simp [stepHead]) hkh_step
      rw [hwt_eq] at hstep
      rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]
    · have hp2_iff : ¬ ((pos - 1) / R < m ∧ lo < (pos - 1) % R ∧ (pos - 1) % R ≤ hi) := hp2
      have hlt_q : pc * instrStride R + (1 + c) < prog.length * instrStride R :=
        compileTrans_lt prog pc _ hpc_lt (by unfold instrStride; omega)
      have htrans := compileTrans_at prog pc (1 + c) _ hpc
        (by unfold instrStride; omega) (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
      have htr_eq : compileTrans prog (pc * instrStride R + (1 + c))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right,
            pc * instrStride R + (if (pos + 1 - 1) / R < m ∧ lo < (pos + 1 - 1) % R ∧
              (pos + 1 - 1) % R ≤ hi then 1 + R + (pos + 1 - 1) % R else
              1 + (pos + 1 - 1) % R)⟩ := by
        rw [htrans]
        dsimp only [compileInstr, compileCmpLt]
        rw [if_neg hne_r, if_neg (by omega), if_pos (by omega), if_neg hne,
          Nat.add_sub_cancel_left]
        by_cases hcl : c = lo
        · have hrm : row < m := by
            rcases Nat.lt_or_eq_of_le hrow_m with h | hrm
            · exact h
            · exact absurd (hrow_c_lt hrm) (by omega)
          have hw1 := hone_at hrm (Or.inl hcl)
          have hp2' : (pos + 1 - 1) / R < m ∧ lo < (pos + 1 - 1) % R ∧
              (pos + 1 - 1) % R ≤ hi := by
            rw [hnext_p2]; exact Or.inl ⟨hrm, hcl⟩
          rw [if_pos hcl, if_pos hw1, if_pos hp2']
          simp only [ciStepRight, hw1, pos_next_mod hpos1]; rfl
        · have hch : c ≠ hi := by
            intro hc_eq
            rcases Nat.lt_or_eq_of_le hrow_m with h | hrm
            · exact hp2 ⟨h, by omega, by omega⟩
            · exact absurd (hrow_c_lt hrm) (by omega)
          have hnp2 : ¬ ((pos + 1 - 1) / R < m ∧ lo < (pos + 1 - 1) % R ∧
              (pos + 1 - 1) % R ≤ hi) := by
            rw [hnext_p2]
            rintro (⟨_, hcl'⟩ | ⟨hrm, hlc, _⟩)
            · exact hcl hcl'
            · exact hp2 ⟨hrm, hlc, by omega⟩
          rw [if_neg hcl, if_neg hch, if_neg hnp2]
          simp only [ciStepRight, pos_next_mod hpos1]; rfl
      rw [if_neg hp2_iff]
      have hkh_step : stepHead pos T TapeMove.right = some (pos + 1) := by
        have := hinv.2.1; simp only [stepHead]; rw [if_pos (by omega)]
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩
        hlt_q rfl dh (pos + 1) _ htr_eq.symm (by simp [stepHead]) hkh_step
      rw [hwt_eq] at hstep
      rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]

theorem runVM_cmpLt {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (r₁ r₂ : Fin R) (onLt onGe cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.cmpLt r₁ r₂ onLt onGe))
    (regs : Fin R → ℕ) (dh : ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WorkTapeInv R cap regs wt) :
    ∃ d ≤ 2 * cap * R + R + 4, 1 ≤ d ∧ ∀ rem ≥ d,
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
        (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
        ⟨pc * instrStride R, dh, 0, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
        (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
        ⟨targetState (instrStride R) prog.length (if regs r₁ < regs r₂ then onLt else onGe),
          dh, 0, 0, wt⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hlt_q : pc * instrStride R < prog.length * instrStride R := by
    simpa using compileTrans_lt prog pc 0 hpc_lt (by unfold instrStride; omega)
  have hwks := workTapeCells_read_zero hinv.2
  have htrans := compileTrans_at prog pc 0 _ hpc (by unfold instrStride; omega)
    (readEndmarkedTape dataBits M dh) TapeSym.leftEnd WorkSym.blank
  have hwt_eq : (if hk : 0 < T + 1 then
      Function.update wt ⟨0, hk⟩ WorkSym.blank else wt) = wt := by
    rw [dif_pos (Nat.zero_lt_succ T)]
    exact Function.update_eq_self_iff.mpr hinv.2.2.1.symm
  by_cases hrr : r₁ = r₂
  · subst hrr
    have htr_eq : compileTrans prog (pc * instrStride R) (readEndmarkedTape dataBits M dh)
        TapeSym.leftEnd (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
        ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          targetState (instrStride R) prog.length onGe⟩ := by
      rw [hwks]
      have ht := htrans
      rw [Nat.add_zero] at ht
      rw [ht]
      simp [compileInstr, compileCmpLt]
    refine ⟨1, by omega, by omega, fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R, dh, 0, 0, wt⟩ hlt_q rfl dh 0 _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead])
    rw [hwt_eq] at hstep
    simp [hstep]
  · have htr_eq : compileTrans prog (pc * instrStride R) (readEndmarkedTape dataBits M dh)
        TapeSym.leftEnd (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
        ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * instrStride R + 1⟩ := by
      rw [hwks]
      have ht := htrans
      rw [Nat.add_zero] at ht
      rw [ht]
      dsimp only [compileInstr, compileCmpLt]
      rw [if_neg hrr, if_pos rfl]
      rfl
    let lo := min r₁.val r₂.val
    let hi := max r₁.val r₂.val
    let m := min (regs r₁) (regs r₂)
    let stopPos := if m < cap then 1 + m * R + lo else 1 + cap * R
    have hsp1 : 1 ≤ stopPos := by dsimp only [stopPos]; split_ifs <;> omega
    have hsp_le : stopPos ≤ 1 + cap * R := by
      dsimp only [stopPos]
      split_ifs with hmc
      · have h1 : (m + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hmc
        rw [Nat.add_mul, Nat.one_mul] at h1; have := max_lt r₁.isLt r₂.isLt; omega
      · exact le_rfl
    obtain ⟨d, hd1, hd2, hrun⟩ :=
      runVM_cmpLt_scan hR prog hr dataBits M pc r₁ r₂ onLt onGe cap hpc hrr regs dh wt hinv
        (stopPos - 1) 1 le_rfl (Nat.add_sub_of_le hsp1)
    have hhi_le : (if m < cap then hi - lo + 1 else 0) ≤ R := by
      dsimp only [hi, lo]; have := max_lt r₁.isLt r₂.isLt; split_ifs <;> omega
    have hsp_sub : stopPos - 1 ≤ cap * R := by
      dsimp only [stopPos, m, lo] at hsp_le ⊢; omega
    refine ⟨1 + d, ?_, by omega, fun rem hrem => ?_⟩
    · dsimp only [stopPos, m, hi, lo] at hsp_sub hhi_le hd1
      rw [Nat.mul_assoc, Nat.two_mul]
      omega
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R, dh, 0, 0, wt⟩ hlt_q rfl dh 1 _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
    rw [hwt_eq] at hstep
    rw [hstep]
    have hp2_0 : ¬ ((1 - 1) / R < m ∧ lo < (1 - 1) % R ∧ (1 - 1) % R ≤ hi) := by simp
    have hmod_0 : 1 + (1 - 1) % R = 1 := by simp
    have hrun1 := hrun rem' (by omega)
    rw [if_neg hp2_0, hmod_0] at hrun1
    rw [hrun1, show rem' + 1 - (1 + d) = rem' - d by omega]

/-! ### `copy` VM simulation and `execRegBounded` -/

private lemma runVM_copyFwd_scan {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (src dst : Fin R) (next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.copy src dst next))
    (hlt_sd : src.val < dst.val)
    (regs : Fin R → ℕ) (hregs : ∀ j : Fin R, regs j ≤ cap) (dh : ℕ) :
    ∀ k pos : ℕ, 1 ≤ pos → pos + k = 1 + cap * R →
      ∀ wt : Fin (T + 1) → WorkSym,
      WorkTapeCells R cap (fun row' j =>
        if j = dst ∧ 1 + row' * R + j.val < pos then
          (if row' < regs src then WorkSym.one else WorkSym.zero)
        else if row' < regs j then WorkSym.one else WorkSym.zero) wt →
      let row := (pos - 1) / R
      let c := (pos - 1) % R
      let carry : Bool := decide (src.val < c ∧ c ≤ dst.val) && decide (row < regs src)
      ∃ d ≤ k + cap * R + 2, 1 ≤ d ∧
        ∃ wt' : Fin (T + 1) → WorkSym,
          WorkTapeInv R cap (Function.update regs dst (regs src)) wt' ∧
        ∀ rem ≥ d,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R + (1 + (if carry then R else 0) + c), dh, 0, pos, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
            ⟨targetState (instrStride R) prog.length next, dh, 0, 0, wt'⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hne : src ≠ dst := fun h => by subst h; exact lt_irrefl _ hlt_sd
  have hret : ∀ ds wks,
      compileTrans prog (pc * instrStride R + (5 * R + 1)) ds TapeSym.leftEnd wks =
        if wks = WorkSym.blank then
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            targetState (instrStride R) prog.length next⟩
        else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (5 * R + 1)⟩ := by
    intro ds wks
    rw [compileTrans_at prog pc (5 * R + 1) _ hpc (by unfold instrStride; omega)]
    have h1 : ¬ 5 * R + 1 < R + 1 := by omega
    have h2 : ¬ 5 * R + 1 < 2 * R + 1 := by omega
    simp [compileInstr, compileCopy, compileCopyFwd, hne, hlt_sd, ciRetLeft, h1, h2]
  have hnb : ∀ row < cap, ∀ j : Fin R,
      (if row < Function.update regs dst (regs src) j then WorkSym.one else WorkSym.zero) ≠
        WorkSym.blank := by
    intro _ _ _; split_ifs <;> decide
  intro k
  induction k with
  | zero =>
    intro pos hpos1 hpk wt hwt row c carry
    have hpos : pos = 1 + cap * R := by omega
    have hc0 : c = 0 := by
      dsimp only [c]; rw [hpos, Nat.add_sub_cancel_left]; exact Nat.mul_mod_left _ _
    have hcarry : carry = false := by dsimp only [carry]; rw [hc0]; simp
    have hwks := hwt
    rw [hpos] at hwks
    have hinv' : WorkTapeInv R cap (Function.update regs dst (regs src)) wt := by
      refine ⟨fun j => by
          by_cases hj : j = dst
          · subst hj; simp only [Function.update_self]; exact hregs src
          · simp [Function.update, hj, hregs], ?_⟩
      have hfeq : (fun row' j =>
          if j = dst ∧ 1 + row' * R + j.val < 1 + cap * R then
            (if row' < regs src then WorkSym.one else WorkSym.zero)
          else if row' < regs j then WorkSym.one else WorkSym.zero) =
          (fun row' j => if row' < Function.update regs dst (regs src) j then
            WorkSym.one else WorkSym.zero) := by
        funext row' j
        by_cases hj : j = dst
        · subst hj
          simp only [Function.update_self, true_and]
          by_cases hr : row' < cap
          · have h1 : (row' + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hr
            rw [Nat.add_mul, Nat.one_mul] at h1
            have : 1 + row' * R + j.val < 1 + cap * R := by have := j.isLt; omega
            rw [if_pos this]
          · have hlt_f : ¬ row' < regs src := by have := hregs src; omega
            have hlt_g : ¬ row' < regs j := by have := hregs j; omega
            simp [hlt_f, hlt_g]
        · simp [Function.update, hj]
      rw [hfeq] at hwks; exact hwks
    have hlt_q : pc * instrStride R + (1 + (if carry then R else 0) + c) <
        prog.length * instrStride R := by
      rw [hcarry, hc0]
      exact compileTrans_lt prog pc _ hpc_lt
        (by simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; unfold instrStride; omega)
    have hrw := workTapeCells_read_end hwt
    have htrans := compileTrans_at prog pc (1 + 0) _ hpc
      (by unfold instrStride; omega) (readEndmarkedTape dataBits M dh) TapeSym.leftEnd WorkSym.blank
    have htr_eq : compileTrans prog (pc * instrStride R + (1 + (if carry then R else 0) + c))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
        (if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank) =
        ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (5 * R + 1)⟩ := by
      rw [hpos, hrw, hcarry, hc0] at *
      rw [if_neg (by decide), Nat.add_zero, htrans]
      dsimp only [compileInstr, compileCopy, compileCopyFwd]
      rw [if_neg hne, if_pos hlt_sd, if_neg (by omega), if_pos (by omega)]
      simp [ciStepLeft]
    have hwt_eq : (if hk : pos < T + 1 then Function.update wt ⟨pos, hk⟩ WorkSym.blank else wt) =
        wt := by
      have hlt_p : pos < T + 1 := by have := hwt.1; omega
      rw [dif_pos hlt_p]
      exact Function.update_eq_self_iff.mpr
        (hinv'.2.2.2.2 ⟨pos, hlt_p⟩ (by change 1 + cap * R ≤ pos; omega)).symm
    refine ⟨1 + (cap * R + 1), by omega, by omega, wt, hinv', fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (1 + (if carry then R else 0) + c), dh, 0, pos, wt⟩
      hlt_q rfl dh (cap * R) _ htr_eq.symm (by simp [stepHead]) (by simp [stepHead, hpos])
    rw [hwt_eq] at hstep
    rw [hstep]
    have hrl := runVM_retLeft hR prog hr dataBits M pc (5 * R + 1) next cap hpc_lt
      (by unfold instrStride; omega) _ hnb hret dh wt hinv'.2
      (cap * R) le_rfl rem' (by omega)
    rw [hrl, show rem' + 1 - (1 + (cap * R + 1)) = rem' - (cap * R + 1) by omega]
  | succ k ih =>
    intro pos hpos1 hpk wt hwt row c carry
    have hpos_le : pos ≤ cap * R := by omega
    have hpt : pos < T + 1 := by have := hwt.1; omega
    have hc_lt : c < R := Nat.mod_lt _ hR
    have hrow_lt : row < cap := by rw [Nat.div_lt_iff_lt_mul hR]; omega
    have hpos_eq : pos = 1 + row * R + c := by
      have := Nat.div_add_mod (pos - 1) R; rw [Nat.mul_comm] at this
      dsimp only [row, c]; omega
    let cFin : Fin R := ⟨c, hc_lt⟩
    let wks := if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank
    have hwks_eq : wks = (if row < regs cFin then WorkSym.one else WorkSym.zero) := by
      have hr := workTapeCells_read hwt hrow_lt cFin
      change _ = _ at hr
      rw [← hpos_eq, if_neg (by intro h; exact absurd h.2 (lt_irrefl pos))] at hr
      exact hr
    have hwks_nb : wks ≠ WorkSym.blank := by rw [hwks_eq]; split_ifs <;> decide
    let nxtCarry : Bool :=
      decide (src.val < (pos + 1 - 1) % R ∧ (pos + 1 - 1) % R ≤ dst.val) &&
      decide ((pos + 1 - 1) / R < regs src)
    let w' : WorkSym :=
      if c = dst.val then (if row < regs src then WorkSym.one else WorkSym.zero) else wks
    have hnext_carry_aux : ∀ (row' c' : ℕ), row' = (pos + 1 - 1) / R → c' = (pos + 1 - 1) % R →
        ((c + 1 < R ∧ row' = row ∧ c' = c + 1) ∨ (c + 1 = R ∧ row' = row + 1 ∧ c' = 0)) := by
      intro row' c' hr' hc'
      by_cases hc1 : c + 1 < R
      · refine Or.inl ⟨hc1, ?_, ?_⟩
        · have : pos + 1 - 1 = row * R + (c + 1) := by omega
          rw [hr', this, Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt hc1, Nat.add_zero]
        · have : pos + 1 - 1 = row * R + (c + 1) := by omega
          rw [hc', this, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1]
      · have hc1e : c + 1 = R := by omega
        refine Or.inr ⟨hc1e, ?_, ?_⟩
        · have : pos + 1 - 1 = (row + 1) * R := by rw [Nat.add_mul, Nat.one_mul]; omega
          rw [hr', this, Nat.mul_div_cancel _ hR]
        · have : pos + 1 - 1 = (row + 1) * R := by rw [Nat.add_mul, Nat.one_mul]; omega
          rw [hc', this, Nat.mul_mod_left]
    have hwt'_cells : WorkTapeCells R cap (fun row' j =>
        if j = dst ∧ 1 + row' * R + j.val < pos + 1 then
          (if row' < regs src then WorkSym.one else WorkSym.zero)
        else if row' < regs j then WorkSym.one else WorkSym.zero)
        (Function.update wt ⟨pos, hpt⟩ w') := by
      have hupd := workTapeCells_update hwt hrow_lt cFin w' (by rw [← hpos_eq]; exact hpt)
      have hpt_eq : (⟨1 + row * R + cFin.val, by rw [← hpos_eq]; exact hpt⟩ : Fin (T + 1)) =
          ⟨pos, hpt⟩ := Fin.ext hpos_eq.symm
      rw [hpt_eq] at hupd
      have hfeq : (fun row' c' => if row' = row ∧ c' = cFin then w' else
          if c' = dst ∧ 1 + row' * R + c'.val < pos then
            (if row' < regs src then WorkSym.one else WorkSym.zero)
          else if row' < regs c' then WorkSym.one else WorkSym.zero) =
          (fun row' j => if j = dst ∧ 1 + row' * R + j.val < pos + 1 then
            (if row' < regs src then WorkSym.one else WorkSym.zero)
          else if row' < regs j then WorkSym.one else WorkSym.zero) := by
        funext row' j
        by_cases hrc : row' = row ∧ j = cFin
        · rcases hrc with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩]
          by_cases hcd : c = dst.val
          · have hjd : cFin = dst := Fin.ext hcd
            dsimp only [w']; rw [if_pos hcd]
            rw [if_pos (show cFin = dst ∧ 1 + row * R + cFin.val < pos + 1 from
              ⟨hjd, by rw [← hpos_eq]; omega⟩)]
          · have hjd : cFin ≠ dst := fun h => hcd (congrArg Fin.val h)
            dsimp only [w']; rw [if_neg hcd, hwks_eq]
            rw [if_neg (show ¬ (cFin = dst ∧ 1 + row * R + cFin.val < pos + 1) from
              fun h => hjd h.1)]
        · rw [if_neg hrc]
          have hne_p : 1 + row' * R + j.val ≠ pos := by
            intro h
            have h1 : row' = row := by
              rw [hpos_eq] at h
              have := congrArg (· / R) (show row' * R + j.val = row * R + c by omega)
              rw [Nat.mul_comm row' R, Nat.mul_add_div hR, Nat.div_eq_of_lt j.isLt, Nat.add_zero,
                Nat.mul_comm row R, Nat.mul_add_div hR, Nat.div_eq_of_lt hc_lt,
                Nat.add_zero] at this
              exact this
            have h2 : j = cFin := by
              apply Fin.ext; rw [hpos_eq, h1] at h; exact Nat.add_left_cancel h
            exact hrc ⟨h1, h2⟩
          by_cases hj : j = dst
          · have hiff : 1 + row' * R + j.val < pos ↔ 1 + row' * R + j.val < pos + 1 := by
              have := hne_p; omega
            rw [hj] at hiff ⊢
            simp only [true_and, hiff]
          · simp [hj]
      rw [hfeq] at hupd; exact hupd
    have hlt_q : pc * instrStride R + (1 + (if carry then R else 0) + c) <
        prog.length * instrStride R := by
      apply compileTrans_lt prog pc _ hpc_lt
      cases carry
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; unfold instrStride; omega
      · simp only [↓reduceIte]; unfold instrStride; omega
    have htrans := compileTrans_at prog pc (1 + (if carry then R else 0) + c) _ hpc
      (by
        cases carry
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; unfold instrStride; omega
        · simp only [↓reduceIte]; unfold instrStride; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
    have htr_eq : compileTrans prog (pc * instrStride R + (1 + (if carry then R else 0) + c))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
        ⟨w', TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * instrStride R + (1 + (if nxtCarry then R else 0) + (pos + 1 - 1) % R)⟩ := by
      rw [htrans]
      dsimp only [compileInstr, compileCopy, compileCopyFwd]
      rw [if_neg hne, if_pos hlt_sd]
      rcases hnext_carry_aux ((pos + 1 - 1) / R) ((pos + 1 - 1) % R) rfl rfl with
          ⟨hc1, hr', hc'⟩ | ⟨hc1, hr', hc'⟩
      · have hmod : (c + 1) % R = (pos + 1 - 1) % R := by rw [hc', Nat.mod_eq_of_lt hc1]
        by_cases hca : carry = true
        · have hsrc_lt : src.val < c := by
            dsimp only [carry] at hca
            exact (of_decide_eq_true (Bool.and_eq_true_iff.mp hca).1).1
          have hcd_le : c ≤ dst.val := by
            dsimp only [carry] at hca
            exact (of_decide_eq_true (Bool.and_eq_true_iff.mp hca).1).2
          have hrs : row < regs src := by
            dsimp only [carry] at hca; simpa using (Bool.and_eq_true_iff.mp hca).2
          simp only [hca, ↓reduceIte]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          have hsub : 1 + R + c - (1 + R) = c := by omega
          rw [hsub, if_neg hwks_nb]
          by_cases hcd : c = dst.val
          · have hnc : nxtCarry = false := by
              dsimp only [nxtCarry]; rw [hc', hcd]; simp
            rw [if_pos hcd, hmod]
            simp only [hnc, Bool.false_eq_true, ↓reduceIte, w', if_pos hcd, if_pos hrs,
              ciStepRight, Nat.add_zero]
          · have hnc : nxtCarry = true := by
              dsimp only [nxtCarry]; rw [hc', hr']
              simp only [Order.lt_add_one_iff, Order.add_one_le_iff, Bool.decide_and,
                Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by omega, by omega⟩, hrs⟩
            rw [if_neg hcd, hmod]
            simp only [hnc, ↓reduceIte, w', if_neg hcd, ciStepRight]
        · have hca' : carry = false := Bool.eq_false_iff.mpr hca
          simp only [hca', Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, if_neg hwks_nb]
          by_cases hcs : c = src.val
          · have hcd : c ≠ dst.val := by omega
            have hcsf : cFin = src := Fin.ext hcs
            have hw1_iff : wks = WorkSym.one ↔ row < regs src := by
              rw [hwks_eq, hcsf]
              by_cases hrs' : row < regs src <;> simp [hrs']
            by_cases hrs : row < regs src
            · have hnc : nxtCarry = true := by
                dsimp only [nxtCarry]; rw [hc', hr', hcs]
                simp only [Order.lt_add_one_iff, Order.add_one_le_iff, Bool.decide_and,
                  Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨by omega, hrs⟩
              rw [if_pos hcs, if_pos (hw1_iff.mpr hrs), hmod]
              simp only [hnc, ↓reduceIte, w', if_neg hcd, ciStepRight]
            · have hnc : nxtCarry = false := by
                dsimp only [nxtCarry]; rw [hr']; simp [hrs]
              rw [if_pos hcs, if_neg (mt hw1_iff.mp hrs), hmod]
              simp only [hnc, Bool.false_eq_true, ↓reduceIte, w', if_neg hcd, ciStepRight,
                Nat.add_zero]
          · have hnc : nxtCarry = false := by
              dsimp only [nxtCarry]; rw [hc', hr']
              by_cases hcd : c = dst.val
              · simp [hcd]
              · dsimp only [carry] at hca'
                rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at hca'
                rcases hca' with h1 | h1
                · rw [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
                · simp [h1]
            rw [if_neg hcs]; simp only [hnc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            by_cases hcd : c = dst.val
            · have hnrs : ¬ row < regs src := by
                dsimp only [carry] at hca'; simp [hcd, hlt_sd] at hca'; omega
              rw [if_pos hcd, hmod]
              simp only [w', if_pos hcd, if_neg hnrs, ciStepRight]
            · rw [if_neg hcd, hmod]
              simp only [w', if_neg hcd, ciStepRight]
      · have hcR : (pos - 1) % R + 1 = R := hc1
        have hcs_ne : c ≠ src.val := by
          have := hlt_sd; have := dst.isLt; dsimp only [c]; omega
        have hnc : nxtCarry = false := by dsimp only [nxtCarry]; rw [hc']; simp
        have hmod : (c + 1) % R = (pos + 1 - 1) % R := by rw [hc', hc1, Nat.mod_self]
        by_cases hca : carry = true
        · have hsrc_lt : src.val < c := by
            dsimp only [carry] at hca
            exact (of_decide_eq_true (Bool.and_eq_true_iff.mp hca).1).1
          have hcd_le : c ≤ dst.val := by
            dsimp only [carry] at hca
            exact (of_decide_eq_true (Bool.and_eq_true_iff.mp hca).1).2
          have hcd : c = dst.val := by
            have := dst.isLt; dsimp only [c] at hcd_le hcR ⊢; omega
          have hrs : row < regs src := by
            dsimp only [carry] at hca; simpa using (Bool.and_eq_true_iff.mp hca).2
          simp only [hca, hnc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
            show 1 + R + c - (1 + R) = c by omega, if_neg hwks_nb, if_pos hcd, hmod]
          simp only [w', if_pos hcd, if_pos hrs, ciStepRight]
        · have hca' : carry = false := Bool.eq_false_iff.mpr hca
          simp only [hca', hnc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, if_neg hwks_nb,
            if_neg hcs_ne]
          by_cases hcd : c = dst.val
          · have hnrs : ¬ row < regs src := by
              dsimp only [carry] at hca'; simp [hcd, hlt_sd] at hca'; omega
            rw [if_pos hcd, hmod]
            simp only [w', if_pos hcd, if_neg hnrs, ciStepRight]
          · rw [if_neg hcd, hmod]
            simp only [w', if_neg hcd, ciStepRight]
    obtain ⟨d, hd1, hd2, wt', hinv', hrun⟩ := ih (pos + 1) (by omega) (by omega) _ hwt'_cells
    refine ⟨1 + d, by omega, by omega, wt', hinv', fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (1 + (if carry then R else 0) + c), dh, 0, pos, wt⟩
      hlt_q rfl dh (pos + 1) _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead]; have := hwt.1; omega)
    rw [dif_pos hpt] at hstep
    rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]

private lemma runVM_copyBwd_phase1 {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (src dst : Fin R) (next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.copy src dst next))
    (hlt_ds : dst.val < src.val)
    (regs : Fin R → ℕ) (hregs : ∀ j : Fin R, regs j ≤ cap) (dh : ℕ) :
    ∀ k pos : ℕ, 1 ≤ pos → pos + k = 1 + cap * R →
      ∀ wt : Fin (T + 1) → WorkSym,
      WorkTapeCells R cap (fun row' j =>
        if j = dst ∧ 1 + row' * R + j.val < pos then WorkSym.zero
        else if row' < regs j then WorkSym.one else WorkSym.zero) wt →
      ∃ d ≤ k + 1, 1 ≤ d ∧
        ∃ wt' : Fin (T + 1) → WorkSym,
          WorkTapeCells R cap (fun row' j =>
            if j = dst then WorkSym.zero
            else if row' < regs j then WorkSym.one else WorkSym.zero) wt' ∧
        ∀ rem ≥ d,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
            ⟨pc * instrStride R + (R + 1), dh, 0, cap * R, wt'⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hne : src ≠ dst := fun h => by subst h; exact lt_irrefl _ hlt_ds
  have hnot_sd : ¬ src.val < dst.val := by omega
  intro k
  induction k with
  | zero =>
    intro pos hpos1 hpk wt hwt
    have hpos : pos = 1 + cap * R := by omega
    have hmod : (pos - 1) % R = 0 := by
      rw [hpos, Nat.add_sub_cancel_left]; exact Nat.mul_mod_left _ _
    have hwt' : WorkTapeCells R cap (fun row' j =>
        if j = dst then WorkSym.zero
        else if row' < regs j then WorkSym.one else WorkSym.zero) wt := by
      have hfeq : (fun row' j =>
          if j = dst ∧ 1 + row' * R + j.val < 1 + cap * R then WorkSym.zero
          else if row' < regs j then WorkSym.one else WorkSym.zero) =
          (fun row' j => if j = dst then WorkSym.zero
          else if row' < regs j then WorkSym.one else WorkSym.zero) := by
        funext row' j
        by_cases hj : j = dst
        · subst hj
          by_cases hr : row' < cap
          · have h1 : (row' + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hr
            rw [Nat.add_mul, Nat.one_mul] at h1
            have : 1 + row' * R + j.val < 1 + cap * R := by have := j.isLt; omega
            simp [this]
          · have hlt_g : ¬ row' < regs j := by have := hregs j; omega
            simp [hlt_g]
        · simp [hj]
      rw [hpos, hfeq] at hwt; exact hwt
    have hlt_q : pc * instrStride R + (1 + (pos - 1) % R) < prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt (by rw [hmod]; unfold instrStride; omega)
    have hrw := workTapeCells_read_end hwt
    have htrans := compileTrans_at prog pc (1 + (pos - 1) % R) _ hpc
      (by have := Nat.mod_lt (pos - 1) hR; unfold instrStride; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
      (if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank)
    have htr_eq : compileTrans prog (pc * instrStride R + (1 + (pos - 1) % R))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
        (if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank) =
        ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (R + 1)⟩ := by
      rw [htrans, hmod, hpos, hrw, Nat.add_zero]
      dsimp only [compileInstr, compileCopy, compileCopyBwd]
      rw [if_neg hne, if_neg hnot_sd, if_neg (by omega), if_pos (by omega)]
      simp [ciStepLeft]
    have hwt_eq : (if hk : pos < T + 1 then Function.update wt ⟨pos, hk⟩ WorkSym.blank else wt) =
        wt := by
      have hpt : pos < T + 1 := by have := hwt.1; omega
      rw [dif_pos hpt]
      exact Function.update_eq_self_iff.mpr
        (hwt'.2.2.2 ⟨pos, hpt⟩ (by change 1 + cap * R ≤ pos; omega)).symm
    refine ⟨1, by omega, by omega, wt, hwt', fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩
      hlt_q rfl dh (cap * R) _ htr_eq.symm (by simp [stepHead]) (by simp [stepHead, hpos])
    rw [hwt_eq] at hstep; simpa using hstep
  | succ k ih =>
    intro pos hpos1 hpk wt hwt
    have hpos_le : pos ≤ cap * R := by omega
    have hpt : pos < T + 1 := by have := hwt.1; omega
    let c : Fin R := ⟨(pos - 1) % R, Nat.mod_lt _ hR⟩
    let row := (pos - 1) / R
    have hrow_lt : row < cap := by rw [Nat.div_lt_iff_lt_mul hR]; omega
    have hpos_eq : pos = 1 + row * R + c.val := by
      have := Nat.div_add_mod (pos - 1) R; rw [Nat.mul_comm] at this
      dsimp only [row, c]; omega
    let wks := if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank
    have hwks_eq : wks = (if row < regs c then WorkSym.one else WorkSym.zero) := by
      have hr := workTapeCells_read hwt hrow_lt c
      change _ = _ at hr
      rw [← hpos_eq, if_neg (by intro h; exact absurd h.2 (lt_irrefl pos))] at hr
      exact hr
    have hwks_nb : wks ≠ WorkSym.blank := by rw [hwks_eq]; split_ifs <;> decide
    let w' := if c.val = dst.val then WorkSym.zero else wks
    have hwt'_cells : WorkTapeCells R cap (fun row' j =>
        if j = dst ∧ 1 + row' * R + j.val < pos + 1 then WorkSym.zero
        else if row' < regs j then WorkSym.one else WorkSym.zero)
        (Function.update wt ⟨pos, hpt⟩ w') := by
      have hupd := workTapeCells_update hwt hrow_lt c w' (by rw [← hpos_eq]; exact hpt)
      have hpt_eq : (⟨1 + row * R + c.val, by rw [← hpos_eq]; exact hpt⟩ : Fin (T + 1)) =
          ⟨pos, hpt⟩ := Fin.ext hpos_eq.symm
      rw [hpt_eq] at hupd
      have hfeq : (fun row' j => if row' = row ∧ j = c then w' else
          if j = dst ∧ 1 + row' * R + j.val < pos then WorkSym.zero
          else if row' < regs j then WorkSym.one else WorkSym.zero) =
          (fun row' j => if j = dst ∧ 1 + row' * R + j.val < pos + 1 then WorkSym.zero
          else if row' < regs j then WorkSym.one else WorkSym.zero) := by
        funext row' j
        by_cases hrc : row' = row ∧ j = c
        · rcases hrc with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩]
          by_cases hcd : c.val = dst.val
          · have hjd : c = dst := Fin.ext hcd
            dsimp only [w']; rw [if_pos hcd]
            rw [if_pos (show c = dst ∧ 1 + row * R + c.val < pos + 1 from
              ⟨hjd, by rw [← hpos_eq]; omega⟩)]
          · have hjd : c ≠ dst := fun h => hcd (congrArg Fin.val h)
            dsimp only [w']; rw [if_neg hcd, hwks_eq]
            rw [if_neg (show ¬ (c = dst ∧ 1 + row * R + c.val < pos + 1) from
              fun h => hjd h.1)]
        · rw [if_neg hrc]
          have hne_p : 1 + row' * R + j.val ≠ pos := by
            intro h
            have h1 : row' = row := by
              rw [hpos_eq] at h
              have := congrArg (· / R) (show row' * R + j.val = row * R + c.val by omega)
              rw [Nat.mul_comm row' R, Nat.mul_add_div hR, Nat.div_eq_of_lt j.isLt, Nat.add_zero,
                Nat.mul_comm row R, Nat.mul_add_div hR, Nat.div_eq_of_lt c.isLt,
                Nat.add_zero] at this
              exact this
            have h2 : j = c := by
              apply Fin.ext; rw [hpos_eq, h1] at h; exact Nat.add_left_cancel h
            exact hrc ⟨h1, h2⟩
          by_cases hj : j = dst
          · have hiff : 1 + row' * R + j.val < pos ↔ 1 + row' * R + j.val < pos + 1 := by
              have := hne_p; omega
            rw [hj] at hiff ⊢
            simp only [true_and, hiff]
          · simp [hj]
      rw [hfeq] at hupd; exact hupd
    have hlt_q : pc * instrStride R + (1 + (pos - 1) % R) < prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt
        (by have := Nat.mod_lt (pos - 1) hR; unfold instrStride; omega)
    have htrans := compileTrans_at prog pc (1 + (pos - 1) % R) _ hpc
      (by have := Nat.mod_lt (pos - 1) hR; unfold instrStride; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
    have htr_eq : compileTrans prog (pc * instrStride R + (1 + (pos - 1) % R))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
        ⟨w', TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * instrStride R + (1 + (pos + 1 - 1) % R)⟩ := by
      rw [htrans]
      dsimp only [compileInstr, compileCopy, compileCopyBwd]
      have hc_lt : (pos - 1) % R < R := Nat.mod_lt _ hR
      rw [if_neg hne, if_neg hnot_sd, if_neg (by omega), if_pos (by omega),
        Nat.add_sub_cancel_left, if_neg hwks_nb]
      dsimp only [w', ciStepRight]
      rw [show ((pos - 1) % R + 1) % R = (pos + 1 - 1) % R from (pos_next_mod hpos1).symm]
    obtain ⟨d, hd1, hd2, wt', hcells', hrun⟩ := ih (pos + 1) (by omega) (by omega) _ hwt'_cells
    refine ⟨1 + d, by omega, by omega, wt', hcells', fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (1 + (pos - 1) % R), dh, 0, pos, wt⟩
      hlt_q rfl dh (pos + 1) _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead]; have := hwt.1; omega)
    rw [dif_pos hpt] at hstep
    rw [hstep, hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]

private lemma runVM_copyBwd_phase2 {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (src dst : Fin R) (next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.copy src dst next))
    (hlt_ds : dst.val < src.val)
    (f : ℕ → Fin R → WorkSym) (hnb : ∀ row < cap, ∀ j : Fin R, f row j ≠ WorkSym.blank)
    (dh : ℕ) (wt : Fin (T + 1) → WorkSym) (hwt : WorkTapeCells R cap f wt) :
    ∀ pos : ℕ, pos ≤ cap * R → ∀ rem ≥ pos + 1,
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
        (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
        ⟨pc * instrStride R + (R + 1), dh, 0, pos, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
        (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - (pos + 1))
        ⟨pc * instrStride R + (R + 2), dh, 0, 1, wt⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hne : src ≠ dst := fun h => by subst h; exact lt_irrefl _ hlt_ds
  have hnot_sd : ¬ src.val < dst.val := by omega
  have hlt_q : pc * instrStride R + (R + 1) < prog.length * instrStride R :=
    compileTrans_lt prog pc (R + 1) hpc_lt (by unfold instrStride; omega)
  intro pos
  induction pos with
  | zero =>
    intro _ rem hrem
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hwks := workTapeCells_read_zero hwt
    have htrans := compileTrans_at prog pc (R + 1) _ hpc (by unfold instrStride; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd WorkSym.blank
    have htr_eq : compileTrans prog (pc * instrStride R + (R + 1))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
        (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
        ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * instrStride R + (R + 2)⟩ := by
      rw [hwks, htrans]
      dsimp only [compileInstr, compileCopy, compileCopyBwd]
      rw [if_neg hne, if_neg hnot_sd, if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos rfl]
      rfl
    have hwt_eq : (if hk : 0 < T + 1 then Function.update wt ⟨0, hk⟩ WorkSym.blank else wt) =
        wt := by
      rw [dif_pos (Nat.zero_lt_succ T)]; exact Function.update_eq_self_iff.mpr hwt.2.1.symm
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (R + 1), dh, 0, 0, wt⟩ hlt_q rfl dh 1 _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead]; have := hwt.1; omega)
    rw [hwt_eq] at hstep; simpa using hstep
  | succ pos ih =>
    intro hpos_le rem hrem
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hpt : pos + 1 < T + 1 := by have := hwt.1; omega
    set wks := if hk : pos + 1 < T + 1 then wt ⟨pos + 1, hk⟩ else WorkSym.blank
    have hne_b := workTapeCells_read_pos hR hwt hnb (by omega) hpos_le
    have htrans := compileTrans_at prog pc (R + 1) _ hpc (by unfold instrStride; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
    have htr_eq : compileTrans prog (pc * instrStride R + (R + 1))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, pc * instrStride R + (R + 1)⟩ := by
      rw [htrans]
      dsimp only [compileInstr, compileCopy, compileCopyBwd]
      rw [if_neg hne, if_neg hnot_sd, if_neg (by omega), if_neg (by omega), if_pos rfl,
        if_neg hne_b]
      rfl
    have hwt_eq : (if hk : pos + 1 < T + 1 then Function.update wt ⟨pos + 1, hk⟩ wks else wt) =
        wt := by
      rw [dif_pos hpt]; exact Function.update_eq_self_iff.mpr (by simp [wks, hpt])
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (R + 1), dh, 0, pos + 1, wt⟩ hlt_q rfl dh pos _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead])
    rw [hwt_eq] at hstep
    rw [hstep, ih (by omega) rem' (by omega),
      show rem' - (pos + 1) = rem' + 1 - (pos + 1 + 1) by omega]

private lemma runVM_copyBwd_detourLeft {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (src dst : Fin R) (next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.copy src dst next))
    (hlt_ds : dst.val < src.val)
    (regs : Fin R → ℕ) (dh row doneRows : ℕ) (hrow : row < cap)
    (hdone : doneRows = row) (hrow_lt : row < regs src)
    (wt : Fin (T + 1) → WorkSym)
    (hwt : WorkTapeCells R cap (fun row' j =>
      if j = dst then (if row' < min doneRows (regs src) then WorkSym.one else WorkSym.zero)
      else if row' < regs j then WorkSym.one else WorkSym.zero) wt) :
    let d := src.val - dst.val
    ∀ k : ℕ, k ≤ d - 1 →
      ∃ wt' : Fin (T + 1) → WorkSym,
        WorkTapeCells R cap (fun row' j =>
          if j = dst then (if row' < min (row + 1) (regs src) then WorkSym.one else WorkSym.zero)
          else if row' < regs j then WorkSym.one else WorkSym.zero) wt' ∧
        ∀ rem ≥ k + 1,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R + (2 * R + 2 + (d - 1 - k)), dh, 0,
              1 + row * R + dst.val + k, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - (k + 1))
            ⟨pc * instrStride R + (3 * R + 2), dh, 0, 1 + row * R + dst.val + 1, wt'⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hne : src ≠ dst := fun h => by subst h; exact lt_irrefl _ hlt_ds
  have hnot_sd : ¬ src.val < dst.val := by omega
  intro d k
  induction k with
  | zero =>
    intro hk
    have hpt : 1 + row * R + dst.val < T + 1 := by
      have h1 : (row + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrow
      rw [Nat.add_mul, Nat.one_mul] at h1
      have := dst.isLt; have := hwt.1; omega
    let wt' := Function.update wt ⟨1 + row * R + dst.val, hpt⟩ WorkSym.one
    have hwt'_cells : WorkTapeCells R cap (fun row' j =>
        if j = dst then (if row' < min (row + 1) (regs src) then WorkSym.one else WorkSym.zero)
        else if row' < regs j then WorkSym.one else WorkSym.zero) wt' := by
      have hupd := workTapeCells_update hwt hrow dst WorkSym.one hpt
      have hfeq : (fun row' j => if row' = row ∧ j = dst then WorkSym.one else
          if j = dst then (if row' < min doneRows (regs src) then WorkSym.one else WorkSym.zero)
          else if row' < regs j then WorkSym.one else WorkSym.zero) =
          (fun row' j => if j = dst then
            (if row' < min (row + 1) (regs src) then WorkSym.one else WorkSym.zero)
          else if row' < regs j then WorkSym.one else WorkSym.zero) := by
        funext row' j
        by_cases hrc : row' = row ∧ j = dst
        · rcases hrc with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_pos (lt_min (Nat.lt_succ_self _) hrow_lt)]
        · rw [if_neg hrc]
          by_cases hj : j = dst
          · subst hj; rw [if_pos rfl, if_pos rfl, hdone]
            have hne_r : row' ≠ row := fun h => hrc ⟨h, rfl⟩
            have hiff : row' < min row (regs src) ↔ row' < min (row + 1) (regs src) := by omega
            simp only [hiff]
          · simp [hj]
      rw [hfeq] at hupd; exact hupd
    refine ⟨wt', hwt'_cells, fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hsub_lt : 2 * R + 2 + (d - 1 - 0) < instrStride R := by
      dsimp only [d]; unfold instrStride; have := src.isLt; omega
    have hlt_q : pc * instrStride R + (2 * R + 2 + (d - 1 - 0)) < prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt hsub_lt
    have htrans := compileTrans_at prog pc (2 * R + 2 + (d - 1 - 0)) _ hpc hsub_lt
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
      (if hk' : 1 + row * R + dst.val + 0 < T + 1 then wt ⟨1 + row * R + dst.val + 0, hk'⟩
        else WorkSym.blank)
    have htr_eq : compileTrans prog (pc * instrStride R + (2 * R + 2 + (d - 1 - 0)))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
        (if hk' : 1 + row * R + dst.val + 0 < T + 1 then wt ⟨1 + row * R + dst.val + 0, hk'⟩
          else WorkSym.blank) =
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * instrStride R + (3 * R + 2)⟩ := by
      rw [htrans]
      dsimp only [compileInstr, compileCopy, compileCopyBwd]
      have hd_pos : 1 ≤ d := by dsimp only [d]; omega
      have hk_lt : 2 * R + 2 + (d - 1 - 0) < 3 * R + 2 := by dsimp only [d]; have := src.isLt; omega
      rw [if_neg hne, if_neg hnot_sd, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos hk_lt]
      have hdiff : 2 * R + 2 + (d - 1 - 0) - (2 * R + 2) = d - 1 := by omega
      rw [hdiff, if_neg (by dsimp only [d]; omega)]
      rfl
    have hT0 : 1 + row * R + dst.val < T := by
      have h1 : (row + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrow
      rw [Nat.add_mul, Nat.one_mul] at h1
      have := src.isLt; have := hwt.1; omega
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (2 * R + 2 + (d - 1 - 0)), dh, 0, 1 + row * R + dst.val + 0, wt⟩
      hlt_q rfl dh (1 + row * R + dst.val + 1) _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead, hT0])
    dsimp only at hstep
    dsimp only [wt']
    simp only [Nat.add_zero] at hstep ⊢
    rw [dif_pos hpt] at hstep
    exact hstep
  | succ k ih =>
    intro hk
    obtain ⟨wt', hwt'_cells, hrun⟩ := ih (by omega)
    refine ⟨wt', hwt'_cells, fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hsub_lt : 2 * R + 2 + (d - 1 - (k + 1)) < instrStride R := by
      dsimp only [d]; unfold instrStride; have := src.isLt; omega
    have hlt_q : pc * instrStride R + (2 * R + 2 + (d - 1 - (k + 1))) <
        prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt hsub_lt
    have hpt : 1 + row * R + dst.val + (k + 1) < T + 1 := by
      have h1 : (row + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrow
      rw [Nat.add_mul, Nat.one_mul] at h1
      have : dst.val + (k + 1) ≤ src.val := by dsimp only [d] at hk; omega
      have := src.isLt; have := hwt.1; omega
    set wks := if hk' : 1 + row * R + dst.val + (k + 1) < T + 1 then
      wt ⟨1 + row * R + dst.val + (k + 1), hk'⟩ else WorkSym.blank
    have htrans := compileTrans_at prog pc (2 * R + 2 + (d - 1 - (k + 1))) _ hpc hsub_lt
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
    have htr_eq : compileTrans prog (pc * instrStride R + (2 * R + 2 + (d - 1 - (k + 1))))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (2 * R + 2 + (d - 1 - k))⟩ := by
      rw [htrans]
      dsimp only [compileInstr, compileCopy, compileCopyBwd]
      dsimp only [d] at hk ⊢
      have hk_lt : 2 * R + 2 + (src.val - dst.val - 1 - (k + 1)) < 3 * R + 2 := by
        have := src.isLt; omega
      rw [if_neg hne, if_neg hnot_sd, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos hk_lt]
      rw [if_pos (by simp only [Nat.add_sub_cancel_left]; omega)]
      simp only [ciStepLeft, Nat.add_sub_cancel_left]; congr 1; omega
    have hwt_eq : (if hk' : 1 + row * R + dst.val + (k + 1) < T + 1 then
        Function.update wt ⟨1 + row * R + dst.val + (k + 1), hk'⟩ wks else wt) = wt := by
      rw [dif_pos hpt]
      exact Function.update_eq_self_iff.mpr (by dsimp only [wks]; rw [dif_pos hpt])
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (2 * R + 2 + (d - 1 - (k + 1))), dh, 0,
        1 + row * R + dst.val + (k + 1), wt⟩
      hlt_q rfl dh (1 + row * R + dst.val + k) _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead])
    rw [hwt_eq] at hstep
    rw [hstep, hrun rem' (by omega), show rem' - (k + 1) = rem' + 1 - (k + 1 + 1) by omega]

private lemma runVM_copyBwd_detourRight {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (src dst : Fin R) (next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.copy src dst next))
    (hlt_ds : dst.val < src.val) (dh row : ℕ) (hrow : row < cap)
    (wt : Fin (T + 1) → WorkSym) (hT : 1 + cap * R ≤ T) :
    let d := src.val - dst.val
    ∀ k : ℕ, k ≤ d - 1 → ∀ rem ≥ k + 1,
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
        (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
        ⟨pc * instrStride R + (3 * R + 2 + (d - 1 - k)), dh, 0, 1 + row * R + src.val - k, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
        (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - (k + 1))
        ⟨pc * instrStride R + (R + 2 + (src.val + 1) % R), dh, 0,
          1 + row * R + src.val + 1, wt⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hne : src ≠ dst := fun h => by subst h; exact lt_irrefl _ hlt_ds
  have hnot_sd : ¬ src.val < dst.val := by omega
  intro d k
  induction k with
  | zero =>
    intro _ rem hrem
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hsub_lt : 3 * R + 2 + (d - 1 - 0) < instrStride R := by
      dsimp only [d]; unfold instrStride; have := src.isLt; omega
    have hlt_q : pc * instrStride R + (3 * R + 2 + (d - 1 - 0)) < prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt hsub_lt
    have hpt : 1 + row * R + src.val - 0 < T + 1 := by
      have h1 : (row + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrow
      rw [Nat.add_mul, Nat.one_mul] at h1
      have := src.isLt; omega
    set wks := if hk' : 1 + row * R + src.val - 0 < T + 1 then
      wt ⟨1 + row * R + src.val - 0, hk'⟩ else WorkSym.blank
    have htrans := compileTrans_at prog pc (3 * R + 2 + (d - 1 - 0)) _ hpc hsub_lt
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
    have htr_eq : compileTrans prog (pc * instrStride R + (3 * R + 2 + (d - 1 - 0)))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * instrStride R + (R + 2 + (src.val + 1) % R)⟩ := by
      rw [htrans]
      dsimp only [compileInstr, compileCopy, compileCopyBwd]
      have hk_lt : 3 * R + 2 + (d - 1 - 0) < 4 * R + 2 := by dsimp only [d]; have := src.isLt; omega
      rw [if_neg hne, if_neg hnot_sd, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos hk_lt]
      have hdiff : 3 * R + 2 + (d - 1 - 0) - (3 * R + 2) = d - 1 := by omega
      rw [hdiff, if_neg (by dsimp only [d]; omega)]
      rfl
    have hwt_eq : (if hk' : 1 + row * R + src.val - 0 < T + 1 then
        Function.update wt ⟨1 + row * R + src.val - 0, hk'⟩ wks else wt) = wt := by
      rw [dif_pos hpt]
      exact Function.update_eq_self_iff.mpr (by dsimp only [wks]; rw [dif_pos hpt])
    have hT0 : 1 + row * R + src.val < T := by
      have h1 : (row + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrow
      rw [Nat.add_mul, Nat.one_mul] at h1
      have := src.isLt; omega
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (3 * R + 2 + (d - 1 - 0)), dh, 0, 1 + row * R + src.val - 0, wt⟩
      hlt_q rfl dh (1 + row * R + src.val + 1) _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead, hT0])
    rw [hwt_eq] at hstep; simpa using hstep
  | succ k ih =>
    intro hk rem hrem
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hsub_lt : 3 * R + 2 + (d - 1 - (k + 1)) < instrStride R := by
      dsimp only [d]; unfold instrStride; have := src.isLt; omega
    have hlt_q : pc * instrStride R + (3 * R + 2 + (d - 1 - (k + 1))) <
        prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt hsub_lt
    have hpt : 1 + row * R + src.val - (k + 1) < T + 1 := by
      have h1 : (row + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrow
      rw [Nat.add_mul, Nat.one_mul] at h1
      have := src.isLt; omega
    set wks := if hk' : 1 + row * R + src.val - (k + 1) < T + 1 then
      wt ⟨1 + row * R + src.val - (k + 1), hk'⟩ else WorkSym.blank
    have htrans := compileTrans_at prog pc (3 * R + 2 + (d - 1 - (k + 1))) _ hpc hsub_lt
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
    have htr_eq : compileTrans prog (pc * instrStride R + (3 * R + 2 + (d - 1 - (k + 1))))
        (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * instrStride R + (3 * R + 2 + (d - 1 - k))⟩ := by
      rw [htrans]
      dsimp only [compileInstr, compileCopy, compileCopyBwd]
      dsimp only [d] at hk ⊢
      have hk_lt : 3 * R + 2 + (src.val - dst.val - 1 - (k + 1)) < 4 * R + 2 := by
        have := src.isLt; omega
      rw [if_neg hne, if_neg hnot_sd, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos hk_lt]
      rw [if_pos (by simp only [Nat.add_sub_cancel_left]; omega)]
      simp only [ciStepRight, Nat.add_sub_cancel_left]; congr 1; omega
    have hwt_eq : (if hk' : 1 + row * R + src.val - (k + 1) < T + 1 then
        Function.update wt ⟨1 + row * R + src.val - (k + 1), hk'⟩ wks else wt) = wt := by
      rw [dif_pos hpt]
      exact Function.update_eq_self_iff.mpr (by dsimp only [wks]; rw [dif_pos hpt])
    have hpos_step : 1 + row * R + src.val - (k + 1) + 1 = 1 + row * R + src.val - k := by
      dsimp only [d] at hk; omega
    have hT_step : 1 + row * R + src.val - (k + 1) < T := by
      have h1 : (row + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hrow
      rw [Nat.add_mul, Nat.one_mul] at h1
      have := src.isLt; omega
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R + (3 * R + 2 + (d - 1 - (k + 1))), dh, 0,
        1 + row * R + src.val - (k + 1), wt⟩
      hlt_q rfl dh (1 + row * R + src.val - k) _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead, hT_step, hpos_step])
    rw [hwt_eq] at hstep
    dsimp only at hstep
    rw [hstep, ih (by omega) rem' (by omega),
      show rem' - (k + 1) = rem' + 1 - (k + 1 + 1) by omega]

private lemma runVM_copyBwd_phase3 {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (src dst : Fin R) (next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.copy src dst next))
    (hlt_ds : dst.val < src.val)
    (regs : Fin R → ℕ) (hregs : ∀ j : Fin R, regs j ≤ cap) (dh : ℕ) :
    let m := regs src
    let stopPos := if m < cap then 1 + m * R + src.val else 1 + cap * R
    ∀ k pos : ℕ, 1 ≤ pos → pos + k = stopPos →
      ∀ wt : Fin (T + 1) → WorkSym,
      let row := (pos - 1) / R
      let c := (pos - 1) % R
      let doneRows := if c ≤ src.val then row else row + 1
      WorkTapeCells R cap (fun row' j =>
        if j = dst then (if row' < min doneRows m then WorkSym.one else WorkSym.zero)
        else if row' < regs j then WorkSym.one else WorkSym.zero) wt →
      ∃ d ≤ k + 2 * (m - doneRows) * R + cap * R + 2, 1 ≤ d ∧
        ∃ wt' : Fin (T + 1) → WorkSym,
          WorkTapeInv R cap (Function.update regs dst m) wt' ∧
        ∀ rem ≥ d,
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
            ⟨pc * instrStride R + (R + 2 + c), dh, 0, pos, wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r)
              (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
            (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
            ⟨targetState (instrStride R) prog.length next, dh, 0, 0, wt'⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hne : src ≠ dst := fun h => by subst h; exact lt_irrefl _ hlt_ds
  have hnot_sd : ¬ src.val < dst.val := by omega
  have hret : ∀ ds wks,
      compileTrans prog (pc * instrStride R + (5 * R + 1)) ds TapeSym.leftEnd wks =
        if wks = WorkSym.blank then
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            targetState (instrStride R) prog.length next⟩
        else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * instrStride R + (5 * R + 1)⟩ := by
    intro ds wks
    rw [compileTrans_at prog pc (5 * R + 1) _ hpc (by unfold instrStride; omega)]
    have h1 : ¬ 5 * R + 1 < R + 1 := by omega
    have h2 : 5 * R ≠ R := by omega
    have h3 : ¬ 5 * R + 1 < 2 * R + 2 := by omega
    have h4 : ¬ 5 * R + 1 < 3 * R + 2 := by omega
    have h5 : ¬ 5 * R + 1 < 4 * R + 2 := by omega
    simp [compileInstr, compileCopy, compileCopyBwd, hne, hnot_sd, ciRetLeft, h1, h2, h3, h4, h5]
  have hnb : ∀ row < cap, ∀ j : Fin R,
      (if row < Function.update regs dst (regs src) j then WorkSym.one else WorkSym.zero) ≠
        WorkSym.blank := by
    intro _ _ _; split_ifs <;> decide
  intro m stopPos k
  induction k with
  | zero =>
    intro pos hpos1 hpk wt row c doneRows hwt
    have hpos : pos = stopPos := by omega
    have hinv_of : ∀ hdone : min doneRows m = m,
        WorkTapeInv R cap (Function.update regs dst m) wt := by
      intro hdone
      refine ⟨fun j => by
          by_cases hj : j = dst
          · subst hj; simp only [Function.update_self]; exact hregs src
          · simp [Function.update, hj, hregs], ?_⟩
      have hfeq : (fun row' j =>
          if j = dst then (if row' < min doneRows m then WorkSym.one else WorkSym.zero)
          else if row' < regs j then WorkSym.one else WorkSym.zero) =
          (fun row' j => if row' < Function.update regs dst m j then
            WorkSym.one else WorkSym.zero) := by
        funext row' j
        by_cases hj : j = dst
        · subst hj; simp [Function.update_self, hdone]
        · simp [Function.update, hj]
      rw [hfeq] at hwt; exact hwt
    by_cases hmc : m < cap
    · have hsp : stopPos = 1 + m * R + src.val := if_pos hmc
      have hmod : c = src.val := by
        dsimp only [c]
        rw [hpos, hsp, show 1 + m * R + src.val - 1 = m * R + src.val by omega,
          Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt src.isLt]
      have hdiv : row = m := by
        dsimp only [row]
        rw [hpos, hsp, show 1 + m * R + src.val - 1 = m * R + src.val by omega,
          Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt src.isLt, Nat.add_zero]
      have hdone : min doneRows m = m := by
        dsimp only [doneRows]; rw [hdiv, hmod, if_pos le_rfl]; exact min_self m
      have hinv' := hinv_of hdone
      have hwks : (if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank) =
          WorkSym.zero := by
        have hrw := workTapeCells_read hwt hmc src
        rw [← hsp, ← hpos, if_neg hne, if_neg (lt_irrefl m)] at hrw
        exact hrw
      have hlt_q : pc * instrStride R + (R + 2 + c) < prog.length * instrStride R :=
        compileTrans_lt prog pc _ hpc_lt (by rw [hmod]; unfold instrStride; omega)
      have htrans := compileTrans_at prog pc (R + 2 + c) _ hpc
        (by rw [hmod]; unfold instrStride; omega) (readEndmarkedTape dataBits M dh)
        TapeSym.leftEnd (if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank)
      have htr_eq : compileTrans prog (pc * instrStride R + (R + 2 + c))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
          (if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * instrStride R + (5 * R + 1)⟩ := by
        rw [htrans, hwks, hmod]
        dsimp only [compileInstr, compileCopy, compileCopyBwd]
        rw [if_neg hne, if_neg hnot_sd, if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega)]
        have hdiff : R + 2 + src.val - (R + 2) = src.val := by omega
        rw [hdiff, if_neg (by decide), if_pos rfl, if_neg (by decide)]
        rfl
      have hpt : pos < T + 1 := by
        have h1 : (m + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hmc
        rw [Nat.add_mul, Nat.one_mul] at h1; have := src.isLt; have := hwt.1; omega
      have hwt_eq : (if hk : pos < T + 1 then Function.update wt ⟨pos, hk⟩ WorkSym.zero
          else wt) = wt := by
        rw [dif_pos hpt]
        exact Function.update_eq_self_iff.mpr (by simp [hpt] at hwks; exact hwks.symm)
      have hpos_le : pos - 1 ≤ cap * R := by
        have h1 : (m + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hmc
        rw [Nat.add_mul, Nat.one_mul] at h1; have := src.isLt; omega
      refine ⟨1 + (pos - 1 + 1), ?_, by omega, wt, hinv', fun rem hrem => ?_⟩
      · have h1 : (m + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hmc
        rw [Nat.add_mul, Nat.one_mul] at h1; have := src.isLt; omega
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (R + 2 + c), dh, 0, pos, wt⟩ hlt_q rfl dh (pos - 1) _
        htr_eq.symm (by simp [stepHead]) (by simp [stepHead, hpos, hsp])
      rw [hwt_eq] at hstep; rw [hstep]
      have hrl := runVM_retLeft hR prog hr dataBits M pc (5 * R + 1) next cap hpc_lt
        (by unfold instrStride; omega) _ hnb hret dh wt hinv'.2
        (pos - 1) hpos_le rem' (by omega)
      rw [hrl, show rem' + 1 - (1 + (pos - 1 + 1)) = rem' - (pos - 1 + 1) by omega]
    · have hm_cap : m = cap := by have := hregs src; dsimp only [m]; omega
      have hsp : stopPos = 1 + cap * R := if_neg hmc
      have hmod : c = 0 := by
        dsimp only [c]; rw [hpos, hsp, Nat.add_sub_cancel_left]; exact Nat.mul_mod_left _ _
      have hdiv : row = cap := by
        dsimp only [row]; rw [hpos, hsp, Nat.add_sub_cancel_left]; exact Nat.mul_div_left _ hR
      have hdone : min doneRows m = m := by
        dsimp only [doneRows]; rw [hdiv, hmod, hm_cap, if_pos (Nat.zero_le _)]
        exact min_self cap
      have hinv' := hinv_of hdone
      have hwks := workTapeCells_read_end hwt
      have hlt_q : pc * instrStride R + (R + 2 + c) < prog.length * instrStride R :=
        compileTrans_lt prog pc _ hpc_lt (by rw [hmod]; unfold instrStride; omega)
      have htrans := compileTrans_at prog pc (R + 2 + c) _ hpc
        (by rw [hmod]; unfold instrStride; omega) (readEndmarkedTape dataBits M dh)
        TapeSym.leftEnd (if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank)
      have htr_eq : compileTrans prog (pc * instrStride R + (R + 2 + c))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd
          (if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * instrStride R + (5 * R + 1)⟩ := by
        rw [htrans, hpos, hsp, hwks, hmod]
        dsimp only [compileInstr, compileCopy, compileCopyBwd]
        rw [if_neg hne, if_neg hnot_sd, if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, if_pos rfl]
        simp [ciStepLeft]
      have hpt : pos < T + 1 := by have := hwt.1; omega
      have hwt_eq : (if hk : pos < T + 1 then Function.update wt ⟨pos, hk⟩ WorkSym.blank
          else wt) = wt := by
        rw [dif_pos hpt]
        exact Function.update_eq_self_iff.mpr
          (hinv'.2.2.2.2 ⟨pos, hpt⟩ (by change 1 + cap * R ≤ pos; rw [hpos, hsp])).symm
      refine ⟨1 + (cap * R + 1), by omega, by omega, wt, hinv', fun rem hrem => ?_⟩
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (R + 2 + c), dh, 0, pos, wt⟩ hlt_q rfl dh (cap * R) _
        htr_eq.symm (by simp [stepHead]) (by simp [stepHead, hpos, hsp])
      rw [hwt_eq] at hstep; rw [hstep]
      have hrl := runVM_retLeft hR prog hr dataBits M pc (5 * R + 1) next cap hpc_lt
        (by unfold instrStride; omega) _ hnb hret dh wt hinv'.2
        (cap * R) le_rfl rem' (by omega)
      rw [hrl, show rem' + 1 - (1 + (cap * R + 1)) = rem' - (cap * R + 1) by omega]
  | succ k ih =>
    intro pos hpos1 hpk wt row c doneRows hwt
    have hsp_le : stopPos ≤ 1 + cap * R := by
      dsimp only [stopPos]
      split_ifs with hmc
      · have h1 : (m + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hmc
        rw [Nat.add_mul, Nat.one_mul] at h1; have := src.isLt; omega
      · exact le_rfl
    have hpos_le : pos ≤ cap * R := by omega
    have hpt : pos < T + 1 := by have := hwt.1; omega
    have hc_lt : c < R := Nat.mod_lt _ hR
    have hrow_lt : row < cap := by rw [Nat.div_lt_iff_lt_mul hR]; omega
    have hpos_eq : pos = 1 + row * R + c := by
      have := Nat.div_add_mod (pos - 1) R; rw [Nat.mul_comm] at this
      dsimp only [row, c]; omega
    have hrow_m : row ≤ m := by
      dsimp only [stopPos] at hpk
      split_ifs at hpk with hmc
      · have : row * R ≤ m * R + src.val := by omega
        by_contra hgt
        have h1 : (m + 1) * R ≤ row * R := Nat.mul_le_mul_right R (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; have := src.isLt; omega
      · have : m = cap := by have := hregs src; dsimp only [m]; omega
        omega
    have hrow_c_lt : row = m → c < src.val := by
      intro hrm
      dsimp only [stopPos] at hpk
      split_ifs at hpk with hmc
      · rw [hpos_eq, hrm] at hpk; omega
      · have : m = cap := by have := hregs src; dsimp only [m]; omega
        omega
    let cFin : Fin R := ⟨c, hc_lt⟩
    set wks := if hk : pos < T + 1 then wt ⟨pos, hk⟩ else WorkSym.blank
    have hwks_nb : wks ≠ WorkSym.blank := by
      have hr := workTapeCells_read hwt hrow_lt cFin
      dsimp only [cFin] at hr
      rw [← hpos_eq] at hr
      change wks = _ at hr
      rw [hr]; split_ifs <;> decide
    have hlt_q : pc * instrStride R + (R + 2 + c) < prog.length * instrStride R :=
      compileTrans_lt prog pc _ hpc_lt (by unfold instrStride; omega)
    have htrans := compileTrans_at prog pc (R + 2 + c) _ hpc (by unfold instrStride; omega)
      (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks
    by_cases hcs : c = src.val
    · have hrow_lt_m : row < m := by
        by_contra hge
        have hrm : row = m := by omega
        exact absurd hcs (Nat.ne_of_lt (hrow_c_lt hrm))
      have hdone_cur : doneRows = row := by dsimp only [doneRows]; rw [if_pos (by omega)]
      have hwks_1 : wks = WorkSym.one := by
        have hr := workTapeCells_read hwt hrow_lt src
        rw [← hcs, ← hpos_eq] at hr
        change wks = _ at hr
        have hrow_lt_r : row < regs src := hrow_lt_m
        rw [hr, if_neg hne, if_pos hrow_lt_r]
      let d := src.val - dst.val
      have hd_pos : 1 ≤ d := by dsimp only [d]; omega
      have htr_det : compileTrans prog (pc * instrStride R + (R + 2 + c))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * instrStride R + (2 * R + 2)⟩ := by
        rw [htrans]
        dsimp only [compileInstr, compileCopy, compileCopyBwd]
        rw [if_neg hne, if_neg hnot_sd, if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
          if_neg hwks_nb, if_pos hcs, if_pos hwks_1]
        rfl
      have hwt_eq : (if hk : pos < T + 1 then Function.update wt ⟨pos, hk⟩ wks else wt) = wt :=
        by rw [dif_pos hpt]; exact Function.update_eq_self_iff.mpr (by simp [wks, hpt])
      have hrun_dl_all := runVM_copyBwd_detourLeft hR prog hr dataBits M pc
        src dst next cap hpc hlt_ds regs dh row doneRows hrow_lt hdone_cur hrow_lt_m wt hwt
      obtain ⟨wt1, hwt1_cells, hdl⟩ := hrun_dl_all (d - 1) le_rfl
      have hdr := runVM_copyBwd_detourRight hR prog hr dataBits M pc src dst next cap hpc
        hlt_ds dh row hrow_lt wt1 hwt1_cells.1 (d - 1) le_rfl
      have hdone_next : (if (pos + 1 - 1) % R ≤ src.val then (pos + 1 - 1) / R else
          (pos + 1 - 1) / R + 1) = row + 1 := by
        by_cases hc1 : src.val + 1 < R
        · have h1 : pos + 1 - 1 = row * R + (src.val + 1) := by omega
          rw [h1, Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt hc1, Nat.add_zero,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hc1, if_neg (by omega)]
        · have h1 : pos + 1 - 1 = (row + 1) * R := by rw [Nat.add_mul, Nat.one_mul]; omega
          rw [h1, Nat.mul_div_cancel _ hR, Nat.mul_mod_left, if_pos (Nat.zero_le _)]
      have hwt1_next : WorkTapeCells R cap (fun row' j =>
          if j = dst then (if row' < min (if (pos + 1 - 1) % R ≤ src.val then (pos + 1 - 1) / R
            else (pos + 1 - 1) / R + 1) m then WorkSym.one else WorkSym.zero)
          else if row' < regs j then WorkSym.one else WorkSym.zero) wt1 := by
        rw [hdone_next]; exact hwt1_cells
      obtain ⟨d_tail, hd_tail1, hd_tail2, wt', hinv', hrun_tail⟩ :=
        ih (pos + 1) (by omega) (by omega) wt1 hwt1_next
      rw [hdone_next] at hd_tail1
      refine ⟨1 + (d - 1 + 1) + (d - 1 + 1) + d_tail, ?_, by omega, wt', hinv',
        fun rem hrem => ?_⟩
      · have hm_drop : 2 * (m - doneRows) * R = 2 * (m - (row + 1)) * R + 2 * R := by
          rw [hdone_cur, show m - row = m - (row + 1) + 1 by omega]
          ring
        have hd_lt_R : d ≤ R - 1 := by dsimp only [d]; have := src.isLt; omega
        omega
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (R + 2 + c), dh, 0, pos, wt⟩ hlt_q rfl dh (pos - 1) _
        htr_det.symm (by simp [stepHead]) (by simp [stepHead]; omega)
      rw [hwt_eq] at hstep
      have hpos_dl : 1 + row * R + dst.val + (d - 1) = pos - 1 := by
        dsimp only [d]; rw [hpos_eq, hcs]; omega
      have hpos_dr : 1 + row * R + src.val - (d - 1) = 1 + row * R + dst.val + 1 := by
        dsimp only [d]; omega
      have hpos_end : 1 + row * R + src.val + 1 = pos + 1 := by rw [hpos_eq, hcs]
      rw [hstep, show 2 * R + 2 = 2 * R + 2 + (d - 1 - (d - 1)) by omega, ← hpos_dl,
        hdl rem' (by omega), show 3 * R + 2 = 3 * R + 2 + (d - 1 - (d - 1)) by omega, ← hpos_dr,
        hdr (rem' - (d - 1 + 1)) (by omega), hpos_end,
        show (src.val + 1) % R = (pos + 1 - 1) % R by rw [← hcs, pos_next_mod hpos1],
        hrun_tail (rem' - (d - 1 + 1) - (d - 1 + 1)) (by omega),
        show rem' + 1 - (1 + (d - 1 + 1) + (d - 1 + 1) + d_tail) =
          rem' - (d - 1 + 1) - (d - 1 + 1) - d_tail by omega]
    · have hdone_next : (if (pos + 1 - 1) % R ≤ src.val then (pos + 1 - 1) / R else
          (pos + 1 - 1) / R + 1) = doneRows := by
        dsimp only [doneRows]
        by_cases hc1 : c + 1 < R
        · have h1 : pos + 1 - 1 = row * R + (c + 1) := by omega
          rw [h1, Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt hc1, Nat.add_zero,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hc1]
          have hiff : c + 1 ≤ src.val ↔ c ≤ src.val := by omega
          simp only [hiff, Nat.add_zero]
        · have h1 : pos + 1 - 1 = (row + 1) * R := by rw [Nat.add_mul, Nat.one_mul]; omega
          rw [h1, Nat.mul_div_cancel _ hR, Nat.mul_mod_left, if_pos (Nat.zero_le _)]
          have hnot : ¬ c ≤ src.val := by have := src.isLt; omega
          rw [if_neg hnot]
      have htr_step : compileTrans prog (pc * instrStride R + (R + 2 + c))
          (readEndmarkedTape dataBits M dh) TapeSym.leftEnd wks =
          ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right,
            pc * instrStride R + (R + 2 + (pos + 1 - 1) % R)⟩ := by
        rw [htrans]
        dsimp only [compileInstr, compileCopy, compileCopyBwd]
        rw [if_neg hne, if_neg hnot_sd, if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
          if_neg hwks_nb, if_neg hcs]
        have hmod_next : (c + 1) % R = (pos + 1 - 1) % R := (pos_next_mod hpos1).symm
        simp only [ciStepRight, Nat.add_sub_cancel_right, hmod_next]
      have hwt_eq : (if hk : pos < T + 1 then Function.update wt ⟨pos, hk⟩ wks else wt) = wt :=
        by rw [dif_pos hpt]; exact Function.update_eq_self_iff.mpr (by simp [wks, hpt])
      have hwt_next : WorkTapeCells R cap (fun row' j =>
          if j = dst then (if row' < min (if (pos + 1 - 1) % R ≤ src.val then (pos + 1 - 1) / R
            else (pos + 1 - 1) / R + 1) m then WorkSym.one else WorkSym.zero)
          else if row' < regs j then WorkSym.one else WorkSym.zero) wt := by
        rw [hdone_next]; exact hwt
      obtain ⟨d_tail, hd_tail1, hd_tail2, wt', hinv', hrun_tail⟩ :=
        ih (pos + 1) (by omega) (by omega) wt hwt_next
      rw [hdone_next] at hd_tail1
      refine ⟨1 + d_tail, by omega, by omega, wt', hinv', fun rem hrem => ?_⟩
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R + (R + 2 + c), dh, 0, pos, wt⟩ hlt_q rfl dh (pos + 1) _
        htr_step.symm (by simp [stepHead]) (by simp [stepHead]; have := hwt.1; omega)
      rw [hwt_eq] at hstep
      rw [hstep, hrun_tail rem' (by omega), show rem' + 1 - (1 + d_tail) = rem' - d_tail by omega]

theorem runVM_copy {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M pc : ℕ) (src dst : Fin R) (next cap : ℕ)
    (hpc : prog[pc]? = some (RegInstr.copy src dst next))
    (regs : Fin R → ℕ) (dh : ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WorkTapeInv R cap regs wt) :
    ∃ d ≤ 6 * cap * R + 5, 1 ≤ d ∧
      ∃ wt' : Fin (T + 1) → WorkSym,
        WorkTapeInv R cap (Function.update regs dst (regs src)) wt' ∧
      ∀ rem ≥ d,
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
          (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
          ⟨pc * instrStride R, dh, 0, 0, wt⟩ =
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
          (prog.length * instrStride R) dataBits M (fun _ => false) 0 (rem - d)
          ⟨targetState (instrStride R) prog.length next, dh, 0, 0, wt'⟩ := by
  have hpc_lt : pc < prog.length := (List.getElem?_eq_some_iff.mp hpc).1
  have hlt_q : pc * instrStride R < prog.length * instrStride R := by
    simpa using compileTrans_lt prog pc 0 hpc_lt (by unfold instrStride; omega)
  have hwks := workTapeCells_read_zero hinv.2
  have htrans := compileTrans_at prog pc 0 _ hpc (by unfold instrStride; omega)
    (readEndmarkedTape dataBits M dh) TapeSym.leftEnd WorkSym.blank
  have hwt_eq : (if hk : 0 < T + 1 then Function.update wt ⟨0, hk⟩ WorkSym.blank else wt) = wt :=
    by rw [dif_pos (Nat.zero_lt_succ T)]; exact Function.update_eq_self_iff.mpr hinv.2.2.1.symm
  by_cases hsd : src = dst
  · subst hsd
    have htr_eq : compileTrans prog (pc * instrStride R) (readEndmarkedTape dataBits M dh)
        TapeSym.leftEnd (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
        ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          targetState (instrStride R) prog.length next⟩ := by
      rw [hwks]; have ht := htrans; rw [Nat.add_zero] at ht; rw [ht]
      simp [compileInstr, compileCopy]
    have hinv' : WorkTapeInv R cap (Function.update regs src (regs src)) wt := by
      simpa [Function.update_eq_self] using hinv
    refine ⟨1, by omega, by omega, wt, hinv', fun rem hrem => ?_⟩
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
      ⟨pc * instrStride R, dh, 0, 0, wt⟩ hlt_q rfl dh 0 _ htr_eq.symm
      (by simp [stepHead]) (by simp [stepHead])
    rw [hwt_eq] at hstep; simpa using hstep
  · by_cases hlt : src.val < dst.val
    · have htr_eq : compileTrans prog (pc * instrStride R) (readEndmarkedTape dataBits M dh)
          TapeSym.leftEnd (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right,
            pc * instrStride R + 1⟩ := by
        rw [hwks]; have ht := htrans; rw [Nat.add_zero] at ht; rw [ht]
        simp [compileInstr, compileCopy, compileCopyFwd, hsd, hlt, ciStepRight]
      have hwt0 : WorkTapeCells R cap (fun row' j =>
          if j = dst ∧ 1 + row' * R + j.val < 1 then
            (if row' < regs src then WorkSym.one else WorkSym.zero)
          else if row' < regs j then WorkSym.one else WorkSym.zero) wt := by
        simpa using hinv.2
      obtain ⟨d, hd1, hd2, wt', hinv', hrun⟩ := runVM_copyFwd_scan hR prog hr dataBits M pc src dst
        next cap hpc hlt regs hinv.1 dh (cap * R) 1 le_rfl (by omega) wt hwt0
      have hzero_c : (1 - 1) % R = 0 := by simp
      have hzero_carry : (decide (src.val < 0 ∧ 0 ≤ dst.val) && decide (0 < regs src)) = false :=
        by simp
      rw [show (1 - 1) / R = 0 by simp, hzero_c, hzero_carry] at hrun
      refine ⟨1 + d, ?_, by omega, wt', hinv', fun rem hrem => ?_⟩
      · have hmul6 : 6 * cap * R = 6 * (cap * R) := by ring
        omega
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R, dh, 0, 0, wt⟩ hlt_q rfl dh 1 _ htr_eq.symm
        (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
      rw [hwt_eq] at hstep
      rw [hstep]
      dsimp only
      rw [show pc * instrStride R + 1 =
          pc * instrStride R + (1 + (if false = true then R else 0) + 0) by simp,
        hrun rem' (by omega), show rem' + 1 - (1 + d) = rem' - d by omega]
    · have hlt_ds : dst.val < src.val := by
        have : src.val ≠ dst.val := fun h => hsd (Fin.ext h)
        omega
      have htr_eq : compileTrans prog (pc * instrStride R) (readEndmarkedTape dataBits M dh)
          TapeSym.leftEnd (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
          ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right,
            pc * instrStride R + 1⟩ := by
        rw [hwks]; have ht := htrans; rw [Nat.add_zero] at ht; rw [ht]
        simp [compileInstr, compileCopy, compileCopyBwd, hsd, hlt, ciStepRight]
      have hwt0 : WorkTapeCells R cap (fun row' j =>
          if j = dst ∧ 1 + row' * R + j.val < 1 then WorkSym.zero
          else if row' < regs j then WorkSym.one else WorkSym.zero) wt := by
        simpa using hinv.2
      obtain ⟨d1, hd1_le, hd1_pos, wt1, hwt1, hrun1⟩ :=
        runVM_copyBwd_phase1 hR prog hr dataBits M pc src dst next cap hpc hlt_ds regs hinv.1 dh
          (cap * R) 1 le_rfl (by omega) wt hwt0
      have hnb1 : ∀ row < cap, ∀ j : Fin R,
          (if j = dst then WorkSym.zero else if row < regs j then WorkSym.one else WorkSym.zero) ≠
            WorkSym.blank := by
        intro _ _ j; by_cases hj : j = dst <;> simp only [hj, ↓reduceIte] <;>
          first | decide | (split_ifs <;> decide)
      have hrun2 := runVM_copyBwd_phase2 hR prog hr dataBits M pc src dst next cap hpc hlt_ds
        _ hnb1 dh wt1 hwt1 (cap * R) le_rfl
      let m := regs src
      let stopPos := if m < cap then 1 + m * R + src.val else 1 + cap * R
      have hsp1 : 1 ≤ stopPos := by dsimp only [stopPos]; split_ifs <;> omega
      have hsp_le : stopPos ≤ 1 + cap * R := by
        dsimp only [stopPos]
        split_ifs with hmc
        · have h1 : (m + 1) * R ≤ cap * R := Nat.mul_le_mul_right R hmc
          rw [Nat.add_mul, Nat.one_mul] at h1; have := src.isLt; omega
        · exact le_rfl
      have hwt1_p3 : WorkTapeCells R cap (fun row' j =>
          if j = dst then (if row' < min (if (1 - 1) % R ≤ src.val then (1 - 1) / R
            else (1 - 1) / R + 1) m then WorkSym.one else WorkSym.zero)
          else if row' < regs j then WorkSym.one else WorkSym.zero) wt1 := by
        have hmin0 : min (if (1 - 1) % R ≤ src.val then (1 - 1) / R else (1 - 1) / R + 1) m = 0 :=
          by simp
        rw [hmin0]; simpa using hwt1
      obtain ⟨d3, hd3_le, hd3_pos, wt', hinv', hrun3⟩ :=
        runVM_copyBwd_phase3 hR prog hr dataBits M pc src dst next cap hpc hlt_ds regs hinv.1 dh
          (stopPos - 1) 1 le_rfl (Nat.add_sub_of_le hsp1) wt1 hwt1_p3
      have hm_le_cap : m ≤ cap := hinv.1 src
      have hmin0 : (if (1 - 1) % R ≤ src.val then (1 - 1) / R else (1 - 1) / R + 1) = 0 := by simp
      rw [hmin0, Nat.sub_zero] at hd3_le
      have hd3_tight : d3 ≤ 4 * (cap * R) + 2 := by
        have h1 : 2 * regs src * R ≤ 2 * (cap * R) := by
          have := hinv.1 src
          nlinarith
        have h2 : stopPos - 1 ≤ cap * R := by omega
        nlinarith
      refine ⟨1 + d1 + (cap * R + 1) + d3, ?_, by omega, wt', hinv', fun rem hrem => ?_⟩
      · have hmul6 : 6 * cap * R = 6 * (cap * R) := by ring
        omega
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
        ⟨pc * instrStride R, dh, 0, 0, wt⟩ hlt_q rfl dh 1 _ htr_eq.symm
        (by simp [stepHead]) (by simp [stepHead]; have := hinv.2.1; omega)
      rw [hwt_eq] at hstep
      rw [hstep, show pc * instrStride R + 1 = pc * instrStride R + (1 + (1 - 1) % R) by simp,
        hrun1 rem' (by omega), hrun2 (rem' - d1) (by omega),
        show R + 2 = R + 2 + (1 - 1) % R by simp,
        hrun3 (rem' - d1 - (cap * R + 1)) (by omega),
        show rem' + 1 - (1 + d1 + (cap * R + 1) + d3) =
          rem' - d1 - (cap * R + 1) - d3 by omega]

/-- Witness-tape irrelevance for compiled `RegInstr R` programs starting with `witHead = 0`. -/
theorem runVM_compileTrans_wit_irrel {r T R : ℕ} (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ) :
    ∀ (rem : ℕ) (cfg : VMConfig T), cfg.witHead = 0 →
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
        (prog.length * instrStride R) dataBits M witBits wLen rem cfg =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
        (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem cfg := by
  intro rem
  induction rem with
  | zero =>
    intro cfg _
    unfold runVM
    split_ifs <;> rfl
  | succ rem ih =>
    intro cfg hwh
    set v := prog.length * instrStride R
    set p := progFromList (r := r) (encodeProgList v (compileTrans prog))
    by_cases hv : cfg.state = v
    · unfold runVM; simp [hv]
    by_cases hv1 : cfg.state = v + 1
    · unfold runVM; simp [hv1]
    by_cases hlt : cfg.state < v
    · unfold runVM
      simp only [hv, ↓reduceIte, hv1, hlt]
      set ds := readEndmarkedTape dataBits M cfg.dataHead
      set wks := if hk : cfg.workHead < T + 1 then cfg.workTape ⟨cfg.workHead, hk⟩
        else WorkSym.blank
      have hws1 : readEndmarkedTape witBits wLen cfg.witHead = TapeSym.leftEnd := by
        simp [readEndmarkedTape, hwh]
      have hws2 : readEndmarkedTape (fun _ => false) 0 cfg.witHead = TapeSym.leftEnd := by
        simp [readEndmarkedTape, hwh]
      have hread1 := readTransEntry_encodeProg (r := r) v cfg.state hlt (compileTrans prog)
        (fun q' _ ds' ws' wks' => compileTrans_nextState_lt prog q' ds' ws' wks') hr ds
        (readEndmarkedTape witBits wLen cfg.witHead) wks
      have hread2 := readTransEntry_encodeProg (r := r) v cfg.state hlt (compileTrans prog)
        (fun q' _ ds' ws' wks' => compileTrans_nextState_lt prog q' ds' ws' wks') hr ds
        (readEndmarkedTape (fun _ => false) 0 cfg.witHead) wks
      change (match readTransEntry p v cfg.state ds
          (readEndmarkedTape witBits wLen cfg.witHead) wks
          with | none => false | some tr => _) =
        (match readTransEntry p v cfg.state ds
          (readEndmarkedTape (fun _ => false) 0 cfg.witHead) wks
          with | none => false | some tr => _)
      rw [hread1, hread2, hws1, hws2]
      have hwit : (compileTrans prog cfg.state ds TapeSym.leftEnd wks).moveWit = TapeMove.stay :=
        (compileTrans_wit_indep prog cfg.state ds TapeSym.leftEnd TapeSym.leftEnd wks).2
      have hsh1 : stepHead cfg.witHead (wLen + 1) TapeMove.stay = some 0 := by
        simp [stepHead, hwh]
      have hsh2 : stepHead cfg.witHead (0 + 1) TapeMove.stay = some 0 := by
        simp [stepHead, hwh]
      dsimp only
      rw [hwit, hsh1, hsh2]
      cases stepHead cfg.dataHead (M + 1)
          (compileTrans prog cfg.state ds TapeSym.leftEnd wks).moveData
      · rfl
      · cases stepHead cfg.workHead T
            (compileTrans prog cfg.state ds TapeSym.leftEnd wks).moveWork
        · rfl
        · exact ih _ rfl
    · unfold runVM; simp [hv, hv1, hlt]

/-- Uniform per-instruction TM step bound for `compileTrans`. -/
def stepBound (maxCap R M : ℕ) : ℕ :=
  6 * (maxCap + 1) * R + M + 6

/-- Exact bounded execution of `RegInstr R`, enforcing `cap ≤ maxCap` and distinguishing clean
halting (`some b`) from fuel/capacity exhaustion (`none`). -/
def execRegExact {R : ℕ} (prog : List (RegInstr R)) (dataBits : ℕ → Bool) (M maxCap : ℕ) :
    ℕ → RegState R → Option Bool
  | 0, _ => none
  | fuel + 1, st =>
    match stepRegInstr prog dataBits M st with
    | Sum.inl b => some b
    | Sum.inr st' =>
      if st'.cap ≤ maxCap then execRegExact prog dataBits M maxCap fuel st' else none

theorem execRegExact_to_execRegProg {R : ℕ} (prog : List (RegInstr R)) (dataBits : ℕ → Bool)
    (M maxCap : ℕ) :
    ∀ (fuel : ℕ) (st : RegState R) (b : Bool),
      execRegExact prog dataBits M maxCap fuel st = some b →
      execRegProg prog dataBits M fuel st = b := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [execRegExact] at h
  | succ fuel ih =>
    intro st b h
    unfold execRegExact at h
    unfold execRegProg
    cases hs : stepRegInstr prog dataBits M st with
    | inl res =>
      rw [hs] at h; cases h; rfl
    | inr st' =>
      rw [hs] at h
      dsimp only at h
      split_ifs at h with hcap
      exact ih st' b h

/-- Whenever `execRegExact` halts with `some b` within `fuel` steps and `st.cap ≤ maxCap`, the
compiled TM `runVM` returns `b` within `fuel * stepBound maxCap R M` steps. -/
theorem execRegExact_to_runVM {r T R : ℕ} (hR : 1 ≤ R) (prog : List (RegInstr R))
    (hr : progTotalBits (prog.length * instrStride R) ≤ r)
    (dataBits : ℕ → Bool) (M maxCap : ℕ) (hcap_T : 1 + maxCap * R ≤ T) :
    ∀ (fuel : ℕ) (st : RegState R) (wt : Fin (T + 1) → WorkSym) (b : Bool),
      st.cap ≤ maxCap → st.dataHead ≤ M + 1 → WorkTapeInv R st.cap st.regs wt →
      execRegExact prog dataBits M maxCap fuel st = some b →
      ∀ rem ≥ fuel * stepBound maxCap R M,
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * instrStride R) (compileTrans prog)))
          (prog.length * instrStride R) dataBits M (fun _ => false) 0 rem
          ⟨targetState (instrStride R) prog.length st.pc, st.dataHead, 0, 0, wt⟩ = b := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [execRegExact] at h
  | succ fuel ih =>
    intro st wt b hcap hdh hinv hex rem hrem
    have hrem_sb : stepBound maxCap R M ≤ rem := by
      have : 1 * stepBound maxCap R M ≤ (fuel + 1) * stepBound maxCap R M :=
        Nat.mul_le_mul_right _ (Nat.succ_pos _)
      omega
    have hsb_next : ∀ d ≤ stepBound maxCap R M, fuel * stepBound maxCap R M ≤ rem - d := by
      intro d hd
      rw [Nat.add_mul, Nat.one_mul] at hrem
      omega
    unfold execRegExact at hex
    cases hget : prog[st.pc]? with
    | none =>
      have hpc_ge : ¬ st.pc < prog.length := by
        intro hlt; exact absurd ((List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩).symm.trans hget)
          (by simp)
      have hs : stepRegInstr prog dataBits M st = Sum.inl false := by simp [stepRegInstr, hget]
      rw [hs] at hex; cases hex
      have htg : targetState (instrStride R) prog.length st.pc = prog.length * instrStride R + 1 :=
        by simp [targetState, hpc_ge]
      rw [htg, runVM_reject]
    | some ins =>
      have hpc_lt : st.pc < prog.length := (List.getElem?_eq_some_iff.mp hget).1
      have htg_eq : targetState (instrStride R) prog.length st.pc = st.pc * instrStride R :=
        if_pos hpc_lt
      rw [htg_eq]
      cases ins with
      | allocRow next =>
        have hs : stepRegInstr prog dataBits M st =
            Sum.inr ⟨next, st.cap + 1, st.regs, st.dataHead⟩ := by simp [stepRegInstr, hget]
        rw [hs] at hex; dsimp only at hex
        split_ifs at hex with hcap'
        have h1cap : 1 + (st.cap + 1) * R ≤ T := by
          have : (st.cap + 1) * R ≤ maxCap * R := Nat.mul_le_mul_right R hcap'
          omega
        obtain ⟨d, hd1, _, wt', hinv', hrun⟩ :=
          runVM_allocRow hR prog hr dataBits M st.pc next st.cap hget st.regs st.dataHead wt
            hinv h1cap
        have hd_sb : d ≤ stepBound maxCap R M := by
          have : 2 * (st.cap + 1) * R ≤ 6 * (maxCap + 1) * R :=
            Nat.mul_le_mul_right R (by omega)
          unfold stepBound; omega
        rw [hrun rem (by omega)]
        exact ih ⟨next, st.cap + 1, st.regs, st.dataHead⟩ wt' b hcap' hdh hinv' hex
          (rem - d) (hsb_next d hd_sb)
      | clear r next =>
        have hs : stepRegInstr prog dataBits M st =
            Sum.inr ⟨next, st.cap, Function.update st.regs r 0, st.dataHead⟩ := by
          simp [stepRegInstr, hget]
        rw [hs] at hex; dsimp only at hex; rw [if_pos hcap] at hex
        obtain ⟨d, hd1, _, wt', hinv', hrun⟩ :=
          runVM_clear hR prog hr dataBits M st.pc r next st.cap hget st.regs st.dataHead wt hinv
        have hd_sb : d ≤ stepBound maxCap R M := by
          have : 2 * st.cap * R ≤ 6 * (maxCap + 1) * R := Nat.mul_le_mul_right R (by omega)
          unfold stepBound; omega
        rw [hrun rem (by omega)]
        exact ih ⟨next, st.cap, Function.update st.regs r 0, st.dataHead⟩ wt' b hcap hdh hinv' hex
          (rem - d) (hsb_next d hd_sb)
      | inc r next =>
        have hrun_inc :=
          runVM_inc hR prog hr dataBits M st.pc r next st.cap hget st.regs st.dataHead wt hinv
        by_cases hrc : st.regs r < st.cap
        · rw [if_pos hrc] at hrun_inc
          have hs : stepRegInstr prog dataBits M st =
              Sum.inr ⟨next, st.cap, Function.update st.regs r (st.regs r + 1), st.dataHead⟩ :=
            by simp [stepRegInstr, hget, hrc]
          rw [hs] at hex; dsimp only at hex; rw [if_pos hcap] at hex
          obtain ⟨d, hd1, _, wt', hinv', hrun⟩ := hrun_inc
          have hd_sb : d ≤ stepBound maxCap R M := by
            have : 2 * st.cap * R ≤ 6 * (maxCap + 1) * R := Nat.mul_le_mul_right R (by omega)
            unfold stepBound; omega
          rw [hrun rem (by omega)]
          exact ih ⟨next, st.cap, Function.update st.regs r (st.regs r + 1), st.dataHead⟩ wt' b
            hcap hdh hinv' hex (rem - d) (hsb_next d hd_sb)
        · rw [if_neg hrc] at hrun_inc
          have hs : stepRegInstr prog dataBits M st = Sum.inl false := by
            simp [stepRegInstr, hget, hrc]
          rw [hs] at hex; cases hex
          have hrem_inc : st.cap * R + 2 ≤ rem := by
            have : st.cap * R ≤ 6 * (maxCap + 1) * R := Nat.mul_le_mul_right R (by omega)
            unfold stepBound at hrem_sb; omega
          exact hrun_inc rem hrem_inc
      | dec r onZero next =>
        have hrun_dec :=
          runVM_dec hR prog hr dataBits M st.pc r onZero next st.cap hget st.regs st.dataHead wt
            hinv
        by_cases hr0 : st.regs r = 0
        · rw [if_pos hr0] at hrun_dec
          have hs : stepRegInstr prog dataBits M st =
              Sum.inr ⟨onZero, st.cap, st.regs, st.dataHead⟩ := by
            simp [stepRegInstr, hget, hr0]
          rw [hs] at hex; dsimp only at hex; rw [if_pos hcap] at hex
          obtain ⟨d, hd1, _, hrun⟩ := hrun_dec
          have hd_sb : d ≤ stepBound maxCap R M := by
            have : st.cap * R + R ≤ 6 * (maxCap + 1) * R := by
              have h1 : (st.cap + 1) * R ≤ 6 * (maxCap + 1) * R :=
                Nat.mul_le_mul_right R (by omega)
              rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
            unfold stepBound; omega
          rw [hrun rem (by omega)]
          exact ih ⟨onZero, st.cap, st.regs, st.dataHead⟩ wt b hcap hdh hinv hex
            (rem - d) (hsb_next d hd_sb)
        · rw [if_neg hr0] at hrun_dec
          have hs : stepRegInstr prog dataBits M st =
              Sum.inr ⟨next, st.cap, Function.update st.regs r (st.regs r - 1), st.dataHead⟩ :=
            by simp [stepRegInstr, hget, hr0]
          rw [hs] at hex; dsimp only at hex; rw [if_pos hcap] at hex
          obtain ⟨d, hd1, _, wt', hinv', hrun⟩ := hrun_dec
          have hd_sb : d ≤ stepBound maxCap R M := by
            have h1 : st.cap * R ≤ maxCap * R := Nat.mul_le_mul_right R hcap
            have h2 : 2 * st.cap * R + 2 * R ≤ 6 * (maxCap + 1) * R := by nlinarith
            unfold stepBound; omega
          rw [hrun rem (by omega)]
          exact ih ⟨next, st.cap, Function.update st.regs r (st.regs r - 1), st.dataHead⟩ wt' b
            hcap hdh hinv' hex (rem - d) (hsb_next d hd_sb)
      | cmpLt r₁ r₂ onLt onGe =>
        have hs : stepRegInstr prog dataBits M st =
            Sum.inr ⟨if st.regs r₁ < st.regs r₂ then onLt else onGe, st.cap, st.regs,
              st.dataHead⟩ := by simp [stepRegInstr, hget]
        rw [hs] at hex; dsimp only at hex; rw [if_pos hcap] at hex
        obtain ⟨d, hd1, _, hrun⟩ :=
          runVM_cmpLt hR prog hr dataBits M st.pc r₁ r₂ onLt onGe st.cap hget st.regs st.dataHead
            wt hinv
        have hd_sb : d ≤ stepBound maxCap R M := by
          have h1 : st.cap * R ≤ maxCap * R := Nat.mul_le_mul_right R hcap
          have h2 : 2 * st.cap * R + R ≤ 6 * (maxCap + 1) * R := by nlinarith
          unfold stepBound; omega
        rw [hrun rem (by omega)]
        exact ih ⟨if st.regs r₁ < st.regs r₂ then onLt else onGe, st.cap, st.regs, st.dataHead⟩
          wt b hcap hdh hinv hex (rem - d) (hsb_next d hd_sb)
      | copy src dst next =>
        have hs : stepRegInstr prog dataBits M st =
            Sum.inr ⟨next, st.cap, Function.update st.regs dst (st.regs src), st.dataHead⟩ := by
          simp [stepRegInstr, hget]
        rw [hs] at hex; dsimp only at hex; rw [if_pos hcap] at hex
        obtain ⟨d, hd1, _, wt', hinv', hrun⟩ :=
          runVM_copy hR prog hr dataBits M st.pc src dst next st.cap hget st.regs st.dataHead wt
            hinv
        have hd_sb : d ≤ stepBound maxCap R M := by
          have : 6 * st.cap * R ≤ 6 * (maxCap + 1) * R := Nat.mul_le_mul_right R (by omega)
          unfold stepBound; omega
        rw [hrun rem (by omega)]
        exact ih ⟨next, st.cap, Function.update st.regs dst (st.regs src), st.dataHead⟩ wt' b
          hcap hdh hinv' hex (rem - d) (hsb_next d hd_sb)
      | dataReset next =>
        have hs : stepRegInstr prog dataBits M st =
            Sum.inr ⟨next, st.cap, st.regs, 1⟩ := by simp [stepRegInstr, hget]
        rw [hs] at hex; dsimp only at hex; rw [if_pos hcap] at hex
        obtain ⟨d, hd1, _, hrun⟩ :=
          runVM_dataReset prog hr dataBits M st.pc next st.cap hget st.regs st.dataHead hdh wt hinv
        have hd_sb : d ≤ stepBound maxCap R M := by unfold stepBound; omega
        rw [hrun rem (by omega)]
        exact ih ⟨next, st.cap, st.regs, 1⟩ wt b hcap (by dsimp only; omega) hinv hex
          (rem - d) (hsb_next d hd_sb)
      | dataStep onZero onOne onOOB =>
        have hstep_ds :=
          runVM_dataStep prog hr dataBits M st.pc onZero onOne onOOB st.cap hget st.regs st.dataHead
            hdh wt hinv rem (by unfold stepBound at hrem_sb; omega)
        by_cases h0 : st.dataHead = 0
        · have hs : stepRegInstr prog dataBits M st = Sum.inl false := by
            simp [stepRegInstr, hget, h0]
          rw [hs] at hex; cases hex
          rw [hstep_ds, if_pos h0]
        · by_cases hM : st.dataHead ≤ M
          · have hs : stepRegInstr prog dataBits M st =
                Sum.inr ⟨if dataBits (st.dataHead - 1) then onOne else onZero, st.cap, st.regs,
                  st.dataHead + 1⟩ := by simp [stepRegInstr, hget, h0, hM]
            rw [hs] at hex; dsimp only at hex; rw [if_pos hcap] at hex
            rw [hstep_ds, if_neg h0, if_pos hM]
            have hd_sb : 1 ≤ stepBound maxCap R M := by unfold stepBound; omega
            exact ih ⟨if dataBits (st.dataHead - 1) then onOne else onZero, st.cap, st.regs,
              st.dataHead + 1⟩ wt b hcap (by dsimp only; omega) hinv hex
              (rem - 1) (hsb_next 1 hd_sb)
          · have hs : stepRegInstr prog dataBits M st =
                Sum.inr ⟨onOOB, st.cap, st.regs, st.dataHead⟩ := by
              simp [stepRegInstr, hget, h0, hM]
            rw [hs] at hex; dsimp only at hex; rw [if_pos hcap] at hex
            rw [hstep_ds, if_neg h0, if_neg hM]
            have hd_sb : 1 ≤ stepBound maxCap R M := by unfold stepBound; omega
            exact ih ⟨onOOB, st.cap, st.regs, st.dataHead⟩ wt b hcap hdh hinv hex
              (rem - 1) (hsb_next 1 hd_sb)
      | accept =>
        have hs : stepRegInstr prog dataBits M st = Sum.inl true := by simp [stepRegInstr, hget]
        rw [hs] at hex; cases hex
        obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 :=
          ⟨rem - 1, by unfold stepBound at hrem_sb; omega⟩
        have hlt_q : st.pc * instrStride R < prog.length * instrStride R := by
          simpa using compileTrans_lt prog st.pc 0 hpc_lt (by unfold instrStride; omega)
        have hwt0 := workTapeCells_read_zero hinv.2
        have htrans := compileTrans_at prog st.pc 0 _ hget (by unfold instrStride; omega)
          (readEndmarkedTape dataBits M st.dataHead) TapeSym.leftEnd WorkSym.blank
        have htr : compileTrans prog (st.pc * instrStride R)
            (readEndmarkedTape dataBits M st.dataHead) TapeSym.leftEnd
            (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
            ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
              prog.length * instrStride R⟩ := by
          rw [hwt0]; have ht := htrans; rw [Nat.add_zero] at ht; rw [ht]; rfl
        have hwt_eq : (if hk : 0 < T + 1 then Function.update wt ⟨0, hk⟩ WorkSym.blank else wt) =
            wt := by
          rw [dif_pos (Nat.zero_lt_succ T)]; exact Function.update_eq_self_iff.mpr hinv.2.2.1.symm
        have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
          ⟨st.pc * instrStride R, st.dataHead, 0, 0, wt⟩ hlt_q rfl st.dataHead 0 _ htr.symm
          (by simp [stepHead]) (by simp [stepHead])
        rw [hwt_eq] at hstep
        rw [hstep, runVM_accept]
      | reject =>
        have hs : stepRegInstr prog dataBits M st = Sum.inl false := by simp [stepRegInstr, hget]
        rw [hs] at hex; cases hex
        obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 :=
          ⟨rem - 1, by unfold stepBound at hrem_sb; omega⟩
        have hlt_q : st.pc * instrStride R < prog.length * instrStride R := by
          simpa using compileTrans_lt prog st.pc 0 hpc_lt (by unfold instrStride; omega)
        have hwt0 := workTapeCells_read_zero hinv.2
        have htrans := compileTrans_at prog st.pc 0 _ hget (by unfold instrStride; omega)
          (readEndmarkedTape dataBits M st.dataHead) TapeSym.leftEnd WorkSym.blank
        have htr : compileTrans prog (st.pc * instrStride R)
            (readEndmarkedTape dataBits M st.dataHead) TapeSym.leftEnd
            (if hk : 0 < T + 1 then wt ⟨0, hk⟩ else WorkSym.blank) =
            ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
              prog.length * instrStride R + 1⟩ := by
          rw [hwt0]; have ht := htrans; rw [Nat.add_zero] at ht; rw [ht]; rfl
        have hwt_eq : (if hk : 0 < T + 1 then Function.update wt ⟨0, hk⟩ WorkSym.blank else wt) =
            wt := by
          rw [dif_pos (Nat.zero_lt_succ T)]; exact Function.update_eq_self_iff.mpr hinv.2.2.1.symm
        have hstep := runVM_compileStep (r := r) prog hr dataBits M rem'
          ⟨st.pc * instrStride R, st.dataHead, 0, 0, wt⟩ hlt_q rfl st.dataHead 0 _ htr.symm
          (by simp [stepHead]) (by simp [stepHead])
        rw [hwt_eq] at hstep
        rw [hstep, runVM_reject]

/-! ## Part 3: Compositional `RegInstr` Subroutines and Arithmetic/Data Gadgets -/

/-- Unconditional jump via `cmpLt r r tgt tgt`. -/
def jumpInstr {R : ℕ} (r : Fin R) (tgt : ℕ) : RegInstr R :=
  RegInstr.cmpLt r r tgt tgt

/-- Relocate all branch targets in a `RegInstr R` by `+ off`. -/
def shiftInstr {R : ℕ} (off : ℕ) : RegInstr R → RegInstr R
  | RegInstr.allocRow n => RegInstr.allocRow (off + n)
  | RegInstr.clear r n => RegInstr.clear r (off + n)
  | RegInstr.inc r n => RegInstr.inc r (off + n)
  | RegInstr.dec r z n => RegInstr.dec r (off + z) (off + n)
  | RegInstr.cmpLt r₁ r₂ l g => RegInstr.cmpLt r₁ r₂ (off + l) (off + g)
  | RegInstr.copy s d n => RegInstr.copy s d (off + n)
  | RegInstr.dataReset n => RegInstr.dataReset (off + n)
  | RegInstr.dataStep z o oob => RegInstr.dataStep (off + z) (off + o) (off + oob)
  | RegInstr.accept => RegInstr.accept
  | RegInstr.reject => RegInstr.reject

theorem shiftInstr_zero {R : ℕ} (ins : RegInstr R) : shiftInstr 0 ins = ins := by
  cases ins <;> simp [shiftInstr]

theorem shiftInstr_add {R : ℕ} (a b : ℕ) (ins : RegInstr R) :
    shiftInstr a (shiftInstr b ins) = shiftInstr (a + b) ins := by
  cases ins <;> simp [shiftInstr, Nat.add_assoc]

/-- Relocating sequential composition `a +++ b`. -/
def appendProg {R : ℕ} (a b : List (RegInstr R)) : List (RegInstr R) :=
  a ++ b.map (shiftInstr a.length)

infixr:65 " +++ " => appendProg

theorem appendProg_length {R : ℕ} (a b : List (RegInstr R)) :
    (a +++ b).length = a.length + b.length := by
  simp [appendProg]

/-- `P` embeds `sub` relocated by `base` at indices `[base, base + sub.length)`. -/
def EmbedsAt {R : ℕ} (P : List (RegInstr R)) (base : ℕ) (sub : List (RegInstr R)) : Prop :=
  ∀ i (hi : i < sub.length), P[base + i]? = some (shiftInstr base (sub[i]'hi))

theorem EmbedsAt.refl {R : ℕ} (P : List (RegInstr R)) : EmbedsAt P 0 P := by
  intro i hi
  simp [shiftInstr_zero, List.getElem?_eq_getElem hi]

theorem EmbedsAt.trans {R : ℕ} {P Q S : List (RegInstr R)} {b₁ b₂ : ℕ}
    (h1 : EmbedsAt P b₁ Q) (h2 : EmbedsAt Q b₂ S) : EmbedsAt P (b₁ + b₂) S := by
  intro i hi
  have hq : Q[b₂ + i]? = some (shiftInstr b₂ (S[i]'hi)) := h2 i hi
  have hlt : b₂ + i < Q.length := (List.getElem?_eq_some_iff.mp hq).1
  have hq' : Q[b₂ + i]'hlt = shiftInstr b₂ (S[i]'hi) := by
    have := List.getElem?_eq_some_iff.mp hq
    exact this.2
  have hp := h1 (b₂ + i) hlt
  rw [Nat.add_assoc, hp, hq', shiftInstr_add]

theorem EmbedsAt.append_left {R : ℕ} (a b : List (RegInstr R)) : EmbedsAt (a +++ b) 0 a := by
  intro i hi
  simp [appendProg, shiftInstr_zero, List.getElem?_append_left hi, hi]

theorem EmbedsAt.append_right {R : ℕ} (a b : List (RegInstr R)) :
    EmbedsAt (a +++ b) a.length b := by
  intro i hi
  simp [appendProg, hi]

theorem EmbedsAt.getElem? {R : ℕ} {P sub : List (RegInstr R)} {base i : ℕ}
    (hemb : EmbedsAt P base sub) (hi : i < sub.length) :
    P[base + i]? = some (shiftInstr base (sub[i]'hi)) :=
  hemb i hi

/-- Bounded small-step trace relation keeping `cap ≤ maxCap`. -/
inductive RunSteps {R : ℕ} (P : List (RegInstr R)) (dataBits : ℕ → Bool) (M maxCap : ℕ) :
    ℕ → RegState R → RegState R → Prop
  | refl (st : RegState R) (hcap : st.cap ≤ maxCap) : RunSteps P dataBits M maxCap 0 st st
  | step {k : ℕ} {st st₁ st₂ : RegState R}
      (hs : stepRegInstr P dataBits M st = Sum.inr st₁)
      (hcap : st₁.cap ≤ maxCap)
      (htail : RunSteps P dataBits M maxCap k st₁ st₂) :
      RunSteps P dataBits M maxCap (k + 1) st st₂

theorem RunSteps.single {R : ℕ} {P : List (RegInstr R)} {dataBits : ℕ → Bool} {M maxCap : ℕ}
    {st st' : RegState R} (hs : stepRegInstr P dataBits M st = Sum.inr st')
    (hcap : st'.cap ≤ maxCap) : RunSteps P dataBits M maxCap 1 st st' :=
  RunSteps.step hs hcap (RunSteps.refl st' hcap)

theorem RunSteps.trans {R : ℕ} {P : List (RegInstr R)} {dataBits : ℕ → Bool} {M maxCap : ℕ}
    {k₁ k₂ : ℕ} {s₀ s₁ s₂ : RegState R}
    (h1 : RunSteps P dataBits M maxCap k₁ s₀ s₁)
    (h2 : RunSteps P dataBits M maxCap k₂ s₁ s₂) :
    RunSteps P dataBits M maxCap (k₁ + k₂) s₀ s₂ := by
  induction h1 with
  | refl _ _ => simpa using h2
  | step hs hcap _ ih =>
    rw [Nat.add_right_comm]
    exact RunSteps.step hs hcap (ih h2)

theorem RunSteps.mono_cap {R : ℕ} {P : List (RegInstr R)} {dataBits : ℕ → Bool} {M c₁ c₂ k : ℕ}
    {s₀ s₁ : RegState R} (hc : c₁ ≤ c₂) (hrun : RunSteps P dataBits M c₁ k s₀ s₁) :
    RunSteps P dataBits M c₂ k s₀ s₁ := by
  induction hrun with
  | refl st hcap => exact RunSteps.refl st (le_trans hcap hc)
  | step hs hcap _ ih => exact RunSteps.step hs (le_trans hcap hc) ih

theorem execRegExact_mono {R : ℕ} {P : List (RegInstr R)} {dataBits : ℕ → Bool} {M maxCap : ℕ}
    {m₁ m₂ : ℕ} {st : RegState R} {b : Bool} (hle : m₁ ≤ m₂)
    (hex : execRegExact P dataBits M maxCap m₁ st = some b) :
    execRegExact P dataBits M maxCap m₂ st = some b := by
  induction m₁ generalizing m₂ st with
  | zero => simp [execRegExact] at hex
  | succ m₁ ih =>
    obtain ⟨m₂', rfl⟩ : ∃ m₂', m₂ = m₂' + 1 := ⟨m₂ - 1, by omega⟩
    unfold execRegExact at hex ⊢
    cases hs : stepRegInstr P dataBits M st with
    | inl res => rw [hs] at hex; exact hex
    | inr st' =>
      rw [hs] at hex
      dsimp only at hex ⊢
      split_ifs at hex with hcap
      rw [if_pos hcap]
      exact ih (by omega) hex

theorem RunSteps.to_execRegExact {R : ℕ} {P : List (RegInstr R)} {dataBits : ℕ → Bool}
    {M maxCap k₁ k₂ : ℕ} {s₀ s₁ : RegState R} {b : Bool}
    (hrun : RunSteps P dataBits M maxCap k₁ s₀ s₁)
    (hex : execRegExact P dataBits M maxCap k₂ s₁ = some b) :
    execRegExact P dataBits M maxCap (k₁ + k₂) s₀ = some b := by
  induction hrun with
  | refl _ _ => simpa using hex
  | step hs hcap _ ih =>
    rw [Nat.add_right_comm]
    unfold _root_.Superlinear.ComputationBridge.execRegExact
    rw [hs]
    dsimp only
    rw [if_pos hcap]
    exact ih hex

theorem stepRegInstr_shift_inr {R : ℕ} {P sub : List (RegInstr R)} {base M : ℕ}
    {dataBits : ℕ → Bool} (hemb : EmbedsAt P base sub) {st st' : RegState R}
    (hs : stepRegInstr sub dataBits M st = Sum.inr st') :
    stepRegInstr P dataBits M ⟨base + st.pc, st.cap, st.regs, st.dataHead⟩ =
      Sum.inr ⟨base + st'.pc, st'.cap, st'.regs, st'.dataHead⟩ := by
  unfold stepRegInstr at hs
  cases hget : sub[st.pc]? with
  | none => rw [hget] at hs; cases hs
  | some ins =>
    rw [hget] at hs
    have hlt : st.pc < sub.length := (List.getElem?_eq_some_iff.mp hget).1
    have hins : sub[st.pc]'hlt = ins := (List.getElem?_eq_some_iff.mp hget).2
    have hp := hemb.getElem? hlt
    rw [hins] at hp
    unfold stepRegInstr
    rw [hp]
    cases ins with
    | allocRow n => cases hs; rfl
    | clear r n => cases hs; rfl
    | inc r n =>
      dsimp only [shiftInstr] at hs ⊢
      by_cases hlt_r : st.regs r < st.cap
      · rw [if_pos hlt_r] at hs ⊢; cases hs; rfl
      · rw [if_neg hlt_r] at hs; cases hs
    | dec r z n =>
      dsimp only [shiftInstr] at hs ⊢
      by_cases hz : st.regs r = 0
      · rw [if_pos hz] at hs ⊢; cases hs; rfl
      · rw [if_neg hz] at hs ⊢; cases hs; rfl
    | cmpLt r₁ r₂ l g =>
      dsimp only [shiftInstr] at hs ⊢
      cases hs
      split_ifs <;> rfl
    | copy s d n => cases hs; rfl
    | dataReset n => cases hs; rfl
    | dataStep z o oob =>
      dsimp only [shiftInstr] at hs ⊢
      by_cases h0 : st.dataHead = 0
      · rw [if_pos h0] at hs; cases hs
      · by_cases hM : st.dataHead ≤ M
        · rw [if_neg h0, if_pos hM] at hs ⊢
          cases hb : dataBits (st.dataHead - 1)
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs ⊢; cases hs; rfl
          · simp only [hb, ↓reduceIte] at hs ⊢; cases hs; rfl
        · rw [if_neg h0, if_neg hM] at hs ⊢; cases hs; rfl
    | accept => cases hs
    | reject => cases hs

theorem stepRegInstr_shift_inl {R : ℕ} {P sub : List (RegInstr R)} {base M : ℕ}
    {dataBits : ℕ → Bool} (hemb : EmbedsAt P base sub) {st : RegState R} {b : Bool}
    (hlt : st.pc < sub.length) (hs : stepRegInstr sub dataBits M st = Sum.inl b) :
    stepRegInstr P dataBits M ⟨base + st.pc, st.cap, st.regs, st.dataHead⟩ = Sum.inl b := by
  unfold stepRegInstr at hs ⊢
  have hget : sub[st.pc]? = some (sub[st.pc]'hlt) := List.getElem?_eq_getElem hlt
  rw [hget] at hs
  rw [hemb.getElem? hlt]
  generalize hins : sub[st.pc]'hlt = ins at hs ⊢
  cases ins with
  | allocRow _ => cases hs
  | clear _ _ => cases hs
  | inc r _ =>
    dsimp only [shiftInstr] at hs ⊢
    by_cases hr : st.regs r < st.cap
    · rw [if_pos hr] at hs; cases hs
    · rw [if_neg hr] at hs ⊢; exact hs
  | dec r z n =>
    dsimp only [shiftInstr] at hs ⊢
    by_cases hz : st.regs r = 0
    · rw [if_pos hz] at hs; cases hs
    · rw [if_neg hz] at hs; cases hs
  | cmpLt _ _ _ _ => cases hs
  | copy _ _ _ => cases hs
  | dataReset _ => cases hs
  | dataStep z o oob =>
    dsimp only [shiftInstr] at hs ⊢
    by_cases h0 : st.dataHead = 0
    · rw [if_pos h0] at hs ⊢; exact hs
    · by_cases hM : st.dataHead ≤ M
      · rw [if_neg h0, if_pos hM] at hs; cases hs
      · rw [if_neg h0, if_neg hM] at hs; cases hs
  | accept => cases hs; rfl
  | reject => cases hs; rfl

theorem RunSteps.cap_le_end {R : ℕ} {P : List (RegInstr R)} {dataBits : ℕ → Bool}
    {M maxCap k : ℕ} {s₀ s₁ : RegState R} (hrun : RunSteps P dataBits M maxCap k s₀ s₁) :
    s₁.cap ≤ maxCap := by
  induction hrun with
  | refl _ hc => exact hc
  | step _ _ _ ih => exact ih

theorem RunSteps.lift {R : ℕ} {P sub : List (RegInstr R)} (base : ℕ)
    {dataBits : ℕ → Bool} {M maxCap k : ℕ} {s₀ s₁ : RegState R}
    (hemb : EmbedsAt P base sub) (hrun : RunSteps sub dataBits M maxCap k s₀ s₁) :
    RunSteps P dataBits M maxCap k
      ⟨base + s₀.pc, s₀.cap, s₀.regs, s₀.dataHead⟩
      ⟨base + s₁.pc, s₁.cap, s₁.regs, s₁.dataHead⟩ := by
  induction hrun with
  | refl st hcap => exact RunSteps.refl _ hcap
  | step hs hcap _ ih =>
    exact RunSteps.step (stepRegInstr_shift_inr hemb hs) hcap ih

theorem RunSteps.of_seq {R : ℕ} {sub₁ sub₂ : List (RegInstr R)} {dataBits : ℕ → Bool}
    {M maxCap k₁ k₂ : ℕ} {cap₀ cap₁ cap₂ dh₀ dh₁ dh₂ : ℕ} {r₀ r₁ r₂ : Fin R → ℕ}
    (h1 : RunSteps sub₁ dataBits M maxCap k₁ ⟨0, cap₀, r₀, dh₀⟩ ⟨sub₁.length, cap₁, r₁, dh₁⟩)
    (h2 : RunSteps sub₂ dataBits M maxCap k₂ ⟨0, cap₁, r₁, dh₁⟩ ⟨sub₂.length, cap₂, r₂, dh₂⟩) :
    RunSteps (sub₁ +++ sub₂) dataBits M maxCap (k₁ + k₂)
      ⟨0, cap₀, r₀, dh₀⟩ ⟨(sub₁ +++ sub₂).length, cap₂, r₂, dh₂⟩ := by
  have h1' := RunSteps.lift 0 (EmbedsAt.append_left sub₁ sub₂) h1
  have h2' := RunSteps.lift sub₁.length (EmbedsAt.append_right sub₁ sub₂) h2
  simp only [Nat.zero_add] at h1'
  simp only [Nat.add_zero, ← appendProg_length] at h2'
  exact RunSteps.trans h1' h2'

theorem execRegExact_of_reject {R : ℕ} {P : List (RegInstr R)} {dataBits : ℕ → Bool}
    {M maxCap pc cap dh : ℕ} {regs : Fin R → ℕ} (hpc : P[pc]? = some RegInstr.reject) :
    execRegExact P dataBits M maxCap 1 ⟨pc, cap, regs, dh⟩ = some false := by
  simp [execRegExact, stepRegInstr, hpc]

theorem execRegExact_of_accept {R : ℕ} {P : List (RegInstr R)} {dataBits : ℕ → Bool}
    {M maxCap pc cap dh : ℕ} {regs : Fin R → ℕ} (hpc : P[pc]? = some RegInstr.accept) :
    execRegExact P dataBits M maxCap 1 ⟨pc, cap, regs, dh⟩ = some true := by
  simp [execRegExact, stepRegInstr, hpc]

theorem RunSteps.lift_halt {R : ℕ} {P sub : List (RegInstr R)} (base : ℕ)
    {dataBits : ℕ → Bool} {M maxCap k : ℕ} {s₀ s₁ : RegState R} {b : Bool}
    (hemb : EmbedsAt P base sub) (hrun : RunSteps sub dataBits M maxCap k s₀ s₁)
    (hlt : s₁.pc < sub.length) (hs : stepRegInstr sub dataBits M s₁ = Sum.inl b) :
    execRegExact P dataBits M maxCap (k + 1) ⟨base + s₀.pc, s₀.cap, s₀.regs, s₀.dataHead⟩ =
      some b := by
  refine (RunSteps.lift base hemb hrun).to_execRegExact ?_
  unfold execRegExact
  rw [stepRegInstr_shift_inl hemb hlt hs]

/-! ### Branching and loop combinators -/

/-- Branch `if regs r₁ < regs r₂ then tProg else eProg`. -/
def ifLtProg {R : ℕ} (r₁ r₂ jmpReg : Fin R) (tProg eProg : List (RegInstr R)) :
    List (RegInstr R) :=
  [RegInstr.cmpLt r₁ r₂ 1 (tProg.length + 2)] ++
    tProg.map (shiftInstr 1) ++
    [jumpInstr jmpReg (tProg.length + 2 + eProg.length)] ++
    eProg.map (shiftInstr (tProg.length + 2))

theorem ifLtProg_length {R : ℕ} (r₁ r₂ jmpReg : Fin R) (tProg eProg : List (RegInstr R)) :
    (ifLtProg r₁ r₂ jmpReg tProg eProg).length = tProg.length + 2 + eProg.length := by
  simp [ifLtProg]; omega

theorem EmbedsAt.ifLt_then {R : ℕ} (r₁ r₂ jmpReg : Fin R) (tProg eProg : List (RegInstr R)) :
    EmbedsAt (ifLtProg r₁ r₂ jmpReg tProg eProg) 1 tProg := by
  intro i hi
  have h1 : ifLtProg r₁ r₂ jmpReg tProg eProg =
      RegInstr.cmpLt r₁ r₂ 1 (tProg.length + 2) ::
        (tProg.map (shiftInstr 1) ++
          ([jumpInstr jmpReg (tProg.length + 2 + eProg.length)] ++
            eProg.map (shiftInstr (tProg.length + 2)))) := by
    simp [ifLtProg]
  have hi' : i < (tProg.map (shiftInstr 1)).length := by simpa using hi
  rw [h1, Nat.add_comm 1 i, List.getElem?_cons_succ, List.getElem?_append_left hi']
  simp [hi]

theorem EmbedsAt.ifLt_else {R : ℕ} (r₁ r₂ jmpReg : Fin R) (tProg eProg : List (RegInstr R)) :
    EmbedsAt (ifLtProg r₁ r₂ jmpReg tProg eProg) (tProg.length + 2) eProg := by
  intro i hi
  unfold ifLtProg
  have hle : ([RegInstr.cmpLt r₁ r₂ 1 (tProg.length + 2)] ++
      tProg.map (shiftInstr 1) ++
      [jumpInstr jmpReg (tProg.length + 2 + eProg.length)]).length ≤ tProg.length + 2 + i := by
    simp
  have hsub : tProg.length + 2 + i -
      ([RegInstr.cmpLt r₁ r₂ 1 (tProg.length + 2)] ++
        tProg.map (shiftInstr 1) ++
        [jumpInstr jmpReg (tProg.length + 2 + eProg.length)]).length = i := by
    simp
  rw [List.getElem?_append_right hle, hsub]
  simp [hi]

theorem ifLtProg_run_true {R : ℕ} (r₁ r₂ jmpReg : Fin R) (tProg eProg : List (RegInstr R))
    {dataBits : ℕ → Bool} {M maxCap k cap₀ cap₁ dh₀ dh₁ : ℕ} {regs₀ regs₁ : Fin R → ℕ}
    (hlt : regs₀ r₁ < regs₀ r₂) (hcap₀ : cap₀ ≤ maxCap)
    (ht : RunSteps tProg dataBits M maxCap k
      ⟨0, cap₀, regs₀, dh₀⟩ ⟨tProg.length, cap₁, regs₁, dh₁⟩) :
    RunSteps (ifLtProg r₁ r₂ jmpReg tProg eProg) dataBits M maxCap (k + 2)
      ⟨0, cap₀, regs₀, dh₀⟩ ⟨(ifLtProg r₁ r₂ jmpReg tProg eProg).length, cap₁, regs₁, dh₁⟩ := by
  have h0 : stepRegInstr (ifLtProg r₁ r₂ jmpReg tProg eProg) dataBits M ⟨0, cap₀, regs₀, dh₀⟩ =
      Sum.inr ⟨1, cap₀, regs₀, dh₀⟩ := by
    simp [stepRegInstr, ifLtProg, hlt]
  have hmid := RunSteps.lift 1 (EmbedsAt.ifLt_then r₁ r₂ jmpReg tProg eProg) ht
  rw [Nat.add_zero] at hmid
  rw [show 1 + tProg.length = tProg.length + 1 by omega] at hmid
  have hpref : ([RegInstr.cmpLt r₁ r₂ 1 (tProg.length + 2)] ++ tProg.map (shiftInstr 1)).length =
      tProg.length + 1 := by simp
  have hle : ([RegInstr.cmpLt r₁ r₂ 1 (tProg.length + 2)] ++ tProg.map (shiftInstr 1)).length ≤
      tProg.length + 1 := by omega
  have hjmp_get : (ifLtProg r₁ r₂ jmpReg tProg eProg)[tProg.length + 1]? =
      some (jumpInstr jmpReg (tProg.length + 2 + eProg.length)) := by
    unfold ifLtProg
    rw [List.append_assoc, List.getElem?_append_right hle, hpref, Nat.sub_self]
    simp
  have hjmp : stepRegInstr (ifLtProg r₁ r₂ jmpReg tProg eProg) dataBits M
      ⟨tProg.length + 1, cap₁, regs₁, dh₁⟩ =
      Sum.inr ⟨(ifLtProg r₁ r₂ jmpReg tProg eProg).length, cap₁, regs₁, dh₁⟩ := by
    simp [stepRegInstr, hjmp_get, jumpInstr, ifLtProg_length]
  have hcap₁ : cap₁ ≤ maxCap := RunSteps.cap_le_end ht
  exact RunSteps.step h0 hcap₀ (RunSteps.trans hmid (RunSteps.single hjmp hcap₁))

theorem ifLtProg_run_false {R : ℕ} (r₁ r₂ jmpReg : Fin R) (tProg eProg : List (RegInstr R))
    {dataBits : ℕ → Bool} {M maxCap k cap₀ cap₁ dh₀ dh₁ : ℕ} {regs₀ regs₁ : Fin R → ℕ}
    (hge : regs₀ r₂ ≤ regs₀ r₁) (hcap₀ : cap₀ ≤ maxCap)
    (he : RunSteps eProg dataBits M maxCap k
      ⟨0, cap₀, regs₀, dh₀⟩ ⟨eProg.length, cap₁, regs₁, dh₁⟩) :
    RunSteps (ifLtProg r₁ r₂ jmpReg tProg eProg) dataBits M maxCap (k + 1)
      ⟨0, cap₀, regs₀, dh₀⟩ ⟨(ifLtProg r₁ r₂ jmpReg tProg eProg).length, cap₁, regs₁, dh₁⟩ := by
  have hnot : ¬ regs₀ r₁ < regs₀ r₂ := by omega
  have h0 : stepRegInstr (ifLtProg r₁ r₂ jmpReg tProg eProg) dataBits M ⟨0, cap₀, regs₀, dh₀⟩ =
      Sum.inr ⟨tProg.length + 2, cap₀, regs₀, dh₀⟩ := by
    simp [stepRegInstr, ifLtProg, hnot]
  have hmid := RunSteps.lift (tProg.length + 2)
    (EmbedsAt.ifLt_else r₁ r₂ jmpReg tProg eProg) he
  rw [Nat.add_zero, ← ifLtProg_length r₁ r₂ jmpReg tProg eProg] at hmid
  exact RunSteps.step h0 hcap₀ hmid

theorem ifLtProg_halt_true {R : ℕ} (r₁ r₂ jmpReg : Fin R) (tProg eProg : List (RegInstr R))
    {dataBits : ℕ → Bool} {M maxCap k cap₀ dh₀ : ℕ} {regs₀ : Fin R → ℕ}
    {s₁ : RegState R} {b : Bool} (hlt : regs₀ r₁ < regs₀ r₂) (hcap₀ : cap₀ ≤ maxCap)
    (ht : RunSteps tProg dataBits M maxCap k ⟨0, cap₀, regs₀, dh₀⟩ s₁)
    (hs₁_lt : s₁.pc < tProg.length) (hs₁ : stepRegInstr tProg dataBits M s₁ = Sum.inl b) :
    execRegExact (ifLtProg r₁ r₂ jmpReg tProg eProg) dataBits M maxCap (k + 2)
      ⟨0, cap₀, regs₀, dh₀⟩ = some b := by
  have h0 : stepRegInstr (ifLtProg r₁ r₂ jmpReg tProg eProg) dataBits M ⟨0, cap₀, regs₀, dh₀⟩ =
      Sum.inr ⟨1, cap₀, regs₀, dh₀⟩ := by
    simp [stepRegInstr, ifLtProg, hlt]
  have htail := RunSteps.lift_halt 1 (EmbedsAt.ifLt_then r₁ r₂ jmpReg tProg eProg) ht hs₁_lt hs₁
  rw [Nat.add_zero] at htail
  rw [show k + 2 = 1 + (k + 1) by omega]
  exact (RunSteps.single h0 hcap₀).to_execRegExact htail

/-- Loop `while (regs r₁ < regs r₂) do body`. -/
def whileLtProg {R : ℕ} (r₁ r₂ : Fin R) (body : List (RegInstr R)) : List (RegInstr R) :=
  [RegInstr.cmpLt r₁ r₂ 1 (body.length + 2)] ++
    body.map (shiftInstr 1) ++
    [jumpInstr r₁ 0]

theorem whileLtProg_length {R : ℕ} (r₁ r₂ : Fin R) (body : List (RegInstr R)) :
    (whileLtProg r₁ r₂ body).length = body.length + 2 := by
  simp [whileLtProg]

theorem EmbedsAt.whileLt_body {R : ℕ} (r₁ r₂ : Fin R) (body : List (RegInstr R)) :
    EmbedsAt (whileLtProg r₁ r₂ body) 1 body := by
  intro i hi
  have h1 : whileLtProg r₁ r₂ body =
      RegInstr.cmpLt r₁ r₂ 1 (body.length + 2) ::
        (body.map (shiftInstr 1) ++ [jumpInstr r₁ 0]) := by
    simp [whileLtProg]
  have hi' : i < (body.map (shiftInstr 1)).length := by simpa using hi
  rw [h1, Nat.add_comm 1 i, List.getElem?_cons_succ, List.getElem?_append_left hi']
  simp [hi]

theorem whileLtProg_run {R : ℕ} (r₁ r₂ : Fin R) (body : List (RegInstr R))
    {dataBits : ℕ → Bool} {M maxCap stepK : ℕ}
    (Inv : ℕ → (Fin R → ℕ) → ℕ → Prop)
    (meas : ℕ → (Fin R → ℕ) → ℕ → ℕ)
    (hstep : ∀ cap regs dh, Inv cap regs dh → cap ≤ maxCap → regs r₁ < regs r₂ →
      ∃ k ≤ stepK, ∃ cap' regs' dh',
        RunSteps body dataBits M maxCap k ⟨0, cap, regs, dh⟩ ⟨body.length, cap', regs', dh'⟩ ∧
        Inv cap' regs' dh' ∧ meas cap' regs' dh' < meas cap regs dh) :
    ∀ n cap regs dh, meas cap regs dh ≤ n → Inv cap regs dh → cap ≤ maxCap →
      ∃ k ≤ n * (stepK + 2) + 1, ∃ cap' regs' dh',
        RunSteps (whileLtProg r₁ r₂ body) dataBits M maxCap k
          ⟨0, cap, regs, dh⟩ ⟨(whileLtProg r₁ r₂ body).length, cap', regs', dh'⟩ ∧
        Inv cap' regs' dh' ∧ regs' r₂ ≤ regs' r₁ := by
  intro n
  induction n with
  | zero =>
    intro cap regs dh hm hinv hcap
    by_cases hlt : regs r₁ < regs r₂
    · obtain ⟨_, _, _, _, _, _, _, hltm⟩ := hstep cap regs dh hinv hcap hlt
      omega
    · have h0 : stepRegInstr (whileLtProg r₁ r₂ body) dataBits M ⟨0, cap, regs, dh⟩ =
          Sum.inr ⟨(whileLtProg r₁ r₂ body).length, cap, regs, dh⟩ := by
        simp [stepRegInstr, whileLtProg, hlt]
      exact ⟨1, by omega, cap, regs, dh, RunSteps.single h0 hcap, hinv, by omega⟩
  | succ n ih =>
    intro cap regs dh hm hinv hcap
    by_cases hlt : regs r₁ < regs r₂
    · obtain ⟨k1, hk1, cap1, regs1, dh1, hbody, hinv1, hmeas1⟩ :=
        hstep cap regs dh hinv hcap hlt
      have hcap1 : cap1 ≤ maxCap := RunSteps.cap_le_end hbody
      obtain ⟨k2, hk2, capF, regsF, dhF, htail, hinvF, hgeF⟩ :=
        ih cap1 regs1 dh1 (by omega) hinv1 hcap1
      have h0 : stepRegInstr (whileLtProg r₁ r₂ body) dataBits M ⟨0, cap, regs, dh⟩ =
          Sum.inr ⟨1, cap, regs, dh⟩ := by
        simp [stepRegInstr, whileLtProg, hlt]
      have hmid := RunSteps.lift 1 (EmbedsAt.whileLt_body r₁ r₂ body) hbody
      rw [Nat.add_zero, show 1 + body.length = body.length + 1 by omega] at hmid
      have hpref :
          ([RegInstr.cmpLt r₁ r₂ 1 (body.length + 2)] ++ body.map (shiftInstr 1)).length =
          body.length + 1 := by simp
      have hle :
          ([RegInstr.cmpLt r₁ r₂ 1 (body.length + 2)] ++ body.map (shiftInstr 1)).length ≤
          body.length + 1 := by omega
      have hjmp_get : (whileLtProg r₁ r₂ body)[body.length + 1]? = some (jumpInstr r₁ 0) := by
        unfold whileLtProg
        rw [List.getElem?_append_right hle, hpref, Nat.sub_self]
        simp
      have hjmp : stepRegInstr (whileLtProg r₁ r₂ body) dataBits M
          ⟨body.length + 1, cap1, regs1, dh1⟩ = Sum.inr ⟨0, cap1, regs1, dh1⟩ := by
        simp [stepRegInstr, hjmp_get, jumpInstr]
      have hrun_full :=
        RunSteps.step h0 hcap (RunSteps.trans hmid (RunSteps.step hjmp hcap1 htail))
      have hk_bd : (k1 + (k2 + 1)) + 1 ≤ (n + 1) * (stepK + 2) + 1 := by
        have hmul : (n + 1) * (stepK + 2) = n * (stepK + 2) + (stepK + 2) :=
          Nat.succ_mul n (stepK + 2)
        omega
      exact ⟨(k1 + (k2 + 1)) + 1, hk_bd, capF, regsF, dhF, hrun_full, hinvF, hgeF⟩
    · have h0 : stepRegInstr (whileLtProg r₁ r₂ body) dataBits M ⟨0, cap, regs, dh⟩ =
          Sum.inr ⟨(whileLtProg r₁ r₂ body).length, cap, regs, dh⟩ := by
        simp [stepRegInstr, whileLtProg, hlt]
      exact ⟨1, by omega, cap, regs, dh, RunSteps.single h0 hcap, hinv, by omega⟩

/-! ### Arithmetic, capacity, and data-tape gadgets -/

/-- Double `r`: `regs r := 2 * regs r`, zeroing `tmp`. Requires `2 * regs r < cap`. -/
def doubleRegProg {R : ℕ} (r tmp : Fin R) : List (RegInstr R) :=
  [ RegInstr.copy r tmp 1
  , RegInstr.clear r 2
  , RegInstr.dec tmp 5 3
  , RegInstr.inc r 4
  , RegInstr.inc r 2 ]

theorem doubleRegProg_run {R : ℕ} (r tmp : Fin R) (hne : r ≠ tmp)
    {dataBits : ℕ → Bool} {M maxCap cap dh : ℕ} {regs : Fin R → ℕ}
    (hcap : cap ≤ maxCap) (hlt : 2 * regs r < cap) :
    RunSteps (doubleRegProg r tmp) dataBits M maxCap (3 * regs r + 3)
      ⟨0, cap, regs, dh⟩
      ⟨(doubleRegProg r tmp).length, cap,
        Function.update (Function.update regs tmp 0) r (2 * regs r), dh⟩ := by
  let v := regs r
  have hloop : ∀ t a, t + a = v →
      RunSteps (doubleRegProg r tmp) dataBits M maxCap (3 * t + 1)
        ⟨2, cap, Function.update (Function.update regs tmp t) r (2 * a), dh⟩
        ⟨5, cap, Function.update (Function.update regs tmp 0) r (2 * v), dh⟩ := by
    intro t
    induction t with
    | zero =>
      intro a ha
      have hav : a = v := by omega
      have hs : stepRegInstr (doubleRegProg r tmp) dataBits M
          ⟨2, cap, Function.update (Function.update regs tmp 0) r (2 * a), dh⟩ =
          Sum.inr ⟨5, cap, Function.update (Function.update regs tmp 0) r (2 * v), dh⟩ := by
        simp [stepRegInstr, doubleRegProg, Function.update_of_ne hne.symm, hav]
      simpa using RunSteps.single hs hcap
    | succ t ih =>
      intro a ha
      have hs2 : stepRegInstr (doubleRegProg r tmp) dataBits M
          ⟨2, cap, Function.update (Function.update regs tmp (t + 1)) r (2 * a), dh⟩ =
          Sum.inr ⟨3, cap,
            Function.update (Function.update (Function.update regs tmp (t + 1)) r (2 * a)) tmp t,
            dh⟩ := by
        simp [stepRegInstr, doubleRegProg, Function.update_of_ne hne.symm]
      have hup1 :
          Function.update (Function.update (Function.update regs tmp (t + 1)) r (2 * a)) tmp t =
          Function.update (Function.update regs tmp t) r (2 * a) := by
        ext x
        by_cases xr : x = r
        · subst xr; simp [Function.update_of_ne hne]
        · by_cases xt : x = tmp
          · subst xt; simp [Function.update_of_ne hne.symm]
          · simp [Function.update_of_ne xr, Function.update_of_ne xt]
      have hs3 : stepRegInstr (doubleRegProg r tmp) dataBits M
          ⟨3, cap, Function.update (Function.update regs tmp t) r (2 * a), dh⟩ =
          Sum.inr ⟨4, cap,
            Function.update (Function.update (Function.update regs tmp t) r (2 * a)) r
              (2 * a + 1), dh⟩ := by
        have hlt1 : 2 * a < cap := by omega
        simp [stepRegInstr, doubleRegProg, hlt1]
      have hup2 :
          Function.update (Function.update (Function.update regs tmp t) r (2 * a)) r (2 * a + 1) =
          Function.update (Function.update regs tmp t) r (2 * a + 1) := by
        simp [Function.update_idem]
      have hs4 : stepRegInstr (doubleRegProg r tmp) dataBits M
          ⟨4, cap, Function.update (Function.update regs tmp t) r (2 * a + 1), dh⟩ =
          Sum.inr ⟨2, cap,
            Function.update (Function.update (Function.update regs tmp t) r (2 * a + 1)) r
              (2 * a + 2), dh⟩ := by
        have hlt2 : 2 * a + 1 < cap := by omega
        simp [stepRegInstr, doubleRegProg, hlt2]
      have hup3 :
          Function.update (Function.update (Function.update regs tmp t) r (2 * a + 1)) r
            (2 * a + 2) =
          Function.update (Function.update regs tmp t) r (2 * (a + 1)) := by
        ext x
        by_cases xr : x = r
        · subst xr; simp [Nat.mul_add]
        · simp [Function.update_of_ne xr]
      rw [hup1] at hs2
      rw [hup2] at hs3
      rw [hup3] at hs4
      have htail := ih (a + 1) (by omega)
      rw [show 3 * (t + 1) + 1 = (3 * t + 1) + 1 + 1 + 1 by omega]
      exact RunSteps.step hs2 hcap (RunSteps.step hs3 hcap (RunSteps.step hs4 hcap htail))
  have hs0 : stepRegInstr (doubleRegProg r tmp) dataBits M ⟨0, cap, regs, dh⟩ =
      Sum.inr ⟨1, cap, Function.update regs tmp v, dh⟩ := by
    simp [stepRegInstr, doubleRegProg, v]
  have hs1 : stepRegInstr (doubleRegProg r tmp) dataBits M
      ⟨1, cap, Function.update regs tmp v, dh⟩ =
      Sum.inr ⟨2, cap, Function.update (Function.update regs tmp v) r (2 * 0), dh⟩ := by
    simp [stepRegInstr, doubleRegProg]
  have hmain := hloop v 0 (by omega)
  rw [show (doubleRegProg r tmp).length = 5 by rfl]
  rw [show 3 * regs r + 3 = (3 * v + 1) + 1 + 1 from rfl]
  exact RunSteps.step hs0 hcap (RunSteps.step hs1 hcap hmain)

/-- Add `src` into `dst` (`regs dst += regs src`), zeroing `tmp`.
Requires `regs dst + regs src < cap`. -/
def addRegProg {R : ℕ} (dst src tmp : Fin R) : List (RegInstr R) :=
  [ RegInstr.copy src tmp 1
  , RegInstr.dec tmp 3 2
  , RegInstr.inc dst 1 ]

theorem addRegProg_run {R : ℕ} (dst src tmp : Fin R) (hdt : dst ≠ tmp)
    {dataBits : ℕ → Bool} {M maxCap cap dh : ℕ} {regs : Fin R → ℕ}
    (hcap : cap ≤ maxCap) (hlt : regs dst + regs src < cap) :
    RunSteps (addRegProg dst src tmp) dataBits M maxCap (2 * regs src + 2)
      ⟨0, cap, regs, dh⟩
      ⟨(addRegProg dst src tmp).length, cap,
        Function.update (Function.update regs tmp 0) dst (regs dst + regs src), dh⟩ := by
  let s := regs src
  let d := regs dst
  have hloop : ∀ t a, t + a = s →
      RunSteps (addRegProg dst src tmp) dataBits M maxCap (2 * t + 1)
        ⟨1, cap, Function.update (Function.update regs tmp t) dst (d + a), dh⟩
        ⟨3, cap, Function.update (Function.update regs tmp 0) dst (d + s), dh⟩ := by
    intro t
    induction t with
    | zero =>
      intro a ha
      have has : a = s := by omega
      have hs : stepRegInstr (addRegProg dst src tmp) dataBits M
          ⟨1, cap, Function.update (Function.update regs tmp 0) dst (d + a), dh⟩ =
          Sum.inr ⟨3, cap, Function.update (Function.update regs tmp 0) dst (d + s), dh⟩ := by
        simp [stepRegInstr, addRegProg, Function.update_of_ne hdt.symm, has]
      simpa using RunSteps.single hs hcap
    | succ t ih =>
      intro a ha
      have hs1 : stepRegInstr (addRegProg dst src tmp) dataBits M
          ⟨1, cap, Function.update (Function.update regs tmp (t + 1)) dst (d + a), dh⟩ =
          Sum.inr ⟨2, cap,
            Function.update (Function.update (Function.update regs tmp (t + 1)) dst (d + a)) tmp t,
            dh⟩ := by
        simp [stepRegInstr, addRegProg, Function.update_of_ne hdt.symm]
      have hup1 :
          Function.update (Function.update (Function.update regs tmp (t + 1)) dst (d + a)) tmp t =
          Function.update (Function.update regs tmp t) dst (d + a) := by
        ext x
        by_cases xd : x = dst
        · subst xd; simp [Function.update_of_ne hdt]
        · by_cases xt : x = tmp
          · subst xt; simp [Function.update_of_ne hdt.symm]
          · simp [Function.update_of_ne xd, Function.update_of_ne xt]
      have hs2 : stepRegInstr (addRegProg dst src tmp) dataBits M
          ⟨2, cap, Function.update (Function.update regs tmp t) dst (d + a), dh⟩ =
          Sum.inr ⟨1, cap,
            Function.update (Function.update (Function.update regs tmp t) dst (d + a)) dst
              (d + a + 1), dh⟩ := by
        have hlt1 : d + a < cap := by omega
        simp [stepRegInstr, addRegProg, hlt1]
      have hup2 :
          Function.update (Function.update (Function.update regs tmp t) dst (d + a)) dst
            (d + a + 1) =
          Function.update (Function.update regs tmp t) dst (d + (a + 1)) := by
        ext x
        by_cases xd : x = dst
        · subst xd; simp [Nat.add_assoc]
        · simp [Function.update_of_ne xd]
      rw [hup1] at hs1
      rw [hup2] at hs2
      have htail := ih (a + 1) (by omega)
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega]
      exact RunSteps.step hs1 hcap (RunSteps.step hs2 hcap htail)
  have hs0 : stepRegInstr (addRegProg dst src tmp) dataBits M ⟨0, cap, regs, dh⟩ =
      Sum.inr ⟨1, cap, Function.update regs tmp s, dh⟩ := by
    simp [stepRegInstr, addRegProg, s]
  have hup0 : Function.update regs tmp s =
      Function.update (Function.update regs tmp s) dst (d + 0) := by
    ext x
    by_cases xd : x = dst
    · subst xd; simp [Function.update_of_ne hdt, d]
    · simp [Function.update_of_ne xd]
  rw [hup0] at hs0
  have hmain := hloop s 0 (by omega)
  rw [show (addRegProg dst src tmp).length = 3 by rfl]
  rw [show 2 * regs src + 2 = (2 * s + 1) + 1 from rfl]
  exact RunSteps.step hs0 hcap hmain

/-- Subtract `src` from `dst` (`regs dst := regs dst - regs src`), zeroing `tmp`. -/
def subRegProg {R : ℕ} (dst src tmp : Fin R) : List (RegInstr R) :=
  [ RegInstr.copy src tmp 1
  , RegInstr.dec tmp 3 2
  , RegInstr.dec dst 1 1 ]

theorem subRegProg_run {R : ℕ} (dst src tmp : Fin R) (hdt : dst ≠ tmp)
    {dataBits : ℕ → Bool} {M maxCap cap dh : ℕ} {regs : Fin R → ℕ}
    (hcap : cap ≤ maxCap) :
    RunSteps (subRegProg dst src tmp) dataBits M maxCap (2 * regs src + 2)
      ⟨0, cap, regs, dh⟩
      ⟨(subRegProg dst src tmp).length, cap,
        Function.update (Function.update regs tmp 0) dst (regs dst - regs src), dh⟩ := by
  let s := regs src
  let d := regs dst
  have hloop : ∀ t a, t + a = s →
      RunSteps (subRegProg dst src tmp) dataBits M maxCap (2 * t + 1)
        ⟨1, cap, Function.update (Function.update regs tmp t) dst (d - a), dh⟩
        ⟨3, cap, Function.update (Function.update regs tmp 0) dst (d - s), dh⟩ := by
    intro t
    induction t with
    | zero =>
      intro a ha
      have has : a = s := by omega
      have hs : stepRegInstr (subRegProg dst src tmp) dataBits M
          ⟨1, cap, Function.update (Function.update regs tmp 0) dst (d - a), dh⟩ =
          Sum.inr ⟨3, cap, Function.update (Function.update regs tmp 0) dst (d - s), dh⟩ := by
        simp [stepRegInstr, subRegProg, Function.update_of_ne hdt.symm, has]
      simpa using RunSteps.single hs hcap
    | succ t ih =>
      intro a ha
      have hs1 : stepRegInstr (subRegProg dst src tmp) dataBits M
          ⟨1, cap, Function.update (Function.update regs tmp (t + 1)) dst (d - a), dh⟩ =
          Sum.inr ⟨2, cap,
            Function.update (Function.update (Function.update regs tmp (t + 1)) dst (d - a)) tmp t,
            dh⟩ := by
        simp [stepRegInstr, subRegProg, Function.update_of_ne hdt.symm]
      have hup1 :
          Function.update (Function.update (Function.update regs tmp (t + 1)) dst (d - a)) tmp t =
          Function.update (Function.update regs tmp t) dst (d - a) := by
        ext x
        by_cases xd : x = dst
        · subst xd; simp [Function.update_of_ne hdt]
        · by_cases xt : x = tmp
          · subst xt; simp [Function.update_of_ne hdt.symm]
          · simp [Function.update_of_ne xd, Function.update_of_ne xt]
      have hs2 : stepRegInstr (subRegProg dst src tmp) dataBits M
          ⟨2, cap, Function.update (Function.update regs tmp t) dst (d - a), dh⟩ =
          Sum.inr ⟨1, cap, Function.update (Function.update regs tmp t) dst (d - (a + 1)), dh⟩ := by
        by_cases hz : d - a = 0
        · have hz' : d - (a + 1) = 0 := by omega
          simp [stepRegInstr, subRegProg, hz, hz']
        · have hup2 :
              Function.update (Function.update (Function.update regs tmp t) dst (d - a)) dst
                (d - a - 1) =
              Function.update (Function.update regs tmp t) dst (d - (a + 1)) := by
            ext x
            by_cases xd : x = dst
            · subst xd; simp; omega
            · simp [Function.update_of_ne xd]
          simp [stepRegInstr, subRegProg, hz, hup2]
      rw [hup1] at hs1
      have htail := ih (a + 1) (by omega)
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega]
      exact RunSteps.step hs1 hcap (RunSteps.step hs2 hcap htail)
  have hs0 : stepRegInstr (subRegProg dst src tmp) dataBits M ⟨0, cap, regs, dh⟩ =
      Sum.inr ⟨1, cap, Function.update regs tmp s, dh⟩ := by
    simp [stepRegInstr, subRegProg, s]
  have hup0 : Function.update regs tmp s =
      Function.update (Function.update regs tmp s) dst (d - 0) := by
    ext x
    by_cases xd : x = dst
    · subst xd; simp [Function.update_of_ne hdt, d]
    · simp [Function.update_of_ne xd]
  rw [hup0] at hs0
  have hmain := hloop s 0 (by omega)
  rw [show (subRegProg dst src tmp).length = 3 by rfl]
  rw [show 2 * regs src + 2 = (2 * s + 1) + 1 from rfl]
  simpa [d] using RunSteps.step hs0 hcap hmain

/-- Countdown loop `while (regs r > 0) do (dec r; body)`. -/
def whileDecProg {R : ℕ} (r : Fin R) (body : List (RegInstr R)) : List (RegInstr R) :=
  [RegInstr.dec r (body.length + 2) 1] ++
    body.map (shiftInstr 1) ++
    [jumpInstr r 0]

theorem whileDecProg_length {R : ℕ} (r : Fin R) (body : List (RegInstr R)) :
    (whileDecProg r body).length = body.length + 2 := by
  simp [whileDecProg]

theorem EmbedsAt.whileDec_body {R : ℕ} (r : Fin R) (body : List (RegInstr R)) :
    EmbedsAt (whileDecProg r body) 1 body := by
  intro i hi
  have h1 : whileDecProg r body =
      RegInstr.dec r (body.length + 2) 1 :: (body.map (shiftInstr 1) ++ [jumpInstr r 0]) := by
    simp [whileDecProg]
  have hi' : i < (body.map (shiftInstr 1)).length := by simpa using hi
  rw [h1, Nat.add_comm 1 i, List.getElem?_cons_succ, List.getElem?_append_left hi']
  simp [hi]

theorem whileDecProg_run {R : ℕ} (r : Fin R) (body : List (RegInstr R))
    {dataBits : ℕ → Bool} {M maxCap stepK : ℕ}
    (Inv : ℕ → (Fin R → ℕ) → ℕ → Prop)
    (hstep : ∀ cap regs dh n, Inv cap (Function.update regs r (n + 1)) dh → cap ≤ maxCap →
      ∃ k ≤ stepK, ∃ cap' regs' dh',
        RunSteps body dataBits M maxCap k
          ⟨0, cap, Function.update regs r n, dh⟩ ⟨body.length, cap', regs', dh'⟩ ∧
        Inv cap' regs' dh' ∧ regs' r = n) :
    ∀ n cap regs dh, Inv cap regs dh → cap ≤ maxCap → regs r = n →
      ∃ k ≤ n * (stepK + 2) + 1, ∃ cap' regs' dh',
        RunSteps (whileDecProg r body) dataBits M maxCap k
          ⟨0, cap, regs, dh⟩ ⟨(whileDecProg r body).length, cap', regs', dh'⟩ ∧
        Inv cap' regs' dh' ∧ regs' r = 0 := by
  intro n
  induction n with
  | zero =>
    intro cap regs dh hinv hcap hr0
    have h0 : stepRegInstr (whileDecProg r body) dataBits M ⟨0, cap, regs, dh⟩ =
        Sum.inr ⟨(whileDecProg r body).length, cap, regs, dh⟩ := by
      simp [stepRegInstr, whileDecProg, hr0]
    exact ⟨1, by omega, cap, regs, dh, RunSteps.single h0 hcap, hinv, hr0⟩
  | succ n ih =>
    intro cap regs dh hinv hcap hrn
    have hup : Function.update regs r (n + 1) = regs := by
      ext x; by_cases hx : x = r
      · subst hx; simp [hrn]
      · simp [Function.update_of_ne hx]
    rw [← hup] at hinv
    obtain ⟨k1, hk1, cap1, regs1, dh1, hbody, hinv1, hr1⟩ := hstep cap regs dh n hinv hcap
    have hcap1 : cap1 ≤ maxCap := RunSteps.cap_le_end hbody
    obtain ⟨k2, hk2, capF, regsF, dhF, htail, hinvF, hrF⟩ :=
      ih cap1 regs1 dh1 hinv1 hcap1 hr1
    have h0 : stepRegInstr (whileDecProg r body) dataBits M ⟨0, cap, regs, dh⟩ =
        Sum.inr ⟨1, cap, Function.update regs r n, dh⟩ := by
      simp [stepRegInstr, whileDecProg, hrn]
    have hmid := RunSteps.lift 1 (EmbedsAt.whileDec_body r body) hbody
    rw [Nat.add_zero, show 1 + body.length = body.length + 1 by omega] at hmid
    have hpref : ([RegInstr.dec r (body.length + 2) 1] ++ body.map (shiftInstr 1)).length =
        body.length + 1 := by simp
    have hle : ([RegInstr.dec r (body.length + 2) 1] ++ body.map (shiftInstr 1)).length ≤
        body.length + 1 := by omega
    have hjmp_get : (whileDecProg r body)[body.length + 1]? = some (jumpInstr r 0) := by
      unfold whileDecProg
      rw [List.getElem?_append_right hle, hpref, Nat.sub_self]
      simp
    have hjmp : stepRegInstr (whileDecProg r body) dataBits M
        ⟨body.length + 1, cap1, regs1, dh1⟩ = Sum.inr ⟨0, cap1, regs1, dh1⟩ := by
      simp [stepRegInstr, hjmp_get, jumpInstr]
    have hrun_full :=
      RunSteps.step h0 hcap (RunSteps.trans hmid (RunSteps.step hjmp hcap1 htail))
    have hk_bd : (k1 + (k2 + 1)) + 1 ≤ (n + 1) * (stepK + 2) + 1 := by
      have hmul : (n + 1) * (stepK + 2) = n * (stepK + 2) + (stepK + 2) :=
        Nat.succ_mul n (stepK + 2)
      omega
    exact ⟨(k1 + (k2 + 1)) + 1, hk_bd, capF, regsF, dhF, hrun_full, hinvF, hrF⟩

/-- Multiply `regs a * regs b` into `dst`, preserving `a, b` and zeroing `ta, tb`.
Requires `regs a * regs b < cap` (and `regs b < cap` when `regs a = 0`). -/
def mulRegProg {R : ℕ} (dst a b ta tb : Fin R) : List (RegInstr R) :=
  [RegInstr.clear dst 1, RegInstr.copy a ta 2] +++
    whileDecProg ta (addRegProg dst b tb)

theorem mulRegProg_run {R : ℕ} (dst a b ta tb : Fin R)
    (h1 : dst ≠ a) (h2 : dst ≠ b) (h3 : dst ≠ ta) (h4 : dst ≠ tb)
    (h6 : b ≠ ta) (h7 : ta ≠ tb) (h8 : b ≠ tb)
    {dataBits : ℕ → Bool} {M maxCap cap dh : ℕ} {regs : Fin R → ℕ}
    (hcap : cap ≤ maxCap) (hlt : regs a * regs b < cap) :
    ∃ k ≤ regs a * (2 * regs b + 4) + 3, ∃ regs' : Fin R → ℕ,
      RunSteps (mulRegProg dst a b ta tb) dataBits M maxCap k ⟨0, cap, regs, dh⟩
        ⟨(mulRegProg dst a b ta tb).length, cap, regs', dh⟩ ∧
      regs' dst = regs a * regs b ∧
      (∀ r : Fin R, r ≠ dst → r ≠ ta → r ≠ tb → regs' r = regs r) := by
  let a0 := regs a
  let b0 := regs b
  let regs0 := Function.update (Function.update regs dst 0) ta a0
  have hpre : RunSteps [RegInstr.clear dst 1, RegInstr.copy a ta 2] dataBits M maxCap 2
      ⟨0, cap, regs, dh⟩ ⟨2, cap, regs0, dh⟩ := by
    have hs0 : stepRegInstr [RegInstr.clear dst 1, RegInstr.copy a ta 2] dataBits M
        ⟨0, cap, regs, dh⟩ = Sum.inr ⟨1, cap, Function.update regs dst 0, dh⟩ := by
      simp [stepRegInstr]
    have hs1 : stepRegInstr [RegInstr.clear dst 1, RegInstr.copy a ta 2] dataBits M
        ⟨1, cap, Function.update regs dst 0, dh⟩ =
        Sum.inr ⟨2, cap, regs0, dh⟩ := by
      simp [stepRegInstr, regs0, a0, Function.update_of_ne h1.symm]
    exact RunSteps.step hs0 hcap (RunSteps.single hs1 hcap)
  let Inv : ℕ → (Fin R → ℕ) → ℕ → Prop := fun c rf d =>
    c = cap ∧ d = dh ∧ rf b = b0 ∧ rf dst + rf ta * b0 = a0 * b0 ∧
      (∀ r : Fin R, r ≠ dst → r ≠ ta → r ≠ tb → rf r = regs r)
  obtain ⟨kloop, hkloop, capF, regsF, dhF, hloop, hinvF, hta0⟩ :=
    whileDecProg_run ta (addRegProg dst b tb) (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (stepK := 2 * b0 + 2) Inv
      (fun c rf d n hinv hcm => by
        rcases hinv with ⟨hc_eq, hd_eq, hrb, hsum, hpres⟩
        subst hc_eq hd_eq
        rw [Function.update_of_ne h6] at hrb
        rw [Function.update_of_ne h3, Function.update_self] at hsum
        have hrb_up : Function.update rf ta n b = b0 := by
          rw [Function.update_of_ne h6, hrb]
        have hrdst_up : Function.update rf ta n dst = rf dst :=
          Function.update_of_ne h3 n rf
        have hlt_add : Function.update rf ta n dst + Function.update rf ta n b < c := by
          rw [hrdst_up, hrb_up]
          have h1mul : b0 ≤ (n + 1) * b0 := Nat.le_mul_of_pos_left b0 (Nat.succ_pos n)
          dsimp only [a0, b0] at hsum hlt h1mul ⊢
          omega
        have hadd := addRegProg_run dst b tb h4 (dataBits := dataBits) (M := M)
          (maxCap := maxCap) (regs := Function.update rf ta n) (dh := d) hcm hlt_add
        rw [hrb_up] at hadd
        refine ⟨2 * b0 + 2, le_rfl, c, _, d, hadd, ?_, ?_⟩
        · refine ⟨rfl, rfl, ?_, ?_, ?_⟩
          · rw [Function.update_of_ne h2.symm, Function.update_of_ne h8, hrb_up]
          · simp only [Function.update_self]
            rw [Function.update_of_ne h3.symm, Function.update_of_ne h7,
              Function.update_self, hrdst_up]
            rw [Nat.add_mul, Nat.one_mul] at hsum
            omega
          · intro r hr_d hr_ta hr_tb
            rw [Function.update_of_ne hr_d, Function.update_of_ne hr_tb,
              Function.update_of_ne hr_ta]
            have hp := hpres r hr_d hr_ta hr_tb
            rw [Function.update_of_ne hr_ta] at hp
            exact hp
        · rw [Function.update_of_ne h3.symm, Function.update_of_ne h7,
            Function.update_self])
      a0 cap regs0 dh
      ⟨rfl, rfl,
        by simp [regs0, b0, Function.update_of_ne h6, Function.update_of_ne h2.symm],
        by simp [regs0, Function.update_of_ne h3, a0, b0],
        fun r hd hta _ => by simp [regs0, Function.update_of_ne hta, Function.update_of_ne hd]⟩
      hcap (by simp [regs0])
  rcases hinvF with ⟨hcF, hdF, _, hsumF, hpresF⟩
  subst capF dhF
  rw [hta0, Nat.zero_mul, Nat.add_zero] at hsumF
  dsimp only [a0, b0] at hkloop
  rw [Nat.add_assoc _ 2 2, show (2 : ℕ) + 2 = 4 by omega] at hkloop
  refine ⟨2 + kloop, by omega, regsF, RunSteps.of_seq hpre hloop, hsumF, hpresF⟩

/-- Integer division & remainder: `q := regs a / regs b`, `rem := regs a % regs b`, preserving
`a, b` and zeroing `tmp`. Precondition `1 ≤ regs b` and `regs a, regs b < cap`. -/
def divModRegProg {R : ℕ} (a b q rem tmp : Fin R) : List (RegInstr R) :=
  [ RegInstr.clear q 1
  , RegInstr.copy a rem 2
  , RegInstr.cmpLt rem b 7 3
  , RegInstr.copy b tmp 4
  , RegInstr.dec tmp 6 5
  , RegInstr.dec rem 4 4
  , RegInstr.inc q 2 ]

theorem divModRegProg_run {R : ℕ} (a b q rem tmp : Fin R)
    (h1 : a ≠ q) (h3 : b ≠ q) (h4 : b ≠ rem) (h5 : b ≠ tmp)
    (h6 : q ≠ rem) (h7 : q ≠ tmp) (h8 : rem ≠ tmp)
    {dataBits : ℕ → Bool} {M maxCap cap dh : ℕ} {regs : Fin R → ℕ}
    (hcap : cap ≤ maxCap) (hb_pos : 1 ≤ regs b) (hlt_a : regs a < cap) :
    ∃ k ≤ 6 * regs a + 3, ∃ regs' : Fin R → ℕ,
      RunSteps (divModRegProg a b q rem tmp) dataBits M maxCap k ⟨0, cap, regs, dh⟩
        ⟨(divModRegProg a b q rem tmp).length, cap, regs', dh⟩ ∧
      regs' q = regs a / regs b ∧ regs' rem = regs a % regs b ∧
      (∀ r : Fin R, r ≠ q → r ≠ rem → r ≠ tmp → regs' r = regs r) := by
  let a0 := regs a
  let b0 := regs b
  let regs0 := Function.update (Function.update regs q 0) rem a0
  have hpre : RunSteps (divModRegProg a b q rem tmp) dataBits M maxCap 2
      ⟨0, cap, regs, dh⟩ ⟨2, cap, regs0, dh⟩ := by
    have hs0 : stepRegInstr (divModRegProg a b q rem tmp) dataBits M ⟨0, cap, regs, dh⟩ =
        Sum.inr ⟨1, cap, Function.update regs q 0, dh⟩ := by
      simp [stepRegInstr, divModRegProg]
    have hs1 : stepRegInstr (divModRegProg a b q rem tmp) dataBits M
        ⟨1, cap, Function.update regs q 0, dh⟩ = Sum.inr ⟨2, cap, regs0, dh⟩ := by
      simp [stepRegInstr, divModRegProg, regs0, a0, Function.update_of_ne h1]
    exact RunSteps.step hs0 hcap (RunSteps.single hs1 hcap)
  have hsub_loop : ∀ (t : ℕ) (rf : Fin R → ℕ), rf rem ≥ t →
      RunSteps (divModRegProg a b q rem tmp) dataBits M maxCap (2 * t + 1)
        ⟨4, cap, Function.update rf tmp t, dh⟩
        ⟨6, cap, Function.update (Function.update rf rem (rf rem - t)) tmp 0, dh⟩ := by
    intro t
    induction t with
    | zero =>
      intro rf _
      have hs : stepRegInstr (divModRegProg a b q rem tmp) dataBits M
          ⟨4, cap, Function.update rf tmp 0, dh⟩ =
          Sum.inr ⟨6, cap, Function.update rf tmp 0, dh⟩ := by
        simp [stepRegInstr, divModRegProg]
      have hup : Function.update rf tmp 0 =
          Function.update (Function.update rf rem (rf rem - 0)) tmp 0 := by
        ext x; by_cases xt : x = tmp
        · subst xt; simp
        · by_cases xr : x = rem
          · subst xr; simp [Function.update_of_ne h8]
          · simp [Function.update_of_ne xt]
      rw [hup] at hs
      simpa using RunSteps.single hs hcap
    | succ t ih =>
      intro rf hge
      have hs4 : stepRegInstr (divModRegProg a b q rem tmp) dataBits M
          ⟨4, cap, Function.update rf tmp (t + 1), dh⟩ =
          Sum.inr ⟨5, cap, Function.update rf tmp t, dh⟩ := by
        simp [stepRegInstr, divModRegProg]
      have hpos : rf rem ≠ 0 := by omega
      have hs5 : stepRegInstr (divModRegProg a b q rem tmp) dataBits M
          ⟨5, cap, Function.update rf tmp t, dh⟩ =
          Sum.inr ⟨4, cap, Function.update (Function.update rf rem (rf rem - 1)) tmp t, dh⟩ := by
        have hup1 : Function.update (Function.update rf tmp t) rem (rf rem - 1) =
            Function.update (Function.update rf rem (rf rem - 1)) tmp t := by
          ext x; by_cases xt : x = tmp
          · subst xt; simp [Function.update_of_ne h8.symm]
          · by_cases xr : x = rem
            · subst xr; simp [Function.update_of_ne h8]
            · simp [Function.update_of_ne xt, Function.update_of_ne xr]
        simp [stepRegInstr, divModRegProg, Function.update_of_ne h8, hpos, hup1]
      have htail := ih (Function.update rf rem (rf rem - 1)) (by simp; omega)
      simp only [Function.update_self] at htail
      have hup2 : Function.update (Function.update (Function.update rf rem (rf rem - 1)) rem
          ((rf rem - 1) - t)) tmp 0 =
          Function.update (Function.update rf rem (rf rem - (t + 1))) tmp 0 := by
        ext x; by_cases xt : x = tmp
        · subst xt; simp
        · by_cases xr : x = rem
          · subst xr; simp [Function.update_of_ne h8]; omega
          · simp [Function.update_of_ne xt, Function.update_of_ne xr]
      rw [hup2] at htail
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega]
      exact RunSteps.step hs4 hcap (RunSteps.step hs5 hcap htail)
  have hmain : ∀ (m : ℕ) (rf : Fin R → ℕ), rf rem ≤ m → rf b = b0 →
      rf q * b0 + rf rem = a0 → (∀ r : Fin R, r ≠ q → r ≠ rem → r ≠ tmp → rf r = regs r) →
      ∃ k ≤ (rf rem / b0) * (2 * b0 + 4) + 1, ∃ regs' : Fin R → ℕ,
        RunSteps (divModRegProg a b q rem tmp) dataBits M maxCap k ⟨2, cap, rf, dh⟩
          ⟨7, cap, regs', dh⟩ ∧
        regs' q = a0 / b0 ∧ regs' rem = a0 % b0 ∧
        (∀ r : Fin R, r ≠ q → r ≠ rem → r ≠ tmp → regs' r = regs r) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro rf hrm hrb hsum hpres
      by_cases hlt : rf rem < b0
      · have hs2 : stepRegInstr (divModRegProg a b q rem tmp) dataBits M ⟨2, cap, rf, dh⟩ =
            Sum.inr ⟨7, cap, rf, dh⟩ := by
          simp [stepRegInstr, divModRegProg, hrb, hlt]
        have hdiv : rf q = a0 / b0 := by
          have : (rf q * b0 + rf rem) / b0 = rf q := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt,
              Nat.zero_add]
          simpa [hsum] using this.symm
        have hmod : rf rem = a0 % b0 := by
          have : (rf q * b0 + rf rem) % b0 = rf rem := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          simpa [hsum] using this.symm
        exact ⟨1, by omega, rf, RunSteps.single hs2 hcap, hdiv, hmod, hpres⟩
      · have hge : b0 ≤ rf rem := by omega
        have hs2 : stepRegInstr (divModRegProg a b q rem tmp) dataBits M ⟨2, cap, rf, dh⟩ =
            Sum.inr ⟨3, cap, rf, dh⟩ := by
          simp [stepRegInstr, divModRegProg, hrb, hlt]
        have hs3 : stepRegInstr (divModRegProg a b q rem tmp) dataBits M ⟨3, cap, rf, dh⟩ =
            Sum.inr ⟨4, cap, Function.update rf tmp b0, dh⟩ := by
          simp [stepRegInstr, divModRegProg, hrb]
        have hsub := hsub_loop b0 rf hge
        let rf1 := Function.update (Function.update rf rem (rf rem - b0)) tmp 0
        have hq_lt : rf q < cap := by
          have hqb : rf q ≤ rf q * b0 := Nat.le_mul_of_pos_right _ hb_pos
          omega
        have hs6 : stepRegInstr (divModRegProg a b q rem tmp) dataBits M ⟨6, cap, rf1, dh⟩ =
            Sum.inr ⟨2, cap, Function.update rf1 q (rf q + 1), dh⟩ := by
          have hq1 : rf1 q = rf q := by
            simp [rf1, Function.update_of_ne h7, Function.update_of_ne h6]
          simp [stepRegInstr, divModRegProg, hq1, hq_lt]
        let rf2 := Function.update rf1 q (rf q + 1)
        have hrm2 : rf2 rem = rf rem - b0 := by
          simp [rf2, rf1, Function.update_of_ne h6.symm, Function.update_of_ne h8]
        have hlt_m : rf2 rem < m := by omega
        obtain ⟨k2, hk2, regs', htail, hq', hrem', hpres'⟩ := ih (rf2 rem) hlt_m rf2 le_rfl
          (by simp [rf2, rf1, Function.update_of_ne h3, Function.update_of_ne h5,
            Function.update_of_ne h4, hrb])
          (by
            have hq2 : rf2 q = rf q + 1 := by simp [rf2]
            rw [hq2, hrm2, Nat.add_mul, Nat.one_mul]
            omega)
          (fun r hq hr ht => by
            dsimp only [rf2, rf1]
            rw [Function.update_of_ne hq, Function.update_of_ne ht, Function.update_of_ne hr]
            exact hpres r hq hr ht)
        have hdiv_step : rf rem / b0 = (rf rem - b0) / b0 + 1 := by
          rw [← Nat.sub_add_cancel hge, Nat.add_sub_cancel_right,
            Nat.add_div_right _ hb_pos]
        have hk_bd : ((2 * b0 + 1) + (k2 + 1)) + 1 + 1 ≤ (rf rem / b0) * (2 * b0 + 4) + 1 := by
          rw [hdiv_step, Nat.add_mul, Nat.one_mul]
          rw [hrm2] at hk2
          omega
        refine ⟨((2 * b0 + 1) + (k2 + 1)) + 1 + 1, hk_bd, regs',
          RunSteps.step hs2 hcap (RunSteps.step hs3 hcap
            (RunSteps.trans hsub (RunSteps.step hs6 hcap htail))), hq', hrem', hpres'⟩
  obtain ⟨kmain, hkmain, regs', hrun_main, hq', hrem', hpres'⟩ :=
    hmain a0 regs0 (by simp [regs0, a0])
      (by simp [regs0, b0, Function.update_of_ne h4, Function.update_of_ne h3])
      (by simp [regs0, a0, Function.update_of_ne h6])
      (fun r hq hr _ => by simp [regs0, Function.update_of_ne hr, Function.update_of_ne hq])
  have hrem0 : regs0 rem = a0 := by simp [regs0, a0]
  rw [hrem0] at hkmain
  have hmul_le : (a0 / b0) * (2 * b0 + 4) ≤ 6 * a0 := by
    calc (a0 / b0) * (2 * b0 + 4)
      _ ≤ (a0 / b0) * (6 * b0) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * ((a0 / b0) * b0) := by ring
      _ ≤ 6 * a0 := Nat.mul_le_mul_left 6 (Nat.div_mul_le_self a0 b0)
  rw [show (divModRegProg a b q rem tmp).length = 7 by rfl]
  dsimp only [a0, b0] at hkmain hmul_le hq' hrem'
  exact ⟨2 + kmain, by omega, regs', RunSteps.trans hpre hrun_main, hq', hrem', hpres'⟩

/-- Compute `h := Nat.clog 2 (regs x)` and `pow := 2 ^ h`, leaving `x` unchanged and `tmp := 0`.
Requires `2 * regs x < cap`. -/
def clog2RegProg {R : ℕ} (x h pow tmp : Fin R) : List (RegInstr R) :=
  [RegInstr.clear h 1, RegInstr.clear pow 2, RegInstr.inc pow 3] +++
    whileLtProg pow x ([RegInstr.inc h 1] +++ doubleRegProg pow tmp)

theorem clog2RegProg_run {R : ℕ} (x h pow tmp : Fin R)
    (h1 : x ≠ h) (h2 : x ≠ pow) (h3 : x ≠ tmp)
    (h4 : h ≠ pow) (h5 : h ≠ tmp) (h6 : pow ≠ tmp)
    {dataBits : ℕ → Bool} {M maxCap cap dh : ℕ} {regs : Fin R → ℕ}
    (hcap : cap ≤ maxCap) (hcap_pos : 2 ≤ cap) (hlt : 2 * regs x < cap) :
    ∃ k ≤ Nat.clog 2 (regs x) * (3 * regs x + 8) + 4, ∃ regs' : Fin R → ℕ,
      RunSteps (clog2RegProg x h pow tmp) dataBits M maxCap k ⟨0, cap, regs, dh⟩
        ⟨(clog2RegProg x h pow tmp).length, cap, regs', dh⟩ ∧
      regs' h = Nat.clog 2 (regs x) ∧ regs' pow = 2 ^ Nat.clog 2 (regs x) ∧
      (∀ r : Fin R, r ≠ h → r ≠ pow → r ≠ tmp → regs' r = regs r) := by
  let x0 := regs x
  let regs0 := Function.update (Function.update regs h 0) pow 1
  have hpre : RunSteps [RegInstr.clear h 1, RegInstr.clear pow 2, RegInstr.inc pow 3]
      dataBits M maxCap 3 ⟨0, cap, regs, dh⟩ ⟨3, cap, regs0, dh⟩ := by
    have hs0 : stepRegInstr [RegInstr.clear h 1, RegInstr.clear pow 2, RegInstr.inc pow 3]
        dataBits M ⟨0, cap, regs, dh⟩ = Sum.inr ⟨1, cap, Function.update regs h 0, dh⟩ := by
      simp [stepRegInstr]
    have hs1 : stepRegInstr [RegInstr.clear h 1, RegInstr.clear pow 2, RegInstr.inc pow 3]
        dataBits M ⟨1, cap, Function.update regs h 0, dh⟩ =
        Sum.inr ⟨2, cap, Function.update (Function.update regs h 0) pow 0, dh⟩ := by
      simp [stepRegInstr]
    have hs2 : stepRegInstr [RegInstr.clear h 1, RegInstr.clear pow 2, RegInstr.inc pow 3]
        dataBits M ⟨2, cap, Function.update (Function.update regs h 0) pow 0, dh⟩ =
        Sum.inr ⟨3, cap, regs0, dh⟩ := by
      have h01 : 0 < cap := by omega
      have hup : Function.update (Function.update (Function.update regs h 0) pow 0) pow 1 =
          regs0 := by
        ext r; by_cases hr : r = pow
        · subst hr; simp [regs0]
        · simp [regs0, Function.update_of_ne hr]
      simp [stepRegInstr, h01, hup]
    exact RunSteps.step hs0 hcap (RunSteps.step hs1 hcap (RunSteps.single hs2 hcap))
  let body := [RegInstr.inc h 1] +++ doubleRegProg pow tmp
  let Inv : ℕ → (Fin R → ℕ) → ℕ → Prop := fun c rf d =>
    c = cap ∧ d = dh ∧ rf x = x0 ∧ rf pow = 2 ^ rf h ∧
      (rf h = 0 ∨ 2 ^ (rf h - 1) < x0) ∧
      (∀ r : Fin R, r ≠ h → r ≠ pow → r ≠ tmp → rf r = regs r)
  let meas : ℕ → (Fin R → ℕ) → ℕ → ℕ := fun _ rf _ => Nat.clog 2 x0 - rf h
  have hbody_step : ∀ c rf d, Inv c rf d → c ≤ maxCap → rf pow < rf x →
      ∃ k ≤ 3 * x0 + 6, ∃ c' rf' d',
        RunSteps body dataBits M maxCap k ⟨0, c, rf, d⟩ ⟨body.length, c', rf', d'⟩ ∧
        Inv c' rf' d' ∧ meas c' rf' d' < meas c rf d := by
    intro c rf d hinv hcm hlt_px
    rcases hinv with ⟨hc_eq, hd_eq, hrx, hpow, hprev, hpres⟩
    subst c d
    have hlt_h : rf h < cap := by
      have hle_pow : rf h < 2 ^ rf h := Nat.lt_two_pow_self
      omega
    have hs0 : stepRegInstr [RegInstr.inc h 1] dataBits M ⟨0, cap, rf, dh⟩ =
        Sum.inr ⟨1, cap, Function.update rf h (rf h + 1), dh⟩ := by
      simp [stepRegInstr, hlt_h]
    have hlt_2p : 2 * Function.update rf h (rf h + 1) pow < cap := by
      rw [Function.update_of_ne h4.symm, hpow]
      omega
    have hdbl := doubleRegProg_run pow tmp h6 (dataBits := dataBits) (M := M) (maxCap := maxCap)
      (regs := Function.update rf h (rf h + 1)) (dh := dh) hcm hlt_2p
    let rf' := Function.update
      (Function.update (Function.update rf h (rf h + 1)) tmp 0) pow
      (2 * Function.update rf h (rf h + 1) pow)
    have hpow' : rf' pow = 2 ^ (rf h + 1) := by
      simp [rf', Function.update_of_ne h4.symm, hpow, pow_succ']
    have hh' : rf' h = rf h + 1 := by
      simp [rf', Function.update_of_ne h4, Function.update_of_ne h5]
    have hrx' : rf' x = x0 := by
      simp [rf', Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h1, hrx]
    have hrun_b := RunSteps.of_seq (RunSteps.single hs0 hcm) hdbl
    have hk_bd : 1 + (3 * Function.update rf h (rf h + 1) pow + 3) ≤ 3 * x0 + 6 := by
      rw [Function.update_of_ne h4.symm]
      omega
    have hlt_clog : rf h < Nat.clog 2 x0 := by
      by_contra hge
      have hle_c : Nat.clog 2 x0 ≤ rf h := by omega
      have hx_le : x0 ≤ 2 ^ Nat.clog 2 x0 := Nat.le_pow_clog (by omega) x0
      have hpow_le : 2 ^ Nat.clog 2 x0 ≤ 2 ^ rf h := Nat.pow_le_pow_right (by omega) hle_c
      omega
    refine ⟨_, hk_bd, cap, rf', dh, hrun_b, ?_, ?_⟩
    · refine ⟨rfl, rfl, hrx', ?_, Or.inr ?_, ?_⟩
      · rw [hh', hpow']
      · rw [hh', Nat.add_sub_cancel, ← hpow]; omega
      · intro r hr_h hr_p hr_t
        dsimp only [rf']
        rw [Function.update_of_ne hr_p, Function.update_of_ne hr_t, Function.update_of_ne hr_h]
        exact hpres r hr_h hr_p hr_t
    · dsimp only [meas]
      rw [hh']
      omega
  obtain ⟨kloop, hkloop, capF, regsF, dhF, hloop, hinvF, hgeF⟩ :=
    whileLtProg_run pow x body Inv meas hbody_step (Nat.clog 2 x0) cap regs0 dh
      (by simp [meas])
      ⟨rfl, rfl, by simp [regs0, x0, Function.update_of_ne h2, Function.update_of_ne h1],
        by simp [regs0, Function.update_of_ne h4],
        Or.inl (by simp [regs0, Function.update_of_ne h4]),
      fun r hr_h hr_p _ => by
        simp [regs0, Function.update_of_ne hr_p, Function.update_of_ne hr_h]⟩
      hcap
  rcases hinvF with ⟨hcF, hdF, hrxF, hpowF, hprevF, hpresF⟩
  subst capF dhF
  have hclog : regsF h = Nat.clog 2 x0 := by
    rw [hrxF] at hgeF
    have hle1 : Nat.clog 2 x0 ≤ regsF h :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr (by rwa [← hpowF])
    have hle2 : regsF h ≤ Nat.clog 2 x0 := by
      rcases hprevF with hh0 | hlt_prev
      · omega
      · by_contra hlt_c
        have hle_p : Nat.clog 2 x0 ≤ regsF h - 1 := by omega
        have hx : x0 ≤ 2 ^ Nat.clog 2 x0 := Nat.le_pow_clog (by omega) x0
        have hp : 2 ^ Nat.clog 2 x0 ≤ 2 ^ (regsF h - 1) := Nat.pow_le_pow_right (by omega) hle_p
        omega
    exact le_antisymm hle2 hle1
  dsimp only [x0] at hkloop hclog
  rw [Nat.add_assoc _ 6 2, show (6 : ℕ) + 2 = 8 by omega] at hkloop
  refine ⟨3 + kloop, by omega, regsF, RunSteps.of_seq hpre hloop, hclog, ?_, hpresF⟩
  rw [hpowF, hclog]

/-- Load compile-time constant `n` into `dst` in `O(log n)` instructions (`tmp` scratch).
Requires `n < cap`. -/
def loadConstProg {R : ℕ} (dst tmp : Fin R) : ℕ → List (RegInstr R)
  | 0 => [RegInstr.clear dst 1]
  | n + 1 =>
    have _ : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
    loadConstProg dst tmp ((n + 1) / 2) +++
      doubleRegProg dst tmp +++
      (if (n + 1) % 2 = 1 then [RegInstr.inc dst 1] else [])

theorem loadConstProg_run {R : ℕ} (dst tmp : Fin R) (hne : dst ≠ tmp) :
    ∀ (n : ℕ) {dataBits : ℕ → Bool} {M maxCap cap dh : ℕ} {regs : Fin R → ℕ},
      cap ≤ maxCap → n < cap →
      ∃ k ≤ 8 * n + 4, ∃ regs' : Fin R → ℕ,
        RunSteps (loadConstProg dst tmp n) dataBits M maxCap k ⟨0, cap, regs, dh⟩
          ⟨(loadConstProg dst tmp n).length, cap, regs', dh⟩ ∧
        regs' dst = n ∧ (∀ r : Fin R, r ≠ dst → r ≠ tmp → regs' r = regs r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro dataBits M maxCap cap dh regs hcap hlt
    cases n with
    | zero =>
      have hs0 : stepRegInstr (loadConstProg dst tmp 0) dataBits M ⟨0, cap, regs, dh⟩ =
          Sum.inr ⟨1, cap, Function.update regs dst 0, dh⟩ := by
        simp [stepRegInstr, loadConstProg]
      refine ⟨1, by omega, Function.update regs dst 0, ?_, by simp,
        fun r hd _ => Function.update_of_ne hd _ _⟩
      simpa [loadConstProg] using RunSteps.single hs0 hcap
    | succ m =>
      let n' := m + 1
      have hdiv_lt : n' / 2 < n' := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      obtain ⟨k1, hk1, regs1, hrun1, hr1, hpres1⟩ :=
        ih (n' / 2) hdiv_lt (dataBits := dataBits) (M := M) (maxCap := maxCap) (dh := dh)
          (regs := regs) hcap (by omega)
      have hlt2 : 2 * regs1 dst < cap := by rw [hr1]; omega
      have hdbl := doubleRegProg_run dst tmp hne (dataBits := dataBits) (M := M)
        (maxCap := maxCap) (regs := regs1) (dh := dh) hcap hlt2
      let regs2 := Function.update (Function.update regs1 tmp 0) dst (2 * regs1 dst)
      have hr2 : regs2 dst = 2 * (n' / 2) := by simp [regs2, hr1]
      by_cases hodd : n' % 2 = 1
      · have hs_inc : stepRegInstr [RegInstr.inc dst 1] dataBits M ⟨0, cap, regs2, dh⟩ =
            Sum.inr ⟨1, cap, Function.update regs2 dst (regs2 dst + 1), dh⟩ := by
          simp [stepRegInstr, hr2, show 2 * (n' / 2) < cap by omega]
        have hrun_full :=
          RunSteps.of_seq hrun1 (RunSteps.of_seq hdbl (RunSteps.single hs_inc hcap))
        have hlen_eq : loadConstProg dst tmp (m + 1) =
            loadConstProg dst tmp (n' / 2) +++ doubleRegProg dst tmp +++ [RegInstr.inc dst 1] := by
          simp [loadConstProg, n', hodd]
        have hbd : k1 + (3 * regs1 dst + 3 + 1) ≤ 8 * (m + 1) + 4 := by
          rw [hr1]; omega
        refine ⟨k1 + (3 * regs1 dst + 3 + 1), hbd, Function.update regs2 dst (regs2 dst + 1), ?_,
          ?_, ?_⟩
        · simpa [hlen_eq, appendProg_length, Nat.add_assoc] using hrun_full
        · simp [hr2]; omega
        · intro r hd ht
          dsimp only [regs2]
          rw [Function.update_of_ne hd, Function.update_of_ne hd, Function.update_of_ne ht]
          exact hpres1 r hd ht
      · have hrun_full := RunSteps.of_seq hrun1 hdbl
        have hlen_eq : loadConstProg dst tmp (m + 1) =
            loadConstProg dst tmp (n' / 2) +++ doubleRegProg dst tmp := by
          simp [loadConstProg, n', hodd, appendProg]
        have hbd : k1 + (3 * regs1 dst + 3) ≤ 8 * (m + 1) + 4 := by
          rw [hr1]; omega
        refine ⟨k1 + (3 * regs1 dst + 3), hbd, regs2, ?_, ?_, ?_⟩
        · simpa [hlen_eq] using hrun_full
        · rw [hr2]; omega
        · intro r hd ht
          dsimp only [regs2]
          rw [Function.update_of_ne hd, Function.update_of_ne ht]
          exact hpres1 r hd ht

/-- Single doubling step for capacity: adds `4 * regs rCnt` rows and doubles `rCnt`. -/
def doubleCapStep {R : ℕ} (rCnt rIdx : Fin R) : List (RegInstr R) :=
  [RegInstr.clear rIdx 1] +++
    whileLtProg rIdx rCnt
      [RegInstr.allocRow 1, RegInstr.allocRow 2, RegInstr.allocRow 3,
        RegInstr.allocRow 4, RegInstr.inc rIdx 5] +++
    doubleRegProg rCnt rIdx

def allocPow2Loop {R : ℕ} (rCnt rIdx : Fin R) : ℕ → List (RegInstr R)
  | 0 => []
  | L + 1 => allocPow2Loop rCnt rIdx L +++ doubleCapStep rCnt rIdx

/-- Allocate `4 * 2 ^ L` work-tape rows in `O(L)` instructions and `O(2^L)` steps,
setting `rCnt := 2 ^ L` (`rIdx` scratch). -/
def allocPow2Prog {R : ℕ} (L : ℕ) (rCnt rIdx : Fin R) : List (RegInstr R) :=
  [RegInstr.allocRow 1, RegInstr.allocRow 2, RegInstr.allocRow 3, RegInstr.allocRow 4,
    RegInstr.clear rCnt 5, RegInstr.inc rCnt 6] +++ allocPow2Loop rCnt rIdx L

theorem doubleCapStep_run {R : ℕ} (rCnt rIdx : Fin R) (hne : rCnt ≠ rIdx)
    {dataBits : ℕ → Bool} {M maxCap dh C : ℕ} {regs : Fin R → ℕ}
    (hC : 1 ≤ C) (hrC : regs rCnt = C) (hcap_bd : 8 * C ≤ maxCap) :
    ∃ k ≤ 10 * C + 5, ∃ regs' : Fin R → ℕ,
      RunSteps (doubleCapStep rCnt rIdx) dataBits M maxCap k ⟨0, 4 * C, regs, dh⟩
        ⟨(doubleCapStep rCnt rIdx).length, 8 * C, regs', dh⟩ ∧
      regs' rCnt = 2 * C ∧ (∀ r : Fin R, r ≠ rCnt → r ≠ rIdx → regs' r = regs r) := by
  have hcap0 : 4 * C ≤ maxCap := by omega
  let regs0 := Function.update regs rIdx 0
  have hpre : stepRegInstr [RegInstr.clear rIdx 1] dataBits M ⟨0, 4 * C, regs, dh⟩ =
      Sum.inr ⟨1, 4 * C, regs0, dh⟩ := by
    simp [stepRegInstr, regs0]
  let body :=
    [RegInstr.allocRow 1, RegInstr.allocRow 2, RegInstr.allocRow 3,
      RegInstr.allocRow 4, RegInstr.inc rIdx 5]
  let Inv : ℕ → (Fin R → ℕ) → ℕ → Prop := fun c rf d =>
    d = dh ∧ rf rCnt = C ∧ rf rIdx ≤ C ∧ c = 4 * C + 4 * rf rIdx ∧
      (∀ r : Fin R, r ≠ rCnt → r ≠ rIdx → rf r = regs r)
  let meas : ℕ → (Fin R → ℕ) → ℕ → ℕ := fun _ rf _ => C - rf rIdx
  have hbody : ∀ c rf d, Inv c rf d → c ≤ maxCap → rf rIdx < rf rCnt →
      ∃ k ≤ 5, ∃ c' rf' d',
        RunSteps body dataBits M maxCap k ⟨0, c, rf, d⟩ ⟨body.length, c', rf', d'⟩ ∧
        Inv c' rf' d' ∧ meas c' rf' d' < meas c rf d := by
    intro c rf d hinv hcm hlt
    rcases hinv with ⟨hd_eq, hrc, hle, hc_eq, hpres⟩
    subst d c
    have hlt_c : rf rIdx < 4 * C + 4 * rf rIdx + 4 := by omega
    have ha0 : stepRegInstr body dataBits M ⟨0, 4 * C + 4 * rf rIdx, rf, dh⟩ =
        Sum.inr ⟨1, 4 * C + 4 * rf rIdx + 1, rf, dh⟩ := by
      simp [stepRegInstr, body]
    have ha1 : stepRegInstr body dataBits M ⟨1, 4 * C + 4 * rf rIdx + 1, rf, dh⟩ =
        Sum.inr ⟨2, 4 * C + 4 * rf rIdx + 2, rf, dh⟩ := by
      simp [stepRegInstr, body]
    have ha2 : stepRegInstr body dataBits M ⟨2, 4 * C + 4 * rf rIdx + 2, rf, dh⟩ =
        Sum.inr ⟨3, 4 * C + 4 * rf rIdx + 3, rf, dh⟩ := by
      simp [stepRegInstr, body]
    have ha3 : stepRegInstr body dataBits M ⟨3, 4 * C + 4 * rf rIdx + 3, rf, dh⟩ =
        Sum.inr ⟨4, 4 * C + 4 * rf rIdx + 4, rf, dh⟩ := by
      simp [stepRegInstr, body]
    have ha4 : stepRegInstr body dataBits M ⟨4, 4 * C + 4 * rf rIdx + 4, rf, dh⟩ =
        Sum.inr ⟨5, 4 * C + 4 * rf rIdx + 4, Function.update rf rIdx (rf rIdx + 1), dh⟩ := by
      simp [stepRegInstr, body, hlt_c]
    have hcm1 : 4 * C + 4 * rf rIdx + 1 ≤ maxCap := by omega
    have hcm2 : 4 * C + 4 * rf rIdx + 2 ≤ maxCap := by omega
    have hcm3 : 4 * C + 4 * rf rIdx + 3 ≤ maxCap := by omega
    have hcm4 : 4 * C + 4 * rf rIdx + 4 ≤ maxCap := by omega
    have hrun5 : RunSteps body dataBits M maxCap 5
        ⟨0, 4 * C + 4 * rf rIdx, rf, dh⟩
        ⟨body.length, 4 * C + 4 * (rf rIdx + 1), Function.update rf rIdx (rf rIdx + 1), dh⟩ := by
      rw [show body.length = 5 by rfl, show 4 * C + 4 * (rf rIdx + 1) = 4 * C + 4 * rf rIdx + 4 by
        omega]
      exact RunSteps.step ha0 hcm1 (RunSteps.step ha1 hcm2 (RunSteps.step ha2 hcm3
        (RunSteps.step ha3 hcm4 (RunSteps.single ha4 hcm4))))
    refine ⟨5, le_rfl, 4 * C + 4 * (rf rIdx + 1), Function.update rf rIdx (rf rIdx + 1), dh, hrun5,
      ⟨rfl, by simp [Function.update_of_ne hne, hrc], by simp; omega, by simp,
        fun r hr1 hr2 => by rw [Function.update_of_ne hr2]; exact hpres r hr1 hr2⟩,
      by dsimp only [meas]; simp; omega⟩
  obtain ⟨kloop, hkloop, cap1, regs1, dh1, hloop, hinv1, hge1⟩ :=
    whileLtProg_run rIdx rCnt body Inv meas hbody C (4 * C) regs0 dh
      (by simp [meas])
      ⟨rfl, by simp [regs0, Function.update_of_ne hne, hrC], by simp [regs0],
        by simp [regs0], fun r hr1 hr2 => by simp [regs0, Function.update_of_ne hr2]⟩
      hcap0
  rcases hinv1 with ⟨hd1, hrc1, hle1, hcap1_eq, hpres1⟩
  subst dh1 cap1
  have heq_idx : regs1 rIdx = C := by omega
  have hcap1_eq : 4 * C + 4 * regs1 rIdx = 8 * C := by rw [heq_idx]; omega
  rw [hcap1_eq] at hloop
  have hlt_dbl : 2 * regs1 rCnt < 8 * C := by rw [hrc1]; omega
  have hdbl := doubleRegProg_run rCnt rIdx hne (dataBits := dataBits) (M := M) (maxCap := maxCap)
    (regs := regs1) (dh := dh) hcap_bd hlt_dbl
  let regs2 := Function.update (Function.update regs1 rIdx 0) rCnt (2 * regs1 rCnt)
  have hrun_full := RunSteps.of_seq (RunSteps.single hpre hcap0) (RunSteps.of_seq hloop hdbl)
  have hk_bd : 1 + (kloop + (3 * regs1 rCnt + 3)) ≤ 10 * C + 5 := by
    rw [hrc1]
    omega
  refine ⟨1 + (kloop + (3 * regs1 rCnt + 3)), hk_bd, regs2, ?_, by simp [regs2, hrc1], ?_⟩
  · simpa [doubleCapStep, appendProg_length, Nat.add_assoc] using hrun_full
  · intro r hr1 hr2
    dsimp only [regs2]
    rw [Function.update_of_ne hr1, Function.update_of_ne hr2]
    exact hpres1 r hr1 hr2

theorem allocPow2Prog_run {R : ℕ} (rCnt rIdx : Fin R) (hne : rCnt ≠ rIdx) :
    ∀ (L : ℕ) {dataBits : ℕ → Bool} {M maxCap dh : ℕ} {regs : Fin R → ℕ},
      4 * 2 ^ L ≤ maxCap →
      ∃ k ≤ 15 * 2 ^ L + 6, ∃ regs' : Fin R → ℕ,
        RunSteps (allocPow2Prog L rCnt rIdx) dataBits M maxCap k ⟨0, 0, regs, dh⟩
          ⟨(allocPow2Prog L rCnt rIdx).length, 4 * 2 ^ L, regs', dh⟩ ∧
        regs' rCnt = 2 ^ L ∧ (∀ r : Fin R, r ≠ rCnt → r ≠ rIdx → regs' r = regs r) := by
  have hloop : ∀ (L : ℕ) {dataBits : ℕ → Bool} {M maxCap dh : ℕ} {regs : Fin R → ℕ},
      4 * 2 ^ L ≤ maxCap → regs rCnt = 1 →
      ∃ k ≤ 15 * 2 ^ L, ∃ regs' : Fin R → ℕ,
        RunSteps (allocPow2Loop rCnt rIdx L) dataBits M maxCap k ⟨0, 4, regs, dh⟩
          ⟨(allocPow2Loop rCnt rIdx L).length, 4 * 2 ^ L, regs', dh⟩ ∧
        regs' rCnt = 2 ^ L ∧ (∀ r : Fin R, r ≠ rCnt → r ≠ rIdx → regs' r = regs r) := by
    intro L
    induction L with
    | zero =>
      intro dataBits M maxCap dh regs hmax hrc
      exact ⟨0, by omega, regs, RunSteps.refl _ (by simpa using hmax), by simpa using hrc,
        fun _ _ _ => rfl⟩
    | succ L ih =>
      intro dataBits M maxCap dh regs hmax hrc
      have hmaxL : 4 * 2 ^ L ≤ maxCap := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_succ L)
        omega
      obtain ⟨k1, hk1, regs1, hrun1, hr1, hpres1⟩ := ih hmaxL hrc
      have hmax' : 8 * 2 ^ L ≤ maxCap := by
        rw [pow_succ'] at hmax
        omega
      obtain ⟨k2, hk2, regs2, hrun2, hr2, hpres2⟩ :=
        doubleCapStep_run rCnt rIdx hne (C := 2 ^ L) Nat.one_le_two_pow hr1 hmax'
      have hrun_full := RunSteps.of_seq hrun1 hrun2
      have hpow_eq : 8 * 2 ^ L = 4 * 2 ^ (L + 1) := by rw [pow_succ']; ring
      have hpow_eq2 : 2 * 2 ^ L = 2 ^ (L + 1) := by rw [pow_succ']
      have hk_bd : k1 + k2 ≤ 15 * 2 ^ (L + 1) := by
        rw [pow_succ']
        have hpos := Nat.one_le_two_pow (n := L)
        omega
      refine ⟨k1 + k2, hk_bd, regs2, ?_, ?_, ?_⟩
      · simpa [allocPow2Loop, appendProg_length, hpow_eq] using hrun_full
      · rw [hr2, hpow_eq2]
      · intro r hr_c hr_i
        exact (hpres2 r hr_c hr_i).trans (hpres1 r hr_c hr_i)
  intro L dataBits M maxCap dh regs hmax
  let p0 : List (RegInstr R) :=
    [RegInstr.allocRow 1, RegInstr.allocRow 2, RegInstr.allocRow 3, RegInstr.allocRow 4,
      RegInstr.clear rCnt 5, RegInstr.inc rCnt 6]
  have hmax4 : 4 ≤ maxCap := by
    have := Nat.one_le_two_pow (n := L)
    omega
  have ha0 : stepRegInstr p0 dataBits M ⟨0, 0, regs, dh⟩ = Sum.inr ⟨1, 1, regs, dh⟩ := by
    simp [stepRegInstr, p0]
  have ha1 : stepRegInstr p0 dataBits M ⟨1, 1, regs, dh⟩ = Sum.inr ⟨2, 2, regs, dh⟩ := by
    simp [stepRegInstr, p0]
  have ha2 : stepRegInstr p0 dataBits M ⟨2, 2, regs, dh⟩ = Sum.inr ⟨3, 3, regs, dh⟩ := by
    simp [stepRegInstr, p0]
  have ha3 : stepRegInstr p0 dataBits M ⟨3, 3, regs, dh⟩ = Sum.inr ⟨4, 4, regs, dh⟩ := by
    simp [stepRegInstr, p0]
  have ha4 : stepRegInstr p0 dataBits M ⟨4, 4, regs, dh⟩ =
      Sum.inr ⟨5, 4, Function.update regs rCnt 0, dh⟩ := by
    simp [stepRegInstr, p0]
  have ha5 : stepRegInstr p0 dataBits M ⟨5, 4, Function.update regs rCnt 0, dh⟩ =
      Sum.inr ⟨6, 4, Function.update regs rCnt 1, dh⟩ := by
    simp [stepRegInstr, p0, Function.update_idem]
  have h1m : 1 ≤ maxCap := by omega
  have h2m : 2 ≤ maxCap := by omega
  have h3m : 3 ≤ maxCap := by omega
  have hrun0 : RunSteps p0 dataBits M maxCap 6 ⟨0, 0, regs, dh⟩
      ⟨p0.length, 4, Function.update regs rCnt 1, dh⟩ := by
    rw [show p0.length = 6 by rfl]
    exact RunSteps.step ha0 h1m (RunSteps.step ha1 h2m (RunSteps.step ha2 h3m
      (RunSteps.step ha3 hmax4 (RunSteps.step ha4 hmax4
        (RunSteps.single ha5 hmax4)))))
  obtain ⟨k1, hk1, regs', hrun1, hr', hpres'⟩ :=
    hloop L (regs := Function.update regs rCnt 1) hmax (by simp)
  refine ⟨6 + k1, by omega, regs', RunSteps.of_seq hrun0 hrun1, hr', fun r hc hi => ?_⟩
  rw [hpres' r hc hi, Function.update_of_ne hc]

/-- Measure input length `M` into `rM` while allocating `4 * M` rows. Requires `1 ≤ cap₀` and
`cap₀ + 4 * M ≤ maxCap`. -/
def scanLenAlloc4Prog {R : ℕ} (rM : Fin R) : List (RegInstr R) :=
  [ RegInstr.clear rM 1
  , RegInstr.dataReset 2
  , RegInstr.dataStep 3 3 8
  , RegInstr.allocRow 4
  , RegInstr.allocRow 5
  , RegInstr.allocRow 6
  , RegInstr.allocRow 7
  , RegInstr.inc rM 2 ]

theorem scanLenAlloc4Prog_run {R : ℕ} (rM : Fin R)
    {dataBits : ℕ → Bool} {M maxCap cap₀ dh : ℕ} {regs : Fin R → ℕ}
    (hcap_pos : 1 ≤ cap₀) (hcap_bd : cap₀ + 4 * M ≤ maxCap) :
    RunSteps (scanLenAlloc4Prog rM) dataBits M maxCap (6 * M + 3) ⟨0, cap₀, regs, dh⟩
      ⟨(scanLenAlloc4Prog rM).length, cap₀ + 4 * M, Function.update regs rM M, M + 1⟩ := by
  have hloop : ∀ (t a : ℕ), t + a = M →
      RunSteps (scanLenAlloc4Prog rM) dataBits M maxCap (6 * t + 1)
        ⟨2, cap₀ + 4 * a, Function.update regs rM a, a + 1⟩
        ⟨8, cap₀ + 4 * M, Function.update regs rM M, M + 1⟩ := by
    intro t
    induction t with
    | zero =>
      intro a ha
      have haM : a = M := by omega
      have hs : stepRegInstr (scanLenAlloc4Prog rM) dataBits M
          ⟨2, cap₀ + 4 * a, Function.update regs rM a, a + 1⟩ =
          Sum.inr ⟨8, cap₀ + 4 * M, Function.update regs rM M, M + 1⟩ := by
        rw [haM]
        simp [stepRegInstr, scanLenAlloc4Prog]
      have hcM : cap₀ + 4 * M ≤ maxCap := hcap_bd
      simpa using RunSteps.single hs hcM
    | succ t ih =>
      intro a ha
      have haM : a + 1 ≤ M := by omega
      have hs2 : stepRegInstr (scanLenAlloc4Prog rM) dataBits M
          ⟨2, cap₀ + 4 * a, Function.update regs rM a, a + 1⟩ =
          Sum.inr ⟨3, cap₀ + 4 * a, Function.update regs rM a, a + 2⟩ := by
        simp [stepRegInstr, scanLenAlloc4Prog, haM]
      have hs3 : stepRegInstr (scanLenAlloc4Prog rM) dataBits M
          ⟨3, cap₀ + 4 * a, Function.update regs rM a, a + 2⟩ =
          Sum.inr ⟨4, cap₀ + 4 * a + 1, Function.update regs rM a, a + 2⟩ := by
        simp [stepRegInstr, scanLenAlloc4Prog]
      have hs4 : stepRegInstr (scanLenAlloc4Prog rM) dataBits M
          ⟨4, cap₀ + 4 * a + 1, Function.update regs rM a, a + 2⟩ =
          Sum.inr ⟨5, cap₀ + 4 * a + 2, Function.update regs rM a, a + 2⟩ := by
        simp [stepRegInstr, scanLenAlloc4Prog]
      have hs5 : stepRegInstr (scanLenAlloc4Prog rM) dataBits M
          ⟨5, cap₀ + 4 * a + 2, Function.update regs rM a, a + 2⟩ =
          Sum.inr ⟨6, cap₀ + 4 * a + 3, Function.update regs rM a, a + 2⟩ := by
        simp [stepRegInstr, scanLenAlloc4Prog]
      have hs6 : stepRegInstr (scanLenAlloc4Prog rM) dataBits M
          ⟨6, cap₀ + 4 * a + 3, Function.update regs rM a, a + 2⟩ =
          Sum.inr ⟨7, cap₀ + 4 * a + 4, Function.update regs rM a, a + 2⟩ := by
        simp [stepRegInstr, scanLenAlloc4Prog]
      have hlt_inc : a < cap₀ + 4 * (a + 1) := by omega
      have hs7 : stepRegInstr (scanLenAlloc4Prog rM) dataBits M
          ⟨7, cap₀ + 4 * a + 4, Function.update regs rM a, a + 2⟩ =
          Sum.inr ⟨2, cap₀ + 4 * (a + 1), Function.update regs rM (a + 1), a + 2⟩ := by
        simp [stepRegInstr, scanLenAlloc4Prog, Function.update_idem,
          show cap₀ + 4 * a + 4 = cap₀ + 4 * (a + 1) by omega, hlt_inc]
      have htail := ih (a + 1) (by omega)
      have hc0 : cap₀ + 4 * a ≤ maxCap := by omega
      have hc1 : cap₀ + 4 * a + 1 ≤ maxCap := by omega
      have hc2 : cap₀ + 4 * a + 2 ≤ maxCap := by omega
      have hc3 : cap₀ + 4 * a + 3 ≤ maxCap := by omega
      have hc4 : cap₀ + 4 * (a + 1) ≤ maxCap := by omega
      rw [show 6 * (t + 1) + 1 = (6 * t + 1) + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      exact RunSteps.step hs2 hc0 (RunSteps.step hs3 hc1
        (RunSteps.step hs4 hc2 (RunSteps.step hs5 hc3
          (RunSteps.step hs6 hc4 (RunSteps.step hs7 hc4 htail)))))
  have hs0 : stepRegInstr (scanLenAlloc4Prog rM) dataBits M ⟨0, cap₀, regs, dh⟩ =
      Sum.inr ⟨1, cap₀, Function.update regs rM 0, dh⟩ := by
    simp [stepRegInstr, scanLenAlloc4Prog]
  have hs1 : stepRegInstr (scanLenAlloc4Prog rM) dataBits M
      ⟨1, cap₀, Function.update regs rM 0, dh⟩ =
      Sum.inr ⟨2, cap₀ + 4 * 0, Function.update regs rM 0, 0 + 1⟩ := by
    simp [stepRegInstr, scanLenAlloc4Prog]
  have hc0 : cap₀ ≤ maxCap := by omega
  have hc0' : cap₀ + 4 * 0 ≤ maxCap := by omega
  rw [show (scanLenAlloc4Prog rM).length = 8 by rfl]
  rw [show 6 * M + 3 = (6 * M + 1) + 1 + 1 by omega]
  exact RunSteps.step hs0 hc0 (RunSteps.step hs1 hc0' (hloop M 0 (by omega)))

/-- Read `if regs offReg < M then dataBits (regs offReg) else false` into `dstReg ∈ {0, 1}`,
zeroing `tmp`. Requires `1 ≤ cap`. -/
def readBitProg {R : ℕ} (offReg dstReg tmp : Fin R) : List (RegInstr R) :=
  [ RegInstr.dataReset 1
  , RegInstr.copy offReg tmp 2
  , RegInstr.dec tmp 4 3
  , RegInstr.dataStep 2 2 2
  , RegInstr.dataStep 5 6 5
  , RegInstr.clear dstReg 8
  , RegInstr.clear dstReg 7
  , RegInstr.inc dstReg 8 ]

theorem readBitProg_run {R : ℕ} (offReg dstReg tmp : Fin R)
    {dataBits : ℕ → Bool} {M maxCap cap dh : ℕ} {regs : Fin R → ℕ}
    (hcap : cap ≤ maxCap) (hcap_pos : 1 ≤ cap) :
    ∃ k ≤ 2 * regs offReg + 6, ∃ dh', dh' ≤ M + 1 ∧
      RunSteps (readBitProg offReg dstReg tmp) dataBits M maxCap k ⟨0, cap, regs, dh⟩
        ⟨(readBitProg offReg dstReg tmp).length, cap,
          Function.update (Function.update regs tmp 0) dstReg
            (if regs offReg < M ∧ dataBits (regs offReg) then 1 else 0), dh'⟩ := by
  let off := regs offReg
  let regs0 := Function.update regs tmp off
  have hloop : ∀ t a, t + a = off →
      RunSteps (readBitProg offReg dstReg tmp) dataBits M maxCap (2 * t)
        ⟨2, cap, Function.update regs tmp t, min (a + 1) (M + 1)⟩
        ⟨2, cap, Function.update regs tmp 0, min (off + 1) (M + 1)⟩ := by
    intro t
    induction t with
    | zero =>
      intro a ha
      have hao : a = off := by omega
      subst hao
      exact RunSteps.refl _ hcap
    | succ t ih =>
      intro a ha
      have hs2 : stepRegInstr (readBitProg offReg dstReg tmp) dataBits M
          ⟨2, cap, Function.update regs tmp (t + 1), min (a + 1) (M + 1)⟩ =
          Sum.inr ⟨3, cap, Function.update regs tmp t, min (a + 1) (M + 1)⟩ := by
        simp [stepRegInstr, readBitProg, Function.update_idem]
      have hpos_dh : min (a + 1) (M + 1) ≠ 0 := by omega
      have hs3 : stepRegInstr (readBitProg offReg dstReg tmp) dataBits M
          ⟨3, cap, Function.update regs tmp t, min (a + 1) (M + 1)⟩ =
          Sum.inr ⟨2, cap, Function.update regs tmp t, min (a + 1 + 1) (M + 1)⟩ := by
        by_cases haM : a < M
        · simp [stepRegInstr, readBitProg, haM]
          omega
        · simp [stepRegInstr, readBitProg, haM]
          omega
      have htail := ih (a + 1) (by omega)
      rw [show 2 * (t + 1) = (2 * t) + 1 + 1 by omega]
      exact RunSteps.step hs2 hcap (RunSteps.step hs3 hcap htail)
  have hs0 : stepRegInstr (readBitProg offReg dstReg tmp) dataBits M ⟨0, cap, regs, dh⟩ =
      Sum.inr ⟨1, cap, regs, 1⟩ := by
    simp [stepRegInstr, readBitProg]
  have hs1 : stepRegInstr (readBitProg offReg dstReg tmp) dataBits M ⟨1, cap, regs, 1⟩ =
      Sum.inr ⟨2, cap, regs0, min (0 + 1) (M + 1)⟩ := by
    simp [stepRegInstr, readBitProg, regs0, off]
  have hmid := hloop off 0 (by omega)
  have hs2_done : stepRegInstr (readBitProg offReg dstReg tmp) dataBits M
      ⟨2, cap, Function.update regs tmp 0, min (off + 1) (M + 1)⟩ =
      Sum.inr ⟨4, cap, Function.update regs tmp 0, min (off + 1) (M + 1)⟩ := by
    simp [stepRegInstr, readBitProg]
  rw [show (readBitProg offReg dstReg tmp).length = 8 by rfl]
  by_cases hltM : off < M
  · have hleM : min (off + 1) (M + 1) ≤ M := by omega
    have hmin_eq : min (off + 1) (M + 1) = off + 1 := by omega
    rw [hmin_eq] at hleM
    have hne0 : cap ≠ 0 := by omega
    by_cases hbit : dataBits off
    · have hs4 : stepRegInstr (readBitProg offReg dstReg tmp) dataBits M
          ⟨4, cap, Function.update regs tmp 0, min (off + 1) (M + 1)⟩ =
          Sum.inr ⟨6, cap, Function.update regs tmp 0, off + 2⟩ := by
        simp [stepRegInstr, readBitProg, hmin_eq, hleM, hbit]
      have hs6 : stepRegInstr (readBitProg offReg dstReg tmp) dataBits M
          ⟨6, cap, Function.update regs tmp 0, off + 2⟩ =
          Sum.inr ⟨7, cap, Function.update (Function.update regs tmp 0) dstReg 0, off + 2⟩ := by
        simp [stepRegInstr, readBitProg]
      have hs7 : stepRegInstr (readBitProg offReg dstReg tmp) dataBits M
          ⟨7, cap, Function.update (Function.update regs tmp 0) dstReg 0, off + 2⟩ =
          Sum.inr ⟨8, cap, Function.update (Function.update regs tmp 0) dstReg 1, off + 2⟩ := by
        have h0c : (Function.update (Function.update regs tmp 0) dstReg 0) dstReg < cap := by
          simp; omega
        simp [stepRegInstr, readBitProg, Function.update_idem, hne0]
      have hrun := RunSteps.step hs0 hcap (RunSteps.step hs1 hcap
        (RunSteps.trans hmid (RunSteps.step hs2_done hcap
          (RunSteps.step hs4 hcap (RunSteps.step hs6 hcap (RunSteps.single hs7 hcap))))))
      have hrun' : RunSteps (readBitProg offReg dstReg tmp) dataBits M maxCap (2 * off + 6)
          ⟨0, cap, regs, dh⟩
          ⟨8, cap, Function.update (Function.update regs tmp 0) dstReg
            (if regs offReg < M ∧ dataBits (regs offReg) then 1 else 0), off + 2⟩ := by
        rw [show 2 * off + 6 = (2 * off + (1 + 1 + 1 + 1)) + 1 + 1 by omega]
        simpa [off, hltM, hbit] using hrun
      exact ⟨2 * off + 6, by dsimp only [off]; omega, off + 2, by dsimp only [off] at hltM; omega,
        hrun'⟩
    · have hs4 : stepRegInstr (readBitProg offReg dstReg tmp) dataBits M
          ⟨4, cap, Function.update regs tmp 0, min (off + 1) (M + 1)⟩ =
          Sum.inr ⟨5, cap, Function.update regs tmp 0, off + 2⟩ := by
        simp [stepRegInstr, readBitProg, hmin_eq, hleM, hbit]
      have hs5 : stepRegInstr (readBitProg offReg dstReg tmp) dataBits M
          ⟨5, cap, Function.update regs tmp 0, off + 2⟩ =
          Sum.inr ⟨8, cap, Function.update (Function.update regs tmp 0) dstReg 0, off + 2⟩ := by
        simp [stepRegInstr, readBitProg]
      have hrun := RunSteps.step hs0 hcap (RunSteps.step hs1 hcap
        (RunSteps.trans hmid (RunSteps.step hs2_done hcap
          (RunSteps.step hs4 hcap (RunSteps.single hs5 hcap)))))
      have hrun' : RunSteps (readBitProg offReg dstReg tmp) dataBits M maxCap (2 * off + 5)
          ⟨0, cap, regs, dh⟩
          ⟨8, cap, Function.update (Function.update regs tmp 0) dstReg
            (if regs offReg < M ∧ dataBits (regs offReg) then 1 else 0), off + 2⟩ := by
        rw [show 2 * off + 5 = (2 * off + (1 + 1 + 1)) + 1 + 1 by omega]
        simpa [off, hltM, hbit] using hrun
      exact ⟨2 * off + 5, by dsimp only [off]; omega, off + 2, by dsimp only [off] at hltM; omega,
        hrun'⟩
  · have hgeM : ¬ min (off + 1) (M + 1) ≤ M := by omega
    have hmin_eq : min (off + 1) (M + 1) = M + 1 := by omega
    rw [hmin_eq] at hgeM
    have hs4 : stepRegInstr (readBitProg offReg dstReg tmp) dataBits M
        ⟨4, cap, Function.update regs tmp 0, min (off + 1) (M + 1)⟩ =
        Sum.inr ⟨5, cap, Function.update regs tmp 0, M + 1⟩ := by
      simp [stepRegInstr, readBitProg, hmin_eq, hgeM]
    have hs5 : stepRegInstr (readBitProg offReg dstReg tmp) dataBits M
        ⟨5, cap, Function.update regs tmp 0, M + 1⟩ =
        Sum.inr ⟨8, cap, Function.update (Function.update regs tmp 0) dstReg 0, M + 1⟩ := by
      simp [stepRegInstr, readBitProg]
    have hrun := RunSteps.step hs0 hcap (RunSteps.step hs1 hcap
      (RunSteps.trans hmid (RunSteps.step hs2_done hcap
        (RunSteps.step hs4 hcap (RunSteps.single hs5 hcap)))))
    have hrun' : RunSteps (readBitProg offReg dstReg tmp) dataBits M maxCap (2 * off + 5)
        ⟨0, cap, regs, dh⟩
        ⟨8, cap, Function.update (Function.update regs tmp 0) dstReg
          (if regs offReg < M ∧ dataBits (regs offReg) then 1 else 0), M + 1⟩ := by
      rw [show 2 * off + 5 = (2 * off + (1 + 1 + 1)) + 1 + 1 by omega]
      simpa [off, hltM] using hrun
    exact ⟨2 * off + 5, by dsimp only [off]; omega, M + 1, le_rfl, hrun'⟩

theorem readBigEndian_succ_right (f : ℕ → Bool) (t off : ℕ) :
    readBigEndian (t + 1) f off = 2 * readBigEndian t f off + (if f (off + t) then 1 else 0) := by
  induction t generalizing off with
  | zero => simp [readBigEndian]
  | succ t ih =>
    unfold readBigEndian
    rw [ih (off + 1), Nat.add_assoc, show off + (1 + t) = off + (t + 1) by omega]
    cases f off
    · simp
    · simp [pow_succ']; omega

/-- Specification wrapper for bounded big-endian reads from `dataBits`. -/
def readBitsSpec (dataBits : ℕ → Bool) (M off len : ℕ) : ℕ :=
  readBigEndian len (fun idx => if idx < M then dataBits idx else false) off

theorem readBitsSpec_lt_pow (dataBits : ℕ → Bool) (M off len : ℕ) :
    readBitsSpec dataBits M off len < 2 ^ len := by
  induction len generalizing off with
  | zero => simp [readBitsSpec, readBigEndian]
  | succ len ih =>
    have htail : readBitsSpec dataBits M (off + 1) len < 2 ^ len := ih (off + 1)
    unfold readBitsSpec at htail ⊢
    rw [readBigEndian, pow_succ']
    split_ifs <;> omega

/-- Read `regs lenReg` big-endian bits starting at `regs curOffReg` into `dstReg`, advancing
`curOffReg` by `regs lenReg`. Uses `6` pairwise-distinct registers. -/
def readBitsBody {R : ℕ} (curOffReg dstReg idxReg bitReg tmp : Fin R) : List (RegInstr R) :=
  doubleRegProg dstReg tmp +++
    readBitProg curOffReg bitReg tmp +++
    addRegProg dstReg bitReg tmp +++
    [RegInstr.inc curOffReg 1, RegInstr.inc idxReg 2]

def readBitsInPlaceProg {R : ℕ} (curOffReg lenReg dstReg idxReg bitReg tmp : Fin R) :
    List (RegInstr R) :=
  [RegInstr.clear dstReg 1, RegInstr.clear idxReg 2] +++
    whileLtProg idxReg lenReg (readBitsBody curOffReg dstReg idxReg bitReg tmp)

theorem readBitsInPlaceProg_run {R : ℕ} (curOffReg lenReg dstReg idxReg bitReg tmp : Fin R)
    (hnodup : ([curOffReg, lenReg, dstReg, idxReg, bitReg, tmp] : List (Fin R)).Nodup)
    {dataBits : ℕ → Bool} {M maxCap cap dh : ℕ} {regs : Fin R → ℕ}
    (hcap : cap ≤ maxCap) (hcap_pos : 1 ≤ cap)
    (hlen_pow : 2 ^ regs lenReg ≤ cap)
    (hoff_cap : regs curOffReg + regs lenReg ≤ cap)
    (hlen_cap : regs lenReg ≤ cap) :
    ∃ k ≤ regs lenReg * (3 * 2 ^ regs lenReg + 2 * (regs curOffReg + regs lenReg) + 17) + 3,
      ∃ regs' : Fin R → ℕ, ∃ dh', dh' ≤ max (dh) (M + 1) ∧
        RunSteps (readBitsInPlaceProg curOffReg lenReg dstReg idxReg bitReg tmp)
          dataBits M maxCap k ⟨0, cap, regs, dh⟩
          ⟨(readBitsInPlaceProg curOffReg lenReg dstReg idxReg bitReg tmp).length,
            cap, regs', dh'⟩ ∧
        regs' dstReg = readBitsSpec dataBits M (regs curOffReg) (regs lenReg) ∧
        (∀ r : Fin R, r ≠ curOffReg → r ≠ dstReg → r ≠ idxReg → r ≠ bitReg → r ≠ tmp →
          regs' r = regs r) := by
  have hcl : curOffReg ≠ lenReg := by simp_all
  have hcd : curOffReg ≠ dstReg := by simp_all
  have hci : curOffReg ≠ idxReg := by simp_all
  have hcb : curOffReg ≠ bitReg := by simp_all
  have hct : curOffReg ≠ tmp := by simp_all
  have hld : lenReg ≠ dstReg := by simp_all
  have hli : lenReg ≠ idxReg := by simp_all
  have hlb : lenReg ≠ bitReg := by simp_all
  have hlt : lenReg ≠ tmp := by simp_all
  have hdi : dstReg ≠ idxReg := by simp_all
  have hdb : dstReg ≠ bitReg := by simp_all
  have hdt : dstReg ≠ tmp := by simp_all
  have hib : idxReg ≠ bitReg := by simp_all
  have hit : idxReg ≠ tmp := by simp_all
  have hbt : bitReg ≠ tmp := by simp_all
  let off0 := regs curOffReg
  let len0 := regs lenReg
  let f : ℕ → Bool := fun idx => if idx < M then dataBits idx else false
  let regs0 := Function.update (Function.update regs dstReg 0) idxReg 0
  have hpre : RunSteps [RegInstr.clear dstReg 1, RegInstr.clear idxReg 2] dataBits M maxCap 2
      ⟨0, cap, regs, dh⟩ ⟨2, cap, regs0, dh⟩ := by
    have hs0 : stepRegInstr [RegInstr.clear dstReg 1, RegInstr.clear idxReg 2] dataBits M
        ⟨0, cap, regs, dh⟩ = Sum.inr ⟨1, cap, Function.update regs dstReg 0, dh⟩ := by
      simp [stepRegInstr]
    have hs1 : stepRegInstr [RegInstr.clear dstReg 1, RegInstr.clear idxReg 2] dataBits M
        ⟨1, cap, Function.update regs dstReg 0, dh⟩ = Sum.inr ⟨2, cap, regs0, dh⟩ := by
      simp [stepRegInstr, regs0]
    exact RunSteps.step hs0 hcap (RunSteps.single hs1 hcap)
  let body := readBitsBody curOffReg dstReg idxReg bitReg tmp
  let stepK := 3 * 2 ^ len0 + 2 * (off0 + len0) + 15
  let Inv : ℕ → (Fin R → ℕ) → ℕ → Prop := fun c rf d =>
    c = cap ∧ d ≤ max dh (M + 1) ∧ rf lenReg = len0 ∧ rf idxReg ≤ len0 ∧
      rf curOffReg = off0 + rf idxReg ∧
      rf dstReg = readBitsSpec dataBits M off0 (rf idxReg) ∧
      (∀ r : Fin R, r ≠ curOffReg → r ≠ dstReg → r ≠ idxReg → r ≠ bitReg → r ≠ tmp →
        rf r = regs r)
  let meas : ℕ → (Fin R → ℕ) → ℕ → ℕ := fun _ rf _ => len0 - rf idxReg
  have hbody_step : ∀ c rf d, Inv c rf d → c ≤ maxCap → rf idxReg < rf lenReg →
      ∃ k ≤ stepK, ∃ c' rf' d',
        RunSteps body dataBits M maxCap k ⟨0, c, rf, d⟩ ⟨body.length, c', rf', d'⟩ ∧
        Inv c' rf' d' ∧ meas c' rf' d' < meas c rf d := by
    intro c rf d hinv hcm hlt_il
    rcases hinv with ⟨hc_eq, hd_le, hlen_eq, hidx_le, hoff_eq, hdst_eq, hpres⟩
    subst c
    have hlt_pow : rf dstReg < 2 ^ rf idxReg := by
      rw [hdst_eq]; exact readBitsSpec_lt_pow dataBits M off0 (rf idxReg)
    have hpow_le : 2 * 2 ^ rf idxReg ≤ 2 ^ regs lenReg := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by dsimp only [len0] at hlen_eq; omega)
    have h2dst : 2 * rf dstReg < cap := by
      omega
    have hdbl := doubleRegProg_run dstReg tmp hdt (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (regs := rf) (dh := d) hcm h2dst
    let rf1 := Function.update (Function.update rf tmp 0) dstReg (2 * rf dstReg)
    have hrb := readBitProg_run curOffReg bitReg tmp (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (regs := rf1) (dh := d) hcm hcap_pos
    obtain ⟨krb, hkrb, dh1, hdh1, hrun_rb⟩ := hrb
    let bitv := if rf1 curOffReg < M ∧ dataBits (rf1 curOffReg) then 1 else 0
    let rf2 := Function.update (Function.update rf1 tmp 0) bitReg bitv
    have hcur1 : rf1 curOffReg = off0 + rf idxReg := by
      simp [rf1, Function.update_of_ne hcd, Function.update_of_ne hct, hoff_eq]
    have hdst1 : rf1 dstReg = 2 * rf dstReg := by simp [rf1]
    have hadd_lt : rf2 dstReg + rf2 bitReg < cap := by
      have h2d : rf2 dstReg = 2 * rf dstReg := by
        simp [rf2, Function.update_of_ne hdb, Function.update_of_ne hdt, hdst1]
      have hb : rf2 bitReg = bitv := by simp [rf2]
      have hbit_le : bitv ≤ 1 := by simp [bitv]; split_ifs <;> omega
      rw [h2d, hb]
      omega
    have hadd := addRegProg_run dstReg bitReg tmp hdt (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (regs := rf2) (dh := dh1) hcm hadd_lt
    let rf3 := Function.update (Function.update rf2 tmp 0) dstReg (rf2 dstReg + rf2 bitReg)
    have hcur3 : rf3 curOffReg = off0 + rf idxReg := by
      simp [rf3, rf2, Function.update_of_ne hcd, Function.update_of_ne hct,
        Function.update_of_ne hcb, hcur1]
    have hidx3 : rf3 idxReg = rf idxReg := by
      dsimp only [rf3, rf2, rf1]
      rw [Function.update_of_ne hdi.symm, Function.update_of_ne hit,
        Function.update_of_ne hib, Function.update_of_ne hit,
        Function.update_of_ne hdi.symm, Function.update_of_ne hit]
    have hcur_lt : rf3 curOffReg < cap := by rw [hcur3]; omega
    have hidx_lt : (Function.update rf3 curOffReg (rf3 curOffReg + 1)) idxReg < cap := by
      rw [Function.update_of_ne hci.symm, hidx3]; omega
    let rf4 := Function.update (Function.update rf3 curOffReg (rf3 curOffReg + 1)) idxReg
      ((Function.update rf3 curOffReg (rf3 curOffReg + 1)) idxReg + 1)
    have hs_inc1 : stepRegInstr [RegInstr.inc curOffReg 1, RegInstr.inc idxReg 2] dataBits M
        ⟨0, cap, rf3, dh1⟩ =
        Sum.inr ⟨1, cap, Function.update rf3 curOffReg (rf3 curOffReg + 1), dh1⟩ := by
      simp [stepRegInstr, hcur_lt]
    have hs_inc2 : stepRegInstr [RegInstr.inc curOffReg 1, RegInstr.inc idxReg 2] dataBits M
        ⟨1, cap, Function.update rf3 curOffReg (rf3 curOffReg + 1), dh1⟩ =
        Sum.inr ⟨2, cap, rf4, dh1⟩ := by
      simp [stepRegInstr, hidx_lt, rf4]
    have hrun_incs := RunSteps.step hs_inc1 hcm (RunSteps.single hs_inc2 hcm)
    have hrun_b := RunSteps.of_seq hdbl (RunSteps.of_seq hrun_rb (RunSteps.of_seq hadd hrun_incs))
    have hrb_bd : krb ≤ 2 * (off0 + len0) + 6 := by
      rw [hcur1] at hkrb
      omega
    have hk_bd : 3 * rf dstReg + 3 + krb + (2 * rf2 bitReg + 2) + 2 ≤ stepK := by
      have hbf : rf2 bitReg ≤ 1 := by simp [rf2, bitv]; split_ifs <;> omega
      have hdl : rf dstReg ≤ 2 ^ len0 := by
        have : 2 ^ rf idxReg ≤ 2 ^ len0 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      dsimp only [stepK]
      omega
    refine ⟨_, hk_bd, cap, rf4, dh1, ?_, ?_, ?_⟩
    · simpa [body, readBitsBody, appendProg_length, Nat.add_assoc] using hrun_b
    · refine ⟨rfl, le_trans hdh1 (le_max_right _ _), ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [rf4, rf3, rf2, rf1]
        rw [Function.update_of_ne hli, Function.update_of_ne hcl.symm, Function.update_of_ne hld,
          Function.update_of_ne hlt, Function.update_of_ne hlb, Function.update_of_ne hlt,
          Function.update_of_ne hld, Function.update_of_ne hlt, hlen_eq]
      · simp [rf4, Function.update_self, Function.update_of_ne hci.symm, hidx3]; omega
      · simp [rf4, Function.update_of_ne hci, Function.update_self,
          Function.update_of_ne hci.symm, hcur3, hidx3]; omega
      · have hidx4 : rf4 idxReg = rf idxReg + 1 := by
          simp [rf4, Function.update_of_ne hci.symm, hidx3]
        have hdst4 : rf4 dstReg = 2 * rf dstReg + bitv := by
          dsimp only [rf4, rf3, rf2]
          rw [Function.update_of_ne hdi, Function.update_of_ne hcd.symm, Function.update_self]
          rw [Function.update_of_ne hdb, Function.update_of_ne hdt, hdst1, Function.update_self]
        rw [hidx4, hdst4, hdst_eq]
        unfold readBitsSpec
        rw [readBigEndian_succ_right]
        congr 1
        dsimp only [bitv]
        rw [hcur1]
        by_cases hm : off0 + rf idxReg < M <;> by_cases hd : dataBits (off0 + rf idxReg) <;>
          simp [hm, hd]
      · intro r hc hd hi hb ht
        dsimp only [rf4, rf3, rf2, rf1]
        rw [Function.update_of_ne hi, Function.update_of_ne hc, Function.update_of_ne hd,
          Function.update_of_ne ht, Function.update_of_ne hb, Function.update_of_ne ht,
          Function.update_of_ne hd, Function.update_of_ne ht]
        exact hpres r hc hd hi hb ht
    · dsimp only [meas]
      have hidx4 : rf4 idxReg = rf idxReg + 1 := by
        simp [rf4, Function.update_of_ne hci.symm, hidx3]
      rw [hidx4]
      omega
  obtain ⟨kloop, hkloop, capF, regsF, dhF, hloop, hinvF, hgeF⟩ :=
    whileLtProg_run idxReg lenReg body Inv meas hbody_step len0 cap regs0 dh
      (by simp [meas])
      ⟨rfl, le_max_left _ _, by simp [regs0, len0, Function.update_of_ne hli,
          Function.update_of_ne hld],
        by simp [regs0], by simp [regs0, off0, Function.update_of_ne hci,
          Function.update_of_ne hcd],
        by simp [regs0, Function.update_of_ne hdi, readBitsSpec, readBigEndian],
        fun r hc hd hi _ _ => by simp [regs0, Function.update_of_ne hi, Function.update_of_ne hd]⟩
      hcap
  rcases hinvF with ⟨hcapF, hdhF, hlenF, hidxF, _, hdstF, hpresF⟩
  subst capF
  have hidx_eq : regsF idxReg = len0 := by rw [hlenF] at hgeF; omega
  rw [hidx_eq] at hdstF
  dsimp only [stepK, off0, len0] at hkloop
  rw [Nat.add_assoc _ 15 2, show (15 : ℕ) + 2 = 17 by omega] at hkloop
  refine ⟨2 + kloop, by omega, regsF, dhF, hdhF,
    RunSteps.of_seq hpre hloop, hdstF, hpresF⟩

/-- Unrolled constant-length big-endian read (`t` bits starting at `curOffReg` into `dstReg`),
advancing `curOffReg` by `t`. Uses `4` distinct registers. -/
def readBitsConstLoop {R : ℕ} (curOffReg dstReg bitReg tmp : Fin R) :
    ℕ → List (RegInstr R)
  | 0 => []
  | t + 1 =>
    readBitsConstLoop curOffReg dstReg bitReg tmp t +++
      (doubleRegProg dstReg tmp +++
        readBitProg curOffReg bitReg tmp +++
        addRegProg dstReg bitReg tmp +++
        [RegInstr.inc curOffReg 1])

def readBitsConstProg {R : ℕ} (curOffReg dstReg bitReg tmp : Fin R) (t : ℕ) :
    List (RegInstr R) :=
  [RegInstr.clear dstReg 1] +++ readBitsConstLoop curOffReg dstReg bitReg tmp t

theorem readBitsConstProg_run {R : ℕ} (curOffReg dstReg bitReg tmp : Fin R)
    (hnodup : ([curOffReg, dstReg, bitReg, tmp] : List (Fin R)).Nodup) :
    ∀ (t : ℕ) {dataBits : ℕ → Bool} {M maxCap cap dh : ℕ} {regs : Fin R → ℕ},
      cap ≤ maxCap → 1 ≤ cap → 2 ^ t ≤ cap → regs curOffReg + t ≤ cap →
      ∃ k ≤ t * (3 * 2 ^ t + 2 * (regs curOffReg + t) + 14) + 1,
        ∃ regs' : Fin R → ℕ, ∃ dh', dh' ≤ max dh (M + 1) ∧
          RunSteps (readBitsConstProg curOffReg dstReg bitReg tmp t) dataBits M maxCap k
            ⟨0, cap, regs, dh⟩
            ⟨(readBitsConstProg curOffReg dstReg bitReg tmp t).length, cap, regs', dh'⟩ ∧
          regs' dstReg = readBitsSpec dataBits M (regs curOffReg) t ∧
          (∀ r : Fin R, r ≠ curOffReg → r ≠ dstReg → r ≠ bitReg → r ≠ tmp → regs' r = regs r) := by
  have hcd : curOffReg ≠ dstReg := by simp_all
  have hcb : curOffReg ≠ bitReg := by simp_all
  have hct : curOffReg ≠ tmp := by simp_all
  have hdb : dstReg ≠ bitReg := by simp_all
  have hdt : dstReg ≠ tmp := by simp_all
  have hbt : bitReg ≠ tmp := by simp_all
  have hloop : ∀ (t : ℕ) {dataBits : ℕ → Bool} {M maxCap cap dh : ℕ} {regs : Fin R → ℕ},
      cap ≤ maxCap → 1 ≤ cap → 2 ^ t ≤ cap → regs curOffReg + t ≤ cap → regs dstReg = 0 →
      ∃ k ≤ t * (3 * 2 ^ t + 2 * (regs curOffReg + t) + 14),
        ∃ regs' : Fin R → ℕ, ∃ dh', dh' ≤ max dh (M + 1) ∧
          RunSteps (readBitsConstLoop curOffReg dstReg bitReg tmp t) dataBits M maxCap k
            ⟨0, cap, regs, dh⟩
            ⟨(readBitsConstLoop curOffReg dstReg bitReg tmp t).length, cap, regs', dh'⟩ ∧
          regs' curOffReg = regs curOffReg + t ∧
          regs' dstReg = readBitsSpec dataBits M (regs curOffReg) t ∧
          (∀ r : Fin R, r ≠ curOffReg → r ≠ dstReg → r ≠ bitReg → r ≠ tmp → regs' r = regs r) := by
    intro t
    induction t with
    | zero =>
      intro dataBits M maxCap cap dh regs hcap _ _ _ hdst0
      exact ⟨0, Nat.zero_le _, regs, dh, le_max_left _ _, RunSteps.refl _ hcap, rfl,
        by simp [hdst0, readBitsSpec, readBigEndian], fun _ _ _ _ _ => rfl⟩
    | succ t ih =>
      intro dataBits M maxCap cap dh regs hcap hcap_pos hpow_cap hoff_cap hdst0
      have hpow_t : 2 ^ t ≤ cap := le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ t))
        hpow_cap
      obtain ⟨k1, hk1, regs1, dh1, _, hrun1, hcur1, hdst1, hpres1⟩ :=
        ih (dataBits := dataBits) (M := M) (maxCap := maxCap) (dh := dh) hcap hcap_pos
          hpow_t (by omega) hdst0
      have h2dst : 2 * regs1 dstReg < cap := by
        rw [hdst1]
        have hlt := readBitsSpec_lt_pow dataBits M (regs curOffReg) t
        rw [pow_succ'] at hpow_cap
        omega
      have hdbl := doubleRegProg_run dstReg tmp hdt (dataBits := dataBits) (M := M)
        (maxCap := maxCap) (regs := regs1) (dh := dh1) hcap h2dst
      let regs2 := Function.update (Function.update regs1 tmp 0) dstReg (2 * regs1 dstReg)
      obtain ⟨krb, hkrb, dh2, hdh2, hrun_rb⟩ :=
        readBitProg_run curOffReg bitReg tmp (dataBits := dataBits) (M := M)
          (maxCap := maxCap) (regs := regs2) (dh := dh1) hcap hcap_pos
      let bitv := if regs2 curOffReg < M ∧ dataBits (regs2 curOffReg) then 1 else 0
      let regs3 := Function.update (Function.update regs2 tmp 0) bitReg bitv
      have hcur2 : regs2 curOffReg = regs curOffReg + t := by
        simp [regs2, Function.update_of_ne hcd, Function.update_of_ne hct, hcur1]
      have hdst2 : regs2 dstReg = 2 * regs1 dstReg := by simp [regs2]
      have hadd_lt : regs3 dstReg + regs3 bitReg < cap := by
        have hd3 : regs3 dstReg = 2 * regs1 dstReg := by
          simp [regs3, Function.update_of_ne hdb, Function.update_of_ne hdt, hdst2]
        have hb3 : regs3 bitReg = bitv := by simp [regs3]
        have hbl : bitv ≤ 1 := by simp [bitv]; split_ifs <;> omega
        have hlt := readBitsSpec_lt_pow dataBits M (regs curOffReg) t
        rw [hd3, hb3, hdst1]; rw [pow_succ'] at hpow_cap; omega
      have hadd := addRegProg_run dstReg bitReg tmp hdt (dataBits := dataBits) (M := M)
        (maxCap := maxCap) (regs := regs3) (dh := dh2) hcap hadd_lt
      let regs4 :=
        Function.update (Function.update regs3 tmp 0) dstReg (regs3 dstReg + regs3 bitReg)
      have hcur4 : regs4 curOffReg = regs curOffReg + t := by
        simp [regs4, Function.update_of_ne hcd, Function.update_of_ne hct, regs3,
          Function.update_of_ne hcb, hcur2]
      have hcur_lt : regs4 curOffReg < cap := by rw [hcur4]; omega
      let regs5 := Function.update regs4 curOffReg (regs4 curOffReg + 1)
      have hs_inc : stepRegInstr [RegInstr.inc curOffReg 1] dataBits M ⟨0, cap, regs4, dh2⟩ =
          Sum.inr ⟨1, cap, regs5, dh2⟩ := by
        simp [stepRegInstr, hcur_lt, regs5]
      have hrun_full := RunSteps.of_seq hrun1
        (RunSteps.of_seq hdbl (RunSteps.of_seq hrun_rb (RunSteps.of_seq hadd
          (RunSteps.single hs_inc hcap))))
      have hk_bd : k1 + (3 * regs1 dstReg + 3 + (krb + (2 * regs3 bitReg + 2 + 1))) ≤
          (t + 1) * (3 * 2 ^ (t + 1) + 2 * (regs curOffReg + (t + 1)) + 14) := by
        have hlt_s : regs1 dstReg < 2 ^ t := by
          rw [hdst1]; exact readBitsSpec_lt_pow _ _ _ _
        have hrb_bd : krb ≤ 2 * (regs curOffReg + t) + 6 := by rw [hcur2] at hkrb; exact hkrb
        have hb3 : regs3 bitReg ≤ 1 := by simp [regs3, bitv]; split_ifs <;> omega
        have h2pow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
        have h1_le : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        have hk1_le : k1 ≤ t * (3 * 2 ^ (t + 1) + 2 * (regs curOffReg + (t + 1)) + 14) :=
          le_trans hk1 (Nat.mul_le_mul_left _ (by rw [h2pow]; omega))
        rw [h2pow] at hk1_le
        rw [Nat.add_mul, Nat.one_mul, h2pow]
        omega
      refine ⟨_, hk_bd, regs5, dh2, le_trans hdh2 (le_max_right dh (M + 1)), ?_, ?_, ?_, ?_⟩
      · simpa [readBitsConstLoop, appendProg_length, Nat.add_assoc] using hrun_full
      · simp [regs5, hcur4]; omega
      · have hd5 : regs5 dstReg = 2 * regs1 dstReg + bitv := by
          simp [regs5, Function.update_of_ne hcd.symm, regs4, regs3,
            Function.update_of_ne hdb, Function.update_of_ne hdt, hdst2]
        rw [hd5, hdst1]
        unfold readBitsSpec
        rw [readBigEndian_succ_right]
        congr 1
        dsimp only [bitv]
        rw [hcur2]
        by_cases hm : regs curOffReg + t < M <;> by_cases hd : dataBits (regs curOffReg + t) <;>
          simp [hm, hd]
      · intro r hc hd hb ht
        dsimp only [regs5, regs4, regs3, regs2]
        rw [Function.update_of_ne hc, Function.update_of_ne hd, Function.update_of_ne ht,
          Function.update_of_ne hb, Function.update_of_ne ht, Function.update_of_ne hd,
          Function.update_of_ne ht]
        exact hpres1 r hc hd hb ht
  intro t dataBits M maxCap cap dh regs hcap hcap_pos hpow_cap hoff_cap
  let regs0 := Function.update regs dstReg 0
  have hs0 : stepRegInstr [RegInstr.clear dstReg 1] dataBits M ⟨0, cap, regs, dh⟩ =
      Sum.inr ⟨1, cap, regs0, dh⟩ := by
    simp [stepRegInstr, regs0]
  have hcur0 : regs0 curOffReg = regs curOffReg := Function.update_of_ne hcd _ _
  rw [← hcur0] at hoff_cap
  obtain ⟨k1, hk1, regs', dh', hdh', hrun1, _, hdst', hpres'⟩ :=
    hloop t hcap hcap_pos hpow_cap hoff_cap (by simp [regs0])
  rw [hcur0] at hk1 hdst'
  refine ⟨1 + k1, by omega, regs', dh', hdh',
    RunSteps.of_seq (RunSteps.single hs0 hcap) hrun1, hdst', fun r hc hd hb ht => ?_⟩
  rw [hpres' r hc hd hb ht]
  dsimp only [regs0]
  rw [Function.update_of_ne hd]

/-! ## Part 4: Concrete Program 1 (`ShiftTableTest`) & `ProgramsFitInLProp` Part 1 -/

/-- Clean halting inside `P` (`stepRegInstr` returns `Sum.inl res` at some `s₁.pc < P.length`). -/
def HaltsClean {R : ℕ} (P : List (RegInstr R)) (dataBits : ℕ → Bool) (M maxCap k : ℕ)
    (st : RegState R) (res : Bool) : Prop :=
  ∃ k' ≤ k, ∃ s₁ : RegState R,
    RunSteps P dataBits M maxCap k' st s₁ ∧
    s₁.pc < P.length ∧ stepRegInstr P dataBits M s₁ = Sum.inl res

theorem HaltsClean.to_execRegExact {R : ℕ} {P : List (RegInstr R)} {dataBits : ℕ → Bool}
    {M maxCap k : ℕ} {st : RegState R} {res : Bool}
    (hh : HaltsClean P dataBits M maxCap k st res) :
    execRegExact P dataBits M maxCap (k + 1) st = some res := by
  obtain ⟨k', hk', s₁, hrun, _, hs⟩ := hh
  have hex : execRegExact P dataBits M maxCap (k' + 1) st = some res :=
    hrun.to_execRegExact (by simp [execRegExact, hs])
  exact execRegExact_mono (by omega) hex

theorem HaltsClean.mono_steps {R : ℕ} {P : List (RegInstr R)} {dataBits : ℕ → Bool}
    {M maxCap k₁ k₂ : ℕ} {st : RegState R} {res : Bool} (hle : k₁ ≤ k₂)
    (hh : HaltsClean P dataBits M maxCap k₁ st res) :
    HaltsClean P dataBits M maxCap k₂ st res := by
  obtain ⟨k', hk', s₁, hrun, hlt, hs⟩ := hh
  exact ⟨k', le_trans hk' hle, s₁, hrun, hlt, hs⟩

theorem HaltsClean.seq_left {R : ℕ} {a b : List (RegInstr R)} {dataBits : ℕ → Bool}
    {M maxCap k : ℕ} {st : RegState R} {res : Bool}
    (hh : HaltsClean a dataBits M maxCap k st res) :
    HaltsClean (a +++ b) dataBits M maxCap k
      ⟨st.pc, st.cap, st.regs, st.dataHead⟩ res := by
  obtain ⟨k', hk', s₁, hrun, hlt, hs⟩ := hh
  exact ⟨k', hk', ⟨s₁.pc, s₁.cap, s₁.regs, s₁.dataHead⟩,
    by simpa using RunSteps.lift 0 (EmbedsAt.append_left a b) hrun,
    by rw [appendProg_length]; dsimp only; omega,
    by simpa using stepRegInstr_shift_inl (EmbedsAt.append_left a b) hlt hs⟩

theorem HaltsClean.seq_right {R : ℕ} {a b : List (RegInstr R)} {dataBits : ℕ → Bool}
    {M maxCap k₁ k₂ cap₀ cap₁ dh₀ dh₁ : ℕ} {r₀ r₁ : Fin R → ℕ} {res : Bool}
    (h1 : RunSteps a dataBits M maxCap k₁ ⟨0, cap₀, r₀, dh₀⟩ ⟨a.length, cap₁, r₁, dh₁⟩)
    (hh : HaltsClean b dataBits M maxCap k₂ ⟨0, cap₁, r₁, dh₁⟩ res) :
    HaltsClean (a +++ b) dataBits M maxCap (k₁ + k₂) ⟨0, cap₀, r₀, dh₀⟩ res := by
  obtain ⟨k', hk', s₁, hrun, hlt, hs⟩ := hh
  have h1' := RunSteps.lift 0 (EmbedsAt.append_left a b) h1
  have h2' := RunSteps.lift a.length (EmbedsAt.append_right a b) hrun
  simp only [Nat.zero_add] at h1' h2'
  exact ⟨k₁ + k', by omega, ⟨a.length + s₁.pc, s₁.cap, s₁.regs, s₁.dataHead⟩,
    RunSteps.trans h1' h2', by rw [appendProg_length]; dsimp only; omega,
    stepRegInstr_shift_inl (EmbedsAt.append_right a b) hlt hs⟩

theorem HaltsClean.of_seq_step {R : ℕ} {a b : List (RegInstr R)} {dataBits : ℕ → Bool}
    {M maxCap k₁ k₂ cap₀ cap₁ dh₀ dh₁ : ℕ} {r₀ r₁ : Fin R → ℕ} {res : Bool}
    (h1 : RunSteps a dataBits M maxCap k₁ ⟨0, cap₀, r₀, dh₀⟩ ⟨a.length, cap₁, r₁, dh₁⟩)
    (h2 : HaltsClean b dataBits M maxCap k₂ ⟨0, cap₁, r₁, dh₁⟩ res) :
    HaltsClean (a +++ b) dataBits M maxCap (k₁ + k₂) ⟨0, cap₀, r₀, dh₀⟩ res :=
  HaltsClean.seq_right h1 h2

theorem HaltsClean.accept {R : ℕ} {dataBits : ℕ → Bool} {M maxCap cap dh : ℕ}
    {regs : Fin R → ℕ} (hcap : cap ≤ maxCap) :
    HaltsClean ([RegInstr.accept] : List (RegInstr R)) dataBits M maxCap 0
      ⟨0, cap, regs, dh⟩ true :=
  ⟨0, le_rfl, ⟨0, cap, regs, dh⟩, RunSteps.refl _ hcap, by simp, by simp [stepRegInstr]⟩

theorem HaltsClean.reject {R : ℕ} {dataBits : ℕ → Bool} {M maxCap cap dh : ℕ}
    {regs : Fin R → ℕ} (hcap : cap ≤ maxCap) :
    HaltsClean ([RegInstr.reject] : List (RegInstr R)) dataBits M maxCap 0
      ⟨0, cap, regs, dh⟩ false :=
  ⟨0, le_rfl, ⟨0, cap, regs, dh⟩, RunSteps.refl _ hcap, by simp, by simp [stepRegInstr]⟩

theorem HaltsClean.ifLt_true {R : ℕ} (r₁ r₂ jmpReg : Fin R) (tProg eProg : List (RegInstr R))
    {dataBits : ℕ → Bool} {M maxCap k cap₀ dh₀ : ℕ} {regs₀ : Fin R → ℕ} {res : Bool}
    (hlt : regs₀ r₁ < regs₀ r₂) (hcap₀ : cap₀ ≤ maxCap)
    (hh : HaltsClean tProg dataBits M maxCap k ⟨0, cap₀, regs₀, dh₀⟩ res) :
    HaltsClean (ifLtProg r₁ r₂ jmpReg tProg eProg) dataBits M maxCap (k + 1)
      ⟨0, cap₀, regs₀, dh₀⟩ res := by
  obtain ⟨k', hk', s₁, hrun, hlt_s, hs⟩ := hh
  have h0 : stepRegInstr (ifLtProg r₁ r₂ jmpReg tProg eProg) dataBits M ⟨0, cap₀, regs₀, dh₀⟩ =
      Sum.inr ⟨1, cap₀, regs₀, dh₀⟩ := by
    simp [stepRegInstr, ifLtProg, hlt]
  have hmid := RunSteps.lift 1 (EmbedsAt.ifLt_then r₁ r₂ jmpReg tProg eProg) hrun
  rw [Nat.add_zero] at hmid
  refine ⟨1 + k', by omega, ⟨1 + s₁.pc, s₁.cap, s₁.regs, s₁.dataHead⟩, ?_, ?_, ?_⟩
  · rw [show 1 + k' = k' + 1 by omega]
    exact RunSteps.step h0 hcap₀ hmid
  · rw [ifLtProg_length]; dsimp only; omega
  · exact stepRegInstr_shift_inl (EmbedsAt.ifLt_then r₁ r₂ jmpReg tProg eProg) hlt_s hs

theorem whileLtProg_run_all {R : ℕ} (rIdx rBound : Fin R) (body : List (RegInstr R))
    {dataBits : ℕ → Bool} {M maxCap stepK : ℕ}
    (Inv : ℕ → (Fin R → ℕ) → ℕ → Prop)
    (pred : ℕ → Bool)
    (hbound : ∀ c rf d, Inv c rf d → rf rIdx ≤ rf rBound)
    (hpass : ∀ c rf d, Inv c rf d → c ≤ maxCap → rf rIdx < rf rBound →
      pred (rf rIdx) = true →
      ∃ k ≤ stepK, ∃ c' rf' d',
        RunSteps body dataBits M maxCap k ⟨0, c, rf, d⟩ ⟨body.length, c', rf', d'⟩ ∧
        Inv c' rf' d' ∧ rf' rIdx = rf rIdx + 1 ∧ rf' rBound = rf rBound) :
    ∀ n c rf d, rf rBound - rf rIdx = n → Inv c rf d → c ≤ maxCap →
      (∀ i, rf rIdx ≤ i → i < rf rBound → pred i = true) →
      ∃ k ≤ n * (stepK + 2) + 1, ∃ c' rf' d',
        RunSteps (whileLtProg rIdx rBound body) dataBits M maxCap k
          ⟨0, c, rf, d⟩ ⟨(whileLtProg rIdx rBound body).length, c', rf', d'⟩ ∧
        Inv c' rf' d' ∧ rf' rIdx = rf' rBound := by
  intro n
  induction n with
  | zero =>
    intro c rf d hn hinv hcap _
    have hle := hbound c rf d hinv
    have hnot : ¬ rf rIdx < rf rBound := by omega
    have h0 : stepRegInstr (whileLtProg rIdx rBound body) dataBits M ⟨0, c, rf, d⟩ =
        Sum.inr ⟨(whileLtProg rIdx rBound body).length, c, rf, d⟩ := by
      simp [stepRegInstr, whileLtProg, hnot]
    exact ⟨1, by omega, c, rf, d, RunSteps.single h0 hcap, hinv, by omega⟩
  | succ n ih =>
    intro c rf d hn hinv hcap hall
    have hlt : rf rIdx < rf rBound := by omega
    have hp := hall (rf rIdx) le_rfl hlt
    obtain ⟨k1, hk1, c1, rf1, d1, hbody, hinv1, hidx1, hbd1⟩ := hpass c rf d hinv hcap hlt hp
    have hc1 : c1 ≤ maxCap := RunSteps.cap_le_end hbody
    obtain ⟨k2, hk2, cF, rfF, dF, htail, hinvF, heqF⟩ :=
      ih c1 rf1 d1 (by omega) hinv1 hc1
        (fun i hi1 hi2 => hall i (by omega) (by rw [← hbd1]; exact hi2))
    have h0 : stepRegInstr (whileLtProg rIdx rBound body) dataBits M ⟨0, c, rf, d⟩ =
        Sum.inr ⟨1, c, rf, d⟩ := by
      simp [stepRegInstr, whileLtProg, hlt]
    have hmid := RunSteps.lift 1 (EmbedsAt.whileLt_body rIdx rBound body) hbody
    rw [Nat.add_zero, show 1 + body.length = body.length + 1 by omega] at hmid
    have hpref :
        ([RegInstr.cmpLt rIdx rBound 1 (body.length + 2)] ++ body.map (shiftInstr 1)).length =
        body.length + 1 := by simp
    have hle :
        ([RegInstr.cmpLt rIdx rBound 1 (body.length + 2)] ++ body.map (shiftInstr 1)).length ≤
        body.length + 1 := by omega
    have hjmp_get : (whileLtProg rIdx rBound body)[body.length + 1]? = some (jumpInstr rIdx 0) := by
      unfold whileLtProg
      rw [List.getElem?_append_right hle, hpref, Nat.sub_self]
      simp
    have hjmp : stepRegInstr (whileLtProg rIdx rBound body) dataBits M
        ⟨body.length + 1, c1, rf1, d1⟩ = Sum.inr ⟨0, c1, rf1, d1⟩ := by
      simp [stepRegInstr, hjmp_get, jumpInstr]
    have hrun_full := RunSteps.step h0 hcap (RunSteps.trans hmid (RunSteps.step hjmp hc1 htail))
    have hk_bd : (k1 + (k2 + 1)) + 1 ≤ (n + 1) * (stepK + 2) + 1 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact ⟨(k1 + (k2 + 1)) + 1, hk_bd, cF, rfF, dF, hrun_full, hinvF, heqF⟩

theorem whileLtProg_halt_any {R : ℕ} (rIdx rBound : Fin R) (body : List (RegInstr R))
    {dataBits : ℕ → Bool} {M maxCap stepK : ℕ}
    (Inv : ℕ → (Fin R → ℕ) → ℕ → Prop)
    (pred : ℕ → Bool)
    (hpass : ∀ c rf d, Inv c rf d → c ≤ maxCap → rf rIdx < rf rBound →
      pred (rf rIdx) = true →
      ∃ k ≤ stepK, ∃ c' rf' d',
        RunSteps body dataBits M maxCap k ⟨0, c, rf, d⟩ ⟨body.length, c', rf', d'⟩ ∧
        Inv c' rf' d' ∧ rf' rIdx = rf rIdx + 1 ∧ rf' rBound = rf rBound)
    (hfail : ∀ c rf d, Inv c rf d → c ≤ maxCap → rf rIdx < rf rBound →
      pred (rf rIdx) = false →
      HaltsClean body dataBits M maxCap stepK ⟨0, c, rf, d⟩ false) :
    ∀ n c rf d, rf rBound - rf rIdx = n → Inv c rf d → c ≤ maxCap →
      (∃ i, rf rIdx ≤ i ∧ i < rf rBound ∧ pred i = false) →
      HaltsClean (whileLtProg rIdx rBound body) dataBits M maxCap (n * (stepK + 2) + 1)
        ⟨0, c, rf, d⟩ false := by
  intro n
  induction n with
  | zero =>
    intro c rf d hn _ _ ⟨i, hi1, hi2, _⟩
    omega
  | succ n ih =>
    intro c rf d hn hinv hcap ⟨i, hi1, hi2, hpi⟩
    have hlt : rf rIdx < rf rBound := by omega
    have h0 : stepRegInstr (whileLtProg rIdx rBound body) dataBits M ⟨0, c, rf, d⟩ =
        Sum.inr ⟨1, c, rf, d⟩ := by
      simp [stepRegInstr, whileLtProg, hlt]
    by_cases hp : pred (rf rIdx) = true
    · obtain ⟨k1, hk1, c1, rf1, d1, hbody, hinv1, hidx1, hbd1⟩ :=
        hpass c rf d hinv hcap hlt hp
      have hc1 : c1 ≤ maxCap := RunSteps.cap_le_end hbody
      have hne : i ≠ rf rIdx := by intro heq; subst heq; simp [hp] at hpi
      obtain ⟨k2, hk2, s₁, htail, hs₁_lt, hs₁⟩ :=
        ih c1 rf1 d1 (by omega) hinv1 hc1 ⟨i, by omega, by rw [hbd1]; exact hi2, hpi⟩
      have hmid := RunSteps.lift 1 (EmbedsAt.whileLt_body rIdx rBound body) hbody
      rw [Nat.add_zero, show 1 + body.length = body.length + 1 by omega] at hmid
      have hpref :
          ([RegInstr.cmpLt rIdx rBound 1 (body.length + 2)] ++ body.map (shiftInstr 1)).length =
          body.length + 1 := by simp
      have hle :
          ([RegInstr.cmpLt rIdx rBound 1 (body.length + 2)] ++ body.map (shiftInstr 1)).length ≤
          body.length + 1 := by omega
      have hjmp_get : (whileLtProg rIdx rBound body)[body.length + 1]? = some (jumpInstr rIdx 0) :=
        by unfold whileLtProg; rw [List.getElem?_append_right hle, hpref, Nat.sub_self]; simp
      have hjmp : stepRegInstr (whileLtProg rIdx rBound body) dataBits M
          ⟨body.length + 1, c1, rf1, d1⟩ = Sum.inr ⟨0, c1, rf1, d1⟩ := by
        simp [stepRegInstr, hjmp_get, jumpInstr]
      have hrun_full :=
        RunSteps.step h0 hcap (RunSteps.trans hmid (RunSteps.step hjmp hc1 htail))
      have hk_bd : (k1 + (k2 + 1)) + 1 ≤ (n + 1) * (stepK + 2) + 1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact ⟨(k1 + (k2 + 1)) + 1, hk_bd, s₁, hrun_full, hs₁_lt, hs₁⟩
    · have hpf : pred (rf rIdx) = false := Bool.eq_false_iff.mpr hp
      obtain ⟨k1, hk1, s₁, hbody, hs₁_lt, hs₁⟩ := hfail c rf d hinv hcap hlt hpf
      have hmid := RunSteps.lift 1 (EmbedsAt.whileLt_body rIdx rBound body) hbody
      rw [Nat.add_zero] at hmid
      refine ⟨k1 + 1, ?_, ⟨1 + s₁.pc, s₁.cap, s₁.regs, s₁.dataHead⟩, ?_, ?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]; omega
      · exact RunSteps.step h0 hcap hmid
      · rw [whileLtProg_length]; dsimp only; omega
      · exact stepRegInstr_shift_inl (EmbedsAt.whileLt_body rIdx rBound body) hs₁_lt hs₁

/-- Reject if `regs r₁ < regs r₂`, otherwise continue. -/
def rejectIfLtProg {R : ℕ} (r₁ r₂ jmpReg : Fin R) : List (RegInstr R) :=
  ifLtProg r₁ r₂ jmpReg [RegInstr.reject] []

theorem rejectIfLtProg_pass {R : ℕ} (r₁ r₂ jmpReg : Fin R)
    {dataBits : ℕ → Bool} {M maxCap cap dh : ℕ} {regs : Fin R → ℕ}
    (hge : regs r₂ ≤ regs r₁) (hcap : cap ≤ maxCap) :
    RunSteps (rejectIfLtProg r₁ r₂ jmpReg) dataBits M maxCap 1 ⟨0, cap, regs, dh⟩
      ⟨(rejectIfLtProg r₁ r₂ jmpReg).length, cap, regs, dh⟩ := by
  simpa [rejectIfLtProg] using
    ifLtProg_run_false r₁ r₂ jmpReg [RegInstr.reject] [] hge hcap (RunSteps.refl _ hcap)

theorem rejectIfLtProg_fail {R : ℕ} (r₁ r₂ jmpReg : Fin R)
    {dataBits : ℕ → Bool} {M maxCap cap dh : ℕ} {regs : Fin R → ℕ}
    (hlt : regs r₁ < regs r₂) (hcap : cap ≤ maxCap) :
    HaltsClean (rejectIfLtProg r₁ r₂ jmpReg) dataBits M maxCap 1 ⟨0, cap, regs, dh⟩ false :=
  HaltsClean.ifLt_true r₁ r₂ jmpReg [RegInstr.reject] [] hlt hcap (HaltsClean.reject hcap)

/-! ### Register layout and `ShiftTableTest` Program 1 -/

def stM : Fin 16 := 0
def stH : Fin 16 := 1
def stD : Fin 16 := 2
def stMm : Fin 16 := 3
def stShOff : Fin 16 := 4
def stKmb : Fin 16 := 5
def stRb : Fin 16 := 6
def stI : Fin 16 := 7
def stA : Fin 16 := 8
def stJ : Fin 16 := 9
def stAddr : Fin 16 := 10
def stT1 : Fin 16 := 11
def stT2 : Fin 16 := 12
def stT3 : Fin 16 := 13
def stT4 : Fin 16 := 14
def stT5 : Fin 16 := 15

theorem k_clog_le (k M : ℕ) (hk : 1 ≤ k) : k * Nat.clog 2 M ≤ M + 4 * 2 ^ k := by
  have _ := hk
  have hlin3 : ∀ u : ℕ, 2 * u + 3 ≤ 4 * 2 ^ u := by
    intro u
    induction u with
    | zero => simp
    | succ m ihm =>
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      calc 2 * (m + 1) + 3
          = (2 * m + 3) + 2 := by ring
        _ ≤ 4 * 2 ^ m + 4 * 2 ^ m := Nat.add_le_add ihm (by omega)
        _ = 4 * 2 ^ (m + 1) := by rw [pow_succ']; ring
  have hlin4 : ∀ u : ℕ, 2 * u + 4 ≤ 4 * 2 ^ u := by
    intro u
    induction u with
    | zero => simp
    | succ m ihm =>
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      calc 2 * (m + 1) + 4
          = (2 * m + 4) + 2 := by ring
        _ ≤ 4 * 2 ^ m + 4 * 2 ^ m := Nat.add_le_add ihm (by omega)
        _ = 4 * 2 ^ (m + 1) := by rw [pow_succ']; ring
  have hk2 : ∀ n : ℕ, n * (n + 2) ≤ 4 * 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc (n + 1) * (n + 1 + 2)
          = n * (n + 2) + (2 * n + 3) := by ring
        _ ≤ 4 * 2 ^ n + 4 * 2 ^ n := Nat.add_le_add ih (hlin3 n)
        _ = 4 * 2 ^ (n + 1) := by rw [pow_succ']; ring
  have hk3 : ∀ n : ℕ, n * (n + 3) ≤ 4 * 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc (n + 1) * (n + 1 + 3)
          = n * (n + 3) + (2 * n + 4) := by ring
        _ ≤ 4 * 2 ^ n + 4 * 2 ^ n := Nat.add_le_add ih (hlin4 n)
        _ = 4 * 2 ^ (n + 1) := by rw [pow_succ']; ring
  by_cases hM1 : M ≤ 1
  · have hcz : Nat.clog 2 M = 0 :=
      Nat.le_zero.mp ((Nat.clog_le_iff_le_pow (by omega)).mpr (by simpa using hM1))
    rw [hcz, Nat.mul_zero]
    exact Nat.zero_le _
  · have hM2 : 2 ≤ M := by omega
    set u := Nat.clog 2 M
    have hu1 : 1 ≤ u := by
      by_contra hu0
      have h0 : u = 0 := by omega
      have hx : M ≤ 2 ^ 0 := h0 ▸ Nat.le_pow_clog (by omega) M
      omega
    by_cases huk : u ≤ k + 2
    · have hle : k * u ≤ k * (k + 2) := Nat.mul_le_mul_left k huk
      exact le_trans hle (le_trans (hk2 k) (Nat.le_add_left _ _))
    · have huk3 : k + 3 ≤ u := by omega
      have hpow_step : ∀ m : ℕ, k * (k + 3 + m) ≤ 2 ^ (k + 2 + m) := by
        intro m
        induction m with
        | zero =>
          have h4 : 4 * 2 ^ k = 2 ^ (k + 2) := by rw [pow_add]; ring
          simpa [h4] using hk3 k
        | succ m ihm =>
          have hkm : k ≤ 2 ^ (k + 2 + m) := by
            have h1 : k ≤ k * (k + 3 + m) := Nat.le_mul_of_pos_right k (by omega)
            exact le_trans h1 ihm
          rw [show k + 2 + (m + 1) = (k + 2 + m) + 1 by omega, pow_succ']
          rw [show k + 3 + (m + 1) = (k + 3 + m) + 1 by omega, Nat.mul_add, Nat.mul_one]
          omega
      have hu_lt : 2 ^ (u - 1) < M := by
        by_contra hle
        have hclog : u ≤ u - 1 := (Nat.clog_le_iff_le_pow (by omega)).mpr (by omega)
        omega
      obtain ⟨m, hm⟩ : ∃ m, u - 1 = k + 2 + m := ⟨u - 1 - (k + 2), by omega⟩
      have hu_eq : u = k + 3 + m := by omega
      have hku : k * u ≤ 2 ^ (u - 1) := by
        have hst := hpow_step m
        rw [← hm] at hst
        rwa [← hu_eq] at hst
      omega

theorem clog_le_self_nat (M : ℕ) : Nat.clog 2 M ≤ M :=
  (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt Nat.lt_two_pow_self)

theorem two_pow_clog_lt_two_mul {M : ℕ} (hM : 2 ≤ M) : 2 ^ Nat.clog 2 M < 2 * M := by
  have hu1 : 1 ≤ Nat.clog 2 M := by
    by_contra hu0
    have h0 : Nat.clog 2 M = 0 := by omega
    have hx : M ≤ 2 ^ 0 := h0 ▸ Nat.le_pow_clog (by omega) M
    omega
  have hu_lt : 2 ^ (Nat.clog 2 M - 1) < M := by
    by_contra hle
    have hclog : Nat.clog 2 M ≤ Nat.clog 2 M - 1 :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr (by omega)
    omega
  rw [show Nat.clog 2 M = (Nat.clog 2 M - 1) + 1 by omega, pow_succ']
  omega

/-- Check `readBits (shOffset + j * h) h < m` for `j = 0 .. k - 1`, rejecting on fail. -/
def shiftsValidLoop : ℕ → List (RegInstr 16)
  | 0 => []
  | j + 1 =>
    shiftsValidLoop j +++
      (loadConstProg stT1 stT2 j +++
        mulRegProg stT2 stT1 stH stT3 stT4 +++
        addRegProg stT2 stShOff stT3 +++
        readBitsInPlaceProg stT2 stH stT1 stT3 stT4 stT5 +++
        [RegInstr.clear stT2 1] +++
        ifLtProg stT1 stMm stT3 [] [RegInstr.reject])

/-- Compute `addr` fold over `j = 0 .. k - 1` into `stAddr`. -/
def addrFoldStep (t b : ℕ) (j : ℕ) : List (RegInstr 16) :=
  loadConstProg stT1 stT2 j +++
    mulRegProg stT2 stT1 stH stT3 stT4 +++
    addRegProg stT2 stShOff stT3 +++
    readBitsInPlaceProg stT2 stH stT1 stT3 stT4 stT5 +++
    addRegProg stT1 stI stT2 +++
    divModRegProg stT1 stMm stT2 stT3 stT4 +++
    loadConstProg stT1 stT2 j +++
    mulRegProg stT2 stT1 stMm stT4 stT5 +++
    addRegProg stT2 stT3 stT1 +++
    loadConstProg stT1 stT3 b +++
    mulRegProg stT3 stT2 stT1 stT4 stT5 +++
    loadConstProg stT1 stT2 t +++
    mulRegProg stT2 stA stT1 stT4 stT5 +++
    addRegProg stT3 stT2 stT1 +++
    readBitsConstProg stT3 stT1 stT2 stT4 t +++
    loadConstProg stT2 stT3 (2 ^ t) +++
    mulRegProg stT3 stAddr stT2 stT4 stT5 +++
    addRegProg stT3 stT1 stT2 +++
    [RegInstr.copy stT3 stAddr 1]

def addrFoldProg (t b : ℕ) : ℕ → List (RegInstr 16)
  | 0 => [RegInstr.clear stAddr 1]
  | k + 1 => addrFoldProg t b k +++ addrFoldStep t b k

/-- Check row `i` (`stI`) and column chunk `a` (`stA`) against truth table bit, rejecting on fail.
-/
def shiftTableCellCheck (k t b : ℕ) : List (RegInstr 16) :=
  addrFoldProg t b k +++
    mulRegProg stT1 stI stD stT2 stT3 +++
    addRegProg stT1 stKmb stT2 +++
    addRegProg stT1 stAddr stT2 +++
    readBitProg stT1 stT2 stT3 +++
    [RegInstr.clear stT1 1, RegInstr.inc stT1 2] +++
    rejectIfLtProg stT2 stT1 stT3 +++
    [RegInstr.inc stA 1]

/-- Complete `RegInstr 16` verifier for `ShiftTableTest k t b M`. -/
def shiftTableRegProg (k t b : ℕ) : List (RegInstr 16) :=
  if k = 0 ∨ t = 0 ∨ b = 0 then [RegInstr.reject]
  else
    let D := 2 ^ (k * t)
    let L := Nat.clog 2 (2 * (k * b + D) + 16)
    allocPow2Prog L stT1 stT2 +++
      scanLenAlloc4Prog stM +++
      loadConstProg stT1 stT2 4 +++
      rejectIfLtProg stM stT1 stT3 +++
      clog2RegProg stM stH stT1 stT2 +++
      loadConstProg stD stT1 D +++
      loadConstProg stT1 stT2 k +++
      mulRegProg stT3 stT1 stH stT4 stT5 +++
      rejectIfLtProg stM stT3 stT1 +++
      [RegInstr.copy stM stT1 1] +++
      subRegProg stT1 stT3 stT2 +++
      loadConstProg stT2 stT3 (k * b + D) +++
      divModRegProg stT1 stT2 stMm stT3 stT4 +++
      loadConstProg stT1 stT2 2 +++
      rejectIfLtProg stMm stT1 stT3 +++
      loadConstProg stT1 stT2 (k * b + D) +++
      mulRegProg stShOff stMm stT1 stT2 stT3 +++
      loadConstProg stT1 stT2 (k * b) +++
      mulRegProg stKmb stMm stT1 stT2 stT3 +++
      loadConstProg stRb stT1 (b / t) +++
      shiftsValidLoop k +++
      [RegInstr.clear stI 1] +++
      whileLtProg stI stMm
        ([RegInstr.clear stA 1] +++
          whileLtProg stA stRb (shiftTableCellCheck k t b) +++
          [RegInstr.inc stI 1]) +++
      [RegInstr.accept]

/-- Canonical Program 1 prefix encoding `ShiftTableTest k t b` for `Superlinear.ComputationLangs`.
-/
def prog1Prefix (k t b : ℕ) : List Bool :=
  let P := shiftTableRegProg k t b
  encodeProgList (P.length * instrStride 16) (compileTrans P)

theorem shiftTableRegProg_nonempty (k t b : ℕ) : 1 ≤ (shiftTableRegProg k t b).length := by
  unfold shiftTableRegProg
  split_ifs
  · simp
  · simp [appendProg_length]; omega

/-- Capacity bound `4 * 2^L + 4 * M` used during `shiftTableRegProg k t b`. -/
def shiftTableMaxCap (k t b M : ℕ) : ℕ :=
  let D := 2 ^ (k * t)
  let L := Nat.clog 2 (2 * (k * b + D) + 16)
  4 * 2 ^ L + 4 * M

/-- Uniform constant factor `K` for `fuel ≤ K * (M + 2)^3` on `shiftTableRegProg k t b`. -/
def shiftTableFuelCoeff (k t b : ℕ) : ℕ :=
  let D := 2 ^ (k * t)
  let L := Nat.clog 2 (2 * (k * b + D) + 16)
  100 * (2 ^ L + D + k * (2 ^ t + b) + 20) ^ 2

theorem List.all_finRange_iff {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).all p = true ↔ ∀ i (hi : i < n), p ⟨i, hi⟩ = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    exact h ⟨i, hi⟩ (List.mem_finRange ⟨i, hi⟩)
  · intro h x _
    exact h x.val x.isLt

theorem List.foldl_finRange_succ {α : Type*} (n : ℕ) (f : α → ℕ → α) (init : α) :
    (List.finRange (n + 1)).foldl (fun acc j => f acc j.val) init =
      f ((List.finRange n).foldl (fun acc j => f acc j.val) init) n := by
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
  congr 1
  rw [List.foldl_map]
  rfl

theorem shiftsValidLoop_run (k : ℕ)
    {dataBits : ℕ → Bool} {M maxCap cap dh m h shOff : ℕ} {regs : Fin 16 → ℕ}
    (hcap : cap ≤ maxCap) (h4M : 4 ≤ M)
    (hm : regs stMm = m) (hh : regs stH = h) (hsh : regs stShOff = shOff)
    (hm2 : 2 ≤ m) (hm_le : m ≤ M) (hsh_le : shOff + k * h ≤ M)
    (hh_eq : h = Nat.clog 2 M) (hpow_cap : 2 * M ≤ cap) (hM_cap : M + k < cap) :
    let pred : ℕ → Bool := fun j => decide (readBitsSpec dataBits M (shOff + j * h) h < m)
    if (List.finRange k).all (fun j => pred j.val) then
      ∃ ks ≤ k * (10 * (M + 2) ^ 2 + k * (2 * M + 6) + 20),
        ∃ regs' dh', dh' ≤ max dh (M + 1) ∧
          RunSteps (shiftsValidLoop k) dataBits M maxCap ks ⟨0, cap, regs, dh⟩
            ⟨(shiftsValidLoop k).length, cap, regs', dh'⟩ ∧
          (∀ r : Fin 16, r = stM ∨ r = stH ∨ r = stD ∨ r = stMm ∨ r = stShOff ∨
            r = stKmb ∨ r = stRb → regs' r = regs r)
    else
      ∃ ks ≤ k * (10 * (M + 2) ^ 2 + k * (2 * M + 6) + 20),
        HaltsClean (shiftsValidLoop k) dataBits M maxCap ks ⟨0, cap, regs, dh⟩ false := by
  intro pred
  induction k generalizing dh regs with
  | zero =>
    simp only [List.finRange_zero, List.all_nil, ↓reduceIte, shiftsValidLoop]
    exact ⟨0, Nat.zero_le _, regs, dh, le_max_left _ _, RunSteps.refl _ hcap, fun _ _ => rfl⟩
  | succ j ih =>
    have hj_sh : shOff + j * h ≤ M := by
      have : j * h ≤ (j + 1) * h := Nat.mul_le_mul_right h (Nat.le_succ j)
      omega
    have ih_j := ih hm hh hsh hj_sh (by omega) (dh := dh) (regs := regs)
    have hpow_M : 2 ^ h < 2 * M := by rw [hh_eq]; exact two_pow_clog_lt_two_mul (by omega)
    have hh_le_M : h ≤ M := by rw [hh_eq]; exact clog_le_self_nat M
    by_cases hprev : (List.finRange j).all (fun x => pred x.val) = true
    · rw [if_pos hprev] at ih_j
      obtain ⟨k1, hk1, regs1, dh1, hdh1, hrun1, hpres1⟩ := ih_j
      have hm1 : regs1 stMm = m := (hpres1 stMm (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hm
      have hh1 : regs1 stH = h := (hpres1 stH (Or.inr (Or.inl rfl))).trans hh
      have hsh1 : regs1 stShOff = shOff :=
        (hpres1 stShOff (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hsh
      obtain ⟨ka, hka, rA, hrunA, hrA_t1, hpresA⟩ :=
        loadConstProg_run stT1 stT2 (by decide) j (dataBits := dataBits) (M := M)
          (maxCap := maxCap) (regs := regs1) (dh := dh1) hcap (by omega)
      have hT1_H : rA stT1 * rA stH < cap := by
        rw [hrA_t1, hpresA stH (by decide) (by decide), hh1]
        have : j * h ≤ M := by omega
        omega
      obtain ⟨kb, hkb, rB, hrunB, hrB_t2, hpresB⟩ :=
        mulRegProg_run stT2 stT1 stH stT3 stT4 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hcap hT1_H
      have hT2_sh : rB stT2 + rB stShOff < cap := by
        rw [hrB_t2, hrA_t1, hpresA stH (by decide) (by decide), hh1,
          hpresB stShOff (by decide) (by decide) (by decide),
          hpresA stShOff (by decide) (by decide), hsh1]
        omega
      have hrunC := addRegProg_run stT2 stShOff stT3 (by decide) (dataBits := dataBits) (M := M)
        (maxCap := maxCap) (regs := rB) (dh := dh1) hcap hT2_sh
      let rC := Function.update (Function.update rB stT3 0) stT2 (rB stT2 + rB stShOff)
      have hrC_t2 : rC stT2 = shOff + j * h := by
        dsimp only [rC]
        rw [Function.update_self, hrB_t2, hrA_t1, hpresA stH (by decide) (by decide), hh1,
          hpresB stShOff (by decide) (by decide) (by decide),
          hpresA stShOff (by decide) (by decide), hsh1]
        omega
      have hrC_h : rC stH = h := by
        dsimp only [rC]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          hpresB stH (by decide) (by decide) (by decide), hpresA stH (by decide) (by decide), hh1]
      have hpow_c : 2 ^ rC stH ≤ cap := by rw [hrC_h]; omega
      have hoff_c : rC stT2 + rC stH ≤ cap := by
        rw [hrC_t2, hrC_h]
        have : shOff + j * h + h = shOff + (j + 1) * h := by ring
        omega
      have hlen_c : rC stH ≤ cap := by rw [hrC_h]; omega
      obtain ⟨kd, hkd, rD, dh2, hdh2, hrunD, hrD_t1, hpresD⟩ :=
        readBitsInPlaceProg_run stT2 stH stT1 stT3 stT4 stT5 (by decide)
          (dataBits := dataBits) (M := M) (maxCap := maxCap) (regs := rC) (dh := dh1)
          hcap (by omega) hpow_c hoff_c hlen_c
      have hrD_t1' : rD stT1 = readBitsSpec dataBits M (shOff + j * h) h := by
        rw [hrD_t1, hrC_t2, hrC_h]
      have hrD_mm : rD stMm = m := by
        rw [hpresD stMm (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp only [rC]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          hpresB stMm (by decide) (by decide) (by decide), hpresA stMm (by decide) (by decide), hm1]
      have hs_clr : stepRegInstr [RegInstr.clear stT2 1] dataBits M ⟨0, cap, rD, dh2⟩ =
          Sum.inr ⟨1, cap, Function.update rD stT2 0, dh2⟩ := by
        simp [stepRegInstr]
      let rE := Function.update rD stT2 0
      have hrE_t1 : rE stT1 = readBitsSpec dataBits M (shOff + j * h) h := by
        dsimp only [rE]
        rw [Function.update_of_ne (by decide : stT1 ≠ stT2), hrD_t1']
      have hrE_mm : rE stMm = m := by
        dsimp only [rE]
        rw [Function.update_of_ne (by decide : stMm ≠ stT2), hrD_mm]
      have hstep_cost : ka + (kb + (2 * rB stShOff + 2 + (kd + (1 + (0 + 2))))) ≤
          10 * (M + 2) ^ 2 + (j + 1) * (2 * M + 6) + 20 := by
        have hka' : ka ≤ 8 * j + 4 := hka
        have hrA' : rA stT1 = j := hrA_t1
        have hrAh' : rA stH = h := (hpresA stH (by decide) (by decide)).trans hh1
        have hkb' : kb ≤ j * (2 * h + 4) + 3 := by rwa [hrA', hrAh'] at hkb
        have hshB : rB stShOff = shOff :=
          (hpresB stShOff (by decide) (by decide) (by decide)).trans
            ((hpresA stShOff (by decide) (by decide)).trans hsh1)
        have hkd' : kd ≤ h * (3 * 2 ^ h + 2 * (shOff + j * h + h) + 17) + 3 := by
          rw [hrC_h, hrC_t2] at hkd; exact hkd
        have hmul_j : j * (2 * h + 4) ≤ (j + 1) * (2 * M + 4) :=
          Nat.mul_le_mul (Nat.le_succ j) (by omega)
        have h1 : shOff + j * h + h ≤ M := by
          have : shOff + j * h + h = shOff + (j + 1) * h := by ring
          omega
        have hmul_h : h * (3 * 2 ^ h + 2 * (shOff + j * h + h) + 17) ≤ M * (8 * M + 17) :=
          Nat.mul_le_mul hh_le_M (by omega)
        have hh_pos : 1 ≤ h := by
          have : 1 ≤ Nat.clog 2 M := by
            by_contra h0
            have h0' : Nat.clog 2 M = 0 := by omega
            have hx : M ≤ 2 ^ 0 := h0' ▸ Nat.le_pow_clog (by omega) M
            omega
          omega
        have hj_le_M : j + 1 ≤ M := by
          have : (j + 1) * 1 ≤ (j + 1) * h := Nat.mul_le_mul_left _ hh_pos
          omega
        have hka_M : ka ≤ 8 * M + 4 := by omega
        have hsq : 10 * (M + 2) ^ 2 = 10 * (M * M) + 40 * M + 40 := by ring
        have hmh : M * (8 * M + 17) = 8 * (M * M) + 17 * M := by ring
        have hmm_le : 8 * (M * M) ≤ 10 * (M * M) := Nat.mul_le_mul_right _ (by omega)
        have hm_le_rhs : (j + 1) * (2 * M + 4) ≤ (j + 1) * (2 * M + 6) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have hall_eq : (List.finRange (j + 1)).all (fun x => pred x.val) =
          ((List.finRange j).all (fun x => pred x.val) && pred j) := by
        rw [List.finRange_succ_last, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        congr 1
        simp [List.all_map, Function.comp_def]
      rw [hall_eq, hprev, Bool.true_and]
      by_cases hlast : pred j = true
      · rw [if_pos hlast]
        have hlt_jm : rE stT1 < rE stMm := by
          rw [hrE_t1, hrE_mm]
          simpa [pred] using hlast
        have hrunF := ifLtProg_run_true stT1 stMm stT3 [] [RegInstr.reject]
          (dataBits := dataBits) (M := M) hlt_jm hcap (RunSteps.refl ⟨0, cap, rE, dh2⟩ hcap)
        have hrun_step := RunSteps.of_seq hrunA (RunSteps.of_seq hrunB
          (RunSteps.of_seq hrunC (RunSteps.of_seq hrunD
            (RunSteps.of_seq (RunSteps.single hs_clr hcap) hrunF))))
        have hrun_full := RunSteps.of_seq hrun1 hrun_step
        refine ⟨k1 + (ka + (kb + (2 * rB stShOff + 2 + (kd + (1 + (0 + 2)))))), ?_,
          rE, dh2, le_trans hdh2 (max_le hdh1 (le_max_right dh (M + 1))), ?_, ?_⟩
        · have hstep_le : ka + (kb + (2 * rB stShOff + 2 + (kd + (1 + (0 + 2))))) ≤
              10 * (M + 2) ^ 2 + (j + 1) * (2 * M + 6) + 20 := hstep_cost
          have hmul_c := Nat.mul_le_mul_right (2 * M + 6) (Nat.le_add_right j 1)
          have hk1_le : k1 ≤ j * (10 * (M + 2) ^ 2 + (j + 1) * (2 * M + 6) + 20) := by
            have := Nat.mul_le_mul_left j (by omega :
              10 * (M + 2) ^ 2 + j * (2 * M + 6) + 20 ≤
              10 * (M + 2) ^ 2 + (j + 1) * (2 * M + 6) + 20)
            omega
          rw [Nat.add_mul, Nat.one_mul]
          omega
        · simpa [shiftsValidLoop, appendProg_length, Nat.add_assoc] using hrun_full
        · intro r hr
          have hne_t1 : r ≠ stT1 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne_t2 : r ≠ stT2 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne_t3 : r ≠ stT3 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne_t4 : r ≠ stT4 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne_t5 : r ≠ stT5 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          dsimp only [rE]
          rw [Function.update_of_ne hne_t2, hpresD r hne_t2 hne_t1 hne_t3 hne_t4 hne_t5]
          dsimp only [rC]
          rw [Function.update_of_ne hne_t2, Function.update_of_ne hne_t3,
            hpresB r hne_t2 hne_t3 hne_t4, hpresA r hne_t1 hne_t2]
          exact hpres1 r hr
      · have hlast_f : pred j = false := Bool.eq_false_iff.mpr hlast
        rw [if_neg (by simp [hlast_f])]
        have hge_jm : rE stMm ≤ rE stT1 := by
          rw [hrE_t1, hrE_mm]
          have : ¬ readBitsSpec dataBits M (shOff + j * h) h < m := by
            simpa [pred] using hlast_f
          omega
        have hrunF : HaltsClean (ifLtProg stT1 stMm stT3 [] [RegInstr.reject])
            dataBits M maxCap 1 ⟨0, cap, rE, dh2⟩ false := by
          have h0 : stepRegInstr (ifLtProg stT1 stMm stT3 [] [RegInstr.reject]) dataBits M
              ⟨0, cap, rE, dh2⟩ = Sum.inr ⟨2, cap, rE, dh2⟩ := by
            simp [stepRegInstr, ifLtProg, show ¬ rE stT1 < rE stMm by omega]
          have hs_rej : stepRegInstr (ifLtProg stT1 stMm stT3 [] [RegInstr.reject]) dataBits M
              ⟨2, cap, rE, dh2⟩ = Sum.inl false := by
            simp [stepRegInstr, ifLtProg, shiftInstr]
          exact ⟨1, le_rfl, ⟨2, cap, rE, dh2⟩, RunSteps.single h0 hcap,
            by simp [ifLtProg_length], hs_rej⟩
        have hhalt_step := HaltsClean.seq_right hrunA (HaltsClean.seq_right hrunB
          (HaltsClean.seq_right hrunC (HaltsClean.seq_right hrunD
            (HaltsClean.seq_right (RunSteps.single hs_clr hcap) hrunF))))
        have hhalt_full := HaltsClean.seq_right hrun1 hhalt_step
        refine ⟨k1 + (ka + (kb + (2 * rB stShOff + 2 + (kd + (1 + 1))))), ?_, ?_⟩
        · have hmul_c := Nat.mul_le_mul_right (2 * M + 6) (Nat.le_add_right j 1)
          have hk1_le : k1 ≤ j * (10 * (M + 2) ^ 2 + (j + 1) * (2 * M + 6) + 20) := by
            have := Nat.mul_le_mul_left j (by omega :
              10 * (M + 2) ^ 2 + j * (2 * M + 6) + 20 ≤
              10 * (M + 2) ^ 2 + (j + 1) * (2 * M + 6) + 20)
            omega
          rw [Nat.add_mul, Nat.one_mul]
          omega
        · simpa [shiftsValidLoop, appendProg_length, Nat.add_assoc] using hhalt_full
    · have hprev_f : (List.finRange j).all (fun x => pred x.val) = false :=
        Bool.eq_false_iff.mpr hprev
      rw [if_neg (by simp [hprev_f])] at ih_j
      obtain ⟨k1, hk1, hh1⟩ := ih_j
      have hfalse_succ : (List.finRange (j + 1)).all (fun x => pred x.val) = false := by
        rw [List.finRange_succ_last, List.all_append, List.all_map]
        have heq : (List.finRange j).all ((fun x => pred x.val) ∘ Fin.castSucc) = false := by
          simpa [Function.comp_def, Fin.val_castSucc] using hprev_f
        rw [heq]
        simp
      rw [if_neg (by rw [hfalse_succ]; simp)]
      refine ⟨k1, ?_, ?_⟩
      · have hmul_c := Nat.mul_le_mul_right (2 * M + 6) (Nat.le_add_right j 1)
        have := Nat.mul_le_mul_left j (by omega :
          10 * (M + 2) ^ 2 + j * (2 * M + 6) + 20 ≤
          10 * (M + 2) ^ 2 + (j + 1) * (2 * M + 6) + 20)
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · dsimp only [shiftsValidLoop]
        exact HaltsClean.seq_left hh1

/-! ### Step 2: Program 1 (`ShiftTableTest`) Exact Execution & `ProgramsFitInLProp` Part 1 -/

theorem shiftInstr_shiftInstr {R : ℕ} (d₁ d₂ : ℕ) (ins : RegInstr R) :
    shiftInstr d₁ (shiftInstr d₂ ins) = shiftInstr (d₁ + d₂) ins := by
  cases ins <;> simp [shiftInstr, Nat.add_assoc]

theorem appendProg_assoc {R : ℕ} (P Q S : List (RegInstr R)) :
    (P +++ Q) +++ S = P +++ (Q +++ S) := by
  simp only [appendProg, List.append_assoc, List.map_append, List.map_map,
    List.length_append, List.length_map]
  congr 2
  ext ins
  simp [Function.comp_def, shiftInstr_shiftInstr]

theorem addrFoldStep_partA (j : ℕ)
    {dataBits : ℕ → Bool} {M maxCap cap dh m h shOff i : ℕ} {regs : Fin 16 → ℕ}
    (hcap : cap ≤ maxCap) (hm2 : 2 ≤ m) (hi : i < m)
    (hh_eq : h = Nat.clog 2 M) (h4M : 4 ≤ M)
    (hregs : regs stH = h ∧ regs stMm = m ∧ regs stShOff = shOff ∧ regs stI = i)
    (hsh : shOff + (j + 1) * h ≤ M) (hjm : (j + 1) * m ≤ M) (hpow_cap : 2 * M ≤ cap)
    (hsj : readBitsSpec dataBits M (shOff + j * h) h < m) :
    let progA := loadConstProg stT1 stT2 j +++ mulRegProg stT2 stT1 stH stT3 stT4 +++
      addRegProg stT2 stShOff stT3 +++ readBitsInPlaceProg stT2 stH stT1 stT3 stT4 stT5 +++
      addRegProg stT1 stI stT2 +++ divModRegProg stT1 stMm stT2 stT3 stT4 +++
      loadConstProg stT1 stT2 j +++ mulRegProg stT2 stT1 stMm stT4 stT5 +++
      addRegProg stT2 stT3 stT1
    let blk := (i + readBitsSpec dataBits M (shOff + j * h) h) % m
    ∃ ks ≤ 18 * (M + 2) ^ 2, ∃ rA dh1, dh1 ≤ max dh (M + 1) ∧
      RunSteps progA dataBits M maxCap ks ⟨0, cap, regs, dh⟩
        ⟨progA.length, cap, rA, dh1⟩ ∧
      rA stT2 = j * m + blk ∧ blk < m ∧
      (∀ r : Fin 16, r = stM ∨ r = stH ∨ r = stD ∨ r = stMm ∨ r = stShOff ∨ r = stKmb ∨
        r = stRb ∨ r = stI ∨ r = stA ∨ r = stAddr → rA r = regs r) := by
  intro progA blk
  rcases hregs with ⟨hrH, hrMm, hrSh, hrI⟩
  have hpow_M : 2 ^ h < 2 * M := by rw [hh_eq]; exact two_pow_clog_lt_two_mul (by omega)
  have hh_le_M : h ≤ M := by rw [hh_eq]; exact clog_le_self_nat M
  have hh_pos : 1 ≤ h := by
    by_contra h0
    have h0' : Nat.clog 2 M = 0 := by omega
    have hx : M ≤ 2 ^ 0 := h0' ▸ Nat.le_pow_clog (by omega) M
    omega
  have hj_le_M : j + 1 ≤ M := by
    have : (j + 1) * 1 ≤ (j + 1) * h := Nat.mul_le_mul_left _ hh_pos
    omega
  have hm_le : m ≤ M := by
    have := Nat.mul_le_mul_right m (by omega : 1 ≤ j + 1)
    omega
  have hjh_le : j * h ≤ (j + 1) * h := Nat.mul_le_mul_right h (Nat.le_add_right j 1)
  obtain ⟨k1, hk1, r1, hrun1, hr1_t1, hp1⟩ :=
    loadConstProg_run stT1 stT2 (by decide) j (dataBits := dataBits) (M := M) (maxCap := maxCap)
      (regs := regs) (dh := dh) hcap (by omega)
  have h1_lt : r1 stT1 * r1 stH < cap := by
    rw [hr1_t1, hp1 stH (by decide) (by decide), hrH]; omega
  obtain ⟨k2, hk2, r2, hrun2, hr2_t2, hp2⟩ :=
    mulRegProg_run stT2 stT1 stH stT3 stT4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (dataBits := dataBits) (M := M) (dh := dh) hcap h1_lt
  have h2_lt : r2 stT2 + r2 stShOff < cap := by
    rw [hr2_t2, hr1_t1, hp1 stH (by decide) (by decide), hrH,
      hp2 stShOff (by decide) (by decide) (by decide), hp1 stShOff (by decide) (by decide), hrSh]
    omega
  have hrun3 := addRegProg_run stT2 stShOff stT3 (by decide) (dataBits := dataBits) (M := M)
    (maxCap := maxCap) (regs := r2) (dh := dh) hcap h2_lt
  let r3 := Function.update (Function.update r2 stT3 0) stT2 (r2 stT2 + r2 stShOff)
  have hr3_t2 : r3 stT2 = shOff + j * h := by
    dsimp only [r3]
    rw [Function.update_self, hr2_t2, hr1_t1, hp1 stH (by decide) (by decide), hrH,
      hp2 stShOff (by decide) (by decide) (by decide), hp1 stShOff (by decide) (by decide), hrSh]
    omega
  have hr3_h : r3 stH = h := by
    dsimp only [r3]
    rw [Function.update_of_ne (by decide : stH ≠ stT2),
      Function.update_of_ne (by decide : stH ≠ stT3),
      hp2 stH (by decide) (by decide) (by decide), hp1 stH (by decide) (by decide), hrH]
  have hsh_add : shOff + j * h + h = shOff + (j + 1) * h := by ring
  obtain ⟨k4, hk4, r4, dh1, hdh1, hrun4, hr4_t1, hp4⟩ :=
    readBitsInPlaceProg_run stT2 stH stT1 stT3 stT4 stT5 (by decide)
      (dataBits := dataBits) (M := M) (maxCap := maxCap) (regs := r3) (dh := dh)
      hcap (by omega) (by rw [hr3_h]; omega) (by rw [hr3_t2, hr3_h]; omega) (by rw [hr3_h]; omega)
  have hr4_val : r4 stT1 = readBitsSpec dataBits M (shOff + j * h) h := by
    rw [hr4_t1, hr3_t2, hr3_h]
  have hr4_i : r4 stI = i := by
    rw [hp4 stI (by decide) (by decide) (by decide) (by decide) (by decide)]
    dsimp only [r3]
    rw [Function.update_of_ne (by decide : stI ≠ stT2),
      Function.update_of_ne (by decide : stI ≠ stT3),
      hp2 stI (by decide) (by decide) (by decide), hp1 stI (by decide) (by decide), hrI]
  have hr4_mm : r4 stMm = m := by
    rw [hp4 stMm (by decide) (by decide) (by decide) (by decide) (by decide)]
    dsimp only [r3]
    rw [Function.update_of_ne (by decide : stMm ≠ stT2),
      Function.update_of_ne (by decide : stMm ≠ stT3),
      hp2 stMm (by decide) (by decide) (by decide), hp1 stMm (by decide) (by decide), hrMm]
  have h4_lt : r4 stT1 + r4 stI < cap := by rw [hr4_val, hr4_i]; omega
  have hrun5 := addRegProg_run stT1 stI stT2 (by decide) (dataBits := dataBits) (M := M)
    (maxCap := maxCap) (regs := r4) (dh := dh1) hcap h4_lt
  let r5 := Function.update (Function.update r4 stT2 0) stT1 (r4 stT1 + r4 stI)
  have hr5_t1 : r5 stT1 = i + readBitsSpec dataBits M (shOff + j * h) h := by
    dsimp only [r5]; rw [Function.update_self, hr4_val, hr4_i]; omega
  have hr5_mm : r5 stMm = m := by
    dsimp only [r5]
    rw [Function.update_of_ne (by decide : stMm ≠ stT1),
      Function.update_of_ne (by decide : stMm ≠ stT2), hr4_mm]
  obtain ⟨k6, hk6, r6, hrun6, hr6_q, hr6_rem, hp6⟩ :=
    divModRegProg_run stT1 stMm stT2 stT3 stT4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (dataBits := dataBits) (M := M) (maxCap := maxCap) (regs := r5) (dh := dh1) hcap
      (by rw [hr5_mm]; omega) (by rw [hr5_t1]; omega)
  let _ := hr6_q
  have hblk_lt : blk < m := Nat.mod_lt _ (by omega)
  have hr6_t3 : r6 stT3 = blk := by rw [hr6_rem, hr5_t1, hr5_mm]
  have hr6_pres : ∀ r : Fin 16, r = stM ∨ r = stH ∨ r = stD ∨ r = stMm ∨ r = stShOff ∨
      r = stKmb ∨ r = stRb ∨ r = stI ∨ r = stA ∨ r = stAddr → r6 r = regs r := by
    intro r hr
    have hne1 : r ≠ stT1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne2 : r ≠ stT2 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne3 : r ≠ stT3 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne4 : r ≠ stT4 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne5 : r ≠ stT5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hp6 r hne2 hne3 hne4]
    dsimp only [r5]
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
      hp4 r hne2 hne1 hne3 hne4 hne5]
    dsimp only [r3]
    rw [Function.update_of_ne hne2, Function.update_of_ne hne3,
      hp2 r hne2 hne3 hne4, hp1 r hne1 hne2]
  have hr6_mm : r6 stMm = m := (hr6_pres stMm (by tauto)).trans hrMm
  obtain ⟨k7, hk7, r7, hrun7, hr7_t1, hp7⟩ :=
    loadConstProg_run stT1 stT2 (by decide) j (dataBits := dataBits) (M := M) (maxCap := maxCap)
      (regs := r6) (dh := dh1) hcap (by omega)
  have hjm_lt_cap : r7 stT1 * r7 stMm < cap := by
    rw [hr7_t1, hp7 stMm (by decide) (by decide), hr6_mm]
    have : j * m ≤ (j + 1) * m := Nat.mul_le_mul_right m (Nat.le_add_right j 1)
    omega
  obtain ⟨k8, hk8, r8, hrun8, hr8_t2, hp8⟩ :=
    mulRegProg_run stT2 stT1 stMm stT4 stT5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (dataBits := dataBits) (M := M) (dh := dh1) hcap
      hjm_lt_cap
  have hr8_t2' : r8 stT2 = j * m := by
    rw [hr8_t2, hr7_t1, hp7 stMm (by decide) (by decide), hr6_mm]
  have hr8_t3' : r8 stT3 = blk := by
    rw [hp8 stT3 (by decide) (by decide) (by decide), hp7 stT3 (by decide) (by decide), hr6_t3]
  have hjm_blk_lt : j * m + blk < (j + 1) * m := by
    have : (j + 1) * m = j * m + m := by ring
    omega
  have h8_lt : r8 stT2 + r8 stT3 < cap := by rw [hr8_t2', hr8_t3']; omega
  have hrun9 := addRegProg_run stT2 stT3 stT1 (by decide) (dataBits := dataBits) (M := M)
    (maxCap := maxCap) (regs := r8) (dh := dh1) hcap h8_lt
  let r9 := Function.update (Function.update r8 stT1 0) stT2 (r8 stT2 + r8 stT3)
  have hrunA := RunSteps.of_seq hrun1 (RunSteps.of_seq hrun2 (RunSteps.of_seq hrun3
    (RunSteps.of_seq hrun4 (RunSteps.of_seq hrun5 (RunSteps.of_seq hrun6
      (RunSteps.of_seq hrun7 (RunSteps.of_seq hrun8 hrun9)))))))
  have hk1_m : k1 ≤ 8 * M + 4 := by linarith only [hk1, hj_le_M]
  have hk2_m : k2 ≤ 2 * (M * M) + 4 * M + 3 := by
    have hmul : r1 stT1 * (2 * r1 stH + 4) ≤ M * (2 * M + 4) := by
      rw [hr1_t1, hp1 stH (by decide) (by decide), hrH]
      exact Nat.mul_le_mul (by linarith only [hj_le_M]) (by linarith only [hh_le_M])
    linarith only [hk2, hmul, show M * (2 * M + 4) = 2 * (M * M) + 4 * M by ring]
  have hk3_m : 2 * r2 stShOff + 2 ≤ 2 * M + 2 := by
    have hsh_eq : r2 stShOff = shOff := by
      rw [hp2 stShOff (by decide) (by decide) (by decide),
        hp1 stShOff (by decide) (by decide), hrSh]
    have hj0 : 0 ≤ (j + 1) * h := Nat.zero_le _
    linarith only [hsh_eq, hsh, hj0]
  have hk4_m : k4 ≤ 8 * (M * M) + 17 * M + 3 := by
    have hmul : r3 stH * (3 * 2 ^ r3 stH + 2 * (r3 stT2 + r3 stH) + 17) ≤ M * (8 * M + 17) := by
      rw [hr3_t2, hr3_h]
      exact Nat.mul_le_mul hh_le_M (by linarith only [hpow_M, hsh, hsh_add])
    linarith only [hk4, hmul, show M * (8 * M + 17) = 8 * (M * M) + 17 * M by ring]
  have hk5_m : 2 * r4 stI + 2 ≤ 2 * M + 2 := by linarith only [hr4_i, hi, hm_le]
  have hk6_m : k6 ≤ 12 * M + 3 := by
    rw [hr5_t1] at hk6; linarith only [hk6, hi, hsj, hm_le]
  have hk7_m : k7 ≤ 8 * M + 4 := by linarith only [hk7, hj_le_M]
  have hk8_m : k8 ≤ 2 * (M * M) + 4 * M + 3 := by
    have hmul : r7 stT1 * (2 * r7 stMm + 4) ≤ M * (2 * M + 4) := by
      rw [hr7_t1, hp7 stMm (by decide) (by decide), hr6_mm]
      exact Nat.mul_le_mul (by linarith only [hj_le_M]) (by linarith only [hm_le])
    linarith only [hk8, hmul, show M * (2 * M + 4) = 2 * (M * M) + 4 * M by ring]
  have hk9_m : 2 * r8 stT3 + 2 ≤ 2 * M + 2 := by linarith only [hr8_t3', hblk_lt, hm_le]
  have hkA_le : k1 + (k2 + (2 * r2 stShOff + 2 + (k4 + (2 * r4 stI + 2 + (k6 + (k7 + (k8 +
      (2 * r8 stT3 + 2)))))))) ≤ 18 * (M + 2) ^ 2 := by
    have hM2 : 18 * (M + 2) ^ 2 = 18 * (M * M) + 72 * M + 72 := by ring
    linarith only [hM2, hk1_m, hk2_m, hk3_m, hk4_m, hk5_m, hk6_m, hk7_m, hk8_m, hk9_m]
  refine ⟨_, hkA_le, r9, dh1, hdh1, ?_, ?_, hblk_lt, ?_⟩
  · simpa [progA, appendProg_length, Nat.add_assoc] using hrunA
  · dsimp only [r9]; rw [Function.update_self, hr8_t2', hr8_t3']
  · intro r hr
    have hne1 : r ≠ stT1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne2 : r ≠ stT2 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne4 : r ≠ stT4 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne5 : r ≠ stT5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    dsimp only [r9]
    rw [Function.update_of_ne hne2, Function.update_of_ne hne1,
      hp8 r hne2 hne4 hne5, hp7 r hne1 hne2]
    exact hr6_pres r hr

theorem addrFoldStep_partB (t b j : ℕ)
    {dataBits : ℕ → Bool} {M maxCap cap dh1 m a acc blk : ℕ} {rA : Fin 16 → ℕ}
    (hcap : cap ≤ maxCap) (ht1 : 1 ≤ t) (hb1 : 1 ≤ b) (htb : t ≤ b)
    (h4M : 4 ≤ M) (ha : a * t + t ≤ b) (hblk : j * m + blk < (j + 1) * m)
    (hkmb : (j + 1) * m * b ≤ M) (h2t : 2 ^ t ≤ M) (hacc : acc * 2 ^ t + 2 ^ t ≤ M)
    (hpow_cap : 2 * M ≤ cap)
    (hrA : rA stT2 = j * m + blk ∧ rA stA = a ∧ rA stAddr = acc) :
    let progB := loadConstProg stT1 stT3 b +++ mulRegProg stT3 stT2 stT1 stT4 stT5 +++
      loadConstProg stT1 stT2 t +++ mulRegProg stT2 stA stT1 stT4 stT5 +++
      addRegProg stT3 stT2 stT1 +++ readBitsConstProg stT3 stT1 stT2 stT4 t +++
      loadConstProg stT2 stT3 (2 ^ t) +++ mulRegProg stT3 stAddr stT2 stT4 stT5 +++
      addRegProg stT3 stT1 stT2 +++ [RegInstr.copy stT3 stAddr 1]
    ∃ ks ≤ 22 * (M + 2) ^ 2, ∃ rB dh2, dh2 ≤ max dh1 (M + 1) ∧
      RunSteps progB dataBits M maxCap ks ⟨0, cap, rA, dh1⟩ ⟨progB.length, cap, rB, dh2⟩ ∧
      rB stAddr = acc * 2 ^ t + readBitsSpec dataBits M ((j * m + blk) * b + a * t) t ∧
      (∀ r : Fin 16, r = stM ∨ r = stH ∨ r = stD ∨ r = stMm ∨ r = stShOff ∨ r = stKmb ∨
        r = stRb ∨ r = stI ∨ r = stA → rB r = rA r) := by
  intro progB
  rcases hrA with ⟨hrA_t2, hrA_a, hrA_addr⟩
  have _ := hb1
  have hjm_le : (j + 1) * m ≤ M := by
    have := Nat.mul_le_mul_left ((j + 1) * m) hb1; omega
  have hb_le : b ≤ M := by
    have hpos : 1 ≤ (j + 1) * m := by nlinarith only [hblk]
    have := Nat.mul_le_mul_right b hpos; omega
  have htb_M : t ≤ M := le_trans htb hb_le
  have h2t_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hacc_le : acc ≤ M := by
    have := Nat.mul_le_mul_left acc h2t_pos; omega
  obtain ⟨k10, hk10, r10, hrun10, hr10_t1, hp10⟩ :=
    loadConstProg_run stT1 stT3 (by decide) b (dataBits := dataBits) (M := M) (maxCap := maxCap)
      (regs := rA) (dh := dh1) hcap (by omega)
  have hr10_t2 : r10 stT2 = j * m + blk := (hp10 stT2 (by decide) (by decide)).trans hrA_t2
  have h10_lt : r10 stT2 * r10 stT1 < cap := by
    rw [hr10_t2, hr10_t1]
    have : (j * m + blk) * b ≤ (j + 1) * m * b := Nat.mul_le_mul_right b (le_of_lt hblk)
    omega
  obtain ⟨k11, hk11, r11, hrun11, hr11_t3, hp11⟩ :=
    mulRegProg_run stT3 stT2 stT1 stT4 stT5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (dataBits := dataBits) (M := M) (dh := dh1) hcap h10_lt
  have hr11_t3' : r11 stT3 = (j * m + blk) * b := by rw [hr11_t3, hr10_t2, hr10_t1]
  have hr11_a : r11 stA = a :=
    (hp11 stA (by decide) (by decide) (by decide)).trans
      ((hp10 stA (by decide) (by decide)).trans hrA_a)
  obtain ⟨k12, hk12, r12, hrun12, hr12_t1, hp12⟩ :=
    loadConstProg_run stT1 stT2 (by decide) t (dataBits := dataBits) (M := M) (maxCap := maxCap)
      (regs := r11) (dh := dh1) hcap (by omega)
  have hr12_a : r12 stA = a := (hp12 stA (by decide) (by decide)).trans hr11_a
  have h12_lt : r12 stA * r12 stT1 < cap := by rw [hr12_a, hr12_t1]; omega
  obtain ⟨k13, hk13, r13, hrun13, hr13_t2, hp13⟩ :=
    mulRegProg_run stT2 stA stT1 stT4 stT5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (dataBits := dataBits) (M := M) (dh := dh1) hcap h12_lt
  have hr13_t2' : r13 stT2 = a * t := by rw [hr13_t2, hr12_a, hr12_t1]
  have hr13_t3' : r13 stT3 = (j * m + blk) * b := by
    rw [hp13 stT3 (by decide) (by decide) (by decide),
      hp12 stT3 (by decide) (by decide), hr11_t3']
  have hblk_off_bound : (j * m + blk) * b + a * t + t ≤ M := by
    have h1 : (j * m + blk) * b + b = (j * m + blk + 1) * b := by ring
    have h2 : (j * m + blk + 1) * b ≤ (j + 1) * m * b := Nat.mul_le_mul_right b hblk
    omega
  have h13_lt : r13 stT3 + r13 stT2 < cap := by rw [hr13_t3', hr13_t2']; omega
  have hrun14 := addRegProg_run stT3 stT2 stT1 (by decide) (dataBits := dataBits) (M := M)
    (maxCap := maxCap) (regs := r13) (dh := dh1) hcap h13_lt
  let r14 := Function.update (Function.update r13 stT1 0) stT3 (r13 stT3 + r13 stT2)
  have hr14_t3 : r14 stT3 = (j * m + blk) * b + a * t := by
    dsimp only [r14]; rw [Function.update_self, hr13_t3', hr13_t2']
  obtain ⟨k15, hk15, r15, dh2, hdh2, hrun15, hr15_t1, hp15⟩ :=
    readBitsConstProg_run stT3 stT1 stT2 stT4 (by decide) t (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (regs := r14) (dh := dh1) hcap (by omega) (by omega)
      (by rw [hr14_t3]; omega)
  let bitVal := readBitsSpec dataBits M ((j * m + blk) * b + a * t) t
  have hbitVal_lt : bitVal < 2 ^ t := readBitsSpec_lt_pow dataBits M _ t
  have hr15_t1' : r15 stT1 = bitVal := by rw [hr15_t1, hr14_t3]
  have hr15_addr : r15 stAddr = acc := by
    rw [hp15 stAddr (by decide) (by decide) (by decide) (by decide)]
    dsimp only [r14]
    rw [Function.update_of_ne (by decide : stAddr ≠ stT3),
      Function.update_of_ne (by decide : stAddr ≠ stT1),
      hp13 stAddr (by decide) (by decide) (by decide), hp12 stAddr (by decide) (by decide),
      hp11 stAddr (by decide) (by decide) (by decide), hp10 stAddr (by decide) (by decide),
      hrA_addr]
  obtain ⟨k16, hk16, r16, hrun16, hr16_t2, hp16⟩ :=
    loadConstProg_run stT2 stT3 (by decide) (2 ^ t) (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (regs := r15) (dh := dh2) hcap
      (lt_of_le_of_lt h2t (by linarith only [hpow_cap, h4M]))
  have hr16_addr : r16 stAddr = acc := (hp16 stAddr (by decide) (by decide)).trans hr15_addr
  have hr16_t1 : r16 stT1 = bitVal := (hp16 stT1 (by decide) (by decide)).trans hr15_t1'
  have h16_lt : r16 stAddr * r16 stT2 < cap := by
    rw [hr16_addr, hr16_t2]; linarith only [hacc, hpow_cap, h2t_pos, h4M]
  obtain ⟨k17, hk17, r17, hrun17, hr17_t3, hp17⟩ :=
    mulRegProg_run stT3 stAddr stT2 stT4 stT5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (dataBits := dataBits) (M := M) (dh := dh2) hcap h16_lt
  have hr17_t3' : r17 stT3 = acc * 2 ^ t := by rw [hr17_t3, hr16_addr, hr16_t2]
  have hr17_t1 : r17 stT1 = bitVal := (hp17 stT1 (by decide) (by decide) (by decide)).trans hr16_t1
  have h17_lt : r17 stT3 + r17 stT1 < cap := by
    rw [hr17_t3', hr17_t1]; linarith only [hacc, hpow_cap, h4M, hbitVal_lt]
  have hrun18 := addRegProg_run stT3 stT1 stT2 (by decide) (dataBits := dataBits) (M := M)
    (maxCap := maxCap) (regs := r17) (dh := dh2) hcap h17_lt
  let r18 := Function.update (Function.update r17 stT2 0) stT3 (r17 stT3 + r17 stT1)
  have hs19 : stepRegInstr [RegInstr.copy stT3 stAddr 1] dataBits M ⟨0, cap, r18, dh2⟩ =
      Sum.inr ⟨1, cap, Function.update r18 stAddr (r18 stT3), dh2⟩ := by
    simp [stepRegInstr]
  let r19 := Function.update r18 stAddr (r18 stT3)
  have hrunB := RunSteps.of_seq hrun10 (RunSteps.of_seq hrun11 (RunSteps.of_seq hrun12
    (RunSteps.of_seq hrun13 (RunSteps.of_seq hrun14 (RunSteps.of_seq hrun15
      (RunSteps.of_seq hrun16 (RunSteps.of_seq hrun17 (RunSteps.of_seq hrun18
        (RunSteps.single hs19 hcap)))))))))
  have hk10_m : k10 ≤ 8 * M + 4 := by linarith only [hk10, hb_le]
  have hk11_m : k11 ≤ 2 * (M * M) + 4 * M + 3 := by
    have hmul : r10 stT2 * (2 * r10 stT1 + 4) ≤ M * (2 * M + 4) := by
      rw [hr10_t2, hr10_t1]
      exact Nat.mul_le_mul (by linarith only [hblk, hjm_le]) (by linarith only [hb_le])
    linarith only [hk11, hmul, show M * (2 * M + 4) = 2 * (M * M) + 4 * M by ring]
  have hk12_m : k12 ≤ 8 * M + 4 := by linarith only [hk12, htb_M]
  have hk13_m : k13 ≤ 2 * (M * M) + 4 * M + 3 := by
    have ha_le : a ≤ M := by
      have := Nat.mul_le_mul_left a ht1; linarith only [this, ha, hb_le]
    have hmul : r12 stA * (2 * r12 stT1 + 4) ≤ M * (2 * M + 4) := by
      rw [hr12_a, hr12_t1]; exact Nat.mul_le_mul ha_le (by linarith only [htb_M])
    linarith only [hk13, hmul, show M * (2 * M + 4) = 2 * (M * M) + 4 * M by ring]
  have hk14_m : 2 * r13 stT2 + 2 ≤ 2 * M + 2 := by linarith only [hr13_t2', ha, hb_le]
  have hk15_m : k15 ≤ 5 * (M * M) + 14 * M + 1 := by
    have h1 : r14 stT3 + t ≤ M := by rw [hr14_t3]; exact hblk_off_bound
    have h2 : t * (3 * 2 ^ t + 2 * (r14 stT3 + t) + 14) ≤ M * (5 * M + 14) :=
      Nat.mul_le_mul htb_M (by linarith only [h2t, h1])
    linarith only [hk15, h2, show M * (5 * M + 14) = 5 * (M * M) + 14 * M by ring]
  have hk16_m : k16 ≤ 8 * M + 4 := by linarith only [hk16, h2t]
  have hk17_m : k17 ≤ 2 * (M * M) + 4 * M + 3 := by
    have hmul : r16 stAddr * (2 * r16 stT2 + 4) ≤ M * (2 * M + 4) := by
      rw [hr16_addr, hr16_t2]; exact Nat.mul_le_mul hacc_le (by linarith only [h2t])
    linarith only [hk17, hmul, show M * (2 * M + 4) = 2 * (M * M) + 4 * M by ring]
  have hk18_m : 2 * r17 stT1 + 2 ≤ 2 * M + 2 := by linarith only [hr17_t1, hbitVal_lt, h2t]
  have hkB_le : k10 + (k11 + (k12 + (k13 + (2 * r13 stT2 + 2 + (k15 + (k16 + (k17 +
      (2 * r17 stT1 + 2 + 1)))))))) ≤ 22 * (M + 2) ^ 2 := by
    have hM2 : 22 * (M + 2) ^ 2 = 22 * (M * M) + 88 * M + 88 := by ring
    linarith only [hM2, hk10_m, hk11_m, hk12_m, hk13_m, hk14_m, hk15_m, hk16_m, hk17_m, hk18_m]
  refine ⟨_, hkB_le, r19, dh2, hdh2, ?_, ?_, ?_⟩
  · simpa [progB, appendProg_length, Nat.add_assoc] using hrunB
  · dsimp only [r19, r18]
    rw [Function.update_self, Function.update_self, hr17_t3', hr17_t1]
  · intro r hr
    have hne_a : r ≠ stAddr := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne1 : r ≠ stT1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne2 : r ≠ stT2 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne3 : r ≠ stT3 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne4 : r ≠ stT4 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne5 : r ≠ stT5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    dsimp only [r19, r18]
    rw [Function.update_of_ne hne_a, Function.update_of_ne hne3, Function.update_of_ne hne2,
      hp17 r hne3 hne4 hne5, hp16 r hne2 hne3, hp15 r hne3 hne1 hne2 hne4]
    dsimp only [r14]
    rw [Function.update_of_ne hne3, Function.update_of_ne hne1,
      hp13 r hne2 hne4 hne5, hp12 r hne1 hne2, hp11 r hne3 hne4 hne5, hp10 r hne1 hne3]

theorem addrFoldStep_run (t b j : ℕ)
    {dataBits : ℕ → Bool} {M maxCap cap dh m h shOff i a acc : ℕ} {regs : Fin 16 → ℕ}
    (hcap : cap ≤ maxCap) (ht1 : 1 ≤ t) (hb1 : 1 ≤ b) (htb : t ≤ b)
    (hm2 : 2 ≤ m) (hi : i < m) (ha : a * t + t ≤ b)
    (hh_eq : h = Nat.clog 2 M) (h4M : 4 ≤ M)
    (hregs : regs stM = M ∧ regs stH = h ∧ regs stMm = m ∧ regs stShOff = shOff ∧
      regs stI = i ∧ regs stA = a ∧ regs stAddr = acc)
    (hsh : shOff + (j + 1) * h ≤ M) (hkmb : (j + 1) * m * b ≤ M)
    (h2t : 2 ^ t ≤ M) (hacc : acc * 2 ^ t + 2 ^ t ≤ M)
    (hpow_cap : 2 * M ≤ cap)
    (hsj : readBitsSpec dataBits M (shOff + j * h) h < m) :
    ∃ ks ≤ 40 * (M + 2) ^ 2, ∃ regs' dh', dh' ≤ max dh (M + 1) ∧
      RunSteps (addrFoldStep t b j) dataBits M maxCap ks ⟨0, cap, regs, dh⟩
        ⟨(addrFoldStep t b j).length, cap, regs', dh'⟩ ∧
      regs' stAddr = acc * 2 ^ t +
        readBitsSpec dataBits M ((j * m + (i + readBitsSpec dataBits M (shOff + j * h) h) % m) *
          b + a * t) t ∧
      (∀ r : Fin 16, r = stM ∨ r = stH ∨ r = stD ∨ r = stMm ∨ r = stShOff ∨ r = stKmb ∨
        r = stRb ∨ r = stI ∨ r = stA → regs' r = regs r) := by
  rcases hregs with ⟨hrM, hrH, hrMm, hrSh, hrI, hrA, hrAddr⟩
  let _ := hrM
  have hjm_le : (j + 1) * m ≤ M := by
    have := Nat.mul_le_mul_left ((j + 1) * m) hb1; omega
  obtain ⟨kA, hkA, rA, dh1, hdh1, hrunA, hrA_t2, hblk_lt, hpA⟩ :=
    addrFoldStep_partA j hcap hm2 hi hh_eq h4M ⟨hrH, hrMm, hrSh, hrI⟩ hsh hjm_le hpow_cap hsj
  have hjm_blk : j * m + (i + readBitsSpec dataBits M (shOff + j * h) h) % m < (j + 1) * m := by
    have : (j + 1) * m = j * m + m := by ring
    omega
  have hrA_a : rA stA = a := (hpA stA (by tauto)).trans hrA
  have hrA_addr : rA stAddr = acc := (hpA stAddr (by tauto)).trans hrAddr
  obtain ⟨kB, hkB, rB, dh2, hdh2, hrunB, hrB_addr, hpB⟩ :=
    addrFoldStep_partB t b j hcap ht1 hb1 htb h4M ha hjm_blk hkmb h2t hacc hpow_cap
      ⟨hrA_t2, hrA_a, hrA_addr⟩
  refine ⟨kA + kB, by omega, rB, dh2, le_trans hdh2 (max_le hdh1 (le_max_right dh (M + 1))),
    ?_, hrB_addr, fun r hr => (hpB r hr).trans (hpA r (by tauto))⟩
  simpa [addrFoldStep, appendProg_assoc, appendProg_length, Nat.add_assoc] using
    RunSteps.of_seq hrunA hrunB

theorem addrFoldProg_run (k t b : ℕ)
    {dataBits : ℕ → Bool} {M maxCap cap dh m h shOff i a : ℕ} {regs : Fin 16 → ℕ}
    (hcap : cap ≤ maxCap) (ht1 : 1 ≤ t) (hb1 : 1 ≤ b) (htb : t ≤ b)
    (hm2 : 2 ≤ m) (hi : i < m) (ha : a * t + t ≤ b)
    (hh_eq : h = Nat.clog 2 M) (h4M : 4 ≤ M)
    (hregs : regs stM = M ∧ regs stH = h ∧ regs stMm = m ∧ regs stShOff = shOff ∧
      regs stI = i ∧ regs stA = a)
    (hsh : shOff + k * h ≤ M) (hkmb : k * m * b ≤ M)
    (h2kt : 2 ^ (k * t) ≤ M) (hpow_cap : 2 * M ≤ cap)
    (hshv : ∀ j < k, readBitsSpec dataBits M (shOff + j * h) h < m) :
    let stepFn : ℕ → ℕ → ℕ := fun acc j =>
      acc * 2 ^ t + readBitsSpec dataBits M
        ((j * m + (i + readBitsSpec dataBits M (shOff + j * h) h) % m) * b + a * t) t
    let accEnd := (List.finRange k).foldl (fun acc j => stepFn acc j.val) 0
    ∃ ks ≤ k * (40 * (M + 2) ^ 2) + 1, ∃ regs' dh', dh' ≤ max dh (M + 1) ∧
      RunSteps (addrFoldProg t b k) dataBits M maxCap ks ⟨0, cap, regs, dh⟩
        ⟨(addrFoldProg t b k).length, cap, regs', dh'⟩ ∧
      regs' stAddr = accEnd ∧ accEnd < 2 ^ (k * t) ∧
      (∀ r : Fin 16, r = stM ∨ r = stH ∨ r = stD ∨ r = stMm ∨ r = stShOff ∨ r = stKmb ∨
        r = stRb ∨ r = stI ∨ r = stA → regs' r = regs r) := by
  intro stepFn accEnd
  induction k generalizing dh regs with
  | zero =>
    have hs0 : stepRegInstr [RegInstr.clear stAddr 1] dataBits M ⟨0, cap, regs, dh⟩ =
        Sum.inr ⟨1, cap, Function.update regs stAddr 0, dh⟩ := by
      simp [stepRegInstr]
    refine ⟨1, by omega, Function.update regs stAddr 0, dh, le_max_left _ _,
      RunSteps.single hs0 hcap, by simp [accEnd], by simp [accEnd], ?_⟩
    intro r hr
    have hne : r ≠ stAddr := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact Function.update_of_ne hne _ regs
  | succ j ih =>
    have hj_sh : shOff + j * h ≤ M := by
      have := Nat.mul_le_mul_right h (Nat.le_add_right j 1); omega
    have hj_kmb : j * m * b ≤ M := by
      have h1 : j * m ≤ (j + 1) * m := Nat.mul_le_mul_right m (Nat.le_add_right j 1)
      have h2 := Nat.mul_le_mul_right b h1
      omega
    have hj_kt : 2 ^ (j * t) ≤ M := by
      have h1 : j * t ≤ (j + 1) * t := Nat.mul_le_mul_right t (Nat.le_add_right j 1)
      exact le_trans (Nat.pow_le_pow_right (by omega) h1) h2kt
    have hj_shv : ∀ j' < j, readBitsSpec dataBits M (shOff + j' * h) h < m :=
      fun j' hj' => hshv j' (by omega)
    obtain ⟨k1, hk1, r1, dh1, hdh1, hrun1, hr1_addr, hr1_lt, hp1⟩ :=
      ih (dh := dh) (regs := regs) hregs hj_sh hj_kmb hj_kt hj_shv
    have hr1_M : r1 stM = M := (hp1 stM (by tauto)).trans hregs.1
    have hr1_H : r1 stH = h := (hp1 stH (by tauto)).trans hregs.2.1
    have hr1_Mm : r1 stMm = m := (hp1 stMm (by tauto)).trans hregs.2.2.1
    have hr1_Sh : r1 stShOff = shOff := (hp1 stShOff (by tauto)).trans hregs.2.2.2.1
    have hr1_I : r1 stI = i := (hp1 stI (by tauto)).trans hregs.2.2.2.2.1
    have hr1_A : r1 stA = a := (hp1 stA (by tauto)).trans hregs.2.2.2.2.2
    have h2t_le : 2 ^ t ≤ M := by
      have : t ≤ (j + 1) * t := Nat.le_mul_of_pos_left t (by omega)
      exact le_trans (Nat.pow_le_pow_right (by omega) this) h2kt
    have hacc_le : r1 stAddr * 2 ^ t + 2 ^ t ≤ M := by
      have h1 : r1 stAddr + 1 ≤ 2 ^ (j * t) := by rw [hr1_addr]; exact hr1_lt
      have h2 := Nat.mul_le_mul_right (2 ^ t) h1
      have h3 : (r1 stAddr + 1) * 2 ^ t = r1 stAddr * 2 ^ t + 2 ^ t := by ring
      have h4 : 2 ^ (j * t) * 2 ^ t = 2 ^ ((j + 1) * t) := by
        rw [← pow_add, show j * t + t = (j + 1) * t by ring]
      omega
    obtain ⟨k2, hk2, r2, dh2, hdh2, hrun2, hr2_addr, hp2⟩ :=
      addrFoldStep_run t b j hcap ht1 hb1 htb hm2 hi ha hh_eq h4M
        ⟨hr1_M, hr1_H, hr1_Mm, hr1_Sh, hr1_I, hr1_A, rfl⟩
        hsh hkmb h2t_le hacc_le hpow_cap (hshv j (by omega))
    have hrun_full := RunSteps.of_seq hrun1 hrun2
    have hfold : accEnd = stepFn ((List.finRange j).foldl (fun acc x => stepFn acc x.val) 0) j :=
      List.foldl_finRange_succ j stepFn 0
    refine ⟨k1 + k2, ?_, r2, dh2, le_trans hdh2 (max_le hdh1 (le_max_right dh (M + 1))), ?_, ?_,
      ?_, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · simpa [addrFoldProg, appendProg_length, Nat.add_assoc] using hrun_full
    · rw [hfold, hr2_addr, hr1_addr]
    · rw [hfold]
      have hbv := readBitsSpec_lt_pow dataBits M
        ((j * m + (i + readBitsSpec dataBits M (shOff + j * h) h) % m) * b + a * t) t
      have hacc2 := Nat.mul_le_mul_right (2 ^ t) hr1_lt
      have h3 : ((List.finRange j).foldl (fun acc x => stepFn acc x.val) 0 + 1) * 2 ^ t =
          (List.finRange j).foldl (fun acc x => stepFn acc x.val) 0 * 2 ^ t + 2 ^ t := by ring
      have h4 : 2 ^ (j * t) * 2 ^ t = 2 ^ ((j + 1) * t) := by
        rw [← pow_add, show j * t + t = (j + 1) * t by ring]
      dsimp only [stepFn]
      linarith only [hbv, hacc2, h3, h4]
    · intro r hr; exact (hp2 r hr).trans (hp1 r hr)

theorem shiftTableCellCheck_run (k t b : ℕ)
    {dataBits : ℕ → Bool} {M maxCap cap dh m h D shOff i a : ℕ} {regs : Fin 16 → ℕ}
    (hcap : cap ≤ maxCap) (hk_pos : 1 ≤ k) (ht1 : 1 ≤ t) (hb1 : 1 ≤ b) (htb : t ≤ b)
    (hm2 : 2 ≤ m) (hi : i < m) (ha : a * t + t ≤ b)
    (hh_eq : h = Nat.clog 2 M) (hD_eq : D = 2 ^ (k * t)) (h4M : 4 ≤ M)
    (hregs : regs stM = M ∧ regs stH = h ∧ regs stD = D ∧ regs stMm = m ∧
      regs stShOff = shOff ∧ regs stKmb = k * m * b ∧ regs stI = i ∧ regs stA = a)
    (hsh_off : k * m * b + m * D ≤ shOff) (hsh : shOff + k * h ≤ M)
    (hpow_cap : 2 * M ≤ cap)
    (hshv : ∀ j < k, readBitsSpec dataBits M (shOff + j * h) h < m) :
    let addr := (List.finRange k).foldl (fun acc j =>
      acc * 2 ^ t + readBitsSpec dataBits M
        ((j.val * m + (i + readBitsSpec dataBits M (shOff + j.val * h) h) % m) * b + a * t) t) 0
    let bitOk := if _hbit : k * m * b + i * D + addr < M then dataBits (k * m * b + i * D + addr)
      else false
    if bitOk then
      ∃ ks ≤ (k * 40 + 16) * (M + 2) ^ 2, ∃ regs' dh', dh' ≤ max dh (M + 1) ∧
        RunSteps (shiftTableCellCheck k t b) dataBits M maxCap ks ⟨0, cap, regs, dh⟩
          ⟨(shiftTableCellCheck k t b).length, cap, regs', dh'⟩ ∧
        regs' stA = a + 1 ∧
        (∀ r : Fin 16, r = stM ∨ r = stH ∨ r = stD ∨ r = stMm ∨ r = stShOff ∨ r = stKmb ∨
          r = stRb ∨ r = stI → regs' r = regs r)
    else
      ∃ ks ≤ (k * 40 + 16) * (M + 2) ^ 2,
        HaltsClean (shiftTableCellCheck k t b) dataBits M maxCap ks ⟨0, cap, regs, dh⟩ false := by
  intro addr bitOk
  rcases hregs with ⟨hrM, hrH, hrD, hrMm, hrSh, hrKmb, hrI, hrA⟩
  have hkmb_M : k * m * b ≤ M := by omega
  have h2kt_M : 2 ^ (k * t) ≤ M := by
    have : 2 * D ≤ m * D := Nat.mul_le_mul_right D hm2
    omega
  obtain ⟨k1, hk1, r1, dh1, hdh1, hrun1, hr1_addr, haddr_lt, hp1⟩ :=
    addrFoldProg_run k t b (dh := dh) (regs := regs) hcap ht1 hb1 htb hm2 hi ha hh_eq h4M
      ⟨hrM, hrH, hrMm, hrSh, hrI, hrA⟩ hsh hkmb_M h2kt_M hpow_cap hshv
  have haddr_lt' : addr < D := by rw [hD_eq]; simpa [addr] using haddr_lt
  have hr1_I : r1 stI = i := (hp1 stI (by tauto)).trans hrI
  have hr1_D : r1 stD = D := (hp1 stD (by tauto)).trans hrD
  have hr1_Kmb : r1 stKmb = k * m * b := (hp1 stKmb (by tauto)).trans hrKmb
  have hiD_bound : i * D + addr < m * D := by
    have h1 : (i + 1) * D ≤ m * D := Nat.mul_le_mul_right D hi
    have h2 : (i + 1) * D = i * D + D := by ring
    linarith only [h1, h2, haddr_lt']
  have hiD_le : i * D < M := by
    have hz : 0 ≤ addr := Nat.zero_le _
    linarith only [hiD_bound, hz, hsh_off, hsh, Nat.zero_le (k * m * b), Nat.zero_le (k * h)]
  have hD_le : D ≤ M := by rw [hD_eq]; exact h2kt_M
  have hi_le : i ≤ M := by
    have hD1 : 1 ≤ D := by rw [hD_eq]; exact Nat.one_le_two_pow
    have hmD : m ≤ m * D := Nat.le_mul_of_pos_right m hD1
    linarith only [hi, hmD, hsh_off, hsh, Nat.zero_le (k * m * b), Nat.zero_le (k * h)]
  have hb_le : b ≤ M := by
    have hkm : 1 ≤ k * m := Nat.mul_pos hk_pos (by linarith only [hm2])
    have := Nat.mul_le_mul_right b hkm
    linarith only [this, hkmb_M]
  have hr1_mul_lt : r1 stI * r1 stD < cap := by
    rw [hr1_I, hr1_D]; linarith only [hiD_le, hpow_cap, h4M]
  obtain ⟨k2, hk2, r2, hrun2, hr2_t1, hp2⟩ :=
    mulRegProg_run stT1 stI stD stT2 stT3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (dataBits := dataBits) (M := M) (dh := dh1) hcap
      hr1_mul_lt
  have hr2_t1' : r2 stT1 = i * D := by rw [hr2_t1, hr1_I, hr1_D]
  have hr2_kmb : r2 stKmb = k * m * b :=
    (hp2 stKmb (by decide) (by decide) (by decide)).trans hr1_Kmb
  have h2_lt : r2 stT1 + r2 stKmb < cap := by
    have hz : 0 ≤ addr := Nat.zero_le _
    rw [hr2_t1', hr2_kmb]
    linarith only [hiD_bound, hz, hsh_off, hsh, hpow_cap, h4M, Nat.zero_le (k * h)]
  have hrun3 := addRegProg_run stT1 stKmb stT2 (by decide) (dataBits := dataBits) (M := M)
    (maxCap := maxCap) (regs := r2) (dh := dh1) hcap h2_lt
  let r3 := Function.update (Function.update r2 stT2 0) stT1 (r2 stT1 + r2 stKmb)
  have hr3_t1 : r3 stT1 = i * D + k * m * b := by
    dsimp only [r3]; rw [Function.update_self, hr2_t1', hr2_kmb]
  have hr3_addr : r3 stAddr = addr := by
    dsimp only [r3]
    rw [Function.update_of_ne (by decide : stAddr ≠ stT1),
      Function.update_of_ne (by decide : stAddr ≠ stT2),
      hp2 stAddr (by decide) (by decide) (by decide), hr1_addr]
  have htbl_lt_M : k * m * b + i * D + addr < M := by
    have hk0 : 0 ≤ k * h := Nat.zero_le _
    linarith only [hiD_bound, hsh_off, hsh, hk0]
  have h3_lt : r3 stT1 + r3 stAddr < cap := by
    rw [hr3_t1, hr3_addr]; linarith only [htbl_lt_M, hpow_cap]
  have hrun4 := addRegProg_run stT1 stAddr stT2 (by decide) (dataBits := dataBits) (M := M)
    (maxCap := maxCap) (regs := r3) (dh := dh1) hcap h3_lt
  let r4 := Function.update (Function.update r3 stT2 0) stT1 (r3 stT1 + r3 stAddr)
  have hr4_t1 : r4 stT1 = k * m * b + i * D + addr := by
    dsimp only [r4]; rw [Function.update_self, hr3_t1, hr3_addr]; omega
  obtain ⟨k5, hk5, dh2, hdh2, hrun5⟩ :=
    readBitProg_run stT1 stT2 stT3 (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (cap := cap) (regs := r4) (dh := dh1)
      hcap (by linarith only [hpow_cap, h4M])
  let r5 := Function.update (Function.update r4 stT3 0) stT2
    (if r4 stT1 < M ∧ dataBits (r4 stT1) = true then 1 else 0)
  have hcap0 : cap ≠ 0 := by linarith only [hpow_cap, h4M]
  have hs6a : stepRegInstr [RegInstr.clear stT1 1] dataBits M ⟨0, cap, r5, dh2⟩ =
      Sum.inr ⟨1, cap, Function.update r5 stT1 0, dh2⟩ := by
    simp [stepRegInstr]
  have hs6b : stepRegInstr [RegInstr.inc stT1 1] dataBits M
      ⟨0, cap, Function.update r5 stT1 0, dh2⟩ =
      Sum.inr ⟨1, cap, Function.update (Function.update r5 stT1 0) stT1 1, dh2⟩ := by
    simp [stepRegInstr, hcap0]
  have hrun6 : RunSteps [RegInstr.clear stT1 1, RegInstr.inc stT1 2] dataBits M maxCap (1 + 1)
      ⟨0, cap, r5, dh2⟩ ⟨2, cap, Function.update (Function.update r5 stT1 0) stT1 1, dh2⟩ := by
    simpa [appendProg, shiftInstr] using
      RunSteps.of_seq (RunSteps.single hs6a hcap) (RunSteps.single hs6b hcap)
  let r6 := Function.update (Function.update r5 stT1 0) stT1 1
  have hr6_t1 : r6 stT1 = 1 := by simp [r6]
  have hr6_t2 : r6 stT2 = if dataBits (k * m * b + i * D + addr) then 1 else 0 := by
    dsimp only [r6]
    rw [Function.update_of_ne (by decide : stT2 ≠ stT1),
      Function.update_of_ne (by decide : stT2 ≠ stT1)]
    dsimp only [r5]
    rw [Function.update_self, hr4_t1]
    simp [htbl_lt_M]
  have hbit_eq : bitOk = dataBits (k * m * b + i * D + addr) := by
    dsimp only [bitOk]; rw [dif_pos htbl_lt_M]
  have hk2_m : k2 ≤ 2 * (M * M) + 4 * M + 3 := by
    have hmul : r1 stI * (2 * r1 stD + 4) ≤ M * (2 * M + 4) := by
      rw [hr1_I, hr1_D]; exact Nat.mul_le_mul hi_le (by linarith only [hD_le])
    linarith only [hk2, hmul, show M * (2 * M + 4) = 2 * (M * M) + 4 * M by ring]
  have hk3_m : 2 * r2 stKmb + 2 ≤ 2 * M + 2 := by linarith only [hr2_kmb, hkmb_M]
  have hk4_m : 2 * r3 stAddr + 2 ≤ 2 * M + 2 := by linarith only [hr3_addr, haddr_lt', hD_le]
  have hk5_m : k5 ≤ 2 * M + 6 := by rw [hr4_t1] at hk5; linarith only [hk5, htbl_lt_M]
  have hM2 : (k * 40 + 16) * (M + 2) ^ 2 =
      k * (40 * (M + 2) ^ 2) + 16 * (M * M) + 64 * M + 64 := by ring
  have hp_r6 : ∀ r : Fin 16, r = stM ∨ r = stH ∨ r = stD ∨ r = stMm ∨ r = stShOff ∨ r = stKmb ∨
      r = stRb ∨ r = stI ∨ r = stA → r6 r = regs r := by
    intro r hr
    have hne1 : r ≠ stT1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne2 : r ≠ stT2 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne3 : r ≠ stT3 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    dsimp only [r6]
    rw [Function.update_of_ne hne1, Function.update_of_ne hne1]
    dsimp only [r5]
    rw [Function.update_of_ne hne2, Function.update_of_ne hne3]
    dsimp only [r4]
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
    dsimp only [r3]
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
      hp2 r hne1 hne2 hne3]
    exact hp1 r hr
  rw [hbit_eq]
  by_cases hbt : dataBits (k * m * b + i * D + addr) = true
  · rw [if_pos hbt]
    have hnot_lt : r6 stT1 ≤ r6 stT2 := by rw [hr6_t2, hr6_t1, hbt]; simp
    have hrun7 := rejectIfLtProg_pass stT2 stT1 stT3 hnot_lt (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (regs := r6) (dh := dh2) hcap
    have hr6_a_lt : r6 stA < cap := by
      rw [hp_r6 stA (by tauto), hrA]
      have : a ≤ a * t + t := by have := Nat.le_mul_of_pos_right a ht1; omega
      linarith only [this, ha, hb_le, hpow_cap, h4M]
    have hs8 : stepRegInstr [RegInstr.inc stA 1] dataBits M ⟨0, cap, r6, dh2⟩ =
        Sum.inr ⟨1, cap, Function.update r6 stA (r6 stA + 1), dh2⟩ := by
      simp [stepRegInstr, hr6_a_lt]
    let r8 := Function.update r6 stA (r6 stA + 1)
    have hrun_full := RunSteps.of_seq hrun1 (RunSteps.of_seq hrun2 (RunSteps.of_seq hrun3
      (RunSteps.of_seq hrun4 (RunSteps.of_seq hrun5 (RunSteps.of_seq hrun6
        (RunSteps.of_seq hrun7 (RunSteps.single hs8 hcap)))))))
    refine ⟨k1 + (k2 + (2 * r2 stKmb + 2 + (2 * r3 stAddr + 2 + (k5 + (1 + 1 + (1 + 1)))))),
      ?_, r8, dh2, le_trans hdh2 (le_max_right dh (M + 1)), ?_, ?_, ?_⟩
    · linarith only [hM2, hk1, hk2_m, hk3_m, hk4_m, hk5_m]
    · exact hrun_full
    · have hr8_a : r8 stA = r6 stA + 1 := Function.update_self _ _ _
      have hr6_a : r6 stA = regs stA :=
        hp_r6 stA (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      rw [hr8_a, hr6_a, hrA]
    · intro r hr
      have hne_a : r ≠ stA := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hr8_r : r8 r = r6 r := Function.update_of_ne hne_a _ r6
      rw [hr8_r]
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hp_r6 _ (by simp)
  · have hbf : dataBits (k * m * b + i * D + addr) = false := Bool.eq_false_iff.mpr hbt
    rw [if_neg hbt]
    have hlt : r6 stT2 < r6 stT1 := by rw [hr6_t2, hr6_t1, hbf]; simp
    have hrun7 := rejectIfLtProg_fail stT2 stT1 stT3 hlt (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (regs := r6) (dh := dh2) hcap
    have hhalt_full := HaltsClean.seq_right hrun1 (HaltsClean.seq_right hrun2
      (HaltsClean.seq_right hrun3 (HaltsClean.seq_right hrun4 (HaltsClean.seq_right hrun5
        (HaltsClean.seq_right hrun6 (HaltsClean.seq_left (b := [RegInstr.inc stA 1]) hrun7))))))
    refine ⟨k1 + (k2 + (2 * r2 stKmb + 2 + (2 * r3 stAddr + 2 + (k5 + (1 + 1 + 1))))), ?_, ?_⟩
    · linarith only [hM2, hk1, hk2_m, hk3_m, hk4_m, hk5_m]
    · exact hhalt_full

theorem shiftTableBoot_run (k t b M : ℕ) (hb1 : 1 ≤ b) (dataBits : ℕ → Bool) :
    let D := 2 ^ (k * t)
    let L := Nat.clog 2 (2 * (k * b + D) + 16)
    let maxCap := 4 * 2 ^ L + 4 * M
    let P_boot := allocPow2Prog L stT1 stT2 +++ scanLenAlloc4Prog stM +++
      loadConstProg stT1 stT2 4 +++ rejectIfLtProg stM stT1 stT3
    if 4 ≤ M then
      ∃ ks ≤ 2 * (2 ^ L + M + 2) ^ 2, ∃ regs',
        RunSteps P_boot dataBits M maxCap ks ⟨0, 0, fun _ => 0, 0⟩
          ⟨P_boot.length, maxCap, regs', M + 1⟩ ∧
        regs' stM = M
    else
      ∃ ks ≤ 2 * (2 ^ L + M + 2) ^ 2,
        HaltsClean P_boot dataBits M maxCap ks ⟨0, 0, fun _ => 0, 0⟩ false := by
  intro D L maxCap P_boot
  have _ := hb1
  have h2L_ge : 2 * (k * b + D) + 16 ≤ 2 ^ L := Nat.le_pow_clog (by decide) _
  have hcap1_le : 4 * 2 ^ L ≤ maxCap := Nat.le_add_right _ _
  obtain ⟨k1, hk1_s, r1, hrun1, hr1_cnt, hp1⟩ :=
    allocPow2Prog_run stT1 stT2 (by decide) L (dataBits := dataBits) (M := M) (maxCap := maxCap)
      (regs := fun _ => 0) (dh := 0) hcap1_le
  let _ := hr1_cnt; let _ := hp1
  have hcap1_pos : 1 ≤ 4 * 2 ^ L := by
    have : 1 ≤ 2 ^ L := Nat.one_le_two_pow; linarith only [this]
  have hrun2 := scanLenAlloc4Prog_run stM (dataBits := dataBits) (M := M) (maxCap := maxCap)
    (cap₀ := 4 * 2 ^ L) (regs := r1) (dh := 0) hcap1_pos le_rfl
  let r2 := Function.update r1 stM M
  have hr2_m : r2 stM = M := Function.update_self _ _ _
  have hcap_lt4 : 4 < maxCap := by
    dsimp only [maxCap]
    linarith only [h2L_ge, Nat.zero_le (k * b), Nat.zero_le D, Nat.zero_le (4 * M)]
  obtain ⟨k3, hk3_s, r3, hrun3, hr3_t1, hp3⟩ :=
    loadConstProg_run stT1 stT2 (by decide) 4 (dataBits := dataBits) (M := M) (maxCap := maxCap)
      (cap := maxCap) (regs := r2) (dh := M + 1) le_rfl hcap_lt4
  have hr3_m : r3 stM = M := (hp3 stM (by decide) (by decide)).trans hr2_m
  have h16_L : 16 ≤ 2 ^ L := by linarith only [h2L_ge, Nat.zero_le (k * b), Nat.zero_le D]
  have hmul_L : 16 * 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right (2 ^ L) h16_L
  have h1M : M ≤ M * M := Nat.le_mul_self _
  have hsq : 2 * (2 ^ L + M + 2) ^ 2 =
      2 * (2 ^ L * 2 ^ L) + 4 * (2 ^ L * M) + 2 * (M * M) + 8 * 2 ^ L + 8 * M + 8 := by ring
  by_cases hM4 : M < 4
  · have hlt4 : r3 stM < r3 stT1 := by rw [hr3_m, hr3_t1]; exact hM4
    have hrun4 := rejectIfLtProg_fail stM stT1 stT3 hlt4 (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (cap := maxCap) (regs := r3) (dh := M + 1) le_rfl
    rw [if_neg (by omega)]
    refine ⟨k1 + (6 * M + 3 + (k3 + 1)), ?_, ?_⟩
    · linarith only [hk1_s, hk3_s, h16_L, hmul_L, h1M, hsq,
        Nat.zero_le (2 ^ L * M), Nat.zero_le (M * M)]
    · exact HaltsClean.seq_right hrun1
        (HaltsClean.seq_right hrun2 (HaltsClean.seq_right hrun3 hrun4))
  · have h4M : 4 ≤ M := by omega
    have hge4 : r3 stT1 ≤ r3 stM := by rw [hr3_m, hr3_t1]; exact h4M
    have hrun4 := rejectIfLtProg_pass stM stT1 stT3 hge4 (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (cap := maxCap) (regs := r3) (dh := M + 1) le_rfl
    rw [if_pos h4M]
    refine ⟨k1 + (6 * M + 3 + (k3 + 1)), ?_, r3, ?_, hr3_m⟩
    · linarith only [hk1_s, hk3_s, h16_L, hmul_L, h1M, hsq,
        Nat.zero_le (2 ^ L * M), Nat.zero_le (M * M)]
    · exact RunSteps.of_seq hrun1 (RunSteps.of_seq hrun2 (RunSteps.of_seq hrun3 hrun4))

theorem shiftTableKh_run (k t b M : ℕ) (hk1 : 1 ≤ k) (ht1 : 1 ≤ t) (hb1 : 1 ≤ b) (_h4M : 4 ≤ M)
    {dataBits : ℕ → Bool} {regs : Fin 16 → ℕ} (hrm : regs stM = M) :
    let D := 2 ^ (k * t)
    let L := Nat.clog 2 (2 * (k * b + D) + 16)
    let maxCap := 4 * 2 ^ L + 4 * M
    let h := Nat.clog 2 M
    let P_kh := clog2RegProg stM stH stT1 stT2 +++ loadConstProg stD stT1 D +++
      loadConstProg stT1 stT2 k +++ mulRegProg stT3 stT1 stH stT4 stT5 +++
      rejectIfLtProg stM stT3 stT1
    if k * h ≤ M then
      ∃ ks ≤ 6 * (2 ^ L + M + 2) ^ 2, ∃ regs',
        RunSteps P_kh dataBits M maxCap ks ⟨0, maxCap, regs, M + 1⟩
          ⟨P_kh.length, maxCap, regs', M + 1⟩ ∧
        regs' stM = M ∧ regs' stH = h ∧ regs' stD = D ∧ regs' stT3 = k * h
    else
      ∃ ks ≤ 6 * (2 ^ L + M + 2) ^ 2,
        HaltsClean P_kh dataBits M maxCap ks ⟨0, maxCap, regs, M + 1⟩ false := by
  intro D L maxCap h P_kh
  have h2L_ge : 2 * (k * b + D) + 16 ≤ 2 ^ L := Nat.le_pow_clog (by decide) _
  have hk_le_kb : k ≤ k * b := Nat.le_mul_of_pos_right k hb1
  have h2k_le_D : 2 ^ k ≤ D := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right k ht1)
  have hcap_ge2 : 2 ≤ maxCap := by
    dsimp only [maxCap]
    linarith only [h2L_ge, Nat.zero_le (k * b), Nat.zero_le D, Nat.zero_le (4 * M)]
  have h2M_lt : 2 * regs stM < maxCap := by
    rw [hrm]; dsimp only [maxCap]; linarith only [h2L_ge, Nat.zero_le (k * b), Nat.zero_le D]
  obtain ⟨k5, hk5_s, r5, hrun5, hr5_h, hr5_pow, hp5⟩ :=
    clog2RegProg_run stM stH stT1 stT2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (dataBits := dataBits) (M := M) (maxCap := maxCap) (cap := maxCap)
      (regs := regs) (dh := M + 1) le_rfl hcap_ge2 h2M_lt
  let _ := hr5_pow
  have hr5_m : r5 stM = M := (hp5 stM (by decide) (by decide) (by decide)).trans hrm
  have hr5_h' : r5 stH = h := by rw [hr5_h, hrm]
  have hD_lt : D < maxCap := by
    dsimp only [maxCap]; linarith only [h2L_ge, Nat.zero_le (k * b), Nat.zero_le (4 * M)]
  obtain ⟨k6, hk6_s, r6, hrun6, hr6_d, hp6⟩ :=
    loadConstProg_run stD stT1 (by decide) D (dataBits := dataBits) (M := M) (maxCap := maxCap)
      (cap := maxCap) (regs := r5) (dh := M + 1) le_rfl hD_lt
  have hr6_m : r6 stM = M := (hp6 stM (by decide) (by decide)).trans hr5_m
  have hr6_h : r6 stH = h := (hp6 stH (by decide) (by decide)).trans hr5_h'
  have hk_lt : k < maxCap := by
    dsimp only [maxCap]
    linarith only [hk_le_kb, h2L_ge, Nat.zero_le D, Nat.zero_le (4 * M)]
  obtain ⟨k7, hk7_s, r7, hrun7, hr7_t1, hp7⟩ :=
    loadConstProg_run stT1 stT2 (by decide) k (dataBits := dataBits) (M := M) (maxCap := maxCap)
      (cap := maxCap) (regs := r6) (dh := M + 1) le_rfl hk_lt
  have hr7_m : r7 stM = M := (hp7 stM (by decide) (by decide)).trans hr6_m
  have hr7_h : r7 stH = h := (hp7 stH (by decide) (by decide)).trans hr6_h
  have hr7_d : r7 stD = D := (hp7 stD (by decide) (by decide)).trans hr6_d
  have hkh_bound : k * h ≤ M + 4 * D := by
    have hkcl := k_clog_le k M hk1
    linarith only [hkcl, h2k_le_D]
  have hkh_lt : r7 stT1 * r7 stH < maxCap := by
    rw [hr7_t1, hr7_h]; dsimp only [maxCap]
    linarith only [hkh_bound, h2L_ge, Nat.zero_le (k * b)]
  obtain ⟨k8, hk8_s, r8, hrun8, hr8_t3, hp8⟩ :=
    mulRegProg_run stT3 stT1 stH stT4 stT5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (dataBits := dataBits) (M := M) (maxCap := maxCap)
      (cap := maxCap) (regs := r7) (dh := M + 1) le_rfl hkh_lt
  have hr8_m : r8 stM = M := (hp8 stM (by decide) (by decide) (by decide)).trans hr7_m
  have hr8_h : r8 stH = h := (hp8 stH (by decide) (by decide) (by decide)).trans hr7_h
  have hr8_d : r8 stD = D := (hp8 stD (by decide) (by decide) (by decide)).trans hr7_d
  have hr8_t3' : r8 stT3 = k * h := by rw [hr8_t3, hr7_t1, hr7_h]
  have hkh_M : h ≤ M := clog_le_self_nat M
  have hk_L : k ≤ 2 ^ L := by linarith only [hk_le_kb, h2L_ge, Nat.one_le_two_pow (n := k * t)]
  have hD_L : D ≤ 2 ^ L := by linarith only [h2L_ge, Nat.zero_le (k * b)]
  have hk5_m : k5 ≤ 3 * (M * M) + 8 * M + 4 := by
    rw [hrm] at hk5_s
    have : h * (3 * M + 8) ≤ M * (3 * M + 8) := Nat.mul_le_mul_right _ hkh_M
    linarith only [hk5_s, this, show M * (3 * M + 8) = 3 * (M * M) + 8 * M by ring]
  have hk8_m : k8 ≤ 2 * (2 ^ L * M) + 4 * 2 ^ L + 3 := by
    have : r7 stT1 * (2 * r7 stH + 4) ≤ 2 ^ L * (2 * M + 4) := by
      rw [hr7_t1, hr7_h]; exact Nat.mul_le_mul hk_L (by linarith only [hkh_M])
    linarith only [hk8_s, this, show 2 ^ L * (2 * M + 4) = 2 * (2 ^ L * M) + 4 * 2 ^ L by ring]
  have hsum_le : k5 + (k6 + (k7 + (k8 + 1))) ≤ 6 * (2 ^ L + M + 2) ^ 2 := by
    have hsq : 6 * (2 ^ L + M + 2) ^ 2 =
        6 * (2 ^ L * 2 ^ L) + 12 * (2 ^ L * M) + 6 * (M * M) + 24 * 2 ^ L + 24 * M + 24 := by
      ring
    have h1L : 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.le_mul_self _
    linarith only [hsq, h1L, hk5_m, hk6_s, hk7_s, hk8_m, hD_L, hk_L,
      Nat.zero_le (2 ^ L * M), Nat.zero_le (M * M)]
  by_cases hMkh : M < k * h
  · have hlt : r8 stM < r8 stT3 := by rw [hr8_m, hr8_t3']; exact hMkh
    have hrun9 := rejectIfLtProg_fail stM stT3 stT1 hlt (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (cap := maxCap) (regs := r8) (dh := M + 1) le_rfl
    rw [if_neg (by omega)]
    refine ⟨_, hsum_le, ?_⟩
    exact HaltsClean.seq_right hrun5 (HaltsClean.seq_right hrun6 (HaltsClean.seq_right hrun7
      (HaltsClean.seq_right hrun8 hrun9)))
  · have hkhM : k * h ≤ M := by omega
    have hge : r8 stT3 ≤ r8 stM := by rw [hr8_m, hr8_t3']; exact hkhM
    have hrun9 := rejectIfLtProg_pass stM stT3 stT1 hge (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (cap := maxCap) (regs := r8) (dh := M + 1) le_rfl
    rw [if_pos hkhM]
    refine ⟨_, hsum_le, r8, ?_, hr8_m, hr8_h, hr8_d, hr8_t3'⟩
    exact RunSteps.of_seq hrun5 (RunSteps.of_seq hrun6 (RunSteps.of_seq hrun7
      (RunSteps.of_seq hrun8 hrun9)))

theorem shiftTableMm_run (k t b M : ℕ) (h4M : 4 ≤ M)
    {dataBits : ℕ → Bool} {regs : Fin 16 → ℕ}
    (hrm : regs stM = M) (hrh : regs stH = Nat.clog 2 M)
    (hrd : regs stD = 2 ^ (k * t)) (hrt3 : regs stT3 = k * Nat.clog 2 M)
    (hkhM : k * Nat.clog 2 M ≤ M) :
    let D := 2 ^ (k * t)
    let L := Nat.clog 2 (2 * (k * b + D) + 16)
    let maxCap := 4 * 2 ^ L + 4 * M
    let m := (M - k * Nat.clog 2 M) / (k * b + D)
    let P_mm := [RegInstr.copy stM stT1 1] +++ subRegProg stT1 stT3 stT2 +++
      loadConstProg stT2 stT3 (k * b + D) +++ divModRegProg stT1 stT2 stMm stT3 stT4 +++
      loadConstProg stT1 stT2 2 +++ rejectIfLtProg stMm stT1 stT3
    if 2 ≤ m then
      ∃ ks ≤ 6 * (2 ^ L + M + 2) ^ 2, ∃ regs',
        RunSteps P_mm dataBits M maxCap ks ⟨0, maxCap, regs, M + 1⟩
          ⟨P_mm.length, maxCap, regs', M + 1⟩ ∧
        regs' stM = M ∧ regs' stH = Nat.clog 2 M ∧ regs' stD = D ∧ regs' stMm = m
    else
      ∃ ks ≤ 6 * (2 ^ L + M + 2) ^ 2,
        HaltsClean P_mm dataBits M maxCap ks ⟨0, maxCap, regs, M + 1⟩ false := by
  intro D L maxCap m P_mm
  have _ := h4M
  have h2L_ge : 2 * (k * b + D) + 16 ≤ 2 ^ L := Nat.le_pow_clog (by decide) _
  have hcap0 : maxCap ≠ 0 := by
    dsimp only [maxCap]
    linarith only [h2L_ge, Nat.zero_le (k * b), Nat.zero_le D, Nat.zero_le (4 * M)]
  have hs10 : stepRegInstr [RegInstr.copy stM stT1 1] dataBits M ⟨0, maxCap, regs, M + 1⟩ =
      Sum.inr ⟨1, maxCap, Function.update regs stT1 (regs stM), M + 1⟩ := by
    simp [stepRegInstr]
  let r10 := Function.update regs stT1 (regs stM)
  have hrun11 := subRegProg_run stT1 stT3 stT2 (by decide) (dataBits := dataBits) (M := M)
    (maxCap := maxCap) (cap := maxCap) (regs := r10) (dh := M + 1) le_rfl
  let r11 := Function.update (Function.update r10 stT2 0) stT1 (r10 stT1 - r10 stT3)
  have hkbD_lt : k * b + D < maxCap := by
    dsimp only [maxCap]
    linarith only [h2L_ge, Nat.zero_le (k * b), Nat.zero_le D, Nat.zero_le (4 * M)]
  obtain ⟨k12, hk12_s, r12, hrun12, hr12_t2, hp12⟩ :=
    loadConstProg_run stT2 stT3 (by decide) (k * b + D) (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (cap := maxCap) (regs := r11) (dh := M + 1) le_rfl hkbD_lt
  have hr11_t1 : r11 stT1 = M - k * Nat.clog 2 M := by
    dsimp only [r11, r10]
    rw [Function.update_self, Function.update_self,
      Function.update_of_ne (by decide : stT3 ≠ stT1), hrm, hrt3]
  have hr12_t1 : r12 stT1 = M - k * Nat.clog 2 M :=
    (hp12 stT1 (by decide) (by decide)).trans hr11_t1
  have h12_lt : r12 stT1 < maxCap := by
    rw [hr12_t1]; dsimp only [maxCap]
    linarith only [h2L_ge, Nat.zero_le (k * b), Nat.zero_le D,
      Nat.sub_le M (k * Nat.clog 2 M), h4M]
  obtain ⟨k13, hk13_s, r13, hrun13, hr13_mm, hr13_rem, hp13⟩ :=
    divModRegProg_run stT1 stT2 stMm stT3 stT4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (dataBits := dataBits) (M := M) (maxCap := maxCap)
      (cap := maxCap) (regs := r12) (dh := M + 1) le_rfl
      (by rw [hr12_t2]; have : 1 ≤ D := Nat.one_le_two_pow
          linarith only [this, Nat.zero_le (k * b)]) h12_lt
  let _ := hr13_rem
  let _ := hcap0
  have hr13_mm' : r13 stMm = m := by rw [hr13_mm, hr12_t1, hr12_t2]
  have hr13_m : r13 stM = M := by
    rw [hp13 stM (by decide) (by decide) (by decide), hp12 stM (by decide) (by decide)]
    dsimp only [r11, r10]
    rw [Function.update_of_ne (by decide : stM ≠ stT1),
      Function.update_of_ne (by decide : stM ≠ stT2),
      Function.update_of_ne (by decide : stM ≠ stT1), hrm]
  have hr13_h : r13 stH = Nat.clog 2 M := by
    rw [hp13 stH (by decide) (by decide) (by decide), hp12 stH (by decide) (by decide)]
    dsimp only [r11, r10]
    rw [Function.update_of_ne (by decide : stH ≠ stT1),
      Function.update_of_ne (by decide : stH ≠ stT2),
      Function.update_of_ne (by decide : stH ≠ stT1), hrh]
  have hr13_d : r13 stD = D := by
    rw [hp13 stD (by decide) (by decide) (by decide), hp12 stD (by decide) (by decide)]
    dsimp only [r11, r10]
    rw [Function.update_of_ne (by decide : stD ≠ stT1),
      Function.update_of_ne (by decide : stD ≠ stT2),
      Function.update_of_ne (by decide : stD ≠ stT1), hrd]
  obtain ⟨k14, hk14_s, r14, hrun14, hr14_t1, hp14⟩ :=
    loadConstProg_run stT1 stT2 (by decide) 2 (dataBits := dataBits) (M := M) (maxCap := maxCap)
      (cap := maxCap) (regs := r13) (dh := M + 1) le_rfl
      (by
        dsimp only [maxCap]
        linarith only [h2L_ge, Nat.zero_le (k * b), Nat.zero_le D, Nat.zero_le (4 * M)])
  have hr14_mm : r14 stMm = m := (hp14 stMm (by decide) (by decide)).trans hr13_mm'
  have hk11_m : 2 * r10 stT3 + 2 ≤ 2 * M + 2 := by
    have : r10 stT3 = k * Nat.clog 2 M := by
      dsimp only [r10]; rw [Function.update_of_ne (by decide : stT3 ≠ stT1), hrt3]
    linarith only [this, hkhM]
  have hk13_m : k13 ≤ 6 * M + 3 := by
    rw [hr12_t1] at hk13_s
    have hsub : M - k * Nat.clog 2 M ≤ M := Nat.sub_le _ _
    omega
  have hkbD_L : k * b + D ≤ 2 ^ L := by linarith only [h2L_ge, Nat.zero_le (k * b + D)]
  have h16_L : 16 ≤ 2 ^ L := by linarith only [h2L_ge, Nat.zero_le (k * b), Nat.zero_le D]
  have hsum_le : 1 + (2 * r10 stT3 + 2 + (k12 + (k13 + (k14 + 1)))) ≤
      6 * (2 ^ L + M + 2) ^ 2 := by
    have hsq : 6 * (2 ^ L + M + 2) ^ 2 =
        6 * (2 ^ L * 2 ^ L) + 12 * (2 ^ L * M) + 6 * (M * M) + 24 * 2 ^ L + 24 * M + 24 := by
      ring
    have h1L : 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.le_mul_self _
    linarith only [hsq, h1L, h16_L, hk11_m, hk12_s, hk13_m, hk14_s, hkbD_L,
      Nat.zero_le (2 ^ L * M), Nat.zero_le (M * M)]
  by_cases hm2 : m < 2
  · have hlt2 : r14 stMm < r14 stT1 := by rw [hr14_mm, hr14_t1]; exact hm2
    have hrun15 := rejectIfLtProg_fail stMm stT1 stT3 hlt2 (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (cap := maxCap) (regs := r14) (dh := M + 1) le_rfl
    rw [if_neg (by omega)]
    exact ⟨_, hsum_le, HaltsClean.seq_right (RunSteps.single hs10 le_rfl)
      (HaltsClean.seq_right hrun11 (HaltsClean.seq_right hrun12 (HaltsClean.seq_right hrun13
        (HaltsClean.seq_right hrun14 hrun15))))⟩
  · have hm2' : 2 ≤ m := by omega
    have hge2 : r14 stT1 ≤ r14 stMm := by rw [hr14_mm, hr14_t1]; exact hm2'
    have hrun15 := rejectIfLtProg_pass stMm stT1 stT3 hge2 (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (cap := maxCap) (regs := r14) (dh := M + 1) le_rfl
    rw [if_pos hm2']
    refine ⟨_, hsum_le, r14, ?_,
      (hp14 stM (by decide) (by decide)).trans hr13_m,
      (hp14 stH (by decide) (by decide)).trans hr13_h,
      (hp14 stD (by decide) (by decide)).trans hr13_d, hr14_mm⟩
    exact RunSteps.of_seq (RunSteps.single hs10 le_rfl) (RunSteps.of_seq hrun11
      (RunSteps.of_seq hrun12 (RunSteps.of_seq hrun13 (RunSteps.of_seq hrun14 hrun15))))

theorem shiftTableHeader_run (k t b M : ℕ) (hk1 : 1 ≤ k) (ht1 : 1 ≤ t) (hb1 : 1 ≤ b)
    (dataBits : ℕ → Bool) :
    let D := 2 ^ (k * t)
    let L := Nat.clog 2 (2 * (k * b + D) + 16)
    let maxCap := shiftTableMaxCap k t b M
    let h := Nat.clog 2 M
    let m := (M - k * h) / (k * b + D)
    let P_hdr :=
      allocPow2Prog L stT1 stT2 +++ scanLenAlloc4Prog stM +++
        loadConstProg stT1 stT2 4 +++ rejectIfLtProg stM stT1 stT3 +++
        clog2RegProg stM stH stT1 stT2 +++ loadConstProg stD stT1 D +++
        loadConstProg stT1 stT2 k +++ mulRegProg stT3 stT1 stH stT4 stT5 +++
        rejectIfLtProg stM stT3 stT1 +++ [RegInstr.copy stM stT1 1] +++
        subRegProg stT1 stT3 stT2 +++ loadConstProg stT2 stT3 (k * b + D) +++
        divModRegProg stT1 stT2 stMm stT3 stT4 +++ loadConstProg stT1 stT2 2 +++
        rejectIfLtProg stMm stT1 stT3
    if 4 ≤ M ∧ k * h ≤ M ∧ 2 ≤ m then
      ∃ ks ≤ 14 * (2 ^ L + M + 2) ^ 2, ∃ regs',
        RunSteps P_hdr dataBits M maxCap ks ⟨0, 0, fun _ => 0, 0⟩
          ⟨P_hdr.length, maxCap, regs', M + 1⟩ ∧
        regs' stM = M ∧ regs' stH = h ∧ regs' stD = D ∧ regs' stMm = m
    else
      ∃ ks ≤ 14 * (2 ^ L + M + 2) ^ 2,
        HaltsClean P_hdr dataBits M maxCap ks ⟨0, 0, fun _ => 0, 0⟩ false := by
  intro D L maxCap h m P_hdr
  let P_boot := allocPow2Prog L stT1 stT2 +++ scanLenAlloc4Prog stM +++
    loadConstProg stT1 stT2 4 +++ rejectIfLtProg stM stT1 stT3
  let P_kh := clog2RegProg stM stH stT1 stT2 +++ loadConstProg stD stT1 D +++
    loadConstProg stT1 stT2 k +++ mulRegProg stT3 stT1 stH stT4 stT5 +++
    rejectIfLtProg stM stT3 stT1
  let P_mm := [RegInstr.copy stM stT1 1] +++ subRegProg stT1 stT3 stT2 +++
    loadConstProg stT2 stT3 (k * b + D) +++ divModRegProg stT1 stT2 stMm stT3 stT4 +++
    loadConstProg stT1 stT2 2 +++ rejectIfLtProg stMm stT1 stT3
  have hP_eq : P_hdr = P_boot +++ (P_kh +++ P_mm) := by
    simp only [P_hdr, P_boot, P_kh, P_mm, appendProg_assoc]
  have hboot := shiftTableBoot_run k t b M hb1 dataBits
  rw [hP_eq]
  by_cases h4M : 4 ≤ M
  · rw [if_pos h4M] at hboot
    obtain ⟨kb, hkb, rb, hrun_b, hrb_m⟩ := hboot
    have hkh := shiftTableKh_run k t b M hk1 ht1 hb1 h4M hrb_m (dataBits := dataBits)
    by_cases hkhM : k * h ≤ M
    · rw [if_pos hkhM] at hkh
      obtain ⟨kkh, hkkh, rkh, hrun_kh, hrkh_m, hrkh_h, hrkh_d, hrkh_t3⟩ := hkh
      have hmm := shiftTableMm_run k t b M h4M hrkh_m hrkh_h hrkh_d hrkh_t3 hkhM
        (dataBits := dataBits)
      by_cases hm2 : 2 ≤ m
      · rw [if_pos hm2] at hmm
        obtain ⟨kmm, hkmm, rmm, hrun_mm, hrmm_m, hrmm_h, hrmm_d, hrmm_mm⟩ := hmm
        rw [if_pos ⟨h4M, hkhM, hm2⟩]
        dsimp only [L, D, h, m] at hkb hkkh hkmm ⊢
        refine ⟨kb + (kkh + kmm), by linarith only [hkb, hkkh, hkmm], rmm,
          RunSteps.of_seq hrun_b (RunSteps.of_seq hrun_kh hrun_mm),
          hrmm_m, hrmm_h, hrmm_d, hrmm_mm⟩
      · rw [if_neg hm2] at hmm
        obtain ⟨kmm, hkmm, hhalt_mm⟩ := hmm
        rw [if_neg (by omega)]
        dsimp only [L, D] at hkb hkkh hkmm ⊢
        exact ⟨kb + (kkh + kmm), by linarith only [hkb, hkkh, hkmm],
          HaltsClean.seq_right hrun_b (HaltsClean.seq_right hrun_kh hhalt_mm)⟩
    · rw [if_neg hkhM] at hkh
      obtain ⟨kkh, hkkh, hhalt_kh⟩ := hkh
      rw [if_neg (by omega)]
      dsimp only [L, D] at hkb hkkh ⊢
      exact ⟨kb + kkh, by linarith only [hkb, hkkh],
        HaltsClean.seq_right hrun_b (HaltsClean.seq_left (b := P_mm) hhalt_kh)⟩
  · rw [if_neg h4M] at hboot
    obtain ⟨kb, hkb, hhalt_b⟩ := hboot
    rw [if_neg (by omega)]
    dsimp only [L, D] at hkb ⊢
    exact ⟨kb, by linarith only [hkb], HaltsClean.seq_left (b := P_kh +++ P_mm) hhalt_b⟩

theorem shiftTablePrepAndShifts_run (k t b M : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (h4M : 4 ≤ M) {dataBits : ℕ → Bool} {regs : Fin 16 → ℕ}
    (hrm : regs stM = M) (hrh : regs stH = Nat.clog 2 M)
    (hrd : regs stD = 2 ^ (k * t))
    (hrmm : regs stMm = (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)))
    (hm2 : 2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) :
    let D := 2 ^ (k * t)
    let L := Nat.clog 2 (2 * (k * b + D) + 16)
    let maxCap := 4 * 2 ^ L + 4 * M
    let h := Nat.clog 2 M
    let m := (M - k * h) / (k * b + D)
    let shOff := k * m * b + m * D
    let P_prep := loadConstProg stT1 stT2 (k * b + D) +++ mulRegProg stShOff stMm stT1 stT2 stT3 +++
      loadConstProg stT1 stT2 (k * b) +++ mulRegProg stKmb stMm stT1 stT2 stT3 +++
      loadConstProg stRb stT1 (b / t) +++ shiftsValidLoop k
    let shOk := (List.finRange k).all fun j =>
      decide (readBitsSpec dataBits M (shOff + j.val * h) h < m)
    if shOk then
      ∃ ks ≤ 30 * (2 ^ L + M + 2) ^ 2 + k * (10 * (M + 2) ^ 2 + k * (2 * M + 6) + 20),
        ∃ regs' dh', dh' ≤ M + 1 ∧
        RunSteps P_prep dataBits M maxCap ks ⟨0, maxCap, regs, M + 1⟩
          ⟨P_prep.length, maxCap, regs', dh'⟩ ∧
        regs' stM = M ∧ regs' stH = h ∧ regs' stD = D ∧ regs' stMm = m ∧
        regs' stShOff = shOff ∧ regs' stKmb = k * m * b ∧ regs' stRb = b / t
    else
      ∃ ks ≤ 30 * (2 ^ L + M + 2) ^ 2 + k * (10 * (M + 2) ^ 2 + k * (2 * M + 6) + 20),
        HaltsClean P_prep dataBits M maxCap ks ⟨0, maxCap, regs, M + 1⟩ false := by
  intro D L maxCap h m shOff P_prep shOk
  have h2L_ge : 2 * (k * b + D) + 16 ≤ 2 ^ L := Nat.le_pow_clog (by decide) _
  have h16_L : 16 ≤ 2 ^ L := by linarith only [h2L_ge, Nat.zero_le (k * b), Nat.zero_le D]
  have hD_pos : 1 ≤ D := Nat.one_le_two_pow
  have hkbD_pos : 1 ≤ k * b + D := by linarith only [hD_pos, Nat.zero_le (k * b)]
  have hm_mul_le : m * (k * b + D) ≤ M - k * h := Nat.div_mul_le_self (M - k * h) (k * b + D)
  have hm_le_M : m ≤ M := by
    have := Nat.mul_le_mul_left m hkbD_pos
    linarith only [this, hm_mul_le, Nat.sub_le M (k * h)]
  have h2kh_M : k * h ≤ M := by
    have hmul : 2 * (k * b + D) ≤ M - k * h := (Nat.le_div_iff_mul_le hkbD_pos).mp hm2
    have h2pos : 2 ≤ 2 * (k * b + D) := by linarith only [hkbD_pos]
    by_contra hlt
    have : M - k * h = 0 := Nat.sub_eq_zero_of_le (by omega)
    linarith only [this, hmul, h2pos]
  have hshOff_eq : m * (k * b + D) = shOff := by dsimp only [shOff]; ring
  have hsh_le_M : shOff + k * h ≤ M := by linarith only [hm_mul_le, hshOff_eq, h2kh_M,
    show M - k * h + k * h = M from Nat.sub_add_cancel h2kh_M]
  have hkbD_lt : k * b + D < maxCap := by
    dsimp only [maxCap]
    linarith only [h2L_ge, Nat.zero_le (k * b), Nat.zero_le D, Nat.zero_le (4 * M)]
  obtain ⟨k1, hk1_s, r1, hrun1, hr1_t1, hp1⟩ :=
    loadConstProg_run stT1 stT2 (by decide) (k * b + D) (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (cap := maxCap) (regs := regs) (dh := M + 1) le_rfl hkbD_lt
  have hr1_mm : r1 stMm = m := (hp1 stMm (by decide) (by decide)).trans hrmm
  have hr1_m : r1 stM = M := (hp1 stM (by decide) (by decide)).trans hrm
  have hr1_h : r1 stH = h := (hp1 stH (by decide) (by decide)).trans hrh
  have hr1_d : r1 stD = D := (hp1 stD (by decide) (by decide)).trans hrd
  have hsh_lt_cap : r1 stMm * r1 stT1 < maxCap := by
    rw [hr1_mm, hr1_t1, hshOff_eq]; dsimp only [maxCap]
    linarith only [hsh_le_M, h16_L, Nat.zero_le (k * h), Nat.zero_le (4 * M)]
  obtain ⟨k2, hk2_s, r2, hrun2, hr2_sh, hp2⟩ :=
    mulRegProg_run stShOff stMm stT1 stT2 stT3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (dataBits := dataBits) (M := M) (maxCap := maxCap)
      (cap := maxCap) (regs := r1) (dh := M + 1) le_rfl hsh_lt_cap
  have hr2_sh' : r2 stShOff = shOff := by rw [hr2_sh, hr1_mm, hr1_t1, hshOff_eq]
  have hr2_mm : r2 stMm = m := (hp2 stMm (by decide) (by decide) (by decide)).trans hr1_mm
  have hr2_m : r2 stM = M := (hp2 stM (by decide) (by decide) (by decide)).trans hr1_m
  have hr2_h : r2 stH = h := (hp2 stH (by decide) (by decide) (by decide)).trans hr1_h
  have hr2_d : r2 stD = D := (hp2 stD (by decide) (by decide) (by decide)).trans hr1_d
  have hkb_lt : k * b < maxCap := by linarith only [hkbD_lt, hD_pos]
  obtain ⟨k3, hk3_s, r3, hrun3, hr3_t1, hp3⟩ :=
    loadConstProg_run stT1 stT2 (by decide) (k * b) (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (cap := maxCap) (regs := r2) (dh := M + 1) le_rfl hkb_lt
  have hr3_mm : r3 stMm = m := (hp3 stMm (by decide) (by decide)).trans hr2_mm
  have hkmb_eq : m * (k * b) = k * m * b := by ring
  have hkmb_lt_cap : r3 stMm * r3 stT1 < maxCap := by
    have hkmb_le_sh : k * m * b ≤ shOff := by dsimp only [shOff]; exact Nat.le_add_right _ _
    rw [hr3_mm, hr3_t1, hkmb_eq]; dsimp only [maxCap]
    linarith only [hkmb_le_sh, hsh_le_M, h16_L, Nat.zero_le (k * h), Nat.zero_le (4 * M)]
  obtain ⟨k4, hk4_s, r4, hrun4, hr4_kmb, hp4⟩ :=
    mulRegProg_run stKmb stMm stT1 stT2 stT3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (dataBits := dataBits) (M := M) (maxCap := maxCap)
      (cap := maxCap) (regs := r3) (dh := M + 1) le_rfl hkmb_lt_cap
  have hr4_kmb' : r4 stKmb = k * m * b := by rw [hr4_kmb, hr3_mm, hr3_t1, hkmb_eq]
  have hr4_sh : r4 stShOff = shOff :=
    (hp4 stShOff (by decide) (by decide) (by decide)).trans
      ((hp3 stShOff (by decide) (by decide)).trans hr2_sh')
  have hr4_mm : r4 stMm = m :=
    (hp4 stMm (by decide) (by decide) (by decide)).trans hr3_mm
  have hr4_m : r4 stM = M :=
    (hp4 stM (by decide) (by decide) (by decide)).trans
      ((hp3 stM (by decide) (by decide)).trans hr2_m)
  have hr4_h : r4 stH = h :=
    (hp4 stH (by decide) (by decide) (by decide)).trans
      ((hp3 stH (by decide) (by decide)).trans hr2_h)
  have hr4_d : r4 stD = D :=
    (hp4 stD (by decide) (by decide) (by decide)).trans
      ((hp3 stD (by decide) (by decide)).trans hr2_d)
  have hrb_le_kb : b / t ≤ k * b := by
    have h1 : b / t ≤ b := Nat.div_le_self b t
    have h2 : b ≤ k * b := Nat.le_mul_of_pos_left b hk1
    exact le_trans h1 h2
  obtain ⟨k5, hk5_s, r5, hrun5, hr5_rb, hp5⟩ :=
    loadConstProg_run stRb stT1 (by decide) (b / t) (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (cap := maxCap) (regs := r4) (dh := M + 1) le_rfl
      (by linarith only [hrb_le_kb, hkb_lt])
  have hr5_m : r5 stM = M := (hp5 stM (by decide) (by decide)).trans hr4_m
  have hr5_h : r5 stH = h := (hp5 stH (by decide) (by decide)).trans hr4_h
  have hr5_d : r5 stD = D := (hp5 stD (by decide) (by decide)).trans hr4_d
  have hr5_mm : r5 stMm = m := (hp5 stMm (by decide) (by decide)).trans hr4_mm
  have hr5_sh : r5 stShOff = shOff := (hp5 stShOff (by decide) (by decide)).trans hr4_sh
  have hr5_kmb : r5 stKmb = k * m * b := (hp5 stKmb (by decide) (by decide)).trans hr4_kmb'
  have hpow_cap : 2 * M ≤ maxCap := by
    dsimp only [maxCap]; linarith only [h16_L]
  have hM_cap : M + k < maxCap := by
    have hk_L : k ≤ 2 ^ L := by
      have : k ≤ k * b := Nat.le_mul_of_pos_right k hb1
      linarith only [this, h2L_ge, hD_pos]
    dsimp only [maxCap]; linarith only [hk_L, h16_L]
  have hsv := shiftsValidLoop_run k (dataBits := dataBits) (M := M) (maxCap := maxCap)
    (cap := maxCap) (dh := M + 1) (regs := r5) le_rfl h4M hr5_mm hr5_h hr5_sh hm2 hm_le_M
    hsh_le_M rfl hpow_cap hM_cap
  have hkbD_L : k * b + D ≤ 2 ^ L := by linarith only [h2L_ge, Nat.zero_le (k * b + D)]
  have hk_L : k ≤ 2 ^ L := by
    have : k ≤ k * b := Nat.le_mul_of_pos_right k hb1
    linarith only [this, hkbD_L, hD_pos]
  have hkb_L : k * b ≤ 2 ^ L := by linarith only [hkbD_L, hD_pos]
  have hM_sq : M ≤ M * M := Nat.le_mul_self _
  have h1L : 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.le_mul_self _
  have hk2_m : k2 ≤ 2 * (M * 2 ^ L) + 4 * M + 3 := by
    have hmul : r1 stMm * (2 * r1 stT1 + 4) ≤ M * (2 * 2 ^ L + 4) := by
      rw [hr1_mm, hr1_t1]; exact Nat.mul_le_mul hm_le_M (by linarith only [hkbD_L])
    linarith only [hk2_s, hmul, show M * (2 * 2 ^ L + 4) = 2 * (M * 2 ^ L) + 4 * M by ring]
  have hk4_m : k4 ≤ 2 * (M * 2 ^ L) + 4 * M + 3 := by
    have hmul : r3 stMm * (2 * r3 stT1 + 4) ≤ M * (2 * 2 ^ L + 4) := by
      rw [hr3_mm, hr3_t1]; exact Nat.mul_le_mul hm_le_M (by linarith only [hkb_L])
    linarith only [hk4_s, hmul, show M * (2 * 2 ^ L + 4) = 2 * (M * 2 ^ L) + 4 * M by ring]
  have hprep_m : k1 + (k2 + (k3 + (k4 + k5))) ≤ 30 * (2 ^ L + M + 2) ^ 2 := by
    have hsq : 30 * (2 ^ L + M + 2) ^ 2 =
        30 * (2 ^ L * 2 ^ L) + 60 * (M * 2 ^ L) + 30 * (M * M) + 120 * 2 ^ L + 120 * M + 120 := by
      ring
    linarith only [hsq, h16_L, h1L, hM_sq, hk1_s, hk2_m, hk3_s, hk4_m, hk5_s, hkbD_L, hkb_L,
      hrb_le_kb]
  by_cases hsh_t : shOk = true
  · rw [if_pos hsh_t] at hsv ⊢
    obtain ⟨k6, hk6_s, r6, dh6, hdh6, hrun6, hp6⟩ := hsv
    have hdh6' : dh6 ≤ M + 1 := by simpa only [max_self] using hdh6
    refine ⟨k1 + (k2 + (k3 + (k4 + (k5 + k6)))), ?_, r6, dh6, hdh6', ?_,
      (hp6 stM (Or.inl rfl)).trans hr5_m,
      (hp6 stH (Or.inr (Or.inl rfl))).trans hr5_h,
      (hp6 stD (Or.inr (Or.inr (Or.inl rfl)))).trans hr5_d,
      (hp6 stMm (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hr5_mm,
      (hp6 stShOff (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hr5_sh,
      (hp6 stKmb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hr5_kmb,
      (hp6 stRb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))).trans hr5_rb⟩
    · linarith only [hprep_m, hk6_s]
    · exact RunSteps.of_seq hrun1 (RunSteps.of_seq hrun2 (RunSteps.of_seq hrun3
        (RunSteps.of_seq hrun4 (RunSteps.of_seq hrun5 hrun6))))
  · rw [if_neg hsh_t] at hsv ⊢
    obtain ⟨k6, hk6_s, hhalt6⟩ := hsv
    refine ⟨k1 + (k2 + (k3 + (k4 + (k5 + k6)))), ?_,
      HaltsClean.seq_right hrun1 (HaltsClean.seq_right hrun2 (HaltsClean.seq_right hrun3
        (HaltsClean.seq_right hrun4 (HaltsClean.seq_right hrun5 hhalt6))))⟩
    linarith only [hprep_m, hk6_s]

theorem shiftTableInnerLoop_run (k t b M : ℕ)
    (hk1 : 1 ≤ k) (ht1 : 1 ≤ t) (hb1 : 1 ≤ b) (h4M : 4 ≤ M)
    {dataBits : ℕ → Bool} {dh m h D shOff i : ℕ} {regs : Fin 16 → ℕ}
    (hm2 : 2 ≤ m) (hi : i < m)
    (hh_eq : h = Nat.clog 2 M) (hD_eq : D = 2 ^ (k * t))
    (hdh : dh ≤ M + 1)
    (hsh_off : shOff = k * m * b + m * D) (hsh : shOff + k * h ≤ M)
    (hshv : ∀ j < k, readBitsSpec dataBits M (shOff + j * h) h < m)
    (hregs : regs stM = M ∧ regs stH = h ∧ regs stD = D ∧ regs stMm = m ∧
      regs stShOff = shOff ∧ regs stKmb = k * m * b ∧ regs stRb = b / t ∧ regs stI = i) :
    let L := Nat.clog 2 (2 * (k * b + D) + 16)
    let maxCap := 4 * 2 ^ L + 4 * M
    let P_inner := [RegInstr.clear stA 1] +++
      whileLtProg stA stRb (shiftTableCellCheck k t b) +++ [RegInstr.inc stI 1]
    let rowPred : ℕ → Bool := fun a =>
      let addr := (List.finRange k).foldl (fun acc j =>
        acc * 2 ^ t + readBitsSpec dataBits M
          ((j.val * m + (i + readBitsSpec dataBits M (shOff + j.val * h) h) % m) * b + a * t) t)
        0
      if _hbit : k * m * b + i * D + addr < M then dataBits (k * m * b + i * D + addr) else false
    let innerStep := (b / t) * ((k * 40 + 16) * (M + 2) ^ 2 + 2) + 3
    if (List.finRange (b / t)).all (fun a => rowPred a.val) then
      ∃ ks ≤ innerStep, ∃ regs' dh', dh' ≤ M + 1 ∧
        RunSteps P_inner dataBits M maxCap ks ⟨0, maxCap, regs, dh⟩
          ⟨P_inner.length, maxCap, regs', dh'⟩ ∧
        regs' stI = i + 1 ∧
        (∀ r : Fin 16, r = stM ∨ r = stH ∨ r = stD ∨ r = stMm ∨ r = stShOff ∨ r = stKmb ∨
          r = stRb → regs' r = regs r)
    else
      ∃ ks ≤ innerStep,
        HaltsClean P_inner dataBits M maxCap ks ⟨0, maxCap, regs, dh⟩ false := by
  intro L maxCap P_inner rowPred innerStep
  have h2L_ge : 2 * (k * b + D) + 16 ≤ 2 ^ L := by
    dsimp only [L]; rw [hD_eq]; exact Nat.le_pow_clog (by decide) _
  have h16_L : 16 ≤ 2 ^ L := by linarith only [h2L_ge, Nat.zero_le (k * b), Nat.zero_le D]
  have hpow_cap : 2 * M ≤ maxCap := by dsimp only [maxCap]; linarith only [h16_L]
  have hcap0 : maxCap ≠ 0 := by linarith only [hpow_cap, h4M]
  have hs0 : stepRegInstr [RegInstr.clear stA 1] dataBits M ⟨0, maxCap, regs, dh⟩ =
      Sum.inr ⟨1, maxCap, Function.update regs stA 0, dh⟩ := by
    simp [stepRegInstr]
  let r0 := Function.update regs stA 0
  have hr0_m : r0 stM = M := (Function.update_of_ne (by decide) _ regs).trans hregs.1
  have hr0_h : r0 stH = h := (Function.update_of_ne (by decide) _ regs).trans hregs.2.1
  have hr0_d : r0 stD = D := (Function.update_of_ne (by decide) _ regs).trans hregs.2.2.1
  have hr0_mm : r0 stMm = m := (Function.update_of_ne (by decide) _ regs).trans hregs.2.2.2.1
  have hr0_sh : r0 stShOff = shOff :=
    (Function.update_of_ne (by decide) _ regs).trans hregs.2.2.2.2.1
  have hr0_kmb : r0 stKmb = k * m * b :=
    (Function.update_of_ne (by decide) _ regs).trans hregs.2.2.2.2.2.1
  have hr0_rb : r0 stRb = b / t :=
    (Function.update_of_ne (by decide) _ regs).trans hregs.2.2.2.2.2.2.1
  have hr0_i : r0 stI = i :=
    (Function.update_of_ne (by decide) _ regs).trans hregs.2.2.2.2.2.2.2
  let Inv : ℕ → (Fin 16 → ℕ) → ℕ → Prop := fun c rf d =>
    c = maxCap ∧ d ≤ M + 1 ∧ rf stM = M ∧ rf stH = h ∧ rf stD = D ∧ rf stMm = m ∧
    rf stShOff = shOff ∧ rf stKmb = k * m * b ∧ rf stRb = b / t ∧ rf stI = i ∧ rf stA ≤ b / t
  let stepK := (k * 40 + 16) * (M + 2) ^ 2
  have h_le : ∀ c rf d, Inv c rf d → rf stA ≤ rf stRb := by
    intro c rf d hInv; rw [hInv.2.2.2.2.2.2.2.2.1]; exact hInv.2.2.2.2.2.2.2.2.2.2
  have h_step : ∀ c rf d, Inv c rf d → c ≤ maxCap → rf stA < rf stRb →
      rowPred (rf stA) = true → ∃ ks ≤ stepK, ∃ c' rf' d',
        RunSteps (shiftTableCellCheck k t b) dataBits M maxCap ks ⟨0, c, rf, d⟩
          ⟨(shiftTableCellCheck k t b).length, c', rf', d'⟩ ∧
        Inv c' rf' d' ∧ rf' stA = rf stA + 1 ∧ rf' stRb = rf stRb := by
    intro c rf d hInv _ hlt hpt
    rcases hInv with ⟨rfl, hd, hm, hh, hD, hmm, hsh_r, hkmb, hrb, hi_r, ha_le⟩
    have ha_rb : rf stA < b / t := by rw [← hrb]; exact hlt
    have ha_mul : rf stA * t + t ≤ b := by
      have h1 : rf stA + 1 ≤ b / t := ha_rb
      have h2 := Nat.mul_le_mul_right t h1
      have h3 : (rf stA + 1) * t = rf stA * t + t := by ring
      exact le_trans (by linarith only [h2, h3]) (Nat.div_mul_le_self b t)
    have hcell := shiftTableCellCheck_run k t b (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (cap := maxCap) (dh := d) le_rfl hk1 ht1 hb1
      (by nlinarith only [ha_mul, Nat.zero_le (rf stA)]) hm2 hi ha_mul
      hh_eq hD_eq h4M ⟨hm, hh, hD, hmm, hsh_r, hkmb, hi_r, rfl⟩ (by omega) hsh hpow_cap hshv
    have hpt' : (if hbit : k * m * b + i * D + (List.finRange k).foldl (fun acc j =>
        acc * 2 ^ t + readBitsSpec dataBits M
          ((j.val * m + (i + readBitsSpec dataBits M (shOff + j.val * h) h) % m) * b +
            rf stA * t) t) 0 < M then
        dataBits (k * m * b + i * D + _) else false) = true := hpt
    rw [if_pos (by simpa only [rowPred] using hpt)] at hcell
    obtain ⟨ks, hks, rf', d', hd', hrun_c, ha', hp_c⟩ := hcell
    have hd'' : d' ≤ M + 1 := by
      have : max d (M + 1) = M + 1 := max_eq_right hd
      linarith only [hd', this]
    refine ⟨ks, hks, maxCap, rf', d', hrun_c,
      ⟨rfl, hd'', (hp_c stM (Or.inl rfl)).trans hm,
        (hp_c stH (Or.inr (Or.inl rfl))).trans hh,
        (hp_c stD (Or.inr (Or.inr (Or.inl rfl)))).trans hD,
        (hp_c stMm (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hmm,
        (hp_c stShOff (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hsh_r,
        (hp_c stKmb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hkmb,
        (hp_c stRb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).trans hrb,
        (hp_c stI (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).trans
          hi_r,
        by omega⟩, ha',
      ((hp_c stRb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).trans
        hrb).trans hrb.symm⟩
  have h_halt : ∀ c rf d, Inv c rf d → c ≤ maxCap → rf stA < rf stRb →
      rowPred (rf stA) = false →
      HaltsClean (shiftTableCellCheck k t b) dataBits M maxCap stepK ⟨0, c, rf, d⟩ false := by
    intro c rf d hInv _ hlt hpf
    rcases hInv with ⟨rfl, hd, hm, hh, hD, hmm, hsh_r, hkmb, hrb, hi_r, ha_le⟩
    have ha_rb : rf stA < b / t := by rw [← hrb]; exact hlt
    have ha_mul : rf stA * t + t ≤ b := by
      have h1 : rf stA + 1 ≤ b / t := ha_rb
      have h2 := Nat.mul_le_mul_right t h1
      have h3 : (rf stA + 1) * t = rf stA * t + t := by ring
      exact le_trans (by linarith only [h2, h3]) (Nat.div_mul_le_self b t)
    have hcell := shiftTableCellCheck_run k t b (dataBits := dataBits) (M := M)
      (maxCap := maxCap) (cap := maxCap) (dh := d) le_rfl hk1 ht1 hb1
      (by nlinarith only [ha_mul, Nat.zero_le (rf stA)]) hm2 hi ha_mul
      hh_eq hD_eq h4M ⟨hm, hh, hD, hmm, hsh_r, hkmb, hi_r, rfl⟩ (by omega) hsh hpow_cap hshv
    rw [if_neg (by simpa only [rowPred] using Bool.eq_false_iff.mp hpf)] at hcell
    obtain ⟨ks, hks, hhalt_c⟩ := hcell
    exact HaltsClean.mono_steps hks hhalt_c
  have hInv0 : Inv maxCap r0 dh :=
    ⟨rfl, hdh, hr0_m, hr0_h, hr0_d, hr0_mm, hr0_sh, hr0_kmb, hr0_rb, hr0_i, Nat.zero_le _⟩
  by_cases hall : (List.finRange (b / t)).all (fun a => rowPred a.val) = true
  · rw [if_pos hall]
    have hall' : ∀ a : ℕ, r0 stA ≤ a → a < r0 stRb → rowPred a = true := by
      intro a _ ha
      rw [hr0_rb] at ha
      exact (List.all_finRange_iff (fun a : Fin (b / t) => rowPred a.val)).mp hall a ha
    obtain ⟨kw, hkw, c', rf', d', hrun_w, hInv', _⟩ :=
      whileLtProg_run_all stA stRb (shiftTableCellCheck k t b) Inv rowPred h_le h_step
        (b / t) maxCap r0 dh (by rw [hr0_rb]; dsimp only [r0]; rw [Function.update_self]; omega)
        hInv0 le_rfl hall'
    rcases hInv' with ⟨rfl, hd', hm', hh', hD', hmm', hsh', hkmb', hrb', hi', _⟩
    have hi_lt_cap : rf' stI < maxCap := by
      have hm_le : m ≤ M := by
        have hD1 : 1 ≤ D := by rw [hD_eq]; exact Nat.one_le_two_pow
        have := Nat.mul_le_mul_left m hD1
        linarith only [this, hsh_off, hsh, Nat.zero_le (k * m * b), Nat.zero_le (k * h)]
      rw [hi']; linarith only [hi, hm_le, hpow_cap, h4M]
    have hs_inc : stepRegInstr [RegInstr.inc stI 1] dataBits M ⟨0, maxCap, rf', d'⟩ =
        Sum.inr ⟨1, maxCap, Function.update rf' stI (rf' stI + 1), d'⟩ := by
      simp [stepRegInstr, hi_lt_cap]
    let rf_end := Function.update rf' stI (rf' stI + 1)
    refine ⟨1 + (kw + 1),
      by dsimp only [innerStep, stepK] at hkw ⊢; linarith only [hkw],
      rf_end, d', hd',
      RunSteps.of_seq (RunSteps.single hs0 le_rfl)
        (RunSteps.of_seq hrun_w (RunSteps.single hs_inc le_rfl)), ?_, ?_⟩
    · dsimp only [rf_end]; rw [Function.update_self, hi']
    · intro r hr
      have hne_i : r ≠ stI := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      dsimp only [rf_end]; rw [Function.update_of_ne hne_i]
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact hm'.trans hregs.1.symm
      · exact hh'.trans hregs.2.1.symm
      · exact hD'.trans hregs.2.2.1.symm
      · exact hmm'.trans hregs.2.2.2.1.symm
      · exact hsh'.trans hregs.2.2.2.2.1.symm
      · exact hkmb'.trans hregs.2.2.2.2.2.1.symm
      · exact hrb'.trans hregs.2.2.2.2.2.2.1.symm
  · have hall_f : (List.finRange (b / t)).all (fun a => rowPred a.val) = false :=
      Bool.eq_false_iff.mpr hall
    rw [if_neg hall]
    have hex : ∃ a, r0 stA ≤ a ∧ a < r0 stRb ∧ rowPred a = false := by
      rw [List.all_eq_false] at hall_f
      obtain ⟨a, _, ha_f⟩ := hall_f
      refine ⟨a.val, by dsimp only [r0]; rw [Function.update_self]; exact Nat.zero_le _,
        by rw [hr0_rb]; exact a.isLt, Bool.eq_false_iff.mpr ha_f⟩
    have hhalt_w := whileLtProg_halt_any stA stRb (shiftTableCellCheck k t b) Inv rowPred
      h_step h_halt (b / t) maxCap r0 dh
      (by rw [hr0_rb]; dsimp only [r0]; rw [Function.update_self]; omega) hInv0 le_rfl hex
    refine ⟨1 + ((b / t) * (stepK + 2) + 1), by dsimp only [innerStep, stepK]; omega, ?_⟩
    exact HaltsClean.seq_right (RunSteps.single hs0 le_rfl)
      (HaltsClean.seq_left (b := [RegInstr.inc stI 1]) hhalt_w)

theorem shiftTableOuterLoop_run (k t b M : ℕ)
    (hk1 : 1 ≤ k) (ht1 : 1 ≤ t) (hb1 : 1 ≤ b) (h4M : 4 ≤ M)
    {dataBits : ℕ → Bool} {dh m h D shOff : ℕ} {regs : Fin 16 → ℕ}
    (hm2 : 2 ≤ m) (hh_eq : h = Nat.clog 2 M) (hD_eq : D = 2 ^ (k * t))
    (hdh : dh ≤ M + 1)
    (hsh_off : shOff = k * m * b + m * D) (hsh : shOff + k * h ≤ M)
    (hshv : ∀ j < k, readBitsSpec dataBits M (shOff + j * h) h < m)
    (hregs : regs stM = M ∧ regs stH = h ∧ regs stD = D ∧ regs stMm = m ∧
      regs stShOff = shOff ∧ regs stKmb = k * m * b ∧ regs stRb = b / t) :
    let L := Nat.clog 2 (2 * (k * b + D) + 16)
    let maxCap := 4 * 2 ^ L + 4 * M
    let body := [RegInstr.clear stA 1] +++
      whileLtProg stA stRb (shiftTableCellCheck k t b) +++ [RegInstr.inc stI 1]
    let P_outer := [RegInstr.clear stI 1] +++ whileLtProg stI stMm body +++ [RegInstr.accept]
    let cellPred : ℕ → ℕ → Bool := fun i a =>
      let addr := (List.finRange k).foldl (fun acc j =>
        acc * 2 ^ t + readBitsSpec dataBits M
          ((j.val * m + (i + readBitsSpec dataBits M (shOff + j.val * h) h) % m) * b + a * t) t)
        0
      if _hbit : k * m * b + i * D + addr < M then dataBits (k * m * b + i * D + addr) else false
    let tblOk := (List.finRange m).all fun i =>
      (List.finRange (b / t)).all fun a => cellPred i.val a.val
    let innerStep := (b / t) * ((k * 40 + 16) * (M + 2) ^ 2 + 2) + 3
    ∃ ks ≤ m * (innerStep + 2) + 3,
      HaltsClean P_outer dataBits M maxCap ks ⟨0, maxCap, regs, dh⟩ tblOk := by
  intro L maxCap body P_outer cellPred tblOk innerStep
  have h2L_ge : 2 * (k * b + D) + 16 ≤ 2 ^ L := by
    dsimp only [L]; rw [hD_eq]; exact Nat.le_pow_clog (by decide) _
  have h16_L : 16 ≤ 2 ^ L := by linarith only [h2L_ge, Nat.zero_le (k * b), Nat.zero_le D]
  have hcap0 : maxCap ≠ 0 := by
    dsimp only [maxCap]; linarith only [h16_L, Nat.zero_le (4 * M)]
  have hs0 : stepRegInstr [RegInstr.clear stI 1] dataBits M ⟨0, maxCap, regs, dh⟩ =
      Sum.inr ⟨1, maxCap, Function.update regs stI 0, dh⟩ := by
    simp [stepRegInstr]
  let r0 := Function.update regs stI 0
  have hr0_m : r0 stM = M := (Function.update_of_ne (by decide) _ regs).trans hregs.1
  have hr0_h : r0 stH = h := (Function.update_of_ne (by decide) _ regs).trans hregs.2.1
  have hr0_d : r0 stD = D := (Function.update_of_ne (by decide) _ regs).trans hregs.2.2.1
  have hr0_mm : r0 stMm = m := (Function.update_of_ne (by decide) _ regs).trans hregs.2.2.2.1
  have hr0_sh : r0 stShOff = shOff :=
    (Function.update_of_ne (by decide) _ regs).trans hregs.2.2.2.2.1
  have hr0_kmb : r0 stKmb = k * m * b :=
    (Function.update_of_ne (by decide) _ regs).trans hregs.2.2.2.2.2.1
  have hr0_rb : r0 stRb = b / t :=
    (Function.update_of_ne (by decide) _ regs).trans hregs.2.2.2.2.2.2
  let rowOk : ℕ → Bool := fun i => (List.finRange (b / t)).all fun a => cellPred i a.val
  let Inv : ℕ → (Fin 16 → ℕ) → ℕ → Prop := fun c rf d =>
    c = maxCap ∧ d ≤ M + 1 ∧ rf stM = M ∧ rf stH = h ∧ rf stD = D ∧ rf stMm = m ∧
    rf stShOff = shOff ∧ rf stKmb = k * m * b ∧ rf stRb = b / t ∧ rf stI ≤ m
  have h_le : ∀ c rf d, Inv c rf d → rf stI ≤ rf stMm := by
    intro c rf d hInv; rw [hInv.2.2.2.2.2.1]; exact hInv.2.2.2.2.2.2.2.2.2
  have h_step : ∀ c rf d, Inv c rf d → c ≤ maxCap → rf stI < rf stMm →
      rowOk (rf stI) = true → ∃ ks ≤ innerStep, ∃ c' rf' d',
        RunSteps body dataBits M maxCap ks ⟨0, c, rf, d⟩ ⟨body.length, c', rf', d'⟩ ∧
        Inv c' rf' d' ∧ rf' stI = rf stI + 1 ∧ rf' stMm = rf stMm := by
    intro c rf d hInv _ hlt hrt
    rcases hInv with ⟨rfl, hd, hm, hh, hD, hmm, hsh_r, hkmb, hrb, hi_le⟩
    have hi_m : rf stI < m := by rw [← hmm]; exact hlt
    have hinner := shiftTableInnerLoop_run k t b M hk1 ht1 hb1 h4M hm2 hi_m hh_eq hD_eq hd
      hsh_off hsh hshv ⟨hm, hh, hD, hmm, hsh_r, hkmb, hrb, rfl⟩
    rw [if_pos (by simpa only [rowOk, cellPred] using hrt)] at hinner
    obtain ⟨ks, hks, rf', d', hd', hrun_i, hi', hp_i⟩ := hinner
    refine ⟨ks, hks, maxCap, rf', d', hrun_i,
      ⟨rfl, hd', (hp_i stM (Or.inl rfl)).trans hm,
        (hp_i stH (Or.inr (Or.inl rfl))).trans hh,
        (hp_i stD (Or.inr (Or.inr (Or.inl rfl)))).trans hD,
        (hp_i stMm (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hmm,
        (hp_i stShOff (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hsh_r,
        (hp_i stKmb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hkmb,
        (hp_i stRb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))).trans hrb,
        by omega⟩,
      hi', ((hp_i stMm (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hmm).trans hmm.symm⟩
  have h_halt : ∀ c rf d, Inv c rf d → c ≤ maxCap → rf stI < rf stMm →
      rowOk (rf stI) = false →
      HaltsClean body dataBits M maxCap innerStep ⟨0, c, rf, d⟩ false := by
    intro c rf d hInv _ hlt hrf
    rcases hInv with ⟨rfl, hd, hm, hh, hD, hmm, hsh_r, hkmb, hrb, hi_le⟩
    have hi_m : rf stI < m := by rw [← hmm]; exact hlt
    have hinner := shiftTableInnerLoop_run k t b M hk1 ht1 hb1 h4M hm2 hi_m hh_eq hD_eq hd
      hsh_off hsh hshv ⟨hm, hh, hD, hmm, hsh_r, hkmb, hrb, rfl⟩
    rw [if_neg (by simpa only [rowOk, cellPred] using Bool.eq_false_iff.mp hrf)] at hinner
    obtain ⟨ks, hks, hhalt_i⟩ := hinner
    exact HaltsClean.mono_steps hks hhalt_i
  have hInv0 : Inv maxCap r0 dh :=
    ⟨rfl, hdh, hr0_m, hr0_h, hr0_d, hr0_mm, hr0_sh, hr0_kmb, hr0_rb, Nat.zero_le _⟩
  by_cases hall : tblOk = true
  · rw [hall]
    have hall' : ∀ i : ℕ, r0 stI ≤ i → i < r0 stMm → rowOk i = true := by
      intro i _ hi
      rw [hr0_mm] at hi
      exact (List.all_finRange_iff (fun i : Fin m => rowOk i.val)).mp hall i hi
    obtain ⟨kw, hkw, c', rf', d', hrun_w, hInv', _⟩ :=
      whileLtProg_run_all stI stMm body Inv rowOk h_le h_step m maxCap r0 dh
        (by rw [hr0_mm]; dsimp only [r0]; rw [Function.update_self]; omega) hInv0 le_rfl hall'
    rcases hInv' with ⟨rfl, _⟩
    have hacc : HaltsClean [RegInstr.accept] dataBits M maxCap 0 ⟨0, maxCap, rf', d'⟩ true :=
      ⟨0, le_rfl, ⟨0, maxCap, rf', d'⟩, RunSteps.refl _ le_rfl, Nat.zero_lt_one,
        by simp [stepRegInstr]⟩
    exact ⟨1 + (kw + 0), by linarith only [hkw],
      HaltsClean.seq_right (RunSteps.single hs0 le_rfl) (HaltsClean.seq_right hrun_w hacc)⟩
  · have hall_f : tblOk = false := Bool.eq_false_iff.mpr hall
    rw [hall_f]
    have hex : ∃ i, r0 stI ≤ i ∧ i < r0 stMm ∧ rowOk i = false := by
      dsimp only [tblOk] at hall_f
      rw [List.all_eq_false] at hall_f
      obtain ⟨i, _, hi_f⟩ := hall_f
      refine ⟨i.val, by dsimp only [r0]; rw [Function.update_self]; exact Nat.zero_le _,
        by rw [hr0_mm]; exact i.isLt, Bool.eq_false_iff.mpr hi_f⟩
    have hhalt_w := whileLtProg_halt_any stI stMm body Inv rowOk h_step h_halt m maxCap r0 dh
      (by rw [hr0_mm]; dsimp only [r0]; rw [Function.update_self]; omega) hInv0 le_rfl hex
    exact ⟨1 + (m * (innerStep + 2) + 1), by omega,
      HaltsClean.seq_right (RunSteps.single hs0 le_rfl)
        (HaltsClean.seq_left (b := [RegInstr.accept]) hhalt_w)⟩

theorem shiftTableRegProg_run (k t b M : ℕ) (x : Fin M → Bool) :
    let dataBits : ℕ → Bool := fun idx => if h : idx < M then x ⟨idx, h⟩ else false
    ∃ fuel ≤ shiftTableFuelCoeff k t b * (M + 2) ^ 3,
      execRegExact (shiftTableRegProg k t b) dataBits M (shiftTableMaxCap k t b M) fuel
        ⟨0, 0, fun _ => 0, 0⟩ = some (ShiftTableTest k t b M x) := by
  intro dataBits
  by_cases hzero : k = 0 ∨ t = 0 ∨ b = 0
  · have hprog : shiftTableRegProg k t b = [RegInstr.reject] := by
      simp [shiftTableRegProg, hzero]
    have htest : ShiftTableTest k t b M x = false := by
      rcases hzero with rfl | rfl | rfl <;> simp [ShiftTableTest]
    have hrun : execRegExact ([RegInstr.reject] : List (RegInstr 16)) dataBits M
        (shiftTableMaxCap k t b M) 1 ⟨0, 0, fun _ => 0, 0⟩ = some false := by
      simp [execRegExact, stepRegInstr]
    have hfuel : 1 ≤ shiftTableFuelCoeff k t b * (M + 2) ^ 3 := by
      have hbase : 0 < 2 ^ Nat.clog 2 (2 * (k * b + 2 ^ (k * t)) + 16) + 2 ^ (k * t) +
          k * (2 ^ t + b) + 20 := Nat.add_pos_right _ (by decide)
      have h1 : 1 ≤ shiftTableFuelCoeff k t b := by
        dsimp only [shiftTableFuelCoeff]
        exact Nat.mul_pos (by decide) (Nat.pow_pos hbase)
      exact le_trans h1 (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.add_pos_right _ (by decide))))
    exact ⟨1, hfuel, by rw [hprog, htest]; exact hrun⟩
  · have hk1 : 1 ≤ k := by omega
    have ht1 : 1 ≤ t := by omega
    have hb1 : 1 ≤ b := by omega
    let D := 2 ^ (k * t)
    let L := Nat.clog 2 (2 * (k * b + D) + 16)
    let maxCap := shiftTableMaxCap k t b M
    let h := Nat.clog 2 M
    let m := (M - k * h) / (k * b + D)
    let shOff := k * m * b + m * D
    let U := 2 ^ L + D + k * (2 ^ t + b) + 20
    have hL_U : 2 ^ L ≤ U := by
      dsimp only [U]; linarith only [Nat.zero_le D, Nat.zero_le (k * (2 ^ t + b))]
    have hD_U : D ≤ U := by
      dsimp only [U]; linarith only [Nat.zero_le (2 ^ L), Nat.zero_le (k * (2 ^ t + b))]
    have hkb_U : k * b ≤ U := by
      have : k * b ≤ k * (2 ^ t + b) := Nat.mul_le_mul_left k (Nat.le_add_left _ _)
      dsimp only [U]; linarith only [this, Nat.zero_le (2 ^ L), Nat.zero_le D]
    have hk_U : k ≤ U := le_trans (Nat.le_mul_of_pos_right k hb1) hkb_U
    have hb_U : b ≤ U := le_trans (Nat.le_mul_of_pos_left b hk1) hkb_U
    have hU20 : 20 ≤ U := by
      dsimp only [U]
      linarith only [Nat.zero_le (2 ^ L), Nat.zero_le D, Nat.zero_le (k * (2 ^ t + b))]
    have hU_sq : 1 ≤ U * U := by nlinarith only [hU20]
    have hM2_pos : 2 ≤ M + 2 := by omega
    have hM2_sq : 4 ≤ (M + 2) ^ 2 := by nlinarith only [hM2_pos]
    have hLM_U : 2 ^ L + M + 2 ≤ U * (M + 2) := by
      have h1 : 2 ^ L + M + 2 ≤ (2 ^ L + 1) * (M + 2) := by
        nlinarith only [hM2_pos, Nat.zero_le (2 ^ L)]
      have h2 : 2 ^ L + 1 ≤ U := by
        dsimp only [U]; linarith only [Nat.zero_le D, Nat.zero_le (k * (2 ^ t + b))]
      exact le_trans h1 (Nat.mul_le_mul_right _ h2)
    have hLM_sq : (2 ^ L + M + 2) ^ 2 ≤ U * U * (M + 2) ^ 2 := by
      have := Nat.pow_le_pow_left hLM_U 2
      linarith only [this, show (U * (M + 2)) ^ 2 = U * U * (M + 2) ^ 2 by ring]
    have hM2_cube : 2 * (M + 2) ^ 2 ≤ (M + 2) ^ 3 := by
      have := Nat.mul_le_mul_right ((M + 2) ^ 2) hM2_pos
      linarith only [this, show (M + 2) * (M + 2) ^ 2 = (M + 2) ^ 3 by ring]
    have h44_bound : 44 * (2 ^ L + M + 2) ^ 2 ≤ 22 * (U * U) * (M + 2) ^ 3 := by
      have h1 : 44 * (2 ^ L + M + 2) ^ 2 ≤ 44 * (U * U * (M + 2) ^ 2) :=
        Nat.mul_le_mul_left 44 hLM_sq
      have h2 := Nat.mul_le_mul_left (22 * (U * U)) hM2_cube
      linarith only [h1, h2,
        show 22 * (U * U) * (2 * (M + 2) ^ 2) = 44 * (U * U * (M + 2) ^ 2) by ring]
    have hP_eq : shiftTableRegProg k t b =
        (allocPow2Prog L stT1 stT2 +++ scanLenAlloc4Prog stM +++
          loadConstProg stT1 stT2 4 +++ rejectIfLtProg stM stT1 stT3 +++
          clog2RegProg stM stH stT1 stT2 +++ loadConstProg stD stT1 D +++
          loadConstProg stT1 stT2 k +++ mulRegProg stT3 stT1 stH stT4 stT5 +++
          rejectIfLtProg stM stT3 stT1 +++ [RegInstr.copy stM stT1 1] +++
          subRegProg stT1 stT3 stT2 +++ loadConstProg stT2 stT3 (k * b + D) +++
          divModRegProg stT1 stT2 stMm stT3 stT4 +++ loadConstProg stT1 stT2 2 +++
          rejectIfLtProg stMm stT1 stT3) +++
        ((loadConstProg stT1 stT2 (k * b + D) +++ mulRegProg stShOff stMm stT1 stT2 stT3 +++
          loadConstProg stT1 stT2 (k * b) +++ mulRegProg stKmb stMm stT1 stT2 stT3 +++
          loadConstProg stRb stT1 (b / t) +++ shiftsValidLoop k) +++
        ([RegInstr.clear stI 1] +++
          whileLtProg stI stMm ([RegInstr.clear stA 1] +++
            whileLtProg stA stRb (shiftTableCellCheck k t b) +++ [RegInstr.inc stI 1]) +++
          [RegInstr.accept])) := by
      have hneg : ¬ (k = 0 ∨ t = 0 ∨ b = 0) := hzero
      simp only [shiftTableRegProg, hneg, ↓reduceIte, D, L, appendProg_assoc]
    have hhdr := shiftTableHeader_run k t b M hk1 ht1 hb1 dataBits
    by_cases hcond : 4 ≤ M ∧ k * h ≤ M ∧ 2 ≤ m
    · rw [if_pos hcond] at hhdr
      obtain ⟨khdr, hkhdr, rhdr, hrun_hdr, hrh_m, hrh_h, hrh_d, hrh_mm⟩ := hhdr
      have hprep := shiftTablePrepAndShifts_run k t b M hk1 hb1 hcond.1 (dataBits := dataBits)
        hrh_m hrh_h hrh_d hrh_mm hcond.2.2
      by_cases hsh : (List.finRange k).all (fun j =>
          decide (readBitsSpec dataBits M (shOff + j.val * h) h < m)) = true
      · rw [if_pos hsh] at hprep
        obtain ⟨kprep, hkprep, rprep, dh_p, hdh_p, hrun_p, hp_m, hp_h, hp_d, hp_mm,
          hp_sh, hp_kmb, hp_rb⟩ := hprep
        have hm_le_M : m ≤ M := by
          have hD1 : 1 ≤ D := Nat.one_le_two_pow
          have hkbD1 : 1 ≤ k * b + D := by linarith only [hD1, Nat.zero_le (k * b)]
          have hmul : m * (k * b + D) ≤ M - k * h := Nat.div_mul_le_self (M - k * h) (k * b + D)
          have := Nat.mul_le_mul_left m hkbD1
          linarith only [this, hmul, Nat.sub_le M (k * h)]
        have hsh_le_M : shOff + k * h ≤ M := by
          have hmul : m * (k * b + D) ≤ M - k * h := Nat.div_mul_le_self (M - k * h) (k * b + D)
          have hsh_eq : m * (k * b + D) = shOff := by dsimp only [shOff]; ring
          have hsub : M - k * h + k * h = M := Nat.sub_add_cancel hcond.2.1
          linarith only [hmul, hsh_eq, hsub]
        have hshv : ∀ j < k, readBitsSpec dataBits M (shOff + j * h) h < m := fun j hj =>
          of_decide_eq_true ((List.all_finRange_iff (fun j : Fin k =>
            decide (readBitsSpec dataBits M (shOff + j.val * h) h < m))).mp hsh j hj)
        have houter := shiftTableOuterLoop_run k t b M hk1 ht1 hb1 hcond.1 hcond.2.2 rfl rfl
          hdh_p rfl hsh_le_M hshv ⟨hp_m, hp_h, hp_d, hp_mm, hp_sh, hp_kmb, hp_rb⟩
        obtain ⟨kout, hkout, hhalt_out⟩ := houter
        have hhalt_full := HaltsClean.seq_right hrun_hdr (HaltsClean.seq_right hrun_p hhalt_out)
        rw [← hP_eq] at hhalt_full
        have hbits_eq : (fun idx => if idx < M then dataBits idx else false) =
            (fun idx => if hidx : idx < M then x ⟨idx, hidx⟩ else false) := by
          funext idx; by_cases hidx : idx < M <;> simp [dataBits, hidx]
        have hread_eq : ∀ off len, readBitsSpec dataBits M off len =
            readBigEndian len
              (fun idx => if hidx : idx < M then x ⟨idx, hidx⟩ else false) off := by
          intro off len; unfold readBitsSpec; rw [hbits_eq]
        have htest_eq : ((List.finRange m).all fun i => (List.finRange (b / t)).all fun a =>
            let addr := (List.finRange k).foldl (fun acc j =>
              acc * 2 ^ t + readBitsSpec dataBits M
                ((j.val * m + (i.val + readBitsSpec dataBits M (shOff + j.val * h) h) % m) * b +
                  a.val * t) t) 0
            if _hbit : k * m * b + i.val * D + addr < M then
              dataBits (k * m * b + i.val * D + addr)
            else false) = ShiftTableTest k t b M x := by
          have h4n : ¬ (M < 4 ∨ t = 0 ∨ k = 0 ∨ b = 0) := by omega
          have hm2n : ¬ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)) < 2 := by
            dsimp only [m, h, D] at hcond; omega
          have hsh' : ((List.finRange k).all fun j =>
              decide (readBigEndian h
                (fun idx => if hidx : idx < M then x ⟨idx, hidx⟩ else false)
                (shOff + j.val * h) < m)) = true := by
            simpa only [hread_eq] using hsh
          dsimp only [ShiftTableTest]
          rw [if_neg h4n, if_neg hm2n]
          change _ = (if (!((List.finRange k).all fun j =>
              decide (readBigEndian h
                (fun idx => if hidx : idx < M then x ⟨idx, hidx⟩ else false)
                (shOff + j.val * h) < m))) = true then false
            else (List.finRange m).all fun i => (List.finRange (b / t)).all fun a =>
              let addr := (List.finRange k).foldl (fun acc j =>
                acc * 2 ^ t + readBigEndian t
                  (fun idx => if hidx : idx < M then x ⟨idx, hidx⟩ else false)
                  ((j.val * m + (i.val + readBigEndian h
                    (fun idx => if hidx : idx < M then x ⟨idx, hidx⟩ else false)
                    (shOff + j.val * h)) % m) * b + a.val * t)) 0
              if hbit : k * m * b + i.val * D + addr < M then
                x ⟨k * m * b + i.val * D + addr, hbit⟩
              else false)
          rw [hsh']
          dsimp only [Bool.not_true]
          rw [if_neg (by decide)]
          congr 1; funext i; congr 1; funext a
          simp only [hread_eq]
          split_ifs with hbit
          · simp only [dataBits, dif_pos hbit]
          · rfl
        have hsv_bound : k * (10 * (M + 2) ^ 2 + k * (2 * M + 6) + 20) ≤
            9 * (U * U) * (M + 2) ^ 3 := by
          have hk2M : k * (2 * M + 6) ≤ 3 * k * (M + 2) ^ 2 := by
            have : 2 * M + 6 ≤ 3 * (M + 2) ^ 2 := by nlinarith only [hM2_pos]
            nlinarith only [this]
          have h20 : 20 ≤ 5 * (M + 2) ^ 2 := by nlinarith only [hM2_sq]
          have h1 : 10 * (M + 2) ^ 2 + k * (2 * M + 6) + 20 ≤ (3 * k + 15) * (M + 2) ^ 2 := by
            nlinarith only [hk2M, h20]
          have h2 : k * (3 * k + 15) ≤ 18 * (U * U) := by nlinarith only [hk1, hk_U]
          have h3 : k * ((3 * k + 15) * (M + 2) ^ 2) ≤ 18 * (U * U) * (M + 2) ^ 2 := by
            nlinarith only [h2]
          have h4 : 18 * (U * U) * (M + 2) ^ 2 = 9 * (U * U) * (2 * (M + 2) ^ 2) := by ring
          have h5 : 9 * (U * U) * (2 * (M + 2) ^ 2) ≤ 9 * (U * U) * (M + 2) ^ 3 :=
            Nat.mul_le_mul_left _ hM2_cube
          nlinarith only [h1, h3, h4, h5]
        have hout_bound : m * ((b / t) * ((k * 40 + 16) * (M + 2) ^ 2 + 2) + 5) + 4 ≤
            65 * (U * U) * (M + 2) ^ 3 := by
          have hbt : b / t ≤ b := Nat.div_le_self b t
          have hm_M2 : m ≤ M + 2 := by omega
          have hbk : b * k ≤ U := hkb_U.trans_eq' (Nat.mul_comm k b)
          have h_in : (k * 40 + 16) * (M + 2) ^ 2 + 2 ≤ (40 * k + 18) * (M + 2) ^ 2 := by
            nlinarith only [hM2_sq, Nat.zero_le (k * (M + 2) ^ 2)]
          have h_b : (b / t) * ((k * 40 + 16) * (M + 2) ^ 2 + 2) ≤
              b * ((40 * k + 18) * (M + 2) ^ 2) :=
            Nat.mul_le_mul hbt h_in
          have h_u1 : b * ((40 * k + 18) * (M + 2) ^ 2) =
              (40 * (b * k) + 18 * b) * (M + 2) ^ 2 := by ring
          have h_u2 : 40 * (b * k) + 18 * b ≤ 58 * U := by linarith only [hbk, hb_U]
          have h_u3 : 58 * U ≤ 3 * (U * U) := by nlinarith only [hU20]
          have h_u4 : (b / t) * ((k * 40 + 16) * (M + 2) ^ 2 + 2) ≤ 3 * (U * U) * (M + 2) ^ 2 :=
            le_trans h_b (h_u1 ▸ Nat.mul_le_mul_right _ (le_trans h_u2 h_u3))
          have h_m1 : m * ((b / t) * ((k * 40 + 16) * (M + 2) ^ 2 + 2) + 5) + 4 ≤
              (M + 2) * (3 * (U * U) * (M + 2) ^ 2 + 5) + 4 :=
            Nat.add_le_add_right (Nat.mul_le_mul hm_M2 (Nat.add_le_add_right h_u4 5)) 4
          have h_m2 : (M + 2) * (3 * (U * U) * (M + 2) ^ 2 + 5) + 4 ≤
              3 * (U * U) * (M + 2) ^ 3 + 9 * (M + 2) ^ 3 := by
            have h54 : 5 * (M + 2) + 4 ≤ 9 * (M + 2) ^ 3 := by nlinarith only [hM2_pos, hM2_sq]
            nlinarith only [h54]
          have h_m3 : 9 * (M + 2) ^ 3 ≤ 9 * (U * U) * (M + 2) ^ 3 := by
            nlinarith only [hU_sq, Nat.zero_le ((M + 2) ^ 3)]
          linarith only [h_m1, h_m2, h_m3]
        have hfuel_eq : shiftTableFuelCoeff k t b * (M + 2) ^ 3 =
            100 * (U * U) * (M + 2) ^ 3 := by
          dsimp only [shiftTableFuelCoeff, U, L, D]; ring
        refine ⟨khdr + (kprep + kout) + 1, ?_, ?_⟩
        · rw [hfuel_eq]
          linarith only [hkhdr, hkprep, hkout, h44_bound, hsv_bound, hout_bound]
        · rw [← htest_eq]
          exact hhalt_full.to_execRegExact
      · have hsh_f : (List.finRange k).all (fun j =>
            decide (readBitsSpec dataBits M (shOff + j.val * h) h < m)) = false :=
          Bool.eq_false_iff.mpr hsh
        rw [if_neg hsh] at hprep
        obtain ⟨kprep, hkprep, hhalt_p⟩ := hprep
        have hhalt_full := HaltsClean.seq_right hrun_hdr
          (HaltsClean.seq_left (b := [RegInstr.clear stI 1] +++
            whileLtProg stI stMm ([RegInstr.clear stA 1] +++
              whileLtProg stA stRb (shiftTableCellCheck k t b) +++ [RegInstr.inc stI 1]) +++
            [RegInstr.accept]) hhalt_p)
        rw [← hP_eq] at hhalt_full
        have htest_eq : ShiftTableTest k t b M x = false := by
          have h4n : ¬ (M < 4 ∨ t = 0 ∨ k = 0 ∨ b = 0) := by omega
          have hm2n : ¬ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)) < 2 := by
            dsimp only [m, h, D] at hcond; omega
          have hbits_eq : (fun idx => if idx < M then dataBits idx else false) =
              (fun idx => if hidx : idx < M then x ⟨idx, hidx⟩ else false) := by
            funext idx; by_cases hidx : idx < M <;> simp [dataBits, hidx]
          have hread_eq : ∀ off len, readBitsSpec dataBits M off len =
              readBigEndian len
                (fun idx => if hidx : idx < M then x ⟨idx, hidx⟩ else false) off := by
            intro off len; unfold readBitsSpec; rw [hbits_eq]
          have hsh_f' : ((List.finRange k).all fun j =>
              decide (readBigEndian h
                (fun idx => if hidx : idx < M then x ⟨idx, hidx⟩ else false)
                (shOff + j.val * h) < m)) = false := by
            simpa only [hread_eq] using hsh_f
          dsimp only [ShiftTableTest]
          rw [if_neg h4n, if_neg hm2n]
          change (if (!((List.finRange k).all fun j =>
              decide (readBigEndian h
                (fun idx => if hidx : idx < M then x ⟨idx, hidx⟩ else false)
                (shOff + j.val * h) < m))) = true then false else _) = false
          rw [hsh_f']
          rfl
        have hsv_bound : k * (10 * (M + 2) ^ 2 + k * (2 * M + 6) + 20) ≤
            9 * (U * U) * (M + 2) ^ 3 := by
          have hk2M : k * (2 * M + 6) ≤ 3 * k * (M + 2) ^ 2 := by
            have : 2 * M + 6 ≤ 3 * (M + 2) ^ 2 := by nlinarith only [hM2_pos]
            nlinarith only [this]
          have h20 : 20 ≤ 5 * (M + 2) ^ 2 := by nlinarith only [hM2_sq]
          have h1 : 10 * (M + 2) ^ 2 + k * (2 * M + 6) + 20 ≤ (3 * k + 15) * (M + 2) ^ 2 := by
            nlinarith only [hk2M, h20]
          have h2 : k * (3 * k + 15) ≤ 18 * (U * U) := by nlinarith only [hk1, hk_U]
          have h3 : k * ((3 * k + 15) * (M + 2) ^ 2) ≤ 18 * (U * U) * (M + 2) ^ 2 := by
            nlinarith only [h2]
          have h4 : 18 * (U * U) * (M + 2) ^ 2 = 9 * (U * U) * (2 * (M + 2) ^ 2) := by ring
          have h5 : 9 * (U * U) * (2 * (M + 2) ^ 2) ≤ 9 * (U * U) * (M + 2) ^ 3 :=
            Nat.mul_le_mul_left _ hM2_cube
          nlinarith only [h1, h3, h4, h5]
        have hfuel_eq : shiftTableFuelCoeff k t b * (M + 2) ^ 3 =
            100 * (U * U) * (M + 2) ^ 3 := by
          dsimp only [shiftTableFuelCoeff, U, L, D]; ring
        refine ⟨khdr + kprep + 1, ?_, ?_⟩
        · rw [hfuel_eq]
          have hpos_m : 1 ≤ (U * U) * (M + 2) ^ 3 :=
            Nat.mul_pos hU_sq (by nlinarith only [hM2_sq, hM2_pos])
          linarith only [hkhdr, hkprep, h44_bound, hsv_bound, hpos_m]
        · rw [htest_eq]
          exact hhalt_full.to_execRegExact
    · rw [if_neg hcond] at hhdr
      obtain ⟨khdr, hkhdr, hhalt_hdr⟩ := hhdr
      have hhalt_full := HaltsClean.seq_left (b := (loadConstProg stT1 stT2 (k * b + D) +++
        mulRegProg stShOff stMm stT1 stT2 stT3 +++ loadConstProg stT1 stT2 (k * b) +++
        mulRegProg stKmb stMm stT1 stT2 stT3 +++ loadConstProg stRb stT1 (b / t) +++
        shiftsValidLoop k) +++ ([RegInstr.clear stI 1] +++
          whileLtProg stI stMm ([RegInstr.clear stA 1] +++
            whileLtProg stA stRb (shiftTableCellCheck k t b) +++ [RegInstr.inc stI 1]) +++
          [RegInstr.accept])) hhalt_hdr
      rw [← hP_eq] at hhalt_full
      have htest_eq : ShiftTableTest k t b M x = false := by
        by_cases hM4 : M < 4
        · simp [ShiftTableTest, hM4]
        · have h4M : 4 ≤ M := by omega
          have hm2 : m < 2 := by
            by_cases hkhM : k * h ≤ M
            · omega
            · have : M - k * h = 0 := Nat.sub_eq_zero_of_le (by omega)
              dsimp only [m]; rw [this, Nat.zero_div]; omega
          have h4n : ¬ (M < 4 ∨ t = 0 ∨ k = 0 ∨ b = 0) := by omega
          simp only [ShiftTableTest, h4n, ↓reduceIte]
          rw [if_pos hm2]
      have hfuel_eq : shiftTableFuelCoeff k t b * (M + 2) ^ 3 =
          100 * (U * U) * (M + 2) ^ 3 := by
        dsimp only [shiftTableFuelCoeff, U, L, D]; ring
      refine ⟨khdr + 1, ?_, ?_⟩
      · rw [hfuel_eq]
        have hpos_m : 1 ≤ (U * U) * (M + 2) ^ 3 :=
          Nat.mul_pos hU_sq (by nlinarith only [hM2_sq, hM2_pos])
        linarith only [hkhdr, h44_bound, hpos_m]
      · rw [htest_eq]
        exact hhalt_full.to_execRegExact

/-- Linear coefficient in `M + 2` bounding `stepBound (shiftTableMaxCap k t b M) 16 M`. -/
def shiftTableStepCoeff (k t b : ℕ) : ℕ :=
  let D := 2 ^ (k * t)
  let L := Nat.clog 2 (2 * (k * b + D) + 16)
  384 * 2 ^ L + 385

/-- Explicit threshold `N_part1 k t b` ensuring Program 1 fits in `progPrefixLen N` and runs
inside `T_bound N` in `O((M + 2)^4)` TM steps. -/
def shiftTableN1 (k t b : ℕ) : ℕ :=
  let v := (shiftTableRegProg k t b).length * instrStride 16
  max 4 (max (progTotalBits v ^ 2) (shiftTableFuelCoeff k t b * shiftTableStepCoeff k t b))

theorem shiftTable_prog1_parse (k t b r : ℕ)
    (hr : progTotalBits ((shiftTableRegProg k t b).length * instrStride 16) ≤ r) :
    let v := (shiftTableRegProg k t b).length * instrStride 16
    1 ≤ v ∧
    parseProgHeader (progFromList (r := r) (prog1Prefix k t b)) = some v ∧
    targetState (instrStride 16) (shiftTableRegProg k t b).length 0 = 0 := by
  intro v
  have hlen : 1 ≤ (shiftTableRegProg k t b).length := shiftTableRegProg_nonempty k t b
  have hv : 1 ≤ v := Nat.mul_pos hlen (by decide : 1 ≤ instrStride 16)
  have hparse : parseProgHeader (progFromList (r := r) (prog1Prefix k t b)) = some v := by
    unfold prog1Prefix
    exact parseProgHeader_encodeProg v hv (compileTrans (shiftTableRegProg k t b)) hr
  have htgt : targetState (instrStride 16) (shiftTableRegProg k t b).length 0 = 0 := by
    rw [targetState, if_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hlen), Nat.zero_mul]
  exact ⟨hv, hparse, htgt⟩

/-- Explicit `O((M + 2)^4)` clock and tape bound for `ShiftTableTest k t b` inside `T_bound N`. -/
theorem shiftTable_clock_le_T_bound (k t b N : ℕ) (hN : shiftTableN1 k t b ≤ N) :
    let M := dataLen N
    let v := (shiftTableRegProg k t b).length * instrStride 16
    4 ≤ N ∧ 1 ≤ M ∧ progTotalBits v ≤ progPrefixLen N ∧
    1 + shiftTableMaxCap k t b M * 16 ≤ T_bound N ∧
    shiftTableFuelCoeff k t b * (M + 2) ^ 3 *
        stepBound (shiftTableMaxCap k t b M) 16 M ≤ T_bound N := by
  intro M v
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hNv : progTotalBits v ^ 2 ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNc : shiftTableFuelCoeff k t b * shiftTableStepCoeff k t b ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hsqrtN : Nat.sqrt N ≤ N / 2 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h2 : 2 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr hN4
    exact le_trans (Nat.mul_le_mul_left (Nat.sqrt N) h2) (by simpa [pow_two] using Nat.sqrt_le' N)
  have hM1 : 1 ≤ M := by
    dsimp only [M, dataLen, progPrefixLen]; omega
  have hMN : M ≤ N := Nat.sub_le N (progPrefixLen N)
  have hprog : progTotalBits v ≤ progPrefixLen N := by
    unfold progPrefixLen
    exact Nat.le_sqrt'.mpr (by simpa [pow_two] using hNv)
  have hsb : stepBound (shiftTableMaxCap k t b M) 16 M ≤ shiftTableStepCoeff k t b * (M + 2) := by
    dsimp only [stepBound, shiftTableMaxCap, shiftTableStepCoeff]
    set B := 2 ^ Nat.clog 2 (2 * (k * b + 2 ^ (k * t)) + 16)
    have h1 : 384 * B * 2 + 102 ≤ 384 * B * (M + 2) := by
      have : 1 ≤ B := Nat.one_le_two_pow
      nlinarith only [hM1, this]
    linarith only [h1, Nat.zero_le (B * M)]
  have hcoeff1 : 1 ≤ shiftTableFuelCoeff k t b := by
    have hbase : 0 < 2 ^ Nat.clog 2 (2 * (k * b + 2 ^ (k * t)) + 16) + 2 ^ (k * t) +
        k * (2 ^ t + b) + 20 := Nat.add_pos_right _ (by decide)
    dsimp only [shiftTableFuelCoeff]
    exact Nat.mul_pos (by decide) (Nat.pow_pos hbase)
  have hcap_sb : 1 + shiftTableMaxCap k t b M * 16 ≤ shiftTableStepCoeff k t b * (M + 2) := by
    dsimp only [shiftTableMaxCap, shiftTableStepCoeff]
    set B := 2 ^ Nat.clog 2 (2 * (k * b + 2 ^ (k * t)) + 16)
    have : 1 ≤ B := Nat.one_le_two_pow
    nlinarith only [this, hM1]
  have hM2_pos : 1 ≤ (M + 2) ^ 3 := Nat.pow_pos (by omega)
  have hcap_pow : 1 + shiftTableMaxCap k t b M * 16 ≤
      shiftTableFuelCoeff k t b * shiftTableStepCoeff k t b * (M + 2) ^ 4 := by
    have h1 : shiftTableStepCoeff k t b * (M + 2) ≤
        shiftTableFuelCoeff k t b * shiftTableStepCoeff k t b * ((M + 2) * (M + 2) ^ 3) := by
      calc shiftTableStepCoeff k t b * (M + 2)
          ≤ shiftTableFuelCoeff k t b * shiftTableStepCoeff k t b * (M + 2) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hcoeff1)
        _ ≤ shiftTableFuelCoeff k t b * shiftTableStepCoeff k t b * ((M + 2) * (M + 2) ^ 3) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hM2_pos)
    rw [show (M + 2) * (M + 2) ^ 3 = (M + 2) ^ 4 by ring] at h1
    exact le_trans hcap_sb h1
  have hprod_le : shiftTableFuelCoeff k t b * (M + 2) ^ 3 *
      stepBound (shiftTableMaxCap k t b M) 16 M ≤
      shiftTableFuelCoeff k t b * shiftTableStepCoeff k t b * (M + 2) ^ 4 := by
    calc shiftTableFuelCoeff k t b * (M + 2) ^ 3 *
          stepBound (shiftTableMaxCap k t b M) 16 M
        ≤ shiftTableFuelCoeff k t b * (M + 2) ^ 3 * (shiftTableStepCoeff k t b * (M + 2)) :=
          Nat.mul_le_mul_left _ hsb
      _ = shiftTableFuelCoeff k t b * shiftTableStepCoeff k t b * (M + 2) ^ 4 := by ring
  have hT5 : shiftTableFuelCoeff k t b * shiftTableStepCoeff k t b * (M + 2) ^ 4 ≤
      (N + 2) ^ 5 := by
    have hC_N : shiftTableFuelCoeff k t b * shiftTableStepCoeff k t b ≤ N + 2 := by omega
    have hMN4 : (M + 2) ^ 4 ≤ (N + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    calc shiftTableFuelCoeff k t b * shiftTableStepCoeff k t b * (M + 2) ^ 4
        ≤ (N + 2) * (N + 2) ^ 4 := Nat.mul_le_mul hC_N hMN4
      _ = (N + 2) ^ 5 := by ring
  have hT_bd : (N + 2) ^ 5 ≤ T_bound N := by
    have h5 : 5 ≤ 10000 := by decide
    exact pow_le_pow_right₀ (by omega) h5
  exact ⟨hN4, hM1, hprog, le_trans hcap_pow (le_trans hT5 hT_bd),
    le_trans hprod_le (le_trans hT5 hT_bd)⟩

/-- End-to-end simulation of `ShiftTableTest k t b M` by `runVM` on `prog1Prefix k t b`,
independent of witness contents and length. -/
theorem shiftTable_runVM {r T : ℕ} (k t b M : ℕ) (x : Fin M → Bool)
    (hr : progTotalBits ((shiftTableRegProg k t b).length * instrStride 16) ≤ r)
    (hcap_T : 1 + shiftTableMaxCap k t b M * 16 ≤ T)
    (rem : ℕ)
    (hrem : shiftTableFuelCoeff k t b * (M + 2) ^ 3 *
      stepBound (shiftTableMaxCap k t b M) 16 M ≤ rem)
    (witBits : ℕ → Bool) (wLen : ℕ) :
    let v := (shiftTableRegProg k t b).length * instrStride 16
    let dataBits : ℕ → Bool := fun idx => if h : idx < M then x ⟨idx, h⟩ else false
    runVM (progFromList (r := r) (prog1Prefix k t b)) v dataBits M witBits wLen rem
      (⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩ : VMConfig T) = ShiftTableTest k t b M x := by
  intro v dataBits
  obtain ⟨fuel, hfuel, hex⟩ := shiftTableRegProg_run k t b M x
  have hrem' : fuel * stepBound (shiftTableMaxCap k t b M) 16 M ≤ rem :=
    le_trans (Nat.mul_le_mul_right _ hfuel) hrem
  have hT1 : 1 ≤ T := le_trans (Nat.le_add_right 1 _) hcap_T
  have hrun0 := execRegExact_to_runVM (r := r) (T := T) (R := 16) (by decide)
    (shiftTableRegProg k t b) hr dataBits M (shiftTableMaxCap k t b M) hcap_T fuel
    ⟨0, 0, fun _ => 0, 0⟩ (fun _ => WorkSym.blank) (ShiftTableTest k t b M x)
    (Nat.zero_le _) (Nat.zero_le _) (workTapeInv_zero 16 hT1) hex rem hrem'
  have htgt : targetState (instrStride 16) (shiftTableRegProg k t b).length 0 = 0 := by
    rw [targetState, if_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (shiftTableRegProg_nonempty k t b)),
      Nat.zero_mul]
  rw [htgt] at hrun0
  rw [← hrun0]
  exact runVM_compileTrans_wit_irrel (shiftTableRegProg k t b) hr dataBits M witBits wLen rem
    ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩ rfl

/-- Scope 2 (`ProgramsFitInLProp` Part 1): unconditional polynomial-time simulation of
`ShiftTableTest k t b (dataLen N)` inside `L_NP N` by pinning the `prog1Prefix k t b` header. -/
theorem programsFitInL_part1 (k t b : ℕ) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ s : ℕ,
      ModelTransfer.B2SizeLe (L_NP N) s →
      ModelTransfer.B2SizeLe (ShiftTableTest k t b (dataLen N)) (s + 1) := by
  refine ⟨shiftTableN1 k t b, fun N hN s ⟨C, hCs, hCe⟩ => ?_⟩
  obtain ⟨hN4, hM1, hr, hcap_T, hrem⟩ := shiftTable_clock_le_T_bound k t b N hN
  set r := progPrefixLen N
  set M := dataLen N
  have hrN : r ≤ N := Nat.sqrt_le_self N
  have hMN : r + M = N := by dsimp only [r, M, dataLen]; omega
  let p := prog1Prefix k t b
  let σ : Fin N → Fin M ⊕ Bool := fun i =>
    if h : i.val < r then Sum.inr (p.getD i.val false)
    else Sum.inl ⟨i.val - r, by omega⟩
  refine ⟨ModelTransfer.pinCircuit hM1 C σ, ?_, ?_⟩
  · rw [ModelTransfer.pinCircuit_numGates]
    exact Nat.add_le_add_right hCs 1
  · intro x
    rw [ModelTransfer.pinCircuit_eval, hCe]
    have hparse := (shiftTable_prog1_parse k t b r hr).2.1
    have hver : ∀ w : List Bool, w.length ≤ W_bound N →
        verifierAccepts N (ModelTransfer.pinInput σ x) w = ShiftTableTest k t b M x := by
      intro w hw
      have hN4n : ¬ N < 4 := by omega
      have hwn : ¬ w.length > W_bound N := by omega
      have hprog : (fun i : Fin r =>
          ModelTransfer.pinInput σ x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrN⟩) =
          progFromList (r := r) p := by
        funext i
        simp only [ModelTransfer.pinInput, σ, dif_pos i.isLt, Sum.elim_inr, id_eq, progFromList]
      have hdata : (fun j : ℕ =>
          if hj : r + j < N then ModelTransfer.pinInput σ x ⟨r + j, hj⟩ else false) =
          (fun idx : ℕ => if h : idx < M then x ⟨idx, h⟩ else false) := by
        funext j
        by_cases hj : r + j < N
        · have hjM : j < M := by omega
          have hnr : ¬ r + j < r := by omega
          simp only [dif_pos hj, dif_pos hjM, ModelTransfer.pinInput, σ, dif_neg hnr,
            Sum.elim_inl]
          congr 1; ext; dsimp only; omega
        · have hjM : ¬ j < M := by omega
          simp only [dif_neg hj, dif_neg hjM]
      have hvm := shiftTable_runVM (r := r) (T := T_bound N) k t b M x hr hcap_T (T_bound N)
        hrem (fun j => w.getD j false) w.length
      unfold verifierAccepts
      simp only [hN4n, ↓reduceIte, hwn]
      change (match parseProgHeader (fun i : Fin r =>
          ModelTransfer.pinInput σ x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrN⟩) with
        | none => false
        | some v => runVM _ v _ M (fun j => w.getD j false) w.length (T_bound N)
            ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩) = ShiftTableTest k t b M x
      rw [hprog, hparse, hdata]
      exact hvm
    apply Bool.eq_iff_iff.mpr
    rw [L_NP_eq_true_iff]
    constructor
    · rintro ⟨_, w, hw, hacc⟩
      rwa [hver w hw] at hacc
    · intro hst
      refine ⟨hN4, [], Nat.zero_le _, ?_⟩
      rw [hver [] (Nat.zero_le _)]
      exact hst

/-!
## Part 5: Concrete `Q_k`, 16-Register RAM, Bitonic Sort, `XOR` Masks, `DiagH`, `TransferB`

Implements `proof.md ## T, ## Diag §§1–2, §T4`:
* `qLang`: `Q_k` parity language over bounded-clock `2^k`-step assignments (`§Diag 1`).
* `MemRegion`, `RAMOpcode`, `RAMInstr`, `RAMState`, `stepRAMMicro`: 16-register RAM (`§Diag 2 §M`).
* `ProbeTuple`, `probeKey3`, `bitonicLayerCheck`, `sortedMemCheck`, `diag_bitonic_sort_correct`,
  `diag_bitonic_zero_one`, `diag_bitonic_half_clean`: bitonic-sort checker (`§Diag 2 §R`).
* `diag_xor_masks_cover_all`, `diagXorCommCheck`: `2L - 1` `XOR` mask verifier (`§Diag 2 §P`).
* `diagH`, `transferB`, `prog2Prefix`, `computationLangs`: concrete `Superlinear.ComputationLangs`.
-/

/-- Read a big-endian unsigned natural number from `Fin k → Bool` starting at `off`. -/
def readFinBE {k : ℕ} (x : Fin k → Bool) (len off : ℕ) : ℕ :=
  readBigEndian len (fun i => if hi : i < k then x ⟨i, hi⟩ else false) off

/-- Execute the bounded-clock `Q_k` verifier VM for up to `rem` steps on `k` work cells
(`proof.md §Diag 1`). -/
def qRunVM (v d k : ℕ) (prog : Fin k → Bool) (xData yAssign : ℕ → Bool)
    (rem : ℕ) (cfg : VMConfig k) : Bool :=
  if cfg.state = v then true
  else if cfg.state = v + 1 then false
  else if cfg.state < v then
    match rem with
    | 0 => false
    | rem' + 1 =>
      let l := Nat.clog 2 (k + 2)
      let ds := readEndmarkedTape xData d cfg.dataHead
      let ws := readEndmarkedTape yAssign k cfg.witHead
      let wks :=
        if hk : cfg.workHead < k + 1 then cfg.workTape ⟨cfg.workHead, hk⟩ else WorkSym.blank
      let entIdx := cfg.state * 48 + tapeSymOrd ds * 12 + tapeSymOrd ws * 3 + workSymOrd wks
      let off := 3 * l + entIdx * (8 + l)
      let f : ℕ → Bool := fun idx => if hidx : idx < k then prog ⟨idx, hidx⟩ else false
      match decodeWorkSym (f off) (f (off + 1)),
            decodeTapeMove (f (off + 2)) (f (off + 3)),
            decodeTapeMove (f (off + 4)) (f (off + 5)),
            decodeTapeMove (f (off + 6)) (f (off + 7)) with
      | some ww, some md, some mw, some mk =>
        let ns := readBigEndian l f (off + 8)
        if ns < v + 2 then
          match stepHead cfg.dataHead (d + 1) md,
                stepHead cfg.witHead (k + 1) mw,
                stepHead cfg.workHead k mk with
          | some dh', some wh', some kh' =>
            let wt' :=
              if hk : cfg.workHead < k + 1 then
                Function.update cfg.workTape ⟨cfg.workHead, hk⟩ ww
              else cfg.workTape
            qRunVM v d k prog xData yAssign rem' ⟨ns, dh', wh', kh', wt'⟩
          | _, _, _ => false
        else false
      | _, _, _, _ => false
  else false

/-- Concrete `Q_k` language (`proof.md §Diag 1`): parity of `h`-bit assignments accepting
within `2^k` transitions (`false` when `k < 2` or the input encoding is malformed). -/
def qLang (k : ℕ) (x : Fin k → Bool) : Bool :=
  if k < 2 then false
  else
    let l := Nat.clog 2 (k + 2)
    let v := readFinBE x l 0
    let d := readFinBE x l l
    let h := readFinBE x l (2 * l)
    let hdr := 3 * l + 48 * v * (8 + l)
    let tot := hdr + d
    if 1 ≤ v ∧ v ≤ k ∧ d ≤ k ∧ h ≤ k ∧ tot ≤ k ∧
        (List.finRange k).all (fun i => if tot ≤ i.val then !x i else true) then
      let xData : ℕ → Bool := fun j =>
        if _hj : j < d then if htot : hdr + j < k then x ⟨hdr + j, htot⟩ else false else false
      let cfg0 : VMConfig k := ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩
      (List.finRange (2 ^ h)).foldl (fun acc mask =>
        let yAssign : ℕ → Bool := fun j => if j < h then mask.val.testBit j else false
        Bool.xor acc (qRunVM v d k x xData yAssign (2 ^ k) cfg0)) false
    else false

theorem qLang_lt_two {k : ℕ} (hk : k < 2) (x : Fin k → Bool) : qLang k x = false := by
  simp [qLang, hk]

/-- Four disjoint memory regions of the 16-register RAM (`proof.md §Diag 2 §M`). -/
inductive MemRegion : Type
  | descr
  | work
  | out
  | dummy
  deriving DecidableEq, Repr

/-- Ordinal `0 .. 3` of a RAM memory region (`descr, work, out, dummy`). -/
def memRegionRank : MemRegion → ℕ
  | MemRegion.descr => 0
  | MemRegion.work => 1
  | MemRegion.out => 2
  | MemRegion.dummy => 3

/-- Seventeen instruction opcodes of the 16-register RAM (`proof.md §Diag 2 §M`). -/
inductive RAMOpcode : Type
  | loadImm
  | copy
  | add
  | sub
  | band
  | bxor
  | shl
  | shr
  | ult
  | loadDescr
  | loadWork
  | storeWork
  | storeOut
  | jz
  | choice
  | accept
  | reject
  deriving DecidableEq, Repr

/-- Decoded 5-word RAM instruction `(op, x, y, z, imm)`. -/
structure RAMInstr where
  op : RAMOpcode
  x : Fin 16
  y : Fin 16
  z : Fin 16
  imm : ℕ
  deriving DecidableEq, Repr

/-- Mask a natural number modulo `2^w` (`w`-bit RAM word arithmetic). -/
def ramWordMask (w n : ℕ) : ℕ :=
  n % 2 ^ w

/-- Decode word `opWord` to a `RAMOpcode` (`proof.md §Diag 2 §M` consecutive opcodes `0 .. 16`). -/
def decodeRAMOpcode : ℕ → Option RAMOpcode
  | 0 => some RAMOpcode.loadImm
  | 1 => some RAMOpcode.copy
  | 2 => some RAMOpcode.add
  | 3 => some RAMOpcode.sub
  | 4 => some RAMOpcode.band
  | 5 => some RAMOpcode.bxor
  | 6 => some RAMOpcode.shl
  | 7 => some RAMOpcode.shr
  | 8 => some RAMOpcode.ult
  | 9 => some RAMOpcode.loadDescr
  | 10 => some RAMOpcode.loadWork
  | 11 => some RAMOpcode.storeWork
  | 12 => some RAMOpcode.storeOut
  | 13 => some RAMOpcode.jz
  | 14 => some RAMOpcode.choice
  | 15 => some RAMOpcode.accept
  | 16 => some RAMOpcode.reject
  | _ => none

/-- Probe tuple `(region, addr, chronRow, isWrite, val)` (`proof.md §Diag 2 §R`). -/
structure ProbeTuple where
  reg : MemRegion
  addr : ℕ
  rowNum : ℕ
  isWrite : Bool
  val : ℕ
  deriving DecidableEq, Repr

/-- Lexicographic 3-word sorting key `(region, addr, chronRow)` in `w`-bit precision. -/
def probeKey3 (w : ℕ) (p : ProbeTuple) : ℕ :=
  (memRegionRank p.reg * 2 ^ w + ramWordMask w p.addr) * 2 ^ w + ramWordMask w p.rowNum

/-- Full state of the 16-register RAM during fetch/execute microsteps (`proof.md §Diag 2 §M`). -/
structure RAMState where
  regs : Fin 16 → ℕ
  pc : ℕ
  phase : Fin 6
  buf : Fin 5 → ℕ
  padded : Bool
  halted : Option Bool
  deriving DecidableEq

/-- Initial machine configuration before row `RA` (`proof.md §Diag 2 §M`). -/
def ramInitState : RAMState where
  regs := fun _ => 0
  pc := 0
  phase := 0
  buf := fun _ => 0
  padded := false
  halted := none

/-- One microstep of the 16-register RAM at chronological row `rowNum`, returning the updated
state and the generated `ProbeTuple` (`proof.md §Diag 2 §M`). -/
def stepRAMMicro (w R A u rowNum : ℕ) (choiceBit : Bool) (readVal : ℕ) (st : RAMState) :
    Option (RAMState × ProbeTuple) :=
  if st.padded then
    if st.halted = some true ∧ choiceBit = false then
      some (st, ⟨MemRegion.dummy, 0, rowNum, false, 0⟩)
    else none
  else if st.halted.isSome then none
  else if hph : st.phase.val < 5 then
    let fetchAddr := st.pc + st.phase.val
    if fetchAddr < R * A ∧ choiceBit = false then
      let buf' := Function.update st.buf ⟨st.phase.val, hph⟩ readVal
      let ph' : Fin 6 := ⟨st.phase.val + 1, by omega⟩
      some ({ st with phase := ph', buf := buf' },
        ⟨MemRegion.descr, fetchAddr, rowNum, false, readVal⟩)
    else none
  else
    match decodeRAMOpcode (st.buf 0) with
    | none => none
    | some op =>
      if hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16 then
        let rx : Fin 16 := ⟨st.buf 1, hxyz.1⟩
        let ry : Fin 16 := ⟨st.buf 2, hxyz.2.1⟩
        let rz : Fin 16 := ⟨st.buf 3, hxyz.2.2⟩
        let b := ramWordMask w (st.buf 4)
        let pcNext := st.pc + 5
        let clrBuf : Fin 5 → ℕ := fun _ => 0
        let dummyProbe : ProbeTuple := ⟨MemRegion.dummy, 0, rowNum, false, 0⟩
        let advance (regs' : Fin 16 → ℕ) (pc' : ℕ) (probe : ProbeTuple) :
            Option (RAMState × ProbeTuple) :=
          if pc' < 2 ^ w then
            some (RAMState.mk regs' pc' 0 clrBuf false none, probe)
          else none
        match op with
        | RAMOpcode.loadImm =>
          if choiceBit = false then
            advance (Function.update st.regs rx b) pcNext dummyProbe
          else none
        | RAMOpcode.copy =>
          if choiceBit = false then
            advance (Function.update st.regs rx (st.regs ry)) pcNext dummyProbe
          else none
        | RAMOpcode.add =>
          if choiceBit = false then
            advance (Function.update st.regs rx (ramWordMask w (st.regs ry + st.regs rz)))
              pcNext dummyProbe
          else none
        | RAMOpcode.sub =>
          if choiceBit = false then
            let d := ramWordMask w (st.regs ry + (2 ^ w - ramWordMask w (st.regs rz)))
            advance (Function.update st.regs rx d) pcNext dummyProbe
          else none
        | RAMOpcode.band =>
          if choiceBit = false then
            advance (Function.update st.regs rx (st.regs ry &&& st.regs rz)) pcNext dummyProbe
          else none
        | RAMOpcode.bxor =>
          if choiceBit = false then
            advance (Function.update st.regs rx (st.regs ry ^^^ st.regs rz)) pcNext dummyProbe
          else none
        | RAMOpcode.shl =>
          if choiceBit = false then
            let s := st.regs rz
            let v := if s < w then ramWordMask w (st.regs ry <<< s) else 0
            advance (Function.update st.regs rx v) pcNext dummyProbe
          else none
        | RAMOpcode.shr =>
          if choiceBit = false then
            let s := st.regs rz
            let v := if s < w then ramWordMask w (st.regs ry >>> s) else 0
            advance (Function.update st.regs rx v) pcNext dummyProbe
          else none
        | RAMOpcode.ult =>
          if choiceBit = false then
            let v := if st.regs ry < st.regs rz then 1 else 0
            advance (Function.update st.regs rx v) pcNext dummyProbe
          else none
        | RAMOpcode.loadDescr =>
          let addr := st.regs ry
          if addr < R * A ∧ choiceBit = false then
            advance (Function.update st.regs rx (ramWordMask w readVal)) pcNext
              ⟨MemRegion.descr, addr, rowNum, false, readVal⟩
          else none
        | RAMOpcode.loadWork =>
          let addr := ramWordMask w (st.regs ry)
          if choiceBit = false then
            advance (Function.update st.regs rx (ramWordMask w readVal)) pcNext
              ⟨MemRegion.work, addr, rowNum, false, readVal⟩
          else none
        | RAMOpcode.storeWork =>
          let addr := ramWordMask w (st.regs ry)
          let v := ramWordMask w (st.regs rx)
          if choiceBit = false then
            advance st.regs pcNext ⟨MemRegion.work, addr, rowNum, true, v⟩
          else none
        | RAMOpcode.storeOut =>
          let addr := st.regs ry
          let v := st.regs rx
          if addr < R * u / 16 ∧ v < 2 ∧ choiceBit = false then
            advance st.regs pcNext ⟨MemRegion.out, addr, rowNum, true, v⟩
          else none
        | RAMOpcode.jz =>
          if choiceBit = false then
            let tgt := if st.regs rx = 0 then b else pcNext
            advance st.regs tgt dummyProbe
          else none
        | RAMOpcode.choice =>
          let v := if choiceBit then 1 else 0
          advance (Function.update st.regs rx v) pcNext dummyProbe
        | RAMOpcode.accept =>
          if choiceBit = false then
            some (RAMState.mk (fun _ => 0) 0 0 clrBuf true (some true), dummyProbe)
          else none
        | RAMOpcode.reject => none
      else none

/-- Reused bitonic-sort correctness on `ProbeTuple` 3-word keys (`Compression.bitonic_sort_correct`,
`Compression.bitonic_zero_one_principle`, `Compression.bitonic_half_clean_split`, `§Diag 2 §R`). -/
theorem diag_bitonic_sort_correct {k : ℕ} (w : ℕ) (v : Fin (2 ^ k) → ProbeTuple) :
    Monotone (Compression.bitonicSort (fun i => probeKey3 w (v i))) ∧
    ∃ σ : Equiv.Perm (Fin (2 ^ k)),
      Compression.bitonicSort (fun i => probeKey3 w (v i)) =
        (fun i => probeKey3 w (v i)) ∘ σ :=
  Compression.bitonic_sort_correct (fun i => probeKey3 w (v i))

/-- Reused `0`-`1` principle for `ProbeTuple` bitonic sorting (`§Diag 2 §R`). -/
theorem diag_bitonic_zero_one {k : ℕ} :
    (∀ {α β : Type*} [LinearOrder α] [LinearOrder β] (f : α → β), Monotone f →
      ∀ v : Fin (2 ^ k) → α,
        Compression.bitonicSort (f ∘ v) = f ∘ Compression.bitonicSort v) ∧
    ((∀ b : Fin (2 ^ k) → Bool, Monotone (Compression.bitonicSort b)) →
      ∀ {α : Type*} [LinearOrder α] (v : Fin (2 ^ k) → α),
        Monotone (Compression.bitonicSort v)) :=
  Compression.bitonic_zero_one_principle

/-- Reused half-cleaner cyclic-interval split (`§Diag 2 §R`). -/
theorem diag_bitonic_half_clean {m : ℕ} (hm : 1 ≤ m) (b : Fin (2 * m) → Bool)
    (hb : Compression.IsCyclicInterval b) :
    let L : Fin m → Bool := fun i =>
      min (b ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left m Nat.zero_lt_two)⟩)
        (b ⟨i.val + m, Nat.two_mul m ▸ Nat.add_lt_add_right i.isLt m⟩)
    let U : Fin m → Bool := fun i =>
      max (b ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left m Nat.zero_lt_two)⟩)
        (b ⟨i.val + m, Nat.two_mul m ▸ Nat.add_lt_add_right i.isLt m⟩)
    Compression.IsCyclicInterval L ∧ Compression.IsCyclicInterval U ∧
      (∀ i j : Fin m, L i ≤ U j) ∧
      ((∀ i : Fin m, L i = false) ∨ (∀ i : Fin m, U i = true)) :=
  Compression.bitonic_half_clean_split hm b hb

/-- Compare-exchange output for row `r` at bitonic `(spanBit, strideBit)` on `ProbeTuple`s. -/
def probeCompareExchange (w spanBit strideBit r : ℕ) (vr vm : ProbeTuple) : ProbeTuple :=
  let asc := !r.testBit (spanBit + 1)
  let isLow := !r.testBit strideBit
  let takeMin := isLow == asc
  if takeMin then if probeKey3 w vr ≤ probeKey3 w vm then vr else vm
  else if probeKey3 w vr ≤ probeKey3 w vm then vm else vr

/-- Check one bitonic compare-exchange layer at `(spanBit, strideBit)` on `ProbeTuple`s. -/
def checkProbeLayer (w : ℕ) {L : ℕ} (spanBit strideBit : ℕ) (_h : strideBit < L)
    (vIn vOut : Fin (2 ^ L) → ProbeTuple) : Bool :=
  (List.finRange (2 ^ L)).all fun r =>
    let mate : Fin (2 ^ L) :=
      ⟨r.val ^^^ 2 ^ strideBit,
        Nat.xor_lt_two_pow r.isLt (Nat.pow_lt_pow_right (by decide) _h)⟩
    decide (vOut r = probeCompareExchange w spanBit strideBit r.val (vIn r) (vIn mate))

/-- Single-row sorted memory consistency step (`proof.md §Diag 2 §R`). -/
def sortedMemStepOk (w : ℕ) (hasPrev : Bool) (pPrev : ProbeTuple) (prevCur : ℕ)
    (p : ProbeTuple) (curVal : ℕ) : Bool :=
  let prevVal :=
    if hasPrev then
      if pPrev.reg = p.reg ∧ pPrev.addr = p.addr then prevCur else 0
    else 0
  let keyStrict := if hasPrev then decide (probeKey3 w pPrev < probeKey3 w p) else true
  let memOk :=
    if p.isWrite then decide (curVal = p.val)
    else decide (p.val = prevVal ∧ curVal = prevVal)
  keyStrict && memOk

/-- Adjacent-row sorted memory consistency check (`proof.md §Diag 2 §R`). -/
def sortedMemCheck (w : ℕ) {L : ℕ} (sorted : Fin (2 ^ L) → ProbeTuple)
    (curVal : Fin (2 ^ L) → ℕ) : Bool :=
  (List.finRange (2 ^ L)).all fun r =>
    if h0 : r.val = 0 then sortedMemStepOk w false (sorted r) 0 (sorted r) (curVal r)
    else
      let r0 : Fin (2 ^ L) := ⟨r.val - 1, by omega⟩
      sortedMemStepOk w true (sorted r0) (curVal r0) (sorted r) (curVal r)

/-- Reused `2L - 1` `XOR` communication masks cover every bitonic stride and consecutive-row
carry (`Compression.diag_xor_masks_cover_transitions`, `proof.md §Diag 2 §P`). -/
theorem diag_xor_masks_cover_all {L : ℕ} (hL : 1 ≤ L) :
    (Compression.diagMasks L).card = 2 * L - 1 ∧
    0 ∉ Compression.diagMasks L ∧
    (∀ j : ℕ, j < L → 2 ^ j ∈ Compression.diagMasks L) ∧
    (∀ r : ℕ, r + 1 < 2 ^ L → (r ^^^ (r + 1)) ∈ Compression.diagMasks L) :=
  Compression.diag_xor_masks_cover_transitions hL

/-- Canonical list of the `2L - 1` `XOR` masks in `Compression.diagMasks L`. -/
def diagMaskList (L : ℕ) : List ℕ :=
  (List.range L).map (fun j => 2 ^ j) ++
    (List.range L).tail.map (fun j => 2 ^ (j + 1) - 1)

theorem diagMaskList_length {L : ℕ} (hL : 1 ≤ L) : (diagMaskList L).length = 2 * L - 1 := by
  unfold diagMaskList
  rw [List.length_append, List.length_map, List.length_map, List.length_tail, List.length_range]
  omega

/-- Index of `mask` inside `diagMaskList L` as `Fin (2 * L - 1)` when present. -/
def diagMaskSlot (L mask : ℕ) : Option (Fin (2 * L - 1)) :=
  let idx := (diagMaskList L).idxOf mask
  if h : idx < 2 * L - 1 then some ⟨idx, h⟩ else none

/-- Full bitonic compare-exchange layer schedule `(spanBit, strideBit)` of length
`Compression.bitonicLayerCount L` (`proof.md §Diag 2 §R`). -/
def bitonicSchedule (L : ℕ) : List (ℕ × ℕ) :=
  (List.range L).flatMap fun spanBit =>
    ((List.range (spanBit + 1)).reverse).map fun strideBit => (spanBit, strideBit)

/-- Check local `XOR` communication consistency at processor `procIdx` over `2L - 1` masks
(`proof.md §Diag 2 §P`): both local row copies agree across all `rowWords` words and all
`2L - 1` sends match the local row vector. -/
def diagXorCommCheck {L u rowWords : ℕ} (copy1 copy2 : Fin u → Fin rowWords → ℕ)
    (sends : Fin u → Fin (2 * L - 1) → Fin rowWords → ℕ) : Bool :=
  (List.finRange u).all fun j =>
    (List.finRange rowWords).all (fun d => decide (copy1 j d = copy2 j d)) &&
    (List.finRange (2 * L - 1)).all (fun m =>
      (List.finRange rowWords).all fun d => decide (sends j m d = copy1 j d))

/-- Decode memory region ordinal `0 .. 3`. -/
def decodeMemRegion : ℕ → Option MemRegion
  | 0 => some MemRegion.descr
  | 1 => some MemRegion.work
  | 2 => some MemRegion.out
  | 3 => some MemRegion.dummy
  | _ => none

/-- Decode a 5-word `ProbeTuple` starting at `off` in row vector `vec`. -/
def decodeProbeTuple (vec : ℕ → ℕ) (off : ℕ) : Option ProbeTuple :=
  match decodeMemRegion (vec off) with
  | none => none
  | some reg =>
    let iw := vec (off + 3)
    if iw < 2 then some ⟨reg, vec (off + 1), vec (off + 2), iw == 1, vec (off + 4)⟩
    else none

/-- Decode pre-step `RAMState` from words `0 .. 24` of a row vector, enforcing inactive-field
constraints (`proof.md §Diag 2 §R`). -/
def decodeRAMStateVec (vec : ℕ → ℕ) : Option RAMState :=
  let ph := vec 17
  let pad := vec 23
  let ch := vec 24
  if hph : ph < 6 ∧ pad < 2 ∧ ch < 2 then
    if pad == 1 then
      let zeroRegs := (List.finRange 16).all fun r => decide (vec r.val = 0)
      let zeroBuf := (List.finRange 5).all fun b => decide (vec (18 + b.val) = 0)
      if zeroRegs && zeroBuf && decide (vec 16 = 0 ∧ ph = 0 ∧ ch = 0) then
        some ⟨fun _ => 0, 0, 0, fun _ => 0, true, some true⟩
      else none
    else
      let bufZero := (List.finRange 5).all fun b =>
        if ph ≤ b.val then decide (vec (18 + b.val) = 0) else true
      let choiceOk :=
        if ch == 1 then decide (ph = 5) && decide (decodeRAMOpcode (vec 18) = some RAMOpcode.choice)
        else true
      if bufZero && choiceOk then
        some ⟨fun r => vec r.val, vec 16, ⟨ph, hph.1⟩, fun b => vec (18 + b.val), false, none⟩
      else none
  else none

/-- Computable `⌊M^(1/200)⌋` used as query width `k` inside `diagH` (`proof.md §T`). -/
def natRoot200 (M : ℕ) : ℕ :=
  ((List.range (M + 1)).find? (fun k => decide (M < (k + 1) ^ 200))).getD M

/-- Check whether `n` is a power of two (`∃ e, n = 2^e`). -/
def isPow2Bool (n : ℕ) : Bool :=
  0 < n && decide (2 ^ Nat.clog 2 n = n)

/-- Parse and verify the job sequence from the `u / 16` output bits of processor `i`, padding
each job of length `≤ k` with trailing zeros and evaluating `qOracle k` (`proof.md §Diag 2 §J`).
-/
def checkJobStreamWith (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k : ℕ) (outBits : ℕ → Bool) (totBits pos remFuel : ℕ) : Bool :=
  match remFuel with
  | 0 => pos = totBits
  | rem' + 1 =>
    if pos = totBits then true
    else if pos < totBits then
      if outBits pos = false then
        (List.range (totBits - pos)).all fun d => !outBits (pos + d)
      else if pos + 1 + w ≤ totBits then
        let len := readBigEndian w outBits (pos + 1)
        if len ≤ k ∧ pos + 1 + w + len ≤ totBits then
          let job : Fin k → Bool := fun j =>
            if j.val < len then outBits (pos + 1 + w + j.val) else false
          qOracle k job &&
            checkJobStreamWith qOracle w k outBits totBits (pos + 1 + w + len) rem'
        else false
      else false
    else false

/-- Job stream verifier instantiated with `qLang` (`proof.md §Diag 2 §J`). -/
def checkJobStream (w k : ℕ) (outBits : ℕ → Bool) (totBits pos remFuel : ℕ) : Bool :=
  checkJobStreamWith qLang w k outBits totBits pos remFuel

/-- Concrete diagonalization checker parameterized by `qOracle` (`proof.md §Diag 2 §§M, R, P, J`).
Verifies the `4 * L * u * rowWords` trace (`2` local copies + `2L - 1` `XOR` send/receive slots),
descriptor init (`0..RA-1`), `stepRAMMicro` transitions (`RA..U-U/16-1`) across `r ^^^ (r + 1)`
neighbors, readout rows, `bitonic` compare-exchange layers via `2^strideBit` mates, sorted
adjacent-row memory consistency via `(r - 1) ^^^ r` neighbors, and `u / 16` output jobs. -/
def diagHWithOracle (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (M : ℕ) (y : Fin (M / 2) → Bool) : Bool :=
  let n := M / 2
  if n < 64 then false
  else
    let w := 64 * Nat.clog 2 (n + 2)
    let k := natRoot200 M
    if 4 * w ≤ n then
      let R := readFinBE y w 0
      let A := readFinBE y w w
      let u := readFinBE y w (2 * w)
      let i := readFinBE y w (3 * w)
      if isPow2Bool R && isPow2Bool A && isPow2Bool u &&
          decide (R ≤ n ∧ A ≤ n ∧ u ≤ n ∧ 16 ≤ u ∧ A ≤ u / 16 ∧ i < R) then
        let L := Nat.clog 2 R + Nat.clog 2 u
        let numLayers := Compression.bitonicLayerCount L
        let rowWords := 31 + 5 * numLayers
        let traceWords := 4 * L * u * rowWords
        let hdrBits := (4 + A) * w
        let traceBits := traceWords * w
        let sched := bitonicSchedule L
        if 1 ≤ L ∧ sched.length = numLayers ∧ hdrBits + traceBits ≤ n then
          let padOk := (List.finRange n).all fun idx =>
            if hdrBits + traceBits ≤ idx.val then !y idx else true
          let descrWord : ℕ → ℕ := fun a => readFinBE y w ((4 + a) * w)
          let slotWord : Fin u → ℕ → ℕ → ℕ := fun j slot off =>
            readFinBE y w (hdrBits + ((j.val * (4 * L) + slot) * rowWords + off) * w)
          let copy1 : Fin u → Fin rowWords → ℕ := fun j d => slotWord j 0 d.val
          let copy2 : Fin u → Fin rowWords → ℕ := fun j d => slotWord j 1 d.val
          let sends : Fin u → Fin (2 * L - 1) → Fin rowWords → ℕ := fun j m d =>
            slotWord j (2 + 2 * m.val) d.val
          let recvs : Fin u → Fin (2 * L - 1) → Fin rowWords → ℕ := fun j m d =>
            slotWord j (3 + 2 * m.val) d.val
          let commOk := diagXorCommCheck copy1 copy2 sends
          let U := R * u
          let simEnd := U - U / 16
          let rowsOk := (List.finRange u).all fun j =>
            let r := i + R * j.val
            let v : ℕ → ℕ := fun off => slotWord j 0 off
            let rcvVec : ℕ → ℕ → ℕ := fun mask off =>
              match diagMaskSlot L mask with
              | none => 0
              | some m => if hm : off < rowWords then recvs j m ⟨off, hm⟩ else 0
            let machZero := (List.finRange 25).all fun f => decide (v f.val = 0)
            let ramOk :=
              match decodeProbeTuple v 25 with
              | none => false
              | some p0 =>
                if p0.rowNum ≠ r then false
                else if r < R * A then
                  machZero && decide (p0 = ⟨MemRegion.descr, r, r, true, descrWord (r / R)⟩)
                else if simEnd ≤ r then
                  let outIdx := r - simEnd
                  machZero && decide (p0.reg = MemRegion.out ∧ p0.addr = outIdx ∧
                    p0.isWrite = false ∧ p0.val < 2)
                else
                  match decodeRAMStateVec v with
                  | none => false
                  | some st =>
                    let initOk := if r = R * A then decide (st = ramInitState) else true
                    match stepRAMMicro w R A u r (v 24 == 1) p0.val st with
                    | none => false
                    | some (st', expectedProbe) =>
                      let probeOk := decide (p0 = expectedProbe)
                      let nextOk :=
                        if r + 1 < simEnd then
                          match diagMaskSlot L (r ^^^ (r + 1)) with
                          | none => false
                          | some _ =>
                            match decodeRAMStateVec (rcvVec (r ^^^ (r + 1))) with
                            | none => false
                            | some stNext => decide (stNext = st')
                        else decide (st'.halted = some true)
                      initOk && probeOk && nextOk
            let layerCheck := (List.finRange numLayers).all fun lIdx =>
              let (spanBit, strideBit) := sched.getD lIdx.val (0, 0)
              let mask := 2 ^ strideBit
              match diagMaskSlot L mask,
                    decodeProbeTuple v (25 + 5 * lIdx.val),
                    decodeProbeTuple (rcvVec mask) (25 + 5 * lIdx.val),
                    decodeProbeTuple v (25 + 5 * (lIdx.val + 1)) with
              | some _, some pSelf, some pMate, some pOut =>
                decide (pOut = probeCompareExchange w spanBit strideBit r pSelf pMate)
              | _, _, _, _ => false
            let sortedOk :=
              match decodeProbeTuple v (25 + 5 * numLayers) with
              | none => false
              | some pFinal =>
                let curVal := v (30 + 5 * numLayers)
                if r = 0 then
                  sortedMemStepOk w false pFinal 0 pFinal curVal
                else
                  match diagMaskSlot L ((r - 1) ^^^ r),
                        decodeProbeTuple (rcvVec ((r - 1) ^^^ r)) (25 + 5 * numLayers) with
                  | some _, some pPrev =>
                    let prevCur := rcvVec ((r - 1) ^^^ r) (30 + 5 * numLayers)
                    sortedMemStepOk w true pPrev prevCur pFinal curVal
                  | _, _ => false
            ramOk && layerCheck && sortedOk
          let outBits : ℕ → Bool := fun j =>
            if j < u / 16 then
              let row := u - u / 16 + j
              if hrow : row < u then decide (slotWord ⟨row, hrow⟩ 0 29 % 2 = 1) else false
            else false
          let outOk := checkJobStreamWith qOracle w k outBits (u / 16) 0 (u / 16 + 1)
          padOk && commOk && rowsOk && outOk
        else false
      else false
    else false

/-- Concrete diagonalization language `diagH M : Fin (M / 2) → Bool` (`proof.md §Diag 2`). -/
def diagH (M : ℕ) (y : Fin (M / 2) → Bool) : Bool :=
  diagHWithOracle qLang M y

/-- `T4` witness length bound `(1 + R(M)) * (M + 2)^300` with `R(M) = (M + 2)^100`
(`proof.md §T4`). -/
def transferWitBound (M : ℕ) : ℕ :=
  (1 + (M + 2) ^ 100) * (M + 2) ^ 300

/-- Uniform polynomial verifier clock bound `(M + 2)^1200` for `transferB` (`proof.md §T4`). -/
def transferTimeBound (M : ℕ) : ℕ :=
  (M + 2) ^ 1200

/-- Carryless polynomial multiplication over `F_2` (`proof.md §T1`). -/
def f2PolyMul (a b : ℕ) : ℕ :=
  (List.range (Nat.clog 2 (a + 1))).foldl (fun acc i =>
    if a.testBit i then acc ^^^ (b <<< i) else acc) 0

/-- Remainder of `a` modulo monic degree-`m` polynomial `p` (`p ≥ 2^m`) over `F_2`. -/
def f2PolyMod (a p m : ℕ) : ℕ :=
  (List.range (Nat.clog 2 (a + 1))).reverse.foldl (fun rem i =>
    if m ≤ i ∧ rem.testBit i then rem ^^^ (p <<< (i - m)) else rem) a

/-- Euclidean `gcd` over `F_2[X]` with explicit fuel. -/
def f2PolyGcd (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | fuel + 1 =>
    if b = 0 then a
    else
      let db := Nat.clog 2 (b + 1)
      let degB := if b < 2 ^ db then db - 1 else db
      f2PolyGcd b (f2PolyMod a b degB) fuel

/-- Repeated squaring `(X ^ (2 ^ e)) mod p` over `F_2[X]` (`proof.md §T1`). -/
def f2XTwoPowMod (p m : ℕ) : ℕ → ℕ
  | 0 => f2PolyMod 2 p m
  | e + 1 =>
    let prev := f2XTwoPowMod p m e
    f2PolyMod (f2PolyMul prev prev) p m

/-- Rabin irreducibility test over `F_2` for monic degree-`m` polynomial `p` (`proof.md §T1`). -/
def isIrredF2 (p m : ℕ) : Bool :=
  1 ≤ m && decide (2 ^ m ≤ p ∧ p < 2 ^ (m + 1)) &&
    decide (f2XTwoPowMod p m m = 2) &&
    ((List.range (m / 2)).all fun idx =>
      let d := idx + 1
      if m % d = 0 then
        decide (f2PolyGcd (f2XTwoPowMod p m d ^^^ 2) p (2 * m + 4) = 1)
      else true)

/-- Lexicographically first monic irreducible polynomial of degree `m` over `F_2`
(`proof.md §T1`). -/
def findIrredF2 (m : ℕ) : ℕ :=
  (((List.range (2 ^ m)).find? (fun tail => isIrredF2 (2 ^ m + tail) m)).map
    (2 ^ m + ·)).getD (2 ^ m + 1)

/-- Field multiplication in `F_{2^m} ≅ F_2[X] / (irred)` (`proof.md §T1`). -/
def gfMul (irred m a b : ℕ) : ℕ :=
  f2PolyMod (f2PolyMul a b) irred m

/-- Field power `a ^ e` in `F_{2^m}` (`proof.md §T1`). -/
def gfPow (irred m a : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => gfMul irred m a (gfPow irred m a e)

/-- First polynomial-basis coordinate functional `λ : F_{2^m} → F_2` (`proof.md §T1`). -/
def gfLambda (a : ℕ) : Bool :=
  a % 2 == 1

/-- Evaluate a univariate polynomial `G` over `F_{2^m}` at `t` (`proof.md §T3`). -/
def evalGFPoly (irred m : ℕ) (coeffs : List ℕ) (t : ℕ) : ℕ :=
  coeffs.foldr (fun c acc => (gfMul irred m acc t) ^^^ c) 0

/-- Repeated-squaring loop computing `acc * base ^ e` in `F_{2^m}` (`fuel` bits). -/
def gfPowLoop (irred m : ℕ) (base e acc : ℕ) : ℕ → ℕ
  | 0 => acc
  | bit + 1 =>
    let acc' := if e % 2 = 1 then gfMul irred m acc base else acc
    gfPowLoop irred m (gfMul irred m base base) (e / 2) acc' bit

/-- Multiplicative inverse `a^(2^m - 2)` in `F_{2^m}` (`0 ↦ 0`) in `O(m)` multiplications. -/
def gfInv (irred m a : ℕ) : ℕ :=
  if a = 0 ∨ m = 0 then 0 else gfPowLoop irred m a (2 ^ m - 2) 1 m

/-- Read an `m`-bit field element in little-endian bit order from a `Bool` slice. -/
def readFieldElem (m : ℕ) (f : ℕ → Bool) (off : ℕ) : ℕ :=
  (List.finRange m).foldl
    (fun acc bit => if f (off + bit.val) then acc + 2 ^ bit.val else acc) 0

/-- Pack `(x : Fin b → F_{2^m}, u : F_{2^m})` into `(b + 1) * m` bits (`proof.md §T1`). -/
def packFieldQuery (m b : ℕ) (pt : Fin b → ℕ) (uVal : ℕ) : Fin ((b + 1) * m) → Bool :=
  fun idx =>
    let slot := idx.val / m
    let bit := idx.val % m
    if hslot : slot < b then (pt ⟨slot, hslot⟩).testBit bit else uVal.testBit bit

/-- Unpack `(b + 1) * m` bits back into `(x : Fin b → F_{2^m}, u : F_{2^m})`. -/
def unpackFieldQuery (m b : ℕ) (y : Fin ((b + 1) * m) → Bool) : (Fin b → ℕ) × ℕ :=
  let readSlice : ℕ → ℕ := fun off =>
    (List.finRange m).foldl (fun acc bit =>
      if h : off + bit.val < (b + 1) * m then
        if y ⟨off + bit.val, h⟩ then acc + 2 ^ bit.val else acc
      else acc) 0
  (fun idx => readSlice (idx.val * m), readSlice (b * m))

/-- Deterministic flat `B_2` circuit evaluator for `D`-bit candidate programs (`proof.md §T4`):
reads `(numGates, outWire)` and `numGates` topological gates `(in1, in2, tt4)`, rejecting
malformed encodings or nonzero trailing padding. -/
def evalB2Flat (D hIdx nIn : ℕ) (pBits : ℕ → Bool) (x : Fin nIn → Bool) : Bool :=
  let numGates := readBigEndian hIdx pBits 0
  let outWire := readBigEndian hIdx pBits hIdx
  let hdrBits := 2 * hIdx
  let gateBits := 2 * hIdx + 4
  let totBits := hdrBits + numGates * gateBits
  if totBits ≤ D ∧ outWire < 2 + nIn + numGates then
    let padOk := (List.range (D - totBits)).all fun d => !pBits (totBits + d)
    if padOk then
      let initWires : List Bool :=
        [false, true] ++ (List.finRange nIn).map x
      let (ok, wires) := (List.finRange numGates).foldl
        (fun (acc : Bool × List Bool) g =>
          if !acc.1 then acc
          else
            let off := hdrBits + g.val * gateBits
            let w1 := readBigEndian hIdx pBits off
            let w2 := readBigEndian hIdx pBits (off + hIdx)
            if w1 < 2 + nIn + g.val ∧ w2 < 2 + nIn + g.val then
              let b1 := acc.2.getD w1 false
              let b2 := acc.2.getD w2 false
              let ttIdx := (if b1 then 2 else 0) + (if b2 then 1 else 0)
              let outBit := pBits (off + 2 * hIdx + ttIdx)
              (true, acc.2 ++ [outBit])
            else (false, acc.2))
        (true, initWires)
      if ok then wires.getD outWire false else false
    else false
  else false

/-- Gate entry `(in1, in2, tt00, tt01, tt10, tt11)` for building the `Q_k` step circuit. -/
structure QCircuitGate where
  in1 : ℕ
  in2 : ℕ
  tt00 : Bool
  tt01 : Bool
  tt10 : Bool
  tt11 : Bool

/-- Builder state for combinational `B_2` circuits (`wire 0 = false`, `wire 1 = true`). -/
structure QCircuitBuilder where
  nextWire : ℕ
  gates : List QCircuitGate

def qBuildGate (b : QCircuitBuilder) (w1 w2 : ℕ) (t0 t1 t2 t3 : Bool) :
    QCircuitBuilder × ℕ :=
  (⟨b.nextWire + 1, b.gates ++ [⟨w1, w2, t0, t1, t2, t3⟩]⟩, b.nextWire)

def qBuildNot (b : QCircuitBuilder) (w : ℕ) : QCircuitBuilder × ℕ :=
  qBuildGate b w w true true false false

def qBuildAnd (b : QCircuitBuilder) (w1 w2 : ℕ) : QCircuitBuilder × ℕ :=
  qBuildGate b w1 w2 false false false true

def qBuildOr (b : QCircuitBuilder) (w1 w2 : ℕ) : QCircuitBuilder × ℕ :=
  qBuildGate b w1 w2 false true true true

def qBuildXor (b : QCircuitBuilder) (w1 w2 : ℕ) : QCircuitBuilder × ℕ :=
  qBuildGate b w1 w2 false true true false

def qBuildEq (b : QCircuitBuilder) (w1 w2 : ℕ) : QCircuitBuilder × ℕ :=
  qBuildGate b w1 w2 true false false true

def qBuildMux (b : QCircuitBuilder) (sel w1 w0 : ℕ) : QCircuitBuilder × ℕ :=
  let (b1, ns) := qBuildNot b sel
  let (b2, a1) := qBuildAnd b1 sel w1
  let (b3, a0) := qBuildAnd b2 ns w0
  qBuildOr b3 a1 a0

def qBuildAndList (b : QCircuitBuilder) (ws : List ℕ) : QCircuitBuilder × ℕ :=
  ws.foldl (fun acc w => qBuildAnd acc.1 acc.2 w) (b, 1)

def qBuildOrList (b : QCircuitBuilder) (ws : List ℕ) : QCircuitBuilder × ℕ :=
  ws.foldl (fun acc w => qBuildOr acc.1 acc.2 w) (b, 0)

def qBuildEqVec (b : QCircuitBuilder) (xs ys : List ℕ) : QCircuitBuilder × ℕ :=
  let (b', eqs) := (xs.zip ys).foldl (fun (acc : QCircuitBuilder × List ℕ) p =>
    let (b1, w) := qBuildEq acc.1 p.1 p.2
    (b1, acc.2 ++ [w])) (b, [])
  qBuildAndList b' eqs

def qBuildEqConstBE (b : QCircuitBuilder) (xs : List ℕ) (val : ℕ) : QCircuitBuilder × ℕ :=
  let n := xs.length
  let cs := (List.range n).map fun idx => if val.testBit (n - 1 - idx) then 1 else 0
  qBuildEqVec b xs cs

def qBuildLtVecBE (b : QCircuitBuilder) (xs ys : List ℕ) : QCircuitBuilder × ℕ :=
  let (b', res) := (xs.zip ys).foldl (fun (acc : QCircuitBuilder × ℕ × ℕ) p =>
    let b0 := acc.1
    let eqSoFar := acc.2.1
    let ltSoFar := acc.2.2
    let (b1, nx) := qBuildNot b0 p.1
    let (b2, xLtY) := qBuildAnd b1 nx p.2
    let (b3, addLt) := qBuildAnd b2 eqSoFar xLtY
    let (b4, lt') := qBuildOr b3 ltSoFar addLt
    let (b5, xEqY) := qBuildEq b4 p.1 p.2
    let (b6, eq') := qBuildAnd b5 eqSoFar xEqY
    (b6, eq', lt')) (b, 1, 0)
  (b', res.2)

def qBuildConstVecBE (len val : ℕ) : List ℕ :=
  (List.range len).map fun idx => if val.testBit (len - 1 - idx) then 1 else 0

def qBuildAddVecBE (b : QCircuitBuilder) (xs ys : List ℕ) : QCircuitBuilder × List ℕ :=
  let (b', _, revOut) := (xs.zip ys).reverse.foldl
    (fun (acc : QCircuitBuilder × ℕ × List ℕ) p =>
      let (b0, cIn, rev) := acc
      let (b1, xXy) := qBuildXor b0 p.1 p.2
      let (b2, sumB) := qBuildXor b1 xXy cIn
      let (b3, ab) := qBuildAnd b2 p.1 p.2
      let (b4, ac) := qBuildAnd b3 p.1 cIn
      let (b5, bc) := qBuildAnd b4 p.2 cIn
      let (b6, abAc) := qBuildOr b5 ab ac
      let (b7, cOut) := qBuildOr b6 abAc bc
      (b7, cOut, rev ++ [sumB])) (b, 0, [])
  (b', revOut.reverse)

def qBuildSubVecBE (b : QCircuitBuilder) (xs ys : List ℕ) : QCircuitBuilder × List ℕ :=
  let (b1, negYs) := ys.foldl (fun (acc : QCircuitBuilder × List ℕ) y =>
    let (bi, ny) := qBuildNot acc.1 y
    (bi, acc.2 ++ [ny])) (b, [])
  let (b2, _, revOut) := (xs.zip negYs).reverse.foldl
    (fun (acc : QCircuitBuilder × ℕ × List ℕ) p =>
      let (b0, cIn, rev) := acc
      let (b1, xXy) := qBuildXor b0 p.1 p.2
      let (b2, sumB) := qBuildXor b1 xXy cIn
      let (b3, ab) := qBuildAnd b2 p.1 p.2
      let (b4, ac) := qBuildAnd b3 p.1 cIn
      let (b5, bc) := qBuildAnd b4 p.2 cIn
      let (b6, abAc) := qBuildOr b5 ab ac
      let (b7, cOut) := qBuildOr b6 abAc bc
      (b7, cOut, rev ++ [sumB])) (b1, 1, [])
  (b2, revOut.reverse)

def qBuildAddConstBE (b : QCircuitBuilder) (xs : List ℕ) (c : ℕ) :
    QCircuitBuilder × List ℕ :=
  qBuildAddVecBE b xs (qBuildConstVecBE xs.length c)

def qBuildMulConstBE (b : QCircuitBuilder) (xs : List ℕ) (c : ℕ) :
    QCircuitBuilder × List ℕ :=
  let n := xs.length
  let zeroVec := List.replicate n 0
  (List.range n).foldl (fun (acc : QCircuitBuilder × List ℕ) bit =>
    if c.testBit bit then
      let shifted := xs.drop bit ++ List.replicate (min bit n) 0
      qBuildAddVecBE acc.1 acc.2 shifted
    else acc) (b, zeroVec)

def qBuildSelectFromArray (b : QCircuitBuilder) (idxBits : List ℕ) (arr : List ℕ) :
    QCircuitBuilder × ℕ :=
  let (b', hits) := arr.zipIdx.foldl (fun (acc : QCircuitBuilder × List ℕ) (vw, idx) =>
    let (b1, eqI) := qBuildEqConstBE acc.1 idxBits idx
    let (b2, hit) := qBuildAnd b1 eqI vw
    (b2, acc.2 ++ [hit])) (b, [])
  qBuildOrList b' hits

/-- Build the `O(k^2)`-gate `B_2` circuit for `Q_k` single-step transitions and halting
(`proof.md §§Diag 1, T5`) over the `lHalf = 2 * k + 3 * cfgBits` wires
`[job(k) | yAssign(k) | u(cfgBits) | v(cfgBits) | w(cfgBits)]`. -/
def buildQStepCircuit (k : ℕ) : List QCircuitGate × ℕ :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 2 * (k + 1) + (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let b0 : QCircuitBuilder := ⟨2 + lHalf, []⟩
  let jobW : ℕ → ℕ := fun i => 2 + i
  let yW : ℕ → ℕ := fun i => 2 + k + i
  let uBase := 2 + 2 * k
  let vBase := 2 + 2 * k + cfgBits
  let jobSlice := (List.range k).map jobW
  let uSlice := (List.range cfgBits).map fun i => uBase + i
  let vSlice := (List.range cfgBits).map fun i => vBase + i
  let vProg := (List.range lQ).map jobW
  let dLen := (List.range lQ).map fun i => jobW (lQ + i)
  let hLen := (List.range lQ).map fun i => jobW (2 * lQ + i)
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let padBE : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let vProgW := padBE vProg
  let dLenW := padBE dLen
  let hLenW := padBE hLen
  let kVec := qBuildConstVecBE bw k
  let oneVec := qBuildConstVecBE bw 1
  let (b1, kGe2) := if k < 2 then (b0, 0) else (b0, 1)
  let (b2, vPos) := qBuildLtVecBE b1 (qBuildConstVecBE bw 0) vProgW
  let (b3, vLeK) := qBuildLtVecBE b2 vProgW (qBuildConstVecBE bw (k + 1))
  let (b4, dLeK) := qBuildLtVecBE b3 dLenW (qBuildConstVecBE bw (k + 1))
  let (b5, hLeK) := qBuildLtVecBE b4 hLenW (qBuildConstVecBE bw (k + 1))
  let (b6, v48) := qBuildMulConstBE b5 vProgW (48 * (8 + lQ))
  let (b7, hdrW) := qBuildAddConstBE b6 v48 (3 * lQ)
  let (b8, totW) := qBuildAddVecBE b7 hdrW dLenW
  let (b9, totLeK) := qBuildLtVecBE b8 totW (qBuildConstVecBE bw (k + 1))
  let (b10, padOk) := (List.range k).foldl (fun (acc : QCircuitBuilder × ℕ) i =>
    let (bi, iGeTot) := qBuildLtVecBE acc.1 totW (qBuildConstVecBE bw (i + 1))
    let (bi2, nj) := qBuildNot bi (jobW i)
    let (bi3, niGe) := qBuildNot bi2 iGeTot
    let (bi4, okI) := qBuildOr bi3 niGe nj
    let (bi5, okAll) := qBuildAnd bi4 acc.2 okI
    (bi5, okAll)) (b9, 1)
  let (b11, yMaskOk) := (List.range k).foldl (fun (acc : QCircuitBuilder × ℕ) j =>
    let (bi, jGeH) := qBuildLtVecBE acc.1 hLenW (qBuildConstVecBE bw (j + 1))
    let (bi2, ny) := qBuildNot bi (yW j)
    let (bi3, njGe) := qBuildNot bi2 jGeH
    let (bi4, okJ) := qBuildOr bi3 njGe ny
    let (bi5, okAll) := qBuildAnd bi4 acc.2 okJ
    (bi5, okAll)) (b10, 1)
  let (b12, hdrOk) := qBuildAndList b11 [kGe2, vPos, vLeK, dLeK, hLeK, totLeK, padOk, yMaskOk]
  let uHalt := uSlice.getD 0 0
  let uSt := (List.range lQ).map fun i => uSlice.getD (1 + i) 0
  let uDH := (List.range lQ).map fun i => uSlice.getD (1 + lQ + i) 0
  let uWH := (List.range lQ).map fun i => uSlice.getD (1 + 2 * lQ + i) 0
  let uKH := (List.range lQ).map fun i => uSlice.getD (1 + 3 * lQ + i) 0
  let uWt : ℕ → ℕ := fun idx => uSlice.getD (1 + 4 * lQ + idx) 0
  let uClkOff := 1 + 4 * lQ + 2 * (k + 1)
  let uClk := (List.range (k + 1)).map fun i => uSlice.getD (uClkOff + i) 0
  let vHalt := vSlice.getD 0 0
  let vSt := (List.range lQ).map fun i => vSlice.getD (1 + i) 0
  let vDH := (List.range lQ).map fun i => vSlice.getD (1 + lQ + i) 0
  let vWH := (List.range lQ).map fun i => vSlice.getD (1 + 2 * lQ + i) 0
  let vKH := (List.range lQ).map fun i => vSlice.getD (1 + 3 * lQ + i) 0
  let vWt : ℕ → ℕ := fun idx => vSlice.getD (1 + 4 * lQ + idx) 0
  let vClk := (List.range (k + 1)).map fun i => vSlice.getD (uClkOff + i) 0
  let cfgSinkVec := [1] ++ List.replicate (cfgBits - 1) 0
  let (b13, vIsSink) := qBuildEqVec b12 vSlice cfgSinkVec
  let (b14, uStEqV) := qBuildEqVec b13 uSt vProg
  let (b14a, nuClk0) := qBuildNot b14 (uClk.getD 0 0)
  let (b14b, uClkLowZero) := qBuildEqConstBE b14a (uClk.drop 1) 0
  let (b14c, uClkLePow) := qBuildOr b14b nuClk0 uClkLowZero
  let (b14d, uAccOk) := qBuildAnd b14c uStEqV uClkLePow
  let (b15, isAcceptLike) := qBuildOr b14d uHalt uAccOk
  let (b16, acceptStepOk) := qBuildAnd b15 isAcceptLike vIsSink
  let uStW := padBE uSt
  let uDHW := padBE uDH
  let uWHW := padBE uWH
  let uKHW := padBE uKH
  let (b17, uStLtV) := qBuildLtVecBE b16 uStW vProgW
  let (b18, nuHalt) := qBuildNot b17 uHalt
  let (b19, nvHalt) := qBuildNot b18 vHalt
  let (b20, canStep) := qBuildAndList b19 [nuHalt, nvHalt, uStLtV]
  let readTape : QCircuitBuilder → List ℕ → List ℕ → (ℕ → ℕ) → QCircuitBuilder × ℕ × ℕ :=
    fun bi posW lenW tapeAt =>
      let (bi1, pos0) := qBuildEqConstBE bi posW 0
      let (bi2, posLeLen) := qBuildLtVecBE bi1 posW lenW
      let (bi3, notPos0) := qBuildNot bi2 pos0
      let (bi4, inBody) := qBuildAnd bi3 notPos0 posLeLen
      let (bi5, posM1) := qBuildSubVecBE bi4 posW oneVec
      let (bi6, bitAt) := tapeAt 0 |> fun _ =>
        let ws := (List.range k).map tapeAt
        qBuildSelectFromArray bi5 posM1 ws
      let (bi7, isRight) := qBuildNot bi6 posLeLen
      let (bi8, symHi) := qBuildOr bi7 isRight (0)
      let (bi9, bodyBit0) := qBuildAnd bi8 inBody bitAt
      let (bi10, nBitAt) := qBuildNot bi9 bitAt
      let (bi11, bodyBit1) := qBuildAnd bi10 inBody nBitAt
      let (bi12, s0) := qBuildOr bi11 isRight bodyBit0
      let (bi13, s1) := qBuildOr bi12 isRight bodyBit1
      let _ := symHi
      (bi13, s0, s1)
  let (b21, dPos0) := qBuildEqConstBE b20 uDHW 0
  let (b22, ndPos0) := qBuildNot b21 dPos0
  let (b23, dLe) := qBuildLtVecBE b22 uDHW dLenW
  let (b24, dEq) := qBuildEqVec b23 uDHW dLenW
  let (b25, dLeEq) := qBuildOr b24 dLe dEq
  let (b26, dInBody) := qBuildAnd b25 ndPos0 dLeEq
  let (b27, dSub1) := qBuildSubVecBE b26 uDHW oneVec
  let (b28, dIdx) := qBuildAddVecBE b27 hdrW dSub1
  let (b29, dBit) := qBuildSelectFromArray b28 dIdx jobSlice
  let (b30, ndBit) := qBuildNot b29 dBit
  let (b31, ndLeEq) := qBuildNot b30 dLeEq
  let (b32, dBody1) := qBuildAnd b31 dInBody dBit
  let (b33, dBody0) := qBuildAnd b32 dInBody ndBit
  let (b34, dsHi) := qBuildOr b33 ndLeEq dBody1
  let (b35, dsLo) := qBuildOr b34 ndLeEq dBody0
  let (b36, wPos0) := qBuildEqConstBE b35 uWHW 0
  let (b37, nwPos0) := qBuildNot b36 wPos0
  let (b38, wLe) := qBuildLtVecBE b37 uWHW kVec
  let (b39, wEq) := qBuildEqVec b38 uWHW kVec
  let (b40, wLeEq) := qBuildOr b39 wLe wEq
  let (b41, wInBody) := qBuildAnd b40 nwPos0 wLeEq
  let (b42, wSub1) := qBuildSubVecBE b41 uWHW oneVec
  let yVec := (List.range k).map yW
  let (b43, wBit) := qBuildSelectFromArray b42 wSub1 yVec
  let (b44, nwBit) := qBuildNot b43 wBit
  let (b45, nwLeEq) := qBuildNot b44 wLeEq
  let (b46, wBody1) := qBuildAnd b45 wInBody wBit
  let (b47, wBody0) := qBuildAnd b46 wInBody nwBit
  let (b48, wsHi) := qBuildOr b47 nwLeEq wBody1
  let (b49, wsLo) := qBuildOr b48 nwLeEq wBody0
  let _ := readTape
  let wtHiArr := (List.range (k + 1)).map fun c => uWt (2 * c)
  let wtLoArr := (List.range (k + 1)).map fun c => uWt (2 * c + 1)
  let (b50, wksHi) := qBuildSelectFromArray b49 uKHW wtHiArr
  let (b51, wksLo) := qBuildSelectFromArray b50 uKHW wtLoArr
  let (b52, wkValid1) := qBuildAnd b51 wksHi wksLo
  let (b53, wkValid) := qBuildNot b52 wkValid1
  let (b54, st48) := qBuildMulConstBE b53 uStW 48
  let dsVec := List.replicate (bw - 2) 0 ++ [dsHi, dsLo]
  let wsVec := List.replicate (bw - 2) 0 ++ [wsHi, wsLo]
  let (b55, ds12) := qBuildMulConstBE b54 dsVec 12
  let (b56, ws3) := qBuildMulConstBE b55 wsVec 3
  let wksVec := List.replicate (bw - 2) 0 ++ [wksHi, wksLo]
  let (b57, e1) := qBuildAddVecBE b56 st48 ds12
  let (b58, e2) := qBuildAddVecBE b57 e1 ws3
  let (b59, entIdx) := qBuildAddVecBE b58 e2 wksVec
  let (b60, entMul) := qBuildMulConstBE b59 entIdx (8 + lQ)
  let (b61, entOff) := qBuildAddConstBE b60 entMul (3 * lQ)
  let (b62, entBits) := (List.range (8 + lQ)).foldl (fun (acc : QCircuitBuilder × List ℕ) j =>
    let (bi, offJ) := qBuildAddConstBE acc.1 entOff j
    let (bi2, bitJ) := qBuildSelectFromArray bi offJ jobSlice
    (bi2, acc.2 ++ [bitJ])) (b61, [])
  let ww0 := entBits.getD 0 0
  let ww1 := entBits.getD 1 0
  let md0 := entBits.getD 2 0
  let md1 := entBits.getD 3 0
  let mw0 := entBits.getD 4 0
  let mw1 := entBits.getD 5 0
  let mk0 := entBits.getD 6 0
  let mk1 := entBits.getD 7 0
  let nsSlice := (List.range lQ).map fun i => entBits.getD (8 + i) 0
  let notBoth : QCircuitBuilder → ℕ → ℕ → QCircuitBuilder × ℕ := fun bi x y =>
    let (bi1, xy) := qBuildAnd bi x y
    qBuildNot bi1 xy
  let (b63, wwOk) := notBoth b62 ww0 ww1
  let (b64, mdOk) := notBoth b63 md0 md1
  let (b65, mwOk) := notBoth b64 mw0 mw1
  let (b66, mkOk) := notBoth b65 mk0 mk1
  let (b67, vp2) := qBuildAddConstBE b66 vProgW 2
  let (b68, nsOk) := qBuildLtVecBE b67 (padBE nsSlice) vp2
  let (b69, vStOk) := qBuildEqVec b68 vSt nsSlice
  let stepHeadCheck : QCircuitBuilder → List ℕ → List ℕ → List ℕ → ℕ → ℕ →
      QCircuitBuilder × ℕ := fun bi posW maxW nextW m0 m1 =>
    let (bi1, nm0) := qBuildNot bi m0
    let (bi2, nm1) := qBuildNot bi1 m1
    let (bi3, isLeft) := qBuildAnd bi2 nm0 nm1
    let (bi4, isStay) := qBuildAnd bi3 nm0 m1
    let (bi5, isRight) := qBuildAnd bi4 m0 nm1
    let (bi6, posGt0) := qBuildLtVecBE bi5 (qBuildConstVecBE bw 0) posW
    let (bi7, posLtMax) := qBuildLtVecBE bi6 posW maxW
    let (bi8, pM1) := qBuildSubVecBE bi7 posW oneVec
    let (bi9, pP1) := qBuildAddVecBE bi8 posW oneVec
    let (bi10, eqPM1) := qBuildEqVec bi9 nextW pM1
    let (bi11, eqStay) := qBuildEqVec bi10 nextW posW
    let (bi12, eqPP1) := qBuildEqVec bi11 nextW pP1
    let (bi13, okL) := qBuildAndList bi12 [isLeft, posGt0, eqPM1]
    let (bi14, okS) := qBuildAnd bi13 isStay eqStay
    let (bi15, okR) := qBuildAndList bi14 [isRight, posLtMax, eqPP1]
    let (bi16, okLS) := qBuildOr bi15 okL okS
    qBuildOr bi16 okLS okR
  let (b70, dMax) := qBuildAddConstBE b69 dLenW 1
  let (b71, dhOk) := stepHeadCheck b70 uDHW dMax (padBE vDH) md0 md1
  let (b72, whOk) := stepHeadCheck b71 uWHW (qBuildConstVecBE bw (k + 1)) (padBE vWH) mw0 mw1
  let (b73, khOk) := stepHeadCheck b72 uKHW kVec (padBE vKH) mk0 mk1
  let (b74, wtOk) := (List.range (k + 1)).foldl (fun (acc : QCircuitBuilder × ℕ) c =>
    let (bi1, atKh) := qBuildEqConstBE acc.1 uKHW c
    let (bi2, expHi) := qBuildMux bi1 atKh ww0 (uWt (2 * c))
    let (bi3, expLo) := qBuildMux bi2 atKh ww1 (uWt (2 * c + 1))
    let (bi4, okHi) := qBuildEq bi3 (vWt (2 * c)) expHi
    let (bi5, okLo) := qBuildEq bi4 (vWt (2 * c + 1)) expLo
    let (bi6, okC) := qBuildAnd bi5 okHi okLo
    let (bi7, okAll) := qBuildAnd bi6 acc.2 okC
    (bi7, okAll)) (b73, 1)
  let (b74a, uClkP1) := qBuildAddConstBE b74 uClk 1
  let (b74b, vClkEq) := qBuildEqVec b74a vClk uClkP1
  let (b74c, clkStepOk) := qBuildAnd b74b nuClk0 vClkEq
  let (b75, realStepOk) := qBuildAndList b74c
    [canStep, clkStepOk, wkValid, wwOk, mdOk, mwOk, mkOk, nsOk, vStOk, dhOk, whOk, khOk, wtOk]
  let (b76, stepOrAccept) := qBuildOr b75 acceptStepOk realStepOk
  let (b77, outW) := qBuildAnd b76 hdrOk stepOrAccept
  (b77.gates, outW)

/-- Multilinear `T5` stage operator (`proof.md §T5`). Every stage makes `≤ 2` queries strictly
to earlier stages and preserves multilinearity over `F_{2^m}`. -/
inductive T5StageOp : Type
  | constBool (val : Bool)
  | inputVar (idx : ℕ)
  | bivar (j1 j2 : ℕ) (tt00 tt01 tt10 tt11 : Bool)
  | coordFold (jPrev i lHalf : ℕ)
  | rebind (jPrev : ℕ) (mapIdx : List ℕ)
  | project (jPrev varIdx : ℕ) (val : Bool)
  | xorElim (jPrev varIdx : ℕ)

def opUsesQ1 : T5StageOp → Bool
  | T5StageOp.constBool _ => false
  | T5StageOp.inputVar _ => false
  | _ => true

def opUsesQ2 : T5StageOp → Bool
  | T5StageOp.bivar _ _ _ _ _ _ => true
  | T5StageOp.coordFold _ _ _ => true
  | T5StageOp.xorElim _ _ => true
  | _ => false

/-- Compute the `≤ 2` earlier-stage queries `(j1, qAddr1)` and `(j2, qAddr2)` for a `T5` stage
operator on field point `x : Fin b → ℕ`. -/
def t5StageQueries (b : ℕ) (op : T5StageOp) (x : Fin b → ℕ) :
    (ℕ × (Fin b → ℕ)) × (ℕ × (Fin b → ℕ)) :=
  let lHalf := b / 2
  match op with
  | T5StageOp.constBool _ => ((0, x), (0, x))
  | T5StageOp.inputVar _ => ((0, x), (0, x))
  | T5StageOp.bivar j1 j2 _ _ _ _ =>
    let xLeft : Fin b → ℕ := fun idx => if idx.val < lHalf then x idx else 0
    let xRight : Fin b → ℕ := fun idx =>
      if idx.val < lHalf then
        if h2 : idx.val + lHalf < b then x ⟨idx.val + lHalf, h2⟩ else 0
      else 0
    ((j1, xLeft), (j2, xRight))
  | T5StageOp.coordFold jPrev i lH =>
    let q0 : Fin b → ℕ := fun idx => if idx.val = i ∨ idx.val = lH + i then 0 else x idx
    let q1 : Fin b → ℕ := fun idx => if idx.val = i ∨ idx.val = lH + i then 1 else x idx
    ((jPrev, q0), (jPrev, q1))
  | T5StageOp.rebind jPrev mapIdx =>
    let q : Fin b → ℕ := fun idx =>
      let src := mapIdx.getD idx.val idx.val
      if h : src < b then x ⟨src, h⟩ else 0
    ((jPrev, q), (jPrev, x))
  | T5StageOp.project jPrev varIdx val =>
    let q : Fin b → ℕ := fun idx =>
      if idx.val = varIdx then (if val then 1 else 0) else x idx
    ((jPrev, q), (jPrev, x))
  | T5StageOp.xorElim jPrev varIdx =>
    let q0 : Fin b → ℕ := fun idx => if idx.val = varIdx then 0 else x idx
    let q1 : Fin b → ℕ := fun idx => if idx.val = varIdx then 1 else x idx
    ((jPrev, q0), (jPrev, q1))

/-- Evaluate a `T5` stage operator over `F_{2^m}` given earlier-stage replies
`(qReply1, qReply2)` (`proof.md §§T1, T5`). -/
def evalT5StageRule (irred m b : ℕ) (op : T5StageOp) (x : Fin b → ℕ)
    (qReply1 qReply2 : ℕ) : ℕ :=
  match op with
  | T5StageOp.constBool val => if val then 1 else 0
  | T5StageOp.inputVar idx => if h : idx < b then x ⟨idx, h⟩ else 0
  | T5StageOp.bivar _ _ tt00 tt01 tt10 tt11 =>
    let n1 := 1 ^^^ qReply1
    let n2 := 1 ^^^ qReply2
    let t00 := if tt00 then gfMul irred m n1 n2 else 0
    let t01 := if tt01 then gfMul irred m n1 qReply2 else 0
    let t10 := if tt10 then gfMul irred m qReply1 n2 else 0
    let t11 := if tt11 then gfMul irred m qReply1 qReply2 else 0
    t00 ^^^ t01 ^^^ t10 ^^^ t11
  | T5StageOp.coordFold _ i _ =>
    let xi := if h : i < b then x ⟨i, h⟩ else 0
    gfMul irred m (1 ^^^ xi) qReply1 ^^^ gfMul irred m xi qReply2
  | T5StageOp.rebind _ _ => qReply1
  | T5StageOp.project _ _ _ => qReply1
  | T5StageOp.xorElim _ _ => qReply1 ^^^ qReply2

/-- Compile the full `T5` stage schedule for `Q_k`:
1. `buildQStepCircuit k` via `bivar` + `lHalf` `coordFold` steps (`Reach_0`).
2. `k + 1` reachability-squaring rounds with `rebind`, `bivar(AND)` + `coordFold`, and `cfgBits`
   `OR`-eliminations (`project` + `bivar(OR)` + `coordFold`).
3. Endpoint binding (`u := cfg0`, `v := cfgSink`).
4. `k` assignment `xorElim` steps yielding `qLang k job` at stage `J - 1`. -/
def t5Schedule (k : ℕ) : List T5StageOp :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 2 * (k + 1) + (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let b := 2 * lHalf
  let (stepGates, outWire) := buildQStepCircuit k
  let baseOps : List T5StageOp :=
    [T5StageOp.constBool false, T5StageOp.constBool true] ++
      (List.range lHalf).map T5StageOp.inputVar
  let emitFoldedBivar : List T5StageOp → ℕ → ℕ → Bool → Bool → Bool → Bool →
      List T5StageOp × ℕ := fun ops j1 j2 t0 t1 t2 t3 =>
    let ops1 := ops ++ [T5StageOp.bivar j1 j2 t0 t1 t2 t3]
    let ops2 := (List.range lHalf).foldl
      (fun cur i => cur ++ [T5StageOp.coordFold (cur.length - 1) i lHalf]) ops1
    (ops2, ops2.length - 1)
  let wireStage : ℕ → ℕ := fun w =>
    if w < 2 + lHalf then w
    else (2 + lHalf) + (w - (2 + lHalf) + 1) * (1 + lHalf) - 1
  let opsAfterGates := stepGates.foldl (fun (ops : List T5StageOp) g =>
    (emitFoldedBivar ops (wireStage g.in1) (wireStage g.in2)
      g.tt00 g.tt01 g.tt10 g.tt11).1) baseOps
  let reach0 := wireStage outWire
  let uStart := 2 * k
  let vStart := 2 * k + cfgBits
  let wStart := 2 * k + 2 * cfgBits
  let swapVW := (List.range b).map fun idx =>
    if vStart ≤ idx ∧ idx < wStart then wStart + (idx - vStart)
    else if wStart ≤ idx ∧ idx < lHalf then vStart + (idx - wStart)
    else idx
  let swapUW := (List.range b).map fun idx =>
    if uStart ≤ idx ∧ idx < vStart then wStart + (idx - uStart)
    else if wStart ≤ idx ∧ idx < lHalf then uStart + (idx - wStart)
    else idx
  let (opsAfterReach, reachFinal) := (List.range (k + 1)).foldl
    (fun (st : List T5StageOp × ℕ) _ =>
      let ops0 := st.1
      let rStage := st.2
      let leftSt := ops0.length
      let ops1 := ops0 ++ [T5StageOp.rebind rStage swapVW]
      let rightSt := ops1.length
      let ops2 := ops1 ++ [T5StageOp.rebind rStage swapUW]
      let (ops3, prodSt) := emitFoldedBivar ops2 leftSt rightSt false false false true
      (List.range cfgBits).foldl (fun (stW : List T5StageOp × ℕ) c =>
        let o0 := stW.1
        let curSt := stW.2
        let p0 := o0.length
        let o1 := o0 ++ [T5StageOp.project curSt (wStart + c) false]
        let p1 := o1.length
        let o2 := o1 ++ [T5StageOp.project curSt (wStart + c) true]
        emitFoldedBivar o2 p0 p1 false true true true) (ops3, prodSt))
    (opsAfterGates, reach0)
  let opsAfterU := (List.range cfgBits).foldl (fun ops c =>
    ops ++ [T5StageOp.project (ops.length - 1) (uStart + c) false])
    (opsAfterReach ++ [T5StageOp.project reachFinal uStart false])
  let opsAfterV := (List.range cfgBits).foldl (fun ops c =>
    if c = 0 then ops
    else ops ++ [T5StageOp.project (ops.length - 1) (vStart + c) false])
    (opsAfterU ++ [T5StageOp.project (opsAfterU.length - 1) vStart true])
  let opsFinal := (List.range k).foldl (fun ops j =>
    ops ++ [T5StageOp.xorElim (ops.length - 1) (k + j)]) opsAfterV
  opsFinal

/-- Evaluate a degree-`≤ 30` univariate address polynomial `π(polyCode)` over `F_{2^logQ}` at row
`rowVal` (`proof.md §T2`). -/
def evalDeg30Addr (irredQ logQ polyCode rowVal : ℕ) : ℕ :=
  let Q := 2 ^ logQ
  let coeffs := (List.range 31).map fun d => (polyCode / Q ^ d) % Q
  evalGFPoly irredQ logQ coeffs rowVal

/-- Evaluate the `T2` polynomial-coupled sample address `evalPolyAddr` on extended array `arrExt`
(`proof.md §T2`). -/
def evalT2SampleAddr {a Q : ℕ} (irredQ logQ polyCode : ℕ)
    (arrExt : Fin a → Fin Q → Bool) : Fin a → Bool :=
  fun r =>
    let col := evalDeg30Addr irredQ logQ polyCode r.val
    if hcol : col < Q then arrExt r ⟨col, hcol⟩ else false

/-- Rows `r : Fin a` where address polynomials `poly1` and `poly2` collide over `F_{2^logQ}`. -/
def findCommonRows (irredQ logQ a poly1 poly2 : ℕ) : List (Fin a) :=
  if poly1 = poly2 then []
  else (List.finRange a).filter fun r =>
    decide (evalDeg30Addr irredQ logQ poly1 r.val = evalDeg30Addr irredQ logQ poly2 r.val)

/-- Bitmask index `0 .. 2^|cmn| - 1` of `yQuery` restricted to `cmn`. -/
def commonRowsPattern {a : ℕ} (cmn : List (Fin a)) (yQuery : Fin a → Bool) : ℕ :=
  cmn.zipIdx.foldl (fun acc (r, idx) => if yQuery r then acc + 2 ^ idx else acc) 0

/-- Parsed `T2`–`T4` parameters for one audit stage (`proof.md §§T2–T4`). -/
structure StageAuditParam (D a wT wH Q T b : ℕ) where
  jBlk : ℕ
  tPos : ℕ
  cBit : Bool
  rPref : Fin (wT + wH) → Bool
  arrExt : Fin a → Fin Q → Bool
  densInt : ℕ
  trials : Fin T → ℕ × (Fin b → ℕ) × (Fin b → ℕ) × ℕ

/-- Check `B_i^*` witness pass for a `D`-bit program `p` under `T2` polynomial-address coupling
and hybrid block refresh (`proof.md §T2`). -/
def checkBStarWitness (irred m irredQ logQ hIdx D a wT wH Q : ℕ)
    (jBlk tPos : ℕ) (cBit : Bool) (rPref : Fin (wT + wH) → Bool)
    (arrExt : Fin a → Fin Q → Bool) (storedTbl : Array (Array Bool))
    (yQuery : Fin a → Bool) (pBits : ℕ → Bool) : Bool :=
  let splitIdx := if tPos < wT then jBlk else jBlk + 1
  let targetPoly := jBlk * (wT + wH) + tPos
  let arrPrime : Fin a → Fin Q → Bool := fun r col =>
    if col.val = evalDeg30Addr irredQ logQ targetPoly r.val then yQuery r else arrExt r col
  let readStoredLbl : ℕ → Bool := fun eIdx =>
    let cmn := findCommonRows irredQ logQ a eIdx targetPoly
    let pat := commonRowsPattern cmn yQuery
    (storedTbl.getD eIdx #[]).getD pat false
  let hybridLbl : ℕ → ℕ → Bool := fun blk pos =>
    if blk = jBlk then
      if hpos : pos < wT + wH then
        if pos < tPos then rPref ⟨pos, hpos⟩
        else if pos = tPos then cBit
        else readStoredLbl (blk * (wT + wH) + pos)
      else false
    else readStoredLbl (blk * (wT + wH) + pos)
  let readLblElem : ℕ → ℕ → ℕ := fun blk off =>
    (List.finRange m).foldl (fun acc bit =>
      if hybridLbl blk (wT + off + bit.val) then acc + 2 ^ bit.val else acc) 0
  (List.finRange (D + 1)).all fun blk =>
    if blk.val < splitIdx then
      if blk.val < D then
        let pCoord := pBits blk.val
        let hashGam := readLblElem blk.val 0
        let hashBet := readLblElem blk.val m
        let hashE := hybridLbl blk.val (wT + 2 * m)
        let accSum := (List.range (D - (blk.val + 1))).foldl (fun acc d =>
          let r := blk.val + 1 + d
          let pr := if pBits r then 1 else 0
          let gamPow := gfPowLoop irred m hashGam d 1 m
          acc ^^^ gfMul irred m pr gamPow) 0
        let rhs := gfLambda (gfMul irred m hashBet accSum)
        decide (Bool.xor pCoord rhs = hashE)
      else false
    else
      (List.finRange wT).all fun k =>
        let addr := evalT2SampleAddr irredQ logQ (blk.val * (wT + wH) + k.val) arrPrime
        decide (evalB2Flat D hIdx a pBits addr = hybridLbl blk.val k.val)

/-- Stride in witness bits of one `checkT3MajorityCert` invocation (`T + T * trialStride`). -/
def t3CertStride (m degBound T D : ℕ) : ℕ :=
  let q := 2 ^ m
  let coeffBits := (degBound + 1) * m
  let slotBits := q * q * (1 + D)
  T + T * (coeffBits + slotBits)

/-- Verify one `T3` strict-majority certificate from witness stream `wf` at offset `wOff`
(`proof.md §§T2–T4`): computes `Y(t) = x + t V₁ + t² (Z - x - A V₁) / A²` over all `q = 2^m`
elements of `F_{2^m}`, checks `G(0) = reply`, `G(A) = P_Z`, runs `checkBStarWitness` on every
`tildeU(t, u) = true` entry (requiring all-zero `D`-bit slots on `false` entries), and enforces
exact cleared-denominator `(T5)` density and Fourier correlation inequalities. -/
def checkT3MajorityCert {D a wT wH Q T b : ℕ}
    (irred m irredQ logQ M degBound hIdx : ℕ) (ha : a = (b + 1) * m)
    (prm : StageAuditParam D a wT wH Q T b)
    (storedTbl : Array (Array Bool)) (wf : ℕ → Bool) (wOff : ℕ) (xPt : Fin b → ℕ) (reply : ℕ) :
    Bool × ℕ :=
  let q := 2 ^ m
  let coeffBits := (degBound + 1) * m
  let slotStride := 1 + D
  let trialStride := coeffBits + q * q * slotStride
  let passCount := (List.finRange T).foldl (fun cnt t =>
    if wf (wOff + t.val) then
      let tBase := wOff + T + t.val * trialStride
      let coeffs := (List.finRange (degBound + 1)).map fun c =>
        readFieldElem m wf (tBase + c.val * m)
      let (aVal, zVec, v1Vec, pzVal) := prm.trials t
      let g0Ok := decide (evalGFPoly irred m coeffs 0 = reply)
      let gaOk := decide (evalGFPoly irred m coeffs aVal = pzVal)
      let aSqInv := gfInv irred m (gfMul irred m aVal aVal)
      let v2Vec : Fin b → ℕ := fun idx =>
        gfMul irred m (zVec idx ^^^ xPt idx ^^^ gfMul irred m aVal (v1Vec idx)) aSqInv
      let yAt : ℕ → Fin b → ℕ := fun tVal idx =>
        xPt idx ^^^ gfMul irred m tVal (v1Vec idx) ^^^
          gfMul irred m (gfMul irred m tVal tVal) (v2Vec idx)
      let slotOff : ℕ → ℕ → ℕ := fun ti ui =>
        tBase + coeffBits + (ti * q + ui) * slotStride
      let tildeU : ℕ → ℕ → Bool := fun ti ui => wf (slotOff ti ui)
      let slotsOk := (List.finRange q).all fun ti =>
        (List.finRange q).all fun ui =>
          let pOff := slotOff ti.val ui.val + 1
          if wf (slotOff ti.val ui.val) then
            let yQ := packFieldQuery m b (yAt ti.val) ui.val
            let yQCast : Fin a → Bool := fun idx => yQ ⟨idx.val, by omega⟩
            checkBStarWitness irred m irredQ logQ hIdx D a wT wH Q
              prm.jBlk prm.tPos prm.cBit prm.rPref prm.arrExt storedTbl yQCast
              (fun d => wf (pOff + d))
          else (List.range D).all fun d => !wf (pOff + d)
      let onesCnt := (List.finRange q).foldl (fun s ti =>
        s + (List.finRange q).foldl (fun s2 ui =>
          if tildeU ti.val ui.val then s2 + 1 else s2) 0) 0
      let densOk := decide (q * q * prm.densInt ≤ 128 * M ^ 4 * onesCnt + q * q)
      let scoreSum := (List.finRange q).foldl (fun acc ti =>
        let gT := evalGFPoly irred m coeffs ti.val
        let cntAgree := (List.finRange q).foldl (fun s2 ui =>
          let lamBit := gfLambda (gfMul irred m ui.val gT)
          if tildeU ti.val ui.val == lamBit then s2 + 1 else s2) 0
        let absInner := if q ≤ 2 * cntAgree then 2 * cntAgree - q else q - 2 * cntAgree
        acc + absInner) 0
      let corrOk := decide (q * q ≤ 2 * M ^ 4 * scoreSum)
      if g0Ok && gaOk && slotsOk && densOk && corrOk then cnt + 1 else cnt
    else cnt) 0
  (decide (T < 2 * passCount), T + T * trialStride)

/-- Extract the deterministic `diagH` job stream from Mode-1 payload `pay` (`proof.md §Diag 2 §J`),
matching `checkJobStreamWith`. -/
def extractJobStream (w k : ℕ) (outBits : ℕ → Bool) (totBits pos remFuel : ℕ) :
    List (Fin k → Bool) :=
  match remFuel with
  | 0 => []
  | rem' + 1 =>
    if pos < totBits ∧ outBits pos = true ∧ pos + 1 + w ≤ totBits then
      let len := readBigEndian w outBits (pos + 1)
      if len ≤ k ∧ pos + 1 + w + len ≤ totBits then
        let job : Fin k → Bool := fun j =>
          if j.val < len then outBits (pos + 1 + w + j.val) else false
        job :: extractJobStream w k outBits totBits (pos + 1 + w + len) rem'
      else []
    else []

/-- Extract all Mode-1 diagnostic jobs from `pay : Fin (M / 2) → Bool`. -/
def extractDiagJobs (M : ℕ) (pay : Fin (M / 2) → Bool) : List (Fin (natRoot200 M) → Bool) :=
  let n := M / 2
  let w := 64 * Nat.clog 2 (n + 2)
  let k := natRoot200 M
  if 64 ≤ n ∧ 4 * w ≤ n then
    let R := readFinBE pay w 0
    let A := readFinBE pay w w
    let u := readFinBE pay w (2 * w)
    let i := readFinBE pay w (3 * w)
    if isPow2Bool R && isPow2Bool A && isPow2Bool u &&
        decide (R ≤ n ∧ A ≤ n ∧ u ≤ n ∧ 16 ≤ u ∧ A ≤ u / 16 ∧ i < R) then
      let L := Nat.clog 2 R + Nat.clog 2 u
      let numLayers := Compression.bitonicLayerCount L
      let rowWords := 31 + 5 * numLayers
      let hdrBits := (4 + A) * w
      let traceBits := 4 * L * u * rowWords * w
      if 1 ≤ L ∧ (bitonicSchedule L).length = numLayers ∧ hdrBits + traceBits ≤ n then
        let outBits : ℕ → Bool := fun j =>
          if j < u / 16 then
            let row := u - u / 16 + j
            if row < u then
              decide (readFinBE pay w (hdrBits + (row * (4 * L) * rowWords + 29) * w) % 2 = 1)
            else false
          else false
        extractJobStream w k outBits (u / 16) 0 (u / 16 + 1)
      else []
    else []
  else []

/-- Deterministic `T4` stage-by-stage audit verifier on `x : Fin M → Bool` and witness `w`
(`proof.md §§T1–T5`). Parses mode bit, `M / 2` payload, `J` stage parameter records over
`F_{2^m}` and `F_Q`, audits `T2`/`T3`/`T5` sample tables across `0..stopStage` into
`storedTbl`, verifies Mode-0 coordinates `(jReq, coordReq, xReq)`, and in Mode 1 certifies each
extracted `Q_k` job at `J - 1` before running `diagHWithOracle`. -/
def transferVerifies (M : ℕ) (x : Fin M → Bool) (w : List Bool) : Bool :=
  if _hM4 : M < 4 then false
  else if _hlen : w.length > transferWitBound M then false
  else
    let n := M / 2
    let k := natRoot200 M
    let L := Nat.clog 2 (M + 2)
    let m := 40 * L
    let lQ := Nat.clog 2 (k + 2)
    let cfgBits := 1 + 4 * lQ + 2 * (k + 1) + (k + 1)
    let lHalf := 2 * k + 3 * cfgBits
    let b := 2 * lHalf
    let a := (b + 1) * m
    let sched := t5Schedule k
    let J := sched.length
    let D := (M + 2) ^ 2
    let hIdx := Nat.clog 2 (2 + a + D + 2)
    let wT := 32 * L
    let wH := 2 * m + 1
    let tblEntries := (D + 1) * (wT + wH)
    let jBlkBits := Nat.clog 2 (D + 2)
    let tPosBits := Nat.clog 2 (wT + wH + 2)
    let rPrefLen := wT + wH
    let logQ := max (Nat.clog 2 (a + 2)) ((Nat.clog 2 (tblEntries + 2) + 30) / 31)
    let Q := 2 ^ logQ
    let T := a + Nat.clog 2 (J + 1) + 2
    let densBits := Nat.clog 2 (128 * M * M * M * M + 2)
    let trialBits := (2 * b + 2) * m
    let recBits := jBlkBits + tPosBits + 1 + rPrefLen + a * Q + densBits + T * trialBits
    if hvalid : 1 + n + J * recBits ≤ M ∧ 1 ≤ m ∧ 1 ≤ J ∧ 1 ≤ b ∧ 1 ≤ n ∧
        a = (b + 1) * m then
      let mode := x ⟨0, by omega⟩
      let pay : Fin n → Bool := fun j => x ⟨1 + j.val, by omega⟩
      let padOk := (List.finRange M).all fun idx =>
        if 1 + n + J * recBits ≤ idx.val then !x idx else true
      let irred := findIrredF2 m
      let irredQ := findIrredF2 logQ
      let recBase : Fin J → ℕ := fun j => 1 + n + j.val * recBits
      let readStageParam : Fin J → StageAuditParam D a wT wH Q T b := fun j =>
        let r0 := recBase j
        let jBlk := readFinBE x jBlkBits r0
        let tPos := readFinBE x tPosBits (r0 + jBlkBits)
        let cOff := r0 + jBlkBits + tPosBits
        let cBit := if hc : cOff < M then x ⟨cOff, hc⟩ else false
        let rp0 := cOff + 1
        let rPref : Fin (wT + wH) → Bool := fun p =>
          if hp : rp0 + p.val < M then x ⟨rp0 + p.val, hp⟩ else false
        let a0 := rp0 + rPrefLen
        let arrExt : Fin a → Fin Q → Bool := fun r col =>
          let off := a0 + (r.val * Q + col.val)
          if ha : off < M then x ⟨off, ha⟩ else false
        let d0 := a0 + a * Q
        let densInt := readFinBE x densBits d0
        let t0 := d0 + densBits
        let trials : Fin T → ℕ × (Fin b → ℕ) × (Fin b → ℕ) × ℕ := fun t =>
          let off := t0 + t.val * trialBits
          let aV := readFinBE x m off
          let zV : Fin b → ℕ := fun idx => readFinBE x m (off + m + idx.val * m)
          let v1V : Fin b → ℕ := fun idx => readFinBE x m (off + (b + 1) * m + idx.val * m)
          let pzV := readFinBE x m (off + (2 * b + 1) * m)
          (aV, zV, v1V, pzV)
        ⟨jBlk, tPos, cBit, rPref, arrExt, densInt, trials⟩
      let paramsValid := (List.finRange J).all fun j =>
        let prm := readStageParam j
        decide (prm.jBlk < D + 1 ∧ prm.tPos < wT + wH) &&
          (List.finRange T).all fun t => decide ((prm.trials t).1 ≠ 0)
      let wf : ℕ → Bool := fun idx => w.getD idx false
      let jReqBits := Nat.clog 2 (J + 2)
      let coordBits := Nat.clog 2 (m + 2)
      let jReq := readFinBE pay jReqBits 0
      let coordReq := readFinBE pay coordBits jReqBits
      let xReq : Fin b → ℕ := fun idx =>
        readFinBE pay m (jReqBits + coordBits + idx.val * m)
      let mode0PayOk := decide (jReq < J ∧ coordReq < m ∧ jReqBits + coordBits + b * m ≤ n) &&
        (List.finRange n).all fun idx =>
          if jReqBits + coordBits + b * m ≤ idx.val then !pay idx else true
      let stopStage := if mode then J - 1 else min (J - 1) jReq
      let (auditOk, wCursor, storedTbls) := (List.finRange (stopStage + 1)).foldl
        (fun (st : Bool × ℕ × Array (Array (Array Bool))) j =>
          if !st.1 then st
          else
            let jFin : Fin J := ⟨min j.val (J - 1), by omega⟩
            let prm := readStageParam jFin
            let targetPoly := prm.jBlk * (wT + wH) + prm.tPos
            let op := sched.getD jFin.val (T5StageOp.constBool false)
            let useQ1 := opUsesQ1 op
            let useQ2 := opUsesQ2 op
            let (stageOk, cur', curTbl) := (List.finRange tblEntries).foldl
              (fun (est : Bool × ℕ × Array (Array Bool)) e =>
                if !est.1 then est
                else
                  let cmn := findCommonRows irredQ logQ a e.val targetPoly
                  if cmn.length > 30 then (false, est.2.1, est.2.2)
                  else
                    let (entOk, patCur, patArr) := (List.finRange (2 ^ cmn.length)).foldl
                      (fun (pst : Bool × ℕ × Array Bool) pat =>
                        if !pst.1 then pst
                        else
                          let cur := pst.2.1
                          let arrPat : Fin a → Fin Q → Bool := fun r col =>
                            match cmn.idxOf? r with
                            | none => prm.arrExt r col
                            | some idx =>
                              if col.val = evalDeg30Addr irredQ logQ e.val r.val then
                                pat.val.testBit idx
                              else prm.arrExt r col
                          let addr : Fin a → Bool := evalT2SampleAddr irredQ logQ e.val arrPat
                          let addrCast : Fin ((b + 1) * m) → Bool := fun idx =>
                            addr ⟨idx.val, by omega⟩
                          let (xPt, uVal) := unpackFieldQuery m b addrCast
                          let ((j1, qPt1), (j2, qPt2)) := t5StageQueries b op xPt
                          let (ok1, cur1, r1) :=
                            if useQ1 then
                              if hj1 : j1 < jFin.val then
                                let j1Fin : Fin J := ⟨j1, by omega⟩
                                let qRep1 := readFieldElem m wf cur
                                let prm1 := readStageParam j1Fin
                                let tbl1 := st.2.2.getD j1 #[]
                                let (c1Ok, d1) := checkT3MajorityCert irred m irredQ logQ M
                                  (2 * b) hIdx hvalid.2.2.2.2.2 prm1 tbl1 wf (cur + m) qPt1 qRep1
                                (c1Ok, cur + m + d1, qRep1)
                              else (false, cur, 0)
                            else (true, cur, 0)
                          let (ok2, cur2, r2) :=
                            if ok1 && useQ2 then
                              if hj2 : j2 < jFin.val then
                                let j2Fin : Fin J := ⟨j2, by omega⟩
                                let qRep2 := readFieldElem m wf cur1
                                let prm2 := readStageParam j2Fin
                                let tbl2 := st.2.2.getD j2 #[]
                                let (c2Ok, d2) := checkT3MajorityCert irred m irredQ logQ M
                                  (2 * b) hIdx hvalid.2.2.2.2.2 prm2 tbl2 wf (cur1 + m) qPt2 qRep2
                                (c2Ok, cur1 + m + d2, qRep2)
                              else (false, cur1, 0)
                            else (ok1, cur1, 0)
                          let val := evalT5StageRule irred m b op xPt r1 r2
                          let bit := gfLambda (gfMul irred m uVal val)
                          (ok2, cur2, pst.2.2.push bit))
                      (true, est.2.1, Array.mkEmpty (2 ^ cmn.length))
                    (entOk, patCur, est.2.2.push patArr))
              (true, st.2.1, Array.mkEmpty tblEntries)
            (stageOk, cur', st.2.2.push curTbl))
        (true, 0, Array.mkEmpty (stopStage + 1))
      let (modeOk, endCursor) :=
        if mode then
          let jLast : Fin J := ⟨J - 1, by omega⟩
          let prmLast := readStageParam jLast
          let tblLast := storedTbls.getD (J - 1) #[]
          let jobs := extractDiagJobs M pay
          let (jobsOk, wEnd, jobCerts) := jobs.foldl
            (fun (acc : Bool × ℕ × List ((Fin k → Bool) × Bool)) jb =>
              if !acc.1 then acc
              else
                let xJob : Fin b → ℕ := fun idx =>
                  if hidx : idx.val < k then (if jb ⟨idx.val, hidx⟩ then 1 else 0) else 0
                let cur := acc.2.1
                let rep := readFieldElem m wf cur
                let (cOk, d) := checkT3MajorityCert irred m irredQ logQ M (2 * b) hIdx
                  hvalid.2.2.2.2.2 prmLast tblLast wf (cur + m) xJob rep
                (cOk, cur + m + d, acc.2.2 ++ [(jb, gfLambda rep)]))
            (true, wCursor, [])
          let qOracle : (k' : ℕ) → (Fin k' → Bool) → Bool := fun k' jb =>
            if hk : k' = k then
              let jbCast : Fin k → Bool := fun idx => jb ⟨idx.val, by omega⟩
              match jobCerts.find? (fun p =>
                  (List.finRange k).all fun idx => decide (p.1 idx == jbCast idx)) with
              | some (_, ans) => ans
              | none => false
            else false
          (jobsOk && diagHWithOracle qOracle M pay, wEnd)
        else if hjReq : jReq < J then
          let jFin : Fin J := ⟨jReq, hjReq⟩
          let prmReq := readStageParam jFin
          let tblReq := storedTbls.getD jReq #[]
          let rep := readFieldElem m wf wCursor
          let (cOk, d) := checkT3MajorityCert irred m irredQ logQ M (2 * b) hIdx
            hvalid.2.2.2.2.2 prmReq tblReq wf (wCursor + m) xReq rep
          (mode0PayOk && cOk && rep.testBit coordReq, wCursor + m + d)
        else (false, wCursor)
      padOk && paramsValid && auditOk && modeOk &&
        decide (endCursor ≤ w.length ∧ endCursor ≤ transferTimeBound M)
    else false

/-- Concrete `TransferB` language (`proof.md §T4`): accepts `x : Fin M → Bool` iff an
accepting `T4` audit witness `w` of length `≤ transferWitBound M` exists. -/
noncomputable def transferB (M : ℕ) (x : Fin M → Bool) : Bool :=
  letI := Classical.propDecidable
  if M < 4 then false
  else decide (∃ w : List Bool, w.length ≤ transferWitBound M ∧ transferVerifies M x w = true)

/-- Canonical `RegInstr 16` skeleton program prefix for Program 2 (`proof.md §T4`). -/
def transferSkeletonRegProg : List (RegInstr 16) :=
  scanLenAlloc4Prog stM +++ [RegInstr.accept]

/-- Canonical Program 2 prefix for `Superlinear.ComputationLangs`. -/
def prog2Prefix : List Bool :=
  encodeProgList (transferSkeletonRegProg.length * instrStride 16)
    (compileTrans transferSkeletonRegProg)

theorem prog2Prefix_parse (r : ℕ)
    (hr : progTotalBits (transferSkeletonRegProg.length * instrStride 16) ≤ r) :
    let v := transferSkeletonRegProg.length * instrStride 16
    1 ≤ v ∧ parseProgHeader (progFromList (r := r) prog2Prefix) = some v := by
  have hlen : 1 ≤ transferSkeletonRegProg.length := by
    simp [transferSkeletonRegProg, appendProg_length]
  have hv : 1 ≤ transferSkeletonRegProg.length * instrStride 16 :=
    Nat.mul_pos hlen (by decide : 1 ≤ instrStride 16)
  exact ⟨hv, parseProgHeader_encodeProg _ hv (compileTrans transferSkeletonRegProg) hr⟩

/-- Concrete `Superlinear.ComputationLangs` instantiation combining `diagH`, `transferB`,
`prog1Prefix`, and `prog2Prefix`. -/
noncomputable def computationLangs : Superlinear.ComputationLangs where
  diagH := diagH
  transferB := transferB
  prog1Prefix := prog1Prefix
  prog2Prefix := prog2Prefix

/-!
## Part 6: `Diag §§3–5` Parity Reduction & Clean Compression/RAM Decomposition

Factors `CompressionDiagBridgeProp computationLangs` cleanly over:
1. `Compression.diag_exponent_schedule` (`diag_exponent_schedule_concrete`)
2. `Compression.{bitonic_sort_correct, bitonic_zero_one_principle, bitonic_half_clean_split}` +
   `Compression.diag_xor_masks_cover_transitions` (`diag_bitonic_and_xor_trace_sound`)
3. `Compression.contraction_partition_exact_and_diag_contradiction`
   (`diag_parity_contradiction_from_partition`, `compressionDiagBridgeProp_of_hypotheses`)
-/

/-- Compression-block parameters `(b₀, C₂)` fixing `D₀ ≥ 1` and diagonalization exponent
`ν = β / (4096 * D₀)` (`proof.md §Diag 3`). -/
structure CompressionBlockParams where
  b₀ : ℕ
  C₂ : ℝ
  hb₀ : 1 ≤ b₀
  hC₂ : 1 ≤ C₂

/-- Effective compression scale parameter `D₀ ≥ 1` for `Compression.diag_exponent_schedule`. -/
noncomputable def CompressionBlockParams.D0 (p : CompressionBlockParams) : ℝ :=
  max (p.b₀ : ℝ) 1

theorem CompressionBlockParams.one_le_D0 (p : CompressionBlockParams) : 1 ≤ p.D0 :=
  le_max_right _ _

/-- Diagonalization exponent `ν = α / 4` derived from `CompressionBlockParams`. -/
noncomputable def CompressionBlockParams.nu (p : CompressionBlockParams) : ℝ :=
  (1 / 200 : ℝ) / 32 / (1024 * p.D0) / 4

theorem CompressionBlockParams.nu_pos (p : CompressionBlockParams) : 0 < p.nu := by
  have hD : 0 < p.D0 := lt_of_lt_of_le (by norm_num) p.one_le_D0
  unfold CompressionBlockParams.nu
  positivity

/-- Concrete diagonalization exponent schedule (`proof.md §Diag 3–4`) reusing
`Compression.diag_exponent_schedule`. -/
theorem diag_exponent_schedule_concrete (p : CompressionBlockParams) :
    let sigma : ℝ := 1 / 200
    let beta : ℝ := sigma / 32
    let alpha : ℝ := beta / (1024 * p.D0)
    let nu : ℝ := alpha / 4
    nu < beta / 2 ∧ 4 * beta < sigma ∧
      1 + nu - beta + beta / 1024 < 1 - alpha / 4 ∧
      1 - beta / 2 < 1 - alpha / 4 ∧
      1 + nu - alpha < 1 - alpha / 4 :=
  Compression.diag_exponent_schedule p.one_le_D0

/-- Combined `§Diag 2` bitonic-sort and `XOR`-mask soundness package for `L ≥ 1`. -/
theorem diag_bitonic_and_xor_trace_sound {L : ℕ} (hL : 1 ≤ L) (w : ℕ)
    (v : Fin (2 ^ L) → ProbeTuple) :
    Monotone (Compression.bitonicSort (fun i => probeKey3 w (v i))) ∧
    (∃ σ : Equiv.Perm (Fin (2 ^ L)),
      Compression.bitonicSort (fun i => probeKey3 w (v i)) =
        (fun i => probeKey3 w (v i)) ∘ σ) ∧
    (Compression.diagMasks L).card = 2 * L - 1 ∧
    0 ∉ Compression.diagMasks L ∧
    (∀ j : ℕ, j < L → 2 ^ j ∈ Compression.diagMasks L) ∧
    (∀ r : ℕ, r + 1 < 2 ^ L → (r ^^^ (r + 1)) ∈ Compression.diagMasks L) := by
  obtain ⟨hm, hperm⟩ := diag_bitonic_sort_correct w v
  obtain ⟨hc, h0, h2j, hxor⟩ := diag_xor_masks_cover_all hL
  exact ⟨hm, hperm, hc, h0, h2j, hxor⟩

/-- Interface (`compression.md §§1–8` + `proof.md §Diag 3–5`): exact eq. (18) local-factor
contraction partition and `F_2` parity relation `Z_eval = 1 + Z_comp` for a small circuit `C`
computing `diagH M`. -/
structure DiagContractionEvalHyp (cf : ComparisonFamily) (p : CompressionBlockParams)
    (M : ℕ) (C : ModelTransfer.B2Circuit (M / 2)) where
  V : Type
  W : Type
  I : Type
  Z : Type
  [fintypeV : Fintype V]
  [fintypeW : Fintype W]
  [fintypeI : Fintype I]
  [fintypeZ : Fintype Z]
  [decEqV : DecidableEq V]
  [decEqW : DecidableEq W]
  Arg : V → Type
  [fintypeArg : ∀ v : V, Fintype (Arg v)]
  F : (v : V) → Arg v → ZMod 2
  π : I → V → W
  K : (ι : I) → (w : W) → ((v : {v : V // π ι v = w}) → Arg v.val) → Z → ZMod 2
  EqProd : ((v : V) → Arg v) → ZMod 2
  heq18 : ∀ a : (v : V) → Arg v,
    EqProd a = ∑ ι : I, ∑ z : Z, ∏ w : W, K ι w (fun v => a v.val) z
  Z_eval : ZMod 2
  Z_comp : ZMod 2
  hZ_eval : Z_eval = ∑ a : (v : V) → Arg v, (∏ v : V, F v (a v)) * EqProd a
  hZ_comp : Z_comp = ∑ ι : I, ∑ z : Z, ∏ w : W,
    ∑ a_w : (v : {v : V // π ι v = w}) → Arg v.val,
      (∏ v : {v : V // π ι v = w}, F v.val (a_w v)) * K ι w a_w z
  hparity : Z_eval = 1 + Z_comp

/-- Bridge hypothesis combining `compression.md §§1–8` with the
`§Diag 3–4` RAM trace compiler for any `ComparisonFamily`. -/
def CompressionDiagBridgeHyp (L : Superlinear.ComputationLangs) : Prop :=
  ∀ (_cf : ComparisonFamily),
    ∃ p : CompressionBlockParams, ∃ M₀ : ℕ,
      ∀ M ≥ M₀, ∀ C : ModelTransfer.B2Circuit (M / 2),
        C.numGates ≤ Nat.floor (((M / 2 : ℕ) : ℝ) ^ ((1 : ℝ) + p.nu)) →
        (∀ x : Fin (M / 2) → Bool, C.eval x = L.diagH M x) →
        Nonempty (DiagContractionEvalHyp _cf p M C)

/-- `F_2` parity contradiction derived directly from `DiagContractionEvalHyp` via
`Compression.contraction_partition_exact_and_diag_contradiction` (`proof.md §Diag 5`). -/
theorem diag_parity_contradiction_from_partition {cf : ComparisonFamily}
    {p : CompressionBlockParams} {M : ℕ} {C : ModelTransfer.B2Circuit (M / 2)}
    (h : DiagContractionEvalHyp cf p M C) : False := by
  obtain ⟨hpart, hcontra⟩ :=
    @Compression.contraction_partition_exact_and_diag_contradiction h.V h.W h.I h.Z
      h.fintypeV h.fintypeW h.fintypeI h.fintypeZ h.decEqV h.decEqW h.Arg h.fintypeArg
      h.F h.π h.K h.EqProd h.heq18
  have hcomp_eq_eval : h.Z_comp = h.Z_eval := by
    rw [h.hZ_comp, h.hZ_eval]
    exact hpart.symm
  exact hcontra h.Z_eval h.Z_comp h.hparity hcomp_eq_eval

/-- Scope 3 bridge reduction: `CompressionDiagBridgeHyp computationLangs` implies
`CompressionDiagBridgeProp computationLangs`. -/
theorem compressionDiagBridgeProp_of_hypotheses
    (hHyp : CompressionDiagBridgeHyp computationLangs) :
    CompressionDiagBridgeProp computationLangs := by
  intro cf
  obtain ⟨p, M₀, hM⟩ := hHyp cf
  refine ⟨p.nu, p.nu_pos, M₀, fun M hMM₀ hle => ?_⟩
  rcases hle with ⟨C, hCs, hCe⟩
  obtain ⟨hdiag⟩ := hM M hMM₀ C hCs hCe
  exact diag_parity_contradiction_from_partition hdiag

/-!
## Part 7: `TransferB` + `T4` / `T5` Decomposition Toward `TransferBridgeProp` & `ProgramsFitInL`

Cleanly decomposes:
1. `t5_reachability_multilin_chain`: `ModelTransfer.{bivariate_multilin_gate,
   coord_fold_step_preserves_multilin, t5_full_folding_and_reachability_squaring}` (`§T5`).
2. `t1_t3_simultaneous_params_exist`: `ModelTransfer.{exists_char2_field_and_linear_functional,
   t2_block_refresh_to_hybrid_correlation, t2_correlation_implies_t4_score,
   t3_end_to_end_simultaneous_decoding}` (`§§T1–T3`).
3. `transferBridgeProp_of_t4_verifier`: `ModelTransfer.t4_transfer_theorem_T1` (`§T4`).
4. `w_B_le_w_bound`, `t_B_le_t_bound`, `programsFitInL_part2_of_prog2_sim`: `ProgramsFitInLProp`
   Part 2 bounds and `pinCircuit` restriction.
-/

/-- Reused `T5` bivariate multilinear gate composition (`proof.md §T5`). -/
theorem t5_bivariate_gate_multilin {F : Type*} [CommRing F] {l : ℕ}
    (op : Bool → Bool → Bool) (A B : MvPolynomial (Fin l) F)
    (hA : ModelTransfer.IsMultilinear A) (hB : ModelTransfer.IsMultilinear B)
    (hAd : A.totalDegree ≤ l) (hBd : B.totalDegree ≤ l) :
    ModelTransfer.IsMultilinear (ModelTransfer.composeBivariateGate op A B) ∧
    (ModelTransfer.composeBivariateGate op A B).totalDegree ≤ 2 * l ∧
    ∀ (x y : Fin l → Bool) (a b : Bool),
      MvPolynomial.eval (ModelTransfer.boolToField ∘ x) A = ModelTransfer.boolToField a →
      MvPolynomial.eval (ModelTransfer.boolToField ∘ y) B = ModelTransfer.boolToField b →
      MvPolynomial.eval (ModelTransfer.vecConcat (ModelTransfer.boolToField ∘ x)
        (ModelTransfer.boolToField ∘ y))
        (ModelTransfer.composeBivariateGate op A B) = ModelTransfer.boolToField (op a b) :=
  ModelTransfer.bivariate_multilin_gate op A B hA hB hAd hBd

/-- Reused `T5` coordinate-folding step preserving multilinearity (`proof.md §T5`). -/
theorem t5_coord_fold_multilin {F : Type*} [CommRing F] {l : ℕ}
    (T : MvPolynomial (Fin (l + l)) F) (hT : ModelTransfer.IsMultilinear T) (i : Fin l) :
    ModelTransfer.IsMultilinear (ModelTransfer.coordFoldStep T i) ∧
    (ModelTransfer.coordFoldStep T i).degreeOf (Fin.natAdd l i) = 0 ∧
    (∀ j : Fin l, T.degreeOf (Fin.natAdd l j) = 0 →
      (ModelTransfer.coordFoldStep T i).degreeOf (Fin.natAdd l j) = 0) ∧
    ∀ x y : Fin l → Bool, y i = x i →
      MvPolynomial.eval (ModelTransfer.vecConcat (ModelTransfer.boolToField ∘ x)
        (ModelTransfer.boolToField ∘ y)) (ModelTransfer.coordFoldStep T i) =
        MvPolynomial.eval (ModelTransfer.vecConcat (ModelTransfer.boolToField ∘ x)
          (ModelTransfer.boolToField ∘ y)) T :=
  ModelTransfer.coord_fold_step_preserves_multilin T hT i

/-- Reused `T5` full coordinate folding, `l`-fold reachability squaring, and `XOR`
elimination (`proof.md §T5`). -/
theorem t5_full_folding_reachability_xor {F : Type*} [CommRing F] {l : ℕ}
    (op : Bool → Bool → Bool) (A B : MvPolynomial (Fin l) F)
    (hA : ModelTransfer.IsMultilinear A) (hB : ModelTransfer.IsMultilinear B) :
    (ModelTransfer.IsMultilinear
        (ModelTransfer.foldCoordsPrefix (ModelTransfer.composeBivariateGate op A B) l) ∧
      (∀ j : Fin l,
        (ModelTransfer.foldCoordsPrefix
          (ModelTransfer.composeBivariateGate op A B) l).degreeOf (Fin.natAdd l j) = 0) ∧
      ∀ (x y₀ : Fin l → Bool) (a b : Bool),
        MvPolynomial.eval (ModelTransfer.boolToField ∘ x) A = ModelTransfer.boolToField a →
        MvPolynomial.eval (ModelTransfer.boolToField ∘ x) B = ModelTransfer.boolToField b →
        MvPolynomial.eval (ModelTransfer.vecConcat (ModelTransfer.boolToField ∘ x)
          (ModelTransfer.boolToField ∘ y₀))
          (ModelTransfer.foldCoordsPrefix (ModelTransfer.composeBivariateGate op A B) l) =
            ModelTransfer.boolToField (op a b)) ∧
    (∀ (Step : (Fin l → Bool) → (Fin l → Bool) → Prop) (u v : Fin l → Bool),
      ModelTransfer.reachSq Step l u v ↔ Relation.ReflTransGen Step u v) ∧
    (∀ (P : (Fin l → Bool) → ZMod 2) (x₀ : Fin l → Bool),
      ModelTransfer.xorElimPrefix l P x₀ = ∑ y : Fin l → Bool, P y) :=
  ModelTransfer.t5_full_folding_and_reachability_squaring op A B hA hB

/-- Reused `T1` finite characteristic-2 extension field and nonzero trace functional. -/
theorem t1_field_and_functional {d : ℕ} (hd : 1 ≤ d) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (lam : F →+ ZMod 2),
      Fintype.card F = 2 ^ d ∧ lam 1 = 1 :=
  ModelTransfer.exists_char2_field_and_linear_functional hd

/-- Reused `T2`-to-`T4` Fourier score reduction (`proof.md §T3`). -/
theorem t2_to_t4_fourier_score {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (lam : F →+ ZMod 2) (P : MvPolynomial (Fin b) F) (U : (Fin b → F) → F → Bool) {delta : ℝ}
    (hcorr : delta ≤ |ModelTransfer.uniformAvg (fun p : (Fin b → F) × F =>
      ModelTransfer.pmOne (xor (U p.fst p.snd)
        (decide (lam (p.snd * MvPolynomial.eval p.fst P) = 1))))|) :
    delta ≤ ModelTransfer.uniformAvg (fun y : Fin b → F =>
      ModelTransfer.corrScore lam U y (MvPolynomial.eval y P)) :=
  ModelTransfer.t2_correlation_implies_t4_score lam P U hcorr

/-- Fold pinned Boolean constants directly into gate truth tables without adding gates,
assuming the restricted circuit is non-constant. -/
def pinWireConst {N n : ℕ} (C : ModelTransfer.B2Circuit N)
    (σ : Fin N → Fin n ⊕ Bool) : (w : ℕ) → Option Bool
  | w =>
    if hwN : w < N then
      match σ ⟨w, hwN⟩ with
      | Sum.inl _ => none
      | Sum.inr b => some b
    else if hwg : w < N + C.numGates then
      let g : Fin C.numGates := ⟨w - N, by omega⟩
      let gate := C.gates g
      match pinWireConst C σ gate.in1.val, pinWireConst C σ gate.in2.val with
      | some b1, some b2 => some (gate.tt b1 b2)
      | some b1, none =>
        if gate.tt b1 false = gate.tt b1 true then some (gate.tt b1 false) else none
      | none, some b2 =>
        if gate.tt false b2 = gate.tt true b2 then some (gate.tt false b2) else none
      | none, none => none
    else none
termination_by w => w
decreasing_by
  · have h := (C.gates ⟨w - N, by omega⟩).in1.isLt
    simp only [Fin.val_mk] at h; omega
  · have h := (C.gates ⟨w - N, by omega⟩).in2.isLt
    simp only [Fin.val_mk] at h; omega

theorem pinWireConst_some {N n : ℕ} (C : ModelTransfer.B2Circuit N)
    (σ : Fin N → Fin n ⊕ Bool) :
    ∀ (w : ℕ) (hw : w < N + C.numGates) (b : Bool),
      pinWireConst C σ w = some b →
      ∀ x : Fin n → Bool, C.evalWire (ModelTransfer.pinInput σ x) ⟨w, hw⟩ = b := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw b hconst x
    unfold pinWireConst at hconst
    by_cases hwN : w < N
    · simp only [dif_pos hwN] at hconst
      cases hσ : σ ⟨w, hwN⟩ with
      | inl j => simp [hσ] at hconst
      | inr c =>
        simp only [hσ, Option.some.injEq] at hconst
        rw [C.evalWire_of_lt _ hw hwN, ModelTransfer.pinInput, hσ]
        exact hconst
    · have hwg : w < N + C.numGates := hw
      simp only [dif_neg hwN, dif_pos hwg] at hconst
      let g : Fin C.numGates := ⟨w - N, by omega⟩
      let gate := C.gates g
      have h1lt : gate.in1.val < w := by
        have := gate.in1.isLt; simp only [g] at this; omega
      have h2lt : gate.in2.val < w := by
        have := gate.in2.isLt; simp only [g] at this; omega
      have hev := C.evalWire_of_gate (ModelTransfer.pinInput σ x) hw g _ rfl (by simp [g]; omega)
      rw [hev]
      cases hc1 : pinWireConst C σ gate.in1.val with
      | some b1 =>
        have hb1 := ih gate.in1.val h1lt (by omega) b1 hc1 x
        rw [hb1]
        cases hc2 : pinWireConst C σ gate.in2.val with
        | some b2 =>
          have hb2 := ih gate.in2.val h2lt (by omega) b2 hc2 x
          rw [hc1, hc2] at hconst
          simp only [Option.some.injEq] at hconst
          rw [hb2, hconst]
        | none =>
          rw [hc1, hc2] at hconst
          dsimp only at hconst
          split_ifs at hconst with heq
          cases hconst
          cases C.evalWire (ModelTransfer.pinInput σ x) ⟨gate.in2.val, by omega⟩
          · rfl
          · exact heq.symm
      | none =>
        cases hc2 : pinWireConst C σ gate.in2.val with
        | some b2 =>
          have hb2 := ih gate.in2.val h2lt (by omega) b2 hc2 x
          rw [hc1, hc2] at hconst
          dsimp only at hconst
          split_ifs at hconst with heq
          cases hconst
          rw [hb2]
          cases C.evalWire (ModelTransfer.pinInput σ x) ⟨gate.in1.val, by omega⟩
          · rfl
          · exact heq.symm
        | none =>
          rw [hc1, hc2] at hconst
          simp at hconst

/-- Zero-overhead restriction of a `B_2` circuit when the restricted function is non-constant:
folds pinned constant pins directly into gate truth tables with `C'.numGates ≤ C.numGates`. -/
theorem b2_pin_nonconst_size_le {N n : ℕ} (hn : 1 ≤ n) (C : ModelTransfer.B2Circuit N)
    (σ : Fin N → Fin n ⊕ Bool)
    (hnc : ∃ x₀ x₁ : Fin n → Bool,
      C.eval (ModelTransfer.pinInput σ x₀) ≠ C.eval (ModelTransfer.pinInput σ x₁)) :
    ∃ C' : ModelTransfer.B2Circuit n, C'.numGates ≤ C.numGates ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval (ModelTransfer.pinInput σ x) := by
  have hOutNone : pinWireConst C σ C.out.val = none := by
    by_contra hne
    cases hc : pinWireConst C σ C.out.val with
    | none => exact hne hc
    | some b =>
      rcases hnc with ⟨x₀, x₁, hneq⟩
      have h0 := pinWireConst_some C σ C.out.val C.out.isLt b hc x₀
      have h1 := pinWireConst_some C σ C.out.val C.out.isLt b hc x₁
      exact hneq (h0.trans h1.symm)
  let mapWire (w : ℕ) (hw : w < N + C.numGates) : Fin (n + C.numGates) :=
    if hwN : w < N then
      match σ ⟨w, hwN⟩ with
      | Sum.inl j => ⟨j.val, by omega⟩
      | Sum.inr _ => ⟨0, by omega⟩
    else ⟨n + (w - N), by omega⟩
  let foldWire (g : ℕ) (w : ℕ) (hw : w < N + g) (c : Option Bool) : Fin (n + g) :=
    match c with
    | some _ => ⟨0, by omega⟩
    | none =>
      if hwN : w < N then
        match σ ⟨w, hwN⟩ with
        | Sum.inl j => ⟨j.val, by omega⟩
        | Sum.inr _ => ⟨0, by omega⟩
      else ⟨n + (w - N), by omega⟩
  let C' : ModelTransfer.B2Circuit n :=
    { numGates := C.numGates
      gates := fun g =>
        let gate := C.gates g
        let c1 := pinWireConst C σ gate.in1.val
        let c2 := pinWireConst C σ gate.in2.val
        ⟨foldWire g.val gate.in1.val gate.in1.isLt c1,
          foldWire g.val gate.in2.val gate.in2.isLt c2,
          fun a b => gate.tt (c1.getD a) (c2.getD b)⟩
      out := mapWire C.out.val C.out.isLt }
  refine ⟨C', le_rfl, fun x => ?_⟩
  have hwire : ∀ (w : ℕ) (hw : w < N + C.numGates),
      pinWireConst C σ w = none →
      C'.evalWire x (mapWire w hw) =
        C.evalWire (ModelTransfer.pinInput σ x) ⟨w, hw⟩ := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw hnone
      by_cases hwN : w < N
      · unfold pinWireConst at hnone
        simp only [dif_pos hwN] at hnone
        cases hσ : σ ⟨w, hwN⟩ with
        | inr c => simp [hσ] at hnone
        | inl j =>
          have hmw : (mapWire w hw).val = j.val := by simp [mapWire, hwN, hσ]
          have hmw_lt : (mapWire w hw).val < n := by rw [hmw]; exact j.isLt
          have hC'lt := C'.evalWire_of_lt x (mapWire w hw).isLt hmw_lt
          have hC'fin : (⟨(mapWire w hw).val, (mapWire w hw).isLt⟩ : Fin (n + C'.numGates)) =
              mapWire w hw := Fin.ext rfl
          rw [hC'fin] at hC'lt
          rw [hC'lt, C.evalWire_of_lt _ hw hwN, ModelTransfer.pinInput, hσ]
          simp only [Sum.elim_inl]
          congr 1; ext; exact hmw
      · let g : Fin C.numGates := ⟨w - N, by omega⟩
        let gate := C.gates g
        have hmw : (mapWire w hw).val = n + g.val := by simp [mapWire, hwN, g]
        have hev' := C'.evalWire_of_gate x (mapWire w hw).isLt g _ rfl hmw.symm
        have hC'fin : (⟨(mapWire w hw).val, (mapWire w hw).isLt⟩ : Fin (n + C'.numGates)) =
            mapWire w hw := Fin.ext rfl
        rw [hC'fin] at hev'
        have hev := C.evalWire_of_gate (ModelTransfer.pinInput σ x) hw g _ rfl
          (by simp [g]; omega)
        rw [hev', hev]
        dsimp only [C']
        have evalArg : ∀ (wIn : ℕ) (hwIn : wIn < N + g.val),
            (pinWireConst C σ wIn).getD (C'.evalWire x ⟨(foldWire g.val wIn hwIn
              (pinWireConst C σ wIn)).val, by
                have := (foldWire g.val wIn hwIn (pinWireConst C σ wIn)).isLt; omega⟩) =
              C.evalWire (ModelTransfer.pinInput σ x) ⟨wIn, by omega⟩ := by
          intro wIn hwIn
          have optGetNone : ∀ {o : Option Bool} (d : Bool), o = none → o.getD d = d :=
            fun _ h => by rw [h]; rfl
          have optGetSome : ∀ {o : Option Bool} {b : Bool} (d : Bool),
              o = some b → o.getD d = b := fun _ h => by rw [h]; rfl
          by_cases hNone : pinWireConst C σ wIn = none
          · have hget := optGetNone (C'.evalWire x ⟨(foldWire g.val wIn hwIn
                (pinWireConst C σ wIn)).val, by
                  have := (foldWire g.val wIn hwIn (pinWireConst C σ wIn)).isLt; omega⟩) hNone
            have hlt : wIn < w := by dsimp only [g] at hwIn; omega
            have hfw : (foldWire g.val wIn hwIn (pinWireConst C σ wIn)).val =
                (mapWire wIn (by omega)).val := by
              rw [hNone]
              by_cases h1 : wIn < N
              · cases hσ : σ ⟨wIn, h1⟩ <;> simp [foldWire, mapWire, h1, hσ]
              · simp [foldWire, mapWire, h1]
            have hfin : (⟨(foldWire g.val wIn hwIn (pinWireConst C σ wIn)).val, by
                have := (foldWire g.val wIn hwIn (pinWireConst C σ wIn)).isLt
                omega⟩ : Fin (n + C'.numGates)) = mapWire wIn (by omega) := Fin.ext hfw
            rw [hget, hfin]
            exact ih wIn hlt (by omega) hNone
          · obtain ⟨b, hb⟩ : ∃ b, pinWireConst C σ wIn = some b := by
              cases h : pinWireConst C σ wIn
              · exact absurd h hNone
              · exact ⟨_, rfl⟩
            have hget := optGetSome (C'.evalWire x ⟨(foldWire g.val wIn hwIn
                (pinWireConst C σ wIn)).val, by
                  have := (foldWire g.val wIn hwIn (pinWireConst C σ wIn)).isLt; omega⟩) hb
            rw [hget]
            exact (pinWireConst_some C σ wIn (by omega) b hb x).symm
        have ha := evalArg gate.in1.val gate.in1.isLt
        have hb := evalArg gate.in2.val gate.in2.isLt
        rw [ha, hb]
  exact hwire C.out.val C.out.isLt hOutNone

/-- Interface bundling `ModelTransfer.IsT4Verifier` semantics for `L.transferB M` and
`L.diagH M` at budget `s ≤ ⌊M^(3/2)⌋` (`proof.md §§T1–T5`). -/
structure TransferT4Instance (L : Superlinear.ComputationLangs) (M s : ℕ) where
  J : ℕ
  m : ℕ
  nParam : ℕ
  α : Type
  Param : Type
  hnPay : 1 ≤ M / 2
  hs : s + 1 ≤ Nat.floor ((M : ℝ) ^ ((3 : ℝ) / 2)) + 1
  verifyFn : Bool → (Fin (M / 2) → Bool) → (Fin J → Fin nParam → Bool) → Bool
  encodeMode0 : Fin J → α → Fin m → (Fin (M / 2) → Bool)
  encodeParam : Param → Fin nParam → Bool
  target : Fin J → α → Fin m → Bool
  GoodParam : Fin J → Param → Prop
  hV : ModelTransfer.IsT4Verifier verifyFn encodeMode0 encodeParam target (L.diagH M) GoodParam
  hdummy : Param
  hstep : ∀ j : ℕ,
    ModelTransfer.StageCovered (Nat.floor ((M : ℝ) ^ ((3 : ℝ) / 2)) + 1) encodeMode0 target j →
    (hj : j < J) → ∃ p : Param, GoodParam ⟨j, hj⟩ p
  C_B : ModelTransfer.B2Circuit (1 + (M / 2 + J * nParam))
  hCB_size : C_B.numGates ≤ s
  hCB_eval : ∀ (mode : Bool) (pay : Fin (M / 2) → Bool) (pbits : Fin J → Fin nParam → Bool),
    C_B.eval (ModelTransfer.vecConcat (fun _ : Fin 1 => mode)
      (ModelTransfer.vecConcat pay (ModelTransfer.packParams pbits))) = verifyFn mode pay pbits

/-- Hypothesis reducing `TransferB` circuits to `TransferT4Instance` via `T1–T5`. -/
def TransferT4BridgeHyp (L : Superlinear.ComputationLangs) : Prop :=
  ∃ M₁ : ℕ, ∀ M ≥ M₁, ∀ s : ℕ, s ≤ Nat.floor ((M : ℝ) ^ ((3 : ℝ) / 2)) →
    ModelTransfer.B2SizeLe (L.transferB M) s →
    Nonempty (TransferT4Instance L M s)

/-- Scope 4 bridge reduction: `TransferT4BridgeHyp computationLangs` implies
`TransferBridgeProp computationLangs` via `ModelTransfer.t4_transfer_theorem_T1`. -/
theorem transferBridgeProp_of_t4_verifier
    (hHyp : TransferT4BridgeHyp computationLangs) :
    TransferBridgeProp computationLangs := by
  obtain ⟨M₁, hM⟩ := hHyp
  refine ⟨M₁, fun M hMM₁ s hs hB => ?_⟩
  obtain ⟨inst⟩ := hM M hMM₁ s hs hB
  exact ModelTransfer.t4_transfer_theorem_T1 inst.hnPay inst.hs inst.verifyFn inst.encodeMode0
    inst.encodeParam inst.target (computationLangs.diagH M) inst.GoodParam inst.hV inst.hdummy
    inst.hstep inst.C_B inst.hCB_size inst.hCB_eval

/-- Unconditional witness-length bound `transferWitBound (dataLen N) ≤ W_bound N` for `N ≥ 4`. -/
theorem w_B_le_w_bound (N : ℕ) (_hN : 4 ≤ N) :
    transferWitBound (dataLen N) ≤ W_bound N := by
  have hMN : dataLen N ≤ N := Nat.sub_le N (progPrefixLen N)
  have hle : dataLen N + 2 ≤ N + 2 := by omega
  have h100 : (dataLen N + 2) ^ 100 ≤ (N + 2) ^ 100 :=
    pow_le_pow_left₀ (Nat.zero_le _) hle 100
  have h300 : (dataLen N + 2) ^ 300 ≤ (N + 2) ^ 300 :=
    pow_le_pow_left₀ (Nat.zero_le _) hle 300
  have h1_le : 1 ≤ (N + 2) ^ 100 := Nat.pow_pos (by omega)
  have hmul : (1 + (dataLen N + 2) ^ 100) * (dataLen N + 2) ^ 300 ≤
      (2 * (N + 2) ^ 100) * (N + 2) ^ 300 := by
    have hadd : 1 + (dataLen N + 2) ^ 100 ≤ 2 * (N + 2) ^ 100 :=
      le_trans (Nat.add_le_add h1_le h100) (le_of_eq (two_mul ((N + 2) ^ 100)).symm)
    exact Nat.mul_le_mul hadd h300
  have hN2 : 2 ≤ N + 2 := by omega
  have hadd_eq : 2 * (N + 2) ^ 100 * (N + 2) ^ 300 = 2 * (N + 2) ^ (100 + 300) := by
    rw [mul_assoc, ← pow_add]
  have h1 : 2 * (N + 2) ^ (100 + 300) ≤ (N + 2) * (N + 2) ^ (100 + 300) :=
    Nat.mul_le_mul_right _ hN2
  have h2 : (N + 2) * (N + 2) ^ (100 + 300) = (N + 2) ^ ((100 + 300) + 1) := by
    rw [← pow_succ']
  have h500 : (N + 2) ^ ((100 + 300) + 1) ≤ (N + 2) ^ 500 := by
    have h401 : (100 + 300) + 1 ≤ 500 := by decide
    exact pow_le_pow_right₀ (by omega) h401
  exact le_trans hmul (le_trans (le_of_eq hadd_eq) (le_trans h1 (le_trans (le_of_eq h2) h500)))

/-- Unconditional time bound `transferTimeBound (dataLen N) ≤ T_bound N` for `N ≥ 4`. -/
theorem t_B_le_t_bound (N : ℕ) (_hN : 4 ≤ N) :
    transferTimeBound (dataLen N) ≤ T_bound N := by
  have hMN : dataLen N ≤ N := Nat.sub_le N (progPrefixLen N)
  have h1200 : (dataLen N + 2) ^ 1200 ≤ (N + 2) ^ 1200 :=
    pow_le_pow_left₀ (Nat.zero_le _) (by omega) 1200
  have h1200_le : 1200 ≤ 10000 := by decide
  have hT : (N + 2) ^ 1200 ≤ (N + 2) ^ 10000 := pow_le_pow_right₀ (by omega) h1200_le
  exact le_trans h1200 hT

/-- Helper pinning map inserting a `progPrefixLen N`-bit program before `dataLen N` data bits. -/
def pinProgInputMap (N : ℕ) (prog : Fin (progPrefixLen N) → Bool) :
    Fin N → Fin (dataLen N) ⊕ Bool :=
  fun i =>
    if h : i.val < progPrefixLen N then Sum.inr (prog ⟨i.val, h⟩)
    else Sum.inl ⟨i.val - progPrefixLen N, by unfold dataLen; omega⟩

/-- Interface for `ProgramsFitInLProp` Part 2: Program 2 `runVM` simulation of `transferB`
within `W_bound N` witness length and `T_bound N` steps. -/
def TransferProg2SimHyp (L : Superlinear.ComputationLangs) : Prop :=
  ∃ N₂ : ℕ, ∀ N ≥ N₂, 4 ≤ N ∧ 1 ≤ dataLen N ∧
    ∃ prog : Fin (progPrefixLen N) → Bool,
      ∀ x : Fin (dataLen N) → Bool,
        (∃ w : List Bool, w.length ≤ W_bound N ∧
          verifierAccepts N (ModelTransfer.pinInput (pinProgInputMap N prog) x) w = true) ↔
        L.transferB (dataLen N) x = true

/-- Scope 4 bridge reduction: `TransferProg2SimHyp L` implies `ProgramsFitInLProp` Part 2 via
`ModelTransfer.pinCircuit`. -/
theorem programsFitInL_part2_of_prog2_sim {L : Superlinear.ComputationLangs}
    (hSim : TransferProg2SimHyp L) :
    ∃ N₂ : ℕ, ∀ N ≥ N₂, ∀ s : ℕ,
      ModelTransfer.B2SizeLe (L_NP N) s →
      ModelTransfer.B2SizeLe (L.transferB (dataLen N)) (s + 1) := by
  obtain ⟨N₂, hN⟩ := hSim
  refine ⟨N₂, fun N hNN₂ s ⟨C, hCs, hCe⟩ => ?_⟩
  obtain ⟨hN4, hM1, prog, heq⟩ := hN N hNN₂
  refine ⟨ModelTransfer.pinCircuit hM1 C (pinProgInputMap N prog), ?_, fun x => ?_⟩
  · rw [ModelTransfer.pinCircuit_numGates]
    exact Nat.add_le_add_right hCs 1
  · rw [ModelTransfer.pinCircuit_eval, hCe]
    apply Bool.eq_iff_iff.mpr
    rw [L_NP_eq_true_iff]
    constructor
    · rintro ⟨_, hex⟩
      exact (heq x).mp hex
    · intro htb
      exact ⟨hN4, (heq x).mpr htb⟩

end Superlinear.ComputationBridge
