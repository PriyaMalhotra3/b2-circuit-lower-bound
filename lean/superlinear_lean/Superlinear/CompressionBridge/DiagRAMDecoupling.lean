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

/-!
# Diagonalization RAM Execution Decoupling (`proof.md §Diag 2–4`)

Formalizes sequential 16-register RAM execution `runRAMSeq` over `stepRAMMicro`, the
paired trace variable space `PairedTraceVars`, and the `F_2` parity-decoupling theorem
`sum_paired_diagH_eq_sum_runRAMSeq` equating the paired diagonalization trace sum to the
sequential RAM execution sum over choice bits, together with a `checkJobStreamWith qLang`
lifting lemma for encoded valid jobs.
-/

@[expose] public section

namespace Superlinear
namespace CompressionBridge

open ComputationBridge

/-! ### §1: Sequential 16-Register RAM Execution (`runRAMSeq`) -/

/-- Number of sequential RAM microsteps in `[R * A, R * u - R * u / 16)`. -/
abbrev ramSeqNumSteps (R A u : ℕ) : ℕ :=
  R * u - R * u / 16 - R * A

/-- One sequential RAM microstep, supplying `readVal` from `Dc` or `workMem` and updating
`workMem` and `outMem` on writes. -/
def runRAMSeqStep (w R A u rowNum : ℕ) (Dc : Fin (R * A) → ℕ) (choiceBit : Bool)
    (st : RAMState) (workMem outMem : ℕ → ℕ) :
    Option (RAMState × (ℕ → ℕ) × (ℕ → ℕ)) :=
  let readVal :=
    if st.padded then 0
    else if st.phase.val < 5 then
      let addr := st.pc + st.phase.val
      if h : addr < R * A then Dc ⟨addr, h⟩ else 0
    else
      match decodeRAMOpcode (st.buf 0) with
      | some RAMOpcode.loadDescr =>
        if hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16 then
          let addr := st.regs ⟨st.buf 2, hxyz.2.1⟩
          if h : addr < R * A then Dc ⟨addr, h⟩ else 0
        else 0
      | some RAMOpcode.loadWork =>
        if hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16 then
          workMem (ramWordMask w (st.regs ⟨st.buf 2, hxyz.2.1⟩))
        else 0
      | _ => 0
  match stepRAMMicro w R A u rowNum choiceBit readVal st with
  | none => none
  | some (st', probe) =>
    let workMem' :=
      if probe.reg = MemRegion.work ∧ probe.isWrite then
        Function.update workMem probe.addr probe.val
      else workMem
    let outMem' :=
      if probe.reg = MemRegion.out ∧ probe.isWrite then
        Function.update outMem probe.addr probe.val
      else outMem
    some (st', workMem', outMem')

/-- Sequential prefix execution of the first `k` microsteps starting from `ramInitState`. -/
def runRAMPrefix (w R A u : ℕ) (Dc : Fin (R * A) → ℕ)
    (ch : Fin (ramSeqNumSteps R A u) → Bool) :
    ℕ → Option (RAMState × (ℕ → ℕ) × (ℕ → ℕ))
  | 0 => some (ramInitState, fun _ => 0, fun _ => 0)
  | k + 1 =>
    if hk : k < ramSeqNumSteps R A u then
      match runRAMPrefix w R A u Dc ch k with
      | none => none
      | some (st, workMem, outMem) =>
        runRAMSeqStep w R A u (R * A + k) Dc (ch ⟨k, hk⟩) st workMem outMem
    else none

/-- Recursive loop for `runRAMSeq` from `stepIdx` through `simEnd - 1`. -/
def runRAMSeqLoop (w R A u : ℕ) (Dc : Fin (R * A) → ℕ)
    (ch : Fin (R * u - R * u / 16 - R * A) → Bool)
    (stepIdx : ℕ) (st : RAMState) (workMem outMem : ℕ → ℕ) : Option (ℕ → ℕ) :=
  let numSteps := R * u - R * u / 16 - R * A
  if h : stepIdx < numSteps then
    match runRAMSeqStep w R A u (R * A + stepIdx) Dc (ch ⟨stepIdx, h⟩) st workMem outMem with
    | none => none
    | some (st', workMem', outMem') =>
      if stepIdx + 1 = numSteps then
        if st'.halted = some true then some outMem' else none
      else
        runRAMSeqLoop w R A u Dc ch (stepIdx + 1) st' workMem' outMem'
  else none
termination_by (R * u - R * u / 16 - R * A) - stepIdx

/-- Sequential 16-register RAM execution over `stepRAMMicro` from `ramInitState` at chronological
row `R * A` with empty `workMem`/`outMem`, checking `st'.halted = some true` at `simEnd - 1`. -/
def runRAMSeq (w R A u : ℕ) (Dc : Fin (R * A) → ℕ)
    (ch : Fin (R * u - R * u / 16 - R * A) → Bool) : Option (ℕ → ℕ) :=
  runRAMSeqLoop w R A u Dc ch 0 ramInitState (fun _ => 0) (fun _ => 0)

theorem runRAMSeqLoop_eq_prefix (w R A u : ℕ) (Dc : Fin (R * A) → ℕ)
    (ch : Fin (ramSeqNumSteps R A u) → Bool) :
    ∀ d : ℕ, ∀ k < ramSeqNumSteps R A u, ramSeqNumSteps R A u - k = d →
      ∀ st workMem outMem,
        runRAMPrefix w R A u Dc ch k = some (st, workMem, outMem) →
        runRAMSeqLoop w R A u Dc ch k st workMem outMem =
          match runRAMPrefix w R A u Dc ch (ramSeqNumSteps R A u) with
          | none => none
          | some (stEnd, _, outEnd) =>
            if stEnd.halted = some true then some outEnd else none := by
  intro d
  induction d with
  | zero =>
    intro k hk hd
    omega
  | succ d ih =>
    intro k hk hd st workMem outMem hpre
    rw [runRAMSeqLoop.eq_def, dif_pos hk]
    have hnext : runRAMPrefix w R A u Dc ch (k + 1) =
        runRAMSeqStep w R A u (R * A + k) Dc (ch ⟨k, hk⟩) st workMem outMem := by
      rw [runRAMPrefix, dif_pos hk, hpre]
    cases hstep : runRAMSeqStep w R A u (R * A + k) Dc (ch ⟨k, hk⟩) st workMem outMem with
    | none =>
      rw [hstep] at hnext
      have hnone : ∀ m, k + 1 ≤ m → m ≤ ramSeqNumSteps R A u →
          runRAMPrefix w R A u Dc ch m = none := by
        intro m hm1 hm2
        induction m with
        | zero => omega
        | succ m ih_m =>
          rcases Nat.eq_or_lt_of_le hm1 with heq | hlt
          · rw [← heq]; exact hnext
          · rw [runRAMPrefix, dif_pos (by omega), ih_m (by omega) (by omega)]
      rw [hnone (ramSeqNumSteps R A u) (by omega) le_rfl]
    | some res =>
      rcases res with ⟨st', workMem', outMem'⟩
      rw [hstep] at hnext
      dsimp only
      by_cases hlast : k + 1 = R * u - R * u / 16 - R * A
      · rw [if_pos hlast]
        change (if st'.halted = some true then some outMem' else none) = _
        dsimp only [ramSeqNumSteps]
        rw [← hlast, hnext]
      · rw [if_neg hlast]
        dsimp only [ramSeqNumSteps] at *
        exact ih (k + 1) (by omega) (by omega) st' workMem' outMem' hnext

theorem runRAMSeq_eq_prefix (w R A u : ℕ) (Dc : Fin (R * A) → ℕ)
    (ch : Fin (ramSeqNumSteps R A u) → Bool) (hpos : 0 < ramSeqNumSteps R A u) :
    runRAMSeq w R A u Dc ch =
      match runRAMPrefix w R A u Dc ch (ramSeqNumSteps R A u) with
      | none => none
      | some (stEnd, _, outEnd) =>
        if stEnd.halted = some true then some outEnd else none :=
  runRAMSeqLoop_eq_prefix w R A u Dc ch (ramSeqNumSteps R A u) 0 hpos rfl
    ramInitState (fun _ => 0) (fun _ => 0) rfl

/-! ### §2: Paired Trace Variables, `pairedInput`, and Bit-Encoding Lemmas -/

/-- Paired diagonalization trace variables: `copy1 = copy2` per `(i, j, d)` (`localBits`)
and `sends = recvs` across `diagMaskList L` mates (`commBits`). -/
structure PairedTraceVars (w R u L : ℕ) where
  localBits : Fin R → Fin u → Fin (31 + 5 * Compression.bitonicLayerCount L) → Fin w → Bool
  commBits : Fin R → Fin u → Fin (2 * L - 1) →
    Fin (31 + 5 * Compression.bitonicLayerCount L) → Fin w → Bool

/-- Equivalence decomposing `PairedTraceVars` into its two function components. -/
def pairedTraceVarsEquiv (w R u L : ℕ) :
    PairedTraceVars w R u L ≃
      (Fin R → Fin u → Fin (31 + 5 * Compression.bitonicLayerCount L) → Fin w → Bool) ×
      (Fin R → Fin u → Fin (2 * L - 1) →
        Fin (31 + 5 * Compression.bitonicLayerCount L) → Fin w → Bool) where
  toFun x := (x.localBits, x.commBits)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (w R u L : ℕ) : Fintype (PairedTraceVars w R u L) := by
  letI : Fintype (Fin (31 + 5 * Compression.bitonicLayerCount L) → Fin w → Bool) := inferInstance
  letI : Fintype (Fin u → Fin (31 + 5 * Compression.bitonicLayerCount L) → Fin w → Bool) :=
    inferInstance
  letI : Fintype (Fin R → Fin u → Fin (31 + 5 * Compression.bitonicLayerCount L) → Fin w → Bool) :=
    inferInstance
  letI : Fintype (Fin (2 * L - 1) →
      Fin (31 + 5 * Compression.bitonicLayerCount L) → Fin w → Bool) := inferInstance
  letI : Fintype (Fin u → Fin (2 * L - 1) →
      Fin (31 + 5 * Compression.bitonicLayerCount L) → Fin w → Bool) := inferInstance
  letI : Fintype (Fin R → Fin u → Fin (2 * L - 1) →
      Fin (31 + 5 * Compression.bitonicLayerCount L) → Fin w → Bool) := inferInstance
  exact Fintype.ofEquiv _ (pairedTraceVarsEquiv w R u L).symm

/-- Trace bit at relative bit offset `tOff` for processor `i` in `pairedInput`. -/
def pairedTraceBit (w R u L : ℕ) (x : PairedTraceVars w R u L) (i : Fin R)
    (tOff : ℕ) : Bool :=
  let rowWords := 31 + 5 * Compression.bitonicLayerCount L
  let wordPos := tOff / w
  let bitIdx := tOff % w
  let slotPos := wordPos / rowWords
  let d := wordPos % rowWords
  let j := slotPos / (4 * L)
  let slot := slotPos % (4 * L)
  if h : 0 < L ∧ j < u ∧ d < rowWords ∧ bitIdx < w then
    let jFin : Fin u := ⟨j, h.2.1⟩
    let dFin : Fin rowWords := ⟨d, h.2.2.1⟩
    let bFin : Fin w := ⟨bitIdx, h.2.2.2⟩
    if slot < 2 then
      x.localBits i jFin dFin bFin
    else
      let m := (slot - 2) / 2
      if hm : m < 2 * L - 1 then
        if slot % 2 = 0 then
          x.commBits i jFin ⟨m, hm⟩ dFin bFin
        else
          let mask := (diagMaskList L).getD m 0
          let rMate := (i.val + R * j) ^^^ mask
          if hRu : 0 < R ∧ 0 < u then
            let iMate : Fin R := ⟨(rMate % (R * u)) % R, Nat.mod_lt _ hRu.1⟩
            let jMate : Fin u :=
              ⟨(rMate % (R * u)) / R,
                (Nat.div_lt_iff_lt_mul hRu.1).mpr
                  (Nat.mul_comm u R ▸ Nat.mod_lt _ (Nat.mul_pos hRu.2 hRu.1))⟩
            x.commBits iMate jMate ⟨m, hm⟩ dFin bFin
          else false
      else false
  else false

/-- Embed header `(R, A, u, i)`, descriptor `Dc`, paired trace bits `x`, and trailing zero
padding for processor `i : Fin R` into `Fin (M / 2) → Bool`. -/
def pairedInput (M w R A u L : ℕ) (Dc : Fin (R * A) → ℕ)
    (x : PairedTraceVars w R u L) (i : Fin R) : Fin (M / 2) → Bool :=
  fun idx =>
    let rowWords := 31 + 5 * Compression.bitonicLayerCount L
    let hdrBits := (4 + A) * w
    let traceBits := 4 * L * u * rowWords * w
    if idx.val < 4 * w then
      let wordIdx := idx.val / w
      let bitIdx := idx.val % w
      let wordVal :=
        if wordIdx = 0 then R
        else if wordIdx = 1 then A
        else if wordIdx = 2 then u
        else i.val
      wordVal.testBit (w - 1 - bitIdx)
    else if idx.val < hdrBits then
      let a := (idx.val - 4 * w) / w
      let bitIdx := (idx.val - 4 * w) % w
      if ha : i.val + R * a < R * A then
        (Dc ⟨i.val + R * a, ha⟩).testBit (w - 1 - bitIdx)
      else false
    else if idx.val < hdrBits + traceBits then
      pairedTraceBit w R u L x i (idx.val - hdrBits)
    else false

/-- Big-endian decoding of `Fin w → Bool` as an integer `< 2 ^ w`. -/
def readBigEndianFin (w : ℕ) (f : Fin w → Bool) : ℕ :=
  readBigEndian w (fun k => if hk : k < w then f ⟨k, hk⟩ else false) 0

theorem readBigEndian_lt_two_pow :
    ∀ (len : ℕ) (f : ℕ → Bool) (off : ℕ), readBigEndian len f off < 2 ^ len
  | 0, _, _ => by simp [readBigEndian]
  | len + 1, f, off => by
    have ih := readBigEndian_lt_two_pow len f (off + 1)
    unfold readBigEndian
    rw [pow_succ']
    cases f off <;> simp <;> omega

theorem readBigEndianFin_lt (w : ℕ) (f : Fin w → Bool) : readBigEndianFin w f < 2 ^ w :=
  readBigEndian_lt_two_pow w _ 0

theorem readBigEndian_congr :
    ∀ (len : ℕ) (f g : ℕ → Bool) (off1 off2 : ℕ),
      (∀ k < len, f (off1 + k) = g (off2 + k)) →
      readBigEndian len f off1 = readBigEndian len g off2
  | 0, _, _, _, _, _ => rfl
  | len + 1, f, g, off1, off2, h => by
    unfold readBigEndian
    have h0 := h 0 (Nat.zero_lt_succ len)
    simp only [Nat.add_zero] at h0
    rw [h0, readBigEndian_congr len f g (off1 + 1) (off2 + 1) (fun k hk => by
      simpa [Nat.add_comm 1 k, Nat.add_assoc] using h (k + 1) (Nat.succ_lt_succ hk))]

theorem readBigEndian_inj_aux :
    ∀ (len : ℕ) (f g : ℕ → Bool) (off : ℕ),
      readBigEndian len f off = readBigEndian len g off →
      ∀ k < len, f (off + k) = g (off + k)
  | 0, _, _, _, _, k, hk => by omega
  | len + 1, f, g, off, heq, k, hk => by
    unfold readBigEndian at heq
    dsimp only at heq
    have hlt1 := readBigEndian_lt_two_pow len f (off + 1)
    have hlt2 := readBigEndian_lt_two_pow len g (off + 1)
    have h0 : f off = g off := by
      cases hf : f off <;> cases hg : g off
      · rfl
      · simp [hf, hg] at heq; omega
      · simp [hf, hg] at heq; omega
      · rfl
    have htail : readBigEndian len f (off + 1) = readBigEndian len g (off + 1) := by
      rw [h0] at heq
      omega
    rcases k with _ | k'
    · simpa using h0
    · have ih := readBigEndian_inj_aux len f g (off + 1) htail k' (by omega)
      simpa [Nat.add_comm 1 k', Nat.add_assoc] using ih

theorem readBigEndianFin_inj {w : ℕ} {f g : Fin w → Bool}
    (h : readBigEndianFin w f = readBigEndianFin w g) : f = g := by
  funext k
  have h1 := readBigEndian_inj_aux w _ _ 0 h k.val k.isLt
  simpa [k.isLt] using h1

/-- Equivalence between `Fin w → Bool` and `Fin (2 ^ w)` via `readBigEndianFin`. -/
def bigEndianEquiv (w : ℕ) : (Fin w → Bool) ≃ Fin (2 ^ w) where
  toFun f := ⟨readBigEndianFin w f, readBigEndianFin_lt w f⟩
  invFun n k := n.val.testBit (w - 1 - k.val)
  left_inv f := by
    apply readBigEndianFin_inj
    apply readBigEndian_encode (readBigEndianFin_lt w f)
    intro k hk
    simp [hk]
  right_inv n := by
    ext
    exact readBigEndian_encode n.isLt _ 0 (fun k hk => by simp [hk])

theorem isPow2Bool_iff {n : ℕ} :
    isPow2Bool n = true ↔ 0 < n ∧ 2 ^ Nat.clog 2 n = n := by
  simp [isPow2Bool, Bool.and_eq_true]

theorem bitonicSchedule_succ (L : ℕ) :
    bitonicSchedule (L + 1) =
      bitonicSchedule L ++
        ((List.range (L + 1)).reverse).map (fun strideBit => (L, strideBit)) := by
  simp [bitonicSchedule, List.range_succ, List.flatMap_append]

theorem bitonicSchedule_length (L : ℕ) :
    (bitonicSchedule L).length = Compression.bitonicLayerCount L := by
  induction L with
  | zero => simp [bitonicSchedule, Compression.bitonicLayerCount]
  | succ L ih =>
    rw [bitonicSchedule_succ, List.length_append, ih, List.length_map,
      List.length_reverse, List.length_range]
    unfold Compression.bitonicLayerCount
    have hmul : (L + 1) * (L + 2) = L * (L + 1) + 2 * (L + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    rw [show L + 1 + 1 = L + 2 by rfl, hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

theorem mem_tail_range {L j : ℕ} (hj1 : 1 ≤ j) (hjL : j < L) :
    j ∈ (List.range L).tail := by
  rw [List.mem_iff_getElem]
  refine ⟨j - 1, ?_, ?_⟩
  · simp; omega
  · simp; omega

theorem mem_diagMaskList_iff {L mask : ℕ} (hL : 1 ≤ L) :
    mask ∈ diagMaskList L ↔ mask ∈ Compression.diagMasks L := by
  unfold diagMaskList Compression.diagMasks
  simp only [List.mem_append, List.mem_map, List.mem_range, Finset.mem_union,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · left; exact ⟨j, hj, rfl⟩
    · right
      have hmem : j ∈ List.range L := List.mem_of_mem_tail hj
      rw [List.mem_range] at hmem
      exact ⟨j, hmem, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · left; exact ⟨j, hj, rfl⟩
    · cases j with
      | zero =>
        left; exact ⟨0, hL, by decide⟩
      | succ j' =>
        right
        exact ⟨j' + 1, mem_tail_range (by omega) hj, rfl⟩

/-! ### §3: Decoded Header/Slot Lemmas and `commBits` Elimination -/

theorem diagMaskSlot_of_mem {L mask : ℕ} (hL : 1 ≤ L) (hm : mask ∈ Compression.diagMasks L) :
    ∃ m : Fin (2 * L - 1),
      diagMaskSlot L mask = some m ∧ (diagMaskList L).getD m.val 0 = mask := by
  have hmem : mask ∈ diagMaskList L := (mem_diagMaskList_iff hL).mpr hm
  have hidx : (diagMaskList L).idxOf mask < 2 * L - 1 := by
    rw [← diagMaskList_length hL]
    exact List.idxOf_lt_length_of_mem hmem
  refine ⟨⟨(diagMaskList L).idxOf mask, hidx⟩, ?_, ?_⟩
  · unfold diagMaskSlot
    rw [dif_pos hidx]
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [diagMaskList_length hL]; exact hidx)]
    exact List.getElem_idxOf (by rw [diagMaskList_length hL]; exact hidx)

theorem diagMaskList_bounds {L : ℕ} (hL : 1 ≤ L) :
    ∀ m : Fin (2 * L - 1),
      0 < (diagMaskList L).getD m.val 0 ∧ (diagMaskList L).getD m.val 0 < 2 ^ L := by
  intro m
  have hm_lt : m.val < (diagMaskList L).length := by rw [diagMaskList_length hL]; exact m.isLt
  have hmem : (diagMaskList L).getD m.val 0 ∈ diagMaskList L := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt]
    exact List.getElem_mem hm_lt
  rw [mem_diagMaskList_iff hL] at hmem
  obtain ⟨_, h0, _, _⟩ := diag_xor_masks_cover_all hL
  have hpos : 0 < (diagMaskList L).getD m.val 0 :=
    Nat.pos_of_ne_zero (fun h => h0 (h ▸ hmem))
  refine ⟨hpos, ?_⟩
  unfold Compression.diagMasks at hmem
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hmem
  rcases hmem with ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
  · rw [← heq]
    exact Nat.pow_lt_pow_right (by decide) hj
  · rw [← heq]
    have hp : 2 ^ (j + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    omega

/-- Valid parameter bundle for `diagHWithOracle` decoupling proofs. -/
private structure ValidDiagParams where
  M : ℕ
  w : ℕ
  R : ℕ
  A : ℕ
  u : ℕ
  L : ℕ
  Dc : Fin (R * A) → ℕ
  hn : 64 ≤ M / 2
  hw : w = 64 * Nat.clog 2 (M / 2 + 2)
  h4w : 4 * w ≤ M / 2
  hR : isPow2Bool R = true
  hA : isPow2Bool A = true
  hu : isPow2Bool u = true
  hRn : R ≤ M / 2
  hAn : A ≤ M / 2
  hun : u ≤ M / 2
  hu16 : 16 ≤ u
  hAu : A ≤ u / 16
  hL : L = Nat.clog 2 R + Nat.clog 2 u
  hfit : (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2
  hDc : ∀ a : Fin (R * A), Dc a < 2 ^ w

private theorem ValidDiagParams.R_pos (P : ValidDiagParams) : 0 < P.R :=
  (isPow2Bool_iff.mp P.hR).1

private theorem ValidDiagParams.A_pos (P : ValidDiagParams) : 0 < P.A :=
  (isPow2Bool_iff.mp P.hA).1

private theorem ValidDiagParams.u_pos (P : ValidDiagParams) : 0 < P.u :=
  (isPow2Bool_iff.mp P.hu).1

private theorem ValidDiagParams.w_pos (P : ValidDiagParams) : 0 < P.w := by
  have h1 : 1 < P.M / 2 + 2 := by have := P.hn; omega
  have h2 : 0 < Nat.clog 2 (P.M / 2 + 2) := Nat.clog_pos (by decide) h1
  rw [P.hw]
  exact Nat.mul_pos (by decide) h2

private theorem ValidDiagParams.Ru_eq_pow (P : ValidDiagParams) : P.R * P.u = 2 ^ P.L := by
  have hR2 := (isPow2Bool_iff.mp P.hR).2
  have hu2 := (isPow2Bool_iff.mp P.hu).2
  rw [P.hL, pow_add, hR2, hu2]

private theorem ValidDiagParams.L_pos (P : ValidDiagParams) : 1 ≤ P.L := by
  have hu4 : 4 ≤ Nat.clog 2 P.u :=
    le_trans (by decide : 4 ≤ Nat.clog 2 16) (Nat.clog_mono_right 2 P.hu16)
  rw [P.hL]
  omega

private theorem ValidDiagParams.sixteen_dvd_u (P : ValidDiagParams) : 16 ∣ P.u := by
  have hu2 := (isPow2Bool_iff.mp P.hu).2
  have h4 : 4 ≤ Nat.clog 2 P.u :=
    le_trans (by decide : 4 ≤ Nat.clog 2 16) (Nat.clog_mono_right 2 P.hu16)
  rw [← hu2]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h4
  rw [hk, pow_add]
  exact ⟨2 ^ k, by rw [show (2 ^ 4 : ℕ) = 16 by decide, Nat.mul_comm]⟩

private theorem ValidDiagParams.n_lt_two_pow_w (P : ValidDiagParams) :
    P.M / 2 + 2 ≤ 2 ^ P.w :=
  le_trans (Nat.le_pow_clog (by decide) _)
    (Nat.pow_le_pow_right (by decide)
      (by rw [P.hw]; exact Nat.le_mul_of_pos_left _ (by decide)))

private theorem ValidDiagParams.n_sq_lt_two_pow_w (P : ValidDiagParams) :
    (P.M / 2) * (P.M / 2) < 2 ^ P.w := by
  have h1 : P.M / 2 + 2 ≤ 2 ^ Nat.clog 2 (P.M / 2 + 2) := Nat.le_pow_clog (by decide) _
  have hlt : P.M / 2 < 2 ^ Nat.clog 2 (P.M / 2 + 2) := by omega
  have h2 : (P.M / 2) * (P.M / 2) <
      (2 ^ Nat.clog 2 (P.M / 2 + 2)) * (2 ^ Nat.clog 2 (P.M / 2 + 2)) :=
    Nat.mul_lt_mul'' hlt hlt
  have h3 : 2 ≤ 64 := by decide
  have h4 : (2 ^ Nat.clog 2 (P.M / 2 + 2)) * (2 ^ Nat.clog 2 (P.M / 2 + 2)) ≤ 2 ^ P.w := by
    rw [← pow_two, ← pow_mul, P.hw, Nat.mul_comm 64]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h3)
  exact lt_of_lt_of_le h2 h4

private theorem ValidDiagParams.Ru_lt_two_pow_w (P : ValidDiagParams) :
    P.R * P.u < 2 ^ P.w :=
  lt_of_le_of_lt (Nat.mul_le_mul P.hRn P.hun) P.n_sq_lt_two_pow_w

private theorem ValidDiagParams.RA_lt_simEnd (P : ValidDiagParams) :
    P.R * P.A < P.R * P.u - P.R * P.u / 16 := by
  have hdvd : 16 ∣ P.u := P.sixteen_dvd_u
  rcases hdvd with ⟨q, hq⟩
  have hq1 : 1 ≤ q := by
    have := P.hu16
    omega
  have hAu' : P.A ≤ q := by
    have := P.hAu
    rw [hq, Nat.mul_div_cancel_left _ (by decide)] at this
    exact this
  have hu16' : P.R * P.u / 16 = P.R * q := by
    rw [hq, ← Nat.mul_assoc, Nat.mul_comm P.R 16, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [hu16', hq, ← Nat.mul_sub_left_distrib]
  have hlt : P.A < 16 * q - q := by omega
  exact Nat.mul_lt_mul_of_pos_left hlt P.R_pos

private theorem ValidDiagParams.simEnd_eq (P : ValidDiagParams) :
    P.R * P.u - P.R * P.u / 16 = P.R * (P.u - P.u / 16) := by
  rcases P.sixteen_dvd_u with ⟨q, hq⟩
  have hu16' : P.R * P.u / 16 = P.R * q := by
    rw [hq, ← Nat.mul_assoc, Nat.mul_comm P.R 16, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [hu16', hq, Nat.mul_div_cancel_left _ (by decide), Nat.mul_sub_left_distrib]

private theorem ValidDiagParams.U16_eq (P : ValidDiagParams) :
    P.R * P.u / 16 = P.R * (P.u / 16) := by
  rcases P.sixteen_dvd_u with ⟨q, hq⟩
  rw [hq, ← Nat.mul_assoc, Nat.mul_comm P.R 16, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]

private theorem readFinBE_pairedInput_header (P : ValidDiagParams)
    (x : PairedTraceVars P.w P.R P.u P.L) (i : Fin P.R) :
    readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w 0 = P.R ∧
    readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w P.w = P.A ∧
    readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w (2 * P.w) = P.u ∧
    readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w (3 * P.w) = i.val := by
  have hwpos : 0 < P.w := P.w_pos
  have h4w := P.h4w
  have hR_lt : P.R < 2 ^ P.w := lt_of_le_of_lt P.hRn (lt_of_lt_of_le (by omega) P.n_lt_two_pow_w)
  have hA_lt : P.A < 2 ^ P.w := lt_of_le_of_lt P.hAn (lt_of_lt_of_le (by omega) P.n_lt_two_pow_w)
  have hu_lt : P.u < 2 ^ P.w := lt_of_le_of_lt P.hun (lt_of_lt_of_le (by omega) P.n_lt_two_pow_w)
  have hi_lt : i.val < 2 ^ P.w := lt_trans i.isLt hR_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply readBigEndian_encode hR_lt
    intro k hk
    have hlt : k < P.M / 2 := by omega
    rw [Nat.zero_add, dif_pos hlt]
    unfold pairedInput
    have hk4 : k < 4 * P.w := by omega
    rw [if_pos hk4]
    have hdiv : k / P.w = 0 := Nat.div_eq_of_lt hk
    have hmod : k % P.w = k := Nat.mod_eq_of_lt hk
    simp [hdiv, hmod]
  · apply readBigEndian_encode hA_lt
    intro k hk
    have hlt : P.w + k < P.M / 2 := by omega
    rw [dif_pos hlt]
    unfold pairedInput
    have hk4 : P.w + k < 4 * P.w := by omega
    rw [if_pos hk4]
    have hdiv : (P.w + k) / P.w = 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ hwpos, Nat.div_eq_of_lt hk]
    have hmod : (P.w + k) % P.w = k := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hk]
    simp [hdiv, hmod]
  · apply readBigEndian_encode hu_lt
    intro k hk
    have hlt : 2 * P.w + k < P.M / 2 := by omega
    rw [dif_pos hlt]
    unfold pairedInput
    have hk4 : 2 * P.w + k < 4 * P.w := by omega
    rw [if_pos hk4]
    have hdiv : (2 * P.w + k) / P.w = 2 := by
      rw [Nat.add_comm, Nat.mul_comm 2 P.w, Nat.add_mul_div_left _ _ hwpos, Nat.div_eq_of_lt hk]
    have hmod : (2 * P.w + k) % P.w = k := by
      rw [Nat.mul_comm 2 P.w, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk]
    simp [hdiv, hmod]
  · apply readBigEndian_encode hi_lt
    intro k hk
    have hlt : 3 * P.w + k < P.M / 2 := by omega
    rw [dif_pos hlt]
    unfold pairedInput
    have hk4 : 3 * P.w + k < 4 * P.w := by omega
    rw [if_pos hk4]
    have hdiv : (3 * P.w + k) / P.w = 3 := by
      rw [Nat.add_comm, Nat.mul_comm 3 P.w, Nat.add_mul_div_left _ _ hwpos, Nat.div_eq_of_lt hk]
    have hmod : (3 * P.w + k) % P.w = k := by
      rw [Nat.mul_comm 3 P.w, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk]
    simp [hdiv, hmod]

private theorem readFinBE_pairedInput_descr (P : ValidDiagParams)
    (x : PairedTraceVars P.w P.R P.u P.L) (i : Fin P.R) {a : ℕ} (ha : a < P.A) :
    readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w ((4 + a) * P.w) =
      P.Dc ⟨i.val + P.R * a, by
        have : P.R * a + P.R = P.R * (a + 1) := by rw [Nat.mul_add, Nat.mul_one]
        have : P.R * (a + 1) ≤ P.R * P.A := Nat.mul_le_mul_left P.R ha
        omega⟩ := by
  have hwpos : 0 < P.w := P.w_pos
  have ha_lt : i.val + P.R * a < P.R * P.A := by
    have : P.R * a + P.R = P.R * (a + 1) := by rw [Nat.mul_add, Nat.mul_one]
    have : P.R * (a + 1) ≤ P.R * P.A := Nat.mul_le_mul_left P.R ha
    omega
  apply readBigEndian_encode (P.hDc ⟨i.val + P.R * a, ha_lt⟩)
  intro k hk
  have hhdr : (4 + a) * P.w + k < (4 + P.A) * P.w := by
    have h1 : (4 + a) * P.w + P.w = (4 + a + 1) * P.w := by simp only [Nat.add_mul, Nat.one_mul]
    have h2 : (4 + a + 1) * P.w ≤ (4 + P.A) * P.w := Nat.mul_le_mul_right _ (by omega)
    omega
  have hlt : (4 + a) * P.w + k < P.M / 2 := by
    have := P.hfit
    omega
  rw [dif_pos hlt]
  unfold pairedInput
  have hge4 : ¬ (4 + a) * P.w + k < 4 * P.w := by
    have : 4 * P.w ≤ (4 + a) * P.w := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [if_neg hge4, if_pos hhdr]
  have hsub : (4 + a) * P.w + k - 4 * P.w = a * P.w + k := by
    rw [Nat.add_mul]
    omega
  rw [hsub, Nat.add_comm (a * P.w) k, Nat.mul_comm a P.w,
    Nat.add_mul_div_left _ _ hwpos, Nat.div_eq_of_lt hk, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  simp [ha_lt]

private theorem pairedInput_padOk (P : ValidDiagParams)
    (x : PairedTraceVars P.w P.R P.u P.L) (i : Fin P.R) :
    ((List.finRange (P.M / 2)).all fun idx =>
      if (4 + P.A) * P.w + 4 * P.L * P.u * (31 + 5 * Compression.bitonicLayerCount P.L) * P.w ≤
          idx.val then
        !pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i idx
      else true) = true := by
  rw [List.all_eq_true]
  intro idx _
  split_ifs with hle
  · unfold pairedInput
    dsimp only
    have h1 : ¬ idx.val < 4 * P.w := by
      have : 4 * P.w ≤ (4 + P.A) * P.w := Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : ¬ idx.val < (4 + P.A) * P.w := by omega
    have h3 : ¬ idx.val < (4 + P.A) * P.w +
        4 * P.L * P.u * (31 + 5 * Compression.bitonicLayerCount P.L) * P.w := by omega
    simp [h1, h2, h3]
  · rfl

private theorem readFinBE_pairedInput_slot (P : ValidDiagParams)
    (x : PairedTraceVars P.w P.R P.u P.L) (i : Fin P.R)
    (j : Fin P.u) (slot : ℕ) (hslot : slot < 4 * P.L)
    (d : Fin (31 + 5 * Compression.bitonicLayerCount P.L)) :
    let rowWords := 31 + 5 * Compression.bitonicLayerCount P.L
    let hdrBits := (4 + P.A) * P.w
    let word := readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
      (hdrBits + ((j.val * (4 * P.L) + slot) * rowWords + d.val) * P.w)
    (slot < 2 → word = readBigEndianFin P.w (x.localBits i j d)) ∧
    (∀ m : Fin (2 * P.L - 1), slot = 2 + 2 * m.val →
      word = readBigEndianFin P.w (x.commBits i j m d)) ∧
    (∀ m : Fin (2 * P.L - 1), slot = 3 + 2 * m.val →
      let mask := (diagMaskList P.L).getD m.val 0
      let rMate := (i.val + P.R * j.val) ^^^ mask
      let iMate : Fin P.R := ⟨(rMate % (P.R * P.u)) % P.R, Nat.mod_lt _ P.R_pos⟩
      let jMate : Fin P.u :=
        ⟨(rMate % (P.R * P.u)) / P.R,
          (Nat.div_lt_iff_lt_mul P.R_pos).mpr
            (Nat.mul_comm P.u P.R ▸ Nat.mod_lt _ (Nat.mul_pos P.u_pos P.R_pos))⟩
      word = readBigEndianFin P.w (x.commBits iMate jMate m d)) := by
  intro rowWords hdrBits word
  have hwpos : 0 < P.w := P.w_pos
  have hLpos : 0 < P.L := P.L_pos
  have hwordPos_lt : (j.val * (4 * P.L) + slot) * rowWords + d.val <
      4 * P.L * P.u * rowWords := by
    have h1 : j.val * (4 * P.L) + slot < (j.val + 1) * (4 * P.L) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (j.val + 1) * (4 * P.L) ≤ P.u * (4 * P.L) :=
      Nat.mul_le_mul_right _ j.isLt
    have hsp : j.val * (4 * P.L) + slot + 1 ≤ 4 * P.L * P.u := by
      rw [Nat.mul_comm (4 * P.L) P.u]; omega
    have h3 : (j.val * (4 * P.L) + slot) * rowWords + rowWords =
        (j.val * (4 * P.L) + slot + 1) * rowWords := by
      simp only [Nat.add_mul, Nat.one_mul]
    have h4 : (j.val * (4 * P.L) + slot + 1) * rowWords ≤ 4 * P.L * P.u * rowWords :=
      Nat.mul_le_mul_right _ hsp
    have hd : d.val < rowWords := d.isLt
    omega
  have hbit : ∀ k (hk : k < P.w),
      (if h : hdrBits + ((j.val * (4 * P.L) + slot) * rowWords + d.val) * P.w + k < P.M / 2
       then pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i ⟨_, h⟩
       else false) =
      if slot < 2 then x.localBits i j d ⟨k, hk⟩
      else
        let m := (slot - 2) / 2
        if hm : m < 2 * P.L - 1 then
          if slot % 2 = 0 then x.commBits i j ⟨m, hm⟩ d ⟨k, hk⟩
          else
            let mask := (diagMaskList P.L).getD m 0
            let rMate := (i.val + P.R * j.val) ^^^ mask
            let iMate : Fin P.R := ⟨(rMate % (P.R * P.u)) % P.R, Nat.mod_lt _ P.R_pos⟩
            let jMate : Fin P.u :=
              ⟨(rMate % (P.R * P.u)) / P.R,
                (Nat.div_lt_iff_lt_mul P.R_pos).mpr
                  (Nat.mul_comm P.u P.R ▸ Nat.mod_lt _ (Nat.mul_pos P.u_pos P.R_pos))⟩
            x.commBits iMate jMate ⟨m, hm⟩ d ⟨k, hk⟩
        else false := by
    intro k hk
    set wp := (j.val * (4 * P.L) + slot) * rowWords + d.val
    have htOff_lt : wp * P.w + k < 4 * P.L * P.u * rowWords * P.w := by
      have h1 : wp * P.w + P.w = (wp + 1) * P.w := by simp only [Nat.add_mul, Nat.one_mul]
      have h2 : (wp + 1) * P.w ≤ 4 * P.L * P.u * rowWords * P.w :=
        Nat.mul_le_mul_right _ hwordPos_lt
      omega
    have hltM : hdrBits + wp * P.w + k < P.M / 2 := by
      have hfit' := P.hfit
      change hdrBits + 4 * P.L * P.u * rowWords * P.w ≤ P.M / 2 at hfit'
      omega
    rw [dif_pos hltM]
    unfold pairedInput
    dsimp only
    have h4 : ¬ hdrBits + wp * P.w + k < 4 * P.w := by
      have : 4 * P.w ≤ hdrBits := Nat.mul_le_mul_right _ (by omega)
      omega
    have hhdr : ¬ hdrBits + wp * P.w + k < hdrBits := by omega
    have htot : hdrBits + wp * P.w + k <
        hdrBits + 4 * P.L * P.u * rowWords * P.w := by omega
    rw [if_neg h4, if_neg hhdr, if_pos htot]
    have hsub : hdrBits + wp * P.w + k - hdrBits = wp * P.w + k := by omega
    rw [hsub]
    unfold pairedTraceBit
    have hdiv_w : (wp * P.w + k) / P.w = wp := by
      rw [Nat.add_comm, Nat.mul_comm wp P.w, Nat.add_mul_div_left _ _ hwpos,
        Nat.div_eq_of_lt hk, Nat.zero_add]
    have hmod_w : (wp * P.w + k) % P.w = k := by
      rw [Nat.mul_comm wp P.w, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk]
    have hrw_pos : 0 < rowWords := by omega
    have hdiv_rw :
        wp / (31 + 5 * Compression.bitonicLayerCount P.L) = j.val * (4 * P.L) + slot := by
      dsimp only [wp]
      rw [Nat.add_comm, Nat.mul_comm _ rowWords]
      exact (Nat.add_mul_div_left _ _ hrw_pos).trans (by rw [Nat.div_eq_of_lt d.isLt, Nat.zero_add])
    have hmod_rw : wp % (31 + 5 * Compression.bitonicLayerCount P.L) = d.val := by
      dsimp only [wp]
      rw [Nat.mul_comm _ rowWords, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt d.isLt]
    have h4L_pos : 0 < 4 * P.L := by omega
    have hdiv_4L : (j.val * (4 * P.L) + slot) / (4 * P.L) = j.val := by
      rw [Nat.add_comm, Nat.mul_comm j.val (4 * P.L), Nat.add_mul_div_left _ _ h4L_pos,
        Nat.div_eq_of_lt hslot, Nat.zero_add]
    have hmod_4L : (j.val * (4 * P.L) + slot) % (4 * P.L) = slot := by
      rw [Nat.mul_comm j.val (4 * P.L), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hslot]
    have hcond : 0 < P.L ∧ j.val < P.u ∧ d.val < 31 + 5 * Compression.bitonicLayerCount P.L ∧
        k < P.w := ⟨hLpos, j.isLt, d.isLt, hk⟩
    simp only [hdiv_w, hmod_w, hdiv_rw, hmod_rw, hdiv_4L, hmod_4L, hcond, and_self, ↓reduceDIte,
      Fin.eta]
    by_cases hsl : slot < 2
    · simp [hsl]
    · simp only [hsl, ↓reduceIte]
      split_ifs with hm hmod2 hRu
      · rfl
      · rfl
      · exfalso; exact hRu ⟨P.R_pos, P.u_pos⟩
      · rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hsl
    dsimp only [word, readFinBE, readBigEndianFin]
    apply readBigEndian_congr
    intro k hk
    rw [Nat.zero_add, hbit k hk, if_pos hsl, dif_pos hk]
  · intro m hm
    have hsl2 : ¬ slot < 2 := by omega
    have hm_div : (slot - 2) / 2 = m.val := by omega
    have hm_mod : slot % 2 = 0 := by omega
    dsimp only [word, readFinBE, readBigEndianFin]
    apply readBigEndian_congr
    intro k hk
    rw [Nat.zero_add, hbit k hk, if_neg hsl2]
    simp only [hm_div, m.isLt, ↓reduceDIte, hm_mod, ↓reduceIte, Fin.eta, dif_pos hk]
  · intro m hm
    have hsl2 : ¬ slot < 2 := by omega
    have hm_div : (slot - 2) / 2 = m.val := by omega
    have hm_mod : slot % 2 ≠ 0 := by omega
    dsimp only [word, readFinBE, readBigEndianFin]
    apply readBigEndian_congr
    intro k hk
    rw [Nat.zero_add, hbit k hk, if_neg hsl2]
    simp only [hm_div, m.isLt, ↓reduceDIte, hm_mod, ↓reduceIte, Fin.eta, dif_pos hk]

/-- Row word count `31 + 5 * bitonicLayerCount L`. -/
abbrev diagRowWords (L : ℕ) : ℕ :=
  31 + 5 * Compression.bitonicLayerCount L

/-- Grid of local row words indexed by global chronological row `Fin (2 ^ L)` and word offset. -/
abbrev LocalDiagGrid (w L : ℕ) : Type :=
  Fin (2 ^ L) → Fin (diagRowWords L) → Fin (2 ^ w)

private def localRowVec (P : ValidDiagParams) (V : LocalDiagGrid P.w P.L) (r off : ℕ) : ℕ :=
  if hr : r < 2 ^ P.L then
    if hoff : off < diagRowWords P.L then (V ⟨r, hr⟩ ⟨off, hoff⟩).val else 0
  else 0

private def localRowCheck (P : ValidDiagParams) (V : LocalDiagGrid P.w P.L)
    (r : Fin (2 ^ P.L)) : Bool :=
  let numLayers := Compression.bitonicLayerCount P.L
  let sched := bitonicSchedule P.L
  let U := P.R * P.u
  let simEnd := U - U / 16
  let v : ℕ → ℕ := localRowVec P V r.val
  let rcvVec : ℕ → ℕ → ℕ := fun mask off =>
    match diagMaskSlot P.L mask with
    | none => 0
    | some _ => localRowVec P V (r.val ^^^ mask) off
  let machZero := (List.finRange 25).all fun f => decide (v f.val = 0)
  let ramOk :=
    match decodeProbeTuple v 25 with
    | none => false
    | some p0 =>
      if p0.rowNum ≠ r.val then false
      else if hrA : r.val < P.R * P.A then
        machZero && decide (p0 = ⟨MemRegion.descr, r.val, r.val, true, P.Dc ⟨r.val, hrA⟩⟩)
      else if simEnd ≤ r.val then
        let outIdx := r.val - simEnd
        machZero && decide (p0.reg = MemRegion.out ∧ p0.addr = outIdx ∧
          p0.isWrite = false ∧ p0.val < 2)
      else
        match decodeRAMStateVec v with
        | none => false
        | some st =>
          let initOk := if r.val = P.R * P.A then decide (st = ramInitState) else true
          match stepRAMMicro P.w P.R P.A P.u r.val (v 24 == 1) p0.val st with
          | none => false
          | some (st', expectedProbe) =>
            let probeOk := decide (p0 = expectedProbe)
            let nextOk :=
              if r.val + 1 < simEnd then
                match diagMaskSlot P.L (r.val ^^^ (r.val + 1)) with
                | none => false
                | some _ =>
                  match decodeRAMStateVec (rcvVec (r.val ^^^ (r.val + 1))) with
                  | none => false
                  | some stNext => decide (stNext = st')
              else decide (st'.halted = some true)
            initOk && probeOk && nextOk
  let layerCheck := (List.finRange numLayers).all fun lIdx =>
    let (spanBit, strideBit) := sched.getD lIdx.val (0, 0)
    let mask := 2 ^ strideBit
    match diagMaskSlot P.L mask,
          decodeProbeTuple v (25 + 5 * lIdx.val),
          decodeProbeTuple (rcvVec mask) (25 + 5 * lIdx.val),
          decodeProbeTuple v (25 + 5 * (lIdx.val + 1)) with
    | some _, some pSelf, some pMate, some pOut =>
      decide (pOut = probeCompareExchange P.w spanBit strideBit r.val pSelf pMate)
    | _, _, _, _ => false
  let sortedOk :=
    match decodeProbeTuple v (25 + 5 * numLayers) with
    | none => false
    | some pFinal =>
      let curVal := v (30 + 5 * numLayers)
      if r.val = 0 then
        sortedMemStepOk P.w false pFinal 0 pFinal curVal
      else
        match diagMaskSlot P.L ((r.val - 1) ^^^ r.val),
              decodeProbeTuple (rcvVec ((r.val - 1) ^^^ r.val)) (25 + 5 * numLayers) with
        | some _, some pPrev =>
          let prevCur := rcvVec ((r.val - 1) ^^^ r.val) (30 + 5 * numLayers)
          sortedMemStepOk P.w true pPrev prevCur pFinal curVal
        | _, _ => false
  ramOk && layerCheck && sortedOk

private def localOutCheck (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (P : ValidDiagParams) (V : LocalDiagGrid P.w P.L) (i : Fin P.R) : Bool :=
  checkJobStreamWith qOracle P.w (natRoot200 P.M)
    (fun j => if j < P.u / 16 then
      decide (localRowVec P V (P.R * (P.u - P.u / 16) + i.val + P.R * j) 29 % 2 = 1)
    else false) (P.u / 16) 0 (P.u / 16 + 1)

private def localGridEquiv (P : ValidDiagParams) :
    (Fin P.R → Fin P.u → Fin (diagRowWords P.L) → Fin P.w → Bool) ≃
      LocalDiagGrid P.w P.L where
  toFun loc r d :=
    bigEndianEquiv P.w (loc
      ⟨r.val % P.R, Nat.mod_lt _ P.R_pos⟩
      ⟨r.val / P.R, (Nat.div_lt_iff_lt_mul P.R_pos).mpr
        (by rw [Nat.mul_comm, P.Ru_eq_pow]; exact r.isLt)⟩ d)
  invFun V i j d :=
    (bigEndianEquiv P.w).symm (V
      ⟨i.val + P.R * j.val, by
        rw [← P.Ru_eq_pow]
        have h1 : i.val + P.R * j.val < P.R * (j.val + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ j.isLt)⟩ d)
  left_inv loc := by
    funext i j d
    have hmod : (i.val + P.R * j.val) % P.R = i.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have hdiv : (i.val + P.R * j.val) / P.R = j.val := by
      rw [Nat.add_mul_div_left _ _ P.R_pos, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    simp only [hmod, hdiv, Fin.eta, Equiv.symm_apply_apply]
  right_inv V := by
    funext r d
    have hre : r.val % P.R + P.R * (r.val / P.R) = r.val := by
      rw [Nat.add_comm, Nat.div_add_mod]
    simp only [Equiv.apply_symm_apply]
    congr 1
    ext
    exact hre

private theorem decodeProbeTuple_congr {v1 v2 : ℕ → ℕ} {off : ℕ}
    (h : ∀ k < 5, v1 (off + k) = v2 (off + k)) :
    decodeProbeTuple v1 off = decodeProbeTuple v2 off := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [decodeProbeTuple, h0, h1, h2, h3, h4]

private theorem decodeRAMStateVec_congr {v1 v2 : ℕ → ℕ}
    (h : ∀ k < 25, v1 k = v2 k) :
    decodeRAMStateVec v1 = decodeRAMStateVec v2 := by
  have h16 := h 16 (by decide)
  have h17 := h 17 (by decide)
  have h18 := h 18 (by decide)
  have h23 := h 23 (by decide)
  have h24 := h 24 (by decide)
  have hreg : (fun r : Fin 16 => v1 r.val) = (fun r : Fin 16 => v2 r.val) :=
    funext fun r => h r.val (by omega)
  have hbuf : (fun b : Fin 5 => v1 (18 + b.val)) = (fun b : Fin 5 => v2 (18 + b.val)) :=
    funext fun b => h (18 + b.val) (by omega)
  have hz1 : ((List.finRange 16).all fun r => decide (v1 r.val = 0)) =
      ((List.finRange 16).all fun r => decide (v2 r.val = 0)) := by
    congr 1; funext r; rw [h r.val (by omega)]
  have hz2 : ((List.finRange 5).all fun b => decide (v1 (18 + b.val) = 0)) =
      ((List.finRange 5).all fun b => decide (v2 (18 + b.val) = 0)) := by
    congr 1; funext b; rw [h (18 + b.val) (by omega)]
  have hz3 : ((List.finRange 5).all fun b =>
      if v1 17 ≤ b.val then decide (v1 (18 + b.val) = 0) else true) =
      ((List.finRange 5).all fun b =>
        if v2 17 ≤ b.val then decide (v2 (18 + b.val) = 0) else true) := by
    congr 1; funext b; rw [h17, h (18 + b.val) (by omega)]
  unfold decodeRAMStateVec
  dsimp only
  by_cases hph1 : v1 17 < 6 ∧ v1 23 < 2 ∧ v1 24 < 2
  · have hph2 : v2 17 < 6 ∧ v2 23 < 2 ∧ v2 24 < 2 := by
      rw [← h17, ← h23, ← h24]; exact hph1
    rw [dif_pos hph1, dif_pos hph2]
    by_cases hpad : (v1 23 == 1) = true
    · have hpad2 : (v2 23 == 1) = true := by rw [← h23]; exact hpad
      have hcond :
          (((List.finRange 16).all fun r => decide (v1 r.val = 0)) &&
            ((List.finRange 5).all fun b => decide (v1 (18 + b.val) = 0)) &&
            decide (v1 16 = 0 ∧ v1 17 = 0 ∧ v1 24 = 0)) =
          (((List.finRange 16).all fun r => decide (v2 r.val = 0)) &&
            ((List.finRange 5).all fun b => decide (v2 (18 + b.val) = 0)) &&
            decide (v2 16 = 0 ∧ v2 17 = 0 ∧ v2 24 = 0)) := by
        rw [hz1, hz2, h16, h17, h24]
      rw [if_pos hpad, if_pos hpad2, hcond]
    · have hpad2 : ¬ (v2 23 == 1) = true := by rw [← h23]; exact hpad
      have hcond :
          (((List.finRange 5).all fun b =>
              if v1 17 ≤ b.val then decide (v1 (18 + b.val) = 0) else true) &&
            (if (v1 24 == 1) = true then
              decide (v1 17 = 5) && decide (decodeRAMOpcode (v1 18) = some RAMOpcode.choice)
            else true)) =
          (((List.finRange 5).all fun b =>
              if v2 17 ≤ b.val then decide (v2 (18 + b.val) = 0) else true) &&
            (if (v2 24 == 1) = true then
              decide (v2 17 = 5) && decide (decodeRAMOpcode (v2 18) = some RAMOpcode.choice)
            else true)) := by
        rw [hz3, h24, h17, h18]
      rw [if_neg hpad, if_neg hpad2, hcond]
      by_cases hc :
          (((List.finRange 5).all fun b =>
              if v2 17 ≤ b.val then decide (v2 (18 + b.val) = 0) else true) &&
            (if (v2 24 == 1) = true then
              decide (v2 17 = 5) && decide (decodeRAMOpcode (v2 18) = some RAMOpcode.choice)
            else true)) = true
      · rw [if_pos hc, if_pos hc]
        apply congrArg some
        rw [RAMState.mk.injEq]
        exact ⟨hreg, h16, Fin.ext h17, hbuf, rfl, rfl⟩
      · rw [if_neg hc, if_neg hc]
  · have hph2 : ¬ (v2 17 < 6 ∧ v2 23 < 2 ∧ v2 24 < 2) := by
      rw [← h17, ← h23, ← h24]; exact hph1
    rw [dif_neg hph1, dif_neg hph2]

private theorem diagHWithOracle_pairedInput_eq (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (P : ValidDiagParams)
    (loc : Fin P.R → Fin P.u → Fin (diagRowWords P.L) → Fin P.w → Bool) (i : Fin P.R) :
    let x : PairedTraceVars P.w P.R P.u P.L := ⟨loc, fun i' j' _ d' b' => loc i' j' d' b'⟩
    let V := localGridEquiv P loc
    diagHWithOracle qOracle P.M (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) =
      ((List.finRange P.u).all (fun j =>
        localRowCheck P V ⟨i.val + P.R * j.val, by
          rw [← P.Ru_eq_pow]
          have h1 : i.val + P.R * j.val < P.R * (j.val + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ j.isLt)⟩) &&
       localOutCheck qOracle P V i) := by
  intro x V
  have hn64 : ¬ P.M / 2 < 64 := by have := P.hn; omega
  have h4w : 4 * P.w ≤ P.M / 2 := P.h4w
  have hdr := readFinBE_pairedInput_header P x i
  have hLpos := P.L_pos
  have hsched := bitonicSchedule_length P.L
  have hcond1 : isPow2Bool P.R && isPow2Bool P.A && isPow2Bool P.u &&
      decide (P.R ≤ P.M / 2 ∧ P.A ≤ P.M / 2 ∧ P.u ≤ P.M / 2 ∧
        16 ≤ P.u ∧ P.A ≤ P.u / 16 ∧ i.val < P.R) = true := by
    simp only [P.hR, P.hA, P.hu, Bool.true_and, decide_eq_true_eq]
    exact ⟨P.hRn, P.hAn, P.hun, P.hu16, P.hAu, i.isLt⟩
  have hcond2 : 1 ≤ P.L ∧ (bitonicSchedule P.L).length = Compression.bitonicLayerCount P.L ∧
      (4 + P.A) * P.w + 4 * P.L * P.u * (31 + 5 * Compression.bitonicLayerCount P.L) * P.w ≤
        P.M / 2 := ⟨hLpos, hsched, P.hfit⟩
  have hpad := pairedInput_padOk P x i
  have hcomm : diagXorCommCheck (L := P.L) (u := P.u) (rowWords := diagRowWords P.L)
      (fun j d => readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
        ((4 + P.A) * P.w + ((j.val * (4 * P.L) + 0) * diagRowWords P.L + d.val) * P.w))
      (fun j d => readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
        ((4 + P.A) * P.w + ((j.val * (4 * P.L) + 1) * diagRowWords P.L + d.val) * P.w))
      (fun j m d => readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
        ((4 + P.A) * P.w +
          ((j.val * (4 * P.L) + (2 + 2 * m.val)) * diagRowWords P.L + d.val) * P.w)) =
      true := by
    unfold diagXorCommCheck
    rw [List.all_eq_true]
    intro j _
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    refine ⟨fun d _ => ?_, fun m _ => ?_⟩
    · dsimp only
      have hc1 := (readFinBE_pairedInput_slot P x i j 0 (by omega) d).1 (by decide)
      have hc2 := (readFinBE_pairedInput_slot P x i j 1 (by omega) d).1 (by decide)
      rw [decide_eq_true_eq, hc1, hc2]
    · rw [List.all_eq_true]
      intro d _
      dsimp only
      have hc1 := (readFinBE_pairedInput_slot P x i j 0 (by omega) d).1 (by decide)
      have hs := (readFinBE_pairedInput_slot P x i j (2 + 2 * m.val) (by omega) d).2.1 m rfl
      rw [decide_eq_true_eq, hc1, hs]
  have hslot0 : ∀ j : Fin P.u, ∀ d : Fin (diagRowWords P.L),
      readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
        ((4 + P.A) * P.w + ((j.val * (4 * P.L) + 0) * diagRowWords P.L + d.val) * P.w) =
      localRowVec P V (i.val + P.R * j.val) d.val := by
    intro j d
    have hs := (readFinBE_pairedInput_slot P x i j 0 (by omega) d).1 (by decide)
    have hr : i.val + P.R * j.val < 2 ^ P.L := by
      rw [← P.Ru_eq_pow]
      have h1 : i.val + P.R * j.val < P.R * (j.val + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ j.isLt)
    have hmod : (i.val + P.R * j.val) % P.R = i.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have hdiv : (i.val + P.R * j.val) / P.R = j.val := by
      rw [Nat.add_mul_div_left _ _ P.R_pos, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    rw [hs]
    unfold localRowVec
    rw [dif_pos hr, dif_pos d.isLt]
    simp [V, x, localGridEquiv, bigEndianEquiv, hmod, hdiv]
  have hrcv : ∀ j : Fin P.u, ∀ mask : ℕ, ∀ m : Fin (2 * P.L - 1),
      diagMaskSlot P.L mask = some m → ∀ d : Fin (diagRowWords P.L),
      readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
        ((4 + P.A) * P.w +
          ((j.val * (4 * P.L) + (3 + 2 * m.val)) * diagRowWords P.L + d.val) * P.w) =
      localRowVec P V ((i.val + P.R * j.val) ^^^ mask) d.val := by
    intro j mask m hm d
    have hs := (readFinBE_pairedInput_slot P x i j (3 + 2 * m.val) (by omega) d).2.2 m rfl
    have hmask_eq : (diagMaskList P.L).getD m.val 0 = mask := by
      unfold diagMaskSlot at hm
      dsimp only at hm
      split_ifs at hm with hidx
      · injection hm with hm'
        rw [← hm', List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [diagMaskList_length hLpos]; exact hidx)]
        exact List.getElem_idxOf (by rw [diagMaskList_length hLpos]; exact hidx)
    have hmb := diagMaskList_bounds hLpos m
    rw [hmask_eq] at hmb
    have hr : i.val + P.R * j.val < 2 ^ P.L := by
      rw [← P.Ru_eq_pow]
      have h1 : i.val + P.R * j.val < P.R * (j.val + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ j.isLt)
    have hrM : (i.val + P.R * j.val) ^^^ mask < 2 ^ P.L := Nat.xor_lt_two_pow hr hmb.2
    have hrM_mod : ((i.val + P.R * j.val) ^^^ mask) % (P.R * P.u) =
        (i.val + P.R * j.val) ^^^ mask :=
      Nat.mod_eq_of_lt (by rw [P.Ru_eq_pow]; exact hrM)
    rw [hs]
    simp only [hmask_eq, hrM_mod]
    unfold localRowVec
    rw [dif_pos hrM, dif_pos d.isLt]
    simp [V, x, localGridEquiv, bigEndianEquiv]
  unfold diagHWithOracle
  dsimp only
  rw [← P.hw, if_neg hn64, if_pos h4w]
  generalize hR' : readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w 0 = R'
  generalize hA' : readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w P.w = A'
  generalize hu' : readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w (2 * P.w) = u'
  generalize hi' : readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w (3 * P.w) = i'
  rw [hdr.1] at hR'; rw [hdr.2.1] at hA'; rw [hdr.2.2.1] at hu'; rw [hdr.2.2.2] at hi'
  subst R'; subst A'; subst u'; subst i'
  simp only [P.hR, P.hA, P.hu, P.hRn, P.hAn, P.hun, P.hu16, P.hAu, i.isLt, and_self,
    decide_true, Bool.and_self, ↓reduceIte]
  rw [← P.hL, if_pos hcond2]
  have hpad' : ((List.finRange (P.M / 2)).all fun idx =>
      if (4 + P.A) * P.w + 4 * P.L * P.u * (31 + 5 * Compression.bitonicLayerCount P.L) * P.w ≤
          idx.val then
        !pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i idx
      else true) = true := hpad
  rw [hpad', hcomm, Bool.true_and, Bool.true_and]
  congr 1
  · congr 1; funext j
    have hv_eq : ∀ off (hoff : off < diagRowWords P.L),
        readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
          ((4 + P.A) * P.w + ((j.val * (4 * P.L) + 0) * diagRowWords P.L + off) * P.w) =
        localRowVec P V (i.val + P.R * j.val) off := fun off hoff => hslot0 j ⟨off, hoff⟩
    have hrcv_eq : ∀ mask off (hoff : off < diagRowWords P.L),
        (match diagMaskSlot P.L mask with
        | none => 0
        | some m => if hm : off < diagRowWords P.L then
            readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
              ((4 + P.A) * P.w +
                ((j.val * (4 * P.L) + (3 + 2 * m.val)) * diagRowWords P.L + off) * P.w)
          else 0) =
        (match diagMaskSlot P.L mask with
        | none => 0
        | some _ => localRowVec P V ((i.val + P.R * j.val) ^^^ mask) off) := by
      intro mask off hoff
      cases hm : diagMaskSlot P.L mask with
      | none => rfl
      | some m =>
        dsimp only
        rw [dif_pos hoff]
        exact hrcv j mask m hm ⟨off, hoff⟩
    have hrw_eq : diagRowWords P.L = 31 + 5 * Compression.bitonicLayerCount P.L := rfl
    have hm0 : ((List.finRange 25).all fun f => decide
        (readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
          ((4 + P.A) * P.w + ((j.val * (4 * P.L) + 0) * diagRowWords P.L + f.val) * P.w) = 0)) =
        ((List.finRange 25).all fun f =>
          decide (localRowVec P V (i.val + P.R * j.val) f.val = 0)) := by
      congr 1; funext f; rw [hv_eq f.val (by omega)]
    have hp0_eq := decodeProbeTuple_congr (v1 := fun off =>
        readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
          ((4 + P.A) * P.w + ((j.val * (4 * P.L) + 0) * diagRowWords P.L + off) * P.w))
      (v2 := localRowVec P V (i.val + P.R * j.val)) (off := 25)
      (fun k hk => hv_eq (25 + k) (by omega))
    have hst_eq := decodeRAMStateVec_congr (v1 := fun off =>
        readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
          ((4 + P.A) * P.w + ((j.val * (4 * P.L) + 0) * diagRowWords P.L + off) * P.w))
      (v2 := localRowVec P V (i.val + P.R * j.val)) (fun k hk => hv_eq k (by omega))
    have hv24 : readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
        ((4 + P.A) * P.w + ((j.val * (4 * P.L) + 0) * diagRowWords P.L + 24) * P.w) =
        localRowVec P V (i.val + P.R * j.val) 24 := hv_eq 24 (by omega)
    have hlay_eq : ∀ lIdx : Fin (Compression.bitonicLayerCount P.L),
        decodeProbeTuple (fun off =>
          readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
            ((4 + P.A) * P.w + ((j.val * (4 * P.L) + 0) * diagRowWords P.L + off) * P.w))
          (25 + 5 * lIdx.val) =
        decodeProbeTuple (localRowVec P V (i.val + P.R * j.val)) (25 + 5 * lIdx.val) :=
      fun lIdx => decodeProbeTuple_congr (fun k hk => hv_eq _ (by omega))
    have hlay_out_eq : ∀ lIdx : Fin (Compression.bitonicLayerCount P.L),
        decodeProbeTuple (fun off =>
          readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
            ((4 + P.A) * P.w + ((j.val * (4 * P.L) + 0) * diagRowWords P.L + off) * P.w))
          (25 + 5 * (lIdx.val + 1)) =
        decodeProbeTuple (localRowVec P V (i.val + P.R * j.val)) (25 + 5 * (lIdx.val + 1)) :=
      fun lIdx => decodeProbeTuple_congr (fun k hk => hv_eq _ (by omega))
    have hlay_mate_eq : ∀ lIdx : Fin (Compression.bitonicLayerCount P.L), ∀ mask : ℕ,
        decodeProbeTuple (fun off =>
          match diagMaskSlot P.L mask with
          | none => 0
          | some m => if hm : off < diagRowWords P.L then
              readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
                ((4 + P.A) * P.w +
                  ((j.val * (4 * P.L) + (3 + 2 * m.val)) * diagRowWords P.L + off) * P.w)
            else 0) (25 + 5 * lIdx.val) =
        decodeProbeTuple (fun off =>
          match diagMaskSlot P.L mask with
          | none => 0
          | some _ => localRowVec P V ((i.val + P.R * j.val) ^^^ mask) off)
          (25 + 5 * lIdx.val) :=
      fun lIdx mask => decodeProbeTuple_congr (fun k hk => hrcv_eq mask _ (by omega))
    have hfin_eq := decodeProbeTuple_congr (v1 := fun off =>
        readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
          ((4 + P.A) * P.w + ((j.val * (4 * P.L) + 0) * diagRowWords P.L + off) * P.w))
      (v2 := localRowVec P V (i.val + P.R * j.val))
      (off := 25 + 5 * Compression.bitonicLayerCount P.L)
      (fun k hk => hv_eq _ (by omega))
    have hcur_eq := hv_eq (30 + 5 * Compression.bitonicLayerCount P.L) (by omega)
    have hprev_eq := decodeProbeTuple_congr (v1 := fun off =>
        match diagMaskSlot P.L (((i.val + P.R * j.val) - 1) ^^^ (i.val + P.R * j.val)) with
        | none => 0
        | some m => if hm : off < diagRowWords P.L then
            readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
              ((4 + P.A) * P.w +
                ((j.val * (4 * P.L) + (3 + 2 * m.val)) * diagRowWords P.L + off) * P.w)
          else 0)
      (v2 := fun off =>
        match diagMaskSlot P.L (((i.val + P.R * j.val) - 1) ^^^ (i.val + P.R * j.val)) with
        | none => 0
        | some _ => localRowVec P V
          ((i.val + P.R * j.val) ^^^ (((i.val + P.R * j.val) - 1) ^^^ (i.val + P.R * j.val))) off)
      (off := 25 + 5 * Compression.bitonicLayerCount P.L)
      (fun k hk => hrcv_eq _ _ (by omega))
    have hpcur_eq := hrcv_eq (((i.val + P.R * j.val) - 1) ^^^ (i.val + P.R * j.val))
      (30 + 5 * Compression.bitonicLayerCount P.L) (by omega)
    have hnext_st := decodeRAMStateVec_congr (v1 := fun off =>
        match diagMaskSlot P.L ((i.val + P.R * j.val) ^^^ (i.val + P.R * j.val + 1)) with
        | none => 0
        | some m => if hm : off < diagRowWords P.L then
            readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
              ((4 + P.A) * P.w +
                ((j.val * (4 * P.L) + (3 + 2 * m.val)) * diagRowWords P.L + off) * P.w)
          else 0)
      (v2 := fun off =>
        match diagMaskSlot P.L ((i.val + P.R * j.val) ^^^ (i.val + P.R * j.val + 1)) with
        | none => 0
        | some _ => localRowVec P V
          ((i.val + P.R * j.val) ^^^ ((i.val + P.R * j.val) ^^^ (i.val + P.R * j.val + 1))) off)
      (fun k hk => hrcv_eq _ k (by omega))
    unfold localRowCheck
    dsimp only
    rw [hp0_eq, hm0, hst_eq, hv24]
    dsimp only [diagRowWords] at hnext_st hfin_eq hcur_eq hprev_eq hpcur_eq
    rw [hfin_eq, hcur_eq]
    have hram_dc : ∀ hrA : i.val + P.R * j.val < P.R * P.A,
        readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i) P.w
          ((4 + (i.val + P.R * j.val) / P.R) * P.w) =
        P.Dc ⟨i.val + P.R * j.val, hrA⟩ := by
      intro hrA
      have hdiv : (i.val + P.R * j.val) / P.R = j.val := by
        rw [Nat.add_mul_div_left _ _ P.R_pos, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
      have hjA : j.val < P.A := by
        by_contra hcon
        have hge : P.R * P.A ≤ P.R * j.val := Nat.mul_le_mul_left _ (Nat.le_of_not_lt hcon)
        omega
      rw [hdiv, readFinBE_pairedInput_descr P x i hjA]
    congr 1
    · congr 1
      · cases decodeProbeTuple (localRowVec P V (i.val + P.R * j.val)) 25 with
        | none => rfl
        | some p0 =>
          dsimp only
          by_cases hne : p0.rowNum ≠ i.val + P.R * j.val
          · rw [if_pos hne, if_pos hne]
          · rw [if_neg hne, if_neg hne]
            by_cases hrA : i.val + P.R * j.val < P.R * P.A
            · rw [if_pos hrA, dif_pos hrA]; simp only [hram_dc hrA]
            · rw [if_neg hrA, dif_neg hrA]
              by_cases hsim : P.R * P.u - P.R * P.u / 16 ≤ i.val + P.R * j.val
              · rw [if_pos hsim, if_pos hsim]
              · rw [if_neg hsim, if_neg hsim]
                cases decodeRAMStateVec (localRowVec P V (i.val + P.R * j.val)) with
                | none => rfl
                | some st =>
                  dsimp only
                  cases stepRAMMicro P.w P.R P.A P.u (i.val + P.R * j.val)
                      (localRowVec P V (i.val + P.R * j.val) 24 == 1) p0.val st with
                  | none => rfl
                  | some p =>
                    rcases p with ⟨st', expectedProbe⟩
                    dsimp only
                    congr 1
                    by_cases hnext : i.val + P.R * j.val + 1 < P.R * P.u - P.R * P.u / 16
                    · rw [if_pos hnext, if_pos hnext]
                      have hslot_eq := hnext_st
                      cases hm : diagMaskSlot P.L
                          ((i.val + P.R * j.val) ^^^ (i.val + P.R * j.val + 1)) with
                      | none => rfl
                      | some m =>
                        dsimp only at hslot_eq ⊢
                        simp only [hm] at hslot_eq
                        rw [hslot_eq]
                        cases decodeRAMStateVec (fun off => localRowVec P V
                            ((i.val + P.R * j.val) ^^^
                              ((i.val + P.R * j.val) ^^^ (i.val + P.R * j.val + 1))) off) <;>
                          rfl
                    · rw [if_neg hnext, if_neg hnext]
      · congr 1; funext lIdx
        dsimp only [diagRowWords] at hlay_eq hlay_mate_eq hlay_out_eq
        rw [hlay_eq lIdx, hlay_out_eq lIdx]
        have hmate := hlay_mate_eq lIdx (2 ^ ((bitonicSchedule P.L).getD lIdx.val (0, 0)).2)
        cases hm : diagMaskSlot P.L (2 ^ ((bitonicSchedule P.L).getD lIdx.val (0, 0)).2) with
        | none => rfl
        | some m =>
          dsimp only at hmate ⊢
          simp only [hm] at hmate
          rw [hmate]
          cases decodeProbeTuple (localRowVec P V (i.val + P.R * j.val)) (25 + 5 * lIdx.val) <;>
          cases decodeProbeTuple (fun off => localRowVec P V
              ((i.val + P.R * j.val) ^^^ 2 ^ ((bitonicSchedule P.L).getD lIdx.val (0, 0)).2) off)
              (25 + 5 * lIdx.val) <;>
          cases decodeProbeTuple (localRowVec P V (i.val + P.R * j.val))
              (25 + 5 * (lIdx.val + 1)) <;>
          rfl
    · cases decodeProbeTuple (localRowVec P V (i.val + P.R * j.val))
          (25 + 5 * Compression.bitonicLayerCount P.L) with
      | none => rfl
      | some pFinal =>
        dsimp only
        by_cases hr0 : i.val + P.R * j.val = 0
        · rw [if_pos hr0, if_pos hr0]
        · rw [if_neg hr0, if_neg hr0]
          have hp_eq := hprev_eq
          have hc_eq := hpcur_eq
          cases hm : diagMaskSlot P.L (((i.val + P.R * j.val) - 1) ^^^ (i.val + P.R * j.val)) with
          | none => rfl
          | some m =>
            dsimp only at hp_eq hc_eq ⊢
            simp only [hm] at hp_eq hc_eq
            rw [hp_eq, hc_eq]
            cases decodeProbeTuple (fun off => localRowVec P V
                ((i.val + P.R * j.val) ^^^
                  (((i.val + P.R * j.val) - 1) ^^^ (i.val + P.R * j.val))) off)
                (25 + 5 * Compression.bitonicLayerCount P.L) <;>
            rfl
  · unfold localOutCheck
    congr 2
    funext j
    by_cases hj : j < P.u / 16
    · rw [if_pos hj, if_pos hj]
      have hrow : P.u - P.u / 16 + j < P.u := by
        have := P.hu16
        omega
      rw [dif_pos hrow]
      have hs := hslot0 ⟨P.u - P.u / 16 + j, hrow⟩ ⟨29, by dsimp only [diagRowWords]; omega⟩
      dsimp only [diagRowWords] at hs
      have heq_r : i.val + P.R * (P.u - P.u / 16 + j) =
          P.R * (P.u - P.u / 16) + i.val + P.R * j := by
        rw [Nat.mul_add]; omega
      simp only [hs, heq_r]
    · rw [if_neg hj, if_neg hj]

private theorem diagHWithOracle_ne_comm_false
    (qOracle : (k : ℕ) → (Fin k → Bool) → Bool) (P : ValidDiagParams)
    (loc : Fin P.R → Fin P.u → Fin (diagRowWords P.L) → Fin P.w → Bool)
    (comm : Fin P.R → Fin P.u → Fin (2 * P.L - 1) → Fin (diagRowWords P.L) → Fin P.w → Bool)
    (hne : comm ≠ fun i' j' _ d' b' => loc i' j' d' b') :
    (∏ i : Fin P.R,
      if diagHWithOracle qOracle P.M (pairedInput P.M P.w P.R P.A P.u P.L P.Dc ⟨loc, comm⟩ i)
      then (1 : ZMod 2) else 0) = 0 := by
  have hex : ∃ i : Fin P.R, ∃ j : Fin P.u, ∃ m : Fin (2 * P.L - 1),
      ∃ d : Fin (diagRowWords P.L), comm i j m d ≠ loc i j d := by
    by_contra hall
    apply hne
    funext i j m d b
    by_contra hnb
    exact hall ⟨i, j, m, d, fun h => hnb (congr_fun h b)⟩
  rcases hex with ⟨i0, j0, m0, d0, hneq⟩
  refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
  set x : PairedTraceVars P.w P.R P.u P.L := ⟨loc, comm⟩
  have hcomm_false :
      diagXorCommCheck (L := P.L) (u := P.u) (rowWords := diagRowWords P.L)
        (fun j d => readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i0) P.w
          ((4 + P.A) * P.w + ((j.val * (4 * P.L) + 0) * diagRowWords P.L + d.val) * P.w))
        (fun j d => readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i0) P.w
          ((4 + P.A) * P.w + ((j.val * (4 * P.L) + 1) * diagRowWords P.L + d.val) * P.w))
        (fun j m d => readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i0) P.w
          ((4 + P.A) * P.w +
            ((j.val * (4 * P.L) + (2 + 2 * m.val)) * diagRowWords P.L + d.val) * P.w)) =
      false := by
    unfold diagXorCommCheck
    rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]
    intro hall
    have hj0 := hall j0 (List.mem_finRange j0)
    rw [Bool.and_eq_true, List.all_eq_true] at hj0
    have hm0 := (List.all_eq_true.mp hj0.2) m0 (List.mem_finRange m0)
    have hd0 := (List.all_eq_true.mp hm0) d0 (List.mem_finRange d0)
    rw [decide_eq_true_eq] at hd0
    dsimp only at hd0
    have hLpos := P.L_pos
    have hc1 := (readFinBE_pairedInput_slot P x i0 j0 0 (by omega) d0).1 (by decide)
    have hs := (readFinBE_pairedInput_slot P x i0 j0 (2 + 2 * m0.val) (by omega) d0).2.1 m0 rfl
    rw [hs, hc1] at hd0
    exact hneq (readBigEndianFin_inj hd0)
  have hdiag_false :
      diagHWithOracle qOracle P.M (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i0) = false := by
    have hn64 : ¬ P.M / 2 < 64 := by have := P.hn; omega
    have hdr := readFinBE_pairedInput_header P x i0
    have hLpos := P.L_pos
    have hsched := bitonicSchedule_length P.L
    have hcond1 : isPow2Bool P.R && isPow2Bool P.A && isPow2Bool P.u &&
        decide (P.R ≤ P.M / 2 ∧ P.A ≤ P.M / 2 ∧ P.u ≤ P.M / 2 ∧
          16 ≤ P.u ∧ P.A ≤ P.u / 16 ∧ i0.val < P.R) = true := by
      simp only [P.hR, P.hA, P.hu, Bool.true_and, decide_eq_true_eq]
      exact ⟨P.hRn, P.hAn, P.hun, P.hu16, P.hAu, i0.isLt⟩
    have hcond2 : 1 ≤ P.L ∧ (bitonicSchedule P.L).length = Compression.bitonicLayerCount P.L ∧
        (4 + P.A) * P.w + 4 * P.L * P.u * (31 + 5 * Compression.bitonicLayerCount P.L) * P.w ≤
          P.M / 2 := ⟨hLpos, hsched, P.hfit⟩
    unfold diagHWithOracle
    dsimp only
    rw [← P.hw, if_neg hn64, if_pos P.h4w]
    generalize hR' : readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i0) P.w 0 = R'
    generalize hA' : readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i0) P.w P.w = A'
    generalize hu' : readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i0) P.w (2 * P.w) = u'
    generalize hi' : readFinBE (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i0) P.w (3 * P.w) = i'
    rw [hdr.1] at hR'; rw [hdr.2.1] at hA'; rw [hdr.2.2.1] at hu'; rw [hdr.2.2.2] at hi'
    subst R'; subst A'; subst u'; subst i'
    simp only [P.hR, P.hA, P.hu, P.hRn, P.hAn, P.hun, P.hu16, P.hAu, i0.isLt, and_self,
      decide_true, Bool.and_self, ↓reduceIte]
    rw [← P.hL, if_pos hcond2]
    rw [hcomm_false]
    simp
  rw [hdiag_false]
  simp

private theorem sum_paired_diagH_eq_sum_local
    (qOracle : (k : ℕ) → (Fin k → Bool) → Bool) (P : ValidDiagParams) :
    (∑ x : PairedTraceVars P.w P.R P.u P.L,
      ∏ i : Fin P.R,
        if diagHWithOracle qOracle P.M (pairedInput P.M P.w P.R P.A P.u P.L P.Dc x i)
        then (1 : ZMod 2) else 0) =
    ∑ V : LocalDiagGrid P.w P.L,
      if (∀ r : Fin (2 ^ P.L), localRowCheck P V r = true) ∧
          (∀ i : Fin P.R, localOutCheck qOracle P V i = true)
      then (1 : ZMod 2) else 0 := by
  let _inst1 : Fintype (Fin (diagRowWords P.L) → Fin P.w → Bool) := inferInstance
  let _inst2 : Fintype (Fin P.u → Fin (diagRowWords P.L) → Fin P.w → Bool) := inferInstance
  let _inst3 : Fintype (Fin P.R → Fin P.u → Fin (diagRowWords P.L) → Fin P.w → Bool) :=
    inferInstance
  let _inst4 : Fintype (Fin (2 * P.L - 1) → Fin (diagRowWords P.L) → Fin P.w → Bool) :=
    inferInstance
  let _inst5 : Fintype (Fin P.u → Fin (2 * P.L - 1) → Fin (diagRowWords P.L) → Fin P.w → Bool) :=
    inferInstance
  let _inst6 : Fintype
      (Fin P.R → Fin P.u → Fin (2 * P.L - 1) → Fin (diagRowWords P.L) → Fin P.w → Bool) :=
    inferInstance
  refine (Fintype.sum_equiv (pairedTraceVarsEquiv P.w P.R P.u P.L) _
    (fun p => ∏ i : Fin P.R,
      if diagHWithOracle qOracle P.M
          (pairedInput P.M P.w P.R P.A P.u P.L P.Dc ⟨p.1, p.2⟩ i)
      then (1 : ZMod 2) else 0) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  have hcol : ∀ loc : Fin P.R → Fin P.u → Fin (diagRowWords P.L) → Fin P.w → Bool,
      (∑ comm : Fin P.R → Fin P.u → Fin (2 * P.L - 1) → Fin (diagRowWords P.L) → Fin P.w → Bool,
        ∏ i : Fin P.R,
          if diagHWithOracle qOracle P.M
              (pairedInput P.M P.w P.R P.A P.u P.L P.Dc ⟨loc, comm⟩ i)
          then (1 : ZMod 2) else 0) =
      ∏ i : Fin P.R,
        if diagHWithOracle qOracle P.M
            (pairedInput P.M P.w P.R P.A P.u P.L P.Dc
              ⟨loc, fun i' j' _ d' b' => loc i' j' d' b'⟩ i)
        then (1 : ZMod 2) else 0 := by
    intro loc
    refine Finset.sum_eq_single (fun i' j' _ d' b' => loc i' j' d' b')
      (fun comm _ hne => diagHWithOracle_ne_comm_false qOracle P loc comm hne)
      (fun h => absurd (Finset.mem_univ _) h)
  simp_rw [hcol]
  refine Fintype.sum_equiv (localGridEquiv P) _ _ fun loc => ?_
  have hprod : (∏ i : Fin P.R,
      if diagHWithOracle qOracle P.M
          (pairedInput P.M P.w P.R P.A P.u P.L P.Dc
            ⟨loc, fun i' j' _ d' b' => loc i' j' d' b'⟩ i)
      then (1 : ZMod 2) else 0) =
      if ∀ i : Fin P.R,
          diagHWithOracle qOracle P.M
            (pairedInput P.M P.w P.R P.A P.u P.L P.Dc
              ⟨loc, fun i' j' _ d' b' => loc i' j' d' b'⟩ i) = true
      then (1 : ZMod 2) else 0 := by
    by_cases h : ∀ i : Fin P.R,
        diagHWithOracle qOracle P.M
          (pairedInput P.M P.w P.R P.A P.u P.L P.Dc
            ⟨loc, fun i' j' _ d' b' => loc i' j' d' b'⟩ i) = true
    · rw [if_pos h]
      exact Finset.prod_eq_one (fun i _ => by rw [h i]; rfl)
    · rw [if_neg h]
      push Not at h
      rcases h with ⟨i0, hi0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
  rw [hprod]
  have hiff : (∀ i : Fin P.R,
      diagHWithOracle qOracle P.M
        (pairedInput P.M P.w P.R P.A P.u P.L P.Dc
          ⟨loc, fun i' j' _ d' b' => loc i' j' d' b'⟩ i) = true) ↔
      ((∀ r : Fin (2 ^ P.L), localRowCheck P (localGridEquiv P loc) r = true) ∧
       (∀ i : Fin P.R, localOutCheck qOracle P (localGridEquiv P loc) i = true)) := by
    simp_rw [diagHWithOracle_pairedInput_eq, Bool.and_eq_true, List.all_eq_true]
    constructor
    · intro h
      refine ⟨fun r => ?_, fun i => (h i).2⟩
      have hi : r.val % P.R < P.R := Nat.mod_lt _ P.R_pos
      have hj : r.val / P.R < P.u := (Nat.div_lt_iff_lt_mul P.R_pos).mpr
        (by rw [Nat.mul_comm, P.Ru_eq_pow]; exact r.isLt)
      have hr_eq : (⟨r.val % P.R + P.R * (r.val / P.R), by
          calc r.val % P.R + P.R * (r.val / P.R)
            _ < P.R * (r.val / P.R + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            _ ≤ P.R * P.u := Nat.mul_le_mul_left _ hj
            _ = 2 ^ P.L := P.Ru_eq_pow⟩ : Fin (2 ^ P.L)) = r := by
        ext; dsimp only; rw [Nat.add_comm, Nat.div_add_mod]
      have hrow := (h ⟨r.val % P.R, hi⟩).1 ⟨r.val / P.R, hj⟩ (List.mem_finRange _)
      simpa [hr_eq] using hrow
    · intro ⟨hrows, hout⟩ i
      exact ⟨fun j _ => hrows _, hout i⟩
  by_cases h : ∀ i : Fin P.R,
      diagHWithOracle qOracle P.M
        (pairedInput P.M P.w P.R P.A P.u P.L P.Dc
          ⟨loc, fun i' j' _ d' b' => loc i' j' d' b'⟩ i) = true
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

/-! ### §4: Bitonic Schedule Equivalence and `sortedMemCheck` Invariants -/

/-- Apply one bitonic compare-exchange layer `(spanBit, strideBit)` on `ProbeTuple` rows. -/
def applyProbeLayer (w : ℕ) {L : ℕ} (spanBit strideBit : ℕ) (h : strideBit < L)
    (v : Fin (2 ^ L) → ProbeTuple) : Fin (2 ^ L) → ProbeTuple :=
  fun r =>
    let mate : Fin (2 ^ L) :=
      ⟨r.val ^^^ 2 ^ strideBit,
        Nat.xor_lt_two_pow r.isLt (Nat.pow_lt_pow_right (by decide) h)⟩
    probeCompareExchange w spanBit strideBit r.val (v r) (v mate)

/-- Safe wrapper applying `applyProbeLayer` when `strideBit < L` and identity otherwise. -/
def applyProbeLayerSafe (w : ℕ) {L : ℕ} (spanBit strideBit : ℕ)
    (v : Fin (2 ^ L) → ProbeTuple) : Fin (2 ^ L) → ProbeTuple :=
  if h : strideBit < L then applyProbeLayer w spanBit strideBit h v else v

/-- Fold `applyProbeLayerSafe` over a schedule of `(spanBit, strideBit)` layers. -/
def applyProbeLayers (w : ℕ) {L : ℕ} (sched : List (ℕ × ℕ))
    (v : Fin (2 ^ L) → ProbeTuple) : Fin (2 ^ L) → ProbeTuple :=
  sched.foldl (fun acc p => applyProbeLayerSafe w p.1 p.2 acc) v

private theorem applyProbeLayers_append (w : ℕ) {L : ℕ} (s1 s2 : List (ℕ × ℕ))
    (v : Fin (2 ^ L) → ProbeTuple) :
    applyProbeLayers w (s1 ++ s2) v = applyProbeLayers w s2 (applyProbeLayers w s1 v) := by
  unfold applyProbeLayers
  exact List.foldl_append

private theorem probeKey3_probeCompareExchange (w spanBit strideBit r : ℕ)
    (vr vm : ProbeTuple) :
    probeKey3 w (probeCompareExchange w spanBit strideBit r vr vm) =
      if ((!r.testBit strideBit) == (!r.testBit (spanBit + 1))) then
        min (probeKey3 w vr) (probeKey3 w vm)
      else max (probeKey3 w vr) (probeKey3 w vm) := by
  unfold probeCompareExchange
  dsimp only
  cases htk : ((!r.testBit strideBit) == (!r.testBit (spanBit + 1)))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hle : probeKey3 w vr ≤ probeKey3 w vm
    · simp only [hle, ↓reduceIte, Nat.max_eq_right hle]
    · simp only [hle, ↓reduceIte]
      have hgt : probeKey3 w vm ≤ probeKey3 w vr := Nat.le_of_not_le hle
      exact (Nat.max_eq_left hgt).symm
  · simp only [↓reduceIte]
    by_cases hle : probeKey3 w vr ≤ probeKey3 w vm
    · simp only [hle, ↓reduceIte, Nat.min_eq_left hle]
    · simp only [hle, ↓reduceIte]
      have hgt : probeKey3 w vm ≤ probeKey3 w vr := Nat.le_of_not_le hle
      exact (Nat.min_eq_right hgt).symm

private theorem probeKey3_applyProbeLayer (w : ℕ) {L : ℕ} (spanBit strideBit : ℕ)
    (h : strideBit < L) (v : Fin (2 ^ L) → ProbeTuple) :
    (fun r => probeKey3 w (applyProbeLayer w spanBit strideBit h v r)) =
      Compression.bitonicLayer spanBit strideBit h (fun r => probeKey3 w (v r)) := by
  funext r
  unfold applyProbeLayer Compression.bitonicLayer
  exact probeKey3_probeCompareExchange w spanBit strideBit r.val _ _

private theorem probeKey3_applyProbeLayers_merge (w : ℕ) {L : ℕ} (spanBit : ℕ)
    (hspan : spanBit < L) :
    ∀ j (hj : j ≤ spanBit) (v : Fin (2 ^ L) → ProbeTuple),
      (fun r => probeKey3 w (applyProbeLayers w
        (((List.range (j + 1)).reverse).map fun s => (spanBit, s)) v r)) =
      Compression.bitonicMerge spanBit hspan j hj (fun r => probeKey3 w (v r))
  | 0, hj, v => by
    have hlt : 0 < L := Nat.lt_of_le_of_lt hj hspan
    have hsched : ((List.range 1).reverse.map fun s => (spanBit, s)) = [(spanBit, 0)] := rfl
    rw [hsched]
    unfold applyProbeLayers
    simp only [List.foldl_cons, List.foldl_nil, applyProbeLayerSafe, dif_pos hlt]
    exact probeKey3_applyProbeLayer w spanBit 0 hlt v
  | j + 1, hj, v => by
    have hlt : j + 1 < L := Nat.lt_of_le_of_lt hj hspan
    have hrev : (List.range (j + 1 + 1)).reverse = (j + 1) :: (List.range (j + 1)).reverse := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [hrev, List.map_cons]
    unfold applyProbeLayers
    rw [List.foldl_cons]
    rw [applyProbeLayerSafe, dif_pos hlt]
    rw [show Compression.bitonicMerge spanBit hspan (j + 1) hj (fun r => probeKey3 w (v r)) =
        Compression.bitonicMerge spanBit hspan j (Nat.le_of_lt hj)
          (Compression.bitonicLayer spanBit (j + 1) hlt (fun r => probeKey3 w (v r))) from rfl]
    rw [← probeKey3_applyProbeLayer w spanBit (j + 1) hlt v]
    exact probeKey3_applyProbeLayers_merge w spanBit hspan j (Nat.le_of_lt hj) _

private theorem probeKey3_applyProbeLayers_prefix (w : ℕ) {L : ℕ} :
    ∀ m (hm : m ≤ L) (v : Fin (2 ^ L) → ProbeTuple),
      (fun r => probeKey3 w (applyProbeLayers w (bitonicSchedule m) v r)) =
      Compression.bitonicSortPrefix m hm (fun r => probeKey3 w (v r))
  | 0, _, v => by
    simp [bitonicSchedule, applyProbeLayers, Compression.bitonicSortPrefix]
  | m + 1, hm, v => by
    have hlt : m < L := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
    rw [bitonicSchedule_succ, applyProbeLayers_append]
    rw [show Compression.bitonicSortPrefix (m + 1) hm (fun r => probeKey3 w (v r)) =
        Compression.bitonicMerge m hlt m (le_refl m)
          (Compression.bitonicSortPrefix m (Nat.le_of_lt hm) (fun r => probeKey3 w (v r)))
        from rfl]
    rw [← probeKey3_applyProbeLayers_prefix w m (Nat.le_of_lt hm) v]
    exact probeKey3_applyProbeLayers_merge w m hlt m (le_refl m) _

private theorem probeKey3_applyProbeLayers_schedule (w L : ℕ) (v : Fin (2 ^ L) → ProbeTuple) :
    (fun r => probeKey3 w (applyProbeLayers w (bitonicSchedule L) v r)) =
      Compression.bitonicSort (fun r => probeKey3 w (v r)) :=
  probeKey3_applyProbeLayers_prefix w L (le_refl L) v

private theorem mate_involutive {L strideBit : ℕ} (h : strideBit < L) (r : Fin (2 ^ L)) :
    let mate : Fin (2 ^ L) → Fin (2 ^ L) := fun s =>
      ⟨s.val ^^^ 2 ^ strideBit,
        Nat.xor_lt_two_pow s.isLt (Nat.pow_lt_pow_right (by decide) h)⟩
    mate (mate r) = r := by
  intro mate
  ext
  dsimp only [mate]
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem mate_ne {L strideBit : ℕ} (h : strideBit < L) (r : Fin (2 ^ L)) :
    (⟨r.val ^^^ 2 ^ strideBit,
      Nat.xor_lt_two_pow r.isLt (Nat.pow_lt_pow_right (by decide) h)⟩ : Fin (2 ^ L)) ≠ r := by
  intro heq
  have hval : r.val ^^^ 2 ^ strideBit = r.val := congrArg Fin.val heq
  have htb := congrArg (fun x : ℕ => x.testBit strideBit) hval
  rw [Nat.testBit_xor, Nat.testBit_two_pow_self] at htb
  cases hr : r.val.testBit strideBit <;> simp [hr] at htb

private theorem applyProbeLayer_perm_of_inj (w : ℕ) {L : ℕ} (spanBit strideBit : ℕ)
    (h : strideBit < L) (hne : strideBit ≠ spanBit + 1)
    (v : Fin (2 ^ L) → ProbeTuple)
    (hinj : Function.Injective (fun r => probeKey3 w (v r))) :
    ∃ σ : Equiv.Perm (Fin (2 ^ L)), applyProbeLayer w spanBit strideBit h v = v ∘ σ := by
  let mate : Fin (2 ^ L) → Fin (2 ^ L) := fun s =>
    ⟨s.val ^^^ 2 ^ strideBit, Nat.xor_lt_two_pow s.isLt (Nat.pow_lt_pow_right (by decide) h)⟩
  let f : Fin (2 ^ L) → Fin (2 ^ L) := fun r =>
    if applyProbeLayer w spanBit strideBit h v r = v r then r else mate r
  have hmate_span : ∀ s : Fin (2 ^ L),
      (mate s).val.testBit (spanBit + 1) = s.val.testBit (spanBit + 1) := by
    intro s
    dsimp only [mate]
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    simp [hne]
  have hmate_stride : ∀ s : Fin (2 ^ L),
      (mate s).val.testBit strideBit = !(s.val.testBit strideBit) := by
    intro s
    dsimp only [mate]
    rw [Nat.testBit_xor, Nat.testBit_two_pow_self]
    cases s.val.testBit strideBit <;> rfl
  have hval_eq : ∀ r, applyProbeLayer w spanBit strideBit h v r = v (f r) := by
    intro r
    dsimp only [f]
    by_cases heq : applyProbeLayer w spanBit strideBit h v r = v r
    · rw [if_pos heq, heq]
    · rw [if_neg heq]
      unfold applyProbeLayer probeCompareExchange at heq ⊢
      dsimp only at heq ⊢
      split_ifs at heq ⊢ <;> first | exact absurd rfl heq | rfl
  have hinv : ∀ r, f (f r) = r := by
    intro r
    dsimp only [f]
    by_cases heq : applyProbeLayer w spanBit strideBit h v r = v r
    · simp [heq]
    · rw [if_neg heq]
      have hne_key : probeKey3 w (v r) ≠ probeKey3 w (v (mate r)) :=
        fun hk => (mate_ne h r).symm (hinj hk)
      have hne_v : v r ≠ v (mate r) := fun hv => hne_key (congrArg (probeKey3 w) hv)
      have hm_eq : applyProbeLayer w spanBit strideBit h v (mate r) = v r := by
        have hmi : (⟨(mate r).val ^^^ 2 ^ strideBit,
            Nat.xor_lt_two_pow (mate r).isLt (Nat.pow_lt_pow_right (by decide) h)⟩ :
            Fin (2 ^ L)) = r := mate_involutive h r
        have hmd : (⟨r.val ^^^ 2 ^ strideBit,
            Nat.xor_lt_two_pow r.isLt (Nat.pow_lt_pow_right (by decide) h)⟩ :
            Fin (2 ^ L)) = mate r := rfl
        simp only [applyProbeLayer, probeCompareExchange] at heq ⊢
        rw [hmate_span r, hmate_stride r, hmi]
        rw [hmd] at heq
        have htm : ((!(!r.val.testBit strideBit)) == (!r.val.testBit (spanBit + 1))) =
            !((!r.val.testBit strideBit) == (!r.val.testBit (spanBit + 1))) := by
          cases r.val.testBit strideBit <;> cases r.val.testBit (spanBit + 1) <;> rfl
        rw [htm]
        cases htk : ((!r.val.testBit strideBit) == (!r.val.testBit (spanBit + 1))) <;>
        rcases lt_or_gt_of_ne hne_key with hlt | hlt
        · rw [htk] at heq
          rw [Bool.not_false, if_pos rfl, if_neg (not_le_of_gt hlt)]
        · rw [htk] at heq
          rw [if_neg Bool.false_ne_true, if_neg (not_le_of_gt hlt)] at heq
          exact absurd rfl heq
        · rw [htk] at heq
          rw [if_pos rfl, if_pos (le_of_lt hlt)] at heq
          exact absurd rfl heq
        · rw [htk] at heq
          rw [Bool.not_true, if_neg Bool.false_ne_true, if_pos (le_of_lt hlt)]
      rw [hm_eq, if_neg hne_v]
      exact mate_involutive h r
  refine ⟨⟨f, f, hinv, hinv⟩, funext hval_eq⟩

private theorem bitonicSchedule_bounds :
    ∀ m, ∀ p ∈ bitonicSchedule m, p.2 ≤ p.1 ∧ p.1 < m := by
  intro m p hp
  unfold bitonicSchedule at hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨spanBit, hsp, hp2⟩
  rw [List.mem_range] at hsp
  rw [List.mem_map] at hp2
  rcases hp2 with ⟨strideBit, hst, rfl⟩
  rw [List.mem_reverse, List.mem_range] at hst
  exact ⟨by omega, hsp⟩

private theorem applyProbeLayers_perm_of_inj (w L : ℕ) :
    ∀ (sched : List (ℕ × ℕ)),
      (∀ p ∈ sched, p.2 ≤ p.1 ∧ p.1 < L) →
      ∀ (v : Fin (2 ^ L) → ProbeTuple),
        Function.Injective (fun r => probeKey3 w (v r)) →
        ∃ σ : Equiv.Perm (Fin (2 ^ L)), applyProbeLayers w sched v = v ∘ σ
  | [], _, v, _ => ⟨Equiv.refl _, rfl⟩
  | p :: ps, hbd, v, hinj => by
    have hp := hbd p (by simp)
    have hlt : p.2 < L := by omega
    have hne : p.2 ≠ p.1 + 1 := by omega
    unfold applyProbeLayers
    rw [List.foldl_cons]
    rw [applyProbeLayerSafe, dif_pos hlt]
    obtain ⟨σ1, hσ1⟩ := applyProbeLayer_perm_of_inj w p.1 p.2 hlt hne v hinj
    have hinj1 : Function.Injective (fun r => probeKey3 w (applyProbeLayer w p.1 p.2 hlt v r)) := by
      rw [hσ1]
      exact hinj.comp σ1.injective
    obtain ⟨σ2, hσ2⟩ := applyProbeLayers_perm_of_inj w L ps
      (fun q hq => hbd q (by simp [hq])) _ hinj1
    refine ⟨σ2.trans σ1, ?_⟩
    change applyProbeLayers w ps (applyProbeLayer w p.1 p.2 hlt v) = v ∘ (σ2.trans σ1)
    rw [hσ2, hσ1]
    rfl

private theorem applyProbeLayers_bitonicSchedule_spec (w L : ℕ) (v : Fin (2 ^ L) → ProbeTuple)
    (hinj : Function.Injective (fun r => probeKey3 w (v r))) :
    let sorted := applyProbeLayers w (bitonicSchedule L) v
    (∃ σ : Equiv.Perm (Fin (2 ^ L)), sorted = v ∘ σ) ∧
    StrictMono (fun r => probeKey3 w (sorted r)) := by
  intro sorted
  obtain ⟨σ, hσ⟩ := applyProbeLayers_perm_of_inj w L (bitonicSchedule L)
    (bitonicSchedule_bounds L) v hinj
  refine ⟨⟨σ, hσ⟩, ?_⟩
  have hmono : Monotone (fun r => probeKey3 w (sorted r)) := by
    have hkey := probeKey3_applyProbeLayers_schedule w L v
    change Monotone (fun r => probeKey3 w (applyProbeLayers w (bitonicSchedule L) v r))
    rw [hkey]
    exact (diag_bitonic_sort_correct w v).1
  have hinj_s : Function.Injective (fun r => probeKey3 w (sorted r)) := by
    change Function.Injective (fun r => probeKey3 w (applyProbeLayers w (bitonicSchedule L) v r))
    rw [hσ]
    exact hinj.comp σ.injective
  exact hmono.strictMono_of_injective hinj_s

private theorem memRegionRank_inj : Function.Injective memRegionRank := by
  intro a b h
  cases a <;> cases b <;> simp [memRegionRank] at h ⊢

private theorem probeKey3_inj_of_rowNum (w L : ℕ) (hpow : 2 ^ L ≤ 2 ^ w)
    (v : Fin (2 ^ L) → ProbeTuple) (hrow : ∀ r : Fin (2 ^ L), (v r).rowNum = r.val) :
    Function.Injective (fun r => probeKey3 w (v r)) := by
  intro r1 r2 h
  have hr1 : r1.val < 2 ^ w := lt_of_lt_of_le r1.isLt hpow
  have hr2 : r2.val < 2 ^ w := lt_of_lt_of_le r2.isLt hpow
  have hmod := congrArg (· % 2 ^ w) h
  simp only [probeKey3, ramWordMask, hrow, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hmod
  rw [Nat.mul_comm _ (2 ^ w), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr1,
    Nat.mul_comm _ (2 ^ w), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr2] at hmod
  exact Fin.ext hmod

private theorem probeKey3_div_pow (w : ℕ) (p : ProbeTuple)
    (ha : p.addr < 2 ^ w) (hr : p.rowNum < 2 ^ w) :
    probeKey3 w p / 2 ^ w = memRegionRank p.reg * 2 ^ w + p.addr ∧
    probeKey3 w p % 2 ^ w = p.rowNum := by
  unfold probeKey3 ramWordMask
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hr]
  have hwpos : 0 < 2 ^ w := Nat.two_pow_pos w
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.mul_comm _ (2 ^ w), Nat.add_mul_div_left _ _ hwpos,
      Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.mul_comm _ (2 ^ w), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]

private theorem probeKey3_same_block_lt_iff (w : ℕ) (p1 p2 : ProbeTuple)
    (ha1 : p1.addr < 2 ^ w) (hr1 : p1.rowNum < 2 ^ w)
    (ha2 : p2.addr < 2 ^ w) (hr2 : p2.rowNum < 2 ^ w)
    (hreg : p1.reg = p2.reg) (haddr : p1.addr = p2.addr) :
    probeKey3 w p1 < probeKey3 w p2 ↔ p1.rowNum < p2.rowNum := by
  unfold probeKey3 ramWordMask
  rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hr2,
    hreg, haddr]
  omega

private theorem probeKey3_between_same_block (w : ℕ) (p1 p2 p3 : ProbeTuple)
    (ha1 : p1.addr < 2 ^ w) (hr1 : p1.rowNum < 2 ^ w)
    (ha2 : p2.addr < 2 ^ w) (hr2 : p2.rowNum < 2 ^ w)
    (ha3 : p3.addr < 2 ^ w) (hr3 : p3.rowNum < 2 ^ w)
    (h12 : probeKey3 w p1 ≤ probeKey3 w p2) (h23 : probeKey3 w p2 ≤ probeKey3 w p3)
    (hreg : p1.reg = p3.reg) (haddr : p1.addr = p3.addr) :
    p2.reg = p1.reg ∧ p2.addr = p1.addr := by
  have hd1 := (probeKey3_div_pow w p1 ha1 hr1).1
  have hd2 := (probeKey3_div_pow w p2 ha2 hr2).1
  have hd3 := (probeKey3_div_pow w p3 ha3 hr3).1
  have hle1 : probeKey3 w p1 / 2 ^ w ≤ probeKey3 w p2 / 2 ^ w := Nat.div_le_div_right h12
  have hle2 : probeKey3 w p2 / 2 ^ w ≤ probeKey3 w p3 / 2 ^ w := Nat.div_le_div_right h23
  rw [hd1, hd2] at hle1
  rw [hd2, hd3, ← hreg, ← haddr] at hle2
  have heq : memRegionRank p2.reg * 2 ^ w + p2.addr = memRegionRank p1.reg * 2 ^ w + p1.addr :=
    by omega
  have hwpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hm := congrArg (· % 2 ^ w) heq
  rw [Nat.mul_comm _ (2 ^ w), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ha2,
    Nat.mul_comm _ (2 ^ w), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ha1] at hm
  have hd := congrArg (· / 2 ^ w) heq
  rw [Nat.add_comm, Nat.mul_comm _ (2 ^ w), Nat.add_mul_div_left _ _ hwpos, Nat.div_eq_of_lt ha2,
    Nat.zero_add, Nat.add_comm, Nat.mul_comm _ (2 ^ w), Nat.add_mul_div_left _ _ hwpos,
    Nat.div_eq_of_lt ha1, Nat.zero_add] at hd
  exact ⟨memRegionRank_inj hd, hm⟩

/-- Chronological memory value at `(reg, addr)` just before row `k`. -/
def memValAt (p : ℕ → ProbeTuple) (reg : MemRegion) (addr : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let pk := p k
    if pk.reg = reg ∧ pk.addr = addr ∧ pk.isWrite then pk.val
    else memValAt p reg addr k

private theorem memValAt_zero_of_none_lt (p : ℕ → ProbeTuple) (reg : MemRegion) (addr : ℕ) :
    ∀ n, (∀ k < n, ¬((p k).reg = reg ∧ (p k).addr = addr)) → memValAt p reg addr n = 0
  | 0, _ => rfl
  | n + 1, h => by
    unfold memValAt
    have hneq : ¬((p n).reg = reg ∧ (p n).addr = addr) := h n (Nat.lt_succ_self n)
    rw [if_neg (fun hm => hneq ⟨hm.1, hm.2.1⟩)]
    exact memValAt_zero_of_none_lt p reg addr n (fun k hk => h k (Nat.lt_succ_of_lt hk))

private theorem memValAt_eq_of_gap (p : ℕ → ProbeTuple) (reg : MemRegion) (addr a : ℕ) :
    ∀ b, a ≤ b →
      (∀ k, a ≤ k → k < b → ¬((p k).reg = reg ∧ (p k).addr = addr)) →
      memValAt p reg addr b = memValAt p reg addr a
  | 0, hle, _ => by rcases (by omega : a = 0) with rfl; rfl
  | b + 1, hle, hgap => by
    by_cases heq : a = b + 1
    · subst heq; rfl
    · have hab : a ≤ b := by omega
      conv_lhs => unfold memValAt
      dsimp only
      have hneq : ¬((p b).reg = reg ∧ (p b).addr = addr) := hgap b hab (Nat.lt_succ_self b)
      rw [if_neg (fun hm => hneq ⟨hm.1, hm.2.1⟩)]
      exact memValAt_eq_of_gap p reg addr a b hab (fun k hk1 hk2 =>
        hgap k hk1 (Nat.lt_succ_of_lt hk2))

private theorem memValAt_eq_of_no_write (p : ℕ → ProbeTuple) (reg : MemRegion) (addr a : ℕ) :
    ∀ b, a ≤ b →
      (∀ k, a ≤ k → k < b → ¬((p k).reg = reg ∧ (p k).addr = addr ∧ (p k).isWrite = true)) →
      memValAt p reg addr b = memValAt p reg addr a
  | 0, hle, _ => by rcases (by omega : a = 0) with rfl; rfl
  | b + 1, hle, hgap => by
    by_cases heq : a = b + 1
    · subst heq; rfl
    · have hab : a ≤ b := by omega
      conv_lhs => unfold memValAt
      dsimp only
      have hneq := hgap b hab (Nat.lt_succ_self b)
      rw [if_neg hneq]
      exact memValAt_eq_of_no_write p reg addr a b hab (fun k hk1 hk2 =>
        hgap k hk1 (Nat.lt_succ_of_lt hk2))

private theorem sorted_gap_first {w L : ℕ} (hpow : 2 ^ L ≤ 2 ^ w)
    (p0 : Fin (2 ^ L) → ProbeTuple)
    (hp0 : ∀ r : Fin (2 ^ L), (p0 r).rowNum = r.val ∧ (p0 r).addr < 2 ^ w)
    (sorted : Fin (2 ^ L) → ProbeTuple) (σ : Equiv.Perm (Fin (2 ^ L)))
    (hperm : sorted = p0 ∘ σ) (hmono : StrictMono (fun s => probeKey3 w (sorted s)))
    (s : Fin (2 ^ L))
    (hfirst : ∀ hs : 0 < s.val,
      let s0 : Fin (2 ^ L) := ⟨s.val - 1, by omega⟩
      (sorted s0).reg ≠ (sorted s).reg ∨ (sorted s0).addr ≠ (sorted s).addr) :
    let p0Nat : ℕ → ProbeTuple := fun k =>
      if hk : k < 2 ^ L then p0 ⟨k, hk⟩ else ⟨MemRegion.dummy, 0, k, false, 0⟩
    memValAt p0Nat (sorted s).reg (sorted s).addr (sorted s).rowNum = 0 := by
  intro p0Nat
  apply memValAt_zero_of_none_lt
  intro k hk ⟨hkreg, hkaddr⟩
  have hrow_s : (sorted s).rowNum = (σ s).val := by rw [hperm]; exact (hp0 (σ s)).1
  have hk_lt : k < 2 ^ L := by rw [hrow_s] at hk; exact lt_trans hk (σ s).isLt
  have hp0k : p0Nat k = p0 ⟨k, hk_lt⟩ := dif_pos hk_lt
  rw [hp0k] at hkreg hkaddr
  let t : Fin (2 ^ L) := σ.symm ⟨k, hk_lt⟩
  have hst : sorted t = p0 ⟨k, hk_lt⟩ := by
    rw [hperm]
    simp [t]
  have hts_lt : probeKey3 w (sorted t) < probeKey3 w (sorted s) := by
    rw [hst]
    rw [probeKey3_same_block_lt_iff w (p0 ⟨k, hk_lt⟩) (sorted s)]
    · rw [(hp0 ⟨k, hk_lt⟩).1]; exact hk
    · exact (hp0 ⟨k, hk_lt⟩).2
    · rw [(hp0 ⟨k, hk_lt⟩).1]; exact lt_of_lt_of_le hk_lt hpow
    · rw [hperm, Function.comp_apply]; exact (hp0 (σ s)).2
    · rw [hrow_s]; exact lt_of_lt_of_le (σ s).isLt hpow
    · exact hkreg
    · exact hkaddr
  have ht_lt_s : t < s := by
    by_contra hle
    have hs_le_t : s ≤ t := le_of_not_gt hle
    have hkey_le : probeKey3 w (sorted s) ≤ probeKey3 w (sorted t) := hmono.monotone hs_le_t
    omega
  have hs0 : 0 < s.val := lt_of_le_of_lt (Nat.zero_le _) ht_lt_s
  let s0 : Fin (2 ^ L) := ⟨s.val - 1, by omega⟩
  have hle1 : t ≤ s0 := by change t.val ≤ s.val - 1; change t.val < s.val at ht_lt_s; omega
  have hle2 : s0 ≤ s := by change s.val - 1 ≤ s.val; omega
  have hsame := probeKey3_between_same_block w (sorted t) (sorted s0) (sorted s)
    (by rw [hst]; exact (hp0 ⟨k, hk_lt⟩).2)
    (by rw [hst, (hp0 ⟨k, hk_lt⟩).1]; exact lt_of_lt_of_le hk_lt hpow)
    (by rw [hperm, Function.comp_apply]; exact (hp0 (σ s0)).2)
    (by rw [hperm, Function.comp_apply, (hp0 (σ s0)).1]; exact lt_of_lt_of_le (σ s0).isLt hpow)
    (by rw [hperm, Function.comp_apply]; exact (hp0 (σ s)).2)
    (by rw [hrow_s]; exact lt_of_lt_of_le (σ s).isLt hpow)
    (hmono.monotone hle1) (hmono.monotone hle2)
    (by rw [hst]; exact hkreg) (by rw [hst]; exact hkaddr)
  have hneq := hfirst hs0
  dsimp only [s0] at hsame hneq
  rw [hst] at hsame
  rcases hneq with h1 | h2
  · exact h1 (hsame.1.trans hkreg)
  · exact h2 (hsame.2.trans hkaddr)

private theorem sorted_gap_prev {w L : ℕ} (hpow : 2 ^ L ≤ 2 ^ w)
    (p0 : Fin (2 ^ L) → ProbeTuple)
    (hp0 : ∀ r : Fin (2 ^ L), (p0 r).rowNum = r.val ∧ (p0 r).addr < 2 ^ w)
    (sorted : Fin (2 ^ L) → ProbeTuple) (σ : Equiv.Perm (Fin (2 ^ L)))
    (hperm : sorted = p0 ∘ σ) (hmono : StrictMono (fun s => probeKey3 w (sorted s)))
    (s : Fin (2 ^ L)) (hs : 0 < s.val)
    (hsame : let s0 : Fin (2 ^ L) := ⟨s.val - 1, by omega⟩
      (sorted s0).reg = (sorted s).reg ∧ (sorted s0).addr = (sorted s).addr) :
    let s0 : Fin (2 ^ L) := ⟨s.val - 1, by omega⟩
    let p0Nat : ℕ → ProbeTuple := fun k =>
      if hk : k < 2 ^ L then p0 ⟨k, hk⟩ else ⟨MemRegion.dummy, 0, k, false, 0⟩
    (sorted s0).rowNum < (sorted s).rowNum ∧
    memValAt p0Nat (sorted s).reg (sorted s).addr (sorted s).rowNum =
      memValAt p0Nat (sorted s).reg (sorted s).addr ((sorted s0).rowNum + 1) := by
  intro s0 p0Nat
  have hrow_s0 : (sorted s0).rowNum = (σ s0).val := by rw [hperm]; exact (hp0 (σ s0)).1
  have hrow_s : (sorted s).rowNum = (σ s).val := by rw [hperm]; exact (hp0 (σ s)).1
  have hlt0 : (sorted s0).rowNum < (sorted s).rowNum := by
    rw [← probeKey3_same_block_lt_iff w (sorted s0) (sorted s)
      (by rw [hperm, Function.comp_apply]; exact (hp0 (σ s0)).2)
      (by rw [hrow_s0]; exact lt_of_lt_of_le (σ s0).isLt hpow)
      (by rw [hperm, Function.comp_apply]; exact (hp0 (σ s)).2)
      (by rw [hrow_s]; exact lt_of_lt_of_le (σ s).isLt hpow)
      hsame.1 hsame.2]
    exact hmono (by change s0.val < s.val; dsimp only [s0]; omega)
  refine ⟨hlt0, ?_⟩
  apply memValAt_eq_of_gap p0Nat (sorted s).reg (sorted s).addr ((sorted s0).rowNum + 1)
    (sorted s).rowNum hlt0
  intro k hk1 hk2 ⟨hkreg, hkaddr⟩
  have hk_lt : k < 2 ^ L := by rw [hrow_s] at hk2; exact lt_trans hk2 (σ s).isLt
  have hp0k : p0Nat k = p0 ⟨k, hk_lt⟩ := dif_pos hk_lt
  rw [hp0k] at hkreg hkaddr
  let t : Fin (2 ^ L) := σ.symm ⟨k, hk_lt⟩
  have hst : sorted t = p0 ⟨k, hk_lt⟩ := by
    rw [hperm]
    simp [t]
  have hk_s0 : probeKey3 w (sorted s0) < probeKey3 w (sorted t) := by
    rw [hst]
    rw [probeKey3_same_block_lt_iff w (sorted s0) (p0 ⟨k, hk_lt⟩)]
    · rw [hrow_s0, (hp0 ⟨k, hk_lt⟩).1]; dsimp only; omega
    · rw [hperm, Function.comp_apply]; exact (hp0 (σ s0)).2
    · rw [hrow_s0]; exact lt_of_lt_of_le (σ s0).isLt hpow
    · exact (hp0 ⟨k, hk_lt⟩).2
    · rw [(hp0 ⟨k, hk_lt⟩).1]; exact lt_of_lt_of_le hk_lt hpow
    · exact hsame.1.trans hkreg.symm
    · exact hsame.2.trans hkaddr.symm
  have hk_s : probeKey3 w (sorted t) < probeKey3 w (sorted s) := by
    rw [hst]
    rw [probeKey3_same_block_lt_iff w (p0 ⟨k, hk_lt⟩) (sorted s)]
    · rw [(hp0 ⟨k, hk_lt⟩).1]; exact hk2
    · exact (hp0 ⟨k, hk_lt⟩).2
    · rw [(hp0 ⟨k, hk_lt⟩).1]; exact lt_of_lt_of_le hk_lt hpow
    · rw [hperm, Function.comp_apply]; exact (hp0 (σ s)).2
    · rw [hrow_s]; exact lt_of_lt_of_le (σ s).isLt hpow
    · exact hkreg
    · exact hkaddr
  have hs0_lt_t : s0 < t := by
    by_contra hle
    exact absurd hk_s0 (not_lt_of_ge (hmono.monotone (le_of_not_gt hle)))
  have ht_lt_s : t < s := by
    by_contra hle
    exact absurd hk_s (not_lt_of_ge (hmono.monotone (le_of_not_gt hle)))
  have : s0.val < t.val ∧ t.val < s.val := ⟨hs0_lt_t, ht_lt_s⟩
  dsimp only [s0] at this
  omega

private theorem sortedMemCheck_sound {w L : ℕ} (hpow : 2 ^ L ≤ 2 ^ w)
    (p0 : Fin (2 ^ L) → ProbeTuple)
    (hp0 : ∀ r : Fin (2 ^ L), (p0 r).rowNum = r.val ∧ (p0 r).addr < 2 ^ w)
    (sorted : Fin (2 ^ L) → ProbeTuple) (σ : Equiv.Perm (Fin (2 ^ L)))
    (hperm : sorted = p0 ∘ σ) (hmono : StrictMono (fun s => probeKey3 w (sorted s)))
    (hreads : ∀ r : Fin (2 ^ L), (p0 r).isWrite = false →
      let p0Nat : ℕ → ProbeTuple := fun k =>
        if hk : k < 2 ^ L then p0 ⟨k, hk⟩ else ⟨MemRegion.dummy, 0, k, false, 0⟩
      (p0 r).val = memValAt p0Nat (p0 r).reg (p0 r).addr r.val) :
    sortedMemCheck w sorted (fun s => (sorted s).val) = true := by
  let p0Nat : ℕ → ProbeTuple := fun k =>
    if hk : k < 2 ^ L then p0 ⟨k, hk⟩ else ⟨MemRegion.dummy, 0, k, false, 0⟩
  have hread_s : ∀ s : Fin (2 ^ L), (sorted s).isWrite = false →
      (sorted s).val = memValAt p0Nat (sorted s).reg (sorted s).addr (sorted s).rowNum := by
    intro s hs
    have hs' : (p0 (σ s)).isWrite = false := by simpa [hperm] using hs
    have h0 := hreads (σ s) hs'
    rw [hperm]
    dsimp only [Function.comp_apply]
    rw [(hp0 (σ s)).1]
    exact h0
  have hstep_s : ∀ s : Fin (2 ^ L),
      (sorted s).val = memValAt p0Nat (sorted s).reg (sorted s).addr ((sorted s).rowNum + 1) := by
    intro s
    have hrow : (sorted s).rowNum = (σ s).val := by rw [hperm]; exact (hp0 (σ s)).1
    have hlt_pow : (sorted s).rowNum < 2 ^ L := by rw [hrow]; exact (σ s).isLt
    have hp0_eq : p0Nat (sorted s).rowNum = sorted s := by
      dsimp only [p0Nat]
      rw [dif_pos hlt_pow]
      have hidx : (⟨(sorted s).rowNum, hlt_pow⟩ : Fin (2 ^ L)) = σ s := Fin.ext hrow
      rw [hidx, hperm]
      rfl
    unfold memValAt
    dsimp only
    rw [hp0_eq]
    by_cases hw : (sorted s).isWrite = true
    · rw [if_pos ⟨rfl, rfl, hw⟩]
    · have hf : (sorted s).isWrite = false := Bool.eq_false_iff.mpr hw
      rw [if_neg (fun hm => hw hm.2.2)]
      exact hread_s s hf
  unfold sortedMemCheck
  rw [List.all_eq_true]
  intro s _
  by_cases h0 : s.val = 0
  · rw [dif_pos h0]
    unfold sortedMemStepOk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    by_cases hw : (sorted s).isWrite = true
    · simp [hw]
    · have hf : (sorted s).isWrite = false := Bool.eq_false_iff.mpr hw
      simp only [hf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      have hgap := sorted_gap_first hpow p0 hp0 sorted σ hperm hmono s (fun h => by omega)
      have hr := hread_s s hf
      rw [hgap] at hr
      exact ⟨hr, hr⟩
  · rw [dif_neg h0]
    have hs : 0 < s.val := Nat.pos_of_ne_zero h0
    let s0 : Fin (2 ^ L) := ⟨s.val - 1, by omega⟩
    unfold sortedMemStepOk
    dsimp only
    rw [Bool.and_eq_true, if_pos rfl, decide_eq_true_eq]
    refine ⟨hmono (by change s0.val < s.val; dsimp only [s0]; omega), ?_⟩
    rw [if_pos rfl]
    by_cases hsame : (sorted s0).reg = (sorted s).reg ∧ (sorted s0).addr = (sorted s).addr
    · rw [if_pos hsame]
      have hprev := (sorted_gap_prev hpow p0 hp0 sorted σ hperm hmono s hs hsame).2
      have hs0_val := hstep_s s0
      rw [← hsame.1, ← hsame.2] at hprev
      by_cases hw : (sorted s).isWrite = true
      · rw [if_pos hw, decide_eq_true_eq]
      · have hf : (sorted s).isWrite = false := Bool.eq_false_iff.mpr hw
        rw [if_neg hw, decide_eq_true_eq]
        have hr := hread_s s hf
        rw [← hsame.1, ← hsame.2] at hr
        rw [hr, hprev, ← hs0_val]
        exact ⟨rfl, rfl⟩
    · rw [if_neg hsame]
      by_cases hw : (sorted s).isWrite = true
      · rw [if_pos hw, decide_eq_true_eq]
      · have hf : (sorted s).isWrite = false := Bool.eq_false_iff.mpr hw
        rw [if_neg hw, decide_eq_true_eq]
        have hgap := sorted_gap_first hpow p0 hp0 sorted σ hperm hmono s
          (fun _ => by push Not at hsame; by_cases h1 : (sorted s0).reg = (sorted s).reg
                       · exact Or.inr (hsame h1)
                       · exact Or.inl h1)
        have hr := hread_s s hf
        rw [hgap] at hr
        exact ⟨hr, hr⟩

private theorem sortedMemCheck_complete {w L : ℕ} (hpow : 2 ^ L ≤ 2 ^ w)
    (p0 : Fin (2 ^ L) → ProbeTuple)
    (hp0 : ∀ r : Fin (2 ^ L), (p0 r).rowNum = r.val ∧ (p0 r).addr < 2 ^ w)
    (sorted : Fin (2 ^ L) → ProbeTuple) (σ : Equiv.Perm (Fin (2 ^ L)))
    (hperm : sorted = p0 ∘ σ) (hmono : StrictMono (fun s => probeKey3 w (sorted s)))
    (curVal : Fin (2 ^ L) → ℕ) (hcheck : sortedMemCheck w sorted curVal = true) :
    (∀ s : Fin (2 ^ L), curVal s = (sorted s).val) ∧
    (∀ r : Fin (2 ^ L), (p0 r).isWrite = false →
      let p0Nat : ℕ → ProbeTuple := fun k =>
        if hk : k < 2 ^ L then p0 ⟨k, hk⟩ else ⟨MemRegion.dummy, 0, k, false, 0⟩
      (p0 r).val = memValAt p0Nat (p0 r).reg (p0 r).addr r.val) := by
  let p0Nat : ℕ → ProbeTuple := fun k =>
    if hk : k < 2 ^ L then p0 ⟨k, hk⟩ else ⟨MemRegion.dummy, 0, k, false, 0⟩
  unfold sortedMemCheck at hcheck
  rw [List.all_eq_true] at hcheck
  have hind : ∀ n (hn : n < 2 ^ L),
      let s : Fin (2 ^ L) := ⟨n, hn⟩
      curVal s = (sorted s).val ∧
      curVal s = memValAt p0Nat (sorted s).reg (sorted s).addr ((sorted s).rowNum + 1) ∧
      ((sorted s).isWrite = false →
        (sorted s).val = memValAt p0Nat (sorted s).reg (sorted s).addr (sorted s).rowNum) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      let s : Fin (2 ^ L) := ⟨n, hn⟩
      have hs_check := hcheck s (List.mem_finRange s)
      have hrow : (sorted s).rowNum = (σ s).val := by rw [hperm]; exact (hp0 (σ s)).1
      have hlt_pow : (sorted s).rowNum < 2 ^ L := by rw [hrow]; exact (σ s).isLt
      have hp0_eq : p0Nat (sorted s).rowNum = sorted s := by
        dsimp only [p0Nat]
        rw [dif_pos hlt_pow]
        have hidx : (⟨(sorted s).rowNum, hlt_pow⟩ : Fin (2 ^ L)) = σ s := Fin.ext hrow
        rw [hidx, hperm]
        rfl
      have hprev_val :
          (if hn0 : n = 0 then 0 else
            let s0 : Fin (2 ^ L) := ⟨n - 1, by omega⟩
            if (sorted s0).reg = (sorted s).reg ∧ (sorted s0).addr = (sorted s).addr then
              curVal s0
            else 0) =
          memValAt p0Nat (sorted s).reg (sorted s).addr (sorted s).rowNum := by
        by_cases hn0 : n = 0
        · rw [dif_pos hn0]
          exact (sorted_gap_first hpow p0 hp0 sorted σ hperm hmono s
            (fun h => by dsimp only [s] at h; omega)).symm
        · rw [dif_neg hn0]
          have hpos : 0 < s.val := by dsimp only [s]; omega
          let s0 : Fin (2 ^ L) := ⟨s.val - 1, by omega⟩
          by_cases hsame : (sorted s0).reg = (sorted s).reg ∧ (sorted s0).addr = (sorted s).addr
          · rw [if_pos hsame]
            have hih := ih (n - 1) (by omega) (by omega)
            have hgap := (sorted_gap_prev hpow p0 hp0 sorted σ hperm hmono s hpos hsame).2
            dsimp only [s0] at hsame hgap
            rw [hih.2.1, hsame.1, hsame.2, hgap]
          · rw [if_neg hsame]
            exact (sorted_gap_first hpow p0 hp0 sorted σ hperm hmono s (fun _ => by
              by_cases h1 : (sorted s0).reg = (sorted s).reg
              · exact Or.inr (fun h2 => hsame ⟨h1, h2⟩)
              · exact Or.inl h1)).symm
      by_cases hn0 : n = 0
      · have hs0' : s.val = 0 := hn0
        rw [dif_pos hs0'] at hs_check
        unfold sortedMemStepOk at hs_check
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hs_check
        rw [dif_pos hn0] at hprev_val
        by_cases hw : (sorted s).isWrite = true
        · simp only [hw, ↓reduceIte, decide_eq_true_eq] at hs_check
          refine ⟨hs_check, ?_, fun hf => by rw [hw] at hf; cases hf⟩
          unfold memValAt
          dsimp only
          rw [hp0_eq, if_pos ⟨rfl, rfl, hw⟩]
          exact hs_check
        · have hf : (sorted s).isWrite = false := Bool.eq_false_iff.mpr hw
          simp only [hf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hs_check
          refine ⟨hs_check.2.trans hs_check.1.symm, ?_, fun _ => hs_check.1.trans hprev_val⟩
          unfold memValAt
          dsimp only
          rw [hp0_eq, if_neg (fun hm => hw hm.2.2)]
          exact hs_check.2.trans hprev_val
      · have hs0' : s.val ≠ 0 := hn0
        rw [dif_neg hs0'] at hs_check
        unfold sortedMemStepOk at hs_check
        simp only [↓reduceIte, Bool.and_eq_true] at hs_check
        have hmem := hs_check.2
        rw [dif_neg hn0] at hprev_val
        by_cases hw : (sorted s).isWrite = true
        · simp only [hw, ↓reduceIte, decide_eq_true_eq] at hmem
          refine ⟨hmem, ?_, fun hf => by rw [hw] at hf; cases hf⟩
          unfold memValAt
          dsimp only
          rw [hp0_eq, if_pos ⟨rfl, rfl, hw⟩]
          exact hmem
        · have hf : (sorted s).isWrite = false := Bool.eq_false_iff.mpr hw
          simp only [hf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hmem
          refine ⟨hmem.2.trans hmem.1.symm, ?_, fun _ => hmem.1.trans hprev_val⟩
          unfold memValAt
          dsimp only
          rw [hp0_eq, if_neg (fun hm => hw hm.2.2)]
          exact hmem.2.trans hprev_val
  refine ⟨fun s => (hind s.val s.isLt).1, fun r hr => ?_⟩
  let s := σ.symm r
  have hs_eq : sorted s = p0 r := by
    rw [hperm]
    simp [s]
  have hr_read := (hind s.val s.isLt).2.2 (by rw [hs_eq]; exact hr)
  rw [hs_eq, (hp0 r).1] at hr_read
  exact hr_read

/-! ### §5: Canonical Trace Construction, Uniqueness, and Decoupling Theorem -/

/-- Canonical 5-word encoding of a `ProbeTuple`. -/
private def encodeProbeWords (p : ProbeTuple) : Fin 5 → ℕ
  | 0 => memRegionRank p.reg
  | 1 => p.addr
  | 2 => p.rowNum
  | 3 => if p.isWrite then 1 else 0
  | 4 => p.val

private theorem encodeProbeWords_lt (w : ℕ) (hw : 2 ≤ w) (p : ProbeTuple)
    (ha : p.addr < 2 ^ w) (hr : p.rowNum < 2 ^ w) (hv : p.val < 2 ^ w) :
    ∀ k : Fin 5, encodeProbeWords p k < 2 ^ w := by
  have h4 : 4 ≤ 2 ^ w := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw)
  intro k
  fin_cases k
  · dsimp only [encodeProbeWords]; (cases p.reg <;> simp [memRegionRank]); all_goals omega
  · exact ha
  · exact hr
  · dsimp only [encodeProbeWords]; (cases p.isWrite <;> simp); all_goals omega
  · exact hv

private theorem decodeProbeTuple_encode (v : ℕ → ℕ) (off : ℕ) (p : ProbeTuple)
    (h : ∀ k : Fin 5, v (off + k.val) = encodeProbeWords p k) :
    decodeProbeTuple v off = some p := by
  unfold decodeProbeTuple
  have h0 : v off = memRegionRank p.reg := h 0
  have h1 : v (off + 1) = p.addr := h 1
  have h2 : v (off + 2) = p.rowNum := h 2
  have h3 : v (off + 3) = if p.isWrite then 1 else 0 := h 3
  have h4 : v (off + 4) = p.val := h 4
  rw [h0, h1, h2, h3, h4]
  rcases p with ⟨reg, addr, rowNum, isWrite, val⟩
  cases reg <;> cases isWrite <;> rfl

private theorem decodeMemRegion_eq_some_iff (n : ℕ) (reg : MemRegion) :
    decodeMemRegion n = some reg ↔ n = memRegionRank reg := by
  constructor
  · intro h
    cases reg with
    | descr => match n with | 0 => rfl | 1 | 2 | 3 | _ + 4 => simp [decodeMemRegion] at h
    | work => match n with | 1 => rfl | 0 | 2 | 3 | _ + 4 => simp [decodeMemRegion] at h
    | out => match n with | 2 => rfl | 0 | 1 | 3 | _ + 4 => simp [decodeMemRegion] at h
    | dummy => match n with | 3 => rfl | 0 | 1 | 2 | _ + 4 => simp [decodeMemRegion] at h
  · intro h
    subst h
    cases reg <;> rfl

private theorem decodeProbeTuple_unique (v : ℕ → ℕ) (off : ℕ) (p : ProbeTuple)
    (h : decodeProbeTuple v off = some p) :
    ∀ k : Fin 5, v (off + k.val) = encodeProbeWords p k := by
  unfold decodeProbeTuple at h
  cases hreg : decodeMemRegion (v off) with
  | none => rw [hreg] at h; cases h
  | some reg =>
    rw [hreg] at h
    dsimp only at h
    split_ifs at h with hiw
    cases h
    intro k
    fin_cases k
    · exact (decodeMemRegion_eq_some_iff _ _).mp hreg
    · rfl
    · rfl
    · dsimp only [encodeProbeWords]
      match hw3 : v (off + 3) with
      | 0 => rfl
      | 1 => rfl
      | n + 2 => omega
    · rfl

/-- Canonical 25-word encoding of `(RAMState, choiceBit)`. -/
private def ramWordsOfState (st : RAMState) (chBit : Bool) (f : Fin 25) : ℕ :=
  if hf16 : f.val < 16 then if st.padded then 0 else st.regs ⟨f.val, hf16⟩
  else if f.val = 16 then if st.padded then 0 else st.pc
  else if f.val = 17 then if st.padded then 0 else st.phase.val
  else if hf23 : f.val < 23 then
    if st.padded then 0
    else if st.phase.val ≤ f.val - 18 then 0 else st.buf ⟨f.val - 18, by omega⟩
  else if f.val = 23 then if st.padded then 1 else 0
  else if chBit then 1 else 0

private def RAMStateInv (w : ℕ) (st : RAMState) : Prop :=
  ((st.padded = false ∧ st.halted = none) ∨
    st = ⟨fun _ => 0, 0, 0, fun _ => 0, true, some true⟩) ∧
  (∀ i : Fin 16, st.regs i < 2 ^ w) ∧
  st.pc < 2 ^ w ∧
  (∀ b : Fin 5, st.buf b < 2 ^ w ∧ (st.phase.val ≤ b.val → st.buf b = 0))

private def ChoiceOk (st : RAMState) (chBit : Bool) : Prop :=
  chBit = true →
    st.padded = false ∧ st.phase.val = 5 ∧ decodeRAMOpcode (st.buf 0) = some RAMOpcode.choice

private theorem ramWordsOfState_lt (w : ℕ) (hw : 3 ≤ w) (st : RAMState) (chBit : Bool)
    (hinv : RAMStateInv w st) : ∀ f : Fin 25, ramWordsOfState st chBit f < 2 ^ w := by
  have h8 : 8 ≤ 2 ^ w := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hw)
  intro f
  unfold ramWordsOfState
  split_ifs with h16 hp16 h16e hp16e h17 hp17 h23 hp23 hph h23e hp23e hc
  · omega
  · exact hinv.2.1 _
  · omega
  · exact hinv.2.2.1
  · omega
  · have := st.phase.isLt; omega
  · omega
  · omega
  · exact (hinv.2.2.2 _).1
  · omega
  · omega
  · omega
  · omega

private theorem decodeRAMStateVec_ramWordsOfState (w : ℕ) (st : RAMState) (chBit : Bool)
    (hinv : RAMStateInv w st) (hch : ChoiceOk st chBit)
    (v : ℕ → ℕ) (hv : ∀ f : Fin 25, v f.val = ramWordsOfState st chBit f) :
    decodeRAMStateVec v = some st ∧ (v 24 == 1) = chBit := by
  have h24 : v 24 = if chBit then 1 else 0 := by
    simpa [ramWordsOfState] using hv 24
  have h23 : v 23 = if st.padded then 1 else 0 := by
    simpa [ramWordsOfState] using hv 23
  have h17 : v 17 = if st.padded then 0 else st.phase.val := by
    simpa [ramWordsOfState] using hv 17
  have h16 : v 16 = if st.padded then 0 else st.pc := by
    simpa [ramWordsOfState] using hv 16
  have hch_eq : (v 24 == 1) = chBit := by rw [h24]; cases chBit <;> rfl
  refine ⟨?_, hch_eq⟩
  unfold decodeRAMStateVec
  rcases hinv.1 with ⟨hpad, hhalt⟩ | hst_pad
  · have hph_lt : v 17 < 6 := by rw [h17, hpad]; exact st.phase.isLt
    have hpad_lt : v 23 < 2 := by rw [h23, hpad]; decide
    have hch_lt : v 24 < 2 := by rw [h24]; cases chBit <;> decide
    rw [dif_pos ⟨hph_lt, hpad_lt, hch_lt⟩]
    have hpad_ne : (v 23 == 1) = false := by rw [h23, hpad]; rfl
    rw [if_neg (by rw [hpad_ne]; decide)]
    have hbz : ((List.finRange 5).all fun b =>
        if v 17 ≤ b.val then decide (v (18 + b.val) = 0) else true) = true := by
      rw [List.all_eq_true]
      intro b _
      rw [h17, hpad]
      rw [if_neg Bool.false_ne_true]
      split_ifs with hle
      · have hvb := hv ⟨18 + b.val, by omega⟩
        simp only [ramWordsOfState, show ¬ 18 + b.val < 16 by omega,
          show 18 + b.val ≠ 16 by omega, show 18 + b.val ≠ 17 by omega,
          show 18 + b.val < 23 by omega, hpad, Bool.false_eq_true, ↓reduceIte,
          show 18 + b.val - 18 = b.val by omega, hle] at hvb
        rw [hvb]; rfl
      · rfl
    have hco : (if (v 24 == 1) = true then
        decide (v 17 = 5) && decide (decodeRAMOpcode (v 18) = some RAMOpcode.choice)
        else true) = true := by
      rw [hch_eq]
      cases hcb : chBit
      · rfl
      · obtain ⟨_, hph5, hop⟩ := hch hcb
        have hv18 : v 18 = st.buf 0 := by
          simpa [ramWordsOfState, hpad, hph5] using hv 18
        rw [h17, hpad, hph5, hv18, hop]
        rfl
    rw [hbz, hco]
    dsimp only
    rw [Bool.true_and, if_pos rfl]
    apply congrArg some
    rcases st with ⟨regs, pc, phase, buf, padded, halted⟩
    dsimp only at hpad hhalt hinv hch h23 h17 h16 hv
    rw [hpad] at hinv hch hv h23 h17 h16 ⊢
    simp only [RAMState.mk.injEq, Bool.false_eq_true, ↓reduceIte] at h23 h17 h16 ⊢
    refine ⟨?_, ?_, ?_, ?_, trivial, hhalt.symm⟩
    · funext r
      simpa [ramWordsOfState, r.isLt] using hv ⟨r.val, by omega⟩
    · exact h16
    · apply Fin.ext
      exact h17
    · funext b
      have hvb := hv ⟨18 + b.val, by omega⟩
      simp only [ramWordsOfState, show ¬ 18 + b.val < 16 by omega,
        show 18 + b.val ≠ 16 by omega, show 18 + b.val ≠ 17 by omega,
        show 18 + b.val < 23 by omega,
        show 18 + b.val - 18 = b.val by omega] at hvb
      rw [if_neg Bool.false_ne_true] at hvb
      dsimp only [Fin.eta] at hvb
      by_cases hle : phase.val ≤ b.val
      · rw [if_pos hle] at hvb
        exact hvb.trans ((hinv.2.2.2 b).2 hle).symm
      · rw [if_neg hle] at hvb
        exact hvb
  · cases hcb : chBit
    · have h23' : v 23 = 1 := by rw [h23, hst_pad]; rfl
      have h17' : v 17 = 0 := by rw [h17, hst_pad]; rfl
      have h16' : v 16 = 0 := by rw [h16, hst_pad]; rfl
      have h24' : v 24 = 0 := by rw [h24, hcb]; rfl
      rw [dif_pos (by rw [h17', h23', h24']; decide)]
      rw [if_pos (by rw [h23']; rfl)]
      have hz1 : ((List.finRange 16).all fun r => decide (v r.val = 0)) = true := by
        rw [List.all_eq_true]; intro r _
        have := hv ⟨r.val, by omega⟩
        simp only [ramWordsOfState, r.isLt, hst_pad, ↓reduceIte] at this
        rw [this]; rfl
      have hz2 : ((List.finRange 5).all fun b => decide (v (18 + b.val) = 0)) = true := by
        rw [List.all_eq_true]; intro b _
        have := hv ⟨18 + b.val, by omega⟩
        simp only [ramWordsOfState, show ¬ 18 + b.val < 16 by omega,
          show 18 + b.val ≠ 16 by omega, show 18 + b.val ≠ 17 by omega,
          show 18 + b.val < 23 by omega, hst_pad, ↓reduceIte] at this
        rw [this]; rfl
      simp [hz1, hz2, h16', h17', h24', hst_pad]
    · have := (hch hcb).1
      rw [hst_pad] at this
      cases this

private theorem ramWordsOfState_padded (f : Fin 25) :
    ramWordsOfState ⟨fun _ => 0, 0, 0, fun _ => 0, true, some true⟩ false f =
      if f.val = 23 then 1 else 0 := by
  fin_cases f <;> rfl

private theorem decodeRAMStateVec_unique (w : ℕ) (v : ℕ → ℕ) (st : RAMState)
    (hv_lt : ∀ f : Fin 25, v f.val < 2 ^ w) (hdec : decodeRAMStateVec v = some st) :
    RAMStateInv w st ∧ ChoiceOk st (v 24 == 1) ∧
    (∀ f : Fin 25, v f.val = ramWordsOfState st (v 24 == 1) f) := by
  unfold decodeRAMStateVec at hdec
  dsimp only at hdec
  by_cases hph : v 17 < 6 ∧ v 23 < 2 ∧ v 24 < 2
  · rw [dif_pos hph] at hdec
    by_cases hpad : (v 23 == 1) = true
    · rw [if_pos hpad] at hdec
      by_cases hc1 : (((List.finRange 16).all fun r => decide (v r.val = 0)) &&
          ((List.finRange 5).all fun b => decide (v (18 + b.val) = 0)) &&
          decide (v 16 = 0 ∧ v 17 = 0 ∧ v 24 = 0)) = true
      · rw [if_pos hc1] at hdec; cases hdec
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc1
        have hz1 : ∀ r : Fin 16, v r.val = 0 := fun r => hc1.1.1 r (List.mem_finRange r)
        have hz2 : ∀ b : Fin 5, v (18 + b.val) = 0 := fun b => hc1.1.2 b (List.mem_finRange b)
        have h16 : v 16 = 0 := hc1.2.1
        have h17 : v 17 = 0 := hc1.2.2.1
        have h24 : v 24 = 0 := hc1.2.2.2
        have h23 : v 23 = 1 := by simpa using hpad
        have hhw : 0 < 2 ^ w := Nat.two_pow_pos w
        refine ⟨⟨Or.inr rfl, fun _ => hhw, hhw, fun _ => ⟨hhw, fun _ => rfl⟩⟩, ?_, ?_⟩
        · intro hc; rw [h24] at hc; cases hc
        · intro f
          have hchf : (v 24 == 1) = false := by rw [h24]; rfl
          rw [hchf, ramWordsOfState_padded]
          by_cases f16 : f.val < 16
          · rw [if_neg (by omega)]; exact hz1 ⟨f.val, f16⟩
          · by_cases f16e : f.val = 16
            · rw [if_neg (by omega), f16e, h16]
            · by_cases f17e : f.val = 17
              · rw [if_neg (by omega), f17e, h17]
              · by_cases f23 : f.val < 23
                · rw [if_neg (by omega)]
                  have := hz2 ⟨f.val - 18, by omega⟩
                  rw [show 18 + (f.val - 18) = f.val by omega] at this
                  exact this
                · by_cases f23e : f.val = 23
                  · rw [if_pos f23e, f23e, h23]
                  · have hf24 : f.val = 24 := by omega
                    rw [if_neg (by omega), hf24, h24]
      · rw [if_neg hc1] at hdec; cases hdec
    · rw [if_neg hpad] at hdec
      by_cases hc2 : (((List.finRange 5).all fun b =>
          if v 17 ≤ b.val then decide (v (18 + b.val) = 0) else true) &&
          (if (v 24 == 1) = true then
            decide (v 17 = 5) && decide (decodeRAMOpcode (v 18) = some RAMOpcode.choice)
          else true)) = true
      · rw [if_pos hc2] at hdec; cases hdec
        simp only [Bool.and_eq_true] at hc2
        have hbz : ∀ b : Fin 5, v 17 ≤ b.val → v (18 + b.val) = 0 := by
          have h := List.all_eq_true.mp hc2.1
          intro b hle
          have hb := h b (List.mem_finRange b)
          rw [if_pos hle, decide_eq_true_eq] at hb
          exact hb
        have hco : (v 24 == 1) = true →
            v 17 = 5 ∧ decodeRAMOpcode (v 18) = some RAMOpcode.choice := by
          intro h24
          have h := hc2.2
          rw [if_pos h24, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
          exact h
        have h23 : v 23 = 0 := by
          by_cases h : v 23 = 1
          · simp [h] at hpad
          · have := hph.2.1; omega
        have h24_iff : (v 24 == 1) = true ↔ v 24 = 1 := by
          match hv : v 24 with
          | 0 => simp
          | 1 => simp
          | _ + 2 => simp
        refine ⟨⟨Or.inl ⟨rfl, rfl⟩, fun i => hv_lt ⟨i.val, by omega⟩, hv_lt 16,
          fun b => ⟨hv_lt ⟨18 + b.val, by omega⟩, fun hle => hbz b hle⟩⟩, ?_, ?_⟩
        · intro hc
          obtain ⟨h17, hop⟩ := hco hc
          exact ⟨rfl, h17, hop⟩
        · intro f
          simp only [ramWordsOfState, Bool.false_eq_true, ↓reduceIte]
          split_ifs with f16 f16e f17 f23 hle f23e hch
          · rfl
          · rw [f16e]
          · rw [f17]
          · have hb := hbz ⟨f.val - 18, by omega⟩ hle
            rwa [show 18 + (f.val - 18) = f.val by omega] at hb
          · rw [show 18 + (f.val - 18) = f.val by omega]
          · rw [f23e]; exact h23
          · have hf24 : f.val = 24 := by omega
            rw [hf24]; exact h24_iff.mp hch
          · have hf24 : f.val = 24 := by omega
            have hne1 : v 24 ≠ 1 := fun h => hch (h24_iff.mpr h)
            have h24lt := hph.2.2
            rw [hf24]; omega
      · rw [if_neg hc2] at hdec; cases hdec
  · rw [dif_neg hph] at hdec; cases hdec

private theorem ramWordMask_lt (w x : ℕ) (hw : 0 < 2 ^ w) : ramWordMask w x < 2 ^ w :=
  Nat.mod_lt x hw

private theorem regs_update_lt (w : ℕ) (regs : Fin 16 → ℕ) (hregs : ∀ i, regs i < 2 ^ w)
    (rx : Fin 16) (val : ℕ) (hval : val < 2 ^ w) :
    ∀ i : Fin 16, Function.update regs rx val i < 2 ^ w := by
  intro i
  dsimp only [Function.update]
  split_ifs with h
  · subst h; exact hval
  · exact hregs i

private theorem RAMStateInv_advance (w : ℕ) (regs' : Fin 16 → ℕ) (pc' : ℕ)
    (hregs : ∀ i : Fin 16, regs' i < 2 ^ w) (hpc : pc' < 2 ^ w) :
    RAMStateInv w (RAMState.mk regs' pc' 0 (fun _ => 0) false none) :=
  ⟨Or.inl ⟨rfl, rfl⟩, hregs, hpc, fun _ => ⟨Nat.two_pow_pos w, fun _ => rfl⟩⟩

private theorem stepRAMMicro_inv (w R A u rowNum : ℕ) (hw : 3 ≤ w)
    (hRA : R * A < 2 ^ w) (hU16 : R * u / 16 ≤ 2 ^ w) (_hrow : rowNum < 2 ^ w)
    (choiceBit : Bool) (readVal : ℕ) (hrv : readVal < 2 ^ w)
    (st st' : RAMState) (probe : ProbeTuple) (hinv : RAMStateInv w st)
    (hstep : stepRAMMicro w R A u rowNum choiceBit readVal st = some (st', probe)) :
    RAMStateInv w st' ∧ ChoiceOk st choiceBit ∧
    probe.rowNum = rowNum ∧ probe.addr < 2 ^ w ∧ probe.val < 2 ^ w ∧
    ((probe.reg = MemRegion.descr ∧ probe.isWrite = false ∧ probe.addr < R * A) ∨
      probe.reg = MemRegion.work ∨
      (probe.reg = MemRegion.out ∧ probe.isWrite = true ∧ probe.val < 2) ∨
      (probe.reg = MemRegion.dummy ∧ probe.isWrite = false ∧ probe.val = 0)) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
  have h2 : 2 < 2 ^ w := lt_of_lt_of_le (by decide : 2 < 2 ^ 3)
    (Nat.pow_le_pow_right (by decide) hw)
  have hwpos : 0 < 2 ^ w := Nat.two_pow_pos w
  unfold stepRAMMicro at hstep
  by_cases hpad : st.padded = true
  · rw [if_pos hpad] at hstep
    by_cases hc : st.halted = some true ∧ choiceBit = false
    · rw [if_pos hc] at hstep; cases hstep
      refine ⟨hinv, (fun hc' => by rw [hc.2] at hc'; cases hc'), rfl, hwpos, hwpos, ?_⟩
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    · rw [if_neg hc] at hstep; cases hstep
  · have hpadf : st.padded = false := Bool.eq_false_iff.mpr hpad
    rw [if_neg (by simp [hpadf])] at hstep
    have hhalt_f : st.halted.isSome = false := by
      rcases hinv.1 with ⟨_, hhn⟩ | hst_eq
      · simp [hhn]
      · rw [hst_eq] at hpadf; cases hpadf
    rw [if_neg (by simp [hhalt_f])] at hstep
    by_cases hph : st.phase.val < 5
    · rw [dif_pos hph] at hstep
      by_cases hfc : st.pc + st.phase.val < R * A ∧ choiceBit = false
      · rw [if_pos hfc] at hstep; cases hstep
        have hhn : st.halted = none := by
          rcases hinv.1 with ⟨_, hhn⟩ | hst_eq
          · exact hhn
          · rw [hst_eq] at hpadf; cases hpadf
        refine ⟨⟨Or.inl ⟨hpadf, hhn⟩,
          hinv.2.1, hinv.2.2.1, fun b => ?_⟩, (fun hc' => by rw [hfc.2] at hc'; cases hc'),
          rfl, lt_trans hfc.1 hRA, hrv, Or.inl ⟨rfl, rfl, hfc.1⟩⟩
        dsimp only [Function.update]
        split_ifs with hb
        · subst hb; exact ⟨hrv, fun hle => by dsimp only at hle; omega⟩
        · refine ⟨(hinv.2.2.2 b).1, fun hle => (hinv.2.2.2 b).2 (by omega)⟩
      · rw [if_neg hfc] at hstep; cases hstep
    · rw [dif_neg hph] at hstep
      have hph5 : st.phase.val = 5 := by have := st.phase.isLt; omega
      cases hop : decodeRAMOpcode (st.buf 0) with
      | none => rw [hop] at hstep; cases hstep
      | some op =>
        rw [hop] at hstep
        dsimp only at hstep
        by_cases hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16
        · rw [dif_pos hxyz] at hstep
          cases op with
          | loadImm =>
            dsimp only at hstep
            by_cases hcb : choiceBit = false
            · rw [if_pos hcb] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨RAMStateInv_advance w _ _
                  (regs_update_lt w st.regs hinv.2.1 _ _ (ramWordMask_lt w _ hwpos)) hpc,
                  (fun hc' => by rw [hcb] at hc'; cases hc'), rfl, hwpos, hwpos,
                  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hcb] at hstep; cases hstep
          | copy =>
            dsimp only at hstep
            by_cases hcb : choiceBit = false
            · rw [if_pos hcb] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨RAMStateInv_advance w _ _
                  (regs_update_lt w st.regs hinv.2.1 _ _ (hinv.2.1 _)) hpc,
                  (fun hc' => by rw [hcb] at hc'; cases hc'), rfl, hwpos, hwpos,
                  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hcb] at hstep; cases hstep
          | add =>
            dsimp only at hstep
            by_cases hcb : choiceBit = false
            · rw [if_pos hcb] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨RAMStateInv_advance w _ _
                  (regs_update_lt w st.regs hinv.2.1 _ _ (ramWordMask_lt w _ hwpos)) hpc,
                  (fun hc' => by rw [hcb] at hc'; cases hc'), rfl, hwpos, hwpos,
                  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hcb] at hstep; cases hstep
          | sub =>
            dsimp only at hstep
            by_cases hcb : choiceBit = false
            · rw [if_pos hcb] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨RAMStateInv_advance w _ _
                  (regs_update_lt w st.regs hinv.2.1 _ _ (ramWordMask_lt w _ hwpos)) hpc,
                  (fun hc' => by rw [hcb] at hc'; cases hc'), rfl, hwpos, hwpos,
                  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hcb] at hstep; cases hstep
          | band =>
            dsimp only at hstep
            by_cases hcb : choiceBit = false
            · rw [if_pos hcb] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨RAMStateInv_advance w _ _
                  (regs_update_lt w st.regs hinv.2.1 _ _
                    (lt_of_le_of_lt Nat.and_le_left (hinv.2.1 _))) hpc,
                  (fun hc' => by rw [hcb] at hc'; cases hc'), rfl, hwpos, hwpos,
                  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hcb] at hstep; cases hstep
          | bxor =>
            dsimp only at hstep
            by_cases hcb : choiceBit = false
            · rw [if_pos hcb] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨RAMStateInv_advance w _ _
                  (regs_update_lt w st.regs hinv.2.1 _ _
                    (Nat.xor_lt_two_pow (hinv.2.1 _) (hinv.2.1 _))) hpc,
                  (fun hc' => by rw [hcb] at hc'; cases hc'), rfl, hwpos, hwpos,
                  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hcb] at hstep; cases hstep
          | shl =>
            dsimp only at hstep
            by_cases hcb : choiceBit = false
            · rw [if_pos hcb] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨RAMStateInv_advance w _ _
                  (regs_update_lt w st.regs hinv.2.1 _ _ (by
                    split_ifs
                    · exact ramWordMask_lt w _ hwpos
                    · exact hwpos)) hpc,
                  (fun hc' => by rw [hcb] at hc'; cases hc'), rfl, hwpos, hwpos,
                  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hcb] at hstep; cases hstep
          | shr =>
            dsimp only at hstep
            by_cases hcb : choiceBit = false
            · rw [if_pos hcb] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨RAMStateInv_advance w _ _
                  (regs_update_lt w st.regs hinv.2.1 _ _ (by
                    split_ifs
                    · exact ramWordMask_lt w _ hwpos
                    · exact hwpos)) hpc,
                  (fun hc' => by rw [hcb] at hc'; cases hc'), rfl, hwpos, hwpos,
                  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hcb] at hstep; cases hstep
          | ult =>
            dsimp only at hstep
            by_cases hcb : choiceBit = false
            · rw [if_pos hcb] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨RAMStateInv_advance w _ _
                  (regs_update_lt w st.regs hinv.2.1 _ _ (by
                    split_ifs
                    · exact h1
                    · exact hwpos)) hpc,
                  (fun hc' => by rw [hcb] at hc'; cases hc'), rfl, hwpos, hwpos,
                  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hcb] at hstep; cases hstep
          | loadDescr =>
            dsimp only at hstep
            by_cases hac : st.regs ⟨st.buf 2, hxyz.2.1⟩ < R * A ∧ choiceBit = false
            · rw [if_pos hac] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨RAMStateInv_advance w _ _
                  (regs_update_lt w st.regs hinv.2.1 _ _ (ramWordMask_lt w _ hwpos)) hpc,
                  (fun hc' => by rw [hac.2] at hc'; cases hc'),
                  rfl, lt_trans hac.1 hRA, hrv, Or.inl ⟨rfl, rfl, hac.1⟩⟩
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hac] at hstep; cases hstep
          | loadWork =>
            dsimp only at hstep
            by_cases hcb : choiceBit = false
            · rw [if_pos hcb] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨RAMStateInv_advance w _ _
                  (regs_update_lt w st.regs hinv.2.1 _ _ (ramWordMask_lt w _ hwpos)) hpc,
                  (fun hc' => by rw [hcb] at hc'; cases hc'),
                  rfl, ramWordMask_lt w _ hwpos, hrv, Or.inr (Or.inl rfl)⟩
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hcb] at hstep; cases hstep
          | storeWork =>
            dsimp only at hstep
            by_cases hcb : choiceBit = false
            · rw [if_pos hcb] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨RAMStateInv_advance w _ _ hinv.2.1 hpc,
                  (fun hc' => by rw [hcb] at hc'; cases hc'),
                  rfl, ramWordMask_lt w _ hwpos, ramWordMask_lt w _ hwpos, Or.inr (Or.inl rfl)⟩
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hcb] at hstep; cases hstep
          | storeOut =>
            dsimp only at hstep
            by_cases hac : st.regs ⟨st.buf 2, hxyz.2.1⟩ < R * u / 16 ∧
                st.regs ⟨st.buf 1, hxyz.1⟩ < 2 ∧ choiceBit = false
            · rw [if_pos hac] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨RAMStateInv_advance w _ _ hinv.2.1 hpc,
                  (fun hc' => by rw [hac.2.2] at hc'; cases hc'),
                  rfl, lt_of_lt_of_le hac.1 hU16, lt_trans hac.2.1 h2,
                  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hac.2.1⟩))⟩
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hac] at hstep; cases hstep
          | jz =>
            dsimp only at hstep
            by_cases hcb : choiceBit = false
            · rw [if_pos hcb] at hstep
              by_cases hpc : (if st.regs ⟨st.buf 1, hxyz.1⟩ = 0 then ramWordMask w (st.buf 4)
                  else st.pc + 5) < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨RAMStateInv_advance w _ _ hinv.2.1 hpc,
                  (fun hc' => by rw [hcb] at hc'; cases hc'), rfl, hwpos, hwpos,
                  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hcb] at hstep; cases hstep
          | choice =>
            dsimp only at hstep
            by_cases hpc : st.pc + 5 < 2 ^ w
            · rw [if_pos hpc] at hstep; cases hstep
              refine ⟨RAMStateInv_advance w _ _
                (regs_update_lt w st.regs hinv.2.1 _ _ (by
                  split_ifs
                  · exact h1
                  · exact hwpos)) hpc,
                fun _ => ⟨hpadf, hph5, hop⟩, rfl, hwpos, hwpos,
                Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
            · rw [if_neg hpc] at hstep; cases hstep
          | accept =>
            dsimp only at hstep
            by_cases hcb : choiceBit = false
            · rw [if_pos hcb] at hstep; cases hstep
              refine ⟨⟨Or.inr rfl, fun _ => hwpos, hwpos, fun _ => ⟨hwpos, fun _ => rfl⟩⟩,
                (fun hc' => by rw [hcb] at hc'; cases hc'), rfl, hwpos, hwpos,
                Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
            · rw [if_neg hcb] at hstep; cases hstep
          | reject =>
            dsimp only at hstep
            cases hstep
        · rw [dif_neg hxyz] at hstep
          cases hstep

private theorem stepRAMMicro_eq_of_readVal (w R A u rowNum : ℕ) (choiceBit : Bool)
    (rv1 rv2 : ℕ) (st st' : RAMState) (probe : ProbeTuple)
    (hstep : stepRAMMicro w R A u rowNum choiceBit rv1 st = some (st', probe))
    (hrv : (probe.reg = MemRegion.descr ∨ probe.reg = MemRegion.work) ∧ probe.isWrite = false →
      rv1 = rv2) :
    stepRAMMicro w R A u rowNum choiceBit rv2 st = some (st', probe) := by
  unfold stepRAMMicro at hstep ⊢
  by_cases hpad : st.padded = true
  · rw [if_pos hpad] at hstep ⊢; exact hstep
  · rw [if_neg hpad] at hstep ⊢
    by_cases hhalt : st.halted.isSome = true
    · rw [if_pos hhalt] at hstep ⊢; exact hstep
    · rw [if_neg hhalt] at hstep ⊢
      by_cases hph : st.phase.val < 5
      · rw [dif_pos hph] at hstep ⊢
        by_cases hfc : st.pc + st.phase.val < R * A ∧ choiceBit = false
        · rw [if_pos hfc] at hstep ⊢; cases hstep
          have heq : rv1 = rv2 := hrv ⟨Or.inl rfl, rfl⟩
          rw [heq]
        · rw [if_neg hfc] at hstep; cases hstep
      · rw [dif_neg hph] at hstep ⊢
        cases hop : decodeRAMOpcode (st.buf 0) with
        | none => rw [hop] at hstep; cases hstep
        | some op =>
          rw [hop] at hstep
          dsimp only at hstep ⊢
          by_cases hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16
          · rw [dif_pos hxyz] at hstep ⊢
            cases op with
            | loadDescr =>
              dsimp only at hstep ⊢
              by_cases hac : st.regs ⟨st.buf 2, hxyz.2.1⟩ < R * A ∧ choiceBit = false
              · rw [if_pos hac] at hstep ⊢
                by_cases hpc : st.pc + 5 < 2 ^ w
                · rw [if_pos hpc] at hstep ⊢; cases hstep
                  have heq : rv1 = rv2 := hrv ⟨Or.inl rfl, rfl⟩
                  rw [heq]
                · rw [if_neg hpc] at hstep; cases hstep
              · rw [if_neg hac] at hstep; cases hstep
            | loadWork =>
              dsimp only at hstep ⊢
              by_cases hcb : choiceBit = false
              · rw [if_pos hcb] at hstep ⊢
                by_cases hpc : st.pc + 5 < 2 ^ w
                · rw [if_pos hpc] at hstep ⊢; cases hstep
                  have heq : rv1 = rv2 := hrv ⟨Or.inr rfl, rfl⟩
                  rw [heq]
                · rw [if_neg hpc] at hstep; cases hstep
              · rw [if_neg hcb] at hstep; cases hstep
            | loadImm | copy | add | sub | band | bxor | shl | shr | ult | storeWork | storeOut
              | jz | choice | accept | reject =>
              dsimp only at hstep ⊢
              exact hstep
          · rw [dif_neg hxyz] at hstep
            cases hstep

private theorem ValidDiagParams.three_le_w (P : ValidDiagParams) : 3 ≤ P.w := by
  have h1 : 1 < P.M / 2 + 2 := by have := P.hn; omega
  have h2 : 1 ≤ Nat.clog 2 (P.M / 2 + 2) := Nat.clog_pos (by decide) h1
  rw [P.hw]; omega

private theorem ValidDiagParams.RA_lt_two_pow_w (P : ValidDiagParams) :
    P.R * P.A < 2 ^ P.w :=
  lt_trans P.RA_lt_simEnd (lt_of_le_of_lt (Nat.sub_le _ _) P.Ru_lt_two_pow_w)

private theorem ValidDiagParams.U16_le_two_pow_w (P : ValidDiagParams) :
    P.R * P.u / 16 ≤ 2 ^ P.w :=
  le_trans (Nat.div_le_self _ _) (le_of_lt P.Ru_lt_two_pow_w)

private theorem RAMStateInv_init (w : ℕ) : RAMStateInv w ramInitState :=
  ⟨Or.inl ⟨rfl, rfl⟩, fun _ => Nat.two_pow_pos w, Nat.two_pow_pos w,
    fun _ => ⟨Nat.two_pow_pos w, fun _ => rfl⟩⟩

private theorem runRAMPrefix_some_of_le (w R A u : ℕ) (Dc : Fin (R * A) → ℕ)
    (ch : Fin (ramSeqNumSteps R A u) → Bool) :
    ∀ n m, m ≤ n →
      (runRAMPrefix w R A u Dc ch n).isSome = true →
      (runRAMPrefix w R A u Dc ch m).isSome = true
  | 0, m, _, h => by rcases (by omega : m = 0) with rfl; exact h
  | n + 1, m, hm, h => by
    by_cases heq : m = n + 1
    · subst heq; exact h
    · have hmn : m ≤ n := by omega
      apply runRAMPrefix_some_of_le w R A u Dc ch n m hmn
      rw [runRAMPrefix] at h
      split_ifs at h with hk
      · cases hp : runRAMPrefix w R A u Dc ch n with
        | none => rw [hp] at h; simp at h
        | some _ => simp
      · simp at h

private def ramReadVal (w R A : ℕ) (Dc : Fin (R * A) → ℕ) (st : RAMState)
    (workMem : ℕ → ℕ) : ℕ :=
  if st.padded then 0
  else if st.phase.val < 5 then
    if h : st.pc + st.phase.val < R * A then Dc ⟨st.pc + st.phase.val, h⟩ else 0
  else
    match decodeRAMOpcode (st.buf 0) with
    | some RAMOpcode.loadDescr =>
      if hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16 then
        if h : st.regs ⟨st.buf 2, hxyz.2.1⟩ < R * A then
          Dc ⟨st.regs ⟨st.buf 2, hxyz.2.1⟩, h⟩
        else 0
      else 0
    | some RAMOpcode.loadWork =>
      if hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16 then
        workMem (ramWordMask w (st.regs ⟨st.buf 2, hxyz.2.1⟩))
      else 0
    | _ => 0

private theorem runRAMSeqStep_eq_ramReadVal (w R A u rowNum : ℕ) (Dc : Fin (R * A) → ℕ)
    (choiceBit : Bool) (st : RAMState) (workMem outMem : ℕ → ℕ) :
    runRAMSeqStep w R A u rowNum Dc choiceBit st workMem outMem =
      match stepRAMMicro w R A u rowNum choiceBit (ramReadVal w R A Dc st workMem) st with
      | none => none
      | some (st', probe) =>
        let workMem' :=
          if probe.reg = MemRegion.work ∧ probe.isWrite then
            Function.update workMem probe.addr probe.val
          else workMem
        let outMem' :=
          if probe.reg = MemRegion.out ∧ probe.isWrite then
            Function.update outMem probe.addr probe.val
          else outMem
        some (st', workMem', outMem') := rfl

private theorem runRAMSeqStep_readVal_lt (w R A _u _rowNum : ℕ) (Dc : Fin (R * A) → ℕ)
    (hDc : ∀ a : Fin (R * A), Dc a < 2 ^ w) (workMem : ℕ → ℕ) (hwm : ∀ a, workMem a < 2 ^ w)
    (st : RAMState) : ramReadVal w R A Dc st workMem < 2 ^ w := by
  unfold ramReadVal
  have hwpos : 0 < 2 ^ w := Nat.two_pow_pos w
  by_cases hpad : st.padded
  · rw [if_pos hpad]; exact hwpos
  · rw [if_neg hpad]
    by_cases hph : st.phase.val < 5
    · rw [if_pos hph]
      split_ifs
      · exact hDc _
      · exact hwpos
    · rw [if_neg hph]
      cases decodeRAMOpcode (st.buf 0) with
      | none => exact hwpos
      | some op =>
        cases op <;> dsimp only <;> try exact hwpos
        · by_cases hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16
          · rw [dif_pos hxyz]
            split_ifs
            · exact hDc _
            · exact hwpos
          · rw [dif_neg hxyz]; exact hwpos
        · by_cases hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16
          · rw [dif_pos hxyz]; exact hwm _
          · rw [dif_neg hxyz]; exact hwpos

private theorem runRAMPrefix_inv (w R A u : ℕ) (Dc : Fin (R * A) → ℕ)
    (hw : 3 ≤ w) (hRA : R * A < 2 ^ w) (hU16 : R * u / 16 ≤ 2 ^ w) (hU : R * u < 2 ^ w)
    (hDc : ∀ a : Fin (R * A), Dc a < 2 ^ w) (ch : Fin (ramSeqNumSteps R A u) → Bool) :
    ∀ k (st : RAMState) (workMem outMem : ℕ → ℕ),
      runRAMPrefix w R A u Dc ch k = some (st, workMem, outMem) →
      RAMStateInv w st ∧ (∀ a, workMem a < 2 ^ w) ∧ (∀ a, outMem a < 2)
  | 0, st, workMem, outMem, h => by
    rw [runRAMPrefix] at h
    cases h
    exact ⟨RAMStateInv_init w, fun _ => Nat.two_pow_pos w, fun _ => by dsimp only; decide⟩
  | k + 1, st', workMem', outMem', h => by
    rw [runRAMPrefix] at h
    split_ifs at h with hk
    cases hprev : runRAMPrefix w R A u Dc ch k with
    | none => rw [hprev] at h; cases h
    | some triple =>
      rcases triple with ⟨st, workMem, outMem⟩
      rw [hprev] at h
      obtain ⟨hinv, hwm, hom⟩ := runRAMPrefix_inv w R A u Dc hw hRA hU16 hU hDc ch k
        st workMem outMem hprev
      dsimp only at h
      rw [runRAMSeqStep_eq_ramReadVal] at h
      cases hst : stepRAMMicro w R A u (R * A + k) (ch ⟨k, hk⟩)
          (ramReadVal w R A Dc st workMem) st with
      | none => rw [hst] at h; cases h
      | some sp =>
        rcases sp with ⟨st1, probe⟩
        rw [hst] at h
        cases h
        have hrow : R * A + k < 2 ^ w := by
          unfold ramSeqNumSteps at hk
          have : R * A + k < R * u - R * u / 16 := by omega
          exact lt_of_lt_of_le this (le_trans (Nat.sub_le _ _) (le_of_lt hU))
        have hrv := runRAMSeqStep_readVal_lt w R A u (R * A + k) Dc hDc workMem hwm st
        obtain ⟨hinv', _, _, _, hvp, hcases⟩ :=
          stepRAMMicro_inv w R A u (R * A + k) hw hRA hU16 hrow (ch ⟨k, hk⟩) _ hrv
            st st' probe hinv hst
        refine ⟨hinv', fun a => ?_, fun a => ?_⟩
        · split_ifs with h1
          · dsimp only [Function.update]; split_ifs with ha
            · subst ha; exact hvp
            · exact hwm a
          · exact hwm a
        · split_ifs with h2
          · dsimp only [Function.update]; split_ifs with ha
            · subst ha
              rcases hcases with ⟨_, hwf, _⟩ | hwreg | ⟨_, _, hv2⟩ | ⟨_, hwf, _⟩
              · rw [h2.2] at hwf; cases hwf
              · rw [h2.1] at hwreg; cases hwreg
              · exact hv2
              · rw [h2.2] at hwf; cases hwf
            · exact hom a
          · exact hom a

private def canonStepData (P : ValidDiagParams)
    (ch : Fin (ramSeqNumSteps P.R P.A P.u) → Bool) (k : ℕ) :
    RAMState × RAMState × ProbeTuple × (ℕ → ℕ) × (ℕ → ℕ) :=
  if hk : k < ramSeqNumSteps P.R P.A P.u then
    match runRAMPrefix P.w P.R P.A P.u P.Dc ch k with
    | none => (ramInitState, ramInitState, ⟨MemRegion.dummy, 0, 0, false, 0⟩, fun _ => 0,
        fun _ => 0)
    | some (st, workMem, outMem) =>
      match stepRAMMicro P.w P.R P.A P.u (P.R * P.A + k) (ch ⟨k, hk⟩)
          (ramReadVal P.w P.R P.A P.Dc st workMem) st with
      | none => (st, st, ⟨MemRegion.dummy, 0, 0, false, 0⟩, workMem, outMem)
      | some (st', probe) => (st, st', probe, workMem, outMem)
  else (ramInitState, ramInitState, ⟨MemRegion.dummy, 0, 0, false, 0⟩, fun _ => 0, fun _ => 0)

private def canonProbe0 (P : ValidDiagParams)
    (ch : Fin (ramSeqNumSteps P.R P.A P.u) → Bool) (outMem : ℕ → ℕ)
    (r : Fin (2 ^ P.L)) : ProbeTuple :=
  if hrA : r.val < P.R * P.A then
    ⟨MemRegion.descr, r.val, r.val, true, P.Dc ⟨r.val, hrA⟩⟩
  else if P.R * P.u - P.R * P.u / 16 ≤ r.val then
    let outIdx := r.val - (P.R * P.u - P.R * P.u / 16)
    ⟨MemRegion.out, outIdx, r.val, false, outMem outIdx⟩
  else (canonStepData P ch (r.val - P.R * P.A)).2.2.1

private def canonRowWord (P : ValidDiagParams)
    (ch : Fin (ramSeqNumSteps P.R P.A P.u) → Bool) (outMem : ℕ → ℕ)
    (r : Fin (2 ^ P.L)) (d : Fin (diagRowWords P.L)) : ℕ :=
  if hd25 : d.val < 25 then
    if hrA : r.val < P.R * P.A then 0
    else if hsim : P.R * P.u - P.R * P.u / 16 ≤ r.val then 0
    else
      let k := r.val - P.R * P.A
      have hk : k < ramSeqNumSteps P.R P.A P.u := by unfold ramSeqNumSteps; omega
      ramWordsOfState (canonStepData P ch k).1 (ch ⟨k, hk⟩) ⟨d.val, hd25⟩
  else if d.val < 30 + 5 * Compression.bitonicLayerCount P.L then
    let l := (d.val - 25) / 5
    let k := (d.val - 25) % 5
    let p := applyProbeLayers P.w ((bitonicSchedule P.L).take l) (canonProbe0 P ch outMem) r
    encodeProbeWords p ⟨k, Nat.mod_lt _ (by decide)⟩
  else
    (applyProbeLayers P.w (bitonicSchedule P.L) (canonProbe0 P ch outMem) r).val

private theorem canonProbe0_lt (P : ValidDiagParams)
    (ch : Fin (ramSeqNumSteps P.R P.A P.u) → Bool) (outMem : ℕ → ℕ)
    (hseq : runRAMSeq P.w P.R P.A P.u P.Dc ch = some outMem) :
    ∀ r : Fin (2 ^ P.L),
      (canonProbe0 P ch outMem r).rowNum = r.val ∧
      (canonProbe0 P ch outMem r).addr < 2 ^ P.w ∧
      (canonProbe0 P ch outMem r).val < 2 ^ P.w := by
  have hpref : ∃ stEnd workEnd,
      runRAMPrefix P.w P.R P.A P.u P.Dc ch (ramSeqNumSteps P.R P.A P.u) =
        some (stEnd, workEnd, outMem) ∧ stEnd.halted = some true := by
    have hpos : 0 < ramSeqNumSteps P.R P.A P.u := by
      unfold ramSeqNumSteps; have := P.RA_lt_simEnd; omega
    rw [runRAMSeq_eq_prefix (hpos := hpos)] at hseq
    cases hp : runRAMPrefix P.w P.R P.A P.u P.Dc ch (ramSeqNumSteps P.R P.A P.u) with
    | none => rw [hp] at hseq; cases hseq
    | some tri =>
      rcases tri with ⟨stEnd, workEnd, outEnd⟩
      rw [hp] at hseq; dsimp only at hseq
      split_ifs at hseq with hh
      · cases hseq
        exact ⟨stEnd, workEnd, rfl, hh⟩
  rcases hpref with ⟨stEnd, workEnd, hpref_eq, _⟩
  intro r
  have hr_pow : r.val < 2 ^ P.w :=
    lt_of_lt_of_le r.isLt (by rw [← P.Ru_eq_pow]; exact le_of_lt P.Ru_lt_two_pow_w)
  unfold canonProbe0
  by_cases hrA : r.val < P.R * P.A
  · rw [dif_pos hrA]
    exact ⟨rfl, hr_pow, P.hDc ⟨r.val, hrA⟩⟩
  · rw [dif_neg hrA]
    by_cases hsim : P.R * P.u - P.R * P.u / 16 ≤ r.val
    · rw [if_pos hsim]
      have h2 : 2 < 2 ^ P.w := lt_of_lt_of_le (by decide : 2 < 2 ^ 3)
        (Nat.pow_le_pow_right (by decide) P.three_le_w)
      have hom := (runRAMPrefix_inv P.w P.R P.A P.u P.Dc P.three_le_w P.RA_lt_two_pow_w
        P.U16_le_two_pow_w P.Ru_lt_two_pow_w P.hDc ch _ stEnd workEnd outMem hpref_eq).2.2
      exact ⟨rfl, lt_of_le_of_lt (Nat.sub_le _ _) hr_pow, lt_trans (hom _) h2⟩
    · rw [if_neg hsim]
      let k := r.val - P.R * P.A
      have hk : k < ramSeqNumSteps P.R P.A P.u := by unfold ramSeqNumSteps; omega
      have hsome : (runRAMPrefix P.w P.R P.A P.u P.Dc ch (k + 1)).isSome = true :=
        runRAMPrefix_some_of_le P.w P.R P.A P.u P.Dc ch (ramSeqNumSteps P.R P.A P.u) (k + 1)
          hk (by rw [hpref_eq]; rfl)
      have hsome_k : (runRAMPrefix P.w P.R P.A P.u P.Dc ch k).isSome = true :=
        runRAMPrefix_some_of_le P.w P.R P.A P.u P.Dc ch (k + 1) k (Nat.le_succ k) hsome
      cases hpk : runRAMPrefix P.w P.R P.A P.u P.Dc ch k with
      | none => rw [hpk] at hsome_k; cases hsome_k
      | some tri =>
        rcases tri with ⟨st, workMem, outM⟩
        obtain ⟨hinv, hwm, _⟩ := runRAMPrefix_inv P.w P.R P.A P.u P.Dc P.three_le_w
          P.RA_lt_two_pow_w P.U16_le_two_pow_w P.Ru_lt_two_pow_w P.hDc ch k
          st workMem outM hpk
        have hrow_eq : P.R * P.A + k = r.val := by dsimp only [k]; omega
        rw [runRAMPrefix, dif_pos hk, hpk] at hsome
        dsimp only at hsome
        rw [runRAMSeqStep_eq_ramReadVal] at hsome
        cases hst : stepRAMMicro P.w P.R P.A P.u (P.R * P.A + k) (ch ⟨k, hk⟩)
            (ramReadVal P.w P.R P.A P.Dc st workMem) st with
        | none => rw [hst] at hsome; cases hsome
        | some sp =>
          rcases sp with ⟨st', probe⟩
          have hrv := runRAMSeqStep_readVal_lt P.w P.R P.A P.u (P.R * P.A + k) P.Dc P.hDc
            workMem hwm st
          obtain ⟨_, _, hpr, hpa, hpv, _⟩ := stepRAMMicro_inv P.w P.R P.A P.u (P.R * P.A + k)
            P.three_le_w P.RA_lt_two_pow_w P.U16_le_two_pow_w (by rw [hrow_eq]; exact hr_pow)
            (ch ⟨k, hk⟩) _ hrv st st' probe hinv hst
          have hdata : (canonStepData P ch k).2.2.1 = probe := by
            unfold canonStepData
            rw [dif_pos hk, hpk]
            dsimp only
            rw [hst]
          rw [hdata, hpr, hrow_eq]
          exact ⟨rfl, hpa, hpv⟩

private def canonicalGrid (P : ValidDiagParams)
    (ch : Fin (ramSeqNumSteps P.R P.A P.u) → Bool) (outMem : ℕ → ℕ)
    (hseq : runRAMSeq P.w P.R P.A P.u P.Dc ch = some outMem) : LocalDiagGrid P.w P.L :=
  fun r d => ⟨canonRowWord P ch outMem r d, by
    have h4 : 2 ≤ P.w := le_trans (by decide) P.three_le_w
    have hpref : ∃ stEnd workEnd,
        runRAMPrefix P.w P.R P.A P.u P.Dc ch (ramSeqNumSteps P.R P.A P.u) =
          some (stEnd, workEnd, outMem) := by
      have hpos : 0 < ramSeqNumSteps P.R P.A P.u := by
        unfold ramSeqNumSteps; have := P.RA_lt_simEnd; omega
      rw [runRAMSeq_eq_prefix (hpos := hpos)] at hseq
      cases hp : runRAMPrefix P.w P.R P.A P.u P.Dc ch (ramSeqNumSteps P.R P.A P.u) with
      | none => rw [hp] at hseq; cases hseq
      | some tri =>
        rcases tri with ⟨stEnd, workEnd, outEnd⟩
        rw [hp] at hseq; dsimp only at hseq
        split_ifs at hseq
        · cases hseq
          exact ⟨stEnd, workEnd, rfl⟩
    rcases hpref with ⟨stEnd, workEnd, hpref_eq⟩
    have hp0 := canonProbe0_lt P ch outMem hseq
    have hpow : 2 ^ P.L ≤ 2 ^ P.w := by rw [← P.Ru_eq_pow]; exact le_of_lt P.Ru_lt_two_pow_w
    have hinj : Function.Injective (fun s => probeKey3 P.w (canonProbe0 P ch outMem s)) :=
      probeKey3_inj_of_rowNum P.w P.L hpow _ (fun s => (hp0 s).1)
    unfold canonRowWord
    split_ifs with hd25 hrA hsim hd_sort
    · exact Nat.two_pow_pos P.w
    · exact Nat.two_pow_pos P.w
    · dsimp only
      let k := r.val - P.R * P.A
      have hk : k < ramSeqNumSteps P.R P.A P.u := by unfold ramSeqNumSteps; omega
      have hsome : (runRAMPrefix P.w P.R P.A P.u P.Dc ch k).isSome = true :=
        runRAMPrefix_some_of_le P.w P.R P.A P.u P.Dc ch (ramSeqNumSteps P.R P.A P.u) k
          (Nat.le_of_lt hk) (by rw [hpref_eq]; rfl)
      cases hpk : runRAMPrefix P.w P.R P.A P.u P.Dc ch k with
      | none => rw [hpk] at hsome; cases hsome
      | some tri =>
        rcases tri with ⟨st, workMem, outM⟩
        obtain ⟨hinv, _⟩ := runRAMPrefix_inv P.w P.R P.A P.u P.Dc P.three_le_w
          P.RA_lt_two_pow_w P.U16_le_two_pow_w P.Ru_lt_two_pow_w P.hDc ch k
          st workMem outM hpk
        have hst_eq : (canonStepData P ch k).1 = st := by
          unfold canonStepData
          rw [dif_pos hk, hpk]
          dsimp only
          cases stepRAMMicro P.w P.R P.A P.u (P.R * P.A + k) (ch ⟨k, hk⟩) _ st <;> rfl
        rw [hst_eq]
        exact ramWordsOfState_lt P.w P.three_le_w st _ hinv _
    · dsimp only
      have hbd : ∀ p ∈ (bitonicSchedule P.L).take ((d.val - 25) / 5), p.2 ≤ p.1 ∧ p.1 < P.L :=
        fun p hp => bitonicSchedule_bounds P.L p (List.mem_of_mem_take hp)
      obtain ⟨σ, hσ⟩ := applyProbeLayers_perm_of_inj P.w P.L _ hbd _ hinj
      have hpeq : applyProbeLayers P.w ((bitonicSchedule P.L).take ((d.val - 25) / 5))
          (canonProbe0 P ch outMem) r = canonProbe0 P ch outMem (σ r) := by
        rw [hσ]; rfl
      rw [hpeq]
      have hrow_lt : (canonProbe0 P ch outMem (σ r)).rowNum < 2 ^ P.w := by
        rw [(hp0 (σ r)).1]; exact lt_of_lt_of_le (σ r).isLt hpow
      exact encodeProbeWords_lt P.w h4 _ (hp0 (σ r)).2.1 hrow_lt (hp0 (σ r)).2.2 _
    · obtain ⟨⟨σ, hσ⟩, _⟩ := applyProbeLayers_bitonicSchedule_spec P.w P.L _ hinj
      have hpeq : applyProbeLayers P.w (bitonicSchedule P.L) (canonProbe0 P ch outMem) r =
          canonProbe0 P ch outMem (σ r) := by
        rw [hσ]; rfl
      rw [hpeq]
      exact (hp0 (σ r)).2.2⟩

private theorem memValAt_descr_init (n : ℕ) (Dc : Fin n → ℕ) (p : ℕ → ProbeTuple)
    (hp : ∀ j (hj : j < n), p j = ⟨MemRegion.descr, j, j, true, Dc ⟨j, hj⟩⟩) (a : ℕ) :
    ∀ m (hm : m ≤ n),
      memValAt p MemRegion.descr a m = (if h : a < m then Dc ⟨a, lt_of_lt_of_le h hm⟩ else 0) ∧
      memValAt p MemRegion.work a m = 0 ∧
      memValAt p MemRegion.out a m = 0 ∧
      memValAt p MemRegion.dummy a m = 0
  | 0, _ => by simp [memValAt]
  | m + 1, hm => by
    have ih := memValAt_descr_init n Dc p hp a m (Nat.le_of_lt hm)
    have hpm := hp m (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold memValAt
      rw [hpm]
      dsimp only
      by_cases hma : m = a
      · subst hma
        rw [if_pos ⟨rfl, rfl, rfl⟩, dif_pos (Nat.lt_succ_self m)]
      · rw [if_neg (fun h => hma h.2.1)]
        rw [ih.1]
        by_cases ham : a < m
        · rw [dif_pos ham, dif_pos (Nat.lt_succ_of_lt ham)]
        · rw [dif_neg ham, dif_neg (by omega)]
    · unfold memValAt
      rw [hpm]
      dsimp only
      rw [if_neg (fun h => by cases h.1)]
      exact ih.2.1
    · unfold memValAt
      rw [hpm]
      dsimp only
      rw [if_neg (fun h => by cases h.1)]
      exact ih.2.2.1
    · unfold memValAt
      rw [hpm]
      dsimp only
      rw [if_neg (fun h => by cases h.1)]
      exact ih.2.2.2

private theorem memValAt_succ (p : ℕ → ProbeTuple) (reg : MemRegion) (addr k : ℕ) :
    memValAt p reg addr (k + 1) =
      if (p k).reg = reg ∧ (p k).addr = addr ∧ (p k).isWrite then (p k).val
      else memValAt p reg addr k :=
  rfl

private theorem memValAt_step (p : ℕ → ProbeTuple) (r : ℕ) (probe : ProbeTuple)
    (hp : p r = probe)
    (hcases : (probe.reg = MemRegion.descr ∧ probe.isWrite = false) ∨
      probe.reg = MemRegion.work ∨
      (probe.reg = MemRegion.out ∧ probe.isWrite = true) ∨
      (probe.reg = MemRegion.dummy ∧ probe.isWrite = false)) (a : ℕ) :
    memValAt p MemRegion.descr a (r + 1) = memValAt p MemRegion.descr a r ∧
    memValAt p MemRegion.work a (r + 1) =
      (if probe.reg = MemRegion.work ∧ probe.isWrite then
        Function.update (fun x => memValAt p MemRegion.work x r) probe.addr probe.val a
      else memValAt p MemRegion.work a r) ∧
    memValAt p MemRegion.out a (r + 1) =
      (if probe.reg = MemRegion.out ∧ probe.isWrite then
        Function.update (fun x => memValAt p MemRegion.out x r) probe.addr probe.val a
      else memValAt p MemRegion.out a r) ∧
    memValAt p MemRegion.dummy a (r + 1) = memValAt p MemRegion.dummy a r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [memValAt_succ, hp]
    rw [if_neg (fun h => by
      rcases hcases with ⟨_, hf⟩ | hw | ⟨ho, _⟩ | ⟨hd, _⟩
      · rw [h.2.2] at hf; cases hf
      · rw [h.1] at hw; cases hw
      · rw [h.1] at ho; cases ho
      · rw [h.1] at hd; cases hd)]
  · rw [memValAt_succ, hp]
    by_cases hw : probe.reg = MemRegion.work ∧ probe.isWrite = true
    · rw [if_pos hw]
      by_cases ha : probe.addr = a
      · subst ha; rw [if_pos ⟨hw.1, rfl, hw.2⟩]; simp [Function.update]
      · rw [if_neg (fun h => ha h.2.1)]; simp [Function.update, Ne.symm ha]
    · rw [if_neg hw]
      rw [if_neg (fun h => hw ⟨h.1, h.2.2⟩)]
  · rw [memValAt_succ, hp]
    by_cases ho : probe.reg = MemRegion.out ∧ probe.isWrite = true
    · rw [if_pos ho]
      by_cases ha : probe.addr = a
      · subst ha; rw [if_pos ⟨ho.1, rfl, ho.2⟩]; simp [Function.update]
      · rw [if_neg (fun h => ha h.2.1)]; simp [Function.update, Ne.symm ha]
    · rw [if_neg ho]
      rw [if_neg (fun h => ho ⟨h.1, h.2.2⟩)]
  · rw [memValAt_succ, hp]
    rw [if_neg (fun h => by
      rcases hcases with ⟨hd, _⟩ | hw | ⟨ho, _⟩ | ⟨_, hf⟩
      · rw [h.1] at hd; cases hd
      · rw [h.1] at hw; cases hw
      · rw [h.1] at ho; cases ho
      · rw [h.2.2] at hf; cases hf)]

private def canonP0Nat (P : ValidDiagParams)
    (ch : Fin (ramSeqNumSteps P.R P.A P.u) → Bool) (outMem : ℕ → ℕ) (r : ℕ) : ProbeTuple :=
  if hr : r < 2 ^ P.L then canonProbe0 P ch outMem ⟨r, hr⟩
  else ⟨MemRegion.dummy, 0, r, false, 0⟩

private theorem stepRAMMicro_read_eq (w R A u rowNum : ℕ) (Dc : Fin (R * A) → ℕ)
    (workMem : ℕ → ℕ) (chBit : Bool) (rv : ℕ) (st st' : RAMState) (probe : ProbeTuple)
    (hinv : RAMStateInv w st)
    (hstep : stepRAMMicro w R A u rowNum chBit rv st = some (st', probe)) :
    (probe.reg = MemRegion.descr ∧ probe.isWrite = false →
      ∃ h : probe.addr < R * A,
        probe.val = rv ∧ ramReadVal w R A Dc st workMem = Dc ⟨probe.addr, h⟩) ∧
    (probe.reg = MemRegion.work ∧ probe.isWrite = false →
      probe.val = rv ∧ ramReadVal w R A Dc st workMem = workMem probe.addr) ∧
    (probe.reg = MemRegion.dummy → probe.val = 0) ∧
    (probe.reg = MemRegion.out → probe.isWrite = true) := by
  unfold stepRAMMicro at hstep
  by_cases hpad : st.padded = true
  · rw [if_pos hpad] at hstep
    by_cases hc : st.halted = some true ∧ chBit = false
    · rw [if_pos hc] at hstep; cases hstep
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; cases h.1
      · intro h; cases h.1
      · intro _; rfl
      · intro h; cases h
    · rw [if_neg hc] at hstep; cases hstep
  · have hpadf : st.padded = false := Bool.eq_false_iff.mpr hpad
    rw [if_neg (by simp [hpadf])] at hstep
    have hhf : st.halted.isSome = false := by
      rcases hinv.1 with ⟨_, hhn⟩ | heq
      · simp [hhn]
      · rw [heq] at hpadf; cases hpadf
    rw [if_neg (by simp [hhf])] at hstep
    by_cases hph : st.phase.val < 5
    · rw [dif_pos hph] at hstep
      by_cases hfc : st.pc + st.phase.val < R * A ∧ chBit = false
      · rw [if_pos hfc] at hstep; cases hstep
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro _
          refine ⟨hfc.1, rfl, ?_⟩
          unfold ramReadVal
          rw [if_neg (by simp [hpadf]), if_pos hph, dif_pos hfc.1]
        · intro h; cases h.1
        · intro h; cases h
        · intro h; cases h
      · rw [if_neg hfc] at hstep; cases hstep
    · rw [dif_neg hph] at hstep
      cases hop : decodeRAMOpcode (st.buf 0) with
      | none => rw [hop] at hstep; cases hstep
      | some op =>
        rw [hop] at hstep
        dsimp only at hstep
        by_cases hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16
        · rw [dif_pos hxyz] at hstep
          cases op with
          | loadDescr =>
            dsimp only at hstep
            by_cases hac : st.regs ⟨st.buf 2, hxyz.2.1⟩ < R * A ∧ chBit = false
            · rw [if_pos hac] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro _
                  refine ⟨hac.1, rfl, ?_⟩
                  unfold ramReadVal
                  rw [if_neg (by simp [hpadf]), if_neg hph, hop, dif_pos hxyz, dif_pos hac.1]
                · intro h; cases h.1
                · intro h; cases h
                · intro h; cases h
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hac] at hstep; cases hstep
          | loadWork =>
            dsimp only at hstep
            by_cases hcb : chBit = false
            · rw [if_pos hcb] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro h; cases h.1
                · intro _
                  refine ⟨rfl, ?_⟩
                  unfold ramReadVal
                  rw [if_neg (by simp [hpadf]), if_neg hph, hop]
                  dsimp only
                  rw [dif_pos hxyz]
                · intro h; cases h
                · intro h; cases h
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hcb] at hstep; cases hstep
          | storeWork =>
            dsimp only at hstep
            by_cases hcb : chBit = false
            · rw [if_pos hcb] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro h; cases h.1
                · intro h; cases h.2
                · intro h; cases h
                · intro h; cases h
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hcb] at hstep; cases hstep
          | storeOut =>
            dsimp only at hstep
            by_cases hac : st.regs ⟨st.buf 2, hxyz.2.1⟩ < R * u / 16 ∧
                st.regs ⟨st.buf 1, hxyz.1⟩ < 2 ∧ chBit = false
            · rw [if_pos hac] at hstep
              by_cases hpc : st.pc + 5 < 2 ^ w
              · rw [if_pos hpc] at hstep; cases hstep
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro h; cases h.1
                · intro h; cases h.1
                · intro h; cases h
                · intro _; rfl
              · rw [if_neg hpc] at hstep; cases hstep
            · rw [if_neg hac] at hstep; cases hstep
          | loadImm | copy | add | sub | band | bxor | shl | shr | ult | jz | choice | accept =>
            dsimp only at hstep
            split_ifs at hstep <;> cases hstep
            all_goals
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro h; cases h.1
              · intro h; cases h.1
              · intro _; rfl
              · intro h; cases h
          | reject => dsimp only at hstep; cases hstep
        · rw [dif_neg hxyz] at hstep; cases hstep

private theorem canonStepData_mem_spec (P : ValidDiagParams)
    (ch : Fin (ramSeqNumSteps P.R P.A P.u) → Bool) (outMem : ℕ → ℕ)
    (hseq : runRAMSeq P.w P.R P.A P.u P.Dc ch = some outMem) :
    (∀ k ≤ ramSeqNumSteps P.R P.A P.u, ∃ st workMem outM,
      runRAMPrefix P.w P.R P.A P.u P.Dc ch k = some (st, workMem, outM) ∧
      (∀ a, memValAt (canonP0Nat P ch outMem) MemRegion.descr a (P.R * P.A + k) =
        if ha : a < P.R * P.A then P.Dc ⟨a, ha⟩ else 0) ∧
      (∀ a, memValAt (canonP0Nat P ch outMem) MemRegion.work a (P.R * P.A + k) = workMem a) ∧
      (∀ a, memValAt (canonP0Nat P ch outMem) MemRegion.out a (P.R * P.A + k) = outM a) ∧
      (∀ a, memValAt (canonP0Nat P ch outMem) MemRegion.dummy a (P.R * P.A + k) = 0)) ∧
    (∀ k (hk : k < ramSeqNumSteps P.R P.A P.u),
      let d := canonStepData P ch k
      runRAMPrefix P.w P.R P.A P.u P.Dc ch k = some (d.1, d.2.2.2.1, d.2.2.2.2) ∧
      stepRAMMicro P.w P.R P.A P.u (P.R * P.A + k) (ch ⟨k, hk⟩) d.2.2.1.val d.1 =
        some (d.2.1, d.2.2.1) ∧
      RAMStateInv P.w d.1 ∧ ChoiceOk d.1 (ch ⟨k, hk⟩) ∧
      (k = 0 → d.1 = ramInitState) ∧
      (k + 1 = ramSeqNumSteps P.R P.A P.u → d.2.1.halted = some true) ∧
      (k + 1 < ramSeqNumSteps P.R P.A P.u → (canonStepData P ch (k + 1)).1 = d.2.1)) := by
  have hpos : 0 < ramSeqNumSteps P.R P.A P.u := by
    unfold ramSeqNumSteps; have := P.RA_lt_simEnd; omega
  have hpref : ∃ stEnd workEnd,
      runRAMPrefix P.w P.R P.A P.u P.Dc ch (ramSeqNumSteps P.R P.A P.u) =
        some (stEnd, workEnd, outMem) ∧ stEnd.halted = some true := by
    rw [runRAMSeq_eq_prefix (hpos := hpos)] at hseq
    cases hp : runRAMPrefix P.w P.R P.A P.u P.Dc ch (ramSeqNumSteps P.R P.A P.u) with
    | none => rw [hp] at hseq; cases hseq
    | some tri =>
      rcases tri with ⟨stEnd, workEnd, outEnd⟩
      rw [hp] at hseq; dsimp only at hseq
      split_ifs at hseq with hh
      cases hseq
      exact ⟨stEnd, workEnd, rfl, hh⟩
  rcases hpref with ⟨stEnd, workEnd, hpref_eq, hhalt_end⟩
  have hmem : ∀ k (hk : k ≤ ramSeqNumSteps P.R P.A P.u), ∃ st workMem outM,
      runRAMPrefix P.w P.R P.A P.u P.Dc ch k = some (st, workMem, outM) ∧
      (∀ a, memValAt (canonP0Nat P ch outMem) MemRegion.descr a (P.R * P.A + k) =
        if ha : a < P.R * P.A then P.Dc ⟨a, ha⟩ else 0) ∧
      (∀ a, memValAt (canonP0Nat P ch outMem) MemRegion.work a (P.R * P.A + k) = workMem a) ∧
      (∀ a, memValAt (canonP0Nat P ch outMem) MemRegion.out a (P.R * P.A + k) = outM a) ∧
      (∀ a, memValAt (canonP0Nat P ch outMem) MemRegion.dummy a (P.R * P.A + k) = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨ramInitState, fun _ => 0, fun _ => 0, by rw [runRAMPrefix], ?_, ?_, ?_, ?_⟩
      all_goals
        intro a
        have hm := memValAt_descr_init (P.R * P.A) P.Dc (canonP0Nat P ch outMem)
          (fun j hj => by
            have hjL : j < 2 ^ P.L := by
              rw [← P.Ru_eq_pow]; exact lt_trans hj (lt_of_lt_of_le P.RA_lt_simEnd (Nat.sub_le _ _))
            simp only [canonP0Nat, dif_pos hjL, canonProbe0, dif_pos hj])
          a (P.R * P.A) (le_refl _)
      · exact hm.1
      · exact hm.2.1
      · exact hm.2.2.1
      · exact hm.2.2.2
    | succ k ih =>
      intro hk_le
      have hk : k < ramSeqNumSteps P.R P.A P.u := Nat.lt_of_succ_le hk_le
      obtain ⟨st, workMem, outM, hpk, hd, hw, ho, hdu⟩ := ih (Nat.le_of_lt hk)
      have hsome : (runRAMPrefix P.w P.R P.A P.u P.Dc ch (k + 1)).isSome = true :=
        runRAMPrefix_some_of_le P.w P.R P.A P.u P.Dc ch (ramSeqNumSteps P.R P.A P.u) (k + 1)
          hk_le (by rw [hpref_eq]; rfl)
      rw [runRAMPrefix, dif_pos hk, hpk] at hsome
      dsimp only at hsome
      rw [runRAMSeqStep_eq_ramReadVal] at hsome
      cases hst : stepRAMMicro P.w P.R P.A P.u (P.R * P.A + k) (ch ⟨k, hk⟩)
          (ramReadVal P.w P.R P.A P.Dc st workMem) st with
      | none => rw [hst] at hsome; cases hsome
      | some sp =>
        rcases sp with ⟨st', probe⟩
        obtain ⟨hinv, hwm, _⟩ := runRAMPrefix_inv P.w P.R P.A P.u P.Dc P.three_le_w
          P.RA_lt_two_pow_w P.U16_le_two_pow_w P.Ru_lt_two_pow_w P.hDc ch k
          st workMem outM hpk
        have hrow : P.R * P.A + k < 2 ^ P.w := by
          unfold ramSeqNumSteps at hk
          exact lt_of_lt_of_le (by omega) (le_of_lt P.Ru_lt_two_pow_w)
        have hrv := runRAMSeqStep_readVal_lt P.w P.R P.A P.u (P.R * P.A + k) P.Dc P.hDc
          workMem hwm st
        obtain ⟨_, _, _, _, _, hcases⟩ := stepRAMMicro_inv P.w P.R P.A P.u (P.R * P.A + k)
          P.three_le_w P.RA_lt_two_pow_w P.U16_le_two_pow_w hrow (ch ⟨k, hk⟩) _ hrv
          st st' probe hinv hst
        have hr_lt : P.R * P.A + k < 2 ^ P.L := by
          unfold ramSeqNumSteps at hk
          rw [← P.Ru_eq_pow]
          omega
        have hdata : (canonStepData P ch k).2.2.1 = probe := by
          unfold canonStepData; rw [dif_pos hk, hpk]; dsimp only; rw [hst]
        have hp_eq : canonP0Nat P ch outMem (P.R * P.A + k) = probe := by
          simp only [canonP0Nat, dif_pos hr_lt, canonProbe0,
            dif_neg (show ¬ P.R * P.A + k < P.R * P.A by omega),
            if_neg (show ¬ P.R * P.u - P.R * P.u / 16 ≤ P.R * P.A + k by
              unfold ramSeqNumSteps at hk; omega)]
          have hksub : P.R * P.A + k - P.R * P.A = k := by omega
          rw [hksub, hdata]
        have hstep_m := memValAt_step (canonP0Nat P ch outMem) (P.R * P.A + k) probe hp_eq
          (by rcases hcases with ⟨h1, h2, _⟩ | h1 | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
              · exact Or.inl ⟨h1, h2⟩
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
        let workMem' : ℕ → ℕ :=
          if probe.reg = MemRegion.work ∧ probe.isWrite then
            Function.update workMem probe.addr probe.val
          else workMem
        let outMem' : ℕ → ℕ :=
          if probe.reg = MemRegion.out ∧ probe.isWrite then
            Function.update outM probe.addr probe.val
          else outM
        refine ⟨st', workMem', outMem', ?_, ?_, ?_, ?_, ?_⟩
        · rw [runRAMPrefix, dif_pos hk, hpk]; dsimp only; rw [runRAMSeqStep_eq_ramReadVal, hst]
        · intro a; rw [← Nat.add_assoc, (hstep_m a).1, hd a]
        · intro a
          have hwf : (fun x => memValAt (canonP0Nat P ch outMem) MemRegion.work x
              (P.R * P.A + k)) = workMem := funext hw
          rw [← Nat.add_assoc, (hstep_m a).2.1, hwf, hw a]
          dsimp only [workMem']
          by_cases hwc : probe.reg = MemRegion.work ∧ probe.isWrite = true
          · rw [if_pos hwc, if_pos hwc]
          · rw [if_neg hwc, if_neg hwc]
        · intro a
          have hof : (fun x => memValAt (canonP0Nat P ch outMem) MemRegion.out x
              (P.R * P.A + k)) = outM := funext ho
          rw [← Nat.add_assoc, (hstep_m a).2.2.1, hof, ho a]
          dsimp only [outMem']
          by_cases hoc : probe.reg = MemRegion.out ∧ probe.isWrite = true
          · rw [if_pos hoc, if_pos hoc]
          · rw [if_neg hoc, if_neg hoc]
        · intro a; rw [← Nat.add_assoc, (hstep_m a).2.2.2, hdu a]
  refine ⟨hmem, fun k hk => ?_⟩
  obtain ⟨st, workMem, outM, hpk, hd, hw, _, _⟩ := hmem k (Nat.le_of_lt hk)
  have hsome : (runRAMPrefix P.w P.R P.A P.u P.Dc ch (k + 1)).isSome = true :=
    runRAMPrefix_some_of_le P.w P.R P.A P.u P.Dc ch (ramSeqNumSteps P.R P.A P.u) (k + 1)
      hk (by rw [hpref_eq]; rfl)
  rw [runRAMPrefix, dif_pos hk, hpk] at hsome
  dsimp only at hsome
  rw [runRAMSeqStep_eq_ramReadVal] at hsome
  cases hst : stepRAMMicro P.w P.R P.A P.u (P.R * P.A + k) (ch ⟨k, hk⟩)
      (ramReadVal P.w P.R P.A P.Dc st workMem) st with
  | none => rw [hst] at hsome; cases hsome
  | some sp =>
    rcases sp with ⟨st', probe⟩
    obtain ⟨hinv, hwm, _⟩ := runRAMPrefix_inv P.w P.R P.A P.u P.Dc P.three_le_w
      P.RA_lt_two_pow_w P.U16_le_two_pow_w P.Ru_lt_two_pow_w P.hDc ch k
      st workMem outM hpk
    have hrow : P.R * P.A + k < 2 ^ P.w := by
      unfold ramSeqNumSteps at hk
      exact lt_of_lt_of_le (by omega) (le_of_lt P.Ru_lt_two_pow_w)
    have hrv := runRAMSeqStep_readVal_lt P.w P.R P.A P.u (P.R * P.A + k) P.Dc P.hDc
      workMem hwm st
    obtain ⟨_, hch_ok, _, _, _, _⟩ := stepRAMMicro_inv P.w P.R P.A P.u (P.R * P.A + k)
      P.three_le_w P.RA_lt_two_pow_w P.U16_le_two_pow_w hrow (ch ⟨k, hk⟩) _ hrv
      st st' probe hinv hst
    have hd_eq : canonStepData P ch k = (st, st', probe, workMem, outM) := by
      unfold canonStepData; rw [dif_pos hk, hpk]; dsimp only; rw [hst]
    rw [hd_eq]
    dsimp only
    obtain ⟨hrd, hrw, hrdum, hrout⟩ :=
      stepRAMMicro_read_eq P.w P.R P.A P.u (P.R * P.A + k) P.Dc workMem (ch ⟨k, hk⟩) _
        st st' probe hinv hst
    have hrv_eq : (probe.reg = MemRegion.descr ∨ probe.reg = MemRegion.work) ∧
        probe.isWrite = false →
        ramReadVal P.w P.R P.A P.Dc st workMem = probe.val := by
      intro ⟨hreg, hwf⟩
      rcases hreg with hdreg | hwreg
      · exact (hrd ⟨hdreg, hwf⟩).choose_spec.1.symm
      · exact (hrw ⟨hwreg, hwf⟩).1.symm
    have hst_next : ∃ workNext outNext,
        runRAMPrefix P.w P.R P.A P.u P.Dc ch (k + 1) = some (st', workNext, outNext) := by
      rw [runRAMPrefix, dif_pos hk, hpk]; dsimp only; rw [runRAMSeqStep_eq_ramReadVal, hst]
      exact ⟨_, _, rfl⟩
    refine ⟨hpk, stepRAMMicro_eq_of_readVal _ _ _ _ _ _ _ _ _ _ _ hst hrv_eq, hinv, hch_ok,
      fun hk0 => by subst hk0; rw [runRAMPrefix] at hpk; cases hpk; rfl,
      fun hkl => ?_, fun hk1 => ?_⟩
    · rcases hst_next with ⟨workNext, outNext, hrun1⟩
      rw [hkl, hpref_eq] at hrun1
      cases hrun1
      exact hhalt_end
    · rcases hst_next with ⟨workNext, outNext, hrun1⟩
      unfold canonStepData
      rw [dif_pos hk1, hrun1]
      dsimp only
      split <;> rfl

private theorem applyProbeLayers_take_succ (w L l : ℕ) (hl : l < (bitonicSchedule L).length)
    (v : Fin (2 ^ L) → ProbeTuple) :
    applyProbeLayers w ((bitonicSchedule L).take (l + 1)) v =
      let pair := (bitonicSchedule L).getD l (0, 0)
      applyProbeLayerSafe w pair.1 pair.2 (applyProbeLayers w ((bitonicSchedule L).take l) v) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hl]
  dsimp only [Option.toList]
  rw [applyProbeLayers_append]
  unfold applyProbeLayers
  simp only [List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hl, Option.getD_some]

private theorem canonicalGrid_valid (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (P : ValidDiagParams) (ch : Fin (ramSeqNumSteps P.R P.A P.u) → Bool) (outMem : ℕ → ℕ)
    (hseq : runRAMSeq P.w P.R P.A P.u P.Dc ch = some outMem) :
    (∀ r : Fin (2 ^ P.L), localRowCheck P (canonicalGrid P ch outMem hseq) r = true) ∧
    (∀ i : Fin P.R,
      localOutCheck qOracle P (canonicalGrid P ch outMem hseq) i =
        checkJobStreamWith qOracle P.w (natRoot200 P.M)
          (fun j => if j < P.u / 16 then decide (outMem (i.val + P.R * j) % 2 = 1) else false)
          (P.u / 16) 0 (P.u / 16 + 1)) ∧
    (∀ k : Fin (ramSeqNumSteps P.R P.A P.u),
      (localRowVec P (canonicalGrid P ch outMem hseq) (P.R * P.A + k.val) 24 == 1) = ch k) := by
  let V := canonicalGrid P ch outMem hseq
  obtain ⟨hmem_k, hstep_k⟩ := canonStepData_mem_spec P ch outMem hseq
  have hpow : 2 ^ P.L ≤ 2 ^ P.w := by rw [← P.Ru_eq_pow]; exact le_of_lt P.Ru_lt_two_pow_w
  have hp0 := canonProbe0_lt P ch outMem hseq
  have hinj : Function.Injective (fun s => probeKey3 P.w (canonProbe0 P ch outMem s)) :=
    probeKey3_inj_of_rowNum P.w P.L hpow _ (fun s => (hp0 s).1)
  have hvec_25 : ∀ r : Fin (2 ^ P.L), ∀ (f : Fin 25),
      localRowVec P V r.val f.val =
        if hrA : r.val < P.R * P.A then 0
        else if hsim : P.R * P.u - P.R * P.u / 16 ≤ r.val then 0
        else
          let k := r.val - P.R * P.A
          have hk : k < ramSeqNumSteps P.R P.A P.u := by unfold ramSeqNumSteps; omega
          ramWordsOfState (canonStepData P ch k).1 (ch ⟨k, hk⟩) f := by
    intro r f
    have hf_lt : f.val < diagRowWords P.L := by unfold diagRowWords; omega
    unfold localRowVec V canonicalGrid canonRowWord
    rw [dif_pos r.isLt, dif_pos hf_lt]
    simp only [dif_pos f.isLt, Fin.eta]
  have hvec_probe : ∀ (r : Fin (2 ^ P.L)) (l : ℕ) (hl : l ≤ Compression.bitonicLayerCount P.L),
      decodeProbeTuple (localRowVec P V r.val) (25 + 5 * l) =
        some (applyProbeLayers P.w ((bitonicSchedule P.L).take l) (canonProbe0 P ch outMem) r) := by
    intro r l hl
    apply decodeProbeTuple_encode
    intro k
    have hoff : 25 + 5 * l + k.val < diagRowWords P.L := by
      unfold diagRowWords; have := k.isLt; omega
    unfold localRowVec V canonicalGrid canonRowWord
    rw [dif_pos r.isLt, dif_pos hoff]
    dsimp only
    rw [dif_neg (by omega), if_pos (by have := k.isLt; omega)]
    have hdiv : (25 + 5 * l + k.val - 25) / 5 = l := by
      rw [show 25 + 5 * l + k.val - 25 = k.val + 5 * l by omega,
        Nat.add_mul_div_left _ _ (by decide : 0 < 5), Nat.div_eq_of_lt k.isLt, Nat.zero_add]
    have hmod : (25 + 5 * l + k.val - 25) % 5 = k.val := by
      rw [show 25 + 5 * l + k.val - 25 = 5 * l + k.val by omega,
        Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt k.isLt]
    simp only [hdiv, hmod, Fin.eta]
  have hvec_cur : ∀ r : Fin (2 ^ P.L),
      localRowVec P V r.val (30 + 5 * Compression.bitonicLayerCount P.L) =
        (applyProbeLayers P.w (bitonicSchedule P.L) (canonProbe0 P ch outMem) r).val := by
    intro r
    have hoff : 30 + 5 * Compression.bitonicLayerCount P.L < diagRowWords P.L := by
      unfold diagRowWords; omega
    unfold localRowVec V canonicalGrid canonRowWord
    rw [dif_pos r.isLt, dif_pos hoff]
    dsimp only
    rw [dif_neg (by omega), if_neg (by omega)]
  have hreads : ∀ r : Fin (2 ^ P.L), (canonProbe0 P ch outMem r).isWrite = false →
      (canonProbe0 P ch outMem r).val =
        memValAt (canonP0Nat P ch outMem) (canonProbe0 P ch outMem r).reg
          (canonProbe0 P ch outMem r).addr r.val := by
    intro r hrf
    by_cases hrA : r.val < P.R * P.A
    · simp only [canonProbe0, dif_pos hrA] at hrf; cases hrf
    · by_cases hsim : P.R * P.u - P.R * P.u / 16 ≤ r.val
      · simp only [canonProbe0, dif_neg hrA, if_pos hsim] at hrf ⊢
        obtain ⟨stEnd, workEnd, outM, hpe, _, _, ho, _⟩ := hmem_k (ramSeqNumSteps P.R P.A P.u)
          (le_refl _)
        have hpos : 0 < ramSeqNumSteps P.R P.A P.u := by
          unfold ramSeqNumSteps; have := P.RA_lt_simEnd; omega
        rw [runRAMSeq_eq_prefix (hpos := hpos), hpe] at hseq
        dsimp only at hseq; split_ifs at hseq; cases hseq
        have hgap := memValAt_eq_of_no_write (canonP0Nat P ch outMem) MemRegion.out
          (r.val - (P.R * P.u - P.R * P.u / 16)) (P.R * P.A + ramSeqNumSteps P.R P.A P.u) r.val
          (by unfold ramSeqNumSteps; omega) (fun j hj1 hj2 hm => by
            have hjL : j < 2 ^ P.L := lt_trans hj2 r.isLt
            simp only [canonP0Nat, dif_pos hjL, canonProbe0,
              dif_neg (show ¬ j < P.R * P.A by omega),
              if_pos (show P.R * P.u - P.R * P.u / 16 ≤ j by
                unfold ramSeqNumSteps at hj1; omega)] at hm
            cases hm.2.2)
        have hsim_eq : P.R * P.A + ramSeqNumSteps P.R P.A P.u = P.R * P.u - P.R * P.u / 16 := by
          unfold ramSeqNumSteps; have := P.RA_lt_simEnd; omega
        rw [hgap, hsim_eq, ← hsim_eq, ho]
      · let k := r.val - P.R * P.A
        have hk : k < ramSeqNumSteps P.R P.A P.u := by unfold ramSeqNumSteps; omega
        have hrow_eq : P.R * P.A + k = r.val := by dsimp only [k]; omega
        obtain ⟨hpk, hst, hinv, _, _, _⟩ := hstep_k k hk
        obtain ⟨st0, workMem, outM, hpk', hd', hw', _, hdu'⟩ := hmem_k k (Nat.le_of_lt hk)
        rw [hpk] at hpk'; cases hpk'
        have hp_eq : canonProbe0 P ch outMem r = (canonStepData P ch k).2.2.1 := by
          simp only [canonProbe0, dif_neg hrA, if_neg hsim]; rfl
        rw [hp_eq] at hrf ⊢
        rw [← hrow_eq]
        obtain ⟨_, _, _, hpk1, _⟩ := hmem_k (k + 1) hk
        rw [runRAMPrefix, dif_pos hk, hpk] at hpk1
        dsimp only at hpk1
        rw [runRAMSeqStep_eq_ramReadVal] at hpk1
        cases hst_rv : stepRAMMicro P.w P.R P.A P.u (P.R * P.A + k) (ch ⟨k, hk⟩)
            (ramReadVal P.w P.R P.A P.Dc (canonStepData P ch k).1
              (canonStepData P ch k).2.2.2.1) (canonStepData P ch k).1 with
        | none => rw [hst_rv] at hpk1; cases hpk1
        | some sp =>
          have hd_sp : (canonStepData P ch k).2.1 = sp.1 ∧
              (canonStepData P ch k).2.2.1 = sp.2 := by
            unfold canonStepData
            rw [dif_pos hk, hpk]; dsimp only; rw [hst_rv]
            exact ⟨rfl, rfl⟩
          have hst_rv' : stepRAMMicro P.w P.R P.A P.u (P.R * P.A + k) (ch ⟨k, hk⟩)
              (ramReadVal P.w P.R P.A P.Dc (canonStepData P ch k).1
                (canonStepData P ch k).2.2.2.1) (canonStepData P ch k).1 =
              some ((canonStepData P ch k).2.1, (canonStepData P ch k).2.2.1) :=
            hst_rv.trans (congrArg some (Prod.ext hd_sp.1.symm hd_sp.2.symm))
          obtain ⟨hrd, hrw, hrdum, hrout⟩ := stepRAMMicro_read_eq P.w P.R P.A P.u
            (P.R * P.A + k) P.Dc (canonStepData P ch k).2.2.2.1 (ch ⟨k, hk⟩) _ _ _ _
            hinv hst_rv'
          cases hreg : (canonStepData P ch k).2.2.1.reg with
          | descr =>
            obtain ⟨haddr, h1, h2⟩ := hrd ⟨hreg, hrf⟩
            rw [hd', dif_pos haddr, h1, h2]
          | work =>
            obtain ⟨h1, h2⟩ := hrw ⟨hreg, hrf⟩
            rw [hw', h1, h2]
          | out =>
            have htr := hrout hreg
            rw [hrf] at htr; cases htr
          | dummy =>
            rw [hrdum hreg, hdu']
  have hsorted := sortedMemCheck_sound hpow (canonProbe0 P ch outMem)
    (fun r => ⟨(hp0 r).1, (hp0 r).2.1⟩)
    (applyProbeLayers P.w (bitonicSchedule P.L) (canonProbe0 P ch outMem))
    (applyProbeLayers_bitonicSchedule_spec P.w P.L _ hinj).1.choose
    (applyProbeLayers_bitonicSchedule_spec P.w P.L _ hinj).1.choose_spec
    (applyProbeLayers_bitonicSchedule_spec P.w P.L _ hinj).2 hreads
  refine ⟨fun r => ?_, fun i => ?_, fun k => ?_⟩
  · unfold localRowCheck
    dsimp only
    have hp0_eq : decodeProbeTuple (localRowVec P V r.val) 25 =
        some (canonProbe0 P ch outMem r) := by
      simpa [applyProbeLayers] using hvec_probe r 0 (Nat.zero_le _)
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hp0_eq]; dsimp only
      rw [if_neg (not_not.mpr (hp0 r).1)]
      by_cases hrA : r.val < P.R * P.A
      · rw [dif_pos hrA, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        refine ⟨fun f _ => ?_, ?_⟩
        · rw [hvec_25 r f, dif_pos hrA]; rfl
        · simp only [canonProbe0, dif_pos hrA]
      · rw [dif_neg hrA]
        by_cases hsim : P.R * P.u - P.R * P.u / 16 ≤ r.val
        · rw [if_pos hsim, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
          refine ⟨fun f _ => ?_, ?_⟩
          · rw [hvec_25 r f, dif_neg hrA, dif_pos hsim]; rfl
          · obtain ⟨stEnd, workEnd, outM, hpe, _, _, ho, _⟩ := hmem_k (ramSeqNumSteps P.R P.A P.u)
              (le_refl _)
            have hpos : 0 < ramSeqNumSteps P.R P.A P.u := by
              unfold ramSeqNumSteps; have := P.RA_lt_simEnd; omega
            rw [runRAMSeq_eq_prefix (hpos := hpos), hpe] at hseq
            dsimp only at hseq; split_ifs at hseq; cases hseq
            have hom := (runRAMPrefix_inv P.w P.R P.A P.u P.Dc P.three_le_w P.RA_lt_two_pow_w
              P.U16_le_two_pow_w P.Ru_lt_two_pow_w P.hDc ch _ stEnd workEnd outMem hpe).2.2
            rw [canonProbe0, dif_neg hrA, if_pos hsim]
            exact ⟨rfl, rfl, rfl, hom _⟩
        · rw [if_neg hsim]
          let k := r.val - P.R * P.A
          have hk : k < ramSeqNumSteps P.R P.A P.u := by unfold ramSeqNumSteps; omega
          have hrow_eq : P.R * P.A + k = r.val := by dsimp only [k]; omega
          obtain ⟨hpk, hst, hinv, hch_ok, hinit, hhalt, hsucc⟩ := hstep_k k hk
          have hdec_st := decodeRAMStateVec_ramWordsOfState P.w (canonStepData P ch k).1
            (ch ⟨k, hk⟩) hinv hch_ok (localRowVec P V r.val) (fun f => by
              rw [hvec_25 r f, dif_neg hrA, dif_neg hsim])
          rw [hdec_st.1]; dsimp only
          have hp_eq : canonProbe0 P ch outMem r = (canonStepData P ch k).2.2.1 := by
            simp only [canonProbe0, dif_neg hrA, if_neg hsim]; rfl
          have hst' : stepRAMMicro P.w P.R P.A P.u r.val (ch ⟨k, hk⟩)
              (canonStepData P ch k).2.2.1.val (canonStepData P ch k).1 =
              some ((canonStepData P ch k).2.1, (canonStepData P ch k).2.2.1) := by
            rw [← hrow_eq]; exact hst
          rw [hdec_st.2, hp_eq, hst']; dsimp only
          rw [Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨?_, decide_eq_true rfl⟩, ?_⟩
          · by_cases hr0 : r.val = P.R * P.A
            · rw [if_pos hr0, decide_eq_true_eq]
              exact hinit (by dsimp only [k]; omega)
            · rw [if_neg hr0]
          · by_cases hnext : r.val + 1 < P.R * P.u - P.R * P.u / 16
            · rw [if_pos hnext]
              have hr_pow2 : r.val + 1 < 2 ^ P.L :=
                lt_of_lt_of_eq (by omega : r.val + 1 < P.R * P.u) P.Ru_eq_pow
              obtain ⟨m, hm, _⟩ := diagMaskSlot_of_mem P.L_pos
                ((diag_xor_masks_cover_all P.L_pos).2.2.2 r.val hr_pow2)
              rw [hm]; dsimp only
              have hxor : r.val ^^^ (r.val ^^^ (r.val + 1)) = r.val + 1 := by
                rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
              rw [hxor]
              have hk1 : k + 1 < ramSeqNumSteps P.R P.A P.u := by unfold ramSeqNumSteps; omega
              let r1 : Fin (2 ^ P.L) := ⟨r.val + 1, hr_pow2⟩
              have hr1_nlt : ¬ r1.val < P.R * P.A := by dsimp only [r1]; omega
              have hr1_nsim : ¬ P.R * P.u - P.R * P.u / 16 ≤ r1.val := by dsimp only [r1]; omega
              have hk1_eq : r1.val - P.R * P.A = k + 1 := by dsimp only [r1, k]; omega
              obtain ⟨hpk1, _, hinv1, hch1, _, _, _⟩ := hstep_k (k + 1) hk1
              have hdec_st1 := decodeRAMStateVec_ramWordsOfState P.w
                (canonStepData P ch (k + 1)).1 (ch ⟨k + 1, hk1⟩) hinv1 hch1
                (localRowVec P V (r.val + 1)) (fun f => by
                  change localRowVec P V r1.val f.val = _
                  simp only [hvec_25 r1 f, dif_neg hr1_nlt, dif_neg hr1_nsim, hk1_eq])
              rw [hdec_st1.1]; dsimp only
              exact decide_eq_true (hsucc hk1)
            · rw [if_neg hnext, decide_eq_true_eq]
              exact hhalt (by unfold ramSeqNumSteps; omega)
    · rw [List.all_eq_true]
      intro lIdx _
      have hl : lIdx.val < (bitonicSchedule P.L).length := by
        rw [bitonicSchedule_length]; exact lIdx.isLt
      have hmem : (bitonicSchedule P.L).getD lIdx.val (0, 0) ∈ bitonicSchedule P.L := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
        exact List.getElem_mem hl
      have hstr : ((bitonicSchedule P.L).getD lIdx.val (0, 0)).2 < P.L := by
        have hb := bitonicSchedule_bounds P.L _ hmem
        omega
      obtain ⟨m, hm, _⟩ := diagMaskSlot_of_mem P.L_pos
        ((diag_xor_masks_cover_all P.L_pos).2.2.1 _ hstr)
      let mask := 2 ^ ((bitonicSchedule P.L).getD lIdx.val (0, 0)).2
      let rmate : Fin (2 ^ P.L) := ⟨r.val ^^^ mask,
        Nat.xor_lt_two_pow r.isLt (Nat.pow_lt_pow_right (by decide) hstr)⟩
      rw [hm, hvec_probe r lIdx.val (Nat.le_of_lt lIdx.isLt),
        hvec_probe rmate lIdx.val (Nat.le_of_lt lIdx.isLt),
        hvec_probe r (lIdx.val + 1) lIdx.isLt]
      rw [decide_eq_true_eq, applyProbeLayers_take_succ P.w P.L lIdx.val hl]
      rw [applyProbeLayerSafe, dif_pos hstr, applyProbeLayer]
    · have htake : (bitonicSchedule P.L).take (Compression.bitonicLayerCount P.L) =
          bitonicSchedule P.L :=
        List.take_of_length_le (le_of_eq (bitonicSchedule_length P.L))
      have hvec_sorted : decodeProbeTuple (localRowVec P V r.val)
          (25 + 5 * Compression.bitonicLayerCount P.L) =
          some (applyProbeLayers P.w (bitonicSchedule P.L) (canonProbe0 P ch outMem) r) := by
        have hvp := hvec_probe r (Compression.bitonicLayerCount P.L) (le_refl _)
        rw [htake] at hvp
        exact hvp
      rw [hvec_sorted]; dsimp only; rw [hvec_cur]
      have hs_sorted := hsorted
      unfold sortedMemCheck at hs_sorted
      rw [List.all_eq_true] at hs_sorted
      have hr_sorted := hs_sorted r (List.mem_finRange r)
      by_cases hr0 : r.val = 0
      · rw [if_pos hr0]
        rw [dif_pos hr0] at hr_sorted
        exact hr_sorted
      · rw [if_neg hr0]
        rw [dif_neg hr0] at hr_sorted
        have hr_lt : (r.val - 1) + 1 < 2 ^ P.L := by have := r.isLt; omega
        obtain ⟨m, hm, _⟩ := diagMaskSlot_of_mem P.L_pos
          ((diag_xor_masks_cover_all P.L_pos).2.2.2 (r.val - 1) hr_lt)
        have hmask_eq : (r.val - 1) + 1 = r.val := by omega
        rw [hmask_eq] at hm
        have hxor : r.val ^^^ ((r.val - 1) ^^^ r.val) = r.val - 1 := by
          rw [Nat.xor_comm (r.val - 1) r.val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        let rprev : Fin (2 ^ P.L) := ⟨r.val - 1, by omega⟩
        have hvec_sorted_prev : decodeProbeTuple (localRowVec P V rprev.val)
            (25 + 5 * Compression.bitonicLayerCount P.L) =
            some (applyProbeLayers P.w (bitonicSchedule P.L) (canonProbe0 P ch outMem) rprev) := by
          have hvp := hvec_probe rprev (Compression.bitonicLayerCount P.L) (le_refl _)
          rw [htake] at hvp
          exact hvp
        rw [hm, hxor]; dsimp only
        rw [show (fun off => localRowVec P V (r.val - 1) off) = localRowVec P V rprev.val from rfl,
          hvec_sorted_prev, hvec_cur rprev]
        exact hr_sorted
  · unfold localOutCheck
    congr 1
    funext j
    by_cases hj : j < P.u / 16
    · rw [if_pos hj, if_pos hj]
      have hj_pow : P.R * (P.u - P.u / 16) + i.val + P.R * j < 2 ^ P.L := by
        rw [← P.Ru_eq_pow]
        have h1 : i.val + P.R * j < P.R * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        have h2 : P.R * (P.u - P.u / 16) + (i.val + P.R * j) <
            P.R * (P.u - P.u / 16) + P.R * (j + 1) := Nat.add_lt_add_left h1 _
        have h3 : P.R * (P.u - P.u / 16) + P.R * (j + 1) ≤ P.R * P.u := by
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left _ (by omega)
        rw [Nat.add_assoc]
        exact lt_of_lt_of_le h2 h3
      let r : Fin (2 ^ P.L) := ⟨P.R * (P.u - P.u / 16) + i.val + P.R * j, hj_pow⟩
      have hsim_eq : P.R * (P.u - P.u / 16) = P.R * P.u - P.R * P.u / 16 := by
        rw [Nat.mul_sub_left_distrib, P.U16_eq]
      have hrA : ¬ r.val < P.R * P.A := by
        dsimp only [r]
        have hA : P.A ≤ P.u / 16 := P.hAu
        have h16 : 16 ≤ P.u := P.hu16
        have hmul : P.R * P.A ≤ P.R * (P.u - P.u / 16) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have hsim : P.R * P.u - P.R * P.u / 16 ≤ r.val := by
        dsimp only [r]; rw [← hsim_eq]; omega
      have hval29 : localRowVec P V r.val 29 = outMem (i.val + P.R * j) := by
        unfold localRowVec V canonicalGrid canonRowWord
        rw [dif_pos r.isLt, dif_pos (by unfold diagRowWords; omega)]
        dsimp only
        rw [dif_neg (by decide), if_pos (by omega)]
        have hdiv : (29 - 25) / 5 = 0 := by decide
        have hmod : (29 - 25) % 5 = 4 := by decide
        simp only [hdiv, hmod, List.take_zero, applyProbeLayers, List.foldl_nil,
          encodeProbeWords, canonProbe0, dif_neg hrA, if_pos hsim]
        have hsub : r.val - (P.R * P.u - P.R * P.u / 16) = i.val + P.R * j := by
          dsimp only [r]; rw [← hsim_eq]; omega
        rw [hsub]
      change decide (localRowVec P V r.val 29 % 2 = 1) = decide (outMem (i.val + P.R * j) % 2 = 1)
      rw [hval29]
    · rw [if_neg hj, if_neg hj]
  · have hr_lt : P.R * P.A + k.val < 2 ^ P.L := by
      rw [← P.Ru_eq_pow]; unfold ramSeqNumSteps at k; have := k.isLt; omega
    let r : Fin (2 ^ P.L) := ⟨P.R * P.A + k.val, hr_lt⟩
    have hrA : ¬ r.val < P.R * P.A := by dsimp only [r]; omega
    have hsim : ¬ P.R * P.u - P.R * P.u / 16 ≤ r.val := by
      dsimp only [r]; unfold ramSeqNumSteps at k; have := k.isLt; omega
    have hk_eq : r.val - P.R * P.A = k.val := by dsimp only [r]; omega
    have h24 : localRowVec P V r.val 24 = if ch k then 1 else 0 := by
      rw [hvec_25 r ⟨24, by decide⟩, dif_neg hrA, dif_neg hsim]
      simp only [hk_eq, ramWordsOfState]
      rfl
    change (localRowVec P V r.val 24 == 1) = ch k
    rw [h24]
    cases ch k <;> decide

private theorem localRowVec_lt (P : ValidDiagParams) (V : LocalDiagGrid P.w P.L)
    (r : Fin (2 ^ P.L)) (off : ℕ) : localRowVec P V r.val off < 2 ^ P.w := by
  unfold localRowVec
  rw [dif_pos r.isLt]
  split_ifs
  · exact (V ⟨r.val, r.isLt⟩ _).isLt
  · exact Nat.two_pow_pos P.w

private def chV (P : ValidDiagParams) (V : LocalDiagGrid P.w P.L) :
    Fin (ramSeqNumSteps P.R P.A P.u) → Bool :=
  fun k => localRowVec P V (P.R * P.A + k.val) 24 == 1

private theorem valid_localGrid_eq_canonicalGrid
    (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (P : ValidDiagParams) (V : LocalDiagGrid P.w P.L)
    (hrow : ∀ r : Fin (2 ^ P.L), localRowCheck P V r = true) :
    ∃ (outMem : ℕ → ℕ) (hseq : runRAMSeq P.w P.R P.A P.u P.Dc (chV P V) = some outMem),
      V = canonicalGrid P (chV P V) outMem hseq ∧
      (∀ i : Fin P.R,
        localOutCheck qOracle P V i =
          checkJobStreamWith qOracle P.w (natRoot200 P.M)
            (fun j => if j < P.u / 16 then decide (outMem (i.val + P.R * j) % 2 = 1) else false)
            (P.u / 16) 0 (P.u / 16 + 1)) := by
  have hrow_parts : ∀ r : Fin (2 ^ P.L),
      (match decodeProbeTuple (localRowVec P V r.val) 25 with
        | none => false
        | some p0 =>
          if p0.rowNum ≠ r.val then false
          else if hrA : r.val < P.R * P.A then
            ((List.finRange 25).all fun f => decide (localRowVec P V r.val f.val = 0)) &&
              decide (p0 = ⟨MemRegion.descr, r.val, r.val, true, P.Dc ⟨r.val, hrA⟩⟩)
          else if P.R * P.u - P.R * P.u / 16 ≤ r.val then
            ((List.finRange 25).all fun f => decide (localRowVec P V r.val f.val = 0)) &&
              decide (p0.reg = MemRegion.out ∧ p0.addr = r.val - (P.R * P.u - P.R * P.u / 16) ∧
                p0.isWrite = false ∧ p0.val < 2)
          else
            match decodeRAMStateVec (localRowVec P V r.val) with
            | none => false
            | some st =>
              match stepRAMMicro P.w P.R P.A P.u r.val (localRowVec P V r.val 24 == 1)
                  p0.val st with
              | none => false
              | some (st', expectedProbe) =>
                (if r.val = P.R * P.A then decide (st = ramInitState) else true) &&
                decide (p0 = expectedProbe) &&
                if r.val + 1 < P.R * P.u - P.R * P.u / 16 then
                  match diagMaskSlot P.L (r.val ^^^ (r.val + 1)) with
                  | none => false
                  | some _ =>
                    match decodeRAMStateVec (fun off =>
                        match diagMaskSlot P.L (r.val ^^^ (r.val + 1)) with
                        | none => 0
                        | some _ => localRowVec P V (r.val ^^^ (r.val ^^^ (r.val + 1))) off) with
                    | none => false
                    | some stNext => decide (stNext = st')
                else decide (st'.halted = some true)) = true ∧
      ((List.finRange (Compression.bitonicLayerCount P.L)).all fun lIdx =>
        match diagMaskSlot P.L (2 ^ ((bitonicSchedule P.L).getD lIdx.val (0, 0)).2),
              decodeProbeTuple (localRowVec P V r.val) (25 + 5 * lIdx.val),
              decodeProbeTuple (fun off =>
                match diagMaskSlot P.L (2 ^ ((bitonicSchedule P.L).getD lIdx.val (0, 0)).2) with
                | none => 0
                | some _ => localRowVec P V
                    (r.val ^^^ 2 ^ ((bitonicSchedule P.L).getD lIdx.val (0, 0)).2) off)
                (25 + 5 * lIdx.val),
              decodeProbeTuple (localRowVec P V r.val) (25 + 5 * (lIdx.val + 1)) with
        | some _, some pSelf, some pMate, some pOut =>
          decide (pOut = probeCompareExchange P.w
            ((bitonicSchedule P.L).getD lIdx.val (0, 0)).1
            ((bitonicSchedule P.L).getD lIdx.val (0, 0)).2 r.val pSelf pMate)
        | _, _, _, _ => false) = true ∧
      (match decodeProbeTuple (localRowVec P V r.val)
            (25 + 5 * Compression.bitonicLayerCount P.L) with
        | none => false
        | some pFinal =>
          if r.val = 0 then
            sortedMemStepOk P.w false pFinal 0 pFinal
              (localRowVec P V r.val (30 + 5 * Compression.bitonicLayerCount P.L))
          else
            match diagMaskSlot P.L ((r.val - 1) ^^^ r.val),
                  decodeProbeTuple (fun off =>
                    match diagMaskSlot P.L ((r.val - 1) ^^^ r.val) with
                    | none => 0
                    | some _ => localRowVec P V (r.val ^^^ ((r.val - 1) ^^^ r.val)) off)
                    (25 + 5 * Compression.bitonicLayerCount P.L) with
            | some _, some pPrev =>
              sortedMemStepOk P.w true pPrev
                (match diagMaskSlot P.L ((r.val - 1) ^^^ r.val) with
                | none => 0
                | some _ => localRowVec P V (r.val ^^^ ((r.val - 1) ^^^ r.val))
                    (30 + 5 * Compression.bitonicLayerCount P.L))
                pFinal (localRowVec P V r.val (30 + 5 * Compression.bitonicLayerCount P.L))
            | _, _ => false) = true := by
    intro r
    have hr := hrow r
    unfold localRowCheck at hr
    dsimp only at hr
    rw [Bool.and_eq_true, Bool.and_eq_true] at hr
    exact ⟨hr.1.1, hr.1.2, hr.2⟩
  let p0V : Fin (2 ^ P.L) → ProbeTuple := fun r =>
    (decodeProbeTuple (localRowVec P V r.val) 25).getD ⟨MemRegion.dummy, 0, r.val, false, 0⟩
  have hp0V_dec : ∀ r : Fin (2 ^ P.L),
      decodeProbeTuple (localRowVec P V r.val) 25 = some (p0V r) ∧
      (p0V r).rowNum = r.val ∧ (p0V r).addr < 2 ^ P.w := by
    intro r
    have hr := (hrow_parts r).1
    dsimp only [p0V]
    cases hdec : decodeProbeTuple (localRowVec P V r.val) 25 with
    | none => rw [hdec] at hr; cases hr
    | some p0 =>
      rw [hdec] at hr; dsimp only at hr ⊢
      by_cases hne : p0.rowNum = r.val
      · have h1 := decodeProbeTuple_unique _ 25 p0 hdec ⟨1, by decide⟩
        dsimp only [encodeProbeWords] at h1
        refine ⟨rfl, hne, ?_⟩
        simp only [Option.getD_some]
        rw [← h1]
        exact localRowVec_lt P V r 26
      · rw [if_pos hne] at hr; cases hr
  have hvec_probe : ∀ l ≤ Compression.bitonicLayerCount P.L, ∀ r : Fin (2 ^ P.L),
      decodeProbeTuple (localRowVec P V r.val) (25 + 5 * l) =
        some (applyProbeLayers P.w ((bitonicSchedule P.L).take l) p0V r) := by
    intro l
    induction l with
    | zero =>
      intro _ r
      simpa [applyProbeLayers] using (hp0V_dec r).1
    | succ l ih =>
      intro hl r
      have hl' : l < Compression.bitonicLayerCount P.L := Nat.lt_of_succ_le hl
      have hlay := (hrow_parts r).2.1
      rw [List.all_eq_true] at hlay
      have hlay_l := hlay ⟨l, hl'⟩ (List.mem_finRange _)
      have hlen : l < (bitonicSchedule P.L).length := by rw [bitonicSchedule_length]; exact hl'
      have hmem : (bitonicSchedule P.L).getD l (0, 0) ∈ bitonicSchedule P.L := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
        exact List.getElem_mem hlen
      have hstr : ((bitonicSchedule P.L).getD l (0, 0)).2 < P.L :=
        lt_of_le_of_lt (bitonicSchedule_bounds P.L _ hmem).1 (bitonicSchedule_bounds P.L _ hmem).2
      obtain ⟨m, hm, _⟩ := diagMaskSlot_of_mem P.L_pos
        ((diag_xor_masks_cover_all P.L_pos).2.2.1 _ hstr)
      let mask := 2 ^ ((bitonicSchedule P.L).getD l (0, 0)).2
      let rmate : Fin (2 ^ P.L) := ⟨r.val ^^^ mask,
        Nat.xor_lt_two_pow r.isLt (Nat.pow_lt_pow_right (by decide) hstr)⟩
      dsimp only at hlay_l
      rw [hm, ih (Nat.le_of_lt hl') r, ih (Nat.le_of_lt hl') rmate] at hlay_l
      cases hdec : decodeProbeTuple (localRowVec P V r.val) (25 + 5 * (l + 1)) with
      | none => rw [hdec] at hlay_l; cases hlay_l
      | some pOut =>
        rw [hdec] at hlay_l; dsimp only at hlay_l
        rw [decide_eq_true_eq] at hlay_l
        rw [hlay_l, applyProbeLayers_take_succ P.w P.L l hlen, applyProbeLayerSafe, dif_pos hstr,
          applyProbeLayer]
  let p0VNat : ℕ → ProbeTuple := fun k =>
    if hk : k < 2 ^ P.L then p0V ⟨k, hk⟩ else ⟨MemRegion.dummy, 0, k, false, 0⟩
  let sorted := applyProbeLayers P.w (bitonicSchedule P.L) p0V
  let curVal : Fin (2 ^ P.L) → ℕ := fun r =>
    localRowVec P V r.val (30 + 5 * Compression.bitonicLayerCount P.L)
  have htake : (bitonicSchedule P.L).take (Compression.bitonicLayerCount P.L) =
      bitonicSchedule P.L :=
    List.take_of_length_le (le_of_eq (bitonicSchedule_length P.L))
  have hvec_sorted : ∀ r : Fin (2 ^ P.L),
      decodeProbeTuple (localRowVec P V r.val) (25 + 5 * Compression.bitonicLayerCount P.L) =
        some (sorted r) := by
    intro r
    have hvp := hvec_probe (Compression.bitonicLayerCount P.L) (le_refl _) r
    rw [htake] at hvp
    exact hvp
  have hsorted_chk : sortedMemCheck P.w sorted curVal = true := by
    unfold sortedMemCheck
    rw [List.all_eq_true]
    intro r _
    have hs := (hrow_parts r).2.2
    rw [hvec_sorted r] at hs; dsimp only at hs
    by_cases hr0 : r.val = 0
    · rw [dif_pos hr0]; rw [if_pos hr0] at hs; exact hs
    · rw [dif_neg hr0]; rw [if_neg hr0] at hs
      have hr_lt : (r.val - 1) + 1 < 2 ^ P.L := by have := r.isLt; omega
      obtain ⟨m, hm, _⟩ := diagMaskSlot_of_mem P.L_pos
        ((diag_xor_masks_cover_all P.L_pos).2.2.2 (r.val - 1) hr_lt)
      have hmask_eq : (r.val - 1) + 1 = r.val := by omega
      rw [hmask_eq] at hm
      have hxor : r.val ^^^ ((r.val - 1) ^^^ r.val) = r.val - 1 := by
        rw [Nat.xor_comm (r.val - 1) r.val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      let rprev : Fin (2 ^ P.L) := ⟨r.val - 1, by omega⟩
      rw [hm, hxor] at hs; dsimp only at hs
      rw [show (fun off => localRowVec P V (r.val - 1) off) = localRowVec P V rprev.val from rfl,
        hvec_sorted rprev] at hs
      exact hs
  have hpow : 2 ^ P.L ≤ 2 ^ P.w := by rw [← P.Ru_eq_pow]; exact le_of_lt P.Ru_lt_two_pow_w
  have hinj : Function.Injective (fun r => probeKey3 P.w (p0V r)) :=
    probeKey3_inj_of_rowNum P.w P.L hpow _ (fun r => (hp0V_dec r).2.1)
  have hspec := applyProbeLayers_bitonicSchedule_spec P.w P.L p0V hinj
  obtain ⟨hcur_eq, hreads⟩ := sortedMemCheck_complete hpow p0V
    (fun r => ⟨(hp0V_dec r).2.1, (hp0V_dec r).2.2⟩) sorted hspec.1.choose hspec.1.choose_spec
    hspec.2 curVal hsorted_chk
  have hdescr : ∀ a (ha : a < P.R * P.A),
      p0VNat a = ⟨MemRegion.descr, a, a, true, P.Dc ⟨a, ha⟩⟩ := by
    intro a ha
    have ha_pow : a < 2 ^ P.L := by rw [← P.Ru_eq_pow]; have := P.RA_lt_simEnd; omega
    let r : Fin (2 ^ P.L) := ⟨a, ha_pow⟩
    have hr := (hrow_parts r).1
    rw [(hp0V_dec r).1] at hr; dsimp only at hr
    rw [if_neg (not_not.mpr (hp0V_dec r).2.1), dif_pos ha, Bool.and_eq_true,
      decide_eq_true_eq] at hr
    dsimp only [p0VNat]
    rw [dif_pos ha_pow]
    exact hr.2
  have hmem_init : ∀ a,
      (memValAt p0VNat MemRegion.descr a (P.R * P.A) =
        if ha : a < P.R * P.A then P.Dc ⟨a, ha⟩ else 0) ∧
      memValAt p0VNat MemRegion.work a (P.R * P.A) = 0 ∧
      memValAt p0VNat MemRegion.out a (P.R * P.A) = 0 ∧
      memValAt p0VNat MemRegion.dummy a (P.R * P.A) = 0 :=
    fun a => memValAt_descr_init (P.R * P.A) P.Dc p0VNat hdescr a (P.R * P.A) (le_refl _)
  have hchron : ∀ k ≤ ramSeqNumSteps P.R P.A P.u,
      ∃ st workMem outM,
        runRAMPrefix P.w P.R P.A P.u P.Dc (chV P V) k = some (st, workMem, outM) ∧
        (k < ramSeqNumSteps P.R P.A P.u →
          decodeRAMStateVec (localRowVec P V (P.R * P.A + k)) = some st) ∧
        (k = ramSeqNumSteps P.R P.A P.u → st.halted = some true) ∧
        (∀ a, memValAt p0VNat MemRegion.descr a (P.R * P.A + k) =
          if ha : a < P.R * P.A then P.Dc ⟨a, ha⟩ else 0) ∧
        (∀ a, memValAt p0VNat MemRegion.work a (P.R * P.A + k) = workMem a) ∧
        (∀ a, memValAt p0VNat MemRegion.out a (P.R * P.A + k) = outM a) ∧
        (∀ a, memValAt p0VNat MemRegion.dummy a (P.R * P.A + k) = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hpos : 0 < ramSeqNumSteps P.R P.A P.u := by
        unfold ramSeqNumSteps; have := P.RA_lt_simEnd; omega
      refine ⟨ramInitState, fun _ => 0, fun _ => 0, rfl, fun _ => ?_, fun h0 => by omega,
        fun a => (hmem_init a).1, fun a => (hmem_init a).2.1,
        fun a => (hmem_init a).2.2.1, fun a => (hmem_init a).2.2.2⟩
      have hr_pow : P.R * P.A < 2 ^ P.L := by
        rw [← P.Ru_eq_pow]; unfold ramSeqNumSteps at hpos; omega
      let r : Fin (2 ^ P.L) := ⟨P.R * P.A, hr_pow⟩
      have hr := (hrow_parts r).1
      rw [(hp0V_dec r).1] at hr; dsimp only at hr
      rw [if_neg (not_not.mpr (hp0V_dec r).2.1),
        dif_neg (show ¬ r.val < P.R * P.A by dsimp only [r]; omega),
        if_neg (show ¬ P.R * P.u - P.R * P.u / 16 ≤ r.val by
          dsimp only [r]; unfold ramSeqNumSteps at hpos; omega)] at hr
      cases hdec : decodeRAMStateVec (localRowVec P V r.val) with
      | none => rw [hdec] at hr; cases hr
      | some st =>
        rw [hdec] at hr; dsimp only at hr
        cases hst : stepRAMMicro P.w P.R P.A P.u r.val (localRowVec P V r.val 24 == 1)
            (p0V r).val st with
        | none => rw [hst] at hr; simp at hr
        | some sp =>
          rw [hst] at hr; dsimp only at hr
          rw [Bool.and_eq_true, Bool.and_eq_true, if_pos rfl, decide_eq_true_eq] at hr
          rcases hr with ⟨⟨hst_init, _⟩, _⟩
          rw [hst_init]
    | succ k ih =>
      intro hk_le
      have hk : k < ramSeqNumSteps P.R P.A P.u := Nat.lt_of_succ_le hk_le
      obtain ⟨st, workMem, outM, hpk, hdec_ih, _, hd, hw, ho, hdu⟩ := ih (Nat.le_of_lt hk)
      have hdec_st := hdec_ih hk
      have hr_pow : P.R * P.A + k < 2 ^ P.L := by
        rw [← P.Ru_eq_pow]; unfold ramSeqNumSteps at hk; omega
      let r : Fin (2 ^ P.L) := ⟨P.R * P.A + k, hr_pow⟩
      have hrA : ¬ r.val < P.R * P.A := by dsimp only [r]; omega
      have hsim : ¬ P.R * P.u - P.R * P.u / 16 ≤ r.val := by
        dsimp only [r]; unfold ramSeqNumSteps at hk; omega
      have hr := (hrow_parts r).1
      rw [(hp0V_dec r).1] at hr; dsimp only at hr
      rw [if_neg (not_not.mpr (hp0V_dec r).2.1), dif_neg hrA, if_neg hsim, hdec_st] at hr
      dsimp only at hr
      cases hst : stepRAMMicro P.w P.R P.A P.u r.val (localRowVec P V r.val 24 == 1)
          (p0V r).val st with
      | none => rw [hst] at hr; simp at hr
      | some sp =>
        rcases sp with ⟨st', expectedProbe⟩
        rw [hst] at hr; dsimp only at hr
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
        have hp_eq : p0V r = expectedProbe := hr.1.2
        rw [← hp_eq] at hst
        obtain ⟨hinv, hwm, _⟩ := runRAMPrefix_inv P.w P.R P.A P.u P.Dc P.three_le_w
          P.RA_lt_two_pow_w P.U16_le_two_pow_w P.Ru_lt_two_pow_w P.hDc (chV P V) k
          st workMem outM hpk
        have hch_eq : (localRowVec P V r.val 24 == 1) = chV P V ⟨k, hk⟩ := rfl
        rw [hch_eq] at hst
        obtain ⟨hrd, hrw, hrdum, hrout⟩ := stepRAMMicro_read_eq P.w P.R P.A P.u r.val P.Dc
          workMem (chV P V ⟨k, hk⟩) (p0V r).val st st' (p0V r) hinv hst
        have hrv_eq : ((p0V r).reg = MemRegion.descr ∨ (p0V r).reg = MemRegion.work) ∧
            (p0V r).isWrite = false → (p0V r).val = ramReadVal P.w P.R P.A P.Dc st workMem := by
          intro ⟨hreg, hwf⟩
          have hrd_v := hreads r hwf
          change (p0V r).val = memValAt p0VNat (p0V r).reg (p0V r).addr (P.R * P.A + k) at hrd_v
          rcases hreg with hdreg | hwreg
          · obtain ⟨haddr, _, hrv_d⟩ := hrd ⟨hdreg, hwf⟩
            rw [hrd_v, hdreg, hd, dif_pos haddr, hrv_d]
          · obtain ⟨_, hrv_w⟩ := hrw ⟨hwreg, hwf⟩
            rw [hrd_v, hwreg, hw, hrv_w]
        have hst_rv := stepRAMMicro_eq_of_readVal P.w P.R P.A P.u r.val (chV P V ⟨k, hk⟩)
          (p0V r).val (ramReadVal P.w P.R P.A P.Dc st workMem) st st' (p0V r) hst hrv_eq
        have hp_nat : p0VNat (P.R * P.A + k) = p0V r := by
          dsimp only [p0VNat]; rw [dif_pos hr_pow]
        have hp0V_val_lt : (p0V r).val < 2 ^ P.w := by
          have h4 := decodeProbeTuple_unique _ 25 (p0V r) (hp0V_dec r).1 ⟨4, by decide⟩
          dsimp only [encodeProbeWords] at h4
          rw [← h4]
          exact localRowVec_lt P V r 29
        have hcases : ((p0V r).reg = MemRegion.descr ∧ (p0V r).isWrite = false) ∨
            (p0V r).reg = MemRegion.work ∨
            ((p0V r).reg = MemRegion.out ∧ (p0V r).isWrite = true) ∨
            ((p0V r).reg = MemRegion.dummy ∧ (p0V r).isWrite = false) := by
          cases hreg : (p0V r).reg with
          | descr =>
            cases hwf : (p0V r).isWrite with
            | false => exact Or.inl ⟨rfl, rfl⟩
            | true =>
              exfalso
              have hrow_r : P.R * P.A + k < 2 ^ P.w :=
                lt_trans hr_pow (by rw [← P.Ru_eq_pow]; exact P.Ru_lt_two_pow_w)
              have hinv_p := stepRAMMicro_inv P.w P.R P.A P.u r.val P.three_le_w P.RA_lt_two_pow_w
                P.U16_le_two_pow_w hrow_r (chV P V ⟨k, hk⟩) (p0V r).val hp0V_val_lt
                st st' (p0V r) hinv hst
              have h2 := hinv_p.2.2.2.2.2
              have : (p0V r).isWrite = false := by
                rcases h2 with h2 | h2 | h2 | h2
                · exact h2.2.1
                · rw [h2] at hreg; cases hreg
                · rw [h2.1] at hreg; cases hreg
                · rw [h2.1] at hreg; cases hreg
              rw [hwf] at this; cases this
          | work => exact Or.inr (Or.inl rfl)
          | out => exact Or.inr (Or.inr (Or.inl ⟨rfl, hrout hreg⟩))
          | dummy =>
            cases hwf : (p0V r).isWrite with
            | false => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
            | true =>
              exfalso
              have hrow_r : P.R * P.A + k < 2 ^ P.w :=
                lt_trans hr_pow (by rw [← P.Ru_eq_pow]; exact P.Ru_lt_two_pow_w)
              have hinv_p := stepRAMMicro_inv P.w P.R P.A P.u r.val P.three_le_w P.RA_lt_two_pow_w
                P.U16_le_two_pow_w hrow_r (chV P V ⟨k, hk⟩) (p0V r).val hp0V_val_lt
                st st' (p0V r) hinv hst
              have h2 := hinv_p.2.2.2.2.2
              have : (p0V r).isWrite = false := by
                rcases h2 with h2 | h2 | h2 | h2
                · rw [h2.1] at hreg; cases hreg
                · rw [h2] at hreg; cases hreg
                · rw [h2.1] at hreg; cases hreg
                · exact h2.2.1
              rw [hwf] at this; cases this
        have hstep_m := memValAt_step p0VNat (P.R * P.A + k) (p0V r) hp_nat hcases
        let workMem' : ℕ → ℕ :=
          if (p0V r).reg = MemRegion.work ∧ (p0V r).isWrite then
            Function.update workMem (p0V r).addr (p0V r).val
          else workMem
        let outMem' : ℕ → ℕ :=
          if (p0V r).reg = MemRegion.out ∧ (p0V r).isWrite then
            Function.update outM (p0V r).addr (p0V r).val
          else outM
        refine ⟨st', workMem', outMem', ?_, fun hk1 => ?_, fun hkl => ?_, ?_, ?_, ?_, ?_⟩
        · rw [runRAMPrefix, dif_pos hk, hpk]; dsimp only
          rw [runRAMSeqStep_eq_ramReadVal, hst_rv]
        · have hnext : r.val + 1 < P.R * P.u - P.R * P.u / 16 := by
            have hlt : P.R * P.A + (k + 1) < P.R * P.u - P.R * P.u / 16 :=
              Nat.lt_sub_iff_add_lt'.mp hk1
            simpa only [r, Nat.add_assoc] using hlt
          have hnr := hr.2
          rw [if_pos hnext] at hnr
          have hr_pow2 : r.val + 1 < 2 ^ P.L :=
            lt_of_lt_of_eq (Nat.lt_of_lt_of_le hnext (Nat.sub_le _ _)) P.Ru_eq_pow
          obtain ⟨m, hm, _⟩ := diagMaskSlot_of_mem P.L_pos
            ((diag_xor_masks_cover_all P.L_pos).2.2.2 r.val hr_pow2)
          have hxor : r.val ^^^ (r.val ^^^ (r.val + 1)) = r.val + 1 := by
            rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          rw [hm, hxor] at hnr; dsimp only at hnr
          cases hdec1 : decodeRAMStateVec (localRowVec P V (r.val + 1)) with
          | none => rw [hdec1] at hnr; cases hnr
          | some stNext =>
            rw [hdec1] at hnr; dsimp only at hnr; rw [decide_eq_true_eq] at hnr
            rw [hnr]
        · have hnnext : ¬ r.val + 1 < P.R * P.u - P.R * P.u / 16 := by
            intro hlt
            have hlt' : P.R * P.A + (k + 1) < P.R * P.u - P.R * P.u / 16 := by
              dsimp only [r] at hlt
              rw [← Nat.add_assoc]
              exact hlt
            exact Nat.ne_of_lt (Nat.lt_sub_of_add_lt (by rw [Nat.add_comm]; exact hlt')) hkl
          have hnr := hr.2
          rw [if_neg hnnext, decide_eq_true_eq] at hnr
          exact hnr
        · intro a; rw [← Nat.add_assoc, (hstep_m a).1, hd a]
        · intro a
          have hwf : (fun x => memValAt p0VNat MemRegion.work x (P.R * P.A + k)) = workMem :=
            funext hw
          rw [← Nat.add_assoc, (hstep_m a).2.1, hwf, hw a]
          dsimp only [workMem']
          by_cases hwc : (p0V r).reg = MemRegion.work ∧ (p0V r).isWrite = true
          · rw [if_pos hwc, if_pos hwc]
          · rw [if_neg hwc, if_neg hwc]
        · intro a
          have hof : (fun x => memValAt p0VNat MemRegion.out x (P.R * P.A + k)) = outM :=
            funext ho
          rw [← Nat.add_assoc, (hstep_m a).2.2.1, hof, ho a]
          dsimp only [outMem']
          by_cases hoc : (p0V r).reg = MemRegion.out ∧ (p0V r).isWrite = true
          · rw [if_pos hoc, if_pos hoc]
          · rw [if_neg hoc, if_neg hoc]
        · intro a; rw [← Nat.add_assoc, (hstep_m a).2.2.2, hdu a]
  obtain ⟨stEnd, workEnd, outEnd, hpe, _, hhalt, hdEnd, hwEnd, hoEnd, _⟩ :=
    hchron (ramSeqNumSteps P.R P.A P.u) (le_refl _)
  have hhalt_true := hhalt rfl
  have hpos : 0 < ramSeqNumSteps P.R P.A P.u := by
    unfold ramSeqNumSteps; have := P.RA_lt_simEnd; omega
  have hseq : runRAMSeq P.w P.R P.A P.u P.Dc (chV P V) = some outEnd := by
    rw [runRAMSeq_eq_prefix (hpos := hpos), hpe]
    dsimp only; rw [if_pos hhalt_true]
  have hVeq : V = canonicalGrid P (chV P V) outEnd hseq := by
    obtain ⟨hmem_k, hstep_k⟩ := canonStepData_mem_spec P (chV P V) outEnd hseq
    have hp0_eq_canon : ∀ r : Fin (2 ^ P.L), p0V r = canonProbe0 P (chV P V) outEnd r := by
      intro r
      unfold canonProbe0
      by_cases hrA : r.val < P.R * P.A
      · rw [dif_pos hrA]
        have hr := (hrow_parts r).1
        rw [(hp0V_dec r).1] at hr; dsimp only at hr
        rw [if_neg (not_not.mpr (hp0V_dec r).2.1), dif_pos hrA, Bool.and_eq_true,
          decide_eq_true_eq] at hr
        exact hr.2
      · rw [dif_neg hrA]
        by_cases hsim : P.R * P.u - P.R * P.u / 16 ≤ r.val
        · rw [if_pos hsim]
          have hr := (hrow_parts r).1
          rw [(hp0V_dec r).1] at hr; dsimp only at hr
          rw [if_neg (not_not.mpr (hp0V_dec r).2.1), dif_neg hrA, if_pos hsim,
            Bool.and_eq_true, decide_eq_true_eq] at hr
          obtain ⟨hreg, haddr, hwf, _⟩ := hr.2
          have hval := hreads r hwf
          change (p0V r).val = memValAt p0VNat (p0V r).reg (p0V r).addr r.val at hval
          have hsim_eq : P.R * P.A + ramSeqNumSteps P.R P.A P.u = P.R * P.u - P.R * P.u / 16 := by
            unfold ramSeqNumSteps; have := P.RA_lt_simEnd; omega
          have hgap := memValAt_eq_of_no_write p0VNat MemRegion.out
            (r.val - (P.R * P.u - P.R * P.u / 16)) (P.R * P.A + ramSeqNumSteps P.R P.A P.u) r.val
            (by omega) (fun j hj1 hj2 hm => by
              have hj_pow : j < 2 ^ P.L := lt_trans hj2 r.isLt
              let rj : Fin (2 ^ P.L) := ⟨j, hj_pow⟩
              have hrj := (hrow_parts rj).1
              rw [(hp0V_dec rj).1] at hrj; dsimp only at hrj
              rw [if_neg (not_not.mpr (hp0V_dec rj).2.1),
                dif_neg (show ¬ j < P.R * P.A by omega),
                if_pos (show P.R * P.u - P.R * P.u / 16 ≤ j by omega),
                Bool.and_eq_true, decide_eq_true_eq] at hrj
              dsimp only [p0VNat] at hm; rw [dif_pos hj_pow] at hm
              rw [hrj.2.2.2.1] at hm; cases hm.2.2)
          rw [hreg, haddr, hgap, ← hsim_eq, hoEnd] at hval
          cases hp0 : p0V r
          have hrow_r := (hp0V_dec r).2.1
          rw [hp0] at hreg haddr hwf hval hrow_r
          dsimp only at hreg haddr hwf hval hrow_r
          subst hreg; subst haddr; subst hwf; subst hval; subst hrow_r; rw [hsim_eq]
        · rw [if_neg hsim]
          let k := r.val - P.R * P.A
          have hk : k < ramSeqNumSteps P.R P.A P.u := by unfold ramSeqNumSteps; omega
          have hrow_eq : P.R * P.A + k = r.val := by dsimp only [k]; omega
          obtain ⟨st_k, work_k, out_k, hpk, hdec_k, _, hd_k, hw_k, _, _⟩ :=
            hchron k (Nat.le_of_lt hk)
          have hdec_k' : decodeRAMStateVec (localRowVec P V r.val) = some st_k := by
            rw [← hrow_eq]; exact hdec_k hk
          have hr := (hrow_parts r).1
          rw [(hp0V_dec r).1] at hr; dsimp only at hr
          rw [if_neg (not_not.mpr (hp0V_dec r).2.1), dif_neg hrA, if_neg hsim, hdec_k'] at hr
          dsimp only at hr
          cases hst : stepRAMMicro P.w P.R P.A P.u r.val (localRowVec P V r.val 24 == 1)
              (p0V r).val st_k with
          | none => rw [hst] at hr; simp at hr
          | some sp =>
            rcases sp with ⟨st', expectedProbe⟩
            rw [hst] at hr; dsimp only at hr
            rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
            have hp_eq : p0V r = expectedProbe := hr.1.2
            rw [← hp_eq] at hst
            have hch_eq : (localRowVec P V r.val 24 == 1) = chV P V ⟨k, hk⟩ := by
              dsimp only [chV]; rw [← hrow_eq]
            rw [hch_eq, ← hrow_eq] at hst
            obtain ⟨hinv_k, _, _⟩ := runRAMPrefix_inv P.w P.R P.A P.u P.Dc P.three_le_w
              P.RA_lt_two_pow_w P.U16_le_two_pow_w P.Ru_lt_two_pow_w P.hDc (chV P V) k
              st_k work_k out_k hpk
            obtain ⟨hrd, hrw, _, _⟩ := stepRAMMicro_read_eq P.w P.R P.A P.u (P.R * P.A + k) P.Dc
              work_k (chV P V ⟨k, hk⟩) (p0V r).val st_k st' (p0V r) hinv_k hst
            have hrv_eq : ((p0V r).reg = MemRegion.descr ∨ (p0V r).reg = MemRegion.work) ∧
                (p0V r).isWrite = false →
                (p0V r).val = ramReadVal P.w P.R P.A P.Dc st_k work_k := by
              intro ⟨hreg, hwf⟩
              have hrd_v := hreads r hwf
              change (p0V r).val = memValAt p0VNat (p0V r).reg (p0V r).addr r.val at hrd_v
              rw [← hrow_eq] at hrd_v
              rcases hreg with hdreg | hwreg
              · obtain ⟨haddr, _, hrv_d⟩ := hrd ⟨hdreg, hwf⟩
                rw [hrd_v, hdreg, hd_k, dif_pos haddr, hrv_d]
              · obtain ⟨_, hrv_w⟩ := hrw ⟨hwreg, hwf⟩
                rw [hrd_v, hwreg, hw_k, hrv_w]
            have hst_rv := stepRAMMicro_eq_of_readVal P.w P.R P.A P.u (P.R * P.A + k)
              (chV P V ⟨k, hk⟩) (p0V r).val (ramReadVal P.w P.R P.A P.Dc st_k work_k)
              st_k st' (p0V r) hst hrv_eq
            obtain ⟨_, _, _, hpk1_c, _⟩ := hmem_k (k + 1) hk
            rw [runRAMPrefix, dif_pos hk, hpk] at hpk1_c
            dsimp only at hpk1_c
            rw [runRAMSeqStep_eq_ramReadVal] at hpk1_c
            cases hst_c' : stepRAMMicro P.w P.R P.A P.u (P.R * P.A + k) (chV P V ⟨k, hk⟩)
                (ramReadVal P.w P.R P.A P.Dc st_k work_k) st_k with
            | none => rw [hst_c'] at hpk1_c; cases hpk1_c
            | some sp_c =>
              have hd_p : (canonStepData P (chV P V) k).2.2.1 = sp_c.2 := by
                unfold canonStepData
                rw [dif_pos hk, hpk]; dsimp only; rw [hst_c']
              rw [hst_rv] at hst_c'
              cases hst_c'
              exact hd_p.symm
    ext r d
    change (V r d).val = canonRowWord P (chV P V) outEnd r d
    have hloc : localRowVec P V r.val d.val = (V r d).val := by
      unfold localRowVec; rw [dif_pos r.isLt, dif_pos d.isLt]
    rw [← hloc]
    unfold canonRowWord
    by_cases hd25 : d.val < 25
    · rw [dif_pos hd25]
      by_cases hrA : r.val < P.R * P.A
      · rw [dif_pos hrA]
        have hr := (hrow_parts r).1
        rw [(hp0V_dec r).1] at hr; dsimp only at hr
        rw [if_neg (not_not.mpr (hp0V_dec r).2.1), dif_pos hrA, Bool.and_eq_true,
          List.all_eq_true] at hr
        have hf := hr.1 ⟨d.val, hd25⟩ (List.mem_finRange _)
        rw [decide_eq_true_eq] at hf
        exact hf
      · rw [dif_neg hrA]
        by_cases hsim : P.R * P.u - P.R * P.u / 16 ≤ r.val
        · rw [dif_pos hsim]
          have hr := (hrow_parts r).1
          rw [(hp0V_dec r).1] at hr; dsimp only at hr
          rw [if_neg (not_not.mpr (hp0V_dec r).2.1), dif_neg hrA, if_pos hsim, Bool.and_eq_true,
            List.all_eq_true] at hr
          have hf := hr.1 ⟨d.val, hd25⟩ (List.mem_finRange _)
          rw [decide_eq_true_eq] at hf
          exact hf
        · rw [dif_neg hsim]
          let k := r.val - P.R * P.A
          have hk : k < ramSeqNumSteps P.R P.A P.u := by unfold ramSeqNumSteps; omega
          have hrow_eq : P.R * P.A + k = r.val := by dsimp only [k]; omega
          obtain ⟨st_k, work_k, out_k, hpk, hdec_k, _, _, _, _, _⟩ := hchron k (Nat.le_of_lt hk)
          have hdec_k' : decodeRAMStateVec (localRowVec P V r.val) = some st_k := by
            rw [← hrow_eq]; exact hdec_k hk
          obtain ⟨hpk_c, _, _, _, _, _, _⟩ := hstep_k k hk
          have hst_eq : st_k = (canonStepData P (chV P V) k).1 :=
            congrArg Prod.fst (Option.some.inj (hpk.symm.trans hpk_c))
          have hu := decodeRAMStateVec_unique P.w (localRowVec P V r.val) st_k
            (fun f => localRowVec_lt P V r f.val) hdec_k'
          have h24 : (localRowVec P V r.val 24 == 1) = chV P V ⟨k, hk⟩ := by
            dsimp only [chV]; rw [hrow_eq]
          rw [h24] at hu
          dsimp only
          rw [← hst_eq]
          exact hu.2.2 ⟨d.val, hd25⟩
    · rw [dif_neg hd25]
      by_cases hdlay : d.val < 30 + 5 * Compression.bitonicLayerCount P.L
      · rw [if_pos hdlay]
        let l := (d.val - 25) / 5
        let m := (d.val - 25) % 5
        have hl : l ≤ Compression.bitonicLayerCount P.L := by omega
        have hm : m < 5 := Nat.mod_lt _ (by decide)
        have hd_eq : (25 + 5 * l) + m = d.val := by dsimp only [l, m]; omega
        have hdec := hvec_probe l hl r
        have huniq := decodeProbeTuple_unique (localRowVec P V r.val) (25 + 5 * l) _ hdec
          ⟨m, hm⟩
        rw [hd_eq] at huniq
        rw [huniq]
        have hp0_fun : p0V = canonProbe0 P (chV P V) outEnd := funext hp0_eq_canon
        rw [hp0_fun]
      · rw [if_neg hdlay]
        have hd_eq : d.val = 30 + 5 * Compression.bitonicLayerCount P.L := by
          have := d.isLt; unfold diagRowWords at this; omega
        rw [hd_eq]
        have hcur := hcur_eq r
        have hp0_fun : p0V = canonProbe0 P (chV P V) outEnd := funext hp0_eq_canon
        dsimp only [curVal, sorted] at hcur
        rw [hcur, hp0_fun]
  refine ⟨outEnd, hseq, hVeq, fun i => ?_⟩
  have ⟨_, hout, _⟩ := canonicalGrid_valid qOracle P (chV P V) outEnd hseq
  rw [hVeq]
  exact hout i

/-- Decoupling theorem equating the `F_2` paired trace sum of `diagHWithOracle` over
`PairedTraceVars` to the sequential `runRAMSeq` execution sum over choice bits. -/
theorem sum_paired_diagH_eq_sum_runRAMSeq
    (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (M w R A u L : ℕ)
    (Dc : Fin (R * A) → ℕ)
    (hn : 64 ≤ M / 2)
    (hw : w = 64 * Nat.clog 2 (M / 2 + 2))
    (h4w : 4 * w ≤ M / 2)
    (hR : isPow2Bool R = true) (hA : isPow2Bool A = true) (hu : isPow2Bool u = true)
    (hRn : R ≤ M / 2) (hAn : A ≤ M / 2) (hun : u ≤ M / 2)
    (hu16 : 16 ≤ u) (hAu : A ≤ u / 16)
    (hL : L = Nat.clog 2 R + Nat.clog 2 u)
    (hfit : (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (hDc : ∀ a : Fin (R * A), Dc a < 2 ^ w) :
    (∑ x : PairedTraceVars w R u L,
      ∏ i : Fin R,
        if diagHWithOracle qOracle M (pairedInput M w R A u L Dc x i)
        then (1 : ZMod 2) else 0) =
    ∑ ch : Fin (R * u - R * u / 16 - R * A) → Bool,
      match runRAMSeq w R A u Dc ch with
      | none => (0 : ZMod 2)
      | some outMem =>
        ∏ i : Fin R,
          if checkJobStreamWith qOracle w (natRoot200 M)
              (fun j => if j < u / 16 then decide (outMem (i.val + R * j) % 2 = 1) else false)
              (u / 16) 0 (u / 16 + 1)
          then (1 : ZMod 2) else 0 := by
  let P : ValidDiagParams :=
    { M := M, w := w, R := R, A := A, u := u, L := L, Dc := Dc,
      hn := hn, hw := hw, h4w := h4w, hR := hR, hA := hA, hu := hu,
      hRn := hRn, hAn := hAn, hun := hun, hu16 := hu16, hAu := hAu,
      hL := hL, hfit := hfit, hDc := hDc }
  rw [sum_paired_diagH_eq_sum_local qOracle P]
  let pGrid : LocalDiagGrid P.w P.L → Bool := fun V =>
    ((List.finRange (2 ^ P.L)).all fun r => localRowCheck P V r) &&
      ((List.finRange P.R).all fun i => localOutCheck qOracle P V i)
  let pCh : (Fin (ramSeqNumSteps P.R P.A P.u) → Bool) → Bool := fun ch =>
    match runRAMSeq P.w P.R P.A P.u P.Dc ch with
    | none => false
    | some outMem =>
      (List.finRange P.R).all fun i =>
        checkJobStreamWith qOracle P.w (natRoot200 P.M)
          (fun j => if j < P.u / 16 then decide (outMem (i.val + P.R * j) % 2 = 1) else false)
          (P.u / 16) 0 (P.u / 16 + 1)
  have hlhs : (∑ V : LocalDiagGrid P.w P.L,
      if (∀ r : Fin (2 ^ P.L), localRowCheck P V r = true) ∧
          (∀ i : Fin P.R, localOutCheck qOracle P V i = true)
      then (1 : ZMod 2) else 0) =
      ∑ V ∈ Finset.univ.filter (fun V => pGrid V = true), (1 : ZMod 2) := by
    rw [Finset.sum_filter]
    congr 1
    funext V
    have hp : pGrid V = true ↔
        ((∀ r : Fin (2 ^ P.L), localRowCheck P V r = true) ∧
         (∀ i : Fin P.R, localOutCheck qOracle P V i = true)) := by
      dsimp only [pGrid]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left]
    by_cases h : pGrid V = true
    · rw [if_pos h, if_pos (hp.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hp.mpr h'))]
  have hrhs : (∑ ch : Fin (ramSeqNumSteps P.R P.A P.u) → Bool,
      match runRAMSeq P.w P.R P.A P.u P.Dc ch with
      | none => (0 : ZMod 2)
      | some outMem =>
        ∏ i : Fin P.R,
          if checkJobStreamWith qOracle P.w (natRoot200 P.M)
              (fun j => if j < P.u / 16 then decide (outMem (i.val + P.R * j) % 2 = 1)
                else false)
              (P.u / 16) 0 (P.u / 16 + 1)
          then (1 : ZMod 2) else 0) =
      ∑ ch ∈ Finset.univ.filter (fun ch => pCh ch = true), (1 : ZMod 2) := by
    rw [Finset.sum_filter]
    congr 1
    funext ch
    dsimp only [pCh]
    rcases Option.eq_none_or_eq_some (runRAMSeq P.w P.R P.A P.u P.Dc ch) with hrun | ⟨outMem, hrun⟩
    · simp only [hrun]; rfl
    · simp only [hrun]
      by_cases h : (List.finRange P.R).all (fun i =>
          checkJobStreamWith qOracle P.w (natRoot200 P.M)
            (fun j => if j < P.u / 16 then decide (outMem (i.val + P.R * j) % 2 = 1) else false)
            (P.u / 16) 0 (P.u / 16 + 1)) = true
      · rw [if_pos h]
        rw [List.all_eq_true] at h
        exact Finset.prod_eq_one (fun i _ => by rw [h i (List.mem_finRange i)]; rfl)
      · rw [if_neg h]
        rw [List.all_eq_true] at h
        push Not at h
        rcases h with ⟨i0, _, hi0⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (by rw [if_neg hi0])
  rw [hlhs, hrhs]
  have hsome_of_mem : ∀ ch ∈ Finset.univ.filter (fun ch => pCh ch = true),
      (runRAMSeq P.w P.R P.A P.u P.Dc ch).isSome = true := by
    intro ch hch
    have hm := (Finset.mem_filter.mp hch).2
    dsimp only [pCh] at hm
    cases hrun : runRAMSeq P.w P.R P.A P.u P.Dc ch with
    | none => rw [hrun] at hm; cases hm
    | some _ => rfl
  have h_map : ∀ V ∈ Finset.univ.filter (fun V => pGrid V = true),
      chV P V ∈ Finset.univ.filter (fun ch => pCh ch = true) := by
    intro V hV
    have hm := (Finset.mem_filter.mp hV).2
    dsimp only [pGrid] at hm
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hm
    obtain ⟨outMem, hseq, _, hout⟩ :=
      valid_localGrid_eq_canonicalGrid qOracle P V (fun r => hm.1 r (List.mem_finRange r))
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [pCh]
    rw [hseq]; dsimp only
    rw [List.all_eq_true]
    intro i _
    rw [← hout i]
    exact hm.2 i (List.mem_finRange i)
  refine Finset.sum_bij' (fun V _ => chV P V)
    (fun ch hch =>
      let outMem := (runRAMSeq P.w P.R P.A P.u P.Dc ch).get (hsome_of_mem ch hch)
      canonicalGrid P ch outMem (Option.some_get _).symm)
    h_map ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ch hch
    have hm := (Finset.mem_filter.mp hch).2
    dsimp only [pCh] at hm
    have hseq : runRAMSeq P.w P.R P.A P.u P.Dc ch =
        some ((runRAMSeq P.w P.R P.A P.u P.Dc ch).get (hsome_of_mem ch hch)) :=
      (Option.some_get _).symm
    obtain ⟨hrow, hout, _⟩ := canonicalGrid_valid qOracle P ch _ hseq
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [pGrid]
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    refine ⟨fun r _ => hrow r, fun i _ => ?_⟩
    rw [hout i]
    rw [hseq] at hm; dsimp only at hm
    rw [List.all_eq_true] at hm
    exact hm i (List.mem_finRange i)
  · intro V hV
    have hm := (Finset.mem_filter.mp hV).2
    dsimp only [pGrid] at hm
    rw [Bool.and_eq_true, List.all_eq_true] at hm
    obtain ⟨outMem, hseq, hVeq, _⟩ :=
      valid_localGrid_eq_canonicalGrid qOracle P V (fun r => hm.1 r (List.mem_finRange r))
    have hget : (runRAMSeq P.w P.R P.A P.u P.Dc (chV P V)).get
        (hsome_of_mem (chV P V) (h_map V hV)) = outMem :=
      Option.some.inj ((Option.some_get (hsome_of_mem (chV P V) (h_map V hV))).trans hseq)
    conv_rhs => rw [hVeq]
    have hc : ∀ {o1 o2 : ℕ → ℕ} (h1 : runRAMSeq P.w P.R P.A P.u P.Dc (chV P V) = some o1)
        (h2 : runRAMSeq P.w P.R P.A P.u P.Dc (chV P V) = some o2),
        o1 = o2 → canonicalGrid P (chV P V) o1 h1 = canonicalGrid P (chV P V) o2 h2 := by
      intro o1 o2 h1 h2 ho
      subst ho
      rfl
    exact hc _ hseq hget
  · intro ch hch
    dsimp only
    have hseq : runRAMSeq P.w P.R P.A P.u P.Dc ch =
        some ((runRAMSeq P.w P.R P.A P.u P.Dc ch).get (hsome_of_mem ch hch)) :=
      (Option.some_get _).symm
    obtain ⟨_, _, hch_eq⟩ := canonicalGrid_valid qOracle P ch _ hseq
    funext k
    exact hch_eq k

/-! ### §6: Companion `checkJobStreamWith qLang` Lifting Lemma -/

/-- Big-endian `w`-bit list encoding of a natural number `n`. -/
def encodeBigEndian (w n : ℕ) : List Bool :=
  (List.finRange w).map fun j => n.testBit (w - 1 - j.val)

/-- Job-stream serialization (`1 :: len_w :: bits`) for a list of bit-strings. -/
def encodeJobStream (w : ℕ) : List (List Bool) → List Bool
  | [] => []
  | job :: rest => true :: encodeBigEndian w job.length ++ job ++ encodeJobStream w rest

theorem encodeBigEndian_length (w n : ℕ) : (encodeBigEndian w n).length = w := by
  simp [encodeBigEndian]

theorem encodeBigEndian_getD (w n m : ℕ) (hm : m < w) :
    (encodeBigEndian w n).getD m false = n.testBit (w - 1 - m) := by
  unfold encodeBigEndian
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hm])]
  simp

theorem jobs_length_le_encodeJobStream (w : ℕ) :
    ∀ jobs : List (List Bool), jobs.length ≤ (encodeJobStream w jobs).length
  | [] => le_refl 0
  | job :: rest => by
    have ih := jobs_length_le_encodeJobStream w rest
    simp only [encodeJobStream, List.length_cons, List.length_append]
    omega

/-- Any zero-padded encoding of a list of `qOracle`-valid jobs passes `checkJobStreamWith`. -/
theorem checkJobStreamWith_encodeJobStream (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k : ℕ) :
    ∀ (jobs : List (List Bool)) (outBits : ℕ → Bool) (totBits pos remFuel : ℕ),
      pos + (encodeJobStream w jobs).length ≤ totBits →
      jobs.length + 1 ≤ remFuel →
      (∀ d, pos + d < totBits → outBits (pos + d) = (encodeJobStream w jobs).getD d false) →
      (∀ job ∈ jobs, job.length ≤ k ∧ job.length < 2 ^ w ∧
        qOracle k (fun j => job.getD j.val false) = true) →
      checkJobStreamWith qOracle w k outBits totBits pos remFuel = true
  | [], outBits, totBits, pos, 0, _, hfuel, _, _ => by omega
  | [], outBits, totBits, pos, rem' + 1, hpos, _, hout, _ => by
    unfold checkJobStreamWith
    by_cases heq : pos = totBits
    · rw [if_pos heq]
    · have hlt : pos < totBits := by simp [encodeJobStream] at hpos; omega
      rw [if_neg heq, if_pos hlt]
      have hz0 : outBits pos = false := by
        simpa [encodeJobStream] using hout 0 hlt
      rw [if_pos hz0, List.all_eq_true]
      intro d hd
      rw [List.mem_range] at hd
      have hzd : outBits (pos + d) = false := by
        simpa [encodeJobStream] using hout d (by omega)
      simp [hzd]
  | job :: rest, outBits, totBits, pos, 0, _, hfuel, _, _ => by simp at hfuel
  | job :: rest, outBits, totBits, pos, rem' + 1, hpos, hfuel, hout, hjobs => by
    have hlen_js : (encodeJobStream w (job :: rest)).length =
        1 + w + job.length + (encodeJobStream w rest).length := by
      simp only [encodeJobStream, List.length_cons, List.length_append, encodeBigEndian_length]
      omega
    have hlt : pos < totBits := by omega
    have hne : pos ≠ totBits := Nat.ne_of_lt hlt
    have h1w : pos + 1 + w ≤ totBits := by omega
    have h1 : outBits pos = true := by
      have h0 := hout 0 hlt
      simpa [encodeJobStream] using h0
    have hjob_prop := hjobs job (by simp)
    have hlen_eq : readBigEndian w outBits (pos + 1) = job.length := by
      apply readBigEndian_encode hjob_prop.2.1
      intro m hm
      have hget := hout (1 + m) (by omega)
      rw [← Nat.add_assoc] at hget
      rw [hget, show 1 + m = m + 1 by omega]
      simp only [encodeJobStream, List.getD_eq_getElem?_getD, List.cons_append,
        List.getElem?_cons_succ, List.append_assoc]
      have hm_lt : m <
          (encodeBigEndian w job.length ++ (job ++ encodeJobStream w rest)).length := by
        simp [encodeBigEndian_length]; omega
      rw [List.getElem?_eq_getElem hm_lt,
        List.getElem_append_left (by rw [encodeBigEndian_length]; exact hm),
        ← List.getElem?_eq_getElem (by rw [encodeBigEndian_length]; exact hm),
        ← List.getD_eq_getElem?_getD]
      exact encodeBigEndian_getD w job.length m hm
    unfold checkJobStreamWith
    rw [if_neg hne, if_pos hlt, if_neg (by rw [h1]; decide), if_pos h1w]
    dsimp only
    rw [hlen_eq, if_pos ⟨hjob_prop.1, by omega⟩, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have hfn : (fun j : Fin k =>
          if j.val < job.length then outBits (pos + 1 + w + j.val) else false) =
          (fun j : Fin k => job.getD j.val false) := by
        funext j
        by_cases hj : j.val < job.length
        · rw [if_pos hj]
          have hget := hout (1 + w + j.val) (by omega)
          rw [show pos + (1 + w + j.val) = pos + 1 + w + j.val by omega] at hget
          rw [hget, show 1 + w + j.val = (w + j.val) + 1 by omega]
          simp only [encodeJobStream, List.getD_eq_getElem?_getD, List.cons_append,
            List.getElem?_cons_succ, List.append_assoc]
          have hwj : w + j.val <
              (encodeBigEndian w job.length ++ (job ++ encodeJobStream w rest)).length := by
            simp [encodeBigEndian_length]; omega
          rw [List.getElem?_eq_getElem hwj,
            List.getElem_append_right (by rw [encodeBigEndian_length]; omega)]
          simp only [encodeBigEndian_length, show w + j.val - w = j.val by omega]
          rw [List.getElem_append_left hj, List.getElem?_eq_getElem hj]
        · rw [if_neg hj]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rfl
      rw [hfn]
      exact hjob_prop.2.2
    · apply checkJobStreamWith_encodeJobStream qOracle w k rest outBits totBits
        (pos + 1 + w + job.length) rem' (by omega) (by simp at hfuel; omega)
      · intro d hd
        have hget := hout (1 + w + job.length + d) (by omega)
        rw [show pos + (1 + w + job.length + d) = pos + 1 + w + job.length + d by omega] at hget
        rw [hget, show 1 + w + job.length + d = (w + job.length + d) + 1 by omega]
        simp only [encodeJobStream, List.getD_eq_getElem?_getD, List.cons_append,
          List.getElem?_cons_succ, List.append_assoc]
        by_cases hd_rest : d < (encodeJobStream w rest).length
        · have htot_lt : w + job.length + d <
              (encodeBigEndian w job.length ++ (job ++ encodeJobStream w rest)).length := by
            simp [encodeBigEndian_length]; omega
          rw [List.getElem?_eq_getElem htot_lt,
            List.getElem_append_right (by rw [encodeBigEndian_length]; omega)]
          simp only [encodeBigEndian_length, show w + job.length + d - w = job.length + d by omega]
          rw [List.getElem_append_right (by omega)]
          simp only [show job.length + d - job.length = d by omega]
          rw [List.getElem?_eq_getElem hd_rest]
        · have hge : (encodeBigEndian w job.length ++ (job ++ encodeJobStream w rest)).length ≤
              w + job.length + d := by
            simp [encodeBigEndian_length]; omega
          rw [List.getElem?_eq_none hge, List.getElem?_eq_none (by omega)]
      · intro j' hj'
        exact hjobs j' (by simp [hj'])

/-- Companion lifting lemma: if processor `i`'s output stream in `outMem` encodes a sequence
of valid `qLang` jobs, then `checkJobStreamWith qLang` accepts it (`true`). -/
theorem checkJobStream_qLang_of_valid_jobs
    (w R u M i : ℕ) (outMem : ℕ → ℕ) (jobs : List (List Bool))
    (hlen : (encodeJobStream w jobs).length ≤ u / 16)
    (hout : ∀ j < u / 16,
      decide (outMem (i + R * j) % 2 = 1) = (encodeJobStream w jobs).getD j false)
    (hjobs : ∀ job ∈ jobs, job.length ≤ natRoot200 M ∧ job.length < 2 ^ w ∧
      qLang (natRoot200 M) (fun j => job.getD j.val false) = true) :
    checkJobStreamWith qLang w (natRoot200 M)
      (fun j => if j < u / 16 then decide (outMem (i + R * j) % 2 = 1) else false)
      (u / 16) 0 (u / 16 + 1) = true := by
  refine checkJobStreamWith_encodeJobStream qLang w (natRoot200 M) jobs _ (u / 16) 0 (u / 16 + 1)
    (by simpa using hlen) (Nat.succ_le_succ (le_trans (jobs_length_le_encodeJobStream w jobs) hlen))
    (fun d hd => by rw [Nat.zero_add] at hd ⊢; rw [if_pos hd]; exact hout d hd)
    hjobs

end CompressionBridge
end Superlinear
